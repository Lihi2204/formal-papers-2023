module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yoshimasa Matsuno, "Multiphase solutions
   and their reductions for a nonlocal nonlinear Schr\"odinger equation with focusing
   nonlinearity", arXiv:2302.05108 (v2), https://arxiv.org/abs/2302.05108v2. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_05108.MultiphaseDubrovin
public import Papers.arxiv_2302_05108.MultiphaseRepresentations
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Theorem 2.1: Principal Value Hilbert Transform and Focusing Nonlocal NLS Solution

Completes Theorem 2.1 (`(2.1)`, `(2.5)`) and Proposition 2.4 (`(2.35)`) of Matsuno
(`arXiv:2302.05108v2`) unconditionally under standard Lean axioms by evaluating the real-line
principal value Hilbert transform `(1.1b)` on `(f_x / f)_x` and `(f^*_x / f^*)_x` via
Cauchy's theorem on upper-half-plane rectangular contours.

## Main declarations

- `Papers.arxiv_2302_05108.matsunoHilbertPV`, `HasMatsunoHilbertPVAt`: symmetric principal
  value Hilbert transform `H u(x) = (1 / \pi) P \int_{-\infty}^\infty u(y) / (y - x)\,dy`
  `(1.1b)`.
- `Papers.arxiv_2302_05108.matsunoHilbertPV_eq_I_mul_deriv_of_bounded_upperHalfPlane`:
  `H (deriv G)(x) = {\rm i} \, (deriv G)(x)` for functions holomorphic in `{\rm Im}\,z \ge 0`
  with bounded antiderivative `G`.
- `Papers.arxiv_2302_05108.exists_norm_tauFLogDeriv_le`: uniform upper-half-plane bound on
  `f_z / f`.
- `Papers.arxiv_2302_05108.matsunoHilbertPV_normSq_deriv_eq`:
  `H((|u|^2)_x) = -(f^*_x / f^*)_x - (f_x / f)_x`.
- `Papers.arxiv_2302_05108.nPhaseSol_solves_fNNLS`: Theorem 2.1 (`u = g / f` solves `(1.1a)`).
- `Papers.arxiv_2302_05108.prop2_4_eq_2_35`, `prop2_4_eigenvalue_system`: unconditional
  Proposition 2.4 (`(2.32)`–`(2.35)`).
- `Papers.arxiv_2302_05108.matsunoHilbertPV_eq_hilbertTransform_of_integrable`: compatibility
  with `hilbertTransform` for functions decaying at infinity.

## Source correspondence

- `preprintR.tex` (`arXiv:2302.05108v2`):
  Section 1.1 (`(1.1a)`–`(1.1b)`), Theorem 2.1 (`(2.1)`, `(2.5)`),
  Proposition 2.1 (`(2.6)`–`(2.7)`), and Proposition 2.4 (`(2.32)`–`(2.35)`).

## Formalization Notes

None.
-/

namespace Papers.arxiv_2302_05108

open Complex Filter MeasureTheory intervalIntegral Topology Matrix Finset

public section

noncomputable section

/-! ### Principal value Hilbert transform `(1.1b)` and limit predicate -/

/-- Principal value Hilbert transform on the real line `(1.1b)` defined via symmetric inner
and outer cutoffs. -/
def matsunoHilbertPV (u : ℝ → ℂ) (x : ℝ) : ℂ :=
  limUnder Filter.atTop fun R : ℝ ↦
    limUnder (𝓝[>] (0 : ℝ)) fun δ : ℝ ↦
      (Real.pi : ℂ)⁻¹ *
        ((∫ y in (x - R)..(x - δ), u y / ((y - x : ℝ) : ℂ)) +
          (∫ y in (x + δ)..(x + R), u y / ((y - x : ℝ) : ℂ)))

theorem matsunoHilbertPV_def :
    matsunoHilbertPV = fun (u : ℝ → ℂ) (x : ℝ) ↦
      limUnder Filter.atTop fun R : ℝ ↦
        limUnder (𝓝[>] (0 : ℝ)) fun δ : ℝ ↦
          (Real.pi : ℂ)⁻¹ *
            ((∫ y in (x - R)..(x - δ), u y / ((y - x : ℝ) : ℂ)) +
              (∫ y in (x + δ)..(x + R), u y / ((y - x : ℝ) : ℂ))) := by
  unfold matsunoHilbertPV; rfl

@[simp]
theorem matsunoHilbertPV_apply (u : ℝ → ℂ) (x : ℝ) :
    matsunoHilbertPV u x =
      limUnder Filter.atTop fun R : ℝ ↦
        limUnder (𝓝[>] (0 : ℝ)) fun δ : ℝ ↦
          (Real.pi : ℂ)⁻¹ *
            ((∫ y in (x - R)..(x - δ), u y / ((y - x : ℝ) : ℂ)) +
              (∫ y in (x + δ)..(x + R), u y / ((y - x : ℝ) : ℂ))) := by
  unfold matsunoHilbertPV; rfl

/-- Convergence of the iterated symmetric principal value limits defining `matsunoHilbertPV u x`
to `L`. -/
def HasMatsunoHilbertPVAt (u : ℝ → ℂ) (x : ℝ) (L : ℂ) : Prop :=
  (∀ᶠ R in Filter.atTop, ∃ L_R : ℂ,
    Tendsto (fun δ : ℝ ↦ (Real.pi : ℂ)⁻¹ *
      ((∫ y in (x - R)..(x - δ), u y / ((y - x : ℝ) : ℂ)) +
        (∫ y in (x + δ)..(x + R), u y / ((y - x : ℝ) : ℂ)))) (𝓝[>] 0) (𝓝 L_R)) ∧
  Tendsto (fun R : ℝ ↦
    limUnder (𝓝[>] (0 : ℝ)) fun δ : ℝ ↦
      (Real.pi : ℂ)⁻¹ *
        ((∫ y in (x - R)..(x - δ), u y / ((y - x : ℝ) : ℂ)) +
          (∫ y in (x + δ)..(x + R), u y / ((y - x : ℝ) : ℂ)))) Filter.atTop (𝓝 L)

theorem HasMatsunoHilbertPVAt_def :
    HasMatsunoHilbertPVAt = fun (u : ℝ → ℂ) (x : ℝ) (L : ℂ) ↦
      (∀ᶠ R in Filter.atTop, ∃ L_R : ℂ,
        Tendsto (fun δ : ℝ ↦ (Real.pi : ℂ)⁻¹ *
          ((∫ y in (x - R)..(x - δ), u y / ((y - x : ℝ) : ℂ)) +
            (∫ y in (x + δ)..(x + R), u y / ((y - x : ℝ) : ℂ)))) (𝓝[>] 0) (𝓝 L_R)) ∧
      Tendsto (fun R : ℝ ↦
        limUnder (𝓝[>] (0 : ℝ)) fun δ : ℝ ↦
          (Real.pi : ℂ)⁻¹ *
            ((∫ y in (x - R)..(x - δ), u y / ((y - x : ℝ) : ℂ)) +
              (∫ y in (x + δ)..(x + R), u y / ((y - x : ℝ) : ℂ)))) Filter.atTop (𝓝 L) := by
  unfold HasMatsunoHilbertPVAt; rfl

theorem HasMatsunoHilbertPVAt.eq {u : ℝ → ℂ} {x : ℝ} {L : ℂ}
    (h : HasMatsunoHilbertPVAt u x L) : matsunoHilbertPV u x = L := by
  rw [matsunoHilbertPV_apply]; exact h.2.limUnder_eq

/-! ### Cauchy rectangle decomposition and contour limits -/

private def detourIntegral (g : ℂ → ℂ) (x δ : ℝ) : ℂ :=
  Complex.I * (∫ v in (0 : ℝ)..δ, g (((x - δ : ℝ) : ℂ) + (v : ℂ) * Complex.I) /
      (((-δ : ℝ) : ℂ) + (v : ℂ) * Complex.I)) +
    (∫ u in (x - δ)..(x + δ), g ((u : ℂ) + (δ : ℂ) * Complex.I) /
      (((u - x : ℝ) : ℂ) + (δ : ℂ) * Complex.I)) -
    Complex.I * (∫ v in (0 : ℝ)..δ, g (((x + δ : ℝ) : ℂ) + (v : ℂ) * Complex.I) /
      (((δ : ℝ) : ℂ) + (v : ℂ) * Complex.I))

private def outerBoxIntegral (g : ℂ → ℂ) (x R : ℝ) : ℂ :=
  (∫ u in (x - R)..(x + R), g ((u : ℂ) + (R : ℂ) * Complex.I) /
      (((u - x : ℝ) : ℂ) + (R : ℂ) * Complex.I)) -
    Complex.I * (∫ v in (0 : ℝ)..R, g (((x + R : ℝ) : ℂ) + (v : ℂ) * Complex.I) /
      (((R : ℝ) : ℂ) + (v : ℂ) * Complex.I)) +
    Complex.I * (∫ v in (0 : ℝ)..R, g (((x - R : ℝ) : ℂ) + (v : ℂ) * Complex.I) /
      (((-R : ℝ) : ℂ) + (v : ℂ) * Complex.I))

private lemma add_ofReal_mul_I_ne_zero {a b : ℝ} (h : a ≠ 0 ∨ b ≠ 0) :
    (a : ℂ) + (b : ℂ) * Complex.I ≠ 0 := by
  intro h0
  rcases h with ha | hb
  · have hre := congr_arg Complex.re h0
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, Complex.zero_re] at hre
    exact ha hre
  · have him := congr_arg Complex.im h0
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
      Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero, zero_add, Complex.zero_im] at him
    exact hb him

private lemma div_sub_re_im (g : ℂ → ℂ) (x a c v : ℝ) (hac : a - x = c) :
    g ((a : ℂ) + (v : ℂ) * Complex.I) / ((c : ℂ) + (v : ℂ) * Complex.I) =
      g ((a : ℂ) + (v : ℂ) * Complex.I) / (((a : ℂ) + (v : ℂ) * Complex.I) - (x : ℂ)) := by
  subst hac; congr 1; push_cast; ring

private lemma continuousOn_div_sub_of_im {g : ℂ → ℂ}
    (hg : ContinuousOn g {z : ℂ | 0 ≤ z.im}) (x : ℝ) {s : Set ℂ}
    (hs_im : ∀ z ∈ s, 0 ≤ z.im) (hs_ne : ∀ z ∈ s, z - (x : ℂ) ≠ 0) :
    ContinuousOn (fun z ↦ g z / (z - (x : ℂ))) s :=
  (hg.mono fun z hz ↦ hs_im z hz).div (continuous_id.sub continuous_const).continuousOn hs_ne

private lemma differentiableOn_div_sub_of_im_pos {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g {z : ℂ | 0 < z.im}) (x : ℝ) {s : Set ℂ}
    (hs_im : ∀ z ∈ s, 0 < z.im) :
    DifferentiableOn ℂ (fun z ↦ g z / (z - (x : ℂ))) s := by
  refine (hg.mono fun z hz ↦ hs_im z hz).div
    (differentiable_id.sub (differentiable_const _)).differentiableOn fun z hz h0 ↦ ?_
  have him := congr_arg Complex.im h0
  simp only [Complex.sub_im, Complex.ofReal_im, sub_zero, Complex.zero_im] at him
  linarith [hs_im z hz]

private lemma rect_div_sub_eq_zero {g : ℂ → ℂ}
    (hg_cont : ContinuousOn g {z : ℂ | 0 ≤ z.im})
    (hg_diff : DifferentiableOn ℂ g {z : ℂ | 0 < z.im})
    (x : ℝ) {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d) (hc : 0 ≤ c)
    (hne : x ∉ Set.Icc a b ∨ 0 < c) :
    let f : ℂ → ℂ := fun z ↦ g z / (z - (x : ℂ))
    (((∫ u in a..b, f ((u : ℂ) + (c : ℂ) * Complex.I)) -
        ∫ u in a..b, f ((u : ℂ) + (d : ℂ) * Complex.I)) +
      Complex.I * ∫ v in c..d, f ((b : ℂ) + (v : ℂ) * Complex.I)) -
      Complex.I * ∫ v in c..d, f ((a : ℂ) + (v : ℂ) * Complex.I) = 0 := by
  intro f
  have hc_rect := Complex.integral_boundary_rect_eq_zero_of_continuousOn_of_differentiableOn f
    ((a : ℂ) + (c : ℂ) * Complex.I) ((b : ℂ) + (d : ℂ) * Complex.I)
    (by
      refine continuousOn_div_sub_of_im hg_cont x (fun z hz ↦ ?_) (fun z hz h0 ↦ ?_)
      · rw [Complex.mem_reProdIm] at hz
        simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
          Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero, zero_add] at hz
        rw [Set.uIcc_of_le hcd, Set.mem_Icc] at hz; linarith [hz.2.1]
      · rw [Complex.mem_reProdIm] at hz
        simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
          Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, Complex.add_im,
          Complex.mul_im, zero_add] at hz
        rw [Set.uIcc_of_le hab, Set.uIcc_of_le hcd, Set.mem_Icc, Set.mem_Icc] at hz
        have hre := congr_arg Complex.re h0; have him := congr_arg Complex.im h0
        simp only [Complex.sub_re, Complex.ofReal_re, Complex.zero_re,
          Complex.sub_im, Complex.ofReal_im, sub_zero, Complex.zero_im] at hre him
        rcases hne with hx | _
        · exact hx ⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩
        · linarith [hz.2.1])
    (by
      refine differentiableOn_div_sub_of_im_pos hg_diff x fun z hz ↦ ?_
      rw [Complex.mem_reProdIm] at hz
      simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
        Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero, zero_add,
        min_eq_left hcd, max_eq_right hcd, Set.mem_Ioo] at hz
      linarith [hz.2.1])
  simpa only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
    Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, Complex.add_im,
    Complex.mul_im, zero_mul, Complex.ofReal_zero, zero_add, smul_eq_mul] using hc_rect

private lemma rect_decomposition {g : ℂ → ℂ}
    (hg_cont : ContinuousOn g {z : ℂ | 0 ≤ z.im})
    (hg_diff : DifferentiableOn ℂ g {z : ℂ | 0 < z.im})
    (x : ℝ) {δ R : ℝ} (hδ : 0 < δ) (hδR : δ < R) :
    (∫ y in (x - R)..(x - δ), g (y : ℂ) / ((y - x : ℝ) : ℂ)) +
      (∫ y in (x + δ)..(x + R), g (y : ℂ) / ((y - x : ℝ) : ℂ)) =
      -detourIntegral g x δ + outerBoxIntegral g x R := by
  let f : ℂ → ℂ := fun z ↦ g z / (z - (x : ℂ))
  have hc1 := rect_div_sub_eq_zero hg_cont hg_diff x (by linarith : x - R ≤ x - δ) hδ.le le_rfl
    (Or.inl fun hx ↦ by linarith [hx.2])
  have hc2 := rect_div_sub_eq_zero hg_cont hg_diff x (by linarith : x + δ ≤ x + R) hδ.le le_rfl
    (Or.inl fun hx ↦ by linarith [hx.1])
  have hc3 := rect_div_sub_eq_zero hg_cont hg_diff x (by linarith : x - R ≤ x + R) hδR.le hδ.le
    (Or.inr hδ)
  dsimp only at hc1 hc2 hc3
  simp only [Complex.ofReal_zero, zero_mul, add_zero] at hc1 hc2
  have hf_cont_δ : Continuous (fun u : ℝ ↦ f ((u : ℂ) + (δ : ℂ) * Complex.I)) :=
    (continuousOn_div_sub_of_im hg_cont x (s := {z : ℂ | z.im = δ})
      (fun _ hz ↦ by simp only [Set.mem_ofPred_eq] at hz; linarith)
      fun z hz h0 ↦ by
        simp only [Set.mem_ofPred_eq] at hz
        have him := congr_arg Complex.im h0
        simp only [Complex.sub_im, Complex.ofReal_im, sub_zero, Complex.zero_im] at him
        linarith).comp_continuous (by fun_prop) fun u ↦ by simp
  have hadj_u1 : (∫ u in (x - R)..(x + R), f ((u : ℂ) + (δ : ℂ) * Complex.I)) =
      (∫ u in (x - R)..(x - δ), f ((u : ℂ) + (δ : ℂ) * Complex.I)) +
        ∫ u in (x - δ)..(x + R), f ((u : ℂ) + (δ : ℂ) * Complex.I) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hf_cont_δ.intervalIntegrable _ _) (hf_cont_δ.intervalIntegrable _ _)).symm
  have hadj_u2 : (∫ u in (x - δ)..(x + R), f ((u : ℂ) + (δ : ℂ) * Complex.I)) =
      (∫ u in (x - δ)..(x + δ), f ((u : ℂ) + (δ : ℂ) * Complex.I)) +
        ∫ u in (x + δ)..(x + R), f ((u : ℂ) + (δ : ℂ) * Complex.I) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hf_cont_δ.intervalIntegrable _ _) (hf_cont_δ.intervalIntegrable _ _)).symm
  have hf_vert (c : ℝ) (hc : c ≠ 0) :
      ContinuousOn (fun v : ℝ ↦ f (((x + c : ℝ) : ℂ) + (v : ℂ) * Complex.I)) (Set.Icc 0 R) := by
    refine (continuousOn_div_sub_of_im hg_cont x
      (s := {z : ℂ | 0 ≤ z.im ∧ z.re = x + c}) (fun _ hz ↦ hz.1) fun z hz h0 ↦ ?_).comp
      (by fun_prop) fun v hv ↦ ⟨by simp [hv.1], by simp⟩
    simp only [Set.mem_ofPred_eq] at hz
    have hre := congr_arg Complex.re h0
    simp only [Complex.sub_re, Complex.ofReal_re, Complex.zero_re] at hre
    exact hc (by linarith [hz.2, hre])
  have hsub1 : Set.uIcc 0 δ ⊆ Set.Icc 0 R := by
    rw [Set.uIcc_of_le hδ.le]; exact Set.Icc_subset_Icc le_rfl hδR.le
  have hsub2 : Set.uIcc δ R ⊆ Set.Icc 0 R := by
    rw [Set.uIcc_of_le hδR.le]; exact Set.Icc_subset_Icc hδ.le le_rfl
  have hadj_v (c : ℝ) (hc : c ≠ 0) :
      (∫ v in (0 : ℝ)..R, f (((x + c : ℝ) : ℂ) + (v : ℂ) * Complex.I)) =
        (∫ v in (0 : ℝ)..δ, f (((x + c : ℝ) : ℂ) + (v : ℂ) * Complex.I)) +
          ∫ v in δ..R, f (((x + c : ℝ) : ℂ) + (v : ℂ) * Complex.I) :=
    (intervalIntegral.integral_add_adjacent_intervals
      ((hf_vert c hc).mono hsub1).intervalIntegrable
      ((hf_vert c hc).mono hsub2).intervalIntegrable).symm
  have hadj_vR := hadj_v R (by linarith)
  have hadj_vL := hadj_v (-R) (by linarith); simp only [← sub_eq_add_neg] at hadj_vL
  have hsum := congr_arg₂ (· + ·) (congr_arg₂ (· + ·) hc1 hc2) hc3
  rw [add_zero, add_zero, hadj_u1, hadj_u2] at hsum
  have hint_real {a b : ℝ} :
      (∫ y in a..b, g (y : ℂ) / ((y - x : ℝ) : ℂ)) = ∫ y in a..b, f (y : ℂ) :=
    intervalIntegral.integral_congr fun y _ ↦ by simp [f, Complex.ofReal_sub]
  have hint_vert (a c b : ℝ) (hac : a - x = c) :
      (∫ v in (0 : ℝ)..b, g ((a : ℂ) + (v : ℂ) * Complex.I) / ((c : ℂ) + (v : ℂ) * Complex.I)) =
        ∫ v in (0 : ℝ)..b, f ((a : ℂ) + (v : ℂ) * Complex.I) :=
    intervalIntegral.integral_congr fun v _ ↦ div_sub_re_im g x a c v hac
  have hint_hor (a b v : ℝ) :
      (∫ u in a..b, g ((u : ℂ) + (v : ℂ) * Complex.I) /
          (((u - x : ℝ) : ℂ) + (v : ℂ) * Complex.I)) =
        ∫ u in a..b, f ((u : ℂ) + (v : ℂ) * Complex.I) :=
    intervalIntegral.integral_congr fun u _ ↦ div_sub_re_im g x u (u - x) v rfl
  rw [hint_real, hint_real]
  simp only [detourIntegral, outerBoxIntegral,
    hint_vert (x - δ) (-δ) δ (by ring), hint_vert (x + δ) δ δ (by ring),
    hint_vert (x + R) R R (by ring), hint_vert (x - R) (-R) R (by ring),
    hint_hor (x - δ) (x + δ) δ, hint_hor (x - R) (x + R) R, hadj_vR, hadj_vL]
  linear_combination hsum

private lemma hasDerivAt_arctan_div {δ : ℝ} (hδ : δ ≠ 0) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Real.arctan (s / δ)) (δ / (t ^ 2 + δ ^ 2)) t := by
  refine ((Real.hasDerivAt_arctan (t / δ)).comp t ((hasDerivAt_id t).div_const δ)).congr_deriv ?_
  field_simp [hδ]; ring

private lemma detourIntegral_const_one (x : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    detourIntegral (fun _ ↦ 1) x δ = -Complex.I * (Real.pi : ℂ) := by
  unfold detourIntegral
  have hc_pm (c : ℝ) (hc : c ≠ 0) :
      Continuous (fun v : ℝ ↦ (1 : ℂ) / ((c : ℂ) + (v : ℂ) * Complex.I)) :=
    continuous_const.div (by fun_prop) fun _ ↦ add_ofReal_mul_I_ne_zero (Or.inl hc)
  have hsub :
      (∫ v in (0 : ℝ)..δ, (1 : ℂ) / (((-δ : ℝ) : ℂ) + (v : ℂ) * Complex.I)) -
        (∫ v in (0 : ℝ)..δ, (1 : ℂ) / (((δ : ℝ) : ℂ) + (v : ℂ) * Complex.I)) =
      ∫ v in (0 : ℝ)..δ, ((-2 * δ / (δ ^ 2 + v ^ 2) : ℝ) : ℂ) := by
    rw [← intervalIntegral.integral_sub
      ((hc_pm (-δ) (by linarith)).intervalIntegrable _ _) ((hc_pm δ hδ.ne').intervalIntegrable _ _)]
    refine intervalIntegral.integral_congr fun v _ ↦ ?_
    have hden1 : -(δ : ℂ) + (v : ℂ) * Complex.I ≠ 0 := by
      simpa using add_ofReal_mul_I_ne_zero (a := -δ) (b := v) (Or.inl (by linarith))
    have hden2 := add_ofReal_mul_I_ne_zero (a := δ) (b := v) (Or.inl hδ.ne')
    have hden3 : (δ : ℂ) ^ 2 + (v : ℂ) ^ 2 ≠ 0 := by
      rw [← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_add]
      exact Complex.ofReal_ne_zero.mpr (by positivity)
    have hmul : (-(δ : ℂ) + (v : ℂ) * Complex.I) * ((δ : ℂ) + (v : ℂ) * Complex.I) =
        -((δ : ℂ) ^ 2 + (v : ℂ) ^ 2) := by linear_combination (v : ℂ) ^ 2 * Complex.I_sq
    push_cast; rw [div_sub_div _ _ hden1 hden2, hmul]; field_simp [hden3]; ring
  have hint_vert : (∫ v in (0 : ℝ)..δ, -2 * δ / (δ ^ 2 + v ^ 2)) = -(Real.pi / 2) := by
    have hd : ∀ v ∈ Set.uIcc 0 δ,
        HasDerivAt (fun t : ℝ ↦ -2 * Real.arctan (t / δ)) (-2 * δ / (δ ^ 2 + v ^ 2)) v :=
      fun v _ ↦ by convert (hasDerivAt_arctan_div hδ.ne' v).const_mul (-2) using 1; ring
    have hc : Continuous (fun v : ℝ ↦ -2 * δ / (δ ^ 2 + v ^ 2)) :=
      continuous_const.div (by fun_prop) fun v ↦ ne_of_gt (by positivity)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable _ _),
      div_self hδ.ne', zero_div, Real.arctan_one, Real.arctan_zero]; ring
  have hvert :
      Complex.I * (∫ v in (0 : ℝ)..δ, (1 : ℂ) / (((-δ : ℝ) : ℂ) + (v : ℂ) * Complex.I)) -
        Complex.I * (∫ v in (0 : ℝ)..δ, (1 : ℂ) / (((δ : ℝ) : ℂ) + (v : ℂ) * Complex.I)) =
      -Complex.I * ((Real.pi / 2 : ℝ) : ℂ) := by
    rw [← mul_sub, hsub, intervalIntegral.integral_ofReal, hint_vert]; push_cast; ring
  have hshift :
      (∫ u in (x - δ)..(x + δ), (1 : ℂ) / (((u - x : ℝ) : ℂ) + (δ : ℂ) * Complex.I)) =
        ∫ s in (-δ)..δ, (1 : ℂ) / ((s : ℂ) + (δ : ℂ) * Complex.I) := by
    simpa [sub_sub_cancel_left, add_sub_cancel_left] using intervalIntegral.integral_comp_sub_right
      (a := x - δ) (b := x + δ) (fun s : ℝ ↦ (1 : ℂ) / ((s : ℂ) + (δ : ℂ) * Complex.I)) x
  have hsplit :
      (∫ s in (-δ)..δ, (1 : ℂ) / ((s : ℂ) + (δ : ℂ) * Complex.I)) =
        (∫ s in (-δ)..δ, ((s / (s ^ 2 + δ ^ 2) : ℝ) : ℂ)) -
          Complex.I * ∫ s in (-δ)..δ, ((δ / (s ^ 2 + δ ^ 2) : ℝ) : ℂ) := by
    have h1 : Continuous (fun s : ℝ ↦ ((s / (s ^ 2 + δ ^ 2) : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.comp
        (continuous_id.div (by fun_prop) fun s ↦ ne_of_gt (by positivity))
    have h2 : Continuous (fun s : ℝ ↦ Complex.I * ((δ / (s ^ 2 + δ ^ 2) : ℝ) : ℂ)) :=
      continuous_const.mul (Complex.continuous_ofReal.comp
        (continuous_const.div (by fun_prop) fun s ↦ ne_of_gt (by positivity)))
    rw [← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub (h1.intervalIntegrable _ _) (h2.intervalIntegrable _ _)]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    have hden_neg : (s : ℂ) - (δ : ℂ) * Complex.I ≠ 0 := by
      rw [sub_eq_add_neg, ← neg_mul, ← Complex.ofReal_neg]
      exact add_ofReal_mul_I_ne_zero (Or.inr (by linarith))
    have hmul : ((s : ℂ) + (δ : ℂ) * Complex.I) * ((s : ℂ) - (δ : ℂ) * Complex.I) =
        (s : ℂ) ^ 2 + (δ : ℂ) ^ 2 := by linear_combination -(δ : ℂ) ^ 2 * Complex.I_sq
    rw [← mul_div_mul_right (1 : ℂ) _ hden_neg, one_mul, hmul]; push_cast; ring
  have hodd : (∫ s in (-δ)..δ, s / (s ^ 2 + δ ^ 2)) = 0 := by
    have h := intervalIntegral.integral_comp_neg
      (fun s : ℝ ↦ s / (s ^ 2 + δ ^ 2)) (a := -δ) (b := δ)
    simp only [neg_neg, neg_div, neg_sq, intervalIntegral.integral_neg] at h; linarith
  have heven : (∫ s in (-δ)..δ, δ / (s ^ 2 + δ ^ 2)) = Real.pi / 2 := by
    have hc : Continuous (fun s : ℝ ↦ δ / (s ^ 2 + δ ^ 2)) :=
      continuous_const.div (by fun_prop) fun s ↦ ne_of_gt (by positivity)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s _ ↦ hasDerivAt_arctan_div hδ.ne' s) (hc.intervalIntegrable _ _),
      div_self hδ.ne', neg_div, div_self hδ.ne', Real.arctan_neg, Real.arctan_one]; ring
  have hhor : (∫ u in (x - δ)..(x + δ), (1 : ℂ) / (((u - x : ℝ) : ℂ) + (δ : ℂ) * Complex.I)) =
      -Complex.I * ((Real.pi / 2 : ℝ) : ℂ) := by
    rw [hshift, hsplit, intervalIntegral.integral_ofReal, intervalIntegral.integral_ofReal,
      hodd, heven, Complex.ofReal_zero, zero_sub]; ring
  rw [sub_eq_add_neg, add_right_comm, ← sub_eq_add_neg, hvert, hhor]; push_cast; ring

private lemma detourIntegral_tendsto {g : ℂ → ℂ} (hg : ContinuousOn g {z : ℂ | 0 ≤ z.im})
    (x : ℝ) :
    Tendsto (detourIntegral g x) (𝓝[>] 0) (𝓝 (-Complex.I * (Real.pi : ℂ) * g (x : ℂ))) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨r, hr, hball⟩ := Metric.continuousWithinAt_iff.mp (hg (x : ℂ) (by simp))
    (ε / 5) (by positivity)
  refine ⟨r / 3, by positivity, fun δ hδ_pos hδ_dist ↦ ?_⟩
  have hδ0 : 0 < δ := hδ_pos
  have hδr : δ < r / 3 := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hδ0] at hδ_dist; exact hδ_dist
  have hvert_int (c : ℝ) (hc : c ≠ 0) (h : ℂ → ℂ) (hh : ContinuousOn h {z : ℂ | 0 ≤ z.im}) :
      IntervalIntegrable (fun v : ℝ ↦ h (((x + c : ℝ) : ℂ) + (v : ℂ) * Complex.I) /
        (((c : ℝ) : ℂ) + (v : ℂ) * Complex.I)) volume 0 δ := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le hδ0.le]
    exact (hh.comp (by fun_prop) fun v hv ↦ by simp [hv.1]).div (by fun_prop) fun _ _ ↦
      add_ofReal_mul_I_ne_zero (Or.inl hc)
  have hhor_int (h : ℂ → ℂ) (hh : ContinuousOn h {z : ℂ | 0 ≤ z.im}) :
      IntervalIntegrable (fun u : ℝ ↦ h ((u : ℂ) + (δ : ℂ) * Complex.I) /
        (((u - x : ℝ) : ℂ) + (δ : ℂ) * Complex.I)) volume (x - δ) (x + δ) := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le (by linarith)]
    exact (hh.comp (by fun_prop) fun _ _ ↦ by simp [hδ0.le]).div (by fun_prop) fun _ _ ↦
      add_ofReal_mul_I_ne_zero (Or.inr hδ0.ne')
  have hrem : detourIntegral g x δ - (-Complex.I * (Real.pi : ℂ) * g (x : ℂ)) =
      detourIntegral (fun z ↦ g z - g (x : ℂ)) x δ := by
    rw [← mul_comm (g (x : ℂ)), ← detourIntegral_const_one x hδ0]
    unfold detourIntegral
    have hsplit_v (c : ℝ) (hc : c ≠ 0) :
        (∫ v in (0 : ℝ)..δ, g (((x + c : ℝ) : ℂ) + (v : ℂ) * Complex.I) /
            (((c : ℝ) : ℂ) + (v : ℂ) * Complex.I)) -
          g (x : ℂ) * ∫ v in (0 : ℝ)..δ, (1 : ℂ) / (((c : ℝ) : ℂ) + (v : ℂ) * Complex.I) =
          ∫ v in (0 : ℝ)..δ, (g (((x + c : ℝ) : ℂ) + (v : ℂ) * Complex.I) - g (x : ℂ)) /
            (((c : ℝ) : ℂ) + (v : ℂ) * Complex.I) := by
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub
        (hvert_int c hc g hg) ((hvert_int c hc (fun _ ↦ 1) continuousOn_const).const_mul _)]
      exact intervalIntegral.integral_congr fun _ _ ↦ by ring
    have hl := hsplit_v (-δ) (by linarith); simp only [← sub_eq_add_neg] at hl
    have hm :
        (∫ u in (x - δ)..(x + δ), g ((u : ℂ) + (δ : ℂ) * Complex.I) /
            (((u - x : ℝ) : ℂ) + (δ : ℂ) * Complex.I)) -
          g (x : ℂ) * ∫ u in (x - δ)..(x + δ),
            (1 : ℂ) / (((u - x : ℝ) : ℂ) + (δ : ℂ) * Complex.I) =
          ∫ u in (x - δ)..(x + δ), (g ((u : ℂ) + (δ : ℂ) * Complex.I) - g (x : ℂ)) /
            (((u - x : ℝ) : ℂ) + (δ : ℂ) * Complex.I) := by
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub
        (hhor_int g hg) ((hhor_int (fun _ ↦ 1) continuousOn_const).const_mul _)]
      exact intervalIntegral.integral_congr fun _ _ ↦ by ring
    linear_combination Complex.I * hl + hm - Complex.I * hsplit_v δ hδ0.ne'
  have hvert_bd {c : ℝ} (hc : |c| = δ) :
      ‖∫ v in (0 : ℝ)..δ, (g (((x + c : ℝ) : ℂ) + (v : ℂ) * Complex.I) - g (x : ℂ)) /
          (((c : ℝ) : ℂ) + (v : ℂ) * Complex.I)‖ ≤ ε / 5 := by
    have hnorm :
        ‖∫ v in (0 : ℝ)..δ, (g (((x + c : ℝ) : ℂ) + (v : ℂ) * Complex.I) - g (x : ℂ)) /
            (((c : ℝ) : ℂ) + (v : ℂ) * Complex.I)‖ ≤ ((ε / 5) / δ) * |δ - 0| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun v hv ↦ ?_
      rw [Set.uIoc_of_le hδ0.le, Set.mem_Ioc] at hv
      have hdist : dist (((x + c : ℝ) : ℂ) + (v : ℂ) * Complex.I) (x : ℂ) < r := by
        rw [Complex.dist_eq, show ((x + c : ℝ) : ℂ) + (v : ℂ) * Complex.I - (x : ℂ) =
          ((c : ℝ) : ℂ) + (v : ℂ) * Complex.I from by push_cast; ring]
        calc ‖((c : ℝ) : ℂ) + (v : ℂ) * Complex.I‖
          ≤ ‖(c : ℂ)‖ + ‖(v : ℂ) * Complex.I‖ := norm_add_le _ _
          _ = δ + v := by simp [Complex.norm_real, Complex.norm_I, hc, abs_of_pos hv.1]
          _ < r := by linarith [hv.2]
      have hnum : ‖g (((x + c : ℝ) : ℂ) + (v : ℂ) * Complex.I) - g (x : ℂ)‖ ≤ ε / 5 :=
        le_of_lt (by simpa [Complex.dist_eq] using hball (by simp [hv.1.le]) hdist)
      have hden : δ ≤ ‖((c : ℝ) : ℂ) + (v : ℂ) * Complex.I‖ := by
        simpa [hc] using Complex.abs_re_le_norm (((c : ℝ) : ℂ) + (v : ℂ) * Complex.I)
      rw [norm_div]; exact div_le_div₀ (by positivity) hnum hδ0 hden
    rwa [sub_zero, abs_of_pos hδ0, div_mul_cancel₀ _ hδ0.ne'] at hnorm
  have hb_l :
      ‖∫ v in (0 : ℝ)..δ, (g (((x - δ : ℝ) : ℂ) + (v : ℂ) * Complex.I) - g (x : ℂ)) /
          (((-δ : ℝ) : ℂ) + (v : ℂ) * Complex.I)‖ ≤ ε / 5 := by
    simpa only [← sub_eq_add_neg] using hvert_bd (c := -δ) (by rw [abs_neg, abs_of_pos hδ0])
  have hb_r := hvert_bd (c := δ) (abs_of_pos hδ0)
  have hb_m :
      ‖∫ u in (x - δ)..(x + δ), (g ((u : ℂ) + (δ : ℂ) * Complex.I) - g (x : ℂ)) /
          (((u - x : ℝ) : ℂ) + (δ : ℂ) * Complex.I)‖ ≤ 2 * (ε / 5) := by
    have hnorm :
        ‖∫ u in (x - δ)..(x + δ), (g ((u : ℂ) + (δ : ℂ) * Complex.I) - g (x : ℂ)) /
            (((u - x : ℝ) : ℂ) + (δ : ℂ) * Complex.I)‖ ≤ ((ε / 5) / δ) * |(x + δ) - (x - δ)| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun u hu ↦ ?_
      rw [Set.uIoc_of_le (by linarith : x - δ ≤ x + δ), Set.mem_Ioc] at hu
      have hab : |u - x| ≤ δ := abs_le.mpr ⟨by linarith [hu.1], by linarith [hu.2]⟩
      have hdist : dist ((u : ℂ) + (δ : ℂ) * Complex.I) (x : ℂ) < r := by
        rw [Complex.dist_eq, show (u : ℂ) + (δ : ℂ) * Complex.I - (x : ℂ) =
          ((u - x : ℝ) : ℂ) + (δ : ℂ) * Complex.I from by push_cast; ring]
        calc ‖((u - x : ℝ) : ℂ) + (δ : ℂ) * Complex.I‖
          ≤ ‖((u - x : ℝ) : ℂ)‖ + ‖(δ : ℂ) * Complex.I‖ := norm_add_le _ _
          _ = |u - x| + δ := by
            rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_I, mul_one,
              Complex.norm_real, Real.norm_eq_abs, abs_of_pos hδ0]
          _ < r := by linarith
      have hnum : ‖g ((u : ℂ) + (δ : ℂ) * Complex.I) - g (x : ℂ)‖ ≤ ε / 5 :=
        le_of_lt (by simpa [Complex.dist_eq] using hball (by simp [hδ0.le]) hdist)
      have hden : δ ≤ ‖((u - x : ℝ) : ℂ) + (δ : ℂ) * Complex.I‖ := by
        simpa [abs_of_pos hδ0] using
          Complex.abs_im_le_norm (((u - x : ℝ) : ℂ) + (δ : ℂ) * Complex.I)
      rw [norm_div]; exact div_le_div₀ (by positivity) hnum hδ0 hden
    rw [show |(x + δ) - (x - δ)| = 2 * δ by
      rw [show (x + δ) - (x - δ) = 2 * δ by ring, abs_of_pos (by positivity)]] at hnorm
    calc _ ≤ ((ε / 5) / δ) * (2 * δ) := hnorm
      _ = 2 * (ε / 5) := by field_simp [hδ0.ne']
  rw [Complex.dist_eq, hrem]; unfold detourIntegral
  refine lt_of_le_of_lt ((norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)) ?_
  simp only [norm_mul, Complex.norm_I, one_mul]; linarith

private lemma outerBoxIntegral_tendsto_zero_of_bounded_antideriv {G : ℂ → ℂ}
    (hG : ∀ z : ℂ, 0 ≤ z.im → DifferentiableAt ℂ G z)
    (hg_cont : ContinuousOn (deriv G) {z : ℂ | 0 ≤ z.im})
    (hM : ∃ M : ℝ, ∀ z : ℂ, 0 ≤ z.im → ‖G z‖ ≤ M) (x : ℝ) :
    Tendsto (outerBoxIntegral (deriv G) x) Filter.atTop (𝓝 0) := by
  obtain ⟨M, hM_bound⟩ := hM
  let M₀ : ℝ := max M 0
  have hM₀_nonneg : 0 ≤ M₀ := le_max_right M 0
  have hM₀_bound : ∀ z : ℂ, 0 ≤ z.im → ‖G z‖ ≤ M₀ :=
    fun z hz ↦ (hM_bound z hz).trans (le_max_left M 0)
  have hG_cont : ContinuousOn G {z : ℂ | 0 ≤ z.im} :=
    fun z hz ↦ (hG z hz).continuousAt.continuousWithinAt
  have hbound : ∀ R : ℝ, 1 ≤ R → ‖outerBoxIntegral (deriv G) x R‖ ≤ 10 * M₀ / R := by
    intro R hR1
    have hR : 0 < R := by linarith
    have htop :
        ‖∫ u in (x - R)..(x + R), deriv G ((u : ℂ) + (R : ℂ) * Complex.I) /
            (((u - x : ℝ) : ℂ) + (R : ℂ) * Complex.I)‖ ≤ 4 * M₀ / R := by
      let F : ℝ → ℂ :=
        fun u ↦ G ((u : ℂ) + (R : ℂ) * Complex.I) / (((u - x : ℝ) : ℂ) + (R : ℂ) * Complex.I)
      have hden_ne (u : ℝ) := add_ofReal_mul_I_ne_zero (a := u - x) (b := R) (Or.inr hR.ne')
      have hd (u : ℝ) :
          HasDerivAt F (deriv G ((u : ℂ) + (R : ℂ) * Complex.I) /
            (((u - x : ℝ) : ℂ) + (R : ℂ) * Complex.I) - G ((u : ℂ) + (R : ℂ) * Complex.I) /
              (((u - x : ℝ) : ℂ) + (R : ℂ) * Complex.I) ^ 2) u := by
        have harg : HasDerivAt (fun s : ℝ ↦ (s : ℂ) + (R : ℂ) * Complex.I) 1 u := by
          simpa using (HasDerivAt.ofReal_comp (hasDerivAt_id u)).add_const ((R : ℂ) * Complex.I)
        have hnum : HasDerivAt (fun s : ℝ ↦ G ((s : ℂ) + (R : ℂ) * Complex.I))
            (deriv G ((u : ℂ) + (R : ℂ) * Complex.I)) u := by
          simpa [Function.comp_def] using ((hG _ (by simp [hR.le])).hasDerivAt).scomp u harg
        have hden : HasDerivAt (fun s : ℝ ↦ ((s - x : ℝ) : ℂ) + (R : ℂ) * Complex.I) 1 u := by
          simpa using (HasDerivAt.ofReal_comp ((hasDerivAt_id u).sub_const x)).add_const
            ((R : ℂ) * Complex.I)
        refine (hnum.div hden (hden_ne u)).congr_deriv ?_; field_simp [hden_ne u]
      have hc1 : Continuous (fun u : ℝ ↦ deriv G ((u : ℂ) + (R : ℂ) * Complex.I) /
          (((u - x : ℝ) : ℂ) + (R : ℂ) * Complex.I)) :=
        (hg_cont.comp_continuous (by fun_prop) fun _ ↦ by simp [hR.le]).div (by fun_prop) hden_ne
      have hc2 : Continuous (fun u : ℝ ↦ G ((u : ℂ) + (R : ℂ) * Complex.I) /
          (((u - x : ℝ) : ℂ) + (R : ℂ) * Complex.I) ^ 2) :=
        (hG_cont.comp_continuous (by fun_prop) fun _ ↦ by simp [hR.le]).div (by fun_prop)
          fun u ↦ pow_ne_zero 2 (hden_ne u)
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := x - R) (b := x + R)
        (fun u _ ↦ hd u) ((hc1.sub hc2).intervalIntegrable _ _)
      rw [intervalIntegral.integral_sub (hc1.intervalIntegrable _ _)
        (hc2.intervalIntegrable _ _)] at hftc
      have hden_im (u : ℝ) : R ≤ ‖((u - x : ℝ) : ℂ) + (R : ℂ) * Complex.I‖ := by
        simpa [abs_of_pos hR] using Complex.abs_im_le_norm (((u - x : ℝ) : ℂ) + (R : ℂ) * Complex.I)
      have hF_bd (u : ℝ) : ‖F u‖ ≤ M₀ / R := by
        rw [show F u = _ from rfl, norm_div]
        exact div_le_div₀ hM₀_nonneg (hM₀_bound _ (by simp [hR.le])) hR (hden_im u)
      have hint2_bd := intervalIntegral.norm_integral_le_of_norm_le_const (a := x - R) (b := x + R)
        (C := M₀ / R ^ 2) (f := fun u : ℝ ↦ G ((u : ℂ) + (R : ℂ) * Complex.I) /
          (((u - x : ℝ) : ℂ) + (R : ℂ) * Complex.I) ^ 2) fun u _ ↦ by
        rw [norm_div, norm_pow]
        exact div_le_div₀ hM₀_nonneg (hM₀_bound _ (by simp [hR.le])) (sq_pos_of_pos hR)
          (sq_le_sq' (by linarith [hden_im u]) (hden_im u))
      rw [show |(x + R) - (x - R)| = 2 * R by
        rw [show (x + R) - (x - R) = 2 * R by ring, abs_of_pos (by positivity)]] at hint2_bd
      have hint2_bd' : ‖∫ u in (x - R)..(x + R), G ((u : ℂ) + (R : ℂ) * Complex.I) /
          (((u - x : ℝ) : ℂ) + (R : ℂ) * Complex.I) ^ 2‖ ≤ 2 * M₀ / R :=
        hint2_bd.trans_eq (by field_simp [hR.ne'])
      rw [show (∫ u in (x - R)..(x + R), deriv G ((u : ℂ) + (R : ℂ) * Complex.I) /
          (((u - x : ℝ) : ℂ) + (R : ℂ) * Complex.I)) = (F (x + R) - F (x - R)) +
          ∫ u in (x - R)..(x + R), G ((u : ℂ) + (R : ℂ) * Complex.I) /
            (((u - x : ℝ) : ℂ) + (R : ℂ) * Complex.I) ^ 2 from by linear_combination hftc]
      have htri := (norm_add_le (F (x + R) - F (x - R)) _).trans
        (add_le_add (norm_sub_le (F (x + R)) (F (x - R))) hint2_bd')
      rw [show (4 * M₀ / R : ℝ) = M₀ / R + M₀ / R + 2 * M₀ / R by ring]
      linarith [hF_bd (x + R), hF_bd (x - R)]
    have hvert (c : ℝ) (hc : |c| = R) :
        ‖Complex.I * ∫ v in (0 : ℝ)..R, deriv G (((x + c : ℝ) : ℂ) + (v : ℂ) * Complex.I) /
            (((c : ℝ) : ℂ) + (v : ℂ) * Complex.I)‖ ≤ 3 * M₀ / R := by
      let F : ℝ → ℂ := fun v ↦
        G (((x + c : ℝ) : ℂ) + (v : ℂ) * Complex.I) / (((c : ℝ) : ℂ) + (v : ℂ) * Complex.I)
      have hc_ne : c ≠ 0 := fun h0 ↦ by rw [h0, abs_zero] at hc; linarith
      have hden_ne (v : ℝ) := add_ofReal_mul_I_ne_zero (a := c) (b := v) (Or.inl hc_ne)
      have hd (v : ℝ) (hv : v ∈ Set.uIcc 0 R) :
          HasDerivAt F (Complex.I * (deriv G (((x + c : ℝ) : ℂ) + (v : ℂ) * Complex.I) /
              (((c : ℝ) : ℂ) + (v : ℂ) * Complex.I)) -
            Complex.I * (G (((x + c : ℝ) : ℂ) + (v : ℂ) * Complex.I) /
              (((c : ℝ) : ℂ) + (v : ℂ) * Complex.I) ^ 2)) v := by
        rw [Set.uIcc_of_le hR.le, Set.mem_Icc] at hv
        have harg : HasDerivAt (fun s : ℝ ↦ ((x + c : ℝ) : ℂ) + (s : ℂ) * Complex.I)
            Complex.I v := by
          simpa using ((HasDerivAt.ofReal_comp (hasDerivAt_id v)).mul_const Complex.I).const_add
            ((x + c : ℝ) : ℂ)
        have hnum : HasDerivAt (fun s : ℝ ↦ G (((x + c : ℝ) : ℂ) + (s : ℂ) * Complex.I))
            (Complex.I * deriv G (((x + c : ℝ) : ℂ) + (v : ℂ) * Complex.I)) v := by
          simpa [Function.comp_def, mul_comm] using
            ((hG _ (by simp [hv.1])).hasDerivAt).scomp v harg
        have hden : HasDerivAt (fun s : ℝ ↦ ((c : ℝ) : ℂ) + (s : ℂ) * Complex.I) Complex.I v := by
          simpa using ((HasDerivAt.ofReal_comp (hasDerivAt_id v)).mul_const Complex.I).const_add
            (c : ℂ)
        refine (hnum.div hden (hden_ne v)).congr_deriv ?_; field_simp [hden_ne v]
      have hcont1 : ContinuousOn (fun v : ℝ ↦ Complex.I * (deriv G (((x + c : ℝ) : ℂ) +
          (v : ℂ) * Complex.I) / (((c : ℝ) : ℂ) + (v : ℂ) * Complex.I))) (Set.uIcc 0 R) := by
        rw [Set.uIcc_of_le hR.le]
        exact continuousOn_const.mul ((hg_cont.comp (by fun_prop) fun v hv ↦ by
          simp [hv.1]).div (by fun_prop) fun v _ ↦ hden_ne v)
      have hcont2 : ContinuousOn (fun v : ℝ ↦ Complex.I * (G (((x + c : ℝ) : ℂ) +
          (v : ℂ) * Complex.I) / (((c : ℝ) : ℂ) + (v : ℂ) * Complex.I) ^ 2)) (Set.uIcc 0 R) := by
        rw [Set.uIcc_of_le hR.le]
        exact continuousOn_const.mul ((hG_cont.comp (by fun_prop) fun v hv ↦ by
          simp [hv.1]).div (by fun_prop) fun v _ ↦ pow_ne_zero 2 (hden_ne v))
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        (hcont1.sub hcont2).intervalIntegrable
      rw [intervalIntegral.integral_sub hcont1.intervalIntegrable hcont2.intervalIntegrable,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hftc
      have hden_re (v : ℝ) : R ≤ ‖((c : ℝ) : ℂ) + (v : ℂ) * Complex.I‖ := by
        simpa [hc] using Complex.abs_re_le_norm (((c : ℝ) : ℂ) + (v : ℂ) * Complex.I)
      have hF_bd {v : ℝ} (hv : 0 ≤ v) : ‖F v‖ ≤ M₀ / R := by
        rw [show F v = _ from rfl, norm_div]
        exact div_le_div₀ hM₀_nonneg (hM₀_bound _ (by simp [hv])) hR (hden_re v)
      have hint2_bd := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := R)
        (C := M₀ / R ^ 2) (f := fun v : ℝ ↦ G (((x + c : ℝ) : ℂ) + (v : ℂ) * Complex.I) /
          (((c : ℝ) : ℂ) + (v : ℂ) * Complex.I) ^ 2) fun v hv ↦ by
        rw [Set.uIoc_of_le hR.le, Set.mem_Ioc] at hv; rw [norm_div, norm_pow]
        exact div_le_div₀ hM₀_nonneg (hM₀_bound _ (by simp [hv.1.le])) (sq_pos_of_pos hR)
          (sq_le_sq' (by linarith [hden_re v]) (hden_re v))
      rw [sub_zero, abs_of_pos hR] at hint2_bd
      have hint2_bd' :
          ‖Complex.I * ∫ v in (0 : ℝ)..R, G (((x + c : ℝ) : ℂ) + (v : ℂ) * Complex.I) /
              (((c : ℝ) : ℂ) + (v : ℂ) * Complex.I) ^ 2‖ ≤ M₀ / R := by
        rw [norm_mul, Complex.norm_I, one_mul]
        exact hint2_bd.trans_eq (by field_simp [hR.ne'])
      rw [show Complex.I * (∫ v in (0 : ℝ)..R, deriv G (((x + c : ℝ) : ℂ) + (v : ℂ) * Complex.I) /
          (((c : ℝ) : ℂ) + (v : ℂ) * Complex.I)) = (F R - F 0) + Complex.I * ∫ v in (0 : ℝ)..R,
          G (((x + c : ℝ) : ℂ) + (v : ℂ) * Complex.I) / (((c : ℝ) : ℂ) + (v : ℂ) * Complex.I) ^ 2
          from by linear_combination hftc]
      have htri := (norm_add_le (F R - F 0) _).trans
        (add_le_add (norm_sub_le (F R) (F 0)) hint2_bd')
      rw [show (3 * M₀ / R : ℝ) = M₀ / R + M₀ / R + M₀ / R by ring]
      linarith [hF_bd hR.le, hF_bd le_rfl]
    have hvr := hvert R (abs_of_pos hR)
    have hvl := hvert (-R) (by rw [abs_neg, abs_of_pos hR])
    simp only [← sub_eq_add_neg] at hvl
    unfold outerBoxIntegral
    rw [show (10 * M₀ / R : ℝ) = 4 * M₀ / R + 3 * M₀ / R + 3 * M₀ / R by ring]
    exact (norm_add_le _ _).trans ((add_le_add (norm_sub_le _ _) le_rfl).trans (by linarith))
  refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero'
    (Eventually.of_forall fun _ ↦ norm_nonneg _) (eventually_atTop.mpr ⟨1, hbound⟩) ?_)
  exact tendsto_const_nhds.div_atTop tendsto_id

/-! ### Upper-half-plane evaluation and algebraic properties of `matsunoHilbertPV` -/

private lemma tendsto_matsunoHilbertPV_inner_of_bounded_upperHalfPlane {G : ℂ → ℂ}
    (hG : ∀ z : ℂ, 0 ≤ z.im → DifferentiableAt ℂ G z)
    (hg_cont : ContinuousOn (deriv G) {z : ℂ | 0 ≤ z.im}) (x : ℝ) {R : ℝ} (hR : 0 < R) :
    Tendsto
      (fun δ : ℝ ↦ (Real.pi : ℂ)⁻¹ *
        ((∫ y in (x - R)..(x - δ), deriv G (y : ℂ) / ((y - x : ℝ) : ℂ)) +
          (∫ y in (x + δ)..(x + R), deriv G (y : ℂ) / ((y - x : ℝ) : ℂ))))
      (𝓝[>] 0)
      (𝓝 (Complex.I * deriv G (x : ℂ) + (Real.pi : ℂ)⁻¹ * outerBoxIntegral (deriv G) x R)) := by
  have hG_open : DifferentiableOn ℂ G {z : ℂ | 0 < z.im} :=
    fun z hz ↦ (hG z (le_of_lt hz)).differentiableWithinAt
  have hg_diff : DifferentiableOn ℂ (deriv G) {z : ℂ | 0 < z.im} :=
    hG_open.deriv (isOpen_lt continuous_const Complex.continuous_im)
  have hlim_rhs : Tendsto (fun δ : ℝ ↦
        (Real.pi : ℂ)⁻¹ * (-detourIntegral (deriv G) x δ + outerBoxIntegral (deriv G) x R))
      (𝓝[>] 0)
      (𝓝 (Complex.I * deriv G (x : ℂ) + (Real.pi : ℂ)⁻¹ * outerBoxIntegral (deriv G) x R)) := by
    have h1 := ((detourIntegral_tendsto hg_cont x).neg.add_const
      (outerBoxIntegral (deriv G) x R)).const_mul (Real.pi : ℂ)⁻¹
    convert h1 using 2
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    field_simp [hpi]
  refine hlim_rhs.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT hR] with δ hδ
  rw [rect_decomposition hg_cont hg_diff x hδ.1 hδ.2]

theorem hasMatsunoHilbertPVAt_of_bounded_upperHalfPlane {G : ℂ → ℂ}
    (hG : ∀ z : ℂ, 0 ≤ z.im → DifferentiableAt ℂ G z)
    (hg_cont : ContinuousOn (deriv G) {z : ℂ | 0 ≤ z.im})
    (hM : ∃ M : ℝ, ∀ z : ℂ, 0 ≤ z.im → ‖G z‖ ≤ M) (x : ℝ) :
    HasMatsunoHilbertPVAt (fun y : ℝ ↦ deriv G (y : ℂ)) x (Complex.I * deriv G (x : ℂ)) := by
  refine ⟨eventually_atTop.mpr ⟨1, fun R hR ↦ ⟨Complex.I * deriv G (x : ℂ) +
    (Real.pi : ℂ)⁻¹ * outerBoxIntegral (deriv G) x R,
    tendsto_matsunoHilbertPV_inner_of_bounded_upperHalfPlane hG hg_cont x (by linarith)⟩⟩, ?_⟩
  have hout := ((outerBoxIntegral_tendsto_zero_of_bounded_antideriv hG hg_cont hM x).const_mul
    (Real.pi : ℂ)⁻¹).const_add (Complex.I * deriv G (x : ℂ))
  simp only [mul_zero, add_zero] at hout
  refine hout.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
  exact (tendsto_matsunoHilbertPV_inner_of_bounded_upperHalfPlane hG hg_cont x hR).limUnder_eq.symm

theorem matsunoHilbertPV_eq_I_mul_deriv_of_bounded_upperHalfPlane {G : ℂ → ℂ}
    (hG : ∀ z : ℂ, 0 ≤ z.im → DifferentiableAt ℂ G z)
    (hg_cont : ContinuousOn (deriv G) {z : ℂ | 0 ≤ z.im})
    (hM : ∃ M : ℝ, ∀ z : ℂ, 0 ≤ z.im → ‖G z‖ ≤ M) (x : ℝ) :
    matsunoHilbertPV (fun y : ℝ ↦ deriv G (y : ℂ)) x = Complex.I * deriv G (x : ℂ) :=
  (hasMatsunoHilbertPVAt_of_bounded_upperHalfPlane hG hg_cont hM x).eq

theorem hasMatsunoHilbertPVAt_of_analyticOn_bounded_upperHalfPlane {G : ℂ → ℂ} {U : Set ℂ}
    (hU_open : IsOpen U) (hU_sub : {z : ℂ | 0 ≤ z.im} ⊆ U) (hG : DifferentiableOn ℂ G U)
    (hM : ∃ M : ℝ, ∀ z : ℂ, 0 ≤ z.im → ‖G z‖ ≤ M) (x : ℝ) :
    HasMatsunoHilbertPVAt (fun y : ℝ ↦ deriv G (y : ℂ)) x (Complex.I * deriv G (x : ℂ)) :=
  hasMatsunoHilbertPVAt_of_bounded_upperHalfPlane
    (fun _ hz ↦ hG.differentiableAt (hU_open.mem_nhds (hU_sub hz)))
    ((hG.deriv hU_open).continuousOn.mono hU_sub) hM x

theorem hasMatsunoHilbertPVAt_zero (x : ℝ) : HasMatsunoHilbertPVAt (fun _ ↦ 0) x 0 := by
  have h0 : ∀ R δ : ℝ, (Real.pi : ℂ)⁻¹ *
      ((∫ y in (x - R)..(x - δ), (0 : ℂ) / ((y - x : ℝ) : ℂ)) +
        (∫ y in (x + δ)..(x + R), (0 : ℂ) / ((y - x : ℝ) : ℂ))) = 0 := fun R δ ↦ by simp
  have hc : Tendsto (fun _ : ℝ ↦ (0 : ℂ)) (𝓝[>] 0) (𝓝 0) := tendsto_const_nhds
  refine ⟨Eventually.of_forall fun _ ↦ ⟨0, by simp only [h0]; exact tendsto_const_nhds⟩, ?_⟩
  simp only [h0, hc.limUnder_eq]; exact tendsto_const_nhds

theorem matsunoHilbertPV_zero (x : ℝ) : matsunoHilbertPV (fun _ ↦ 0) x = 0 :=
  (hasMatsunoHilbertPVAt_zero x).eq

private lemma intervalIntegrable_div_sub_left {u : ℝ → ℂ} (hu : Continuous u) (x : ℝ)
    {δ R : ℝ} (hδ : 0 < δ) (hδR : δ < R) :
    IntervalIntegrable (fun y ↦ u y / ((y - x : ℝ) : ℂ)) volume (x - R) (x - δ) := by
  refine (hu.continuousOn.div (by fun_prop) fun y hy h0 ↦ ?_).intervalIntegrable
  rw [Set.uIcc_of_le (by linarith), Set.mem_Icc] at hy
  have hre : y - x = 0 := Complex.ofReal_injective (by simpa using h0); linarith [hy.2]

private lemma intervalIntegrable_div_sub_right {u : ℝ → ℂ} (hu : Continuous u) (x : ℝ)
    {δ R : ℝ} (hδ : 0 < δ) (hδR : δ < R) :
    IntervalIntegrable (fun y ↦ u y / ((y - x : ℝ) : ℂ)) volume (x + δ) (x + R) := by
  refine (hu.continuousOn.div (by fun_prop) fun y hy h0 ↦ ?_).intervalIntegrable
  rw [Set.uIcc_of_le (by linarith), Set.mem_Icc] at hy
  have hre : y - x = 0 := Complex.ofReal_injective (by simpa using h0); linarith [hy.1]

private lemma intervalIntegral_star {a b : ℝ} {f : ℝ → ℂ} (hf : IntervalIntegrable f volume a b) :
    (∫ y in a..b, star (f y)) = star (∫ y in a..b, f y) := by
  have hconj := Complex.conjCLE.toContinuousLinearMap.intervalIntegral_comp_comm hf
  simp only [ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply, ← Complex.star_def] at hconj
  exact hconj

private lemma hasMatsunoHilbertPVAt_of_tendsto {u : ℝ → ℂ} {x : ℝ} {L : ℂ}
    {F : ℝ → ℂ} (hF : Tendsto F Filter.atTop (𝓝 L))
    (hinner : ∀ᶠ R in Filter.atTop,
      Tendsto (fun δ : ℝ ↦ (Real.pi : ℂ)⁻¹ *
        ((∫ y in (x - R)..(x - δ), u y / ((y - x : ℝ) : ℂ)) +
          (∫ y in (x + δ)..(x + R), u y / ((y - x : ℝ) : ℂ)))) (𝓝[>] 0) (𝓝 (F R))) :
    HasMatsunoHilbertPVAt u x L := by
  refine ⟨hinner.mono fun R hLR ↦ ⟨F R, hLR⟩, hF.congr' ?_⟩
  exact hinner.mono fun R hLR ↦ hLR.limUnder_eq.symm

theorem hasMatsunoHilbertPVAt_star {u : ℝ → ℂ} {x : ℝ} {L : ℂ} (hu : Continuous u)
    (h : HasMatsunoHilbertPVAt u x L) :
    HasMatsunoHilbertPVAt (fun y ↦ star (u y)) x (star L) := by
  refine hasMatsunoHilbertPVAt_of_tendsto ((continuous_star.continuousAt.tendsto).comp h.2) ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ), h.1] with R hR ⟨L_R, hLR⟩
  have hL_star := (continuous_star.continuousAt.tendsto).comp hLR
  rw [Function.comp_apply, hLR.limUnder_eq]
  refine hL_star.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT hR] with δ hδ
  have hl : (∫ y in (x - R)..(x - δ), star (u y) / ((y - x : ℝ) : ℂ)) =
      star (∫ y in (x - R)..(x - δ), u y / ((y - x : ℝ) : ℂ)) := by
    rw [← intervalIntegral_star (intervalIntegrable_div_sub_left hu x hδ.1 hδ.2)]
    exact intervalIntegral.integral_congr fun _ _ ↦ by
      simp only [star_div₀, Complex.star_def, Complex.conj_ofReal]
  have hr : (∫ y in (x + δ)..(x + R), star (u y) / ((y - x : ℝ) : ℂ)) =
      star (∫ y in (x + δ)..(x + R), u y / ((y - x : ℝ) : ℂ)) := by
    rw [← intervalIntegral_star (intervalIntegrable_div_sub_right hu x hδ.1 hδ.2)]
    exact intervalIntegral.integral_congr fun _ _ ↦ by
      simp only [star_div₀, Complex.star_def, Complex.conj_ofReal]
  rw [Function.comp_apply, hl, hr, star_mul, star_add, mul_comm]
  simp only [Complex.star_def, Complex.conj_inv, Complex.conj_ofReal]

theorem matsunoHilbertPV_star {u : ℝ → ℂ} {x : ℝ} {L : ℂ} (hu : Continuous u)
    (h : HasMatsunoHilbertPVAt u x L) :
    matsunoHilbertPV (fun y ↦ star (u y)) x = star (matsunoHilbertPV u x) := by
  rw [(hasMatsunoHilbertPVAt_star hu h).eq, h.eq]

theorem hasMatsunoHilbertPVAt_const_mul {u : ℝ → ℂ} {x : ℝ} {L : ℂ} (c : ℂ)
    (h : HasMatsunoHilbertPVAt u x L) :
    HasMatsunoHilbertPVAt (fun y ↦ c * u y) x (c * L) := by
  refine hasMatsunoHilbertPVAt_of_tendsto (h.2.const_mul c) ?_
  filter_upwards [h.1] with R ⟨L_R, hLR⟩
  rw [hLR.limUnder_eq]
  refine (hLR.const_mul c).congr fun δ ↦ ?_
  have hl : (∫ y in (x - R)..(x - δ), (c * u y) / ((y - x : ℝ) : ℂ)) =
      c * ∫ y in (x - R)..(x - δ), u y / ((y - x : ℝ) : ℂ) := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun _ _ ↦ by ring
  have hr : (∫ y in (x + δ)..(x + R), (c * u y) / ((y - x : ℝ) : ℂ)) =
      c * ∫ y in (x + δ)..(x + R), u y / ((y - x : ℝ) : ℂ) := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun _ _ ↦ by ring
  rw [hl, hr]; ring

theorem matsunoHilbertPV_const_mul {u : ℝ → ℂ} {x : ℝ} {L : ℂ} (c : ℂ)
    (h : HasMatsunoHilbertPVAt u x L) :
    matsunoHilbertPV (fun y ↦ c * u y) x = c * matsunoHilbertPV u x := by
  rw [(hasMatsunoHilbertPVAt_const_mul c h).eq, h.eq]

theorem hasMatsunoHilbertPVAt_add {u v : ℝ → ℂ} {x : ℝ} {Lu Lv : ℂ}
    (hu : Continuous u) (hv : Continuous v)
    (h1 : HasMatsunoHilbertPVAt u x Lu) (h2 : HasMatsunoHilbertPVAt v x Lv) :
    HasMatsunoHilbertPVAt (fun y ↦ u y + v y) x (Lu + Lv) := by
  refine hasMatsunoHilbertPVAt_of_tendsto (h1.2.add h2.2) ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ), h1.1, h2.1] with R hR ⟨L1, hL1⟩ ⟨L2, hL2⟩
  rw [hL1.limUnder_eq, hL2.limUnder_eq]
  refine (hL1.add hL2).congr' ?_
  filter_upwards [Ioo_mem_nhdsGT hR] with δ hδ
  have hl : (∫ y in (x - R)..(x - δ), (u y + v y) / ((y - x : ℝ) : ℂ)) =
      (∫ y in (x - R)..(x - δ), u y / ((y - x : ℝ) : ℂ)) +
        ∫ y in (x - R)..(x - δ), v y / ((y - x : ℝ) : ℂ) := by
    rw [← intervalIntegral.integral_add (intervalIntegrable_div_sub_left hu x hδ.1 hδ.2)
      (intervalIntegrable_div_sub_left hv x hδ.1 hδ.2)]
    exact intervalIntegral.integral_congr fun _ _ ↦ by ring
  have hr : (∫ y in (x + δ)..(x + R), (u y + v y) / ((y - x : ℝ) : ℂ)) =
      (∫ y in (x + δ)..(x + R), u y / ((y - x : ℝ) : ℂ)) +
        ∫ y in (x + δ)..(x + R), v y / ((y - x : ℝ) : ℂ) := by
    rw [← intervalIntegral.integral_add (intervalIntegrable_div_sub_right hu x hδ.1 hδ.2)
      (intervalIntegrable_div_sub_right hv x hδ.1 hδ.2)]
    exact intervalIntegral.integral_congr fun _ _ ↦ by ring
  rw [hl, hr]; ring

theorem matsunoHilbertPV_add {u v : ℝ → ℂ} {x : ℝ} {Lu Lv : ℂ}
    (hu : Continuous u) (hv : Continuous v)
    (h1 : HasMatsunoHilbertPVAt u x Lu) (h2 : HasMatsunoHilbertPVAt v x Lv) :
    matsunoHilbertPV (fun y ↦ u y + v y) x = matsunoHilbertPV u x + matsunoHilbertPV v x := by
  rw [(hasMatsunoHilbertPVAt_add hu hv h1 h2).eq, h1.eq, h2.eq]

theorem hasMatsunoHilbertPVAt_sub {u v : ℝ → ℂ} {x : ℝ} {Lu Lv : ℂ}
    (hu : Continuous u) (hv : Continuous v)
    (h1 : HasMatsunoHilbertPVAt u x Lu) (h2 : HasMatsunoHilbertPVAt v x Lv) :
    HasMatsunoHilbertPVAt (fun y ↦ u y - v y) x (Lu - Lv) := by
  rw [show (fun y ↦ u y - v y) = fun y ↦ u y + (-1 : ℂ) * v y from funext fun y ↦ by ring,
    show Lu - Lv = Lu + (-1 : ℂ) * Lv by ring]
  exact hasMatsunoHilbertPVAt_add hu (continuous_const.mul hv) h1
    (hasMatsunoHilbertPVAt_const_mul (-1 : ℂ) h2)

theorem matsunoHilbertPV_sub {u v : ℝ → ℂ} {x : ℝ} {Lu Lv : ℂ}
    (hu : Continuous u) (hv : Continuous v)
    (h1 : HasMatsunoHilbertPVAt u x Lu) (h2 : HasMatsunoHilbertPVAt v x Lv) :
    matsunoHilbertPV (fun y ↦ u y - v y) x = matsunoHilbertPV u x - matsunoHilbertPV v x := by
  rw [(hasMatsunoHilbertPVAt_sub hu hv h1 h2).eq, h1.eq, h2.eq]

/-! ### Uniform upper-half-plane bound for `f_z / f` -/

private lemma hasDerivAt_det_complex {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : ℂ → Matrix ι ι ℂ} {M' : Matrix ι ι ℂ} {z₀ : ℂ}
    (hM : ∀ j k, HasDerivAt (fun z ↦ M z j k) (M' j k) z₀) :
    HasDerivAt (fun z ↦ (M z).det)
      (∑ j : ι, ∑ k : ι, M' j k * (M z₀).adjugate k j) z₀ := by
  have hdet_eq : (fun z ↦ (M z).det) =
      fun z ↦ ∑ σ : Equiv.Perm ι, (Equiv.Perm.sign σ : ℂ) * ∏ i : ι, M z (σ i) i := by
    funext z; rw [Matrix.det_apply]
    refine Finset.sum_congr rfl fun σ _ ↦ by rw [Units.smul_def, zsmul_eq_mul]
  have hprod (σ : Equiv.Perm ι) :
      HasDerivAt (fun z ↦ ∏ i : ι, M z (σ i) i)
        (∑ k : ι, M' (σ k) k * ∏ j ∈ Finset.univ.erase k, M z₀ (σ j) j) z₀ := by
    have hgen : ∀ (S : Finset ι),
        HasDerivAt (fun z ↦ ∏ i ∈ S, M z (σ i) i)
          (∑ k ∈ S, M' (σ k) k * ∏ j ∈ S.erase k, M z₀ (σ j) j) z₀ := by
      intro S; induction S using Finset.induction_on with
      | empty => simpa using hasDerivAt_const z₀ (1 : ℂ)
      | @insert a S ha ih =>
        rw [show (fun z ↦ ∏ i ∈ insert a S, M z (σ i) i) =
          fun z ↦ M z (σ a) a * ∏ i ∈ S, M z (σ i) i from funext fun z ↦ Finset.prod_insert ha]
        convert (hM (σ a) a).fun_mul ih using 1
        rw [Finset.sum_insert ha, Finset.erase_insert ha, Finset.mul_sum]
        congr 1; refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hne : a ≠ k := fun h ↦ ha (h ▸ hk)
        rw [Finset.erase_insert_of_ne hne,
          Finset.prod_insert fun h ↦ ha (Finset.mem_of_mem_erase h)]; ring
    exact hgen Finset.univ
  have hsum : HasDerivAt
      (fun z ↦ ∑ σ : Equiv.Perm ι, (Equiv.Perm.sign σ : ℂ) * ∏ i : ι, M z (σ i) i)
      (∑ σ : Equiv.Perm ι, (Equiv.Perm.sign σ : ℂ) *
        ∑ k : ι, M' (σ k) k * ∏ j ∈ Finset.univ.erase k, M z₀ (σ j) j) z₀ :=
    HasDerivAt.fun_sum fun σ _ ↦ (hprod σ).const_mul _
  rw [hdet_eq]
  convert hsum using 1
  calc
    ∑ j : ι, ∑ k : ι, M' j k * (M z₀).adjugate k j
      = ∑ k : ι, ∑ j : ι, M' j k * ((M z₀).updateRow j (Pi.single k 1)).det := by
          rw [Finset.sum_comm]; simp_rw [Matrix.adjugate_apply]
    _ = ∑ k : ι, ∑ j : ι, M' j k *
          ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm ι ↦ σ k = j),
            (Equiv.Perm.sign σ : ℂ) * ∏ i ∈ Finset.univ.erase k, M z₀ (σ i) i := by
          refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          congr 1; rw [Matrix.det_apply]
          have hterm (σ : Equiv.Perm ι) :
              (Equiv.Perm.sign σ • ∏ i : ι, ((M z₀).updateRow j (Pi.single k 1)) (σ i) i : ℂ) =
              if σ k = j then (Equiv.Perm.sign σ : ℂ) * ∏ i ∈ Finset.univ.erase k, M z₀ (σ i) i
              else 0 := by
            rw [Units.smul_def, zsmul_eq_mul,
              ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]
            simp only [Matrix.updateRow_apply]
            by_cases hσ : σ k = j
            · simp only [hσ, ↓reduceIte, Pi.single_eq_same, one_mul]; congr 1
              exact Finset.prod_congr rfl fun i hi ↦ by
                simp [hσ ▸ σ.injective.ne (Finset.ne_of_mem_erase hi)]
            · simp only [hσ, ↓reduceIte]
              have hne_symm : k ≠ σ.symm j := fun h ↦ hσ (h ▸ Equiv.apply_symm_apply σ j)
              exact mul_eq_zero_of_right _ (mul_eq_zero_of_right _ (Finset.prod_eq_zero
                (Finset.mem_erase.mpr ⟨hne_symm.symm, Finset.mem_univ (σ.symm j)⟩)
                (by simp [hne_symm.symm])))
          simp_rw [hterm, Finset.sum_ite, Finset.sum_const_zero, add_zero]
    _ = ∑ k : ι, ∑ σ : Equiv.Perm ι, M' (σ k) k *
          ((Equiv.Perm.sign σ : ℂ) * ∏ i ∈ Finset.univ.erase k, M z₀ (σ i) i) :=
          Finset.sum_congr rfl fun k _ ↦ by
            rw [← Finset.sum_fiberwise (g := fun σ : Equiv.Perm ι ↦ σ k) (s := Finset.univ)]
            exact Finset.sum_congr rfl fun j _ ↦ by
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun σ hσ ↦ by rw [(Finset.mem_filter.mp hσ).2]
    _ = ∑ σ : Equiv.Perm ι, (Equiv.Perm.sign σ : ℂ) *
          ∑ k : ι, M' (σ k) k * ∏ i ∈ Finset.univ.erase k, M z₀ (σ i) i := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun σ _ ↦ by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring

private lemma hasDerivAt_tauFComplex {N : ℕ} [NeZero N] (P : NPhaseParams N) (z : ℂ) (t : ℝ) :
    HasDerivAt (fun w : ℂ ↦ tauFComplex P w t)
      (-Complex.I * ∑ j : Fin N, ((P.p j - P.q j : ℝ) : ℂ) *
        zetaEntryComplex P j z t * (matrixFComplex P z t).adjugate j j) z := by
  have hζ (j : Fin N) : HasDerivAt (fun w : ℂ ↦ zetaEntryComplex P j w t)
      (-Complex.I * ((P.p j - P.q j : ℝ) : ℂ) * zetaEntryComplex P j z t) z := by
    have hθ : HasDerivAt (fun w : ℂ ↦ -Complex.I * phaseThetaComplex P j w t + (deltaParam P j : ℂ))
        (-Complex.I * ((P.p j - P.q j : ℝ) : ℂ)) z := by
      have h1 : HasDerivAt (fun w : ℂ ↦ phaseThetaComplex P j w t)
          ((P.p j - P.q j : ℝ) : ℂ) z := by
        simpa [phaseThetaComplex_def] using
          (((hasDerivAt_id z).sub_const _).sub_const _).const_mul ((P.p j - P.q j : ℝ) : ℂ)
      simpa using (h1.const_mul (-Complex.I)).add_const (deltaParam P j : ℂ)
    have hfn : (fun w : ℂ ↦ zetaEntryComplex P j w t) = fun w ↦
        Complex.exp (-Complex.I * phaseThetaComplex P j w t + (deltaParam P j : ℂ)) /
          ((P.p j - P.q j : ℝ) : ℂ) := funext fun w ↦ zetaEntryComplex_def P j w t
    rw [hfn]; refine (hθ.cexp.div_const ((P.p j - P.q j : ℝ) : ℂ)).congr_deriv ?_
    rw [zetaEntryComplex_def]; ring
  have hM (j k : Fin N) : HasDerivAt (fun w : ℂ ↦ matrixFComplex P w t j k) (if j = k then
      -Complex.I * ((P.p j - P.q j : ℝ) : ℂ) * zetaEntryComplex P j z t else 0) z := by
    by_cases hjk : j = k
    · subst hjk
      convert (hζ j).add_const (1 / ((P.p j - P.q j : ℝ) : ℂ)) using 1
      · ext w; simp [matrixFComplex_def]
      · simp
    · convert hasDerivAt_const z (1 / ((P.p j - P.q k : ℝ) : ℂ)) using 1
      · ext w; simp [matrixFComplex_def, hjk]
      · simp [hjk]
  rw [show (fun w : ℂ ↦ tauFComplex P w t) = fun w ↦ (matrixFComplex P w t).det from
    funext fun w ↦ tauFComplex_def P w t]
  refine (hasDerivAt_det_complex hM).congr_deriv ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]; ring

private def scaledMatrixA {N : ℕ} (P : NPhaseParams N) (α : Fin N → ℂ) :
    Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun j k ↦ (if j = k then 1 else 0) + α j / ((P.p j - P.q k : ℝ) : ℂ)

private lemma continuous_scaledMatrixA_det {N : ℕ} (P : NPhaseParams N) :
    Continuous (fun α : Fin N → ℂ ↦ (scaledMatrixA P α).det) := by
  simp only [Matrix.det_apply]
  refine continuous_finsetSum _ fun σ _ ↦ Continuous.const_smul ?_ _
  refine continuous_finsetProd _ fun i _ ↦ ?_
  simp only [scaledMatrixA, Matrix.of_apply]
  exact continuous_const.add ((continuous_apply (σ i)).div_const _)

private lemma continuous_scaledMatrixA_adjugate_diag {N : ℕ} (P : NPhaseParams N) (j : Fin N) :
    Continuous (fun α : Fin N → ℂ ↦ (scaledMatrixA P α).adjugate j j) := by
  simp only [Matrix.adjugate_apply, Matrix.det_apply]
  refine continuous_finsetSum _ fun σ _ ↦ Continuous.const_smul ?_ _
  refine continuous_finsetProd _ fun i _ ↦ ?_
  by_cases hσ : σ i = j
  · simp only [hσ, Matrix.updateRow_self]; exact continuous_const
  · simp only [Matrix.updateRow_ne hσ, scaledMatrixA, Matrix.of_apply]
    exact continuous_const.add ((continuous_apply (σ i)).div_const _)

private lemma tauFLogDeriv_eq_sum_scaledMatrixA {N : ℕ} [NeZero N] {P : NPhaseParams N}
    (hP : IsAdmissibleNPhaseParams P) {z : ℂ} (_hz : 0 ≤ z.im) (t : ℝ) :
    let α : Fin N → ℂ := fun j ↦ (zetaEntryComplex P j z t)⁻¹
    deriv (fun w : ℂ ↦ tauFComplex P w t) z / tauFComplex P z t =
      -Complex.I * ∑ j : Fin N, ((P.p j - P.q j : ℝ) : ℂ) *
        ((scaledMatrixA P α).adjugate j j / (scaledMatrixA P α).det) := by
  intro α
  let ζ : Fin N → ℂ := fun j ↦ zetaEntryComplex P j z t
  have hζ_ne (j : Fin N) : ζ j ≠ 0 := by
    dsimp only [ζ]; rw [zetaEntryComplex_def]
    exact div_ne_zero (Complex.exp_ne_zero _) (Complex.ofReal_ne_zero.mpr (hP.p_sub_q_ne_zero j j))
  have hF_fac : matrixFComplex P z t = Matrix.diagonal ζ * scaledMatrixA P α := by
    ext j k
    simp only [matrixFComplex_def, Matrix.of_apply, Matrix.diagonal_mul, scaledMatrixA, ζ, α]
    rw [mul_add, mul_ite, mul_one, mul_zero, ← mul_div_assoc, mul_inv_cancel₀ (hζ_ne j)]
  have hdet_fac : tauFComplex P z t = (∏ r : Fin N, ζ r) * (scaledMatrixA P α).det := by
    rw [tauFComplex_def, hF_fac, Matrix.det_mul, Matrix.det_diagonal]
  have hadj_fac (j : Fin N) :
      ζ j * (matrixFComplex P z t).adjugate j j =
        (∏ r : Fin N, ζ r) * (scaledMatrixA P α).adjugate j j := by
    have hupd : (matrixFComplex P z t).updateRow j (Pi.single j 1) =
        Matrix.diagonal (Function.update ζ j 1) *
          ((scaledMatrixA P α).updateRow j (Pi.single j 1)) := by
      ext r c; simp only [Matrix.diagonal_mul, Matrix.updateRow_apply]
      by_cases hr : r = j
      · subst hr; simp [Function.update_self]
      · simp only [hr, ↓reduceIte, Function.update_of_ne hr]; rw [hF_fac, Matrix.diagonal_mul]
    rw [Matrix.adjugate_apply, hupd, Matrix.det_mul, Matrix.det_diagonal, ← Matrix.adjugate_apply]
    have hprod_upd : (∏ r : Fin N, Function.update ζ j 1 r) = ∏ r ∈ Finset.univ.erase j, ζ r := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j), Function.update_self, one_mul]
      refine Finset.prod_congr rfl fun r hr ↦ Function.update_of_ne (Finset.ne_of_mem_erase hr) _ _
    rw [hprod_upd, ← mul_assoc, ← Finset.mul_prod_erase Finset.univ ζ (Finset.mem_univ j)]
  have hprod_ne : (∏ r : Fin N, ζ r) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun r _ ↦ hζ_ne r
  rw [(hasDerivAt_tauFComplex P z t).deriv, Finset.mul_sum, Finset.sum_div, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  calc (-Complex.I * (((P.p j - P.q j : ℝ) : ℂ) * ζ j * (matrixFComplex P z t).adjugate j j)) /
        tauFComplex P z t
    _ = -Complex.I * (((P.p j - P.q j : ℝ) : ℂ) *
          ((ζ j * (matrixFComplex P z t).adjugate j j) / tauFComplex P z t)) := by ring
    _ = -Complex.I * (((P.p j - P.q j : ℝ) : ℂ) *
          ((scaledMatrixA P α).adjugate j j / (scaledMatrixA P α).det)) := by
          rw [hadj_fac j, hdet_fac, mul_div_mul_left _ _ hprod_ne]

private def alphaModel {N : ℕ} [NeZero N] (P : NPhaseParams N) (u : Fin N → ℂ) (y : ℝ)
    (j : Fin N) : ℂ :=
  ((P.p j - P.q j : ℝ) : ℂ) *
    ((Real.exp (-deltaParam P j - (P.p j - P.q j) * y) : ℝ) : ℂ) * u j

private lemma continuous_alphaModel {N : ℕ} [NeZero N] (P : NPhaseParams N) :
    Continuous (fun p : (Fin N → ℂ) × ℝ ↦ alphaModel P p.1 p.2) :=
  continuous_pi fun j ↦
    (continuous_const.mul (Complex.continuous_ofReal.comp
      (Real.continuous_exp.comp (continuous_const.sub (continuous_const.mul continuous_snd))))).mul
      ((continuous_apply j).comp continuous_fst)

private lemma det_scaledMatrixA_alphaModel_ne_zero {N : ℕ} [NeZero N] {P : NPhaseParams N}
    (hP : IsAdmissibleNPhaseParams P) {u : Fin N → ℂ}
    (hu : ∀ j : Fin N, u j ∈ Metric.sphere (0 : ℂ) 1) {y : ℝ} (hy : 0 ≤ y) :
    (scaledMatrixA P (alphaModel P u y)).det ≠ 0 := by
  let P' : NPhaseParams N := {
    p := P.p, q := P.q, ρ := P.ρ, x0 := fun j ↦ -(Complex.arg (u j)) / (P.p j - P.q j), χ := P.χ
  }
  have hP' : IsAdmissibleNPhaseParams P' := by
    rw [IsAdmissibleNPhaseParams_def] at hP ⊢; exact hP
  have hδ (j : Fin N) : deltaParam P' j = deltaParam P j := rfl
  have hζ_inv (j : Fin N) :
      (zetaEntryComplex P' j ((y : ℂ) * Complex.I) 0)⁻¹ = alphaModel P u y j := by
    have hnorm : ‖u j‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hu j
    have hu_exp : Complex.exp ((Complex.arg (u j) : ℂ) * Complex.I) = u j := by
      simpa [hnorm] using Complex.norm_mul_exp_arg_mul_I (u j)
    have hpq : P.p j - P.q j ≠ 0 := ne_of_gt (hP.p_sub_q_pos j)
    rw [zetaEntryComplex_def, inv_div, phaseThetaComplex_def, hδ j]
    simp only [Complex.ofReal_zero]
    have hre_arg : ((P.p j - P.q j : ℝ) : ℂ) * ((y : ℂ) * Complex.I -
        ((P.p j + P.q j : ℝ) : ℂ) * 0 - ((-(Complex.arg (u j)) / (P.p j - P.q j) : ℝ) : ℂ)) =
        ((P.p j - P.q j : ℝ) : ℂ) * (y : ℂ) * Complex.I + (Complex.arg (u j) : ℂ) := by
      push_cast; have hpqc : (P.p j : ℂ) - (P.q j : ℂ) ≠ 0 := by exact_mod_cast hpq
      field_simp [hpqc]; ring
    dsimp only [P']
    rw [hre_arg]
    have hexp_split :
        (-Complex.I * (((P.p j - P.q j : ℝ) : ℂ) * (y : ℂ) * Complex.I + (Complex.arg (u j) : ℂ)) +
          (deltaParam P j : ℂ)) =
          ((deltaParam P j + (P.p j - P.q j) * y : ℝ) : ℂ) -
            (Complex.arg (u j) : ℂ) * Complex.I := by
      push_cast; linear_combination -((P.p j : ℂ) - (P.q j : ℂ)) * (y : ℂ) * Complex.I_sq
    rw [hexp_split, sub_eq_add_neg (((deltaParam P j + (P.p j - P.q j) * y : ℝ) : ℂ)),
      Complex.exp_add, Complex.exp_neg, ← Complex.ofReal_exp, hu_exp, div_eq_mul_inv,
      mul_inv, inv_inv, ← Complex.ofReal_inv, ← Real.exp_neg, ← mul_assoc]
    simp only [alphaModel, show -deltaParam P j - (P.p j - P.q j) * y =
      -(deltaParam P j + (P.p j - P.q j) * y) by ring]
  have hF_fac : matrixFComplex P' ((y : ℂ) * Complex.I) 0 =
      Matrix.diagonal (fun j ↦ zetaEntryComplex P' j ((y : ℂ) * Complex.I) 0) *
        scaledMatrixA P (alphaModel P u y) := by
    ext j k
    have hζ_ne : zetaEntryComplex P' j ((y : ℂ) * Complex.I) 0 ≠ 0 := by
      rw [zetaEntryComplex_def]
      exact div_ne_zero (Complex.exp_ne_zero _)
        (Complex.ofReal_ne_zero.mpr (hP'.p_sub_q_ne_zero j j))
    simp only [matrixFComplex_def, Matrix.of_apply, Matrix.diagonal_mul, scaledMatrixA]
    rw [← hζ_inv j, mul_add, mul_ite, mul_one, mul_zero, ← mul_div_assoc, mul_inv_cancel₀ hζ_ne]
  have htau_ne : tauFComplex P' ((y : ℂ) * Complex.I) 0 ≠ 0 :=
    tauFComplex_ne_zero_of_im_nonneg hP' (by simp [hy]) 0
  rw [tauFComplex_def, hF_fac, Matrix.det_mul] at htau_ne
  exact right_ne_zero_of_mul htau_ne

theorem exists_norm_tauFLogDeriv_le {N : ℕ} [NeZero N] {P : NPhaseParams N}
    (hP : IsAdmissibleNPhaseParams P) (t : ℝ) :
    ∃ M : ℝ, ∀ z : ℂ, 0 ≤ z.im →
      ‖deriv (fun w : ℂ ↦ tauFComplex P w t) z / tauFComplex P z t‖ ≤ M := by
  have hdet0 : (scaledMatrixA P 0).det = 1 := by
    have h1 : scaledMatrixA P 0 = 1 := by ext j k; simp [scaledMatrixA, Matrix.one_apply]
    rw [h1, Matrix.det_one]
  obtain ⟨r, hr_pos, hr_ball⟩ := Metric.continuousAt_iff.mp
    ((continuous_scaledMatrixA_det P).continuousAt (x := 0)) (1 / 2 : ℝ) (by norm_num)
  have hdet_far : ∀ α : Fin N → ℂ, (∀ j : Fin N, ‖α j‖ ≤ r / 2) →
      1 / 2 ≤ ‖(scaledMatrixA P α).det‖ := by
    intro α hα
    have hle : ‖α‖ ≤ r / 2 := (pi_norm_le_iff_of_nonneg (by positivity)).mpr hα
    have hdist : dist α 0 < r := by rw [dist_zero_right]; linarith
    have hd := hr_ball hdist
    rw [hdet0, Complex.dist_eq] at hd
    have htri := norm_sub_norm_le 1 (scaledMatrixA P α).det
    rw [norm_one, norm_sub_rev] at htri; linarith
  let K_asymp : Set (Fin N → ℂ) := Set.univ.pi fun _ : Fin N ↦ Metric.closedBall (0 : ℂ) (r / 2)
  have hK_asymp_cp : IsCompact K_asymp :=
    isCompact_univ_pi fun _ ↦ isCompact_closedBall (0 : ℂ) (r / 2)
  let adjNorm (α : Fin N → ℂ) : ℝ :=
    ∑ j : Fin N, ‖((P.p j - P.q j : ℝ) : ℂ) * (scaledMatrixA P α).adjugate j j‖
  have hadj_cont : Continuous adjNorm :=
    continuous_finsetSum _ fun j _ ↦
      (continuous_const.mul (continuous_scaledMatrixA_adjugate_diag P j)).norm
  obtain ⟨α₁, _, hα₁_max⟩ := hK_asymp_cp.exists_isMaxOn
    ⟨0, fun j _ ↦ by simp; linarith⟩ hadj_cont.continuousOn
  let B₁ : ℝ := adjNorm α₁
  have hB₁_bound : ∀ α : Fin N → ℂ, (∀ j : Fin N, ‖α j‖ ≤ r / 2) → adjNorm α ≤ B₁ :=
    fun α hα ↦ hα₁_max (fun j _ ↦ by simpa [Metric.mem_closedBall, dist_zero_right] using hα j)
  have h_tendsto_zero (j : Fin N) :
      Tendsto (fun y : ℝ ↦ (P.p j - P.q j) * Real.exp (-deltaParam P j - (P.p j - P.q j) * y))
        Filter.atTop (𝓝 0) := by
    have hmul : Tendsto (fun y : ℝ ↦ -deltaParam P j + -((P.p j - P.q j) * y))
        Filter.atTop Filter.atBot :=
      tendsto_const_nhds.add_atBot
        (tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop (hP.p_sub_q_pos j)))
    simpa [sub_eq_add_neg] using (Real.tendsto_exp_atBot.comp hmul).const_mul (P.p j - P.q j)
  have hY_ev : ∀ᶠ y : ℝ in Filter.atTop,
      0 ≤ y ∧ ∀ j : Fin N, (P.p j - P.q j) * Real.exp (-deltaParam P j - (P.p j - P.q j) * y) ≤
        r / 2 := by
    refine (eventually_ge_atTop (0 : ℝ)).and ?_
    rw [eventually_all]
    exact fun j ↦ (h_tendsto_zero j).eventually (Iic_mem_nhds (by linarith))
  obtain ⟨Y₀, hY₀⟩ := eventually_atTop.mp hY_ev
  let K_strip : Set ((Fin N → ℂ) × ℝ) :=
    (Set.univ.pi fun _ : Fin N ↦ Metric.sphere (0 : ℂ) 1) ×ˢ Set.Icc 0 Y₀
  have hK_strip_cp : IsCompact K_strip :=
    (isCompact_univ_pi fun _ ↦ isCompact_sphere (0 : ℂ) 1).prod isCompact_Icc
  have hK_strip_ne : K_strip.Nonempty :=
    ⟨(fun _ ↦ 1, 0), ⟨fun _ _ ↦ by simp, ⟨le_rfl, (hY₀ Y₀ le_rfl).1⟩⟩⟩
  have hdet_cont : Continuous (fun p : (Fin N → ℂ) × ℝ ↦
      ‖(scaledMatrixA P (alphaModel P p.1 p.2)).det‖) :=
    ((continuous_scaledMatrixA_det P).comp (continuous_alphaModel P)).norm
  have hadj_strip_cont : Continuous (fun p : (Fin N → ℂ) × ℝ ↦ adjNorm (alphaModel P p.1 p.2)) :=
    hadj_cont.comp (continuous_alphaModel P)
  obtain ⟨p₀, hp₀, hp₀_min⟩ := hK_strip_cp.exists_isMinOn hK_strip_ne hdet_cont.continuousOn
  obtain ⟨p₁, _, hp₁_max⟩ := hK_strip_cp.exists_isMaxOn hK_strip_ne hadj_strip_cont.continuousOn
  let c₀ : ℝ := ‖(scaledMatrixA P (alphaModel P p₀.1 p₀.2)).det‖
  let B₂ : ℝ := adjNorm (alphaModel P p₁.1 p₁.2)
  have hc₀_pos : 0 < c₀ := norm_pos_iff.mpr
    (det_scaledMatrixA_alphaModel_ne_zero hP (fun j ↦ hp₀.1 j (Set.mem_univ j)) hp₀.2.1)
  refine ⟨max (2 * B₁) (B₂ / c₀), fun z hz ↦ ?_⟩
  let α : Fin N → ℂ := fun j ↦ (zetaEntryComplex P j z t)⁻¹
  let u : Fin N → ℂ := fun j ↦ Complex.exp (Complex.I * ((P.p j - P.q j : ℝ) : ℂ) *
      ((z.re : ℂ) - ((P.p j + P.q j : ℝ) : ℂ) * (t : ℂ) - (P.x0 j : ℂ)))
  have hu_sph (j : Fin N) : u j ∈ Metric.sphere (0 : ℂ) 1 := by
    simp only [Metric.mem_sphere, dist_zero_right, u, Complex.norm_exp]; simp [Complex.mul_re]
  have hα_eq : α = alphaModel P u z.im := by
    ext j; dsimp only [α, alphaModel, u]
    have hz_eq : z = (z.re : ℂ) + (z.im : ℂ) * Complex.I := (Complex.re_add_im z).symm
    conv_lhs => rw [zetaEntryComplex_def, inv_div, phaseThetaComplex_def, hz_eq]
    have hexp_eq :
        -Complex.I * (((P.p j - P.q j : ℝ) : ℂ) * (((z.re : ℂ) + (z.im : ℂ) * Complex.I) -
            ((P.p j + P.q j : ℝ) : ℂ) * (t : ℂ) - (P.x0 j : ℂ))) + (deltaParam P j : ℂ) =
        -(((-deltaParam P j - (P.p j - P.q j) * z.im : ℝ) : ℂ)) +
          -(Complex.I * ((P.p j - P.q j : ℝ) : ℂ) *
            ((z.re : ℂ) - ((P.p j + P.q j : ℝ) : ℂ) * (t : ℂ) - (P.x0 j : ℂ))) := by
      push_cast; linear_combination -((P.p j : ℂ) - (P.q j : ℂ)) * (z.im : ℂ) * Complex.I_sq
    rw [hexp_eq, Complex.exp_add, Complex.exp_neg, Complex.exp_neg,
      ← Complex.ofReal_exp, div_eq_mul_inv, mul_inv, inv_inv, inv_inv]; ring
  rw [tauFLogDeriv_eq_sum_scaledMatrixA hP hz t]
  have hnorm_sum :
      ‖-Complex.I * ∑ j : Fin N, ((P.p j - P.q j : ℝ) : ℂ) *
          ((scaledMatrixA P α).adjugate j j / (scaledMatrixA P α).det)‖ ≤
        adjNorm α / ‖(scaledMatrixA P α).det‖ := by
    rw [norm_mul, norm_neg, Complex.norm_I, one_mul]
    calc ‖∑ j : Fin N, ((P.p j - P.q j : ℝ) : ℂ) *
          ((scaledMatrixA P α).adjugate j j / (scaledMatrixA P α).det)‖
      ≤ ∑ j : Fin N, ‖((P.p j - P.q j : ℝ) : ℂ) *
          ((scaledMatrixA P α).adjugate j j / (scaledMatrixA P α).det)‖ := norm_sum_le _ _
      _ = ∑ j : Fin N, ‖((P.p j - P.q j : ℝ) : ℂ) * (scaledMatrixA P α).adjugate j j‖ /
            ‖(scaledMatrixA P α).det‖ :=
          Finset.sum_congr rfl fun j _ ↦ by rw [mul_div_assoc', norm_div]
      _ = adjNorm α / ‖(scaledMatrixA P α).det‖ := by rw [← Finset.sum_div]
  refine hnorm_sum.trans ?_
  by_cases hz_big : Y₀ ≤ z.im
  · refine le_trans ?_ (le_max_left _ _)
    have hα_bd (j : Fin N) : ‖α j‖ ≤ r / 2 := by
      rw [hα_eq]; dsimp only [alphaModel]
      have hu_norm : ‖u j‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hu_sph j
      rw [norm_mul, norm_mul, hu_norm, mul_one, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (hP.p_sub_q_pos j),
        abs_of_pos (Real.exp_pos _)]
      exact (hY₀ z.im hz_big).2 j
    calc adjNorm α / ‖(scaledMatrixA P α).det‖ ≤ B₁ / (1 / 2) :=
          div_le_div₀ (by positivity) (hB₁_bound α hα_bd) (by norm_num) (hdet_far α hα_bd)
      _ = 2 * B₁ := by ring
  · push Not at hz_big
    refine le_trans ?_ (le_max_right _ _)
    have hp_mem : (u, z.im) ∈ K_strip := ⟨fun j _ ↦ hu_sph j, ⟨hz, hz_big.le⟩⟩
    have h1 : adjNorm α ≤ B₂ := by
      rw [hα_eq]; exact hp₁_max (a := (u, z.im)) hp_mem
    have h2 : c₀ ≤ ‖(scaledMatrixA P α).det‖ := by
      rw [hα_eq]; exact hp₀_min (a := (u, z.im)) hp_mem
    exact div_le_div₀ (by positivity) h1 hc₀_pos h2

/-! ### Theorem 2.1 (`(2.1)`, `(2.5)`) and Proposition 2.4 (`(2.32)`–`(2.35)`) -/

private def tauFLogDerivComplex {N : ℕ} [NeZero N] (P : NPhaseParams N) (t : ℝ) (z : ℂ) : ℂ :=
  deriv (fun w : ℂ ↦ tauFComplex P w t) z / tauFComplex P z t

private lemma tauFLogDeriv_complex_eq_ofReal {N : ℕ} [NeZero N] (P : NPhaseParams N) (x t : ℝ) :
    tauFLogDerivComplex P t (x : ℂ) = deriv (fun y : ℝ ↦ tauF P y t) x / tauF P x t := by
  have hd := (hasDerivAt_tauFComplex P (x : ℂ) t).differentiableAt.hasDerivAt
  have hd_real : HasDerivAt (fun y : ℝ ↦ tauF P y t)
      (deriv (fun w : ℂ ↦ tauFComplex P w t) (x : ℂ)) x := by
    simpa [tauFComplex_ofReal] using hd.comp_ofReal
  rw [tauFLogDerivComplex, hd_real.deriv, tauFComplex_ofReal]

private lemma differentiableOn_tauFLogDeriv {N : ℕ} [NeZero N] (P : NPhaseParams N) (t : ℝ) :
    DifferentiableOn ℂ (tauFLogDerivComplex P t) {z : ℂ | tauFComplex P z t ≠ 0} := by
  have hF_diff : Differentiable ℂ (fun z : ℂ ↦ tauFComplex P z t) :=
    fun z ↦ (hasDerivAt_tauFComplex P z t).differentiableAt
  have hF_on : DifferentiableOn ℂ (fun z : ℂ ↦ tauFComplex P z t) Set.univ :=
    fun z _ ↦ (hF_diff z).differentiableWithinAt
  have hF'_diff : DifferentiableOn ℂ (fun z : ℂ ↦ deriv (fun w : ℂ ↦ tauFComplex P w t) z)
      Set.univ :=
    (hF_on.analyticOnNhd isOpen_univ).deriv.differentiableOn
  exact (hF'_diff.mono (Set.subset_univ _)).div (hF_on.mono (Set.subset_univ _)) fun _ hz ↦ hz

private lemma isOpen_tauFComplex_ne_zero {N : ℕ} [NeZero N] (P : NPhaseParams N) (t : ℝ) :
    IsOpen {z : ℂ | tauFComplex P z t ≠ 0} :=
  isOpen_ne.preimage
    (Differentiable.continuous fun z ↦ (hasDerivAt_tauFComplex P z t).differentiableAt)

private lemma differentiable_tauFLogDeriv_real {N : ℕ} [NeZero N] {P : NPhaseParams N}
    (hP : IsAdmissibleNPhaseParams P) (t : ℝ) :
    Differentiable ℝ (fun y : ℝ ↦ deriv (fun z : ℝ ↦ tauF P z t) y / tauF P y t) := by
  have heq : (fun z : ℝ ↦ tauFLogDerivComplex P t (z : ℂ)) =
      fun y ↦ deriv (fun z : ℝ ↦ tauF P z t) y / tauF P y t :=
    funext fun z ↦ tauFLogDeriv_complex_eq_ofReal P z t
  intro y; rw [← heq]
  exact ((differentiableOn_tauFLogDeriv P t).differentiableAt
    ((isOpen_tauFComplex_ne_zero P t).mem_nhds
      (tauFComplex_ne_zero_of_im_nonneg hP (by simp) t))).hasDerivAt.comp_ofReal.differentiableAt

private lemma deriv_tauFLogDeriv_eq_complex {N : ℕ} [NeZero N] {P : NPhaseParams N}
    (hP : IsAdmissibleNPhaseParams P) (t y : ℝ) :
    deriv (fun z : ℝ ↦ deriv (fun w : ℝ ↦ tauF P w t) z / tauF P z t) y =
      deriv (tauFLogDerivComplex P t) (y : ℂ) := by
  have hd : HasDerivAt (tauFLogDerivComplex P t)
      (deriv (tauFLogDerivComplex P t) (y : ℂ)) (y : ℂ) :=
    ((differentiableOn_tauFLogDeriv P t).differentiableAt
      ((isOpen_tauFComplex_ne_zero P t).mem_nhds
        (tauFComplex_ne_zero_of_im_nonneg hP (by simp) t))).hasDerivAt
  have heq : (fun z : ℝ ↦ tauFLogDerivComplex P t (z : ℂ)) =
      fun z ↦ deriv (fun w : ℝ ↦ tauF P w t) z / tauF P z t :=
    funext fun z ↦ tauFLogDeriv_complex_eq_ofReal P z t
  rw [← heq, hd.comp_ofReal.deriv]

private lemma continuous_deriv_tauFLogDeriv_real {N : ℕ} [NeZero N] {P : NPhaseParams N}
    (hP : IsAdmissibleNPhaseParams P) (t : ℝ) :
    Continuous (fun y : ℝ ↦
      deriv (fun z : ℝ ↦ deriv (fun w : ℝ ↦ tauF P w t) z / tauF P z t) y) := by
  have hG'_cont : ContinuousOn (deriv (tauFLogDerivComplex P t)) {z : ℂ | 0 ≤ z.im} :=
    (((differentiableOn_tauFLogDeriv P t).deriv (isOpen_tauFComplex_ne_zero P t)).continuousOn).mono
      fun z hz ↦ tauFComplex_ne_zero_of_im_nonneg hP hz t
  rw [show (fun y : ℝ ↦ deriv (fun z : ℝ ↦ deriv (fun w : ℝ ↦ tauF P w t) z / tauF P z t) y) =
      fun y : ℝ ↦ deriv (tauFLogDerivComplex P t) (y : ℂ) from
    funext fun y ↦ deriv_tauFLogDeriv_eq_complex hP t y]
  exact hG'_cont.comp_continuous Complex.continuous_ofReal fun _ ↦ by simp

private lemma tauFStarLogDeriv_eq {N : ℕ} [NeZero N] {P : NPhaseParams N}
    (hP : IsAdmissibleNPhaseParams P) (t : ℝ) :
    (fun y : ℝ ↦ deriv (fun z : ℝ ↦ star (tauF P z t)) y / star (tauF P y t)) =
      fun y : ℝ ↦ star (deriv (fun z : ℝ ↦ tauF P z t) y / tauF P y t) := by
  ext y
  have hd := (hasDerivAt_tauF_x hP y t).differentiableAt.hasDerivAt
  rw [hd.star.deriv, Complex.star_def, map_div₀]

private lemma deriv_normSq_nPhaseSol_eq {N : ℕ} [NeZero N] {P : NPhaseParams N}
    (hP : IsAdmissibleNPhaseParams P) (x t : ℝ) :
    deriv (fun z : ℝ ↦ (Complex.normSq (nPhaseSol P z t) : ℂ)) x =
      -Complex.I * star (deriv (fun y : ℝ ↦ deriv (fun z : ℝ ↦ tauF P z t) y / tauF P y t) x) -
        (-Complex.I) * deriv (fun y : ℝ ↦ deriv (fun z : ℝ ↦ tauF P z t) y / tauF P y t) x := by
  let fLog : ℝ → ℂ := fun y ↦ deriv (fun z : ℝ ↦ tauF P z t) y / tauF P y t
  have hfLog_diff := differentiable_tauFLogDeriv_real hP t
  have hfStar_diff : DifferentiableAt ℝ (fun z : ℝ ↦ star (fLog z)) x :=
    (hfLog_diff x).hasDerivAt.star.differentiableAt
  have hfn : (fun z : ℝ ↦ (Complex.normSq (nPhaseSol P z t) : ℂ)) =
      fun z : ℝ ↦ -(muTotal P : ℂ) - Complex.I * (star (fLog z) - fLog z) := by
    ext z; rw [nPhaseSol_normSq_eq hP z t, congr_fun (tauFStarLogDeriv_eq hP t) z]
  have hd : HasDerivAt (fun z : ℝ ↦ -(muTotal P : ℂ) - Complex.I * (star (fLog z) - fLog z))
      (-Complex.I * (deriv (fun z : ℝ ↦ star (fLog z)) x - deriv fLog x)) x :=
    ((hfStar_diff.hasDerivAt.sub (hfLog_diff x).hasDerivAt).const_mul Complex.I).const_sub
      (-(muTotal P : ℂ)) |>.congr_deriv (by ring)
  rw [hfn, hd.deriv, (hfLog_diff x).hasDerivAt.star.deriv]; ring

private lemma hasMatsunoHilbertPVAt_tauFLogDeriv_deriv {N : ℕ} [NeZero N] {P : NPhaseParams N}
    (hP : IsAdmissibleNPhaseParams P) (x t : ℝ) :
    HasMatsunoHilbertPVAt
      (fun y : ℝ ↦ deriv (fun z : ℝ ↦ deriv (fun w : ℝ ↦ tauF P w t) z / tauF P z t) y) x
      (Complex.I * deriv (fun y : ℝ ↦ deriv (fun z : ℝ ↦ tauF P z t) y / tauF P y t) x) := by
  have hres := hasMatsunoHilbertPVAt_of_analyticOn_bounded_upperHalfPlane
    (isOpen_tauFComplex_ne_zero P t) (fun z hz ↦ tauFComplex_ne_zero_of_im_nonneg hP hz t)
    (differentiableOn_tauFLogDeriv P t) (exists_norm_tauFLogDeriv_le hP t) x
  have hfn : (fun y : ℝ ↦ deriv (tauFLogDerivComplex P t) (y : ℂ)) =
      fun y : ℝ ↦ deriv (fun z : ℝ ↦ deriv (fun w : ℝ ↦ tauF P w t) z / tauF P z t) y :=
    funext fun y ↦ (deriv_tauFLogDeriv_eq_complex hP t y).symm
  rwa [hfn, ← deriv_tauFLogDeriv_eq_complex hP t x] at hres

theorem matsunoHilbertPV_normSq_deriv_eq {N : ℕ} [NeZero N] {P : NPhaseParams N}
    (hP : IsAdmissibleNPhaseParams P) (x t : ℝ) :
    matsunoHilbertPV
        (fun y : ℝ ↦ deriv (fun z : ℝ ↦ (Complex.normSq (nPhaseSol P z t) : ℂ)) y) x =
      -deriv (fun y : ℝ ↦ deriv (fun z : ℝ ↦ star (tauF P z t)) y / star (tauF P y t)) x -
        deriv (fun y : ℝ ↦ deriv (fun z : ℝ ↦ tauF P z t) y / tauF P y t) x := by
  let fLog : ℝ → ℂ := fun y ↦ deriv (fun z : ℝ ↦ tauF P z t) y / tauF P y t
  have hfLog_cont := continuous_deriv_tauFLogDeriv_real hP t
  have hfLog_diff := differentiable_tauFLogDeriv_real hP t
  have h1 := hasMatsunoHilbertPVAt_tauFLogDeriv_deriv hP x t
  have h2 := hasMatsunoHilbertPVAt_star hfLog_cont h1
  have hsub := hasMatsunoHilbertPVAt_sub
    (continuous_const.mul hfLog_cont.star) (continuous_const.mul hfLog_cont)
    (hasMatsunoHilbertPVAt_const_mul (-Complex.I) h2)
    (hasMatsunoHilbertPVAt_const_mul (-Complex.I) h1)
  simp only [Pi.mul_apply, Pi.star_apply] at hsub
  have hfn : (fun y : ℝ ↦ deriv (fun z : ℝ ↦ (Complex.normSq (nPhaseSol P z t) : ℂ)) y) =
      fun y : ℝ ↦ -Complex.I * star (deriv fLog y) - -Complex.I * deriv fLog y :=
    funext fun y ↦ deriv_normSq_nPhaseSol_eq hP y t
  rw [hfn, hsub.eq, tauFStarLogDeriv_eq hP t]
  have hstar_x : deriv (fun y : ℝ ↦ star (fLog y)) x = star (deriv fLog x) :=
    (hfLog_diff x).hasDerivAt.star.deriv
  have hstar_I : star (Complex.I * deriv fLog x) = -Complex.I * star (deriv fLog x) := by
    rw [star_mul, Complex.star_def, Complex.conj_I, ← Complex.star_def, mul_comm]
  rw [hstar_x, hstar_I]
  linear_combination (star (deriv fLog x) + deriv fLog x) * Complex.I_sq

private lemma hPlus_matsunoHilbertPV_eq {N : ℕ} [NeZero N] {P : NPhaseParams N}
    (hP : IsAdmissibleNPhaseParams P) (x t : ℝ) :
    deriv (fun y : ℝ ↦ (Complex.normSq (nPhaseSol P y t) : ℂ)) x -
        Complex.I * matsunoHilbertPV
          (fun y : ℝ ↦ deriv (fun z : ℝ ↦ (Complex.normSq (nPhaseSol P z t) : ℂ)) y) x =
      2 * Complex.I * deriv (fun y : ℝ ↦ deriv (fun z : ℝ ↦ tauF P z t) y / tauF P y t) x := by
  have hstar_x :
      deriv (fun y : ℝ ↦ deriv (fun z : ℝ ↦ star (tauF P z t)) y / star (tauF P y t)) x =
        star (deriv (fun y : ℝ ↦ deriv (fun z : ℝ ↦ tauF P z t) y / tauF P y t) x) := by
    rw [tauFStarLogDeriv_eq hP t]
    exact ((differentiable_tauFLogDeriv_real hP t x).hasDerivAt.star).deriv
  rw [deriv_normSq_nPhaseSol_eq hP x t, matsunoHilbertPV_normSq_deriv_eq hP x t, hstar_x]; ring

/-- Theorem 2.1 of Matsuno (`arXiv:2302.05108v2`): under the admissibility conditions `(2.4)`,
the `N`-phase solution `u = g / f` `(2.1)` solves the focusing nonlocal NLS equation `(1.1a)`
with the real-line principal value Hilbert transform `(1.1b)` everywhere on `\mathbb{R}^2`. -/
theorem nPhaseSol_solves_fNNLS {N : ℕ} [NeZero N] {P : NPhaseParams N}
    (hP : IsAdmissibleNPhaseParams P) (x t : ℝ) :
    fnnlsResidual matsunoHilbertPV (fun y s : ℝ ↦ nPhaseSol P y s) x t = 0 :=
  nPhaseSol_solves_fNNLS_of_hilbert hP (hPlus_matsunoHilbertPV_eq hP x t)

/-- Unconditional third eigenvalue PDE `(2.35)` of Proposition 2.4 with `H = matsunoHilbertPV`
and `\lambda_j = -q_j`. -/
theorem prop2_4_eq_2_35 {N : ℕ} [NeZero N] {P : NPhaseParams N}
    (hP : IsAdmissibleNPhaseParams P) (x t : ℝ) (j : Fin N) :
    linearEq16Plus (-(P.q j : ℂ)) 0
      (deriv (fun y : ℝ ↦ (Complex.normSq (nPhaseSol P y t) : ℂ)) x -
        Complex.I * matsunoHilbertPV
          (fun y : ℝ ↦ deriv (fun z : ℝ ↦ (Complex.normSq (nPhaseSol P z t) : ℂ)) y) x)
      (nPhaseEigenPsiPlus P x t j)
      (deriv (fun y : ℝ ↦ nPhaseEigenPsiPlus P y t j) x)
      (deriv (fun y : ℝ ↦ deriv (fun z : ℝ ↦ nPhaseEigenPsiPlus P z t j) y) x)
      (deriv (fun s : ℝ ↦ nPhaseEigenPsiPlus P x s j) t) = 0 :=
  prop2_4_eq_2_35_of_hilbert hP (hPlus_matsunoHilbertPV_eq hP x t) j

/-- Complete unconditional Proposition 2.4 (`(2.32)`–`(2.35)`): the eigenfunctions
`\phi_j, \psi_j^+` solve the algebraic system `(2.32a)`–`(2.32b)` and all three eigenvalue PDEs
`(2.33)`–`(2.35)` for `H = matsunoHilbertPV` and `\lambda_j = -q_j`. -/
theorem prop2_4_eigenvalue_system {N : ℕ} [NeZero N] {P : NPhaseParams N}
    (hP : IsAdmissibleNPhaseParams P) (x t : ℝ) (j : Fin N) :
    (∑ k : Fin N, matrixF P x t j k * nPhaseEigenPhi P x t k =
        if j = 0 then g0Coeff P else 0) ∧
      (∑ k : Fin N, matrixF P x t j k * nPhaseEigenPsiPlus P x t k = -1) ∧
      linearEq13 (-(P.q j : ℂ)) (nPhaseSol P x t) (nPhaseEigenPsiPlus P x t j)
        (nPhaseEigenPhi P x t j) (deriv (fun y : ℝ ↦ nPhaseEigenPhi P y t j) x) = 0 ∧
      linearEq15 (-(P.q j : ℂ)) 0 (deriv (fun y : ℝ ↦ nPhaseSol P y t) x)
        (nPhaseEigenPsiPlus P x t j) (nPhaseEigenPhi P x t j)
        (deriv (fun y : ℝ ↦ nPhaseEigenPhi P y t j) x)
        (deriv (fun y : ℝ ↦ deriv (fun z : ℝ ↦ nPhaseEigenPhi P z t j) y) x)
        (deriv (fun s : ℝ ↦ nPhaseEigenPhi P x s j) t) = 0 ∧
      linearEq16Plus (-(P.q j : ℂ)) 0
        (deriv (fun y : ℝ ↦ (Complex.normSq (nPhaseSol P y t) : ℂ)) x -
          Complex.I * matsunoHilbertPV
            (fun y : ℝ ↦ deriv (fun z : ℝ ↦ (Complex.normSq (nPhaseSol P z t) : ℂ)) y) x)
        (nPhaseEigenPsiPlus P x t j)
        (deriv (fun y : ℝ ↦ nPhaseEigenPsiPlus P y t j) x)
        (deriv (fun y : ℝ ↦ deriv (fun z : ℝ ↦ nPhaseEigenPsiPlus P z t j) y) x)
        (deriv (fun s : ℝ ↦ nPhaseEigenPsiPlus P x s j) t) = 0 :=
  ⟨nPhaseEigenPhi_linear_system hP x t j, nPhaseEigenPsiPlus_linear_system hP x t j,
    prop2_4_eq_2_33 hP x t j, prop2_4_eq_2_34 hP x t j, prop2_4_eq_2_35 hP x t j⟩

/-! ### Compatibility with `hilbertTransform` for functions decaying at infinity -/

theorem matsunoHilbertPV_eq_hilbertTransform_of_integrable {u : ℝ → ℂ} {x : ℝ}
    (hu : Continuous u)
    (hint : IntegrableOn (fun y : ℝ ↦ u y / ((y - x : ℝ) : ℂ)) {y : ℝ | 1 ≤ |x - y|})
    (hlim : ∃ L : ℂ, Tendsto (fun δ : ℝ ↦ ∫ y in {y : ℝ | δ ≤ |x - y|},
      u y / ((y - x : ℝ) : ℂ)) (𝓝[>] 0) (𝓝 L)) :
    matsunoHilbertPV u x = hilbertTransform u x := by
  obtain ⟨L, hlim⟩ := hlim
  let f : ℝ → ℂ := fun y ↦ u y / ((y - x : ℝ) : ℂ)
  have hf_contOn {a b : ℝ} (hne : ∀ y ∈ Set.Icc a b, y ≠ x) : ContinuousOn f (Set.Icc a b) :=
    hu.continuousOn.div (by fun_prop) fun y hy h0 ↦
      hne y hy (sub_eq_zero.mp (Complex.ofReal_injective (by simpa using h0)))
  have hinner_split {R δ : ℝ} (hδ : 0 < δ) (hδR : δ < R) (hR1 : 1 ≤ R) :
      (∫ y in (x - R)..(x - δ), f y) + (∫ y in (x + δ)..(x + R), f y) =
        (∫ y in {y : ℝ | δ ≤ |x - y|}, f y) - ∫ y in {y : ℝ | R < |x - y|}, f y := by
    have hL : (∫ y in (x - R)..(x - δ), f y) = ∫ y in Set.Ioc (x - R) (x - δ), f y :=
      intervalIntegral.integral_of_le (by linarith)
    have hR : (∫ y in (x + δ)..(x + R), f y) = ∫ y in Set.Ioc (x + δ) (x + R), f y :=
      intervalIntegral.integral_of_le (by linarith)
    have hset_eq : {y : ℝ | δ ≤ |x - y|} =
        (Set.Ioc (x - R) (x - δ) ∪ Set.Ioc (x + δ) (x + R)) ∪
          ({y : ℝ | R < |x - y|} ∪ ({x - R} ∪ {x + δ})) := by
      ext y; simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_Ioc, Set.mem_singleton_iff,
        le_abs, lt_abs]
      constructor
      · rintro (h | h)
        · rcases lt_trichotomy y (x - R) with _ | rfl | _
          · exact Or.inr (Or.inl (Or.inl (by linarith)))
          · exact Or.inr (Or.inr (Or.inl rfl))
          · exact Or.inl (Or.inl ⟨‹_›, by linarith⟩)
        · rcases eq_or_lt_of_le (by linarith : x + δ ≤ y) with rfl | _
          · exact Or.inr (Or.inr (Or.inr rfl))
          · rcases le_or_gt y (x + R) with _ | _
            · exact Or.inl (Or.inr ⟨‹_›, ‹_›⟩)
            · exact Or.inr (Or.inl (Or.inr (by linarith)))
      · rintro ((⟨_, _⟩ | ⟨_, _⟩) | (⟨_ | _⟩ | rfl | rfl)) <;>
          [left; right; left; right; left; right] <;> linarith
    have hm_tail : MeasurableSet {y : ℝ | R < |x - y|} := (isOpen_lt continuous_const
      (continuous_abs.comp (continuous_const.sub continuous_id))).measurableSet
    have hm_null : MeasurableSet ({x - R} ∪ {x + δ} : Set ℝ) :=
      (MeasurableSet.singleton _).union (MeasurableSet.singleton _)
    have hvol_null : volume ({x - R} ∪ {x + δ} : Set ℝ) = 0 :=
      MeasureTheory.measure_union_null (by simp) (by simp)
    have hi_L : IntegrableOn f (Set.Ioc (x - R) (x - δ)) :=
      (hf_contOn fun y hy ↦ by linarith [hy.2]).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
    have hi_R : IntegrableOn f (Set.Ioc (x + δ) (x + R)) :=
      (hf_contOn fun y hy ↦ by linarith [hy.1]).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
    have hi_far : IntegrableOn f {y : ℝ | R < |x - y|} :=
      hint.mono_set fun y hy ↦ hR1.trans (le_of_lt hy)
    have hdisj_LR : Disjoint (Set.Ioc (x - R) (x - δ)) (Set.Ioc (x + δ) (x + R)) :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ by linarith [h1.2, h2.1]
    have hdisj_far_pt : Disjoint {y : ℝ | R < |x - y|} ({x - R} ∪ {x + δ} : Set ℝ) :=
      Set.disjoint_left.mpr fun y hy1 hy2 ↦ by
        simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_ofPred_eq, lt_abs] at hy1 hy2
        rcases hy2 with rfl | rfl <;> rcases hy1 with hy1 | hy1 <;> linarith
    have hdisj_all : Disjoint (Set.Ioc (x - R) (x - δ) ∪ Set.Ioc (x + δ) (x + R))
        ({y : ℝ | R < |x - y|} ∪ ({x - R} ∪ {x + δ})) :=
      Set.disjoint_left.mpr fun y hy1 hy2 ↦ by
        simp only [Set.mem_union, Set.mem_Ioc, Set.mem_singleton_iff, Set.mem_ofPred_eq,
          lt_abs] at hy1 hy2
        rcases hy1 with ⟨_, _⟩ | ⟨_, _⟩ <;> rcases hy2 with (h | h) | rfl | rfl <;> linarith
    have hi_null : IntegrableOn f ({x - R} ∪ {x + δ} : Set ℝ) :=
      IntegrableOn.union (by simp) (by simp)
    have hset_int : (∫ y in {y : ℝ | δ ≤ |x - y|}, f y) =
        ((∫ y in Set.Ioc (x - R) (x - δ), f y) + ∫ y in Set.Ioc (x + δ) (x + R), f y) +
          ((∫ y in {y : ℝ | R < |x - y|}, f y) + ∫ y in ({x - R} ∪ {x + δ} : Set ℝ), f y) := by
      rw [hset_eq, setIntegral_union hdisj_all (hm_tail.union hm_null)
        (hi_L.union hi_R) (hi_far.union hi_null),
        setIntegral_union hdisj_LR measurableSet_Ioc hi_L hi_R,
        setIntegral_union hdisj_far_pt hm_null hi_far hi_null]
    rw [MeasureTheory.setIntegral_measure_zero f hvol_null, add_zero] at hset_int
    rw [hL, hR]; linear_combination -hset_int
  have hinner_lim {R : ℝ} (hR1 : 1 ≤ R) :
      Tendsto (fun δ : ℝ ↦ (Real.pi : ℂ)⁻¹ *
          ((∫ y in (x - R)..(x - δ), f y) + (∫ y in (x + δ)..(x + R), f y)))
        (𝓝[>] 0) (𝓝 ((Real.pi : ℂ)⁻¹ * (L - ∫ y in {y : ℝ | R < |x - y|}, f y))) := by
    refine ((hlim.sub_const _).const_mul (Real.pi : ℂ)⁻¹).congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (by linarith : (0 : ℝ) < R)] with δ hδ
    rw [hinner_split hδ.1 hδ.2 hR1]
  have htail_zero : Tendsto (fun R : ℝ ↦ ∫ y in {y : ℝ | R < |x - y|}, f y) Filter.atTop (𝓝 0) := by
    let S : Set ℝ := {y : ℝ | 1 ≤ |x - y|}
    have hm_tail (R : ℝ) : MeasurableSet {y : ℝ | R < |x - y|} := (isOpen_lt continuous_const
      (continuous_abs.comp (continuous_const.sub continuous_id))).measurableSet
    have hdom : Tendsto (fun R : ℝ ↦ ∫ y in S, ({y : ℝ | R < |x - y|}).indicator f y)
        Filter.atTop (𝓝 0) := by
      rw [show (0 : ℂ) = ∫ _ in S, (0 : ℂ) by simp]
      refine tendsto_integral_filter_of_dominated_convergence (fun y ↦ ‖f y‖)
        (Eventually.of_forall fun R ↦ hint.aestronglyMeasurable.indicator (hm_tail R))
        (Eventually.of_forall fun R ↦ Eventually.of_forall fun y ↦ norm_indicator_le_norm_self _ _)
        hint.norm (ae_of_all _ fun y ↦ tendsto_const_nhds.congr' ?_)
      filter_upwards [eventually_ge_atTop |x - y|] with R hR
      rw [Set.indicator_of_notMem (by simp [Set.mem_ofPred_eq, not_lt.mpr hR])]
    refine hdom.congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR1
    rw [setIntegral_indicator (hm_tail R), Set.inter_eq_right.mpr fun y hy ↦ by
      simp only [Set.mem_ofPred_eq] at hy ⊢; exact hR1.trans (le_of_lt hy)]
  have hmatsuno : HasMatsunoHilbertPVAt u x ((Real.pi : ℂ)⁻¹ * L) :=
    hasMatsunoHilbertPVAt_of_tendsto (by
      simpa only [sub_zero] using
        ((tendsto_const_nhds (x := L)).sub htail_zero).const_mul (Real.pi : ℂ)⁻¹)
      (eventually_atTop.mpr ⟨1, fun _ hR1 ↦ hinner_lim hR1⟩)
  have hht : hilbertTransform u x = (Real.pi : ℂ)⁻¹ * L := by
    rw [hilbertTransform_apply, Complex.hilbertTransformPV_def]
    have hneg_lim : Tendsto (fun δ : ℝ ↦ (Real.pi : ℂ)⁻¹ *
        ∫ y in {y : ℝ | δ ≤ |x - y|}, u y / ((x - y : ℝ) : ℂ))
        (𝓝[>] 0) (𝓝 (-((Real.pi : ℂ)⁻¹ * L))) :=
      ((hlim.const_mul (Real.pi : ℂ)⁻¹).neg).congr fun δ ↦ by
        rw [← mul_neg, ← MeasureTheory.integral_neg]
        congr 1; refine setIntegral_congr_fun ((isClosed_le continuous_const
          (continuous_abs.comp (continuous_const.sub continuous_id))).measurableSet) fun y _ ↦ ?_
        rw [show ((x - y : ℝ) : ℂ) = -((y - x : ℝ) : ℂ) by push_cast; ring, div_neg]
    rw [hneg_lim.limUnder_eq, neg_neg]
  rw [hmatsuno.eq, hht]

end

end

end Papers.arxiv_2302_05108
