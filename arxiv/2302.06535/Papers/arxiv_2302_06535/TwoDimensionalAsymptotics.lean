module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Hudson, Xingjie Helen Li, "Dynamical
   properties of coarse-grained linear SDEs", arXiv:2302.06535v2,
   https://arxiv.org/abs/2302.06535. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2302_06535.TwoDimensional

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Two-Dimensional Large-Separation and Short-Time Autocovariance Asymptotics

Autocovariance error asymptotics for 2D coarse-grained linear SDEs over `ℝ` under standard Lean
axioms: Theorem 6 (`λ → +∞`, App. A.4: `\eqref{App1_GlobalErr}`,
`\eqref{App1_RelErr_Lag1}`, `\eqref{App2_GlobalErr}`, `\eqref{App2_RelErr_Lag1}`, general-`τ`
`O(λ⁻³)` expansion `R2_2D_longtime_expansion_order3`) and Theorem 7 (`τ ≪ λ⁻¹ ≪ 1` along
`shortTimeRegimeFilter`, App. A.5, `\eqref{ACF_short_summary}`),
in scalar (`R2D`/`R1_2D`/`R2_2D`) and `cgAbsError`/`cgRelError` forms.

## Formalization Notes
- App. A.4 (L1150) writes `(τ - 1/2)` instead of `(τ/2 - 1)` in `β R₂(τ)`
  (`appendixA4_coeff_ne_true_coeff`); `\eqref{App2_RelErr_Lag1}` uses `1 - ½ tan² θ`.
- `\eqref{ACF_long_summary}` (L761) omits `+ O(λ⁻³)` on Approach 2 at `τ = 1`.
- App. A.5 (L1173) omits `O(λ⁻¹)` in `R(τ)⁻¹` (absorbed into `O(τ²)` in `\eqref{ACF_App2_short}`);
  Theorem 7 writes `O(λ³ τ³)` where `O(λ² τ³)` already holds.
-/

public section
noncomputable section

namespace Papers.arxiv_2302_06535
open Asymptotics Filter Topology

section Helpers

private lemma abs_exp_sub_exp_le {a b : ℝ} (ha : a ≤ 0) (hb : b ≤ 0) :
    |Real.exp a - Real.exp b| ≤ |a - b| := by
  wlog hab : a ≤ b
  · rw [abs_sub_comm, abs_sub_comm a b]; exact this hb ha (le_of_not_ge hab)
  rw [abs_of_nonpos (sub_nonpos.mpr (Real.exp_le_exp.mpr hab)),
    abs_of_nonpos (sub_nonpos.mpr hab), neg_sub, neg_sub,
    show Real.exp b - Real.exp a = Real.exp b * (1 - Real.exp (a - b)) by
      rw [Real.exp_sub, mul_sub, mul_one, mul_div_cancel₀ _ (Real.exp_ne_zero b)]]
  exact (mul_le_of_le_one_left (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith)))
    (Real.exp_le_one_iff.mpr hb)).trans (by linarith [Real.add_one_le_exp (a - b)])
private lemma exp_neg_sub_one_sub_le {x : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1) :
    |Real.exp (-x) - (1 - x)| ≤ x ^ 2 := by
  have h := Real.abs_exp_sub_one_sub_id_le (x := -x) (by rwa [abs_neg, abs_of_nonneg hx])
  rwa [neg_sq, show Real.exp (-x) - 1 - -x = Real.exp (-x) - (1 - x) by ring] at h
private lemma abs_exp_sub_one_sub_sq_le {x : ℝ} (hx : |x| ≤ 1) :
    |Real.exp x - (1 + x + x ^ 2 / 2)| ≤ |x| ^ 3 := by
  have h := Complex.exp_bound (x := (x : ℂ)) (by simpa [Complex.norm_real] using hx)
    (n := 3) (by decide)
  rw [show (∑ m ∈ Finset.range 3, (x : ℂ) ^ m / m.factorial) = ((1 + x + x ^ 2 / 2 : ℝ) : ℂ) by
    simp [Finset.sum_range_succ], ← Complex.ofReal_exp, ← Complex.ofReal_sub] at h
  simp only [Complex.norm_real, Real.norm_eq_abs] at h
  exact h.trans (mul_le_of_le_one_right (by positivity) (by norm_num))
private lemma exp_neg_sub_quad_le {x : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1) :
    |Real.exp (-x) - (1 - x + (1 / 2 : ℝ) * x ^ 2)| ≤ x ^ 3 := by
  have h := abs_exp_sub_one_sub_sq_le (x := -x) (by rwa [abs_neg, abs_of_nonneg hx])
  rwa [show 1 + (-x) + (-x) ^ 2 / 2 = 1 - x + (1 / 2 : ℝ) * x ^ 2 by ring,
    abs_neg, abs_of_nonneg hx] at h
private lemma exp_neg_mul_le_inv_sq {τ lam : ℝ} (hτ : 0 < τ) (hlam : 0 < lam) :
    Real.exp (-τ * lam) ≤ (2 / τ ^ 2) * lam⁻¹ ^ 2 := by
  have h := Real.pow_div_factorial_le_exp (x := τ * lam) (mul_nonneg hτ.le hlam.le) 2
  rw [show -τ * lam = -(τ * lam) by ring, Real.exp_neg]
  exact (inv_anti₀ (by positivity) h).trans_eq (by rw [Nat.factorial_two]; norm_num; field_simp)
private lemma abs_cos_sin_comb_le {θ a b e₁ e₂ : ℝ} (h1 : |e₁| ≤ a) (h2 : |e₂| ≤ b) :
    |Real.cos θ ^ 2 * e₁ + Real.sin θ ^ 2 * e₂| ≤ a + b := by
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_) <;> rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
  · exact (mul_le_mul (Real.cos_sq_le_one θ) h1 (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  · exact (mul_le_mul (Real.sin_sq_le_one θ) h2 (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
private lemma isBigO_of_bound_eventually {α : Type*} {l : Filter α} {f g : α → ℝ} {C : ℝ}
    (h : ∀ᶠ x in l, |f x| ≤ C * |g x|) : f =O[l] g :=
  IsBigO.of_bound C (by simpa only [Real.norm_eq_abs] using h)
private lemma isBigO_abs_sub_abs {α : Type*} {l : Filter α} {f g h : α → ℝ}
    (hf : (fun x ↦ f x - g x) =O[l] h) : (fun x ↦ |f x| - |g x|) =O[l] h :=
  let ⟨C, hC⟩ := hf.bound; IsBigO.of_bound C (hC.mono fun x hx ↦ by
    simpa only [Real.norm_eq_abs] using (abs_abs_sub_abs_le (f x) (g x)).trans hx)
private lemma isBigO_inv_pow_atTop {k m : ℕ} (hkm : k ≤ m) :
    (fun lam : ℝ ↦ lam⁻¹ ^ m) =O[atTop] (fun lam ↦ lam⁻¹ ^ k) :=
  isBigO_of_bound_eventually (C := 1) ((eventually_ge_atTop (1 : ℝ)).mono fun lam hlam ↦ by
    rw [abs_of_pos (by positivity), abs_of_pos (by positivity), one_mul]
    exact pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ hlam) hkm)
private lemma isBigO_inv_mul_exp_neg {τ : ℝ} (hτ : 0 < τ) :
    (fun lam : ℝ ↦ lam⁻¹ * Real.exp (-τ * lam)) =O[atTop] (fun lam ↦ lam⁻¹ ^ 3) :=
  isBigO_of_bound_eventually (C := 2 / τ ^ 2) ((eventually_gt_atTop (0 : ℝ)).mono fun lam hl ↦ by
    rw [abs_of_nonneg (by positivity), abs_of_pos (pow_pos (inv_pos.mpr hl) 3)]
    exact (mul_le_mul_of_nonneg_left (exp_neg_mul_le_inv_sq hτ hl) (by positivity)).trans_eq
      (by ring))
private lemma atTop_congr_pos {f₁ f₂ L g : ℝ → ℝ} (h : ∀ lam : ℝ, 0 < lam → f₁ lam = f₂ lam)
    (ho : (fun lam ↦ f₂ lam - L lam) =O[atTop] g) : (fun lam ↦ f₁ lam - L lam) =O[atTop] g :=
  ho.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun _ h0 ↦ by dsimp; rw [h _ h0]) EventuallyEq.rfl
private lemma isBigO_div_of_bounds {α : Type*} {F : Filter α} {N L D : α → ℝ} (d : α → ℝ)
    {g : α → ℝ} {D₀ c CD : ℝ} (C₀ : ℝ) (hc : 0 < c) (hCD : 0 ≤ CD)
    (hN : (fun x ↦ N x - L x * D₀) =O[F] g) (hcond : ∀ᶠ x in F,
      0 ≤ g x ∧ c ≤ D x ∧ |D x - D₀| ≤ CD * d x ∧ |L x| * d x ≤ C₀ * g x) :
    (fun x ↦ N x / D x - L x) =O[F] g := by
  obtain ⟨C₁, hC₁⟩ := hN.bound; refine isBigO_of_bound_eventually (C := (C₁ + CD * C₀) / c) ?_
  filter_upwards [hC₁, hcond] with x hxN ⟨hg, hcD, hD, hLd⟩; have hDx := hc.trans_le hcD
  have hNb : |N x - L x * D₀| ≤ C₁ * g x := by simpa [abs_of_nonneg hg] using hxN
  have hnum : |(N x - L x * D₀) + L x * (D₀ - D x)| ≤ (C₁ + CD * C₀) * g x :=
    (abs_add_le _ _).trans (by rw [abs_mul, abs_sub_comm D₀]; nlinarith [abs_nonneg (L x)])
  rw [abs_of_nonneg hg, show N x / D x - L x = ((N x - L x * D₀) + L x * (D₀ - D x)) / D x by
    field_simp [hDx.ne']; ring, abs_div, abs_of_pos hDx]
  exact (div_le_div₀ ((abs_nonneg _).trans hnum) hnum hc hcD).trans_eq (by ring)
private lemma tan_sq_mul_cos_sq {θ : ℝ} (hcos : Real.cos θ ≠ 0) :
    Real.tan θ ^ 2 * Real.cos θ ^ 2 = Real.sin θ ^ 2 := by
  rw [Real.tan_eq_sin_div_cos, div_pow, div_mul_cancel₀ _ (pow_ne_zero 2 hcos)]
private lemma one_le_sec_sq {θ : ℝ} (hcos : Real.cos θ ≠ 0) : 1 ≤ (Real.cos θ)⁻¹ ^ 2 := by
  rw [inv_pow, one_le_inv₀ (sq_pos_of_ne_zero hcos)]; exact Real.cos_sq_le_one θ
private lemma den2D_pos_local {lam : ℝ} (hlam : 0 < lam) (θ : ℝ) :
    0 < lam * Real.cos θ ^ 2 + Real.sin θ ^ 2 := by
  nlinarith [Real.cos_sq_add_sin_sq θ, sq_nonneg (Real.cos θ), sq_nonneg (Real.sin θ),
    lt_min hlam one_pos, min_le_left lam 1, min_le_right lam 1]
private lemma inv_B2D_eq_local {lam : ℝ} (hlam : 0 < lam) (θ : ℝ) :
    (B2D lam θ)⁻¹ = Real.cos θ ^ 2 + lam⁻¹ * Real.sin θ ^ 2 := by
  rw [B2D_def, inv_div]; field_simp
private lemma B2D_pos_local {lam : ℝ} (hlam : 0 < lam) (θ : ℝ) : 0 < B2D lam θ := by
  rw [B2D_def]; exact div_pos hlam (den2D_pos_local hlam θ)
private lemma B2D_le_sec_sq {lam : ℝ} (hlam : 0 < lam) {θ : ℝ} (hcos : Real.cos θ ≠ 0) :
    B2D lam θ ≤ (Real.cos θ)⁻¹ ^ 2 := by
  have hc2 := sq_pos_of_ne_zero hcos; rw [B2D_def, inv_pow, div_le_iff₀ (den2D_pos_local hlam θ)]
  nlinarith [mul_inv_cancel₀ hc2.ne', sq_nonneg (Real.sin θ), inv_nonneg.mpr hc2.le]
private lemma inv_B2D_le_one {lam : ℝ} (hlam : 1 ≤ lam) (θ : ℝ) : (B2D lam θ)⁻¹ ≤ 1 := by
  rw [inv_B2D_eq_local (by linarith) θ]
  nlinarith [inv_le_one_of_one_le₀ hlam, sq_nonneg (Real.sin θ), Real.cos_sq_add_sin_sq θ]
private lemma B2D_mul_C2D_sub_one_eq {lam : ℝ} (hlam : 0 < lam) (θ : ℝ) :
    B2D lam θ * C2D lam θ - 1 =
      (lam - 1) * Real.sin θ ^ 2 / (lam ^ 2 * Real.cos θ ^ 2 + Real.sin θ ^ 2) := by
  rw [B2D_def, C2D_def]; have := (den2D_pos_local hlam θ).ne'
  have := (den2D_pos_local (sq_pos_of_pos hlam) θ).ne'; field_simp; ring
private lemma B2D_mul_C2D_sub_one_le {lam : ℝ} (hlam : 1 ≤ lam) {θ : ℝ} (hcos : Real.cos θ ≠ 0) :
    0 ≤ B2D lam θ * C2D lam θ - 1 ∧ B2D lam θ * C2D lam θ - 1 ≤ Real.tan θ ^ 2 * lam⁻¹ := by
  have hl0 : 0 < lam := by linarith
  rw [B2D_mul_C2D_sub_one_eq hl0 θ]
  refine ⟨div_nonneg (mul_nonneg (by linarith) (sq_nonneg _))
    (den2D_pos_local (sq_pos_of_pos hl0) θ).le, (div_le_div₀ (by positivity)
    (by nlinarith [sq_nonneg (Real.sin θ)] : (lam - 1) * Real.sin θ ^ 2 ≤ lam * Real.sin θ ^ 2)
    (mul_pos (sq_pos_of_pos hl0) (sq_pos_of_ne_zero hcos))
    (le_add_of_nonneg_right (sq_nonneg _))).trans_eq
    (by rw [Real.tan_eq_sin_div_cos, div_pow]; field_simp)⟩
private lemma one_sub_C2D_eq {lam : ℝ} (hlam : 0 < lam) (θ : ℝ) :
    1 - C2D lam θ = (lam - 1) ^ 2 * Real.cos θ ^ 2 * Real.sin θ ^ 2 /
      (lam ^ 2 * Real.cos θ ^ 2 + Real.sin θ ^ 2) := by
  rw [C2D_def]; have := (den2D_pos_local (sq_pos_of_pos hlam) θ).ne'; field_simp
  rw [show Real.cos θ ^ 2 = 1 - Real.sin θ ^ 2 by linarith [Real.cos_sq_add_sin_sq θ]]; ring
private lemma R2D_pos_local {β lam : ℝ} (hβ : 0 < β) (hlam : 0 < lam) {θ : ℝ}
    (hcos : Real.cos θ ≠ 0) (τ : ℝ) : 0 < R2D β lam θ τ := by
  rw [R2D_def]; have := sq_pos_of_ne_zero hcos; positivity
private lemma longtime_rel_of_abs {β θ τ : ℝ} (hβ : 0 < β) (hcos : Real.cos θ ≠ 0) (hτ : 0 < τ)
    {k m : ℕ} (hmk : k ≤ m + 3) {N : ℝ → ℝ} (c : ℝ)
    (hN : (fun lam ↦ N lam - c * lam⁻¹ ^ m * (β⁻¹ * (Real.exp (-τ) * Real.cos θ ^ 2)))
      =O[atTop] (fun lam ↦ lam⁻¹ ^ k)) :
    (fun lam ↦ N lam / |R2D β lam θ τ| - c * lam⁻¹ ^ m) =O[atTop] (fun lam ↦ lam⁻¹ ^ k) := by
  refine isBigO_div_of_bounds (D := fun lam ↦ |R2D β lam θ τ|) (fun lam ↦ lam⁻¹ ^ 3) |c|
    (by have := sq_pos_of_ne_zero hcos; positivity : 0 < β⁻¹ * (Real.exp (-τ) * Real.cos θ ^ 2))
    (by positivity : 0 ≤ β⁻¹ * (2 / τ ^ 2) * Real.sin θ ^ 2) hN
    ((eventually_ge_atTop (1 : ℝ)).mono fun lam hlam1 ↦ ?_)
  have hl0 : 0 < lam := by linarith
  rw [abs_of_pos (R2D_pos_local hβ hl0 hcos τ), R2D_def]
  refine ⟨by positivity, mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity))
    (by positivity), by
    rw [mul_add, add_sub_cancel_left, abs_of_nonneg (by positivity)]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (exp_neg_mul_le_inv_sq hτ hl0) (by positivity)) (sq_nonneg _)) (by positivity)).trans_eq
      (by ring), by
    rw [abs_mul, abs_of_pos (pow_pos (inv_pos.mpr hl0) m), mul_assoc, ← pow_add]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by positivity)
      (inv_le_one_of_one_le₀ hlam1) hmk) (abs_nonneg c)⟩
end Helpers

/-! ### 2. Theorem 6: Large Timescale Separation (`λ → +∞` at Fixed `τ > 0`) -/

section LongtimeAsymptotics

/-- Theorem 6 (`\eqref{App1_GlobalErr}`, absolute error): as `λ → +∞`,
`|R(τ) - R₁(τ)| = β⁻¹ (e⁻τ - e⁻(τ sec² θ)) cos² θ + O(β⁻¹ λ⁻¹)`. -/
theorem thm_2Derror_longtime_app1_abs {β : ℝ} (hβ : 0 < β) {θ : ℝ} (hcos : Real.cos θ ≠ 0)
    {τ : ℝ} (hτ : 0 < τ) :
    (fun lam : ℝ ↦ |R2D β lam θ τ - R1_2D β lam θ τ| -
      β⁻¹ * (Real.exp (-τ) - Real.exp (-τ * (Real.cos θ)⁻¹ ^ 2)) * Real.cos θ ^ 2) =O[atTop]
      (fun lam ↦ β⁻¹ * lam⁻¹) := by
  have hcos2 := sq_pos_of_ne_zero hcos
  have h1 : (fun lam : ℝ ↦ lam⁻¹ * Real.sin θ ^ 2 * (Real.exp (-τ * lam) -
      Real.exp (-τ * B2D lam θ))) =O[atTop] (fun lam ↦ lam⁻¹) :=
    isBigO_of_bound_eventually (C := Real.sin θ ^ 2) ((eventually_gt_atTop (0 : ℝ)).mono
      fun lam hl0 ↦ by
        have h12 : |Real.exp (-τ * lam) - Real.exp (-τ * B2D lam θ)| ≤ 1 := abs_le.mpr (by
          have := Real.exp_le_one_iff.mpr (by nlinarith : -τ * lam ≤ 0)
          have := Real.exp_le_one_iff.mpr (by nlinarith [(B2D_pos_local hl0 θ).le] :
            -τ * B2D lam θ ≤ 0)
          exact ⟨by linarith [Real.exp_pos (-τ * lam)],
            by linarith [Real.exp_pos (-τ * B2D lam θ)]⟩)
        rw [abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hl0), abs_of_nonneg (sq_nonneg _)]
        exact (mul_le_of_le_one_right (by positivity) h12).trans_eq (by ring))
  have h2 : (fun lam : ℝ ↦ Real.cos θ ^ 2 * (Real.exp (-τ * B2D lam θ) -
      Real.exp (-τ * (Real.cos θ)⁻¹ ^ 2))) =O[atTop] (fun lam ↦ lam⁻¹) :=
    isBigO_of_bound_eventually (C := τ * Real.tan θ ^ 2) ((eventually_gt_atTop (0 : ℝ)).mono
      fun lam hl0 ↦ by
        have h := abs_exp_sub_exp_le
          (by nlinarith [(B2D_pos_local hl0 θ).le] : -τ * B2D lam θ ≤ 0)
          (by nlinarith [sq_nonneg (Real.cos θ)⁻¹] : -τ * (Real.cos θ)⁻¹ ^ 2 ≤ 0)
        rw [← mul_sub (-τ), abs_mul, abs_neg, abs_of_pos hτ] at h
        rw [abs_mul, abs_of_nonneg hcos2.le, abs_of_pos (inv_pos.mpr hl0)]
        refine (mul_le_mul_of_nonneg_left h hcos2.le).trans ?_
        rw [mul_left_comm, ← abs_of_nonneg hcos2.le, ← abs_mul,
          show Real.cos θ ^ 2 * (B2D lam θ - (Real.cos θ)⁻¹ ^ 2) =
            -Real.sin θ ^ 2 / (lam * Real.cos θ ^ 2 + Real.sin θ ^ 2) by
              rw [B2D_def]; field_simp; ring,
          abs_div, abs_neg, abs_of_nonneg (sq_nonneg _), abs_of_pos (den2D_pos_local hl0 θ)]
        exact (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (sq_nonneg _)
          (mul_pos hl0 hcos2) (by linarith [sq_nonneg (Real.sin θ)])) hτ.le).trans_eq
          (by rw [Real.tan_eq_sin_div_cos, div_pow]; ring))
  have hlim : 0 ≤ β⁻¹ * (Real.exp (-τ) - Real.exp (-τ * (Real.cos θ)⁻¹ ^ 2)) * Real.cos θ ^ 2 :=
    mul_nonneg (mul_nonneg (inv_pos.mpr hβ).le
      (sub_nonneg.mpr (Real.exp_le_exp.mpr (by nlinarith [one_le_sec_sq hcos])))) hcos2.le
  have hdiff : (fun lam : ℝ ↦ (R2D β lam θ τ - R1_2D β lam θ τ) -
      β⁻¹ * (Real.exp (-τ) - Real.exp (-τ * (Real.cos θ)⁻¹ ^ 2)) * Real.cos θ ^ 2) =O[atTop]
      (fun lam ↦ β⁻¹ * lam⁻¹) := (isBigO_const_mul_right_iff (inv_ne_zero hβ.ne')).mpr
    (((h1.sub h2).const_mul_left β⁻¹).congr' ((eventually_gt_atTop (0 : ℝ)).mono fun lam hl0 ↦ by
      dsimp only; rw [R2D_def, R1_2D_def, inv_B2D_eq_local hl0 θ]; ring) EventuallyEq.rfl)
  simpa only [abs_of_nonneg hlim] using isBigO_abs_sub_abs hdiff

/-- Theorem 6 (`\eqref{App1_GlobalErr}`): matrix `cgAbsError` form for Approach 1. -/
theorem thm_2Derror_longtime_app1_cgAbsError {β : ℝ} (hβ : 0 < β) {θ : ℝ}
    (hcos : Real.cos θ ≠ 0) {τ : ℝ} (hτ : 0 < τ) :
    (fun lam : ℝ ↦ cgAbsError (cgAutocovApp1 β (drift2D lam) (proj2D θ))
        (cgAutocovFull β (drift2D lam) (proj2D θ)) τ -
      β⁻¹ * (Real.exp (-τ) - Real.exp (-τ * (Real.cos θ)⁻¹ ^ 2)) * Real.cos θ ^ 2) =O[atTop]
      (fun lam ↦ β⁻¹ * lam⁻¹) :=
  atTop_congr_pos (fun _ hl0 ↦ by rw [cgAbsError_app1_drift2D β hl0 θ τ, abs_sub_comm])
    (thm_2Derror_longtime_app1_abs hβ hcos hτ)

/-- Theorem 6 (`\eqref{App1_GlobalErr}`): relative error `1 - e⁻(τ tan² θ) + O(λ⁻¹)`. -/
theorem thm_2Derror_longtime_app1_rel {β : ℝ} (hβ : 0 < β) {θ : ℝ} (hcos : Real.cos θ ≠ 0)
    {τ : ℝ} (hτ : 0 < τ) :
    (fun lam : ℝ ↦ |R2D β lam θ τ - R1_2D β lam θ τ| / |R2D β lam θ τ| -
      (1 - Real.exp (-τ * Real.tan θ ^ 2))) =O[atTop] (fun lam ↦ lam⁻¹) := by
  have hN : (fun lam : ℝ ↦ |R2D β lam θ τ - R1_2D β lam θ τ| -
      (1 - Real.exp (-τ * Real.tan θ ^ 2)) * lam⁻¹ ^ 0 *
        (β⁻¹ * (Real.exp (-τ) * Real.cos θ ^ 2))) =O[atTop] (fun lam ↦ lam⁻¹ ^ 1) :=
    ((isBigO_const_mul_right_iff (inv_ne_zero hβ.ne')).mp
      (thm_2Derror_longtime_app1_abs hβ hcos hτ)).congr' (Filter.Eventually.of_forall fun _ ↦ by
        have := Real.cos_sq_add_sin_sq θ; dsimp only
        rw [pow_zero, mul_one, show -τ * Real.tan θ ^ 2 = -τ * (Real.cos θ)⁻¹ ^ 2 - -τ by
          rw [Real.tan_eq_sin_div_cos, div_pow]; field_simp [pow_ne_zero 2 hcos]; linarith,
          Real.exp_sub]
        field_simp [hβ.ne', Real.exp_ne_zero (-τ), pow_ne_zero 2 hcos])
      (Filter.Eventually.of_forall fun _ ↦ (pow_one _).symm)
  simpa using longtime_rel_of_abs hβ hcos hτ (k := 1) (m := 0) (by omega) _ hN

/-- Theorem 6 (`\eqref{App1_GlobalErr}`): matrix `cgRelError` form for Approach 1. -/
theorem thm_2Derror_longtime_app1_cgRelError {β : ℝ} (hβ : 0 < β) {θ : ℝ}
    (hcos : Real.cos θ ≠ 0) {τ : ℝ} (hτ : 0 < τ) :
    (fun lam : ℝ ↦ cgRelError (cgAutocovApp1 β (drift2D lam) (proj2D θ))
        (cgAutocovFull β (drift2D lam) (proj2D θ)) τ -
      (1 - Real.exp (-τ * Real.tan θ ^ 2))) =O[atTop] (fun lam ↦ lam⁻¹) :=
  atTop_congr_pos (fun _ hl0 ↦ by rw [cgRelError_app1_drift2D β hl0 θ τ, abs_sub_comm])
    (thm_2Derror_longtime_app1_rel hβ hcos hτ)

/-- Theorem 6 (`\eqref{App1_RelErr_Lag1}`): Approach 1 relative error at `τ = 1`. -/
theorem thm_2Derror_longtime_app1_rel_lag1 {β : ℝ} (hβ : 0 < β) {θ : ℝ}
    (hcos : Real.cos θ ≠ 0) :
    (fun lam : ℝ ↦ |R2D β lam θ 1 - R1_2D β lam θ 1| / |R2D β lam θ 1| -
      (1 - Real.exp (-Real.tan θ ^ 2))) =O[atTop] (fun lam ↦ lam⁻¹) := by
  simpa using thm_2Derror_longtime_app1_rel hβ hcos (one_pos : (0 : ℝ) < 1)

/-- Theorem 6 (`\eqref{App1_RelErr_Lag1}`): matrix `cgRelError` form for Approach 1 at `τ = 1`. -/
theorem thm_2Derror_longtime_app1_cgRelError_lag1 {β : ℝ} (hβ : 0 < β) {θ : ℝ}
    (hcos : Real.cos θ ≠ 0) :
    (fun lam : ℝ ↦ cgRelError (cgAutocovApp1 β (drift2D lam) (proj2D θ))
        (cgAutocovFull β (drift2D lam) (proj2D θ)) 1 -
      (1 - Real.exp (-Real.tan θ ^ 2))) =O[atTop] (fun lam ↦ lam⁻¹) := by
  simpa using thm_2Derror_longtime_app1_cgRelError hβ hcos (one_pos : (0 : ℝ) < 1)

/-- General-`τ` `O(λ⁻³)` asymptotic expansion of `β * R₂(τ)` (Appendix A.4 repaired with
`(τ / 2 - 1)` in place of `(τ - 1 / 2)`). -/
theorem R2_2D_longtime_expansion_order3 {β : ℝ} (hβ : β ≠ 0) {θ : ℝ} (hcos : Real.cos θ ≠ 0)
    (τ : ℝ) :
    (fun lam : ℝ ↦ β * R2_2D β lam θ τ -
      (Real.exp (-τ) * Real.cos θ ^ 2 + ((1 - τ) / lam) * Real.exp (-τ) * Real.sin θ ^ 2 +
        τ * Real.exp (-τ) * Real.sin θ ^ 2 *
          ((1 + (τ / 2 - 1) * Real.tan θ ^ 2) / lam ^ 2))) =O[atTop]
      (fun lam ↦ lam⁻¹ ^ 3) := by
  let a := τ * Real.tan θ ^ 2; let d : ℝ → ℝ := fun lam ↦ B2D lam θ * C2D lam θ - 1
  let y : ℝ → ℝ := fun lam ↦ -(τ * d lam)
  let rd : ℝ → ℝ := fun lam ↦ d lam - (Real.tan θ ^ 2 * lam⁻¹ - Real.tan θ ^ 2 * lam⁻¹ ^ 2)
  let P : ℝ → ℝ := fun lam ↦ 1 - a * lam⁻¹ + (a + a ^ 2 / 2) * lam⁻¹ ^ 2
  have hrd : rd =O[atTop] (fun lam ↦ lam⁻¹ ^ 3) :=
    isBigO_of_bound_eventually (C := Real.tan θ ^ 4) ((eventually_ge_atTop (1 : ℝ)).mono
      fun lam hlam ↦ by
        have hl0 : 0 < lam := by linarith
        rw [show rd lam = -(lam - 1) * Real.sin θ ^ 4 / (lam ^ 2 * Real.cos θ ^ 2 *
            (lam ^ 2 * Real.cos θ ^ 2 + Real.sin θ ^ 2)) by
            simp only [rd, d]; rw [B2D_mul_C2D_sub_one_eq hl0 θ, Real.tan_eq_sin_div_cos, div_pow]
            field_simp; ring, abs_div, abs_mul, abs_neg, abs_of_nonneg (sub_nonneg.mpr hlam),
          abs_of_nonneg (by positivity : 0 ≤ Real.sin θ ^ 4),
          abs_of_pos (mul_pos (by positivity) (den2D_pos_local (sq_pos_of_pos hl0) θ)),
          abs_of_pos (pow_pos (inv_pos.mpr hl0) 3)]
        exact (div_le_div₀ (by positivity) (by nlinarith [sq_nonneg (Real.sin θ ^ 2)] :
            (lam - 1) * Real.sin θ ^ 4 ≤ lam * Real.sin θ ^ 4)
          (by positivity : 0 < lam ^ 4 * Real.cos θ ^ 4)
          (by nlinarith [sq_nonneg (lam * Real.cos θ), sq_nonneg (Real.sin θ)])).trans_eq
          (by rw [Real.tan_eq_sin_div_cos, div_pow]; field_simp))
  have hre : (fun lam ↦ Real.exp (y lam) - (1 + y lam + y lam ^ 2 / 2)) =O[atTop]
      (fun lam ↦ lam⁻¹ ^ 3) := isBigO_of_bound_eventually (C := |a| ^ 3)
    ((eventually_ge_atTop (max 1 (|a| + 1))).mono fun lam hlam ↦ by
      have hl0 : 0 < lam := by linarith [(le_max_left 1 _).trans hlam]
      have ⟨h0, h1⟩ := B2D_mul_C2D_sub_one_le ((le_max_left 1 _).trans hlam) hcos
      have hy : |y lam| ≤ |a| * lam⁻¹ := by
        rw [show y lam = -(τ * d lam) from rfl, abs_neg, abs_mul, abs_of_nonneg h0]
        exact (mul_le_mul_of_nonneg_left h1 (abs_nonneg τ)).trans_eq
          (by simp only [a, abs_mul, abs_of_nonneg (sq_nonneg (Real.tan θ))]; ring)
      have hy1 : |y lam| ≤ 1 := hy.trans (by
        have := (le_max_right (1 : ℝ) (|a| + 1)).trans hlam
        nlinarith [inv_nonneg.mpr hl0.le, mul_inv_cancel₀ hl0.ne'])
      rw [abs_of_pos (pow_pos (inv_pos.mpr hl0) 3)]
      exact (abs_exp_sub_one_sub_sq_le hy1).trans
        ((pow_le_pow_left₀ (abs_nonneg _) hy 3).trans_eq (by ring)))
  have hy_plus : (fun lam ↦ y lam + a * lam⁻¹) =O[atTop] (fun lam ↦ lam⁻¹ ^ 2) :=
    (((isBigO_refl (fun lam : ℝ ↦ lam⁻¹ ^ 2) atTop).const_mul_left (τ * Real.tan θ ^ 2)).sub
      ((hrd.const_mul_left τ).trans (isBigO_inv_pow_atTop (by omega : 2 ≤ 3)))).congr'
      (Filter.Eventually.of_forall fun _ ↦ by simp only [y, rd, d, a]; ring) EventuallyEq.rfl
  have hy_minus : (fun lam ↦ y lam - a * lam⁻¹) =O[atTop] (fun lam ↦ lam⁻¹) :=
    (((hy_plus.trans (isBigO_inv_pow_atTop (by omega : 1 ≤ 2))).congr' EventuallyEq.rfl
        (Filter.Eventually.of_forall fun _ ↦ pow_one _)).sub
      ((isBigO_refl (fun lam : ℝ ↦ lam⁻¹) atTop).const_mul_left (2 * a))).congr'
      (Filter.Eventually.of_forall fun _ ↦ by dsimp only; ring) EventuallyEq.rfl
  have hP : (fun lam ↦ Real.exp (y lam) - P lam) =O[atTop] (fun lam ↦ lam⁻¹ ^ 3) :=
    (((hrd.const_mul_left (-τ)).add (((hy_plus.mul hy_minus).const_mul_left (1 / 2)).congr'
      EventuallyEq.rfl (Filter.Eventually.of_forall fun _ ↦ by ring))).add hre).congr'
      (Filter.Eventually.of_forall fun _ ↦ by simp only [P]; ring) EventuallyEq.rfl
  have hBinv : (fun lam ↦ (B2D lam θ)⁻¹) =O[atTop] (fun _ ↦ (1 : ℝ)) :=
    isBigO_of_bound_eventually (C := 1) ((eventually_ge_atTop (1 : ℝ)).mono fun lam hl ↦ by
      rw [abs_of_pos (inv_pos.mpr (B2D_pos_local (by linarith) θ)), abs_one, one_mul]
      exact inv_B2D_le_one hl θ)
  refine ((((hBinv.mul hP).congr' EventuallyEq.rfl (Filter.Eventually.of_forall fun _ ↦
    one_mul _)).add ((isBigO_refl (fun lam : ℝ ↦ lam⁻¹ ^ 3) atTop).const_mul_left
      (Real.sin θ ^ 2 * (a + a ^ 2 / 2)))).const_mul_left (Real.exp (-τ))).congr' ?_
    EventuallyEq.rfl
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hl0
  rw [R2_2D_def, inv_B2D_eq_local hl0 θ, show Real.exp (-τ * B2D lam θ * C2D lam θ) =
    Real.exp (-τ) * Real.exp (y lam) by rw [← Real.exp_add]; congr 1; simp only [y, d]; ring]
  simp only [P, a]; rw [Real.tan_eq_sin_div_cos]; field_simp [hl0.ne']; ring

/-- Counterexample to Appendix A.4 (L1150) at `τ = 1`, `θ = π / 4`. -/
theorem appendixA4_coeff_ne_true_coeff :
    (1 : ℝ) + ((1 : ℝ) - 1 / 2) * Real.tan (Real.pi / 4) ^ 2 ≠
      1 + ((1 : ℝ) / 2 - 1) * Real.tan (Real.pi / 4) ^ 2 := by
  rw [Real.tan_pi_div_four]; norm_num

/-- Theorem 6 (`\eqref{App2_GlobalErr}`, absolute error; valid for all `τ : ℝ`):
`|R(τ) - R₂(τ)| = β⁻¹ (sin² θ / λ) |e⁻(λτ) - e⁻τ (1 - τ)| + O(β⁻¹ λ⁻²)`. -/
theorem thm_2Derror_longtime_app2_abs {β : ℝ} (hβ : 0 < β) {θ : ℝ} (hcos : Real.cos θ ≠ 0)
    (τ : ℝ) :
    (fun lam : ℝ ↦ |R2D β lam θ τ - R2_2D β lam θ τ| -
      β⁻¹ * (Real.sin θ ^ 2 / lam) * |Real.exp (-lam * τ) - Real.exp (-τ) * (1 - τ)|) =O[atTop]
      (fun lam ↦ β⁻¹ * lam⁻¹ ^ 2) := by
  have hdiff : (fun lam : ℝ ↦ (R2D β lam θ τ - R2_2D β lam θ τ) -
      β⁻¹ * (Real.sin θ ^ 2 / lam) * (Real.exp (-lam * τ) - Real.exp (-τ) * (1 - τ))) =O[atTop]
      (fun lam ↦ β⁻¹ * lam⁻¹ ^ 2) := (isBigO_const_mul_right_iff (inv_ne_zero hβ.ne')).mpr
    (((((R2_2D_longtime_expansion_order3 hβ.ne' hcos τ).trans (isBigO_inv_pow_atTop
      (by omega : 2 ≤ 3))).add ((isBigO_refl (fun lam : ℝ ↦ lam⁻¹ ^ 2) atTop).const_mul_left
        (τ * Real.exp (-τ) * Real.sin θ ^ 2 * (1 + (τ / 2 - 1) * Real.tan θ ^ 2)))).const_mul_left
      (-β⁻¹)).congr' (Filter.Eventually.of_forall fun lam ↦ by
        dsimp only; rw [R2D_def, show -lam * τ = -τ * lam by ring]; field_simp [hβ.ne']; ring)
      EventuallyEq.rfl)
  refine (isBigO_abs_sub_abs hdiff).congr' ((eventually_gt_atTop (0 : ℝ)).mono fun _ hl0 ↦ by
    dsimp only; rw [abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hβ),
      abs_of_nonneg (div_nonneg (sq_nonneg _) hl0.le)]) EventuallyEq.rfl

/-- Theorem 6 (`\eqref{App2_GlobalErr}`): matrix `cgAbsError` form for Approach 2. -/
theorem thm_2Derror_longtime_app2_cgAbsError {β : ℝ} (hβ : 0 < β) {θ : ℝ}
    (hcos : Real.cos θ ≠ 0) (τ : ℝ) :
    (fun lam : ℝ ↦ cgAbsError (cgAutocovApp2 β (drift2D lam) (proj2D θ))
        (cgAutocovFull β (drift2D lam) (proj2D θ)) τ -
      β⁻¹ * (Real.sin θ ^ 2 / lam) * |Real.exp (-lam * τ) - Real.exp (-τ) * (1 - τ)|) =O[atTop]
      (fun lam ↦ β⁻¹ * lam⁻¹ ^ 2) :=
  atTop_congr_pos (fun _ hl0 ↦ by rw [cgAbsError_app2_drift2D β hl0 θ τ, abs_sub_comm])
    (thm_2Derror_longtime_app2_abs hβ hcos τ)

/-- Theorem 6 (`\eqref{App2_GlobalErr}`): relative error without `min`. -/
theorem thm_2Derror_longtime_app2_rel_linear {β : ℝ} (hβ : 0 < β) {θ : ℝ}
    (hcos : Real.cos θ ≠ 0) {τ : ℝ} (hτ : 0 < τ) :
    (fun lam : ℝ ↦ |R2D β lam θ τ - R2_2D β lam θ τ| / |R2D β lam θ τ| -
      (|τ - 1| / lam) * Real.tan θ ^ 2) =O[atTop] (fun lam ↦ lam⁻¹ ^ 2) := by
  let c := |τ - 1| * Real.tan θ ^ 2
  have hdiff2 : (fun lam : ℝ ↦
      β⁻¹ * (Real.sin θ ^ 2 / lam) * (Real.exp (-lam * τ) - Real.exp (-τ) * (1 - τ)) -
      (-(β⁻¹ * (Real.sin θ ^ 2 / lam) * (Real.exp (-τ) * (1 - τ))))) =O[atTop]
      (fun lam ↦ lam⁻¹ ^ 2) :=
    (((isBigO_inv_mul_exp_neg hτ).trans (isBigO_inv_pow_atTop (by omega : 2 ≤ 3))).const_mul_left
      (β⁻¹ * Real.sin θ ^ 2)).congr' (Filter.Eventually.of_forall fun lam ↦ by
        dsimp only; rw [show -lam * τ = -τ * lam by ring]; ring) EventuallyEq.rfl
  have h2b : (fun lam : ℝ ↦ β⁻¹ * (Real.sin θ ^ 2 / lam) *
      |Real.exp (-lam * τ) - Real.exp (-τ) * (1 - τ)| -
      c * lam⁻¹ ^ 1 * (β⁻¹ * (Real.exp (-τ) * Real.cos θ ^ 2))) =O[atTop]
      (fun lam ↦ lam⁻¹ ^ 2) := (isBigO_abs_sub_abs hdiff2).congr'
    ((eventually_gt_atTop (0 : ℝ)).mono fun lam hl0 ↦ by
      dsimp only; simp only [abs_neg, abs_mul, abs_of_pos (Real.exp_pos (-τ)),
        abs_of_nonneg (by positivity : 0 ≤ β⁻¹ * (Real.sin θ ^ 2 / lam))]
      rw [show c * lam⁻¹ ^ 1 * (β⁻¹ * (Real.exp (-τ) * Real.cos θ ^ 2)) =
          β⁻¹ * (Real.sin θ ^ 2 / lam) * (Real.exp (-τ) * |1 - τ|) by
          simp only [c, pow_one, abs_sub_comm 1 τ]; rw [← tan_sq_mul_cos_sq hcos]; ring])
    EventuallyEq.rfl
  refine (longtime_rel_of_abs hβ hcos hτ (k := 2) (m := 1) (by omega) c
    ((((isBigO_const_mul_right_iff (inv_ne_zero hβ.ne')).mp
      (thm_2Derror_longtime_app2_abs hβ hcos τ)).add h2b).congr'
      (Filter.Eventually.of_forall fun _ ↦ by ring) EventuallyEq.rfl)).congr'
    (Filter.Eventually.of_forall fun _ ↦ by simp only [c]; ring) EventuallyEq.rfl

/-- Theorem 6 (`\eqref{App2_GlobalErr}`, relative error with `min 1 ...`). -/
theorem thm_2Derror_longtime_app2_rel {β : ℝ} (hβ : 0 < β) {θ : ℝ} (hcos : Real.cos θ ≠ 0)
    {τ : ℝ} (hτ : 0 < τ) :
    (fun lam : ℝ ↦ |R2D β lam θ τ - R2_2D β lam θ τ| / |R2D β lam θ τ| -
      min 1 ((|τ - 1| / lam) * Real.tan θ ^ 2)) =O[atTop] (fun lam ↦ lam⁻¹ ^ 2) :=
  (thm_2Derror_longtime_app2_rel_linear hβ hcos hτ).congr'
    ((eventually_ge_atTop (max 1 (|τ - 1| * Real.tan θ ^ 2))).mono fun lam hlam ↦ by
      dsimp only; rw [min_eq_right (by rw [div_mul_eq_mul_div, div_le_one
        (by linarith [(le_max_left 1 _).trans hlam])]; exact (le_max_right 1 _).trans hlam)])
    EventuallyEq.rfl

/-- Theorem 6 (`\eqref{App2_GlobalErr}`): matrix `cgRelError` form for Approach 2 (with `min`). -/
theorem thm_2Derror_longtime_app2_cgRelError {β : ℝ} (hβ : 0 < β) {θ : ℝ}
    (hcos : Real.cos θ ≠ 0) {τ : ℝ} (hτ : 0 < τ) :
    (fun lam : ℝ ↦ cgRelError (cgAutocovApp2 β (drift2D lam) (proj2D θ))
        (cgAutocovFull β (drift2D lam) (proj2D θ)) τ -
      min 1 ((|τ - 1| / lam) * Real.tan θ ^ 2)) =O[atTop] (fun lam ↦ lam⁻¹ ^ 2) :=
  atTop_congr_pos (fun _ hl0 ↦ by rw [cgRelError_app2_drift2D β hl0 θ τ, abs_sub_comm])
    (thm_2Derror_longtime_app2_rel hβ hcos hτ)

/-- Theorem 6 (`\eqref{App2_GlobalErr}`): matrix `cgRelError` form for Approach 2 (no `min`). -/
theorem thm_2Derror_longtime_app2_cgRelError_linear {β : ℝ} (hβ : 0 < β) {θ : ℝ}
    (hcos : Real.cos θ ≠ 0) {τ : ℝ} (hτ : 0 < τ) :
    (fun lam : ℝ ↦ cgRelError (cgAutocovApp2 β (drift2D lam) (proj2D θ))
        (cgAutocovFull β (drift2D lam) (proj2D θ)) τ -
      (|τ - 1| / lam) * Real.tan θ ^ 2) =O[atTop] (fun lam ↦ lam⁻¹ ^ 2) :=
  atTop_congr_pos (fun _ hl0 ↦ by rw [cgRelError_app2_drift2D β hl0 θ τ, abs_sub_comm])
    (thm_2Derror_longtime_app2_rel_linear hβ hcos hτ)

/-- Theorem 6 (`\eqref{App2_RelErr_Lag1}`, `\eqref{ACF_long_summary}`):
`|R(1) - R₂(1)| / |R(1)| = tan² θ |1 - ½ tan² θ| / λ² + O(λ⁻³)`. -/
theorem thm_2Derror_longtime_app2_rel_lag1 {β : ℝ} (hβ : 0 < β) {θ : ℝ}
    (hcos : Real.cos θ ≠ 0) :
    (fun lam : ℝ ↦ |R2D β lam θ 1 - R2_2D β lam θ 1| / |R2D β lam θ 1| -
      Real.tan θ ^ 2 * |1 - (1 / 2 : ℝ) * Real.tan θ ^ 2| / lam ^ 2) =O[atTop]
      (fun lam ↦ lam⁻¹ ^ 3) := by
  let c := Real.tan θ ^ 2 * |1 - (1 / 2 : ℝ) * Real.tan θ ^ 2|
  let Y : ℝ → ℝ := fun lam ↦
    -(β⁻¹ * Real.exp (-1) * Real.sin θ ^ 2 * (1 - (1 / 2 : ℝ) * Real.tan θ ^ 2) / lam ^ 2)
  have hY : (fun lam ↦ (R2D β lam θ 1 - R2_2D β lam θ 1) - Y lam) =O[atTop]
      (fun lam ↦ lam⁻¹ ^ 3) := (((R2_2D_longtime_expansion_order3 hβ.ne' hcos 1).const_mul_left
    (-β⁻¹)).add ((isBigO_inv_mul_exp_neg one_pos).const_mul_left (β⁻¹ * Real.sin θ ^ 2))).congr'
    (Filter.Eventually.of_forall fun _ ↦ by
      dsimp only; rw [R2D_def]; simp only [Y]; field_simp [hβ.ne']; ring) EventuallyEq.rfl
  refine (longtime_rel_of_abs hβ hcos one_pos (k := 3) (m := 2) (by omega) c
    ((isBigO_abs_sub_abs hY).congr' ((eventually_gt_atTop (0 : ℝ)).mono fun lam hl0 ↦ by
      dsimp only; rw [show |Y lam| = c * lam⁻¹ ^ 2 * (β⁻¹ * (Real.exp (-1) * Real.cos θ ^ 2)) by
        simp only [Y, c, abs_neg, abs_div, abs_mul, abs_of_pos (inv_pos.mpr hβ),
          abs_of_pos (Real.exp_pos (-1)), abs_of_nonneg (sq_nonneg (Real.sin θ)),
          abs_of_pos (sq_pos_of_pos hl0)]
        rw [← tan_sq_mul_cos_sq hcos]; ring]) EventuallyEq.rfl)).congr'
    (Filter.Eventually.of_forall fun _ ↦ by simp only [c, inv_pow, div_eq_mul_inv])
    EventuallyEq.rfl

/-- Theorem 6 (`\eqref{App2_RelErr_Lag1}`): matrix `cgRelError` form for Approach 2 at `τ = 1`. -/
theorem thm_2Derror_longtime_app2_cgRelError_lag1 {β : ℝ} (hβ : 0 < β) {θ : ℝ}
    (hcos : Real.cos θ ≠ 0) :
    (fun lam : ℝ ↦ cgRelError (cgAutocovApp2 β (drift2D lam) (proj2D θ))
        (cgAutocovFull β (drift2D lam) (proj2D θ)) 1 -
      Real.tan θ ^ 2 * |1 - (1 / 2 : ℝ) * Real.tan θ ^ 2| / lam ^ 2) =O[atTop]
      (fun lam ↦ lam⁻¹ ^ 3) :=
  atTop_congr_pos (fun _ hl0 ↦ by rw [cgRelError_app2_drift2D β hl0 θ 1, abs_sub_comm])
    (thm_2Derror_longtime_app2_rel_lag1 hβ hcos)

end LongtimeAsymptotics

/-! ### 3. Theorem 7: Short Lag-Time Regime (`τ ≪ λ⁻¹ ≪ 1`) -/

section ShorttimeAsymptotics

/-- Joint asymptotic filter for `τ ≪ λ⁻¹ ≪ 1` on `(λ, τ) : ℝ × ℝ`. -/
def shortTimeRegimeFilter : Filter (ℝ × ℝ) :=
  comap Prod.fst atTop ⊓ comap (fun p : ℝ × ℝ ↦ p.1 * p.2) (𝓝[>] 0)

/-- Definitional expansion of `shortTimeRegimeFilter`. -/
theorem shortTimeRegimeFilter_def :
    shortTimeRegimeFilter =
      comap Prod.fst atTop ⊓ comap (fun p : ℝ × ℝ ↦ p.1 * p.2) (𝓝[>] 0) := by rfl

/-- Basis characterization of `∀ᶠ p in shortTimeRegimeFilter, P p`. -/
theorem eventually_shortTimeRegimeFilter (P : ℝ × ℝ → Prop) :
    (∀ᶠ p in shortTimeRegimeFilter, P p) ↔ ∃ M > (0 : ℝ), ∃ δ > (0 : ℝ),
      ∀ lam τ : ℝ, M ≤ lam → 0 < lam * τ → lam * τ < δ → P (lam, τ) := by
  rw [shortTimeRegimeFilter_def, Filter.eventually_inf]
  refine ⟨fun ⟨s, hs, t, ht, hst⟩ ↦ ?_, fun ⟨M, _, δ, hδ, h⟩ ↦ ⟨Prod.fst ⁻¹' Set.Ici M,
    ⟨_, Filter.Ici_mem_atTop M, fun _ ↦ id⟩, (fun p : ℝ × ℝ ↦ p.1 * p.2) ⁻¹' Set.Ioo 0 δ,
    ⟨_, Ioo_mem_nhdsGT hδ, fun _ ↦ id⟩, fun p ⟨h1, h2⟩ ↦ h p.1 p.2 h1 h2.1 h2.2⟩⟩
  obtain ⟨_, hA, hAs⟩ := Filter.mem_comap.mp hs; obtain ⟨M₁, hM₁⟩ := Filter.mem_atTop_sets.mp hA
  obtain ⟨_, hB, hBt⟩ := Filter.mem_comap.mp ht
  obtain ⟨U, hU, hUB⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hB
  obtain ⟨δ, hδ, hδU⟩ := Metric.mem_nhds_iff.mp hU
  exact ⟨max M₁ 1, by positivity, δ, hδ, fun lam τ hl hp ht ↦ hst (lam, τ) ⟨hAs (hM₁ lam
    ((le_max_left M₁ 1).trans hl)), hBt (hUB ⟨hδU (by
      simpa only [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hp] using ht), hp⟩)⟩⟩

/-- `shortTimeRegimeFilter` is non-trivial (`NeBot`). -/
instance neBot_shortTimeRegimeFilter : NeBot shortTimeRegimeFilter := by
  rw [neBot_iff, ne_eq, ← Filter.eventually_false_iff_eq_bot, eventually_shortTimeRegimeFilter]
  rintro ⟨M, _, δ, hδ, h⟩
  have hm : max M 1 * ((δ / 2) / max M 1) = δ / 2 := mul_div_cancel₀ _ (by positivity)
  exact h (max M 1) ((δ / 2) / max M 1) (le_max_left M 1)
    (by rw [hm]; linarith) (by rw [hm]; linarith)

private lemma eventually_shortTimeRegimeFilter_region (θ : ℝ) :
    ∀ᶠ p in shortTimeRegimeFilter, 0 < p.1 ∧ 1 ≤ p.1 ∧ (Real.cos θ)⁻¹ ^ 2 ≤ p.1 ∧
      0 < p.2 ∧ p.2 ≤ 1 / 2 ∧ p.1 * p.2 ≤ 1 / 2 := by
  rw [eventually_shortTimeRegimeFilter]
  refine ⟨max 1 ((Real.cos θ)⁻¹ ^ 2), by positivity, 1 / 2, by norm_num, fun lam τ hl hp ht ↦ ?_⟩
  have hl0 : 0 < lam := by linarith [le_max_left (1 : ℝ) ((Real.cos θ)⁻¹ ^ 2)]
  exact ⟨hl0, (le_max_left 1 _).trans hl, (le_max_right 1 _).trans hl,
    (div_pos hp hl0).trans_eq (by field_simp), by nlinarith [(le_max_left 1 _).trans hl], ht.le⟩
private lemma short_congr_pos (θ : ℝ) {f₁ f₂ L g : ℝ × ℝ → ℝ}
    (h : ∀ lam τ : ℝ, 0 < lam → f₁ (lam, τ) = f₂ (lam, τ))
    (ho : (fun p ↦ f₂ p - L p) =O[shortTimeRegimeFilter] g) :
    (fun p ↦ f₁ p - L p) =O[shortTimeRegimeFilter] g :=
  ho.congr' ((eventually_shortTimeRegimeFilter_region θ).mono fun ⟨lam, τ⟩ ⟨hl0, _⟩ ↦ by
    dsimp only at hl0 ⊢; rw [h lam τ hl0]) EventuallyEq.rfl
private lemma shorttime_inv_B2D_exp_isBigO {β : ℝ} (hβ : 0 < β) {θ : ℝ} (hcos : Real.cos θ ≠ 0)
    (k : ℕ) (a : ℝ) {c g : ℝ × ℝ → ℝ}
    (he : ∀ x : ℝ, 0 ≤ x → x ≤ 1 → |Real.exp (-x) - (1 - x + a * x ^ 2)| ≤ x ^ k)
    (hc : ∀ᶠ p in shortTimeRegimeFilter, 0 ≤ c p ∧ c p ≤ 1)
    (hg : ∀ᶠ p in shortTimeRegimeFilter, 0 ≤ g p ∧ p.2 ^ k ≤ g p) :
    (fun p : ℝ × ℝ ↦ β⁻¹ * (B2D p.1 θ)⁻¹ * Real.exp (-p.2 * B2D p.1 θ * c p) -
      β⁻¹ * ((B2D p.1 θ)⁻¹ - c p * p.2 + a * (c p * p.2) ^ 2 * B2D p.1 θ)) =O[
      shortTimeRegimeFilter] g := by
  refine isBigO_of_bound_eventually (C := β⁻¹ * (Real.cos θ)⁻¹ ^ (2 * k)) ?_
  filter_upwards [eventually_shortTimeRegimeFilter_region θ, hc, hg] with ⟨lam, τ⟩
    ⟨hl0, hl1, hsec, hτ, _, hlt⟩ ⟨hc0, hc1⟩ ⟨hg0, hτg⟩
  dsimp only at *; have hB0 := B2D_pos_local hl0 θ
  have hnn : 0 ≤ τ * B2D lam θ * c (lam, τ) := mul_nonneg (mul_nonneg hτ.le hB0.le) hc0
  have hBC : τ * B2D lam θ * c (lam, τ) ≤ (Real.cos θ)⁻¹ ^ 2 * τ :=
    (mul_le_mul (mul_le_mul_of_nonneg_left (B2D_le_sec_sq hl0 hcos) hτ.le) hc1 hc0
      (by positivity)).trans_eq (by ring)
  rw [show β⁻¹ * (B2D lam θ)⁻¹ * Real.exp (-τ * B2D lam θ * c (lam, τ)) -
      β⁻¹ * ((B2D lam θ)⁻¹ - c (lam, τ) * τ + a * (c (lam, τ) * τ) ^ 2 * B2D lam θ) =
      β⁻¹ * ((B2D lam θ)⁻¹ * (Real.exp (-(τ * B2D lam θ * c (lam, τ))) -
        (1 - τ * B2D lam θ * c (lam, τ) + a * (τ * B2D lam θ * c (lam, τ)) ^ 2))) by
      field_simp [hB0.ne'],
    abs_mul, abs_of_pos (inv_pos.mpr hβ), abs_mul, abs_of_pos (inv_pos.mpr hB0),
    abs_of_nonneg hg0]
  exact (mul_le_mul_of_nonneg_left ((mul_le_of_le_one_left (abs_nonneg _)
    (inv_B2D_le_one hl1 θ)).trans (((he _ hnn (hBC.trans (by nlinarith))).trans
      ((pow_le_pow_left₀ hnn hBC k).trans_eq (by rw [mul_pow, ← pow_mul]))).trans
      (mul_le_mul_of_nonneg_left hτg (by rw [pow_mul]; positivity)))) (by positivity)).trans_eq
    (by ring)
private lemma shorttime_R2D_of_taylor {β : ℝ} (hβ : 0 < β) (θ : ℝ) (k : ℕ) (a : ℝ)
    {g : ℝ × ℝ → ℝ}
    (he : ∀ x : ℝ, 0 ≤ x → x ≤ 1 → |Real.exp (-x) - (1 - x + a * x ^ 2)| ≤ x ^ k)
    (hg : ∀ᶠ p in shortTimeRegimeFilter,
      0 ≤ g p ∧ p.2 ^ k ≤ g p ∧ p.1⁻¹ * (p.1 * p.2) ^ k ≤ g p) :
    (fun p ↦ R2D β p.1 θ p.2 - β⁻¹ * ((B2D p.1 θ)⁻¹ - p.2 + a * p.2 ^ 2 *
      (1 + (p.1 - 1) * Real.sin θ ^ 2))) =O[shortTimeRegimeFilter] g := by
  refine isBigO_of_bound_eventually (C := β⁻¹ * 2) ?_
  filter_upwards [eventually_shortTimeRegimeFilter_region 0, hg] with ⟨lam, τ⟩
    ⟨hl0, _, _, hτ, hτ12, hlt⟩ ⟨hg0, hτg, hltg⟩
  dsimp only at *
  rw [show R2D β lam θ τ - β⁻¹ * ((B2D lam θ)⁻¹ - τ + a * τ ^ 2 * (1 + (lam - 1) *
      Real.sin θ ^ 2)) = β⁻¹ * (Real.cos θ ^ 2 * (Real.exp (-τ) - (1 - τ + a * τ ^ 2)) +
      Real.sin θ ^ 2 * (lam⁻¹ * (Real.exp (-(lam * τ)) - (1 - lam * τ + a * (lam * τ) ^ 2)))) by
      rw [R2D_def, inv_B2D_eq_local hl0 θ, show Real.cos θ ^ 2 = 1 - Real.sin θ ^ 2 by
        linarith [Real.cos_sq_add_sin_sq θ], show -τ * lam = -(lam * τ) by ring]
      field_simp; ring, abs_mul, abs_of_pos (inv_pos.mpr hβ), abs_of_nonneg hg0]
  exact (mul_le_mul_of_nonneg_left (abs_cos_sin_comb_le (a := g (lam, τ)) (b := g (lam, τ))
    ((he τ hτ.le (by linarith)).trans hτg) (by
      rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr hl0.le)]
      exact (mul_le_mul_of_nonneg_left (he (lam * τ) (by positivity) (by linarith))
        (by positivity)).trans hltg)) (by positivity)).trans_eq (by ring)
private lemma shorttime_rel_of_abs {β θ : ℝ} (hβ : 0 < β) (hcos : Real.cos θ ≠ 0)
    {N L g : ℝ × ℝ → ℝ} (C₀ : ℝ)
    (hN : (fun p ↦ N p - L p * (β⁻¹ * Real.cos θ ^ 2)) =O[shortTimeRegimeFilter] g)
    (hg : ∀ᶠ p in shortTimeRegimeFilter, 0 ≤ g p ∧ |L p| * p.1⁻¹ ≤ C₀ * g p) :
    (fun p ↦ N p / R2D β p.1 θ p.2 - L p) =O[shortTimeRegimeFilter] g := by
  refine isBigO_div_of_bounds (D := fun p ↦ R2D β p.1 θ p.2) (fun p ↦ p.1⁻¹) C₀
    (mul_pos (inv_pos.mpr hβ) (half_pos (sq_pos_of_ne_zero hcos)))
    (by positivity : 0 ≤ 2 * β⁻¹) hN ?_
  filter_upwards [hg, eventually_shortTimeRegimeFilter_region θ] with ⟨lam, τ⟩ ⟨hg_nn, hLg⟩
    ⟨hl0, _, _, hτ, _, hlt⟩
  dsimp only at *; have hτl : τ ≤ lam⁻¹ := by rw [inv_eq_one_div, le_div_iff₀ hl0]; linarith
  refine ⟨hg_nn, ?_, ?_, hLg⟩
  · rw [R2D_def]; exact mul_le_mul_of_nonneg_left (by
      nlinarith [Real.one_sub_le_exp_neg τ, sq_nonneg (Real.cos θ),
        (by positivity : 0 ≤ lam⁻¹ * Real.exp (-τ * lam) * Real.sin θ ^ 2)]) (by positivity)
  · have h1 : |Real.exp (-τ) - 1| ≤ τ := abs_le.mpr ⟨by linarith [Real.one_sub_le_exp_neg τ],
      by linarith [Real.exp_le_one_iff.mpr (by linarith : -τ ≤ 0)]⟩
    have h2 : |lam⁻¹ * Real.exp (-τ * lam)| ≤ lam⁻¹ := (abs_of_nonneg (by positivity)).trans_le
      (mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr (by nlinarith)))
    rw [show R2D β lam θ τ - β⁻¹ * Real.cos θ ^ 2 = β⁻¹ * (Real.cos θ ^ 2 * (Real.exp (-τ) - 1) +
        Real.sin θ ^ 2 * (lam⁻¹ * Real.exp (-τ * lam))) by rw [R2D_def]; ring,
      abs_mul, abs_of_pos (inv_pos.mpr hβ)]
    exact (mul_le_mul_of_nonneg_left ((abs_cos_sin_comb_le h1 h2).trans
      (by linarith : τ + lam⁻¹ ≤ 2 * lam⁻¹)) (by positivity)).trans_eq (by ring)

/-- Theorem 7 (`\eqref{ACF_App1_short}`): Approach 1 absolute error on `shortTimeRegimeFilter`. -/
theorem thm_2Derror_shorttime_app1_abs {β : ℝ} (hβ : 0 < β) {θ : ℝ} (hcos : Real.cos θ ≠ 0) :
    (fun p : ℝ × ℝ ↦ |R1_2D β p.1 θ p.2 - R2D β p.1 θ p.2| -
      (1 / 2 : ℝ) * β⁻¹ * p.2 ^ 2 * (p.1 - 1) * Real.sin θ ^ 2) =O[shortTimeRegimeFilter]
      (fun p ↦ p.2 ^ 2 + p.1 ^ 3 * p.2 ^ 3) := by
  have hR2D := shorttime_R2D_of_taylor (g := fun p ↦ p.2 ^ 2 + p.1 ^ 3 * p.2 ^ 3) hβ θ 3 (1 / 2)
    (fun _ ↦ exp_neg_sub_quad_le)
    ((eventually_shortTimeRegimeFilter_region 0).mono fun ⟨lam, τ⟩ ⟨hl0, hl1, _, hτ, _⟩ ↦ by
      dsimp only at *; have : lam⁻¹ * (lam * τ) ^ 3 = lam ^ 2 * τ ^ 3 := by field_simp [hl0.ne']
      exact ⟨by positivity, by nlinarith [sq_nonneg τ, (by positivity : 0 ≤ lam ^ 3 * τ ^ 3)],
        le_add_of_nonneg_of_le (sq_nonneg _) (by
          rw [this]; exact mul_le_mul_of_nonneg_right (by nlinarith) (by positivity))⟩)
  have hR1 : (fun p : ℝ × ℝ ↦ R1_2D β p.1 θ p.2 - β⁻¹ * ((B2D p.1 θ)⁻¹ - p.2 +
      (1 / 2) * p.2 ^ 2 * B2D p.1 θ)) =O[shortTimeRegimeFilter]
      (fun p ↦ p.2 ^ 2 + p.1 ^ 3 * p.2 ^ 3) :=
    (shorttime_inv_B2D_exp_isBigO (g := fun p ↦ p.2 ^ 2 + p.1 ^ 3 * p.2 ^ 3) hβ hcos 3 (1 / 2)
      (fun _ ↦ exp_neg_sub_quad_le) (Filter.Eventually.of_forall fun _ ↦ ⟨zero_le_one, le_rfl⟩)
      ((eventually_shortTimeRegimeFilter_region θ).mono fun ⟨lam, τ⟩ ⟨_, _, _, hτ, _⟩ ↦
        ⟨by positivity, by dsimp only; nlinarith [sq_nonneg τ,
          (by positivity : 0 ≤ lam ^ 3 * τ ^ 3)]⟩)).congr'
      (Filter.Eventually.of_forall fun ⟨_, _⟩ ↦ by dsimp only; rw [R1_2D_def, mul_one, one_mul])
      EventuallyEq.rfl
  have hBterm : (fun p : ℝ × ℝ ↦ β⁻¹ * ((1 / 2 : ℝ) * p.2 ^ 2 * (B2D p.1 θ - 1))) =O[
      shortTimeRegimeFilter] (fun p ↦ p.2 ^ 2 + p.1 ^ 3 * p.2 ^ 3) :=
    isBigO_of_bound_eventually (C := β⁻¹ * (1 / 2) * (Real.cos θ)⁻¹ ^ 2)
      ((eventually_shortTimeRegimeFilter_region θ).mono fun ⟨lam, τ⟩ ⟨hl0, _, _, hτ, _⟩ ↦ by
        dsimp only at hl0 hτ ⊢
        have hBsub : |B2D lam θ - 1| ≤ (Real.cos θ)⁻¹ ^ 2 := abs_le.mpr
          ⟨by linarith [B2D_pos_local hl0 θ, one_le_sec_sq hcos],
           by linarith [B2D_le_sec_sq hl0 hcos, one_le_sec_sq hcos]⟩
        rw [abs_mul, abs_of_pos (inv_pos.mpr hβ), abs_mul,
          abs_of_nonneg (by positivity : 0 ≤ (1 / 2 : ℝ) * τ ^ 2),
          abs_of_nonneg (by positivity : 0 ≤ τ ^ 2 + lam ^ 3 * τ ^ 3), ← mul_assoc]
        exact ((mul_le_mul_of_nonneg_left hBsub (by positivity)).trans_eq (by ring)).trans
          (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (by positivity)))
  have hdiff : (fun p : ℝ × ℝ ↦ (R2D β p.1 θ p.2 - R1_2D β p.1 θ p.2) -
      (1 / 2 : ℝ) * β⁻¹ * p.2 ^ 2 * (p.1 - 1) * Real.sin θ ^ 2) =O[shortTimeRegimeFilter]
      (fun p ↦ p.2 ^ 2 + p.1 ^ 3 * p.2 ^ 3) := ((hR2D.sub hR1).sub hBterm).congr'
    (Filter.Eventually.of_forall fun ⟨_, _⟩ ↦ by dsimp only; ring) EventuallyEq.rfl
  refine (isBigO_abs_sub_abs hdiff).congr' ((eventually_shortTimeRegimeFilter_region θ).mono
    fun ⟨lam, τ⟩ ⟨_, hlam1, _⟩ ↦ by
      dsimp only; rw [abs_sub_comm, abs_of_nonneg
        (mul_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr hlam1)) (sq_nonneg _))])
    EventuallyEq.rfl

/-- Theorem 7 (`\eqref{ACF_App1_short}`): matrix `cgAbsError` form for Approach 1. -/
theorem thm_2Derror_shorttime_app1_cgAbsError {β : ℝ} (hβ : 0 < β) {θ : ℝ}
    (hcos : Real.cos θ ≠ 0) :
    (fun p : ℝ × ℝ ↦ cgAbsError (cgAutocovApp1 β (drift2D p.1) (proj2D θ))
        (cgAutocovFull β (drift2D p.1) (proj2D θ)) p.2 -
      (1 / 2 : ℝ) * β⁻¹ * p.2 ^ 2 * (p.1 - 1) * Real.sin θ ^ 2) =O[shortTimeRegimeFilter]
      (fun p ↦ p.2 ^ 2 + p.1 ^ 3 * p.2 ^ 3) :=
  short_congr_pos θ (fun _ τ hl0 ↦ cgAbsError_app1_drift2D β hl0 θ τ)
    (thm_2Derror_shorttime_app1_abs hβ hcos)

/-- Theorem 7 (`\eqref{ACF_App2_short}`, `\eqref{ACF_short_summary}`): Approach 1 rel. error. -/
theorem thm_2Derror_shorttime_app1_rel {β : ℝ} (hβ : 0 < β) {θ : ℝ} (hcos : Real.cos θ ≠ 0) :
    (fun p : ℝ × ℝ ↦ |R1_2D β p.1 θ p.2 - R2D β p.1 θ p.2| / R2D β p.1 θ p.2 -
      (1 / 2 : ℝ) * p.2 ^ 2 * (p.1 - 1) * Real.tan θ ^ 2) =O[shortTimeRegimeFilter]
      (fun p ↦ p.2 ^ 2 + p.1 ^ 3 * p.2 ^ 3) :=
  shorttime_rel_of_abs hβ hcos ((1 / 2 : ℝ) * Real.tan θ ^ 2)
    ((thm_2Derror_shorttime_app1_abs hβ hcos).congr' (Filter.Eventually.of_forall fun ⟨_, _⟩ ↦ by
      dsimp only; rw [← tan_sq_mul_cos_sq hcos]; ring) EventuallyEq.rfl)
    ((eventually_shortTimeRegimeFilter_region θ).mono fun ⟨lam, τ⟩ ⟨hl0, hlam1, _, hτ, _⟩ ↦ by
      dsimp only at hl0 hlam1 hτ ⊢
      have hsub : (lam - 1) * lam⁻¹ ≤ 1 := (div_le_one hl0).mpr (by linarith)
      rw [abs_of_nonneg (mul_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr hlam1))
        (sq_nonneg _))]
      exact ⟨by positivity, (mul_le_mul_of_nonneg_left (le_add_of_le_of_nonneg
        (mul_le_of_le_one_right (sq_nonneg _) hsub) (by positivity)) (by positivity)).trans_eq'
        (by ring)⟩)

/-- Theorem 7 (`\eqref{ACF_short_summary}`): matrix `cgRelError` form for Approach 1. -/
theorem thm_2Derror_shorttime_app1_cgRelError {β : ℝ} (hβ : 0 < β) {θ : ℝ}
    (hcos : Real.cos θ ≠ 0) :
    (fun p : ℝ × ℝ ↦ cgRelError (cgAutocovApp1 β (drift2D p.1) (proj2D θ))
        (cgAutocovFull β (drift2D p.1) (proj2D θ)) p.2 -
      (1 / 2 : ℝ) * p.2 ^ 2 * (p.1 - 1) * Real.tan θ ^ 2) =O[shortTimeRegimeFilter]
      (fun p ↦ p.2 ^ 2 + p.1 ^ 3 * p.2 ^ 3) :=
  short_congr_pos θ (fun lam τ hl0 ↦ by
    rw [cgRelError_app1_drift2D β hl0 θ τ, abs_of_pos (R2D_pos_local hβ hl0 hcos τ)])
    (thm_2Derror_shorttime_app1_rel hβ hcos)

/-- Theorem 7: Approach 2 absolute error on `shortTimeRegimeFilter`. -/
theorem thm_2Derror_shorttime_app2_abs {β : ℝ} (hβ : 0 < β) {θ : ℝ} (hcos : Real.cos θ ≠ 0) :
    (fun p : ℝ × ℝ ↦ |R2_2D β p.1 θ p.2 - R2D β p.1 θ p.2| -
      β⁻¹ * p.2 * Real.sin θ ^ 2) =O[shortTimeRegimeFilter]
      (fun p ↦ p.2 * p.1⁻¹ + p.1 * p.2 ^ 2) := by
  have hexp : ∀ x, 0 ≤ x → x ≤ 1 → |Real.exp (-x) - (1 - x + (0 : ℝ) * x ^ 2)| ≤ x ^ 2 :=
    fun x h0 h1 ↦ by simpa only [zero_mul, add_zero] using exp_neg_sub_one_sub_le h0 h1
  have hR2D := shorttime_R2D_of_taylor (g := fun p ↦ p.2 * p.1⁻¹ + p.1 * p.2 ^ 2) hβ θ 2 0 hexp
    ((eventually_shortTimeRegimeFilter_region 0).mono fun ⟨lam, τ⟩ ⟨hl0, hl1, _, hτ, _⟩ ↦ by
      dsimp only; have : lam⁻¹ * (lam * τ) ^ 2 = lam * τ ^ 2 := by field_simp [hl0.ne']
      exact ⟨by positivity, le_add_of_nonneg_of_le (by positivity)
        (le_mul_of_one_le_left (sq_nonneg _) hl1), by
        rw [this]; exact le_add_of_nonneg_left (by positivity)⟩)
  have hR2 : (fun p : ℝ × ℝ ↦ R2_2D β p.1 θ p.2 - β⁻¹ * ((B2D p.1 θ)⁻¹ - C2D p.1 θ * p.2)) =O[
      shortTimeRegimeFilter] (fun p ↦ p.2 * p.1⁻¹ + p.1 * p.2 ^ 2) :=
    (shorttime_inv_B2D_exp_isBigO (g := fun p ↦ p.2 * p.1⁻¹ + p.1 * p.2 ^ 2)
      (c := fun p ↦ C2D p.1 θ) hβ hcos 2 0 hexp
      ((eventually_shortTimeRegimeFilter_region θ).mono fun ⟨lam, _⟩ ⟨hl0, _⟩ ↦
        ⟨by rw [C2D_def]; positivity, sub_nonneg.mp ((one_sub_C2D_eq hl0 θ).symm ▸
          div_nonneg (by positivity) (den2D_pos_local (sq_pos_of_pos hl0) θ).le)⟩)
      ((eventually_shortTimeRegimeFilter_region θ).mono fun ⟨lam, τ⟩ ⟨_, hl1, _, hτ, _⟩ ↦
        ⟨by positivity, le_add_of_nonneg_of_le (by positivity)
          (le_mul_of_one_le_left (sq_nonneg τ) hl1)⟩)).congr'
      (Filter.Eventually.of_forall fun ⟨_, _⟩ ↦ by
        dsimp only; rw [R2_2D_def, zero_mul, zero_mul, add_zero]) EventuallyEq.rfl
  have hCterm : (fun p : ℝ × ℝ ↦ β⁻¹ * (1 - C2D p.1 θ - Real.sin θ ^ 2) * p.2) =O[
      shortTimeRegimeFilter] (fun p ↦ p.2 * p.1⁻¹ + p.1 * p.2 ^ 2) :=
    isBigO_of_bound_eventually (C := β⁻¹ * ((2 * Real.cos θ ^ 2 + 1) / Real.cos θ ^ 2))
      ((eventually_shortTimeRegimeFilter_region θ).mono fun ⟨lam, τ⟩ ⟨hl0, hl1, _, hτ, _⟩ ↦ by
        dsimp only at hl0 hl1 hτ ⊢; have hc2 := Real.cos_sq_add_sin_sq θ
        have hnum : |-2 * lam * Real.cos θ ^ 2 + (Real.cos θ ^ 2 - Real.sin θ ^ 2)| ≤
            lam * (2 * Real.cos θ ^ 2 + 1) := abs_le.mpr
          ⟨by nlinarith [sq_nonneg (Real.cos θ), sq_nonneg (Real.sin θ)],
           by nlinarith [sq_nonneg (Real.cos θ), sq_nonneg (Real.sin θ)]⟩
        rw [show 1 - C2D lam θ - Real.sin θ ^ 2 = Real.sin θ ^ 2 * (-2 * lam * Real.cos θ ^ 2 +
            (Real.cos θ ^ 2 - Real.sin θ ^ 2)) / (lam ^ 2 * Real.cos θ ^ 2 + Real.sin θ ^ 2) by
            rw [one_sub_C2D_eq hl0 θ]; field_simp; nlinarith,
          abs_mul, abs_mul, abs_div, abs_mul, abs_of_pos (inv_pos.mpr hβ), abs_of_pos hτ,
          abs_of_nonneg (sq_nonneg _), abs_of_pos (den2D_pos_local (sq_pos_of_pos hl0) θ),
          abs_of_nonneg (by positivity : 0 ≤ τ * lam⁻¹ + lam * τ ^ 2)]
        have hC : Real.sin θ ^ 2 *
            |-2 * lam * Real.cos θ ^ 2 + (Real.cos θ ^ 2 - Real.sin θ ^ 2)| /
            (lam ^ 2 * Real.cos θ ^ 2 + Real.sin θ ^ 2) ≤
            ((2 * Real.cos θ ^ 2 + 1) / Real.cos θ ^ 2) * lam⁻¹ :=
          (div_le_div₀ (by positivity) (mul_le_mul (Real.sin_sq_le_one θ) hnum (abs_nonneg _)
            (by positivity)) (by positivity : 0 < lam ^ 2 * Real.cos θ ^ 2)
            (le_add_of_nonneg_right (sq_nonneg _))).trans_eq (by field_simp)
        rw [mul_assoc β⁻¹]
        exact (mul_le_mul_of_nonneg_left (((mul_le_mul_of_nonneg_right hC hτ.le).trans_eq
          (by ring : (2 * Real.cos θ ^ 2 + 1) / Real.cos θ ^ 2 * lam⁻¹ * τ =
            (2 * Real.cos θ ^ 2 + 1) / Real.cos θ ^ 2 * (τ * lam⁻¹))).trans
          (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity : 0 ≤ lam * τ ^ 2))
            (by positivity : 0 ≤ (2 * Real.cos θ ^ 2 + 1) / Real.cos θ ^ 2)))
          (inv_pos.mpr hβ).le).trans_eq (by ring))
  have hdiff : (fun p : ℝ × ℝ ↦ (R2_2D β p.1 θ p.2 - R2D β p.1 θ p.2) -
      β⁻¹ * p.2 * Real.sin θ ^ 2) =O[shortTimeRegimeFilter]
      (fun p ↦ p.2 * p.1⁻¹ + p.1 * p.2 ^ 2) := (((hR2.sub hR2D).add hCterm).congr'
    (Filter.Eventually.of_forall fun ⟨_, _⟩ ↦ by dsimp only; ring) EventuallyEq.rfl)
  refine (isBigO_abs_sub_abs hdiff).congr' ((eventually_shortTimeRegimeFilter_region θ).mono
    fun ⟨_, τ⟩ ⟨_, _, _, hτ, _⟩ ↦ by
      dsimp only at hτ ⊢
      rw [abs_of_nonneg (mul_nonneg (mul_nonneg (inv_pos.mpr hβ).le hτ.le) (sq_nonneg _))])
    EventuallyEq.rfl

/-- Theorem 7: matrix `cgAbsError` form for Approach 2. -/
theorem thm_2Derror_shorttime_app2_cgAbsError {β : ℝ} (hβ : 0 < β) {θ : ℝ}
    (hcos : Real.cos θ ≠ 0) :
    (fun p : ℝ × ℝ ↦ cgAbsError (cgAutocovApp2 β (drift2D p.1) (proj2D θ))
        (cgAutocovFull β (drift2D p.1) (proj2D θ)) p.2 -
      β⁻¹ * p.2 * Real.sin θ ^ 2) =O[shortTimeRegimeFilter]
      (fun p ↦ p.2 * p.1⁻¹ + p.1 * p.2 ^ 2) :=
  short_congr_pos θ (fun _ τ hl0 ↦ cgAbsError_app2_drift2D β hl0 θ τ)
    (thm_2Derror_shorttime_app2_abs hβ hcos)

/-- Theorem 7 (`\eqref{ACF_short_summary}`): Approach 2 rel. error on `shortTimeRegimeFilter`. -/
theorem thm_2Derror_shorttime_app2_rel {β : ℝ} (hβ : 0 < β) {θ : ℝ} (hcos : Real.cos θ ≠ 0) :
    (fun p : ℝ × ℝ ↦ |R2_2D β p.1 θ p.2 - R2D β p.1 θ p.2| / R2D β p.1 θ p.2 -
      p.2 * Real.tan θ ^ 2) =O[shortTimeRegimeFilter]
      (fun p ↦ p.2 * p.1⁻¹ + p.1 * p.2 ^ 2) :=
  shorttime_rel_of_abs hβ hcos (Real.tan θ ^ 2)
    ((thm_2Derror_shorttime_app2_abs hβ hcos).congr' (Filter.Eventually.of_forall fun ⟨_, _⟩ ↦ by
      dsimp only; rw [← tan_sq_mul_cos_sq hcos]; ring) EventuallyEq.rfl)
    ((eventually_shortTimeRegimeFilter_region θ).mono fun ⟨lam, τ⟩ ⟨hl0, _, _, hτ, _⟩ ↦ by
      dsimp only at hl0 hτ ⊢; refine ⟨by positivity, ?_⟩
      rw [abs_of_nonneg (mul_nonneg hτ.le (sq_nonneg _)), mul_assoc]
      exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity))
        (sq_nonneg _)).trans_eq' (by ring))

/-- Theorem 7 (`\eqref{ACF_short_summary}`): matrix `cgRelError` form for Approach 2. -/
theorem thm_2Derror_shorttime_app2_cgRelError {β : ℝ} (hβ : 0 < β) {θ : ℝ}
    (hcos : Real.cos θ ≠ 0) :
    (fun p : ℝ × ℝ ↦ cgRelError (cgAutocovApp2 β (drift2D p.1) (proj2D θ))
        (cgAutocovFull β (drift2D p.1) (proj2D θ)) p.2 -
      p.2 * Real.tan θ ^ 2) =O[shortTimeRegimeFilter]
      (fun p ↦ p.2 * p.1⁻¹ + p.1 * p.2 ^ 2) :=
  short_congr_pos θ (fun lam τ hl0 ↦ by
    rw [cgRelError_app2_drift2D β hl0 θ τ, abs_of_pos (R2D_pos_local hβ hl0 hcos τ)])
    (thm_2Derror_shorttime_app2_rel hβ hcos)

end ShorttimeAsymptotics

end Papers.arxiv_2302_06535
