module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Etienne Granet, "Wavelet representation of
   hardcore bosons", arXiv:2303.17494 (v2), https://arxiv.org/abs/2303.17494, DOI:
   https://doi.org/10.1088/1742-5468/ad082c. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_17494.HydrodynamicGreen

import PaperLib.Analysis.Fourier.TwistedLattice
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.NumberTheory.Harmonic.Bounds

/-!
# Hydrodynamic Limit of the Off-Diagonal Green's Function (Lemma 3, `α ≠ β`)

Formalizes the off-diagonal (`u.freq ≠ w.freq`, `α ≠ β`) residue decomposition, non-resonant
oscillatory error bounds, and unified diagonal/off-diagonal Lemma 3 statement for Etienne Granet,
*"Wavelet representation of hardcore bosons"*, `arXiv:2303.17494v2` (`\label{hydrodynamicG}`,
`main.tex` L788–L859), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2303_17494.norm_freeGreen_sub_hydroGreen_of_freq_ne_le`:
  general non-resonant off-diagonal Lemma 3 error bound.
* `Papers.arxiv_2303_17494.exists_hydroGreen_offdiag_bound`:
  uniform existential off-diagonal Lemma 3 bound.
* `Papers.arxiv_2303_17494.norm_freeGreen_sub_hydroGreen_le`:
  combined diagonal and off-diagonal Lemma 3 error bound with `max |α - β| κ`.
* `Papers.arxiv_2303_17494.hydroGreen_offdiag_nonresonant_witness`:
  non-degenerate joint witness satisfying all off-diagonal non-resonant hypotheses.

## Source correspondence

In `main.tex` (`arXiv:2303.17494v2`): `\label{hydrodynamicG}`
(Lemma 3, L788–L859), `\label{sum1}` (L831), and `\label{decompo}` (L834–L844).

## Formalization Notes

In Lemma 3 (`\label{hydrodynamicG}`, L791–L796), the off-diagonal (`α ≠ β`) remainder bound
`O(κ^2 √τ / |α - β|)` requires `2 t κ α` and `2 t κ β` to remain bounded away from `ℤ` (`δ > 0`)
and picks up a `1 / δ` factor (plus Weyl logarithmic factors past the first Bragg crossing).
-/

public section

noncomputable section

open Complex Filter Set
open scoped Real Topology

namespace Papers.arxiv_2303_17494

/-! ### 1. Non-Resonance Distance, Exponential Lower Bounds, and Telescoping Sums -/

private lemma exp_re0 {z : ℂ} (hz : z.re = 0) : ‖Complex.exp z‖ = 1 := by
  rw [Complex.norm_exp, hz, Real.exp_zero]
private lemma exp_neg2pi_norm (x : ℝ) :
    ‖Complex.exp (-2 * Real.pi * Complex.I * (x : ℂ))‖ = 1 := exp_re0 (by simp)
private lemma Icc_split2 {α : Type*} [AddCommMonoid α] (f : ℤ → α) {a b c : ℤ}
    (hab : a ≤ b + 1) (hbc : b ≤ c) : ∑ k ∈ Finset.Icc a c, f k =
      ∑ k ∈ Finset.Icc a b, f k + ∑ k ∈ Finset.Icc (b + 1) c, f k := by
  rw [← Finset.sum_union (Finset.disjoint_left.mpr fun _ h₁ h₂ ↦ by simp at h₁ h₂; omega),
    show Finset.Icc a b ∪ Finset.Icc (b + 1) c = Finset.Icc a c by ext k; simp; omega]
private lemma exp_negI_sub1_le {x : ℝ} (hx : 0 ≤ x) :
    ‖Complex.exp (-Complex.I * (x : ℂ)) - 1‖ ≤ x := by
  have h1 := Real.norm_exp_I_mul_ofReal_sub_one_le (x := -x)
  rwa [show Complex.I * ((-x : ℝ) : ℂ) = -Complex.I * (x : ℂ) by push_cast; ring,
    Real.norm_eq_abs, abs_neg, abs_of_nonneg hx] at h1
private lemma distHalf_le (y : ℝ) : |y - (⌊y + 1 / 2⌋ : ℝ)| ≤ 1 / 2 := abs_le.mpr
  ⟨by linarith [Int.floor_le (y + 1 / 2)], by linarith [Int.lt_floor_add_one (y + 1 / 2)]⟩
private lemma distHalf_le_int (y : ℝ) (m : ℤ) : |y - (⌊y + 1 / 2⌋ : ℝ)| ≤ |y - (m : ℝ)| := by
  rcases eq_or_ne m ⌊y + 1 / 2⌋ with rfl | hne; · exact le_rfl
  have : (1 : ℝ) ≤ |(⌊y + 1 / 2⌋ : ℝ) - (m : ℝ)| := by
    exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hne.symm)
  linarith [distHalf_le y, abs_sub_le (⌊y + 1 / 2⌋ : ℝ) y (m : ℝ), abs_sub_comm y (⌊y + 1 / 2⌋ : ℝ)]
private lemma distHalf_neg (y : ℝ) : |-y - (⌊-y + 1 / 2⌋ : ℝ)| = |y - (⌊y + 1 / 2⌋ : ℝ)| := by
  refine le_antisymm ((distHalf_le_int (-y) (-⌊y + 1 / 2⌋)).trans_eq ?_)
    ((distHalf_le_int y (-⌊-y + 1 / 2⌋)).trans_eq ?_)
  all_goals rw [Int.cast_neg, ← abs_neg]; congr 1; ring
private lemma ne_int_of_dist {y δ : ℝ} (hδ : 0 < δ) (hy : δ ≤ |y - (⌊y + 1 / 2⌋ : ℝ)|) :
    ∀ m : ℤ, y ≠ (m : ℝ) := fun m hm ↦ by
  have hfl : ⌊(m : ℝ) + 1 / 2⌋ = m := Int.floor_eq_iff.mpr ⟨by linarith, by linarith⟩
  rw [hm, hfl, sub_self, abs_zero] at hy; linarith
private lemma floor_neg_ne {y : ℝ} (hy : ∀ m : ℤ, y ≠ (m : ℝ)) : ⌊-y⌋ = -⌊y⌋ - 1 := by
  have := lt_of_le_of_ne (Int.floor_le y) (Ne.symm (hy ⌊y⌋)); have := Int.lt_floor_add_one y
  rw [Int.floor_eq_iff]; push_cast; exact ⟨by linarith, by linarith⟩
private lemma sub_expNeg2pi_ge {y δ : ℝ} (hy : δ ≤ |y - (⌊y + 1 / 2⌋ : ℝ)|) :
    4 * δ ≤ ‖1 - Complex.exp (-2 * Real.pi * Complex.I * (y : ℂ))‖ := by
  set k : ℤ := ⌊y + 1 / 2⌋; set s : ℝ := y - k; have hs := distHalf_le y
  have hsin : 2 * Complex.I * (Real.sin (Real.pi * s) : ℂ) = Complex.exp
      (((Real.pi * s : ℝ) : ℂ) * Complex.I) -
      Complex.exp (-((Real.pi * s : ℝ) : ℂ) * Complex.I) := by
    rw [Complex.ofReal_sin, Complex.sin]; ring_nf; rw [Complex.I_sq]; ring
  have hfac : 1 - Complex.exp (-2 * Real.pi * Complex.I * (s : ℂ)) = Complex.exp
      (-Real.pi * Complex.I * (s : ℂ)) * (2 * Complex.I * (Real.sin (Real.pi * s) : ℂ)) := by
    rw [hsin, mul_sub, ← Complex.exp_add, ← Complex.exp_add,
      show -Real.pi * Complex.I * (s : ℂ) + ((Real.pi * s : ℝ) : ℂ) * Complex.I = 0 by
        push_cast; ring,
      show -Real.pi * Complex.I * (s : ℂ) + -((Real.pi * s : ℝ) : ℂ) * Complex.I =
        -2 * Real.pi * Complex.I * s by push_cast; ring, Complex.exp_zero]
  rw [show -2 * Real.pi * Complex.I * (y : ℂ) = -2 * Real.pi * Complex.I * s +
      ((-k : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by dsimp [s]; push_cast; ring, Complex.exp_add,
    Complex.exp_int_mul_two_pi_mul_I, mul_one, hfac, norm_mul, exp_re0 (by simp), one_mul,
    norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one, Complex.norm_real,
    Real.norm_eq_abs]
  have hm := Real.mul_le_sin (mul_nonneg Real.pi_pos.le (abs_nonneg s)) (by nlinarith [Real.pi_pos])
  rw [show 2 / Real.pi * (Real.pi * |s|) = 2 * |s| by field_simp [Real.pi_ne_zero]] at hm
  have habs : Real.sin (Real.pi * |s|) ≤ |Real.sin (Real.pi * s)| := by
    rcases le_or_gt 0 s with h | h
    · rw [abs_of_nonneg h]; exact le_abs_self _
    · rw [abs_of_neg h, mul_neg, Real.sin_neg]; exact neg_le_abs _
  linarith [hy, habs]
private lemma Ico_tele {α : Type*} [AddCommGroup α] (f : ℕ → α) {a b : ℕ} (hab : a ≤ b) :
    ∑ k ∈ Finset.Ico a b, (f k - f (k + 1)) = f a - f b := by
  rw [← neg_inj, neg_sub, ← Finset.sum_neg_distrib]; simpa [neg_sub] using Finset.sum_Ico_sub f hab
private lemma harm_Ico_le {L : ℕ} (hL : 1 ≤ L) :
    ∑ h ∈ Finset.Ico 1 L, (1 : ℝ) / (h : ℝ) ≤ 1 + Real.log (L : ℝ) := by
  rw [show ∑ h ∈ Finset.Ico 1 L, (1 : ℝ) / (h : ℝ) = (harmonic (L - 1) : ℝ) by
    rw [harmonic_eq_sum_Icc, show Finset.Icc 1 (L - 1) = Finset.Ico 1 L by ext m; simp; omega]
    push_cast; exact Finset.sum_congr rfl fun _ _ ↦ one_div _]
  refine (harmonic_le_one_add_log (L - 1)).trans ?_; rcases eq_or_lt_of_le hL with rfl | _
  · simp
  · linarith [Real.log_le_log (Nat.cast_pos.mpr (by omega))
      (Nat.cast_le.mpr (by omega : L - 1 ≤ L))]
private lemma add_theta_ne0 {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (m : ℤ) :
    (m : ℝ) + θ ≠ 0 := fun h ↦ by
  rcases le_or_gt 0 m with hm | hm
  · have : (0 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    linarith
  · have : (m : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hm
    linarith

/-! ### 2. Core Scale, Oscillatory Helpers, Abel Summation, and Weyl Differencing -/

private noncomputable def coreScale (t κ δ R : ℝ) : ℝ :=
  Real.sqrt (1 + Real.log (1 + (κ * Real.sqrt t)⁻¹)) * (1 + Real.log (1 + R / δ)) *
    (Real.sqrt t / δ)
private lemma one_le_sqrtLog {x : ℝ} (hx : 0 ≤ x) : 1 ≤ Real.sqrt (1 + Real.log (1 + x)) :=
  Real.one_le_sqrt.mpr (by linarith [Real.log_nonneg (by linarith : 1 ≤ 1 + x)])
private lemma one_le_logDiv {R δ : ℝ} (hR : 0 ≤ R) (hδ : 0 < δ) :
    1 ≤ 1 + Real.log (1 + R / δ) :=
  by linarith [Real.log_nonneg (by linarith [div_nonneg hR hδ.le] : 1 ≤ 1 + R / δ)]
private lemma coreScale_nonneg {t κ δ R : ℝ} (hR : 0 ≤ R) (hδ : 0 < δ) : 0 ≤ coreScale t κ δ R :=
  by dsimp [coreScale]; have := one_le_logDiv hR hδ; positivity
private lemma sqrt_div_le_cs {t κ δ R : ℝ} (hκ : 0 ≤ κ) (hR : 0 ≤ R) (hδ : 0 < δ) :
    Real.sqrt t / δ ≤ coreScale t κ δ R := by
  have := one_le_sqrtLog (by positivity : 0 ≤ (κ * Real.sqrt t)⁻¹)
  have := one_le_logDiv hR hδ
  exact (by ring : Real.sqrt t / δ = 1 * 1 * (Real.sqrt t / δ)).trans_le
    (by dsimp [coreScale]; gcongr)
private noncomputable def shiftMu (κ θ : ℝ) (j : ℕ) : ℝ := 2 * Real.pi * κ * ((j : ℝ) + θ)
private noncomputable def oscFn (t γ x : ℝ) : ℂ :=
  Complex.exp (-Complex.I * t * (x : ℂ) ^ 2 - 2 * Complex.I * t * (γ : ℂ) * (x : ℂ))
private noncomputable def coreFn (t γ x : ℝ) : ℂ :=
  ((Complex.exp (-Complex.I * t * (x : ℂ) ^ 2) - 1) / (x : ℂ)) *
    Complex.exp (-2 * Complex.I * t * (γ : ℂ) * (x : ℂ))
private noncomputable def linFn (t γ x : ℝ) : ℂ :=
  Complex.exp (-2 * Complex.I * t * (γ : ℂ) * (x : ℂ)) / (x : ℂ)
private noncomputable def oscZ (t κ θ γ : ℝ) (j : ℕ) : ℂ := oscFn t γ (shiftMu κ θ j)
private lemma norm_oscZ (t κ θ γ : ℝ) (j : ℕ) : ‖oscZ t κ θ γ j‖ = 1 :=
  exp_re0 (by simp [sq])
private lemma coreFn_split {t γ x : ℝ} : coreFn t γ x = oscFn t γ x / (x : ℂ) - linFn t γ x := by
  dsimp [coreFn, oscFn, linFn]
  rw [show -Complex.I * t * (x : ℂ) ^ 2 - 2 * Complex.I * t * (γ : ℂ) * (x : ℂ) =
    -Complex.I * t * (x : ℂ) ^ 2 + -2 * Complex.I * t * (γ : ℂ) * (x : ℂ) by ring,
    Complex.exp_add]; ring
private lemma coreFn_neg (t γ x : ℝ) : coreFn t γ (-x) = -coreFn t (-γ) x := by
  dsimp [coreFn]; push_cast; simp only [neg_sq, mul_neg, neg_mul, div_neg]
private lemma linFn_neg (t γ x : ℝ) : linFn t γ (-x) = -linFn t (-γ) x := by
  dsimp [linFn]; push_cast; simp only [mul_neg, neg_mul, div_neg]
private lemma abel_le {a b : ℕ} (hab : a < b) (g z : ℕ → ℂ) {P : ℝ}
    (hz : ∀ m ∈ Finset.Ico a b, ‖∑ k ∈ Finset.Ico a (m + 1), z k‖ ≤ P) :
    ‖∑ k ∈ Finset.Ico a b, g k * z k‖ ≤
      (‖g (b - 1)‖ + ∑ k ∈ Finset.Ico a (b - 1), ‖g k - g (k + 1)‖) * P := by
  let S : ℕ → ℂ := fun m ↦ ∑ k ∈ Finset.Ico a (m + 1), z k
  have hid (n : ℕ) (hn : a ≤ n) : ∑ k ∈ Finset.Ico a (n + 1), g k * z k =
      g n * S n + ∑ k ∈ Finset.Ico a n, (g k - g (k + 1)) * S k := by
    induction n, hn using Nat.le_induction with
    | base => simp [S, Finset.sum_Ico_succ_top le_rfl]
    | succ n hn ih =>
      rw [Finset.sum_Ico_succ_top (by omega : a ≤ n + 1), ih, Finset.sum_Ico_succ_top hn,
        show z (n + 1) = S (n + 1) - S n by
          dsimp [S]; rw [Finset.sum_Ico_succ_top (by omega)]; ring]; ring
  have hb := hid (b - 1) (by omega); rw [show b - 1 + 1 = b by omega] at hb; rw [hb, add_mul]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_mul]; exact mul_le_mul_of_nonneg_left
      (hz _ (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)) (norm_nonneg _)
  · rw [Finset.sum_mul]; refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk ↦ ?_)
    rw [Finset.mem_Ico] at hk; rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hz k (Finset.mem_Ico.mpr ⟨hk.1, by omega⟩)) (norm_nonneg _)
private lemma abel_real_le {a b : ℕ} (hab : a < b) (w : ℕ → ℝ) (z : ℕ → ℂ) {P : ℝ}
    (hw0 : ∀ k ∈ Finset.Ico a b, 0 ≤ w k)
    (hw_dec : ∀ k, a ≤ k → k + 1 < b → w (k + 1) ≤ w k)
    (hz : ∀ m ∈ Finset.Ico a b, ‖∑ k ∈ Finset.Ico a (m + 1), z k‖ ≤ P) :
    ‖∑ k ∈ Finset.Ico a b, (w k : ℂ) * z k‖ ≤ w a * P := by
  have hb := abel_le hab (fun k ↦ (w k : ℂ)) z hz
  have hl : ‖(w (b - 1) : ℂ)‖ = w (b - 1) :=
    Complex.norm_real _ ▸ Real.norm_of_nonneg (hw0 _ (Finset.mem_Ico.mpr ⟨by omega, by omega⟩))
  have hd : ∑ k ∈ Finset.Ico a (b - 1), ‖(w k : ℂ) - (w (k + 1) : ℂ)‖ = w a - w (b - 1) := by
    rw [Finset.sum_congr rfl fun k _ ↦ ?_, Ico_tele w (by omega)]
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr
      (hw_dec k (Finset.mem_Ico.mp ‹_›).1 (by have := (Finset.mem_Ico.mp ‹_›).2; omega)))]
  rwa [hl, hd, add_sub_cancel] at hb
private lemma geom_Ico_le {r : ℂ} (hr : ‖r‖ = 1) (hr1 : r ≠ 1) (a b : ℕ) :
    ‖∑ k ∈ Finset.Ico a b, r ^ k‖ ≤ 2 / ‖1 - r‖ := by
  rcases le_or_gt b a with hba | hab
  · rw [Finset.Ico_eq_empty (by omega), Finset.sum_empty, norm_zero]; positivity
  have hs : ∑ k ∈ Finset.Ico a b, r ^ k = r ^ a * ∑ j ∈ Finset.range (b - a), r ^ j := by
    rw [Finset.sum_Ico_eq_sum_range, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ pow_add ..
  have hn : ‖∑ j ∈ Finset.range (b - a), r ^ j‖ * ‖r - 1‖ = ‖r ^ (b - a) - 1‖ :=
    by rw [← norm_mul, geom_sum_mul r (b - a)]
  have hp : ‖r ^ (b - a) - 1‖ ≤ 2 :=
    (norm_sub_le _ _).trans (by rw [norm_pow, hr, one_pow, norm_one]; norm_num)
  rw [hs, norm_mul, norm_pow, hr, one_pow, one_mul,
    le_div_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr hr1.symm)), norm_sub_rev]; linarith
private lemma sq_sum_split {α : Type*} [AddCommMonoid α] (f : ℕ → ℕ → α) (L : ℕ) :
    ∑ j ∈ Finset.range L, ∑ k ∈ Finset.range L, f j k = (∑ j ∈ Finset.range L, f j j) +
      ∑ h ∈ Finset.Ico 1 L, ∑ k ∈ Finset.range (L - h), (f (k + h) k + f k (k + h)) := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [Finset.sum_range_succ]; simp_rw [Finset.sum_range_succ]; rw [Finset.sum_add_distrib, ih]
    have ha (h : ℕ) (hh : h ∈ Finset.Ico 1 (L + 1)) : ∑ k ∈ Finset.range (L + 1 - h),
        (f (k + h) k + f k (k + h)) = (∑ k ∈ Finset.range (L - h), (f (k + h) k + f k (k + h))) +
          (f L (L - h) + f (L - h) L) := by
      rw [Finset.mem_Ico] at hh; rw [show L + 1 - h = L - h + 1 by omega, Finset.sum_range_succ,
        show L - h + h = L by omega]
    have h2 : ∑ h ∈ Finset.Ico 1 (L + 1), ∑ k ∈ Finset.range (L - h),
        (f (k + h) k + f k (k + h)) = ∑ h ∈ Finset.Ico 1 L,
          ∑ k ∈ Finset.range (L - h), (f (k + h) k + f k (k + h)) := by
      rcases L with _ | L <;> [simp; (rw [Finset.sum_Ico_succ_top (by omega : 1 ≤ L + 1)]; simp)]
    have hbij : ∑ h ∈ Finset.Ico 1 (L + 1), (f L (L - h) + f (L - h) L) =
        (∑ k ∈ Finset.range L, f L k) + ∑ k ∈ Finset.range L, f k L := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_bij (fun h _ ↦ L - h)
        (fun _ hh ↦ by simp at hh ⊢; omega) (fun _ h₁ _ h₂ _ ↦ by simp at h₁ h₂; omega)
        (fun k hk ↦ ⟨L - k, by simp at hk ⊢; omega, by simp at hk; omega⟩) fun _ _ ↦ rfl
    rw [Finset.sum_congr rfl ha, Finset.sum_add_distrib, h2, hbij]; abel
private lemma weyl_le {t κ θ γ : ℝ} (ht : 0 < t) (hκ : 0 < κ) (A L : ℕ) (hL1 : 1 ≤ L)
    (hLB : (L : ℝ) ≤ 1 / (8 * Real.pi * t * κ ^ 2)) :
    ‖∑ k ∈ Finset.range L, oscZ t κ θ γ (A + k)‖ ≤
      Real.sqrt (1 + Real.log (L : ℝ)) / (Real.sqrt (2 * Real.pi) * κ * Real.sqrt t) := by
  let S : ℂ := ∑ k ∈ Finset.range L, oscZ t κ θ γ (A + k)
  let F : ℕ → ℕ → ℂ := fun j k ↦ oscZ t κ θ γ (A + j) * starRingEnd ℂ (oscZ t κ θ γ (A + k))
  have hexp : S * starRingEnd ℂ S = (L : ℂ) + ∑ h ∈ Finset.Ico 1 L,
      ∑ k ∈ Finset.range (L - h), (F (k + h) k + F k (k + h)) := by
    rw [show S * starRingEnd ℂ S = ∑ j ∈ Finset.range L, ∑ k ∈ Finset.range L, F j k by
      dsimp [S, F]; rw [map_sum, Finset.sum_mul]; simp_rw [Finset.mul_sum], sq_sum_split]
    simp [F, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_oscZ]
  have hnorm_sq : ‖S‖ ^ 2 ≤ (L : ℝ) + 2 * ∑ h ∈ Finset.Ico 1 L,
      ‖∑ k ∈ Finset.range (L - h), F (k + h) k‖ := by
    rw [show ‖S‖ ^ 2 = ‖S * starRingEnd ℂ S‖ by rw [Complex.mul_conj, Complex.normSq_eq_norm_sq,
      Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)], hexp]
    refine (norm_add_le _ _).trans ?_; rw [Complex.norm_natCast]; gcongr
    refine (norm_sum_le _ _).trans ?_; rw [Finset.mul_sum]; refine Finset.sum_le_sum fun h _ ↦ ?_
    let T := ∑ k ∈ Finset.range (L - h), F (k + h) k
    rw [show ∑ k ∈ Finset.range (L - h), (F (k + h) k + F k (k + h)) = T + starRingEnd ℂ T by
      dsimp [T]; rw [Finset.sum_add_distrib, map_sum]; congr 1
      exact Finset.sum_congr rfl fun k _ ↦ by dsimp [F]; rw [map_mul, Complex.conj_conj, mul_comm]]
    exact (norm_add_le _ _).trans (by rw [RCLike.norm_conj]; linarith)
  have hinner (h : ℕ) (hh : h ∈ Finset.Ico 1 L) :
      ‖∑ k ∈ Finset.range (L - h), F (k + h) k‖ ≤ 1 / (8 * Real.pi * t * κ ^ 2 * (h : ℝ)) := by
    rw [Finset.mem_Ico] at hh; have hh_pos : (0 : ℝ) < h := Nat.cast_pos.mpr hh.1
    let c := F h 0; let xh := 4 * Real.pi * t * κ ^ 2 * (h : ℝ)
    let wh := Complex.exp (-2 * Real.pi * Complex.I * (xh : ℂ))
    have hc : ‖c‖ = 1 := by
      dsimp [c, F]; rw [norm_mul, RCLike.norm_conj, norm_oscZ, norm_oscZ, mul_one]
    have hxh_lt : xh < 1 / 2 := (mul_lt_mul_of_pos_left (Nat.cast_lt.mpr hh.2)
      (by positivity : 0 < 4 * Real.pi * t * κ ^ 2)).trans_le ((mul_le_mul_of_nonneg_left hLB
      (by positivity)).trans_eq (by field_simp [Real.pi_ne_zero, ht.ne', hκ.ne']; norm_num))
    have h1wh : 4 * xh ≤ ‖1 - wh‖ := sub_expNeg2pi_ge
      (by rw [Int.floor_eq_zero_iff.mpr ⟨by positivity, by linarith⟩,
        Int.cast_zero, sub_zero, abs_of_pos (by dsimp [xh]; positivity)])
    have hwh_ne : wh ≠ 1 := fun h1 ↦ by
      rw [h1, sub_self, norm_zero] at h1wh; linarith [(by positivity : 0 < xh)]
    have hterm (k : ℕ) : F (k + h) k = c * wh ^ k := by
      dsimp [c, wh, F, oscZ, oscFn]; rw [← Complex.exp_conj, ← Complex.exp_conj,
        ← Complex.exp_nat_mul, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]; congr 1
      simp only [map_sub, map_neg, map_mul, map_ofNat, map_pow, Complex.conj_I,
        Complex.conj_ofReal]; dsimp [shiftMu, xh]; push_cast; ring
    simp_rw [hterm, ← Finset.mul_sum]; rw [norm_mul, hc, one_mul, ← Nat.Ico_zero_eq_range]
    refine (geom_Ico_le (exp_re0 (by simp)) hwh_ne 0 (L - h)).trans ?_
    rw [div_le_div_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr hwh_ne.symm)) (by positivity)]
    linarith [show 2 * (8 * Real.pi * t * κ ^ 2 * (h : ℝ)) = 4 * xh by dsimp [xh]; ring]
  have hsum_h : 2 * ∑ h ∈ Finset.Ico 1 L, ‖∑ k ∈ Finset.range (L - h), F (k + h) k‖ ≤
      (1 + Real.log (L : ℝ)) / (4 * Real.pi * t * κ ^ 2) :=
    (mul_le_mul_of_nonneg_left (Finset.sum_le_sum hinner) zero_le_two).trans <|
      ((by rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring :
        2 * ∑ h ∈ Finset.Ico 1 L, (1 / (8 * Real.pi * t * κ ^ 2 * (h : ℝ))) =
          (2 / (8 * Real.pi * t * κ ^ 2)) * ∑ h ∈ Finset.Ico 1 L, (1 : ℝ) / (h : ℝ)).trans_le
        (mul_le_mul_of_nonneg_left (harm_Ico_le hL1) (by positivity))).trans_eq (by ring)
  have hL_bd : (L : ℝ) ≤ (1 + Real.log (L : ℝ)) / (4 * Real.pi * t * κ ^ 2) :=
    hLB.trans ((one_div_le_one_div_of_le (by positivity)
      (by linarith [show 0 ≤ Real.pi * t * κ ^ 2 by positivity])).trans
      (div_le_div_of_nonneg_right
        (by linarith [Real.log_nonneg (by exact_mod_cast hL1 : (1 : ℝ) ≤ L)]) (by positivity)))
  have hsq : ‖S‖ ≤ Real.sqrt ((1 + Real.log (L : ℝ)) / (2 * Real.pi * t * κ ^ 2)) := by
    rw [← Real.sqrt_sq (norm_nonneg _)]
    exact Real.sqrt_le_sqrt ((hnorm_sq.trans (add_le_add hL_bd hsum_h)).trans_eq (by ring))
  rw [Real.sqrt_div (by linarith [Real.log_nonneg (by exact_mod_cast hL1 : (1 : ℝ) ≤ L)])] at hsq
  refine hsq.trans_eq ?_; rw [show 2 * Real.pi * t * κ ^ 2 = (2 * Real.pi) * κ ^ 2 * t by ring,
    Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity), Real.sqrt_sq hκ.le]

/-! ### 3. One-Sided Core Sum Bounds Across Short-Time, Intermediate, and Bragg Regimes -/

private noncomputable def core1 (t κ θ γ : ℝ) (N : ℕ) : ℂ :=
  ∑ j ∈ Finset.range N, coreFn t γ (shiftMu κ θ j)
private lemma lin_exp_le {t κ θ γ δ : ℝ} (hδ : 0 < δ)
    (hγ : δ ≤ |2 * t * κ * γ - (⌊2 * t * κ * γ + 1 / 2⌋ : ℝ)|) {a b : ℕ} (hab : a < b)
    (g : ℕ → ℂ) : ‖∑ j ∈ Finset.Ico a b,
      g j * Complex.exp (-2 * Complex.I * t * (γ : ℂ) * (shiftMu κ θ j : ℂ))‖ ≤
      (‖g (b - 1)‖ + ∑ k ∈ Finset.Ico a (b - 1), ‖g k - g (k + 1)‖) / (2 * δ) := by
  let c0 := Complex.exp (-2 * Complex.I * t * (γ : ℂ) * ((2 * Real.pi * κ * θ : ℝ) : ℂ))
  let r := Complex.exp (-4 * Real.pi * Complex.I * t * κ * (γ : ℂ))
  have hr_dist : 4 * δ ≤ ‖1 - r‖ :=
    (sub_expNeg2pi_ge hγ).trans_eq <| by congr 2; dsimp [r]; congr 1; push_cast; ring
  have hr1 : r ≠ 1 := fun h1 ↦ by rw [h1, sub_self, norm_zero] at hr_dist; linarith
  rw [show ∑ j ∈ Finset.Ico a b, g j * Complex.exp (-2 * Complex.I * t * (γ : ℂ) *
      (shiftMu κ θ j : ℂ)) = c0 * ∑ j ∈ Finset.Ico a b, g j * r ^ j by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_; dsimp [c0, r, shiftMu]
    rw [← Complex.exp_nat_mul, mul_left_comm, ← Complex.exp_add]; congr 2; push_cast; ring,
    norm_mul, exp_re0 (by simp), one_mul]
  exact (abel_le hab g (fun j ↦ r ^ j) (P := 1 / (2 * δ)) fun m _ ↦
    (geom_Ico_le (exp_re0 (by simp)) hr1 a (m + 1)).trans
      (by rw [div_le_div_iff₀ (by linarith) (by positivity)]; linarith)).trans_eq (by ring)
private lemma lin_inv_le {t κ θ γ δ : ℝ} (hκ : 0 < κ) (hθ0 : 0 < θ) (hδ : 0 < δ)
    (hγ : δ ≤ |2 * t * κ * γ - (⌊2 * t * κ * γ + 1 / 2⌋ : ℝ)|) {A B : ℕ} (hAB : A < B) :
    ‖∑ j ∈ Finset.Ico A B, linFn t γ (shiftMu κ θ j)‖ ≤
      1 / (4 * Real.pi * κ * ((A : ℝ) + θ) * δ) := by
  have hμ (j : ℕ) : 0 < shiftMu κ θ j := by dsimp [shiftMu]; positivity
  rw [Finset.sum_congr rfl fun j _ ↦ show linFn t γ (shiftMu κ θ j) =
    ((1 / shiftMu κ θ j : ℝ) : ℂ) * Complex.exp (-2 * Complex.I * t * (γ : ℂ) *
      (shiftMu κ θ j : ℂ)) by dsimp [linFn]; push_cast; ring]
  have hb := lin_exp_le (t := t) (κ := κ) (θ := θ) hδ hγ hAB
    (fun j ↦ ((1 / shiftMu κ θ j : ℝ) : ℂ))
  have hd : ∑ k ∈ Finset.Ico A (B - 1), ‖((1 / shiftMu κ θ k : ℝ) : ℂ) -
      ((1 / shiftMu κ θ (k + 1) : ℝ) : ℂ)‖ = 1 / shiftMu κ θ A - 1 / shiftMu κ θ (B - 1) := by
    rw [Finset.sum_congr rfl fun k _ ↦ ?_, Ico_tele (fun k ↦ 1 / shiftMu κ θ k) (by omega)]
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr
      (one_div_le_one_div_of_le (hμ _) (by dsimp [shiftMu]; gcongr; linarith)))]
  refine hb.trans_eq ?_; rw [Complex.norm_real, Real.norm_of_nonneg (one_div_nonneg.mpr (hμ _).le),
    hd, add_sub_cancel]; dsimp [shiftMu]; have : (A : ℝ) + θ ≠ 0 := by positivity
  field_simp [Real.pi_ne_zero, hκ.ne', hδ.ne', this]; ring
private lemma phi_le {t x : ℝ} (ht : 0 < t) (hx : 0 < x) (hle : x ≤ 1 / Real.sqrt t) :
    ‖(Complex.exp (-Complex.I * t * (x : ℂ) ^ 2) - 1) / (x : ℂ)‖ ≤ Real.sqrt t := by
  have h1 := exp_negI_sub1_le (by positivity : 0 ≤ t * x ^ 2)
  rw [show -Complex.I * ((t * x ^ 2 : ℝ) : ℂ) = -Complex.I * t * (x : ℂ) ^ 2 by
    push_cast; ring] at h1
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hx.le, div_le_iff₀ hx]
  have : t * (1 / Real.sqrt t) = Real.sqrt t :=
    by rw [mul_one_div, div_eq_iff (Real.sqrt_pos.mpr ht).ne', Real.mul_self_sqrt ht.le]
  exact h1.trans (by nlinarith [mul_le_mul_of_nonneg_left hle ht.le])
private lemma core_term_le {t κ θ γ : ℝ} (ht : 0 < t) (hκ : 0 < κ) (hθ0 : 0 < θ) (j : ℕ) :
    ‖coreFn t γ (shiftMu κ θ j)‖ ≤ 2 * Real.sqrt t := by
  have hμ : 0 < shiftMu κ θ j := by dsimp [shiftMu]; positivity
  dsimp [coreFn]; rw [norm_mul, exp_re0 (by simp), mul_one]
  rcases le_or_gt (shiftMu κ θ j) (1 / Real.sqrt t) with hle | hgt
  · exact (phi_le ht hμ hle).trans (by linarith [Real.sqrt_nonneg t])
  · have h2 : ‖Complex.exp (-Complex.I * t * (shiftMu κ θ j : ℂ) ^ 2) - 1‖ ≤ 2 :=
      (norm_sub_le _ _).trans_eq (by rw [exp_re0 (by simp [sq]), norm_one]; norm_num)
    have := (one_div_le hμ (Real.sqrt_pos.mpr ht)).mpr (by simpa using hgt.le)
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hμ.le]
    exact (div_le_div_of_nonneg_right h2 hμ.le).trans (by rw [div_eq_mul_one_div]; linarith)
private lemma core_reg1_le {t κ θ γ δ : ℝ} (ht : 0 < t) (hκ : 0 < κ) (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (hδ : 0 < δ) (hγ : δ ≤ |2 * t * κ * γ - (⌊2 * t * κ * γ + 1 / 2⌋ : ℝ)|) {K : ℕ}
    (hK : K ≤ ⌊1 / (2 * Real.pi * κ * Real.sqrt t)⌋₊) :
    ‖core1 t κ θ γ K‖ ≤ 2 * Real.sqrt t / δ := by
  rcases Nat.eq_zero_or_pos K with rfl | hKpos
  · simp only [core1, Finset.range_zero, Finset.sum_empty, norm_zero]; positivity
  let φ : ℝ → ℂ := fun x ↦ (Complex.exp (-Complex.I * t * (x : ℂ) ^ 2) - 1) / (x : ℂ)
  have hstep (j : ℕ) :
      ‖φ (shiftMu κ θ j) - φ (shiftMu κ θ (j + 1))‖ ≤ 3 * t * (2 * Real.pi * κ) := by
    set x := shiftMu κ θ j; set y := shiftMu κ θ (j + 1); set h := 2 * Real.pi * κ
    have hh : 0 < h := by dsimp [h]; positivity
    have hx : 0 < x := by dsimp [x, shiftMu]; positivity
    have hyx : y = x + h := by dsimp [x, y, h, shiftMu]; push_cast; ring
    have hy : 0 < y := by linarith
    let e := Complex.exp (-Complex.I * t * (x : ℂ) ^ 2)
    let d := Complex.exp (-Complex.I * ((t * (y ^ 2 - x ^ 2) : ℝ) : ℂ))
    have hid : φ y - φ x = (e * (d - 1)) / y - (e - 1) * ((h : ℂ) / (x * y)) := by
      dsimp [φ, e, d]; rw [mul_sub, mul_one, ← Complex.exp_add, show -Complex.I * (t : ℂ) *
        (x : ℂ) ^ 2 + -Complex.I * ((t * (y ^ 2 - x ^ 2) : ℝ) : ℂ) =
        -Complex.I * t * (y : ℂ) ^ 2 by push_cast; ring]
      field_simp [hx.ne', hy.ne']; rw [hyx]; push_cast; ring
    have hyx_pos : 0 ≤ t * (y ^ 2 - x ^ 2) := by
      rw [show t * (y ^ 2 - x ^ 2) = t * h * (y + x) by rw [hyx]; ring]; positivity
    have h1 : ‖(e * (d - 1)) / (y : ℂ)‖ ≤ 2 * t * h := by
      rw [norm_div, norm_mul, show ‖e‖ = 1 from exp_re0 (by simp [sq]), one_mul,
        Complex.norm_real, Real.norm_of_nonneg hy.le, div_le_iff₀ hy]
      exact (exp_negI_sub1_le hyx_pos).trans (by rw [hyx]; nlinarith [mul_pos ht hh])
    have h2 : ‖(e - 1) * ((h : ℂ) / ((x : ℂ) * (y : ℂ)))‖ ≤ t * h := by
      rw [norm_mul, norm_div, norm_mul, Complex.norm_real, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg hh.le, Real.norm_of_nonneg hx.le, Real.norm_of_nonneg hy.le]
      have hb := exp_negI_sub1_le (by positivity : 0 ≤ t * x ^ 2)
      rw [show -Complex.I * ((t * x ^ 2 : ℝ) : ℂ) = -Complex.I * t * (x : ℂ) ^ 2 by
        push_cast; ring] at hb
      refine (mul_le_mul_of_nonneg_right hb (by positivity)).trans ?_
      exact ((by field_simp [hx.ne', hy.ne'] : t * x ^ 2 * (h / (x * y)) = t * h * (x / y)).trans_le
        (mul_le_mul_of_nonneg_left ((div_le_one hy).mpr (by linarith)) (by positivity))).trans_eq
        (mul_one _)
    rw [norm_sub_rev, hid]; exact (norm_sub_le _ _).trans (by linarith)
  have hK_le : (K : ℝ) ≤ 1 / (2 * Real.pi * κ * Real.sqrt t) :=
    (Nat.cast_le.mpr hK).trans (Nat.floor_le (by positivity))
  have hlast : ‖φ (shiftMu κ θ (K - 1))‖ ≤ Real.sqrt t := by
    have hK1 : ((K - 1 : ℕ) : ℝ) + θ ≤ (K : ℝ) := by rw [Nat.cast_sub hKpos]; push_cast; linarith
    exact phi_le ht (by dsimp [shiftMu]; positivity)
      ((show shiftMu κ θ (K - 1) ≤ 2 * Real.pi * κ * (1 / (2 * Real.pi * κ * Real.sqrt t))
        by dsimp [shiftMu]; gcongr; linarith).trans_eq
        (by field_simp [Real.pi_ne_zero, hκ.ne', (Real.sqrt_pos.mpr ht).ne']))
  have hsum_diff : ∑ j ∈ Finset.Ico 0 (K - 1),
      ‖φ (shiftMu κ θ j) - φ (shiftMu κ θ (j + 1))‖ ≤ 3 * Real.sqrt t := by
    have hKm1 : ((K - 1 : ℕ) : ℝ) ≤ 1 / (2 * Real.pi * κ * Real.sqrt t) :=
      (Nat.cast_le.mpr ((Nat.sub_le K 1).trans hK)).trans (Nat.floor_le (by positivity))
    exact ((Finset.sum_le_card_nsmul _ _ (3 * t * (2 * Real.pi * κ)) fun j _ ↦ hstep j).trans_eq
      (by rw [Nat.card_Ico, tsub_zero, nsmul_eq_mul])).trans
      ((mul_le_mul_of_nonneg_right hKm1 (by positivity)).trans_eq (by
        field_simp [Real.pi_ne_zero, hκ.ne', (Real.sqrt_pos.mpr ht).ne']
        exact (Real.sq_sqrt ht.le).symm))
  rw [show core1 t κ θ γ K = ∑ j ∈ Finset.Ico 0 K, φ (shiftMu κ θ j) * Complex.exp
    (-2 * Complex.I * t * (γ : ℂ) * (shiftMu κ θ j : ℂ)) by
    dsimp [core1, coreFn, φ]; rw [Nat.Ico_zero_eq_range]]
  exact (lin_exp_le (t := t) (κ := κ) (θ := θ) hδ hγ hKpos _).trans
    ((div_le_div_of_nonneg_right (add_le_add hlast hsum_diff) (by positivity)).trans_eq (by ring))
private lemma core_reg2_le {t κ θ γ δ : ℝ} (ht : 0 < t) (hκ : 0 < κ) (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (hδ : 0 < δ) (hγ : δ ≤ |2 * t * κ * γ - (⌊2 * t * κ * γ + 1 / 2⌋ : ℝ)|)
    (htk : 32 * Real.pi * t * κ ^ 2 < δ) {A B : ℕ}
    (hA : ⌊1 / (2 * Real.pi * κ * Real.sqrt t)⌋₊ + 1 ≤ A)
    (hB : B ≤ ⌊δ / (16 * Real.pi * t * κ ^ 2)⌋₊) :
    ‖∑ j ∈ Finset.Ico A B, oscFn t γ (shiftMu κ θ j) / (shiftMu κ θ j : ℂ)‖ ≤
      4 * Real.sqrt t / δ := by
  rcases le_or_gt B A with _ | hAB
  · rw [Finset.Ico_eq_empty (by omega), Finset.sum_empty, norm_zero]; positivity
  let r : ℕ → ℂ := fun j ↦ Complex.exp (-2 * Real.pi * Complex.I *
    ((2 * t * κ * γ + 4 * Real.pi * t * κ ^ 2 * ((j : ℝ) + θ + 1 / 2) : ℝ) : ℂ))
  have hμ_pos (j : ℕ) : 0 < shiftMu κ θ j := by dsimp [shiftMu]; positivity
  have hA_gt : 1 / (2 * Real.pi * κ * Real.sqrt t) < (A : ℝ) := by
    have := Nat.lt_floor_add_one (1 / (2 * Real.pi * κ * Real.sqrt t))
    have : ((⌊1 / (2 * Real.pi * κ * Real.sqrt t)⌋₊ + 1 : ℕ) : ℝ) ≤ A := Nat.cast_le.mpr hA
    push_cast at this; linarith
  have hμA : 1 / Real.sqrt t < shiftMu κ θ A := by
    have := mul_lt_mul_of_pos_left hA_gt (by positivity : 0 < 2 * Real.pi * κ)
    rw [show 2 * Real.pi * κ * (1 / (2 * Real.pi * κ * Real.sqrt t)) = 1 / Real.sqrt t by
      field_simp [Real.pi_ne_zero, hκ.ne']] at this
    exact this.trans (by dsimp [shiftMu]; gcongr; linarith)
  have hB_le : (B : ℝ) ≤ δ / (16 * Real.pi * t * κ ^ 2) :=
    (Nat.cast_le.mpr hB).trans (Nat.floor_le (by positivity))
  have hr_dist (j : ℕ) (hj : j < B) : 2 * δ ≤ ‖1 - r j‖ := by
    set s := 4 * Real.pi * t * κ ^ 2 * ((j : ℝ) + θ + 1 / 2); set yj := 2 * t * κ * γ + s
    have hjB : (j : ℝ) + 1 ≤ (B : ℝ) := by exact_mod_cast hj
    have hs0 : 0 ≤ s := by dsimp [s]; positivity
    have hs_lt : s < δ / 2 := (mul_le_mul_of_nonneg_left (by linarith : (j : ℝ) + θ + 1 / 2 ≤
      δ / (16 * Real.pi * t * κ ^ 2) + 1 / 2) (by positivity)).trans_lt (by
      rw [mul_add, show 4 * Real.pi * t * κ ^ 2 * (δ / (16 * Real.pi * t * κ ^ 2)) = δ / 4 by
        field_simp [Real.pi_ne_zero, ht.ne', hκ.ne']; norm_num]; linarith)
    set m := ⌊yj + 1 / 2⌋; have hm := distHalf_le_int (2 * t * κ * γ) m
    have htri : |2 * t * κ * γ - (m : ℝ)| ≤ |yj - (m : ℝ)| + s := by
      rw [show 2 * t * κ * γ - (m : ℝ) = (yj - (m : ℝ)) - s by dsimp [yj]; ring]
      exact (abs_sub _ _).trans_eq (by rw [abs_of_nonneg hs0])
    linarith [sub_expNeg2pi_ge (by linarith : δ / 2 ≤ |yj - (m : ℝ)|)]
  have hr_ne (j : ℕ) (hj : j < B) : 1 - r j ≠ 0 :=
    fun h0 ↦ by have := hr_dist j hj; rw [h0, norm_zero] at this; linarith
  let g : ℕ → ℂ := fun j ↦ ((1 / shiftMu κ θ j : ℝ) : ℂ) / (1 - r j)
  let z' : ℕ → ℂ := fun j ↦ oscZ t κ θ γ j - oscZ t κ θ γ (j + 1)
  have hsp (j : ℕ) (hj : j < B) :
      oscFn t γ (shiftMu κ θ j) / (shiftMu κ θ j : ℂ) = g j * z' j := by
    have hrat : oscZ t κ θ γ (j + 1) = r j * oscZ t κ θ γ j := by
      dsimp [oscZ, oscFn, r]; rw [← Complex.exp_add]; congr 1; dsimp [shiftMu]; push_cast; ring
    dsimp [g, z']; rw [hrat, show oscZ t κ θ γ j - r j * oscZ t κ θ γ j =
      (1 - r j) * oscZ t κ θ γ j by ring]; dsimp [oscZ]; push_cast; field_simp [hr_ne j hj]
  have habel := abel_le hAB g z' (P := 2) fun m hm ↦ by
    rw [Finset.mem_Ico] at hm; dsimp [z']; rw [Ico_tele (oscZ t κ θ γ) (by omega)]
    exact (norm_sub_le _ _).trans (by rw [norm_oscZ, norm_oscZ]; norm_num)
  have hlast : ‖g (B - 1)‖ ≤ Real.sqrt t / (2 * δ) := by
    have hμ_ge : 1 / Real.sqrt t ≤ shiftMu κ θ (B - 1) :=
      hμA.le.trans (by dsimp [shiftMu]; gcongr; exact_mod_cast Nat.le_sub_one_of_lt hAB)
    dsimp [g]; rw [norm_div, Complex.norm_real,
      Real.norm_of_nonneg (one_div_nonneg.mpr (hμ_pos _).le)]
    exact div_le_div₀ (by positivity) ((one_div_le (hμ_pos (B - 1)) (Real.sqrt_pos.mpr ht)).mpr
      (by simpa using hμ_ge)) (by positivity) (hr_dist (B - 1) (Nat.sub_lt (by omega) one_pos))
  have hdiff_bd (k : ℕ) (hk : k ∈ Finset.Ico A (B - 1)) : ‖g k - g (k + 1)‖ ≤
      (1 / shiftMu κ θ k - 1 / shiftMu κ θ (k + 1)) / (2 * δ) +
        (2 * Real.pi ^ 2 * t * κ ^ 2 / δ ^ 2) * (1 / shiftMu κ θ (k + 1)) := by
    rw [Finset.mem_Ico] at hk; rw [show g k - g (k + 1) =
      (((1 / shiftMu κ θ k - 1 / shiftMu κ θ (k + 1) : ℝ) : ℂ) / (1 - r k)) +
      ((1 / shiftMu κ θ (k + 1) : ℝ) : ℂ) * ((r k - r (k + 1)) / ((1 - r k) * (1 - r (k + 1))))
      by dsimp [g]; push_cast; field_simp [hr_ne k (by omega), hr_ne (k + 1) (by omega)]; ring]
    have hμd : 0 ≤ 1 / shiftMu κ θ k - 1 / shiftMu κ θ (k + 1) := sub_nonneg.mpr
      (one_div_le_one_div_of_le (hμ_pos k) (by dsimp [shiftMu]; gcongr; linarith))
    have ht1 : ‖(((1 / shiftMu κ θ k - 1 / shiftMu κ θ (k + 1) : ℝ) : ℂ) / (1 - r k))‖ ≤
        (1 / shiftMu κ θ k - 1 / shiftMu κ θ (k + 1)) / (2 * δ) := by
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hμd]
      exact div_le_div_of_nonneg_left hμd (by positivity) (hr_dist k (by omega))
    have hrd : ‖r k - r (k + 1)‖ ≤ 8 * Real.pi ^ 2 * t * κ ^ 2 := by
      rw [show r k - r (k + 1) = r k *
          (1 - Complex.exp (-Complex.I * ((8 * Real.pi ^ 2 * t * κ ^ 2 : ℝ) : ℂ))) by
        dsimp [r]; rw [mul_sub, mul_one, ← Complex.exp_add]; congr 2; push_cast; ring,
        norm_mul, show ‖r k‖ = 1 from exp_neg2pi_norm _, one_mul, norm_sub_rev]
      exact exp_negI_sub1_le (by positivity)
    have ht2 : ‖((1 / shiftMu κ θ (k + 1) : ℝ) : ℂ) *
        ((r k - r (k + 1)) / ((1 - r k) * (1 - r (k + 1))))‖ ≤
        (2 * Real.pi ^ 2 * t * κ ^ 2 / δ ^ 2) * (1 / shiftMu κ θ (k + 1)) := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (one_div_nonneg.mpr (hμ_pos _).le),
        norm_div, norm_mul, mul_comm (1 / shiftMu κ θ (k + 1))]
      refine mul_le_mul_of_nonneg_right ((div_le_div₀ (by positivity) hrd (by positivity)
        (mul_le_mul (hr_dist k (by omega)) (hr_dist (k + 1) (by omega)) (by positivity)
          (norm_nonneg _))).trans_eq (by ring)) (one_div_nonneg.mpr (hμ_pos _).le)
    exact (norm_add_le _ _).trans (add_le_add ht1 ht2)
  have hsum1 : ∑ k ∈ Finset.Ico A (B - 1),
      (1 / shiftMu κ θ k - 1 / shiftMu κ θ (k + 1)) / (2 * δ) ≤ Real.sqrt t / (2 * δ) := by
    rw [← Finset.sum_div, Ico_tele (fun k ↦ 1 / shiftMu κ θ k) (by omega)]
    have := (one_div_le (hμ_pos A) (Real.sqrt_pos.mpr ht)).mpr (by simpa using hμA.le)
    exact div_le_div_of_nonneg_right
      (by linarith [div_nonneg zero_le_one (hμ_pos (B - 1)).le]) (by positivity)
  have hsum2 : ∑ k ∈ Finset.Ico A (B - 1),
      (2 * Real.pi ^ 2 * t * κ ^ 2 / δ ^ 2) * (1 / shiftMu κ θ (k + 1)) ≤
      (Real.pi / 4) * Real.sqrt t / δ := by
    rw [← Finset.mul_sum]; rcases le_or_gt (B - 1) A with _ | hAB1
    · rw [Finset.Ico_eq_empty (by omega), Finset.sum_empty, mul_zero]; positivity
    have hA1 : 1 ≤ A := Nat.le_trans (Nat.le_add_left 1 _) hA
    let u := 8 * κ * Real.sqrt t / δ; have hu : 0 < u := by dsimp [u]; positivity
    have hstep (k : ℕ) (hk : k ∈ Finset.Ico A (B - 1)) : 1 / shiftMu κ θ (k + 1) ≤
        (1 / (2 * Real.pi * κ)) * (Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ)) := by
      rw [Finset.mem_Ico] at hk; have hk0 : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
      have hk1 : (0 : ℝ) < (k + 1 : ℕ) := by positivity
      have hμg : 2 * Real.pi * κ * ((k + 1 : ℕ) : ℝ) ≤ shiftMu κ θ (k + 1) := by
        dsimp [shiftMu]; push_cast; linarith [mul_pos (by positivity : 0 < 2 * Real.pi * κ) hθ0]
      have h1 := Real.one_sub_inv_le_log_of_pos (div_pos hk1 hk0)
      rw [Real.log_div hk1.ne' hk0.ne', show 1 - (((k + 1 : ℕ) : ℝ) / (k : ℝ))⁻¹ =
        1 / ((k + 1 : ℕ) : ℝ) by push_cast; field_simp [hk0.ne']; ring] at h1
      exact (one_div_le_one_div_of_le (by positivity) hμg).trans ((by ring :
        1 / (2 * Real.pi * κ * ((k + 1 : ℕ) : ℝ)) =
          (1 / (2 * Real.pi * κ)) * (1 / ((k + 1 : ℕ) : ℝ))).trans_le (by gcongr))
    have htel : ∑ k ∈ Finset.Ico A (B - 1), (Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ)) =
        Real.log (((B - 1 : ℕ) : ℝ) / (A : ℝ)) := by
      rw [Real.log_div (Nat.cast_ne_zero.mpr (by omega)) (Nat.cast_ne_zero.mpr (by omega))]
      simpa [sub_eq_add_neg, add_comm] using Ico_tele (fun m : ℕ ↦ -Real.log (m : ℝ)) hAB1.le
    have hAi : (A : ℝ)⁻¹ ≤ 2 * Real.pi * κ * Real.sqrt t :=
      inv_le_of_inv_le₀ (by positivity) (by simpa using hA_gt.le)
    have hratio : ((B - 1 : ℕ) : ℝ) / (A : ℝ) ≤ u⁻¹ := ((div_eq_mul_inv _ _).trans_le
      (mul_le_mul ((Nat.cast_le.mpr (Nat.sub_le B 1)).trans hB_le) hAi (by positivity)
        (by positivity))).trans_eq (by
      dsimp [u]; field_simp [Real.pi_ne_zero, hκ.ne', (Real.sqrt_pos.mpr ht).ne']
      rw [Real.sq_sqrt ht.le]; ring)
    have hsum_log : ∑ k ∈ Finset.Ico A (B - 1), (1 / shiftMu κ θ (k + 1)) ≤
        (1 / (2 * Real.pi * κ)) * Real.log u⁻¹ := (Finset.sum_le_sum hstep).trans <| by
      rw [← Finset.mul_sum, htel]; exact mul_le_mul_of_nonneg_left (Real.log_le_log
        (div_pos (Nat.cast_pos.mpr (by omega)) (Nat.cast_pos.mpr hA1)) hratio) (by positivity)
    have hul : u * Real.log u⁻¹ ≤ 1 := by
      have := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (inv_pos.mpr hu)) hu.le
      rw [mul_sub, mul_one, mul_inv_cancel₀ hu.ne'] at this; linarith
    have hid : (2 * Real.pi ^ 2 * t * κ ^ 2 / δ ^ 2) * ((1 / (2 * Real.pi * κ)) *
        Real.log u⁻¹) = ((Real.pi / 8) * Real.sqrt t / δ) * (u * Real.log u⁻¹) := by
      dsimp [u]; field_simp [Real.pi_ne_zero, hκ.ne', hδ.ne', (Real.sqrt_pos.mpr ht).ne']
      rw [Real.sq_sqrt ht.le]
    refine ((mul_le_mul_of_nonneg_left hsum_log (by positivity)).trans_eq hid).trans
      ((mul_le_mul_of_nonneg_left hul (by positivity)).trans
      (by simp only [mul_one]; gcongr; linarith [Real.pi_pos]))
  rw [Finset.sum_congr rfl fun j hj ↦ hsp j (Finset.mem_Ico.mp hj).2]
  have hst : ∑ k ∈ Finset.Ico A (B - 1), ‖g k - g (k + 1)‖ ≤ Real.sqrt t / (2 * δ) +
      (Real.pi / 4) * Real.sqrt t / δ := (Finset.sum_le_sum hdiff_bd).trans
    (by rw [Finset.sum_add_distrib]; exact add_le_add hsum1 hsum2)
  exact habel.trans ((mul_le_mul_of_nonneg_right (add_le_add hlast hst) zero_le_two).trans
    ((by ring : (Real.sqrt t / (2 * δ) + (Real.sqrt t / (2 * δ) + (Real.pi / 4) *
      Real.sqrt t / δ)) * 2 = (2 + Real.pi / 2) * Real.sqrt t / δ).trans_le
      (by gcongr; linarith [Real.pi_lt_four])))
private lemma Ico_blocks {α : Type*} [AddCommMonoid α] (f : ℕ → α) (a q B : ℕ) :
    ∑ k ∈ Finset.Ico a (a + q * B), f k =
      ∑ i ∈ Finset.range q, ∑ j ∈ Finset.range B, f (a + i * B + j) := by
  induction q with | zero => simp | succ q ih =>
  rw [show a + (q + 1) * B = a + q * B + B by ring, ← Finset.sum_Ico_consecutive f
    (by omega : a ≤ a + q * B) (by omega), ih, Finset.sum_range_succ,
    Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
private lemma Ico_dyadic {α : Type*} [AddCommMonoid α] (f : ℕ → α) (N₀ N J : ℕ) (hN₀ : N₀ ≤ N)
    (hN : N ≤ 2 ^ J * N₀) : ∑ m ∈ Finset.Ico N₀ N, f m = ∑ k ∈ Finset.range J,
      ∑ m ∈ Finset.Ico (min (2 ^ k * N₀) N) (min (2 ^ (k + 1) * N₀) N), f m := by
  have hgen (k : ℕ) : ∑ m ∈ Finset.Ico N₀ (min (2 ^ k * N₀) N), f m = ∑ i ∈ Finset.range k,
      ∑ m ∈ Finset.Ico (min (2 ^ i * N₀) N) (min (2 ^ (i + 1) * N₀) N), f m := by
    induction k with | zero => simp [hN₀] | succ k ih =>
    rw [← Finset.sum_Ico_consecutive f (le_min (Nat.le_mul_of_pos_left N₀ (by positivity)) hN₀)
      (min_le_min (Nat.mul_le_mul_right N₀ (Nat.pow_le_pow_right (by norm_num) k.le_succ)) le_rfl),
      ih, Finset.sum_range_succ]
  simpa [min_eq_right hN] using hgen J
private lemma log48_le : Real.log 48 ≤ 6 * Real.log 2 := by
  have h := Real.log_le_log (by norm_num) (by norm_num : (48 : ℝ) ≤ 2 ^ 6)
  rw [Real.log_pow] at h; exact_mod_cast h
private lemma weyl_octave_le {t κ θ γ δ : ℝ} (ht : 0 < t) (hκ : 0 < κ) (hθ0 : 0 < θ)
    (hδ : 0 < δ) (hδ_half : δ ≤ 1 / 2) (htk : 32 * π * t * κ ^ 2 < δ) {A A' : ℕ}
    (hA : 1 ≤ A) (hA_ge : δ / (32 * π * t * κ ^ 2) ≤ A) (hAA' : A' ≤ 2 * A) :
    ‖∑ j ∈ Finset.Ico A A', oscFn t γ (shiftMu κ θ j) / (shiftMu κ θ j : ℂ)‖ ≤
      12 * √(1 + Real.log (1 + (κ * √t)⁻¹)) * (√t / δ) := by
  rcases le_or_gt A' A with _ | hlt
  · rw [Finset.Ico_eq_empty (by omega), Finset.sum_empty, norm_zero]
    have := one_le_sqrtLog (by positivity : 0 ≤ (κ * √t)⁻¹); positivity
  let B := ⌊1 / (8 * π * t * κ ^ 2)⌋₊
  let W := √(1 + Real.log (1 + (κ * √t)⁻¹)) / (√π * κ * √t); have hW0 : 0 ≤ W := by positivity
  have hB_le : (B : ℝ) ≤ 1 / (8 * π * t * κ ^ 2) := Nat.floor_le (by positivity)
  have hB1 : 1 ≤ B := Nat.floor_pos.mpr ((one_le_div (by positivity)).mpr (by linarith))
  have hB_gt : 1 / (16 * π * t * κ ^ 2) ≤ B := by
    have := Nat.lt_floor_add_one (1 / (8 * π * t * κ ^ 2))
    have := (one_le_div (by positivity : 0 < 16 * π * t * κ ^ 2)).mpr (by linarith :
      16 * π * t * κ ^ 2 ≤ 1)
    linarith [show 1 / (8 * π * t * κ ^ 2) = 2 * (1 / (16 * π * t * κ ^ 2)) by ring]
  have hW_sub (a L : ℕ) (hLB : L ≤ B) : ‖∑ k ∈ Finset.range L, oscZ t κ θ γ (a + k)‖ ≤ W := by
    rcases Nat.eq_zero_or_pos L with rfl | hL1
    · simpa only [Finset.range_zero, Finset.sum_empty, norm_zero] using hW0
    have hL1' : (L : ℝ) ≤ 1 / (t * κ ^ 2) := ((Nat.cast_le.mpr hLB).trans hB_le).trans
      (one_div_le_one_div_of_le (by positivity)
        (by nlinarith [Real.two_le_pi, show 0 < t * κ ^ 2 by positivity]))
    have hinv : 1 / (t * κ ^ 2) = ((κ * √t)⁻¹) ^ 2 := by
      rw [inv_pow, mul_pow, Real.sq_sqrt ht.le]; field_simp [ht.ne', hκ.ne']
    have hlogL := Real.log_le_log (Nat.cast_pos.mpr hL1) (show (L : ℝ) ≤ (1 + (κ * √t)⁻¹) ^ 2 by
      nlinarith [(by positivity : 0 ≤ (κ * √t)⁻¹)])
    rw [Real.log_pow] at hlogL; push_cast at hlogL
    have hsq := Real.sqrt_le_sqrt (by linarith :
      1 + Real.log L ≤ 2 * (1 + Real.log (1 + (κ * √t)⁻¹)))
    rw [Real.sqrt_mul zero_le_two] at hsq
    refine (weyl_le ht hκ a L hL1 ((Nat.cast_le.mpr hLB).trans hB_le)).trans ?_
    rw [show √(2 * π) * κ * √t = √2 * (√π * κ * √t) by rw [Real.sqrt_mul zero_le_two]; ring]
    exact (div_le_div_of_nonneg_right hsq (by positivity)).trans_eq
      (by dsimp [W]; field_simp [(Real.sqrt_pos.mpr zero_lt_two).ne'])
  have hz_P (m : ℕ) (hm : m ∈ Finset.Ico A A') :
      ‖∑ k ∈ Finset.Ico A (m + 1), oscZ t κ θ γ k‖ ≤ ((A : ℝ) / B + 1) * W := by
    rw [Finset.mem_Ico] at hm; set len := m + 1 - A; set q := len / B; set rem := len % B
    have hdm : q * B + rem = len := by rw [mul_comm]; exact Nat.div_add_mod len B
    rw [← Finset.sum_Ico_consecutive _ (by omega : A ≤ A + q * B) (by omega),
      Ico_blocks (oscZ t κ θ γ) A q B, Finset.sum_Ico_eq_sum_range,
      show m + 1 - (A + q * B) = rem by omega]
    have h1 : ‖∑ i ∈ Finset.range q, ∑ j ∈ Finset.range B, oscZ t κ θ γ (A + i * B + j)‖ ≤
        q * W := (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ W fun i _ ↦ by
      simpa only [add_assoc] using hW_sub (A + i * B) B le_rfl).trans_eq (by simp))
    have hq : (q : ℝ) ≤ (A : ℝ) / B :=
      (le_div_iff₀ (Nat.cast_pos.mpr hB1)).mpr (by exact_mod_cast (by omega : q * B ≤ A))
    exact (norm_add_le _ _).trans (by nlinarith [hW_sub (A + q * B) rem (Nat.mod_lt len hB1).le])
  have habel := abel_real_le hlt (fun j ↦ 1 / shiftMu κ θ j) (oscZ t κ θ γ)
    (fun _ _ ↦ by dsimp [shiftMu]; positivity) (fun _ _ _ ↦ one_div_le_one_div_of_le
      (by dsimp [shiftMu]; positivity) (by dsimp [shiftMu]; gcongr; linarith)) hz_P
  rw [Finset.sum_congr rfl fun j _ ↦ show oscFn t γ (shiftMu κ θ j) / (shiftMu κ θ j : ℂ) =
    ((1 / shiftMu κ θ j : ℝ) : ℂ) * oscZ t κ θ γ j by dsimp [oscZ]; push_cast; ring]
  have ht1 : 1 / (2 * π * κ * B) ≤ 4 * t * κ / δ :=
    ((div_le_iff₀ (by positivity)).mpr <| (by field_simp [Real.pi_ne_zero, ht.ne', hκ.ne']; ring :
      (1 : ℝ) = 8 * t * κ * (2 * π * κ * (1 / (16 * π * t * κ ^ 2)))).trans_le
      (by gcongr)).trans ((le_div_iff₀ hδ).mpr (by nlinarith [mul_pos ht hκ]))
  have ht2 : 1 / (2 * π * κ * A) ≤ 16 * t * κ / δ :=
    (div_le_div_iff₀ (by positivity) hδ).mpr <| (by
      field_simp [Real.pi_ne_zero, ht.ne', hκ.ne']; ring :
      1 * δ = 16 * t * κ * (2 * π * κ * (δ / (32 * π * t * κ ^ 2)))).trans_le (by gcongr)
  have hpref : ((A : ℝ) / B + 1) / shiftMu κ θ A ≤ 20 * t * κ / δ := by
    have hle := div_le_div_of_nonneg_left (by positivity : 0 ≤ (A : ℝ) / B + 1)
      (by positivity : 0 < 2 * π * κ * A) (show 2 * π * κ * A ≤ shiftMu κ θ A by
        dsimp [shiftMu]; linarith [mul_pos (by positivity : 0 < 2 * π * κ) hθ0])
    rw [show ((A : ℝ) / B + 1) / (2 * π * κ * A) = 1 / (2 * π * κ * B) + 1 / (2 * π * κ * A) by
      field_simp [(Nat.cast_pos.mpr hB1).ne', (Nat.cast_pos.mpr hA).ne',
        Real.pi_ne_zero, hκ.ne']] at hle
    exact hle.trans ((add_le_add ht1 ht2).trans_eq (by ring))
  have h20 : 20 / √π ≤ 12 := (div_le_iff₀ (Real.sqrt_pos.mpr Real.pi_pos)).mpr
    (le_of_sq_le_sq (by rw [mul_pow, Real.sq_sqrt Real.pi_pos.le]; linarith [Real.pi_gt_three])
      (by positivity))
  refine (habel.trans_eq (by rw [one_div, div_eq_mul_inv]; ring)).trans
    ((mul_le_mul_of_nonneg_right hpref hW0).trans ?_)
  rw [show (20 * t * κ / δ) * W = (20 / √π) * √(1 + Real.log (1 + (κ * √t)⁻¹)) * (√t / δ) by
    dsimp [W]; field_simp [Real.pi_ne_zero, hκ.ne', hδ.ne',
      (Real.sqrt_pos.mpr Real.pi_pos).ne', (Real.sqrt_pos.mpr ht).ne']; rw [Real.sq_sqrt ht.le]]
  gcongr
private lemma dyadic_tail_le {t κ θ γ δ R : ℝ} (ht : 0 < t) (hκ : 0 < κ) (hθ0 : 0 < θ)
    (hδ : 0 < δ) (hδ_half : δ ≤ 1 / 2) (htk : 32 * π * t * κ ^ 2 < δ) (hR_pos : 0 ≤ R)
    {N A3 N2 : ℕ} (hN2_gt : δ / (32 * π * t * κ ^ 2) ≤ N2) (hN2_pos : 0 < N2)
    (hN2A3 : N2 ≤ A3) (hA3N : A3 < N) (hNR : (N : ℝ) ≤ (3 / (2 * π)) * R / (t * κ ^ 2) + 2) :
    ‖∑ j ∈ Finset.Ico A3 N, oscFn t γ (shiftMu κ θ j) / (shiftMu κ θ j : ℂ)‖ ≤
      84 * coreScale t κ δ R := by
  set J := Nat.log 2 (N / A3) + 1; have hA3_pos : 0 < A3 := Nat.lt_of_lt_of_le hN2_pos hN2A3
  have hN_2J : N ≤ 2 ^ J * A3 := by
    have h1 : N / A3 + 1 ≤ 2 ^ J := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (N / A3)
    have := Nat.div_add_mod N A3; have := Nat.mod_lt N hA3_pos
    nlinarith [Nat.mul_le_mul_right A3 h1]
  have hratio : (N : ℝ) / N2 ≤ 48 * (1 + R / δ) := by
    rw [div_le_iff₀ (Nat.cast_pos.mpr hN2_pos)]
    have h1 : 48 * (1 + R / δ) * (δ / (32 * π * t * κ ^ 2)) =
        (3 / (2 * π)) * R / (t * κ ^ 2) + 48 * (δ / (32 * π * t * κ ^ 2)) := by
      field_simp [Real.pi_ne_zero, ht.ne', hκ.ne', hδ.ne']; ring
    have := (one_le_div (by positivity : 0 < 32 * π * t * κ ^ 2)).mpr htk.le
    exact (hNR.trans (by linarith)).trans (mul_le_mul_of_nonneg_left hN2_gt (by positivity))
  have hJ_bd : (J : ℝ) ≤ 7 * (1 + Real.log (1 + R / δ)) := by
    have h2p : (2 : ℝ) ^ (J - 1) ≤ (N : ℝ) / N2 := by
      have hNA : ((N / A3 : ℕ) : ℝ) ≤ (N : ℝ) / A3 :=
        (le_div_iff₀ (Nat.cast_pos.mpr hA3_pos)).mpr (by exact_mod_cast Nat.div_mul_le_self N A3)
      simpa only [J, Nat.add_sub_cancel, Nat.cast_pow, Nat.cast_ofNat] using (Nat.cast_le (α :=
        ℝ).mpr (Nat.pow_log_le_self 2 (Nat.div_pos hA3N.le hA3_pos).ne')).trans
        (hNA.trans (by gcongr))
    have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlp := Real.log_le_log (by positivity) (h2p.trans hratio)
    rw [Real.log_pow, Real.log_mul (by norm_num) (by positivity)] at hlp
    have := Real.log_nonneg (by linarith [div_nonneg hR_pos hδ.le] : 1 ≤ 1 + R / δ)
    refine le_of_mul_le_mul_right ?_ hl2
    have hJc : (J : ℝ) * Real.log 2 = ((J - 1 : ℕ) : ℝ) * Real.log 2 + Real.log 2 := by
      rw [show (J : ℝ) = ((J - 1 : ℕ) : ℝ) + 1 by
        rw [Nat.cast_sub (Nat.succ_le_succ (Nat.zero_le _)), Nat.cast_one]; ring]; ring
    nlinarith [log48_le, Real.log_two_gt_d9]
  rw [Ico_dyadic _ A3 N J hA3N.le hN_2J]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _
    (12 * √(1 + Real.log (1 + (κ * √t)⁻¹)) * (√t / δ)) fun k _ ↦ ?_).trans ?_)
  · rcases le_or_gt N (2 ^ k * A3) with hle | hlt
    · rw [min_eq_right hle, min_eq_right (hle.trans (Nat.mul_le_mul_right A3
        (Nat.pow_le_pow_right (by norm_num) (by omega)))), Finset.Ico_self, Finset.sum_empty,
        norm_zero]
      have := one_le_sqrtLog (by positivity : 0 ≤ (κ * √t)⁻¹); positivity
    · rw [min_eq_left hlt.le]; exact weyl_octave_le ht hκ hθ0 hδ hδ_half htk
        (Nat.mul_pos (by positivity) hA3_pos) (hN2_gt.trans (Nat.cast_le.mpr (hN2A3.trans
        (Nat.le_mul_of_pos_left A3 (by positivity))))) ((min_le_left _ N).trans_eq (by ring))
  · rw [Finset.card_range, nsmul_eq_mul]; have hlg := one_le_logDiv hR_pos hδ
    have h1 : 0 ≤ 12 * √(1 + Real.log (1 + (κ * √t)⁻¹)) * (√t / δ) := by
      have := one_le_sqrtLog (by positivity : 0 ≤ (κ * √t)⁻¹); positivity
    exact (mul_le_mul hJ_bd le_rfl h1 (by positivity)).trans_eq (by dsimp [coreScale]; ring)
private lemma bragg_tail_le {t κ θ γ δ R : ℝ} (ht : 0 < t) (hκ : 0 < κ) (hθ0 : 0 < θ)
    (hθ1 : θ < 1) (hδ : 0 < δ) (hδ_half : δ ≤ 1 / 2)
    (hγ : δ ≤ |2 * t * κ * γ - (⌊2 * t * κ * γ + 1 / 2⌋ : ℝ)|)
    (htk : 32 * π * t * κ ^ 2 < δ) (hR_pos : 0 ≤ R) {N : ℕ}
    (hNR : (N : ℝ) ≤ (3 / (2 * π)) * R / (t * κ ^ 2) + 2)
    (hN11 : ⌊1 / (2 * π * κ * √t)⌋₊ + 1 < N) :
    ‖∑ j ∈ Finset.Ico (⌊1 / (2 * π * κ * √t)⌋₊ + 1) N, coreFn t γ (shiftMu κ θ j)‖ ≤
      89 * coreScale t κ δ R := by
  have hM_ge := sqrt_div_le_cs (t := t) hκ.le hR_pos hδ
  have hM0 := coreScale_nonneg (t := t) (κ := κ) hR_pos hδ
  set N1 := ⌊1 / (2 * π * κ * √t)⌋₊; set N2 := ⌊δ / (16 * π * t * κ ^ 2)⌋₊
  have hN2_gt : δ / (32 * π * t * κ ^ 2) ≤ N2 := by
    have := Nat.lt_floor_add_one (δ / (16 * π * t * κ ^ 2))
    have := (one_le_div (by positivity : 0 < 32 * π * t * κ ^ 2)).mpr htk.le
    linarith [show δ / (16 * π * t * κ ^ 2) = 2 * (δ / (32 * π * t * κ ^ 2)) by ring]
  have hN2_pos : 0 < N2 := Nat.floor_pos.mpr ((one_le_div (by positivity)).mpr (by linarith))
  have hμA : 1 / √t < shiftMu κ θ (N1 + 1) := by
    have := Nat.lt_floor_add_one (1 / (2 * π * κ * √t))
    have := mul_lt_mul_of_pos_left (by push_cast; linarith :
      1 / (2 * π * κ * √t) < ((N1 + 1 : ℕ) : ℝ)) (by positivity : 0 < 2 * π * κ)
    rw [show 2 * π * κ * (1 / (2 * π * κ * √t)) = 1 / √t by
      field_simp [Real.pi_ne_zero, hκ.ne']] at this
    exact this.trans (by
      dsimp [shiftMu]; push_cast; linarith [mul_pos (by positivity : 0 < 2 * π * κ) hθ0])
  rw [Finset.sum_congr rfl fun j _ ↦ coreFn_split, Finset.sum_sub_distrib]
  have hinv_sum : ‖∑ j ∈ Finset.Ico (N1 + 1) N, linFn t γ (shiftMu κ θ j)‖ ≤ √t / (2 * δ) := by
    refine (lin_inv_le hκ hθ0 hδ hγ hN11).trans ?_
    have hmu_pos : 0 < shiftMu κ θ (N1 + 1) := by dsimp [shiftMu]; positivity
    rw [show 1 / (4 * π * κ * (((N1 + 1 : ℕ) : ℝ) + θ) * δ) = 1 / (2 * shiftMu κ θ (N1 + 1) * δ)
        by dsimp [shiftMu]; push_cast; ring, div_le_div_iff₀ (by positivity) (by positivity)]
    have h2 : 1 ≤ √t * shiftMu κ θ (N1 + 1) := by
      linarith [(div_le_iff₀ (Real.sqrt_pos.mpr ht)).mp hμA.le]
    nlinarith [mul_le_mul_of_nonneg_right h2 (by positivity : 0 ≤ 2 * δ)]
  have hosc : ‖∑ j ∈ Finset.Ico (N1 + 1) N,
      oscFn t γ (shiftMu κ θ j) / (shiftMu κ θ j : ℂ)‖ ≤ 88 * coreScale t κ δ R := by
    have h4 : 4 * √t / δ = 4 * (√t / δ) := by ring
    by_cases hNN2 : N ≤ N2
    · have hr2 := core_reg2_le ht hκ hθ0 hθ1 hδ hγ htk (le_refl (N1 + 1)) (Nat.min_le_right N N2)
      rw [min_eq_left hNN2] at hr2; exact hr2.trans (by linarith [hM0, h4])
    · have hN2N : N2 < N := Nat.lt_of_not_le hNN2; set A3 := max (N1 + 1) N2
      rw [← Finset.sum_Ico_consecutive _ (le_max_left (N1 + 1) N2) (max_lt hN11 hN2N).le]
      have hp1 : ‖∑ j ∈ Finset.Ico (N1 + 1) A3,
          oscFn t γ (shiftMu κ θ j) / (shiftMu κ θ j : ℂ)‖ ≤ 4 * √t / δ := by
        rcases le_or_gt (N1 + 1) N2 with hle2 | hgt2
        · rw [show A3 = N2 from max_eq_right hle2]
          exact core_reg2_le ht hκ hθ0 hθ1 hδ hγ htk (le_refl (N1 + 1)) le_rfl
        · rw [show A3 = N1 + 1 from max_eq_left hgt2.le, Finset.Ico_self, Finset.sum_empty,
            norm_zero]; positivity
      have hp2 := dyadic_tail_le (γ := γ) ht hκ hθ0 hδ hδ_half htk hR_pos
        hN2_gt hN2_pos (le_max_right (N1 + 1) N2) (max_lt hN11 hN2N) hNR
      exact (norm_add_le _ _).trans (by linarith [hM0, h4])
  have hhalf : √t / (2 * δ) ≤ √t / δ :=
    div_le_div_of_nonneg_left (Real.sqrt_nonneg t) hδ (by linarith)
  exact (norm_sub_le _ _).trans (by linarith [add_le_add hosc (hinv_sum.trans hhalf)])
private lemma small_tail_le {t κ θ γ δ R : ℝ} (ht : 0 < t) (hκ : 0 < κ) (hθ0 : 0 < θ)
    (hδ : 0 < δ) (hδ_half : δ ≤ 1 / 2) (htk : δ ≤ 32 * π * t * κ ^ 2) (hR_pos : 0 ≤ R)
    {N : ℕ} (hNR : (N : ℝ) ≤ (3 / (2 * π)) * R / (t * κ ^ 2) + 2)
    (hN11 : ⌊1 / (2 * π * κ * √t)⌋₊ + 1 < N) :
    ‖∑ j ∈ Finset.Ico (⌊1 / (2 * π * κ * √t)⌋₊ + 1) N, coreFn t γ (shiftMu κ θ j)‖ ≤
      28 * coreScale t κ δ R := by
  set N1 := ⌊1 / (2 * π * κ * √t)⌋₊; have hN2 : 2 ≤ N := by omega
  have hN_le : (N : ℝ) ≤ 48 * (1 + R / δ) := by
    have hinv : 1 / (t * κ ^ 2) ≤ 32 * π / δ :=
      (div_le_div_iff₀ (by positivity) hδ).mpr (by linarith)
    calc (N : ℝ) ≤ (3 / (2 * π)) * R * (1 / (t * κ ^ 2)) + 2 :=
          by simpa only [div_eq_mul_inv, one_mul, mul_assoc] using hNR
      _ ≤ (3 / (2 * π)) * R * (32 * π / δ) + 2 := by gcongr
      _ ≤ 48 * (1 + R / δ) := by field_simp [Real.pi_ne_zero, hδ.ne']; linarith
  have hterm (j : ℕ) (hj : j ∈ Finset.Ico (N1 + 1) N) :
      ‖coreFn t γ (shiftMu κ θ j)‖ ≤ (1 / (π * κ)) * ((1 : ℝ) / j) := by
    rw [Finset.mem_Ico] at hj; have hjpos : (0 : ℝ) < j := Nat.cast_pos.mpr (by omega)
    have hμg : 2 * π * κ * j ≤ shiftMu κ θ j := by
      dsimp [shiftMu]; linarith [mul_pos (by positivity : 0 < 2 * π * κ) hθ0]
    have hμ0 : 0 < shiftMu κ θ j := lt_of_lt_of_le (by positivity) hμg
    have h2 : ‖exp (-I * t * (shiftMu κ θ j : ℂ) ^ 2) - 1‖ ≤ 2 :=
      (norm_sub_le _ _).trans_eq (by rw [exp_re0 (by simp [sq]), norm_one]; norm_num)
    dsimp [coreFn]; rw [norm_mul, exp_re0 (by simp), mul_one, norm_div, norm_real,
      Real.norm_of_nonneg hμ0.le]
    exact (div_le_div_of_nonneg_right h2 hμ0.le).trans
      ((div_le_div_of_nonneg_left zero_le_two (by positivity) hμg).trans_eq (by ring))
  have hharm : ∑ j ∈ Finset.Ico (N1 + 1) N, (1 : ℝ) / j ≤ 1 + Real.log N :=
    (Finset.sum_le_sum_of_subset_of_nonneg (fun j hj ↦ by rw [Finset.mem_Ico] at hj ⊢; omega)
      fun _ _ _ ↦ by positivity).trans (harm_Ico_le (by omega))
  have hlogN : 1 + Real.log N ≤ 7 * (1 + Real.log (1 + R / δ)) := by
    have hle := Real.log_le_log (Nat.cast_pos.mpr (by omega)) hN_le
    rw [Real.log_mul (by norm_num) (by positivity)] at hle
    have := Real.log_nonneg (by linarith [div_nonneg hR_pos hδ.le] : 1 ≤ 1 + R / δ)
    linarith [log48_le, Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hinv_pk : 1 / (π * κ) ≤ 4 * √t / δ := by
    have hsq : δ ^ 2 ≤ 16 * π ^ 2 * t * κ ^ 2 := by
      rw [sq]; exact (mul_le_mul (by linarith [Real.pi_gt_three] : δ ≤ π / 2) htk hδ.le
        (by positivity)).trans_eq (by ring)
    exact le_of_sq_le_sq (by rw [div_pow, div_pow, mul_pow, mul_pow, one_pow, Real.sq_sqrt ht.le,
      div_le_div_iff₀ (by positivity) (by positivity)]; linarith) (by positivity)
  have hlg1 := one_le_logDiv hR_pos hδ
  have hsc := one_le_sqrtLog (by positivity : 0 ≤ (κ * √t)⁻¹)
  refine ((by rw [Finset.mul_sum]; exact (norm_sum_le _ _).trans (Finset.sum_le_sum hterm) :
    ‖∑ j ∈ Finset.Ico (N1 + 1) N, coreFn t γ (shiftMu κ θ j)‖ ≤
      (1 / (π * κ)) * ∑ j ∈ Finset.Ico (N1 + 1) N, (1 : ℝ) / j).trans
    (mul_le_mul hinv_pk (hharm.trans hlogN) (Finset.sum_nonneg fun _ _ ↦ by positivity)
      (by positivity))).trans ?_
  rw [show (4 * √t / δ) * (7 * (1 + Real.log (1 + R / δ))) =
    28 * (1 * (1 + Real.log (1 + R / δ)) * (√t / δ)) by ring]
  dsimp [coreScale]; gcongr
private lemma core_le {t κ θ γ δ R : ℝ} (ht : 0 < t) (hκ : 0 < κ) (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (hδ : 0 < δ) (hγ : δ ≤ |2 * t * κ * γ - (⌊2 * t * κ * γ + 1 / 2⌋ : ℝ)|) (hR_pos : 0 ≤ R)
    {N : ℕ} (hNR : (N : ℝ) ≤ (3 / (2 * π)) * R / (t * κ ^ 2) + 2) :
    ‖core1 t κ θ γ N‖ ≤ 96 * coreScale t κ δ R := by
  have hδ_half : δ ≤ 1 / 2 := hγ.trans (distHalf_le _)
  have hM_ge := sqrt_div_le_cs (t := t) hκ.le hR_pos hδ
  have hM0 := coreScale_nonneg (t := t) (κ := κ) hR_pos hδ
  set N1 := ⌊1 / (2 * π * κ * √t)⌋₊
  have hr1 := core_reg1_le ht hκ hθ0 hθ1 hδ hγ (Nat.min_le_right N N1)
  have h2sq : 2 * √t ≤ √t / δ := (le_div_iff₀ hδ).mpr (by nlinarith [Real.sqrt_nonneg t])
  have h2_eq : 2 * √t / δ = 2 * (√t / δ) := by ring
  rcases le_or_gt N N1 with hNN1 | hN1N
  · rw [min_eq_left hNN1] at hr1; exact hr1.trans (by linarith [hM0, h2_eq])
  · rw [min_eq_right hN1N.le] at hr1
    have hhead : ‖core1 t κ θ γ N1 + coreFn t γ (shiftMu κ θ N1)‖ ≤ 3 * coreScale t κ δ R :=
      ((norm_add_le _ _).trans (add_le_add hr1 (core_term_le (γ := γ) ht hκ hθ0 N1))).trans
        (by linarith [hM0, h2_eq])
    rw [show core1 t κ θ γ N = core1 t κ θ γ N1 + coreFn t γ (shiftMu κ θ N1) +
        ∑ j ∈ Finset.Ico (N1 + 1) N, coreFn t γ (shiftMu κ θ j) by
      dsimp [core1]; rw [← Nat.Ico_zero_eq_range,
        ← Finset.sum_Ico_consecutive _ (Nat.zero_le (N1 + 1)) hN1N,
        Nat.Ico_zero_eq_range, Finset.sum_range_succ]]
    rcases le_or_gt N (N1 + 1) with _ | hlt
    · rw [Finset.Ico_eq_empty (by omega), Finset.sum_empty, add_zero]
      exact hhead.trans (by linarith [hM0])
    · have htail : ‖∑ j ∈ Finset.Ico (N1 + 1) N, coreFn t γ (shiftMu κ θ j)‖ ≤
          89 * coreScale t κ δ R := by
        by_cases htk : 32 * π * t * κ ^ 2 < δ
        · exact bragg_tail_le ht hκ hθ0 hθ1 hδ hδ_half hγ htk hR_pos hNR hlt
        · push Not at htk
          exact (small_tail_le ht hκ hθ0 hδ hδ_half htk hR_pos hNR hlt).trans (by linarith [hM0])
      exact (norm_add_le _ _).trans (by linarith [hM0, add_le_add hhead htail])

/-! ### 4. Residue Decomposition and Per-Residue Error Bound -/

private lemma tendsto_Icc {f : ℤ → ℂ} (hf : Summable f) :
    Tendsto (fun M : ℕ ↦ ∑ k ∈ Finset.Icc (-(M : ℤ)) M, f k) atTop (nhds (∑' k : ℤ, f k)) :=
  hf.hasSum.comp <| tendsto_atTop_atTop.mpr fun s ↦ ⟨s.sup Int.natAbs, fun _ hM _ hk ↦
    Finset.mem_Icc.mpr <| by have := (Finset.le_sup hk).trans hM; omega⟩
private lemma inv_sq_tail_le (N M : ℕ) :
    (∑ k ∈ Finset.Icc (N + 1) M, (1 : ℝ) / (k : ℝ) ^ 2) ≤ 2 / ((N : ℝ) + 1) := by
  rcases lt_or_ge M (N + 1) with _ | hge
  · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]; positivity
  let w : ℕ → ℝ := fun j ↦ 1 / ((N : ℝ) + j + 1 / 2)
  rw [show Finset.Icc (N + 1) M = Finset.Ico (N + 1) (M + 1) by ext k; simp,
    Finset.sum_Ico_eq_sum_range, show M + 1 - (N + 1) = M - N by omega, ← Nat.Ico_zero_eq_range]
  refine (Finset.sum_le_sum fun j _ ↦ ?_).trans ((Ico_tele w (Nat.zero_le _)).le.trans ?_)
  · dsimp [w]; push_cast; rw [div_sub_div _ _ (by positivity) (by positivity),
      div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
  · have : w 0 ≤ 2 / ((N : ℝ) + 1) := by
      dsimp [w]; rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
    linarith [show (0 : ℝ) ≤ w (M - N) by dsimp [w]; positivity]
private lemma lin_tail_le {t κ θ γ δ : ℝ} (ht : 0 < t) (hκ : 0 < κ) (hθ0 : 0 < θ) (hδ : 0 < δ)
    (hγ : δ ≤ |2 * t * κ * γ - (⌊2 * t * κ * γ + 1 / 2⌋ : ℝ)|) {N M : ℕ} (hNM : N < M)
    (hlow : 1 / (κ * √t) ≤ (N : ℝ) + θ) :
    ‖∑ j ∈ Finset.Ico N M, linFn t γ (shiftMu κ θ j)‖ ≤ √t / (4 * π * δ) := by
  have h1 : 1 ≤ ((N : ℝ) + θ) * (κ * √t) := (div_le_iff₀ (by positivity)).mp hlow
  refine (lin_inv_le hκ hθ0 hδ hγ hNM).trans ?_
  rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith [mul_pos Real.pi_pos hδ]
private lemma Icc_pos_eq (κ θ : ℝ) (g : ℝ → ℂ) (a : ℕ) (b : ℤ) :
    ∑ m ∈ Finset.Icc (a : ℤ) b, g (2 * π * κ * (m + θ)) =
      ∑ j ∈ Finset.Ico a (b + 1).toNat, g (shiftMu κ θ j) :=
  Finset.sum_bij (fun m _ ↦ m.toNat)
    (fun _ hm ↦ by simp only [Finset.mem_Icc, Finset.mem_Ico] at hm ⊢; omega)
    (fun _ hx _ hy _ ↦ by simp only [Finset.mem_Icc] at hx hy; omega)
    (fun j hj ↦ ⟨j, by simp only [Finset.mem_Ico, Finset.mem_Icc] at hj ⊢; omega, by omega⟩)
    fun m hm ↦ by
      congr 1; dsimp [shiftMu]; rw [show ((m.toNat : ℕ) : ℝ) = m by
        exact_mod_cast Int.toNat_of_nonneg ((Finset.mem_Icc.mp hm).1.trans' (Int.natCast_nonneg a))]
private lemma Icc_neg_eq (κ θ : ℝ) (g : ℝ → ℂ) (a : ℤ) (b : ℕ) :
    ∑ m ∈ Finset.Icc a (-(b : ℤ) - 1), g (2 * π * κ * (m + θ)) =
      ∑ j ∈ Finset.Ico b (-a).toNat, g (-shiftMu κ (1 - θ) j) :=
  Finset.sum_bij (fun m _ ↦ (-1 - m).toNat)
    (fun _ hm ↦ by simp only [Finset.mem_Icc, Finset.mem_Ico] at hm ⊢; omega)
    (fun _ hx _ hy _ ↦ by simp only [Finset.mem_Icc] at hx hy; omega)
    (fun j hj ↦ ⟨-(j : ℤ) - 1,
      by simp only [Finset.mem_Ico, Finset.mem_Icc] at hj ⊢; omega, by omega⟩)
    fun m hm ↦ by
      congr 1; dsimp [shiftMu]; rw [show (((-1 - m).toNat : ℕ) : ℝ) = -1 - m by
        exact_mod_cast Int.toNat_of_nonneg (by have := (Finset.mem_Icc.mp hm).2; omega)]; ring
private lemma shifted_diff_le {t κ θ γ δ R : ℝ} (ht : 0 < t) (hκ : 0 < κ) (hθ0 : 0 < θ)
    (hθ1 : θ < 1) (hδ : 0 < δ) (hγ : δ ≤ |2 * t * κ * γ - (⌊2 * t * κ * γ + 1 / 2⌋ : ℝ)|)
    (hR_pos : 0 ≤ R) {f : ℤ} (hγf : γ = 2 * π * κ * f) {K_cut M : ℕ}
    (hKf : f.natAbs + 1 ≤ K_cut) (hKM : K_cut + f.natAbs + 1 ≤ M)
    (hK_low : 1 / (κ * √t) ≤ (K_cut : ℝ) - f.natAbs)
    (hK_hi : (K_cut : ℝ) + f.natAbs + 1 ≤ (3 / (2 * π)) * R / (t * κ ^ 2) + 2) :
    let lam : ℤ → ℝ := fun k ↦ 2 * π * κ * (k + θ)
    ‖(∑ k ∈ Finset.Icc (-(K_cut : ℤ)) K_cut, exp (-I * t * (lam k : ℂ) ^ 2) /
      ((lam k - γ : ℝ) : ℂ)) - exp (-I * t * (γ : ℂ) ^ 2) *
      ∑ m ∈ Finset.Icc (-(M : ℤ)) M, linFn t γ (lam m)‖ ≤ 193 * coreScale t κ δ R := by
  intro lam; have hμ_ne (m : ℤ) : (lam m : ℂ) ≠ 0 :=
    ofReal_ne_zero.mpr (mul_ne_zero (by positivity) (add_theta_ne0 hθ0 hθ1 m))
  have hshift : ∑ k ∈ Finset.Icc (-(K_cut : ℤ)) K_cut, exp (-I * t * (lam k : ℂ) ^ 2) /
      ((lam k - γ : ℝ) : ℂ) = exp (-I * t * (γ : ℂ) ^ 2) *
      (∑ m ∈ Finset.Icc (-(K_cut : ℤ) - f) ((K_cut : ℤ) - f), coreFn t γ (lam m) +
        ∑ m ∈ Finset.Icc (-(K_cut : ℤ) - f) ((K_cut : ℤ) - f), linFn t γ (lam m)) := by
    rw [Finset.sum_congr rfl fun k _ ↦ show exp (-I * t * (lam k : ℂ) ^ 2) /
        ((lam k - γ : ℝ) : ℂ) = exp (-I * t * (γ : ℂ) ^ 2) *
          (coreFn t γ (lam (k - f)) + linFn t γ (lam (k - f))) by
      have hd : lam k - γ = lam (k - f) := by dsimp [lam]; rw [hγf]; push_cast; ring
      have he : exp (-I * t * (lam k : ℂ) ^ 2) = exp (-I * t * (γ : ℂ) ^ 2) *
          (exp (-I * t * (lam (k - f) : ℂ) ^ 2) * exp (-2 * I * t * γ * lam (k - f))) := by
        rw [← exp_add, ← exp_add, show (lam k : ℂ) = γ + lam (k - f) by exact_mod_cast by linarith]
        ring_nf
      rw [hd, he]; dsimp [coreFn, linFn]; field_simp [hμ_ne (k - f)]; ring, ← Finset.mul_sum,
      ← Finset.sum_add_distrib]
    congr 1; exact Finset.sum_bij (fun k _ ↦ k - f)
      (fun _ hk ↦ by simp only [Finset.mem_Icc] at hk ⊢; omega) (fun _ _ _ _ h ↦ by omega)
      (fun m hm ↦ ⟨m + f, by simp only [Finset.mem_Icc] at hm ⊢; omega, by omega⟩) fun _ _ ↦ rfl
  set Np := ((K_cut : ℤ) - f + 1).toNat; set Nn := ((K_cut : ℤ) + f).toNat
  have hneg_γ : δ ≤ |2 * t * κ * (-γ) - (⌊2 * t * κ * (-γ) + 1 / 2⌋ : ℝ)| := by
    rw [show 2 * t * κ * (-γ) = -(2 * t * κ * γ) by ring, distHalf_neg]; exact hγ
  have hb1 := core_le ht hκ hθ0 hθ1 hδ hγ hR_pos ((by exact_mod_cast (by omega :
    (Np : ℤ) ≤ K_cut + f.natAbs + 1) : (Np : ℝ) ≤ K_cut + f.natAbs + 1).trans hK_hi)
  have hb2 := core_le (θ := 1 - θ) ht hκ (by linarith) (by linarith) hδ hneg_γ hR_pos
    ((by exact_mod_cast (by omega : (Nn : ℤ) ≤ K_cut + f.natAbs + 1) :
      (Nn : ℝ) ≤ K_cut + f.natAbs + 1).trans hK_hi)
  have htailR : ‖∑ m ∈ Finset.Icc ((K_cut : ℤ) - f + 1) M, linFn t γ (lam m)‖ ≤
      √t / (4 * π * δ) := by
    rw [show ((K_cut : ℤ) - f + 1) = Np by omega, Icc_pos_eq κ θ (linFn t γ) Np M,
      show ((M : ℤ) + 1).toNat = M + 1 by omega]
    have hNp : (K_cut : ℝ) - f.natAbs ≤ Np := by
      exact_mod_cast (by omega : (K_cut : ℤ) - f.natAbs ≤ Np)
    exact lin_tail_le ht hκ hθ0 hδ hγ (by omega) (by linarith)
  have htailL : ‖∑ m ∈ Finset.Icc (-(M : ℤ)) (-(K_cut : ℤ) - f - 1), linFn t γ (lam m)‖ ≤
      √t / (4 * π * δ) := by
    rw [show -(K_cut : ℤ) - f - 1 = -(Nn : ℤ) - 1 by omega,
      Icc_neg_eq κ θ (linFn t γ) (-(M : ℤ)) Nn, show (-(-(M : ℤ))).toNat = M by omega,
      show ∑ j ∈ Finset.Ico Nn M, linFn t γ (-shiftMu κ (1 - θ) j) =
        -∑ j ∈ Finset.Ico Nn M, linFn t (-γ) (shiftMu κ (1 - θ) j) by
        rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ linFn_neg .., norm_neg]
    have hNn : (K_cut : ℝ) - f.natAbs ≤ Nn := by
      exact_mod_cast (by omega : (K_cut : ℤ) - f.natAbs ≤ Nn)
    exact lin_tail_le ht hκ (by linarith) hδ hneg_γ (by omega) (by linarith)
  rw [hshift, ← mul_sub, norm_mul, exp_re0 (by simp [sq]), one_mul]
  have h1 : ‖∑ m ∈ Finset.Icc (-(K_cut : ℤ) - f) ((K_cut : ℤ) - f), coreFn t γ (lam m)‖ ≤
      192 * coreScale t κ δ R := by
    rw [Icc_split2 (fun m ↦ coreFn t γ (lam m)) (by omega : -(K_cut : ℤ) - f ≤ (-1 : ℤ) + 1)
        (by omega : (-1 : ℤ) ≤ (K_cut : ℤ) - f), show (-1 : ℤ) + 1 = ((0 : ℕ) : ℤ) by norm_num,
      show (-1 : ℤ) = -((0 : ℕ) : ℤ) - 1 by norm_num,
      Icc_pos_eq κ θ (coreFn t γ) 0 ((K_cut : ℤ) - f),
      Icc_neg_eq κ θ (coreFn t γ) (-(K_cut : ℤ) - f) 0, Nat.Ico_zero_eq_range,
      Nat.Ico_zero_eq_range, show ((K_cut : ℤ) - f + 1).toNat = Np by omega,
      show (-(-(K_cut : ℤ) - f)).toNat = Nn by omega,
      show ∑ j ∈ Finset.range Np, coreFn t γ (shiftMu κ θ j) = core1 t κ θ γ Np from rfl,
      show ∑ j ∈ Finset.range Nn, coreFn t γ (-shiftMu κ (1 - θ) j) = -core1 t κ (1 - θ) (-γ) Nn
        by dsimp [core1]; rw [← Finset.sum_neg_distrib]
           exact Finset.sum_congr rfl fun _ _ ↦ coreFn_neg ..]
    exact (norm_add_le _ _).trans (by rw [norm_neg]; linarith [add_le_add hb1 hb2])
  have h2 : ‖∑ m ∈ Finset.Icc (-(K_cut : ℤ) - f) ((K_cut : ℤ) - f), linFn t γ (lam m) -
      ∑ m ∈ Finset.Icc (-(M : ℤ)) M, linFn t γ (lam m)‖ ≤ coreScale t κ δ R := by
    have hsp := Icc_split2 (fun m ↦ linFn t γ (lam m))
      (by omega : -(M : ℤ) ≤ (-(K_cut : ℤ) - f - 1) + 1) (by omega : -(K_cut : ℤ) - f - 1 ≤ M)
    rw [show (-(K_cut : ℤ) - f - 1) + 1 = -(K_cut : ℤ) - f by ring,
      Icc_split2 (fun m ↦ linFn t γ (lam m)) (by omega : -(K_cut : ℤ) - f ≤ (K_cut : ℤ) - f + 1)
        (by omega : (K_cut : ℤ) - f ≤ M)] at hsp
    rw [hsp, show ∀ a b c : ℂ, a - (b + (a + c)) = -(b + c) from fun _ _ _ ↦ by ring, norm_neg]
    refine (norm_add_le _ _).trans ((add_le_add htailL htailR).trans (le_trans ?_
      (sqrt_div_le_cs hκ.le hR_pos hδ)))
    rw [← add_div, div_le_div_iff₀ (by positivity) hδ]
    have h2pi : (2 : ℝ) ≤ 4 * π := by linarith [Real.two_le_pi]
    nlinarith [mul_nonneg (Real.sqrt_nonneg t) hδ.le]
  rw [add_sub_assoc]; exact (norm_add_le _ _).trans (by linarith [h1, h2])

/-! ### 5. Main Off-Diagonal and Unified Lemma 3 Theorems (§5.3) -/

private lemma dist_mom_ge {κ θ : ℝ} (hκ : 0 < κ) (hθ0 : 0 < θ) (hθ1 : θ < 1) {f k : ℤ}
    (hk : 2 * f.natAbs + 2 ≤ k.natAbs) :
    π * κ * k.natAbs ≤ |2 * π * κ * f - 2 * π * κ * (k + θ)| := by
  have hfk : (2 : ℝ) * f.natAbs + 2 ≤ k.natAbs := by exact_mod_cast hk
  have : |(k : ℝ)| = k.natAbs := by rw [← Int.cast_abs]; simp
  have : |(f : ℝ)| = f.natAbs := by rw [← Int.cast_abs]; simp
  have h1 : (k.natAbs : ℝ) / 2 ≤ |(f : ℝ) - (k + θ)| := by
    rw [abs_sub_comm, show (k : ℝ) + θ - f = k - (f - θ) by ring]
    linarith [abs_sub_abs_le_abs_sub (k : ℝ) (f - θ),
      (abs_sub (f : ℝ) θ).trans_eq (by rw [abs_of_pos hθ0])]
  rw [show 2 * π * κ * f - 2 * π * κ * (k + θ) = 2 * π * κ * (f - (k + θ)) by ring, abs_mul,
    abs_of_pos (by positivity)]
  nlinarith [mul_pos Real.pi_pos hκ]
private lemma summable_res {L t κ θ : ℝ} {n : ℕ} (hL : 0 < L) (hκ : κ = boxSpacing L n)
    (hθ0 : 0 < θ) (hθ1 : θ < 1) (u w : WaveletMode n) (K_cut : ℕ)
    (hKu : 2 * u.freq.natAbs + 2 ≤ K_cut + 1) (hKw : 2 * w.freq.natAbs + 2 ≤ K_cut + 1) :
    let lam : ℤ → ℝ := fun k ↦ 2 * π * κ * (k + θ)
    let T_full : ℤ → ℂ := fun k ↦ exp (-I * t * (lam k : ℂ) ^ 2) /
      (((modeMomentum L u - lam k : ℝ) : ℂ) * ((modeMomentum L w - lam k : ℝ) : ℂ))
    (∀ k : ℤ, K_cut < k.natAbs →
      ‖T_full k‖ ≤ (1 / (π * κ) ^ 2) * (1 / (k.natAbs : ℝ) ^ 2)) ∧ Summable T_full := by
  intro lam T_full
  have hκ_pos : 0 < κ := hκ ▸ by
    rw [boxSpacing_apply]; exact div_pos (Nat.cast_pos.mpr (Fin.pos u.box)) hL
  have hmom (v : WaveletMode n) : modeMomentum L v = 2 * π * κ * v.freq := by
    rw [hκ, modeMomentum_apply, boxMomentum_apply, boxSpacing_apply]; ring
  have hTb (k : ℤ) (hk : K_cut < k.natAbs) :
      ‖T_full k‖ ≤ (1 / (π * κ) ^ 2) * (1 / (k.natAbs : ℝ) ^ 2) := by
    have hk_pos : (0 : ℝ) < k.natAbs := Nat.cast_pos.mpr (by omega)
    dsimp [T_full]; rw [norm_div, exp_re0 (by simp [sq]), norm_mul, norm_real, norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs]
    refine (div_le_div_of_nonneg_left zero_le_one
      (by positivity : 0 < (π * κ * k.natAbs) * (π * κ * k.natAbs)) ?_).trans_eq (by ring)
    rw [hmom u, hmom w]; exact mul_le_mul (dist_mom_ge hκ_pos hθ0 hθ1 (by omega))
      (dist_mom_ge hκ_pos hθ0 hθ1 (by omega)) (by positivity) (by positivity)
  refine ⟨hTb, ((TwistedLattice.summable_exp_mul_div_add_sq hθ0 hθ1 0).norm.congr fun k ↦ by
    rw [ofReal_zero, mul_zero, zero_mul, exp_zero, norm_div, norm_one, norm_pow,
      show (k : ℂ) + θ = ((k + θ : ℝ) : ℂ) by push_cast; rfl, norm_real, Real.norm_eq_abs,
      sq_abs]).mul_left (4 / (π * κ) ^ 2) |>.of_norm_bounded_eventually (eventually_cofinite.mpr
        (Set.Finite.subset (Set.finite_Icc (-(K_cut : ℤ)) K_cut) fun k hk ↦ ?_))⟩
  simp only [mem_ofPred_eq, not_le, mem_Icc] at hk ⊢; by_contra hnot
  have : |(k : ℝ)| = k.natAbs := by rw [← Int.cast_abs]; simp
  have : (1 : ℝ) ≤ k.natAbs := by exact_mod_cast (by omega : 1 ≤ k.natAbs)
  have h2 := pow_le_pow_left₀ (abs_nonneg _)
    (by linarith [abs_add_le (k : ℝ) θ, abs_of_pos hθ0] : |(k : ℝ) + θ| ≤ 2 * k.natAbs) 2
  rw [mul_pow, sq_abs] at h2
  have h4 : (1 : ℝ) / (k.natAbs : ℝ) ^ 2 ≤ 4 / ((k : ℝ) + θ) ^ 2 := (div_le_div_iff₀
    (sq_pos_of_pos (Nat.cast_pos.mpr (by omega)))
    (sq_pos_of_ne_zero (add_theta_ne0 hθ0 hθ1 k))).mpr (by linarith)
  exact hk.not_ge ((hTb k (by omega)).trans
    ((mul_le_mul_of_nonneg_left h4 (by positivity)).trans_eq (by ring)))
private lemma tendsto_linSum {t κ θ γ δ : ℝ} (hκ : 0 < κ) (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (hδ : 0 < δ) (hγ : δ ≤ |2 * t * κ * γ - (⌊2 * t * κ * γ + 1 / 2⌋ : ℝ)|) :
    let μ : ℤ → ℝ := fun m ↦ 2 * π * κ * (m + θ)
    Tendsto (fun M : ℕ ↦ exp (-I * t * (γ : ℂ) ^ 2) * ∑ m ∈ Finset.Icc (-(M : ℤ)) M,
      exp (-2 * I * t * (γ : ℂ) * (μ m : ℂ)) / (μ m : ℂ)) atTop
      (nhds (exp (-I * t * (γ : ℂ) ^ 2) * (1 / ((2 * π * κ : ℝ) : ℂ) *
        ((π : ℂ) / (Real.sin (π * θ) : ℂ)) * exp (2 * π * I * (θ : ℂ) *
          (((-⌊2 * t * κ * γ⌋ - 1 : ℤ) : ℂ) + 1 / 2))))) := by
  intro μ
  have hx_ne (k : ℤ) (hk : -4 * π * t * κ * γ = 2 * π * k) : False :=
    ne_int_of_dist hδ hγ (-k) (by
      have := congrArg (· / (-2 * π)) hk; push_cast
      field_simp [Real.pi_ne_zero] at this ⊢; linarith)
  have htw := (TwistedLattice.tendsto_sum_exp_mul_div_add hθ0 hθ1 hx_ne).const_mul
    (exp (-I * t * (γ : ℂ) ^ 2) * (1 / ((2 * π * κ : ℝ) : ℂ)))
  rw [show ⌊(-4 * π * t * κ * γ) / (2 * π)⌋ = -⌊2 * t * κ * γ⌋ - 1 by
    rw [show (-4 * π * t * κ * γ) / (2 * π) = -(2 * t * κ * γ) by
      field_simp [Real.pi_ne_zero]; ring]; exact floor_neg_ne (ne_int_of_dist hδ hγ)] at htw
  simp only [mul_assoc] at htw ⊢; refine htw.congr' (Eventually.of_forall fun M ↦ ?_); congr 1
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ ↦ ?_; dsimp [μ]; push_cast
  rw [div_mul_div_comm, one_mul, show 2 * ((π : ℂ) * κ) * (m + θ) = 2 * π * κ * (m + θ) by ring]
  congr 2; ring
private lemma pref_mul_lim {L t α β γ : ℝ} {n : ℕ} (hL : 0 < L) (hn : 0 < n) (hαβ : α - β ≠ 0)
    (q : Fin n) (d : ℤ) :
    let κ := boxSpacing L n; let θ := ((q.val : ℝ) + 1 / 2) / n
    let eqExp : ℤ → ℂ := fun j ↦ exp (2 * π * I * ((((q.val : ℝ) + 1 / 2) * j / n : ℝ) : ℂ))
    let pref : ℂ := (((n : ℝ) / L ^ 2 * (4 * Real.sin (π * θ) ^ 2) : ℝ) : ℂ) * eqExp d
    pref * ((1 / ((α - β : ℝ) : ℂ)) * (exp (-I * t * (γ : ℂ) ^ 2) *
      (1 / ((2 * π * κ : ℝ) : ℂ) * ((π : ℂ) / (Real.sin (π * θ) : ℂ)) *
        exp (2 * π * I * (θ : ℂ) * (((-⌊2 * t * κ * γ⌋ - 1 : ℤ) : ℂ) + 1 / 2))))) =
      ((κ : ℂ) / (I * ((α - β : ℝ) : ℂ))) * (1 / n) * (1 - exp (-2 * π * I * (θ : ℂ))) *
        (exp (-I * t * (γ : ℂ) ^ 2) * eqExp (d - ⌊2 * t * κ * γ⌋)) := by
  intro κ θ eqExp pref; have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hκ : 0 < κ := by dsimp [κ]; rw [boxSpacing_apply]; positivity
  have hθ1 : θ < 1 := by
    have : (q.val : ℝ) + 1 ≤ n := by exact_mod_cast q.isLt
    dsimp [θ]; rw [div_lt_one hnR]; linarith
  have hsC : (Real.sin (π * θ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr
    (Real.sin_pos_of_pos_of_lt_pi (by dsimp [θ]; positivity)
      (mul_lt_of_lt_one_right Real.pi_pos hθ1)).ne'
  have hsin_eq : 2 * (Real.sin (π * θ) : ℂ) * exp (-π * I * (θ : ℂ)) =
      (1 / I) * (1 - exp (-2 * π * I * (θ : ℂ))) := by
    have he : (1 : ℂ) - exp (-2 * π * I * (θ : ℂ)) = exp (-π * I * (θ : ℂ)) *
        (exp (((π * θ : ℝ) : ℂ) * I) - exp ((-((π * θ : ℝ) : ℂ)) * I)) := by
      rw [mul_sub, ← exp_add, ← exp_add,
        show -π * I * θ + ((π * θ : ℝ) : ℂ) * I = 0 by push_cast; ring,
        show -π * I * θ + (-((π * θ : ℝ) : ℂ)) * I = -2 * π * I * θ by push_cast; ring, exp_zero]
    rw [he, exp_mul_I, exp_mul_I, cos_neg, sin_neg, ofReal_sin]; field_simp [I_ne_zero]; ring
  have hexp_d : eqExp d * exp (2 * π * I * (θ : ℂ) *
      (((-⌊2 * t * κ * γ⌋ - 1 : ℤ) : ℂ) + 1 / 2)) =
      exp (-π * I * (θ : ℂ)) * eqExp (d - ⌊2 * t * κ * γ⌋) := by
    dsimp [eqExp]; rw [← exp_add, ← exp_add]; congr 1
    dsimp [θ]; push_cast; field_simp [hnC]; ring
  dsimp only [pref]; rw [show (n : ℝ) / L ^ 2 = κ ^ 2 / n by
    dsimp [κ]; rw [boxSpacing_apply]; field_simp [hL.ne', hnR.ne']]
  have hαβC : (α : ℂ) - β ≠ 0 := by exact_mod_cast hαβ
  have hκC : (κ : ℂ) ≠ 0 := ofReal_ne_zero.mpr hκ.ne'
  have hpiC : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  trans ((κ : ℂ) / (α - β)) * (1 / n) * exp (-I * t * (γ : ℂ) ^ 2) *
      ((2 * (Real.sin (π * θ) : ℂ) * exp (-π * I * (θ : ℂ))) * eqExp (d - ⌊2 * t * κ * γ⌋))
  · rw [mul_assoc (2 * (Real.sin (π * θ) : ℂ)), ← hexp_d]
    push_cast; field_simp [hnC, hαβC, hsC, hκC, hpiC]; ring
  · rw [hsin_eq]; push_cast; field_simp [I_ne_zero]
private lemma residueErr_le {L t δ : ℝ} {n : ℕ} (hL : 0 < L) (hn : 0 < n) (ht_pos : 0 < t)
    {u w : WaveletMode n} (hfreq : u.freq ≠ w.freq) (hδ : 0 < δ)
    (hα : δ ≤ |2 * t * boxSpacing L n * modeMomentum L u -
      (⌊2 * t * boxSpacing L n * modeMomentum L u + 1 / 2⌋ : ℝ)|)
    (hβ : δ ≤ |2 * t * boxSpacing L n * modeMomentum L w -
      (⌊2 * t * boxSpacing L n * modeMomentum L w + 1 / 2⌋ : ℝ)|) (q : Fin n) :
    let κ := boxSpacing L n; let α := modeMomentum L u; let β := modeMomentum L w
    let R := t * κ * (|α| + |β|) + |α - β| * √t
    let d : ℤ := (boxIndex u : ℤ) - (boxIndex w : ℤ)
    let eqExp : ℤ → ℂ := fun j ↦ exp (2 * π * I * ((((q.val : ℝ) + 1 / 2) * j / n : ℝ) : ℂ))
    let pref : ℂ := (((n : ℝ) / L ^ 2 *
      (4 * Real.sin (π * (((q.val : ℝ) + 1 / 2) / n)) ^ 2) : ℝ) : ℂ) * eqExp d
    let lead : ℂ := ((κ : ℂ) / (I * ((α - β : ℝ) : ℂ))) * (1 / n) *
      (1 - exp (-2 * π * I * ((((q.val : ℝ) + 1 / 2) / n : ℝ) : ℂ))) *
      (exp (-I * t * (α : ℂ) ^ 2) * eqExp (d - ⌊2 * t * κ * α⌋) -
        exp (-I * t * (β : ℂ) ^ 2) * eqExp (d - ⌊2 * t * κ * β⌋))
    ‖pref * (∑' k : ℤ, exp (-I * t * (residueMomentum L q k : ℂ) ^ 2) /
      (((α - residueMomentum L q k : ℝ) : ℂ) * ((β - residueMomentum L q k : ℝ) : ℂ))) -
      lead‖ ≤ (1556 / n) * (κ ^ 2 * coreScale t κ δ R / |α - β|) := by
  intro κ α β R d eqExp pref lead; have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hκ : 0 < κ := by dsimp [κ]; rw [boxSpacing_apply]; positivity
  have hmom (v : WaveletMode n) : modeMomentum L v = 2 * π * κ * v.freq := by
    dsimp [κ]; rw [modeMomentum_apply, boxMomentum_apply, boxSpacing_apply]; ring
  have hαβ_eq : α - β = 2 * π * κ * ((u.freq - w.freq : ℤ) : ℝ) := by
    dsimp [α, β]; rw [hmom u, hmom w]; push_cast; ring
  have hαβ_ne : α - β ≠ 0 := hαβ_eq ▸ mul_ne_zero (by positivity) (Int.cast_ne_zero.mpr (by omega))
  have hαβ_ge : 2 * π * κ ≤ |α - β| := by
    rw [hαβ_eq, abs_mul, abs_of_pos (by positivity), ← Int.cast_abs]
    exact (mul_one _).symm.trans_le (mul_le_mul_of_nonneg_left
      (by exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hfreq)) (by positivity))
  have hαβ_pos : 0 < |α - β| := lt_of_lt_of_le (by positivity) hαβ_ge
  have hR_pos : 0 ≤ R := by dsimp [R]; positivity
  let θ := ((q.val : ℝ) + 1 / 2) / n; have hθ0 : 0 < θ := by dsimp [θ]; positivity
  have hθ1 : θ < 1 := by
    have : (q.val : ℝ) + 1 ≤ n := by exact_mod_cast q.isLt
    dsimp [θ]; rw [div_lt_one hnR]; linarith
  let K_cut := 2 * (u.freq.natAbs + w.freq.natAbs) +
    ⌊|α - β| / (2 * π * κ ^ 2 * √t)⌋₊ + 1
  let lam : ℤ → ℝ := fun k ↦ 2 * π * κ * (k + θ)
  have hlam_eq (k : ℤ) : residueMomentum L q k = lam k := by
    dsimp [lam, θ, κ]; rw [residueMomentum_apply, boxSpacing_apply]
    field_simp [hL.ne', hnR.ne']; ring
  simp_rw [hlam_eq]
  let T_full : ℤ → ℂ := fun k ↦ exp (-I * t * (lam k : ℂ) ^ 2) /
    (((α - lam k : ℝ) : ℂ) * ((β - lam k : ℝ) : ℂ))
  obtain ⟨hT_bound, hT_summ⟩ := summable_res (t := t) hL (rfl : κ = boxSpacing L n) hθ0 hθ1 u w
    K_cut (by dsimp [K_cut]; omega) (by dsimp [K_cut]; omega)
  let Lfun : ℝ → ℕ → ℂ := fun γ M ↦ exp (-I * t * (γ : ℂ) ^ 2) *
    ∑ m ∈ Finset.Icc (-(M : ℤ)) M, exp (-2 * I * t * (γ : ℂ) * (lam m : ℂ)) / (lam m : ℂ)
  let Csum : ℝ → ℂ := fun γ ↦ ∑ k ∈ Finset.Icc (-(K_cut : ℤ)) K_cut,
    exp (-I * t * (lam k : ℂ) ^ 2) / ((lam k - γ : ℝ) : ℂ)
  have hΔ_tend : Tendsto (fun M : ℕ ↦ pref * (∑ k ∈ Finset.Icc (-(M : ℤ)) M, T_full k -
        (1 / ((α - β : ℝ) : ℂ)) * (Lfun α M - Lfun β M))) atTop
      (nhds (pref * (∑' k : ℤ, T_full k) - lead)) := by
    have hS := ((tendsto_Icc hT_summ).sub (((tendsto_linSum hκ hθ0 hθ1 hδ hα).sub
      (tendsto_linSum hκ hθ0 hθ1 hδ hβ)).const_mul (1 / ((α - β : ℝ) : ℂ)))).const_mul pref
    have hpα := pref_mul_lim hL hn (t := t) (γ := α) hαβ_ne q d
    have hpβ := pref_mul_lim hL hn (t := t) (γ := β) hαβ_ne q d
    dsimp only [pref, eqExp, θ] at hpα hpβ ⊢
    rwa [show pref * (∑' k : ℤ, T_full k - (1 / ((α - β : ℝ) : ℂ)) * (_ - _)) =
        pref * (∑' k : ℤ, T_full k) - lead by
      rw [mul_sub, mul_sub, mul_sub, hpα, hpβ]; dsimp [lead, θ]; ring] at hS
  have hpref_norm : ‖pref‖ ≤ 4 * κ ^ 2 / n := by
    dsimp [pref, eqExp]; rw [norm_mul, exp_re0 (by simp), mul_one, norm_real,
      Real.norm_of_nonneg (by positivity), show (n : ℝ) / L ^ 2 = κ ^ 2 / n by
        dsimp [κ]; rw [boxSpacing_apply]; field_simp [hL.ne', hnR.ne']]
    exact (mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (by norm_num)
      (Real.sin_sq_le_one _)) (by positivity)).trans_eq (by ring)
  refine le_of_tendsto hΔ_tend.norm (eventually_atTop.mpr
    ⟨K_cut + u.freq.natAbs + w.freq.natAbs + 1, fun M hM ↦ ?_⟩)
  have htail_bd (s : Finset ℤ) (hs : ∀ k ∈ s, K_cut + 1 ≤ k.natAbs ∧ k.natAbs ≤ M)
      (hinj : ∀ a ∈ s, ∀ b ∈ s, a.natAbs = b.natAbs → a = b) :
      ‖∑ k ∈ s, T_full k‖ ≤ (1 / (π * κ) ^ 2) * (2 / (K_cut + 1)) := by
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun k hk ↦ hT_bound k (hs k hk).1).trans ?_)
    rw [← Finset.mul_sum]; refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [← Finset.sum_image (f := fun j : ℕ ↦ (1 : ℝ) / (j : ℝ) ^ 2) (g := Int.natAbs) hinj]
    exact (Finset.sum_le_sum_of_subset_of_nonneg (fun j hj ↦ by
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hj; exact Finset.mem_Icc.mpr (hs k hk))
      fun _ _ _ ↦ by positivity).trans (inv_sq_tail_le K_cut M)
  have htail_tot : ‖∑ k ∈ Finset.Icc (-(M : ℤ)) (-(K_cut : ℤ) - 1), T_full k +
      ∑ k ∈ Finset.Icc ((K_cut : ℤ) + 1) M, T_full k‖ ≤ 3 * coreScale t κ δ R / |α - β| := by
    have hK_inv : 1 / ((K_cut : ℝ) + 1) ≤ 2 * π * κ ^ 2 * √t / |α - β| := by
      have := Nat.lt_floor_add_one (|α - β| / (2 * π * κ ^ 2 * √t))
      have hlt : |α - β| / (2 * π * κ ^ 2 * √t) < K_cut := by
        have : (0 : ℝ) ≤ 2 * (u.freq.natAbs + w.freq.natAbs) := by positivity
        dsimp [K_cut]; push_cast; linarith
      rw [div_le_div_iff₀ (by positivity) hαβ_pos]; nlinarith [((div_lt_iff₀
        (by positivity)).mp hlt).le, mul_pos Real.pi_pos (mul_pos (sq_pos_of_pos hκ)
        (Real.sqrt_pos.mpr ht_pos))]
    have h8 : 8 / π ≤ 3 / δ := (div_le_div_iff₀ Real.pi_pos hδ).mpr <| by
      have := hα.trans (distHalf_le _); nlinarith [Real.pi_gt_three]
    have h1 : (1 / (π * κ) ^ 2) * (2 / (K_cut + 1)) * 2 ≤ (8 / π) * √t / |α - β| :=
      ((by ring : _ = (4 / (π * κ) ^ 2) * (1 / ((K_cut : ℝ) + 1))).trans_le
        (mul_le_mul_of_nonneg_left hK_inv (by positivity))).trans_eq
        (by field_simp [Real.pi_ne_zero, hκ.ne']; ring)
    refine ((norm_add_le _ _).trans ((add_le_add
      (htail_bd _ (fun _ hk ↦ by simp only [Finset.mem_Icc] at hk; omega)
        fun _ ha _ hb _ ↦ by simp only [Finset.mem_Icc] at ha hb; omega)
      (htail_bd _ (fun _ hk ↦ by simp only [Finset.mem_Icc] at hk; omega)
        fun _ ha _ hb _ ↦ by simp only [Finset.mem_Icc] at ha hb; omega)).trans_eq
      (by ring))).trans (h1.trans ?_)
    have := sqrt_div_le_cs (t := t) hκ.le hR_pos hδ
    exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h8 (Real.sqrt_nonneg t))
      hαβ_pos.le).trans (by
      rw [show (3 / δ) * √t / |α - β| = 3 * (√t / δ) / |α - β| by ring]; gcongr)
  have hcore_pf : ∑ k ∈ Finset.Icc (-(K_cut : ℤ)) K_cut, T_full k =
      (1 / ((α - β : ℝ) : ℂ)) * (Csum α - Csum β) := by
    dsimp [Csum]; rw [← Finset.sum_sub_distrib, Finset.mul_sum]; refine Finset.sum_congr rfl
      fun k _ ↦ ?_
    have hne_v (v : WaveletMode n) : (lam k : ℂ) - modeMomentum L v ≠ 0 := by
      have hdv : lam k - modeMomentum L v = 2 * π * κ * (((k - v.freq : ℤ) : ℝ) + θ) := by
        dsimp [lam]; rw [hmom v]; push_cast; ring
      exact_mod_cast (hdv ▸ mul_ne_zero (by positivity) (add_theta_ne0 hθ0 hθ1 _))
    have hαβC : (modeMomentum L u : ℂ) - modeMomentum L w ≠ 0 := by exact_mod_cast hαβ_ne
    dsimp [T_full, α, β]; simp only [ofReal_sub]
    rw [show ((modeMomentum L u : ℂ) - lam k) * ((modeMomentum L w : ℂ) - lam k) =
        ((lam k : ℂ) - modeMomentum L u) * ((lam k : ℂ) - modeMomentum L w) by ring,
      div_sub_div _ _ (hne_v u) (hne_v w)]; field_simp [hne_v u, hne_v w, hαβC]; ring
  have hshift (v : WaveletMode n) (hf : v.freq.natAbs ≤ u.freq.natAbs + w.freq.natAbs)
      (hvδ : δ ≤ |2 * t * κ * modeMomentum L v -
        (⌊2 * t * κ * modeMomentum L v + 1 / 2⌋ : ℝ)|) :
      ‖Csum (modeMomentum L v) - Lfun (modeMomentum L v) M‖ ≤ 193 * coreScale t κ δ R := by
    have hK_low : 1 / (κ * √t) ≤ (K_cut : ℝ) - v.freq.natAbs := by
      have := Nat.lt_floor_add_one (|α - β| / (2 * π * κ ^ 2 * √t))
      have : (v.freq.natAbs : ℝ) ≤ 2 * (u.freq.natAbs + w.freq.natAbs) := by
        exact_mod_cast (by omega : v.freq.natAbs ≤ 2 * (u.freq.natAbs + w.freq.natAbs))
      have h3 : 1 / (κ * √t) ≤ |α - β| / (2 * π * κ ^ 2 * √t) :=
        (div_le_div_iff₀ (by positivity) (by positivity)).mpr <| (by ring : 1 * (2 * π * κ ^ 2 *
          √t) = (2 * π * κ) * (κ * √t)).trans_le (by gcongr)
      exact h3.trans (by dsimp [K_cut]; push_cast; linarith)
    have hK_hi : (K_cut : ℝ) + v.freq.natAbs + 1 ≤ (3 / (2 * π)) * R / (t * κ ^ 2) + 2 := by
      have hvm (x : WaveletMode n) : |modeMomentum L x| = 2 * π * κ * x.freq.natAbs := by
        rw [hmom x, abs_mul, abs_of_pos (by positivity), ← Int.cast_abs]; simp
      have hR_eq : (3 / (2 * π)) * R / (t * κ ^ 2) = 3 * ((u.freq.natAbs : ℝ) + w.freq.natAbs) +
          (3 / (2 * π)) * (|α - β| / (κ ^ 2 * √t)) := by
        dsimp [R, α, β]; rw [hvm u, hvm w]; field_simp [Real.pi_ne_zero, ht_pos.ne', hκ.ne',
          (Real.sqrt_pos.mpr ht_pos).ne']; ring_nf; rw [Real.sq_sqrt ht_pos.le]
      have hfl := Nat.floor_le (by positivity : 0 ≤ |α - β| / (2 * π * κ ^ 2 * √t))
      have : 2 * ((u.freq.natAbs : ℝ) + w.freq.natAbs) + v.freq.natAbs ≤
          3 * (u.freq.natAbs + w.freq.natAbs) := by exact_mod_cast (by omega :
        2 * (u.freq.natAbs + w.freq.natAbs) + v.freq.natAbs ≤ 3 * (u.freq.natAbs + w.freq.natAbs))
      rw [hR_eq, show (3 / (2 * π)) * (|α - β| / (κ ^ 2 * √t)) =
        3 * (|α - β| / (2 * π * κ ^ 2 * √t)) by ring]
      dsimp [K_cut]; push_cast; linarith [show 0 ≤ |α - β| / (2 * π * κ ^ 2 * √t) by positivity]
    exact shifted_diff_le (M := M) ht_pos hκ hθ0 hθ1 hδ hvδ hR_pos (hmom v)
      (by dsimp [K_cut]; omega) (by omega) hK_low hK_hi
  have hcore_diff : ‖∑ k ∈ Finset.Icc (-(K_cut : ℤ)) K_cut, T_full k -
      (1 / ((α - β : ℝ) : ℂ)) * (Lfun α M - Lfun β M)‖ ≤ 386 * coreScale t κ δ R / |α - β| := by
    rw [hcore_pf, ← mul_sub, norm_mul, norm_div, norm_one, norm_real, Real.norm_eq_abs,
      show (Csum α - Csum β) - (Lfun α M - Lfun β M) =
        (Csum α - Lfun α M) - (Csum β - Lfun β M) by ring]
    exact (mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add
      (hshift u (by omega) hα) (hshift w (by omega) hβ))) (by positivity)).trans_eq (by ring)
  have hM_split := Icc_split2 T_full (by omega : -(M : ℤ) ≤ (-(K_cut : ℤ) - 1) + 1)
    (by omega : -(K_cut : ℤ) - 1 ≤ M)
  rw [show (-(K_cut : ℤ) - 1) + 1 = -(K_cut : ℤ) by ring, Icc_split2 T_full
    (by omega : -(K_cut : ℤ) ≤ (K_cut : ℤ) + 1) (by omega : (K_cut : ℤ) ≤ M)] at hM_split
  rw [norm_mul, hM_split, show ∀ a b c d : ℂ, (b + (a + c)) - d = (a - d) + (b + c) from
    fun _ _ _ _ ↦ by ring]
  exact (mul_le_mul hpref_norm ((norm_add_le _ _).trans ((add_le_add hcore_diff htail_tot).trans_eq
    (by ring : 386 * coreScale t κ δ R / |α - β| + 3 * coreScale t κ δ R / |α - β| =
      389 * coreScale t κ δ R / |α - β|))) (norm_nonneg _) (by positivity)).trans_eq (by ring)

/-- **Lemma 3 (off-diagonal case `u.freq ≠ w.freq`, `α ≠ β`)**: explicit non-resonant
hydrodynamic error bound whenever `2 t κ α` and `2 t κ β` stay at distance at least `δ > 0`
from `ℤ`. -/
theorem norm_freeGreen_sub_hydroGreen_of_freq_ne_le {L : ℝ} {n : ℕ} (hL : 0 < L) (hn : 0 < n)
    {t : ℝ} (ht : 0 ≤ t) {u w : WaveletMode n} (hfreq : u.freq ≠ w.freq) {δ : ℝ} (hδ : 0 < δ)
    (hα : δ ≤ |2 * t * boxSpacing L n * modeMomentum L u -
      (⌊2 * t * boxSpacing L n * modeMomentum L u + 1 / 2⌋ : ℝ)|)
    (hβ : δ ≤ |2 * t * boxSpacing L n * modeMomentum L w -
      (⌊2 * t * boxSpacing L n * modeMomentum L w + 1 / 2⌋ : ℝ)|) :
    let κ : ℝ := boxSpacing L n; let α : ℝ := modeMomentum L u; let β : ℝ := modeMomentum L w
    ‖freeGreen L t u w - hydroGreen L t u w‖ ≤
      1600 * (κ ^ 2 * Real.sqrt t / |α - β|) *
        ((1 / δ) * Real.sqrt (1 + Real.log (1 + (κ * Real.sqrt t)⁻¹)) *
          (1 + Real.log (1 + (t * κ * (|α| + |β|) + |α - β| * Real.sqrt t) / δ))) := by
  intro κ α β; have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have ht_pos : 0 < t := lt_of_le_of_ne ht fun h0 ↦ by
    subst h0; simp only [mul_zero, zero_mul, zero_add] at hα
    rw [Int.floor_eq_zero_iff.mpr ⟨by norm_num, by norm_num⟩] at hα; norm_num at hα; linarith
  let R := t * κ * (|α| + |β|) + |α - β| * √t
  have hR_pos : 0 ≤ R := by dsimp [R, κ]; rw [boxSpacing_apply]; positivity
  rw [show 1600 * (κ ^ 2 * √t / |α - β|) * ((1 / δ) * √(1 + Real.log (1 + (κ * √t)⁻¹)) *
      (1 + Real.log (1 + R / δ))) = 1600 * (κ ^ 2 * coreScale t κ δ R / |α - β|) by
      dsimp [coreScale, R]; ring,
    freeGreen_eq_sum_residue hL t u w, hydroGreen_of_freq_ne L t hfreq]
  let d : ℤ := (boxIndex u : ℤ) - (boxIndex w : ℤ)
  rw [← sum_exp_residue_sub_eq_discreteDeriv hn d ⌊2 * t * κ * α⌋,
    ← sum_exp_residue_sub_eq_discreteDeriv hn d ⌊2 * t * κ * β⌋]
  simp_rw [Finset.mul_sum]; rw [← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul (Finset.univ : Finset (Fin n)) _
    ((1556 / n) * (κ ^ 2 * coreScale t κ δ R / |α - β|)) fun q _ ↦ (le_of_eq (by
      dsimp only [d, κ, α, β]; congr 2 <;> (push_cast; ring))).trans
      (residueErr_le hL hn ht_pos hfreq hδ hα hβ q)).trans ?_)
  rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, show (n : ℝ) * ((1556 / n) *
    (κ ^ 2 * coreScale t κ δ R / |α - β|)) = 1556 * (κ ^ 2 * coreScale t κ δ R / |α - β|) by
    field_simp [hnR.ne']]
  have := coreScale_nonneg (t := t) (κ := κ) hR_pos hδ; gcongr; norm_num

/-- Uniform existential form of the non-resonant off-diagonal (`u.freq ≠ w.freq`) Lemma 3 error
bound. -/
theorem exists_hydroGreen_offdiag_bound :
    ∃ C > 0, ∀ (L : ℝ) (n : ℕ) (t : ℝ) (u w : WaveletMode n) (δ : ℝ),
      0 < L → 0 < n → 0 ≤ t → u.freq ≠ w.freq → 0 < δ →
      δ ≤ |2 * t * boxSpacing L n * modeMomentum L u -
        (⌊2 * t * boxSpacing L n * modeMomentum L u + 1 / 2⌋ : ℝ)| →
      δ ≤ |2 * t * boxSpacing L n * modeMomentum L w -
        (⌊2 * t * boxSpacing L n * modeMomentum L w + 1 / 2⌋ : ℝ)| →
      ‖freeGreen L t u w - hydroGreen L t u w‖ ≤
        C * (boxSpacing L n ^ 2 * Real.sqrt t / |modeMomentum L u - modeMomentum L w|) *
          ((1 / δ) * Real.sqrt (1 + Real.log (1 + (boxSpacing L n * Real.sqrt t)⁻¹)) *
            (1 + Real.log (1 + (t * boxSpacing L n *
              (|modeMomentum L u| + |modeMomentum L w|) +
              |modeMomentum L u - modeMomentum L w| * Real.sqrt t) / δ))) :=
  ⟨1600, by norm_num, fun _ _ _ _ _ _ hL hn ht hfreq hδ hα hβ ↦
    norm_freeGreen_sub_hydroGreen_of_freq_ne_le hL hn ht hfreq hδ hα hβ⟩

/-- **Lemma 3 (unified diagonal and non-resonant off-diagonal error bound)**: combines
`norm_freeGreen_sub_hydroGreen_of_freq_eq_le` and `norm_freeGreen_sub_hydroGreen_of_freq_ne_le`
with momentum denominator `max |α - β| κ` (`0 < δ ≤ 1 / 2`). -/
theorem norm_freeGreen_sub_hydroGreen_le {L : ℝ} {n : ℕ} (hL : 0 < L) (hn : 0 < n)
    {t : ℝ} (ht : 0 ≤ t) (u w : WaveletMode n) {δ : ℝ} (hδ : 0 < δ) (hδ_half : δ ≤ 1 / 2)
    (hα : u.freq ≠ w.freq →
      δ ≤ |2 * t * boxSpacing L n * modeMomentum L u -
        (⌊2 * t * boxSpacing L n * modeMomentum L u + 1 / 2⌋ : ℝ)|)
    (hβ : u.freq ≠ w.freq →
      δ ≤ |2 * t * boxSpacing L n * modeMomentum L w -
        (⌊2 * t * boxSpacing L n * modeMomentum L w + 1 / 2⌋ : ℝ)|) :
    let κ : ℝ := boxSpacing L n; let α : ℝ := modeMomentum L u; let β : ℝ := modeMomentum L w
    ‖freeGreen L t u w - hydroGreen L t u w‖ ≤
      1600 * (κ ^ 2 * Real.sqrt t / max |α - β| κ) *
        ((1 / δ) * Real.sqrt (1 + Real.log (1 + (κ * Real.sqrt t)⁻¹)) *
          (1 + Real.log (1 + (t * κ * (|α| + |β|) + |α - β| * Real.sqrt t) / δ))) := by
  intro κ α β; have hκ : 0 < κ := by dsimp [κ]; rw [boxSpacing_apply]; positivity
  by_cases hfreq : u.freq = w.freq
  · have hαβ : α = β := by dsimp [α, β]; rw [modeMomentum_apply, modeMomentum_apply, hfreq]
    rw [show max |α - β| κ = κ by rw [hαβ, sub_self, abs_zero, max_eq_right hκ.le],
      show κ ^ 2 * √t / κ = κ * √t by field_simp [hκ.ne']]
    have hδ2 : 2 ≤ 1 / δ := (le_div_iff₀ hδ).mpr (by linarith)
    have h2 : 2 ≤ (1 / δ) * √(1 + Real.log (1 + (κ * √t)⁻¹)) *
        (1 + Real.log (1 + (t * κ * (|α| + |β|) + |α - β| * √t) / δ)) :=
      (by norm_num : (2 : ℝ) = 2 * 1 * 1).trans_le (mul_le_mul (mul_le_mul hδ2 (one_le_sqrtLog
        (by positivity)) zero_le_one (by positivity)) (one_le_logDiv (R := t * κ * (|α| + |β|) +
        |α - β| * √t) (by positivity) hδ) zero_le_one (by positivity))
    exact (norm_freeGreen_sub_hydroGreen_of_freq_eq_le hL hn ht hfreq).trans
      ((by dsimp [κ]; nlinarith [mul_nonneg hκ.le (Real.sqrt_nonneg t)] :
        18 * boxSpacing L n * √t ≤ 1600 * (κ * √t) * 2).trans
        (mul_le_mul_of_nonneg_left h2 (by positivity)))
  · have hge : κ ≤ |α - β| := by
      have hαβ : α - β = 2 * π * κ * ((u.freq - w.freq : ℤ) : ℝ) := by
        dsimp [α, β, κ]; simp only [modeMomentum_apply, boxMomentum_apply, boxSpacing_apply]
        push_cast; ring
      have h1 : (1 : ℝ) ≤ |(u.freq - w.freq : ℤ)| := by
        exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hfreq)
      rw [hαβ, abs_mul, abs_of_pos (by positivity : 0 < 2 * π * κ), ← Int.cast_abs]
      nlinarith [Real.two_le_pi, mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2 * π * κ)]
    rw [max_eq_left hge]
    exact norm_freeGreen_sub_hydroGreen_of_freq_ne_le hL hn ht hfreq hδ (hα hfreq) (hβ hfreq)

/-- Non-vacuity witness showing that all hypotheses of
`norm_freeGreen_sub_hydroGreen_of_freq_ne_le` are jointly satisfiable on a non-degenerate
two-box system (`L = 2π`, `n = 2`, `t = π / 16`, `u = (box 1, freq 1)`, `w = (box 0, freq 2)`,
`δ = 1 / 4`). -/
theorem hydroGreen_offdiag_nonresonant_witness :
    let L : ℝ := 2 * Real.pi; let n : ℕ := 2; let t : ℝ := Real.pi / 16
    let u : WaveletMode n := ⟨⟨1, by decide⟩, 1⟩
    let w : WaveletMode n := ⟨⟨0, by decide⟩, 2⟩
    let δ : ℝ := 1 / 4
    0 < L ∧ 0 < n ∧ 0 ≤ t ∧ u.freq ≠ w.freq ∧ 0 < δ ∧
      δ ≤ |2 * t * boxSpacing L n * modeMomentum L u -
        (⌊2 * t * boxSpacing L n * modeMomentum L u + 1 / 2⌋ : ℝ)| ∧
      δ ≤ |2 * t * boxSpacing L n * modeMomentum L w -
        (⌊2 * t * boxSpacing L n * modeMomentum L w + 1 / 2⌋ : ℝ)| ∧
      ‖freeGreen L t u w - hydroGreen L t u w‖ ≤
        1600 * (boxSpacing L n ^ 2 * Real.sqrt t / |modeMomentum L u - modeMomentum L w|) *
          ((1 / δ) * Real.sqrt (1 + Real.log (1 + (boxSpacing L n * Real.sqrt t)⁻¹)) *
            (1 + Real.log (1 + (t * boxSpacing L n *
              (|modeMomentum L u| + |modeMomentum L w|) +
              |modeMomentum L u - modeMomentum L w| * Real.sqrt t) / δ))) := by
  intro L n t u w δ
  have hκ : boxSpacing L n = 1 / π := by
    dsimp [L, n]; rw [boxSpacing_apply]; field_simp [Real.pi_ne_zero]; norm_num
  have hmom (v : WaveletMode n) : modeMomentum L v = 2 * (v.freq : ℝ) := by
    dsimp [L, n]; rw [modeMomentum_apply, boxMomentum_apply]; field_simp [Real.pi_ne_zero]; ring
  have hα : δ ≤ |2 * t * boxSpacing L n * modeMomentum L u -
      (⌊2 * t * boxSpacing L n * modeMomentum L u + 1 / 2⌋ : ℝ)| := by
    rw [show 2 * t * boxSpacing L n * modeMomentum L u = 1 / 4 by
        rw [hκ, hmom]; dsimp [t, u]; field_simp [Real.pi_ne_zero]; norm_num,
      show ⌊(1 / 4 : ℝ) + 1 / 2⌋ = 0 from Int.floor_eq_iff.mpr ⟨by norm_num, by norm_num⟩]
    norm_num [δ]
  have hβ : δ ≤ |2 * t * boxSpacing L n * modeMomentum L w -
      (⌊2 * t * boxSpacing L n * modeMomentum L w + 1 / 2⌋ : ℝ)| := by
    rw [show 2 * t * boxSpacing L n * modeMomentum L w = 1 / 2 by
        rw [hκ, hmom]; dsimp [t, w]; field_simp [Real.pi_ne_zero]; norm_num,
      show ⌊(1 / 2 : ℝ) + 1 / 2⌋ = 1 from Int.floor_eq_iff.mpr ⟨by norm_num, by norm_num⟩]
    norm_num [δ]
  exact ⟨by dsimp [L]; positivity, by decide, by dsimp [t]; positivity, by decide,
    by norm_num [δ], hα, hβ, norm_freeGreen_sub_hydroGreen_of_freq_ne_le
      (by dsimp [L]; positivity) (by decide) (by dsimp [t]; positivity) (by decide)
      (by norm_num [δ]) hα hβ⟩

end Papers.arxiv_2303_17494

end
