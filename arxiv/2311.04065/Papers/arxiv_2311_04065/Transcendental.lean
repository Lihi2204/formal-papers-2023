module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Mihai Halic, "A study of the One-Dimensional Heat-Conduction Equation with Radiation",
arXiv:2311.04065, https://arxiv.org/abs/2311.04065. Original paper copyright (c) 2023 Mihai Halic,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author is
implied. See README.md. -/

public import TauCeti.Analysis.SpecialFunctions.Artanh
public import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Transcendental Equations for the Heat-Conduction Equation with Radiation

This module formalizes unique solvability, iteration convergence, and explicit two-sided analytic
bounds for the one-parameter and five-parameter transcendental equations arising in the
one-dimensional heat-conduction equation with Stefan-Boltzmann radiation.

## Main declarations

* `Papers.arxiv_2311_04065.transRhs`, `Papers.arxiv_2311_04065.tanhFixedPt`,
  `Papers.arxiv_2311_04065.transSol` — right-hand side `c (1 - c tanh(Λ c)) / (c - tanh(Λ c))`,
  fixed point `c₀(Λ) ∈ [0, 1)` of `c ↦ tanh(Λ c)` with convergence
  `Papers.arxiv_2311_04065.tendsto_iterate_tanh_mul_tanhFixedPt` and concrete bounds
  (`Papers.arxiv_2311_04065.tanhFixedPt_gt_of_ge_Lmin`,
  `Papers.arxiv_2311_04065.tanhFixedPt_gt_of_five_le`), and unique solution
  `c(ζ, Λ) ∈ (c₀(Λ), 1)`.
* `Papers.arxiv_2311_04065.transSolLower`, `Papers.arxiv_2311_04065.transSolUpper`,
  `Papers.arxiv_2311_04065.transSolLowerLarge`,
  `Papers.arxiv_2311_04065.transSolUpperLarge` — hyperbolic brackets
  `c_-(ζ, Λ) ≤ c(ζ, Λ) ≤ c_+(ζ, Λ)` for `1 < Λ` and simplified brackets for `5 ≤ Λ`.
* `Papers.arxiv_2311_04065.tanh_div_approx`, `Papers.arxiv_2311_04065.transSolBiquad` — cubic
  estimate on `tanh x / x` over `(0, 3 / 2]` and biquadratic bracket for `0 < Λ < 3 / 2`.
* `Papers.arxiv_2311_04065.genTransC`, `Papers.arxiv_2311_04065.genTransLower`,
  `Papers.arxiv_2311_04065.genTransUpper` — Möbius reduction and explicit sub- and
  supersolutions for `(z₁ - α C) / (z₁ + β C) = (z₀ - α C) / (z₀ + β C) exp(2 L C)`.

## Source correspondence

* `ssct:treq-1`: (`eq:cc`), (`tab:cc`), (`lm:cc`).
* `ssct:bound-c`: (`eq:X`), (`eq:ccm`), (`eq:ccp`), (`eq:cc5`), (`eq:tanh-bound`), (`eq:c-Lsmall`),
  (`rmk:cc`).
* `ssct:treq-2`: (`eq:zetac`), (`eq:CC`), (`eq:CC-bounds`).

## Formalization Notes

* In (`rmk:cc`)(i), the prose reverses the inequality to `c_+(ζ, Λ) ≤ c ≤ c_-(ζ, Λ)`;
  `Papers.arxiv_2311_04065.transSolLower_lt_transSolUpper` proves
  `c_-(ζ, Λ) < c_+(ζ, Λ)`.
* In (`eq:c-Lsmall`), the numerator is printed with `1 - ζ (Λ - 1)` instead of `1 + ζ (Λ - 1)`,
  which is negative (`-1 / 5 < 0`) at `ζ = 3, Λ = 7 / 5`
  (`Papers.arxiv_2311_04065.biquad_printed_numerator_neg_witness`).
-/

public section

namespace Papers.arxiv_2311_04065

open Filter Set
open scoped Topology

/-! ### Reduced transcendental equation and fixed point of `c ↦ tanh (Λ * c)` -/

/-- Right-hand side `c * (1 - c * tanh (Λ * c)) / (c - tanh (Λ * c))` of the reduced equation. -/
@[expose] noncomputable def transRhs (Λ c : ℝ) : ℝ :=
  c * (1 - c * Real.tanh (Λ * c)) / (c - Real.tanh (Λ * c))

/-- Definitional unfolding of `transRhs`. -/
theorem transRhs_def (Λ c : ℝ) :
    transRhs Λ c = c * (1 - c * Real.tanh (Λ * c)) / (c - Real.tanh (Λ * c)) := rfl

@[simp]
theorem transRhs_one (Λ : ℝ) : transRhs Λ 1 = 1 := by
  simp [transRhs, sub_ne_zero.mpr (Real.tanh_lt_one Λ).ne']

private lemma exp_two_mul_eq_one_add_tanh_div (x : ℝ) :
    Real.exp (2 * x) = (1 + Real.tanh x) / (1 - Real.tanh x) := by
  rw [Real.one_add_tanh, Real.one_sub_tanh, div_div_div_cancel_right₀ (Real.cosh_pos x).ne',
    ← Real.exp_sub]; congr 1; ring

private lemma trans_cross_diff (ζ Λ c : ℝ) (hc₀ : 0 < c) (hζ : 1 < ζ) :
    (1 - c) / (1 + c) * Real.exp (2 * Λ * c) - (ζ - c) / (ζ + c) =
      2 * ((c - Real.tanh (Λ * c)) * (-ζ) + c * (1 - c * Real.tanh (Λ * c))) /
        ((1 + c) * (1 - Real.tanh (Λ * c)) * (ζ + c)) := by
  have h1c : 1 + c ≠ 0 := by linarith
  have h1t : 1 - Real.tanh (Λ * c) ≠ 0 := sub_ne_zero.mpr (Real.tanh_lt_one (Λ * c)).ne'
  have hζc : ζ + c ≠ 0 := by linarith
  rw [show 2 * Λ * c = 2 * (Λ * c) by ring, exp_two_mul_eq_one_add_tanh_div]
  set t := Real.tanh (Λ * c); have h1t' : 1 - t ≠ 0 := h1t
  rw [sub_eq_iff_eq_add]; field_simp [h1c, h1t', hζc]; ring

/-- Equivalence between the exponential and hyperbolic-tangent forms when `1 < ζ`, `0 < c < 1`. -/
theorem transEq_exp_iff_tanh {ζ Λ c : ℝ} (hζ : 1 < ζ) (hc₀ : 0 < c) (hc₁ : c < 1) :
    (ζ - c) / (ζ + c) = (1 - c) / (1 + c) * Real.exp (2 * Λ * c) ↔
      (ζ - 1) * (c / (ζ - c ^ 2)) = Real.tanh (Λ * c) := by
  have hden : (1 + c) * (1 - Real.tanh (Λ * c)) * (ζ + c) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by linarith) (sub_pos.mpr (Real.tanh_lt_one _)).ne') (by linarith)
  rw [eq_comm (a := (ζ - c) / (ζ + c)), ← sub_eq_zero, trans_cross_diff ζ Λ c hc₀ hζ,
    div_eq_zero_iff]
  simp only [hden, or_false]; rw [mul_div_assoc', div_eq_iff (by nlinarith : ζ - c ^ 2 ≠ 0)]
  constructor <;> intro h <;> linarith

/-- Equivalence between the hyperbolic-tangent and `transRhs` forms when `1 < ζ`, `0 < c < 1`, and
`tanh (Λ * c) < c`. -/
theorem transEq_tanh_iff_transRhs {ζ Λ c : ℝ} (hζ : 1 < ζ) (hc₀ : 0 < c) (hc₁ : c < 1)
    (ht : Real.tanh (Λ * c) < c) :
    (ζ - 1) * (c / (ζ - c ^ 2)) = Real.tanh (Λ * c) ↔ ζ = transRhs Λ c := by
  rw [transRhs_def, mul_div_assoc', div_eq_iff (by nlinarith : ζ - c ^ 2 ≠ 0),
    eq_div_iff (sub_ne_zero.mpr ht.ne')]
  constructor <;> intro h <;> linarith

/-- Equivalence between the exponential and `transRhs` forms when `1 < ζ`, `0 < c < 1`, and
`tanh (Λ * c) < c`. -/
theorem transEq_exp_iff_transRhs {ζ Λ c : ℝ} (hζ : 1 < ζ) (hc₀ : 0 < c) (hc₁ : c < 1)
    (ht : Real.tanh (Λ * c) < c) :
    (ζ - c) / (ζ + c) = (1 - c) / (1 + c) * Real.exp (2 * Λ * c) ↔ ζ = transRhs Λ c :=
  (transEq_exp_iff_tanh hζ hc₀ hc₁).trans (transEq_tanh_iff_transRhs hζ hc₀ hc₁ ht)

/-- Upper-bound inequality equivalence between the exponential form and `ζ ≤ transRhs Λ c`. -/
theorem transLe_exp_iff_le_transRhs {ζ Λ c : ℝ} (hζ : 1 < ζ) (hc₀ : 0 < c)
    (ht : Real.tanh (Λ * c) < c) :
    (ζ - c) / (ζ + c) ≤ (1 - c) / (1 + c) * Real.exp (2 * Λ * c) ↔ ζ ≤ transRhs Λ c := by
  have hden : (0 : ℝ) < (1 + c) * (1 - Real.tanh (Λ * c)) * (ζ + c) :=
    mul_pos (mul_pos (by linarith) (sub_pos.mpr (Real.tanh_lt_one _))) (by linarith)
  rw [← sub_nonneg, trans_cross_diff ζ Λ c hc₀ hζ, div_nonneg_iff]
  simp only [not_le_of_gt hden, and_false, or_false, hden.le, and_true, transRhs_def,
    le_div_iff₀ (sub_pos.mpr ht)]
  constructor <;> intro h <;> linarith

/-- Lower-bound inequality equivalence between the exponential form and `transRhs Λ c ≤ ζ`. -/
theorem exp_le_trans_iff_transRhs_le {ζ Λ c : ℝ} (hζ : 1 < ζ) (hc₀ : 0 < c)
    (ht : Real.tanh (Λ * c) < c) :
    (1 - c) / (1 + c) * Real.exp (2 * Λ * c) ≤ (ζ - c) / (ζ + c) ↔ transRhs Λ c ≤ ζ := by
  have hden : (0 : ℝ) < (1 + c) * (1 - Real.tanh (Λ * c)) * (ζ + c) :=
    mul_pos (mul_pos (by linarith) (sub_pos.mpr (Real.tanh_lt_one _))) (by linarith)
  rw [← sub_nonpos, trans_cross_diff ζ Λ c hc₀ hζ, div_nonpos_iff]
  simp only [not_le_of_gt hden, and_false, false_or, hden.le, and_true, transRhs_def,
    div_le_iff₀ (sub_pos.mpr ht)]
  constructor <;> intro h <;> linarith

private lemma strictMonoOn_cosh_Ici : StrictMonoOn Real.cosh (Ici 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici 0) Real.continuous_cosh.continuousOn fun x hx ↦ ?_
  rw [interior_Ici] at hx; rw [Real.deriv_cosh]; exact Real.sinh_pos_iff.mpr hx

private lemma lt_sinh_of_pos {x : ℝ} (hx : 0 < x) : x < Real.sinh x := by
  have hsm : StrictMonoOn (fun s ↦ Real.sinh s - s) (Ici 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 0) (by fun_prop) fun s hs ↦ ?_
    rw [interior_Ici] at hs
    have hd : HasDerivAt (fun y ↦ Real.sinh y - y) (Real.cosh s - 1) s :=
      (Real.hasDerivAt_sinh s).sub (hasDerivAt_id s)
    rw [hd.deriv]
    linarith [strictMonoOn_cosh_Ici (le_rfl : (0 : ℝ) ∈ Ici 0) hs.le hs, Real.cosh_zero]
  simpa using hsm (le_rfl : (0 : ℝ) ∈ Ici 0) hx.le hx

private lemma tanh_lt_self_of_pos {x : ℝ} (hx : 0 < x) : Real.tanh x < x := by
  have hanti : StrictAntiOn (fun t ↦ Real.tanh t - t) (Ici 0) := by
    refine strictAntiOn_of_deriv_neg (convex_Ici 0) (by fun_prop) fun t ht ↦ ?_
    rw [interior_Ici] at ht
    have hd : HasDerivAt (fun s ↦ Real.tanh s - s) (1 / Real.cosh t ^ 2 - 1) t :=
      (Real.hasDerivAt_tanh t).sub (hasDerivAt_id t)
    rw [hd.deriv, ← Real.one_sub_tanh_sq]
    nlinarith [show 0 < Real.tanh t by simpa using Real.tanh_strictMono ht]
  simpa using hanti (le_rfl : (0 : ℝ) ∈ Ici 0) hx.le hx

private lemma hasDerivAt_tanh_mul_sub (Λ x : ℝ) :
    HasDerivAt (fun t ↦ Real.tanh (Λ * t) - t) (Λ / Real.cosh (Λ * x) ^ 2 - 1) x := by
  have h1 : HasDerivAt (fun t ↦ Λ * t) Λ x := by simpa using (hasDerivAt_id x).const_mul Λ
  have h2 := ((Real.hasDerivAt_tanh (Λ * x)).comp x h1).sub (hasDerivAt_id x)
  rwa [show 1 / Real.cosh (Λ * x) ^ 2 * Λ - 1 = Λ / Real.cosh (Λ * x) ^ 2 - 1 by ring] at h2

private lemma fixedPt_rolle_props {Λ c₀ : ℝ} (hΛ : 0 < Λ) (hc₀ : 0 < c₀)
    (hfix : Real.tanh (Λ * c₀) = c₀) :
    Λ / Real.cosh (Λ * c₀) ^ 2 < 1 ∧
      (∀ c ∈ Ioo 0 c₀, c < Real.tanh (Λ * c)) ∧ (∀ c, c₀ < c → Real.tanh (Λ * c) < c) := by
  have hanti : StrictAntiOn (fun t ↦ Λ / Real.cosh (Λ * t) ^ 2 - 1) (Ici 0) := by
    intro a ha b hb hab
    have hcosh := strictMonoOn_cosh_Ici (mul_nonneg hΛ.le ha) (mul_nonneg hΛ.le hb)
      (mul_lt_mul_of_pos_left hab hΛ)
    have hca := Real.cosh_pos (Λ * a)
    have hsq : Real.cosh (Λ * a) ^ 2 < Real.cosh (Λ * b) ^ 2 := sq_lt_sq.mpr
      (by rw [abs_of_pos hca, abs_of_pos (Real.cosh_pos _)]; exact hcosh)
    linarith [div_lt_div_of_pos_left hΛ (pow_pos hca 2) hsq]
  set g : ℝ → ℝ := fun t ↦ Real.tanh (Λ * t) - t
  have hg0 : g 0 = 0 := by simp [g]
  have hgc₀ : g c₀ = 0 := sub_eq_zero.mpr hfix
  obtain ⟨ξ, hξ, hξd⟩ := exists_hasDerivAt_eq_zero hc₀ (by fun_prop : ContinuousOn g (Icc 0 c₀))
    (hg0.trans hgc₀.symm) (fun x _ ↦ hasDerivAt_tanh_mul_sub Λ x)
  have hg_mono : StrictMonoOn g (Icc 0 ξ) :=
    strictMonoOn_of_deriv_pos (convex_Icc 0 ξ) (by fun_prop) fun x hx ↦ by
      rw [interior_Icc] at hx; rw [(hasDerivAt_tanh_mul_sub Λ x).deriv, ← hξd]
      exact hanti hx.1.le hξ.1.le hx.2
  have hg_anti : StrictAntiOn g (Ici ξ) :=
    strictAntiOn_of_deriv_neg (convex_Ici ξ) (by fun_prop) fun x hx ↦ by
      rw [interior_Ici] at hx; rw [(hasDerivAt_tanh_mul_sub Λ x).deriv, ← hξd]
      exact hanti hξ.1.le (hξ.1.trans hx).le hx
  have hc₀_d : Λ / Real.cosh (Λ * c₀) ^ 2 - 1 < 0 := hξd ▸ hanti hξ.1.le hc₀.le hξ.2
  refine ⟨by linarith, fun c hc ↦ (le_or_gt c ξ).elim
    (fun h ↦ by linarith [hg0, hg_mono ⟨le_rfl, hξ.1.le⟩ ⟨hc.1.le, h⟩ hc.1])
    (fun h ↦ by linarith [hgc₀, hg_anti h.le hξ.2.le hc.2]),
    fun c hc ↦ by linarith [hgc₀, hg_anti hξ.2.le (hξ.2.trans hc).le hc]⟩

/-- For `Λ ≤ 1`, `0` is the unique root of `tanh (Λ * c) = c` in `[0, 1)`. -/
theorem existsUnique_tanh_fixedPt_of_le_one {Λ : ℝ} (hΛ : Λ ≤ 1) :
    ∃! c, c ∈ Ico (0 : ℝ) 1 ∧ Real.tanh (Λ * c) = c := by
  refine ⟨0, ⟨⟨le_rfl, zero_lt_one⟩, by simp⟩, fun c ⟨⟨hc0, _⟩, hfix⟩ ↦ ?_⟩
  rcases eq_or_lt_of_le hc0 with rfl | hcpos
  · rfl
  · rcases le_or_gt Λ 0 with hΛ0 | hΛ0
    · linarith [show Real.tanh (Λ * c) ≤ 0 by
        simpa using Real.tanh_strictMono.monotone (mul_nonpos_of_nonpos_of_nonneg hΛ0 hcpos.le)]
    · linarith [tanh_lt_self_of_pos (mul_pos hΛ0 hcpos), show Λ * c ≤ c by nlinarith]

/-- For `1 < Λ`, `c ↦ tanh (Λ * c)` admits a unique fixed point in `(0, 1)`. -/
theorem existsUnique_tanh_fixedPt_of_one_lt {Λ : ℝ} (hΛ : 1 < Λ) :
    ∃! c, c ∈ Ioo (0 : ℝ) 1 ∧ Real.tanh (Λ * c) = c := by
  set g : ℝ → ℝ := fun t ↦ Real.tanh (Λ * t) - t
  have hg0 : HasDerivAt g (Λ - 1) 0 := by simpa [g] using hasDerivAt_tanh_mul_sub Λ 0
  have hsub : Ioi (0 : ℝ) ⊆ ({0} : Set ℝ)ᶜ := fun x hx h0 ↦ hx.ne' (mem_singleton_iff.mp h0)
  obtain ⟨δ, hδ_sl, hδ_m⟩ := (((tendsto_nhdsWithin_mono_left hsub hg0.tendsto_slope).eventually
    (lt_mem_nhds (by linarith : (0 : ℝ) < Λ - 1))).and (Ioo_mem_nhdsGT zero_lt_one)).exists
  have hδ_pos : 0 < g δ := by
    rwa [slope_def_field, show g 0 = 0 by simp [g], sub_zero, sub_zero,
      div_pos_iff_of_pos_right hδ_m.1] at hδ_sl
  have hg1 : g 1 < 0 := sub_neg.mpr (Real.tanh_lt_one _)
  obtain ⟨c₀, hc₀_m, hc₀_eq⟩ := intermediate_value_Icc' hδ_m.2.le
    (by fun_prop : ContinuousOn g (Icc δ 1)) ⟨hg1.le, hδ_pos.le⟩
  have hc₀_pos : 0 < c₀ := hδ_m.1.trans (lt_of_le_of_ne hc₀_m.1 fun h ↦ by linarith [h ▸ hc₀_eq])
  have hc₀_lt : c₀ < 1 := lt_of_le_of_ne hc₀_m.2 fun h ↦ by linarith [h ▸ hc₀_eq]
  have hfix : Real.tanh (Λ * c₀) = c₀ := sub_eq_zero.mp hc₀_eq
  refine ⟨c₀, ⟨⟨hc₀_pos, hc₀_lt⟩, hfix⟩, fun c ⟨⟨hc_pos, _⟩, hc_fix⟩ ↦ ?_⟩
  have hprops := fixedPt_rolle_props (zero_lt_one.trans hΛ) hc₀_pos hfix
  exact (lt_trichotomy c c₀).elim (fun h ↦ by linarith [hprops.2.1 c ⟨hc_pos, h⟩]) fun h ↦
    h.elim id fun h' ↦ by linarith [hprops.2.2 c h']

/-- Unique nonnegative fixed point `c₀(Λ) ∈ [0, 1)` of `c ↦ tanh (Λ * c)`. -/
noncomputable def tanhFixedPt (Λ : ℝ) : ℝ :=
  if h : 1 < Λ then (existsUnique_tanh_fixedPt_of_one_lt h).choose else 0

/-- For `Λ ≤ 1`, `tanhFixedPt Λ = 0`. -/
theorem tanhFixedPt_eq_zero {Λ : ℝ} (hΛ : Λ ≤ 1) : tanhFixedPt Λ = 0 := by
  simp [tanhFixedPt, not_lt.mpr hΛ]

/-- For `1 < Λ`, `tanhFixedPt Λ` lies strictly between `0` and `1`. -/
theorem tanhFixedPt_mem_Ioo {Λ : ℝ} (hΛ : 1 < Λ) : tanhFixedPt Λ ∈ Ioo (0 : ℝ) 1 := by
  simpa only [tanhFixedPt, hΛ, ↓reduceDIte] using
    (existsUnique_tanh_fixedPt_of_one_lt hΛ).choose_spec.1.1

/-- `tanhFixedPt Λ` is a fixed point of `c ↦ tanh (Λ * c)` for every real `Λ`. -/
@[simp]
theorem tanhFixedPt_eq_tanh (Λ : ℝ) : Real.tanh (Λ * tanhFixedPt Λ) = tanhFixedPt Λ := by
  by_cases h : 1 < Λ
  · simpa only [tanhFixedPt, h, ↓reduceDIte] using
      (existsUnique_tanh_fixedPt_of_one_lt h).choose_spec.1.2
  · simp [tanhFixedPt_eq_zero (not_lt.mp h)]

/-- `tanhFixedPt Λ` is always nonnegative. -/
theorem tanhFixedPt_nonneg (Λ : ℝ) : 0 ≤ tanhFixedPt Λ := by
  by_cases h : 1 < Λ
  · exact (tanhFixedPt_mem_Ioo h).1.le
  · simp [tanhFixedPt_eq_zero (not_lt.mp h)]

/-- `tanhFixedPt Λ` is always strictly less than `1`. -/
theorem tanhFixedPt_lt_one (Λ : ℝ) : tanhFixedPt Λ < 1 := by
  by_cases h : 1 < Λ
  · exact (tanhFixedPt_mem_Ioo h).2
  · simp [tanhFixedPt_eq_zero (not_lt.mp h)]

/-- For `1 < Λ` and `0 < c < tanhFixedPt Λ`, `c < tanh (Λ * c)`. -/
theorem lt_tanh_mul_of_lt_tanhFixedPt {Λ c : ℝ} (hΛ : 1 < Λ) (hc₀ : 0 < c)
    (hc : c < tanhFixedPt Λ) : c < Real.tanh (Λ * c) :=
  (fixedPt_rolle_props (zero_lt_one.trans hΛ) (tanhFixedPt_mem_Ioo hΛ).1
    (tanhFixedPt_eq_tanh Λ)).2.1 c ⟨hc₀, hc⟩

/-- For `0 < Λ` and `tanhFixedPt Λ < c`, `tanh (Λ * c) < c`. -/
theorem tanh_mul_lt_of_tanhFixedPt_lt {Λ c : ℝ} (hΛ : 0 < Λ) (hc : tanhFixedPt Λ < c) :
    Real.tanh (Λ * c) < c := by
  by_cases h1 : 1 < Λ
  · exact (fixedPt_rolle_props hΛ (tanhFixedPt_mem_Ioo h1).1 (tanhFixedPt_eq_tanh Λ)).2.2 c hc
  · rw [tanhFixedPt_eq_zero (not_lt.mp h1)] at hc
    linarith [tanh_lt_self_of_pos (mul_pos hΛ hc), show Λ * c ≤ c by nlinarith [not_lt.mp h1]]

/-- At the positive fixed point `tanhFixedPt Λ` (`1 < Λ`), `Λ / cosh(Λ c₀)² < 1`. -/
theorem div_cosh_sq_tanhFixedPt_lt_one {Λ : ℝ} (hΛ : 1 < Λ) :
    Λ / Real.cosh (Λ * tanhFixedPt Λ) ^ 2 < 1 :=
  (fixedPt_rolle_props (zero_lt_one.trans hΛ) (tanhFixedPt_mem_Ioo hΛ).1
    (tanhFixedPt_eq_tanh Λ)).1

/-- Characterization of `c < tanhFixedPt Λ` for `1 < Λ` and `0 < c`. -/
theorem lt_tanhFixedPt_iff {Λ c : ℝ} (hΛ : 1 < Λ) (hc : 0 < c) :
    c < tanhFixedPt Λ ↔ c < Real.tanh (Λ * c) := by
  refine ⟨lt_tanh_mul_of_lt_tanhFixedPt hΛ hc, fun h ↦ ?_⟩
  by_contra hle
  exact (eq_or_lt_of_le (not_lt.mp hle)).elim (fun heq ↦ h.ne' (heq ▸ tanhFixedPt_eq_tanh Λ))
    fun hgt ↦ not_lt_of_gt h (tanh_mul_lt_of_tanhFixedPt_lt (zero_lt_one.trans hΛ) hgt)

/-- `tanhFixedPt` is strictly increasing on `(1, ∞)`. -/
theorem tanhFixedPt_strictMono : StrictMonoOn tanhFixedPt (Ioi 1) := fun a ha b hb hab ↦ by
  have hca := tanhFixedPt_mem_Ioo ha
  exact (lt_tanhFixedPt_iff hb hca.1).mpr ((tanhFixedPt_eq_tanh a).symm.trans_lt
    (Real.tanh_strictMono (mul_lt_mul_of_pos_right hab hca.1)))

/-- `tanhFixedPt` is monotone across all of `ℝ`. -/
theorem tanhFixedPt_mono : Monotone tanhFixedPt := fun a b hab ↦ by
  by_cases hb : 1 < b
  · by_cases ha : 1 < a
    · exact (eq_or_lt_of_le hab).elim (fun h ↦ h ▸ le_rfl) fun h ↦
        (tanhFixedPt_strictMono ha hb h).le
    · rw [tanhFixedPt_eq_zero (not_lt.mp ha)]; exact tanhFixedPt_nonneg b
  · rw [tanhFixedPt_eq_zero (not_lt.mp hb), tanhFixedPt_eq_zero (hab.trans (not_lt.mp hb))]

/-- For every `0 < Λ` and `x₀ ∈ (0, 1]`, iterating `x ↦ tanh (Λ * x)` converges to
`tanhFixedPt Λ`. -/
theorem tendsto_iterate_tanh_mul_tanhFixedPt {Λ x₀ : ℝ} (hΛ : 0 < Λ) (hx₀ : x₀ ∈ Ioc 0 1) :
    Tendsto (fun n ↦ (fun x ↦ Real.tanh (Λ * x))^[n] x₀) atTop (𝓝 (tanhFixedPt Λ)) := by
  set f : ℝ → ℝ := fun x ↦ Real.tanh (Λ * x)
  have hf_cont : Continuous f := by fun_prop
  have hf_mono : StrictMono f := fun a b hab ↦ Real.tanh_strictMono (mul_lt_mul_of_pos_left hab hΛ)
  have hf_fix : f (tanhFixedPt Λ) = tanhFixedPt Λ := tanhFixedPt_eq_tanh Λ
  have hfp_lim {L : ℝ} (hlim : Tendsto (fun n ↦ f^[n] x₀) atTop (𝓝 L)) : f L = L :=
    tendsto_nhds_unique ((hf_cont.tendsto L).comp hlim)
      (by simpa only [Function.comp_def, ← Function.iterate_succ_apply' f] using
        (tendsto_add_atTop_iff_nat 1).mpr hlim)
  rcases lt_trichotomy x₀ (tanhFixedPt Λ) with hlt | rfl | hgt
  · have h1 : 1 < Λ := by by_contra hle; linarith [tanhFixedPt_eq_zero (not_lt.mp hle), hx₀.1]
    have hbd : ∀ n, x₀ ≤ f^[n] x₀ ∧ f^[n] x₀ < tanhFixedPt Λ ∧ f^[n] x₀ ≤ f^[n + 1] x₀ := by
      intro n; induction n with
      | zero => exact ⟨le_rfl, hlt, (lt_tanh_mul_of_lt_tanhFixedPt h1 hx₀.1 hlt).le⟩
      | succ n ih =>
        have hfn1_lt : f^[n + 1] x₀ < tanhFixedPt Λ := by
          rw [Function.iterate_succ_apply', ← hf_fix]; exact hf_mono ih.2.1
        refine ⟨ih.1.trans ih.2.2, hfn1_lt, ?_⟩; rw [Function.iterate_succ_apply' f (n + 1)]
        exact (lt_tanh_mul_of_lt_tanhFixedPt h1 ((hx₀.1.trans_le ih.1).trans_le ih.2.2) hfn1_lt).le
    have hbdd : BddAbove (range fun n ↦ f^[n] x₀) :=
      ⟨tanhFixedPt Λ, forall_mem_range.mpr fun n ↦ (hbd n).2.1.le⟩
    have hlim := tendsto_atTop_ciSup (monotone_nat_of_le_succ fun n ↦ (hbd n).2.2) hbdd
    exact (existsUnique_tanh_fixedPt_of_one_lt h1).unique
      ⟨⟨hx₀.1.trans_le (le_ciSup hbdd 0),
        (ciSup_le fun n ↦ (hbd n).2.1.le).trans_lt (tanhFixedPt_lt_one Λ)⟩, hfp_lim hlim⟩
      ⟨tanhFixedPt_mem_Ioo h1, hf_fix⟩ ▸ hlim
  · rw [show (fun n ↦ f^[n] (tanhFixedPt Λ)) = fun _ ↦ tanhFixedPt Λ from
      funext fun n ↦ Function.iterate_fixed hf_fix n]; exact tendsto_const_nhds
  · have hbd : ∀ n, tanhFixedPt Λ < f^[n] x₀ ∧ f^[n + 1] x₀ ≤ f^[n] x₀ := by
      intro n; induction n with
      | zero => exact ⟨hgt, (tanh_mul_lt_of_tanhFixedPt_lt hΛ hgt).le⟩
      | succ n ih =>
        have hgt' : tanhFixedPt Λ < f^[n + 1] x₀ := by
          rw [Function.iterate_succ_apply', ← hf_fix]; exact hf_mono ih.1
        refine ⟨hgt', ?_⟩; rw [Function.iterate_succ_apply' f (n + 1)]
        exact (tanh_mul_lt_of_tanhFixedPt_lt hΛ hgt').le
    have hbdd : BddBelow (range fun n ↦ f^[n] x₀) :=
      ⟨tanhFixedPt Λ, forall_mem_range.mpr fun n ↦ (hbd n).1.le⟩
    set L := ⨅ n, f^[n] x₀
    have hlim := tendsto_atTop_ciInf (antitone_nat_of_succ_le fun n ↦ (hbd n).2) hbdd
    have hL_ge : tanhFixedPt Λ ≤ L := le_ciInf fun n ↦ (hbd n).1.le
    have hL_lt : L < 1 := (ciInf_le hbdd 1).trans_lt (Real.tanh_lt_one _)
    have hL_eq : L = tanhFixedPt Λ := by
      by_cases h1 : 1 < Λ
      · exact (existsUnique_tanh_fixedPt_of_one_lt h1).unique
          ⟨⟨(tanhFixedPt_mem_Ioo h1).1.trans_le hL_ge, hL_lt⟩, hfp_lim hlim⟩
          ⟨tanhFixedPt_mem_Ioo h1, hf_fix⟩
      · have h0 := tanhFixedPt_eq_zero (not_lt.mp h1)
        exact ((existsUnique_tanh_fixedPt_of_le_one (not_lt.mp h1)).unique
          ⟨⟨h0 ▸ hL_ge, hL_lt⟩, hfp_lim hlim⟩ ⟨⟨le_rfl, zero_lt_one⟩, by simp⟩).trans h0.symm
    rwa [← hL_eq]

private lemma eight_thirds_le_exp_one : (8 / 3 : ℝ) ≤ Real.exp 1 := by
  have h := Real.sum_le_exp_of_nonneg (zero_le_one' ℝ) 4
  norm_num [Finset.sum_range_succ, Nat.factorial] at h; linarith

private lemma tanh_gt_of_exp_two_mul_gt {x a : ℝ}
    (hexp : (1 + a) / (1 - a) < Real.exp (2 * x)) (ha1 : a < 1) : a < Real.tanh x := by
  rw [exp_two_mul_eq_one_add_tanh_div,
    div_lt_div_iff₀ (sub_pos.mpr ha1) (sub_pos.mpr (Real.tanh_lt_one x))] at hexp; linarith

/-- For `3 * √2 / 2 ≤ Λ`, the fixed point satisfies `24 / 25 < tanhFixedPt Λ`. -/
theorem tanhFixedPt_gt_of_ge_Lmin {Λ : ℝ} (hΛ : 3 * Real.sqrt 2 / 2 ≤ Λ) :
    24 / 25 < tanhFixedPt Λ := by
  have hsqrt : (141 / 100 : ℝ) < Real.sqrt 2 := by rw [Real.lt_sqrt (by positivity)]; norm_num
  suffices h0 : 24 / 25 < tanhFixedPt (3 * Real.sqrt 2 / 2) from h0.trans_le (tanhFixedPt_mono hΛ)
  rw [lt_tanhFixedPt_iff (by linarith) (by positivity)]
  refine (tanh_gt_of_exp_two_mul_gt (x := 2) ?_ (by norm_num)).trans
    (Real.tanh_strictMono (by linarith))
  have h4 : Real.exp (2 * 2) = Real.exp 1 ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
  linarith [h4 ▸ pow_le_pow_left₀ (by positivity) eight_thirds_le_exp_one 4,
    show (49 : ℝ) < (8 / 3 : ℝ) ^ 4 by norm_num]

/-- For `5 ≤ Λ`, the fixed point satisfies `999 / 1000 < tanhFixedPt Λ`. -/
theorem tanhFixedPt_gt_of_five_le {Λ : ℝ} (hΛ : 5 ≤ Λ) : 999 / 1000 < tanhFixedPt Λ := by
  suffices h5 : 999 / 1000 < tanhFixedPt 5 from h5.trans_le (tanhFixedPt_mono hΛ)
  rw [lt_tanhFixedPt_iff (by norm_num) (by positivity)]
  refine (tanh_gt_of_exp_two_mul_gt (x := 9 / 2) ?_ (by norm_num)).trans
    (Real.tanh_strictMono (by norm_num))
  have h9 : Real.exp (2 * (9 / 2)) = Real.exp 1 ^ 9 := by rw [← Real.exp_nat_mul]; norm_num
  linarith [h9 ▸ pow_le_pow_left₀ (by positivity) eight_thirds_le_exp_one 9,
    show (1999 : ℝ) < (8 / 3 : ℝ) ^ 9 by norm_num]

/-! ### Monotonicity, endpoint limits, and unique root of `transRhs Λ c = ζ` -/

/-- Transformed representation of `transRhs Λ (tanh (Λ * X))` via the `tanh` subtraction formula. -/
theorem transRhs_tanh_mul {Λ X : ℝ} (hΛ : 0 < Λ) (hX : tanhFixedPt Λ < X) :
    transRhs Λ (Real.tanh (Λ * X)) =
      Real.tanh (Λ * X) / Real.tanh (Λ * (X - Real.tanh (Λ * X))) := by
  have _hpos : 0 < Λ * X := mul_pos hΛ ((tanhFixedPt_nonneg Λ).trans_lt hX)
  have hsub (a b : ℝ) :
      Real.tanh (a - b) = (Real.tanh a - Real.tanh b) / (1 - Real.tanh a * Real.tanh b) := by
    rw [sub_eq_add_neg, Real.tanh_add, Real.tanh_neg]; ring
  rw [mul_sub, hsub, transRhs_def, div_div_eq_mul_div, mul_div_assoc]

/-- Strict antitonicity of `transRhs Λ` on `(tanhFixedPt Λ, 1]` for `0 < Λ`. -/
theorem transRhs_strictAntiOn {Λ : ℝ} (hΛ : 0 < Λ) :
    StrictAntiOn (transRhs Λ) (Ioc (tanhFixedPt Λ) 1) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioc _ _)
    (ContinuousOn.div (by fun_prop) (by fun_prop) fun c hc ↦
      sub_ne_zero.mpr (tanh_mul_lt_of_tanhFixedPt_lt hΛ hc.1).ne') fun c hc ↦ ?_
  rw [interior_Ioc] at hc
  have hc₀ : 0 < c := (tanhFixedPt_nonneg Λ).trans_lt hc.1
  have ht_lt : Real.tanh (Λ * c) < c := tanh_mul_lt_of_tanhFixedPt_lt hΛ hc.1
  have ht_pos : 0 < Real.tanh (Λ * c) := by simpa using Real.tanh_strictMono (mul_pos hΛ hc₀)
  set t := Real.tanh (Λ * c)
  have hd_t : HasDerivAt (fun x ↦ Real.tanh (Λ * x)) (Λ * (1 - t ^ 2)) c := by
    have h1 : HasDerivAt (fun x ↦ Λ * x) Λ c := by simpa using (hasDerivAt_id c).const_mul Λ
    have h2 := (Real.hasDerivAt_tanh (Λ * c)).comp c h1
    rwa [← Real.one_sub_tanh_sq, mul_comm] at h2
  have hd_num := (hasDerivAt_id c).mul ((hasDerivAt_const c 1).sub ((hasDerivAt_id c).mul hd_t))
  have hden_pos : 0 < c - t := sub_pos.mpr ht_lt
  have hd_quot : HasDerivAt (transRhs Λ)
      (((1 * (1 - c * t) + c * (0 - (1 * t + c * (Λ * (1 - t ^ 2))))) * (c - t) -
        c * (1 - c * t) * (1 - Λ * (1 - t ^ 2))) / (c - t) ^ 2) c :=
    hd_num.div ((hasDerivAt_id c).sub hd_t) hden_pos.ne'
  rw [hd_quot.deriv]; refine div_neg_of_neg_of_pos ?_ (pow_pos hden_pos 2)
  rw [show (1 * (1 - c * t) + c * (0 - (1 * t + c * (Λ * (1 - t ^ 2))))) * (c - t) -
      c * (1 - c * t) * (1 - Λ * (1 - t ^ 2)) =
      -(t - Λ * c * (1 - t ^ 2)) * (1 - c ^ 2) - 2 * c * t * (c - t) by ring]
  have hsinh_id : Real.sinh (2 * (Λ * c)) / (2 * Real.cosh (Λ * c) ^ 2) = Real.tanh (Λ * c) := by
    have hcs : Real.cosh (Λ * c) ≠ 0 := (Real.cosh_pos _).ne'
    rw [Real.sinh_two_mul, Real.tanh_eq_sinh_div_cosh]; field_simp
  have hprod : Λ * c * (1 - t ^ 2) < t := by
    change Λ * c * (1 - Real.tanh (Λ * c) ^ 2) < Real.tanh (Λ * c)
    rw [Real.one_sub_tanh_sq, mul_one_div, ← hsinh_id]
    calc Λ * c / Real.cosh (Λ * c) ^ 2 = 2 * (Λ * c) / (2 * Real.cosh (Λ * c) ^ 2) := by ring
      _ < Real.sinh (2 * (Λ * c)) / (2 * Real.cosh (Λ * c) ^ 2) :=
          div_lt_div_of_pos_right (lt_sinh_of_pos (by positivity)) (by positivity)
  linarith [mul_pos (sub_pos.mpr hprod) (by nlinarith [hc.2] : 0 < 1 - c ^ 2),
    show 0 < 2 * c * t * (c - t) by positivity]

/-- For `0 < Λ` and `c ∈ (tanhFixedPt Λ, 1)`, `1 < transRhs Λ c`. -/
theorem one_lt_transRhs {Λ c : ℝ} (hΛ : 0 < Λ) (hc : c ∈ Ioo (tanhFixedPt Λ) 1) :
    1 < transRhs Λ c :=
  transRhs_one Λ ▸ transRhs_strictAntiOn hΛ ⟨hc.1, hc.2.le⟩ ⟨tanhFixedPt_lt_one Λ, le_rfl⟩ hc.2

/-- As `c → (tanhFixedPt Λ)⁺` for `1 < Λ`, `transRhs Λ c → +∞`. -/
theorem tendsto_transRhs_nhdsGT_tanhFixedPt {Λ : ℝ} (hΛ : 1 < Λ) :
    Tendsto (transRhs Λ) (𝓝[>] (tanhFixedPt Λ)) atTop := by
  set c₀ := tanhFixedPt Λ; have hc₀ := tanhFixedPt_mem_Ioo hΛ
  have hnum_lim : Tendsto (fun c ↦ c * (1 - c * Real.tanh (Λ * c))) (𝓝[>] c₀)
      (𝓝 (c₀ * (1 - c₀ ^ 2))) := by
    have hcont : Continuous (fun c ↦ c * (1 - c * Real.tanh (Λ * c))) := by fun_prop
    convert (hcont.tendsto c₀).mono_left nhdsWithin_le_nhds using 2; rw [tanhFixedPt_eq_tanh, sq]
  have hden_lim : Tendsto (fun c ↦ c - Real.tanh (Λ * c)) (𝓝[>] c₀) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨by
      have hcont : Continuous (fun c ↦ c - Real.tanh (Λ * c)) := by fun_prop
      convert (hcont.tendsto c₀).mono_left nhdsWithin_le_nhds using 1
      simp [c₀, tanhFixedPt_eq_tanh], by
      filter_upwards [self_mem_nhdsWithin] with c hc
      exact sub_pos.mpr (tanh_mul_lt_of_tanhFixedPt_lt (zero_lt_one.trans hΛ) hc)⟩
  exact Tendsto.pos_mul_atTop (by nlinarith [hc₀.1, hc₀.2]) hnum_lim
    (tendsto_inv_nhdsGT_zero.comp hden_lim)

private lemma tendsto_tanh_div_self_nhdsGT_zero :
    Tendsto (fun x : ℝ ↦ Real.tanh x / x) (𝓝[>] 0) (𝓝 1) := by
  have hd : HasDerivAt Real.tanh 1 0 := by simpa using Real.hasDerivAt_tanh 0
  have hsub : Ioi (0 : ℝ) ⊆ ({0} : Set ℝ)ᶜ := fun x hx h0 ↦ hx.ne' (mem_singleton_iff.mp h0)
  refine (tendsto_nhdsWithin_mono_left hsub hd.tendsto_slope).congr fun x ↦ ?_
  rw [slope_def_field, Real.tanh_zero, sub_zero, sub_zero]

/-- For `0 < Λ < 1`, `transRhs Λ c → (1 - Λ)⁻¹` as `c → 0⁺`. -/
theorem tendsto_transRhs_nhdsGT_zero_of_lt_one {Λ : ℝ} (hΛ₀ : 0 < Λ) (hΛ₁ : Λ < 1) :
    Tendsto (transRhs Λ) (𝓝[>] 0) (𝓝 (1 / (1 - Λ))) := by
  have hmul : Tendsto (fun c : ℝ ↦ Λ * c) (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨by
      have hc : Continuous (fun c : ℝ ↦ Λ * c) := by fun_prop
      simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds, by
      filter_upwards [self_mem_nhdsWithin] with c (hc : 0 < c) using mul_pos hΛ₀ hc⟩
  have htd : Tendsto (fun c : ℝ ↦ Real.tanh (Λ * c) / c) (𝓝[>] 0) (𝓝 Λ) := by
    have h2 : Tendsto (fun c : ℝ ↦ Λ * (Real.tanh (Λ * c) / (Λ * c))) (𝓝[>] 0) (𝓝 (Λ * 1)) :=
      tendsto_const_nhds.mul (tendsto_tanh_div_self_nhdsGT_zero.comp hmul)
    rw [mul_one] at h2; refine h2.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with c (hc : 0 < c)
    have hne : Λ ≠ 0 := hΛ₀.ne'; have hcne : c ≠ 0 := hc.ne'; field_simp
  have hnum : Tendsto (fun c : ℝ ↦ 1 - c * Real.tanh (Λ * c)) (𝓝[>] 0) (𝓝 1) := by
    have hc : Continuous (fun c : ℝ ↦ 1 - c * Real.tanh (Λ * c)) := by fun_prop
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have hquot : Tendsto (fun c ↦ (1 - c * Real.tanh (Λ * c)) / (1 - Real.tanh (Λ * c) / c))
      (𝓝[>] 0) (𝓝 (1 / (1 - Λ))) :=
    hnum.div ((tendsto_const_nhds (x := (1 : ℝ))).sub htd) (sub_ne_zero.mpr hΛ₁.ne')
  refine hquot.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with c (hc : 0 < c)
  have hcne : c ≠ 0 := hc.ne'
  have hct : c - Real.tanh (Λ * c) ≠ 0 := sub_ne_zero.mpr
    (by linarith [tanh_lt_self_of_pos (mul_pos hΛ₀ hc), show Λ * c < c by nlinarith])
  have hden_ne : 1 - Real.tanh (Λ * c) / c ≠ 0 := fun h0 ↦ by
    have heq := (div_eq_iff hcne).mp (sub_eq_zero.mp h0).symm
    exact hct (sub_eq_zero.mpr (by linarith))
  rw [transRhs_def, div_eq_div_iff hden_ne hct]; field_simp

/-- At the critical parameter `Λ = 1`, `transRhs 1 c → +∞` as `c → 0⁺`. -/
theorem tendsto_transRhs_one_nhdsGT_zero : Tendsto (transRhs 1) (𝓝[>] 0) atTop := by
  have hden : Tendsto (fun c : ℝ ↦ 1 - Real.tanh c / c) (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_tanh_div_self_nhdsGT_zero, by
      filter_upwards [self_mem_nhdsWithin] with c (hc : 0 < c)
      change 0 < 1 - Real.tanh c / c; rw [sub_pos, div_lt_one hc]; exact tanh_lt_self_of_pos hc⟩
  have hnum : Tendsto (fun c : ℝ ↦ 1 - c * Real.tanh c) (𝓝[>] 0) (𝓝 1) := by
    have hc : Continuous (fun c : ℝ ↦ 1 - c * Real.tanh c) := by fun_prop
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  refine (Tendsto.pos_mul_atTop zero_lt_one hnum (tendsto_inv_nhdsGT_zero.comp hden)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with c (hc : 0 < c)
  have hcne : c ≠ 0 := hc.ne'
  have hct : c - Real.tanh c ≠ 0 := sub_ne_zero.mpr (tanh_lt_self_of_pos hc).ne'
  have hden_ne : 1 - Real.tanh c / c ≠ 0 := fun h0 ↦ by
    have heq := (div_eq_iff hcne).mp (sub_eq_zero.mp h0).symm
    exact hct (sub_eq_zero.mpr (by linarith))
  dsimp only [Function.comp_apply]
  rw [transRhs_def, one_mul, ← div_eq_mul_inv, div_eq_div_iff hden_ne hct]; field_simp

private lemma existsUnique_transSol_of_eventually_gt {Λ ζ : ℝ} (hΛ : 0 < Λ) (hζ : 1 < ζ)
    (hev : ∀ᶠ c in 𝓝[>] (tanhFixedPt Λ), ζ < transRhs Λ c) :
    ∃! c, c ∈ Ioo (tanhFixedPt Λ) 1 ∧ transRhs Λ c = ζ := by
  obtain ⟨a, ha_gt, ha_mem⟩ := (hev.and (Ioo_mem_nhdsGT (tanhFixedPt_lt_one Λ))).exists
  have hcont : ContinuousOn (transRhs Λ) (Icc a 1) :=
    ContinuousOn.div (by fun_prop) (by fun_prop) fun _ hc ↦
      sub_ne_zero.mpr (tanh_mul_lt_of_tanhFixedPt_lt hΛ (ha_mem.1.trans_le hc.1)).ne'
  obtain ⟨c, hc_mem, hc_eq⟩ := intermediate_value_Icc' ha_mem.2.le hcont
    ⟨by rw [transRhs_one]; exact hζ.le, ha_gt.le⟩
  have hc_gt : a < c := lt_of_le_of_ne hc_mem.1 fun h ↦ ha_gt.ne' (h ▸ hc_eq)
  have hc_lt : c < 1 := lt_of_le_of_ne hc_mem.2 fun h ↦ hζ.ne (by rwa [h, transRhs_one] at hc_eq)
  exact ⟨c, ⟨⟨ha_mem.1.trans hc_gt, hc_lt⟩, hc_eq⟩, fun c' ⟨hc'_Ioo, hc'_eq⟩ ↦
    (transRhs_strictAntiOn hΛ).injOn ⟨hc'_Ioo.1, hc'_Ioo.2.le⟩
      ⟨ha_mem.1.trans hc_gt, hc_lt.le⟩ (hc'_eq.trans hc_eq.symm)⟩

/-- Unique solvability of `transRhs Λ c = ζ` on `(tanhFixedPt Λ, 1)` when `1 < Λ` and `1 < ζ`. -/
theorem existsUnique_transSol_of_one_lt {Λ ζ : ℝ} (hΛ : 1 < Λ) (hζ : 1 < ζ) :
    ∃! c, c ∈ Ioo (tanhFixedPt Λ) 1 ∧ transRhs Λ c = ζ :=
  existsUnique_transSol_of_eventually_gt (zero_lt_one.trans hΛ) hζ
    ((tendsto_transRhs_nhdsGT_tanhFixedPt hΛ).eventually (Ioi_mem_atTop ζ))

/-- Unique solvability of `transRhs Λ c = ζ` on `(0, 1)` when `0 < Λ ≤ 1`, `1 < ζ`, and
`ζ < (1 - Λ)⁻¹` if `Λ < 1`. -/
theorem existsUnique_transSol_of_le_one {Λ ζ : ℝ} (hΛ₀ : 0 < Λ) (hΛ₁ : Λ ≤ 1) (hζ : 1 < ζ)
    (hζ_ub : Λ < 1 → ζ < (1 - Λ)⁻¹) :
    ∃! c, c ∈ Ioo (0 : ℝ) 1 ∧ transRhs Λ c = ζ := by
  have hev : ∀ᶠ c in 𝓝[>] (0 : ℝ), ζ < transRhs Λ c := by
    rcases eq_or_lt_of_le hΛ₁ with rfl | hlt
    · exact tendsto_transRhs_one_nhdsGT_zero.eventually (Ioi_mem_atTop ζ)
    · have hlim := tendsto_transRhs_nhdsGT_zero_of_lt_one hΛ₀ hlt
      rw [one_div] at hlim; exact hlim.eventually (lt_mem_nhds (hζ_ub hlt))
  simpa only [tanhFixedPt_eq_zero hΛ₁] using
    existsUnique_transSol_of_eventually_gt hΛ₀ hζ (by simpa [tanhFixedPt_eq_zero hΛ₁] using hev)

/-- Unified unique solvability of `transRhs Λ c = ζ` on `(tanhFixedPt Λ, 1)`. -/
theorem existsUnique_transSol {Λ ζ : ℝ} (hΛ : 0 < Λ) (hζ : 1 < ζ)
    (hζ_ub : Λ < 1 → ζ < (1 - Λ)⁻¹) :
    ∃! c, c ∈ Ioo (tanhFixedPt Λ) 1 ∧ transRhs Λ c = ζ := by
  by_cases h1 : 1 < Λ
  · exact existsUnique_transSol_of_one_lt h1 hζ
  · rw [tanhFixedPt_eq_zero (not_lt.mp h1)]
    exact existsUnique_transSol_of_le_one hΛ (not_lt.mp h1) hζ hζ_ub

/-- Unique solution `c(ζ, Λ) ∈ (tanhFixedPt Λ, 1)` of `transRhs Λ c = ζ` under the solvability
conditions, and `0` otherwise. -/
noncomputable def transSol (ζ Λ : ℝ) : ℝ :=
  if h : 0 < Λ ∧ 1 < ζ ∧ (Λ < 1 → ζ < (1 - Λ)⁻¹) then
    (existsUnique_transSol h.1 h.2.1 h.2.2).choose
  else 0

/-- `transSol ζ Λ` lies in `(tanhFixedPt Λ, 1)` under the solvability hypotheses. -/
theorem transSol_mem_Ioo {ζ Λ : ℝ} (hΛ : 0 < Λ) (hζ : 1 < ζ)
    (hζ_ub : Λ < 1 → ζ < (1 - Λ)⁻¹) : transSol ζ Λ ∈ Ioo (tanhFixedPt Λ) 1 := by
  have h : 0 < Λ ∧ 1 < ζ ∧ (Λ < 1 → ζ < (1 - Λ)⁻¹) := ⟨hΛ, hζ, hζ_ub⟩
  simpa only [transSol, dite_eq_left_of_eq_true (eq_true h)] using
    (existsUnique_transSol hΛ hζ hζ_ub).choose_spec.1.1

/-- `transSol ζ Λ` solves `transRhs Λ (transSol ζ Λ) = ζ`. -/
theorem transSol_spec {ζ Λ : ℝ} (hΛ : 0 < Λ) (hζ : 1 < ζ)
    (hζ_ub : Λ < 1 → ζ < (1 - Λ)⁻¹) : transRhs Λ (transSol ζ Λ) = ζ := by
  have h : 0 < Λ ∧ 1 < ζ ∧ (Λ < 1 → ζ < (1 - Λ)⁻¹) := ⟨hΛ, hζ, hζ_ub⟩
  simpa only [transSol, dite_eq_left_of_eq_true (eq_true h)] using
    (existsUnique_transSol hΛ hζ hζ_ub).choose_spec.1.2

/-- Uniqueness of `transSol ζ Λ` in `(tanhFixedPt Λ, 1)`. -/
theorem transSol_unique {ζ Λ c : ℝ} (hΛ : 0 < Λ) (hζ : 1 < ζ)
    (hζ_ub : Λ < 1 → ζ < (1 - Λ)⁻¹) (hc : c ∈ Ioo (tanhFixedPt Λ) 1) (heq : transRhs Λ c = ζ) :
    c = transSol ζ Λ := by
  have h : 0 < Λ ∧ 1 < ζ ∧ (Λ < 1 → ζ < (1 - Λ)⁻¹) := ⟨hΛ, hζ, hζ_ub⟩
  simpa only [transSol, dite_eq_left_of_eq_true (eq_true h)] using
    (existsUnique_transSol hΛ hζ hζ_ub).choose_spec.2 c ⟨hc, heq⟩

private lemma transSol_le_of_le_transRhs {ζ Λ c : ℝ} (hΛ : 0 < Λ) (hζ : 1 < ζ)
    (hζ_ub : Λ < 1 → ζ < (1 - Λ)⁻¹) (hc : c ∈ Ioo (tanhFixedPt Λ) 1) (hle : ζ ≤ transRhs Λ c) :
    c ≤ transSol ζ Λ := by
  have hsol := transSol_mem_Ioo hΛ hζ hζ_ub; rw [← transSol_spec hΛ hζ hζ_ub] at hle
  exact (transRhs_strictAntiOn hΛ).le_iff_ge ⟨hsol.1, hsol.2.le⟩ ⟨hc.1, hc.2.le⟩ |>.mp hle

private lemma le_transSol_of_transRhs_le {ζ Λ c : ℝ} (hΛ : 0 < Λ) (hζ : 1 < ζ)
    (hζ_ub : Λ < 1 → ζ < (1 - Λ)⁻¹) (hc : c ∈ Ioo (tanhFixedPt Λ) 1) (hle : transRhs Λ c ≤ ζ) :
    transSol ζ Λ ≤ c := by
  have hsol := transSol_mem_Ioo hΛ hζ hζ_ub; rw [← transSol_spec hΛ hζ hζ_ub] at hle
  exact (transRhs_strictAntiOn hΛ).le_iff_ge ⟨hc.1, hc.2.le⟩ ⟨hsol.1, hsol.2.le⟩ |>.mp hle

/-! ### General hyperbolic bounds for `1 < Λ` -/

/-- Explicit lower bound `c_-(ζ, Λ) = tanh (Λ c₀(Λ) + artanh (c₀(Λ) / ζ))` for `transSol ζ Λ`. -/
@[expose] noncomputable def transSolLower (ζ Λ : ℝ) : ℝ :=
  Real.tanh (Λ * tanhFixedPt Λ + Real.artanh (tanhFixedPt Λ / ζ))

/-- Explicit upper bound `c_+(ζ, Λ) = tanh (Λ c₀(Λ) + artanh(ζ⁻¹) / (1 - Λ / cosh(Λ c₀(Λ))²))`
for `transSol ζ Λ`. -/
@[expose] noncomputable def transSolUpper (ζ Λ : ℝ) : ℝ :=
  Real.tanh (Λ * tanhFixedPt Λ + Real.artanh ζ⁻¹ / (1 - Λ / Real.cosh (Λ * tanhFixedPt Λ) ^ 2))

/-- Definitional unfolding of `transSolLower`. -/
theorem transSolLower_def (ζ Λ : ℝ) :
    transSolLower ζ Λ = Real.tanh (Λ * tanhFixedPt Λ + Real.artanh (tanhFixedPt Λ / ζ)) := rfl

/-- Definitional unfolding of `transSolUpper`. -/
theorem transSolUpper_def (ζ Λ : ℝ) :
    transSolUpper ζ Λ = Real.tanh (Λ * tanhFixedPt Λ +
      Real.artanh ζ⁻¹ / (1 - Λ / Real.cosh (Λ * tanhFixedPt Λ) ^ 2)) := rfl

/-- For `1 < Λ` and `1 < ζ`, `transSolLower ζ Λ` lies in `(tanhFixedPt Λ, 1)`. -/
theorem transSolLower_mem_Ioo {ζ Λ : ℝ} (hΛ : 1 < Λ) (hζ : 1 < ζ) :
    transSolLower ζ Λ ∈ Ioo (tanhFixedPt Λ) 1 := by
  have hc₀ := tanhFixedPt_mem_Ioo hΛ
  have harg : tanhFixedPt Λ / ζ ∈ Ioo (0 : ℝ) 1 :=
    ⟨div_pos hc₀.1 (zero_lt_one.trans hζ), (div_lt_one (zero_lt_one.trans hζ)).mpr (hc₀.2.trans hζ)⟩
  exact ⟨(tanhFixedPt_eq_tanh Λ).symm.trans_lt
    (Real.tanh_strictMono (lt_add_of_pos_right _ (Real.artanh_pos harg))), Real.tanh_lt_one _⟩

/-- For `1 < Λ` and `1 < ζ`, `transSolUpper ζ Λ` lies in `(tanhFixedPt Λ, 1)`. -/
theorem transSolUpper_mem_Ioo {ζ Λ : ℝ} (hΛ : 1 < Λ) (hζ : 1 < ζ) :
    transSolUpper ζ Λ ∈ Ioo (tanhFixedPt Λ) 1 :=
  ⟨(tanhFixedPt_eq_tanh Λ).symm.trans_lt (Real.tanh_strictMono (lt_add_of_pos_right _ (div_pos
    (Real.artanh_pos ⟨inv_pos.mpr (zero_lt_one.trans hζ), inv_lt_one_of_one_lt₀ hζ⟩)
    (sub_pos.mpr (div_cosh_sq_tanhFixedPt_lt_one hΛ))))), Real.tanh_lt_one _⟩

private lemma tanh_sub_le_div_cosh_sq {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    Real.tanh b - Real.tanh a ≤ (b - a) / Real.cosh a ^ 2 := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp
  · obtain ⟨ξ, hξ, hξd⟩ := exists_hasDerivAt_eq_slope Real.tanh (1 / Real.cosh · ^ 2) hlt
      Real.continuous_tanh.continuousOn fun x _ ↦ Real.hasDerivAt_tanh x
    rw [eq_div_iff (sub_pos.mpr hlt).ne'] at hξd; rw [← hξd]
    have hcosh := strictMonoOn_cosh_Ici.monotoneOn ha (ha.trans hξ.1.le) hξ.1.le
    have hdiv := one_div_le_one_div_of_le (pow_pos (Real.cosh_pos a) 2)
      (pow_le_pow_left₀ (Real.cosh_pos a).le hcosh 2)
    simpa only [one_div_mul_eq_div] using mul_le_mul_of_nonneg_right hdiv (sub_nonneg.mpr hab)

/-- Supersolution property `ζ ≤ transRhs Λ (transSolLower ζ Λ)` for `1 < Λ` and `1 < ζ`. -/
theorem le_transRhs_transSolLower {ζ Λ : ℝ} (hΛ : 1 < Λ) (hζ : 1 < ζ) :
    ζ ≤ transRhs Λ (transSolLower ζ Λ) := by
  have hΛ0 : 0 < Λ := zero_lt_one.trans hΛ
  set c₀ := tanhFixedPt Λ; have hc₀ := tanhFixedPt_mem_Ioo hΛ
  have hζ0 : 0 < ζ := zero_lt_one.trans hζ
  have harg : c₀ / ζ ∈ Ioo (-1 : ℝ) 1 :=
    ⟨by linarith [div_pos hc₀.1 hζ0], (div_lt_one hζ0).mpr (hc₀.2.trans hζ)⟩
  set γ := Real.artanh (c₀ / ζ) / Λ
  have hγ : 0 < γ := div_pos (Real.artanh_pos ⟨div_pos hc₀.1 hζ0, harg.2⟩) hΛ0
  set X := c₀ + γ; have hX_gt : c₀ < X := lt_add_of_pos_right c₀ hγ
  have hc_eq : transSolLower ζ Λ = Real.tanh (Λ * X) := by
    simp only [transSolLower_def, c₀, X, γ, mul_add, mul_div_cancel₀ _ hΛ0.ne']
  rw [hc_eq, transRhs_tanh_mul hΛ0 hX_gt]
  have hcmem := hc_eq ▸ transSolLower_mem_Ioo hΛ hζ
  have hsub := tanh_mul_lt_of_tanhFixedPt_lt hΛ0 hX_gt
  have ht_pos : 0 < Real.tanh (Λ * (X - Real.tanh (Λ * X))) := by
    simpa using Real.tanh_strictMono (mul_pos hΛ0 (sub_pos.mpr hsub))
  have hdiff_le : X - Real.tanh (Λ * X) ≤ γ := by linarith [hcmem.1, show X = c₀ + γ from rfl]
  have ht_le : Real.tanh (Λ * (X - Real.tanh (Λ * X))) ≤ c₀ / ζ :=
    (Real.tanh_strictMono.monotone (mul_le_mul_of_nonneg_left hdiff_le hΛ0.le)).trans_eq
      (by rw [mul_div_cancel₀ _ hΛ0.ne', Real.tanh_artanh harg])
  rw [le_div_iff₀ ht_pos]
  exact (mul_le_mul_of_nonneg_left ht_le hζ0.le).trans
    ((mul_div_cancel₀ c₀ hζ0.ne').le.trans hcmem.1.le)

/-- Subsolution property `transRhs Λ (transSolUpper ζ Λ) ≤ ζ` for `1 < Λ` and `1 < ζ`. -/
theorem transRhs_transSolUpper_le {ζ Λ : ℝ} (hΛ : 1 < Λ) (hζ : 1 < ζ) :
    transRhs Λ (transSolUpper ζ Λ) ≤ ζ := by
  have hΛ0 : 0 < Λ := zero_lt_one.trans hΛ
  set c₀ := tanhFixedPt Λ; have hc₀ := tanhFixedPt_mem_Ioo hΛ
  have hζ0 : 0 < ζ := zero_lt_one.trans hζ
  have hinv_Ioo : ζ⁻¹ ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [inv_pos.mpr hζ0], inv_lt_one_of_one_lt₀ hζ⟩
  set δ := 1 - Λ / Real.cosh (Λ * c₀) ^ 2
  have hδ : 0 < δ := sub_pos.mpr (div_cosh_sq_tanhFixedPt_lt_one hΛ)
  set γ := Real.artanh ζ⁻¹ / (Λ * δ)
  have hγ : 0 < γ := div_pos (Real.artanh_pos ⟨inv_pos.mpr hζ0, hinv_Ioo.2⟩) (mul_pos hΛ0 hδ)
  set X := c₀ + γ; have hX_gt : c₀ < X := lt_add_of_pos_right c₀ hγ
  have hc_eq : transSolUpper ζ Λ = Real.tanh (Λ * X) := by
    rw [transSolUpper_def]; congr 1
    calc Λ * c₀ + Real.artanh ζ⁻¹ / δ = Λ * c₀ + Λ * (Real.artanh ζ⁻¹ / (Λ * δ)) := by
          congr 1; rw [div_mul_eq_div_div_swap, mul_div_cancel₀ _ hΛ0.ne']
      _ = Λ * X := by simp only [X, γ, mul_add]
  rw [hc_eq, transRhs_tanh_mul hΛ0 hX_gt]
  have hconc : Real.tanh (Λ * X) - c₀ ≤ Λ * γ / Real.cosh (Λ * c₀) ^ 2 := by
    have h := tanh_sub_le_div_cosh_sq (mul_nonneg hΛ0.le hc₀.1.le)
      (mul_le_mul_of_nonneg_left hX_gt.le hΛ0.le)
    rw [tanhFixedPt_eq_tanh] at h; convert h using 2; ring
  have hdiff_ge : Real.artanh ζ⁻¹ / Λ ≤ X - Real.tanh (Λ * X) := by
    have h1 : γ - Λ * γ / Real.cosh (Λ * c₀) ^ 2 = Real.artanh ζ⁻¹ / Λ := by
      calc γ - Λ * γ / Real.cosh (Λ * c₀) ^ 2 = γ * δ := by simp only [δ]; ring
        _ = Real.artanh ζ⁻¹ / (Λ * δ) * δ := rfl
        _ = Real.artanh ζ⁻¹ / Λ := by rw [div_mul_eq_div_div, div_mul_cancel₀ _ hδ.ne']
    linarith [show X = c₀ + γ from rfl]
  have ht_ge : ζ⁻¹ ≤ Real.tanh (Λ * (X - Real.tanh (Λ * X))) := by
    rw [← Real.tanh_artanh hinv_Ioo, ← mul_div_cancel₀ (Real.artanh ζ⁻¹) hΛ0.ne']
    exact Real.tanh_strictMono.monotone (mul_le_mul_of_nonneg_left hdiff_ge hΛ0.le)
  rw [div_le_iff₀ ((inv_pos.mpr hζ0).trans_le ht_ge)]
  exact (Real.tanh_lt_one _).le.trans
    ((mul_inv_cancel₀ hζ0.ne').symm.le.trans (mul_le_mul_of_nonneg_left ht_ge hζ0.le))

/-- Lower-bound theorem: `transSolLower ζ Λ ≤ transSol ζ Λ` for all `1 < Λ` and `1 < ζ`. -/
theorem transSolLower_le_transSol {ζ Λ : ℝ} (hΛ : 1 < Λ) (hζ : 1 < ζ) :
    transSolLower ζ Λ ≤ transSol ζ Λ :=
  transSol_le_of_le_transRhs (zero_lt_one.trans hΛ) hζ (fun h ↦ absurd h (not_lt.mpr hΛ.le))
    (transSolLower_mem_Ioo hΛ hζ) (le_transRhs_transSolLower hΛ hζ)

/-- Upper-bound theorem: `transSol ζ Λ ≤ transSolUpper ζ Λ` for all `1 < Λ` and `1 < ζ`. -/
theorem transSol_le_transSolUpper {ζ Λ : ℝ} (hΛ : 1 < Λ) (hζ : 1 < ζ) :
    transSol ζ Λ ≤ transSolUpper ζ Λ :=
  le_transSol_of_transRhs_le (zero_lt_one.trans hΛ) hζ (fun h ↦ absurd h (not_lt.mpr hΛ.le))
    (transSolUpper_mem_Ioo hΛ hζ) (transRhs_transSolUpper_le hΛ hζ)

/-- Strict ordering `transSolLower ζ Λ < transSolUpper ζ Λ` for all `1 < Λ` and `1 < ζ`. -/
theorem transSolLower_lt_transSolUpper {ζ Λ : ℝ} (hΛ : 1 < Λ) (hζ : 1 < ζ) :
    transSolLower ζ Λ < transSolUpper ζ Λ := by
  have hc₀ := tanhFixedPt_mem_Ioo hΛ; have hζ0 : 0 < ζ := zero_lt_one.trans hζ
  have hinv_Ioo : ζ⁻¹ ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [inv_pos.mpr hζ0], inv_lt_one_of_one_lt₀ hζ⟩
  have harg_lt : tanhFixedPt Λ / ζ < ζ⁻¹ := by
    rw [div_eq_mul_inv]; exact mul_lt_of_lt_one_left (inv_pos.mpr hζ0) hc₀.2
  have hart_lt := Real.artanh_lt_artanh (by linarith [div_pos hc₀.1 hζ0]) hinv_Ioo.2 harg_lt
  have hart_pos : 0 < Real.artanh ζ⁻¹ := Real.artanh_pos ⟨inv_pos.mpr hζ0, hinv_Ioo.2⟩
  have hden_pos : 0 < 1 - Λ / Real.cosh (Λ * tanhFixedPt Λ) ^ 2 :=
    sub_pos.mpr (div_cosh_sq_tanhFixedPt_lt_one hΛ)
  have hden_lt : 1 - Λ / Real.cosh (Λ * tanhFixedPt Λ) ^ 2 < 1 :=
    sub_lt_self 1 (div_pos (zero_lt_one.trans hΛ) (pow_pos (Real.cosh_pos _) 2))
  have hdiv_gt : Real.artanh ζ⁻¹ <
      Real.artanh ζ⁻¹ / (1 - Λ / Real.cosh (Λ * tanhFixedPt Λ) ^ 2) := by
    rw [lt_div_iff₀ hden_pos]; nlinarith
  exact Real.tanh_strictMono (by linarith)

/-! ### Simplified hyperbolic bounds for `5 ≤ Λ` and `1 < ζ ≤ exp Λ` -/

/-- Simplified lower bound `c_-(ζ, Λ) = tanh (Λ tanh Λ + artanh (tanh Λ / ζ))`. -/
@[expose] noncomputable def transSolLowerLarge (ζ Λ : ℝ) : ℝ :=
  Real.tanh (Λ * Real.tanh Λ + Real.artanh (Real.tanh Λ / ζ))

/-- Simplified upper bound eliminating `c₀(Λ)` for `5 ≤ Λ` and `1 < ζ ≤ exp Λ`. -/
@[expose] noncomputable def transSolUpperLarge (ζ Λ : ℝ) : ℝ :=
  Real.tanh ((Real.artanh ζ⁻¹ + Λ * (Real.sinh (2 * Λ) - 2 * Λ) / (2 * Real.cosh Λ ^ 2)) /
    (1 - Λ / Real.cosh Λ ^ 2))

/-- Definitional unfolding of `transSolLowerLarge`. -/
theorem transSolLowerLarge_def (ζ Λ : ℝ) :
    transSolLowerLarge ζ Λ = Real.tanh (Λ * Real.tanh Λ + Real.artanh (Real.tanh Λ / ζ)) := rfl

/-- Definitional unfolding of `transSolUpperLarge`. -/
theorem transSolUpperLarge_def (ζ Λ : ℝ) :
    transSolUpperLarge ζ Λ =
      Real.tanh ((Real.artanh ζ⁻¹ + Λ * (Real.sinh (2 * Λ) - 2 * Λ) / (2 * Real.cosh Λ ^ 2)) /
        (1 - Λ / Real.cosh Λ ^ 2)) := rfl

/-- For `5 ≤ Λ` and `1 < ζ ≤ exp Λ`, `transSolLowerLarge ζ Λ ≤ transSol ζ Λ`. -/
theorem transSolLowerLarge_le_transSol {ζ Λ : ℝ} (hΛ : 5 ≤ Λ) (hζ : 1 < ζ)
    (hζ_le : ζ ≤ Real.exp Λ) : transSolLowerLarge ζ Λ ≤ transSol ζ Λ := by
  have hΛ1 : 1 < Λ := by linarith
  have hΛ0 : 0 < Λ := by linarith
  have hζ0 : 0 < ζ := zero_lt_one.trans hζ
  have ht_pos : 0 < Real.tanh Λ := by simpa using Real.tanh_strictMono hΛ0
  have ht_gt_c₀ : tanhFixedPt Λ < Real.tanh Λ := (tanhFixedPt_eq_tanh Λ).symm.trans_lt
    (Real.tanh_strictMono (by nlinarith [(tanhFixedPt_mem_Ioo hΛ1).2]))
  have harg : Real.tanh Λ / ζ ∈ Ioo (-1 : ℝ) 1 :=
    ⟨by linarith [div_pos ht_pos hζ0], (div_lt_one hζ0).mpr ((Real.tanh_lt_one Λ).trans hζ)⟩
  set γ := Real.artanh (Real.tanh Λ / ζ) / Λ
  have hγ : 0 < γ := div_pos (Real.artanh_pos ⟨div_pos ht_pos hζ0, harg.2⟩) hΛ0
  set X := Real.tanh Λ + γ
  have hX_gt : tanhFixedPt Λ < X := ht_gt_c₀.trans (lt_add_of_pos_right _ hγ)
  have hc_eq : transSolLowerLarge ζ Λ = Real.tanh (Λ * X) := by
    simp only [transSolLowerLarge_def, X, γ, mul_add, mul_div_cancel₀ _ hΛ0.ne']
  have hc_mem : transSolLowerLarge ζ Λ ∈ Ioo (tanhFixedPt Λ) 1 :=
    hc_eq ▸ ⟨(tanhFixedPt_eq_tanh Λ).symm.trans_lt
      (Real.tanh_strictMono (mul_lt_mul_of_pos_left hX_gt hΛ0)), Real.tanh_lt_one _⟩
  refine transSol_le_of_le_transRhs hΛ0 hζ (fun h ↦ absurd h (not_lt.mpr hΛ1.le)) hc_mem ?_
  rw [hc_eq, transRhs_tanh_mul hΛ0 hX_gt]
  have h_art_ge : Λ * (1 - Real.tanh Λ) ≤ Real.artanh (Real.tanh Λ / ζ) := by
    have h1 : Λ * (1 - Real.tanh Λ) ≤ Real.tanh Λ * Real.exp (-Λ) := by
      rw [Real.one_sub_tanh, Real.tanh_eq_sinh_div_cosh]
      calc Λ * (Real.exp (-Λ) / Real.cosh Λ) = Λ / Real.cosh Λ * Real.exp (-Λ) := by ring
        _ ≤ Real.sinh Λ / Real.cosh Λ * Real.exp (-Λ) := mul_le_mul_of_nonneg_right
            (div_le_div_of_nonneg_right (lt_sinh_of_pos hΛ0).le (Real.cosh_pos Λ).le)
            (Real.exp_pos _).le
    have h2 : Real.tanh Λ * Real.exp (-Λ) ≤ Real.tanh Λ / ζ := by
      rw [Real.exp_neg, div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left (inv_anti₀ hζ0 hζ_le) ht_pos.le
    exact (h1.trans h2).trans (Real.self_le_artanh (div_pos ht_pos hζ0).le harg.2)
  have htX_ge : Real.tanh Λ ≤ Real.tanh (Λ * X) := Real.tanh_strictMono.monotone (by
    have hmul : Λ * X = Λ * Real.tanh Λ + Real.artanh (Real.tanh Λ / ζ) := by
      simp only [X, γ, mul_add, mul_div_cancel₀ _ hΛ0.ne']
    linarith)
  have hsub := tanh_mul_lt_of_tanhFixedPt_lt hΛ0 hX_gt
  have ht_pos' : 0 < Real.tanh (Λ * (X - Real.tanh (Λ * X))) := by
    simpa using Real.tanh_strictMono (mul_pos hΛ0 (sub_pos.mpr hsub))
  have hdiff_le : X - Real.tanh (Λ * X) ≤ γ := by linarith [show X = Real.tanh Λ + γ from rfl]
  have ht_le : Real.tanh (Λ * (X - Real.tanh (Λ * X))) ≤ Real.tanh Λ / ζ :=
    (Real.tanh_strictMono.monotone (mul_le_mul_of_nonneg_left hdiff_le hΛ0.le)).trans_eq
      (by rw [mul_div_cancel₀ _ hΛ0.ne', Real.tanh_artanh harg])
  rw [le_div_iff₀ ht_pos']
  exact (mul_le_mul_of_nonneg_left ht_le hζ0.le).trans
    ((mul_div_cancel₀ _ hζ0.ne').le.trans htX_ge)

/-- For `5 ≤ Λ` and `1 < ζ ≤ exp Λ`, `transSol ζ Λ ≤ transSolUpperLarge ζ Λ`. -/
theorem transSol_le_transSolUpperLarge {ζ Λ : ℝ} (hΛ : 5 ≤ Λ) (hζ : 1 < ζ)
    (hζ_le : ζ ≤ Real.exp Λ) : transSol ζ Λ ≤ transSolUpperLarge ζ Λ := by
  have hΛ1 : 1 < Λ := by linarith
  have hΛ0 : 0 < Λ := by linarith
  have hζ0 : 0 < ζ := zero_lt_one.trans hζ
  have hinv_Ioo : ζ⁻¹ ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [inv_pos.mpr hζ0], inv_lt_one_of_one_lt₀ hζ⟩
  have hδ_lt : Λ / Real.cosh Λ ^ 2 < 1 := by
    have hc₀ := tanhFixedPt_mem_Ioo hΛ1
    have hcosh := strictMonoOn_cosh_Ici (mul_nonneg hΛ0.le hc₀.1.le) hΛ0.le (by nlinarith [hc₀.2])
    have hsq : Real.cosh (Λ * tanhFixedPt Λ) ^ 2 < Real.cosh Λ ^ 2 := sq_lt_sq.mpr
      (by rw [abs_of_pos (Real.cosh_pos _), abs_of_pos (Real.cosh_pos _)]; exact hcosh)
    exact (div_lt_div_of_pos_left hΛ0 (pow_pos (Real.cosh_pos _) 2) hsq).trans
      (div_cosh_sq_tanhFixedPt_lt_one hΛ1)
  set δ := 1 - Λ / Real.cosh Λ ^ 2; have hδ : 0 < δ := sub_pos.mpr hδ_lt
  set γ := (Real.artanh ζ⁻¹ / Λ - (1 - Real.tanh Λ)) / δ
  have hγ_nonneg : 0 ≤ γ := by
    refine div_nonneg (sub_nonneg.mpr ?_) hδ.le
    rw [le_div_iff₀ hΛ0, mul_comm]
    have hcosh_gt : Λ < Real.cosh Λ := (lt_sinh_of_pos hΛ0).trans_le
      (by rw [Real.sinh_eq, Real.cosh_eq]; linarith [Real.exp_pos (-Λ)])
    calc Λ * (1 - Real.tanh Λ) = Λ * (Real.exp (-Λ) / Real.cosh Λ) := by rw [Real.one_sub_tanh]
      _ ≤ Real.cosh Λ * (Real.exp (-Λ) / Real.cosh Λ) :=
          mul_le_mul_of_nonneg_right hcosh_gt.le (by positivity)
      _ = Real.exp (-Λ) := mul_div_cancel₀ _ (Real.cosh_pos Λ).ne'
      _ ≤ ζ⁻¹ := by rw [Real.exp_neg]; exact inv_anti₀ hζ0 hζ_le
      _ ≤ Real.artanh ζ⁻¹ := Real.self_le_artanh (inv_pos.mpr hζ0).le hinv_Ioo.2
  set X := 1 + γ
  have hX_gt : tanhFixedPt Λ < X :=
    (tanhFixedPt_lt_one Λ).trans_le (le_add_of_nonneg_right hγ_nonneg)
  have hc_eq : transSolUpperLarge ζ Λ = Real.tanh (Λ * X) := by
    rw [transSolUpperLarge_def]; congr 1
    have hcs : Real.cosh Λ ≠ 0 := (Real.cosh_pos Λ).ne'
    have h2cs : 2 * Real.cosh Λ ^ 2 ≠ 0 := by positivity
    have hsinh_id : Real.tanh Λ = Real.sinh (2 * Λ) / (2 * Real.cosh Λ ^ 2) := by
      rw [Real.sinh_two_mul, Real.tanh_eq_sinh_div_cosh]; field_simp
    have hterm : (Real.sinh (2 * Λ) - 2 * Λ) / (2 * Real.cosh Λ ^ 2) = δ + Real.tanh Λ - 1 := by
      simp only [δ]; rw [hsinh_id]; field_simp [h2cs]; ring
    rw [div_eq_iff hδ.ne', mul_div_assoc, hterm]
    calc Real.artanh ζ⁻¹ + Λ * (δ + Real.tanh Λ - 1)
        = Λ * (Real.artanh ζ⁻¹ / Λ) + Λ * (δ + Real.tanh Λ - 1) := by
            rw [mul_div_cancel₀ _ hΛ0.ne']
      _ = Λ * δ + Λ * (Real.artanh ζ⁻¹ / Λ - (1 - Real.tanh Λ)) := by ring
      _ = Λ * δ + Λ * (γ * δ) := by rw [div_mul_cancel₀ _ hδ.ne']
      _ = Λ * X * δ := by simp only [X]; ring
  have hc_mem : transSolUpperLarge ζ Λ ∈ Ioo (tanhFixedPt Λ) 1 :=
    hc_eq ▸ ⟨(tanhFixedPt_eq_tanh Λ).symm.trans_lt
      (Real.tanh_strictMono (mul_lt_mul_of_pos_left hX_gt hΛ0)), Real.tanh_lt_one _⟩
  refine le_transSol_of_transRhs_le hΛ0 hζ (fun h ↦ absurd h (not_lt.mpr hΛ1.le)) hc_mem ?_
  rw [hc_eq, transRhs_tanh_mul hΛ0 hX_gt]
  have hconc : Real.tanh (Λ * X) - Real.tanh Λ ≤ Λ * γ / Real.cosh Λ ^ 2 := by
    convert tanh_sub_le_div_cosh_sq hΛ0.le (by nlinarith : Λ ≤ Λ * X) using 2; ring
  have hdiff_ge : Real.artanh ζ⁻¹ / Λ ≤ X - Real.tanh (Λ * X) := by
    have h1 : 1 - Real.tanh Λ + γ * δ = Real.artanh ζ⁻¹ / Λ := by
      rw [div_mul_cancel₀ _ hδ.ne']; ring
    have h2 : γ - Λ * γ / Real.cosh Λ ^ 2 = γ * δ := by simp only [δ]; ring
    linarith [show X = 1 + γ from rfl]
  have ht_ge : ζ⁻¹ ≤ Real.tanh (Λ * (X - Real.tanh (Λ * X))) := by
    rw [← Real.tanh_artanh hinv_Ioo, ← mul_div_cancel₀ (Real.artanh ζ⁻¹) hΛ0.ne']
    exact Real.tanh_strictMono.monotone (mul_le_mul_of_nonneg_left hdiff_ge hΛ0.le)
  rw [div_le_iff₀ ((inv_pos.mpr hζ0).trans_le ht_ge)]
  exact (Real.tanh_lt_one _).le.trans
    ((mul_inv_cancel₀ hζ0.ne').symm.le.trans (mul_le_mul_of_nonneg_left ht_ge hζ0.le))

/-! ### Cubic `tanh x / x` approximation and biquadratic bounds for `0 < Λ < 3 / 2` -/

private lemma hasDerivAt_one_sub_mul_sq_mul (a t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (1 - a * s ^ 2) * s) (1 - 3 * a * t ^ 2) t := by
  have hs3 : HasDerivAt (fun s : ℝ ↦ a * s ^ 3) (a * (3 * t ^ 2)) t := by
    simpa using (hasDerivAt_pow 3 t).const_mul a
  have h : HasDerivAt (fun s : ℝ ↦ s - a * s ^ 3) (1 - a * (3 * t ^ 2)) t :=
    (hasDerivAt_id t).sub hs3
  exact (h.congr_deriv (by ring)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun s ↦ by dsimp only; ring)

private lemma tanh_div_strict_bounds {x : ℝ} (hx₀ : 0 < x) (hx₁ : x < 8 / 5) :
    1 - (7 / 20) * x ^ 2 < Real.tanh x / x ∧ Real.tanh x / x < 1 - (1 / 20) * x ^ 2 := by
  constructor
  · rw [lt_div_iff₀ hx₀, Real.tanh_eq_sinh_div_cosh, lt_div_iff₀ (Real.cosh_pos x)]
    rcases le_or_gt (7 / 20 * x ^ 2) 1 with hsmall | hlarge
    · set g : ℝ → ℝ := fun t ↦ Real.sinh t - (1 - 7 / 20 * t ^ 2) * t * Real.cosh t
      suffices hpos : 0 < g x by dsimp only [g] at hpos; linarith
      set g1 : ℝ → ℝ := fun t ↦
        21 / 20 * t ^ 2 * Real.cosh t - (1 - 7 / 20 * t ^ 2) * t * Real.sinh t
      have hd_g : ∀ t, HasDerivAt g (g1 t) t := fun t ↦ ((Real.hasDerivAt_sinh t).sub
        ((hasDerivAt_one_sub_mul_sq_mul (7 / 20) t).mul (Real.hasDerivAt_cosh t))).congr_deriv
        (by simp only [g1]; ring)
      have hg_sm : StrictMonoOn g (Icc 0 x) :=
        strictMonoOn_of_deriv_pos (convex_Icc 0 x) (by fun_prop) fun t ht ↦ by
          rw [interior_Icc] at ht; rw [(hd_g t).deriv]; have ht0 : 0 < t := ht.1
          have ht_sq : t ^ 2 < x ^ 2 := sq_lt_sq.mpr
            (by rw [abs_of_pos ht0, abs_of_pos hx₀]; exact ht.2)
          have hs_lt : Real.sinh t < t * Real.cosh t := by
            have htanh := tanh_lt_self_of_pos ht0
            rwa [Real.tanh_eq_sinh_div_cosh, div_lt_iff₀ (Real.cosh_pos t)] at htanh
          have hcoef : 0 < 1 - 7 / 20 * t ^ 2 := by linarith
          have hmul := mul_lt_mul_of_pos_left hs_lt (mul_pos hcoef ht0)
          have hrem : 0 < (21 / 20 - (1 - 7 / 20 * t ^ 2)) * (t ^ 2 * Real.cosh t) :=
            mul_pos (by nlinarith) (mul_pos (pow_pos ht0 2) (Real.cosh_pos t))
          dsimp only [g1]; nlinarith
      simpa [g] using hg_sm ⟨le_rfl, hx₀.le⟩ ⟨hx₀.le, le_rfl⟩ hx₀
    · linarith [Real.sinh_pos_iff.mpr hx₀, mul_neg_of_neg_of_pos
        (mul_neg_of_neg_of_pos (by linarith : 1 - 7 / 20 * x ^ 2 < 0) hx₀) (Real.cosh_pos x)]
  · rw [div_lt_iff₀ hx₀, Real.tanh_eq_sinh_div_cosh, div_lt_iff₀ (Real.cosh_pos x)]
    set h : ℝ → ℝ := fun t ↦ (1 - 1 / 20 * t ^ 2) * t * Real.cosh t - Real.sinh t
    suffices hpos : 0 < h x by dsimp only [h] at hpos; linarith
    set h1 : ℝ → ℝ := fun t ↦
      (-3 / 20 * t ^ 2) * Real.cosh t + (1 - 1 / 20 * t ^ 2) * t * Real.sinh t
    set h2 : ℝ → ℝ := fun t ↦
      (7 / 10 - 1 / 20 * t ^ 2) * t * Real.cosh t + (1 - 3 / 10 * t ^ 2) * Real.sinh t
    have hd_h : ∀ t, HasDerivAt h (h1 t) t := fun t ↦
      (((hasDerivAt_one_sub_mul_sq_mul (1 / 20) t).mul (Real.hasDerivAt_cosh t)).sub
        (Real.hasDerivAt_sinh t)).congr_deriv (by simp only [h1]; ring)
    have hd_h1 : ∀ t, HasDerivAt h1 (h2 t) t := fun t ↦ by
      have hda : HasDerivAt (fun s : ℝ ↦ -3 / 20 * s ^ 2) (-3 / 20 * (2 * t)) t := by
        simpa using (hasDerivAt_pow 2 t).const_mul (-3 / 20)
      exact ((hda.mul (Real.hasDerivAt_cosh t)).add
        ((hasDerivAt_one_sub_mul_sq_mul (1 / 20) t).mul (Real.hasDerivAt_sinh t))).congr_deriv
        (by simp only [h2]; ring)
    have hh1_sm : StrictMonoOn h1 (Icc 0 x) :=
      strictMonoOn_of_deriv_pos (convex_Icc 0 x) (by fun_prop) fun t ht ↦ by
        rw [interior_Icc] at ht; rw [(hd_h1 t).deriv]; have ht_lt : t < 8 / 5 := ht.2.trans hx₁
        exact add_pos (mul_pos (mul_pos (by nlinarith [ht.1, ht_lt]) ht.1) (Real.cosh_pos t))
          (mul_pos (by nlinarith [ht.1, ht_lt]) (Real.sinh_pos_iff.mpr ht.1))
    have hh_sm : StrictMonoOn h (Icc 0 x) :=
      strictMonoOn_of_deriv_pos (convex_Icc 0 x) (by fun_prop) fun t ht ↦ by
        rw [interior_Icc] at ht; rw [(hd_h t).deriv]
        simpa [h1] using hh1_sm ⟨le_rfl, hx₀.le⟩ ⟨ht.1.le, ht.2.le⟩ ht.1
    simpa [h] using hh_sm ⟨le_rfl, hx₀.le⟩ ⟨hx₀.le, le_rfl⟩ hx₀

/-- Uniform cubic approximation `|tanh x / x - (1 - x² / 5)| ≤ (3 / 20) x²` on `(0, 3 / 2]`. -/
theorem tanh_div_approx {x : ℝ} (hx : x ∈ Ioc (0 : ℝ) (3 / 2)) :
    |Real.tanh x / x - (1 - (1 / 5) * x ^ 2)| ≤ (3 / 20) * x ^ 2 := by
  have hb := tanh_div_strict_bounds hx.1 (hx.2.trans_lt (by norm_num))
  exact abs_le.mpr ⟨by linarith [hb.1], by linarith [hb.2]⟩

/-- Repaired biquadratic bound `c_ρ(ζ, Λ)` solving `(ζ - 1) / Λ = (ζ - c²) (1 - ρ Λ² c²)`
with numerator `1 + ζ (Λ - 1)` (`= Λ ζ - (ζ - 1)`). -/
@[expose] noncomputable def transSolBiquad (ρ ζ Λ : ℝ) : ℝ :=
  Real.sqrt (2 * ((1 + ζ * (Λ - 1)) / Λ) /
    ((1 + ρ * ζ * Λ ^ 2) + Real.sqrt ((1 - ρ * ζ * Λ ^ 2) ^ 2 + 4 * ρ * Λ * (ζ - 1))))

/-- Definitional unfolding of `transSolBiquad`. -/
theorem transSolBiquad_def (ρ ζ Λ : ℝ) :
    transSolBiquad ρ ζ Λ =
      Real.sqrt (2 * ((1 + ζ * (Λ - 1)) / Λ) /
        ((1 + ρ * ζ * Λ ^ 2) + Real.sqrt ((1 - ρ * ζ * Λ ^ 2) ^ 2 + 4 * ρ * Λ * (ζ - 1)))) := rfl

private lemma transSolBiquad_root {ρ ζ Λ : ℝ} (hρ : 0 < ρ) (hΛ : 0 < Λ) (hζ : 1 < ζ)
    (hζ_ub : Λ < 1 → ζ < (1 - Λ)⁻¹) :
    0 < transSolBiquad ρ ζ Λ ∧ transSolBiquad ρ ζ Λ ^ 2 < ζ ∧
      0 < 1 - ρ * Λ ^ 2 * transSolBiquad ρ ζ Λ ^ 2 ∧
      (ζ - transSolBiquad ρ ζ Λ ^ 2) * (1 - ρ * Λ ^ 2 * transSolBiquad ρ ζ Λ ^ 2) =
        (ζ - 1) / Λ := by
  have hnum_pos : 0 < 1 + ζ * (Λ - 1) := (lt_or_ge Λ 1).elim
    (fun hlt ↦ by
      have hub := hζ_ub hlt
      rw [← one_div, lt_div_iff₀ (sub_pos.mpr hlt)] at hub; linarith)
    fun _ ↦ by nlinarith
  set B := 1 + ρ * ζ * Λ ^ 2; set C := (1 + ζ * (Λ - 1)) / Λ
  have hC_pos : 0 < C := div_pos hnum_pos hΛ
  set D := (1 - ρ * ζ * Λ ^ 2) ^ 2 + 4 * ρ * Λ * (ζ - 1)
  have hD_eq : D = B ^ 2 - 4 * ρ * Λ ^ 2 * C := by simp only [D, B, C]; field_simp [hΛ.ne']; ring
  have hD_pos : 0 < D := by positivity
  set den := B + Real.sqrt D
  have hden_pos : 0 < den := add_pos (by positivity) (Real.sqrt_pos_of_pos hD_pos)
  set u := 2 * C / den; have hu_pos : 0 < u := div_pos (mul_pos two_pos hC_pos) hden_pos
  have hsq : transSolBiquad ρ ζ Λ ^ 2 = u := by rw [transSolBiquad_def, Real.sq_sqrt hu_pos.le]
  have hu_alt : 2 * ρ * Λ ^ 2 * u = B - Real.sqrt D := mul_left_cancel₀ hden_pos.ne' (by
    calc den * (2 * ρ * Λ ^ 2 * u) = 4 * ρ * Λ ^ 2 * C := by
          simp only [u]; field_simp [hden_pos.ne']; ring
      _ = B ^ 2 - Real.sqrt D ^ 2 := by rw [Real.sq_sqrt hD_pos.le, hD_eq]; ring
      _ = den * (B - Real.sqrt D) := by simp only [den]; ring)
  have hroot : ρ * Λ ^ 2 * u ^ 2 - B * u + C = 0 := by
    have hlin : (2 * ρ * Λ ^ 2 * u - B) ^ 2 = D := by
      rw [hu_alt, show (B - Real.sqrt D - B) ^ 2 = Real.sqrt D ^ 2 by ring, Real.sq_sqrt hD_pos.le]
    rw [hD_eq] at hlin
    exact (mul_eq_zero.mp (show 4 * ρ * Λ ^ 2 * (ρ * Λ ^ 2 * u ^ 2 - B * u + C) = 0 by linarith))
      |>.resolve_left (by positivity)
  have hbiquad : (ζ - u) * (1 - ρ * Λ ^ 2 * u) = (ζ - 1) / Λ := by
    have hexp : (ζ - u) * (1 - ρ * Λ ^ 2 * u) - (ζ - 1) / Λ = ρ * Λ ^ 2 * u ^ 2 - B * u + C := by
      simp only [B, C]; field_simp [hΛ.ne']; ring
    linarith
  have hfac_pos : 0 < 1 - ρ * Λ ^ 2 * u := by
    have hsq_lt : (ρ * ζ * Λ ^ 2 - 1) ^ 2 < D := by
      simp only [D]; linarith [show (ρ * ζ * Λ ^ 2 - 1) ^ 2 = (1 - ρ * ζ * Λ ^ 2) ^ 2 by ring,
        show 0 < 4 * ρ * Λ * (ζ - 1) by positivity]
    have hlt_sqrt : ρ * ζ * Λ ^ 2 - 1 < Real.sqrt D :=
      (le_or_gt (ρ * ζ * Λ ^ 2 - 1) 0).elim (fun h ↦ h.trans_lt (Real.sqrt_pos_of_pos hD_pos))
        fun h ↦ (Real.lt_sqrt h.le).mpr hsq_lt
    linarith [show B = 1 + ρ * ζ * Λ ^ 2 from rfl]
  have hu_lt_ζ : u < ζ := by
    nlinarith [hbiquad ▸ div_pos (sub_pos.mpr hζ) hΛ]
  refine ⟨Real.sqrt_pos_of_pos hu_pos, ?_, ?_, ?_⟩ <;> rwa [hsq]

private lemma sol_tanh_div_eq {ζ Λ : ℝ} (hΛ₀ : 0 < Λ) (hζ : 1 < ζ)
    (hζ_ub : Λ < 1 → ζ < (1 - Λ)⁻¹) :
    let c := transSol ζ Λ
    0 < c ∧ c < 1 ∧ 0 < ζ - c ^ 2 ∧
      Real.tanh (Λ * c) / (Λ * c) = (ζ - 1) / (Λ * (ζ - c ^ 2)) := by
  intro c
  have hc_mem := transSol_mem_Ioo hΛ₀ hζ hζ_ub
  have hc₀ : 0 < c := (tanhFixedPt_nonneg Λ).trans_lt hc_mem.1
  have hζc2 : 0 < ζ - c ^ 2 := by nlinarith [hc_mem.2]
  have hc_tanh := (transEq_tanh_iff_transRhs hζ hc₀ hc_mem.2
    (tanh_mul_lt_of_tanhFixedPt_lt hΛ₀ hc_mem.1)).mpr (transSol_spec hΛ₀ hζ hζ_ub).symm
  exact ⟨hc₀, hc_mem.2, hζc2, by rw [← hc_tanh]; field_simp [hΛ₀.ne', hc₀.ne', hζc2.ne']⟩

/-- Lower biquadratic bound `transSolBiquad (7 / 20) ζ Λ < transSol ζ Λ` for `0 < Λ < 3 / 2`. -/
theorem transSolBiquad_lt_transSol {ζ Λ : ℝ} (hΛ₀ : 0 < Λ) (hΛ₁ : Λ < 3 / 2) (hζ : 1 < ζ)
    (hζ_ub : Λ < 1 → ζ < (1 - Λ)⁻¹) :
    transSolBiquad (7 / 20) ζ Λ < transSol ζ Λ := by
  obtain ⟨hc₀, hc₁, hζc2, hdiv_eq⟩ := sol_tanh_div_eq hΛ₀ hζ hζ_ub
  set c := transSol ζ Λ; set c_l := transSolBiquad (7 / 20) ζ Λ
  have hstrict := (tanh_div_strict_bounds (mul_pos hΛ₀ hc₀) (by nlinarith : Λ * c < 8 / 5)).1
  rw [hdiv_eq, lt_div_iff₀ (mul_pos hΛ₀ hζc2)] at hstrict
  obtain ⟨_, _, hcl_fac_pos, hcl_eq⟩ :=
    transSolBiquad_root (by norm_num : (0 : ℝ) < 7 / 20) hΛ₀ hζ hζ_ub
  have hcmp : (ζ - c ^ 2) * (1 - 7 / 20 * (Λ * c) ^ 2) <
      (ζ - c_l ^ 2) * (1 - 7 / 20 * Λ ^ 2 * c_l ^ 2) := by rw [hcl_eq, lt_div_iff₀ hΛ₀]; linarith
  by_contra hge
  have hsq_le : c ^ 2 ≤ c_l ^ 2 := pow_le_pow_left₀ hc₀.le (not_lt.mp hge) 2
  linarith [mul_le_mul (by linarith : ζ - c_l ^ 2 ≤ ζ - c ^ 2)
    (by nlinarith : 1 - 7 / 20 * Λ ^ 2 * c_l ^ 2 ≤ 1 - 7 / 20 * (Λ * c) ^ 2)
    hcl_fac_pos.le hζc2.le]

/-- Upper biquadratic bound `transSol ζ Λ < transSolBiquad (1 / 20) ζ Λ` for `0 < Λ < 3 / 2`. -/
theorem transSol_lt_transSolBiquad {ζ Λ : ℝ} (hΛ₀ : 0 < Λ) (hΛ₁ : Λ < 3 / 2) (hζ : 1 < ζ)
    (hζ_ub : Λ < 1 → ζ < (1 - Λ)⁻¹) :
    transSol ζ Λ < transSolBiquad (1 / 20) ζ Λ := by
  obtain ⟨hc₀, hc₁, hζc2, hdiv_eq⟩ := sol_tanh_div_eq hΛ₀ hζ hζ_ub
  set c := transSol ζ Λ; set c_u := transSolBiquad (1 / 20) ζ Λ
  rcases le_or_gt 1 c_u with h1 | hlt1
  · exact hc₁.trans_le h1
  · have hLc_lt : Λ * c < 3 / 2 := by nlinarith
    have hstrict := (tanh_div_strict_bounds (mul_pos hΛ₀ hc₀) (by linarith)).2
    rw [hdiv_eq, div_lt_iff₀ (mul_pos hΛ₀ hζc2)] at hstrict
    obtain ⟨hcu_pos, _, _, hcu_eq⟩ :=
      transSolBiquad_root (by norm_num : (0 : ℝ) < 1 / 20) hΛ₀ hζ hζ_ub
    have hcmp : (ζ - c_u ^ 2) * (1 - 1 / 20 * Λ ^ 2 * c_u ^ 2) <
        (ζ - c ^ 2) * (1 - 1 / 20 * (Λ * c) ^ 2) := by rw [hcu_eq, div_lt_iff₀ hΛ₀]; linarith
    by_contra hle
    have hsq_ge : c_u ^ 2 ≤ c ^ 2 := pow_le_pow_left₀ hcu_pos.le (not_lt.mp hle) 2
    have hfac_c_pos : 0 < 1 - 1 / 20 * (Λ * c) ^ 2 := by nlinarith [mul_pos hΛ₀ hc₀]
    linarith [mul_le_mul (by linarith : ζ - c ^ 2 ≤ ζ - c_u ^ 2)
      (by nlinarith : 1 - 1 / 20 * (Λ * c) ^ 2 ≤ 1 - 1 / 20 * Λ ^ 2 * c_u ^ 2)
      hfac_c_pos.le (by nlinarith [hlt1] : 0 ≤ ζ - c_u ^ 2)]

/-- Counterexample witness showing that at `ζ = 3 > 1` and `Λ = 7 / 5 ∈ (1, 3 / 2)`,
the printed numerator `1 - ζ * (Λ - 1)` is negative (`-1 / 5 < 0`), while
`1 + ζ * (Λ - 1) = 11 / 5 > 0`. -/
theorem biquad_printed_numerator_neg_witness :
    let ζ : ℝ := 3
    let Λ : ℝ := 7 / 5
    1 < ζ ∧ 1 < Λ ∧ Λ < 3 / 2 ∧ 1 - ζ * (Λ - 1) < 0 ∧ 0 < 1 + ζ * (Λ - 1) := by norm_num

/-! ### Five-parameter transcendental equation and Möbius reduction -/

/-- Möbius transformation `C = 2 z₀ c / ((β + α) - (β - α) c)` relating `C` to `c`. -/
@[expose] noncomputable def genTransC (z₀ α β c : ℝ) : ℝ := 2 * z₀ * c / ((β + α) - (β - α) * c)

/-- Definitional unfolding of `genTransC`. -/
theorem genTransC_def (z₀ α β c : ℝ) :
    genTransC z₀ α β c = 2 * z₀ * c / ((β + α) - (β - α) * c) := rfl

private lemma genTransC_den_pos {α β c : ℝ} (hα : 0 < α) (hβ : 0 < β) (hc₀ : 0 ≤ c)
    (hc₁ : c ≤ 1) : 0 < (β + α) - (β - α) * c := by
  rw [show (β + α) - (β - α) * c = β * (1 - c) + α * (1 + c) by ring]; nlinarith

/-- `genTransC z₀ α β` is strictly increasing in `c` on `[0, 1]` whenever `0 < z₀, α, β`. -/
theorem genTransC_strictMonoOn {z₀ α β : ℝ} (hz₀ : 0 < z₀) (hα : 0 < α) (hβ : 0 < β) :
    StrictMonoOn (genTransC z₀ α β) (Icc 0 1) := fun c₁ hc₁ c₂ hc₂ hlt ↦ by
  rw [genTransC_def, genTransC_def, div_lt_div_iff₀ (genTransC_den_pos hα hβ hc₁.1 hc₁.2)
    (genTransC_den_pos hα hβ hc₂.1 hc₂.2)]
  have hdiff : 2 * z₀ * c₂ * (β + α - (β - α) * c₁) -
      2 * z₀ * c₁ * (β + α - (β - α) * c₂) = 2 * z₀ * (β + α) * (c₂ - c₁) := by ring
  linarith [show 0 < 2 * z₀ * (β + α) * (c₂ - c₁) by positivity]

/-- Mapping of `(0, 1)` into `(0, z₀ / α)` under `genTransC z₀ α β`. -/
theorem genTransC_mem_Ioo {z₀ α β c : ℝ} (hz₀ : 0 < z₀) (hα : 0 < α) (hβ : 0 < β)
    (hc : c ∈ Ioo (0 : ℝ) 1) : genTransC z₀ α β c ∈ Ioo 0 (z₀ / α) := by
  have h0 : genTransC z₀ α β 0 = 0 := by simp [genTransC]
  have h1 : genTransC z₀ α β 1 = z₀ / α := by
    rw [genTransC_def, show (β + α) - (β - α) * 1 = 2 * α by ring, mul_one]; field_simp [hα.ne']
  exact ⟨h0 ▸ genTransC_strictMonoOn hz₀ hα hβ ⟨le_rfl, zero_le_one⟩ ⟨hc.1.le, hc.2.le⟩ hc.1,
    h1 ▸ genTransC_strictMonoOn hz₀ hα hβ ⟨hc.1.le, hc.2.le⟩ ⟨zero_le_one, le_rfl⟩ hc.2⟩

private lemma genTrans_identities (z₀ z₁ L α β c : ℝ) (hz₀ : 0 < z₀) (hα : 0 < α) (hβ : 0 < β)
    (hc : c ∈ Ioo (0 : ℝ) 1) :
    let C := genTransC z₀ α β c
    let ζ₀ := z₀ + (β - α) / 2 * C
    let ζ₁ := z₁ + (β - α) / 2 * C
    let Λ := 2 * ζ₀ * L / (β + α)
    0 < ζ₀ ∧ ζ₀ = z₀ * (β + α) / ((β + α) - (β - α) * c) ∧ (β + α) / (2 * ζ₀) * C = c ∧
      2 * Λ * c = 2 * L * C ∧ (z₀ - α * C) / (z₀ + β * C) = (1 - c) / (1 + c) ∧
      (z₁ + β * C ≠ 0 → ζ₁ / ζ₀ + c ≠ 0 →
        (z₁ - α * C) / (z₁ + β * C) = (ζ₁ / ζ₀ - c) / (ζ₁ / ζ₀ + c)) := by
  intro C ζ₀ ζ₁ Λ
  have hd := genTransC_den_pos hα hβ hc.1.le hc.2.le; have hba : 0 < β + α := by positivity
  have hC_mul : C * ((β + α) - (β - α) * c) = 2 * z₀ * c := div_mul_cancel₀ _ hd.ne'
  have hζ₀_eq : ζ₀ = z₀ * (β + α) / ((β + α) - (β - α) * c) := by
    rw [eq_div_iff hd.ne']; linear_combination (β - α) / 2 * hC_mul
  have hζ₀_pos : 0 < ζ₀ := hζ₀_eq ▸ by positivity
  have hc_back : (β + α) / (2 * ζ₀) * C = c := by
    simp only [C, genTransC_def]; rw [hζ₀_eq]; field_simp [hd.ne', hz₀.ne', hba.ne']
  have hLC : 2 * Λ * c = 2 * L * C := by
    simp only [Λ]; rw [← hc_back]; field_simp [hba.ne', hζ₀_pos.ne']
  have h0_frac : (z₀ - α * C) / (z₀ + β * C) = (1 - c) / (1 + c) := by
    have hz₀βC : z₀ + β * C ≠ 0 := by have := (genTransC_mem_Ioo hz₀ hα hβ hc).1; positivity
    rw [div_eq_div_iff hz₀βC (by linarith [hc.1])]; apply mul_right_cancel₀ hd.ne'
    linear_combination (-(1 + c) * α - (1 - c) * β) * hC_mul
  refine ⟨hζ₀_pos, hζ₀_eq, hc_back, hLC, h0_frac, fun hz₁β hζc ↦ ?_⟩
  rw [div_eq_div_iff hz₁β hζc]
  have h_id1 : z₁ - α * C = ζ₁ - ζ₀ * c := by
    simp only [ζ₁]; rw [← hc_back]; field_simp [hζ₀_pos.ne']; ring
  have h_id2 : z₁ + β * C = ζ₁ + ζ₀ * c := by
    simp only [ζ₁]; rw [← hc_back]; field_simp [hζ₀_pos.ne']; ring
  rw [h_id1, h_id2]; field_simp [hζ₀_pos.ne']

/-- Algebraic equivalence reducing the five-parameter equation to `ζ₁ / ζ₀ = transRhs Λ c`. -/
theorem genTransEq_iff_transRhs {z₀ z₁ L α β c : ℝ} (hz₀ : 0 < z₀) (hα : 0 < α) (hβ : 0 < β)
    (hc : c ∈ Ioo (0 : ℝ) 1) (hz₁β : 0 < z₁ + β * genTransC z₀ α β c)
    (hζ_gt : 1 < (z₁ + (β - α) / 2 * genTransC z₀ α β c) /
      (z₀ + (β - α) / 2 * genTransC z₀ α β c))
    (ht : Real.tanh (2 * (z₀ + (β - α) / 2 * genTransC z₀ α β c) * L / (β + α) * c) < c) :
    let C := genTransC z₀ α β c; let ζ₀ := z₀ + (β - α) / 2 * C
    let ζ₁ := z₁ + (β - α) / 2 * C; let Λ := 2 * ζ₀ * L / (β + α)
    (z₁ - α * C) / (z₁ + β * C) = (z₀ - α * C) / (z₀ + β * C) * Real.exp (2 * L * C) ↔
      ζ₁ / ζ₀ = transRhs Λ c := by
  obtain ⟨_, _, _, hLC, h0_frac, h1_frac⟩ := genTrans_identities z₀ z₁ L α β c hz₀ hα hβ hc
  dsimp only; rw [h1_frac hz₁β.ne' (by linarith [hc.1]), h0_frac, ← hLC]
  exact transEq_exp_iff_transRhs hζ_gt hc.1 hc.2 ht

/-- Algebraic equivalence reducing the five-parameter `≤` inequality to `ζ₁ / ζ₀ ≤ transRhs Λ c`. -/
theorem genTransLe_iff_le_transRhs {z₀ z₁ L α β c : ℝ} (hz₀ : 0 < z₀) (hα : 0 < α) (hβ : 0 < β)
    (hc : c ∈ Ioo (0 : ℝ) 1) (hz₁β : 0 < z₁ + β * genTransC z₀ α β c)
    (hζ_gt : 1 < (z₁ + (β - α) / 2 * genTransC z₀ α β c) /
      (z₀ + (β - α) / 2 * genTransC z₀ α β c))
    (ht : Real.tanh (2 * (z₀ + (β - α) / 2 * genTransC z₀ α β c) * L / (β + α) * c) < c) :
    let C := genTransC z₀ α β c; let ζ₀ := z₀ + (β - α) / 2 * C
    let ζ₁ := z₁ + (β - α) / 2 * C; let Λ := 2 * ζ₀ * L / (β + α)
    (z₁ - α * C) / (z₁ + β * C) ≤ (z₀ - α * C) / (z₀ + β * C) * Real.exp (2 * L * C) ↔
      ζ₁ / ζ₀ ≤ transRhs Λ c := by
  obtain ⟨_, _, _, hLC, h0_frac, h1_frac⟩ := genTrans_identities z₀ z₁ L α β c hz₀ hα hβ hc
  dsimp only; rw [h1_frac hz₁β.ne' (by linarith [hc.1]), h0_frac, ← hLC]
  exact transLe_exp_iff_le_transRhs hζ_gt hc.1 ht

/-- Algebraic equivalence reducing the five-parameter `≥` inequality to `transRhs Λ c ≤ ζ₁ / ζ₀`. -/
theorem exp_le_genTrans_iff_transRhs_le {z₀ z₁ L α β c : ℝ} (hz₀ : 0 < z₀) (hα : 0 < α)
    (hβ : 0 < β) (hc : c ∈ Ioo (0 : ℝ) 1) (hz₁β : 0 < z₁ + β * genTransC z₀ α β c)
    (hζ_gt : 1 < (z₁ + (β - α) / 2 * genTransC z₀ α β c) /
      (z₀ + (β - α) / 2 * genTransC z₀ α β c))
    (ht : Real.tanh (2 * (z₀ + (β - α) / 2 * genTransC z₀ α β c) * L / (β + α) * c) < c) :
    let C := genTransC z₀ α β c; let ζ₀ := z₀ + (β - α) / 2 * C
    let ζ₁ := z₁ + (β - α) / 2 * C; let Λ := 2 * ζ₀ * L / (β + α)
    (z₀ - α * C) / (z₀ + β * C) * Real.exp (2 * L * C) ≤ (z₁ - α * C) / (z₁ + β * C) ↔
      transRhs Λ c ≤ ζ₁ / ζ₀ := by
  obtain ⟨_, _, _, hLC, h0_frac, h1_frac⟩ := genTrans_identities z₀ z₁ L α β c hz₀ hα hβ hc
  dsimp only; rw [h1_frac hz₁β.ne' (by linarith [hc.1]), h0_frac, ← hLC]
  exact exp_le_trans_iff_transRhs_le hζ_gt hc.1 ht

/-- Reduced ratio parameter `ζ_-` for the five-parameter lower bound `C_-`. -/
@[expose] noncomputable def genTransZetaLower (z₀ z₁ L α β : ℝ) : ℝ :=
  (z₁ + (β - α) * z₀ / (2 * β) * tanhFixedPt (z₀ / β * L)) /
    (z₀ + (β - α) * z₀ / (2 * β) * tanhFixedPt (z₀ / β * L))

/-- Reduced ratio parameter `ζ_+` for the five-parameter upper bound `C_+`. -/
@[expose] noncomputable def genTransZetaUpper (z₀ z₁ α β : ℝ) : ℝ :=
  (z₁ + (β - α) * z₀ / (2 * α)) / (z₀ + (β - α) * z₀ / (2 * α))

/-- Explicit lower envelope parameter `C_-` via `transSolLower` and `genTransC`. -/
@[expose] noncomputable def genTransLower (z₀ z₁ L α β : ℝ) : ℝ :=
  genTransC z₀ α β (transSolLower (genTransZetaLower z₀ z₁ L α β) (z₀ / β * L))

/-- Explicit upper envelope parameter `C_+` via `transSolUpper` and `genTransC`. -/
@[expose] noncomputable def genTransUpper (z₀ z₁ L α β : ℝ) : ℝ :=
  genTransC z₀ α β (transSolUpper (genTransZetaUpper z₀ z₁ α β) (z₀ / α * L))

/-- Definitional unfolding of `genTransZetaLower`. -/
theorem genTransZetaLower_def (z₀ z₁ L α β : ℝ) :
    genTransZetaLower z₀ z₁ L α β =
      (z₁ + (β - α) * z₀ / (2 * β) * tanhFixedPt (z₀ / β * L)) /
        (z₀ + (β - α) * z₀ / (2 * β) * tanhFixedPt (z₀ / β * L)) := rfl

/-- Definitional unfolding of `genTransZetaUpper`. -/
theorem genTransZetaUpper_def (z₀ z₁ α β : ℝ) :
    genTransZetaUpper z₀ z₁ α β =
      (z₁ + (β - α) * z₀ / (2 * α)) / (z₀ + (β - α) * z₀ / (2 * α)) := rfl

/-- Definitional unfolding of `genTransLower`. -/
theorem genTransLower_def (z₀ z₁ L α β : ℝ) :
    genTransLower z₀ z₁ L α β =
      genTransC z₀ α β (transSolLower (genTransZetaLower z₀ z₁ L α β) (z₀ / β * L)) := rfl

/-- Definitional unfolding of `genTransUpper`. -/
theorem genTransUpper_def (z₀ z₁ L α β : ℝ) :
    genTransUpper z₀ z₁ L α β =
      genTransC z₀ α β (transSolUpper (genTransZetaUpper z₀ z₁ α β) (z₀ / α * L)) := rfl

private lemma transRhs_mono_lambda {Λ₁ Λ₂ c : ℝ} (hle : Λ₁ ≤ Λ₂) (hc₀ : 0 < c) (hc₁ : c < 1)
    (ht₂ : Real.tanh (Λ₂ * c) < c) :
    transRhs Λ₁ c ≤ transRhs Λ₂ c := by
  have ht₁_le : Real.tanh (Λ₁ * c) ≤ Real.tanh (Λ₂ * c) :=
    Real.tanh_strictMono.monotone (mul_le_mul_of_nonneg_right hle hc₀.le)
  rw [transRhs_def, transRhs_def, div_le_div_iff₀ (by linarith) (sub_pos.mpr ht₂)]
  have hdiff : c * (1 - c * Real.tanh (Λ₂ * c)) * (c - Real.tanh (Λ₁ * c)) -
      c * (1 - c * Real.tanh (Λ₁ * c)) * (c - Real.tanh (Λ₂ * c)) =
      c * (1 - c ^ 2) * (Real.tanh (Λ₂ * c) - Real.tanh (Λ₁ * c)) := by ring
  linarith [mul_nonneg (mul_nonneg hc₀.le (by nlinarith : 0 ≤ 1 - c ^ 2)) (sub_nonneg.mpr ht₁_le)]

/-- Supersolution inequality (`≤`) satisfied by `genTransLower` for `0 < z₀ < z₁`, `0 < α ≤ β`,
and `1 < (z₀ / β) * L`. -/
theorem genTransLower_ineq {z₀ z₁ L α β : ℝ} (hz₀ : 0 < z₀) (hz₁ : z₀ < z₁)
    (hα : 0 < α) (hαβ : α ≤ β) (hL : 1 < z₀ / β * L) :
    0 < genTransLower z₀ z₁ L α β ∧ genTransLower z₀ z₁ L α β < z₀ / α ∧
      (z₁ - α * genTransLower z₀ z₁ L α β) / (z₁ + β * genTransLower z₀ z₁ L α β) ≤
        (z₀ - α * genTransLower z₀ z₁ L α β) / (z₀ + β * genTransLower z₀ z₁ L α β) *
          Real.exp (2 * L * genTransLower z₀ z₁ L α β) := by
  have hβ : 0 < β := hα.trans_le hαβ
  have hL_pos : 0 < L := pos_of_mul_pos_right (zero_lt_one.trans hL) (by positivity)
  set Λ_l := z₀ / β * L; set c₀ := tanhFixedPt Λ_l; have hc₀ := tanhFixedPt_mem_Ioo hL
  set ζ_l := genTransZetaLower z₀ z₁ L α β
  have hζl_den : 0 < z₀ + (β - α) * z₀ / (2 * β) * c₀ :=
    add_pos_of_pos_of_nonneg hz₀ (mul_nonneg (div_nonneg (by nlinarith) (by positivity)) hc₀.1.le)
  have hζl_gt : 1 < ζ_l := (one_lt_div hζl_den).mpr (by linarith)
  set c := transSolLower ζ_l Λ_l
  have hc_fp := transSolLower_mem_Ioo hL hζl_gt
  have hc_Ioo : c ∈ Ioo (0 : ℝ) 1 := ⟨hc₀.1.trans hc_fp.1, hc_fp.2⟩
  have hC_Ioo := genTransC_mem_Ioo hz₀ hα hβ hc_Ioo
  rw [genTransLower_def]; refine ⟨hC_Ioo.1, hC_Ioo.2, ?_⟩
  set C := genTransC z₀ α β c
  obtain ⟨hζ₀_pos, hζ₀_eq, _, hLC, h0_frac, h1_frac⟩ :=
    genTrans_identities z₀ z₁ L α β c hz₀ hα hβ hc_Ioo
  set ζ₀ := z₀ + (β - α) / 2 * C; set ζ₁ := z₁ + (β - α) / 2 * C; set Λ := 2 * ζ₀ * L / (β + α)
  have hC_ge : z₀ * c₀ / β ≤ C := le_trans (by
    rw [genTransC_def, le_div_iff₀ (genTransC_den_pos hα hβ hc₀.1.le hc₀.2.le),
      div_mul_eq_mul_div, div_le_iff₀ hβ]
    have hdiff : 2 * z₀ * c₀ * β - z₀ * c₀ * (β + α - (β - α) * c₀) =
        z₀ * c₀ * (β - α) * (1 + c₀) := by ring
    linarith [mul_nonneg (mul_nonneg (mul_nonneg hz₀.le hc₀.1.le) (sub_nonneg.mpr hαβ))
      (by linarith [hc₀.1] : 0 ≤ 1 + c₀)])
    ((genTransC_strictMonoOn hz₀ hα hβ).monotoneOn ⟨hc₀.1.le, hc₀.2.le⟩ ⟨hc_Ioo.1.le, hc_Ioo.2.le⟩
      hc_fp.1.le)
  have hζ_le_ζl : ζ₁ / ζ₀ ≤ ζ_l := by
    change ζ₁ / ζ₀ ≤ (z₁ + (β - α) * z₀ / (2 * β) * c₀) / (z₀ + (β - α) * z₀ / (2 * β) * c₀)
    rw [div_le_div_iff₀ hζ₀_pos hζl_den]
    set s₁ := (β - α) / 2 * C; set s₀ := (β - α) * z₀ / (2 * β) * c₀
    have hs_le : s₀ ≤ s₁ := by
      rw [show s₀ = (β - α) / 2 * (z₀ * c₀ / β) by simp only [s₀]; ring]
      exact mul_le_mul_of_nonneg_left hC_ge (by linarith)
    have hdiff : (z₁ + s₀) * (z₀ + s₁) - (z₁ + s₁) * (z₀ + s₀) = (z₁ - z₀) * (s₁ - s₀) := by ring
    linarith [mul_nonneg (by linarith : 0 ≤ z₁ - z₀) (by linarith : 0 ≤ s₁ - s₀),
      show ζ₀ = z₀ + s₁ from rfl, show ζ₁ = z₁ + s₁ from rfl]
  have hζ_gt : 1 < ζ₁ / ζ₀ :=
    (one_lt_div hζ₀_pos).mpr (by linarith [show ζ₁ - ζ₀ = z₁ - z₀ by ring])
  have hΛ_ge : Λ_l ≤ Λ := by
    change z₀ / β * L ≤ 2 * ζ₀ * L / (β + α); rw [hζ₀_eq]
    have hd := genTransC_den_pos hα hβ hc_Ioo.1.le hc_Ioo.2.le
    have hba : 0 < β + α := by positivity
    rw [le_div_iff₀ hba, show 2 * (z₀ * (β + α) / (β + α - (β - α) * c)) * L =
      2 * z₀ * L * (β + α) / (β + α - (β - α) * c) by ring, le_div_iff₀ hd]
    have hdiff : 2 * z₀ * L * (β + α) - z₀ / β * L * (β + α) * (β + α - (β - α) * c) =
        z₀ * L * (β + α) * (β - α) * (1 + c) / β := by field_simp [hβ.ne']; ring
    linarith [div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hz₀.le hL_pos.le) hba.le)
      (sub_nonneg.mpr hαβ)) (by linarith [hc_Ioo.1] : 0 ≤ 1 + c)) hβ.le]
  have hz₁β : z₁ + β * C ≠ 0 := (add_pos (hz₀.trans hz₁) (mul_pos hβ hC_Ioo.1)).ne'
  rw [h1_frac hz₁β (by linarith [hc_Ioo.1]), h0_frac, ← hLC]
  rcases lt_or_ge (Real.tanh (Λ * c)) c with ht_lt | ht_ge
  · rw [transLe_exp_iff_le_transRhs hζ_gt hc_Ioo.1 ht_lt]
    exact hζ_le_ζl.trans ((le_transRhs_transSolLower hL hζl_gt).trans
      (transRhs_mono_lambda hΛ_ge hc_Ioo.1 hc_Ioo.2 ht_lt))
  · rw [← sub_nonneg, trans_cross_diff (ζ₁ / ζ₀) Λ c hc_Ioo.1 hζ_gt]
    have h1t : 0 < 1 - Real.tanh (Λ * c) := sub_pos.mpr (Real.tanh_lt_one _)
    refine div_nonneg ?_ (mul_nonneg (mul_nonneg (by linarith [hc_Ioo.1]) h1t.le)
      (by linarith [hc_Ioo.1, hζ_gt]))
    have hmul_lt := mul_lt_mul'' hc_Ioo.2 (Real.tanh_lt_one _) hc_Ioo.1.le (hc_Ioo.1.le.trans ht_ge)
    have h1ct : 0 < 1 - c * Real.tanh (Λ * c) := by linarith
    nlinarith [hc_Ioo.1, hζ_gt]

/-- Subsolution inequality (`≥`) satisfied by `genTransUpper` for `0 < z₀ < z₁`, `0 < α ≤ β`,
and `1 < (z₀ / α) * L`. -/
theorem genTransUpper_ineq {z₀ z₁ L α β : ℝ} (hz₀ : 0 < z₀) (hz₁ : z₀ < z₁)
    (hα : 0 < α) (hαβ : α ≤ β) (hL : 1 < z₀ / α * L) :
    0 < genTransUpper z₀ z₁ L α β ∧ genTransUpper z₀ z₁ L α β < z₀ / α ∧
      (z₀ - α * genTransUpper z₀ z₁ L α β) / (z₀ + β * genTransUpper z₀ z₁ L α β) *
        Real.exp (2 * L * genTransUpper z₀ z₁ L α β) ≤
          (z₁ - α * genTransUpper z₀ z₁ L α β) / (z₁ + β * genTransUpper z₀ z₁ L α β) := by
  have hβ : 0 < β := hα.trans_le hαβ
  have hL_pos : 0 < L := pos_of_mul_pos_right (zero_lt_one.trans hL) (by positivity)
  set Λ_u := z₀ / α * L; have hc₀ := tanhFixedPt_mem_Ioo hL; set ζ_u := genTransZetaUpper z₀ z₁ α β
  have hζu_den : 0 < z₀ + (β - α) * z₀ / (2 * α) :=
    add_pos_of_pos_of_nonneg hz₀ (div_nonneg (by nlinarith) (by positivity))
  have hζu_gt : 1 < ζ_u := (one_lt_div hζu_den).mpr (by linarith)
  set c := transSolUpper ζ_u Λ_u
  have hc_fp := transSolUpper_mem_Ioo hL hζu_gt
  have hc_Ioo : c ∈ Ioo (0 : ℝ) 1 := ⟨hc₀.1.trans hc_fp.1, hc_fp.2⟩
  have hC_Ioo := genTransC_mem_Ioo hz₀ hα hβ hc_Ioo
  rw [genTransUpper_def]; refine ⟨hC_Ioo.1, hC_Ioo.2, ?_⟩
  set C := genTransC z₀ α β c
  obtain ⟨hζ₀_pos, hζ₀_eq, _, hLC, h0_frac, h1_frac⟩ :=
    genTrans_identities z₀ z₁ L α β c hz₀ hα hβ hc_Ioo
  set ζ₀ := z₀ + (β - α) / 2 * C; set ζ₁ := z₁ + (β - α) / 2 * C; set Λ := 2 * ζ₀ * L / (β + α)
  have hζu_le_ζ : ζ_u ≤ ζ₁ / ζ₀ := by
    change (z₁ + (β - α) * z₀ / (2 * α)) / (z₀ + (β - α) * z₀ / (2 * α)) ≤ ζ₁ / ζ₀
    rw [div_le_div_iff₀ hζu_den hζ₀_pos]
    set s₁ := (β - α) / 2 * C; set s₂ := (β - α) * z₀ / (2 * α)
    have hs_le : s₁ ≤ s₂ := by
      rw [show s₂ = (β - α) / 2 * (z₀ / α) by simp only [s₂]; ring]
      exact mul_le_mul_of_nonneg_left hC_Ioo.2.le (by linarith)
    have hdiff : (z₁ + s₁) * (z₀ + s₂) - (z₁ + s₂) * (z₀ + s₁) = (z₁ - z₀) * (s₂ - s₁) := by ring
    linarith [mul_nonneg (by linarith : 0 ≤ z₁ - z₀) (by linarith : 0 ≤ s₂ - s₁),
      show ζ₀ = z₀ + s₁ from rfl, show ζ₁ = z₁ + s₁ from rfl]
  have hζ_gt : 1 < ζ₁ / ζ₀ := lt_of_lt_of_le hζu_gt hζu_le_ζ
  have hΛ_le : Λ ≤ Λ_u := by
    change 2 * ζ₀ * L / (β + α) ≤ z₀ / α * L; rw [hζ₀_eq]
    have hd := genTransC_den_pos hα hβ hc_Ioo.1.le hc_Ioo.2.le
    have hba : 0 < β + α := by positivity
    rw [div_le_iff₀ hba, show 2 * (z₀ * (β + α) / (β + α - (β - α) * c)) * L =
      2 * z₀ * L * (β + α) / (β + α - (β - α) * c) by ring, div_le_iff₀ hd]
    have hdiff : z₀ / α * L * (β + α) * (β + α - (β - α) * c) - 2 * z₀ * L * (β + α) =
        z₀ * L * (β + α) * (β - α) * (1 - c) / α := by field_simp [hα.ne']; ring
    linarith [div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hz₀.le hL_pos.le) hba.le)
      (sub_nonneg.mpr hαβ)) (by linarith [hc_Ioo.2] : 0 ≤ 1 - c)) hα.le]
  have ht_u : Real.tanh (Λ_u * c) < c :=
    tanh_mul_lt_of_tanhFixedPt_lt (zero_lt_one.trans hL) hc_fp.1
  have ht_Λ : Real.tanh (Λ * c) < c :=
    (Real.tanh_strictMono.monotone (mul_le_mul_of_nonneg_right hΛ_le hc_Ioo.1.le)).trans_lt ht_u
  have hz₁β : z₁ + β * C ≠ 0 := (add_pos (hz₀.trans hz₁) (mul_pos hβ hC_Ioo.1)).ne'
  rw [h1_frac hz₁β (by linarith [hc_Ioo.1]), h0_frac, ← hLC,
    exp_le_trans_iff_transRhs_le hζ_gt hc_Ioo.1 ht_Λ]
  exact (transRhs_mono_lambda hΛ_le hc_Ioo.1 hc_Ioo.2 ht_u).trans
    ((transRhs_transSolUpper_le hL hζu_gt).trans hζu_le_ζ)

/-- Parameter and range bounds on `genTransZetaUpper 1 z₁ α 1` and `genTransUpper 1 z₁ L α 1`
in the regime `1 < z₁`, `1 < α`, `1 < L / α`. -/
theorem genTransUpper_bounds_of_one_lt_alpha {z₁ L α : ℝ} (hz₁ : 1 < z₁) (hα : 1 < α)
    (hL : 1 < L / α) :
    1 < genTransZetaUpper 1 z₁ α 1 ∧
      tanhFixedPt (L / α) / α < genTransUpper 1 z₁ L α 1 ∧
      genTransUpper 1 z₁ L α 1 < α⁻¹ := by
  have hα0 : 0 < α := zero_lt_one.trans hα
  have hden_ζ : 0 < 1 + (1 - α) * 1 / (2 * α) := by
    rw [show 1 + (1 - α) * 1 / (2 * α) = (α + 1) / (2 * α) by field_simp [hα0.ne']; ring]
    positivity
  have hζ_gt : 1 < genTransZetaUpper 1 z₁ α 1 := by
    rw [genTransZetaUpper_def, one_lt_div hden_ζ]; linarith
  have h1L : 1 / α * L = L / α := by ring
  have hL' : 1 < 1 / α * L := h1L.symm ▸ hL
  set c := transSolUpper (genTransZetaUpper 1 z₁ α 1) (1 / α * L)
  have hc_fp : tanhFixedPt (L / α) < c := h1L ▸ (transSolUpper_mem_Ioo hL' hζ_gt).1
  have hc₀ := tanhFixedPt_mem_Ioo hL
  have hc_Ioo : c ∈ Ioo (0 : ℝ) 1 := ⟨hc₀.1.trans hc_fp, (transSolUpper_mem_Ioo hL' hζ_gt).2⟩
  have hC_mem := genTransC_mem_Ioo zero_lt_one hα0 zero_lt_one hc_Ioo
  refine ⟨hζ_gt, ?_, by rw [genTransUpper_def]; exact hC_mem.2.trans_eq (one_div α)⟩
  refine lt_of_le_of_lt ?_ (by
    rw [genTransUpper_def]
    exact genTransC_strictMonoOn zero_lt_one hα0 zero_lt_one ⟨hc₀.1.le, hc₀.2.le⟩
      ⟨hc_Ioo.1.le, hc_Ioo.2.le⟩ hc_fp)
  rw [genTransC_def, le_div_iff₀ (genTransC_den_pos hα0 zero_lt_one hc₀.1.le hc₀.2.le),
    div_mul_eq_mul_div, div_le_iff₀ hα0]
  have hdiff : 2 * 1 * tanhFixedPt (L / α) * α -
      tanhFixedPt (L / α) * (1 + α - (1 - α) * tanhFixedPt (L / α)) =
      tanhFixedPt (L / α) * (α - 1) * (1 - tanhFixedPt (L / α)) := by ring
  linarith [mul_nonneg (mul_nonneg hc₀.1.le (by linarith : 0 ≤ α - 1))
    (by linarith [hc₀.2] : 0 ≤ 1 - tanhFixedPt (L / α))]

end Papers.arxiv_2311_04065
