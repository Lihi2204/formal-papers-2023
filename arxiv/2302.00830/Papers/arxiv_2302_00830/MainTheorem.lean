module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yue Xin, Bingzhe Hou, "A note on
   connectedness of Blaschke products", arXiv:2302.00830, https://arxiv.org/abs/2302.00830v1.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.MeasureTheory.Function.EssSup
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2302_00830.PathConnectedness

import PaperLib.Analysis.CoronaCauchyBeltrami.StolzBlaschkeDivisor
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Papers.arxiv_2302_00830.FineSubsequence

/-!
# General-Vertex Section 3 Estimates and Proof of the Main Theorem on $\mathcal{H}_{SC}$

This module formalizes the binder-free extended-real essential-supremum formulation of Nestoridis'
Blaschke distance inequality (`Lemma 3.1`), the canonical boundary vertex and Cayley zero-shift
path $\alpha_n(t)$ for general fine zero sequences, the general-$\xi$ and
$\widetilde{\mathcal{H}}_{SC}$ formulations of `Propositions 3.2, 3.3, 3.4`, continuity of the
tail Blaschke zero-shift path, and the Main Theorem ($B \sim z B$ for all $B \in
\mathcal{H}_{SC}$) under standard Lean axioms for Yue Xin and Bingzhe Hou, *"A note on
connectedness of Blaschke products"* (`arXiv:2302.00830v1`).

## Main declarations

- `Papers.arxiv_2302_00830.ennreal_norm_sub_blaschkeInner_le_nestoridis` (`Lemma 3.1`)
- `Papers.arxiv_2302_00830.fineVertex`, `Papers.arxiv_2302_00830.cayleyZeroPath`
- `Papers.arxiv_2302_00830.prop1_of_isFineZeroSeq`,
  `Papers.arxiv_2302_00830.prop1_of_memFineStripConeClass` (`Proposition 3.2`)
- `Papers.arxiv_2302_00830.prop2_of_isFineZeroSeq`,
  `Papers.arxiv_2302_00830.prop2_of_memFineStripConeClass` (`Proposition 3.3`)
- `Papers.arxiv_2302_00830.prop3_of_isFineZeroSeq`,
  `Papers.arxiv_2302_00830.prop3_of_memFineStripConeClass` (`Proposition 3.4`)
- `Papers.arxiv_2302_00830.exists_tail_blaschke_path_of_isFineZeroSeqAtOne`
- `Papers.arxiv_2302_00830.inSamePathComponent_coordInner_mul_of_memFineStripConeClass`
- `Papers.arxiv_2302_00830.inSamePathComponent_coordInner_mul_of_memStripConeBlaschkeClass`
- `Papers.arxiv_2302_00830.inSamePathComponent_coordInner_mul_exampleStripConeBlaschke`

## Source correspondence

- Section 1 Main Theorem (p. 4) & Section 3 Proof of Main Theorem (p. 16):
  `inSamePathComponent_coordInner_mul_of_memStripConeBlaschkeClass`,
  `inSamePathComponent_coordInner_mul_exampleStripConeBlaschke`.
- Lemma 3.1 (`\label{Nest}`, p. 11, Lemma 1 of Nestoridis `\cite{Ne79}`):
  `ennreal_norm_sub_blaschkeInner_le_nestoridis`.
- Cayley zero-shift path (`\eqref{path}`, p. 11): `fineVertex`, `cayleyZeroPath`,
  `cayleyZeroPath_eq_fineVertex_mul`, `cayleyZeroPath_zero`, `cayleyZeroPath_one`.
- Proposition 3.2 (`\label{prop1}`, pp. 11–13): `prop1_of_isFineZeroSeq`,
  `prop1_of_memFineStripConeClass`.
- Proposition 3.3 (`\label{prop2}`, pp. 13–15): `prop2_of_isFineZeroSeq`,
  `prop2_of_memFineStripConeClass`.
- Proposition 3.4 (`\label{prop3}`, pp. 15–16): `prop3_of_isFineZeroSeq`,
  `prop3_of_memFineStripConeClass`.
- Section 3 shift-connectedness on $\widetilde{\mathcal{H}}_{SC}$ (`\eqref{NtoN1}`–`\eqref{eq:1}`,
  pp. 11, 16): `exists_tail_blaschke_path_of_isFineZeroSeqAtOne`,
  `inSamePathComponent_coordInner_mul_of_memFineStripConeClass`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2302_00830

open Set Metric Filter MeasureTheory Topology
open scoped ComplexConjugate ENNReal NNReal

/-! ### 1. Binder-Free Extended-Real Essential-Supremum Nestoridis Inequality -/

private lemma summable_and_ofReal_tsum_of_ennreal_tsum_ne_top {f : ℕ → ℝ}
    (hf_nn : ∀ n, 0 ≤ f n) (hS : (∑' n : ℕ, ENNReal.ofReal (f n)) ≠ ⊤) :
    Summable f ∧ ENNReal.ofReal (∑' n : ℕ, f n) = ∑' n : ℕ, ENNReal.ofReal (f n) := by
  set S : ℝ≥0∞ := ∑' n : ℕ, ENNReal.ofReal (f n)
  have hsum_le : ∀ s : Finset ℕ, ∑ n ∈ s, f n ≤ S.toReal := fun s ↦ by
    have h1 : ENNReal.ofReal (∑ n ∈ s, f n) ≤ S := by
      rw [ENNReal.ofReal_sum_of_nonneg fun n _ ↦ hf_nn n]
      exact sum_le_tsum s
    have h2 := ENNReal.toReal_mono hS h1
    rwa [ENNReal.toReal_ofReal (Finset.sum_nonneg fun n _ ↦ hf_nn n)] at h2
  have hf_sum : Summable f := summable_of_sum_le hf_nn hsum_le
  exact ⟨hf_sum, ENNReal.ofReal_tsum_of_nonneg hf_nn hf_sum⟩

private lemma cayley_toCircle_im_eq_cot {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    (cayley (AddCircle.toCircle (x : UnitAddCircle) : ℂ)).im = Real.cot (Real.pi * x) := by
  set θ : ℝ := Real.pi * x
  have hθ_pos : 0 < θ := mul_pos Real.pi_pos hx.1
  have hθ_lt : θ < Real.pi := by dsimp only [θ]; nlinarith [Real.pi_pos, hx.2]
  have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ_pos hθ_lt
  set ζ : ℂ := (AddCircle.toCircle (x : UnitAddCircle) : ℂ)
  have hζ_eq : ζ = Complex.exp (((2 * θ : ℝ) : ℂ) * Complex.I) := by
    dsimp only [ζ]
    rw [AddCircle.toCircle_apply_mk, Circle.coe_exp, div_one]
    congr 2; dsimp only [θ]; push_cast; ring
  have h1ζ_re : 0 < (1 - ζ).re := by
    rw [hζ_eq, Complex.sub_re, Complex.one_re, Complex.exp_ofReal_mul_I_re]
    have hcos := Real.cos_two_mul' θ
    nlinarith [pow_pos hsin_pos 2, Real.cos_sq_add_sin_sq θ]
  have h1ζ_ne : 1 - ζ ≠ 0 := fun h0 ↦ by
    have hre := congrArg Complex.re h0; rw [Complex.zero_re] at hre; linarith
  have hmul : 1 + ζ = (Complex.I * (Real.cot θ : ℂ)) * (1 - ζ) := by
    rw [hζ_eq, Real.cot_eq_cos_div_sin]
    apply Complex.ext
    · simp only [Complex.add_re, Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im,
        Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
        zero_mul, one_mul, mul_zero, sub_zero, zero_sub]
      rw [Real.sin_two_mul, Real.cos_two_mul]
      field_simp [hsin_pos.ne']; ring
    · simp only [Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im,
        Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
        zero_mul, one_mul, mul_zero, zero_add, sub_zero, zero_sub]
      rw [Real.sin_two_mul, Real.cos_two_mul']
      field_simp [hsin_pos.ne']
      linear_combination Real.cos θ * Real.cos_sq_add_sin_sq θ
  have hcay : cayley ζ = Complex.I * (Real.cot θ : ℂ) := by
    rw [cayley_apply, div_eq_iff h1ζ_ne]; exact hmul
  rw [hcay, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

/-- Extended-real essential-supremum form of Nestoridis' Blaschke distance inequality: for any two
Blaschke sequences $\alpha, \beta : \mathbb{N} \to B(0, 1) \setminus \{0\}$ with normalized
Blaschke products $K_1 = B_{1, \alpha}$ and $K_2 = B_{1, \beta}$ ($K_1(0) > 0$, $K_2(0) > 0$), in
$\mathbb{R}_{\ge 0}^\infty$,
$$\mathrm{ofReal}\,\|K_1 - K_2\|_\infty \le
  \sum_{n=0}^\infty \mathrm{ofReal}\left|\mathrm{arg}\frac{\alpha_n}{\beta_n}\right|
  + 2 \sum_{n=0}^\infty \mathrm{ofReal}\left|\mathrm{arg}\frac{1 - \alpha_n}{1 - \beta_n}\right|
  + 2\,\mathrm{essSup}_{y \in \mathbb{R}} \sum_{n=0}^\infty
      \mathrm{ofReal}\left|\mathrm{arg}\frac{\varphi(\alpha_n) - i y}
        {\varphi(\beta_n) - i y}\right|.$$ -/
theorem ennreal_norm_sub_blaschkeInner_le_nestoridis {α β : ℕ → ℂ}
    (hα : Complex.IsBlaschkeSeq α) (hβ : Complex.IsBlaschkeSeq β)
    (hα0 : ∀ n, α n ≠ 0) (hβ0 : ∀ n, β n ≠ 0) :
    ENNReal.ofReal ‖(blaschkeInner 1 hα : InnerFunctionSpace).1 -
        (blaschkeInner 1 hβ : InnerFunctionSpace).1‖ ≤
      (∑' n : ℕ, ENNReal.ofReal |Complex.arg (α n / β n)|) +
      2 * (∑' n : ℕ, ENNReal.ofReal |Complex.arg ((1 - α n) / (1 - β n))|) +
      2 * essSup (fun y : ℝ ↦ ∑' n : ℕ, ENNReal.ofReal
        |Complex.arg ((cayley (α n) - Complex.I * (y : ℂ)) /
          (cayley (β n) - Complex.I * (y : ℂ)))|) volume := by
  set f₁ : ℕ → ℝ := fun n ↦ |Complex.arg (α n / β n)|
  set f₂ : ℕ → ℝ := fun n ↦ |Complex.arg ((1 - α n) / (1 - β n))|
  set f₃ : ℝ → ℕ → ℝ := fun y n ↦
    |Complex.arg ((cayley (α n) - Complex.I * (y : ℂ)) / (cayley (β n) - Complex.I * (y : ℂ)))|
  set S₁ : ℝ≥0∞ := ∑' n : ℕ, ENNReal.ofReal (f₁ n)
  set S₂ : ℝ≥0∞ := ∑' n : ℕ, ENNReal.ofReal (f₂ n)
  set F : ℝ → ℝ≥0∞ := fun y ↦ ∑' n : ℕ, ENNReal.ofReal (f₃ y n)
  set E₃ : ℝ≥0∞ := essSup F volume
  by_cases htop : S₁ + 2 * S₂ + 2 * E₃ = ⊤
  · rw [htop]; exact le_top
  · obtain ⟨h12_ne, h2E₃_ne⟩ := ENNReal.add_ne_top.mp htop
    obtain ⟨hS₁_ne, h2S₂_ne⟩ := ENNReal.add_ne_top.mp h12_ne
    have hS₂_ne : S₂ ≠ ⊤ := fun h ↦ h2S₂_ne (by rw [h, ENNReal.mul_top (by norm_num)])
    have hE₃_ne : E₃ ≠ ⊤ := fun h ↦ h2E₃_ne (by rw [h, ENNReal.mul_top (by norm_num)])
    obtain ⟨hsum₁, hof₁⟩ :=
      summable_and_ofReal_tsum_of_ennreal_tsum_ne_top (fun _ ↦ abs_nonneg _) hS₁_ne
    obtain ⟨hsum₂, hof₂⟩ :=
      summable_and_ofReal_tsum_of_ennreal_tsum_ne_top (fun _ ↦ abs_nonneg _) hS₂_ne
    set B₀ : Set ℝ := {y : ℝ | E₃ < F y}
    have hB₀_null : volume B₀ = 0 := meas_essSup_lt
    obtain ⟨E, hB₀_sub, hE_meas, hE_null⟩ := exists_measurable_superset_of_null hB₀_null
    let g : ℝ → ℝ := fun y ↦ 1 / 2 - Real.arctan y / Real.pi
    let g' : ℝ → ℝ := fun y ↦ -(1 / (1 + y ^ 2) / Real.pi)
    have hg_anti : StrictAnti g := fun y₁ y₂ hy ↦ by
      dsimp only [g]
      linarith [div_lt_div_of_pos_right (Real.arctan_strictMono hy) Real.pi_pos]
    have hg_deriv : ∀ y ∈ E, HasDerivWithinAt g (g' y) E y := fun y _ ↦ by
      have hd : HasDerivAt g (0 - 1 / (1 + y ^ 2) / Real.pi) y :=
        (hasDerivAt_const y (1 / 2)).sub ((Real.hasDerivAt_arctan y).div_const Real.pi)
      rw [zero_sub] at hd
      exact hd.hasDerivWithinAt
    have hgE_null : volume (g '' E) = 0 := by
      have hcov := MeasureTheory.lintegral_image_eq_lintegral_abs_deriv_mul
        hE_meas hg_deriv hg_anti.injective.injOn (fun _ : ℝ ↦ (1 : ℝ≥0∞))
      rw [setLIntegral_one] at hcov
      rw [hcov, setLIntegral_measure_zero E _ hE_null]
    obtain ⟨G, hgE_sub, hG_meas, hG_null⟩ := exists_measurable_superset_of_null hgE_null
    set H : Set ℝ := G ∩ Set.Ioo 0 1
    have hH_meas : MeasurableSet H := hG_meas.inter measurableSet_Ioo
    have hH_null : volume H = 0 := measure_mono_null inter_subset_left hG_null
    let eIoc := AddCircle.measurableEquivIoc (1 : ℝ) 0
    set U_null : Set UnitAddCircle := (fun s : UnitAddCircle ↦ (eIoc s).1) ⁻¹' H
    have hU_meas : MeasurableSet U_null :=
      (measurable_subtype_coe.comp eIoc.measurable) hH_meas
    have hU_null : volume U_null = 0 := by
      rw [AddCircle.add_projection_respects_measure (1 : ℝ) 0 hU_meas]
      refine measure_mono_null (fun x hx ↦ ?_) hH_null
      have hx_eq : (eIoc (x : UnitAddCircle)).1 = x := by
        change (AddCircle.equivIoc (1 : ℝ) 0 (x : UnitAddCircle)).1 = x
        rw [AddCircle.equivIoc_coe_eq hx.2]
      exact hx_eq ▸ hx.1
    set S_bad : Set UnitAddCircle :=
      {s : UnitAddCircle | (AddCircle.toCircle s : ℂ) ≠ 1 ∧
        (cayley (AddCircle.toCircle s : ℂ)).im ∈ E}
    have hS_sub : S_bad ⊆ U_null := by
      intro s hs
      set x : ℝ := (eIoc s).1
      have hx_mem : x ∈ Set.Ioc 0 (0 + 1) := (eIoc s).2
      have hx_coe : (x : UnitAddCircle) = s := eIoc.symm_apply_apply s
      have hx_ne1 : x ≠ 1 := by
        intro hx1
        apply hs.1
        rw [← hx_coe, hx1, AddCircle.coe_period (1 : ℝ)]
        simp
      have hx_Ioo : x ∈ Set.Ioo (0 : ℝ) 1 :=
        ⟨hx_mem.1, lt_of_le_of_ne (by linarith [hx_mem.2]) hx_ne1⟩
      have him_eq : (cayley (AddCircle.toCircle s : ℂ)).im = Real.cot (Real.pi * x) := by
        rw [← hx_coe]; exact cayley_toCircle_im_eq_cot hx_Ioo
      have hcot_mem : Real.cot (Real.pi * x) ∈ E := him_eq ▸ hs.2
      have hg_cot : g (Real.cot (Real.pi * x)) = x := by
        dsimp only [g]
        have hcot_tan : Real.cot (Real.pi * x) = Real.tan (Real.pi / 2 - Real.pi * x) := by
          rw [Real.tan_pi_div_two_sub, Real.tan_inv_eq_cot]
        have harg_Ioo : -(Real.pi / 2) < Real.pi / 2 - Real.pi * x ∧
            Real.pi / 2 - Real.pi * x < Real.pi / 2 :=
          ⟨by nlinarith [Real.pi_pos, hx_Ioo.2], by nlinarith [Real.pi_pos, hx_Ioo.1]⟩
        rw [hcot_tan, Real.arctan_tan harg_Ioo.1 harg_Ioo.2]
        field_simp [Real.pi_ne_zero]; ring
      change x ∈ G ∩ Set.Ioo 0 1
      exact ⟨hgE_sub ⟨Real.cot (Real.pi * x), hcot_mem, hg_cot⟩, hx_Ioo⟩
    have hS_null : volume S_bad = 0 := measure_mono_null hS_sub hU_null
    set M₃ : ℝ := E₃.toReal
    have hM₃_nn : 0 ≤ M₃ := ENNReal.toReal_nonneg
    have hof₃ : ENNReal.ofReal M₃ = E₃ := ENNReal.ofReal_toReal hE₃_ne
    have hae_bd : ∀ᵐ s : UnitAddCircle ∂volume, (AddCircle.toCircle s : ℂ) ≠ 1 →
        ∀ N : ℕ, (∑ k ∈ Finset.range N,
          f₃ ((cayley (AddCircle.toCircle s : ℂ)).im) k) ≤ M₃ := by
      filter_upwards [compl_mem_ae_iff.mpr hS_null] with s hs hne1 N
      have hnot_E : (cayley (AddCircle.toCircle s : ℂ)).im ∉ E := fun hm ↦ hs ⟨hne1, hm⟩
      have hnot_B₀ : (cayley (AddCircle.toCircle s : ℂ)).im ∉ B₀ := fun hm ↦ hnot_E (hB₀_sub hm)
      have hF_le : F ((cayley (AddCircle.toCircle s : ℂ)).im) ≤ E₃ :=
        not_lt.mp hnot_B₀
      have hfin_le : ENNReal.ofReal (∑ k ∈ Finset.range N,
          f₃ ((cayley (AddCircle.toCircle s : ℂ)).im) k) ≤ E₃ := by
        rw [ENNReal.ofReal_sum_of_nonneg fun k _ ↦ abs_nonneg _]
        exact (sum_le_tsum (Finset.range N)).trans hF_le
      have htr := ENNReal.toReal_mono hE₃_ne hfin_le
      rwa [ENNReal.toReal_ofReal (Finset.sum_nonneg fun k _ ↦ abs_nonneg _)] at htr
    have hreal_ineq := norm_sub_blaschkeInner_le_of_ae_unitAddCircle hα hβ hα0 hβ0
      hsum₁ hsum₂ hM₃_nn hae_bd
    have htsum₁_nn : 0 ≤ ∑' n : ℕ, f₁ n := tsum_nonneg fun _ ↦ abs_nonneg _
    have htsum₂_nn : 0 ≤ ∑' n : ℕ, f₂ n := tsum_nonneg fun _ ↦ abs_nonneg _
    calc ENNReal.ofReal ‖(blaschkeInner 1 hα : InnerFunctionSpace).1 -
            (blaschkeInner 1 hβ : InnerFunctionSpace).1‖
        ≤ ENNReal.ofReal ((∑' n : ℕ, f₁ n) + 2 * (∑' n : ℕ, f₂ n) + 2 * M₃) :=
          ENNReal.ofReal_le_ofReal hreal_ineq
      _ = ENNReal.ofReal (∑' n : ℕ, f₁ n) + 2 * ENNReal.ofReal (∑' n : ℕ, f₂ n) +
            2 * ENNReal.ofReal M₃ := by
          rw [ENNReal.ofReal_add (by positivity) (by positivity),
            ENNReal.ofReal_add htsum₁_nn (by positivity),
            ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_mul zero_le_two,
            ENNReal.ofReal_ofNat]
      _ = S₁ + 2 * S₂ + 2 * E₃ := by rw [hof₁, hof₂, hof₃]

/-! ### 2. Canonical Boundary Vertex and Cayley Zero-Shift Path for General `IsFineZeroSeq` -/

/-- Canonical boundary limit vertex $\xi = \lim_{n \to \infty} z_n \in \mathbb{C}$ of a sequence
$z : \mathbb{N} \to \mathbb{C}$. -/
noncomputable def fineVertex (z : ℕ → ℂ) : ℂ := limUnder atTop z

/-- Explicit definition of `fineVertex`. -/
theorem fineVertex_def (z : ℕ → ℂ) : fineVertex z = limUnder atTop z := rfl

/-- Canonical Cayley zero-shift path $\alpha_n(t)$ associated to $z : \mathbb{N} \to \mathbb{C}$
with respect to its limit vertex `fineVertex z`, satisfying
$\varphi_\xi(\alpha_n(t)) = (1 - t)\varphi_\xi(z_n) + t\varphi_\xi(z_{n+1})$. -/
noncomputable def cayleyZeroPath (z : ℕ → ℂ) (t : ℝ) (n : ℕ) : ℂ :=
  cayleyInterpAt (fineVertex z) (z n) (z (n + 1)) t

/-- Function-level formula for `cayleyZeroPath` in terms of `cayleyInterpSeq`. -/
theorem cayleyZeroPath_def (z : ℕ → ℂ) :
    cayleyZeroPath z = cayleyInterpSeq (fineVertex z) z := rfl

/-- Pointwise evaluation of `cayleyZeroPath`. -/
@[simp, grind =]
theorem cayleyZeroPath_apply (z : ℕ → ℂ) (t : ℝ) (n : ℕ) :
    cayleyZeroPath z t n = cayleyInterpAt (fineVertex z) (z n) (z (n + 1)) t := rfl

private lemma tendsto_and_fineVertex_eq_of_norm_sub {z : ℕ → ℂ} {ξ : ℂ}
    (htend : Tendsto (fun n ↦ ‖ξ - z n‖) atTop (𝓝 0)) :
    Tendsto z atTop (𝓝 ξ) ∧ fineVertex z = ξ := by
  have ht : Tendsto z atTop (𝓝 ξ) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simpa only [norm_sub_rev] using htend
  exact ⟨ht, ht.limUnder_eq⟩

/-- Every fine zero sequence $z$ converges to `fineVertex z` as $n \to \infty$. -/
theorem tendsto_fineVertex_of_isFineZeroSeq {z : ℕ → ℂ} (hz : IsFineZeroSeq z) :
    Tendsto z atTop (𝓝 (fineVertex z)) := by
  rcases hz with ⟨ξ, _, _, _, _, _, _, _, _, _, htend, _, _, _, _, _, _⟩
  obtain ⟨ht, hξ_eq⟩ := tendsto_and_fineVertex_eq_of_norm_sub htend
  exact hξ_eq ▸ ht

/-- For any fine zero sequence $z$, its canonical vertex `fineVertex z` lies on the unit circle
$\| \mathrm{fineVertex}\,z \| = 1$. -/
theorem norm_fineVertex_of_isFineZeroSeq {z : ℕ → ℂ} (hz : IsFineZeroSeq z) :
    ‖fineVertex z‖ = 1 := by
  rcases hz with ⟨ξ, _, _, _, hξ, _, _, _, _, _, htend, _, _, _, _, _, _⟩
  rw [(tendsto_and_fineVertex_eq_of_norm_sub htend).2]
  exact hξ

/-- If $z$ is fine at vertex $1$ (`IsFineZeroSeqAtOne z`), then `fineVertex z = 1`. -/
theorem fineVertex_eq_one_of_isFineZeroSeqAtOne {z : ℕ → ℂ} (hz : IsFineZeroSeqAtOne z) :
    fineVertex z = 1 := by
  rcases hz with ⟨_, _, _, _, _, _, _, _, htend, _, _, _, _, _⟩
  exact (tendsto_and_fineVertex_eq_of_norm_sub htend).2

/-- When $z$ satisfies `IsFineZeroSeqAtOne`, `cayleyZeroPath z t n` coincides with
`cayleyInterp (z n) (z (n + 1)) t`. -/
theorem cayleyZeroPath_eq_cayleyInterp_of_isFineZeroSeqAtOne {z : ℕ → ℂ}
    (hz : IsFineZeroSeqAtOne z) (t : ℝ) (n : ℕ) :
    cayleyZeroPath z t n = cayleyInterp (z n) (z (n + 1)) t := by
  rw [cayleyZeroPath_apply, fineVertex_eq_one_of_isFineZeroSeqAtOne hz, ← cayleyInterp_def]

/-- Rotational reduction at the canonical vertex: if $z$ satisfies `IsFineZeroSeq`, then
$n \mapsto \overline{\mathrm{fineVertex}\,z} \cdot z_n$ satisfies `IsFineZeroSeqAtOne`. -/
theorem isFineZeroSeqAtOne_conj_fineVertex_mul {z : ℕ → ℂ} (hz : IsFineZeroSeq z) :
    IsFineZeroSeqAtOne (fun n ↦ starRingEnd ℂ (fineVertex z) * z n) := by
  obtain ⟨u, hz'⟩ := exists_rot_isFineZeroSeqAtOne hz
  have ht1 : Tendsto (fun n ↦ starRingEnd ℂ (u : ℂ) * z n) atTop (𝓝 1) := by
    rcases hz' with ⟨_, _, _, _, _, _, _, _, htend, _, _, _, _, _⟩
    exact (tendsto_and_fineVertex_eq_of_norm_sub htend).1
  have hcancel : ∀ n, (u : ℂ) * (starRingEnd ℂ (u : ℂ) * z n) = z n := fun n ↦ by
    rw [← mul_assoc, Complex.mul_conj', Circle.norm_coe, Complex.ofReal_one, one_pow, one_mul]
  have htz : Tendsto z atTop (𝓝 (u : ℂ)) := by
    simpa only [hcancel, mul_one] using ht1.const_mul (u : ℂ)
  have hv_eq : fineVertex z = (u : ℂ) := htz.limUnder_eq
  rwa [hv_eq]

/-- Rotational factorization $\alpha_n(t) = \xi \cdot \mathrm{cayleyInterp}(\bar{\xi} z_n,
\bar{\xi} z_{n+1}, t)$ with $\xi = \mathrm{fineVertex}\,z$ for any fine zero sequence $z$. -/
theorem cayleyZeroPath_eq_fineVertex_mul {z : ℕ → ℂ} (hz : IsFineZeroSeq z) (t : ℝ) (n : ℕ) :
    cayleyZeroPath z t n =
      fineVertex z * cayleyInterp (starRingEnd ℂ (fineVertex z) * z n)
        (starRingEnd ℂ (fineVertex z) * z (n + 1)) t :=
  cayleyInterpAt_eq_mul_cayleyInterp (norm_fineVertex_of_isFineZeroSeq hz) (z n) (z (n + 1)) t

/-- For any fine zero sequence $z$ and $t \in [0, 1]$, every point `cayleyZeroPath z t n` lies in
the open unit disk $B(0, 1)$. -/
theorem cayleyZeroPath_mem_ball {z : ℕ → ℂ} (hz : IsFineZeroSeq z) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) (n : ℕ) :
    cayleyZeroPath z t n ∈ ball (0 : ℂ) 1 := by
  have hz' := isFineZeroSeqAtOne_conj_fineVertex_mul hz
  rcases hz' with ⟨_, _, _, _, _, _, hmem', _, _, _, _, _, _, _⟩
  rw [cayleyZeroPath_eq_fineVertex_mul hz, mem_ball_zero_iff, norm_mul,
    norm_fineVertex_of_isFineZeroSeq hz, one_mul]
  exact mem_ball_zero_iff.mp (cayleyInterp_mem_ball (hmem' n).1 (hmem' (n + 1)).1 ht)

/-- Left endpoint identity `cayleyZeroPath z 0 n = z n` for any fine zero sequence $z$. -/
theorem cayleyZeroPath_zero {z : ℕ → ℂ} (hz : IsFineZeroSeq z) (n : ℕ) :
    cayleyZeroPath z 0 n = z n := by
  have hz' := isFineZeroSeqAtOne_conj_fineVertex_mul hz
  rcases hz' with ⟨_, _, _, _, _, _, hmem', _, _, _, _, _, _, _⟩
  rw [cayleyZeroPath_eq_fineVertex_mul hz, cayleyInterp_zero (hmem' n).1, ← mul_assoc,
    Complex.mul_conj', norm_fineVertex_of_isFineZeroSeq hz, Complex.ofReal_one, one_pow, one_mul]

/-- Right endpoint identity `cayleyZeroPath z 1 n = z (n + 1)` for any fine zero sequence $z$. -/
theorem cayleyZeroPath_one {z : ℕ → ℂ} (hz : IsFineZeroSeq z) (n : ℕ) :
    cayleyZeroPath z 1 n = z (n + 1) := by
  have hz' := isFineZeroSeqAtOne_conj_fineVertex_mul hz
  rcases hz' with ⟨_, _, _, _, _, _, hmem', _, _, _, _, _, _, _⟩
  rw [cayleyZeroPath_eq_fineVertex_mul hz, cayleyInterp_one (hmem' (n + 1)).1, ← mul_assoc,
    Complex.mul_conj', norm_fineVertex_of_isFineZeroSeq hz, Complex.ofReal_one, one_pow, one_mul]

/-! ### 3. General-Vertex and $\widetilde{\mathcal{H}}_{SC}$ Argument-Series Bounds -/

private lemma abs_arg_div_symm' (x y : ℂ) :
    |Complex.arg (x / y)| = |Complex.arg (y / x)| := by
  rw [← inv_div y x]
  by_cases hz : y / x = 0
  · rw [hz]; simp
  · rw [Complex.arg_inv]; split_ifs with hpi
    · rw [hpi]
    · rw [abs_neg]

private lemma abs_arg_div_le_pi_div_mul_norm_sub {u v : ℂ} {r : ℝ}
    (hr : 0 < r) (hu : r ≤ ‖u‖) (hv : r ≤ ‖v‖) :
    |Complex.arg (u / v)| ≤ (Real.pi / r) * ‖u - v‖ := by
  have hu0 : u ≠ 0 := norm_pos_iff.mp (hr.trans_le hu)
  have hv0 : v ≠ 0 := norm_pos_iff.mp (hr.trans_le hv)
  rcases lt_or_ge ‖u - v‖ r with hlt | hge
  · calc |Complex.arg (u / v)|
        ≤ (Real.pi / 2) * (‖u - v‖ / ‖u‖) :=
          abs_arg_div_le_pi_div_two_mul_norm_sub hu0 hv0 (hlt.trans_le hv)
      _ ≤ (Real.pi / 2) * (‖u - v‖ / r) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (norm_nonneg _) hr hu)
            (by positivity)
      _ ≤ (Real.pi / r) * ‖u - v‖ := by
          have hrew : (Real.pi / 2) * (‖u - v‖ / r) = ((Real.pi / r) * ‖u - v‖) / 2 := by ring
          rw [hrew]
          have hnn : 0 ≤ (Real.pi / r) * ‖u - v‖ := by positivity
          linarith
  · calc |Complex.arg (u / v)|
        ≤ Real.pi := Complex.abs_arg_le_pi _
      _ = (Real.pi / r) * r := by rw [div_mul_cancel₀ _ hr.ne']
      _ ≤ (Real.pi / r) * ‖u - v‖ :=
          mul_le_mul_of_nonneg_left hge (div_nonneg Real.pi_pos.le hr.le)

private lemma summable_and_tsum_shift_le {f : ℕ → ℝ} {B : ℝ} (d : ℕ)
    (hf_nn : ∀ n, 0 ≤ f n) (hf_sum : Summable f) (hf_le : (∑' n, f n) ≤ B) :
    Summable (fun k ↦ f (k + d)) ∧ (∑' k, f (k + d)) ≤ B := by
  have hsub : Summable (fun k ↦ f (k + d)) := (summable_nat_add_iff d).mpr hf_sum
  refine ⟨hsub, ?_⟩
  have hsplit := hf_sum.sum_add_tsum_nat_add d
  have hfin_nn : 0 ≤ ∑ i ∈ Finset.range d, f i := Finset.sum_nonneg fun i _ ↦ hf_nn i
  linarith

private lemma fineVertex_rot_data {z : ℕ → ℂ} (hz : IsFineZeroSeq z) :
    ‖fineVertex z‖ = 1 ∧ fineVertex z ≠ 0 ∧
      IsFineZeroSeqAtOne (fun n ↦ starRingEnd ℂ (fineVertex z) * z n) :=
  let hξ_norm := norm_fineVertex_of_isFineZeroSeq hz
  ⟨hξ_norm, norm_ne_zero_iff.mp (hξ_norm.trans_ne one_ne_zero),
    isFineZeroSeqAtOne_conj_fineVertex_mul hz⟩

/-- Uniform tail zero-ratio argument series bound for any fine zero sequence $z$: there exist a
positive integer $N_1 > 0$ and $K_1 > 0$ such that $\alpha_n(t) \neq 0$ for all $n \ge N_1$ and
$t \in [0, 1]$, and for all $t, t' \in [0, 1]$,
$$\sum_{k=0}^\infty
  \left|\mathrm{arg}\frac{\alpha_{k + N_1}(t)}{\alpha_{k + N_1}(t')}\right|
  \le K_1 |t' - t|.$$ -/
theorem prop1_of_isFineZeroSeq {z : ℕ → ℂ} (hz : IsFineZeroSeq z) :
    ∃ (N₁ : ℕ) (K₁ : ℝ), 0 < N₁ ∧ 0 < K₁ ∧
      (∀ n ≥ N₁, ∀ t ∈ Set.Icc (0 : ℝ) 1, cayleyZeroPath z t n ≠ 0) ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ t' ∈ Set.Icc (0 : ℝ) 1,
        Summable (fun k : ℕ ↦
          |Complex.arg (cayleyZeroPath z t (k + N₁) / cayleyZeroPath z t' (k + N₁))|) ∧
        (∑' k : ℕ,
          |Complex.arg (cayleyZeroPath z t (k + N₁) / cayleyZeroPath z t' (k + N₁))|) ≤
          K₁ * |t' - t| := by
  obtain ⟨_, hξ0, hz'⟩ := fineVertex_rot_data hz
  set ξ : ℂ := fineVertex z
  set z' : ℕ → ℂ := fun n ↦ starRingEnd ℂ ξ * z n
  obtain ⟨M₁, K₁, hK₁_pos, hα'_ne0, hP1⟩ := prop1_arg_zero_ratio_tsum_le hz'
  set N₁ : ℕ := max M₁ 1
  have hN₁_pos : 0 < N₁ := lt_of_lt_of_le zero_lt_one (le_max_right M₁ 1)
  have hM₁_le : M₁ ≤ N₁ := le_max_left M₁ 1
  refine ⟨N₁, K₁, hN₁_pos, hK₁_pos, ?_, ?_⟩
  · intro n hn t ht
    rw [cayleyZeroPath_eq_fineVertex_mul hz]
    exact mul_ne_zero hξ0 (hα'_ne0 n (hM₁_le.trans hn) t ht)
  · intro t ht t' ht'
    obtain ⟨hs_full, hle_full⟩ := hP1 t ht t' ht'
    obtain ⟨hs_sh, hle_sh⟩ :=
      summable_and_tsum_shift_le (N₁ - M₁) (fun _ ↦ abs_nonneg _) hs_full hle_full
    have hfun_eq : (fun k : ℕ ↦
        |Complex.arg (cayleyZeroPath z t (k + N₁) / cayleyZeroPath z t' (k + N₁))|) =
        fun k : ℕ ↦ |Complex.arg
          (cayleyInterp (z' (k + (N₁ - M₁) + M₁)) (z' (k + (N₁ - M₁) + M₁ + 1)) t /
            cayleyInterp (z' (k + (N₁ - M₁) + M₁)) (z' (k + (N₁ - M₁) + M₁ + 1)) t')| := by
      ext k
      rw [cayleyZeroPath_eq_fineVertex_mul hz, cayleyZeroPath_eq_fineVertex_mul hz,
        mul_div_mul_left _ _ hξ0]
      dsimp only [z']
      rw [show k + (N₁ - M₁) + M₁ = k + N₁ by omega]
    rw [hfun_eq]
    exact ⟨hs_sh, hle_sh⟩

/-- Uniform tail zero-ratio argument series bound for every Blaschke product
$B \in \widetilde{\mathcal{H}}_{SC}$ along its fine zero sequence and canonical Cayley zero-shift
path $\alpha_n(t)$. -/
theorem prop1_of_memFineStripConeClass {B : InnerFunctionSpace} (hB : MemFineStripConeClass B) :
    ∃ (z : ℕ → ℂ) (N₁ : ℕ) (K₁ : ℝ),
      IsBlaschkeProductWithZeros B z ∧ IsFineZeroSeq z ∧ 0 < N₁ ∧ 0 < K₁ ∧
        (∀ n ≥ N₁, ∀ t ∈ Set.Icc (0 : ℝ) 1, cayleyZeroPath z t n ≠ 0) ∧
        ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ t' ∈ Set.Icc (0 : ℝ) 1,
          Summable (fun k : ℕ ↦
            |Complex.arg (cayleyZeroPath z t (k + N₁) / cayleyZeroPath z t' (k + N₁))|) ∧
          (∑' k : ℕ,
            |Complex.arg (cayleyZeroPath z t (k + N₁) / cayleyZeroPath z t' (k + N₁))|) ≤
            K₁ * |t' - t| := by
  obtain ⟨z, hBz, hz⟩ := hB
  obtain ⟨N₁, K₁, hN₁, hK₁, hne, hbd⟩ := prop1_of_isFineZeroSeq hz
  exact ⟨z, N₁, K₁, hBz, hz, hN₁, hK₁, hne, hbd⟩

private lemma cayley_sub_cayley_div_eq {a b ζ : ℂ}
    (ha : a ∈ ball (0 : ℂ) 1) (hb : b ∈ ball (0 : ℂ) 1)
    (hζ_norm : ‖ζ‖ = 1) (hζ1 : ζ ≠ 1) :
    (cayley a - cayley ζ) / (cayley b - cayley ζ) =
      ((a - ζ) / (b - ζ)) * ((1 - b) / (1 - a)) ∧
    (a - ζ) / (b - ζ) =
      ((cayley a - cayley ζ) / (cayley b - cayley ζ)) * ((1 - a) / (1 - b)) := by
  have ha1 : 1 - a ≠ 0 := sub_ne_zero_of_norm_eq_one_of_mem_ball norm_one ha
  have hb1 : 1 - b ≠ 0 := sub_ne_zero_of_norm_eq_one_of_mem_ball norm_one hb
  have hζ1' : 1 - ζ ≠ 0 := sub_ne_zero.mpr hζ1.symm
  have haζ : a - ζ ≠ 0 := sub_ne_zero.mpr fun h ↦ by
    have hlt := mem_ball_zero_iff.mp ha; rw [h, hζ_norm] at hlt; exact lt_irrefl 1 hlt
  have hbζ : b - ζ ≠ 0 := sub_ne_zero.mpr fun h ↦ by
    have hlt := mem_ball_zero_iff.mp hb; rw [h, hζ_norm] at hlt; exact lt_irrefl 1 hlt
  have hcay_a : cayley a - cayley ζ = 2 * (a - ζ) / ((1 - a) * (1 - ζ)) := by
    rw [cayley_apply, cayley_apply]; field_simp [ha1, hζ1']; ring
  have hcay_b : cayley b - cayley ζ = 2 * (b - ζ) / ((1 - b) * (1 - ζ)) := by
    rw [cayley_apply, cayley_apply]; field_simp [hb1, hζ1']; ring
  rw [hcay_a, hcay_b]
  exact ⟨by field_simp [ha1, hb1, hζ1', haζ, hbζ],
    by field_simp [ha1, hb1, hζ1', haζ, hbζ]⟩

private lemma one_sub_cayleyInterp_head_arg_le {a b : ℂ}
    (ha : a ∈ ball (0 : ℂ) 1) (hb : b ∈ ball (0 : ℂ) 1)
    {t t' : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (ht' : t' ∈ Set.Icc (0 : ℝ) 1) :
    |Complex.arg (((1 : ℂ) - cayleyInterp a b t) / ((1 : ℂ) - cayleyInterp a b t'))| ≤
      (Real.pi * ‖cayley b - cayley a‖) * |t' - t| := by
  set wt : ℂ := cayley (cayleyInterp a b t) + 1
  set wt' : ℂ := cayley (cayleyInterp a b t') + 1
  have hwt_ge1 : 1 ≤ ‖wt‖ := by
    have hpos : 0 < (cayley (cayleyInterp a b t)).re :=
      (bijOn_cayleyAt_ball norm_one).mapsTo (cayleyInterp_mem_ball ha hb ht)
    have hre1 : 1 ≤ wt.re := by
      dsimp only [wt]; simp only [Complex.add_re, Complex.one_re]; linarith
    exact hre1.trans ((le_abs_self _).trans (Complex.abs_re_le_norm wt))
  have hwt'_ge1 : 1 ≤ ‖wt'‖ := by
    have hpos : 0 < (cayley (cayleyInterp a b t')).re :=
      (bijOn_cayleyAt_ball norm_one).mapsTo (cayleyInterp_mem_ball ha hb ht')
    have hre1 : 1 ≤ wt'.re := by
      dsimp only [wt']; simp only [Complex.add_re, Complex.one_re]; linarith
    exact hre1.trans ((le_abs_self _).trans (Complex.abs_re_le_norm wt'))
  have hwt_ne : wt ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans_le hwt_ge1)
  have hwt'_ne : wt' ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans_le hwt'_ge1)
  rw [one_sub_cayleyInterp ha hb ht, one_sub_cayleyInterp ha hb ht']
  change |Complex.arg ((2 / wt) / (2 / wt'))| ≤ _
  have hdiv : (2 / wt) / (2 / wt') = wt' / wt := by field_simp [hwt_ne, hwt'_ne]
  have hdiff : wt' - wt = ((t' - t : ℝ) : ℂ) * (cayley b - cayley a) := by
    dsimp only [wt, wt']
    rw [cayley_cayleyInterp ha hb ht, cayley_cayleyInterp ha hb ht']
    push_cast; ring
  rw [hdiv]
  calc |Complex.arg (wt' / wt)|
      ≤ (Real.pi / 1) * ‖wt' - wt‖ :=
        abs_arg_div_le_pi_div_mul_norm_sub zero_lt_one hwt'_ge1 hwt_ge1
    _ = (Real.pi * ‖cayley b - cayley a‖) * |t' - t| := by
        rw [hdiff, norm_mul, Complex.norm_real, Real.norm_eq_abs]; ring

private lemma prop3_full_of_isFineZeroSeqAtOne {z : ℕ → ℂ} (hz : IsFineZeroSeqAtOne z) :
    ∃ (N₃ : ℕ) (K₃ : ℝ), 0 < N₃ ∧ 0 < K₃ ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ t' ∈ Set.Icc (0 : ℝ) 1,
        Summable (fun n : ℕ ↦ |Complex.arg
          (((1 : ℂ) - cayleyInterp (z n) (z (n + 1)) t) /
            ((1 : ℂ) - cayleyInterp (z n) (z (n + 1)) t'))|) ∧
        (∑' n : ℕ, |Complex.arg
          (((1 : ℂ) - cayleyInterp (z n) (z (n + 1)) t) /
            ((1 : ℂ) - cayleyInterp (z n) (z (n + 1)) t'))|) ≤ K₃ * |t' - t| := by
  obtain ⟨M₃, K_tail, hK_tail_pos, htail⟩ := prop3_arg_one_sub_ratio_tsum_le hz
  rcases hz with ⟨_, _, _, _, _, _, hmem, _, _, _, _, _, _, _⟩
  have hball : ∀ n, z n ∈ ball (0 : ℂ) 1 := fun n ↦ (hmem n).1
  set K_head : ℝ :=
    ∑ n ∈ Finset.range M₃, Real.pi * ‖cayley (z (n + 1)) - cayley (z n)‖
  have hK_head_nn : 0 ≤ K_head :=
    Finset.sum_nonneg fun n _ ↦ mul_nonneg Real.pi_pos.le (norm_nonneg _)
  set K₃ : ℝ := K_head + K_tail
  refine ⟨max M₃ 1, K₃, lt_of_lt_of_le zero_lt_one (le_max_right M₃ 1), by positivity,
    fun t ht t' ht' ↦ ?_⟩
  obtain ⟨hs_tail, hle_tail⟩ := htail t ht t' ht'
  set f : ℕ → ℝ := fun n ↦ |Complex.arg
    (((1 : ℂ) - cayleyInterp (z n) (z (n + 1)) t) /
      ((1 : ℂ) - cayleyInterp (z n) (z (n + 1)) t'))|
  have hf_sum : Summable f := (summable_nat_add_iff M₃).mp hs_tail
  refine ⟨hf_sum, ?_⟩
  have hhead_le : ∑ n ∈ Finset.range M₃, f n ≤ K_head * |t' - t| := by
    calc ∑ n ∈ Finset.range M₃, f n
        ≤ ∑ n ∈ Finset.range M₃,
            (Real.pi * ‖cayley (z (n + 1)) - cayley (z n)‖) * |t' - t| :=
          Finset.sum_le_sum fun n _ ↦
            one_sub_cayleyInterp_head_arg_le (hball n) (hball (n + 1)) ht ht'
      _ = K_head * |t' - t| := (Finset.sum_mul _ _ _).symm
  have hsplit := hf_sum.sum_add_tsum_nat_add M₃
  dsimp only [K₃]
  linarith

private lemma prop2_full_of_isFineZeroSeqAtOne {z : ℕ → ℂ} (hz : IsFineZeroSeqAtOne z) :
    ∃ K₂ : ℝ, 0 < K₂ ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ t' ∈ Set.Icc (0 : ℝ) 1, ∀ y : ℝ,
        Summable (fun n : ℕ ↦ |Complex.arg
          ((cayley (cayleyInterp (z n) (z (n + 1)) t) - Complex.I * (y : ℂ)) /
            (cayley (cayleyInterp (z n) (z (n + 1)) t') - Complex.I * (y : ℂ)))|) ∧
        (∑' n : ℕ, |Complex.arg
          ((cayley (cayleyInterp (z n) (z (n + 1)) t) - Complex.I * (y : ℂ)) /
            (cayley (cayleyInterp (z n) (z (n + 1)) t') - Complex.I * (y : ℂ)))|) ≤
          K₂ * |t' - t| := by
  obtain ⟨M₂, K_tail, hK_tail_pos, htail⟩ := prop2_arg_cayley_sub_tsum_le hz
  rcases hz with ⟨_, _, _, _, _, _, hmem, _, _, _, _, hmono, _, _⟩
  have hball : ∀ n, z n ∈ ball (0 : ℂ) 1 := fun n ↦ (hmem n).1
  have hre_pos : ∀ n, 0 < (cayley (z n)).re := fun n ↦
    (bijOn_cayleyAt_ball norm_one).mapsTo (hball n)
  let c_head : ℕ → ℝ := fun n ↦
    (Real.pi / (cayley (z n)).re) * ‖cayley (z (n + 1)) - cayley (z n)‖
  set K_head : ℝ := ∑ n ∈ Finset.range M₂, c_head n
  have hK_head_nn : 0 ≤ K_head := Finset.sum_nonneg fun n _ ↦ by
    dsimp only [c_head]
    exact mul_nonneg (div_nonneg Real.pi_pos.le (hre_pos n).le) (norm_nonneg _)
  set K₂ : ℝ := K_head + K_tail
  refine ⟨K₂, by dsimp only [K₂]; positivity, fun t ht t' ht' y ↦ ?_⟩
  obtain ⟨hs_tail, hle_tail⟩ := htail t ht t' ht' y
  set f : ℕ → ℝ := fun n ↦ |Complex.arg
    ((cayley (cayleyInterp (z n) (z (n + 1)) t) - Complex.I * (y : ℂ)) /
      (cayley (cayleyInterp (z n) (z (n + 1)) t') - Complex.I * (y : ℂ)))|
  have hf_sum : Summable f := (summable_nat_add_iff M₂).mp hs_tail
  refine ⟨hf_sum, ?_⟩
  have hhead_term : ∀ n, f n ≤ c_head n * |t' - t| := fun n ↦ by
    have hge : ∀ s ∈ Set.Icc (0 : ℝ) 1,
        (cayley (z n)).re ≤ ‖cayley (cayleyInterp (z n) (z (n + 1)) s) - Complex.I * (y : ℂ)‖ := by
      intro s hs
      have hre_le : (cayley (z n)).re ≤ (cayley (cayleyInterp (z n) (z (n + 1)) s)).re := by
        rw [cayley_cayleyInterp (hball n) (hball (n + 1)) hs, Complex.add_re,
          Complex.re_ofReal_mul, Complex.re_ofReal_mul]
        nlinarith [hmono (Nat.lt_succ_self n), hs.1, hs.2]
      have hre_sub : (cayley (cayleyInterp (z n) (z (n + 1)) s) - Complex.I * (y : ℂ)).re =
          (cayley (cayleyInterp (z n) (z (n + 1)) s)).re := by
        simp only [Complex.sub_re, Complex.mul_re, Complex.I_re, Complex.I_im,
          Complex.ofReal_re, Complex.ofReal_im, zero_mul, mul_zero, sub_zero]
      calc (cayley (z n)).re
          ≤ (cayley (cayleyInterp (z n) (z (n + 1)) s) - Complex.I * (y : ℂ)).re := by
            rw [hre_sub]; exact hre_le
        _ ≤ |(cayley (cayleyInterp (z n) (z (n + 1)) s) - Complex.I * (y : ℂ)).re| :=
            le_abs_self _
        _ ≤ ‖cayley (cayleyInterp (z n) (z (n + 1)) s) - Complex.I * (y : ℂ)‖ :=
            Complex.abs_re_le_norm _
    have hdiff : (cayley (cayleyInterp (z n) (z (n + 1)) t) - Complex.I * (y : ℂ)) -
        (cayley (cayleyInterp (z n) (z (n + 1)) t') - Complex.I * (y : ℂ)) =
        ((t - t' : ℝ) : ℂ) * (cayley (z (n + 1)) - cayley (z n)) := by
      rw [cayley_cayleyInterp (hball n) (hball (n + 1)) ht,
        cayley_cayleyInterp (hball n) (hball (n + 1)) ht']
      push_cast; ring
    calc f n
        ≤ (Real.pi / (cayley (z n)).re) *
            ‖(cayley (cayleyInterp (z n) (z (n + 1)) t) - Complex.I * (y : ℂ)) -
              (cayley (cayleyInterp (z n) (z (n + 1)) t') - Complex.I * (y : ℂ))‖ :=
          abs_arg_div_le_pi_div_mul_norm_sub (hre_pos n) (hge t ht) (hge t' ht')
      _ = c_head n * |t' - t| := by
          rw [hdiff, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
          dsimp only [c_head]; ring
  have hhead_le : ∑ n ∈ Finset.range M₂, f n ≤ K_head * |t' - t| := by
    calc ∑ n ∈ Finset.range M₂, f n
        ≤ ∑ n ∈ Finset.range M₂, c_head n * |t' - t| :=
          Finset.sum_le_sum fun n _ ↦ hhead_term n
      _ = K_head * |t' - t| := (Finset.sum_mul _ _ _).symm
  have hsplit := hf_sum.sum_add_tsum_nat_add M₂
  dsimp only [K₂]
  linarith

/-- Full boundary-complement argument series bound for any fine zero sequence $z$: there exist a
positive integer $N_3 > 0$ and $K_3 > 0$ such that for all $t, t' \in [0, 1]$,
$$\sum_{n=0}^\infty
  \left|\mathrm{arg}\frac{1 - \alpha_n(t)}{1 - \alpha_n(t')}\right|
  \le K_3 |t' - t|.$$ -/
theorem prop3_of_isFineZeroSeq {z : ℕ → ℂ} (hz : IsFineZeroSeq z) :
    ∃ (N₃ : ℕ) (K₃ : ℝ), 0 < N₃ ∧ 0 < K₃ ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ t' ∈ Set.Icc (0 : ℝ) 1,
        Summable (fun n : ℕ ↦
          |Complex.arg (((1 : ℂ) - cayleyZeroPath z t n) / ((1 : ℂ) - cayleyZeroPath z t' n))|) ∧
        (∑' n : ℕ,
          |Complex.arg (((1 : ℂ) - cayleyZeroPath z t n) / ((1 : ℂ) - cayleyZeroPath z t' n))|) ≤
          K₃ * |t' - t| := by
  obtain ⟨hξ_norm, hξ0, hz'⟩ := fineVertex_rot_data hz
  set ξ : ℂ := fineVertex z
  set z' : ℕ → ℂ := fun n ↦ starRingEnd ℂ ξ * z n
  obtain ⟨N₃', K₃', hN₃'_pos, hK₃'_pos, hP3'⟩ := prop3_full_of_isFineZeroSeqAtOne hz'
  by_cases hξ1 : ξ = 1
  · refine ⟨N₃', K₃', hN₃'_pos, hK₃'_pos, fun t ht t' ht' ↦ ?_⟩
    have hpath_eq : ∀ s n, cayleyZeroPath z s n = cayleyInterp (z' n) (z' (n + 1)) s := by
      intro s n
      rw [cayleyZeroPath_eq_fineVertex_mul hz]
      change ξ * cayleyInterp (z' n) (z' (n + 1)) s = _
      rw [hξ1, one_mul]
    simp_rw [hpath_eq]
    exact hP3' t ht t' ht'
  · obtain ⟨K₂', hK₂'_pos, hP2'⟩ := prop2_full_of_isFineZeroSeqAtOne hz'
    rcases hz' with ⟨_, _, _, _, _, _, hmem', _, _, _, _, _, _, _⟩
    have hball' : ∀ n, z' n ∈ ball (0 : ℂ) 1 := fun n ↦ (hmem' n).1
    set ζ₀ : ℂ := starRingEnd ℂ ξ
    have hζ₀_norm : ‖ζ₀‖ = 1 := by rw [Complex.norm_conj, hξ_norm]
    have hζ₀1 : ζ₀ ≠ 1 := fun h1 ↦ hξ1 <| by
      have h := congrArg (starRingEnd ℂ) h1
      simpa only [ζ₀, RingHomCompTriple.comp_apply, RingHom.id_apply, map_one] using h
    set y₀ : ℝ := (cayley ζ₀).im
    have hcay_ζ₀ : cayley ζ₀ = Complex.I * (y₀ : ℂ) := by
      have hre0 : (cayley ζ₀).re = 0 := by
        have h := re_cayleyAt (z := ζ₀) norm_one
        change (cayley ζ₀).re = (1 - ‖ζ₀‖ ^ 2) / ‖(1 : ℂ) - ζ₀‖ ^ 2 at h
        rw [hζ₀_norm, one_pow, sub_self, zero_div] at h; exact h
      exact Complex.ext (by rw [hre0]; simp) (by simp [y₀])
    refine ⟨1, K₂' + K₃', zero_lt_one, by positivity, fun t ht t' ht' ↦ ?_⟩
    obtain ⟨hs2, hle2⟩ := hP2' t ht t' ht' y₀
    obtain ⟨hs3, hle3⟩ := hP3' t ht t' ht'
    have hterm_le : ∀ n : ℕ,
        |Complex.arg (((1 : ℂ) - cayleyZeroPath z t n) / ((1 : ℂ) - cayleyZeroPath z t' n))| ≤
          |Complex.arg
            ((cayley (cayleyInterp (z' n) (z' (n + 1)) t) - Complex.I * (y₀ : ℂ)) /
              (cayley (cayleyInterp (z' n) (z' (n + 1)) t') - Complex.I * (y₀ : ℂ)))| +
          |Complex.arg
            (((1 : ℂ) - cayleyInterp (z' n) (z' (n + 1)) t) /
              ((1 : ℂ) - cayleyInterp (z' n) (z' (n + 1)) t'))| := by
      intro n
      have ha' := cayleyInterp_mem_ball (hball' n) (hball' (n + 1)) ht
      have hb' := cayleyInterp_mem_ball (hball' n) (hball' (n + 1)) ht'
      have hξζ₀ : ξ * ζ₀ = 1 := by
        dsimp only [ζ₀]; rw [Complex.mul_conj', hξ_norm, Complex.ofReal_one, one_pow]
      have hrot : ((1 : ℂ) - cayleyZeroPath z t n) / ((1 : ℂ) - cayleyZeroPath z t' n) =
          (cayleyInterp (z' n) (z' (n + 1)) t - ζ₀) /
            (cayleyInterp (z' n) (z' (n + 1)) t' - ζ₀) := by
        rw [cayleyZeroPath_eq_fineVertex_mul hz, cayleyZeroPath_eq_fineVertex_mul hz]
        change ((1 : ℂ) - ξ * cayleyInterp (z' n) (z' (n + 1)) t) /
          ((1 : ℂ) - ξ * cayleyInterp (z' n) (z' (n + 1)) t') = _
        have hfac : ∀ w : ℂ, (1 : ℂ) - ξ * w = (-ξ) * (w - ζ₀) := fun w ↦ by
          rw [mul_sub, neg_mul, neg_mul, sub_neg_eq_add, hξζ₀]; ring
        rw [hfac, hfac, mul_div_mul_left _ _ (neg_ne_zero.mpr hξ0)]
      rw [hrot, (cayley_sub_cayley_div_eq ha' hb' hζ₀_norm hζ₀1).2, hcay_ζ₀]
      have hIy_ne : ∀ w ∈ ball (0 : ℂ) 1, cayley w - Complex.I * (y₀ : ℂ) ≠ 0 := fun w hw h0 ↦ by
        have hpos : 0 < (cayley w).re := (bijOn_cayleyAt_ball norm_one).mapsTo hw
        have hre := congrArg Complex.re h0
        simp only [Complex.sub_re, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, mul_zero, sub_zero, Complex.zero_re] at hre
        linarith
      exact abs_arg_mul_le (div_ne_zero (hIy_ne _ ha') (hIy_ne _ hb'))
        (div_ne_zero (sub_ne_zero_of_norm_eq_one_of_mem_ball norm_one ha')
          (sub_ne_zero_of_norm_eq_one_of_mem_ball norm_one hb'))
    have hdom := hs2.add hs3
    have hsum := hdom.of_nonneg_of_le (fun _ ↦ abs_nonneg _) hterm_le
    refine ⟨hsum, ?_⟩
    have hle := (hsum.tsum_le_tsum hterm_le hdom).trans (hs2.tsum_add hs3).le
    linarith

/-- Full boundary-complement argument series bound for every Blaschke product
$B \in \widetilde{\mathcal{H}}_{SC}$ along its fine zero sequence and canonical Cayley zero-shift
path $\alpha_n(t)$. -/
theorem prop3_of_memFineStripConeClass {B : InnerFunctionSpace} (hB : MemFineStripConeClass B) :
    ∃ (z : ℕ → ℂ) (N₃ : ℕ) (K₃ : ℝ),
      IsBlaschkeProductWithZeros B z ∧ IsFineZeroSeq z ∧ 0 < N₃ ∧ 0 < K₃ ∧
        ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ t' ∈ Set.Icc (0 : ℝ) 1,
          Summable (fun n : ℕ ↦ |Complex.arg
            (((1 : ℂ) - cayleyZeroPath z t n) / ((1 : ℂ) - cayleyZeroPath z t' n))|) ∧
          (∑' n : ℕ, |Complex.arg
            (((1 : ℂ) - cayleyZeroPath z t n) / ((1 : ℂ) - cayleyZeroPath z t' n))|) ≤
            K₃ * |t' - t| := by
  obtain ⟨z, hBz, hz⟩ := hB
  obtain ⟨N₃, K₃, hN₃, hK₃, hbd⟩ := prop3_of_isFineZeroSeq hz
  exact ⟨z, N₃, K₃, hBz, hz, hN₃, hK₃, hbd⟩

/-- Uniform imaginary-axis and essential-supremum Cayley argument series bound for any fine zero
sequence $z$: there exist a positive integer $N_2 > 0$ and $K_2 > 0$ such that for all
$t, t' \in [0, 1]$, every $y \in \mathbb{R}$ satisfies
$$\sum_{k=0}^\infty
  \left|\mathrm{arg}\frac{\varphi(\alpha_{k + N_2}(t)) - i y}
    {\varphi(\alpha_{k + N_2}(t')) - i y}\right| \le K_2 |t' - t|,$$
and in $\mathbb{R}_{\ge 0}^\infty$,
$$\mathrm{essSup}_{y \in \mathbb{R}} \sum_{k=0}^\infty
  \mathrm{ofReal}\left|\mathrm{arg}\frac{\varphi(\alpha_{k + N_2}(t)) - i y}
    {\varphi(\alpha_{k + N_2}(t')) - i y}\right| \le \mathrm{ofReal}(K_2 |t' - t|).$$ -/
theorem prop2_of_isFineZeroSeq {z : ℕ → ℂ} (hz : IsFineZeroSeq z) :
    ∃ (N₂ : ℕ) (K₂ : ℝ), 0 < N₂ ∧ 0 < K₂ ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ t' ∈ Set.Icc (0 : ℝ) 1,
        (∀ y : ℝ,
          Summable (fun k : ℕ ↦ |Complex.arg
            ((cayley (cayleyZeroPath z t (k + N₂)) - Complex.I * (y : ℂ)) /
              (cayley (cayleyZeroPath z t' (k + N₂)) - Complex.I * (y : ℂ)))|) ∧
          (∑' k : ℕ, |Complex.arg
            ((cayley (cayleyZeroPath z t (k + N₂)) - Complex.I * (y : ℂ)) /
              (cayley (cayleyZeroPath z t' (k + N₂)) - Complex.I * (y : ℂ)))|) ≤
            K₂ * |t' - t|) ∧
        essSup (fun y : ℝ ↦ ∑' k : ℕ, ENNReal.ofReal |Complex.arg
          ((cayley (cayleyZeroPath z t (k + N₂)) - Complex.I * (y : ℂ)) /
            (cayley (cayleyZeroPath z t' (k + N₂)) - Complex.I * (y : ℂ)))|) volume ≤
          ENNReal.ofReal (K₂ * |t' - t|) := by
  obtain ⟨hξ_norm, hξ0, hz'⟩ := fineVertex_rot_data hz
  set ξ : ℂ := fineVertex z
  set z' : ℕ → ℂ := fun n ↦ starRingEnd ℂ ξ * z n
  obtain ⟨K₂', hK₂'_pos, hP2'⟩ := prop2_full_of_isFineZeroSeqAtOne hz'
  obtain ⟨_, K₃', _, hK₃'_pos, hP3'⟩ := prop3_full_of_isFineZeroSeqAtOne hz'
  obtain ⟨_, K₃, _, hK₃_pos, hP3⟩ := prop3_of_isFineZeroSeq hz
  rcases hz' with ⟨_, _, _, _, _, _, hmem', _, _, _, _, _, _, _⟩
  have hball' : ∀ n, z' n ∈ ball (0 : ℂ) 1 := fun n ↦ (hmem' n).1
  set K₂ : ℝ := K₂' + K₃' + K₃
  refine ⟨1, K₂, zero_lt_one, by dsimp only [K₂]; positivity, fun t ht t' ht' ↦ ?_⟩
  have hreal : ∀ y : ℝ,
      Summable (fun k : ℕ ↦ |Complex.arg
        ((cayley (cayleyZeroPath z t (k + 1)) - Complex.I * (y : ℂ)) /
          (cayley (cayleyZeroPath z t' (k + 1)) - Complex.I * (y : ℂ)))|) ∧
      (∑' k : ℕ, |Complex.arg
        ((cayley (cayleyZeroPath z t (k + 1)) - Complex.I * (y : ℂ)) /
          (cayley (cayleyZeroPath z t' (k + 1)) - Complex.I * (y : ℂ)))|) ≤
        K₂ * |t' - t| := by
    intro y
    set ζ : ℂ := cayleyAtInv 1 (Complex.I * (y : ℂ))
    have hIy1 : Complex.I * (y : ℂ) + 1 ≠ 0 := fun h0 ↦ by
      have hre := congrArg Complex.re h0; simp at hre
    have hζ_cay : cayley ζ = Complex.I * (y : ℂ) := cayleyAt_cayleyAtInv one_ne_zero hIy1
    have hζ1 : ζ ≠ 1 := fun h1 ↦ by
      dsimp only [ζ] at h1
      rw [cayleyAtInv_apply, one_mul, div_eq_one_iff_eq hIy1] at h1
      have hre := congrArg Complex.re h1; simp at hre; norm_num at hre
    have hζ_norm : ‖ζ‖ = 1 := by
      dsimp only [ζ]
      rw [cayleyAtInv_apply, one_mul, norm_div]
      have hsq : ‖Complex.I * (y : ℂ) - 1‖ ^ 2 = ‖Complex.I * (y : ℂ) + 1‖ ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
          Complex.normSq_apply, Complex.normSq_apply]
        simp
      rw [(sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq,
        div_self (norm_pos_iff.mpr hIy1).ne']
    set ζ' : ℂ := starRingEnd ℂ ξ * ζ
    have hζ'_norm : ‖ζ'‖ = 1 := by rw [norm_mul, Complex.norm_conj, hξ_norm, hζ_norm, one_mul]
    obtain ⟨hs3'_full, hle3'_full⟩ := hP3' t ht t' ht'
    obtain ⟨hs3'_sh, hle3'_sh⟩ :=
      summable_and_tsum_shift_le 1 (fun _ ↦ abs_nonneg _) hs3'_full hle3'_full
    obtain ⟨hs3_full, hle3_full⟩ := hP3 t ht t' ht'
    obtain ⟨hs3_sh, hle3_sh⟩ :=
      summable_and_tsum_shift_le 1 (fun _ ↦ abs_nonneg _) hs3_full hle3_full
    have hrot_div : ∀ m : ℕ, (cayleyZeroPath z t m - ζ) / (cayleyZeroPath z t' m - ζ) =
        (cayleyInterp (z' m) (z' (m + 1)) t - ζ') /
          (cayleyInterp (z' m) (z' (m + 1)) t' - ζ') := fun m ↦ by
      have hξζ' : ξ * ζ' = ζ := by
        dsimp only [ζ']
        rw [← mul_assoc, Complex.mul_conj', hξ_norm, Complex.ofReal_one, one_pow, one_mul]
      rw [cayleyZeroPath_eq_fineVertex_mul hz, cayleyZeroPath_eq_fineVertex_mul hz]
      change (ξ * cayleyInterp (z' m) (z' (m + 1)) t - ζ) /
        (ξ * cayleyInterp (z' m) (z' (m + 1)) t' - ζ) = _
      rw [← hξζ', ← mul_sub, ← mul_sub, mul_div_mul_left _ _ hξ0]
    by_cases hζ'1 : ζ' = 1
    · have hterm_le : ∀ k : ℕ,
          |Complex.arg
            ((cayley (cayleyZeroPath z t (k + 1)) - Complex.I * (y : ℂ)) /
              (cayley (cayleyZeroPath z t' (k + 1)) - Complex.I * (y : ℂ)))| ≤
            |Complex.arg
              (((1 : ℂ) - cayleyInterp (z' (k + 1)) (z' (k + 1 + 1)) t) /
                ((1 : ℂ) - cayleyInterp (z' (k + 1)) (z' (k + 1 + 1)) t'))| +
            |Complex.arg
              (((1 : ℂ) - cayleyZeroPath z t (k + 1)) /
                ((1 : ℂ) - cayleyZeroPath z t' (k + 1)))| := by
        intro k
        set m := k + 1
        have ha := cayleyZeroPath_mem_ball hz ht m
        have hb := cayleyZeroPath_mem_ball hz ht' m
        have ha' := cayleyInterp_mem_ball (hball' m) (hball' (m + 1)) ht
        have hb' := cayleyInterp_mem_ball (hball' m) (hball' (m + 1)) ht'
        rw [← hζ_cay, (cayley_sub_cayley_div_eq ha hb hζ_norm hζ1).1, hrot_div m, hζ'1,
          ← neg_sub (1 : ℂ) (cayleyInterp (z' m) (z' (m + 1)) t),
          ← neg_sub (1 : ℂ) (cayleyInterp (z' m) (z' (m + 1)) t'), neg_div_neg_eq]
        have hf1_ne : ((1 : ℂ) - cayleyInterp (z' m) (z' (m + 1)) t) /
            ((1 : ℂ) - cayleyInterp (z' m) (z' (m + 1)) t') ≠ 0 :=
          div_ne_zero (sub_ne_zero_of_norm_eq_one_of_mem_ball norm_one ha')
            (sub_ne_zero_of_norm_eq_one_of_mem_ball norm_one hb')
        have hf2_ne : ((1 : ℂ) - cayleyZeroPath z t' m) / ((1 : ℂ) - cayleyZeroPath z t m) ≠ 0 :=
          div_ne_zero (sub_ne_zero_of_norm_eq_one_of_mem_ball norm_one hb)
            (sub_ne_zero_of_norm_eq_one_of_mem_ball norm_one ha)
        refine (abs_arg_mul_le hf1_ne hf2_ne).trans ?_
        rw [abs_arg_div_symm' ((1 : ℂ) - cayleyZeroPath z t' m)]
      have hdom := hs3'_sh.add hs3_sh
      have hsum_y := hdom.of_nonneg_of_le (fun _ ↦ abs_nonneg _) hterm_le
      refine ⟨hsum_y, ?_⟩
      have hle_y := (hsum_y.tsum_le_tsum hterm_le hdom).trans (hs3'_sh.tsum_add hs3_sh).le
      dsimp only [K₂]
      nlinarith [abs_nonneg (t' - t), hK₂'_pos, hle3'_sh, hle3_sh]
    · set y' : ℝ := (cayley ζ').im
      have hcay_ζ' : cayley ζ' = Complex.I * (y' : ℂ) := by
        have hre0 : (cayley ζ').re = 0 := by
          have h := re_cayleyAt (z := ζ') norm_one
          change (cayley ζ').re = (1 - ‖ζ'‖ ^ 2) / ‖(1 : ℂ) - ζ'‖ ^ 2 at h
          rw [hζ'_norm, one_pow, sub_self, zero_div] at h; exact h
        exact Complex.ext (by rw [hre0]; simp) (by simp [y'])
      obtain ⟨hs2'_full, hle2'_full⟩ := hP2' t ht t' ht' y'
      obtain ⟨hs2'_sh, hle2'_sh⟩ :=
        summable_and_tsum_shift_le 1 (fun _ ↦ abs_nonneg _) hs2'_full hle2'_full
      have hterm_le : ∀ k : ℕ,
          |Complex.arg
            ((cayley (cayleyZeroPath z t (k + 1)) - Complex.I * (y : ℂ)) /
              (cayley (cayleyZeroPath z t' (k + 1)) - Complex.I * (y : ℂ)))| ≤
            |Complex.arg
              ((cayley (cayleyInterp (z' (k + 1)) (z' (k + 1 + 1)) t) - Complex.I * (y' : ℂ)) /
                (cayley (cayleyInterp (z' (k + 1)) (z' (k + 1 + 1)) t') -
                  Complex.I * (y' : ℂ)))| +
            |Complex.arg
              (((1 : ℂ) - cayleyInterp (z' (k + 1)) (z' (k + 1 + 1)) t) /
                ((1 : ℂ) - cayleyInterp (z' (k + 1)) (z' (k + 1 + 1)) t'))| +
            |Complex.arg
              (((1 : ℂ) - cayleyZeroPath z t (k + 1)) /
                ((1 : ℂ) - cayleyZeroPath z t' (k + 1)))| := by
        intro k
        set m := k + 1
        have ha := cayleyZeroPath_mem_ball hz ht m
        have hb := cayleyZeroPath_mem_ball hz ht' m
        have ha' := cayleyInterp_mem_ball (hball' m) (hball' (m + 1)) ht
        have hb' := cayleyInterp_mem_ball (hball' m) (hball' (m + 1)) ht'
        rw [← hζ_cay, (cayley_sub_cayley_div_eq ha hb hζ_norm hζ1).1, hrot_div m,
          (cayley_sub_cayley_div_eq ha' hb' hζ'_norm hζ'1).2, hcay_ζ']
        have hIy_ne : ∀ w ∈ ball (0 : ℂ) 1, cayley w - Complex.I * (y' : ℂ) ≠ 0 := fun w hw h0 ↦ by
          have hpos : 0 < (cayley w).re := (bijOn_cayleyAt_ball norm_one).mapsTo hw
          have hre := congrArg Complex.re h0
          simp only [Complex.sub_re, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re,
            Complex.ofReal_im, zero_mul, mul_zero, sub_zero, Complex.zero_re] at hre
          linarith
        have hf1_ne : (cayley (cayleyInterp (z' m) (z' (m + 1)) t) - Complex.I * (y' : ℂ)) /
            (cayley (cayleyInterp (z' m) (z' (m + 1)) t') - Complex.I * (y' : ℂ)) ≠ 0 :=
          div_ne_zero (hIy_ne _ ha') (hIy_ne _ hb')
        have hf2_ne : ((1 : ℂ) - cayleyInterp (z' m) (z' (m + 1)) t) /
            ((1 : ℂ) - cayleyInterp (z' m) (z' (m + 1)) t') ≠ 0 :=
          div_ne_zero (sub_ne_zero_of_norm_eq_one_of_mem_ball norm_one ha')
            (sub_ne_zero_of_norm_eq_one_of_mem_ball norm_one hb')
        have hf3_ne : ((1 : ℂ) - cayleyZeroPath z t' m) / ((1 : ℂ) - cayleyZeroPath z t m) ≠ 0 :=
          div_ne_zero (sub_ne_zero_of_norm_eq_one_of_mem_ball norm_one hb)
            (sub_ne_zero_of_norm_eq_one_of_mem_ball norm_one ha)
        have hstep1 := abs_arg_mul_le (mul_ne_zero hf1_ne hf2_ne) hf3_ne
        have hstep2 := abs_arg_mul_le hf1_ne hf2_ne
        rw [abs_arg_div_symm' ((1 : ℂ) - cayleyZeroPath z t' m)] at hstep1
        linarith
      have hdom := (hs2'_sh.add hs3'_sh).add hs3_sh
      have hsum_y := hdom.of_nonneg_of_le (fun _ ↦ abs_nonneg _) hterm_le
      refine ⟨hsum_y, ?_⟩
      have hle_y : (∑' k : ℕ, |Complex.arg
          ((cayley (cayleyZeroPath z t (k + 1)) - Complex.I * (y : ℂ)) /
            (cayley (cayleyZeroPath z t' (k + 1)) - Complex.I * (y : ℂ)))|) ≤
          (∑' k : ℕ, |Complex.arg
            ((cayley (cayleyInterp (z' (k + 1)) (z' (k + 1 + 1)) t) - Complex.I * (y' : ℂ)) /
              (cayley (cayleyInterp (z' (k + 1)) (z' (k + 1 + 1)) t') - Complex.I * (y' : ℂ)))|) +
          (∑' k : ℕ, |Complex.arg
            (((1 : ℂ) - cayleyInterp (z' (k + 1)) (z' (k + 1 + 1)) t) /
              ((1 : ℂ) - cayleyInterp (z' (k + 1)) (z' (k + 1 + 1)) t'))|) +
          (∑' k : ℕ, |Complex.arg
            (((1 : ℂ) - cayleyZeroPath z t (k + 1)) /
              ((1 : ℂ) - cayleyZeroPath z t' (k + 1)))|) := by
        calc _ ≤ ∑' k : ℕ, _ := hsum_y.tsum_le_tsum hterm_le hdom
          _ = _ := by rw [(hs2'_sh.add hs3'_sh).tsum_add hs3_sh, hs2'_sh.tsum_add hs3'_sh]
      dsimp only [K₂]
      linarith [hle_y, hle2'_sh, hle3'_sh, hle3_sh]
  refine ⟨hreal, essSup_le_of_ae_le _ (Eventually.of_forall fun y ↦ ?_)⟩
  dsimp only
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ abs_nonneg _) (hreal y).1]
  exact ENNReal.ofReal_le_ofReal (hreal y).2

/-- Uniform imaginary-axis and essential-supremum Cayley argument series bound for every Blaschke
product $B \in \widetilde{\mathcal{H}}_{SC}$ along its fine zero sequence and canonical Cayley
zero-shift path $\alpha_n(t)$. -/
theorem prop2_of_memFineStripConeClass {B : InnerFunctionSpace} (hB : MemFineStripConeClass B) :
    ∃ (z : ℕ → ℂ) (N₂ : ℕ) (K₂ : ℝ),
      IsBlaschkeProductWithZeros B z ∧ IsFineZeroSeq z ∧ 0 < N₂ ∧ 0 < K₂ ∧
        ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ t' ∈ Set.Icc (0 : ℝ) 1,
          (∀ y : ℝ,
            Summable (fun k : ℕ ↦ |Complex.arg
              ((cayley (cayleyZeroPath z t (k + N₂)) - Complex.I * (y : ℂ)) /
                (cayley (cayleyZeroPath z t' (k + N₂)) - Complex.I * (y : ℂ)))|) ∧
            (∑' k : ℕ, |Complex.arg
              ((cayley (cayleyZeroPath z t (k + N₂)) - Complex.I * (y : ℂ)) /
                (cayley (cayleyZeroPath z t' (k + N₂)) - Complex.I * (y : ℂ)))|) ≤
              K₂ * |t' - t|) ∧
          essSup (fun y : ℝ ↦ ∑' k : ℕ, ENNReal.ofReal |Complex.arg
            ((cayley (cayleyZeroPath z t (k + N₂)) - Complex.I * (y : ℂ)) /
              (cayley (cayleyZeroPath z t' (k + N₂)) - Complex.I * (y : ℂ)))|) volume ≤
            ENNReal.ofReal (K₂ * |t' - t|) := by
  obtain ⟨z, hBz, hz⟩ := hB
  obtain ⟨N₂, K₂, hN₂, hK₂, hbd⟩ := prop2_of_isFineZeroSeq hz
  exact ⟨z, N₂, K₂, hBz, hz, hN₂, hK₂, hbd⟩

/-! ### 4. Tail Zero-Shift Path Continuity and Shift-Connectedness -/

/-- Uniform $H^\infty$-norm Lipschitz continuity of the rotated tail Blaschke zero-shift path
$t \mapsto \prod_{k=0}^\infty b_{u \alpha_{k + N}(t)}$ on $[0, 1]$ for every fine zero sequence
$z$ at vertex $1$ and every rotation $u \in S^1$: there exists $N \in \mathbb{N}$ such that the
tail Blaschke products of $k \mapsto u z_{k + N}$ and $k \mapsto u z_{k + N + 1}$ lie in the same
path component of `InnerFunctionSpace`. -/
theorem exists_tail_blaschke_path_of_isFineZeroSeqAtOne {z : ℕ → ℂ} (hz : IsFineZeroSeqAtOne z)
    (u : Circle) :
    ∃ (N : ℕ) (hzN : Complex.IsBlaschkeSeq (fun k ↦ (u : ℂ) * z (k + N)))
      (hzN1 : Complex.IsBlaschkeSeq (fun k ↦ (u : ℂ) * z (k + (N + 1)))),
      (∀ k, z (k + N) ≠ 0) ∧
      InSamePathComponent (blaschkeInner 1 hzN) (blaschkeInner 1 hzN1) := by
  obtain ⟨N₁, K₁, hK₁_pos, hα_ne0, hP1⟩ := prop1_arg_zero_ratio_tsum_le hz
  obtain ⟨N₂, K₂, hK₂_pos, hP2⟩ := prop2_arg_cayley_sub_tsum_le hz
  obtain ⟨N₃, K₃, hK₃_pos, hP3⟩ := prop3_arg_one_sub_ratio_tsum_le hz
  set N : ℕ := max N₁ (max N₂ N₃)
  have hN₁ : N₁ ≤ N := le_max_left _ _
  have hN₂ : N₂ ≤ N := (le_max_left _ _).trans (le_max_right _ _)
  have hN₃ : N₃ ≤ N := (le_max_right _ _).trans (le_max_right _ _)
  have hu_norm : ‖(u : ℂ)‖ = 1 := Circle.norm_coe u
  have hcu_norm : ‖starRingEnd ℂ (u : ℂ)‖ = 1 := by rw [Complex.norm_conj, hu_norm]
  have hnbf_rot : ∀ {a : ℂ}, a ≠ 0 → ∀ w : ℂ,
      Complex.normalizedBlaschkeFactor ((u : ℂ) * a) w =
        Complex.normalizedBlaschkeFactor a (starRingEnd ℂ (u : ℂ) * w) := by
    intro a ha w
    have hua : (u : ℂ) * a ≠ 0 := mul_ne_zero (Circle.coe_ne_zero u) ha
    have hu_conj : (u : ℂ) * starRingEnd ℂ (u : ℂ) = 1 := by
      rw [Complex.mul_conj', hu_norm, Complex.ofReal_one, one_pow]
    rw [normalizedBlaschkeFactor_eq_div_norm hua, normalizedBlaschkeFactor_eq_div_norm ha,
      norm_mul, hu_norm, one_mul]
    have h1 : (u : ℂ) * a - w = (u : ℂ) * (a - starRingEnd ℂ (u : ℂ) * w) := by
      rw [mul_sub, ← mul_assoc, hu_conj, one_mul]
    have h2 : 1 - starRingEnd ℂ ((u : ℂ) * a) * w =
        1 - starRingEnd ℂ a * (starRingEnd ℂ (u : ℂ) * w) := by
      rw [map_mul]; ring
    rw [h1, h2]
    field_simp [Circle.coe_ne_zero u, ha]
  have hbl_t : ∀ t : unitInterval,
      Complex.IsBlaschkeSeq (fun k ↦ cayleyInterp (z (k + N)) (z (k + N + 1)) t.1) := by
    intro t
    have hfull := (isBlaschkeSeq_cayleyInterp_of_isFineZeroSeqAtOne hz ⟨t.2.1, t.2.2⟩).1
    exact ⟨fun k ↦ hfull.1 (k + N), (summable_nat_add_iff N).mpr hfull.2⟩
  have hbl_ut : ∀ t : unitInterval,
      Complex.IsBlaschkeSeq (fun k ↦ (u : ℂ) * cayleyInterp (z (k + N)) (z (k + N + 1)) t.1) := by
    intro t
    refine ⟨fun k ↦ ?_, ?_⟩
    · rw [mem_ball_zero_iff, norm_mul, hu_norm, one_mul]
      exact mem_ball_zero_iff.mp ((hbl_t t).1 k)
    · simpa [norm_mul, hu_norm] using (hbl_t t).2
  let γ₀_fun : unitInterval → InnerFunctionSpace := fun t ↦ blaschkeInner 1 (hbl_t t)
  let γ_fun : unitInterval → InnerFunctionSpace := fun t ↦ blaschkeInner 1 (hbl_ut t)
  have hγ_rot : ∀ (t : unitInterval) (w : ball (0 : ℂ) 1),
      (γ_fun t).1.1 w = (γ₀_fun t).1.1 ⟨starRingEnd ℂ (u : ℂ) * w.1, by
        rw [mem_ball_zero_iff, norm_mul, hcu_norm, one_mul]
        exact mem_ball_zero_iff.mp w.2⟩ := by
    intro t w
    change Complex.blaschkeSeqMap 1
        (fun k ↦ (u : ℂ) * cayleyInterp (z (k + N)) (z (k + N + 1)) t.1) w.1 =
      Complex.blaschkeSeqMap 1
        (fun k ↦ cayleyInterp (z (k + N)) (z (k + N + 1)) t.1) (starRingEnd ℂ (u : ℂ) * w.1)
    rw [Complex.blaschkeSeqMap_def, Complex.blaschkeSeqMap_def]
    congr 1; refine tprod_congr fun k ↦ hnbf_rot ?_ w.1
    exact hα_ne0 (k + N) (by omega) t.1 ⟨t.2.1, t.2.2⟩
  set L_tot : ℝ := K₁ + 2 * K₃ + 2 * K₂
  have hLip : ∀ t t' : unitInterval, ‖(γ_fun t).1 - (γ_fun t').1‖ ≤ L_tot * |t'.1 - t.1| := by
    intro t t'
    have ht : t.1 ∈ Set.Icc (0 : ℝ) 1 := ⟨t.2.1, t.2.2⟩
    have ht' : t'.1 ∈ Set.Icc (0 : ℝ) 1 := ⟨t'.2.1, t'.2.2⟩
    set α := fun k : ℕ ↦ cayleyInterp (z (k + N)) (z (k + N + 1)) t.1
    set β := fun k : ℕ ↦ cayleyInterp (z (k + N)) (z (k + N + 1)) t'.1
    have hα0 : ∀ k, α k ≠ 0 := fun k ↦ hα_ne0 (k + N) (by omega) t.1 ht
    have hβ0 : ∀ k, β k ≠ 0 := fun k ↦ hα_ne0 (k + N) (by omega) t'.1 ht'
    have htail_le : ∀ {f : ℕ → ℝ} {M_bd : ℝ} (d : ℕ), (∀ m, 0 ≤ f m) →
        Summable f → (∑' m, f m) ≤ M_bd →
        Summable (fun k ↦ f (k + d)) ∧ (∑' k, f (k + d)) ≤ M_bd := by
      intro f M_bd d hf_nn hf_sum hf_le
      have hsub : Summable (fun k ↦ f (k + d)) := (summable_nat_add_iff d).mpr hf_sum
      refine ⟨hsub, ?_⟩
      have hsplit := hf_sum.sum_add_tsum_nat_add d
      have hfin_nn : 0 ≤ ∑ i ∈ Finset.range d, f i := Finset.sum_nonneg fun i _ ↦ hf_nn i
      linarith
    obtain ⟨hs1_full, hle1_full⟩ := hP1 t.1 ht t'.1 ht'
    obtain ⟨hs1_sh, hle1_sh⟩ := htail_le (N - N₁) (fun _ ↦ abs_nonneg _) hs1_full hle1_full
    have heq1 : (fun k ↦ |Complex.arg (α k / β k)|) = fun k ↦
        |Complex.arg (cayleyInterp (z (k + (N - N₁) + N₁)) (z (k + (N - N₁) + N₁ + 1)) t.1 /
          cayleyInterp (z (k + (N - N₁) + N₁)) (z (k + (N - N₁) + N₁ + 1)) t'.1)| := by
      ext k; dsimp only [α, β]; rw [show k + (N - N₁) + N₁ = k + N by omega]
    rw [← heq1] at hs1_sh hle1_sh
    obtain ⟨hs2_full, hle2_full⟩ := hP3 t.1 ht t'.1 ht'
    obtain ⟨hs2_sh, hle2_sh⟩ := htail_le (N - N₃) (fun _ ↦ abs_nonneg _) hs2_full hle2_full
    have heq2 : (fun k ↦ |Complex.arg ((1 - α k) / (1 - β k))|) = fun k ↦
        |Complex.arg (((1 : ℂ) -
            cayleyInterp (z (k + (N - N₃) + N₃)) (z (k + (N - N₃) + N₃ + 1)) t.1) /
          ((1 : ℂ) -
            cayleyInterp (z (k + (N - N₃) + N₃)) (z (k + (N - N₃) + N₃ + 1)) t'.1))| := by
      ext k; dsimp only [α, β]; rw [show k + (N - N₃) + N₃ = k + N by omega]
    rw [← heq2] at hs2_sh hle2_sh
    have hbd3 : ∀ y : ℝ,
        Summable (fun k ↦ |Complex.arg
          ((cayley (α k) - Complex.I * (y : ℂ)) / (cayley (β k) - Complex.I * (y : ℂ)))|) ∧
        (∑' k, |Complex.arg
          ((cayley (α k) - Complex.I * (y : ℂ)) / (cayley (β k) - Complex.I * (y : ℂ)))|) ≤
          K₂ * |t'.1 - t.1| := by
      intro y
      obtain ⟨hs3_full, hle3_full⟩ := hP2 t.1 ht t'.1 ht' y
      obtain ⟨hs3_sh, hle3_sh⟩ := htail_le (N - N₂) (fun _ ↦ abs_nonneg _) hs3_full hle3_full
      have heq3 : (fun k ↦ |Complex.arg
          ((cayley (α k) - Complex.I * (y : ℂ)) / (cayley (β k) - Complex.I * (y : ℂ)))|) =
          fun k ↦ |Complex.arg
            ((cayley (cayleyInterp (z (k + (N - N₂) + N₂)) (z (k + (N - N₂) + N₂ + 1)) t.1) -
                Complex.I * (y : ℂ)) /
              (cayley (cayleyInterp (z (k + (N - N₂) + N₂)) (z (k + (N - N₂) + N₂ + 1)) t'.1) -
                Complex.I * (y : ℂ)))| := by
        ext k; dsimp only [α, β]; rw [show k + (N - N₂) + N₂ = k + N by omega]
      rw [← heq3] at hs3_sh hle3_sh
      exact ⟨hs3_sh, hle3_sh⟩
    have hnest := norm_sub_blaschkeInner_le_nestoridis (hbl_t t) (hbl_t t') hα0 hβ0 hs1_sh hs2_sh
      (by positivity : 0 ≤ K₂ * |t'.1 - t.1|) hbd3
    have hrot_le : ‖(γ_fun t).1 - (γ_fun t').1‖ ≤ ‖(γ₀_fun t).1 - (γ₀_fun t').1‖ := by
      refine (BoundedContinuousFunction.norm_le (norm_nonneg _)).mpr fun w ↦ ?_
      change ‖(γ_fun t).1.1 w - (γ_fun t').1.1 w‖ ≤ ‖(γ₀_fun t).1 - (γ₀_fun t').1‖
      rw [hγ_rot t w, hγ_rot t' w]
      exact BoundedContinuousFunction.norm_coe_le_norm ((γ₀_fun t).1.1 - (γ₀_fun t').1.1) _
    dsimp only [γ₀_fun, L_tot] at hrot_le ⊢
    linarith
  have hcont_γ : Continuous γ_fun := by
    rw [Metric.continuous_iff]
    intro t ε hε
    have hL_pos : 0 < L_tot := by dsimp only [L_tot]; positivity
    refine ⟨ε / (L_tot + 1), by positivity, fun t' ht' ↦ ?_⟩
    have hdist_t : |t'.1 - t.1| < ε / (L_tot + 1) := ht'
    rw [dist_innerFunctionSpace_eq, norm_sub_rev]
    calc ‖(γ_fun t).1 - (γ_fun t').1‖
        ≤ L_tot * |t'.1 - t.1| := hLip t t'
      _ < (L_tot + 1) * (ε / (L_tot + 1)) := by nlinarith [abs_nonneg (t'.1 - t.1)]
      _ = ε := mul_div_cancel₀ ε (by positivity)
  rcases hz with ⟨θ, T₁, T₂, _, _, _, hmem, _, _, _, hsum, _, _, _⟩
  have hball : ∀ n, z n ∈ ball (0 : ℂ) 1 := fun n ↦ (hmem n).1
  have hz_bl : Complex.IsBlaschkeSeq z := ⟨hball, hsum.of_nonneg_of_le
    (fun n ↦ sub_nonneg.mpr (mem_ball_zero_iff.mp (hball n)).le)
    (fun n ↦ by have htri := norm_sub_norm_le (1 : ℂ) (z n); rwa [norm_one] at htri)⟩
  have hzN : Complex.IsBlaschkeSeq (fun k ↦ (u : ℂ) * z (k + N)) := by
    refine ⟨fun k ↦ ?_, ?_⟩
    · rw [mem_ball_zero_iff, norm_mul, hu_norm, one_mul]
      exact mem_ball_zero_iff.mp (hball (k + N))
    · simpa [norm_mul, hu_norm] using (summable_nat_add_iff N).mpr hz_bl.2
  have hzN1 : Complex.IsBlaschkeSeq (fun k ↦ (u : ℂ) * z (k + (N + 1))) := by
    refine ⟨fun k ↦ ?_, ?_⟩
    · rw [mem_ball_zero_iff, norm_mul, hu_norm, one_mul]
      exact mem_ball_zero_iff.mp (hball (k + (N + 1)))
    · simpa [norm_mul, hu_norm] using (summable_nat_add_iff (N + 1)).mpr hz_bl.2
  have hzk_ne0 : ∀ k, z (k + N) ≠ 0 := fun k ↦ by
    have h := hα_ne0 (k + N) (by omega) 0 ⟨le_rfl, zero_le_one⟩
    rwa [cayleyInterp_zero (hball (k + N))] at h
  refine ⟨N, hzN, hzN1, hzk_ne0, ?_⟩
  have h0_eq : γ_fun 0 = blaschkeInner 1 hzN := by
    apply Subtype.ext; apply Subtype.ext; ext w
    change Complex.blaschkeSeqMap 1
        (fun k ↦ (u : ℂ) * cayleyInterp (z (k + N)) (z (k + N + 1)) 0) w.1 =
      Complex.blaschkeSeqMap 1 (fun k ↦ (u : ℂ) * z (k + N)) w.1
    congr 1; ext k; rw [cayleyInterp_zero (hball (k + N))]
  have h1_eq : γ_fun 1 = blaschkeInner 1 hzN1 := by
    apply Subtype.ext; apply Subtype.ext; ext w
    change Complex.blaschkeSeqMap 1
        (fun k ↦ (u : ℂ) * cayleyInterp (z (k + N)) (z (k + N + 1)) 1) w.1 =
      Complex.blaschkeSeqMap 1 (fun k ↦ (u : ℂ) * z (k + (N + 1))) w.1
    congr 1; ext k; rw [cayleyInterp_one (hball (k + N + 1)), Nat.add_assoc]
  exact ⟨⟨⟨γ_fun, hcont_γ⟩, h0_eq, h1_eq⟩⟩

private lemma inSamePathComponent_constInner_one (u : Circle) :
    InSamePathComponent (constInner u) 1 := by
  set θ := Complex.arg (u : ℂ)
  let γ_c : unitInterval → InnerFunctionSpace :=
    fun s ↦ constInner (Circle.exp ((1 - s.1) * θ))
  have hLip : ∀ s s' : unitInterval, ‖(γ_c s).1 - (γ_c s').1‖ ≤ |θ| * |s'.1 - s.1| := by
    intro s s'
    refine (BoundedContinuousFunction.norm_le (by positivity)).mpr fun w ↦ ?_
    change ‖(Circle.exp ((1 - s.1) * θ) : ℂ) - (Circle.exp ((1 - s'.1) * θ) : ℂ)‖ ≤
      |θ| * |s'.1 - s.1|
    rw [Circle.coe_exp, Circle.coe_exp]
    have hfac : Complex.exp ((((1 - s.1) * θ : ℝ) : ℂ) * Complex.I) -
        Complex.exp ((((1 - s'.1) * θ : ℝ) : ℂ) * Complex.I) =
      Complex.exp ((((1 - s'.1) * θ : ℝ) : ℂ) * Complex.I) *
        (Complex.exp ((((s'.1 - s.1) * θ : ℝ) : ℂ) * Complex.I) - 1) := by
      rw [mul_sub, mul_one, ← Complex.exp_add]
      have harg_add : (((1 - s'.1) * θ : ℝ) : ℂ) * Complex.I +
          (((s'.1 - s.1) * θ : ℝ) : ℂ) * Complex.I =
          (((1 - s.1) * θ : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [harg_add]
    change ‖Complex.exp ((((1 - s.1) * θ : ℝ) : ℂ) * Complex.I) -
        Complex.exp ((((1 - s'.1) * θ : ℝ) : ℂ) * Complex.I)‖ ≤ |θ| * |s'.1 - s.1|
    rw [hfac, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
    have hsq : ‖Complex.exp ((((s'.1 - s.1) * θ : ℝ) : ℂ) * Complex.I) - 1‖ ^ 2 =
        4 * Real.sin (((s'.1 - s.1) * θ) / 2) ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.sub_im, Complex.exp_ofReal_mul_I_re,
        Complex.exp_ofReal_mul_I_im, Complex.one_re, Complex.one_im, sub_zero]
      have hcos := Real.cos_two_mul' (((s'.1 - s.1) * θ) / 2)
      rw [show 2 * (((s'.1 - s.1) * θ) / 2) = (s'.1 - s.1) * θ by ring] at hcos
      nlinarith [Real.cos_sq_add_sin_sq ((s'.1 - s.1) * θ),
        Real.cos_sq_add_sin_sq (((s'.1 - s.1) * θ) / 2)]
    have hsin_le : |Real.sin (((s'.1 - s.1) * θ) / 2)| ≤ |(s'.1 - s.1) * θ| / 2 := by
      simpa [abs_div] using Real.abs_sin_le_abs (x := ((s'.1 - s.1) * θ) / 2)
    have h1 : ‖Complex.exp ((((s'.1 - s.1) * θ : ℝ) : ℂ) * Complex.I) - 1‖ ≤
        |(s'.1 - s.1) * θ| := by
      rw [← sq_le_sq₀ (norm_nonneg _) (abs_nonneg _), hsq]
      have hsq2 := pow_le_pow_left₀ (abs_nonneg _) hsin_le 2
      rw [sq_abs] at hsq2; nlinarith
    rwa [abs_mul, mul_comm |s'.1 - s.1|] at h1
  have hcont : Continuous γ_c := by
    rw [Metric.continuous_iff]; intro s ε hε
    refine ⟨ε / (|θ| + 1), by positivity, fun s' hs' ↦ ?_⟩
    have hds : |s'.1 - s.1| < ε / (|θ| + 1) := hs'
    rw [dist_innerFunctionSpace_eq, norm_sub_rev]
    calc ‖(γ_c s).1 - (γ_c s').1‖
        ≤ |θ| * |s'.1 - s.1| := hLip s s'
      _ ≤ (|θ| + 1) * |s'.1 - s.1| := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
      _ < (|θ| + 1) * (ε / (|θ| + 1)) := mul_lt_mul_of_pos_left hds (by positivity)
      _ = ε := mul_div_cancel₀ ε (by positivity)
  have h0 : γ_c 0 = constInner u := by
    dsimp only [γ_c]; congr 1; apply Subtype.ext; rw [Circle.coe_exp]
    change Complex.exp ((((1 - (0 : ℝ)) * θ : ℝ) : ℂ) * Complex.I) = (u : ℂ)
    rw [sub_zero, one_mul]
    have h := Complex.norm_mul_exp_arg_mul_I (u : ℂ)
    rwa [Circle.norm_coe, Complex.ofReal_one, one_mul] at h
  have h1 : γ_c 1 = 1 := by
    apply Subtype.ext; apply Subtype.ext; ext w
    change (Circle.exp ((1 - (1 : ℝ)) * θ) : ℂ) = 1; simp
  exact ⟨⟨⟨γ_c, hcont⟩, h0, h1⟩⟩

private lemma single_factor_joined_coordInner {a : ℂ} (ha : a ∈ ball (0 : ℂ) 1) (ha0 : a ≠ 0) :
    ∃ b_inner : InnerFunctionSpace,
      (∀ w : ball (0 : ℂ) 1, b_inner.1.1 w = Complex.normalizedBlaschkeFactor a w.1) ∧
      InSamePathComponent b_inner coordInner := by
  have ha_lt : ‖a‖ < 1 := mem_ball_zero_iff.mp ha
  have ha_pos : 0 < ‖a‖ := norm_pos_iff.mpr ha0
  let u_neg : Circle := ⟨-(starRingEnd ℂ a / (‖a‖ : ℂ)), by
    simpa [Submonoid.unitSphere] using show ‖-(starRingEnd ℂ a / (‖a‖ : ℂ))‖ = 1 by
      rw [norm_neg, norm_div, Complex.norm_conj, Complex.norm_of_nonneg ha_pos.le,
        div_self ha_pos.ne']⟩
  have hs_lt : ∀ s : unitInterval,
      ∀ x ∈ ({((1 - s.1 : ℝ) : ℂ) * a} : Multiset ℂ), ‖x‖ < 1 := by
    intro s x hx
    rw [Multiset.mem_singleton.mp hx, norm_mul, Complex.norm_of_nonneg (sub_nonneg.mpr s.2.2)]
    calc (1 - s.1) * ‖a‖ ≤ 1 * ‖a‖ :=
          mul_le_mul_of_nonneg_right (by linarith [s.2.1]) ha_pos.le
      _ < 1 := by linarith
  let γ₁_fun : unitInterval → InnerFunctionSpace := fun s ↦
    ⟨Complex.finiteBlaschkeHInfty u_neg (hs_lt s),
      Complex.isInnerElement_finiteBlaschkeHInfty u_neg (hs_lt s)⟩
  have hγ₁_val : ∀ (s : unitInterval) (w : ball (0 : ℂ) 1),
      (γ₁_fun s).1.1 w =
        (u_neg : ℂ) * ((w.1 - ((1 - s.1 : ℝ) : ℂ) * a) /
          (1 - ((1 - s.1 : ℝ) : ℂ) * starRingEnd ℂ a * w.1)) := by
    intro s w
    change Complex.blaschkeProduct u_neg {((1 - s.1 : ℝ) : ℂ) * a} w.1 = _
    rw [Complex.blaschkeProduct_def, Multiset.map_singleton, Multiset.prod_singleton,
      Complex.blaschkeFactor_def, map_mul, Complex.conj_ofReal]
  set L_b : ℝ := 2 / (1 - ‖a‖) ^ 2
  have hLb_pos : 0 < L_b := div_pos zero_lt_two (pow_pos (sub_pos.mpr ha_lt) 2)
  have hLip : ∀ s s' : unitInterval, ‖(γ₁_fun s).1 - (γ₁_fun s').1‖ ≤ L_b * |s'.1 - s.1| := by
    intro s s'
    refine (BoundedContinuousFunction.norm_le (by positivity)).mpr fun w ↦ ?_
    change ‖(γ₁_fun s).1.1 w - (γ₁_fun s').1.1 w‖ ≤ L_b * |s'.1 - s.1|
    rw [hγ₁_val s w, hγ₁_val s' w, ← mul_sub, norm_mul, Circle.norm_coe, one_mul]
    set p : ℂ := ((1 - s.1 : ℝ) : ℂ) * a
    set q : ℂ := ((1 - s'.1 : ℝ) : ℂ) * a
    have hw_lt : ‖w.1‖ < 1 := mem_ball_zero_iff.mp w.2
    have hden_p : 1 - ‖a‖ ≤ ‖1 - ((1 - s.1 : ℝ) : ℂ) * starRingEnd ℂ a * w.1‖ := by
      have h1 : ‖((1 - s.1 : ℝ) : ℂ) * starRingEnd ℂ a * w.1‖ ≤ ‖a‖ := by
        rw [norm_mul, norm_mul, Complex.norm_conj,
          Complex.norm_of_nonneg (sub_nonneg.mpr s.2.2)]
        calc (1 - s.1) * ‖a‖ * ‖w.1‖ ≤ (1 - s.1) * ‖a‖ * 1 :=
              mul_le_mul_of_nonneg_left hw_lt.le (mul_nonneg (sub_nonneg.mpr s.2.2) ha_pos.le)
          _ ≤ ‖a‖ := by rw [mul_one]; exact mul_le_of_le_one_left ha_pos.le (by linarith [s.2.1])
      have htri := norm_sub_norm_le (1 : ℂ) (((1 - s.1 : ℝ) : ℂ) * starRingEnd ℂ a * w.1)
      rw [norm_one] at htri; linarith
    have hden_q : 1 - ‖a‖ ≤ ‖1 - ((1 - s'.1 : ℝ) : ℂ) * starRingEnd ℂ a * w.1‖ := by
      have h1 : ‖((1 - s'.1 : ℝ) : ℂ) * starRingEnd ℂ a * w.1‖ ≤ ‖a‖ := by
        rw [norm_mul, norm_mul, Complex.norm_conj,
          Complex.norm_of_nonneg (sub_nonneg.mpr s'.2.2)]
        calc (1 - s'.1) * ‖a‖ * ‖w.1‖ ≤ (1 - s'.1) * ‖a‖ * 1 :=
              mul_le_mul_of_nonneg_left hw_lt.le (mul_nonneg (sub_nonneg.mpr s'.2.2) ha_pos.le)
          _ ≤ ‖a‖ := by rw [mul_one]; exact mul_le_of_le_one_left ha_pos.le (by linarith [s'.2.1])
      have htri := norm_sub_norm_le (1 : ℂ) (((1 - s'.1 : ℝ) : ℂ) * starRingEnd ℂ a * w.1)
      rw [norm_one] at htri; linarith
    have hdp_ne : 1 - ((1 - s.1 : ℝ) : ℂ) * starRingEnd ℂ a * w.1 ≠ 0 :=
      norm_pos_iff.mp ((sub_pos.mpr ha_lt).trans_le hden_p)
    have hdq_ne : 1 - ((1 - s'.1 : ℝ) : ℂ) * starRingEnd ℂ a * w.1 ≠ 0 :=
      norm_pos_iff.mp ((sub_pos.mpr ha_lt).trans_le hden_q)
    have hdiff_id : (w.1 - p) / (1 - ((1 - s.1 : ℝ) : ℂ) * starRingEnd ℂ a * w.1) -
        (w.1 - q) / (1 - ((1 - s'.1 : ℝ) : ℂ) * starRingEnd ℂ a * w.1) =
        (((s.1 - s'.1 : ℝ) : ℂ) * (a - starRingEnd ℂ a * w.1 ^ 2)) /
          ((1 - ((1 - s.1 : ℝ) : ℂ) * starRingEnd ℂ a * w.1) *
            (1 - ((1 - s'.1 : ℝ) : ℂ) * starRingEnd ℂ a * w.1)) := by
      dsimp only [p, q]; rw [div_sub_div _ _ hdp_ne hdq_ne]; congr 1; push_cast; ring
    rw [hdiff_id, norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm,
      norm_mul]
    have hnum_le : ‖a - starRingEnd ℂ a * w.1 ^ 2‖ ≤ 2 := by
      have h1 := norm_sub_le a (starRingEnd ℂ a * w.1 ^ 2)
      rw [norm_mul, Complex.norm_conj, norm_pow] at h1
      have hw2 : ‖w.1‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) hw_lt.le
      nlinarith
    calc |s'.1 - s.1| * ‖a - starRingEnd ℂ a * w.1 ^ 2‖ /
            (‖1 - ((1 - s.1 : ℝ) : ℂ) * starRingEnd ℂ a * w.1‖ *
              ‖1 - ((1 - s'.1 : ℝ) : ℂ) * starRingEnd ℂ a * w.1‖)
        ≤ (|s'.1 - s.1| * 2) / ((1 - ‖a‖) * (1 - ‖a‖)) :=
          div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hnum_le (abs_nonneg _))
            (mul_pos (sub_pos.mpr ha_lt) (sub_pos.mpr ha_lt))
            (mul_le_mul hden_p hden_q (sub_pos.mpr ha_lt).le
              ((sub_pos.mpr ha_lt).le.trans hden_p))
      _ = L_b * |s'.1 - s.1| := by dsimp only [L_b]; ring
  have hcont₁ : Continuous γ₁_fun := by
    rw [Metric.continuous_iff]; intro s ε hε
    refine ⟨ε / (L_b + 1), by positivity, fun s' hs' ↦ ?_⟩
    have hds : |s'.1 - s.1| < ε / (L_b + 1) := hs'
    rw [dist_innerFunctionSpace_eq, norm_sub_rev]
    calc ‖(γ₁_fun s).1 - (γ₁_fun s').1‖
        ≤ L_b * |s'.1 - s.1| := hLip s s'
      _ < (L_b + 1) * (ε / (L_b + 1)) := by nlinarith [abs_nonneg (s'.1 - s.1)]
      _ = ε := mul_div_cancel₀ ε (by positivity)
  have hγ₁_0 : ∀ w : ball (0 : ℂ) 1, (γ₁_fun 0).1.1 w = Complex.normalizedBlaschkeFactor a w.1 := by
    intro w
    rw [hγ₁_val 0 w, normalizedBlaschkeFactor_eq_div_norm ha0, div_norm_eq_conj_div_norm ha0]
    dsimp only [u_neg]; simp only [Icc.coe_zero, sub_zero, Complex.ofReal_one, one_mul]; ring
  have hγ₁_1 : γ₁_fun 1 = constInner u_neg * coordInner := by
    apply Subtype.ext; apply Subtype.ext; ext w
    rw [hγ₁_val 1 w]; change _ = (u_neg : ℂ) * w.1; simp
  have hjoin₁ : InSamePathComponent (γ₁_fun 0) (constInner u_neg * coordInner) :=
    ⟨⟨⟨γ₁_fun, hcont₁⟩, rfl, hγ₁_1⟩⟩
  have hjoin₂ : InSamePathComponent (constInner u_neg * coordInner) coordInner := by
    have h := (inSamePathComponent_constInner_one u_neg).mul (.refl coordInner)
    rwa [one_mul] at h
  exact ⟨γ₁_fun 0, hγ₁_0, hjoin₁.trans hjoin₂⟩

/-- **Shift-component connectedness for fine strip-cone Blaschke products
($\widetilde{\mathcal{H}}_{SC}$)**: every $B \in \widetilde{\mathcal{H}}_{SC}$ satisfies
$B \sim z B$ in $\mathcal{F}$. -/
theorem inSamePathComponent_coordInner_mul_of_memFineStripConeClass {B : InnerFunctionSpace}
    (hB : MemFineStripConeClass B) :
    InSamePathComponent B (coordInner * B) := by
  rcases hB with ⟨z, hBz, hz_fine⟩
  rcases hBz with ⟨u_B, m, hz_bl, hz0, hB_eq⟩
  obtain ⟨u_ξ, hz'_fine⟩ := exists_rot_isFineZeroSeqAtOne hz_fine
  obtain ⟨N, hzN', hzN1', _, hjoin_tail⟩ :=
    exists_tail_blaschke_path_of_isFineZeroSeqAtOne hz'_fine u_ξ
  have huξ_cancel : ∀ k, (u_ξ : ℂ) * (starRingEnd ℂ (u_ξ : ℂ) * z k) = z k := fun k ↦ by
    rw [← mul_assoc, Complex.mul_conj', Circle.norm_coe, Complex.ofReal_one, one_pow, one_mul]
  have hzN : Complex.IsBlaschkeSeq (fun k ↦ z (k + N)) :=
    ⟨fun k ↦ hz_bl.1 (k + N), (summable_nat_add_iff N).mpr hz_bl.2⟩
  have hzN1 : Complex.IsBlaschkeSeq (fun k ↦ z (k + (N + 1))) :=
    ⟨fun k ↦ hz_bl.1 (k + (N + 1)), (summable_nat_add_iff (N + 1)).mpr hz_bl.2⟩
  have hseq_eq : ∀ {a b : ℕ → ℂ} (hab : ∀ k, a k = b k)
      (ha : Complex.IsBlaschkeSeq a) (hb : Complex.IsBlaschkeSeq b),
      blaschkeInner 1 ha = blaschkeInner 1 hb := by
    intro a b hab ha hb
    have hfun : a = b := funext hab; subst hfun
    apply InnerFunctionSpace.ext
    change Complex.blaschkeSeqHInfty 1 ha = Complex.blaschkeSeqHInfty 1 hb
    apply Subtype.ext; ext w; rfl
  have htail0_eq : blaschkeInner 1 hzN' = blaschkeInner 1 hzN :=
    hseq_eq (fun k ↦ huξ_cancel (k + N)) hzN' hzN
  have htail1_eq : blaschkeInner 1 hzN1' = blaschkeInner 1 hzN1 :=
    hseq_eq (fun k ↦ huξ_cancel (k + (N + 1))) hzN1' hzN1
  rw [htail0_eq, htail1_eq] at hjoin_tail
  obtain ⟨b_N, hb_N_val, hb_N_join⟩ := single_factor_joined_coordInner (hz_bl.1 N) (hz0 N)
  have hfac_tail : blaschkeInner 1 hzN = b_N * blaschkeInner 1 hzN1 := by
    apply InnerFunctionSpace.ext
    rw [coe_mul_innerFunctionSpace, coe_blaschkeInner, coe_blaschkeInner]
    apply Subtype.ext; ext w
    change Complex.blaschkeSeqMap 1 (fun k ↦ z (k + N)) w.1 =
      b_N.1.1 w * Complex.blaschkeSeqMap 1 (fun k ↦ z (k + (N + 1))) w.1
    rw [hb_N_val w, Complex.blaschkeSeqMap_def, Complex.blaschkeSeqMap_def, Circle.coe_one,
      one_mul, one_mul]
    set g : ℕ → ℂ := fun k ↦ Complex.normalizedBlaschkeFactor (z (k + N)) w.1
    have hg_succ : ∀ k, g (k + 1) = Complex.normalizedBlaschkeFactor (z (k + (N + 1))) w.1 := by
      intro k; dsimp only [g]; rw [Nat.add_right_comm k 1 N, Nat.add_assoc]
    have hm1 : Multipliable (fun k : ℕ ↦ g (k + 1)) := by
      simp_rw [hg_succ]; exact Complex.multipliable_normalizedBlaschkeFactor hzN1 w.2
    have hprod1 := tprod_eq_zero_mul' hm1
    simp_rw [hg_succ] at hprod1
    have hg0 : g 0 = Complex.normalizedBlaschkeFactor (z N) w.1 := by simp [g]
    rw [hg0] at hprod1; exact hprod1
  have htail1_shift : InSamePathComponent (blaschkeInner 1 hzN1)
      (coordInner * blaschkeInner 1 hzN1) := by
    refine hjoin_tail.symm.trans ?_; rw [hfac_tail]; exact hb_N_join.mul (.refl _)
  have hhead_fac : HasInnerFactor (blaschkeInner 1 hzN1) B := by
    have hinj : Function.Injective (fun k : ℕ ↦ k + (N + 1)) := add_left_injective (N + 1)
    have hB_zeros : IsBlaschkeProductWithZeros B z := ⟨u_B, m, hz_bl, hz0, hB_eq⟩
    obtain ⟨B₁, hz₁, rfl, _, hfac₁⟩ := hasInnerFactor_blaschkeInner_comp hB_zeros hinj
    have hB₁_eq : blaschkeInner 1 hz₁ = blaschkeInner 1 hzN1 :=
      hseq_eq (fun _ ↦ rfl) hz₁ hzN1
    rwa [hB₁_eq] at hfac₁
  exact inSamePathComponent_coordInner_mul_of_hasInnerFactor hhead_fac htail1_shift

/-- **Main Theorem on $\mathcal{H}_{SC}$**: for every strip-cone Blaschke product $B \in
\mathcal{H}_{SC}$, $B$ and $z B$ belong to the same path-connected component of the inner function
space $\mathcal{F}$ under the uniform $H^\infty(\mathbb{D})$ norm topology. -/
theorem inSamePathComponent_coordInner_mul_of_memStripConeBlaschkeClass
    {B : InnerFunctionSpace} (hB : MemStripConeBlaschkeClass B) :
    InSamePathComponent B (coordInner * B) := by
  obtain ⟨Btilde, hBtilde_fine, hfac⟩ := exists_fine_factor hB
  exact inSamePathComponent_coordInner_mul_of_hasInnerFactor hfac
    (inSamePathComponent_coordInner_mul_of_memFineStripConeClass hBtilde_fine)

/-- Concrete non-vacuity instantiation: the explicit infinite Blaschke product
`exampleStripConeBlaschke` with zeros $z_n = 1 - 2^{-(n+1)} \in SC(1, \frac{\pi}{2}, -1, 1)$ lies
in the same path-connected component of $\mathcal{F}$ as
$z \cdot \mathrm{exampleStripConeBlaschke}$. -/
theorem inSamePathComponent_coordInner_mul_exampleStripConeBlaschke :
    InSamePathComponent exampleStripConeBlaschke (coordInner * exampleStripConeBlaschke) :=
  inSamePathComponent_coordInner_mul_of_memStripConeBlaschkeClass
    memStripConeBlaschkeClass_exampleStripConeBlaschke

end Papers.arxiv_2302_00830
