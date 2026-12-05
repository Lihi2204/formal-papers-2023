module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yiyu Tang, "A Simple Observation on
   Heisenberg-Like Uncertainty Principles", arXiv:2304.13450, https://arxiv.org/abs/2304.13450,
   DOI: https://doi.org/10.1007/s10958-022-06221-z. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import TauCeti.Analysis.Distribution.SchwartzSpace.Gaussian

import Mathlib.Analysis.Normed.Module.Connected
import TauCeti.Analysis.Distribution.SchwartzSpace.Fourier

/-!
# Heisenberg-Like $L^p$ Uncertainty Ratios on Schwartz Space

This module defines the $L^q$-to-$L^p$ Heisenberg uncertainty ratio $F_{q,p}$ and the
$L^q$-to-$L^2$ ratio $F_q$ on the real complex-valued Schwartz space
$\mathscr{S}(\mathbb{R}, \mathbb{C})$ (with Mathlib's Fourier transform
$\hat{f}(\xi) = \int_{\mathbb{R}} f(x)\,\mathrm{e}^{-2\pi\mathrm{i} x \xi}\,\mathrm{d}x$ and
Lebesgue $L^p$ norm), establishes positivity, multiplicativity, and Fourier invariance, proves
continuity of $f \mapsto \|f\|_p$, $f \mapsto \|\hat{f}\|_p$, and $F_{q,p}$ on
$\mathscr{S}(\mathbb{R}, \mathbb{C}) \setminus \{0\}$, and concludes that the image of $F_{q,p}$
(and in particular $F_q$) is a connected interval in $(0, \infty)$.

## Main declarations

* `Papers.arxiv_2304_13450.heisenbergLpRatio`: the general ratio
  $F_{q,p}(f) = \|f\|_q \|\hat{f}\|_q / (\|f\|_p \|\hat{f}\|_p)$.
* `Papers.arxiv_2304_13450.heisenbergLpRatio_def`: definitional unfolding lemma for
  `heisenbergLpRatio`.
* `Papers.arxiv_2304_13450.heisenbergRatio`: the $p = 2$ ratio $F_q(f) = F_{q,2}(f)$.
* `Papers.arxiv_2304_13450.heisenbergRatio_def`: definitional unfolding lemma for
  `heisenbergRatio`.
* `Papers.arxiv_2304_13450.heisenbergRatio_eq_div`: simplification of `heisenbergRatio` via
  Plancherel's identity $\|\hat{f}\|_2 = \|f\|_2$.
* `Papers.arxiv_2304_13450.norm_toLp_pos`: strict positivity of $\|f\|_p$ for $f \neq 0$ and
  $0 < p$.
* `Papers.arxiv_2304_13450.norm_fourier_toLp_pos`: strict positivity of $\|\hat{f}\|_p$ for
  $f \neq 0$ and $0 < p$.
* `Papers.arxiv_2304_13450.heisenbergLpRatio_pos`: strict positivity of $F_{q,p}(f)$ for
  $f \neq 0$ and $0 < q, p$.
* `Papers.arxiv_2304_13450.heisenbergRatio_pos`: strict positivity of $F_q(f)$ for $f \neq 0$
  and $0 < q$.
* `Papers.arxiv_2304_13450.heisenbergLpRatio_self`: $F_{p,p}(f) = 1$ for $f \neq 0$ and $0 < p$.
* `Papers.arxiv_2304_13450.heisenbergLpRatio_mul_heisenbergLpRatio`: chain identity
  $F_{q,r}(f) F_{r,p}(f) = F_{q,p}(f)$ for $f \neq 0$ and $0 < r$.
* `Papers.arxiv_2304_13450.norm_toLp_fourier_fourier`: double Fourier transform preserves $L^p$
  norms, $\|\hat{\hat{f}}\|_p = \|f\|_p$.
* `Papers.arxiv_2304_13450.heisenbergLpRatio_fourier`: Fourier invariance
  $F_{q,p}(\hat{f}) = F_{q,p}(f)$.
* `Papers.arxiv_2304_13450.fourierHomeomorph`: the Fourier transform as a self-homeomorphism of
  $\mathscr{S}(\mathbb{R}, \mathbb{C})$.
* `Papers.arxiv_2304_13450.fourierHomeomorph_apply`,
  `Papers.arxiv_2304_13450.fourierHomeomorph_symm_apply`: evaluation lemmas for
  `fourierHomeomorph`.
* `Papers.arxiv_2304_13450.tendsto_toLp_of_tendsto`: convergence in
  $\mathscr{S}(\mathbb{R}, \mathbb{C})$ implies convergence in $L^p$ for $1 \le p$.
* `Papers.arxiv_2304_13450.continuous_norm_toLp`: continuity of $f \mapsto \|f\|_p$ on
  $\mathscr{S}(\mathbb{R}, \mathbb{C})$ for $1 \le p$.
* `Papers.arxiv_2304_13450.continuous_norm_fourier_toLp`: continuity of
  $f \mapsto \|\hat{f}\|_p$ on $\mathscr{S}(\mathbb{R}, \mathbb{C})$ for $1 \le p$.
* `Papers.arxiv_2304_13450.continuousOn_heisenbergLpRatio`: continuity of $F_{q,p}$ on
  $\mathscr{S}(\mathbb{R}, \mathbb{C}) \setminus \{0\}$ for $1 \le q, p$.
* `Papers.arxiv_2304_13450.continuousOn_heisenbergRatio`: continuity of $F_q$ on
  $\mathscr{S}(\mathbb{R}, \mathbb{C}) \setminus \{0\}$ for $1 \le q$.
* `Papers.arxiv_2304_13450.one_lt_rank_real_schwartz`: the real rank of
  $\mathscr{S}(\mathbb{R}, \mathbb{C})$ strictly exceeds $1$.
* `Papers.arxiv_2304_13450.isConnected_compl_zero_schwartz`: connectedness of
  $\mathscr{S}(\mathbb{R}, \mathbb{C}) \setminus \{0\}$.
* `Papers.arxiv_2304_13450.isConnected_image_heisenbergLpRatio`: connectedness of the image of
  $F_{q,p}$ on $\mathscr{S}(\mathbb{R}, \mathbb{C}) \setminus \{0\}$ for $1 \le q, p$.
* `Papers.arxiv_2304_13450.isConnected_image_heisenbergRatio`: connectedness of the image of
  $F_q$ on $\mathscr{S}(\mathbb{R}, \mathbb{C}) \setminus \{0\}$ for $1 \le q$.
* `Papers.arxiv_2304_13450.ordConnected_image_heisenbergLpRatio`: interval property
  (`Set.OrdConnected`) of the image of $F_{q,p}$ for $1 \le q, p$.
* `Papers.arxiv_2304_13450.image_heisenbergLpRatio_subset_Ioi`: positivity of the image of
  $F_{q,p}$ in $(0, \infty)$ for $0 < q, p$.
* `Papers.arxiv_2304_13450.ordConnected_image_heisenbergRatio`: interval property
  (`Set.OrdConnected`) of the image of $F_q$ for $1 \le q$.
* `Papers.arxiv_2304_13450.image_heisenbergRatio_subset_Ioi`: positivity of the image of $F_q$
  in $(0, \infty)$ for $0 < q$.
* `Papers.arxiv_2304_13450.norm_toLp_ne_integral_rpow_rpow_gaussian`: counterexample witness
  showing that for $g(x) = \mathrm{e}^{-\pi x^2}$ and $q = 2$, $\|g\|_{L^2}$ differs from
  $(\int_{\mathbb{R}} |g|^2\,\mathrm{d}x)^2$.

## Source correspondence

Formalizes the foundational definitions and Section 2 preliminaries of Yiyu Tang,
*A solution to a question by A.Wigderson and Y.Wigderson* (`arXiv:2304.13450v1`):
* Section 1 Question (Wigderson–Wigderson, Conjecture 4.13) and Theorem 1.2:
  `Papers.arxiv_2304_13450.heisenbergLpRatio`, `Papers.arxiv_2304_13450.heisenbergRatio`,
  `Papers.arxiv_2304_13450.heisenbergRatio_eq_div`.
* Section 1 line 61 notation check:
  `Papers.arxiv_2304_13450.norm_toLp_ne_integral_rpow_rpow_gaussian`.
* Section 2, Fact 2.1: `Papers.arxiv_2304_13450.fourierHomeomorph`,
  `Papers.arxiv_2304_13450.tendsto_toLp_of_tendsto`,
  `Papers.arxiv_2304_13450.continuous_norm_toLp`.
* Section 2, Proposition 2.2: `Papers.arxiv_2304_13450.continuous_norm_fourier_toLp`,
  `Papers.arxiv_2304_13450.continuousOn_heisenbergLpRatio`,
  `Papers.arxiv_2304_13450.continuousOn_heisenbergRatio`,
  `Papers.arxiv_2304_13450.one_lt_rank_real_schwartz`,
  `Papers.arxiv_2304_13450.isConnected_compl_zero_schwartz`,
  `Papers.arxiv_2304_13450.isConnected_image_heisenbergLpRatio`,
  `Papers.arxiv_2304_13450.isConnected_image_heisenbergRatio`,
  `Papers.arxiv_2304_13450.ordConnected_image_heisenbergLpRatio`,
  `Papers.arxiv_2304_13450.image_heisenbergLpRatio_subset_Ioi`,
  `Papers.arxiv_2304_13450.ordConnected_image_heisenbergRatio`,
  `Papers.arxiv_2304_13450.image_heisenbergRatio_subset_Ioi`.
-/

public section

namespace Papers.arxiv_2304_13450

open MeasureTheory SchwartzMap
open scoped ENNReal FourierTransform SchwartzMap

/-- For a Schwartz function `f : 𝓢(ℝ, ℂ)` and exponents `q, p : ℝ≥0∞`, the Heisenberg-like
`L^q`-to-`L^p` ratio `‖f‖_q ‖𝓕 f‖_q / (‖f‖_p ‖𝓕 f‖_p)`. -/
noncomputable def heisenbergLpRatio (f : 𝓢(ℝ, ℂ)) (q p : ℝ≥0∞) : ℝ :=
  ‖f.toLp q volume‖ * ‖(𝓕 f).toLp q volume‖ /
    (‖f.toLp p volume‖ * ‖(𝓕 f).toLp p volume‖)

/-- Definitional unfolding lemma for `Papers.arxiv_2304_13450.heisenbergLpRatio`. -/
theorem heisenbergLpRatio_def (f : 𝓢(ℝ, ℂ)) (q p : ℝ≥0∞) :
    heisenbergLpRatio f q p =
      ‖f.toLp q volume‖ * ‖(𝓕 f).toLp q volume‖ /
        (‖f.toLp p volume‖ * ‖(𝓕 f).toLp p volume‖) := by
  rfl

/-- For a Schwartz function `f : 𝓢(ℝ, ℂ)` and an exponent `q : ℝ≥0∞`, the Heisenberg-like
`L^q`-to-`L^2` ratio `‖f‖_q ‖𝓕 f‖_q / (‖f‖_2 ‖𝓕 f‖_2)`. -/
noncomputable def heisenbergRatio (f : 𝓢(ℝ, ℂ)) (q : ℝ≥0∞) : ℝ :=
  heisenbergLpRatio f q 2

/-- Definitional unfolding lemma for `Papers.arxiv_2304_13450.heisenbergRatio`. -/
theorem heisenbergRatio_def (f : 𝓢(ℝ, ℂ)) (q : ℝ≥0∞) :
    heisenbergRatio f q = heisenbergLpRatio f q 2 := by
  rfl

/-- By Plancherel's identity `‖𝓕 f‖_2 = ‖f‖_2`, `heisenbergRatio` simplifies to
`‖f‖_q ‖𝓕 f‖_q / ‖f‖_2 ^ 2`. -/
theorem heisenbergRatio_eq_div (f : 𝓢(ℝ, ℂ)) (q : ℝ≥0∞) :
    heisenbergRatio f q =
      ‖f.toLp q volume‖ * ‖(𝓕 f).toLp q volume‖ / ‖f.toLp 2 volume‖ ^ 2 := by
  rw [heisenbergRatio_def, heisenbergLpRatio_def, norm_fourier_toL2_eq, sq]

/-- A nonzero Schwartz function has strictly positive `L^p` norm for every `0 < p`. -/
theorem norm_toLp_pos {f : 𝓢(ℝ, ℂ)} (hf : f ≠ 0) {p : ℝ≥0∞} (hp : 0 < p) :
    0 < ‖f.toLp p volume‖ := by
  have hnn : 0 ≤ ‖f.toLp p volume‖ := by
    rw [norm_toLp]
    exact ENNReal.toReal_nonneg
  refine lt_of_le_of_ne hnn (Ne.symm fun h ↦ hf ?_)
  have h0 : f.toLp p volume = 0 := (Lp.norm_eq_zero_iff hp).mp h
  refine injective_toLp p volume (h0.trans ?_)
  exact Lp.ext ((AEEqFun.coeFn_zero (α := ℝ) (β := ℂ) (μ := volume)).trans
    (coeFn_toLp 0 p volume).symm)

/-- The Fourier transform of a nonzero Schwartz function has strictly positive `L^p` norm for
every `0 < p`. -/
theorem norm_fourier_toLp_pos {f : 𝓢(ℝ, ℂ)} (hf : f ≠ 0) {p : ℝ≥0∞} (hp : 0 < p) :
    0 < ‖(𝓕 f).toLp p volume‖ := by
  refine norm_toLp_pos (fun h ↦ hf ?_) hp
  exact (FourierTransform.fourierCLE ℂ 𝓢(ℝ, ℂ)).injective (by simpa using h)

/-- For `f ≠ 0` and `0 < q, p`, the ratio `heisenbergLpRatio f q p` is strictly positive. -/
theorem heisenbergLpRatio_pos {f : 𝓢(ℝ, ℂ)} (hf : f ≠ 0) {q p : ℝ≥0∞}
    (hq : 0 < q) (hp : 0 < p) : 0 < heisenbergLpRatio f q p := by
  rw [heisenbergLpRatio_def]
  exact div_pos (mul_pos (norm_toLp_pos hf hq) (norm_fourier_toLp_pos hf hq))
    (mul_pos (norm_toLp_pos hf hp) (norm_fourier_toLp_pos hf hp))

/-- For `f ≠ 0` and `0 < q`, the ratio `heisenbergRatio f q` is strictly positive. -/
theorem heisenbergRatio_pos {f : 𝓢(ℝ, ℂ)} (hf : f ≠ 0) {q : ℝ≥0∞} (hq : 0 < q) :
    0 < heisenbergRatio f q :=
  heisenbergLpRatio_pos hf hq (by norm_num)

/-- For `f ≠ 0` and `0 < p`, `heisenbergLpRatio f p p = 1`. -/
@[simp]
theorem heisenbergLpRatio_self {f : 𝓢(ℝ, ℂ)} (hf : f ≠ 0) {p : ℝ≥0∞} (hp : 0 < p) :
    heisenbergLpRatio f p p = 1 := by
  rw [heisenbergLpRatio_def,
    div_self (mul_pos (norm_toLp_pos hf hp) (norm_fourier_toLp_pos hf hp)).ne']

/-- Multiplicative chain rule `F_{q,r}(f) * F_{r,p}(f) = F_{q,p}(f)` for `f ≠ 0` and
`0 < r`. -/
theorem heisenbergLpRatio_mul_heisenbergLpRatio {f : 𝓢(ℝ, ℂ)} (hf : f ≠ 0) {q r p : ℝ≥0∞}
    (hr : 0 < r) :
    heisenbergLpRatio f q r * heisenbergLpRatio f r p = heisenbergLpRatio f q p := by
  have hr_pos := mul_pos (norm_toLp_pos hf hr) (norm_fourier_toLp_pos hf hr)
  rw [heisenbergLpRatio_def, heisenbergLpRatio_def, heisenbergLpRatio_def]
  exact div_mul_div_cancel₀ hr_pos.ne'

/-- Applying the Fourier transform twice preserves the `L^p` norm of any Schwartz function. -/
theorem norm_toLp_fourier_fourier (f : 𝓢(ℝ, ℂ)) (p : ℝ≥0∞) :
    ‖(𝓕 (𝓕 f)).toLp p volume‖ = ‖f.toLp p volume‖ := by
  have hcomp : (⇑(𝓕 (𝓕 f) : 𝓢(ℝ, ℂ)) : ℝ → ℂ) = f ∘ Neg.neg := by
    ext x
    have hinv := fourierInv_apply_eq_fourier_neg (𝓕 f) (-x)
    rw [FourierTransform.fourierInv_fourier_eq, neg_neg] at hinv
    exact hinv.symm
  rw [norm_toLp, norm_toLp, hcomp,
    eLpNorm_comp_measurePreserving f.continuous.aestronglyMeasurable
      (Measure.measurePreserving_neg volume)]

/-- The Heisenberg-like `L^q`-to-`L^p` ratio is invariant under the Fourier transform. -/
@[simp]
theorem heisenbergLpRatio_fourier (f : 𝓢(ℝ, ℂ)) (q p : ℝ≥0∞) :
    heisenbergLpRatio (𝓕 f) q p = heisenbergLpRatio f q p := by
  rw [heisenbergLpRatio_def, heisenbergLpRatio_def, norm_toLp_fourier_fourier,
    norm_toLp_fourier_fourier]
  ring

/-- The Fourier transform as a homeomorphism of `𝓢(ℝ, ℂ)` onto itself. -/
noncomputable def fourierHomeomorph : 𝓢(ℝ, ℂ) ≃ₜ 𝓢(ℝ, ℂ) :=
  (FourierTransform.fourierCLE ℂ 𝓢(ℝ, ℂ)).toHomeomorph

@[simp]
theorem fourierHomeomorph_apply (f : 𝓢(ℝ, ℂ)) :
    fourierHomeomorph f = 𝓕 f := by
  rfl

@[simp]
theorem fourierHomeomorph_symm_apply (f : 𝓢(ℝ, ℂ)) :
    fourierHomeomorph.symm f = 𝓕⁻ f := by
  rfl

/-- Convergence in `𝓢(ℝ, ℂ)` implies convergence in `L^p` for every `1 ≤ p`. -/
theorem tendsto_toLp_of_tendsto {ι : Type*} {l : Filter ι} {u : ι → 𝓢(ℝ, ℂ)}
    {f : 𝓢(ℝ, ℂ)} {p : ℝ≥0∞} (hp : 1 ≤ p) (hu : Filter.Tendsto u l (nhds f)) :
    have : Fact (1 ≤ p) := ⟨hp⟩
    Filter.Tendsto (fun n ↦ (u n).toLp p volume) l (nhds (f.toLp p volume)) := by
  have : Fact (1 ≤ p) := ⟨hp⟩
  exact (continuous_toLp (E := ℝ) (F := ℂ) (p := p) (μ := volume)).continuousAt.tendsto.comp hu

/-- For `1 ≤ p`, the `L^p` norm `f ↦ ‖f.toLp p volume‖` is continuous on `𝓢(ℝ, ℂ)`. -/
theorem continuous_norm_toLp {p : ℝ≥0∞} (hp : 1 ≤ p) :
    Continuous (fun f : 𝓢(ℝ, ℂ) ↦ ‖f.toLp p volume‖) := by
  have : Fact (1 ≤ p) := ⟨hp⟩
  exact continuous_norm.comp (continuous_toLp (E := ℝ) (F := ℂ) (p := p) (μ := volume))

/-- For `1 ≤ p`, the Fourier-side `L^p` norm `f ↦ ‖(𝓕 f).toLp p volume‖` is continuous on
`𝓢(ℝ, ℂ)`. -/
theorem continuous_norm_fourier_toLp {p : ℝ≥0∞} (hp : 1 ≤ p) :
    Continuous (fun f : 𝓢(ℝ, ℂ) ↦ ‖(𝓕 f).toLp p volume‖) :=
  (continuous_norm_toLp hp).comp fourierHomeomorph.continuous

/-- For `1 ≤ q` and `1 ≤ p`, the ratio `f ↦ heisenbergLpRatio f q p` is continuous on
`𝓢(ℝ, ℂ) \ {0}`. -/
theorem continuousOn_heisenbergLpRatio {q p : ℝ≥0∞} (hq : 1 ≤ q) (hp : 1 ≤ p) :
    ContinuousOn (fun f : 𝓢(ℝ, ℂ) ↦ heisenbergLpRatio f q p) ({0}ᶜ) := by
  have hnum : ContinuousOn (fun f : 𝓢(ℝ, ℂ) ↦ ‖f.toLp q volume‖ * ‖(𝓕 f).toLp q volume‖)
      ({0}ᶜ) :=
    ((continuous_norm_toLp hq).mul (continuous_norm_fourier_toLp hq)).continuousOn
  have hden : ContinuousOn (fun f : 𝓢(ℝ, ℂ) ↦ ‖f.toLp p volume‖ * ‖(𝓕 f).toLp p volume‖)
      ({0}ᶜ) :=
    ((continuous_norm_toLp hp).mul (continuous_norm_fourier_toLp hp)).continuousOn
  have hne : ∀ f ∈ ({0}ᶜ : Set 𝓢(ℝ, ℂ)),
      ‖f.toLp p volume‖ * ‖(𝓕 f).toLp p volume‖ ≠ 0 := by
    intro f hf
    have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
    exact (mul_pos (norm_toLp_pos hf hp0) (norm_fourier_toLp_pos hf hp0)).ne'
  exact (hnum.div hden hne).congr (fun f _ ↦ heisenbergLpRatio_def f q p)

/-- For `1 ≤ q`, the ratio `f ↦ heisenbergRatio f q` is continuous on `𝓢(ℝ, ℂ) \ {0}`. -/
theorem continuousOn_heisenbergRatio {q : ℝ≥0∞} (hq : 1 ≤ q) :
    ContinuousOn (fun f : 𝓢(ℝ, ℂ) ↦ heisenbergRatio f q) ({0}ᶜ) :=
  continuousOn_heisenbergLpRatio hq (by norm_num)

/-- The real vector-space rank of `𝓢(ℝ, ℂ)` strictly exceeds `1`. -/
theorem one_lt_rank_real_schwartz : 1 < Module.rank ℝ 𝓢(ℝ, ℂ) := by
  have hb1 : (0 : ℝ) < (1 : ℂ).re := by simp
  have hb2 : (0 : ℝ) < (2 : ℂ).re := by simp
  let v : Fin 2 → 𝓢(ℝ, ℂ) := ![gaussian hb1, gaussian hb2]
  have hv : LinearIndependent ℝ v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have h0 : ∑ i : Fin 2, c i • v i 0 = 0 := by
      have hx := congrArg (fun f : 𝓢(ℝ, ℂ) ↦ f 0) hc
      simpa using hx
    have h1 : ∑ i : Fin 2, c i • v i 1 = 0 := by
      have hx := congrArg (fun f : 𝓢(ℝ, ℂ) ↦ f 1) hc
      simpa using hx
    simp only [Fin.sum_univ_two, v, Matrix.cons_val_zero, Matrix.cons_val_one,
      gaussian_apply, Complex.real_smul, norm_zero, norm_one] at h0 h1
    have h0r : c 0 + c 1 = 0 := by
      simpa using congrArg Complex.re h0
    have h1r : c 0 * Real.exp (-1) + c 1 * Real.exp (-2) = 0 := by
      have hre := congrArg Complex.re h1
      simpa [Complex.exp_re] using hre
    have hc1 : c 1 = -c 0 := eq_neg_of_add_eq_zero_right h0r
    rw [hc1] at h1r
    have hfac : c 0 * (Real.exp (-1) - Real.exp (-2)) = 0 := by linarith
    have hexp : Real.exp (-1) - Real.exp (-2) ≠ 0 :=
      sub_ne_zero.mpr (Real.exp_lt_exp.mpr (by norm_num)).ne'
    have hc0 : c 0 = 0 := (mul_eq_zero.mp hfac).resolve_right hexp
    intro i
    fin_cases i
    · exact hc0
    · simpa [hc0] using hc1
  have hle : (2 : Cardinal) ≤ Module.rank ℝ 𝓢(ℝ, ℂ) := by
    simpa using hv.cardinal_le_rank
  exact lt_of_lt_of_le (by norm_num) hle

/-- The complement of zero in `𝓢(ℝ, ℂ)` is connected. -/
theorem isConnected_compl_zero_schwartz : IsConnected ({0}ᶜ : Set 𝓢(ℝ, ℂ)) :=
  isConnected_compl_singleton_of_one_lt_rank one_lt_rank_real_schwartz 0

/-- For `1 ≤ q` and `1 ≤ p`, the image of `heisenbergLpRatio · q p` on `𝓢(ℝ, ℂ) \ {0}` is
connected. -/
theorem isConnected_image_heisenbergLpRatio {q p : ℝ≥0∞} (hq : 1 ≤ q) (hp : 1 ≤ p) :
    IsConnected ((fun f : 𝓢(ℝ, ℂ) ↦ heisenbergLpRatio f q p) '' ({0} : Set 𝓢(ℝ, ℂ))ᶜ) :=
  isConnected_compl_zero_schwartz.image _ (continuousOn_heisenbergLpRatio hq hp)

/-- For `1 ≤ q`, the image of `heisenbergRatio · q` on `𝓢(ℝ, ℂ) \ {0}` is connected. -/
theorem isConnected_image_heisenbergRatio {q : ℝ≥0∞} (hq : 1 ≤ q) :
    IsConnected ((fun f : 𝓢(ℝ, ℂ) ↦ heisenbergRatio f q) '' ({0} : Set 𝓢(ℝ, ℂ))ᶜ) :=
  isConnected_image_heisenbergLpRatio hq (by norm_num)

/-- For `1 ≤ q` and `1 ≤ p`, the image of `heisenbergLpRatio · q p` on `𝓢(ℝ, ℂ) \ {0}` is an
interval (`Set.OrdConnected`). -/
theorem ordConnected_image_heisenbergLpRatio {q p : ℝ≥0∞} (hq : 1 ≤ q) (hp : 1 ≤ p) :
    Set.OrdConnected ((fun f : 𝓢(ℝ, ℂ) ↦ heisenbergLpRatio f q p) ''
      ({0} : Set 𝓢(ℝ, ℂ))ᶜ) :=
  (isConnected_image_heisenbergLpRatio hq hp).isPreconnected.ordConnected

/-- For `0 < q` and `0 < p`, every value of `heisenbergLpRatio · q p` on `𝓢(ℝ, ℂ) \ {0}`
lies in `(0, ∞)`. -/
theorem image_heisenbergLpRatio_subset_Ioi {q p : ℝ≥0∞} (hq : 0 < q) (hp : 0 < p) :
    ((fun f : 𝓢(ℝ, ℂ) ↦ heisenbergLpRatio f q p) '' ({0} : Set 𝓢(ℝ, ℂ))ᶜ) ⊆ Set.Ioi 0 := by
  rintro _ ⟨f, hf, rfl⟩
  exact heisenbergLpRatio_pos hf hq hp

/-- For `1 ≤ q`, the image of `heisenbergRatio · q` on `𝓢(ℝ, ℂ) \ {0}` is an interval
(`Set.OrdConnected`). -/
theorem ordConnected_image_heisenbergRatio {q : ℝ≥0∞} (hq : 1 ≤ q) :
    Set.OrdConnected ((fun f : 𝓢(ℝ, ℂ) ↦ heisenbergRatio f q) '' ({0} : Set 𝓢(ℝ, ℂ))ᶜ) :=
  ordConnected_image_heisenbergLpRatio hq (by norm_num)

/-- For `0 < q`, every value of `heisenbergRatio · q` on `𝓢(ℝ, ℂ) \ {0}` lies in `(0, ∞)`. -/
theorem image_heisenbergRatio_subset_Ioi {q : ℝ≥0∞} (hq : 0 < q) :
    ((fun f : 𝓢(ℝ, ℂ) ↦ heisenbergRatio f q) '' ({0} : Set 𝓢(ℝ, ℂ))ᶜ) ⊆ Set.Ioi 0 :=
  image_heisenbergLpRatio_subset_Ioi hq (by norm_num)

/-- Witness on the Gaussian `x ↦ exp (-π x²)` at `q = 2` showing that the genuine `L^2` norm
`‖g.toLp 2 volume‖` differs from `(∫ x, ‖g x‖ ^ (2 : ℝ)) ^ (2 : ℝ)`. -/
theorem norm_toLp_ne_integral_rpow_rpow_gaussian :
    let g : 𝓢(ℝ, ℂ) := SchwartzMap.gaussian (by simpa using Real.pi_pos :
      (0 : ℝ) < (Real.pi : ℂ).re)
    ‖g.toLp 2 volume‖ ≠ (∫ x : ℝ, ‖g x‖ ^ (2 : ℝ)) ^ (2 : ℝ) := by
  intro g h
  set I : ℝ := ∫ x : ℝ, ‖g x‖ ^ (2 : ℝ)
  have hI_eq : I = Real.sqrt (1 / 2) := by
    have hfun :
        (fun x : ℝ ↦ ‖g x‖ ^ (2 : ℝ)) = fun x : ℝ ↦ Real.exp (-(2 * Real.pi) * x ^ 2) := by
      ext x
      dsimp only [g]
      rw [gaussian_apply (V := ℝ) (by simpa using Real.pi_pos : (0 : ℝ) < (Real.pi : ℂ).re) x,
        Complex.norm_exp, Real.rpow_two, ← Real.exp_nat_mul]
      congr 1
      simp only [neg_mul, Complex.neg_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Real.norm_eq_abs, ← Complex.ofReal_pow, sq_abs]
      ring
    simp only [I, hfun, integral_gaussian, div_eq_mul_inv, mul_inv]
    rw [mul_left_comm, mul_inv_cancel₀ Real.pi_ne_zero, mul_one, one_mul]
  have hI_nonneg : 0 ≤ I := integral_nonneg fun _ ↦ by positivity
  have hI_sq : I ^ 2 = 1 / 2 := by
    rw [hI_eq, Real.sq_sqrt (by norm_num)]
  have hnorm : ‖g.toLp 2 volume‖ = I ^ (2 : ℝ)⁻¹ := by
    rw [norm_toLp' (by norm_num) (by norm_num)]
    simp [I]
  rw [hnorm] at h
  have hpow : (I ^ (2 : ℝ)⁻¹) ^ (4 : ℕ) = (I ^ (2 : ℝ)) ^ (4 : ℕ) := congrArg (· ^ (4 : ℕ)) h
  have hlhs : (I ^ (2 : ℝ)⁻¹) ^ (4 : ℕ) = 1 / 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hI_nonneg]
    norm_num [hI_sq]
  have hrhs : (I ^ (2 : ℝ)) ^ (4 : ℕ) = 1 / 16 := by
    rw [Real.rpow_two, hI_sq]
    norm_num
  rw [hlhs, hrhs] at hpow
  norm_num at hpow

end Papers.arxiv_2304_13450
