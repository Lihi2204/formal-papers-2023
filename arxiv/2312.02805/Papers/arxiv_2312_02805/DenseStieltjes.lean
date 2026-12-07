module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luca Avena, Rajat Subhra Hazra, Nandan
   Malhotra, "Limiting Spectra of inhomogeneous random graphs", arXiv:2312.02805 (v1),
   https://arxiv.org/abs/2312.02805. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_02805.DenseStieltjesLip
public import TauCeti.Probability.Distributions.Uniform.Basic

import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Complex.Convex
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.Complex.Conformal.Vitali

/-!
# Dense Stieltjes Kernel, Integral Equation, and Large-`λ` Convergence

Proves Proposition 1.2(b) (`main.tex:319`, Eq. `(2.5)`) and Corollary 2.11 (`main.tex:656`)
of `arXiv:2312.02805v1` on the entire open upper half-plane `ℂ⁺ = {z : ℂ | 0 < z.im}` for all
bounded continuous symmetric kernels `IsIERKernel f` under standard Lean axioms, by Lipschitz
McShane–Whitney approximation from `DenseStieltjesLip`.

## Main declarations

* `Papers.«arxiv-2312.02805».denseStieltjesKernel`, `denseStieltjesKernel_def`: unique
  holomorphic Herglotz solution `H(z, x)` on `ℂ⁺ × [0, ∞)` for any `IsIERKernel f`.
* `Papers.«arxiv-2312.02805».differentiableOn_denseStieltjesKernel`,
  `norm_denseStieltjesKernel_le`, `im_denseStieltjesKernel_pos`,
  `continuousOn_denseStieltjesKernel`, `denseStieltjesKernel_eq`,
  `denseStieltjesKernel_unique`, `denseStieltjesKernel_eq_of_isLipschitzIERKernel`,
  `resolventTransform_denseLSD_eq_integral`: Proposition 1.2(b).
* `Papers.«arxiv-2312.02805».denseStieltjes_nonherglotz_counterexample`: non-Herglotz
  non-uniqueness witness when `0 < (H z x).im` is omitted.
* `Papers.«arxiv-2312.02805».tendsto_resolventTransform_sparseLSD_atTop`,
  `tendsto_sparseStieltjesKernel_atTop`: Corollary 2.11 (`main.tex:656`).
* `Papers.«arxiv-2312.02805».denseStieltjes_nonvacuity_witness`: joint non-vacuity check on
  `uniformMeasure 0 1` and `f(x, y) = min(max x 0, 1) * min(max y 0, 1)`.

## Source correspondence

`main.tex` (`arXiv:2312.02805v1`):
* Section 2.1, Proposition 1.2(b) (`main.tex:319`, Eq. `(2.5)`). See
  `Papers/arxiv_2312_02805/KhorunzhyFixedPoint.lean` (`dense_stieltjes_literal_sign_counterexample`)
  for the sign convention in Eq. `(2.5)` under `St_μ(z) = ∫ (x - z)⁻¹ dμ(x)`.
* Section 2.2, Corollary 2.11 (`main.tex:656`).
-/

public section

noncomputable section

open Complex Filter MeasureTheory Metric ProbabilityTheory Set Topology
open scoped BoundedContinuousFunction ENNReal NNReal Real

namespace Papers.arxiv_2312_02805

private lemma ae_nonneg_of_Iio_zero_dense {μ_w : ProbabilityMeasure ℝ}
    (hμ : (μ_w : Measure ℝ) (Set.Iio 0) = 0) : ∀ᵐ y ∂(μ_w : Measure ℝ), 0 ≤ y :=
  ae_iff.mpr (by convert hμ using 2; ext y; simp)

private lemma ae_nonneg_prod_of_Iio_zero {μ_w : ProbabilityMeasure ℝ}
    (hμ : (μ_w : Measure ℝ) (Set.Iio 0) = 0) {ι : Type*} [Fintype ι] :
    ∀ᵐ x : ι → ℝ ∂(Measure.pi fun _ : ι ↦ (μ_w : Measure ℝ)), ∀ i : ι, 0 ≤ x i := by
  rw [eventually_all]
  intro i
  have hmp := measurePreserving_eval (fun _ : ι ↦ (μ_w : Measure ℝ)) i
  rw [ae_iff, show {x : ι → ℝ | ¬ 0 ≤ x i} = Function.eval i ⁻¹' Set.Iio 0 by ext; simp,
    ← Measure.map_apply hmp.measurable measurableSet_Iio, hmp.map_eq]
  exact hμ

/-! ### General `IsIERKernel` extension (Prop 1.2(b) & Cor 2.11) -/

/-- McShane–Whitney Lipschitz approximation of a bounded continuous kernel `f` on `[0, n + 1]²`. -/
def approxLipKernel (f : ℝ → ℝ → ℝ) (C_f : ℝ) (n : ℕ) (x y : ℝ) : ℝ :=
  min C_f (sInf ((fun p : ℝ × ℝ ↦ f p.1 p.2 + ((n : ℝ) + 1) * (|x - p.1| + |y - p.2|)) ''
    (Set.Icc 0 ((n : ℝ) + 1) ×ˢ Set.Icc 0 ((n : ℝ) + 1))))

theorem approxLipKernel_def (f : ℝ → ℝ → ℝ) (C_f : ℝ) (n : ℕ) (x y : ℝ) :
    approxLipKernel f C_f n x y =
      min C_f (sInf ((fun p : ℝ × ℝ ↦ f p.1 p.2 + ((n : ℝ) + 1) * (|x - p.1| + |y - p.2|)) ''
        (Set.Icc 0 ((n : ℝ) + 1) ×ˢ Set.Icc 0 ((n : ℝ) + 1)))) := by rfl

private lemma approxLipKernel_nonneg {f : ℝ → ℝ → ℝ} (hf : IsIERKernel f) {C_f : ℝ}
    (hCf : 0 ≤ C_f) (n : ℕ) (x y : ℝ) : 0 ≤ approxLipKernel f C_f n x y := by
  refine le_min hCf (le_csInf ?_ ?_)
  · refine ⟨_, ⟨(0, 0), ⟨⟨le_rfl, by positivity⟩, ⟨le_rfl, by positivity⟩⟩, rfl⟩⟩
  · rintro _ ⟨p, hp, rfl⟩
    exact add_nonneg (hf.nonneg hp.1.1 hp.2.1) (mul_nonneg (by positivity) (by positivity))

private lemma approxLipKernel_le {f : ℝ → ℝ → ℝ} (C_f : ℝ) (n : ℕ) (x y : ℝ) :
    approxLipKernel f C_f n x y ≤ C_f := min_le_left _ _

private lemma approxLipKernel_symm {f : ℝ → ℝ → ℝ} (hf : IsIERKernel f) (C_f : ℝ) (n : ℕ)
    (x y : ℝ) : approxLipKernel f C_f n x y = approxLipKernel f C_f n y x := by
  dsimp only [approxLipKernel]
  congr 2
  ext r
  constructor
  · rintro ⟨p, hp, rfl⟩
    refine ⟨(p.2, p.1), ⟨hp.2, hp.1⟩, ?_⟩
    dsimp only
    rw [hf.symm hp.2.1 hp.1.1]
    ring
  · rintro ⟨p, hp, rfl⟩
    refine ⟨(p.2, p.1), ⟨hp.2, hp.1⟩, ?_⟩
    dsimp only
    rw [hf.symm hp.2.1 hp.1.1]
    ring

private lemma approxLipKernel_lip {f : ℝ → ℝ → ℝ} (hf : IsIERKernel f) (C_f : ℝ) (n : ℕ)
    (x₁ y₁ x₂ y₂ : ℝ) :
    |approxLipKernel f C_f n x₁ y₁ - approxLipKernel f C_f n x₂ y₂| ≤
      ((n : ℝ) + 1) * (|x₁ - x₂| + |y₁ - y₂|) := by
  let S_n : Set (ℝ × ℝ) := Set.Icc 0 ((n : ℝ) + 1) ×ˢ Set.Icc 0 ((n : ℝ) + 1)
  let g (x y : ℝ) : ℝ := sInf ((fun p : ℝ × ℝ ↦
    f p.1 p.2 + ((n : ℝ) + 1) * (|x - p.1| + |y - p.2|)) '' S_n)
  have hne (x y : ℝ) : ((fun p : ℝ × ℝ ↦
      f p.1 p.2 + ((n : ℝ) + 1) * (|x - p.1| + |y - p.2|)) '' S_n).Nonempty :=
    ⟨_, ⟨(0, 0), ⟨⟨le_rfl, by positivity⟩, ⟨le_rfl, by positivity⟩⟩, rfl⟩⟩
  have hbdd (x y : ℝ) : BddBelow ((fun p : ℝ × ℝ ↦
      f p.1 p.2 + ((n : ℝ) + 1) * (|x - p.1| + |y - p.2|)) '' S_n) :=
    ⟨0, by rintro _ ⟨p, hp, rfl⟩; exact add_nonneg (hf.nonneg hp.1.1 hp.2.1) (by positivity)⟩
  have hle (a₁ b₁ a₂ b₂ : ℝ) : g a₁ b₁ - g a₂ b₂ ≤ ((n : ℝ) + 1) * (|a₁ - a₂| + |b₁ - b₂|) := by
    have h2 : g a₁ b₁ - ((n : ℝ) + 1) * (|a₁ - a₂| + |b₁ - b₂|) ≤ g a₂ b₂ := by
      refine le_csInf (hne a₂ b₂) ?_
      rintro _ ⟨p, hp, rfl⟩
      have hp1 : |a₁ - p.1| ≤ |a₁ - a₂| + |a₂ - p.1| := by
        simpa [sub_eq_add_neg, add_assoc] using abs_add_le (a₁ - a₂) (a₂ - p.1)
      have hp2 : |b₁ - p.2| ≤ |b₁ - b₂| + |b₂ - p.2| := by
        simpa [sub_eq_add_neg, add_assoc] using abs_add_le (b₁ - b₂) (b₂ - p.2)
      have h1 := csInf_le (hbdd a₁ b₁) ⟨p, hp, rfl⟩
      dsimp only at h1 ⊢
      nlinarith [show (0 : ℝ) ≤ (n : ℝ) + 1 by positivity]
    linarith
  have hg_abs : |g x₁ y₁ - g x₂ y₂| ≤ ((n : ℝ) + 1) * (|x₁ - x₂| + |y₁ - y₂|) :=
    abs_sub_le_iff.mpr ⟨hle x₁ y₁ x₂ y₂, by simpa [abs_sub_comm] using hle x₂ y₂ x₁ y₁⟩
  have hmin : |min C_f (g x₁ y₁) - min C_f (g x₂ y₂)| ≤ |g x₁ y₁ - g x₂ y₂| := by
    by_cases h1 : C_f ≤ g x₁ y₁ <;> by_cases h2 : C_f ≤ g x₂ y₂
    · simp [min_eq_left h1, min_eq_left h2]
    · rw [min_eq_left h1, min_eq_right (not_le.mp h2).le, abs_of_nonneg (by linarith)]
      linarith [le_abs_self (g x₁ y₁ - g x₂ y₂), neg_le_abs (g x₁ y₁ - g x₂ y₂)]
    · rw [min_eq_right (not_le.mp h1).le, min_eq_left h2, abs_of_nonpos (by linarith)]
      linarith [le_abs_self (g x₁ y₁ - g x₂ y₂), neg_le_abs (g x₁ y₁ - g x₂ y₂)]
    · rw [min_eq_right (not_le.mp h1).le, min_eq_right (not_le.mp h2).le]
  exact hmin.trans hg_abs

private lemma continuous_approxLipKernel {f : ℝ → ℝ → ℝ} (hf : IsIERKernel f)
    (C_f : ℝ) (n : ℕ) : Continuous (Function.uncurry (approxLipKernel f C_f n)) := by
  let K : ℝ≥0 := ⟨2 * ((n : ℝ) + 1), by positivity⟩
  refine (LipschitzWith.of_dist_le_mul (K := K) fun p q ↦ ?_).continuous
  rw [Real.dist_eq, Function.uncurry_apply_pair, Function.uncurry_apply_pair]
  refine (approxLipKernel_lip hf C_f n p.1 p.2 q.1 q.2).trans ?_
  have h1 : |p.1 - q.1| ≤ dist p q := by
    rw [Prod.dist_eq, Real.dist_eq]; exact le_max_left _ _
  have h2 : |p.2 - q.2| ≤ dist p q := by
    rw [Prod.dist_eq, Real.dist_eq]; exact le_max_right _ _
  have hK : (K : ℝ) = 2 * ((n : ℝ) + 1) := rfl
  rw [hK]
  nlinarith [show (0 : ℝ) ≤ (n : ℝ) + 1 by positivity]

private lemma isLipschitzIERKernel_approxLipKernel {f : ℝ → ℝ → ℝ} (hf : IsIERKernel f)
    {C_f : ℝ} (hCf : 0 < C_f) (n : ℕ) : IsLipschitzIERKernel (approxLipKernel f C_f n) := by
  have hcont := continuous_approxLipKernel hf C_f n
  rw [isLipschitzIERKernel_def, isIERKernel_def]
  refine ⟨⟨fun x y _ _ ↦ approxLipKernel_symm hf C_f n x y,
    fun x y _ _ ↦ approxLipKernel_nonneg hf hCf.le n x y, hcont.continuousOn,
    ⟨C_f, hCf, fun x y _ _ ↦ approxLipKernel_le C_f n x y⟩⟩,
    ⟨(n : ℝ) + 1, by positivity, fun x₁ x₂ y _ _ _ ↦ by
      simpa using approxLipKernel_lip hf C_f n x₁ y x₂ y⟩⟩

private lemma tendsto_approxLipKernel {f : ℝ → ℝ → ℝ} (hf : IsIERKernel f) {C_f : ℝ}
    (hf_bdd : ∀ ⦃x y : ℝ⦄, 0 ≤ x → 0 ≤ y → f x y ≤ C_f) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    Tendsto (fun n : ℕ ↦ approxLipKernel f C_f n x y) atTop (𝓝 (f x y)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ, hδ, hcont⟩ :=
    Metric.continuousOn_iff.mp hf.continuousOn (x, y) ⟨hx, hy⟩ (ε / 2) (half_pos hε)
  let N : ℕ := Nat.ceil (max (max x y) (C_f / δ)) + 1
  refine ⟨N, fun n hn ↦ ?_⟩
  have hn_ge : max (max x y) (C_f / δ) ≤ (n : ℝ) + 1 := by
    have h1 : max (max x y) (C_f / δ) ≤ (N : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_succ _)
    have h2 : (N : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast hn.trans (Nat.le_succ n)
    exact h1.trans h2
  have hx_le : x ≤ (n : ℝ) + 1 := (le_max_left x y).trans ((le_max_left _ _).trans hn_ge)
  have hy_le : y ≤ (n : ℝ) + 1 := (le_max_right x y).trans ((le_max_left _ _).trans hn_ge)
  have hC_le : C_f ≤ ((n : ℝ) + 1) * δ :=
    (div_le_iff₀ hδ).mp ((le_max_right _ _).trans hn_ge)
  let S_n : Set (ℝ × ℝ) := Set.Icc 0 ((n : ℝ) + 1) ×ˢ Set.Icc 0 ((n : ℝ) + 1)
  have hbdd : BddBelow ((fun p : ℝ × ℝ ↦
      f p.1 p.2 + ((n : ℝ) + 1) * (|x - p.1| + |y - p.2|)) '' S_n) :=
    ⟨0, by rintro _ ⟨p, hp, rfl⟩; exact add_nonneg (hf.nonneg hp.1.1 hp.2.1) (by positivity)⟩
  have hxy_mem : (x, y) ∈ S_n := ⟨⟨hx, hx_le⟩, ⟨hy, hy_le⟩⟩
  have h_upper : approxLipKernel f C_f n x y ≤ f x y := by
    refine (min_le_right _ _).trans ?_
    have h1 := csInf_le hbdd ⟨(x, y), hxy_mem, rfl⟩
    dsimp only at h1
    simpa only [sub_self, abs_zero, add_zero, mul_zero] using h1
  have h_lower : f x y - ε < approxLipKernel f C_f n x y := by
    refine lt_min (by linarith [hf_bdd hx hy]) ?_
    have hhalf : f x y - ε / 2 ≤ sInf ((fun p : ℝ × ℝ ↦
        f p.1 p.2 + ((n : ℝ) + 1) * (|x - p.1| + |y - p.2|)) '' S_n) := by
      refine le_csInf ⟨_, ⟨(0, 0), ⟨⟨le_rfl, by positivity⟩, ⟨le_rfl, by positivity⟩⟩, rfl⟩⟩ ?_
      rintro _ ⟨p, hp, rfl⟩
      dsimp only
      by_cases hsm : |x - p.1| + |y - p.2| < δ
      · have hdist : dist p (x, y) < δ := by
          rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq, abs_sub_comm p.1 x,
            abs_sub_comm p.2 y]
          exact ⟨lt_of_le_of_lt (le_add_of_nonneg_right (abs_nonneg _)) hsm,
            lt_of_le_of_lt (le_add_of_nonneg_left (abs_nonneg _)) hsm⟩
        have hc := hcont p ⟨hp.1.1, hp.2.1⟩ hdist
        rw [Real.dist_eq, Function.uncurry_apply_pair, Function.uncurry_apply_pair] at hc
        linarith [neg_le_abs (f p.1 p.2 - f x y), mul_nonneg (show (0 : ℝ) ≤ (n : ℝ) + 1 by
          positivity) (add_nonneg (abs_nonneg (x - p.1)) (abs_nonneg (y - p.2)))]
      · have hge : δ ≤ |x - p.1| + |y - p.2| := not_lt.mp hsm
        have hmul : C_f ≤ ((n : ℝ) + 1) * (|x - p.1| + |y - p.2|) :=
          hC_le.trans (mul_le_mul_of_nonneg_left hge (by positivity))
        linarith [hf.nonneg hp.1.1 hp.2.1, hf_bdd hx hy]
    linarith
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

private lemma approxLipKernel_sub_abs_le {f : ℝ → ℝ → ℝ} (hf : IsIERKernel f) {C_f : ℝ}
    (hCf : 0 ≤ C_f) (hf_bdd : ∀ ⦃x y : ℝ⦄, 0 ≤ x → 0 ≤ y → f x y ≤ C_f) (n : ℕ) (u y : ℝ) :
    |approxLipKernel f C_f n (max 0 u) (max 0 y) - f (max 0 u) (max 0 y)| ≤ 2 * C_f := by
  have h1 : |approxLipKernel f C_f n (max 0 u) (max 0 y)| ≤ C_f := by
    rw [abs_of_nonneg (approxLipKernel_nonneg hf hCf n _ _)]
    exact approxLipKernel_le C_f n _ _
  have h2 : |f (max 0 u) (max 0 y)| ≤ C_f := by
    rw [abs_of_nonneg (hf.nonneg (le_max_left 0 u) (le_max_left 0 y))]
    exact hf_bdd (le_max_left 0 u) (le_max_left 0 y)
  exact (abs_sub _ _).trans (by linarith)

private lemma continuous_approxLipKernel_error {f : ℝ → ℝ → ℝ} {μ_w : ProbabilityMeasure ℝ}
    (hf : IsIERKernel f) {C_f : ℝ} (hCf : 0 < C_f)
    (hf_bdd : ∀ ⦃x y : ℝ⦄, 0 ≤ x → 0 ≤ y → f x y ≤ C_f) (n : ℕ) :
    let f_n := approxLipKernel f C_f n
    let e_n : ℝ → ℝ := fun u ↦
      ∫ y, |f_n (max 0 u) (max 0 y) - f (max 0 u) (max 0 y)| ∂(μ_w : Measure ℝ)
    (∀ u : ℝ, Integrable (fun y : ℝ ↦
      |f_n (max 0 u) (max 0 y) - f (max 0 u) (max 0 y)|) (μ_w : Measure ℝ)) ∧
      Continuous e_n := by
  intro f_n e_n
  have hf_lip : IsLipschitzIERKernel f_n := isLipschitzIERKernel_approxLipKernel hf hCf n
  have he_int (u : ℝ) : Integrable
      (fun y : ℝ ↦ |f_n (max 0 u) (max 0 y) - f (max 0 u) (max 0 y)|) (μ_w : Measure ℝ) := by
    refine Integrable.mono' (integrable_const (2 * C_f)) ?_ (Eventually.of_forall fun y ↦ ?_)
    · have hcn : Continuous (fun y : ℝ ↦ f_n (max 0 u) (max 0 y)) :=
        hf_lip.isIERKernel.continuousOn.comp_continuous
          (continuous_const.prodMk (continuous_const.max continuous_id))
          (fun _ ↦ ⟨le_max_left 0 u, le_max_left 0 _⟩)
      have hcf : Continuous (fun y : ℝ ↦ f (max 0 u) (max 0 y)) :=
        hf.continuousOn.comp_continuous
          (continuous_const.prodMk (continuous_const.max continuous_id))
          (fun _ ↦ ⟨le_max_left 0 u, le_max_left 0 _⟩)
      exact (hcn.sub hcf).abs.aestronglyMeasurable
    · rw [Real.norm_of_nonneg (abs_nonneg _)]
      exact approxLipKernel_sub_abs_le hf hCf.le hf_bdd n u y
  refine ⟨he_int, MeasureTheory.continuous_of_dominated
    (fun u ↦ (he_int u).aestronglyMeasurable)
    (fun u ↦ Eventually.of_forall fun y ↦ by
      rw [Real.norm_of_nonneg (abs_nonneg _)]
      exact approxLipKernel_sub_abs_le hf hCf.le hf_bdd n u y)
    (integrable_const (2 * C_f)) (Eventually.of_forall fun y ↦ ?_)⟩
  exact ((hf_lip.isIERKernel.continuousOn.comp_continuous
    ((continuous_const.max continuous_id).prodMk continuous_const)
    (fun _ ↦ ⟨le_max_left 0 _, le_max_left 0 y⟩)).sub
    (hf.continuousOn.comp_continuous
      ((continuous_const.max continuous_id).prodMk continuous_const)
      (fun _ ↦ ⟨le_max_left 0 _, le_max_left 0 y⟩))).abs

private lemma tendsto_denseStieltjesKernelLip_approx_highIm {f : ℝ → ℝ → ℝ}
    {μ_w : ProbabilityMeasure ℝ} (hf : IsIERKernel f) (hμ : (μ_w : Measure ℝ) (Set.Iio 0) = 0)
    {C_f : ℝ} (hCf : 0 < C_f) (hf_bdd : ∀ ⦃x y : ℝ⦄, 0 ≤ x → 0 ≤ y → f x y ≤ C_f)
    {z : ℂ} (hz : Real.sqrt (2 * C_f) < z.im) (x : ℝ) :
    ∃ w : ℂ, Tendsto (fun n : ℕ ↦
      denseStieltjesKernelLip (approxLipKernel f C_f n) μ_w z (max 0 x)) atTop (𝓝 w) := by
  have hz_pos : 0 < z.im := (Real.sqrt_nonneg (2 * C_f)).trans_lt hz
  have hratio : C_f / z.im ^ 2 < 1 / 2 := by
    have hsq := pow_lt_pow_left₀ hz (Real.sqrt_nonneg _) two_ne_zero
    rw [Real.sq_sqrt (by positivity)] at hsq
    rw [div_lt_iff₀ (by positivity)]
    linarith
  let f_n := fun n : ℕ ↦ approxLipKernel f C_f n
  let H_n := fun n : ℕ ↦ denseStieltjesKernelLip (f_n n) μ_w z
  have hf_lip (n : ℕ) : IsLipschitzIERKernel (f_n n) :=
    isLipschitzIERKernel_approxLipKernel hf hCf n
  let e_n : ℕ → ℝ → ℝ := fun n u ↦
    ∫ y, |f_n n (max 0 u) (max 0 y) - f (max 0 u) (max 0 y)| ∂(μ_w : Measure ℝ)
  have he_int (n : ℕ) (u : ℝ) : Integrable
      (fun y : ℝ ↦ |f_n n (max 0 u) (max 0 y) - f (max 0 u) (max 0 y)|) (μ_w : Measure ℝ) :=
    (continuous_approxLipKernel_error hf hCf hf_bdd n).1 u
  have he_cont (n : ℕ) : Continuous (e_n n) :=
    (continuous_approxLipKernel_error hf hCf hf_bdd n).2
  have he_tend (u : ℝ) : Tendsto (fun n : ℕ ↦ e_n n u) atTop (𝓝 0) := by
    rw [show (0 : ℝ) = ∫ _y, (0 : ℝ) ∂(μ_w : Measure ℝ) by simp]
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ 2 * C_f)
      (fun n ↦ (he_int n u).aestronglyMeasurable) (integrable_const (2 * C_f))
      (fun n ↦ Eventually.of_forall fun y ↦ by
        rw [Real.norm_of_nonneg (abs_nonneg _)]
        exact approxLipKernel_sub_abs_le hf hCf.le hf_bdd n u y)
      (Eventually.of_forall fun y ↦ by
        simpa using ((tendsto_approxLipKernel hf hf_bdd (le_max_left 0 u)
          (le_max_left 0 y)).sub (tendsto_const_nhds (x := f (max 0 u) (max 0 y)))).abs)
  have he_prod_tend : Tendsto (fun n : ℕ ↦ ∫ u, e_n n u ∂(μ_w : Measure ℝ)) atTop (𝓝 0) := by
    rw [show (0 : ℝ) = ∫ _u, (0 : ℝ) ∂(μ_w : Measure ℝ) by simp]
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ 2 * C_f)
      (fun n ↦ (he_cont n).aestronglyMeasurable) (integrable_const (2 * C_f))
      (fun n ↦ Eventually.of_forall fun u ↦ by
        rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ abs_nonneg _)]
        exact (integral_mono (he_int n u) (integrable_const (2 * C_f)) fun y ↦
          approxLipKernel_sub_abs_le hf hCf.le hf_bdd n u y).trans_eq (by simp))
      (Eventually.of_forall he_tend)
  have hH_meas (k : ℕ) : AEStronglyMeasurable (H_n k) (μ_w : Measure ℝ) :=
    ((continuousOn_denseStieltjesKernelLip (hf_lip k) hμ hz_pos).comp_continuous
      (continuous_const.max continuous_id) (fun _ ↦ le_max_left 0 _)).aestronglyMeasurable.congr
      (by filter_upwards [ae_nonneg_of_Iio_zero_dense hμ] with u hu
          dsimp [H_n, Function.comp_def, id_eq]
          rw [max_eq_right hu])
  have hH_int (n m : ℕ) : Integrable (fun u : ℝ ↦ ‖H_n n u - H_n m u‖) (μ_w : Measure ℝ) := by
    refine Integrable.mono' (integrable_const (2 * z.im⁻¹)) ?_ (Eventually.of_forall fun u ↦ ?_)
    · exact ((hH_meas n).sub (hH_meas m)).norm
    · rw [Real.norm_of_nonneg (norm_nonneg _)]
      have h1 := norm_denseStieltjesKernelLip_le (f := f_n n) (μ_w := μ_w) hz_pos u
      have h2 := norm_denseStieltjesKernelLip_le (f := f_n m) (μ_w := μ_w) hz_pos u
      exact (norm_sub_le _ _).trans (by linarith)
  have hpt_le (n m : ℕ) {u : ℝ} (hu : 0 ≤ u) :
      ‖H_n n u - H_n m u‖ ≤
        z.im⁻¹ ^ 3 * (e_n n u + e_n m u) +
          (C_f / z.im ^ 2) * ∫ y, ‖H_n n y - H_n m y‖ ∂(μ_w : Measure ℝ) := by
    let d₁ : ℂ := z + ∫ y, (f_n n u y : ℂ) * H_n n y ∂(μ_w : Measure ℝ)
    let d₂ : ℂ := z + ∫ y, (f_n m u y : ℂ) * H_n m y ∂(μ_w : Measure ℝ)
    have hint₁ : Integrable (fun y ↦ (f_n n u y : ℂ) * H_n n y) (μ_w : Measure ℝ) :=
      integrable_kernel_mul_of_norm_le hμ (hf_lip n).isIERKernel.continuousOn
        (fun _ _ _ _ ↦ ⟨approxLipKernel_nonneg hf hCf.le n _ _,
          approxLipKernel_le C_f n _ _⟩)
        (hH_meas n) (fun y _ ↦ norm_denseStieltjesKernelLip_le hz_pos y) hu
    have hint₂ : Integrable (fun y ↦ (f_n m u y : ℂ) * H_n m y) (μ_w : Measure ℝ) :=
      integrable_kernel_mul_of_norm_le hμ (hf_lip m).isIERKernel.continuousOn
        (fun _ _ _ _ ↦ ⟨approxLipKernel_nonneg hf hCf.le m _ _,
          approxLipKernel_le C_f m _ _⟩)
        (hH_meas m) (fun y _ ↦ norm_denseStieltjesKernelLip_le hz_pos y) hu
    have hd₁_im : z.im ≤ d₁.im := dense_denom_im_ge (f := f_n n) (H := H_n n) hμ
      (fun _ _ _ _ ↦ approxLipKernel_nonneg hf hCf.le n _ _)
      (fun y _ ↦ im_denseStieltjesKernelLip_nonneg (hf_lip n) hμ hz_pos y) z hu hint₁
    have hd₂_im : z.im ≤ d₂.im := dense_denom_im_ge (f := f_n m) (H := H_n m) hμ
      (fun _ _ _ _ ↦ approxLipKernel_nonneg hf hCf.le m _ _)
      (fun y _ ↦ im_denseStieltjesKernelLip_nonneg (hf_lip m) hμ hz_pos y) z hu hint₂
    have hd₁_ne : d₁ ≠ 0 := fun h0 ↦ by rw [h0, Complex.zero_im] at hd₁_im; linarith
    have hd₂_ne : d₂ ≠ 0 := fun h0 ↦ by rw [h0, Complex.zero_im] at hd₂_im; linarith
    have hHn : H_n n u = -d₁⁻¹ := by
      have hm : d₁ * H_n n u = -1 := by
        linear_combination denseStieltjesKernelLip_eq (hf_lip n) hμ hz_pos hu
      exact (inv_mul_cancel_left₀ hd₁_ne _).symm.trans (by rw [hm, mul_neg_one])
    have hHm : H_n m u = -d₂⁻¹ := by
      have hm : d₂ * H_n m u = -1 := by
        linear_combination denseStieltjesKernelLip_eq (hf_lip m) hμ hz_pos hu
      exact (inv_mul_cancel_left₀ hd₂_ne _).symm.trans (by rw [hm, mul_neg_one])
    rw [hHn, hHm]
    refine (dense_inv_sub_le hz_pos hd₁_im hd₂_im).trans ?_
    have hdiff_d : ‖d₁ - d₂‖ ≤ z.im⁻¹ * (e_n n u + e_n m u) +
        C_f * ∫ y, ‖H_n n y - H_n m y‖ ∂(μ_w : Measure ℝ) := by
      have hint₁ : Integrable (fun y : ℝ ↦ (f_n n u y : ℂ) * H_n n y) (μ_w : Measure ℝ) := by
        refine Integrable.mono' (integrable_const (C_f * z.im⁻¹)) ?_ ?_
        · exact (Complex.continuous_ofReal.comp_aestronglyMeasurable
            (aestronglyMeasurable_kernel_right hμ (hf_lip n).isIERKernel.continuousOn hu)).mul
            (((continuousOn_denseStieltjesKernelLip (hf_lip n) hμ hz_pos).comp_continuous
              (continuous_const.max continuous_id)
              (fun _ ↦ le_max_left 0 _)).aestronglyMeasurable.congr
              (by filter_upwards [ae_nonneg_of_Iio_zero_dense hμ] with y hy
                  dsimp [H_n, Function.comp_def, id_eq]
                  rw [max_eq_right hy]))
        · filter_upwards [ae_nonneg_of_Iio_zero_dense hμ] with y hy
          rw [norm_mul, Complex.norm_real,
            Real.norm_of_nonneg (approxLipKernel_nonneg hf hCf.le n _ _)]
          exact mul_le_mul (approxLipKernel_le C_f n _ _)
            (norm_denseStieltjesKernelLip_le hz_pos y) (norm_nonneg _) hCf.le
      have hint₂ : Integrable (fun y : ℝ ↦ (f_n m u y : ℂ) * H_n m y) (μ_w : Measure ℝ) := by
        refine Integrable.mono' (integrable_const (C_f * z.im⁻¹)) ?_ ?_
        · exact (Complex.continuous_ofReal.comp_aestronglyMeasurable
            (aestronglyMeasurable_kernel_right hμ (hf_lip m).isIERKernel.continuousOn hu)).mul
            (((continuousOn_denseStieltjesKernelLip (hf_lip m) hμ hz_pos).comp_continuous
              (continuous_const.max continuous_id)
              (fun _ ↦ le_max_left 0 _)).aestronglyMeasurable.congr
              (by filter_upwards [ae_nonneg_of_Iio_zero_dense hμ] with y hy
                  dsimp [H_n, Function.comp_def, id_eq]
                  rw [max_eq_right hy]))
        · filter_upwards [ae_nonneg_of_Iio_zero_dense hμ] with y hy
          rw [norm_mul, Complex.norm_real,
            Real.norm_of_nonneg (approxLipKernel_nonneg hf hCf.le m _ _)]
          exact mul_le_mul (approxLipKernel_le C_f m _ _)
            (norm_denseStieltjesKernelLip_le hz_pos y) (norm_nonneg _) hCf.le
      have hdom : Integrable (fun y : ℝ ↦ z.im⁻¹ *
          (|f_n n (max 0 u) (max 0 y) - f (max 0 u) (max 0 y)| +
           |f_n m (max 0 u) (max 0 y) - f (max 0 u) (max 0 y)|) +
          C_f * ‖H_n n y - H_n m y‖) (μ_w : Measure ℝ) :=
        (((he_int n u).add (he_int m u)).const_mul z.im⁻¹).add ((hH_int n m).const_mul C_f)
      have hrew : d₁ - d₂ = ∫ y, ((f_n n u y : ℂ) * H_n n y - (f_n m u y : ℂ) * H_n m y)
          ∂(μ_w : Measure ℝ) := by
        dsimp [d₁, d₂]; rw [add_sub_add_left_eq_sub, ← integral_sub hint₁ hint₂]
      rw [hrew]
      refine (norm_integral_le_of_norm_le hdom ?_).trans_eq ?_
      · filter_upwards [ae_nonneg_of_Iio_zero_dense hμ] with y hy
        have hsplit : (f_n n u y : ℂ) * H_n n y - (f_n m u y : ℂ) * H_n m y =
            ((f_n n u y - f_n m u y : ℝ) : ℂ) * H_n n y +
              (f_n m u y : ℂ) * (H_n n y - H_n m y) := by push_cast; ring
        rw [hsplit]
        refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_comm z.im⁻¹]
          refine mul_le_mul ?_ (norm_denseStieltjesKernelLip_le hz_pos y) (norm_nonneg _)
            (add_nonneg (abs_nonneg _) (abs_nonneg _))
          rw [max_eq_right hu, max_eq_right hy]
          exact (abs_sub_le _ (f u y) _).trans_eq (by rw [abs_sub_comm (f u y) (f_n m u y)])
        · rw [norm_mul, Complex.norm_real,
            Real.norm_of_nonneg (approxLipKernel_nonneg hf hCf.le m _ _)]
          exact mul_le_mul_of_nonneg_right (approxLipKernel_le C_f m _ _) (norm_nonneg _)
      · have hint_sum : Integrable (fun y : ℝ ↦ z.im⁻¹ *
            (|f_n n (max 0 u) (max 0 y) - f (max 0 u) (max 0 y)| +
             |f_n m (max 0 u) (max 0 y) - f (max 0 u) (max 0 y)|)) (μ_w : Measure ℝ) :=
          ((he_int n u).add (he_int m u)).const_mul z.im⁻¹
        rw [integral_add hint_sum ((hH_int n m).const_mul C_f), integral_const_mul,
          integral_add (he_int n u) (he_int m u), integral_const_mul]
    refine (div_le_div_of_nonneg_right hdiff_d (by positivity)).trans_eq ?_
    ring
  have hCauchy : CauchySeq fun n : ℕ ↦ H_n n (max 0 x) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    let K : ℝ := 2 * (z.im⁻¹ ^ 3) + 1
    have hK : 0 < K := by positivity
    have he1 := (he_tend (max 0 x)).eventually
      (Metric.ball_mem_nhds 0 (div_pos hε (mul_pos (by norm_num : (0 : ℝ) < 4) hK)))
    have he2 := he_prod_tend.eventually
      (Metric.ball_mem_nhds 0 (div_pos hε (mul_pos (by norm_num : (0 : ℝ) < 4) hK)))
    obtain ⟨N, hN⟩ := eventually_atTop.mp (he1.and he2)
    refine ⟨N, fun n hn m hm ↦ ?_⟩
    have hn_u : e_n n (max 0 x) < ε / (4 * K) := by
      have := (hN n hn).1
      rw [Real.dist_eq, sub_zero,
        abs_of_nonneg (integral_nonneg fun _ ↦ abs_nonneg _)] at this
      exact this
    have hm_u : e_n m (max 0 x) < ε / (4 * K) := by
      have := (hN m hm).1
      rw [Real.dist_eq, sub_zero,
        abs_of_nonneg (integral_nonneg fun _ ↦ abs_nonneg _)] at this
      exact this
    have hn_p : ∫ u, e_n n u ∂(μ_w : Measure ℝ) < ε / (4 * K) := by
      have := (hN n hn).2
      rw [Real.dist_eq, sub_zero,
        abs_of_nonneg (integral_nonneg fun _ ↦ integral_nonneg fun _ ↦ abs_nonneg _)] at this
      exact this
    have hm_p : ∫ u, e_n m u ∂(μ_w : Measure ℝ) < ε / (4 * K) := by
      have := (hN m hm).2
      rw [Real.dist_eq, sub_zero,
        abs_of_nonneg (integral_nonneg fun _ ↦ integral_nonneg fun _ ↦ abs_nonneg _)] at this
      exact this
    have he_int_global (k : ℕ) : Integrable (e_n k) (μ_w : Measure ℝ) := by
      refine Integrable.mono' (integrable_const (2 * C_f)) (he_cont k).aestronglyMeasurable
        (Eventually.of_forall fun u ↦ ?_)
      rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ abs_nonneg _)]
      exact (integral_mono (he_int k u) (integrable_const (2 * C_f)) fun y ↦
        approxLipKernel_sub_abs_le hf hCf.le hf_bdd k u y).trans_eq (by simp)
    have hI_le : ∫ u, ‖H_n n u - H_n m u‖ ∂(μ_w : Measure ℝ) ≤
        2 * z.im⁻¹ ^ 3 * (∫ u, e_n n u ∂(μ_w : Measure ℝ) + ∫ u, e_n m u ∂(μ_w : Measure ℝ)) := by
      have hint_sum : Integrable (fun u : ℝ ↦ z.im⁻¹ ^ 3 * (e_n n u + e_n m u))
          (μ_w : Measure ℝ) := ((he_int_global n).add (he_int_global m)).const_mul (z.im⁻¹ ^ 3)
      have hint_rhs : Integrable (fun u : ℝ ↦ z.im⁻¹ ^ 3 * (e_n n u + e_n m u) +
          (C_f / z.im ^ 2) * ∫ y, ‖H_n n y - H_n m y‖ ∂(μ_w : Measure ℝ)) (μ_w : Measure ℝ) :=
        hint_sum.add (integrable_const _)
      have hmono := integral_mono_ae (hH_int n m) hint_rhs
        ((ae_nonneg_of_Iio_zero_dense hμ).mono fun u hu ↦ hpt_le n m hu)
      rw [integral_add hint_sum (integrable_const _), integral_const_mul,
        integral_add (he_int_global n) (he_int_global m),
        integral_const, smul_eq_mul, probReal_univ, one_mul] at hmono
      have hhalf : (1 / 2 : ℝ) * ∫ u, ‖H_n n u - H_n m u‖ ∂(μ_w : Measure ℝ) ≤
          (1 - C_f / z.im ^ 2) * ∫ u, ‖H_n n u - H_n m u‖ ∂(μ_w : Measure ℝ) :=
        mul_le_mul_of_nonneg_right (by linarith) (integral_nonneg fun _ ↦ norm_nonneg _)
      linarith
    have hpt := hpt_le n m (le_max_left 0 x)
    have hmul_lt : (C_f / z.im ^ 2) * ∫ y, ‖H_n n y - H_n m y‖ ∂(μ_w : Measure ℝ) ≤
        z.im⁻¹ ^ 3 * (∫ u, e_n n u ∂(μ_w : Measure ℝ) + ∫ u, e_n m u ∂(μ_w : Measure ℝ)) := by
      calc (C_f / z.im ^ 2) * ∫ y, ‖H_n n y - H_n m y‖ ∂(μ_w : Measure ℝ)
          ≤ (C_f / z.im ^ 2) * (2 * z.im⁻¹ ^ 3 *
              (∫ u, e_n n u ∂(μ_w : Measure ℝ) + ∫ u, e_n m u ∂(μ_w : Measure ℝ))) :=
            mul_le_mul_of_nonneg_left hI_le (by positivity)
        _ = (2 * (C_f / z.im ^ 2)) * (z.im⁻¹ ^ 3 *
              (∫ u, e_n n u ∂(μ_w : Measure ℝ) + ∫ u, e_n m u ∂(μ_w : Measure ℝ))) := by ring
        _ ≤ 1 * (z.im⁻¹ ^ 3 *
              (∫ u, e_n n u ∂(μ_w : Measure ℝ) + ∫ u, e_n m u ∂(μ_w : Measure ℝ))) :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = _ := one_mul _
    rw [dist_eq_norm]
    have hlt1 : z.im⁻¹ ^ 3 * (e_n n (max 0 x) + e_n m (max 0 x)) < ε / 2 := by
      have hk1 : z.im⁻¹ ^ 3 < K / 2 := by
        dsimp [K]; linarith [show 0 < z.im⁻¹ ^ 3 by positivity]
      have hs1 : e_n n (max 0 x) + e_n m (max 0 x) < ε / (2 * K) := by
        calc e_n n (max 0 x) + e_n m (max 0 x)
            < ε / (4 * K) + ε / (4 * K) := add_lt_add hn_u hm_u
          _ = ε / (2 * K) := by field_simp [hK.ne']; ring
      calc z.im⁻¹ ^ 3 * (e_n n (max 0 x) + e_n m (max 0 x))
          ≤ (K / 2) * (e_n n (max 0 x) + e_n m (max 0 x)) :=
            mul_le_mul_of_nonneg_right hk1.le
              (add_nonneg (integral_nonneg fun _ ↦ abs_nonneg _)
                (integral_nonneg fun _ ↦ abs_nonneg _))
        _ < (K / 2) * (ε / (2 * K)) := mul_lt_mul_of_pos_left hs1 (by positivity)
        _ = ε / 4 := by field_simp [hK.ne']; norm_num
        _ < ε / 2 := by linarith
    have hlt2 : z.im⁻¹ ^ 3 *
        (∫ u, e_n n u ∂(μ_w : Measure ℝ) + ∫ u, e_n m u ∂(μ_w : Measure ℝ)) < ε / 2 := by
      have hk1 : z.im⁻¹ ^ 3 < K / 2 := by
        dsimp [K]; linarith [show 0 < z.im⁻¹ ^ 3 by positivity]
      have hs1 : ∫ u, e_n n u ∂(μ_w : Measure ℝ) + ∫ u, e_n m u ∂(μ_w : Measure ℝ) < ε / (2 * K) :=
        by
          calc ∫ u, e_n n u ∂(μ_w : Measure ℝ) + ∫ u, e_n m u ∂(μ_w : Measure ℝ)
              < ε / (4 * K) + ε / (4 * K) := add_lt_add hn_p hm_p
            _ = ε / (2 * K) := by field_simp [hK.ne']; ring
      calc z.im⁻¹ ^ 3 * (∫ u, e_n n u ∂(μ_w : Measure ℝ) + ∫ u, e_n m u ∂(μ_w : Measure ℝ))
          ≤ (K / 2) * (∫ u, e_n n u ∂(μ_w : Measure ℝ) + ∫ u, e_n m u ∂(μ_w : Measure ℝ)) :=
            mul_le_mul_of_nonneg_right hk1.le
              (add_nonneg (integral_nonneg fun _ ↦ integral_nonneg fun _ ↦ abs_nonneg _)
                (integral_nonneg fun _ ↦ integral_nonneg fun _ ↦ abs_nonneg _))
        _ < (K / 2) * (ε / (2 * K)) := mul_lt_mul_of_pos_left hs1 (by positivity)
        _ = ε / 4 := by field_simp [hK.ne']; norm_num
        _ < ε / 2 := by linarith
    linarith
  exact cauchySeq_tendsto_of_complete hCauchy

/-- Unique holomorphic Herglotz Stieltjes kernel `H(z, x)` (`\mathcal{H}(z, x)`) on
`ℂ⁺ × [0, ∞)` for any bounded continuous symmetric kernel `IsIERKernel f`. -/
def denseStieltjesKernel (f : ℝ → ℝ → ℝ) (μ_w : ProbabilityMeasure ℝ) (z : ℂ) (x : ℝ) : ℂ :=
  let _ := Classical.propDecidable
  if hf : IsIERKernel f ∧ (μ_w : Measure ℝ) (Set.Iio 0) = 0 ∧ 0 < z.im then
    limUnder atTop fun n : ℕ ↦
      denseStieltjesKernelLip (approxLipKernel f (Classical.choose hf.1.exists_pos_bound) n)
        μ_w z (max 0 x)
  else 0

theorem denseStieltjesKernel_def (f : ℝ → ℝ → ℝ) (μ_w : ProbabilityMeasure ℝ) (z : ℂ) (x : ℝ) :
    denseStieltjesKernel f μ_w z x =
      let _ := Classical.propDecidable
      if hf : IsIERKernel f ∧ (μ_w : Measure ℝ) (Set.Iio 0) = 0 ∧ 0 < z.im then
        limUnder atTop fun n : ℕ ↦
          denseStieltjesKernelLip (approxLipKernel f (Classical.choose hf.1.exists_pos_bound) n)
            μ_w z (max 0 x)
      else 0 := by rfl

private lemma denseStieltjesKernel_eq_limUnder {f : ℝ → ℝ → ℝ} {μ_w : ProbabilityMeasure ℝ}
    (hf : IsIERKernel f) (hμ : (μ_w : Measure ℝ) (Set.Iio 0) = 0)
    {z : ℂ} (hz : 0 < z.im) (x : ℝ) :
    denseStieltjesKernel f μ_w z x = limUnder atTop fun n : ℕ ↦
      denseStieltjesKernelLip (approxLipKernel f (Classical.choose hf.exists_pos_bound) n)
        μ_w z (max 0 x) := by
  rw [denseStieltjesKernel_def]
  dsimp only
  split_ifs with h'
  · rfl
  · exact absurd ⟨hf, hμ, hz⟩ h'

private lemma tendsto_approxLip_denseStieltjesKernel {f : ℝ → ℝ → ℝ}
    {μ_w : ProbabilityMeasure ℝ} (hf : IsIERKernel f) (hμ : (μ_w : Measure ℝ) (Set.Iio 0) = 0)
    (x : ℝ) :
    DifferentiableOn ℂ (fun z : ℂ ↦ denseStieltjesKernel f μ_w z x) {z : ℂ | 0 < z.im} ∧
      ∀ {z : ℂ}, 0 < z.im → Tendsto (fun n : ℕ ↦
        denseStieltjesKernelLip (approxLipKernel f (Classical.choose hf.exists_pos_bound) n)
          μ_w z (max 0 x)) atTop (𝓝 (denseStieltjesKernel f μ_w z x)) := by
  let C_f : ℝ := Classical.choose hf.exists_pos_bound
  obtain ⟨hCf, hf_bdd⟩ := Classical.choose_spec hf.exists_pos_bound
  obtain ⟨hΩ_open, _, hAΩ, hz₀_A, _, hz₀_acc⟩ :=
    upperHalfPlane_highIm_vitali_setup (Real.sqrt_nonneg (2 * C_f))
  let Ω : Set ℂ := {z : ℂ | 0 < z.im}
  let A : Set ℂ := {z : ℂ | Real.sqrt (2 * C_f) < z.im}
  let F : ℕ → ℂ → ℂ := fun n z ↦
    denseStieltjesKernelLip (approxLipKernel f C_f n) μ_w z (max 0 x)
  have hF : ∀ n, DifferentiableOn ℂ (F n) Ω := fun n ↦
    (tendsto_nat_sparseStieltjesKernel_lip (isLipschitzIERKernel_approxLipKernel hf hCf n) hμ
      (max 0 x)).1
  have hb : TauCeti.IsLocallyBoundedOn F Ω :=
    isLocallyBoundedOn_im_inv fun n z hz ↦ norm_denseStieltjesKernelLip_le hz (max 0 x)
  have hpoint : ∀ w ∈ A, ∃ l, Tendsto (fun n ↦ F n w) atTop (𝓝 l) := fun w hw ↦
    tendsto_denseStieltjesKernelLip_approx_highIm hf hμ hCf hf_bdd hw x
  obtain ⟨g, hg_diff, hg_conv⟩ := TauCeti.vitali hΩ_open (convex_halfSpace_im_gt 0).isPreconnected
    hF hb hAΩ (hAΩ hz₀_A) hz₀_acc hpoint
  have hlim_eq : ∀ {z : ℂ}, 0 < z.im → denseStieltjesKernel f μ_w z x = g z := fun {z} hz ↦ by
    rw [denseStieltjesKernel_eq_limUnder hf hμ hz x]
    exact (hg_conv.tendsto_at hz).limUnder_eq
  refine ⟨hg_diff.congr fun z hz ↦ hlim_eq hz, fun {z} hz ↦ ?_⟩
  rw [hlim_eq hz]
  exact hg_conv.tendsto_at hz

/-- Holomorphy of `z ↦ denseStieltjesKernel f μ_w z x` on `{z : ℂ | 0 < z.im}` for `x ≥ 0`. -/
theorem differentiableOn_denseStieltjesKernel {f : ℝ → ℝ → ℝ} {μ_w : ProbabilityMeasure ℝ}
    (hf : IsIERKernel f) (hμ : (μ_w : Measure ℝ) (Set.Iio 0) = 0) {x : ℝ} (_hx : 0 ≤ x) :
    DifferentiableOn ℂ (fun z : ℂ ↦ denseStieltjesKernel f μ_w z x) {z : ℂ | 0 < z.im} :=
  (tendsto_approxLip_denseStieltjesKernel hf hμ x).1

/-- Uniform upper-half-plane bound `‖denseStieltjesKernel f μ_w z x‖ ≤ z.im⁻¹`. -/
theorem norm_denseStieltjesKernel_le {f : ℝ → ℝ → ℝ} {μ_w : ProbabilityMeasure ℝ}
    {z : ℂ} (hz : 0 < z.im) (x : ℝ) :
    ‖denseStieltjesKernel f μ_w z x‖ ≤ z.im⁻¹ := by
  by_cases hcond : IsIERKernel f ∧ (μ_w : Measure ℝ) (Set.Iio 0) = 0
  · refine le_of_tendsto ((tendsto_approxLip_denseStieltjesKernel hcond.1 hcond.2 x).2 hz).norm
      (Eventually.of_forall fun n ↦ norm_denseStieltjesKernelLip_le hz (max 0 x))
  · rw [denseStieltjesKernel_def]
    dsimp only
    split_ifs with h'
    · exact absurd ⟨h'.1, h'.2.1⟩ hcond
    · rw [norm_zero]
      exact inv_nonneg.mpr hz.le

private lemma im_denseStieltjesKernel_nonneg {f : ℝ → ℝ → ℝ} {μ_w : ProbabilityMeasure ℝ}
    (hf : IsIERKernel f) (hμ : (μ_w : Measure ℝ) (Set.Iio 0) = 0)
    {z : ℂ} (hz : 0 < z.im) (x : ℝ) : 0 ≤ (denseStieltjesKernel f μ_w z x).im := by
  refine ge_of_tendsto (Complex.continuous_im.tendsto _ |>.comp
    ((tendsto_approxLip_denseStieltjesKernel hf hμ x).2 hz)) (Eventually.of_forall fun n ↦ ?_)
  exact im_denseStieltjesKernelLip_nonneg
    (isLipschitzIERKernel_approxLipKernel hf (Classical.choose_spec hf.exists_pos_bound).1 n)
    hμ hz (max 0 x)

/-- **Proposition 1.2(b) (`main.tex:322`, Eq. `(2.5)`)**: for every `z ∈ ℂ⁺` and `x ≥ 0`,
`z * H(z, x) = -1 - H(z, x) * ∫ y, f(x, y) H(z, y) dμ_w(y)`. -/
theorem denseStieltjesKernel_eq {f : ℝ → ℝ → ℝ} {μ_w : ProbabilityMeasure ℝ}
    (hf : IsIERKernel f) (hμ : (μ_w : Measure ℝ) (Set.Iio 0) = 0)
    {z : ℂ} (hz : 0 < z.im) {x : ℝ} (hx : 0 ≤ x) :
    z * denseStieltjesKernel f μ_w z x =
      -1 - denseStieltjesKernel f μ_w z x *
        ∫ y, (f x y : ℂ) * denseStieltjesKernel f μ_w z y ∂(μ_w : Measure ℝ) := by
  let C_f : ℝ := Classical.choose hf.exists_pos_bound
  obtain ⟨hCf, hf_bdd⟩ := Classical.choose_spec hf.exists_pos_bound
  let f_n := fun n : ℕ ↦ approxLipKernel f C_f n
  let H_n := fun n : ℕ ↦ denseStieltjesKernelLip (f_n n) μ_w z
  have hfn_lip (n : ℕ) : IsLipschitzIERKernel (f_n n) :=
    isLipschitzIERKernel_approxLipKernel hf hCf n
  have heq_n (n : ℕ) : z * H_n n x =
      -1 - H_n n x * ∫ y, (f_n n x y : ℂ) * H_n n y ∂(μ_w : Measure ℝ) :=
    denseStieltjesKernelLip_eq (hfn_lip n) hμ hz hx
  have hlhs : Tendsto (fun n : ℕ ↦ z * H_n n x) atTop
      (𝓝 (z * denseStieltjesKernel f μ_w z x)) :=
    tendsto_const_nhds.mul
      (by simpa only [max_eq_right hx] using
        (tendsto_approxLip_denseStieltjesKernel hf hμ x).2 hz)
  have hint_lim : Tendsto (fun n : ℕ ↦ ∫ y, (f_n n x y : ℂ) * H_n n y ∂(μ_w : Measure ℝ)) atTop
      (𝓝 (∫ y, (f x y : ℂ) * denseStieltjesKernel f μ_w z y ∂(μ_w : Measure ℝ))) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ C_f * z.im⁻¹) (fun n ↦ ?_)
      (integrable_const (C_f * z.im⁻¹)) (fun n ↦ ?_) ?_
    · have hf_m := Complex.continuous_ofReal.comp_aestronglyMeasurable
        (aestronglyMeasurable_kernel_right hμ (hfn_lip n).isIERKernel.continuousOn hx)
      have hH_m : AEStronglyMeasurable (H_n n) (μ_w : Measure ℝ) :=
        ((continuousOn_denseStieltjesKernelLip (hfn_lip n) hμ hz).comp_continuous
          (continuous_const.max continuous_id) (fun _ ↦ le_max_left 0 _)).aestronglyMeasurable.congr
          (by filter_upwards [ae_nonneg_of_Iio_zero_dense hμ] with y hy
              dsimp [H_n, Function.comp_def, id_eq]
              rw [max_eq_right hy])
      exact hf_m.mul hH_m
    · filter_upwards [ae_nonneg_of_Iio_zero_dense hμ] with y hy
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (approxLipKernel_nonneg hf hCf.le n x y)]
      exact mul_le_mul (approxLipKernel_le C_f n x y) (norm_denseStieltjesKernelLip_le hz y)
        (norm_nonneg _) hCf.le
    · filter_upwards [ae_nonneg_of_Iio_zero_dense hμ] with y hy
      refine (Complex.continuous_ofReal.tendsto _ |>.comp
        (tendsto_approxLipKernel hf hf_bdd hx hy)).mul ?_
      simpa only [max_eq_right hy] using (tendsto_approxLip_denseStieltjesKernel hf hμ y).2 hz
  have hx_lim : Tendsto (fun n : ℕ ↦ H_n n x) atTop (𝓝 (denseStieltjesKernel f μ_w z x)) := by
    simpa only [max_eq_right hx] using (tendsto_approxLip_denseStieltjesKernel hf hμ x).2 hz
  have hrhs : Tendsto (fun n : ℕ ↦ -1 - H_n n x * ∫ y, (f_n n x y : ℂ) * H_n n y ∂(μ_w : Measure ℝ))
      atTop (𝓝 (-1 - denseStieltjesKernel f μ_w z x *
        ∫ y, (f x y : ℂ) * denseStieltjesKernel f μ_w z y ∂(μ_w : Measure ℝ))) :=
    tendsto_const_nhds.sub (hx_lim.mul hint_lim)
  exact tendsto_nhds_unique hlhs (hrhs.congr fun n ↦ (heq_n n).symm)

/-- Strict Herglotz positivity `0 < (denseStieltjesKernel f μ_w z x).im` on `ℂ⁺ × [0, ∞)`. -/
theorem im_denseStieltjesKernel_pos {f : ℝ → ℝ → ℝ} {μ_w : ProbabilityMeasure ℝ}
    (hf : IsIERKernel f) (hμ : (μ_w : Measure ℝ) (Set.Iio 0) = 0)
    {z : ℂ} (hz : 0 < z.im) {x : ℝ} (hx : 0 ≤ x) :
    0 < (denseStieltjesKernel f μ_w z x).im := by
  obtain ⟨C_f, _, hf_bdd⟩ := hf.exists_pos_bound
  have hH_meas : AEStronglyMeasurable (denseStieltjesKernel f μ_w z) (μ_w : Measure ℝ) := by
    let C_f' := Classical.choose hf.exists_pos_bound
    have hCf' := (Classical.choose_spec hf.exists_pos_bound).1
    refine aestronglyMeasurable_of_tendsto_ae atTop (fun n : ℕ ↦
      ((continuousOn_denseStieltjesKernelLip
        (isLipschitzIERKernel_approxLipKernel hf hCf' n) hμ hz).comp_continuous
        (continuous_const.max continuous_id)
        (fun _ ↦ le_max_left 0 _)).aestronglyMeasurable) ?_
    exact Eventually.of_forall fun y ↦ (tendsto_approxLip_denseStieltjesKernel hf hμ y).2 hz
  have hint := integrable_kernel_mul_of_norm_le hμ hf.continuousOn
    (fun _ _ hx' hy' ↦ ⟨hf.nonneg hx' hy', hf_bdd hx' hy'⟩) hH_meas
    (fun y _ ↦ norm_denseStieltjesKernel_le hz y) hx
  set d : ℂ := z + ∫ y, (f x y : ℂ) * denseStieltjesKernel f μ_w z y ∂(μ_w : Measure ℝ)
  have hd_im : z.im ≤ d.im := dense_denom_im_ge hμ (fun _ _ hx' hy' ↦ hf.nonneg hx' hy')
    (fun y _ ↦ im_denseStieltjesKernel_nonneg hf hμ hz y) z hx hint
  have hd_pos : 0 < d.im := hz.trans_le hd_im
  have hd_ne : d ≠ 0 := fun h0 ↦ by rw [h0, Complex.zero_im] at hd_pos; linarith
  have hmul : d * denseStieltjesKernel f μ_w z x = -1 := by
    linear_combination denseStieltjesKernel_eq hf hμ hz hx
  have hinv : denseStieltjesKernel f μ_w z x = -d⁻¹ :=
    (inv_mul_cancel_left₀ hd_ne _).symm.trans (by rw [hmul, mul_neg_one])
  rw [hinv, Complex.neg_im, Complex.inv_im, neg_div, neg_neg]
  exact div_pos hd_pos (Complex.normSq_pos.mpr hd_ne)

/-- Continuity in `x ≥ 0` of `denseStieltjesKernel f μ_w z` for fixed `z ∈ ℂ⁺`. -/
theorem continuousOn_denseStieltjesKernel {f : ℝ → ℝ → ℝ} {μ_w : ProbabilityMeasure ℝ}
    (hf : IsIERKernel f) (hμ : (μ_w : Measure ℝ) (Set.Iio 0) = 0) {z : ℂ} (hz : 0 < z.im) :
    ContinuousOn (denseStieltjesKernel f μ_w z) (Set.Ici 0) := by
  obtain ⟨C_f, hCf, hf_bdd⟩ := hf.exists_pos_bound
  have hH_meas : AEStronglyMeasurable (denseStieltjesKernel f μ_w z) (μ_w : Measure ℝ) := by
    let C_f' := Classical.choose hf.exists_pos_bound
    have hCf' := (Classical.choose_spec hf.exists_pos_bound).1
    refine aestronglyMeasurable_of_tendsto_ae atTop (fun n : ℕ ↦
      ((continuousOn_denseStieltjesKernelLip
        (isLipschitzIERKernel_approxLipKernel hf hCf' n) hμ hz).comp_continuous
        (continuous_const.max continuous_id)
        (fun _ ↦ le_max_left 0 _)).aestronglyMeasurable) ?_
    exact Eventually.of_forall fun y ↦ (tendsto_approxLip_denseStieltjesKernel hf hμ y).2 hz
  let d : ℝ → ℂ := fun x ↦
    z + ∫ y, (f (max 0 x) y : ℂ) * denseStieltjesKernel f μ_w z y ∂(μ_w : Measure ℝ)
  have hd_cont : Continuous d := by
    refine continuous_const.add (MeasureTheory.continuous_of_dominated (fun x ↦ ?_) (fun x ↦ ?_)
      (integrable_const (C_f * z.im⁻¹)) ?_)
    · exact (Complex.continuous_ofReal.comp_aestronglyMeasurable
        (aestronglyMeasurable_kernel_right hμ hf.continuousOn (le_max_left 0 x))).mul hH_meas
    · filter_upwards [ae_nonneg_of_Iio_zero_dense hμ] with y hy
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hf.nonneg (le_max_left 0 x) hy)]
      exact mul_le_mul (hf_bdd (le_max_left 0 x) hy) (norm_denseStieltjesKernel_le hz y)
        (norm_nonneg _) hCf.le
    · filter_upwards [ae_nonneg_of_Iio_zero_dense hμ] with y hy
      exact (Complex.continuous_ofReal.comp (hf.continuousOn.comp_continuous
        ((continuous_const.max continuous_id).prodMk continuous_const)
        fun x ↦ ⟨le_max_left 0 x, hy⟩)).mul continuous_const
  have hd_ne : ∀ x ∈ Set.Ici (0 : ℝ), d x ≠ 0 := fun x hx h0 ↦ by
    have hint := integrable_kernel_mul_of_norm_le hμ hf.continuousOn
      (fun _ _ hx' hy' ↦ ⟨hf.nonneg hx' hy', hf_bdd hx' hy'⟩) hH_meas
      (fun y _ ↦ norm_denseStieltjesKernel_le hz y) (le_max_left 0 x)
    have him := dense_denom_im_ge hμ (fun _ _ hx' hy' ↦ hf.nonneg hx' hy')
      (fun y _ ↦ im_denseStieltjesKernel_nonneg hf hμ hz y) z (le_max_left 0 x) hint
    change z.im ≤ (d x).im at him
    rw [h0, Complex.zero_im] at him
    linarith
  refine (hd_cont.continuousOn.inv₀ hd_ne).neg.congr fun x hx ↦ ?_
  have hmul : d x * denseStieltjesKernel f μ_w z x = -1 := by
    dsimp [d]
    rw [max_eq_right hx]
    linear_combination denseStieltjesKernel_eq hf hμ hz hx
  dsimp only [Pi.neg_apply, Pi.inv_apply]
  calc denseStieltjesKernel f μ_w z x
      = (d x)⁻¹ * (d x * denseStieltjesKernel f μ_w z x) :=
        (inv_mul_cancel_left₀ (hd_ne x hx) _).symm
    _ = (d x)⁻¹ * (-1) := by rw [hmul]
    _ = -(d x)⁻¹ := by ring

/-- Global uniqueness of `denseStieltjesKernel f μ_w` among measurable holomorphic Herglotz
solutions of Eq. `(2.5)` (`main.tex:322`) on `ℂ⁺ × [0, ∞)`. -/
theorem denseStieltjesKernel_unique {f : ℝ → ℝ → ℝ} {μ_w : ProbabilityMeasure ℝ}
    (hf : IsIERKernel f) (hμ : (μ_w : Measure ℝ) (Set.Iio 0) = 0) {H : ℂ → ℝ → ℂ}
    (hH_im : ∀ z : ℂ, 0 < z.im → ∀ x : ℝ, 0 ≤ x → 0 < (H z x).im)
    (hH_hol : ∀ x : ℝ, 0 ≤ x → DifferentiableOn ℂ (fun z ↦ H z x) {z : ℂ | 0 < z.im})
    (hH_meas : ∀ z : ℂ, 0 < z.im → AEStronglyMeasurable (H z) (μ_w : Measure ℝ))
    (hH_int : ∀ z : ℂ, 0 < z.im → ∀ x : ℝ, 0 ≤ x →
      Integrable (fun y ↦ (f x y : ℂ) * H z y) (μ_w : Measure ℝ))
    (hH_eq : ∀ z : ℂ, 0 < z.im → ∀ x : ℝ, 0 ≤ x →
      z * H z x = -1 - H z x * ∫ y, (f x y : ℂ) * H z y ∂(μ_w : Measure ℝ)) :
    ∀ z : ℂ, 0 < z.im → ∀ x : ℝ, 0 ≤ x → H z x = denseStieltjesKernel f μ_w z x := by
  obtain ⟨C_f, hCf, hf_bdd⟩ := hf.exists_pos_bound
  have hD_meas : ∀ z : ℂ, 0 < z.im →
      AEStronglyMeasurable (denseStieltjesKernel f μ_w z) (μ_w : Measure ℝ) := fun z hz ↦
    ((continuousOn_denseStieltjesKernel hf hμ hz).comp_continuous
      (continuous_const.max continuous_id) (fun _ ↦ le_max_left 0 _)).aestronglyMeasurable.congr
      (by filter_upwards [ae_nonneg_of_Iio_zero_dense hμ] with x hx
          dsimp only [Function.comp_def, id_eq]
          rw [max_eq_right hx])
  have hD_int : ∀ z : ℂ, 0 < z.im → ∀ x : ℝ, 0 ≤ x →
      Integrable (fun y ↦ (f x y : ℂ) * denseStieltjesKernel f μ_w z y) (μ_w : Measure ℝ) :=
    fun z hz x hx ↦ integrable_kernel_mul_of_norm_le hμ hf.continuousOn
      (fun _ _ hx' hy' ↦ ⟨hf.nonneg hx' hy', hf_bdd hx' hy'⟩) (hD_meas z hz)
      (fun y _ ↦ norm_denseStieltjesKernel_le hz y) hx
  exact denseStieltjes_unique hCf.le hμ hf.continuousOn
    (fun _ _ hx hy ↦ ⟨hf.nonneg hx hy, hf_bdd hx hy⟩) hH_im
    (fun _ hz _ hx ↦ im_denseStieltjesKernel_pos hf hμ hz hx) hH_hol
    (fun _ hx ↦ differentiableOn_denseStieltjesKernel hf hμ hx) hH_meas hD_meas hH_int hD_int
    hH_eq (fun _ hz _ hx ↦ denseStieltjesKernel_eq hf hμ hz hx)

/-- Counterexample showing that dropping the Herglotz positivity condition `0 < (H z x).im` in
`denseStieltjesKernel_unique` breaks uniqueness even in the homogeneous case `f ≡ 1`: the
non-Herglotz branch `H_-(z, x) = -z - denseStieltjesKernel (fun _ _ ↦ 1) μ_w z 0` is holomorphic on
`ℂ⁺`, measurable on `ℝ`, and satisfies Eq. `(2.5)` everywhere on `ℂ⁺ × [0, ∞)`, yet differs from
`denseStieltjesKernel` at `(i, 0)` (with negative imaginary part). -/
theorem denseStieltjes_nonherglotz_counterexample (μ_w : ProbabilityMeasure ℝ)
    (hμ : (μ_w : Measure ℝ) (Set.Iio 0) = 0) :
    let f : ℝ → ℝ → ℝ := fun _ _ ↦ 1
    let H_neg : ℂ → ℝ → ℂ := fun z _ ↦ -z - denseStieltjesKernel f μ_w z 0
    (∀ x : ℝ, 0 ≤ x → DifferentiableOn ℂ (fun z ↦ H_neg z x) {z : ℂ | 0 < z.im}) ∧
      (∀ z : ℂ, 0 < z.im → AEStronglyMeasurable (H_neg z) (μ_w : Measure ℝ)) ∧
      (∀ z : ℂ, 0 < z.im → ∀ x : ℝ, 0 ≤ x →
        Integrable (fun y ↦ (f x y : ℂ) * H_neg z y) (μ_w : Measure ℝ)) ∧
      (∀ z : ℂ, 0 < z.im → ∀ x : ℝ, 0 ≤ x →
        z * H_neg z x = -1 - H_neg z x * ∫ y, (f x y : ℂ) * H_neg z y ∂(μ_w : Measure ℝ)) ∧
      (H_neg Complex.I 0).im < 0 ∧
      H_neg Complex.I 0 ≠ denseStieltjesKernel f μ_w Complex.I 0 := by
  dsimp only
  let f : ℝ → ℝ → ℝ := fun _ _ ↦ 1
  let s : ℂ → ℂ := fun z ↦ denseStieltjesKernel f μ_w z 0
  let H_neg : ℂ → ℝ → ℂ := fun z _ ↦ -z - s z
  have hf1 : IsIERKernel f :=
    (isIERKernel_def f).mpr ⟨fun _ _ _ _ ↦ rfl, fun _ _ _ _ ↦ zero_le_one, continuousOn_const, 1,
      zero_lt_one, fun _ _ _ _ ↦ le_rfl⟩
  have hs_hol : DifferentiableOn ℂ s {z : ℂ | 0 < z.im} :=
    differentiableOn_denseStieltjesKernel hf1 hμ le_rfl
  have hs_eq_const : ∀ z : ℂ, 0 < z.im → ∀ x : ℝ, 0 ≤ x →
      denseStieltjesKernel f μ_w z x = s z := by
    intro z hz x hx
    set Iint : ℂ := ∫ y, (f 0 y : ℂ) * denseStieltjesKernel f μ_w z y ∂(μ_w : Measure ℝ)
    have hIint_x : (∫ y, (f x y : ℂ) * denseStieltjesKernel f μ_w z y ∂(μ_w : Measure ℝ)) =
        Iint := by simp [f, Iint]
    have hD_meas : AEStronglyMeasurable (denseStieltjesKernel f μ_w z) (μ_w : Measure ℝ) :=
      ((continuousOn_denseStieltjesKernel hf1 hμ hz).comp_continuous
        (continuous_const.max continuous_id) (fun _ ↦ le_max_left 0 _)).aestronglyMeasurable.congr
        (by filter_upwards [ae_nonneg_of_Iio_zero_dense hμ] with y hy
            dsimp only [Function.comp_def, id_eq]; rw [max_eq_right hy])
    have hint : Integrable (fun y ↦ (f 0 y : ℂ) * denseStieltjesKernel f μ_w z y)
        (μ_w : Measure ℝ) :=
      integrable_kernel_mul_of_norm_le hμ hf1.continuousOn (fun _ _ _ _ ↦ ⟨zero_le_one, le_rfl⟩)
        hD_meas (fun y _ ↦ norm_denseStieltjesKernel_le hz y) (le_rfl : (0 : ℝ) ≤ 0)
    have hd_im : z.im ≤ (z + Iint).im := by
      simpa only [Iint, f, Complex.ofReal_one, one_mul] using
        dense_denom_im_ge hμ (fun _ _ _ _ ↦ zero_le_one)
          (fun y _ ↦ im_denseStieltjesKernel_nonneg hf1 hμ hz y) z (le_rfl : (0 : ℝ) ≤ 0) hint
    have hd_ne : z + Iint ≠ 0 := fun h0 ↦ by
      have him : 0 < (z + Iint).im := hz.trans_le hd_im
      rw [h0, Complex.zero_im] at him
      linarith
    have hx_mul : (z + Iint) * denseStieltjesKernel f μ_w z x = -1 := by
      have heq := denseStieltjesKernel_eq hf1 hμ hz hx
      rw [hIint_x] at heq
      linear_combination heq
    have h0_mul : (z + Iint) * s z = -1 := by
      have heq := denseStieltjesKernel_eq hf1 hμ hz le_rfl
      linear_combination heq
    exact mul_left_cancel₀ hd_ne (hx_mul.trans h0_mul.symm)
  have hs_quad : ∀ z : ℂ, 0 < z.im → z * s z = -1 - s z * s z := by
    intro z hz
    have heq := denseStieltjesKernel_eq hf1 hμ hz le_rfl
    have hint : (∫ y, (f 0 y : ℂ) * denseStieltjesKernel f μ_w z y ∂(μ_w : Measure ℝ)) = s z := by
      have hcongr : (fun y ↦ (f 0 y : ℂ) * denseStieltjesKernel f μ_w z y) =ᵐ[(μ_w : Measure ℝ)]
          fun _ ↦ s z := by
        filter_upwards [ae_nonneg_of_Iio_zero_dense hμ] with y hy
        simp only [f, Complex.ofReal_one, one_mul, hs_eq_const z hz y hy]
      rw [integral_congr_ae hcongr, integral_const, MeasureTheory.probReal_univ, one_smul]
    simpa [s, hint] using heq
  refine ⟨fun _ _ ↦ differentiableOn_id.neg.sub hs_hol,
    fun z _ ↦ aestronglyMeasurable_const, fun _ _ _ _ ↦ integrable_const _, ?_, ?_, ?_⟩
  · intro z hz x _
    have hint : (∫ y, (f x y : ℂ) * H_neg z y ∂(μ_w : Measure ℝ)) = -z - s z := by
      simp [f, H_neg, MeasureTheory.probReal_univ]
    rw [hint]
    dsimp only [H_neg, s]
    linear_combination hs_quad z hz
  · have hs_im : 0 < (s Complex.I).im := im_denseStieltjesKernel_pos hf1 hμ (by simp) le_rfl
    change (-Complex.I - s Complex.I).im < 0
    simp only [Complex.sub_im, Complex.neg_im, Complex.I_im]
    linarith
  · have hs_im : 0 < (s Complex.I).im := im_denseStieltjesKernel_pos hf1 hμ (by simp) le_rfl
    intro hne
    have him := congrArg Complex.im hne
    change (-Complex.I - s Complex.I).im = (s Complex.I).im at him
    simp only [Complex.sub_im, Complex.neg_im, Complex.I_im] at him
    linarith

/-- Identification `denseStieltjesKernel f μ_w z x = denseStieltjesKernelLip f μ_w z x` on
`ℂ⁺ × [0, ∞)` whenever `f` is Lipschitz. -/
theorem denseStieltjesKernel_eq_of_isLipschitzIERKernel {f : ℝ → ℝ → ℝ}
    {μ_w : ProbabilityMeasure ℝ} (hf : IsLipschitzIERKernel f)
    (hμ : (μ_w : Measure ℝ) (Set.Iio 0) = 0) {z : ℂ} (hz : 0 < z.im) {x : ℝ} (hx : 0 ≤ x) :
    denseStieltjesKernel f μ_w z x = denseStieltjesKernelLip f μ_w z x := by
  obtain ⟨C_f, _, hf_bdd⟩ := hf.isIERKernel.exists_pos_bound
  have hL_meas : ∀ w : ℂ, 0 < w.im →
      AEStronglyMeasurable (denseStieltjesKernelLip f μ_w w) (μ_w : Measure ℝ) := fun w hw ↦
    ((continuousOn_denseStieltjesKernelLip hf hμ hw).comp_continuous
      (continuous_const.max continuous_id) (fun _ ↦ le_max_left 0 _)).aestronglyMeasurable.congr
      (by filter_upwards [ae_nonneg_of_Iio_zero_dense hμ] with y hy
          dsimp only [Function.comp_def, id_eq]
          rw [max_eq_right hy])
  have hL_int : ∀ w : ℂ, 0 < w.im → ∀ x' : ℝ, 0 ≤ x' →
      Integrable (fun y ↦ (f x' y : ℂ) * denseStieltjesKernelLip f μ_w w y) (μ_w : Measure ℝ) :=
    fun w hw x' hx' ↦ integrable_kernel_mul_of_norm_le hμ hf.isIERKernel.continuousOn
      (fun _ _ ha hb ↦ ⟨hf.isIERKernel.nonneg ha hb, hf_bdd ha hb⟩) (hL_meas w hw)
      (fun y _ ↦ norm_denseStieltjesKernelLip_le hw y) hx'
  exact (denseStieltjesKernel_unique hf.isIERKernel hμ
    (fun _ hw _ hy ↦ im_denseStieltjesKernelLip_pos hf hμ hw hy)
    (fun y _ ↦ (tendsto_nat_sparseStieltjesKernel_lip hf hμ y).1) hL_meas hL_int
    (fun _ hw _ hy ↦ denseStieltjesKernelLip_eq hf hμ hw hy) z hz x hx).symm

/-- **Corollary 2.11 (kernel convergence)**: for any `IsLipschitzIERKernel f`, `z ∈ ℂ⁺`, and
`x ≥ 0`, `H^λ(z, x) → H(z, x)` as `λ → ∞`. -/
theorem tendsto_sparseStieltjesKernel_atTop {f : ℝ → ℝ → ℝ} {μ_w : ProbabilityMeasure ℝ}
    (hf : IsLipschitzIERKernel f) (hμ : (μ_w : Measure ℝ) (Set.Iio 0) = 0)
    {z : ℂ} (hz : 0 < z.im) {x : ℝ} (hx : 0 ≤ x) :
    Tendsto (fun lam : ℝ ↦ sparseStieltjesKernel f μ_w lam z x) atTop
      (𝓝 (denseStieltjesKernel f μ_w z x)) := by
  rw [denseStieltjesKernel_eq_of_isLipschitzIERKernel hf hμ hz hx]
  exact tendsto_sparseStieltjesKernel_atTop_lip hf hμ hz hx

private lemma tendsto_ierHomDensity_approxLipKernel {V : Type*} [Fintype V] (H : SimpleGraph V)
    {f : ℝ → ℝ → ℝ} (hf : IsIERKernel f) {μ_w : ProbabilityMeasure ℝ}
    (hμ : (μ_w : Measure ℝ) (Set.Iio 0) = 0) {C_f : ℝ} (hCf : 0 < C_f)
    (hf_bdd : ∀ ⦃x y : ℝ⦄, 0 ≤ x → 0 ≤ y → f x y ≤ C_f) :
    Tendsto (fun n : ℕ ↦ ierHomDensity H (approxLipKernel f C_f n) μ_w) atTop
      (𝓝 (ierHomDensity H f μ_w)) := by
  classical
  simp_rw [ierHomDensity_def]
  refine tendsto_integral_of_dominated_convergence (fun _ ↦ C_f ^ H.edgeFinset.card)
    (fun n ↦ ?_) (integrable_const _) (fun n ↦ ?_) ?_
  · have he (e : Sym2 V) : Continuous fun x : V → ℝ ↦
        Sym2.lift ⟨fun a b ↦
          (approxLipKernel f C_f n (x a) (x b) + approxLipKernel f C_f n (x b) (x a)) / 2,
          fun _ _ ↦ by ring⟩ e := by
      induction e using Sym2.ind with
      | _ a b =>
        simp only [Sym2.lift_mk]
        have hcn := continuous_approxLipKernel hf C_f n
        have h1 : Continuous fun x : V → ℝ ↦
            Function.uncurry (approxLipKernel f C_f n) (x a, x b) :=
          hcn.comp ((continuous_apply a).prodMk (continuous_apply b))
        have h2 : Continuous fun x : V → ℝ ↦
            Function.uncurry (approxLipKernel f C_f n) (x b, x a) :=
          hcn.comp ((continuous_apply b).prodMk (continuous_apply a))
        simpa [Function.uncurry_apply_pair] using (h1.add h2).div_const 2
    exact (continuous_finsetProd H.edgeFinset fun e _ ↦ he e).aestronglyMeasurable
  · refine Eventually.of_forall fun x ↦ ?_
    have hnn_edge (e : Sym2 V) :
        0 ≤ Sym2.lift ⟨fun a b ↦
          (approxLipKernel f C_f n (x a) (x b) + approxLipKernel f C_f n (x b) (x a)) / 2,
          fun _ _ ↦ by ring⟩ e := by
      induction e using Sym2.ind with
      | _ a b =>
        exact div_nonneg (add_nonneg (approxLipKernel_nonneg hf hCf.le n _ _)
          (approxLipKernel_nonneg hf hCf.le n _ _)) (by norm_num)
    rw [Real.norm_of_nonneg (Finset.prod_nonneg fun e _ ↦ hnn_edge e)]
    calc ∏ e ∈ H.edgeFinset, Sym2.lift ⟨fun a b ↦
            (approxLipKernel f C_f n (x a) (x b) + approxLipKernel f C_f n (x b) (x a)) / 2,
            fun _ _ ↦ by ring⟩ e
        ≤ ∏ _e ∈ H.edgeFinset, C_f := by
          refine Finset.prod_le_prod₀ (fun e _ ↦ hnn_edge e) fun e _ ↦ ?_
          induction e using Sym2.ind with
          | _ a b =>
            simp only [Sym2.lift_mk]
            linarith [approxLipKernel_le (f := f) C_f n (x a) (x b),
              approxLipKernel_le (f := f) C_f n (x b) (x a)]
      _ = C_f ^ H.edgeFinset.card := Finset.prod_const C_f
  · filter_upwards [ae_nonneg_prod_of_Iio_zero hμ (ι := V)] with x hx
    refine tendsto_finsetProd _ fun e _ ↦ ?_
    induction e using Sym2.ind with
    | _ a b =>
      simp only [Sym2.lift_mk]
      exact ((tendsto_approxLipKernel hf hf_bdd (hx a) (hx b)).add
        (tendsto_approxLipKernel hf hf_bdd (hx b) (hx a))).div_const 2

/-- **Proposition 1.2(b) (`main.tex:319`, Eq. `(2.5)`)**: for every `IsIERKernel f` and
`z ∈ ℂ⁺`, `St_{μ_f}(z) = ∫ H(z, x) dμ_w(x)`. -/
theorem resolventTransform_denseLSD_eq_integral {f : ℝ → ℝ → ℝ} {μ_w : ProbabilityMeasure ℝ}
    (hf : IsIERKernel f) (hμ : (μ_w : Measure ℝ) (Set.Iio 0) = 0)
    {z : ℂ} (hz : 0 < z.im) :
    resolventTransform (denseLSD f μ_w : Measure ℝ) z =
      ∫ x, denseStieltjesKernel f μ_w z x ∂(μ_w : Measure ℝ) := by
  let C_f : ℝ := Classical.choose hf.exists_pos_bound
  obtain ⟨hCf, hf_bdd⟩ := Classical.choose_spec hf.exists_pos_bound
  let f_n := fun n : ℕ ↦ approxLipKernel f C_f n
  have hfn_lip (n : ℕ) : IsLipschitzIERKernel (f_n n) :=
    isLipschitzIERKernel_approxLipKernel hf hCf n
  have hmom_tend : ∀ k : ℕ, Tendsto (fun n : ℕ ↦
      ∫ x : ℝ, x ^ k ∂(denseLSD (f_n n) μ_w : Measure ℝ)) atTop
      (𝓝 (∫ x : ℝ, x ^ k ∂(denseLSD f μ_w : Measure ℝ))) := fun k ↦ by
    simp_rw [integral_pow_denseLSD (hfn_lip _).isIERKernel hμ, integral_pow_denseLSD hf hμ]
    rcases Nat.even_or_odd k with ⟨m, rfl⟩ | hodd
    · rw [show m + m = 2 * m by omega]
      simp_rw [denseMomentSeq_two_mul]
      exact tendsto_finsetSum _ fun p _ ↦
        tendsto_ierHomDensity_approxLipKernel (partitionGraph p) hf hμ hCf hf_bdd
    · simp_rw [denseMomentSeq_of_odd _ _ hodd]; exact tendsto_const_nhds
  have hmeas_lim : Tendsto (fun n : ℕ ↦ denseLSD (f_n n) μ_w) atTop (𝓝 (denseLSD f μ_w)) :=
    tendsto_of_tendsto_integral_pow_of_isMomentDeterminate (isMomentDeterminate_denseLSD hf hμ)
      (fun k ↦ Eventually.of_forall fun n ↦
        integrable_pow_denseLSD (hfn_lip n).isIERKernel hμ k) hmom_tend
  have hlhs := ProbabilityMeasure.tendsto_resolventTransform_of_tendsto hmeas_lim hz.ne'
  have hrhs : Tendsto (fun n : ℕ ↦
      ∫ x, denseStieltjesKernelLip (f_n n) μ_w z x ∂(μ_w : Measure ℝ)) atTop
      (𝓝 (∫ x, denseStieltjesKernel f μ_w z x ∂(μ_w : Measure ℝ))) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ z.im⁻¹) (fun n ↦ ?_)
      (integrable_const z.im⁻¹) (fun n ↦ Eventually.of_forall fun x ↦
        norm_denseStieltjesKernelLip_le hz x) ?_
    · exact ((continuousOn_denseStieltjesKernelLip (hfn_lip n) hμ hz).comp_continuous
        (continuous_const.max continuous_id) (fun _ ↦ le_max_left 0 _)).aestronglyMeasurable.congr
        (by filter_upwards [ae_nonneg_of_Iio_zero_dense hμ] with x hx
            dsimp only [Function.comp_def, id_eq]
            rw [max_eq_right hx])
    · filter_upwards [ae_nonneg_of_Iio_zero_dense hμ] with x hx
      simpa only [max_eq_right hx] using (tendsto_approxLip_denseStieltjesKernel hf hμ x).2 hz
  have hlhs' := hlhs.congr fun n ↦
    resolventTransform_denseLSD_eq_integral_lip (hfn_lip n) hμ hz
  exact tendsto_nhds_unique hlhs' hrhs

/-- **Corollary 2.11 (`main.tex:656`)**: for every `IsIERKernel f` and
`z ∈ ℂ⁺`, `St_{μ_λ}(z) → St_{μ_f}(z)` as `λ → ∞`. -/
theorem tendsto_resolventTransform_sparseLSD_atTop {f : ℝ → ℝ → ℝ} {μ_w : ProbabilityMeasure ℝ}
    (hf : IsIERKernel f) (hμ : (μ_w : Measure ℝ) (Set.Iio 0) = 0)
    {z : ℂ} (hz : 0 < z.im) :
    Tendsto (fun lam : ℝ ↦ resolventTransform (sparseLSD f μ_w lam : Measure ℝ) z) atTop
      (𝓝 (resolventTransform (denseLSD f μ_w : Measure ℝ) z)) :=
  ProbabilityMeasure.tendsto_resolventTransform_of_tendsto (tendsto_sparseLSD_atTop hf hμ) hz.ne'

/-- Concrete joint non-vacuity check on `μ_w = uniformMeasure 0 1` and the rank-1 kernel
`f(x, y) = min(max x 0, 1) * min(max y 0, 1)` at `z = i`, `x = 1/2`, verifying Proposition 1.2(b)
and Corollary 2.11 jointly on non-degenerate data. -/
theorem denseStieltjes_nonvacuity_witness :
    let μ_w : ProbabilityMeasure ℝ :=
      ⟨TauCeti.Probability.uniformMeasure 0 1,
        TauCeti.Probability.isProbabilityMeasure_uniformMeasure_zero_one⟩
    let f : ℝ → ℝ → ℝ := fun x y ↦ min (max x 0) 1 * min (max y 0) 1
    IsLipschitzIERKernel f ∧
      (μ_w : Measure ℝ) (Set.Iio 0) = 0 ∧
      0 < (denseStieltjesKernel f μ_w Complex.I (1 / 2)).im ∧
      Complex.I * denseStieltjesKernel f μ_w Complex.I (1 / 2) =
        -1 - denseStieltjesKernel f μ_w Complex.I (1 / 2) *
          ∫ y, (f (1 / 2) y : ℂ) * denseStieltjesKernel f μ_w Complex.I y ∂(μ_w : Measure ℝ) ∧
      resolventTransform (denseLSD f μ_w : Measure ℝ) Complex.I =
        ∫ x, denseStieltjesKernel f μ_w Complex.I x ∂(μ_w : Measure ℝ) ∧
      Tendsto (fun lam : ℝ ↦ resolventTransform (sparseLSD f μ_w lam : Measure ℝ) Complex.I)
        atTop (𝓝 (resolventTransform (denseLSD f μ_w : Measure ℝ) Complex.I)) ∧
      Tendsto (fun lam : ℝ ↦ sparseStieltjesKernel f μ_w lam Complex.I (1 / 2)) atTop
        (𝓝 (denseStieltjesKernel f μ_w Complex.I (1 / 2))) := by
  intro μ_w f
  have hμ : (μ_w : Measure ℝ) (Set.Iio 0) = 0 := by
    change TauCeti.Probability.uniformMeasure 0 1 (Set.Iio 0) = 0
    rw [TauCeti.Probability.uniformMeasure_Iio zero_lt_one zero_le_one]
    simp
  have hf : IsLipschitzIERKernel f := by
    have hclamp_mem (t : ℝ) : 0 ≤ min (max t 0) 1 ∧ min (max t 0) 1 ≤ 1 :=
      ⟨le_min (le_max_right _ _) zero_le_one, min_le_right _ _⟩
    have hcont : Continuous (Function.uncurry f) :=
      ((continuous_fst.max continuous_const).min continuous_const).mul
        ((continuous_snd.max continuous_const).min continuous_const)
    have hf_ier : IsIERKernel f := by
      rw [isIERKernel_def]
      exact ⟨fun x y _ _ ↦ mul_comm _ _,
        fun x y _ _ ↦ mul_nonneg (hclamp_mem x).1 (hclamp_mem y).1, hcont.continuousOn,
        ⟨1, zero_lt_one, fun x y _ _ ↦
          (mul_le_of_le_one_left (hclamp_mem y).1 (hclamp_mem x).2).trans (hclamp_mem y).2⟩⟩
    rw [isLipschitzIERKernel_def]
    refine ⟨hf_ier, ⟨1, zero_le_one, fun x₁ x₂ y _ _ _ ↦ ?_⟩⟩
    have hclamp_lip : |min (max x₁ 0) 1 - min (max x₂ 0) 1| ≤ |x₁ - x₂| := by
      have h1 : |min (max x₁ 0) 1 - min (max x₂ 0) 1| ≤ |max x₁ 0 - max x₂ 0| := by
        simpa [Real.dist_eq] using
          ((LipschitzWith.id).min_const 1).dist_le_mul (max x₁ 0) (max x₂ 0)
      have h2 : |max x₁ 0 - max x₂ 0| ≤ |x₁ - x₂| := by
        simpa [Real.dist_eq] using ((LipschitzWith.id).max_const 0).dist_le_mul x₁ x₂
      exact h1.trans h2
    dsimp [f]
    rw [← sub_mul, abs_mul, abs_of_nonneg (hclamp_mem y).1, one_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (hclamp_mem y).2).trans hclamp_lip
  have hz : (0 : ℝ) < Complex.I.im := by simp
  have hx : (0 : ℝ) ≤ 1 / 2 := by norm_num
  exact ⟨hf, hμ, im_denseStieltjesKernel_pos hf.isIERKernel hμ hz hx,
    denseStieltjesKernel_eq hf.isIERKernel hμ hz hx,
    resolventTransform_denseLSD_eq_integral hf.isIERKernel hμ hz,
    tendsto_resolventTransform_sparseLSD_atTop hf.isIERKernel hμ hz,
    tendsto_sparseStieltjesKernel_atTop hf hμ hz hx⟩

end Papers.arxiv_2312_02805

end
