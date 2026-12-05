module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Takiko Sasaki, Shu Takamatsu, Hiroyuki
   Takamura, "The lifespan of classical solutions of one dimensional wave equations with
   semilinear terms of the spatial derivative", arXiv:2306.07070 (v1),
   https://arxiv.org/abs/2306.07070, DOI: https://doi.org/10.3934/math.20231300. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_07070.LowerBound

import PaperLib.MeasureTheory.Integral.MovingBoundaryLeibniz
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Topology.UniformSpace.UniformConvergence

/-!
# Picard Convergence and Lifespan Lower Bound (Theorem 2.1 / Section 3)

Geometric contraction of the Picard differences $\{w_{n+1} - w_n\}$ and
$\{\partial_t w_{n+1} - \partial_t w_n\}$ on `slab T` (in both regimes $p \ge 2$ and $1 < p < 2$),
uniform convergence to a $C^1(\mathrm{slab}\ T)$ fixed point of
$w = \varepsilon u_x^0 + \overline{L'}(|w|^p)$, reconstruction of a classical solution via
Proposition 2.1 (`isClassicalSolution_of_duhamelConj_eq`), and the small-data lifespan
lower bound $T \ge C_1 \varepsilon^{-(p - 1)}$ (Theorem 2.1), completing Section 3 of
`arXiv:2306.07070v1`.

## Main declarations

- `picard_w_diff`: geometric contraction
  $|w_{n+1}(x, t) - w_n(x, t)| \le (2 M \varepsilon) (1/2)^n$ on `slab T`.
- `picard_vt_diff`: geometric contraction
  $|(w_{n+1})_t(x, t) - (w_n)_t(x, t)| \le K_1 ((1/2)^{\min(p-1, 1)})^n$ on `slab T`.
- `exists_classicalSolution_of_smallness`: local existence of a classical solution under
  $2^{p + 2} p (2 M)^{p - 1} \varepsilon^{p - 1} (T + R) \le 1$.
- `exists_classicalSolution_lower_bound`: **Theorem 2.1** (`\label{thm:lower-bound}`, eq. 2.14).

## Source correspondence

- Section 3 contraction estimates (lines 455–540 of `arXiv:2306.07070v1`): `picard_w_diff`,
  `picard_vt_diff`.
- `\label{thm:lower-bound}` (Theorem 2.1, eq. 2.14): `exists_classicalSolution_of_smallness`,
  `exists_classicalSolution_lower_bound`.

## Formalization Notes

In `arXiv:2306.07070v1`, eq. (3.2) omits the initial trace
$\frac{\varepsilon^p}{2}(|f'(x+t)|^p - |f'(x-t)|^p)$ and writes $L'$ in place of $\overline{L'}$;
`picardPair` carries the exact trace, which cancels in successive differences
`picardVt (n + 1) - picardVt n`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2306_07070

open Set Function MeasureTheory Filter
open scoped Topology ContDiff

/-! ### 1. Geometric contraction of Picard iterates on `slab T` -/

section PicardContraction

private lemma smallness_le_quarter {p M ε T R : ℝ} (hp : 1 < p) (hT : 0 < T) (hR : 1 ≤ R)
    (hε : 0 < ε) (hM : 0 < M)
    (hsmall : 2 ^ (p + 2) * p * (2 * M) ^ (p - 1) * ε ^ (p - 1) * (T + R) ≤ 1) :
    2 ^ p * p * (2 * M) ^ (p - 1) * ε ^ (p - 1) * (T + R) ≤ 1 / 4 ∧
      p * (2 * M) ^ (p - 1) * ε ^ (p - 1) * (T + R) ≤ 1 / 4 := by
  have h2p2 : (2 : ℝ) ^ (p + 2) = 4 * (2 : ℝ) ^ p := by
    rw [Real.rpow_add two_pos]
    norm_num
    ring
  have h1 : 2 ^ p * p * (2 * M) ^ (p - 1) * ε ^ (p - 1) * (T + R) ≤ 1 / 4 := by
    have hmul : 4 * (2 ^ p * p * (2 * M) ^ (p - 1) * ε ^ (p - 1) * (T + R)) =
        2 ^ (p + 2) * p * (2 * M) ^ (p - 1) * ε ^ (p - 1) * (T + R) := by
      rw [h2p2]; ring
    linarith
  have h2p_ge1 : (1 : ℝ) ≤ 2 ^ p := Real.one_le_rpow one_le_two (zero_le_one.trans hp.le)
  have hnn : 0 ≤ p * (2 * M) ^ (p - 1) * ε ^ (p - 1) * (T + R) := by positivity
  have h2 : p * (2 * M) ^ (p - 1) * ε ^ (p - 1) * (T + R) ≤ 1 / 4 := by
    calc p * (2 * M) ^ (p - 1) * ε ^ (p - 1) * (T + R)
        = 1 * (p * (2 * M) ^ (p - 1) * ε ^ (p - 1) * (T + R)) := (one_mul _).symm
      _ ≤ 2 ^ p * (p * (2 * M) ^ (p - 1) * ε ^ (p - 1) * (T + R)) :=
          mul_le_mul_of_nonneg_right h2p_ge1 hnn
      _ = 2 ^ p * p * (2 * M) ^ (p - 1) * ε ^ (p - 1) * (T + R) := by ring
      _ ≤ 1 / 4 := h1
  exact ⟨h1, h2⟩

/-- Geometric contraction `|w_{n+1}(x, t) - w_n(x, t)| ≤ (2 * M * ε) * (1 / 2) ^ n` on `slab T`. -/
theorem picard_w_diff {f g : ℝ → ℝ} {p ε T R : ℝ} (hp : 1 < p) (hT : 0 < T) (hR : 1 ≤ R)
    (hε : 0 < ε) (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 1 g)
    (hf_supp : tsupport f ⊆ {z : ℝ | |z| ≤ R}) (hg_supp : tsupport g ⊆ {z : ℝ | |z| ≤ R})
    (hM : 0 < initialDataNorm f g)
    (hsmall : 2 ^ (p + 2) * p * (2 * initialDataNorm f g) ^ (p - 1) * ε ^ (p - 1) * (T + R) ≤ 1)
    (n : ℕ) :
    ∀ x : ℝ, ∀ t ∈ Set.Icc 0 T,
      |picardW f g p ε (n + 1) x t - picardW f g p ε n x t| ≤
        2 * initialDataNorm f g * ε * (1 / 2 : ℝ) ^ n := by
  set M := initialDataNorm f g
  have hR0 : 0 ≤ R := zero_le_one.trans hR
  have h2Me_pos : 0 < 2 * M * ε := by positivity
  obtain ⟨h_step_coeff, _⟩ := smallness_le_quarter hp hT hR hε hM hsmall
  induction n with
  | zero =>
    intro x t ht
    have h0_c1 : ContDiffOn ℝ 1 (Function.uncurry (picardW f g p ε 0)) (slab T) :=
      (picard_reg hp hT hf hg 0).1
    have h0_bdd : ∀ y : ℝ, ∀ s ∈ Set.Icc 0 T, |picardW f g p ε 0 y s| ≤ 2 * M * ε :=
      (picard_bounds hp hT hR hε hf hg hf_supp hg_supp hM hsmall 0).1
    have hcont_nl : ContinuousOn (Function.uncurry fun y s ↦ |picardW f g p ε 0 y s| ^ p)
        (slab T) :=
      (Real.continuous_rpow_const (zero_le_one.trans hp.le)).comp_continuousOn
        (continuous_abs.comp_continuousOn h0_c1.continuousOn)
    have hdiff_eq : picardW f g p ε 1 x t - picardW f g p ε 0 x t =
        duhamelConjDerivOp (fun y s ↦ |picardW f g p ε 0 y s| ^ p) x t := by
      change (ε * freeWaveX f g x t +
          duhamelConjDerivOp (fun y s ↦ |picardW f g p ε 0 y s| ^ p) x t) -
        ε * freeWaveX f g x t = _
      ring
    rw [hdiff_eq, pow_zero, mul_one]
    have h1 : |duhamelConjDerivOp (fun y s ↦ |picardW f g p ε 0 y s| ^ p) x t| ≤
        duhamelDerivOp (fun y s ↦ |picardW f g p ε 0 y s| ^ p) x t := by
      refine (abs_duhamelConjDerivOp_le hcont_nl ht (x := x)).trans_eq ?_
      congr 1; ext y s
      exact abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) p)
    have h2 := duhamelDerivOp_abs_rpow_le hp hR h2Me_pos.le h0_c1.continuousOn h0_bdd ht (x := x)
    have h2Me_pow : (2 * M * ε) ^ p * (T + R) ≤ 2 * M * ε := by
      have hp_split : (2 * M * ε) ^ p = (2 * M) ^ (p - 1) * ε ^ (p - 1) * (2 * M * ε) := by
        have h := Real.rpow_add_one h2Me_pos.ne' (p - 1)
        rw [show p - 1 + 1 = p by ring] at h
        rw [h, Real.mul_rpow (by positivity) hε.le]
      have hp_ge1 : (1 : ℝ) ≤ p := hp.le
      have hnn : 0 ≤ (2 * M) ^ (p - 1) * ε ^ (p - 1) * (T + R) := by positivity
      calc (2 * M * ε) ^ p * (T + R)
          = (2 * M * ε) * (1 * ((2 * M) ^ (p - 1) * ε ^ (p - 1) * (T + R))) := by
            rw [hp_split]; ring
        _ ≤ (2 * M * ε) * (p * ((2 * M) ^ (p - 1) * ε ^ (p - 1) * (T + R))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hp_ge1 hnn) h2Me_pos.le
        _ ≤ (2 * M * ε) * (1 / 4) := by
            have : p * ((2 * M) ^ (p - 1) * ε ^ (p - 1) * (T + R)) ≤ 1 / 4 := by
              linarith [smallness_le_quarter hp hT hR hε hM hsmall]
            exact mul_le_mul_of_nonneg_left this h2Me_pos.le
        _ ≤ 2 * M * ε := by linarith
    exact (h1.trans h2).trans h2Me_pow
  | succ n ih =>
    intro x t ht
    have h1_c1 := (picard_reg (ε := ε) hp hT hf hg (n + 1)).1
    have h0_c1 := (picard_reg (ε := ε) hp hT hf hg n).1
    have h1_bdd := (picard_bounds hp hT hR hε hf hg hf_supp hg_supp hM hsmall (n + 1)).1
    have h0_bdd := (picard_bounds hp hT hR hε hf hg hf_supp hg_supp hM hsmall n).1
    let g₁ : ℝ → ℝ → ℝ := fun y s ↦ |picardW f g p ε (n + 1) y s| ^ p
    let g₀ : ℝ → ℝ → ℝ := fun y s ↦ |picardW f g p ε n y s| ^ p
    have hg₁_cont : ContinuousOn (Function.uncurry g₁) (slab T) :=
      (Real.continuous_rpow_const (zero_le_one.trans hp.le)).comp_continuousOn
        (continuous_abs.comp_continuousOn h1_c1.continuousOn)
    have hg₀_cont : ContinuousOn (Function.uncurry g₀) (slab T) :=
      (Real.continuous_rpow_const (zero_le_one.trans hp.le)).comp_continuousOn
        (continuous_abs.comp_continuousOn h0_c1.continuousOn)
    have hdiff_eq : picardW f g p ε (n + 2) x t - picardW f g p ε (n + 1) x t =
        duhamelConjDerivOp (fun y s ↦ g₁ y s - g₀ y s) x t := by
      have hsub := duhamelConjDerivOp_sub hg₁_cont hg₀_cont ht (x := x)
      change (ε * freeWaveX f g x t + duhamelConjDerivOp g₁ x t) -
        (ε * freeWaveX f g x t + duhamelConjDerivOp g₀ x t) =
        duhamelConjDerivOp (fun y s ↦ g₁ y s - g₀ y s) x t
      linarith
    rw [hdiff_eq]
    let B : ℝ := 2 ^ p * p * (2 * M * ε) ^ (p - 1) * (2 * M * ε * (1 / 2 : ℝ) ^ n)
    have hB_nn : 0 ≤ B := by positivity
    have hdom_le : ∀ y : ℝ, ∀ s ∈ Set.Icc 0 T, |g₁ y s - g₀ y s| ≤ B := by
      intro y s hs
      have hlip := abs_rpow_sub_abs_rpow_le hp (picardW f g p ε (n + 1) y s) (picardW f g p ε n y s)
      have ha : |picardW f g p ε (n + 1) y s| ^ (p - 1) ≤ (2 * M * ε) ^ (p - 1) :=
        Real.rpow_le_rpow (abs_nonneg _) (h1_bdd y s hs) (sub_nonneg.mpr hp.le)
      have hb : |picardW f g p ε n y s| ^ (p - 1) ≤ (2 * M * ε) ^ (p - 1) :=
        Real.rpow_le_rpow (abs_nonneg _) (h0_bdd y s hs) (sub_nonneg.mpr hp.le)
      have hsum : |picardW f g p ε (n + 1) y s| ^ (p - 1) + |picardW f g p ε n y s| ^ (p - 1) ≤
          2 * (2 * M * ε) ^ (p - 1) := by linarith
      have h2p : 2 ^ (p - 1) * p * (2 * (2 * M * ε) ^ (p - 1)) =
          2 ^ p * p * (2 * M * ε) ^ (p - 1) := by
        have h2eq : (2 : ℝ) ^ p = 2 ^ (p - 1) * 2 := by
          have h := Real.rpow_add_one two_pos.ne' (p - 1)
          rwa [show p - 1 + 1 = p by ring] at h
        rw [h2eq]; ring
      calc |g₁ y s - g₀ y s|
          ≤ 2 ^ (p - 1) * p *
              (|picardW f g p ε (n + 1) y s| ^ (p - 1) + |picardW f g p ε n y s| ^ (p - 1)) *
              |picardW f g p ε (n + 1) y s - picardW f g p ε n y s| := hlip
        _ ≤ 2 ^ (p - 1) * p * (2 * (2 * M * ε) ^ (p - 1)) *
              (2 * M * ε * (1 / 2 : ℝ) ^ n) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hsum (by positivity)) (ih y s hs)
              (abs_nonneg _) (by positivity)
        _ = B := by dsimp [B]; rw [h2p]
    have hg_sub_cont : ContinuousOn (Function.uncurry fun y s ↦ g₁ y s - g₀ y s) (slab T) :=
      hg₁_cont.sub hg₀_cont
    have hg_abs_cont : ContinuousOn (Function.uncurry fun y s ↦ |g₁ y s - g₀ y s|) (slab T) :=
      continuous_abs.comp_continuousOn hg_sub_cont
    have h1 := abs_duhamelConjDerivOp_le hg_sub_cont ht (x := x)
    have h2 : duhamelDerivOp (fun y s ↦ |g₁ y s - g₀ y s|) x t ≤
        duhamelDerivOp (fun _ _ ↦ B) x t :=
      duhamelDerivOp_mono hg_abs_cont continuousOn_const hdom_le ht
    have h3 : duhamelDerivOp (fun _ _ ↦ B) x t ≤ B * (T + R) := by
      rw [duhamelDerivOp_apply]
      simp only [intervalIntegral.integral_const, smul_eq_mul, sub_zero]
      calc (1 / 2 : ℝ) * (t * (B + B)) = B * t := by ring
        _ ≤ B * (T + R) := mul_le_mul_of_nonneg_left (by linarith [ht.2]) hB_nn
    have h4 : B * (T + R) ≤ (1 / 2 : ℝ) * (2 * M * ε * (1 / 2 : ℝ) ^ n) := by
      have hB_eq : B * (T + R) =
          (2 ^ p * p * (2 * M) ^ (p - 1) * ε ^ (p - 1) * (T + R)) *
            (2 * M * ε * (1 / 2 : ℝ) ^ n) := by
        dsimp [B]
        rw [Real.mul_rpow (by positivity) hε.le]
        ring
      rw [hB_eq]
      exact mul_le_mul_of_nonneg_right (h_step_coeff.trans (by norm_num)) (by positivity)
    calc |duhamelConjDerivOp (fun y s ↦ g₁ y s - g₀ y s) x t|
        ≤ duhamelDerivOp (fun _ _ ↦ B) x t := h1.trans h2
      _ ≤ B * (T + R) := h3
      _ ≤ (1 / 2 : ℝ) * (2 * M * ε * (1 / 2 : ℝ) ^ n) := h4
      _ = 2 * M * ε * (1 / 2 : ℝ) ^ (n + 1) := by rw [pow_succ]; ring

/-- Geometric contraction of the time-derivative differences
`|(w_{n+1})_t(x, t) - (w_n)_t(x, t)| ≤ K₁ * ((1 / 2) ^ min (p - 1) 1) ^ n` on `slab T`. -/
theorem picard_vt_diff {f g : ℝ → ℝ} {p ε T R : ℝ} (hp : 1 < p) (hT : 0 < T) (hR : 1 ≤ R)
    (hε : 0 < ε) (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 1 g)
    (hf_supp : tsupport f ⊆ {z : ℝ | |z| ≤ R}) (hg_supp : tsupport g ⊆ {z : ℝ | |z| ≤ R})
    (hM : 0 < initialDataNorm f g)
    (hsmall : 2 ^ (p + 2) * p * (2 * initialDataNorm f g) ^ (p - 1) * ε ^ (p - 1) * (T + R) ≤ 1) :
    ∃ K₁ : ℝ, 0 ≤ K₁ ∧ ∀ n : ℕ, ∀ x : ℝ, ∀ t ∈ Set.Icc 0 T,
      |picardVt f g p ε (n + 1) x t - picardVt f g p ε n x t| ≤
        K₁ * ((1 / 2 : ℝ) ^ min (p - 1) 1) ^ n := by
  set M := initialDataNorm f g
  have hR0 : 0 ≤ R := zero_le_one.trans hR
  have h2Me_pos : 0 < 2 * M * ε := by positivity
  obtain ⟨_, h_vt_coeff⟩ := smallness_le_quarter hp hT hR hε hM hsmall
  set α : ℝ := min (p - 1) 1
  have hα_pos : 0 < α := lt_min (sub_pos.mpr hp) one_pos
  have hα_le1 : α ≤ 1 := min_le_right _ _
  set r : ℝ := (1 / 2 : ℝ) ^ α
  have hr_ge_half : (1 / 2 : ℝ) ≤ r := by
    have h := Real.rpow_le_rpow_of_exponent_ge (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num) hα_le1
    rwa [Real.rpow_one] at h
  have hr_lt_one : r < 1 :=
    Real.rpow_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) hα_pos
  -- Uniform source constant K₀ bounding the nonlinear difference from w_{n+1} - w_n
  let K₀ : ℝ := if 2 ≤ p then
      p * (p - 1) * 2 ^ (p - 2) * (2 * (2 * M * ε) ^ (p - 2)) * (2 * M * ε) * (4 * M * ε) * (T + R)
    else
      2 * p * (2 * M * ε) ^ (p - 1) * (4 * M * ε) * (T + R)
  have hK₀_nn : 0 ≤ K₀ := by
    dsimp [K₀]
    split_ifs with hp2
    · have : 0 ≤ p - 1 := by linarith
      positivity
    · positivity
  refine ⟨max (8 * M * ε) (4 * K₀), by positivity, fun n ↦ ?_⟩
  set K₁ : ℝ := max (8 * M * ε) (4 * K₀)
  induction n with
  | zero =>
    intro x t ht
    rw [pow_zero, mul_one]
    have h1 := (picard_bounds hp hT hR hε hf hg hf_supp hg_supp hM hsmall 1).2 x t ht
    have h0 := (picard_bounds hp hT hR hε hf hg hf_supp hg_supp hM hsmall 0).2 x t ht
    have habs := abs_sub (picardVt f g p ε 1 x t) (picardVt f g p ε 0 x t)
    exact habs.trans (by linarith [le_max_left (8 * M * ε) (4 * K₀)])
  | succ n ih =>
    intro x t ht
    have h1_c1 := (picard_reg (ε := ε) hp hT hf hg (n + 1)).1
    have h0_c1 := (picard_reg (ε := ε) hp hT hf hg n).1
    have h1_vtc := (picard_reg (ε := ε) hp hT hf hg (n + 1)).2.1
    have h0_vtc := (picard_reg (ε := ε) hp hT hf hg n).2.1
    have h1_bdd := (picard_bounds hp hT hR hε hf hg hf_supp hg_supp hM hsmall (n + 1)).1
    have h0_bdd := (picard_bounds hp hT hR hε hf hg hf_supp hg_supp hM hsmall n).1
    have h1_vtb := (picard_bounds hp hT hR hε hf hg hf_supp hg_supp hM hsmall (n + 1)).2
    have h0_vtb := (picard_bounds hp hT hR hε hf hg hf_supp hg_supp hM hsmall n).2
    let d₁ : ℝ → ℝ → ℝ := fun y s ↦
      p * |picardW f g p ε (n + 1) y s| ^ (p - 2) * picardW f g p ε (n + 1) y s *
        picardVt f g p ε (n + 1) y s
    let d₀ : ℝ → ℝ → ℝ := fun y s ↦
      p * |picardW f g p ε n y s| ^ (p - 2) * picardW f g p ε n y s *
        picardVt f g p ε n y s
    have hd₁_cont : ContinuousOn (Function.uncurry d₁) (slab T) :=
      ((continuous_mul_abs_rpow_sub_two hp).comp_continuousOn h1_c1.continuousOn).mul h1_vtc
    have hd₀_cont : ContinuousOn (Function.uncurry d₀) (slab T) :=
      ((continuous_mul_abs_rpow_sub_two hp).comp_continuousOn h0_c1.continuousOn).mul h0_vtc
    have hdiff_eq : picardVt f g p ε (n + 2) x t - picardVt f g p ε (n + 1) x t =
        duhamelConjDerivOp (fun y s ↦ d₁ y s - d₀ y s) x t := by
      have hsub := duhamelConjDerivOp_sub hd₁_cont hd₀_cont ht (x := x)
      change (ε * freeWaveXT f g x t +
          (1 / 2 : ℝ) * (|ε * deriv f (x + t)| ^ p - |ε * deriv f (x - t)| ^ p) +
          duhamelConjDerivOp d₁ x t) -
        (ε * freeWaveXT f g x t +
          (1 / 2 : ℝ) * (|ε * deriv f (x + t)| ^ p - |ε * deriv f (x - t)| ^ p) +
          duhamelConjDerivOp d₀ x t) =
        duhamelConjDerivOp (fun y s ↦ d₁ y s - d₀ y s) x t
      linarith
    rw [hdiff_eq]
    let B : ℝ := p * (2 * M * ε) ^ (p - 1) * (K₁ * r ^ n) +
      (if 2 ≤ p then
        p * (p - 1) * 2 ^ (p - 2) * (2 * (2 * M * ε) ^ (p - 2)) *
          (2 * M * ε * (1 / 2 : ℝ) ^ n) * (4 * M * ε)
      else
        2 * p * (2 * M * ε * (1 / 2 : ℝ) ^ n) ^ (p - 1) * (4 * M * ε))
    have hB_nn : 0 ≤ B := by
      dsimp [B]
      split_ifs with hp2
      · have : 0 ≤ p - 1 := by linarith
        positivity
      · positivity
    have hdom_le : ∀ y : ℝ, ∀ s ∈ Set.Icc 0 T, |d₁ y s - d₀ y s| ≤ B := by
      intro y s hs
      set a₁ := picardW f g p ε (n + 1) y s
      set a₀ := picardW f g p ε n y s
      set b₁ := picardVt f g p ε (n + 1) y s
      set b₀ := picardVt f g p ε n y s
      have hsplit : d₁ y s - d₀ y s =
          p * |a₁| ^ (p - 2) * a₁ * (b₁ - b₀) +
            p * (|a₁| ^ (p - 2) * a₁ - |a₀| ^ (p - 2) * a₀) * b₀ := by
        dsimp [d₁, d₀, a₁, a₀, b₁, b₀]; ring
      have hterm1 : |p * |a₁| ^ (p - 2) * a₁ * (b₁ - b₀)| ≤
          p * (2 * M * ε) ^ (p - 1) * (K₁ * r ^ n) := by
        rw [abs_mul, abs_mul_abs_rpow_sub_two_mul hp]
        exact mul_le_mul
          (mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (abs_nonneg _) (h1_bdd y s hs) (sub_nonneg.mpr hp.le))
            (zero_le_one.trans hp.le))
          (ih y s hs) (abs_nonneg _) (by positivity)
      have hw_diff := picard_w_diff hp hT hR hε hf hg hf_supp hg_supp hM hsmall n y s hs
      have hterm2 : |p * (|a₁| ^ (p - 2) * a₁ - |a₀| ^ (p - 2) * a₀) * b₀| ≤
          if 2 ≤ p then
            p * (p - 1) * 2 ^ (p - 2) * (2 * (2 * M * ε) ^ (p - 2)) *
              (2 * M * ε * (1 / 2 : ℝ) ^ n) * (4 * M * ε)
          else
            2 * p * (2 * M * ε * (1 / 2 : ℝ) ^ n) ^ (p - 1) * (4 * M * ε) := by
        rw [abs_mul, abs_mul, abs_of_pos (zero_lt_one.trans hp)]
        split_ifs with hp2
        · have hlip := abs_signed_rpow_sub_le_of_two_le hp2 a₁ a₀
          have ha₁ : |a₁| ^ (p - 2) ≤ (2 * M * ε) ^ (p - 2) :=
            Real.rpow_le_rpow (abs_nonneg _) (h1_bdd y s hs) (sub_nonneg.mpr hp2)
          have ha₀ : |a₀| ^ (p - 2) ≤ (2 * M * ε) ^ (p - 2) :=
            Real.rpow_le_rpow (abs_nonneg _) (h0_bdd y s hs) (sub_nonneg.mpr hp2)
          have hsum : |a₁| ^ (p - 2) + |a₀| ^ (p - 2) ≤ 2 * (2 * M * ε) ^ (p - 2) := by linarith
          have hsub_le : |(|a₁| ^ (p - 2) * a₁ - |a₀| ^ (p - 2) * a₀)| ≤
              (p - 1) * 2 ^ (p - 2) * (2 * (2 * M * ε) ^ (p - 2)) *
                (2 * M * ε * (1 / 2 : ℝ) ^ n) :=
            hlip.trans (mul_le_mul (mul_le_mul_of_nonneg_left hsum (by positivity)) hw_diff
              (abs_nonneg _) (by positivity))
          have hmul_p := mul_le_mul_of_nonneg_left hsub_le (zero_le_one.trans hp.le)
          have hmul_b := mul_le_mul hmul_p (h0_vtb y s hs) (abs_nonneg _) (by positivity)
          refine hmul_b.trans_eq (by ring)
        · have hlt2 : p < 2 := lt_of_not_ge hp2
          have hlip := abs_signed_rpow_sub_le_of_lt_two hp hlt2 a₁ a₀
          have hpow : |a₁ - a₀| ^ (p - 1) ≤ (2 * M * ε * (1 / 2 : ℝ) ^ n) ^ (p - 1) :=
            Real.rpow_le_rpow (abs_nonneg _) hw_diff (sub_nonneg.mpr hp.le)
          have hsub_le : |(|a₁| ^ (p - 2) * a₁ - |a₀| ^ (p - 2) * a₀)| ≤
              2 * (2 * M * ε * (1 / 2 : ℝ) ^ n) ^ (p - 1) :=
            hlip.trans (mul_le_mul_of_nonneg_left hpow (by norm_num))
          have hmul_p := mul_le_mul_of_nonneg_left hsub_le (zero_le_one.trans hp.le)
          have hmul_b := mul_le_mul hmul_p (h0_vtb y s hs) (abs_nonneg _) (by positivity)
          refine hmul_b.trans_eq (by ring)
      rw [hsplit]
      exact (abs_add_le _ _).trans (add_le_add hterm1 hterm2)
    have hd_sub_cont : ContinuousOn (Function.uncurry fun y s ↦ d₁ y s - d₀ y s) (slab T) :=
      hd₁_cont.sub hd₀_cont
    have hd_abs_cont : ContinuousOn (Function.uncurry fun y s ↦ |d₁ y s - d₀ y s|) (slab T) :=
      continuous_abs.comp_continuousOn hd_sub_cont
    have h1 := abs_duhamelConjDerivOp_le hd_sub_cont ht (x := x)
    have h2 : duhamelDerivOp (fun y s ↦ |d₁ y s - d₀ y s|) x t ≤
        duhamelDerivOp (fun _ _ ↦ B) x t :=
      duhamelDerivOp_mono hd_abs_cont continuousOn_const hdom_le ht
    have h2b : duhamelDerivOp (fun _ _ ↦ B) x t = (1 / 2 : ℝ) * (t * (B + B)) := by
      rw [duhamelDerivOp_apply]
      simp only [intervalIntegral.integral_const, smul_eq_mul, sub_zero]
    have h3 : (1 / 2 : ℝ) * (t * (B + B)) ≤ B * (T + R) := by
      calc (1 / 2 : ℝ) * (t * (B + B)) = B * t := by ring
        _ ≤ B * (T + R) := mul_le_mul_of_nonneg_left (by linarith [ht.2]) hB_nn
    have hB_TR : B * (T + R) ≤ (1 / 4 : ℝ) * (K₁ * r ^ n) + K₀ * r ^ n := by
      have hfirst : p * (2 * M * ε) ^ (p - 1) * (K₁ * r ^ n) * (T + R) ≤
          (1 / 4 : ℝ) * (K₁ * r ^ n) := by
        have heq : p * (2 * M * ε) ^ (p - 1) * (K₁ * r ^ n) * (T + R) =
            (p * (2 * M) ^ (p - 1) * ε ^ (p - 1) * (T + R)) * (K₁ * r ^ n) := by
          rw [Real.mul_rpow (by positivity) hε.le]; ring
        rw [heq]
        exact mul_le_mul_of_nonneg_right h_vt_coeff (by positivity)
      have hsecond : (if 2 ≤ p then
          p * (p - 1) * 2 ^ (p - 2) * (2 * (2 * M * ε) ^ (p - 2)) *
            (2 * M * ε * (1 / 2 : ℝ) ^ n) * (4 * M * ε)
        else
          2 * p * (2 * M * ε * (1 / 2 : ℝ) ^ n) ^ (p - 1) * (4 * M * ε)) * (T + R) ≤
          K₀ * r ^ n := by
        dsimp [K₀]
        split_ifs with hp2
        · have hhalf_le : ((1 / 2 : ℝ) ^ n) ≤ r ^ n :=
            pow_le_pow_left₀ (by norm_num) hr_ge_half n
          have heq1 : p * (p - 1) * 2 ^ (p - 2) * (2 * (2 * M * ε) ^ (p - 2)) *
              (2 * M * ε * (1 / 2 : ℝ) ^ n) * (4 * M * ε) * (T + R) =
              (p * (p - 1) * 2 ^ (p - 2) * (2 * (2 * M * ε) ^ (p - 2)) * (2 * M * ε) *
                (4 * M * ε) * (T + R)) * (1 / 2 : ℝ) ^ n := by ring
          rw [heq1]
          have : 0 ≤ p - 1 := by linarith
          exact mul_le_mul_of_nonneg_left hhalf_le (by positivity)
        · have hr_pow : ((1 / 2 : ℝ) ^ n) ^ (p - 1) = r ^ n := by
            have hα_eq : α = p - 1 := min_eq_left (by linarith)
            dsimp [r]
            rw [hα_eq, ← Real.rpow_natCast (1 / 2 : ℝ) n, ← Real.rpow_mul (by norm_num),
              ← Real.rpow_natCast ((1 / 2 : ℝ) ^ (p - 1)) n, ← Real.rpow_mul (by norm_num)]
            ring_nf
          have heq2 : 2 * p * (2 * M * ε * (1 / 2 : ℝ) ^ n) ^ (p - 1) * (4 * M * ε) * (T + R) =
              (2 * p * (2 * M * ε) ^ (p - 1) * (4 * M * ε) * (T + R)) *
                ((1 / 2 : ℝ) ^ n) ^ (p - 1) := by
            rw [Real.mul_rpow (by positivity) (by positivity)]; ring
          rw [heq2, hr_pow]
      dsimp [B]
      rw [add_mul]
      exact add_le_add hfirst hsecond
    have hK₀_le : K₀ ≤ (1 / 4 : ℝ) * K₁ := by
      have h := le_max_right (8 * M * ε) (4 * K₀)
      linarith
    have hgeom : (1 / 4 : ℝ) * (K₁ * r ^ n) + K₀ * r ^ n ≤ K₁ * r ^ (n + 1) := by
      calc (1 / 4 : ℝ) * (K₁ * r ^ n) + K₀ * r ^ n
          ≤ (1 / 4 : ℝ) * (K₁ * r ^ n) + ((1 / 4 : ℝ) * K₁) * r ^ n :=
            add_le_add le_rfl
              (mul_le_mul_of_nonneg_right hK₀_le
                (pow_nonneg (a := r) (Real.rpow_nonneg (by norm_num) α) n))
        _ = ((1 / 2 : ℝ) * K₁) * r ^ n := by ring
        _ ≤ (r * K₁) * r ^ n :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hr_ge_half (by positivity))
              (pow_nonneg (a := r) (Real.rpow_nonneg (by norm_num) α) n)
        _ = K₁ * r ^ (n + 1) := by rw [pow_succ]; ring
    exact ((((h1.trans h2).trans_eq h2b).trans h3).trans hB_TR).trans hgeom

end PicardContraction

/-! ### 2. Limit passage and lifespan lower bound (Theorem 2.1) -/

section LifespanLowerBound

private lemma geometric_cauchy_and_tail {u : ℕ → ℝ} {C r : ℝ} (hC : 0 ≤ C) (hr0 : 0 ≤ r)
    (hr1 : r < 1) (hdiff : ∀ n : ℕ, |u (n + 1) - u n| ≤ C * r ^ n) :
    CauchySeq u ∧ ∀ n : ℕ, |limUnder atTop u - u n| ≤ (C / (1 - r)) * r ^ n := by
  have h1r : 0 < 1 - r := sub_pos.mpr hr1
  have hbound : ∀ n m : ℕ, n ≤ m → |u m - u n| ≤ (C / (1 - r)) * r ^ n := by
    intro n m hnm
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hnm
    have hpartial : |u (n + k) - u n| ≤ (C / (1 - r)) * (r ^ n - r ^ (n + k)) := by
      induction k with
      | zero =>
        simp only [add_zero, sub_self, abs_zero, mul_zero, le_rfl]
      | succ k ih =>
        have htri : |u (n + (k + 1)) - u n| ≤
            |u (n + k) - u n| + |u (n + k + 1) - u (n + k)| := by
          have heq : u (n + (k + 1)) - u n =
              (u (n + k) - u n) + (u (n + k + 1) - u (n + k)) := by
            rw [← add_assoc]; ring
          rw [heq]; exact abs_add_le _ _
        have hstep : |u (n + k + 1) - u (n + k)| ≤ C * r ^ (n + k) := hdiff (n + k)
        have hgeom_id : (C / (1 - r)) * (r ^ n - r ^ (n + k)) + C * r ^ (n + k) =
            (C / (1 - r)) * (r ^ n - r ^ (n + (k + 1))) := by
          have hpow : r ^ (n + (k + 1)) = r ^ (n + k) * r := by
            rw [← add_assoc, pow_succ]
          rw [hpow]
          field_simp [h1r.ne']
          ring
        exact htri.trans ((add_le_add (ih (Nat.le_add_right n k)) hstep).trans_eq hgeom_id)
    exact hpartial.trans (mul_le_mul_of_nonneg_left
      (sub_le_self _ (pow_nonneg hr0 _)) (div_nonneg hC h1r.le))
  have hcauchy : CauchySeq u := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have ht : Tendsto (fun n : ℕ ↦ (C / (1 - r)) * r ^ n) atTop (𝓝 0) := by
      simpa using tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1)
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp ht) ε hε
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    rw [Real.dist_eq]
    have hN' : (C / (1 - r)) * r ^ N < ε := by
      have h := hN N le_rfl
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h
      exact h
    rcases le_total m n with hmn | hnm
    · rw [abs_sub_comm]
      have h1 := (hbound m n hmn).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one hr0 hr1.le hm) (by positivity))
      exact h1.trans_lt hN'
    · have h1 := (hbound n m hnm).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one hr0 hr1.le hn) (by positivity))
      exact h1.trans_lt hN'
  refine ⟨hcauchy, fun n ↦ ?_⟩
  have hlim : Tendsto u atTop (𝓝 (limUnder atTop u)) := hcauchy.tendsto_limUnder
  have hdist : Tendsto (fun m : ℕ ↦ |u m - u n|) atTop (𝓝 |limUnder atTop u - u n|) :=
    (continuous_abs.tendsto _).comp (hlim.sub tendsto_const_nhds)
  refine le_of_tendsto hdist ?_
  filter_upwards [Filter.eventually_ge_atTop n] with m hnm
  exact hbound n m hnm

private lemma exists_picard_fixed_point {f g : ℝ → ℝ} {p ε T R : ℝ}
    (hp : 1 < p) (hT : 0 < T) (hR : 1 ≤ R) (hε : 0 < ε)
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 1 g)
    (hf_supp : tsupport f ⊆ {z : ℝ | |z| ≤ R}) (hg_supp : tsupport g ⊆ {z : ℝ | |z| ≤ R})
    (hM : 0 < initialDataNorm f g)
    (hsmall : 2 ^ (p + 2) * p * (2 * initialDataNorm f g) ^ (p - 1) * ε ^ (p - 1) * (T + R) ≤ 1) :
    ∃ w vt : ℝ → ℝ → ℝ,
      ContinuousOn (Function.uncurry w) (slab T) ∧
      ContinuousOn (Function.uncurry vt) (slab T) ∧
      (∀ x : ℝ, ∀ t ∈ Set.Icc 0 T,
        HasDerivWithinAt (fun s ↦ w x s) (vt x t) (Set.Icc 0 T) t) ∧
      (∀ x : ℝ, ∀ t ∈ Set.Icc 0 T,
        w x t = ε * freeWaveX f g x t + duhamelConjDerivOp (fun y s ↦ |w y s| ^ p) x t) ∧
      (∀ y : ℝ, ∀ t ∈ Set.Icc 0 T, t + R < |y| → w y t = 0) := by
  set M := initialDataNorm f g
  have h2Me_pos : 0 < 2 * M * ε := by positivity
  obtain ⟨K₁, hK₁_nn, hvt_diff⟩ := picard_vt_diff hp hT hR hε hf hg hf_supp hg_supp hM hsmall
  set α : ℝ := min (p - 1) 1
  have hα_pos : 0 < α := lt_min (sub_pos.mpr hp) one_pos
  set r : ℝ := (1 / 2 : ℝ) ^ α
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r < 1 :=
    Real.rpow_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) hα_pos
  obtain ⟨w, hw_def⟩ : ∃ w : ℝ → ℝ → ℝ,
      w = fun x t ↦ limUnder atTop fun n ↦ picardW f g p ε n x t := ⟨_, rfl⟩
  obtain ⟨vt, hvt_def⟩ : ∃ vt : ℝ → ℝ → ℝ,
      vt = fun x t ↦ limUnder atTop fun n ↦ picardVt f g p ε n x t := ⟨_, rfl⟩
  have hw_tail : ∀ x : ℝ, ∀ t ∈ Set.Icc 0 T, ∀ n : ℕ,
      |w x t - picardW f g p ε n x t| ≤ (2 * M * ε / (1 - (1 / 2 : ℝ))) * (1 / 2 : ℝ) ^ n := by
    intro x t ht n
    rw [hw_def]
    exact (geometric_cauchy_and_tail h2Me_pos.le (by norm_num) (by norm_num)
      (fun k ↦ picard_w_diff hp hT hR hε hf hg hf_supp hg_supp hM hsmall k x t ht)).2 n
  have hvt_tail : ∀ x : ℝ, ∀ t ∈ Set.Icc 0 T, ∀ n : ℕ,
      |vt x t - picardVt f g p ε n x t| ≤ (K₁ / (1 - r)) * r ^ n := by
    intro x t ht n
    rw [hvt_def]
    exact (geometric_cauchy_and_tail hK₁_nn hr0 hr1 (fun k ↦ hvt_diff k x t ht)).2 n
  have hw_unif : TendstoUniformlyOn (fun n (q : ℝ × ℝ) ↦ picardW f g p ε n q.1 q.2)
      (Function.uncurry w) atTop (slab T) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro δ hδ
    have ht : Tendsto (fun n : ℕ ↦ (2 * M * ε / (1 - (1 / 2 : ℝ))) * (1 / 2 : ℝ) ^ n)
        atTop (𝓝 0) := by
      simpa using tendsto_const_nhds.mul
        (tendsto_pow_atTop_nhds_zero_of_lt_one
          (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1))
    filter_upwards [(tendsto_order.mp ht).2 δ hδ] with n hn q hq
    rw [Real.dist_eq]
    exact (hw_tail q.1 q.2 (mem_slab.mp hq) n).trans_lt hn
  have hvt_unif : TendstoUniformlyOn (fun n (q : ℝ × ℝ) ↦ picardVt f g p ε n q.1 q.2)
      (Function.uncurry vt) atTop (slab T) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro δ hδ
    have ht : Tendsto (fun n : ℕ ↦ (K₁ / (1 - r)) * r ^ n) atTop (𝓝 0) := by
      simpa using tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1)
    filter_upwards [(tendsto_order.mp ht).2 δ hδ] with n hn q hq
    rw [Real.dist_eq]
    exact (hvt_tail q.1 q.2 (mem_slab.mp hq) n).trans_lt hn
  have hw_at : ∀ x : ℝ, ∀ t ∈ Set.Icc 0 T,
      Tendsto (fun n ↦ picardW f g p ε n x t) atTop (𝓝 (w x t)) := fun x t ht ↦ by
    simpa only [Function.uncurry] using hw_unif.tendsto_at (x := (x, t)) (mem_slab.mpr ht)
  have hw_cont : ContinuousOn (Function.uncurry w) (slab T) :=
    hw_unif.continuousOn
      (show ∃ᶠ n in atTop, ContinuousOn (fun q ↦ picardW f g p ε n q.1 q.2) (slab T) from
        (Eventually.of_forall fun n ↦
          (picard_reg (f := f) (g := g) (p := p) (ε := ε) (T := T)
            hp hT hf hg n).1.continuousOn).frequently)
  have hvt_cont : ContinuousOn (Function.uncurry vt) (slab T) :=
    hvt_unif.continuousOn
      (show ∃ᶠ n in atTop, ContinuousOn (fun q ↦ picardVt f g p ε n q.1 q.2) (slab T) from
        (Eventually.of_forall fun n ↦
          (picard_reg (f := f) (g := g) (p := p) (ε := ε) (T := T) hp hT hf hg n).2.1).frequently)
  have hw_dt : ∀ x : ℝ, ∀ t ∈ Set.Icc 0 T,
      HasDerivWithinAt (fun s ↦ w x s) (vt x t) (Set.Icc 0 T) t := by
    intro x t ht
    have hslice_w : TendstoUniformlyOn (fun n s ↦ picardW f g p ε n x s) (fun s ↦ w x s)
        atTop (Set.Icc 0 T) := by
      rw [Metric.tendstoUniformlyOn_iff] at hw_unif ⊢
      intro δ hδ
      filter_upwards [hw_unif δ hδ] with n hn s hs
      exact hn (x, s) (mem_slab.mpr hs)
    have hslice_vt : TendstoUniformlyOn (fun n s ↦ picardVt f g p ε n x s) (fun s ↦ vt x s)
        atTop (Set.Icc 0 T) := by
      rw [Metric.tendstoUniformlyOn_iff] at hvt_unif ⊢
      intro δ hδ
      filter_upwards [hvt_unif δ hδ] with n hn s hs
      exact hn (x, s) (mem_slab.mpr hs)
    have hopen_deriv : ∀ s ∈ Set.Ioo 0 T, HasDerivAt (fun r ↦ w x r) (vt x s) s := by
      intro s hs
      refine hasDerivAt_of_tendstoUniformlyOn isOpen_Ioo
        (hslice_vt.mono Ioo_subset_Icc_self)
        (Eventually.of_forall fun n r hr ↦
          ((picard_reg (f := f) (g := g) (p := p) (ε := ε) (T := T) hp hT hf hg n).2.2.1 x r
            (Ioo_subset_Icc_self hr)).hasDerivAt (Icc_mem_nhds hr.1 hr.2))
        (fun r hr ↦ hslice_w.tendsto_at (Ioo_subset_Icc_self hr)) hs
    have hcont_w_s : ContinuousOn (fun s ↦ w x s) (Set.Icc 0 T) :=
      hw_cont.comp (continuousOn_const.prodMk continuousOn_id) fun _ hs ↦ mem_slab.mpr hs
    have hcont_vt_s : ContinuousOn (fun s ↦ vt x s) (Set.Icc 0 T) :=
      hvt_cont.comp (continuousOn_const.prodMk continuousOn_id) fun _ hs ↦ mem_slab.mpr hs
    have hprim_of : ∀ s ∈ Set.Icc 0 T,
        HasDerivWithinAt (fun q ↦ w x 0 + ∫ r in (0 : ℝ)..q, vt x r) (vt x s)
          (Set.Icc 0 T) s := by
      intro s hs
      have hleib := intervalIntegral.hasDerivWithinAt_integral_upper_of_continuousOn
        (F := fun r _ ↦ vt x r) (Ft := fun _ _ ↦ 0)
        (hcont_vt_s.comp continuousOn_fst fun _ h ↦ h.1) continuousOn_const
        (fun _ _ _ _ ↦ hasDerivWithinAt_const _ _ _) ⟨le_rfl, hT.le⟩ hs
        eventually_mem_nhdsWithin (hasDerivWithinAt_id s (Set.Icc 0 T))
      have h1 : HasDerivWithinAt (fun q ↦ ∫ r in (0 : ℝ)..q, vt x r) (vt x s)
          (Set.Icc 0 T) s := by
        simpa using hleib
      exact h1.const_add (w x 0)
    have hftc : ∀ s ∈ Set.Icc 0 T, w x s = w x 0 + ∫ r in (0 : ℝ)..s, vt x r := by
      let φ : ℝ → ℝ := fun q ↦ w x q - (w x 0 + ∫ r in (0 : ℝ)..q, vt x r)
      have hφ_deriv : ∀ q ∈ Set.Ioo 0 T, HasDerivWithinAt φ 0 (Set.Ioo 0 T) q := by
        intro q hq
        have hd1 : HasDerivWithinAt (fun z ↦ w x z) (vt x q) (Set.Ioo 0 T) q :=
          (hopen_deriv q hq).hasDerivWithinAt
        have hd2 : HasDerivWithinAt (fun z ↦ w x 0 + ∫ r in (0 : ℝ)..z, vt x r) (vt x q)
            (Set.Ioo 0 T) q :=
          (hprim_of q (Ioo_subset_Icc_self hq)).mono Ioo_subset_Icc_self
        exact (hd1.sub hd2).congr_deriv (sub_self _)
      have hφ_cont : ContinuousOn φ (Set.Icc 0 T) :=
        hcont_w_s.sub fun q hq ↦ (hprim_of q hq).continuousWithinAt
      have hmono : MonotoneOn φ (Set.Icc 0 T) :=
        monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 T) hφ_cont
          (by rwa [interior_Icc]) (fun _ _ ↦ le_rfl)
      have hanti : AntitoneOn φ (Set.Icc 0 T) :=
        antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 T) hφ_cont
          (by rwa [interior_Icc]) (fun _ _ ↦ le_rfl)
      intro s hs
      have hle1 := hmono ⟨le_rfl, hT.le⟩ hs hs.1
      have hle2 := hanti ⟨le_rfl, hT.le⟩ hs hs.1
      have hφ0 : φ 0 = 0 := by dsimp [φ]; simp
      have hφs : φ s = 0 := le_antisymm (hle2.trans_eq hφ0) (hφ0.symm.trans_le hle1)
      dsimp [φ] at hφs
      linarith
    exact (hprim_of t ht).congr hftc (hftc t ht)
  have hw_eq : ∀ x : ℝ, ∀ t ∈ Set.Icc 0 T,
      w x t = ε * freeWaveX f g x t + duhamelConjDerivOp (fun y s ↦ |w y s| ^ p) x t := by
    intro x t ht
    have hlim_lhs : Tendsto (fun n ↦ picardW f g p ε (n + 1) x t) atTop (𝓝 (w x t)) :=
      (hw_at x t ht).comp (tendsto_add_atTop_nat 1)
    have hlim_rhs : Tendsto
        (fun n ↦ ε * freeWaveX f g x t +
          duhamelConjDerivOp (fun y s ↦ |picardW f g p ε n y s| ^ p) x t) atTop
        (𝓝 (ε * freeWaveX f g x t + duhamelConjDerivOp (fun y s ↦ |w y s| ^ p) x t)) := by
      refine tendsto_const_nhds.add ?_
      rw [duhamelConjDerivOp_apply]
      refine tendsto_const_nhds.mul ?_
      have hu : TendstoUniformlyOn
          (fun n s ↦ |picardW f g p ε n (x + t - s) s| ^ p - |picardW f g p ε n (x - t + s) s| ^ p)
          (fun s ↦ |w (x + t - s) s| ^ p - |w (x - t + s) s| ^ p)
          atTop (uIcc 0 t) := by
        rw [uIcc_of_le ht.1, Metric.tendstoUniformlyOn_iff]
        intro δ hδ
        have h_lim : Tendsto
            (fun n ↦ 2 * (2 ^ (p - 1) * p * (2 * (2 * M * ε) ^ (p - 1)) *
              ((2 * M * ε / (1 - (1 / 2 : ℝ))) * (1 / 2 : ℝ) ^ n))) atTop (𝓝 0) := by
          have h0 := tendsto_const_nhds
            (x := 2 * (2 ^ (p - 1) * p * (2 * (2 * M * ε) ^ (p - 1)) *
              (2 * M * ε / (1 - (1 / 2 : ℝ))))).mul
            (tendsto_pow_atTop_nhds_zero_of_lt_one
              (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1))
          rw [mul_zero] at h0
          refine h0.congr fun n ↦ ?_
          ring
        filter_upwards [(tendsto_order.mp h_lim).2 δ hδ] with n hn s hs
        have hsT : s ∈ Set.Icc 0 T := ⟨hs.1, hs.2.trans ht.2⟩
        have hw_bdd : ∀ y : ℝ, |w y s| ≤ 2 * M * ε := fun y ↦ by
          have ht_y : Tendsto (fun m ↦ |picardW f g p ε m y s|) atTop (𝓝 |w y s|) :=
            (continuous_abs.tendsto _).comp (hw_at y s hsT)
          exact le_of_tendsto' ht_y fun m ↦
            (picard_bounds hp hT hR hε hf hg hf_supp hg_supp hM hsmall m).1 y s hsT
        have h_est (y : ℝ) : |(|picardW f g p ε n y s| ^ p - |w y s| ^ p)| ≤
            2 ^ (p - 1) * p * (2 * (2 * M * ε) ^ (p - 1)) *
              ((2 * M * ε / (1 - (1 / 2 : ℝ))) * (1 / 2 : ℝ) ^ n) := by
          have hlip := abs_rpow_sub_abs_rpow_le hp (picardW f g p ε n y s) (w y s)
          have ha : |picardW f g p ε n y s| ^ (p - 1) ≤ (2 * M * ε) ^ (p - 1) :=
            Real.rpow_le_rpow (abs_nonneg _)
              ((picard_bounds hp hT hR hε hf hg hf_supp hg_supp hM hsmall n).1 y s hsT)
              (sub_nonneg.mpr hp.le)
          have hb : |w y s| ^ (p - 1) ≤ (2 * M * ε) ^ (p - 1) :=
            Real.rpow_le_rpow (abs_nonneg _) (hw_bdd y) (sub_nonneg.mpr hp.le)
          have hdiff_w : |picardW f g p ε n y s - w y s| ≤
              (2 * M * ε / (1 - (1 / 2 : ℝ))) * (1 / 2 : ℝ) ^ n := by
            rw [abs_sub_comm]; exact hw_tail y s hsT n
          exact hlip.trans (mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
            hdiff_w (abs_nonneg _) (by positivity))
        rw [Real.dist_eq, abs_sub_comm]
        have hsub :
            (|picardW f g p ε n (x + t - s) s| ^ p - |picardW f g p ε n (x - t + s) s| ^ p) -
              (|w (x + t - s) s| ^ p - |w (x - t + s) s| ^ p) =
            (|picardW f g p ε n (x + t - s) s| ^ p - |w (x + t - s) s| ^ p) -
              (|picardW f g p ε n (x - t + s) s| ^ p - |w (x - t + s) s| ^ p) := by ring
        rw [hsub]
        have htri := abs_sub (|picardW f g p ε n (x + t - s) s| ^ p - |w (x + t - s) s| ^ p)
          (|picardW f g p ε n (x - t + s) s| ^ p - |w (x - t + s) s| ^ p)
        linarith [h_est (x + t - s), h_est (x - t + s)]
      refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
        (fun _ ↦ 2 * (2 * M * ε) ^ p) ?_ ?_ intervalIntegrable_const ?_
      · refine Eventually.of_forall fun n ↦ ?_
        have hn_c1 := (picard_reg (ε := ε) hp hT hf hg n).1.continuousOn
        have hcont_s : ContinuousOn
            (fun s ↦ |picardW f g p ε n (x + t - s) s| ^ p -
              |picardW f g p ε n (x - t + s) s| ^ p) (uIoc 0 t) := by
          rw [uIoc_of_le ht.1]
          have hp0 : 0 ≤ p := zero_le_one.trans hp.le
          have hc1 : ContinuousOn (fun s ↦ |picardW f g p ε n (x + t - s) s| ^ p) (Set.Ioc 0 t) :=
            (Real.continuous_rpow_const hp0).comp_continuousOn
              (continuous_abs.comp_continuousOn (hn_c1.comp
                ((continuous_const.sub continuous_id).prodMk continuous_id).continuousOn
                fun s hs ↦ mem_slab.mpr ⟨hs.1.le, hs.2.trans ht.2⟩))
          have hc2 : ContinuousOn (fun s ↦ |picardW f g p ε n (x - t + s) s| ^ p) (Set.Ioc 0 t) :=
            (Real.continuous_rpow_const hp0).comp_continuousOn
              (continuous_abs.comp_continuousOn (hn_c1.comp
                ((continuous_const.add continuous_id).prodMk continuous_id).continuousOn
                fun s hs ↦ mem_slab.mpr ⟨hs.1.le, hs.2.trans ht.2⟩))
          exact hc1.sub hc2
        exact hcont_s.aestronglyMeasurable measurableSet_Ioc
      · refine Eventually.of_forall fun n ↦ ?_
        filter_upwards with s hs
        rw [uIoc_of_le ht.1] at hs
        have hsT : s ∈ Set.Icc 0 T := ⟨hs.1.le, hs.2.trans ht.2⟩
        have hb1 := (picard_bounds hp hT hR hε hf hg hf_supp hg_supp hM hsmall n).1
          (x + t - s) s hsT
        have hb2 := (picard_bounds hp hT hR hε hf hg hf_supp hg_supp hM hsmall n).1
          (x - t + s) s hsT
        rw [Real.norm_eq_abs]
        have hp0 : 0 ≤ p := zero_le_one.trans hp.le
        have h1 : |(|picardW f g p ε n (x + t - s) s| ^ p)| ≤ (2 * M * ε) ^ p := by
          rw [abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) p)]
          exact Real.rpow_le_rpow (abs_nonneg _) hb1 hp0
        have h2 : |(|picardW f g p ε n (x - t + s) s| ^ p)| ≤ (2 * M * ε) ^ p := by
          rw [abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) p)]
          exact Real.rpow_le_rpow (abs_nonneg _) hb2 hp0
        have hsum : (2 * M * ε) ^ p + (2 * M * ε) ^ p = 2 * (2 * M * ε) ^ p := by ring
        exact (abs_sub _ _).trans ((add_le_add h1 h2).trans_eq hsum)
      · filter_upwards with s hs
        exact hu.tendsto_at (uIoc_subset_uIcc hs)
    exact tendsto_nhds_unique hlim_lhs hlim_rhs
  have hw_supp : ∀ y : ℝ, ∀ t ∈ Set.Icc 0 T, t + R < |y| → w y t = 0 := by
    intro y t ht hy
    have hlim : Tendsto (fun n ↦ picardW f g p ε n y t) atTop (𝓝 (w y t)) := hw_at y t ht
    have hzero : (fun n ↦ picardW f g p ε n y t) = fun _ ↦ (0 : ℝ) :=
      funext fun n ↦ picard_cone hp hf_supp hg_supp n y t ht hy
    rw [hzero] at hlim
    exact tendsto_nhds_unique hlim tendsto_const_nhds
  exact ⟨w, vt, hw_cont, hvt_cont, hw_dt, hw_eq, hw_supp⟩

/-- Existence of a classical solution under the smallness condition
$2^{p + 2} p (2 M)^{p - 1} \varepsilon^{p - 1} (T + R) \le 1$ (`M > 0`). -/
theorem exists_classicalSolution_of_smallness {f g : ℝ → ℝ} {p ε T R : ℝ}
    (hp : 1 < p) (hT : 0 < T) (hR : 1 ≤ R) (hε : 0 < ε)
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 1 g)
    (hf_supp : tsupport f ⊆ {z : ℝ | |z| ≤ R}) (hg_supp : tsupport g ⊆ {z : ℝ | |z| ≤ R})
    (hM : 0 < initialDataNorm f g)
    (hsmall : 2 ^ (p + 2) * p * (2 * initialDataNorm f g) ^ (p - 1) * ε ^ (p - 1) * (T + R) ≤ 1) :
    ∃ u : ℝ → ℝ → ℝ, IsClassicalSolution f g p ε T u := by
  have hR0 : 0 ≤ R := zero_le_one.trans hR
  obtain ⟨w, vt, hw_cont, hvt_cont, hw_dt, hw_eq, hw_supp⟩ :=
    exists_picard_fixed_point hp hT hR hε hf hg hf_supp hg_supp hM hsmall
  have hw_c1 : ContDiffOn ℝ 1 (Function.uncurry w) (slab T) := by
    let nl : ℝ → ℝ → ℝ := fun y s ↦ |w y s| ^ p
    let dnl : ℝ → ℝ → ℝ := fun y s ↦ p * |w y s| ^ (p - 2) * w y s * vt y s
    have hnl_cont : ContinuousOn (Function.uncurry nl) (slab T) :=
      (Real.continuous_rpow_const (zero_le_one.trans hp.le)).comp_continuousOn
        (continuous_abs.comp_continuousOn hw_cont)
    have hdnl_cont : ContinuousOn (Function.uncurry dnl) (slab T) :=
      ((continuous_mul_abs_rpow_sub_two hp).comp_continuousOn hw_cont).mul hvt_cont
    have hnl_dt : ∀ y : ℝ, ∀ s ∈ Set.Icc 0 T,
        HasDerivWithinAt (fun r ↦ nl y r) (dnl y s) (Set.Icc 0 T) s := fun y s hs ↦
      (hasDerivAt_abs_rpow hp (w y s)).comp_hasDerivWithinAt s (hw_dt y s hs)
    let wx : ℝ → ℝ → ℝ := fun x t ↦
      ε * freeWaveXX f g x t +
        ((1 / 2 : ℝ) * (nl (x + t) 0 + nl (x - t) 0) - nl x t + duhamelDerivOp dnl x t)
    have hwx_cont : ContinuousOn (Function.uncurry wx) (slab T) := by
      have hf2 : Continuous (deriv (deriv f)) :=
        ((contDiff_succ_iff_deriv (n := 0)).mp
          ((contDiff_succ_iff_deriv (n := 1)).mp hf).2.2).2.2.continuous
      have hg1 : Continuous (deriv g) := ((contDiff_succ_iff_deriv (n := 0)).mp hg).2.2.continuous
      have h0_xx : Continuous (Function.uncurry (freeWaveXX f g)) := by
        change Continuous fun q : ℝ × ℝ ↦ (1 / 2 : ℝ) *
          (deriv (deriv f) (q.1 + q.2) + deriv (deriv f) (q.1 - q.2) +
            deriv g (q.1 + q.2) - deriv g (q.1 - q.2))
        exact continuous_const.mul
          ((((hf2.comp (continuous_fst.add continuous_snd)).add
            (hf2.comp (continuous_fst.sub continuous_snd))).add
            (hg1.comp (continuous_fst.add continuous_snd))).sub
            (hg1.comp (continuous_fst.sub continuous_snd)))
      have htr1 : ContinuousOn (fun q : ℝ × ℝ ↦ nl (q.1 + q.2) 0) (slab T) :=
        hnl_cont.comp ((continuous_fst.add continuous_snd).prodMk continuous_const).continuousOn
          fun _ _ ↦ mem_slab.mpr ⟨le_rfl, hT.le⟩
      have htr2 : ContinuousOn (fun q : ℝ × ℝ ↦ nl (q.1 - q.2) 0) (slab T) :=
        hnl_cont.comp ((continuous_fst.sub continuous_snd).prodMk continuous_const).continuousOn
          fun _ _ ↦ mem_slab.mpr ⟨le_rfl, hT.le⟩
      exact (continuousOn_const.mul h0_xx.continuousOn).add
        (((continuousOn_const.mul (htr1.add htr2)).sub hnl_cont).add
          (continuousOn_duhamelDerivOp hdnl_cont))
    have hw_dx : ∀ x : ℝ, ∀ t ∈ Set.Icc 0 T, HasDerivAt (fun y ↦ w y t) (wx x t) x := by
      intro x t ht
      have h0 := (hasDerivAt_freeWaveX_space hf hg x t).const_mul ε
      have hL := hasDerivAt_duhamelConjDerivOp_space_of_time_deriv hT hnl_cont hdnl_cont hnl_dt ht
        (x := x)
      have heq : (fun y ↦ w y t) = fun y ↦ ε * freeWaveX f g y t + duhamelConjDerivOp nl y t :=
        funext fun y ↦ hw_eq y t ht
      rw [heq]
      exact h0.add hL
    exact contDiffOn_one_slab_of_partials hT hwx_cont hvt_cont hw_dx hw_dt
  exact ⟨fun x t ↦ ∫ y in (-(t + R))..x, w y t,
    isClassicalSolution_of_duhamelConj_eq hp hT hR0 hf hg hf_supp hg_supp hw_c1 hw_supp hw_eq⟩

/-- **Theorem 2.1 (`\label{thm:lower-bound}`, eq. 2.14)**: for $p > 1$, $R \ge 1$, and
$(f, g) \in C^2(\mathbb{R}) \times C^1(\mathbb{R})$ supported in $[-R, R]$, there exist
$\varepsilon_1 > 0$ and $C_1 > 0$ (independent of $\varepsilon$) such that for every
$0 < \varepsilon \le \varepsilon_1$ and every $0 < T \le C_1 \varepsilon^{-(p - 1)}$, there exists
a classical solution $u \in C^2(\mathbb{R} \times [0, T])$ of $u_{tt} - u_{xx} = |u_x|^p$ with
initial data $(\varepsilon f, \varepsilon g)$. -/
theorem exists_classicalSolution_lower_bound {f g : ℝ → ℝ} {p R : ℝ}
    (hp : 1 < p) (hR : 1 ≤ R) (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 1 g)
    (hf_supp : tsupport f ⊆ {z : ℝ | |z| ≤ R}) (hg_supp : tsupport g ⊆ {z : ℝ | |z| ≤ R}) :
    ∃ ε₁ > 0, ∃ C₁ > 0, ∀ ε : ℝ, 0 < ε → ε ≤ ε₁ → ∀ T : ℝ, 0 < T →
      T ≤ C₁ * ε ^ (-(p - 1)) → ∃ u : ℝ → ℝ → ℝ, IsClassicalSolution f g p ε T u := by
  have hR0 : 0 ≤ R := zero_le_one.trans hR
  have hR_pos : 0 < R := zero_lt_one.trans_le hR
  have hpm1_pos : 0 < p - 1 := sub_pos.mpr hp
  rcases (initialDataNorm_nonneg f g).eq_or_lt with hM0 | hM_pos
  · refine ⟨1, one_pos, 1, one_pos, fun ε _ _ T _ _ ↦ ⟨fun _ _ ↦ 0, ?_⟩⟩
    have hf0 : ∀ x : ℝ, f x = 0 := by
      intro x
      have h1 : |f x| ≤ initialDataNorm f g := by
        rw [initialDataNorm_def]
        have hle := abs_le_sSup_range_of_support hR0 hf.continuous hf_supp x
        have hnn1 : 0 ≤ sSup (Set.range fun z ↦ |deriv f z|) := by
          by_cases hb : BddAbove (Set.range fun z ↦ |deriv f z|)
          · exact (abs_nonneg _).trans (le_csSup hb ⟨0, rfl⟩)
          · rw [Real.sSup_of_not_bddAbove hb]
        have hnn2 : 0 ≤ sSup (Set.range fun z ↦ |deriv (deriv f) z|) := by
          by_cases hb : BddAbove (Set.range fun z ↦ |deriv (deriv f) z|)
          · exact (abs_nonneg _).trans (le_csSup hb ⟨0, rfl⟩)
          · rw [Real.sSup_of_not_bddAbove hb]
        have hnn3 : 0 ≤ sSup (Set.range fun z ↦ |g z|) := by
          by_cases hb : BddAbove (Set.range fun z ↦ |g z|)
          · exact (abs_nonneg _).trans (le_csSup hb ⟨0, rfl⟩)
          · rw [Real.sSup_of_not_bddAbove hb]
        have hnn4 : 0 ≤ sSup (Set.range fun z ↦ |deriv g z|) := by
          by_cases hb : BddAbove (Set.range fun z ↦ |deriv g z|)
          · exact (abs_nonneg _).trans (le_csSup hb ⟨0, rfl⟩)
          · rw [Real.sSup_of_not_bddAbove hb]
        linarith
      rw [← hM0] at h1
      exact abs_nonpos_iff.mp h1
    have hg0 : ∀ x : ℝ, g x = 0 := by
      intro x
      have h1 : |g x| ≤ initialDataNorm f g := by
        rw [initialDataNorm_def]
        have hle := abs_le_sSup_range_of_support hR0 hg.continuous hg_supp x
        have hnn0 : 0 ≤ sSup (Set.range fun z ↦ |f z|) := by
          by_cases hb : BddAbove (Set.range fun z ↦ |f z|)
          · exact (abs_nonneg _).trans (le_csSup hb ⟨0, rfl⟩)
          · rw [Real.sSup_of_not_bddAbove hb]
        have hnn1 : 0 ≤ sSup (Set.range fun z ↦ |deriv f z|) := by
          by_cases hb : BddAbove (Set.range fun z ↦ |deriv f z|)
          · exact (abs_nonneg _).trans (le_csSup hb ⟨0, rfl⟩)
          · rw [Real.sSup_of_not_bddAbove hb]
        have hnn2 : 0 ≤ sSup (Set.range fun z ↦ |deriv (deriv f) z|) := by
          by_cases hb : BddAbove (Set.range fun z ↦ |deriv (deriv f) z|)
          · exact (abs_nonneg _).trans (le_csSup hb ⟨0, rfl⟩)
          · rw [Real.sSup_of_not_bddAbove hb]
        have hnn4 : 0 ≤ sSup (Set.range fun z ↦ |deriv g z|) := by
          by_cases hb : BddAbove (Set.range fun z ↦ |deriv g z|)
          · exact (abs_nonneg _).trans (le_csSup hb ⟨0, rfl⟩)
          · rw [Real.sSup_of_not_bddAbove hb]
        linarith
      rw [← hM0] at h1
      exact abs_nonpos_iff.mp h1
    refine ⟨contDiffOn_const, fun x t _ ↦ ?_, fun x ↦ by simp [hf0 x], fun x ↦ by simp [hg0 x]⟩
    simp [Real.zero_rpow (zero_lt_one.trans hp).ne']
  · set M := initialDataNorm f g
    let C₁ : ℝ := 1 / (2 ^ (p + 3) * p * (2 * M) ^ (p - 1))
    have hC₁_pos : 0 < C₁ := by dsimp [C₁]; positivity
    let ε₁ : ℝ := (C₁ / R) ^ (1 / (p - 1))
    have hε₁_pos : 0 < ε₁ := Real.rpow_pos_of_pos (div_pos hC₁_pos hR_pos) _
    refine ⟨ε₁, hε₁_pos, C₁, hC₁_pos, fun ε hε hε_le T hT hT_le ↦ ?_⟩
    have hε_pow : ε ^ (p - 1) ≤ C₁ / R := by
      calc ε ^ (p - 1) ≤ ε₁ ^ (p - 1) := Real.rpow_le_rpow hε.le hε_le hpm1_pos.le
        _ = C₁ / R := by
            dsimp [ε₁]
            rw [← Real.rpow_mul (div_pos hC₁_pos hR_pos).le, one_div_mul_cancel hpm1_pos.ne',
              Real.rpow_one]
    have hR_le : R ≤ C₁ * ε ^ (-(p - 1)) := by
      have h1 : R * ε ^ (p - 1) ≤ C₁ := (le_div_iff₀' hR_pos).mp hε_pow
      rw [Real.rpow_neg hε.le, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos hε _)]
      exact h1
    have hTR_le : T + R ≤ 2 * C₁ * ε ^ (-(p - 1)) := by linarith
    have h2p3 : (2 : ℝ) ^ (p + 3) = 2 * (2 : ℝ) ^ (p + 2) := by
      rw [show p + 3 = (p + 2) + 1 by ring, Real.rpow_add_one two_pos.ne']
      ring
    have hsmall : 2 ^ (p + 2) * p * (2 * M) ^ (p - 1) * ε ^ (p - 1) * (T + R) ≤ 1 := by
      have hnn : 0 ≤ 2 ^ (p + 2) * p * (2 * M) ^ (p - 1) * ε ^ (p - 1) := by positivity
      calc 2 ^ (p + 2) * p * (2 * M) ^ (p - 1) * ε ^ (p - 1) * (T + R)
          ≤ 2 ^ (p + 2) * p * (2 * M) ^ (p - 1) * ε ^ (p - 1) * (2 * C₁ * ε ^ (-(p - 1))) :=
            mul_le_mul_of_nonneg_left hTR_le hnn
        _ = (2 * 2 ^ (p + 2) * p * (2 * M) ^ (p - 1) * C₁) *
              (ε ^ (p - 1) * ε ^ (-(p - 1))) := by ring
        _ = 1 := by
            have hcancel : ε ^ (p - 1) * ε ^ (-(p - 1)) = 1 := by
              rw [← Real.rpow_add hε, add_neg_cancel, Real.rpow_zero]
            have hden_ne : 2 ^ (p + 3) * p * (2 * M) ^ (p - 1) ≠ 0 := by positivity
            rw [hcancel, mul_one]
            dsimp [C₁]
            rw [← h2p3]
            field_simp [hden_ne]
    exact exists_classicalSolution_of_smallness hp hT hR hε hf hg hf_supp hg_supp hM_pos hsmall

end LifespanLowerBound

end Papers.arxiv_2306_07070
