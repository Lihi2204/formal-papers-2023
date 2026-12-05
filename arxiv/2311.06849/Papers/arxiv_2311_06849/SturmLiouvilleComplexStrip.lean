module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: P. Constantinou, C. Xenophontos, "Analytic
   regularity for a singularly perturbed fourth order reaction-diffusion boundary value
   problem", arXiv:2311.06849, https://arxiv.org/abs/2311.06849. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2311_06849.SturmLiouvilleBounds

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Complex Strip Domains, Taylor Extensions, and Linear ODE Continuation

This module develops the complex-analytic infrastructure on strip neighborhoods around $[0, 1]$
needed for uniform Cauchy derivative estimates of the outer asymptotic expansion $\{U_j\}$:

- Section 1 defines the nearest-point projection `projI`, the open convex strip neighborhood
  `stripDomain r`, and the strip distance function `stripDist r z`.
- Section 2 defines the real-to-complex Taylor analytic continuation `taylorStripExt g` for
  real-analytic functions on $[0, 1]$ and proves holomorphicity and uniform bounds on
  `stripDomain r`.
- Section 3 establishes a ray-integral differentiation lemma, a Picard-Lindelof holomorphic ODE
  solver on `stripDomain r`, Gronwall uniqueness along rays, and global continuation
  `exists_complex_sturmLiouville_ext` on `stripDomain R₀`.

## Source correspondence

- Supports Section 3.2 (`\label{thm:main0}`) complex-strip analytic continuation for the
  iterated Sturm-Liouville system (`\label{eq:Uj}`).
-/

namespace Papers.arxiv_2311_06849

open scoped BigOperators ContDiff Interval NNReal Topology
open Filter MeasureTheory Metric Set

public section

/-! ### Section 1: Strip Neighborhood `stripDomain` -/

/-- Nearest-point projection of a complex number onto the real interval $[0, 1]$. -/
def projI (z : ℂ) : ℝ := min 1 (max 0 z.re)

/-- Definition lemma for `projI`. -/
theorem projI_def (z : ℂ) : projI z = min 1 (max 0 z.re) := by
  unfold projI; rfl

/-- The projection `projI z` always lies in $[0, 1]$. -/
theorem projI_mem_Icc (z : ℂ) : projI z ∈ Icc (0 : ℝ) 1 := by
  rw [projI_def]
  exact ⟨le_min zero_le_one (le_max_left 0 z.re), min_le_left 1 _⟩

/-- For $x \in [0, 1]$, `projI (x : ℂ) = x`. -/
theorem projI_of_mem_Icc {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : projI (x : ℂ) = x := by
  rw [projI_def, Complex.ofReal_re, max_eq_right hx.1, min_eq_right hx.2]

/-- Continuity of `projI`. -/
theorem continuous_projI : Continuous projI := by
  have h : projI = fun z : ℂ ↦ min 1 (max 0 z.re) := by
    ext z; exact projI_def z
  rw [h]
  exact continuous_const.min (continuous_const.max Complex.continuous_re)

/-- Variational inequality characterizing the projection `projI z` onto $[0, 1]$. -/
theorem sub_projI_mul_projI_sub_nonneg (z : ℂ) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    0 ≤ (z.re - projI z) * (projI z - x) := by
  rw [projI_def]
  rcases le_total z.re 0 with hz0 | hz0
  · rw [max_eq_left hz0, min_eq_right zero_le_one]
    exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hz0) (sub_nonpos.mpr hx.1)
  · rcases le_total z.re 1 with hz1 | hz1
    · rw [max_eq_right hz0, min_eq_right hz1, sub_self, zero_mul]
    · rw [max_eq_right hz0, min_eq_left hz1]
      exact mul_nonneg (sub_nonneg.mpr hz1) (sub_nonneg.mpr hx.2)

/-- `projI z` minimizes the distance from `z` to $[0, 1]$. -/
theorem norm_sub_projI_le (z : ℂ) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    ‖z - (projI z : ℂ)‖ ≤ ‖z - (x : ℂ)‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm]
  have h1 : Complex.normSq (z - (projI z : ℂ)) = (z.re - projI z) ^ 2 + z.im ^ 2 := by
    simp [Complex.normSq_apply]; ring
  have h2 : Complex.normSq (z - (x : ℂ)) = (z.re - x) ^ 2 + z.im ^ 2 := by
    simp [Complex.normSq_apply]; ring
  rw [h1, h2]
  have hvar := sub_projI_mul_projI_sub_nonneg z hx
  have hsq : (z.re - x) ^ 2 =
      (z.re - projI z) ^ 2 + 2 * ((z.re - projI z) * (projI z - x)) + (projI z - x) ^ 2 := by
    ring
  nlinarith [sq_nonneg (projI z - x)]

/-- `projI` is 1-Lipschitz with respect to the real part. -/
theorem abs_projI_sub_le (z w : ℂ) : |projI z - projI w| ≤ |z.re - w.re| := by
  have h1 := sub_projI_mul_projI_sub_nonneg z (projI_mem_Icc w)
  have h2 := sub_projI_mul_projI_sub_nonneg w (projI_mem_Icc z)
  have hsq : (projI z - projI w) ^ 2 ≤ (z.re - w.re) * (projI z - projI w) := by nlinarith
  have hsq2 : (projI z - projI w) ^ 2 ≤ |z.re - w.re| * |projI z - projI w| := by
    calc (projI z - projI w) ^ 2 ≤ (z.re - w.re) * (projI z - projI w) := hsq
      _ ≤ |(z.re - w.re) * (projI z - projI w)| := le_abs_self _
      _ = |z.re - w.re| * |projI z - projI w| := abs_mul _ _
  rcases eq_or_lt_of_le (abs_nonneg (projI z - projI w)) with h0 | hpos
  · rw [← h0]; exact abs_nonneg _
  · rw [← sq_abs] at hsq2; nlinarith

/-- `projI` is 1-Lipschitz on `ℂ`. -/
theorem abs_projI_sub_le_norm (z w : ℂ) : |projI z - projI w| ≤ ‖z - w‖ :=
  (abs_projI_sub_le z w).trans (by simpa [Complex.sub_re] using Complex.abs_re_le_norm (z - w))

/-- Norm bound `‖z‖ ≤ ‖z - projI z‖ + 1`. -/
theorem norm_le_norm_sub_projI_add_one (z : ℂ) : ‖z‖ ≤ ‖z - (projI z : ℂ)‖ + 1 := by
  have hmem := projI_mem_Icc z
  have hp : ‖(projI z : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hmem.1]; exact hmem.2
  calc ‖z‖ = ‖(z - (projI z : ℂ)) + (projI z : ℂ)‖ := by ring_nf
    _ ≤ ‖z - (projI z : ℂ)‖ + ‖(projI z : ℂ)‖ := norm_add_le _ _
    _ ≤ ‖z - (projI z : ℂ)‖ + 1 := by linarith

/-- Along the segment from `(projI z : ℂ)` to `z`, the projection remains `projI z`. -/
theorem projI_segment_eq (z : ℂ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    projI ((projI z : ℂ) + (t : ℂ) * (z - (projI z : ℂ))) = projI z := by
  have hre : ((projI z : ℂ) + (t : ℂ) * (z - (projI z : ℂ))).re =
      projI z + t * (z.re - projI z) := by simp
  rw [projI_def, hre]
  rcases le_total z.re 0 with hz0 | hz0
  · have hp0 : projI z = 0 := by rw [projI_def, max_eq_left hz0, min_eq_right zero_le_one]
    rw [hp0, zero_add, sub_zero, max_eq_left (mul_nonpos_of_nonneg_of_nonpos ht.1 hz0),
      min_eq_right zero_le_one]
  · rcases le_total z.re 1 with hz1 | hz1
    · have hpz : projI z = z.re := by rw [projI_def, max_eq_right hz0, min_eq_right hz1]
      rw [hpz, sub_self, mul_zero, add_zero, max_eq_right hz0, min_eq_right hz1]
    · have hp1 : projI z = 1 := by rw [projI_def, max_eq_right hz0, min_eq_left hz1]
      rw [hp1]
      have hge : 1 ≤ 1 + t * (z.re - 1) := by nlinarith [ht.1, hz1]
      rw [max_eq_right (zero_le_one.trans hge), min_eq_left hge]

/-- Open strip neighborhood of radius `r` around $[0, 1]$ in `ℂ`. -/
def stripDomain (r : ℝ) : Set ℂ :=
  {z : ℂ | ‖z - (projI z : ℂ)‖ < r}

/-- Membership characterization for `stripDomain`. -/
@[simp]
theorem mem_stripDomain_iff (r : ℝ) (z : ℂ) :
    z ∈ stripDomain r ↔ ‖z - (projI z : ℂ)‖ < r := Iff.rfl

/-- Monotonicity of `stripDomain` in the radius. -/
theorem stripDomain_mono {r R : ℝ} (hr : r ≤ R) : stripDomain r ⊆ stripDomain R :=
  fun _ hz ↦ lt_of_lt_of_le hz hr

/-- `stripDomain r` is open in `ℂ`. -/
theorem isOpen_stripDomain (r : ℝ) : IsOpen (stripDomain r) := by
  have hcont : Continuous (fun z : ℂ ↦ ‖z - (projI z : ℂ)‖) :=
    (continuous_id.sub (Complex.continuous_ofReal.comp continuous_projI)).norm
  have hset : stripDomain r = (fun z : ℂ ↦ ‖z - (projI z : ℂ)‖) ⁻¹' Iio r := by
    ext z; simp [mem_stripDomain_iff]
  rw [hset]
  exact isOpen_Iio.preimage hcont

/-- `stripDomain r` is convex over `ℝ`. -/
theorem convex_stripDomain (r : ℝ) : Convex ℝ (stripDomain r) := by
  intro z₁ hz₁ z₂ hz₂ a b ha hb hab
  rw [mem_stripDomain_iff] at hz₁ hz₂ ⊢
  set x : ℝ := a * projI z₁ + b * projI z₂
  have hx : x ∈ Icc (0 : ℝ) 1 := by
    have h1 := projI_mem_Icc z₁
    have h2 := projI_mem_Icc z₂
    exact ⟨by nlinarith [h1.1, h2.1], by nlinarith [h1.2, h2.2]⟩
  have hcomb : a • z₁ + b • z₂ - (x : ℂ) =
      (a : ℂ) * (z₁ - (projI z₁ : ℂ)) + (b : ℂ) * (z₂ - (projI z₂ : ℂ)) := by
    simp only [Complex.real_smul, x]; push_cast; ring
  calc ‖a • z₁ + b • z₂ - (projI (a • z₁ + b • z₂) : ℂ)‖
      ≤ ‖a • z₁ + b • z₂ - (x : ℂ)‖ := norm_sub_projI_le _ hx
    _ ≤ ‖(a : ℂ) * (z₁ - (projI z₁ : ℂ))‖ + ‖(b : ℂ) * (z₂ - (projI z₂ : ℂ))‖ := by
        rw [hcomb]; exact norm_add_le _ _
    _ = a * ‖z₁ - (projI z₁ : ℂ)‖ + b * ‖z₂ - (projI z₂ : ℂ)‖ := by
        simp [Complex.norm_real, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
    _ < a * r + b * r := by
        rcases eq_or_lt_of_le ha with rfl | ha_pos
        · have hb1 : b = 1 := by linarith
          subst hb1; simpa using hz₂
        · have hlt1 : a * ‖z₁ - (projI z₁ : ℂ)‖ < a * r := mul_lt_mul_of_pos_left hz₁ ha_pos
          have hle2 : b * ‖z₂ - (projI z₂ : ℂ)‖ ≤ b * r := mul_le_mul_of_nonneg_left hz₂.le hb
          linarith
    _ = r := by rw [← add_mul, hab, one_mul]

/-- `stripDomain r` is preconnected. -/
theorem isPreconnected_stripDomain (r : ℝ) : IsPreconnected (stripDomain r) :=
  (convex_stripDomain r).isPreconnected

/-- The real interval $[0, 1]$ embeds into `stripDomain r` whenever `0 < r`. -/
theorem Icc_subset_stripDomain {r : ℝ} (hr : 0 < r) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    (x : ℂ) ∈ stripDomain r := by
  rw [mem_stripDomain_iff, projI_of_mem_Icc hx, sub_self, norm_zero]
  exact hr

/-- `0 ∈ stripDomain r` whenever `0 < r`. -/
theorem zero_mem_stripDomain {r : ℝ} (hr : 0 < r) : (0 : ℂ) ∈ stripDomain r := by
  simpa using Icc_subset_stripDomain hr (left_mem_Icc.mpr zero_le_one)

/-- Any open ball centered at $x \in [0, 1]$ of radius $r$ lies inside `stripDomain r`. -/
theorem ball_projI_subset_stripDomain {r : ℝ} {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    Metric.ball (x : ℂ) r ⊆ stripDomain r := fun z hz ↦ by
  rw [mem_stripDomain_iff]
  exact (norm_sub_projI_le z hx).trans_lt (by simpa [Metric.mem_ball, dist_eq_norm] using hz)

/-- Closure inclusion `closure (stripDomain r) ⊆ stripDomain R` for `r < R`. -/
theorem closure_stripDomain_subset {r R : ℝ} (hr : r < R) :
    closure (stripDomain r) ⊆ stripDomain R := by
  have hcont : Continuous (fun z : ℂ ↦ ‖z - (projI z : ℂ)‖) :=
    (continuous_id.sub (Complex.continuous_ofReal.comp continuous_projI)).norm
  have hclosed : IsClosed {z : ℂ | ‖z - (projI z : ℂ)‖ ≤ r} := isClosed_Iic.preimage hcont
  have hsub : stripDomain r ⊆ {z : ℂ | ‖z - (projI z : ℂ)‖ ≤ r} :=
    fun z hz ↦ (mem_stripDomain_iff r z |>.mp hz).le
  exact (hclosed.closure_subset_iff.mpr hsub).trans
    fun z hz ↦ (mem_stripDomain_iff R z).mpr (lt_of_le_of_lt hz hr)

/-- `closure (stripDomain r)` is compact in `ℂ`. -/
theorem isCompact_closure_stripDomain (r : ℝ) : IsCompact (closure (stripDomain r)) := by
  have hsub : stripDomain r ⊆ Metric.closedBall (0 : ℂ) (max r 0 + 1) := by
    intro z hz
    rw [Metric.mem_closedBall, dist_zero_right]
    have hz1 := norm_le_norm_sub_projI_add_one z
    have hz2 : ‖z - (projI z : ℂ)‖ < r := mem_stripDomain_iff r z |>.mp hz
    linarith [le_max_left r 0]
  have hcl : closure (stripDomain r) ⊆ Metric.closedBall (0 : ℂ) (max r 0 + 1) :=
    isClosed_closedBall.closure_subset_iff.mpr hsub
  exact (isCompact_closedBall (0 : ℂ) (max r 0 + 1)).of_isClosed_subset isClosed_closure hcl

/-- Distance proxy `r - ‖z - projI z‖` inside `stripDomain r`. -/
noncomputable def stripDist (r : ℝ) (z : ℂ) : ℝ := r - ‖z - (projI z : ℂ)‖

/-- Definition lemma for `stripDist`. -/
theorem stripDist_def (r : ℝ) (z : ℂ) : stripDist r z = r - ‖z - (projI z : ℂ)‖ := by
  unfold stripDist; rfl

/-- Continuity of `stripDist r`. -/
theorem continuous_stripDist (r : ℝ) : Continuous (stripDist r) := by
  have h : stripDist r = fun z : ℂ ↦ r - ‖z - (projI z : ℂ)‖ := by
    ext z; exact stripDist_def r z
  rw [h]
  exact continuous_const.sub
    ((continuous_id.sub (Complex.continuous_ofReal.comp continuous_projI)).norm)

/-- Positivity of `stripDist r z` on `stripDomain r`. -/
theorem stripDist_pos {r : ℝ} {z : ℂ} (hz : z ∈ stripDomain r) : 0 < stripDist r z := by
  rw [stripDist_def]; exact sub_pos.mpr (mem_stripDomain_iff r z |>.mp hz)

/-- Upper bound `stripDist r z ≤ r`. -/
theorem stripDist_le (r : ℝ) (z : ℂ) : stripDist r z ≤ r := by
  rw [stripDist_def]; linarith [norm_nonneg (z - (projI z : ℂ))]

/-- On $[0, 1]$, `stripDist r (x : ℂ) = r`. -/
theorem stripDist_of_mem_Icc (r : ℝ) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    stripDist r (x : ℂ) = r := by
  rw [stripDist_def, projI_of_mem_Icc hx, sub_self, norm_zero, sub_zero]

/-- 1-Lipschitz lower bound on `stripDist r`. -/
theorem stripDist_sub_norm_le (r : ℝ) (z w : ℂ) :
    stripDist r z - ‖w - z‖ ≤ stripDist r w := by
  rw [stripDist_def, stripDist_def]
  have h1 : ‖w - (projI w : ℂ)‖ ≤ ‖w - (projI z : ℂ)‖ := norm_sub_projI_le w (projI_mem_Icc z)
  have h2 : ‖w - (projI z : ℂ)‖ ≤ ‖w - z‖ + ‖z - (projI z : ℂ)‖ := by
    calc ‖w - (projI z : ℂ)‖ = ‖(w - z) + (z - (projI z : ℂ))‖ := by ring_nf
      _ ≤ ‖w - z‖ + ‖z - (projI z : ℂ)‖ := norm_add_le _ _
  linarith

/-- Any open ball of radius `ρ ≤ stripDist r z` around `z` lies in `stripDomain r`. -/
theorem ball_subset_stripDomain_of_le {r : ℝ} {z : ℂ} {ρ : ℝ} (hρ : ρ ≤ stripDist r z) :
    Metric.ball z ρ ⊆ stripDomain r := by
  intro w hw
  rw [Metric.mem_ball, dist_eq_norm] at hw
  have hd := stripDist_sub_norm_le r z w
  rw [mem_stripDomain_iff, ← sub_pos, ← stripDist_def]
  linarith

/-- Any closed ball of radius `ρ < stripDist r z` around `z` lies in `stripDomain r`. -/
theorem closedBall_subset_stripDomain_of_lt {r : ℝ} {z : ℂ} {ρ : ℝ} (hρ : ρ < stripDist r z) :
    Metric.closedBall z ρ ⊆ stripDomain r := by
  intro w hw
  rw [Metric.mem_closedBall, dist_eq_norm] at hw
  have hd := stripDist_sub_norm_le r z w
  rw [mem_stripDomain_iff, ← sub_pos, ← stripDist_def]
  linarith

/-- Exact formula for `stripDist` along the segment from `(projI z : ℂ)` to `z`. -/
theorem stripDist_segment (r : ℝ) (z : ℂ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    stripDist r ((projI z : ℂ) + (t : ℂ) * (z - (projI z : ℂ))) =
      r - t * ‖z - (projI z : ℂ)‖ := by
  rw [stripDist_def, projI_segment_eq z ht]
  have hsub : (projI z : ℂ) + (t : ℂ) * (z - (projI z : ℂ)) - (projI z : ℂ) =
      (t : ℂ) * (z - (projI z : ℂ)) := by ring
  rw [hsub, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]

/-- Lower bound for `stripDist` along the segment from `(projI z : ℂ)` to `z`. -/
theorem stripDist_segment_ge {r : ℝ} {z : ℂ} (_hz : z ∈ stripDomain r)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    stripDist r z ≤ stripDist r ((projI z : ℂ) + (t : ℂ) * (z - (projI z : ℂ))) := by
  rw [stripDist_segment r z ht, stripDist_def]
  nlinarith [ht.2, norm_nonneg (z - (projI z : ℂ))]

/-! ### Section 2: Real-to-Complex Taylor Analytic Extension -/

private noncomputable def taylorSeriesAt (g : ℝ → ℝ) (x₀ : ℝ) (z : ℂ) : ℂ :=
  ∑' n : ℕ,
    ((iteratedDerivWithin n g (Icc (0 : ℝ) 1) x₀ / (n.factorial : ℝ) : ℝ) : ℂ) *
      (z - (x₀ : ℂ)) ^ n

/-- Real-to-complex Taylor analytic continuation of `g : ℝ → ℝ` on a strip neighborhood of
$[0, 1]$, defined by the local Taylor power series centered at `projI z`. -/
noncomputable def taylorStripExt (g : ℝ → ℝ) (z : ℂ) : ℂ :=
  taylorSeriesAt g (projI z) z

/-- Definition lemma for `taylorStripExt`. -/
theorem taylorStripExt_def (g : ℝ → ℝ) (z : ℂ) :
    taylorStripExt g z =
      ∑' n : ℕ,
        ((iteratedDerivWithin n g (Icc (0 : ℝ) 1) (projI z) / (n.factorial : ℝ) : ℝ) : ℂ) *
          (z - (projI z : ℂ)) ^ n := by
  unfold taylorStripExt taylorSeriesAt; rfl

private lemma iteratedDerivWithin_subset_eq {g : ℝ → ℝ} {s t : Set ℝ} (hsub : s ⊆ t)
    (hs : UniqueDiffOn ℝ s) (ht : UniqueDiffOn ℝ t) (hg : ContDiffOn ℝ ⊤ g t)
    (k : ℕ) : ∀ y ∈ s, iteratedDerivWithin k g s y = iteratedDerivWithin k g t y := by
  induction k with
  | zero => intro y _; simp
  | succ k ih =>
    intro y hy
    rw [iteratedDerivWithin_succ, iteratedDerivWithin_succ]
    rw [derivWithin_congr (fun z hz ↦ ih z hz) (ih y hy)]
    have hd : HasDerivWithinAt (iteratedDerivWithin k g t)
        (derivWithin (iteratedDerivWithin k g t) t y) t y :=
      (hg.differentiableOn_iteratedDerivWithin (by simp : (k : ℕ∞ω) < ⊤) ht y
        (hsub hy)).hasDerivWithinAt
    exact (hd.mono hsub).derivWithin (hs y hy)

private lemma taylorSeriesAt_coeff_bound {g : ℝ → ℝ} {Cg γg : ℝ}
    (hg : IsAnalyticBoundOnI g Cg γg) {x₀ : ℝ} (hx₀ : x₀ ∈ Icc (0 : ℝ) 1) (n : ℕ) :
    |iteratedDerivWithin n g (Icc (0 : ℝ) 1) x₀ / (n.factorial : ℝ)| ≤ Cg * γg ^ n := by
  have hs : UniqueDiffOn ℝ (Icc (0 : ℝ) 1) := uniqueDiffOn_Icc zero_lt_one
  have hcont : ContinuousOn (iteratedDerivWithin n g (Icc (0 : ℝ) 1)) (Icc (0 : ℝ) 1) :=
    hg.contDiffOn.continuousOn_iteratedDerivWithin (by simp) hs
  have h1 := le_trans (abs_le_supNormI hcont hx₀) (hg.bound n)
  have hfac : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  rw [abs_div, abs_of_pos hfac, div_le_iff₀ hfac]
  exact h1

private lemma taylorSeriesAt_summable {g : ℝ → ℝ} {Cg γg : ℝ}
    (_hCg : 0 < Cg) (hγg : 0 < γg) (hg : IsAnalyticBoundOnI g Cg γg)
    {x₀ : ℝ} (hx₀ : x₀ ∈ Icc (0 : ℝ) 1) {z : ℂ} (hz : ‖z - (x₀ : ℂ)‖ ≤ 1 / (2 * γg)) :
    Summable fun n : ℕ ↦
      ((iteratedDerivWithin n g (Icc (0 : ℝ) 1) x₀ / (n.factorial : ℝ) : ℝ) : ℂ) *
        (z - (x₀ : ℂ)) ^ n := by
  have hu : Summable (fun n : ℕ ↦ Cg * ((1 : ℝ) / 2) ^ n) :=
    (summable_geometric_two).mul_left Cg
  refine Summable.of_norm_bounded hu fun n ↦ ?_
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_pow]
  have hc := taylorSeriesAt_coeff_bound hg hx₀ n
  have hpow : ‖z - (x₀ : ℂ)‖ ^ n ≤ (1 / (2 * γg)) ^ n :=
    pow_le_pow_left₀ (norm_nonneg _) hz n
  calc |iteratedDerivWithin n g (Icc (0 : ℝ) 1) x₀ / (n.factorial : ℝ)| * ‖z - (x₀ : ℂ)‖ ^ n
      ≤ (Cg * γg ^ n) * (1 / (2 * γg)) ^ n := by gcongr
    _ = Cg * ((1 : ℝ) / 2) ^ n := by
        rw [mul_assoc, ← mul_pow]; congr 2; field_simp [hγg.ne']

private lemma taylorSeriesAt_differentiableOn {g : ℝ → ℝ} {Cg γg : ℝ}
    (_hCg : 0 < Cg) (hγg : 0 < γg) (hg : IsAnalyticBoundOnI g Cg γg)
    {x₀ : ℝ} (hx₀ : x₀ ∈ Icc (0 : ℝ) 1) :
    DifferentiableOn ℂ (taylorSeriesAt g x₀) (Metric.ball (x₀ : ℂ) (1 / (2 * γg))) := by
  have hu : Summable (fun n : ℕ ↦ Cg * ((1 : ℝ) / 2) ^ n) :=
    (summable_geometric_two).mul_left Cg
  refine Complex.differentiableOn_tsum_of_summable_norm hu ?_ isOpen_ball ?_
  · intro n
    exact (differentiable_const _ |>.mul ((differentiable_id.sub_const _).pow n)).differentiableOn
  · intro n w hw
    rw [Metric.mem_ball, dist_eq_norm] at hw
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_pow]
    have hc := taylorSeriesAt_coeff_bound hg hx₀ n
    have hpow : ‖w - (x₀ : ℂ)‖ ^ n ≤ (1 / (2 * γg)) ^ n :=
      pow_le_pow_left₀ (norm_nonneg _) hw.le n
    calc |iteratedDerivWithin n g (Icc (0 : ℝ) 1) x₀ / (n.factorial : ℝ)| * ‖w - (x₀ : ℂ)‖ ^ n
        ≤ (Cg * γg ^ n) * (1 / (2 * γg)) ^ n := by gcongr
      _ = Cg * ((1 : ℝ) / 2) ^ n := by
          rw [mul_assoc, ← mul_pow]; congr 2; field_simp [hγg.ne']

private lemma taylorSeriesAt_eq_ofReal {g : ℝ → ℝ} {Cg γg : ℝ}
    (hCg : 0 < Cg) (hγg : 0 < γg) (hg : IsAnalyticBoundOnI g Cg γg)
    {x₀ t : ℝ} (hx₀ : x₀ ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1)
    (hdist : |t - x₀| < 1 / (2 * γg)) :
    taylorSeriesAt g x₀ (t : ℂ) = (g t : ℂ) := by
  rcases eq_or_ne x₀ t with rfl | hne
  · simp only [taylorSeriesAt, sub_self]
    have h0 : ∀ n : ℕ, n ≠ 0 →
        ((iteratedDerivWithin n g (Icc (0 : ℝ) 1) x₀ / (n.factorial : ℝ) : ℝ) : ℂ) *
          (0 : ℂ) ^ n = 0 := fun n hn ↦ by simp [zero_pow hn]
    rw [tsum_eq_single 0 (fun n hn ↦ h0 n hn)]; simp
  · have hz_norm : ‖(t : ℂ) - (x₀ : ℂ)‖ ≤ 1 / (2 * γg) := by
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]; exact hdist.le
    have hsum := taylorSeriesAt_summable hCg hγg hg hx₀ hz_norm
    have htend : Tendsto (fun N : ℕ ↦
        ∑ k ∈ Finset.range (N + 1),
          ((iteratedDerivWithin k g (Icc (0 : ℝ) 1) x₀ / (k.factorial : ℝ) : ℝ) : ℂ) *
            ((t : ℂ) - (x₀ : ℂ)) ^ k) atTop (𝓝 (taylorSeriesAt g x₀ (t : ℂ))) :=
      (hsum.hasSum.tendsto_sum_nat).comp (tendsto_add_atTop_nat 1)
    have hsub : uIcc x₀ t ⊆ Icc (0 : ℝ) 1 := uIcc_subset_Icc hx₀ ht
    have hu_uniq : UniqueDiffOn ℝ (uIcc x₀ t) := uniqueDiffOn_uIcc hne
    have hs_uniq : UniqueDiffOn ℝ (Icc (0 : ℝ) 1) := uniqueDiffOn_Icc zero_lt_one
    have hreal_tend : Tendsto (fun N : ℕ ↦
        ∑ k ∈ Finset.range (N + 1),
          (iteratedDerivWithin k g (Icc (0 : ℝ) 1) x₀ / (k.factorial : ℝ)) * (t - x₀) ^ k)
        atTop (𝓝 (g t)) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      have hbound : ∀ N : ℕ,
          ‖(∑ k ∈ Finset.range (N + 1),
              (iteratedDerivWithin k g (Icc (0 : ℝ) 1) x₀ / (k.factorial : ℝ)) *
                (t - x₀) ^ k) - g t‖ ≤ Cg * ((1 : ℝ) / 2) ^ (N + 1) := by
        intro N
        have hpoly : taylorWithinEval g N (uIcc x₀ t) x₀ t =
            ∑ k ∈ Finset.range (N + 1),
              (iteratedDerivWithin k g (Icc (0 : ℝ) 1) x₀ / (k.factorial : ℝ)) *
                (t - x₀) ^ k := by
          rw [taylor_within_apply]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [iteratedDerivWithin_subset_eq hsub hu_uniq hs_uniq hg.contDiffOn k x₀
            left_mem_uIcc, smul_eq_mul]
          ring
        have hg_cd : ContDiffOn ℝ N g (uIcc x₀ t) := (hg.contDiffOn.mono hsub).of_le (by simp)
        have hg_d : DifferentiableOn ℝ (iteratedDerivWithin N g (uIcc x₀ t)) (uIoo x₀ t) :=
          ((hg.contDiffOn.mono hsub).differentiableOn_iteratedDerivWithin
            (by simp : (N : ℕ∞ω) < ⊤) hu_uniq).mono Ioo_subset_Icc_self
        obtain ⟨x', hx', hrem⟩ := taylor_mean_remainder_lagrange hne hg_cd hg_d
        have hx'_mem : x' ∈ Icc (0 : ℝ) 1 := hsub (Ioo_subset_Icc_self hx')
        have hfac_abs : |((N + 1).factorial : ℝ)| = ((N + 1).factorial : ℝ) :=
          abs_of_pos (Nat.cast_pos.mpr (Nat.factorial_pos (N + 1)))
        rw [Real.norm_eq_abs, abs_sub_comm, ← hpoly, hrem,
          iteratedDerivWithin_subset_eq hsub hu_uniq hs_uniq hg.contDiffOn (N + 1) x'
            (Ioo_subset_Icc_self hx'),
          abs_div, abs_mul, abs_pow, hfac_abs]
        have hc := taylorSeriesAt_coeff_bound hg hx'_mem (N + 1)
        rw [abs_div, hfac_abs] at hc
        calc |iteratedDerivWithin (N + 1) g (Icc (0 : ℝ) 1) x'| * |t - x₀| ^ (N + 1) /
              ((N + 1).factorial : ℝ)
            = (|iteratedDerivWithin (N + 1) g (Icc (0 : ℝ) 1) x'| /
                ((N + 1).factorial : ℝ)) * |t - x₀| ^ (N + 1) := by ring
          _ ≤ (Cg * γg ^ (N + 1)) * (1 / (2 * γg)) ^ (N + 1) := by gcongr
          _ = Cg * ((1 : ℝ) / 2) ^ (N + 1) := by
              rw [mul_assoc, ← mul_pow]; congr 2; field_simp [hγg.ne']
      refine squeeze_zero (fun _ ↦ norm_nonneg _) hbound ?_
      have ht2 := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num :
        (1 : ℝ) / 2 < 1)).comp (tendsto_add_atTop_nat 1)
      simpa using ht2.const_mul Cg
    have hcomp_tend : Tendsto (fun N : ℕ ↦
        ∑ k ∈ Finset.range (N + 1),
          ((iteratedDerivWithin k g (Icc (0 : ℝ) 1) x₀ / (k.factorial : ℝ) : ℝ) : ℂ) *
            ((t : ℂ) - (x₀ : ℂ)) ^ k) atTop (𝓝 (g t : ℂ)) := by
      have h_eq : (fun N : ℕ ↦ ∑ k ∈ Finset.range (N + 1),
          ((iteratedDerivWithin k g (Icc (0 : ℝ) 1) x₀ / (k.factorial : ℝ) : ℝ) : ℂ) *
            ((t : ℂ) - (x₀ : ℂ)) ^ k) =
          fun N ↦ ((∑ k ∈ Finset.range (N + 1),
            (iteratedDerivWithin k g (Icc (0 : ℝ) 1) x₀ / (k.factorial : ℝ)) *
              (t - x₀) ^ k : ℝ) : ℂ) := by
        ext N; push_cast; rfl
      rw [h_eq]
      exact (Complex.continuous_ofReal.tendsto (g t)).comp hreal_tend
    exact tendsto_nhds_unique htend hcomp_tend

/-- `taylorStripExt g` agrees with `g` on $[0, 1]$. -/
theorem taylorStripExt_eq_of_mem_Icc (g : ℝ → ℝ) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    taylorStripExt g (x : ℂ) = (g x : ℂ) := by
  rw [taylorStripExt_def, projI_of_mem_Icc hx, sub_self]
  have h0 : ∀ n : ℕ, n ≠ 0 →
      ((iteratedDerivWithin n g (Icc (0 : ℝ) 1) x / (n.factorial : ℝ) : ℝ) : ℂ) *
        (0 : ℂ) ^ n = 0 := fun n hn ↦ by simp [zero_pow hn]
  rw [tsum_eq_single 0 (fun n hn ↦ h0 n hn)]; simp

/-- Holomorphicity of `taylorStripExt g` on `stripDomain r` for `0 < r ≤ 1 / (4 * γg)`. -/
theorem taylorStripExt_differentiableOn {g : ℝ → ℝ} {Cg γg r : ℝ}
    (hCg : 0 < Cg) (hγg : 0 < γg) (hg : IsAnalyticBoundOnI g Cg γg)
    (_hr : 0 < r) (hr_le : r ≤ 1 / (4 * γg)) :
    DifferentiableOn ℂ (taylorStripExt g) (stripDomain r) := by
  intro z₀ hz₀
  set x₀ := projI z₀
  have hx₀ : x₀ ∈ Icc (0 : ℝ) 1 := projI_mem_Icc z₀
  set d₀ := stripDist r z₀
  have hd₀ : 0 < d₀ := stripDist_pos hz₀
  have hball_sub : Metric.ball z₀ d₀ ⊆ stripDomain r := ball_subset_stripDomain_of_le le_rfl
  have hagree : EqOn (taylorStripExt g) (taylorSeriesAt g x₀) (Metric.ball z₀ d₀) := by
    intro w hw
    have hw_strip : w ∈ stripDomain r := hball_sub hw
    set x₁ := projI w
    have hx₁ : x₁ ∈ Icc (0 : ℝ) 1 := projI_mem_Icc w
    have hdiff_x : |x₁ - x₀| < r := by
      have hw_dist : ‖w - z₀‖ < d₀ := by simpa [Metric.mem_ball, dist_eq_norm] using hw
      calc |x₁ - x₀| ≤ ‖w - z₀‖ := abs_projI_sub_le_norm w z₀
        _ < d₀ := hw_dist
        _ ≤ r := stripDist_le r z₀
    have hwx₀ : ‖w - (x₀ : ℂ)‖ < 1 / (2 * γg) := by
      have hw_dist : ‖w - z₀‖ < d₀ := by simpa [Metric.mem_ball, dist_eq_norm] using hw
      have hz_dist : ‖z₀ - (x₀ : ℂ)‖ = r - d₀ := by
        dsimp [d₀]; rw [stripDist_def]; ring
      calc ‖w - (x₀ : ℂ)‖ = ‖(w - z₀) + (z₀ - (x₀ : ℂ))‖ := by ring_nf
        _ ≤ ‖w - z₀‖ + ‖z₀ - (x₀ : ℂ)‖ := norm_add_le _ _
        _ < d₀ + (r - d₀) := by linarith
        _ = r := by ring
        _ ≤ 1 / (4 * γg) := hr_le
        _ < 1 / (2 * γg) := by
            rw [div_lt_div_iff₀ (by positivity) (by positivity)]; linarith
    have hwx₁ : ‖w - (x₁ : ℂ)‖ < 1 / (2 * γg) := by
      have hw' : ‖w - (x₁ : ℂ)‖ < r := mem_stripDomain_iff r w |>.mp hw_strip
      calc ‖w - (x₁ : ℂ)‖ < r := hw'
        _ ≤ 1 / (4 * γg) := hr_le
        _ < 1 / (2 * γg) := by
            rw [div_lt_div_iff₀ (by positivity) (by positivity)]; linarith
    set U : Set ℂ :=
      Metric.ball (x₀ : ℂ) (1 / (2 * γg)) ∩ Metric.ball (x₁ : ℂ) (1 / (2 * γg))
    have hU_open : IsOpen U := isOpen_ball.inter isOpen_ball
    have hU_pre : IsPreconnected U := ((convex_ball _ _).inter (convex_ball _ _)).isPreconnected
    have hx₀_U : (x₀ : ℂ) ∈ U := by
      refine ⟨Metric.mem_ball_self (by positivity), ?_⟩
      rw [Metric.mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real,
        Real.norm_eq_abs, abs_sub_comm]
      have h24 : 1 / (4 * γg) < 1 / (2 * γg) := by
        rw [div_lt_div_iff₀ (by positivity) (by positivity)]; linarith
      linarith
    have hw_U : w ∈ U := ⟨by simpa [Metric.mem_ball, dist_eq_norm] using hwx₀,
      by simpa [Metric.mem_ball, dist_eq_norm] using hwx₁⟩
    have hT0_an : AnalyticOnNhd ℂ (taylorSeriesAt g x₀) U :=
      ((taylorSeriesAt_differentiableOn hCg hγg hg hx₀).mono inter_subset_left).analyticOnNhd
        hU_open
    have hT1_an : AnalyticOnNhd ℂ (taylorSeriesAt g x₁) U :=
      ((taylorSeriesAt_differentiableOn hCg hγg hg hx₁).mono inter_subset_right).analyticOnNhd
        hU_open
    have hfreq : ∃ᶠ z in 𝓝[≠] (x₀ : ℂ), taylorSeriesAt g x₀ z = taylorSeriesAt g x₁ z := by
      rw [Filter.frequently_iff]
      intro s_nhds hs_nhds
      obtain ⟨ε, hε, hball⟩ := Metric.mem_nhdsWithin_iff.mp hs_nhds
      set δ₀ : ℝ := min (min ε (1 / (4 * γg))) (1 / 2 : ℝ)
      have hδ₀ : 0 < δ₀ := lt_min (lt_min hε (by positivity)) (by norm_num)
      have hstep : ∃ t ∈ Icc (0 : ℝ) 1, t ≠ x₀ ∧ |t - x₀| < δ₀ := by
        rcases lt_or_ge x₀ 1 with hx_lt | hx_ge
        · set η := min (1 - x₀) δ₀
          have hη : 0 < η := lt_min (sub_pos.mpr hx_lt) hδ₀
          refine ⟨x₀ + η / 2, ⟨by linarith [hx₀.1], by linarith [min_le_left (1 - x₀) δ₀]⟩,
            by linarith, ?_⟩
          rw [add_sub_cancel_left, abs_of_pos (half_pos hη)]
          exact (half_lt_self hη).trans_le (min_le_right _ _)
        · have hx1 : x₀ = 1 := le_antisymm hx₀.2 hx_ge
          rw [hx1]
          refine ⟨1 - δ₀ / 2, ⟨by linarith [min_le_right (min ε (1 / (4 * γg))) (1 / 2 : ℝ)],
            by linarith⟩, by linarith, ?_⟩
          have : (1 - δ₀ / 2) - 1 = -(δ₀ / 2) := by ring
          rw [this, abs_neg, abs_of_pos (half_pos hδ₀)]
          exact half_lt_self hδ₀
      obtain ⟨t, ht_mem, ht_ne, ht_dist⟩ := hstep
      have ht_14 : |t - x₀| < 1 / (4 * γg) :=
        lt_of_lt_of_le ht_dist ((min_le_left _ _).trans (min_le_right _ _))
      have ht_12_0 : |t - x₀| < 1 / (2 * γg) := by
        have : 1 / (4 * γg) < 1 / (2 * γg) := by
          rw [div_lt_div_iff₀ (by positivity) (by positivity)]; linarith
        linarith
      have ht_12_1 : |t - x₁| < 1 / (2 * γg) := by
        calc |t - x₁| = |(t - x₀) + (x₀ - x₁)| := by ring_nf
          _ ≤ |t - x₀| + |x₀ - x₁| := abs_add_le _ _
          _ < 1 / (4 * γg) + r := by rw [abs_sub_comm x₀ x₁]; linarith
          _ ≤ 1 / (4 * γg) + 1 / (4 * γg) := by linarith
          _ = 1 / (2 * γg) := by ring
      refine ⟨(t : ℂ), hball ⟨?_, mt Complex.ofReal_inj.mp ht_ne⟩, ?_⟩
      · rw [Metric.mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real,
          Real.norm_eq_abs]
        exact lt_of_lt_of_le ht_dist ((min_le_left _ _).trans (min_le_left _ _))
      · exact (taylorSeriesAt_eq_ofReal hCg hγg hg hx₀ ht_mem ht_12_0).trans
          (taylorSeriesAt_eq_ofReal hCg hγg hg hx₁ ht_mem ht_12_1).symm
    have heq_U := hT0_an.eqOn_of_preconnected_of_frequently_eq hT1_an hU_pre hx₀_U hfreq
    change taylorSeriesAt g x₁ w = taylorSeriesAt g x₀ w
    exact (heq_U hw_U).symm
  have hT_diff : DifferentiableOn ℂ (taylorSeriesAt g x₀) (Metric.ball z₀ d₀) := by
    refine (taylorSeriesAt_differentiableOn hCg hγg hg hx₀).mono fun w hw ↦ ?_
    rw [Metric.mem_ball, dist_eq_norm] at hw ⊢
    have hz_dist : ‖z₀ - (x₀ : ℂ)‖ = r - d₀ := by
      dsimp [d₀]; rw [stripDist_def]; ring
    calc ‖w - (x₀ : ℂ)‖ = ‖(w - z₀) + (z₀ - (x₀ : ℂ))‖ := by ring_nf
      _ ≤ ‖w - z₀‖ + ‖z₀ - (x₀ : ℂ)‖ := norm_add_le _ _
      _ < d₀ + (r - d₀) := by linarith
      _ = r := by ring
      _ ≤ 1 / (4 * γg) := hr_le
      _ < 1 / (2 * γg) := by
          rw [div_lt_div_iff₀ (by positivity) (by positivity)]; linarith
  have h_diff_ball : DifferentiableOn ℂ (taylorStripExt g) (Metric.ball z₀ d₀) :=
    hT_diff.congr hagree
  exact (h_diff_ball.differentiableAt (Metric.ball_mem_nhds z₀ hd₀)).differentiableWithinAt

/-- Uniform bound `‖taylorStripExt g z‖ ≤ 2 * Cg` on `stripDomain r` for `r ≤ 1 / (2 * γg)`. -/
theorem taylorStripExt_norm_le {g : ℝ → ℝ} {Cg γg r : ℝ}
    (hCg : 0 < Cg) (hγg : 0 < γg) (hg : IsAnalyticBoundOnI g Cg γg)
    (hr_le : r ≤ 1 / (2 * γg)) {z : ℂ} (hz : z ∈ stripDomain r) :
    ‖taylorStripExt g z‖ ≤ 2 * Cg := by
  have hx₀ := projI_mem_Icc z
  have hz_le : ‖z - (projI z : ℂ)‖ ≤ 1 / (2 * γg) :=
    (mem_stripDomain_iff r z |>.mp hz).le.trans hr_le
  have hsum := taylorSeriesAt_summable hCg hγg hg hx₀ hz_le
  have hu : Summable (fun n : ℕ ↦ Cg * ((1 : ℝ) / 2) ^ n) :=
    (summable_geometric_two).mul_left Cg
  rw [taylorStripExt_def]
  calc ‖∑' n : ℕ, ((iteratedDerivWithin n g (Icc (0 : ℝ) 1) (projI z) /
          (n.factorial : ℝ) : ℝ) : ℂ) * (z - (projI z : ℂ)) ^ n‖
      ≤ ∑' n : ℕ, ‖((iteratedDerivWithin n g (Icc (0 : ℝ) 1) (projI z) /
          (n.factorial : ℝ) : ℝ) : ℂ) * (z - (projI z : ℂ)) ^ n‖ :=
          norm_tsum_le_tsum_norm hsum.norm
    _ ≤ ∑' n : ℕ, Cg * ((1 : ℝ) / 2) ^ n := by
          refine Summable.tsum_le_tsum (fun n ↦ ?_) hsum.norm hu
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_pow]
          have hc := taylorSeriesAt_coeff_bound hg hx₀ n
          have hpow : ‖z - (projI z : ℂ)‖ ^ n ≤ (1 / (2 * γg)) ^ n :=
            pow_le_pow_left₀ (norm_nonneg _) hz_le n
          calc |iteratedDerivWithin n g (Icc (0 : ℝ) 1) (projI z) / (n.factorial : ℝ)| *
                ‖z - (projI z : ℂ)‖ ^ n
              ≤ (Cg * γg ^ n) * (1 / (2 * γg)) ^ n := by gcongr
            _ = Cg * ((1 : ℝ) / 2) ^ n := by
                rw [mul_assoc, ← mul_pow]; congr 2; field_simp [hγg.ne']
    _ = 2 * Cg := by rw [tsum_mul_left, tsum_geometric_two]; ring

/-- Deviation bound `‖taylorStripExt g z - g (projI z)‖ ≤ 2 * Cg * γg * r` on `stripDomain r`
for `r ≤ 1 / (2 * γg)`. -/
theorem taylorStripExt_sub_projI_norm_le {g : ℝ → ℝ} {Cg γg r : ℝ}
    (hCg : 0 < Cg) (hγg : 0 < γg) (hg : IsAnalyticBoundOnI g Cg γg)
    (hr_le : r ≤ 1 / (2 * γg)) {z : ℂ} (hz : z ∈ stripDomain r) :
    ‖taylorStripExt g z - (g (projI z) : ℂ)‖ ≤ 2 * Cg * γg * r := by
  have hx₀ := projI_mem_Icc z
  have hz_r : ‖z - (projI z : ℂ)‖ ≤ r := (mem_stripDomain_iff r z |>.mp hz).le
  have hr_nn : 0 ≤ r := le_trans (norm_nonneg _) hz_r
  have hz_le : ‖z - (projI z : ℂ)‖ ≤ 1 / (2 * γg) := hz_r.trans hr_le
  have hsum := taylorSeriesAt_summable hCg hγg hg hx₀ hz_le
  have hsplit := hsum.tsum_eq_zero_add
  rw [taylorStripExt_def]
  change ‖taylorSeriesAt g (projI z) z - (g (projI z) : ℂ)‖ ≤ _
  have h0 : ((iteratedDerivWithin 0 g (Icc (0 : ℝ) 1) (projI z) /
      ((0 : ℕ).factorial : ℝ) : ℝ) : ℂ) * (z - (projI z : ℂ)) ^ 0 = (g (projI z) : ℂ) := by
    simp
  rw [taylorSeriesAt, hsplit, h0, add_sub_cancel_left]
  have hsum_shift : Summable (fun n : ℕ ↦
      ((iteratedDerivWithin (n + 1) g (Icc (0 : ℝ) 1) (projI z) /
        ((n + 1).factorial : ℝ) : ℝ) : ℂ) * (z - (projI z : ℂ)) ^ (n + 1)) :=
    (summable_nat_add_iff 1).mpr hsum
  have hu : Summable (fun n : ℕ ↦ (Cg * γg * r) * ((1 : ℝ) / 2) ^ n) :=
    (summable_geometric_two).mul_left (Cg * γg * r)
  calc ‖∑' n : ℕ, ((iteratedDerivWithin (n + 1) g (Icc (0 : ℝ) 1) (projI z) /
          ((n + 1).factorial : ℝ) : ℝ) : ℂ) * (z - (projI z : ℂ)) ^ (n + 1)‖
      ≤ ∑' n : ℕ, ‖((iteratedDerivWithin (n + 1) g (Icc (0 : ℝ) 1) (projI z) /
          ((n + 1).factorial : ℝ) : ℝ) : ℂ) * (z - (projI z : ℂ)) ^ (n + 1)‖ :=
          norm_tsum_le_tsum_norm hsum_shift.norm
    _ ≤ ∑' n : ℕ, (Cg * γg * r) * ((1 : ℝ) / 2) ^ n := by
          refine Summable.tsum_le_tsum (fun n ↦ ?_) hsum_shift.norm hu
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_pow, pow_succ']
          have hc := taylorSeriesAt_coeff_bound hg hx₀ (n + 1)
          have hpow : ‖z - (projI z : ℂ)‖ ^ n ≤ (1 / (2 * γg)) ^ n :=
            pow_le_pow_left₀ (norm_nonneg _) hz_le n
          calc |iteratedDerivWithin (n + 1) g (Icc (0 : ℝ) 1) (projI z) /
                  ((n + 1).factorial : ℝ)| *
                (‖z - (projI z : ℂ)‖ * ‖z - (projI z : ℂ)‖ ^ n)
              ≤ (Cg * (γg * γg ^ n)) * (r * (1 / (2 * γg)) ^ n) := by
                  rw [pow_succ'] at hc; gcongr
            _ = (Cg * γg * r) * (γg ^ n * (1 / (2 * γg)) ^ n) := by ring
            _ = (Cg * γg * r) * ((1 : ℝ) / 2) ^ n := by
                  rw [← mul_pow]; congr 2; field_simp [hγg.ne']
    _ = 2 * Cg * γg * r := by rw [tsum_mul_left, tsum_geometric_two]; ring

/-! ### Section 3: Complex Ray Differentiation and Linear ODE Continuation -/

private lemma continuousOn_ray (z : ℂ) :
    ContinuousOn (fun t : ℝ ↦ (t : ℂ) * z) (Icc (0 : ℝ) 1) :=
  (by fun_prop : Continuous fun t : ℝ ↦ (t : ℂ) * z).continuousOn

/-- Chain rule for restricting a complex-differentiable map along a real affine segment
$t \mapsto a + t b$. -/
theorem hasDerivAt_comp_affine_ofReal {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : ℂ → E} {f' : E} {a b : ℂ} {t : ℝ}
    (hf : HasDerivAt f f' (a + (t : ℂ) * b)) :
    HasDerivAt (fun s : ℝ ↦ f (a + (s : ℂ) * b)) (b • f') t := by
  have hg : HasDerivAt (fun s : ℝ ↦ a + (s : ℂ) * b) b t := by
    simpa using ((hasDerivAt_id t).ofReal_comp.mul_const b).const_add a
  have hf_r : HasFDerivAt f
      ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) f').restrictScalars ℝ)
      (a + (t : ℂ) * b) := hf.hasFDerivAt.restrictScalars ℝ
  exact hf_r.comp_hasDerivAt t hg

/-- Ray-integral differentiation lemma on a convex open domain `U ⊆ ℂ` containing `0`:
if `H` is holomorphic on `U`, then $z \mapsto \int_0^1 z \cdot H(tz)\,dt$ has complex
derivative $H(z)$ on `U`. -/
theorem hasDerivAt_ray_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] {U : Set ℂ} (hU : IsOpen U) (hU_conv : Convex ℝ U) (h0 : (0 : ℂ) ∈ U)
    {H : ℂ → E} (hH : DifferentiableOn ℂ H U) {z₀ : ℂ} (hz₀ : z₀ ∈ U) :
    HasDerivAt (fun z : ℂ ↦ ∫ t in (0 : ℝ)..1, z • H ((t : ℂ) * z)) (H z₀) z₀ := by
  obtain ⟨ε, hε, hcb⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hU.mem_nhds hz₀)
  have hseg_cb : ∀ z ∈ Metric.closedBall z₀ ε, ∀ t ∈ Icc (0 : ℝ) 1, (t : ℂ) * z ∈ U := by
    intro z hz t ht
    have hsmul : (t : ℂ) * z = (1 - t) • (0 : ℂ) + t • z := by simp [Complex.real_smul]
    rw [hsmul]
    exact hU_conv h0 (hcb hz) (sub_nonneg.mpr ht.2) ht.1 (by ring)
  set K₀ : Set ℂ := (fun p : ℝ × ℂ ↦ (p.1 : ℂ) * p.2) '' (Icc (0 : ℝ) 1 ×ˢ Metric.closedBall z₀ ε)
  have hK₀_comp : IsCompact K₀ :=
    (isCompact_Icc.prod (isCompact_closedBall z₀ ε)).image
      ((Complex.continuous_ofReal.comp continuous_fst).mul continuous_snd)
  have hK₀_sub : K₀ ⊆ U := by
    rintro _ ⟨⟨t, z⟩, ⟨ht, hz⟩, rfl⟩; exact hseg_cb z hz t ht
  have hK₀_ne : K₀.Nonempty := ⟨z₀, ⟨1, z₀⟩, ⟨right_mem_Icc.mpr zero_le_one,
    Metric.mem_closedBall_self hε.le⟩, by simp⟩
  have hH_cont : ContinuousOn H U := hH.continuousOn
  have hH_deriv_cont : ContinuousOn (deriv H) U := (hH.deriv hU).continuousOn
  obtain ⟨w₀, _, hw₀⟩ := hK₀_comp.exists_isMaxOn hK₀_ne (hH_cont.mono hK₀_sub).norm
  obtain ⟨w₁, _, hw₁⟩ := hK₀_comp.exists_isMaxOn hK₀_ne (hH_deriv_cont.mono hK₀_sub).norm
  set M₀ : ℝ := ‖H w₀‖
  set M₁ : ℝ := ‖deriv H w₁‖
  set B : ℝ := M₀ + (‖z₀‖ + ε) * M₁
  let F : ℂ → ℝ → E := fun z t ↦ z • H ((t : ℂ) * z)
  let F' : ℂ → ℝ → E := fun z t ↦ H ((t : ℂ) * z) + ((t : ℂ) * z) • deriv H ((t : ℂ) * z)
  have hs_nhds : Metric.ball z₀ ε ∈ 𝓝 z₀ := Metric.ball_mem_nhds z₀ hε
  have hF_meas : ∀ᶠ z in 𝓝 z₀, AEStronglyMeasurable (F z) (volume.restrict (Ι 0 1)) := by
    refine Filter.eventually_of_mem hs_nhds fun z hz ↦ ?_
    have hcont : ContinuousOn (F z) (Icc (0 : ℝ) 1) :=
      continuousOn_const.smul (hH_cont.comp (continuousOn_ray z)
        fun t ht ↦ hseg_cb z (Metric.ball_subset_closedBall hz) t ht)
    rw [uIoc_of_le zero_le_one]
    exact (hcont.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  have hF_int : IntervalIntegrable (F z₀) volume 0 1 := by
    refine ContinuousOn.intervalIntegrable_of_Icc zero_le_one ?_
    exact continuousOn_const.smul (hH_cont.comp (continuousOn_ray z₀)
      fun t ht ↦ hseg_cb z₀ (Metric.mem_closedBall_self hε.le) t ht)
  have hF'_meas : AEStronglyMeasurable (F' z₀) (volume.restrict (Ι 0 1)) := by
    have hcont : ContinuousOn (F' z₀) (Icc (0 : ℝ) 1) := by
      have h1 : ContinuousOn (fun t : ℝ ↦ H ((t : ℂ) * z₀)) (Icc (0 : ℝ) 1) :=
        hH_cont.comp (continuousOn_ray z₀)
          fun t ht ↦ hseg_cb z₀ (Metric.mem_closedBall_self hε.le) t ht
      have h2 : ContinuousOn (fun t : ℝ ↦ ((t : ℂ) * z₀) • deriv H ((t : ℂ) * z₀))
          (Icc (0 : ℝ) 1) :=
        (continuousOn_ray z₀).smul
          (hH_deriv_cont.comp (continuousOn_ray z₀)
            fun t ht ↦ hseg_cb z₀ (Metric.mem_closedBall_self hε.le) t ht)
      exact h1.add h2
    rw [uIoc_of_le zero_le_one]
    exact (hcont.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  have h_bound : ∀ᵐ t ∂volume, t ∈ Ι (0 : ℝ) 1 → ∀ z ∈ Metric.ball z₀ ε, ‖F' z t‖ ≤ B := by
    refine Eventually.of_forall fun t ht z hz ↦ ?_
    have ht_icc : t ∈ Icc (0 : ℝ) 1 := by
      rw [uIoc_of_le zero_le_one] at ht; exact Ioc_subset_Icc_self ht
    have hz_cb : z ∈ Metric.closedBall z₀ ε := Metric.ball_subset_closedBall hz
    have hmem : (t : ℂ) * z ∈ K₀ := ⟨(t, z), ⟨ht_icc, hz_cb⟩, rfl⟩
    have htz_norm : ‖(t : ℂ) * z‖ ≤ ‖z₀‖ + ε := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht_icc.1]
      have hz_norm : ‖z‖ ≤ ‖z₀‖ + ε := by
        rw [Metric.mem_closedBall, dist_eq_norm] at hz_cb
        calc ‖z‖ = ‖(z - z₀) + z₀‖ := by ring_nf
          _ ≤ ‖z - z₀‖ + ‖z₀‖ := norm_add_le _ _
          _ ≤ ‖z₀‖ + ε := by linarith
      calc t * ‖z‖ ≤ 1 * ‖z‖ := mul_le_mul_of_nonneg_right ht_icc.2 (norm_nonneg _)
        _ = ‖z‖ := one_mul _
        _ ≤ ‖z₀‖ + ε := hz_norm
    calc ‖F' z t‖ ≤ ‖H ((t : ℂ) * z)‖ + ‖((t : ℂ) * z) • deriv H ((t : ℂ) * z)‖ :=
          norm_add_le _ _
      _ = ‖H ((t : ℂ) * z)‖ + ‖(t : ℂ) * z‖ * ‖deriv H ((t : ℂ) * z)‖ := by rw [norm_smul]
      _ ≤ M₀ + (‖z₀‖ + ε) * M₁ := by
          gcongr
          · exact hw₀ hmem
          · exact hw₁ hmem
  have h_diff : ∀ᵐ t ∂volume, t ∈ Ι (0 : ℝ) 1 →
      ∀ z ∈ Metric.ball z₀ ε, HasDerivAt (fun x ↦ F x t) (F' z t) z := by
    refine Eventually.of_forall fun t ht z hz ↦ ?_
    have ht_icc : t ∈ Icc (0 : ℝ) 1 := by
      rw [uIoc_of_le zero_le_one] at ht; exact Ioc_subset_Icc_self ht
    have hmem : (t : ℂ) * z ∈ U := hseg_cb z (Metric.ball_subset_closedBall hz) t ht_icc
    have hdH : HasDerivAt H (deriv H ((t : ℂ) * z)) ((t : ℂ) * z) :=
      (hH.differentiableAt (hU.mem_nhds hmem)).hasDerivAt
    have hd_comp : HasDerivAt (fun x : ℂ ↦ H ((t : ℂ) * x))
        ((t : ℂ) • deriv H ((t : ℂ) * z)) z :=
      hdH.scomp z (by simpa using (hasDerivAt_id z).const_mul (t : ℂ))
    refine ((hasDerivAt_id z).smul hd_comp).congr_deriv ?_
    dsimp [F']
    rw [one_smul, smul_comm z t, ← smul_assoc, Complex.real_smul, mul_comm (t : ℂ) z, add_comm]
  have hmain := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le hs_nhds
    hF_meas hF_int hF'_meas h_bound intervalIntegrable_const h_diff).2
  have hftc : ∫ t in (0 : ℝ)..1, F' z₀ t = H z₀ := by
    let G : ℝ → E := fun t ↦ (t : ℂ) • H ((t : ℂ) * z₀)
    have hG_deriv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt G (F' z₀ t) t := by
      intro t ht
      have hmem : (t : ℂ) * z₀ ∈ U := hseg_cb z₀ (Metric.mem_closedBall_self hε.le) t ht
      have hdH : HasDerivAt H (deriv H ((t : ℂ) * z₀)) ((t : ℂ) * z₀) :=
        (hH.differentiableAt (hU.mem_nhds hmem)).hasDerivAt
      have hd_comp : HasDerivAt (fun s : ℝ ↦ H ((s : ℂ) * z₀))
          (z₀ • deriv H ((t : ℂ) * z₀)) t := by
        simpa only [zero_add] using hasDerivAt_comp_affine_ofReal (a := 0) (b := z₀)
          (by simpa using hdH)
      refine ((hasDerivAt_id t).smul hd_comp).congr_deriv ?_
      dsimp [F']; rw [one_smul, add_comm, ← smul_assoc, Complex.real_smul]
    have hF'_int : IntervalIntegrable (F' z₀) volume 0 1 := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
      have hcont : ContinuousOn (F' z₀) (Icc (0 : ℝ) 1) := by
        have h1 : ContinuousOn (fun t : ℝ ↦ H ((t : ℂ) * z₀)) (Icc (0 : ℝ) 1) :=
          hH_cont.comp (continuousOn_ray z₀)
            fun t ht ↦ hseg_cb z₀ (Metric.mem_closedBall_self hε.le) t ht
        have h2 : ContinuousOn (fun t : ℝ ↦ ((t : ℂ) * z₀) • deriv H ((t : ℂ) * z₀))
            (Icc (0 : ℝ) 1) :=
          (continuousOn_ray z₀).smul
            (hH_deriv_cont.comp (continuousOn_ray z₀)
              fun t ht ↦ hseg_cb z₀ (Metric.mem_closedBall_self hε.le) t ht)
        exact h1.add h2
      exact hcont.integrableOn_Icc.mono_set Ioc_subset_Icc_self
    have heq := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht ↦ by
      rw [uIcc_of_le zero_le_one] at ht; exact hG_deriv t ht) hF'_int
    simpa [G] using heq
  simpa only [hftc] using hmain

private lemma complex_sturmLiouville_ivp_picard {r αlb Mβ Mg : ℝ}
    (hr : 0 < r) (hαlb : 0 < αlb) (hMβ : 0 ≤ Mβ) (_hMg : 0 ≤ Mg)
    {α_ext β_ext g_ext : ℂ → ℂ}
    (hα : DifferentiableOn ℂ α_ext (stripDomain r))
    (hβ : DifferentiableOn ℂ β_ext (stripDomain r))
    (hg : DifferentiableOn ℂ g_ext (stripDomain r))
    (hα_lb : ∀ z ∈ stripDomain r, αlb ≤ ‖α_ext z‖)
    (hβ_ub : ∀ z ∈ stripDomain r, ‖β_ext z‖ ≤ Mβ)
    (hg_ub : ∀ z ∈ stripDomain r, ‖g_ext z‖ ≤ Mg)
    (w₀ v₀ : ℂ) :
    ∃ Y : ℂ → ℂ × ℂ,
      DifferentiableOn ℂ Y (stripDomain r) ∧
      Y 0 = (w₀, v₀) ∧
      ∀ z ∈ stripDomain r,
        HasDerivAt Y ((Y z).2 / α_ext z, β_ext z * (Y z).1 - g_ext z) z := by
  let U := stripDomain r
  have hU_open : IsOpen U := isOpen_stripDomain r
  have hU_conv : Convex ℝ U := convex_stripDomain r
  have h0 : (0 : ℂ) ∈ U := zero_mem_stripDomain hr
  have hseg : ∀ z ∈ U, ∀ t ∈ Icc (0 : ℝ) 1, (t : ℂ) * z ∈ U := fun z hz t ht ↦ by
    have : (t : ℂ) * z = (1 - t) • (0 : ℂ) + t • z := by simp [Complex.real_smul]
    rw [this]; exact hU_conv h0 hz (sub_nonneg.mpr ht.2) ht.1 (by ring)
  let F : ℂ → ℂ × ℂ → ℂ × ℂ := fun z y ↦ (y.2 / α_ext z, β_ext z * y.1 - g_ext z)
  set MF : ℝ := max (1 / αlb) Mβ
  have hMF_nn : 0 ≤ MF := le_max_of_le_right hMβ
  have hF_lip : ∀ z ∈ U, ∀ y₁ y₂ : ℂ × ℂ, ‖F z y₁ - F z y₂‖ ≤ MF * ‖y₁ - y₂‖ := by
    intro z hz y₁ y₂
    have hdiff : F z y₁ - F z y₂ =
        ((y₁.2 - y₂.2) / α_ext z, β_ext z * (y₁.1 - y₂.1)) := by
      ext <;> simp [F] <;> ring
    rw [hdiff, Prod.norm_def]
    refine max_le ?_ ?_
    · rw [norm_div]
      calc ‖y₁.2 - y₂.2‖ / ‖α_ext z‖ ≤ ‖y₁.2 - y₂.2‖ / αlb :=
            div_le_div_of_nonneg_left (norm_nonneg _) hαlb (hα_lb z hz)
        _ = (1 / αlb) * ‖y₁.2 - y₂.2‖ := by ring
        _ ≤ MF * max ‖y₁.1 - y₂.1‖ ‖y₁.2 - y₂.2‖ :=
            mul_le_mul (le_max_left _ _) (le_max_right _ _) (norm_nonneg _) hMF_nn
    · rw [norm_mul]
      calc ‖β_ext z‖ * ‖y₁.1 - y₂.1‖ ≤ Mβ * ‖y₁.1 - y₂.1‖ :=
            mul_le_mul_of_nonneg_right (hβ_ub z hz) (norm_nonneg _)
        _ ≤ MF * max ‖y₁.1 - y₂.1‖ ‖y₁.2 - y₂.2‖ :=
            mul_le_mul (le_max_right _ _) (le_max_left _ _) (norm_nonneg _) hMF_nn
  set C₀ : ℝ := max (‖v₀‖ / αlb) (Mβ * ‖w₀‖ + Mg)
  have hF_base : ∀ z ∈ U, ‖F z (w₀, v₀)‖ ≤ C₀ := by
    intro z hz
    rw [Prod.norm_def]; dsimp [F]
    refine max_le ?_ ?_
    · rw [norm_div]
      exact (div_le_div_of_nonneg_left (norm_nonneg _) hαlb (hα_lb z hz)).trans (le_max_left _ _)
    · calc ‖β_ext z * w₀ - g_ext z‖ ≤ ‖β_ext z‖ * ‖w₀‖ + ‖g_ext z‖ :=
            (norm_sub_le _ _).trans (by rw [norm_mul])
        _ ≤ Mβ * ‖w₀‖ + Mg := add_le_add
            (mul_le_mul_of_nonneg_right (hβ_ub z hz) (norm_nonneg _)) (hg_ub z hz)
        _ ≤ C₀ := le_max_right _ _
  have hF_diff : ∀ {Y : ℂ → ℂ × ℂ}, DifferentiableOn ℂ Y U →
      DifferentiableOn ℂ (fun z ↦ F z (Y z)) U := by
    intro Y hY
    have h1 : DifferentiableOn ℂ (fun z ↦ (Y z).2 / α_ext z) U :=
      (differentiable_snd.comp_differentiableOn hY).div hα fun z hz ↦ by
        have := hα_lb z hz; exact norm_pos_iff.mp (lt_of_lt_of_le hαlb this)
    have h2 : DifferentiableOn ℂ (fun z ↦ β_ext z * (Y z).1 - g_ext z) U :=
      (hβ.mul (differentiable_fst.comp_differentiableOn hY)).sub hg
    exact h1.prodMk h2
  have hF_ray_cont : ∀ {Y : ℂ → ℂ × ℂ} {z : ℂ}, z ∈ U → DifferentiableOn ℂ Y U →
      ContinuousOn (fun t : ℝ ↦ z • F ((t : ℂ) * z) (Y ((t : ℂ) * z))) (Icc (0 : ℝ) 1) := by
    intro Y z hz hY
    have hFY : ContinuousOn (fun w ↦ F w (Y w)) U := (hF_diff hY).continuousOn
    exact (continuousOn_const (c := z)).smul
      (hFY.comp (continuousOn_ray z) fun t ht ↦ hseg z hz t ht)
  let step : (ℂ → ℂ × ℂ) → (ℂ → ℂ × ℂ) := fun Y z ↦
    (w₀, v₀) + ∫ t in (0 : ℝ)..1, z • F ((t : ℂ) * z) (Y ((t : ℂ) * z))
  let seq : ℕ → ℂ → ℂ × ℂ := Nat.rec (fun _ ↦ (w₀, v₀)) (fun _ Y ↦ step Y)
  have hseq_diff : ∀ k : ℕ, DifferentiableOn ℂ (seq k) U := by
    intro k
    induction k with
    | zero => exact differentiableOn_const _
    | succ k ih =>
      intro z hz
      exact ((hasDerivAt_ray_integral hU_open hU_conv h0 (hF_diff ih) hz).const_add
        (w₀, v₀)).differentiableAt.differentiableWithinAt
  have hseq_bound : ∀ k : ℕ, ∀ z ∈ U,
      ‖seq (k + 1) z - seq k z‖ ≤ C₀ * MF ^ k * ‖z‖ ^ (k + 1) / ((k + 1).factorial : ℝ) := by
    intro k
    induction k with
    | zero =>
      intro z hz
      change ‖(w₀, v₀) + (∫ t in (0 : ℝ)..1, z • F ((t : ℂ) * z) (w₀, v₀)) - (w₀, v₀)‖ ≤ _
      rw [add_sub_cancel_left]
      have hint_le : ‖∫ t in (0 : ℝ)..1, z • F ((t : ℂ) * z) (w₀, v₀)‖ ≤
          ∫ _ in (0 : ℝ)..1, ‖z‖ * C₀ := by
        refine (intervalIntegral.norm_integral_le_integral_norm zero_le_one).trans ?_
        have hcont : ContinuousOn (fun t : ℝ ↦ ‖z • F ((t : ℂ) * z) (w₀, v₀)‖) (Icc (0 : ℝ) 1) :=
          (hF_ray_cont hz (differentiableOn_const (w₀, v₀))).norm
        refine intervalIntegral.integral_mono_on zero_le_one
          (hcont.intervalIntegrable_of_Icc zero_le_one) intervalIntegrable_const fun t ht ↦ ?_
        rw [norm_smul]
        exact mul_le_mul_of_nonneg_left (hF_base ((t : ℂ) * z) (hseg z hz t ht)) (norm_nonneg _)
      simpa using hint_le.trans (by simp [mul_comm])
    | succ k ih =>
      intro z hz
      have hsub_eq : seq (k + 2) z - seq (k + 1) z =
          ∫ t in (0 : ℝ)..1,
            z • (F ((t : ℂ) * z) (seq (k + 1) ((t : ℂ) * z)) -
              F ((t : ℂ) * z) (seq k ((t : ℂ) * z))) := by
        change ((w₀, v₀) + ∫ t in (0 : ℝ)..1, z • F ((t : ℂ) * z) (seq (k + 1) ((t : ℂ) * z))) -
            ((w₀, v₀) + ∫ t in (0 : ℝ)..1, z • F ((t : ℂ) * z) (seq k ((t : ℂ) * z))) = _
        have hi1 : IntervalIntegrable
            (fun t : ℝ ↦ z • F ((t : ℂ) * z) (seq (k + 1) ((t : ℂ) * z))) volume 0 1 :=
          (hF_ray_cont hz (hseq_diff (k + 1))).intervalIntegrable_of_Icc zero_le_one
        have hi2 : IntervalIntegrable
            (fun t : ℝ ↦ z • F ((t : ℂ) * z) (seq k ((t : ℂ) * z))) volume 0 1 :=
          (hF_ray_cont hz (hseq_diff k)).intervalIntegrable_of_Icc zero_le_one
        rw [add_sub_add_left_eq_sub, ← intervalIntegral.integral_sub hi1 hi2]
        refine intervalIntegral.integral_congr fun t _ ↦ by rw [smul_sub]
      rw [hsub_eq]
      set A : ℝ := ‖z‖ * MF * C₀ * MF ^ k * ‖z‖ ^ (k + 1) / ((k + 1).factorial : ℝ)
      have hcont_n : ContinuousOn (fun t : ℝ ↦
          ‖z • (F ((t : ℂ) * z) (seq (k + 1) ((t : ℂ) * z)) -
            F ((t : ℂ) * z) (seq k ((t : ℂ) * z)))‖) (Icc (0 : ℝ) 1) := by
        have hsub_c : ContinuousOn (fun t : ℝ ↦
            z • F ((t : ℂ) * z) (seq (k + 1) ((t : ℂ) * z)) -
              z • F ((t : ℂ) * z) (seq k ((t : ℂ) * z))) (Icc (0 : ℝ) 1) :=
          (hF_ray_cont hz (hseq_diff (k + 1))).sub (hF_ray_cont hz (hseq_diff k))
        exact hsub_c.norm.congr fun t _ ↦ by rw [smul_sub]
      have hint_le : ‖∫ t in (0 : ℝ)..1, z • (F ((t : ℂ) * z) (seq (k + 1) ((t : ℂ) * z)) -
            F ((t : ℂ) * z) (seq k ((t : ℂ) * z)))‖ ≤
          ∫ t in (0 : ℝ)..1, A * t ^ (k + 1) := by
        refine (intervalIntegral.norm_integral_le_integral_norm zero_le_one).trans ?_
        refine intervalIntegral.integral_mono_on zero_le_one
          (hcont_n.intervalIntegrable_of_Icc zero_le_one)
          ((continuousOn_const.mul (continuousOn_pow (k + 1))).intervalIntegrable_of_Icc
            zero_le_one) fun t ht ↦ ?_
        rw [norm_smul]
        have htz := hseg z hz t ht
        have hl := hF_lip ((t : ℂ) * z) htz (seq (k + 1) ((t : ℂ) * z)) (seq k ((t : ℂ) * z))
        have hih := ih ((t : ℂ) * z) htz
        have htz_norm : ‖(t : ℂ) * z‖ = t * ‖z‖ := by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
        rw [htz_norm, mul_pow] at hih
        calc ‖z‖ * ‖F ((t : ℂ) * z) (seq (k + 1) ((t : ℂ) * z)) -
              F ((t : ℂ) * z) (seq k ((t : ℂ) * z))‖
            ≤ ‖z‖ * (MF * ‖seq (k + 1) ((t : ℂ) * z) - seq k ((t : ℂ) * z)‖) := by gcongr
          _ ≤ ‖z‖ * (MF * (C₀ * MF ^ k * (t ^ (k + 1) * ‖z‖ ^ (k + 1)) /
                ((k + 1).factorial : ℝ))) := by gcongr
          _ = A * t ^ (k + 1) := by dsimp [A]; ring
      have heval : ∫ t in (0 : ℝ)..1, A * t ^ (k + 1) =
          C₀ * MF ^ (k + 1) * ‖z‖ ^ (k + 2) / ((k + 2).factorial : ℝ) := by
        have hk2 : (0 : ℝ) < ((k + 2 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos _)
        have hpow_int : ∫ t in (0 : ℝ)..1, t ^ (k + 1) = 1 / ((k + 2 : ℕ) : ℝ) := by
          have hd : ∀ t ∈ uIcc (0 : ℝ) 1,
              HasDerivAt (fun s : ℝ ↦ s ^ (k + 2) / ((k + 2 : ℕ) : ℝ)) (t ^ (k + 1)) t := by
            intro t _
            convert (hasDerivAt_pow (k + 2) t).div_const ((k + 2 : ℕ) : ℝ) using 1
            exact (mul_div_cancel_left₀ _ hk2.ne').symm
          rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
            ((continuousOn_pow (k + 1)).intervalIntegrable_of_Icc zero_le_one)]
          simp [zero_pow (Nat.succ_ne_zero (k + 1))]
        rw [intervalIntegral.integral_const_mul, hpow_int, Nat.factorial_succ (k + 1)]
        dsimp [A]; push_cast
        have hfac : (0 : ℝ) < ((k + 1).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
        field_simp [hfac.ne', hk2.ne']; ring
      exact hint_le.trans_eq heval
  set R_u : ℝ := r + 1
  let u : ℕ → ℝ := fun k ↦ C₀ * R_u * (MF * R_u) ^ k / (k.factorial : ℝ)
  have hu : Summable u := by
    have : u = fun k ↦ (C₀ * R_u) * ((MF * R_u) ^ k / (k.factorial : ℝ)) := by
      ext k; dsimp [u]; ring
    rw [this]
    exact (Real.summable_pow_div_factorial (MF * R_u)).mul_left (C₀ * R_u)
  have hdiff_unif : ∀ (k : ℕ) (z : ℂ), z ∈ U → ‖seq (k + 1) z - seq k z‖ ≤ u k := by
    intro k z hz
    have hz_u : ‖z‖ ≤ R_u := by
      have h1 := norm_le_norm_sub_projI_add_one z
      have h2 : ‖z - (projI z : ℂ)‖ < r := hz
      linarith
    have hfac_le : ((k.factorial : ℝ)) ≤ ((k + 1).factorial : ℝ) := by
      exact_mod_cast Nat.factorial_le (Nat.le_succ k)
    calc ‖seq (k + 1) z - seq k z‖
        ≤ C₀ * MF ^ k * ‖z‖ ^ (k + 1) / ((k + 1).factorial : ℝ) := hseq_bound k z hz
      _ ≤ C₀ * MF ^ k * R_u ^ (k + 1) / (k.factorial : ℝ) := by gcongr
      _ = u k := by dsimp [u]; rw [pow_succ', mul_pow]; ring
  let Y : ℂ → ℂ × ℂ := fun z ↦ (w₀, v₀) + ∑' k : ℕ, (seq (k + 1) z - seq k z)
  have hY_diff : DifferentiableOn ℂ Y U := by
    refine (differentiableOn_const _).add ?_
    exact Complex.differentiableOn_tsum_of_summable_norm hu
      (fun k ↦ (hseq_diff (k + 1)).sub (hseq_diff k)) hU_open hdiff_unif
  have htele : ∀ (z : ℂ) (M : ℕ),
      seq M z - (w₀, v₀) = ∑ k ∈ Finset.range M, (seq (k + 1) z - seq k z) := by
    intro z M
    induction M with
    | zero => change (w₀, v₀) - (w₀, v₀) = _; simp
    | succ M ih => rw [Finset.sum_range_succ, ← ih]; abel
  have hY_tend : ∀ z ∈ U, Tendsto (fun N : ℕ ↦ seq N z) atTop (𝓝 (Y z)) := by
    intro z hz
    have hsum_z : Summable (fun k : ℕ ↦ seq (k + 1) z - seq k z) :=
      Summable.of_norm_bounded hu (fun k ↦ hdiff_unif k z hz)
    have ht := (hsum_z.hasSum.tendsto_sum_nat).const_add (w₀, v₀)
    refine ht.congr fun N ↦ ?_
    rw [← htele z N]; abel
  have hY_unif : ∀ N : ℕ, ∀ z ∈ U, ‖seq N z - Y z‖ ≤ ∑' k : ℕ, u (k + N) := by
    intro N z hz
    have hsum_z : Summable (fun k : ℕ ↦ seq (k + 1) z - seq k z) :=
      Summable.of_norm_bounded hu (fun k ↦ hdiff_unif k z hz)
    have hsum_shift : Summable (fun k : ℕ ↦ seq (k + N + 1) z - seq (k + N) z) :=
      (summable_nat_add_iff N).mpr hsum_z
    have hu_shift : Summable (fun k : ℕ ↦ u (k + N)) := (summable_nat_add_iff N).mpr hu
    have hrem : Y z - seq N z = ∑' k : ℕ, (seq (k + N + 1) z - seq (k + N) z) := by
      have hts := hsum_z.sum_add_tsum_nat_add N
      rw [← htele z N] at hts
      dsimp [Y]
      calc (w₀, v₀) + ∑' k : ℕ, (seq (k + 1) z - seq k z) - seq N z
          = (∑' k : ℕ, (seq (k + 1) z - seq k z)) - (seq N z - (w₀, v₀)) := by abel
        _ = ∑' k : ℕ, (seq (k + N + 1) z - seq (k + N) z) := by rw [← hts]; abel
    rw [norm_sub_rev, hrem]
    calc ‖∑' k : ℕ, (seq (k + N + 1) z - seq (k + N) z)‖
        ≤ ∑' k : ℕ, ‖seq (k + N + 1) z - seq (k + N) z‖ :=
          norm_tsum_le_tsum_norm hsum_shift.norm
      _ ≤ ∑' k : ℕ, u (k + N) :=
          Summable.tsum_le_tsum (fun k ↦ hdiff_unif (k + N) z hz) hsum_shift.norm hu_shift
  have hY_eq : ∀ z ∈ U, Y z = step Y z := by
    intro z hz
    have hlim_lhs : Tendsto (fun N : ℕ ↦ seq (N + 1) z) atTop (𝓝 (Y z)) :=
      (hY_tend z hz).comp (tendsto_add_atTop_nat 1)
    have hlim_rhs : Tendsto (fun N : ℕ ↦ step (seq N) z) atTop (𝓝 (step Y z)) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      have hbound : ∀ N : ℕ, ‖step (seq N) z - step Y z‖ ≤ ‖z‖ * MF * ∑' k : ℕ, u (k + N) := by
        intro N
        dsimp [step]
        rw [add_sub_add_left_eq_sub]
        have hi1 : IntervalIntegrable (fun t : ℝ ↦ z • F ((t : ℂ) * z) (seq N ((t : ℂ) * z)))
            volume 0 1 :=
          (hF_ray_cont hz (hseq_diff N)).intervalIntegrable_of_Icc zero_le_one
        have hi2 : IntervalIntegrable (fun t : ℝ ↦ z • F ((t : ℂ) * z) (Y ((t : ℂ) * z)))
            volume 0 1 :=
          (hF_ray_cont hz hY_diff).intervalIntegrable_of_Icc zero_le_one
        rw [← intervalIntegral.integral_sub hi1 hi2]
        have heq_sub : (fun t : ℝ ↦
            z • F ((t : ℂ) * z) (seq N ((t : ℂ) * z)) - z • F ((t : ℂ) * z) (Y ((t : ℂ) * z))) =
            fun t : ℝ ↦ z • (F ((t : ℂ) * z) (seq N ((t : ℂ) * z)) -
              F ((t : ℂ) * z) (Y ((t : ℂ) * z))) := by
          funext t; rw [smul_sub]
        rw [heq_sub]
        refine (intervalIntegral.norm_integral_le_of_norm_le_const
          (C := ‖z‖ * MF * ∑' k : ℕ, u (k + N)) fun t ht ↦ ?_).trans (by simp)
        rw [uIoc_of_le zero_le_one] at ht
        have htz := hseg z hz t (Ioc_subset_Icc_self ht)
        rw [norm_smul]
        calc ‖z‖ * ‖F ((t : ℂ) * z) (seq N ((t : ℂ) * z)) -
              F ((t : ℂ) * z) (Y ((t : ℂ) * z))‖
            ≤ ‖z‖ * (MF * ‖seq N ((t : ℂ) * z) - Y ((t : ℂ) * z)‖) := by
              gcongr; exact hF_lip _ htz _ _
          _ ≤ ‖z‖ * (MF * ∑' k : ℕ, u (k + N)) := by
              gcongr; exact hY_unif N ((t : ℂ) * z) htz
          _ = ‖z‖ * MF * ∑' k : ℕ, u (k + N) := by ring
      have ht_tail : Tendsto (fun N : ℕ ↦ ∑' k : ℕ, u (k + N)) atTop (𝓝 0) :=
        tendsto_sum_nat_add u
      exact squeeze_zero (fun _ ↦ norm_nonneg _) hbound
        (by simpa using ht_tail.const_mul (‖z‖ * MF))
    have hseq_eq : (fun N : ℕ ↦ seq (N + 1) z) = (fun N : ℕ ↦ step (seq N) z) := rfl
    rw [hseq_eq] at hlim_lhs
    exact tendsto_nhds_unique hlim_lhs hlim_rhs
  refine ⟨Y, hY_diff, ?_, ?_⟩
  · have h0_eq := hY_eq 0 h0
    simpa [step] using h0_eq
  · intro z hz
    have hd_step : HasDerivAt (step Y) (F z (Y z)) z :=
      (hasDerivAt_ray_integral hU_open hU_conv h0 (hF_diff hY_diff) hz).const_add (w₀, v₀)
    exact hd_step.congr_of_eventuallyEq ((hU_open.eventually_mem hz).mono fun w hw ↦ hY_eq w hw)

private lemma complex_sturmLiouville_ivp_unique {r αlb Mβ : ℝ}
    (hr : 0 < r) (hαlb : 0 < αlb) (hMβ : 0 ≤ Mβ)
    {α_ext β_ext g_ext : ℂ → ℂ}
    (hα_lb : ∀ z ∈ stripDomain r, αlb ≤ ‖α_ext z‖)
    (hβ_ub : ∀ z ∈ stripDomain r, ‖β_ext z‖ ≤ Mβ)
    {Y₁ Y₂ : ℂ → ℂ × ℂ}
    (hY₁_0 : Y₁ 0 = Y₂ 0)
    (hY₁ : ∀ z ∈ stripDomain r,
      HasDerivAt Y₁ ((Y₁ z).2 / α_ext z, β_ext z * (Y₁ z).1 - g_ext z) z)
    (hY₂ : ∀ z ∈ stripDomain r,
      HasDerivAt Y₂ ((Y₂ z).2 / α_ext z, β_ext z * (Y₂ z).1 - g_ext z) z)
    {z : ℂ} (hz : z ∈ stripDomain r) : Y₁ z = Y₂ z := by
  let U := stripDomain r
  have hU_conv : Convex ℝ U := convex_stripDomain r
  have h0 : (0 : ℂ) ∈ U := zero_mem_stripDomain hr
  have hseg : ∀ t ∈ Icc (0 : ℝ) 1, (t : ℂ) * z ∈ U := fun t ht ↦ by
    have : (t : ℂ) * z = (1 - t) • (0 : ℂ) + t • z := by simp [Complex.real_smul]
    rw [this]; exact hU_conv h0 hz (sub_nonneg.mpr ht.2) ht.1 (by ring)
  set MF : ℝ := max (1 / αlb) Mβ
  have hMF_nn : 0 ≤ MF := le_max_of_le_right hMβ
  let D : ℝ → ℂ × ℂ := fun t ↦ Y₁ ((t : ℂ) * z) - Y₂ ((t : ℂ) * z)
  let D' : ℝ → ℂ × ℂ := fun t ↦
    z • (((Y₁ ((t : ℂ) * z)).2 - (Y₂ ((t : ℂ) * z)).2) / α_ext ((t : ℂ) * z),
      β_ext ((t : ℂ) * z) * ((Y₁ ((t : ℂ) * z)).1 - (Y₂ ((t : ℂ) * z)).1))
  have hD_deriv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt D (D' t) t := by
    intro t ht
    have htz := hseg t ht
    have hd1 : HasDerivAt (fun s : ℝ ↦ Y₁ ((s : ℂ) * z))
        (z • ((Y₁ ((t : ℂ) * z)).2 / α_ext ((t : ℂ) * z),
          β_ext ((t : ℂ) * z) * (Y₁ ((t : ℂ) * z)).1 - g_ext ((t : ℂ) * z))) t := by
      simpa only [zero_add] using hasDerivAt_comp_affine_ofReal (a := 0) (b := z)
        (by simpa using hY₁ ((t : ℂ) * z) htz)
    have hd2 : HasDerivAt (fun s : ℝ ↦ Y₂ ((s : ℂ) * z))
        (z • ((Y₂ ((t : ℂ) * z)).2 / α_ext ((t : ℂ) * z),
          β_ext ((t : ℂ) * z) * (Y₂ ((t : ℂ) * z)).1 - g_ext ((t : ℂ) * z))) t := by
      simpa only [zero_add] using hasDerivAt_comp_affine_ofReal (a := 0) (b := z)
        (by simpa using hY₂ ((t : ℂ) * z) htz)
    refine (hd1.sub hd2).congr_deriv ?_
    dsimp [D']; ext <;> simp <;> ring
  have hD_cont : ContinuousOn D (Icc (0 : ℝ) 1) :=
    fun t ht ↦ (hD_deriv t ht).continuousAt.continuousWithinAt
  have hD_bound : ∀ t ∈ Ico (0 : ℝ) 1, ‖D' t‖ ≤ (‖z‖ * MF) * ‖D t‖ := by
    intro t ht
    have htz := hseg t (Ico_subset_Icc_self ht)
    have hns : ‖D' t‖ = ‖z‖ * ‖(((Y₁ ((t : ℂ) * z)).2 - (Y₂ ((t : ℂ) * z)).2) /
        α_ext ((t : ℂ) * z),
        β_ext ((t : ℂ) * z) * ((Y₁ ((t : ℂ) * z)).1 - (Y₂ ((t : ℂ) * z)).1))‖ :=
      norm_smul z _
    rw [hns, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    dsimp [D]; rw [Prod.norm_def]
    refine max_le ?_ ?_
    · rw [norm_div]
      calc ‖(Y₁ ((t : ℂ) * z)).2 - (Y₂ ((t : ℂ) * z)).2‖ / ‖α_ext ((t : ℂ) * z)‖
          ≤ ‖(Y₁ ((t : ℂ) * z)).2 - (Y₂ ((t : ℂ) * z)).2‖ / αlb :=
            div_le_div_of_nonneg_left (norm_nonneg _) hαlb (hα_lb _ htz)
        _ = (1 / αlb) * ‖(Y₁ ((t : ℂ) * z)).2 - (Y₂ ((t : ℂ) * z)).2‖ := by ring
        _ ≤ MF * ‖Y₁ ((t : ℂ) * z) - Y₂ ((t : ℂ) * z)‖ := by
            rw [Prod.norm_def]; exact mul_le_mul (le_max_left _ _) (le_max_right _ _)
              (norm_nonneg _) hMF_nn
    · rw [norm_mul]
      calc ‖β_ext ((t : ℂ) * z)‖ * ‖(Y₁ ((t : ℂ) * z)).1 - (Y₂ ((t : ℂ) * z)).1‖
          ≤ Mβ * ‖(Y₁ ((t : ℂ) * z)).1 - (Y₂ ((t : ℂ) * z)).1‖ :=
            mul_le_mul_of_nonneg_right (hβ_ub _ htz) (norm_nonneg _)
        _ ≤ MF * ‖Y₁ ((t : ℂ) * z) - Y₂ ((t : ℂ) * z)‖ := by
            rw [Prod.norm_def]; exact mul_le_mul (le_max_right _ _) (le_max_left _ _)
              (norm_nonneg _) hMF_nn
  have hD0 : D 0 = 0 := by simp [D, hY₁_0]
  have hzero := eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right hD_cont
    (fun t ht ↦ (hD_deriv t (Ico_subset_Icc_self ht)).hasDerivWithinAt) hD0 hD_bound
    1 (right_mem_Icc.mpr zero_le_one)
  simpa [D, sub_eq_zero] using hzero

/-- Global holomorphic continuation on `stripDomain R₀` of any smooth real Sturm-Liouville
solution `w` on $[0, 1]$ whenever `α_ext, β_ext, g_ext` are holomorphic on `stripDomain R₀` with
`α_ext ≠ 0`. -/
theorem exists_complex_sturmLiouville_ext {R₀ : ℝ} (hR₀ : 0 < R₀)
    {α β g w : ℝ → ℝ}
    (hα : ContDiffOn ℝ ⊤ α (Icc (0 : ℝ) 1)) (hβ : ContDiffOn ℝ ⊤ β (Icc (0 : ℝ) 1))
    (hg : ContDiffOn ℝ ⊤ g (Icc (0 : ℝ) 1)) (hw : ContDiffOn ℝ ⊤ w (Icc (0 : ℝ) 1))
    (hα_pos : ∀ x ∈ Icc (0 : ℝ) 1, 0 < α x)
    (hode : ∀ x ∈ Ioo (0 : ℝ) 1, SturmLiouvilleOp α β w x = g x)
    {α_ext β_ext g_ext : ℂ → ℂ}
    (hα_ext : DifferentiableOn ℂ α_ext (stripDomain R₀))
    (hβ_ext : DifferentiableOn ℂ β_ext (stripDomain R₀))
    (hg_ext : DifferentiableOn ℂ g_ext (stripDomain R₀))
    (hα_ne : ∀ z ∈ stripDomain R₀, α_ext z ≠ 0)
    (hα_eq : ∀ x ∈ Icc (0 : ℝ) 1, α_ext (x : ℂ) = (α x : ℂ))
    (hβ_eq : ∀ x ∈ Icc (0 : ℝ) 1, β_ext (x : ℂ) = (β x : ℂ))
    (hg_eq : ∀ x ∈ Icc (0 : ℝ) 1, g_ext (x : ℂ) = (g x : ℂ)) :
    ∃ W V : ℂ → ℂ,
      DifferentiableOn ℂ W (stripDomain R₀) ∧
      DifferentiableOn ℂ V (stripDomain R₀) ∧
      (∀ z ∈ stripDomain R₀, HasDerivAt W (V z / α_ext z) z) ∧
      (∀ z ∈ stripDomain R₀, HasDerivAt V (β_ext z * W z - g_ext z) z) ∧
      (∀ x ∈ Icc (0 : ℝ) 1, W (x : ℂ) = (w x : ℂ) ∧
        V (x : ℂ) = ((α x * derivWithin w (Icc (0 : ℝ) 1) x : ℝ) : ℂ)) := by
  let s := Icc (0 : ℝ) 1
  let w₀ : ℂ := (w 0 : ℂ)
  let v₀ : ℂ := ((α 0 * derivWithin w s 0 : ℝ) : ℂ)
  have hsub_bounds : ∀ r : ℝ, 0 < r → r < R₀ →
      ∃ αlb Mβ Mg : ℝ, 0 < αlb ∧ 0 ≤ Mβ ∧ 0 ≤ Mg ∧
        (∀ z ∈ stripDomain r, αlb ≤ ‖α_ext z‖) ∧
        (∀ z ∈ stripDomain r, ‖β_ext z‖ ≤ Mβ) ∧
        (∀ z ∈ stripDomain r, ‖g_ext z‖ ≤ Mg) := by
    intro r hr hrR
    have hcomp := isCompact_closure_stripDomain r
    have hcl_sub : closure (stripDomain r) ⊆ stripDomain R₀ := closure_stripDomain_subset hrR
    have hne : (closure (stripDomain r)).Nonempty :=
      ⟨0, subset_closure (zero_mem_stripDomain hr)⟩
    obtain ⟨z₁, hz₁, hmin_α⟩ := hcomp.exists_isMinOn hne (hα_ext.continuousOn.mono hcl_sub).norm
    obtain ⟨z₂, _, hmax_β⟩ := hcomp.exists_isMaxOn hne (hβ_ext.continuousOn.mono hcl_sub).norm
    obtain ⟨z₃, _, hmax_g⟩ := hcomp.exists_isMaxOn hne (hg_ext.continuousOn.mono hcl_sub).norm
    refine ⟨‖α_ext z₁‖, ‖β_ext z₂‖, ‖g_ext z₃‖,
      norm_pos_iff.mpr (hα_ne z₁ (hcl_sub hz₁)), norm_nonneg _, norm_nonneg _,
      fun z hz ↦ hmin_α (subset_closure hz),
      fun z hz ↦ hmax_β (subset_closure hz),
      fun z hz ↦ hmax_g (subset_closure hz)⟩
  have hex_r : ∀ r : ℝ, 0 < r → r < R₀ →
      ∃ Y : ℂ → ℂ × ℂ,
        DifferentiableOn ℂ Y (stripDomain r) ∧
        Y 0 = (w₀, v₀) ∧
        ∀ z ∈ stripDomain r,
          HasDerivAt Y ((Y z).2 / α_ext z, β_ext z * (Y z).1 - g_ext z) z := by
    intro r hr hrR
    obtain ⟨αlb, Mβ, Mg, hαlb, hMβ, hMg, h1, h2, h3⟩ := hsub_bounds r hr hrR
    exact complex_sturmLiouville_ivp_picard hr hαlb hMβ hMg
      (hα_ext.mono (stripDomain_mono hrR.le))
      (hβ_ext.mono (stripDomain_mono hrR.le))
      (hg_ext.mono (stripDomain_mono hrR.le)) h1 h2 h3 w₀ v₀
  classical
  let rad : ℂ → ℝ := fun z ↦ (‖z - (projI z : ℂ)‖ + R₀) / 2
  have hrad_mem : ∀ z ∈ stripDomain R₀, 0 < rad z ∧ rad z < R₀ ∧ z ∈ stripDomain (rad z) := by
    intro z hz
    have hz' : ‖z - (projI z : ℂ)‖ < R₀ := mem_stripDomain_iff R₀ z |>.mp hz
    refine ⟨by dsimp [rad]; linarith [norm_nonneg (z - (projI z : ℂ))],
      by dsimp [rad]; linarith, ?_⟩
    rw [mem_stripDomain_iff]; dsimp [rad]; linarith
  let sol : ∀ r : ℝ, ℂ → ℂ × ℂ := fun r ↦
    if h : 0 < r ∧ r < R₀ then Classical.choose (hex_r r h.1 h.2) else fun _ ↦ 0
  have hsol_spec : ∀ {r : ℝ}, 0 < r → r < R₀ →
      DifferentiableOn ℂ (sol r) (stripDomain r) ∧
      sol r 0 = (w₀, v₀) ∧
      ∀ z ∈ stripDomain r,
        HasDerivAt (sol r) ((sol r z).2 / α_ext z, β_ext z * (sol r z).1 - g_ext z) z := by
    intro r hr hrR
    have hsol_eq : sol r = Classical.choose (hex_r r hr hrR) := by
      dsimp [sol]
      split_ifs with h
      · rfl
      · exact (h ⟨hr, hrR⟩).elim
    rw [hsol_eq]
    exact Classical.choose_spec (hex_r r hr hrR)
  have hsol_agree : ∀ {r₁ r₂ : ℝ}, 0 < r₁ → r₁ < R₀ → 0 < r₂ → r₂ < R₀ →
      ∀ z ∈ stripDomain (min r₁ r₂), sol r₁ z = sol r₂ z := by
    intro r₁ r₂ hr₁ hr₁R hr₂ hr₂R z hz
    have hm : 0 < min r₁ r₂ := lt_min hr₁ hr₂
    have hmR : min r₁ r₂ < R₀ := min_lt_of_left_lt hr₁R
    obtain ⟨αlb, Mβ, _, hαlb, hMβ, _, h1, h2, _⟩ := hsub_bounds (min r₁ r₂) hm hmR
    have hs1 := hsol_spec hr₁ hr₁R
    have hs2 := hsol_spec hr₂ hr₂R
    refine complex_sturmLiouville_ivp_unique hm hαlb hMβ h1 h2 (hs1.2.1.trans hs2.2.1.symm)
      (fun w hw ↦ hs1.2.2 w (stripDomain_mono (min_le_left _ _) hw))
      (fun w hw ↦ hs2.2.2 w (stripDomain_mono (min_le_right _ _) hw)) hz
  let Y : ℂ → ℂ × ℂ := fun z ↦ if z ∈ stripDomain R₀ then sol (rad z) z else 0
  have hY_patch : ∀ z₀ ∈ stripDomain R₀,
      EqOn Y (sol (rad z₀)) (stripDomain (rad z₀)) := by
    intro z₀ hz₀ z hz
    obtain ⟨hr₀, hr₀R, _⟩ := hrad_mem z₀ hz₀
    have hzR : z ∈ stripDomain R₀ := stripDomain_mono hr₀R.le hz
    obtain ⟨hrz, hrzR, hzz⟩ := hrad_mem z hzR
    have hYz : Y z = sol (rad z) z := by
      dsimp [Y]; exact ite_eq_left_iff.mpr fun h ↦ (h hzR).elim
    rw [hYz]
    have hzm : z ∈ stripDomain (min (rad z) (rad z₀)) := by
      rw [mem_stripDomain_iff] at hz hzz ⊢; exact lt_min hzz hz
    exact hsol_agree hrz hrzR hr₀ hr₀R z hzm
  have hY_deriv : ∀ z ∈ stripDomain R₀,
      HasDerivAt Y ((Y z).2 / α_ext z, β_ext z * (Y z).1 - g_ext z) z := by
    intro z hz
    obtain ⟨hrz, hrzR, hzz⟩ := hrad_mem z hz
    have hs := hsol_spec hrz hrzR
    have hd := hs.2.2 z hzz
    have heq_z : Y z = sol (rad z) z := hY_patch z hz hzz
    rw [← heq_z] at hd
    exact hd.congr_of_eventuallyEq
      (((isOpen_stripDomain (rad z)).eventually_mem hzz).mono fun w hw ↦ hY_patch z hz hw)
  let W : ℂ → ℂ := fun z ↦ (Y z).1
  let V : ℂ → ℂ := fun z ↦ (Y z).2
  have hW_deriv : ∀ z ∈ stripDomain R₀, HasDerivAt W (V z / α_ext z) z :=
    fun z hz ↦ (hY_deriv z hz).fst
  have hV_deriv : ∀ z ∈ stripDomain R₀, HasDerivAt V (β_ext z * W z - g_ext z) z :=
    fun z hz ↦ (hY_deriv z hz).snd
  have hW_diff : DifferentiableOn ℂ W (stripDomain R₀) :=
    fun z hz ↦ (hW_deriv z hz).differentiableAt.differentiableWithinAt
  have hV_diff : DifferentiableOn ℂ V (stripDomain R₀) :=
    fun z hz ↦ (hV_deriv z hz).differentiableAt.differentiableWithinAt
  have hY0 : Y 0 = (w₀, v₀) := by
    have h0R := zero_mem_stripDomain hR₀
    obtain ⟨hr₀, hr₀R, h0_r⟩ := hrad_mem 0 h0R
    rw [hY_patch 0 h0R h0_r, (hsol_spec hr₀ hr₀R).2.1]
  have hreal_match : ∀ x ∈ s, W (x : ℂ) = (w x : ℂ) ∧
      V (x : ℂ) = ((α x * derivWithin w s x : ℝ) : ℂ) := by
    have hode_Icc := sturmLiouville_ode_Icc hα hβ hg hw hode
    let yR : ℝ → ℂ × ℂ := fun x ↦ ((w x : ℂ), ((α x * derivWithin w s x : ℝ) : ℂ))
    let yC : ℝ → ℂ × ℂ := fun x ↦ Y (x : ℂ)
    have hs_uniq : UniqueDiffOn ℝ s := uniqueDiffOn_Icc zero_lt_one
    have hyR_deriv : ∀ x ∈ Ico (0 : ℝ) 1,
        HasDerivWithinAt yR ((yR x).2 / α_ext (x : ℂ),
          β_ext (x : ℂ) * (yR x).1 - g_ext (x : ℂ)) (Ici x) x := by
      intro x hx
      have hx_s : x ∈ s := Ico_subset_Icc_self hx
      have hαx_ne : α x ≠ 0 := (hα_pos x hx_s).ne'
      have hw_d : HasDerivWithinAt (fun t : ℝ ↦ (w t : ℂ))
          ((derivWithin w s x : ℝ) : ℂ) s x :=
        ((hw.of_le (by simp : (1 : ℕ∞ω) ≤ ⊤)).differentiableOn one_ne_zero x
          hx_s).hasDerivWithinAt.ofReal_comp
      have hw_d' : HasDerivWithinAt (fun t : ℝ ↦ (w t : ℂ)) ((yR x).2 / α_ext (x : ℂ)) s x := by
        refine hw_d.congr_deriv ?_
        rw [hα_eq x hx_s]
        dsimp [yR]; push_cast; field_simp [hαx_ne]
      have ha_d : HasDerivWithinAt α (derivWithin α s x) s x :=
        ((hα.of_le (by simp : (1 : ℕ∞ω) ≤ ⊤)).differentiableOn one_ne_zero x
          hx_s).hasDerivWithinAt
      have hw1_d : HasDerivWithinAt (derivWithin w s) (iteratedDerivWithin 2 w s x) s x := by
        simpa [iteratedDerivWithin_one, iteratedDerivWithin_succ] using
          (hw.differentiableOn_iteratedDerivWithin (by simp : (1 : ℕ∞ω) < ⊤) hs_uniq x
            hx_s).hasDerivWithinAt
      have hp_d : HasDerivWithinAt (fun t : ℝ ↦ ((α t * derivWithin w s t : ℝ) : ℂ))
          (β_ext (x : ℂ) * (yR x).1 - g_ext (x : ℂ)) s x := by
        have h1 := ((ha_d.fun_mul hw1_d).congr_deriv (hode_Icc x hx_s)).ofReal_comp
        refine h1.congr_deriv ?_
        rw [hβ_eq x hx_s, hg_eq x hx_s]
        dsimp [yR]; push_cast; ring
      have hyR_s : HasDerivWithinAt yR
          ((yR x).2 / α_ext (x : ℂ), β_ext (x : ℂ) * (yR x).1 - g_ext (x : ℂ)) s x :=
        hw_d'.prodMk hp_d
      exact hyR_s.mono_of_mem_nhdsWithin (mem_nhdsWithin.mpr
        ⟨Iio 1, isOpen_Iio, hx.2, fun t ⟨ht1, ht2⟩ ↦ ⟨hx.1.trans ht2, ht1.le⟩⟩)
    have hyC_deriv : ∀ x ∈ Ico (0 : ℝ) 1,
        HasDerivWithinAt yC ((yC x).2 / α_ext (x : ℂ),
          β_ext (x : ℂ) * (yC x).1 - g_ext (x : ℂ)) (Ici x) x := by
      intro x hx
      have hx_s : x ∈ s := Ico_subset_Icc_self hx
      have hd := hasDerivAt_comp_affine_ofReal (a := 0) (b := 1)
        (by simpa using hY_deriv (x : ℂ) (Icc_subset_stripDomain hR₀ hx_s))
      simpa [yC] using hd.hasDerivWithinAt
    have hcomp := isCompact_Icc (a := (0 : ℝ)) (b := 1)
    have hne_s : s.Nonempty := ⟨0, left_mem_Icc.mpr zero_le_one⟩
    obtain ⟨x₁, hx₁, hmin_α⟩ := hcomp.exists_isMinOn hne_s hα.continuousOn
    obtain ⟨x₂, _, hmax_β⟩ := hcomp.exists_isMaxOn hne_s hβ.continuousOn.norm
    set αlb := α x₁
    set Mβ := ‖β x₂‖
    have hαlb : 0 < αlb := hα_pos x₁ hx₁
    have hMβ : 0 ≤ Mβ := norm_nonneg _
    set MF : ℝ := max (1 / αlb) Mβ
    have hMF_nn : 0 ≤ MF := le_max_of_le_right hMβ
    let D : ℝ → ℂ × ℂ := fun x ↦ yC x - yR x
    let D' : ℝ → ℂ × ℂ := fun x ↦
      (((yC x).2 - (yR x).2) / α_ext (x : ℂ), β_ext (x : ℂ) * ((yC x).1 - (yR x).1))
    have hD_cont : ContinuousOn D s := by
      have hyC_cont : ContinuousOn yC s :=
        (hW_diff.continuousOn.prodMk hV_diff.continuousOn).comp
          Complex.continuous_ofReal.continuousOn (fun x hx ↦ Icc_subset_stripDomain hR₀ hx)
      have hyR_cont : ContinuousOn yR s :=
        (Complex.continuous_ofReal.comp_continuousOn hw.continuousOn).prodMk
          (Complex.continuous_ofReal.comp_continuousOn
            (hα.continuousOn.mul (hw.continuousOn_derivWithin hs_uniq (by simp))))
      exact hyC_cont.sub hyR_cont
    have hD_deriv : ∀ x ∈ Ico (0 : ℝ) 1, HasDerivWithinAt D (D' x) (Ici x) x := fun x hx ↦ by
      refine ((hyC_deriv x hx).sub (hyR_deriv x hx)).congr_deriv ?_
      dsimp [D']; ext <;> simp <;> ring
    have hD_bound : ∀ x ∈ Ico (0 : ℝ) 1, ‖D' x‖ ≤ MF * ‖D x‖ := by
      intro x hx
      have hx_s : x ∈ s := Ico_subset_Icc_self hx
      dsimp [D', D]; rw [Prod.norm_def]
      refine max_le ?_ ?_
      · rw [norm_div, hα_eq x hx_s, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (hα_pos x hx_s)]
        calc ‖(yC x).2 - (yR x).2‖ / α x ≤ ‖(yC x).2 - (yR x).2‖ / αlb :=
              div_le_div_of_nonneg_left (norm_nonneg _) hαlb (hmin_α hx_s)
          _ = (1 / αlb) * ‖(yC x).2 - (yR x).2‖ := by ring
          _ ≤ MF * max ‖(yC x).1 - (yR x).1‖ ‖(yC x).2 - (yR x).2‖ :=
              mul_le_mul (le_max_left _ _) (le_max_right _ _) (norm_nonneg _) hMF_nn
      · rw [norm_mul, hβ_eq x hx_s, Complex.norm_real]
        calc ‖β x‖ * ‖(yC x).1 - (yR x).1‖ ≤ Mβ * ‖(yC x).1 - (yR x).1‖ :=
              mul_le_mul_of_nonneg_right (hmax_β hx_s) (norm_nonneg _)
          _ ≤ MF * max ‖(yC x).1 - (yR x).1‖ ‖(yC x).2 - (yR x).2‖ :=
              mul_le_mul (le_max_right _ _) (le_max_left _ _) (norm_nonneg _) hMF_nn
    have hD0 : D 0 = 0 := by
      dsimp [D, yC, yR]; simp [hY0, w₀, v₀]
    have hzero := eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right
      hD_cont hD_deriv hD0 hD_bound
    intro x hx
    have hDx := sub_eq_zero.mp (hzero x hx)
    exact ⟨congrArg Prod.fst hDx, congrArg Prod.snd hDx⟩
  exact ⟨W, V, hW_diff, hV_diff, hW_deriv, hV_deriv, hreal_match⟩

end

end Papers.arxiv_2311_06849
