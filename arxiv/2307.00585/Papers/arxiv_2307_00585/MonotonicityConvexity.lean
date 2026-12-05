module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Devine, Paschalis Karageorgis,
   "Monotonic convergence of positive radial solutions for general quasilinear elliptic
   systems", arXiv:2307.00585, https://arxiv.org/abs/2307.00585, DOI:
   https://doi.org/10.1088/1361-6544/ad2633. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2307_00585.Defs

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Monotonicity, Nonexistence, and Convexity of Positive Radial Solutions

Formalization of Section 2 of Devine and Karageorgis (`arXiv:2307.00585v1`):
strict positivity of radial derivatives, nonexistence in the supercritical gradient regime
$\alpha \ge p - 1$, second-order differential inequalities, and strict convexity of radial
solutions.

## Main declarations

- `IsRadialInterval`: predicate capturing radial intervals `(0, R)` and `(0, ∞)`.
- `radial_solution_mono` (Lemma 2.1): $u'(r) > 0$ and $v'(r) > 0$ on $I$.
- `radial_solution_deriv2_diff`: automatic differentiability of $u'$ and $v'$ on $I$.
- `radial_solution_nonexistence` (Lemma 2.2): nonexistence of positive radial
  solutions on $(0, R)$ when $\alpha \ge p - 1$.
- `deltaConst`, `u_rpow_div_r_le`, `v_rpow_le`: transformed ODE identities and integral bounds.
- `radial_solution_convex` (Lemma 2.3): two-sided derivative bounds `\eqref{est1}`
  and `\eqref{est2}` and strict convexity of $u$ and $v$.

## Source correspondence

- `main.tex`: Section 2, Lemma 2.1,
  Lemma 2.2, Lemma 2.3, and equations `\eqref{sysrad2}`,
  `\eqref{sysrad3}`, `\eqref{delta}`, `\eqref{bd1}`, `\eqref{bound}`, `\eqref{est1}`, and
  `\eqref{est2}` (`arXiv:2307.00585v1`).

## Formalization Notes

- As noted in `Defs.lean`, when $\alpha > 0$ and $g_3(0) > 0$, a solution $(u, v)$ with $u$
  identically constant and $v$ non-constant satisfies the PDE system with $u' \equiv 0$; the
  non-degeneracy fields `u_nontriv` and `v_nontriv` in `IsRadialSysSolution` rule out flat
  components near the origin.
-/

@[expose] public section

namespace Papers.arxiv_2307_00585

open Filter MeasureTheory Set Topology

/-- A radial interval $I \subseteq (0, \infty)$ closed downward toward $0$ (such as `Ioo 0 R` for
$R > 0$ or `Ioi 0`). -/
def IsRadialInterval (I : Set ℝ) : Prop :=
  I ⊆ Ioi 0 ∧ ∀ r ∈ I, Ioc 0 r ⊆ I

lemma isRadialInterval_Ioo {R : ℝ} : IsRadialInterval (Ioo 0 R) :=
  ⟨Ioo_subset_Ioi_self, fun _ hr _ hx ↦ ⟨hx.1, lt_of_le_of_lt hx.2 hr.2⟩⟩

lemma isRadialInterval_Ioi : IsRadialInterval (Ioi 0) :=
  ⟨Subset.rfl, fun _ _ _ hx ↦ hx.1⟩

private lemma Icc_subset_insert_of_radial {I : Set ℝ} (hI : IsRadialInterval I)
    {r : ℝ} (hr : r ∈ I) : Icc 0 r ⊆ insert 0 I := by
  intro x hx
  rcases eq_or_lt_of_le hx.1 with rfl | hxpos
  · exact mem_insert 0 I
  · exact mem_insert_of_mem 0 (hI.2 r hr ⟨hxpos, hx.2⟩)

private lemma Ioo_subset_of_radial {I : Set ℝ} (hI : IsRadialInterval I)
    {r : ℝ} (hr : r ∈ I) : Ioo 0 r ⊆ I :=
  Ioo_subset_Ioc_self.trans (hI.2 r hr)

private lemma continuous_mul_abs_rpow {p : ℝ} (hp : 1 < p) :
    Continuous (fun y : ℝ ↦ y * |y| ^ (p - 2)) := by
  rw [continuous_iff_continuousAt]
  intro y
  rcases eq_or_ne y 0 with rfl | hy
  · rw [ContinuousAt, zero_mul, tendsto_zero_iff_norm_tendsto_zero]
    have h0 : |(0 : ℝ)| ^ (p - 1) = 0 := by simp [Real.zero_rpow (sub_pos.mpr hp).ne']
    have hlim : Tendsto (fun t : ℝ ↦ |t| ^ (p - 1)) (𝓝 0) (𝓝 (|(0 : ℝ)| ^ (p - 1))) :=
      ((Real.continuous_rpow_const (sub_nonneg.mpr hp.le)).comp continuous_abs).continuousAt
    rw [h0] at hlim
    refine hlim.congr' ?_
    filter_upwards with t
    rcases eq_or_ne t 0 with rfl | ht
    · simp [Real.zero_rpow (sub_pos.mpr hp).ne']
    · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg t) _)]
      refine (?_ : |t| * |t| ^ (p - 2) = |t| ^ (p - 1)).symm
      calc |t| * |t| ^ (p - 2)
          = |t| ^ (1 : ℝ) * |t| ^ (p - 2) := by rw [Real.rpow_one]
        _ = |t| ^ (1 + (p - 2)) := (Real.rpow_add (abs_pos.mpr ht) _ _).symm
        _ = |t| ^ (p - 1) := by ring_nf
  · exact continuousAt_id.mul
      (Real.continuousAt_rpow_const |y| (p - 2) (Or.inl (abs_pos.mpr hy).ne')
        |>.comp continuous_abs.continuousAt)

private lemma continuous_abs_rpow_nonneg {α : ℝ} (hα : 0 ≤ α) :
    Continuous (fun y : ℝ ↦ |y| ^ α) :=
  (Real.continuous_rpow_const hα).comp continuous_abs

private lemma sign_rpow_pos_iff {y q : ℝ} :
    0 < y * |y| ^ (q - 1) ↔ 0 < y := by
  constructor
  · intro h
    by_contra hle
    push Not at hle
    have h1 : y * |y| ^ (q - 1) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hle (Real.rpow_nonneg (abs_nonneg y) _)
    linarith
  · intro hy
    exact mul_pos hy (Real.rpow_pos_of_pos (abs_pos.mpr hy.ne') _)

private lemma integral_pos_of_continuous_nonneg_exists_pos {a b : ℝ} {f : ℝ → ℝ}
    (hab : a < b) (hcont : ContinuousOn f (Icc a b))
    (hnonneg : ∀ x ∈ Ioo a b, 0 ≤ f x) (hex : ∃ x₀ ∈ Ioo a b, 0 < f x₀) :
    0 < ∫ x in a..b, f x := by
  rcases hex with ⟨x₀, hx₀, hf₀⟩
  have hnonneg_icc : ∀ x ∈ Icc a b, 0 ≤ f x := by
    intro x hx
    rcases eq_or_lt_of_le hx.1 with rfl | hxa
    · have hlim : Tendsto f (𝓝[>] a) (𝓝 (f a)) := by
        rw [← nhdsWithin_Ioo_eq_nhdsGT hab]
        exact (hcont a (left_mem_Icc.mpr hab.le)).mono_left
          (nhdsWithin_mono a Ioo_subset_Icc_self)
      refine ge_of_tendsto hlim ?_
      filter_upwards [Ioo_mem_nhdsGT hab] with y hy
      exact hnonneg y hy
    · rcases eq_or_lt_of_le hx.2 with hxb_eq | hxb
      · rw [hxb_eq]
        have hlim : Tendsto f (𝓝[<] b) (𝓝 (f b)) := by
          rw [← nhdsWithin_Ioo_eq_nhdsLT hab]
          exact (hcont b (right_mem_Icc.mpr hab.le)).mono_left
            (nhdsWithin_mono b Ioo_subset_Icc_self)
        refine ge_of_tendsto hlim ?_
        filter_upwards [Ioo_mem_nhdsLT hab] with y hy
        exact hnonneg y hy
      · exact hnonneg x ⟨hxa, hxb⟩
  exact intervalIntegral.integral_pos hab hcont
    (fun x hx ↦ hnonneg_icc x (Ioc_subset_Icc_self hx))
    ⟨x₀, Ioo_subset_Icc_self hx₀, hf₀⟩

private lemma integral_rpow_zero_to {r q : ℝ} (hr : 0 < r) (hq : 0 < q) :
    ∫ s in (0 : ℝ)..r, s ^ q = r ^ (q + 1) / (q + 1) := by
  have hq1 : 0 < q + 1 := by linarith
  have hcont : ContinuousOn (fun s : ℝ ↦ s ^ (q + 1) / (q + 1)) (Icc 0 r) :=
    (Real.continuous_rpow_const hq1.le).continuousOn.div_const _
  have hderiv : ∀ s ∈ Ioo 0 r,
      HasDerivAt (fun t : ℝ ↦ t ^ (q + 1) / (q + 1)) (s ^ q) s := by
    intro s hs
    have hd := (Real.hasDerivAt_rpow_const (Or.inl hs.1.ne') (p := q + 1)).div_const (q + 1)
    convert hd using 1
    have hsub : q + 1 - 1 = q := by ring
    rw [hsub, mul_div_cancel_left₀ _ hq1.ne']
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hr.le hcont hderiv
    ((Real.continuous_rpow_const hq.le).continuousOn.intervalIntegrable_of_Icc hr.le)]
  simp [Real.zero_rpow hq1.ne']

private lemma integral_pow_zero_to {r : ℝ} {k : ℕ} (hr : 0 < r) :
    ∫ s in (0 : ℝ)..r, s ^ k = r ^ (k + 1) / ((k + 1 : ℕ) : ℝ) := by
  have hk1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
  have hcont : ContinuousOn (fun s : ℝ ↦ s ^ (k + 1) / ((k + 1 : ℕ) : ℝ)) (Icc 0 r) :=
    (continuous_pow (k + 1)).continuousOn.div_const _
  have hderiv : ∀ s ∈ Ioo 0 r,
      HasDerivAt (fun t : ℝ ↦ t ^ (k + 1) / ((k + 1 : ℕ) : ℝ)) (s ^ k) s := by
    intro s _
    have hd := (hasDerivAt_pow (k + 1) s).div_const ((k + 1 : ℕ) : ℝ)
    convert hd using 1
    simp only [Nat.add_sub_cancel]
    exact (mul_div_cancel_left₀ _ hk1).symm
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hr.le hcont hderiv
    ((continuous_pow k).continuousOn.intervalIntegrable_of_Icc hr.le)]
  simp [zero_pow (Nat.succ_ne_zero k)]

private lemma v_nonneg_on_Icc {p α : ℝ} {n : ℕ} {f₁ f₂ g₁ g₂ g₃ : ℝ → ℝ}
    {I : Set ℝ} {u v : ℝ → ℝ} (hI : IsRadialInterval I)
    (hsol : IsRadialSysSolution p n α f₁ f₂ g₁ g₂ g₃ I u v) {r : ℝ} (hr : r ∈ I) :
    ∀ s ∈ Icc 0 r, 0 ≤ v s := by
  have hrpos : 0 < r := hI.1 hr
  have hsub := Icc_subset_insert_of_radial hI hr
  intro s hs
  rcases eq_or_lt_of_le hs.1 with rfl | hspos
  · have hlim : Tendsto v (𝓝[>] 0) (𝓝 (v 0)) := by
      rw [← nhdsWithin_Ioo_eq_nhdsGT hrpos]
      exact (hsol.v_cont.mono hsub 0 (left_mem_Icc.mpr hrpos.le)).mono_left
        (nhdsWithin_mono 0 Ioo_subset_Icc_self)
    refine ge_of_tendsto hlim ?_
    filter_upwards [Ioo_mem_nhdsGT hrpos] with y hy
    exact (hsol.v_pos y (Ioo_subset_of_radial hI hr hy)).le
  · exact (hsol.v_pos s (hI.2 r hr ⟨hspos, hs.2⟩)).le

/-- **Lemma 2.1 (Monotonicity)**: under `(B1)`, $p > 1$, $n \ge 2$, and
$\alpha \ge 0$, every non-constant positive radial solution $(u, v)$ on a radial interval $I$
satisfies $u'(r) > 0$ and $v'(r) > 0$ for all $r \in I$. -/
theorem radial_solution_mono {p α : ℝ} {n : ℕ} {f₁ f₂ g₁ g₂ g₃ h₁ h₂ h₃ : ℝ → ℝ}
    {I : Set ℝ} {u v : ℝ → ℝ}
    (hp : 1 < p) (hn : 2 ≤ n) (hα : 0 ≤ α)
    (hb1 : HypB1 f₁ f₂ g₁ g₂ g₃ h₁ h₂ h₃) (hI : IsRadialInterval I) (hI_open : IsOpen I)
    (hsol : IsRadialSysSolution p n α f₁ f₂ g₁ g₂ g₃ I u v) :
    (∀ r ∈ I, 0 < deriv u r) ∧ (∀ r ∈ I, 0 < deriv v r) := by
  have hn1 : 1 ≤ n - 1 := Nat.le_sub_one_of_lt hn
  have hn1_ne : n - 1 ≠ 0 := Nat.ne_of_gt hn1
  have hu_pos_deriv : ∀ r ∈ I, 0 < deriv u r := by
    intro r hr
    have hrpos : 0 < r := hI.1 hr
    have hsub := Icc_subset_insert_of_radial hI hr
    let Φ : ℝ → ℝ := fun s ↦ s ^ (n - 1) * (deriv u s * |deriv u s| ^ (p - 2))
    let rhs : ℝ → ℝ := fun s ↦ s ^ (n - 1) * f₁ s * g₁ (v s) * |deriv u s| ^ α
    have hΦ_cont : ContinuousOn Φ (Icc 0 r) :=
      (continuous_pow (n - 1)).continuousOn.mul
        ((continuous_mul_abs_rpow hp).comp_continuousOn (hsol.u_deriv_cont.mono hsub))
    have hv_nonneg := v_nonneg_on_Icc hI hsol hr
    have hrhs_cont : ContinuousOn rhs (Icc 0 r) := by
      refine ((((continuous_pow (n - 1)).continuousOn.mul
        (hb1.f₁_cont.mono Icc_subset_Ici_self)).mul
        (hb1.g₁_cont.comp (hsol.v_cont.mono hsub) hv_nonneg)).mul
        ((continuous_abs_rpow_nonneg hα).comp_continuousOn (hsol.u_deriv_cont.mono hsub)))
    have hderiv : ∀ s ∈ Ioo 0 r, HasDerivAt Φ (rhs s) s := by
      intro s hs
      simpa [Φ, rhs, mul_assoc] using hsol.eq₁ s (Ioo_subset_of_radial hI hr hs)
    have hint_eq : ∫ s in (0 : ℝ)..r, rhs s = Φ r := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hrpos.le hΦ_cont hderiv
        (hrhs_cont.intervalIntegrable_of_Icc hrpos.le)]
      simp [Φ, zero_pow hn1_ne]
    have hnonneg : ∀ s ∈ Ioo 0 r, 0 ≤ rhs s := by
      intro s hs
      have hsI := Ioo_subset_of_radial hI hr hs
      exact mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg hs.1.le _)
        (hb1.f₁_pos s hs.1).le) (hb1.g₁_pos (v s) (hsol.v_pos s hsI)).le)
        (Real.rpow_nonneg (abs_nonneg _) _)
    have hex_mvt : ∃ s₀ ∈ Ioo 0 r, 0 < deriv u s₀ := by
      obtain ⟨s₀, hs₀, heq⟩ := exists_hasDerivAt_eq_slope u (deriv u) hrpos
        (hsol.u_cont.mono hsub)
        (fun x hx ↦ (hsol.u_diff.differentiableAt
          (hI_open.mem_nhds (Ioo_subset_of_radial hI hr hx))).hasDerivAt)
      refine ⟨s₀, hs₀, ?_⟩
      rw [heq]
      exact div_pos (sub_pos.mpr (hsol.u_nontriv r hr)) (by linarith)
    obtain ⟨s₀, hs₀, hdu₀⟩ := hex_mvt
    have hpos_int : 0 < ∫ s in (0 : ℝ)..r, rhs s := by
      refine integral_pos_of_continuous_nonneg_exists_pos hrpos hrhs_cont hnonneg ⟨s₀, hs₀, ?_⟩
      have hs₀I := Ioo_subset_of_radial hI hr hs₀
      exact mul_pos (mul_pos (mul_pos (pow_pos hs₀.1 _) (hb1.f₁_pos s₀ hs₀.1))
        (hb1.g₁_pos (v s₀) (hsol.v_pos s₀ hs₀I)))
        (Real.rpow_pos_of_pos (abs_pos.mpr hdu₀.ne') _)
    rw [hint_eq] at hpos_int
    have hprod_pos : 0 < deriv u r * |deriv u r| ^ (p - 2) :=
      pos_of_mul_pos_right hpos_int (pow_nonneg hrpos.le _)
    have hqp : p - 2 = (p - 1) - 1 := by ring
    rw [hqp, sign_rpow_pos_iff] at hprod_pos
    exact hprod_pos
  have hv_pos_deriv : ∀ r ∈ I, 0 < deriv v r := by
    intro r hr
    have hrpos : 0 < r := hI.1 hr
    have hsub := Icc_subset_insert_of_radial hI hr
    let Φ : ℝ → ℝ := fun s ↦ s ^ (n - 1) * (deriv v s * |deriv v s| ^ (p - 2))
    let rhs : ℝ → ℝ := fun s ↦ s ^ (n - 1) * f₂ s * g₂ (v s) * g₃ |deriv u s|
    have hΦ_cont : ContinuousOn Φ (Icc 0 r) :=
      (continuous_pow (n - 1)).continuousOn.mul
        ((continuous_mul_abs_rpow hp).comp_continuousOn (hsol.v_deriv_cont.mono hsub))
    have hv_nonneg : ∀ s ∈ Icc 0 r, 0 ≤ v s := by
      intro s hs
      rcases eq_or_lt_of_le hs.1 with rfl | hspos
      · have hlim : Tendsto v (𝓝[>] 0) (𝓝 (v 0)) := by
          rw [← nhdsWithin_Ioo_eq_nhdsGT hrpos]
          exact (hsol.v_cont.mono hsub 0 (left_mem_Icc.mpr hrpos.le)).mono_left
            (nhdsWithin_mono 0 Ioo_subset_Icc_self)
        refine ge_of_tendsto hlim ?_
        filter_upwards [Ioo_mem_nhdsGT hrpos] with y hy
        exact (hsol.v_pos y (Ioo_subset_of_radial hI hr hy)).le
      · exact (hsol.v_pos s (hI.2 r hr ⟨hspos, hs.2⟩)).le
    have hrhs_cont : ContinuousOn rhs (Icc 0 r) := by
      refine ((((continuous_pow (n - 1)).continuousOn.mul
        (hb1.f₂_cont.mono Icc_subset_Ici_self)).mul
        (hb1.g₂_cont.comp (hsol.v_cont.mono hsub) hv_nonneg)).mul
        (hb1.g₃_cont.comp (continuous_abs.comp_continuousOn (hsol.u_deriv_cont.mono hsub))
          (fun _ _ ↦ abs_nonneg _)))
    have hderiv : ∀ s ∈ Ioo 0 r, HasDerivAt Φ (rhs s) s := by
      intro s hs
      simpa [Φ, rhs, mul_assoc] using hsol.eq₂ s (Ioo_subset_of_radial hI hr hs)
    have hint_eq : ∫ s in (0 : ℝ)..r, rhs s = Φ r := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hrpos.le hΦ_cont hderiv
        (hrhs_cont.intervalIntegrable_of_Icc hrpos.le)]
      simp [Φ, zero_pow hn1_ne]
    have hnonneg : ∀ s ∈ Ioo 0 r, 0 ≤ rhs s := by
      intro s hs
      have hsI := Ioo_subset_of_radial hI hr hs
      exact mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg hs.1.le _)
        (hb1.f₂_pos s hs.1).le) (hb1.g₂_pos (v s) (hsol.v_pos s hsI)).le)
        (hb1.g₃_pos |deriv u s| (abs_pos.mpr (hu_pos_deriv s hsI).ne')).le
    have hex_mvt : ∃ s₀ ∈ Ioo 0 r, 0 < deriv v s₀ := by
      obtain ⟨s₀, hs₀, heq⟩ := exists_hasDerivAt_eq_slope v (deriv v) hrpos
        (hsol.v_cont.mono hsub)
        (fun x hx ↦ (hsol.v_diff.differentiableAt
          (hI_open.mem_nhds (Ioo_subset_of_radial hI hr hx))).hasDerivAt)
      refine ⟨s₀, hs₀, ?_⟩
      rw [heq]
      exact div_pos (sub_pos.mpr (hsol.v_nontriv r hr)) (by linarith)
    obtain ⟨s₀, hs₀, hdv₀⟩ := hex_mvt
    have hpos_int : 0 < ∫ s in (0 : ℝ)..r, rhs s := by
      refine integral_pos_of_continuous_nonneg_exists_pos hrpos hrhs_cont hnonneg ⟨s₀, hs₀, ?_⟩
      have hs₀I := Ioo_subset_of_radial hI hr hs₀
      exact mul_pos (mul_pos (mul_pos (pow_pos hs₀.1 _) (hb1.f₂_pos s₀ hs₀.1))
        (hb1.g₂_pos (v s₀) (hsol.v_pos s₀ hs₀I)))
        (hb1.g₃_pos |deriv u s₀| (abs_pos.mpr (hu_pos_deriv s₀ hs₀I).ne'))
    rw [hint_eq] at hpos_int
    have hprod_pos : 0 < deriv v r * |deriv v r| ^ (p - 2) :=
      pos_of_mul_pos_right hpos_int (pow_nonneg hrpos.le _)
    have hqp : p - 2 = (p - 1) - 1 := by ring
    rw [hqp, sign_rpow_pos_iff] at hprod_pos
    exact hprod_pos
  exact ⟨hu_pos_deriv, hv_pos_deriv⟩

/-- Simplified first radial equation when $u'(s) > 0$ on $I$:
$[s^{n-1} u'(s)^{p-1}]' = s^{n-1} f_1(s) g_1(v(s)) u'(s)^\alpha$. -/
lemma hasDerivAt_rpow_u_of_pos {p α : ℝ} {n : ℕ} {f₁ f₂ g₁ g₂ g₃ : ℝ → ℝ}
    {I : Set ℝ} {u v : ℝ → ℝ} (hI_open : IsOpen I)
    (hsol : IsRadialSysSolution p n α f₁ f₂ g₁ g₂ g₃ I u v)
    (hu_pos : ∀ r ∈ I, 0 < deriv u r) {r : ℝ} (hr : r ∈ I) :
    HasDerivAt (fun s ↦ s ^ (n - 1) * deriv u s ^ (p - 1))
      (r ^ (n - 1) * f₁ r * g₁ (v r) * deriv u r ^ α) r := by
  have heq : (fun s ↦ s ^ (n - 1) * deriv u s * |deriv u s| ^ (p - 2)) =ᶠ[𝓝 r]
      (fun s ↦ s ^ (n - 1) * deriv u s ^ (p - 1)) := by
    filter_upwards [hI_open.mem_nhds hr] with s hs
    have hds := hu_pos s hs
    rw [abs_of_pos hds, mul_assoc]
    congr 1
    calc deriv u s * deriv u s ^ (p - 2)
        = deriv u s ^ (1 : ℝ) * deriv u s ^ (p - 2) := by rw [Real.rpow_one]
      _ = deriv u s ^ (1 + (p - 2)) := (Real.rpow_add hds _ _).symm
      _ = deriv u s ^ (p - 1) := by ring_nf
  have h1 := (hsol.eq₁ r hr).congr_of_eventuallyEq heq.symm
  rwa [abs_of_pos (hu_pos r hr)] at h1

/-- Simplified second radial equation when $u'(s) > 0, v'(s) > 0$ on $I$:
$[s^{n-1} v'(s)^{p-1}]' = s^{n-1} f_2(s) g_2(v(s)) g_3(u'(s))$. -/
lemma hasDerivAt_rpow_v_of_pos {p α : ℝ} {n : ℕ} {f₁ f₂ g₁ g₂ g₃ : ℝ → ℝ}
    {I : Set ℝ} {u v : ℝ → ℝ} (hI_open : IsOpen I)
    (hsol : IsRadialSysSolution p n α f₁ f₂ g₁ g₂ g₃ I u v)
    (hu_pos : ∀ r ∈ I, 0 < deriv u r) (hv_pos : ∀ r ∈ I, 0 < deriv v r)
    {r : ℝ} (hr : r ∈ I) :
    HasDerivAt (fun s ↦ s ^ (n - 1) * deriv v s ^ (p - 1))
      (r ^ (n - 1) * f₂ r * g₂ (v r) * g₃ (deriv u r)) r := by
  have heq : (fun s ↦ s ^ (n - 1) * deriv v s * |deriv v s| ^ (p - 2)) =ᶠ[𝓝 r]
      (fun s ↦ s ^ (n - 1) * deriv v s ^ (p - 1)) := by
    filter_upwards [hI_open.mem_nhds hr] with s hs
    have hds := hv_pos s hs
    rw [abs_of_pos hds, mul_assoc]
    congr 1
    calc deriv v s * deriv v s ^ (p - 2)
        = deriv v s ^ (1 : ℝ) * deriv v s ^ (p - 2) := by rw [Real.rpow_one]
      _ = deriv v s ^ (1 + (p - 2)) := (Real.rpow_add hds _ _).symm
      _ = deriv v s ^ (p - 1) := by ring_nf
  have h1 := (hsol.eq₂ r hr).congr_of_eventuallyEq heq.symm
  rwa [abs_of_pos (hu_pos r hr)] at h1

/-- Automatic differentiability of $u'$ and $v'$ on an open radial interval $I$ once
$u' > 0$ and $v' > 0$. -/
theorem radial_solution_deriv2_diff {p α : ℝ} {n : ℕ} {f₁ f₂ g₁ g₂ g₃ : ℝ → ℝ}
    {I : Set ℝ} {u v : ℝ → ℝ} (hp : 1 < p) (hI : IsRadialInterval I) (hI_open : IsOpen I)
    (hsol : IsRadialSysSolution p n α f₁ f₂ g₁ g₂ g₃ I u v)
    (hu_pos : ∀ r ∈ I, 0 < deriv u r) (hv_pos : ∀ r ∈ I, 0 < deriv v r) :
    DifferentiableOn ℝ (deriv u) I ∧ DifferentiableOn ℝ (deriv v) I := by
  have hdiff_helper : ∀ (w : ℝ → ℝ), (∀ r ∈ I, 0 < deriv w r) →
      (∀ r ∈ I, DifferentiableAt ℝ (fun s ↦ s ^ (n - 1) * deriv w s ^ (p - 1)) r) →
      DifferentiableOn ℝ (deriv w) I := by
    intro w hw_pos hΦ r hr
    have hrpos : 0 < r := hI.1 hr
    have hquot : DifferentiableAt ℝ (fun s ↦ (s ^ (n - 1) * deriv w s ^ (p - 1)) / s ^ (n - 1)) r :=
      (hΦ r hr).div (differentiableAt_id.pow (n - 1)) (pow_ne_zero _ hrpos.ne')
    have heq : (fun s ↦ (s ^ (n - 1) * deriv w s ^ (p - 1)) / s ^ (n - 1)) =ᶠ[𝓝 r]
        (fun s ↦ deriv w s ^ (p - 1)) := by
      filter_upwards [hI_open.mem_nhds hr] with s hs
      exact mul_div_cancel_left₀ _ (pow_ne_zero _ (hI.1 hs).ne')
    have hpow_diff : DifferentiableAt ℝ (fun s ↦ deriv w s ^ (p - 1)) r :=
      hquot.congr_of_eventuallyEq heq.symm
    have hinv_diff : DifferentiableAt ℝ (fun s ↦ (deriv w s ^ (p - 1)) ^ (1 / (p - 1))) r :=
      hpow_diff.rpow_const (Or.inl (Real.rpow_pos_of_pos (hw_pos r hr) _).ne')
    have heq2 : (fun s ↦ (deriv w s ^ (p - 1)) ^ (1 / (p - 1))) =ᶠ[𝓝 r] deriv w := by
      filter_upwards [hI_open.mem_nhds hr] with s hs
      rw [← Real.rpow_mul (hw_pos s hs).le, mul_one_div_cancel (sub_pos.mpr hp).ne',
        Real.rpow_one]
    exact (hinv_diff.congr_of_eventuallyEq heq2.symm).differentiableWithinAt
  exact ⟨hdiff_helper u hu_pos
      (fun r hr ↦ (hasDerivAt_rpow_u_of_pos hI_open hsol hu_pos hr).differentiableAt),
    hdiff_helper v hv_pos
      (fun r hr ↦ (hasDerivAt_rpow_v_of_pos hI_open hsol hu_pos hv_pos hr).differentiableAt)⟩

/-- **Lemma 2.2 (Nonexistence)**: under `(B1)`, $p > 1$, $n \ge 2$, and
$\alpha \ge p - 1$, there exists no non-constant positive radial solution of `\eqref{Sys1}` in
$B_R$ for any $R > 0$. -/
theorem radial_solution_nonexistence {p α R : ℝ} {n : ℕ} {f₁ f₂ g₁ g₂ g₃ h₁ h₂ h₃ : ℝ → ℝ}
    {u v : ℝ → ℝ}
    (hp : 1 < p) (hn : 2 ≤ n) (hα : p - 1 ≤ α) (hR : 0 < R)
    (hb1 : HypB1 f₁ f₂ g₁ g₂ g₃ h₁ h₂ h₃)
    (hsol : IsRadialSysSolution p n α f₁ f₂ g₁ g₂ g₃ (Ioo 0 R) u v) : False := by
  have hα0 : 0 ≤ α := le_trans (sub_nonneg.mpr hp.le) hα
  have hu_pos : ∀ r ∈ Ioo 0 R, 0 < deriv u r :=
    (radial_solution_mono hp hn hα0 hb1 isRadialInterval_Ioo isOpen_Ioo hsol).1
  let Φ : ℝ → ℝ := fun r ↦ r ^ (n - 1) * deriv u r ^ (p - 1)
  let M : ℝ → ℝ := fun r ↦ f₁ r * g₁ (v r) * deriv u r ^ (α - p + 1)
  have hR2 : 0 < R / 2 := half_pos hR
  have hR2_lt : R / 2 < R := half_lt_self hR
  have hsub : Icc 0 (R / 2) ⊆ insert 0 (Ioo 0 R) := by
    intro s hs
    rcases eq_or_lt_of_le hs.1 with rfl | hspos
    · exact mem_insert 0 _
    · exact mem_insert_of_mem 0 ⟨hspos, lt_of_le_of_lt hs.2 hR2_lt⟩
  have hv_nonneg : ∀ s ∈ Icc 0 (R / 2), 0 ≤ v s := by
    intro s hs
    rcases eq_or_lt_of_le hs.1 with rfl | hspos
    · have hlim : Tendsto v (𝓝[>] 0) (𝓝 (v 0)) := by
        rw [← nhdsWithin_Ioo_eq_nhdsGT hR]
        exact (hsol.v_cont 0 (mem_insert 0 _)).mono_left (nhdsWithin_mono 0 (subset_insert 0 _))
      refine ge_of_tendsto hlim ?_
      filter_upwards [Ioo_mem_nhdsGT hR] with y hy
      exact (hsol.v_pos y hy).le
    · exact (hsol.v_pos s ⟨hspos, lt_of_le_of_lt hs.2 hR2_lt⟩).le
  have hM_cont : ContinuousOn M (Icc 0 (R / 2)) := by
    refine ((hb1.f₁_cont.mono Icc_subset_Ici_self).mul
      (hb1.g₁_cont.comp (hsol.v_cont.mono hsub) hv_nonneg)).mul ?_
    have hexp : 0 ≤ α - p + 1 := by linarith
    exact (Real.continuous_rpow_const hexp).comp_continuousOn (hsol.u_deriv_cont.mono hsub)
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hM_cont
  have hΦ_pos : ∀ s ∈ Ioo 0 R, 0 < Φ s := fun s hs ↦
    mul_pos (pow_pos hs.1 _) (Real.rpow_pos_of_pos (hu_pos s hs) _)
  have hlog_deriv : ∀ s ∈ Ioo 0 (R / 2), HasDerivAt (fun t ↦ Real.log (Φ t)) (M s) s := by
    intro s hs
    have hsI : s ∈ Ioo 0 R := ⟨hs.1, lt_trans hs.2 hR2_lt⟩
    have hΦd := hasDerivAt_rpow_u_of_pos isOpen_Ioo hsol hu_pos hsI
    have hld := hΦd.log (hΦ_pos s hsI).ne'
    convert hld using 1
    have hdu := hu_pos s hsI
    have h1 : deriv u s ^ α = deriv u s ^ (p - 1) * deriv u s ^ (α - p + 1) := by
      rw [← Real.rpow_add hdu]
      ring_nf
    rw [h1]
    dsimp only [Φ, M]
    field_simp [(pow_pos hs.1 (n - 1)).ne', (Real.rpow_pos_of_pos hdu (p - 1)).ne']
  have hbound_log : ∀ ε ∈ Ioo 0 (R / 2),
      Real.log (Φ (R / 2)) - C * (R / 2) ≤ Real.log (Φ ε) := by
    intro ε hε
    have hMc : ContinuousOn M (Icc ε (R / 2)) :=
      hM_cont.mono (Icc_subset_Icc hε.1.le le_rfl)
    have hint_eq : ∫ s in ε..(R / 2), M s = Real.log (Φ (R / 2)) - Real.log (Φ ε) :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hε.2.le
        (fun s hs ↦ by
          have hsI : s ∈ Ioo 0 R := ⟨lt_of_lt_of_le hε.1 hs.1, lt_of_le_of_lt hs.2 hR2_lt⟩
          exact ((hasDerivAt_rpow_u_of_pos isOpen_Ioo hsol hu_pos hsI).log
            (hΦ_pos s hsI).ne').continuousAt.continuousWithinAt)
        (fun s hs ↦ hlog_deriv s ⟨lt_trans hε.1 hs.1, hs.2⟩)
        (hMc.intervalIntegrable_of_Icc hε.2.le)
    have hint_le : ∫ s in ε..(R / 2), M s ≤ C * (R / 2) := by
      have hC_nonneg : 0 ≤ C := le_trans (abs_nonneg _) (hC 0 (left_mem_Icc.mpr hR2.le))
      have hle_const : ∫ s in ε..(R / 2), M s ≤ ∫ _ in ε..(R / 2), C :=
        intervalIntegral.integral_mono_on hε.2.le
          (hMc.intervalIntegrable_of_Icc hε.2.le)
          intervalIntegrable_const fun s hs ↦
            le_trans (le_abs_self _) (hC s ⟨le_trans hε.1.le hs.1, hs.2⟩)
      rw [intervalIntegral.integral_const, smul_eq_mul] at hle_const
      nlinarith [hε.1]
    linarith
  have hΦ_tendsto_nhdsGT : Tendsto Φ (𝓝[>] 0) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have hn1_ne : n - 1 ≠ 0 := Nat.ne_of_gt (Nat.le_sub_one_of_lt hn)
      have hp1 : 0 < p - 1 := sub_pos.mpr hp
      have h0_pow : (0 : ℝ) ^ (n - 1) = 0 := zero_pow hn1_ne
      have hpow_lim : Tendsto (fun s : ℝ ↦ s ^ (n - 1)) (𝓝[>] 0) (𝓝 ((0 : ℝ) ^ (n - 1))) :=
        ((continuous_pow (n - 1)).tendsto 0).mono_left nhdsWithin_le_nhds
      rw [h0_pow] at hpow_lim
      have h0_rpow : (0 : ℝ) ^ (p - 1) = 0 := Real.zero_rpow hp1.ne'
      have hcont0 : Tendsto (deriv u) (𝓝[>] 0) (𝓝 0) := by
        rw [← nhdsWithin_Ioo_eq_nhdsGT hR]
        have hc0 := (hsol.u_deriv_cont 0 (mem_insert 0 _)).mono_left
          (nhdsWithin_mono 0 (subset_insert 0 _))
        rwa [hsol.u_deriv_zero] at hc0
      have hdu_lim : Tendsto (fun s ↦ deriv u s ^ (p - 1)) (𝓝[>] 0) (𝓝 ((0 : ℝ) ^ (p - 1))) :=
        ((Real.continuous_rpow_const hp1.le).tendsto 0).comp hcont0
      rw [h0_rpow] at hdu_lim
      simpa [Φ] using hpow_lim.mul hdu_lim
    · filter_upwards [Ioo_mem_nhdsGT hR] with s hs
      exact hΦ_pos s hs
  have hlog_atBot : Tendsto (fun s ↦ Real.log (Φ s)) (𝓝[>] 0) atBot :=
    Real.tendsto_log_nhdsGT_zero.comp hΦ_tendsto_nhdsGT
  have hev_ge : ∀ᶠ s in 𝓝[>] 0, Real.log (Φ (R / 2)) - C * (R / 2) ≤ Real.log (Φ s) := by
    filter_upwards [Ioo_mem_nhdsGT hR2] with s hs
    exact hbound_log s hs
  have hev_lt : ∀ᶠ s in 𝓝[>] 0, Real.log (Φ s) < Real.log (Φ (R / 2)) - C * (R / 2) :=
    hlog_atBot.eventually (eventually_lt_atBot _)
  obtain ⟨s, hge, hlt⟩ := (hev_ge.and hev_lt).exists
  linarith

/-- The auxiliary exponent $\delta = \frac{(n-1)(p-1-\alpha)}{p-1}$ defined in `\eqref{delta}`. -/
noncomputable def deltaConst (n : ℕ) (p α : ℝ) : ℝ :=
  ((n - 1 : ℕ) : ℝ) * (p - 1 - α) / (p - 1)

lemma deltaConst_def (n : ℕ) (p α : ℝ) :
    deltaConst n p α = ((n - 1 : ℕ) : ℝ) * (p - 1 - α) / (p - 1) :=
  rfl

lemma deltaConst_pos {n : ℕ} {p α : ℝ} (hn : 2 ≤ n) (hp : 1 < p) (hα : α < p - 1) :
    0 < deltaConst n p α := by
  rw [deltaConst_def]
  have hn1 : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.sub_pos_of_lt hn)
  exact div_pos (mul_pos hn1 (sub_pos.mpr hα)) (sub_pos.mpr hp)

/-- Transformed first radial equation `\eqref{sysrad2}`:
$[u'(r)^{p-1-\alpha}]' + \frac{\delta}{r} u'(r)^{p-1-\alpha} =
\frac{\delta}{n-1} f_1(r) g_1(v(r))$. -/
lemma hasDerivAt_u_rpow_sub {p α : ℝ} {n : ℕ} {f₁ f₂ g₁ g₂ g₃ : ℝ → ℝ}
    {I : Set ℝ} {u v : ℝ → ℝ} (hp : 1 < p) (hn : 2 ≤ n) (hα : α < p - 1)
    (hI : IsRadialInterval I) (hI_open : IsOpen I)
    (hsol : IsRadialSysSolution p n α f₁ f₂ g₁ g₂ g₃ I u v)
    (hu_pos : ∀ r ∈ I, 0 < deriv u r) (hv_pos : ∀ r ∈ I, 0 < deriv v r)
    {r : ℝ} (hr : r ∈ I) :
    HasDerivAt (fun s ↦ deriv u s ^ (p - 1 - α))
      ((deltaConst n p α / ((n - 1 : ℕ) : ℝ)) * f₁ r * g₁ (v r) -
        (deltaConst n p α / r) * deriv u r ^ (p - 1 - α)) r := by
  have hrpos : 0 < r := hI.1 hr
  have hdu := hu_pos r hr
  have hn1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.sub_pos_of_lt hn)
  have hdu_diff : DifferentiableAt ℝ (deriv u) r :=
    ((radial_solution_deriv2_diff hp hI hI_open hsol hu_pos hv_pos).1.differentiableAt
      (hI_open.mem_nhds hr))
  have hΦ := hasDerivAt_rpow_u_of_pos hI_open hsol hu_pos hr
  have hΦ_prod : HasDerivAt (fun s ↦ s ^ (n - 1) * deriv u s ^ (p - 1))
      (((n - 1 : ℕ) : ℝ) * r ^ (n - 1 - 1) * deriv u r ^ (p - 1) +
        r ^ (n - 1) * ((p - 1) * deriv u r ^ (p - 1 - 1) * deriv (deriv u) r)) r := by
    have h1 := hasDerivAt_pow (n - 1) r
    have h2 := (Real.hasDerivAt_rpow_const (Or.inl hdu.ne') (p := p - 1)).comp r hdu_diff.hasDerivAt
    simpa [mul_assoc] using h1.fun_mul h2
  have heq_deriv := hΦ.unique hΦ_prod
  have hr_pow : r ^ (n - 1) = r ^ (n - 1 - 1) * r := by
    obtain ⟨m, hm⟩ : ∃ m, n - 1 = m + 1 := ⟨n - 2, by omega⟩
    rw [hm, pow_succ]
    simp
  have hsub_deriv : HasDerivAt (fun s ↦ deriv u s ^ (p - 1 - α))
      ((p - 1 - α) * deriv u r ^ (p - 1 - α - 1) * deriv (deriv u) r) r :=
    (Real.hasDerivAt_rpow_const (Or.inl hdu.ne') (p := p - 1 - α)).comp r hdu_diff.hasDerivAt
  convert hsub_deriv using 1
  have hrpow1 : deriv u r ^ (p - 1) = deriv u r ^ (p - 1 - 1) * deriv u r := by
    rw [← Real.rpow_add_one hdu.ne' (p - 1 - 1)]
    ring_nf
  have hrpow2 : deriv u r ^ (p - 1 - α) = deriv u r ^ (p - 1 - α - 1) * deriv u r := by
    rw [← Real.rpow_add_one hdu.ne' (p - 1 - α - 1)]
    ring_nf
  have hrpow3 : deriv u r ^ α * deriv u r ^ (p - 1 - α - 1) = deriv u r ^ (p - 1 - 1) := by
    rw [← Real.rpow_add hdu]
    ring_nf
  have hstep1 : ((n - 1 : ℕ) : ℝ) * deriv u r ^ (p - 1) +
      r * ((p - 1) * deriv u r ^ (p - 1 - 1) * deriv (deriv u) r) =
      r * f₁ r * g₁ (v r) * deriv u r ^ α := by
    have hne : r ^ (n - 1 - 1) ≠ 0 := pow_ne_zero _ hrpos.ne'
    apply mul_left_cancel₀ hne
    calc r ^ (n - 1 - 1) * (((n - 1 : ℕ) : ℝ) * deriv u r ^ (p - 1) +
          r * ((p - 1) * deriv u r ^ (p - 1 - 1) * deriv (deriv u) r))
        = ((n - 1 : ℕ) : ℝ) * r ^ (n - 1 - 1) * deriv u r ^ (p - 1) +
          (r ^ (n - 1 - 1) * r) * ((p - 1) * deriv u r ^ (p - 1 - 1) * deriv (deriv u) r) := by ring
      _ = r ^ (n - 1) * f₁ r * g₁ (v r) * deriv u r ^ α := by
          rw [← hr_pow, ← heq_deriv]
      _ = r ^ (n - 1 - 1) * (r * f₁ r * g₁ (v r) * deriv u r ^ α) := by
          rw [hr_pow]
          ring
  have h_elim : (p - 1) * deriv u r ^ (p - 1 - 1) * deriv (deriv u) r =
      f₁ r * g₁ (v r) * deriv u r ^ α - ((n - 1 : ℕ) : ℝ) / r * deriv u r ^ (p - 1) := by
    have hrne : r ≠ 0 := hrpos.ne'
    field_simp [hrne] at hstep1 ⊢
    linarith
  have hmul_eq : (p - 1) * deriv u r ^ (p - 1 - 1) *
      ((p - 1 - α) * deriv u r ^ (p - 1 - α - 1) * deriv (deriv u) r) =
      (p - 1 - α) * deriv u r ^ (p - 1 - α - 1) *
        (f₁ r * g₁ (v r) * deriv u r ^ α - ((n - 1 : ℕ) : ℝ) / r * deriv u r ^ (p - 1)) := by
    rw [← h_elim]
    ring
  have hfac_ne : (p - 1) * deriv u r ^ (p - 1 - 1) ≠ 0 :=
    mul_ne_zero (sub_pos.mpr hp).ne' (Real.rpow_pos_of_pos hdu _).ne'
  apply mul_left_cancel₀ hfac_ne
  rw [hmul_eq, deltaConst_def]
  symm
  calc (p - 1 - α) * deriv u r ^ (p - 1 - α - 1) *
        (f₁ r * g₁ (v r) * deriv u r ^ α - ((n - 1 : ℕ) : ℝ) / r * deriv u r ^ (p - 1))
      = (p - 1 - α) * f₁ r * g₁ (v r) * (deriv u r ^ α * deriv u r ^ (p - 1 - α - 1)) -
        (p - 1 - α) * (((n - 1 : ℕ) : ℝ) / r) *
          (deriv u r ^ (p - 1 - α - 1) * deriv u r ^ (p - 1)) := by ring
    _ = (p - 1) * deriv u r ^ (p - 1 - 1) *
          (((n - 1 : ℕ) : ℝ) * (p - 1 - α) / (p - 1) / ((n - 1 : ℕ) : ℝ) * f₁ r * g₁ (v r) -
            ((n - 1 : ℕ) : ℝ) * (p - 1 - α) / (p - 1) / r * deriv u r ^ (p - 1 - α)) := by
        rw [hrpow3, hrpow1, hrpow2]
        field_simp [(sub_pos.mpr hp).ne', hn1_pos.ne', hrpos.ne']

/-- Integrating factor form `\eqref{sysrad3}` (first equation):
$[r^\delta u'(r)^{p-1-\alpha}]' = \frac{\delta}{n-1} r^\delta f_1(r) g_1(v(r))$. -/
lemma hasDerivAt_rpow_delta_u_rpow {p α : ℝ} {n : ℕ} {f₁ f₂ g₁ g₂ g₃ : ℝ → ℝ}
    {I : Set ℝ} {u v : ℝ → ℝ} (hp : 1 < p) (hn : 2 ≤ n) (hα : α < p - 1)
    (hI : IsRadialInterval I) (hI_open : IsOpen I)
    (hsol : IsRadialSysSolution p n α f₁ f₂ g₁ g₂ g₃ I u v)
    (hu_pos : ∀ r ∈ I, 0 < deriv u r) (hv_pos : ∀ r ∈ I, 0 < deriv v r)
    {r : ℝ} (hr : r ∈ I) :
    HasDerivAt (fun s ↦ s ^ deltaConst n p α * deriv u s ^ (p - 1 - α))
      ((deltaConst n p α / ((n - 1 : ℕ) : ℝ)) * r ^ deltaConst n p α * f₁ r * g₁ (v r)) r := by
  have hrpos : 0 < r := hI.1 hr
  have h1 := Real.hasDerivAt_rpow_const (Or.inl hrpos.ne') (p := deltaConst n p α)
  have h2 := hasDerivAt_u_rpow_sub hp hn hα hI hI_open hsol hu_pos hv_pos hr
  convert h1.fun_mul h2 using 1
  have hr_sub : r ^ deltaConst n p α = r ^ (deltaConst n p α - 1) * r := by
    calc r ^ deltaConst n p α
        = r ^ ((deltaConst n p α - 1) + 1) := by ring_nf
      _ = r ^ (deltaConst n p α - 1) * r := Real.rpow_add_one hrpos.ne' _
  rw [hr_sub]
  field_simp [hrpos.ne']
  ring

/-- Upper bound `\eqref{bound}` on $u'(r)^{p-1-\alpha}/r$:
$\frac{1}{r} u'(r)^{p-1-\alpha} \le \frac{\delta}{(n-1)(\delta+1)} f_1(r) g_1(v(r))$. -/
theorem u_rpow_div_r_le {p α : ℝ} {n : ℕ} {f₁ f₂ g₁ g₂ g₃ h₁ h₂ h₃ : ℝ → ℝ}
    {I : Set ℝ} {u v : ℝ → ℝ} (hp : 1 < p) (hn : 2 ≤ n) (hα : 0 ≤ α) (hα_lt : α < p - 1)
    (hb1 : HypB1 f₁ f₂ g₁ g₂ g₃ h₁ h₂ h₃) (hI : IsRadialInterval I) (hI_open : IsOpen I)
    (hsol : IsRadialSysSolution p n α f₁ f₂ g₁ g₂ g₃ I u v)
    {r : ℝ} (hr : r ∈ I) :
    (1 / r) * deriv u r ^ (p - 1 - α) ≤
      (deltaConst n p α / (((n - 1 : ℕ) : ℝ) * (deltaConst n p α + 1))) * f₁ r * g₁ (v r) := by
  obtain ⟨hu_pos, hv_pos⟩ := radial_solution_mono hp hn hα hb1 hI hI_open hsol
  have hrpos : 0 < r := hI.1 hr
  have hδ : 0 < deltaConst n p α := deltaConst_pos hn hp hα_lt
  have hsub := Icc_subset_insert_of_radial hI hr
  let F : ℝ → ℝ := fun s ↦ s ^ deltaConst n p α * deriv u s ^ (p - 1 - α)
  let G : ℝ → ℝ := fun s ↦
    (deltaConst n p α / ((n - 1 : ℕ) : ℝ)) * s ^ deltaConst n p α * f₁ s * g₁ (v s)
  have hF_cont : ContinuousOn F (Icc 0 r) :=
    ((Real.continuous_rpow_const hδ.le).continuousOn).mul
      ((Real.continuous_rpow_const (sub_pos.mpr hα_lt).le).comp_continuousOn
        (hsol.u_deriv_cont.mono hsub))
  have hv_nonneg := v_nonneg_on_Icc hI hsol hr
  have hG_cont : ContinuousOn G (Icc 0 r) :=
    ((continuousOn_const.mul (Real.continuous_rpow_const hδ.le).continuousOn).mul
      (hb1.f₁_cont.mono Icc_subset_Ici_self)).mul
      (hb1.g₁_cont.comp (hsol.v_cont.mono hsub) hv_nonneg)
  have hF_int : ∫ s in (0 : ℝ)..r, G s = F r := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hrpos.le hF_cont
      (fun s hs ↦ hasDerivAt_rpow_delta_u_rpow hp hn hα_lt hI hI_open hsol hu_pos hv_pos
        (Ioo_subset_of_radial hI hr hs))
      (hG_cont.intervalIntegrable_of_Icc hrpos.le)]
    simp [F, Real.zero_rpow hδ.ne']
  have hv_mono : MonotoneOn v (Icc 0 r) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 r) (hsol.v_cont.mono hsub) ?_ ?_
    · rw [interior_Icc]
      exact hsol.v_diff.mono (Ioo_subset_of_radial hI hr)
    · rw [interior_Icc]
      intro s hs
      exact (hv_pos s (Ioo_subset_of_radial hI hr hs)).le
  have hG_le : ∫ s in (0 : ℝ)..r, G s ≤
      ∫ s in (0 : ℝ)..r,
        ((deltaConst n p α / ((n - 1 : ℕ) : ℝ)) * f₁ r * g₁ (v r)) * s ^ deltaConst n p α := by
    refine intervalIntegral.integral_mono_on hrpos.le
      (hG_cont.intervalIntegrable_of_Icc hrpos.le)
      (((Real.continuous_rpow_const hδ.le).continuousOn.const_mul _).intervalIntegrable_of_Icc
        hrpos.le)
      fun s hs ↦ ?_
    have hn1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.sub_pos_of_lt hn)
    have hcoeff_nonneg : 0 ≤ (deltaConst n p α / ((n - 1 : ℕ) : ℝ)) * s ^ deltaConst n p α :=
      mul_nonneg (div_nonneg hδ.le hn1_pos.le) (Real.rpow_nonneg hs.1 _)
    have hf1_le : f₁ s ≤ f₁ r := hb1.f₁_mono hs.1 hrpos.le hs.2
    have hg1_nonneg : 0 ≤ g₁ (v s) := by
      have hlim : Tendsto g₁ (𝓝[>] 0) (𝓝 (g₁ 0)) :=
        (hb1.g₁_cont 0 self_mem_Ici).mono_left (nhdsWithin_mono 0 Ioi_subset_Ici_self)
      have hg1_0 : 0 ≤ g₁ 0 := by
        refine ge_of_tendsto hlim ?_
        filter_upwards [self_mem_nhdsWithin] with y hy
        exact (hb1.g₁_pos y hy).le
      exact le_trans hg1_0 (hb1.g₁_mono self_mem_Ici (hv_nonneg s hs) (hv_nonneg s hs))
    have hg1_le : g₁ (v s) ≤ g₁ (v r) :=
      hb1.g₁_mono (hv_nonneg s hs) (hv_nonneg r (right_mem_Icc.mpr hrpos.le))
        (hv_mono hs (right_mem_Icc.mpr hrpos.le) hs.2)
    have hprod : f₁ s * g₁ (v s) ≤ f₁ r * g₁ (v r) :=
      mul_le_mul hf1_le hg1_le hg1_nonneg (hb1.f₁_pos r hrpos).le
    calc G s = ((deltaConst n p α / ((n - 1 : ℕ) : ℝ)) * s ^ deltaConst n p α) *
            (f₁ s * g₁ (v s)) := by dsimp only [G]; ring
      _ ≤ ((deltaConst n p α / ((n - 1 : ℕ) : ℝ)) * s ^ deltaConst n p α) *
            (f₁ r * g₁ (v r)) := mul_le_mul_of_nonneg_left hprod hcoeff_nonneg
      _ = ((deltaConst n p α / ((n - 1 : ℕ) : ℝ)) * f₁ r * g₁ (v r)) * s ^ deltaConst n p α := by
          ring
  rw [intervalIntegral.integral_const_mul, integral_rpow_zero_to hrpos hδ, hF_int] at hG_le
  have hr_pow : r ^ (deltaConst n p α + 1) = r ^ deltaConst n p α * r :=
    Real.rpow_add_one hrpos.ne' (deltaConst n p α)
  rw [hr_pow] at hG_le
  have hmul_rhs : ((deltaConst n p α / ((n - 1 : ℕ) : ℝ)) * f₁ r * g₁ (v r)) *
      (r ^ deltaConst n p α * r / (deltaConst n p α + 1)) =
      r ^ deltaConst n p α * (((deltaConst n p α / ((n - 1 : ℕ) : ℝ)) * f₁ r * g₁ (v r)) *
        (r / (deltaConst n p α + 1))) := by ring
  rw [hmul_rhs] at hG_le
  have hcancel := le_of_mul_le_mul_left hG_le (Real.rpow_pos_of_pos hrpos _)
  calc (1 / r) * deriv u r ^ (p - 1 - α)
      = deriv u r ^ (p - 1 - α) / r := one_div_mul_eq_div _ _
    _ ≤ (((deltaConst n p α / ((n - 1 : ℕ) : ℝ)) * f₁ r * g₁ (v r)) *
          (r / (deltaConst n p α + 1))) / r :=
        div_le_div_of_nonneg_right hcancel hrpos.le
    _ = (deltaConst n p α / (((n - 1 : ℕ) : ℝ) * (deltaConst n p α + 1))) * f₁ r * g₁ (v r) := by
        field_simp [hrpos.ne', (by linarith : deltaConst n p α + 1 ≠ 0)]

/-- Integral upper bound on $v'(r)^{p-1}$ (analogue of `\eqref{bound}` for $v$):
$v'(r)^{p-1} \le \frac{r}{n} f_2(r) g_2(v(r)) g_3(u'(r))$. -/
theorem v_rpow_le {p α : ℝ} {n : ℕ} {f₁ f₂ g₁ g₂ g₃ h₁ h₂ h₃ : ℝ → ℝ}
    {I : Set ℝ} {u v : ℝ → ℝ} (hp : 1 < p) (hn : 2 ≤ n) (hα : 0 ≤ α)
    (hb1 : HypB1 f₁ f₂ g₁ g₂ g₃ h₁ h₂ h₃) (hI : IsRadialInterval I) (hI_open : IsOpen I)
    (hsol : IsRadialSysSolution p n α f₁ f₂ g₁ g₂ g₃ I u v)
    {r : ℝ} (hr : r ∈ I) :
    deriv v r ^ (p - 1) ≤ (r / (n : ℝ)) * f₂ r * g₂ (v r) * g₃ (deriv u r) := by
  obtain ⟨hu_pos, hv_pos⟩ := radial_solution_mono hp hn hα hb1 hI hI_open hsol
  have hrpos : 0 < r := hI.1 hr
  have hn1_ne : n - 1 ≠ 0 := Nat.ne_of_gt (Nat.le_sub_one_of_lt hn)
  have hsub := Icc_subset_insert_of_radial hI hr
  let F : ℝ → ℝ := fun s ↦ s ^ (n - 1) * deriv v s ^ (p - 1)
  let G : ℝ → ℝ := fun s ↦ s ^ (n - 1) * f₂ s * g₂ (v s) * g₃ (deriv u s)
  have hF_cont : ContinuousOn F (Icc 0 r) :=
    (continuous_pow (n - 1)).continuousOn.mul
      ((Real.continuous_rpow_const (sub_pos.mpr hp).le).comp_continuousOn
        (hsol.v_deriv_cont.mono hsub))
  have hv_nonneg := v_nonneg_on_Icc hI hsol hr
  have hdu_nonneg : ∀ s ∈ Icc 0 r, 0 ≤ deriv u s := by
    intro s hs
    rcases eq_or_lt_of_le hs.1 with rfl | hspos
    · rw [hsol.u_deriv_zero]
    · exact (hu_pos s (hI.2 r hr ⟨hspos, hs.2⟩)).le
  have hG_cont : ContinuousOn G (Icc 0 r) :=
    (((continuous_pow (n - 1)).continuousOn.mul
      (hb1.f₂_cont.mono Icc_subset_Ici_self)).mul
      (hb1.g₂_cont.comp (hsol.v_cont.mono hsub) hv_nonneg)).mul
      (hb1.g₃_cont.comp (hsol.u_deriv_cont.mono hsub) hdu_nonneg)
  have hF_int : ∫ s in (0 : ℝ)..r, G s = F r := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hrpos.le hF_cont
      (fun s hs ↦ hasDerivAt_rpow_v_of_pos hI_open hsol hu_pos hv_pos
        (Ioo_subset_of_radial hI hr hs))
      (hG_cont.intervalIntegrable_of_Icc hrpos.le)]
    simp [F, zero_pow hn1_ne]
  have hv_mono : MonotoneOn v (Icc 0 r) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 r) (hsol.v_cont.mono hsub) ?_ ?_
    · rw [interior_Icc]
      exact hsol.v_diff.mono (Ioo_subset_of_radial hI hr)
    · rw [interior_Icc]
      intro s hs
      exact (hv_pos s (Ioo_subset_of_radial hI hr hs)).le
  have hdu_mono : MonotoneOn (deriv u) (Icc 0 r) := by
    by_cases hα_lt : α < p - 1
    · have hdd_diff := (radial_solution_deriv2_diff hp hI hI_open hsol hu_pos hv_pos).1
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 r) (hsol.u_deriv_cont.mono hsub) ?_ ?_
      · rw [interior_Icc]
        exact hdd_diff.mono (Ioo_subset_of_radial hI hr)
      · rw [interior_Icc]
        intro s hs
        have hsI := Ioo_subset_of_radial hI hr hs
        have hsub_d := hasDerivAt_u_rpow_sub hp hn hα_lt hI hI_open hsol hu_pos hv_pos hsI
        have hbd := u_rpow_div_r_le hp hn hα hα_lt hb1 hI hI_open hsol hsI
        have hδ := deltaConst_pos hn hp hα_lt
        have hn1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.sub_pos_of_lt hn)
        have hderiv_pos : 0 < deriv (fun t ↦ deriv u t ^ (p - 1 - α)) s := by
          rw [hsub_d.deriv]
          have hfg : 0 < f₁ s * g₁ (v s) :=
            mul_pos (hb1.f₁_pos s hs.1) (hb1.g₁_pos (v s) (hsol.v_pos s hsI))
          have h1 : (deltaConst n p α / ((n - 1 : ℕ) : ℝ)) * f₁ s * g₁ (v s) -
              (deltaConst n p α / s) * deriv u s ^ (p - 1 - α) ≥
              (deltaConst n p α / ((n - 1 : ℕ) : ℝ) -
                deltaConst n p α * (deltaConst n p α /
                  (((n - 1 : ℕ) : ℝ) * (deltaConst n p α + 1)))) * (f₁ s * g₁ (v s)) := by
            have hbd' : (1 / s) * deriv u s ^ (p - 1 - α) ≤
                (deltaConst n p α / (((n - 1 : ℕ) : ℝ) * (deltaConst n p α + 1))) *
                  (f₁ s * g₁ (v s)) := by
              simpa [mul_assoc] using hbd
            have hmul := mul_le_mul_of_nonneg_left hbd' hδ.le
            have heq_lhs : deltaConst n p α * ((1 / s) * deriv u s ^ (p - 1 - α)) =
                (deltaConst n p α / s) * deriv u s ^ (p - 1 - α) := by ring
            rw [heq_lhs] at hmul
            linarith [show (deltaConst n p α / ((n - 1 : ℕ) : ℝ)) * f₁ s * g₁ (v s) =
              (deltaConst n p α / ((n - 1 : ℕ) : ℝ)) * (f₁ s * g₁ (v s)) by ring]
          have hcoeff : 0 < deltaConst n p α / ((n - 1 : ℕ) : ℝ) -
              deltaConst n p α * (deltaConst n p α /
                (((n - 1 : ℕ) : ℝ) * (deltaConst n p α + 1))) := by
            have hiden : deltaConst n p α / ((n - 1 : ℕ) : ℝ) -
                deltaConst n p α * (deltaConst n p α /
                  (((n - 1 : ℕ) : ℝ) * (deltaConst n p α + 1))) =
                deltaConst n p α / (((n - 1 : ℕ) : ℝ) * (deltaConst n p α + 1)) := by
              field_simp [hn1_pos.ne', (by linarith : deltaConst n p α + 1 ≠ 0)]
              ring
            rw [hiden]
            exact div_pos hδ (mul_pos hn1_pos (by linarith))
          linarith [mul_pos hcoeff hfg]
        have hchain : deriv (fun t ↦ deriv u t ^ (p - 1 - α)) s =
            (p - 1 - α) * deriv u s ^ (p - 1 - α - 1) * deriv (deriv u) s :=
          ((Real.hasDerivAt_rpow_const (Or.inl (hu_pos s hsI).ne') (p := p - 1 - α)).comp s
            ((hdd_diff.differentiableAt (hI_open.mem_nhds hsI)).hasDerivAt)).deriv
        rw [hchain] at hderiv_pos
        exact (pos_of_mul_pos_right hderiv_pos
          (mul_pos (sub_pos.mpr hα_lt) (Real.rpow_pos_of_pos (hu_pos s hsI) _)).le).le
    · push Not at hα_lt
      exfalso
      exact radial_solution_nonexistence hp hn hα_lt hrpos hb1
        { u_cont := hsol.u_cont.mono (fun x hx ↦ hx.elim (fun h ↦ by simp [h])
            (fun hx' ↦ mem_insert_of_mem 0 (hI.2 r hr ⟨hx'.1, hx'.2.le⟩)))
          v_cont := hsol.v_cont.mono (fun x hx ↦ hx.elim (fun h ↦ by simp [h])
            (fun hx' ↦ mem_insert_of_mem 0 (hI.2 r hr ⟨hx'.1, hx'.2.le⟩)))
          u_deriv_cont := hsol.u_deriv_cont.mono (fun x hx ↦ hx.elim (fun h ↦ by simp [h])
            (fun hx' ↦ mem_insert_of_mem 0 (hI.2 r hr ⟨hx'.1, hx'.2.le⟩)))
          v_deriv_cont := hsol.v_deriv_cont.mono (fun x hx ↦ hx.elim (fun h ↦ by simp [h])
            (fun hx' ↦ mem_insert_of_mem 0 (hI.2 r hr ⟨hx'.1, hx'.2.le⟩)))
          u_diff := hsol.u_diff.mono (Ioo_subset_of_radial hI hr)
          v_diff := hsol.v_diff.mono (Ioo_subset_of_radial hI hr)
          u_deriv_zero := hsol.u_deriv_zero
          v_deriv_zero := hsol.v_deriv_zero
          u_pos := fun s hs ↦ hsol.u_pos s (Ioo_subset_of_radial hI hr hs)
          v_pos := fun s hs ↦ hsol.v_pos s (Ioo_subset_of_radial hI hr hs)
          u_nontriv := fun s hs ↦ hsol.u_nontriv s (Ioo_subset_of_radial hI hr hs)
          v_nontriv := fun s hs ↦ hsol.v_nontriv s (Ioo_subset_of_radial hI hr hs)
          eq₁ := fun s hs ↦ hsol.eq₁ s (Ioo_subset_of_radial hI hr hs)
          eq₂ := fun s hs ↦ hsol.eq₂ s (Ioo_subset_of_radial hI hr hs) }
  have hG_le : ∫ s in (0 : ℝ)..r, G s ≤
      ∫ s in (0 : ℝ)..r, (f₂ r * g₂ (v r) * g₃ (deriv u r)) * s ^ (n - 1) := by
    refine intervalIntegral.integral_mono_on hrpos.le
      (hG_cont.intervalIntegrable_of_Icc hrpos.le)
      (((continuous_pow (n - 1)).continuousOn.const_mul _).intervalIntegrable_of_Icc hrpos.le)
      fun s hs ↦ ?_
    have hf2_le : f₂ s ≤ f₂ r := hb1.f₂_mono hs.1 hrpos.le hs.2
    have hg2_nonneg : 0 ≤ g₂ (v s) := by
      have hlim : Tendsto g₂ (𝓝[>] 0) (𝓝 (g₂ 0)) :=
        (hb1.g₂_cont 0 self_mem_Ici).mono_left (nhdsWithin_mono 0 Ioi_subset_Ici_self)
      have hg2_0 : 0 ≤ g₂ 0 := by
        refine ge_of_tendsto hlim ?_
        filter_upwards [self_mem_nhdsWithin] with y hy
        exact (hb1.g₂_pos y hy).le
      exact le_trans hg2_0 (hb1.g₂_mono self_mem_Ici (hv_nonneg s hs) (hv_nonneg s hs))
    have hg3_nonneg : 0 ≤ g₃ (deriv u s) := by
      have hlim : Tendsto g₃ (𝓝[>] 0) (𝓝 (g₃ 0)) :=
        (hb1.g₃_cont 0 self_mem_Ici).mono_left (nhdsWithin_mono 0 Ioi_subset_Ici_self)
      have hg3_0 : 0 ≤ g₃ 0 := by
        refine ge_of_tendsto hlim ?_
        filter_upwards [self_mem_nhdsWithin] with y hy
        exact (hb1.g₃_pos y hy).le
      exact le_trans hg3_0 (hb1.g₃_mono self_mem_Ici (hdu_nonneg s hs) (hdu_nonneg s hs))
    have hg2_le : g₂ (v s) ≤ g₂ (v r) :=
      hb1.g₂_mono (hv_nonneg s hs) (hv_nonneg r (right_mem_Icc.mpr hrpos.le))
        (hv_mono hs (right_mem_Icc.mpr hrpos.le) hs.2)
    have hg3_le : g₃ (deriv u s) ≤ g₃ (deriv u r) :=
      hb1.g₃_mono (hdu_nonneg s hs) (hdu_nonneg r (right_mem_Icc.mpr hrpos.le))
        (hdu_mono hs (right_mem_Icc.mpr hrpos.le) hs.2)
    have h12 : f₂ s * g₂ (v s) ≤ f₂ r * g₂ (v r) :=
      mul_le_mul hf2_le hg2_le hg2_nonneg (hb1.f₂_pos r hrpos).le
    have h123 : f₂ s * g₂ (v s) * g₃ (deriv u s) ≤ f₂ r * g₂ (v r) * g₃ (deriv u r) :=
      mul_le_mul h12 hg3_le hg3_nonneg (mul_nonneg (hb1.f₂_pos r hrpos).le
        (hb1.g₂_pos (v r) (hsol.v_pos r hr)).le)
    calc G s = s ^ (n - 1) * (f₂ s * g₂ (v s) * g₃ (deriv u s)) := by dsimp only [G]; ring
      _ ≤ s ^ (n - 1) * (f₂ r * g₂ (v r) * g₃ (deriv u r)) :=
          mul_le_mul_of_nonneg_left h123 (pow_nonneg hs.1 _)
      _ = (f₂ r * g₂ (v r) * g₃ (deriv u r)) * s ^ (n - 1) := by ring
  rw [intervalIntegral.integral_const_mul, integral_pow_zero_to hrpos,
    Nat.sub_add_cancel (by omega), hF_int] at hG_le
  have hr_pow : r ^ n = r ^ (n - 1) * r := by
    obtain ⟨m, hm⟩ : ∃ m, n = m + 1 := ⟨n - 1, (Nat.sub_add_cancel (by omega)).symm⟩
    rw [hm, Nat.add_sub_cancel, pow_succ]
  rw [hr_pow] at hG_le
  have hmul_rhs : (f₂ r * g₂ (v r) * g₃ (deriv u r)) * (r ^ (n - 1) * r / (n : ℝ)) =
      r ^ (n - 1) * ((f₂ r * g₂ (v r) * g₃ (deriv u r)) * (r / (n : ℝ))) := by ring
  rw [hmul_rhs] at hG_le
  have hcancel := le_of_mul_le_mul_left hG_le (pow_pos hrpos _)
  calc deriv v r ^ (p - 1)
      ≤ (f₂ r * g₂ (v r) * g₃ (deriv u r)) * (r / (n : ℝ)) := hcancel
    _ = (r / (n : ℝ)) * f₂ r * g₂ (v r) * g₃ (deriv u r) := by ring

/-- **Lemma 2.3 (Convexity and Derivative Bounds)**:
under `(B1)`, $p > 1$, $n \ge 2$, and $0 \le \alpha < p - 1$, every positive radial solution
$(u, v)$ satisfies the two-sided differential inequalities `\eqref{est1}` and `\eqref{est2}` on $I$,
has strictly positive second derivatives $u''(r) > 0$ and $v''(r) > 0$ on $I$, and both $u$ and
$v$ are strictly convex on $\{0\} \cup I$. -/
theorem radial_solution_convex {p α : ℝ} {n : ℕ} {f₁ f₂ g₁ g₂ g₃ h₁ h₂ h₃ : ℝ → ℝ}
    {I : Set ℝ} {u v : ℝ → ℝ}
    (hp : 1 < p) (hn : 2 ≤ n) (hα : 0 ≤ α) (hα_lt : α < p - 1)
    (hb1 : HypB1 f₁ f₂ g₁ g₂ g₃ h₁ h₂ h₃) (hI : IsRadialInterval I) (hI_open : IsOpen I)
    (hI_conv : Convex ℝ (insert 0 I)) (hI_int : interior (insert 0 I) = I)
    (hsol : IsRadialSysSolution p n α f₁ f₂ g₁ g₂ g₃ I u v) :
    (∀ r ∈ I,
      ((p - 1 - α) / ((n : ℝ) * (p - 1 - α) + α)) * f₁ r * g₁ (v r) ≤
        deriv (fun s ↦ deriv u s ^ (p - 1 - α)) r ∧
      deriv (fun s ↦ deriv u s ^ (p - 1 - α)) r ≤
        ((p - 1 - α) / (p - 1)) * f₁ r * g₁ (v r)) ∧
    (∀ r ∈ I,
      (1 / (n : ℝ)) * f₂ r * g₂ (v r) * g₃ (deriv u r) ≤
        deriv (fun s ↦ deriv v s ^ (p - 1)) r ∧
      deriv (fun s ↦ deriv v s ^ (p - 1)) r ≤
        f₂ r * g₂ (v r) * g₃ (deriv u r)) ∧
    (∀ r ∈ I, 0 < deriv (deriv u) r) ∧
    (∀ r ∈ I, 0 < deriv (deriv v) r) ∧
    StrictConvexOn ℝ (insert 0 I) u ∧
    StrictConvexOn ℝ (insert 0 I) v := by
  obtain ⟨hu_pos, hv_pos⟩ := radial_solution_mono hp hn hα hb1 hI hI_open hsol
  obtain ⟨hdu_diff, hdv_diff⟩ := radial_solution_deriv2_diff hp hI hI_open hsol hu_pos hv_pos
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.sub_pos_of_lt hn)
  have hδ : 0 < deltaConst n p α := deltaConst_pos hn hp hα_lt
  have hest1 : ∀ r ∈ I,
      ((p - 1 - α) / ((n : ℝ) * (p - 1 - α) + α)) * f₁ r * g₁ (v r) ≤
        deriv (fun s ↦ deriv u s ^ (p - 1 - α)) r ∧
      deriv (fun s ↦ deriv u s ^ (p - 1 - α)) r ≤
        ((p - 1 - α) / (p - 1)) * f₁ r * g₁ (v r) := by
    intro r hr
    have hrpos : 0 < r := hI.1 hr
    have hd_eq := (hasDerivAt_u_rpow_sub hp hn hα_lt hI hI_open hsol hu_pos hv_pos hr).deriv
    have hbd := u_rpow_div_r_le hp hn hα hα_lt hb1 hI hI_open hsol hr
    rw [hd_eq]
    refine ⟨?_, ?_⟩
    · have hmul := mul_le_mul_of_nonneg_left hbd hδ.le
      have h1 : deltaConst n p α * ((1 / r) * deriv u r ^ (p - 1 - α)) =
          (deltaConst n p α / r) * deriv u r ^ (p - 1 - α) := by ring
      rw [h1] at hmul
      have hiden : (deltaConst n p α / ((n - 1 : ℕ) : ℝ)) * f₁ r * g₁ (v r) -
          deltaConst n p α * ((deltaConst n p α / (((n - 1 : ℕ) : ℝ) * (deltaConst n p α + 1))) *
            f₁ r * g₁ (v r)) =
          ((p - 1 - α) / ((n : ℝ) * (p - 1 - α) + α)) * f₁ r * g₁ (v r) := by
        rw [deltaConst_def]
        have hn1_cast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
          simpa using Nat.cast_sub (by omega : 1 ≤ n)
        rw [hn1_cast]
        have hstep : ((n : ℝ) - 1) * (p - 1 - α) / (p - 1) + 1 =
            ((n : ℝ) * (p - 1 - α) + α) / (p - 1) := by
          field_simp [(sub_pos.mpr hp).ne']
          ring
        rw [hstep]
        have hd2 : (n : ℝ) * (p - 1 - α) + α ≠ 0 := by
          have : 0 < (n : ℝ) * (p - 1 - α) + α := by nlinarith [sub_pos.mpr hα_lt]
          exact this.ne'
        field_simp [(sub_pos.mpr hp).ne', (by linarith : (n : ℝ) - 1 ≠ 0), hd2]
        ring
      linarith
    · have hnonneg : 0 ≤ (deltaConst n p α / r) * deriv u r ^ (p - 1 - α) :=
        mul_nonneg (div_nonneg hδ.le hrpos.le) (Real.rpow_nonneg (hu_pos r hr).le _)
      have hiden : deltaConst n p α / ((n - 1 : ℕ) : ℝ) = (p - 1 - α) / (p - 1) := by
        rw [deltaConst_def]
        field_simp [hn1_pos.ne']
      rw [hiden]
      linarith
  have hest2 : ∀ r ∈ I,
      (1 / (n : ℝ)) * f₂ r * g₂ (v r) * g₃ (deriv u r) ≤
        deriv (fun s ↦ deriv v s ^ (p - 1)) r ∧
      deriv (fun s ↦ deriv v s ^ (p - 1)) r ≤
        f₂ r * g₂ (v r) * g₃ (deriv u r) := by
    intro r hr
    have hrpos : 0 < r := hI.1 hr
    have hdv := hv_pos r hr
    have hΦ := hasDerivAt_rpow_v_of_pos hI_open hsol hu_pos hv_pos hr
    have hΦ_prod : HasDerivAt (fun s ↦ s ^ (n - 1) * deriv v s ^ (p - 1))
        (((n - 1 : ℕ) : ℝ) * r ^ (n - 1 - 1) * deriv v r ^ (p - 1) +
          r ^ (n - 1) * deriv (fun s ↦ deriv v s ^ (p - 1)) r) r := by
      have h1 := hasDerivAt_pow (n - 1) r
      have h2 := ((hdv_diff.differentiableAt (hI_open.mem_nhds hr)).rpow_const
        (Or.inl hdv.ne') (p := p - 1)).hasDerivAt
      simpa [mul_assoc] using h1.fun_mul h2
    have heq := hΦ.unique hΦ_prod
    have hr_pow : r ^ (n - 1) = r ^ (n - 1 - 1) * r := by
      obtain ⟨m, hm⟩ : ∃ m, n - 1 = m + 1 := ⟨n - 2, by omega⟩
      rw [hm, pow_succ]
      simp
    have hode : deriv (fun s ↦ deriv v s ^ (p - 1)) r +
        (((n - 1 : ℕ) : ℝ) / r) * deriv v r ^ (p - 1) =
        f₂ r * g₂ (v r) * g₃ (deriv u r) := by
      have hne : r ^ (n - 1 - 1) ≠ 0 := pow_ne_zero _ hrpos.ne'
      have hrne : r ≠ 0 := hrpos.ne'
      have h1 : r ^ (n - 1 - 1) * (((n - 1 : ℕ) : ℝ) * deriv v r ^ (p - 1) +
          r * deriv (fun s ↦ deriv v s ^ (p - 1)) r) =
          r ^ (n - 1 - 1) * (r * (f₂ r * g₂ (v r) * g₃ (deriv u r))) := by
        calc r ^ (n - 1 - 1) * (((n - 1 : ℕ) : ℝ) * deriv v r ^ (p - 1) +
              r * deriv (fun s ↦ deriv v s ^ (p - 1)) r)
            = ((n - 1 : ℕ) : ℝ) * r ^ (n - 1 - 1) * deriv v r ^ (p - 1) +
              (r ^ (n - 1 - 1) * r) * deriv (fun s ↦ deriv v s ^ (p - 1)) r := by ring
          _ = r ^ (n - 1) * f₂ r * g₂ (v r) * g₃ (deriv u r) := by rw [← hr_pow, ← heq]
          _ = r ^ (n - 1 - 1) * (r * (f₂ r * g₂ (v r) * g₃ (deriv u r))) := by rw [hr_pow]; ring
      have h2 := mul_left_cancel₀ hne h1
      field_simp [hrne] at h2 ⊢
      linarith
    have hbd := v_rpow_le hp hn hα hb1 hI hI_open hsol hr
    refine ⟨?_, ?_⟩
    · have hmul := mul_le_mul_of_nonneg_left hbd (div_nonneg hn1_pos.le hrpos.le)
      have h1 : (((n - 1 : ℕ) : ℝ) / r) * ((r / (n : ℝ)) * f₂ r * g₂ (v r) * g₃ (deriv u r)) =
          (((n - 1 : ℕ) : ℝ) / (n : ℝ)) * (f₂ r * g₂ (v r) * g₃ (deriv u r)) := by
        field_simp [hrpos.ne', hn_pos.ne']
      rw [h1] at hmul
      have hn1_cast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
        simpa using Nat.cast_sub (by omega : 1 ≤ n)
      have hiden : f₂ r * g₂ (v r) * g₃ (deriv u r) -
          (((n - 1 : ℕ) : ℝ) / (n : ℝ)) * (f₂ r * g₂ (v r) * g₃ (deriv u r)) =
          (1 / (n : ℝ)) * f₂ r * g₂ (v r) * g₃ (deriv u r) := by
        rw [hn1_cast]
        field_simp [hn_pos.ne']
        ring
      linarith
    · have hnonneg : 0 ≤ (((n - 1 : ℕ) : ℝ) / r) * deriv v r ^ (p - 1) :=
        mul_nonneg (div_nonneg hn1_pos.le hrpos.le) (Real.rpow_nonneg hdv.le _)
      linarith
  have hu2_pos : ∀ r ∈ I, 0 < deriv (deriv u) r := by
    intro r hr
    have hrpos : 0 < r := hI.1 hr
    have hlow := (hest1 r hr).1
    have hfg : 0 < ((p - 1 - α) / ((n : ℝ) * (p - 1 - α) + α)) * f₁ r * g₁ (v r) := by
      have hd : 0 < (n : ℝ) * (p - 1 - α) + α := by nlinarith [sub_pos.mpr hα_lt]
      exact mul_pos (mul_pos (div_pos (sub_pos.mpr hα_lt) hd) (hb1.f₁_pos r hrpos))
        (hb1.g₁_pos (v r) (hsol.v_pos r hr))
    have hchain : deriv (fun s ↦ deriv u s ^ (p - 1 - α)) r =
        (p - 1 - α) * deriv u r ^ (p - 1 - α - 1) * deriv (deriv u) r :=
      ((Real.hasDerivAt_rpow_const (Or.inl (hu_pos r hr).ne') (p := p - 1 - α)).comp r
        (hdu_diff.differentiableAt (hI_open.mem_nhds hr)).hasDerivAt).deriv
    rw [hchain] at hlow
    exact pos_of_mul_pos_right (lt_of_lt_of_le hfg hlow)
      (mul_pos (sub_pos.mpr hα_lt) (Real.rpow_pos_of_pos (hu_pos r hr) _)).le
  have hv2_pos : ∀ r ∈ I, 0 < deriv (deriv v) r := by
    intro r hr
    have hrpos : 0 < r := hI.1 hr
    have hlow := (hest2 r hr).1
    have hfg : 0 < (1 / (n : ℝ)) * f₂ r * g₂ (v r) * g₃ (deriv u r) :=
      mul_pos (mul_pos (mul_pos (one_div_pos.mpr hn_pos) (hb1.f₂_pos r hrpos))
        (hb1.g₂_pos (v r) (hsol.v_pos r hr)))
        (hb1.g₃_pos (deriv u r) (hu_pos r hr))
    have hchain : deriv (fun s ↦ deriv v s ^ (p - 1)) r =
        (p - 1) * deriv v r ^ (p - 1 - 1) * deriv (deriv v) r :=
      ((Real.hasDerivAt_rpow_const (Or.inl (hv_pos r hr).ne') (p := p - 1)).comp r
        (hdv_diff.differentiableAt (hI_open.mem_nhds hr)).hasDerivAt).deriv
    rw [hchain] at hlow
    exact pos_of_mul_pos_right (lt_of_lt_of_le hfg hlow)
      (mul_pos (sub_pos.mpr hp) (Real.rpow_pos_of_pos (hv_pos r hr) _)).le
  have hu_strictMono : StrictMonoOn (deriv u) (insert 0 I) :=
    strictMonoOn_of_deriv_pos hI_conv hsol.u_deriv_cont
      (fun r hr ↦ by rw [hI_int] at hr; exact hu2_pos r hr)
  have hv_strictMono : StrictMonoOn (deriv v) (insert 0 I) :=
    strictMonoOn_of_deriv_pos hI_conv hsol.v_deriv_cont
      (fun r hr ↦ by rw [hI_int] at hr; exact hv2_pos r hr)
  refine ⟨hest1, hest2, hu2_pos, hv2_pos, ?_, ?_⟩
  · exact (hu_strictMono.mono interior_subset).strictConvexOn_of_deriv hI_conv hsol.u_cont
  · exact (hv_strictMono.mono interior_subset).strictConvexOn_of_deriv hI_conv hsol.v_cont

end Papers.arxiv_2307_00585

end
