module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Yongcun Song, Xiaoming Yuan, Hangrui Yue,
"Accelerated primal-dual methods with enlarged step sizes and operator learning for nonsmooth
optimal control problems", arXiv:2307.00296 (v1), https://arxiv.org/abs/2307.00296v1.
Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import PaperLib.Optimization.MonotoneOperator.Yosida
public import PaperLib.Statistics.HighDimensional.SoftThresholding
public import Mathlib.Basic.Real.Sign
public import Mathlib.MeasureTheory.Function.L2Space
public import Papers.arxiv_2307_00296.MoreauAndSchemes
public import Papers.arxiv_2307_00296.SaddleOptimality

import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-!
# $L^2(\nu)$ Box Clamping, Shrinkage Proximal Calculus, and Closed-Form Primal-Dual Updates

Pointwise and $L^2(\nu)$ box clamping, soft-thresholding shrinkage operators, exact proximal
identities for sparse $L^1 + I_{U_{\mathrm{ad}}}$ and box-indicator control potentials,
closed-form primal-dual and linearized ADMM subproblem updates, and exact saddle-point optimality
criteria for manufactured solutions under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2307_00296.scalarBoxClamp`, `Papers.arxiv_2307_00296.min_neg_half_max_half_eq`,
  `Papers.arxiv_2307_00296.softThreshold_eq_sign_mul_posPart`,
  `Papers.arxiv_2307_00296.scalar_shrinkage_boxClamp_proximal_gap`.
- `Papers.arxiv_2307_00296.lpBoxAdmissibleSet`, `Papers.arxiv_2307_00296.lpConstBoxSet`,
  `Papers.arxiv_2307_00296.memLp_top_of_mem_lpConstBoxSet`,
  `Papers.arxiv_2307_00296.lpBoxClamp`, `Papers.arxiv_2307_00296.lpShrinkage`,
  `Papers.arxiv_2307_00296.sparseBoxPotential`,
  `Papers.arxiv_2307_00296.continuous_integral_abs_lp`.
- `Papers.arxiv_2307_00296.proximalOp_sparseBoxPotential`,
  `Papers.arxiv_2307_00296.proximalOp_indicator_lpBoxAdmissibleSet`,
  `Papers.arxiv_2307_00296.pdPrimalStep_sparseBoxPotential`,
  `Papers.arxiv_2307_00296.pdPrimalStep_boxIndicator`,
  `Papers.arxiv_2307_00296.isControlSaddlePoint_of_boxClamp_adjoint`,
  `Papers.arxiv_2307_00296.isControlSaddlePoint_of_shrinkage_boxClamp_adjoint`,
  `Papers.arxiv_2307_00296.isMinOn_optimalControlConstrainedObj_affine_of_boxClamp_adjoint`.

## Source correspondence

Anchored to `PDOL_final_1.tex` (`arXiv:2307.00296v1`, lines
166–221, 648–665, 852–897, 1190–1220, and 1280–1288): `\label{optimal_control}`,
`\label{state_1d_e}`.

## Formalization Notes

- In `arXiv:2307.00296v1` (`PDOL_final_1.tex`, line 662), the manufactured
  control writes $u = \min(-0.5, \max(0.5, -q / \alpha))$, collapsing identically to $-0.5$ for
  every $v = -q / \alpha \in \mathbb{R}$ (`min_neg_half_max_half_eq`) instead of clamping onto
  $[-0.5, 0.5]$ (`scalarBoxClamp_eq_max_min_swap`, lines 210, 883, 1208, and 1283).
-/

public section

namespace Papers.arxiv_2307_00296

open Filter MeasureTheory Set Topology
open scoped ENNReal InnerProductSpace NNReal

/-! ### Scalar Box Clamping and Shrinkage Proximal Calculus -/

section ScalarCalculus

/-- Scalar box-clamping operator $\max\{a, \min\{v, b\}\}$ onto $[a, b]$. -/
noncomputable def scalarBoxClamp (a b v : ℝ) : ℝ := max a (min v b)
theorem scalarBoxClamp_def (a b v : ℝ) : scalarBoxClamp a b v = max a (min v b) := by rfl
@[simp, grind =] theorem scalarBoxClamp_apply (a b v : ℝ) :
    scalarBoxClamp a b v = max a (min v b) := by rfl
/-- Commutativity of the inner minimum $\max\{a, \min\{v, b\}\} = \max\{a, \min\{b, v\}\}$. -/
theorem scalarBoxClamp_eq_max_min_swap (a b v : ℝ) :
    scalarBoxClamp a b v = max a (min b v) := by rw [scalarBoxClamp_def, min_comm]
/-- Whenever $v \le a$, `scalarBoxClamp a b v` equals $a$. -/
theorem scalarBoxClamp_of_le_left {a b v : ℝ} (hva : v ≤ a) : scalarBoxClamp a b v = a :=
  max_eq_left ((min_le_left v b).trans hva)
/-- Whenever $v \in [a, b]$, `scalarBoxClamp a b v` fixes $v$. -/
theorem scalarBoxClamp_of_mem_Icc {a b v : ℝ} (hv : v ∈ Set.Icc a b) :
    scalarBoxClamp a b v = v := by rw [scalarBoxClamp_def, min_eq_left hv.2, max_eq_right hv.1]
/-- Whenever $a \le b \le v$, `scalarBoxClamp a b v` equals $b$. -/
theorem scalarBoxClamp_of_ge_right {a b v : ℝ} (hab : a ≤ b) (hbv : b ≤ v) :
    scalarBoxClamp a b v = b := by rw [scalarBoxClamp_def, min_eq_right hbv, max_eq_right hab]
/-- Whenever $a \le b$, `scalarBoxClamp a b v` belongs to $[a, b]$. -/
theorem scalarBoxClamp_mem_Icc {a b : ℝ} (hab : a ≤ b) (v : ℝ) :
    scalarBoxClamp a b v ∈ Set.Icc a b := ⟨le_max_left _ _, max_le hab (min_le_right _ _)⟩
/-- Pointwise bound $|{\mathrm{scalarBoxClamp}}(a, b, v)| \le |a| + |b| + |v|$. -/
theorem abs_scalarBoxClamp_le (a b v : ℝ) : |scalarBoxClamp a b v| ≤ |a| + |b| + |v| := by
  rw [scalarBoxClamp_def]
  rcases le_total a (min v b) with ha | ha
  · rw [max_eq_right ha]; rcases le_total v b with hv | hv
    · rw [min_eq_left hv]; linarith [abs_nonneg a, abs_nonneg b]
    · rw [min_eq_right hv]; linarith [abs_nonneg a, abs_nonneg v]
  · rw [max_eq_left ha]; linarith [abs_nonneg b, abs_nonneg v]
/-- Non-expansiveness ($1$-Lipschitz property) of `scalarBoxClamp a b` in its third argument. -/
theorem abs_scalarBoxClamp_sub_le (a b v₁ v₂ : ℝ) :
    |scalarBoxClamp a b v₁ - scalarBoxClamp a b v₂| ≤ |v₁ - v₂| := by
  have hmin : |min v₁ b - min v₂ b| ≤ |v₁ - v₂| := by
    rcases le_total v₁ b with h1 | h1 <;> rcases le_total v₂ b with h2 | h2
    · rw [min_eq_left h1, min_eq_left h2]
    · rw [min_eq_left h1, min_eq_right h2, abs_of_nonpos (sub_nonpos.2 h1),
        abs_of_nonpos (sub_nonpos.2 (h1.trans h2))]; linarith
    · rw [min_eq_right h1, min_eq_left h2, abs_of_nonneg (sub_nonneg.2 h2),
        abs_of_nonneg (sub_nonneg.2 (h2.trans h1))]; linarith
    · rw [min_eq_right h1, min_eq_right h2, sub_self, abs_zero]; exact abs_nonneg _
  rw [scalarBoxClamp_def, scalarBoxClamp_def]
  rcases le_total a (min v₁ b) with ha1 | ha1 <;> rcases le_total a (min v₂ b) with ha2 | ha2
  · rwa [max_eq_right ha1, max_eq_right ha2]
  · rw [max_eq_right ha1, max_eq_left ha2, abs_of_nonneg (sub_nonneg.2 ha1)]
    exact (sub_le_sub_left ha2 _).trans ((le_abs_self _).trans hmin)
  · rw [max_eq_left ha1, max_eq_right ha2, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 ha2)]
    exact (sub_le_sub_left ha1 _).trans ((le_abs_self _).trans (by rwa [abs_sub_comm]))
  · rw [max_eq_left ha1, max_eq_left ha2, sub_self, abs_zero]; exact abs_nonneg _
/-- Joint continuity of `(a, b, v) ↦ scalarBoxClamp a b v` on $\mathbb{R}^3$. -/
theorem continuous_scalarBoxClamp :
    Continuous (fun p : ℝ × ℝ × ℝ ↦ scalarBoxClamp p.1 p.2.1 p.2.2) := by
  simp only [scalarBoxClamp_def]
  exact continuous_fst.max ((continuous_snd.comp continuous_snd).min
    (continuous_fst.comp continuous_snd))
private lemma min_max_eq_left_of_le {a b : ℝ} (hab : a ≤ b) (v : ℝ) : min a (max b v) = a :=
  min_eq_left (hab.trans (le_max_left b v))

private lemma min_max_eq_left_of_lt {a b : ℝ} (hab : a < b) (v : ℝ) : min a (max b v) = a :=
  min_max_eq_left_of_le hab.le v

/-- Swapping $\min$ and $\max$ collapses $\min(-1/2, \max(1/2, v))$ identically to $-1/2$ for
every $v \in \mathbb{R}$, differing from `scalarBoxClamp (-1 / 2) (1 / 2)` at $v = 0$. -/
theorem min_neg_half_max_half_eq :
    (∀ v : ℝ, min (-1 / 2 : ℝ) (max (1 / 2 : ℝ) v) = -1 / 2) ∧
      min (-1 / 2 : ℝ) (max (1 / 2 : ℝ) 0) ≠ scalarBoxClamp (-1 / 2) (1 / 2) 0 := by
  refine ⟨fun v ↦ min_max_eq_left_of_lt (by norm_num) v, ?_⟩
  rw [min_max_eq_left_of_lt (by norm_num) 0,
    scalarBoxClamp_of_mem_Icc ⟨by norm_num, by norm_num⟩]
  norm_num
/-- Equivalence between `Real.softThreshold ζ v` and $\mathrm{sgn}(v) \max(|v| - \zeta, 0)$ for
$\zeta \ge 0$. -/
theorem softThreshold_eq_sign_mul_posPart {ζ : ℝ} (hζ : 0 ≤ ζ) (v : ℝ) :
    Real.softThreshold ζ v = Real.sign v * max (|v| - ζ) 0 := by
  rcases le_or_gt |v| ζ with hv | hv
  · rw [Real.softThreshold_of_abs_le hv, max_eq_right (sub_nonpos.2 hv), mul_zero]
  · rcases lt_trichotomy v 0 with hvn | rfl | hvp
    · have hv' : v ≤ -ζ := by rw [abs_of_neg hvn] at hv; linarith
      rw [Real.softThreshold_of_le_neg hζ hv', Real.sign_of_neg hvn,
        max_eq_left (sub_nonneg.2 hv.le), abs_of_neg hvn]; ring
    · rw [abs_zero] at hv; linarith
    · have hv' : ζ ≤ v := by rw [abs_of_pos hvp] at hv; exact hv.le
      rw [Real.softThreshold_of_ge hζ hv', Real.sign_of_pos hvp,
        max_eq_left (sub_nonneg.2 hv.le), abs_of_pos hvp, one_mul]
/-- Scalar variational inequality for pure box projection onto $[a, b]$. -/
theorem scalarBoxClamp_vi {a b w u : ℝ} (hab : a ≤ b) (hu : u ∈ Set.Icc a b) :
    0 ≤ (scalarBoxClamp a b w - w) * (u - scalarBoxClamp a b w) := by
  rcases le_total w a with hwa | haw
  · rw [scalarBoxClamp_of_le_left hwa]; exact mul_nonneg (sub_nonneg.2 hwa) (sub_nonneg.2 hu.1)
  · rcases le_total w b with hwb | hbw
    · rw [scalarBoxClamp_of_mem_Icc ⟨haw, hwb⟩, sub_self, zero_mul]
    · rw [scalarBoxClamp_of_ge_right hab hbw]
      exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.2 hbw) (sub_nonpos.2 hu.2)
/-- Strong quadratic proximal gap for scalar box-constrained shrinkage on $[a, b]$. -/
theorem scalar_shrinkage_boxClamp_proximal_gap {a b ζ w u : ℝ} (hab : a ≤ b) (hζ : 0 ≤ ζ)
    (hu : u ∈ Set.Icc a b) :
    ζ * |scalarBoxClamp a b (Real.softThreshold ζ w)| +
        (1 / 2 : ℝ) * (scalarBoxClamp a b (Real.softThreshold ζ w) - w) ^ 2 +
        (1 / 2 : ℝ) * (u - scalarBoxClamp a b (Real.softThreshold ζ w)) ^ 2 ≤
      ζ * |u| + (1 / 2 : ℝ) * (u - w) ^ 2 := by
  set s : ℝ := Real.softThreshold ζ w; set uStar : ℝ := scalarBoxClamp a b s
  have hquad : (1 / 2 : ℝ) * (u - w) ^ 2 - (1 / 2 : ℝ) * (uStar - w) ^ 2 -
      (1 / 2 : ℝ) * (u - uStar) ^ 2 = (uStar - w) * (u - uStar) := by ring
  rcases lt_or_ge s a with hsa | has
  · have huStar : uStar = a := scalarBoxClamp_of_le_left hsa.le
    have hua : 0 ≤ u - a := sub_nonneg.2 hu.1
    rcases lt_or_ge 0 a with ha_pos | ha_nonpos
    · have hw_le : w ≤ a + ζ := by
        by_contra hgt; push Not at hgt; linarith [Real.softThreshold_of_ge hζ (by linarith : ζ ≤ w)]
      have hsub : ζ * (u - a) ≤ ζ * |u| - ζ * |a| := by
        rw [abs_of_pos ha_pos]; nlinarith [le_abs_self u]
      rw [huStar] at hquad ⊢; nlinarith [mul_nonneg (by linarith : 0 ≤ ζ + a - w) hua]
    · have hw_neg : w < -ζ := (Real.softThreshold_neg_iff hζ).1 (hsa.trans_le ha_nonpos)
      have hs_eq : s = w + ζ := Real.softThreshold_of_le_neg hζ hw_neg.le
      have hsub : (-ζ) * (u - a) ≤ ζ * |u| - ζ * |a| := by
        rw [abs_of_nonpos ha_nonpos]; nlinarith [neg_le_abs u]
      rw [huStar] at hquad ⊢; nlinarith [mul_nonneg (by linarith : 0 ≤ -ζ + a - w) hua]
  · rcases le_or_gt s b with hsb | hbs
    · have huStar : uStar = s := scalarBoxClamp_of_mem_Icc ⟨has, hsb⟩
      have hgap := Real.proximal_gap_softThreshold hζ w u
      rw [huStar, show (s - w) ^ 2 = (w - s) ^ 2 by ring, show (u - w) ^ 2 = (w - u) ^ 2 by ring]
      linarith
    · have huStar : uStar = b := scalarBoxClamp_of_ge_right hab hbs.le
      have hub : u - b ≤ 0 := sub_nonpos.2 hu.2
      rcases le_or_gt 0 b with hb_nonneg | hb_neg
      · have hw_pos : ζ < w := (Real.softThreshold_pos_iff hζ).1 (hb_nonneg.trans_lt hbs)
        have hs_eq : s = w - ζ := Real.softThreshold_of_ge hζ hw_pos.le
        have hsub : ζ * (u - b) ≤ ζ * |u| - ζ * |b| := by
          rw [abs_of_nonneg hb_nonneg]; nlinarith [le_abs_self u]
        rw [huStar] at hquad ⊢
        nlinarith [mul_nonneg_of_nonpos_of_nonpos (by linarith : ζ + b - w ≤ 0) hub]
      · have hw_ge : b - ζ ≤ w := by
          by_contra hlt; push Not at hlt
          linarith [Real.softThreshold_of_le_neg hζ (by linarith : w ≤ -ζ)]
        have hsub : (-ζ) * (u - b) ≤ ζ * |u| - ζ * |b| := by
          rw [abs_of_neg hb_neg]; nlinarith [neg_le_abs u]
        rw [huStar] at hquad ⊢
        nlinarith [mul_nonneg_of_nonpos_of_nonpos (by linarith : -ζ + b - w ≤ 0) hub]

end ScalarCalculus

/-! ### $L^2(\nu)$ Box-Admissible Set, Box Clamping $P_{U_{\mathrm{ad}}}$, and Shrinkage -/

section LpBoxAndShrinkage

variable {X : Type*} [MeasurableSpace X] {ν : Measure X}

/-- The $L^2(\nu)$ box-admissible control set $\{u \in L^2(\nu) \mid a \le u \le b \text{ a.e.}\}$.
-/
def lpBoxAdmissibleSet (ν : Measure X) (a b : Lp ℝ 2 ν) : Set (Lp ℝ 2 ν) :=
  {u | ∀ᵐ x ∂ν, a x ≤ u x ∧ u x ≤ b x}
theorem lpBoxAdmissibleSet_def (ν : Measure X) (a b : Lp ℝ 2 ν) :
    lpBoxAdmissibleSet ν a b = {u | ∀ᵐ x ∂ν, a x ≤ u x ∧ u x ≤ b x} := by rfl
@[simp, grind =] theorem mem_lpBoxAdmissibleSet_iff {ν : Measure X} {a b u : Lp ℝ 2 ν} :
    u ∈ lpBoxAdmissibleSet ν a b ↔ ∀ᵐ x ∂ν, a x ≤ u x ∧ u x ≤ b x := by rfl

/-- Constant-bound $L^2(\nu)$ box-admissible set on a finite measure space. -/
noncomputable def lpConstBoxSet (ν : Measure X) [IsFiniteMeasure ν] (a₀ b₀ : ℝ) :
    Set (Lp ℝ 2 ν) := lpBoxAdmissibleSet ν (Lp.const 2 ν a₀) (Lp.const 2 ν b₀)
theorem lpConstBoxSet_def (ν : Measure X) [IsFiniteMeasure ν] (a₀ b₀ : ℝ) :
    lpConstBoxSet ν a₀ b₀ = lpBoxAdmissibleSet ν (Lp.const 2 ν a₀) (Lp.const 2 ν b₀) := by rfl
@[simp, grind =] theorem mem_lpConstBoxSet_iff [IsFiniteMeasure ν] {a₀ b₀ : ℝ} {u : Lp ℝ 2 ν} :
    u ∈ lpConstBoxSet ν a₀ b₀ ↔ ∀ᵐ x ∂ν, a₀ ≤ u x ∧ u x ≤ b₀ := by
  rw [lpConstBoxSet_def, mem_lpBoxAdmissibleSet_iff]; constructor <;> intro h
  · filter_upwards [h, Lp.coeFn_const 2 ν a₀, Lp.coeFn_const 2 ν b₀] with x hx ha hb
    rw [ha, hb, Function.const_apply, Function.const_apply] at hx; exact hx
  · filter_upwards [h, Lp.coeFn_const 2 ν a₀, Lp.coeFn_const 2 ν b₀] with x hx ha hb
    rw [ha, hb, Function.const_apply, Function.const_apply]; exact hx
/-- Every element of `lpConstBoxSet ν a₀ b₀` belongs to $L^\infty(\nu)$ (`MemLp u ⊤ ν`). -/
theorem memLp_top_of_mem_lpConstBoxSet [IsFiniteMeasure ν] {a₀ b₀ : ℝ} {u : Lp ℝ 2 ν}
    (hu : u ∈ lpConstBoxSet ν a₀ b₀) : MemLp u ⊤ ν := by
  refine memLp_top_of_bound (Lp.aestronglyMeasurable u) (max |a₀| |b₀|) ?_
  filter_upwards [mem_lpConstBoxSet_iff.1 hu] with x hx; rw [Real.norm_eq_abs, abs_le]
  exact ⟨(neg_le_neg (le_max_left |a₀| |b₀|)).trans ((neg_abs_le a₀).trans hx.1),
    hx.2.trans ((le_abs_self b₀).trans (le_max_right |a₀| |b₀|))⟩

/-- Nonemptiness of `lpBoxAdmissibleSet ν a b` whenever $a \le b$ almost everywhere. -/
theorem nonempty_lpBoxAdmissibleSet {a b : Lp ℝ 2 ν} (hab : a ≤ᵐ[ν] b) :
    (lpBoxAdmissibleSet ν a b).Nonempty := ⟨a, hab.mono fun _ hx ↦ ⟨le_rfl, hx⟩⟩
/-- Convexity of `lpBoxAdmissibleSet ν a b` in $L^2(\nu)$. -/
theorem convex_lpBoxAdmissibleSet (ν : Measure X) (a b : Lp ℝ 2 ν) :
    Convex ℝ (lpBoxAdmissibleSet ν a b) := by
  intro u hu v hv t₁ t₂ ht₁ ht₂ ht; rw [mem_lpBoxAdmissibleSet_iff] at hu hv ⊢
  filter_upwards [hu, hv, Lp.coeFn_add (t₁ • u) (t₂ • v), Lp.coeFn_smul t₁ u,
    Lp.coeFn_smul t₂ v] with x hux hvx hadd hsm₁ hsm₂
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hadd hsm₁ hsm₂; rw [hadd, hsm₁, hsm₂]
  have ha_eq : a x = t₁ * a x + t₂ * a x := by rw [← add_mul, ht, one_mul]
  have hb_eq : b x = t₁ * b x + t₂ * b x := by rw [← add_mul, ht, one_mul]
  exact ⟨by linarith [mul_le_mul_of_nonneg_left hux.1 ht₁, mul_le_mul_of_nonneg_left hvx.1 ht₂],
    by linarith [mul_le_mul_of_nonneg_left hux.2 ht₁, mul_le_mul_of_nonneg_left hvx.2 ht₂]⟩
/-- Norm closedness of `lpBoxAdmissibleSet ν a b` in $L^2(\nu)$. -/
theorem isClosed_lpBoxAdmissibleSet (ν : Measure X) (a b : Lp ℝ 2 ν) :
    IsClosed (lpBoxAdmissibleSet ν a b) := by
  rw [← isSeqClosed_iff_isClosed]; intro f u hf hlim
  obtain ⟨φ, -, hφ_ae⟩ := (tendstoInMeasure_of_tendsto_Lp hlim).exists_seq_tendsto_ae
  have hmem_all : ∀ᵐ x ∂ν, ∀ n : ℕ, a x ≤ f (φ n) x ∧ f (φ n) x ≤ b x :=
    ae_all_iff.2 fun n ↦ hf (φ n)
  rw [mem_lpBoxAdmissibleSet_iff]; filter_upwards [hφ_ae, hmem_all] with x hx_lim hx_mem
  exact ⟨ge_of_tendsto' hx_lim fun n ↦ (hx_mem n).1, le_of_tendsto' hx_lim fun n ↦ (hx_mem n).2⟩

private lemma norm_sq_eq_integral_sq (z : Lp ℝ 2 ν) : ‖z‖ ^ 2 = ∫ x, (z x) ^ 2 ∂ν := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  exact integral_congr_ae (Eventually.of_forall fun _ ↦ by simp [sq])
private lemma norm_le_of_ae_abs_le {z₁ z₂ : Lp ℝ 2 ν} (h : ∀ᵐ x ∂ν, |z₁ x| ≤ |z₂ x|) :
    ‖z₁‖ ≤ ‖z₂‖ := by
  rw [← sq_le_sq₀ (norm_nonneg z₁) (norm_nonneg z₂), norm_sq_eq_integral_sq, norm_sq_eq_integral_sq]
  refine integral_mono_ae (Lp.memLp z₁).integrable_sq (Lp.memLp z₂).integrable_sq ?_
  filter_upwards [h] with x hx; rw [← sq_abs (z₁ x), ← sq_abs (z₂ x)]
  exact pow_le_pow_left₀ (abs_nonneg _) hx 2

/-- Square-integrability of `x ↦ scalarBoxClamp (a x) (b x) (v x)` for $a \le b$ a.e. -/
theorem memLp_scalarBoxClamp {a b : Lp ℝ 2 ν} (hab : a ≤ᵐ[ν] b) (v : Lp ℝ 2 ν) :
    MemLp (fun x ↦ scalarBoxClamp (a x) (b x) (v x)) 2 ν := by
  have hmeas : AEStronglyMeasurable (fun x ↦ scalarBoxClamp (a x) (b x) (v x)) ν :=
    continuous_scalarBoxClamp.comp_aestronglyMeasurable ((Lp.aestronglyMeasurable a).prodMk
      ((Lp.aestronglyMeasurable b).prodMk (Lp.aestronglyMeasurable v)))
  refine MemLp.mono' ((Lp.memLp a).abs.add (Lp.memLp b).abs) hmeas ?_
  filter_upwards [hab] with x hx; have hmem := scalarBoxClamp_mem_Icc hx (v x)
  rw [Real.norm_eq_abs, Pi.add_apply, Pi.abs_apply, Pi.abs_apply, abs_le]
  exact ⟨by linarith [neg_abs_le (a x), abs_nonneg (b x), hmem.1],
    by linarith [le_abs_self (b x), abs_nonneg (a x), hmem.2]⟩
/-- Pointwise $L^2(\nu)$ box-clamping operator $P_{U_{\mathrm{ad}}}(v)$. -/
noncomputable def lpBoxClamp {a b : Lp ℝ 2 ν} (hab : a ≤ᵐ[ν] b) (v : Lp ℝ 2 ν) : Lp ℝ 2 ν :=
  (memLp_scalarBoxClamp hab v).toLp (fun x ↦ scalarBoxClamp (a x) (b x) (v x))
theorem lpBoxClamp_def {a b : Lp ℝ 2 ν} (hab : a ≤ᵐ[ν] b) (v : Lp ℝ 2 ν) :
    lpBoxClamp hab v =
      (memLp_scalarBoxClamp hab v).toLp (fun x ↦ scalarBoxClamp (a x) (b x) (v x)) := by rfl
/-- Almost-everywhere representative of `lpBoxClamp hab v`. -/
theorem lpBoxClamp_coeFn {a b : Lp ℝ 2 ν} (hab : a ≤ᵐ[ν] b) (v : Lp ℝ 2 ν) :
    lpBoxClamp hab v =ᵐ[ν] fun x ↦ scalarBoxClamp (a x) (b x) (v x) :=
  (memLp_scalarBoxClamp hab v).coeFn_toLp
/-- Feasibility of `lpBoxClamp hab v` in `lpBoxAdmissibleSet ν a b`. -/
theorem lpBoxClamp_mem {a b : Lp ℝ 2 ν} (hab : a ≤ᵐ[ν] b) (v : Lp ℝ 2 ν) :
    lpBoxClamp hab v ∈ lpBoxAdmissibleSet ν a b := by
  rw [mem_lpBoxAdmissibleSet_iff]; filter_upwards [lpBoxClamp_coeFn hab v, hab] with x hx habx
  rw [hx]; exact scalarBoxClamp_mem_Icc habx (v x)
/-- Every element of `lpBoxAdmissibleSet ν a b` is fixed by `lpBoxClamp hab`. -/
@[simp] theorem lpBoxClamp_eq_self {a b : Lp ℝ 2 ν} (hab : a ≤ᵐ[ν] b) {v : Lp ℝ 2 ν}
    (hv : v ∈ lpBoxAdmissibleSet ν a b) : lpBoxClamp hab v = v := by
  refine Lp.ext ?_; filter_upwards [lpBoxClamp_coeFn hab v, hv] with x hx hvx
  rw [hx, scalarBoxClamp_of_mem_Icc hvx]
/-- Non-expansiveness ($1$-Lipschitz property) of `lpBoxClamp hab` on $L^2(\nu)$. -/
theorem norm_lpBoxClamp_sub_le {a b : Lp ℝ 2 ν} (hab : a ≤ᵐ[ν] b) (v₁ v₂ : Lp ℝ 2 ν) :
    ‖lpBoxClamp hab v₁ - lpBoxClamp hab v₂‖ ≤ ‖v₁ - v₂‖ := by
  refine norm_le_of_ae_abs_le ?_
  filter_upwards [Lp.coeFn_sub (lpBoxClamp hab v₁) (lpBoxClamp hab v₂), Lp.coeFn_sub v₁ v₂,
    lpBoxClamp_coeFn hab v₁, lpBoxClamp_coeFn hab v₂] with x hsub₁ hsub₂ hc₁ hc₂
  rw [hsub₁, Pi.sub_apply, hsub₂, Pi.sub_apply, hc₁, hc₂]
  exact abs_scalarBoxClamp_sub_le (a x) (b x) (v₁ x) (v₂ x)

/-- Square-integrability of `x ↦ Real.softThreshold (max ζ 0) (v x)` for $v \in L^2(\nu)$. -/
theorem memLp_softThreshold (ν : Measure X) (ζ : ℝ) (v : Lp ℝ 2 ν) :
    MemLp (fun x ↦ Real.softThreshold (max ζ 0) (v x)) 2 ν := by
  have hmeas : AEStronglyMeasurable (fun x ↦ Real.softThreshold (max ζ 0) (v x)) ν :=
    (Real.continuous_softThreshold (max ζ 0)).comp_aestronglyMeasurable (Lp.aestronglyMeasurable v)
  refine MemLp.mono' (Lp.memLp v).abs hmeas (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, Pi.abs_apply]; exact Real.abs_softThreshold_le_abs (le_max_right ζ 0) (v x)
/-- Pointwise $L^2(\nu)$ soft-thresholding shrinkage operator $\mathbb{S}_\zeta(v)$. -/
noncomputable def lpShrinkage (ν : Measure X) (ζ : ℝ) (v : Lp ℝ 2 ν) : Lp ℝ 2 ν :=
  (memLp_softThreshold ν ζ v).toLp (fun x ↦ Real.softThreshold (max ζ 0) (v x))
theorem lpShrinkage_def (ν : Measure X) (ζ : ℝ) (v : Lp ℝ 2 ν) :
    lpShrinkage ν ζ v =
      (memLp_softThreshold ν ζ v).toLp (fun x ↦ Real.softThreshold (max ζ 0) (v x)) := by rfl
/-- Almost-everywhere representative of `lpShrinkage ν ζ v` for $\zeta \ge 0$. -/
theorem lpShrinkage_coeFn {ζ : ℝ} (hζ : 0 ≤ ζ) (v : Lp ℝ 2 ν) :
    lpShrinkage ν ζ v =ᵐ[ν] fun x ↦ Real.softThreshold ζ (v x) := by
  filter_upwards [(memLp_softThreshold ν ζ v).coeFn_toLp] with x hx
  rw [lpShrinkage_def, hx, max_eq_left hζ]
/-- Almost-everywhere sign-times-positive-part formula for `lpShrinkage ν ζ v` when $\zeta \ge 0$.
-/
theorem lpShrinkage_coeFn_sign {ζ : ℝ} (hζ : 0 ≤ ζ) (v : Lp ℝ 2 ν) :
    lpShrinkage ν ζ v =ᵐ[ν] fun x ↦ Real.sign (v x) * max (|v x| - ζ) 0 := by
  filter_upwards [lpShrinkage_coeFn hζ v] with x hx
  rw [hx, softThreshold_eq_sign_mul_posPart hζ (v x)]
/-- At threshold $\zeta = 0$, `lpShrinkage ν 0` is the identity on $L^2(\nu)$. -/
@[simp] theorem lpShrinkage_zero (v : Lp ℝ 2 ν) : lpShrinkage ν 0 v = v := by
  refine Lp.ext ?_; filter_upwards [lpShrinkage_coeFn le_rfl v] with x hx
  rw [hx, Real.softThreshold_zero_left]
/-- Non-expansiveness ($1$-Lipschitz property) of `lpShrinkage ν ζ` on $L^2(\nu)$. -/
theorem norm_lpShrinkage_sub_le (ν : Measure X) (ζ : ℝ) (v₁ v₂ : Lp ℝ 2 ν) :
    ‖lpShrinkage ν ζ v₁ - lpShrinkage ν ζ v₂‖ ≤ ‖v₁ - v₂‖ := by
  refine norm_le_of_ae_abs_le ?_
  filter_upwards [Lp.coeFn_sub (lpShrinkage ν ζ v₁) (lpShrinkage ν ζ v₂), Lp.coeFn_sub v₁ v₂,
    (memLp_softThreshold ν ζ v₁).coeFn_toLp, (memLp_softThreshold ν ζ v₂).coeFn_toLp]
    with x hsub₁ hsub₂ hs₁ hs₂
  rw [hsub₁, Pi.sub_apply, hsub₂, Pi.sub_apply, lpShrinkage_def, lpShrinkage_def, hs₁, hs₂]
  exact Real.abs_softThreshold_sub_softThreshold_le (le_max_right ζ 0) (v₁ x) (v₂ x)

end LpBoxAndShrinkage

/-! ### Sparse + Box Control Potential and Exact Closed-Form Primal-Dual Steps -/

section SparseBoxPotentialAndProximal

variable {X : Type*} [MeasurableSpace X] {ν : Measure X}

/-- Sparse $L^1(\nu)$ plus box-indicator control potential
$\theta(u) = \mu \int_X |u| \, d\nu + I_{U_{\mathrm{ad}}}(u)$ on $L^2(\nu)$. -/
noncomputable def sparseBoxPotential (ν : Measure X) (μ : ℝ) (a b : Lp ℝ 2 ν)
    (u : Lp ℝ 2 ν) : EReal :=
  (((μ * ∫ x, |u x| ∂ν) : ℝ) : EReal) +
    MonotoneOperator.indicatorEReal (lpBoxAdmissibleSet ν a b) u
theorem sparseBoxPotential_def (ν : Measure X) (μ : ℝ) (a b u : Lp ℝ 2 ν) :
    sparseBoxPotential ν μ a b u = (((μ * ∫ x, |u x| ∂ν) : ℝ) : EReal) +
      MonotoneOperator.indicatorEReal (lpBoxAdmissibleSet ν a b) u := by rfl
@[simp] theorem sparseBoxPotential_of_mem (μ : ℝ) {a b u : Lp ℝ 2 ν}
    (hu : u ∈ lpBoxAdmissibleSet ν a b) :
    sparseBoxPotential ν μ a b u = (((μ * ∫ x, |u x| ∂ν) : ℝ) : EReal) := by
  rw [sparseBoxPotential_def, MonotoneOperator.indicatorEReal_of_mem hu, add_zero]
@[simp] theorem sparseBoxPotential_of_notMem (μ : ℝ) {a b u : Lp ℝ 2 ν}
    (hu : u ∉ lpBoxAdmissibleSet ν a b) : sparseBoxPotential ν μ a b u = ⊤ := by
  rw [sparseBoxPotential_def, MonotoneOperator.indicatorEReal_of_notMem hu, EReal.coe_add_top]
/-- At $\mu = 0$, `sparseBoxPotential ν 0 a b` reduces to `indicatorEReal` on $U_{\mathrm{ad}}$. -/
@[simp] theorem sparseBoxPotential_zero_mu (ν : Measure X) (a b : Lp ℝ 2 ν) :
    sparseBoxPotential ν 0 a b = MonotoneOperator.indicatorEReal (lpBoxAdmissibleSet ν a b) := by
  funext u; rw [sparseBoxPotential_def, zero_mul, EReal.coe_zero, zero_add]

/-- Every $u \in L^2(\nu)$ over a finite measure space has integrable $|u|$. -/
theorem integrable_abs_lp [IsFiniteMeasure ν] (u : Lp ℝ 2 ν) : Integrable (fun x ↦ |u x|) ν :=
  ((Lp.memLp u).integrable one_le_two).abs
private lemma integral_abs_eq_inner_const_one [IsFiniteMeasure ν] (u : Lp ℝ 2 ν) :
    ∫ x, |u x| ∂ν = ⟪Lp.const 2 ν (1 : ℝ), |u|⟫_ℝ := by
  rw [L2.inner_def]; refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_const 2 ν (1 : ℝ), Lp.coeFn_abs u] with x hc habs
  simp only [RCLike.inner_apply, conj_trivial]; rw [hc, habs, Function.const_apply, mul_one]

/-- Continuity of $u \mapsto \int_X |u(x)| \, d\nu$ on $L^2(\nu)$ over a finite measure space. -/
theorem continuous_integral_abs_lp (ν : Measure X) [IsFiniteMeasure ν] :
    Continuous (fun u : Lp ℝ 2 ν ↦ ∫ x, |u x| ∂ν) := by
  rw [Metric.continuous_iff]; intro u ε hε
  set C : ℝ := ‖Lp.const 2 ν (1 : ℝ)‖ + 1; have hC : 0 < C := by positivity
  refine ⟨ε / C, div_pos hε hC, fun v hvu ↦ ?_⟩; rw [Real.dist_eq]; rw [dist_eq_norm] at hvu
  have hdiff : |(∫ x, |v x| ∂ν) - ∫ x, |u x| ∂ν| ≤ ∫ x, |(v - u) x| ∂ν := by
    rw [← integral_sub (integrable_abs_lp v) (integrable_abs_lp u)]
    refine abs_integral_le_integral_abs.trans
      (integral_mono_ae ((integrable_abs_lp v).sub (integrable_abs_lp u)).abs
        (integrable_abs_lp (v - u)) ?_)
    filter_upwards [Lp.coeFn_sub v u] with x hsub
    rw [hsub, Pi.sub_apply]; exact abs_abs_sub_abs_le_abs_sub (v x) (u x)
  have hcs : ∫ x, |(v - u) x| ∂ν ≤ ‖Lp.const 2 ν (1 : ℝ)‖ * ‖v - u‖ := by
    rw [integral_abs_eq_inner_const_one (v - u)]
    refine (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    exact norm_le_of_ae_abs_le
      (by filter_upwards [Lp.coeFn_abs (v - u)] with x hx; rw [hx, abs_abs])
  have hlt : ‖Lp.const 2 ν (1 : ℝ)‖ * ‖v - u‖ < ε := calc
    ‖Lp.const 2 ν (1 : ℝ)‖ * ‖v - u‖ ≤ C * ‖v - u‖ :=
      mul_le_mul_of_nonneg_right (by dsimp only [C]; linarith) (norm_nonneg _)
    _ < C * (ε / C) := mul_lt_mul_of_pos_left hvu hC
    _ = ε := mul_div_cancel₀ ε hC.ne'
  exact (hdiff.trans hcs).trans_lt hlt

/-- Convexity of $u \mapsto \int_X |u(x)| \, d\nu$ on $L^2(\nu)$ over a finite measure space. -/
theorem convexOn_integral_abs_lp (ν : Measure X) [IsFiniteMeasure ν] :
    ConvexOn ℝ Set.univ (fun u : Lp ℝ 2 ν ↦ ∫ x, |u x| ∂ν) := by
  refine ⟨convex_univ, fun u _ v _ t₁ t₂ ht₁ ht₂ _ ↦ ?_⟩; simp only [smul_eq_mul]
  rw [← integral_const_mul, ← integral_const_mul,
    ← integral_add ((integrable_abs_lp u).const_mul t₁) ((integrable_abs_lp v).const_mul t₂)]
  refine integral_mono_ae (integrable_abs_lp (t₁ • u + t₂ • v))
    (((integrable_abs_lp u).const_mul t₁).add ((integrable_abs_lp v).const_mul t₂)) ?_
  filter_upwards [Lp.coeFn_add (t₁ • u) (t₂ • v), Lp.coeFn_smul t₁ u, Lp.coeFn_smul t₂ v]
    with x hadd hsm₁ hsm₂
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hadd hsm₁ hsm₂; rw [hadd, hsm₁, hsm₂]
  exact (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul, abs_of_nonneg ht₁, abs_of_nonneg ht₂])

/-- Properness of `MonotoneOperator.indicatorEReal (lpBoxAdmissibleSet ν a b)` when $a \le b$ a.e.
-/
theorem isProperPotential_indicator_lpBoxAdmissibleSet {a b : Lp ℝ 2 ν} (hab : a ≤ᵐ[ν] b) :
    VariationalAnalysis.IsProperPotential
      (MonotoneOperator.indicatorEReal (lpBoxAdmissibleSet ν a b)) := by
  rw [VariationalAnalysis.isProperPotential_iff]
  have ha : a ∈ lpBoxAdmissibleSet ν a b := hab.mono fun _ hx ↦ ⟨le_rfl, hx⟩
  refine ⟨fun u ↦ ?_, a,
    by rw [MonotoneOperator.indicatorEReal_of_mem ha]; exact EReal.coe_ne_top 0⟩
  by_cases hu : u ∈ lpBoxAdmissibleSet ν a b
  · rw [MonotoneOperator.indicatorEReal_of_mem hu]; exact EReal.coe_ne_bot 0
  · rw [MonotoneOperator.indicatorEReal_of_notMem hu]; exact top_ne_bot
/-- Epigraphical convexity of `MonotoneOperator.indicatorEReal (lpBoxAdmissibleSet ν a b)`. -/
theorem convex_epigraph_indicator_lpBoxAdmissibleSet (ν : Measure X) (a b : Lp ℝ 2 ν) :
    Convex ℝ {q : Lp ℝ 2 ν × ℝ |
      MonotoneOperator.indicatorEReal (lpBoxAdmissibleSet ν a b) q.1 ≤ q.2} := by
  intro ⟨u₁, r₁⟩ h₁ ⟨u₂, r₂⟩ h₂ t₁ t₂ ht₁ ht₂ ht
  simp only [mem_ofPred_eq, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at h₁ h₂ ⊢
  have hmem {u : Lp ℝ 2 ν} {r : ℝ}
      (h : MonotoneOperator.indicatorEReal (lpBoxAdmissibleSet ν a b) u ≤ (r : EReal)) :
      u ∈ lpBoxAdmissibleSet ν a b ∧ 0 ≤ r := by
    by_cases hu : u ∈ lpBoxAdmissibleSet ν a b
    · rw [MonotoneOperator.indicatorEReal_of_mem hu, ← EReal.coe_zero, EReal.coe_le_coe_iff] at h
      exact ⟨hu, h⟩
    · rw [MonotoneOperator.indicatorEReal_of_notMem hu, top_le_iff] at h
      exact False.elim (EReal.coe_ne_top r h)
  obtain ⟨hu₁, hr₁⟩ := hmem h₁; obtain ⟨hu₂, hr₂⟩ := hmem h₂
  rw [MonotoneOperator.indicatorEReal_of_mem
    (convex_lpBoxAdmissibleSet ν a b hu₁ hu₂ ht₁ ht₂ ht), ← EReal.coe_zero, EReal.coe_le_coe_iff]
  nlinarith
/-- Lower semicontinuity of `MonotoneOperator.indicatorEReal (lpBoxAdmissibleSet ν a b)`. -/
theorem lowerSemicontinuous_indicator_lpBoxAdmissibleSet (ν : Measure X) (a b : Lp ℝ 2 ν) :
    LowerSemicontinuous (MonotoneOperator.indicatorEReal (lpBoxAdmissibleSet ν a b)) := by
  rw [lowerSemicontinuous_iff_isClosed_preimage]; intro y; induction y with
  | bot =>
    convert isClosed_empty using 1; ext u
    by_cases hu : u ∈ lpBoxAdmissibleSet ν a b <;> simp [hu]
  | top => convert isClosed_univ using 1; ext u; simp
  | coe r =>
    by_cases hr : 0 ≤ r
    · convert isClosed_lpBoxAdmissibleSet ν a b using 1; ext u
      by_cases hu : u ∈ lpBoxAdmissibleSet ν a b <;>
        simp [hu, ← EReal.coe_zero, EReal.coe_le_coe_iff, hr]
    · convert isClosed_empty using 1; ext u
      by_cases hu : u ∈ lpBoxAdmissibleSet ν a b <;>
        simp [hu, ← EReal.coe_zero, EReal.coe_le_coe_iff, hr]

/-- Properness of `sparseBoxPotential ν μ a b` whenever $a \le b$ almost everywhere. -/
theorem isProperPotential_sparseBoxPotential (μ : ℝ) {a b : Lp ℝ 2 ν} (hab : a ≤ᵐ[ν] b) :
    VariationalAnalysis.IsProperPotential (sparseBoxPotential ν μ a b) := by
  rw [VariationalAnalysis.isProperPotential_iff]
  have ha : a ∈ lpBoxAdmissibleSet ν a b := hab.mono fun _ hx ↦ ⟨le_rfl, hx⟩
  refine ⟨fun u ↦ EReal.add_ne_bot_iff.2 ⟨EReal.coe_ne_bot _,
    (isProperPotential_indicator_lpBoxAdmissibleSet hab).ne_bot u⟩, a, ?_⟩
  rw [sparseBoxPotential_of_mem μ ha]; exact EReal.coe_ne_top _
/-- Epigraphical convexity of `sparseBoxPotential ν μ a b` for $\mu \ge 0$ on a finite measure
space. -/
theorem convex_epigraph_sparseBoxPotential [IsFiniteMeasure ν] {μ : ℝ} (hμ : 0 ≤ μ)
    (a b : Lp ℝ 2 ν) :
    Convex ℝ {q : Lp ℝ 2 ν × ℝ | sparseBoxPotential ν μ a b q.1 ≤ q.2} := by
  intro ⟨u₁, r₁⟩ h₁ ⟨u₂, r₂⟩ h₂ t₁ t₂ ht₁ ht₂ ht
  simp only [mem_ofPred_eq, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at h₁ h₂ ⊢
  have hmem {u : Lp ℝ 2 ν} {r : ℝ} (h : sparseBoxPotential ν μ a b u ≤ (r : EReal)) :
      u ∈ lpBoxAdmissibleSet ν a b ∧ μ * ∫ x, |u x| ∂ν ≤ r := by
    by_cases hu : u ∈ lpBoxAdmissibleSet ν a b
    · rw [sparseBoxPotential_of_mem μ hu, EReal.coe_le_coe_iff] at h; exact ⟨hu, h⟩
    · rw [sparseBoxPotential_of_notMem μ hu, top_le_iff] at h
      exact False.elim (EReal.coe_ne_top r h)
  obtain ⟨hu₁, hr₁⟩ := hmem h₁; obtain ⟨hu₂, hr₂⟩ := hmem h₂
  rw [sparseBoxPotential_of_mem μ (convex_lpBoxAdmissibleSet ν a b hu₁ hu₂ ht₁ ht₂ ht),
    EReal.coe_le_coe_iff]
  have hconv := (convexOn_integral_abs_lp ν).2 (mem_univ u₁) (mem_univ u₂) ht₁ ht₂ ht
  simp only [smul_eq_mul] at hconv
  nlinarith [mul_le_mul_of_nonneg_left hconv hμ, mul_le_mul_of_nonneg_left hr₁ ht₁,
    mul_le_mul_of_nonneg_left hr₂ ht₂]
/-- Lower semicontinuity of `sparseBoxPotential ν μ a b` on a finite measure space. -/
theorem lowerSemicontinuous_sparseBoxPotential [IsFiniteMeasure ν] (μ : ℝ) (a b : Lp ℝ 2 ν) :
    LowerSemicontinuous (sparseBoxPotential ν μ a b) := by
  have hcont : Continuous (fun u : Lp ℝ 2 ν ↦ ((μ * ∫ x, |u x| ∂ν : ℝ) : EReal)) :=
    continuous_coe_real_ereal.comp (continuous_const.mul (continuous_integral_abs_lp ν))
  exact hcont.lowerSemicontinuous.add' (lowerSemicontinuous_indicator_lpBoxAdmissibleSet ν a b)
    fun u ↦ EReal.continuousAt_add
      (.inr (by by_cases hu : u ∈ lpBoxAdmissibleSet ν a b <;> simp [hu]))
      (.inl (EReal.coe_ne_bot _))

/-- Strong Hilbert-space proximal quadratic gap for `lpBoxClamp hab (lpShrinkage ν ζ w)`. -/
theorem lp_shrinkage_boxClamp_proximal_gap [IsFiniteMeasure ν] {a b : Lp ℝ 2 ν}
    (hab : a ≤ᵐ[ν] b) {ζ : ℝ} (hζ : 0 ≤ ζ) (w : Lp ℝ 2 ν) {u : Lp ℝ 2 ν}
    (hu : u ∈ lpBoxAdmissibleSet ν a b) :
    ζ * ∫ x, |lpBoxClamp hab (lpShrinkage ν ζ w) x| ∂ν +
        (1 / 2 : ℝ) * ‖lpBoxClamp hab (lpShrinkage ν ζ w) - w‖ ^ 2 +
        (1 / 2 : ℝ) * ‖u - lpBoxClamp hab (lpShrinkage ν ζ w)‖ ^ 2 ≤
      ζ * ∫ x, |u x| ∂ν + (1 / 2 : ℝ) * ‖u - w‖ ^ 2 := by
  set uStar : Lp ℝ 2 ν := lpBoxClamp hab (lpShrinkage ν ζ w)
  set f₁ : X → ℝ := fun x ↦ ζ * |uStar x| + (1 / 2 : ℝ) * ((uStar - w) x) ^ 2
  set f₂ : X → ℝ := fun x ↦ (1 / 2 : ℝ) * ((u - uStar) x) ^ 2
  set g : X → ℝ := fun x ↦ ζ * |u x| + (1 / 2 : ℝ) * ((u - w) x) ^ 2
  have hf₁ : Integrable f₁ ν := ((integrable_abs_lp uStar).const_mul ζ).add
    (((Lp.memLp (uStar - w)).integrable_sq).const_mul (1 / 2))
  have hf₂ : Integrable f₂ ν := ((Lp.memLp (u - uStar)).integrable_sq).const_mul (1 / 2)
  have hg : Integrable g ν := ((integrable_abs_lp u).const_mul ζ).add
    (((Lp.memLp (u - w)).integrable_sq).const_mul (1 / 2))
  have hlhs : ζ * ∫ x, |uStar x| ∂ν + (1 / 2 : ℝ) * ‖uStar - w‖ ^ 2 +
      (1 / 2 : ℝ) * ‖u - uStar‖ ^ 2 = ∫ x, (f₁ x + f₂ x) ∂ν := by
    rw [integral_add hf₁ hf₂, norm_sq_eq_integral_sq (uStar - w),
      norm_sq_eq_integral_sq (u - uStar)]; dsimp only [f₁, f₂]
    rw [integral_add ((integrable_abs_lp uStar).const_mul ζ)
      (((Lp.memLp (uStar - w)).integrable_sq).const_mul (1 / 2)),
      integral_const_mul, integral_const_mul, integral_const_mul]
  have hrhs : ζ * ∫ x, |u x| ∂ν + (1 / 2 : ℝ) * ‖u - w‖ ^ 2 = ∫ x, g x ∂ν := by
    rw [norm_sq_eq_integral_sq (u - w)]; dsimp only [g]
    rw [integral_add ((integrable_abs_lp u).const_mul ζ)
      (((Lp.memLp (u - w)).integrable_sq).const_mul (1 / 2)),
      integral_const_mul, integral_const_mul]
  rw [hlhs, hrhs]; refine integral_mono_ae (hf₁.add hf₂) hg ?_
  filter_upwards [hab, hu, lpBoxClamp_coeFn hab (lpShrinkage ν ζ w), lpShrinkage_coeFn hζ w,
    Lp.coeFn_sub uStar w, Lp.coeFn_sub u uStar, Lp.coeFn_sub u w]
    with x habx hux hclamp hsh hsub₁ hsub₂ hsub₃
  dsimp only [f₁, f₂, g]; rw [hsub₁, Pi.sub_apply, hsub₂, Pi.sub_apply, hsub₃, Pi.sub_apply]
  have huStar_x : uStar x = scalarBoxClamp (a x) (b x) (Real.softThreshold ζ (w x)) := by
    dsimp only [uStar]; rw [hclamp, hsh]
  rw [huStar_x]; exact scalar_shrinkage_boxClamp_proximal_gap habx hζ hux

/-- Exact proximal operator of `sparseBoxPotential ν μ a b` on $L^2(\nu)$. -/
theorem proximalOp_sparseBoxPotential [IsFiniteMeasure ν] {μ : ℝ} (hμ : 0 ≤ μ)
    {a b : Lp ℝ 2 ν} (hab : a ≤ᵐ[ν] b) {τ : ℝ} (hτ : 0 < τ) (w : Lp ℝ 2 ν) :
    VariationalAnalysis.proximalOp (sparseBoxPotential ν μ a b) (Real.toNNReal τ) w =
      lpBoxClamp hab (lpShrinkage ν (τ * μ) w) := by
  symm
  refine (isMinOn_proximal_iff (isProperPotential_sparseBoxPotential μ hab)
    (convex_epigraph_sparseBoxPotential hμ a b) (lowerSemicontinuous_sparseBoxPotential μ a b)
    hτ w _).1 (isMinOn_univ_iff.2 fun u ↦ ?_)
  set uStar : Lp ℝ 2 ν := lpBoxClamp hab (lpShrinkage ν (τ * μ) w)
  rw [sparseBoxPotential_of_mem μ (lpBoxClamp_mem hab _)]
  by_cases hu : u ∈ lpBoxAdmissibleSet ν a b
  · rw [sparseBoxPotential_of_mem μ hu, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff]
    have hgap := lp_shrinkage_boxClamp_proximal_gap hab (mul_nonneg hτ.le hμ) w hu
    have hnn : 0 ≤ (1 / 2 : ℝ) * ‖u - uStar‖ ^ 2 := by positivity
    have hmul : τ * (μ * ∫ x, |uStar x| ∂ν + (1 / (2 * τ)) * ‖uStar - w‖ ^ 2) ≤
        τ * (μ * ∫ x, |u x| ∂ν + (1 / (2 * τ)) * ‖u - w‖ ^ 2) := by
      have h1 : τ * (μ * ∫ x, |uStar x| ∂ν + (1 / (2 * τ)) * ‖uStar - w‖ ^ 2) =
          (τ * μ) * ∫ x, |uStar x| ∂ν + (1 / 2 : ℝ) * ‖uStar - w‖ ^ 2 := by field_simp [hτ.ne']
      have h2 : τ * (μ * ∫ x, |u x| ∂ν + (1 / (2 * τ)) * ‖u - w‖ ^ 2) =
          (τ * μ) * ∫ x, |u x| ∂ν + (1 / 2 : ℝ) * ‖u - w‖ ^ 2 := by field_simp [hτ.ne']
      rw [h1, h2]; dsimp only [uStar] at *; linarith
    exact le_of_mul_le_mul_left hmul hτ
  · rw [sparseBoxPotential_of_notMem μ hu, EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]
    exact le_top

/-- Exact proximal operator of the $L^2(\nu)$ box indicator on any measure space. -/
theorem proximalOp_indicator_lpBoxAdmissibleSet {a b : Lp ℝ 2 ν} (hab : a ≤ᵐ[ν] b)
    {τ : ℝ} (hτ : 0 < τ) (w : Lp ℝ 2 ν) :
    VariationalAnalysis.proximalOp
        (MonotoneOperator.indicatorEReal (lpBoxAdmissibleSet ν a b)) (Real.toNNReal τ) w =
      lpBoxClamp hab w := by
  symm
  refine (isMinOn_proximal_iff (isProperPotential_indicator_lpBoxAdmissibleSet hab)
    (convex_epigraph_indicator_lpBoxAdmissibleSet ν a b)
    (lowerSemicontinuous_indicator_lpBoxAdmissibleSet ν a b) hτ w _).1
    (isMinOn_univ_iff.2 fun u ↦ ?_)
  rw [MonotoneOperator.indicatorEReal_of_mem (lpBoxClamp_mem hab w), zero_add]
  by_cases hu : u ∈ lpBoxAdmissibleSet ν a b
  · rw [MonotoneOperator.indicatorEReal_of_mem hu, zero_add, EReal.coe_le_coe_iff]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [norm_sq_eq_integral_sq (lpBoxClamp hab w - w), norm_sq_eq_integral_sq (u - w)]
    refine integral_mono_ae (Lp.memLp _).integrable_sq (Lp.memLp _).integrable_sq ?_
    filter_upwards [hab, hu, lpBoxClamp_coeFn hab w, Lp.coeFn_sub (lpBoxClamp hab w) w,
      Lp.coeFn_sub u w] with x habx hux hc hsub₁ hsub₂
    rw [hsub₁, Pi.sub_apply, hsub₂, Pi.sub_apply, hc]
    nlinarith [scalarBoxClamp_vi (w := w x) habx hux,
      sq_nonneg (u x - scalarBoxClamp (a x) (b x) (w x))]
  · rw [MonotoneOperator.indicatorEReal_of_notMem hu,
      EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]
    exact le_top

section ClosedFormSteps

variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
  (S : Lp ℝ 2 ν →L[ℝ] Y)

/-- Exact closed-form primal update step for sparse $L^1(\nu) + I_{U_{\mathrm{ad}}}$ control. -/
theorem pdPrimalStep_sparseBoxPotential [IsFiniteMeasure ν] {α μ : ℝ} (hα : 0 ≤ α) (hμ : 0 ≤ μ)
    {a b : Lp ℝ 2 ν} (hab : a ≤ᵐ[ν] b) {r : ℝ} (hr : 0 < r) (u : Lp ℝ 2 ν) (p : Y) :
    pdPrimalStep S α (sparseBoxPotential ν μ a b) r u p =
      lpBoxClamp hab (lpShrinkage ν (μ * r / (α * r + 1))
        ((α * r + 1)⁻¹ • (u - r • ContinuousLinearMap.adjoint S p))) := by
  have hden : 0 < 1 + r * α := by positivity
  rw [pdPrimalStep_eq_proximalOp_rescaled S hα (isProperPotential_sparseBoxPotential μ hab)
    (convex_epigraph_sparseBoxPotential hμ a b) (lowerSemicontinuous_sparseBoxPotential μ a b)
    hr u p, proximalOp_sparseBoxPotential hμ hab (div_pos hr hden)]
  rw [show r / (1 + r * α) * μ = μ * r / (α * r + 1) by ring, show 1 + r * α = α * r + 1 by ring]
/-- Exact closed-form linearized ADMM $u$-update step for sparse + box control. -/
theorem ladmmUStep_sparseBoxPotential [IsFiniteMeasure ν] {α μ : ℝ} (hα : 0 ≤ α) (hμ : 0 ≤ μ)
    {a b : Lp ℝ 2 ν} (hab : a ≤ᵐ[ν] b) {r : ℝ} (hr : 0 < r) (s : ℝ) (u : Lp ℝ 2 ν)
    (yNext lam : Y) :
    ladmmUStep S α (sparseBoxPotential ν μ a b) r s u yNext lam =
      lpBoxClamp hab (lpShrinkage ν (μ * r / (α * r + 1))
        ((α * r + 1)⁻¹ • (u - r • ContinuousLinearMap.adjoint S (lam + s • (S u - yNext))))) := by
  rw [ladmmUStep_def, pdPrimalStep_sparseBoxPotential S hα hμ hab hr]

/-- Exact closed-form primal update step for pure box-constrained control. -/
theorem pdPrimalStep_boxIndicator {α : ℝ} (hα : 0 ≤ α) {a b : Lp ℝ 2 ν} (hab : a ≤ᵐ[ν] b)
    {r : ℝ} (hr : 0 < r) (u : Lp ℝ 2 ν) (p : Y) :
    pdPrimalStep S α (MonotoneOperator.indicatorEReal (lpBoxAdmissibleSet ν a b)) r u p =
      lpBoxClamp hab (-((α + 1 / r)⁻¹ • (ContinuousLinearMap.adjoint S p - (1 / r) • u))) := by
  have hden : 0 < 1 + r * α := by positivity
  rw [pdPrimalStep_eq_proximalOp_rescaled S hα
    (isProperPotential_indicator_lpBoxAdmissibleSet hab)
    (convex_epigraph_indicator_lpBoxAdmissibleSet ν a b)
    (lowerSemicontinuous_indicator_lpBoxAdmissibleSet ν a b) hr u p,
    proximalOp_indicator_lpBoxAdmissibleSet hab (div_pos hr hden)]
  congr 1
  have hinv : (α + 1 / r)⁻¹ = (1 + r * α)⁻¹ * r := by
    have hαr : α + 1 / r = (1 + r * α) / r := by field_simp [hr.ne']; ring
    rw [hαr, inv_div, div_eq_mul_inv, mul_comm]
  have hmul : (1 + r * α)⁻¹ * r * (1 / r) = (1 + r * α)⁻¹ := by field_simp [hr.ne']
  calc (1 + r * α)⁻¹ • (u - r • ContinuousLinearMap.adjoint S p)
      = (1 + r * α)⁻¹ • u - ((1 + r * α)⁻¹ * r) • ContinuousLinearMap.adjoint S p := by
        rw [smul_sub, smul_smul]
    _ = -((α + 1 / r)⁻¹ • (ContinuousLinearMap.adjoint S p - (1 / r) • u)) := by
        rw [hinv, smul_sub, smul_smul, hmul, neg_sub]
/-- Exact closed-form linearized ADMM $u$-update step for pure box-constrained control. -/
theorem ladmmUStep_boxIndicator {α : ℝ} (hα : 0 ≤ α) {a b : Lp ℝ 2 ν} (hab : a ≤ᵐ[ν] b)
    {r : ℝ} (hr : 0 < r) (s : ℝ) (u : Lp ℝ 2 ν) (yNext lam : Y) :
    ladmmUStep S α (MonotoneOperator.indicatorEReal (lpBoxAdmissibleSet ν a b)) r s u yNext lam =
      lpBoxClamp hab (-((α + 1 / r)⁻¹ •
        (ContinuousLinearMap.adjoint S (lam + s • (S u - yNext)) - (1 / r) • u))) := by
  rw [ladmmUStep_def, pdPrimalStep_boxIndicator S hα hab hr]

end ClosedFormSteps

end SparseBoxPotentialAndProximal

/-! ### Manufactured Exact-Solution Optimality Criteria -/

section ManufacturedOptimality

variable {X : Type*} [MeasurableSpace X] {ν : Measure X}
  {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
  (S : Lp ℝ 2 ν →L[ℝ] Y) (y_d : Y)

/-- Exact ADMM saddle-point and reduced-objective optimality criterion for a manufactured
box-constrained control pair $(u^\star, y^\star)$ satisfying $y^\star = S u^\star$ and
$u^\star = P_{U_{\mathrm{ad}}}(-\alpha^{-1} S^*(y^\star - y_d))$. -/
theorem isControlSaddlePoint_of_boxClamp_adjoint {α : ℝ} (hα : 0 < α) {a b : Lp ℝ 2 ν}
    (hab : a ≤ᵐ[ν] b) {uStar : Lp ℝ 2 ν} {yStar : Y}
    (huStar : uStar = lpBoxClamp hab (-(α⁻¹ • ContinuousLinearMap.adjoint S (yStar - y_d))))
    (hyStar : yStar = S uStar) :
    IsControlSaddlePoint S y_d α (MonotoneOperator.indicatorEReal (lpBoxAdmissibleSet ν a b))
        uStar yStar (yStar - y_d) ∧
      IsMinOn (optimalControlReducedObj S y_d α
        (MonotoneOperator.indicatorEReal (lpBoxAdmissibleSet ν a b))) Set.univ uStar := by
  set θ : Lp ℝ 2 ν → EReal := MonotoneOperator.indicatorEReal (lpBoxAdmissibleSet ν a b)
  set w : Lp ℝ 2 ν := -(α⁻¹ • ContinuousLinearMap.adjoint S (yStar - y_d))
  have hθ_prop := isProperPotential_indicator_lpBoxAdmissibleSet hab
  have hθ_conv := convex_epigraph_indicator_lpBoxAdmissibleSet ν a b
  have hkkt : IsControlKKTPoint S y_d α θ uStar yStar (yStar - y_d) := by
    rw [isControlKKTPoint_iff]; refine ⟨?_, by abel, by rw [hyStar]; abel⟩
    have hcone := congrFun (MonotoneOperator.subdifferential_indicatorEReal_eq_convexNormalCone
      (lpBoxAdmissibleSet ν a b)) uStar
    dsimp only [θ]; rw [hcone, VariationalAnalysis.mem_convexNormalCone_iff]
    refine ⟨huStar ▸ lpBoxClamp_mem hab w, fun u hu ↦ ?_⟩
    have hgrad : -(α • uStar + ContinuousLinearMap.adjoint S (yStar - y_d)) =
        -(α • (uStar - w)) := by
      congr 1; dsimp only [w]
      rw [sub_neg_eq_add, smul_add, smul_smul, mul_inv_cancel₀ hα.ne', one_smul]
    rw [hgrad, inner_neg_left, real_inner_smul_left, neg_nonpos, L2.inner_def]
    refine mul_nonneg hα.le (integral_nonneg_of_ae ?_)
    filter_upwards [hab, hu, lpBoxClamp_coeFn hab w, Lp.coeFn_sub uStar w,
      Lp.coeFn_sub u uStar] with x habx hux hc hsub₁ hsub₂
    simp only [RCLike.inner_apply, conj_trivial]
    rw [hsub₁, Pi.sub_apply, hsub₂, Pi.sub_apply, huStar, hc, mul_comm]
    exact scalarBoxClamp_vi habx hux
  have hsad : IsControlSaddlePoint S y_d α θ uStar yStar (yStar - y_d) :=
    (isControlSaddlePoint_iff_isControlKKTPoint hα.le hθ_prop hθ_conv).2 hkkt
  have hpd := (isControlSaddlePoint_iff_isPdSaddlePoint hθ_prop.ne_bot hθ_prop.exists_ne_top).1 hsad
  exact ⟨hsad, ((isPdSaddlePoint_iff_isMinOn hα.le hθ_prop hθ_conv).1 hpd.2).2⟩
/-- Exact ADMM saddle-point and reduced-objective optimality criterion for sparse + box control
when $y^\star = S u^\star$ and
$u^\star = P_{U_{\mathrm{ad}}}(\mathbb{S}_{\mu / \alpha}(-\alpha^{-1} S^*(y^\star - y_d)))$. -/
theorem isControlSaddlePoint_of_shrinkage_boxClamp_adjoint [IsFiniteMeasure ν] {α μ : ℝ}
    (hα : 0 < α) (hμ : 0 ≤ μ) {a b : Lp ℝ 2 ν} (hab : a ≤ᵐ[ν] b) {uStar : Lp ℝ 2 ν} {yStar : Y}
    (huStar : uStar = lpBoxClamp hab
      (lpShrinkage ν (μ / α) (-(α⁻¹ • ContinuousLinearMap.adjoint S (yStar - y_d)))))
    (hyStar : yStar = S uStar) :
    IsControlSaddlePoint S y_d α (sparseBoxPotential ν μ a b) uStar yStar (yStar - y_d) ∧
      IsMinOn (optimalControlReducedObj S y_d α (sparseBoxPotential ν μ a b)) Set.univ uStar := by
  set θ : Lp ℝ 2 ν → EReal := sparseBoxPotential ν μ a b
  have hθ_prop := isProperPotential_sparseBoxPotential μ hab
  have hθ_conv := convex_epigraph_sparseBoxPotential hμ a b
  have hθ_lsc := lowerSemicontinuous_sparseBoxPotential μ a b
  set w : Lp ℝ 2 ν := -(α⁻¹ • ContinuousLinearMap.adjoint S (yStar - y_d))
  have hprox : uStar = VariationalAnalysis.proximalOp θ (Real.toNNReal α⁻¹) w := by
    rw [huStar, proximalOp_sparseBoxPotential hμ hab (inv_pos.2 hα), show α⁻¹ * μ = μ / α by ring]
  have hmin_prox := (isMinOn_proximal_iff hθ_prop hθ_conv hθ_lsc (inv_pos.2 hα) w uStar).2 hprox
  have huStar_top : θ uStar ≠ ⊤ := by
    dsimp only [θ]; rw [sparseBoxPotential_of_mem μ (huStar ▸ lpBoxClamp_mem hab _)]
    exact EReal.coe_ne_top _
  have hsub : -(α • uStar + ContinuousLinearMap.adjoint S (yStar - y_d)) ∈
      TauCeti.subdifferential (innerₗ (Lp ℝ 2 ν)) θ uStar := by
    refine mem_subdifferential_of_isMinOn_add_quad
      (Q := fun z : Lp ℝ 2 ν ↦ (1 / (2 * α⁻¹)) * ‖z - w‖ ^ 2)
      hθ_conv hθ_prop.ne_bot huStar_top (fun z ↦ ?_) (fun z ↦ ?_)
    · have hz := isMinOn_univ_iff.1 hmin_prox z; rwa [add_comm (θ uStar), add_comm (θ z)] at hz
    · refine ⟨(α / 2) * ‖z - uStar‖ ^ 2, fun t ↦ ?_⟩
      have hgrad : α • (uStar - w) = α • uStar + ContinuousLinearMap.adjoint S (yStar - y_d) := by
        dsimp only [w]; rw [sub_neg_eq_add, smul_add, smul_smul, mul_inv_cancel₀ hα.ne', one_smul]
      rw [show 1 / (2 * α⁻¹) = α / 2 by field_simp [hα.ne'],
        show uStar + t • (z - uStar) - w = (uStar - w) + t • (z - uStar) by abel,
        norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, real_inner_smul_right,
        ← hgrad, real_inner_smul_right, real_inner_comm (uStar - w) (z - uStar)]; ring
  have hkkt : IsControlKKTPoint S y_d α θ uStar yStar (yStar - y_d) :=
    isControlKKTPoint_iff.2 ⟨hsub, by abel, by rw [hyStar]; abel⟩
  have hsad := (isControlSaddlePoint_iff_isControlKKTPoint hα.le hθ_prop hθ_conv).2 hkkt
  have hpd := (isControlSaddlePoint_iff_isPdSaddlePoint hθ_prop.ne_bot hθ_prop.exists_ne_top).1 hsad
  exact ⟨hsad, ((isPdSaddlePoint_iff_isMinOn hα.le hθ_prop hθ_conv).1 hpd.2).2⟩
/-- Inhomogeneous affine-state optimality criterion: if $y^\star = S u^\star + y_0$ and
$u^\star = P_{U_{\mathrm{ad}}}(-\alpha^{-1} S^*(y^\star - y_d))$, then $(u^\star, y^\star)$
globally minimizes `optimalControlConstrainedObj` over $\{(u, y) \mid y = S u + y_0\}$. -/
theorem isMinOn_optimalControlConstrainedObj_affine_of_boxClamp_adjoint (y₀ : Y) {α : ℝ}
    (hα : 0 < α) {a b : Lp ℝ 2 ν} (hab : a ≤ᵐ[ν] b) {uStar : Lp ℝ 2 ν} {yStar : Y}
    (huStar : uStar = lpBoxClamp hab (-(α⁻¹ • ContinuousLinearMap.adjoint S (yStar - y_d))))
    (hyStar : yStar = S uStar + y₀) :
    IsControlSaddlePoint S (y_d - y₀) α
        (MonotoneOperator.indicatorEReal (lpBoxAdmissibleSet ν a b)) uStar (S uStar)
        (yStar - y_d) ∧
      IsMinOn (fun p : Lp ℝ 2 ν × Y ↦ optimalControlConstrainedObj y_d α
        (MonotoneOperator.indicatorEReal (lpBoxAdmissibleSet ν a b)) p.1 p.2)
        {p : Lp ℝ 2 ν × Y | p.2 = S p.1 + y₀} (uStar, yStar) := by
  have hdiff : S uStar - (y_d - y₀) = yStar - y_d := by rw [hyStar]; abel
  obtain ⟨hsad, hmin⟩ := isControlSaddlePoint_of_boxClamp_adjoint S (y_d - y₀) hα hab
    (by rw [hdiff]; exact huStar) rfl
  rw [hdiff] at hsad; refine ⟨hsad, isMinOn_iff.2 ?_⟩
  rintro ⟨u, y⟩ (hy : y = S u + y₀); dsimp only
  rw [hyStar, hy, optimalControlConstrainedObj_affine_eq S y_d y₀,
    optimalControlConstrainedObj_affine_eq S y_d y₀]
  exact isMinOn_univ_iff.1 hmin u

end ManufacturedOptimality

end Papers.arxiv_2307_00296
