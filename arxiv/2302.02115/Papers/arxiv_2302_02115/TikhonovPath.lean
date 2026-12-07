module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Szilárd Csaba László, "On the convergence
   of an inertial proximal algorithm with a Tikhonov regularization term", arXiv:2302.02115,
   https://arxiv.org/abs/2302.02115v4. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.VariationalAnalysis.TikhonovRegularization
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.InnerProductSpace.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2302_02115.Algorithm
public import TauCeti.Analysis.Convex.Subdifferential

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Tikhonov Path Specialization and Discrete Lyapunov Infrastructure

Sequence-indexed Tikhonov regularization estimates, specializations along $c_k = c / k^p$, the
general discrete Lyapunov energy and one-step inequality, and power-schedule asymptotic
positivity, exact order estimates, and summed energy inequalities for Szilárd Csaba László's
preprint *On the convergence of an inertial proximal algorithm with a Tikhonov regularization term*
(`arXiv:2302.02115v4`). All results are proved under standard Lean axioms.

## Main declarations

- **Sequence Tikhonov path inequalities**: `norm_tikhonovMin_seq_sub_sq_le_inner_right`,
  `norm_tikhonovMin_seq_sub_sq_le_inner_left`, `monotoneOn_norm_tikhonovMin_seq`,
  `norm_tikhonovMin_seq_le_norm`, `inner_tikhonovMin_seq_nonneg`,
  `norm_sq_sub_ge_of_tikhonovMin_seq`, `inner_tikhonovMin_seq_bounds`,
  `norm_tikhonovMin_seq_sub_le`, `tendsto_tikhonovMin_seq`.
- **Polynomial Tikhonov schedule specializations**:
  `neg_smul_tikhonovMin_tikhSeq_mem_subdifferential`, `tikhonovFunc_tikhSeq_add_sq_le`,
  `toReal_sub_toReal_le_tikhonovFunc_sub`, `norm_tikhonovMin_tikhSeq_le_of_isMinOn`,
  `eventually_norm_tikhonovMin_tikhSeq_succ_sub_le`,
  `eventually_norm_tikhonovMin_tikhSeq_sub_pred_le`, `tikhonovMin_tikhSeq_sub_pred_isBigO`,
  `tendsto_tikhonovMin_tikhSeq`.
- **General discrete Lyapunov schedules and step inequality**: `sec3Mu`, `sec3Nu`, `sec3Sigma`,
  `sec3Xi`, `sec3M`, `sec3N`, `sec3Eta`, `sec3T`, `sec3A`, `sec3S`, `sec3V`, `sec3Energy`,
  `sec3Energy_components_le`, `sec3Energy_nonneg`, `sec3Energy_step_le`.
- **Power-schedule asymptotics and summed Lyapunov inequality**: `tendsto_sec3Mu_rpow_div` through
  `tendsto_sec3A_rpow_div`, `sec3S_rpow_isBigO`, `summable_sec3S_rpow`,
  `sec3S_rpow_crit_isBigO`, `sec3Energy_rpow_sum_le_from`, `sec3Energy_rpow_sum_le`.

## Source correspondence

- `\label{lfosapen}`: `norm_tikhonovMin_seq_sub_sq_le_inner_right` through
  `tendsto_tikhonovMin_seq`.
- `(fontos0)`, `(fontos3)`, `(fontos5)`:
  `neg_smul_tikhonovMin_tikhSeq_mem_subdifferential` through
  `tikhonovMin_tikhSeq_sub_pred_isBigO`.
- `(Lyapunovstr)`, `(forEkstrdecay11)`, `(forEkstrdecay111)`: `sec3Mu` through `sec3Energy_step_le`.
- `(ordmu)`–`(ordt)`, `(Sk)`, `(forEkstrdecayfi)`: `tendsto_sec3Mu_rpow_div` through
  `sec3Energy_rpow_sum_le`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Finset Set Topology
open VariationalAnalysis (tikhonovFunc tikhonovMin)
open scoped Asymptotics InnerProductSpace

namespace Papers.arxiv_2302_02115

/-! ### 1. Sequence Tikhonov path inequalities and `tikhSeq` specializations -/

section SequenceTikhonovPath

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {f : H → EReal} (hf : VariationalAnalysis.IsProperPotential f)
  (hconv : Convex ℝ {p : H × ℝ | f p.1 ≤ p.2}) (hlsc : LowerSemicontinuous f)
include hf hconv hlsc

/-- Right inner-product inequality along a positive nonincreasing parameter sequence. -/
theorem norm_tikhonovMin_seq_sub_sq_le_inner_right {ε : ℕ → ℝ} {k : ℕ}
    (hε : 0 < ε (k + 1)) (hle : ε (k + 1) ≤ ε k) :
    ‖tikhonovMin f (ε (k + 1)) - tikhonovMin f (ε k)‖ ^ 2 ≤ ((ε k - ε (k + 1)) / ε (k + 1)) *
      ⟪tikhonovMin f (ε k), tikhonovMin f (ε (k + 1)) - tikhonovMin f (ε k)⟫_ℝ :=
  VariationalAnalysis.mul_inner_tikhonovMin_sub_ge_right hf hconv hlsc hε hle

/-- Left inner-product inequality along a positive nonincreasing parameter sequence. -/
theorem norm_tikhonovMin_seq_sub_sq_le_inner_left {ε : ℕ → ℝ} {k : ℕ}
    (hε : 0 < ε (k + 1)) (hle : ε (k + 1) ≤ ε k) :
    ‖tikhonovMin f (ε (k + 1)) - tikhonovMin f (ε k)‖ ^ 2 ≤ ((ε k - ε (k + 1)) / ε k) *
      ⟪tikhonovMin f (ε (k + 1)), tikhonovMin f (ε (k + 1)) - tikhonovMin f (ε k)⟫_ℝ :=
  VariationalAnalysis.mul_inner_tikhonovMin_sub_ge_left hf hconv hlsc hε hle

/-- Monotonicity of $\|\bar{x}_k\|$ along a positive nonincreasing sequence for $k \ge 1$. -/
theorem monotoneOn_norm_tikhonovMin_seq {ε : ℕ → ℝ} (hε_pos : ∀ k ≥ 1, 0 < ε k)
    (hε_anti : AntitoneOn ε (Set.Ici 1)) :
    MonotoneOn (fun k : ℕ ↦ ‖tikhonovMin f (ε k)‖) (Set.Ici 1) :=
  fun _ hi j hj hij ↦ VariationalAnalysis.norm_tikhonovMin_le_of_le hf hconv hlsc
    (hε_pos j hj) (hε_anti hi hj hij)

/-- One-step norm monotonicity $\|\bar{x}_k\| \le \|\bar{x}_{k+1}\|$. -/
theorem norm_tikhonovMin_seq_le_norm {ε : ℕ → ℝ} {k : ℕ} (hε : 0 < ε (k + 1))
    (hle : ε (k + 1) ≤ ε k) : ‖tikhonovMin f (ε k)‖ ≤ ‖tikhonovMin f (ε (k + 1))‖ :=
  VariationalAnalysis.norm_tikhonovMin_le_of_le hf hconv hlsc hε hle

/-- Acute-angle positivity $\langle \bar{x}_{k+1}, \bar{x}_k \rangle \ge 0$. -/
theorem inner_tikhonovMin_seq_nonneg {ε : ℕ → ℝ} {k : ℕ} (hε : 0 < ε (k + 1))
    (hle : ε (k + 1) ≤ ε k) : 0 ≤ ⟪tikhonovMin f (ε (k + 1)), tikhonovMin f (ε k)⟫_ℝ :=
  VariationalAnalysis.inner_tikhonovMin_nonneg hf hconv hlsc hε hle

/-- Squared-norm gap lower bound along a positive strictly decreasing parameter sequence. -/
theorem norm_sq_sub_ge_of_tikhonovMin_seq {ε : ℕ → ℝ} {k : ℕ} (hε : 0 < ε (k + 1))
    (hlt : ε (k + 1) < ε k) :
    ((ε k + ε (k + 1)) / (ε k - ε (k + 1))) *
        ‖tikhonovMin f (ε (k + 1)) - tikhonovMin f (ε k)‖ ^ 2 ≤
      ‖tikhonovMin f (ε (k + 1))‖ ^ 2 - ‖tikhonovMin f (ε k)‖ ^ 2 :=
  VariationalAnalysis.norm_sq_sub_ge_of_tikhonovMin hf hconv hlsc hε hlt

/-- Two-sided inner-product bounds for $\langle \bar{x}_{k+1}, \bar{x}_k \rangle$. -/
theorem inner_tikhonovMin_seq_bounds {ε : ℕ → ℝ} {k : ℕ} (hε : 0 < ε (k + 1))
    (hlt : ε (k + 1) < ε k) :
    ‖tikhonovMin f (ε k)‖ ^ 2 + (ε (k + 1) / (ε k - ε (k + 1))) *
        ‖tikhonovMin f (ε (k + 1)) - tikhonovMin f (ε k)‖ ^ 2 ≤
      ⟪tikhonovMin f (ε (k + 1)), tikhonovMin f (ε k)⟫_ℝ ∧
    ⟪tikhonovMin f (ε (k + 1)), tikhonovMin f (ε k)⟫_ℝ ≤
      ‖tikhonovMin f (ε (k + 1))‖ ^ 2 - (ε k / (ε k - ε (k + 1))) *
        ‖tikhonovMin f (ε (k + 1)) - tikhonovMin f (ε k)‖ ^ 2 :=
  VariationalAnalysis.inner_tikhonovMin_bounds hf hconv hlsc hε hlt

/-- Quantitative step-variation bound for the sequence-indexed Tikhonov path. -/
theorem norm_tikhonovMin_seq_sub_le {ε : ℕ → ℝ} {k : ℕ} (hε : 0 < ε (k + 1))
    (hle : ε (k + 1) ≤ ε k) : ‖tikhonovMin f (ε (k + 1)) - tikhonovMin f (ε k)‖ ≤
      min (((ε k - ε (k + 1)) / ε (k + 1)) * ‖tikhonovMin f (ε k)‖)
        (((ε k - ε (k + 1)) / ε k) * ‖tikhonovMin f (ε (k + 1))‖) :=
  VariationalAnalysis.norm_tikhonovMin_sub_le hf hconv hlsc hε hle

/-- Strong convergence of the sequence-indexed Tikhonov path when $\varepsilon_k \to 0^+$. -/
theorem tendsto_tikhonovMin_seq {ε : ℕ → ℝ} (hε_pos : ∀ᶠ k : ℕ in atTop, 0 < ε k)
    (hε_lim : Tendsto ε atTop (𝓝 0)) {xStar : H} (hxStar_min : IsMinOn f Set.univ xStar)
    (hxStar_norm : ∀ y : H, IsMinOn f Set.univ y → ‖xStar‖ ≤ ‖y‖) :
    Tendsto (fun k : ℕ ↦ tikhonovMin f (ε k)) atTop (𝓝 xStar) :=
  (VariationalAnalysis.tendsto_tikhonovMin hf hconv hlsc hxStar_min hxStar_norm).comp
    (tendsto_nhdsWithin_iff.mpr ⟨hε_lim, hε_pos⟩)

end SequenceTikhonovPath

section TikhSeqSpecializations

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {f : H → EReal} (hf : VariationalAnalysis.IsProperPotential f)
  (hconv : Convex ℝ {p : H × ℝ | f p.1 ≤ p.2}) (hlsc : LowerSemicontinuous f)
include hf hconv hlsc

/-- First-order inclusion $-c_k \bar{x}_k \in \partial f(\bar{x}_k)$ along $c_k = c / k^p$. -/
theorem neg_smul_tikhonovMin_tikhSeq_mem_subdifferential {c : ℝ} (hc : 0 < c) (p : ℝ) {k : ℕ}
    (hk : 1 ≤ k) : -(tikhSeq c p k • tikhonovMin f (tikhSeq c p k)) ∈
      TauCeti.subdifferential (innerₗ H) f (tikhonovMin f (tikhSeq c p k)) :=
  VariationalAnalysis.neg_smul_tikhonovMin_mem_subdifferential hf hconv hlsc (tikhSeq_pos hc p hk)

/-- Quadratic growth of $f_k$ around $\bar{x}_k$ along $c_k = c / k^p$. -/
theorem tikhonovFunc_tikhSeq_add_sq_le {c : ℝ} (hc : 0 < c) (p : ℝ) {k : ℕ} (hk : 1 ≤ k)
    {x : H} (hx : f x ≠ ⊤) :
    (tikhonovFunc f (tikhSeq c p k) (tikhonovMin f (tikhSeq c p k))).toReal +
      (tikhSeq c p k / 2) * ‖x - tikhonovMin f (tikhSeq c p k)‖ ^ 2 ≤
      (tikhonovFunc f (tikhSeq c p k) x).toReal :=
  VariationalAnalysis.tikhonovFunc_tikhonovMin_add_sq_le hf hconv hlsc (tikhSeq_pos hc p hk) hx

/-- Value-gap comparison $f(x) - f(y) \le f_k(x) - f_k(\bar{x}_k) + \frac{c_k}{2}\|y\|^2$. -/
theorem toReal_sub_toReal_le_tikhonovFunc_sub {c : ℝ} (hc : 0 < c) (p : ℝ) {k : ℕ} (hk : 1 ≤ k)
    {x y : H} (hx : f x ≠ ⊤) (hy : f y ≠ ⊤) : (f x).toReal - (f y).toReal ≤
      (tikhonovFunc f (tikhSeq c p k) x).toReal - (tikhonovFunc f (tikhSeq c p k)
        (tikhonovMin f (tikhSeq c p k))).toReal + (tikhSeq c p k / 2) * ‖y‖ ^ 2 := by
  set ox := tikhonovMin f (tikhSeq c p k); have hε := tikhSeq_pos hc p hk
  have hmin_real := EReal.toReal_le_toReal (isMinOn_univ_iff.mp
    (VariationalAnalysis.isMinOn_tikhonovFunc_tikhonovMin hf hconv hlsc hε) y)
    (VariationalAnalysis.tikhonovFunc_ne_bot_iff.mpr (hf.ne_bot ox))
    (VariationalAnalysis.tikhonovFunc_ne_top_iff.mpr hy)
  have hfx := VariationalAnalysis.toReal_tikhonovFunc (hf.ne_bot x) hx (ε := tikhSeq c p k)
  have hfy := VariationalAnalysis.toReal_tikhonovFunc (hf.ne_bot y) hy (ε := tikhSeq c p k)
  linarith [mul_nonneg (half_pos hε).le (sq_nonneg ‖x‖)]

/-- Radial domination $\|\bar{x}_k\| \le \|y\|$ for any global minimizer $y$. -/
theorem norm_tikhonovMin_tikhSeq_le_of_isMinOn {c : ℝ} (hc : 0 < c) (p : ℝ) {k : ℕ}
    (hk : 1 ≤ k) {y : H} (hy : IsMinOn f Set.univ y) :
    ‖tikhonovMin f (tikhSeq c p k)‖ ≤ ‖y‖ :=
  VariationalAnalysis.norm_tikhonovMin_le_of_isMinOn hf hconv hlsc (tikhSeq_pos hc p hk) hy

/-- Discrete path variation estimate along $c_k = c / k^p$ ($c > 0$, $p > 0$). -/
theorem eventually_norm_tikhonovMin_tikhSeq_succ_sub_le {c p p₁ : ℝ} (hc : 0 < c)
    (hp : 0 < p) (hp₁ : p < p₁) : ∀ᶠ k : ℕ in atTop,
      ‖tikhonovMin f (tikhSeq c p (k + 1)) - tikhonovMin f (tikhSeq c p k)‖ ≤
        min ((p₁ / (k : ℝ)) * ‖tikhonovMin f (tikhSeq c p k)‖)
          ((p₁ / ((k + 1 : ℕ) : ℝ)) * ‖tikhonovMin f (tikhSeq c p (k + 1))‖) := by
  have hdiv_lim := tendsto_natCast_succ_sub_rpow_div p
  have hratio : Tendsto (fun k : ℕ ↦ (k : ℝ) / ((k + 1 : ℕ) : ℝ)) atTop (𝓝 1) := by
    have h1 := (tendsto_const_nhds (x := (1 : ℝ))).add
      ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_natCast_atTop_atTop)
    rw [add_zero] at h1
    have hinv : Tendsto (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) / (k : ℝ)) atTop (𝓝 1) := h1.congr'
      ((eventually_ge_atTop 1).mono fun k hk ↦ by
        dsimp only; push_cast; field_simp [(Nat.cast_pos.mpr hk).ne'])
    simpa only [inv_one] using (hinv.inv₀ one_ne_zero).congr fun _ ↦ by simp
  have hrpow : Tendsto (fun k : ℕ ↦ ((k : ℝ) / ((k + 1 : ℕ) : ℝ)) ^ (p - 1)) atTop (𝓝 1) := by
    simpa only [Real.one_rpow, Function.comp_def] using
      (Real.continuousAt_rpow_const (1 : ℝ) (p - 1) (Or.inl one_ne_zero)).tendsto.comp hratio
  have hleft_lim : Tendsto (fun k : ℕ ↦ ((((k + 1 : ℕ) : ℝ) ^ p - (k : ℝ) ^ p) /
      (k : ℝ) ^ (p - 1)) * ((k : ℝ) / ((k + 1 : ℕ) : ℝ)) ^ (p - 1)) atTop (𝓝 p) := by
    simpa only [mul_one] using hdiv_lim.mul hrpow
  filter_upwards [eventually_ge_atTop 1, hdiv_lim.eventually (gt_mem_nhds hp₁),
    hleft_lim.eventually (gt_mem_nhds hp₁)] with k hk hbd1 hbd2
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos k)
  have hstep := norm_tikhonovMin_seq_sub_le hf hconv hlsc (tikhSeq_pos hc p (k := k + 1)
    (Nat.le_add_left 1 k)) (tikhSeq_antitone hc.le hp.le hk (Nat.le_add_left 1 k) (Nat.le_succ k))
  have hc1 : (tikhSeq c p k - tikhSeq c p (k + 1)) / tikhSeq c p (k + 1) =
      (((((k + 1 : ℕ) : ℝ) ^ p - (k : ℝ) ^ p) / (k : ℝ) ^ (p - 1)) / (k : ℝ)) := by
    rw [tikhSeq_def, tikhSeq_def, Real.rpow_sub hk_pos, Real.rpow_one]
    field_simp [hc.ne', (Real.rpow_pos_of_pos hk_pos p).ne', (Real.rpow_pos_of_pos hk1_pos p).ne']
  have hc2 : (tikhSeq c p k - tikhSeq c p (k + 1)) / tikhSeq c p k =
      (((((k + 1 : ℕ) : ℝ) ^ p - (k : ℝ) ^ p) / (k : ℝ) ^ (p - 1)) *
        ((k : ℝ) / ((k + 1 : ℕ) : ℝ)) ^ (p - 1)) / ((k + 1 : ℕ) : ℝ) := by
    rw [tikhSeq_def, tikhSeq_def, Real.div_rpow hk_pos.le hk1_pos.le, Real.rpow_sub hk1_pos,
      Real.rpow_one, Real.rpow_sub hk_pos, Real.rpow_one]
    field_simp [hc.ne', hk_pos.ne', hk1_pos.ne', (Real.rpow_pos_of_pos hk_pos p).ne',
      (Real.rpow_pos_of_pos hk1_pos p).ne']
  refine hstep.trans (min_le_min ?_ ?_)
  · rw [hc1]; exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hbd1.le hk_pos.le)
      (norm_nonneg _)
  · rw [hc2]; exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hbd2.le hk1_pos.le)
      (norm_nonneg _)

/-- Backward-shifted path variation bound along $c_k = c / k^p$ ($c > 0$, $p > 0$). -/
theorem eventually_norm_tikhonovMin_tikhSeq_sub_pred_le {c p : ℝ} (hc : 0 < c) (hp : 0 < p)
    {xStar : H} (hxStar : IsMinOn f Set.univ xStar) : ∀ᶠ k : ℕ in atTop,
      ‖tikhonovMin f (tikhSeq c p k) - tikhonovMin f (tikhSeq c p (k - 1))‖ ≤
        ((p + 1) / (k : ℝ)) * ‖xStar‖ := by
  have hev := (tendsto_sub_atTop_nat 1).eventually
    (eventually_norm_tikhonovMin_tikhSeq_succ_sub_le hf hconv hlsc hc hp (lt_add_one p))
  filter_upwards [eventually_ge_atTop 2, hev] with k hk hmin
  rw [show k - 1 + 1 = k by omega] at hmin
  have hnorm := norm_tikhonovMin_tikhSeq_le_of_isMinOn hf hconv hlsc hc p (by omega : 1 ≤ k) hxStar
  exact hmin.trans ((min_le_right _ _).trans (mul_le_mul_of_nonneg_left hnorm (by positivity)))

/-- Order estimate $\|\bar{x}_k - \bar{x}_{k-1}\| = \mathcal{O}(k^{-1})$ along $c_k = c / k^p$. -/
theorem tikhonovMin_tikhSeq_sub_pred_isBigO {c p : ℝ} (hc : 0 < c) (hp : 0 < p)
    (hne : {x : H | IsMinOn f Set.univ x}.Nonempty) : (fun k : ℕ ↦ tikhonovMin f (tikhSeq c p k) -
      tikhonovMin f (tikhSeq c p (k - 1))) =O[atTop] fun k : ℕ ↦ (k : ℝ)⁻¹ := by
  obtain ⟨xStar, hxStar⟩ := hne; refine Asymptotics.isBigO_iff.mpr ⟨(p + 1) * ‖xStar‖, ?_⟩
  filter_upwards [eventually_ge_atTop 1,
    eventually_norm_tikhonovMin_tikhSeq_sub_pred_le hf hconv hlsc hc hp hxStar] with k _ hbd
  rw [Real.norm_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg k))]
  linarith [hbd, show ((p + 1) / (k : ℝ)) * ‖xStar‖ = (p + 1) * ‖xStar‖ * (k : ℝ)⁻¹ by ring]

/-- Strong convergence of the Tikhonov path along $c_k = c / k^p$ to $x^*$. -/
theorem tendsto_tikhonovMin_tikhSeq {c p : ℝ} (hc : 0 < c) (hp : 0 < p) {xStar : H}
    (hxStar_min : IsMinOn f Set.univ xStar)
    (hxStar_norm : ∀ y : H, IsMinOn f Set.univ y → ‖xStar‖ ≤ ‖y‖) :
    Tendsto (fun k : ℕ ↦ tikhonovMin f (tikhSeq c p k)) atTop (𝓝 xStar) :=
  tendsto_tikhonovMin_seq hf hconv hlsc ((eventually_ge_atTop 1).mono fun _ hk ↦
    tikhSeq_pos hc p hk) (tendsto_tikhSeq_zero c hp) hxStar_min hxStar_norm

end TikhSeqSpecializations

/-! ### 2. General discrete Lyapunov functional and one-step inequality -/

section GeneralSection3Lyapunov

/-- Energy coefficient $\mu_k = 2 b_{k-1}^2 \lambda_{k-1}$. -/
noncomputable def sec3Mu (bSeq : ℕ → ℝ) (lam delta : ℝ) (k : ℕ) : ℝ :=
  2 * (bSeq (k - 1)) ^ 2 * stepSeq lam delta (k - 1)
/-- Definitional unfolding of `sec3Mu`. -/
theorem sec3Mu_def (bSeq : ℕ → ℝ) (lam delta : ℝ) (k : ℕ) :
    sec3Mu bSeq lam delta k = 2 * (bSeq (k - 1)) ^ 2 * stepSeq lam delta (k - 1) := rfl

/-- Energy coefficient $\nu_k = -a_k^2 - \alpha_k a_k b_k + a_k b_k c_k + a_{k-1} b_{k-1}$. -/
noncomputable def sec3Nu (aSeq bSeq : ℕ → ℝ) (α q c p : ℝ) (k : ℕ) : ℝ :=
  -(aSeq k) ^ 2 - alphaSeq α q k * aSeq k * bSeq k + aSeq k * bSeq k * tikhSeq c p k +
    aSeq (k - 1) * bSeq (k - 1)
/-- Definitional unfolding of `sec3Nu`. -/
theorem sec3Nu_def (aSeq bSeq : ℕ → ℝ) (α q c p : ℝ) (k : ℕ) :
    sec3Nu aSeq bSeq α q c p k = -(aSeq k) ^ 2 - alphaSeq α q k * aSeq k * bSeq k +
      aSeq k * bSeq k * tikhSeq c p k + aSeq (k - 1) * bSeq (k - 1) := rfl

/-- Energy coefficient $\sigma_k$. -/
noncomputable def sec3Sigma (bSeq aSeq : ℕ → ℝ) (α q c p lam delta : ℝ) (k : ℕ) : ℝ :=
  -(bSeq k) ^ 2 * (tikhSeq c p k) ^ 2 + alphaSeq α q k * (bSeq k) ^ 2 * tikhSeq c p k +
    aSeq k * bSeq k * tikhSeq c p k - (bSeq (k - 1)) ^ 2 * stepSeq lam delta (k - 1) * tikhSeq c p k
/-- Definitional unfolding of `sec3Sigma`. -/
theorem sec3Sigma_def (bSeq aSeq : ℕ → ℝ) (α q c p lam delta : ℝ) (k : ℕ) :
    sec3Sigma bSeq aSeq α q c p lam delta k = -(bSeq k) ^ 2 * (tikhSeq c p k) ^ 2 +
      alphaSeq α q k * (bSeq k) ^ 2 * tikhSeq c p k + aSeq k * bSeq k * tikhSeq c p k -
      (bSeq (k - 1)) ^ 2 * stepSeq lam delta (k - 1) * tikhSeq c p k := rfl

/-- Dissipation coefficient $\xi_k = b_{k-1}^2 \lambda_{k-1}^2$ on $\|u_k\|^2$. -/
noncomputable def sec3Xi (bSeq : ℕ → ℝ) (lam delta : ℝ) (k : ℕ) : ℝ :=
  (bSeq (k - 1)) ^ 2 * (stepSeq lam delta (k - 1)) ^ 2
/-- Definitional unfolding of `sec3Xi`. -/
theorem sec3Xi_def (bSeq : ℕ → ℝ) (lam delta : ℝ) (k : ℕ) :
    sec3Xi bSeq lam delta k = (bSeq (k - 1)) ^ 2 * (stepSeq lam delta (k - 1)) ^ 2 := rfl

/-- Dissipation coefficient $m_k$. -/
noncomputable def sec3M (aSeq bSeq : ℕ → ℝ) (lam delta : ℝ) (k : ℕ) : ℝ :=
  2 * aSeq (k - 1) * bSeq (k - 1) * stepSeq lam delta (k - 1) + 2 * (bSeq (k - 2)) ^ 2 *
    stepSeq lam delta (k - 2) - 2 * (bSeq (k - 1)) ^ 2 * stepSeq lam delta (k - 1)
/-- Definitional unfolding of `sec3M`. -/
theorem sec3M_def (aSeq bSeq : ℕ → ℝ) (lam delta : ℝ) (k : ℕ) :
    sec3M aSeq bSeq lam delta k = 2 * aSeq (k - 1) * bSeq (k - 1) * stepSeq lam delta (k - 1) +
      2 * (bSeq (k - 2)) ^ 2 * stepSeq lam delta (k - 2) - 2 * (bSeq (k - 1)) ^ 2 *
      stepSeq lam delta (k - 1) := rfl

/-- Dissipation coefficient $n_k$ on $\|x_{k-1} - \bar{x}_{k-1}\|^2$. -/
noncomputable def sec3N (aSeq bSeq : ℕ → ℝ) (α q c p : ℝ) (sSeq : ℕ → ℝ) (k : ℕ) : ℝ :=
  -alphaSeq α q (k - 1) * aSeq (k - 1) * bSeq (k - 1) + aSeq (k - 1) * bSeq (k - 1) *
    tikhSeq c p (k - 1) + aSeq (k - 2) * bSeq (k - 2) - (1 + sSeq (k - 1)) * (aSeq (k - 1) *
    bSeq (k - 1) - alphaSeq α q k * aSeq k * bSeq k)
/-- Definitional unfolding of `sec3N`. -/
theorem sec3N_def (aSeq bSeq : ℕ → ℝ) (α q c p : ℝ) (sSeq : ℕ → ℝ) (k : ℕ) :
    sec3N aSeq bSeq α q c p sSeq k = -alphaSeq α q (k - 1) * aSeq (k - 1) * bSeq (k - 1) +
      aSeq (k - 1) * bSeq (k - 1) * tikhSeq c p (k - 1) + aSeq (k - 2) * bSeq (k - 2) -
      (1 + sSeq (k - 1)) * (aSeq (k - 1) * bSeq (k - 1) - alphaSeq α q k * aSeq k * bSeq k) := rfl

/-- Dissipation coefficient $\eta_k$ on $\|x_k - x_{k-1}\|^2$. -/
noncomputable def sec3Eta (aSeq bSeq : ℕ → ℝ) (α q c p : ℝ) (k : ℕ) : ℝ :=
  -(alphaSeq α q k) ^ 2 * (bSeq k) ^ 2 - alphaSeq α q k * aSeq k * bSeq k + alphaSeq α q k *
    (bSeq k) ^ 2 * tikhSeq c p k + (bSeq (k - 1)) ^ 2 - 3 * aSeq (k - 1) * bSeq (k - 1)
/-- Definitional unfolding of `sec3Eta`. -/
theorem sec3Eta_def (aSeq bSeq : ℕ → ℝ) (α q c p : ℝ) (k : ℕ) :
    sec3Eta aSeq bSeq α q c p k = -(alphaSeq α q k) ^ 2 * (bSeq k) ^ 2 - alphaSeq α q k * aSeq k *
      bSeq k + alphaSeq α q k * (bSeq k) ^ 2 * tikhSeq c p k + (bSeq (k - 1)) ^ 2 - 3 *
      aSeq (k - 1) * bSeq (k - 1) := rfl

/-- Dissipation coefficient $t_k$ on $\|x_{k-1}\|^2$. -/
noncomputable def sec3T (aSeq bSeq : ℕ → ℝ) (α q c p lam delta : ℝ) (k : ℕ) : ℝ :=
  -(bSeq (k - 1)) ^ 2 * (tikhSeq c p (k - 1)) ^ 2 + alphaSeq α q (k - 1) * (bSeq (k - 1)) ^ 2 *
    tikhSeq c p (k - 1) + aSeq (k - 1) * bSeq (k - 1) * tikhSeq c p (k - 1) - (bSeq (k - 2)) ^ 2 *
    stepSeq lam delta (k - 2) * tikhSeq c p (k - 1) - aSeq (k - 1) * bSeq (k - 1) *
    stepSeq lam delta (k - 1) * tikhSeq c p (k - 1) + (bSeq (k - 1)) ^ 2 *
    stepSeq lam delta (k - 1) * tikhSeq c p (k - 1) - alphaSeq α q k * (bSeq k) ^ 2 * tikhSeq c p k
/-- Definitional unfolding of `sec3T`. -/
theorem sec3T_def (aSeq bSeq : ℕ → ℝ) (α q c p lam delta : ℝ) (k : ℕ) :
    sec3T aSeq bSeq α q c p lam delta k = -(bSeq (k - 1)) ^ 2 * (tikhSeq c p (k - 1)) ^ 2 +
      alphaSeq α q (k - 1) * (bSeq (k - 1)) ^ 2 * tikhSeq c p (k - 1) + aSeq (k - 1) *
      bSeq (k - 1) * tikhSeq c p (k - 1) - (bSeq (k - 2)) ^ 2 * stepSeq lam delta (k - 2) *
      tikhSeq c p (k - 1) - aSeq (k - 1) * bSeq (k - 1) * stepSeq lam delta (k - 1) *
      tikhSeq c p (k - 1) + (bSeq (k - 1)) ^ 2 * stepSeq lam delta (k - 1) * tikhSeq c p (k - 1) -
      alphaSeq α q k * (bSeq k) ^ 2 * tikhSeq c p k := rfl

/-- Right-hand coefficient $b_{k-1}^2 \lambda_{k-1} (c_{k-1} - c_k) + a_k b_k c_k$. -/
noncomputable def sec3A (aSeq bSeq : ℕ → ℝ) (c p lam delta : ℝ) (k : ℕ) : ℝ :=
  (bSeq (k - 1)) ^ 2 * stepSeq lam delta (k - 1) * (tikhSeq c p (k - 1) - tikhSeq c p k) +
    aSeq k * bSeq k * tikhSeq c p k
/-- Definitional unfolding of `sec3A`. -/
theorem sec3A_def (aSeq bSeq : ℕ → ℝ) (c p lam delta : ℝ) (k : ℕ) :
    sec3A aSeq bSeq c p lam delta k = (bSeq (k - 1)) ^ 2 * stepSeq lam delta (k - 1) *
      (tikhSeq c p (k - 1) - tikhSeq c p k) + aSeq k * bSeq k * tikhSeq c p k := rfl

/-- Path-drift remainder term $S_k$. -/
noncomputable def sec3S {H : Type*} [NormedAddCommGroup H]
    (f : H → EReal) (aSeq bSeq : ℕ → ℝ) (α q c p : ℝ) (sSeq : ℕ → ℝ) (k : ℕ) : ℝ :=
  ((1 + (sSeq (k - 1))⁻¹) * (aSeq (k - 1) * bSeq (k - 1) - alphaSeq α q k * aSeq k * bSeq k) +
      aSeq (k - 1) * bSeq (k - 1) / 2) *
    ‖tikhonovMin f (tikhSeq c p k) - tikhonovMin f (tikhSeq c p (k - 1))‖ ^ 2
/-- Definitional unfolding of `sec3S`. -/
theorem sec3S_def {H : Type*} [NormedAddCommGroup H]
    (f : H → EReal) (aSeq bSeq : ℕ → ℝ) (α q c p : ℝ) (sSeq : ℕ → ℝ) (k : ℕ) :
    sec3S f aSeq bSeq α q c p sSeq k = ((1 + (sSeq (k - 1))⁻¹) * (aSeq (k - 1) * bSeq (k - 1) -
      alphaSeq α q k * aSeq k * bSeq k) + aSeq (k - 1) * bSeq (k - 1) / 2) *
      ‖tikhonovMin f (tikhSeq c p k) - tikhonovMin f (tikhSeq c p (k - 1))‖ ^ 2 := rfl

/-- Squared-norm Lyapunov term $v_k$. -/
noncomputable def sec3V {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (f : H → EReal) (aSeq bSeq : ℕ → ℝ) (c p lam delta : ℝ) (x u : ℕ → H) (k : ℕ) : ℝ :=
  ‖aSeq (k - 1) • (x (k - 1) - tikhonovMin f (tikhSeq c p (k - 1))) +
    bSeq (k - 1) • (x k - x (k - 1) + stepSeq lam delta (k - 1) • u k)‖ ^ 2
/-- Definitional unfolding of `sec3V`. -/
theorem sec3V_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (f : H → EReal) (aSeq bSeq : ℕ → ℝ) (c p lam delta : ℝ) (x u : ℕ → H) (k : ℕ) :
    sec3V f aSeq bSeq c p lam delta x u k = ‖aSeq (k - 1) • (x (k - 1) -
        tikhonovMin f (tikhSeq c p (k - 1))) + bSeq (k - 1) • (x k - x (k - 1) +
        stepSeq lam delta (k - 1) • u k)‖ ^ 2 := rfl
/-- Nonnegativity of the squared-norm Lyapunov term `sec3V`. -/
theorem sec3V_nonneg {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (f : H → EReal) (aSeq bSeq : ℕ → ℝ) (c p lam delta : ℝ) (x u : ℕ → H) (k : ℕ) :
    0 ≤ sec3V f aSeq bSeq c p lam delta x u k := sq_nonneg _

/-- Discrete Lyapunov energy functional $E_k$ for the subcritical and critical regimes. -/
noncomputable def sec3Energy {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (f : H → EReal) (aSeq bSeq : ℕ → ℝ) (α q c p lam delta : ℝ) (x u : ℕ → H) (k : ℕ) : ℝ :=
  sec3Mu bSeq lam delta (k - 1) * ((tikhonovFunc f (tikhSeq c p (k - 1)) (x (k - 1))).toReal -
      (tikhonovFunc f (tikhSeq c p (k - 1)) (tikhonovMin f (tikhSeq c p (k - 1)))).toReal) +
    sec3V f aSeq bSeq c p lam delta x u k + sec3Nu aSeq bSeq α q c p (k - 1) *
      ‖x (k - 1) - tikhonovMin f (tikhSeq c p (k - 1))‖ ^ 2 +
    sec3Sigma bSeq aSeq α q c p lam delta (k - 1) * ‖x (k - 1)‖ ^ 2
/-- Definitional unfolding of `sec3Energy`. -/
theorem sec3Energy_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (f : H → EReal) (aSeq bSeq : ℕ → ℝ) (α q c p lam delta : ℝ) (x u : ℕ → H) (k : ℕ) :
    sec3Energy f aSeq bSeq α q c p lam delta x u k = sec3Mu bSeq lam delta (k - 1) *
        ((tikhonovFunc f (tikhSeq c p (k - 1)) (x (k - 1))).toReal -
          (tikhonovFunc f (tikhSeq c p (k - 1)) (tikhonovMin f (tikhSeq c p (k - 1)))).toReal) +
      sec3V f aSeq bSeq c p lam delta x u k + sec3Nu aSeq bSeq α q c p (k - 1) *
        ‖x (k - 1) - tikhonovMin f (tikhSeq c p (k - 1))‖ ^ 2 +
      sec3Sigma bSeq aSeq α q c p lam delta (k - 1) * ‖x (k - 1)‖ ^ 2 := rfl

/-- Component bounds for `sec3Energy` under nonnegative energy coefficients ($k \ge 2$). -/
theorem sec3Energy_components_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {f : H → EReal} (hf : VariationalAnalysis.IsProperPotential f)
    (hconv : Convex ℝ {p : H × ℝ | f p.1 ≤ p.2}) (hlsc : LowerSemicontinuous f)
    (aSeq bSeq : ℕ → ℝ) (α q : ℝ) {c : ℝ} (hc : 0 < c) (p lam delta : ℝ) (x u : ℕ → H)
    {k : ℕ} (hk : 2 ≤ k) (hf_prev : f (x (k - 1)) ≠ ⊤) (hmu : 0 ≤ sec3Mu bSeq lam delta (k - 1))
    (hnu : 0 ≤ sec3Nu aSeq bSeq α q c p (k - 1))
    (hsig : 0 ≤ sec3Sigma bSeq aSeq α q c p lam delta (k - 1)) :
    0 ≤ sec3Energy f aSeq bSeq α q c p lam delta x u k ∧ sec3Mu bSeq lam delta (k - 1) *
        ((tikhonovFunc f (tikhSeq c p (k - 1)) (x (k - 1))).toReal -
          (tikhonovFunc f (tikhSeq c p (k - 1)) (tikhonovMin f (tikhSeq c p (k - 1)))).toReal) ≤
        sec3Energy f aSeq bSeq α q c p lam delta x u k ∧
      sec3V f aSeq bSeq c p lam delta x u k ≤ sec3Energy f aSeq bSeq α q c p lam delta x u k ∧
      sec3Nu aSeq bSeq α q c p (k - 1) * ‖x (k - 1) - tikhonovMin f (tikhSeq c p (k - 1))‖ ^ 2 ≤
          sec3Energy f aSeq bSeq α q c p lam delta x u k ∧
      sec3Sigma bSeq aSeq α q c p lam delta (k - 1) * ‖x (k - 1)‖ ^ 2 ≤
          sec3Energy f aSeq bSeq α q c p lam delta x u k := by
  have hk1 : 1 ≤ k - 1 := by omega
  have hquad := tikhonovFunc_tikhSeq_add_sq_le hf hconv hlsc hc p hk1 hf_prev
  have hgap : 0 ≤ (tikhonovFunc f (tikhSeq c p (k - 1)) (x (k - 1))).toReal -
      (tikhonovFunc f (tikhSeq c p (k - 1)) (tikhonovMin f (tikhSeq c p (k - 1)))).toReal := by
    linarith [mul_nonneg (half_pos (tikhSeq_pos hc p hk1)).le
      (sq_nonneg ‖x (k - 1) - tikhonovMin f (tikhSeq c p (k - 1))‖)]
  have h1 := mul_nonneg hmu hgap; have h2 := sec3V_nonneg f aSeq bSeq c p lam delta x u k
  have h3 := mul_nonneg hnu (sq_nonneg ‖x (k - 1) - tikhonovMin f (tikhSeq c p (k - 1))‖)
  have h4 := mul_nonneg hsig (sq_nonneg ‖x (k - 1)‖)
  rw [sec3Energy_def]; exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩

/-- Nonnegativity of `sec3Energy` under nonnegative energy coefficients ($k \ge 2$). -/
theorem sec3Energy_nonneg {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {f : H → EReal} (hf : VariationalAnalysis.IsProperPotential f)
    (hconv : Convex ℝ {p : H × ℝ | f p.1 ≤ p.2}) (hlsc : LowerSemicontinuous f)
    (aSeq bSeq : ℕ → ℝ) (α q : ℝ) {c : ℝ} (hc : 0 < c) (p lam delta : ℝ) (x u : ℕ → H)
    {k : ℕ} (hk : 2 ≤ k) (hf_prev : f (x (k - 1)) ≠ ⊤) (hmu : 0 ≤ sec3Mu bSeq lam delta (k - 1))
    (hnu : 0 ≤ sec3Nu aSeq bSeq α q c p (k - 1))
    (hsig : 0 ≤ sec3Sigma bSeq aSeq α q c p lam delta (k - 1)) :
    0 ≤ sec3Energy f aSeq bSeq α q c p lam delta x u k :=
  (sec3Energy_components_le hf hconv hlsc aSeq bSeq α q hc p lam delta x u hk hf_prev
    hmu hnu hsig).1

private lemma two_inner_le_inv_mul_sq_add_mul_sq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (a b : H) {s : ℝ} (hs : 0 < s) :
    2 * ⟪a, b⟫_ℝ ≤ s⁻¹ * ‖a‖ ^ 2 + s * ‖b‖ ^ 2 := by
  have hnn : 0 ≤ ‖a - s • b‖ ^ 2 := sq_nonneg _
  rw [norm_sub_sq_real a (s • b), real_inner_smul_right, norm_smul, Real.norm_of_nonneg hs.le,
    mul_pow] at hnn
  have hid : (‖a‖ ^ 2 - 2 * (s * ⟪a, b⟫_ℝ) + s ^ 2 * ‖b‖ ^ 2) / s =
      s⁻¹ * ‖a‖ ^ 2 - 2 * ⟪a, b⟫_ℝ + s * ‖b‖ ^ 2 := by field_simp [hs.ne']
  linarith [div_nonneg hnn hs.le]

private lemma sec3V_eq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (f : H → EReal) (aSeq bSeq : ℕ → ℝ) (c p lam delta : ℝ) (x u : ℕ → H) (k : ℕ) :
    sec3V f aSeq bSeq c p lam delta x u k = aSeq (k - 1) * bSeq (k - 1) *
          ‖x k - tikhonovMin f (tikhSeq c p (k - 1))‖ ^ 2 +
        ((aSeq (k - 1)) ^ 2 - aSeq (k - 1) * bSeq (k - 1)) *
          ‖x (k - 1) - tikhonovMin f (tikhSeq c p (k - 1))‖ ^ 2 +
        ((bSeq (k - 1)) ^ 2 - aSeq (k - 1) * bSeq (k - 1)) * ‖x k - x (k - 1)‖ ^ 2 +
        (bSeq (k - 1)) ^ 2 * (stepSeq lam delta (k - 1)) ^ 2 * ‖u k‖ ^ 2 +
        2 * aSeq (k - 1) * bSeq (k - 1) * stepSeq lam delta (k - 1) *
          ⟪u k, x k - tikhonovMin f (tikhSeq c p (k - 1))⟫_ℝ +
        (2 * (bSeq (k - 1)) ^ 2 - 2 * aSeq (k - 1) * bSeq (k - 1)) * stepSeq lam delta (k - 1) *
          ⟪u k, x k - x (k - 1)⟫_ℝ := by
  set ox1 := tikhonovMin f (tikhSeq c p (k - 1))
  set a1 := aSeq (k - 1); set b1 := bSeq (k - 1); set l1 := stepSeq lam delta (k - 1)
  have hpol : 2 * ⟪x (k - 1) - ox1, x k - x (k - 1)⟫_ℝ =
      ‖x k - ox1‖ ^ 2 - ‖x k - x (k - 1)‖ ^ 2 - ‖x (k - 1) - ox1‖ ^ 2 := by
    have h := norm_add_sq_real (x (k - 1) - ox1) (x k - x (k - 1))
    rw [show (x (k - 1) - ox1) + (x k - x (k - 1)) = x k - ox1 by abel] at h; linarith
  have hu : ⟪x (k - 1) - ox1, u k⟫_ℝ = ⟪u k, x k - ox1⟫_ℝ - ⟪u k, x k - x (k - 1)⟫_ℝ := by
    rw [real_inner_comm, show x (k - 1) - ox1 = (x k - ox1) - (x k - x (k - 1)) by abel,
      inner_sub_right]
  have hc : ⟪x k - x (k - 1), u k⟫_ℝ = ⟪u k, x k - x (k - 1)⟫_ℝ := real_inner_comm _ _
  rw [sec3V_def]; change ‖a1 • (x (k - 1) - ox1) + b1 • (x k - x (k - 1) + l1 • u k)‖ ^ 2 = _
  simp only [norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
    real_inner_smul_left, real_inner_smul_right, inner_add_right, hc]
  linear_combination (a1 * b1) * hpol + (2 * a1 * b1 * l1) * hu

private lemma sec3V_succ_eq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (f : H → EReal) (aSeq bSeq : ℕ → ℝ) (α q c p lam delta : ℝ) (x u : ℕ → H) (k : ℕ)
    (hsdi : x (k + 1) = alphaSeq α q k • (x k - x (k - 1)) -
      stepSeq lam delta k • u (k + 1) + (1 - tikhSeq c p k) • x k) :
    sec3V f aSeq bSeq c p lam delta x u (k + 1) =
      ((aSeq k) ^ 2 + alphaSeq α q k * aSeq k * bSeq k - aSeq k * bSeq k * tikhSeq c p k) *
          ‖x k - tikhonovMin f (tikhSeq c p k)‖ ^ 2 - alphaSeq α q k * aSeq k * bSeq k *
          ‖x (k - 1) - tikhonovMin f (tikhSeq c p k)‖ ^ 2 + ((alphaSeq α q k) ^ 2 * (bSeq k) ^ 2 +
          alphaSeq α q k * aSeq k * bSeq k - alphaSeq α q k * (bSeq k) ^ 2 * tikhSeq c p k) *
          ‖x k - x (k - 1)‖ ^ 2 + ((bSeq k) ^ 2 * (tikhSeq c p k) ^ 2 - alphaSeq α q k *
          (bSeq k) ^ 2 * tikhSeq c p k - aSeq k * bSeq k * tikhSeq c p k) * ‖x k‖ ^ 2 +
        alphaSeq α q k * (bSeq k) ^ 2 * tikhSeq c p k * ‖x (k - 1)‖ ^ 2 +
        aSeq k * bSeq k * tikhSeq c p k * ‖tikhonovMin f (tikhSeq c p k)‖ ^ 2 := by
  set ox := tikhonovMin f (tikhSeq c p k)
  set ak := aSeq k; set bk := bSeq k; set αk := alphaSeq α q k; set ck := tikhSeq c p k
  have hrep : x (k + 1) - x k + stepSeq lam delta k • u (k + 1) =
      αk • (x k - x (k - 1)) - ck • x k := by rw [hsdi]; module
  have hp1 : 2 * ⟪x k - x (k - 1), x k - ox⟫_ℝ =
      ‖x k - x (k - 1)‖ ^ 2 + ‖x k - ox‖ ^ 2 - ‖x (k - 1) - ox‖ ^ 2 := by
    have h := norm_sub_sq_real (x k - ox) (x k - x (k - 1))
    rw [show (x k - ox) - (x k - x (k - 1)) = x (k - 1) - ox by abel, real_inner_comm] at h
    linarith
  have hp2 : -2 * ⟪x k - x (k - 1), x k⟫_ℝ = ‖x (k - 1)‖ ^ 2 - ‖x k - x (k - 1)‖ ^ 2 -
      ‖x k‖ ^ 2 := by
    have h := norm_sub_sq_real (x k) (x k - x (k - 1))
    rw [show x k - (x k - x (k - 1)) = x (k - 1) by abel, real_inner_comm] at h; linarith
  have hp3 : -2 * ⟪x k, x k - ox⟫_ℝ = ‖ox‖ ^ 2 - ‖x k - ox‖ ^ 2 - ‖x k‖ ^ 2 := by
    have h := norm_sub_sq_real (x k) (x k - ox)
    rw [show x k - (x k - ox) = ox by abel] at h; linarith
  have hc1 : ⟪x k - ox, x k - x (k - 1)⟫_ℝ = ⟪x k - x (k - 1), x k - ox⟫_ℝ := real_inner_comm _ _
  have hc2 : ⟪x k - ox, x k⟫_ℝ = ⟪x k, x k - ox⟫_ℝ := real_inner_comm _ _
  rw [sec3V_def, Nat.add_one_sub_one, hrep]
  change ‖ak • (x k - ox) + bk • (αk • (x k - x (k - 1)) - ck • x k)‖ ^ 2 = _
  rw [norm_add_sq_real, real_inner_smul_left, real_inner_smul_right, inner_sub_right,
    real_inner_smul_right, real_inner_smul_right, hc1, hc2, norm_smul, norm_smul, mul_pow, mul_pow,
    Real.norm_eq_abs ak, Real.norm_eq_abs bk, sq_abs, sq_abs, norm_sub_sq_real (αk • _)]
  simp only [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, real_inner_smul_left,
    real_inner_smul_right]
  linear_combination (αk * ak * bk) * hp1 + (αk * bk ^ 2 * ck) * hp2 + (ak * bk * ck) * hp3

private lemma sec3Energy_step_alg (ak a1 a2 bk b1 b2 l1 l2 ck c1 αk α1 s1 fk f1 foxk fox1 nxk
    nx1 noxk nox1 dxoxk dx1ox1 dox ddx nuk i1 i2 iu1 iux : ℝ) :
    (2 * b1 ^ 2 * l1 * ((fk + ck / 2 * nxk) - (foxk + ck / 2 * noxk)) + ((ak ^ 2 + αk * ak * bk -
      ak * bk * ck) * dxoxk - αk * ak * bk * (dx1ox1 + dox + 2 * i2) + (αk ^ 2 * bk ^ 2 + αk * ak
      * bk - αk * bk ^ 2 * ck) * ddx + (bk ^ 2 * ck ^ 2 - αk * bk ^ 2 * ck - ak * bk * ck) * nxk +
      αk * bk ^ 2 * ck * nx1 + ak * bk * ck * noxk) + (-ak ^ 2 - αk * ak * bk + ak * bk * ck +
      a1 * b1) * dxoxk + (-bk ^ 2 * ck ^ 2 + αk * bk ^ 2 * ck + ak * bk * ck - b1 ^ 2 * l1 * ck) *
      nxk - (2 * b2 ^ 2 * l2 * ((f1 + c1 / 2 * nx1) - (fox1 + c1 / 2 * nox1)) + (a1 * b1 * (dxoxk
      + 2 * i1 - 2 * i2 - dox) + (a1 ^ 2 - a1 * b1) * dx1ox1 + (b1 ^ 2 - a1 * b1) * ddx + b1 ^ 2 *
      l1 ^ 2 * nuk + 2 * a1 * b1 * l1 * iu1 + (2 * b1 ^ 2 - 2 * a1 * b1) * l1 * iux) + (-a1 ^ 2 -
      α1 * a1 * b1 + a1 * b1 * c1 + a2 * b2) * dx1ox1 + (-b1 ^ 2 * c1 ^ 2 + α1 * b1 ^ 2 * c1 +
      a1 * b1 * c1 - b2 ^ 2 * l2 * c1) * nx1) + b1 ^ 2 * l1 ^ 2 * nuk + (2 * a1 * b1 * l1 +
      2 * b2 ^ 2 * l2 - 2 * b1 ^ 2 * l1) * ((f1 + c1 / 2 * nx1) - (fox1 + c1 / 2 * nox1)) + (-α1 *
      a1 * b1 + a1 * b1 * c1 + a2 * b2 - (1 + s1) * (a1 * b1 - αk * ak * bk)) * dx1ox1 + (-αk ^ 2 *
      bk ^ 2 - αk * ak * bk + αk * bk ^ 2 * ck + b1 ^ 2 - 3 * a1 * b1) * ddx + (-b1 ^ 2 * c1 ^ 2 +
      α1 * b1 ^ 2 * c1 + a1 * b1 * c1 - b2 ^ 2 * l2 * c1 - a1 * b1 * l1 * c1 + b1 ^ 2 * l1 * c1 -
      αk * bk ^ 2 * ck) * nx1) + ((2 * b1 ^ 2 - 2 * a1 * b1) * l1 * (f1 - fk + iux) + 2 * a1 * b1 *
      l1 * (fox1 - fk + iu1) + 2 * b1 ^ 2 * l1 * ((foxk + c1 / 2 * noxk) - (fox1 + c1 / 2 * nox1) -
      c1 / 2 * dox) + a1 * b1 * (2 * ddx + 2⁻¹ * dox + 2 * i1) + (a1 * b1 - αk * ak * bk) *
      (s1⁻¹ * dox + s1 * dx1ox1 - 2 * i2) + b1 ^ 2 * l1 * c1 * dox) = (b1 ^ 2 * l1 * (c1 - ck) +
      ak * bk * ck) * noxk - a1 * b1 * l1 * c1 * nox1 + ((1 + s1⁻¹) * (a1 * b1 - αk * ak * bk) +
      a1 * b1 / 2) * dox := by ring

/-- Master one-step Lyapunov inequality for the discrete energy functional $E_k$ ($k \ge 3$). -/
theorem sec3Energy_step_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {f : H → EReal} (hf : VariationalAnalysis.IsProperPotential f)
    (hconv : Convex ℝ {p : H × ℝ | f p.1 ≤ p.2}) (hlsc : LowerSemicontinuous f)
    (aSeq bSeq sSeq : ℕ → ℝ) (α q : ℝ) {c : ℝ} (hc : 0 < c) (p : ℝ) {lam : ℝ} (hlam : 0 < lam)
    (delta : ℝ) (x u : ℕ → H) {k : ℕ} (hk : 3 ≤ k) (hf_prev : f (x (k - 1)) ≠ ⊤)
    (hu_mem : u k ∈ TauCeti.subdifferential (innerₗ H) f (x k))
    (hsdi : x (k + 1) = alphaSeq α q k • (x k - x (k - 1)) - stepSeq lam delta k • u (k + 1) +
      (1 - tikhSeq c p k) • x k)
    (hmu_diff : 0 ≤ (2 * (bSeq (k - 1)) ^ 2 - 2 * aSeq (k - 1) * bSeq (k - 1)) *
      stepSeq lam delta (k - 1))
    (hab_step : 0 ≤ aSeq (k - 1) * bSeq (k - 1) * stepSeq lam delta (k - 1))
    (hs_pos : 0 < sSeq (k - 1))
    (hab_diff : 0 ≤ aSeq (k - 1) * bSeq (k - 1) - alphaSeq α q k * aSeq k * bSeq k) :
    sec3Energy f aSeq bSeq α q c p lam delta x u (k + 1) -
        sec3Energy f aSeq bSeq α q c p lam delta x u k + sec3Xi bSeq lam delta k * ‖u k‖ ^ 2 +
        sec3M aSeq bSeq lam delta k * ((tikhonovFunc f (tikhSeq c p (k - 1)) (x (k - 1))).toReal -
          (tikhonovFunc f (tikhSeq c p (k - 1)) (tikhonovMin f (tikhSeq c p (k - 1)))).toReal) +
        sec3N aSeq bSeq α q c p sSeq k * ‖x (k - 1) - tikhonovMin f (tikhSeq c p (k - 1))‖ ^ 2 +
        sec3Eta aSeq bSeq α q c p k * ‖x k - x (k - 1)‖ ^ 2 +
        sec3T aSeq bSeq α q c p lam delta k * ‖x (k - 1)‖ ^ 2 ≤
      sec3A aSeq bSeq c p lam delta k * ‖tikhonovMin f (tikhSeq c p k)‖ ^ 2 - aSeq (k - 1) *
        bSeq (k - 1) * stepSeq lam delta (k - 1) * tikhSeq c p (k - 1) *
        ‖tikhonovMin f (tikhSeq c p (k - 1))‖ ^ 2 + sec3S f aSeq bSeq α q c p sSeq k := by
  have hk1 : 1 ≤ k - 1 := by omega
  have hck := tikhSeq_pos hc p (by omega : 1 ≤ k); have hck1 := tikhSeq_pos hc p hk1
  have hl1 := stepSeq_pos hlam delta hk1; have hab1 := nonneg_of_mul_nonneg_left hab_step hl1
  set oxCurr := tikhonovMin f (tikhSeq c p k); set oxPrev := tikhonovMin f (tikhSeq c p (k - 1))
  have hfxk_top := TauCeti.ne_top_of_mem_subdifferential (innerₗ H) hu_mem
  have hfoxk_top := VariationalAnalysis.apply_tikhonovMin_ne_top hf hconv hlsc hck
  have hfox1_top := VariationalAnalysis.apply_tikhonovMin_ne_top hf hconv hlsc hck1
  have hsub1 : (f (x k)).toReal - ⟪u k, x k - x (k - 1)⟫_ℝ ≤ (f (x (k - 1))).toReal := by
    have h := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ H) hu_mem hf_prev
    rw [innerₗ_apply_apply, real_inner_comm, show ⟪u k, x (k - 1) - x k⟫_ℝ =
      -⟪u k, x k - x (k - 1)⟫_ℝ by rw [← inner_neg_right, neg_sub]] at h; linarith
  have hsub2 : (f (x k)).toReal - ⟪u k, x k - oxPrev⟫_ℝ ≤ (f oxPrev).toReal := by
    have h := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ H) hu_mem hfox1_top
    rw [innerₗ_apply_apply, real_inner_comm, show ⟪u k, oxPrev - x k⟫_ℝ =
      -⟪u k, x k - oxPrev⟫_ℝ by rw [← inner_neg_right, neg_sub]] at h; linarith
  have hquad := tikhonovFunc_tikhSeq_add_sq_le hf hconv hlsc hc p hk1 hfoxk_top
  have hs1 : 0 ≤ (2 * (bSeq (k - 1)) ^ 2 - 2 * aSeq (k - 1) * bSeq (k - 1)) * stepSeq lam delta
      (k - 1) * ((f (x (k - 1))).toReal - (f (x k)).toReal + ⟪u k, x k - x (k - 1)⟫_ℝ) :=
    mul_nonneg hmu_diff (by linarith)
  have hs2 : 0 ≤ 2 * aSeq (k - 1) * bSeq (k - 1) * stepSeq lam delta (k - 1) *
      ((f oxPrev).toReal - (f (x k)).toReal + ⟪u k, x k - oxPrev⟫_ℝ) := by nlinarith
  have hs3 : 0 ≤ 2 * (bSeq (k - 1)) ^ 2 * stepSeq lam delta (k - 1) *
      ((tikhonovFunc f (tikhSeq c p (k - 1)) oxCurr).toReal -
        (tikhonovFunc f (tikhSeq c p (k - 1)) oxPrev).toReal -
        tikhSeq c p (k - 1) / 2 * ‖oxCurr - oxPrev‖ ^ 2) :=
    mul_nonneg (mul_nonneg (by positivity) hl1.le) (by linarith)
  have hs4 : 0 ≤ aSeq (k - 1) * bSeq (k - 1) * (2 * ‖x k - x (k - 1)‖ ^ 2 + 2⁻¹ *
      ‖oxCurr - oxPrev‖ ^ 2 + 2 * ⟪x k - x (k - 1), oxCurr - oxPrev⟫_ℝ) := by
    have h := two_inner_le_inv_mul_sq_add_mul_sq (-(x k - x (k - 1))) (oxCurr - oxPrev)
      (show (0 : ℝ) < 1 / 2 by norm_num)
    rw [one_div, inv_inv, inner_neg_left, norm_neg] at h; exact mul_nonneg hab1 (by linarith)
  have hs5 : 0 ≤ (aSeq (k - 1) * bSeq (k - 1) - alphaSeq α q k * aSeq k * bSeq k) *
      ((sSeq (k - 1))⁻¹ * ‖oxCurr - oxPrev‖ ^ 2 + sSeq (k - 1) * ‖x (k - 1) - oxPrev‖ ^ 2 -
        2 * ⟪x (k - 1) - oxPrev, oxPrev - oxCurr⟫_ℝ) := by
    have h := two_inner_le_inv_mul_sq_add_mul_sq (oxPrev - oxCurr) (x (k - 1) - oxPrev) hs_pos
    rw [norm_sub_rev, real_inner_comm] at h; exact mul_nonneg hab_diff (by linarith)
  have hs6 : 0 ≤ (bSeq (k - 1)) ^ 2 * stepSeq lam delta (k - 1) * tikhSeq c p (k - 1) *
      ‖oxCurr - oxPrev‖ ^ 2 := mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) hl1.le) hck1.le)
        (sq_nonneg _)
  have hid1 : ‖x k - oxPrev‖ ^ 2 = ‖x k - oxCurr‖ ^ 2 + 2 * ⟪x k - x (k - 1), oxCurr - oxPrev⟫_ℝ -
      2 * ⟪x (k - 1) - oxPrev, oxPrev - oxCurr⟫_ℝ - ‖oxCurr - oxPrev‖ ^ 2 := by
    have h1 := norm_add_sq_real (x k - oxCurr) (oxCurr - oxPrev)
    rw [show (x k - oxCurr) + (oxCurr - oxPrev) = x k - oxPrev by abel] at h1
    have h2 : ⟪x k - oxCurr, oxCurr - oxPrev⟫_ℝ = ⟪x k - x (k - 1), oxCurr - oxPrev⟫_ℝ -
        ⟪x (k - 1) - oxPrev, oxPrev - oxCurr⟫_ℝ - ‖oxCurr - oxPrev‖ ^ 2 := by
      rw [show x k - oxCurr = (x k - x (k - 1)) + (x (k - 1) - oxPrev) - (oxCurr - oxPrev) by abel,
        inner_sub_left, inner_add_left, real_inner_self_eq_norm_sq, show ⟪x (k - 1) - oxPrev,
          oxCurr - oxPrev⟫_ℝ = -⟪x (k - 1) - oxPrev, oxPrev - oxCurr⟫_ℝ by
          rw [← inner_neg_right, neg_sub]]; ring
    linarith
  have hid2 : ‖x (k - 1) - oxCurr‖ ^ 2 = ‖x (k - 1) - oxPrev‖ ^ 2 + ‖oxCurr - oxPrev‖ ^ 2 +
      2 * ⟪x (k - 1) - oxPrev, oxPrev - oxCurr⟫_ℝ := by
    have h := norm_add_sq_real (x (k - 1) - oxPrev) (oxPrev - oxCurr)
    rw [show (x (k - 1) - oxPrev) + (oxPrev - oxCurr) = x (k - 1) - oxCurr by abel,
      norm_sub_rev oxPrev oxCurr] at h; linarith
  have hf_k_x := VariationalAnalysis.toReal_tikhonovFunc (hf.ne_bot (x k)) hfxk_top
    (ε := tikhSeq c p k)
  have hf_k_ox := VariationalAnalysis.toReal_tikhonovFunc (hf.ne_bot oxCurr) hfoxk_top
    (ε := tikhSeq c p k)
  have hf_1_x := VariationalAnalysis.toReal_tikhonovFunc (hf.ne_bot (x (k - 1))) hf_prev
    (ε := tikhSeq c p (k - 1))
  have hf_1_ox := VariationalAnalysis.toReal_tikhonovFunc (hf.ne_bot oxPrev) hfox1_top
    (ε := tikhSeq c p (k - 1))
  have hf_1_oxk := VariationalAnalysis.toReal_tikhonovFunc (hf.ne_bot oxCurr) hfoxk_top
    (ε := tikhSeq c p (k - 1))
  have hv := sec3V_eq f aSeq bSeq c p lam delta x u k
  have hv_succ := sec3V_succ_eq f aSeq bSeq α q c p lam delta x u k hsdi
  rw [sec3Energy_def, sec3Energy_def, Nat.add_one_sub_one, sec3Mu_def, sec3Mu_def, sec3Nu_def,
    sec3Nu_def, sec3Sigma_def, sec3Sigma_def, sec3Xi_def, sec3M_def, sec3N_def, sec3Eta_def,
    sec3T_def, sec3A_def, sec3S_def, show k - 1 - 1 = k - 2 by omega]
  change _ ≤ _; rw [hv, hv_succ, hid1, hid2, hf_k_x, hf_k_ox, hf_1_x, hf_1_ox]
  rw [hf_1_ox, hf_1_oxk] at hs3
  have halg := sec3Energy_step_alg (aSeq k) (aSeq (k - 1)) (aSeq (k - 2)) (bSeq k) (bSeq (k - 1))
    (bSeq (k - 2)) (stepSeq lam delta (k - 1)) (stepSeq lam delta (k - 2)) (tikhSeq c p k)
    (tikhSeq c p (k - 1)) (alphaSeq α q k) (alphaSeq α q (k - 1)) (sSeq (k - 1)) (f (x k)).toReal
    (f (x (k - 1))).toReal (f oxCurr).toReal (f oxPrev).toReal (‖x k‖ ^ 2) (‖x (k - 1)‖ ^ 2)
    (‖oxCurr‖ ^ 2) (‖oxPrev‖ ^ 2) (‖x k - oxCurr‖ ^ 2) (‖x (k - 1) - oxPrev‖ ^ 2)
    (‖oxCurr - oxPrev‖ ^ 2) (‖x k - x (k - 1)‖ ^ 2) (‖u k‖ ^ 2) ⟪x k - x (k - 1), oxCurr - oxPrev⟫_ℝ
    ⟪x (k - 1) - oxPrev, oxPrev - oxCurr⟫_ℝ ⟪u k, x k - oxPrev⟫_ℝ ⟪u k, x k - x (k - 1)⟫_ℝ
  dsimp only [oxCurr, oxPrev] at hs1 hs2 hs3 hs4 hs5 hs6 halg ⊢
  linarith [hs1, hs2, hs3, hs4, hs5, hs6, halg]

end GeneralSection3Lyapunov

/-! ### 3. Power-schedule asymptotics and the summed Lyapunov inequality -/

section PowerScheduleAsymptotics

private lemma tendsto_natCast_sub_div (m : ℕ) :
    Tendsto (fun k : ℕ ↦ ((k - m : ℕ) : ℝ) / (k : ℝ)) atTop (𝓝 1) := by
  have h1 := (tendsto_const_nhds (x := (1 : ℝ))).sub
    ((tendsto_const_nhds (x := (m : ℝ))).div_atTop tendsto_natCast_atTop_atTop)
  rw [sub_zero] at h1; exact h1.congr' ((eventually_ge_atTop (max m 1)).mono fun k hk ↦ by
    dsimp only; rw [Nat.cast_sub ((le_max_left m 1).trans hk)]
    field_simp [(Nat.cast_pos.mpr ((le_max_right m 1).trans hk)).ne'])

private lemma tendsto_natCast_sub_rpow_div_rpow (m : ℕ) (γ : ℝ) :
    Tendsto (fun k : ℕ ↦ ((k - m : ℕ) : ℝ) ^ γ / (k : ℝ) ^ γ) atTop (𝓝 1) := by
  have hcomp : Tendsto (fun k : ℕ ↦ (((k - m : ℕ) : ℝ) / (k : ℝ)) ^ γ) atTop (𝓝 1) := by
    simpa only [Real.one_rpow, Function.comp_def] using (Real.continuousAt_rpow_const (1 : ℝ) γ
      (Or.inl one_ne_zero)).tendsto.comp (tendsto_natCast_sub_div m)
  exact hcomp.congr' ((eventually_ge_atTop m).mono fun k _ ↦ by
    dsimp only; rw [Real.div_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)])

private lemma tendsto_natCast_rpow_div_sub_rpow (m : ℕ) (γ : ℝ) :
    Tendsto (fun k : ℕ ↦ (k : ℝ) ^ γ / ((k - m : ℕ) : ℝ) ^ γ) atTop (𝓝 1) := by
  simpa only [inv_one] using
    ((tendsto_natCast_sub_rpow_div_rpow m γ).inv₀ one_ne_zero).congr fun _ ↦ by rw [inv_div]

private lemma tendsto_natCast_pred2_sub_pred1_rpow_div (γ : ℝ) :
    Tendsto (fun k : ℕ ↦ (((k - 2 : ℕ) : ℝ) ^ γ - ((k - 1 : ℕ) : ℝ) ^ γ) / (k : ℝ) ^ (γ - 1))
      atTop (𝓝 (-γ)) := by
  have hshift := (tendsto_natCast_pred_sub_rpow_div γ).comp (tendsto_sub_atTop_nat 1)
  simpa only [mul_one] using (hshift.mul (tendsto_natCast_sub_rpow_div_rpow 1 (γ - 1))).congr'
    ((eventually_ge_atTop 2).mono fun k hk ↦ by
      have hk1 : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have hk0 : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
      simp only [Function.comp_apply, show k - 1 - 1 = k - 2 by omega]
      field_simp [(Real.rpow_pos_of_pos hk1 (γ - 1)).ne',
        (Real.rpow_pos_of_pos hk0 (γ - 1)).ne'])

private lemma tendsto_natCast_second_diff_pred_rpow_div (γ : ℝ) :
    Tendsto (fun k : ℕ ↦ (((k - 2 : ℕ) : ℝ) ^ γ + (k : ℝ) ^ γ - 2 * ((k - 1 : ℕ) : ℝ) ^ γ) /
        (k : ℝ) ^ (γ - 2)) atTop (𝓝 (γ * (γ - 1))) := by
  have hshift := (tendsto_natCast_second_diff_rpow_div γ).comp (tendsto_sub_atTop_nat 1)
  simpa only [mul_one] using (hshift.mul (tendsto_natCast_sub_rpow_div_rpow 1 (γ - 2))).congr'
    ((eventually_ge_atTop 2).mono fun k hk ↦ by
      have hk1 : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have hk0 : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
      simp only [Function.comp_apply, show k - 1 + 1 = k by omega, show k - 1 - 1 = k - 2 by omega]
      rw [add_comm ((k : ℝ) ^ γ) (((k - 2 : ℕ) : ℝ) ^ γ)]
      field_simp [(Real.rpow_pos_of_pos hk1 (γ - 2)).ne',
        (Real.rpow_pos_of_pos hk0 (γ - 2)).ne'])

private lemma tendsto_rpow_of_nonpos {delta : ℝ} (hδ : delta ≤ 0) :
    Tendsto (fun k : ℕ ↦ (k : ℝ) ^ delta) atTop (𝓝 (if delta = 0 then (1 : ℝ) else 0)) := by
  rcases hδ.eq_or_lt with rfl | hlt
  · simp only [↓reduceIte, Real.rpow_zero]; exact tendsto_const_nhds
  · simp only [hlt.ne, ↓reduceIte]; exact tendsto_natCast_rpow_zero hlt

private lemma tendsto_pred_diff_mul_rpow_zero (γ : ℝ) {e : ℝ} (he : e < 0) :
    Tendsto (fun k : ℕ ↦ ((((k - 1 : ℕ) : ℝ) ^ γ - (k : ℝ) ^ γ) / (k : ℝ) ^ (γ - 1)) *
      (k : ℝ) ^ e) atTop (𝓝 0) :=
  mul_zero (-γ) ▸ (tendsto_natCast_pred_sub_rpow_div γ).mul (tendsto_natCast_rpow_zero he)

private lemma tendsto_sub_ratio_mul_rpow_zero (m : ℕ) (γ : ℝ) {e : ℝ} (he : e < 0) :
    Tendsto (fun k : ℕ ↦ (((k - m : ℕ) : ℝ) ^ γ / (k : ℝ) ^ γ) * (k : ℝ) ^ e) atTop (𝓝 0) :=
  mul_zero (1 : ℝ) ▸ (tendsto_natCast_sub_rpow_div_rpow m γ).mul (tendsto_natCast_rpow_zero he)

private lemma tendsto_const_mul_rpow_zero (C : ℝ) {e : ℝ} (he : e < 0) :
    Tendsto (fun k : ℕ ↦ C * (k : ℝ) ^ e) atTop (𝓝 0) :=
  mul_zero C ▸ (tendsto_natCast_rpow_zero he).const_mul C

private lemma isTheta_of_tendsto_div_rpow_pos {g : ℕ → ℝ} {γ L : ℝ} (hL : 0 < L)
    (hlim : Tendsto (fun k : ℕ ↦ g k / (k : ℝ) ^ γ) atTop (𝓝 L)) :
    g =Θ[atTop] fun k : ℕ ↦ (k : ℝ) ^ γ := by
  have hev : ∀ᶠ k : ℕ in atTop, (L / 2) * (k : ℝ) ^ γ ≤ g k ∧ g k ≤ (2 * L) * (k : ℝ) ^ γ := by
    filter_upwards [eventually_ge_atTop 1,
      hlim.eventually (Ioo_mem_nhds (by linarith : L / 2 < L) (by linarith : L < 2 * L))]
      with k hk hmem
    have hpow := Real.rpow_pos_of_pos (Nat.cast_pos.mpr hk) γ
    exact ⟨(le_div_iff₀ hpow).mp hmem.1.le, (div_le_iff₀ hpow).mp hmem.2.le⟩
  refine ⟨Asymptotics.isBigO_iff.mpr ⟨2 * L, ?_⟩, Asymptotics.isBigO_iff.mpr ⟨(L / 2)⁻¹, ?_⟩⟩
  · filter_upwards [eventually_ge_atTop 1, hev] with k hk ⟨hlo, hhi⟩
    have hpow := (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hk) γ).le
    rw [Real.norm_of_nonneg (le_trans (mul_nonneg (by positivity) hpow) hlo),
      Real.norm_of_nonneg hpow]; exact hhi
  · filter_upwards [eventually_ge_atTop 1, hev] with k hk ⟨hlo, _⟩
    have hpow := (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hk) γ).le
    rw [Real.norm_of_nonneg hpow, Real.norm_of_nonneg (le_trans (mul_nonneg (by positivity) hpow)
      hlo)]; exact (le_inv_mul_iff₀ (half_pos hL)).mpr (by linarith)

private lemma eventually_pos_of_tendsto_div_rpow_pos {g : ℕ → ℝ} {γ L : ℝ} (hL : 0 < L)
    (hlim : Tendsto (fun k : ℕ ↦ g k / (k : ℝ) ^ γ) atTop (𝓝 L)) : ∀ᶠ k : ℕ in atTop, 0 < g k := by
  filter_upwards [eventually_ge_atTop 1, hlim.eventually (lt_mem_nhds hL)] with k hk hlt
  exact (div_pos_iff_of_pos_right (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hk) γ)).mp hlt

private lemma rpow_sq {x : ℝ} (hx : 0 ≤ x) (a : ℝ) : (x ^ a) ^ 2 = x ^ (2 * a) := by
  rw [← Real.rpow_natCast (x ^ a) 2, ← Real.rpow_mul hx, Nat.cast_ofNat, mul_comm]
private lemma rpow_mul_eq {x : ℝ} (hx : 0 < x) {a b c : ℝ} (h : a + b = c) :
    x ^ a * x ^ b = x ^ c := by rw [← Real.rpow_add hx, h]
private lemma rpow_div_eq {x : ℝ} (hx : 0 < x) {a b c : ℝ} (h : a - b = c) :
    x ^ a / x ^ b = x ^ c := by rw [← Real.rpow_sub hx, h]
private lemma rpow_div_self_zero {x a b : ℝ} (hx : 0 < x) (h : a - b = 0) :
    x ^ a / x ^ b = 1 := by rw [← Real.rpow_sub hx, h, Real.rpow_zero]
private lemma mul_rpow_ab {a x r : ℝ} (hx : 0 < x) :
    a * x ^ (r - 1) * x ^ r = a * x ^ (2 * r - 1) := by
  rw [mul_assoc, ← Real.rpow_add hx]; congr 2; ring
private lemma mul_mul_rpow_ab {c a x r : ℝ} (hx : 0 < x) :
    c * (a * x ^ (r - 1)) * x ^ r = c * (a * x ^ (2 * r - 1)) := by
  rw [mul_assoc c, mul_assoc a, ← Real.rpow_add hx]; congr 3; ring

/-- Normalized limit of $\mu_k = 2 b_{k-1}^2 \lambda_{k-1}$ for $b_k = k^r$. -/
theorem tendsto_sec3Mu_rpow_div (lam delta r : ℝ) :
    Tendsto (fun k : ℕ ↦ sec3Mu (fun j ↦ (j : ℝ) ^ r) lam delta k / (k : ℝ) ^ (2 * r + delta))
      atTop (𝓝 (2 * lam)) := by
  simpa only [mul_one] using
    ((tendsto_natCast_sub_rpow_div_rpow 1 (2 * r + delta)).const_mul (2 * lam)).congr'
      ((eventually_ge_atTop 2).mono fun k hk ↦ by
        have hk1_pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
        rw [sec3Mu_def, stepSeq_def, rpow_sq hk1_pos.le, mul_div_assoc']
        have h2 := rpow_mul_eq hk1_pos (rfl : 2 * r + delta = 2 * r + delta)
        congr 1; linear_combination -2 * lam * h2)

/-- Exact asymptotic order $\mu_k = \Theta(k^{2r + \delta})$ for $b_k = k^r$ and $\lambda > 0$. -/
theorem sec3Mu_rpow_isTheta {lam : ℝ} (hlam : 0 < lam) (delta r : ℝ) :
    sec3Mu (fun j ↦ (j : ℝ) ^ r) lam delta =Θ[atTop] fun k : ℕ ↦ (k : ℝ) ^ (2 * r + delta) :=
  isTheta_of_tendsto_div_rpow_pos (by positivity) (tendsto_sec3Mu_rpow_div lam delta r)

/-- Strict positivity of $\mu_k$ for $b_k = k^r$, $\lambda > 0$, and $k \ge 2$. -/
theorem sec3Mu_rpow_pos {lam : ℝ} (hlam : 0 < lam) (delta r : ℝ) {k : ℕ} (hk : 2 ≤ k) :
    0 < sec3Mu (fun j ↦ (j : ℝ) ^ r) lam delta k := by
  rw [sec3Mu_def]; exact mul_pos (mul_pos zero_lt_two (sq_pos_of_pos (Real.rpow_pos_of_pos
    (Nat.cast_pos.mpr (by omega)) r))) (stepSeq_pos hlam delta (by omega))

/-- Normalized limit of $\nu_k$ for $a_k = a k^{r-1}$, $b_k = k^r$. -/
theorem tendsto_sec3Nu_rpow_div {q p : ℝ} (hq1 : q < 1) (hp1 : 1 < p) (α c r a : ℝ) :
    Tendsto (fun k : ℕ ↦ sec3Nu (fun j ↦ a * (j : ℝ) ^ (r - 1)) (fun j ↦ (j : ℝ) ^ r) α q c p k /
        (k : ℝ) ^ (2 * r - 1 - q)) atTop (𝓝 (a * α)) := by
  have hsum := ((tendsto_const_nhds (x := a * α)).add ((tendsto_pred_diff_mul_rpow_zero (2 * r - 1)
    (by linarith : q - 1 < 0)).const_mul a)).add ((tendsto_const_mul_rpow_zero (a ^ 2)
    (by linarith : q - 1 < 0)).neg.add (tendsto_const_mul_rpow_zero (a * c)
    (by linarith : q - p < 0)))
  simp only [mul_zero, neg_zero, add_zero] at hsum
  refine hsum.congr' ((eventually_ge_atTop 2).mono fun k hk ↦ ?_)
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hk1_pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  dsimp only; rw [sec3Nu_def, alphaSeq_def, tikhSeq_def]
  have hden := (Real.rpow_pos_of_pos hk_pos (2 * r - 1 - q)).ne'
  have h2 := (Real.rpow_pos_of_pos hk_pos (2 * r - 1 - 1)).ne'
  rw [mul_rpow_ab hk_pos, mul_rpow_ab hk1_pos, mul_mul_rpow_ab hk_pos, mul_pow, rpow_sq hk_pos.le,
    eq_div_iff hden]
  conv_rhs => simp only [div_eq_mul_inv, ← Real.rpow_neg hk_pos.le]
  rw [add_mul, add_mul, show a * ((((k - 1 : ℕ) : ℝ) ^ (2 * r - 1) - (k : ℝ) ^ (2 * r - 1)) /
      (k : ℝ) ^ (2 * r - 1 - 1) * (k : ℝ) ^ (q - 1)) * (k : ℝ) ^ (2 * r - 1 - q) =
      a * (((k - 1 : ℕ) : ℝ) ^ (2 * r - 1) - (k : ℝ) ^ (2 * r - 1)) * ((k : ℝ) ^ (q - 1) *
        (k : ℝ) ^ (2 * r - 1 - q) / (k : ℝ) ^ (2 * r - 1 - 1)) by field_simp [h2],
    ← Real.rpow_add hk_pos, rpow_div_self_zero hk_pos (by ring), mul_one]
  have b1 := rpow_mul_eq hk_pos (by ring : 2 * r - 1 + -q = 2 * r - 1 - q)
  have b2 := rpow_mul_eq hk_pos (by ring : 2 * r - 1 + -p = 2 * r - 1 - p)
  have b3 := rpow_mul_eq hk_pos (by ring : q - 1 + (2 * r - 1 - q) = 2 * (r - 1))
  have b4 := rpow_mul_eq hk_pos (by ring : q - p + (2 * r - 1 - q) = 2 * r - 1 - p)
  linear_combination -a ^ 2 * b3 + a * c * b4 - a * α * b1 - a * c * b2

/-- Exact asymptotic order and eventual positivity of $\nu_k$ for the power schedule. -/
theorem sec3Nu_rpow_isTheta_and_pos {q p α a : ℝ} (hq1 : q < 1) (hp1 : 1 < p) (hα : 0 < α)
    (ha : 0 < a) (c r : ℝ) : (sec3Nu (fun j ↦ a * (j : ℝ) ^ (r - 1)) (fun j ↦ (j : ℝ) ^ r)
        α q c p =Θ[atTop] fun k : ℕ ↦ (k : ℝ) ^ (2 * r - 1 - q)) ∧ ∀ᶠ k : ℕ in atTop,
        0 < sec3Nu (fun j ↦ a * (j : ℝ) ^ (r - 1)) (fun j ↦ (j : ℝ) ^ r) α q c p k :=
  ⟨isTheta_of_tendsto_div_rpow_pos (mul_pos ha hα) (tendsto_sec3Nu_rpow_div hq1 hp1 α c r a),
    eventually_pos_of_tendsto_div_rpow_pos (mul_pos ha hα)
      (tendsto_sec3Nu_rpow_div hq1 hp1 α c r a)⟩

/-- Normalized limit of $\sigma_k$ for $a_k = a k^{r-1}$, $b_k = k^r$. -/
theorem tendsto_sec3Sigma_rpow_div {q p lam delta : ℝ} (hq0 : 0 < q) (hp0 : 0 < p)
    (hδ : delta ≤ 0) (α c r a : ℝ) :
    Tendsto (fun k : ℕ ↦ sec3Sigma (fun j ↦ (j : ℝ) ^ r) (fun j ↦ a * (j : ℝ) ^ (r - 1))
        α q c p lam delta k / (k : ℝ) ^ (2 * r - p))
      atTop (𝓝 (if delta = 0 then c * (1 - lam) else c)) := by
  have h1 : Tendsto (fun k : ℕ ↦ c * (1 - lam * (((k - 1 : ℕ) : ℝ) ^ (2 * r + delta) /
      (k : ℝ) ^ (2 * r + delta)) * (k : ℝ) ^ delta)) atTop
      (𝓝 (if delta = 0 then c * (1 - lam) else c)) := by
    have hlim := ((tendsto_const_nhds (x := (1 : ℝ))).sub (((tendsto_natCast_sub_rpow_div_rpow 1
      (2 * r + delta)).const_mul lam).mul (tendsto_rpow_of_nonpos hδ))).const_mul c
    rcases hδ.eq_or_lt with rfl | hlt
    · simpa only [↓reduceIte, mul_one] using hlim
    · simpa only [hlt.ne, ↓reduceIte, mul_zero, sub_zero, mul_one] using hlim
  have hsum := ((h1.add (tendsto_const_mul_rpow_zero (a * c) (by norm_num : (-1 : ℝ) < 0))).add
    (tendsto_const_mul_rpow_zero (α * c) (neg_neg_iff_pos.mpr hq0)).neg).add
    (tendsto_const_mul_rpow_zero (c ^ 2) (neg_neg_iff_pos.mpr hp0)).neg
  simp only [neg_zero, add_zero] at hsum
  refine hsum.congr' ((eventually_ge_atTop 2).mono fun k hk ↦ ?_)
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hk1_pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  dsimp only; rw [sec3Sigma_def, alphaSeq_def, tikhSeq_def, stepSeq_def]
  have hden := (Real.rpow_pos_of_pos hk_pos (2 * r - p)).ne'
  rw [rpow_sq hk_pos.le, rpow_sq hk1_pos.le, mul_rpow_ab hk_pos,
    mul_left_comm (((k - 1 : ℕ) : ℝ) ^ (2 * r)) lam _, ← Real.rpow_add hk1_pos, eq_div_iff hden]
  conv_rhs => simp only [div_eq_mul_inv, ← Real.rpow_neg hk_pos.le]
  rw [add_mul, add_mul, mul_sub c, mul_one, add_mul, sub_mul,
    show c * (lam * (((k - 1 : ℕ) : ℝ) ^ (2 * r + delta) / (k : ℝ) ^ (2 * r + delta)) *
        (k : ℝ) ^ delta) * (k : ℝ) ^ (2 * r - p) = c * (lam * ((k - 1 : ℕ) : ℝ) ^ (2 * r + delta) *
        ((k : ℝ) ^ delta * (k : ℝ) ^ (2 * r - p) / (k : ℝ) ^ (2 * r + delta))) by
      field_simp [(Real.rpow_pos_of_pos hk_pos (2 * r + delta)).ne'],
    ← Real.rpow_add hk_pos, rpow_div_eq hk_pos (by ring : delta + (2 * r - p) - (2 * r + delta) =
      -p), mul_pow, rpow_sq hk_pos.le]
  linear_combination c ^ 2 * rpow_mul_eq hk_pos (by ring : 2 * r + 2 * -p = 2 * r - 2 * p) -
    c * rpow_mul_eq hk_pos (by ring : 2 * r + -p = 2 * r - p) + α * c * (by
      rw [← Real.rpow_add hk_pos, ← Real.rpow_add hk_pos]; congr 1 :
      (k : ℝ) ^ (2 * r) * (k : ℝ) ^ (-q) * (k : ℝ) ^ (-p) = (k : ℝ) ^ (2 * r - q - p)) -
    a * c * rpow_mul_eq hk_pos (by ring : 2 * r - 1 + -p = 2 * r - 1 - p) +
    a * c * rpow_mul_eq hk_pos (by ring : (-1 : ℝ) + (2 * r - p) = 2 * r - 1 - p) -
    α * c * rpow_mul_eq hk_pos (by ring : -q + (2 * r - p) = 2 * r - q - p) -
    c ^ 2 * rpow_mul_eq hk_pos (by ring : -p + (2 * r - p) = 2 * r - 2 * p)

/-- Exact asymptotic order and eventual positivity of $\sigma_k$ for the power schedule. -/
theorem sec3Sigma_rpow_isTheta_and_pos {q p c lam delta : ℝ} (hq0 : 0 < q) (hp0 : 0 < p)
    (hc : 0 < c) (hδ : delta ≤ 0) (hδ0 : delta = 0 → lam < 1) (α r a : ℝ) :
    (sec3Sigma (fun j ↦ (j : ℝ) ^ r) (fun j ↦ a * (j : ℝ) ^ (r - 1)) α q c p lam delta
        =Θ[atTop] fun k : ℕ ↦ (k : ℝ) ^ (2 * r - p)) ∧ ∀ᶠ k : ℕ in atTop,
        0 < sec3Sigma (fun j ↦ (j : ℝ) ^ r) (fun j ↦ a * (j : ℝ) ^ (r - 1)) α q c p lam
          delta k := by
  have hL : 0 < if delta = 0 then c * (1 - lam) else c := by
    split_ifs with h0
    · exact mul_pos hc (sub_pos.mpr (hδ0 h0))
    · exact hc
  exact ⟨isTheta_of_tendsto_div_rpow_pos hL (tendsto_sec3Sigma_rpow_div hq0 hp0 hδ α c r a),
    eventually_pos_of_tendsto_div_rpow_pos hL (tendsto_sec3Sigma_rpow_div hq0 hp0 hδ α c r a)⟩

/-- Normalized limit of $\xi_k = b_{k-1}^2 \lambda_{k-1}^2$ for $b_k = k^r$. -/
theorem tendsto_sec3Xi_rpow_div (lam delta r : ℝ) :
    Tendsto (fun k : ℕ ↦ sec3Xi (fun j ↦ (j : ℝ) ^ r) lam delta k / (k : ℝ) ^ (2 * r + 2 * delta))
      atTop (𝓝 (lam ^ 2)) := by
  simpa only [mul_one] using
    ((tendsto_natCast_sub_rpow_div_rpow 1 (2 * r + 2 * delta)).const_mul (lam ^ 2)).congr'
      ((eventually_ge_atTop 2).mono fun k hk ↦ by
        have hk1_pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
        rw [sec3Xi_def, stepSeq_def, mul_pow, rpow_sq hk1_pos.le, rpow_sq hk1_pos.le,
          mul_left_comm _ (lam ^ 2) _, ← Real.rpow_add hk1_pos]; ring)

/-- Exact asymptotic order $\xi_k = \Theta(k^{2r + 2\delta})$ and positivity for $k \ge 2$. -/
theorem sec3Xi_rpow_isTheta_and_pos {lam : ℝ} (hlam : 0 < lam) (delta r : ℝ) :
    (sec3Xi (fun j ↦ (j : ℝ) ^ r) lam delta =Θ[atTop] fun k : ℕ ↦ (k : ℝ) ^ (2 * r + 2 * delta)) ∧
      ∀ k ≥ 2, 0 < sec3Xi (fun j ↦ (j : ℝ) ^ r) lam delta k :=
  ⟨isTheta_of_tendsto_div_rpow_pos (sq_pos_of_pos hlam) (tendsto_sec3Xi_rpow_div lam delta r),
    fun _ hk ↦ by rw [sec3Xi_def]; exact mul_pos (sq_pos_of_pos (Real.rpow_pos_of_pos
      (Nat.cast_pos.mpr (by omega)) r)) (sq_pos_of_pos (stepSeq_pos hlam delta (by omega)))⟩

/-- Normalized limit of $m_k$ for $a_k = a k^{r-1}$, $b_k = k^r$. -/
theorem tendsto_sec3M_rpow_div (lam delta r a : ℝ) :
    Tendsto (fun k : ℕ ↦ sec3M (fun j ↦ a * (j : ℝ) ^ (r - 1)) (fun j ↦ (j : ℝ) ^ r)
        lam delta k / (k : ℝ) ^ (2 * r - 1 + delta))
      atTop (𝓝 (2 * lam * (a - (2 * r + delta)))) := by
  have hsum := ((tendsto_natCast_sub_rpow_div_rpow 1 (2 * r - 1 + delta)).const_mul
    (2 * a * lam)).add ((tendsto_natCast_pred2_sub_pred1_rpow_div (2 * r + delta)).const_mul
    (2 * lam))
  rw [show 2 * a * lam * 1 + 2 * lam * -(2 * r + delta) = 2 * lam * (a - (2 * r + delta)) by ring]
    at hsum; refine hsum.congr' ((eventually_ge_atTop 3).mono fun k hk ↦ ?_)
  have hk1_pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk2_pos : (0 : ℝ) < ((k - 2 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  dsimp only; rw [sec3M_def, stepSeq_def, stepSeq_def, mul_mul_rpow_ab hk1_pos, rpow_sq hk2_pos.le,
    rpow_sq hk1_pos.le, show 2 * r + delta - 1 = 2 * r - 1 + delta by ring]
  have m1 := rpow_mul_eq hk1_pos (rfl : 2 * r - 1 + delta = 2 * r - 1 + delta)
  have m2 := rpow_mul_eq hk2_pos (rfl : 2 * r + delta = 2 * r + delta)
  have m3 := rpow_mul_eq hk1_pos (rfl : 2 * r + delta = 2 * r + delta)
  rw [mul_div_assoc', mul_div_assoc', ← add_div]
  congr 1; linear_combination -2 * a * lam * m1 - 2 * lam * m2 + 2 * lam * m3

/-- Exact asymptotic order and eventual positivity of $m_k$ for the power schedule. -/
theorem sec3M_rpow_isTheta_and_pos {q lam delta r a : ℝ} (hlam : 0 < lam) (hδ : delta ≤ 0)
    (hr1 : r ≤ (q + 1) / 2) (ha : 1 + q < a) : (sec3M (fun j ↦ a * (j : ℝ) ^ (r - 1))
        (fun j ↦ (j : ℝ) ^ r) lam delta =Θ[atTop] fun k : ℕ ↦ (k : ℝ) ^ (2 * r - 1 + delta)) ∧
      ∀ᶠ k : ℕ in atTop, 0 < sec3M (fun j ↦ a * (j : ℝ) ^ (r - 1)) (fun j ↦ (j : ℝ) ^ r)
        lam delta k := by
  have hL : 0 < 2 * lam * (a - (2 * r + delta)) := mul_pos (by positivity) (by linarith)
  exact ⟨isTheta_of_tendsto_div_rpow_pos hL (tendsto_sec3M_rpow_div lam delta r a),
    eventually_pos_of_tendsto_div_rpow_pos hL (tendsto_sec3M_rpow_div lam delta r a)⟩

/-- Normalized limit of $n_k$ for $a_k = a k^{r-1}$, $b_k = k^r$, $s_k = s / k^{p - q}$. -/
theorem tendsto_sec3N_rpow_div {q p : ℝ} (hq1 : q < 1) (hpq : p ≤ q + 1) (α c r a s : ℝ) :
    Tendsto (fun k : ℕ ↦ sec3N (fun j ↦ a * (j : ℝ) ^ (r - 1)) (fun j ↦ (j : ℝ) ^ r) α q c p
        (fun j ↦ s / (j : ℝ) ^ (p - q)) k / (k : ℝ) ^ (2 * r - 1 - p))
      atTop (𝓝 (if p = q + 1 then a * (c - s * α) + a * α * (1 + q - 2 * r)
        else a * (c - s * α))) := by
  have ht1 := (tendsto_natCast_sub_rpow_div_rpow 1 (2 * r - 1 - p)).const_mul (a * c)
  have ht2 := ((tendsto_natCast_second_diff_pred_rpow_div (2 * r - 1)).mul
    (tendsto_natCast_rpow_zero (by linarith : p - 2 < 0))).const_mul a
  have ht3 := (((tendsto_natCast_rpow_div_sub_rpow 1 (p - q)).const_mul (a * s)).mul
    (tendsto_pred_diff_mul_rpow_zero (2 * r - 1) (by linarith : q - 1 < 0))).neg
  have ht4 := ((tendsto_natCast_rpow_div_sub_rpow 1 (p - q)).const_mul (a * s * α)).neg
  have hpow : Tendsto (fun k : ℕ ↦ (k : ℝ) ^ (p - q - 1)) atTop
      (𝓝 (if p = q + 1 then (1 : ℝ) else 0)) := by
    rcases hpq.eq_or_lt with hcrit | hlt
    · simp only [hcrit, ↓reduceIte, show q + 1 - q - 1 = 0 by ring, Real.rpow_zero]
      exact tendsto_const_nhds
    · simp only [hlt.ne, ↓reduceIte]; exact tendsto_natCast_rpow_zero (by linarith)
  have ht5 := ((tendsto_natCast_pred_sub_rpow_div (2 * r - 1 - q)).mul hpow).const_mul (a * α)
  have hsum := (((ht1.add ht2).add ht3).add ht4).add ht5
  have hlim_eq : a * c * 1 + a * ((2 * r - 1) * (2 * r - 1 - 1) * 0) + -(a * s * 1 * 0) +
      -(a * s * α * 1) + a * α * (-(2 * r - 1 - q) * (if p = q + 1 then 1 else 0)) =
      if p = q + 1 then a * (c - s * α) + a * α * (1 + q - 2 * r) else a * (c - s * α) := by
    split_ifs <;> ring
  rw [hlim_eq] at hsum; refine hsum.congr' ((eventually_ge_atTop 3).mono fun k hk ↦ ?_)
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hk1_pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk2_pos : (0 : ℝ) < ((k - 2 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  dsimp only; rw [sec3N_def, alphaSeq_def, alphaSeq_def, tikhSeq_def]
  have hden := (Real.rpow_pos_of_pos hk_pos (2 * r - 1 - p)).ne'
  have h1q := (Real.rpow_pos_of_pos hk1_pos (p - q)).ne'
  have hk3 := (Real.rpow_pos_of_pos hk_pos (2 * r - 1 - 2)).ne'
  have hk2 := (Real.rpow_pos_of_pos hk_pos (2 * r - 1 - 1)).ne'
  have hk2q := (Real.rpow_pos_of_pos hk_pos (2 * r - 1 - q - 1)).ne'
  rw [mul_rpow_ab hk1_pos, mul_rpow_ab hk2_pos, mul_mul_rpow_ab hk1_pos, mul_mul_rpow_ab hk_pos,
    eq_div_iff hden]
  conv_rhs => simp only [div_eq_mul_inv, ← Real.rpow_neg hk1_pos.le, ← Real.rpow_neg hk_pos.le]
  rw [add_mul, add_mul, add_mul, add_mul, mul_assoc (a * c) _ _, div_mul_cancel₀ _ hden,
    show a * (_ / _ * (k : ℝ) ^ (p - 2)) * (k : ℝ) ^ (2 * r - 1 - p) =
      a * (((k - 2 : ℕ) : ℝ) ^ (2 * r - 1) + (k : ℝ) ^ (2 * r - 1) -
        2 * ((k - 1 : ℕ) : ℝ) ^ (2 * r - 1)) * ((k : ℝ) ^ (2 * r - 1 - p) /
          (k : ℝ) ^ (2 * r - 1 - 2) * (k : ℝ) ^ (p - 2)) by field_simp [hk3],
    rpow_div_eq hk_pos (by ring : 2 * r - 1 - p - (2 * r - 1 - 2) = -(p - 2)),
    ← Real.rpow_add hk_pos, show -(p - 2) + (p - 2) = 0 by ring, Real.rpow_zero, mul_one,
    show -(a * s * ((k : ℝ) ^ (p - q) / ((k - 1 : ℕ) : ℝ) ^ (p - q)) *
        (_ / _ * (k : ℝ) ^ (q - 1))) * (k : ℝ) ^ (2 * r - 1 - p) =
      -(a * s * ((k - 1 : ℕ) : ℝ) ^ (-(p - q)) * (((k - 1 : ℕ) : ℝ) ^ (2 * r - 1) -
        (k : ℝ) ^ (2 * r - 1)) * ((k : ℝ) ^ (p - q) * (k : ℝ) ^ (q - 1) *
          (k : ℝ) ^ (2 * r - 1 - p) / (k : ℝ) ^ (2 * r - 1 - 1))) by
      rw [Real.rpow_neg hk1_pos.le]; field_simp [h1q, hk2],
    ← Real.rpow_add hk_pos, ← Real.rpow_add hk_pos, rpow_div_self_zero hk_pos (by ring), mul_one,
    show -(a * s * α * ((k : ℝ) ^ (p - q) / ((k - 1 : ℕ) : ℝ) ^ (p - q))) *
        (k : ℝ) ^ (2 * r - 1 - p) = -(a * s * α * ((k - 1 : ℕ) : ℝ) ^ (-(p - q)) *
        ((k : ℝ) ^ (p - q) * (k : ℝ) ^ (2 * r - 1 - p))) by
      rw [Real.rpow_neg hk1_pos.le]; field_simp [h1q],
    rpow_mul_eq hk_pos (by ring : p - q + (2 * r - 1 - p) = 2 * r - 1 - q),
    show a * α * (_ / _ * (k : ℝ) ^ (p - q - 1)) * (k : ℝ) ^ (2 * r - 1 - p) =
      a * α * (((k - 1 : ℕ) : ℝ) ^ (2 * r - 1 - q) - (k : ℝ) ^ (2 * r - 1 - q)) *
        ((k : ℝ) ^ (p - q - 1) * (k : ℝ) ^ (2 * r - 1 - p) / (k : ℝ) ^ (2 * r - 1 - q - 1)) by
      field_simp [hk2q], ← Real.rpow_add hk_pos, rpow_div_self_zero hk_pos (by ring), mul_one]
  linear_combination -a * α * rpow_mul_eq hk1_pos (by ring : 2 * r - 1 + -q = 2 * r - 1 - q) -
    a * c * rpow_mul_eq hk1_pos (by ring : 2 * r - 1 + -p = 2 * r - 1 - p) +
    a * α * (1 + s * ((k - 1 : ℕ) : ℝ) ^ (-(p - q))) *
      rpow_mul_eq hk_pos (by ring : 2 * r - 1 + -q = 2 * r - 1 - q)

/-- Exact asymptotic order and eventual positivity of $n_k$ for the power schedule. -/
theorem sec3N_rpow_isTheta_and_pos {q p α c r a s : ℝ} (hq1 : q < 1) (hpq : p ≤ q + 1)
    (hα : 0 < α) (hr1 : r ≤ (q + 1) / 2) (ha : 0 < a) (hs_lt : s < c / α) :
    (sec3N (fun j ↦ a * (j : ℝ) ^ (r - 1)) (fun j ↦ (j : ℝ) ^ r) α q c p
        (fun j ↦ s / (j : ℝ) ^ (p - q)) =Θ[atTop] fun k : ℕ ↦ (k : ℝ) ^ (2 * r - 1 - p)) ∧
      ∀ᶠ k : ℕ in atTop, 0 < sec3N (fun j ↦ a * (j : ℝ) ^ (r - 1)) (fun j ↦ (j : ℝ) ^ r)
        α q c p (fun j ↦ s / (j : ℝ) ^ (p - q)) k := by
  have hcs : 0 < c - s * α := sub_pos.mpr ((lt_div_iff₀ hα).mp hs_lt)
  have hL : 0 < if p = q + 1 then a * (c - s * α) + a * α * (1 + q - 2 * r)
      else a * (c - s * α) := by
    split_ifs
    · linarith [mul_pos ha hcs,
        mul_nonneg (mul_nonneg ha.le hα.le) (by linarith : 0 ≤ 1 + q - 2 * r)]
    · exact mul_pos ha hcs
  exact ⟨isTheta_of_tendsto_div_rpow_pos hL (tendsto_sec3N_rpow_div hq1 hpq α c r a s),
    eventually_pos_of_tendsto_div_rpow_pos hL (tendsto_sec3N_rpow_div hq1 hpq α c r a s)⟩

/-- Normalized limit of $\eta_k$ for $a_k = a k^{r-1}$, $b_k = k^r$. -/
theorem tendsto_sec3Eta_rpow_div {q p : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hp1 : 1 < p)
    (α c r a : ℝ) : Tendsto (fun k : ℕ ↦ sec3Eta (fun j ↦ a * (j : ℝ) ^ (r - 1))
      (fun j ↦ (j : ℝ) ^ r) α q c p k / (k : ℝ) ^ (2 * r - q)) atTop (𝓝 (2 * α)) := by
  have hsum := ((((((tendsto_const_nhds (x := 2 * α)).add
    (tendsto_const_mul_rpow_zero (α ^ 2) (neg_neg_iff_pos.mpr hq0)).neg).add
    (tendsto_pred_diff_mul_rpow_zero (2 * r) (by linarith : q - 1 < 0))).add
    (tendsto_const_mul_rpow_zero a (by linarith : q - 1 < 0)).neg).add
    (tendsto_const_mul_rpow_zero (α * a) (by norm_num : (-1 : ℝ) < 0))).add
    (tendsto_const_mul_rpow_zero c (by linarith : q - p < 0))).add
    ((tendsto_const_mul_rpow_zero (α * c) (by linarith : -p < 0)).neg.add
      ((tendsto_sub_ratio_mul_rpow_zero 1 (2 * r - 1) (by linarith : q - 1 < 0)).const_mul
        (3 * a)).neg)
  simp only [mul_zero, add_zero, neg_zero] at hsum
  refine hsum.congr' ((eventually_ge_atTop 2).mono fun k hk ↦ ?_)
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hk1_pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  dsimp only; rw [sec3Eta_def, alphaSeq_def, tikhSeq_def]
  have hden := (Real.rpow_pos_of_pos hk_pos (2 * r - q)).ne'
  have hk2_ne := (Real.rpow_pos_of_pos hk_pos (2 * r - 1)).ne'
  rw [rpow_sq hk_pos.le, rpow_sq hk1_pos.le, mul_mul_rpow_ab hk_pos, mul_mul_rpow_ab hk1_pos,
    eq_div_iff hden]
  conv_rhs => simp only [div_eq_mul_inv, ← Real.rpow_neg hk_pos.le]
  rw [add_mul, add_mul, add_mul, add_mul, add_mul, add_mul, add_mul,
    show (_ / (k : ℝ) ^ (2 * r - 1)) * (k : ℝ) ^ (q - 1) * (k : ℝ) ^ (2 * r - q) =
      (((k - 1 : ℕ) : ℝ) ^ (2 * r) - (k : ℝ) ^ (2 * r)) *
        ((k : ℝ) ^ (q - 1) * (k : ℝ) ^ (2 * r - q) / (k : ℝ) ^ (2 * r - 1)) by field_simp [hk2_ne],
    show -(3 * a * (((k - 1 : ℕ) : ℝ) ^ (2 * r - 1) / (k : ℝ) ^ (2 * r - 1) * (k : ℝ) ^ (q - 1))) *
        (k : ℝ) ^ (2 * r - q) = -(3 * a * ((k - 1 : ℕ) : ℝ) ^ (2 * r - 1) *
        ((k : ℝ) ^ (q - 1) * (k : ℝ) ^ (2 * r - q) / (k : ℝ) ^ (2 * r - 1))) by field_simp [hk2_ne],
    ← Real.rpow_add hk_pos, rpow_div_self_zero hk_pos (by ring), mul_one]
  simp only [neg_mul, mul_assoc, ← Real.rpow_add hk_pos]
  rw [show q - 1 + (2 * r - q) = 2 * r - 1 by ring,
    show (-1 : ℝ) + (2 * r - q) = 2 * r - 1 - q by ring,
    show q - p + (2 * r - q) = 2 * r - p by ring, show -p + (2 * r - q) = 2 * r - q - p by ring,
    show -q + (2 * r - q) = 2 * r - 2 * q by ring]
  have b2 : (k : ℝ) ^ (2 * r) * ((k : ℝ) ^ (-q)) ^ 2 = (k : ℝ) ^ (2 * r - 2 * q) := by
    rw [rpow_sq hk_pos.le, ← Real.rpow_add hk_pos]; congr 1; ring
  have b3 := rpow_mul_eq hk_pos (by ring : 2 * r + -q = 2 * r - q)
  have b4 := rpow_mul_eq hk_pos (by ring : 2 * r - 1 + -q = 2 * r - 1 - q)
  have b5 := rpow_mul_eq hk_pos (by ring : 2 * r + -p = 2 * r - p)
  have b6 : (k : ℝ) ^ (2 * r) * (k : ℝ) ^ (-q) * (k : ℝ) ^ (-p) = (k : ℝ) ^ (2 * r - q - p) := by
    rw [← Real.rpow_add hk_pos, ← Real.rpow_add hk_pos]; congr 1
  linear_combination α ^ 2 * b2 - 2 * α * b3 - α * a * b4 - c * b5 + α * c * b6

/-- Exact asymptotic order and eventual positivity of $\eta_k$ for the power schedule. -/
theorem sec3Eta_rpow_isTheta_and_pos {q p α : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hp1 : 1 < p)
    (hα : 0 < α) (c r a : ℝ) : (sec3Eta (fun j ↦ a * (j : ℝ) ^ (r - 1)) (fun j ↦ (j : ℝ) ^ r)
        α q c p =Θ[atTop] fun k : ℕ ↦ (k : ℝ) ^ (2 * r - q)) ∧ ∀ᶠ k : ℕ in atTop,
        0 < sec3Eta (fun j ↦ a * (j : ℝ) ^ (r - 1)) (fun j ↦ (j : ℝ) ^ r) α q c p k :=
  ⟨isTheta_of_tendsto_div_rpow_pos (by positivity) (tendsto_sec3Eta_rpow_div hq0 hq1 hp1 α c r a),
    eventually_pos_of_tendsto_div_rpow_pos (by positivity)
      (tendsto_sec3Eta_rpow_div hq0 hq1 hp1 α c r a)⟩

/-- Normalized limit of $t_k$ for $a_k = a k^{r-1}$, $b_k = k^r$. -/
theorem tendsto_sec3T_rpow_div {q p lam delta : ℝ} (hq0 : 0 < q) (hp1 : 1 < p) (hδ : delta ≤ 0)
    (α c r a : ℝ) :
    Tendsto (fun k : ℕ ↦ sec3T (fun j ↦ a * (j : ℝ) ^ (r - 1)) (fun j ↦ (j : ℝ) ^ r)
        α q c p lam delta k / (k : ℝ) ^ (2 * r - 1 - p))
      atTop (𝓝 (if delta = 0 then c * ((a - 2 * r) * (1 - lam) + p)
        else c * (a - (2 * r - p)))) := by
  have ht1 := ((tendsto_natCast_sub_rpow_div_rpow 1 (2 * r - 1 - p)).const_mul (a * c)).mul
    ((tendsto_const_nhds (x := (1 : ℝ))).sub (((tendsto_natCast_sub_rpow_div_rpow 1 delta).const_mul
      lam).mul (tendsto_rpow_of_nonpos hδ)))
  have ht2 := (tendsto_natCast_pred_sub_rpow_div (2 * r - p)).const_mul c
  have ht3 := ((((tendsto_natCast_sub_rpow_div_rpow 1 (-p)).const_mul (lam * c)).mul
    (tendsto_natCast_pred2_sub_pred1_rpow_div (2 * r + delta))).mul (tendsto_rpow_of_nonpos hδ)).neg
  have ht4 := ((tendsto_pred_diff_mul_rpow_zero (2 * r - q - p)
    (neg_neg_iff_pos.mpr hq0)).const_mul (α * c)).neg
  have ht5 := ((tendsto_sub_ratio_mul_rpow_zero 1 (2 * r - 2 * p)
    (by linarith : 1 - p < 0)).const_mul (c ^ 2)).neg
  have hsum := (((ht1.add ht2).add ht3).add ht4).add ht5
  have hlim_eq : a * c * 1 * (1 - lam * 1 * (if delta = 0 then 1 else 0)) + c * -(2 * r - p) +
      -(lam * c * 1 * -(2 * r + delta) * (if delta = 0 then 1 else 0)) + -(α * c * 0) +
      -(c ^ 2 * 0) = if delta = 0 then c * ((a - 2 * r) * (1 - lam) + p)
        else c * (a - (2 * r - p)) := by
    split_ifs with h0
    · subst h0; ring
    · ring
  rw [hlim_eq] at hsum; refine hsum.congr' ((eventually_ge_atTop 3).mono fun k hk ↦ ?_)
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hk1_pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk2_pos : (0 : ℝ) < ((k - 2 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  dsimp only; rw [sec3T_def, alphaSeq_def, alphaSeq_def, tikhSeq_def, tikhSeq_def, stepSeq_def,
    stepSeq_def]
  have hden := (Real.rpow_pos_of_pos hk_pos (2 * r - 1 - p)).ne'
  have hd_ne := (Real.rpow_pos_of_pos hk_pos delta).ne'
  have hp_ne := (Real.rpow_pos_of_pos hk_pos (-p)).ne'
  have h1_ne := (Real.rpow_pos_of_pos hk_pos (2 * r - p - 1)).ne'
  have h2_ne := (Real.rpow_pos_of_pos hk_pos (2 * r + delta - 1)).ne'
  have h3_ne := (Real.rpow_pos_of_pos hk_pos (2 * r - q - p - 1)).ne'
  have h4_ne := (Real.rpow_pos_of_pos hk_pos (2 * r - 2 * p)).ne'
  rw [rpow_sq hk_pos.le, rpow_sq hk1_pos.le, rpow_sq hk2_pos.le, mul_rpow_ab hk1_pos,
    eq_div_iff hden]
  conv_rhs => simp only [div_eq_mul_inv, ← Real.rpow_neg hk1_pos.le, ← Real.rpow_neg hk_pos.le]
  rw [mul_pow, rpow_sq hk1_pos.le, add_mul, add_mul, add_mul, add_mul,
    show a * c * (((k - 1 : ℕ) : ℝ) ^ (2 * r - 1 - p) / (k : ℝ) ^ (2 * r - 1 - p)) *
        (1 - lam * (((k - 1 : ℕ) : ℝ) ^ delta / (k : ℝ) ^ delta) * (k : ℝ) ^ delta) *
        (k : ℝ) ^ (2 * r - 1 - p) = a * c * ((k - 1 : ℕ) : ℝ) ^ (2 * r - 1 - p) -
        a * c * lam * ((k - 1 : ℕ) : ℝ) ^ (2 * r - 1 - p) * ((k - 1 : ℕ) : ℝ) ^ delta *
          ((k : ℝ) ^ delta / (k : ℝ) ^ delta) by field_simp [hden, hd_ne],
    div_self hd_ne, mul_one,
    show c * ((((k - 1 : ℕ) : ℝ) ^ (2 * r - p) - (k : ℝ) ^ (2 * r - p)) /
        (k : ℝ) ^ (2 * r - p - 1)) * (k : ℝ) ^ (2 * r - 1 - p) = c * (((k - 1 : ℕ) : ℝ) ^
        (2 * r - p) - (k : ℝ) ^ (2 * r - p)) * ((k : ℝ) ^ (2 * r - 1 - p) /
          (k : ℝ) ^ (2 * r - p - 1)) by field_simp [h1_ne],
    rpow_div_self_zero hk_pos (by ring), mul_one,
    show -(lam * c * (((k - 1 : ℕ) : ℝ) ^ (-p) / (k : ℝ) ^ (-p)) * ((((k - 2 : ℕ) : ℝ) ^
        (2 * r + delta) - ((k - 1 : ℕ) : ℝ) ^ (2 * r + delta)) / (k : ℝ) ^ (2 * r + delta - 1)) *
        (k : ℝ) ^ delta) * (k : ℝ) ^ (2 * r - 1 - p) = -(lam * c * ((k - 1 : ℕ) : ℝ) ^ (-p) *
        (((k - 2 : ℕ) : ℝ) ^ (2 * r + delta) - ((k - 1 : ℕ) : ℝ) ^ (2 * r + delta)) *
        ((k : ℝ) ^ delta * (k : ℝ) ^ (2 * r - 1 - p) / ((k : ℝ) ^ (-p) *
          (k : ℝ) ^ (2 * r + delta - 1)))) by field_simp [hp_ne, h2_ne],
    ← Real.rpow_add hk_pos, ← Real.rpow_add hk_pos, rpow_div_self_zero hk_pos (by ring), mul_one,
    show -(α * c * ((((k - 1 : ℕ) : ℝ) ^ (2 * r - q - p) - (k : ℝ) ^ (2 * r - q - p)) /
        (k : ℝ) ^ (2 * r - q - p - 1) * (k : ℝ) ^ (-q))) * (k : ℝ) ^ (2 * r - 1 - p) =
      -(α * c * (((k - 1 : ℕ) : ℝ) ^ (2 * r - q - p) - (k : ℝ) ^ (2 * r - q - p)) *
        ((k : ℝ) ^ (-q) * (k : ℝ) ^ (2 * r - 1 - p) / (k : ℝ) ^ (2 * r - q - p - 1))) by
      field_simp [h3_ne],
    ← Real.rpow_add hk_pos, rpow_div_self_zero hk_pos (by ring), mul_one,
    show -(c ^ 2 * (((k - 1 : ℕ) : ℝ) ^ (2 * r - 2 * p) / (k : ℝ) ^ (2 * r - 2 * p) *
        (k : ℝ) ^ (1 - p))) * (k : ℝ) ^ (2 * r - 1 - p) = -(c ^ 2 * ((k - 1 : ℕ) : ℝ) ^
        (2 * r - 2 * p) * ((k : ℝ) ^ (1 - p) * (k : ℝ) ^ (2 * r - 1 - p) /
          (k : ℝ) ^ (2 * r - 2 * p))) by field_simp [h4_ne],
    ← Real.rpow_add hk_pos, rpow_div_self_zero hk_pos (by ring), mul_one]
  have f3 : ((k - 1 : ℕ) : ℝ) ^ (2 * r) * ((k - 1 : ℕ) : ℝ) ^ (-q) *
      ((k - 1 : ℕ) : ℝ) ^ (-p) = ((k - 1 : ℕ) : ℝ) ^ (2 * r - q - p) := by
    rw [← Real.rpow_add hk1_pos, ← Real.rpow_add hk1_pos]; congr 1
  have f8 : (k : ℝ) ^ (2 * r) * (k : ℝ) ^ (-q) * (k : ℝ) ^ (-p) = (k : ℝ) ^ (2 * r - q - p) := by
    rw [← Real.rpow_add hk_pos, ← Real.rpow_add hk_pos]; congr 1
  linear_combination c ^ 2 * rpow_mul_eq hk1_pos (by ring : 2 * r + 2 * -p = 2 * r - 2 * p) -
    c * rpow_mul_eq hk1_pos (by ring : 2 * r + -p = 2 * r - p) + α * c * f3 -
    a * c * (1 - lam * ((k - 1 : ℕ) : ℝ) ^ delta) * rpow_mul_eq hk1_pos (by ring :
      2 * r - 1 + -p = 2 * r - 1 - p) + lam * c * ((k - 1 : ℕ) : ℝ) ^ (-p) * rpow_mul_eq hk2_pos
      (rfl : 2 * r + delta = 2 * r + delta) - lam * c * ((k - 1 : ℕ) : ℝ) ^ (-p) * rpow_mul_eq
      hk1_pos (rfl : 2 * r + delta = 2 * r + delta) + c * rpow_mul_eq hk_pos (by ring :
      2 * r + -p = 2 * r - p) - α * c * f8

/-- Exact asymptotic order and eventual positivity of $t_k$ for the power schedule. -/
theorem sec3T_rpow_isTheta_and_pos {q p c lam delta r a : ℝ} (hq0 : 0 < q) (hp1 : 1 < p)
    (hc : 0 < c) (hδ : delta ≤ 0) (hδ0 : delta = 0 → lam < 1)
    (hr1 : r ≤ (q + 1) / 2) (ha : 1 + q < a) (α : ℝ) :
    (sec3T (fun j ↦ a * (j : ℝ) ^ (r - 1)) (fun j ↦ (j : ℝ) ^ r) α q c p lam delta =Θ[atTop]
        fun k : ℕ ↦ (k : ℝ) ^ (2 * r - 1 - p)) ∧ ∀ᶠ k : ℕ in atTop,
        0 < sec3T (fun j ↦ a * (j : ℝ) ^ (r - 1)) (fun j ↦ (j : ℝ) ^ r) α q c p lam delta k := by
  have h2r : 2 * r < a := by linarith
  have hL : 0 < if delta = 0 then c * ((a - 2 * r) * (1 - lam) + p) else c * (a - (2 * r - p)) := by
    split_ifs with h0
    · exact mul_pos hc (add_pos (mul_pos (sub_pos.mpr h2r) (sub_pos.mpr (hδ0 h0))) (by linarith))
    · exact mul_pos hc (by linarith)
  exact ⟨isTheta_of_tendsto_div_rpow_pos hL (tendsto_sec3T_rpow_div hq0 hp1 hδ α c r a),
    eventually_pos_of_tendsto_div_rpow_pos hL (tendsto_sec3T_rpow_div hq0 hp1 hδ α c r a)⟩

/-- Normalized limit of the right-hand coefficient `sec3A` for the power schedule. -/
theorem tendsto_sec3A_rpow_div {delta : ℝ} (hδ : delta ≤ 0) (c p lam r a : ℝ) :
    Tendsto (fun k : ℕ ↦ sec3A (fun j ↦ a * (j : ℝ) ^ (r - 1)) (fun j ↦ (j : ℝ) ^ r)
        c p lam delta k / (k : ℝ) ^ (2 * r - 1 - p))
      atTop (𝓝 (if delta = 0 then c * (a + lam * p) else a * c)) := by
  have ht1 := (((tendsto_natCast_sub_rpow_div_rpow 1 (2 * r + delta)).const_mul (lam * c)).mul
    (tendsto_natCast_pred_sub_rpow_div (-p))).mul (tendsto_rpow_of_nonpos hδ)
  have hsum := ht1.add (tendsto_const_nhds (x := a * c))
  have hlim_eq : lam * c * 1 * -(-p) * (if delta = 0 then 1 else 0) + a * c =
      if delta = 0 then c * (a + lam * p) else a * c := by split_ifs <;> ring
  rw [hlim_eq] at hsum; refine hsum.congr' ((eventually_ge_atTop 2).mono fun k hk ↦ ?_)
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hk1_pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  dsimp only; rw [sec3A_def, stepSeq_def, tikhSeq_def, tikhSeq_def]
  have hden := (Real.rpow_pos_of_pos hk_pos (2 * r - 1 - p)).ne'
  have hd_ne := (Real.rpow_pos_of_pos hk_pos (2 * r + delta)).ne'
  have hp_ne := (Real.rpow_pos_of_pos hk_pos (-p - 1)).ne'
  rw [rpow_sq hk1_pos.le, mul_left_comm (((k - 1 : ℕ) : ℝ) ^ (2 * r)) lam _,
    ← Real.rpow_add hk1_pos, mul_rpow_ab hk_pos, eq_div_iff hden]
  conv_rhs => simp only [div_eq_mul_inv, ← Real.rpow_neg hk1_pos.le, ← Real.rpow_neg hk_pos.le]
  rw [add_mul, show lam * c * (_ / _) * (_ / _) * (k : ℝ) ^ delta * (k : ℝ) ^ (2 * r - 1 - p) =
      lam * c * ((k - 1 : ℕ) : ℝ) ^ (2 * r + delta) * (((k - 1 : ℕ) : ℝ) ^ (-p) - (k : ℝ) ^ (-p)) *
        ((k : ℝ) ^ delta * (k : ℝ) ^ (2 * r - 1 - p) / ((k : ℝ) ^ (2 * r + delta) *
          (k : ℝ) ^ (-p - 1))) by field_simp [hd_ne, hp_ne],
    ← Real.rpow_add hk_pos, ← Real.rpow_add hk_pos, rpow_div_self_zero hk_pos (by ring), mul_one]
  linear_combination -a * c * rpow_mul_eq hk_pos (by ring : 2 * r - 1 + -p = 2 * r - 1 - p)

/-- Exact asymptotic order and eventual positivity of `sec3A` for the power schedule. -/
theorem sec3A_rpow_isTheta_and_pos {c p lam delta a : ℝ} (hc : 0 < c) (hp : 0 < p)
    (hlam : 0 < lam) (hδ : delta ≤ 0) (ha : 0 < a) (r : ℝ) :
    (sec3A (fun j ↦ a * (j : ℝ) ^ (r - 1)) (fun j ↦ (j : ℝ) ^ r) c p lam delta =Θ[atTop]
        fun k : ℕ ↦ (k : ℝ) ^ (2 * r - 1 - p)) ∧ ∀ᶠ k : ℕ in atTop,
        0 < sec3A (fun j ↦ a * (j : ℝ) ^ (r - 1)) (fun j ↦ (j : ℝ) ^ r) c p lam delta k :=
  have hL : 0 < if delta = 0 then c * (a + lam * p) else a * c := by
    split_ifs <;> [exact mul_pos hc (add_pos ha (mul_pos hlam hp)); exact mul_pos ha hc]
  ⟨isTheta_of_tendsto_div_rpow_pos hL (tendsto_sec3A_rpow_div hδ c p lam r a),
    eventually_pos_of_tendsto_div_rpow_pos hL (tendsto_sec3A_rpow_div hδ c p lam r a)⟩

/-- Normalized limit and eventual positivity of $a_{k-1} b_{k-1} - \alpha_k a_k b_k$. -/
theorem eventually_rpow_ab_diff_pos {q : ℝ} (hq1 : q < 1) {α a : ℝ} (hα : 0 < α) (ha : 0 < a)
    (r : ℝ) : (fun k : ℕ ↦ a * ((k - 1 : ℕ) : ℝ) ^ (r - 1) * ((k - 1 : ℕ) : ℝ) ^ r -
        alphaSeq α q k * (a * (k : ℝ) ^ (r - 1)) * (k : ℝ) ^ r) =Θ[atTop]
        (fun k : ℕ ↦ (k : ℝ) ^ (2 * r - 1 - q)) ∧
      ∀ᶠ k : ℕ in atTop, 0 < a * ((k - 1 : ℕ) : ℝ) ^ (r - 1) * ((k - 1 : ℕ) : ℝ) ^ r -
        alphaSeq α q k * (a * (k : ℝ) ^ (r - 1)) * (k : ℝ) ^ r := by
  have hlim : Tendsto (fun k : ℕ ↦ (a * ((k - 1 : ℕ) : ℝ) ^ (r - 1) * ((k - 1 : ℕ) : ℝ) ^ r -
      alphaSeq α q k * (a * (k : ℝ) ^ (r - 1)) * (k : ℝ) ^ r) / (k : ℝ) ^ (2 * r - 1 - q))
      atTop (𝓝 (a * α)) := by
    have hsum := ((tendsto_pred_diff_mul_rpow_zero (2 * r - 1)
      (by linarith : q - 1 < 0)).const_mul a).add (tendsto_const_nhds (x := a * α))
    rw [mul_zero, zero_add] at hsum; refine hsum.congr' ((eventually_ge_atTop 2).mono fun k hk ↦ ?_)
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
    have hk1_pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    dsimp only; rw [alphaSeq_def]
    have hden := (Real.rpow_pos_of_pos hk_pos (2 * r - 1 - q)).ne'
    have h2_ne := (Real.rpow_pos_of_pos hk_pos (2 * r - 1 - 1)).ne'
    rw [mul_rpow_ab hk1_pos, mul_mul_rpow_ab hk_pos, eq_div_iff hden]
    conv_rhs => simp only [div_eq_mul_inv, ← Real.rpow_neg hk_pos.le]
    rw [add_mul, show a * (_ / _ * (k : ℝ) ^ (q - 1)) * (k : ℝ) ^ (2 * r - 1 - q) =
        a * (((k - 1 : ℕ) : ℝ) ^ (2 * r - 1) - (k : ℝ) ^ (2 * r - 1)) *
          ((k : ℝ) ^ (q - 1) * (k : ℝ) ^ (2 * r - 1 - q) / (k : ℝ) ^ (2 * r - 1 - 1)) by
        field_simp [h2_ne], ← Real.rpow_add hk_pos, rpow_div_self_zero hk_pos (by ring), mul_one]
    linear_combination -a * α * rpow_mul_eq hk_pos (by ring : 2 * r - 1 + -q = 2 * r - 1 - q)
  exact ⟨isTheta_of_tendsto_div_rpow_pos (mul_pos ha hα) hlim,
    eventually_pos_of_tendsto_div_rpow_pos (mul_pos ha hα) hlim⟩

/-- Asymptotic order bound $S_k = \mathcal{O}(k^{\max(2r - 3 - 2q + p, 2r - 3)})$. -/
theorem sec3S_rpow_isBigO {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {f : H → EReal} (hf : VariationalAnalysis.IsProperPotential f)
    (hconv : Convex ℝ {p : H × ℝ | f p.1 ≤ p.2}) (hlsc : LowerSemicontinuous f)
    (hne : {x : H | IsMinOn f Set.univ x}.Nonempty) {q p α c a : ℝ} (hq1 : q < 1)
    (hpq : q < p) (hα : 0 < α) (hc : 0 < c) (hp : 0 < p) (ha : 0 < a) (s r : ℝ) :
    sec3S f (fun j ↦ a * (j : ℝ) ^ (r - 1)) (fun j ↦ (j : ℝ) ^ r) α q c p
        (fun j ↦ s / (j : ℝ) ^ (p - q)) =O[atTop]
      fun k : ℕ ↦ (k : ℝ) ^ (max (2 * r - 3 - 2 * q + p) (2 * r - 3)) := by
  let aSeq : ℕ → ℝ := fun j ↦ a * (j : ℝ) ^ (r - 1)
  let bSeq : ℕ → ℝ := fun j ↦ (j : ℝ) ^ r; let sSeq : ℕ → ℝ := fun j ↦ s / (j : ℝ) ^ (p - q)
  have hs_inv : (fun k : ℕ ↦ 1 + (sSeq (k - 1))⁻¹) =O[atTop] fun k : ℕ ↦ (k : ℝ) ^ (p - q) := by
    have h1 : (fun _ : ℕ ↦ (1 : ℝ)) =O[atTop] fun k : ℕ ↦ (k : ℝ) ^ (p - q) :=
      Asymptotics.isBigO_iff.mpr ⟨1, (eventually_ge_atTop 1).mono fun k hk ↦ by
        rw [norm_one, one_mul, Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg k) _)]
        exact Real.one_le_rpow (Nat.one_le_cast.mpr hk) (sub_pos.mpr hpq).le⟩
    have h2 := ((isBigO_natCast_sub_rpow 1 (p - q)).const_mul_left s⁻¹).congr_left fun k ↦ by
      rw [← div_eq_inv_mul]
    exact (h1.add h2).congr_left fun k ↦ by dsimp only [sSeq]; rw [inv_div]
  have hterm1 : (fun k : ℕ ↦ (1 + (sSeq (k - 1))⁻¹) * (aSeq (k - 1) * bSeq (k - 1) -
      alphaSeq α q k * aSeq k * bSeq k)) =O[atTop]
      fun k : ℕ ↦ (k : ℝ) ^ (2 * r - 1 - 2 * q + p) := by
    refine (hs_inv.mul (eventually_rpow_ab_diff_pos hq1 hα ha r).1.1).trans
      (Asymptotics.isBigO_iff.mpr ⟨1, (eventually_ge_atTop 1).mono fun k hk ↦ ?_⟩)
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
    rw [one_mul, Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hk_pos.le _)
        (Real.rpow_nonneg hk_pos.le _)), Real.norm_of_nonneg (Real.rpow_nonneg hk_pos.le _),
      rpow_mul_eq hk_pos (by ring : (p - q) + (2 * r - 1 - q) = 2 * r - 1 - 2 * q + p)]
  have hterm2 : (fun k : ℕ ↦ aSeq (k - 1) * bSeq (k - 1) / 2) =O[atTop]
      fun k : ℕ ↦ (k : ℝ) ^ (2 * r - 1) := by
    refine ((isBigO_natCast_sub_rpow 1 (2 * r - 1)).const_mul_left (a / 2)).congr'
      ((eventually_ge_atTop 2).mono fun k hk ↦ ?_) EventuallyEq.rfl
    have hk1_pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    dsimp only [aSeq, bSeq]; rw [mul_assoc a, rpow_mul_eq hk1_pos (by ring : r - 1 + r = 2 * r - 1)]
    ring
  have hcoeff := (hterm1.trans (isBigO_natCast_rpow_of_le (le_max_left _ _))).add
    (hterm2.trans (isBigO_natCast_rpow_of_le (le_max_right _ _)))
  have hox_sq : (fun k : ℕ ↦ ‖tikhonovMin f (tikhSeq c p k) -
      tikhonovMin f (tikhSeq c p (k - 1))‖ ^ 2) =O[atTop] fun k : ℕ ↦ (k : ℝ) ^ (-2 : ℝ) := by
    refine ((tikhonovMin_tikhSeq_sub_pred_isBigO hf hconv hlsc hc hp hne).norm_left.pow 2).congr'
      EventuallyEq.rfl ((eventually_ge_atTop 1).mono fun k hk ↦ by
        have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk; dsimp only [Pi.pow_apply]
        rw [inv_pow, ← Real.rpow_natCast (k : ℝ) 2, Nat.cast_ofNat, ← Real.rpow_neg hk_pos.le])
  refine ((hcoeff.mul hox_sq).trans (Asymptotics.isBigO_iff.mpr ⟨1, (eventually_ge_atTop 1).mono
    fun k hk ↦ ?_⟩)).congr_left fun k ↦ (sec3S_def f aSeq bSeq α q c p sSeq k).symm
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  rw [one_mul, Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hk_pos.le _)
      (Real.rpow_nonneg hk_pos.le _)), Real.norm_of_nonneg (Real.rpow_nonneg hk_pos.le _),
    ← Real.rpow_add hk_pos, ← max_add_add_right,
    show 2 * r - 1 - 2 * q + p + -2 = 2 * r - 3 - 2 * q + p by ring,
    show 2 * r - 1 + -2 = 2 * r - 3 by ring]

/-- Summability of $S_k$ whenever $p < q + 1$ or $r < (q + 1) / 2$ (with $1 < p \le q + 1$). -/
theorem summable_sec3S_rpow {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {f : H → EReal} (hf : VariationalAnalysis.IsProperPotential f)
    (hconv : Convex ℝ {p : H × ℝ | f p.1 ≤ p.2}) (hlsc : LowerSemicontinuous f)
    (hne : {x : H | IsMinOn f Set.univ x}.Nonempty) {q p α c r a : ℝ} (hq1 : q < 1)
    (hp1 : 1 < p) (hpq : p ≤ q + 1) (hr1 : r ≤ (q + 1) / 2)
    (hcase : p < q + 1 ∨ r < (q + 1) / 2) (hα : 0 < α) (hc : 0 < c) (ha : 0 < a) (s : ℝ) :
    Summable (sec3S f (fun j ↦ a * (j : ℝ) ^ (r - 1)) (fun j ↦ (j : ℝ) ^ r) α q c p
      (fun j ↦ s / (j : ℝ) ^ (p - q))) := by
  have hmax : max (2 * r - 3 - 2 * q + p) (2 * r - 3) < -1 := by
    refine max_lt ?_ (by linarith); rcases hcase with hlt | hlt <;> linarith
  exact summable_of_isBigO_natCast_rpow
    (sec3S_rpow_isBigO hf hconv hlsc hne hq1 (by linarith) hα hc (by linarith) ha s r) hmax

/-- Critical-case bound $S_k = \mathcal{O}(k^{-1})$ when $p = q + 1$ and $r = (q + 1) / 2$. -/
theorem sec3S_rpow_crit_isBigO {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {f : H → EReal} (hf : VariationalAnalysis.IsProperPotential f)
    (hconv : Convex ℝ {p : H × ℝ | f p.1 ≤ p.2}) (hlsc : LowerSemicontinuous f)
    (hne : {x : H | IsMinOn f Set.univ x}.Nonempty) {q p α c r a : ℝ} (hq0 : 0 < q)
    (hq1 : q < 1) (hp_crit : p = q + 1) (hr_crit : r = (q + 1) / 2) (hα : 0 < α) (hc : 0 < c)
    (ha : 0 < a) (s : ℝ) : sec3S f (fun j ↦ a * (j : ℝ) ^ (r - 1)) (fun j ↦ (j : ℝ) ^ r)
      α q c p (fun j ↦ s / (j : ℝ) ^ (p - q)) =O[atTop] fun k : ℕ ↦ (k : ℝ)⁻¹ := by
  have hbd := @sec3S_rpow_isBigO H _ _ _ f hf hconv hlsc hne q p α c a hq1 (by linarith)
    hα hc (by linarith) ha s r
  rw [show max (2 * r - 3 - 2 * q + p) (2 * r - 3) = -1 by
    rw [hp_crit, hr_crit, show 2 * ((q + 1) / 2) - 3 - 2 * q + (q + 1) = -1 by ring]
    exact max_eq_left (by linarith)] at hbd
  exact hbd.trans (Asymptotics.isBigO_iff.mpr ⟨1, (eventually_ge_atTop 1).mono fun k _ ↦ by
    rw [one_mul, Real.rpow_neg (Nat.cast_nonneg k), Real.rpow_one]⟩)

/-- Eventual nonnegativity of $S_k$ for the power schedule. -/
theorem eventually_sec3S_rpow_nonneg {H : Type*} [NormedAddCommGroup H]
    (f : H → EReal) {q : ℝ} (hq1 : q < 1) {α a s : ℝ} (hα : 0 < α) (ha : 0 < a) (hs : 0 < s)
    (p c r : ℝ) : ∀ᶠ k : ℕ in atTop, 0 ≤ sec3S f (fun j ↦ a * (j : ℝ) ^ (r - 1))
      (fun j ↦ (j : ℝ) ^ r) α q c p (fun j ↦ s / (j : ℝ) ^ (p - q)) k := by
  filter_upwards [eventually_ge_atTop 2, (eventually_rpow_ab_diff_pos hq1 hα ha r).2]
    with k hk hab_pos
  rw [sec3S_def]
  have hk1_pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hs_pos : 0 < s / ((k - 1 : ℕ) : ℝ) ^ (p - q) := div_pos hs (Real.rpow_pos_of_pos hk1_pos _)
  exact mul_nonneg (add_nonneg (mul_nonneg (by positivity) hab_pos.le) (by positivity))
    (sq_nonneg _)

/-- Summed Lyapunov energy inequality for arbitrary starting index $K_1 \ge K_0$, together with
strict positivity of all Lyapunov energy and dissipation coefficients on $[K_1, \infty)$. -/
theorem sec3Energy_rpow_sum_le_from {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {f : H → EReal} (hf : VariationalAnalysis.IsProperPotential f)
    (hconv : Convex ℝ {q : H × ℝ | f q.1 ≤ q.2}) (hlsc : LowerSemicontinuous f)
    (hne : {x : H | IsMinOn f Set.univ x}.Nonempty) {α q c p lam delta r a s : ℝ} (hq0 : 0 < q)
    (hq1 : q < 1) (hp1 : 1 < p) (hpq : p ≤ q + 1) (hα : 0 < α) (hc : 0 < c) (hlam : 0 < lam)
    (hδ : delta ≤ 0) (hδ0 : delta = 0 → lam < 1) (hr1 : r ≤ (q + 1) / 2) (ha : 1 + q < a)
    (hs0 : 0 < s) (hs_lt : s < c / α) (x u : ℕ → H)
    (hu_mem : ∀ k ≥ 2, u k ∈ TauCeti.subdifferential (innerₗ H) f (x k))
    (hsdi : ∀ k ≥ 2, x k = alphaSeq α q (k - 1) • (x (k - 1) - x (k - 2)) -
      stepSeq lam delta (k - 1) • u k + (1 - tikhSeq c p (k - 1)) • x (k - 1)) :
    ∃ K₀ ≥ 3, ∀ K₁ ≥ K₀, (∀ k ≥ K₁, 0 < sec3Mu (fun j ↦ (j : ℝ) ^ r) lam delta (k - 1) ∧
        0 < sec3Nu (fun j ↦ a * (j : ℝ) ^ (r - 1)) (fun j ↦ (j : ℝ) ^ r) α q c p (k - 1) ∧
        0 < sec3Sigma (fun j ↦ (j : ℝ) ^ r) (fun j ↦ a * (j : ℝ) ^ (r - 1)) α q c p lam delta
          (k - 1) ∧ 0 < sec3Xi (fun j ↦ (j : ℝ) ^ r) lam delta k ∧ 0 < sec3M (fun j ↦ a *
          (j : ℝ) ^ (r - 1)) (fun j ↦ (j : ℝ) ^ r) lam delta k ∧ 0 < sec3N (fun j ↦ a *
          (j : ℝ) ^ (r - 1)) (fun j ↦ (j : ℝ) ^ r) α q c p (fun j ↦ s / (j : ℝ) ^ (p - q)) k ∧
        0 < sec3Eta (fun j ↦ a * (j : ℝ) ^ (r - 1)) (fun j ↦ (j : ℝ) ^ r) α q c p k ∧
        0 < sec3T (fun j ↦ a * (j : ℝ) ^ (r - 1)) (fun j ↦ (j : ℝ) ^ r) α q c p lam delta k ∧
        0 ≤ sec3S f (fun j ↦ a * (j : ℝ) ^ (r - 1)) (fun j ↦ (j : ℝ) ^ r) α q c p
          (fun j ↦ s / (j : ℝ) ^ (p - q)) k) ∧
      ∃ C₂ C₃ : ℝ, 0 < C₂ ∧ 0 < C₃ ∧ ∀ n ≥ K₁, sec3Energy f (fun k ↦ a * (k : ℝ) ^ (r - 1))
          (fun k ↦ (k : ℝ) ^ r) α q c p lam delta x u (n + 1) + ∑ k ∈ Finset.Icc K₁ n,
            (sec3Xi (fun k ↦ (k : ℝ) ^ r) lam delta k * ‖u k‖ ^ 2 + sec3M (fun k ↦ a *
              (k : ℝ) ^ (r - 1)) (fun k ↦ (k : ℝ) ^ r) lam delta k * ((tikhonovFunc f
                (tikhSeq c p (k - 1)) (x (k - 1))).toReal - (tikhonovFunc f (tikhSeq c p (k - 1))
                (tikhonovMin f (tikhSeq c p (k - 1)))).toReal) + sec3N (fun k ↦ a * (k : ℝ) ^
              (r - 1)) (fun k ↦ (k : ℝ) ^ r) α q c p (fun k ↦ s / (k : ℝ) ^ (p - q)) k *
              ‖x (k - 1) - tikhonovMin f (tikhSeq c p (k - 1))‖ ^ 2 + sec3Eta (fun k ↦ a *
              (k : ℝ) ^ (r - 1)) (fun k ↦ (k : ℝ) ^ r) α q c p k * ‖x k - x (k - 1)‖ ^ 2 +
              sec3T (fun k ↦ a * (k : ℝ) ^ (r - 1)) (fun k ↦ (k : ℝ) ^ r) α q c p lam delta k *
                ‖x (k - 1)‖ ^ 2) ≤
        C₂ * (∑ k ∈ Finset.Icc K₁ n, (k : ℝ) ^ (2 * r - 1 - p)) + ∑ k ∈ Finset.Icc K₁ n,
          sec3S f (fun k ↦ a * (k : ℝ) ^ (r - 1)) (fun k ↦ (k : ℝ) ^ r) α q c p
            (fun k ↦ s / (k : ℝ) ^ (p - q)) k + C₃ := by
  obtain ⟨xStar, hxStar⟩ := hne
  let aSeq : ℕ → ℝ := fun k ↦ a * (k : ℝ) ^ (r - 1)
  let bSeq : ℕ → ℝ := fun k ↦ (k : ℝ) ^ r; let sSeq : ℕ → ℝ := fun k ↦ s / (k : ℝ) ^ (p - q)
  have ⟨ha_pos, hp_pos⟩ : 0 < a ∧ 0 < p := ⟨by linarith, by linarith⟩
  obtain ⟨hA_theta, hA_pos⟩ := sec3A_rpow_isTheta_and_pos hc hp_pos hlam hδ ha_pos r
  obtain ⟨C_A, hC_A_pos, hA_bd⟩ := hA_theta.1.exists_pos
  have hev_a : ∀ᶠ k : ℕ in atTop, a ≤ ((k - 1 : ℕ) : ℝ) :=
    let ⟨M, hM⟩ := exists_nat_ge a
    (eventually_ge_atTop (M + 1)).mono fun k hk ↦ hM.trans (Nat.cast_le.mpr (by omega))
  have hnu := (tendsto_sub_atTop_nat 1).eventually (sec3Nu_rpow_isTheta_and_pos hq1 hp1 hα ha_pos
    c r).2
  have hsig := (tendsto_sub_atTop_nat 1).eventually (sec3Sigma_rpow_isTheta_and_pos hq0 hp_pos hc hδ
    hδ0 α r a).2
  have hev_all := (eventually_ge_atTop 3).and (hev_a.and
    ((eventually_rpow_ab_diff_pos hq1 hα ha_pos r).2.and (hA_pos.and (hA_bd.bound.and (hnu.and
      (hsig.and ((sec3M_rpow_isTheta_and_pos hlam hδ hr1 ha).2.and ((sec3N_rpow_isTheta_and_pos
        hq1 hpq hα hr1 ha_pos hs_lt).2.and ((sec3Eta_rpow_isTheta_and_pos hq0 hq1 hp1 hα c r
        a).2.and ((sec3T_rpow_isTheta_and_pos hq0 hp1 hc hδ hδ0 hr1 ha α).2.and
      (eventually_sec3S_rpow_nonneg f hq1 hα ha_pos hs0 p c r)))))))))))
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp hev_all
  refine ⟨max K₀ 3, le_max_right K₀ 3, fun K₁ hK₁ ↦ ?_⟩
  have hK₀_le : ∀ k ≥ K₁, k ≥ K₀ := fun k hk ↦ (le_max_left K₀ 3 |>.trans hK₁).trans hk
  refine ⟨fun k hk ↦ ?_, ?_⟩
  · have hp := hK₀ k (hK₀_le k hk)
    exact ⟨sec3Mu_rpow_pos hlam delta r (by omega), hp.2.2.2.2.2.1, hp.2.2.2.2.2.2.1,
      (sec3Xi_rpow_isTheta_and_pos hlam delta r).2 k (by omega), hp.2.2.2.2.2.2.2.1,
      hp.2.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.2.2.1,
      hp.2.2.2.2.2.2.2.2.2.2.2⟩
  set C₂ : ℝ := C_A * ‖xStar‖ ^ 2 + 1; have hK₁_p := hK₀ K₁ (hK₀_le K₁ le_rfl)
  have hf_K₁_prev := TauCeti.ne_top_of_mem_subdifferential (innerₗ H)
    (hu_mem (K₁ - 1) (by have := hK₁_p.1; omega))
  have hE_K₁_nn := sec3Energy_nonneg hf hconv hlsc aSeq bSeq α q hc p lam delta x u
    (by have := hK₁_p.1; omega) hf_K₁_prev (sec3Mu_rpow_pos hlam delta r
      (by have := hK₁_p.1; omega)).le hK₁_p.2.2.2.2.2.1.le hK₁_p.2.2.2.2.2.2.1.le
  set C₃ : ℝ := sec3Energy f aSeq bSeq α q c p lam delta x u K₁ + 1
  refine ⟨C₂, C₃, by positivity, by linarith, fun n hn ↦ ?_⟩
  have hstep : ∀ k ≥ K₁, sec3Energy f aSeq bSeq α q c p lam delta x u (k + 1) - sec3Energy f aSeq
        bSeq α q c p lam delta x u k + (sec3Xi bSeq lam delta k * ‖u k‖ ^ 2 + sec3M aSeq bSeq lam
          delta k * ((tikhonovFunc f (tikhSeq c p (k - 1)) (x (k - 1))).toReal - (tikhonovFunc f
            (tikhSeq c p (k - 1)) (tikhonovMin f (tikhSeq c p (k - 1)))).toReal) + sec3N aSeq bSeq
            α q c p sSeq k * ‖x (k - 1) - tikhonovMin f (tikhSeq c p (k - 1))‖ ^ 2 + sec3Eta aSeq
            bSeq α q c p k * ‖x k - x (k - 1)‖ ^ 2 + sec3T aSeq bSeq α q c p lam delta k *
            ‖x (k - 1)‖ ^ 2) ≤ C₂ * (k : ℝ) ^ (2 * r - 1 - p) +
          sec3S f aSeq bSeq α q c p sSeq k := fun k hk ↦ by
    have hprop := hK₀ k (hK₀_le k hk); have hk3 : 3 ≤ k := hprop.1
    have hk1_pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hmu_diff : 0 ≤ (2 * (bSeq (k - 1)) ^ 2 - 2 * aSeq (k - 1) * bSeq (k - 1)) *
        stepSeq lam delta (k - 1) := by
      have hfac : 2 * (bSeq (k - 1)) ^ 2 - 2 * aSeq (k - 1) * bSeq (k - 1) = 2 * ((k - 1 : ℕ) : ℝ)
          ^ (2 * r - 1) * (((k - 1 : ℕ) : ℝ) - a) := by
        dsimp only [aSeq, bSeq]; rw [rpow_sq hk1_pos.le, mul_assoc (2 : ℝ) (a * _) _,
          mul_rpow_ab hk1_pos, show ((k - 1 : ℕ) : ℝ) ^ (2 * r) = ((k - 1 : ℕ) : ℝ) ^ (2 * r - 1) *
            ((k - 1 : ℕ) : ℝ) by rw [← rpow_mul_eq hk1_pos (by ring : (2 * r - 1) + 1 = 2 * r),
              Real.rpow_one]]; ring
      rw [hfac]; exact mul_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr hprop.2.1))
        (stepSeq_pos hlam delta (by omega)).le
    have hab_step : 0 ≤ aSeq (k - 1) * bSeq (k - 1) * stepSeq lam delta (k - 1) := by
      dsimp only [aSeq, bSeq]; exact mul_nonneg (mul_nonneg (mul_nonneg ha_pos.le
        (Real.rpow_nonneg hk1_pos.le _)) (Real.rpow_nonneg hk1_pos.le _))
        (stepSeq_pos hlam delta (by omega)).le
    have hsdi_k := hsdi (k + 1) (by omega)
    rw [Nat.add_one_sub_one, show k + 1 - 2 = k - 1 by omega] at hsdi_k
    have hmaster := sec3Energy_step_le hf hconv hlsc aSeq bSeq sSeq α q hc p hlam delta x u hk3
      (TauCeti.ne_top_of_mem_subdifferential (innerₗ H) (hu_mem (k - 1) (by omega)))
      (hu_mem k (by omega)) hsdi_k hmu_diff hab_step
      (div_pos hs0 (Real.rpow_pos_of_pos hk1_pos _)) hprop.2.2.1.le
    have hox_norm : ‖tikhonovMin f (tikhSeq c p k)‖ ^ 2 ≤ ‖xStar‖ ^ 2 := by
      nlinarith [norm_tikhonovMin_tikhSeq_le_of_isMinOn hf hconv hlsc hc p (k := k) (by omega)
        hxStar, norm_nonneg (tikhonovMin f (tikhSeq c p k)), norm_nonneg xStar]
    have hA_le : sec3A aSeq bSeq c p lam delta k ≤ C_A * (k : ℝ) ^ (2 * r - 1 - p) := by
      have hbd := hprop.2.2.2.2.1; rwa [Real.norm_of_nonneg hprop.2.2.2.1.le,
        Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg k) _)] at hbd
    have hA_term : sec3A aSeq bSeq c p lam delta k * ‖tikhonovMin f (tikhSeq c p k)‖ ^ 2 ≤
        C₂ * (k : ℝ) ^ (2 * r - 1 - p) :=
      (mul_le_mul hA_le hox_norm (sq_nonneg _)
        (mul_nonneg hC_A_pos.le (Real.rpow_nonneg (Nat.cast_nonneg k) _))).trans (by
          dsimp only [C₂]; linarith [Real.rpow_nonneg (Nat.cast_nonneg k) (2 * r - 1 - p)])
    have hdrop : 0 ≤ aSeq (k - 1) * bSeq (k - 1) * stepSeq lam delta (k - 1) *
        tikhSeq c p (k - 1) * ‖tikhonovMin f (tikhSeq c p (k - 1))‖ ^ 2 :=
      mul_nonneg (mul_nonneg hab_step (tikhSeq_pos hc p (by omega)).le) (sq_nonneg _)
    linarith [hmaster, hA_term, hdrop]
  have hsum_le := Finset.sum_le_sum fun k (hk : k ∈ Finset.Icc K₁ n) ↦
    hstep k (Finset.mem_Icc.mp hk).1
  have htel : ∀ m ≥ K₁, ∑ k ∈ Finset.Icc K₁ m, (sec3Energy f aSeq bSeq α q c p lam delta x u
      (k + 1) - sec3Energy f aSeq bSeq α q c p lam delta x u k) = sec3Energy f aSeq bSeq α q c p
      lam delta x u (m + 1) - sec3Energy f aSeq bSeq α q c p lam delta x u K₁ :=
    Nat.le_induction (by simp) fun m _ ih ↦ by
      have hIcc : Finset.Icc K₁ (m + 1) = insert (m + 1) (Finset.Icc K₁ m) := by
        ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp), ih]; ring
  rw [Finset.sum_add_distrib, htel n hn] at hsum_le
  conv_rhs at hsum_le => rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  linarith

/-- Summed Lyapunov energy inequality under the power schedule. -/
theorem sec3Energy_rpow_sum_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {f : H → EReal} (hf : VariationalAnalysis.IsProperPotential f)
    (hconv : Convex ℝ {q : H × ℝ | f q.1 ≤ q.2}) (hlsc : LowerSemicontinuous f)
    (hne : {x : H | IsMinOn f Set.univ x}.Nonempty) {α q c p lam delta r a s : ℝ} (hq0 : 0 < q)
    (hq1 : q < 1) (hp1 : 1 < p) (hpq : p ≤ q + 1) (hα : 0 < α) (hc : 0 < c) (hlam : 0 < lam)
    (hδ : delta ≤ 0) (hδ0 : delta = 0 → lam < 1) (hr1 : r ≤ (q + 1) / 2) (ha : 1 + q < a)
    (hs0 : 0 < s) (hs_lt : s < c / α) (x u : ℕ → H)
    (hu_mem : ∀ k ≥ 2, u k ∈ TauCeti.subdifferential (innerₗ H) f (x k))
    (hsdi : ∀ k ≥ 2, x k = alphaSeq α q (k - 1) • (x (k - 1) - x (k - 2)) -
      stepSeq lam delta (k - 1) • u k + (1 - tikhSeq c p (k - 1)) • x (k - 1)) :
    ∃ K₁ ≥ 3, ∃ C₂ C₃ : ℝ, 0 < C₂ ∧ 0 < C₃ ∧ ∀ n ≥ K₁, sec3Energy f (fun k ↦ a * (k : ℝ) ^ (r - 1))
        (fun k ↦ (k : ℝ) ^ r) α q c p lam delta x u (n + 1) + ∑ k ∈ Finset.Icc K₁ n,
          (sec3Xi (fun k ↦ (k : ℝ) ^ r) lam delta k * ‖u k‖ ^ 2 + sec3M (fun k ↦ a * (k : ℝ) ^
            (r - 1)) (fun k ↦ (k : ℝ) ^ r) lam delta k * ((tikhonovFunc f (tikhSeq c p (k - 1))
              (x (k - 1))).toReal - (tikhonovFunc f (tikhSeq c p (k - 1)) (tikhonovMin f
              (tikhSeq c p (k - 1)))).toReal) + sec3N (fun k ↦ a * (k : ℝ) ^ (r - 1))
              (fun k ↦ (k : ℝ) ^ r) α q c p (fun k ↦ s / (k : ℝ) ^ (p - q)) k * ‖x (k - 1) -
              tikhonovMin f (tikhSeq c p (k - 1))‖ ^ 2 + sec3Eta (fun k ↦ a * (k : ℝ) ^ (r - 1))
              (fun k ↦ (k : ℝ) ^ r) α q c p k * ‖x k - x (k - 1)‖ ^ 2 + sec3T (fun k ↦ a *
              (k : ℝ) ^ (r - 1)) (fun k ↦ (k : ℝ) ^ r) α q c p lam delta k * ‖x (k - 1)‖ ^ 2) ≤
      C₂ * (∑ k ∈ Finset.Icc K₁ n, (k : ℝ) ^ (2 * r - 1 - p)) + ∑ k ∈ Finset.Icc K₁ n,
        sec3S f (fun k ↦ a * (k : ℝ) ^ (r - 1)) (fun k ↦ (k : ℝ) ^ r) α q c p
          (fun k ↦ s / (k : ℝ) ^ (p - q)) k + C₃ :=
  let ⟨K₀, hK₀, h⟩ := sec3Energy_rpow_sum_le_from hf hconv hlsc hne hq0 hq1 hp1 hpq hα hc hlam
    hδ hδ0 hr1 ha hs0 hs_lt x u hu_mem hsdi
  ⟨K₀, hK₀, (h K₀ le_rfl).2⟩

end PowerScheduleAsymptotics
end Papers.arxiv_2302_02115
end
