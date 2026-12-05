module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ambre Chabert, "Weakly turbulent solution
   to Schr\"odinger equation on the two-dimensional torus with real potential decaying at
   infinity", arXiv:2305.15939 (v2), https://arxiv.org/abs/2305.15939 (DOI:
   https://doi.org/10.2140/apde.2025.18.2061). Original paper copyright (c) 2023-2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Calculus.HyperbolicTransition
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2305_15939.ResonantLattice

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Smooth Plateau Bumps, Super-Exponential Weights, and Potential Amplitudes

This module formalizes the smooth cutoff bumps, super-exponential potential weights, hold
durations, stage timestamps, and potential bump profiles $r_k(t)$ from Sections 3.2–3.4, 4.2, 4.4,
and 5.3 of `main.tex`. Building on the orthogonal lattice mode
family `(resM, resL)` from `ResonantLattice`, we construct:

1. Unit-ramp $C^\infty$ plateau bumps `bumpUnit` built from `Real.smoothTransition` with exact
   integral $\alpha = \frac{1}{2}$ on $[0, 1]$, uniform $a, b$-independent iterated-derivative
   bounds, and $L^1$ derivative bound $\le 2 |\mathrm{amp}|$.
2. Super-exponentially decaying weights `betaSeq k = |l_k|^{-|l_k|}` with geometric ratio and
   exponentially weighted tail-sum bounds (`exists_tsum_betaSeq_mul_exp_le`).
3. Plateau hold durations `holdTime k`, stage timestamps `stageTime n` ($T_n$), intra-stage
   checkpoints `midTime1 n` and `midTime2 n`, stage index `stageIdx t`, and smooth potential
   amplitudes `potR k` ($r_k$) with exact substep integrals, uniform stage-integral bound,
   pointwise derivative bounds, and $L^1$ derivative bounds.

## Main declarations

* Smooth bumps: `Papers.arxiv_2305_15939.integral_smoothTransition_unit`,
  `Papers.arxiv_2305_15939.bumpUnit`, `Papers.arxiv_2305_15939.integral_bumpUnit`,
  `Papers.arxiv_2305_15939.bumpDerivConst`,
  `Papers.arxiv_2305_15939.abs_iteratedDeriv_bumpUnit_le`,
  `Papers.arxiv_2305_15939.integral_abs_deriv_bumpUnit_le`.
* Weights & schedule: `Papers.arxiv_2305_15939.betaSeq`,
  `Papers.arxiv_2305_15939.betaSeq_succ_le`,
  `Papers.arxiv_2305_15939.exists_tsum_betaSeq_mul_exp_le`,
  `Papers.arxiv_2305_15939.holdTime`, `Papers.arxiv_2305_15939.stageTime`,
  `Papers.arxiv_2305_15939.midTime1`, `Papers.arxiv_2305_15939.midTime2`,
  `Papers.arxiv_2305_15939.stageIdx`,
  `Papers.arxiv_2305_15939.stageTime_le_two_mul_inv_betaSeq`.
* Potential amplitudes: `Papers.arxiv_2305_15939.potR`,
  `Papers.arxiv_2305_15939.integral_potR_add_succ_stage`,
  `Papers.arxiv_2305_15939.abs_iteratedDeriv_potR_le`,
  `Papers.arxiv_2305_15939.potR_le`,
  `Papers.arxiv_2305_15939.integral_abs_deriv_potR_le`.

## Source correspondence

* `main.tex`:
  * Sec. 3.2–3.3 smooth ramp $\phi$, hold durations $t_n$, stage times $T_n$, and potential
    amplitudes $r_k(t)$ (ll. 560–757).
  * Sec. 3.4 super-exponential weights $\beta_k = |l_k|^{-|l_k|}$ (ll. 763–777).
  * Sec. 4.2 $r_k'$ $L^1$ bound (l. 865), Sec. 4.4 exponential tail sum (l. 932), and Sec. 5.3
    stage bound $T_n \le 2 \beta_n^{-1}$ (l. 989).

## Formalization Notes

* **Erratum 2 (`main.tex`, ll. 637, 678)**: l. 637 writes $k \neq 1$ for $k \neq 0$, and l. 678
  prints $\frac{7\pi}{8\sqrt{2}\alpha} \beta_n \phi(t)$ instead of
  $\frac{7\pi}{4\sqrt{2}\alpha} \beta_n \phi(t - T_n)$; `potR_succ_def` uses the corrected
  amplitude $\frac{7\pi}{2\sqrt{2}} \beta_{n+1}$ (for $\alpha = \frac{1}{2}$).
* **Erratum 4 (`main.tex`, ll. 920–923)**: $T_{k+1} - T_k \sim \frac{1}{2}\beta_{k+1}^{-1}$ rather
  than $O(\beta_k^{-1})$; instead, $\int_{T_k}^{T_{k+1}} (r_k(s) + r_{k+1}(s))\,ds \le
  \frac{13\pi}{4\sqrt{2}}$ is bounded uniformly in $k$ (`integral_potR_add_succ_stage`).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2305_15939

open Filter MeasureTheory Set Topology
open scoped ContDiff Nat

/-! ### 1. Unit-Ramp Smooth Bumps (`bumpUnit`) -/

/-- The unit ramp `Real.smoothTransition` has integral `1 / 2` over `[0, 1]`. -/
theorem integral_smoothTransition_unit :
    ∫ t in (0 : ℝ)..1, Real.smoothTransition t = 1 / 2 := by
  have hflip : (∫ t in (0 : ℝ)..1, Real.smoothTransition (1 - t)) =
      ∫ t in (0 : ℝ)..1, Real.smoothTransition t := by
    simp [intervalIntegral.integral_comp_sub_left Real.smoothTransition (1 : ℝ)]
  have hsymm : (∫ t in (0 : ℝ)..1, Real.smoothTransition (1 - t)) =
      1 - ∫ t in (0 : ℝ)..1, Real.smoothTransition t := by
    simp_rw [Real.smoothTransition_symm]
    rw [intervalIntegral.integral_sub intervalIntegrable_const
      (Real.smoothTransition.continuous.intervalIntegrable 0 1)]
    simp
  linarith

/-- Smooth plateau bump on `[a, b]` with unit-width transition ramps on `[a, a + 1]` and
`[b - 1, b]` and plateau height `amp` on `[a + 1, b - 1]` when `2 ≤ b - a`. -/
def bumpUnit (a b amp t : ℝ) : ℝ :=
  amp * (Real.smoothTransition (t - a) - Real.smoothTransition (t - b + 1))

/-- Definitional expansion of `bumpUnit`. -/
theorem bumpUnit_def (a b amp t : ℝ) :
    bumpUnit a b amp t =
      amp * (Real.smoothTransition (t - a) - Real.smoothTransition (t - b + 1)) := rfl

/-- `bumpUnit a b amp` is $C^n$ on `ℝ` for every `n : ℕ∞`. -/
@[fun_prop]
theorem contDiff_bumpUnit (a b amp : ℝ) {n : ℕ∞} :
    ContDiff ℝ n (bumpUnit a b amp) :=
  contDiff_const.mul ((Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)).sub
    (Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).add contDiff_const)))

/-- `bumpUnit a b amp` is continuous on `ℝ`. -/
@[fun_prop]
theorem continuous_bumpUnit (a b amp : ℝ) : Continuous (bumpUnit a b amp) :=
  (contDiff_bumpUnit a b amp (n := 0)).continuous

/-- Left exterior vanishing: when `2 ≤ b - a` and `t ≤ a`, `bumpUnit a b amp t = 0`. -/
theorem bumpUnit_eq_zero_of_le {a b amp t : ℝ} (hab : 2 ≤ b - a) (ht : t ≤ a) :
    bumpUnit a b amp t = 0 := by
  rw [bumpUnit_def, Real.smoothTransition.zero_of_nonpos (by linarith),
    Real.smoothTransition.zero_of_nonpos (by linarith), sub_self, mul_zero]

/-- Right exterior vanishing: when `2 ≤ b - a` and `b ≤ t`, `bumpUnit a b amp t = 0`. -/
theorem bumpUnit_eq_zero_of_ge {a b amp t : ℝ} (hab : 2 ≤ b - a) (ht : b ≤ t) :
    bumpUnit a b amp t = 0 := by
  rw [bumpUnit_def, Real.smoothTransition.one_of_one_le (by linarith),
    Real.smoothTransition.one_of_one_le (by linarith), sub_self, mul_zero]

/-- Left ramp formula: when `2 ≤ b - a` and `t ≤ a + 1`,
`bumpUnit a b amp t = amp * Real.smoothTransition (t - a)`. -/
theorem bumpUnit_eq_left_ramp {a b amp t : ℝ} (hab : 2 ≤ b - a) (ht : t ≤ a + 1) :
    bumpUnit a b amp t = amp * Real.smoothTransition (t - a) := by
  have h0 : Real.smoothTransition (t - b + 1) = 0 :=
    Real.smoothTransition.zero_of_nonpos (by linarith)
  rw [bumpUnit_def, h0, sub_zero]

/-- Flat plateau formula: when `a + 1 ≤ t` and `t ≤ b - 1`, `bumpUnit a b amp t = amp`. -/
theorem bumpUnit_eq_plateau {a b amp t : ℝ} (ht1 : a + 1 ≤ t) (ht2 : t ≤ b - 1) :
    bumpUnit a b amp t = amp := by
  have h1 : Real.smoothTransition (t - a) = 1 := Real.smoothTransition.one_of_one_le (by linarith)
  have h0 : Real.smoothTransition (t - b + 1) = 0 :=
    Real.smoothTransition.zero_of_nonpos (by linarith)
  rw [bumpUnit_def, h1, h0, sub_zero, mul_one]

/-- Right ramp formula: when `2 ≤ b - a` and `b - 1 ≤ t`,
`bumpUnit a b amp t = amp * Real.smoothTransition (b - t)`. -/
theorem bumpUnit_eq_right_ramp {a b amp t : ℝ} (hab : 2 ≤ b - a) (ht : b - 1 ≤ t) :
    bumpUnit a b amp t = amp * Real.smoothTransition (b - t) := by
  have h1 : Real.smoothTransition (t - a) = 1 := Real.smoothTransition.one_of_one_le (by linarith)
  rw [bumpUnit_def, h1, show t - b + 1 = 1 - (b - t) by ring, Real.smoothTransition_symm,
    sub_sub_cancel]

/-- Identification of `bumpUnit` with `Real.smoothPlateauCutoff` when `2 ≤ b - a`. -/
theorem bumpUnit_eq_smoothPlateauCutoff {a b amp : ℝ} (hab : 2 ≤ b - a) (t : ℝ) :
    bumpUnit a b amp t =
      amp * Real.smoothPlateauCutoff ((b - a) / 2 - 1) 1 (t - (a + b) / 2) := by
  by_cases ht : t ≤ (a + b) / 2
  · have h0 : Real.smoothTransition (t - b + 1) = 0 :=
      Real.smoothTransition.zero_of_nonpos (by linarith)
    rw [bumpUnit_def, h0, sub_zero, Real.smoothPlateauCutoff_eq_left zero_lt_one (by linarith)]
    congr 2; ring
  · have h1 : Real.smoothTransition (t - a) = 1 :=
      Real.smoothTransition.one_of_one_le (by linarith)
    rw [bumpUnit_def, h1, show t - b + 1 = 1 - (b - t) by ring, Real.smoothTransition_symm,
      sub_sub_cancel, Real.smoothPlateauCutoff_eq_right zero_lt_one (by linarith)]
    congr 2; ring

/-- Nonnegativity of `bumpUnit` when `2 ≤ b - a` and `0 ≤ amp`. -/
theorem bumpUnit_nonneg {a b amp : ℝ} (hab : 2 ≤ b - a) (hamp : 0 ≤ amp) (t : ℝ) :
    0 ≤ bumpUnit a b amp t := by
  rw [bumpUnit_eq_smoothPlateauCutoff hab]
  exact mul_nonneg hamp (Real.smoothPlateauCutoff_nonneg _ _ _)

/-- Upper bound `bumpUnit a b amp t ≤ amp` when `2 ≤ b - a` and `0 ≤ amp`. -/
theorem bumpUnit_le {a b amp : ℝ} (hab : 2 ≤ b - a) (hamp : 0 ≤ amp) (t : ℝ) :
    bumpUnit a b amp t ≤ amp := by
  rw [bumpUnit_eq_smoothPlateauCutoff hab]
  simpa using mul_le_mul_of_nonneg_left (Real.smoothPlateauCutoff_le_one _ _ _) hamp

/-- Absolute value bound `|bumpUnit a b amp t| ≤ |amp|` for all `a, b, amp, t : ℝ`. -/
theorem abs_bumpUnit_le (a b amp t : ℝ) : |bumpUnit a b amp t| ≤ |amp| := by
  rw [bumpUnit_def, abs_mul]
  have h1 := Real.smoothTransition.nonneg (t - a)
  have h2 := Real.smoothTransition.le_one (t - a)
  have h3 := Real.smoothTransition.nonneg (t - b + 1)
  have h4 := Real.smoothTransition.le_one (t - b + 1)
  have hdiff : |Real.smoothTransition (t - a) - Real.smoothTransition (t - b + 1)| ≤ 1 :=
    abs_le.mpr ⟨by linarith, by linarith⟩
  simpa using mul_le_mul_of_nonneg_left hdiff (abs_nonneg amp)

/-- Exact interval integral of `bumpUnit` over `[a, b]` when `2 ≤ b - a`:
`∫ t in a..b, bumpUnit a b amp t = amp * (b - a - 1)`. -/
theorem integral_bumpUnit {a b : ℝ} (hab : 2 ≤ b - a) (amp : ℝ) :
    ∫ t in a..b, bumpUnit a b amp t = amp * (b - a - 1) := by
  have hi1 : ∀ u v : ℝ, IntervalIntegrable (bumpUnit a b amp) volume u v :=
    fun u v ↦ (continuous_bumpUnit a b amp).intervalIntegrable u v
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi1 a (a + 1)) (hi1 (a + 1) b),
    ← intervalIntegral.integral_add_adjacent_intervals (hi1 (a + 1) (b - 1)) (hi1 (b - 1) b)]
  have hleft : (∫ t in a..(a + 1), bumpUnit a b amp t) = amp * (1 / 2) := by
    have hcongr : EqOn (bumpUnit a b amp) (fun t ↦ amp * Real.smoothTransition (t - a))
        (uIcc a (a + 1)) := by
      rw [uIcc_of_le (by linarith)]
      intro t ht; exact bumpUnit_eq_left_ramp hab ht.2
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_sub_right Real.smoothTransition a]
    simp [integral_smoothTransition_unit]
  have hmid : (∫ t in (a + 1)..(b - 1), bumpUnit a b amp t) = amp * (b - a - 2) := by
    have hcongr : EqOn (bumpUnit a b amp) (fun _ ↦ amp) (uIcc (a + 1) (b - 1)) := by
      rw [uIcc_of_le (by linarith)]
      intro t ht; exact bumpUnit_eq_plateau ht.1 ht.2
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const]
    simp only [smul_eq_mul]; ring
  have hright : (∫ t in (b - 1)..b, bumpUnit a b amp t) = amp * (1 / 2) := by
    have hcongr : EqOn (bumpUnit a b amp) (fun t ↦ amp * Real.smoothTransition (b - t))
        (uIcc (b - 1) b) := by
      rw [uIcc_of_le (by linarith)]
      intro t ht; exact bumpUnit_eq_right_ramp hab ht.1
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_sub_left Real.smoothTransition b]
    have hsub : b - (b - 1) = 1 := by ring
    rw [sub_self, hsub, integral_smoothTransition_unit]
  rw [hleft, hmid, hright]; ring

private theorem tsupport_iteratedDeriv_smoothTransition_subset :
    ∀ m : ℕ, m ≠ 0 → tsupport (iteratedDeriv m Real.smoothTransition) ⊆ Icc (0 : ℝ) 1
  | 0, hm => (hm rfl).elim
  | 1, _ => by
      rw [iteratedDeriv_one]
      refine closure_minimal ?_ isClosed_Icc
      intro t ht
      rw [Function.mem_support] at ht
      by_contra hmem
      apply ht
      rcases not_and_or.mp hmem with h0 | h1
      · exact Real.deriv_smoothTransition_eq_zero_of_nonpos (le_of_not_ge h0)
      · exact Real.deriv_smoothTransition_eq_zero_of_one_le (le_of_not_ge h1)
  | m + 2, _ => by
      rw [iteratedDeriv_succ]
      exact tsupport_deriv_subset.trans
        (tsupport_iteratedDeriv_smoothTransition_subset (m + 1) (Nat.succ_ne_zero m))

/-- Existence of a global uniform bound on `iteratedDeriv m Real.smoothTransition`. -/
theorem exists_bound_iteratedDeriv_smoothTransition (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, |iteratedDeriv m Real.smoothTransition x| ≤ C := by
  rcases eq_or_ne m 0 with rfl | hm
  · refine ⟨1, zero_le_one, fun x ↦ ?_⟩
    rw [iteratedDeriv_zero, abs_of_nonneg (Real.smoothTransition.nonneg x)]
    exact Real.smoothTransition.le_one x
  · have hcs : HasCompactSupport (iteratedDeriv m Real.smoothTransition) :=
      HasCompactSupport.of_support_subset_isCompact isCompact_Icc <|
        (subset_tsupport _).trans (tsupport_iteratedDeriv_smoothTransition_subset m hm)
    have hcont : Continuous (iteratedDeriv m Real.smoothTransition) :=
      (Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).continuous_iteratedDeriv m (by simp)
    obtain ⟨C, hC⟩ := hcs.exists_bound_of_continuous hcont
    refine ⟨max 0 C, le_max_left _ _, fun x ↦ ?_⟩
    exact (Real.norm_eq_abs _).symm.trans_le ((hC x).trans (le_max_right _ _))

/-- Translation-independent bound constant for the `m`-th derivative of `bumpUnit`. -/
def bumpDerivConst (m : ℕ) : ℝ :=
  2 * Classical.choose (exists_bound_iteratedDeriv_smoothTransition m)

/-- Definitional expansion of `bumpDerivConst`. -/
theorem bumpDerivConst_def (m : ℕ) :
    bumpDerivConst m = 2 * Classical.choose (exists_bound_iteratedDeriv_smoothTransition m) := rfl

/-- Nonnegativity of `bumpDerivConst m`. -/
theorem bumpDerivConst_nonneg (m : ℕ) : 0 ≤ bumpDerivConst m :=
  mul_nonneg zero_le_two (Classical.choose_spec (exists_bound_iteratedDeriv_smoothTransition m)).1

private theorem iteratedDeriv_comp_sub_const {f : ℝ → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (c : ℝ) :
    ∀ m : ℕ, ∀ t : ℝ, iteratedDeriv m (fun u ↦ f (u - c)) t = iteratedDeriv m f (t - c)
  | 0, t => by simp
  | m + 1, t => by
      have ih : iteratedDeriv m (fun v ↦ f (v - c)) = fun u ↦ iteratedDeriv m f (u - c) :=
        funext (iteratedDeriv_comp_sub_const hf c m)
      rw [iteratedDeriv_succ, ih, iteratedDeriv_succ]
      have hd : DifferentiableAt ℝ (iteratedDeriv m f) (t - c) :=
        (hf.differentiable_iteratedDeriv m
          (by exact_mod_cast ENat.natCast_lt_top m)).differentiableAt
      have hcomp := (hd.hasDerivAt.comp t ((hasDerivAt_id t).sub_const c))
      rw [mul_one] at hcomp
      simpa [Function.comp_def] using hcomp.deriv

/-- Uniform `a, b`-independent bound on `iteratedDeriv m (bumpUnit a b amp) t`. -/
theorem abs_iteratedDeriv_bumpUnit_le (m : ℕ) (a b amp t : ℝ) :
    |iteratedDeriv m (bumpUnit a b amp) t| ≤ bumpDerivConst m * |amp| := by
  have hspec := (Classical.choose_spec (exists_bound_iteratedDeriv_smoothTransition m)).2
  let f₁ : ℝ → ℝ := fun u ↦ Real.smoothTransition (u - a)
  let f₂ : ℝ → ℝ := fun u ↦ Real.smoothTransition (u - (b - 1))
  have h1 : ContDiff ℝ (⊤ : ℕ∞) f₁ :=
    Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)
  have h2 : ContDiff ℝ (⊤ : ℕ∞) f₂ :=
    Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)
  have hfun : bumpUnit a b amp = fun u ↦ amp * ((f₁ - f₂) u) := by
    ext u; simp only [bumpUnit_def, Pi.sub_apply, f₁, f₂]; ring_nf
  rw [hfun, iteratedDeriv_const_mul_field, iteratedDeriv_sub (h1.contDiffAt.of_le (by simp))
    (h2.contDiffAt.of_le (by simp)),
    iteratedDeriv_comp_sub_const Real.smoothTransition.contDiff a m t,
    iteratedDeriv_comp_sub_const Real.smoothTransition.contDiff (b - 1) m t, abs_mul]
  have htri : |iteratedDeriv m Real.smoothTransition (t - a) -
      iteratedDeriv m Real.smoothTransition (t - (b - 1))| ≤
      2 * Classical.choose (exists_bound_iteratedDeriv_smoothTransition m) := by
    linarith [abs_sub (iteratedDeriv m Real.smoothTransition (t - a))
      (iteratedDeriv m Real.smoothTransition (t - (b - 1))),
      hspec (t - a), hspec (t - (b - 1))]
  simpa [bumpDerivConst, mul_comm] using mul_le_mul_of_nonneg_left htri (abs_nonneg amp)

/-- Outside the open interval `(a, b)`, every iterated derivative of `bumpUnit a b amp` vanishes
(when `2 ≤ b - a`). -/
theorem iteratedDeriv_bumpUnit_eq_zero_of_notMem_Ioo {a b : ℝ} (hab : 2 ≤ b - a)
    (m : ℕ) (amp : ℝ) {t : ℝ} (ht : t ∉ Ioo a b) :
    iteratedDeriv m (bumpUnit a b amp) t = 0 := by
  have hcont : Continuous (iteratedDeriv m (bumpUnit a b amp)) :=
    (contDiff_bumpUnit a b amp (n := (⊤ : ℕ∞))).continuous_iteratedDeriv m (by simp)
  have hlt_a : ∀ s < a, iteratedDeriv m (bumpUnit a b amp) s = 0 := fun s hs ↦ by
    have hev : bumpUnit a b amp =ᶠ[𝓝 s] (0 : ℝ → ℝ) := by
      filter_upwards [gt_mem_nhds hs] with u hu
      exact bumpUnit_eq_zero_of_le hab hu.le
    simpa using hev.iteratedDeriv_eq m
  have hgt_b : ∀ s > b, iteratedDeriv m (bumpUnit a b amp) s = 0 := fun s hs ↦ by
    have hev : bumpUnit a b amp =ᶠ[𝓝 s] (0 : ℝ → ℝ) := by
      filter_upwards [lt_mem_nhds hs] with u hu
      exact bumpUnit_eq_zero_of_ge hab hu.le
    simpa using hev.iteratedDeriv_eq m
  rcases not_and_or.mp ht with hta | hbt
  · rcases lt_or_eq_of_le (le_of_not_gt hta) with h | heq
    · exact hlt_a t h
    · subst heq
      have h1 : Tendsto (iteratedDeriv m (bumpUnit t b amp)) (𝓝[Iio t] t)
          (𝓝 (iteratedDeriv m (bumpUnit t b amp) t)) :=
        hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      have h2 : Tendsto (iteratedDeriv m (bumpUnit t b amp)) (𝓝[Iio t] t) (𝓝 0) :=
        tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun s hs ↦ (hlt_a s hs).symm)
      exact tendsto_nhds_unique h1 h2
  · rcases lt_or_eq_of_le (le_of_not_gt hbt) with h | heq
    · exact hgt_b t h
    · subst heq
      have h1 : Tendsto (iteratedDeriv m (bumpUnit a b amp)) (𝓝[Ioi b] b)
          (𝓝 (iteratedDeriv m (bumpUnit a b amp) b)) :=
        hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      have h2 : Tendsto (iteratedDeriv m (bumpUnit a b amp)) (𝓝[Ioi b] b) (𝓝 0) :=
        tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun s hs ↦ (hgt_b s hs).symm)
      exact tendsto_nhds_unique h1 h2

/-- Total-variation / $L^1$ bound on `deriv (bumpUnit a b amp)` over any interval `[c, d]`
(`c ≤ d`): `∫ t in c..d, |deriv (bumpUnit a b amp) t| ≤ 2 * |amp|`. -/
theorem integral_abs_deriv_bumpUnit_le (a b amp : ℝ) {c d : ℝ} (hcd : c ≤ d) :
    ∫ t in c..d, |deriv (bumpUnit a b amp) t| ≤ 2 * |amp| := by
  have hshift : ∀ x₀ : ℝ, ∫ t in c..d, |deriv (fun u ↦ Real.smoothTransition (u - x₀)) t| ≤ 1 := by
    intro x₀
    let g : ℝ → ℝ := fun u ↦ Real.smoothTransition (u - x₀)
    have hd_eq : ∀ t : ℝ, deriv g t = deriv Real.smoothTransition (t - x₀) := fun t ↦ by
      simpa [g] using iteratedDeriv_comp_sub_const Real.smoothTransition.contDiff x₀ 1 t
    have hnn : ∀ t : ℝ, 0 ≤ deriv g t := fun t ↦ by
      rw [hd_eq]; exact Real.deriv_smoothTransition_nonneg (t - x₀)
    have hg_cd : ContDiff ℝ 1 g :=
      Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)
    have hcont_d : Continuous (deriv g) := hg_cd.continuous_deriv le_rfl
    have habs : (fun t ↦ |deriv g t|) = deriv g := funext fun t ↦ abs_of_nonneg (hnn t)
    change ∫ t in c..d, |deriv g t| ≤ 1
    rw [habs, intervalIntegral.integral_deriv_eq_sub
      (fun u _ ↦ hg_cd.differentiable one_ne_zero u) (hcont_d.intervalIntegrable c d)]
    linarith [Real.smoothTransition.le_one (d - x₀), Real.smoothTransition.nonneg (c - x₀)]
  let f₁ : ℝ → ℝ := fun u ↦ Real.smoothTransition (u - a)
  let f₂ : ℝ → ℝ := fun u ↦ Real.smoothTransition (u - (b - 1))
  have hf₁ : ContDiff ℝ 1 f₁ := Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)
  have hf₂ : ContDiff ℝ 1 f₂ := Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)
  have hpt : ∀ t : ℝ,
      |deriv (bumpUnit a b amp) t| ≤ |amp| * |deriv f₁ t| + |amp| * |deriv f₂ t| := by
    intro t
    have hfun : bumpUnit a b amp = fun u ↦ amp * (f₁ u - f₂ u) := by
      ext u; simp only [bumpUnit_def, f₁, f₂]; ring_nf
    have hd : deriv (bumpUnit a b amp) t = amp * (deriv f₁ t - deriv f₂ t) := by
      rw [hfun]
      exact (((hf₁.differentiable one_ne_zero t).hasDerivAt.sub
        (hf₂.differentiable one_ne_zero t).hasDerivAt).const_mul amp).deriv
    rw [hd, abs_mul, ← mul_add]
    exact mul_le_mul_of_nonneg_left (abs_sub _ _) (abs_nonneg amp)
  have hint1 : IntervalIntegrable (fun t ↦ |deriv f₁ t|) volume c d :=
    (hf₁.continuous_deriv le_rfl).abs.intervalIntegrable c d
  have hint2 : IntervalIntegrable (fun t ↦ |deriv f₂ t|) volume c d :=
    (hf₂.continuous_deriv le_rfl).abs.intervalIntegrable c d
  have hintB : IntervalIntegrable (fun t ↦ |deriv (bumpUnit a b amp) t|) volume c d :=
    ((contDiff_bumpUnit a b amp (n := 1)).continuous_deriv le_rfl).abs.intervalIntegrable c d
  calc ∫ t in c..d, |deriv (bumpUnit a b amp) t|
      ≤ ∫ t in c..d, (|amp| * |deriv f₁ t| + |amp| * |deriv f₂ t|) :=
        intervalIntegral.integral_mono_on hcd hintB ((hint1.const_mul _).add (hint2.const_mul _))
          fun t _ ↦ hpt t
    _ = |amp| * (∫ t in c..d, |deriv f₁ t|) + |amp| * (∫ t in c..d, |deriv f₂ t|) := by
        rw [intervalIntegral.integral_add (hint1.const_mul _) (hint2.const_mul _),
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    _ ≤ |amp| * 1 + |amp| * 1 := by
        exact add_le_add (mul_le_mul_of_nonneg_left (hshift a) (abs_nonneg amp))
          (mul_le_mul_of_nonneg_left (hshift (b - 1)) (abs_nonneg amp))
    _ = 2 * |amp| := by ring

/-! ### 2. Super-Exponential Weights `betaSeq`, Hold Durations, and Stage Times -/

/-- Potential amplitude weight `betaSeq k = |l_k| ^ (-|l_k|)`. -/
def betaSeq (k : ℕ) : ℝ :=
  (normZ (resL k)) ^ (-normZ (resL k))

/-- Definitional expansion of `betaSeq`. -/
theorem betaSeq_def (k : ℕ) : betaSeq k = (normZ (resL k)) ^ (-normZ (resL k)) := rfl

/-- Strict positivity of `betaSeq k`. -/
theorem betaSeq_pos (k : ℕ) : 0 < betaSeq k :=
  Real.rpow_pos_of_pos (lt_of_lt_of_le (by norm_num) (normZ_resL_ge_twenty k)) _

/-- Nonnegativity of `betaSeq k`. -/
theorem betaSeq_nonneg (k : ℕ) : 0 ≤ betaSeq k := (betaSeq_pos k).le

/-- Uniform upper bound `betaSeq k ≤ (20 : ℝ) ^ (-20 : ℝ)` from `20 ≤ |l_k|`. -/
theorem betaSeq_le_twenty_rpow (k : ℕ) : betaSeq k ≤ (20 : ℝ) ^ (-(20 : ℝ)) := by
  have h20 : (20 : ℝ) ≤ normZ (resL k) := normZ_resL_ge_twenty k
  calc (normZ (resL k)) ^ (-normZ (resL k))
      ≤ (normZ (resL k)) ^ (-(20 : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    _ ≤ (20 : ℝ) ^ (-(20 : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos (by norm_num) h20 (by norm_num)

/-- Smallness bound `betaSeq k < 1 / 1000` for every `k : ℕ`. -/
theorem betaSeq_lt_inv_thousand (k : ℕ) : betaSeq k < 1 / 1000 := by
  refine (betaSeq_le_twenty_rpow k).trans_lt ?_
  rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 20), show (20 : ℝ) ^ (20 : ℝ) = (20 : ℝ) ^ (20 : ℕ) by
    exact Real.rpow_natCast 20 20]
  norm_num

/-- Super-exponential step decay `betaSeq (k + 1) ≤ (normZ (resL k))⁻¹ * betaSeq k`. -/
theorem betaSeq_succ_le_inv_normZ_mul (k : ℕ) :
    betaSeq (k + 1) ≤ (normZ (resL k))⁻¹ * betaSeq k := by
  have hk20 : (20 : ℝ) ≤ normZ (resL k) := normZ_resL_ge_twenty k
  have hk_pos : 0 < normZ (resL k) := by linarith
  have hp10 : normZ (resL k) + 1 < normZ (resL (k + 1)) :=
    instIsResonantFamilyRes.p10 k
  calc (normZ (resL (k + 1))) ^ (-normZ (resL (k + 1)))
      ≤ (normZ (resL (k + 1))) ^ (-(normZ (resL k) + 1)) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    _ ≤ (normZ (resL k)) ^ (-(normZ (resL k) + 1)) :=
        Real.rpow_le_rpow_of_nonpos hk_pos (by linarith) (by linarith)
    _ = (normZ (resL k)) ^ (-1 : ℝ) * (normZ (resL k)) ^ (-normZ (resL k)) := by
        rw [show -(normZ (resL k) + 1) = (-1 : ℝ) + (-normZ (resL k)) by ring,
          Real.rpow_add hk_pos]
    _ = (normZ (resL k))⁻¹ * betaSeq k := by
        rw [Real.rpow_neg_one, betaSeq_def]

/-- Geometric ratio bound `betaSeq (k + 1) ≤ (1 / 20) * betaSeq k`. -/
theorem betaSeq_succ_le (k : ℕ) : betaSeq (k + 1) ≤ (1 / 20 : ℝ) * betaSeq k := by
  refine (betaSeq_succ_le_inv_normZ_mul k).trans ?_
  have hinv : (normZ (resL k))⁻¹ ≤ (1 / 20 : ℝ) := by
    rw [one_div]; exact inv_anti₀ (by norm_num) (normZ_resL_ge_twenty k)
  exact mul_le_mul_of_nonneg_right hinv (betaSeq_nonneg k)

/-- `betaSeq` is strictly decreasing (`StrictAnti betaSeq`). -/
theorem betaSeq_strictAnti : StrictAnti betaSeq :=
  strictAnti_nat_of_succ_lt fun k ↦ by
    have hpos := betaSeq_pos k
    linarith [betaSeq_succ_le k]

/-- For every `M : ℝ`, `betaSeq k * (normZ (resL k)) ^ M → 0` as `k → ∞`. -/
theorem tendsto_betaSeq_mul_rpow_zero (M : ℝ) :
    Tendsto (fun k : ℕ ↦ betaSeq k * (normZ (resL k)) ^ M) atTop (𝓝 0) := by
  have hnorm_top : Tendsto (fun k : ℕ ↦ normZ (resL k)) atTop atTop := by
    refine tendsto_atTop_mono (fun k : ℕ ↦ ?_) tendsto_natCast_atTop_atTop
    induction k with
    | zero => simpa using (normZ_resL_ge_twenty 0).trans' (by norm_num : (0 : ℝ) ≤ 20)
    | succ k ih => push_cast; linarith [instIsResonantFamilyRes.p10 k]
  refine squeeze_zero_norm' ?_ (tendsto_inv_atTop_zero.comp hnorm_top)
  filter_upwards [hnorm_top.eventually_ge_atTop (max 2 (M + 1))] with k hk
  have hk2 : (2 : ℝ) ≤ normZ (resL k) := le_trans (le_max_left _ _) hk
  have hkM : M + 1 ≤ normZ (resL k) := le_trans (le_max_right _ _) hk
  have hkpos : 0 < normZ (resL k) := by linarith
  rw [Real.norm_of_nonneg (mul_nonneg (betaSeq_nonneg k) (Real.rpow_nonneg hkpos.le M)),
    betaSeq_def, ← Real.rpow_add hkpos]
  calc (normZ (resL k)) ^ (-normZ (resL k) + M)
      ≤ (normZ (resL k)) ^ (-1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    _ = (normZ (resL k))⁻¹ := Real.rpow_neg_one _

/-- For every `C : ℝ`, `fun k ↦ betaSeq k * Real.exp (C * k)` is summable and its tail from `n` is
bounded by a constant multiple of `betaSeq n * Real.exp (C * n)`. -/
theorem exists_tsum_betaSeq_mul_exp_le (C : ℝ) :
    Summable (fun k : ℕ ↦ betaSeq k * Real.exp (C * k)) ∧
      ∃ K : ℝ, 0 < K ∧ ∀ n : ℕ,
        (∑' m : ℕ, betaSeq (n + m) * Real.exp (C * ((n + m : ℕ) : ℝ))) ≤
          K * betaSeq n * Real.exp (C * n) := by
  let f : ℕ → ℝ := fun k ↦ betaSeq k * Real.exp (C * k)
  have hf_pos : ∀ k, 0 < f k := fun k ↦ mul_pos (betaSeq_pos k) (Real.exp_pos _)
  have hf_nn : ∀ k, 0 ≤ f k := fun k ↦ (hf_pos k).le
  let N₀ : ℕ := Nat.ceil (2 * Real.exp |C|)
  have hstep_tail : ∀ k ≥ N₀, f (k + 1) ≤ (1 / 2 : ℝ) * f k := by
    intro k hk
    have hge : (2 * Real.exp |C| : ℝ) ≤ normZ (resL k) := by
      have h1 : (2 * Real.exp |C| : ℝ) ≤ (N₀ : ℝ) := Nat.le_ceil _
      have h2 : (N₀ : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk
      have h3 : (k : ℝ) ≤ normZ (resL k) :=
        le_trans (by exact_mod_cast Nat.self_le_factorial k) (normZ_resL_ge_factorial k)
      linarith
    have hexp_le : Real.exp C ≤ Real.exp |C| := Real.exp_le_exp.mpr (le_abs_self C)
    have hinv : (normZ (resL k))⁻¹ * Real.exp C ≤ 1 / 2 := by
      have hkpos : 0 < normZ (resL k) := lt_of_lt_of_le (by positivity) hge
      rw [inv_mul_le_iff₀ hkpos]; linarith
    calc f (k + 1)
        = betaSeq (k + 1) * (Real.exp C * Real.exp (C * k)) := by
            simp only [f]; push_cast
            rw [mul_add, mul_one, Real.exp_add, mul_comm (Real.exp (C * k))]
      _ ≤ ((normZ (resL k))⁻¹ * betaSeq k) * (Real.exp C * Real.exp (C * k)) :=
            mul_le_mul_of_nonneg_right (betaSeq_succ_le_inv_normZ_mul k) (by positivity)
      _ = ((normZ (resL k))⁻¹ * Real.exp C) * f k := by simp only [f]; ring
      _ ≤ (1 / 2 : ℝ) * f k := mul_le_mul_of_nonneg_right hinv (hf_nn k)
  have hpow_tail : ∀ k ≥ N₀, ∀ m : ℕ, f (k + m) ≤ (1 / 2 : ℝ) ^ m * f k := by
    intro k hk m
    induction m with
    | zero => simp
    | succ m ih =>
        calc f (k + (m + 1)) = f ((k + m) + 1) := by rw [Nat.add_assoc]
          _ ≤ (1 / 2 : ℝ) * f (k + m) := hstep_tail (k + m) (Nat.le_add_right_of_le hk)
          _ ≤ (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ m * f k) := mul_le_mul_of_nonneg_left ih (by norm_num)
          _ = (1 / 2 : ℝ) ^ (m + 1) * f k := by rw [pow_succ']; ring
  have hsum_N₀ : Summable (fun m : ℕ ↦ f (N₀ + m)) :=
    Summable.of_nonneg_of_le (fun m ↦ hf_nn (N₀ + m)) (hpow_tail N₀ le_rfl)
      ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_right _)
  have hsum : Summable f := (summable_nat_add_iff N₀).mp (by simpa [Nat.add_comm] using hsum_N₀)
  let S : ℝ := ∑' k : ℕ, f k
  let Bmin : ℝ := betaSeq N₀ * Real.exp (-|C| * N₀)
  have hBmin_pos : 0 < Bmin := mul_pos (betaSeq_pos N₀) (Real.exp_pos _)
  refine ⟨hsum, max 2 (S / Bmin), lt_max_of_lt_left zero_lt_two, fun n ↦ ?_⟩
  by_cases hn : N₀ ≤ n
  · have htsum_le : (∑' m : ℕ, f (n + m)) ≤ 2 * f n := by
      calc (∑' m : ℕ, f (n + m))
          ≤ ∑' m : ℕ, (1 / 2 : ℝ) ^ m * f n :=
            Summable.tsum_le_tsum (hpow_tail n hn)
              (hsum.comp_injective (add_right_injective n))
              ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_right _)
        _ = 2 * f n := by
            rw [tsum_mul_right, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num
    refine htsum_le.trans ?_
    change 2 * f n ≤ max 2 (S / Bmin) * betaSeq n * Real.exp (C * n)
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (hf_nn n)
  · have hn_le : n ≤ N₀ := le_of_not_ge hn
    have htail_le_S : (∑' m : ℕ, f (n + m)) ≤ S := by
      have hdecomp := hsum.sum_add_tsum_nat_add n
      have hfin_nn : 0 ≤ ∑ i ∈ Finset.range n, f i := Finset.sum_nonneg fun i _ ↦ hf_nn i
      have hcomm : (∑' m : ℕ, f (n + m)) = ∑' m : ℕ, f (m + n) :=
        tsum_congr fun m ↦ congrArg f (Nat.add_comm n m)
      change (∑' m : ℕ, f (n + m)) ≤ ∑' k : ℕ, f k
      linarith
    have hBn : Bmin ≤ f n := by
      have hb : betaSeq N₀ ≤ betaSeq n := betaSeq_strictAnti.antitone hn_le
      have he : Real.exp (-|C| * N₀) ≤ Real.exp (C * n) := by
        apply Real.exp_le_exp.mpr
        have h1 : -|C| * (N₀ : ℝ) ≤ -|C| * (n : ℝ) :=
          mul_le_mul_of_nonpos_left (Nat.cast_le.mpr hn_le) (neg_nonpos.mpr (abs_nonneg C))
        have h2 : -|C| * (n : ℝ) ≤ C * (n : ℝ) :=
          mul_le_mul_of_nonneg_right (neg_abs_le C) (Nat.cast_nonneg n)
        linarith
      exact mul_le_mul hb he (Real.exp_pos _).le (betaSeq_nonneg n)
    calc (∑' m : ℕ, f (n + m)) ≤ S := htail_le_S
      _ = (S / Bmin) * Bmin := by rw [div_mul_cancel₀ _ hBmin_pos.ne']
      _ ≤ max 2 (S / Bmin) * f n :=
          mul_le_mul (le_max_right _ _) hBn hBmin_pos.le
            (le_trans zero_le_two (le_max_left _ _))
      _ = max 2 (S / Bmin) * betaSeq n * Real.exp (C * n) := by simp only [f]; ring

/-- Plateau hold duration `holdTime k = (1 / 2) * ((betaSeq k)⁻¹ - 2)`. -/
def holdTime (k : ℕ) : ℝ :=
  (1 / 2 : ℝ) * ((betaSeq k)⁻¹ - 2)

/-- Definitional expansion of `holdTime`. -/
theorem holdTime_def (k : ℕ) : holdTime k = (1 / 2 : ℝ) * ((betaSeq k)⁻¹ - 2) := rfl

/-- Key identity `1 + holdTime k = (2 * betaSeq k)⁻¹`. -/
theorem one_add_holdTime (k : ℕ) : 1 + holdTime k = (2 * betaSeq k)⁻¹ := by
  rw [holdTime_def, mul_inv]; ring

/-- Strict lower bound `499 < holdTime k` (in particular `0 < holdTime k`). -/
theorem four_nine_nine_lt_holdTime (k : ℕ) : 499 < holdTime k := by
  have hpos := betaSeq_pos k
  have hlt := betaSeq_lt_inv_thousand k
  have hinv : (1000 : ℝ) < (betaSeq k)⁻¹ := by
    rw [lt_inv_comm₀ (by norm_num) hpos]; linarith
  rw [holdTime_def]; linarith

/-- Positivity of `holdTime k`. -/
theorem holdTime_pos (k : ℕ) : 0 < holdTime k :=
  lt_trans (by norm_num) (four_nine_nine_lt_holdTime k)

/-- Upper bound `2 + holdTime k ≤ (betaSeq k)⁻¹`. -/
theorem two_add_holdTime_le_inv_betaSeq (k : ℕ) : 2 + holdTime k ≤ (betaSeq k)⁻¹ := by
  have hpos := betaSeq_pos k
  have hlt := betaSeq_lt_inv_thousand k
  have hinv : (1000 : ℝ) < (betaSeq k)⁻¹ := by
    rw [lt_inv_comm₀ (by norm_num) hpos]; linarith
  rw [holdTime_def]; linarith

/-- Stage start timestamps `stageTime n` ($T_n$). -/
def stageTime : ℕ → ℝ
  | 0 => 0
  | n + 1 => stageTime n + 6 + 2 * holdTime n + holdTime (n + 1)

/-- `stageTime 0 = 0`. -/
@[simp, grind =]
theorem stageTime_zero : stageTime 0 = 0 := rfl

/-- Recurrence `stageTime (n + 1) = stageTime n + 6 + 2 * holdTime n + holdTime (n + 1)`. -/
@[simp, grind =]
theorem stageTime_succ (n : ℕ) :
    stageTime (n + 1) = stageTime n + 6 + 2 * holdTime n + holdTime (n + 1) := rfl

/-- First intra-stage checkpoint `midTime1 n = stageTime n + 2 + holdTime n`. -/
def midTime1 (n : ℕ) : ℝ := stageTime n + 2 + holdTime n

/-- Definitional expansion of `midTime1`. -/
theorem midTime1_def (n : ℕ) : midTime1 n = stageTime n + 2 + holdTime n := rfl

/-- Second intra-stage checkpoint `midTime2 n = stageTime n + 4 + holdTime n + holdTime (n + 1)`. -/
def midTime2 (n : ℕ) : ℝ := stageTime n + 4 + holdTime n + holdTime (n + 1)

/-- Definitional expansion of `midTime2`. -/
theorem midTime2_def (n : ℕ) :
    midTime2 n = stageTime n + 4 + holdTime n + holdTime (n + 1) := rfl

/-- Substep 1 has length at least `2`: `2 ≤ midTime1 n - stageTime n`. -/
theorem two_le_midTime1_sub_stageTime (n : ℕ) : 2 ≤ midTime1 n - stageTime n := by
  rw [midTime1_def]; linarith [holdTime_pos n]

/-- Substep 2 has length at least `2`: `2 ≤ midTime2 n - midTime1 n`. -/
theorem two_le_midTime2_sub_midTime1 (n : ℕ) : 2 ≤ midTime2 n - midTime1 n := by
  rw [midTime2_def, midTime1_def]; linarith [holdTime_pos (n + 1)]

/-- Substep 3 has length at least `2`: `2 ≤ stageTime (n + 1) - midTime2 n`. -/
theorem two_le_stageTime_succ_sub_midTime2 (n : ℕ) :
    2 ≤ stageTime (n + 1) - midTime2 n := by
  rw [stageTime_succ, midTime2_def]; linarith [holdTime_pos n]

/-- Strict ordering `stageTime n < midTime1 n`. -/
theorem stageTime_lt_midTime1 (n : ℕ) : stageTime n < midTime1 n := by
  linarith [two_le_midTime1_sub_stageTime n]

/-- Strict ordering `midTime1 n < midTime2 n`. -/
theorem midTime1_lt_midTime2 (n : ℕ) : midTime1 n < midTime2 n := by
  linarith [two_le_midTime2_sub_midTime1 n]

/-- Strict ordering `midTime2 n < stageTime (n + 1)`. -/
theorem midTime2_lt_stageTime_succ (n : ℕ) : midTime2 n < stageTime (n + 1) := by
  linarith [two_le_stageTime_succ_sub_midTime2 n]

/-- Linear growth lower bound `6 * n ≤ stageTime n`. -/
theorem six_mul_le_stageTime : ∀ n : ℕ, 6 * (n : ℝ) ≤ stageTime n
  | 0 => by simp
  | n + 1 => by
      rw [stageTime_succ]; push_cast
      linarith [six_mul_le_stageTime n, holdTime_pos n, holdTime_pos (n + 1)]

/-- Nonnegativity of `stageTime n`. -/
theorem stageTime_nonneg (n : ℕ) : 0 ≤ stageTime n :=
  le_trans (by positivity) (six_mul_le_stageTime n)

/-- `stageTime` is strictly increasing. -/
theorem stageTime_strictMono : StrictMono stageTime :=
  strictMono_nat_of_lt_succ fun n ↦
    (stageTime_lt_midTime1 n).trans ((midTime1_lt_midTime2 n).trans (midTime2_lt_stageTime_succ n))

/-- `stageTime n → +∞` as `n → ∞`. -/
theorem tendsto_stageTime_atTop : Tendsto stageTime atTop atTop :=
  tendsto_atTop_mono six_mul_le_stageTime
    (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num))

/-- Closed-form expression for `stageTime n` (`n ≥ 1`):
`T_n = 6 n + 2 t_0 + ∑_{j=1}^{n-1} 3 t_j + t_n`. -/
theorem stageTime_eq_closed_form {n : ℕ} (hn : 1 ≤ n) :
    stageTime n = 6 * (n : ℝ) + 2 * holdTime 0 +
      (∑ j ∈ Finset.Ico 1 n, 3 * holdTime j) + holdTime n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  induction m with
  | zero => simp [stageTime_succ]
  | succ m ih =>
      rw [stageTime_succ, ih (Nat.succ_le_succ (Nat.zero_le m)),
        Finset.sum_Ico_succ_top (Nat.succ_le_succ (Nat.zero_le m))]
      push_cast; ring

/-- Quantitative upper bound `stageTime n ≤ 2 * (betaSeq n)⁻¹`. -/
theorem stageTime_le_two_mul_inv_betaSeq : ∀ n : ℕ, stageTime n ≤ 2 * (betaSeq n)⁻¹
  | 0 => by
      rw [stageTime_zero]
      exact mul_nonneg zero_le_two (inv_nonneg.mpr (betaSeq_nonneg 0))
  | n + 1 => by
      have ih := stageTime_le_two_mul_inv_betaSeq n
      have hratio : (betaSeq n)⁻¹ ≤ (1 / 20 : ℝ) * (betaSeq (n + 1))⁻¹ := by
        have hb0 := betaSeq_pos n
        have hb1 := betaSeq_pos (n + 1)
        have hstep := betaSeq_succ_le n
        rw [inv_le_iff_one_le_mul₀ hb0]
        calc (1 : ℝ) = (betaSeq (n + 1))⁻¹ * betaSeq (n + 1) := (inv_mul_cancel₀ hb1.ne').symm
          _ ≤ (betaSeq (n + 1))⁻¹ * ((1 / 20 : ℝ) * betaSeq n) :=
              mul_le_mul_of_nonneg_left hstep (inv_nonneg.mpr hb1.le)
          _ = (1 / 20 : ℝ) * (betaSeq (n + 1))⁻¹ * betaSeq n := by ring
      have ht_n := two_add_holdTime_le_inv_betaSeq n
      have ht_n1 : holdTime (n + 1) ≤ (1 / 2 : ℝ) * (betaSeq (n + 1))⁻¹ := by
        rw [holdTime_def]; linarith
      have h1000 : (1000 : ℝ) < (betaSeq (n + 1))⁻¹ := by
        have hlt := betaSeq_lt_inv_thousand (n + 1)
        rw [lt_inv_comm₀ (by norm_num) (betaSeq_pos (n + 1))]
        linarith
      rw [stageTime_succ]
      linarith

/-- For every `t : ℝ`, there exists `m : ℕ` with `t < stageTime m`. -/
theorem exists_gt_stageTime (t : ℝ) : ∃ m : ℕ, t < stageTime m :=
  (tendsto_stageTime_atTop.eventually_gt_atTop t).exists

/-- Stage index `stageIdx t`: `0` for `t < 0`, and for `0 ≤ t` the unique `n : ℕ` with
`stageTime n ≤ t < stageTime (n + 1)`. -/
def stageIdx (t : ℝ) : ℕ :=
  @ite _ (0 ≤ t) (Classical.propDecidable _)
    (@Nat.find _ (fun _ ↦ Classical.propDecidable _) (exists_gt_stageTime t) - 1) 0

/-- Definitional expansion of `stageIdx`. -/
theorem stageIdx_def (t : ℝ) :
    stageIdx t = @ite _ (0 ≤ t) (Classical.propDecidable _)
      (@Nat.find _ (fun _ ↦ Classical.propDecidable _) (exists_gt_stageTime t) - 1) 0 := rfl

/-- For `0 ≤ t`, `stageTime (stageIdx t) ≤ t` and `t < stageTime (stageIdx t + 1)`. -/
theorem stageTime_stageIdx_mem {t : ℝ} (ht : 0 ≤ t) :
    stageTime (stageIdx t) ≤ t ∧ t < stageTime (stageIdx t + 1) := by
  let inst2 : DecidablePred fun n ↦ t < stageTime n := fun _ ↦ Classical.propDecidable _
  have hd : stageIdx t = @Nat.find _ inst2 (exists_gt_stageTime t) - 1 := by
    simp [stageIdx_def, ht, inst2]
  set m := @Nat.find _ inst2 (exists_gt_stageTime t)
  have hm_spec : t < stageTime m := @Nat.find_spec _ inst2 (exists_gt_stageTime t)
  have hm_pos : 1 ≤ m := by
    by_contra hm0
    have hm_eq : m = 0 := Nat.eq_zero_of_not_pos hm0
    rw [hm_eq, stageTime_zero] at hm_spec
    linarith
  have hsub : m - 1 + 1 = m := Nat.sub_add_cancel hm_pos
  have hmin : ¬ (t < stageTime (m - 1)) :=
    @Nat.find_min _ inst2 (exists_gt_stageTime t) (m - 1) (Nat.sub_lt hm_pos zero_lt_one)
  rw [hd]
  exact ⟨le_of_not_gt hmin, by rwa [hsub]⟩

/-- Characterization of `stageIdx t = n` for `0 ≤ t`. -/
theorem stageIdx_eq_iff {t : ℝ} (ht : 0 ≤ t) (n : ℕ) :
    stageIdx t = n ↔ stageTime n ≤ t ∧ t < stageTime (n + 1) := by
  constructor
  · rintro rfl; exact stageTime_stageIdx_mem ht
  · rintro ⟨h1, h2⟩
    have ⟨g1, g2⟩ := stageTime_stageIdx_mem ht
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact absurd (g2.trans_le (stageTime_strictMono.monotone (Nat.succ_le_of_lt hlt)))
        (not_lt.mpr h1)
    · exact absurd (h2.trans_le (stageTime_strictMono.monotone (Nat.succ_le_of_lt hgt)))
        (not_lt.mpr g1)

/-- `stageIdx t → ∞` as `t → +∞`. -/
theorem tendsto_stageIdx_atTop : Tendsto stageIdx atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro N
  refine ⟨stageTime N, fun t ht ↦ ?_⟩
  have ht0 : 0 ≤ t := (stageTime_nonneg N).trans ht
  have hlt : t < stageTime (stageIdx t + 1) := (stageTime_stageIdx_mem ht0).2
  have hN : N < stageIdx t + 1 := stageTime_strictMono.lt_iff_lt.mp (ht.trans_lt hlt)
  omega

/-! ### 3. Smooth Potential Amplitudes `potR` -/

/-- Smooth potential amplitude `potR k : ℝ → ℝ` ($r_k(t)$). -/
def potR : ℕ → ℝ → ℝ
  | 0, t =>
      bumpUnit 0 (midTime1 0) ((7 * Real.pi / (2 * Real.sqrt 2)) * betaSeq 0) t +
        bumpUnit (midTime2 0) (stageTime 1) ((2 * Real.pi / Real.sqrt 2) * betaSeq 0) t
  | n + 1, t =>
      bumpUnit (midTime1 n) (midTime2 n) ((Real.pi / Real.sqrt 2) * betaSeq (n + 1)) t +
        bumpUnit (stageTime (n + 1)) (midTime1 (n + 1))
          ((7 * Real.pi / (2 * Real.sqrt 2)) * betaSeq (n + 1)) t +
        bumpUnit (midTime2 (n + 1)) (stageTime (n + 2))
          ((2 * Real.pi / Real.sqrt 2) * betaSeq (n + 1)) t

/-- Definitional formula for `potR 0`. -/
theorem potR_zero_def (t : ℝ) :
    potR 0 t =
      bumpUnit 0 (midTime1 0) ((7 * Real.pi / (2 * Real.sqrt 2)) * betaSeq 0) t +
        bumpUnit (midTime2 0) (stageTime 1) ((2 * Real.pi / Real.sqrt 2) * betaSeq 0) t := rfl

/-- Definitional formula for `potR (n + 1)` with amplitude `(7π / (2√2)) * betaSeq (n + 1)` on
`[stageTime (n + 1), midTime1 (n + 1)]`. -/
theorem potR_succ_def (n : ℕ) (t : ℝ) :
    potR (n + 1) t =
      bumpUnit (midTime1 n) (midTime2 n) ((Real.pi / Real.sqrt 2) * betaSeq (n + 1)) t +
        bumpUnit (stageTime (n + 1)) (midTime1 (n + 1))
          ((7 * Real.pi / (2 * Real.sqrt 2)) * betaSeq (n + 1)) t +
        bumpUnit (midTime2 (n + 1)) (stageTime (n + 2))
          ((2 * Real.pi / Real.sqrt 2) * betaSeq (n + 1)) t := rfl

/-- Smoothness (`C^n`) of `potR k`. -/
theorem contDiff_potR (k : ℕ) {n : ℕ∞} : ContDiff ℝ n (potR k) := by
  cases k with
  | zero => exact (contDiff_bumpUnit _ _ _).add (contDiff_bumpUnit _ _ _)
  | succ m =>
      exact ((contDiff_bumpUnit _ _ _).add (contDiff_bumpUnit _ _ _)).add
        (contDiff_bumpUnit _ _ _)

/-- Continuity of `potR k`. -/
theorem continuous_potR (k : ℕ) : Continuous (potR k) :=
  (contDiff_potR k (n := 0)).continuous

/-- Nonnegativity of `potR k t` for all `k` and `t`. -/
theorem potR_nonneg (k : ℕ) (t : ℝ) : 0 ≤ potR k t := by
  cases k with
  | zero =>
      rw [potR_zero_def]
      have h1 : 2 ≤ midTime1 0 - 0 := by simpa using two_le_midTime1_sub_stageTime 0
      exact add_nonneg
        (bumpUnit_nonneg h1 (mul_nonneg (by positivity) (betaSeq_nonneg 0)) t)
        (bumpUnit_nonneg (two_le_stageTime_succ_sub_midTime2 0)
          (mul_nonneg (by positivity) (betaSeq_nonneg 0)) t)
  | succ n =>
      rw [potR_succ_def]
      exact add_nonneg (add_nonneg
        (bumpUnit_nonneg (two_le_midTime2_sub_midTime1 n)
          (mul_nonneg (by positivity) (betaSeq_nonneg (n + 1))) t)
        (bumpUnit_nonneg (two_le_midTime1_sub_stageTime (n + 1))
          (mul_nonneg (by positivity) (betaSeq_nonneg (n + 1))) t))
        (bumpUnit_nonneg (two_le_stageTime_succ_sub_midTime2 (n + 1))
          (mul_nonneg (by positivity) (betaSeq_nonneg (n + 1))) t)

/-- Exterior vanishing for `potR 0`: vanishes when `t ≤ 0` or `stageTime 1 ≤ t`. -/
theorem potR_zero_of_notMem {t : ℝ} (ht : t ≤ 0 ∨ stageTime 1 ≤ t) : potR 0 t = 0 := by
  rw [potR_zero_def]
  have hlen1 : 2 ≤ midTime1 0 - 0 := by simpa using two_le_midTime1_sub_stageTime 0
  have hlen2 := two_le_stageTime_succ_sub_midTime2 0
  have h01 := stageTime_lt_midTime1 0
  have h12 := midTime1_lt_midTime2 0
  have h23 := midTime2_lt_stageTime_succ 0
  rcases ht with ht0 | ht1
  · rw [bumpUnit_eq_zero_of_le hlen1 ht0,
      bumpUnit_eq_zero_of_le hlen2 (by linarith [stageTime_zero]), add_zero]
  · rw [bumpUnit_eq_zero_of_ge hlen1 (by linarith),
      bumpUnit_eq_zero_of_ge hlen2 ht1, add_zero]

/-- Exterior vanishing for `potR (n + 1)`: vanishes for `t ≤ midTime1 n` and for
`stageTime (n + 2) ≤ t`. -/
theorem potR_succ_of_notMem (n : ℕ) {t : ℝ}
    (ht : t ≤ midTime1 n ∨ stageTime (n + 2) ≤ t) : potR (n + 1) t = 0 := by
  rw [potR_succ_def]
  have hl1 := two_le_midTime2_sub_midTime1 n
  have hl2 := two_le_midTime1_sub_stageTime (n + 1)
  have hl3 := two_le_stageTime_succ_sub_midTime2 (n + 1)
  have o1 := midTime1_lt_midTime2 n
  have o2 := midTime2_lt_stageTime_succ n
  have o3 := stageTime_lt_midTime1 (n + 1)
  have o4 := midTime1_lt_midTime2 (n + 1)
  have o5 := midTime2_lt_stageTime_succ (n + 1)
  rcases ht with hle | hge
  · rw [bumpUnit_eq_zero_of_le hl1 hle, bumpUnit_eq_zero_of_le hl2 (by linarith),
      bumpUnit_eq_zero_of_le hl3 (by linarith), add_zero, add_zero]
  · rw [bumpUnit_eq_zero_of_ge hl1 (by linarith), bumpUnit_eq_zero_of_ge hl2 (by linarith),
      bumpUnit_eq_zero_of_ge hl3 hge, add_zero, add_zero]

/-- Every iterated derivative of `potR 0` vanishes outside
`(0, midTime1 0) ∪ (midTime2 0, stageTime 1)`. -/
theorem iteratedDeriv_potR_zero_eq_zero (m : ℕ) {t : ℝ}
    (ht1 : t ∉ Ioo (0 : ℝ) (midTime1 0)) (ht2 : t ∉ Ioo (midTime2 0) (stageTime 1)) :
    iteratedDeriv m (potR 0) t = 0 := by
  let b1 := bumpUnit 0 (midTime1 0) ((7 * Real.pi / (2 * Real.sqrt 2)) * betaSeq 0)
  let b2 := bumpUnit (midTime2 0) (stageTime 1) ((2 * Real.pi / Real.sqrt 2) * betaSeq 0)
  have h1 : ContDiff ℝ (⊤ : ℕ∞) b1 := contDiff_bumpUnit _ _ _
  have h2 : ContDiff ℝ (⊤ : ℕ∞) b2 := contDiff_bumpUnit _ _ _
  have hlen1 : 2 ≤ midTime1 0 - 0 := by simpa using two_le_midTime1_sub_stageTime 0
  have hfun : potR 0 = b1 + b2 := rfl
  rw [hfun, iteratedDeriv_add (h1.contDiffAt.of_le (by simp)) (h2.contDiffAt.of_le (by simp)),
    iteratedDeriv_bumpUnit_eq_zero_of_notMem_Ioo hlen1 m _ ht1,
    iteratedDeriv_bumpUnit_eq_zero_of_notMem_Ioo (two_le_stageTime_succ_sub_midTime2 0) m _ ht2,
    add_zero]

private lemma iteratedDeriv_potR_succ_eq (n m : ℕ) (t : ℝ) :
    iteratedDeriv m (potR (n + 1)) t =
      iteratedDeriv m (bumpUnit (midTime1 n) (midTime2 n)
        ((Real.pi / Real.sqrt 2) * betaSeq (n + 1))) t +
      iteratedDeriv m (bumpUnit (stageTime (n + 1)) (midTime1 (n + 1))
        ((7 * Real.pi / (2 * Real.sqrt 2)) * betaSeq (n + 1))) t +
      iteratedDeriv m (bumpUnit (midTime2 (n + 1)) (stageTime (n + 2))
        ((2 * Real.pi / Real.sqrt 2) * betaSeq (n + 1))) t := by
  let b1 := bumpUnit (midTime1 n) (midTime2 n) ((Real.pi / Real.sqrt 2) * betaSeq (n + 1))
  let b2 := bumpUnit (stageTime (n + 1)) (midTime1 (n + 1))
    ((7 * Real.pi / (2 * Real.sqrt 2)) * betaSeq (n + 1))
  let b3 := bumpUnit (midTime2 (n + 1)) (stageTime (n + 2))
    ((2 * Real.pi / Real.sqrt 2) * betaSeq (n + 1))
  have hc1 : ContDiff ℝ (⊤ : ℕ∞) b1 := contDiff_bumpUnit _ _ _
  have hc2 : ContDiff ℝ (⊤ : ℕ∞) b2 := contDiff_bumpUnit _ _ _
  have hc3 : ContDiff ℝ (⊤ : ℕ∞) b3 := contDiff_bumpUnit _ _ _
  have hfun : potR (n + 1) = (fun x ↦ b1 x + b2 x) + b3 := rfl
  have hadd12 : iteratedDeriv m (fun x ↦ b1 x + b2 x) t =
      iteratedDeriv m b1 t + iteratedDeriv m b2 t :=
    iteratedDeriv_add (hc1.contDiffAt.of_le (by simp)) (hc2.contDiffAt.of_le (by simp))
  rw [hfun, iteratedDeriv_add ((hc1.add hc2).contDiffAt.of_le (by simp))
    (hc3.contDiffAt.of_le (by simp)), hadd12]

/-- Every iterated derivative of `potR (n + 1)` vanishes outside its three open active substeps. -/
theorem iteratedDeriv_potR_succ_eq_zero (n m : ℕ) {t : ℝ}
    (ht1 : t ∉ Ioo (midTime1 n) (midTime2 n))
    (ht2 : t ∉ Ioo (stageTime (n + 1)) (midTime1 (n + 1)))
    (ht3 : t ∉ Ioo (midTime2 (n + 1)) (stageTime (n + 2))) :
    iteratedDeriv m (potR (n + 1)) t = 0 := by
  rw [iteratedDeriv_potR_succ_eq n m t,
    iteratedDeriv_bumpUnit_eq_zero_of_notMem_Ioo (two_le_midTime2_sub_midTime1 n) m _ ht1,
    iteratedDeriv_bumpUnit_eq_zero_of_notMem_Ioo (two_le_midTime1_sub_stageTime (n + 1)) m _ ht2,
    iteratedDeriv_bumpUnit_eq_zero_of_notMem_Ioo (two_le_stageTime_succ_sub_midTime2 (n + 1))
      m _ ht3,
    add_zero, add_zero]

/-- On Substep 1 `[stageTime n, midTime1 n]`, `potR n` equals its Substep 1 single bump. -/
theorem potR_eq_on_substep1 (n : ℕ) {t : ℝ}
    (ht1 : stageTime n ≤ t) (ht2 : t ≤ midTime1 n) :
    potR n t = bumpUnit (stageTime n) (midTime1 n)
      ((7 * Real.pi / (2 * Real.sqrt 2)) * betaSeq n) t := by
  cases n with
  | zero =>
      rw [potR_zero_def, stageTime_zero]
      have h0 : bumpUnit (midTime2 0) (stageTime 1)
          ((2 * Real.pi / Real.sqrt 2) * betaSeq 0) t = 0 :=
        bumpUnit_eq_zero_of_le (two_le_stageTime_succ_sub_midTime2 0)
          (ht2.trans (midTime1_lt_midTime2 0).le)
      rw [h0, add_zero]
  | succ m =>
      rw [potR_succ_def]
      have h1 : bumpUnit (midTime1 m) (midTime2 m)
          ((Real.pi / Real.sqrt 2) * betaSeq (m + 1)) t = 0 :=
        bumpUnit_eq_zero_of_ge (two_le_midTime2_sub_midTime1 m)
          ((midTime2_lt_stageTime_succ m).le.trans ht1)
      have h3 : bumpUnit (midTime2 (m + 1)) (stageTime (m + 2))
          ((2 * Real.pi / Real.sqrt 2) * betaSeq (m + 1)) t = 0 :=
        bumpUnit_eq_zero_of_le (two_le_stageTime_succ_sub_midTime2 (m + 1))
          (ht2.trans (midTime1_lt_midTime2 (m + 1)).le)
      rw [h1, h3, zero_add, add_zero]

/-- On `t ≤ midTime2 n` (in particular on Substep 2 `[midTime1 n, midTime2 n]`), `potR (n + 1)`
equals its Substep 2 single bump. -/
theorem potR_succ_eq_on_substep2 (n : ℕ) {t : ℝ} (ht2 : t ≤ midTime2 n) :
    potR (n + 1) t =
      bumpUnit (midTime1 n) (midTime2 n) ((Real.pi / Real.sqrt 2) * betaSeq (n + 1)) t := by
  rw [potR_succ_def]
  have h2 : bumpUnit (stageTime (n + 1)) (midTime1 (n + 1))
      ((7 * Real.pi / (2 * Real.sqrt 2)) * betaSeq (n + 1)) t = 0 :=
    bumpUnit_eq_zero_of_le (two_le_midTime1_sub_stageTime (n + 1))
      (ht2.trans (midTime2_lt_stageTime_succ n).le)
  have h3 : bumpUnit (midTime2 (n + 1)) (stageTime (n + 2))
      ((2 * Real.pi / Real.sqrt 2) * betaSeq (n + 1)) t = 0 :=
    bumpUnit_eq_zero_of_le (two_le_stageTime_succ_sub_midTime2 (n + 1))
      (ht2.trans <| (midTime2_lt_stageTime_succ n).le.trans <|
        (stageTime_lt_midTime1 (n + 1)).le.trans (midTime1_lt_midTime2 (n + 1)).le)
  rw [h2, h3, add_zero, add_zero]

/-- On `midTime2 n ≤ t` (in particular on Substep 3 `[midTime2 n, stageTime (n + 1)]`), `potR n`
equals its Substep 3 single bump. -/
theorem potR_eq_on_substep3 (n : ℕ) {t : ℝ} (ht1 : midTime2 n ≤ t) :
    potR n t = bumpUnit (midTime2 n) (stageTime (n + 1))
      ((2 * Real.pi / Real.sqrt 2) * betaSeq n) t := by
  cases n with
  | zero =>
      rw [potR_zero_def]
      have h1 : bumpUnit 0 (midTime1 0) ((7 * Real.pi / (2 * Real.sqrt 2)) * betaSeq 0) t = 0 :=
        bumpUnit_eq_zero_of_ge (by simpa using two_le_midTime1_sub_stageTime 0)
          ((midTime1_lt_midTime2 0).le.trans ht1)
      rw [h1, zero_add]
  | succ m =>
      rw [potR_succ_def]
      have h1 : bumpUnit (midTime1 m) (midTime2 m)
          ((Real.pi / Real.sqrt 2) * betaSeq (m + 1)) t = 0 :=
        bumpUnit_eq_zero_of_ge (two_le_midTime2_sub_midTime1 m)
          (((midTime2_lt_stageTime_succ m).le.trans (stageTime_lt_midTime1 (m + 1)).le).trans
            ((midTime1_lt_midTime2 (m + 1)).le.trans ht1))
      have h2 : bumpUnit (stageTime (m + 1)) (midTime1 (m + 1))
          ((7 * Real.pi / (2 * Real.sqrt 2)) * betaSeq (m + 1)) t = 0 :=
        bumpUnit_eq_zero_of_ge (two_le_midTime1_sub_stageTime (m + 1))
          ((midTime1_lt_midTime2 (m + 1)).le.trans ht1)
      rw [h1, h2, add_zero, zero_add]

/-- Exact integral of `potR n` on `[stageTime n, midTime1 n]`: `7π / (4√2)`. -/
theorem integral_potR_substep1 (n : ℕ) :
    ∫ t in (stageTime n)..(midTime1 n), potR n t =
      7 * Real.pi / (4 * Real.sqrt 2) := by
  have hcongr : EqOn (potR n)
      (bumpUnit (stageTime n) (midTime1 n)
        ((7 * Real.pi / (2 * Real.sqrt 2)) * betaSeq n))
      (uIcc (stageTime n) (midTime1 n)) := by
    rw [uIcc_of_le (stageTime_lt_midTime1 n).le]
    intro t ht
    exact potR_eq_on_substep1 n ht.1 ht.2
  rw [intervalIntegral.integral_congr hcongr,
    integral_bumpUnit (two_le_midTime1_sub_stageTime n)]
  have hd : midTime1 n - stageTime n - 1 = 1 + holdTime n := by
    rw [midTime1_def]; ring
  rw [hd, one_add_holdTime n]
  have hb := (betaSeq_pos n).ne'
  have hs2 : Real.sqrt 2 ≠ 0 := by positivity
  field_simp; norm_num

/-- Exact integral of `potR (n + 1)` on `[midTime1 n, midTime2 n]`:
`π / (2√2)` (Move 2 on Substep 2 of Stage `n`). -/
theorem integral_potR_succ_substep2 (n : ℕ) :
    ∫ t in (midTime1 n)..(midTime2 n), potR (n + 1) t = Real.pi / (2 * Real.sqrt 2) := by
  have hcongr : EqOn (potR (n + 1))
      (bumpUnit (midTime1 n) (midTime2 n) ((Real.pi / Real.sqrt 2) * betaSeq (n + 1)))
      (uIcc (midTime1 n) (midTime2 n)) := by
    rw [uIcc_of_le (midTime1_lt_midTime2 n).le]
    intro t ht
    exact potR_succ_eq_on_substep2 n ht.2
  rw [intervalIntegral.integral_congr hcongr,
    integral_bumpUnit (two_le_midTime2_sub_midTime1 n)]
  have hd : midTime2 n - midTime1 n - 1 = 1 + holdTime (n + 1) := by
    rw [midTime2_def, midTime1_def]; ring
  rw [hd, one_add_holdTime (n + 1)]
  have hb := (betaSeq_pos (n + 1)).ne'
  have hs2 : Real.sqrt 2 ≠ 0 := by positivity
  field_simp

/-- Exact integral of `potR n` on `[midTime2 n, stageTime (n + 1)]`:
`π / √2` (Move 3 on Substep 3 of Stage `n`). -/
theorem integral_potR_substep3 (n : ℕ) :
    ∫ t in (midTime2 n)..(stageTime (n + 1)), potR n t = Real.pi / Real.sqrt 2 := by
  have hcongr : EqOn (potR n)
      (bumpUnit (midTime2 n) (stageTime (n + 1)) ((2 * Real.pi / Real.sqrt 2) * betaSeq n))
      (uIcc (midTime2 n) (stageTime (n + 1))) := by
    rw [uIcc_of_le (midTime2_lt_stageTime_succ n).le]
    intro t ht
    exact potR_eq_on_substep3 n ht.1
  rw [intervalIntegral.integral_congr hcongr,
    integral_bumpUnit (two_le_stageTime_succ_sub_midTime2 n)]
  have hd : stageTime (n + 1) - midTime2 n - 1 = 1 + holdTime n := by
    rw [stageTime_succ, midTime2_def]; ring
  rw [hd, one_add_holdTime n]
  have hb := (betaSeq_pos n).ne'
  have hs2 : Real.sqrt 2 ≠ 0 := by positivity
  field_simp

/-- Uniform $k$-independent upper bound `13 * Real.pi / (4 * Real.sqrt 2)` on the integral of
`potR k + potR (k + 1)` over `[stageTime k, stageTime (k + 1)]`. -/
theorem integral_potR_add_succ_stage (k : ℕ) :
    ∫ t in (stageTime k)..(stageTime (k + 1)), (potR k t + potR (k + 1) t) ≤
      13 * Real.pi / (4 * Real.sqrt 2) := by
  have hi : ∀ j u v, IntervalIntegrable (potR j) volume u v :=
    fun j u v ↦ (continuous_potR j).intervalIntegrable u v
  rw [intervalIntegral.integral_add (hi k _ _) (hi (k + 1) _ _)]
  have hk_split : (∫ t in (stageTime k)..(stageTime (k + 1)), potR k t) =
      (∫ t in (stageTime k)..(midTime1 k), potR k t) +
      (∫ t in (midTime1 k)..(midTime2 k), potR k t) +
      (∫ t in (midTime2 k)..(stageTime (k + 1)), potR k t) := by
    have h12 := intervalIntegral.integral_add_adjacent_intervals
      (hi k (stageTime k) (midTime1 k)) (hi k (midTime1 k) (midTime2 k))
    have h123 := intervalIntegral.integral_add_adjacent_intervals
      (hi k (stageTime k) (midTime2 k)) (hi k (midTime2 k) (stageTime (k + 1)))
    linarith
  have hk1_split : (∫ t in (stageTime k)..(stageTime (k + 1)), potR (k + 1) t) =
      (∫ t in (stageTime k)..(midTime1 k), potR (k + 1) t) +
      (∫ t in (midTime1 k)..(midTime2 k), potR (k + 1) t) +
      (∫ t in (midTime2 k)..(stageTime (k + 1)), potR (k + 1) t) := by
    have h12 := intervalIntegral.integral_add_adjacent_intervals
      (hi (k + 1) (stageTime k) (midTime1 k)) (hi (k + 1) (midTime1 k) (midTime2 k))
    have h123 := intervalIntegral.integral_add_adjacent_intervals
      (hi (k + 1) (stageTime k) (midTime2 k)) (hi (k + 1) (midTime2 k) (stageTime (k + 1)))
    linarith
  have hk_mid_zero : (∫ t in (midTime1 k)..(midTime2 k), potR k t) = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ ↦ 0) fun t ht ↦ ?_,
      intervalIntegral.integral_zero]
    rw [uIcc_of_le (midTime1_lt_midTime2 k).le] at ht
    cases k with
    | zero =>
        rw [potR_zero_def,
          bumpUnit_eq_zero_of_ge (by simpa using two_le_midTime1_sub_stageTime 0) ht.1,
          bumpUnit_eq_zero_of_le (two_le_stageTime_succ_sub_midTime2 0) ht.2, add_zero]
    | succ m =>
        rw [potR_succ_def,
          bumpUnit_eq_zero_of_ge (two_le_midTime2_sub_midTime1 m)
            (((midTime2_lt_stageTime_succ m).le.trans (stageTime_lt_midTime1 (m + 1)).le).trans
              ht.1),
          bumpUnit_eq_zero_of_ge (two_le_midTime1_sub_stageTime (m + 1)) ht.1,
          bumpUnit_eq_zero_of_le (two_le_stageTime_succ_sub_midTime2 (m + 1)) ht.2,
          add_zero, add_zero]
  have hk1_s1_zero : (∫ t in (stageTime k)..(midTime1 k), potR (k + 1) t) = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ ↦ 0) fun t ht ↦ ?_,
      intervalIntegral.integral_zero]
    rw [uIcc_of_le (stageTime_lt_midTime1 k).le] at ht
    exact potR_succ_of_notMem k (Or.inl ht.2)
  have hk1_s3_zero : (∫ t in (midTime2 k)..(stageTime (k + 1)), potR (k + 1) t) = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ ↦ 0) fun t ht ↦ ?_,
      intervalIntegral.integral_zero]
    rw [uIcc_of_le (midTime2_lt_stageTime_succ k).le] at ht
    rw [potR_succ_def,
      bumpUnit_eq_zero_of_ge (two_le_midTime2_sub_midTime1 k) ht.1,
      bumpUnit_eq_zero_of_le (two_le_midTime1_sub_stageTime (k + 1)) ht.2,
      bumpUnit_eq_zero_of_le (two_le_stageTime_succ_sub_midTime2 (k + 1))
        (ht.2.trans ((stageTime_lt_midTime1 (k + 1)).le.trans (midTime1_lt_midTime2 (k + 1)).le)),
      add_zero, add_zero]
  rw [hk_split, hk1_split, hk_mid_zero, hk1_s1_zero, hk1_s3_zero,
    integral_potR_substep1 k, integral_potR_succ_substep2 k, integral_potR_substep3 k]
  have heq : (7 * Real.pi / (4 * Real.sqrt 2) + 0 + Real.pi / Real.sqrt 2) +
      (0 + Real.pi / (2 * Real.sqrt 2) + 0) = 13 * Real.pi / (4 * Real.sqrt 2) := by ring
  exact heq.le

private theorem pi_div_sqrt_two_le : Real.pi / Real.sqrt 2 ≤ (315 : ℝ) / 141 := by
  have hpi : Real.pi < (315 : ℝ) / 100 := by
    have h := Real.pi_lt_d2
    norm_num at h ⊢
    exact h
  have hs2 : (141 : ℝ) / 100 ≤ Real.sqrt 2 := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  calc Real.pi / Real.sqrt 2 ≤ ((315 : ℝ) / 100) / ((141 : ℝ) / 100) :=
        div_le_div₀ (by norm_num) hpi.le (by norm_num) hs2
    _ = 315 / 141 := by norm_num

/-- Uniform derivative bound for `potR k`:
`|iteratedDeriv m (potR k) t| ≤ 16 * bumpDerivConst m * betaSeq k`. -/
theorem abs_iteratedDeriv_potR_le (m k : ℕ) (t : ℝ) :
    |iteratedDeriv m (potR k) t| ≤ 16 * bumpDerivConst m * betaSeq k := by
  have hdiv := pi_div_sqrt_two_le
  cases k with
  | zero =>
      let b1 := bumpUnit 0 (midTime1 0) ((7 * Real.pi / (2 * Real.sqrt 2)) * betaSeq 0)
      let b2 := bumpUnit (midTime2 0) (stageTime 1) ((2 * Real.pi / Real.sqrt 2) * betaSeq 0)
      have hc1 : ContDiff ℝ (⊤ : ℕ∞) b1 := contDiff_bumpUnit _ _ _
      have hc2 : ContDiff ℝ (⊤ : ℕ∞) b2 := contDiff_bumpUnit _ _ _
      have hfun : potR 0 = b1 + b2 := rfl
      rw [hfun, iteratedDeriv_add (hc1.contDiffAt.of_le (by simp)) (hc2.contDiffAt.of_le (by simp))]
      have hb1 := abs_iteratedDeriv_bumpUnit_le m 0 (midTime1 0)
        ((7 * Real.pi / (2 * Real.sqrt 2)) * betaSeq 0) t
      have hb2 := abs_iteratedDeriv_bumpUnit_le m (midTime2 0) (stageTime 1)
        ((2 * Real.pi / Real.sqrt 2) * betaSeq 0) t
      rw [abs_of_nonneg (mul_nonneg (by positivity) (betaSeq_nonneg 0))] at hb1
      rw [abs_of_nonneg (mul_nonneg (by positivity) (betaSeq_nonneg 0))] at hb2
      have hcoef : 7 * Real.pi / (2 * Real.sqrt 2) + 2 * Real.pi / Real.sqrt 2 ≤ 16 := by
        have : 7 * Real.pi / (2 * Real.sqrt 2) + 2 * Real.pi / Real.sqrt 2 =
            (11 / 2 : ℝ) * (Real.pi / Real.sqrt 2) := by ring
        linarith
      have hsum : |iteratedDeriv m b1 t + iteratedDeriv m b2 t| ≤
          bumpDerivConst m *
            ((7 * Real.pi / (2 * Real.sqrt 2) + 2 * Real.pi / Real.sqrt 2) * betaSeq 0) := by
        linarith [abs_add_le (iteratedDeriv m b1 t) (iteratedDeriv m b2 t)]
      calc |iteratedDeriv m b1 t + iteratedDeriv m b2 t|
          ≤ bumpDerivConst m *
              ((7 * Real.pi / (2 * Real.sqrt 2) + 2 * Real.pi / Real.sqrt 2) * betaSeq 0) := hsum
        _ ≤ bumpDerivConst m * (16 * betaSeq 0) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hcoef (betaSeq_nonneg 0)) (bumpDerivConst_nonneg m)
        _ = 16 * bumpDerivConst m * betaSeq 0 := by ring
  | succ n =>
      rw [iteratedDeriv_potR_succ_eq n m t]
      have hb1 := abs_iteratedDeriv_bumpUnit_le m (midTime1 n) (midTime2 n)
        ((Real.pi / Real.sqrt 2) * betaSeq (n + 1)) t
      have hb2 := abs_iteratedDeriv_bumpUnit_le m (stageTime (n + 1)) (midTime1 (n + 1))
        ((7 * Real.pi / (2 * Real.sqrt 2)) * betaSeq (n + 1)) t
      have hb3 := abs_iteratedDeriv_bumpUnit_le m (midTime2 (n + 1)) (stageTime (n + 2))
        ((2 * Real.pi / Real.sqrt 2) * betaSeq (n + 1)) t
      rw [abs_of_nonneg (mul_nonneg (by positivity) (betaSeq_nonneg (n + 1)))] at hb1 hb2 hb3
      have hcoef16 : Real.pi / Real.sqrt 2 + 7 * Real.pi / (2 * Real.sqrt 2) +
          2 * Real.pi / Real.sqrt 2 ≤ 16 := by
        have : Real.pi / Real.sqrt 2 + 7 * Real.pi / (2 * Real.sqrt 2) +
            2 * Real.pi / Real.sqrt 2 = (13 / 2 : ℝ) * (Real.pi / Real.sqrt 2) := by ring
        linarith
      have htri : |iteratedDeriv m (bumpUnit (midTime1 n) (midTime2 n)
              ((Real.pi / Real.sqrt 2) * betaSeq (n + 1))) t +
            iteratedDeriv m (bumpUnit (stageTime (n + 1)) (midTime1 (n + 1))
              ((7 * Real.pi / (2 * Real.sqrt 2)) * betaSeq (n + 1))) t +
            iteratedDeriv m (bumpUnit (midTime2 (n + 1)) (stageTime (n + 2))
              ((2 * Real.pi / Real.sqrt 2) * betaSeq (n + 1))) t| ≤
          bumpDerivConst m * ((Real.pi / Real.sqrt 2 + 7 * Real.pi / (2 * Real.sqrt 2) +
            2 * Real.pi / Real.sqrt 2) * betaSeq (n + 1)) := by
        have h12 := abs_add_le
          (iteratedDeriv m (bumpUnit (midTime1 n) (midTime2 n)
            ((Real.pi / Real.sqrt 2) * betaSeq (n + 1))) t)
          (iteratedDeriv m (bumpUnit (stageTime (n + 1)) (midTime1 (n + 1))
            ((7 * Real.pi / (2 * Real.sqrt 2)) * betaSeq (n + 1))) t)
        have h123 := abs_add_le
          (iteratedDeriv m (bumpUnit (midTime1 n) (midTime2 n)
            ((Real.pi / Real.sqrt 2) * betaSeq (n + 1))) t +
          iteratedDeriv m (bumpUnit (stageTime (n + 1)) (midTime1 (n + 1))
            ((7 * Real.pi / (2 * Real.sqrt 2)) * betaSeq (n + 1))) t)
          (iteratedDeriv m (bumpUnit (midTime2 (n + 1)) (stageTime (n + 2))
            ((2 * Real.pi / Real.sqrt 2) * betaSeq (n + 1))) t)
        linarith
      calc _ ≤ bumpDerivConst m * ((Real.pi / Real.sqrt 2 + 7 * Real.pi / (2 * Real.sqrt 2) +
              2 * Real.pi / Real.sqrt 2) * betaSeq (n + 1)) := htri
        _ ≤ bumpDerivConst m * (16 * betaSeq (n + 1)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hcoef16 (betaSeq_nonneg (n + 1)))
              (bumpDerivConst_nonneg m)
        _ = 16 * bumpDerivConst m * betaSeq (n + 1) := by ring

/-- Pointwise bound `potR k t ≤ 8 * betaSeq k`. -/
theorem potR_le (k : ℕ) (t : ℝ) : potR k t ≤ 8 * betaSeq k := by
  have hdiv := pi_div_sqrt_two_le
  cases k with
  | zero =>
      rw [potR_zero_def]
      by_cases ht : t ≤ midTime1 0
      · have h0 : bumpUnit (midTime2 0) (stageTime 1)
            ((2 * Real.pi / Real.sqrt 2) * betaSeq 0) t = 0 :=
          bumpUnit_eq_zero_of_le (two_le_stageTime_succ_sub_midTime2 0)
            (ht.trans (midTime1_lt_midTime2 0).le)
        rw [h0, add_zero]
        have hc : 7 * Real.pi / (2 * Real.sqrt 2) ≤ 8 := by
          have : 7 * Real.pi / (2 * Real.sqrt 2) =
              (7 / 2 : ℝ) * (Real.pi / Real.sqrt 2) := by ring
          linarith
        exact (bumpUnit_le (by simpa using two_le_midTime1_sub_stageTime 0)
          (mul_nonneg (by positivity) (betaSeq_nonneg 0)) t).trans
          (mul_le_mul_of_nonneg_right hc (betaSeq_nonneg 0))
      · have h0 : bumpUnit 0 (midTime1 0)
            ((7 * Real.pi / (2 * Real.sqrt 2)) * betaSeq 0) t = 0 :=
          bumpUnit_eq_zero_of_ge (by simpa using two_le_midTime1_sub_stageTime 0) (le_of_not_ge ht)
        rw [h0, zero_add]
        have h2 : 2 * Real.pi / Real.sqrt 2 ≤ 8 := by
          have : 2 * Real.pi / Real.sqrt 2 = 2 * (Real.pi / Real.sqrt 2) := by ring
          linarith
        exact (bumpUnit_le (two_le_stageTime_succ_sub_midTime2 0)
          (mul_nonneg (by positivity) (betaSeq_nonneg 0)) t).trans
          (mul_le_mul_of_nonneg_right h2 (betaSeq_nonneg 0))
  | succ n =>
      rw [potR_succ_def]
      by_cases ht1 : t ≤ midTime2 n
      · have hb2 : bumpUnit (stageTime (n + 1)) (midTime1 (n + 1))
            ((7 * Real.pi / (2 * Real.sqrt 2)) * betaSeq (n + 1)) t = 0 :=
          bumpUnit_eq_zero_of_le (two_le_midTime1_sub_stageTime (n + 1))
            (ht1.trans (midTime2_lt_stageTime_succ n).le)
        have hb3 : bumpUnit (midTime2 (n + 1)) (stageTime (n + 2))
            ((2 * Real.pi / Real.sqrt 2) * betaSeq (n + 1)) t = 0 :=
          bumpUnit_eq_zero_of_le (two_le_stageTime_succ_sub_midTime2 (n + 1))
            (ht1.trans <| (midTime2_lt_stageTime_succ n).le.trans <|
              (stageTime_lt_midTime1 (n + 1)).le.trans (midTime1_lt_midTime2 (n + 1)).le)
        rw [hb2, hb3, add_zero, add_zero]
        have hc : Real.pi / Real.sqrt 2 ≤ 8 := by linarith
        exact (bumpUnit_le (two_le_midTime2_sub_midTime1 n)
          (mul_nonneg (by positivity) (betaSeq_nonneg (n + 1))) t).trans
          (mul_le_mul_of_nonneg_right hc (betaSeq_nonneg (n + 1)))
      · have hb1 : bumpUnit (midTime1 n) (midTime2 n)
            ((Real.pi / Real.sqrt 2) * betaSeq (n + 1)) t = 0 :=
          bumpUnit_eq_zero_of_ge (two_le_midTime2_sub_midTime1 n) (le_of_not_ge ht1)
        by_cases ht2 : t ≤ midTime1 (n + 1)
        · have hb3 : bumpUnit (midTime2 (n + 1)) (stageTime (n + 2))
              ((2 * Real.pi / Real.sqrt 2) * betaSeq (n + 1)) t = 0 :=
            bumpUnit_eq_zero_of_le (two_le_stageTime_succ_sub_midTime2 (n + 1))
              (ht2.trans (midTime1_lt_midTime2 (n + 1)).le)
          rw [hb1, hb3, zero_add, add_zero]
          have hc : 7 * Real.pi / (2 * Real.sqrt 2) ≤ 8 := by
            have h : 7 * Real.pi / (2 * Real.sqrt 2) =
                (7 / 2 : ℝ) * (Real.pi / Real.sqrt 2) := by ring
            linarith
          exact (bumpUnit_le (two_le_midTime1_sub_stageTime (n + 1))
            (mul_nonneg (by positivity) (betaSeq_nonneg (n + 1))) t).trans
            (mul_le_mul_of_nonneg_right hc (betaSeq_nonneg (n + 1)))
        · have hb2 : bumpUnit (stageTime (n + 1)) (midTime1 (n + 1))
              ((7 * Real.pi / (2 * Real.sqrt 2)) * betaSeq (n + 1)) t = 0 :=
            bumpUnit_eq_zero_of_ge (two_le_midTime1_sub_stageTime (n + 1)) (le_of_not_ge ht2)
          rw [hb1, hb2, add_zero, zero_add]
          have hc : 2 * Real.pi / Real.sqrt 2 ≤ 8 := by
            have : 2 * Real.pi / Real.sqrt 2 = 2 * (Real.pi / Real.sqrt 2) := by ring
            linarith
          exact (bumpUnit_le (two_le_stageTime_succ_sub_midTime2 (n + 1))
            (mul_nonneg (by positivity) (betaSeq_nonneg (n + 1))) t).trans
            (mul_le_mul_of_nonneg_right hc (betaSeq_nonneg (n + 1)))

/-- Total-variation / $L^1$ bound on `deriv (potR k)` over `[c, d]` (`c ≤ d`):
`∫ t in c..d, |deriv (potR k) t| ≤ 30 * betaSeq k`. -/
theorem integral_abs_deriv_potR_le (k : ℕ) {c d : ℝ} (hcd : c ≤ d) :
    ∫ t in c..d, |deriv (potR k) t| ≤ 30 * betaSeq k := by
  have hdiv := pi_div_sqrt_two_le
  cases k with
  | zero =>
      let b1 := bumpUnit 0 (midTime1 0) ((7 * Real.pi / (2 * Real.sqrt 2)) * betaSeq 0)
      let b2 := bumpUnit (midTime2 0) (stageTime 1) ((2 * Real.pi / Real.sqrt 2) * betaSeq 0)
      have hc1 : ContDiff ℝ 1 b1 := contDiff_bumpUnit _ _ _
      have hc2 : ContDiff ℝ 1 b2 := contDiff_bumpUnit _ _ _
      have hi1 : IntervalIntegrable (fun t ↦ |deriv b1 t|) volume c d :=
        (hc1.continuous_deriv le_rfl).abs.intervalIntegrable c d
      have hi2 : IntervalIntegrable (fun t ↦ |deriv b2 t|) volume c d :=
        (hc2.continuous_deriv le_rfl).abs.intervalIntegrable c d
      have hi0 : IntervalIntegrable (fun t ↦ |deriv (potR 0) t|) volume c d :=
        ((contDiff_potR 0 (n := 1)).continuous_deriv le_rfl).abs.intervalIntegrable c d
      have hpt : ∀ t, |deriv (potR 0) t| ≤ |deriv b1 t| + |deriv b2 t| := fun t ↦ by
        have hd : deriv (potR 0) t = deriv b1 t + deriv b2 t :=
          ((hc1.differentiable one_ne_zero t).hasDerivAt.add
            (hc2.differentiable one_ne_zero t).hasDerivAt).deriv
        rw [hd]; exact abs_add_le _ _
      have h1 := integral_abs_deriv_bumpUnit_le 0 (midTime1 0)
        ((7 * Real.pi / (2 * Real.sqrt 2)) * betaSeq 0) hcd
      have h2 := integral_abs_deriv_bumpUnit_le (midTime2 0) (stageTime 1)
        ((2 * Real.pi / Real.sqrt 2) * betaSeq 0) hcd
      rw [abs_of_nonneg (mul_nonneg (by positivity) (betaSeq_nonneg 0))] at h1
      rw [abs_of_nonneg (mul_nonneg (by positivity) (betaSeq_nonneg 0))] at h2
      have hcoef :
          2 * (7 * Real.pi / (2 * Real.sqrt 2)) + 2 * (2 * Real.pi / Real.sqrt 2) ≤ 30 := by
        have : 2 * (7 * Real.pi / (2 * Real.sqrt 2)) + 2 * (2 * Real.pi / Real.sqrt 2) =
            11 * (Real.pi / Real.sqrt 2) := by ring
        linarith
      calc ∫ t in c..d, |deriv (potR 0) t|
          ≤ ∫ t in c..d, (|deriv b1 t| + |deriv b2 t|) :=
            intervalIntegral.integral_mono_on hcd hi0 (hi1.add hi2) fun t _ ↦ hpt t
        _ = (∫ t in c..d, |deriv b1 t|) + (∫ t in c..d, |deriv b2 t|) :=
            intervalIntegral.integral_add hi1 hi2
        _ ≤ 2 * ((7 * Real.pi / (2 * Real.sqrt 2)) * betaSeq 0) +
              2 * ((2 * Real.pi / Real.sqrt 2) * betaSeq 0) := add_le_add h1 h2
        _ = (2 * (7 * Real.pi / (2 * Real.sqrt 2)) + 2 * (2 * Real.pi / Real.sqrt 2)) *
              betaSeq 0 := by ring
        _ ≤ 30 * betaSeq 0 := mul_le_mul_of_nonneg_right hcoef (betaSeq_nonneg 0)
  | succ n =>
      let b1 := bumpUnit (midTime1 n) (midTime2 n) ((Real.pi / Real.sqrt 2) * betaSeq (n + 1))
      let b2 := bumpUnit (stageTime (n + 1)) (midTime1 (n + 1))
        ((7 * Real.pi / (2 * Real.sqrt 2)) * betaSeq (n + 1))
      let b3 := bumpUnit (midTime2 (n + 1)) (stageTime (n + 2))
        ((2 * Real.pi / Real.sqrt 2) * betaSeq (n + 1))
      have hc1 : ContDiff ℝ 1 b1 := contDiff_bumpUnit _ _ _
      have hc2 : ContDiff ℝ 1 b2 := contDiff_bumpUnit _ _ _
      have hc3 : ContDiff ℝ 1 b3 := contDiff_bumpUnit _ _ _
      have hi1 : IntervalIntegrable (fun t ↦ |deriv b1 t|) volume c d :=
        (hc1.continuous_deriv le_rfl).abs.intervalIntegrable c d
      have hi2 : IntervalIntegrable (fun t ↦ |deriv b2 t|) volume c d :=
        (hc2.continuous_deriv le_rfl).abs.intervalIntegrable c d
      have hi3 : IntervalIntegrable (fun t ↦ |deriv b3 t|) volume c d :=
        (hc3.continuous_deriv le_rfl).abs.intervalIntegrable c d
      have hiS : IntervalIntegrable (fun t ↦ |deriv (potR (n + 1)) t|) volume c d :=
        ((contDiff_potR (n + 1) (n := 1)).continuous_deriv le_rfl).abs.intervalIntegrable c d
      have hpt : ∀ t, |deriv (potR (n + 1)) t| ≤ |deriv b1 t| + |deriv b2 t| + |deriv b3 t| :=
        fun t ↦ by
          have hd : deriv (potR (n + 1)) t = deriv b1 t + deriv b2 t + deriv b3 t := by
            simp only [← iteratedDeriv_one]
            exact iteratedDeriv_potR_succ_eq n 1 t
          rw [hd]
          exact (abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _)
      have h1 := integral_abs_deriv_bumpUnit_le (midTime1 n) (midTime2 n)
        ((Real.pi / Real.sqrt 2) * betaSeq (n + 1)) hcd
      have h2 := integral_abs_deriv_bumpUnit_le (stageTime (n + 1)) (midTime1 (n + 1))
        ((7 * Real.pi / (2 * Real.sqrt 2)) * betaSeq (n + 1)) hcd
      have h3 := integral_abs_deriv_bumpUnit_le (midTime2 (n + 1)) (stageTime (n + 2))
        ((2 * Real.pi / Real.sqrt 2) * betaSeq (n + 1)) hcd
      rw [abs_of_nonneg (mul_nonneg (by positivity) (betaSeq_nonneg (n + 1)))] at h1
      rw [abs_of_nonneg (mul_nonneg (by positivity) (betaSeq_nonneg (n + 1)))] at h2
      rw [abs_of_nonneg (mul_nonneg (by positivity) (betaSeq_nonneg (n + 1)))] at h3
      have hcoef : 2 * (Real.pi / Real.sqrt 2) + 2 * (7 * Real.pi / (2 * Real.sqrt 2)) +
          2 * (2 * Real.pi / Real.sqrt 2) ≤ 30 := by
        have : 2 * (Real.pi / Real.sqrt 2) + 2 * (7 * Real.pi / (2 * Real.sqrt 2)) +
            2 * (2 * Real.pi / Real.sqrt 2) = 13 * (Real.pi / Real.sqrt 2) := by ring
        linarith
      calc ∫ t in c..d, |deriv (potR (n + 1)) t|
          ≤ ∫ t in c..d, (|deriv b1 t| + |deriv b2 t| + |deriv b3 t|) :=
            intervalIntegral.integral_mono_on hcd hiS ((hi1.add hi2).add hi3) fun t _ ↦ hpt t
        _ = (∫ t in c..d, |deriv b1 t|) + (∫ t in c..d, |deriv b2 t|) +
              (∫ t in c..d, |deriv b3 t|) := by
            rw [intervalIntegral.integral_add (hi1.add hi2) hi3,
              intervalIntegral.integral_add hi1 hi2]
        _ ≤ 2 * ((Real.pi / Real.sqrt 2) * betaSeq (n + 1)) +
              2 * ((7 * Real.pi / (2 * Real.sqrt 2)) * betaSeq (n + 1)) +
              2 * ((2 * Real.pi / Real.sqrt 2) * betaSeq (n + 1)) :=
            add_le_add (add_le_add h1 h2) h3
        _ = (2 * (Real.pi / Real.sqrt 2) + 2 * (7 * Real.pi / (2 * Real.sqrt 2)) +
              2 * (2 * Real.pi / Real.sqrt 2)) * betaSeq (n + 1) := by ring
        _ ≤ 30 * betaSeq (n + 1) := mul_le_mul_of_nonneg_right hcoef (betaSeq_nonneg (n + 1))

end Papers.arxiv_2305_15939
