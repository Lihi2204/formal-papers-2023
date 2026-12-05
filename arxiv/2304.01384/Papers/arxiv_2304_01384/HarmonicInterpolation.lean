module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amarjit Budhiraja, Adam Waterbury, Pavlos
   Zoubouloglou, "Large deviations for empirical measures of self-interacting Markov chains",
   arXiv:2304.01384, https://arxiv.org/abs/2304.01384, DOI:
   https://doi.org/10.1016/j.spa.2025.104640. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2304_01384.HarmonicTimeGrid

/-!
# Harmonic Piecewise-Linear Interpolation, Evolution, and Summation by Parts

Continuous piecewise-linear interpolation along the shifted harmonic time grid, forward and
time-reversed integral evolution identities, Lipschitz and discretization regularity bounds,
adjacent `stepIndex` summation-by-parts cancellation, macroscopic block-grid ratio asymptotics, and
Cesàro-to-harmonic summation-by-parts identities under standard Lean axioms, formalizing the
continuous-time interpolation infrastructure of Amarjit Budhiraja, Adam Waterbury, and Pavlos
Zoubouloglou, *"Large deviations for empirical measures of self-interacting Markov chains"*,
`arXiv:2304.01384`.

## Main declarations

- **Harmonic Piecewise-Linear Interpolation and Regularity** (`Papers.arxiv_2304_01384`):
  `harmonicInterp`, `harmonicTimeRev`, `lipschitzWith_harmonicInterp`,
  `continuous_harmonicInterp`, `continuous_harmonicTimeRev`, `lipschitzWith_harmonicTimeRev`,
  `norm_harmonicInterp_leftGridTime_sub_le`, `sSup_norm_harmonicInterp_leftGridTime_sub_le`,
  `norm_integral_harmonicInterp_leftGridTime_sub_le`.
- **Continuous-Time Integral Evolution and Summation-by-Parts Cancellation**:
  `harmonicInterp_eq_add_integral`, `harmonicInterp_sub_eq_sub_integral_add_integral`,
  `harmonicTimeRev_eq_sub_integral_add_integral`, `tendsto_integral_mul_sub_stepIndex_succ`.
- **Block-Grid Ratios and Cesàro-to-Harmonic Summation by Parts**:
  `tendsto_stepIndex_add_succ_div_stepIndex_add`, `tendsto_stepIndex_block_ratio`,
  `exp_sub_add_le_two_add`, `tendsto_stepIndex_add_sub_atTop`,
  `tendsto_stepIndex_block_sub_atTop`, `cesaroShiftAvg`, `cesaroShiftAvg_succ_sub`,
  `cesaroShiftAvg_eq_add_sum`, `sum_inv_smul_eq_cesaroShiftAvg`,
  `sum_Ico_inv_smul_succ_eq_cesaroShiftAvg`, `norm_cesaroShiftAvg_le`,
  `norm_sum_Ico_inv_smul_succ_le`.

## Source correspondence

- Harmonic piecewise-linear interpolation `\eqref{eq:411}`, integral evolution `\eqref{eq:522}`,
  and time-reversed trajectory `\eqref{eq:timrev}`
  (`main.tex:504-639`).
- Discretization error bounds `\eqref{eq:weaklimitleqn3}`, `\eqref{eq:tanbd}` and adjacent
  `stepIndex` summation-by-parts limit `\eqref{eq:1126n}`
  (`main.tex:820-981`).
- Block-grid ratio and step-count limits `\eqref{eq:2479ab}`, `\eqref{eq:2558mepsic}` and
  Cesàro-to-harmonic summation-by-parts identities `\eqref{eq:2508bb}`, `\eqref{eq:2569aabb}`
  (`main.tex:2046-2159`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2304_01384

open Filter MeasureTheory Set
open scoped Topology NNReal

/-! ### 1. Harmonic piecewise-linear interpolation and integral evolution -/

section HarmonicInterpAlgebra

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Continuous piecewise-linear interpolation of `u : ℕ → E` along `harmonicTime`: constant `u 0`
on $(-\infty, 0]$ and affine between `u k` and `u (k + 1)` on $[t_k, t_{k+1})$. -/
noncomputable def harmonicInterp (u : ℕ → E) (t : ℝ) : E :=
  if t ≤ 0 then u 0 else u (stepIndex t) +
    ((stepIndex t : ℝ) + 2) • (t - leftGridTime t) • (u (stepIndex t + 1) - u (stepIndex t))

/-- Definitional expansion of `harmonicInterp u t`. -/
theorem harmonicInterp_def (u : ℕ → E) (t : ℝ) :
    harmonicInterp u t = if t ≤ 0 then u 0 else u (stepIndex t) +
      ((stepIndex t : ℝ) + 2) • (t - leftGridTime t) • (u (stepIndex t + 1) - u (stepIndex t)) :=
  rfl

/-- On $(-\infty, 0]$, `harmonicInterp u` equals `u 0`. -/
theorem harmonicInterp_of_nonpos (u : ℕ → E) {t : ℝ} (ht : t ≤ 0) : harmonicInterp u t = u 0 := by
  simp [harmonicInterp, ht]

/-- Value `harmonicInterp u 0 = u 0` at the origin. -/
@[simp, grind =] theorem harmonicInterp_zero (u : ℕ → E) : harmonicInterp u 0 = u 0 :=
  harmonicInterp_of_nonpos u le_rfl

/-- Affine formula for `harmonicInterp u t` on $t \ge 0$. -/
theorem harmonicInterp_of_nonneg (u : ℕ → E) {t : ℝ} (ht : 0 ≤ t) :
    harmonicInterp u t = u (stepIndex t) +
      ((stepIndex t : ℝ) + 2) • (t - leftGridTime t) • (u (stepIndex t + 1) - u (stepIndex t)) := by
  rcases eq_or_lt_of_le ht with rfl | hpos
  · simp
  · simp [harmonicInterp, not_le.mpr hpos]

/-- Exact node interpolation `harmonicInterp u (harmonicTime k) = u k` at every grid point. -/
@[simp, grind =] theorem harmonicInterp_harmonicTime (u : ℕ → E) (k : ℕ) :
    harmonicInterp u (harmonicTime k) = u k := by
  rw [harmonicInterp_of_nonneg u (harmonicTime_nonneg k)]; simp

/-- Evaluation `harmonicInterp u (leftGridTime s) = u (stepIndex s)` at the left grid endpoint. -/
@[simp, grind =] theorem harmonicInterp_leftGridTime (u : ℕ → E) (s : ℝ) :
    harmonicInterp u (leftGridTime s) = u (stepIndex s) := by
  rw [leftGridTime_def, harmonicInterp_harmonicTime]

/-- Closed-interval affine representation of `harmonicInterp` on $[t_k, t_{k+1}]$. -/
theorem harmonicInterp_eq_on_Icc (u : ℕ → E) {k : ℕ} {t : ℝ}
    (ht : t ∈ Icc (harmonicTime k) (harmonicTime (k + 1))) :
    harmonicInterp u t = u k + ((k : ℝ) + 2) • (t - harmonicTime k) • (u (k + 1) - u k) := by
  rcases eq_or_lt_of_le ht.2 with rfl | hlt
  · rw [harmonicInterp_harmonicTime, harmonicTime_succ, add_sub_cancel_left, smul_smul,
      mul_inv_cancel₀ (by positivity : ((k : ℝ) + 2) ≠ 0), one_smul, add_sub_cancel]
  · rw [harmonicInterp_of_nonneg u ((harmonicTime_nonneg k).trans ht.1), leftGridTime_def,
      stepIndex_eq_of_mem_Ico ⟨ht.1, hlt⟩]

/-- Time-reversed harmonic interpolation $\check{u}^n(t) = u(t_n - t)$ for $0 \le t \le t_n$,
clamped to $u_n$ on $t \le 0$ and to $u_0$ on $t \ge t_n$. -/
noncomputable def harmonicTimeRev (u : ℕ → E) (n : ℕ) (t : ℝ) : E :=
  if t ≤ 0 then u n else harmonicInterp u (harmonicTime n - t)

/-- Definitional expansion of `harmonicTimeRev u n t`. -/
theorem harmonicTimeRev_def (u : ℕ → E) (n : ℕ) (t : ℝ) :
    harmonicTimeRev u n t = if t ≤ 0 then u n else harmonicInterp u (harmonicTime n - t) := rfl

/-- On $(-\infty, 0]$, `harmonicTimeRev u n` is clamped to `u n`. -/
theorem harmonicTimeRev_of_nonpos (u : ℕ → E) (n : ℕ) {t : ℝ} (ht : t ≤ 0) :
    harmonicTimeRev u n t = u n := by simp [harmonicTimeRev, ht]

/-- Initial value `harmonicTimeRev u n 0 = u n` at time `0`. -/
@[simp, grind =] theorem harmonicTimeRev_zero (u : ℕ → E) (n : ℕ) :
    harmonicTimeRev u n 0 = u n := harmonicTimeRev_of_nonpos u n le_rfl

/-- For $t \ge 0$, `harmonicTimeRev u n t` equals `harmonicInterp u (harmonicTime n - t)`. -/
theorem harmonicTimeRev_of_nonneg (u : ℕ → E) (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    harmonicTimeRev u n t = harmonicInterp u (harmonicTime n - t) := by
  rcases eq_or_lt_of_le ht with rfl | hpos
  · simp
  · simp [harmonicTimeRev, not_le.mpr hpos]

/-- For $t \ge t_n$, `harmonicTimeRev u n t` is clamped to `u 0`. -/
theorem harmonicTimeRev_of_ge_harmonicTime (u : ℕ → E) {n : ℕ} {t : ℝ}
    (ht : harmonicTime n ≤ t) : harmonicTimeRev u n t = u 0 := by
  rcases eq_or_lt_of_le ((harmonicTime_nonneg n).trans ht) with h0 | hpos
  · have hn0 : n = 0 := harmonicTime_inj.mp
      (by simpa using le_antisymm (h0 ▸ ht) (harmonicTime_nonneg n))
    subst hn0; rw [harmonicTimeRev_of_nonpos u 0 h0.ge]
  · rw [harmonicTimeRev_of_nonneg u n hpos.le, harmonicInterp_of_nonpos u (sub_nonpos.mpr ht)]

private lemma harmonicTimeRev_eq_comp (u : ℕ → E) (n : ℕ) :
    harmonicTimeRev u n = fun t ↦ harmonicInterp u (harmonicTime n - max t 0) := by
  ext t; rcases le_or_gt t 0 with ht | ht
  · simp [harmonicTimeRev_of_nonpos u n ht, max_eq_right ht]
  · simp [harmonicTimeRev_of_nonneg u n ht.le, max_eq_left ht.le]

end HarmonicInterpAlgebra

section HarmonicInterpNormed
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma norm_harmonicInterp_sub_on_Icc_le {u : ℕ → E} {C : ℝ≥0}
    (hu : ∀ k, ‖u (k + 1) - u k‖ ≤ (C : ℝ) / ((k : ℝ) + 2)) {k : ℕ} {x y : ℝ}
    (hx : x ∈ Icc (harmonicTime k) (harmonicTime (k + 1)))
    (hy : y ∈ Icc (harmonicTime k) (harmonicTime (k + 1))) (hxy : x ≤ y) :
    ‖harmonicInterp u x - harmonicInterp u y‖ ≤ (C : ℝ) * (y - x) := by
  rw [harmonicInterp_eq_on_Icc u hx, harmonicInterp_eq_on_Icc u hy]
  have hdiff : (u k + ((k : ℝ) + 2) • (x - harmonicTime k) • (u (k + 1) - u k)) -
      (u k + ((k : ℝ) + 2) • (y - harmonicTime k) • (u (k + 1) - u k)) =
      (((k : ℝ) + 2) * (x - y)) • (u (k + 1) - u k) := by
    rw [add_sub_add_left_eq_sub, smul_smul, smul_smul, ← sub_smul]; congr 2; ring
  rw [hdiff, norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < k + 2),
    abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hxy)]
  calc ((k : ℝ) + 2) * (y - x) * ‖u (k + 1) - u k‖
      ≤ ((k : ℝ) + 2) * (y - x) * ((C : ℝ) / ((k : ℝ) + 2)) :=
        mul_le_mul_of_nonneg_left (hu k) (mul_nonneg (by positivity) (sub_nonneg.mpr hxy))
    _ = (C : ℝ) * (y - x) := by field_simp

/-- If $\|u_{k+1} - u_k\| \le C / (k + 2)$, then `harmonicInterp u` is globally `C`-Lipschitz. -/
theorem lipschitzWith_harmonicInterp {u : ℕ → E} {C : ℝ≥0}
    (hu : ∀ k, ‖u (k + 1) - u k‖ ≤ (C : ℝ) / ((k : ℝ) + 2)) :
    LipschitzWith C (harmonicInterp u) := by
  have hcap : ∀ n : ℕ, ∀ {x y : ℝ}, x ≤ y → y ≤ harmonicTime n →
      ‖harmonicInterp u x - harmonicInterp u y‖ ≤ (C : ℝ) * (y - x) := by
    intro n; induction n with
    | zero =>
      intro x y hxy hy; rw [harmonicTime_zero] at hy
      rw [harmonicInterp_of_nonpos u (hxy.trans hy), harmonicInterp_of_nonpos u hy,
        sub_self, norm_zero]
      exact mul_nonneg C.coe_nonneg (sub_nonneg.mpr hxy)
    | succ n ih =>
      intro x y hxy hy
      rcases le_or_gt y (harmonicTime n) with hyn | hyn
      · exact ih hxy hyn
      · rcases le_or_gt (harmonicTime n) x with hxn | hxn
        · exact norm_harmonicInterp_sub_on_Icc_le hu ⟨hxn, hxy.trans hy⟩ ⟨hyn.le, hy⟩ hxy
        · have h1 := ih hxn.le le_rfl
          have h2 := norm_harmonicInterp_sub_on_Icc_le hu
            ⟨le_rfl, harmonicTime_mono (Nat.le_succ n)⟩ ⟨hyn.le, hy⟩ hyn.le
          calc ‖harmonicInterp u x - harmonicInterp u y‖
              ≤ ‖harmonicInterp u x - harmonicInterp u (harmonicTime n)‖ +
                ‖harmonicInterp u (harmonicTime n) - harmonicInterp u y‖ :=
                norm_sub_le_norm_sub_add_norm_sub _ _ _
            _ ≤ (C : ℝ) * (harmonicTime n - x) + (C : ℝ) * (y - harmonicTime n) := add_le_add h1 h2
            _ = (C : ℝ) * (y - x) := by ring
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [dist_eq_norm, Real.dist_eq]
  rcases le_total x y with hxy | hyx
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hxy)]
    exact hcap (stepIndex y + 1) hxy (lt_harmonicTime_stepIndex_succ y).le
  · rw [norm_sub_rev, abs_of_nonneg (sub_nonneg.mpr hyx)]
    exact hcap (stepIndex x + 1) hyx (lt_harmonicTime_stepIndex_succ x).le

/-- `harmonicInterp u` is continuous on all of `ℝ` for every sequence `u : ℕ → E`. -/
@[fun_prop] theorem continuous_harmonicInterp (u : ℕ → E) : Continuous (harmonicInterp u) := by
  rw [continuous_iff_continuousAt]; intro t
  set N := stepIndex t + 1
  let uN : ℕ → E := fun k ↦ u (min k N)
  let C : ℝ≥0 := ⟨∑ j ∈ Finset.range N, ((j : ℝ) + 2) * ‖u (j + 1) - u j‖,
    Finset.sum_nonneg fun j _ ↦ by positivity⟩
  have huN : ∀ k, ‖uN (k + 1) - uN k‖ ≤ (C : ℝ) / ((k : ℝ) + 2) := fun k ↦ by
    rcases le_or_gt N k with hNk | hkN
    · have h1 : uN (k + 1) = u N := by simp [uN, Nat.le_succ_of_le hNk]
      have h2 : uN k = u N := by simp [uN, hNk]
      rw [h1, h2, sub_self, norm_zero]; positivity
    · have hk1 : min (k + 1) N = k + 1 := min_eq_left (Nat.succ_le_of_lt hkN)
      have hk0 : min k N = k := min_eq_left hkN.le
      have hle : ((k : ℝ) + 2) * ‖u (k + 1) - u k‖ ≤ (C : ℝ) :=
        Finset.single_le_sum (f := fun j : ℕ ↦ ((j : ℝ) + 2) * ‖u (j + 1) - u j‖)
          (fun j _ ↦ by positivity) (Finset.mem_range.mpr hkN)
      rw [le_div_iff₀ (by positivity : (0 : ℝ) < (k : ℝ) + 2), mul_comm]
      simpa [uN, hk1, hk0] using hle
  refine ((lipschitzWith_harmonicInterp huN).continuous.continuousAt).congr ?_
  filter_upwards [Iio_mem_nhds (lt_harmonicTime_stepIndex_succ t)] with s hs
  rcases le_or_gt s 0 with hs0 | hs0
  · simp [harmonicInterp_of_nonpos _ hs0, uN]
  · have hm_lt : stepIndex s < N := by
      by_contra! hge
      linarith [harmonicTime_mono hge, harmonicTime_stepIndex_le hs0.le, mem_Iio.mp hs]
    have h1 : uN (stepIndex s) = u (stepIndex s) := by simp [uN, hm_lt.le]
    have h2 : uN (stepIndex s + 1) = u (stepIndex s + 1) := by simp [uN, Nat.succ_le_of_lt hm_lt]
    rw [harmonicInterp_of_nonneg uN hs0.le, harmonicInterp_of_nonneg u hs0.le, h1, h2]

/-- `harmonicTimeRev u n` is continuous on `ℝ`. -/
@[fun_prop] theorem continuous_harmonicTimeRev (u : ℕ → E) (n : ℕ) :
    Continuous (harmonicTimeRev u n) := by
  rw [harmonicTimeRev_eq_comp]
  exact (continuous_harmonicInterp u).comp
    (continuous_const.sub (continuous_id.max continuous_const))

/-- If $\|u_{k+1} - u_k\| \le C / (k + 2)$, then `harmonicTimeRev u n` is `C`-Lipschitz on `ℝ`. -/
theorem lipschitzWith_harmonicTimeRev {u : ℕ → E} {C : ℝ≥0}
    (hu : ∀ k, ‖u (k + 1) - u k‖ ≤ (C : ℝ) / ((k : ℝ) + 2)) (n : ℕ) :
    LipschitzWith C (harmonicTimeRev u n) := by
  rw [harmonicTimeRev_eq_comp]
  have h1 : LipschitzWith 1 (fun t : ℝ ↦ harmonicTime n - max t 0) :=
    LipschitzWith.of_dist_le_mul fun x y ↦ by
      simp only [NNReal.coe_one, one_mul, Real.dist_eq]; rw [sub_sub_sub_cancel_left]
      exact (abs_max_sub_max_le_abs y x 0).trans_eq (abs_sub_comm y x)
  simpa [Function.comp_def] using (lipschitzWith_harmonicInterp hu).comp h1

/-- Pointwise discretization bound between `leftGridTime s` and `s`. -/
theorem norm_harmonicInterp_leftGridTime_sub_le {u : ℕ → E} {C : ℝ≥0}
    (hu : ∀ k, ‖u (k + 1) - u k‖ ≤ (C : ℝ) / ((k : ℝ) + 2)) (s : ℝ) :
    ‖harmonicInterp u (leftGridTime s) - harmonicInterp u s‖ ≤
      (C : ℝ) / ((stepIndex s : ℝ) + 2) := by
  rcases le_or_gt s 0 with hs | hs
  · rw [leftGridTime_of_nonpos hs, harmonicInterp_zero, harmonicInterp_of_nonpos u hs,
      sub_self, norm_zero]; positivity
  · have hstep := (lipschitzWith_harmonicInterp hu).norm_sub_le (leftGridTime s) s
    rw [Real.norm_eq_abs, abs_sub_comm, abs_of_nonneg (sub_leftGridTime_nonneg hs.le)] at hstep
    rw [div_eq_mul_inv]
    exact hstep.trans (mul_le_mul_of_nonneg_left (sub_leftGridTime_lt s).le C.coe_nonneg)

/-- Uniform discretization bound for $s \ge a$: $\|u(a(s)) - u(s)\| \le C / (m(a) + 2)$. -/
theorem norm_harmonicInterp_leftGridTime_sub_le_of_le {u : ℕ → E} {C : ℝ≥0}
    (hu : ∀ k, ‖u (k + 1) - u k‖ ≤ (C : ℝ) / ((k : ℝ) + 2)) {a s : ℝ} (has : a ≤ s) :
    ‖harmonicInterp u (leftGridTime s) - harmonicInterp u s‖ ≤
      (C : ℝ) / ((stepIndex a : ℝ) + 2) := by
  refine (norm_harmonicInterp_leftGridTime_sub_le hu s).trans ?_; gcongr; exact stepIndex_mono has

/-- Supremum discretization bound over $[t_n - t, t_n]$ for $t \ge 0$. -/
theorem sSup_norm_harmonicInterp_leftGridTime_sub_le {u : ℕ → E} {C : ℝ≥0}
    (hu : ∀ k, ‖u (k + 1) - u k‖ ≤ (C : ℝ) / ((k : ℝ) + 2)) (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    sSup ((fun s ↦ ‖harmonicInterp u (leftGridTime s) - harmonicInterp u s‖) ''
        Icc (harmonicTime n - t) (harmonicTime n)) ≤
      (C : ℝ) / ((stepIndex (harmonicTime n - t) : ℝ) + 2) := by
  refine csSup_le ((nonempty_Icc.mpr (by linarith)).image _) ?_
  rintro _ ⟨s, hs, rfl⟩; exact norm_harmonicInterp_leftGridTime_sub_le_of_le hu hs.1

/-- Integral discretization bound between `leftGridTime s` and `s` over $[t_n - t, t_n]$. -/
theorem norm_integral_harmonicInterp_leftGridTime_sub_le {u : ℕ → E} {C : ℝ≥0}
    (hu : ∀ k, ‖u (k + 1) - u k‖ ≤ (C : ℝ) / ((k : ℝ) + 2)) (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    ‖(∫ s in (harmonicTime n - t)..harmonicTime n, harmonicInterp u (leftGridTime s)) -
        ∫ s in (0 : ℝ)..t, harmonicInterp u (harmonicTime n - s)‖ ≤
      t * ((C : ℝ) / ((stepIndex (harmonicTime n - t) : ℝ) + 2)) := by
  have hcomp := intervalIntegral.integral_comp_sub_left (harmonicInterp u)
    (harmonicTime n) (a := (0 : ℝ)) (b := t)
  rw [sub_zero] at hcomp
  have hi1 : IntervalIntegrable (fun s ↦ harmonicInterp u (leftGridTime s)) volume
      (harmonicTime n - t) (harmonicTime n) := by
    simpa using intervalIntegrable_comp_stepIndex u (harmonicTime n - t) (harmonicTime n)
  rw [hcomp, ← intervalIntegral.integral_sub hi1
    ((continuous_harmonicInterp u).intervalIntegrable _ _)]
  have hle : harmonicTime n - t ≤ harmonicTime n := by linarith
  have hbound := intervalIntegral.norm_integral_le_of_norm_le_const (a := harmonicTime n - t)
    (b := harmonicTime n) (C := (C : ℝ) / ((stepIndex (harmonicTime n - t) : ℝ) + 2)) fun s hs ↦ by
      rw [uIoc_of_le hle] at hs; exact norm_harmonicInterp_leftGridTime_sub_le_of_le hu hs.1.le
  rwa [sub_sub_cancel, abs_of_nonneg ht, mul_comm] at hbound

section Evolution

variable [CompleteSpace E]

/-- Forward continuous-time integral evolution of `harmonicInterp u` under
$u_{k+1} = u_k + (k + 2)^{-1}(v_k - u_k)$. -/
theorem harmonicInterp_eq_add_integral {u v : ℕ → E}
    (huv : ∀ k, u (k + 1) = u k + ((k : ℝ) + 2)⁻¹ • (v k - u k)) {t : ℝ} (ht : 0 ≤ t) :
    harmonicInterp u t =
      u 0 + ∫ s in (0 : ℝ)..t, (v (stepIndex s) - harmonicInterp u (leftGridTime s)) := by
  have heq : (fun s ↦ v (stepIndex s) - harmonicInterp u (leftGridTime s)) =
      fun s ↦ (fun k : ℕ ↦ v k - u k) (stepIndex s) := by ext s; simp
  have hdiff : ∀ k : ℕ, ((k : ℝ) + 2)⁻¹ • (v k - u k) = u (k + 1) - u k := fun k ↦ by
    rw [huv k, add_sub_cancel_left]
  have hdiff' : ∀ k : ℕ, v k - u k = ((k : ℝ) + 2) • (u (k + 1) - u k) := fun k ↦ by
    rw [← hdiff k, smul_smul, mul_inv_cancel₀ (by positivity : ((k : ℝ) + 2) ≠ 0), one_smul]
  rw [heq, integral_zero_comp_stepIndex (fun k : ℕ ↦ v k - u k) ht]
  have hsum : u 0 + ∑ j ∈ Finset.range (stepIndex t), ((j : ℝ) + 2)⁻¹ • (v j - u j) =
      u (stepIndex t) := by
    rw [Finset.sum_congr rfl fun j _ ↦ hdiff j, Finset.sum_range_sub u (stepIndex t),
      add_sub_cancel]
  rw [← add_assoc, hsum, hdiff' (stepIndex t), smul_comm ((t - leftGridTime t) : ℝ),
    harmonicInterp_of_nonneg u ht]

/-- Time-reversed integral evolution of `harmonicInterp u` at $t_n - t$ for $t \le t_n$. -/
theorem harmonicInterp_sub_eq_sub_integral_add_integral {u v : ℕ → E}
    (huv : ∀ k, u (k + 1) = u k + ((k : ℝ) + 2)⁻¹ • (v k - u k))
    {n : ℕ} {t : ℝ} (ht : t ≤ harmonicTime n) :
    harmonicInterp u (harmonicTime n - t) =
      u n - (∫ s in (0 : ℝ)..t, v (stepIndex (harmonicTime n - s))) +
        ∫ s in (harmonicTime n - t)..harmonicTime n, harmonicInterp u (leftGridTime s) := by
  have h1 := harmonicInterp_eq_add_integral huv (harmonicTime_nonneg n)
  rw [harmonicInterp_harmonicTime] at h1
  have h2 := harmonicInterp_eq_add_integral huv (sub_nonneg.mpr ht)
  have heq : (fun s ↦ v (stepIndex s) - harmonicInterp u (leftGridTime s)) =
      fun s ↦ (fun k : ℕ ↦ v k - u k) (stepIndex s) := by ext s; simp
  have hint_diff :
      (∫ s in (0 : ℝ)..harmonicTime n, (v (stepIndex s) - harmonicInterp u (leftGridTime s))) -
        (∫ s in (0 : ℝ)..(harmonicTime n - t),
          (v (stepIndex s) - harmonicInterp u (leftGridTime s))) =
      ∫ s in (harmonicTime n - t)..harmonicTime n,
        (v (stepIndex s) - harmonicInterp u (leftGridTime s)) := by
    rw [heq, ← intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_comp_stepIndex (fun k : ℕ ↦ v k - u k) 0 (harmonicTime n - t))
      (intervalIntegrable_comp_stepIndex (fun k : ℕ ↦ v k - u k) (harmonicTime n - t)
        (harmonicTime n)), add_sub_cancel_left]
  have hi2 : IntervalIntegrable (fun s ↦ harmonicInterp u (leftGridTime s)) volume
      (harmonicTime n - t) (harmonicTime n) := by
    simpa using intervalIntegrable_comp_stepIndex u (harmonicTime n - t) (harmonicTime n)
  have hint_sub := intervalIntegral.integral_sub
    (intervalIntegrable_comp_stepIndex v (harmonicTime n - t) (harmonicTime n)) hi2
  have hcomp := intervalIntegral.integral_comp_sub_left (fun s ↦ v (stepIndex s))
    (harmonicTime n) (a := (0 : ℝ)) (b := t)
  rw [sub_zero] at hcomp
  have h3 : harmonicInterp u (harmonicTime n - t) =
      u n - ((∫ s in (0 : ℝ)..harmonicTime n,
          (v (stepIndex s) - harmonicInterp u (leftGridTime s))) -
        ∫ s in (0 : ℝ)..(harmonicTime n - t),
          (v (stepIndex s) - harmonicInterp u (leftGridTime s))) := by rw [h1, h2]; abel
  rw [h3, hint_diff, hint_sub, hcomp]; abel

/-- Time-reversed evolution identity written directly in terms of `harmonicTimeRev u n` on
$t \in [0, t_n]$. -/
theorem harmonicTimeRev_eq_sub_integral_add_integral {u v : ℕ → E}
    (huv : ∀ k, u (k + 1) = u k + ((k : ℝ) + 2)⁻¹ • (v k - u k))
    {n : ℕ} {t : ℝ} (ht : t ∈ Icc 0 (harmonicTime n)) :
    harmonicTimeRev u n t =
      harmonicTimeRev u n 0 - (∫ s in (0 : ℝ)..t, v (stepIndex (harmonicTime n - s))) +
        ∫ s in (harmonicTime n - t)..harmonicTime n,
          harmonicTimeRev u n (harmonicTime n - leftGridTime s) := by
  rw [harmonicTimeRev_of_nonneg u n ht.1, harmonicTimeRev_zero,
    harmonicInterp_sub_eq_sub_integral_add_integral huv ht.2]; congr 1
  refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun s hs ↦ ?_)
  rw [uIoc_of_le (by linarith [ht.1] : harmonicTime n - t ≤ harmonicTime n)] at hs
  have hs_le := (leftGridTime_le ((sub_nonneg.mpr ht.2).trans hs.1.le)).trans hs.2
  rw [harmonicTimeRev_of_nonneg u n (sub_nonneg.mpr hs_le), sub_sub_cancel]

end Evolution
end HarmonicInterpNormed

private lemma abs_sum_sub_mul_le {τ a b : ℕ → ℝ} {l n : ℕ} {A : ℝ} (hln : l ≤ n)
    (hτ : ∀ k, |τ k| ≤ 1) (ha : ∀ k ∈ Icc l n, |a k| ≤ A)
    (hb : ∀ k ∈ Finset.Ico l n, |a (k + 1) - a k| ≤ b k) :
    |∑ k ∈ Finset.Ico l n, (τ (k + 1) - τ k) * a k| ≤ 2 * A + ∑ k ∈ Finset.Ico l n, b k := by
  have hid : ∑ k ∈ Finset.Ico l n, (τ (k + 1) - τ k) * a k =
      (∑ k ∈ Finset.Ico l n, (τ (k + 1) * a (k + 1) - τ k * a k)) -
      ∑ k ∈ Finset.Ico l n, τ (k + 1) * (a (k + 1) - a k) := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hid, Finset.sum_Ico_sub (fun k ↦ τ k * a k) hln]
  have hbnd : ∀ k ∈ Icc l n, |τ k * a k| ≤ A := fun k hk ↦ by
    rw [abs_mul]; linarith [mul_le_mul (hτ k) (ha k hk) (abs_nonneg _) zero_le_one]
  have hrem : |∑ k ∈ Finset.Ico l n, τ (k + 1) * (a (k + 1) - a k)| ≤
      ∑ k ∈ Finset.Ico l n, b k := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k hk ↦ ?_)
    rw [abs_mul]
    linarith [mul_le_mul_of_nonneg_right (hτ (k + 1)) (abs_nonneg (a (k + 1) - a k)), hb k hk]
  linarith [abs_sub (τ n * a n - τ l * a l)
      (∑ k ∈ Finset.Ico l n, τ (k + 1) * (a (k + 1) - a k)),
    abs_sub (τ n * a n) (τ l * a l), hbnd n ⟨hln, le_rfl⟩, hbnd l ⟨le_rfl, hln⟩]

/-- Summation-by-parts asymptotic cancellation along adjacent `stepIndex` evaluations: for every
uniformly bounded double sequence `σ : ℕ → ℕ → ℝ` (`|σ n k| ≤ 1`), every continuous `h : ℝ → ℝ`,
and every $t \ge 0$,
$\int_0^t h(s)\,(\sigma_n(m(t_n - s) + 1) - \sigma_n(m(t_n - s)))\,ds \to 0$ as $n \to \infty$. -/
theorem tendsto_integral_mul_sub_stepIndex_succ {σ : ℕ → ℕ → ℝ}
    (hσ : ∀ n k, |σ n k| ≤ 1) {h : ℝ → ℝ} (hh : Continuous h) {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun n : ℕ ↦ ∫ s in (0 : ℝ)..t,
        h s * (σ n (stepIndex (harmonicTime n - s) + 1) - σ n (stepIndex (harmonicTime n - s))))
      atTop (𝓝 0) := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simp
  rw [Metric.tendsto_nhds]; intro ε hε
  obtain ⟨H₀, hH₀⟩ := isCompact_Icc.exists_bound_of_continuousOn (f := h) (s := Icc 0 t)
    hh.continuousOn
  let H : ℝ := max H₀ 1
  have hH_pos : 0 < H := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hH : ∀ x ∈ Icc 0 t, |h x| ≤ H := fun x hx ↦
    (Real.norm_eq_abs (h x) ▸ hH₀ x hx).trans (le_max_left H₀ 1)
  let ε₁ : ℝ := ε / (6 * t)
  have hε₁ : 0 < ε₁ := div_pos hε (by positivity)
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous (s := Icc 0 t) hh.continuousOn) ε₁ hε₁
  have hm_atTop : Tendsto (fun n : ℕ ↦ ((stepIndex (harmonicTime n - t) : ℝ) + 2)⁻¹)
      atTop (𝓝 0) := by
    have hstep := tendsto_stepIndex_atTop.comp
      (tendsto_harmonicTime_atTop.atTop_add (tendsto_const_nhds (x := -t)))
    simpa [Function.comp_def, ← sub_eq_add_neg] using tendsto_inv_atTop_zero.comp
      ((tendsto_natCast_atTop_atTop.comp hstep).atTop_add (tendsto_const_nhds (x := (2 : ℝ))))
  filter_upwards [tendsto_harmonicTime_atTop.eventually_gt_atTop t,
    hm_atTop.eventually (gt_mem_nhds hδ_pos),
    hm_atTop.eventually (gt_mem_nhds (div_pos (half_pos hε) (by positivity : 0 < 6 * H)))]
    with n htn hδ_n hH_n
  rw [Real.dist_eq, sub_zero]
  set d : ℕ → ℝ := fun k ↦ σ n (k + 1) - σ n k
  have hd : ∀ k, |d k| ≤ 2 := fun k ↦ (abs_sub _ _).trans (by linarith [hσ n (k + 1), hσ n k])
  have hcomp := intervalIntegral.integral_comp_sub_left
    (fun u ↦ h (harmonicTime n - u) * d (stepIndex u)) (harmonicTime n) (a := (0 : ℝ)) (b := t)
  simp only [sub_zero, sub_sub_cancel] at hcomp; rw [hcomp]
  set m := stepIndex (harmonicTime n - t)
  have hm1_le : m + 1 ≤ n := Nat.succ_le_of_lt (by
    by_contra! hnm
    linarith [harmonicTime_stepIndex_le (sub_nonneg.mpr htn.le), harmonicTime_mono hnm])
  have hint_fn : ∀ a b : ℝ,
      IntervalIntegrable (fun u ↦ h (harmonicTime n - u) * d (stepIndex u)) volume a b :=
    fun a b ↦ (intervalIntegrable_comp_stepIndex d a b).continuousOn_mul
      (hh.comp (continuous_const.sub continuous_id)).continuousOn
  rw [(intervalIntegral.integral_add_adjacent_intervals
    (hint_fn (harmonicTime n - t) (harmonicTime (m + 1)))
    (hint_fn (harmonicTime (m + 1)) (harmonicTime n))).symm]
  have ha_le := (lt_harmonicTime_stepIndex_succ (harmonicTime n - t)).le
  have hlen_t : harmonicTime n - harmonicTime (m + 1) ≤ t := by linarith
  have hJ1 : |∫ u in (harmonicTime n - t)..harmonicTime (m + 1),
      h (harmonicTime n - u) * d (stepIndex u)| ≤ 2 * H * ((m : ℝ) + 2)⁻¹ := by
    have hbnd := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := harmonicTime n - t) (b := harmonicTime (m + 1)) (C := 2 * H) fun u hu ↦ by
        rw [uIoc_of_le ha_le] at hu
        have hm_n := harmonicTime_mono hm1_le
        rw [Real.norm_eq_abs, abs_mul]
        calc |h (harmonicTime n - u)| * |d (stepIndex u)|
            ≤ H * 2 := mul_le_mul (hH _ ⟨by linarith [hu.2, hm_n], by linarith [hu.1.le]⟩)
              (hd _) (abs_nonneg _) hH_pos.le
          _ = 2 * H := by ring
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr ha_le)] at hbnd
    have hlen : harmonicTime (m + 1) - (harmonicTime n - t) ≤ ((m : ℝ) + 2)⁻¹ := by
      have := harmonicTime_stepIndex_le (sub_nonneg.mpr htn.le); rw [harmonicTime_succ]; linarith
    exact hbnd.trans (mul_le_mul_of_nonneg_left hlen (by positivity : (0 : ℝ) ≤ 2 * H))
  have hJ2_eq : ∫ u in harmonicTime (m + 1)..harmonicTime n,
      h (harmonicTime n - u) * d (stepIndex u) = ∑ k ∈ Finset.Ico (m + 1) n,
        d k * ∫ u in harmonicTime k..harmonicTime (k + 1), h (harmonicTime n - u) := by
    have hrec : ∀ r ≥ m + 1, ∫ u in harmonicTime (m + 1)..harmonicTime r,
        h (harmonicTime n - u) * d (stepIndex u) = ∑ k ∈ Finset.Ico (m + 1) r,
          d k * ∫ u in harmonicTime k..harmonicTime (k + 1), h (harmonicTime n - u) := by
      intro r hmr; induction r, hmr using Nat.le_induction with
      | base => simp
      | succ k hmk ih =>
        rw [← intervalIntegral.integral_add_adjacent_intervals (hint_fn _ _) (hint_fn _ _),
          ih, Finset.sum_Ico_succ_top hmk]; congr 1
        have hae : ∀ᵐ u ∂volume, u ∈ uIoc (harmonicTime k) (harmonicTime (k + 1)) →
            h (harmonicTime n - u) * d (stepIndex u) = d k * h (harmonicTime n - u) :=
          (ae_stepIndex_eq_on_uIoc_succ k).mono fun u hu hmem ↦ by rw [hu hmem, mul_comm]
        rw [intervalIntegral.integral_congr_ae hae, intervalIntegral.integral_const_mul]
    exact hrec n hm1_le
  set a : ℕ → ℝ := fun k ↦ ((k : ℝ) + 2)⁻¹ * h (harmonicTime n - harmonicTime k)
  have hmem_k : ∀ k ∈ Icc (m + 1) n, harmonicTime n - harmonicTime k ∈ Icc 0 t := fun k hk ↦
    ⟨sub_nonneg.mpr (harmonicTime_mono hk.2), by linarith [ha_le.trans (harmonicTime_mono hk.1)]⟩
  have happrox : |(∑ k ∈ Finset.Ico (m + 1) n,
        d k * ∫ u in harmonicTime k..harmonicTime (k + 1), h (harmonicTime n - u)) -
      ∑ k ∈ Finset.Ico (m + 1) n, d k * a k| ≤ 2 * ε₁ * t := by
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_sum (g := fun k : ℕ ↦ 2 * ε₁ * ((k : ℝ) + 2)⁻¹) fun k hk ↦ ?_).trans ?_)
    · rw [Finset.mem_Ico] at hk
      have hconst : a k = ∫ _ in harmonicTime k..harmonicTime (k + 1),
          h (harmonicTime n - harmonicTime k) := by simp [a, harmonicTime_succ]
      have hi_h : IntervalIntegrable (fun u ↦ h (harmonicTime n - u)) volume
          (harmonicTime k) (harmonicTime (k + 1)) :=
        Continuous.intervalIntegrable (by fun_prop) _ _
      rw [← mul_sub, abs_mul, hconst, ← intervalIntegral.integral_sub hi_h intervalIntegrable_const]
      have hle_k := harmonicTime_mono (Nat.le_succ k)
      have hint_k := intervalIntegral.norm_integral_le_of_norm_le_const
        (a := harmonicTime k) (b := harmonicTime (k + 1)) (C := ε₁) fun u hu ↦ by
          rw [uIoc_of_le hle_k] at hu
          have hk1_n := harmonicTime_mono hk.2; have hm_tk := ha_le.trans (harmonicTime_mono hk.1)
          have hdist : dist (harmonicTime n - u) (harmonicTime n - harmonicTime k) < δ := by
            rw [Real.dist_eq, show (harmonicTime n - u) - (harmonicTime n - harmonicTime k) =
              -(u - harmonicTime k) by ring, abs_neg, abs_of_pos (sub_pos.mpr hu.1)]
            have h1 : u - harmonicTime k ≤ ((k : ℝ) + 2)⁻¹ := by
              have := hu.2; rw [harmonicTime_succ] at this; linarith
            exact (h1.trans (by gcongr; exact le_of_lt hk.1)).trans_lt hδ_n
          have hh_u := (hδ _ ⟨by linarith [hu.2, hk1_n], by linarith [hu.1.le, hm_tk]⟩
            _ (hmem_k k ⟨hk.1, le_of_lt hk.2⟩) hdist).le
          rwa [dist_eq_norm] at hh_u
      rw [Real.norm_eq_abs, show harmonicTime (k + 1) - harmonicTime k = ((k : ℝ) + 2)⁻¹ by
        rw [harmonicTime_succ]; ring, abs_of_pos (by positivity : 0 < ((k : ℝ) + 2)⁻¹)] at hint_k
      linarith [mul_le_mul (hd k) hint_k (abs_nonneg _) two_pos.le]
    · rw [← Finset.mul_sum, ← harmonicTime_sub_harmonicTime hm1_le]
      exact mul_le_mul_of_nonneg_left hlen_t (by positivity)
  have hsbp : |∑ k ∈ Finset.Ico (m + 1) n, d k * a k| ≤ ε₁ * t + 3 * H * ((m : ℝ) + 2)⁻¹ := by
    let b : ℕ → ℝ := fun k ↦
      ε₁ * ((k : ℝ) + 2)⁻¹ + H * (((k : ℝ) + 2)⁻¹ - (((k + 1 : ℕ) : ℝ) + 2)⁻¹)
    have h1 := abs_sum_sub_mul_le (τ := σ n) (a := a) (b := b) (A := H * ((m : ℝ) + 2)⁻¹)
      hm1_le (hσ n)
      (fun k hk ↦ by
        dsimp [a]; rw [abs_mul, abs_of_pos (by positivity), mul_comm]
        exact mul_le_mul (hH _ (hmem_k k hk)) (by gcongr; exact Nat.le_of_succ_le hk.1)
          (by positivity) hH_pos.le)
      (fun k hk ↦ by
        rw [Finset.mem_Ico] at hk
        have hsplit_a : a (k + 1) - a k = (((k + 1 : ℕ) : ℝ) + 2)⁻¹ *
            (h (harmonicTime n - harmonicTime (k + 1)) - h (harmonicTime n - harmonicTime k)) -
            (((k : ℝ) + 2)⁻¹ - (((k + 1 : ℕ) : ℝ) + 2)⁻¹) *
              h (harmonicTime n - harmonicTime k) := by dsimp [a]; ring
        have hdist_k :
            dist (harmonicTime n - harmonicTime (k + 1)) (harmonicTime n - harmonicTime k) < δ := by
          rw [Real.dist_eq, show (harmonicTime n - harmonicTime (k + 1)) -
            (harmonicTime n - harmonicTime k) = -(((k : ℝ) + 2)⁻¹) by rw [harmonicTime_succ]; ring,
            abs_neg, abs_of_pos (by positivity)]
          exact (show ((k : ℝ) + 2)⁻¹ ≤ ((m : ℝ) + 2)⁻¹ by gcongr; exact le_of_lt hk.1).trans_lt
            hδ_n
        have hh_diff := (hδ _ (hmem_k (k + 1) ⟨hk.1.trans (Nat.le_succ k), hk.2⟩)
          _ (hmem_k k ⟨hk.1, le_of_lt hk.2⟩) hdist_k).le
        rw [Real.dist_eq] at hh_diff
        have hinv_le : (((k + 1 : ℕ) : ℝ) + 2)⁻¹ ≤ ((k : ℝ) + 2)⁻¹ := by
          gcongr; exact Nat.le_succ k
        rw [hsplit_a]; refine (abs_sub _ _).trans ?_
        rw [abs_mul, abs_mul, abs_of_pos (by positivity), abs_of_nonneg (sub_nonneg.mpr hinv_le)]
        dsimp [b]
        linarith [mul_le_mul hinv_le hh_diff (abs_nonneg _) (by positivity),
          mul_le_mul_of_nonneg_left (hH _ (hmem_k k ⟨hk.1, le_of_lt hk.2⟩))
            (sub_nonneg.mpr hinv_le)])
    have htele_inv : ∑ k ∈ Finset.Ico (m + 1) n, (((k : ℝ) + 2)⁻¹ - (((k + 1 : ℕ) : ℝ) + 2)⁻¹) =
        (((m + 1 : ℕ) : ℝ) + 2)⁻¹ - ((n : ℝ) + 2)⁻¹ := by
      have hneg := Finset.sum_Ico_sub (fun k : ℕ ↦ -(((k : ℝ) + 2)⁻¹)) hm1_le
      simp only [sub_neg_eq_add] at hneg
      linarith [show ∑ k ∈ Finset.Ico (m + 1) n, (-(((k + 1 : ℕ) : ℝ) + 2)⁻¹ + ((k : ℝ) + 2)⁻¹) =
        ∑ k ∈ Finset.Ico (m + 1) n, (((k : ℝ) + 2)⁻¹ - (((k + 1 : ℕ) : ℝ) + 2)⁻¹) from
        Finset.sum_congr rfl fun k _ ↦ by ring]
    have hsum_b : ∑ k ∈ Finset.Ico (m + 1) n, b k ≤ ε₁ * t + H * ((m : ℝ) + 2)⁻¹ := by
      dsimp [b]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
        ← harmonicTime_sub_harmonicTime hm1_le, htele_inv]
      have hinv_m : (((m + 1 : ℕ) : ℝ) + 2)⁻¹ - ((n : ℝ) + 2)⁻¹ ≤ ((m : ℝ) + 2)⁻¹ := by
        have : (((m + 1 : ℕ) : ℝ) + 2)⁻¹ ≤ ((m : ℝ) + 2)⁻¹ := by gcongr; exact Nat.le_succ m
        linarith [show (0 : ℝ) ≤ ((n : ℝ) + 2)⁻¹ by positivity]
      linarith [mul_le_mul_of_nonneg_left hlen_t hε₁.le,
        mul_le_mul_of_nonneg_left hinv_m hH_pos.le]
    dsimp [d]; linarith
  have hJ2 : |∫ u in harmonicTime (m + 1)..harmonicTime n,
      h (harmonicTime n - u) * d (stepIndex u)| ≤ 3 * ε₁ * t + 3 * H * ((m : ℝ) + 2)⁻¹ := by
    rw [hJ2_eq]
    have htri := abs_add_le
      ((∑ k ∈ Finset.Ico (m + 1) n,
          d k * ∫ u in harmonicTime k..harmonicTime (k + 1), h (harmonicTime n - u)) -
        ∑ k ∈ Finset.Ico (m + 1) n, d k * a k) (∑ k ∈ Finset.Ico (m + 1) n, d k * a k)
    rw [sub_add_cancel] at htri; linarith
  have h3ε₁ : 3 * ε₁ * t = ε / 2 := by dsimp [ε₁]; field_simp; ring
  have hlt6 := (lt_div_iff₀' (by positivity : 0 < 6 * H)).mp hH_n
  have hpos_Hm : 0 ≤ H * ((m : ℝ) + 2)⁻¹ := by positivity
  linarith [abs_add_le
    (∫ u in (harmonicTime n - t)..harmonicTime (m + 1), h (harmonicTime n - u) * d (stepIndex u))
    (∫ u in harmonicTime (m + 1)..harmonicTime n, h (harmonicTime n - u) * d (stepIndex u))]

/-! ### 2. Block-grid ratio asymptotics and Cesàro-to-harmonic summation by parts -/

/-- General ratio limit of shifted `stepIndex` evaluations: for all $a, b \in \mathbb{R}$,
$\frac{m(t_n + a) + 1}{m(t_n + b)} \to e^{a - b}$ as $n \to \infty$. -/
theorem tendsto_stepIndex_add_succ_div_stepIndex_add (a b : ℝ) :
    Tendsto (fun n : ℕ ↦
        ((stepIndex (harmonicTime n + a) : ℝ) + 1) / (stepIndex (harmonicTime n + b) : ℝ))
      atTop (𝓝 (Real.exp (a - b))) := by
  have h2 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
    simpa [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hnum : Tendsto (fun n : ℕ ↦ ((stepIndex (harmonicTime n + a) : ℝ) + 1) / (n : ℝ))
      atTop (𝓝 (Real.exp a)) := by simpa [add_div] using (tendsto_stepIndex_add_div_exp a).add h2
  have hquot := hnum.div (tendsto_stepIndex_add_div_exp b) (Real.exp_pos b).ne'
  rw [← Real.exp_sub] at hquot; refine hquot.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  exact div_div_div_cancel_right₀ (Nat.cast_ne_zero.mpr (by omega) : (n : ℝ) ≠ 0) _ _

/-- Block-grid ratio limit across macroscopic time blocks $[ic, (i+1)c]$:
$\frac{m(t_n - T + (i + 1)c) + 1}{m(t_n - T + ic + \varepsilon_0)} \to e^{c - \varepsilon_0}$. -/
theorem tendsto_stepIndex_block_ratio (T c ε₀ : ℝ) (i : ℕ) :
    Tendsto (fun n : ℕ ↦
        ((stepIndex (harmonicTime n - T + ((i : ℝ) + 1) * c) : ℝ) + 1) /
          (stepIndex (harmonicTime n - T + (i : ℝ) * c + ε₀) : ℝ))
      atTop (𝓝 (Real.exp (c - ε₀))) := by
  have h := tendsto_stepIndex_add_succ_div_stepIndex_add
    (-T + ((i : ℝ) + 1) * c) (-T + (i : ℝ) * c + ε₀)
  rw [show (-T + ((i : ℝ) + 1) * c) - (-T + (i : ℝ) * c + ε₀) = c - ε₀ by ring] at h
  exact h.congr fun n ↦ by congr 2 <;> ring_nf

/-- Elementary exponential upper bound $e^{c - \varepsilon_0} + \varepsilon_0 \le 2 + c$ whenever
$0 \le c - \varepsilon_0 \le 1$. -/
theorem exp_sub_add_le_two_add {c ε₀ : ℝ} (h₀ : 0 ≤ c - ε₀) (h₁ : c - ε₀ ≤ 1) :
    Real.exp (c - ε₀) + ε₀ ≤ 2 + c := by
  set x : ℝ := c - ε₀
  have hexp_le : Real.exp x ≤ 2 + x := by
    rcases le_or_gt x 0.69 with hx69 | hx69
    · have hx_log : x ≤ Real.log 2 :=
        hx69.trans ((by norm_num : (0.69 : ℝ) ≤ 0.6931471803).trans Real.log_two_gt_d9.le)
      have hexp2 : Real.exp x ≤ 2 := by
        simpa [Real.exp_log (by positivity : (0 : ℝ) < 2)] using Real.exp_le_exp.mpr hx_log
      linarith
    · rcases le_or_gt x (3 / 4) with hx75 | hx75
      · have hraw := Real.add_one_le_exp (-(x / 2))
        have h2 : 1 - x / 2 ≤ Real.exp (-(x / 2)) := by linarith
        have hpos : 0 < 1 - x / 2 := by linarith
        rw [Real.exp_neg] at h2
        have hstep : Real.exp (x / 2) ≤ 8 / 5 := ((le_inv_comm₀ hpos (Real.exp_pos _)).mp h2).trans
          ((inv_le_comm₀ hpos (by positivity)).mpr (by linarith))
        calc Real.exp x = Real.exp (x / 2) * Real.exp (x / 2) := by
              rw [← Real.exp_add]; congr 1; ring
          _ ≤ (8 / 5) * (8 / 5) := by gcongr
          _ = 64 / 25 := by norm_num
          _ ≤ 2 + x := by linarith
      · linarith [Real.exp_le_exp.mpr h₁, Real.exp_one_lt_d9.le]
  dsimp [x] at hexp_le; linarith

/-- For any real shift `a` and $\varepsilon_0 > 0$,
$m(t_n + a + \varepsilon_0) - m(t_n + a) \to \infty$ as $n \to \infty$. -/
theorem tendsto_stepIndex_add_sub_atTop (a : ℝ) {ε₀ : ℝ} (hε₀ : 0 < ε₀) :
    Tendsto (fun n : ℕ ↦ stepIndex (harmonicTime n + a + ε₀) - stepIndex (harmonicTime n + a))
      atTop atTop := by
  have hdiff_lim : Tendsto (fun n : ℕ ↦ ((stepIndex (harmonicTime n + (a + ε₀)) : ℝ) -
      (stepIndex (harmonicTime n + a) : ℝ)) / (n : ℝ)) atTop
      (𝓝 (Real.exp (a + ε₀) - Real.exp a)) := by
    simpa [sub_div] using
      (tendsto_stepIndex_add_div_exp (a + ε₀)).sub (tendsto_stepIndex_add_div_exp a)
  have hexp_pos : 0 < Real.exp (a + ε₀) - Real.exp a :=
    sub_pos.mpr (Real.exp_lt_exp.mpr (by linarith))
  have hreal_top : Tendsto (fun n : ℕ ↦ (stepIndex (harmonicTime n + a + ε₀) : ℝ) -
      (stepIndex (harmonicTime n + a) : ℝ)) atTop atTop := by
    refine (tendsto_natCast_atTop_atTop.atTop_mul_pos hexp_pos hdiff_lim).congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    rw [add_assoc, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (by omega))]
  rw [tendsto_atTop_atTop] at hreal_top ⊢
  intro b; obtain ⟨N, hN⟩ := hreal_top (b : ℝ); refine ⟨N, fun n hn ↦ ?_⟩
  have hcast := Nat.cast_sub (R := ℝ) (stepIndex_mono (by linarith :
    harmonicTime n + a ≤ harmonicTime n + a + ε₀))
  exact Nat.cast_le.mp (hcast ▸ hN n hn)

/-- Block-grid step-count divergence: for $\varepsilon_0 > 0$,
$m(t_n - T + ic + \varepsilon_0) - m(t_n - T + ic) \to \infty$ as $n \to \infty$. -/
theorem tendsto_stepIndex_block_sub_atTop (T c : ℝ) (i : ℕ) {ε₀ : ℝ} (hε₀ : 0 < ε₀) :
    Tendsto (fun n : ℕ ↦
        stepIndex (harmonicTime n - T + (i : ℝ) * c + ε₀) -
          stepIndex (harmonicTime n - T + (i : ℝ) * c)) atTop atTop :=
  (tendsto_stepIndex_add_sub_atTop (-T + (i : ℝ) * c) hε₀).congr fun _ ↦ by congr 1 <;> ring_nf

section CesaroToHarmonic

private lemma sum_Ico_eq_sum_range_add {M₀ : Type*} [AddCommMonoid M₀] {N M : ℕ} (hNM : N ≤ M)
    (f : ℕ → M₀) : ∑ k ∈ Finset.Ico N M, f k = ∑ j ∈ Finset.range (M - N), f (N + j) := by
  induction M, hNM using Nat.le_induction with
  | base => simp
  | succ m hNm ih =>
    rw [Finset.sum_Ico_succ_top hNm, ih, Nat.succ_sub hNm, Finset.sum_range_succ,
      Nat.add_sub_of_le hNm]

variable {E : Type*}

section Module
variable [AddCommGroup E] [Module ℝ E]

/-- Shifted Cesàro average $V_r = (N + r + 1)^{-1} \sum_{k = m_0}^{N + r} w_k$. -/
noncomputable def cesaroShiftAvg (w : ℕ → E) (m₀ N r : ℕ) : E :=
  (((N + r + 1 : ℕ) : ℝ)⁻¹) • ∑ k ∈ Finset.Icc m₀ (N + r), w k

/-- Definitional expansion of `cesaroShiftAvg w m₀ N r`. -/
theorem cesaroShiftAvg_def (w : ℕ → E) (m₀ N r : ℕ) :
    cesaroShiftAvg w m₀ N r = (((N + r + 1 : ℕ) : ℝ)⁻¹) • ∑ k ∈ Finset.Icc m₀ (N + r), w k := rfl

/-- Initial value $V_0 = (N + 1)^{-1} \sum_{k = m_0}^N w_k$ at shift `0`. -/
@[simp, grind =] theorem cesaroShiftAvg_zero (w : ℕ → E) (m₀ N : ℕ) :
    cesaroShiftAvg w m₀ N 0 = (((N + 1 : ℕ) : ℝ)⁻¹) • ∑ k ∈ Finset.Icc m₀ N, w k := by
  simp [cesaroShiftAvg]

/-- One-step recursion: $V_{r+1} - V_r = (N + r + 2)^{-1} (w_{N + r + 1} - V_r)$ for $m_0 \le N$. -/
theorem cesaroShiftAvg_succ_sub (w : ℕ → E) {m₀ N : ℕ} (hmN : m₀ ≤ N) (r : ℕ) :
    cesaroShiftAvg w m₀ N (r + 1) - cesaroShiftAvg w m₀ N r =
      (((N + r + 2 : ℕ) : ℝ)⁻¹) • (w (N + r + 1) - cesaroShiftAvg w m₀ N r) := by
  have hsum := Finset.sum_Icc_succ_top (by omega : m₀ ≤ N + r + 1) w
  have hmul1 : (((N + r + 1 : ℕ) : ℝ)) • cesaroShiftAvg w m₀ N r =
      ∑ k ∈ Finset.Icc m₀ (N + r), w k := by
    rw [cesaroShiftAvg_def, smul_smul, mul_inv_cancel₀ (by positivity), one_smul]
  have hstep : cesaroShiftAvg w m₀ N (r + 1) = (((N + r + 2 : ℕ) : ℝ)⁻¹) •
      ((((N + r + 2 : ℕ) : ℝ) - 1) • cesaroShiftAvg w m₀ N r + w (N + r + 1)) := by
    rw [show ((N + r + 2 : ℕ) : ℝ) - 1 = ((N + r + 1 : ℕ) : ℝ) by push_cast; ring,
      hmul1, ← hsum, cesaroShiftAvg_def]; rfl
  rw [hstep, sub_smul, one_smul, smul_add, smul_sub, smul_smul,
    inv_mul_cancel₀ (by positivity : (((N + r + 2 : ℕ) : ℝ)) ≠ 0), one_smul, smul_sub]; abel

/-- Telescoped recursion: $V_r = V_0 + \sum_{j=0}^{r-1} (N + j + 2)^{-1} (w_{N + j + 1} - V_j)$. -/
theorem cesaroShiftAvg_eq_add_sum (w : ℕ → E) {m₀ N : ℕ} (hmN : m₀ ≤ N) (r : ℕ) :
    cesaroShiftAvg w m₀ N r = cesaroShiftAvg w m₀ N 0 + ∑ j ∈ Finset.range r,
      (((N + j + 2 : ℕ) : ℝ)⁻¹) • (w (N + j + 1) - cesaroShiftAvg w m₀ N j) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Finset.sum_range_succ, ← add_assoc, ← ih]
    exact sub_eq_iff_eq_add'.mp (cesaroShiftAvg_succ_sub w hmN r)

/-- Exact Cesàro-to-harmonic summation-by-parts identity (`Finset.range` form). -/
theorem sum_inv_smul_eq_cesaroShiftAvg (w : ℕ → E) {m₀ N : ℕ} (hmN : m₀ ≤ N) (r : ℕ) :
    ∑ j ∈ Finset.range r, (((N + j + 2 : ℕ) : ℝ)⁻¹) • w (N + j + 1) =
      cesaroShiftAvg w m₀ N r - cesaroShiftAvg w m₀ N 0 +
        ∑ j ∈ Finset.range r, (((N + j + 2 : ℕ) : ℝ)⁻¹) • cesaroShiftAvg w m₀ N j := by
  have hrec := cesaroShiftAvg_eq_add_sum w hmN r
  have hsplit : ∑ j ∈ Finset.range r,
      (((N + j + 2 : ℕ) : ℝ)⁻¹) • (w (N + j + 1) - cesaroShiftAvg w m₀ N j) =
      (∑ j ∈ Finset.range r, (((N + j + 2 : ℕ) : ℝ)⁻¹) • w (N + j + 1)) -
        ∑ j ∈ Finset.range r, (((N + j + 2 : ℕ) : ℝ)⁻¹) • cesaroShiftAvg w m₀ N j := by
    simp_rw [smul_sub, Finset.sum_sub_distrib]
  rw [hrec, add_sub_cancel_left, hsplit, sub_add_cancel]

/-- Exact Cesàro-to-harmonic summation-by-parts identity (`Finset.Ico` form). -/
theorem sum_Ico_inv_smul_succ_eq_cesaroShiftAvg (w : ℕ → E) {m₀ N M : ℕ}
    (hmN : m₀ ≤ N) (hNM : N ≤ M) :
    ∑ k ∈ Finset.Ico N M, ((k : ℝ) + 2)⁻¹ • w (k + 1) =
      cesaroShiftAvg w m₀ N (M - N) - cesaroShiftAvg w m₀ N 0 +
        ∑ j ∈ Finset.range (M - N), (((N + j + 2 : ℕ) : ℝ)⁻¹) • cesaroShiftAvg w m₀ N j := by
  rw [← sum_inv_smul_eq_cesaroShiftAvg w hmN (M - N),
    sum_Ico_eq_sum_range_add hNM (fun k ↦ ((k : ℝ) + 2)⁻¹ • w (k + 1))]
  exact Finset.sum_congr rfl fun j _ ↦ by push_cast; rfl

end Module

section Normed
variable [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- Contraction bound comparing `cesaroShiftAvg` to the empirical average over $[m_0, N + r]$. -/
theorem norm_cesaroShiftAvg_le (w : ℕ → E) {m₀ N : ℕ} (hmN : m₀ ≤ N) (r : ℕ) :
    ‖cesaroShiftAvg w m₀ N r‖ ≤
      ‖(((N - m₀ + r + 1 : ℕ) : ℝ)⁻¹) • ∑ k ∈ Finset.Icc m₀ (N + r), w k‖ := by
  have hpos1 : (0 : ℝ) < ((N - m₀ + r + 1 : ℕ) : ℝ) := by positivity
  have hpos2 : (0 : ℝ) < ((N + r + 1 : ℕ) : ℝ) := by positivity
  rw [cesaroShiftAvg_def, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hpos2), abs_of_pos (inv_pos.mpr hpos1)]
  exact mul_le_mul_of_nonneg_right (inv_anti₀ hpos1 (Nat.cast_le.mpr (by omega))) (norm_nonneg _)

/-- Norm bound for $\sum_{k=N}^{M-1} (k + 2)^{-1} w_{k+1}$ from uniform bounds $\|V_j\| \le B$. -/
theorem norm_sum_Ico_inv_smul_succ_le {w : ℕ → E} {m₀ N M : ℕ} {B : ℝ}
    (hmN : m₀ ≤ N) (hNM : N ≤ M) (hV : ∀ j ≤ M - N, ‖cesaroShiftAvg w m₀ N j‖ ≤ B) :
    ‖∑ k ∈ Finset.Ico N M, ((k : ℝ) + 2)⁻¹ • w (k + 1)‖ ≤
      B * (2 + (harmonicTime M - harmonicTime N)) := by
  rw [sum_Ico_inv_smul_succ_eq_cesaroShiftAvg w hmN hNM]
  have h1 : ‖cesaroShiftAvg w m₀ N (M - N) - cesaroShiftAvg w m₀ N 0‖ ≤ 2 * B := by
    linarith [(norm_sub_le (cesaroShiftAvg w m₀ N (M - N)) (cesaroShiftAvg w m₀ N 0)).trans
      (add_le_add (hV (M - N) le_rfl) (hV 0 (Nat.zero_le _)))]
  have h2 : ‖∑ j ∈ Finset.range (M - N),
      (((N + j + 2 : ℕ) : ℝ)⁻¹) • cesaroShiftAvg w m₀ N j‖ ≤
      B * (harmonicTime M - harmonicTime N) := by
    refine (norm_sum_le _ _).trans
      ((Finset.sum_le_sum (g := fun j : ℕ ↦ B * (((N + j : ℕ) : ℝ) + 2)⁻¹) fun j hj ↦ ?_).trans ?_)
    · rw [Finset.mem_range] at hj
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), mul_comm,
        show (((N + j + 2 : ℕ) : ℝ)⁻¹) = (((N + j : ℕ) : ℝ) + 2)⁻¹ by push_cast; ring]
      exact mul_le_mul_of_nonneg_right (hV j (le_of_lt hj)) (by positivity)
    · rw [← Finset.mul_sum, harmonicTime_sub_harmonicTime hNM,
        sum_Ico_eq_sum_range_add hNM (fun k : ℕ ↦ ((k : ℝ) + 2)⁻¹)]
  calc ‖cesaroShiftAvg w m₀ N (M - N) - cesaroShiftAvg w m₀ N 0 +
      ∑ j ∈ Finset.range (M - N), (((N + j + 2 : ℕ) : ℝ)⁻¹) • cesaroShiftAvg w m₀ N j‖
      ≤ 2 * B + B * (harmonicTime M - harmonicTime N) := (norm_add_le _ _).trans (add_le_add h1 h2)
    _ = B * (2 + (harmonicTime M - harmonicTime N)) := by ring

end Normed
end CesaroToHarmonic

end Papers.arxiv_2304_01384
