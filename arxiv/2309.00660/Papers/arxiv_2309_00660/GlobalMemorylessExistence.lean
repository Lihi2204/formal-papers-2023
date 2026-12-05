module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roberto Beneduci, Giovanni Mascali,
   "Forest fire spreading: a nonlinear stochastic model continuous in space and time",
   arXiv:2309.00660 (v1), https://arxiv.org/abs/2309.00660. Original paper copyright (c) 2023
   Roberto Beneduci, Giovanni Mascali, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2309_00660.BanachFieldSpace
public import Papers.arxiv_2309_00660.BurningProcess
public import Papers.arxiv_2309_00660.MemorylessModel
public import Papers.arxiv_2309_00660.MemorylessOperators
public import Papers.arxiv_2309_00660.ExistenceMemoryless
public import Papers.arxiv_2309_00660.PositiveDefiniteness

/-!
# Global Existence of Solutions in the Memoryless Forest Fire Model

Formalization in Lean 4 (under standard Lean axioms) of the inductive step-by-step window
extension across $[kT, (k+1)T]$ ($k \in \mathbb{N}$) and pasting into a global time-continuous,
spatially measurable, non-negative solution $(\psi^F, \psi^G)$ on $[0, \infty) \times X$ of the
memoryless forest-fire integral system from the Appendix of Roberto Beneduci and Giovanni Mascali,
*Forest fire spreading: a nonlinear stochastic model continuous in space and time*
(`arXiv:2309.00660v1`).

## Main declarations

* `Papers.arxiv_2309_00660.MemorylessGlobalAssumptions`, `.toWindowAssumptions`, `.of_alpha_le`:
  global assumptions on $[0, \infty) \times X$ with window step $T > 0$ and per-window integral
  burning bound $\int_{kT}^{(k+1)T} \alpha(\tau, \mathbf{x})\,d\tau \le 1/2$.
* `Papers.arxiv_2309_00660.memorylessWindowIterInit`, `memorylessWindowAssumptionsAt`,
  `memorylessWindowIter`, `memorylessWindowIndex`, `mem_window_memorylessWindowIndex`:
  inductive local Banach fixed points across $[nT, (n+1)T]$ and window index selector.
* `Papers.arxiv_2309_00660.memorylessGlobalSolF`, `memorylessGlobalSolG`,
  `memorylessGlobalSol`, `memorylessGlobalSol_eq_windowIter`:
  glued global solution on $[0, \infty) \times X$ and agreement with each local window solution.
* `Papers.arxiv_2309_00660.memorylessGlobalSol_bounds`, `memorylessGlobalSol_continuousOn`,
  `memorylessGlobalSol_measurable`, `memorylessGlobalSol_solves_system1`,
  `memorylessGlobalSol_solves_signed_system`:
  global non-negativity and $M$-cap, time continuity on $[0, \infty)$, spatial measurability, and
  satisfaction of both the $|\psi^F|$ and signed memoryless integral systems.

## Source correspondence

- `Beneduci_Mascali_Manuscript_Arxiv.tex`, Appendix Subsection "Existence and uniqueness of
  solutions I" (`\label{S2}`, lines 884–891 and 1043–1181).

## Formalization Notes

None.
-/

public section

open MeasureTheory Filter Set Function
open scoped Topology Interval

namespace Papers.arxiv_2309_00660

/-! ### 1. Global Memoryless Assumptions and Inductive Window Iteration -/

section GlobalExistence

variable {X : Type*} [MeasurableSpace X]

/-- Global standing assumptions on a finite-measure spatial domain $(X, \mu)$ and $[0, \infty)$
with uniform time step $T > 0$ and initial densities $(f, g)$:
* $\mu(X) \ne \top$, $M > 0$, $0 \le f(\mathbf{x})$, $0 \le g(\mathbf{x})$, and
  $f(\mathbf{x}) + g(\mathbf{x}) \le M$,
* $0 \le W(\tau, \mathbf{x}, \mathbf{y}) \le \overline{W}$ for $\tau \ge 0$ with
  $\overline{W} \ge 0$,
* $0 \le \alpha(\tau, \mathbf{x})$ for $\tau \ge 0$, interval integrability of
  $\alpha(\cdot, \mathbf{x})$ on $[kT, (k+1)T]$, and
  $\int_{kT}^{(k+1)T} \alpha(\tau, \mathbf{x})\,d\tau \le 1/2$ for all $k \in \mathbb{N}$,
* $2 M \mu.\mathrm{real}(X)\,\overline{W}\,T \le 1/4$. -/
structure MemorylessGlobalAssumptions (μ : Measure X) (alpha : ℝ → X → ℝ)
    (W : ℝ → X → X → ℝ) (T M W_bar : ℝ) (f g : X → ℝ) : Prop where
  /-- Strictly positive window step $T > 0$. -/
  T_pos : 0 < T
  /-- Positive uniform density cap $M > 0$. -/
  M_pos : 0 < M
  /-- Non-negative kernel bound $\overline{W} \ge 0$. -/
  W_bar_nonneg : 0 ≤ W_bar
  /-- Finiteness of total spatial measure $\mu(X) \ne \top$, guarding $\mu.\mathrm{real}(X)$. -/
  univ_ne_top : μ Set.univ ≠ ⊤
  /-- Non-negative initial firing density $f(\mathbf{x}) \ge 0$. -/
  f_nonneg : ∀ x, 0 ≤ f x
  /-- Non-negative initial green density $g(\mathbf{x}) \ge 0$. -/
  g_nonneg : ∀ x, 0 ≤ g x
  /-- Initial total density cap $f(\mathbf{x}) + g(\mathbf{x}) \le M$. -/
  f_add_g_le : ∀ x, f x + g x ≤ M
  /-- Measurability of the initial firing density $f$. -/
  f_meas : Measurable f
  /-- Measurability of the initial green density $g$. -/
  g_meas : Measurable g
  /-- Non-negativity of the kernel $W(\tau, \mathbf{x}, \mathbf{y}) \ge 0$ for $\tau \ge 0$. -/
  W_nonneg : ∀ tau ≥ 0, ∀ x y, 0 ≤ W tau x y
  /-- Uniform kernel bound $W(\tau, \mathbf{x}, \mathbf{y}) \le \overline{W}$ for $\tau \ge 0$. -/
  W_le : ∀ tau ≥ 0, ∀ x y, W tau x y ≤ W_bar
  /-- Joint measurability of $W(\tau, \mathbf{x}, \mathbf{y})$ on
  $\mathbb{R} \times X \times X$. -/
  W_meas : Measurable (fun p : ℝ × X × X ↦ W p.1 p.2.1 p.2.2)
  /-- Non-negativity of the burning rate $\alpha(\tau, \mathbf{x}) \ge 0$ for $\tau \ge 0$. -/
  alpha_nonneg : ∀ tau ≥ 0, ∀ x, 0 ≤ alpha tau x
  /-- Joint measurability of $\alpha(\tau, \mathbf{x})$ in $(\tau, \mathbf{x})$. -/
  alpha_meas : Measurable (Function.uncurry alpha)
  /-- Interval integrability of $\alpha(\cdot, \mathbf{x})$ on each window $[kT, kT + T]$. -/
  alpha_intervalIntegrable : ∀ (k : ℕ) (x : X),
    IntervalIntegrable (fun tau ↦ alpha tau x) volume ((k : ℝ) * T) ((k : ℝ) * T + T)
  /-- Per-window integral burning-rate bound
  $\int_{kT}^{kT + T} \alpha(\tau, \mathbf{x})\,d\tau \le 1/2$ for every $k \in \mathbb{N}$. -/
  alpha_integral_le : ∀ (k : ℕ) (x : X),
    ∫ tau in ((k : ℝ) * T)..((k : ℝ) * T + T), alpha tau x ≤ 1 / 2
  /-- Contraction step smallness $2 M \mu.\mathrm{real}(X)\,\overline{W}\,T \le 1/4$. -/
  step_small : 2 * M * μ.real Set.univ * W_bar * T ≤ 1 / 4

variable {μ : Measure X} {alpha : ℝ → X → ℝ} {W : ℝ → X → X → ℝ}
  {T M W_bar : ℝ} {f g : X → ℝ}

/-- `MemorylessGlobalAssumptions` entails `IsFiniteMeasure μ` via `univ_ne_top`. -/
theorem MemorylessGlobalAssumptions.isFiniteMeasure
    (hg : MemorylessGlobalAssumptions μ alpha W T M W_bar f g) : IsFiniteMeasure μ :=
  ⟨hg.univ_ne_top.lt_top⟩

/-- Specialization of `MemorylessGlobalAssumptions` to `MemorylessWindowAssumptions` on the
$k$-th window $[kT, kT + T]$ given admissible window-initial densities $(f_a, g_a)$. -/
theorem MemorylessGlobalAssumptions.toWindowAssumptions
    (hg : MemorylessGlobalAssumptions μ alpha W T M W_bar f g)
    (k : ℕ) {fa ga : X → ℝ}
    (hfa_nn : ∀ x, 0 ≤ fa x) (hga_nn : ∀ x, 0 ≤ ga x)
    (hsum : ∀ x, fa x + ga x ≤ M)
    (hfa_meas : Measurable fa) (hga_meas : Measurable ga) :
    MemorylessWindowAssumptions μ alpha W ((k : ℝ) * T) ((k : ℝ) * T + T) M W_bar fa ga := by
  have hk_nn : 0 ≤ (k : ℝ) * T := mul_nonneg (Nat.cast_nonneg k) hg.T_pos.le
  exact
    { a_lt_b := by linarith [hg.T_pos], M_pos := hg.M_pos, W_bar_nonneg := hg.W_bar_nonneg,
      univ_ne_top := hg.univ_ne_top, fa_nonneg := hfa_nn, ga_nonneg := hga_nn,
      fa_add_ga_le := hsum, fa_meas := hfa_meas, ga_meas := hga_meas,
      W_nonneg := fun tau htau ↦ hg.W_nonneg tau (hk_nn.trans htau.1),
      W_le := fun tau htau ↦ hg.W_le tau (hk_nn.trans htau.1), W_meas := hg.W_meas,
      alpha_nonneg := fun tau htau ↦ hg.alpha_nonneg tau (hk_nn.trans htau.1),
      alpha_meas := hg.alpha_meas, alpha_intervalIntegrable := hg.alpha_intervalIntegrable k,
      alpha_integral_le := hg.alpha_integral_le k,
      step_small := by simpa only [add_sub_cancel_left] using hg.step_small }

/-- Convenience constructor building `MemorylessGlobalAssumptions` when the burning rate satisfies
a uniform upper bound $0 \le \alpha(\tau, \mathbf{x}) \le \overline{\alpha}$ for $\tau \ge 0$ with
$\overline{\alpha} T \le 1 / 2$. -/
theorem MemorylessGlobalAssumptions.of_alpha_le {alpha_bar : ℝ}
    (hT : 0 < T) (hM : 0 < M) (hW_bar : 0 ≤ W_bar) (huniv : μ Set.univ ≠ ⊤)
    (hf_nn : ∀ x, 0 ≤ f x) (hg_nn : ∀ x, 0 ≤ g x) (hf_add_g : ∀ x, f x + g x ≤ M)
    (hf_meas : Measurable f) (hg_meas : Measurable g)
    (hW_nn : ∀ tau ≥ 0, ∀ x y, 0 ≤ W tau x y)
    (hW_le : ∀ tau ≥ 0, ∀ x y, W tau x y ≤ W_bar)
    (hW_meas : Measurable (fun p : ℝ × X × X ↦ W p.1 p.2.1 p.2.2))
    (halpha_nn : ∀ tau ≥ 0, ∀ x, 0 ≤ alpha tau x)
    (halpha_le : ∀ tau ≥ 0, ∀ x, alpha tau x ≤ alpha_bar)
    (halpha_meas : Measurable (Function.uncurry alpha))
    (halpha_step : alpha_bar * T ≤ 1 / 2)
    (hstep : 2 * M * μ.real Set.univ * W_bar * T ≤ 1 / 4) :
    MemorylessGlobalAssumptions μ alpha W T M W_bar f g := by
  have hint : ∀ (k : ℕ) (x : X),
      IntervalIntegrable (fun tau ↦ alpha tau x) volume ((k : ℝ) * T) ((k : ℝ) * T + T) := by
    intro k x
    have hk_nn : 0 ≤ (k : ℝ) * T := mul_nonneg (Nat.cast_nonneg k) hT.le
    have hmeas : Measurable (fun tau ↦ alpha tau x) :=
      halpha_meas.comp (measurable_id.prodMk measurable_const)
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith)]
    refine IntegrableOn.of_bound measure_Icc_lt_top hmeas.aestronglyMeasurable alpha_bar ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with tau htau
    rw [Real.norm_eq_abs, abs_of_nonneg (halpha_nn tau (hk_nn.trans htau.1) x)]
    exact halpha_le tau (hk_nn.trans htau.1) x
  exact
    { T_pos := hT, M_pos := hM, W_bar_nonneg := hW_bar, univ_ne_top := huniv,
      f_nonneg := hf_nn, g_nonneg := hg_nn, f_add_g_le := hf_add_g,
      f_meas := hf_meas, g_meas := hg_meas, W_nonneg := hW_nn, W_le := hW_le, W_meas := hW_meas,
      alpha_nonneg := halpha_nn, alpha_meas := halpha_meas, alpha_intervalIntegrable := hint,
      alpha_integral_le := fun k x ↦ by
        have hk_nn : 0 ≤ (k : ℝ) * T := mul_nonneg (Nat.cast_nonneg k) hT.le
        calc ∫ tau in ((k : ℝ) * T)..((k : ℝ) * T + T), alpha tau x
            ≤ ∫ _ in ((k : ℝ) * T)..((k : ℝ) * T + T), alpha_bar :=
              intervalIntegral.integral_mono_on (by linarith) (hint k x)
                intervalIntegrable_const fun tau htau ↦ halpha_le tau (hk_nn.trans htau.1) x
          _ = alpha_bar * T := by rw [intervalIntegral.integral_const, smul_eq_mul]; ring
          _ ≤ 1 / 2 := halpha_step,
      step_small := hstep }

/-- Inductive initial densities $(f_{nT}, g_{nT})$ at the left endpoint of $[nT, nT + T]$
together with their non-negativity, sum bound $f_{nT} + g_{nT} \le M$, and measurability. -/
noncomputable def memorylessWindowIterInit
    (hg : MemorylessGlobalAssumptions μ alpha W T M W_bar f g) :
    (n : ℕ) → Σ' (fa ga : X → ℝ),
      PLift ((∀ x, 0 ≤ fa x) ∧ (∀ x, 0 ≤ ga x) ∧ (∀ x, fa x + ga x ≤ M) ∧
        Measurable fa ∧ Measurable ga)
  | 0 => ⟨f, g, ⟨⟨hg.f_nonneg, hg.g_nonneg, hg.f_add_g_le, hg.f_meas, hg.g_meas⟩⟩⟩
  | n + 1 =>
    let prev := memorylessWindowIterInit hg n
    let hp_n := hg.toWindowAssumptions n prev.2.2.down.1 prev.2.2.down.2.1
      prev.2.2.down.2.2.1 prev.2.2.down.2.2.2.1 prev.2.2.down.2.2.2.2
    let fix_n := memorylessWindowFixedPt hp_n
    let t_end : Icc ((n : ℝ) * T) ((n : ℝ) * T + T) :=
      ⟨(n : ℝ) * T + T, by linarith [hg.T_pos], le_rfl⟩
    ⟨fun x ↦ fix_n.1.1 x t_end, fun x ↦ fix_n.1.2 x t_end, ⟨⟨
      fun x ↦ by
        have h := memorylessWindowFixedPt_firing_nonneg hp_n t_end.2 x
        rwa [boundedTimeFieldExtend_of_mem hp_n.a_lt_b.le _ t_end.2] at h,
      fun x ↦ (fix_n.2.1 t_end x).1,
      fun x ↦ by
        have hs := memorylessWindowFixedPt_signed_and_sum_le hp_n t_end.2 x
        simpa only [boundedTimeFieldExtend_of_mem hp_n.a_lt_b.le _ t_end.2] using
          hs.2.2.2.2.2.1.trans hs.2.2.2.2.2.2,
      fix_n.property.2.2.1 t_end,
      fix_n.property.2.2.2 t_end⟩⟩⟩

/-- Window assumptions on $[nT, nT + T]$ produced by the inductive construction. -/
theorem memorylessWindowAssumptionsAt
    (hg : MemorylessGlobalAssumptions μ alpha W T M W_bar f g) (n : ℕ) :
    MemorylessWindowAssumptions μ alpha W ((n : ℝ) * T) ((n : ℝ) * T + T) M W_bar
      (memorylessWindowIterInit hg n).1 (memorylessWindowIterInit hg n).2.1 :=
  let prev := memorylessWindowIterInit hg n
  hg.toWindowAssumptions n prev.2.2.down.1 prev.2.2.down.2.1
    prev.2.2.down.2.2.1 prev.2.2.down.2.2.2.1 prev.2.2.down.2.2.2.2

/-- Local Banach fixed point on the $n$-th window $[nT, nT + T]$. -/
@[expose] noncomputable def memorylessWindowIter
    (hg : MemorylessGlobalAssumptions μ alpha W T M W_bar f g) (n : ℕ) :
    memorylessInvariantSet ((n : ℝ) * T) ((n : ℝ) * T + T) M
      (memorylessWindowIterInit hg n).2.1 :=
  memorylessWindowFixedPt (memorylessWindowAssumptionsAt hg n)

/-- Initial firing density at step $0$ of `memorylessWindowIterInit` equals $f$. -/
@[simp, grind =] theorem memorylessWindowIterInit_zero_fst
    (hg : MemorylessGlobalAssumptions μ alpha W T M W_bar f g) :
    (memorylessWindowIterInit hg 0).1 = f := by rfl

/-- Initial green density at step $0$ of `memorylessWindowIterInit` equals $g$. -/
@[simp, grind =] theorem memorylessWindowIterInit_zero_snd
    (hg : MemorylessGlobalAssumptions μ alpha W T M W_bar f g) :
    (memorylessWindowIterInit hg 0).2.1 = g := by rfl

/-- Initial firing density at step $n + 1$ equals the terminal value of
`memorylessWindowIter hg n` at $nT + T$. -/
theorem memorylessWindowIterInit_succ_fst
    (hg : MemorylessGlobalAssumptions μ alpha W T M W_bar f g) (n : ℕ) (x : X) :
    (memorylessWindowIterInit hg (n + 1)).1 x =
      boundedTimeFieldExtend (memorylessWindowAssumptionsAt hg n).a_lt_b.le
        (memorylessWindowIter hg n).1.1 ((n : ℝ) * T + T) x := by
  rw [boundedTimeFieldExtend_of_mem (memorylessWindowAssumptionsAt hg n).a_lt_b.le _
    ⟨by linarith [hg.T_pos], le_rfl⟩]; rfl

/-- Initial green density at step $n + 1$ equals the terminal value of
`memorylessWindowIter hg n` at $nT + T$. -/
theorem memorylessWindowIterInit_succ_snd
    (hg : MemorylessGlobalAssumptions μ alpha W T M W_bar f g) (n : ℕ) (x : X) :
    (memorylessWindowIterInit hg (n + 1)).2.1 x =
      boundedTimeFieldExtend (memorylessWindowAssumptionsAt hg n).a_lt_b.le
        (memorylessWindowIter hg n).1.2 ((n : ℝ) * T + T) x := by
  rw [boundedTimeFieldExtend_of_mem (memorylessWindowAssumptionsAt hg n).a_lt_b.le _
    ⟨by linarith [hg.T_pos], le_rfl⟩]; rfl

/-! ### 2. Glued Global Solution on $[0, \infty)$ and Main Properties -/

/-- Window index $n = \lfloor \max(t, 0) / T \rfloor$ locating $t \ge 0$ in $[nT, nT + T)$. -/
noncomputable def memorylessWindowIndex (T t : ℝ) : ℕ := Nat.floor (max t 0 / T)

/-- Definitional unfolding of `memorylessWindowIndex`. -/
theorem memorylessWindowIndex_def (T t : ℝ) :
    memorylessWindowIndex T t = Nat.floor (max t 0 / T) := by rfl

/-- Every $t \ge 0$ belongs to the closed window $[nT, nT + T]$ with
$n = \mathrm{memorylessWindowIndex}\,T\,t$. -/
theorem mem_window_memorylessWindowIndex {t : ℝ} (hT : 0 < T) (ht : 0 ≤ t) :
    t ∈ Icc ((memorylessWindowIndex T t : ℝ) * T) ((memorylessWindowIndex T t : ℝ) * T + T) := by
  have h1 : (memorylessWindowIndex T t : ℝ) ≤ t / T := by
    rw [memorylessWindowIndex_def, max_eq_left ht]; exact Nat.floor_le (div_nonneg ht hT.le)
  have h2 : t / T < (memorylessWindowIndex T t : ℝ) + 1 := by
    rw [memorylessWindowIndex_def, max_eq_left ht]; exact Nat.lt_floor_add_one _
  exact ⟨(le_div_iff₀ hT).mp h1, by linarith [(div_lt_iff₀ hT).mp h2]⟩

/-- Glued global firing solution $\psi^F(t, \mathbf{x})$ on $[0, \infty) \times X$ obtained by
pasting the inductive local Banach fixed points across $[nT, nT + T]$. -/
noncomputable def memorylessGlobalSolF
    (hg : MemorylessGlobalAssumptions μ alpha W T M W_bar f g) (t : ℝ) (x : X) : ℝ :=
  if 0 ≤ t then
    let n := memorylessWindowIndex T t
    boundedTimeFieldExtend (memorylessWindowAssumptionsAt hg n).a_lt_b.le
      (memorylessWindowIter hg n).1.1 t x
  else f x

/-- Glued global green solution $\psi^G(t, \mathbf{x})$ on $[0, \infty) \times X$ obtained by
pasting the inductive local Banach fixed points across $[nT, nT + T]$. -/
noncomputable def memorylessGlobalSolG
    (hg : MemorylessGlobalAssumptions μ alpha W T M W_bar f g) (t : ℝ) (x : X) : ℝ :=
  if 0 ≤ t then
    let n := memorylessWindowIndex T t
    boundedTimeFieldExtend (memorylessWindowAssumptionsAt hg n).a_lt_b.le
      (memorylessWindowIter hg n).1.2 t x
  else g x

/-- Glued global solution pair $(\psi^F, \psi^G)$ on $[0, \infty) \times X$. -/
noncomputable def memorylessGlobalSol
    (hg : MemorylessGlobalAssumptions μ alpha W T M W_bar f g) : (ℝ → X → ℝ) × (ℝ → X → ℝ) :=
  (memorylessGlobalSolF hg, memorylessGlobalSolG hg)

/-- First component of `memorylessGlobalSol`. -/
@[simp, grind =] theorem memorylessGlobalSol_fst
    (hg : MemorylessGlobalAssumptions μ alpha W T M W_bar f g) :
    (memorylessGlobalSol hg).1 = memorylessGlobalSolF hg := by rfl

/-- Second component of `memorylessGlobalSol`. -/
@[simp, grind =] theorem memorylessGlobalSol_snd
    (hg : MemorylessGlobalAssumptions μ alpha W T M W_bar f g) :
    (memorylessGlobalSol hg).2 = memorylessGlobalSolG hg := by rfl

private lemma memorylessWindowIndex_eq_zero_of_zero (T : ℝ) : memorylessWindowIndex T 0 = 0 := by
  simp [memorylessWindowIndex_def]

private lemma memorylessGlobalSolF_of_idx
    (hg : MemorylessGlobalAssumptions μ alpha W T M W_bar f g)
    {t : ℝ} (ht : 0 ≤ t) {n : ℕ} (hidx : memorylessWindowIndex T t = n) (x : X) :
    memorylessGlobalSolF hg t x =
      boundedTimeFieldExtend (memorylessWindowAssumptionsAt hg n).a_lt_b.le
        (memorylessWindowIter hg n).1.1 t x := by
  rw [memorylessGlobalSolF]; split_ifs; subst hidx; rfl

private lemma memorylessGlobalSolG_of_idx
    (hg : MemorylessGlobalAssumptions μ alpha W T M W_bar f g)
    {t : ℝ} (ht : 0 ≤ t) {n : ℕ} (hidx : memorylessWindowIndex T t = n) (x : X) :
    memorylessGlobalSolG hg t x =
      boundedTimeFieldExtend (memorylessWindowAssumptionsAt hg n).a_lt_b.le
        (memorylessWindowIter hg n).1.2 t x := by
  rw [memorylessGlobalSolG]; split_ifs; subst hidx; rfl

/-- At $t = 0$, `memorylessGlobalSolF hg` evaluates to the initial firing density $f$. -/
@[simp, grind =] theorem memorylessGlobalSolF_zero
    (hg : MemorylessGlobalAssumptions μ alpha W T M W_bar f g) (x : X) :
    memorylessGlobalSolF hg 0 x = f x := by
  rw [memorylessGlobalSolF_of_idx hg le_rfl (memorylessWindowIndex_eq_zero_of_zero T) x]
  set hp0 := memorylessWindowAssumptionsAt hg 0
  have hmem : (0 : ℝ) ∈ Icc (((0 : ℕ) : ℝ) * T) (((0 : ℕ) : ℝ) * T + T) := by simp [hg.T_pos.le]
  have heq := (memorylessWindowFixedPt_eq hp0 hmem x).1
  change boundedTimeFieldExtend hp0.a_lt_b.le (memorylessWindowFixedPt hp0).1.1 0 x = f x
  rw [heq]; simp only [Nat.cast_zero, zero_mul, memorylessWindowOpF_self,
    memorylessWindowIterInit_zero_fst]

/-- At $t = 0$, `memorylessGlobalSolG hg` evaluates to the initial green density $g$. -/
@[simp, grind =] theorem memorylessGlobalSolG_zero
    (hg : MemorylessGlobalAssumptions μ alpha W T M W_bar f g) (x : X) :
    memorylessGlobalSolG hg 0 x = g x := by
  rw [memorylessGlobalSolG_of_idx hg le_rfl (memorylessWindowIndex_eq_zero_of_zero T) x]
  set hp0 := memorylessWindowAssumptionsAt hg 0
  have hmem : (0 : ℝ) ∈ Icc (((0 : ℕ) : ℝ) * T) (((0 : ℕ) : ℝ) * T + T) := by simp [hg.T_pos.le]
  have heq := (memorylessWindowFixedPt_eq hp0 hmem x).2
  change boundedTimeFieldExtend hp0.a_lt_b.le (memorylessWindowFixedPt hp0).1.2 0 x = g x
  rw [heq]; simp only [Nat.cast_zero, zero_mul, memorylessWindowOpG_self,
    memorylessWindowIterInit_zero_snd]

/-- On every closed window $[nT, nT + T]$, `memorylessGlobalSolF hg` and `memorylessGlobalSolG hg`
agree with the $n$-th local Banach fixed point `memorylessWindowIter hg n`, including at both
endpoints. -/
theorem memorylessGlobalSol_eq_windowIter
    (hg : MemorylessGlobalAssumptions μ alpha W T M W_bar f g)
    (n : ℕ) {t : ℝ} (ht : t ∈ Icc ((n : ℝ) * T) ((n : ℝ) * T + T)) (x : X) :
    memorylessGlobalSolF hg t x =
      boundedTimeFieldExtend (memorylessWindowAssumptionsAt hg n).a_lt_b.le
        (memorylessWindowIter hg n).1.1 t x ∧
    memorylessGlobalSolG hg t x =
      boundedTimeFieldExtend (memorylessWindowAssumptionsAt hg n).a_lt_b.le
        (memorylessWindowIter hg n).1.2 t x := by
  have ht_nn : 0 ≤ t := (mul_nonneg (Nat.cast_nonneg n) hg.T_pos.le).trans ht.1
  rcases eq_or_lt_of_le ht.2 with rfl | hlt
  · have hidx : memorylessWindowIndex T ((n : ℝ) * T + T) = n + 1 := by
      have hdiv : ((n : ℝ) * T + T) / T = (n + 1 : ℕ) := by push_cast; field_simp [hg.T_pos.ne']
      rw [memorylessWindowIndex_def, max_eq_left ht_nn, hdiv, Nat.floor_natCast]
    have ha_eq : (n : ℝ) * T + T = ((n + 1 : ℕ) : ℝ) * T := by push_cast; ring
    set hps := memorylessWindowAssumptionsAt hg (n + 1)
    have heq_succ := memorylessWindowFixedPt_eq hps ⟨le_rfl, by linarith [hg.T_pos]⟩ x
    have hF_succ : memorylessGlobalSolF hg ((n : ℝ) * T + T) x =
        (memorylessWindowIterInit hg (n + 1)).1 x := by
      rw [memorylessGlobalSolF_of_idx hg ht_nn hidx x, ha_eq]
      change boundedTimeFieldExtend hps.a_lt_b.le (memorylessWindowFixedPt hps).1.1
        (((n + 1 : ℕ) : ℝ) * T) x = _; rw [heq_succ.1, memorylessWindowOpF_self]
    have hG_succ : memorylessGlobalSolG hg ((n : ℝ) * T + T) x =
        (memorylessWindowIterInit hg (n + 1)).2.1 x := by
      rw [memorylessGlobalSolG_of_idx hg ht_nn hidx x, ha_eq]
      change boundedTimeFieldExtend hps.a_lt_b.le (memorylessWindowFixedPt hps).1.2
        (((n + 1 : ℕ) : ℝ) * T) x = _; rw [heq_succ.2, memorylessWindowOpG_self]
    exact ⟨hF_succ.trans (memorylessWindowIterInit_succ_fst hg n x),
      hG_succ.trans (memorylessWindowIterInit_succ_snd hg n x)⟩
  · have hidx : memorylessWindowIndex T t = n := by
      rw [memorylessWindowIndex_def, max_eq_left ht_nn,
        Nat.floor_eq_iff (div_nonneg ht_nn hg.T_pos.le)]
      exact ⟨(le_div_iff₀ hg.T_pos).mpr ht.1, (div_lt_iff₀ hg.T_pos).mpr (by linarith)⟩
    exact ⟨memorylessGlobalSolF_of_idx hg ht_nn hidx x,
      memorylessGlobalSolG_of_idx hg ht_nn hidx x⟩

/-- Non-negativity and global total-density bound $\psi^F(t, \mathbf{x}) + \psi^G(t, \mathbf{x})
\le M$ across $[0, \infty) \times X$. -/
theorem memorylessGlobalSol_bounds
    (hg : MemorylessGlobalAssumptions μ alpha W T M W_bar f g)
    {t : ℝ} (ht : 0 ≤ t) (x : X) :
    0 ≤ memorylessGlobalSolF hg t x ∧ 0 ≤ memorylessGlobalSolG hg t x ∧
      memorylessGlobalSolF hg t x + memorylessGlobalSolG hg t x ≤ M := by
  let n := memorylessWindowIndex T t
  have hmem := mem_window_memorylessWindowIndex hg.T_pos ht
  have heq := memorylessGlobalSol_eq_windowIter hg n hmem x
  have hs :=
    memorylessWindowFixedPt_signed_and_sum_le (memorylessWindowAssumptionsAt hg n) hmem x
  rw [heq.1, heq.2]
  exact ⟨hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2.2.1.trans hs.2.2.2.2.2.2⟩

/-- Continuity in time $t \in [0, \infty)$ of `memorylessGlobalSolF hg` and
`memorylessGlobalSolG hg` for every $\mathbf{x} \in X$. -/
theorem memorylessGlobalSol_continuousOn
    (hg : MemorylessGlobalAssumptions μ alpha W T M W_bar f g) (x : X) :
    ContinuousOn (fun t ↦ memorylessGlobalSolF hg t x) (Ici 0) ∧
    ContinuousOn (fun t ↦ memorylessGlobalSolG hg t x) (Ici 0) := by
  have hcov : ∀ (k : ℕ),
      ContinuousOn (fun t ↦ memorylessGlobalSolF hg t x) (Icc 0 (((k + 1 : ℕ) : ℝ) * T)) ∧
      ContinuousOn (fun t ↦ memorylessGlobalSolG hg t x) (Icc 0 (((k + 1 : ℕ) : ℝ) * T)) := by
    intro k
    induction k with
    | zero =>
      have hI : Icc (0 : ℝ) (((0 + 1 : ℕ) : ℝ) * T) =
          Icc (((0 : ℕ) : ℝ) * T) (((0 : ℕ) : ℝ) * T + T) := by simp
      rw [hI]
      exact ⟨(continuous_boundedTimeFieldExtend (memorylessWindowAssumptionsAt hg 0).a_lt_b.le
          (memorylessWindowIter hg 0).1.1 x).continuousOn.congr
            fun t ht ↦ (memorylessGlobalSol_eq_windowIter hg 0 ht x).1,
        (continuous_boundedTimeFieldExtend (memorylessWindowAssumptionsAt hg 0).a_lt_b.le
          (memorylessWindowIter hg 0).1.2 x).continuousOn.congr
            fun t ht ↦ (memorylessGlobalSol_eq_windowIter hg 0 ht x).2⟩
    | succ k ih =>
      have hk_len : (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) * T :=
        mul_nonneg (Nat.cast_nonneg _) hg.T_pos.le
      have hU : Icc (0 : ℝ) (((k + 1 + 1 : ℕ) : ℝ) * T) =
          Icc 0 (((k + 1 : ℕ) : ℝ) * T) ∪
            Icc (((k + 1 : ℕ) : ℝ) * T) (((k + 1 : ℕ) : ℝ) * T + T) := by
        ext t
        have heq_r : (((k + 1 + 1 : ℕ) : ℝ) * T) = ((k + 1 : ℕ) : ℝ) * T + T := by
          push_cast; ring
        rw [heq_r]; simp only [mem_Icc, mem_union]
        exact ⟨fun ⟨h1, h2⟩ ↦ (le_total t (((k + 1 : ℕ) : ℝ) * T)).imp (⟨h1, ·⟩) (⟨·, h2⟩),
          fun h ↦ h.elim (fun ⟨h1, h2⟩ ↦ ⟨h1, h2.trans (by linarith [hg.T_pos])⟩)
            (fun ⟨h1, h2⟩ ↦ ⟨hk_len.trans h1, h2⟩)⟩
      have hF_win := (continuous_boundedTimeFieldExtend
        (memorylessWindowAssumptionsAt hg (k + 1)).a_lt_b.le
        (memorylessWindowIter hg (k + 1)).1.1 x).continuousOn.congr
          fun t ht ↦ (memorylessGlobalSol_eq_windowIter hg (k + 1) ht x).1
      have hG_win := (continuous_boundedTimeFieldExtend
        (memorylessWindowAssumptionsAt hg (k + 1)).a_lt_b.le
        (memorylessWindowIter hg (k + 1)).1.2 x).continuousOn.congr
          fun t ht ↦ (memorylessGlobalSol_eq_windowIter hg (k + 1) ht x).2
      rw [hU]
      exact ⟨ih.1.union_of_isClosed hF_win isClosed_Icc isClosed_Icc,
        ih.2.union_of_isClosed hG_win isClosed_Icc isClosed_Icc⟩
  have hlt_win : ∀ {t : ℝ}, 0 ≤ t →
      t < (((memorylessWindowIndex T t + 1 : ℕ) : ℝ) * T) ∧
      Icc (0 : ℝ) (((memorylessWindowIndex T t + 1 : ℕ) : ℝ) * T) ∈ 𝓝[Ici 0] t := fun {t} ht ↦ by
    have h2 : t / T < (memorylessWindowIndex T t : ℝ) + 1 := by
      rw [memorylessWindowIndex_def, max_eq_left ht]; exact Nat.lt_floor_add_one _
    have hlt : t < (((memorylessWindowIndex T t + 1 : ℕ) : ℝ) * T) := by
      push_cast; exact (div_lt_iff₀ hg.T_pos).mp h2
    exact ⟨hlt, Filter.mem_of_superset (inter_mem_nhdsWithin (Ici 0) (Iio_mem_nhds hlt))
      fun _ hs ↦ ⟨hs.1, hs.2.le⟩⟩
  exact ⟨fun t ht ↦ ((hcov (memorylessWindowIndex T t)).1 t
      ⟨ht, (hlt_win ht).1.le⟩).mono_of_mem_nhdsWithin (hlt_win ht).2,
    fun t ht ↦ ((hcov (memorylessWindowIndex T t)).2 t
      ⟨ht, (hlt_win ht).1.le⟩).mono_of_mem_nhdsWithin (hlt_win ht).2⟩

/-- Spatial measurability of `memorylessGlobalSolF hg t` and `memorylessGlobalSolG hg t` for
every $t \ge 0$. -/
theorem memorylessGlobalSol_measurable
    (hg : MemorylessGlobalAssumptions μ alpha W T M W_bar f g) {t : ℝ} (ht : 0 ≤ t) :
    Measurable (memorylessGlobalSolF hg t) ∧ Measurable (memorylessGlobalSolG hg t) := by
  let n := memorylessWindowIndex T t
  have hmem := mem_window_memorylessWindowIndex hg.T_pos ht
  have hF_eq : memorylessGlobalSolF hg t =
      fun x ↦ (memorylessWindowIter hg n).1.1 x ⟨t, hmem⟩ := by
    ext x; rw [(memorylessGlobalSol_eq_windowIter hg n hmem x).1,
      boundedTimeFieldExtend_of_mem (memorylessWindowAssumptionsAt hg n).a_lt_b.le _ hmem]
  have hG_eq : memorylessGlobalSolG hg t =
      fun x ↦ (memorylessWindowIter hg n).1.2 x ⟨t, hmem⟩ := by
    ext x; rw [(memorylessGlobalSol_eq_windowIter hg n hmem x).2,
      boundedTimeFieldExtend_of_mem (memorylessWindowAssumptionsAt hg n).a_lt_b.le _ hmem]
  rw [hF_eq, hG_eq]
  exact ⟨(memorylessWindowIter hg n).2.2.2.1 ⟨t, hmem⟩,
    (memorylessWindowIter hg n).2.2.2.2 ⟨t, hmem⟩⟩

/-- Global existence for the nonlinear memoryless integral system with $|\psi^F|$: the glued
solution $(\psi^F, \psi^G)$ satisfies the memoryless integral equations on $[0, \infty) \times X$.
-/
theorem memorylessGlobalSol_solves_system1
    (hg : MemorylessGlobalAssumptions μ alpha W T M W_bar f g) :
    ∀ t, 0 ≤ t → ∀ x,
      memorylessGlobalSolF hg t x =
        f x - burntDensity alpha (memorylessGlobalSolF hg) t x +
          cumulativeIgnitedDensity μ (memorylessGlobalSolG hg) W
            (fun tau y ↦ |memorylessGlobalSolF hg tau y|) t x ∧
      memorylessGlobalSolG hg t x =
        g x - cumulativeIgnitedDensity μ (memorylessGlobalSolG hg) W
          (fun tau y ↦ |memorylessGlobalSolF hg tau y|) t x := by
  let solF := memorylessGlobalSolF hg
  let solG := memorylessGlobalSolG hg
  let absF : ℝ → X → ℝ := fun s y ↦ |solF s y|
  have hB_int : ∀ (k : ℕ) (x : X), IntervalIntegrable
      (fun tau ↦ alpha tau x * solF tau x) volume ((k : ℝ) * T) ((k : ℝ) * T + T) := fun k x ↦ by
    have hI := intervalIntegrable_windowBurnt_of_mem (memorylessWindowAssumptionsAt hg k)
      (memorylessWindowIter hg k).1.1 x
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith [hg.T_pos])] at hI ⊢
    refine hI.congr_fun (fun tau htau ↦ ?_) measurableSet_Icc
    dsimp only [solF]; rw [(memorylessGlobalSol_eq_windowIter hg k htau x).1]
  have hI_int : ∀ (k : ℕ) (x : X), IntervalIntegrable
      (fun tau ↦ fireSpreadingFlux μ solG W absF tau x) volume
      ((k : ℝ) * T) ((k : ℝ) * T + T) := fun k x ↦ by
    have hI := intervalIntegrable_fireSpreadingFlux_of_mem (memorylessWindowAssumptionsAt hg k)
      (memorylessWindowIter hg k).2 x
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith [hg.T_pos])] at hI ⊢
    refine hI.congr_fun (fun tau htau ↦ ?_) measurableSet_Icc
    simp only [fireSpreadingFlux_def, solG, absF, solF]; congr 1; ext y
    rw [(memorylessGlobalSol_eq_windowIter hg k htau x).2,
      (memorylessGlobalSol_eq_windowIter hg k htau y).1]
  have hwin_eq : ∀ (k : ℕ) {t : ℝ} (ht : t ∈ Icc ((k : ℝ) * T) ((k : ℝ) * T + T)) (x : X),
      solF t x = solF ((k : ℝ) * T) x - (∫ tau in ((k : ℝ) * T)..t, alpha tau x * solF tau x) +
        (∫ tau in ((k : ℝ) * T)..t, fireSpreadingFlux μ solG W absF tau x) ∧
      solG t x = solG ((k : ℝ) * T) x -
        (∫ tau in ((k : ℝ) * T)..t, fireSpreadingFlux μ solG W absF tau x) := by
    intro k t ht x
    set hp_k := memorylessWindowAssumptionsAt hg k
    have heq_win := memorylessWindowFixedPt_eq hp_k ht x
    have hk_mem : (k : ℝ) * T ∈ Icc ((k : ℝ) * T) ((k : ℝ) * T + T) :=
      ⟨le_rfl, by linarith [hg.T_pos]⟩
    have heq_start := memorylessWindowFixedPt_eq hp_k hk_mem x
    have hB_eq : memorylessWindowBurnt alpha ((k : ℝ) * T)
        (boundedTimeFieldExtend hp_k.a_lt_b.le (memorylessWindowFixedPt hp_k).1.1) t x =
        ∫ tau in ((k : ℝ) * T)..t, alpha tau x * solF tau x := by
      rw [memorylessWindowBurnt_def]; refine intervalIntegral.integral_congr fun tau htau ↦ ?_
      rw [uIcc_of_le ht.1] at htau
      dsimp only [solF]
      rw [(memorylessGlobalSol_eq_windowIter hg k ⟨htau.1, htau.2.trans ht.2⟩ x).1]; rfl
    have hI_eq : memorylessWindowIgnited μ W ((k : ℝ) * T)
        (boundedTimeFieldExtend hp_k.a_lt_b.le (memorylessWindowFixedPt hp_k).1.1)
        (boundedTimeFieldExtend hp_k.a_lt_b.le (memorylessWindowFixedPt hp_k).1.2) t x =
        ∫ tau in ((k : ℝ) * T)..t, fireSpreadingFlux μ solG W absF tau x := by
      rw [memorylessWindowIgnited_def]; refine intervalIntegral.integral_congr fun tau htau ↦ ?_
      rw [uIcc_of_le ht.1] at htau
      have htau_k : tau ∈ Icc ((k : ℝ) * T) ((k : ℝ) * T + T) := ⟨htau.1, htau.2.trans ht.2⟩
      simp only [fireSpreadingFlux_def, solG, absF, solF]; congr 1; ext y
      rw [(memorylessGlobalSol_eq_windowIter hg k htau_k x).2,
        (memorylessGlobalSol_eq_windowIter hg k htau_k y).1]; rfl
    have h1 := heq_win.1; rw [memorylessWindowOpF_def, hB_eq, hI_eq] at h1
    have h2 := heq_win.2; rw [memorylessWindowOpG_def, hI_eq] at h2
    have h1s := heq_start.1; rw [memorylessWindowOpF_self] at h1s
    have h2s := heq_start.2; rw [memorylessWindowOpG_self] at h2s
    change memorylessGlobalSolF hg t x = memorylessGlobalSolF hg ((k : ℝ) * T) x - _ + _ ∧
      memorylessGlobalSolG hg t x = memorylessGlobalSolG hg ((k : ℝ) * T) x - _
    rw [(memorylessGlobalSol_eq_windowIter hg k ht x).1,
      (memorylessGlobalSol_eq_windowIter hg k ht x).2,
      (memorylessGlobalSol_eq_windowIter hg k hk_mem x).1,
      (memorylessGlobalSol_eq_windowIter hg k hk_mem x).2]
    change boundedTimeFieldExtend hp_k.a_lt_b.le (memorylessWindowFixedPt hp_k).1.1 t x =
        boundedTimeFieldExtend hp_k.a_lt_b.le (memorylessWindowFixedPt hp_k).1.1 ((k : ℝ) * T) x -
          _ + _ ∧
      boundedTimeFieldExtend hp_k.a_lt_b.le (memorylessWindowFixedPt hp_k).1.2 t x =
        boundedTimeFieldExtend hp_k.a_lt_b.le (memorylessWindowFixedPt hp_k).1.2 ((k : ℝ) * T) x -
          _
    rw [h1s, h2s]; exact ⟨h1, h2⟩
  have hgrid : ∀ (n : ℕ) (x : X),
      solF ((n : ℝ) * T) x = f x - burntDensity alpha solF ((n : ℝ) * T) x +
        cumulativeIgnitedDensity μ solG W absF ((n : ℝ) * T) x ∧
      solG ((n : ℝ) * T) x = g x - cumulativeIgnitedDensity μ solG W absF ((n : ℝ) * T) x ∧
      IntervalIntegrable (fun tau ↦ alpha tau x * solF tau x) volume 0 ((n : ℝ) * T) ∧
      IntervalIntegrable (fun tau ↦ fireSpreadingFlux μ solG W absF tau x)
        volume 0 ((n : ℝ) * T) := by
    intro n x
    induction n with
    | zero =>
      simp only [solF, solG, Nat.cast_zero, zero_mul, memorylessGlobalSolF_zero,
        memorylessGlobalSolG_zero, burntDensity_zero, cumulativeIgnitedDensity_zero,
        sub_zero, add_zero, IntervalIntegrable.refl, and_self]
    | succ n ih =>
      have hn_succ : ((n + 1 : ℕ) : ℝ) * T = (n : ℝ) * T + T := by push_cast; ring
      rw [hn_succ]
      obtain ⟨hFn, hGn⟩ := hwin_eq n ⟨by linarith [hg.T_pos], le_rfl⟩ x
      obtain ⟨ihF, ihG, ihB, ihI⟩ := ih
      have hB_add : burntDensity alpha solF ((n : ℝ) * T + T) x =
          burntDensity alpha solF ((n : ℝ) * T) x +
            ∫ tau in ((n : ℝ) * T)..((n : ℝ) * T + T), alpha tau x * solF tau x := by
        rw [burntDensity_def, burntDensity_def]
        exact (intervalIntegral.integral_add_adjacent_intervals ihB (hB_int n x)).symm
      have hI_add : cumulativeIgnitedDensity μ solG W absF ((n : ℝ) * T + T) x =
          cumulativeIgnitedDensity μ solG W absF ((n : ℝ) * T) x +
            ∫ tau in ((n : ℝ) * T)..((n : ℝ) * T + T),
              fireSpreadingFlux μ solG W absF tau x := by
        rw [cumulativeIgnitedDensity_def, cumulativeIgnitedDensity_def]
        exact (intervalIntegral.integral_add_adjacent_intervals ihI (hI_int n x)).symm
      exact ⟨by linarith, by linarith, ihB.trans (hB_int n x), ihI.trans (hI_int n x)⟩
  intro t ht x
  let n := memorylessWindowIndex T t
  have hmem := mem_window_memorylessWindowIndex hg.T_pos ht
  obtain ⟨hFt, hGt⟩ := hwin_eq n hmem x
  obtain ⟨hFn, hGn, ihB, ihI⟩ := hgrid n x
  have hsub_t : uIcc ((n : ℝ) * T) t ⊆ uIcc ((n : ℝ) * T) ((n : ℝ) * T + T) :=
    uIcc_subset_uIcc_left (by rw [uIcc_of_le (by linarith [hg.T_pos])]; exact hmem)
  have hB_add : burntDensity alpha solF t x =
      burntDensity alpha solF ((n : ℝ) * T) x +
        ∫ tau in ((n : ℝ) * T)..t, alpha tau x * solF tau x := by
    rw [burntDensity_def, burntDensity_def]
    exact (intervalIntegral.integral_add_adjacent_intervals ihB
      ((hB_int n x).mono_set hsub_t)).symm
  have hI_add : cumulativeIgnitedDensity μ solG W absF t x =
      cumulativeIgnitedDensity μ solG W absF ((n : ℝ) * T) x +
        ∫ tau in ((n : ℝ) * T)..t, fireSpreadingFlux μ solG W absF tau x := by
    rw [cumulativeIgnitedDensity_def, cumulativeIgnitedDensity_def]
    exact (intervalIntegral.integral_add_adjacent_intervals ihI
      ((hI_int n x).mono_set hsub_t)).symm
  exact ⟨by linarith, by linarith⟩

/-- Signed global memoryless integral equations without $|\cdot|$: since
`memorylessGlobalSolF hg ≥ 0` on $[0, \infty) \times X$, the glued global solution satisfies the
signed firing and green evolution equations for all $t \ge 0$ and $\mathbf{x} \in X$. -/
theorem memorylessGlobalSol_solves_signed_system
    (hg : MemorylessGlobalAssumptions μ alpha W T M W_bar f g) :
    ∀ t, 0 ≤ t → ∀ x,
      memorylessGlobalSolF hg t x =
        f x - burntDensity alpha (memorylessGlobalSolF hg) t x +
          cumulativeIgnitedDensity μ (memorylessGlobalSolG hg) W
            (memorylessGlobalSolF hg) t x ∧
      memorylessGlobalSolG hg t x =
        g x - cumulativeIgnitedDensity μ (memorylessGlobalSolG hg) W
          (memorylessGlobalSolF hg) t x := by
  intro t ht x
  have hsys := memorylessGlobalSol_solves_system1 hg t ht x
  have habs : cumulativeIgnitedDensity μ (memorylessGlobalSolG hg) W
      (fun tau y ↦ |memorylessGlobalSolF hg tau y|) t x =
      cumulativeIgnitedDensity μ (memorylessGlobalSolG hg) W (memorylessGlobalSolF hg) t x :=
    cumulativeIgnitedDensity_abs_eq x fun tau htau y ↦ by
      rw [uIcc_of_le ht] at htau
      exact (memorylessGlobalSol_bounds hg htau.1 y).1
  rwa [habs] at hsys

end GlobalExistence

end Papers.arxiv_2309_00660

end
