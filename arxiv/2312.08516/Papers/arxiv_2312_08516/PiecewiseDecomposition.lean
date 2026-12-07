module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luigi Brugnano, Gianmarco Gurioli, Felice
   Iavernaro, "A shooting-Newton procedure for solving fractional terminal value problems",
   arXiv:2312.08516v5, https://arxiv.org/abs/2312.08516, DOI:
   https://doi.org/10.1016/j.amc.2024.129164. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2312_08516.DiscretizationDefs
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Hull
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Piecewise Fractional Integral Decompositions and Perturbation Bounds

Establishes graded and uniform mesh identities, exact piecewise Riemann–Liouville fractional
integral decompositions, nodal perturbation error bounds under `MeetsStoppingCriterion`, and the
memory-subscript discrepancy counterexample for `arXiv:2312.08516v5` under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2312.08516».gradedStep_pos`, `Papers.«arxiv-2312.08516».strictMono_gradedNode`,
  `Papers.«arxiv-2312.08516».gradedNode_eq_geom`, `Papers.«arxiv-2312.08516».gradedNode_eq_iff`,
  `Papers.«arxiv-2312.08516».uniform_gradedStep`,
  `Papers.«arxiv-2312.08516».uniform_gradedNode_total`,
  `Papers.«arxiv-2312.08516».gradedNode_add_step_sub_eq`,
  `Papers.«arxiv-2312.08516».meshKernelShift_one_zero`,
  `Papers.«arxiv-2312.08516».meshKernelShift_sub_pos`,
  `Papers.«arxiv-2312.08516».meshKernelShift_sub_pos_of_mem_Icc`.
- `Papers.«arxiv-2312.08516».matrixSetIntegral`,
  `Papers.«arxiv-2312.08516».riemannLiouvilleIntegral_piecewise_split`,
  `Papers.«arxiv-2312.08516».localRestriction_eq_exactMemoryTerm_add`,
  `Papers.«arxiv-2312.08516».localRestriction_eq_graded_memory_add`,
  `Papers.«arxiv-2312.08516».localRestriction_eq_uniform_memory_add`,
  `Papers.«arxiv-2312.08516».terminal_state_graded`,
  `Papers.«arxiv-2312.08516».terminal_state_uniform`,
  `Papers.«arxiv-2312.08516».terminal_variational_graded`,
  `Papers.«arxiv-2312.08516».terminal_variational_uniform`.
- `Papers.«arxiv-2312.08516».nodal_perturbation_bound`,
  `Papers.«arxiv-2312.08516».norm_root_sub_iterate_le_two_mul_tol`,
  `Papers.«arxiv-2312.08516».stopping_nodal_error_bound`.
- `Papers.«arxiv-2312.08516».literalSubscriptMemoryTerm`,
  `Papers.«arxiv-2312.08516».mittagLefflerTrajectory`,
  `Papers.«arxiv-2312.08516».isVolterraIVPSolution_mittagLefflerTrajectory`,
  `Papers.«arxiv-2312.08516».isWellPosedTVPRoot_mittagLeffler_scalar`,
  `Papers.«arxiv-2312.08516».uniform_memory_subscript_counterexample`,
  `Papers.«arxiv-2312.08516».graded_memory_subscript_counterexample`.

## Source correspondence

- `ShootingNewton5.tex` (`arXiv:2312.08516v5`):
  - `\label{tn}`, `\label{T}`, `\label{hn}`, `\label{rT}`: `gradedStep_pos`,
    `strictMono_gradedNode`, `gradedNode_eq_geom`, `gradedNode_eq_iff`, `uniform_gradedStep`,
    `uniform_gradedNode_total`, `gradedNode_add_step_sub_eq`, `meshKernelShift_one_zero`,
    `meshKernelShift_sub_pos`, `meshKernelShift_sub_pos_of_mem_Icc`.
  - `\label{yn}`, `\label{yTr}`, `\label{yT1}`, `\label{Phin}`, `\label{PhiTr}`, `\label{PhiT1}`,
    `\label{ynG}`: `riemannLiouvilleIntegral_piecewise_split`,
    `localRestriction_eq_exactMemoryTerm_add`, `localRestriction_eq_graded_memory_add`,
    `localRestriction_eq_uniform_memory_add`, `terminal_state_graded`, `terminal_state_uniform`,
    `terminal_variational_graded`, `terminal_variational_uniform`.
  - `\label{errest}`, `\label{stop}`, `\label{erro}`: `nodal_perturbation_bound`,
    `norm_root_sub_iterate_le_two_mul_tol`, `stopping_nodal_error_bound`.

## Formalization notes

In `ShootingNewton5.tex` (lines 535 and 547), the displayed
definitions of $G_{n-1}^\alpha(c, \rho_\ell)$ write $f(y_n(\tau h_n, \rho_\ell))$ and
$f(y_n(\tau h, \rho_\ell))$ inside $\sum_{\nu=1}^{n-1}$ rather than $f(y_\nu(\tau h_\nu,
\rho_\ell))$ and $f(y_\nu(\tau h, \rho_\ell))$. `uniform_memory_subscript_counterexample` and
`graded_memory_subscript_counterexample` verify on a smooth well-posed autonomous system that
`exactMemoryTerm` satisfies `\label{ynG}` whereas `literalSubscriptMemoryTerm` does not.
-/

public section

namespace Papers.arxiv_2312_08516

open Finset MeasureTheory Set
open scoped Topology

/-! ### Graded and Uniform Mesh Identities -/

/-- Every step $h_{n+1} = r^n h_1$ is strictly positive when $h_1 > 0$ and $r > 0$. -/
theorem gradedStep_pos {h₁ r : ℝ} (hh₁ : 0 < h₁) (hr : 0 < r) (n : ℕ) :
    0 < gradedStep h₁ r n := by rw [gradedStep_def]; positivity

private lemma gradedStep_nonneg {h₁ r : ℝ} (hh₁ : 0 ≤ h₁) (hr : 0 ≤ r) (n : ℕ) :
    0 ≤ gradedStep h₁ r n := by rw [gradedStep_def]; positivity

private lemma gradedNode_nonneg {h₁ r : ℝ} (hh₁ : 0 ≤ h₁) (hr : 0 ≤ r) (n : ℕ) :
    0 ≤ gradedNode h₁ r n := by
  rw [gradedNode_def]; exact Finset.sum_nonneg fun ν _ ↦ gradedStep_nonneg hh₁ hr ν

/-- Strict monotonicity $t_0 < t_1 < \dots$ of `gradedNode h₁ r` when $h_1 > 0$ and $r > 0$. -/
theorem strictMono_gradedNode {h₁ r : ℝ} (hh₁ : 0 < h₁) (hr : 0 < r) :
    StrictMono (gradedNode h₁ r) :=
  strictMono_nat_of_lt_succ fun n ↦ by rw [gradedNode_succ]; linarith [gradedStep_pos hh₁ hr n]

/-- Geometric-series formula $t_N = h_1 \frac{r^N - 1}{r - 1}$ when $r \neq 1$. -/
theorem gradedNode_eq_geom {h₁ r : ℝ} (hr : r ≠ 1) (N : ℕ) :
    gradedNode h₁ r N = h₁ * (r ^ N - 1) / (r - 1) := by
  simp_rw [gradedNode_def, gradedStep_def]; rw [← Finset.sum_mul, geom_sum_eq hr]; ring

/-- Equivalence $t_N = T \iff h_1 \frac{r^N - 1}{r - 1} = T$ when $r \neq 1$. -/
theorem gradedNode_eq_iff {h₁ r T : ℝ} (hr : r ≠ 1) (N : ℕ) :
    gradedNode h₁ r N = T ↔ h₁ * (r ^ N - 1) / (r - 1) = T := by rw [gradedNode_eq_geom hr]

/-- Uniform-mesh step identity $h_{n+1} = T / N$ when $r = 1$ and $h_1 = T / N$. -/
theorem uniform_gradedStep (T : ℝ) (N n : ℕ) :
    gradedStep (T / (N : ℝ)) 1 n = T / (N : ℝ) := gradedStep_one_ratio (T / (N : ℝ)) n

/-- Uniform-mesh total-time identity $t_N = T$ when $r = 1$, $h_1 = T / N$, and $N \neq 0$. -/
theorem uniform_gradedNode_total (T : ℝ) {N : ℕ} (hN : N ≠ 0) :
    gradedNode (T / (N : ℝ)) 1 N = T := by
  rw [gradedNode_one_ratio, mul_div_cancel₀ T (Nat.cast_ne_zero.mpr hN)]

/-- Exact division-free node-difference shift identity
$t_n + c h_{n+1} - t_\nu = h_{\nu+1} \cdot \mathrm{meshKernelShift}(r, n - \nu, c)$ for
$\nu \le n$. -/
theorem gradedNode_add_step_sub_eq (h₁ r : ℝ) {ν n : ℕ} (hνn : ν ≤ n) (c : ℝ) :
    gradedNode h₁ r n + c * gradedStep h₁ r n - gradedNode h₁ r ν =
      gradedStep h₁ r ν * meshKernelShift r (n - ν) c := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hνn
  rw [Nat.add_sub_cancel_left, gradedNode_def, gradedNode_def, Finset.sum_range_add]
  have hsum : ∑ j ∈ range d, gradedStep h₁ r (ν + j) =
      gradedStep h₁ r ν * ∑ j ∈ range d, r ^ j := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by simp [gradedStep_def, pow_add]; ring
  rw [hsum, show c * gradedStep h₁ r (ν + d) = gradedStep h₁ r ν * (c * r ^ d) by
    simp [gradedStep_def, pow_add]; ring, meshKernelShift_def]; ring

/-- Boundary evaluation $\mathrm{meshKernelShift}(r, 1, 0) = 1$ at $d = 1$ and $c = 0$. -/
@[simp, grind =] theorem meshKernelShift_one_zero (r : ℝ) :
    meshKernelShift r 1 0 = 1 := by simp [meshKernelShift_def]

private lemma one_le_meshKernelShift {r c : ℝ} {d : ℕ} (hr : 0 ≤ r) (hd : 1 ≤ d) (hc : 0 ≤ c) :
    1 ≤ meshKernelShift r d c := by
  rw [meshKernelShift_def]
  have h0 : (1 : ℝ) ≤ ∑ j ∈ range d, r ^ j := by
    simpa using Finset.single_le_sum (fun j _ ↦ pow_nonneg hr j)
      (Finset.mem_range.mpr (Nat.pos_of_ne_zero (by omega)))
  linarith [mul_nonneg hc (pow_nonneg hr d)]

/-- Strict positivity $\mathrm{meshKernelShift}(r, d, c) - \tau > 0$ for $r \ge 0$, $d \ge 1$,
$c \ge 0$, and $\tau < 1$. -/
theorem meshKernelShift_sub_pos {r c τ : ℝ} {d : ℕ}
    (hr : 0 ≤ r) (hd : 1 ≤ d) (hc : 0 ≤ c) (hτ : τ < 1) :
    0 < meshKernelShift r d c - τ := by linarith [one_le_meshKernelShift hr hd hc]

/-- Strict positivity $\mathrm{meshKernelShift}(r, d, c) - \tau > 0$ for $\tau \in [0, 1]$
whenever $r > 0$, $d \ge 1$, $c \ge 0$, and either $c > 0$ or $d \ge 2$. -/
theorem meshKernelShift_sub_pos_of_mem_Icc {r c τ : ℝ} {d : ℕ} (hr : 0 < r) (hd : 1 ≤ d)
    (hc : 0 ≤ c) (hτ : τ ∈ Icc (0 : ℝ) 1) (hstrict : 0 < c ∨ 2 ≤ d) :
    0 < meshKernelShift r d c - τ := by
  rcases hstrict with hc_pos | hd2
  · have h1 := one_le_meshKernelShift hr.le hd le_rfl
    rw [meshKernelShift_def] at h1 ⊢; linarith [hτ.2, mul_pos hc_pos (pow_pos hr d)]
  · obtain ⟨m, rfl⟩ : ∃ m, d = 2 + m := ⟨d - 2, by omega⟩
    rw [meshKernelShift_def, Finset.sum_range_add _ 2 m]
    have hm : 0 ≤ ∑ j ∈ range m, r ^ (2 + j) :=
      Finset.sum_nonneg fun j _ ↦ pow_nonneg hr.le (2 + j)
    have h2 : ∑ j ∈ range 2, r ^ j = 1 + r := by simp [Finset.sum_range_succ]
    linarith [hτ.2, mul_nonneg hc (pow_nonneg hr.le (2 + m))]

private lemma gradedNode_add_mul_step_le {h₁ r T c : ℝ} {n N : ℕ}
    (hh₁ : 0 ≤ h₁) (hr : 0 ≤ r) (hT : gradedNode h₁ r N = T) (hn : n < N) (hc : c ≤ 1) :
    gradedNode h₁ r n + c * gradedStep h₁ r n ≤ T := by
  have hle1 : gradedNode h₁ r n + c * gradedStep h₁ r n ≤ gradedNode h₁ r (n + 1) := by
    rw [gradedNode_succ]; nlinarith [gradedStep_nonneg hh₁ hr n]
  have hmono : Monotone (gradedNode h₁ r) :=
    monotone_nat_of_le_succ fun k ↦ by rw [gradedNode_succ]; linarith [gradedStep_nonneg hh₁ hr k]
  exact hle1.trans ((hmono (Nat.succ_le_of_lt hn)).trans_eq hT)

/-! ### Piecewise Fractional Integral Decompositions -/

/-- Entrywise Bochner set integral of a matrix curve $G : \mathbb{R} \to \mathbb{R}^{m \times m}$
over $s \subseteq \mathbb{R}$. -/
noncomputable def matrixSetIntegral {m : ℕ} (s : Set ℝ)
    (G : ℝ → Matrix (Fin m) (Fin m) ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j ↦ ∫ τ in s, G τ i j

/-- Definitional unfolding of `matrixSetIntegral`. -/
lemma matrixSetIntegral_def {m : ℕ} (s : Set ℝ) (G : ℝ → Matrix (Fin m) (Fin m) ℝ) :
    matrixSetIntegral s G = Matrix.of fun i j ↦ ∫ τ in s, G τ i j := by rfl

@[simp, grind =] theorem matrixSetIntegral_apply {m : ℕ} (s : Set ℝ)
    (G : ℝ → Matrix (Fin m) (Fin m) ℝ) (i j : Fin m) :
    matrixSetIntegral s G i j = ∫ τ in s, G τ i j := by rfl

private lemma subinterval_rl_rescale {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {α h₁ r t b s : ℝ} {g : ℝ → F} {k : ℕ} (hh : 0 < gradedStep h₁ r k) (hb : 0 ≤ b)
    (hs : ∀ τ ∈ Ioo (0 : ℝ) b, 0 < s - τ ∧
      t - (gradedStep h₁ r k * τ + gradedNode h₁ r k) = gradedStep h₁ r k * (s - τ)) :
    (∫ x in (gradedNode h₁ r k)..(gradedNode h₁ r k + b * gradedStep h₁ r k),
        ((t - x) ^ (α - 1) / Real.Gamma α) • g x) =
      ((gradedStep h₁ r k) ^ α / Real.Gamma α) • ∫ τ in Ioo (0 : ℝ) b,
        (s - τ) ^ (α - 1) • localRestriction g h₁ r k (τ * gradedStep h₁ r k) := by
  set hk := gradedStep h₁ r k
  set K : ℝ → F := fun x ↦ ((t - x) ^ (α - 1) / Real.Gamma α) • g x
  rw [show gradedNode h₁ r k + b * hk = hk * b + gradedNode h₁ r k by ring]
  nth_rw 1 [show gradedNode h₁ r k = hk * 0 + gradedNode h₁ r k by ring]
  rw [← intervalIntegral.smul_integral_comp_mul_add K hk (gradedNode h₁ r k),
    intervalIntegral.integral_of_le hb, integral_Ioc_eq_integral_Ioo]
  have hcongr : (∫ τ in Ioo (0 : ℝ) b, K (hk * τ + gradedNode h₁ r k)) =
      (hk ^ (α - 1) / Real.Gamma α) • ∫ τ in Ioo (0 : ℝ) b,
        (s - τ) ^ (α - 1) • localRestriction g h₁ r k (τ * hk) := by
    rw [← integral_smul]; refine setIntegral_congr_fun measurableSet_Ioo fun τ hτ ↦ ?_
    obtain ⟨hs_pos, hdiff⟩ := hs τ hτ
    dsimp only [K]; rw [hdiff, Real.mul_rpow hh.le hs_pos.le,
      show hk * τ + gradedNode h₁ r k = gradedNode h₁ r k + τ * hk by ring,
      ← localRestriction_apply g h₁ r k (τ * hk), smul_smul]; congr 1; ring
  rw [hcongr, smul_smul]; congr 1
  rw [show hk * (hk ^ (α - 1) / Real.Gamma α) = (hk ^ (1 : ℝ) * hk ^ (α - 1)) / Real.Gamma α by
    rw [Real.rpow_one]; ring, ← Real.rpow_add hh, show (1 : ℝ) + (α - 1) = α by ring]

/-- General piecewise subinterval decomposition of $(I_{0^+}^\alpha g)(t_n + c h_{n+1})$ for
$c \in [0, 1]$ and any continuous Banach-space curve $g$ on $[0, t_n + c h_{n+1}]$. -/
theorem riemannLiouvilleIntegral_piecewise_split {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {α h₁ r c : ℝ} {g : ℝ → F} {n : ℕ}
    (hα : 0 < α) (hh₁ : 0 < h₁) (hr : 0 < r) (hc : c ∈ Icc (0 : ℝ) 1)
    (hg : ContinuousOn g (Icc 0 (gradedNode h₁ r n + c * gradedStep h₁ r n))) :
    riemannLiouvilleIntegral α 0 g (gradedNode h₁ r n + c * gradedStep h₁ r n) =
      ((Real.Gamma α)⁻¹ • ∑ ν ∈ range n, (gradedStep h₁ r ν) ^ α • ∫ τ in Ioo (0 : ℝ) 1,
        (meshKernelShift r (n - ν) c - τ) ^ (α - 1) •
          localRestriction g h₁ r ν (τ * gradedStep h₁ r ν)) +
      ((gradedStep h₁ r n) ^ α / Real.Gamma α) • ∫ τ in Ioo (0 : ℝ) c,
        (c - τ) ^ (α - 1) • localRestriction g h₁ r n (τ * gradedStep h₁ r n) := by
  set t := gradedNode h₁ r n + c * gradedStep h₁ r n
  set K : ℝ → F := fun x ↦ ((t - x) ^ (α - 1) / Real.Gamma α) • g x
  have htn0 : 0 ≤ gradedNode h₁ r n := gradedNode_nonneg hh₁.le hr.le n
  have ht_ge : gradedNode h₁ r n ≤ t :=
    le_add_of_nonneg_right (mul_nonneg hc.1 (gradedStep_pos hh₁ hr n).le)
  have hint_all : IntegrableOn K (Ioo 0 t) volume :=
    riemannLiouvilleIntegrable_iff.mp (hg.riemannLiouvilleIntegrable hα)
  have hint_sub : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b → b ≤ t → IntervalIntegrable K volume a b :=
    fun {a b} ha hab hb ↦ (intervalIntegrable_iff_integrableOn_Ioo_of_le hab).mpr
      (hint_all.mono_set (Ioo_subset_Ioo ha hb))
  have hadj : (∫ x in (0 : ℝ)..(gradedNode h₁ r n), K x) =
      ∑ ν ∈ range n, ∫ x in (gradedNode h₁ r ν)..(gradedNode h₁ r (ν + 1)), K x := by
    rw [show (0 : ℝ) = gradedNode h₁ r 0 from (gradedNode_zero h₁ r).symm,
      ← intervalIntegral.sum_integral_adjacent_intervals]
    intro k hk; have hsm := strictMono_gradedNode hh₁ hr
    exact hint_sub (gradedNode_nonneg hh₁.le hr.le k) (hsm (Nat.lt_succ_self k)).le
      ((hsm.monotone (Nat.succ_le_of_lt hk)).trans ht_ge)
  rw [riemannLiouvilleIntegral_def, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (htn0.trans ht_ge),
    ← intervalIntegral.integral_add_adjacent_intervals (hint_sub le_rfl htn0 ht_ge)
      (hint_sub htn0 ht_ge le_rfl), hadj]
  congr 1
  · rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun ν hν ↦ ?_
    have hνn : ν < n := Finset.mem_range.mp hν
    have h1 : gradedNode h₁ r (ν + 1) = gradedNode h₁ r ν + 1 * gradedStep h₁ r ν := by
      rw [gradedNode_succ, one_mul]
    rw [h1, subinterval_rl_rescale (s := meshKernelShift r (n - ν) c)
      (gradedStep_pos hh₁ hr ν) zero_le_one fun τ hτ ↦
        ⟨meshKernelShift_sub_pos hr.le (by omega) hc.1 hτ.2, by
          have hnode := gradedNode_add_step_sub_eq h₁ r hνn.le c
          dsimp only [t] at hnode ⊢; linarith⟩, smul_smul, div_eq_inv_mul]
  · exact subinterval_rl_rescale (gradedStep_pos hh₁ hr n) hc.1 fun τ hτ ↦
      ⟨sub_pos.mpr hτ.2, by dsimp only [t]; ring⟩

private lemma riemannLiouvilleIntegral_piecewise_terminal {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {α h₁ r T : ℝ} {g : ℝ → F} {N : ℕ}
    (hα : 0 < α) (hh₁ : 0 < h₁) (hr : 0 < r) (hT : gradedNode h₁ r N = T)
    (hg : ContinuousOn g (Icc 0 T)) :
    riemannLiouvilleIntegral α 0 g T = (Real.Gamma α)⁻¹ • ∑ ν ∈ range N,
      (gradedStep h₁ r ν) ^ α • ∫ τ in Ioo (0 : ℝ) 1,
        (meshKernelShift r (N - ν) 0 - τ) ^ (α - 1) •
          localRestriction g h₁ r ν (τ * gradedStep h₁ r ν) := by
  have h0 : gradedNode h₁ r N + (0 : ℝ) * gradedStep h₁ r N = T := by simpa using hT
  have hsplit := riemannLiouvilleIntegral_piecewise_split (c := (0 : ℝ))
    hα hh₁ hr ⟨le_rfl, by norm_num⟩ (h0.symm ▸ hg)
  rw [← h0, hsplit, Set.Ioo_eq_empty_of_le (le_refl (0 : ℝ)), setIntegral_empty, smul_zero,
    add_zero]

/-- Exact subinterval decomposition $y_{n+1}(c h_{n+1}) = G_n^\alpha(c, \rho) +
\frac{h_{n+1}^\alpha}{\Gamma(\alpha)} \int_0^c (c - \tau)^{\alpha - 1} f(y_{n+1}(\tau h_{n+1}))\,
\mathrm{d}\tau$ for any Volterra IVP solution on $[0, T]$ with $n < N$ and $c \in [0, 1]$. -/
theorem localRestriction_eq_exactMemoryTerm_add {m n N : ℕ} {α h₁ r T c : ℝ}
    {f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)} {ρ : EuclideanSpace ℝ (Fin m)}
    {y : ℝ → EuclideanSpace ℝ (Fin m)} (hy : IsVolterraIVPSolution α T f ρ y) (hα : 0 < α)
    (hh₁ : 0 < h₁) (hr : 0 < r) (hT : gradedNode h₁ r N = T)
    (hfy : ContinuousOn (f ∘ y) (Icc 0 T)) (hn : n < N) (hc : c ∈ Icc (0 : ℝ) 1) :
    localRestriction y h₁ r n (c * gradedStep h₁ r n) =
      exactMemoryTerm α h₁ r f y ρ n c + ((gradedStep h₁ r n) ^ α / Real.Gamma α) •
        ∫ τ in Ioo (0 : ℝ) c,
          (c - τ) ^ (α - 1) • f (localRestriction y h₁ r n (τ * gradedStep h₁ r n)) := by
  have ht_le := gradedNode_add_mul_step_le hh₁.le hr.le hT hn hc.2
  have ht_nn := add_nonneg (gradedNode_nonneg hh₁.le hr.le n)
    (mul_nonneg hc.1 (gradedStep_pos hh₁ hr n).le)
  rw [localRestriction_apply, (isVolterraIVPSolution_iff.mp hy).2 _ ⟨ht_nn, ht_le⟩,
    riemannLiouvilleIntegral_piecewise_split (g := fun x ↦ f (y x)) hα hh₁ hr hc
      (hfy.mono (Icc_subset_Icc_right ht_le)), exactMemoryTerm_def, add_assoc]
  simp_rw [localRestriction_apply]

/-- Graded-mesh memory-term decomposition with explicit geometric kernel shift
$\frac{r^{n - \nu} - 1}{r - 1} + c r^{n - \nu}$ when $1 < r$. -/
theorem localRestriction_eq_graded_memory_add {m n N : ℕ} {α h₁ r T c : ℝ}
    {f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)} {ρ : EuclideanSpace ℝ (Fin m)}
    {y : ℝ → EuclideanSpace ℝ (Fin m)} (hy : IsVolterraIVPSolution α T f ρ y) (hα : 0 < α)
    (hh₁ : 0 < h₁) (hr : 1 < r) (hT : gradedNode h₁ r N = T)
    (hfy : ContinuousOn (f ∘ y) (Icc 0 T)) (hn : n < N) (hc : c ∈ Icc (0 : ℝ) 1) :
    localRestriction y h₁ r n (c * gradedStep h₁ r n) =
      (ρ + (Real.Gamma α)⁻¹ • ∑ ν ∈ range n, (gradedStep h₁ r ν) ^ α • ∫ τ in Ioo (0 : ℝ) 1,
        ((r ^ (n - ν) - 1) / (r - 1) + c * r ^ (n - ν) - τ) ^ (α - 1) •
          f (localRestriction y h₁ r ν (τ * gradedStep h₁ r ν))) +
        ((gradedStep h₁ r n) ^ α / Real.Gamma α) • ∫ τ in Ioo (0 : ℝ) c,
          (c - τ) ^ (α - 1) • f (localRestriction y h₁ r n (τ * gradedStep h₁ r n)) := by
  rw [localRestriction_eq_exactMemoryTerm_add hy hα hh₁ (zero_lt_one.trans hr) hT hfy hn hc,
    exactMemoryTerm_def]
  congr 3; exact Finset.sum_congr rfl fun ν _ ↦ by rw [meshKernelShift_of_ne_one hr.ne']

/-- Uniform-mesh memory-term decomposition on step $h = T / N$ with kernel shift
$(n - \nu) + c$. -/
theorem localRestriction_eq_uniform_memory_add {m n N : ℕ} {α T c : ℝ}
    {f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)} {ρ : EuclideanSpace ℝ (Fin m)}
    {y : ℝ → EuclideanSpace ℝ (Fin m)} (hy : IsVolterraIVPSolution α T f ρ y) (hα : 0 < α)
    (hT : 0 < T) (hN : N ≠ 0) (hfy : ContinuousOn (f ∘ y) (Icc 0 T)) (hn : n < N)
    (hc : c ∈ Icc (0 : ℝ) 1) :
    localRestriction y (T / (N : ℝ)) 1 n (c * (T / (N : ℝ))) =
      (ρ + ((T / (N : ℝ)) ^ α / Real.Gamma α) • ∑ ν ∈ range n, ∫ τ in Ioo (0 : ℝ) 1,
        (((n : ℝ) - (ν : ℝ) + c) - τ) ^ (α - 1) •
          f (localRestriction y (T / (N : ℝ)) 1 ν (τ * (T / (N : ℝ))))) +
        ((T / (N : ℝ)) ^ α / Real.Gamma α) • ∫ τ in Ioo (0 : ℝ) c,
          (c - τ) ^ (α - 1) •
            f (localRestriction y (T / (N : ℝ)) 1 n (τ * (T / (N : ℝ)))) := by
  have hh : 0 < T / (N : ℝ) := div_pos hT (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN))
  have hstep := localRestriction_eq_exactMemoryTerm_add hy hα hh zero_lt_one
    (uniform_gradedNode_total T hN) hfy hn hc
  simp only [gradedStep_one_ratio, exactMemoryTerm_def, meshKernelShift_one] at hstep
  rw [hstep]; congr 2; rw [← Finset.smul_sum, smul_smul, ← div_eq_inv_mul]; congr 1
  exact Finset.sum_congr rfl fun ν hν ↦ by rw [Nat.cast_sub (Finset.mem_range.mp hν).le]

/-- Exact graded-mesh terminal state decomposition $y(T) = \rho + \frac{1}{\Gamma(\alpha)}
\sum_{\nu=0}^{N-1} h_{\nu+1}^\alpha \int_0^1
\big(\frac{r^{N-\nu} - 1}{r - 1} - \tau\big)^{\alpha-1}
f(y_{\nu+1}(\tau h_{\nu+1}))\,\mathrm{d}\tau$ when $1 < r$ and $t_N = T$. -/
theorem terminal_state_graded {m N : ℕ} {α h₁ r T : ℝ}
    {f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)} {ρ : EuclideanSpace ℝ (Fin m)}
    {y : ℝ → EuclideanSpace ℝ (Fin m)} (hy : IsVolterraIVPSolution α T f ρ y) (hα : 0 < α)
    (hh₁ : 0 < h₁) (hr : 1 < r) (hT : gradedNode h₁ r N = T)
    (hfy : ContinuousOn (f ∘ y) (Icc 0 T)) :
    y T = ρ + (Real.Gamma α)⁻¹ • ∑ ν ∈ range N, (gradedStep h₁ r ν) ^ α • ∫ τ in Ioo (0 : ℝ) 1,
      ((r ^ (N - ν) - 1) / (r - 1) - τ) ^ (α - 1) •
        f (localRestriction y h₁ r ν (τ * gradedStep h₁ r ν)) := by
  have hT_nn : 0 ≤ T := hT ▸ gradedNode_nonneg hh₁.le (zero_lt_one.trans hr).le N
  rw [(isVolterraIVPSolution_iff.mp hy).2 T ⟨hT_nn, le_rfl⟩,
    riemannLiouvilleIntegral_piecewise_terminal (g := fun x ↦ f (y x))
      hα hh₁ (zero_lt_one.trans hr) hT hfy]
  congr 2; refine Finset.sum_congr rfl fun ν _ ↦ ?_
  rw [meshKernelShift_of_ne_one hr.ne', zero_mul, add_zero]; simp_rw [localRestriction_apply]

/-- Exact uniform-mesh terminal state decomposition $y(T) = \rho + \frac{h^\alpha}{\Gamma(\alpha)}
\sum_{\nu=0}^{N-1} \int_0^1 (N - \nu - \tau)^{\alpha-1} f(y_{\nu+1}(\tau h))\,\mathrm{d}\tau$ for
$h = T / N$ with $N \neq 0$. -/
theorem terminal_state_uniform {m N : ℕ} {α T : ℝ}
    {f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)} {ρ : EuclideanSpace ℝ (Fin m)}
    {y : ℝ → EuclideanSpace ℝ (Fin m)} (hy : IsVolterraIVPSolution α T f ρ y) (hα : 0 < α)
    (hT : 0 < T) (hN : N ≠ 0) (hfy : ContinuousOn (f ∘ y) (Icc 0 T)) :
    y T = ρ + ((T / (N : ℝ)) ^ α / Real.Gamma α) • ∑ ν ∈ range N, ∫ τ in Ioo (0 : ℝ) 1,
      (((N : ℝ) - (ν : ℝ)) - τ) ^ (α - 1) •
        f (localRestriction y (T / (N : ℝ)) 1 ν (τ * (T / (N : ℝ)))) := by
  have hh : 0 < T / (N : ℝ) := div_pos hT (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN))
  rw [(isVolterraIVPSolution_iff.mp hy).2 T ⟨hT.le, le_rfl⟩,
    riemannLiouvilleIntegral_piecewise_terminal (g := fun x ↦ f (y x))
      hα hh zero_lt_one (uniform_gradedNode_total T hN) hfy]
  simp only [gradedStep_one_ratio, meshKernelShift_one, add_zero]
  congr 1; rw [← Finset.smul_sum, smul_smul, ← div_eq_inv_mul]; congr 1
  refine Finset.sum_congr rfl fun ν hν ↦ ?_
  rw [Nat.cast_sub (Finset.mem_range.mp hν).le]; simp_rw [localRestriction_apply]

private lemma continuousOn_jacobian_mul_entry {m : ℕ} {T : ℝ}
    {f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {y : ℝ → EuclideanSpace ℝ (Fin m)} {Φ : ℝ → Matrix (Fin m) (Fin m) ℝ}
    (hJ : ContinuousOn (fun x ↦ jacobianMatrix f (y x)) (Icc 0 T))
    (hΦ : ContinuousOn Φ (Icc 0 T)) (i j : Fin m) :
    ContinuousOn (fun x ↦ (jacobianMatrix f (y x) * Φ x) i j) (Icc 0 T) := by
  have hsum : (fun x ↦ (jacobianMatrix f (y x) * Φ x) i j) =
      ∑ k : Fin m, fun x ↦ jacobianMatrix f (y x) i k * Φ x k j := by
    ext x; simp [Matrix.mul_apply]
  rw [hsum]
  refine Finset.sum_induction _ (fun fn ↦ ContinuousOn fn (Icc 0 T))
    (fun _ _ h₁ h₂ ↦ h₁.add h₂) continuousOn_const fun k _ ↦ ?_
  exact (((continuous_apply k).comp (continuous_apply i)).comp_continuousOn hJ).mul
    (((continuous_apply j).comp (continuous_apply k)).comp_continuousOn hΦ)

/-- Exact graded-mesh terminal variational matrix decomposition $\Phi(T) = I +
\frac{1}{\Gamma(\alpha)} \sum_{\nu=0}^{N-1} h_{\nu+1}^\alpha \int_0^1
\big(\frac{r^{N-\nu} - 1}{r - 1} - \tau\big)^{\alpha-1} f'(y_{\nu+1}(\tau h_{\nu+1}))
\Phi_{\nu+1}(\tau h_{\nu+1})\,\mathrm{d}\tau$ when $1 < r$ and $t_N = T$. -/
theorem terminal_variational_graded {m N : ℕ} {α h₁ r T : ℝ}
    {f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)} {y : ℝ → EuclideanSpace ℝ (Fin m)}
    {Φ : ℝ → Matrix (Fin m) (Fin m) ℝ} (hΦ : IsVolterraVariationalSolution α T f y Φ) (hα : 0 < α)
    (hh₁ : 0 < h₁) (hr : 1 < r) (hT : gradedNode h₁ r N = T)
    (hJ : ContinuousOn (fun x ↦ jacobianMatrix f (y x)) (Icc 0 T)) :
    Φ T = 1 + (Real.Gamma α)⁻¹ • ∑ ν ∈ range N, (gradedStep h₁ r ν) ^ α •
      matrixSetIntegral (Ioo (0 : ℝ) 1) fun τ ↦
        ((r ^ (N - ν) - 1) / (r - 1) - τ) ^ (α - 1) •
          (jacobianMatrix f (localRestriction y h₁ r ν (τ * gradedStep h₁ r ν)) *
            localRestriction Φ h₁ r ν (τ * gradedStep h₁ r ν)) := by
  obtain ⟨hΦ_cont, hΦ_eq⟩ := isVolterraVariationalSolution_iff.mp hΦ
  have hT_nn : 0 ≤ T := hT ▸ gradedNode_nonneg hh₁.le (zero_lt_one.trans hr).le N
  rw [hΦ_eq T ⟨hT_nn, le_rfl⟩]; ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sum_apply, matrixRLIntegral_apply,
    matrixSetIntegral_apply, smul_eq_mul]
  congr 1; rw [riemannLiouvilleIntegral_piecewise_terminal hα hh₁ (zero_lt_one.trans hr) hT
    (continuousOn_jacobian_mul_entry hJ hΦ_cont i j)]
  simp only [smul_eq_mul]; congr 1; refine Finset.sum_congr rfl fun ν _ ↦ ?_
  rw [meshKernelShift_of_ne_one hr.ne', zero_mul, add_zero]; simp_rw [localRestriction_apply]

/-- Exact uniform-mesh terminal variational matrix decomposition $\Phi(T) = I +
\frac{h^\alpha}{\Gamma(\alpha)} \sum_{\nu=0}^{N-1} \int_0^1 (N - \nu - \tau)^{\alpha-1}
f'(y_{\nu+1}(\tau h)) \Phi_{\nu+1}(\tau h)\,\mathrm{d}\tau$ for $h = T / N$ with $N \neq 0$. -/
theorem terminal_variational_uniform {m N : ℕ} {α T : ℝ}
    {f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)} {y : ℝ → EuclideanSpace ℝ (Fin m)}
    {Φ : ℝ → Matrix (Fin m) (Fin m) ℝ} (hΦ : IsVolterraVariationalSolution α T f y Φ) (hα : 0 < α)
    (hT : 0 < T) (hN : N ≠ 0) (hJ : ContinuousOn (fun x ↦ jacobianMatrix f (y x)) (Icc 0 T)) :
    Φ T = 1 + ((T / (N : ℝ)) ^ α / Real.Gamma α) • ∑ ν ∈ range N,
      matrixSetIntegral (Ioo (0 : ℝ) 1) fun τ ↦ (((N : ℝ) - (ν : ℝ)) - τ) ^ (α - 1) •
        (jacobianMatrix f (localRestriction y (T / (N : ℝ)) 1 ν (τ * (T / (N : ℝ)))) *
          localRestriction Φ (T / (N : ℝ)) 1 ν (τ * (T / (N : ℝ)))) := by
  obtain ⟨hΦ_cont, hΦ_eq⟩ := isVolterraVariationalSolution_iff.mp hΦ
  have hh : 0 < T / (N : ℝ) := div_pos hT (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN))
  rw [hΦ_eq T ⟨hT.le, le_rfl⟩]; ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sum_apply, matrixRLIntegral_apply,
    matrixSetIntegral_apply, smul_eq_mul]
  congr 1; rw [riemannLiouvilleIntegral_piecewise_terminal hα hh zero_lt_one
    (uniform_gradedNode_total T hN) (continuousOn_jacobian_mul_entry hJ hΦ_cont i j)]
  simp only [gradedStep_one_ratio, meshKernelShift_one, add_zero, smul_eq_mul]
  rw [← Finset.mul_sum, ← mul_assoc, ← div_eq_inv_mul]; congr 1
  refine Finset.sum_congr rfl fun ν hν ↦ ?_
  rw [Nat.cast_sub (Finset.mem_range.mp hν).le]; simp_rw [localRestriction_apply]

/-! ### Nodal Perturbation and Stopping-Criterion Error Bounds -/

/-- Mean-value nodal perturbation bound: if `yNode` has Fréchet derivative
`Matrix.toEuclideanCLM (ΦNode ξ)` bounded in operator norm by $M_n$ along
$\mathrm{convexHull}\,\mathbb{R}\,\{\rho_\ell, \rho^*\}$, then
$\|y_{\mathrm{node}}(\rho^*) - y_{\mathrm{node}}(\rho_\ell)\| \le M_n \|\rho^* - \rho_\ell\|$. -/
theorem nodal_perturbation_bound {m : ℕ}
    {yNode : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {ΦNode : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ}
    {ρℓ ρStar : EuclideanSpace ℝ (Fin m)} {Mn : ℝ}
    (hderiv : ∀ ξ ∈ convexHull ℝ {ρℓ, ρStar},
      HasFDerivAt yNode (Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ) (ΦNode ξ)) ξ)
    (hbound : ∀ ξ ∈ convexHull ℝ {ρℓ, ρStar},
      ‖Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ) (ΦNode ξ)‖ ≤ Mn) :
    ‖yNode ρStar - yNode ρℓ‖ ≤ Mn * ‖ρStar - ρℓ‖ := by
  have hs := convex_convexHull ℝ ({ρℓ, ρStar} : Set (EuclideanSpace ℝ (Fin m)))
  refine hs.norm_image_sub_le_of_norm_fderiv_le (fun ξ hξ ↦ (hderiv ξ hξ).differentiableAt)
    (fun ξ hξ ↦ ?_) (subset_convexHull ℝ _ (by simp)) (subset_convexHull ℝ _ (by simp))
  rw [(hderiv ξ hξ).fderiv]; exact hbound ξ hξ

/-- Triangle-inequality bound $\|\rho^* - \rho_\ell\| \le 2\,\mathrm{tol}$ under
`MeetsStoppingCriterion ρ tol ℓ` and $\|\rho_{\ell+1} - \rho^*\| \le \mathrm{tol}$. -/
theorem norm_root_sub_iterate_le_two_mul_tol {m ℓ : ℕ}
    {ρ : ℕ → EuclideanSpace ℝ (Fin m)} {ρStar : EuclideanSpace ℝ (Fin m)} {tol : ℝ}
    (hstop : MeetsStoppingCriterion ρ tol ℓ) (hrem : ‖ρ (ℓ + 1) - ρStar‖ ≤ tol) :
    ‖ρStar - ρ ℓ‖ ≤ 2 * tol := by
  rw [meetsStoppingCriterion_iff] at hstop
  have hrev : ‖ρStar - ρ (ℓ + 1)‖ ≤ tol := by rw [norm_sub_rev]; exact hrem
  calc ‖ρStar - ρ ℓ‖ = ‖(ρStar - ρ (ℓ + 1)) + (ρ (ℓ + 1) - ρ ℓ)‖ := by abel_nf
    _ ≤ ‖ρStar - ρ (ℓ + 1)‖ + ‖ρ (ℓ + 1) - ρ ℓ‖ := norm_add_le _ _
    _ ≤ tol + tol := add_le_add hrev hstop
    _ = 2 * tol := by ring

/-- Nodal trajectory error estimate $\|y_{\mathrm{node}}(\rho^*) - y_{\mathrm{node}}(\rho_\ell)\|
\le 2\,\mathrm{tol}\cdot M_n$ combining `MeetsStoppingCriterion`, $\|\rho_{\ell+1} - \rho^*\| \le
\mathrm{tol}$, and variational operator-norm bound $M_n$ along
$\mathrm{convexHull}\,\mathbb{R}\,\{\rho_\ell, \rho^*\}$. -/
theorem stopping_nodal_error_bound {m ℓ : ℕ}
    {yNode : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {ΦNode : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ}
    {ρ : ℕ → EuclideanSpace ℝ (Fin m)} {ρStar : EuclideanSpace ℝ (Fin m)} {tol Mn : ℝ}
    (hstop : MeetsStoppingCriterion ρ tol ℓ) (hrem : ‖ρ (ℓ + 1) - ρStar‖ ≤ tol)
    (hderiv : ∀ ξ ∈ convexHull ℝ {ρ ℓ, ρStar},
      HasFDerivAt yNode (Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ) (ΦNode ξ)) ξ)
    (hbound : ∀ ξ ∈ convexHull ℝ {ρ ℓ, ρStar},
      ‖Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ) (ΦNode ξ)‖ ≤ Mn) :
    ‖yNode ρStar - yNode (ρ ℓ)‖ ≤ 2 * tol * Mn := by
  have hMn : 0 ≤ Mn := (norm_nonneg _).trans (hbound (ρ ℓ) (subset_convexHull ℝ _ (by simp)))
  calc ‖yNode ρStar - yNode (ρ ℓ)‖ ≤ Mn * ‖ρStar - ρ ℓ‖ := nodal_perturbation_bound hderiv hbound
    _ ≤ Mn * (2 * tol) :=
        mul_le_mul_of_nonneg_left (norm_root_sub_iterate_le_two_mul_tol hstop hrem) hMn
    _ = 2 * tol * Mn := by ring

/-! ### Memory-Subscript Discrepancy Counterexample on Smooth Linear Systems -/

/-- Literal subscript-$n$ expression for the fractional memory sum on $[t_n, t_{n+1}]$, in which
the integrand evaluates $f(y_n(\tau h_n))$ on the current subinterval rather than $f(y_\nu(\tau
h_\nu))$ on each prior subinterval. -/
noncomputable def literalSubscriptMemoryTerm {m : ℕ} (α h₁ r : ℝ)
    (f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (y : ℝ → EuclideanSpace ℝ (Fin m)) (ρ : EuclideanSpace ℝ (Fin m))
    (n : ℕ) (c : ℝ) : EuclideanSpace ℝ (Fin m) :=
  ρ + (Real.Gamma α)⁻¹ • ∑ ν ∈ range n, (gradedStep h₁ r ν) ^ α • ∫ τ in Ioo (0 : ℝ) 1,
    (meshKernelShift r (n - ν) c - τ) ^ (α - 1) •
      f (localRestriction y h₁ r n (τ * gradedStep h₁ r n))

/-- Definitional unfolding of `literalSubscriptMemoryTerm`. -/
lemma literalSubscriptMemoryTerm_def {m : ℕ} (α h₁ r : ℝ)
    (f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (y : ℝ → EuclideanSpace ℝ (Fin m)) (ρ : EuclideanSpace ℝ (Fin m)) (n : ℕ) (c : ℝ) :
    literalSubscriptMemoryTerm α h₁ r f y ρ n c =
      ρ + (Real.Gamma α)⁻¹ • ∑ ν ∈ range n, (gradedStep h₁ r ν) ^ α • ∫ τ in Ioo (0 : ℝ) 1,
        (meshKernelShift r (n - ν) c - τ) ^ (α - 1) •
          f (localRestriction y h₁ r n (τ * gradedStep h₁ r n)) := by rfl

@[simp, grind =] theorem literalSubscriptMemoryTerm_zero {m : ℕ} (α h₁ r : ℝ)
    (f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (y : ℝ → EuclideanSpace ℝ (Fin m)) (ρ : EuclideanSpace ℝ (Fin m)) (c : ℝ) :
    literalSubscriptMemoryTerm α h₁ r f y ρ 0 c = ρ := by simp [literalSubscriptMemoryTerm]

/-- Canonical Mittag-Leffler trajectory $y(t) = E_\alpha(\max(0, t)^\alpha) \rho$ solving the
autonomous linear fractional Volterra equation $y(t) = \rho + (I_{0^+}^\alpha y)(t)$. -/
noncomputable def mittagLefflerTrajectory {m : ℕ} (α : ℝ)
    (ρ : EuclideanSpace ℝ (Fin m)) (t : ℝ) : EuclideanSpace ℝ (Fin m) :=
  Real.mittagLefflerOne α ((max 0 t) ^ α) • ρ

/-- Definitional unfolding of `mittagLefflerTrajectory`. -/
lemma mittagLefflerTrajectory_def {m : ℕ} (α : ℝ) (ρ : EuclideanSpace ℝ (Fin m)) :
    mittagLefflerTrajectory α ρ =
      fun t ↦ Real.mittagLefflerOne α ((max 0 t) ^ α) • ρ := by rfl

@[simp, grind =] theorem mittagLefflerTrajectory_apply {m : ℕ} (α : ℝ)
    (ρ : EuclideanSpace ℝ (Fin m)) (t : ℝ) :
    mittagLefflerTrajectory α ρ t = Real.mittagLefflerOne α ((max 0 t) ^ α) • ρ := by rfl

private lemma continuous_mittagLeffler_rpow_max {α : ℝ} (hα : 0 < α) :
    Continuous (fun t : ℝ ↦ Real.mittagLefflerOne α ((max 0 t) ^ α)) :=
  (Real.contDiff_mittagLefflerOne hα).continuous.comp
    ((Real.continuous_rpow_const hα.le).comp (continuous_const.max continuous_id))

private lemma strictMonoOn_mittagLeffler_rpow_max {α : ℝ} (hα : 0 < α) :
    StrictMonoOn (fun t : ℝ ↦ Real.mittagLefflerOne α ((max 0 t) ^ α)) (Ici 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici 0)
    (continuous_mittagLeffler_rpow_max hα).continuousOn fun t ht ↦ ?_
  rw [interior_Ici] at ht; have ht_pos : 0 < t := ht
  have hderiv : HasDerivAt (fun s : ℝ ↦ Real.mittagLefflerOne α ((max 0 s) ^ α))
      (1 * t ^ (α - 1) * Real.mittagLeffler α α (1 * t ^ α)) t := by
    refine (Real.hasDerivAt_mittagLefflerOne_mul_rpow hα 1 ht_pos).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds ht_pos] with s hs
    have hs_pos : 0 < s := hs; simp [max_eq_right hs_pos.le]
  rw [hderiv.deriv]
  have hml := Real.mittagLeffler_pos hα hα (by positivity : (0 : ℝ) ≤ 1 * t ^ α)
  positivity

private lemma mittagLefflerOne_volterra_scalar {α t : ℝ} (hα : 0 < α) (ht : 0 ≤ t) :
    Real.mittagLefflerOne α (t ^ α) =
      1 + riemannLiouvilleIntegral α 0
        (fun x ↦ Real.mittagLefflerOne α ((max 0 x) ^ α)) t := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simp [Real.zero_rpow hα.ne', Real.mittagLefflerOne_zero]
  · let μ : Measure ℝ := volume.restrict (Ioo (0 : ℝ) t)
    let F : ℕ → ℝ → ℝ := fun j x ↦
      ((t - x) ^ (α - 1) / Real.Gamma α) * ((x ^ α) ^ j / Real.Gamma (α * (j : ℝ) + 1))
    have hF_nn : ∀ j : ℕ, ∀ x ∈ Ioo (0 : ℝ) t, 0 ≤ F j x := fun j x hx ↦ by
      have hxt : 0 < t - x := sub_pos.mpr hx.2; have hx0 : 0 < x := hx.1
      have hGα := Real.Gamma_pos_of_pos hα
      have hGj := Real.Gamma_pos_of_pos (by positivity : 0 < α * (j : ℝ) + 1)
      dsimp only [F]; positivity
    have hF_int : ∀ j : ℕ, Integrable (F j) μ := fun j ↦ by
      let gj : ℝ → ℝ := fun x ↦ ((max 0 x) ^ α) ^ j / Real.Gamma (α * (j : ℝ) + 1)
      have hgj : Continuous gj :=
        (((Real.continuous_rpow_const hα.le).comp
          (continuous_const.max continuous_id)).pow j).div_const _
      refine (riemannLiouvilleIntegrable_iff.mp
        (hgj.continuousOn.riemannLiouvilleIntegrable hα (a := 0) (x := t))).congr_fun
          (fun x hx ↦ ?_) measurableSet_Ioo
      dsimp only [F, gj]; rw [max_eq_right hx.1.le, smul_eq_mul]
    have hF_eval : ∀ j : ℕ, ∫ x, F j x ∂μ =
        (t ^ α) ^ (j + 1) / Real.Gamma (α * ((j + 1 : ℕ) : ℝ) + 1) := fun j ↦ by
      have hGj := Real.Gamma_pos_of_pos (by positivity : 0 < α * (j : ℝ) + 1)
      have hβ : -1 < α * (j : ℝ) := by linarith [mul_nonneg hα.le (Nat.cast_nonneg j)]
      have hcongr : ∫ x, F j x ∂μ = (Real.Gamma (α * (j : ℝ) + 1))⁻¹ *
          riemannLiouvilleIntegral α 0 (fun x ↦ (x - 0) ^ (α * (j : ℝ))) t := by
        rw [riemannLiouvilleIntegral_def, ← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ ?_
        dsimp only [F]
        rw [sub_zero, smul_eq_mul, ← Real.rpow_natCast (x ^ α) j, ← Real.rpow_mul hx.1.le]; ring
      rw [hcongr, riemannLiouvilleIntegral_sub_rpow hα hβ ht_pos, sub_zero,
        show t ^ (α + α * (j : ℝ)) = (t ^ α) ^ (j + 1) by
          rw [← Real.rpow_natCast (t ^ α) (j + 1), ← Real.rpow_mul ht_pos.le]
          congr 1; push_cast; ring,
        show α + α * (j : ℝ) + 1 = α * ((j + 1 : ℕ) : ℝ) + 1 by push_cast; ring]
      field_simp [hGj.ne']
    have hshift : HasSum
        (fun j : ℕ ↦ (t ^ α) ^ (j + 1) / Real.Gamma (α * ((j + 1 : ℕ) : ℝ) + 1))
        (Real.mittagLefflerOne α (t ^ α) - 1) := by
      have hm := (Real.hasSum_mittagLeffler hα (α + 1) (t ^ α)).mul_left (t ^ α)
      have hrel := Real.mul_mittagLeffler_add_left hα 1 (t ^ α)
      rw [Real.Gamma_one, inv_one, ← Real.mittagLefflerOne_def] at hrel; rw [hrel] at hm
      exact hm.congr_fun fun j ↦ by rw [pow_succ', mul_div_assoc']; congr 2; push_cast; ring
    have hF_sum : Summable fun j : ℕ ↦ ∫ x, ‖F j x‖ ∂μ := by
      have hnorm : (fun j : ℕ ↦ ∫ x, ‖F j x‖ ∂μ) = fun j ↦ ∫ x, F j x ∂μ := by
        ext j; exact setIntegral_congr_fun measurableSet_Ioo fun x hx ↦
          Real.norm_of_nonneg (hF_nn j x hx)
      rw [hnorm]; simp_rw [hF_eval]; exact hshift.summable
    have hint_sum := MeasureTheory.hasSum_integral_of_summable_integral_norm hF_int hF_sum
    simp_rw [hF_eval] at hint_sum
    have htsum_eq : ∫ x, (∑' j : ℕ, F j x) ∂μ =
        riemannLiouvilleIntegral α 0
          (fun x ↦ Real.mittagLefflerOne α ((max 0 x) ^ α)) t := by
      rw [riemannLiouvilleIntegral_def]
      refine setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ ?_
      have hx_sum := ((Real.hasSum_mittagLeffler hα 1 (x ^ α)).mul_left
        ((t - x) ^ (α - 1) / Real.Gamma α)).tsum_eq
      dsimp only [F]; rw [hx_sum, max_eq_right hx.1.le, Real.mittagLefflerOne_def, smul_eq_mul]
    rw [htsum_eq] at hint_sum; linarith [hint_sum.unique hshift]

/-- For every $\alpha > 0$, $T \in \mathbb{R}$, and $\rho \in \mathbb{R}^m$,
`mittagLefflerTrajectory α ρ` solves `IsVolterraIVPSolution α T id ρ`. -/
theorem isVolterraIVPSolution_mittagLefflerTrajectory {m : ℕ} {α : ℝ} (T : ℝ)
    (hα : 0 < α) (ρ : EuclideanSpace ℝ (Fin m)) :
    IsVolterraIVPSolution α T id ρ (mittagLefflerTrajectory α ρ) := by
  rw [isVolterraIVPSolution_iff]
  refine ⟨((continuous_mittagLeffler_rpow_max hα).smul continuous_const).continuousOn, ?_⟩
  intro t ht
  rw [mittagLefflerTrajectory_apply, max_eq_right ht.1,
    mittagLefflerOne_volterra_scalar hα ht.1, add_smul, one_smul]; congr 1
  rw [riemannLiouvilleIntegral_def, riemannLiouvilleIntegral_def, ← integral_smul_const]
  exact setIntegral_congr_fun measurableSet_Ioo fun x _ ↦ by
    simp [mittagLefflerTrajectory_apply, smul_smul]

/-- Standing well-posedness check for the scalar autonomous linear problem $f = \mathrm{id}$ at
$\alpha = 1 / 2$ and $T = 2$: $\Phi(2) = E_{1/2}(\sqrt{2}) I_1$ has strictly positive determinant
$E_{1/2}(\sqrt{2}) > 0$, so every $\rho^*$ defines a well-posed terminal value problem root. -/
theorem isWellPosedTVPRoot_mittagLeffler_scalar (ρStar : EuclideanSpace ℝ (Fin 1)) :
    IsWellPosedTVPRoot
      (fun ξ ↦ mittagLefflerTrajectory (1 / 2) ξ 2)
      (fun _ ↦ Real.mittagLefflerOne (1 / 2) ((2 : ℝ) ^ (1 / 2 : ℝ)) •
        (1 : Matrix (Fin 1) (Fin 1) ℝ))
      (mittagLefflerTrajectory (1 / 2) ρStar 2) ρStar := by
  rw [isWellPosedTVPRoot_iff]; refine ⟨rfl, ?_⟩
  rw [Matrix.det_smul, Fintype.card_fin, pow_one, Matrix.det_one, mul_one]
  exact (Real.mittagLefflerOne_pos (by norm_num) (by positivity)).ne'

private lemma memory_subscript_discrepancy_two_step
    {h₁ r : ℝ} (hh₁ : 0 < h₁) (hr : 0 < r) (hT : gradedNode h₁ r 2 = 2) :
    let ρ₁ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
    let y := mittagLefflerTrajectory (1 / 2) ρ₁
    localRestriction y h₁ r 1 0 = exactMemoryTerm (1 / 2) h₁ r id y ρ₁ 1 0 ∧
      localRestriction y h₁ r 1 0 ≠ literalSubscriptMemoryTerm (1 / 2) h₁ r id y ρ₁ 1 0 ∧
      localRestriction y h₁ r 1 0 ≠
        literalSubscriptMemoryTerm (1 / 2) h₁ r id y ρ₁ 1 0 +
          ((gradedStep h₁ r 1) ^ (1 / 2 : ℝ) / Real.Gamma (1 / 2)) •
            ∫ τ in Ioo (0 : ℝ) 0, ((0 : ℝ) - τ) ^ ((1 / 2 : ℝ) - 1) •
              id (localRestriction y h₁ r 1 (τ * gradedStep h₁ r 1)) := by
  dsimp only
  set ρ₁ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  set y := mittagLefflerTrajectory (1 / 2) ρ₁
  have hα : (0 : ℝ) < 1 / 2 := by norm_num
  have hy_sol : IsVolterraIVPSolution (1 / 2) 2 id ρ₁ y :=
    isVolterraIVPSolution_mittagLefflerTrajectory 2 hα ρ₁
  have hexact : localRestriction y h₁ r 1 0 = exactMemoryTerm (1 / 2) h₁ r id y ρ₁ 1 0 := by
    have h := localRestriction_eq_exactMemoryTerm_add hy_sol hα hh₁ hr hT
      (isVolterraIVPSolution_iff.mp hy_sol).1 (by norm_num : 1 < 2) ⟨le_rfl, by norm_num⟩
    rw [zero_mul, Set.Ioo_eq_empty_of_le (le_refl (0 : ℝ)), setIntegral_empty, smul_zero,
      add_zero] at h
    exact h
  have hne : localRestriction y h₁ r 1 0 ≠
      literalSubscriptMemoryTerm (1 / 2) h₁ r id y ρ₁ 1 0 := by
    rw [hexact]; intro heq
    have hcoord := congr_arg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v.ofLp 0) heq
    let u : ℝ → ℝ := fun t ↦ Real.mittagLefflerOne (1 / 2) ((max 0 t) ^ (1 / 2 : ℝ))
    have hu_cont : Continuous u := continuous_mittagLeffler_rpow_max hα
    have hu_mono : StrictMonoOn u (Ici 0) := strictMonoOn_mittagLeffler_rpow_max hα
    have hρ1_0 : ρ₁.ofLp 0 = 1 := rfl
    have hproj : ∀ g : ℝ → ℝ, (Real.Gamma (1 / 2))⁻¹ * ((∫ τ in Ioo (0 : ℝ) 1,
        (1 - τ) ^ ((1 / 2 : ℝ) - 1) • (g τ • ρ₁)).ofLp 0) =
          riemannLiouvilleIntegral (1 / 2) 0 g 1 := fun g ↦ by
      simp_rw [← smul_assoc, smul_eq_mul]; rw [integral_smul_const]
      rw [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, hρ1_0, mul_one,
        riemannLiouvilleIntegral_def, ← integral_const_mul]
      exact setIntegral_congr_fun measurableSet_Ioo fun τ _ ↦ by simp only [smul_eq_mul]; ring
    simp only [exactMemoryTerm_def, literalSubscriptMemoryTerm_def, Finset.sum_range_one,
      Nat.sub_zero, meshKernelShift_one_zero, gradedStep_zero, gradedNode_zero, gradedNode_succ,
      zero_add, id_eq, localRestriction_apply, y, mittagLefflerTrajectory_apply, WithLp.ofLp_add,
      WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hcoord
    have hh1_pow : (h₁ ^ (1 / 2 : ℝ)) ≠ 0 := (Real.rpow_pos_of_pos hh₁ _).ne'
    have hrl_eq : riemannLiouvilleIntegral (1 / 2) 0 (fun τ ↦ u (τ * h₁)) 1 =
        riemannLiouvilleIntegral (1 / 2) 0 (fun τ ↦ u (h₁ + τ * gradedStep h₁ r 1)) 1 := by
      rw [← hproj (fun τ ↦ u (τ * h₁)), ← hproj (fun τ ↦ u (h₁ + τ * gradedStep h₁ r 1))]
      exact mul_left_cancel₀ hh1_pow (by linarith)
    set h₂ := gradedStep h₁ r 1
    have hh₂ : 0 < h₂ := gradedStep_pos hh₁ hr 1
    let g₁ : ℝ → ℝ := fun τ ↦ u (τ * h₁)
    let g₂ : ℝ → ℝ := fun τ ↦ u (h₁ + τ * h₂)
    have hg₁_int : RiemannLiouvilleIntegrable (1 / 2) 0 g₁ 1 :=
      (hu_cont.comp (continuous_id.mul continuous_const)).continuousOn
        |>.riemannLiouvilleIntegrable hα
    have hg₂_int : RiemannLiouvilleIntegrable (1 / 2) 0 g₂ 1 :=
      (hu_cont.comp (continuous_const.add
        (continuous_id.mul continuous_const))).continuousOn.riemannLiouvilleIntegrable hα
    have hdiff_zero : riemannLiouvilleIntegral (1 / 2) 0 (g₂ - g₁) 1 = 0 := by
      rw [riemannLiouvilleIntegral_sub hg₂_int hg₁_int, hrl_eq, sub_self]
    let δ : ℝ := min (u h₁ - u (h₁ / 2)) (u (h₁ + h₂ / 2) - u h₁)
    have hδ_pos : 0 < δ := lt_min
      (sub_pos.mpr (hu_mono (mem_Ici.mpr (by positivity)) (mem_Ici.mpr hh₁.le) (by linarith)))
      (sub_pos.mpr (hu_mono (mem_Ici.mpr hh₁.le) (mem_Ici.mpr (by positivity)) (by linarith)))
    have hconst_int : RiemannLiouvilleIntegrable (1 / 2) 0 (fun _ : ℝ ↦ δ) 1 :=
      continuousOn_const.riemannLiouvilleIntegrable hα
    have hle_zero : riemannLiouvilleIntegral (1 / 2) 0 (fun _ : ℝ ↦ δ) 1 ≤ 0 := by
      refine (riemannLiouvilleIntegral_mono_on hα hconst_int (hg₂_int.sub hg₁_int) fun τ hτ ↦ ?_)
        |>.trans_eq hdiff_zero
      dsimp only [g₁, g₂, Pi.sub_apply]
      have hτ0 : 0 ≤ τ * h₁ := mul_nonneg hτ.1.le hh₁.le
      have hτ2 : 0 ≤ h₁ + τ * h₂ := add_nonneg hh₁.le (mul_nonneg hτ.1.le hh₂.le)
      rcases le_or_gt τ (1 / 2 : ℝ) with hle | hgt
      · have hu1 : u (τ * h₁) ≤ u (h₁ / 2) :=
          hu_mono.monotoneOn (mem_Ici.mpr hτ0) (mem_Ici.mpr (by positivity)) (by nlinarith)
        have hu2 : u h₁ ≤ u (h₁ + τ * h₂) :=
          hu_mono.monotoneOn (mem_Ici.mpr hh₁.le) (mem_Ici.mpr hτ2) (by nlinarith [hτ.1, hh₂])
        linarith [min_le_left (u h₁ - u (h₁ / 2)) (u (h₁ + h₂ / 2) - u h₁)]
      · have hu1 : u (τ * h₁) ≤ u h₁ :=
          hu_mono.monotoneOn (mem_Ici.mpr hτ0) (mem_Ici.mpr hh₁.le) (by nlinarith [hτ.2, hh₁])
        have hu2 : u (h₁ + h₂ / 2) ≤ u (h₁ + τ * h₂) :=
          hu_mono.monotoneOn (mem_Ici.mpr (by positivity)) (mem_Ici.mpr hτ2) (by nlinarith)
        linarith [min_le_right (u h₁ - u (h₁ / 2)) (u (h₁ + h₂ / 2) - u h₁)]
    rw [riemannLiouvilleIntegral_const hα zero_le_one δ, sub_zero, Real.one_rpow,
      smul_eq_mul] at hle_zero
    have hG : 0 < Real.Gamma (1 / 2 + 1) := Real.Gamma_pos_of_pos (by norm_num)
    have hpos : 0 < 1 / Real.Gamma (1 / 2 + 1) * δ := by positivity
    linarith
  refine ⟨hexact, hne, ?_⟩
  rw [Set.Ioo_eq_empty_of_le (le_refl (0 : ℝ)), setIntegral_empty, smul_zero, add_zero]
  exact hne

/-- Uniform-mesh counterexample ($m = 1$, $\alpha = 1 / 2$, $T = 2$, $N = 2$, $h = 1$, $r = 1$,
$f = \mathrm{id}$, $\rho_1 = 1$, $n = 1$, $c = 0$): `exactMemoryTerm` satisfies the subinterval
identity whereas `literalSubscriptMemoryTerm` fails it. -/
theorem uniform_memory_subscript_counterexample :
    let ρ₁ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
    let y := mittagLefflerTrajectory (1 / 2) ρ₁
    IsVolterraIVPSolution (1 / 2) 2 id ρ₁ y ∧ gradedNode 1 1 2 = 2 ∧
      localRestriction y 1 1 1 0 = exactMemoryTerm (1 / 2) 1 1 id y ρ₁ 1 0 ∧
      localRestriction y 1 1 1 0 ≠ literalSubscriptMemoryTerm (1 / 2) 1 1 id y ρ₁ 1 0 ∧
      localRestriction y 1 1 1 0 ≠ literalSubscriptMemoryTerm (1 / 2) 1 1 id y ρ₁ 1 0 +
        ((gradedStep 1 1 1) ^ (1 / 2 : ℝ) / Real.Gamma (1 / 2)) • ∫ τ in Ioo (0 : ℝ) 0,
          ((0 : ℝ) - τ) ^ ((1 / 2 : ℝ) - 1) • id (localRestriction y 1 1 1 (τ * gradedStep 1 1 1))
    := by
  dsimp only
  have hnode : gradedNode 1 1 2 = 2 := by norm_num [gradedNode_one_ratio]
  obtain ⟨h1, h2, h3⟩ := memory_subscript_discrepancy_two_step zero_lt_one zero_lt_one hnode
  exact ⟨isVolterraIVPSolution_mittagLefflerTrajectory 2 (by norm_num) _, hnode, h1, h2, h3⟩

/-- Graded-mesh counterexample ($m = 1$, $\alpha = 1 / 2$, $T = 2$, $N = 2$, $h_1 = 2 / 3$,
$r = 2 > 1$, $f = \mathrm{id}$, $\rho_1 = 1$, $n = 1$, $c = 0$): `exactMemoryTerm` satisfies the
subinterval identity whereas `literalSubscriptMemoryTerm` fails it. -/
theorem graded_memory_subscript_counterexample :
    let ρ₁ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
    let y := mittagLefflerTrajectory (1 / 2) ρ₁
    IsVolterraIVPSolution (1 / 2) 2 id ρ₁ y ∧ gradedNode (2 / 3) 2 2 = 2 ∧
      localRestriction y (2 / 3) 2 1 0 = exactMemoryTerm (1 / 2) (2 / 3) 2 id y ρ₁ 1 0 ∧
      localRestriction y (2 / 3) 2 1 0 ≠
        literalSubscriptMemoryTerm (1 / 2) (2 / 3) 2 id y ρ₁ 1 0 ∧
      localRestriction y (2 / 3) 2 1 0 ≠
        literalSubscriptMemoryTerm (1 / 2) (2 / 3) 2 id y ρ₁ 1 0 +
          ((gradedStep (2 / 3) 2 1) ^ (1 / 2 : ℝ) / Real.Gamma (1 / 2)) • ∫ τ in Ioo (0 : ℝ) 0,
            ((0 : ℝ) - τ) ^ ((1 / 2 : ℝ) - 1) •
              id (localRestriction y (2 / 3) 2 1 (τ * gradedStep (2 / 3) 2 1)) := by
  dsimp only
  have hnode : gradedNode (2 / 3) 2 2 = 2 := by
    rw [gradedNode_eq_geom (by norm_num : (2 : ℝ) ≠ 1) 2]; norm_num
  obtain ⟨h1, h2, h3⟩ := memory_subscript_discrepancy_two_step (by norm_num) (by norm_num) hnode
  exact ⟨isVolterraIVPSolution_mittagLefflerTrajectory 2 (by norm_num) _, hnode, h1, h2, h3⟩

end Papers.arxiv_2312_08516
