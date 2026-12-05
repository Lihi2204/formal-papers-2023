module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Mark Edelman, Avigayil B. Helman, and Rasa Smidtaite, "Bifurcations and transition to chaos in
generalized fractional maps of the orders 0 < α < 1", arXiv:2303.02501 (v1), DOI
10.1063/5.0151812, https://arxiv.org/abs/2303.02501v1. Original paper copyright (c) 2023 Mark
Edelman, Avigayil B. Helman, and Rasa Smidtaite, licensed under Creative Commons Attribution 4.0
International (CC BY 4.0, https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
definitions, statements, and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.Analysis.DiscreteFractional.CaputoDifference
public import PaperLib.Analysis.DiscreteFractional.FactorialPower

import PaperLib.Analysis.SpecialFunctions.GammaRatio
import Mathlib.Analysis.PSeries

/-!
# Generalized Fractional Maps, Difference Spaces, and Fractional Kernels

Formalizes the foundational definitions and analytic kernel properties from Section 2 of
`arXiv:2303.02501v1` (*Bifurcations and transition to chaos in generalized fractional maps of the
orders $0 < \alpha < 1$*):

* `mapDefect`, `scaledGenerator`, `generalizedFractionalOrbit`,
  `IsGeneralizedFractionalTrajectory`: the generalized universal $\alpha$-map
  $x_n = x_0 - \sum_{k=0}^{n-1} G^0(x_k) U_\alpha(n - k)$ with
  $G^0(x) = h^\alpha G(x) / \Gamma(\alpha)$ and $G_K(x) = x - F_K(x)$, together with the
  regular-map reduction at $\alpha = 1, h = 1$.
* `isDivergentDiffSpace`: the discrete function space $\mathbb{D}^i(\mathbb{N}_1)$ of sequences
  whose $i$-th forward differences have unbounded partial sums while their $(i+1)$-st forward
  differences are absolutely summable with strictly positive sum.
* `powerLawKernel`, `fallingFactorialKernel`, `hFallingPow`, `hCaputoFracDiff`: the power-law
  kernel $U_\alpha(n) = n^{\alpha - 1}$ and the falling-factorial kernel
  $U_\alpha(n) = (n + \alpha - 2)^{(\alpha - 1)}$ arising from the Caputo $h$-difference equation,
  with its exact Caputo--Volterra equivalence `hCaputoFracDiff_eq_iff_generalizedFractionalOrbit`.
* `tendsto_gamma_add_one_div_gamma_mul_rpow`, `tendsto_fallingPow_div_rpow`: the Gamma-ratio
  asymptotic $\lim_{t \to \infty} \frac{\Gamma(t + 1)}{\Gamma(t + 1 - \alpha) t^\alpha} = 1$.
* `tendsto_powerLawKernel_zero`, `powerLawKernel_mem_divergentDiffSpace`,
  `tendsto_fallingFactorialKernel_zero`, `fallingFactorialKernel_mem_divergentDiffSpace`: limits to
  zero and membership in $\mathbb{D}^0(\mathbb{N}_1)$ for $0 < \alpha < 1$.

## Source correspondence

* `BifurcationsCSMar.tex` (, `arXiv:2303.02501v1`):
  - : `generalizedFractionalOrbit`, `IsGeneralizedFractionalTrajectory`.
  - , , : `isDivergentDiffSpace`.
  - , : `mapDefect`, `generalizedFractionalOrbit_one_one_unit`.
  - : `powerLawKernel`, `powerLawKernel_mem_divergentDiffSpace`.
  - , : `hCaputoFracDiff`,
    `hCaputoFracDiff_eq_iff_generalizedFractionalOrbit`.
  - , , : `fallingFactorialKernel`,
    `hFallingPow`, `fallingFactorialKernel_mem_divergentDiffSpace`.
  - : `tendsto_gamma_add_one_div_gamma_mul_rpow`,
    `tendsto_fallingPow_div_rpow`.

## Formalization Notes

None for the declarations in this module; see `README.md#formalization-notes` for discrepancies
in the cycle-sum identity and bifurcation theorem documented in later modules.
-/

public section

open Filter Topology

namespace Papers.arxiv_2303_02501

/-! ### Generalized Universal Alpha-Map -/

/-- Map defect $G(x) = x - F(x)$ generalizing the one-dimensional map $x_{n+1} = F(x_n)$. -/
def mapDefect (F : ℝ → ℝ) (x : ℝ) : ℝ :=
  x - F x

/-- Definitional unfolding of `mapDefect`. -/
theorem mapDefect_def (F : ℝ → ℝ) : mapDefect F = fun x ↦ x - F x := by
  rfl

/-- Pointwise evaluation of `mapDefect`. -/
@[simp, grind =]
theorem mapDefect_apply (F : ℝ → ℝ) (x : ℝ) : mapDefect F x = x - F x := by
  rfl

/-- Scaled generator $G^0(x) = h^\alpha G(x) / \Gamma(\alpha)$ appearing in Eq. .
-/
noncomputable def scaledGenerator (h α : ℝ) (G : ℝ → ℝ) (x : ℝ) : ℝ :=
  h ^ α * G x / Real.Gamma α

/-- Definitional unfolding of `scaledGenerator`. -/
theorem scaledGenerator_def (h α : ℝ) (G : ℝ → ℝ) :
    scaledGenerator h α G = fun x ↦ h ^ α * G x / Real.Gamma α := by
  rfl

/-- Pointwise evaluation of `scaledGenerator`. -/
@[simp, grind =]
theorem scaledGenerator_apply (h α : ℝ) (G : ℝ → ℝ) (x : ℝ) :
    scaledGenerator h α G x = h ^ α * G x / Real.Gamma α := by
  rfl

/-- At regular order $\alpha = 1$ and unit step $h = 1$, `scaledGenerator 1 1 G` reduces to `G`. -/
theorem scaledGenerator_one_one (G : ℝ → ℝ) (x : ℝ) :
    scaledGenerator 1 1 G x = G x := by
  simp [scaledGenerator_apply]

/-- Generalized universal $\alpha$-map trajectory starting from initial condition `x₀`:
$x_n = x_0 - \sum_{k=0}^{n-1} G^0(x_k) U(n - k)$. -/
noncomputable def generalizedFractionalOrbit (h α : ℝ) (G : ℝ → ℝ) (U : ℤ → ℝ) (x₀ : ℝ) :
    ℕ → ℝ
  | 0 => x₀
  | n + 1 =>
    x₀ - ∑ k : Fin (n + 1),
      scaledGenerator h α G (generalizedFractionalOrbit h α G U x₀ k.1) *
        U ((n + 1 : ℤ) - (k.1 : ℤ))
termination_by n => n
decreasing_by exact k.isLt

/-- At $n = 0$, the generalized fractional orbit starts at `x₀`. -/
@[simp, grind =]
theorem generalizedFractionalOrbit_zero (h α : ℝ) (G : ℝ → ℝ) (U : ℤ → ℝ) (x₀ : ℝ) :
    generalizedFractionalOrbit h α G U x₀ 0 = x₀ := by
  rw [generalizedFractionalOrbit]

/-- Recursive recurrence step for `generalizedFractionalOrbit`. -/
theorem generalizedFractionalOrbit_succ (h α : ℝ) (G : ℝ → ℝ) (U : ℤ → ℝ) (x₀ : ℝ) (n : ℕ) :
    generalizedFractionalOrbit h α G U x₀ (n + 1) =
      x₀ - ∑ k ∈ Finset.range (n + 1),
        scaledGenerator h α G (generalizedFractionalOrbit h α G U x₀ k) *
          U ((n + 1 : ℤ) - (k : ℤ)) := by
  conv_lhs => rw [generalizedFractionalOrbit]
  congr 1
  exact Fin.sum_univ_eq_sum_range
    (fun k ↦ scaledGenerator h α G (generalizedFractionalOrbit h α G U x₀ k) *
      U ((n + 1 : ℤ) - (k : ℤ))) (n + 1)

/-- Closed Volterra convolution equation satisfied at every index `n : ℕ` by
`generalizedFractionalOrbit`. -/
theorem generalizedFractionalOrbit_eq (h α : ℝ) (G : ℝ → ℝ) (U : ℤ → ℝ) (x₀ : ℝ) (n : ℕ) :
    generalizedFractionalOrbit h α G U x₀ n =
      x₀ - ∑ k ∈ Finset.range n,
        scaledGenerator h α G (generalizedFractionalOrbit h α G U x₀ k) *
          U ((n : ℤ) - (k : ℤ)) := by
  cases n with
  | zero => simp
  | succ n => exact generalizedFractionalOrbit_succ h α G U x₀ n

/-- Predicate asserting that `x : ℕ → ℝ` solves the generalized universal $\alpha$-map
. -/
def IsGeneralizedFractionalTrajectory (h α : ℝ) (G : ℝ → ℝ) (U : ℤ → ℝ) (x : ℕ → ℝ) : Prop :=
  ∀ n : ℕ, x n = x 0 - ∑ k ∈ Finset.range n, scaledGenerator h α G (x k) * U ((n : ℤ) - (k : ℤ))

/-- A sequence solves the generalized universal $\alpha$-map if and only if it equals
`generalizedFractionalOrbit` starting at `x 0`. -/
@[simp, grind =]
theorem isGeneralizedFractionalTrajectory_iff (h α : ℝ) (G : ℝ → ℝ) (U : ℤ → ℝ) (x : ℕ → ℝ) :
    IsGeneralizedFractionalTrajectory h α G U x ↔
      x = generalizedFractionalOrbit h α G U (x 0) := by
  constructor
  · intro hx
    ext n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      rw [hx n, generalizedFractionalOrbit_eq]
      congr 1
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [ih k (Finset.mem_range.mp hk)]
  · intro hx n
    rw [hx, generalizedFractionalOrbit_eq, generalizedFractionalOrbit_zero]

/-- Every `generalizedFractionalOrbit` satisfies `IsGeneralizedFractionalTrajectory`. -/
theorem generalizedFractionalOrbit_isTrajectory (h α : ℝ) (G : ℝ → ℝ) (U : ℤ → ℝ) (x₀ : ℝ) :
    IsGeneralizedFractionalTrajectory h α G U (generalizedFractionalOrbit h α G U x₀) := by
  rw [isGeneralizedFractionalTrajectory_iff, generalizedFractionalOrbit_zero]

/-- When $\alpha = 1$, $h = 1$, $G(x) = x - F(x)$, and $U(m) = \mathbf{1}_{m > 0}$, the generalized
fractional orbit reduces to the regular one-dimensional map $x_{n+1} = F(x_n)$.
-/
theorem generalizedFractionalOrbit_one_one_unit (F : ℝ → ℝ) (x₀ : ℝ) (n : ℕ) :
    generalizedFractionalOrbit 1 1 (mapDefect F) (fun m : ℤ ↦ if 0 < m then 1 else 0) x₀ (n + 1) =
      F (generalizedFractionalOrbit 1 1 (mapDefect F)
        (fun m : ℤ ↦ if 0 < m then 1 else 0) x₀ n) := by
  set U : ℤ → ℝ := fun m ↦ if 0 < m then 1 else 0
  set x := generalizedFractionalOrbit 1 1 (mapDefect F) U x₀
  have hcur : x (n + 1) =
      x₀ - ∑ k ∈ Finset.range (n + 1), scaledGenerator 1 1 (mapDefect F) (x k) := by
    change generalizedFractionalOrbit 1 1 (mapDefect F) U x₀ (n + 1) = _
    rw [generalizedFractionalOrbit_succ]
    congr 1
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hklt : k < n + 1 := Finset.mem_range.mp hk
    have hpos : (0 : ℤ) < (n + 1 : ℤ) - (k : ℤ) := by omega
    change scaledGenerator 1 1 (mapDefect F) (x k) *
        (if 0 < (n + 1 : ℤ) - (k : ℤ) then 1 else 0) =
      scaledGenerator 1 1 (mapDefect F) (x k)
    simp only [hpos, ↓reduceIte, mul_one]
  have hprev : x n = x₀ - ∑ k ∈ Finset.range n, scaledGenerator 1 1 (mapDefect F) (x k) := by
    change generalizedFractionalOrbit 1 1 (mapDefect F) U x₀ n = _
    rw [generalizedFractionalOrbit_eq]
    congr 1
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hklt : k < n := Finset.mem_range.mp hk
    have hpos : (0 : ℤ) < (n : ℤ) - (k : ℤ) := by omega
    change scaledGenerator 1 1 (mapDefect F) (x k) *
        (if 0 < (n : ℤ) - (k : ℤ) then 1 else 0) =
      scaledGenerator 1 1 (mapDefect F) (x k)
    simp only [hpos, ↓reduceIte, mul_one]
  rw [hcur, Finset.sum_range_succ, scaledGenerator_one_one, mapDefect_apply]
  linarith

/-! ### Difference Space D^i(N_1) -/

/-- The discrete function space $\mathbb{D}^i(\mathbb{N}_1)$: sequences whose $i$-th unit-step
forward differences have unbounded partial
sums on $\mathbb{N}_1$ and whose $(i + 1)$-st forward differences are absolutely summable on
$\mathbb{N}_1$ with strictly positive sum. -/
def isDivergentDiffSpace (i : ℕ) (f : ℤ → ℝ) : Prop :=
  (∀ N : ℕ, ∃ M : ℕ,
    (N : ℝ) < |∑ k ∈ Finset.Icc (1 : ℤ) (M : ℤ), (fwdDiff (1 : ℤ))^[i] f k|) ∧
    ∃ C : ℝ, 0 < C ∧ HasSum (fun k : ℕ ↦ |(fwdDiff (1 : ℤ))^[i + 1] f ((k : ℤ) + 1)|) C

/-- Definitional characterization of `isDivergentDiffSpace`. -/
theorem isDivergentDiffSpace_iff (i : ℕ) (f : ℤ → ℝ) :
    isDivergentDiffSpace i f ↔
      (∀ N : ℕ, ∃ M : ℕ,
        (N : ℝ) < |∑ k ∈ Finset.Icc (1 : ℤ) (M : ℤ), (fwdDiff (1 : ℤ))^[i] f k|) ∧
        ∃ C : ℝ, 0 < C ∧ HasSum (fun k : ℕ ↦ |(fwdDiff (1 : ℤ))^[i + 1] f ((k : ℤ) + 1)|) C := by
  exact Iff.rfl

/-- Every member of $\mathbb{D}^i(\mathbb{N}_1)$ has summable absolute $(i+1)$-st forward
differences on $\mathbb{N}_1$. -/
theorem summable_abs_fwdDiff_of_isDivergentDiffSpace {i : ℕ} {f : ℤ → ℝ}
    (hf : isDivergentDiffSpace i f) :
    Summable (fun k : ℕ ↦ |(fwdDiff (1 : ℤ))^[i + 1] f ((k : ℤ) + 1)|) :=
  let ⟨_, _, hsum⟩ := hf.2
  hsum.summable

/-! ### Power-Law and Falling-Factorial Kernels -/

/-- Power-law kernel $U_\alpha(n) = n^{\alpha - 1}$ for $n > 0$ and $0$ for $n \le 0$. -/
noncomputable def powerLawKernel (α : ℝ) (n : ℤ) : ℝ :=
  if 0 < n then (n : ℝ) ^ (α - 1) else 0

/-- Definitional unfolding of `powerLawKernel`. -/
theorem powerLawKernel_def (α : ℝ) (n : ℤ) :
    powerLawKernel α n = if 0 < n then (n : ℝ) ^ (α - 1) else 0 := by
  rfl

/-- `powerLawKernel α n` vanishes for `n ≤ 0`. -/
@[simp, grind =]
theorem powerLawKernel_of_nonpos {α : ℝ} {n : ℤ} (hn : n ≤ 0) :
    powerLawKernel α n = 0 := by
  simp [powerLawKernel_def, not_lt.mpr hn]

/-- Evaluation of `powerLawKernel α n` for `0 < n`. -/
@[simp, grind =]
theorem powerLawKernel_of_pos {α : ℝ} {n : ℤ} (hn : 0 < n) :
    powerLawKernel α n = (n : ℝ) ^ (α - 1) := by
  simp [powerLawKernel_def, hn]

/-- Evaluation of `powerLawKernel` at positive integer `k + 1`. -/
theorem powerLawKernel_natCast_succ (α : ℝ) (k : ℕ) :
    powerLawKernel α ((k : ℤ) + 1) = ((k : ℝ) + 1) ^ (α - 1) := by
  rw [powerLawKernel_of_pos (by omega)]
  norm_cast

/-- Positivity of `powerLawKernel α n` for `0 < n`. -/
theorem powerLawKernel_pos {α : ℝ} {n : ℤ} (hn : 0 < n) :
    0 < powerLawKernel α n := by
  rw [powerLawKernel_of_pos hn]
  exact Real.rpow_pos_of_pos (by exact_mod_cast hn) _

/-- Nonnegativity of `powerLawKernel` on all `n : ℤ`. -/
theorem powerLawKernel_nonneg (α : ℝ) (n : ℤ) :
    0 ≤ powerLawKernel α n := by
  by_cases hn : 0 < n
  · exact (powerLawKernel_pos hn).le
  · rw [powerLawKernel_of_nonpos (not_lt.mp hn)]

/-- Monotone decrease of `powerLawKernel α` on positive integers when `α ≤ 1`. -/
theorem powerLawKernel_antitone {α : ℝ} (hα : α ≤ 1) {m n : ℤ} (hm : 0 < m) (hmn : m ≤ n) :
    powerLawKernel α n ≤ powerLawKernel α m := by
  have hn : 0 < n := lt_of_lt_of_le hm hmn
  rw [powerLawKernel_of_pos hm, powerLawKernel_of_pos hn]
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hmn_real : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hmn
  rw [show α - 1 = -(1 - α) by ring, Real.rpow_neg hm_pos.le, Real.rpow_neg (by linarith),
    ← one_div, ← one_div]
  refine (one_div_le_one_div (Real.rpow_pos_of_pos (by linarith) _)
    (Real.rpow_pos_of_pos hm_pos _)).mpr ?_
  exact Real.rpow_le_rpow hm_pos.le hmn_real (sub_nonneg.mpr hα)

/-- Strict decrease of `powerLawKernel α` on positive integers when `α < 1`. -/
theorem powerLawKernel_strictAnti {α : ℝ} (hα : α < 1) {m n : ℤ} (hm : 0 < m) (hmn : m < n) :
    powerLawKernel α n < powerLawKernel α m := by
  have hn : 0 < n := lt_trans hm hmn
  rw [powerLawKernel_of_pos hm, powerLawKernel_of_pos hn]
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hmn_real : (m : ℝ) < (n : ℝ) := by exact_mod_cast hmn
  rw [show α - 1 = -(1 - α) by ring, Real.rpow_neg hm_pos.le, Real.rpow_neg (by linarith),
    ← one_div, ← one_div]
  refine (one_div_lt_one_div (Real.rpow_pos_of_pos (by linarith) _)
    (Real.rpow_pos_of_pos hm_pos _)).mpr ?_
  exact Real.rpow_lt_rpow hm_pos.le hmn_real (sub_pos.mpr hα)

/-- Falling-factorial kernel $U_\alpha(n) = (n + \alpha - 2)^{(\alpha - 1)}$ for $n > 0$ and
$0$ for $n \le 0$. -/
noncomputable def fallingFactorialKernel (α : ℝ) (n : ℤ) : ℝ :=
  if 0 < n then Real.fallingPow ((n : ℝ) + α - 2) (α - 1) else 0

/-- Definitional unfolding of `fallingFactorialKernel`. -/
theorem fallingFactorialKernel_def (α : ℝ) (n : ℤ) :
    fallingFactorialKernel α n =
      if 0 < n then Real.fallingPow ((n : ℝ) + α - 2) (α - 1) else 0 := by
  rfl

/-- `fallingFactorialKernel α n` vanishes for `n ≤ 0`. -/
@[simp, grind =]
theorem fallingFactorialKernel_of_nonpos {α : ℝ} {n : ℤ} (hn : n ≤ 0) :
    fallingFactorialKernel α n = 0 := by
  simp [fallingFactorialKernel_def, not_lt.mpr hn]

/-- Evaluation of `fallingFactorialKernel α n` for `0 < n`. -/
@[simp, grind =]
theorem fallingFactorialKernel_of_pos {α : ℝ} {n : ℤ} (hn : 0 < n) :
    fallingFactorialKernel α n = Real.fallingPow ((n : ℝ) + α - 2) (α - 1) := by
  simp [fallingFactorialKernel_def, hn]

/-- Evaluation at $n = 1$: $U_\alpha(1) = (\alpha - 1)^{(\alpha - 1)} = \Gamma(\alpha)$. -/
theorem fallingFactorialKernel_one (α : ℝ) :
    fallingFactorialKernel α 1 = Real.Gamma α := by
  rw [fallingFactorialKernel_of_pos zero_lt_one, Real.fallingPow_def]
  rw [show ((1 : ℤ) : ℝ) + α - 2 + 1 = α by norm_num; ring,
    show α - (α - 1) = 1 by ring, Real.Gamma_one, div_one]

/-- Exact Cesàro-kernel representation for `0 < α`:
`fallingFactorialKernel α (k + 1) = Γ(α) * DiscreteFractional.cesaroKernel α k`. -/
theorem fallingFactorialKernel_eq_gamma_mul_cesaroKernel {α : ℝ} (hα : 0 < α) (k : ℕ) :
    fallingFactorialKernel α ((k : ℤ) + 1) =
      Real.Gamma α * DiscreteFractional.cesaroKernel α k := by
  rw [fallingFactorialKernel_of_pos (by omega), Real.fallingPow_def,
    DiscreteFractional.cesaroKernel_eq_gamma_div_of_pos hα k]
  rw [show (((k : ℤ) + 1 : ℤ) : ℝ) + α - 2 + 1 = α + (k : ℝ) by push_cast; ring,
    show α + (k : ℝ) - (α - 1) = (k : ℝ) + 1 by ring]
  have hΓ : Real.Gamma α ≠ 0 := (Real.Gamma_pos_of_pos hα).ne'
  field_simp [hΓ]

/-- Positivity of `fallingFactorialKernel α n` for `0 < α` and `0 < n`. -/
theorem fallingFactorialKernel_pos {α : ℝ} (hα : 0 < α) {n : ℤ} (hn : 0 < n) :
    0 < fallingFactorialKernel α n := by
  obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ n - 1)
  have hnk : n = (k : ℤ) + 1 := by omega
  rw [hnk, fallingFactorialKernel_eq_gamma_mul_cesaroKernel hα k]
  exact mul_pos (Real.Gamma_pos_of_pos hα) (DiscreteFractional.cesaroKernel_pos hα k)

/-- Nonnegativity of `fallingFactorialKernel α` when `0 < α`. -/
theorem fallingFactorialKernel_nonneg {α : ℝ} (hα : 0 < α) (n : ℤ) :
    0 ≤ fallingFactorialKernel α n := by
  by_cases hn : 0 < n
  · exact (fallingFactorialKernel_pos hα hn).le
  · rw [fallingFactorialKernel_of_nonpos (not_lt.mp hn)]

/-- Monotone decrease of `fallingFactorialKernel α` on positive integers when `0 < α ≤ 1`. -/
theorem fallingFactorialKernel_antitone {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) {m n : ℤ}
    (hm : 0 < m) (hmn : m ≤ n) :
    fallingFactorialKernel α n ≤ fallingFactorialKernel α m := by
  obtain ⟨a, ha⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ m - 1)
  obtain ⟨b, hb⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ n - 1)
  have hab : a ≤ b := by omega
  have hm_eq : m = (a : ℤ) + 1 := by omega
  have hn_eq : n = (b : ℤ) + 1 := by omega
  rw [hm_eq, hn_eq, fallingFactorialKernel_eq_gamma_mul_cesaroKernel hα0 a,
    fallingFactorialKernel_eq_gamma_mul_cesaroKernel hα0 b]
  refine mul_le_mul_of_nonneg_left ?_ (Real.Gamma_pos_of_pos hα0).le
  clear hm_eq hn_eq hm hmn ha hb m n
  induction hab with
  | refl => exact le_rfl
  | step _ ih =>
    exact (DiscreteFractional.cesaroKernel_succ_le_of_le_one hα0.le hα1 _).trans ih

/-- Strict decrease of `fallingFactorialKernel α` on positive integers when `0 < α < 1`. -/
theorem fallingFactorialKernel_strictAnti {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {m n : ℤ}
    (hm : 0 < m) (hmn : m < n) :
    fallingFactorialKernel α n < fallingFactorialKernel α m := by
  obtain ⟨a, ha⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ m - 1)
  obtain ⟨b, hb⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ n - 1)
  have hm_eq : m = (a : ℤ) + 1 := by omega
  have hn_eq : n = (b : ℤ) + 1 := by omega
  have hab : a + 1 ≤ b := by omega
  rw [hm_eq, hn_eq, fallingFactorialKernel_eq_gamma_mul_cesaroKernel hα0 a,
    fallingFactorialKernel_eq_gamma_mul_cesaroKernel hα0 b]
  refine mul_lt_mul_of_pos_left ?_ (Real.Gamma_pos_of_pos hα0)
  have hstep : DiscreteFractional.cesaroKernel α (a + 1) <
      DiscreteFractional.cesaroKernel α a := by
    rw [DiscreteFractional.cesaroKernel_succ_right]
    have hrat : (α + (a : ℝ)) / ((a : ℝ) + 1) < 1 := by
      rw [div_lt_one (by positivity)]
      linarith
    exact mul_lt_of_lt_one_left (DiscreteFractional.cesaroKernel_pos hα0 a) hrat
  have hle : DiscreteFractional.cesaroKernel α b ≤
      DiscreteFractional.cesaroKernel α (a + 1) := by
    clear hm_eq hn_eq hm hmn ha hb m n hstep
    induction hab with
    | refl => exact le_rfl
    | step _ ih =>
      exact (DiscreteFractional.cesaroKernel_succ_le_of_le_one hα0.le hα1.le _).trans ih
  exact lt_of_le_of_lt hle hstep

/-! ### h-Falling Factorial and Caputo h-Difference Equivalence -/

/-- The $h$-falling factorial $t_h^{(\alpha)} = h^\alpha (t / h)^{(\alpha)}$. -/
noncomputable def hFallingPow (h t α : ℝ) : ℝ :=
  h ^ α * Real.fallingPow (t / h) α

/-- Definitional unfolding of `hFallingPow`. -/
theorem hFallingPow_def (h t α : ℝ) :
    hFallingPow h t α = h ^ α * Real.fallingPow (t / h) α := by
  rfl

/-- Euler Gamma representation of `hFallingPow`. -/
theorem hFallingPow_eq_gamma_div (h t α : ℝ) :
    hFallingPow h t α = h ^ α * Real.Gamma (t / h + 1) / Real.Gamma (t / h + 1 - α) := by
  rw [hFallingPow_def, Real.fallingPow_def, mul_div_assoc]

/-- Left Caputo $h$-difference operator $(_0\Delta^\nu_{h,*} x)((k + 1 - \nu)h)$ on $y_n =
x(nh)$. -/
noncomputable def hCaputoFracDiff (h ν : ℝ) (y : ℕ → ℝ) (k : ℕ) : ℝ :=
  h ^ (-ν) * DiscreteFractional.caputoFracDiff ν y k

/-- Definitional unfolding of `hCaputoFracDiff`. -/
theorem hCaputoFracDiff_def (h ν : ℝ) (y : ℕ → ℝ) (k : ℕ) :
    hCaputoFracDiff h ν y k = h ^ (-ν) * DiscreteFractional.caputoFracDiff ν y k := by
  rfl

/-- **Caputo $h$-difference–Volterra equivalence**: for `0 < h` and `0 < α` (covering $0 <
\alpha < 1$, where
$m = \lceil \alpha \rceil = 1$), a sequence `y : ℕ → ℝ` (`y n = x (n * h)`) satisfies the Caputo
$h$-difference equation $(_0\Delta^\alpha_{h,*} x)(t) = -G(x(t + (\alpha - 1)h))$ at
$t = (k + 1 - \alpha)h$ for all $k \in \mathbb{N}$ if and only if it equals
`generalizedFractionalOrbit h α G (fallingFactorialKernel α) (y 0)`. -/
theorem hCaputoFracDiff_eq_iff_generalizedFractionalOrbit {h α : ℝ} (hh : 0 < h) (hα : 0 < α)
    (G : ℝ → ℝ) (y : ℕ → ℝ) :
    (∀ k : ℕ, hCaputoFracDiff h α y k = -G (y k)) ↔
      y = generalizedFractionalOrbit h α G (fallingFactorialKernel α) (y 0) := by
  have hmul : ∀ k : ℕ, hCaputoFracDiff h α y k = -G (y k) ↔
      DiscreteFractional.caputoFracDiff α y k = -(h ^ α * G (y k)) := by
    intro k
    rw [hCaputoFracDiff_def]
    have hpow : h ^ α * h ^ (-α) = 1 := by
      rw [← Real.rpow_add hh, add_neg_cancel, Real.rpow_zero]
    constructor
    · intro hk
      have h1 := congrArg (h ^ α * ·) hk
      rw [← mul_assoc, hpow, one_mul, mul_neg] at h1
      exact h1
    · intro hk
      have h1 := congrArg (h ^ (-α) * ·) hk
      rw [mul_neg, ← mul_assoc, mul_comm (h ^ (-α)) (h ^ α), hpow, one_mul] at h1
      exact h1
  simp_rw [hmul, DiscreteFractional.caputoFracDiff_eq_iff,
    ← isGeneralizedFractionalTrajectory_iff, IsGeneralizedFractionalTrajectory]
  refine forall_congr' fun n ↦ ?_
  rw [DiscreteFractional.shiftedFracSum_eq_sum_Icc]
  have hsum : (∑ j ∈ Finset.Icc 1 n,
      DiscreteFractional.cesaroKernel α (n - j) • (-(h ^ α * G (y (j - 1))))) =
      -∑ k ∈ Finset.range n,
        scaledGenerator h α G (y k) * fallingFactorialKernel α ((n : ℤ) - (k : ℤ)) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_bij (fun j _ ↦ j - 1) (fun j hj ↦ ?_) (fun j₁ hj₁ j₂ hj₂ h ↦ ?_)
      (fun k hk ↦ ?_) (fun j hj ↦ ?_)
    · rw [Finset.mem_Icc] at hj
      rw [Finset.mem_range]
      omega
    · rw [Finset.mem_Icc] at hj₁ hj₂
      omega
    · rw [Finset.mem_range] at hk
      exact ⟨k + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by simp⟩
    · rw [Finset.mem_Icc] at hj
      have hsub : (n : ℤ) - ((j - 1 : ℕ) : ℤ) = ((n - j : ℕ) : ℤ) + 1 := by omega
      rw [hsub, fallingFactorialKernel_eq_gamma_mul_cesaroKernel hα (n - j), smul_eq_mul,
        scaledGenerator_apply]
      have hΓ : Real.Gamma α ≠ 0 := (Real.Gamma_pos_of_pos hα).ne'
      field_simp [hΓ]
  rw [hsum, sub_eq_add_neg]

/-! ### Gamma-Ratio Asymptotics and Kernel Properties -/

/-- **Gamma-ratio asymptotic limit**:
$\lim_{t \to \infty} \frac{\Gamma(t + 1)}{\Gamma(t + 1 - \alpha) t^\alpha} = 1$ for every
`α : ℝ`. -/
theorem tendsto_gamma_add_one_div_gamma_mul_rpow (α : ℝ) :
    Tendsto (fun t : ℝ ↦ Real.Gamma (t + 1) / (Real.Gamma (t + 1 - α) * t ^ α))
      atTop (𝓝 1) := by
  have hdelta0 : (0 : ℝ) < 1 := zero_lt_one
  have hdeltapi : (1 : ℝ) < Real.pi := by linarith [Real.two_le_pi]
  obtain ⟨R, _, C, _, hC⟩ :=
    Complex.exists_norm_Gamma_add_div_Gamma_add_mul_cpow_sub_one_le hdelta0 hdeltapi
      (1 : ℂ) ((1 - α : ℝ) : ℂ)
  have hbound : ∀ᶠ t : ℝ in atTop,
      ‖Real.Gamma (t + 1) / (Real.Gamma (t + 1 - α) * t ^ α) - 1‖ ≤ C / t := by
    filter_upwards [eventually_ge_atTop (max R 1)] with t ht
    have htR : R ≤ t := (le_max_left R 1).trans ht
    have ht1 : 1 ≤ t := (le_max_right R 1).trans ht
    have ht0 : 0 < t := lt_of_lt_of_le zero_lt_one ht1
    have harg : |(t : ℂ).arg| ≤ Real.pi - 1 := by
      rw [Complex.arg_ofReal_of_nonneg ht0.le, abs_zero]
      linarith [Real.two_le_pi]
    have hnorm : R ≤ ‖(t : ℂ)‖ := by
      simpa [Complex.norm_real, Real.norm_of_nonneg ht0.le] using htR
    have hcomp := hC (t : ℂ) harg hnorm
    have hcast :
        ((Real.Gamma (t + 1) / (Real.Gamma (t + 1 - α) * t ^ α) - 1 : ℝ) : ℂ) =
          Complex.Gamma ((t : ℂ) + 1) /
            (Complex.Gamma ((t : ℂ) + ((1 - α : ℝ) : ℂ)) *
              (t : ℂ) ^ ((1 : ℂ) - ((1 - α : ℝ) : ℂ))) - 1 := by
      have ht_cpow : (t : ℂ) ^ ((1 : ℂ) - ((1 - α : ℝ) : ℂ)) = ((t ^ α : ℝ) : ℂ) := by
        have hexp : (1 : ℂ) - ((1 - α : ℝ) : ℂ) = (α : ℂ) := by
          push_cast
          ring
        rw [hexp, Complex.ofReal_cpow ht0.le]
      rw [ht_cpow, show t + 1 - α = t + (1 - α) by ring]
      push_cast
      rw [← Complex.Gamma_ofReal (t + 1), ← Complex.Gamma_ofReal (t + (1 - α))]
      push_cast
      ring_nf
    rw [← Complex.norm_real, hcast]
    simpa [Complex.norm_real, Real.norm_of_nonneg ht0.le] using hcomp
  have hdiv : Tendsto (fun t : ℝ ↦ C / t) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  exact tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero'
    (Eventually.of_forall fun _ ↦ norm_nonneg _) hbound hdiv)

/-- **Falling-factorial power asymptotic limit**:
$\lim_{t \to \infty} \frac{t^{(\alpha)}}{t^\alpha} = 1$ for every `α : ℝ`. -/
theorem tendsto_fallingPow_div_rpow (α : ℝ) :
    Tendsto (fun t : ℝ ↦ Real.fallingPow t α / t ^ α) atTop (𝓝 1) := by
  refine (tendsto_gamma_add_one_div_gamma_mul_rpow α).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t _
  rw [Real.fallingPow_def, div_div]

/-- The power-law kernel converges to zero at infinity when `α < 1`. -/
theorem tendsto_powerLawKernel_zero {α : ℝ} (hα : α < 1) :
    Tendsto (fun n : ℕ ↦ powerLawKernel α n) atTop (𝓝 0) := by
  have hrpow : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (α - 1)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using
      (tendsto_rpow_neg_atTop (sub_pos.mpr hα)).comp tendsto_natCast_atTop_atTop
  refine hrpow.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℤ) < (n : ℤ) := by exact_mod_cast hn
  rw [powerLawKernel_of_pos hn_pos, Int.cast_natCast]

private lemma fwdDiff_one_eq_sub (f : ℤ → ℝ) (k : ℤ) :
    fwdDiff (1 : ℤ) f k = f (k + 1) - f k :=
  rfl

private lemma hasSum_of_antitone_tendsto_zero {u : ℤ → ℝ} (hu_anti : ∀ k : ℕ, u (k + 2) ≤ u (k + 1))
    (hu_tendsto : Tendsto (fun k : ℕ ↦ u (k + 1)) atTop (𝓝 0)) :
    HasSum (fun k : ℕ ↦ |fwdDiff (1 : ℤ) u ((k : ℤ) + 1)|) (u 1) := by
  have hterm : ∀ k : ℕ, |fwdDiff (1 : ℤ) u ((k : ℤ) + 1)| =
      u ((k : ℤ) + 1) - u (((k + 1 : ℕ) : ℤ) + 1) := by
    intro k
    rw [fwdDiff_one_eq_sub]
    have hle : u (((k : ℤ) + 1) + 1) ≤ u ((k : ℤ) + 1) := by
      simpa [add_assoc] using hu_anti k
    rw [abs_of_nonpos (sub_nonpos.mpr hle), neg_sub]
    push_cast
    ring_nf
  simp_rw [hterm]
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun k ↦ sub_nonneg.mpr (by
    push_cast
    simpa [add_assoc] using hu_anti k))]
  have hsum : ∀ n : ℕ, (∑ k ∈ Finset.range n, (u ((k : ℤ) + 1) - u (((k + 1 : ℕ) : ℤ) + 1))) =
      u 1 - u ((n : ℤ) + 1) := by
    intro n
    simpa using Finset.sum_range_sub' (fun k : ℕ ↦ u ((k : ℤ) + 1)) n
  simp_rw [hsum]
  simpa using tendsto_const_nhds.sub hu_tendsto

/-- For `0 < α < 1`, the power-law kernel belongs to $\mathbb{D}^0(\mathbb{N}_1)$. -/
theorem powerLawKernel_mem_divergentDiffSpace {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    isDivergentDiffSpace 0 (powerLawKernel α) := by
  refine ⟨fun N ↦ ?_, ⟨powerLawKernel α 1, powerLawKernel_pos zero_lt_one, ?_⟩⟩
  · have hnot : ¬Summable (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1)) := by
      intro hsum
      have hsum' : Summable (fun k : ℕ ↦ (((k + 1 : ℕ) : ℝ))⁻¹) := by
        simpa [one_div, Nat.cast_add, Nat.cast_one] using hsum
      have h1 : Summable (fun k : ℕ ↦ ((k : ℝ))⁻¹) :=
        (summable_nat_add_iff (f := fun k : ℕ ↦ (k : ℝ)⁻¹) 1).mp hsum'
      exact Real.not_summable_natCast_inv h1
    have hnonneg : ∀ k : ℕ, 0 ≤ (1 : ℝ) / ((k : ℝ) + 1) := fun _ ↦ by positivity
    obtain ⟨M, hM⟩ := not_summable_iff_tendsto_nat_atTop_of_nonneg hnonneg |>.mp hnot
      |>.eventually (eventually_gt_atTop (N : ℝ)) |>.exists
    refine ⟨M, ?_⟩
    have hsum_le : (∑ k ∈ Finset.range M, (1 : ℝ) / ((k : ℝ) + 1)) ≤
        ∑ k ∈ Finset.Icc (1 : ℤ) (M : ℤ), (fwdDiff (1 : ℤ))^[0] (powerLawKernel α) k := by
      have hbij : ∑ k ∈ Finset.range M, powerLawKernel α ((k : ℤ) + 1) =
          ∑ k ∈ Finset.Icc (1 : ℤ) (M : ℤ), (fwdDiff (1 : ℤ))^[0] (powerLawKernel α) k := by
        refine Finset.sum_bij (fun k _ ↦ (k : ℤ) + 1) (fun k hk ↦ ?_) (fun _ _ _ _ h ↦ by omega)
          (fun m hm ↦ ?_) (fun k _ ↦ rfl)
        · rw [Finset.mem_range] at hk
          rw [Finset.mem_Icc]
          omega
        · rw [Finset.mem_Icc] at hm
          exact ⟨(m - 1).toNat, Finset.mem_range.mpr (by omega), by omega⟩
      rw [← hbij]
      refine Finset.sum_le_sum fun k _ ↦ ?_
      rw [powerLawKernel_natCast_succ]
      have hk1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
      rw [one_div, ← Real.rpow_neg_one ((k : ℝ) + 1)]
      exact Real.rpow_le_rpow_of_exponent_le hk1 (by linarith)
    have hpos : 0 ≤ ∑ k ∈ Finset.Icc (1 : ℤ) (M : ℤ),
        (fwdDiff (1 : ℤ))^[0] (powerLawKernel α) k :=
      Finset.sum_nonneg fun k _ ↦ powerLawKernel_nonneg α k
    rw [abs_of_nonneg hpos]
    exact lt_of_lt_of_le hM hsum_le
  · refine hasSum_of_antitone_tendsto_zero ?_ ?_
    · intro k
      exact powerLawKernel_antitone hα1.le (by omega) (by omega)
    · exact (tendsto_powerLawKernel_zero hα1).comp (tendsto_add_atTop_nat 1)

/-- The falling-factorial kernel converges to zero at infinity when `0 < α < 1`. -/
theorem tendsto_fallingFactorialKernel_zero {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    Tendsto (fun n : ℕ ↦ fallingFactorialKernel α n) atTop (𝓝 0) := by
  have hshift : Tendsto (fun n : ℕ ↦ (n : ℝ) + α - 2) atTop atTop := by
    simpa [add_sub_assoc] using
      tendsto_atTop_add_const_right atTop (α - 2) tendsto_natCast_atTop_atTop
  have hratio : Tendsto (fun n : ℕ ↦
      Real.fallingPow ((n : ℝ) + α - 2) (α - 1) / ((n : ℝ) + α - 2) ^ (α - 1))
      atTop (𝓝 1) :=
    (tendsto_fallingPow_div_rpow (α - 1)).comp hshift
  have hrpow : Tendsto (fun n : ℕ ↦ ((n : ℝ) + α - 2) ^ (α - 1)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using
      (tendsto_rpow_neg_atTop (sub_pos.mpr hα1)).comp hshift
  have hprod : Tendsto (fun n : ℕ ↦
      (Real.fallingPow ((n : ℝ) + α - 2) (α - 1) / ((n : ℝ) + α - 2) ^ (α - 1)) *
        ((n : ℝ) + α - 2) ^ (α - 1)) atTop (𝓝 (1 * 0)) :=
    hratio.mul hrpow
  rw [one_mul] at hprod
  refine hprod.congr' ?_
  filter_upwards [eventually_ge_atTop 3] with n hn
  have hnpos : (0 : ℤ) < (n : ℤ) := by omega
  have htpos : (0 : ℝ) < (n : ℝ) + α - 2 := by
    have : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hpow_ne : ((n : ℝ) + α - 2) ^ (α - 1) ≠ 0 := (Real.rpow_pos_of_pos htpos _).ne'
  rw [fallingFactorialKernel_of_pos hnpos, Int.cast_natCast, div_mul_cancel₀ _ hpow_ne]

private lemma cesaroKernel_ge_div {α : ℝ} (hα : 0 < α) (j : ℕ) (hj : 1 ≤ j) :
    α / (j : ℝ) ≤ DiscreteFractional.cesaroKernel α j := by
  rw [DiscreteFractional.cesaroKernel_eq_prod_range]
  cases j with
  | zero => omega
  | succ k =>
    rw [Finset.prod_range_succ', Nat.cast_zero, add_zero, Nat.factorial_succ, Nat.cast_mul]
    have hprod_ge : ∀ m : ℕ,
        (Nat.factorial m : ℝ) ≤ ∏ i ∈ Finset.range m, (α + ((i + 1 : ℕ) : ℝ)) := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Nat.factorial_succ, Nat.cast_mul, Finset.prod_range_succ,
          mul_comm (∏ i ∈ Finset.range m, (α + ((i + 1 : ℕ) : ℝ))) (α + ((m + 1 : ℕ) : ℝ))]
        exact mul_le_mul (by linarith) ih (by positivity) (by positivity)
    have hfac_pos : (0 : ℝ) < (Nat.factorial k : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
    have hk_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    rw [div_le_div_iff₀ hk_pos (mul_pos hk_pos hfac_pos)]
    have hmul := mul_le_mul_of_nonneg_left (hprod_ge k) (mul_nonneg hα.le hk_pos.le)
    linarith

/-- For `0 < α < 1`, the falling-factorial kernel belongs to $\mathbb{D}^0(\mathbb{N}_1)$. -/
theorem fallingFactorialKernel_mem_divergentDiffSpace {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    isDivergentDiffSpace 0 (fallingFactorialKernel α) := by
  refine ⟨fun N ↦ ?_, ⟨fallingFactorialKernel α 1, fallingFactorialKernel_pos hα0 zero_lt_one, ?_⟩⟩
  · have hnot : ¬Summable (fun k : ℕ ↦ (Real.Gamma α * α) * ((k : ℝ) + 1)⁻¹) := by
      intro hsum
      have hc : Real.Gamma α * α ≠ 0 := mul_ne_zero (Real.Gamma_pos_of_pos hα0).ne' hα0.ne'
      have hterm : ∀ k : ℕ,
          (Real.Gamma α * α)⁻¹ * ((Real.Gamma α * α) * ((k : ℝ) + 1)⁻¹) =
            (((k + 1 : ℕ) : ℝ))⁻¹ := fun k ↦ by
        rw [← mul_assoc, inv_mul_cancel₀ hc, one_mul]
        push_cast
        rfl
      have h1 : Summable (fun k : ℕ ↦ (((k + 1 : ℕ) : ℝ))⁻¹) :=
        (hsum.mul_left (Real.Gamma α * α)⁻¹).congr hterm
      have h2 : Summable (fun k : ℕ ↦ (k : ℝ)⁻¹) :=
        (summable_nat_add_iff (f := fun k : ℕ ↦ (k : ℝ)⁻¹) 1).mp h1
      exact Real.not_summable_natCast_inv h2
    have hnonneg : ∀ k : ℕ, 0 ≤ (Real.Gamma α * α) * ((k : ℝ) + 1)⁻¹ := fun _ ↦
      mul_nonneg (mul_nonneg (Real.Gamma_pos_of_pos hα0).le hα0.le) (by positivity)
    obtain ⟨M, hM⟩ := not_summable_iff_tendsto_nat_atTop_of_nonneg hnonneg |>.mp hnot
      |>.eventually (eventually_gt_atTop (N : ℝ)) |>.exists
    refine ⟨M + 1, ?_⟩
    have hsum_le : (∑ k ∈ Finset.range M, (Real.Gamma α * α) * ((k : ℝ) + 1)⁻¹) ≤
        ∑ k ∈ Finset.Icc (1 : ℤ) ((M + 1 : ℕ) : ℤ),
          (fwdDiff (1 : ℤ))^[0] (fallingFactorialKernel α) k := by
      have hbij : ∑ k ∈ Finset.range M, fallingFactorialKernel α ((k : ℤ) + 2) =
          ∑ k ∈ Finset.Icc (2 : ℤ) ((M + 1 : ℕ) : ℤ),
            (fwdDiff (1 : ℤ))^[0] (fallingFactorialKernel α) k := by
        refine Finset.sum_bij (fun k _ ↦ (k : ℤ) + 2) (fun k hk ↦ ?_) (fun _ _ _ _ h ↦ by omega)
          (fun m hm ↦ ?_) (fun k _ ↦ rfl)
        · rw [Finset.mem_range] at hk
          rw [Finset.mem_Icc]
          omega
        · rw [Finset.mem_Icc] at hm
          exact ⟨(m - 2).toNat, Finset.mem_range.mpr (by omega), by omega⟩
      have hsub : (Finset.Icc (2 : ℤ) ((M + 1 : ℕ) : ℤ)) ⊆
          Finset.Icc (1 : ℤ) ((M + 1 : ℕ) : ℤ) := by
        intro m hm
        rw [Finset.mem_Icc] at hm ⊢
        omega
      have hle_icc : ∑ k ∈ Finset.range M, fallingFactorialKernel α ((k : ℤ) + 2) ≤
          ∑ k ∈ Finset.Icc (1 : ℤ) ((M + 1 : ℕ) : ℤ),
            (fwdDiff (1 : ℤ))^[0] (fallingFactorialKernel α) k := by
        rw [hbij]
        exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun m _ _ ↦
          fallingFactorialKernel_nonneg hα0 m
      refine le_trans ?_ hle_icc
      refine Finset.sum_le_sum fun k _ ↦ ?_
      have hcast : ((k : ℤ) + 2 : ℤ) = (((k + 1 : ℕ) : ℤ) + 1) := by push_cast; ring
      rw [hcast, fallingFactorialKernel_eq_gamma_mul_cesaroKernel hα0 (k + 1)]
      have hdiv := cesaroKernel_ge_div hα0 (k + 1) (by omega)
      have hmul := mul_le_mul_of_nonneg_left hdiv (Real.Gamma_pos_of_pos hα0).le
      simpa [div_eq_mul_inv, mul_assoc] using hmul
    have hpos : 0 ≤ ∑ k ∈ Finset.Icc (1 : ℤ) ((M + 1 : ℕ) : ℤ),
        (fwdDiff (1 : ℤ))^[0] (fallingFactorialKernel α) k :=
      Finset.sum_nonneg fun k _ ↦ fallingFactorialKernel_nonneg hα0 k
    rw [abs_of_nonneg hpos]
    exact lt_of_lt_of_le hM hsum_le
  · refine hasSum_of_antitone_tendsto_zero ?_ ?_
    · intro k
      exact fallingFactorialKernel_antitone hα0 hα1.le (by omega) (by omega)
    · exact (tendsto_fallingFactorialKernel_zero hα0 hα1).comp (tendsto_add_atTop_nat 1)

end Papers.arxiv_2303_02501
