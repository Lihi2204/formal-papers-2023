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

public import Papers.arxiv_2303_02501.Defs
public import Papers.arxiv_2303_02501.HalfCycleAlgebra

import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Tactic

/-!
# Asymptotic Cycle Equations and Infinite-Series Kernel Coefficients

Formalizes the infinite-series coefficients $S_{j+1, l}$, their periodic
extension, the corrected telescoping sum identity, period
doubling of coefficients, and the asymptotic period-$l$ point system from Sections 2–3 of
`arXiv:2303.02501v1`:

* `cycleCoeff`, `periodicCycleCoeff`: the series
  $S_{j+1, l} = \sum_{k=0}^\infty [U(lk + j) - U(lk + j + 1)]$ and its $l$-periodic extension
  to all $k \in \mathbb{Z}$.
* `summable_cycleCoeff`, `summable_cycleCoeff_of_isDivergentDiffSpace`,
  `sum_cycleCoeff_eq_neg_limit`, `sum_cycleCoeff_eq_zero_of_tendsto_zero`: absolute
  convergence for kernels in $\mathbb{D}^0(\mathbb{N}_1)$ and the exact telescoping sum
  $\sum_{j=1}^l S_{j, l} = -L$ whenever $U(0) = 0$ and $U(n) \to L$ (vanishing when $L = 0$).
* `cycleCoeff_double_add`, `periodicCycleCoeff_double_add`: period-doubling identity
  $S_{j+1, l} = S_{j+1, 2l} + S_{j+1+l, 2l}$.
* `IsAsymptoticPeriodPoint`, `isAsymptoticPeriodPoint_double`,
  `isAsymptoticPeriodPoint_of_tendsto_orbit`: equations for asymptotically period-$l$ points,
  doubling stability when $\lim_{n \to \infty} U(n) = 0$, and derivation from convergent
  generalized fractional trajectories.

## Source correspondence

* `BifurcationsCSMar.tex` (, ,
  `arXiv:2303.02501v1`):
  - , : `IsAsymptoticPeriodPoint`,
    `isAsymptoticPeriodPoint_of_tendsto_orbit`.
  - : `cycleCoeff`, `summable_cycleCoeff`.
  - : `sum_cycleCoeff_eq_neg_limit`, `sum_cycleCoeff_eq_zero_of_tendsto_zero`.
  - : `periodicCycleCoeff`, `periodicCycleCoeff_add`.

## Formalization Notes

Equation  ($\sum_{j=1}^l S_{j, l} = 0$) does not hold for arbitrary kernels
$U \in \mathbb{D}^0(\mathbb{N}_1)$ with $U(n) = 0$ for $n \le 0$: the general telescoping value
is $-\lim_{n \to \infty} U(n)$, which vanishes under the additional condition
$\lim_{n \to \infty} U(n) = 0$ (satisfied by `powerLawKernel` and `fallingFactorialKernel`,
and formalized in `sum_cycleCoeff_eq_zero_of_tendsto_zero`). See
`README.md#formalization-notes`.
-/

public section

open Filter Topology

namespace Papers.arxiv_2303_02501

/-! ### Cycle Coefficients and Periodic Extension -/

/-- Infinite-series cycle coefficient $S_{j+1, l}$:
$S_{j+1, l} = \sum_{k=0}^\infty (U(l k + j) - U(l k + j + 1))$. -/
noncomputable def cycleCoeff (U : ℤ → ℝ) (l j : ℕ) : ℝ :=
  ∑' k : ℕ, (U ((l : ℤ) * (k : ℤ) + (j : ℤ)) - U ((l : ℤ) * (k : ℤ) + (j : ℤ) + 1))

/-- Definitional unfolding of `cycleCoeff`. -/
theorem cycleCoeff_def (U : ℤ → ℝ) (l j : ℕ) :
    cycleCoeff U l j =
      ∑' k : ℕ, (U ((l : ℤ) * (k : ℤ) + (j : ℤ)) - U ((l : ℤ) * (k : ℤ) + (j : ℤ) + 1)) := by
  rfl

/-- Periodic extension $S_{k, l}$ of `cycleCoeff U l` to all `k : ℤ`:
for $0 < l$ and $0 \le j < l$, `periodicCycleCoeff U l (j + 1) = cycleCoeff U l j` and
`periodicCycleCoeff U l (k + l) = periodicCycleCoeff U l k`. -/
noncomputable def periodicCycleCoeff (U : ℤ → ℝ) (l : ℕ) (k : ℤ) : ℝ :=
  if l = 0 then 0 else cycleCoeff U l ((k - 1) % (l : ℤ)).toNat

/-- Definitional unfolding of `periodicCycleCoeff`. -/
theorem periodicCycleCoeff_def (U : ℤ → ℝ) (l : ℕ) (k : ℤ) :
    periodicCycleCoeff U l k =
      if l = 0 then 0 else cycleCoeff U l ((k - 1) % (l : ℤ)).toNat := by
  rfl

/-- At period `l = 0`, `periodicCycleCoeff` is `0`. -/
@[simp]
theorem periodicCycleCoeff_zero_period (U : ℤ → ℝ) (k : ℤ) :
    periodicCycleCoeff U 0 k = 0 := by
  simp [periodicCycleCoeff_def]

/-- Exact `l`-periodicity of `periodicCycleCoeff`. -/
@[simp]
theorem periodicCycleCoeff_add (U : ℤ → ℝ) (l : ℕ) (k : ℤ) :
    periodicCycleCoeff U l (k + (l : ℤ)) = periodicCycleCoeff U l k := by
  by_cases hl : l = 0
  · subst hl
    simp
  · simp only [periodicCycleCoeff_def, hl, ↓reduceIte]
    congr 2
    rw [show k + (l : ℤ) - 1 = (k - 1) + (l : ℤ) by ring, Int.add_emod_right]

/-- Backward `l`-periodicity of `periodicCycleCoeff`. -/
theorem periodicCycleCoeff_sub (U : ℤ → ℝ) (l : ℕ) (k : ℤ) :
    periodicCycleCoeff U l (k - (l : ℤ)) = periodicCycleCoeff U l k := by
  have h := periodicCycleCoeff_add U l (k - (l : ℤ))
  simpa [sub_add_cancel] using h.symm

/-- Agreement of `periodicCycleCoeff U l ((j : ℤ) + 1)` with `cycleCoeff U l j` for `j < l`. -/
@[simp]
theorem periodicCycleCoeff_of_lt (U : ℤ → ℝ) {l j : ℕ} (hj : j < l) :
    periodicCycleCoeff U l ((j : ℤ) + 1) = cycleCoeff U l j := by
  have hl : l ≠ 0 := by omega
  simp only [periodicCycleCoeff_def, hl, ↓reduceIte]
  congr 1
  have hmod : (((j : ℤ) + 1) - 1) % (l : ℤ) = (j : ℤ) := by
    rw [add_sub_cancel_right]
    exact Int.emod_eq_of_lt (by omega) (by omega)
  rw [hmod, Int.toNat_natCast]

/-- Agreement of `periodicCycleCoeff U l r` with `cycleCoeff U l (r - 1)` for `1 ≤ r ≤ l`. -/
theorem periodicCycleCoeff_of_Icc (U : ℤ → ℝ) {l r : ℕ} (hr1 : 1 ≤ r) (hrl : r ≤ l) :
    periodicCycleCoeff U l (r : ℤ) = cycleCoeff U l (r - 1) := by
  have hlt : r - 1 < l := by omega
  have hcast : (r : ℤ) = ((r - 1 : ℕ) : ℤ) + 1 := by omega
  rw [hcast, periodicCycleCoeff_of_lt U hlt]

/-- Sum of `periodicCycleCoeff U l` over `1 ≤ r ≤ l` equals the range sum of `cycleCoeff U l`. -/
theorem sum_Icc_periodicCycleCoeff_eq_sum_range (U : ℤ → ℝ) (l : ℕ) :
    ∑ r ∈ Finset.Icc (1 : ℤ) (l : ℤ), periodicCycleCoeff U l r =
      ∑ j ∈ Finset.range l, cycleCoeff U l j := by
  refine Finset.sum_bij (fun r _ ↦ (r - 1).toNat) (fun r hr ↦ ?_)
    (fun r₁ hr₁ r₂ hr₂ h ↦ ?_) (fun j hj ↦ ?_) (fun r hr ↦ ?_)
  · rw [Finset.mem_Icc] at hr; rw [Finset.mem_range]; omega
  · rw [Finset.mem_Icc] at hr₁ hr₂; omega
  · rw [Finset.mem_range] at hj
    exact ⟨(j : ℤ) + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by simp⟩
  · rw [Finset.mem_Icc] at hr
    have hr_pos : 1 ≤ r.toNat := by omega
    have hr_le : r.toNat ≤ l := by omega
    have hr_eq : (r.toNat : ℤ) = r := Int.toNat_of_nonneg (by omega)
    rw [← hr_eq, periodicCycleCoeff_of_Icc U hr_pos hr_le]
    congr 1
    omega

/-! ### Summability and Telescoping Sums -/

/-- Absolute summability of the series defining `cycleCoeff U l j` whenever the forward
differences of `U` on $\mathbb{N}_1$ are absolutely summable and `0 < l`. -/
theorem summable_abs_cycleCoeff_term {U : ℤ → ℝ}
    (hU : Summable (fun m : ℕ ↦ |U ((m : ℤ) + 2) - U ((m : ℤ) + 1)|)) {l : ℕ} (hl : 0 < l)
    (j : ℕ) :
    Summable (fun k : ℕ ↦ |U ((l : ℤ) * (k : ℤ) + (j : ℤ)) -
      U ((l : ℤ) * (k : ℤ) + (j : ℤ) + 1)|) := by
  by_cases hj : j = 0
  · subst hj
    rw [← summable_nat_add_iff 1]
    have hinj : Function.Injective (fun k : ℕ ↦ l * (k + 1) - 1) := by
      intro a b hab
      dsimp only at hab
      have h1 : 1 ≤ l * (a + 1) := by nlinarith
      have h2 : 1 ≤ l * (b + 1) := by nlinarith
      have heq : l * (a + 1) = l * (b + 1) := by omega
      exact Nat.succ_inj.mp (mul_left_cancel₀ hl.ne' heq)
    have hcomp := hU.comp_injective hinj
    refine hcomp.congr fun k ↦ ?_
    dsimp only [Function.comp_def]
    have h1 : 1 ≤ l * (k + 1) := by nlinarith
    have hm1 : ((l * (k + 1) - 1 : ℕ) : ℤ) + 1 = (l : ℤ) * ((k + 1 : ℕ) : ℤ) := by omega
    have hm2 : ((l * (k + 1) - 1 : ℕ) : ℤ) + 2 = (l : ℤ) * ((k + 1 : ℕ) : ℤ) + 1 := by omega
    rw [hm1, hm2, Nat.cast_zero, add_zero, abs_sub_comm]
  · have hinj : Function.Injective (fun k : ℕ ↦ l * k + j - 1) := by
      intro a b hab
      dsimp only at hab
      have h1 : 1 ≤ l * a + j := by omega
      have h2 : 1 ≤ l * b + j := by omega
      have heq : l * a + j = l * b + j := by omega
      exact mul_left_cancel₀ hl.ne' (add_right_cancel heq)
    have hcomp := hU.comp_injective hinj
    refine hcomp.congr fun k ↦ ?_
    dsimp only [Function.comp_def]
    have h1 : 1 ≤ l * k + j := by omega
    have hm1 : ((l * k + j - 1 : ℕ) : ℤ) + 1 = (l : ℤ) * (k : ℤ) + (j : ℤ) := by omega
    have hm2 : ((l * k + j - 1 : ℕ) : ℤ) + 2 = (l : ℤ) * (k : ℤ) + (j : ℤ) + 1 := by omega
    rw [hm1, hm2, abs_sub_comm]

/-- Summability of the series defining `cycleCoeff U l j` for `0 < l`. -/
theorem summable_cycleCoeff {U : ℤ → ℝ}
    (hU : Summable (fun m : ℕ ↦ |U ((m : ℤ) + 2) - U ((m : ℤ) + 1)|)) {l : ℕ} (hl : 0 < l)
    (j : ℕ) :
    Summable (fun k : ℕ ↦
      U ((l : ℤ) * (k : ℤ) + (j : ℤ)) - U ((l : ℤ) * (k : ℤ) + (j : ℤ) + 1)) :=
  (summable_abs_cycleCoeff_term hU hl j).of_norm

/-- `HasSum` characterization of `cycleCoeff U l j` for `0 < l`. -/
theorem hasSum_cycleCoeff {U : ℤ → ℝ}
    (hU : Summable (fun m : ℕ ↦ |U ((m : ℤ) + 2) - U ((m : ℤ) + 1)|)) {l : ℕ} (hl : 0 < l)
    (j : ℕ) :
    HasSum (fun k : ℕ ↦
      U ((l : ℤ) * (k : ℤ) + (j : ℤ)) - U ((l : ℤ) * (k : ℤ) + (j : ℤ) + 1))
      (cycleCoeff U l j) :=
  (summable_cycleCoeff hU hl j).hasSum

/-- Summability of `cycleCoeff U l j` for every kernel `U ∈ \mathbb{D}^0(\mathbb{N}_1)`. -/
theorem summable_cycleCoeff_of_isDivergentDiffSpace {U : ℤ → ℝ}
    (hU : isDivergentDiffSpace 0 U) {l : ℕ} (hl : 0 < l) (j : ℕ) :
    Summable (fun k : ℕ ↦
      U ((l : ℤ) * (k : ℤ) + (j : ℤ)) - U ((l : ℤ) * (k : ℤ) + (j : ℤ) + 1)) := by
  have hdiff := summable_abs_fwdDiff_of_isDivergentDiffSpace hU
  have hcongr : Summable (fun m : ℕ ↦ |U ((m : ℤ) + 2) - U ((m : ℤ) + 1)|) :=
    hdiff.congr fun m ↦ by
      change |U (((m : ℤ) + 1) + 1) - U ((m : ℤ) + 1)| = _
      rw [add_assoc]
      norm_num
  exact summable_cycleCoeff hcongr hl j

/-- Absolute summability of the shifted unit-step forward differences `|U (m + 2) - U (m + 1)|`
for every kernel `U ∈ \mathbb{D}^0(\mathbb{N}_1)`. -/
theorem abs_fwdDiff_summable_of_isDivergentDiffSpace {U : ℤ → ℝ}
    (hU : isDivergentDiffSpace 0 U) :
    Summable (fun m : ℕ ↦ |U ((m : ℤ) + 2) - U ((m : ℤ) + 1)|) :=
  (summable_abs_fwdDiff_of_isDivergentDiffSpace hU).congr fun m ↦ by
    change |U (((m : ℤ) + 1) + 1) - U ((m : ℤ) + 1)| = _
    rw [add_assoc]
    norm_num

/-- **Exact telescoping sum of cycle coefficients** (repaired ): if `0 < l`,
`U` has absolutely summable differences on $\mathbb{N}_1$, `U 0 = 0`, and `U n → L` as
`n → ∞`, then $\sum_{j=0}^{l-1} S_{j+1, l} = -L$. -/
theorem sum_cycleCoeff_eq_neg_limit {U : ℤ → ℝ}
    (hU : Summable (fun m : ℕ ↦ |U ((m : ℤ) + 2) - U ((m : ℤ) + 1)|)) {l : ℕ} (hl : 0 < l)
    (hU0 : U 0 = 0) {L : ℝ} (hL : Tendsto (fun n : ℕ ↦ U (n : ℤ)) atTop (𝓝 L)) :
    ∑ j ∈ Finset.range l, cycleCoeff U l j = -L := by
  have hsum : HasSum (fun k : ℕ ↦ ∑ j ∈ Finset.range l,
      (U ((l : ℤ) * (k : ℤ) + (j : ℤ)) - U ((l : ℤ) * (k : ℤ) + (j : ℤ) + 1)))
      (∑ j ∈ Finset.range l, cycleCoeff U l j) :=
    hasSum_sum fun j _ ↦ hasSum_cycleCoeff hU hl j
  have htend_sum := hsum.tendsto_sum_nat
  have hpartial : ∀ N : ℕ, (∑ k ∈ Finset.range N, ∑ j ∈ Finset.range l,
      (U ((l : ℤ) * (k : ℤ) + (j : ℤ)) - U ((l : ℤ) * (k : ℤ) + (j : ℤ) + 1))) =
      -U ((l * N : ℕ) : ℤ) := by
    intro N
    have hinner : ∀ k : ℕ, ∑ j ∈ Finset.range l,
        (U ((l : ℤ) * (k : ℤ) + (j : ℤ)) - U ((l : ℤ) * (k : ℤ) + (j : ℤ) + 1)) =
        U ((l * k : ℕ) : ℤ) - U ((l * (k + 1) : ℕ) : ℤ) := by
      intro k
      have htel := Finset.sum_range_sub' (fun j ↦ U ((l : ℤ) * (k : ℤ) + (j : ℤ))) l
      have hcongr : ∑ j ∈ Finset.range l,
          (U ((l : ℤ) * (k : ℤ) + (j : ℤ)) - U ((l : ℤ) * (k : ℤ) + (j : ℤ) + 1)) =
          ∑ j ∈ Finset.range l,
            (U ((l : ℤ) * (k : ℤ) + (j : ℤ)) - U ((l : ℤ) * (k : ℤ) + ((j + 1 : ℕ) : ℤ))) :=
        Finset.sum_congr rfl fun j _ ↦ by push_cast; ring_nf
      rw [hcongr, htel, Nat.cast_zero, add_zero]
      have hU1 : (l : ℤ) * (k : ℤ) = ((l * k : ℕ) : ℤ) := by push_cast; ring
      have hU2 : (l : ℤ) * (k : ℤ) + (l : ℤ) = ((l * (k + 1) : ℕ) : ℤ) := by push_cast; ring
      rw [hU2, hU1]
    simp_rw [hinner]
    rw [Finset.sum_range_sub' (fun k ↦ U ((l * k : ℕ) : ℤ)) N, mul_zero, Nat.cast_zero, hU0,
      zero_sub]
  have htend_neg : Tendsto (fun N : ℕ ↦ -U ((l * N : ℕ) : ℤ)) atTop (𝓝 (-L)) := by
    have hmul_tend : Tendsto (fun N : ℕ ↦ l * N) atTop atTop :=
      tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun n hn ↦ le_trans hn (Nat.le_mul_of_pos_left n hl)⟩
    exact (hL.comp hmul_tend).neg
  simp_rw [hpartial] at htend_sum
  exact tendsto_nhds_unique htend_sum htend_neg

/-- Exact telescoping sum of `periodicCycleCoeff` over $1 \le r \le l$. -/
theorem sum_periodicCycleCoeff_eq_neg_limit {U : ℤ → ℝ}
    (hU : Summable (fun m : ℕ ↦ |U ((m : ℤ) + 2) - U ((m : ℤ) + 1)|)) {l : ℕ} (hl : 0 < l)
    (hU0 : U 0 = 0) {L : ℝ} (hL : Tendsto (fun n : ℕ ↦ U (n : ℤ)) atTop (𝓝 L)) :
    ∑ r ∈ Finset.Icc (1 : ℤ) (l : ℤ), periodicCycleCoeff U l r = -L := by
  rw [sum_Icc_periodicCycleCoeff_eq_sum_range]
  exact sum_cycleCoeff_eq_neg_limit hU hl hU0 hL

/-- **Repaired cycle-coefficient sum identity**: when `0 < l`, `U` has
absolutely summable differences on $\mathbb{N}_1$, `U 0 = 0`, and $U(n) \to 0$ as
$n \to \infty$, we have $\sum_{j=0}^{l-1} S_{j+1, l} = 0$. -/
theorem sum_cycleCoeff_eq_zero_of_tendsto_zero {U : ℤ → ℝ}
    (hU : Summable (fun m : ℕ ↦ |U ((m : ℤ) + 2) - U ((m : ℤ) + 1)|)) {l : ℕ} (hl : 0 < l)
    (hU0 : U 0 = 0) (hlim : Tendsto (fun n : ℕ ↦ U (n : ℤ)) atTop (𝓝 0)) :
    ∑ j ∈ Finset.range l, cycleCoeff U l j = 0 := by
  simpa using sum_cycleCoeff_eq_neg_limit hU hl hU0 hlim

/-- Repaired  for `periodicCycleCoeff` and kernels in $\mathbb{D}^0(\mathbb{N}_1)$
vanishing at infinity. -/
theorem sum_periodicCycleCoeff_eq_zero_of_tendsto_zero {U : ℤ → ℝ}
    (hU : isDivergentDiffSpace 0 U) {l : ℕ} (hl : 0 < l) (hU0 : U 0 = 0)
    (hlim : Tendsto (fun n : ℕ ↦ U (n : ℤ)) atTop (𝓝 0)) :
    ∑ r ∈ Finset.Icc (1 : ℤ) (l : ℤ), periodicCycleCoeff U l r = 0 := by
  simpa using sum_periodicCycleCoeff_eq_neg_limit
    (abs_fwdDiff_summable_of_isDivergentDiffSpace hU) hl hU0 hlim

/-- **Period-doubling splitting of cycle coefficients**:
$S_{j+1, l} = S_{j+1, 2l} + S_{j+1+l, 2l}$. -/
theorem cycleCoeff_double_add {U : ℤ → ℝ}
    (hU : Summable (fun m : ℕ ↦ |U ((m : ℤ) + 2) - U ((m : ℤ) + 1)|)) {l : ℕ} (hl : 0 < l)
    (j : ℕ) :
    cycleCoeff U l j = cycleCoeff U (2 * l) j + cycleCoeff U (2 * l) (j + l) := by
  have hs : Summable (fun m : ℕ ↦
      U ((l : ℤ) * (m : ℤ) + (j : ℤ)) - U ((l : ℤ) * (m : ℤ) + (j : ℤ) + 1)) :=
    summable_cycleCoeff hU hl j
  have hs_even : Summable (fun k : ℕ ↦
      U ((l : ℤ) * ((2 * k : ℕ) : ℤ) + (j : ℤ)) -
        U ((l : ℤ) * ((2 * k : ℕ) : ℤ) + (j : ℤ) + 1)) :=
    hs.comp_injective (mul_right_injective₀ (two_ne_zero' ℕ))
  have hs_odd : Summable (fun k : ℕ ↦
      U ((l : ℤ) * ((2 * k + 1 : ℕ) : ℤ) + (j : ℤ)) -
        U ((l : ℤ) * ((2 * k + 1 : ℕ) : ℤ) + (j : ℤ) + 1)) :=
    hs.comp_injective ((add_left_injective 1).comp (mul_right_injective₀ (two_ne_zero' ℕ)))
  rw [cycleCoeff_def, ← tsum_even_add_odd hs_even hs_odd, cycleCoeff_def, cycleCoeff_def]
  congr 1
  · refine tsum_congr fun k ↦ ?_
    push_cast
    ring_nf
  · refine tsum_congr fun k ↦ ?_
    push_cast
    ring_nf

/-- Period-doubling splitting for `periodicCycleCoeff`. -/
theorem periodicCycleCoeff_double_add {U : ℤ → ℝ}
    (hU : Summable (fun m : ℕ ↦ |U ((m : ℤ) + 2) - U ((m : ℤ) + 1)|)) {l : ℕ} (hl : 0 < l)
    (k : ℤ) :
    periodicCycleCoeff U l k =
      periodicCycleCoeff U (2 * l) k + periodicCycleCoeff U (2 * l) (k + (l : ℤ)) := by
  have hl_pos : (0 : ℤ) < (l : ℤ) := Int.natCast_pos.mpr hl
  have h2l_ne : 2 * l ≠ 0 := by omega
  have hl_ne : l ≠ 0 := hl.ne'
  set r : ℤ := (k - 1) % (l : ℤ)
  have hr0 : 0 ≤ r := Int.emod_nonneg (k - 1) hl_pos.ne'
  have hrl : r < (l : ℤ) := Int.emod_lt_of_pos (k - 1) hl_pos
  obtain ⟨j, hj_eq⟩ := Int.eq_ofNat_of_zero_le hr0
  have hj_lt : j < l := by omega
  have hdiv : ∃ q : ℤ, k - 1 = (l : ℤ) * q + (j : ℤ) := by
    refine ⟨(k - 1) / (l : ℤ), ?_⟩
    have h := Int.mul_ediv_add_emod (k - 1) (l : ℤ)
    change (l : ℤ) * ((k - 1) / (l : ℤ)) + r = k - 1 at h
    rw [hj_eq] at h
    exact h.symm
  obtain ⟨q, hq⟩ := hdiv
  have hper_l : periodicCycleCoeff U l k = cycleCoeff U l j := by
    simp only [periodicCycleCoeff_def, hl_ne, ↓reduceIte]
    change cycleCoeff U l r.toNat = cycleCoeff U l j
    rw [hj_eq, Int.toNat_natCast]
  rcases Int.even_or_odd q with ⟨t, rfl⟩ | ⟨t, rfl⟩
  · have hk1 : ((k - 1) % ((2 * l : ℕ) : ℤ)) = (j : ℤ) := by
      have heq : k - 1 = (j : ℤ) + ((2 * l : ℕ) : ℤ) * t := by
        rw [hq]
        push_cast
        ring
      rw [heq, Int.add_mul_emod_self_left]
      exact Int.emod_eq_of_lt (by omega) (by push_cast; omega)
    have hk2 : ((k + (l : ℤ) - 1) % ((2 * l : ℕ) : ℤ)) = ((j + l : ℕ) : ℤ) := by
      have heq : k + (l : ℤ) - 1 = ((j + l : ℕ) : ℤ) + ((2 * l : ℕ) : ℤ) * t := by
        have : k + (l : ℤ) - 1 = (k - 1) + (l : ℤ) := by ring
        rw [this, hq]
        push_cast
        ring
      rw [heq, Int.add_mul_emod_self_left]
      exact Int.emod_eq_of_lt (by omega) (by push_cast; omega)
    rw [hper_l]
    simp only [periodicCycleCoeff_def, h2l_ne, ↓reduceIte]
    rw [hk1, hk2, Int.toNat_natCast, Int.toNat_natCast]
    exact cycleCoeff_double_add hU hl j
  · have hk1 : ((k - 1) % ((2 * l : ℕ) : ℤ)) = ((j + l : ℕ) : ℤ) := by
      have heq : k - 1 = ((j + l : ℕ) : ℤ) + ((2 * l : ℕ) : ℤ) * t := by
        rw [hq]
        push_cast
        ring
      rw [heq, Int.add_mul_emod_self_left]
      exact Int.emod_eq_of_lt (by omega) (by push_cast; omega)
    have hk2 : ((k + (l : ℤ) - 1) % ((2 * l : ℕ) : ℤ)) = (j : ℤ) := by
      have heq : k + (l : ℤ) - 1 = (j : ℤ) + ((2 * l : ℕ) : ℤ) * (t + 1) := by
        have : k + (l : ℤ) - 1 = (k - 1) + (l : ℤ) := by ring
        rw [this, hq]
        push_cast
        ring
      rw [heq, Int.add_mul_emod_self_left]
      exact Int.emod_eq_of_lt (by omega) (by push_cast; omega)
    rw [hper_l]
    simp only [periodicCycleCoeff_def, h2l_ne, ↓reduceIte]
    rw [hk1, hk2, Int.toNat_natCast, Int.toNat_natCast, add_comm]
    exact cycleCoeff_double_add hU hl j

/-! ### Asymptotic Period-l Points -/

/-- Predicate asserting that `x : ℕ → ℝ` solves the asymptotic period-`l` system for the
generalized fractional map
with time step `h`, order `α`, nonlinear defect `G`, and kernel `U`. -/
def IsAsymptoticPeriodPoint (h α : ℝ) (G : ℝ → ℝ) (U : ℤ → ℝ) (l : ℕ) (x : ℕ → ℝ) : Prop :=
  IsCycleEqs (periodicCycleCoeff U l) (fun j ↦ scaledGenerator h α G (x j)) x l ∧
    ∑ j ∈ Finset.Icc 1 l, scaledGenerator h α G (x j) = 0

/-- Unfolding characterization of `IsAsymptoticPeriodPoint`. -/
@[simp, grind =]
theorem isAsymptoticPeriodPoint_iff (h α : ℝ) (G : ℝ → ℝ) (U : ℤ → ℝ) (l : ℕ) (x : ℕ → ℝ) :
    IsAsymptoticPeriodPoint h α G U l x ↔
      IsCycleEqs (periodicCycleCoeff U l) (fun j ↦ scaledGenerator h α G (x j)) x l ∧
        ∑ j ∈ Finset.Icc 1 l, scaledGenerator h α G (x j) = 0 := by
  exact Iff.rfl

private lemma sum_Icc_int_periodic_gen {S : ℤ → ℝ} {l : ℕ}
    (hper : ∀ k : ℤ, S (k + l) = S k) (hl : 0 < l) (a : ℤ) :
    ∑ q ∈ Finset.Ico a (a + (l : ℤ)), S q = ∑ r ∈ Finset.Icc (1 : ℤ) (l : ℤ), S r := by
  have hstep : ∀ b : ℤ,
      ∑ q ∈ Finset.Ico (b + 1) ((b + 1) + (l : ℤ)), S q =
        ∑ q ∈ Finset.Ico b (b + (l : ℤ)), S q := fun b ↦ by
    have hL : Finset.Ico (b + 1) ((b + 1) + (l : ℤ)) =
        Finset.Ico (b + 1) (b + (l : ℤ)) ∪ {b + (l : ℤ)} := by
      ext q; simp only [Finset.mem_union, Finset.mem_Ico, Finset.mem_singleton]; omega
    have hR : Finset.Ico b (b + (l : ℤ)) = {b} ∪ Finset.Ico (b + 1) (b + (l : ℤ)) := by
      ext q; simp only [Finset.mem_union, Finset.mem_Ico, Finset.mem_singleton]; omega
    rw [hL, Finset.sum_union (by simp [Finset.mem_Ico]), Finset.sum_singleton, hper b,
      hR, Finset.sum_union (by simp [Finset.mem_Ico]), Finset.sum_singleton, add_comm]
  have hshift : ∀ z : ℤ,
      ∑ q ∈ Finset.Ico (1 + z) ((1 + z) + (l : ℤ)), S q =
        ∑ q ∈ Finset.Ico 1 (1 + (l : ℤ)), S q := fun z ↦ by
    induction z using Int.induction_on with
    | zero => simp
    | succ n ih =>
      rw [show (1 : ℤ) + ((n : ℤ) + 1) = (1 + (n : ℤ)) + 1 by ring, hstep, ih]
    | pred n ih =>
      have hs := hstep (1 - (n : ℤ) - 1)
      rw [show (1 - (n : ℤ) - 1) + 1 = 1 + (-(n : ℤ)) by ring, ih] at hs
      simpa [show (1 : ℤ) + (-((n : ℤ)) - 1) = 1 - (n : ℤ) - 1 by ring] using hs.symm
  have ha := hshift (a - 1)
  simp only [add_sub_cancel] at ha
  rw [ha]
  congr 1; ext q; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega

/-- Reindexing of the right-hand side of `IsCycleEqs` into a single `Finset.Icc 1 l`
convolution sum using `l`-periodicity of `S`. -/
theorem sum_cycleEqs_eq_sum_Icc {S : ℤ → ℝ} {l : ℕ}
    (hper : ∀ k : ℤ, S (k + (l : ℤ)) = S k) (g : ℕ → ℝ) {m : ℕ} (hm1 : 1 ≤ m) (hml : m < l) :
    S 1 * g m + ∑ j ∈ Finset.Ico 1 m, S ((j : ℤ) + 1) * g (m - j) +
        ∑ j ∈ Finset.Ico m l, S ((j : ℤ) + 1) * g (m + l - j) =
      ∑ r ∈ Finset.Icc 1 l, g r * S ((m : ℤ) - (r : ℤ) + 1) := by
  have hSsub : ∀ k : ℤ, S (k - (l : ℤ)) = S k := fun k ↦ by
    have h := hper (k - (l : ℤ))
    simpa [sub_add_cancel] using h.symm
  have hre1 : ∑ j ∈ Finset.Ico 1 m, S ((j : ℤ) + 1) * g (m - j) =
      ∑ r ∈ Finset.Ico 1 m, g r * S ((m : ℤ) - (r : ℤ) + 1) := by
    refine Finset.sum_bij (fun j _ ↦ m - j) (fun j hj ↦ ?_)
      (fun j₁ hj₁ j₂ hj₂ h ↦ ?_) (fun r hr ↦ ?_) (fun j hj ↦ ?_)
    · rw [Finset.mem_Ico] at hj ⊢; omega
    · rw [Finset.mem_Ico] at hj₁ hj₂; omega
    · rw [Finset.mem_Ico] at hr
      exact ⟨m - r, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
    · rw [Finset.mem_Ico] at hj
      rw [mul_comm]
      congr 1
      have hmj : ((m - j : ℕ) : ℤ) = (m : ℤ) - (j : ℤ) := Nat.cast_sub (by omega)
      have hm_eq : (m : ℤ) - ((m - j : ℕ) : ℤ) + 1 = (j : ℤ) + 1 := by omega
      rw [hm_eq]
  have hre2 : ∑ j ∈ Finset.Ico m l, S ((j : ℤ) + 1) * g (m + l - j) =
      ∑ r ∈ Finset.Ico (m + 1) (l + 1), g r * S ((m : ℤ) - (r : ℤ) + 1) := by
    refine Finset.sum_bij (fun j _ ↦ m + l - j) (fun j hj ↦ ?_)
      (fun j₁ hj₁ j₂ hj₂ h ↦ ?_) (fun r hr ↦ ?_) (fun j hj ↦ ?_)
    · rw [Finset.mem_Ico] at hj ⊢; omega
    · rw [Finset.mem_Ico] at hj₁ hj₂; omega
    · rw [Finset.mem_Ico] at hr
      exact ⟨m + l - r, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
    · rw [Finset.mem_Ico] at hj
      rw [mul_comm]
      congr 1
      have hr_eq : (m : ℤ) - ((m + l - j : ℕ) : ℤ) + 1 = ((j : ℤ) + 1) - (l : ℤ) := by
        rw [Nat.cast_sub (by omega : j ≤ m + l)]
        push_cast
        ring
      rw [hr_eq, hSsub]
  have hsingle : S 1 * g m =
      ∑ r ∈ ({m} : Finset ℕ), g r * S ((m : ℤ) - (r : ℤ) + 1) := by
    simp [mul_comm]
  have hsplit : Finset.Icc 1 l = Finset.Ico 1 m ∪ {m} ∪ Finset.Ico (m + 1) (l + 1) := by
    ext r
    simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_Ico, Finset.mem_singleton]
    omega
  rw [hsingle, hre1, hre2, add_assoc]
  have hd1 : Disjoint (Finset.Ico 1 m) {m} := by simp [Finset.mem_Ico]
  have hd2 : Disjoint (Finset.Ico 1 m ∪ {m}) (Finset.Ico (m + 1) (l + 1)) := by
    rw [Finset.disjoint_left]
    intro r hr1 hr2
    simp only [Finset.mem_union, Finset.mem_Ico, Finset.mem_singleton] at hr1 hr2
    omega
  rw [hsplit, Finset.sum_union hd2, Finset.sum_union hd1]
  ring

/-- Period doubling preserves `IsAsymptoticPeriodPoint`: if `x` is an asymptotic period-`l`
point (`1 ≤ l`) and the kernel `U` has `U 0 = 0`, `U n → 0`, and summable differences on
$\mathbb{N}_1$, then the `l`-periodic extension `j ↦ x ((j - 1) % l + 1)` is an asymptotic
period-`2 * l` point. -/
theorem isAsymptoticPeriodPoint_double {h α : ℝ} {G : ℝ → ℝ} {U : ℤ → ℝ} {l : ℕ}
    (hl : 1 ≤ l) (hU : Summable (fun m : ℕ ↦ |U ((m : ℤ) + 2) - U ((m : ℤ) + 1)|))
    (hU0 : U 0 = 0) (hlim : Tendsto (fun n : ℕ ↦ U (n : ℤ)) atTop (𝓝 0))
    {x : ℕ → ℝ} (hx : IsAsymptoticPeriodPoint h α G U l x) :
    IsAsymptoticPeriodPoint h α G U (2 * l) (fun j ↦ x ((j - 1) % l + 1)) := by
  let x₂ : ℕ → ℝ := fun j ↦ x ((j - 1) % l + 1)
  let g : ℕ → ℝ := fun j ↦ scaledGenerator h α G (x j)
  let g₂ : ℕ → ℝ := fun j ↦ scaledGenerator h α G (x₂ j)
  let S₁ : ℤ → ℝ := periodicCycleCoeff U l
  let S₂ : ℤ → ℝ := periodicCycleCoeff U (2 * l)
  have hx₂_low : ∀ j : ℕ, 1 ≤ j → j ≤ l → x₂ j = x j := fun j hj1 hjl ↦ by
    dsimp only [x₂]
    rw [Nat.mod_eq_of_lt (by omega)]
    congr 1; omega
  have hx₂_high : ∀ j : ℕ, 1 ≤ j → j ≤ l → x₂ (j + l) = x j := fun j hj1 hjl ↦ by
    dsimp only [x₂]
    rw [show j + l - 1 = (j - 1) + l by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    congr 1; omega
  have hg₂_low : ∀ j : ℕ, 1 ≤ j → j ≤ l → g₂ j = g j := fun j hj1 hjl ↦ by
    dsimp only [g₂, g]; rw [hx₂_low j hj1 hjl]
  have hg₂_high : ∀ j : ℕ, 1 ≤ j → j ≤ l → g₂ (j + l) = g j := fun j hj1 hjl ↦ by
    dsimp only [g₂, g]; rw [hx₂_high j hj1 hjl]
  have hx_cyc : IsCycleEqs S₁ g x l := hx.1
  have hx_sum : ∑ j ∈ Finset.Icc 1 l, g j = 0 := hx.2
  have hS₁_sum : ∑ r ∈ Finset.Icc (1 : ℤ) (l : ℤ), S₁ r = 0 := by
    simpa [S₁] using sum_periodicCycleCoeff_eq_neg_limit hU hl hU0 hlim
  have hfold₁ : ∀ m : ℕ, 1 ≤ m → m < l →
      S₁ 1 * g m + ∑ j ∈ Finset.Ico 1 m, S₁ ((j : ℤ) + 1) * g (m - j) +
        ∑ j ∈ Finset.Ico m l, S₁ ((j : ℤ) + 1) * g (m + l - j) =
      ∑ r ∈ Finset.Icc 1 l, g r * S₁ ((m : ℤ) - (r : ℤ) + 1) :=
    fun m hm1 hml ↦ sum_cycleEqs_eq_sum_Icc (periodicCycleCoeff_add U l) g hm1 hml
  have hcollapse : ∀ m : ℕ, 1 ≤ m → m < 2 * l →
      S₂ 1 * g₂ m + ∑ j ∈ Finset.Ico 1 m, S₂ ((j : ℤ) + 1) * g₂ (m - j) +
        ∑ j ∈ Finset.Ico m (2 * l), S₂ ((j : ℤ) + 1) * g₂ (m + 2 * l - j) =
      ∑ r ∈ Finset.Icc 1 l, g r * S₁ ((m : ℤ) - (r : ℤ) + 1) := by
    intro m hm1 hm2l
    rw [sum_cycleEqs_eq_sum_Icc (periodicCycleCoeff_add U (2 * l)) g₂ hm1 hm2l]
    have hpart : Finset.Icc 1 (2 * l) = Finset.Icc 1 l ∪ Finset.Icc (l + 1) (2 * l) := by
      ext r; simp only [Finset.mem_union, Finset.mem_Icc]; omega
    rw [hpart, Finset.sum_union (by
      rw [Finset.disjoint_left]; intro r h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega)]
    have hhi : ∑ r ∈ Finset.Icc (l + 1) (2 * l), g₂ r * S₂ ((m : ℤ) - (r : ℤ) + 1) =
        ∑ r ∈ Finset.Icc 1 l, g r * S₂ ((m : ℤ) - (r : ℤ) + 1 - (l : ℤ)) := by
      refine Finset.sum_bij (fun r _ ↦ r - l) (fun r hr ↦ ?_)
        (fun r₁ hr₁ r₂ hr₂ h ↦ ?_) (fun r hr ↦ ?_) (fun r hr ↦ ?_)
      · rw [Finset.mem_Icc] at hr ⊢; omega
      · rw [Finset.mem_Icc] at hr₁ hr₂; omega
      · rw [Finset.mem_Icc] at hr
        exact ⟨r + l, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · rw [Finset.mem_Icc] at hr
        have hreq : r = (r - l) + l := by omega
        have hgr : g₂ r = g (r - l) := by
          conv_lhs => rw [hreq]
          exact hg₂_high (r - l) (by omega) (by omega)
        rw [hgr]
        congr 1
        have hcast : (r : ℤ) = ((r - l : ℕ) : ℤ) + (l : ℤ) := by omega
        rw [hcast]
        ring_nf
    have hlo : ∑ r ∈ Finset.Icc 1 l, g₂ r * S₂ ((m : ℤ) - (r : ℤ) + 1) =
        ∑ r ∈ Finset.Icc 1 l, g r * S₂ ((m : ℤ) - (r : ℤ) + 1) :=
      Finset.sum_congr rfl fun r hr ↦ by
        rw [Finset.mem_Icc] at hr; rw [hg₂_low r hr.1 hr.2]
    rw [hlo, hhi, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [← mul_add]
    congr 1
    have hper_dbl := periodicCycleCoeff_double_add hU hl ((m : ℤ) - (r : ℤ) + 1 - (l : ℤ))
    have hadd_eq : ((m : ℤ) - (r : ℤ) + 1 - (l : ℤ)) + (l : ℤ) = (m : ℤ) - (r : ℤ) + 1 := by
      ring
    rw [hadd_eq] at hper_dbl
    have hper1 : S₁ ((m : ℤ) - (r : ℤ) + 1 - (l : ℤ)) = S₁ ((m : ℤ) - (r : ℤ) + 1) :=
      periodicCycleCoeff_sub U l ((m : ℤ) - (r : ℤ) + 1)
    rw [← hper1]
    exact (hper_dbl.trans (add_comm _ _)).symm
  constructor
  · rw [isCycleEqs_iff]
    intro m hm1 hm2l
    change x₂ (m + 1) - x₂ m = _
    rw [hcollapse m hm1 hm2l]
    rcases lt_trichotomy m l with hlt | hml_eq | hgt
    · rw [hx₂_low (m + 1) (by omega) (by omega), hx₂_low m hm1 hlt.le, ← hfold₁ m hm1 hlt]
      exact (isCycleEqs_iff _ _ _ _).mp hx_cyc m hm1 hlt
    · rw [hml_eq]
      have hleft : x₂ (l + 1) - x₂ l = x 1 - x l := by
        rw [show l + 1 = 1 + l by ring, hx₂_high 1 le_rfl hl, hx₂_low l hl le_rfl]
      have hdiff : x l - x 1 = ∑ m' ∈ Finset.Ico 1 l, (x (m' + 1) - x m') := by
        have hbij : ∑ m' ∈ Finset.Ico 1 l, (x (m' + 1) - x m') =
            ∑ r ∈ Finset.range (l - 1), (x (1 + (r + 1)) - x (1 + r)) := by
          refine Finset.sum_bij (fun m' _ ↦ m' - 1) (fun m' hm' ↦ ?_) (fun a ha b hb h ↦ ?_)
            (fun r hr ↦ ⟨1 + r, Finset.mem_Ico.mpr ⟨by omega, by
              rw [Finset.mem_range] at hr; omega⟩, by omega⟩) (fun m' hm' ↦ ?_)
          · rw [Finset.mem_Ico] at hm'; rw [Finset.mem_range]; omega
          · rw [Finset.mem_Ico] at ha hb; omega
          · rw [Finset.mem_Ico] at hm'
            have h1 : 1 + (m' - 1) = m' := by omega
            rw [← add_assoc, h1]
        rw [hbij, Finset.sum_range_sub (fun r ↦ x (1 + r)) (l - 1), add_zero,
          show 1 + (l - 1) = l by omega]
      have htot : ∑ m' ∈ Finset.Icc 1 l, ∑ r ∈ Finset.Icc 1 l, g r * S₁ ((m' : ℤ) - (r : ℤ) + 1) =
          0 := by
        rw [Finset.sum_comm]
        refine Finset.sum_eq_zero fun r _ ↦ ?_
        rw [← Finset.mul_sum]
        have hbij : ∑ m' ∈ Finset.Icc 1 l, S₁ ((m' : ℤ) - (r : ℤ) + 1) =
            ∑ q ∈ Finset.Ico (1 - (r : ℤ) + 1) ((1 - (r : ℤ) + 1) + (l : ℤ)), S₁ q := by
          refine Finset.sum_bij (fun m' _ ↦ (m' : ℤ) - (r : ℤ) + 1) (fun m' hm' ↦ ?_)
            (fun _ _ _ _ h ↦ by omega) (fun q hq ↦ ?_) (fun _ _ ↦ rfl)
          · rw [Finset.mem_Icc] at hm'; rw [Finset.mem_Ico]; omega
          · rw [Finset.mem_Ico] at hq
            exact ⟨(q + (r : ℤ) - 1).toNat, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
        rw [hbij, sum_Icc_int_periodic_gen (periodicCycleCoeff_add U l) hl, hS₁_sum, mul_zero]
      have hsplit_tot :
          ∑ m' ∈ Finset.Icc 1 l, ∑ r ∈ Finset.Icc 1 l, g r * S₁ ((m' : ℤ) - (r : ℤ) + 1) =
            (∑ m' ∈ Finset.Ico 1 l, ∑ r ∈ Finset.Icc 1 l, g r * S₁ ((m' : ℤ) - (r : ℤ) + 1)) +
              ∑ r ∈ Finset.Icc 1 l, g r * S₁ ((l : ℤ) - (r : ℤ) + 1) := by
        have hu : Finset.Icc 1 l = Finset.Ico 1 l ∪ {l} := by
          ext m'; simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_Ico, Finset.mem_singleton]
          omega
        rw [hu, Finset.sum_union (by simp [Finset.mem_Ico]), Finset.sum_singleton]
      have hpart_eq :
          ∑ m' ∈ Finset.Ico 1 l, ∑ r ∈ Finset.Icc 1 l, g r * S₁ ((m' : ℤ) - (r : ℤ) + 1) =
            x l - x 1 := by
        rw [hdiff]
        refine Finset.sum_congr rfl fun m' hm' ↦ ?_
        rw [Finset.mem_Ico] at hm'
        rw [← hfold₁ m' hm'.1 hm'.2]
        exact ((isCycleEqs_iff _ _ _ _).mp hx_cyc m' hm'.1 hm'.2).symm
      rw [hsplit_tot, hpart_eq] at htot
      rw [hleft]
      linarith
    · have hm_sub : 1 ≤ m - l := by omega
      have hm_lt : m - l < l := by omega
      have hm1_eq : m + 1 = ((m - l) + 1) + l := by omega
      have hm_eq : m = (m - l) + l := by omega
      have hx_m1 : x₂ (m + 1) = x (m - l + 1) := by
        rw [hm1_eq]
        exact hx₂_high (m - l + 1) (by omega) (by omega)
      have hx_m : x₂ m = x (m - l) := by
        conv_lhs => rw [hm_eq]
        exact hx₂_high (m - l) hm_sub hm_lt.le
      rw [hx_m1, hx_m]
      have hper_eq : ∑ r ∈ Finset.Icc 1 l, g r * S₁ ((m : ℤ) - (r : ℤ) + 1) =
          ∑ r ∈ Finset.Icc 1 l, g r * S₁ (((m - l : ℕ) : ℤ) - (r : ℤ) + 1) := by
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        congr 1
        have hcast : (m : ℤ) = ((m - l : ℕ) : ℤ) + (l : ℤ) := by omega
        dsimp only [S₁]
        rw [hcast, show ((m - l : ℕ) : ℤ) + (l : ℤ) - (r : ℤ) + 1 =
          (((m - l : ℕ) : ℤ) - (r : ℤ) + 1) + (l : ℤ) by ring, periodicCycleCoeff_add]
      rw [hper_eq, ← hfold₁ (m - l) hm_sub hm_lt]
      exact (isCycleEqs_iff _ _ _ _).mp hx_cyc (m - l) hm_sub hm_lt
  · change ∑ j ∈ Finset.Icc 1 (2 * l), g₂ j = 0
    have hpart : Finset.Icc 1 (2 * l) = Finset.Icc 1 l ∪ Finset.Icc (l + 1) (2 * l) := by
      ext j; simp only [Finset.mem_union, Finset.mem_Icc]; omega
    rw [hpart, Finset.sum_union (by
      rw [Finset.disjoint_left]; intro j h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega)]
    have h1 : ∑ j ∈ Finset.Icc 1 l, g₂ j = ∑ j ∈ Finset.Icc 1 l, g j :=
      Finset.sum_congr rfl fun j hj ↦ by rw [Finset.mem_Icc] at hj; exact hg₂_low j hj.1 hj.2
    have h2 : ∑ j ∈ Finset.Icc (l + 1) (2 * l), g₂ j = ∑ j ∈ Finset.Icc 1 l, g j := by
      refine Finset.sum_bij (fun j _ ↦ j - l) (fun j hj ↦ ?_)
        (fun j₁ hj₁ j₂ hj₂ h ↦ ?_) (fun j hj ↦ ?_) (fun j hj ↦ ?_)
      · rw [Finset.mem_Icc] at hj ⊢; omega
      · rw [Finset.mem_Icc] at hj₁ hj₂; omega
      · rw [Finset.mem_Icc] at hj
        exact ⟨j + l, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · rw [Finset.mem_Icc] at hj
        have hj_eq : j = (j - l) + l := by omega
        conv_lhs => rw [hj_eq]
        exact hg₂_high (j - l) (by omega) (by omega)
    rw [h1, h2, hx_sum, add_zero]

private lemma bound_of_tendsto_residue {l : ℕ} (hl : 0 < l) {x x_lim : ℕ → ℝ}
    (hx_lim : ∀ j ∈ Finset.Icc 1 l, Tendsto (fun k : ℕ ↦ x (l * k + j)) atTop (𝓝 (x_lim j))) :
    ∃ B : ℝ, ∀ n : ℕ, |x n| ≤ B := by
  have hcls : ∀ j ∈ Finset.Icc 1 l, ∃ B_j : ℝ, ∀ k : ℕ, |x (l * k + j)| ≤ B_j := by
    intro j hj
    have hlim := hx_lim j hj
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hlim) 1 zero_lt_one
    let S : Finset ℝ := insert (|x_lim j| + 1) ((Finset.range N).image fun k ↦ |x (l * k + j)|)
    refine ⟨S.max' (Finset.insert_nonempty _ _), fun k ↦ ?_⟩
    by_cases hk : k < N
    · exact Finset.le_max' S _ (Finset.mem_insert_of_mem
        (Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr hk, rfl⟩))
    · have hkN : N ≤ k := not_lt.mp hk
      have hdist : |x (l * k + j) - x_lim j| < 1 := by simpa [Real.dist_eq] using hN k hkN
      have hle : |x (l * k + j)| ≤ |x_lim j| + 1 := by
        have := abs_add_le (x (l * k + j) - x_lim j) (x_lim j)
        rw [sub_add_cancel] at this
        linarith
      exact hle.trans (Finset.le_max' S _ (Finset.mem_insert_self _ _))
  choose B_fun hB_fun using hcls
  let M_set : Finset ℝ := insert (|x 0|) ((Finset.Icc 1 l).attach.image fun j ↦ B_fun j.1 j.2)
  refine ⟨M_set.max' (Finset.insert_nonempty _ _), fun n ↦ ?_⟩
  rcases n with _ | n
  · exact Finset.le_max' M_set _ (Finset.mem_insert_self _ _)
  · let j : ℕ := n % l + 1
    let k : ℕ := n / l
    have hj_mem : j ∈ Finset.Icc 1 l := by
      have hj_le : j ≤ l := by
        have := Nat.mod_lt n hl
        dsimp only [j]
        omega
      rw [Finset.mem_Icc]
      exact ⟨by omega, hj_le⟩
    have hn_eq : n + 1 = l * k + j := by
      dsimp only [j, k]
      have h := Nat.div_add_mod n l
      omega
    rw [hn_eq]
    refine (hB_fun j hj_mem k).trans ?_
    exact Finset.le_max' M_set _ (Finset.mem_insert_of_mem
      (Finset.mem_image.mpr ⟨⟨j, hj_mem⟩, Finset.mem_attach _ _, rfl⟩))

private lemma trajectory_apply {h α : ℝ} {G : ℝ → ℝ} {U : ℤ → ℝ} {x : ℕ → ℝ}
    (hx : IsGeneralizedFractionalTrajectory h α G U x) (n : ℕ) :
    x n = x 0 - ∑ k ∈ Finset.range n, scaledGenerator h α G (x k) * U ((n : ℤ) - (k : ℤ)) := by
  have hx_eq := (isGeneralizedFractionalTrajectory_iff h α G U x).mp hx
  conv_lhs => rw [hx_eq]
  rw [generalizedFractionalOrbit_eq]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← hx_eq]

private lemma orbit_step_eq_sum_diff {h α : ℝ} {G : ℝ → ℝ} {U : ℤ → ℝ} {x : ℕ → ℝ}
    (hx : IsGeneralizedFractionalTrajectory h α G U x) (hU0 : U 0 = 0) (N : ℕ) :
    x (N + 1) - x N =
      ∑ s ∈ Finset.range (N + 1),
        scaledGenerator h α G (x (N - s)) * (U (s : ℤ) - U ((s : ℤ) + 1)) := by
  have hx1 : x (N + 1) = x 0 - ∑ k ∈ Finset.range (N + 1),
      scaledGenerator h α G (x k) * U ((N : ℤ) + 1 - (k : ℤ)) := by
    simpa [Nat.cast_add, Nat.cast_one] using trajectory_apply hx (N + 1)
  have hx0 := trajectory_apply hx N
  have hsum1 :
      ∑ k ∈ Finset.range (N + 1), scaledGenerator h α G (x k) * U ((N : ℤ) + 1 - (k : ℤ)) =
        (∑ k ∈ Finset.range N, scaledGenerator h α G (x k) * U ((N : ℤ) - (k : ℤ) + 1)) +
          scaledGenerator h α G (x N) * U 1 := by
    rw [Finset.sum_range_succ, add_sub_cancel_left]
    congr 1
    exact Finset.sum_congr rfl fun k _ ↦ by rw [show (N : ℤ) + 1 - (k : ℤ) = (N : ℤ) - (k : ℤ) + 1
      by ring]
  have hsum2 :
      ∑ k ∈ Finset.range (N + 1),
          scaledGenerator h α G (x k) * (U ((N : ℤ) - (k : ℤ)) - U ((N : ℤ) - (k : ℤ) + 1)) =
        (∑ k ∈ Finset.range N, scaledGenerator h α G (x k) * U ((N : ℤ) - (k : ℤ))) -
          (∑ k ∈ Finset.range N, scaledGenerator h α G (x k) * U ((N : ℤ) - (k : ℤ) + 1)) -
          scaledGenerator h α G (x N) * U 1 := by
    rw [Finset.sum_range_succ, sub_self, hU0, zero_sub, zero_add, mul_neg]
    have hsub_sum :
        ∑ k ∈ Finset.range N,
            scaledGenerator h α G (x k) * (U ((N : ℤ) - (k : ℤ)) - U ((N : ℤ) - (k : ℤ) + 1)) =
          ∑ k ∈ Finset.range N, scaledGenerator h α G (x k) * U ((N : ℤ) - (k : ℤ)) -
            ∑ k ∈ Finset.range N, scaledGenerator h α G (x k) * U ((N : ℤ) - (k : ℤ) + 1) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ mul_sub _ _ _
    rw [hsub_sum]
    ring
  have hsub : x (N + 1) - x N = ∑ k ∈ Finset.range (N + 1),
      scaledGenerator h α G (x k) * (U ((N : ℤ) - (k : ℤ)) - U ((N : ℤ) - (k : ℤ) + 1)) := by
    rw [hx1, hx0, hsum1, hsum2]; ring
  rw [hsub]
  refine Finset.sum_bij (fun k _ ↦ N - k) (fun k hk ↦ ?_) (fun k₁ hk₁ k₂ hk₂ h ↦ ?_)
    (fun s hs ↦ ⟨N - s, Finset.mem_range.mpr (by rw [Finset.mem_range] at hs; omega), by
      rw [Finset.mem_range] at hs; omega⟩) (fun k hk ↦ ?_)
  · rw [Finset.mem_range] at hk ⊢; omega
  · rw [Finset.mem_range] at hk₁ hk₂; omega
  · rw [Finset.mem_range] at hk
    rw [show N - (N - k) = k by omega, Nat.cast_sub (by omega)]

private lemma continuous_scaledGenerator {h α : ℝ} {G : ℝ → ℝ} (hG : Continuous G) :
    Continuous (scaledGenerator h α G) := by
  have heq : scaledGenerator h α G = fun y ↦ (h ^ α / Real.Gamma α) * G y := by
    ext y; rw [scaledGenerator_apply]; ring
  rw [heq]
  exact continuous_const.mul hG

private lemma orbit_cycleEqs_of_tendsto_residue {h α : ℝ} {G : ℝ → ℝ} {U : ℤ → ℝ} {l : ℕ}
    (hl : 0 < l) {x x_lim : ℕ → ℝ} (hx_traj : IsGeneralizedFractionalTrajectory h α G U x)
    (hU0 : U 0 = 0)
    (hU_abs : Summable (fun s : ℕ ↦ |U (s : ℤ) - U ((s : ℤ) + 1)|))
    (hG_cont : Continuous G)
    (hx_lim : ∀ j ∈ Finset.Icc 1 l, Tendsto (fun k : ℕ ↦ x (l * k + j)) atTop (𝓝 (x_lim j)))
    (M_g : ℝ) (hM_g : ∀ n : ℕ, |scaledGenerator h α G (x n)| ≤ M_g) :
    IsCycleEqs (periodicCycleCoeff U l) (fun j ↦ scaledGenerator h α G (x_lim j)) x_lim l := by
  let g : ℕ → ℝ := fun n ↦ scaledGenerator h α G (x n)
  let g_lim : ℕ → ℝ := fun n ↦ scaledGenerator h α G (x_lim n)
  have hg_cont : Continuous (scaledGenerator h α G) := continuous_scaledGenerator hG_cont
  have hU_abs_diff : Summable (fun m : ℕ ↦ |U ((m : ℤ) + 2) - U ((m : ℤ) + 1)|) := by
    refine (hU_abs.comp_injective (add_left_injective 1)).congr fun m ↦ ?_
    dsimp only [Function.comp_def]
    rw [show ((m + 1 : ℕ) : ℤ) = (m : ℤ) + 1 by push_cast; ring,
      show (m : ℤ) + 1 + 1 = (m : ℤ) + 2 by ring, abs_sub_comm]
  rw [isCycleEqs_iff]
  intro m hm1 hml
  let r_m : ℕ → ℕ := fun j ↦ if j = 0 then m else if j < m then m - j else m + l - j
  let f : ℕ → ℕ → ℝ := fun K s ↦
    if s ≤ l * K + m then g (l * K + m - s) * (U (s : ℤ) - U ((s : ℤ) + 1)) else 0
  let f_lim : ℕ → ℝ := fun s ↦ g_lim (r_m (s % l)) * (U (s : ℤ) - U ((s : ℤ) + 1))
  have hbound : ∀ K s : ℕ, ‖f K s‖ ≤ M_g * |U (s : ℤ) - U ((s : ℤ) + 1)| := by
    intro K s; dsimp only [f]; split_ifs
    · rw [Real.norm_eq_abs, abs_mul]; exact mul_le_mul_of_nonneg_right (hM_g _) (abs_nonneg _)
    · rw [norm_zero]; exact mul_nonneg ((abs_nonneg (g 0)).trans (hM_g 0)) (abs_nonneg _)
  have hpt : ∀ s : ℕ, Tendsto (fun K ↦ f K s) atTop (𝓝 (f_lim s)) := by
    intro s
    let k₀ : ℕ := s / l
    let j₀ : ℕ := s % l
    have hj₀ : j₀ < l := Nat.mod_lt s hl
    have hs_eq : s = l * k₀ + j₀ := (Nat.div_add_mod s l).symm
    let k' : ℕ := if j₀ = 0 ∨ j₀ < m then k₀ else k₀ + 1
    have hr_mem : r_m j₀ ∈ Finset.Icc 1 l := by
      rw [Finset.mem_Icc]; dsimp only [r_m]; split_ifs <;> omega
    have hidx : ∀ K ≥ k₀ + 1, l * K + m - s = l * (K - k') + r_m j₀ := fun K hK ↦ by
      have hK0 : l * k₀ ≤ l * K := Nat.mul_le_mul_left l (by omega)
      have hK1 : l * k₀ + l ≤ l * K := by
        simpa [mul_add, mul_one] using Nat.mul_le_mul_left l hK
      by_cases hj0 : j₀ = 0
      · have hk' : k' = k₀ := by simp [k', hj0]
        have hr : r_m j₀ = m := by simp [r_m, hj0]
        rw [hk', hr, hs_eq, hj0, add_zero, Nat.mul_sub_left_distrib]; omega
      · by_cases hjm : j₀ < m
        · have hk' : k' = k₀ := by simp [k', hjm]
          have hr : r_m j₀ = m - j₀ := by simp [r_m, hj0, hjm]
          rw [hk', hr, hs_eq, Nat.mul_sub_left_distrib]; omega
        · have hk' : k' = k₀ + 1 := by simp [k', hj0, hjm]
          have hr : r_m j₀ = m + l - j₀ := by simp [r_m, hj0, hjm]
          rw [hk', hr, hs_eq, Nat.mul_sub_left_distrib, mul_add, mul_one]; omega
    have hx_sub : Tendsto (fun K ↦ x (l * K + m - s)) atTop (𝓝 (x_lim (r_m j₀))) := by
      have hcomp : Tendsto (fun K ↦ x (l * (K - k') + r_m j₀)) atTop (𝓝 (x_lim (r_m j₀))) :=
        (hx_lim _ hr_mem).comp (tendsto_atTop_atTop.mpr fun b ↦ ⟨b + k', fun K hK ↦ by omega⟩)
      exact hcomp.congr'
        (by filter_upwards [eventually_ge_atTop (k₀ + 1)] with K hK; rw [hidx K hK])
    have hg_sub : Tendsto (fun K ↦ g (l * K + m - s)) atTop (𝓝 (g_lim (r_m j₀))) :=
      (hg_cont.tendsto _).comp hx_sub
    have hmul : Tendsto (fun K ↦ g (l * K + m - s) * (U (s : ℤ) - U ((s : ℤ) + 1)))
        atTop (𝓝 (f_lim s)) := hg_sub.mul_const _
    refine hmul.congr' ?_
    filter_upwards [eventually_ge_atTop (k₀ + 1)] with K hK
    have hsle : s ≤ l * K + m := by
      have : l * (k₀ + 1) ≤ l * K := Nat.mul_le_mul_left l hK
      nlinarith [hs_eq, hj₀]
    simp only [f, hsle, ↓reduceIte]
  have htsum_tend : Tendsto (fun K ↦ ∑' s : ℕ, f K s) atTop (𝓝 (∑' s : ℕ, f_lim s)) :=
    tendsto_tsum_of_dominated_convergence (hU_abs.mul_left M_g) hpt
      (Eventually.of_forall fun K s ↦ hbound K s)
  have htsum_eq : ∀ K : ℕ, ∑' s : ℕ, f K s = x (l * K + m + 1) - x (l * K + m) := by
    intro K
    rw [tsum_eq_sum (s := Finset.range (l * K + m + 1))]
    · rw [orbit_step_eq_sum_diff hx_traj hU0 (l * K + m)]
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      rw [Finset.mem_range] at hs
      have hsle : s ≤ l * K + m := by omega
      simp only [f, g, hsle, ↓reduceIte]
    · intro s hs
      rw [Finset.mem_range, not_lt] at hs
      have hns : ¬s ≤ l * K + m := by omega
      simp only [f, hns, ↓reduceIte]
  have hlhs_tend : Tendsto (fun K ↦ x (l * K + m + 1) - x (l * K + m)) atTop
      (𝓝 (x_lim (m + 1) - x_lim m)) := by
    have h1 := hx_lim (m + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    have h2 := hx_lim m (Finset.mem_Icc.mpr ⟨hm1, hml.le⟩)
    simpa [add_assoc] using h1.sub h2
  simp_rw [htsum_eq] at htsum_tend
  have heq_lim : x_lim (m + 1) - x_lim m = ∑' s : ℕ, f_lim s :=
    tendsto_nhds_unique hlhs_tend htsum_tend
  have hsum_flim : Summable f_lim := by
    refine (hU_abs.mul_left M_g).of_norm_bounded fun s ↦ ?_
    rw [Real.norm_eq_abs, abs_mul]
    have hg_bd : |g_lim (r_m (s % l))| ≤ M_g := by
      have hj_lt : s % l < l := Nat.mod_lt s hl
      have hr_mem : r_m (s % l) ∈ Finset.Icc 1 l := by
        rw [Finset.mem_Icc]
        dsimp only [r_m]
        split_ifs <;> omega
      have htend := (hg_cont.tendsto _).comp (hx_lim _ hr_mem)
      exact le_of_tendsto htend.abs (Eventually.of_forall fun k ↦ hM_g _)
    exact mul_le_mul_of_nonneg_right hg_bd (abs_nonneg _)
  have heq_prod : ∑' s : ℕ, f_lim s = ∑ j ∈ Finset.range l, g_lim (r_m j) * cycleCoeff U l j := by
    have hflim_j : ∀ j ∈ Finset.range l,
        HasSum (fun k : ℕ ↦ f_lim (l * k + j)) (g_lim (r_m j) * cycleCoeff U l j) := by
      intro j hj
      rw [Finset.mem_range] at hj
      have hterm : (fun k : ℕ ↦ f_lim (l * k + j)) = fun k : ℕ ↦
          g_lim (r_m j) *
            (U ((l : ℤ) * (k : ℤ) + (j : ℤ)) - U ((l : ℤ) * (k : ℤ) + (j : ℤ) + 1)) := by
        ext k
        dsimp only [f_lim]
        rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hj]
        push_cast
        ring_nf
      rw [hterm]
      exact (hasSum_cycleCoeff hU_abs_diff hl j).mul_left (g_lim (r_m j))
    have htend_blk : Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N,
        ∑ j ∈ Finset.range l, f_lim (l * k + j)) atTop
        (𝓝 (∑ j ∈ Finset.range l, g_lim (r_m j) * cycleCoeff U l j)) :=
      (hasSum_sum hflim_j).tendsto_sum_nat
    have hpartial : ∀ N : ℕ,
        ∑ k ∈ Finset.range N, ∑ j ∈ Finset.range l, f_lim (l * k + j) =
          ∑ s ∈ Finset.range (l * N), f_lim s := by
      intro N
      induction N with
      | zero => simp
      | succ N ih =>
        rw [Finset.sum_range_succ, ih, mul_add, mul_one, ← Finset.sum_range_add]
    simp_rw [hpartial] at htend_blk
    have hmul_tend : Tendsto (fun N : ℕ ↦ l * N) atTop atTop :=
      tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun N hN ↦ le_trans hN (Nat.le_mul_of_pos_left N hl)⟩
    have htend_seq : Tendsto (fun N : ℕ ↦ ∑ s ∈ Finset.range (l * N), f_lim s) atTop
        (𝓝 (∑' s : ℕ, f_lim s)) :=
      hsum_flim.hasSum.tendsto_sum_nat.comp hmul_tend
    exact tendsto_nhds_unique htend_seq htend_blk
  rw [heq_lim, heq_prod]
  have hsplit_r : Finset.range l = ({0} ∪ Finset.Ico 1 m) ∪ Finset.Ico m l := by
    ext j
    simp only [Finset.mem_union, Finset.mem_range, Finset.mem_singleton, Finset.mem_Ico]
    omega
  have hd1 : Disjoint ({0} : Finset ℕ) (Finset.Ico 1 m) := by simp [Finset.mem_Ico]
  have hd2 : Disjoint ({0} ∪ Finset.Ico 1 m) (Finset.Ico m l) := by
    rw [Finset.disjoint_left]
    intro j h1 h2
    simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_Ico] at h1 h2
    omega
  rw [hsplit_r, Finset.sum_union hd2, Finset.sum_union hd1, Finset.sum_singleton]
  have h0 : g_lim (r_m 0) * cycleCoeff U l 0 = periodicCycleCoeff U l 1 * g_lim m := by
    have hr0 : r_m 0 = m := by simp [r_m]
    rw [hr0, ← periodicCycleCoeff_of_lt U hl, Nat.cast_zero, zero_add, mul_comm]
  have h1 : ∑ j ∈ Finset.Ico 1 m, g_lim (r_m j) * cycleCoeff U l j =
      ∑ j ∈ Finset.Ico 1 m, periodicCycleCoeff U l ((j : ℤ) + 1) * g_lim (m - j) := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_Ico] at hj
    have hj0 : j ≠ 0 := by omega
    have hjm : j < m := hj.2
    have hrj : r_m j = m - j := by dsimp only [r_m]; simp only [hj0, hjm, ↓reduceIte]
    rw [hrj, periodicCycleCoeff_of_lt U (hj.2.trans hml), mul_comm]
  have h2 : ∑ j ∈ Finset.Ico m l, g_lim (r_m j) * cycleCoeff U l j =
      ∑ j ∈ Finset.Ico m l, periodicCycleCoeff U l ((j : ℤ) + 1) * g_lim (m + l - j) := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_Ico] at hj
    have hj0 : j ≠ 0 := by omega
    have hjm : ¬j < m := by omega
    have hrj : r_m j = m + l - j := by dsimp only [r_m]; simp only [hj0, hjm, ↓reduceIte]
    rw [hrj, periodicCycleCoeff_of_lt U hj.2, mul_comm]
  rw [h0, h1, h2]

private lemma tendsto_sum_Icc_of_divergentDiffSpace {U : ℤ → ℝ}
    (hU_diff : isDivergentDiffSpace 0 U) (hU_nonneg : ∀ n : ℤ, 0 ≤ U n) :
    Tendsto (fun M : ℕ ↦ ∑ k ∈ Finset.Icc 1 M, U (k : ℤ)) atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro B
  obtain ⟨N, hN⟩ := exists_nat_gt B
  obtain ⟨M₀, hM₀⟩ := ((isDivergentDiffSpace_iff 0 U).mp hU_diff).1 N
  refine ⟨M₀, fun M hM ↦ ?_⟩
  have hsum_eq :
      ∑ k ∈ Finset.Icc (1 : ℤ) (M₀ : ℤ), (fwdDiff (1 : ℤ))^[0] U k =
        ∑ k ∈ Finset.Icc 1 M₀, U (k : ℤ) := by
    refine Finset.sum_bij (fun k _ ↦ k.toNat) (fun k hk ↦ ?_)
      (fun k₁ hk₁ k₂ hk₂ h ↦ ?_) (fun k hk ↦ ?_) (fun k hk ↦ ?_)
    · rw [Finset.mem_Icc] at hk ⊢; omega
    · rw [Finset.mem_Icc] at hk₁ hk₂; omega
    · rw [Finset.mem_Icc] at hk
      exact ⟨(k : ℤ), Finset.mem_Icc.mpr ⟨by omega, by omega⟩, Int.toNat_natCast k⟩
    · rw [Finset.mem_Icc] at hk
      have hk_eq : ((k.toNat : ℕ) : ℤ) = k := Int.toNat_of_nonneg (by omega)
      rw [Function.iterate_zero_apply, hk_eq]
  rw [hsum_eq, abs_of_nonneg (Finset.sum_nonneg fun k _ ↦ hU_nonneg _)] at hM₀
  have hsub : Finset.Icc 1 M₀ ⊆ Finset.Icc 1 M := fun k hk ↦ by
    rw [Finset.mem_Icc] at hk ⊢; omega
  have hmono : ∑ k ∈ Finset.Icc 1 M₀, U (k : ℤ) ≤ ∑ k ∈ Finset.Icc 1 M, U (k : ℤ) :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ hU_nonneg _
  linarith

private lemma abs_U_le_of_summable_diff {U : ℤ → ℝ}
    (hU_diff : Summable (fun m : ℕ ↦ |U ((m : ℤ) + 2) - U ((m : ℤ) + 1)|)) (hU0 : U 0 = 0) :
    ∀ n : ℕ, |U (n : ℤ)| ≤ |U 1| + ∑' m : ℕ, |U ((m : ℤ) + 2) - U ((m : ℤ) + 1)| := by
  intro n
  cases n with
  | zero =>
    rw [Nat.cast_zero, hU0, abs_zero]
    exact add_nonneg (abs_nonneg _) (tsum_nonneg fun _ ↦ abs_nonneg _)
  | succ m =>
    have htel : U ((m + 1 : ℕ) : ℤ) - U 1 =
        ∑ j ∈ Finset.range m, (U ((j : ℤ) + 2) - U ((j : ℤ) + 1)) := by
      have hcongr : ∑ j ∈ Finset.range m, (U ((j : ℤ) + 2) - U ((j : ℤ) + 1)) =
          ∑ j ∈ Finset.range m, (U (((j + 1 : ℕ) : ℤ) + 1) - U ((j : ℤ) + 1)) :=
        Finset.sum_congr rfl fun j _ ↦ by push_cast; ring_nf
      rw [hcongr, Finset.sum_range_sub (fun j ↦ U ((j : ℤ) + 1)) m]
      push_cast
      ring_nf
    have hle1 : |U ((m + 1 : ℕ) : ℤ)| ≤ |U 1| + |U ((m + 1 : ℕ) : ℤ) - U 1| := by
      have := abs_add_le (U 1) (U ((m + 1 : ℕ) : ℤ) - U 1)
      rw [add_sub_cancel] at this
      exact this
    have hle2 : |U ((m + 1 : ℕ) : ℤ) - U 1| ≤
        ∑ j ∈ Finset.range m, |U ((j : ℤ) + 2) - U ((j : ℤ) + 1)| := by
      rw [htel]
      exact Finset.abs_sum_le_sum_abs _ _
    have hle3 : ∑ j ∈ Finset.range m, |U ((j : ℤ) + 2) - U ((j : ℤ) + 1)| ≤
        ∑' j : ℕ, |U ((j : ℤ) + 2) - U ((j : ℤ) + 1)| :=
      hU_diff.sum_le_tsum (Finset.range m) fun _ _ ↦ abs_nonneg _
    linarith

private lemma orbit_sum_zero_of_tendsto_residue {h α : ℝ} {G : ℝ → ℝ} {U : ℤ → ℝ} {l : ℕ}
    (hl : 0 < l) {x x_lim : ℕ → ℝ} (hx_traj : IsGeneralizedFractionalTrajectory h α G U x)
    (hU0 : U 0 = 0) (hU_diff : isDivergentDiffSpace 0 U) (hU_nonneg : ∀ n : ℤ, 0 ≤ U n)
    (hG_cont : Continuous G)
    (hx_lim : ∀ j ∈ Finset.Icc 1 l, Tendsto (fun k : ℕ ↦ x (l * k + j)) atTop (𝓝 (x_lim j)))
    (B_x M_g : ℝ) (hB_x : ∀ n : ℕ, |x n| ≤ B_x)
    (hM_g : 0 ≤ M_g ∧ ∀ n : ℕ, |scaledGenerator h α G (x n)| ≤ M_g) :
    ∑ j ∈ Finset.Icc 1 l, scaledGenerator h α G (x_lim j) = 0 := by
  let g : ℕ → ℝ := fun n ↦ scaledGenerator h α G (x n)
  let g_lim : ℕ → ℝ := fun n ↦ scaledGenerator h α G (x_lim n)
  let S_g : ℝ := ∑ j ∈ Finset.Icc 1 l, g_lim j
  by_contra hSg_ne
  have hSg_pos : 0 < |S_g| := abs_pos.mpr hSg_ne
  have hg_cont : Continuous (scaledGenerator h α G) := continuous_scaledGenerator hG_cont
  have hU_abs_diff : Summable (fun m : ℕ ↦ |U ((m : ℤ) + 2) - U ((m : ℤ) + 1)|) :=
    abs_fwdDiff_summable_of_isDivergentDiffSpace hU_diff
  let C_diff : ℝ := ∑' m : ℕ, |U ((m : ℤ) + 2) - U ((m : ℤ) + 1)|
  have hC_diff_nonneg : 0 ≤ C_diff := tsum_nonneg fun _ ↦ abs_nonneg _
  let B_U : ℝ := |U 1| + C_diff
  have hB_U : ∀ n : ℕ, |U (n : ℤ)| ≤ B_U := abs_U_le_of_summable_diff hU_abs_diff hU0
  let g_mod : ℕ → ℝ := fun i ↦ g_lim (if i % l = 0 then l else i % l)
  have hg_mod_bound : ∀ i : ℕ, |g_mod i| ≤ M_g := by
    intro i
    dsimp only [g_mod]
    have hmem : (if i % l = 0 then l else i % l) ∈ Finset.Icc 1 l := by
      rw [Finset.mem_Icc]
      split_ifs with h0
      · exact ⟨hl, le_rfl⟩
      · exact ⟨by omega, (Nat.mod_lt i hl).le⟩
    exact le_of_tendsto ((hg_cont.tendsto _).comp (hx_lim _ hmem)).abs
      (Eventually.of_forall fun k ↦ hM_g.2 _)
  have hg_mod_sum : ∑ j ∈ Finset.range l, g_mod j = S_g := by
    refine Finset.sum_bij (fun j _ ↦ if j = 0 then l else j) (fun j hj ↦ ?_)
      (fun j₁ hj₁ j₂ hj₂ h ↦ ?_) (fun r hr ↦ ?_) (fun j hj ↦ ?_)
    · rw [Finset.mem_range] at hj; rw [Finset.mem_Icc]; split_ifs <;> omega
    · rw [Finset.mem_range] at hj₁ hj₂; split_ifs at h <;> omega
    · rw [Finset.mem_Icc] at hr
      by_cases hrl : r = l
      · exact ⟨0, Finset.mem_range.mpr hl, by simp [hrl]⟩
      · have hr0 : r ≠ 0 := by omega
        exact ⟨r, Finset.mem_range.mpr (by omega), by simp only [hr0, ↓reduceIte]⟩
    · rw [Finset.mem_range] at hj
      dsimp only [g_mod]
      rw [Nat.mod_eq_of_lt hj]
  have hg_tend_zero : Tendsto (fun i : ℕ ↦ |g i - g_mod i|) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hj_ev : ∀ j ∈ Finset.Icc 1 l, ∃ K_j : ℕ, ∀ k ≥ K_j, |g (l * k + j) - g_lim j| < ε := by
      intro j hj
      have ht := (hg_cont.tendsto _).comp (hx_lim j hj)
      exact (Metric.tendsto_atTop.mp ht) ε hε
    choose K_fun hK_fun using hj_ev
    let K_max : ℕ := ((Finset.Icc 1 l).attach.image fun j ↦ K_fun j.1 j.2).sup id
    refine ⟨l * (K_max + 1) + 1, fun i hi ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_abs]
    by_cases h0 : i % l = 0
    · have hdiv : i = l * (i / l) := by
        have hdm := (Nat.div_add_mod i l).symm
        rwa [h0, add_zero] at hdm
      have hquot : K_max + 1 ≤ i / l :=
        Nat.le_of_mul_le_mul_left (by nlinarith [hi, hdiv]) hl
      let k : ℕ := i / l - 1
      have hi_eq : i = l * k + l := by
        have hk1 : i / l = k + 1 := by omega
        rw [hdiv, hk1, mul_add, mul_one]
      have hk_max : K_fun l (Finset.mem_Icc.mpr ⟨hl, le_rfl⟩) ≤ k := by
        have hle : K_fun l (Finset.mem_Icc.mpr ⟨hl, le_rfl⟩) ≤ K_max :=
          Finset.le_sup (f := id) (Finset.mem_image.mpr
            ⟨⟨l, Finset.mem_Icc.mpr ⟨hl, le_rfl⟩⟩, Finset.mem_attach _ _, rfl⟩)
        omega
      rw [hi_eq]
      have hgm : g_mod (l * k + l) = g_lim l := by
        dsimp only [g_mod]
        have hm : (l * k + l) % l = 0 := by
          rw [show l * k + l = l * (k + 1) by ring, Nat.mul_mod_right]
        simp only [hm, ↓reduceIte]
      rw [hgm]
      exact hK_fun l (Finset.mem_Icc.mpr ⟨hl, le_rfl⟩) k hk_max
    · let j : ℕ := i % l
      let k : ℕ := i / l
      have hj_lt : j < l := Nat.mod_lt i hl
      have hj_mem : j ∈ Finset.Icc 1 l := Finset.mem_Icc.mpr ⟨by omega, hj_lt.le⟩
      have hi_eq : i = l * k + j := (Nat.div_add_mod i l).symm
      have hkm : K_max + 1 ≤ k := by
        by_contra hlt
        have hk_le : k ≤ K_max := by omega
        have h1 : l * (k + 1) ≤ l * (K_max + 1) := Nat.mul_le_mul_left l (by omega)
        have h2 : l * k + j < l * (k + 1) := by rw [mul_add, mul_one]; omega
        omega
      have hk_max : K_fun j hj_mem ≤ k := by
        have hle : K_fun j hj_mem ≤ K_max :=
          Finset.le_sup (f := id) (Finset.mem_image.mpr ⟨⟨j, hj_mem⟩, Finset.mem_attach _ _, rfl⟩)
        omega
      rw [hi_eq]
      have hgm : g_mod (l * k + j) = g_lim j := by
        dsimp only [g_mod]
        have hm : (l * k + j) % l = j := by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hj_lt]
        have hj0 : j ≠ 0 := h0
        simp only [hm, hj0, ↓reduceIte]
      rw [hgm]
      exact hK_fun j hj_mem k hk_max
  let ε : ℝ := |S_g| / (4 * (l : ℝ))
  have hε_pos : 0 < ε := by positivity
  obtain ⟨I₀, hI₀⟩ := (Metric.tendsto_atTop.mp hg_tend_zero) ε hε_pos
  have hU_block_diff : ∀ (w : ℕ → ℝ) (W : ℝ), 0 ≤ W → (∀ j, |w j| ≤ W) → ∀ K : ℕ,
      |∑ q ∈ Finset.range K, ∑ j ∈ Finset.range l,
          w j * U (((l * (K - q) - j : ℕ) : ℤ)) -
        (∑ j ∈ Finset.range l, w j) * ∑ p ∈ Finset.Icc 1 K, U ((l * p : ℕ) : ℤ)| ≤
      W * (l : ℝ) * C_diff := by
    intro w W hW hw K
    have hre : ∑ p ∈ Finset.Icc 1 K, U ((l * p : ℕ) : ℤ) =
        ∑ q ∈ Finset.range K, U ((l * (K - q) : ℕ) : ℤ) := by
      refine Finset.sum_bij (fun p _ ↦ K - p) (fun p hp ↦ ?_) (fun p₁ hp₁ p₂ hp₂ h ↦ ?_)
        (fun q hq ↦ ?_) (fun p hp ↦ ?_)
      · rw [Finset.mem_Icc] at hp; rw [Finset.mem_range]; omega
      · rw [Finset.mem_Icc] at hp₁ hp₂; omega
      · rw [Finset.mem_range] at hq
        exact ⟨K - q, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · rw [Finset.mem_Icc] at hp; rw [show K - (K - p) = p by omega]
    rw [hre]
    have hdist : (∑ j ∈ Finset.range l, w j) * ∑ q ∈ Finset.range K, U ((l * (K - q) : ℕ) : ℤ) =
        ∑ q ∈ Finset.range K, ∑ j ∈ Finset.range l, w j * U ((l * (K - q) : ℕ) : ℤ) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun q _ ↦ Finset.sum_mul _ _ _
    rw [hdist, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hstep : ∀ q ∈ Finset.range K,
        |∑ j ∈ Finset.range l, w j * U (((l * (K - q) - j : ℕ) : ℤ)) -
          ∑ j ∈ Finset.range l, w j * U ((l * (K - q) : ℕ) : ℤ)| ≤
          W * (l : ℝ) * ∑ s ∈ Finset.Ico (l * (K - q - 1) + 1) (l * (K - q)),
            |U ((s : ℤ) + 1) - U (s : ℤ)| := by
      intro q hq
      rw [Finset.mem_range] at hq
      rw [← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hterm : ∀ j ∈ Finset.range l,
          |w j * U (((l * (K - q) - j : ℕ) : ℤ)) - w j * U ((l * (K - q) : ℕ) : ℤ)| ≤
            W * ∑ s ∈ Finset.Ico (l * (K - q - 1) + 1) (l * (K - q)),
              |U ((s : ℤ) + 1) - U (s : ℤ)| := by
        intro j hj
        rw [Finset.mem_range] at hj
        have hj_le : j ≤ l * (K - q) := le_trans hj.le (Nat.le_mul_of_pos_right l (by omega))
        rw [← mul_sub, abs_mul]
        refine mul_le_mul (hw j) ?_ (abs_nonneg _) hW
        have htel : U ((l * (K - q) : ℕ) : ℤ) - U (((l * (K - q) - j : ℕ) : ℤ)) =
            ∑ t ∈ Finset.range j,
              (U (((l * (K - q) - j + t : ℕ) : ℤ) + 1) -
                U (((l * (K - q) - j + t : ℕ) : ℤ))) := by
          have hcongr : ∑ t ∈ Finset.range j,
              (U (((l * (K - q) - j + t : ℕ) : ℤ) + 1) -
                U (((l * (K - q) - j + t : ℕ) : ℤ))) =
              ∑ t ∈ Finset.range j,
                (U (((l * (K - q) - j + (t + 1) : ℕ) : ℤ)) -
                  U (((l * (K - q) - j + t : ℕ) : ℤ))) :=
            Finset.sum_congr rfl fun t _ ↦ by push_cast; ring_nf
          rw [hcongr, Finset.sum_range_sub (fun t ↦ U (((l * (K - q) - j + t : ℕ) : ℤ))) j,
            add_zero, show l * (K - q) - j + j = l * (K - q) by omega]
        rw [abs_sub_comm, htel]
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        have hbij : ∑ t ∈ Finset.range j,
            |U (((l * (K - q) - j + t : ℕ) : ℤ) + 1) -
              U (((l * (K - q) - j + t : ℕ) : ℤ))| =
            ∑ s ∈ Finset.Ico (l * (K - q) - j) (l * (K - q)),
              |U ((s : ℤ) + 1) - U (s : ℤ)| := by
          refine Finset.sum_bij (fun t _ ↦ l * (K - q) - j + t) (fun t ht ↦ ?_)
            (fun _ _ _ _ h ↦ by omega) (fun s hs ↦ ?_) (fun _ _ ↦ rfl)
          · rw [Finset.mem_range] at ht; rw [Finset.mem_Ico]; omega
          · rw [Finset.mem_Ico] at hs
            exact ⟨s - (l * (K - q) - j), Finset.mem_range.mpr (by omega), by omega⟩
        rw [hbij]
        refine Finset.sum_le_sum_of_subset_of_nonneg (fun s hs ↦ ?_) (fun _ _ _ ↦ abs_nonneg _)
        rw [Finset.mem_Ico] at hs ⊢
        have hmul_eq : l * (K - q) = l * (K - q - 1) + l := by
          have : K - q = (K - q - 1) + 1 := by omega
          conv_lhs => rw [this, mul_add, mul_one]
        omega
      calc
        ∑ j ∈ Finset.range l,
            |w j * U (((l * (K - q) - j : ℕ) : ℤ)) - w j * U ((l * (K - q) : ℕ) : ℤ)| ≤
            ∑ _j ∈ Finset.range l,
              W * ∑ s ∈ Finset.Ico (l * (K - q - 1) + 1) (l * (K - q)),
                |U ((s : ℤ) + 1) - U (s : ℤ)| := Finset.sum_le_sum hterm
        _ = W * (l : ℝ) * ∑ s ∈ Finset.Ico (l * (K - q - 1) + 1) (l * (K - q)),
            |U ((s : ℤ) + 1) - U (s : ℤ)| := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
    calc
      ∑ q ∈ Finset.range K,
          |∑ j ∈ Finset.range l, w j * U (((l * (K - q) - j : ℕ) : ℤ)) -
            ∑ j ∈ Finset.range l, w j * U ((l * (K - q) : ℕ) : ℤ)| ≤
          ∑ q ∈ Finset.range K,
            W * (l : ℝ) * ∑ s ∈ Finset.Ico (l * (K - q - 1) + 1) (l * (K - q)),
              |U ((s : ℤ) + 1) - U (s : ℤ)| := Finset.sum_le_sum hstep
      _ = W * (l : ℝ) * ∑ q ∈ Finset.range K,
            ∑ s ∈ Finset.Ico (l * (K - q - 1) + 1) (l * (K - q)),
              |U ((s : ℤ) + 1) - U (s : ℤ)| := by rw [← Finset.mul_sum]
      _ ≤ W * (l : ℝ) * C_diff := by
          refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hW (Nat.cast_nonneg l))
          have hdisj : (Finset.range K : Set ℕ).PairwiseDisjoint
              (fun q ↦ Finset.Ico (l * (K - q - 1) + 1) (l * (K - q))) := by
            intro q₁ hq₁ q₂ hq₂ hne
            rw [Finset.mem_coe, Finset.mem_range] at hq₁ hq₂
            dsimp only [Function.onFun]
            rw [Finset.disjoint_left]
            intro s hs₁ hs₂
            rw [Finset.mem_Ico] at hs₁ hs₂
            rcases lt_or_gt_of_ne hne with hlt | hlt
            · have : K - q₂ ≤ K - q₁ - 1 := by omega
              have := Nat.mul_le_mul_left l this; omega
            · have : K - q₁ ≤ K - q₂ - 1 := by omega
              have := Nat.mul_le_mul_left l this; omega
          rw [← Finset.sum_biUnion hdisj]
          have hsub : (Finset.range K).biUnion
              (fun q ↦ Finset.Ico (l * (K - q - 1) + 1) (l * (K - q))) ⊆
                Finset.Icc 1 (l * K) := by
            intro s hs
            rw [Finset.mem_biUnion] at hs
            obtain ⟨q, hq, hs_mem⟩ := hs
            rw [Finset.mem_range] at hq; rw [Finset.mem_Ico] at hs_mem; rw [Finset.mem_Icc]
            have hle : l * (K - q) ≤ l * K := Nat.mul_le_mul_left l (by omega)
            omega
          calc
            ∑ s ∈ (Finset.range K).biUnion
                (fun q ↦ Finset.Ico (l * (K - q - 1) + 1) (l * (K - q))),
                  |U ((s : ℤ) + 1) - U (s : ℤ)| ≤
                ∑ s ∈ Finset.Icc 1 (l * K), |U ((s : ℤ) + 1) - U (s : ℤ)| :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ abs_nonneg _
            _ = ∑ m ∈ Finset.range (l * K), |U ((m : ℤ) + 2) - U ((m : ℤ) + 1)| := by
              refine Finset.sum_bij (fun s _ ↦ s - 1) (fun s hs ↦ ?_)
                (fun s₁ hs₁ s₂ hs₂ h ↦ ?_) (fun m hm ↦ ?_) (fun s hs ↦ ?_)
              · rw [Finset.mem_Icc] at hs; rw [Finset.mem_range]; omega
              · rw [Finset.mem_Icc] at hs₁ hs₂; omega
              · rw [Finset.mem_range] at hm
                exact ⟨m + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
              · rw [Finset.mem_Icc] at hs
                have hs1 : ((s - 1 : ℕ) : ℤ) + 1 = (s : ℤ) := by omega
                have hs2 : ((s - 1 : ℕ) : ℤ) + 2 = (s : ℤ) + 1 := by omega
                rw [hs1, hs2]
            _ ≤ C_diff := hU_abs_diff.sum_le_tsum _ fun _ _ ↦ abs_nonneg _
  have hmain_bound : ∀ K : ℕ,
      let R := ∑ r ∈ Finset.Icc 1 (l * K), U (r : ℤ)
      (3 * |S_g| / (4 * (l : ℝ))) * R ≤
        (B_x + |x 0|) + (I₀ : ℝ) * (2 * M_g) * B_U +
          (M_g + |S_g| / (l : ℝ)) * (l : ℝ) * C_diff := by
    intro K R
    have htraj := trajectory_apply hx_traj (l * K)
    have hstep_bd : |x (l * K) - x 0| ≤ B_x + |x 0| := by
      have := abs_sub_le (x (l * K)) 0 (x 0)
      rw [sub_zero, zero_sub, abs_neg] at this
      linarith [hB_x (l * K)]
    have hsum_split :
        ∑ i ∈ Finset.range (l * K), g i * U ((l * K : ℤ) - (i : ℤ)) =
          ∑ i ∈ Finset.range (l * K), g_mod i * U (((l * K - i : ℕ) : ℤ)) +
            ∑ i ∈ Finset.range (l * K), (g i - g_mod i) * U (((l * K - i : ℕ) : ℤ)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [Finset.mem_range] at hi
      have hcast : ((l * K - i : ℕ) : ℤ) = (l * K : ℤ) - (i : ℤ) := by
        rw [Nat.cast_sub hi.le]; push_cast; rfl
      rw [hcast]
      ring
    have hR_sum_eq : ∑ i ∈ Finset.range (l * K), U (((l * K - i : ℕ) : ℤ)) = R := by
      refine Finset.sum_bij (fun i _ ↦ l * K - i) (fun i hi ↦ ?_)
        (fun i₁ hi₁ i₂ hi₂ h ↦ ?_) (fun r hr ↦ ?_) (fun _ _ ↦ rfl)
      · rw [Finset.mem_range] at hi; rw [Finset.mem_Icc]; omega
      · rw [Finset.mem_range] at hi₁ hi₂; omega
      · rw [Finset.mem_Icc] at hr
        exact ⟨l * K - r, Finset.mem_range.mpr (by omega), by omega⟩
    have herr_bd :
        |∑ i ∈ Finset.range (l * K), (g i - g_mod i) * U (((l * K - i : ℕ) : ℤ))| ≤
          (I₀ : ℝ) * (2 * M_g) * B_U + ε * R := by
      have hpart : Finset.range (l * K) =
          ((Finset.range (l * K)).filter (· < I₀)) ∪
            ((Finset.range (l * K)).filter (I₀ ≤ ·)) := by
        ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_range]; omega
      rw [hpart, Finset.sum_union (by
        rw [Finset.disjoint_left]; intro i h1 h2; simp only [Finset.mem_filter] at h1 h2; omega)]
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        have hterm : ∀ i ∈ (Finset.range (l * K)).filter (· < I₀),
            |(g i - g_mod i) * U (((l * K - i : ℕ) : ℤ))| ≤ (2 * M_g) * B_U := by
          intro i _
          rw [abs_mul]
          refine mul_le_mul ?_ (hB_U _) (abs_nonneg _) (mul_nonneg two_pos.le hM_g.1)
          exact (abs_sub_le (g i) 0 (g_mod i)).trans (by
            rw [sub_zero, zero_sub, abs_neg]; linarith [hM_g.2 i, hg_mod_bound i])
        have hcard : (((Finset.range (l * K)).filter (· < I₀)).card : ℝ) ≤ (I₀ : ℝ) := by
          exact_mod_cast (Finset.card_le_card (fun i hi ↦ by
            simp only [Finset.mem_filter, Finset.mem_range] at hi ⊢; exact hi.2)).trans
            (Finset.card_range I₀).le
        calc
          ∑ i ∈ (Finset.range (l * K)).filter (· < I₀),
              |(g i - g_mod i) * U (((l * K - i : ℕ) : ℤ))| ≤
              ∑ _i ∈ (Finset.range (l * K)).filter (· < I₀), (2 * M_g) * B_U :=
            Finset.sum_le_sum hterm
          _ = (((Finset.range (l * K)).filter (· < I₀)).card : ℝ) * ((2 * M_g) * B_U) := by
            rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (I₀ : ℝ) * (2 * M_g) * B_U := by
            have hBU0 : 0 ≤ B_U := add_nonneg (abs_nonneg _) hC_diff_nonneg
            simpa [mul_assoc] using
              mul_le_mul_of_nonneg_right hcard (mul_nonneg (mul_nonneg two_pos.le hM_g.1) hBU0)
      · refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        have hterm : ∀ i ∈ (Finset.range (l * K)).filter (I₀ ≤ ·),
            |(g i - g_mod i) * U (((l * K - i : ℕ) : ℤ))| ≤
              ε * U (((l * K - i : ℕ) : ℤ)) := by
          intro i hi; rw [Finset.mem_filter] at hi
          rw [abs_mul, abs_of_nonneg (hU_nonneg _)]
          refine mul_le_mul_of_nonneg_right ?_ (hU_nonneg _)
          simpa [Real.dist_eq, abs_abs] using (hI₀ i hi.2).le
        have hsub_sum : ∑ i ∈ (Finset.range (l * K)).filter (I₀ ≤ ·), U (((l * K - i : ℕ) : ℤ)) ≤
            R := (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          fun _ _ _ ↦ hU_nonneg _).trans_eq hR_sum_eq
        calc
          ∑ i ∈ (Finset.range (l * K)).filter (I₀ ≤ ·),
              |(g i - g_mod i) * U (((l * K - i : ℕ) : ℤ))| ≤
              ∑ i ∈ (Finset.range (l * K)).filter (I₀ ≤ ·),
                ε * U (((l * K - i : ℕ) : ℤ)) := Finset.sum_le_sum hterm
          _ = ε * ∑ i ∈ (Finset.range (l * K)).filter (I₀ ≤ ·),
                U (((l * K - i : ℕ) : ℤ)) := by rw [← Finset.mul_sum]
          _ ≤ ε * R := mul_le_mul_of_nonneg_left hsub_sum hε_pos.le
    have hreidx_gen : ∀ w : ℕ → ℝ, (∀ q j, j < l → w (l * q + j) = w j) →
        ∑ i ∈ Finset.range (l * K), w i * U (((l * K - i : ℕ) : ℤ)) =
          ∑ q ∈ Finset.range K, ∑ j ∈ Finset.range l,
            w j * U (((l * (K - q) - j : ℕ) : ℤ)) := by
      intro w hw
      have hbij : ∑ i ∈ Finset.range (l * K), w i * U (((l * K - i : ℕ) : ℤ)) =
          ∑ p ∈ Finset.range K ×ˢ Finset.range l,
            w (l * p.1 + p.2) * U (((l * K - (l * p.1 + p.2) : ℕ) : ℤ)) := by
        refine Finset.sum_bij (fun i _ ↦ (i / l, i % l)) (fun i hi ↦ ?_)
          (fun i₁ _ i₂ _ h ↦ ?_) (fun p hp ↦ ?_) (fun i _ ↦ by rw [Nat.div_add_mod])
        · rw [Finset.mem_range] at hi
          exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.div_lt_of_lt_mul hi),
            Finset.mem_range.mpr (Nat.mod_lt i hl)⟩
        · rw [Prod.ext_iff] at h
          dsimp only at h
          rw [← Nat.div_add_mod i₁ l, ← Nat.div_add_mod i₂ l, h.1, h.2]
        · rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hp
          refine ⟨l * p.1 + p.2, Finset.mem_range.mpr (by nlinarith), Prod.ext ?_ ?_⟩
          · dsimp only
            have hm := Nat.div_add_mod (l * p.1 + p.2) l
            rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hp.2] at hm
            exact Nat.eq_of_mul_eq_mul_left hl (by linarith)
          · dsimp only
            rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hp.2]
      rw [hbij, Finset.sum_product]
      refine Finset.sum_congr rfl fun q hq ↦ Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Finset.mem_range] at hq hj
      dsimp only
      rw [hw q j hj]
      have hle_mul : l * q + l ≤ l * K := by
        simpa [mul_add, mul_one] using Nat.mul_le_mul_left l hq
      have hle_j : j ≤ l * (K - q) := le_trans hj.le (Nat.le_mul_of_pos_right l (by omega))
      have heq_sub : l * K - (l * q + j) = l * (K - q) - j := by
        rw [Nat.mul_sub_left_distrib]; omega
      rw [heq_sub]
    have hreidx_main :
        ∑ i ∈ Finset.range (l * K), g_mod i * U (((l * K - i : ℕ) : ℤ)) =
          ∑ q ∈ Finset.range K, ∑ j ∈ Finset.range l,
            g_mod j * U (((l * (K - q) - j : ℕ) : ℤ)) :=
      hreidx_gen g_mod fun q j hj ↦ by
        dsimp only [g_mod]; rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hj]
    have hR_eq : R = ∑ q ∈ Finset.range K, ∑ j ∈ Finset.range l,
        (1 : ℝ) * U (((l * (K - q) - j : ℕ) : ℤ)) := by
      have hR_range : R = ∑ i ∈ Finset.range (l * K), (1 : ℝ) * U (((l * K - i : ℕ) : ℤ)) := by
        simp_rw [one_mul]; exact hR_sum_eq.symm
      rw [hR_range]
      exact hreidx_gen (fun _ ↦ 1) (fun _ _ _ ↦ rfl)
    let sumU : ℝ := ∑ p ∈ Finset.Icc 1 K, U ((l * p : ℕ) : ℤ)
    let main_g : ℝ := ∑ i ∈ Finset.range (l * K), g_mod i * U (((l * K - i : ℕ) : ℤ))
    let err_g : ℝ := ∑ i ∈ Finset.range (l * K), (g i - g_mod i) * U (((l * K - i : ℕ) : ℤ))
    have hsumU_nonneg : 0 ≤ sumU := Finset.sum_nonneg fun _ _ ↦ hU_nonneg _
    have hmain_1 := hU_block_diff g_mod M_g hM_g.1 hg_mod_bound K
    rw [← hreidx_main, hg_mod_sum] at hmain_1
    have hmain_2 := hU_block_diff (fun _ ↦ (1 : ℝ)) 1 zero_le_one (fun _ ↦ by norm_num) K
    rw [← hR_eq] at hmain_2
    have hsum1 : ∑ j ∈ Finset.range l, (1 : ℝ) = (l : ℝ) := by simp
    rw [hsum1, one_mul] at hmain_2
    have hR_sub : R - (l : ℝ) * C_diff ≤ (l : ℝ) * sumU := by
      have h2 := (abs_le.mp hmain_2).2
      change R - (l : ℝ) * sumU ≤ (l : ℝ) * C_diff at h2
      linarith
    have hl_pos : (0 : ℝ) < (l : ℝ) := Nat.cast_pos.mpr hl
    have hl_ne : (l : ℝ) ≠ 0 := hl_pos.ne'
    have hlow : (|S_g| / (l : ℝ)) * R - |S_g| * C_diff ≤ |S_g| * sumU := by
      have hmul := mul_le_mul_of_nonneg_left hR_sub (by positivity : 0 ≤ |S_g| / (l : ℝ))
      have h1 : (|S_g| / (l : ℝ)) * (R - (l : ℝ) * C_diff) =
          (|S_g| / (l : ℝ)) * R - |S_g| * C_diff := by field_simp [hl_ne]
      have h2 : (|S_g| / (l : ℝ)) * ((l : ℝ) * sumU) = |S_g| * sumU := by field_simp [hl_ne]
      linarith
    have hmain_eq : main_g = -(x (l * K) - x 0) - err_g := by
      have htraj' : x (l * K) = x 0 - (main_g + err_g) := by
        rw [htraj]; exact congrArg (x 0 - ·) hsum_split
      linarith
    have hmain_abs : |main_g| ≤ (B_x + |x 0|) + ((I₀ : ℝ) * (2 * M_g) * B_U + ε * R) := by
      rw [hmain_eq]
      have htri : |-(x (l * K) - x 0) - err_g| ≤ |x (l * K) - x 0| + |err_g| := by
        have := abs_sub_le (-(x (l * K) - x 0)) 0 err_g
        rw [sub_zero, zero_sub, abs_neg, abs_neg] at this
        exact this
      linarith [hstep_bd, herr_bd]
    have hSg_sumU : |S_g| * sumU ≤ |main_g| + M_g * (l : ℝ) * C_diff := by
      have htri : |S_g * sumU| ≤ |main_g| + |main_g - S_g * sumU| := by
        have := abs_sub_le main_g 0 (main_g - S_g * sumU)
        rw [sub_zero, zero_sub, abs_neg, sub_sub_cancel] at this
        exact this
      have hprod : |S_g * sumU| = |S_g| * sumU := by rw [abs_mul, abs_of_nonneg hsumU_nonneg]
      change |main_g - S_g * sumU| ≤ M_g * (l : ℝ) * C_diff at hmain_1
      linarith
    have hε_eq : (|S_g| / (l : ℝ)) * R - ε * R = (3 * |S_g| / (4 * (l : ℝ))) * R := by
      dsimp only [ε]; field_simp [hl_ne]; ring
    have hC_eq : M_g * (l : ℝ) * C_diff + |S_g| * C_diff =
        (M_g + |S_g| / (l : ℝ)) * (l : ℝ) * C_diff := by
      field_simp [hl_ne]
    linarith
  have htend := tendsto_sum_Icc_of_divergentDiffSpace hU_diff hU_nonneg
  have hconst_tend : Tendsto (fun K ↦ (3 * |S_g| / (4 * (l : ℝ))) *
      ∑ r ∈ Finset.Icc 1 (l * K), U (r : ℤ)) atTop atTop :=
    Tendsto.const_mul_atTop (by positivity)
      (htend.comp (tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun K hK ↦
        le_trans hK (Nat.le_mul_of_pos_left K hl)⟩))
  obtain ⟨K, hK⟩ := (hconst_tend.eventually (eventually_gt_atTop
    ((B_x + |x 0|) + (I₀ : ℝ) * (2 * M_g) * B_U +
      (M_g + |S_g| / (l : ℝ)) * (l : ℝ) * C_diff))).exists
  linarith [hmain_bound K]

/-- **Derivation of asymptotic period-$l$ equations from trajectory convergence**: if a
generalized fractional trajectory `x`
with nonnegative kernel $U \in \mathbb{D}^0(\mathbb{N}_1)$ ($U(n) = 0$ for $n \le 0$) and
continuous defect `G` converges along every residue class modulo $l$ to `x_lim`, then `x_lim`
satisfies `IsAsymptoticPeriodPoint h α G U l x_lim`. -/
theorem isAsymptoticPeriodPoint_of_tendsto_orbit {h α : ℝ} {G : ℝ → ℝ} {U : ℤ → ℝ} {l : ℕ}
    (hl : 0 < l) {x x_lim : ℕ → ℝ} (hx_traj : IsGeneralizedFractionalTrajectory h α G U x)
    (hU0 : ∀ n : ℤ, n ≤ 0 → U n = 0) (hU_diff : isDivergentDiffSpace 0 U)
    (hU_nonneg : ∀ n : ℤ, 0 ≤ U n) (hG_cont : Continuous G)
    (hx_lim : ∀ j ∈ Finset.Icc 1 l, Tendsto (fun k : ℕ ↦ x (l * k + j)) atTop (𝓝 (x_lim j))) :
    IsAsymptoticPeriodPoint h α G U l x_lim := by
  have hg_cont : Continuous (scaledGenerator h α G) := continuous_scaledGenerator hG_cont
  have hU_abs_diff : Summable (fun m : ℕ ↦ |U ((m : ℤ) + 2) - U ((m : ℤ) + 1)|) :=
    abs_fwdDiff_summable_of_isDivergentDiffSpace hU_diff
  have hU_abs_zero : Summable (fun s : ℕ ↦ |U (s : ℤ) - U ((s : ℤ) + 1)|) := by
    rw [← summable_nat_add_iff 1]
    refine hU_abs_diff.congr fun m ↦ ?_
    rw [show ((m + 1 : ℕ) : ℤ) = (m : ℤ) + 1 by push_cast; ring,
      show (m : ℤ) + 1 + 1 = (m : ℤ) + 2 by ring, abs_sub_comm]
  obtain ⟨B_x, hB_x⟩ := bound_of_tendsto_residue hl hx_lim
  have hcompact : IsCompact (Set.Icc (-B_x) B_x) := isCompact_Icc
  obtain ⟨M_g, hM_g⟩ : ∃ M_g : ℝ, 0 ≤ M_g ∧ ∀ n : ℕ, |scaledGenerator h α G (x n)| ≤ M_g := by
    have hbdd := hcompact.bddAbove_image hg_cont.abs.continuousOn
    obtain ⟨M, hM⟩ := hbdd
    refine ⟨max M 0, le_max_right _ _, fun n ↦ ?_⟩
    have hmem : x n ∈ Set.Icc (-B_x) B_x := abs_le.mp (hB_x n)
    have hle : |scaledGenerator h α G (x n)| ≤ M := hM ⟨x n, hmem, rfl⟩
    exact hle.trans (le_max_left _ _)
  exact ⟨orbit_cycleEqs_of_tendsto_residue hl hx_traj (hU0 0 le_rfl) hU_abs_zero hG_cont hx_lim
      M_g hM_g.2,
    orbit_sum_zero_of_tendsto_residue hl hx_traj (hU0 0 le_rfl) hU_diff hU_nonneg hG_cont hx_lim
      B_x M_g hB_x hM_g⟩

end Papers.arxiv_2303_02501
