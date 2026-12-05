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

public import Papers.arxiv_2303_02501.AsymptoticCycles
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Tactic

/-!
# Period-Doubling Bifurcation Matrix and Bifurcation Point Equations

Formalizes the bifurcation matrix, linear half-cycle system, and period-$2^{n-1}$ to
period-$2^n$ bifurcation theorem from Section 3 of `arXiv:2303.02501v1`:

* `bifurcationMatrix`: the $2^{n-1} \times 2^{n-1}$ matrix
  $A_{i, j} = \frac{dG^0}{dx}(x_j) \sum_{m=i}^{i + 2^{n-1} - 1} S_{m - j + 1, 2^n} + \delta_{i,
  j}$, together with its explicit $n = 1$ determinant formula
  `bifurcationMatrix_one` and vanishing-sum variant `bifurcationMatrix_one_eq_one_sub`.
* `halfCycle_secant_mulVec_eq_zero`, `det_bifurcationMatrix_eq_zero_of_mulVec`: exact secant
  linear system and determinant vanishing criterion.
* `bifurcationPoint_eqs`: rigorous version of the bifurcation-point theorem,
  deriving both the $2^{n-1}$-cycle equations and $\det(A) = 0$ at any accumulation point of a
  split asymptotic period-$2^n$ branch $(K_m, y_m) \to (K_*, x_*)$, together with the
  contrapositive non-bifurcation criterion `no_periodDoubling_bifurcation_of_det_ne_zero`.

## Source correspondence

* `BifurcationsCSMar.tex` (, `arXiv:2303.02501v1`):
  - , : `halfCycle_secant_mulVec_eq_zero`.
  - , , : `bifurcationMatrix`,
    `det_bifurcationMatrix_eq_zero_of_mulVec`.
  - , , , ,
    : `bifurcationPoint_eqs`.

## Formalization Notes

Theorem  inherits the cycle-coefficient identity
($\sum_{r=1}^{2^n} S_{r, 2^n} = 0$) through , which requires
$\lim_{k \to \infty} U(k) = 0$ in addition to $U \in \mathbb{D}^0(\mathbb{N}_1)$ and $U(k) = 0$
for $k \le 0$. `bifurcationPoint_eqs` states this sharpened kernel hypothesis together with
$C^1$ local regularity near $(K_*, x_{*, j})$ (`README.md#formalization-notes`).
-/

public section

open Filter Topology
open scoped Matrix

namespace Papers.arxiv_2303_02501

private lemma tendsto_sum_finset {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℝ} {L : ι → ℝ}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (L i))) :
    Tendsto (fun m ↦ ∑ i ∈ s, f i m) atTop (𝓝 (∑ i ∈ s, L i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-! ### Bifurcation Matrix and Linear System -/

/-- The $2^{n-1} \times 2^{n-1}$ bifurcation matrix $A$:
$A_{i, j} = \frac{dG^0}{dx}(x_{j+1}) \sum_{m=i+1}^{i+2^{n-1}} S_{m - j, 2^n} + \delta_{i, j}$
(indexing `i, j : Fin (2 ^ (n - 1))` corresponding to $1$-based indices $i + 1, j + 1$). -/
noncomputable def bifurcationMatrix (h α : ℝ) (G : ℝ → ℝ) (U : ℤ → ℝ) (n : ℕ)
    (x : ℕ → ℝ) : Matrix (Fin (2 ^ (n - 1))) (Fin (2 ^ (n - 1))) ℝ :=
  Matrix.of fun i j ↦
    deriv (scaledGenerator h α G) (x (j.1 + 1)) *
      (∑ m ∈ Finset.Ico (α := ℕ) (i.1 + 1) (i.1 + 1 + 2 ^ (n - 1)),
        periodicCycleCoeff U (2 ^ n) ((m : ℤ) - ((j.1 + 1 : ℕ) : ℤ) + 1)) +
      if i = j then 1 else 0

/-- Definitional unfolding of `bifurcationMatrix`. -/
theorem bifurcationMatrix_def (h α : ℝ) (G : ℝ → ℝ) (U : ℤ → ℝ) (n : ℕ) (x : ℕ → ℝ) :
    bifurcationMatrix h α G U n x =
      Matrix.of fun i j ↦
        deriv (scaledGenerator h α G) (x (j.1 + 1)) *
          (∑ m ∈ Finset.Ico (α := ℕ) (i.1 + 1) (i.1 + 1 + 2 ^ (n - 1)),
            periodicCycleCoeff U (2 ^ n) ((m : ℤ) - ((j.1 + 1 : ℕ) : ℤ) + 1)) +
          if i = j then 1 else 0 := by
  rfl

/-- Entrywise evaluation of `bifurcationMatrix`. -/
@[simp, grind =]
theorem bifurcationMatrix_apply (h α : ℝ) (G : ℝ → ℝ) (U : ℤ → ℝ) (n : ℕ) (x : ℕ → ℝ)
    (i j : Fin (2 ^ (n - 1))) :
    bifurcationMatrix h α G U n x i j =
      deriv (scaledGenerator h α G) (x (j.1 + 1)) *
        (∑ m ∈ Finset.Ico (α := ℕ) (i.1 + 1) (i.1 + 1 + 2 ^ (n - 1)),
          periodicCycleCoeff U (2 ^ n) ((m : ℤ) - ((j.1 + 1 : ℕ) : ℤ) + 1)) +
        if i = j then 1 else 0 := by
  rfl

/-- Exact derivative of `scaledGenerator h α G` whenever `G` has derivative `d` at `y`. -/
theorem deriv_scaledGenerator_eq {h α : ℝ} {G : ℝ → ℝ} {d y : ℝ} (hG : HasDerivAt G d y) :
    deriv (scaledGenerator h α G) y = h ^ α * d / Real.Gamma α := by
  have heq : scaledGenerator h α G = fun z ↦ (h ^ α / Real.Gamma α) * G z := by
    ext z; rw [scaledGenerator_apply]; ring
  have hderiv : HasDerivAt (scaledGenerator h α G) ((h ^ α / Real.Gamma α) * d) y := by
    rw [heq]; exact hG.const_mul (h ^ α / Real.Gamma α)
  rw [hderiv.deriv]; ring

/-- Explicit determinant of `bifurcationMatrix` at $n = 1$ (period-$1$ to period-$2$ bifurcation):
$\det(A) = \frac{dG^0}{dx}(x_1) S_{1, 2} + 1$. -/
theorem bifurcationMatrix_one (h α : ℝ) (G : ℝ → ℝ) (U : ℤ → ℝ) (x : ℕ → ℝ) :
    (bifurcationMatrix h α G U 1 x).det =
      deriv (scaledGenerator h α G) (x 1) * cycleCoeff U 2 0 + 1 := by
  rw [Matrix.det_fin_one, bifurcationMatrix_apply]
  have hIco : Finset.Ico (α := ℕ) (0 + 1) (0 + 1 + 2 ^ (1 - 1)) = {1} := by norm_num
  rw [Fin.val_zero, hIco, Finset.sum_singleton]
  simp only [↓reduceIte, zero_add]
  have hS : periodicCycleCoeff U (2 ^ 1) (((1 : ℕ) : ℤ) - ((1 : ℕ) : ℤ) + 1) =
      cycleCoeff U 2 0 := by
    rw [pow_one, Nat.cast_one, sub_self, zero_add]
    simpa using periodicCycleCoeff_of_lt U (l := 2) (j := 0) (by norm_num)
  rw [hS]

/-- At $n = 1$, when $U \in \mathbb{D}^0(\mathbb{N}_1)$ with $U(0) = 0$ and
$\lim_{k\to\infty} U(k) = 0$, $\det(A) = 1 - \frac{dG^0}{dx}(x_1) S_{2, 2}$. -/
theorem bifurcationMatrix_one_eq_one_sub (h α : ℝ) (G : ℝ → ℝ) {U : ℤ → ℝ}
    (hU_diff : isDivergentDiffSpace 0 U) (hU0 : U 0 = 0)
    (hU_lim : Tendsto (fun k : ℕ ↦ U (k : ℤ)) atTop (𝓝 0)) (x : ℕ → ℝ) :
    (bifurcationMatrix h α G U 1 x).det =
      1 - deriv (scaledGenerator h α G) (x 1) * cycleCoeff U 2 1 := by
  have hU_abs : Summable (fun m : ℕ ↦ |U ((m : ℤ) + 2) - U ((m : ℤ) + 1)|) :=
    (summable_abs_fwdDiff_of_isDivergentDiffSpace hU_diff).congr fun m ↦ by
      change |U (((m : ℤ) + 1) + 1) - U ((m : ℤ) + 1)| = _
      rw [add_assoc]
      norm_num
  have hsum := sum_cycleCoeff_eq_zero_of_tendsto_zero hU_abs (l := 2) (by norm_num) hU0 hU_lim
  rw [Finset.sum_range_succ, Finset.sum_range_one] at hsum
  have hS0 : cycleCoeff U 2 0 = -cycleCoeff U 2 1 := eq_neg_of_add_eq_zero_left hsum
  rw [bifurcationMatrix_one, hS0]
  ring

/-- **Determinant vanishing criterion**: if `bifurcationMatrix`
annihilates a nonzero vector `v : Fin (2 ^ (n - 1)) → ℝ`, then its determinant vanishes. -/
theorem det_bifurcationMatrix_eq_zero_of_mulVec (h α : ℝ) (G : ℝ → ℝ) (U : ℤ → ℝ) (n : ℕ)
    (x : ℕ → ℝ) {v : Fin (2 ^ (n - 1)) → ℝ} (hv_ne : v ≠ 0)
    (hv_eq : bifurcationMatrix h α G U n x *ᵥ v = 0) :
    (bifurcationMatrix h α G U n x).det = 0 :=
  Matrix.exists_mulVec_eq_zero_iff.mp ⟨v, hv_ne, hv_eq⟩

/-- **Exact half-cycle secant linear system** ( via ): on any
asymptotic period-$2^n$ cycle `y` (`1 ≤ n`) with $U(k) = 0$ ($k \le 0$),
$U \in \mathbb{D}^0(\mathbb{N}_1)$, and $U(k) \to 0$, for any secant slopes `d` satisfying
$G^0(y_{j+2^{n-1}}) - G^0(y_j) = d_j (y_{j+2^{n-1}} - y_j)$, the half-cycle difference vector
$v_i = y_{i+2^{n-1}} - y_i$ lies in the kernel of the secant matrix. -/
theorem halfCycle_secant_mulVec_eq_zero {h α : ℝ} {G : ℝ → ℝ} {U : ℤ → ℝ} {n : ℕ}
    (hn : 1 ≤ n) (hU0 : U 0 = 0) (hU_diff : isDivergentDiffSpace 0 U)
    (hU_lim : Tendsto (fun k : ℕ ↦ U (k : ℤ)) atTop (𝓝 0)) {y : ℕ → ℝ}
    (hy : IsAsymptoticPeriodPoint h α G U (2 ^ n) y)
    {d : Fin (2 ^ (n - 1)) → ℝ}
    (hd : ∀ j : Fin (2 ^ (n - 1)),
      scaledGenerator h α G (y (j.1 + 1 + 2 ^ (n - 1))) -
        scaledGenerator h α G (y (j.1 + 1)) =
        d j * (y (j.1 + 1 + 2 ^ (n - 1)) - y (j.1 + 1))) :
    let v : Fin (2 ^ (n - 1)) → ℝ := fun i ↦ y (i.1 + 1 + 2 ^ (n - 1)) - y (i.1 + 1)
    (Matrix.of fun i j : Fin (2 ^ (n - 1)) ↦
      d j * (∑ m ∈ Finset.Ico (α := ℕ) (i.1 + 1) (i.1 + 1 + 2 ^ (n - 1)),
        periodicCycleCoeff U (2 ^ n) ((m : ℤ) - ((j.1 + 1 : ℕ) : ℤ) + 1)) +
        if i = j then 1 else 0) *ᵥ v = 0 := by
  intro v
  ext i
  rw [Pi.zero_apply]
  change (∑ j : Fin (2 ^ (n - 1)),
      (d j * (∑ m ∈ Finset.Ico (α := ℕ) (i.1 + 1) (i.1 + 1 + 2 ^ (n - 1)),
        periodicCycleCoeff U (2 ^ n) ((m : ℤ) - ((j.1 + 1 : ℕ) : ℤ) + 1)) +
        if i = j then 1 else 0) * v j) = 0
  have hS_sum : ∑ r ∈ Finset.Icc (1 : ℤ) (2 ^ n : ℤ), periodicCycleCoeff U (2 ^ n) r = 0 := by
    have := sum_periodicCycleCoeff_eq_zero_of_tendsto_zero hU_diff (Nat.two_pow_pos n) hU0 hU_lim
    simpa using this
  have hcyc : IsCycleEqs (periodicCycleCoeff U (2 ^ n)) (fun j ↦ scaledGenerator h α G (y j)) y
      (2 ^ n) :=
    (isAsymptoticPeriodPoint_iff h α G U (2 ^ n) y).mp hy |>.1
  have hshort := diff_halfCycle_eq_short_of_sum_eq_zero (periodicCycleCoeff U (2 ^ n))
    (fun j ↦ scaledGenerator h α G (y j)) y (periodicCycleCoeff_add U (2 ^ n)) hn
    (by omega : 1 ≤ i.1 + 1) (by omega : i.1 + 1 ≤ 2 ^ (n - 1)) hcyc hS_sum
  have hbij :
      ∑ j ∈ Finset.Icc 1 (2 ^ (n - 1)),
        (scaledGenerator h α G (y j) - scaledGenerator h α G (y (2 ^ (n - 1) + j))) *
          ∑ m ∈ Finset.Ico (i.1 + 1) (i.1 + 1 + 2 ^ (n - 1)),
            periodicCycleCoeff U (2 ^ n) ((m : ℤ) - (j : ℤ) + 1) =
        -∑ j : Fin (2 ^ (n - 1)),
          d j * (∑ m ∈ Finset.Ico (i.1 + 1) (i.1 + 1 + 2 ^ (n - 1)),
            periodicCycleCoeff U (2 ^ n) ((m : ℤ) - ((j.1 + 1 : ℕ) : ℤ) + 1)) * v j := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_bij (fun j hj ↦ ⟨j - 1, by rw [Finset.mem_Icc] at hj; omega⟩)
      (fun _ _ ↦ Finset.mem_univ _) (fun j₁ hj₁ j₂ hj₂ h ↦ ?_) (fun j _ ↦ ?_) (fun j hj ↦ ?_)
    · rw [Finset.mem_Icc] at hj₁ hj₂; simp only [Fin.mk.injEq] at h; omega
    · exact ⟨j.1 + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, Fin.ext (by simp)⟩
    · rw [Finset.mem_Icc] at hj
      dsimp only
      have hj_eq : j - 1 + 1 = j := by omega
      have hcomm : 2 ^ (n - 1) + j = j + 2 ^ (n - 1) := by omega
      have hsec := hd ⟨j - 1, by omega⟩
      dsimp only at hsec
      rw [hj_eq] at hsec
      have hv_def : v ⟨j - 1, by omega⟩ = y (j + 2 ^ (n - 1)) - y j := by
        dsimp only [v]
        rw [hj_eq]
      have hsum_idx : ((j - 1 + 1 : ℕ) : ℤ) = (j : ℤ) := by rw [hj_eq]
      rw [hcomm, hsum_idx, hv_def,
        show scaledGenerator h α G (y j) - scaledGenerator h α G (y (j + 2 ^ (n - 1))) =
          -(scaledGenerator h α G (y (j + 2 ^ (n - 1))) - scaledGenerator h α G (y j)) by ring,
        hsec]
      ring
  have hvi : (∑ j : Fin (2 ^ (n - 1)), (if i = j then (1 : ℝ) else 0) * v j) = v i := by
    simp
  have hsplit :
      (∑ j : Fin (2 ^ (n - 1)),
        (d j * (∑ m ∈ Finset.Ico (i.1 + 1) (i.1 + 1 + 2 ^ (n - 1)),
          periodicCycleCoeff U (2 ^ n) ((m : ℤ) - ((j.1 + 1 : ℕ) : ℤ) + 1)) +
          if i = j then 1 else 0) * v j) =
      (∑ j : Fin (2 ^ (n - 1)),
        d j * (∑ m ∈ Finset.Ico (i.1 + 1) (i.1 + 1 + 2 ^ (n - 1)),
          periodicCycleCoeff U (2 ^ n) ((m : ℤ) - ((j.1 + 1 : ℕ) : ℤ) + 1)) * v j) + v i := by
    simp_rw [add_mul, Finset.sum_add_distrib, hvi]
  rw [hsplit]
  dsimp only [v]
  rw [hshort, hbij]
  ring

/-! ### Theorem 1: Bifurcation Point System -/

private lemma exists_secant_point_and_slope {G : ℝ → ℝ} {x₀ r a b : ℝ}
    (ha : |a - x₀| < r) (hb : |b - x₀| < r)
    (hdiff : ∀ y, |y - x₀| < r → DifferentiableAt ℝ G y) :
    ∃ c : ℝ, |c - x₀| < r ∧ |c - x₀| ≤ max |a - x₀| |b - x₀| ∧
      G b - G a = deriv G c * (b - a) := by
  have hmem_Icc : ∀ u v y : ℝ, |u - x₀| < r → |v - x₀| < r → y ∈ Set.Icc u v →
      |y - x₀| ≤ max |u - x₀| |v - x₀| := by
    intro u v y _ _ hy
    have h1 : -(max |u - x₀| |v - x₀|) ≤ u - x₀ :=
      neg_le.mp ((neg_le_abs (u - x₀)).trans (le_max_left _ _))
    have h2 : v - x₀ ≤ max |u - x₀| |v - x₀| := (le_abs_self _).trans (le_max_right _ _)
    exact abs_le.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩
  rcases lt_trichotomy a b with hab | rfl | hba
  · have hcont : ContinuousOn G (Set.Icc a b) := fun y hy ↦
      (hdiff y ((hmem_Icc a b y ha hb hy).trans_lt (max_lt ha hb))).continuousAt.continuousWithinAt
    have hderiv : ∀ y ∈ Set.Ioo a b, HasDerivAt G (deriv G y) y := fun y hy ↦
      (hdiff y ((hmem_Icc a b y ha hb ⟨hy.1.le, hy.2.le⟩).trans_lt (max_lt ha hb))).hasDerivAt
    obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope G (deriv G) hab hcont hderiv
    have hc_le : |c - x₀| ≤ max |a - x₀| |b - x₀| :=
      hmem_Icc a b c ha hb ⟨hc_mem.1.le, hc_mem.2.le⟩
    refine ⟨c, hc_le.trans_lt (max_lt ha hb), hc_le, ?_⟩
    have hne : b - a ≠ 0 := sub_ne_zero.mpr hab.ne'
    exact ((eq_div_iff hne).mp hc_eq).symm
  · exact ⟨a, ha, le_max_left _ _, by ring⟩
  · have hcont : ContinuousOn G (Set.Icc b a) := fun y hy ↦
      (hdiff y ((hmem_Icc b a y hb ha hy).trans_lt (max_lt hb ha))).continuousAt.continuousWithinAt
    have hderiv : ∀ y ∈ Set.Ioo b a, HasDerivAt G (deriv G y) y := fun y hy ↦
      (hdiff y ((hmem_Icc b a y hb ha ⟨hy.1.le, hy.2.le⟩).trans_lt (max_lt hb ha))).hasDerivAt
    obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope G (deriv G) hba hcont hderiv
    have hc_le : |c - x₀| ≤ max |a - x₀| |b - x₀| := by
      rw [max_comm]
      exact hmem_Icc b a c hb ha ⟨hc_mem.1.le, hc_mem.2.le⟩
    refine ⟨c, hc_le.trans_lt (max_lt ha hb), hc_le, ?_⟩
    have hne : a - b ≠ 0 := sub_ne_zero.mpr hba.ne'
    have hmul : G a - G b = deriv G c * (a - b) := ((eq_div_iff hne).mp hc_eq).symm
    linarith

private lemma limit_cycleEqs_of_split_branch {h α : ℝ} {G : ℝ → ℝ → ℝ} {U : ℤ → ℝ} {n : ℕ}
    (hn : 1 ≤ n) (hU_diff : isDivergentDiffSpace 0 U)
    {K_seq : ℕ → ℝ} {y_seq : ℕ → ℕ → ℝ} {K₀ : ℝ} {x₀ : ℕ → ℝ}
    (hK_lim : Tendsto K_seq atTop (𝓝 K₀))
    (hG_cont : ∀ j ∈ Finset.Icc 1 (2 ^ (n - 1)),
      ContinuousAt (Function.uncurry G) (K₀, x₀ j))
    (hy_per : ∀ m : ℕ, IsAsymptoticPeriodPoint h α (G (K_seq m)) U (2 ^ n) (y_seq m))
    (hy_lim_lo : ∀ j ∈ Finset.Icc 1 (2 ^ (n - 1)),
      Tendsto (fun m ↦ y_seq m j) atTop (𝓝 (x₀ j)))
    (hy_lim_hi : ∀ j ∈ Finset.Icc 1 (2 ^ (n - 1)),
      Tendsto (fun m ↦ y_seq m (j + 2 ^ (n - 1))) atTop (𝓝 (x₀ j))) :
    IsAsymptoticPeriodPoint h α (G K₀) U (2 ^ (n - 1)) x₀ := by
  have hU_abs := abs_fwdDiff_summable_of_isDivergentDiffSpace hU_diff
  have hpow : 2 ^ n = 2 * 2 ^ (n - 1) := by
    have hsub : n = (n - 1) + 1 := (Nat.sub_add_cancel hn).symm
    conv_lhs => rw [hsub, pow_succ, mul_comm]
  have hpow_add : 2 ^ n = 2 ^ (n - 1) + 2 ^ (n - 1) := by omega
  have hpart : Finset.Icc 1 (2 ^ n) =
      Finset.Icc 1 (2 ^ (n - 1)) ∪ Finset.Icc (2 ^ (n - 1) + 1) (2 ^ n) := by
    ext r; simp only [Finset.mem_union, Finset.mem_Icc]; omega
  have hdisj : Disjoint (Finset.Icc 1 (2 ^ (n - 1))) (Finset.Icc (2 ^ (n - 1) + 1) (2 ^ n)) := by
    rw [Finset.disjoint_left]; intro r h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega
  have hG0_tend : ∀ j ∈ Finset.Icc 1 (2 ^ (n - 1)),
      Tendsto (fun m ↦ scaledGenerator h α (G (K_seq m)) (y_seq m j)) atTop
        (𝓝 (scaledGenerator h α (G K₀) (x₀ j))) ∧
      Tendsto (fun m ↦ scaledGenerator h α (G (K_seq m)) (y_seq m (j + 2 ^ (n - 1)))) atTop
        (𝓝 (scaledGenerator h α (G K₀) (x₀ j))) := by
    intro j hj
    have hc : Continuous (fun z : ℝ ↦ h ^ α * z / Real.Gamma α) :=
      (continuous_const.mul continuous_id).div_const _
    have h1 := (hc.continuousAt.comp (hG_cont j hj)).tendsto.comp
      (hK_lim.prodMk_nhds (hy_lim_lo j hj))
    have h2 := (hc.continuousAt.comp (hG_cont j hj)).tendsto.comp
      (hK_lim.prodMk_nhds (hy_lim_hi j hj))
    exact ⟨by simpa [Function.comp_def, scaledGenerator_apply] using h1,
      by simpa [Function.comp_def, scaledGenerator_apply] using h2⟩
  rw [isAsymptoticPeriodPoint_iff]
  constructor
  · rw [isCycleEqs_iff]
    intro q hq1 hq_lt
    have hq_lt' : q < 2 ^ n := lt_of_lt_of_le hq_lt (by omega)
    have hlhs : Tendsto (fun m ↦ y_seq m (q + 1) - y_seq m q) atTop
        (𝓝 (x₀ (q + 1) - x₀ q)) :=
      (hy_lim_lo (q + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)).sub
        (hy_lim_lo q (Finset.mem_Icc.mpr ⟨hq1, hq_lt.le⟩))
    have hrhs_eq : ∀ m : ℕ, y_seq m (q + 1) - y_seq m q =
        ∑ r ∈ Finset.Icc 1 (2 ^ (n - 1)),
          (scaledGenerator h α (G (K_seq m)) (y_seq m r) *
              periodicCycleCoeff U (2 ^ n) ((q : ℤ) - (r : ℤ) + 1) +
            scaledGenerator h α (G (K_seq m)) (y_seq m (r + 2 ^ (n - 1))) *
              periodicCycleCoeff U (2 ^ n)
                ((q : ℤ) - (r : ℤ) + 1 - (2 ^ (n - 1) : ℤ))) := by
      intro m
      have hcyc := ((isCycleEqs_iff _ _ _ _).mp
        ((isAsymptoticPeriodPoint_iff _ _ _ _ _ _).mp (hy_per m)).1) q hq1 hq_lt'
      rw [hcyc, sum_cycleEqs_eq_sum_Icc (periodicCycleCoeff_add U (2 ^ n))
        (fun j ↦ scaledGenerator h α (G (K_seq m)) (y_seq m j)) hq1 hq_lt',
        hpart, Finset.sum_union hdisj, Finset.sum_add_distrib]
      congr 1
      refine Finset.sum_bij (fun r _ ↦ r - 2 ^ (n - 1)) (fun r hr ↦ ?_)
        (fun r₁ hr₁ r₂ hr₂ h ↦ ?_) (fun r hr ↦ ?_) (fun r hr ↦ ?_)
      · rw [Finset.mem_Icc] at hr ⊢; omega
      · rw [Finset.mem_Icc] at hr₁ hr₂; omega
      · rw [Finset.mem_Icc] at hr
        exact ⟨r + 2 ^ (n - 1), Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · rw [Finset.mem_Icc] at hr
        have hreq : (r - 2 ^ (n - 1)) + 2 ^ (n - 1) = r := by omega
        have hcast : (r : ℤ) = ((r - 2 ^ (n - 1) : ℕ) : ℤ) + (2 ^ (n - 1) : ℤ) := by
          exact_mod_cast hreq.symm
        rw [hreq]
        congr 1
        rw [hcast]
        ring_nf
    have hrhs_tend : Tendsto (fun m ↦ y_seq m (q + 1) - y_seq m q) atTop
        (𝓝 (∑ r ∈ Finset.Icc 1 (2 ^ (n - 1)),
          (scaledGenerator h α (G K₀) (x₀ r) *
              periodicCycleCoeff U (2 ^ n) ((q : ℤ) - (r : ℤ) + 1) +
            scaledGenerator h α (G K₀) (x₀ r) *
              periodicCycleCoeff U (2 ^ n)
                ((q : ℤ) - (r : ℤ) + 1 - (2 ^ (n - 1) : ℤ))))) := by
      simp_rw [hrhs_eq]
      refine tendsto_sum_finset _ fun r hr ↦ ?_
      have hG0r := hG0_tend r hr
      exact (hG0r.1.mul_const _).add (hG0r.2.mul_const _)
    have hlim_eq := tendsto_nhds_unique hlhs hrhs_tend
    have hcollapse :
        ∑ r ∈ Finset.Icc 1 (2 ^ (n - 1)),
          (scaledGenerator h α (G K₀) (x₀ r) *
              periodicCycleCoeff U (2 ^ n) ((q : ℤ) - (r : ℤ) + 1) +
            scaledGenerator h α (G K₀) (x₀ r) *
              periodicCycleCoeff U (2 ^ n)
                ((q : ℤ) - (r : ℤ) + 1 - (2 ^ (n - 1) : ℤ))) =
          ∑ r ∈ Finset.Icc 1 (2 ^ (n - 1)),
            scaledGenerator h α (G K₀) (x₀ r) *
              periodicCycleCoeff U (2 ^ (n - 1)) ((q : ℤ) - (r : ℤ) + 1) := by
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [← mul_add]
      congr 1
      have hper_dbl := periodicCycleCoeff_double_add hU_abs (Nat.two_pow_pos (n - 1))
        ((q : ℤ) - (r : ℤ) + 1 - (2 ^ (n - 1) : ℤ))
      rw [← hpow, show ((q : ℤ) - (r : ℤ) + 1 - (2 ^ (n - 1) : ℤ)) +
          ((2 ^ (n - 1) : ℕ) : ℤ) = (q : ℤ) - (r : ℤ) + 1 by push_cast; ring] at hper_dbl
      have hper_sub := periodicCycleCoeff_sub U (2 ^ (n - 1)) ((q : ℤ) - (r : ℤ) + 1)
      rw [← hper_sub]
      exact (hper_dbl.trans (add_comm _ _)).symm
    rw [hcollapse, ← sum_cycleEqs_eq_sum_Icc (periodicCycleCoeff_add U (2 ^ (n - 1)))
      (fun j ↦ scaledGenerator h α (G K₀) (x₀ j)) hq1 hq_lt] at hlim_eq
    exact hlim_eq
  · have hsum_m : ∀ m : ℕ,
        ∑ j ∈ Finset.Icc 1 (2 ^ (n - 1)), scaledGenerator h α (G (K_seq m)) (y_seq m j) +
          ∑ j ∈ Finset.Icc 1 (2 ^ (n - 1)),
            scaledGenerator h α (G (K_seq m)) (y_seq m (j + 2 ^ (n - 1))) = 0 := by
      intro m
      have hm := ((isAsymptoticPeriodPoint_iff _ _ _ _ _ _).mp (hy_per m)).2
      rw [hpart, Finset.sum_union hdisj] at hm
      have hhi : ∑ j ∈ Finset.Icc (2 ^ (n - 1) + 1) (2 ^ n),
          scaledGenerator h α (G (K_seq m)) (y_seq m j) =
          ∑ j ∈ Finset.Icc 1 (2 ^ (n - 1)),
            scaledGenerator h α (G (K_seq m)) (y_seq m (j + 2 ^ (n - 1))) := by
        refine Finset.sum_bij (fun j _ ↦ j - 2 ^ (n - 1)) (fun j hj ↦ ?_)
          (fun j₁ hj₁ j₂ hj₂ h ↦ ?_) (fun j hj ↦ ?_) (fun j hj ↦ ?_)
        · rw [Finset.mem_Icc] at hj ⊢; omega
        · rw [Finset.mem_Icc] at hj₁ hj₂; omega
        · rw [Finset.mem_Icc] at hj
          exact ⟨j + 2 ^ (n - 1), Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
        · rw [Finset.mem_Icc] at hj; rw [show j - 2 ^ (n - 1) + 2 ^ (n - 1) = j by omega]
      linarith
    have htend_add :
        Tendsto (fun m ↦
            ∑ j ∈ Finset.Icc 1 (2 ^ (n - 1)), scaledGenerator h α (G (K_seq m)) (y_seq m j) +
              ∑ j ∈ Finset.Icc 1 (2 ^ (n - 1)),
                scaledGenerator h α (G (K_seq m)) (y_seq m (j + 2 ^ (n - 1)))) atTop
          (𝓝 ((∑ j ∈ Finset.Icc 1 (2 ^ (n - 1)), scaledGenerator h α (G K₀) (x₀ j)) +
            ∑ j ∈ Finset.Icc 1 (2 ^ (n - 1)), scaledGenerator h α (G K₀) (x₀ j))) :=
      (tendsto_sum_finset _ fun j hj ↦ (hG0_tend j hj).1).add
        (tendsto_sum_finset _ fun j hj ↦ (hG0_tend j hj).2)
    have htend_zero :
        Tendsto (fun m ↦
            ∑ j ∈ Finset.Icc 1 (2 ^ (n - 1)), scaledGenerator h α (G (K_seq m)) (y_seq m j) +
              ∑ j ∈ Finset.Icc 1 (2 ^ (n - 1)),
                scaledGenerator h α (G (K_seq m)) (y_seq m (j + 2 ^ (n - 1)))) atTop (𝓝 0) :=
      tendsto_const_nhds.congr fun m ↦ (hsum_m m).symm
    have heq0 := tendsto_nhds_unique htend_add htend_zero
    linarith

/-- **Period-$2^{n-1}$ to period-$2^n$ bifurcation-point equations** (rigorous form of
, covering , , and
): if $n \ge 1$, the kernel $U$ vanishes at $0$, belongs to
$\mathbb{D}^0(\mathbb{N}_1)$, and satisfies $\lim_{k \to \infty} U(k) = 0$, the map family `G`
is locally $C^1$ near `(K₀, x₀ j)` for $1 \le j \le 2^{n-1}$, and `(K_seq, y_seq)` is a
split asymptotic period-$2^n$ branch converging to `(K₀, x₀)` (with both half-cycles converging
to `x₀`), then `x₀` satisfies the asymptotic period-$2^{n-1}$ equations at `K₀` and
`(bifurcationMatrix h α (G K₀) U n x₀).det = 0`. -/
theorem bifurcationPoint_eqs {h α : ℝ} {G : ℝ → ℝ → ℝ} {U : ℤ → ℝ} {n : ℕ}
    (hn : 1 ≤ n) (hU0 : U 0 = 0) (hU_diff : isDivergentDiffSpace 0 U)
    (hU_lim : Tendsto (fun k : ℕ ↦ U (k : ℤ)) atTop (𝓝 0))
    {K_seq : ℕ → ℝ} {y_seq : ℕ → ℕ → ℝ} {K₀ : ℝ} {x₀ : ℕ → ℝ}
    (hK_lim : Tendsto K_seq atTop (𝓝 K₀))
    (hG_cont : ∀ j ∈ Finset.Icc 1 (2 ^ (n - 1)),
      ContinuousAt (Function.uncurry G) (K₀, x₀ j))
    (hG_diff : ∃ r > 0, ∀ K, |K - K₀| < r → ∀ j ∈ Finset.Icc 1 (2 ^ (n - 1)),
      ∀ y, |y - x₀ j| < r → DifferentiableAt ℝ (G K) y)
    (hG_dcont : ∀ j ∈ Finset.Icc 1 (2 ^ (n - 1)),
      ContinuousAt (Function.uncurry fun K y ↦ deriv (G K) y) (K₀, x₀ j))
    (hy_per : ∀ m : ℕ, IsAsymptoticPeriodPoint h α (G (K_seq m)) U (2 ^ n) (y_seq m))
    (hy_split : ∀ m : ℕ,
      ∃ i ∈ Finset.Icc 1 (2 ^ (n - 1)), y_seq m (i + 2 ^ (n - 1)) ≠ y_seq m i)
    (hy_lim_lo : ∀ j ∈ Finset.Icc 1 (2 ^ (n - 1)),
      Tendsto (fun m ↦ y_seq m j) atTop (𝓝 (x₀ j)))
    (hy_lim_hi : ∀ j ∈ Finset.Icc 1 (2 ^ (n - 1)),
      Tendsto (fun m ↦ y_seq m (j + 2 ^ (n - 1))) atTop (𝓝 (x₀ j))) :
    IsAsymptoticPeriodPoint h α (G K₀) U (2 ^ (n - 1)) x₀ ∧
      (bifurcationMatrix h α (G K₀) U n x₀).det = 0 := by
  refine ⟨limit_cycleEqs_of_split_branch hn hU_diff hK_lim hG_cont hy_per hy_lim_lo hy_lim_hi, ?_⟩
  obtain ⟨r, hr_pos, hr_diff⟩ := hG_diff
  have hev_K : ∀ᶠ m in atTop, |K_seq m - K₀| < r := by
    simpa [Real.dist_eq] using (Metric.tendsto_atTop.mp hK_lim) r hr_pos
  have hev_lo : ∀ j ∈ Finset.Icc 1 (2 ^ (n - 1)),
      ∀ᶠ m in atTop, |y_seq m j - x₀ j| < r := fun j hj ↦ by
    simpa [Real.dist_eq] using (Metric.tendsto_atTop.mp (hy_lim_lo j hj)) r hr_pos
  have hev_hi : ∀ j ∈ Finset.Icc 1 (2 ^ (n - 1)),
      ∀ᶠ m in atTop, |y_seq m (j + 2 ^ (n - 1)) - x₀ j| < r := fun j hj ↦ by
    simpa [Real.dist_eq] using (Metric.tendsto_atTop.mp (hy_lim_hi j hj)) r hr_pos
  have hev_all : ∀ᶠ m in atTop,
      |K_seq m - K₀| < r ∧
        ∀ j : Fin (2 ^ (n - 1)),
          |y_seq m (j.1 + 1) - x₀ (j.1 + 1)| < r ∧
            |y_seq m (j.1 + 1 + 2 ^ (n - 1)) - x₀ (j.1 + 1)| < r := by
    refine hev_K.and (eventually_all.mpr fun j ↦ ?_)
    have hj : j.1 + 1 ∈ Finset.Icc 1 (2 ^ (n - 1)) := Finset.mem_Icc.mpr ⟨by omega, j.isLt⟩
    exact (hev_lo _ hj).and (hev_hi _ hj)
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp hev_all
  have hm_sec : ∀ k : ℕ, ∃ c : Fin (2 ^ (n - 1)) → ℝ,
      (∀ j : Fin (2 ^ (n - 1)),
        |c j - x₀ (j.1 + 1)| < r ∧
        |c j - x₀ (j.1 + 1)| ≤ max |y_seq (M₀ + k) (j.1 + 1) - x₀ (j.1 + 1)|
          |y_seq (M₀ + k) (j.1 + 1 + 2 ^ (n - 1)) - x₀ (j.1 + 1)| ∧
        scaledGenerator h α (G (K_seq (M₀ + k))) (y_seq (M₀ + k) (j.1 + 1 + 2 ^ (n - 1))) -
          scaledGenerator h α (G (K_seq (M₀ + k))) (y_seq (M₀ + k) (j.1 + 1)) =
          (h ^ α * deriv (G (K_seq (M₀ + k))) (c j) / Real.Gamma α) *
            (y_seq (M₀ + k) (j.1 + 1 + 2 ^ (n - 1)) - y_seq (M₀ + k) (j.1 + 1))) := by
    intro k
    have hk := hM₀ (M₀ + k) (Nat.le_add_right M₀ k)
    have hex_j : ∀ j : Fin (2 ^ (n - 1)), ∃ cj : ℝ,
        |cj - x₀ (j.1 + 1)| < r ∧
        |cj - x₀ (j.1 + 1)| ≤ max |y_seq (M₀ + k) (j.1 + 1) - x₀ (j.1 + 1)|
          |y_seq (M₀ + k) (j.1 + 1 + 2 ^ (n - 1)) - x₀ (j.1 + 1)| ∧
        scaledGenerator h α (G (K_seq (M₀ + k))) (y_seq (M₀ + k) (j.1 + 1 + 2 ^ (n - 1))) -
          scaledGenerator h α (G (K_seq (M₀ + k))) (y_seq (M₀ + k) (j.1 + 1)) =
          (h ^ α * deriv (G (K_seq (M₀ + k))) cj / Real.Gamma α) *
            (y_seq (M₀ + k) (j.1 + 1 + 2 ^ (n - 1)) - y_seq (M₀ + k) (j.1 + 1)) := by
      intro j
      have hj : j.1 + 1 ∈ Finset.Icc 1 (2 ^ (n - 1)) := Finset.mem_Icc.mpr ⟨by omega, j.isLt⟩
      obtain ⟨cj, hcr, hcle, hslope⟩ := exists_secant_point_and_slope
        (hk.2 j).1 (hk.2 j).2 (fun y hy ↦ hr_diff _ hk.1 _ hj y hy)
      refine ⟨cj, hcr, hcle, ?_⟩
      simp only [scaledGenerator_apply]
      rw [show h ^ α * G (K_seq (M₀ + k)) (y_seq (M₀ + k) (j.1 + 1 + 2 ^ (n - 1))) / Real.Gamma α -
          h ^ α * G (K_seq (M₀ + k)) (y_seq (M₀ + k) (j.1 + 1)) / Real.Gamma α =
          (h ^ α / Real.Gamma α) *
            (G (K_seq (M₀ + k)) (y_seq (M₀ + k) (j.1 + 1 + 2 ^ (n - 1))) -
              G (K_seq (M₀ + k)) (y_seq (M₀ + k) (j.1 + 1))) by ring,
        hslope]
      ring
    exact ⟨fun j ↦ (hex_j j).choose, fun j ↦ (hex_j j).choose_spec⟩
  choose c hc_spec using hm_sec
  let d : ℕ → Fin (2 ^ (n - 1)) → ℝ := fun k j ↦
    h ^ α * deriv (G (K_seq (M₀ + k))) (c k j) / Real.Gamma α
  let M_sec : ℕ → Matrix (Fin (2 ^ (n - 1))) (Fin (2 ^ (n - 1))) ℝ := fun k ↦
    Matrix.of fun i j ↦
      d k j * (∑ m ∈ Finset.Ico (α := ℕ) (i.1 + 1) (i.1 + 1 + 2 ^ (n - 1)),
        periodicCycleCoeff U (2 ^ n) ((m : ℤ) - ((j.1 + 1 : ℕ) : ℤ) + 1)) +
        if i = j then 1 else 0
  let v : ℕ → Fin (2 ^ (n - 1)) → ℝ := fun k i ↦
    y_seq (M₀ + k) (i.1 + 1 + 2 ^ (n - 1)) - y_seq (M₀ + k) (i.1 + 1)
  let norm_v : ℕ → ℝ := fun k ↦ ∑ i : Fin (2 ^ (n - 1)), |v k i|
  let w : ℕ → Fin (2 ^ (n - 1)) → ℝ := fun k i ↦ v k i / norm_v k
  have hnorm_pos : ∀ k : ℕ, 0 < norm_v k := by
    intro k
    obtain ⟨i₀, hi₀_mem, hi₀_ne⟩ := hy_split (M₀ + k)
    rw [Finset.mem_Icc] at hi₀_mem
    let idx : Fin (2 ^ (n - 1)) := ⟨i₀ - 1, by omega⟩
    have hv_ne : |v k idx| ≠ 0 := by
      dsimp only [v, idx]
      rw [show i₀ - 1 + 1 = i₀ by omega]
      exact abs_ne_zero.mpr (sub_ne_zero.mpr hi₀_ne)
    have hpos_idx : 0 < |v k idx| := lt_of_le_of_ne (abs_nonneg _) hv_ne.symm
    have hle : |v k idx| ≤ norm_v k :=
      Finset.single_le_sum (f := fun i ↦ |v k i|) (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ idx)
    exact lt_of_lt_of_le hpos_idx hle
  have hw_norm : ∀ k : ℕ, ∑ i : Fin (2 ^ (n - 1)), |w k i| = 1 := by
    intro k
    have hN : 0 < norm_v k := hnorm_pos k
    have hterm : ∀ i : Fin (2 ^ (n - 1)), |w k i| = |v k i| / norm_v k := fun i ↦ by
      dsimp only [w]
      rw [abs_div, abs_of_pos hN]
    simp_rw [hterm, ← Finset.sum_div]
    exact div_self hN.ne'
  have hw_box : ∀ k : ℕ, w k ∈ Set.univ.pi (fun _ : Fin (2 ^ (n - 1)) ↦ Set.Icc (-1 : ℝ) 1) := by
    intro k i _
    have hle : |w k i| ≤ 1 := by
      calc |w k i| ≤ ∑ j : Fin (2 ^ (n - 1)), |w k j| :=
            Finset.single_le_sum (f := fun j ↦ |w k j|) (fun _ _ ↦ abs_nonneg _)
              (Finset.mem_univ i)
        _ = 1 := hw_norm k
    exact abs_le.mp hle
  have hsec_mul_w : ∀ k : ℕ, M_sec k *ᵥ w k = 0 := by
    intro k
    have hmul_v := halfCycle_secant_mulVec_eq_zero hn hU0 hU_diff hU_lim (hy_per (M₀ + k))
      (fun j ↦ (hc_spec k j).2.2)
    ext i
    rw [Pi.zero_apply]
    change (∑ j : Fin (2 ^ (n - 1)), M_sec k i j * w k j) = 0
    have hvi : (M_sec k *ᵥ v k) i = 0 := by
      have hi_eq := congrFun hmul_v i
      simpa [M_sec, v, Matrix.mulVec_apply] using hi_eq
    have hvi_sum : (∑ j : Fin (2 ^ (n - 1)), M_sec k i j * v k j) = 0 := hvi
    have heq : (∑ j : Fin (2 ^ (n - 1)), M_sec k i j * w k j) =
        (∑ j : Fin (2 ^ (n - 1)), M_sec k i j * v k j) / norm_v k := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp only [w]
      ring
    rw [heq, hvi_sum, zero_div]
  have hK_box_compact :
      IsCompact (Set.univ.pi (fun _ : Fin (2 ^ (n - 1)) ↦ Set.Icc (-1 : ℝ) 1)) :=
    isCompact_univ_pi fun _ ↦ isCompact_Icc
  obtain ⟨w₀, _, φ, hφ_mono, hφ_tend⟩ := hK_box_compact.tendsto_subseq hw_box
  have hw₀_ne : w₀ ≠ 0 := by
    intro hw₀_zero
    have hw_coord : ∀ i : Fin (2 ^ (n - 1)),
        Tendsto (fun m ↦ |w (φ m) i|) atTop (𝓝 |w₀ i|) := fun i ↦
      ((tendsto_pi_nhds.mp hφ_tend) i).abs
    have hsum_tend : Tendsto (fun m ↦ ∑ i : Fin (2 ^ (n - 1)), |w (φ m) i|) atTop
        (𝓝 (∑ i : Fin (2 ^ (n - 1)), |w₀ i|)) :=
      tendsto_sum_finset _ fun i _ ↦ hw_coord i
    have hconst : Tendsto (fun m ↦ ∑ i : Fin (2 ^ (n - 1)), |w (φ m) i|) atTop (𝓝 1) :=
      tendsto_const_nhds.congr fun m ↦ (hw_norm (φ m)).symm
    have heq1 : ∑ i : Fin (2 ^ (n - 1)), |w₀ i| = 1 := tendsto_nhds_unique hsum_tend hconst
    simp [hw₀_zero] at heq1
  have hc_tend : ∀ j : Fin (2 ^ (n - 1)),
      Tendsto (fun m ↦ c (φ m) j) atTop (𝓝 (x₀ (j.1 + 1))) := by
    intro j
    have hj : j.1 + 1 ∈ Finset.Icc 1 (2 ^ (n - 1)) := Finset.mem_Icc.mpr ⟨by omega, j.isLt⟩
    have h_shift : Tendsto (fun k ↦ M₀ + k) atTop atTop :=
      tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun k hk ↦ by omega⟩
    have h_lo := ((hy_lim_lo _ hj).comp h_shift).comp hφ_mono.tendsto_atTop
    have h_hi := ((hy_lim_hi _ hj).comp h_shift).comp hφ_mono.tendsto_atTop
    have h_max : Tendsto (fun m ↦ max |y_seq (M₀ + φ m) (j.1 + 1) - x₀ (j.1 + 1)|
        |y_seq (M₀ + φ m) (j.1 + 1 + 2 ^ (n - 1)) - x₀ (j.1 + 1)|) atTop (𝓝 0) := by
      have h1 : Tendsto (fun m ↦ |y_seq (M₀ + φ m) (j.1 + 1) - x₀ (j.1 + 1)|) atTop (𝓝 0) := by
        simpa [Function.comp_def, sub_self, abs_zero] using (h_lo.sub_const (x₀ (j.1 + 1))).abs
      have h2 : Tendsto (fun m ↦ |y_seq (M₀ + φ m) (j.1 + 1 + 2 ^ (n - 1)) - x₀ (j.1 + 1)|)
          atTop (𝓝 0) := by
        simpa [Function.comp_def, sub_self, abs_zero] using (h_hi.sub_const (x₀ (j.1 + 1))).abs
      simpa using h1.max h2
    have hnorm_zero : Tendsto (fun m ↦ ‖c (φ m) j - x₀ (j.1 + 1)‖) atTop (𝓝 0) :=
      squeeze_zero (fun _ ↦ norm_nonneg _)
        (fun m ↦ by simpa [Real.norm_eq_abs] using (hc_spec (φ m) j).2.1) h_max
    exact tendsto_iff_norm_sub_tendsto_zero.mpr hnorm_zero
  have hd_tend : ∀ j : Fin (2 ^ (n - 1)),
      Tendsto (fun m ↦ d (φ m) j) atTop
        (𝓝 (deriv (scaledGenerator h α (G K₀)) (x₀ (j.1 + 1)))) := by
    intro j
    have hj : j.1 + 1 ∈ Finset.Icc 1 (2 ^ (n - 1)) := Finset.mem_Icc.mpr ⟨by omega, j.isLt⟩
    have hdiff0 : DifferentiableAt ℝ (G K₀) (x₀ (j.1 + 1)) :=
      hr_diff K₀ (by simpa [sub_self, abs_zero] using hr_pos) _ hj (x₀ (j.1 + 1))
        (by simpa [sub_self, abs_zero] using hr_pos)
    have h_shift : Tendsto (fun k ↦ M₀ + k) atTop atTop :=
      tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun k hk ↦ by omega⟩
    have hK_sub : Tendsto (fun m ↦ K_seq (M₀ + φ m)) atTop (𝓝 K₀) :=
      (hK_lim.comp h_shift).comp hφ_mono.tendsto_atTop
    have hderiv_sub : Tendsto (fun m ↦ deriv (G (K_seq (M₀ + φ m))) (c (φ m) j)) atTop
        (𝓝 (deriv (G K₀) (x₀ (j.1 + 1)))) :=
      (hG_dcont _ hj).tendsto.comp (hK_sub.prodMk_nhds (hc_tend j))
    have heq_deriv : deriv (scaledGenerator h α (G K₀)) (x₀ (j.1 + 1)) =
        h ^ α * deriv (G K₀) (x₀ (j.1 + 1)) / Real.Gamma α :=
      deriv_scaledGenerator_eq hdiff0.hasDerivAt
    rw [heq_deriv]
    exact (hderiv_sub.const_mul (h ^ α)).div_const (Real.Gamma α)
  have hmul_zero : bifurcationMatrix h α (G K₀) U n x₀ *ᵥ w₀ = 0 := by
    ext i
    rw [Pi.zero_apply]
    change (∑ j : Fin (2 ^ (n - 1)), bifurcationMatrix h α (G K₀) U n x₀ i j * w₀ j) = 0
    have hcoord_tend : Tendsto (fun m ↦ ∑ j : Fin (2 ^ (n - 1)), M_sec (φ m) i j * w (φ m) j)
        atTop (𝓝 (∑ j : Fin (2 ^ (n - 1)),
          bifurcationMatrix h α (G K₀) U n x₀ i j * w₀ j)) := by
      refine tendsto_sum_finset _ fun j _ ↦ ?_
      have hM_tend : Tendsto (fun m ↦ M_sec (φ m) i j) atTop
          (𝓝 (bifurcationMatrix h α (G K₀) U n x₀ i j)) := by
        dsimp only [M_sec]
        rw [bifurcationMatrix_apply]
        exact ((hd_tend j).mul_const _).add_const _
      exact hM_tend.mul ((tendsto_pi_nhds.mp hφ_tend) j)
    have hconst : Tendsto (fun m ↦ ∑ j : Fin (2 ^ (n - 1)), M_sec (φ m) i j * w (φ m) j)
        atTop (𝓝 0) :=
      tendsto_const_nhds.congr fun m ↦ by
        have hmi : (M_sec (φ m) *ᵥ w (φ m)) i = 0 := congrFun (hsec_mul_w (φ m)) i
        exact hmi.symm
    exact tendsto_nhds_unique hcoord_tend hconst
  exact det_bifurcationMatrix_eq_zero_of_mulVec h α (G K₀) U n x₀ hw₀_ne hmul_zero

/-- **Contrapositive non-bifurcation criterion**: if `n ≥ 1`, `U`
vanishes at `0`, belongs to $\mathbb{D}^0(\mathbb{N}_1)$, and tends to `0`, `G` is locally $C^1$
near `(K₀, x₀ j)`, and `(bifurcationMatrix h α (G K₀) U n x₀).det ≠ 0`, then no split
asymptotic period-$2^n$ branch can accumulate at `(K₀, x₀)`. -/
theorem no_periodDoubling_bifurcation_of_det_ne_zero {h α : ℝ} {G : ℝ → ℝ → ℝ} {U : ℤ → ℝ}
    {n : ℕ} (hn : 1 ≤ n) (hU0 : U 0 = 0) (hU_diff : isDivergentDiffSpace 0 U)
    (hU_lim : Tendsto (fun k : ℕ ↦ U (k : ℤ)) atTop (𝓝 0))
    {K₀ : ℝ} {x₀ : ℕ → ℝ}
    (hG_cont : ∀ j ∈ Finset.Icc 1 (2 ^ (n - 1)),
      ContinuousAt (Function.uncurry G) (K₀, x₀ j))
    (hG_diff : ∃ r > 0, ∀ K, |K - K₀| < r → ∀ j ∈ Finset.Icc 1 (2 ^ (n - 1)),
      ∀ y, |y - x₀ j| < r → DifferentiableAt ℝ (G K) y)
    (hG_dcont : ∀ j ∈ Finset.Icc 1 (2 ^ (n - 1)),
      ContinuousAt (Function.uncurry fun K y ↦ deriv (G K) y) (K₀, x₀ j))
    (hdet : (bifurcationMatrix h α (G K₀) U n x₀).det ≠ 0) :
    ¬ ∃ (K_seq : ℕ → ℝ) (y_seq : ℕ → ℕ → ℝ),
      Tendsto K_seq atTop (𝓝 K₀) ∧
      (∀ m : ℕ, IsAsymptoticPeriodPoint h α (G (K_seq m)) U (2 ^ n) (y_seq m)) ∧
      (∀ m : ℕ, ∃ i ∈ Finset.Icc 1 (2 ^ (n - 1)), y_seq m (i + 2 ^ (n - 1)) ≠ y_seq m i) ∧
      (∀ j ∈ Finset.Icc 1 (2 ^ (n - 1)),
        Tendsto (fun m ↦ y_seq m j) atTop (𝓝 (x₀ j))) ∧
      (∀ j ∈ Finset.Icc 1 (2 ^ (n - 1)),
        Tendsto (fun m ↦ y_seq m (j + 2 ^ (n - 1))) atTop (𝓝 (x₀ j))) := by
  rintro ⟨K_seq, y_seq, hK, hy_per, hy_split, hy_lo, hy_hi⟩
  exact hdet (bifurcationPoint_eqs hn hU0 hU_diff hU_lim hK hG_cont hG_diff hG_dcont
    hy_per hy_split hy_lo hy_hi).2

/-! ### Source-Erratum Counterexample Kernel -/

/-- Shifted power-law kernel $U_{\mathrm{shift}}(n) = 1 + n^{\alpha - 1}$ for $n > 0$ and $0$
for $n \le 0$. Satisfies all standing kernel assumptions of `arXiv:2303.02501v1`
($U(n) = 0$ for $n \le 0$ and $U \in \mathbb{D}^0(\mathbb{N}_1)$) when $0 < \alpha < 1$, while
$\lim_{n \to \infty} U_{\mathrm{shift}}(n) = 1 \ne 0$. -/
noncomputable def shiftedPowerLawKernel (α : ℝ) (n : ℤ) : ℝ :=
  if 0 < n then 1 + (n : ℝ) ^ (α - 1) else 0

/-- Definitional unfolding of `shiftedPowerLawKernel`. -/
theorem shiftedPowerLawKernel_def (α : ℝ) (n : ℤ) :
    shiftedPowerLawKernel α n = if 0 < n then 1 + (n : ℝ) ^ (α - 1) else 0 := by
  rfl

/-- `shiftedPowerLawKernel α n` vanishes for `n ≤ 0`. -/
@[simp, grind =]
theorem shiftedPowerLawKernel_of_nonpos {α : ℝ} {n : ℤ} (hn : n ≤ 0) :
    shiftedPowerLawKernel α n = 0 := by
  simp [shiftedPowerLawKernel_def, not_lt.mpr hn]

/-- Evaluation of `shiftedPowerLawKernel α n` for `0 < n`. -/
@[simp, grind =]
theorem shiftedPowerLawKernel_of_pos {α : ℝ} {n : ℤ} (hn : 0 < n) :
    shiftedPowerLawKernel α n = 1 + (n : ℝ) ^ (α - 1) := by
  simp [shiftedPowerLawKernel_def, hn]

/-- For `0 < α < 1`, `shiftedPowerLawKernel α` belongs to $\mathbb{D}^0(\mathbb{N}_1)$. -/
theorem shiftedPowerLawKernel_mem_divergentDiffSpace {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    isDivergentDiffSpace 0 (shiftedPowerLawKernel α) := by
  have hpow := (isDivergentDiffSpace_iff 0 (powerLawKernel α)).mp
    (powerLawKernel_mem_divergentDiffSpace hα0 hα1)
  rw [isDivergentDiffSpace_iff]
  refine ⟨fun N ↦ ⟨N + 1, ?_⟩, ?_⟩
  · have hge : ∀ k ∈ Finset.Icc (1 : ℤ) ((N + 1 : ℕ) : ℤ),
        (1 : ℝ) ≤ (fwdDiff (1 : ℤ))^[0] (shiftedPowerLawKernel α) k := by
      intro k hk
      rw [Finset.mem_Icc] at hk
      rw [Function.iterate_zero_apply, shiftedPowerLawKernel_of_pos (by omega)]
      have hpos : (0 : ℝ) < (k : ℝ) ^ (α - 1) :=
        Real.rpow_pos_of_pos (by exact_mod_cast (by omega : 0 < k)) _
      linarith
    have hsum_ge :
        ((N + 1 : ℕ) : ℝ) ≤
          ∑ k ∈ Finset.Icc (1 : ℤ) ((N + 1 : ℕ) : ℤ),
            (fwdDiff (1 : ℤ))^[0] (shiftedPowerLawKernel α) k := by
      have hcard :
          (∑ _k ∈ Finset.Icc (1 : ℤ) ((N + 1 : ℕ) : ℤ), (1 : ℝ)) = ((N + 1 : ℕ) : ℝ) := by
        simp [Int.card_Icc]
      calc
        ((N + 1 : ℕ) : ℝ) = ∑ _k ∈ Finset.Icc (1 : ℤ) ((N + 1 : ℕ) : ℤ), (1 : ℝ) := hcard.symm
        _ ≤ ∑ k ∈ Finset.Icc (1 : ℤ) ((N + 1 : ℕ) : ℤ),
              (fwdDiff (1 : ℤ))^[0] (shiftedPowerLawKernel α) k := Finset.sum_le_sum hge
    have hnonneg :
        0 ≤ ∑ k ∈ Finset.Icc (1 : ℤ) ((N + 1 : ℕ) : ℤ),
          (fwdDiff (1 : ℤ))^[0] (shiftedPowerLawKernel α) k := by
      linarith [Nat.cast_nonneg (α := ℝ) (N + 1)]
    rw [abs_of_nonneg hnonneg]
    push_cast at hsum_ge ⊢
    linarith
  · obtain ⟨C, hC0, hCsum⟩ := hpow.2
    refine ⟨C, hC0, hCsum.congr_fun fun k ↦ ?_⟩
    change |shiftedPowerLawKernel α (((k : ℤ) + 1) + 1) -
        shiftedPowerLawKernel α ((k : ℤ) + 1)| =
      |powerLawKernel α (((k : ℤ) + 1) + 1) - powerLawKernel α ((k : ℤ) + 1)|
    rw [shiftedPowerLawKernel_of_pos (by omega), shiftedPowerLawKernel_of_pos (by omega),
      powerLawKernel_of_pos (by omega), powerLawKernel_of_pos (by omega)]
    ring_nf

/-- Limit $\lim_{n \to \infty} U_{\mathrm{shift}}(n) = 1$ for `α < 1`. -/
theorem tendsto_shiftedPowerLawKernel_one {α : ℝ} (hα1 : α < 1) :
    Tendsto (fun n : ℕ ↦ shiftedPowerLawKernel α (n : ℤ)) atTop (𝓝 1) := by
  have hlim : Tendsto (fun n : ℕ ↦ 1 + powerLawKernel α (n : ℤ)) atTop (𝓝 (1 + 0)) :=
    tendsto_const_nhds.add (tendsto_powerLawKernel_zero hα1)
  rw [add_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℤ) < (n : ℤ) := by exact_mod_cast hn
  rw [shiftedPowerLawKernel_of_pos hn_pos, powerLawKernel_of_pos hn_pos]

/-- **Counterexample to  without $\lim_{n \to \infty} U(n) = 0$**: for any
$0 < \alpha < 1$ and $l \ge 1$, `shiftedPowerLawKernel α` vanishes on $n \le 0$ and lies in
$\mathbb{D}^0(\mathbb{N}_1)$, yet $\sum_{j=0}^{l-1} S_{j+1, l} = -1 \ne 0$. -/
theorem sum_cycleCoeff_shiftedPowerLawKernel_eq_neg_one {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {l : ℕ} (hl : 0 < l) :
    ∑ j ∈ Finset.range l, cycleCoeff (shiftedPowerLawKernel α) l j = -1 := by
  have hU_abs := abs_fwdDiff_summable_of_isDivergentDiffSpace
    (shiftedPowerLawKernel_mem_divergentDiffSpace hα0 hα1)
  exact sum_cycleCoeff_eq_neg_limit hU_abs hl (shiftedPowerLawKernel_of_nonpos le_rfl)
    (tendsto_shiftedPowerLawKernel_one hα1)

end Papers.arxiv_2303_02501
