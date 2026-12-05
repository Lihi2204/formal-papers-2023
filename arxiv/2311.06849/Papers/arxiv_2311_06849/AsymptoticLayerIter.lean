module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: P. Constantinou, C. Xenophontos, "Analytic
   regularity for a singularly perturbed fourth order reaction-diffusion boundary value
   problem", arXiv:2311.06849, https://arxiv.org/abs/2311.06849. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2311_06849.Defs
public import Papers.arxiv_2311_06849.Preliminaries
public import Papers.arxiv_2311_06849.SturmLiouvilleExistence
public import Papers.arxiv_2311_06849.SturmLiouvilleComplex

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.RealDeriv

/-!
# Boundary-Layer RHS and Outer Sturm-Liouville Iteration Helpers

This module provides reusable factorial and geometric series bounds, complex boundary-layer
right-hand side differentiability, realness, and Cauchy growth estimates, linearity of the
reduced Sturm-Liouville and fourth-derivative operators, and the iterated fourth-derivative
Sturm-Liouville strip chain used in the inductive construction of the asymptotic triple.

## Main declarations

- `nat_factorial_le_pow_succ`, `factorial_add_le_mul_pow'`, `factorial_le_pow_self'`,
  `succ_factorial_le_two_mul_pow`, `geom_sum_half_pow_le`: elementary factorial and geometric
  series bounds.
- `leftLayerRHS_congr`, `rightLayerRHS_congr`, `taylor_coeff_bound_point`,
  `leftLayerRHS_differentiable_real_bound`, `rightLayerRHS_differentiable_real_bound`:
  analyticity, realness, and inductive Cauchy growth estimates for $\tilde{F}_{m+1}$ and
  $\hat{F}_{m+1}$.
- `sturmLiouvilleOp_zero`, `sturmLiouvilleOp_add`, `sturmLiouvilleOp_sum`,
  `iteratedDeriv_four_add`, `iteratedDeriv_four_sum`: operator linearity on $(0, 1)$.
- `exists_fourthDeriv_sl_chain`: iterated Sturm-Liouville chain solving
  $-(\alpha w_{s+1}')' + \beta w_{s+1} = -w_s^{(4)}$ with analytic strip derivative bounds.
- `exists_hom_sl_chain`: homogeneous-forcing Sturm-Liouville chain with boundary data
  $(g_-, g_+)$ and factorial-power estimates for the asymptotic triple construction.

## Source correspondence

- Supports Section 3.2 (`\label{thm:main0}`, `\label{cor_BLn}`).
-/

namespace Papers.arxiv_2311_06849

open scoped BigOperators ContDiff NNReal Topology
open Filter Metric Set

public section

/-! ### Section 1: Elementary Factorial and Geometric Series Helpers -/

/-- Upper bound $n! \le (n + 1)^n$ for all $n \in \mathbb{N}$. -/
theorem nat_factorial_le_pow_succ (n : ℕ) :
    (n.factorial : ℝ) ≤ ((n + 1 : ℕ) : ℝ) ^ n := by
  have hnat : ∀ m : ℕ, m.factorial ≤ (m + 1) ^ m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.factorial_succ, pow_succ']
      exact Nat.mul_le_mul (Nat.le_succ _) (ih.trans (Nat.pow_le_pow_left (Nat.le_succ _) m))
  exact_mod_cast hnat n

private lemma nat_le_two_pow (k : ℕ) : (k : ℝ) ≤ (2 : ℝ) ^ k := by
  have hnat : ∀ m : ℕ, m ≤ 2 ^ m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have h1 : 1 ≤ 2 ^ m := Nat.one_le_two_pow
      rw [pow_succ']
      omega
  exact_mod_cast hnat k

/-- Shifted factorial bound $(a + m)! \le a! (a + m)^m$. -/
theorem factorial_add_le_mul_pow' (a m : ℕ) :
    ((a + m).factorial : ℝ) ≤ (a.factorial : ℝ) * ((a + m : ℕ) : ℝ) ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hle : ((a + m : ℕ) : ℝ) ≤ ((a + (m + 1) : ℕ) : ℝ) := by
      exact_mod_cast Nat.le_succ (a + m)
    have hpow : ((a + m : ℕ) : ℝ) ^ m ≤ ((a + (m + 1) : ℕ) : ℝ) ^ m :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) hle m
    have hfac : ((a + (m + 1)).factorial : ℝ) =
        ((a + m).factorial : ℝ) * ((a + (m + 1) : ℕ) : ℝ) := by
      rw [← Nat.add_assoc, Nat.factorial_succ]; push_cast; ring
    rw [hfac, pow_succ]
    calc ((a + m).factorial : ℝ) * ((a + (m + 1) : ℕ) : ℝ)
        ≤ ((a.factorial : ℝ) * ((a + m : ℕ) : ℝ) ^ m) * ((a + (m + 1) : ℕ) : ℝ) := by gcongr
      _ ≤ ((a.factorial : ℝ) * ((a + (m + 1) : ℕ) : ℝ) ^ m) * ((a + (m + 1) : ℕ) : ℝ) := by
          gcongr
      _ = (a.factorial : ℝ) * (((a + (m + 1) : ℕ) : ℝ) ^ m * ((a + (m + 1) : ℕ) : ℝ)) := by
          ring

/-- Self-power factorial bound $m! \le m^m$. -/
theorem factorial_le_pow_self' (m : ℕ) : (m.factorial : ℝ) ≤ (m : ℝ) ^ m := by
  have hnat : ∀ k : ℕ, k.factorial ≤ k ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.factorial_succ, pow_succ']
      exact Nat.mul_le_mul_left (k + 1) (ih.trans (Nat.pow_le_pow_left (Nat.le_succ k) k))
  exact_mod_cast hnat m

/-- Shifted successor factorial bound $(s + 1)! \le (2 s)^s$ for $s \ge 1$. -/
theorem succ_factorial_le_two_mul_pow (s : ℕ) (hs : 1 ≤ s) :
    ((s + 1).factorial : ℝ) ≤ (2 * (s : ℝ)) ^ s := by
  have hnat : ∀ k : ℕ, 1 ≤ k → (k + 1).factorial ≤ (2 * k) ^ k := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => simp
    | succ m hm ih =>
      rw [Nat.factorial_succ, pow_succ']
      have h1 : m + 2 ≤ 2 * (m + 1) := by omega
      have h2 : (2 * m) ^ m ≤ (2 * (m + 1)) ^ m :=
        Nat.pow_le_pow_left (by omega) m
      exact Nat.mul_le_mul h1 (ih.trans h2)
  simpa [Nat.cast_mul, Nat.cast_ofNat] using (Nat.cast_le (α := ℝ)).mpr (hnat s hs)

private lemma factorial_add4_le (n : ℕ) :
    ((n + 4).factorial : ℝ) ≤ 24 * (16 : ℝ) ^ n * (n.factorial : ℝ) := by
  have hnat : ∀ m : ℕ, (m + 4).factorial ≤ 24 * 16 ^ m * m.factorial := by
    intro m
    induction m with
    | zero => decide
    | succ m ih =>
      rw [show m + 1 + 4 = (m + 4) + 1 by omega, Nat.factorial_succ, Nat.factorial_succ]
      have hstep : m + 5 ≤ 16 * (m + 1) := by omega
      calc (m + 5) * (m + 4).factorial
          ≤ (16 * (m + 1)) * (24 * 16 ^ m * m.factorial) := Nat.mul_le_mul hstep ih
        _ = 24 * (16 * 16 ^ m) * ((m + 1) * m.factorial) := by ring
        _ = 24 * 16 ^ (m + 1) * ((m + 1) * m.factorial) := by rw [pow_succ']
  simpa [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using
    (Nat.cast_le (α := ℝ)).mpr (hnat n)

/-- Partial geometric sum bound $\sum_{k=0}^{N-1} r^k \le 2$ for $0 \le r \le 1/2$. -/
theorem geom_sum_half_pow_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1 / 2) (N : ℕ) :
    ∑ k ∈ Finset.range N, r ^ k ≤ 2 := by
  have hhalf : ∀ M : ℕ, ∑ k ∈ Finset.range M, (1 / 2 : ℝ) ^ k ≤ 2 - 2 * (1 / 2 : ℝ) ^ M := by
    intro M
    induction M with
    | zero => simp
    | succ M ih =>
      rw [Finset.sum_range_succ, pow_succ]
      linarith
  calc ∑ k ∈ Finset.range N, r ^ k
      ≤ ∑ k ∈ Finset.range N, (1 / 2 : ℝ) ^ k :=
        Finset.sum_le_sum fun k _ ↦ pow_le_pow_left₀ hr0 hr1 k
    _ ≤ 2 - 2 * (1 / 2 : ℝ) ^ N := hhalf N
    _ ≤ 2 := by linarith [pow_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2) N]

private lemma sum_Icc_one_geom_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1 / 2) (m : ℕ) :
    ∑ k ∈ Finset.Icc 1 m, r ^ (k - 1) ≤ 2 := by
  have hIcc : Finset.Icc 1 m = (Finset.range m).map
      ⟨Nat.succ, Nat.succ_injective⟩ := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_map, Finset.mem_range, Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨hk1, hkm⟩
      exact ⟨k - 1, by omega, by omega⟩
    · rintro ⟨i, him, rfl⟩
      omega
  rw [hIcc, Finset.sum_map]
  simpa using geom_sum_half_pow_le hr0 hr1 m

private lemma sum_Icc_zero_geom_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1 / 2) (m : ℕ) :
    ∑ k ∈ Finset.Icc 0 m, r ^ k ≤ 2 := by
  have hIcc : Finset.Icc 0 m = Finset.range (m + 1) := by
    ext k; simp [Finset.mem_Icc, Finset.mem_range]
  rw [hIcc]
  exact geom_sum_half_pow_le hr0 hr1 (m + 1)

/-! ### Section 2: Unified Boundary-Layer RHS Estimates -/

private noncomputable def genLayerRHS (cα cβ : ℕ → ℝ) (W : ℕ → ℂ → ℂ) (j : ℕ) (z : ℂ) : ℂ :=
  ∑ k ∈ Finset.Icc 1 j, ((cα k : ℂ) * z ^ k) * iteratedDeriv 2 (W (j - k)) z +
    ∑ k ∈ Finset.Icc 1 j, deriv (fun w : ℂ ↦ (cα k : ℂ) * w ^ k) z * deriv (W (j - k)) z -
    ∑ k ∈ Finset.Icc 0 (j - 2), ((cβ k : ℂ) * z ^ k) * W (j - 2 - k) z

private lemma leftLayerRHS_eq_gen (α β : ℝ → ℝ) (Utilde : ℕ → ℂ → ℂ) (j : ℕ) (z : ℂ) :
    leftLayerRHS α β Utilde j z =
      genLayerRHS
        (fun k ↦ iteratedDerivWithin k α (Icc 0 1) 0 / (k.factorial : ℝ))
        (fun k ↦ iteratedDerivWithin k β (Icc 0 1) 0 / (k.factorial : ℝ))
        Utilde j z := by
  rw [leftLayerRHS_def]
  dsimp [genLayerRHS]
  congr 1
  · congr 1
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [leftTaylorAlpha_def]
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hfun : leftTaylorAlpha α k = fun w : ℂ ↦
          ((iteratedDerivWithin k α (Icc 0 1) 0 / (k.factorial : ℝ) : ℝ) : ℂ) * w ^ k :=
        funext fun w ↦ leftTaylorAlpha_def α k w
      rw [hfun]
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [leftTaylorBeta_def]

private lemma rightLayerRHS_eq_gen (α β : ℝ → ℝ) (Uhat : ℕ → ℂ → ℂ) (j : ℕ) (z : ℂ) :
    rightLayerRHS α β Uhat j z =
      genLayerRHS
        (fun k ↦ (-1 : ℝ) ^ k * (iteratedDerivWithin k α (Icc 0 1) 1 / (k.factorial : ℝ)))
        (fun k ↦ (-1 : ℝ) ^ k * (iteratedDerivWithin k β (Icc 0 1) 1 / (k.factorial : ℝ)))
        Uhat j z := by
  rw [rightLayerRHS_def]
  dsimp [genLayerRHS]
  congr 1
  · congr 1
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [rightTaylorAlpha_def]
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hfun : rightTaylorAlpha α k = fun w : ℂ ↦
          (((-1 : ℝ) ^ k * (iteratedDerivWithin k α (Icc 0 1) 1 /
            (k.factorial : ℝ)) : ℝ) : ℂ) * w ^ k :=
        funext fun w ↦ rightTaylorAlpha_def α k w
      rw [hfun]
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [rightTaylorBeta_def]

/-- Congruence of `leftLayerRHS` for $j \ge 2$ depending only on indices $r < j$. -/
theorem leftLayerRHS_congr {α β : ℝ → ℝ} {U₁ U₂ : ℕ → ℂ → ℂ} {j : ℕ} (hj : 2 ≤ j)
    (h : ∀ r < j, U₁ r = U₂ r) (z : ℂ) :
    leftLayerRHS α β U₁ j z = leftLayerRHS α β U₂ j z := by
  rw [leftLayerRHS_def, leftLayerRHS_def]
  congr 1
  · congr 1
    · refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [h (j - k) (by have := (Finset.mem_Icc.mp hk).1; omega)]
    · refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [h (j - k) (by have := (Finset.mem_Icc.mp hk).1; omega)]
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [h (j - 2 - k) (by omega)]

/-- Congruence of `rightLayerRHS` for $j \ge 2$ depending only on indices $r < j$. -/
theorem rightLayerRHS_congr {α β : ℝ → ℝ} {U₁ U₂ : ℕ → ℂ → ℂ} {j : ℕ} (hj : 2 ≤ j)
    (h : ∀ r < j, U₁ r = U₂ r) (z : ℂ) :
    rightLayerRHS α β U₁ j z = rightLayerRHS α β U₂ j z := by
  rw [rightLayerRHS_def, rightLayerRHS_def]
  congr 1
  · congr 1
    · refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [h (j - k) (by have := (Finset.mem_Icc.mp hk).1; omega)]
    · refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [h (j - k) (by have := (Finset.mem_Icc.mp hk).1; omega)]
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [h (j - 2 - k) (by omega)]

private lemma differentiable_iteratedDeriv_entire {W : ℂ → ℂ} (hW : Differentiable ℂ W) (n : ℕ) :
    Differentiable ℂ (iteratedDeriv n W) :=
  differentiableOn_univ.mp
    (differentiableOn_iteratedDeriv_of_isOpen isOpen_univ hW.differentiableOn n)

private lemma entire_real_iteratedDeriv_im_eq_zero {W : ℂ → ℂ} (hW : Differentiable ℂ W)
    (hreal : ∀ x : ℝ, (W (x : ℂ)).im = 0) (n : ℕ) (x : ℝ) :
    (iteratedDeriv n W (x : ℂ)).im = 0 := by
  induction n generalizing x with
  | zero => simpa using hreal x
  | succ n ih =>
    set G := iteratedDeriv n W
    have hG : Differentiable ℂ G := differentiable_iteratedDeriv_entire hW n
    have hd1 : HasDerivAt (fun t : ℝ ↦ G (t : ℂ)) (deriv G (x : ℂ)) x := by
      simpa [Function.comp_def] using
        (hG (x : ℂ)).hasDerivAt.comp x (hasDerivAt_id x).ofReal_comp
    have hd_re : HasDerivAt (fun t : ℝ ↦ (G (t : ℂ)).re) ((deriv G (x : ℂ)).re) x := by
      simpa [Function.comp_def] using Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hd1
    have hd2 : HasDerivAt (fun t : ℝ ↦ ((G (t : ℂ)).re : ℂ))
        (((deriv G (x : ℂ)).re : ℝ) : ℂ) x :=
      hd_re.ofReal_comp
    have heq : (fun t : ℝ ↦ G (t : ℂ)) = fun t : ℝ ↦ ((G (t : ℂ)).re : ℂ) := by
      ext t; exact Complex.ext rfl (by simp [ih t])
    rw [heq] at hd1
    have huniq := hd1.unique hd2
    rw [iteratedDeriv_succ, huniq]
    simp

private lemma deriv_ofReal_mul_pow (c : ℝ) (k : ℕ) (z : ℂ) :
    deriv (fun w : ℂ ↦ (c : ℂ) * w ^ k) z = (c : ℂ) * ((k : ℂ) * z ^ (k - 1)) := by
  rcases k with _ | k
  · simp
  · exact ((hasDerivAt_pow (k + 1) z).const_mul (c : ℂ)).deriv

/-- Pointwise Taylor coefficient bound $|g^{(k)}(x) / k!| \le C_g \gamma_g^k$ on $[0, 1]$. -/
theorem taylor_coeff_bound_point {g : ℝ → ℝ} {Cg γg : ℝ}
    (hg : IsAnalyticBoundOnI g Cg γg) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (k : ℕ) :
    |iteratedDerivWithin k g (Icc 0 1) x / (k.factorial : ℝ)| ≤ Cg * γg ^ k := by
  have hcont : ContinuousOn (iteratedDerivWithin k g (Icc 0 1)) (Icc 0 1) :=
    hg.contDiffOn.continuousOn_iteratedDerivWithin (by simp) (uniqueDiffOn_Icc zero_lt_one)
  have h1 := (abs_le_supNormI hcont hx).trans (hg.bound k)
  simp only [abs_div, Nat.abs_cast]
  exact (div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos k))).mpr
    (h1.trans_eq (by ring))

private lemma layerRHS_differentiable_real_bound {m : ℕ} (hm : 1 ≤ m)
    {C γstar a κ Cα γα Cβ γβ : ℝ}
    (hC : 0 < C) (hγstar1 : 1 < γstar) (ha : 1 < a) (hκ : 0 < κ)
    (hCα : 0 < Cα) (hγα : 0 < γα) (hCβ : 0 < Cβ) (hγβ : 0 < γβ)
    (hγα_s : 4 * γα ≤ γstar) (hγβ_s : 2 * γβ ≤ γstar)
    {cα cβ : ℕ → ℝ} (hcα : ∀ k : ℕ, |cα k| ≤ Cα * γα ^ k) (hcβ : ∀ k : ℕ, |cβ k| ≤ Cβ * γβ ^ k)
    {W : ℕ → ℂ → ℂ} (hW0 : ∀ z : ℂ, W 0 z = 0)
    (hW_diff : ∀ r : ℕ, r ≤ m → Differentiable ℂ (W r))
    (hW_real : ∀ r : ℕ, r ≤ m → ∀ x : ℝ, (W r (x : ℂ)).im = 0)
    (hW_bound : ∀ r : ℕ, 1 ≤ r → r ≤ m → ∀ z : ℂ,
      ‖W r z‖ ≤ C * γstar ^ r * (1 / ((r - 1).factorial : ℝ)) *
        (a * (r : ℝ) + ‖z‖) ^ (2 * (r - 1)) * Real.exp (-κ * z.re)) :
    Differentiable ℂ (genLayerRHS cα cβ W (m + 1)) ∧
      (∀ x : ℝ, (genLayerRHS cα cβ W (m + 1) (x : ℂ)).im = 0) ∧
      ∀ z : ℂ, ‖genLayerRHS cα cβ W (m + 1) z‖ ≤
        (C * (4 * Real.exp 3 / 9 * κ ^ 2 * Cα * γα +
          2 * Real.exp 2 * κ * Cα * γα + 2 * Cβ) * γstar ^ m / ((m - 1).factorial : ℝ)) *
        Real.exp (-((κ : ℂ) * z).re) * (a * (m : ℝ) + 3 / κ + ‖z‖) ^ (2 * m - 1) := by
  let F := genLayerRHS cα cβ W (m + 1)
  let M_rhs := 4 * Real.exp 3 / 9 * κ ^ 2 * Cα * γα + 2 * Real.exp 2 * κ * Cα * γα + 2 * Cβ
  let q := a * (m : ℝ) + 3 / κ
  change Differentiable ℂ F ∧ (∀ x : ℝ, (F (x : ℂ)).im = 0) ∧
    ∀ z : ℂ, ‖F z‖ ≤ (C * M_rhs * γstar ^ m / ((m - 1).factorial : ℝ)) *
      Real.exp (-((κ : ℂ) * z).re) * (q + ‖z‖) ^ (2 * m - 1)
  have hW_der : ∀ r : ℕ, r ≤ m → ∀ n : ℕ, Differentiable ℂ (iteratedDeriv n (W r)) :=
    fun r hr n ↦ differentiable_iteratedDeriv_entire (hW_diff r hr) n
  have hF_diff : Differentiable ℂ F := by
    dsimp [F, genLayerRHS]
    refine Differentiable.sub (Differentiable.add ?_ ?_) ?_
    · refine Differentiable.fun_sum fun k hk ↦ ?_
      have hk1 := (Finset.mem_Icc.mp hk).1
      exact ((differentiable_const _).mul (differentiable_id.pow k)).mul
        (hW_der (m + 1 - k) (by omega) 2)
    · refine Differentiable.fun_sum fun k hk ↦ ?_
      have hk1 := (Finset.mem_Icc.mp hk).1
      have hdk : ∀ z : ℂ, deriv (fun w : ℂ ↦ (cα k : ℂ) * w ^ k) z =
          (cα k : ℂ) * ((k : ℂ) * z ^ (k - 1)) :=
        deriv_ofReal_mul_pow (cα k) k
      have hd1 : Differentiable ℂ (deriv (W (m + 1 - k))) := by
        simpa [iteratedDeriv_one] using hW_der (m + 1 - k) (by omega) 1
      simp_rw [hdk]
      exact ((differentiable_const _).mul ((differentiable_const _).mul
        (differentiable_id.pow (k - 1)))).mul hd1
    · refine Differentiable.fun_sum fun k _ ↦ ?_
      exact ((differentiable_const _).mul (differentiable_id.pow k)).mul
        (hW_der (m + 1 - 2 - k) (by omega) 0)
  have hF_real : ∀ x : ℝ, (F (x : ℂ)).im = 0 := by
    intro x
    dsimp [F, genLayerRHS]
    rw [Complex.im_sum, Complex.im_sum, Complex.im_sum]
    have hsum1 : ∀ k ∈ Finset.Icc 1 (m + 1),
        (((cα k : ℂ) * (x : ℂ) ^ k) * iteratedDeriv 2 (W (m + 1 - k)) (x : ℂ)).im = 0 := by
      intro k hk
      have hk1 := (Finset.mem_Icc.mp hk).1
      have him := entire_real_iteratedDeriv_im_eq_zero (hW_diff (m + 1 - k) (by omega))
        (hW_real (m + 1 - k) (by omega)) 2 x
      have hcoe : ((cα k : ℂ) * (x : ℂ) ^ k).im = 0 := by
        rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_im]
      rw [Complex.mul_im, him, hcoe, mul_zero, zero_mul, add_zero]
    have hsum2 : ∀ k ∈ Finset.Icc 1 (m + 1),
        (deriv (fun w : ℂ ↦ (cα k : ℂ) * w ^ k) (x : ℂ) *
          deriv (W (m + 1 - k)) (x : ℂ)).im = 0 := by
      intro k hk
      have hk1 := (Finset.mem_Icc.mp hk).1
      rw [deriv_ofReal_mul_pow]
      have him1 : (iteratedDeriv 1 (W (m + 1 - k)) (x : ℂ)).im = 0 :=
        entire_real_iteratedDeriv_im_eq_zero (hW_diff (m + 1 - k) (by omega))
          (hW_real (m + 1 - k) (by omega)) 1 x
      rw [iteratedDeriv_one] at him1
      have hcoe : ((cα k : ℂ) * ((k : ℂ) * (x : ℂ) ^ (k - 1))).im = 0 := by
        rw [← Complex.ofReal_pow, ← Complex.ofReal_natCast, ← Complex.ofReal_mul,
          ← Complex.ofReal_mul, Complex.ofReal_im]
      rw [Complex.mul_im, him1, hcoe, mul_zero, zero_mul, add_zero]
    have hsum3 : ∀ k ∈ Finset.Icc 0 (m + 1 - 2),
        (((cβ k : ℂ) * (x : ℂ) ^ k) * W (m + 1 - 2 - k) (x : ℂ)).im = 0 := by
      intro k _
      have him := hW_real (m + 1 - 2 - k) (by omega) x
      have hcoe : ((cβ k : ℂ) * (x : ℂ) ^ k).im = 0 := by
        rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_im]
      rw [Complex.mul_im, him, hcoe, mul_zero, zero_mul, add_zero]
    rw [Finset.sum_eq_zero hsum1, Finset.sum_eq_zero hsum2, Finset.sum_eq_zero hsum3]
    ring
  refine ⟨hF_diff, hF_real, fun z ↦ ?_⟩
  have hW0_fun : W 0 = fun _ ↦ (0 : ℂ) := funext hW0
  have hW0_d1 : ∀ w : ℂ, deriv (W 0) w = 0 := fun w ↦ by rw [hW0_fun, deriv_const]
  have hW0_d2 : ∀ w : ℂ, iteratedDeriv 2 (W 0) w = 0 := fun w ↦ by
    rw [show (2 : ℕ) = 1 + 1 by rfl, iteratedDeriv_succ, iteratedDeriv_one,
      show deriv (W 0) = fun _ ↦ (0 : ℂ) from funext hW0_d1, deriv_const]
  have hγstar_pos : 0 < γstar := lt_trans zero_lt_one hγstar1
  have hq_ge1 : (1 : ℝ) ≤ q + ‖z‖ := by
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have ha1 : 1 ≤ a * (m : ℝ) := by nlinarith
    dsimp [q]; linarith [show (0 : ℝ) ≤ 3 / κ by positivity, norm_nonneg z]
  have hm_le_q : ((max (m - 1) 1 : ℕ) : ℝ) ≤ q + ‖z‖ := by
    have hle_m : max (m - 1) 1 ≤ m := max_le (Nat.sub_le m 1) hm
    have h1 : ((max (m - 1) 1 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast hle_m
    have h2 : (m : ℝ) ≤ a * (m : ℝ) := le_mul_of_one_le_left (Nat.cast_nonneg m) ha.le
    dsimp [q]; linarith [show (0 : ℝ) ≤ 3 / κ by positivity, norm_nonneg z]
  have hW_cauchy : ∀ r : ℕ, 1 ≤ r → r ≤ m → ∀ n : ℕ,
      ‖iteratedDeriv n (W r) z‖ ≤
        C * (κ ^ n * (n.factorial : ℝ) * Real.exp (n + 1) / ((n + 1 : ℕ) : ℝ) ^ n) *
          (γstar ^ r / ((r - 1).factorial : ℝ)) * Real.exp (-((κ : ℂ) * z).re) *
          (a * (r : ℝ) + (n + 1 : ℝ) / κ + ‖z‖) ^ (2 * (r - 1)) := by
    intro r hr1 hrm n
    have hbd' : ∀ w : ℂ, ‖W r w‖ ≤ C * γstar ^ r / ((r - 1).factorial : ℝ) *
        (a * (r : ℝ) + ‖w‖) ^ (2 * (r - 1)) * Real.exp (-((κ : ℂ) * w).re) := by
      intro w
      rw [show -((κ : ℂ) * w).re = -κ * w.re by simp [neg_mul]]
      rw [div_eq_mul_one_div (C * γstar ^ r)]
      exact hW_bound r hr1 hrm w
    have hlem := lem_V_of_nonneg (C := C) (γV := γstar) (qⱼ := a * (r : ℝ))
      hr1 (mul_pos hκ hκ) hC.le hγstar_pos.le (by positivity) (hW_diff r hrm)
    rw [Real.sqrt_mul_self hκ.le] at hlem
    exact hlem hbd' n z
  have hS1 : ‖∑ k ∈ Finset.Icc 1 (m + 1),
      ((cα k : ℂ) * z ^ k) * iteratedDeriv 2 (W (m + 1 - k)) z‖ ≤
      (C * (4 * Real.exp 3 / 9 * κ ^ 2 * Cα * γα) * γstar ^ m / ((m - 1).factorial : ℝ)) *
        Real.exp (-((κ : ℂ) * z).re) * (q + ‖z‖) ^ (2 * m - 1) := by
    calc ‖∑ k ∈ Finset.Icc 1 (m + 1), _‖
        ≤ ∑ k ∈ Finset.Icc 1 (m + 1),
            ‖((cα k : ℂ) * z ^ k) * iteratedDeriv 2 (W (m + 1 - k)) z‖ := norm_sum_le _ _
      _ ≤ ∑ k ∈ Finset.Icc 1 m,
            ‖((cα k : ℂ) * z ^ k) * iteratedDeriv 2 (W (m + 1 - k)) z‖ := by
          have hsub : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
            ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          rw [hsub, Finset.sum_insert (by simp)]
          simp only [Nat.sub_self, hW0_d2, mul_zero, norm_zero, zero_add, le_refl]
      _ ≤ ∑ k ∈ Finset.Icc 1 m,
            (C * (2 * Real.exp 3 / 9 * κ ^ 2 * Cα * γα) * γstar ^ m / ((m - 1).factorial : ℝ)) *
              Real.exp (-((κ : ℂ) * z).re) * (q + ‖z‖) ^ (2 * m - 1) * (γα / γstar) ^ (k - 1) := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          have hk1 := (Finset.mem_Icc.mp hk).1
          have hkm := (Finset.mem_Icc.mp hk).2
          have hr1 : 1 ≤ m + 1 - k := by omega
          have hrm : m + 1 - k ≤ m := by omega
          have hW2 := hW_cauchy (m + 1 - k) hr1 hrm 2
          have hconst2 : κ ^ 2 * ((2 : ℕ).factorial : ℝ) * Real.exp ((2 : ℕ) + 1) /
              ((2 + 1 : ℕ) : ℝ) ^ 2 = 2 * Real.exp 3 / 9 * κ ^ 2 := by
            norm_num; ring
          rw [hconst2] at hW2
          have hbase_le : a * ((m + 1 - k : ℕ) : ℝ) + ((2 : ℕ) + 1 : ℝ) / κ + ‖z‖ ≤ q + ‖z‖ := by
            have hrm' : ((m + 1 - k : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast hrm
            dsimp [q]; nlinarith
          have hpow_base : (a * ((m + 1 - k : ℕ) : ℝ) + ((2 : ℕ) + 1 : ℝ) / κ + ‖z‖) ^
              (2 * (m + 1 - k - 1)) ≤ (q + ‖z‖) ^ (2 * (m - k)) := by
            rw [show m + 1 - k - 1 = m - k by omega]
            exact pow_le_pow_left₀ (by positivity) hbase_le _
          have hfac := inv_factorial_sub_le_left_full hm hk1 hkm
          have hfac_q : 1 / ((m - k).factorial : ℝ) ≤
              (q + ‖z‖) ^ (k - 1) / ((m - 1).factorial : ℝ) :=
            hfac.trans (div_le_div_of_nonneg_right
              (pow_le_pow_left₀ (Nat.cast_nonneg _) hm_le_q _) (by positivity))
          have hz_le : ‖z‖ ^ k ≤ (q + ‖z‖) ^ k :=
            pow_le_pow_left₀ (norm_nonneg _)
              (by dsimp [q]; linarith [show 0 ≤ a * (m : ℝ) + 3 / κ by positivity]) k
          have hpow_comb : (q + ‖z‖) ^ k * ((q + ‖z‖) ^ (k - 1) / ((m - 1).factorial : ℝ)) *
              (q + ‖z‖) ^ (2 * (m - k)) =
              (q + ‖z‖) ^ (2 * m - 1) / ((m - 1).factorial : ℝ) := by
            have hexp_eq : k + (k - 1) + 2 * (m - k) = 2 * m - 1 := by omega
            calc (q + ‖z‖) ^ k * ((q + ‖z‖) ^ (k - 1) / ((m - 1).factorial : ℝ)) *
                  (q + ‖z‖) ^ (2 * (m - k))
                = ((q + ‖z‖) ^ k * (q + ‖z‖) ^ (k - 1) * (q + ‖z‖) ^ (2 * (m - k))) /
                    ((m - 1).factorial : ℝ) := by ring
              _ = (q + ‖z‖) ^ (2 * m - 1) / ((m - 1).factorial : ℝ) := by
                    rw [← pow_add, ← pow_add, hexp_eq]
          have hcoeff_norm : ‖(cα k : ℂ) * z ^ k‖ ≤ Cα * γα ^ k * ‖z‖ ^ k := by
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_pow]
            exact mul_le_mul_of_nonneg_right (hcα k) (pow_nonneg (norm_nonneg _) _)
          have hγ_split : γα ^ k * γstar ^ (m + 1 - k) =
              γα * γstar ^ m * (γα / γstar) ^ (k - 1) := by
            calc γα ^ k * γstar ^ (m + 1 - k)
                = γα ^ ((k - 1) + 1) * γstar ^ (m + 1 - k) := by rw [Nat.sub_add_cancel hk1]
              _ = γα * γstar ^ (m + 1 - k + (k - 1)) * (γα / γstar) ^ (k - 1) := by
                  rw [pow_succ, pow_add, div_pow]; field_simp [hγstar_pos.ne']
              _ = γα * γstar ^ m * (γα / γstar) ^ (k - 1) := by
                  rw [show m + 1 - k + (k - 1) = m by omega]
          rw [norm_mul]
          calc ‖(cα k : ℂ) * z ^ k‖ * ‖iteratedDeriv 2 (W (m + 1 - k)) z‖
              ≤ (Cα * γα ^ k * ‖z‖ ^ k) *
                  (C * (2 * Real.exp 3 / 9 * κ ^ 2) * (γstar ^ (m + 1 - k) /
                    ((m - k).factorial : ℝ)) * Real.exp (-((κ : ℂ) * z).re) *
                    (q + ‖z‖) ^ (2 * (m - k))) := by
                  refine mul_le_mul hcoeff_norm ?_ (norm_nonneg _) (by positivity)
                  rw [show m + 1 - k - 1 = m - k by omega] at hW2
                  exact hW2.trans (by gcongr)
            _ = C * (2 * Real.exp 3 / 9 * κ ^ 2) * Cα * (γα ^ k * γstar ^ (m + 1 - k)) *
                  Real.exp (-((κ : ℂ) * z).re) *
                  (‖z‖ ^ k * (1 / ((m - k).factorial : ℝ)) * (q + ‖z‖) ^ (2 * (m - k))) := by
                  ring
            _ ≤ C * (2 * Real.exp 3 / 9 * κ ^ 2) * Cα *
                  (γα * γstar ^ m * (γα / γstar) ^ (k - 1)) *
                  Real.exp (-((κ : ℂ) * z).re) *
                  ((q + ‖z‖) ^ k * ((q + ‖z‖) ^ (k - 1) / ((m - 1).factorial : ℝ)) *
                    (q + ‖z‖) ^ (2 * (m - k))) := by
                  rw [hγ_split]; gcongr
            _ = (C * (2 * Real.exp 3 / 9 * κ ^ 2 * Cα * γα) * γstar ^ m /
                    ((m - 1).factorial : ℝ)) *
                  Real.exp (-((κ : ℂ) * z).re) * (q + ‖z‖) ^ (2 * m - 1) *
                  (γα / γstar) ^ (k - 1) := by
                  rw [hpow_comb]; ring
      _ = (C * (2 * Real.exp 3 / 9 * κ ^ 2 * Cα * γα) * γstar ^ m / ((m - 1).factorial : ℝ)) *
            Real.exp (-((κ : ℂ) * z).re) * (q + ‖z‖) ^ (2 * m - 1) *
            ∑ k ∈ Finset.Icc 1 m, (γα / γstar) ^ (k - 1) := by rw [← Finset.mul_sum]
      _ ≤ (C * (2 * Real.exp 3 / 9 * κ ^ 2 * Cα * γα) * γstar ^ m / ((m - 1).factorial : ℝ)) *
            Real.exp (-((κ : ℂ) * z).re) * (q + ‖z‖) ^ (2 * m - 1) * 2 := by
          gcongr
          have hratio : γα / γstar ≤ 1 / 2 :=
            (div_le_div_iff₀ hγstar_pos zero_lt_two).mpr (by linarith)
          exact sum_Icc_one_geom_le (by positivity) hratio m
      _ = (C * (4 * Real.exp 3 / 9 * κ ^ 2 * Cα * γα) * γstar ^ m / ((m - 1).factorial : ℝ)) *
            Real.exp (-((κ : ℂ) * z).re) * (q + ‖z‖) ^ (2 * m - 1) := by ring
  have hS2 : ‖∑ k ∈ Finset.Icc 1 (m + 1),
      deriv (fun w : ℂ ↦ (cα k : ℂ) * w ^ k) z * deriv (W (m + 1 - k)) z‖ ≤
      (C * (2 * Real.exp 2 * κ * Cα * γα) * γstar ^ m / ((m - 1).factorial : ℝ)) *
        Real.exp (-((κ : ℂ) * z).re) * (q + ‖z‖) ^ (2 * m - 1) := by
    calc ‖∑ k ∈ Finset.Icc 1 (m + 1), _‖
        ≤ ∑ k ∈ Finset.Icc 1 (m + 1),
            ‖deriv (fun w : ℂ ↦ (cα k : ℂ) * w ^ k) z * deriv (W (m + 1 - k)) z‖ :=
          norm_sum_le _ _
      _ ≤ ∑ k ∈ Finset.Icc 1 m,
            ‖deriv (fun w : ℂ ↦ (cα k : ℂ) * w ^ k) z * deriv (W (m + 1 - k)) z‖ := by
          have hsub : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
            ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          rw [hsub, Finset.sum_insert (by simp)]
          simp only [Nat.sub_self, hW0_d1, mul_zero, norm_zero, zero_add, le_refl]
      _ ≤ ∑ k ∈ Finset.Icc 1 m,
            (C * (Real.exp 2 * κ * Cα * γα) * γstar ^ m / ((m - 1).factorial : ℝ)) *
              Real.exp (-((κ : ℂ) * z).re) * (q + ‖z‖) ^ (2 * m - 1) *
              ((2 * γα) / γstar) ^ (k - 1) := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          have hk1 := (Finset.mem_Icc.mp hk).1
          have hkm := (Finset.mem_Icc.mp hk).2
          have hr1 : 1 ≤ m + 1 - k := by omega
          have hrm : m + 1 - k ≤ m := by omega
          have hW1 := hW_cauchy (m + 1 - k) hr1 hrm 1
          rw [iteratedDeriv_one] at hW1
          have hconst1 : κ ^ 1 * ((1 : ℕ).factorial : ℝ) * Real.exp ((1 : ℕ) + 1) /
              ((1 + 1 : ℕ) : ℝ) ^ 1 = Real.exp 2 / 2 * κ := by
            norm_num; ring
          rw [hconst1] at hW1
          have hbase_le : a * ((m + 1 - k : ℕ) : ℝ) + ((1 : ℕ) + 1 : ℝ) / κ + ‖z‖ ≤ q + ‖z‖ := by
            have hrm' : ((m + 1 - k : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast hrm
            have h23 : ((1 : ℕ) + 1 : ℝ) / κ ≤ 3 / κ :=
              div_le_div_of_nonneg_right (by norm_num) hκ.le
            dsimp [q]; nlinarith
          have hpow_base : (a * ((m + 1 - k : ℕ) : ℝ) + ((1 : ℕ) + 1 : ℝ) / κ + ‖z‖) ^
              (2 * (m + 1 - k - 1)) ≤ (q + ‖z‖) ^ (2 * (m - k)) := by
            rw [show m + 1 - k - 1 = m - k by omega]
            exact pow_le_pow_left₀ (by positivity) hbase_le _
          have hfac := inv_factorial_sub_le_left_full hm hk1 hkm
          have hfac_q : 1 / ((m - k).factorial : ℝ) ≤
              (q + ‖z‖) ^ (k - 1) / ((m - 1).factorial : ℝ) :=
            hfac.trans (div_le_div_of_nonneg_right
              (pow_le_pow_left₀ (Nat.cast_nonneg _) hm_le_q _) (by positivity))
          have hz_le : ‖z‖ ^ (k - 1) ≤ (q + ‖z‖) ^ (k - 1) :=
            pow_le_pow_left₀ (norm_nonneg _)
              (by dsimp [q]; linarith [show 0 ≤ a * (m : ℝ) + 3 / κ by positivity]) (k - 1)
          have hpow_comb : (q + ‖z‖) ^ (k - 1) * ((q + ‖z‖) ^ (k - 1) / ((m - 1).factorial : ℝ)) *
              (q + ‖z‖) ^ (2 * (m - k)) ≤
              (q + ‖z‖) ^ (2 * m - 1) / ((m - 1).factorial : ℝ) := by
            have hexp_eq : (k - 1) + (k - 1) + 2 * (m - k) = 2 * m - 2 := by omega
            have hpow_lt : (q + ‖z‖) ^ (2 * m - 2) ≤ (q + ‖z‖) ^ (2 * m - 1) :=
              pow_le_pow_right₀ hq_ge1 (by omega)
            have hfac_nn : (0 : ℝ) ≤ ((m - 1).factorial : ℝ) := by positivity
            calc (q + ‖z‖) ^ (k - 1) * ((q + ‖z‖) ^ (k - 1) / ((m - 1).factorial : ℝ)) *
                  (q + ‖z‖) ^ (2 * (m - k))
                = ((q + ‖z‖) ^ (k - 1) * (q + ‖z‖) ^ (k - 1) * (q + ‖z‖) ^ (2 * (m - k))) /
                    ((m - 1).factorial : ℝ) := by ring
              _ = (q + ‖z‖) ^ (2 * m - 2) / ((m - 1).factorial : ℝ) := by
                    rw [← pow_add, ← pow_add, hexp_eq]
              _ ≤ (q + ‖z‖) ^ (2 * m - 1) / ((m - 1).factorial : ℝ) :=
                    div_le_div_of_nonneg_right hpow_lt hfac_nn
          have hd_norm : ‖deriv (fun w : ℂ ↦ (cα k : ℂ) * w ^ k) z‖ ≤
              Cα * (2 * γα) ^ k * ‖z‖ ^ (k - 1) := by
            rw [deriv_ofReal_mul_pow, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
              Complex.norm_natCast, norm_pow]
            calc |cα k| * ((k : ℝ) * ‖z‖ ^ (k - 1))
                ≤ (Cα * γα ^ k) * ((2 : ℝ) ^ k * ‖z‖ ^ (k - 1)) := by
                  gcongr; exacts [hcα k, nat_le_two_pow k]
              _ = Cα * (2 * γα) ^ k * ‖z‖ ^ (k - 1) := by rw [mul_pow]; ring
          have hγ_split : (2 * γα) ^ k * γstar ^ (m + 1 - k) =
              (2 * γα) * γstar ^ m * ((2 * γα) / γstar) ^ (k - 1) := by
            calc (2 * γα) ^ k * γstar ^ (m + 1 - k)
                = (2 * γα) ^ ((k - 1) + 1) * γstar ^ (m + 1 - k) := by
                    rw [Nat.sub_add_cancel hk1]
              _ = (2 * γα) * γstar ^ (m + 1 - k + (k - 1)) * ((2 * γα) / γstar) ^ (k - 1) := by
                  rw [pow_succ, pow_add, div_pow]; field_simp [hγstar_pos.ne']
              _ = (2 * γα) * γstar ^ m * ((2 * γα) / γstar) ^ (k - 1) := by
                  rw [show m + 1 - k + (k - 1) = m by omega]
          rw [norm_mul]
          calc ‖deriv (fun w : ℂ ↦ (cα k : ℂ) * w ^ k) z‖ * ‖deriv (W (m + 1 - k)) z‖
              ≤ (Cα * (2 * γα) ^ k * ‖z‖ ^ (k - 1)) *
                  (C * (Real.exp 2 / 2 * κ) * (γstar ^ (m + 1 - k) /
                    ((m - k).factorial : ℝ)) * Real.exp (-((κ : ℂ) * z).re) *
                    (q + ‖z‖) ^ (2 * (m - k))) := by
                  refine mul_le_mul hd_norm ?_ (norm_nonneg _) (by positivity)
                  rw [show m + 1 - k - 1 = m - k by omega] at hW1
                  exact hW1.trans (by gcongr)
            _ = C * (Real.exp 2 / 2 * κ) * Cα * ((2 * γα) ^ k * γstar ^ (m + 1 - k)) *
                  Real.exp (-((κ : ℂ) * z).re) *
                  (‖z‖ ^ (k - 1) * (1 / ((m - k).factorial : ℝ)) * (q + ‖z‖) ^ (2 * (m - k))) := by
                  ring
            _ ≤ C * (Real.exp 2 / 2 * κ) * Cα *
                  ((2 * γα) * γstar ^ m * ((2 * γα) / γstar) ^ (k - 1)) *
                  Real.exp (-((κ : ℂ) * z).re) *
                  ((q + ‖z‖) ^ (k - 1) * ((q + ‖z‖) ^ (k - 1) / ((m - 1).factorial : ℝ)) *
                    (q + ‖z‖) ^ (2 * (m - k))) := by
                  rw [hγ_split]; gcongr
            _ ≤ C * (Real.exp 2 / 2 * κ) * Cα *
                  ((2 * γα) * γstar ^ m * ((2 * γα) / γstar) ^ (k - 1)) *
                  Real.exp (-((κ : ℂ) * z).re) *
                  ((q + ‖z‖) ^ (2 * m - 1) / ((m - 1).factorial : ℝ)) := by gcongr
            _ = (C * (Real.exp 2 * κ * Cα * γα) * γstar ^ m / ((m - 1).factorial : ℝ)) *
                  Real.exp (-((κ : ℂ) * z).re) * (q + ‖z‖) ^ (2 * m - 1) *
                  ((2 * γα) / γstar) ^ (k - 1) := by ring
      _ = (C * (Real.exp 2 * κ * Cα * γα) * γstar ^ m / ((m - 1).factorial : ℝ)) *
            Real.exp (-((κ : ℂ) * z).re) * (q + ‖z‖) ^ (2 * m - 1) *
            ∑ k ∈ Finset.Icc 1 m, ((2 * γα) / γstar) ^ (k - 1) := by rw [← Finset.mul_sum]
      _ ≤ (C * (Real.exp 2 * κ * Cα * γα) * γstar ^ m / ((m - 1).factorial : ℝ)) *
            Real.exp (-((κ : ℂ) * z).re) * (q + ‖z‖) ^ (2 * m - 1) * 2 := by
          gcongr
          have hratio : (2 * γα) / γstar ≤ 1 / 2 :=
            (div_le_div_iff₀ hγstar_pos zero_lt_two).mpr (by linarith)
          exact sum_Icc_one_geom_le (by positivity) hratio m
      _ = (C * (2 * Real.exp 2 * κ * Cα * γα) * γstar ^ m / ((m - 1).factorial : ℝ)) *
            Real.exp (-((κ : ℂ) * z).re) * (q + ‖z‖) ^ (2 * m - 1) := by ring
  have hS3 : ‖∑ k ∈ Finset.Icc 0 (m + 1 - 2),
      ((cβ k : ℂ) * z ^ k) * W (m + 1 - 2 - k) z‖ ≤
      (C * (2 * Cβ) * γstar ^ m / ((m - 1).factorial : ℝ)) *
        Real.exp (-((κ : ℂ) * z).re) * (q + ‖z‖) ^ (2 * m - 1) := by
    rcases eq_or_lt_of_le hm with rfl | hm2
    · have hzero : ∑ k ∈ Finset.Icc 0 (1 + 1 - 2),
          ((cβ k : ℂ) * z ^ k) * W (1 + 1 - 2 - k) z = 0 := by
        rw [show (1 + 1 - 2 : ℕ) = 0 by rfl, Finset.Icc_self, Finset.sum_singleton]
        simp [hW0]
      rw [hzero, norm_zero]
      have hCβ_nn : 0 ≤ Cβ := hCβ.le
      have hq_nn : 0 ≤ q + ‖z‖ := by linarith
      positivity
    · have hsub_eq : m + 1 - 2 = m - 1 := by omega
      have hsplit : Finset.Icc 0 (m - 1) = insert (m - 1) (Finset.Icc 0 (m - 2)) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot : m - 1 ∉ Finset.Icc 0 (m - 2) := by simp only [Finset.mem_Icc]; omega
      calc ‖∑ k ∈ Finset.Icc 0 (m + 1 - 2), _‖
          ≤ ∑ k ∈ Finset.Icc 0 (m - 1),
              ‖((cβ k : ℂ) * z ^ k) * W (m - 1 - k) z‖ := by
            rw [hsub_eq]; exact norm_sum_le _ _
        _ ≤ ∑ k ∈ Finset.Icc 0 (m - 2),
              ‖((cβ k : ℂ) * z ^ k) * W (m - 1 - k) z‖ := by
            rw [hsplit, Finset.sum_insert hnot]
            simp only [Nat.sub_self, hW0, mul_zero, norm_zero, zero_add, le_refl]
        _ ≤ ∑ k ∈ Finset.Icc 0 (m - 2),
              (C * Cβ * γstar ^ m / ((m - 1).factorial : ℝ)) *
                Real.exp (-((κ : ℂ) * z).re) * (q + ‖z‖) ^ (2 * m - 1) * (γβ / γstar) ^ k := by
            refine Finset.sum_le_sum fun k hk ↦ ?_
            have hk_le := (Finset.mem_Icc.mp hk).2
            have hr1 : 1 ≤ m - 1 - k := by omega
            have hrm : m - 1 - k ≤ m := by omega
            have hWr := hW_bound (m - 1 - k) hr1 hrm z
            rw [show -κ * z.re = -((κ : ℂ) * z).re by simp [neg_mul]]
              at hWr
            have hbase_le : a * ((m - 1 - k : ℕ) : ℝ) + ‖z‖ ≤ q + ‖z‖ := by
              have hrm' : ((m - 1 - k : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast hrm
              dsimp [q]; nlinarith [show (0 : ℝ) ≤ 3 / κ by positivity]
            have hpow_base : (a * ((m - 1 - k : ℕ) : ℝ) + ‖z‖) ^ (2 * (m - 1 - k - 1)) ≤
                (q + ‖z‖) ^ (2 * (m - 2 - k)) := by
              rw [show m - 1 - k - 1 = m - 2 - k by omega]
              exact pow_le_pow_left₀ (by positivity) hbase_le _
            have hfac := inv_factorial_sub_le_right hm2 hk_le
            have hfac_q : 1 / ((m - 2 - k).factorial : ℝ) ≤
                (q + ‖z‖) ^ (k + 1) / ((m - 1).factorial : ℝ) :=
              hfac.trans (div_le_div_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _)
                (by
                  have h1 : ((m - 1 : ℕ) : ℝ) ≤ ((max (m - 1) 1 : ℕ) : ℝ) := by
                    exact_mod_cast le_max_left (m - 1) 1
                  exact h1.trans hm_le_q) _) (by positivity))
            have hz_le : ‖z‖ ^ k ≤ (q + ‖z‖) ^ k :=
              pow_le_pow_left₀ (norm_nonneg _)
                (by dsimp [q]; linarith [show 0 ≤ a * (m : ℝ) + 3 / κ by positivity]) k
            have hpow_comb : (q + ‖z‖) ^ k * ((q + ‖z‖) ^ (k + 1) / ((m - 1).factorial : ℝ)) *
                (q + ‖z‖) ^ (2 * (m - 2 - k)) ≤
                (q + ‖z‖) ^ (2 * m - 1) / ((m - 1).factorial : ℝ) := by
              have hexp_eq : k + (k + 1) + 2 * (m - 2 - k) = 2 * m - 3 := by omega
              have hpow_lt : (q + ‖z‖) ^ (2 * m - 3) ≤ (q + ‖z‖) ^ (2 * m - 1) :=
                pow_le_pow_right₀ hq_ge1 (by omega)
              have hfac_nn : (0 : ℝ) ≤ ((m - 1).factorial : ℝ) := by positivity
              calc (q + ‖z‖) ^ k * ((q + ‖z‖) ^ (k + 1) / ((m - 1).factorial : ℝ)) *
                    (q + ‖z‖) ^ (2 * (m - 2 - k))
                  = ((q + ‖z‖) ^ k * (q + ‖z‖) ^ (k + 1) * (q + ‖z‖) ^ (2 * (m - 2 - k))) /
                      ((m - 1).factorial : ℝ) := by ring
                _ = (q + ‖z‖) ^ (2 * m - 3) / ((m - 1).factorial : ℝ) := by
                      rw [← pow_add, ← pow_add, hexp_eq]
                _ ≤ (q + ‖z‖) ^ (2 * m - 1) / ((m - 1).factorial : ℝ) :=
                      div_le_div_of_nonneg_right hpow_lt hfac_nn
            have hcoeff_norm : ‖(cβ k : ℂ) * z ^ k‖ ≤ Cβ * γβ ^ k * ‖z‖ ^ k := by
              rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_pow]
              exact mul_le_mul_of_nonneg_right (hcβ k) (pow_nonneg (norm_nonneg _) _)
            have hγ_split : γβ ^ k * γstar ^ (m - 1 - k) ≤ γstar ^ m * (γβ / γstar) ^ k := by
              calc γβ ^ k * γstar ^ (m - 1 - k)
                  = γstar ^ (m - 1 - k + k) * (γβ / γstar) ^ k := by
                    rw [pow_add, div_pow]; field_simp [hγstar_pos.ne']
                _ = γstar ^ (m - 1) * (γβ / γstar) ^ k := by
                    rw [show m - 1 - k + k = m - 1 by omega]
                _ ≤ γstar ^ m * (γβ / γstar) ^ k := by
                    gcongr; exacts [hγstar1.le, Nat.sub_le m 1]
            rw [norm_mul]
            calc ‖(cβ k : ℂ) * z ^ k‖ * ‖W (m - 1 - k) z‖
                ≤ (Cβ * γβ ^ k * ‖z‖ ^ k) *
                    (C * γstar ^ (m - 1 - k) * (1 / ((m - 2 - k).factorial : ℝ)) *
                      (q + ‖z‖) ^ (2 * (m - 2 - k)) * Real.exp (-((κ : ℂ) * z).re)) := by
                    refine mul_le_mul hcoeff_norm ?_ (norm_nonneg _) (by positivity)
                    rw [show m - 1 - k - 1 = m - 2 - k by omega] at hWr
                    exact hWr.trans (by gcongr)
              _ = C * Cβ * (γβ ^ k * γstar ^ (m - 1 - k)) * Real.exp (-((κ : ℂ) * z).re) *
                    (‖z‖ ^ k * (1 / ((m - 2 - k).factorial : ℝ)) *
                      (q + ‖z‖) ^ (2 * (m - 2 - k))) := by ring
              _ ≤ C * Cβ * (γstar ^ m * (γβ / γstar) ^ k) * Real.exp (-((κ : ℂ) * z).re) *
                    ((q + ‖z‖) ^ k * ((q + ‖z‖) ^ (k + 1) / ((m - 1).factorial : ℝ)) *
                      (q + ‖z‖) ^ (2 * (m - 2 - k))) := by gcongr
              _ ≤ C * Cβ * (γstar ^ m * (γβ / γstar) ^ k) * Real.exp (-((κ : ℂ) * z).re) *
                    ((q + ‖z‖) ^ (2 * m - 1) / ((m - 1).factorial : ℝ)) := by gcongr
              _ = (C * Cβ * γstar ^ m / ((m - 1).factorial : ℝ)) *
                    Real.exp (-((κ : ℂ) * z).re) * (q + ‖z‖) ^ (2 * m - 1) *
                    (γβ / γstar) ^ k := by ring
        _ = (C * Cβ * γstar ^ m / ((m - 1).factorial : ℝ)) *
              Real.exp (-((κ : ℂ) * z).re) * (q + ‖z‖) ^ (2 * m - 1) *
              ∑ k ∈ Finset.Icc 0 (m - 2), (γβ / γstar) ^ k := by rw [← Finset.mul_sum]
        _ ≤ (C * Cβ * γstar ^ m / ((m - 1).factorial : ℝ)) *
              Real.exp (-((κ : ℂ) * z).re) * (q + ‖z‖) ^ (2 * m - 1) * 2 := by
            gcongr
            have hratio : γβ / γstar ≤ 1 / 2 :=
              (div_le_div_iff₀ hγstar_pos zero_lt_two).mpr (by linarith)
            exact sum_Icc_zero_geom_le (by positivity) hratio (m - 2)
        _ = (C * (2 * Cβ) * γstar ^ m / ((m - 1).factorial : ℝ)) *
              Real.exp (-((κ : ℂ) * z).re) * (q + ‖z‖) ^ (2 * m - 1) := by ring
  dsimp [F, genLayerRHS]
  have htri1 := norm_sub_le
    (∑ k ∈ Finset.Icc 1 (m + 1), ((cα k : ℂ) * z ^ k) * iteratedDeriv 2 (W (m + 1 - k)) z +
      ∑ k ∈ Finset.Icc 1 (m + 1),
        deriv (fun w : ℂ ↦ (cα k : ℂ) * w ^ k) z * deriv (W (m + 1 - k)) z)
    (∑ k ∈ Finset.Icc 0 (m + 1 - 2), ((cβ k : ℂ) * z ^ k) * W (m + 1 - 2 - k) z)
  have htri2 := norm_add_le
    (∑ k ∈ Finset.Icc 1 (m + 1), ((cα k : ℂ) * z ^ k) * iteratedDeriv 2 (W (m + 1 - k)) z)
    (∑ k ∈ Finset.Icc 1 (m + 1),
      deriv (fun w : ℂ ↦ (cα k : ℂ) * w ^ k) z * deriv (W (m + 1 - k)) z)
  calc ‖_‖
      ≤ _ := htri1
    _ ≤ _ := add_le_add htri2 le_rfl
    _ ≤ _ := add_le_add (add_le_add hS1 hS2) hS3
    _ = _ := by dsimp [M_rhs]; ring

/-- Entireness, realness on $\mathbb{R}$, and inductive Cauchy-growth bound for
`leftLayerRHS α β Ut (m + 1)`. -/
theorem leftLayerRHS_differentiable_real_bound {m : ℕ} (hm : 1 ≤ m)
    {α β : ℝ → ℝ} {C γstar a κ Cα γα Cβ γβ : ℝ}
    (hC : 0 < C) (hγstar1 : 1 < γstar) (ha : 1 < a) (hκ : 0 < κ)
    (hCα : 0 < Cα) (hγα : 0 < γα) (hCβ : 0 < Cβ) (hγβ : 0 < γβ)
    (hα : IsAnalyticBoundOnI α Cα γα) (hβ : IsAnalyticBoundOnI β Cβ γβ)
    (hγα_s : 4 * γα ≤ γstar) (hγβ_s : 2 * γβ ≤ γstar)
    {Ut : ℕ → ℂ → ℂ} (hUt0 : ∀ z : ℂ, Ut 0 z = 0)
    (hUt_diff : ∀ r : ℕ, r ≤ m → Differentiable ℂ (Ut r))
    (hUt_real : ∀ r : ℕ, r ≤ m → ∀ x : ℝ, (Ut r (x : ℂ)).im = 0)
    (hUt_bound : ∀ r : ℕ, 1 ≤ r → r ≤ m → ∀ z : ℂ,
      ‖Ut r z‖ ≤ C * γstar ^ r * (1 / ((r - 1).factorial : ℝ)) *
        (a * (r : ℝ) + ‖z‖) ^ (2 * (r - 1)) * Real.exp (-κ * z.re)) :
    Differentiable ℂ (leftLayerRHS α β Ut (m + 1)) ∧
      (∀ x : ℝ, (leftLayerRHS α β Ut (m + 1) (x : ℂ)).im = 0) ∧
      ∀ z : ℂ, ‖leftLayerRHS α β Ut (m + 1) z‖ ≤
        (C * (4 * Real.exp 3 / 9 * κ ^ 2 * Cα * γα +
          2 * Real.exp 2 * κ * Cα * γα + 2 * Cβ) * γstar ^ m / ((m - 1).factorial : ℝ)) *
        Real.exp (-((κ : ℂ) * z).re) * (a * (m : ℝ) + 3 / κ + ‖z‖) ^ (2 * m - 1) := by
  have hgen := funext (leftLayerRHS_eq_gen α β Ut (m + 1))
  have hmain := layerRHS_differentiable_real_bound hm hC hγstar1 ha hκ hCα hγα hCβ hγβ
    hγα_s hγβ_s (fun k ↦ taylor_coeff_bound_point hα (left_mem_Icc.mpr zero_le_one) k)
    (fun k ↦ taylor_coeff_bound_point hβ (left_mem_Icc.mpr zero_le_one) k)
    hUt0 hUt_diff hUt_real hUt_bound
  simpa [← hgen] using hmain

/-- Entireness, realness on $\mathbb{R}$, and inductive Cauchy-growth bound for
`rightLayerRHS α β Uh (m + 1)`. -/
theorem rightLayerRHS_differentiable_real_bound {m : ℕ} (hm : 1 ≤ m)
    {α β : ℝ → ℝ} {C γstar a κ Cα γα Cβ γβ : ℝ}
    (hC : 0 < C) (hγstar1 : 1 < γstar) (ha : 1 < a) (hκ : 0 < κ)
    (hCα : 0 < Cα) (hγα : 0 < γα) (hCβ : 0 < Cβ) (hγβ : 0 < γβ)
    (hα : IsAnalyticBoundOnI α Cα γα) (hβ : IsAnalyticBoundOnI β Cβ γβ)
    (hγα_s : 4 * γα ≤ γstar) (hγβ_s : 2 * γβ ≤ γstar)
    {Uh : ℕ → ℂ → ℂ} (hUh0 : ∀ z : ℂ, Uh 0 z = 0)
    (hUh_diff : ∀ r : ℕ, r ≤ m → Differentiable ℂ (Uh r))
    (hUh_real : ∀ r : ℕ, r ≤ m → ∀ x : ℝ, (Uh r (x : ℂ)).im = 0)
    (hUh_bound : ∀ r : ℕ, 1 ≤ r → r ≤ m → ∀ z : ℂ,
      ‖Uh r z‖ ≤ C * γstar ^ r * (1 / ((r - 1).factorial : ℝ)) *
        (a * (r : ℝ) + ‖z‖) ^ (2 * (r - 1)) * Real.exp (-κ * z.re)) :
    Differentiable ℂ (rightLayerRHS α β Uh (m + 1)) ∧
      (∀ x : ℝ, (rightLayerRHS α β Uh (m + 1) (x : ℂ)).im = 0) ∧
      ∀ z : ℂ, ‖rightLayerRHS α β Uh (m + 1) z‖ ≤
        (C * (4 * Real.exp 3 / 9 * κ ^ 2 * Cα * γα +
          2 * Real.exp 2 * κ * Cα * γα + 2 * Cβ) * γstar ^ m / ((m - 1).factorial : ℝ)) *
        Real.exp (-((κ : ℂ) * z).re) * (a * (m : ℝ) + 3 / κ + ‖z‖) ^ (2 * m - 1) := by
  have hgen := funext (rightLayerRHS_eq_gen α β Uh (m + 1))
  have hcα : ∀ k : ℕ, |(-1 : ℝ) ^ k * (iteratedDerivWithin k α (Icc 0 1) 1 /
      (k.factorial : ℝ))| ≤ Cα * γα ^ k := fun k ↦ by
    rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    exact taylor_coeff_bound_point hα (right_mem_Icc.mpr zero_le_one) k
  have hcβ : ∀ k : ℕ, |(-1 : ℝ) ^ k * (iteratedDerivWithin k β (Icc 0 1) 1 /
      (k.factorial : ℝ))| ≤ Cβ * γβ ^ k := fun k ↦ by
    rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    exact taylor_coeff_bound_point hβ (right_mem_Icc.mpr zero_le_one) k
  have hmain := layerRHS_differentiable_real_bound hm hC hγstar1 ha hκ hCα hγα hCβ hγβ
    hγα_s hγβ_s hcα hcβ hUh0 hUh_diff hUh_real hUh_bound
  simpa [← hgen] using hmain

/-! ### Section 3: Sturm-Liouville Linearity and Fourth-Derivative Strip Chain -/

/-- Action of `SturmLiouvilleOp` on the zero function. -/
theorem sturmLiouvilleOp_zero {α β : ℝ → ℝ} (x : ℝ) :
    SturmLiouvilleOp α β (fun _ ↦ 0) x = 0 := by
  rw [sturmLiouvilleOp_def]
  have h0 : (fun t : ℝ ↦ α t * deriv (fun _ : ℝ ↦ (0 : ℝ)) t) = fun _ ↦ 0 := by
    ext t; simp
  rw [h0, deriv_const]; ring

/-- Additivity of `SturmLiouvilleOp` on $C^\infty([0, 1])$ functions at $x \in (0, 1)$. -/
theorem sturmLiouvilleOp_add {α β f g : ℝ → ℝ}
    (hα : ContDiffOn ℝ ⊤ α (Icc 0 1)) (hf : ContDiffOn ℝ ⊤ f (Icc 0 1))
    (hg : ContDiffOn ℝ ⊤ g (Icc 0 1)) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    SturmLiouvilleOp α β (fun t ↦ f t + g t) x =
      SturmLiouvilleOp α β f x + SturmLiouvilleOp α β g x := by
  rw [sturmLiouvilleOp_def, sturmLiouvilleOp_def, sturmLiouvilleOp_def]
  have hs : UniqueDiffOn ℝ (Icc (0 : ℝ) 1) := uniqueDiffOn_Icc zero_lt_one
  have hα_d : DifferentiableAt ℝ α x :=
    ((hα.of_le (by simp : (1 : ℕ∞ω) ≤ ⊤)).differentiableOn one_ne_zero x
      (Ioo_subset_Icc_self hx)).differentiableAt (Icc_mem_nhds hx.1 hx.2)
  have hd_deriv : ∀ {v : ℝ → ℝ}, ContDiffOn ℝ ⊤ v (Icc 0 1) →
      DifferentiableAt ℝ (deriv v) x := fun {v} hv ↦ by
    have heq : deriv v =ᶠ[𝓝 x] derivWithin v (Icc 0 1) :=
      Filter.eventuallyEq_of_mem (Ioo_mem_nhds hx.1 hx.2) fun y hy ↦ by
        simpa [iteratedDeriv_one, iteratedDerivWithin_one] using
          (iteratedDeriv_eqOn_Ioo_and_abs_le hv 1).1 hy
    rw [heq.differentiableAt_iff, ← iteratedDerivWithin_one]
    exact (hv.differentiableOn_iteratedDerivWithin (by simp) hs x
      (Ioo_subset_Icc_self hx)).differentiableAt (Icc_mem_nhds hx.1 hx.2)
  have hd_val : ∀ {v : ℝ → ℝ}, ContDiffOn ℝ ⊤ v (Icc 0 1) → ∀ t ∈ Ioo (0 : ℝ) 1,
      DifferentiableAt ℝ v t := fun {v} hv t ht ↦
    ((hv.of_le (by simp : (1 : ℕ∞ω) ≤ ⊤)).differentiableOn one_ne_zero t
      (Ioo_subset_Icc_self ht)).differentiableAt (Icc_mem_nhds ht.1 ht.2)
  have hprod_eq : (fun t ↦ α t * deriv (fun r ↦ f r + g r) t) =ᶠ[𝓝 x]
      fun t ↦ α t * deriv f t + α t * deriv g t := by
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with t ht
    rw [deriv_fun_add (hd_val hf t ht) (hd_val hg t ht)]; ring
  rw [hprod_eq.deriv_eq,
    deriv_fun_add (hα_d.fun_mul (hd_deriv hf)) (hα_d.fun_mul (hd_deriv hg))]
  ring

/-- Finite-sum linearity of `SturmLiouvilleOp` on $C^\infty([0, 1])$ functions at $x \in (0, 1)$.
-/
theorem sturmLiouvilleOp_sum {α β : ℝ → ℝ} {ι : Type*} (s : Finset ι)
    (F : ι → ℝ → ℝ) (hα : ContDiffOn ℝ ⊤ α (Icc 0 1))
    (hF : ∀ r ∈ s, ContDiffOn ℝ ⊤ (F r) (Icc 0 1)) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    SturmLiouvilleOp α β (fun t ↦ ∑ r ∈ s, F r t) x =
      ∑ r ∈ s, SturmLiouvilleOp α β (F r) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using sturmLiouvilleOp_zero (α := α) (β := β) x
  | insert a s ha ih =>
    have hFa : ContDiffOn ℝ ⊤ (F a) (Icc 0 1) := hF a (Finset.mem_insert_self a s)
    have hFs : ∀ r ∈ s, ContDiffOn ℝ ⊤ (F r) (Icc 0 1) :=
      fun r hr ↦ hF r (Finset.mem_insert_of_mem hr)
    have hsum_cd : ContDiffOn ℝ ⊤ (fun t ↦ ∑ r ∈ s, F r t) (Icc 0 1) :=
      ContDiffOn.sum hFs
    have hfun : (fun t ↦ ∑ r ∈ insert a s, F r t) =
        fun t ↦ F a t + ∑ r ∈ s, F r t := by
      ext t; exact Finset.sum_insert ha
    rw [hfun, sturmLiouvilleOp_add hα hFa hsum_cd hx, Finset.sum_insert ha, ih hFs]

/-- Additivity of the fourth derivative on $C^\infty([0, 1])$ functions at $x \in (0, 1)$. -/
theorem iteratedDeriv_four_add {f g : ℝ → ℝ}
    (hf : ContDiffOn ℝ ⊤ f (Icc 0 1)) (hg : ContDiffOn ℝ ⊤ g (Icc 0 1))
    {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    iteratedDeriv 4 (fun t ↦ f t + g t) x = iteratedDeriv 4 f x + iteratedDeriv 4 g x := by
  have h1 : ContDiffAt ℝ 4 f x := (hf.of_le le_top).contDiffAt (Icc_mem_nhds hx.1 hx.2)
  have h2 : ContDiffAt ℝ 4 g x := (hg.of_le le_top).contDiffAt (Icc_mem_nhds hx.1 hx.2)
  exact iteratedDeriv_add h1 h2

/-- Finite-sum linearity of the fourth derivative on $C^\infty([0, 1])$ functions at
$x \in (0, 1)$. -/
theorem iteratedDeriv_four_sum {ι : Type*} (s : Finset ι) (F : ι → ℝ → ℝ)
    (hF : ∀ r ∈ s, ContDiffOn ℝ ⊤ (F r) (Icc 0 1)) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    iteratedDeriv 4 (fun t ↦ ∑ r ∈ s, F r t) x = ∑ r ∈ s, iteratedDeriv 4 (F r) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hFa := hF a (Finset.mem_insert_self a s)
    have hFs : ∀ r ∈ s, ContDiffOn ℝ ⊤ (F r) (Icc 0 1) :=
      fun r hr ↦ hF r (Finset.mem_insert_of_mem hr)
    have hsum_cd : ContDiffOn ℝ ⊤ (fun t ↦ ∑ r ∈ s, F r t) (Icc 0 1) :=
      ContDiffOn.sum hFs
    have hfun : (fun t ↦ ∑ r ∈ insert a s, F r t) =
        fun t ↦ F a t + ∑ r ∈ s, F r t := by
      ext t; exact Finset.sum_insert ha
    rw [hfun, iteratedDeriv_four_add hFa hsum_cd hx, Finset.sum_insert ha, ih hFs]

private def kExp (s : ℕ) : ℕ := if s = 0 then 0 else 2 * s + 1

private lemma kExp_max_succ (s : ℕ) : max (kExp s + 2) 3 = kExp (s + 1) := by
  rcases s with _ | s
  · simp [kExp]
  · simp [kExp]; omega

private lemma kExp_le_two_mul_add_one (s : ℕ) : kExp s ≤ 2 * s + 1 := by
  rcases s with _ | s <;> simp [kExp]

private lemma kExp_add_three_sq_le (s : ℕ) : ((kExp s : ℝ) + 3) ^ 2 ≤ 4 * ((s : ℝ) + 2) ^ 2 := by
  have h1 : (kExp s : ℝ) + 3 ≤ 2 * ((s : ℝ) + 2) := by
    rcases s with _ | s
    · simp [kExp]; norm_num
    · simp [kExp]; linarith
  have hnn : 0 ≤ (kExp s : ℝ) + 3 := by positivity
  calc ((kExp s : ℝ) + 3) ^ 2 ≤ (2 * ((s : ℝ) + 2)) ^ 2 := pow_le_pow_left₀ hnn h1 2
    _ = 4 * ((s : ℝ) + 2) ^ 2 := by ring

private lemma iteratedDerivWithin_iteratedDerivWithin_Icc {w : ℝ → ℝ}
    (_hw : ContDiffOn ℝ ⊤ w (Icc (0 : ℝ) 1)) (n m : ℕ) :
    EqOn (iteratedDerivWithin n (iteratedDerivWithin m w (Icc 0 1)) (Icc 0 1))
      (iteratedDerivWithin (n + m) w (Icc 0 1)) (Icc 0 1) := by
  induction n with
  | zero => intro x _; simp
  | succ n ih =>
    intro x hx
    rw [iteratedDerivWithin_succ, show n + 1 + m = (n + m) + 1 by omega, iteratedDerivWithin_succ]
    exact derivWithin_congr ih (ih hx)

private lemma exists_sl_fourthDeriv_next {α β : ℝ → ℝ} {Cα γα Cβ γβ αmin R₀ C_step : ℝ}
    (hCα : 0 < Cα) (hγα : 0 < γα) (hCβ : 0 < Cβ) (hγβ : 0 < γβ)
    (hα : IsAnalyticBoundOnI α Cα γα) (hβ : IsAnalyticBoundOnI β Cβ γβ)
    (hαmin : 0 < αmin) (hα_lb : ∀ x ∈ Icc (0 : ℝ) 1, αmin ≤ α x)
    (hβ_lb : ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ β x)
    (hR₀ : 0 < R₀) (hC_step : 0 < C_step)
    (hstep : ∀ (V w : ℝ → ℝ) (V_ext : ℂ → ℂ) (m : ℕ) (M_V : ℝ),
      0 ≤ M_V →
      ContDiffOn ℝ ⊤ V (Icc (0 : ℝ) 1) →
      ContDiffOn ℝ ⊤ w (Icc (0 : ℝ) 1) →
      (∀ x ∈ Ioo (0 : ℝ) 1, SturmLiouvilleOp α β w x = -iteratedDeriv 4 V x) →
      DifferentiableOn ℂ V_ext (stripDomain R₀) →
      (∀ x ∈ Icc (0 : ℝ) 1, V_ext (x : ℂ) = (V x : ℂ)) →
      (∀ z ∈ stripDomain R₀, ‖V_ext z‖ ≤ M_V * (R₀ / stripDist R₀ z) ^ m) →
      ∃ W : ℂ → ℂ,
        DifferentiableOn ℂ W (stripDomain R₀) ∧
        (∀ x ∈ Icc (0 : ℝ) 1, W (x : ℂ) = (w x : ℂ)) ∧
        ∀ z ∈ stripDomain R₀,
          ‖W z‖ ≤ C_step * (|w 0| + |w 1| + ((m : ℝ) + 3) ^ 2 / R₀ ^ 2 * M_V) *
            (R₀ / stripDist R₀ z) ^ (max (m + 2) 3))
    (s : ℕ) (M_w : ℝ) (hMw : 0 ≤ M_w) {w : ℝ → ℝ} (hw : ContDiffOn ℝ ⊤ w (Icc 0 1))
    {W : ℂ → ℂ} (hW_diff : DifferentiableOn ℂ W (stripDomain R₀))
    (hW_eq : ∀ x ∈ Icc (0 : ℝ) 1, W (x : ℂ) = (w x : ℂ))
    (hW_bd : ∀ z ∈ stripDomain R₀, ‖W z‖ ≤ M_w * (R₀ / stripDist R₀ z) ^ kExp s) :
    ∃ p : (ℝ → ℝ) × (ℂ → ℂ),
      ContDiffOn ℝ ⊤ p.1 (Icc 0 1) ∧
      (∀ x ∈ Ioo (0 : ℝ) 1, SturmLiouvilleOp α β p.1 x = -iteratedDeriv 4 w x) ∧
      p.1 0 = 0 ∧ p.1 1 = 0 ∧
      DifferentiableOn ℂ p.2 (stripDomain R₀) ∧
      (∀ x ∈ Icc (0 : ℝ) 1, p.2 (x : ℂ) = (p.1 x : ℂ)) ∧
      ∀ z ∈ stripDomain R₀,
        ‖p.2 z‖ ≤ (4 * C_step / R₀ ^ 2 * ((s : ℝ) + 2) ^ 2 * M_w) *
          (R₀ / stripDist R₀ z) ^ kExp (s + 1) := by
  let S : Set ℝ := Icc 0 1
  have hS : UniqueDiffOn ℝ S := uniqueDiffOn_Icc zero_lt_one
  let g : ℝ → ℝ := fun x ↦ -iteratedDerivWithin 4 w S x
  let E₁ : ℝ := Real.exp 1
  let Cg : ℝ := max (24 * M_w * E₁ ^ kExp s * (E₁ / R₀) ^ 4) 1
  let γg : ℝ := 16 * (E₁ / R₀)
  have hE₁ : 0 < E₁ := Real.exp_pos 1
  have hCg : 0 < Cg := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hγg : 0 < γg := by positivity
  have hg_cd : ContDiffOn ℝ ⊤ g S := (contDiffOn_iteratedDerivWithin hS hw 4).neg
  have hg_an : IsAnalyticBoundOnI g Cg γg := by
    rw [isAnalyticBoundOnI_def]
    refine ⟨hg_cd, fun n ↦ ?_⟩
    apply supNormI_le (by positivity)
    intro x hx
    have hneg_eq : iteratedDerivWithin n g S x = -iteratedDerivWithin (n + 4) w S x := by
      have h1 : g = -iteratedDerivWithin 4 w S := rfl
      rw [h1, iteratedDerivWithin_neg, iteratedDerivWithin_iteratedDerivWithin_Icc hw n 4 hx]
    rw [hneg_eq, abs_neg]
    have hw4_cont : ContinuousOn (iteratedDerivWithin (n + 4) w S) S :=
      hw.continuousOn_iteratedDerivWithin (by simp) hS
    have h4 := (abs_le_supNormI hw4_cont hx).trans
      (supNormI_iteratedDerivWithin_of_strip_weight hR₀ hMw hw hW_diff hW_eq hW_bd (n + 4))
    have hCg_ge : 24 * M_w * E₁ ^ kExp s * (E₁ / R₀) ^ 4 ≤ Cg := le_max_left _ _
    have hfac4 := factorial_add4_le n
    calc |iteratedDerivWithin (n + 4) w S x|
        ≤ M_w * E₁ ^ kExp s * (E₁ / R₀) ^ (n + 4) * ((n + 4).factorial : ℝ) := h4
      _ ≤ M_w * E₁ ^ kExp s * ((E₁ / R₀) ^ n * (E₁ / R₀) ^ 4) *
            (24 * (16 : ℝ) ^ n * (n.factorial : ℝ)) := by rw [pow_add]; gcongr
      _ = (24 * M_w * E₁ ^ kExp s * (E₁ / R₀) ^ 4) * γg ^ n * (n.factorial : ℝ) := by
          dsimp [γg]; rw [mul_pow]; ring
      _ ≤ Cg * γg ^ n * (n.factorial : ℝ) := by gcongr
  obtain ⟨w', hw'_cd, hw'_ode_g, hw'0, hw'1⟩ :=
    exists_sturmLiouville_sol hCα hγα hCβ hγβ hCg hγg hα hβ hg_an hαmin hα_lb hβ_lb 0 0
  have hw'_ode : ∀ x ∈ Ioo (0 : ℝ) 1, SturmLiouvilleOp α β w' x = -iteratedDeriv 4 w x := by
    intro x hx
    rw [hw'_ode_g x hx]
    dsimp [g]
    rw [(iteratedDeriv_eqOn_Ioo_and_abs_le hw 4).1 hx]
  obtain ⟨W', hW'_diff, hW'_eq, hW'_bd⟩ :=
    hstep w w' W (kExp s) M_w hMw hw hw'_cd hw'_ode hW_diff hW_eq hW_bd
  refine ⟨(w', W'), hw'_cd, hw'_ode, hw'0, hw'1, hW'_diff, hW'_eq, fun z hz ↦ ?_⟩
  have hz_bd := hW'_bd z hz
  rw [hw'0, hw'1, abs_zero, zero_add, zero_add, kExp_max_succ] at hz_bd
  have hcoef : C_step * (((kExp s : ℝ) + 3) ^ 2 / R₀ ^ 2 * M_w) ≤
      4 * C_step / R₀ ^ 2 * ((s : ℝ) + 2) ^ 2 * M_w := by
    have hsq := kExp_add_three_sq_le s
    calc C_step * (((kExp s : ℝ) + 3) ^ 2 / R₀ ^ 2 * M_w)
        ≤ C_step * ((4 * ((s : ℝ) + 2) ^ 2) / R₀ ^ 2 * M_w) := by gcongr
      _ = 4 * C_step / R₀ ^ 2 * ((s : ℝ) + 2) ^ 2 * M_w := by ring
  exact hz_bd.trans (mul_le_mul_of_nonneg_right hcoef
    (pow_nonneg (div_nonneg hR₀.le (stripDist_pos hz).le) _))

private noncomputable def iterMSeq (R₀ C_step M₀ : ℝ) (s : ℕ) : ℝ :=
  (4 * C_step / R₀ ^ 2) ^ s * ((s + 1).factorial : ℝ) ^ 2 * M₀

private lemma iterMSeq_succ (R₀ C_step M₀ : ℝ) (s : ℕ) :
    4 * C_step / R₀ ^ 2 * ((s : ℝ) + 2) ^ 2 * iterMSeq R₀ C_step M₀ s =
      iterMSeq R₀ C_step M₀ (s + 1) := by
  dsimp [iterMSeq]
  have hfac : ((s + 2).factorial : ℝ) = ((s : ℝ) + 2) * ((s + 1).factorial : ℝ) := by
    rw [show s + 2 = (s + 1) + 1 by omega, Nat.factorial_succ]
    push_cast; ring
  rw [hfac, pow_succ]
  ring

private noncomputable def iterFourthDerivChain {α β : ℝ → ℝ} {Cα γα Cβ γβ αmin R₀ C_step : ℝ}
    (hCα : 0 < Cα) (hγα : 0 < γα) (hCβ : 0 < Cβ) (hγβ : 0 < γβ)
    (hα : IsAnalyticBoundOnI α Cα γα) (hβ : IsAnalyticBoundOnI β Cβ γβ)
    (hαmin : 0 < αmin) (hα_lb : ∀ x ∈ Icc (0 : ℝ) 1, αmin ≤ α x)
    (hβ_lb : ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ β x)
    (hR₀ : 0 < R₀) (hC_step : 0 < C_step)
    (hstep : ∀ (V w : ℝ → ℝ) (V_ext : ℂ → ℂ) (m : ℕ) (M_V : ℝ),
      0 ≤ M_V → ContDiffOn ℝ ⊤ V (Icc (0 : ℝ) 1) → ContDiffOn ℝ ⊤ w (Icc (0 : ℝ) 1) →
      (∀ x ∈ Ioo (0 : ℝ) 1, SturmLiouvilleOp α β w x = -iteratedDeriv 4 V x) →
      DifferentiableOn ℂ V_ext (stripDomain R₀) →
      (∀ x ∈ Icc (0 : ℝ) 1, V_ext (x : ℂ) = (V x : ℂ)) →
      (∀ z ∈ stripDomain R₀, ‖V_ext z‖ ≤ M_V * (R₀ / stripDist R₀ z) ^ m) →
      ∃ W : ℂ → ℂ, DifferentiableOn ℂ W (stripDomain R₀) ∧
        (∀ x ∈ Icc (0 : ℝ) 1, W (x : ℂ) = (w x : ℂ)) ∧
        ∀ z ∈ stripDomain R₀,
          ‖W z‖ ≤ C_step * (|w 0| + |w 1| + ((m : ℝ) + 3) ^ 2 / R₀ ^ 2 * M_V) *
            (R₀ / stripDist R₀ z) ^ (max (m + 2) 3))
    {M₀ : ℝ} (hM₀ : 0 ≤ M₀) {w₀ : ℝ → ℝ} (hw₀ : ContDiffOn ℝ ⊤ w₀ (Icc 0 1))
    {W₀ : ℂ → ℂ} (hW₀_diff : DifferentiableOn ℂ W₀ (stripDomain R₀))
    (hW₀_eq : ∀ x ∈ Icc (0 : ℝ) 1, W₀ (x : ℂ) = (w₀ x : ℂ))
    (hW₀_bd : ∀ z ∈ stripDomain R₀, ‖W₀ z‖ ≤ M₀ * (R₀ / stripDist R₀ z) ^ kExp 0) :
    ∀ s : ℕ, { p : (ℝ → ℝ) × (ℂ → ℂ) //
      ContDiffOn ℝ ⊤ p.1 (Icc 0 1) ∧
      DifferentiableOn ℂ p.2 (stripDomain R₀) ∧
      (∀ x ∈ Icc (0 : ℝ) 1, p.2 (x : ℂ) = (p.1 x : ℂ)) ∧
      (∀ z ∈ stripDomain R₀,
        ‖p.2 z‖ ≤ iterMSeq R₀ C_step M₀ s * (R₀ / stripDist R₀ z) ^ kExp s) }
  | 0 => ⟨(w₀, W₀), hw₀, hW₀_diff, hW₀_eq, fun z hz ↦ by
      simpa [iterMSeq, kExp] using hW₀_bd z hz⟩
  | s + 1 =>
    let cur := iterFourthDerivChain hCα hγα hCβ hγβ hα hβ hαmin hα_lb hβ_lb hR₀ hC_step hstep
      hM₀ hw₀ hW₀_diff hW₀_eq hW₀_bd s
    let hMs : 0 ≤ iterMSeq R₀ C_step M₀ s := by dsimp [iterMSeq]; positivity
    let hex := exists_sl_fourthDeriv_next hCα hγα hCβ hγβ hα hβ hαmin hα_lb hβ_lb hR₀ hC_step
      hstep s (iterMSeq R₀ C_step M₀ s) hMs cur.2.1 cur.2.2.1 cur.2.2.2.1 cur.2.2.2.2
    let p := Classical.choose hex
    let hspec := Classical.choose_spec hex
    ⟨p, hspec.1, hspec.2.2.2.2.1, hspec.2.2.2.2.2.1, fun z hz ↦ by
      rw [← iterMSeq_succ]
      exact hspec.2.2.2.2.2.2 z hz⟩

private lemma iterFourthDerivChain_succ_ode {α β : ℝ → ℝ} {Cα γα Cβ γβ αmin R₀ C_step : ℝ}
    (hCα : 0 < Cα) (hγα : 0 < γα) (hCβ : 0 < Cβ) (hγβ : 0 < γβ)
    (hα : IsAnalyticBoundOnI α Cα γα) (hβ : IsAnalyticBoundOnI β Cβ γβ)
    (hαmin : 0 < αmin) (hα_lb : ∀ x ∈ Icc (0 : ℝ) 1, αmin ≤ α x)
    (hβ_lb : ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ β x)
    (hR₀ : 0 < R₀) (hC_step : 0 < C_step)
    (hstep : ∀ (V w : ℝ → ℝ) (V_ext : ℂ → ℂ) (m : ℕ) (M_V : ℝ),
      0 ≤ M_V → ContDiffOn ℝ ⊤ V (Icc (0 : ℝ) 1) → ContDiffOn ℝ ⊤ w (Icc (0 : ℝ) 1) →
      (∀ x ∈ Ioo (0 : ℝ) 1, SturmLiouvilleOp α β w x = -iteratedDeriv 4 V x) →
      DifferentiableOn ℂ V_ext (stripDomain R₀) →
      (∀ x ∈ Icc (0 : ℝ) 1, V_ext (x : ℂ) = (V x : ℂ)) →
      (∀ z ∈ stripDomain R₀, ‖V_ext z‖ ≤ M_V * (R₀ / stripDist R₀ z) ^ m) →
      ∃ W : ℂ → ℂ, DifferentiableOn ℂ W (stripDomain R₀) ∧
        (∀ x ∈ Icc (0 : ℝ) 1, W (x : ℂ) = (w x : ℂ)) ∧
        ∀ z ∈ stripDomain R₀,
          ‖W z‖ ≤ C_step * (|w 0| + |w 1| + ((m : ℝ) + 3) ^ 2 / R₀ ^ 2 * M_V) *
            (R₀ / stripDist R₀ z) ^ (max (m + 2) 3))
    {M₀ : ℝ} (hM₀ : 0 ≤ M₀) {w₀ : ℝ → ℝ} (hw₀ : ContDiffOn ℝ ⊤ w₀ (Icc 0 1))
    {W₀ : ℂ → ℂ} (hW₀_diff : DifferentiableOn ℂ W₀ (stripDomain R₀))
    (hW₀_eq : ∀ x ∈ Icc (0 : ℝ) 1, W₀ (x : ℂ) = (w₀ x : ℂ))
    (hW₀_bd : ∀ z ∈ stripDomain R₀, ‖W₀ z‖ ≤ M₀ * (R₀ / stripDist R₀ z) ^ kExp 0)
    (s : ℕ) :
    let ch := iterFourthDerivChain hCα hγα hCβ hγβ hα hβ hαmin hα_lb hβ_lb hR₀ hC_step hstep
      hM₀ hw₀ hW₀_diff hW₀_eq hW₀_bd
    (∀ x ∈ Ioo (0 : ℝ) 1, SturmLiouvilleOp α β (ch (s + 1)).1.1 x =
      -iteratedDeriv 4 (ch s).1.1 x) ∧
      (ch (s + 1)).1.1 0 = 0 ∧ (ch (s + 1)).1.1 1 = 0 := by
  dsimp only
  let ch := iterFourthDerivChain hCα hγα hCβ hγβ hα hβ hαmin hα_lb hβ_lb hR₀ hC_step hstep
    hM₀ hw₀ hW₀_diff hW₀_eq hW₀_bd
  let cur := ch s
  have hMs : 0 ≤ iterMSeq R₀ C_step M₀ s := by dsimp [iterMSeq]; positivity
  let hex := exists_sl_fourthDeriv_next hCα hγα hCβ hγβ hα hβ hαmin hα_lb hβ_lb hR₀ hC_step
    hstep s (iterMSeq R₀ C_step M₀ s) hMs cur.2.1 cur.2.2.1 cur.2.2.2.1 cur.2.2.2.2
  have hspec := Classical.choose_spec hex
  exact ⟨hspec.2.1, hspec.2.2.1, hspec.2.2.2.1⟩

/-- Iterated Sturm-Liouville chain starting from `(w₀, W₀)` solving
$-(\alpha w_{s+1}')' + \beta w_{s+1} = -w_s^{(4)}$ with homogeneous boundary conditions and
uniform strip derivative estimates. -/
theorem exists_fourthDeriv_sl_chain {α β : ℝ → ℝ} {Cα γα Cβ γβ αmin R₀ C_step : ℝ}
    (hCα : 0 < Cα) (hγα : 0 < γα) (hCβ : 0 < Cβ) (hγβ : 0 < γβ)
    (hα : IsAnalyticBoundOnI α Cα γα) (hβ : IsAnalyticBoundOnI β Cβ γβ)
    (hαmin : 0 < αmin) (hα_lb : ∀ x ∈ Icc (0 : ℝ) 1, αmin ≤ α x)
    (hβ_lb : ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ β x)
    (hR₀ : 0 < R₀) (hC_step : 0 < C_step)
    (hstep : ∀ (V w : ℝ → ℝ) (V_ext : ℂ → ℂ) (m : ℕ) (M_V : ℝ),
      0 ≤ M_V → ContDiffOn ℝ ⊤ V (Icc (0 : ℝ) 1) → ContDiffOn ℝ ⊤ w (Icc (0 : ℝ) 1) →
      (∀ x ∈ Ioo (0 : ℝ) 1, SturmLiouvilleOp α β w x = -iteratedDeriv 4 V x) →
      DifferentiableOn ℂ V_ext (stripDomain R₀) →
      (∀ x ∈ Icc (0 : ℝ) 1, V_ext (x : ℂ) = (V x : ℂ)) →
      (∀ z ∈ stripDomain R₀, ‖V_ext z‖ ≤ M_V * (R₀ / stripDist R₀ z) ^ m) →
      ∃ W : ℂ → ℂ, DifferentiableOn ℂ W (stripDomain R₀) ∧
        (∀ x ∈ Icc (0 : ℝ) 1, W (x : ℂ) = (w x : ℂ)) ∧
        ∀ z ∈ stripDomain R₀,
          ‖W z‖ ≤ C_step * (|w 0| + |w 1| + ((m : ℝ) + 3) ^ 2 / R₀ ^ 2 * M_V) *
            (R₀ / stripDist R₀ z) ^ (max (m + 2) 3))
    {M₀ : ℝ} (hM₀ : 0 ≤ M₀) {w₀ : ℝ → ℝ} (hw₀ : ContDiffOn ℝ ⊤ w₀ (Icc 0 1))
    {W₀ : ℂ → ℂ} (hW₀_diff : DifferentiableOn ℂ W₀ (stripDomain R₀))
    (hW₀_eq : ∀ x ∈ Icc (0 : ℝ) 1, W₀ (x : ℂ) = (w₀ x : ℂ))
    (hW₀_bd : ∀ z ∈ stripDomain R₀, ‖W₀ z‖ ≤ M₀) :
    ∃ w : ℕ → ℝ → ℝ,
      w 0 = w₀ ∧
      (∀ s : ℕ, ContDiffOn ℝ ⊤ (w s) (Icc 0 1)) ∧
      (∀ s : ℕ, (∀ x ∈ Ioo (0 : ℝ) 1,
        SturmLiouvilleOp α β (w (s + 1)) x = -iteratedDeriv 4 (w s) x) ∧
        w (s + 1) 0 = 0 ∧ w (s + 1) 1 = 0) ∧
      ∀ s n : ℕ, supNormI (iteratedDerivWithin n (w s) (Icc 0 1)) ≤
        (4 * C_step / R₀ ^ 2) ^ s * ((s + 1).factorial : ℝ) ^ 2 * M₀ *
          Real.exp 1 * (Real.exp 1 ^ 2) ^ s * (Real.exp 1 / R₀) ^ n * (n.factorial : ℝ) := by
  have hW₀_bd' : ∀ z ∈ stripDomain R₀, ‖W₀ z‖ ≤ M₀ * (R₀ / stripDist R₀ z) ^ kExp 0 :=
    fun z hz ↦ by simpa [kExp] using hW₀_bd z hz
  let ch := iterFourthDerivChain hCα hγα hCβ hγβ hα hβ hαmin hα_lb hβ_lb hR₀ hC_step hstep
    hM₀ hw₀ hW₀_diff hW₀_eq hW₀_bd'
  refine ⟨fun s ↦ (ch s).1.1, rfl, fun s ↦ (ch s).2.1, ?_, fun s n ↦ ?_⟩
  · intro s
    exact iterFourthDerivChain_succ_ode hCα hγα hCβ hγβ hα hβ hαmin hα_lb hβ_lb hR₀ hC_step
      hstep hM₀ hw₀ hW₀_diff hW₀_eq hW₀_bd' s
  · have hMs : 0 ≤ iterMSeq R₀ C_step M₀ s := by dsimp [iterMSeq]; positivity
    have hstrip := supNormI_iteratedDerivWithin_of_strip_weight hR₀ hMs
      (ch s).2.1 (ch s).2.2.1 (ch s).2.2.2.1 (ch s).2.2.2.2 n
    have hE₁ : 1 ≤ Real.exp 1 := Real.one_le_exp zero_le_one
    have hEk : (Real.exp 1) ^ kExp s ≤ Real.exp 1 * (Real.exp 1 ^ 2) ^ s := by
      have h1 : (Real.exp 1) ^ kExp s ≤ (Real.exp 1) ^ (2 * s + 1) :=
        pow_le_pow_right₀ hE₁ (kExp_le_two_mul_add_one s)
      rw [pow_add, pow_one, pow_mul] at h1
      linarith
    calc supNormI (iteratedDerivWithin n (ch s).1.1 (Icc 0 1))
        ≤ iterMSeq R₀ C_step M₀ s * (Real.exp 1) ^ kExp s *
            (Real.exp 1 / R₀) ^ n * (n.factorial : ℝ) := hstrip
      _ ≤ iterMSeq R₀ C_step M₀ s * (Real.exp 1 * (Real.exp 1 ^ 2) ^ s) *
            (Real.exp 1 / R₀) ^ n * (n.factorial : ℝ) := by gcongr
      _ = (4 * C_step / R₀ ^ 2) ^ s * ((s + 1).factorial : ℝ) ^ 2 * M₀ *
            Real.exp 1 * (Real.exp 1 ^ 2) ^ s * (Real.exp 1 / R₀) ^ n * (n.factorial : ℝ) := by
          dsimp [iterMSeq]; ring

/-- All iterated derivatives within $[0, 1]$ of the zero function vanish on $[0, 1]$. -/
theorem iteratedDerivWithin_zero_on_I (n : ℕ) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    iteratedDerivWithin n (fun _ : ℝ ↦ (0 : ℝ)) (Icc 0 1) x = 0 := by
  induction n generalizing x with
  | zero => rw [iteratedDerivWithin_zero]
  | succ n ih =>
    rw [iteratedDerivWithin_succ]
    exact ((hasDerivWithinAt_const x (Icc (0 : ℝ) 1) (0 : ℝ)).congr
      (fun y hy ↦ ih hy) (ih hx)).derivWithin
      (uniqueDiffOn_Icc zero_lt_one x hx)

/-- Iterated homogeneous-forcing Sturm-Liouville chain with boundary data `(gm, gp)` at
$s = 0$ and factorial-power derivative estimates for the asymptotic triple construction. -/
theorem exists_hom_sl_chain {α β : ℝ → ℝ}
    {Cα γα Cβ γβ αmin R₀ C_base C_step a γstar C K : ℝ}
    (hCα : 0 < Cα) (hγα : 0 < γα) (hCβ : 0 < Cβ) (hγβ : 0 < γβ)
    (hα : IsAnalyticBoundOnI α Cα γα) (hβ : IsAnalyticBoundOnI β Cβ γβ)
    (hαmin : 0 < αmin) (hα_lb : ∀ x ∈ Icc (0 : ℝ) 1, αmin ≤ α x)
    (hβ_lb : ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ β x)
    (hR₀ : 0 < R₀) (hC_base : 0 < C_base) (hC_step : 0 < C_step)
    (ha_gt1 : 1 < a) (hγstar_gt1 : 1 < γstar) (hC_gt1 : 1 < C)
    (hK_R₀ : Real.exp 1 / R₀ ≤ K)
    (hC_base_a : 8 * Real.exp 1 * C_base ≤ a ^ 2)
    (hC_step_a : 32 * C_step * (Real.exp 1) ^ 2 / R₀ ^ 2 ≤ a ^ 4)
    (hbase : ∀ (g : ℝ → ℝ) (g_ext : ℂ → ℂ) (w : ℝ → ℝ) (Mg : ℝ),
      0 ≤ Mg → ContDiffOn ℝ ⊤ g (Icc 0 1) → ContDiffOn ℝ ⊤ w (Icc 0 1) →
      (∀ x ∈ Ioo (0 : ℝ) 1, SturmLiouvilleOp α β w x = g x) →
      DifferentiableOn ℂ g_ext (stripDomain R₀) →
      (∀ x ∈ Icc (0 : ℝ) 1, g_ext (x : ℂ) = (g x : ℂ)) →
      (∀ z ∈ stripDomain R₀, ‖g_ext z‖ ≤ Mg) →
      ∃ W : ℂ → ℂ, DifferentiableOn ℂ W (stripDomain R₀) ∧
        (∀ x ∈ Icc (0 : ℝ) 1, W (x : ℂ) = (w x : ℂ)) ∧
        ∀ z ∈ stripDomain R₀, ‖W z‖ ≤ C_base * (Mg + |w 0| + |w 1|))
    (hstep : ∀ (V w : ℝ → ℝ) (V_ext : ℂ → ℂ) (m : ℕ) (M_V : ℝ),
      0 ≤ M_V → ContDiffOn ℝ ⊤ V (Icc 0 1) → ContDiffOn ℝ ⊤ w (Icc 0 1) →
      (∀ x ∈ Ioo (0 : ℝ) 1, SturmLiouvilleOp α β w x = -iteratedDeriv 4 V x) →
      DifferentiableOn ℂ V_ext (stripDomain R₀) →
      (∀ x ∈ Icc (0 : ℝ) 1, V_ext (x : ℂ) = (V x : ℂ)) →
      (∀ z ∈ stripDomain R₀, ‖V_ext z‖ ≤ M_V * (R₀ / stripDist R₀ z) ^ m) →
      ∃ W : ℂ → ℂ, DifferentiableOn ℂ W (stripDomain R₀) ∧
        (∀ x ∈ Icc (0 : ℝ) 1, W (x : ℂ) = (w x : ℂ)) ∧
        ∀ z ∈ stripDomain R₀,
          ‖W z‖ ≤ C_step * (|w 0| + |w 1| + ((m : ℝ) + 3) ^ 2 / R₀ ^ 2 * M_V) *
            (R₀ / stripDist R₀ z) ^ (max (m + 2) 3))
    {m : ℕ} (hm : 1 ≤ m) {gm gp : ℝ}
    (hbc_bound : |gm| + |gp| ≤
      2 * C * γstar ^ m * (1 / ((m - 1).factorial : ℝ)) * (a * (m : ℝ)) ^ (2 * (m - 1))) :
    ∃ H : ℕ → ℝ → ℝ,
      (∀ s : ℕ, ContDiffOn ℝ ⊤ (H s) (Icc 0 1)) ∧
      (∀ x ∈ Ioo (0 : ℝ) 1, SturmLiouvilleOp α β (H 0) x = 0) ∧
      H 0 0 = gm ∧ H 0 1 = gp ∧
      (∀ s : ℕ, (∀ x ∈ Ioo (0 : ℝ) 1,
        SturmLiouvilleOp α β (H (s + 1)) x = -iteratedDeriv 4 (H s) x) ∧
        H (s + 1) 0 = 0 ∧ H (s + 1) 1 = 0) ∧
      ∀ s n : ℕ, supNormI (iteratedDerivWithin n (H s) (Icc 0 1)) ≤
        (C / 4) * (1 / 2 : ℝ) ^ s *
          (γstar ^ (m + 2 * s) * a ^ (2 * (m + 2 * s)) *
            ((m + 2 * s : ℕ) : ℝ) ^ (2 * (m + 2 * s)) / ((m + 2 * s).factorial : ℝ)) *
          K ^ n * (n.factorial : ℝ) := by
  have hg0 : IsAnalyticBoundOnI (fun _ : ℝ ↦ (0 : ℝ)) 1 1 := by
    rw [isAnalyticBoundOnI_def]
    refine ⟨contDiffOn_const, fun n ↦ ?_⟩
    apply supNormI_le (by positivity)
    intro x hx
    rw [iteratedDerivWithin_zero_on_I n hx, abs_zero]
    positivity
  obtain ⟨w₀, hw₀_cd, hw₀_ode, hw₀_0, hw₀_1⟩ :=
    exists_sturmLiouville_sol hCα hγα hCβ hγβ zero_lt_one zero_lt_one
      hα hβ hg0 hαmin hα_lb hβ_lb gm gp
  obtain ⟨W₀, hW₀_diff, hW₀_eq, hW₀_bd⟩ :=
    hbase (fun _ ↦ 0) (fun _ ↦ 0) w₀ 0 le_rfl contDiffOn_const hw₀_cd hw₀_ode
      (differentiableOn_const 0) (fun _ _ ↦ rfl) (fun _ _ ↦ by simp)
  set M₀ : ℝ := C_base * (|gm| + |gp|)
  have hM₀ : 0 ≤ M₀ := mul_nonneg hC_base.le (add_nonneg (abs_nonneg gm) (abs_nonneg gp))
  have hW₀_bd' : ∀ z ∈ stripDomain R₀, ‖W₀ z‖ ≤ M₀ := fun z hz ↦ by
    have h1 := hW₀_bd z hz
    rw [zero_add, hw₀_0, hw₀_1] at h1
    exact h1
  obtain ⟨H, hH0_eq, hH_cd, hHs_ode, hH_strip⟩ :=
    exists_fourthDeriv_sl_chain hCα hγα hCβ hγβ hα hβ hαmin hα_lb hβ_lb hR₀ hC_step hstep
      hM₀ hw₀_cd hW₀_diff hW₀_eq hW₀_bd'
  refine ⟨H, hH_cd, ?_, ?_, ?_, hHs_ode, fun s n ↦ ?_⟩
  · simpa [hH0_eq] using hw₀_ode
  · simpa [hH0_eq] using hw₀_0
  · simpa [hH0_eq] using hw₀_1
  · let E₁ : ℝ := Real.exp 1
    have hE₁_pos : 0 < E₁ := Real.exp_pos 1
    have ha_pos : 0 < a := lt_trans zero_lt_one ha_gt1
    have hγstar_pos : 0 < γstar := lt_trans zero_lt_one hγstar_gt1
    have hC_pos : 0 < C := lt_trans zero_lt_one hC_gt1
    have hK_pos : 0 < K := lt_of_lt_of_le (div_pos hE₁_pos hR₀) hK_R₀
    have hK_ge : E₁ / R₀ ≤ K := hK_R₀
    have hM₀_bd : M₀ ≤ 2 * C_base * C * γstar ^ m / ((m - 1).factorial : ℝ) *
        a ^ (2 * (m - 1)) * (m : ℝ) ^ (2 * (m - 1)) := by
      dsimp [M₀]
      calc C_base * (|gm| + |gp|)
          ≤ C_base * (2 * C * γstar ^ m * (1 / ((m - 1).factorial : ℝ)) *
              (a * (m : ℝ)) ^ (2 * (m - 1))) :=
            mul_le_mul_of_nonneg_left hbc_bound hC_base.le
        _ = _ := by rw [mul_pow]; ring
    let j := m + 2 * s
    have hj_pos : 1 ≤ j := by dsimp [j]; omega
    have hcomb : ((s + 1).factorial : ℝ) ^ 2 * (j.factorial : ℝ) / ((m - 1).factorial : ℝ) *
        (m : ℝ) ^ (2 * (m - 1)) ≤ (j : ℝ) ^ (2 * j) := by
      have hm_le_j : (m : ℝ) ≤ (j : ℝ) := by
        dsimp [j]; exact_mod_cast Nat.le_add_right m (2 * s)
      have hj_ge1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj_pos
      have hs_fac : ((s + 1).factorial : ℝ) ^ 2 ≤ (j : ℝ) ^ (2 * s) := by
        rcases eq_or_lt_of_le (Nat.zero_le s) with rfl | hs_pos
        · simp
        · have h1 := succ_factorial_le_two_mul_pow s hs_pos
          have h2 : 2 * (s : ℝ) ≤ (j : ℝ) := by dsimp [j]; push_cast; linarith
          calc ((s + 1).factorial : ℝ) ^ 2 ≤ ((2 * (s : ℝ)) ^ s) ^ 2 :=
                pow_le_pow_left₀ (by positivity) h1 2
            _ ≤ ((j : ℝ) ^ s) ^ 2 := pow_le_pow_left₀ (by positivity)
                (pow_le_pow_left₀ (by positivity) h2 s) 2
            _ = (j : ℝ) ^ (2 * s) := by rw [← pow_mul]; ring_nf
      have hj_fac : (j.factorial : ℝ) ≤ ((m - 1).factorial : ℝ) * (j : ℝ) ^ (2 * s + 1) := by
        have heq : (m - 1) + (2 * s + 1) = j := by dsimp [j]; omega
        simpa [heq] using factorial_add_le_mul_pow' (m - 1) (2 * s + 1)
      have hm_pow : (m : ℝ) ^ (2 * (m - 1)) ≤ (j : ℝ) ^ (2 * (m - 1)) :=
        pow_le_pow_left₀ (Nat.cast_nonneg m) hm_le_j _
      have hexp : 2 * s + (2 * s + 1) + 2 * (m - 1) = 2 * j - 1 := by dsimp [j]; omega
      calc ((s + 1).factorial : ℝ) ^ 2 * (j.factorial : ℝ) / ((m - 1).factorial : ℝ) *
            (m : ℝ) ^ (2 * (m - 1))
          ≤ (j : ℝ) ^ (2 * s) * (((m - 1).factorial : ℝ) * (j : ℝ) ^ (2 * s + 1)) /
              ((m - 1).factorial : ℝ) * (j : ℝ) ^ (2 * (m - 1)) := by gcongr
        _ = (j : ℝ) ^ (2 * s) * (j : ℝ) ^ (2 * s + 1) * (j : ℝ) ^ (2 * (m - 1)) := by
            field_simp [(Nat.cast_pos.mpr (Nat.factorial_pos (m - 1))).ne']
        _ = (j : ℝ) ^ (2 * j - 1) := by rw [← pow_add, ← pow_add, hexp]
        _ ≤ (j : ℝ) ^ (2 * j) := pow_le_pow_right₀ hj_ge1 (Nat.sub_le (2 * j) 1)
    have hcomb_div : ((s + 1).factorial : ℝ) ^ 2 * (m : ℝ) ^ (2 * (m - 1)) /
        ((m - 1).factorial : ℝ) ≤ (j : ℝ) ^ (2 * j) / (j.factorial : ℝ) := by
      have hm1_pos : (0 : ℝ) < ((m - 1).factorial : ℝ) :=
        Nat.cast_pos.mpr (Nat.factorial_pos (m - 1))
      have hjf_pos : (0 : ℝ) < (j.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos j)
      rw [div_le_div_iff₀ hm1_pos hjf_pos]
      calc ((s + 1).factorial : ℝ) ^ 2 * (m : ℝ) ^ (2 * (m - 1)) * (j.factorial : ℝ)
          = (((s + 1).factorial : ℝ) ^ 2 * (j.factorial : ℝ) / ((m - 1).factorial : ℝ) *
              (m : ℝ) ^ (2 * (m - 1))) * ((m - 1).factorial : ℝ) := by
            field_simp [hm1_pos.ne']
        _ ≤ (j : ℝ) ^ (2 * j) * ((m - 1).factorial : ℝ) :=
            mul_le_mul_of_nonneg_right hcomb hm1_pos.le
    have ha_rel : a ^ (2 * (m - 1)) = a ^ (2 * j) / (a ^ 2 * (a ^ 4) ^ s) := by
      have heq : 2 * (m - 1) + (2 + 4 * s) = 2 * j := by dsimp [j]; omega
      rw [← pow_mul a 4 s, ← pow_add a 2 (4 * s), ← heq, pow_add]
      field_simp [ha_pos.ne']
    have hγ_rel : γstar ^ m = γstar ^ j / (γstar ^ 2) ^ s := by
      have heq : m + 2 * s = j := rfl
      rw [← pow_mul γstar 2 s, ← heq, pow_add]
      field_simp [hγstar_pos.ne']
    have h1 : 2 * E₁ * C_base / a ^ 2 ≤ 1 / 4 := by
      rw [div_le_div_iff₀ (by positivity) zero_lt_four]
      linarith [hC_base_a]
    have h2 : (4 * C_step * E₁ ^ 2 / R₀ ^ 2) / (a ^ 4 * γstar ^ 2) ≤ 1 / 2 := by
      have h_a4 : 4 * C_step * E₁ ^ 2 / R₀ ^ 2 ≤ a ^ 4 / 8 := by
        rw [show 4 * C_step * E₁ ^ 2 / R₀ ^ 2 = (32 * C_step * E₁ ^ 2 / R₀ ^ 2) / 8 by ring]
        exact div_le_div_of_nonneg_right hC_step_a (by norm_num)
      have h_le1 : 1 ≤ γstar ^ 2 := one_le_pow₀ hγstar_gt1.le
      calc (4 * C_step * E₁ ^ 2 / R₀ ^ 2) / (a ^ 4 * γstar ^ 2)
          ≤ (a ^ 4 / 8) / (a ^ 4 * 1) := by gcongr
        _ = 1 / 8 := by field_simp [ha_pos.ne']
        _ ≤ 1 / 2 := by norm_num
    have hs_pow : ((4 * C_step * E₁ ^ 2 / R₀ ^ 2) / (a ^ 4 * γstar ^ 2)) ^ s =
        (4 * C_step / R₀ ^ 2) ^ s * (E₁ ^ 2) ^ s / ((a ^ 4) ^ s * (γstar ^ 2) ^ s) := by
      rw [div_pow, div_pow, mul_pow, div_pow, mul_pow]; ring
    calc supNormI (iteratedDerivWithin n (H s) (Icc 0 1))
        ≤ (4 * C_step / R₀ ^ 2) ^ s * ((s + 1).factorial : ℝ) ^ 2 * M₀ *
            E₁ * (E₁ ^ 2) ^ s * (E₁ / R₀) ^ n * (n.factorial : ℝ) := hH_strip s n
      _ ≤ (4 * C_step / R₀ ^ 2) ^ s * ((s + 1).factorial : ℝ) ^ 2 *
            (2 * C_base * C * γstar ^ m / ((m - 1).factorial : ℝ) *
              a ^ (2 * (m - 1)) * (m : ℝ) ^ (2 * (m - 1))) *
            E₁ * (E₁ ^ 2) ^ s * K ^ n * (n.factorial : ℝ) := by gcongr
      _ = C * (2 * E₁ * C_base / a ^ 2) *
            ((4 * C_step * E₁ ^ 2 / R₀ ^ 2) / (a ^ 4 * γstar ^ 2)) ^ s *
            (γstar ^ j * a ^ (2 * j) *
              (((s + 1).factorial : ℝ) ^ 2 * (m : ℝ) ^ (2 * (m - 1)) /
                ((m - 1).factorial : ℝ))) *
            K ^ n * (n.factorial : ℝ) := by
          rw [ha_rel, hγ_rel, hs_pow]
          field_simp [ha_pos.ne', hγstar_pos.ne', hR₀.ne']
      _ ≤ C * (1 / 4) * (1 / 2 : ℝ) ^ s *
            (γstar ^ j * a ^ (2 * j) * ((j : ℝ) ^ (2 * j) / (j.factorial : ℝ))) *
            K ^ n * (n.factorial : ℝ) := by gcongr
      _ = (C / 4) * (1 / 2 : ℝ) ^ s *
            (γstar ^ (m + 2 * s) * a ^ (2 * (m + 2 * s)) *
              ((m + 2 * s : ℕ) : ℝ) ^ (2 * (m + 2 * s)) /
              ((m + 2 * s).factorial : ℝ)) *
            K ^ n * (n.factorial : ℝ) := by dsimp [j]; ring

end

end Papers.arxiv_2311_06849
