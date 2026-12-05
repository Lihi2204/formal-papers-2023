module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cameron Gallinger, Lea Popovic, "Asymmetric
   autocatalytic reactions and their stationary distribution", arXiv:2311.17979,
   https://arxiv.org/abs/2311.17979. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.InteractingParticleSystem.JumpGenerator
public import Mathlib.Algebra.Order.Antidiag.Pi
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.RingTheory.Polynomial.Pochhammer
public import TauCeti.Probability.Distributions.Dirichlet.MixedMoments
public import TauCeti.Probability.Distributions.DirichletMultinomial.Basic

import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Contiguous

/-!
# Stationary Distribution of the Asymmetric Moran Model with Genic Selection

This module formalizes under standard Lean axioms the fixed-population-size Moran model with
genic selection and parent-independent mutations, its partition function and stationary
distribution, detailed balance and uniqueness, and its reduction to the Dirichlet-multinomial law
in the neutral regime, following Section 2.1 and Section 3 of Cameron Gallinger and Lea Popovic,
*Asymmetric autocatalytic reactions and their stationary distribution* (arXiv:2311.17979).

## Main declarations

* `Papers.arxiv_2311_17979.LevelState`: the fixed-total-count state space $E_n$ of species
  compositions in $\mathbb{N}^d$ summing to $n$.
* `Papers.arxiv_2311_17979.moranAlpha`, `Papers.arxiv_2311_17979.moranRate`: the Moran
  concentration parameters $\alpha_i = n v p_i / \kappa_i$ and jump transition rates.
* `Papers.arxiv_2311_17979.partitionMoran`, `Papers.arxiv_2311_17979.moranWeight`,
  `Papers.arxiv_2311_17979.moranStationaryPMF`,
  `Papers.arxiv_2311_17979.moranStationaryMeasure`: the normalizing partition function
  $u(\alpha, \kappa, n)$, unnormalized weights, normalized stationary PMF $\pi_n$, and probability
  measure on $E_n$, together with mixed-moment and rising-Pochhammer evaluations.
* `Papers.arxiv_2311_17979.moranRate_isJumpReversible`,
  `Papers.arxiv_2311_17979.moranRate_isJumpInvariant`,
  `Papers.arxiv_2311_17979.moran_semigroup_invariant`,
  `Papers.arxiv_2311_17979.moran_stationary_unique`: Etheridge–Griffiths detailed balance,
  generator and semigroup invariance, and uniqueness of the stationary probability measure.
* `Papers.arxiv_2311_17979.partitionMoran_const`,
  `Papers.arxiv_2311_17979.moranStationaryPMF_const`: reduction to $\kappa_0^n$ and the
  Dirichlet-multinomial law in the neutral case $\kappa_i \equiv \kappa_0$.

## Source correspondence

* `CG_paper.tex`:
  - Section 2.1 (lines 127–141): `LevelState`, `moranRate`.
  - Section 3 (lines 152–177, 234–246): `moranAlpha`, `partitionMoran`, `moranWeight`,
    `moranStationaryPMF`, `moranStationaryMeasure`, `moranRate_isJumpReversible`,
    `moran_stationary_unique`, `partitionMoran_const`, `moranStationaryPMF_const`.

## Formalization Notes

* `CG_paper.tex`, Section 3 (lines 165 and 234): the text describes $\xi = (\xi_1, \dots, \xi_d)$
  in the partition function $u(\alpha, \kappa, n) = \mathbb{E}[(\sum_i \kappa_i \xi_i)^n]$ as
  having a $\mathrm{Dirichlet\text{-}multinomial}(n, \alpha)$ distribution, whereas the neutral
  identity $\sum_i \xi_i = 1$ (line 172) and the product-moment expansion (lines 244–245) hold
  for the $\mathrm{Dirichlet}(\alpha)$ law (for $\mathrm{Dirichlet\text{-}multinomial}(n, \alpha)$
  one has $\sum_i \xi_i = n$, so $\mathbb{E}[(\sum_i \kappa_0 \xi_i)^n] = n^n \kappa_0^n$; see
  `dirichletMultinomial_partition_counterexample`). `partitionMoran` formalizes the true
  `Dirichlet(α)` expectation.
* `CG_paper.tex`, Section 2.1 (line 140): the mutation term in $\tilde{q}_{a, a - e_i + e_j}$ is
  printed as $\nu p_j$ where line 129 introduces the mutation rate parameter as $v$.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal Nat

namespace Papers.arxiv_2311_17979

/-! ### 1. Moran Level State Space and Transition Rates -/

/-- Fixed-total-count state space $E_n = \{a \in \mathbb{N}^d \mid \sum_{i=1}^d a_i = n\}$. -/
abbrev LevelState (d n : ℕ) : Type :=
  {a : Fin d → ℕ // a ∈ Finset.piAntidiag (Finset.univ : Finset (Fin d)) n}

/-- Membership in `Finset.piAntidiag Finset.univ n` characterizes tuples summing to `n`. -/
private theorem mem_piAntidiag_univ {d n : ℕ} {a : Fin d → ℕ} :
    a ∈ Finset.piAntidiag (Finset.univ : Finset (Fin d)) n ↔ ∑ i, a i = n := by
  simp [Finset.mem_piAntidiag]

/-- Every state in `LevelState d n` has coordinate sum equal to `n`. -/
theorem levelState_sum {d n : ℕ} (x : LevelState d n) : ∑ i, x.1 i = n :=
  (Finset.mem_piAntidiag.mp x.2).1

/-- Every coordinate of a state in `LevelState d n` is bounded above by `n`. -/
theorem levelState_le {d n : ℕ} (x : LevelState d n) (i : Fin d) : x.1 i ≤ n := by
  have h : x.1 i ≤ ∑ j, x.1 j :=
    Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
  rwa [levelState_sum x] at h

private theorem pi_single_sum_sub_add {d : ℕ} {a : Fin d → ℕ} {i : Fin d} (j : Fin d)
    (hi : 1 ≤ a i) :
    ∑ k, (a - Pi.single i 1 + Pi.single j 1 : Fin d → ℕ) k = ∑ k, a k := by
  have hsub : ∀ k, (a - Pi.single i 1 : Fin d → ℕ) k + (Pi.single i 1 : Fin d → ℕ) k = a k := by
    intro k
    by_cases hk : k = i
    · subst hk; simp; omega
    · simp [hk]
  calc
    ∑ k, (a - Pi.single i 1 + Pi.single j 1 : Fin d → ℕ) k
        = (∑ k, (a - Pi.single i 1 : Fin d → ℕ) k) + ∑ k, (Pi.single j 1 : Fin d → ℕ) k := by
          simp [Pi.add_apply, Finset.sum_add_distrib]
    _ = (∑ k, (a - Pi.single i 1 : Fin d → ℕ) k) + ∑ k, (Pi.single i 1 : Fin d → ℕ) k := by
          simp
    _ = ∑ k, ((a - Pi.single i 1 : Fin d → ℕ) k + (Pi.single i 1 : Fin d → ℕ) k) := by
          rw [← Finset.sum_add_distrib]
    _ = ∑ k, a k := Finset.sum_congr rfl fun k _ ↦ hsub k

private def swapState {d n : ℕ} (x : LevelState d n) {i : Fin d} (j : Fin d)
    (hi : 1 ≤ x.1 i) : LevelState d n :=
  ⟨x.1 - Pi.single i 1 + Pi.single j 1,
    mem_piAntidiag_univ.mpr ((pi_single_sum_sub_add j hi).trans (levelState_sum x))⟩

private theorem swap_unique {d : ℕ} {a : Fin d → ℕ} {i₁ j₁ i₂ j₂ : Fin d}
    (hij₁ : i₁ ≠ j₁) (hi₁ : 1 ≤ a i₁)
    (h : a - Pi.single i₁ 1 + Pi.single j₁ 1 = a - Pi.single i₂ 1 + Pi.single j₂ 1) :
    i₁ = i₂ ∧ j₁ = j₂ := by
  constructor
  · by_contra hne
    have hAtI := congr_fun h i₁
    simp only [Pi.add_apply, Pi.sub_apply, Pi.single_apply, ↓reduceIte,
      ite_eq_right hij₁, ite_eq_right hne] at hAtI
    omega
  · by_contra hne
    have hAtJ := congr_fun h j₁
    simp only [Pi.add_apply, Pi.sub_apply, Pi.single_apply, ↓reduceIte,
      ite_eq_right hij₁.symm, ite_eq_right hne] at hAtJ
    omega

private theorem swap_symm {d : ℕ} {a b : Fin d → ℕ} {i j : Fin d}
    (hij : i ≠ j) (hi : 1 ≤ a i) (hb : b = a - Pi.single i 1 + Pi.single j 1) :
    1 ≤ b j ∧ a = b - Pi.single j 1 + Pi.single i 1 ∧ a ≠ b ∧
      b i + 1 = a i ∧ b j = a j + 1 ∧ ∀ k, k ≠ i → k ≠ j → b k = a k := by
  have hbi : b i + 1 = a i := by
    have := congr_fun hb i
    simp only [Pi.add_apply, Pi.sub_apply, Pi.single_apply, ↓reduceIte,
      ite_eq_right hij] at this
    omega
  have hbj : b j = a j + 1 := by
    have := congr_fun hb j
    simp only [Pi.add_apply, Pi.sub_apply, Pi.single_apply, ↓reduceIte,
      ite_eq_right hij.symm] at this
    omega
  have hbk : ∀ k, k ≠ i → k ≠ j → b k = a k := by
    intro k hki hkj
    have := congr_fun hb k
    simp only [Pi.add_apply, Pi.sub_apply, Pi.single_apply,
      ite_eq_right hki, ite_eq_right hkj] at this
    omega
  refine ⟨by omega, ?_, ?_, hbi, hbj, hbk⟩
  · ext k
    by_cases hki : k = i <;> by_cases hkj : k = j
    · exact absurd (hki.symm.trans hkj) hij
    · subst hki; simp [hij, hbi]
    · subst hkj; simp [hij.symm, hbj]
    · simp [hki, hkj, hbk k hki hkj]
  · intro hab
    have := congr_fun hab i
    omega

/-- Moran concentration parameters $\alpha_i = n v p_i / \kappa_i$. -/
def moranAlpha {d : ℕ} (κ : Fin d → ℝ) (v : ℝ) (p : Fin d → ℝ) (n : ℕ) (i : Fin d) : ℝ :=
  (n : ℝ) * v * p i / κ i

/-- Definitional expansion of `moranAlpha`. -/
theorem moranAlpha_def {d : ℕ} (κ : Fin d → ℝ) (v : ℝ) (p : Fin d → ℝ) (n : ℕ) :
    moranAlpha κ v p n = fun i ↦ (n : ℝ) * v * p i / κ i := rfl

/-- Pointwise evaluation of `moranAlpha`. -/
@[simp, grind =] theorem moranAlpha_apply {d : ℕ} (κ : Fin d → ℝ) (v : ℝ) (p : Fin d → ℝ)
    (n : ℕ) (i : Fin d) :
    moranAlpha κ v p n i = (n : ℝ) * v * p i / κ i := rfl

/-- Positivity of `moranAlpha` for positive population size, selection, and mutation rates. -/
theorem moranAlpha_pos {d n : ℕ} (hn : 1 ≤ n) {κ p : Fin d → ℝ} (hκ : ∀ i, 0 < κ i)
    {v : ℝ} (hv : 0 < v) (hp : ∀ i, 0 < p i) (i : Fin d) :
    0 < moranAlpha κ v p n i := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  exact div_pos (mul_pos (mul_pos hn' hv) (hp i)) (hκ i)

/-- Continuous-time transition rate kernel $\tilde{q}_{x, y}$ of the $d$-species Moran model
with genic selection rates $\kappa_i$ and parent-independent mutation rates $v p_j$. -/
def moranRate {d n : ℕ} (κ : Fin d → ℝ) (v : ℝ) (p : Fin d → ℝ)
    (x y : LevelState d n) : ℝ :=
  if 1 ≤ n then
    ∑ i : Fin d, ∑ j : Fin d,
      if i ≠ j ∧ 1 ≤ x.1 i ∧ y.1 = x.1 - Pi.single i 1 + Pi.single j 1 then
        (x.1 i : ℝ) * (κ j / (n : ℝ) * (x.1 j : ℝ) + v * p j)
      else 0
  else 0

/-- Definitional expansion of `moranRate`. -/
theorem moranRate_def {d n : ℕ} (κ : Fin d → ℝ) (v : ℝ) (p : Fin d → ℝ)
    (x y : LevelState d n) :
    moranRate κ v p x y =
      if 1 ≤ n then
        ∑ i : Fin d, ∑ j : Fin d,
          if i ≠ j ∧ 1 ≤ x.1 i ∧ y.1 = x.1 - Pi.single i 1 + Pi.single j 1 then
            (x.1 i : ℝ) * (κ j / (n : ℝ) * (x.1 j : ℝ) + v * p j)
          else 0
      else 0 := rfl

/-- At total population size $n = 0$, all Moran transition rates vanish. -/
theorem moranRate_zero_level {d : ℕ} (κ : Fin d → ℝ) (v : ℝ) (p : Fin d → ℝ)
    (x y : LevelState d 0) : moranRate κ v p x y = 0 := by
  simp [moranRate]

/-- Evaluation of `moranRate` on a single-unit transfer $x \mapsto x - e_i + e_j$. -/
theorem moranRate_swap {d n : ℕ} (κ : Fin d → ℝ) (v : ℝ) (p : Fin d → ℝ)
    (hn : 1 ≤ n) {x y : LevelState d n} {i j : Fin d} (hij : i ≠ j) (hi : 1 ≤ x.1 i)
    (hy : y.1 = x.1 - Pi.single i 1 + Pi.single j 1) :
    moranRate κ v p x y = (x.1 i : ℝ) * (κ j / (n : ℝ) * (x.1 j : ℝ) + v * p j) := by
  rw [moranRate_def, ite_eq_left hn]
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j]
    · rw [ite_eq_left ⟨hij, hi, hy⟩]
    · intro j' _ hj'
      rw [ite_eq_right]
      rintro ⟨hij', hi', hy'⟩
      exact hj' (swap_unique hij' hi' (hy'.symm.trans hy)).2
    · intro hj; exact False.elim (hj (Finset.mem_univ j))
  · intro i' _ hi'
    refine Finset.sum_eq_zero fun j' _ ↦ ?_
    rw [ite_eq_right]
    rintro ⟨hij', hi'', hy'⟩
    exact hi' (swap_unique hij' hi'' (hy'.symm.trans hy)).1
  · intro hiU; exact False.elim (hiU (Finset.mem_univ i))

/-- `moranRate` vanishes whenever `y` is not a single-unit swap neighbor of `x`. -/
theorem moranRate_eq_zero_of {d n : ℕ} (κ : Fin d → ℝ) (v : ℝ) (p : Fin d → ℝ)
    {x y : LevelState d n}
    (h : ¬ ∃ i j, i ≠ j ∧ 1 ≤ x.1 i ∧ y.1 = x.1 - Pi.single i 1 + Pi.single j 1) :
    moranRate κ v p x y = 0 := by
  rw [moranRate_def]
  split_ifs with hn
  · refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
    rw [ite_eq_right]
    intro hcond
    exact h ⟨i, j, hcond⟩
  · rfl

/-- Diagonal Moran transition rates vanish. -/
theorem moranRate_self {d n : ℕ} (κ : Fin d → ℝ) (v : ℝ) (p : Fin d → ℝ)
    (x : LevelState d n) : moranRate κ v p x x = 0 := by
  refine moranRate_eq_zero_of κ v p ?_
  rintro ⟨i, j, hij, hi, hx⟩
  exact (swap_symm hij hi hx).2.2.1 rfl

/-- Pointwise nonnegativity of `moranRate` under nonnegative selection and mutation rates. -/
theorem moranRate_nonneg {d n : ℕ} {κ p : Fin d → ℝ} (hκ : ∀ i, 0 ≤ κ i)
    {v : ℝ} (hv : 0 ≤ v) (hp : ∀ i, 0 ≤ p i) (x y : LevelState d n) :
    0 ≤ moranRate κ v p x y := by
  rw [moranRate_def]
  split_ifs with hn
  · refine Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ ?_
    split_ifs
    · exact mul_nonneg (Nat.cast_nonneg _)
        (add_nonneg (mul_nonneg (div_nonneg (hκ j) (Nat.cast_nonneg _)) (Nat.cast_nonneg _))
          (mul_nonneg hv (hp j)))
    · exact le_rfl
  · exact le_rfl

/-- Off-diagonal nonnegativity of `moranRate` in the sense of `HasNonnegOffDiag`. -/
theorem moranRate_nonneg_offDiag {d : ℕ} (n : ℕ) {κ p : Fin d → ℝ} (hκ : ∀ i, 0 ≤ κ i)
    {v : ℝ} (hv : 0 ≤ v) (hp : ∀ i, 0 ≤ p i) :
    HasNonnegOffDiag (moranRate (n := n) κ v p) :=
  fun x y _ ↦ moranRate_nonneg hκ hv hp x y

/-- Strict positivity of `moranRate` across every single-unit swap under positive mutation. -/
theorem moranRate_swap_pos {d n : ℕ} (hn : 1 ≤ n) {κ p : Fin d → ℝ} (hκ : ∀ i, 0 ≤ κ i)
    {v : ℝ} (hv : 0 < v) (hp : ∀ i, 0 < p i) {x y : LevelState d n} {i j : Fin d}
    (hij : i ≠ j) (hi : 1 ≤ x.1 i) (hy : y.1 = x.1 - Pi.single i 1 + Pi.single j 1) :
    0 < moranRate κ v p x y := by
  rw [moranRate_swap κ v p hn hij hi hy]
  have hxi : (0 : ℝ) < x.1 i := by exact_mod_cast hi
  have h1 : 0 ≤ κ j / (n : ℝ) * (x.1 j : ℝ) :=
    mul_nonneg (div_nonneg (hκ j) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
  have h2 : 0 < v * p j := mul_pos hv (hp j)
  exact mul_pos hxi (add_pos_of_nonneg_of_pos h1 h2)

/-! ### 2. Partition Function $u(\alpha, \kappa, n)$ -/

/-- The normalizing partition function
$u(\alpha, \kappa, n) = \mathbb{E}[(\sum_i \kappa_i \xi_i)^n]$
where $\xi \sim \mathrm{Dirichlet}(\alpha)$. -/
def partitionMoran {d : ℕ} (α κ : Fin d → ℝ) (n : ℕ) : ℝ :=
  ∫ x, (∑ i, κ i * x i) ^ n ∂TauCeti.Probability.dirichletMeasure α

/-- Definitional expansion of `partitionMoran`. -/
theorem partitionMoran_def {d : ℕ} (α κ : Fin d → ℝ) (n : ℕ) :
    partitionMoran α κ n =
      ∫ x, (∑ i, κ i * x i) ^ n ∂TauCeti.Probability.dirichletMeasure α := rfl

/-- At $n = 0$, the partition function equals $1$ whenever $d \ge 1$ and $\alpha > 0$. -/
theorem partitionMoran_zero {d : ℕ} (hd : Nonempty (Fin d)) {α : Fin d → ℝ}
    (hα : ∀ i, 0 < α i) (κ : Fin d → ℝ) :
    partitionMoran α κ 0 = 1 := by
  let _ := TauCeti.Probability.isProbabilityMeasure_dirichletMeasure hα
  simp [partitionMoran_def]

/-- Product-moment expansion of `partitionMoran` over `Finset.piAntidiag Finset.univ n`. -/
theorem partitionMoran_eq_sum_moments {d : ℕ} (hd : 0 < d) {α : Fin d → ℝ}
    (hα : ∀ i, 0 < α i) (κ : Fin d → ℝ) (n : ℕ) :
    partitionMoran α κ n =
      ∑ a ∈ Finset.piAntidiag Finset.univ n,
        (∏ i, κ i ^ a i) * (Nat.multinomial Finset.univ a : ℝ) *
          (Real.Gamma (∑ i, α i) / Real.Gamma (∑ i, α i + n) *
            ∏ i, Real.Gamma (α i + a i) / Real.Gamma (α i)) := by
  let _ : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have hpow (x : EuclideanSpace ℝ (Fin d)) :
      (∑ i, κ i * x i) ^ n =
        ∑ a ∈ Finset.piAntidiag Finset.univ n,
          ((∏ i, κ i ^ a i) * (Nat.multinomial Finset.univ a : ℝ)) * (∏ i, x i ^ a i) := by
    rw [Finset.sum_pow_eq_sum_piAntidiag]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    simp_rw [mul_pow, Finset.prod_mul_distrib]
    ring
  simp_rw [partitionMoran_def, hpow]
  rw [integral_finsetSum _ fun a _ ↦
    (TauCeti.Probability.integrable_prod_pow_dirichletMeasure α a).const_mul _]
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  rw [integral_const_mul, TauCeti.Probability.integral_prod_pow_dirichletMeasure hα a]
  have hsum : ∑ i, (a i : ℝ) = (n : ℝ) := by
    rw [← Nat.cast_sum, (mem_piAntidiag_univ.mp ha)]
  rw [hsum]

/-- Nonnegativity of `partitionMoran` for $d > 0$, $\alpha > 0$, and $\kappa \ge 0$. -/
theorem partitionMoran_nonneg {d : ℕ} (hd : 0 < d) {α κ : Fin d → ℝ} (hα : ∀ i, 0 < α i)
    (hκ : ∀ i, 0 ≤ κ i) (n : ℕ) :
    0 ≤ partitionMoran α κ n := by
  rw [partitionMoran_eq_sum_moments hd hα κ n]
  have hαsum : 0 < ∑ i, α i :=
    Finset.sum_pos (fun i _ ↦ hα i) ⟨⟨0, hd⟩, Finset.mem_univ _⟩
  refine Finset.sum_nonneg fun a _ ↦ mul_nonneg
    (mul_nonneg (Finset.prod_nonneg fun i _ ↦ pow_nonneg (hκ i) _) (Nat.cast_nonneg _))
    (mul_nonneg (div_nonneg (Real.Gamma_pos_of_pos hαsum).le
        (Real.Gamma_pos_of_pos (by positivity)).le)
      (Finset.prod_nonneg fun i _ ↦ div_nonneg
        (Real.Gamma_pos_of_pos (by linarith [hα i, (Nat.cast_nonneg (α := ℝ) (a i))])).le
        (Real.Gamma_pos_of_pos (hα i)).le))

/-- Strict positivity of `partitionMoran` when $d > 0$, $\alpha > 0$, and $\kappa > 0$. -/
theorem partitionMoran_pos {d : ℕ} (hd : 0 < d) {α κ : Fin d → ℝ} (hα : ∀ i, 0 < α i)
    (hκ : ∀ i, 0 < κ i) (n : ℕ) :
    0 < partitionMoran α κ n := by
  rw [partitionMoran_eq_sum_moments hd hα κ n]
  let i₀ : Fin d := ⟨0, hd⟩
  have hne : (Finset.piAntidiag (Finset.univ : Finset (Fin d)) n).Nonempty :=
    ⟨Pi.single i₀ n, mem_piAntidiag_univ.mpr (by simp)⟩
  have hαsum : 0 < ∑ i, α i := Finset.sum_pos (fun i _ ↦ hα i) ⟨i₀, Finset.mem_univ _⟩
  refine Finset.sum_pos (fun a _ ↦ ?_) hne
  have h1 : 0 < ∏ i, κ i ^ a i := Finset.prod_pos fun i _ ↦ pow_pos (hκ i) _
  have h2 : (0 : ℝ) < Nat.multinomial Finset.univ a := by
    exact_mod_cast Nat.multinomial_pos Finset.univ a
  have h3 : 0 < Real.Gamma (∑ i, α i) / Real.Gamma (∑ i, α i + n) :=
    div_pos (Real.Gamma_pos_of_pos hαsum) (Real.Gamma_pos_of_pos (by positivity))
  have h4 : 0 < ∏ i, Real.Gamma (α i + a i) / Real.Gamma (α i) :=
    Finset.prod_pos fun i _ ↦ div_pos
      (Real.Gamma_pos_of_pos (by linarith [hα i, (Nat.cast_nonneg (α := ℝ) (a i))]))
      (Real.Gamma_pos_of_pos (hα i))
  exact mul_pos (mul_pos h1 h2) (mul_pos h3 h4)

/-- Rising-Pochhammer expansion of `partitionMoran`. -/
theorem partitionMoran_eq_sum_pochhammer {d : ℕ} (hd : 0 < d) {α : Fin d → ℝ}
    (hα : ∀ i, 0 < α i) (κ : Fin d → ℝ) (n : ℕ) :
    partitionMoran α κ n =
      ∑ a ∈ Finset.piAntidiag Finset.univ n,
        (∏ i, κ i ^ a i) * (Nat.multinomial Finset.univ a : ℝ) *
          ((∏ i, (ascPochhammer ℝ (a i)).eval (α i)) /
            (ascPochhammer ℝ n).eval (∑ i, α i)) := by
  rw [partitionMoran_eq_sum_moments hd hα κ n]
  have hαsum : 0 < ∑ i, α i :=
    Finset.sum_pos (fun i _ ↦ hα i) ⟨⟨0, hd⟩, Finset.mem_univ _⟩
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have hnum : ∏ i, (ascPochhammer ℝ (a i)).eval (α i) =
      ∏ i, Real.Gamma (α i + a i) / Real.Gamma (α i) :=
    Finset.prod_congr rfl fun i _ ↦ Hypergeometric.ascPochhammer_eval_pos_eq_Gamma_div (hα i) (a i)
  have hden : (ascPochhammer ℝ n).eval (∑ i, α i) =
      Real.Gamma (∑ i, α i + n) / Real.Gamma (∑ i, α i) :=
    Hypergeometric.ascPochhammer_eval_pos_eq_Gamma_div hαsum n
  rw [hnum, hden, div_div_eq_mul_div]
  ring

/-! ### 3. Moran Stationary PMF and Probability Measure -/

/-- Unnormalized Moran stationary weight at composition $a \in \mathbb{N}^d$. -/
def moranWeight {d : ℕ} (α κ : Fin d → ℝ) (a : Fin d → ℕ) : ℝ :=
  (∏ i, κ i ^ a i) * (Nat.multinomial Finset.univ a : ℝ) *
    (Real.Gamma (∑ i, α i) / Real.Gamma (∑ i, α i + ∑ i, (a i : ℝ)) *
      ∏ i, Real.Gamma (α i + a i) / Real.Gamma (α i))

/-- Definitional expansion of `moranWeight`. -/
theorem moranWeight_def {d : ℕ} (α κ : Fin d → ℝ) (a : Fin d → ℕ) :
    moranWeight α κ a =
      (∏ i, κ i ^ a i) * (Nat.multinomial Finset.univ a : ℝ) *
        (Real.Gamma (∑ i, α i) / Real.Gamma (∑ i, α i + ∑ i, (a i : ℝ)) *
          ∏ i, Real.Gamma (α i + a i) / Real.Gamma (α i)) := rfl

/-- Nonnegativity of `moranWeight` when $\alpha > 0$ and $\kappa \ge 0$. -/
theorem moranWeight_nonneg {d : ℕ} {α κ : Fin d → ℝ} (hα : ∀ i, 0 < α i)
    (hκ : ∀ i, 0 ≤ κ i) (a : Fin d → ℕ) :
    0 ≤ moranWeight α κ a := by
  rw [moranWeight_def]
  have hΓsum : 0 ≤ Real.Gamma (∑ i, α i) := by
    by_cases hd : 0 < d
    · exact (Real.Gamma_pos_of_pos
        (Finset.sum_pos (fun i _ ↦ hα i) ⟨⟨0, hd⟩, Finset.mem_univ _⟩)).le
    · have : d = 0 := Nat.eq_zero_of_not_pos hd
      subst this; simp [Real.Gamma_zero]
  have hΓtot : 0 ≤ Real.Gamma (∑ i, α i + ∑ i, (a i : ℝ)) := by
    by_cases hpos : 0 < ∑ i, α i + ∑ i, (a i : ℝ)
    · exact (Real.Gamma_pos_of_pos hpos).le
    · have hd0 : d = 0 := by
        by_contra hd
        have : 0 < ∑ i, α i :=
          Finset.sum_pos (fun i _ ↦ hα i) ⟨⟨0, Nat.pos_of_ne_zero hd⟩, Finset.mem_univ _⟩
        have : 0 ≤ ∑ i, (a i : ℝ) := Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
        linarith
      subst hd0; simp [Real.Gamma_zero]
  exact mul_nonneg
    (mul_nonneg (Finset.prod_nonneg fun i _ ↦ pow_nonneg (hκ i) _) (Nat.cast_nonneg _))
    (mul_nonneg (div_nonneg hΓsum hΓtot)
      (Finset.prod_nonneg fun i _ ↦ div_nonneg
        (Real.Gamma_pos_of_pos (by linarith [hα i, (Nat.cast_nonneg (α := ℝ) (a i))])).le
        (Real.Gamma_pos_of_pos (hα i)).le))

/-- Strict positivity of `moranWeight` when $d > 0$, $\alpha > 0$, and $\kappa > 0$. -/
theorem moranWeight_pos {d : ℕ} (hd : 0 < d) {α κ : Fin d → ℝ} (hα : ∀ i, 0 < α i)
    (hκ : ∀ i, 0 < κ i) (a : Fin d → ℕ) :
    0 < moranWeight α κ a := by
  rw [moranWeight_def]
  have hαsum : 0 < ∑ i, α i :=
    Finset.sum_pos (fun i _ ↦ hα i) ⟨⟨0, hd⟩, Finset.mem_univ _⟩
  have h1 : 0 < ∏ i, κ i ^ a i := Finset.prod_pos fun i _ ↦ pow_pos (hκ i) _
  have h2 : (0 : ℝ) < Nat.multinomial Finset.univ a := by
    exact_mod_cast Nat.multinomial_pos Finset.univ a
  have h3 : 0 < Real.Gamma (∑ i, α i) / Real.Gamma (∑ i, α i + ∑ i, (a i : ℝ)) :=
    div_pos (Real.Gamma_pos_of_pos hαsum) (Real.Gamma_pos_of_pos (by positivity))
  have h4 : 0 < ∏ i, Real.Gamma (α i + a i) / Real.Gamma (α i) :=
    Finset.prod_pos fun i _ ↦ div_pos
      (Real.Gamma_pos_of_pos (by linarith [hα i, (Nat.cast_nonneg (α := ℝ) (a i))]))
      (Real.Gamma_pos_of_pos (hα i))
  exact mul_pos (mul_pos h1 h2) (mul_pos h3 h4)

/-- The sum of `moranWeight` over `Finset.piAntidiag Finset.univ n` equals `partitionMoran`. -/
theorem sum_piAntidiag_moranWeight {d : ℕ} (hd : 0 < d) {α : Fin d → ℝ}
    (hα : ∀ i, 0 < α i) (κ : Fin d → ℝ) (n : ℕ) :
    ∑ a ∈ Finset.piAntidiag Finset.univ n, moranWeight α κ a = partitionMoran α κ n := by
  rw [partitionMoran_eq_sum_moments hd hα κ n]
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  have hsum : ∑ i, (a i : ℝ) = (n : ℝ) := by
    rw [← Nat.cast_sum, (mem_piAntidiag_univ.mp ha)]
  rw [moranWeight_def, hsum]

/-- Normalized Moran stationary probability mass function $\pi_n(a)$ on $\mathbb{N}^d$, supported
on states summing to $n$. -/
def moranStationaryPMF {d : ℕ} (α κ : Fin d → ℝ) (n : ℕ) (a : Fin d → ℕ) : ℝ :=
  if ∑ i, a i = n then moranWeight α κ a / partitionMoran α κ n else 0

/-- Definitional expansion of `moranStationaryPMF`. -/
theorem moranStationaryPMF_def {d : ℕ} (α κ : Fin d → ℝ) (n : ℕ) (a : Fin d → ℕ) :
    moranStationaryPMF α κ n a =
      if ∑ i, a i = n then moranWeight α κ a / partitionMoran α κ n else 0 := rfl

/-- Evaluation of `moranStationaryPMF` on states summing to $n$. -/
theorem moranStationaryPMF_of_sum_eq {d : ℕ} (α κ : Fin d → ℝ) {n : ℕ} {a : Fin d → ℕ}
    (ha : ∑ i, a i = n) :
    moranStationaryPMF α κ n a = moranWeight α κ a / partitionMoran α κ n :=
  ite_eq_left ha

/-- Vanishing of `moranStationaryPMF` outside the level $E_n$. -/
theorem moranStationaryPMF_of_sum_ne {d : ℕ} (α κ : Fin d → ℝ) {n : ℕ} {a : Fin d → ℕ}
    (ha : ∑ i, a i ≠ n) :
    moranStationaryPMF α κ n a = 0 :=
  ite_eq_right ha

/-- Nonnegativity of `moranStationaryPMF` when $\alpha > 0$ and $\kappa \ge 0$. -/
theorem moranStationaryPMF_nonneg {d : ℕ} {α κ : Fin d → ℝ} (hα : ∀ i, 0 < α i)
    (hκ : ∀ i, 0 ≤ κ i) (n : ℕ) (a : Fin d → ℕ) :
    0 ≤ moranStationaryPMF α κ n a := by
  rw [moranStationaryPMF_def]
  split_ifs
  · by_cases hd : 0 < d
    · exact div_nonneg (moranWeight_nonneg hα hκ a) (partitionMoran_nonneg hd hα hκ n)
    · have : d = 0 := Nat.eq_zero_of_not_pos hd
      subst this
      simp [partitionMoran_def, TauCeti.Probability.dirichletMeasure_eq_zero_of_invalid]
  · exact le_rfl

/-- Strict positivity of `moranStationaryPMF` on $E_n$ when $d > 0$, $\alpha > 0$, and
$\kappa > 0$. -/
theorem moranStationaryPMF_pos {d : ℕ} (hd : 0 < d) {α κ : Fin d → ℝ} (hα : ∀ i, 0 < α i)
    (hκ : ∀ i, 0 < κ i) {n : ℕ} {a : Fin d → ℕ} (ha : ∑ i, a i = n) :
    0 < moranStationaryPMF α κ n a := by
  rw [moranStationaryPMF_of_sum_eq α κ ha]
  exact div_pos (moranWeight_pos hd hα hκ a) (partitionMoran_pos hd hα hκ n)

/-- Normalization of `moranStationaryPMF` to total mass $1$ over `Finset.piAntidiag`. -/
theorem sum_piAntidiag_moranStationaryPMF {d : ℕ} (hd : 0 < d) {α κ : Fin d → ℝ}
    (hα : ∀ i, 0 < α i) (hκ : ∀ i, 0 < κ i) (n : ℕ) :
    ∑ a ∈ Finset.piAntidiag Finset.univ n, moranStationaryPMF α κ n a = 1 := by
  have hsum :
      ∑ a ∈ Finset.piAntidiag Finset.univ n, moranStationaryPMF α κ n a =
        (∑ a ∈ Finset.piAntidiag Finset.univ n, moranWeight α κ a) / partitionMoran α κ n := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    exact moranStationaryPMF_of_sum_eq α κ (mem_piAntidiag_univ.mp ha)
  rw [hsum, sum_piAntidiag_moranWeight hd hα κ n,
    div_self (partitionMoran_pos hd hα hκ n).ne']

/-- Rising-Pochhammer formula for `moranStationaryPMF` on states in $E_n$. -/
theorem moranStationaryPMF_eq_pochhammer {d : ℕ} (hd : 0 < d) {α : Fin d → ℝ}
    (hα : ∀ i, 0 < α i) (κ : Fin d → ℝ) {n : ℕ} {a : Fin d → ℕ} (ha : ∑ i, a i = n) :
    moranStationaryPMF α κ n a =
      ((∏ i, κ i ^ a i) * (Nat.multinomial Finset.univ a : ℝ) *
        ((∏ i, (ascPochhammer ℝ (a i)).eval (α i)) /
          (ascPochhammer ℝ n).eval (∑ i, α i))) / partitionMoran α κ n := by
  rw [moranStationaryPMF_of_sum_eq α κ ha, moranWeight_def]
  have hαsum : 0 < ∑ i, α i :=
    Finset.sum_pos (fun i _ ↦ hα i) ⟨⟨0, hd⟩, Finset.mem_univ _⟩
  have hasum : ∑ i, (a i : ℝ) = (n : ℝ) := by rw [← Nat.cast_sum, ha]
  have hnum : ∏ i, (ascPochhammer ℝ (a i)).eval (α i) =
      ∏ i, Real.Gamma (α i + a i) / Real.Gamma (α i) :=
    Finset.prod_congr rfl fun i _ ↦ Hypergeometric.ascPochhammer_eval_pos_eq_Gamma_div (hα i) (a i)
  have hden : (ascPochhammer ℝ n).eval (∑ i, α i) =
      Real.Gamma (∑ i, α i + n) / Real.Gamma (∑ i, α i) :=
    Hypergeometric.ascPochhammer_eval_pos_eq_Gamma_div hαsum n
  rw [hasum, hnum, hden, div_div_eq_mul_div]
  congr 1
  ring

/-- The Moran stationary distribution as a measure on `LevelState d n`. -/
def moranStationaryMeasure {d : ℕ} (α κ : Fin d → ℝ) (n : ℕ) : Measure (LevelState d n) :=
  ∑ x : LevelState d n, ENNReal.ofReal (moranStationaryPMF α κ n x.1) • Measure.dirac x

/-- Definitional expansion of `moranStationaryMeasure`. -/
theorem moranStationaryMeasure_def {d : ℕ} (α κ : Fin d → ℝ) (n : ℕ) :
    moranStationaryMeasure α κ n =
      ∑ x : LevelState d n, ENNReal.ofReal (moranStationaryPMF α κ n x.1) • Measure.dirac x := rfl

/-- Extended-nonnegative singleton mass of `moranStationaryMeasure`. -/
theorem moranStationaryMeasure_singleton {d : ℕ} (α κ : Fin d → ℝ) (n : ℕ)
    (x : LevelState d n) :
    moranStationaryMeasure α κ n {x} = ENNReal.ofReal (moranStationaryPMF α κ n x.1) := by
  rw [moranStationaryMeasure_def, FunLike.coe_sum, Finset.sum_apply]
  rw [Finset.sum_eq_single x]
  · simp [Measure.dirac_apply' x (measurableSet_singleton x)]
  · intro y _ hy
    simp [Measure.dirac_apply' y (measurableSet_singleton x), hy.symm]
  · intro hx; exact False.elim (hx (Finset.mem_univ x))

/-- Real-valued singleton mass of `moranStationaryMeasure` when $\alpha > 0$ and $\kappa \ge 0$. -/
theorem moranStationaryMeasure_real_singleton {d : ℕ} {α κ : Fin d → ℝ}
    (hα : ∀ i, 0 < α i) (hκ : ∀ i, 0 ≤ κ i) (n : ℕ) (x : LevelState d n) :
    (moranStationaryMeasure α κ n).real {x} = moranStationaryPMF α κ n x.1 := by
  rw [measureReal_def, moranStationaryMeasure_singleton,
    ENNReal.toReal_ofReal (moranStationaryPMF_nonneg hα hκ n x.1)]

/-- For $d > 0$, $\alpha > 0$, and $\kappa > 0$, `moranStationaryMeasure α κ n` is a probability
measure on `LevelState d n`. -/
theorem isProbabilityMeasure_moranStationaryMeasure {d : ℕ} (hd : 0 < d) {α κ : Fin d → ℝ}
    (hα : ∀ i, 0 < α i) (hκ : ∀ i, 0 < κ i) (n : ℕ) :
    IsProbabilityMeasure (moranStationaryMeasure α κ n) := by
  refine ⟨?_⟩
  rw [moranStationaryMeasure_def, FunLike.coe_sum, Finset.sum_apply]
  have h1 :
      ∑ x : LevelState d n, (ENNReal.ofReal (moranStationaryPMF α κ n x.1) • Measure.dirac x)
          Set.univ =
        ∑ x : LevelState d n, ENNReal.ofReal (moranStationaryPMF α κ n x.1) := by
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    simp [Measure.dirac_apply_of_mem (Set.mem_univ x)]
  rw [h1, ← ENNReal.ofReal_sum_of_nonneg fun x _ ↦
      moranStationaryPMF_nonneg hα (fun i ↦ (hκ i).le) n x.1]
  have hsum :
      ∑ x : LevelState d n, moranStationaryPMF α κ n x.1 =
        ∑ a ∈ Finset.piAntidiag Finset.univ n, moranStationaryPMF α κ n a :=
    Finset.sum_coe_sort (Finset.piAntidiag Finset.univ n) (moranStationaryPMF α κ n)
  rw [hsum, sum_piAntidiag_moranStationaryPMF hd hα hκ n, ENNReal.ofReal_one]

/-! ### 4. Detailed Balance, Stationarity, and Uniqueness -/

private theorem prod_split_two {d : ℕ} (f : Fin d → ℝ) {i j : Fin d} (hij : i ≠ j) :
    ∏ k : Fin d, f k = f i * (f j * ∏ k ∈ (Finset.univ.erase i).erase j, f k) := by
  rw [← Finset.mul_prod_erase Finset.univ f (Finset.mem_univ i)]
  congr 1
  exact (Finset.mul_prod_erase (Finset.univ.erase i) f
    (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)).symm

private theorem multinomial_split_two {d n : ℕ} {a : Fin d → ℕ} (ha : ∑ k, a k = n)
    {i j : Fin d} (hij : i ≠ j) :
    (Nat.multinomial Finset.univ a : ℝ) =
      (n ! : ℝ) * (((a i)! : ℝ)⁻¹ * (((a j)! : ℝ)⁻¹ *
        (∏ k ∈ (Finset.univ.erase i).erase j, ((a k)! : ℝ))⁻¹)) := by
  have hm := congrArg (Nat.cast : ℕ → ℝ) (Nat.multinomial_spec Finset.univ a)
  rw [ha, Nat.cast_mul, Nat.cast_prod,
    prod_split_two (fun k ↦ ((a k)! : ℝ)) hij, mul_comm] at hm
  have hne : ((a i)! : ℝ) * (((a j)! : ℝ) *
      ∏ k ∈ (Finset.univ.erase i).erase j, ((a k)! : ℝ)) ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
      (mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
        (Finset.prod_ne_zero_iff.mpr fun k _ ↦ Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)))
  rw [eq_div_of_mul_eq hne hm, div_eq_mul_inv, mul_inv, mul_inv]

private theorem moranWeight_swap_balance {d n : ℕ} (hn : 1 ≤ n)
    {κ p : Fin d → ℝ} (hκ : ∀ i, 0 < κ i) {v : ℝ} (hv : 0 < v) (hp : ∀ i, 0 < p i)
    {x y : LevelState d n} {i j : Fin d} (hij : i ≠ j) (hi : 1 ≤ x.1 i)
    (hy : y.1 = x.1 - Pi.single i 1 + Pi.single j 1) :
    moranWeight (moranAlpha κ v p n) κ x.1 * moranRate κ v p x y =
      moranWeight (moranAlpha κ v p n) κ y.1 * moranRate κ v p y x := by
  let α := moranAlpha κ v p n
  have hα : ∀ k, 0 < α k := fun k ↦ moranAlpha_pos hn hκ hv hp k
  obtain ⟨hyj, hx, _, hyi_add, hyj_eq, hyk⟩ := swap_symm hij hi hy
  have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have hvp : ∀ k, v * p k = κ k * α k * (n : ℝ)⁻¹ := fun k ↦ by
    dsimp only [α, moranAlpha]
    field_simp [(hκ k).ne', hn_ne]
  have hrx : moranRate κ v p x y =
      (x.1 i : ℝ) * (κ j * (n : ℝ)⁻¹ * ((x.1 j : ℝ) + α j)) := by
    rw [moranRate_swap κ v p hn hij hi hy, hvp j]
    ring
  have hry : moranRate κ v p y x =
      (y.1 j : ℝ) * (κ i * (n : ℝ)⁻¹ * ((y.1 i : ℝ) + α i)) := by
    rw [moranRate_swap κ v p hn hij.symm hyj hx, hvp i]
    ring
  have hsumX : ∑ k, (x.1 k : ℝ) = n := by rw [← Nat.cast_sum, levelState_sum x]
  have hsumY : ∑ k, (y.1 k : ℝ) = n := by rw [← Nat.cast_sum, levelState_sum y]
  let S : Finset (Fin d) := (Finset.univ.erase i).erase j
  have hk_S : ∀ k ∈ S, y.1 k = x.1 k := fun k hk ↦ by
    have hk' := Finset.mem_erase.mp hk
    have hk'' := Finset.mem_erase.mp hk'.2
    exact hyk k hk''.1 hk'.1
  have hPκ : ∏ k ∈ S, κ k ^ y.1 k = ∏ k ∈ S, κ k ^ x.1 k :=
    Finset.prod_congr rfl fun k hk ↦ by rw [hk_S k hk]
  have hPfac : ∏ k ∈ S, ((y.1 k)! : ℝ) = ∏ k ∈ S, ((x.1 k)! : ℝ) :=
    Finset.prod_congr rfl fun k hk ↦ by rw [hk_S k hk]
  have hPΓ : ∏ k ∈ S, Real.Gamma (α k + y.1 k) / Real.Gamma (α k) =
      ∏ k ∈ S, Real.Gamma (α k + x.1 k) / Real.Gamma (α k) :=
    Finset.prod_congr rfl fun k hk ↦ by rw [hk_S k hk]
  have hfacI : ((x.1 i)! : ℝ) = (x.1 i : ℝ) * ((y.1 i)! : ℝ) := by
    rw [← hyi_add, Nat.factorial_succ]; push_cast; ring
  have hfacJ : ((y.1 j)! : ℝ) = (y.1 j : ℝ) * ((x.1 j)! : ℝ) := by
    rw [hyj_eq, Nat.factorial_succ]; push_cast; ring
  have hκI : κ i ^ x.1 i = κ i * κ i ^ y.1 i := by rw [← hyi_add, pow_succ']
  have hκJ : κ j ^ y.1 j = κ j * κ j ^ x.1 j := by rw [hyj_eq, pow_succ']
  have hΓI : Real.Gamma (α i + x.1 i) = (α i + y.1 i) * Real.Gamma (α i + y.1 i) := by
    rw [← hyi_add, Nat.cast_add, Nat.cast_one, ← add_assoc]
    exact Real.Gamma_add_one (add_pos_of_pos_of_nonneg (hα i) (Nat.cast_nonneg _)).ne'
  have hΓJ : Real.Gamma (α j + y.1 j) = (α j + x.1 j) * Real.Gamma (α j + x.1 j) := by
    rw [hyj_eq, Nat.cast_add, Nat.cast_one, ← add_assoc]
    exact Real.Gamma_add_one (add_pos_of_pos_of_nonneg (hα j) (Nat.cast_nonneg _)).ne'
  have hxi_ne : (x.1 i : ℝ) ≠ 0 := by exact_mod_cast (by omega : x.1 i ≠ 0)
  have hyj_ne : (y.1 j : ℝ) ≠ 0 := by exact_mod_cast (by omega : y.1 j ≠ 0)
  let M :=
    ((Real.Gamma (∑ k, α k) / Real.Gamma (∑ k, α k + n)) * (n ! : ℝ) *
        (∏ k ∈ S, κ k ^ x.1 k) * (∏ k ∈ S, ((x.1 k)! : ℝ))⁻¹ *
        (∏ k ∈ S, Real.Gamma (α k + x.1 k) / Real.Gamma (α k))) *
      (κ i ^ y.1 i * κ j ^ x.1 j * ((y.1 i)! : ℝ)⁻¹ * ((x.1 j)! : ℝ)⁻¹ *
        (Real.Gamma (α i + y.1 i) / Real.Gamma (α i)) *
        (Real.Gamma (α j + x.1 j) / Real.Gamma (α j)))
  have hLHS :
      moranWeight α κ x.1 * moranRate κ v p x y =
        M * ((x.1 i : ℝ)⁻¹ * (x.1 i : ℝ)) *
          (κ i * (α i + y.1 i) * (κ j * (n : ℝ)⁻¹ * ((x.1 j : ℝ) + α j))) := by
    rw [moranWeight_def, hsumX, hrx,
      prod_split_two (fun k ↦ κ k ^ x.1 k) hij,
      prod_split_two (fun k ↦ Real.Gamma (α k + x.1 k) / Real.Gamma (α k)) hij,
      multinomial_split_two (levelState_sum x) hij,
      hκI, hfacI, mul_inv, hΓI, mul_div_assoc]
    dsimp only [M, S]
    ring
  have hRHS :
      moranWeight α κ y.1 * moranRate κ v p y x =
        M * ((y.1 j : ℝ)⁻¹ * (y.1 j : ℝ)) *
          (κ j * (α j + x.1 j) * (κ i * (n : ℝ)⁻¹ * ((y.1 i : ℝ) + α i))) := by
    rw [moranWeight_def, hsumY, hry,
      prod_split_two (fun k ↦ κ k ^ y.1 k) hij,
      prod_split_two (fun k ↦ Real.Gamma (α k + y.1 k) / Real.Gamma (α k)) hij,
      multinomial_split_two (levelState_sum y) hij,
      hPκ, hPfac, hPΓ, hκJ, hfacJ, mul_inv, hΓJ, mul_div_assoc]
    dsimp only [M, S]
    ring
  rw [hLHS, hRHS, inv_mul_cancel₀ hxi_ne, inv_mul_cancel₀ hyj_ne]
  ring

/-- **Etheridge–Griffiths detailed balance**: the Moran stationary distribution
`moranStationaryMeasure` is reversible with respect to `moranRate κ v p`. -/
theorem moranRate_isJumpReversible {d n : ℕ} (hd : 0 < d) (hn : 1 ≤ n)
    {κ p : Fin d → ℝ} (hκ : ∀ i, 0 < κ i) {v : ℝ} (hv : 0 < v) (hp : ∀ i, 0 < p i) :
    ProbabilityTheory.IsJumpReversible
      (moranStationaryMeasure (moranAlpha κ v p n) κ n) (moranRate κ v p) := by
  let α := moranAlpha κ v p n
  have hα : ∀ i, 0 < α i := fun i ↦ moranAlpha_pos hn hκ hv hp i
  have hκ0 : ∀ i, 0 ≤ κ i := fun i ↦ (hκ i).le
  intro x y _
  rw [moranStationaryMeasure_real_singleton hα hκ0 n x,
    moranStationaryMeasure_real_singleton hα hκ0 n y,
    moranStationaryPMF_of_sum_eq α κ (levelState_sum x),
    moranStationaryPMF_of_sum_eq α κ (levelState_sum y),
    div_mul_eq_mul_div, div_mul_eq_mul_div,
    div_left_inj₀ (partitionMoran_pos hd hα hκ n).ne']
  by_cases hswap : ∃ i j : Fin d, i ≠ j ∧ 1 ≤ x.1 i ∧ y.1 = x.1 - Pi.single i 1 + Pi.single j 1
  · obtain ⟨i, j, hij, hi, hy⟩ := hswap
    exact moranWeight_swap_balance hn hκ hv hp hij hi hy
  · have hswap_rev :
        ¬ ∃ j i : Fin d, j ≠ i ∧ 1 ≤ y.1 j ∧ x.1 = y.1 - Pi.single j 1 + Pi.single i 1 := by
      rintro ⟨j, i, hji, hj, hx⟩
      obtain ⟨hi', hy', _⟩ := swap_symm hji hj hx
      exact hswap ⟨i, j, hji.symm, hi', hy'⟩
    rw [moranRate_eq_zero_of κ v p hswap, moranRate_eq_zero_of κ v p hswap_rev, mul_zero,
      mul_zero]

/-- Jump invariance of `moranStationaryMeasure (moranAlpha κ v p n) κ n` under `moranRate`. -/
theorem moranRate_isJumpInvariant {d n : ℕ} (hd : 0 < d) (hn : 1 ≤ n)
    {κ p : Fin d → ℝ} (hκ : ∀ i, 0 < κ i) {v : ℝ} (hv : 0 < v) (hp : ∀ i, 0 < p i) :
    ProbabilityTheory.IsJumpInvariant
      (moranStationaryMeasure (moranAlpha κ v p n) κ n) (moranRate κ v p) := by
  let _ := isProbabilityMeasure_moranStationaryMeasure hd
    (fun i ↦ moranAlpha_pos hn hκ hv hp i) hκ n
  exact (moranRate_isJumpReversible hd hn hκ hv hp).isJumpInvariant

/-- Semigroup expectation invariance for the continuous-time Moran Markov semigroup. -/
theorem moran_semigroup_invariant {d n : ℕ} (hd : 0 < d) (hn : 1 ≤ n)
    {κ p : Fin d → ℝ} (hκ : ∀ i, 0 < κ i) {v : ℝ} (hv : 0 < v) (hp : ∀ i, 0 < p i)
    (t : ℝ) (f : LevelState d n → ℝ) :
    ∫ x, ProbabilityTheory.jumpSemigroup (moranRate κ v p) t f x
        ∂moranStationaryMeasure (moranAlpha κ v p n) κ n =
      ∫ x, f x ∂moranStationaryMeasure (moranAlpha κ v p n) κ n := by
  let _ := isProbabilityMeasure_moranStationaryMeasure hd
    (fun i ↦ moranAlpha_pos hn hκ hv hp i) hκ n
  exact (moranRate_isJumpInvariant hd hn hκ hv hp).integral_jumpSemigroup t f

private theorem levelState_swap_induction {d n : ℕ} (P : LevelState d n → Prop)
    (hstep : ∀ (x : LevelState d n) {i j : Fin d}, i ≠ j → ∀ (hi : 1 ≤ x.1 i),
      P x → P (swapState x j hi))
    {a b : LevelState d n} (ha : P a) : P b := by
  suffices h : ∀ (m : ℕ) (x : LevelState d n), ∑ k, (x.1 k - b.1 k) = m → P x → P b from
    h (∑ k, (a.1 k - b.1 k)) a rfl ha
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro x hm hPx
    by_cases hm0 : m = 0
    · subst hm0
      have hle : ∀ k, x.1 k ≤ b.1 k := fun k ↦
        Nat.sub_eq_zero_iff_le.mp (Finset.sum_eq_zero_iff.mp hm k (Finset.mem_univ k))
      have heq : ∀ k, x.1 k = b.1 k := fun k ↦
        (Finset.sum_eq_sum_iff_of_le fun j _ ↦ hle j).mp
          ((levelState_sum x).trans (levelState_sum b).symm) k (Finset.mem_univ k)
      exact (Subtype.ext (funext heq)) ▸ hPx
    · have hne0 : ∃ i : Fin d, x.1 i - b.1 i ≠ 0 := by
        by_contra hall
        push Not at hall
        have hz : ∑ k, (x.1 k - b.1 k) = 0 := Finset.sum_eq_zero fun k _ ↦ hall k
        exact hm0 (hm.symm.trans hz)
      obtain ⟨i, hi0⟩ := hne0
      have hbi_lt : b.1 i < x.1 i := by omega
      have hxi1 : 1 ≤ x.1 i := by omega
      have hexj : ∃ j : Fin d, x.1 j < b.1 j := by
        by_contra hnone
        push Not at hnone
        have hsum_lt : ∑ k, b.1 k < ∑ k, x.1 k :=
          Finset.sum_lt_sum (fun k _ ↦ hnone k) ⟨i, Finset.mem_univ i, hbi_lt⟩
        rw [levelState_sum x, levelState_sum b] at hsum_lt
        exact lt_irrefl n hsum_lt
      obtain ⟨j, hxj_lt⟩ := hexj
      have hij : i ≠ j := fun h ↦ by subst h; omega
      let x' := swapState x j hxi1
      have hx' : P x' := hstep x hij hxi1 hPx
      have hx'i : x'.1 i = x.1 i - 1 := by
        simp [x', swapState, hij]
      have hx'j : x'.1 j = x.1 j + 1 := by
        simp [x', swapState, hij.symm]
      have hx'k : ∀ k, k ≠ i → k ≠ j → x'.1 k = x.1 k := fun k hki hkj ↦ by
        simp [x', swapState, hki, hkj]
      have hdec : ∑ k, (x'.1 k - b.1 k) < m := by
        rw [← hm]
        refine Finset.sum_lt_sum (fun k _ ↦ ?_) ⟨i, Finset.mem_univ i, ?_⟩
        · by_cases hki : k = i
          · subst hki; rw [hx'i]; omega
          · by_cases hkj : k = j
            · subst hkj; rw [hx'j]; omega
            · rw [hx'k k hki hkj]
        · rw [hx'i]; omega
      exact ih (∑ k, (x'.1 k - b.1 k)) hdec x' rfl hx'

/-- **Uniqueness of the Moran stationary distribution**: under positive rates $\kappa_i > 0$,
$v > 0$, $p_i > 0$, and $1 \le n$, `moranStationaryMeasure (moranAlpha κ v p n) κ n` is the
unique `IsJumpInvariant` probability measure on `LevelState d n`. -/
theorem moran_stationary_unique {d n : ℕ} (hd : 0 < d) (hn : 1 ≤ n)
    {κ p : Fin d → ℝ} (hκ : ∀ i, 0 < κ i) {v : ℝ} (hv : 0 < v) (hp : ∀ i, 0 < p i)
    {μ : Measure (LevelState d n)} [IsProbabilityMeasure μ]
    (hμ : ProbabilityTheory.IsJumpInvariant μ (moranRate κ v p)) :
    μ = moranStationaryMeasure (moranAlpha κ v p n) κ n := by
  let α := moranAlpha κ v p n
  let π := moranStationaryMeasure α κ n
  have hα : ∀ i, 0 < α i := fun i ↦ moranAlpha_pos hn hκ hv hp i
  have hκ0 : ∀ i, 0 ≤ κ i := fun i ↦ (hκ i).le
  let _ := isProbabilityMeasure_moranStationaryMeasure hd hα hκ n
  have hπ_pos : ∀ x : LevelState d n, 0 < π.real {x} := fun x ↦ by
    rw [moranStationaryMeasure_real_singleton hα hκ0 n x]
    exact moranStationaryPMF_pos hd hα hκ (levelState_sum x)
  have hrev := moranRate_isJumpReversible hd hn hκ hv hp
  have hq0 := moranRate_nonneg_offDiag n hκ0 hv.le (fun i ↦ (hp i).le)
  let r : LevelState d n → ℝ := fun x ↦ μ.real {x} / π.real {x}
  have hne : (Finset.univ : Finset (LevelState d n)).Nonempty := by
    let i₀ : Fin d := ⟨0, hd⟩
    exact ⟨⟨Pi.single i₀ n, mem_piAntidiag_univ.mpr (by simp)⟩, Finset.mem_univ _⟩
  obtain ⟨x₀, _, hx₀_min⟩ := Finset.exists_min_image Finset.univ r hne
  have hconst_r : ∀ y : LevelState d n, r y = r x₀ := by
    refine fun y ↦ levelState_swap_induction (fun x ↦ r x = r x₀) (fun x i j hij hi hrx ↦ ?_) rfl
    have hbal := hμ.sum_erase_measureReal_mul_eq x
    have hdiff : ∑ z ∈ Finset.univ.erase x, (r z - r x) * (π.real {x} * moranRate κ v p x z) =
        0 := by
      have hL : ∑ z ∈ Finset.univ.erase x, r z * (π.real {x} * moranRate κ v p x z) =
          ∑ z ∈ Finset.univ.erase x, μ.real {z} * moranRate κ v p z x := by
        refine Finset.sum_congr rfl fun z hz ↦ ?_
        have hzx := Finset.ne_of_mem_erase hz
        have hπ_rev : π.real {x} * moranRate κ v p x z = π.real {z} * moranRate κ v p z x :=
          hrev hzx.symm
        rw [hπ_rev]
        dsimp only [r]
        rw [← mul_assoc, div_mul_cancel₀ _ (hπ_pos z).ne']
      have hR : ∑ z ∈ Finset.univ.erase x, r x * (π.real {x} * moranRate κ v p x z) =
          μ.real {x} * ∑ z ∈ Finset.univ.erase x, moranRate κ v p x z := by
        rw [← Finset.mul_sum, ← Finset.mul_sum, ← mul_assoc]
        dsimp only [r]
        rw [div_mul_cancel₀ _ (hπ_pos x).ne']
      simp_rw [sub_mul, Finset.sum_sub_distrib, hL, hR, hbal, sub_self]
    have hnonneg : ∀ z ∈ Finset.univ.erase x,
        0 ≤ (r z - r x) * (π.real {x} * moranRate κ v p x z) := by
      intro z hz
      have hrz : r x ≤ r z := by rw [hrx]; exact hx₀_min z (Finset.mem_univ z)
      exact mul_nonneg (sub_nonneg.mpr hrz)
        (mul_nonneg (hπ_pos x).le (hq0 (Finset.ne_of_mem_erase hz).symm))
    let y' := swapState x j hi
    have hy'eq : y'.1 = x.1 - Pi.single i 1 + Pi.single j 1 := rfl
    have hxy' : x ≠ y' := mt (congrArg Subtype.val) (swap_symm hij hi hy'eq).2.2.1
    have hterm := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hdiff y'
      (Finset.mem_erase.mpr ⟨hxy'.symm, Finset.mem_univ y'⟩)
    have hq_pos : 0 < moranRate κ v p x y' :=
      moranRate_swap_pos hn hκ0 hv hp hij hi hy'eq
    have hprod_ne : π.real {x} * moranRate κ v p x y' ≠ 0 :=
      (mul_pos (hπ_pos x) hq_pos).ne'
    have hrz0 : r y' - r x = 0 := (mul_eq_zero.mp hterm).resolve_right hprod_ne
    linarith
  have hsum_one (ν : Measure (LevelState d n)) [IsProbabilityMeasure ν] :
      ∑ x : LevelState d n, ν.real {x} = 1 := by
    simp
  have hμ_eq : ∀ y : LevelState d n, μ.real {y} = r x₀ * π.real {y} := fun y ↦ by
    have := hconst_r y
    dsimp only [r] at this
    exact (div_eq_iff (hπ_pos y).ne').mp this
  have hrx0_one : r x₀ = 1 := by
    have h1 := hsum_one μ
    simp_rw [hμ_eq, ← Finset.mul_sum, hsum_one π, mul_one] at h1
    exact h1
  refine Measure.ext_of_singleton fun y ↦ ?_
  rw [← ofReal_measureReal (μ := μ) (s := {y}),
    ← ofReal_measureReal (μ := π) (s := {y}), hμ_eq y, hrx0_one, one_mul]

/-! ### 5. Neutral Reduction ($\kappa_i \equiv \kappa_0$) and Source Erratum Witness -/

/-- In the neutral regime $\kappa_i \equiv \kappa_0$, the partition function reduces to
$\kappa_0^n$. -/
theorem partitionMoran_const {d : ℕ} (hd : 0 < d) {α : Fin d → ℝ} (hα : ∀ i, 0 < α i)
    (κ₀ : ℝ) (n : ℕ) :
    partitionMoran α (fun _ ↦ κ₀) n = κ₀ ^ n := by
  let _ : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  let _ := TauCeti.Probability.isProbabilityMeasure_dirichletMeasure hα
  have hae : (fun x : EuclideanSpace ℝ (Fin d) ↦ (∑ i, κ₀ * x i) ^ n)
      =ᵐ[TauCeti.Probability.dirichletMeasure α] fun _ ↦ κ₀ ^ n := by
    filter_upwards [TauCeti.Probability.ae_sum_eq_one_dirichletMeasure (a := α)] with x hx
    rw [← Finset.mul_sum, hx, mul_one]
  rw [partitionMoran_def, integral_congr_ae hae, integral_const, probReal_univ, one_smul]

/-- In the neutral regime $\kappa_i \equiv \kappa_0 > 0$, `moranStationaryPMF` reduces to the
Dirichlet-multinomial PMF with parameters $(n, \alpha)$. -/
theorem moranStationaryPMF_const {d : ℕ} (hd : 0 < d) {α : Fin d → ℝ} (hα : ∀ i, 0 < α i)
    {κ₀ : ℝ} (hκ₀ : 0 < κ₀) (n : ℕ) (a : Fin d → ℕ) :
    moranStationaryPMF α (fun _ ↦ κ₀) n a =
      (@TauCeti.Probability.dirichletMultinomialMeasure (Fin d) _ ⟨⟨0, hd⟩⟩ n α).real {a} := by
  let _ : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  rw [TauCeti.Probability.dirichletMultinomialMeasure_real_singleton hα n a,
    moranStationaryPMF_def]
  split_ifs with ha
  · rw [partitionMoran_const hd hα κ₀ n, moranWeight_def]
    have hκprod : ∏ i : Fin d, κ₀ ^ a i = κ₀ ^ n := by
      rw [Finset.prod_pow_eq_pow_sum, ha]
    have hmult : (Nat.multinomial Finset.univ a : ℝ) =
        (n ! : ℝ) / ∏ i, ((a i)! : ℝ) := by
      have hm := congrArg (Nat.cast : ℕ → ℝ) (Nat.multinomial_spec Finset.univ a)
      rw [ha, Nat.cast_mul, Nat.cast_prod] at hm
      have hfac_ne : (∏ i, ((a i)! : ℝ)) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun i _ ↦ Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      exact eq_div_of_mul_eq hfac_ne (by linarith)
    have hasum : ∑ i, (a i : ℝ) = (n : ℝ) := by rw [← Nat.cast_sum, ha]
    rw [hκprod, hmult, hasum]
    field_simp [hκ₀.ne']
  · rfl

/-- Counterexample backing the Section 3 erratum: evaluating $\mathbb{E}[(\sum_i \kappa_0 \xi_i)^n]$
against the `Dirichlet-multinomial(n, α)` law yields $n^n \kappa_0^n$ rather than $\kappa_0^n$
(at $d = 2$, $n = 2$, $\alpha = (1, 1)$, $\kappa_0 = 1$, this gives $4 \ne 1$). -/
theorem dirichletMultinomial_partition_counterexample :
    ∫ ξ : Fin 2 → ℕ, (∑ i, (1 : ℝ) * (ξ i : ℝ)) ^ 2
        ∂TauCeti.Probability.dirichletMultinomialMeasure 2 ![1, 1] = 4 ∧
      partitionMoran ![1, 1] (fun _ : Fin 2 ↦ (1 : ℝ)) 2 = 1 := by
  have hα : ∀ i : Fin 2, 0 < (![1, 1] : Fin 2 → ℝ) i :=
    Fin.forall_fin_two.mpr ⟨one_pos, one_pos⟩
  let _ := TauCeti.Probability.isProbabilityMeasure_dirichletMultinomialMeasure hα 2
  have hint :
      ∫ ξ : Fin 2 → ℕ, (∑ i, (1 : ℝ) * (ξ i : ℝ)) ^ 2
          ∂TauCeti.Probability.dirichletMultinomialMeasure 2 ![1, 1] =
        (2 : ℝ) ^ 2 := by
    rw [TauCeti.Probability.integral_dirichletMultinomialMeasure]
    have hi := TauCeti.Probability.integral_dirichletMultinomialMeasure
      (fun _ : Fin 2 → ℕ ↦ (1 : ℝ)) (a := ![1, 1]) 2
    simp only [smul_eq_mul, mul_one, integral_const, probReal_univ] at hi
    refine Eq.trans (Finset.sum_congr
      (g := fun k ↦ (TauCeti.Probability.dirichletMultinomialMeasure 2 ![1, 1]).real {k} *
        (2 : ℝ) ^ 2) rfl fun k hk ↦ ?_) ?_
    · simp only [Finset.mem_piAntidiag] at hk
      simp only [one_mul, smul_eq_mul, ← Nat.cast_sum, hk.1]
      norm_num
    · rw [← Finset.sum_mul, ← hi, one_mul]
  refine ⟨?_, ?_⟩
  · rw [hint]; norm_num
  · rw [partitionMoran_const (by norm_num) hα 1 2]; norm_num

/-! ### 6. Concrete Asymmetric Non-Vacuity Witness ($d = 2, n = 2$) -/

/-- Non-vacuity witness on a genuine asymmetric Moran model ($d = 2$, $n = 2$, $\kappa = (1, 2)$,
$v = 1$, $p = (1/2, 1/2)$): the stationary measure is a probability measure, satisfies detailed
balance (`IsJumpReversible`), and exhibits strictly asymmetric jump rates. -/
theorem moran_asymmetric_witness :
    let κ : Fin 2 → ℝ := ![1, 2]
    let p : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    let α := moranAlpha κ 1 p 2
    IsProbabilityMeasure (moranStationaryMeasure α κ 2) ∧
      ProbabilityTheory.IsJumpReversible (moranStationaryMeasure α κ 2) (moranRate κ 1 p) ∧
      κ 0 ≠ κ 1 ∧
      0 < moranRate (n := 2) κ 1 p
        ⟨![2, 0], Finset.mem_piAntidiag.mpr ⟨by decide, fun _ _ ↦ Finset.mem_univ _⟩⟩
        ⟨![1, 1], Finset.mem_piAntidiag.mpr ⟨by decide, fun _ _ ↦ Finset.mem_univ _⟩⟩ := by
  intro κ p α
  have hκ : ∀ i : Fin 2, 0 < κ i := Fin.forall_fin_two.mpr ⟨by norm_num [κ], by norm_num [κ]⟩
  have hp : ∀ i : Fin 2, 0 < p i := Fin.forall_fin_two.mpr ⟨by norm_num [p], by norm_num [p]⟩
  have hα : ∀ i : Fin 2, 0 < α i := fun i ↦ moranAlpha_pos (by decide) hκ one_pos hp i
  refine ⟨isProbabilityMeasure_moranStationaryMeasure (by decide) hα hκ 2,
    moranRate_isJumpReversible (by decide) (by decide) hκ one_pos hp, by norm_num [κ], ?_⟩
  refine moranRate_swap_pos (by decide) (fun i ↦ (hκ i).le) one_pos hp
    (i := 0) (j := 1) (by decide) (by decide) ?_
  ext k; fin_cases k <;> decide

end Papers.arxiv_2311_17979

end
