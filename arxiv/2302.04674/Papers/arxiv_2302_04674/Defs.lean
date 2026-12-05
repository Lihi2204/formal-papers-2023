module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yiheng Wei, Linlin Zhao, Xuan Zhao, Jinde
   Cao, "On some analytic properties of nabla tempered fractional calculus", arXiv:2302.04674
   (v1), https://arxiv.org/abs/2302.04674. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.DiscreteFractional.DeltaLaplace
public import PaperLib.Analysis.DiscreteFractional.RiemannLiouville
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Topology.Algebra.InfiniteSum.Basic

/-!
# Definitions and Scale Invariance for Nabla Tempered Fractional Calculus

This module formalizes the foundational domains, untempered and tempered nabla fractional
calculus operators, nabla Taylor series predicates, nabla Laplace transform, discrete convolution,
and scale-invariance properties from Section 2 and Section 3 of Yiheng Wei, Linlin Zhao, Xuan
Zhao, and Jinde Cao, *"On some analytic properties of nabla tempered fractional calculus"*
(`arXiv:2302.04674v1`).

Canonical upstream carriers from `Mathlib` and `PaperLib` are reused directly:
* `backwardDiff (1 : ℝ)` and `(backwardDiff (1 : ℝ))^[n]` for the `n`-th nabla difference,
* `DiscreteFractional.discreteRay`, `DiscreteFractional.raySum`, and `DiscreteFractional.rayConv`
  for shifted discrete rays `\mathbb{N}_c`, finite sums `\sum_{j=c}^k`, and discrete ray
  convolution,
* `Real.risingPow` and `Polynomial.ascPochhammer` for real and integer rising factorial powers,
* `Ring.choose` for generalized binomial coefficients,
* `DiscreteFractional.nablaFracSum`, `DiscreteFractional.nablaRLDiff`, and
  `DiscreteFractional.nablaCaputoDiff` for untempered fractional sums and Riemann--Liouville and
  Caputo nabla fractional differences.

## Main declarations

* `Papers.arxiv_2302_04674.discreteInterval`, `Papers.arxiv_2302_04674.discreteGrid`,
  `Papers.arxiv_2302_04674.posInts`: finite discrete intervals `\mathbb{N}_a^b`, bi-infinite
  shifted grids `\mathbb{Z}_a`, and positive integers `\mathbb{Z}_+ \subset \mathbb{R}`.
* `Papers.arxiv_2302_04674.grunwaldNabla`: Grünwald--Letnikov nabla fractional difference/sum
  and its rising-factorial kernel representations.
* `Papers.arxiv_2302_04674.temperedNablaDiff`,
  `Papers.arxiv_2302_04674.temperedGrunwaldNabla`,
  `Papers.arxiv_2302_04674.temperedRLNabla`,
  `Papers.arxiv_2302_04674.temperedCaputoNabla`: `w`-tempered nabla difference and Grünwald--
  Letnikov, Riemann--Liouville, and Caputo fractional operators, together with exponential
  specializations (`expWeight`, `expNablaDiff`, `expGrunwaldNabla`, `expRLNabla`,
  `expCaputoNabla`) and scale invariance (`tempered_scale_invariance`).
* `Papers.arxiv_2302_04674.HasNablaTaylorSeriesAt`,
  `Papers.arxiv_2302_04674.HasFutureNablaTaylorSeriesOn`,
  `Papers.arxiv_2302_04674.nablaLaplace`, `Papers.arxiv_2302_04674.invNablaLaplace`,
  `Papers.arxiv_2302_04674.nablaLaplaceKernel`, and `Papers.arxiv_2302_04674.nablaConv`.

## Source correspondence

* `TEquation.tex` (`arXiv:2302.04674v1`):
  - `\label{Eq2.2}`, `\label{Eq2.3}`: `grunwaldNabla`, `grunwaldNabla_neg_eq_nablaFracSum`,
    `grunwaldNabla_eq_raySum_risingPow`.
  - `\label{Eq2.9}`--`\label{Eq2.14}`: `temperedGrunwaldNabla`, `temperedNablaDiff`,
    `temperedRLNabla`, `temperedCaputoNabla`,
    `temperedRLNabla_eq_temperedNablaDiff_temperedGrunwaldNabla`,
    `temperedCaputoNabla_eq_temperedGrunwaldNabla_temperedNablaDiff`.
  - `\label{Lemma2.2}`, `\label{Eq2.15}`: `temperedNablaDiff_const_mul`,
    `temperedGrunwaldNabla_const_mul`, `temperedGrunwaldNabla_neg_const_mul`,
    `temperedRLNabla_const_mul`, `temperedCaputoNabla_const_mul`, `tempered_scale_invariance`.
  - `\label{Definition3.1}`, `\label{Eq3.47}`: `HasNablaTaylorSeriesAt`.
  - `\label{Definition3.2}`, `\label{Eq3.63}`: `HasFutureNablaTaylorSeriesOn`.
  - `\label{Definition3.3}`, `\label{Eq3.85}`: `nablaLaplaceSummable`, `nablaLaplace`,
    `invNablaLaplace`, `nablaLaplaceKernel`, `nablaConv`.

## Formalization Notes

None in this module (note the minor variable-name typo `\rho` for `\lambda` in the first line of
Eq. `(2.15)`, both denoting a nonzero scalar multiplier).
-/

public section

namespace Papers.arxiv_2302_04674

open DiscreteFractional Polynomial

/-! ### Shifted discrete domains and index sets -/

/-- The finite discrete interval `\mathbb{N}_a^b := \{a, a + 1, \dots, b\}` consisting of points
on the unit-stepped forward ray `discreteRay a` bounded above by `b`. -/
def discreteInterval (a b : ℝ) : Set ℝ :=
  {k ∈ discreteRay a | k ≤ b}

/-- Defining equation for `discreteInterval`. -/
theorem discreteInterval_def (a b : ℝ) :
    discreteInterval a b = {k ∈ discreteRay a | k ≤ b} := by
  rfl

@[simp]
theorem mem_discreteInterval_iff {a b k : ℝ} :
    k ∈ discreteInterval a b ↔ k ∈ discreteRay a ∧ k ≤ b := by
  rfl

/-- The bi-infinite unit-stepped grid `\mathbb{Z}_a := \{a + m \mid m \in \mathbb{Z}\}`. -/
def discreteGrid (a : ℝ) : Set ℝ :=
  Set.range fun m : ℤ ↦ a + (m : ℝ)

/-- Defining equation for `discreteGrid`. -/
theorem discreteGrid_def (a : ℝ) :
    discreteGrid a = Set.range fun m : ℤ ↦ a + (m : ℝ) := by
  rfl

@[simp]
theorem mem_discreteGrid_iff {a k : ℝ} :
    k ∈ discreteGrid a ↔ ∃ m : ℤ, a + (m : ℝ) = k := by
  rfl

/-- `a` belongs to `discreteGrid a`. -/
theorem self_mem_discreteGrid (a : ℝ) : a ∈ discreteGrid a :=
  ⟨0, by simp⟩

/-- Every forward ray `discreteRay (a + m)` with integer offset `m` lies in `discreteGrid a`. -/
theorem discreteRay_add_intCast_subset_discreteGrid (a : ℝ) (m : ℤ) :
    discreteRay (a + (m : ℝ)) ⊆ discreteGrid a := by
  intro k hk
  rcases (mem_discreteRay_iff (a + (m : ℝ)) k).mp hk with ⟨r, rfl⟩
  exact ⟨m + (r : ℤ), by push_cast; ring⟩

/-- `discreteRay a` is contained in `discreteGrid a`. -/
theorem discreteRay_subset_discreteGrid (a : ℝ) :
    discreteRay a ⊆ discreteGrid a := by
  simpa using discreteRay_add_intCast_subset_discreteGrid a 0

/-- `discreteRay (a + 1)` is contained in `discreteGrid a`. -/
theorem discreteRay_succ_subset_discreteGrid (a : ℝ) :
    discreteRay (a + 1) ⊆ discreteGrid a := by
  simpa using discreteRay_add_intCast_subset_discreteGrid a 1

/-- `discreteGrid a` is closed under integer subtraction shifts. -/
theorem sub_natCast_mem_discreteGrid {a k : ℝ} (hk : k ∈ discreteGrid a) (i : ℕ) :
    k - (i : ℝ) ∈ discreteGrid a := by
  rcases hk with ⟨m, rfl⟩
  exact ⟨m - (i : ℤ), by push_cast; ring⟩

/-- Every point of `discreteGrid a` either lies in `discreteRay (a + 1)` or satisfies `k ≤ a`. -/
theorem mem_discreteRay_succ_or_le_of_mem_discreteGrid {a k : ℝ} (hk : k ∈ discreteGrid a) :
    k ∈ discreteRay (a + 1) ∨ k ≤ a := by
  rcases hk with ⟨m, rfl⟩
  by_cases hm : 1 ≤ m
  · left
    refine ⟨(m - 1).toNat, ?_⟩
    have hm' : ((m - 1).toNat : ℤ) = m - 1 := Int.toNat_of_nonneg (by omega)
    have hcast : (((m - 1).toNat : ℕ) : ℝ) = (m : ℝ) - 1 := by exact_mod_cast hm'
    linarith [hcast]
  · right
    have hm' : m ≤ 0 := by omega
    have hcast : (m : ℝ) ≤ 0 := by exact_mod_cast hm'
    linarith

/-- The set `\mathbb{Z}_+ = \{1, 2, 3, \dots\}` of positive integers embedded in `ℝ`. -/
def posInts : Set ℝ :=
  Set.range fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ)

/-- Defining equation for `posInts`. -/
theorem posInts_def : posInts = Set.range fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) := by
  rfl

@[simp]
theorem mem_posInts_iff {α : ℝ} :
    α ∈ posInts ↔ ∃ n : ℕ, 1 ≤ n ∧ α = (n : ℝ) := by
  constructor
  · rintro ⟨m, rfl⟩
    exact ⟨m + 1, Nat.succ_le_succ (Nat.zero_le m), rfl⟩
  · rintro ⟨n, hn, rfl⟩
    refine ⟨n - 1, ?_⟩
    dsimp only
    exact_mod_cast Nat.sub_add_cancel hn

/-- A real parameter in an open unit interval `(n - 1, n)` is not in `posInts`. -/
theorem notMem_posInts_of_mem_Ioo {n : ℕ} {α : ℝ} (hα : α ∈ Set.Ioo ((n : ℝ) - 1) (n : ℝ)) :
    α ∉ posInts := by
  rintro ⟨m, rfl⟩
  rcases hα with ⟨h1, h2⟩
  dsimp only at h1 h2
  by_cases hm : m + 1 < n
  · have hm' : m + 1 + 1 ≤ n := hm
    have hle : ((m + 1 : ℕ) : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hm'
    linarith
  · have hm' : n ≤ m + 1 := Nat.le_of_not_lt hm
    have hle : (n : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast hm'
    linarith

/-- Floor calculation on an open unit interval `(n - 1, n)` with `1 ≤ n`. -/
theorem natFloor_add_one_of_mem_Ioo {n : ℕ} (hn : 1 ≤ n) {α : ℝ}
    (hα : α ∈ Set.Ioo ((n : ℝ) - 1) (n : ℝ)) :
    Nat.floor α + 1 = n := by
  have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub hn, Nat.cast_one]
  have h0 : 0 ≤ α := by
    have : 0 ≤ ((n - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    linarith [hα.1, hcast]
  have hfl : Nat.floor α = n - 1 := by
    rw [Nat.floor_eq_iff h0]
    exact ⟨by linarith [hα.1, hcast], by rw [hcast]; linarith [hα.2]⟩
  omega

/-! ### Grünwald--Letnikov nabla operator and rising-factorial bridges -/

/-- The `α`-th Grünwald--Letnikov nabla fractional difference/sum `{}_a^{\mathrm{G}}\nabla_k^α x(k)`
defined for `k ∈ discreteRay (a + 1)` by `\sum_{i=0}^{k-a-1} (-1)^i \binom{α}{i} x(k - i)`, and `0`
for `k < a + 1`. -/
noncomputable def grunwaldNabla (a α : ℝ) (x : ℝ → ℝ) (k : ℝ) : ℝ :=
  if a + 1 ≤ k then
    ∑ i ∈ Finset.range (Nat.floor (k - (a + 1)) + 1),
      (-1 : ℝ) ^ i * Ring.choose α i * x (k - (i : ℝ))
  else 0

/-- Defining equation for `grunwaldNabla`. -/
theorem grunwaldNabla_def (a α : ℝ) (x : ℝ → ℝ) (k : ℝ) :
    grunwaldNabla a α x k =
      if a + 1 ≤ k then
        ∑ i ∈ Finset.range (Nat.floor (k - (a + 1)) + 1),
          (-1 : ℝ) ^ i * Ring.choose α i * x (k - (i : ℝ))
      else 0 := by
  rfl

/-- `grunwaldNabla a α x k` vanishes whenever `k < a + 1`. -/
theorem grunwaldNabla_of_lt {a α k : ℝ} (hk : k < a + 1) (x : ℝ → ℝ) :
    grunwaldNabla a α x k = 0 := by
  have hnle : ¬ a + 1 ≤ k := not_le.mpr hk
  simp [grunwaldNabla_def, hnle]

/-- `grunwaldNabla a α x k` vanishes for `k ≤ a`. -/
theorem grunwaldNabla_of_le {a α k : ℝ} (hk : k ≤ a) (x : ℝ → ℝ) :
    grunwaldNabla a α x k = 0 :=
  grunwaldNabla_of_lt (by linarith) x

@[simp]
theorem grunwaldNabla_add_one_add_natCast (a α : ℝ) (x : ℝ → ℝ) (m : ℕ) :
    grunwaldNabla a α x (a + 1 + (m : ℝ)) =
      ∑ i ∈ Finset.range (m + 1),
        (-1 : ℝ) ^ i * Ring.choose α i * x (a + 1 + (m : ℝ) - (i : ℝ)) := by
  have hle : a + 1 ≤ a + 1 + (m : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) m]
  have hsub : a + 1 + (m : ℝ) - (a + 1) = (m : ℝ) := by ring
  rw [grunwaldNabla_def, hsub, Nat.floor_natCast]
  simp only [hle, ↓reduceIte]

@[simp]
theorem grunwaldNabla_zero_order {a k : ℝ} (hk : k ∈ discreteRay (a + 1)) (x : ℝ → ℝ) :
    grunwaldNabla a 0 x k = x k := by
  rcases (mem_discreteRay_iff (a + 1) k).mp hk with ⟨m, rfl⟩
  rw [grunwaldNabla_add_one_add_natCast, Finset.sum_range_succ']
  simp [Ring.choose_zero_succ]

/-- Congruence of `grunwaldNabla` on `discreteRay (a + 1) ∩ (-∞, k]`. -/
theorem grunwaldNabla_congr {a α k : ℝ} {x y : ℝ → ℝ} (hk : k ∈ discreteGrid a)
    (hxy : ∀ j ∈ discreteRay (a + 1), j ≤ k → x j = y j) :
    grunwaldNabla a α x k = grunwaldNabla a α y k := by
  rcases mem_discreteRay_succ_or_le_of_mem_discreteGrid hk with hk' | hle
  · rcases (mem_discreteRay_iff (a + 1) k).mp hk' with ⟨m, rfl⟩
    simp only [grunwaldNabla_add_one_add_natCast]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi' : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hmem : a + 1 + (m : ℝ) - (i : ℝ) ∈ discreteRay (a + 1) := by
      refine ⟨m - i, ?_⟩
      dsimp only
      rw [Nat.cast_sub hi']
      ring
    have hle' : a + 1 + (m : ℝ) - (i : ℝ) ≤ a + 1 + (m : ℝ) := by
      have : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg i
      linarith
    rw [hxy _ hmem hle']
  · simp [grunwaldNabla_of_le hle]

theorem grunwaldNabla_add (a α : ℝ) (x y : ℝ → ℝ) (k : ℝ) :
    grunwaldNabla a α (fun j ↦ x j + y j) k = grunwaldNabla a α x k + grunwaldNabla a α y k := by
  by_cases h : a + 1 ≤ k
  · simp [grunwaldNabla_def, h, mul_add, Finset.sum_add_distrib]
  · simp [grunwaldNabla_def, h]

theorem grunwaldNabla_sub (a α : ℝ) (x y : ℝ → ℝ) (k : ℝ) :
    grunwaldNabla a α (fun j ↦ x j - y j) k = grunwaldNabla a α x k - grunwaldNabla a α y k := by
  by_cases h : a + 1 ≤ k
  · simp [grunwaldNabla_def, h, mul_sub, Finset.sum_sub_distrib]
  · simp [grunwaldNabla_def, h]

theorem grunwaldNabla_const_mul (a α c : ℝ) (x : ℝ → ℝ) (k : ℝ) :
    grunwaldNabla a α (fun j ↦ c * x j) k = c * grunwaldNabla a α x k := by
  by_cases h : a + 1 ≤ k
  · simp only [grunwaldNabla_def, h, ↓reduceIte, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  · simp [grunwaldNabla_def, h]

private lemma cast_negOnePow_nat (i : ℕ) :
    ((((i : ℤ).negOnePow : ℤ) : ℝ)) = (-1 : ℝ) ^ i := by
  induction i with
  | zero => simp
  | succ i ih =>
    have hsucc : (((i + 1 : ℕ) : ℤ)).negOnePow = -(i : ℤ).negOnePow := by
      simpa [Nat.cast_add, Nat.cast_one] using Int.negOnePow_succ (i : ℤ)
    rw [hsucc, Units.val_neg, Int.cast_neg, ih, pow_succ]
    ring

/-- Alternating binomial coefficient identity
`(-1)^i * Ring.choose α i = Ring.multichoose (-α) i`. -/
theorem neg_one_pow_mul_choose_eq_multichoose (α : ℝ) (i : ℕ) :
    (-1 : ℝ) ^ i * Ring.choose α i = Ring.multichoose (-α) i := by
  have h := Ring.choose_neg' (-α) i
  rw [neg_neg] at h
  rw [h, Units.smul_def, zsmul_eq_mul, cast_negOnePow_nat, ← mul_assoc, ← mul_pow]
  simp

/-- Rising-factorial representation of `grunwaldNabla`: away from poles of `Γ(-α)`,
`{}_a^{\mathrm{G}}\nabla_k^α x(k)` agrees with the `raySum` kernel representation on
`discreteRay (a + 1)`. -/
theorem grunwaldNabla_eq_raySum_risingPow {a α k : ℝ} (hα : Real.Gamma (-α) ≠ 0)
    (hk : k ∈ discreteRay (a + 1)) (x : ℝ → ℝ) :
    grunwaldNabla a α x k =
      raySum (a + 1) k
        (fun j ↦ Real.risingPow (k - j + 1) (-α - 1) / Real.Gamma (-α) * x j) := by
  rcases (mem_discreteRay_iff (a + 1) k).mp hk with ⟨m, rfl⟩
  rw [grunwaldNabla_add_one_add_natCast, raySum_add_natCast, ← Finset.sum_flip]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj' : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [neg_one_pow_mul_choose_eq_multichoose,
    ← Real.risingPow_natCast_sub_one_div_Gamma hα (m - j)]
  have harg1 : a + 1 + (m : ℝ) - (a + 1 + (j : ℝ)) + 1 = ((m - j : ℕ) : ℝ) + 1 := by
    rw [Nat.cast_sub hj']
    ring
  have harg2 : a + 1 + (m : ℝ) - ((m - j : ℕ) : ℝ) = a + 1 + (j : ℝ) := by
    rw [Nat.cast_sub hj']
    ring
  rw [harg1, harg2]

/-- Bridge from `grunwaldNabla` of order `-α` to `DiscreteFractional.nablaFracSum` across the
entire grid `discreteGrid a` whenever `Γ(α) ≠ 0` (in particular for all `0 < α`). -/
theorem grunwaldNabla_neg_eq_nablaFracSum {a α k : ℝ} (hα : Real.Gamma α ≠ 0)
    (hk : k ∈ discreteGrid a) (x : ℝ → ℝ) :
    grunwaldNabla a (-α) x k = nablaFracSum a α x k := by
  rcases mem_discreteRay_succ_or_le_of_mem_discreteGrid hk with hk' | hle
  · have hα' : Real.Gamma (- -α) ≠ 0 := by simpa using hα
    rw [grunwaldNabla_eq_raySum_risingPow hα' hk', nablaFracSum_def, ← raySum_const_mul]
    refine raySum_congr fun j _ _ ↦ ?_
    have harg : k - (j - 1) = k - j + 1 := by ring
    have hexp : - -α - 1 = α - 1 := by ring
    rw [harg, hexp, neg_neg]
    ring
  · rw [grunwaldNabla_of_le hle, nablaFracSum_of_le a α x hle]

/-- On `α ∈ (n - 1, n)` with `1 ≤ n`, `DiscreteFractional.nablaRLDiff` agrees on `discreteGrid a`
with `(backwardDiff 1)^[n] (grunwaldNabla a (α - n) x)`. -/
theorem nablaRLDiff_eq_iter_backwardDiff_grunwaldNabla {a α k : ℝ} {n : ℕ} (hn : 1 ≤ n)
    (hα : α ∈ Set.Ioo ((n : ℝ) - 1) (n : ℝ)) (hk : k ∈ discreteGrid a) (x : ℝ → ℝ) :
    nablaRLDiff a α x k = (backwardDiff (1 : ℝ))^[n] (grunwaldNabla a (α - (n : ℝ)) x) k := by
  rw [nablaRLDiff_def]
  dsimp only
  rw [natFloor_add_one_of_mem_Ioo hn hα, backwardDiff_iter_eq_sum_range_ring,
    backwardDiff_iter_eq_sum_range_ring]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hpos : 0 < (n : ℝ) - α := by linarith [hα.2]
  have hgam : Real.Gamma ((n : ℝ) - α) ≠ 0 := (Real.Gamma_pos_of_pos hpos).ne'
  have hmem : k - (i : ℝ) * 1 ∈ discreteGrid a := by
    simpa using sub_natCast_mem_discreteGrid hk i
  have hsub : α - (n : ℝ) = -((n : ℝ) - α) := by ring
  rw [hsub, grunwaldNabla_neg_eq_nablaFracSum hgam hmem]

/-- On `α ∈ (n - 1, n)` with `1 ≤ n`, `DiscreteFractional.nablaCaputoDiff` agrees on
`discreteGrid a` with `grunwaldNabla a (α - n) ((backwardDiff 1)^[n] x)`. -/
theorem nablaCaputoDiff_eq_grunwaldNabla_iter_backwardDiff {a α k : ℝ} {n : ℕ} (hn : 1 ≤ n)
    (hα : α ∈ Set.Ioo ((n : ℝ) - 1) (n : ℝ)) (hk : k ∈ discreteGrid a) (x : ℝ → ℝ) :
    nablaCaputoDiff a α x k =
      grunwaldNabla a (α - (n : ℝ)) ((backwardDiff (1 : ℝ))^[n] x) k := by
  rw [nablaCaputoDiff_def]
  dsimp only
  rw [natFloor_add_one_of_mem_Ioo hn hα]
  have hpos : 0 < (n : ℝ) - α := by linarith [hα.2]
  have hgam : Real.Gamma ((n : ℝ) - α) ≠ 0 := (Real.Gamma_pos_of_pos hpos).ne'
  have hsub : α - (n : ℝ) = -((n : ℝ) - α) := by ring
  rw [hsub, grunwaldNabla_neg_eq_nablaFracSum hgam hk]

/-! ### Tempered nabla operators, exponential weights, and scale invariance -/

/-- The `n`-th `w`-tempered nabla difference `\nabla^{n, w(k)} x(k) := w(k)^{-1} \nabla^n [w x](k)`.
-/
noncomputable def temperedNablaDiff (n : ℕ) (w x : ℝ → ℝ) (k : ℝ) : ℝ :=
  (w k)⁻¹ * (backwardDiff (1 : ℝ))^[n] (fun m ↦ w m * x m) k

/-- Defining equation for `temperedNablaDiff`. -/
theorem temperedNablaDiff_def (n : ℕ) (w x : ℝ → ℝ) (k : ℝ) :
    temperedNablaDiff n w x k =
      (w k)⁻¹ * (backwardDiff (1 : ℝ))^[n] (fun m ↦ w m * x m) k := by
  rfl

@[simp]
theorem temperedNablaDiff_zero {w : ℝ → ℝ} {k : ℝ} (hw : w k ≠ 0) (x : ℝ → ℝ) :
    temperedNablaDiff 0 w x k = x k := by
  simp [temperedNablaDiff_def, hw]

/-- The `α`-th `w`-tempered Grünwald--Letnikov nabla fractional difference/sum
`{}_a^{\mathrm{G}}\nabla_k^{α, w(k)} x(k) := w(k)^{-1} {}_a^{\mathrm{G}}\nabla_k^α [w x](k)`. -/
noncomputable def temperedGrunwaldNabla (a α : ℝ) (w x : ℝ → ℝ) (k : ℝ) : ℝ :=
  (w k)⁻¹ * grunwaldNabla a α (fun m ↦ w m * x m) k

/-- Defining equation for `temperedGrunwaldNabla`. -/
theorem temperedGrunwaldNabla_def (a α : ℝ) (w x : ℝ → ℝ) (k : ℝ) :
    temperedGrunwaldNabla a α w x k =
      (w k)⁻¹ * grunwaldNabla a α (fun m ↦ w m * x m) k := by
  rfl

/-- The `α`-th `w`-tempered Riemann--Liouville nabla fractional difference
`{}_a^{\mathrm{R}}\nabla_k^{α, w(k)} x(k) := w(k)^{-1} {}_a^{\mathrm{R}}\nabla_k^α [w x](k)`. -/
noncomputable def temperedRLNabla (a α : ℝ) (w x : ℝ → ℝ) (k : ℝ) : ℝ :=
  (w k)⁻¹ * nablaRLDiff a α (fun m ↦ w m * x m) k

/-- Defining equation for `temperedRLNabla`. -/
theorem temperedRLNabla_def (a α : ℝ) (w x : ℝ → ℝ) (k : ℝ) :
    temperedRLNabla a α w x k =
      (w k)⁻¹ * nablaRLDiff a α (fun m ↦ w m * x m) k := by
  rfl

/-- The `α`-th `w`-tempered Caputo nabla fractional difference
`{}_a^{\mathrm{C}}\nabla_k^{α, w(k)} x(k) := w(k)^{-1} {}_a^{\mathrm{C}}\nabla_k^α [w x](k)`. -/
noncomputable def temperedCaputoNabla (a α : ℝ) (w x : ℝ → ℝ) (k : ℝ) : ℝ :=
  (w k)⁻¹ * nablaCaputoDiff a α (fun m ↦ w m * x m) k

/-- Defining equation for `temperedCaputoNabla`. -/
theorem temperedCaputoNabla_def (a α : ℝ) (w x : ℝ → ℝ) (k : ℝ) :
    temperedCaputoNabla a α w x k =
      (w k)⁻¹ * nablaCaputoDiff a α (fun m ↦ w m * x m) k := by
  rfl

/-- Composition representation of the `w`-tempered Riemann--Liouville fractional difference on
`α ∈ (n - 1, n)` (`1 ≤ n`):
`{}_a^{\mathrm{R}}\nabla_k^{α, w} x = \nabla^{n, w} {}_a^{\mathrm{G}}\nabla_k^{α-n, w} x`. -/
theorem temperedRLNabla_eq_temperedNablaDiff_temperedGrunwaldNabla {a α k : ℝ} {n : ℕ}
    (hn : 1 ≤ n) (hα : α ∈ Set.Ioo ((n : ℝ) - 1) (n : ℝ)) {w : ℝ → ℝ}
    (hw : ∀ m ∈ discreteRay (a + 1), w m ≠ 0) (hk : k ∈ discreteRay (a + 1)) (x : ℝ → ℝ) :
    temperedRLNabla a α w x k =
      temperedNablaDiff n w (temperedGrunwaldNabla a (α - (n : ℝ)) w x) k := by
  have hk_grid : k ∈ discreteGrid a := discreteRay_succ_subset_discreteGrid a hk
  rw [temperedRLNabla_def, temperedNablaDiff_def,
    nablaRLDiff_eq_iter_backwardDiff_grunwaldNabla hn hα hk_grid,
    backwardDiff_iter_eq_sum_range_ring, backwardDiff_iter_eq_sum_range_ring]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hmem : k - (i : ℝ) * 1 ∈ discreteGrid a := by
    simpa using sub_natCast_mem_discreteGrid hk_grid i
  rcases mem_discreteRay_succ_or_le_of_mem_discreteGrid hmem with hm | hle
  · rw [temperedGrunwaldNabla_def, mul_inv_cancel_left₀ (hw _ hm)]
  · rw [temperedGrunwaldNabla_def, grunwaldNabla_of_le hle]
    ring

/-- Composition representation of the `w`-tempered Caputo fractional difference on `α ∈ (n - 1, n)`
(`1 ≤ n`):
`{}_a^{\mathrm{C}}\nabla_k^{α, w} x = {}_a^{\mathrm{G}}\nabla_k^{α-n, w} \nabla^{n, w} x`. -/
theorem temperedCaputoNabla_eq_temperedGrunwaldNabla_temperedNablaDiff {a α k : ℝ} {n : ℕ}
    (hn : 1 ≤ n) (hα : α ∈ Set.Ioo ((n : ℝ) - 1) (n : ℝ)) {w : ℝ → ℝ}
    (hw : ∀ m ∈ discreteRay (a + 1), w m ≠ 0) (hk : k ∈ discreteRay (a + 1)) (x : ℝ → ℝ) :
    temperedCaputoNabla a α w x k =
      temperedGrunwaldNabla a (α - (n : ℝ)) w (temperedNablaDiff n w x) k := by
  have hk_grid : k ∈ discreteGrid a := discreteRay_succ_subset_discreteGrid a hk
  rw [temperedCaputoNabla_def, temperedGrunwaldNabla_def,
    nablaCaputoDiff_eq_grunwaldNabla_iter_backwardDiff hn hα hk_grid]
  congr 1
  refine grunwaldNabla_congr hk_grid fun j hj _ ↦ ?_
  rw [temperedNablaDiff_def, mul_inv_cancel_left₀ (hw j hj)]

/-- The discrete exponential tempering weight `w(k) = (1 - λ)^{k - a}` for `λ ≠ 1`. -/
noncomputable def expWeight (a lam : ℝ) (k : ℝ) : ℝ :=
  (1 - lam) ^ (k - a)

/-- Defining equation for `expWeight`. -/
theorem expWeight_def (a lam k : ℝ) :
    expWeight a lam k = (1 - lam) ^ (k - a) := by
  rfl

@[simp]
theorem expWeight_self (a lam : ℝ) : expWeight a lam a = 1 := by
  simp [expWeight_def]

theorem expWeight_add_intCast (a lam : ℝ) (m : ℤ) :
    expWeight a lam (a + (m : ℝ)) = (1 - lam) ^ m := by
  have h : a + (m : ℝ) - a = (m : ℝ) := by ring
  rw [expWeight_def, h, Real.rpow_intCast]

theorem expWeight_ne_zero_of_mem_discreteGrid {a lam k : ℝ} (hlam : lam ≠ 1)
    (hk : k ∈ discreteGrid a) : expWeight a lam k ≠ 0 := by
  rcases hk with ⟨m, rfl⟩
  rw [expWeight_add_intCast]
  exact zpow_ne_zero m (sub_ne_zero.mpr hlam.symm)

/-- Exponentially tempered `n`-th nabla difference `\nabla^{n, λ} x(k)`. -/
noncomputable def expNablaDiff (a : ℝ) (n : ℕ) (lam : ℝ) (x : ℝ → ℝ) (k : ℝ) : ℝ :=
  temperedNablaDiff n (expWeight a lam) x k

/-- Exponentially tempered Grünwald--Letnikov fractional operator
`{}_a^{\mathrm{G}}\nabla_k^{α, λ} x(k)`. -/
noncomputable def expGrunwaldNabla (a α lam : ℝ) (x : ℝ → ℝ) (k : ℝ) : ℝ :=
  temperedGrunwaldNabla a α (expWeight a lam) x k

/-- Exponentially tempered Riemann--Liouville fractional difference
`{}_a^{\mathrm{R}}\nabla_k^{α, λ} x(k)`. -/
noncomputable def expRLNabla (a α lam : ℝ) (x : ℝ → ℝ) (k : ℝ) : ℝ :=
  temperedRLNabla a α (expWeight a lam) x k

/-- Exponentially tempered Caputo fractional difference `{}_a^{\mathrm{C}}\nabla_k^{α, λ} x(k)`. -/
noncomputable def expCaputoNabla (a α lam : ℝ) (x : ℝ → ℝ) (k : ℝ) : ℝ :=
  temperedCaputoNabla a α (expWeight a lam) x k

theorem expNablaDiff_def (a : ℝ) (n : ℕ) (lam : ℝ) (x : ℝ → ℝ) (k : ℝ) :
    expNablaDiff a n lam x k = temperedNablaDiff n (expWeight a lam) x k := by rfl

theorem expGrunwaldNabla_def (a α lam : ℝ) (x : ℝ → ℝ) (k : ℝ) :
    expGrunwaldNabla a α lam x k = temperedGrunwaldNabla a α (expWeight a lam) x k := by rfl

theorem expRLNabla_def (a α lam : ℝ) (x : ℝ → ℝ) (k : ℝ) :
    expRLNabla a α lam x k = temperedRLNabla a α (expWeight a lam) x k := by rfl

theorem expCaputoNabla_def (a α lam : ℝ) (x : ℝ → ℝ) (k : ℝ) :
    expCaputoNabla a α lam x k = temperedCaputoNabla a α (expWeight a lam) x k := by rfl

/-- Scale invariance of `temperedNablaDiff` under multiplication of the weight `w` by a nonzero
scalar `lam`. -/
theorem temperedNablaDiff_const_mul (n : ℕ) {lam : ℝ} (hlam : lam ≠ 0) (w x : ℝ → ℝ) (k : ℝ) :
    temperedNablaDiff n w x k = temperedNablaDiff n (fun m ↦ lam * w m) x k := by
  rw [temperedNablaDiff_def, temperedNablaDiff_def]
  have hfun : (fun m ↦ lam * w m * x m) = lam • fun m ↦ w m * x m := by
    ext m; simp [mul_assoc]
  rw [hfun, backwardDiff_iter_smul, Pi.smul_apply, smul_eq_mul, mul_inv]
  calc
    (w k)⁻¹ * (backwardDiff 1)^[n] (fun m ↦ w m * x m) k =
        lam⁻¹ * lam * ((w k)⁻¹ * (backwardDiff 1)^[n] (fun m ↦ w m * x m) k) := by
          rw [inv_mul_cancel₀ hlam, one_mul]
    _ = lam⁻¹ * (w k)⁻¹ * (lam * (backwardDiff 1)^[n] (fun m ↦ w m * x m) k) := by ring

/-- Scale invariance of `temperedGrunwaldNabla` under multiplication of the weight `w` by a
nonzero scalar `lam`. -/
theorem temperedGrunwaldNabla_const_mul (a α : ℝ) {lam : ℝ} (hlam : lam ≠ 0)
    (w x : ℝ → ℝ) (k : ℝ) :
    temperedGrunwaldNabla a α w x k = temperedGrunwaldNabla a α (fun m ↦ lam * w m) x k := by
  rw [temperedGrunwaldNabla_def, temperedGrunwaldNabla_def]
  have hfun : (fun m ↦ lam * w m * x m) = fun m ↦ lam * (w m * x m) := by
    ext m; ring
  rw [hfun, grunwaldNabla_const_mul, mul_inv]
  calc
    (w k)⁻¹ * grunwaldNabla a α (fun m ↦ w m * x m) k =
        lam⁻¹ * lam * ((w k)⁻¹ * grunwaldNabla a α (fun m ↦ w m * x m) k) := by
          rw [inv_mul_cancel₀ hlam, one_mul]
    _ = lam⁻¹ * (w k)⁻¹ * (lam * grunwaldNabla a α (fun m ↦ w m * x m) k) := by ring

/-- Scale invariance of negative-order `temperedGrunwaldNabla` under multiplication of the weight
`w` by a nonzero scalar `lam`. -/
theorem temperedGrunwaldNabla_neg_const_mul (a α : ℝ) {lam : ℝ} (hlam : lam ≠ 0)
    (w x : ℝ → ℝ) (k : ℝ) :
    temperedGrunwaldNabla a (-α) w x k =
      temperedGrunwaldNabla a (-α) (fun m ↦ lam * w m) x k :=
  temperedGrunwaldNabla_const_mul a (-α) hlam w x k

/-- Scale invariance of `temperedRLNabla` under multiplication of the weight `w` by a nonzero
scalar `lam`. -/
theorem temperedRLNabla_const_mul (a α : ℝ) {lam : ℝ} (hlam : lam ≠ 0)
    (w x : ℝ → ℝ) (k : ℝ) :
    temperedRLNabla a α w x k = temperedRLNabla a α (fun m ↦ lam * w m) x k := by
  rw [temperedRLNabla_def, temperedRLNabla_def]
  have hfun : (fun m ↦ lam * w m * x m) = fun m ↦ lam * (w m * x m) := by
    ext m; ring
  rw [hfun, nablaRLDiff_smul, mul_inv]
  calc
    (w k)⁻¹ * nablaRLDiff a α (fun m ↦ w m * x m) k =
        lam⁻¹ * lam * ((w k)⁻¹ * nablaRLDiff a α (fun m ↦ w m * x m) k) := by
          rw [inv_mul_cancel₀ hlam, one_mul]
    _ = lam⁻¹ * (w k)⁻¹ * (lam * nablaRLDiff a α (fun m ↦ w m * x m) k) := by ring

/-- Scale invariance of `temperedCaputoNabla` under multiplication of the weight `w` by a nonzero
scalar `lam`. -/
theorem temperedCaputoNabla_const_mul (a α : ℝ) {lam : ℝ} (hlam : lam ≠ 0)
    (w x : ℝ → ℝ) (k : ℝ) :
    temperedCaputoNabla a α w x k = temperedCaputoNabla a α (fun m ↦ lam * w m) x k := by
  rw [temperedCaputoNabla_def, temperedCaputoNabla_def]
  have hfun : (fun m ↦ lam * w m * x m) = fun m ↦ lam * (w m * x m) := by
    ext m; ring
  rw [hfun, nablaCaputoDiff_smul, mul_inv]
  calc
    (w k)⁻¹ * nablaCaputoDiff a α (fun m ↦ w m * x m) k =
        lam⁻¹ * lam * ((w k)⁻¹ * nablaCaputoDiff a α (fun m ↦ w m * x m) k) := by
          rw [inv_mul_cancel₀ hlam, one_mul]
    _ = lam⁻¹ * (w k)⁻¹ * (lam * nablaCaputoDiff a α (fun m ↦ w m * x m) k) := by ring

/-- Combined scale invariance across all five `w`-tempered nabla operators under multiplication of
the weight `w` by a nonzero scalar `lam`. -/
theorem tempered_scale_invariance (a α : ℝ) (n : ℕ) {lam : ℝ} (hlam : lam ≠ 0)
    (w x : ℝ → ℝ) (k : ℝ) :
    temperedNablaDiff n w x k = temperedNablaDiff n (fun m ↦ lam * w m) x k ∧
      temperedGrunwaldNabla a α w x k =
        temperedGrunwaldNabla a α (fun m ↦ lam * w m) x k ∧
      temperedGrunwaldNabla a (-α) w x k =
        temperedGrunwaldNabla a (-α) (fun m ↦ lam * w m) x k ∧
      temperedRLNabla a α w x k = temperedRLNabla a α (fun m ↦ lam * w m) x k ∧
      temperedCaputoNabla a α w x k =
        temperedCaputoNabla a α (fun m ↦ lam * w m) x k :=
  ⟨temperedNablaDiff_const_mul n hlam w x k,
    temperedGrunwaldNabla_const_mul a α hlam w x k,
    temperedGrunwaldNabla_neg_const_mul a α hlam w x k,
    temperedRLNabla_const_mul a α hlam w x k,
    temperedCaputoNabla_const_mul a α hlam w x k⟩

/-! ### Nabla Taylor series, nabla Laplace transform, and convolution -/

/-- `HasNablaTaylorSeriesAt a x`: for every `k ∈ discreteRay a`, the initial-instant nabla Taylor
series `\sum_{i=0}^{+\infty} \frac{(k - a)^{\overline{i}}}{i!} [\nabla^i x]_{k=a}` converges to
`x k`. -/
def HasNablaTaylorSeriesAt (a : ℝ) (x : ℝ → ℝ) : Prop :=
  ∀ k ∈ discreteRay a,
    HasSum
      (fun i : ℕ ↦
        (ascPochhammer ℝ i).eval (k - a) / (i.factorial : ℝ) *
          (backwardDiff (1 : ℝ))^[i] x a)
      (x k)

/-- Defining equivalence for `HasNablaTaylorSeriesAt`. -/
@[simp]
theorem hasNablaTaylorSeriesAt_iff (a : ℝ) (x : ℝ → ℝ) :
    HasNablaTaylorSeriesAt a x ↔
      ∀ k ∈ discreteRay a,
        HasSum
          (fun i : ℕ ↦
            (ascPochhammer ℝ i).eval (k - a) / (i.factorial : ℝ) *
              (backwardDiff (1 : ℝ))^[i] x a)
          (x k) := by
  rfl

/-- `HasFutureNablaTaylorSeriesOn a b x`: for every `k ∈ discreteInterval (a + 1) b`, the nabla
Taylor series expanded at the future instant `b`,
`\sum_{i=0}^{+\infty} \frac{(k - b)^{\overline{i}}}{i!} [\nabla^i x]_{k=b}`, converges to `x k`. -/
def HasFutureNablaTaylorSeriesOn (a b : ℝ) (x : ℝ → ℝ) : Prop :=
  ∀ k ∈ discreteInterval (a + 1) b,
    HasSum
      (fun i : ℕ ↦
        (ascPochhammer ℝ i).eval (k - b) / (i.factorial : ℝ) *
          (backwardDiff (1 : ℝ))^[i] x b)
      (x k)

/-- Defining equivalence for `HasFutureNablaTaylorSeriesOn`. -/
@[simp]
theorem hasFutureNablaTaylorSeriesOn_iff (a b : ℝ) (x : ℝ → ℝ) :
    HasFutureNablaTaylorSeriesOn a b x ↔
      ∀ k ∈ discreteInterval (a + 1) b,
        HasSum
          (fun i : ℕ ↦
            (ascPochhammer ℝ i).eval (k - b) / (i.factorial : ℝ) *
              (backwardDiff (1 : ℝ))^[i] x b)
          (x k) := by
  rfl

/-- Convergence predicate for the nabla Laplace transform series of `x` at `s ∈ ℂ` with basepoint
`a`. -/
def nablaLaplaceSummable (a : ℝ) (x : ℝ → ℝ) (s : ℂ) : Prop :=
  Summable fun j : ℕ ↦ (1 - s) ^ j * ((x (a + ((j + 1 : ℕ) : ℝ)) : ℝ) : ℂ)

@[simp]
theorem nablaLaplaceSummable_iff (a : ℝ) (x : ℝ → ℝ) (s : ℂ) :
    nablaLaplaceSummable a x s ↔
      Summable fun j : ℕ ↦ (1 - s) ^ j * ((x (a + ((j + 1 : ℕ) : ℝ)) : ℝ) : ℂ) := by
  rfl

/-- The nabla Laplace transform
`\mathscr{N}_a\{x\}(s) := \sum_{j=1}^{+\infty} (1 - s)^{j-1} x(j + a)`. -/
noncomputable def nablaLaplace (a : ℝ) (x : ℝ → ℝ) (s : ℂ) : ℂ :=
  ∑' j : ℕ, (1 - s) ^ j * ((x (a + ((j + 1 : ℕ) : ℝ)) : ℝ) : ℂ)

/-- Defining equation for `nablaLaplace`. -/
theorem nablaLaplace_def (a : ℝ) (x : ℝ → ℝ) (s : ℂ) :
    nablaLaplace a x s =
      ∑' j : ℕ, (1 - s) ^ j * ((x (a + ((j + 1 : ℕ) : ℝ)) : ℝ) : ℂ) := by
  rfl

/-- Real coefficient extraction inverse `\mathscr{N}_a^{-1}\{F\}(k)` for a nabla Laplace
transform `F : ℂ → ℂ` analytic at `s = 1`, extracting the `j = k - a - 1` Taylor coefficient of
`w ↦ F (1 - w)` at `w = 0`. -/
noncomputable def invNablaLaplace (F : ℂ → ℂ) (a k : ℝ) : ℝ :=
  if a + 1 ≤ k then
    (iteratedDeriv (Nat.floor (k - (a + 1))) (fun w : ℂ ↦ F (1 - w)) 0 /
      ((Nat.floor (k - (a + 1))).factorial : ℂ)).re
  else 0

/-- Defining equation for `invNablaLaplace`. -/
theorem invNablaLaplace_def (F : ℂ → ℂ) (a k : ℝ) :
    invNablaLaplace F a k =
      if a + 1 ≤ k then
        (iteratedDeriv (Nat.floor (k - (a + 1))) (fun w : ℂ ↦ F (1 - w)) 0 /
          ((Nat.floor (k - (a + 1))).factorial : ℂ)).re
      else 0 := by
  rfl

/-- The discrete nabla Mittag-Leffler kernel
`\mathcal{F}_{α, β}(μ, k, a) := \mathscr{N}_a^{-1}\{s^{α - β} / (s^α - μ)\}(k)`. -/
noncomputable def nablaLaplaceKernel (α β μ k a : ℝ) : ℝ :=
  invNablaLaplace (fun s : ℂ ↦ s ^ ((α - β : ℝ) : ℂ) / (s ^ (α : ℂ) - (μ : ℂ))) a k

/-- Defining equation for `nablaLaplaceKernel`. -/
theorem nablaLaplaceKernel_def (α β μ k a : ℝ) :
    nablaLaplaceKernel α β μ k a =
      invNablaLaplace (fun s : ℂ ↦ s ^ ((α - β : ℝ) : ℂ) / (s ^ (α : ℂ) - (μ : ℂ))) a k := by
  rfl

/-- Discrete nabla convolution `(f * g)(k) := \sum_{j = a + 1}^k f(k + a + 1 - j) g(j)` on
`discreteRay (a + 1)`, expressed directly via `DiscreteFractional.rayConv (a + 1)`. -/
noncomputable abbrev nablaConv (a : ℝ) (f g : ℝ → ℝ) (k : ℝ) : ℝ :=
  rayConv (a + 1) f g k

/-- Defining equation for `nablaConv`. -/
theorem nablaConv_def (a : ℝ) (f g : ℝ → ℝ) (k : ℝ) :
    nablaConv a f g k = raySum (a + 1) k (fun j ↦ f (k + a + 1 - j) * g j) := by
  rw [nablaConv, rayConv_def]
  exact raySum_congr fun j _ _ ↦ by congr 2; ring

end Papers.arxiv_2302_04674
