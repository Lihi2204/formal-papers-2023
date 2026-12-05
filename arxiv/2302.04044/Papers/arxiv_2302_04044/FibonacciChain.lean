module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniele Corradetti, David Chester,
   Raymond Aschheim, and Klee Irwin, "Three Fibonacci-Chain Aperiodic Algebras", arXiv:2302.04044
   (DOI: 10.2989/16073606.2023.2178984), https://arxiv.org/abs/2302.04044. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no endorsement by
   the original authors is implied. See README.md.
-/

public import Mathlib.NumberTheory.Zsqrtd.Basic
public import Papers.arxiv_2302_04044.Defs

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# The Fibonacci-Chain Quasicrystal and Quasiaddition

Formalization of Section 2 of Daniele Corradetti, David Chester, Raymond Aschheim, and Klee
Irwin, *Three Fibonacci-Chain Aperiodic Algebras* (`arXiv:2302.04044`,
`Final-3.2-Aperiodic-Algebras.tex`, lines 192–359).

## Main declarations

- **Section 2.1 (Substitution chain)**: `fibSubst_A`, `fibSubst_B`, `fibChain_zero`,
  `fibChain_succ`, `fibChain_one`–`fibChain_four`, `fibChain_add_two`, `countA_def`, `countB_def`,
  `countA_fibChain`, `countB_fibChain_zero`, `countB_fibChain_succ`, `countB_fibChain_succ_pos`,
  `length_fibChain`, `tendsto_countA_div_countB_fibChain`.
- **Section 2.2 (Dirichlet ring, model sets, and parametrization)**: 1-to-1 theorem recalls
  from `GoldenRatioExpansion` (`dirichletTau_sq`, `dirichletInt_eq_add_mul_dirichletTau`,
  `dirichletToReal_apply`, `dirichletToReal_dirichletTau`, `dirichletToReal_injective`,
  `dirichletStar_re`, `dirichletStar_im`, `dirichletStar_involutive`, `dirichletStar_dirichletTau`,
  `dirichletToReal_dirichletStar_eq`, `dirichletToReal_dirichletStar_eq_sub_div`,
  `dirichletStar_injective`, `dirichletToReal_star_injective`, `exists_mem_dirichletStar_Ioo`,
  `exists_mem_dirichletStar_Icc`, `int_div_goldenRatio_ne_int`,
  `int_div_goldenRatio_add_half_ne_int`, `dirichletToReal_dirichletStar_ne_half`,
  `mem_fibModelSet_iff`, `mem_fibModelSet_Ioc_iff_strip`, `fibChi_of_mem`, `fibChi_of_notMem`,
  `fibChi_eq_one_iff`, `fibChi_eq_zero_iff`, `fibChi_dirichletStar_eq_one_iff`, `fibExplicit_re`,
  `fibExplicit_im`, `fibExplicit_star_mem_Ioc`, `fibModelSet_Ioc_eq_range_fibExplicit`,
  `fibModelSet_Ioc_zero_one_eq_range_fibExplicit`, `fibExplicit_injective`,
  `fibExplicitEquiv_apply`, `fibExplicitEquiv_symm_apply`, `fibExplicit_half_zero_neg`,
  `neg_mem_fibModelSet_Ioc_neg_half_half`, `fibExplicit_star_add_sub_mem_int`,
  `fibExplicit_star_add_eq_of_mem_Ioc`, `fibExplicit_re_mono`, `add_fibExplicit_re_strictMono`,
  `two_mul_add_fibExplicit_re_strictMono`), tile-length dichotomy
  `fibExplicit_succ_sub_goldenRatio`, and sample values `fibExplicit_one_zero_table1`,
  `fibExplicit_half_zero_table1`, `fibExplicit_zero_zero_table1`.
- **Section 2.3 (Quasiaddition)**: 1-to-1 theorem recalls from `GoldenRatioExpansion`,
  quasiaddition table `dirichletQuasiAdd_table2`, and Section 2 source discrepancy counterexamples
  and repairs (`dirichletQuasiAdd_table2_erratum1{,_ne}`, `dirichletQuasiAdd_table2_erratum2{,_ne}`,
  `not_mem_zsqrtd5_realQuasiAdd_one_zero`, `one_add_dirichletTau_mem_fibModelSet_and_notMem_Ioc`,
  `dirichletToReal_dirichletStar_quasiAdd_ne_unstarred`).

## Source correspondence

Corresponds to `Final-3.2-Aperiodic-Algebras.tex`, Section 2
(lines 192–359): Section 2.1 (`\eqref{eq: sequenza Fib AB}`), Section 2.2
(`\eqref{eq:starmap}`, `\eqref{eq:Model set definition}`, `\eqref{eq:Explicit Fab}`,
`\ref{tab:Elements-of-the}`), and Section 2.3 (Eqs. `(2.6)`–`(2.11)`, `\eqref{eq:convexF}`,
`\ref{tab:Quasiaddition-of-}`).
-/

namespace Papers.arxiv_2302_04044

public section

open PaperLib

section SubstitutionChain

/-- Substitution rule `A ↦ AB` on `fibA`. -/
@[simp, grind =]
theorem fibSubst_A : fibSubst fibA = [fibA, fibB] :=
  rfl

/-- Substitution rule `B ↦ A` on `fibB`. -/
@[simp, grind =]
theorem fibSubst_B : fibSubst fibB = [fibA] :=
  rfl

/-- Zeroth finite Fibonacci chain $S_0 = [B]$. -/
@[simp, grind =]
theorem fibChain_zero : fibChain 0 = [fibB] :=
  rfl

/-- One-step substitution recurrence $S_{k+1} = \mathrm{flatMap}(\mathrm{fibSubst}, S_k)$. -/
theorem fibChain_succ (k : ℕ) : fibChain (k + 1) = (fibChain k).flatMap fibSubst :=
  rfl

/-- First finite Fibonacci chain $S_1 = [A]$. -/
theorem fibChain_one : fibChain 1 = [fibA] :=
  rfl

/-- Second finite Fibonacci chain $S_2 = [A, B]$. -/
theorem fibChain_two : fibChain 2 = [fibA, fibB] :=
  rfl

/-- Third finite Fibonacci chain $S_3 = [A, B, A]$. -/
theorem fibChain_three : fibChain 3 = [fibA, fibB, fibA] :=
  rfl

/-- Fourth finite Fibonacci chain $S_4 = [A, B, A, A, B]$. -/
theorem fibChain_four : fibChain 4 = [fibA, fibB, fibA, fibA, fibB] :=
  rfl

private lemma fibChain_succ_map_toBool (k : ℕ) :
    (fibChain (k + 1)).map fibSymbolToBool = List.fibonacciWordIter k := by
  induction k with
  | zero => rfl
  | succ n ih =>
    rw [fibChain_succ (n + 1), List.map_flatMap, List.fibonacciWordIter_succ, ← ih,
      List.fibonacciSubst_def, List.flatMap_map]
    congr 1
    funext s
    cases s <;> rfl

private lemma fibSymbolToBool_injective : Function.Injective fibSymbolToBool :=
  fibSymbolEquivBool.injective

/-- Concatenation recurrence $S_{k+2} = S_{k+1} \mathbin{++} S_k$ for finite Fibonacci chains. -/
theorem fibChain_add_two (k : ℕ) : fibChain (k + 2) = fibChain (k + 1) ++ fibChain k := by
  cases k with
  | zero => rfl
  | succ n =>
    apply List.map_injective_iff.mpr fibSymbolToBool_injective
    rw [List.map_append, show n + 1 + 2 = (n + 2) + 1 by ring,
      show n + 1 + 1 = (n + 1) + 1 by ring, fibChain_succ_map_toBool (n + 2),
      fibChain_succ_map_toBool (n + 1), fibChain_succ_map_toBool n]
    exact List.fibonacciWordIter_add_two n

/-- Definitional unfolding of `countA`. -/
theorem countA_def (w : List FibSymbol) : countA w = w.count fibA :=
  rfl

/-- Definitional unfolding of `countB`. -/
theorem countB_def (w : List FibSymbol) : countB w = w.count fibB :=
  rfl

/-- Exact number of `A` symbols in `fibChain k`: `countA (fibChain k) = Nat.fib k`. -/
@[simp, grind =]
theorem countA_fibChain (k : ℕ) : countA (fibChain k) = Nat.fib k := by
  cases k with
  | zero => rfl
  | succ n =>
    rw [countA_def, ← List.count_map_of_injective _ fibSymbolToBool fibSymbolToBool_injective,
      fibChain_succ_map_toBool n]
    exact List.count_false_fibonacciWordIter n

/-- Number of `B` symbols in `fibChain 0` is `1`. -/
theorem countB_fibChain_zero : countB (fibChain 0) = 1 :=
  rfl

/-- Exact number of `B` symbols in `fibChain (k + 1)`: `countB (fibChain (k + 1)) = Nat.fib k`. -/
@[simp, grind =]
theorem countB_fibChain_succ (k : ℕ) : countB (fibChain (k + 1)) = Nat.fib k := by
  rw [countB_def, ← List.count_map_of_injective _ fibSymbolToBool fibSymbolToBool_injective,
    fibChain_succ_map_toBool k]
  exact List.count_true_fibonacciWordIter k

/-- For every `k ≥ 1`, `fibChain (k + 1)` contains at least one `B` symbol. -/
theorem countB_fibChain_succ_pos (k : ℕ) (hk : 1 ≤ k) : 0 < countB (fibChain (k + 1)) := by
  rw [countB_fibChain_succ]
  exact Nat.fib_pos.mpr hk

/-- Exact length of `fibChain k`: `(fibChain k).length = Nat.fib (k + 1)`. -/
@[simp, grind =]
theorem length_fibChain (k : ℕ) : (fibChain k).length = Nat.fib (k + 1) := by
  cases k with
  | zero => rfl
  | succ n =>
    rw [← List.length_map fibSymbolToBool, fibChain_succ_map_toBool n]
    exact List.length_fibonacciWordIter n

/-- The ratio of `A`-counts to `B`-counts in `fibChain k` converges to `Real.goldenRatio`. -/
theorem tendsto_countA_div_countB_fibChain :
    Filter.Tendsto (fun k ↦ (countA (fibChain k) : ℝ) / (countB (fibChain k) : ℝ))
      Filter.atTop (nhds Real.goldenRatio) := by
  rw [← Filter.tendsto_add_atTop_iff_nat 1]
  have hsub : Filter.Tendsto
      (fun n : ℕ ↦ (Nat.fib (n + 1) : ℝ) / (Nat.fib n : ℝ) - Real.goldenRatio)
      Filter.atTop (nhds 0) := by
    rw [tendsto_zero_iff_abs_tendsto_zero]
    have habs_lt : |Real.goldenConj| < 1 := abs_lt.mpr
      ⟨Real.neg_one_lt_goldenConj, Real.goldenConj_neg.trans zero_lt_one⟩
    refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _) ?_
      (tendsto_pow_atTop_nhds_zero_of_lt_one (abs_nonneg _) habs_lt)
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hfib_pos : 0 < Nat.fib n := Nat.fib_pos.mpr hn
    have hfib_ge_one : (1 : ℝ) ≤ (Nat.fib n : ℝ) := by exact_mod_cast hfib_pos
    dsimp only [Function.comp_apply]
    rw [div_sub' (by linarith : (Nat.fib n : ℝ) ≠ 0), mul_comm (Nat.fib n : ℝ) Real.goldenRatio,
      Real.fib_succ_sub_goldenRatio_mul_fib n, abs_div, abs_pow,
      abs_of_pos (a := (Nat.fib n : ℝ)) (Nat.cast_pos.mpr hfib_pos)]
    exact div_le_self (pow_nonneg (abs_nonneg _) n) hfib_ge_one
  have hlim : Filter.Tendsto (fun n : ℕ ↦ (Nat.fib (n + 1) : ℝ) / (Nat.fib n : ℝ))
      Filter.atTop (nhds Real.goldenRatio) := by simpa using hsub.add_const Real.goldenRatio
  refine hlim.congr fun n ↦ ?_
  simp [countA_fibChain, countB_fibChain_succ]

end SubstitutionChain

section ModelSetAndParametrization

/-- Quadratic defining relation `dirichletTau ^ 2 = dirichletTau + 1`. -/
theorem dirichletTau_sq : dirichletTau ^ 2 = dirichletTau + 1 :=
  GoldenRatioExpansion.dirichletTau_sq

/-- Integral basis decomposition `n = n.re + n.im * dirichletTau` in `DirichletInt`. -/
theorem dirichletInt_eq_add_mul_dirichletTau (n : DirichletInt) :
    n = (n.re : DirichletInt) + (n.im : DirichletInt) * dirichletTau :=
  GoldenRatioExpansion.dirichletInt_eq_add_mul_dirichletTau n

/-- Evaluation formula `dirichletToReal n = n.re + n.im * Real.goldenRatio`. -/
theorem dirichletToReal_apply (n : DirichletInt) :
    dirichletToReal n = (n.re : ℝ) + (n.im : ℝ) * Real.goldenRatio :=
  GoldenRatioExpansion.dirichletToReal_apply n

/-- The canonical real embedding sends `dirichletTau` to `Real.goldenRatio`. -/
theorem dirichletToReal_dirichletTau : dirichletToReal dirichletTau = Real.goldenRatio :=
  GoldenRatioExpansion.dirichletToReal_dirichletTau

/-- Injectivity of `dirichletToReal : DirichletInt →+* ℝ`. -/
theorem dirichletToReal_injective : Function.Injective dirichletToReal :=
  GoldenRatioExpansion.dirichletToReal_injective

/-- Real coordinate of `dirichletStar n` is `n.re + n.im`. -/
theorem dirichletStar_re (n : DirichletInt) : (dirichletStar n).re = n.re + n.im :=
  GoldenRatioExpansion.dirichletStar_re n

/-- Imaginary coordinate of `dirichletStar n` is `-n.im`. -/
theorem dirichletStar_im (n : DirichletInt) : (dirichletStar n).im = -n.im :=
  GoldenRatioExpansion.dirichletStar_im n

/-- Involution law `dirichletStar (dirichletStar n) = n`. -/
theorem dirichletStar_involutive (n : DirichletInt) : dirichletStar (dirichletStar n) = n :=
  GoldenRatioExpansion.dirichletStar_involutive n

/-- Action of `dirichletStar` on `dirichletTau`: `dirichletStar dirichletTau = 1 - dirichletTau`. -/
theorem dirichletStar_dirichletTau : dirichletStar dirichletTau = 1 - dirichletTau :=
  GoldenRatioExpansion.dirichletStar_dirichletTau

/-- Real star-map evaluation `dirichletToReal (dirichletStar n) = n.re + (1 - φ) * n.im`. -/
theorem dirichletToReal_dirichletStar_eq (n : DirichletInt) :
    dirichletToReal (dirichletStar n) = (n.re : ℝ) + (1 - Real.goldenRatio) * (n.im : ℝ) :=
  GoldenRatioExpansion.dirichletToReal_dirichletStar_eq n

/-- Slope form `dirichletToReal (dirichletStar n) = n.re - n.im / Real.goldenRatio`. -/
theorem dirichletToReal_dirichletStar_eq_sub_div (n : DirichletInt) :
    dirichletToReal (dirichletStar n) = (n.re : ℝ) - (n.im : ℝ) / Real.goldenRatio :=
  GoldenRatioExpansion.dirichletToReal_dirichletStar_eq_sub_div n

/-- Injectivity of `dirichletStar`. -/
theorem dirichletStar_injective : Function.Injective dirichletStar :=
  GoldenRatioExpansion.dirichletStar_injective

/-- Injectivity of the composed real star map `n ↦ dirichletToReal (dirichletStar n)`. -/
theorem dirichletToReal_star_injective :
    Function.Injective (fun n ↦ dirichletToReal (dirichletStar n)) :=
  GoldenRatioExpansion.dirichletToReal_star_injective

/-- Density of `dirichletStar` images in nonempty open intervals `(a, b)`. -/
theorem exists_mem_dirichletStar_Ioo {a b : ℝ} (hab : a < b) :
    ∃ n : DirichletInt, dirichletToReal (dirichletStar n) ∈ Set.Ioo a b :=
  GoldenRatioExpansion.exists_mem_dirichletStar_Ioo hab

/-- Density of `dirichletStar` images in nontrivial closed intervals `[a, b]`. -/
theorem exists_mem_dirichletStar_Icc {a b : ℝ} (hab : a < b) :
    ∃ n : DirichletInt, dirichletToReal (dirichletStar n) ∈ Set.Icc a b :=
  GoldenRatioExpansion.exists_mem_dirichletStar_Icc hab

/-- For nonzero `m : ℤ`, `(m : ℝ) / Real.goldenRatio` is never an integer. -/
theorem int_div_goldenRatio_ne_int {m : ℤ} (hm : m ≠ 0) (k : ℤ) :
    (m : ℝ) / Real.goldenRatio ≠ k :=
  GoldenRatioExpansion.int_div_goldenRatio_ne_int hm k

/-- For every `m : ℤ`, `(m : ℝ) / Real.goldenRatio + 1 / 2` is never an integer. -/
theorem int_div_goldenRatio_add_half_ne_int {m : ℤ} (k : ℤ) :
    (m : ℝ) / Real.goldenRatio + 1 / 2 ≠ k :=
  GoldenRatioExpansion.int_div_goldenRatio_add_half_ne_int k

/-- No star image `dirichletToReal (dirichletStar n)` equals `1 / 2`. -/
theorem dirichletToReal_dirichletStar_ne_half (n : DirichletInt) :
    dirichletToReal (dirichletStar n) ≠ 1 / 2 :=
  GoldenRatioExpansion.dirichletToReal_dirichletStar_ne_half n

/-- Membership characterization `n ∈ fibModelSet Ω ↔ dirichletToReal (dirichletStar n) ∈ Ω`. -/
theorem mem_fibModelSet_iff {Ω : Set ℝ} {n : DirichletInt} :
    n ∈ fibModelSet Ω ↔ dirichletToReal (dirichletStar n) ∈ Ω :=
  GoldenRatioExpansion.mem_fibModelSet_iff

/-- Geometric cut-and-project strip characterization for `fibModelSet (Set.Ioc c d)`. -/
theorem mem_fibModelSet_Ioc_iff_strip {c d : ℝ} {a b : ℤ} :
    (⟨a, b⟩ : DirichletInt) ∈ fibModelSet (Set.Ioc c d) ↔
      (b : ℝ) / Real.goldenRatio + c < (a : ℝ) ∧
        (a : ℝ) ≤ (b : ℝ) / Real.goldenRatio + d :=
  GoldenRatioExpansion.mem_fibModelSet_Ioc_iff_strip

/-- Indicator value `fibChi Ω x = 1` when `x ∈ Ω`. -/
theorem fibChi_of_mem {Ω : Set ℝ} {x : ℝ} (hx : x ∈ Ω) : fibChi Ω x = 1 :=
  GoldenRatioExpansion.fibChi_of_mem hx

/-- Indicator value `fibChi Ω x = 0` when `x ∉ Ω`. -/
theorem fibChi_of_notMem {Ω : Set ℝ} {x : ℝ} (hx : x ∉ Ω) : fibChi Ω x = 0 :=
  GoldenRatioExpansion.fibChi_of_notMem hx

/-- Equivalence `fibChi Ω x = 1 ↔ x ∈ Ω`. -/
theorem fibChi_eq_one_iff {Ω : Set ℝ} {x : ℝ} : fibChi Ω x = 1 ↔ x ∈ Ω :=
  GoldenRatioExpansion.fibChi_eq_one_iff

/-- Equivalence `fibChi Ω x = 0 ↔ x ∉ Ω`. -/
theorem fibChi_eq_zero_iff {Ω : Set ℝ} {x : ℝ} : fibChi Ω x = 0 ↔ x ∉ Ω :=
  GoldenRatioExpansion.fibChi_eq_zero_iff

/-- Indicator membership equivalence `fibChi Ω (dirichletToReal (dirichletStar n)) = 1 ↔ ...`. -/
theorem fibChi_dirichletStar_eq_one_iff {Ω : Set ℝ} {n : DirichletInt} :
    fibChi Ω (dirichletToReal (dirichletStar n)) = 1 ↔ n ∈ fibModelSet Ω :=
  GoldenRatioExpansion.fibChi_dirichletStar_eq_one_iff

/-- Real coordinate of `fibExplicit α β m` is `⌊m / Real.goldenRatio + α⌋ + β`. -/
theorem fibExplicit_re (α : ℝ) (β m : ℤ) :
    (fibExplicit α β m).re = ⌊(m : ℝ) / Real.goldenRatio + α⌋ + β :=
  GoldenRatioExpansion.fibExplicit_re α β m

/-- Imaginary coordinate of `fibExplicit α β m` is `m`. -/
theorem fibExplicit_im (α : ℝ) (β m : ℤ) : (fibExplicit α β m).im = m :=
  GoldenRatioExpansion.fibExplicit_im α β m

/-- Tile-length dichotomy: consecutive steps $\mathcal{F}_{\alpha,\beta}(m+1) -
\mathcal{F}_{\alpha,\beta}(m)$ have length $\tau$ or $\tau^2$. -/
theorem fibExplicit_succ_sub_goldenRatio (α : ℝ) (β m : ℤ) :
    dirichletToReal (fibExplicit α β (m + 1) - fibExplicit α β m) = Real.goldenRatio ∨
      dirichletToReal (fibExplicit α β (m + 1) - fibExplicit α β m) = Real.goldenRatio ^ 2 := by
  have hinv_pos : 0 < (1 : ℝ) / Real.goldenRatio :=
    div_pos zero_lt_one Real.goldenRatio_pos
  have hinv_lt : (1 : ℝ) / Real.goldenRatio < 1 :=
    (div_lt_one Real.goldenRatio_pos).mpr Real.one_lt_goldenRatio
  set x : ℝ := (m : ℝ) / Real.goldenRatio + α
  have hx1 : ((m + 1 : ℤ) : ℝ) / Real.goldenRatio + α = x + 1 / Real.goldenRatio := by
    push_cast; ring
  have hle : ⌊x⌋ ≤ ⌊x + 1 / Real.goldenRatio⌋ :=
    Int.floor_mono (le_add_of_nonneg_right hinv_pos.le)
  have hlt : ⌊x + 1 / Real.goldenRatio⌋ < ⌊x⌋ + 2 := by
    rw [Int.floor_lt]
    have := Int.lt_floor_add_one x
    push_cast
    linarith
  have hd : ⌊x + 1 / Real.goldenRatio⌋ - ⌊x⌋ = 0 ∨
      ⌊x + 1 / Real.goldenRatio⌋ - ⌊x⌋ = 1 := by omega
  have hval : dirichletToReal (fibExplicit α β (m + 1) - fibExplicit α β m) =
      ((⌊x + 1 / Real.goldenRatio⌋ - ⌊x⌋ : ℤ) : ℝ) + Real.goldenRatio := by
    rw [map_sub, dirichletToReal_apply, dirichletToReal_apply, fibExplicit_re, fibExplicit_re,
      fibExplicit_im, fibExplicit_im, hx1]
    push_cast
    ring
  rcases hd with h0 | h1
  · left; rw [hval, h0, Int.cast_zero, zero_add]
  · right; rw [hval, h1, Int.cast_one, Real.goldenRatio_sq]; ring

/-- Every explicit point `fibExplicit α β m` has star image in `(-1 + α + β, α + β]`. -/
theorem fibExplicit_star_mem_Ioc (α : ℝ) (β m : ℤ) :
    dirichletToReal (dirichletStar (fibExplicit α β m)) ∈ Set.Ioc (-1 + α + β) (α + β) :=
  GoldenRatioExpansion.fibExplicit_star_mem_Ioc α β m

/-- Model set `fibModelSet (Set.Ioc (-1 + α + β) (α + β))` equals `Set.range (fibExplicit α β)`. -/
theorem fibModelSet_Ioc_eq_range_fibExplicit (α : ℝ) (β : ℤ) :
    fibModelSet (Set.Ioc (-1 + α + β) (α + β)) = Set.range (fibExplicit α β) :=
  GoldenRatioExpansion.fibModelSet_Ioc_eq_range_fibExplicit α β

/-- The standard model set `fibModelSet (Set.Ioc 0 1)` equals `Set.range (fibExplicit 1 0)`. -/
theorem fibModelSet_Ioc_zero_one_eq_range_fibExplicit :
    fibModelSet (Set.Ioc (0 : ℝ) 1) = Set.range (fibExplicit 1 0) := by
  simpa using fibModelSet_Ioc_eq_range_fibExplicit 1 0

/-- Injectivity of `fibExplicit α β`. -/
theorem fibExplicit_injective (α : ℝ) (β : ℤ) : Function.Injective (fibExplicit α β) :=
  GoldenRatioExpansion.fibExplicit_injective α β

/-- Underlying `DirichletInt` value of `fibExplicitEquiv α β m` is `fibExplicit α β m`. -/
theorem fibExplicitEquiv_apply (α : ℝ) (β m : ℤ) :
    (fibExplicitEquiv α β m : DirichletInt) = fibExplicit α β m :=
  GoldenRatioExpansion.fibExplicitEquiv_apply α β m

/-- Inverse of `fibExplicitEquiv α β` projects to `.im`. -/
theorem fibExplicitEquiv_symm_apply (α : ℝ) (β : ℤ)
    (x : fibModelSet (Set.Ioc (-1 + α + β) (α + β))) :
    (fibExplicitEquiv α β).symm x = (x : DirichletInt).im :=
  GoldenRatioExpansion.fibExplicitEquiv_symm_apply α β x

/-- Palindrome inversion symmetry `fibExplicit (1 / 2) 0 (-m) = -fibExplicit (1 / 2) 0 m`. -/
theorem fibExplicit_half_zero_neg (m : ℤ) :
    fibExplicit (1 / 2) 0 (-m) = -fibExplicit (1 / 2) 0 m :=
  GoldenRatioExpansion.fibExplicit_half_zero_neg m

/-- Central inversion symmetry of the palindrome model set `fibModelSet (Set.Ioc (-1/2) (1/2))`. -/
theorem neg_mem_fibModelSet_Ioc_neg_half_half {x : DirichletInt}
    (hx : x ∈ fibModelSet (Set.Ioc (-(1 / 2 : ℝ)) (1 / 2))) :
    -x ∈ fibModelSet (Set.Ioc (-(1 / 2 : ℝ)) (1 / 2)) := by
  have hlo : (-1 : ℝ) + 1 / 2 + (0 : ℤ) = -(1 / 2 : ℝ) := by norm_num
  have hhi : (1 / 2 : ℝ) + (0 : ℤ) = (1 / 2 : ℝ) := by norm_num
  have hset : fibModelSet (Set.Ioc (-(1 / 2 : ℝ)) (1 / 2)) =
      Set.range (fibExplicit (1 / 2) 0) := by
    have h := fibModelSet_Ioc_eq_range_fibExplicit (1 / 2) 0
    rw [hlo, hhi] at h
    exact h
  rw [hset] at hx ⊢
  rcases hx with ⟨m, rfl⟩
  exact ⟨-m, fibExplicit_half_zero_neg m⟩

/-- Integral difference between `f(n)* + f(m)*` and `f(n + m)*` for `f = fibExplicit α β`. -/
theorem fibExplicit_star_add_sub_mem_int (α : ℝ) (β n m : ℤ) :
    (dirichletToReal (dirichletStar (fibExplicit α β n)) +
      dirichletToReal (dirichletStar (fibExplicit α β m))) -
      dirichletToReal (dirichletStar (fibExplicit α β (n + m))) =
      ((⌊(n : ℝ) / Real.goldenRatio + α⌋ + ⌊(m : ℝ) / Real.goldenRatio + α⌋ + β -
        ⌊((n + m : ℤ) : ℝ) / Real.goldenRatio + α⌋ : ℤ) : ℝ) :=
  GoldenRatioExpansion.fibExplicit_star_add_sub_mem_int α β n m

/-- Window-closure law: when `f(n)* + f(m)* ∈ (-1 + α + β, α + β]`, `f(n)* + f(m)* = f(n + m)*`. -/
theorem fibExplicit_star_add_eq_of_mem_Ioc {α : ℝ} {β n m : ℤ}
    (h : dirichletToReal (dirichletStar (fibExplicit α β n)) +
      dirichletToReal (dirichletStar (fibExplicit α β m)) ∈ Set.Ioc (-1 + α + β) (α + β)) :
    dirichletToReal (dirichletStar (fibExplicit α β n)) +
      dirichletToReal (dirichletStar (fibExplicit α β m)) =
      dirichletToReal (dirichletStar (fibExplicit α β (n + m))) :=
  GoldenRatioExpansion.fibExplicit_star_add_eq_of_mem_Ioc h

/-- Monotonicity of `n ↦ (fibExplicit α β n).re`. -/
theorem fibExplicit_re_mono (α : ℝ) (β : ℤ) : Monotone (fun n : ℤ ↦ (fibExplicit α β n).re) :=
  GoldenRatioExpansion.fibExplicit_re_mono α β

/-- Strict monotonicity of `n ↦ n + (fibExplicit α β n).re`. -/
theorem add_fibExplicit_re_strictMono (α : ℝ) (β : ℤ) :
    StrictMono (fun n : ℤ ↦ n + (fibExplicit α β n).re) :=
  GoldenRatioExpansion.add_fibExplicit_re_strictMono α β

/-- Strict monotonicity of `n ↦ 2 * n + (fibExplicit α β n).re`. -/
theorem two_mul_add_fibExplicit_re_strictMono (α : ℝ) (β : ℤ) :
    StrictMono (fun n : ℤ ↦ 2 * n + (fibExplicit α β n).re) :=
  GoldenRatioExpansion.two_mul_add_fibExplicit_re_strictMono α β

private lemma fibExplicit_of_rat_bounds {α : ℝ} {m k : ℤ}
    (hlo : (k : ℝ) ≤ (m : ℝ) * (if 0 ≤ m then 123 / 200 else 124 / 200) + α)
    (hhi : (m : ℝ) * (if 0 ≤ m then 124 / 200 else 123 / 200) + α < (k : ℝ) + 1) :
    fibExplicit α 0 m = ⟨k, m⟩ := by
  have hs1 : (223 / 100 : ℝ) < Real.sqrt 5 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hs2 : Real.sqrt 5 < (224 / 100 : ℝ) := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hinv : (m : ℝ) / Real.goldenRatio = (m : ℝ) * ((Real.sqrt 5 - 1) / 2) := by
    rw [div_eq_mul_inv, Real.inv_goldenRatio, Real.goldenConj]; ring
  have hm_bounds : (m : ℝ) * (if 0 ≤ m then (123 / 200 : ℝ) else 124 / 200) ≤
        (m : ℝ) * ((Real.sqrt 5 - 1) / 2) ∧ (m : ℝ) * ((Real.sqrt 5 - 1) / 2) ≤
        (m : ℝ) * (if 0 ≤ m then (124 / 200 : ℝ) else 123 / 200) := by
    by_cases hm : 0 ≤ m
    · have hmR : (0 : ℝ) ≤ m := by exact_mod_cast hm
      simp only [hm, ↓reduceIte]; constructor <;> nlinarith
    · have hmR : (m : ℝ) ≤ 0 := by exact_mod_cast le_of_not_ge hm
      simp only [hm, ↓reduceIte]; constructor <;> nlinarith
  have hfloor : ⌊(m : ℝ) / Real.goldenRatio + α⌋ = k := by
    rw [Int.floor_eq_iff, hinv]; exact ⟨by linarith, by linarith⟩
  ext <;> simp [hfloor]

/-- Explicit sample values of `fibExplicit 1 0` on `[-4, 4]`. -/
theorem fibExplicit_one_zero_table1 :
    ([-4, -3, -2, -1, 0, 1, 2, 3, 4] : List ℤ).map (fibExplicit 1 0) =
      [⟨-2, -4⟩, ⟨-1, -3⟩, ⟨-1, -2⟩, ⟨0, -1⟩, ⟨1, 0⟩, ⟨1, 1⟩, ⟨2, 2⟩, ⟨2, 3⟩, ⟨3, 4⟩] := by
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_⟩ <;> exact fibExplicit_of_rat_bounds (by norm_num) (by norm_num)

/-- Explicit sample values of `fibExplicit (1 / 2) 0` on `[-4, 4]`. -/
theorem fibExplicit_half_zero_table1 :
    ([-4, -3, -2, -1, 0, 1, 2, 3, 4] : List ℤ).map (fibExplicit (1 / 2) 0) =
      [⟨-2, -4⟩, ⟨-2, -3⟩, ⟨-1, -2⟩, ⟨-1, -1⟩, ⟨0, 0⟩, ⟨1, 1⟩, ⟨1, 2⟩, ⟨2, 3⟩, ⟨2, 4⟩] := by
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_⟩ <;> exact fibExplicit_of_rat_bounds (by norm_num) (by norm_num)

/-- Explicit sample values of `fibExplicit 0 0` on `[-4, 4]`. -/
theorem fibExplicit_zero_zero_table1 :
    ([-4, -3, -2, -1, 0, 1, 2, 3, 4] : List ℤ).map (fibExplicit 0 0) =
      [⟨-3, -4⟩, ⟨-2, -3⟩, ⟨-2, -2⟩, ⟨-1, -1⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 2⟩, ⟨1, 3⟩, ⟨2, 4⟩] := by
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_⟩ <;> exact fibExplicit_of_rat_bounds (by norm_num) (by norm_num)

end ModelSetAndParametrization

section QuasiadditionAndErrata

/-- Real coordinate of `dirichletQuasiAdd n m`: `n.re + n.im - m.im`. -/
theorem dirichletQuasiAdd_re (n m : DirichletInt) :
    (dirichletQuasiAdd n m).re = n.re + n.im - m.im :=
  GoldenRatioExpansion.dirichletQuasiAdd_re n m
/-- Imaginary coordinate of `dirichletQuasiAdd n m`: `n.re + 2 * n.im - m.re - m.im`. -/
theorem dirichletQuasiAdd_im (n m : DirichletInt) :
    (dirichletQuasiAdd n m).im = n.re + 2 * n.im - m.re - m.im :=
  GoldenRatioExpansion.dirichletQuasiAdd_im n m
/-- Idempotency of real quasiaddition: `realQuasiAdd x x = x`. -/
theorem realQuasiAdd_self (x : ℝ) : realQuasiAdd x x = x :=
  GoldenRatioExpansion.realQuasiAdd_self x
/-- The embedding `dirichletToReal` intertwines `dirichletQuasiAdd` and `realQuasiAdd`. -/
theorem dirichletToReal_dirichletQuasiAdd (n m : DirichletInt) :
    dirichletToReal (dirichletQuasiAdd n m) =
      realQuasiAdd (dirichletToReal n) (dirichletToReal m) :=
  GoldenRatioExpansion.dirichletToReal_dirichletQuasiAdd n m
/-- `dirichletQuasiAdd` is not commutative. -/
theorem dirichletQuasiAdd_not_comm :
    ¬ ∀ n m : DirichletInt, dirichletQuasiAdd n m = dirichletQuasiAdd m n :=
  GoldenRatioExpansion.dirichletQuasiAdd_not_comm
/-- `dirichletQuasiAdd` is not associative. -/
theorem dirichletQuasiAdd_not_assoc :
    ¬ ∀ n m p : DirichletInt,
      dirichletQuasiAdd (dirichletQuasiAdd n m) p =
        dirichletQuasiAdd n (dirichletQuasiAdd m p) :=
  GoldenRatioExpansion.dirichletQuasiAdd_not_assoc
/-- Flexibility identity $n \vdash (m \vdash n) = (n \vdash m) \vdash n$. -/
theorem dirichletQuasiAdd_flexible (n m : DirichletInt) :
    dirichletQuasiAdd n (dirichletQuasiAdd m n) = dirichletQuasiAdd (dirichletQuasiAdd n m) n :=
  GoldenRatioExpansion.dirichletQuasiAdd_flexible n m
/-- Idempotency $n \vdash n = n$. -/
theorem dirichletQuasiAdd_self (n : DirichletInt) : dirichletQuasiAdd n n = n :=
  GoldenRatioExpansion.dirichletQuasiAdd_self n
/-- Left reflection identity $n \vdash (n \vdash m) = m \vdash n$. -/
theorem dirichletQuasiAdd_left_self_left (n m : DirichletInt) :
    dirichletQuasiAdd n (dirichletQuasiAdd n m) = dirichletQuasiAdd m n :=
  GoldenRatioExpansion.dirichletQuasiAdd_left_self_left n m
/-- Translation equivariance $(n + p) \vdash (m + p) = (n \vdash m) + p$. -/
theorem dirichletQuasiAdd_add_right (n m p : DirichletInt) :
    dirichletQuasiAdd (n + p) (m + p) = dirichletQuasiAdd n m + p :=
  GoldenRatioExpansion.dirichletQuasiAdd_add_right n m p
/-- Symmetrized sum identity $(n \vdash m) + (m \vdash n) = n + m$. -/
theorem dirichletQuasiAdd_add_swap (n m : DirichletInt) :
    dirichletQuasiAdd n m + dirichletQuasiAdd m n = n + m :=
  GoldenRatioExpansion.dirichletQuasiAdd_add_swap n m
/-- Skew difference identity $(n \vdash m) - (m \vdash n) = (n - m) \vdash (m - n)$. -/
theorem dirichletQuasiAdd_sub_swap (n m : DirichletInt) :
    dirichletQuasiAdd n m - dirichletQuasiAdd m n = dirichletQuasiAdd (n - m) (m - n) :=
  GoldenRatioExpansion.dirichletQuasiAdd_sub_swap n m
/-- Star-map compatibility for quasiaddition in `DirichletInt`. -/
theorem dirichletStar_dirichletQuasiAdd (n m : DirichletInt) :
    dirichletStar (dirichletQuasiAdd n m) =
      (1 - dirichletTau) ^ 2 * dirichletStar n - (1 - dirichletTau) * dirichletStar m :=
  GoldenRatioExpansion.dirichletStar_dirichletQuasiAdd n m
/-- Real star image of `dirichletQuasiAdd n m` as a convex combination of `n*` and `m*`. -/
theorem dirichletToReal_dirichletStar_dirichletQuasiAdd_convex (n m : DirichletInt) :
    dirichletToReal (dirichletStar (dirichletQuasiAdd n m)) =
      (1 - Real.goldenRatio) ^ 2 * dirichletToReal (dirichletStar n) +
        (Real.goldenRatio - 1) * dirichletToReal (dirichletStar m) :=
  GoldenRatioExpansion.dirichletToReal_dirichletStar_dirichletQuasiAdd_convex n m
/-- Closure of convex-window model sets `fibModelSet Ω` under `dirichletQuasiAdd`. -/
theorem dirichletQuasiAdd_mem_fibModelSet {Ω : Set ℝ} (hΩ : Convex ℝ Ω) {x y : DirichletInt}
    (hx : x ∈ fibModelSet Ω) (hy : y ∈ fibModelSet Ω) :
    dirichletQuasiAdd x y ∈ fibModelSet Ω :=
  GoldenRatioExpansion.dirichletQuasiAdd_mem_fibModelSet hΩ hx hy
/-- Closed-form index formula for `dirichletQuasiAdd` on `fibExplicit α β`. -/
theorem dirichletQuasiAdd_fibExplicit (α : ℝ) (β : ℤ) (n m : ℤ) :
    dirichletQuasiAdd (fibExplicit α β n) (fibExplicit α β m) =
      fibExplicit α β ((fibExplicit α β n).re - (fibExplicit α β m).re + 2 * n - m) :=
  GoldenRatioExpansion.dirichletQuasiAdd_fibExplicit α β n m

/-- Corrected $7 \times 7$ quasiaddition multiplication table on sample elements of
$\mathcal{F}_{1,0}$. -/
theorem dirichletQuasiAdd_table2 :
    let xs : List DirichletInt :=
      [⟨-1, -3⟩, ⟨-1, -2⟩, ⟨0, -1⟩, ⟨1, 0⟩, ⟨1, 1⟩, ⟨2, 2⟩, ⟨2, 3⟩]
    xs.map (fun x ↦ xs.map (dirichletQuasiAdd x)) =
      [ [⟨-1, -3⟩, ⟨-2, -4⟩, ⟨-3, -6⟩, ⟨-4, -8⟩, ⟨-5, -9⟩, ⟨-6, -11⟩, ⟨-7, -12⟩],
        [⟨0, -1⟩, ⟨-1, -2⟩, ⟨-2, -4⟩, ⟨-3, -6⟩, ⟨-4, -7⟩, ⟨-5, -9⟩, ⟨-6, -10⟩],
        [⟨2, 2⟩, ⟨1, 1⟩, ⟨0, -1⟩, ⟨-1, -3⟩, ⟨-2, -4⟩, ⟨-3, -6⟩, ⟨-4, -7⟩],
        [⟨4, 5⟩, ⟨3, 4⟩, ⟨2, 2⟩, ⟨1, 0⟩, ⟨0, -1⟩, ⟨-1, -3⟩, ⟨-2, -4⟩],
        [⟨5, 7⟩, ⟨4, 6⟩, ⟨3, 4⟩, ⟨2, 2⟩, ⟨1, 1⟩, ⟨0, -1⟩, ⟨-1, -2⟩],
        [⟨7, 10⟩, ⟨6, 9⟩, ⟨5, 7⟩, ⟨4, 5⟩, ⟨3, 4⟩, ⟨2, 2⟩, ⟨1, 1⟩],
        [⟨8, 12⟩, ⟨7, 11⟩, ⟨6, 9⟩, ⟨5, 7⟩, ⟨4, 6⟩, ⟨3, 4⟩, ⟨2, 3⟩] ] := by
  decide

/-- Exact quasiaddition value `(-1 - 2τ) ⊢ (2 + 3τ) = -6 - 10τ`. -/
theorem dirichletQuasiAdd_table2_erratum1 : dirichletQuasiAdd ⟨-1, -2⟩ ⟨2, 3⟩ = ⟨-6, -10⟩ := by
  decide

/-- Disproof of `-6 - 11τ` for `(-1 - 2τ) ⊢ (2 + 3τ)`. -/
theorem dirichletQuasiAdd_table2_erratum1_ne : dirichletQuasiAdd ⟨-1, -2⟩ ⟨2, 3⟩ ≠ ⟨-6, -11⟩ := by
  decide

/-- Exact quasiaddition value `(2 + 2τ) ⊢ (-1 - 3τ) = 7 + 10τ`. -/
theorem dirichletQuasiAdd_table2_erratum2 : dirichletQuasiAdd ⟨2, 2⟩ ⟨-1, -3⟩ = ⟨7, 10⟩ := by
  decide

/-- Disproof of `7 + 11τ` for `(2 + 2τ) ⊢ (-1 - 3τ)`. -/
theorem dirichletQuasiAdd_table2_erratum2_ne : dirichletQuasiAdd ⟨2, 2⟩ ⟨-1, -3⟩ ≠ ⟨7, 11⟩ := by
  decide

/-- Non-closure of $\mathbb{Z}[\sqrt{5}]$ under quasiaddition: `realQuasiAdd 1 0 = φ^2` does not
belong to $\mathbb{Z}[\sqrt{5}]$. -/
theorem not_mem_zsqrtd5_realQuasiAdd_one_zero :
    ¬ ∃ z : ℤ√5, (z.re : ℝ) + z.im * √5 = realQuasiAdd 1 0 := by
  rintro ⟨z, hz⟩
  change (z.re : ℝ) + z.im * √5 = GoldenRatioExpansion.realQuasiAdd 1 0 at hz
  rw [GoldenRatioExpansion.realQuasiAdd_def] at hz
  rw [mul_one, mul_zero, sub_zero, Real.goldenRatio_sq, Real.goldenRatio] at hz
  have hden : 2 * (z.im : ℝ) - 1 ≠ 0 := by exact_mod_cast show (2 * z.im - 1 : ℤ) ≠ 0 by omega
  apply Nat.Prime.irrational_sqrt (by norm_num : Nat.Prime 5)
  refine ⟨((3 - 2 * z.re : ℤ) : ℚ) / ((2 * z.im - 1 : ℤ) : ℚ), ?_⟩
  push_cast; rw [div_eq_iff hden]; linarith

/-- `1 + dirichletTau` belongs to `fibModelSet (Set.Ioc 0 1)` via its star image, whereas its
direct real embedding `dirichletToReal (1 + dirichletTau)` does not lie in `(0, 1]`. -/
theorem one_add_dirichletTau_mem_fibModelSet_and_notMem_Ioc :
    (1 + dirichletTau) ∈ fibModelSet (Set.Ioc (0 : ℝ) 1) ∧
      dirichletToReal (1 + dirichletTau) ∉ Set.Ioc (0 : ℝ) 1 := by
  have hs : Real.sqrt 5 < 3 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have h2 : Real.goldenRatio < 2 := by rw [Real.goldenRatio]; linarith
  have hpos : 0 < Real.goldenRatio := Real.goldenRatio_pos
  have h1 : 1 < Real.goldenRatio := Real.one_lt_goldenRatio
  refine ⟨?_, ?_⟩
  · rw [mem_fibModelSet_iff, map_add, map_one, dirichletStar_dirichletTau, map_add, map_one,
      map_sub, map_one, dirichletToReal_dirichletTau, Set.mem_Ioc]
    exact ⟨by linarith, by linarith⟩
  · rw [Set.mem_Ioc, not_and_or]; right; push Not
    rw [map_add, map_one, dirichletToReal_dirichletTau]; linarith

/-- On `n = 1 + dirichletTau, m = 1 ∈ fibModelSet (Set.Ioc 0 1)`, the star image of
`dirichletQuasiAdd n m` differs from the unstarred combination `(1 - φ) ^ 2 * n - (1 - φ) * m`. -/
theorem dirichletToReal_dirichletStar_quasiAdd_ne_unstarred :
    (1 + dirichletTau) ∈ fibModelSet (Set.Ioc (0 : ℝ) 1) ∧
      (1 : DirichletInt) ∈ fibModelSet (Set.Ioc (0 : ℝ) 1) ∧
      dirichletToReal (dirichletStar (dirichletQuasiAdd (1 + dirichletTau) 1)) ≠
        (1 - Real.goldenRatio) ^ 2 * dirichletToReal (1 + dirichletTau) -
          (1 - Real.goldenRatio) * dirichletToReal 1 := by
  refine ⟨one_add_dirichletTau_mem_fibModelSet_and_notMem_Ioc.1, ?_, ?_⟩
  · rw [mem_fibModelSet_iff, map_one, map_one]; exact ⟨zero_lt_one, le_rfl⟩
  · rw [dirichletToReal_dirichletStar_dirichletQuasiAdd_convex]
    simp only [map_add, map_one, dirichletStar_dirichletTau, map_sub, dirichletToReal_dirichletTau]
    intro h; nlinarith [Real.goldenRatio_sq, Real.one_lt_goldenRatio]

end QuasiadditionAndErrata

end

end Papers.arxiv_2302_04044
