module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shalosh B. Ekhad, Doron Zeilberger,
   "Experimenting with Standard Young Tableaux", arXiv:2303.17023,
   https://arxiv.org/abs/2303.17023v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Enumerative.CentralBinomialAsymptotics
public import Papers.arxiv_2303_17023.CatalanSorting

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Limiting Moments and Meta-Limiting Asymptotics on the Catalan Poset

Formalization of the limiting expectation, $O(i^{-7/2})$ asymptotic expansion, exact variance,
Gosper-telescoped higher moments, and meta-limiting standardized moments (skewness, kurtosis,
scaled fifth moment, and scaled sixth moment as $i \to \infty$) for the occupant of first-row
cell $[1, i]$ in a uniformly random standard Young tableau of shape $(n, n)$, from
Ekhad–Zeilberger, *Experimenting with Standard Young Tableaux* (`arXiv:2303.17023v1`), proved
under standard Lean axioms on canonical `YoungDiagram`, `TauCeti.StandardYoungTableau`, and
`YoungDiagram.rectangle` carriers.

## Main declarations

* `Papers.arxiv_2303_17023.catalanFiniteMean`, `Papers.arxiv_2303_17023.catalanFiniteVar`,
  `Papers.arxiv_2303_17023.catalanFiniteCentralMoment`,
  `Papers.arxiv_2303_17023.catalanFiniteMean_eq_sum_tableau`,
  `Papers.arxiv_2303_17023.catalanFiniteVar_eq_sum_tableau`,
  `Papers.arxiv_2303_17023.catalanFiniteCentralMoment_eq_sum_tableau`: finite-$n$ moments of
  cell `[1, i]` on `YoungDiagram.rectangle 2 n` and uniform averages over `StandardYoungTableau`.
* `Papers.arxiv_2303_17023.catalanLimitMean`, `Papers.arxiv_2303_17023.catalanLimitVar`,
  `Papers.arxiv_2303_17023.catalanLimitCentralMoment`,
  `Papers.arxiv_2303_17023.tendsto_catalanFiniteMean`,
  `Papers.arxiv_2303_17023.tendsto_catalanFiniteVar`,
  `Papers.arxiv_2303_17023.tendsto_catalanFiniteCentralMoment`: limiting moments as $n \to \infty$
  and convergence of finite-$n$ moments.
* `Papers.arxiv_2303_17023.catalanLimitMean_eq`,
  `Papers.arxiv_2303_17023.tendsto_catalanFiniteMean_eq`,
  `Papers.arxiv_2303_17023.isBigO_catalanLimitMean_asymptotics`: exact expectation
  $2i + 2 - \frac{2 \cdot 4^{-i} (2i + 1)!}{(i!)^2}$ (Stanley's observation) and its four-term
  asymptotic expansion to $O(i^{-7/2})$.
* `Papers.arxiv_2303_17023.catalanLimitVar_eq`,
  `Papers.arxiv_2303_17023.tendsto_catalanFiniteVar_eq`,
  `Papers.arxiv_2303_17023.catalanLimitVar_pos`,
  `Papers.arxiv_2303_17023.catalanLimitVar_one`: exact variance formula, strict positivity for
  $i \ge 2$, and deterministic boundary witness at $i = 1$.
* `Papers.arxiv_2303_17023.catalanLimitCentralMoment_three_eq`,
  `Papers.arxiv_2303_17023.catalanLimitCentralMoment_four_eq`,
  `Papers.arxiv_2303_17023.catalanLimitCentralMoment_five_eq`,
  `Papers.arxiv_2303_17023.catalanLimitCentralMoment_six_eq`: closed-form Gosper-telescoped
  third through sixth central moments for symbolic $i \ge 1$.
* `Papers.arxiv_2303_17023.tendsto_catalanLimitSkewness`,
  `Papers.arxiv_2303_17023.tendsto_catalanLimitKurtosis`,
  `Papers.arxiv_2303_17023.tendsto_catalanLimitScaledFifthMoment`,
  `Papers.arxiv_2303_17023.tendsto_catalanLimitScaledSixthMoment`: meta-limiting skewness,
  kurtosis, scaled fifth moment, and scaled sixth moment as $i \to \infty$.

## Source correspondence

* Source: `main.tex` (`arXiv:2303.17023v1`), lines 445–490.
* Limiting expectation of cell $[1, i]$ on $(n, n)$ as $n \to \infty$: lines 456–460
  (`catalanLimitMean_eq`, `tendsto_catalanFiniteMean_eq`).
* Asymptotic expansion of the expectation to $O(i^{-7/2})$: lines 460–467
  (`isBigO_catalanLimitMean_asymptotics`).
* Limiting variance of cell $[1, i]$: lines 469–472 (`catalanLimitVar_eq`,
  `tendsto_catalanFiniteVar_eq`, `catalanLimitVar_pos`).
* Meta-limiting skewness, kurtosis, scaled fifth moment, and scaled sixth moment as $i \to \infty$,
  and Gosperability of higher moments: lines 476–490 (`tendsto_catalanLimitSkewness`,
  `tendsto_catalanLimitKurtosis`, `tendsto_catalanLimitScaledFifthMoment`,
  `tendsto_catalanLimitScaledSixthMoment`, `catalanLimitCentralMoment_three_eq`–`six_eq`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2303_17023

open Asymptotics Filter
open scoped BigOperators Nat Topology
open TauCeti

/-! ### 1. Finite-$n$ and Limiting First-Row Moments & Convergence as $n \to \infty$ -/

/-- Finite-$n$ expectation $\mathbb{E}[T_{1,i}]$ of the 1-based occupant of first-row cell
`[1, i]` (`(0, i - 1)`) in a uniformly random standard Young tableau of shape `(n, n)`
(`YoungDiagram.rectangle 2 n`). -/
noncomputable def catalanFiniteMean (n i : ℕ) : ℝ :=
  ∑ r ∈ Finset.Icc 1 (2 * n),
    (r : ℝ) * (occupantProb (YoungDiagram.rectangle 2 n) (0, i - 1) r : ℝ)

/-- Definitional unfolding of `catalanFiniteMean`. -/
theorem catalanFiniteMean_def (n i : ℕ) :
    catalanFiniteMean n i =
      ∑ r ∈ Finset.Icc 1 (2 * n),
        (r : ℝ) * (occupantProb (YoungDiagram.rectangle 2 n) (0, i - 1) r : ℝ) := by rfl

/-- Finite-$n$ variance $\mathrm{Var}(T_{1,i})$ of the occupant of first-row cell `[1, i]`
(`(0, i - 1)`) in a uniformly random standard Young tableau of shape `(n, n)`. -/
noncomputable def catalanFiniteVar (n i : ℕ) : ℝ :=
  ∑ r ∈ Finset.Icc 1 (2 * n),
    ((r : ℝ) - catalanFiniteMean n i) ^ 2 *
      (occupantProb (YoungDiagram.rectangle 2 n) (0, i - 1) r : ℝ)

/-- Definitional unfolding of `catalanFiniteVar`. -/
theorem catalanFiniteVar_def (n i : ℕ) :
    catalanFiniteVar n i =
      ∑ r ∈ Finset.Icc 1 (2 * n),
        ((r : ℝ) - catalanFiniteMean n i) ^ 2 *
          (occupantProb (YoungDiagram.rectangle 2 n) (0, i - 1) r : ℝ) := by rfl

/-- Finite-$n$ $d$-th central moment $\mathbb{E}[(T_{1,i} - \mathbb{E}[T_{1,i}])^d]$ of the
occupant of first-row cell `[1, i]` (`(0, i - 1)`) in shape `(n, n)`. -/
noncomputable def catalanFiniteCentralMoment (n i d : ℕ) : ℝ :=
  ∑ r ∈ Finset.Icc 1 (2 * n),
    ((r : ℝ) - catalanFiniteMean n i) ^ d *
      (occupantProb (YoungDiagram.rectangle 2 n) (0, i - 1) r : ℝ)

/-- Definitional unfolding of `catalanFiniteCentralMoment`. -/
theorem catalanFiniteCentralMoment_def (n i d : ℕ) :
    catalanFiniteCentralMoment n i d =
      ∑ r ∈ Finset.Icc 1 (2 * n),
        ((r : ℝ) - catalanFiniteMean n i) ^ d *
          (occupantProb (YoungDiagram.rectangle 2 n) (0, i - 1) r : ℝ) := by rfl

/-- The second finite-$n$ central moment equals `catalanFiniteVar`. -/
@[simp]
theorem catalanFiniteCentralMoment_two (n i : ℕ) :
    catalanFiniteCentralMoment n i 2 = catalanFiniteVar n i := by rfl

private theorem sum_mul_occupantProb_catalan_eq {n i : ℕ} (hi : 1 ≤ i) (hin : i ≤ n)
    (g : ℕ → ℝ) :
    ∑ r ∈ Finset.Icc 1 (2 * n),
        g r * (occupantProb (YoungDiagram.rectangle 2 n) (0, i - 1) r : ℝ) =
      (∑ T : StandardYoungTableau (YoungDiagram.rectangle 2 n),
        g (occupant T (0, i - 1)
          (YoungDiagram.mem_rectangle_iff.mpr ⟨Nat.zero_lt_two, by omega⟩))) /
        (standardCount (YoungDiagram.rectangle 2 n) : ℝ) := by
  classical
  set μ := YoungDiagram.rectangle 2 n
  let hc : (0, i - 1) ∈ μ := YoungDiagram.mem_rectangle_iff.mpr ⟨Nat.zero_lt_two, by omega⟩
  have hcard : μ.card = 2 * n := YoungDiagram.card_rectangle 2 n
  have hprob : ∀ r ∈ Finset.Icc 1 (2 * n), g r * (occupantProb μ (0, i - 1) r : ℝ) =
      (g r * (occupantCount μ (0, i - 1) r : ℝ)) / (standardCount μ : ℝ) := fun r _ ↦ by
    rw [occupantProb_def, Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast, mul_div_assoc]
  rw [Finset.sum_congr rfl hprob, ← Finset.sum_div]
  congr 1
  have hdisj : Set.PairwiseDisjoint (Finset.Icc 1 (2 * n) : Set ℕ) fun r ↦
      Finset.univ.filter fun T : StandardYoungTableau μ ↦ occupant T (0, i - 1) hc = r := by
    intro r₁ _ r₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro T hT₁ hT₂
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hT₁ hT₂
    exact hne (hT₁.symm.trans hT₂)
  have hunion : (Finset.Icc 1 (2 * n)).biUnion
      (fun r ↦ Finset.univ.filter fun T : StandardYoungTableau μ ↦
        occupant T (0, i - 1) hc = r) = Finset.univ := by
    ext T
    simp only [Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_filter, Finset.mem_univ,
      true_and, iff_true]
    exact ⟨occupant T (0, i - 1) hc, hcard ▸ one_le_occupant_and_le_card T hc, rfl⟩
  have hterm : ∀ r ∈ Finset.Icc 1 (2 * n), g r * (occupantCount μ (0, i - 1) r : ℝ) =
      ∑ T ∈ Finset.univ.filter (fun T : StandardYoungTableau μ ↦ occupant T (0, i - 1) hc = r),
        g (occupant T (0, i - 1) hc) := fun r _ ↦ by
    rw [occupantCount_of_mem hc, mul_comm, ← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_congr rfl fun T hT ↦ by rw [(Finset.mem_filter.mp hT).2]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_biUnion hdisj, hunion]

/-- Equivalence of `catalanFiniteMean n i` with the uniform average of `occupant T (0, i - 1)`
over all standard Young tableaux `T` of shape `(n, n)` (`1 ≤ i ≤ n`). -/
theorem catalanFiniteMean_eq_sum_tableau {n i : ℕ} (hi : 1 ≤ i) (hin : i ≤ n) :
    catalanFiniteMean n i =
      (∑ T : StandardYoungTableau (YoungDiagram.rectangle 2 n),
        (occupant T (0, i - 1)
          (YoungDiagram.mem_rectangle_iff.mpr ⟨Nat.zero_lt_two, by omega⟩) : ℝ)) /
        (standardCount (YoungDiagram.rectangle 2 n) : ℝ) := by
  exact sum_mul_occupantProb_catalan_eq hi hin fun r ↦ (r : ℝ)

/-- Equivalence of `catalanFiniteCentralMoment n i d` with the uniform average of
`(occupant T (0, i - 1) - catalanFiniteMean n i) ^ d` over all standard Young tableaux `T` of
shape `(n, n)` (`1 ≤ i ≤ n`). -/
theorem catalanFiniteCentralMoment_eq_sum_tableau {n i : ℕ} (hi : 1 ≤ i) (hin : i ≤ n) (d : ℕ) :
    catalanFiniteCentralMoment n i d =
      (∑ T : StandardYoungTableau (YoungDiagram.rectangle 2 n),
        ((occupant T (0, i - 1)
          (YoungDiagram.mem_rectangle_iff.mpr ⟨Nat.zero_lt_two, by omega⟩) : ℝ) -
          catalanFiniteMean n i) ^ d) /
        (standardCount (YoungDiagram.rectangle 2 n) : ℝ) := by
  exact sum_mul_occupantProb_catalan_eq hi hin fun r ↦ ((r : ℝ) - catalanFiniteMean n i) ^ d

/-- Equivalence of `catalanFiniteVar n i` with the uniform variance over all standard Young
tableaux `T` of shape `(n, n)` (`1 ≤ i ≤ n`). -/
theorem catalanFiniteVar_eq_sum_tableau {n i : ℕ} (hi : 1 ≤ i) (hin : i ≤ n) :
    catalanFiniteVar n i =
      (∑ T : StandardYoungTableau (YoungDiagram.rectangle 2 n),
        ((occupant T (0, i - 1)
          (YoungDiagram.mem_rectangle_iff.mpr ⟨Nat.zero_lt_two, by omega⟩) : ℝ) -
          catalanFiniteMean n i) ^ 2) /
        (standardCount (YoungDiagram.rectangle 2 n) : ℝ) := by
  exact catalanFiniteCentralMoment_eq_sum_tableau hi hin 2

/-- Limiting expectation of the occupant of cell `[1, i]` on `(n, n)` as $n \to \infty$, defined
as the mean of `catalanLimitProb i`. -/
noncomputable def catalanLimitMean (i : ℕ) : ℝ :=
  ∑ r ∈ Finset.Icc i (2 * i - 1), (r : ℝ) * catalanLimitProb i r

/-- Definitional unfolding of `catalanLimitMean`. -/
theorem catalanLimitMean_def (i : ℕ) :
    catalanLimitMean i = ∑ r ∈ Finset.Icc i (2 * i - 1), (r : ℝ) * catalanLimitProb i r := by rfl

/-- Limiting variance of the occupant of cell `[1, i]` on `(n, n)` as $n \to \infty$, defined as
the variance of `catalanLimitProb i`. -/
noncomputable def catalanLimitVar (i : ℕ) : ℝ :=
  ∑ r ∈ Finset.Icc i (2 * i - 1), ((r : ℝ) - catalanLimitMean i) ^ 2 * catalanLimitProb i r

/-- Definitional unfolding of `catalanLimitVar`. -/
theorem catalanLimitVar_def (i : ℕ) :
    catalanLimitVar i =
      ∑ r ∈ Finset.Icc i (2 * i - 1),
        ((r : ℝ) - catalanLimitMean i) ^ 2 * catalanLimitProb i r := by rfl

/-- Limiting $d$-th central moment of the occupant of cell `[1, i]` on `(n, n)` as $n \to \infty$
under `catalanLimitProb i`. -/
noncomputable def catalanLimitCentralMoment (i d : ℕ) : ℝ :=
  ∑ r ∈ Finset.Icc i (2 * i - 1), ((r : ℝ) - catalanLimitMean i) ^ d * catalanLimitProb i r

/-- Definitional unfolding of `catalanLimitCentralMoment`. -/
theorem catalanLimitCentralMoment_def (i d : ℕ) :
    catalanLimitCentralMoment i d =
      ∑ r ∈ Finset.Icc i (2 * i - 1),
        ((r : ℝ) - catalanLimitMean i) ^ d * catalanLimitProb i r := by rfl

/-- The second limiting central moment equals `catalanLimitVar`. -/
@[simp]
theorem catalanLimitCentralMoment_two (i : ℕ) :
    catalanLimitCentralMoment i 2 = catalanLimitVar i := by rfl

private theorem tendsto_finset_sum_real {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℝ} {g : ι → ℝ}
    (hf : ∀ x ∈ s, Tendsto (f x) atTop (𝓝 (g x))) :
    Tendsto (fun n ↦ ∑ x ∈ s, f x n) atTop (𝓝 (∑ x ∈ s, g x)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun x hx ↦ hf x (Finset.mem_insert_of_mem hx))

private theorem sum_Icc_mul_occupantProb_eq {n i : ℕ} (hi : 1 ≤ i) (hin : i ≤ n) (f : ℕ → ℝ) :
    ∑ r ∈ Finset.Icc 1 (2 * n),
        f r * (occupantProb (YoungDiagram.rectangle 2 n) (0, i - 1) r : ℝ) =
      ∑ r ∈ Finset.Icc i (2 * i - 1),
        f r * (occupantProb (YoungDiagram.rectangle 2 n) (0, i - 1) r : ℝ) := by
  refine (Finset.sum_subset (fun r hr ↦ ?_) (fun r _ hnot ↦ ?_)).symm
  · rw [Finset.mem_Icc] at hr ⊢; omega
  · rw [occupantProb_catalan_firstRow_eq_zero hi hin hnot, Rat.cast_zero, mul_zero]

/-- **Convergence of finite-$n$ expectations**: for `1 ≤ i`, `catalanFiniteMean n i` converges to
`catalanLimitMean i` as `n → ∞`. -/
theorem tendsto_catalanFiniteMean {i : ℕ} (hi : 1 ≤ i) :
    Tendsto (fun n : ℕ ↦ catalanFiniteMean n i) atTop (𝓝 (catalanLimitMean i)) := by
  rw [catalanLimitMean_def]
  have hlim := tendsto_finset_sum_real (Finset.Icc i (2 * i - 1)) fun r _ ↦
    (tendsto_const_nhds (x := (r : ℝ))).mul (tendsto_occupantProb_catalan_firstRow hi r)
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop i] with n hn
  exact (sum_Icc_mul_occupantProb_eq hi hn fun r ↦ (r : ℝ)).symm

/-- **Convergence of finite-$n$ central moments**: for `1 ≤ i` and any `d : ℕ`,
`catalanFiniteCentralMoment n i d` converges to `catalanLimitCentralMoment i d` as `n → ∞`. -/
theorem tendsto_catalanFiniteCentralMoment {i : ℕ} (hi : 1 ≤ i) (d : ℕ) :
    Tendsto (fun n : ℕ ↦ catalanFiniteCentralMoment n i d)
      atTop (𝓝 (catalanLimitCentralMoment i d)) := by
  rw [catalanLimitCentralMoment_def]
  have hlim := tendsto_finset_sum_real (Finset.Icc i (2 * i - 1)) fun r _ ↦
    (((tendsto_const_nhds (x := (r : ℝ))).sub (tendsto_catalanFiniteMean hi)).pow d).mul
      (tendsto_occupantProb_catalan_firstRow hi r)
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop i] with n hn
  exact (sum_Icc_mul_occupantProb_eq hi hn fun r ↦ ((r : ℝ) - catalanFiniteMean n i) ^ d).symm

/-- **Convergence of finite-$n$ variances**: for `1 ≤ i`, `catalanFiniteVar n i` converges to
`catalanLimitVar i` as `n → ∞`. -/
theorem tendsto_catalanFiniteVar {i : ℕ} (hi : 1 ≤ i) :
    Tendsto (fun n : ℕ ↦ catalanFiniteVar n i) atTop (𝓝 (catalanLimitVar i)) := by
  simpa only [catalanFiniteCentralMoment_two, catalanLimitCentralMoment_two] using
    tendsto_catalanFiniteCentralMoment hi 2

/-! ### 2. Exact Gosper Telescoping of Shifted Moments ($k = 1, \dots, 6$) -/

private noncomputable def catalanB (i : ℕ) : ℝ :=
  2 * (4 : ℝ) ^ (-(i : ℤ)) * (((2 * i + 1)! : ℝ) / (i ! : ℝ) ^ 2)

private noncomputable def shiftedMoment (i k : ℕ) : ℝ :=
  ∑ m ∈ Finset.range i, ((i : ℝ) - (m : ℝ) + 2) ^ k * catalanLimitProb i (i + m)

private theorem shiftedMoment_def (i k : ℕ) :
    shiftedMoment i k =
      ∑ m ∈ Finset.range i, ((i : ℝ) - (m : ℝ) + 2) ^ k * catalanLimitProb i (i + m) := rfl

private noncomputable def gosperWeight (i m : ℕ) : ℝ :=
  ((i + m - 1)! : ℝ) / ((i ! : ℝ) * (m ! : ℝ) * (2 : ℝ) ^ (i + m - 1))

private theorem mul_gosperWeight_succ {i : ℕ} (hi : 1 ≤ i) (m : ℕ) :
    ((m + 1 : ℕ) : ℝ) * gosperWeight i (m + 1) =
      ((i : ℝ) + (m : ℝ)) / 2 * gosperWeight i m := by
  rw [gosperWeight, gosperWeight, show i + (m + 1) - 1 = (i + m - 1) + 1 by omega]
  have h2 : ((i + m - 1 + 1)! : ℝ) = ((i : ℝ) + (m : ℝ)) * ((i + m - 1)! : ℝ) := by
    rw [Nat.factorial_succ, show i + m - 1 + 1 = i + m by omega]; push_cast; ring
  rw [h2, Nat.factorial_succ, pow_succ]
  push_cast
  field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i),
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m), (by positivity : (m : ℝ) + 1 ≠ 0),
    (by positivity : (2 : ℝ) ^ (i + m - 1) ≠ 0)]

private theorem catalanLimitProb_add_eq_gosperWeight {i m : ℕ} (hi : 1 ≤ i) (hm : m < i) :
    catalanLimitProb i (i + m) =
      ((i : ℝ) - (m : ℝ)) * ((i : ℝ) - (m : ℝ) + 1) / 2 * gosperWeight i m := by
  rw [catalanLimitProb_add hi hm, gosperWeight]
  have hpow : (2 : ℝ) ^ (i + m) = (2 : ℝ) ^ (i + m - 1) * 2 := by
    rw [← pow_succ, show i + m - 1 + 1 = i + m by omega]
  rw [Nat.cast_add, Nat.cast_sub hm.le, Nat.cast_one, hpow]
  field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i),
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m), (by positivity : (2 : ℝ) ^ (i + m - 1) ≠ 0)]

private theorem gosperWeight_self {i : ℕ} (hi : 1 ≤ i) :
    (i : ℝ) * (2 * (2 * (i : ℝ) + 1)) * gosperWeight i i = catalanB i := by
  rw [gosperWeight, catalanB, show i + i - 1 = 2 * i - 1 by omega]
  have hfac : ((2 * i + 1)! : ℝ) = (2 * (i : ℝ) + 1) * (2 * (i : ℝ)) * ((2 * i - 1)! : ℝ) := by
    have hnat : (2 * i + 1)! = (2 * i + 1) * (2 * i) * (2 * i - 1)! := by
      rw [Nat.factorial_succ (2 * i), show (2 * i)! = (2 * i - 1 + 1)! by congr 1; omega,
        Nat.factorial_succ, show 2 * i - 1 + 1 = 2 * i by omega]
      ring
    exact_mod_cast hnat
  have hpow2 : (2 : ℝ) ^ (2 * i) = 2 * (2 : ℝ) ^ (2 * i - 1) := by
    rw [← pow_succ', show 2 * i - 1 + 1 = 2 * i by omega]
  have h4z : (4 : ℝ) ^ (-(i : ℤ)) = (2 * (2 : ℝ) ^ (2 * i - 1))⁻¹ := by
    rw [zpow_neg, zpow_natCast, show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, hpow2]
  rw [hfac, h4z]
  field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i),
    (by positivity : (2 : ℝ) ^ (2 * i - 1) ≠ 0)]

private theorem gosper_shiftedMoment {i k : ℕ} (hi : 1 ≤ i) (P Q : ℝ → ℝ) (R : ℝ → ℝ → ℝ)
    (hstep : ∀ x y : ℝ, (x + y) * R x (y + 1) - 2 * y * R x y =
      ((x - y + 2) ^ k - P x) * (x - y) * (x - y + 1))
    (hdiag : ∀ x : ℝ, R x x = 2 * (2 * x + 1) * Q x) :
    shiftedMoment i k = P (i : ℝ) + Q (i : ℝ) * catalanB i := by
  let F : ℕ → ℝ := fun m ↦ (m : ℝ) * R (i : ℝ) (m : ℝ) * gosperWeight i m
  have hdiff : ∀ m ∈ Finset.range i, F (m + 1) - F m =
      (((i : ℝ) - (m : ℝ) + 2) ^ k - P (i : ℝ)) * catalanLimitProb i (i + m) := by
    intro m hm
    have hmlt : m < i := Finset.mem_range.mp hm
    dsimp only [F]
    calc
      ((m + 1 : ℕ) : ℝ) * R (i : ℝ) ((m + 1 : ℕ) : ℝ) * gosperWeight i (m + 1) -
          (m : ℝ) * R (i : ℝ) (m : ℝ) * gosperWeight i m
          = R (i : ℝ) ((m : ℝ) + 1) * (((m + 1 : ℕ) : ℝ) * gosperWeight i (m + 1)) -
              (m : ℝ) * R (i : ℝ) (m : ℝ) * gosperWeight i m := by push_cast; ring
      _ = (((i : ℝ) + (m : ℝ)) * R (i : ℝ) ((m : ℝ) + 1) -
            2 * (m : ℝ) * R (i : ℝ) (m : ℝ)) / 2 * gosperWeight i m := by
            rw [mul_gosperWeight_succ hi m]; ring
      _ = (((i : ℝ) - (m : ℝ) + 2) ^ k - P (i : ℝ)) *
            (((i : ℝ) - (m : ℝ)) * ((i : ℝ) - (m : ℝ) + 1) / 2 * gosperWeight i m) := by
            rw [hstep]; ring
      _ = (((i : ℝ) - (m : ℝ) + 2) ^ k - P (i : ℝ)) * catalanLimitProb i (i + m) := by
            rw [catalanLimitProb_add_eq_gosperWeight hi hmlt]
  have htel : ∑ m ∈ Finset.range i, (F (m + 1) - F m) = F i - F 0 := Finset.sum_range_sub F i
  have hF0 : F 0 = 0 := by simp [F]
  have hFi : F i = Q (i : ℝ) * catalanB i := by
    dsimp only [F]; rw [hdiag, ← gosperWeight_self hi]; ring
  have hsum : ∑ m ∈ Finset.range i, (F (m + 1) - F m) = shiftedMoment i k - P (i : ℝ) := by
    rw [Finset.sum_congr rfl hdiff]
    simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum,
      sum_range_catalanLimitProb_add hi, mul_one, shiftedMoment_def]
  linarith

private theorem shiftedMoment_one {i : ℕ} (hi : 1 ≤ i) : shiftedMoment i 1 = catalanB i := by
  have h := gosper_shiftedMoment (k := 1) hi (fun _ ↦ 0) (fun _ ↦ 1)
    (fun x y ↦ x ^ 2 - 2 * x * y + 5 * x + y ^ 2 - y + 2) (fun _ _ ↦ by ring) (fun _ ↦ by ring)
  linarith

private theorem shiftedMoment_two {i : ℕ} (hi : 1 ≤ i) :
    shiftedMoment i 2 = 6 * ((i : ℝ) + 1) - catalanB i := by
  have h := gosper_shiftedMoment (k := 2) hi (fun x ↦ 6 * (x + 1)) (fun _ ↦ -1)
    (fun x y ↦ x ^ 3 - 3 * x ^ 2 * y + 2 * x ^ 2 + 3 * x * y ^ 2 - 4 * x * y - 3 * x -
      y ^ 3 + 2 * y ^ 2 - y - 2) (fun _ _ ↦ by ring) (fun _ ↦ by ring)
  linarith

private theorem shiftedMoment_three {i : ℕ} (hi : 1 ≤ i) :
    shiftedMoment i 3 = -18 * ((i : ℝ) + 1) + (8 * (i : ℝ) + 13) * catalanB i :=
  gosper_shiftedMoment (k := 3) hi (fun x ↦ -18 * (x + 1)) (fun x ↦ 8 * x + 13)
    (fun x y ↦ x ^ 4 - 4 * x ^ 3 * y + 11 * x ^ 3 + 6 * x ^ 2 * y ^ 2 - 25 * x ^ 2 * y +
      55 * x ^ 2 - 4 * x * y ^ 3 + 17 * x * y ^ 2 - 38 * x * y + 81 * x +
      y ^ 4 - 3 * y ^ 3 + 15 * y ^ 2 - 13 * y + 26) (fun _ _ ↦ by ring) (fun _ ↦ by ring)

private theorem shiftedMoment_four {i : ℕ} (hi : 1 ≤ i) :
    shiftedMoment i 4 =
      6 * ((i : ℝ) + 1) * (10 * (i : ℝ) + 27) + (-48 * (i : ℝ) - 73) * catalanB i :=
  gosper_shiftedMoment (k := 4) hi
    (fun x ↦ 6 * (x + 1) * (10 * x + 27)) (fun x ↦ -48 * x - 73)
    (fun x y ↦ x ^ 5 - 5 * x ^ 4 * y + 14 * x ^ 4 + 10 * x ^ 3 * y ^ 2 - 46 * x ^ 3 * y +
      8 * x ^ 3 - 10 * x ^ 2 * y ^ 3 + 54 * x ^ 2 * y ^ 2 - 42 * x ^ 2 * y - 228 * x ^ 2 +
      5 * x * y ^ 4 - 26 * x * y ^ 3 + 60 * x * y ^ 2 + 44 * x * y - 419 * x -
      y ^ 5 + 4 * y ^ 4 - 26 * y ^ 3 - 8 * y ^ 2 + 31 * y - 146)
    (fun _ _ ↦ by ring) (fun _ ↦ by ring)

private theorem shiftedMoment_five {i : ℕ} (hi : 1 ≤ i) :
    shiftedMoment i 5 =
      -30 * ((i : ℝ) + 1) * (20 * (i : ℝ) + 43) +
        (96 * (i : ℝ) ^ 2 + 584 * (i : ℝ) + 661) * catalanB i :=
  gosper_shiftedMoment (k := 5) hi
    (fun x ↦ -30 * (x + 1) * (20 * x + 43)) (fun x ↦ 96 * x ^ 2 + 584 * x + 661)
    (fun x y ↦ x ^ 6 - 6 * x ^ 5 * y + 17 * x ^ 5 + 15 * x ^ 4 * y ^ 2 - 73 * x ^ 4 * y +
      108 * x ^ 4 - 20 * x ^ 3 * y ^ 3 + 122 * x ^ 3 * y ^ 2 - 268 * x ^ 3 * y +
      886 * x ^ 3 + 15 * x ^ 2 * y ^ 4 - 98 * x ^ 2 * y ^ 3 + 252 * x ^ 2 * y ^ 2 -
      898 * x ^ 2 * y + 3379 * x ^ 2 - 6 * x * y ^ 5 + 37 * x * y ^ 4 - 132 * x * y ^ 3 +
      386 * x * y ^ 2 - 1246 * x * y + 4253 * x + y ^ 6 - 5 * y ^ 5 + 40 * y ^ 4 +
      10 * y ^ 3 + 395 * y ^ 2 - 441 * y + 1322) (fun _ _ ↦ by ring) (fun _ ↦ by ring)

private theorem shiftedMoment_six {i : ℕ} (hi : 1 ≤ i) :
    shiftedMoment i 6 =
      6 * ((i : ℝ) + 1) * (140 * (i : ℝ) ^ 2 + 1350 * (i : ℝ) + 2171) +
        (-1440 * (i : ℝ) ^ 2 - 6480 * (i : ℝ) - 6481) * catalanB i :=
  gosper_shiftedMoment (k := 6) hi
    (fun x ↦ 6 * (x + 1) * (140 * x ^ 2 + 1350 * x + 2171))
    (fun x ↦ -1440 * x ^ 2 - 6480 * x - 6481)
    (fun x y ↦ x ^ 7 - 7 * x ^ 6 * y + 20 * x ^ 6 + 21 * x ^ 5 * y ^ 2 - 106 * x ^ 5 * y +
      157 * x ^ 5 - 35 * x ^ 4 * y ^ 3 + 230 * x ^ 4 * y ^ 2 - 545 * x ^ 4 * y -
      270 * x ^ 4 + 35 * x ^ 3 * y ^ 4 - 260 * x ^ 3 * y ^ 3 + 750 * x ^ 3 * y ^ 2 -
      200 * x ^ 3 * y - 9705 * x ^ 3 - 21 * x ^ 2 * y ^ 5 + 160 * x ^ 2 * y ^ 4 -
      550 * x ^ 2 * y ^ 3 + 1200 * x ^ 2 * y ^ 2 + 5805 * x ^ 2 * y - 36228 * x ^ 2 +
      7 * x * y ^ 6 - 50 * x * y ^ 5 + 245 * x * y ^ 4 - 720 * x * y ^ 3 -
      935 * x * y ^ 2 + 10332 * x * y - 42775 * x - y ^ 7 + 6 * y ^ 6 - 57 * y ^ 5 -
      10 * y ^ 4 - 925 * y ^ 3 - 2904 * y ^ 2 + 3891 * y - 12962)
    (fun _ _ ↦ by ring) (fun _ ↦ by ring)

private theorem sum_Icc_catalanLimitProb_eq_range {i : ℕ} (hi : 1 ≤ i) (g : ℕ → ℝ) :
    ∑ r ∈ Finset.Icc i (2 * i - 1), g r * catalanLimitProb i r =
      ∑ m ∈ Finset.range i, g (i + m) * catalanLimitProb i (i + m) := by
  refine (Finset.sum_bij (fun m _ ↦ i + m) (fun m hm ↦ ?_) (fun a _ b _ h ↦ by omega)
    (fun r hr ↦ ?_) (fun _ _ ↦ rfl)).symm
  · have := Finset.mem_range.mp hm; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  · obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hr
    exact ⟨r - i, Finset.mem_range.mpr (by omega), by omega⟩

/-! ### 3. Proposition 3: Limiting Expectation, $O(i^{-7/2})$ Asymptotics, and Variance -/

/-- **Exact limiting expectation** of the occupant of cell `[1, i]` in a random standard Young
tableau of shape `(n, n)` (`1 ≤ i`), confirming Stanley's observation:
$$\lim_{n \to \infty} \mathbb{E}[T_{1,i}] = 2i + 2 - \frac{2 \cdot 4^{-i} (2i + 1)!}{(i!)^2}.$$ -/
theorem catalanLimitMean_eq {i : ℕ} (hi : 1 ≤ i) :
    catalanLimitMean i =
      2 * (i : ℝ) + 2 - 2 * (4 : ℝ) ^ (-(i : ℤ)) * (((2 * i + 1)! : ℝ) / (i ! : ℝ) ^ 2) := by
  rw [catalanLimitMean_def, sum_Icc_catalanLimitProb_eq_range hi]
  have hterm : ∀ m : ℕ, ((i + m : ℕ) : ℝ) * catalanLimitProb i (i + m) =
      (2 * (i : ℝ) + 2) * catalanLimitProb i (i + m) -
        ((i : ℝ) - (m : ℝ) + 2) ^ 1 * catalanLimitProb i (i + m) := fun m ↦ by push_cast; ring
  simp only [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, ← shiftedMoment_def,
    sum_range_catalanLimitProb_add hi, shiftedMoment_one hi, catalanB]
  ring

/-- Direct convergence of finite-$n$ expectations `catalanFiniteMean n i` (`1 ≤ i`) to the
closed-form formula $2i + 2 - \frac{2 \cdot 4^{-i} (2i + 1)!}{(i!)^2}$ as $n \to \infty$. -/
theorem tendsto_catalanFiniteMean_eq {i : ℕ} (hi : 1 ≤ i) :
    Tendsto (fun n : ℕ ↦ catalanFiniteMean n i) atTop
      (𝓝 (2 * (i : ℝ) + 2 -
        2 * (4 : ℝ) ^ (-(i : ℤ)) * (((2 * i + 1)! : ℝ) / (i ! : ℝ) ^ 2))) := by
  rw [← catalanLimitMean_eq hi]; exact tendsto_catalanFiniteMean hi

/-- **Asymptotic expansion of the limiting expectation** `catalanLimitMean i` to $O(i^{-7/2})$ as
$i \to \infty$:
$$\mu_i = 2i + 2 - \frac{4}{\sqrt{\pi}} i^{1/2} - \frac{3}{2\sqrt{\pi}} i^{-1/2}
  + \frac{7}{32\sqrt{\pi}} i^{-3/2} - \frac{9}{256\sqrt{\pi}} i^{-5/2} + O(i^{-7/2}).$$ -/
theorem isBigO_catalanLimitMean_asymptotics :
    (fun i : ℕ ↦ catalanLimitMean i -
        (2 * (i : ℝ) + 2 -
          4 / Real.sqrt Real.pi * (i : ℝ) ^ (1 / 2 : ℝ) -
          3 / (2 * Real.sqrt Real.pi) * (i : ℝ) ^ (-1 / 2 : ℝ) +
          7 / (32 * Real.sqrt Real.pi) * (i : ℝ) ^ (-3 / 2 : ℝ) -
          9 / (256 * Real.sqrt Real.pi) * (i : ℝ) ^ (-5 / 2 : ℝ)))
      =O[atTop] (fun i : ℕ ↦ (i : ℝ) ^ (-7 / 2 : ℝ)) := by
  refine Nat.isBigO_two_mul_succ_centralBinom_asymptotics.neg_left.congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_ge_atTop 1] with i hi
  rw [catalanLimitMean_eq hi, ← Nat.two_mul_succ_centralBinom_div_four_pow_eq i]; ring

private theorem catalanCentralMoment_eq_sum_range {i : ℕ} (hi : 1 ≤ i) (d : ℕ) :
    catalanLimitCentralMoment i d =
      ∑ m ∈ Finset.range i,
        (catalanB i - ((i : ℝ) - (m : ℝ) + 2)) ^ d * catalanLimitProb i (i + m) := by
  rw [catalanLimitCentralMoment_def, sum_Icc_catalanLimitProb_eq_range hi]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [catalanLimitMean_eq hi, ← catalanB]; push_cast; ring

private theorem catalanLimitVar_eq_catalanB {i : ℕ} (hi : 1 ≤ i) :
    catalanLimitVar i = -catalanB i ^ 2 - catalanB i + 6 * (i : ℝ) + 6 := by
  rw [← catalanLimitCentralMoment_two, catalanCentralMoment_eq_sum_range hi 2]
  have hterm : ∀ m : ℕ, (catalanB i - ((i : ℝ) - (m : ℝ) + 2)) ^ 2 * catalanLimitProb i (i + m) =
      catalanB i ^ 2 * catalanLimitProb i (i + m) -
        2 * catalanB i * (((i : ℝ) - (m : ℝ) + 2) ^ 1 * catalanLimitProb i (i + m)) +
        ((i : ℝ) - (m : ℝ) + 2) ^ 2 * catalanLimitProb i (i + m) := fun _ ↦ by ring
  simp only [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← shiftedMoment_def, sum_range_catalanLimitProb_add hi, shiftedMoment_one hi,
    shiftedMoment_two hi]
  ring

/-- **Exact limiting variance** of the occupant of cell `[1, i]` in a random standard Young
tableau of shape `(n, n)` (`1 ≤ i`):
$$\lim_{n \to \infty} \mathrm{Var}(T_{1,i}) =
  -\frac{4 \cdot 16^{-i} (2i + 1)!^2}{(i!)^4}
  - \frac{2 \cdot 4^{-i} (2i + 1)!}{(i!)^2} + 6i + 6.$$ -/
theorem catalanLimitVar_eq {i : ℕ} (hi : 1 ≤ i) :
    catalanLimitVar i =
      -4 * (16 : ℝ) ^ (-(i : ℤ)) * (((2 * i + 1)! : ℝ) ^ 2 / (i ! : ℝ) ^ 4) -
        2 * (4 : ℝ) ^ (-(i : ℤ)) * (((2 * i + 1)! : ℝ) / (i ! : ℝ) ^ 2) +
        6 * (i : ℝ) + 6 := by
  rw [catalanLimitVar_eq_catalanB hi, catalanB]
  have hzpow : ((4 : ℝ) ^ (-(i : ℤ))) ^ 2 = (16 : ℝ) ^ (-(i : ℤ)) := by
    rw [sq, ← mul_zpow]; norm_num
  have hsq : (2 * (4 : ℝ) ^ (-(i : ℤ)) * (((2 * i + 1)! : ℝ) / (i ! : ℝ) ^ 2)) ^ 2 =
      4 * (16 : ℝ) ^ (-(i : ℤ)) * (((2 * i + 1)! : ℝ) ^ 2 / (i ! : ℝ) ^ 4) := by
    rw [show (2 * (4 : ℝ) ^ (-(i : ℤ)) * (((2 * i + 1)! : ℝ) / (i ! : ℝ) ^ 2)) ^ 2 =
      4 * ((4 : ℝ) ^ (-(i : ℤ))) ^ 2 * (((2 * i + 1)! : ℝ) ^ 2 / (i ! : ℝ) ^ 4) by ring, hzpow]
  rw [hsq]; ring

/-- Direct convergence of finite-$n$ variances `catalanFiniteVar n i` (`1 ≤ i`) to the exact
closed-form variance formula as $n \to \infty$. -/
theorem tendsto_catalanFiniteVar_eq {i : ℕ} (hi : 1 ≤ i) :
    Tendsto (fun n : ℕ ↦ catalanFiniteVar n i) atTop
      (𝓝 (-4 * (16 : ℝ) ^ (-(i : ℤ)) * (((2 * i + 1)! : ℝ) ^ 2 / (i ! : ℝ) ^ 4) -
        2 * (4 : ℝ) ^ (-(i : ℤ)) * (((2 * i + 1)! : ℝ) / (i ! : ℝ) ^ 2) +
        6 * (i : ℝ) + 6)) := by
  rw [← catalanLimitVar_eq hi]; exact tendsto_catalanFiniteVar hi

/-- At `i = 1` (cell `[1, 1]`, which always has occupant `1`), `catalanLimitMean 1 = 1` and
`catalanLimitVar 1 = 0`. -/
theorem catalanLimitVar_one : catalanLimitMean 1 = 1 ∧ catalanLimitVar 1 = 0 := by
  refine ⟨by rw [catalanLimitMean_eq le_rfl]; norm_num [Nat.factorial],
    by rw [catalanLimitVar_eq le_rfl]; norm_num [Nat.factorial]⟩

/-- For `i ≥ 2`, `catalanLimitVar i` is strictly positive (since `catalanLimitProb i` assigns
strictly positive probability to both `i` and `i + 1`). -/
theorem catalanLimitVar_pos {i : ℕ} (hi : 2 ≤ i) : 0 < catalanLimitVar i := by
  rw [catalanLimitVar_def]
  have hi1 : 1 ≤ i := by omega
  have hmem0 : i ∈ Finset.Icc i (2 * i - 1) := Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
  have hmem1 : i + 1 ∈ Finset.Icc i (2 * i - 1) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hnonneg : ∀ r ∈ Finset.Icc i (2 * i - 1),
      0 ≤ ((r : ℝ) - catalanLimitMean i) ^ 2 * catalanLimitProb i r :=
    fun r _ ↦ mul_nonneg (sq_nonneg _) (catalanLimitProb_nonneg i r)
  by_cases hμ : (i : ℝ) = catalanLimitMean i
  · have hpos1 : 0 < (((i + 1 : ℕ) : ℝ) - catalanLimitMean i) ^ 2 *
        catalanLimitProb i (i + 1) := by
      rw [show ((i + 1 : ℕ) : ℝ) - catalanLimitMean i = 1 by push_cast; linarith, one_pow, one_mul]
      exact catalanLimitProb_pos hi1 hmem1
    exact lt_of_lt_of_le hpos1 (Finset.single_le_sum hnonneg hmem1)
  · exact lt_of_lt_of_le
      (mul_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hμ)) (catalanLimitProb_pos hi1 hmem0))
      (Finset.single_le_sum hnonneg hmem0)

/-! ### 4. Closed-Form Central Moments ($d = 3, 4, 5, 6$) and Meta-Limiting Standardized Moments -/

/-- Exact closed-form third central moment of `catalanLimitProb i` for `1 ≤ i`. -/
theorem catalanLimitCentralMoment_three_eq {i : ℕ} (hi : 1 ≤ i) :
    let b : ℝ := 2 * (4 : ℝ) ^ (-(i : ℤ)) * (((2 * i + 1)! : ℝ) / (i ! : ℝ) ^ 2)
    catalanLimitCentralMoment i 3 =
      -2 * b ^ 3 - 3 * b ^ 2 + 10 * b * (i : ℝ) + 5 * b + 18 * (i : ℝ) + 18 := by
  dsimp only; rw [← catalanB, catalanCentralMoment_eq_sum_range hi 3]
  have hterm : ∀ m : ℕ, (catalanB i - ((i : ℝ) - (m : ℝ) + 2)) ^ 3 * catalanLimitProb i (i + m) =
      catalanB i ^ 3 * catalanLimitProb i (i + m) -
        3 * catalanB i ^ 2 * (((i : ℝ) - (m : ℝ) + 2) ^ 1 * catalanLimitProb i (i + m)) +
        3 * catalanB i * (((i : ℝ) - (m : ℝ) + 2) ^ 2 * catalanLimitProb i (i + m)) -
        ((i : ℝ) - (m : ℝ) + 2) ^ 3 * catalanLimitProb i (i + m) := fun _ ↦ by ring
  simp only [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← shiftedMoment_def, sum_range_catalanLimitProb_add hi, shiftedMoment_one hi,
    shiftedMoment_two hi, shiftedMoment_three hi]
  ring

/-- Exact closed-form fourth central moment of `catalanLimitProb i` for `1 ≤ i`. -/
theorem catalanLimitCentralMoment_four_eq {i : ℕ} (hi : 1 ≤ i) :
    let b : ℝ := 2 * (4 : ℝ) ^ (-(i : ℤ)) * (((2 * i + 1)! : ℝ) / (i ! : ℝ) ^ 2)
    catalanLimitCentralMoment i 4 =
      -3 * b ^ 4 - 6 * b ^ 3 + 4 * b ^ 2 * (i : ℝ) - 16 * b ^ 2 + 24 * b * (i : ℝ) - b +
        60 * (i : ℝ) ^ 2 + 222 * (i : ℝ) + 162 := by
  dsimp only; rw [← catalanB, catalanCentralMoment_eq_sum_range hi 4]
  have hterm : ∀ m : ℕ, (catalanB i - ((i : ℝ) - (m : ℝ) + 2)) ^ 4 * catalanLimitProb i (i + m) =
      catalanB i ^ 4 * catalanLimitProb i (i + m) -
        4 * catalanB i ^ 3 * (((i : ℝ) - (m : ℝ) + 2) ^ 1 * catalanLimitProb i (i + m)) +
        6 * catalanB i ^ 2 * (((i : ℝ) - (m : ℝ) + 2) ^ 2 * catalanLimitProb i (i + m)) -
        4 * catalanB i * (((i : ℝ) - (m : ℝ) + 2) ^ 3 * catalanLimitProb i (i + m)) +
        ((i : ℝ) - (m : ℝ) + 2) ^ 4 * catalanLimitProb i (i + m) := fun _ ↦ by ring
  simp only [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← shiftedMoment_def, sum_range_catalanLimitProb_add hi, shiftedMoment_one hi,
    shiftedMoment_two hi, shiftedMoment_three hi, shiftedMoment_four hi]
  ring

/-- Exact closed-form fifth central moment of `catalanLimitProb i` for `1 ≤ i`. -/
theorem catalanLimitCentralMoment_five_eq {i : ℕ} (hi : 1 ≤ i) :
    let b : ℝ := 2 * (4 : ℝ) ^ (-(i : ℤ)) * (((2 * i + 1)! : ℝ) / (i ! : ℝ) ^ 2)
    catalanLimitCentralMoment i 5 =
      -4 * b ^ 5 - 10 * b ^ 4 - 20 * b ^ 3 * (i : ℝ) - 70 * b ^ 3 -
        60 * b ^ 2 * (i : ℝ) - 185 * b ^ 2 + 204 * b * (i : ℝ) ^ 2 + 526 * b * (i : ℝ) +
        149 * b + 600 * (i : ℝ) ^ 2 + 1890 * (i : ℝ) + 1290 := by
  dsimp only; rw [← catalanB, catalanCentralMoment_eq_sum_range hi 5]
  have hterm : ∀ m : ℕ, (catalanB i - ((i : ℝ) - (m : ℝ) + 2)) ^ 5 * catalanLimitProb i (i + m) =
      catalanB i ^ 5 * catalanLimitProb i (i + m) -
        5 * catalanB i ^ 4 * (((i : ℝ) - (m : ℝ) + 2) ^ 1 * catalanLimitProb i (i + m)) +
        10 * catalanB i ^ 3 * (((i : ℝ) - (m : ℝ) + 2) ^ 2 * catalanLimitProb i (i + m)) -
        10 * catalanB i ^ 2 * (((i : ℝ) - (m : ℝ) + 2) ^ 3 * catalanLimitProb i (i + m)) +
        5 * catalanB i * (((i : ℝ) - (m : ℝ) + 2) ^ 4 * catalanLimitProb i (i + m)) -
        ((i : ℝ) - (m : ℝ) + 2) ^ 5 * catalanLimitProb i (i + m) := fun _ ↦ by ring
  simp only [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← shiftedMoment_def, sum_range_catalanLimitProb_add hi, shiftedMoment_one hi,
    shiftedMoment_two hi, shiftedMoment_three hi, shiftedMoment_four hi, shiftedMoment_five hi]
  ring

/-- Exact closed-form sixth central moment of `catalanLimitProb i` for `1 ≤ i`. -/
theorem catalanLimitCentralMoment_six_eq {i : ℕ} (hi : 1 ≤ i) :
    let b : ℝ := 2 * (4 : ℝ) ^ (-(i : ℤ)) * (((2 * i + 1)! : ℝ) / (i ! : ℝ) ^ 2)
    catalanLimitCentralMoment i 6 =
      -5 * b ^ 6 - 15 * b ^ 5 - 70 * b ^ 4 * (i : ℝ) - 170 * b ^ 4 -
        360 * b ^ 3 * (i : ℝ) - 735 * b ^ 3 + 324 * b ^ 2 * (i : ℝ) ^ 2 -
        174 * b ^ 2 * (i : ℝ) - 1536 * b ^ 2 + 2160 * b * (i : ℝ) ^ 2 +
        4860 * b * (i : ℝ) + 1259 * b + 840 * (i : ℝ) ^ 3 + 8940 * (i : ℝ) ^ 2 +
        21126 * (i : ℝ) + 13026 := by
  dsimp only; rw [← catalanB, catalanCentralMoment_eq_sum_range hi 6]
  have hterm : ∀ m : ℕ, (catalanB i - ((i : ℝ) - (m : ℝ) + 2)) ^ 6 * catalanLimitProb i (i + m) =
      catalanB i ^ 6 * catalanLimitProb i (i + m) -
        6 * catalanB i ^ 5 * (((i : ℝ) - (m : ℝ) + 2) ^ 1 * catalanLimitProb i (i + m)) +
        15 * catalanB i ^ 4 * (((i : ℝ) - (m : ℝ) + 2) ^ 2 * catalanLimitProb i (i + m)) -
        20 * catalanB i ^ 3 * (((i : ℝ) - (m : ℝ) + 2) ^ 3 * catalanLimitProb i (i + m)) +
        15 * catalanB i ^ 2 * (((i : ℝ) - (m : ℝ) + 2) ^ 4 * catalanLimitProb i (i + m)) -
        6 * catalanB i * (((i : ℝ) - (m : ℝ) + 2) ^ 5 * catalanLimitProb i (i + m)) +
        ((i : ℝ) - (m : ℝ) + 2) ^ 6 * catalanLimitProb i (i + m) := fun _ ↦ by ring
  simp only [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← shiftedMoment_def, sum_range_catalanLimitProb_add hi, shiftedMoment_one hi,
    shiftedMoment_two hi, shiftedMoment_three hi, shiftedMoment_four hi, shiftedMoment_five hi,
    shiftedMoment_six hi]
  ring

private theorem tendsto_inv_sqrt_nat :
    Tendsto (fun i : ℕ ↦ 1 / Real.sqrt (i : ℝ)) atTop (𝓝 0) := by
  have h := tendsto_one_div_atTop_nhds_zero_nat.sqrt
  rw [Real.sqrt_zero] at h
  exact h.congr fun i ↦ by rw [Real.sqrt_div zero_le_one, Real.sqrt_one]

private theorem tendsto_catalanB_div_sqrt :
    Tendsto (fun i : ℕ ↦ catalanB i / Real.sqrt (i : ℝ)) atTop (𝓝 (4 / Real.sqrt Real.pi)) := by
  have h1 : Tendsto
      (fun i : ℕ ↦ (2 / Real.sqrt Real.pi) * (2 + 1 / (i : ℝ)) * i.centralBinomNorm)
      atTop (𝓝 ((2 / Real.sqrt Real.pi) * (2 + 0) * 1)) :=
    (tendsto_const_nhds.mul (tendsto_const_nhds.add tendsto_one_div_atTop_nhds_zero_nat)).mul
      Nat.tendsto_centralBinomNorm
  rw [show (2 / Real.sqrt Real.pi) * (2 + 0) * 1 = 4 / Real.sqrt Real.pi by ring] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with i hi
  have hi_pos : (0 : ℝ) < (i : ℝ) := Nat.cast_pos.mpr (by omega)
  have hpi_pos : (0 : ℝ) < Real.pi := Real.pi_pos
  rw [catalanB, ← Nat.two_mul_succ_centralBinom_div_four_pow_eq i, Nat.centralBinomNorm_def,
    Real.sqrt_mul hpi_pos.le]
  field_simp [hi_pos.ne', (Real.sqrt_pos.mpr hpi_pos).ne', (Real.sqrt_pos.mpr hi_pos).ne',
    (by positivity : (4 : ℝ) ^ i ≠ 0)]
  rw [Real.sq_sqrt hi_pos.le]; ring

private theorem tendsto_poly_uv (P : ℝ → ℝ → ℝ)
    (hcont : Continuous fun p : ℝ × ℝ ↦ P p.1 p.2) :
    Tendsto (fun i : ℕ ↦ P (catalanB i / Real.sqrt (i : ℝ)) (1 / Real.sqrt (i : ℝ)))
      atTop (𝓝 (P (4 / Real.sqrt Real.pi) 0)) :=
  (hcont.tendsto (4 / Real.sqrt Real.pi, 0)).comp
    (tendsto_catalanB_div_sqrt.prodMk_nhds tendsto_inv_sqrt_nat)

private theorem three_mul_pi_sub_eight_pos : 0 < 3 * Real.pi - 8 := by linarith [Real.pi_gt_three]

private theorem tendsto_catalanLimitVar_div_nat :
    Tendsto (fun i : ℕ ↦ catalanLimitVar i / (i : ℝ))
      atTop (𝓝 (2 * (3 * Real.pi - 8) / Real.pi)) := by
  have hlim := tendsto_poly_uv (fun u v ↦ -u ^ 2 - u * v + 6 * v ^ 2 + 6) (by fun_prop)
  have hval : -(4 / Real.sqrt Real.pi) ^ 2 - (4 / Real.sqrt Real.pi) * 0 + 6 * 0 ^ 2 + 6 =
      2 * (3 * Real.pi - 8) / Real.pi := by
    have hpi_pos : (0 : ℝ) < Real.pi := Real.pi_pos
    field_simp [(Real.sqrt_pos.mpr hpi_pos).ne', hpi_pos.ne']
    rw [Real.sq_sqrt hpi_pos.le]; ring
  rw [hval] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with i hi
  have hi_pos : (0 : ℝ) < (i : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [catalanLimitVar_eq_catalanB hi]
  field_simp [hi_pos.ne', (Real.sqrt_pos.mpr hi_pos).ne']
  rw [Real.sq_sqrt hi_pos.le]; ring

private theorem rpow_half_mul_odd (x : ℝ) (hx : 0 ≤ x) (k : ℕ) :
    x ^ (((2 * k + 1 : ℕ) : ℝ) / 2) = x ^ k * Real.sqrt x := by
  have hexp : ((2 * k + 1 : ℕ) : ℝ) / 2 = (k : ℝ) + (1 / 2 : ℝ) := by push_cast; ring
  rcases eq_or_lt_of_le hx with rfl | hpos
  · rw [Real.sqrt_zero, mul_zero, Real.zero_rpow]; positivity
  · rw [hexp, Real.rpow_add hpos, Real.rpow_natCast, Real.sqrt_eq_rpow]

private theorem tendsto_standardized_odd (k : ℕ) (P : ℝ → ℝ → ℝ)
    (hcont : Continuous fun p : ℝ × ℝ ↦ P p.1 p.2)
    (heq : ∀ {i : ℕ}, 1 ≤ i →
      catalanLimitCentralMoment i (2 * k + 1) / Real.sqrt (i : ℝ) ^ (2 * k + 1) =
        P (catalanB i / Real.sqrt (i : ℝ)) (1 / Real.sqrt (i : ℝ)))
    {N : ℝ}
    (hval : P (4 / Real.sqrt Real.pi) 0 * (Real.pi ^ k * Real.sqrt Real.pi) =
      N * ((2 : ℝ) ^ k * 2)) :
    Tendsto
      (fun i : ℕ ↦
        catalanLimitCentralMoment i (2 * k + 1) /
          catalanLimitVar i ^ (((2 * k + 1 : ℕ) : ℝ) / 2))
      atTop (𝓝 (N * Real.sqrt 2 / (3 * Real.pi - 8) ^ (((2 * k + 1 : ℕ) : ℝ) / 2))) := by
  have hnum_ev :
      (fun i : ℕ ↦ P (catalanB i / Real.sqrt (i : ℝ)) (1 / Real.sqrt (i : ℝ))) =ᶠ[atTop]
        fun i : ℕ ↦
          catalanLimitCentralMoment i (2 * k + 1) / Real.sqrt (i : ℝ) ^ (2 * k + 1) := by
    filter_upwards [eventually_ge_atTop 1] with i hi; exact (heq hi).symm
  have hnum := (tendsto_poly_uv P hcont).congr' hnum_ev
  have h3p8_pos : 0 < 3 * Real.pi - 8 := three_mul_pi_sub_eight_pos
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hvlim_pos : 0 < 2 * (3 * Real.pi - 8) / Real.pi := by positivity
  let e : ℝ := ((2 * k + 1 : ℕ) : ℝ) / 2
  have hden := tendsto_catalanLimitVar_div_nat.rpow
    (tendsto_const_nhds (x := e)) (Or.inl hvlim_pos.ne')
  have hquot := hnum.div hden (Real.rpow_pos_of_pos hvlim_pos e).ne'
  have hlim_eq : P (4 / Real.sqrt Real.pi) 0 / (2 * (3 * Real.pi - 8) / Real.pi) ^ e =
      N * Real.sqrt 2 / (3 * Real.pi - 8) ^ e := by
    have hsqrt_pi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr hpi_pos
    have hsqrt2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    have hrpow_pos : 0 < (3 * Real.pi - 8) ^ e := Real.rpow_pos_of_pos h3p8_pos _
    have h2 : (2 : ℝ) = Real.sqrt 2 ^ 2 := (Real.sq_sqrt (by norm_num)).symm
    dsimp only [e] at hrpow_pos ⊢
    rw [Real.div_rpow (by positivity) hpi_pos.le, Real.mul_rpow (by norm_num) h3p8_pos.le,
      rpow_half_mul_odd 2 (by norm_num) k, rpow_half_mul_odd Real.pi hpi_pos.le k]
    field_simp [hsqrt_pi.ne', hpi_pos.ne', hsqrt2.ne', hrpow_pos.ne']
    linear_combination hval + N * (2 : ℝ) ^ k * h2
  rw [hlim_eq] at hquot
  refine hquot.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with i hi
  dsimp only [Pi.div_apply]
  have hi_pos : (0 : ℝ) < (i : ℝ) := Nat.cast_pos.mpr (by omega)
  have hv_pos : 0 < catalanLimitVar i := catalanLimitVar_pos hi
  have hs_pow : Real.sqrt (i : ℝ) ^ (2 * k + 1) = (i : ℝ) ^ e := by
    dsimp only [e]
    rw [rpow_half_mul_odd (i : ℝ) hi_pos.le k, pow_add, pow_one, pow_mul, Real.sq_sqrt hi_pos.le]
  rw [hs_pow, Real.div_rpow hv_pos.le hi_pos.le]
  field_simp [(Real.rpow_pos_of_pos hi_pos e).ne', (Real.rpow_pos_of_pos hv_pos e).ne']
  rfl

private theorem tendsto_standardized_even (k : ℕ) (P : ℝ → ℝ → ℝ)
    (hcont : Continuous fun p : ℝ × ℝ ↦ P p.1 p.2)
    (heq : ∀ {i : ℕ}, 1 ≤ i →
      catalanLimitCentralMoment i (2 * k) / (i : ℝ) ^ k =
        P (catalanB i / Real.sqrt (i : ℝ)) (1 / Real.sqrt (i : ℝ)))
    {N : ℝ}
    (hval : P (4 / Real.sqrt Real.pi) 0 * Real.pi ^ k = N * (2 : ℝ) ^ k) :
    Tendsto (fun i : ℕ ↦ catalanLimitCentralMoment i (2 * k) / catalanLimitVar i ^ k)
      atTop (𝓝 (N / (3 * Real.pi - 8) ^ k)) := by
  have hnum_ev :
      (fun i : ℕ ↦ P (catalanB i / Real.sqrt (i : ℝ)) (1 / Real.sqrt (i : ℝ))) =ᶠ[atTop]
        fun i : ℕ ↦ catalanLimitCentralMoment i (2 * k) / (i : ℝ) ^ k := by
    filter_upwards [eventually_ge_atTop 1] with i hi; exact (heq hi).symm
  have hnum := (tendsto_poly_uv P hcont).congr' hnum_ev
  have h3p8_pos : 0 < 3 * Real.pi - 8 := three_mul_pi_sub_eight_pos
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hvlim_pos : 0 < 2 * (3 * Real.pi - 8) / Real.pi := by positivity
  have hquot := hnum.div (tendsto_catalanLimitVar_div_nat.pow k) (pow_ne_zero k hvlim_pos.ne')
  have hlim_eq : P (4 / Real.sqrt Real.pi) 0 / (2 * (3 * Real.pi - 8) / Real.pi) ^ k =
      N / (3 * Real.pi - 8) ^ k := by
    rw [div_pow, mul_pow]
    field_simp [hpi_pos.ne', h3p8_pos.ne']
    linear_combination hval
  rw [hlim_eq] at hquot
  refine hquot.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with i hi
  dsimp only [Pi.div_apply, Pi.pow_apply]
  have hi_pos : (0 : ℝ) < (i : ℝ) := Nat.cast_pos.mpr (by omega)
  have hv_pos : 0 < catalanLimitVar i := catalanLimitVar_pos hi
  rw [div_pow]; field_simp [hi_pos.ne', hv_pos.ne']

/-- **Meta-limiting skewness** of the first-row occupant distribution on the Catalan poset as
$i \to \infty$:
$$\lim_{i \to \infty} \frac{\mu_{3, i}}{\sigma_i^{3/2}}
  = \frac{2 (5\pi - 16) \sqrt{2}}{(3\pi - 8)^{3/2}}.$$ -/
theorem tendsto_catalanLimitSkewness :
    Tendsto (fun i : ℕ ↦ catalanLimitCentralMoment i 3 / catalanLimitVar i ^ (3 / 2 : ℝ))
      atTop (𝓝 (2 * (5 * Real.pi - 16) * Real.sqrt 2 / (3 * Real.pi - 8) ^ (3 / 2 : ℝ))) := by
  have h := tendsto_standardized_odd 1
    (fun u v ↦ -2 * u ^ 3 - 3 * u ^ 2 * v + 5 * u * v ^ 2 + 10 * u + 18 * v ^ 3 + 18 * v)
    (by fun_prop)
    (fun {i} hi ↦ by
      have hi_pos : (0 : ℝ) < (i : ℝ) := Nat.cast_pos.mpr (by omega)
      have h3 := catalanLimitCentralMoment_three_eq hi
      dsimp only at h3 ⊢; rw [← catalanB] at h3; rw [h3]
      field_simp [(Real.sqrt_pos.mpr hi_pos).ne']; rw [Real.sq_sqrt hi_pos.le]; ring)
    (N := 2 * (5 * Real.pi - 16))
    (by
      have hpi_pos : 0 < Real.pi := Real.pi_pos
      field_simp [(Real.sqrt_pos.mpr hpi_pos).ne']
      rw [Real.sq_sqrt hpi_pos.le]; ring)
  simpa [show ((2 * 1 + 1 : ℕ) : ℝ) / 2 = (3 / 2 : ℝ) by norm_num] using h

/-- **Meta-limiting kurtosis** of the first-row occupant distribution on the Catalan poset as
$i \to \infty$:
$$\lim_{i \to \infty} \frac{\mu_{4, i}}{\sigma_i^2}
  = \frac{15\pi^2 + 16\pi - 192}{(3\pi - 8)^2}.$$ -/
theorem tendsto_catalanLimitKurtosis :
    Tendsto (fun i : ℕ ↦ catalanLimitCentralMoment i 4 / catalanLimitVar i ^ 2)
      atTop (𝓝 ((15 * Real.pi ^ 2 + 16 * Real.pi - 192) / (3 * Real.pi - 8) ^ 2)) := by
  exact tendsto_standardized_even 2
    (fun u v ↦ -3 * u ^ 4 - 6 * u ^ 3 * v - 16 * u ^ 2 * v ^ 2 + 4 * u ^ 2 -
      u * v ^ 3 + 24 * u * v + 162 * v ^ 4 + 222 * v ^ 2 + 60)
    (by fun_prop)
    (fun {i} hi ↦ by
      have hi_pos : (0 : ℝ) < (i : ℝ) := Nat.cast_pos.mpr (by omega)
      have h4 := catalanLimitCentralMoment_four_eq hi
      dsimp only at h4 ⊢; rw [← catalanB] at h4; rw [h4]
      field_simp [hi_pos.ne', (Real.sqrt_pos.mpr hi_pos).ne']
      rw [show Real.sqrt (i : ℝ) ^ 4 = (Real.sqrt (i : ℝ) ^ 2) ^ 2 by ring,
        Real.sq_sqrt hi_pos.le]; ring)
    (by
      have hpi_pos : 0 < Real.pi := Real.pi_pos
      field_simp [(Real.sqrt_pos.mpr hpi_pos).ne']
      rw [show Real.sqrt Real.pi ^ 4 = (Real.sqrt Real.pi ^ 2) ^ 2 by ring,
        Real.sq_sqrt hpi_pos.le]; ring)

/-- **Meta-limiting scaled fifth moment** of the first-row occupant distribution on the Catalan
poset as $i \to \infty$:
$$\lim_{i \to \infty} \frac{\mu_{5, i}}{\sigma_i^{5/2}}
  = \frac{2 (51\pi^2 - 80\pi - 256) \sqrt{2}}{(3\pi - 8)^{5/2}}.$$ -/
theorem tendsto_catalanLimitScaledFifthMoment :
    Tendsto (fun i : ℕ ↦ catalanLimitCentralMoment i 5 / catalanLimitVar i ^ (5 / 2 : ℝ))
      atTop
      (𝓝 (2 * (51 * Real.pi ^ 2 - 80 * Real.pi - 256) * Real.sqrt 2 /
        (3 * Real.pi - 8) ^ (5 / 2 : ℝ))) := by
  have h := tendsto_standardized_odd 2
    (fun u v ↦ -4 * u ^ 5 - 10 * u ^ 4 * v - 70 * u ^ 3 * v ^ 2 - 20 * u ^ 3 -
      185 * u ^ 2 * v ^ 3 - 60 * u ^ 2 * v + 149 * u * v ^ 4 + 526 * u * v ^ 2 +
      204 * u + 1290 * v ^ 5 + 1890 * v ^ 3 + 600 * v)
    (by fun_prop)
    (fun {i} hi ↦ by
      have hi_pos : (0 : ℝ) < (i : ℝ) := Nat.cast_pos.mpr (by omega)
      have h5 := catalanLimitCentralMoment_five_eq hi
      dsimp only at h5 ⊢; rw [← catalanB] at h5; rw [h5]
      field_simp [(Real.sqrt_pos.mpr hi_pos).ne']
      rw [show Real.sqrt (i : ℝ) ^ 4 = (Real.sqrt (i : ℝ) ^ 2) ^ 2 by ring,
        Real.sq_sqrt hi_pos.le]; ring)
    (N := 2 * (51 * Real.pi ^ 2 - 80 * Real.pi - 256))
    (by
      have hpi_pos : 0 < Real.pi := Real.pi_pos
      field_simp [(Real.sqrt_pos.mpr hpi_pos).ne']
      rw [show Real.sqrt Real.pi ^ 4 = (Real.sqrt Real.pi ^ 2) ^ 2 by ring,
        Real.sq_sqrt hpi_pos.le]; ring)
  simpa [show ((2 * 2 + 1 : ℕ) : ℝ) / 2 = (5 / 2 : ℝ) by norm_num] using h

/-- **Meta-limiting scaled sixth moment** of the first-row occupant distribution on the Catalan
poset as $i \to \infty$:
$$\lim_{i \to \infty} \frac{\mu_{6, i}}{\sigma_i^3}
  = \frac{105\pi^3 + 648\pi^2 - 2240\pi - 2560}{(3\pi - 8)^3}.$$ -/
theorem tendsto_catalanLimitScaledSixthMoment :
    Tendsto (fun i : ℕ ↦ catalanLimitCentralMoment i 6 / catalanLimitVar i ^ 3)
      atTop
      (𝓝 ((105 * Real.pi ^ 3 + 648 * Real.pi ^ 2 - 2240 * Real.pi - 2560) /
        (3 * Real.pi - 8) ^ 3)) := by
  exact tendsto_standardized_even 3
    (fun u v ↦ -5 * u ^ 6 - 15 * u ^ 5 * v - 170 * u ^ 4 * v ^ 2 - 70 * u ^ 4 -
      735 * u ^ 3 * v ^ 3 - 360 * u ^ 3 * v - 1536 * u ^ 2 * v ^ 4 - 174 * u ^ 2 * v ^ 2 +
      324 * u ^ 2 + 1259 * u * v ^ 5 + 4860 * u * v ^ 3 + 2160 * u * v + 13026 * v ^ 6 +
      21126 * v ^ 4 + 8940 * v ^ 2 + 840)
    (by fun_prop)
    (fun {i} hi ↦ by
      have hi_pos : (0 : ℝ) < (i : ℝ) := Nat.cast_pos.mpr (by omega)
      have h6 := catalanLimitCentralMoment_six_eq hi
      dsimp only at h6 ⊢; rw [← catalanB] at h6; rw [h6]
      field_simp [hi_pos.ne', (Real.sqrt_pos.mpr hi_pos).ne']
      rw [show Real.sqrt (i : ℝ) ^ 6 = (Real.sqrt (i : ℝ) ^ 2) ^ 3 by ring,
        show Real.sqrt (i : ℝ) ^ 4 = (Real.sqrt (i : ℝ) ^ 2) ^ 2 by ring,
        Real.sq_sqrt hi_pos.le]; ring)
    (by
      have hpi_pos : 0 < Real.pi := Real.pi_pos
      field_simp [(Real.sqrt_pos.mpr hpi_pos).ne']
      rw [show Real.sqrt Real.pi ^ 6 = (Real.sqrt Real.pi ^ 2) ^ 3 by ring,
        show Real.sqrt Real.pi ^ 4 = (Real.sqrt Real.pi ^ 2) ^ 2 by ring,
        Real.sq_sqrt hpi_pos.le]; ring)

end Papers.arxiv_2303_17023
