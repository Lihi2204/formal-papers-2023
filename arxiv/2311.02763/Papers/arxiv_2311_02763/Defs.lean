module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bruce Levin, Erik Learned-Miller,
   "Log-Concavity of Multinomial Likelihood Functions Under Interval Censoring Constraints on
   Frequencies or Their Partial Sums", arXiv:2311.02763, https://arxiv.org/abs/2311.02763.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.MatroidHodge.LorentzianLogConcave
public import Mathlib.Analysis.Convex.StdSimplex
public import TauCeti.Probability.Distributions.Multinomial.Basic

/-!
# Interval-Censored Multinomial Sample Spaces and Likelihood Functions

Foundational definitions and algebraic-probabilistic bridges for Section 2 of Bruce Levin and
Erik Learned-Miller, *Log-Concavity of Multinomial Likelihood Functions Under Interval Censoring
Constraints on Frequencies or Their Partial Sums* (`arXiv:2311.02763v1`).

## Main declarations

- `Papers.arxiv_2311_02763.discreteSimplex`, `Papers.arxiv_2311_02763.mem_discreteSimplex`:
  the discrete simplex $\Omega_{m,n} = \{x \in \{0,\dots,n\}^m : x_1 + \cdots + x_m = n\}$.
- `Papers.arxiv_2311_02763.IsRectBounds`, `Papers.arxiv_2311_02763.rectFinset`,
  `Papers.arxiv_2311_02763.rectFinset_eq_piFinset_inter`:
  rectangular frequency constraints $0 \le l_j \le u_j \le n$ and rectangular subsets
  $R_{m,n}(l, u) = (R_1 \times \cdots \times R_m) \cap \Omega_{m,n}$.
- `Papers.arxiv_2311_02763.partialSum`, `Papers.arxiv_2311_02763.IsPartialSumBounds`,
  `Papers.arxiv_2311_02763.partialSumFinset`,
  `Papers.arxiv_2311_02763.partialSumFinset_nonempty`:
  cumulative partial sums $S_k(x) = x_1 + \cdots + x_k$, monotone partial-sum bounds, and partial
  sum rectangles $W_{m,n}(l, u) = \{x \in \Omega_{m,n} : l_k \le S_k(x) \le u_k\}$.
- `Papers.arxiv_2311_02763.toFinsuppFinset`,
  `Papers.arxiv_2311_02763.isMConvex_toFinsuppFinset_iff`:
  bijective transport from count-vector subsets of `Fin m → ℕ` to `Fin m →₀ ℕ` for `IsMConvex`.
- `Papers.arxiv_2311_02763.censoredLikelihood`,
  `Papers.arxiv_2311_02763.censoredLikelihoodPoly`,
  `Papers.arxiv_2311_02763.censoredLikelihood_eq_eval_poly`,
  `Papers.arxiv_2311_02763.censoredLikelihood_rectFinset_eq_pi_sum`,
  `Papers.arxiv_2311_02763.censoredLikelihoodPoly_eq_factorial_smul_expGenPoly`:
  the multinomial event likelihood $L(p \mid C) = P[X \in C \mid p]$ under
  `TauCeti.Probability.multinomialMeasure`, its homogeneous degree-$n$ generating polynomial
  $\sum_{x \in C} \binom{n}{x} w^x$, its iterated interval expansion for rectangles, and its
  identification with $n! \cdot \mathrm{expGenPoly}(C)$.

## Source correspondence

- `main.tex` (Section 2, lines 4–23):
  - Discrete and continuous simplices $\Omega_{m,n}$ and $\Delta_m$ (lines 5–9):
    `discreteSimplex`, `weightsReal`, `stdSimplexOfReal`, `stdSimplexToReal`.
  - Rectangular subsets $R_{m,n}(l, u)$ and `\label{eq:likelihood}` (lines 9–15):
    `IsRectBounds`, `rectFinset`, `rectFinset_eq_piFinset_inter`, `censoredLikelihood_eq_sum`,
    `censoredLikelihood_rectFinset_eq_pi_sum`.
  - Partial sums $S_k(x)$, partial sum rectangles $W_{m,n}(l, u)$, and `\label{eq:partialSum}`
    (lines 17–23): `partialSum`, `IsPartialSumBounds`, `partialSumFinset`,
    `partialSumFinset_nonempty`, `censoredLikelihood_eq_eval_poly`.
-/

@[expose] public section

open Convexity Finset MeasureTheory MvPolynomial TauCeti.Probability
open scoped NNReal

namespace Papers.arxiv_2311_02763

/-! ### 1. Discrete Simplex and Continuous Simplex Embeddings -/

/-- The discrete simplex $\Omega_{m,n} = \{x \in \{0,\dots,n\}^m : \sum_{j=1}^m x_j = n\}$,
represented canonically as `Finset.piAntidiag Finset.univ n` on `Fin m → ℕ`. -/
def discreteSimplex (m n : ℕ) : Finset (Fin m → ℕ) :=
  Finset.piAntidiag Finset.univ n

/-- Definitional unfolding of `discreteSimplex`. -/
lemma discreteSimplex_def (m n : ℕ) :
    discreteSimplex m n = Finset.piAntidiag Finset.univ n := rfl

/-- Membership in $\Omega_{m,n}$ holds if and only if the coordinates sum to $n$. -/
@[simp, grind =]
theorem mem_discreteSimplex {m n : ℕ} {x : Fin m → ℕ} :
    x ∈ discreteSimplex m n ↔ ∑ j : Fin m, x j = n := by
  simp [discreteSimplex]

/-- Every coordinate of $x \in \Omega_{m,n}$ lies in $\{0, \dots, n\}$. -/
theorem coord_le_of_mem_discreteSimplex {m n : ℕ} {x : Fin m → ℕ}
    (hx : x ∈ discreteSimplex m n) (j : Fin m) : x j ≤ n := by
  rw [← mem_discreteSimplex.mp hx]
  exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)

/-- Real coordinate vector `(p_1, ..., p_m) ∈ Δ_m` associated to `p : StdSimplex ℝ≥0 (Fin m)`. -/
def weightsReal {m : ℕ} (p : StdSimplex ℝ≥0 (Fin m)) : Fin m → ℝ :=
  fun j ↦ (p.weights j : ℝ)

/-- Definitional unfolding of `weightsReal`. -/
@[simp]
lemma weightsReal_apply {m : ℕ} (p : StdSimplex ℝ≥0 (Fin m)) (j : Fin m) :
    weightsReal p j = (p.weights j : ℝ) := rfl

/-- Canonical embedding of `p : StdSimplex ℝ≥0 (Fin m)` into `StdSimplex ℝ (Fin m)`. -/
noncomputable def stdSimplexToReal {m : ℕ} (p : StdSimplex ℝ≥0 (Fin m)) : StdSimplex ℝ (Fin m) where
  weights := Finsupp.equivFunOnFinite.symm (weightsReal p)
  nonneg := fun j ↦ by
    have hj := congrFun (Finsupp.equivFunOnFinite.apply_symm_apply (weightsReal p)) j
    change 0 ≤ (Finsupp.equivFunOnFinite (Finsupp.equivFunOnFinite.symm (weightsReal p))) j
    rw [hj]
    exact (p.weights j).coe_nonneg
  total := by
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
    have hsum : ∑ i : Fin m,
        (Finsupp.equivFunOnFinite (Finsupp.equivFunOnFinite.symm (weightsReal p))) i =
          ∑ i : Fin m, weightsReal p i := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      exact congrFun (Finsupp.equivFunOnFinite.apply_symm_apply (weightsReal p)) i
    change ∑ i : Fin m,
      (Finsupp.equivFunOnFinite (Finsupp.equivFunOnFinite.symm (weightsReal p))) i = 1
    rw [hsum]
    simp only [weightsReal]
    exact_mod_cast p.total_of_fintype

/-- Nonnegative coordinate projection of a nonnegative vector `q : Fin m → ℝ` into `Fin m → ℝ≥0`. -/
def nnrealWeightsOfReal {m : ℕ} (q : Fin m → ℝ) (hq0 : ∀ j, 0 ≤ q j) : Fin m → ℝ≥0 :=
  fun j ↦ ⟨q j, hq0 j⟩

/-- Canonical construction of `StdSimplex ℝ≥0 (Fin m)` from
`q ∈ Δ_m = {q ∈ ℝ≥0^m : ∑ j, q j = 1}`. -/
noncomputable def stdSimplexOfReal {m : ℕ} (q : Fin m → ℝ) (hq0 : ∀ j, 0 ≤ q j)
    (hq1 : ∑ j : Fin m, q j = 1) : StdSimplex ℝ≥0 (Fin m) where
  weights := Finsupp.equivFunOnFinite.symm (nnrealWeightsOfReal q hq0)
  nonneg := fun j ↦ by simp
  total := by
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
    apply NNReal.eq
    push_cast
    have hsum : ∑ i : Fin m,
        ((Finsupp.equivFunOnFinite (Finsupp.equivFunOnFinite.symm
          (nnrealWeightsOfReal q hq0))) i : ℝ) = ∑ i : Fin m, q i := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hi := congrFun
        (Finsupp.equivFunOnFinite.apply_symm_apply (nnrealWeightsOfReal q hq0)) i
      exact congrArg Subtype.val hi
    change ∑ i : Fin m,
      ((Finsupp.equivFunOnFinite (Finsupp.equivFunOnFinite.symm
        (nnrealWeightsOfReal q hq0))) i : ℝ) = 1
    rw [hsum]
    exact hq1

@[simp]
theorem weightsReal_stdSimplexOfReal {m : ℕ} (q : Fin m → ℝ) (hq0 : ∀ j, 0 ≤ q j)
    (hq1 : ∑ j : Fin m, q j = 1) :
    weightsReal (stdSimplexOfReal q hq0 hq1) = q := by
  ext j
  change ((Finsupp.equivFunOnFinite (Finsupp.equivFunOnFinite.symm
    (nnrealWeightsOfReal q hq0))) j : ℝ) = q j
  have hj := congrFun
    (Finsupp.equivFunOnFinite.apply_symm_apply (nnrealWeightsOfReal q hq0)) j
  exact congrArg Subtype.val hj

/-! ### 2. Rectangular Subsets and Partial Sum Rectangles -/

/-- Valid interval bounds $0 \le l_j \le u_j \le n$ for a rectangular subset of $\Omega_{m,n}$. -/
def IsRectBounds {m : ℕ} (n : ℕ) (l u : Fin m → ℕ) : Prop :=
  ∀ j : Fin m, l j ≤ u j ∧ u j ≤ n

lemma isRectBounds_def {m : ℕ} (n : ℕ) (l u : Fin m → ℕ) :
    IsRectBounds n l u = ∀ j : Fin m, l j ≤ u j ∧ u j ≤ n := rfl

@[simp, grind =]
lemma isRectBounds_iff {m : ℕ} {n : ℕ} {l u : Fin m → ℕ} :
    IsRectBounds n l u ↔ ∀ j : Fin m, l j ≤ u j ∧ u j ≤ n := Iff.rfl

/-- Rectangular subset $R_{m,n}(l, u) = (R_1 \times \cdots \times R_m) \cap \Omega_{m,n}$ where
$R_j = \{l_j, \dots, u_j\}$. -/
def rectFinset {m : ℕ} (n : ℕ) (l u : Fin m → ℕ) : Finset (Fin m → ℕ) :=
  (discreteSimplex m n).filter fun x ↦ ∀ j : Fin m, l j ≤ x j ∧ x j ≤ u j

lemma rectFinset_def {m : ℕ} (n : ℕ) (l u : Fin m → ℕ) :
    rectFinset n l u =
      (discreteSimplex m n).filter fun x ↦ ∀ j : Fin m, l j ≤ x j ∧ x j ≤ u j := rfl

@[simp, grind =]
theorem mem_rectFinset {m n : ℕ} {l u x : Fin m → ℕ} :
    x ∈ rectFinset n l u ↔ (∑ j : Fin m, x j = n) ∧ ∀ j : Fin m, l j ≤ x j ∧ x j ≤ u j := by
  simp [rectFinset]

theorem rectFinset_subset_discreteSimplex {m n : ℕ} (l u : Fin m → ℕ) :
    rectFinset n l u ⊆ discreteSimplex m n :=
  Finset.filter_subset _ _

/-- Identification of `rectFinset n l u` with the literal product intersection
$(\prod_{j=1}^m \{l_j, \dots, u_j\}) \cap \Omega_{m,n}$ of Section 2. -/
theorem rectFinset_eq_piFinset_inter {m n : ℕ} (l u : Fin m → ℕ) :
    rectFinset n l u =
      Fintype.piFinset (fun j : Fin m ↦ Finset.Icc (l j) (u j)) ∩ discreteSimplex m n := by
  ext x
  simp [And.comm]

/-- Cumulative partial sum $S_k(x) = \sum_{r \le k} x_r$ for $x : \mathrm{Fin}\, m \to \mathbb{N}$
and $k : \mathrm{Fin}\, m$. -/
def partialSum {m : ℕ} (x : Fin m → ℕ) (k : Fin m) : ℕ :=
  ∑ r ∈ Finset.Iic k, x r

lemma partialSum_def {m : ℕ} (x : Fin m → ℕ) (k : Fin m) :
    partialSum x k = ∑ r ∈ Finset.Iic k, x r := rfl

@[simp]
theorem partialSum_zero {m : ℕ} (x : Fin (m + 1) → ℕ) :
    partialSum x 0 = x 0 := by
  have hIic : (Finset.Iic (0 : Fin (m + 1))) = {0} := by
    ext r; simp
  simp [partialSum, hIic]

@[simp]
theorem partialSum_last {m : ℕ} (x : Fin (m + 1) → ℕ) :
    partialSum x (Fin.last m) = ∑ r : Fin (m + 1), x r := by
  have hIic : Finset.Iic (Fin.last m) = Finset.univ := by
    ext r; simp [Fin.le_last]
  simp [partialSum, hIic]

theorem partialSum_castSucc_add_succ {m : ℕ} (x : Fin (m + 1) → ℕ) (k : Fin m) :
    partialSum x k.castSucc + x k.succ = partialSum x k.succ := by
  rw [partialSum, partialSum]
  have hnot : k.succ ∉ Finset.Iic k.castSucc := by
    simp [Fin.succ_le_castSucc_iff]
  have hins : insert k.succ (Finset.Iic k.castSucc) = Finset.Iic k.succ := by
    ext r
    simp only [Finset.mem_insert, Finset.mem_Iic, Fin.ext_iff, Fin.le_iff_val_le_val,
      Fin.val_succ, Fin.val_castSucc]
    omega
  rw [← hins, Finset.sum_insert hnot, add_comm]

theorem partialSum_mono {m : ℕ} (x : Fin m → ℕ) : Monotone (partialSum x) := by
  intro j k hjk
  exact Finset.sum_le_sum_of_subset (Finset.Iic_subset_Iic.mpr hjk)

theorem partialSum_add_compl {m : ℕ} (x : Fin m → ℕ) (k : Fin m) :
    partialSum x k + ∑ r ∈ Finset.Ioi k, x r = ∑ r : Fin m, x r := by
  rw [partialSum, ← Finset.sum_union (Finset.disjoint_left.mpr fun r h1 h2 ↦
    not_lt_of_ge (Finset.mem_Iic.mp h1) (Finset.mem_Ioi.mp h2))]
  congr 1
  ext r
  simp only [Finset.mem_union, Finset.mem_Iic, Finset.mem_Ioi, Finset.mem_univ, iff_true]
  exact le_or_gt r k

/-- Valid monotone interval bounds $0 \le l_1 \le \cdots \le l_{m-1} \le n$,
$0 \le u_1 \le \cdots \le u_{m-1} \le n$, and $l_k \le u_k$ ($1 \le k \le m - 1$) for a partial
sum rectangle $W_{m,n}(l, u)$. -/
def IsPartialSumBounds {m : ℕ} (n : ℕ) (l u : Fin (m - 1) → ℕ) : Prop :=
  Monotone l ∧ Monotone u ∧ (∀ k : Fin (m - 1), l k ≤ u k) ∧ (∀ k : Fin (m - 1), u k ≤ n)

lemma isPartialSumBounds_def {m : ℕ} (n : ℕ) (l u : Fin (m - 1) → ℕ) :
    IsPartialSumBounds n l u =
      (Monotone l ∧ Monotone u ∧ (∀ k : Fin (m - 1), l k ≤ u k) ∧
        (∀ k : Fin (m - 1), u k ≤ n)) := rfl

@[simp, grind =]
lemma isPartialSumBounds_iff {m n : ℕ} {l u : Fin (m - 1) → ℕ} :
    IsPartialSumBounds n l u ↔
      Monotone l ∧ Monotone u ∧ (∀ k : Fin (m - 1), l k ≤ u k) ∧
        (∀ k : Fin (m - 1), u k ≤ n) := Iff.rfl

/-- Partial sum rectangle
$W_{m,n}(l, u) = \{x \in \Omega_{m,n} : l_k \le S_k(x) \le u_k \text{ for } 1 \le k \le m - 1\}$. -/
def partialSumFinset {m : ℕ} (n : ℕ) (l u : Fin (m - 1) → ℕ) : Finset (Fin m → ℕ) :=
  (discreteSimplex m n).filter fun x ↦
    ∀ k : Fin (m - 1),
      l k ≤ partialSum x ⟨k.val, by omega⟩ ∧ partialSum x ⟨k.val, by omega⟩ ≤ u k

lemma partialSumFinset_def {m : ℕ} (n : ℕ) (l u : Fin (m - 1) → ℕ) :
    partialSumFinset n l u =
      (discreteSimplex m n).filter fun x ↦
        ∀ k : Fin (m - 1),
          l k ≤ partialSum x ⟨k.val, by omega⟩ ∧ partialSum x ⟨k.val, by omega⟩ ≤ u k := rfl

@[simp, grind =]
theorem mem_partialSumFinset {m n : ℕ} {l u : Fin (m - 1) → ℕ} {x : Fin m → ℕ} :
    x ∈ partialSumFinset n l u ↔
      (∑ j : Fin m, x j = n) ∧
        ∀ k : Fin (m - 1),
          l k ≤ partialSum x ⟨k.val, by omega⟩ ∧ partialSum x ⟨k.val, by omega⟩ ≤ u k := by
  simp [partialSumFinset]

theorem partialSumFinset_subset_discreteSimplex {m n : ℕ} (l u : Fin (m - 1) → ℕ) :
    partialSumFinset n l u ⊆ discreteSimplex m n :=
  Finset.filter_subset _ _

/-- Every valid partial sum rectangle $W_{m,n}(l, u)$ ($m \ge 2$) is nonempty: the successive-gap
vector $x_1 = l_1$, $x_k = l_k - l_{k-1}$ ($2 \le k \le m - 1$), $x_m = n - l_{m-1}$ belongs to
$W_{m,n}(l, u)$ and satisfies $S_k(x) = l_k$ for all $1 \le k \le m - 1$. -/
theorem partialSumFinset_nonempty {m n : ℕ} (hm : 2 ≤ m) :
    ∀ {l u : Fin (m - 1) → ℕ}, IsPartialSumBounds n l u → (partialSumFinset n l u).Nonempty := by
  obtain ⟨d, rfl⟩ : ∃ d, m = d + 2 := ⟨m - 2, by omega⟩
  intro l u hb
  obtain ⟨hl_mono, _, hlu, hu_le⟩ := hb
  have hl_le : ∀ k : Fin (d + 1), l k ≤ n := fun k ↦ (hlu k).trans (hu_le k)
  let x : Fin (d + 2) → ℕ := fun r ↦
    if hr0 : r.val = 0 then l ⟨0, by omega⟩
    else if hrl : r.val < d + 1 then l ⟨r.val, hrl⟩ - l ⟨r.val - 1, by omega⟩
    else n - l (Fin.last d)
  have hps : ∀ k : Fin (d + 1), partialSum x k.castSucc = l k := by
    intro ⟨k, hk⟩
    induction k with
    | zero =>
      have h0 : (⟨0, hk⟩ : Fin (d + 1)).castSucc = 0 := rfl
      rw [h0, partialSum_zero]
      simp [x]
    | succ k ih =>
      have hk' : k < d + 1 := by omega
      have hstep := partialSum_castSucc_add_succ x ⟨k, hk'⟩
      have hcast_eq : (⟨k + 1, hk⟩ : Fin (d + 1)).castSucc = (⟨k, hk'⟩ : Fin (d + 1)).succ :=
        Fin.ext rfl
      rw [hcast_eq, ← hstep, ih hk']
      have hx_succ : x (⟨k, hk'⟩ : Fin (d + 1)).succ = l ⟨k + 1, hk⟩ - l ⟨k, hk'⟩ := by
        dsimp only [x]
        split_ifs with h1 h2
        · simp at h1
        · rfl
        · simp only [Fin.val_succ] at h2; omega
      rw [hx_succ]
      exact Nat.add_sub_of_le (hl_mono (Fin.mk_le_mk.mpr (Nat.le_succ k)))
  have hsum : ∑ r : Fin (d + 2), x r = n := by
    rw [← partialSum_last x]
    have hlast_eq : (Fin.last (d + 1) : Fin (d + 2)) = (Fin.last d).succ := Fin.ext rfl
    rw [hlast_eq, ← partialSum_castSucc_add_succ x (Fin.last d), hps (Fin.last d)]
    have hx_last : x (Fin.last d).succ = n - l (Fin.last d) := by
      simp [x]
    rw [hx_last]
    exact Nat.add_sub_of_le (hl_le (Fin.last d))
  exact ⟨x, mem_partialSumFinset.mpr ⟨hsum, fun k ↦ by
    have hidx : (⟨k.val, by omega⟩ : Fin (d + 2)) = k.castSucc := Fin.ext rfl
    rw [hidx, hps k]
    exact ⟨le_rfl, hlu k⟩⟩⟩

/-! ### 3. Transport to `Fin m →₀ ℕ` and M-Convexity Characterization -/

/-- Canonical embedding of a finite set of count vectors `C : Finset (Fin m → ℕ)` into
`Finset (Fin m →₀ ℕ)` via `Finsupp.equivFunOnFinite.symm`. -/
noncomputable def toFinsuppFinset {m : ℕ} (C : Finset (Fin m → ℕ)) : Finset (Fin m →₀ ℕ) :=
  C.map Finsupp.equivFunOnFinite.symm.toEmbedding

lemma toFinsuppFinset_def {m : ℕ} (C : Finset (Fin m → ℕ)) :
    toFinsuppFinset C = C.map Finsupp.equivFunOnFinite.symm.toEmbedding := rfl

@[simp, grind =]
theorem mem_toFinsuppFinset {m : ℕ} {C : Finset (Fin m → ℕ)} {α : Fin m →₀ ℕ} :
    α ∈ toFinsuppFinset C ↔ (α : Fin m → ℕ) ∈ C := by
  simp only [toFinsuppFinset, Finset.mem_map, Equiv.toEmbedding_apply]
  exact ⟨fun ⟨x, hx, heq⟩ ↦ heq ▸ hx, fun hα ↦ ⟨α, hα, Finsupp.equivFunOnFinite.symm_apply_apply α⟩⟩

@[simp]
theorem toFinsuppFinset_nonempty {m : ℕ} {C : Finset (Fin m → ℕ)} :
    (toFinsuppFinset C).Nonempty ↔ C.Nonempty :=
  Finset.map_nonempty

theorem degree_of_mem_toFinsuppFinset_of_subset_discreteSimplex {m n : ℕ}
    {C : Finset (Fin m → ℕ)} (hC : C ⊆ discreteSimplex m n) {α : Fin m →₀ ℕ}
    (hα : α ∈ toFinsuppFinset C) : α.degree = n := by
  have hmem : (α : Fin m → ℕ) ∈ discreteSimplex m n := hC (mem_toFinsuppFinset.mp hα)
  rw [Finsupp.degree_apply,
    Finset.sum_subset (Finset.subset_univ _) (fun _ _ h ↦ Finsupp.notMem_support_iff.mp h)]
  exact mem_discreteSimplex.mp hmem

/-- Characterization of `IsMConvex` on `toFinsuppFinset C` directly in terms of count vectors
`α, β : Fin m → ℕ` and standard unit vectors `Pi.single`. -/
theorem isMConvex_toFinsuppFinset_iff {m : ℕ} {C : Finset (Fin m → ℕ)} :
    IsMConvex (toFinsuppFinset C : Set (Fin m →₀ ℕ)) ↔
      ∀ α ∈ C, ∀ β ∈ C, ∀ i : Fin m, β i < α i →
        ∃ j : Fin m, α j < β j ∧ α - Pi.single i 1 + Pi.single j 1 ∈ C := by
  rw [isMConvex_iff]
  constructor
  · intro h α hα β hβ i hbi
    let a : Fin m →₀ ℕ := Finsupp.equivFunOnFinite.symm α
    let b : Fin m →₀ ℕ := Finsupp.equivFunOnFinite.symm β
    have ha : a ∈ (toFinsuppFinset C : Set (Fin m →₀ ℕ)) :=
      Finset.mem_coe.mpr (mem_toFinsuppFinset.mpr hα)
    have hb : b ∈ (toFinsuppFinset C : Set (Fin m →₀ ℕ)) :=
      Finset.mem_coe.mpr (mem_toFinsuppFinset.mpr hβ)
    obtain ⟨j, hjlt, hjmem⟩ := h a ha b hb i hbi
    refine ⟨j, hjlt, ?_⟩
    have hcoe : ((a - Finsupp.single i 1 + Finsupp.single j 1 : Fin m →₀ ℕ) : Fin m → ℕ) =
        α - Pi.single i 1 + Pi.single j 1 := by
      ext r
      simp only [Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply,
        Finsupp.single_apply, Pi.single_apply, a]
      by_cases hri : r = i <;> by_cases hrj : r = j
      · subst hri; subst hrj; simp
      · subst hri; simp [hrj, Ne.symm hrj]
      · subst hrj; simp [hri, Ne.symm hri]
      · simp [hri, hrj, Ne.symm hri, Ne.symm hrj]
    exact hcoe ▸ mem_toFinsuppFinset.mp (Finset.mem_coe.mp hjmem)
  · intro h a ha b hb i hbi
    have hα : (a : Fin m → ℕ) ∈ C := mem_toFinsuppFinset.mp (Finset.mem_coe.mp ha)
    have hβ : (b : Fin m → ℕ) ∈ C := mem_toFinsuppFinset.mp (Finset.mem_coe.mp hb)
    obtain ⟨j, hjlt, hjmem⟩ := h a hα b hβ i hbi
    refine ⟨j, hjlt, Finset.mem_coe.mpr (mem_toFinsuppFinset.mpr ?_)⟩
    convert hjmem using 1
    ext r
    simp only [Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply,
      Finsupp.single_apply, Pi.single_apply]
    by_cases hri : r = i <;> by_cases hrj : r = j
    · subst hri; subst hrj; simp
    · subst hri; simp [hrj, Ne.symm hrj]
    · subst hrj; simp [hri, Ne.symm hri]
    · simp [hri, hrj, Ne.symm hri, Ne.symm hrj]

/-! ### 4. Constrained Multinomial Likelihoods and Generating Polynomials -/

/-- Multinomial likelihood $L(p \mid C) = P[X \in C \mid p]$ for $X \sim \mathrm{Mult}_m(n, p)$
under `TauCeti.Probability.multinomialMeasure`. -/
noncomputable def censoredLikelihood {m : ℕ} (n : ℕ) (C : Finset (Fin m → ℕ))
    (p : StdSimplex ℝ≥0 (Fin m)) : ℝ :=
  (multinomialMeasure n p).real (C : Set (Fin m → ℕ))

lemma censoredLikelihood_def {m : ℕ} (n : ℕ) (C : Finset (Fin m → ℕ))
    (p : StdSimplex ℝ≥0 (Fin m)) :
    censoredLikelihood n C p = (multinomialMeasure n p).real (C : Set (Fin m → ℕ)) := rfl

theorem censoredLikelihood_nonneg {m : ℕ} (n : ℕ) (C : Finset (Fin m → ℕ))
    (p : StdSimplex ℝ≥0 (Fin m)) : 0 ≤ censoredLikelihood n C p :=
  MeasureTheory.measureReal_nonneg

/-- Homogeneous generating polynomial
$\sum_{x \in C} \binom{n}{x} w^x \in \mathbb{R}[w_1,\dots,w_m]$ for $C \subseteq \Omega_{m,n}$. -/
noncomputable def censoredLikelihoodPoly {m : ℕ} (C : Finset (Fin m → ℕ)) :
    MvPolynomial (Fin m) ℝ :=
  ∑ x ∈ C, monomial (Finsupp.equivFunOnFinite.symm x) (Nat.multinomial Finset.univ x : ℝ)

lemma censoredLikelihoodPoly_def {m : ℕ} (C : Finset (Fin m → ℕ)) :
    censoredLikelihoodPoly C =
      ∑ x ∈ C, monomial (Finsupp.equivFunOnFinite.symm x) (Nat.multinomial Finset.univ x : ℝ) := rfl

@[simp, grind =]
theorem coeff_censoredLikelihoodPoly {m : ℕ} (C : Finset (Fin m → ℕ)) (α : Fin m →₀ ℕ) :
    (censoredLikelihoodPoly C).coeff α =
      if (α : Fin m → ℕ) ∈ C then (Nat.multinomial Finset.univ (α : Fin m → ℕ) : ℝ) else 0 := by
  classical
  rw [censoredLikelihoodPoly_def, coeff_sum]
  simp_rw [coeff_monomial]
  by_cases hα : (α : Fin m → ℕ) ∈ C
  · rw [Finset.sum_eq_single (α : Fin m → ℕ)]
    · simp [hα]
    · intro x _ hne
      have hne' : Finsupp.equivFunOnFinite.symm x ≠ α := by
        intro h
        have h' := congrArg Finsupp.equivFunOnFinite h
        simp only [Equiv.apply_symm_apply] at h'
        exact hne h'
      simp [hne']
    · intro hnot; exact absurd hα hnot
  · rw [Finset.sum_eq_zero]
    · simp [hα]
    · intro x hx
      have hne' : Finsupp.equivFunOnFinite.symm x ≠ α := by
        intro h
        have h' := congrArg Finsupp.equivFunOnFinite h
        simp only [Equiv.apply_symm_apply] at h'
        change x = (α : Fin m → ℕ) at h'
        exact hα (h' ▸ hx)
      simp [hne']

@[simp, grind =]
theorem support_censoredLikelihoodPoly {m : ℕ} (C : Finset (Fin m → ℕ)) :
    (censoredLikelihoodPoly C).support = toFinsuppFinset C := by
  ext α
  rw [MvPolynomial.mem_support_iff, coeff_censoredLikelihoodPoly, mem_toFinsuppFinset]
  split_ifs with hα
  · exact iff_of_true (Nat.cast_ne_zero.mpr (Nat.multinomial_pos Finset.univ _).ne') hα
  · exact iff_of_false (by simp) hα

/-- For any $C \subseteq \Omega_{m,n}$, `censoredLikelihoodPoly C` equals
$n! \cdot \mathrm{expGenPoly}(C)$, linking multinomial likelihoods directly to
`MvPolynomial.expGenPoly`. -/
theorem censoredLikelihoodPoly_eq_factorial_smul_expGenPoly {m n : ℕ}
    {C : Finset (Fin m → ℕ)} (hC : C ⊆ discreteSimplex m n) :
    censoredLikelihoodPoly C =
      (n.factorial : ℝ) • MvPolynomial.expGenPoly (K := ℝ) (toFinsuppFinset C) := by
  ext α
  simp only [coeff_censoredLikelihoodPoly, coeff_smul, coeff_expGenPoly, smul_eq_mul,
    mem_toFinsuppFinset]
  split_ifs with hα
  · have hsum : ∑ j : Fin m, α j = n := mem_discreteSimplex.mp (hC hα)
    have hprod_eq : (α.prod fun _ k ↦ (k.factorial : ℝ)) = ∏ j : Fin m, ((α j).factorial : ℝ) :=
      Finsupp.prod_fintype α (fun _ k ↦ (k.factorial : ℝ)) (by simp)
    have hprod_ne : (∏ j : Fin m, ((α j).factorial : ℝ)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun _ _ ↦ Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    rw [hprod_eq, eq_comm, ← div_eq_mul_inv, div_eq_iff hprod_ne, mul_comm]
    rw [← hsum]
    exact_mod_cast (Nat.multinomial_spec Finset.univ (α : Fin m → ℕ)).symm
  · simp

/-- For any $C \subseteq \Omega_{m,n}$, `censoredLikelihoodPoly C` is homogeneous of degree $n$. -/
theorem isHomogeneous_censoredLikelihoodPoly {m n : ℕ} {C : Finset (Fin m → ℕ)}
    (hC : C ⊆ discreteSimplex m n) :
    (censoredLikelihoodPoly C).IsHomogeneous n := by
  rw [censoredLikelihoodPoly_eq_factorial_smul_expGenPoly hC]
  exact (homogeneousSubmodule (Fin m) ℝ n).smul_mem _
    (isHomogeneous_expGenPoly fun α hα ↦
      degree_of_mem_toFinsuppFinset_of_subset_discreteSimplex hC hα)

/-- **Polynomial Representation of Constrained Multinomial Likelihoods (Eqs. (1) and (2))**: for
every $C \subseteq \Omega_{m,n}$ and $p \in \Delta_m$,
$$L(p \mid C) = P[X \in C \mid p] = \sum_{x \in C} \binom{n}{x} \prod_{j=1}^m p_j^{x_j}
  = (\text{censoredLikelihoodPoly } C)(p).$$ -/
theorem censoredLikelihood_eq_eval_poly {m n : ℕ} {C : Finset (Fin m → ℕ)}
    (hC : C ⊆ discreteSimplex m n) (p : StdSimplex ℝ≥0 (Fin m)) :
    censoredLikelihood n C p = MvPolynomial.eval (weightsReal p) (censoredLikelihoodPoly C) := by
  classical
  rw [censoredLikelihood_def, measureReal_def,
    ← MeasureTheory.sum_measure_singleton (s := C) (μ := multinomialMeasure n p),
    ENNReal.toReal_sum (fun x _ ↦ by
      rw [multinomialMeasure_singleton]
      split_ifs <;> simp [multinomialWeight_ne_top])]
  rw [censoredLikelihoodPoly_def, map_sum]
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  have hsum : ∑ j : Fin m, x j = n := mem_discreteSimplex.mp (hC hx)
  simp only [multinomialMeasure_singleton, hsum, ↓reduceIte, multinomialWeight_toReal,
    multinomialWeightReal_def, eval_monomial]
  rw [Finsupp.prod_fintype _ _ (fun _ ↦ by simp)]
  rfl

/-- Explicit finite-sum expansion
$L(p \mid C) = \sum_{x \in C} \binom{n}{x} \prod_{j=1}^m p_j^{x_j}$
for $C \subseteq \Omega_{m,n}$. -/
theorem censoredLikelihood_eq_sum {m n : ℕ} {C : Finset (Fin m → ℕ)}
    (hC : C ⊆ discreteSimplex m n) (p : StdSimplex ℝ≥0 (Fin m)) :
    censoredLikelihood n C p =
      ∑ x ∈ C, (Nat.multinomial Finset.univ x : ℝ) * ∏ j : Fin m, (p.weights j : ℝ) ^ x j := by
  rw [censoredLikelihood_eq_eval_poly hC p, censoredLikelihoodPoly_def, map_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [eval_monomial, Finsupp.prod_fintype _ _ (fun _ ↦ by simp)]
  rfl

/-- Iterated interval-sum expansion of Eq. (1): for a rectangular subset
$R_{m,n}(l, u)$, summing over $\prod_{j=1}^m \{l_j, \dots, u_j\}$ with the multinomial weight
zeroed outside $\Omega_{m,n}$ agrees with $L(p \mid R_{m,n}(l, u))$. -/
theorem censoredLikelihood_rectFinset_eq_pi_sum {m n : ℕ} (l u : Fin m → ℕ)
    (p : StdSimplex ℝ≥0 (Fin m)) :
    censoredLikelihood n (rectFinset n l u) p =
      ∑ x ∈ Fintype.piFinset (fun j : Fin m ↦ Finset.Icc (l j) (u j)),
        (if ∑ j : Fin m, x j = n then (Nat.multinomial Finset.univ x : ℝ) else 0) *
          ∏ j : Fin m, (p.weights j : ℝ) ^ x j := by
  rw [censoredLikelihood_eq_sum (rectFinset_subset_discreteSimplex l u) p,
    rectFinset_eq_piFinset_inter]
  have hsub :
      Fintype.piFinset (fun j : Fin m ↦ Finset.Icc (l j) (u j)) ∩ discreteSimplex m n ⊆
        Fintype.piFinset (fun j : Fin m ↦ Finset.Icc (l j) (u j)) :=
    Finset.inter_subset_left
  rw [← Finset.sum_subset hsub]
  · refine Finset.sum_congr rfl fun x hx ↦ ?_
    have hsum : ∑ j : Fin m, x j = n :=
      mem_discreteSimplex.mp (Finset.mem_inter.mp hx).2
    simp [hsum]
  · intro x hx hnot
    have hne : ∑ j : Fin m, x j ≠ n := fun hsum ↦
      hnot (Finset.mem_inter.mpr ⟨hx, mem_discreteSimplex.mpr hsum⟩)
    simp [hne]

end Papers.arxiv_2311_02763
