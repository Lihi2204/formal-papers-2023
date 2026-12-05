module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Dukhovny, "Maximum Relative
   Divergence Principle for Grading Functions on Direct Products of Chains", arXiv:2303.14261,
   https://arxiv.org/abs/2303.14261. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.Shannon
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Grading Functions, Relative Divergence, and Single-Chain Maximum Divergence

Formalizes Section 2 of Alexander Dukhovny,
*Maximum Relative Divergence Principle for Grading Functions on Direct Products of Chains*
(`arXiv:2303.14261`).

## Main declarations

- `Papers.arxiv_2303_14261.IsGradingFunction`: strict order-monotonicity predicate for
  real-valued grading functions on preordered sets.
- `Papers.arxiv_2303_14261.chainRelDiv` and `Papers.arxiv_2303_14261.countableRelDiv`:
  discrete relative divergence $\mathcal{D}(F \Vert G)\vert_W$ on finite chains $\{0, \dots, n\}$
  and countable integer chains $\mathbb{Z}$.
- `Papers.arxiv_2303_14261.chainRelDiv_add_const`, `chainRelDiv_smul_smul`,
  `chainRelDiv_smul_ordinal`, and `chainRelDiv_ordinal_eq_disorderEntropy`: invariance under
  additive shifts, positive homogeneity, scaling against the ordinal grading function, and
  reduction to disorder entropy.
- `Papers.arxiv_2303_14261.shannonEntropy_le_log` and `shannonEntropy_eq_log_iff`: maximum
  Shannon entropy $\ln n$ attained uniquely at the uniform distribution (Lemma 1).
- `Papers.arxiv_2303_14261.piecewiseLinearGF`, `chainRelDiv_le_piecewiseLinearGF`, and
  `chainRelDiv_eq_piecewiseLinearGF_iff`: piecewise-linear maximizer of relative divergence on
  $\{0, \dots, n\}$ with prescribed knot values (Lemma 2).

## Source correspondence

- `\label{Basics}` (Section 2): `IsGradingFunction`, `ordinalGF`, `countableOrdinalGF`.
- `\label{discrete RD}`: `chainRelDiv`, `countableRelDiv`, `chainRelDiv_eq_neg_discreteKLDiv`.
- `\label{scaling F}`: `chainRelDiv_smul_ordinal`, `countableRelDiv_smul_ordinal`.
- `\label{H of F-hat}`: `standardizedGF`, `disorderEntropy`,
  `chainRelDiv_ordinal_eq_disorderEntropy`.
- Lemma 1: `shannonEntropy_le_log`, `shannonEntropy_eq_log_iff`.
- Lemma 2: `piecewiseLinearGF`, `chainRelDiv_piecewiseLinearGF`,
  `chainRelDiv_le_piecewiseLinearGF`, `chainRelDiv_eq_piecewiseLinearGF_iff`,
  `chainRelDiv_linearGF`.

## Formalization Notes

- In Lemma 2 (`main.tex` line 135), the maximum value of $\mathcal{D}(F \Vert I)\vert_W$ is
  written as $\sum_{k=1}^K [\Delta_k M \Delta_k n) - \Delta_k M \ln \Delta_k n)]$ instead of
  $\sum_{k=1}^K [\Delta_k M \ln(\Delta_k n) - \Delta_k M \ln(\Delta_k M)]$.
- In Lemma 2 (`main.tex` line 144), the intercept $a_k$ on $I_k = (n_{k-1}, n_k]$ is printed as
  $M_k - b_k n_{k-1}$ rather than $M_{k-1} - b_k n_{k-1} = M_k - b_k n_k$.
-/

@[expose] public section

namespace Papers.arxiv_2303_14261

open scoped BigOperators

/-! ### Grading Functions and Increments -/

/-- A real-valued grading function on a preordered set `(α, ≤)` is a strictly order-monotone
function `F : α → ℝ`. On a linear order this is equivalent to `∀ w v, w < v ↔ F w < F v`. -/
def IsGradingFunction {α : Type*} [Preorder α] (F : α → ℝ) : Prop :=
  StrictMono F

@[simp]
theorem isGradingFunction_iff {α : Type*} [Preorder α] (F : α → ℝ) :
    IsGradingFunction F ↔ StrictMono F :=
  Iff.rfl

/-- On a linearly ordered set, a real-valued function is a grading function if and only if
`w < v ↔ F w < F v` for all `w, v`. -/
theorem isGradingFunction_iff_of_linearOrder {α : Type*} [LinearOrder α] (F : α → ℝ) :
    IsGradingFunction F ↔ ∀ w v, w < v ↔ F w < F v := by
  refine ⟨fun h w v ↦ ⟨fun hwv ↦ h hwv, fun hF ↦ ?_⟩, fun h w v hwv ↦ (h w v).1 hwv⟩
  rcases lt_trichotomy w v with hlt | rfl | hgt
  · exact hlt
  · exact absurd hF (lt_irrefl _)
  · exact absurd (lt_trans hF (h hgt)) (lt_irrefl _)

/-- The natural ordinal grading function `I(i) = i` on the finite chain `{0, 1, ..., n}`. -/
def ordinalGF (n : ℕ) (i : Fin (n + 1)) : ℝ :=
  (i : ℝ)

@[simp]
theorem ordinalGF_apply (n : ℕ) (i : Fin (n + 1)) :
    ordinalGF n i = (i : ℝ) :=
  rfl

/-- The ordinal grading function on `Fin (n + 1)` is strictly monotone. -/
theorem strictMono_ordinalGF (n : ℕ) : StrictMono (ordinalGF n) := by
  intro i j hij
  exact Nat.cast_lt.mpr hij

/-- The natural ordinal grading function `I(k) = k` on the countable chain `ℤ`. -/
def countableOrdinalGF (k : ℤ) : ℝ :=
  (k : ℝ)

@[simp]
theorem countableOrdinalGF_apply (k : ℤ) :
    countableOrdinalGF k = (k : ℝ) :=
  rfl

/-- The ordinal grading function on `ℤ` is strictly monotone. -/
theorem strictMono_countableOrdinalGF : StrictMono countableOrdinalGF := by
  intro i j hij
  exact Int.cast_lt.mpr hij

/-- The `k`-th step increment `Δ_k F = F(k + 1) - F(k)` on `{0, 1, ..., n}`. -/
def chainIncrement {n : ℕ} (F : Fin (n + 1) → ℝ) (k : Fin n) : ℝ :=
  F k.succ - F k.castSucc

@[simp]
theorem chainIncrement_apply {n : ℕ} (F : Fin (n + 1) → ℝ) (k : Fin n) :
    chainIncrement F k = F k.succ - F k.castSucc :=
  rfl

/-- A strictly monotone function on `Fin (n + 1)` has strictly positive increments. -/
theorem chainIncrement_pos {n : ℕ} {F : Fin (n + 1) → ℝ} (hF : StrictMono F) (k : Fin n) :
    0 < chainIncrement F k := by
  rw [chainIncrement_apply, sub_pos]
  exact hF Fin.castSucc_lt_succ

/-- A monotone function on `Fin (n + 1)` has nonnegative increments. -/
theorem chainIncrement_nonneg {n : ℕ} {F : Fin (n + 1) → ℝ} (hF : Monotone F) (k : Fin n) :
    0 ≤ chainIncrement F k := by
  rw [chainIncrement_apply, sub_nonneg]
  exact hF (Fin.le_of_lt Fin.castSucc_lt_succ)

theorem chainIncrement_ordinalGF (n : ℕ) (k : Fin n) :
    chainIncrement (ordinalGF n) k = 1 := by
  simp [chainIncrement_apply, ordinalGF_apply]

theorem chainIncrement_add_const {n : ℕ} (c : ℝ) (F : Fin (n + 1) → ℝ) (k : Fin n) :
    chainIncrement (fun i ↦ c + F i) k = chainIncrement F k := by
  simp only [chainIncrement_apply]
  ring

theorem chainIncrement_smul {n : ℕ} (c : ℝ) (F : Fin (n + 1) → ℝ) (k : Fin n) :
    chainIncrement (fun i ↦ c * F i) k = c * chainIncrement F k := by
  simp only [chainIncrement_apply]
  ring

/-- The increments of `F` on `{0, 1, ..., n}` telescope to `F(n) - F(0)`. -/
theorem sum_chainIncrement {n : ℕ} (F : Fin (n + 1) → ℝ) :
    ∑ k : Fin n, chainIncrement F k = F (Fin.last n) - F 0 := by
  simp only [chainIncrement_apply]
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    have hcs : ∀ i : Fin m, F i.castSucc.succ = F i.succ.castSucc :=
      fun i ↦ congr_arg F (Fin.castSucc_succ i)
    simp_rw [hcs]
    rw [ih (fun i ↦ F i.castSucc)]
    simp only [Fin.castSucc_zero, Fin.succ_last]
    ring

/-! ### Discrete Relative Divergence and Linear Transformation Laws -/

/-- Discrete relative divergence `\mathcal{D}(F \Vert G)\vert_W` of `F` from `G` on the
finite chain `W = {0, 1, ..., n}`:
`-\sum_{k=1}^n \ln(\Delta_k F / \Delta_k G) \Delta_k F`. -/
noncomputable def chainRelDiv {n : ℕ} (F G : Fin (n + 1) → ℝ) : ℝ :=
  -∑ k : Fin n, Real.log (chainIncrement F k / chainIncrement G k) * chainIncrement F k

theorem chainRelDiv_def {n : ℕ} (F G : Fin (n + 1) → ℝ) :
    chainRelDiv F G =
      -∑ k : Fin n, Real.log (chainIncrement F k / chainIncrement G k) * chainIncrement F k :=
  rfl

/-- On a finite chain, relative divergence is the negation of discrete Kullback–Leibler
divergence of the increment vectors. -/
theorem chainRelDiv_eq_neg_discreteKLDiv {n : ℕ} (F G : Fin (n + 1) → ℝ) :
    chainRelDiv F G = -InformationTheory.discreteKLDiv (chainIncrement F) (chainIncrement G) := by
  rw [chainRelDiv_def, InformationTheory.discreteKLDiv_eq_sum]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

/-- Relative divergence of `F` from the ordinal grading function `I` equals the sum of
`Real.negMulLog` applied to the increments of `F`. -/
theorem chainRelDiv_ordinal {n : ℕ} (F : Fin (n + 1) → ℝ) :
    chainRelDiv F (ordinalGF n) = ∑ k : Fin n, Real.negMulLog (chainIncrement F k) := by
  rw [chainRelDiv_def, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [chainIncrement_ordinalGF, div_one, Real.negMulLog_def]
  ring

/-- Shift invariance of relative divergence: adding constants to `F` and `G` leaves
`\mathcal{D}(F \Vert G)\vert_W` unchanged. -/
@[simp]
theorem chainRelDiv_add_const {n : ℕ} (c₁ c₂ : ℝ) (F G : Fin (n + 1) → ℝ) :
    chainRelDiv (fun i ↦ c₁ + F i) (fun i ↦ c₂ + G i) = chainRelDiv F G := by
  simp only [chainRelDiv_def, chainIncrement_add_const]

/-- Positive homogeneity of relative divergence: `\mathcal{D}(c F \Vert c G)\vert_W =
c \mathcal{D}(F \Vert G)\vert_W` for `c > 0`. -/
theorem chainRelDiv_smul_smul {n : ℕ} {c : ℝ} (hc : 0 < c) (F G : Fin (n + 1) → ℝ) :
    chainRelDiv (fun i ↦ c * F i) (fun i ↦ c * G i) = c * chainRelDiv F G := by
  simp only [chainRelDiv_def, chainIncrement_smul]
  have hc0 : c ≠ 0 := ne_of_gt hc
  have hterm : ∀ k : Fin n,
      Real.log (c * chainIncrement F k / (c * chainIncrement G k)) * (c * chainIncrement F k) =
        c * (Real.log (chainIncrement F k / chainIncrement G k) * chainIncrement F k) := by
    intro k
    rw [mul_div_mul_left _ _ hc0]
    ring
  simp_rw [hterm, ← Finset.mul_sum]
  ring

/-- Scaling law against the ordinal grading function: for `c > 0`,
`\mathcal{D}(c F \Vert I)\vert_W = c \mathcal{D}(F \Vert I)\vert_W - c (M - m) \ln c`. -/
theorem chainRelDiv_smul_ordinal {n : ℕ} {c : ℝ} (hc : 0 < c) (F : Fin (n + 1) → ℝ) :
    chainRelDiv (fun i ↦ c * F i) (ordinalGF n) =
      c * chainRelDiv F (ordinalGF n) - c * (F (Fin.last n) - F 0) * Real.log c := by
  rw [chainRelDiv_ordinal, chainRelDiv_ordinal, ← sum_chainIncrement F]
  simp only [chainIncrement_smul]
  have hterm : ∀ k : Fin n,
      Real.negMulLog (c * chainIncrement F k) =
        c * Real.negMulLog (chainIncrement F k) - c * Real.log c * chainIncrement F k := by
    intro k
    rcases eq_or_ne (chainIncrement F k) 0 with h0 | hne
    · rw [h0]
      simp
    · rw [Real.negMulLog_def]
      dsimp only
      rw [Real.log_mul (ne_of_gt hc) hne]
      ring
  simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum]
  ring

/-- Standardized grading function `\hat{F}(i) = (F(i) - F(0)) / (F(n) - F(0))` with range
`[0, 1]`. -/
noncomputable def standardizedGF {n : ℕ} (F : Fin (n + 1) → ℝ) (i : Fin (n + 1)) : ℝ :=
  (F i - F 0) / (F (Fin.last n) - F 0)

theorem standardizedGF_apply {n : ℕ} (F : Fin (n + 1) → ℝ) (i : Fin (n + 1)) :
    standardizedGF F i = (F i - F 0) / (F (Fin.last n) - F 0) :=
  rfl

@[simp]
theorem standardizedGF_zero {n : ℕ} (F : Fin (n + 1) → ℝ) :
    standardizedGF F 0 = 0 := by
  simp [standardizedGF_apply]

@[simp]
theorem standardizedGF_last {n : ℕ} {F : Fin (n + 1) → ℝ} (hF : F 0 < F (Fin.last n)) :
    standardizedGF F (Fin.last n) = 1 := by
  rw [standardizedGF_apply, div_self (ne_of_gt (sub_pos.mpr hF))]

theorem strictMono_standardizedGF {n : ℕ} {F : Fin (n + 1) → ℝ} (hF : StrictMono F) :
    StrictMono (standardizedGF F) := by
  intro i j hij
  have hn_pos : (0 : Fin (n + 1)) < Fin.last n := by
    rw [Fin.lt_def]
    have hij' : (i : ℕ) < (j : ℕ) := hij
    have hj' : (j : ℕ) ≤ n := Nat.le_of_lt_succ j.2
    simp only [Fin.val_zero, Fin.val_last]
    omega
  have hspan : 0 < F (Fin.last n) - F 0 := sub_pos.mpr (hF hn_pos)
  rw [standardizedGF_apply, standardizedGF_apply, div_lt_div_iff_of_pos_right hspan,
    sub_lt_sub_iff_right]
  exact hF hij

/-- Disorder entropy `\mathcal{H}(\hat{F})\vert_W := \mathcal{D}(\hat{F} \Vert I)\vert_W`. -/
noncomputable def disorderEntropy {n : ℕ} (F : Fin (n + 1) → ℝ) : ℝ :=
  chainRelDiv (standardizedGF F) (ordinalGF n)

theorem disorderEntropy_def {n : ℕ} (F : Fin (n + 1) → ℝ) :
    disorderEntropy F = chainRelDiv (standardizedGF F) (ordinalGF n) :=
  rfl

/-- Connection between relative divergence from `I` and disorder entropy:
`\mathcal{D}(F \Vert I)\vert_W = (M - m)\mathcal{H}(\hat{F})\vert_W - (M - m)\ln(M - m)`. -/
theorem chainRelDiv_ordinal_eq_disorderEntropy {n : ℕ} {F : Fin (n + 1) → ℝ}
    (hF : F 0 < F (Fin.last n)) :
    chainRelDiv F (ordinalGF n) =
      (F (Fin.last n) - F 0) * disorderEntropy F -
        (F (Fin.last n) - F 0) * Real.log (F (Fin.last n) - F 0) := by
  have hspan : 0 < F (Fin.last n) - F 0 := sub_pos.mpr hF
  have hspan_ne : F (Fin.last n) - F 0 ≠ 0 := ne_of_gt hspan
  have hdecomp : (fun i : Fin (n + 1) ↦ F 0 + (F (Fin.last n) - F 0) * standardizedGF F i) = F := by
    ext i
    rw [standardizedGF_apply, mul_div_cancel₀ _ hspan_ne]
    ring
  calc
    chainRelDiv F (ordinalGF n)
        = chainRelDiv (fun i ↦ F 0 + (F (Fin.last n) - F 0) * standardizedGF F i)
            (fun i ↦ 0 + ordinalGF n i) := by
          simp only [zero_add]
          rw [hdecomp]
    _ = chainRelDiv (fun i ↦ (F (Fin.last n) - F 0) * standardizedGF F i) (ordinalGF n) :=
          chainRelDiv_add_const (F 0) 0 _ _
    _ = (F (Fin.last n) - F 0) * chainRelDiv (standardizedGF F) (ordinalGF n) -
          (F (Fin.last n) - F 0) * (standardizedGF F (Fin.last n) - standardizedGF F 0) *
            Real.log (F (Fin.last n) - F 0) :=
          chainRelDiv_smul_ordinal hspan (standardizedGF F)
    _ = (F (Fin.last n) - F 0) * disorderEntropy F -
          (F (Fin.last n) - F 0) * Real.log (F (Fin.last n) - F 0) := by
          rw [standardizedGF_last hF, standardizedGF_zero, sub_zero, mul_one, disorderEntropy_def]

/-! ### Countable Discrete Chain (`ℤ`) Relative Divergence -/

/-- Discrete relative divergence `\mathcal{D}(F \Vert G)\vert_W` on a countable chain indexed by
`ℤ`, defined as `-\sum_{k=-\infty}^{\infty} \ln(\Delta_k F / \Delta_k G) \Delta_k F`. -/
noncomputable def countableRelDiv (F G : ℤ → ℝ) : ℝ :=
  -∑' k : ℤ, Real.log ((F k - F (k - 1)) / (G k - G (k - 1))) * (F k - F (k - 1))

theorem countableRelDiv_def (F G : ℤ → ℝ) :
    countableRelDiv F G =
      -∑' k : ℤ, Real.log ((F k - F (k - 1)) / (G k - G (k - 1))) * (F k - F (k - 1)) :=
  rfl

/-- Shift invariance on `ℤ`: `\mathcal{D}((c + F) \Vert (c + G))\vert_W =
\mathcal{D}(F \Vert G)\vert_W`. -/
@[simp]
theorem countableRelDiv_add_const (c₁ c₂ : ℝ) (F G : ℤ → ℝ) :
    countableRelDiv (fun k ↦ c₁ + F k) (fun k ↦ c₂ + G k) = countableRelDiv F G := by
  simp only [countableRelDiv_def]
  congr 1
  refine tsum_congr fun k ↦ ?_
  ring_nf

/-- Positive homogeneity on `ℤ`: `\mathcal{D}(c F \Vert c G)\vert_W =
c \mathcal{D}(F \Vert G)\vert_W` for `c > 0`. -/
theorem countableRelDiv_smul_smul {c : ℝ} (hc : 0 < c) (F G : ℤ → ℝ) :
    countableRelDiv (fun k ↦ c * F k) (fun k ↦ c * G k) = c * countableRelDiv F G := by
  have hc0 : c ≠ 0 := ne_of_gt hc
  simp only [countableRelDiv_def]
  have hterm : (fun k : ℤ ↦
      Real.log ((c * F k - c * F (k - 1)) / (c * G k - c * G (k - 1))) *
        (c * F k - c * F (k - 1))) =
      fun k : ℤ ↦
        c * (Real.log ((F k - F (k - 1)) / (G k - G (k - 1))) * (F k - F (k - 1))) := by
    ext k
    have hsubF : c * F k - c * F (k - 1) = c * (F k - F (k - 1)) := by ring
    have hsubG : c * G k - c * G (k - 1) = c * (G k - G (k - 1)) := by ring
    rw [hsubF, hsubG, mul_div_mul_left _ _ hc0]
    ring
  rw [hterm, tsum_mul_left]
  ring

/-- Scaling against the ordinal function on `ℤ`: when the increment series
and divergence series are summable with total increment `∑' k, (F k - F (k - 1)) = M - m`,
`\mathcal{D}(c F \Vert I)\vert_W = c \mathcal{D}(F \Vert I)\vert_W - c (M - m) \ln c`. -/
theorem countableRelDiv_smul_ordinal {c m M : ℝ} (hc : 0 < c) (F : ℤ → ℝ)
    (hsumInc : Summable fun k : ℤ ↦ F k - F (k - 1))
    (htot : ∑' k : ℤ, (F k - F (k - 1)) = M - m)
    (hsumDiv : Summable fun k : ℤ ↦ Real.log (F k - F (k - 1)) * (F k - F (k - 1))) :
    countableRelDiv (fun k ↦ c * F k) countableOrdinalGF =
      c * countableRelDiv F countableOrdinalGF - c * (M - m) * Real.log c := by
  have hord : ∀ k : ℤ, countableOrdinalGF k - countableOrdinalGF (k - 1) = 1 := by
    intro k
    simp [countableOrdinalGF_apply]
  have hlogc : ∀ k : ℤ, F k - F (k - 1) ≠ 0 →
      Real.log (c * (F k - F (k - 1))) = Real.log c + Real.log (F k - F (k - 1)) := by
    intro k hk
    exact Real.log_mul (ne_of_gt hc) hk
  have hterm : (fun k : ℤ ↦
      Real.log (c * F k - c * F (k - 1)) * (c * F k - c * F (k - 1))) =
      fun k : ℤ ↦
        (c * Real.log c) * (F k - F (k - 1)) +
          c * (Real.log (F k - F (k - 1)) * (F k - F (k - 1))) := by
    ext k
    have hsub : c * F k - c * F (k - 1) = c * (F k - F (k - 1)) := by ring
    rw [hsub]
    by_cases hk : F k - F (k - 1) = 0
    · simp [hk]
    · rw [hlogc k hk]
      ring
  have hsum1 : Summable fun k : ℤ ↦ (c * Real.log c) * (F k - F (k - 1)) :=
    hsumInc.mul_left _
  have hsum2 : Summable fun k : ℤ ↦ c * (Real.log (F k - F (k - 1)) * (F k - F (k - 1))) :=
    hsumDiv.mul_left _
  simp only [countableRelDiv_def, hord, div_one]
  rw [hterm, Summable.tsum_add hsum1 hsum2, tsum_mul_left, tsum_mul_left, htot]
  ring

/-! ### Lemma 1: Maximum Shannon Entropy -/

/-- **Lemma 1 (upper bound)**: For any probability distribution `p : Fin n → ℝ` (`0 ≤ p i`,
`\sum_{i=1}^n p_i = 1`), the Shannon entropy `-\sum_{i=1}^n p_i \ln p_i` is bounded above by
`\ln n`. -/
theorem shannonEntropy_le_log {n : ℕ} (p : Fin n → ℝ) (hp0 : ∀ i, 0 ≤ p i)
    (hpsum : ∑ i : Fin n, p i = 1) :
    ∑ i : Fin n, Real.negMulLog (p i) ≤ Real.log n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp at hpsum
  · have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    let pmfP : PMF (Fin n) :=
      PMF.ofFintype (fun i ↦ ENNReal.ofReal (p i)) (by
        rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ hp0 i), hpsum, ENNReal.ofReal_one])
    have hrel : InformationTheory.pmfShannonEntropyReal pmfP =
        ∑ i : Fin n, Real.negMulLog (p i) := by
      rw [InformationTheory.pmfShannonEntropyReal_def]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [pmfP, ENNReal.toReal_ofReal (hp0 i)]
    calc
      ∑ i : Fin n, Real.negMulLog (p i) = InformationTheory.pmfShannonEntropyReal pmfP := hrel.symm
      _ ≤ Real.log (Fintype.card (Fin n)) :=
        InformationTheory.pmfShannonEntropyReal_le_log_card pmfP
      _ = Real.log n := by simp

/-- **Lemma 1 (equality characterization)**: For `n ≥ 1`, a probability distribution
`p : Fin n → ℝ` achieves the maximum Shannon entropy `\ln n` if and only if `p_i = 1 / n` for
all `i`. -/
theorem shannonEntropy_eq_log_iff {n : ℕ} (hn : 0 < n) (p : Fin n → ℝ) (hp0 : ∀ i, 0 ≤ p i)
    (hpsum : ∑ i : Fin n, p i = 1) :
    ∑ i : Fin n, Real.negMulLog (p i) = Real.log n ↔ ∀ i : Fin n, p i = (n : ℝ)⁻¹ := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let pmfP : PMF (Fin n) :=
    PMF.ofFintype (fun i ↦ ENNReal.ofReal (p i)) (by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ hp0 i), hpsum, ENNReal.ofReal_one])
  have hrel : InformationTheory.pmfShannonEntropyReal pmfP =
      ∑ i : Fin n, Real.negMulLog (p i) := by
    rw [InformationTheory.pmfShannonEntropyReal_def]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [pmfP, ENNReal.toReal_ofReal (hp0 i)]
  rw [← hrel, show (Real.log n : ℝ) = Real.log (Fintype.card (Fin n)) by simp,
    InformationTheory.pmfShannonEntropyReal_eq_log_card_iff]
  constructor
  · intro h i
    have hi := congr_arg (fun q : PMF (Fin n) ↦ (q i).toReal) h
    simp only [pmfP, PMF.ofFintype_apply, PMF.uniformFintype_apply, Fintype.card_fin,
      ENNReal.toReal_ofReal (hp0 i), ENNReal.toReal_inv, ENNReal.toReal_natCast] at hi
    exact hi
  · intro h
    ext i
    simp [pmfP, PMF.uniformFintype_apply, h i, ENNReal.ofReal_inv_of_pos (Nat.cast_pos.mpr hn)]

/-! ### Lemma 2: Piecewise-Linear Maximizer with Prescribed Knot Values -/

theorem exists_knotIntervalIndex {K m : ℕ} (knots : Fin (K + 1) → ℕ)
    (hk0 : knots 0 = 0) (hmono : StrictMono knots) (hm0 : 0 < m) (hmLast : m ≤ knots (Fin.last K)) :
    ∃ k : Fin K, knots k.castSucc < m ∧ m ≤ knots k.succ := by
  induction K with
  | zero =>
    rw [Fin.last_zero, hk0] at hmLast
    omega
  | succ K' ih =>
    by_cases hle : m ≤ knots (Fin.last K').castSucc
    · obtain ⟨k', hk'1, hk'2⟩ :=
        ih (fun j ↦ knots j.castSucc) hk0
          (fun a b hab ↦ hmono (Fin.castSucc_lt_castSucc_iff.mpr hab)) hle
      exact ⟨k'.castSucc, hk'1, hk'2⟩
    · refine ⟨Fin.last K', Nat.lt_of_not_ge hle, ?_⟩
      rw [Fin.succ_last]
      exact hmLast

/-- Auxiliary helper locating the unique interval index `k : Fin K` with `knots k.castSucc < i`
and `i ≤ knots k.succ` for `0 < i ≤ n` when `0 = knots 0 < knots 1 < ... < knots K = n`. -/
noncomputable def knotIntervalIndex {K n : ℕ} (knots : Fin (K + 1) → ℕ)
    (hk0 : knots 0 = 0) (hkLast : knots (Fin.last K) = n) (hmono : StrictMono knots)
    (i : Fin (n + 1)) (hi : 0 < (i : ℕ)) : Fin K := by
  classical
  exact Classical.choose (exists_knotIntervalIndex knots hk0 hmono hi
    (hkLast.symm ▸ Nat.lt_succ_iff.mp i.2))

theorem knotIntervalIndex_spec {K n : ℕ} (knots : Fin (K + 1) → ℕ)
    (hk0 : knots 0 = 0) (hkLast : knots (Fin.last K) = n) (hmono : StrictMono knots)
    (i : Fin (n + 1)) (hi : 0 < (i : ℕ)) :
    knots (knotIntervalIndex knots hk0 hkLast hmono i hi).castSucc < (i : ℕ) ∧
      (i : ℕ) ≤ knots (knotIntervalIndex knots hk0 hkLast hmono i hi).succ := by
  classical
  exact Classical.choose_spec (exists_knotIntervalIndex knots hk0 hmono hi
    (hkLast.symm ▸ Nat.lt_succ_iff.mp i.2))

theorem knotIntervalIndex_unique {K : ℕ} {knots : Fin (K + 1) → ℕ}
    (hmono : StrictMono knots) {k₁ k₂ : Fin K} {m : ℕ}
    (h1a : knots k₁.castSucc < m) (h1b : m ≤ knots k₁.succ)
    (h2a : knots k₂.castSucc < m) (h2b : m ≤ knots k₂.succ) :
    k₁ = k₂ := by
  rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
  · have hle : k₁.succ ≤ k₂.castSucc := Fin.succ_le_castSucc_iff.mpr hlt
    have hk : knots k₁.succ ≤ knots k₂.castSucc := hmono.monotone hle
    omega
  · rfl
  · have hle : k₂.succ ≤ k₁.castSucc := Fin.succ_le_castSucc_iff.mpr hgt
    have hk : knots k₂.succ ≤ knots k₁.castSucc := hmono.monotone hle
    omega

/-- Piecewise-linear grading function interpolating prescribed
knot values `vals : Fin (K + 1) → ℝ` at `0 = knots 0 < knots 1 < ... < knots K = n`:
on `I_k = (knots (k - 1), knots k]`, `F*(i) = a_k + b_k i` with
`b_k = (vals k - vals (k - 1)) / (knots k - knots (k - 1))` and
`a_k = vals (k - 1) - b_k * knots (k - 1)`. -/
noncomputable def piecewiseLinearGF {K n : ℕ} (knots : Fin (K + 1) → ℕ)
    (vals : Fin (K + 1) → ℝ) (hk0 : knots 0 = 0) (hkLast : knots (Fin.last K) = n)
    (hmono : StrictMono knots) (i : Fin (n + 1)) : ℝ :=
  if hi : 0 < (i : ℕ) then
    let k := knotIntervalIndex knots hk0 hkLast hmono i hi
    let bk := (vals k.succ - vals k.castSucc) /
      ((knots k.succ : ℝ) - (knots k.castSucc : ℝ))
    let ak := vals k.castSucc - bk * (knots k.castSucc : ℝ)
    ak + bk * (i : ℝ)
  else
    vals 0

/-- Evaluation of `piecewiseLinearGF` on the `k`-th interval `(knots k.castSucc, knots k.succ]`. -/
theorem piecewiseLinearGF_of_mem_Ioc {K n : ℕ} (knots : Fin (K + 1) → ℕ)
    (vals : Fin (K + 1) → ℝ) (hk0 : knots 0 = 0) (hkLast : knots (Fin.last K) = n)
    (hmono : StrictMono knots) (k : Fin K) (i : Fin (n + 1))
    (hlo : knots k.castSucc < (i : ℕ)) (hhi : (i : ℕ) ≤ knots k.succ) :
    piecewiseLinearGF knots vals hk0 hkLast hmono i =
      (vals k.castSucc -
        ((vals k.succ - vals k.castSucc) / ((knots k.succ : ℝ) - (knots k.castSucc : ℝ))) *
          (knots k.castSucc : ℝ)) +
        ((vals k.succ - vals k.castSucc) / ((knots k.succ : ℝ) - (knots k.castSucc : ℝ))) *
          (i : ℝ) := by
  have hi : 0 < (i : ℕ) := lt_of_le_of_lt (Nat.zero_le _) hlo
  rw [piecewiseLinearGF, dite_eq_left]
  swap
  · exact hi
  dsimp only
  have hspec := knotIntervalIndex_spec knots hk0 hkLast hmono i hi
  have hk_eq : knotIntervalIndex knots hk0 hkLast hmono i hi = k :=
    knotIntervalIndex_unique hmono hspec.1 hspec.2 hlo hhi
  rw [hk_eq]

/-- At `i = 0`, `piecewiseLinearGF` equals `vals 0`. -/
@[simp]
theorem piecewiseLinearGF_zero {K n : ℕ} (knots : Fin (K + 1) → ℕ)
    (vals : Fin (K + 1) → ℝ) (hk0 : knots 0 = 0) (hkLast : knots (Fin.last K) = n)
    (hmono : StrictMono knots) :
    piecewiseLinearGF knots vals hk0 hkLast hmono 0 = vals 0 := by
  simp [piecewiseLinearGF]

/-- `piecewiseLinearGF` matches every prescribed knot value `vals k` at `knots k`. -/
theorem piecewiseLinearGF_knot {K n : ℕ} (knots : Fin (K + 1) → ℕ)
    (vals : Fin (K + 1) → ℝ) (hk0 : knots 0 = 0) (hkLast : knots (Fin.last K) = n)
    (hmono : StrictMono knots) (k : Fin (K + 1)) :
    piecewiseLinearGF knots vals hk0 hkLast hmono
      ⟨knots k, Nat.lt_succ_of_le (hkLast ▸ hmono.monotone (Fin.le_last k))⟩ = vals k := by
  refine Fin.cases ?_ ?_ k
  · have hidx : (⟨knots 0, Nat.lt_succ_of_le (hkLast ▸ hmono.monotone (Fin.le_last 0))⟩ :
        Fin (n + 1)) = 0 := by
      ext
      exact hk0
    rw [hidx, piecewiseLinearGF_zero]
  · intro j
    have hlt : knots j.castSucc < knots j.succ := hmono Fin.castSucc_lt_succ
    have hden : (knots j.succ : ℝ) - (knots j.castSucc : ℝ) ≠ 0 :=
      sub_ne_zero.mpr (by exact_mod_cast ne_of_gt hlt)
    rw [piecewiseLinearGF_of_mem_Ioc knots vals hk0 hkLast hmono j _ hlt (le_refl _)]
    simp only
    calc
      vals j.castSucc -
          (vals j.succ - vals j.castSucc) / ((knots j.succ : ℝ) - (knots j.castSucc : ℝ)) *
            (knots j.castSucc : ℝ) +
          (vals j.succ - vals j.castSucc) / ((knots j.succ : ℝ) - (knots j.castSucc : ℝ)) *
            (knots j.succ : ℝ)
        = vals j.castSucc +
            (vals j.succ - vals j.castSucc) / ((knots j.succ : ℝ) - (knots j.castSucc : ℝ)) *
              ((knots j.succ : ℝ) - (knots j.castSucc : ℝ)) := by ring
      _ = vals j.castSucc + (vals j.succ - vals j.castSucc) := by rw [div_mul_cancel₀ _ hden]
      _ = vals j.succ := by ring

/-- On step `i` inside `I_k = (knots k.castSucc, knots k.succ]`, the unit increment of
`piecewiseLinearGF` is constant and equal to `\Delta_k M / \Delta_k n`. -/
theorem chainIncrement_piecewiseLinearGF {K n : ℕ} (knots : Fin (K + 1) → ℕ)
    (vals : Fin (K + 1) → ℝ) (hk0 : knots 0 = 0) (hkLast : knots (Fin.last K) = n)
    (hmono : StrictMono knots) (k : Fin K) (i : Fin n)
    (hlo : knots k.castSucc ≤ (i : ℕ)) (hhi : (i : ℕ) + 1 ≤ knots k.succ) :
    chainIncrement (piecewiseLinearGF knots vals hk0 hkLast hmono) i =
      (vals k.succ - vals k.castSucc) / ((knots k.succ : ℝ) - (knots k.castSucc : ℝ)) := by
  rw [chainIncrement_apply]
  have hsucc_lo : knots k.castSucc < (i.succ : ℕ) := by
    simp only [Fin.val_succ]
    omega
  have hsucc_hi : (i.succ : ℕ) ≤ knots k.succ := by
    simp only [Fin.val_succ]
    exact hhi
  rw [piecewiseLinearGF_of_mem_Ioc knots vals hk0 hkLast hmono k i.succ hsucc_lo hsucc_hi]
  rcases Nat.eq_or_lt_of_le hlo with hleft | hstrict_lo
  · have hcast_eq : i.castSucc =
        ⟨knots k.castSucc,
          Nat.lt_succ_of_le (hkLast ▸ hmono.monotone (Fin.le_last k.castSucc))⟩ := by
      ext
      simp only [Fin.val_castSucc]
      exact hleft.symm
    rw [hcast_eq, piecewiseLinearGF_knot]
    simp only [Fin.val_succ, ← hleft, Nat.cast_add, Nat.cast_one]
    ring
  · have hcast_lo : knots k.castSucc < (i.castSucc : ℕ) := by
      simp only [Fin.val_castSucc]
      exact hstrict_lo
    have hcast_hi : (i.castSucc : ℕ) ≤ knots k.succ := by
      simp only [Fin.val_castSucc]
      omega
    rw [piecewiseLinearGF_of_mem_Ioc knots vals hk0 hkLast hmono k i.castSucc hcast_lo hcast_hi]
    simp only [Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one]
    ring

/-- When the prescribed knot values `vals` are strictly increasing, `piecewiseLinearGF` is a
strictly monotone grading function on `{0, 1, ..., n}`. -/
theorem strictMono_piecewiseLinearGF {K n : ℕ} (knots : Fin (K + 1) → ℕ)
    (vals : Fin (K + 1) → ℝ) (hk0 : knots 0 = 0) (hkLast : knots (Fin.last K) = n)
    (hmono : StrictMono knots) (hvals : StrictMono vals) :
    StrictMono (piecewiseLinearGF knots vals hk0 hkLast hmono) := by
  refine Fin.strictMono_iff_lt_succ.mpr fun i ↦ ?_
  have hipos : 0 < (i.succ : ℕ) := Nat.succ_pos _
  set k := knotIntervalIndex knots hk0 hkLast hmono i.succ hipos
  have hspec : knots k.castSucc < (i.succ : ℕ) ∧ (i.succ : ℕ) ≤ knots k.succ :=
    knotIntervalIndex_spec knots hk0 hkLast hmono i.succ hipos
  simp only [Fin.val_succ] at hspec
  have hinc := chainIncrement_piecewiseLinearGF knots vals hk0 hkLast hmono k i
    (by omega) hspec.2
  rw [chainIncrement_apply] at hinc
  rw [← sub_pos, hinc]
  exact div_pos (sub_pos.mpr (hvals Fin.castSucc_lt_succ))
    (sub_pos.mpr (Nat.cast_lt.mpr (hmono Fin.castSucc_lt_succ)))

/-- Partition the sum over `i : Fin n` into intervals `(knots k.castSucc, knots k.succ]`. -/
private theorem sum_fin_eq_sum_knotIntervals {K n : ℕ} (knots : Fin (K + 1) → ℕ)
    (hk0 : knots 0 = 0) (hkLast : knots (Fin.last K) = n) (hmono : StrictMono knots)
    (g : Fin n → ℝ) :
    ∑ i : Fin n, g i =
      ∑ k : Fin K, ∑ i ∈ Finset.univ.filter
        (fun i : Fin n ↦ knots k.castSucc ≤ (i : ℕ) ∧ (i : ℕ) + 1 ≤ knots k.succ), g i := by
  symm
  rw [← Finset.sum_biUnion]
  · congr 1
    ext i
    simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_filter, true_and, iff_true]
    have hipos : 0 < (i.succ : ℕ) := Nat.succ_pos _
    refine ⟨knotIntervalIndex knots hk0 hkLast hmono i.succ hipos, ?_⟩
    have hspec := knotIntervalIndex_spec knots hk0 hkLast hmono i.succ hipos
    simp only [Fin.val_succ] at hspec
    exact ⟨by omega, hspec.2⟩
  · intro k₁ _ k₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro i hi₁ hi₂
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi₁ hi₂
    apply hne
    exact knotIntervalIndex_unique hmono (m := (i : ℕ) + 1) (by omega) hi₁.2 (by omega) hi₂.2

/-- The number of steps in interval `k` equals `knots k.succ - knots k.castSucc`. -/
private theorem card_knotInterval {K n : ℕ} (knots : Fin (K + 1) → ℕ)
    (hkLast : knots (Fin.last K) = n) (hmono : StrictMono knots) (k : Fin K) :
    (Finset.univ.filter
      (fun i : Fin n ↦ knots k.castSucc ≤ (i : ℕ) ∧ (i : ℕ) + 1 ≤ knots k.succ)).card =
      knots k.succ - knots k.castSucc := by
  have hbij :
      (Finset.univ.filter
        (fun i : Fin n ↦ knots k.castSucc ≤ (i : ℕ) ∧ (i : ℕ) + 1 ≤ knots k.succ)).card =
      (Finset.Ico (knots k.castSucc) (knots k.succ)).card := by
    refine Finset.card_bij (fun i _ ↦ (i : ℕ)) ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      exact Finset.mem_Ico.mpr ⟨hi.1, by omega⟩
    · intro i₁ _ i₂ _ h
      exact Fin.ext h
    · intro m hm
      rw [Finset.mem_Ico] at hm
      have hmlt : m < n := lt_of_lt_of_le hm.2 (hkLast ▸ hmono.monotone (Fin.le_last k.succ))
      refine ⟨⟨m, hmlt⟩, ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hm.1, hm.2⟩
  rw [hbij, Nat.card_Ico]

/-- **Lemma 2 (value of piecewise-linear maximizer)**: for `0 = n_0 < n_1 < ... < n_K = n` and
`m = M_0 < M_1 < ... < M_K = M`, `piecewiseLinearGF` has divergence
`\sum_{k=1}^K [\Delta_k M \ln(\Delta_k n) - \Delta_k M \ln(\Delta_k M)]`. -/
theorem chainRelDiv_piecewiseLinearGF {K n : ℕ} (knots : Fin (K + 1) → ℕ)
    (vals : Fin (K + 1) → ℝ) (hk0 : knots 0 = 0) (hkLast : knots (Fin.last K) = n)
    (hmono : StrictMono knots) (hvals : StrictMono vals) :
    chainRelDiv (piecewiseLinearGF knots vals hk0 hkLast hmono) (ordinalGF n) =
      ∑ k : Fin K,
        ((vals k.succ - vals k.castSucc) *
            Real.log ((knots k.succ : ℝ) - (knots k.castSucc : ℝ)) -
          (vals k.succ - vals k.castSucc) * Real.log (vals k.succ - vals k.castSucc)) := by
  rw [chainRelDiv_ordinal, sum_fin_eq_sum_knotIntervals knots hk0 hkLast hmono]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hconst : ∀ i ∈ Finset.univ.filter
      (fun i : Fin n ↦ knots k.castSucc ≤ (i : ℕ) ∧ (i : ℕ) + 1 ≤ knots k.succ),
      Real.negMulLog (chainIncrement (piecewiseLinearGF knots vals hk0 hkLast hmono) i) =
        Real.negMulLog
          ((vals k.succ - vals k.castSucc) / ((knots k.succ : ℝ) - (knots k.castSucc : ℝ))) := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    rw [chainIncrement_piecewiseLinearGF knots vals hk0 hkLast hmono k i hi.1 hi.2]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const,
    card_knotInterval knots hkLast hmono k, nsmul_eq_mul]
  have hle : knots k.castSucc ≤ knots k.succ :=
    Nat.le_of_lt (hmono Fin.castSucc_lt_succ)
  have hsubNat : ((knots k.succ - knots k.castSucc : ℕ) : ℝ) =
      (knots k.succ : ℝ) - (knots k.castSucc : ℝ) :=
    Nat.cast_sub hle
  have hdn_pos : 0 < (knots k.succ : ℝ) - (knots k.castSucc : ℝ) :=
    sub_pos.mpr (Nat.cast_lt.mpr (hmono Fin.castSucc_lt_succ))
  have hdm_pos : 0 < vals k.succ - vals k.castSucc :=
    sub_pos.mpr (hvals Fin.castSucc_lt_succ)
  rw [hsubNat, Real.negMulLog_def]
  dsimp only
  rw [Real.log_div (ne_of_gt hdm_pos) (ne_of_gt hdn_pos)]
  field_simp [ne_of_gt hdn_pos]
  ring

/-- Sum of `chainIncrement F` across the `k`-th knot interval equals `vals k.succ - vals k.castSucc`
whenever `F` agrees with `vals` at the knots. -/
private theorem sum_chainIncrement_knotInterval {K n : ℕ} (knots : Fin (K + 1) → ℕ)
    (vals : Fin (K + 1) → ℝ) (hkLast : knots (Fin.last K) = n) (hmono : StrictMono knots)
    (F : Fin (n + 1) → ℝ)
    (hknots : ∀ k : Fin (K + 1),
      F ⟨knots k, Nat.lt_succ_of_le (hkLast ▸ hmono.monotone (Fin.le_last k))⟩ = vals k)
    (k : Fin K) :
    ∑ i ∈ Finset.univ.filter
      (fun i : Fin n ↦ knots k.castSucc ≤ (i : ℕ) ∧ (i : ℕ) + 1 ≤ knots k.succ),
      chainIncrement F i = vals k.succ - vals k.castSucc := by
  have ha : knots k.castSucc ≤ n := hkLast ▸ hmono.monotone (Fin.le_last k.castSucc)
  have hb : knots k.succ ≤ n := hkLast ▸ hmono.monotone (Fin.le_last k.succ)
  have hab : knots k.castSucc ≤ knots k.succ := Nat.le_of_lt (hmono Fin.castSucc_lt_succ)
  let seq : ℕ → ℝ := fun d ↦
    F ⟨min (knots k.castSucc + d) n, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩
  have hbij :
      ∑ i ∈ Finset.univ.filter
        (fun i : Fin n ↦ knots k.castSucc ≤ (i : ℕ) ∧ (i : ℕ) + 1 ≤ knots k.succ),
        chainIncrement F i =
      ∑ d ∈ Finset.range (knots k.succ - knots k.castSucc), (seq (d + 1) - seq d) := by
    refine Finset.sum_bij (fun i _ ↦ (i : ℕ) - knots k.castSucc) ?_ ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      exact Finset.mem_range.mpr (by omega)
    · intro i₁ hi₁ i₂ hi₂ h
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi₁ hi₂
      ext
      omega
    · intro d hd
      rw [Finset.mem_range] at hd
      refine ⟨⟨knots k.castSucc + d, by omega⟩, ?_, by simp⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      omega
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      simp only [seq, chainIncrement_apply]
      congr 2 <;> (ext; simp; omega)
  rw [hbij, Finset.sum_range_sub]
  have htop : seq (knots k.succ - knots k.castSucc) = vals k.succ := by
    have heq : min (knots k.castSucc + (knots k.succ - knots k.castSucc)) n = knots k.succ := by
      omega
    have hfin : (⟨min (knots k.castSucc + (knots k.succ - knots k.castSucc)) n,
        Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩ : Fin (n + 1)) =
        ⟨knots k.succ, Nat.lt_succ_of_le hb⟩ := by
      ext
      exact heq
    dsimp only [seq]
    rw [hfin]
    exact hknots k.succ
  have hbot : seq 0 = vals k.castSucc := by
    have heq : min (knots k.castSucc + 0) n = knots k.castSucc := by omega
    have hfin : (⟨min (knots k.castSucc + 0) n,
        Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩ : Fin (n + 1)) =
        ⟨knots k.castSucc, Nat.lt_succ_of_le ha⟩ := by
      ext
      exact heq
    dsimp only [seq]
    rw [hfin]
    exact hknots k.castSucc
  rw [htop, hbot]

/-- Pointwise Gibbs inequality on a knot interval:
`x - ΔM * Δn⁻¹ ≤ x * log (x / ΔM) - x * log (Δn⁻¹)`, with strict inequality whenever
`x ≠ ΔM / Δn`. -/
private theorem knotInterval_gibbs_pt {x ΔM Δn : ℝ} (hx : 0 < x) (hΔM : 0 < ΔM) (hΔn : 0 < Δn) :
    x - ΔM * Δn⁻¹ ≤ x * Real.log (x / ΔM) - x * Real.log (Δn⁻¹) := by
  have hq_pos : 0 < x / ΔM := div_pos hx hΔM
  have hlog := Real.self_sub_one_le_mul_log (x := (x / ΔM) / Δn⁻¹)
    (le_of_lt (div_pos hq_pos (inv_pos.mpr hΔn)))
  have hmul := mul_le_mul_of_nonneg_left hlog (le_of_lt (mul_pos hΔM (inv_pos.mpr hΔn)))
  rw [Real.log_div (ne_of_gt hq_pos) (ne_of_gt (inv_pos.mpr hΔn))] at hmul
  have hlin : (ΔM * Δn⁻¹) * ((x / ΔM) / Δn⁻¹ - 1) = x - ΔM * Δn⁻¹ := by
    field_simp [ne_of_gt hΔM, ne_of_gt hΔn]
  have hrhs : (ΔM * Δn⁻¹) *
      (((x / ΔM) / Δn⁻¹) * (Real.log (x / ΔM) - Real.log (Δn⁻¹))) =
      x * Real.log (x / ΔM) - x * Real.log (Δn⁻¹) := by
    field_simp [ne_of_gt hΔM, ne_of_gt hΔn]
  linarith

private theorem knotInterval_gibbs_pt_strict {x ΔM Δn : ℝ} (hx : 0 < x) (hΔM : 0 < ΔM)
    (hΔn : 0 < Δn) (hne : x ≠ ΔM / Δn) :
    x - ΔM * Δn⁻¹ < x * Real.log (x / ΔM) - x * Real.log (Δn⁻¹) := by
  have hq_pos : 0 < x / ΔM := div_pos hx hΔM
  have hx_ne : (x / ΔM) / Δn⁻¹ ≠ 1 := by
    intro hx1
    apply hne
    field_simp [ne_of_gt hΔM, ne_of_gt hΔn] at hx1 ⊢
    exact hx1
  have hstrict := Real.self_sub_one_lt_mul_log
    (le_of_lt (div_pos hq_pos (inv_pos.mpr hΔn))) hx_ne
  have hmul := mul_lt_mul_of_pos_left hstrict (mul_pos hΔM (inv_pos.mpr hΔn))
  rw [Real.log_div (ne_of_gt hq_pos) (ne_of_gt (inv_pos.mpr hΔn))] at hmul
  have hlin : (ΔM * Δn⁻¹) * ((x / ΔM) / Δn⁻¹ - 1) = x - ΔM * Δn⁻¹ := by
    field_simp [ne_of_gt hΔM, ne_of_gt hΔn]
  have hrhs : (ΔM * Δn⁻¹) *
      (((x / ΔM) / Δn⁻¹) * (Real.log (x / ΔM) - Real.log (Δn⁻¹))) =
      x * Real.log (x / ΔM) - x * Real.log (Δn⁻¹) := by
    field_simp [ne_of_gt hΔM, ne_of_gt hΔn]
  linarith

private theorem knotInterval_entropy_le {n : ℕ} (S : Finset (Fin n)) (f : Fin n → ℝ)
    {ΔM Δn : ℝ} (hΔM : 0 < ΔM) (hΔn : 0 < Δn) (hf : ∀ i ∈ S, 0 < f i)
    (hcard : (S.card : ℝ) = Δn) (hsum : ∑ i ∈ S, f i = ΔM) :
    ∑ i ∈ S, Real.negMulLog (f i) ≤ ΔM * Real.log Δn - ΔM * Real.log ΔM := by
  have hgibbs : ∑ i ∈ S, (f i - ΔM * Δn⁻¹) ≤
      ∑ i ∈ S, (f i * Real.log (f i / ΔM) - f i * Real.log (Δn⁻¹)) :=
    Finset.sum_le_sum fun i hi ↦ knotInterval_gibbs_pt (hf i hi) hΔM hΔn
  have hsum_lhs : ∑ i ∈ S, (f i - ΔM * Δn⁻¹) = 0 := by
    rw [Finset.sum_sub_distrib, hsum, Finset.sum_const, nsmul_eq_mul, hcard]
    field_simp [ne_of_gt hΔn]
    ring
  rw [hsum_lhs] at hgibbs
  have hexpand : ∑ i ∈ S, Real.negMulLog (f i) =
      ΔM * Real.log Δn - ΔM * Real.log ΔM -
        ∑ i ∈ S, (f i * Real.log (f i / ΔM) - f i * Real.log (Δn⁻¹)) := by
    have hterm : ∀ i ∈ S, Real.negMulLog (f i) =
        -(f i * Real.log (f i / ΔM) - f i * Real.log (Δn⁻¹)) -
        f i * Real.log ΔM - f i * Real.log (Δn⁻¹) := by
      intro i hi
      rw [Real.negMulLog_def, Real.log_div (ne_of_gt (hf i hi)) (ne_of_gt hΔM)]
      ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
      Finset.sum_neg_distrib, ← Finset.sum_mul, ← Finset.sum_mul, hsum, Real.log_inv]
    ring
  linarith

private theorem knotInterval_eq_of_entropy_eq {n : ℕ} (S : Finset (Fin n)) (f : Fin n → ℝ)
    {ΔM Δn : ℝ} (hΔM : 0 < ΔM) (hΔn : 0 < Δn) (hf : ∀ i ∈ S, 0 < f i)
    (hcard : (S.card : ℝ) = Δn) (hsum : ∑ i ∈ S, f i = ΔM)
    (heq : ∑ i ∈ S, Real.negMulLog (f i) = ΔM * Real.log Δn - ΔM * Real.log ΔM)
    {i : Fin n} (hi : i ∈ S) :
    f i = ΔM / Δn := by
  have hexpand : ∑ j ∈ S, Real.negMulLog (f j) =
      ΔM * Real.log Δn - ΔM * Real.log ΔM -
        ∑ j ∈ S, (f j * Real.log (f j / ΔM) - f j * Real.log (Δn⁻¹)) := by
    have hterm : ∀ j ∈ S, Real.negMulLog (f j) =
        -(f j * Real.log (f j / ΔM) - f j * Real.log (Δn⁻¹)) -
        f j * Real.log ΔM - f j * Real.log (Δn⁻¹) := by
      intro j hj
      rw [Real.negMulLog_def, Real.log_div (ne_of_gt (hf j hj)) (ne_of_gt hΔM)]
      ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
      Finset.sum_neg_distrib, ← Finset.sum_mul, ← Finset.sum_mul, hsum, Real.log_inv]
    ring
  have hsum_lhs : ∑ j ∈ S, (f j - ΔM * Δn⁻¹) = 0 := by
    rw [Finset.sum_sub_distrib, hsum, Finset.sum_const, nsmul_eq_mul, hcard]
    field_simp [ne_of_gt hΔn]
    ring
  have hsum_zero : ∑ j ∈ S,
      ((f j * Real.log (f j / ΔM) - f j * Real.log (Δn⁻¹)) - (f j - ΔM * Δn⁻¹)) = 0 := by
    rw [Finset.sum_sub_distrib]
    linarith
  have hpt : ∀ j ∈ S,
      (f j * Real.log (f j / ΔM) - f j * Real.log (Δn⁻¹)) - (f j - ΔM * Δn⁻¹) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun j hj ↦
      sub_nonneg.mpr (knotInterval_gibbs_pt (hf j hj) hΔM hΔn)).mp hsum_zero
  by_contra hne
  have hstrict := knotInterval_gibbs_pt_strict (hf i hi) hΔM hΔn hne
  have hzero := hpt i hi
  linarith

/-- **Lemma 2 (optimality)**: Among all grading functions `F` on `{0, 1, ..., n}` taking the
prescribed knot values `F(n_k) = M_k` (`k = 0, ..., K`), the piecewise-linear grading function
`piecewiseLinearGF` maximizes `\mathcal{D}(F \Vert I)\vert_W`. -/
theorem chainRelDiv_le_piecewiseLinearGF {K n : ℕ} (knots : Fin (K + 1) → ℕ)
    (vals : Fin (K + 1) → ℝ) (hk0 : knots 0 = 0) (hkLast : knots (Fin.last K) = n)
    (hmono : StrictMono knots) (hvals : StrictMono vals)
    (F : Fin (n + 1) → ℝ) (hF : StrictMono F)
    (hknots : ∀ k : Fin (K + 1),
      F ⟨knots k, Nat.lt_succ_of_le (hkLast ▸ hmono.monotone (Fin.le_last k))⟩ = vals k) :
    chainRelDiv F (ordinalGF n) ≤
      chainRelDiv (piecewiseLinearGF knots vals hk0 hkLast hmono) (ordinalGF n) := by
  rw [chainRelDiv_piecewiseLinearGF knots vals hk0 hkLast hmono hvals,
    chainRelDiv_ordinal, sum_fin_eq_sum_knotIntervals knots hk0 hkLast hmono]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  refine knotInterval_entropy_le _ _
    (sub_pos.mpr (hvals Fin.castSucc_lt_succ))
    (sub_pos.mpr (Nat.cast_lt.mpr (hmono Fin.castSucc_lt_succ)))
    (fun i _ ↦ chainIncrement_pos hF i) ?_
    (sum_chainIncrement_knotInterval knots vals hkLast hmono F hknots k)
  rw [card_knotInterval knots hkLast hmono k,
    Nat.cast_sub (Nat.le_of_lt (hmono Fin.castSucc_lt_succ))]

/-- **Lemma 2 (uniqueness of maximizer)**: A grading function `F` matching the knot values `vals`
achieves the maximum relative divergence if and only if `F = piecewiseLinearGF ...`. -/
theorem chainRelDiv_eq_piecewiseLinearGF_iff {K n : ℕ} (knots : Fin (K + 1) → ℕ)
    (vals : Fin (K + 1) → ℝ) (hk0 : knots 0 = 0) (hkLast : knots (Fin.last K) = n)
    (hmono : StrictMono knots) (hvals : StrictMono vals)
    (F : Fin (n + 1) → ℝ) (hF : StrictMono F)
    (hknots : ∀ k : Fin (K + 1),
      F ⟨knots k, Nat.lt_succ_of_le (hkLast ▸ hmono.monotone (Fin.le_last k))⟩ = vals k) :
    chainRelDiv F (ordinalGF n) =
      chainRelDiv (piecewiseLinearGF knots vals hk0 hkLast hmono) (ordinalGF n) ↔
      F = piecewiseLinearGF knots vals hk0 hkLast hmono := by
  constructor
  · intro heq
    rw [chainRelDiv_piecewiseLinearGF knots vals hk0 hkLast hmono hvals,
      chainRelDiv_ordinal, sum_fin_eq_sum_knotIntervals knots hk0 hkLast hmono] at heq
    have hinterval_eq : ∀ k ∈ (Finset.univ : Finset (Fin K)),
        ∑ i ∈ Finset.univ.filter
          (fun i : Fin n ↦ knots k.castSucc ≤ (i : ℕ) ∧ (i : ℕ) + 1 ≤ knots k.succ),
          Real.negMulLog (chainIncrement F i) =
        (vals k.succ - vals k.castSucc) *
            Real.log ((knots k.succ : ℝ) - (knots k.castSucc : ℝ)) -
          (vals k.succ - vals k.castSucc) * Real.log (vals k.succ - vals k.castSucc) := by
      refine (Finset.sum_eq_sum_iff_of_le fun k _ ↦ ?_).mp heq
      refine knotInterval_entropy_le _ _
        (sub_pos.mpr (hvals Fin.castSucc_lt_succ))
        (sub_pos.mpr (Nat.cast_lt.mpr (hmono Fin.castSucc_lt_succ)))
        (fun i _ ↦ chainIncrement_pos hF i) ?_
        (sum_chainIncrement_knotInterval knots vals hkLast hmono F hknots k)
      rw [card_knotInterval knots hkLast hmono k,
        Nat.cast_sub (Nat.le_of_lt (hmono Fin.castSucc_lt_succ))]
    have hinc_eq : ∀ i : Fin n,
        chainIncrement F i =
          chainIncrement (piecewiseLinearGF knots vals hk0 hkLast hmono) i := by
      intro i
      have hipos : 0 < (i.succ : ℕ) := Nat.succ_pos _
      set k := knotIntervalIndex knots hk0 hkLast hmono i.succ hipos
      have hspec : knots k.castSucc < (i.succ : ℕ) ∧ (i.succ : ℕ) ≤ knots k.succ :=
        knotIntervalIndex_spec knots hk0 hkLast hmono i.succ hipos
      simp only [Fin.val_succ] at hspec
      rw [chainIncrement_piecewiseLinearGF knots vals hk0 hkLast hmono k i (by omega) hspec.2]
      refine knotInterval_eq_of_entropy_eq _ _
        (sub_pos.mpr (hvals Fin.castSucc_lt_succ))
        (sub_pos.mpr (Nat.cast_lt.mpr (hmono Fin.castSucc_lt_succ)))
        (fun j _ ↦ chainIncrement_pos hF j) ?_
        (sum_chainIncrement_knotInterval knots vals hkLast hmono F hknots k)
        (hinterval_eq k (Finset.mem_univ k)) ?_
      · rw [card_knotInterval knots hkLast hmono k,
          Nat.cast_sub (Nat.le_of_lt (hmono Fin.castSucc_lt_succ))]
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨by omega, hspec.2⟩
    have h0 : F 0 = piecewiseLinearGF knots vals hk0 hkLast hmono 0 := by
      have hidx : (⟨knots 0, Nat.lt_succ_of_le (hkLast ▸ hmono.monotone (Fin.le_last 0))⟩ :
          Fin (n + 1)) = 0 := by
        ext
        exact hk0
      have hk0_eq := hknots 0
      rw [hidx] at hk0_eq
      rw [hk0_eq, piecewiseLinearGF_zero]
    ext j
    induction j using Fin.inductionOn with
    | zero => exact h0
    | succ i ih =>
      have hi := hinc_eq i
      simp only [chainIncrement_apply] at hi
      linarith
  · rintro rfl
    rfl

/-- **Lemma 2 (`K = 1` special case)**: When only `F(0) = 0` and `F(n) = M > 0` (`n ≥ 1`) are
specified, the linear function `F(i) = M * (i / n)` attains the maximum relative divergence
`\mathcal{D}(F \Vert I)\vert_W = M \ln n - M \ln M`. -/
theorem chainRelDiv_linearGF {n : ℕ} (hn : 0 < n) {M : ℝ} (hM : 0 < M) :
    chainRelDiv (fun i : Fin (n + 1) ↦ M * ((i : ℝ) / (n : ℝ))) (ordinalGF n) =
      M * Real.log n - M * Real.log M := by
  rw [chainRelDiv_ordinal]
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hn)
  have hterm : ∀ k : Fin n,
      Real.negMulLog (chainIncrement (fun i : Fin (n + 1) ↦ M * ((i : ℝ) / (n : ℝ))) k) =
        Real.negMulLog (M / (n : ℝ)) := by
    intro k
    congr 1
    simp only [chainIncrement_apply, Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one]
    field_simp [hn_ne]
    ring
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [Real.negMulLog_def]
  dsimp only
  rw [Real.log_div (ne_of_gt hM) hn_ne]
  field_simp [hn_ne]
  ring

end Papers.arxiv_2303_14261
