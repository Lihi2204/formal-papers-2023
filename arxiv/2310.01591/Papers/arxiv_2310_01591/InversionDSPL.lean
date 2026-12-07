module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Barak Budnick, Ofer Biham, Eytan Katzav,
   "The distribution of shortest path lengths on trees of a given size in subcritical
   Erdos-Renyi networks", arXiv:2310.01591 (v2), https://arxiv.org/abs/2310.01591v2, DOI:
   https://doi.org/10.1103/PhysRevE.108.044310. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Papers.arxiv_2310_01591.TreeSizeDist

import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Algebraic Power-Series Inversion, Tail Distribution, and Mode of Tree DSPL

This module formalizes Section II of Barak Budnick, Ofer Biham, and Eytan Katzav,
*The distribution of shortest path lengths on trees of a given size in subcritical
Erdős–Rényi networks* (`arXiv:2310.01591v2`, Phys. Rev. E 108, 044310, 2023), Eqs. (7)–(8),
(10)–(13), and (18)–(32):

1. Conditional conditioning relation $P(L = \ell \mid L < \infty) = P(L = \ell) / P(L < \infty)$
   (Eq. 7) and normalization, tail distribution, mean, and variance of the overall geometric DSPL
   $P(L = \ell \mid L < \infty) = (1 - c) c^{\ell - 1}$ in subcritical Erdős–Rényi networks.
2. Exact algebraic power-series inversion of
   $P(L = \ell \mid L < \infty) = \sum_{s = 2}^{\infty} P(L = \ell \mid S = s) \widehat{P}(S = s)$
   via Lagrange–Bürmann / Gessel expansions of $(-W_0(-x))^{\ell + 1}$, yielding Eq. (24) and
   proving uniqueness among $c$-independent solutions of at most exponential
   growth.
3. Telescoping sum, normalization $\sum_{\ell = 1}^{s - 1} P(L = \ell \mid S = s) = 1$, exact tail
   distribution $P(L > \ell \mid S = s)$ (Eq. 32), boundary values, and strict monotonicity.
4. Ratio formula (Eq. 25), unimodal descent inequality (Eq. 26), sharp mode
   formula $\ell_{\mathrm{mode}}$ (Eq. 27), and asymptotic scaling
   $\ell_{\mathrm{mode}} \sim \sqrt{s}$.

## Source correspondence

- `erDSPL_div_erConnProb_eq_erGeomDSPL`, `erGeomDSPL_nonneg`, `hasSum_erGeomDSPL`,
  `tsum_erGeomDSPL`, `hasSum_erGeomDSPL_tail`, `tsum_erGeomDSPL_tail`, `tsum_mul_erGeomDSPL`,
  `tsum_var_erGeomDSPL`: Eqs. (7)–(8), (10)–(12).
- `treeDSPL_nonneg`, `treeDSPLTail_nonneg`, `treeDSPLTail_zero`, `treeDSPLTail_sub_two`,
  `treeDSPL_eq_sub_tail`, `treeDSPL_sub_one_eq_tail`, `sum_Icc_treeDSPL_eq_tail`,
  `sum_treeDSPL_eq_one`, `treeDSPL_le_one`, `treeDSPLTail_strictAntiOn`: Eq. (32).
- `term_treeDSPL_mul_erPairTreeSizeProb`, `summable_treeDSPL_mul_erPairTreeSizeProb`,
  `hasSum_treeDSPL_mul_erPairTreeSizeProb`, `tsum_treeDSPL_mul_erPairTreeSizeProb`,
  `treeDSPL_unique_of_erPairTreeSizeProb`: Eqs. (13), (18)–(24).
- `treeDSPL_succ_div`, `treeDSPL_succ_lt_iff`, `treeDSPL_succ_eq_iff`, `treeDSPLMode`,
  `treeDSPLMode_def`, `one_le_treeDSPLMode`, `treeDSPLMode_add_one_le`,
  `treeDSPL_succ_lt_at_mode`, `treeDSPLMode_le_of_succ_lt`,
  `treeDSPLMode_eq_ceil_of_ne_mul_succ`, `isEquivalent_treeDSPLMode_sqrt`: Eqs. (25)–(27).
-/

public section

open Asymptotics Filter Finset
open scoped Nat Topology

namespace Papers.arxiv_2310_01591

/-! ### Section II.1: Overall Subcritical DSPL Geometric Distribution (Eqs. 7–8, 10–12) -/

/-- Conditioning identity $P(L = \ell \mid L < \infty) = P(L = \ell) / P(L < \infty)$ for
$0 < c < 1$ and $N \ge 1$, where $P(L = \ell) = P(L < \infty) P(L = \ell \mid L < \infty)$
(Eq. 7). -/
theorem erDSPL_div_erConnProb_eq_erGeomDSPL {N : ℕ} (hN : 1 ≤ N) {c : ℝ} (hc0 : 0 < c)
    (hc1 : c < 1) (ℓ : ℕ) :
    (erConnProb N c * erGeomDSPL c ℓ) / erConnProb N c = erGeomDSPL c ℓ := by
  have h1c : 0 < 1 - c := by linarith
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hconn : erConnProb N c ≠ 0 := by
    rw [erConnProb_def]
    exact ne_of_gt (div_pos hc0 (mul_pos h1c hNpos))
  exact mul_div_cancel_left₀ _ hconn

/-- Nonnegativity of the overall geometric DSPL $P(L = \ell \mid L < \infty)$ for $0 \le c \le 1$.
-/
theorem erGeomDSPL_nonneg {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (ℓ : ℕ) :
    0 ≤ erGeomDSPL c ℓ := by
  rw [erGeomDSPL_def]
  split_ifs with hℓ
  · have h1c : 0 ≤ 1 - c := by linarith
    positivity
  · exact le_rfl

/-- `HasSum` normalization $\sum_{\ell = 0}^{\infty} P(L = \ell \mid L < \infty) = 1$ for
$0 \le c < 1$ (Eq. 8). -/
theorem hasSum_erGeomDSPL {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1) :
    HasSum (erGeomDSPL c) 1 := by
  rw [← hasSum_nat_add_iff' 1]
  simp only [Finset.sum_range_one, erGeomDSPL_def, show ¬ (1 ≤ (0 : ℕ)) by omega, ↓reduceIte,
    sub_zero]
  have h1c : 1 - c ≠ 0 := by linarith
  have h := (hasSum_geometric_of_lt_one hc0 hc1).mul_left (1 - c)
  rw [mul_inv_cancel₀ h1c] at h
  refine h.congr_fun fun k ↦ ?_
  simp only [show 1 ≤ k + 1 by omega, ↓reduceIte, Nat.add_sub_cancel]

/-- Normalization $\sum_{\ell = 0}^{\infty} P(L = \ell \mid L < \infty) = 1$ for $0 \le c < 1$
(Eq. 8). -/
theorem tsum_erGeomDSPL {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1) :
    ∑' ℓ : ℕ, erGeomDSPL c ℓ = 1 :=
  (hasSum_erGeomDSPL hc0 hc1).tsum_eq

/-- `HasSum` tail distribution $\sum_{k = 0}^{\infty} P(L = \ell + 1 + k \mid L < \infty) =
c^{\ell}$ for $0 \le c < 1$ (Eq. 10). -/
theorem hasSum_erGeomDSPL_tail {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1) (ℓ : ℕ) :
    HasSum (fun k : ℕ ↦ erGeomDSPL c (ℓ + 1 + k)) (erGeomDSPLTail c ℓ) := by
  have h1c : 1 - c ≠ 0 := by linarith
  have h := (hasSum_geometric_of_lt_one hc0 hc1).mul_left ((1 - c) * c ^ ℓ)
  have hval : ((1 - c) * c ^ ℓ) * (1 - c)⁻¹ = erGeomDSPLTail c ℓ := by
    rw [erGeomDSPLTail_def]; field_simp [h1c]
  rw [hval] at h
  refine h.congr_fun fun k ↦ ?_
  rw [erGeomDSPL_def]
  simp only [show 1 ≤ ℓ + 1 + k by omega, ↓reduceIte, show ℓ + 1 + k - 1 = ℓ + k by omega,
    pow_add]
  ring

/-- Tail distribution $\sum_{k = 0}^{\infty} P(L = \ell + 1 + k \mid L < \infty) = c^{\ell}$ for
$0 \le c < 1$ (Eq. 10). -/
theorem tsum_erGeomDSPL_tail {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1) (ℓ : ℕ) :
    ∑' k : ℕ, erGeomDSPL c (ℓ + 1 + k) = erGeomDSPLTail c ℓ :=
  (hasSum_erGeomDSPL_tail hc0 hc1 ℓ).tsum_eq

private lemma summable_nat_pow_mul_geom {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1) (m : ℕ) :
    Summable fun k : ℕ ↦ (k : ℝ) ^ m * c ^ k :=
  summable_pow_mul_geometric_of_norm_lt_one m (by rwa [Real.norm_of_nonneg hc0])

private lemma tsum_nat_mul_geom {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1) :
    ∑' k : ℕ, (k : ℝ) * c ^ k = c / (1 - c) ^ 2 := by
  have hS : Summable fun k : ℕ ↦ (k : ℝ) * c ^ k := by
    simpa using summable_nat_pow_mul_geom hc0 hc1 1
  have hgeom : Summable fun k : ℕ ↦ c ^ k := summable_geometric_of_lt_one hc0 hc1
  have hshift : ∑' k : ℕ, (k : ℝ) * c ^ k =
      (∑' k : ℕ, c * ((k : ℝ) * c ^ k)) + ∑' k : ℕ, c * c ^ k := by
    rw [hS.tsum_eq_zero_add, ← (hS.mul_left c).tsum_add (hgeom.mul_left c)]
    simp only [Nat.cast_zero, zero_mul, zero_add]
    exact tsum_congr fun k ↦ by rw [pow_succ']; push_cast; ring
  rw [tsum_mul_left, tsum_mul_left, tsum_geometric_of_lt_one hc0 hc1] at hshift
  have h1c : 1 - c ≠ 0 := by linarith
  have hdiv : (∑' k : ℕ, (k : ℝ) * c ^ k) = c * (1 - c)⁻¹ / (1 - c) :=
    eq_div_of_mul_eq h1c (by linarith)
  rw [hdiv]; field_simp [h1c]

private lemma tsum_nat_sq_mul_geom {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1) :
    ∑' k : ℕ, (k : ℝ) ^ 2 * c ^ k = c * (1 + c) / (1 - c) ^ 3 := by
  have hS₂ : Summable fun k : ℕ ↦ (k : ℝ) ^ 2 * c ^ k := summable_nat_pow_mul_geom hc0 hc1 2
  have hS₁ : Summable fun k : ℕ ↦ (k : ℝ) * c ^ k := by
    simpa using summable_nat_pow_mul_geom hc0 hc1 1
  have hgeom : Summable fun k : ℕ ↦ c ^ k := summable_geometric_of_lt_one hc0 hc1
  have hshift : ∑' k : ℕ, (k : ℝ) ^ 2 * c ^ k =
      ((∑' k : ℕ, c * ((k : ℝ) ^ 2 * c ^ k)) + ∑' k : ℕ, (2 * c) * ((k : ℝ) * c ^ k)) +
        ∑' k : ℕ, c * c ^ k := by
    rw [hS₂.tsum_eq_zero_add,
      ← (hS₂.mul_left c).tsum_add (hS₁.mul_left (2 * c)),
      ← ((hS₂.mul_left c).add (hS₁.mul_left (2 * c))).tsum_add (hgeom.mul_left c)]
    simp only [Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul,
      zero_add]
    exact tsum_congr fun k ↦ by rw [pow_succ', Nat.cast_add, Nat.cast_one]; ring
  rw [tsum_mul_left, tsum_mul_left, tsum_mul_left, tsum_nat_mul_geom hc0 hc1,
    tsum_geometric_of_lt_one hc0 hc1] at hshift
  have h1c : 1 - c ≠ 0 := by linarith
  have hdiv : (∑' k : ℕ, (k : ℝ) ^ 2 * c ^ k) =
      (2 * c * (c / (1 - c) ^ 2) + c * (1 - c)⁻¹) / (1 - c) :=
    eq_div_of_mul_eq h1c (by linarith)
  rw [hdiv]; field_simp [h1c]; ring

private lemma hasSum_erGeomDSPL_moment1 {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1) :
    HasSum (fun ℓ : ℕ ↦ (ℓ : ℝ) * erGeomDSPL c ℓ) (erGeomMeanDist c) := by
  rw [← hasSum_nat_add_iff' 1]
  simp only [Finset.sum_range_one, Nat.cast_zero, zero_mul, sub_zero]
  have hS₁ : Summable fun k : ℕ ↦ (1 - c) * ((k : ℝ) * c ^ k) := by
    simpa using (summable_nat_pow_mul_geom hc0 hc1 1).mul_left (1 - c)
  have hgeom : Summable fun k : ℕ ↦ (1 - c) * c ^ k :=
    (summable_geometric_of_lt_one hc0 hc1).mul_left (1 - c)
  have hsum := (hS₁.add hgeom).hasSum
  have hval : (∑' k : ℕ, ((1 - c) * ((k : ℝ) * c ^ k) + (1 - c) * c ^ k)) =
      erGeomMeanDist c := by
    rw [hS₁.tsum_add hgeom, tsum_mul_left, tsum_mul_left, tsum_nat_mul_geom hc0 hc1,
      tsum_geometric_of_lt_one hc0 hc1, erGeomMeanDist_def]
    have h1c : 1 - c ≠ 0 := by linarith
    field_simp [h1c]; ring
  rw [hval] at hsum
  refine hsum.congr_fun fun k ↦ ?_
  rw [erGeomDSPL_def]
  simp only [show 1 ≤ k + 1 by omega, ↓reduceIte, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
  ring

private lemma hasSum_erGeomDSPL_moment2 {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1) :
    HasSum (fun ℓ : ℕ ↦ (ℓ : ℝ) ^ 2 * erGeomDSPL c ℓ) ((1 + c) / (1 - c) ^ 2) := by
  rw [← hasSum_nat_add_iff' 1]
  simp only [Finset.sum_range_one, Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, zero_mul, sub_zero]
  have hS₂ : Summable fun k : ℕ ↦ (1 - c) * ((k : ℝ) ^ 2 * c ^ k) :=
    (summable_nat_pow_mul_geom hc0 hc1 2).mul_left (1 - c)
  have hS₁ : Summable fun k : ℕ ↦ (2 * (1 - c)) * ((k : ℝ) * c ^ k) := by
    simpa using (summable_nat_pow_mul_geom hc0 hc1 1).mul_left (2 * (1 - c))
  have hgeom : Summable fun k : ℕ ↦ (1 - c) * c ^ k :=
    (summable_geometric_of_lt_one hc0 hc1).mul_left (1 - c)
  have hsum := ((hS₂.add hS₁).add hgeom).hasSum
  have hval :
      (∑' k : ℕ,
        (((1 - c) * ((k : ℝ) ^ 2 * c ^ k) + (2 * (1 - c)) * ((k : ℝ) * c ^ k)) +
          (1 - c) * c ^ k)) = (1 + c) / (1 - c) ^ 2 := by
    rw [(hS₂.add hS₁).tsum_add hgeom, hS₂.tsum_add hS₁, tsum_mul_left, tsum_mul_left,
      tsum_mul_left, tsum_nat_sq_mul_geom hc0 hc1, tsum_nat_mul_geom hc0 hc1,
      tsum_geometric_of_lt_one hc0 hc1]
    have h1c : 1 - c ≠ 0 := by linarith
    field_simp [h1c]; ring
  rw [hval] at hsum
  refine hsum.congr_fun fun k ↦ ?_
  rw [erGeomDSPL_def]
  simp only [show 1 ≤ k + 1 by omega, ↓reduceIte, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
  ring

/-- Mean distance $\sum_{\ell = 0}^{\infty} \ell P(L = \ell \mid L < \infty) = \frac{1}{1 - c}$
between connected nodes for $0 \le c < 1$ (Eq. 11). -/
theorem tsum_mul_erGeomDSPL {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1) :
    ∑' ℓ : ℕ, (ℓ : ℝ) * erGeomDSPL c ℓ = erGeomMeanDist c :=
  (hasSum_erGeomDSPL_moment1 hc0 hc1).tsum_eq

/-- Variance of distance $\sum_{\ell = 0}^{\infty} (\ell - \mathbb{E}[L \mid L < \infty])^2
P(L = \ell \mid L < \infty) = \frac{c}{(1 - c)^2}$ for $0 \le c < 1$ (Eq. 12). -/
theorem tsum_var_erGeomDSPL {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1) :
    ∑' ℓ : ℕ, ((ℓ : ℝ) - erGeomMeanDist c) ^ 2 * erGeomDSPL c ℓ = erGeomVarDist c := by
  have h0 := (hasSum_erGeomDSPL hc0 hc1).summable
  have hm1 := hasSum_erGeomDSPL_moment1 hc0 hc1
  have hm2 := hasSum_erGeomDSPL_moment2 hc0 hc1
  set μ : ℝ := erGeomMeanDist c
  have hsplit : (fun ℓ : ℕ ↦ ((ℓ : ℝ) - μ) ^ 2 * erGeomDSPL c ℓ) =
      (fun ℓ : ℕ ↦ ((ℓ : ℝ) ^ 2 * erGeomDSPL c ℓ - (2 * μ) * ((ℓ : ℝ) * erGeomDSPL c ℓ)) +
        μ ^ 2 * erGeomDSPL c ℓ) := funext fun _ ↦ by ring
  rw [hsplit, (hm2.summable.sub (hm1.summable.mul_left (2 * μ))).tsum_add (h0.mul_left (μ ^ 2)),
    hm2.summable.tsum_sub (hm1.summable.mul_left (2 * μ)), tsum_mul_left, tsum_mul_left,
    hm2.tsum_eq, hm1.tsum_eq, tsum_erGeomDSPL hc0 hc1]
  simp only [μ, erGeomMeanDist_def, erGeomVarDist_def]
  have h1c : 1 - c ≠ 0 := by linarith
  field_simp [h1c]; ring

/-! ### Section II.2: Normalization and Tail Distribution of Tree DSPL (Eq. 32) -/

/-- Nonnegativity of $P(L = \ell \mid S = s)$ for all $s, \ell \in \mathbb{N}$. -/
theorem treeDSPL_nonneg (s ℓ : ℕ) : 0 ≤ treeDSPL s ℓ := by
  rw [treeDSPL_def]; split_ifs <;> positivity

/-- Nonnegativity of the tail distribution $P(L > \ell \mid S = s)$ for all
$s, \ell \in \mathbb{N}$. -/
theorem treeDSPLTail_nonneg (s ℓ : ℕ) : 0 ≤ treeDSPLTail s ℓ := by
  rw [treeDSPLTail_def]; split_ifs <;> positivity

/-- Boundary value $P(L > 0 \mid S = s) = 1$ for $s \ge 2$ (Section II, line 823). -/
theorem treeDSPLTail_zero {s : ℕ} (hs : 2 ≤ s) : treeDSPLTail s 0 = 1 := by
  rw [treeDSPLTail_def, ite_eq_left_iff.mpr (fun hnot ↦ absurd ⟨hs, Nat.zero_le _⟩ hnot),
    Nat.sub_zero]
  field_simp [(by positivity : (s : ℝ) ≠ 0),
    (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _) : ((s - 2).factorial : ℝ) ≠ 0)]

/-- Boundary value $P(L > s - 2 \mid S = s) = \frac{(s - 2)!}{s^{s - 2}}$ for $s \ge 2$
(Section II, line 824). -/
theorem treeDSPLTail_sub_two {s : ℕ} (hs : 2 ≤ s) :
    treeDSPLTail s (s - 2) = ((s - 2).factorial : ℝ) / (s : ℝ) ^ (s - 2) := by
  rw [treeDSPLTail_def, ite_eq_left_iff.mpr (fun hnot ↦ absurd ⟨hs, le_rfl⟩ hnot),
    show s - (s - 2) - 2 = 0 by omega]
  simp

/-- Telescoping identity $P(L = \ell \mid S = s) = P(L > \ell - 1 \mid S = s) -
P(L > \ell \mid S = s)$ for $s \ge 2$ and $1 \le \ell \le s - 2$. -/
theorem treeDSPL_eq_sub_tail {s ℓ : ℕ} (hs : 2 ≤ s) (hℓ1 : 1 ≤ ℓ) (hℓ2 : ℓ ≤ s - 2) :
    treeDSPL s ℓ = treeDSPLTail s (ℓ - 1) - treeDSPLTail s ℓ := by
  rw [treeDSPL_def, treeDSPLTail_def, treeDSPLTail_def,
    ite_eq_left_iff.mpr (fun _ ↦ by omega), ite_eq_left_iff.mpr (fun _ ↦ by omega),
    ite_eq_left_iff.mpr (fun _ ↦ by omega)]
  have hfac_step : ((s - ℓ - 1).factorial : ℝ) =
      ((s - ℓ - 1 : ℕ) : ℝ) * ((s - ℓ - 2).factorial : ℝ) := by
    rw [show s - ℓ - 1 = (s - ℓ - 2) + 1 by omega, Nat.factorial_succ, Nat.cast_mul]
  have hpow1 : (s : ℝ) ^ (s - 2) = (s : ℝ) ^ (ℓ - 1) * (s : ℝ) ^ (s - (ℓ - 1) - 2) := by
    rw [← pow_add]; congr 1; omega
  have hpow2 : (s : ℝ) ^ (s - 2) = (s : ℝ) ^ ℓ * (s : ℝ) ^ (s - ℓ - 2) := by
    rw [← pow_add]; congr 1; omega
  have hpow_l : (s : ℝ) ^ ℓ = (s : ℝ) * (s : ℝ) ^ (ℓ - 1) := by
    rw [← pow_succ', show ℓ - 1 + 1 = ℓ by omega]
  nth_rw 1 [hpow1]; nth_rw 1 [hpow2]
  rw [show s - (ℓ - 1) - 2 = s - ℓ - 1 by omega, hfac_step, hpow_l]
  field_simp [(by positivity : (s : ℝ) ≠ 0),
    (Nat.cast_ne_zero.mpr (by omega) : ((s - ℓ - 1 : ℕ) : ℝ) ≠ 0),
    (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _) : ((s - ℓ - 2).factorial : ℝ) ≠ 0)]
  rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
  push_cast; ring

/-- Top-level identity $P(L = s - 1 \mid S = s) = P(L > s - 2 \mid S = s)$ for $s \ge 2$. -/
theorem treeDSPL_sub_one_eq_tail {s : ℕ} (hs : 2 ≤ s) :
    treeDSPL s (s - 1) = treeDSPLTail s (s - 2) := by
  rw [treeDSPL_def, treeDSPLTail_sub_two hs, ite_eq_left_iff.mpr (fun _ ↦ by omega)]
  simp only [show s - (s - 1) - 1 = 0 by omega, Nat.factorial_zero, Nat.cast_one, div_one]
  have hpow : (s : ℝ) ^ (s - 1) = (s : ℝ) * (s : ℝ) ^ (s - 2) := by
    rw [← pow_succ', show s - 2 + 1 = s - 1 by omega]
  rw [hpow]; field_simp [(by positivity : (s : ℝ) ≠ 0)]
  exact_mod_cast Nat.sub_add_cancel (by omega : 1 ≤ s)

private lemma sum_Icc_treeDSPL_eq_tail_aux {s : ℕ} (hs : 2 ≤ s) :
    ∀ (m ℓ : ℕ), ℓ ≤ s - 2 → s - 2 - ℓ = m →
      ∑ k ∈ Finset.Icc (ℓ + 1) (s - 1), treeDSPL s k = treeDSPLTail s ℓ
  | 0, ℓ, hℓ, hm => by
    have hℓ_val : ℓ = s - 2 := by omega
    subst hℓ_val
    have hIcc : Finset.Icc (s - 2 + 1) (s - 1) = {s - 1} := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_singleton]; omega
    rw [hIcc, Finset.sum_singleton, treeDSPL_sub_one_eq_tail hs]
  | m + 1, ℓ, hℓ, hm => by
    have hIcc : Finset.Icc (ℓ + 1) (s - 1) = insert (ℓ + 1) (Finset.Icc (ℓ + 2) (s - 1)) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega),
      treeDSPL_eq_sub_tail hs (by omega) (by omega), Nat.add_sub_cancel,
      sum_Icc_treeDSPL_eq_tail_aux hs m (ℓ + 1) (by omega) (by omega)]
    ring

/-- **Tail distribution identity** (Eq. 32): for $s \ge 2$ and $0 \le \ell \le s - 2$,
$\sum_{k = \ell + 1}^{s - 1} P(L = k \mid S = s) = P(L > \ell \mid S = s)$. -/
theorem sum_Icc_treeDSPL_eq_tail {s ℓ : ℕ} (hs : 2 ≤ s) (hℓ : ℓ ≤ s - 2) :
    ∑ k ∈ Finset.Icc (ℓ + 1) (s - 1), treeDSPL s k = treeDSPLTail s ℓ :=
  sum_Icc_treeDSPL_eq_tail_aux hs (s - 2 - ℓ) ℓ hℓ rfl

/-- **Normalization** of the conditional tree DSPL (Section II): for every $s \ge 2$,
$\sum_{\ell = 1}^{s - 1} P(L = \ell \mid S = s) = 1$. -/
theorem sum_treeDSPL_eq_one {s : ℕ} (hs : 2 ≤ s) :
    ∑ ℓ ∈ Finset.Icc 1 (s - 1), treeDSPL s ℓ = 1 := by
  simpa [treeDSPLTail_zero hs] using sum_Icc_treeDSPL_eq_tail hs (Nat.zero_le (s - 2))

/-- Upper bound $P(L = \ell \mid S = s) \le 1$ for all $s, \ell \in \mathbb{N}$. -/
theorem treeDSPL_le_one (s ℓ : ℕ) : treeDSPL s ℓ ≤ 1 := by
  by_cases h : 2 ≤ s ∧ 1 ≤ ℓ ∧ ℓ ≤ s - 1
  · have hle := Finset.single_le_sum (f := fun k : ℕ ↦ treeDSPL s k)
      (fun k _ ↦ treeDSPL_nonneg s k) (Finset.mem_Icc.mpr ⟨h.2.1, h.2.2⟩)
    linarith [sum_treeDSPL_eq_one h.1]
  · rw [treeDSPL_def, ite_eq_right_iff.mpr (fun hp ↦ absurd hp h)]; exact zero_le_one

/-- Strict monotonicity of the tail distribution $P(L > \ell \mid S = s)$ on $0 \le \ell \le s - 2$
for $s \ge 2$ (Section II, line 822). -/
theorem treeDSPLTail_strictAntiOn {s : ℕ} (hs : 2 ≤ s) :
    StrictAntiOn (treeDSPLTail s) (Finset.Icc 0 (s - 2)) := by
  intro ℓ₁ _ ℓ₂ hℓ₂ hlt
  have hℓ₂_le : ℓ₂ ≤ s - 2 := (Finset.mem_Icc.mp hℓ₂).2
  set d : ℕ := ℓ₂ - ℓ₁
  have hd_pos : 1 ≤ d := by omega
  rw [show ℓ₂ = ℓ₁ + d by omega]
  have hstep_all : ∀ k : ℕ, 1 ≤ k → ℓ₁ + k ≤ s - 2 →
      treeDSPLTail s (ℓ₁ + k) < treeDSPLTail s ℓ₁ := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base =>
      intro hk_le
      have hstep := treeDSPL_eq_sub_tail hs (by omega : 1 ≤ ℓ₁ + 1) hk_le
      rw [Nat.add_sub_cancel] at hstep
      have hpos : 0 < treeDSPL s (ℓ₁ + 1) := by
        rw [treeDSPL_def, ite_eq_left_iff.mpr (fun _ ↦ by omega)]; positivity
      linarith
    | succ m hm ih =>
      intro hm_le
      have hstep := treeDSPL_eq_sub_tail hs (by omega : 1 ≤ ℓ₁ + m + 1)
        (by omega : ℓ₁ + m + 1 ≤ s - 2)
      rw [Nat.add_sub_cancel] at hstep
      have hpos : 0 < treeDSPL s (ℓ₁ + m + 1) := by
        rw [treeDSPL_def, ite_eq_left_iff.mpr (fun _ ↦ by omega)]; positivity
      have hlt1 : treeDSPLTail s (ℓ₁ + (m + 1)) < treeDSPLTail s (ℓ₁ + m) := by
        rw [← Nat.add_assoc]; linarith
      exact hlt1.trans (ih (by omega))
  exact hstep_all d hd_pos (by omega)

/-! ### Section II.3: Algebraic Power-Series Inversion via Lambert $W$ (Eqs. 13, 18–24) -/

/-- Exact termwise relation between $P(L = \ell \mid S = s) \widehat{P}(S = s)$ and the
Lagrange–Bürmann series term of $(-W_0(-c e^{-c}))^{\ell + 1}$ for $0 < c < 1$ and $\ell \ge 1$
(Eqs. 18–24). -/
theorem term_treeDSPL_mul_erPairTreeSizeProb {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1)
    {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (s : ℕ) :
    treeDSPL s ℓ * erPairTreeSizeProb c s =
      ((1 - c) / c ^ 2) * Real.cayleyTreePowTerm (ℓ + 1) s (c * Real.exp (-c)) := by
  have hcne : c ≠ 0 := hc0.ne'
  rcases lt_trichotomy s (ℓ + 1) with hs | rfl | hs
  · rw [treeDSPL_def, Real.cayleyTreePowTerm_of_lt (by omega) hs,
      ite_eq_right_iff.mpr (fun _ ↦ by omega), zero_mul, mul_zero]
  · rw [treeDSPL_def, erPairTreeSizeProb_def, Real.cayleyTreePowTerm_self (by omega),
      ite_eq_left_iff.mpr (fun _ ↦ by omega), ite_eq_left_iff.mpr (fun _ ↦ by omega)]
    simp only [show ℓ + 1 - ℓ - 1 = 0 by omega, Nat.factorial_zero, Nat.cast_one, div_one,
      show ℓ + 1 - 2 = ℓ - 1 by omega]
    have hpow_l : ((ℓ + 1 : ℕ) : ℝ) * ((ℓ + 1 : ℕ) : ℝ) ^ (ℓ - 1) =
        ((ℓ + 1 : ℕ) : ℝ) ^ ℓ := by
      rw [← pow_succ', show ℓ - 1 + 1 = ℓ by omega]
    have hpow_c : c ^ 2 * c ^ (ℓ - 1) = c ^ (ℓ + 1) := by
      rw [← pow_add, show 2 + (ℓ - 1) = ℓ + 1 by omega]
    have hexp_s : Real.exp (-c * ((ℓ + 1 : ℕ) : ℝ)) = (Real.exp (-c)) ^ (ℓ + 1) := by
      rw [← Real.exp_nat_mul]; congr 1; ring
    have hl_ne : ((ℓ + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hfac_ne : ((ℓ - 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    rw [hexp_s, mul_pow]; field_simp [hcne, hl_ne, hfac_ne]
    calc
      ((ℓ + 1 : ℕ) : ℝ) * c ^ 2 * ((ℓ + 1 : ℕ) : ℝ) ^ (ℓ - 1) * c ^ (ℓ - 1)
          = (((ℓ + 1 : ℕ) : ℝ) * ((ℓ + 1 : ℕ) : ℝ) ^ (ℓ - 1)) * (c ^ 2 * c ^ (ℓ - 1)) := by ring
      _ = ((ℓ + 1 : ℕ) : ℝ) ^ ℓ * c ^ (ℓ + 1) := by rw [hpow_l, hpow_c]
  · rw [treeDSPL_def, erPairTreeSizeProb_def, Real.cayleyTreePowTerm_of_gt (by omega) hs,
      ite_eq_left_iff.mpr (fun _ ↦ by omega), ite_eq_left_iff.mpr (fun _ ↦ by omega),
      show s - (ℓ + 1) - 1 = s - ℓ - 2 by omega, show s - (ℓ + 1) = s - ℓ - 1 by omega]
    have hexp_s : Real.exp (-c * (s : ℝ)) = (Real.exp (-c)) ^ s := by
      rw [← Real.exp_nat_mul]; congr 1; ring
    have hpow_s : (s : ℝ) ^ ℓ * (s : ℝ) ^ (s - ℓ - 2) = (s : ℝ) ^ (s - 2) := by
      rw [← pow_add]; congr 1; omega
    have hpow_c : c ^ 2 * c ^ (s - 2) = c ^ s := by
      rw [← pow_add, show 2 + (s - 2) = s by omega]
    have hs_pos : 0 < (s : ℝ) := Nat.cast_pos.mpr (by omega)
    have hfac1 : ((s - 2).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hfac2 : ((s - ℓ - 1).factorial : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    rw [hexp_s, mul_pow]; field_simp [hcne, hs_pos.ne', hfac1, hfac2]
    calc
      c ^ 2 * (s : ℝ) ^ (s - 2) * c ^ (s - 2)
          = ((s : ℝ) ^ ℓ * (s : ℝ) ^ (s - ℓ - 2)) * (c ^ 2 * c ^ (s - 2)) := by rw [hpow_s]; ring
      _ = (s : ℝ) ^ ℓ * (s : ℝ) ^ (s - ℓ - 2) * c ^ s := by rw [hpow_c]

/-- Summability of $P(L = \ell \mid S = s) \widehat{P}(S = s)$ for $0 < c < 1$ and $\ell \ge 1$.
-/
theorem summable_treeDSPL_mul_erPairTreeSizeProb {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1)
    {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    Summable fun s : ℕ ↦ treeDSPL s ℓ * erPairTreeSizeProb c s :=
  ((Real.summable_cayleyTreePowTerm (ℓ + 1)
    (abs_mul_exp_neg_lt_exp_neg_one hc0 hc1)).mul_left ((1 - c) / c ^ 2)).congr fun s ↦
    (term_treeDSPL_mul_erPairTreeSizeProb hc0 hc1 hℓ s).symm

/-- `HasSum` law of total probability identity
$\sum_{s = 0}^{\infty} P(L = \ell \mid S = s) \widehat{P}(S = s) = P(L = \ell \mid L < \infty)$
for $0 < c < 1$ and $\ell \ge 1$ (Eqs. 13 and 18–24). -/
theorem hasSum_treeDSPL_mul_erPairTreeSizeProb {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1)
    {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    HasSum (fun s : ℕ ↦ treeDSPL s ℓ * erPairTreeSizeProb c s) (erGeomDSPL c ℓ) := by
  have h := (Real.hasSum_neg_lambertW_neg_pow (by omega : 1 ≤ ℓ + 1)
    (abs_mul_exp_neg_lt_exp_neg_one hc0 hc1)).mul_left ((1 - c) / c ^ 2)
  rw [neg_lambertW_neg_mul_exp_neg hc1.le] at h
  have hval : ((1 - c) / c ^ 2) * c ^ (ℓ + 1) = erGeomDSPL c ℓ := by
    rw [erGeomDSPL_def, ite_eq_left_iff.mpr (fun _ ↦ by omega),
      show c ^ (ℓ + 1) = c ^ 2 * c ^ (ℓ - 1) by rw [← pow_add, show 2 + (ℓ - 1) = ℓ + 1 by omega]]
    field_simp [hc0.ne']
  rw [hval] at h
  exact h.congr_fun fun s ↦ term_treeDSPL_mul_erPairTreeSizeProb hc0 hc1 hℓ s

/-- Law of total probability evaluation
$\sum_{s = 0}^{\infty} P(L = \ell \mid S = s) \widehat{P}(S = s) = P(L = \ell \mid L < \infty)$
for $0 < c < 1$ and $\ell \ge 1$ (Eqs. 13 and 18–24). -/
theorem tsum_treeDSPL_mul_erPairTreeSizeProb {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1)
    {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    ∑' s : ℕ, treeDSPL s ℓ * erPairTreeSizeProb c s = erGeomDSPL c ℓ :=
  (hasSum_treeDSPL_mul_erPairTreeSizeProb hc0 hc1 hℓ).tsum_eq

private lemma summable_geom_half_bound {g : ℕ → ℝ} {C B x : ℝ}
    (hC : 0 ≤ C) (hB : 0 ≤ B) (hx0 : 0 ≤ x) (hBx : B * x ≤ 1 / 2)
    (hg : ∀ k : ℕ, |g k| ≤ C * B ^ k) :
    Summable fun k : ℕ ↦ g k * x ^ k := by
  refine ((summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num)).mul_left C).of_norm_bounded fun k ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg hx0]
  calc
    |g k| * x ^ k ≤ (C * B ^ k) * x ^ k := mul_le_mul_of_nonneg_right (hg k) (pow_nonneg hx0 k)
    _ = C * (B * x) ^ k := by rw [mul_pow]; ring
    _ ≤ C * (1 / 2 : ℝ) ^ k :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg hB hx0) hBx k) hC

private lemma nat_pow_sub_two_div_factorial_le_exp_pow {s : ℕ} (hs : 2 ≤ s) :
    (s : ℝ) ^ (s - 2) / ((s - 2).factorial : ℝ) ≤ Real.exp 1 ^ s := by
  have h1 : (s : ℝ) ^ (s - 2) / ((s - 2).factorial : ℝ) ≤ (s : ℝ) ^ s / (s.factorial : ℝ) := by
    have hfac_nat : s.factorial ≤ (s - 2).factorial * s ^ 2 := by
      have hs_eq : s = (s - 2) + 1 + 1 := by omega
      have h1_le : s - 2 + 1 ≤ s := by omega
      rw [hs_eq, Nat.factorial_succ, Nat.factorial_succ, ← hs_eq]
      calc
        s * ((s - 2 + 1) * (s - 2).factorial)
            ≤ s * (s * (s - 2).factorial) :=
          Nat.mul_le_mul_left s (Nat.mul_le_mul_right _ h1_le)
        _ = (s - 2).factorial * s ^ 2 := by ring
    have hfac_real : (s.factorial : ℝ) ≤ ((s - 2).factorial : ℝ) * (s : ℝ) ^ 2 := by
      exact_mod_cast hfac_nat
    rw [div_le_div_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos _))
      (Nat.cast_pos.mpr (Nat.factorial_pos _))]
    calc
      (s : ℝ) ^ (s - 2) * (s.factorial : ℝ)
          ≤ (s : ℝ) ^ (s - 2) * (((s - 2).factorial : ℝ) * (s : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_left hfac_real (by positivity)
      _ = (s : ℝ) ^ s * ((s - 2).factorial : ℝ) := by
        rw [← mul_assoc, mul_right_comm ((s : ℝ) ^ (s - 2)), ← pow_add, show s - 2 + 2 = s by omega]
  have h2 : (s : ℝ) ^ s / (s.factorial : ℝ) ≤ Real.exp 1 ^ s := by
    have hsum := Real.sum_le_exp_of_nonneg (Nat.cast_nonneg (α := ℝ) s) (s + 1)
    have hterm := Finset.single_le_sum (f := fun i : ℕ ↦ (s : ℝ) ^ i / (i.factorial : ℝ))
      (fun _ _ ↦ by positivity) (Finset.mem_range.mpr (Nat.lt_succ_self s))
    rw [← Real.exp_one_rpow, Real.rpow_natCast] at hsum
    exact hterm.trans hsum
  exact h1.trans h2

private lemma abs_tsum_geom_half_le {g : ℕ → ℝ} {C B x : ℝ}
    (hC : 0 ≤ C) (hB : 0 ≤ B) (hx0 : 0 ≤ x) (hBx : B * x ≤ 1 / 2)
    (hg : ∀ k : ℕ, |g k| ≤ C * B ^ k) :
    |∑' k : ℕ, g k * x ^ k| ≤ 2 * C := by
  have hsum := summable_geom_half_bound hC hB hx0 hBx hg
  have hgeom : ∑' k : ℕ, C * (1 / 2 : ℝ) ^ k = 2 * C := by
    rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)]; ring
  rw [← Real.norm_eq_abs, ← hgeom]
  refine (norm_tsum_le_tsum_norm hsum.norm).trans
    (Summable.tsum_le_tsum (fun k ↦ ?_) hsum.norm
      ((summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)).mul_left C))
  rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg hx0]
  calc
    |g k| * x ^ k ≤ (C * B ^ k) * x ^ k := mul_le_mul_of_nonneg_right (hg k) (pow_nonneg hx0 k)
    _ = C * (B * x) ^ k := by rw [mul_pow]; ring
    _ ≤ C * (1 / 2 : ℝ) ^ k :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg hB hx0) hBx k) hC

private lemma power_series_vanish_of_Ioo {f : ℕ → ℝ} {x₀ M B : ℝ}
    (hx₀ : 0 < x₀) (hM : 0 ≤ M) (hB : 0 ≤ B)
    (hbound : ∀ s : ℕ, |f s| ≤ M * B ^ s) (hB_rad : B * x₀ ≤ 1 / 2)
    (hvanish : ∀ x : ℝ, 0 < x → x < x₀ → ∑' s : ℕ, f s * x ^ s = 0) :
    ∀ s : ℕ, f s = 0 := by
  have hsummable_tail : ∀ (n : ℕ) {x : ℝ}, 0 ≤ x → x ≤ x₀ →
      Summable fun k : ℕ ↦ f (n + k) * x ^ k := fun n {x} hx0 hxx₀ ↦
    summable_geom_half_bound (by positivity : 0 ≤ M * B ^ n) hB hx0
      ((mul_le_mul_of_nonneg_left hxx₀ hB).trans hB_rad)
      fun k ↦ (hbound (n + k)).trans_eq (by rw [pow_add]; ring)
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have htail_zero : ∀ x : ℝ, 0 < x → x < x₀ → ∑' k : ℕ, f (n + k) * x ^ k = 0 := by
      intro x hxpos hxx₀
      have hfull := hvanish x hxpos hxx₀
      have h0 := hsummable_tail 0 hxpos.le hxx₀.le; simp only [zero_add] at h0
      rw [← h0.sum_add_tsum_nat_add n] at hfull
      have hpref : ∑ s ∈ Finset.range n, f s * x ^ s = 0 :=
        Finset.sum_eq_zero fun s hs ↦ by rw [ih s (Finset.mem_range.mp hs), zero_mul]
      have hfactor : ∑' k : ℕ, f (k + n) * x ^ (k + n) =
          x ^ n * ∑' k : ℕ, f (n + k) * x ^ k := by
        rw [← tsum_mul_left]
        exact tsum_congr fun k ↦ by rw [Nat.add_comm k n, pow_add]; ring
      rw [hpref, zero_add, hfactor] at hfull
      exact (mul_eq_zero.mp hfull).resolve_left (pow_ne_zero n hxpos.ne')
    have hfn_le : ∀ x : ℝ, 0 < x → x < x₀ → |f n| ≤ 2 * (M * B ^ (n + 1)) * x := by
      intro x hxpos hxx₀
      have hzero := htail_zero x hxpos hxx₀
      rw [(hsummable_tail n hxpos.le hxx₀.le).tsum_eq_zero_add] at hzero
      simp only [add_zero, pow_zero, mul_one] at hzero
      have htail1 : ∑' k : ℕ, f (n + (k + 1)) * x ^ (k + 1) =
          x * ∑' k : ℕ, f (n + 1 + k) * x ^ k := by
        rw [← tsum_mul_left]
        exact tsum_congr fun k ↦ by rw [show n + (k + 1) = n + 1 + k by omega, pow_succ]; ring
      rw [show f n = -(∑' k : ℕ, f (n + (k + 1)) * x ^ (k + 1)) by linarith, abs_neg,
        htail1, abs_mul, abs_of_nonneg hxpos.le]
      have hbound1 := abs_tsum_geom_half_le (g := fun k ↦ f (n + 1 + k))
        (by positivity : 0 ≤ M * B ^ (n + 1)) hB hxpos.le
        ((mul_le_mul_of_nonneg_left hxx₀.le hB).trans hB_rad)
        fun k ↦ (hbound (n + 1 + k)).trans_eq (by rw [pow_add]; ring)
      nlinarith
    by_contra hfn_ne
    have hpos : 0 < |f n| := abs_pos.mpr hfn_ne
    set K : ℝ := 2 * (M * B ^ (n + 1)) + 1
    have hK : 0 < K := by positivity
    set x : ℝ := min (x₀ / 2) (|f n| / (2 * K))
    have hxpos : 0 < x := lt_min (half_pos hx₀) (div_pos hpos (by positivity))
    have hxK : K * x ≤ |f n| / 2 :=
      (mul_le_mul_of_nonneg_left (min_le_right _ _) hK.le).trans_eq (by field_simp [hK.ne'])
    have hcontr := hfn_le x hxpos ((min_le_left _ _).trans_lt (half_lt_self hx₀))
    have h2M : 2 * (M * B ^ (n + 1)) * x ≤ K * x :=
      mul_le_mul_of_nonneg_right (by simp only [K]; linarith) hxpos.le
    linarith

/-- **Uniqueness of $c$-independent solution** (Eqs. 22–24): if $a : \mathbb{N} \to \mathbb{R}$
satisfies $a(0) = a(1) = 0$, has at most exponential growth $|a(s)| \le C R^s$, and solves
$\sum_{s=0}^{\infty} a(s) \widehat{P}(S = s) = P(L = \ell \mid L < \infty)$ for all
$c \in (0, c_0)$ ($0 < c_0 \le 1$, $\ell \ge 1$), then $a(s) = P(L = \ell \mid S = s)$ for every
$s \in \mathbb{N}$. -/
theorem treeDSPL_unique_of_erPairTreeSizeProb {c₀ : ℝ} (hc₀0 : 0 < c₀) (hc₀1 : c₀ ≤ 1)
    {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {a : ℕ → ℝ} (ha0 : a 0 = 0) (ha1 : a 1 = 0)
    (hgrowth : ∃ C R : ℝ, 0 ≤ R ∧ ∀ s : ℕ, |a s| ≤ C * R ^ s)
    (hsum : ∀ c : ℝ, 0 < c → c < c₀ →
      ∑' s : ℕ, a s * erPairTreeSizeProb c s = erGeomDSPL c ℓ) :
    ∀ s : ℕ, a s = treeDSPL s ℓ := by
  obtain ⟨C, R, hR0, ha_bound⟩ := hgrowth
  set M : ℝ := |C| + 1
  set B : ℝ := (R + 1) * Real.exp 1 + 1
  have hM : 0 ≤ M := by positivity
  have hB : 0 ≤ B := by positivity
  set c₁ : ℝ := c₀ / 2
  have hc₁0 : 0 < c₁ := half_pos hc₀0
  have hc₁1 : c₁ < 1 := (half_lt_self hc₀0).trans_le hc₀1
  set x₀ : ℝ := min (c₁ * Real.exp (-c₁)) (1 / (2 * B))
  have hx₀_pos : 0 < x₀ := lt_min (mul_pos hc₁0 (Real.exp_pos (-c₁))) (by positivity)
  have hx₀_lt_exp : x₀ < Real.exp (-1) :=
    (min_le_left _ _).trans_lt (mul_exp_neg_lt_exp_neg_one hc₁0 hc₁1)
  have hB_rad : B * x₀ ≤ 1 / 2 := by
    have hBpos : 0 < B := by positivity
    exact (mul_le_mul_of_nonneg_left (min_le_right _ _) hB).trans_eq (by field_simp [hBpos.ne'])
  let coeff : ℕ → ℝ := fun s ↦
    if 2 ≤ s then (a s - treeDSPL s ℓ) * ((s : ℝ) ^ (s - 2) / ((s - 2).factorial : ℝ)) else 0
  have hcoeff_bound : ∀ s : ℕ, |coeff s| ≤ M * B ^ s := by
    intro s; dsimp only [coeff]; split_ifs with hs
    · have hs_pos : 0 < (s : ℝ) := Nat.cast_pos.mpr (by omega)
      have hfac_nonneg : 0 ≤ (s : ℝ) ^ (s - 2) / ((s - 2).factorial : ℝ) := by positivity
      rw [abs_mul, abs_of_nonneg hfac_nonneg]
      have htree : |treeDSPL s ℓ| ≤ 1 := by
        rw [abs_of_nonneg (treeDSPL_nonneg s ℓ)]; exact treeDSPL_le_one s ℓ
      have hdiff : |a s - treeDSPL s ℓ| ≤ M * (R + 1) ^ s := by
        have h1_le : (1 : ℝ) ≤ (R + 1) ^ s := one_le_pow₀ (by linarith)
        calc
          |a s - treeDSPL s ℓ| ≤ |a s| + |treeDSPL s ℓ| := abs_sub _ _
          _ ≤ C * R ^ s + 1 := add_le_add (ha_bound s) htree
          _ ≤ |C| * (R + 1) ^ s + 1 * (R + 1) ^ s :=
            add_le_add (mul_le_mul (le_abs_self C) (pow_le_pow_left₀ hR0 (by linarith) s)
              (by positivity) (abs_nonneg C)) (by linarith)
          _ = M * (R + 1) ^ s := by simp only [M]; ring
      calc
        |a s - treeDSPL s ℓ| * ((s : ℝ) ^ (s - 2) / ((s - 2).factorial : ℝ))
            ≤ (M * (R + 1) ^ s) * Real.exp 1 ^ s :=
          mul_le_mul hdiff (nat_pow_sub_two_div_factorial_le_exp_pow hs)
            (by positivity) (by positivity)
        _ = M * ((R + 1) * Real.exp 1) ^ s := by rw [mul_pow]; ring
        _ ≤ M * B ^ s := mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (by positivity) (by simp only [B]; linarith) s) hM
    · rw [abs_zero]; positivity
  have hcoeff_vanish : ∀ x : ℝ, 0 < x → x < x₀ → ∑' s : ℕ, coeff s * x ^ s = 0 := by
    intro x hxpos hxx₀
    set c : ℝ := -Real.lambertW (-x)
    have hnegx_gt : -Real.exp (-1) < -x := neg_lt_neg (hxx₀.trans hx₀_lt_exp)
    have hW_lt0 : Real.lambertW (-x) < 0 := by
      rw [← Real.lambertW_zero]
      exact Real.lambertW_strictMonoOn hnegx_gt.le (by simp [(Real.exp_pos (-1)).le])
        (neg_lt_zero.mpr hxpos)
    have hc0 : 0 < c := by simp only [c]; linarith
    have hc_lt_c₁ : c < c₁ := by
      have hW_c₁ : Real.lambertW (-(c₁ * Real.exp (-c₁))) = -c₁ := by
        linarith [neg_lambertW_neg_mul_exp_neg hc₁1.le]
      have hmono := Real.lambertW_strictMonoOn
        (show -Real.exp (-1) ≤ -(c₁ * Real.exp (-c₁)) by
          linarith [mul_exp_neg_lt_exp_neg_one hc₁0 hc₁1])
        hnegx_gt.le (by linarith [hxx₀.trans_le (min_le_left _ _)])
      rw [hW_c₁] at hmono; simp only [c]; linarith
    have hc_lt_c₀ : c < c₀ := hc_lt_c₁.trans (half_lt_self hc₀0)
    have hc1 : c < 1 := hc_lt_c₀.trans_le hc₀1
    have hcx : c * Real.exp (-c) = x := by
      have hmul := Real.lambertW_mul_exp hnegx_gt.le
      rw [show Real.lambertW (-x) = -c by simp only [c]; ring] at hmul; linarith
    have hterm_eq : ∀ s : ℕ,
        a s * erPairTreeSizeProb c s - treeDSPL s ℓ * erPairTreeSizeProb c s =
          ((1 - c) / c ^ 2) * (coeff s * x ^ s) := by
      intro s; rw [← hcx]
      rcases s with _ | _ | k
      · simp [ha0, treeDSPL_def, erPairTreeSizeProb_def, coeff]
      · simp [ha1, treeDSPL_def, erPairTreeSizeProb_def, coeff]
      · set s : ℕ := k + 2; dsimp only [coeff]
        rw [erPairTreeSizeProb_def, ite_eq_left_iff.mpr (fun _ ↦ by omega),
          ite_eq_left_iff.mpr (fun _ ↦ by omega)]
        have hexp_s : Real.exp (-c * (s : ℝ)) = (Real.exp (-c)) ^ s := by
          rw [← Real.exp_nat_mul]; congr 1; ring
        have hpow_c : c ^ 2 * c ^ (s - 2) = c ^ s := by
          rw [← pow_add, show 2 + (s - 2) = s by omega]
        rw [hexp_s, mul_pow]
        field_simp [hc0.ne', (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (s - 2)))]
        calc
          c ^ 2 * c ^ (s - 2) * (a s - treeDSPL s ℓ)
              = (a s - treeDSPL s ℓ) * (c ^ 2 * c ^ (s - 2)) := by ring
          _ = (a s - treeDSPL s ℓ) * c ^ s := by rw [hpow_c]
    have hcoeff_sum : Summable fun s : ℕ ↦ coeff s * x ^ s :=
      summable_geom_half_bound hM hB hxpos.le
        ((mul_le_mul_of_nonneg_left hxx₀.le hB).trans hB_rad) hcoeff_bound
    have htree_sum := summable_treeDSPL_mul_erPairTreeSizeProb hc0 hc1 hℓ
    have ha_sum : Summable fun s : ℕ ↦ a s * erPairTreeSizeProb c s :=
      ((hcoeff_sum.mul_left ((1 - c) / c ^ 2)).add htree_sum).congr fun s ↦ by
        linarith [hterm_eq s]
    have htsum_diff : ((1 - c) / c ^ 2) * ∑' s : ℕ, coeff s * x ^ s = 0 := by
      rw [← tsum_mul_left,
        show (fun s : ℕ ↦ ((1 - c) / c ^ 2) * (coeff s * x ^ s)) =
          (fun s : ℕ ↦ a s * erPairTreeSizeProb c s - treeDSPL s ℓ * erPairTreeSizeProb c s) from
          funext fun s ↦ (hterm_eq s).symm,
        ha_sum.tsum_sub htree_sum, hsum c hc0 hc_lt_c₀,
        tsum_treeDSPL_mul_erPairTreeSizeProb hc0 hc1 hℓ, sub_self]
    have h1c : 0 < 1 - c := by linarith
    exact (mul_eq_zero.mp htsum_diff).resolve_left (by positivity)
  have hcoeff_zero := power_series_vanish_of_Ioo hx₀_pos hM hB hcoeff_bound hB_rad hcoeff_vanish
  intro s
  rcases s with _ | _ | k
  · simp [ha0, treeDSPL_def]
  · simp [ha1, treeDSPL_def]
  · set s : ℕ := k + 2
    have hc0 := hcoeff_zero s; dsimp only [coeff] at hc0
    rw [ite_eq_left_iff.mpr (fun _ ↦ by omega)] at hc0
    have hs_pos : 0 < (s : ℝ) := Nat.cast_pos.mpr (by omega)
    have hfac_pos : 0 < (s : ℝ) ^ (s - 2) / ((s - 2).factorial : ℝ) := by positivity
    linarith [(mul_eq_zero.mp hc0).resolve_right hfac_pos.ne']

/-! ### Section II.4: Ratio Formula, Unimodal Mode, and $\sqrt{s}$ Scaling (Eqs. 25–27) -/

/-- Adjacent probability ratio $\frac{P(L = \ell + 1 \mid S = s)}{P(L = \ell \mid S = s)} =
\frac{\ell + 2}{\ell + 1} \cdot \frac{s - \ell - 1}{s}$ for $s \ge 2$ and
$1 \le \ell \le s - 2$ (Eq. 25). -/
theorem treeDSPL_succ_div {s ℓ : ℕ} (hs : 2 ≤ s) (hℓ1 : 1 ≤ ℓ) (hℓ2 : ℓ + 1 ≤ s - 1) :
    treeDSPL s (ℓ + 1) / treeDSPL s ℓ =
      (((ℓ + 2 : ℕ) : ℝ) / ((ℓ + 1 : ℕ) : ℝ)) * (((s - ℓ - 1 : ℕ) : ℝ) / (s : ℝ)) := by
  rw [treeDSPL_def, treeDSPL_def, ite_eq_left_iff.mpr (fun _ ↦ by omega),
    ite_eq_left_iff.mpr (fun _ ↦ by omega), show ℓ + 1 + 1 = ℓ + 2 by omega,
    show s - (ℓ + 1) - 1 = s - ℓ - 2 by omega]
  have hfac_step : ((s - ℓ - 1).factorial : ℝ) =
      ((s - ℓ - 1 : ℕ) : ℝ) * ((s - ℓ - 2).factorial : ℝ) := by
    rw [show s - ℓ - 1 = (s - ℓ - 2) + 1 by omega, Nat.factorial_succ, Nat.cast_mul]
  rw [hfac_step, pow_succ']
  have hs_ne : (s : ℝ) ≠ 0 := by positivity
  have hℓ1_ne : ((ℓ + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hsub_ne : ((s - ℓ - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hfac2_ne : ((s - ℓ - 2).factorial : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hfacs_ne : ((s - 2).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  field_simp [hs_ne, hℓ1_ne, hsub_ne, hfac2_ne, hfacs_ne]

private lemma lt_mul_succ_iff_sqrt_lt (s ℓ : ℕ) :
    (s : ℝ) < ((ℓ + 1 : ℕ) : ℝ) * ((ℓ + 2 : ℕ) : ℝ) ↔
      (Real.sqrt (4 * (s : ℝ) + 1) - 3) / 2 < (ℓ : ℝ) := by
  have h4s : 0 < 4 * (s : ℝ) + 1 := by positivity
  have h2l : 0 < 2 * (ℓ : ℝ) + 3 := by positivity
  have hiff1 : (Real.sqrt (4 * (s : ℝ) + 1) - 3) / 2 < (ℓ : ℝ) ↔
      Real.sqrt (4 * (s : ℝ) + 1) < 2 * (ℓ : ℝ) + 3 := by
    constructor <;> intro h <;> linarith
  rw [hiff1, Real.sqrt_lt' h2l]; push_cast
  constructor <;> intro h <;> linarith

private lemma eq_mul_succ_iff_sqrt_eq (s ℓ : ℕ) :
    (s : ℝ) = ((ℓ + 1 : ℕ) : ℝ) * ((ℓ + 2 : ℕ) : ℝ) ↔
      (ℓ : ℝ) = (Real.sqrt (4 * (s : ℝ) + 1) - 3) / 2 := by
  have h4s : 0 ≤ 4 * (s : ℝ) + 1 := by positivity
  have h2l : 0 ≤ 2 * (ℓ : ℝ) + 3 := by positivity
  constructor
  · intro h
    have hsq : Real.sqrt (4 * (s : ℝ) + 1) = 2 * (ℓ : ℝ) + 3 := by
      rw [← Real.sqrt_sq h2l]; congr 1; push_cast at h; linarith
    linarith
  · intro h
    have hsq2 : 4 * (s : ℝ) + 1 = (2 * (ℓ : ℝ) + 3) ^ 2 := by
      rw [← show Real.sqrt (4 * (s : ℝ) + 1) = 2 * (ℓ : ℝ) + 3 by linarith, Real.sq_sqrt h4s]
    push_cast; linarith

/-- Descent threshold equivalence (Eq. 26): for $s \ge 2$ and
$1 \le \ell \le s - 2$,
$P(L = \ell + 1 \mid S = s) < P(L = \ell \mid S = s) \iff \ell > \frac{\sqrt{4s + 1} - 3}{2}$.
-/
theorem treeDSPL_succ_lt_iff {s ℓ : ℕ} (hs : 2 ≤ s) (hℓ1 : 1 ≤ ℓ) (hℓ2 : ℓ + 1 ≤ s - 1) :
    treeDSPL s (ℓ + 1) < treeDSPL s ℓ ↔ (Real.sqrt (4 * (s : ℝ) + 1) - 3) / 2 < (ℓ : ℝ) := by
  have hPpos : 0 < treeDSPL s ℓ := by
    rw [treeDSPL_def, ite_eq_left_iff.mpr (fun _ ↦ by omega)]; positivity
  rw [← div_lt_one hPpos, treeDSPL_succ_div hs hℓ1 hℓ2, div_mul_div_comm,
    div_lt_one (by positivity : 0 < ((ℓ + 1 : ℕ) : ℝ) * (s : ℝ)),
    ← lt_mul_succ_iff_sqrt_lt,
    show ((s - ℓ - 1 : ℕ) : ℝ) = (s : ℝ) - (ℓ : ℝ) - 1 by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]]
  push_cast; constructor <;> intro h <;> linarith

/-- Plateau tie characterization: for $s \ge 2$ and $1 \le \ell \le s - 2$,
$P(L = \ell + 1 \mid S = s) = P(L = \ell \mid S = s) \iff \ell = \frac{\sqrt{4s + 1} - 3}{2}$.
-/
theorem treeDSPL_succ_eq_iff {s ℓ : ℕ} (hs : 2 ≤ s) (hℓ1 : 1 ≤ ℓ) (hℓ2 : ℓ + 1 ≤ s - 1) :
    treeDSPL s (ℓ + 1) = treeDSPL s ℓ ↔ (ℓ : ℝ) = (Real.sqrt (4 * (s : ℝ) + 1) - 3) / 2 := by
  have hPpos : 0 < treeDSPL s ℓ := by
    rw [treeDSPL_def, ite_eq_left_iff.mpr (fun _ ↦ by omega)]; positivity
  have hden : 0 < ((ℓ + 1 : ℕ) : ℝ) * (s : ℝ) := by positivity
  rw [← div_eq_one_iff_eq hPpos.ne', treeDSPL_succ_div hs hℓ1 hℓ2, div_mul_div_comm,
    div_eq_one_iff_eq hden.ne', ← eq_mul_succ_iff_sqrt_eq,
    show ((s - ℓ - 1 : ℕ) : ℝ) = (s : ℝ) - (ℓ : ℝ) - 1 by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]]
  push_cast; constructor <;> intro h <;> linarith

/-- Mode $\ell_{\mathrm{mode}} = \lfloor (\sqrt{4s + 1} - 3)/2 \rfloor + 1$ of the conditional
tree DSPL $P(L = \ell \mid S = s)$ (Eq. 27), defined as the least integer
$\ell \ge 1$ where $P(L = \ell + 1 \mid S = s) < P(L = \ell \mid S = s)$. -/
@[expose] noncomputable def treeDSPLMode (s : ℕ) : ℕ :=
  Int.toNat (⌊(Real.sqrt (4 * (s : ℝ) + 1) - 3) / 2⌋ + 1)

/-- Definitional unfolding of `treeDSPLMode`. -/
theorem treeDSPLMode_def (s : ℕ) :
    treeDSPLMode s = Int.toNat (⌊(Real.sqrt (4 * (s : ℝ) + 1) - 3) / 2⌋ + 1) := rfl

private lemma sqrt_threshold_pos {s : ℕ} (hs : 3 ≤ s) :
    0 < (Real.sqrt (4 * (s : ℝ) + 1) - 3) / 2 := by
  have hs3 : (3 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
  have h3 : (3 : ℝ) < Real.sqrt (4 * (s : ℝ) + 1) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by linarith)
  linarith

private lemma treeDSPLMode_cast_eq {s : ℕ} (hs : 3 ≤ s) :
    (treeDSPLMode s : ℝ) = (⌊(Real.sqrt (4 * (s : ℝ) + 1) - 3) / 2⌋ : ℝ) + 1 := by
  rw [treeDSPLMode_def]
  have hfl0 : (0 : ℤ) ≤ ⌊(Real.sqrt (4 * (s : ℝ) + 1) - 3) / 2⌋ :=
    Int.floor_nonneg.mpr (sqrt_threshold_pos hs).le
  exact_mod_cast Int.toNat_of_nonneg
    (by omega : (0 : ℤ) ≤ ⌊(Real.sqrt (4 * (s : ℝ) + 1) - 3) / 2⌋ + 1)

/-- For $s \ge 3$, $\ell_{\mathrm{mode}} \ge 1$. -/
theorem one_le_treeDSPLMode {s : ℕ} (hs : 3 ≤ s) : 1 ≤ treeDSPLMode s := by
  rw [treeDSPLMode_def]
  have hfl : (0 : ℤ) ≤ ⌊(Real.sqrt (4 * (s : ℝ) + 1) - 3) / 2⌋ :=
    Int.floor_nonneg.mpr (sqrt_threshold_pos hs).le
  omega

/-- For $s \ge 3$, $\ell_{\mathrm{mode}} + 1 \le s - 1$. -/
theorem treeDSPLMode_add_one_le {s : ℕ} (hs : 3 ≤ s) : treeDSPLMode s + 1 ≤ s - 1 := by
  rw [treeDSPLMode_def]
  set x : ℝ := (Real.sqrt (4 * (s : ℝ) + 1) - 3) / 2
  have hfl0 : (0 : ℤ) ≤ ⌊x⌋ := Int.floor_nonneg.mpr (sqrt_threshold_pos hs).le
  rcases eq_or_lt_of_le hs with rfl | hs4
  · have hlt : x < 1 := by
      have hsq : Real.sqrt (4 * ((3 : ℕ) : ℝ) + 1) < 5 := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 5)]
        exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      change (Real.sqrt (4 * ((3 : ℕ) : ℝ) + 1) - 3) / 2 < 1
      rw [div_lt_one (by norm_num : (0 : ℝ) < 2)]; linarith
    have hfl_lt : ⌊x⌋ < 1 := Int.floor_lt.mpr (by simpa using hlt)
    omega
  · have hs_ge4 : (4 : ℝ) ≤ (s : ℝ) := by exact_mod_cast (show 4 ≤ s by omega)
    have hsq : Real.sqrt (4 * (s : ℝ) + 1) ≤ 2 * (s : ℝ) - 3 := by
      rw [← Real.sqrt_sq (by linarith : (0 : ℝ) ≤ 2 * (s : ℝ) - 3)]
      exact Real.sqrt_le_sqrt (by nlinarith)
    have hfl_le : (⌊x⌋ : ℝ) ≤ (s : ℝ) - 3 := (Int.floor_le x).trans (by simp only [x]; linarith)
    have hfl_int : ⌊x⌋ ≤ (s : ℤ) - 3 := by exact_mod_cast hfl_le
    omega

/-- At $\ell = \ell_{\mathrm{mode}}$ ($s \ge 3$), $P(L = \ell + 1 \mid S = s) <
P(L = \ell \mid S = s)$ (Eq. 27). -/
theorem treeDSPL_succ_lt_at_mode {s : ℕ} (hs : 3 ≤ s) :
    treeDSPL s (treeDSPLMode s + 1) < treeDSPL s (treeDSPLMode s) := by
  rw [treeDSPL_succ_lt_iff (by omega) (one_le_treeDSPLMode hs) (treeDSPLMode_add_one_le hs),
    treeDSPLMode_cast_eq hs]
  exact Int.lt_floor_add_one _

/-- Minimality of $\ell_{\mathrm{mode}}$: for $s \ge 3$, $\ell_{\mathrm{mode}}$ is the least
integer $\ell \ge 1$ satisfying $P(L = \ell + 1 \mid S = s) < P(L = \ell \mid S = s)$
(Eq. 27). -/
theorem treeDSPLMode_le_of_succ_lt {s ℓ : ℕ} (hs : 3 ≤ s) (hℓ1 : 1 ≤ ℓ) (hℓ2 : ℓ + 1 ≤ s - 1)
    (hdec : treeDSPL s (ℓ + 1) < treeDSPL s ℓ) :
    treeDSPLMode s ≤ ℓ := by
  have hx_lt := (treeDSPL_succ_lt_iff (by omega) hℓ1 hℓ2).mp hdec
  rw [treeDSPLMode_def]
  have hfl_lt : ⌊(Real.sqrt (4 * (s : ℝ) + 1) - 3) / 2⌋ < (ℓ : ℤ) := Int.floor_lt.mpr hx_lt
  omega

/-- Ceiling formula $\ell_{\mathrm{mode}} = \lceil (\sqrt{4s + 1} - 3)/2 \rceil$ (Eq. 27)
whenever $s \ge 3$ is not of the plateau-tie form $(k + 1)(k + 2)$. -/
theorem treeDSPLMode_eq_ceil_of_ne_mul_succ {s : ℕ} (hs : 3 ≤ s)
    (hne : ∀ k : ℕ, s ≠ (k + 1) * (k + 2)) :
    treeDSPLMode s = Int.toNat ⌈(Real.sqrt (4 * (s : ℝ) + 1) - 3) / 2⌉ := by
  rw [treeDSPLMode_def]
  set x : ℝ := (Real.sqrt (4 * (s : ℝ) + 1) - 3) / 2
  have hx0 : 0 < x := sqrt_threshold_pos hs
  have hnot_int : ∀ m : ℤ, x ≠ (m : ℝ) := by
    intro m hm
    have hm_pos : (0 : ℤ) < m := by exact_mod_cast hm ▸ hx0
    set k : ℕ := Int.toNat m
    have hmk : (m : ℝ) = (k : ℝ) := by exact_mod_cast (Int.toNat_of_nonneg hm_pos.le).symm
    rw [hmk] at hm
    exact hne k (by exact_mod_cast (eq_mul_succ_iff_sqrt_eq s k).mpr hm.symm)
  have hceil : ⌈x⌉ = ⌊x⌋ + 1 := by
    apply le_antisymm
    · rw [Int.ceil_le]; exact_mod_cast (Int.lt_floor_add_one x).le
    · have hlt : (⌊x⌋ : ℝ) < ⌈x⌉ :=
        (lt_of_le_of_ne (Int.floor_le x) (hnot_int ⌊x⌋).symm).trans_le (Int.le_ceil x)
      have hlt_int : ⌊x⌋ < ⌈x⌉ := by exact_mod_cast hlt
      omega
  rw [hceil]

/-- Large-tree asymptotic scaling $\ell_{\mathrm{mode}} \sim \sqrt{s}$ as $s \to \infty$
(Section II, line 720). -/
theorem isEquivalent_treeDSPLMode_sqrt :
    (fun s : ℕ ↦ (treeDSPLMode s : ℝ)) ~[atTop] (fun s : ℕ ↦ Real.sqrt (s : ℝ)) := by
  refine isEquivalent_of_tendsto_one ?_
  have hsqrt_lim :
      Tendsto (fun s : ℕ ↦ Real.sqrt (4 * (s : ℝ) + 1) / Real.sqrt (s : ℝ)) atTop (𝓝 2) := by
    have hrad : Tendsto (fun s : ℕ ↦ (4 : ℝ) + (1 : ℝ) / (s : ℝ)) atTop (𝓝 4) := by
      simpa using (tendsto_const_nhds (x := (4 : ℝ))).add
        ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_natCast_atTop_atTop)
    have h4 : Real.sqrt 4 = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hcont : Tendsto (fun s : ℕ ↦ Real.sqrt ((4 : ℝ) + (1 : ℝ) / (s : ℝ))) atTop (𝓝 2) := by
      simpa [Function.comp_def, h4] using (Real.continuous_sqrt.tendsto 4).comp hrad
    refine hcont.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with s hs
    have hs_pos : 0 < (s : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [← Real.sqrt_div (by positivity)]; congr 1; field_simp [hs_pos.ne']
  have hinv_sqrt : Tendsto (fun s : ℕ ↦ (Real.sqrt (s : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have hlow :
      Tendsto (fun s : ℕ ↦ ((Real.sqrt (4 * (s : ℝ) + 1) - 3) / 2) / Real.sqrt (s : ℝ))
        atTop (𝓝 1) := by
    have h := (hsqrt_lim.sub (hinv_sqrt.const_mul 3)).div_const 2
    rw [show ((2 : ℝ) - 3 * 0) / 2 = 1 by norm_num] at h
    exact h.congr' (by filter_upwards [eventually_ge_atTop 1] with _ _; ring)
  have hhigh :
      Tendsto (fun s : ℕ ↦ (((Real.sqrt (4 * (s : ℝ) + 1) - 3) / 2) + 1) / Real.sqrt (s : ℝ))
        atTop (𝓝 1) := by
    have h := hlow.add hinv_sqrt; rw [add_zero] at h
    exact h.congr' (by filter_upwards [eventually_ge_atTop 1] with _ _; ring)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hhigh ?_ ?_
  · filter_upwards [eventually_ge_atTop 3] with s hs
    have hs_pos : 0 < Real.sqrt (s : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))
    rw [Pi.div_apply, div_le_div_iff_of_pos_right hs_pos, treeDSPLMode_cast_eq hs]
    exact (Int.lt_floor_add_one _).le
  · filter_upwards [eventually_ge_atTop 3] with s hs
    have hs_pos : 0 < Real.sqrt (s : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))
    rw [Pi.div_apply, div_le_div_iff_of_pos_right hs_pos, treeDSPLMode_cast_eq hs]
    linarith [Int.floor_le ((Real.sqrt (4 * (s : ℝ) + 1) - 3) / 2)]

end Papers.arxiv_2310_01591
