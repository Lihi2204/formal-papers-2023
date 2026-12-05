module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jin Yan, Moitrish Majumdar, Stefano Ruffo,
   Yuzuru Sato, Christian Beck, Rainer Klages, "Transition to anomalous dynamics in a simple
   random map", arXiv:2308.09269 (v1), https://arxiv.org/abs/2308.09269, DOI:
   https://doi.org/10.1063/5.0176310. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_09269.Basic
public import Papers.arxiv_2308_09269.InvariantDensity
public import Papers.arxiv_2308_09269.MomentsAndExactACF
public import Mathlib.Analysis.SpecialFunctions.OrdinaryHypergeometric
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.Algebra.Field.GeomSum
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Semi-Markovian Analytical Approximation of the Pelikan Autocorrelation Function

Formalization of the commutative (semi-Markovian) approximation to the position autocorrelation
function $\langle x_k x_0 \rangle$ of the Pelikan random dynamical system with respect to the exact
invariant density $\rho_p(x)$ (`arXiv:2308.09269v1`, Section 3.3 and Appendix E). All results are
proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2308_09269.commOrbit`: commutative binomial orbit map after $k$ steps with $j$
  expanding branches $T_1$ and $k - j$ contracting branches $T_2$, together with specializations
  for $k = 2$ and $k = 3$.
- `Papers.arxiv_2308_09269.approxACF`: semi-Markovian approximation to the autocorrelation
  $\langle x_k x_0 \rangle$ integrating `commOrbit` against `pelikanDensity`.
- `Papers.arxiv_2308_09269.approxACF_two`, `Papers.arxiv_2308_09269.approxACF_three`,
  `Papers.arxiv_2308_09269.approxACF_two_at_one`,
  `Papers.arxiv_2308_09269.approxACF_three_at_one`: closed-form rational formulas for $k = 2, 3$
  and their deterministic doubling-map values at $p = 1$.
- `Papers.arxiv_2308_09269.halfSub`, `Papers.arxiv_2308_09269.tailBinomHypergeom`,
  `Papers.arxiv_2308_09269.sum_tailBinom_eq_tailBinomHypergeom`: index cutoff $K$ and Gauss
  hypergeometric ${}_2F_1$ representation of truncated binomial sums.
- `Papers.arxiv_2308_09269.integral_pelikanDensity_sq`,
  `Papers.arxiv_2308_09269.integral_pelikanDensity_fract_pow`: exact closed-form integrals of
  $x_0^2$ and $\mathrm{fract}(2^m x_0) x_0$ against $\rho_p(x_0)$ on $(0, 1)$.
- `Papers.arxiv_2308_09269.approxACF_eq_hypergeom`,
  `Papers.arxiv_2308_09269.approxACF_eq_paper`,
  `Papers.arxiv_2308_09269.approxACF_even_eq_paper`,
  `Papers.arxiv_2308_09269.approxACF_odd_eq_paper`,
  `Papers.arxiv_2308_09269.pelikanACF_one_sub_mean_sq`,
  `Papers.arxiv_2308_09269.pelikanNCF_one_general`: general-$k$ Gauss hypergeometric
  representation, verbatim even-$k$ and odd-$k$ forms of Eq. (21), and exact general-$k$
  exponential correlation decay $(1/12)(1/2)^k$ in the doubling-map limit $p = 1$.

## Source correspondence

- `rds_arxiv.tex:898-945`, `1327-1370` (`\label{x2-semiM}`, `Appendix E`): commutative
  approximation and closed forms for $k = 2, 3$.
- `rds_arxiv.tex:954-991`: general-$k$ Gauss hypergeometric formula
  (both even and odd $k$) and doubling-map exponential decay at $p = 1$.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2308_09269

open scoped BigOperators
open MeasureTheory Set

noncomputable section

/-! ### Commutative step operator and semi-Markovian autocorrelation -/

/-- Commutative (semi-Markovian) $k$-step orbit assuming $T_1 \circ T_2 \simeq \mathrm{id}$:
with $j$ expanding steps $T_1$ and $k - j$ contracting steps $T_2$, the net map is
$x \mapsto 2^{2j-k} x \bmod 1$ when $2j > k$ and $x \mapsto x / 2^{k-2j}$ when $2j \le k$
(`\label{x2-semiM}`, `rds_arxiv.tex:920-930, 1342-1349`). -/
def commOrbit (j k : ℕ) (x : ℝ) : ℝ :=
  if k < 2 * j then Int.fract ((2 : ℝ) ^ (2 * j - k) * x)
  else x / (2 : ℝ) ^ (k - 2 * j)

lemma commOrbit_def (j k : ℕ) :
    commOrbit j k = fun x ↦
      if k < 2 * j then Int.fract ((2 : ℝ) ^ (2 * j - k) * x)
      else x / (2 : ℝ) ^ (k - 2 * j) := by
  unfold commOrbit; rfl

@[simp]
lemma commOrbit_apply (j k : ℕ) (x : ℝ) :
    commOrbit j k x =
      if k < 2 * j then Int.fract ((2 : ℝ) ^ (2 * j - k) * x)
      else x / (2 : ℝ) ^ (k - 2 * j) := by
  unfold commOrbit; rfl

lemma commOrbit_two_zero (x : ℝ) : commOrbit 0 2 x = x / 4 := by
  rw [commOrbit_apply]
  norm_num

lemma commOrbit_two_one (x : ℝ) : commOrbit 1 2 x = x := by
  rw [commOrbit_apply]
  norm_num

lemma commOrbit_two_two (x : ℝ) : commOrbit 2 2 x = Int.fract (4 * x) := by
  rw [commOrbit_apply]
  norm_num

lemma commOrbit_three_zero (x : ℝ) : commOrbit 0 3 x = x / 8 := by
  rw [commOrbit_apply]
  norm_num

lemma commOrbit_three_one (x : ℝ) : commOrbit 1 3 x = x / 2 := by
  rw [commOrbit_apply]
  norm_num

lemma commOrbit_three_two (x : ℝ) : commOrbit 2 3 x = Int.fract (2 * x) := by
  rw [commOrbit_apply]
  norm_num

lemma commOrbit_three_three (x : ℝ) : commOrbit 3 3 x = Int.fract (8 * x) := by
  rw [commOrbit_apply]
  norm_num

/-- Semi-Markovian approximation to the $k$-step position autocorrelation function
$\langle x_k x_0 \rangle$ computed against the exact Pelikan invariant density $\rho_p(x_0)$. -/
def approxACF (p : ℝ) (k : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (k + 1),
    (Nat.choose k j : ℝ) * p ^ j * (1 - p) ^ (k - j) *
      ∫ x₀ in Ioo (0 : ℝ) 1, pelikanDensity p x₀ * (commOrbit j k x₀ * x₀)

lemma approxACF_def (p : ℝ) :
    approxACF p = fun k ↦
      ∑ j ∈ Finset.range (k + 1),
        (Nat.choose k j : ℝ) * p ^ j * (1 - p) ^ (k - j) *
          ∫ x₀ in Ioo (0 : ℝ) 1, pelikanDensity p x₀ * (commOrbit j k x₀ * x₀) := by
  unfold approxACF; rfl

@[simp]
lemma approxACF_apply (p : ℝ) (k : ℕ) :
    approxACF p k =
      ∑ j ∈ Finset.range (k + 1),
        (Nat.choose k j : ℝ) * p ^ j * (1 - p) ^ (k - j) *
          ∫ x₀ in Ioo (0 : ℝ) 1, pelikanDensity p x₀ * (commOrbit j k x₀ * x₀) := by
  unfold approxACF; rfl

/-! ### Dyadic integration of `x²` and `fract(2^m x) · x` against `pelikanDensity` -/

private lemma integral_dyadicInterval_sq (n : ℕ) :
    ∫ x in dyadicInterval n, x ^ 2 = (7 / 24 : ℝ) * (8 : ℝ)⁻¹ ^ n := by
  have hle : (2 : ℝ)⁻¹ ^ (n + 1) ≤ (2 : ℝ)⁻¹ ^ n :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ n)
  rw [dyadicInterval_def, integral_Ico_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hle, integral_pow]
  have h23 : ((2 : ℝ)⁻¹ ^ n) ^ 3 = (8 : ℝ)⁻¹ ^ n := by
    rw [← pow_mul, mul_comm, pow_mul]
    norm_num
  have h23s : ((2 : ℝ)⁻¹ ^ (n + 1)) ^ 3 = (8 : ℝ)⁻¹ * (8 : ℝ)⁻¹ ^ n := by
    rw [pow_succ' (2 : ℝ)⁻¹ n, mul_pow, h23]
    norm_num
  have hexp : (2 : ℕ) + 1 = 3 := rfl
  have hden : ((2 : ℕ) : ℝ) + 1 = 3 := by norm_num
  rw [hexp, hden, h23, h23s]
  ring

private def subDyadic (m k : ℕ) : Set ℝ :=
  Ico ((k : ℝ) / (2 : ℝ) ^ m) (((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ m)

private lemma measurableSet_subDyadic (m k : ℕ) : MeasurableSet (subDyadic m k) :=
  measurableSet_Ico

private lemma pairwise_disjoint_subDyadic (m : ℕ) (S : Finset ℕ) :
    Set.Pairwise (↑S) (Function.onFun Disjoint (subDyadic m)) := by
  intro j _ k _ hjk
  rw [Function.onFun, Set.disjoint_left]
  intro x hxj hxk
  simp only [subDyadic, mem_Ico] at hxj hxk
  have h2m : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  rcases lt_or_gt_of_ne hjk with hlt | hgt
  · have hle : ((j + 1 : ℕ) : ℝ) / (2 : ℝ) ^ m ≤ (k : ℝ) / (2 : ℝ) ^ m := by
      gcongr
      exact_mod_cast hlt
    linarith [hxj.2, hxk.1]
  · have hle : ((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ m ≤ (j : ℝ) / (2 : ℝ) ^ m := by
      gcongr
      exact_mod_cast hgt
    linarith [hxk.2, hxj.1]

private lemma dyadicInterval_eq_biUnion_subDyadic {n m : ℕ} (hnm : n < m) :
    dyadicInterval n =
      ⋃ k ∈ Finset.Ico (2 ^ (m - n - 1)) (2 ^ (m - n)), subDyadic m k := by
  have hm_eq1 : (m - n - 1) + (n + 1) = m := by omega
  have hm_eq2 : (m - n) + n = m := by omega
  have h2m : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  have hm1 : (2 : ℝ) ^ m = (2 : ℝ) ^ (m - n - 1) * (2 : ℝ) ^ (n + 1) := by
    rw [← pow_add, hm_eq1]
  have hm2 : (2 : ℝ) ^ m = (2 : ℝ) ^ (m - n) * (2 : ℝ) ^ n := by
    rw [← pow_add, hm_eq2]
  have hL : (2 ^ (m - n - 1) : ℝ) / (2 : ℝ) ^ m = (2 : ℝ)⁻¹ ^ (n + 1) := by
    rw [hm1, div_mul_cancel_left₀ (by positivity), inv_pow]
  have hR : (2 ^ (m - n) : ℝ) / (2 : ℝ) ^ m = (2 : ℝ)⁻¹ ^ n := by
    rw [hm2, div_mul_cancel_left₀ (by positivity), inv_pow]
  ext x
  simp only [mem_dyadicInterval_iff, mem_iUnion, exists_prop, Finset.mem_Ico, subDyadic, mem_Ico]
  constructor
  · rintro ⟨hx0, hx1⟩
    have hx_nn : 0 ≤ (2 : ℝ) ^ m * x :=
      mul_nonneg (le_of_lt h2m) (le_trans (by positivity) hx0)
    refine ⟨Nat.floor ((2 : ℝ) ^ m * x), ⟨?_, ?_⟩, ?_, ?_⟩
    · refine Nat.le_floor ?_
      rw [← div_le_iff₀' h2m]
      exact_mod_cast (hL ▸ hx0 : (2 ^ (m - n - 1) : ℝ) / (2 : ℝ) ^ m ≤ x)
    · rw [Nat.floor_lt hx_nn]
      rw [← lt_div_iff₀' h2m]
      exact_mod_cast (hR ▸ hx1 : x < (2 ^ (m - n) : ℝ) / (2 : ℝ) ^ m)
    · rw [div_le_iff₀' h2m]
      exact Nat.floor_le hx_nn
    · rw [lt_div_iff₀' h2m]
      push_cast
      exact Nat.lt_floor_add_one ((2 : ℝ) ^ m * x)
  · rintro ⟨k, ⟨hkL, hkR⟩, hxk0, hxk1⟩
    have hkL' : (2 ^ (m - n - 1) : ℝ) ≤ (k : ℝ) := by exact_mod_cast hkL
    have hkR' : ((k + 1 : ℕ) : ℝ) ≤ (2 ^ (m - n) : ℝ) := by exact_mod_cast hkR
    refine ⟨le_trans ?_ hxk0, lt_of_lt_of_le hxk1 ?_⟩
    · rw [← hL]
      gcongr
    · rw [← hR]
      gcongr

private lemma integral_subDyadic_id (m k : ℕ) :
    ∫ x in subDyadic m k, x = (2 * (k : ℝ) + 1) / (2 * (2 : ℝ) ^ (2 * m)) := by
  have h2m : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  have hle : (k : ℝ) / (2 : ℝ) ^ m ≤ ((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ m := by
    gcongr
    exact_mod_cast Nat.le_succ k
  have hid : (fun x : ℝ ↦ x) = fun x : ℝ ↦ x ^ 1 := by
    ext x
    simp
  rw [subDyadic, integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le hle, hid,
    integral_pow]
  norm_num
  have hpow : ((2 : ℝ) ^ m) ^ 2 = (2 : ℝ) ^ (2 * m) := by
    rw [← pow_mul, mul_comm]
  field_simp
  rw [hpow]
  ring

private lemma sum_range_two_mul_add_one (N : ℕ) :
    ∑ k ∈ Finset.range N, (k : ℝ) * (2 * (k : ℝ) + 1) =
      (N : ℝ) * ((N : ℝ) - 1) * (4 * (N : ℝ) + 1) / 6 := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

private lemma sum_Ico_two_mul_add_one (L : ℕ) :
    ∑ k ∈ Finset.Ico L (2 * L), (k : ℝ) * (2 * (k : ℝ) + 1) =
      (L : ℝ) * (28 * (L : ℝ) ^ 2 - 9 * (L : ℝ) - 1) / 6 := by
  rw [Finset.sum_Ico_eq_sub _ (by omega : L ≤ 2 * L),
    sum_range_two_mul_add_one, sum_range_two_mul_add_one]
  push_cast
  ring

private lemma integral_dyadicInterval_fract_pow_of_le {n m : ℕ} (hmn : m ≤ n) :
    ∫ x in dyadicInterval n, Int.fract ((2 : ℝ) ^ m * x) * x =
      (2 : ℝ) ^ m * ((7 / 24 : ℝ) * (8 : ℝ)⁻¹ ^ n) := by
  have hcongr : EqOn (fun x ↦ Int.fract ((2 : ℝ) ^ m * x) * x)
      (fun x ↦ (2 : ℝ) ^ m * x ^ 2) (dyadicInterval n) := by
    intro x hx
    rw [mem_dyadicInterval_iff] at hx
    have hnn : 0 ≤ (2 : ℝ) ^ m * x :=
      mul_nonneg (by positivity) (le_trans (by positivity) hx.1)
    have hlt1 : (2 : ℝ) ^ m * x < 1 := by
      have h2m : (2 : ℝ) ^ m * (2 : ℝ)⁻¹ ^ n ≤ 1 := by
        have hinv : (2 : ℝ)⁻¹ ^ n ≤ (2 : ℝ)⁻¹ ^ m :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) hmn
        have hmul := mul_le_mul_of_nonneg_left hinv (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ m)
        simpa [← mul_pow] using hmul
      have hmul := mul_lt_mul_of_pos_left hx.2 (by positivity : (0 : ℝ) < (2 : ℝ) ^ m)
      exact lt_of_lt_of_le hmul h2m
    dsimp only
    rw [Int.fract_eq_self.mpr ⟨hnn, hlt1⟩]
    ring
  rw [setIntegral_congr_fun (measurableSet_dyadicInterval n) hcongr,
    integral_const_mul, integral_dyadicInterval_sq]

private lemma integral_dyadicInterval_fract_pow_of_lt {n m : ℕ} (hnm : n < m) :
    ∫ x in dyadicInterval n, Int.fract ((2 : ℝ) ^ m * x) * x =
      (3 / 16 : ℝ) * (4 : ℝ)⁻¹ ^ n + (1 / 24 : ℝ) * (2 : ℝ)⁻¹ ^ m * (2 : ℝ)⁻¹ ^ n := by
  set L : ℕ := 2 ^ (m - n - 1)
  have h2L : 2 * L = 2 ^ (m - n) := by
    dsimp [L]
    rw [← pow_succ', show (m - n - 1) + 1 = m - n by omega]
  have hpart : dyadicInterval n = ⋃ k ∈ Finset.Ico L (2 * L), subDyadic m k := by
    rw [h2L]
    exact dyadicInterval_eq_biUnion_subDyadic hnm
  have hfloor : ∀ k (x : ℝ), x ∈ subDyadic m k → ⌊(2 : ℝ) ^ m * x⌋ = (k : ℤ) := by
    intro k x hx
    simp only [subDyadic, mem_Ico] at hx
    have h2m : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
    rw [Int.floor_eq_iff]
    refine ⟨(div_le_iff₀' h2m).mp hx.1, ?_⟩
    have hlt := (lt_div_iff₀' h2m).mp hx.2
    push_cast at hlt
    exact hlt
  have hint_sub : ∀ k ∈ Finset.Ico L (2 * L),
      IntegrableOn (fun x ↦ Int.fract ((2 : ℝ) ^ m * x) * x) (subDyadic m k) := by
    intro k _
    have hcont : IntegrableOn (fun x ↦ ((2 : ℝ) ^ m * x - (k : ℝ)) * x) (subDyadic m k) :=
      ((((continuous_const.mul continuous_id).sub continuous_const).mul
        continuous_id).continuousOn.integrableOn_Icc).mono_set Ico_subset_Icc_self
    refine hcont.congr_fun (fun x hx ↦ ?_) (measurableSet_subDyadic m k)
    simp only [Int.fract, hfloor k x hx, Int.cast_natCast]
  have hint_sq_sub : ∀ k : ℕ, IntegrableOn (fun x : ℝ ↦ x ^ 2) (subDyadic m k) := fun k ↦
    ((continuous_pow 2).continuousOn.integrableOn_Icc).mono_set Ico_subset_Icc_self
  have hint_id_sub : ∀ k : ℕ, IntegrableOn (fun x : ℝ ↦ x) (subDyadic m k) := fun k ↦
    (continuous_id.continuousOn.integrableOn_Icc).mono_set Ico_subset_Icc_self
  have heval_sub : ∀ k ∈ Finset.Ico L (2 * L),
      ∫ x in subDyadic m k, Int.fract ((2 : ℝ) ^ m * x) * x =
        (2 : ℝ) ^ m * (∫ x in subDyadic m k, x ^ 2) - (k : ℝ) * (∫ x in subDyadic m k, x) := by
    intro k _
    have hcongr : EqOn (fun x ↦ Int.fract ((2 : ℝ) ^ m * x) * x)
        (fun x ↦ (2 : ℝ) ^ m * x ^ 2 - (k : ℝ) * x) (subDyadic m k) := by
      intro x hx
      dsimp only
      simp only [Int.fract, hfloor k x hx, Int.cast_natCast]
      ring
    rw [setIntegral_congr_fun (measurableSet_subDyadic m k) hcongr,
      integral_sub ((hint_sq_sub k).const_mul ((2 : ℝ) ^ m)) ((hint_id_sub k).const_mul (k : ℝ)),
      integral_const_mul, integral_const_mul]
  rw [hpart, integral_biUnion_finset (Finset.Ico L (2 * L))
    (fun k _ ↦ measurableSet_subDyadic m k) (pairwise_disjoint_subDyadic m _) hint_sub]
  rw [Finset.sum_congr rfl heval_sub, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hsq_sum : ∑ k ∈ Finset.Ico L (2 * L), ∫ x in subDyadic m k, x ^ 2 =
      ∫ x in dyadicInterval n, x ^ 2 := by
    rw [hpart, integral_biUnion_finset (Finset.Ico L (2 * L))
      (fun k _ ↦ measurableSet_subDyadic m k) (pairwise_disjoint_subDyadic m _)
      (fun k _ ↦ hint_sq_sub k)]
  rw [hsq_sum, integral_dyadicInterval_sq]
  have hid_sum : ∑ k ∈ Finset.Ico L (2 * L), (k : ℝ) * (∫ x in subDyadic m k, x) =
      ((L : ℝ) * (28 * (L : ℝ) ^ 2 - 9 * (L : ℝ) - 1) / 6) / (2 * (2 : ℝ) ^ (2 * m)) := by
    have hterm : ∀ k ∈ Finset.Ico L (2 * L),
        (k : ℝ) * (∫ x in subDyadic m k, x) =
          (k : ℝ) * (2 * (k : ℝ) + 1) / (2 * (2 : ℝ) ^ (2 * m)) := by
      intro k _
      rw [integral_subDyadic_id]
      ring
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_div, sum_Ico_two_mul_add_one]
  rw [hid_sum]
  have h2m_ne : (2 : ℝ) ^ m ≠ 0 := pow_ne_zero _ (by norm_num)
  have h2n_ne : (2 : ℝ) ^ n ≠ 0 := pow_ne_zero _ (by norm_num)
  have hL_eq : (L : ℝ) = (2 : ℝ) ^ m / (2 * (2 : ℝ) ^ n) := by
    have hexp : (m - n - 1) + (n + 1) = m := by omega
    dsimp [L]
    rw [eq_div_iff (by positivity)]
    norm_cast
    rw [← pow_succ' 2 n, ← pow_add, hexp]
  have h2_2m : (2 : ℝ) ^ (2 * m) = ((2 : ℝ) ^ m) ^ 2 := by
    rw [← pow_mul, mul_comm]
  have h8inv : (8 : ℝ)⁻¹ ^ n = ((2 : ℝ) ^ n)⁻¹ ^ 3 := by
    rw [inv_pow, inv_pow, ← pow_mul, mul_comm, pow_mul]
    norm_num
  have h4inv : (4 : ℝ)⁻¹ ^ n = ((2 : ℝ) ^ n)⁻¹ ^ 2 := by
    rw [inv_pow, inv_pow, ← pow_mul, mul_comm, pow_mul]
    norm_num
  have h2inv_n : (2 : ℝ)⁻¹ ^ n = ((2 : ℝ) ^ n)⁻¹ := inv_pow 2 n
  have h2inv_m : (2 : ℝ)⁻¹ ^ m = ((2 : ℝ) ^ m)⁻¹ := inv_pow 2 m
  rw [hL_eq, h2_2m, h8inv, h4inv, h2inv_n, h2inv_m]
  field_simp
  ring

private lemma integrableOn_pelikanDensity_mul_bounded {p : ℝ} (hp0 : 1 / 2 < p) (hp1 : p ≤ 1)
    {g : ℝ → ℝ} (hg_meas : Measurable g) (hg_bd : ∀ x ∈ Ioo (0 : ℝ) 1, |g x| ≤ 1) :
    IntegrableOn (fun x ↦ pelikanDensity p x * g x) (Ioo (0 : ℝ) 1) :=
  integrableOn_pelikanDensity_mul hp0 hp1 hg_meas ⟨1, hg_bd⟩

private lemma sum_range_pelikanAmplitude_mul_pow {p q : ℝ}
    (hqr : 1 - (2 * (1 - p) / p) * q ≠ 0) (N : ℕ) :
    (1 - q) * ∑ n ∈ Finset.range N, pelikanAmplitude p n * q ^ n =
      (2 * p - 1) / p - pelikanAmplitude p N * q ^ N +
        ((2 * p - 1) / p) * ((2 * (1 - p) / p) * q) *
          ((1 - ((2 * (1 - p) / p) * q) ^ N) / (1 - (2 * (1 - p) / p) * q)) := by
  induction N with
  | zero =>
    simp
  | succ N ih =>
    rw [Finset.sum_range_succ, mul_add, ih, pelikanAmplitude_succ p N]
    set r : ℝ := 2 * (1 - p) / p
    set a₀ : ℝ := (2 * p - 1) / p
    have hgeom' : (1 - (r * q) ^ N) / (1 - r * q) + (r * q) ^ N =
        (1 - (r * q) ^ (N + 1)) / (1 - r * q) := by
      rw [pow_succ']
      field_simp
      ring
    have hstep : -pelikanAmplitude p N * q ^ N + (1 - q) * (pelikanAmplitude p N * q ^ N) =
        -(pelikanAmplitude p N + a₀ * r ^ (N + 1)) * q ^ (N + 1) + a₀ * (r * q) ^ (N + 1) := by
      rw [pow_succ' q N, mul_pow]
      ring
    calc
      a₀ - pelikanAmplitude p N * q ^ N + a₀ * (r * q) * ((1 - (r * q) ^ N) / (1 - r * q)) +
          (1 - q) * (pelikanAmplitude p N * q ^ N)
        = a₀ + (-pelikanAmplitude p N * q ^ N + (1 - q) * (pelikanAmplitude p N * q ^ N)) +
            a₀ * (r * q) * ((1 - (r * q) ^ N) / (1 - r * q)) := by ring
      _ = a₀ - (pelikanAmplitude p N + a₀ * r ^ (N + 1)) * q ^ (N + 1) +
            a₀ * (r * q) * ((1 - (r * q) ^ N) / (1 - r * q) + (r * q) ^ N) := by
          rw [hstep, pow_succ' (r * q) N]; ring
      _ = a₀ - (pelikanAmplitude p N + a₀ * r ^ (N + 1)) * q ^ (N + 1) +
            a₀ * (r * q) * ((1 - (r * q) ^ (N + 1)) / (1 - r * q)) := by
          rw [hgeom']

private lemma hasSum_pelikanAmplitude_mul_eighth_inv {p : ℝ} (hp0 : 1 / 2 < p) (hp1 : p ≤ 1) :
    HasSum (fun n : ℕ ↦ pelikanAmplitude p n * (8 : ℝ)⁻¹ ^ n)
      ((32 / 7 : ℝ) * (2 * p - 1) / (5 * p - 1)) := by
  have hp_pos : 0 < p := by linarith
  have hp_ne : p ≠ 0 := ne_of_gt hp_pos
  have h5p1 : 5 * p - 1 ≠ 0 := by linarith
  set r : ℝ := 2 * (1 - p) / p
  have hr_nn : 0 ≤ r := div_nonneg (by linarith) (le_of_lt hp_pos)
  have hr_lt2 : r < 2 := by
    rw [div_lt_iff₀ hp_pos]
    linarith
  have hrq_nn : 0 ≤ r * (8 : ℝ)⁻¹ := mul_nonneg hr_nn (by norm_num)
  have hrq_lt : r * (8 : ℝ)⁻¹ < 1 / 4 := by linarith
  have hqr_ne : 1 - r * (8 : ℝ)⁻¹ ≠ 0 := by linarith
  have hnonneg : ∀ n : ℕ, 0 ≤ pelikanAmplitude p n * (8 : ℝ)⁻¹ ^ n := fun n ↦
    mul_nonneg (pelikanAmplitude_nonneg (le_of_lt hp0) hp1 n) (by positivity)
  rw [hasSum_iff_tendsto_nat_of_nonneg hnonneg]
  have hpart : (fun N : ℕ ↦ ∑ n ∈ Finset.range N, pelikanAmplitude p n * (8 : ℝ)⁻¹ ^ n) =
      fun N : ℕ ↦ (8 / 7 : ℝ) * ((2 * p - 1) / p - pelikanAmplitude p N * (8 : ℝ)⁻¹ ^ N +
        ((2 * p - 1) / p) * (r * (8 : ℝ)⁻¹) *
          ((1 - (r * (8 : ℝ)⁻¹) ^ N) / (1 - r * (8 : ℝ)⁻¹))) := by
    ext N
    have hsum := sum_range_pelikanAmplitude_mul_pow (p := p) (q := (8 : ℝ)⁻¹) hqr_ne N
    have h78 : (1 : ℝ) - (8 : ℝ)⁻¹ = 7 / 8 := by norm_num
    rw [h78] at hsum
    linarith
  rw [hpart]
  have haN_bd : ∀ N : ℕ,
      0 ≤ pelikanAmplitude p N * (8 : ℝ)⁻¹ ^ N ∧
        pelikanAmplitude p N * (8 : ℝ)⁻¹ ^ N ≤
          ((2 * p - 1) / p) * (((N : ℝ) + 1) * (1 / 4 : ℝ) ^ N) := by
    intro N
    refine ⟨hnonneg N, ?_⟩
    rw [pelikanAmplitude_apply]
    have hsum_le : ∑ j ∈ Finset.range (N + 1), r ^ j ≤ ((N : ℝ) + 1) * (2 : ℝ) ^ N := by
      have hterm : ∀ j ∈ Finset.range (N + 1), r ^ j ≤ (2 : ℝ) ^ N := fun j hj ↦
        le_trans (pow_le_pow_left₀ hr_nn (le_of_lt hr_lt2) j)
          (pow_le_pow_right₀ (by norm_num) (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)))
      calc
        ∑ j ∈ Finset.range (N + 1), r ^ j ≤ ∑ _ ∈ Finset.range (N + 1), (2 : ℝ) ^ N :=
          Finset.sum_le_sum hterm
        _ = ((N : ℝ) + 1) * (2 : ℝ) ^ N := by
          simp [Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
    have ha_le : ((2 * p - 1) / p) * ∑ j ∈ Finset.range (N + 1), r ^ j ≤
        ((2 * p - 1) / p) * (((N : ℝ) + 1) * (2 : ℝ) ^ N) :=
      mul_le_mul_of_nonneg_left hsum_le (div_nonneg (by linarith) (le_of_lt hp_pos))
    have hmul := mul_le_mul_of_nonneg_right ha_le (by positivity : (0 : ℝ) ≤ (8 : ℝ)⁻¹ ^ N)
    have h28 : (2 : ℝ) ^ N * (8 : ℝ)⁻¹ ^ N = (1 / 4 : ℝ) ^ N := by
      rw [← mul_pow]
      norm_num
    calc
      ((2 * p - 1) / p * ∑ j ∈ Finset.range (N + 1), r ^ j) * (8 : ℝ)⁻¹ ^ N
        ≤ ((2 * p - 1) / p * (((N : ℝ) + 1) * (2 : ℝ) ^ N)) * (8 : ℝ)⁻¹ ^ N := hmul
      _ = ((2 * p - 1) / p) * (((N : ℝ) + 1) * ((2 : ℝ) ^ N * (8 : ℝ)⁻¹ ^ N)) := by ring
      _ = ((2 * p - 1) / p) * (((N : ℝ) + 1) * (1 / 4 : ℝ) ^ N) := by rw [h28]
  have h14_geom : Filter.Tendsto (fun N : ℕ ↦ (1 / 4 : ℝ) ^ N) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have h14_lin : Filter.Tendsto (fun N : ℕ ↦ (N : ℝ) * (1 / 4 : ℝ) ^ N) Filter.atTop (nhds 0) :=
    (hasSum_coe_mul_geometric_of_norm_lt_one (r := (1 / 4 : ℝ))
      (by norm_num)).summable.tendsto_atTop_zero
  have h14_comb : Filter.Tendsto
      (fun N : ℕ ↦ ((2 * p - 1) / p) * (((N : ℝ) + 1) * (1 / 4 : ℝ) ^ N))
      Filter.atTop (nhds 0) := by
    have hsum : Filter.Tendsto (fun N : ℕ ↦ ((N : ℝ) + 1) * (1 / 4 : ℝ) ^ N)
        Filter.atTop (nhds 0) := by
      simpa [add_mul, one_mul] using h14_lin.add h14_geom
    simpa using tendsto_const_nhds.mul hsum
  have haN_lim : Filter.Tendsto (fun N : ℕ ↦ pelikanAmplitude p N * (8 : ℝ)⁻¹ ^ N)
      Filter.atTop (nhds 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h14_comb
      (fun N ↦ (haN_bd N).1) (fun N ↦ (haN_bd N).2)
  have hrq_lim : Filter.Tendsto (fun N : ℕ ↦ (r * (8 : ℝ)⁻¹) ^ N) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hrq_nn (by linarith)
  have hlim : Filter.Tendsto (fun N : ℕ ↦
      (8 / 7 : ℝ) * ((2 * p - 1) / p - pelikanAmplitude p N * (8 : ℝ)⁻¹ ^ N +
        ((2 * p - 1) / p) * (r * (8 : ℝ)⁻¹) *
          ((1 - (r * (8 : ℝ)⁻¹) ^ N) / (1 - r * (8 : ℝ)⁻¹))))
      Filter.atTop (nhds ((8 / 7 : ℝ) * ((2 * p - 1) / p - 0 +
        ((2 * p - 1) / p) * (r * (8 : ℝ)⁻¹) * ((1 - 0) / (1 - r * (8 : ℝ)⁻¹))))) :=
    tendsto_const_nhds.mul ((tendsto_const_nhds.sub haN_lim).add
      (tendsto_const_nhds.mul ((tendsto_const_nhds.sub hrq_lim).div_const _)))
  have hden : 1 - r * (8 : ℝ)⁻¹ = (5 * p - 1) / (4 * p) := by
    dsimp [r]
    field_simp
    ring
  have hval : (8 / 7 : ℝ) * ((2 * p - 1) / p - 0 +
      ((2 * p - 1) / p) * (r * (8 : ℝ)⁻¹) * ((1 - 0) / (1 - r * (8 : ℝ)⁻¹))) =
      (32 / 7 : ℝ) * (2 * p - 1) / (5 * p - 1) := by
    rw [hden]
    dsimp [r]
    field (disch := linarith)
  rwa [hval] at hlim

/-- Exact second moment $\int_0^1 \rho_p(x_0) x_0^2\,dx_0 = \frac{4(2p - 1)}{3(5p - 1)}$ for
$1/2 < p \le 1$. -/
theorem integral_pelikanDensity_sq {p : ℝ} (hp0 : 1 / 2 < p) (hp1 : p ≤ 1) :
    ∫ x₀ in Ioo (0 : ℝ) 1, pelikanDensity p x₀ * (x₀ * x₀) =
      4 * (2 * p - 1) / (3 * (5 * p - 1)) := by
  have hint : IntegrableOn (fun x ↦ pelikanDensity p x * (x * x)) (Ioo (0 : ℝ) 1) := by
    refine integrableOn_pelikanDensity_mul_bounded hp0 hp1 (measurable_id.mul measurable_id) ?_
    intro x hx
    rw [mem_Ioo] at hx
    rw [abs_of_nonneg (mul_nonneg (le_of_lt hx.1) (le_of_lt hx.1))]
    nlinarith [hx.1, hx.2]
  rw [← iUnion_dyadicInterval] at hint ⊢
  rw [integral_iUnion measurableSet_dyadicInterval pairwise_disjoint_dyadicInterval hint]
  have hterm : ∀ n : ℕ, ∫ x in dyadicInterval n, pelikanDensity p x * (x * x) =
      (7 / 24 : ℝ) * (pelikanAmplitude p n * (8 : ℝ)⁻¹ ^ n) := by
    intro n
    have hcongr : EqOn (fun x ↦ pelikanDensity p x * (x * x))
        (fun x ↦ pelikanAmplitude p n * x ^ 2) (dyadicInterval n) := by
      intro x hx
      dsimp only
      rw [pelikanDensity_eq_of_mem hx, sq]
    rw [setIntegral_congr_fun (measurableSet_dyadicInterval n) hcongr,
      integral_const_mul, integral_dyadicInterval_sq]
    ring
  simp_rw [hterm]
  have hsum := (hasSum_pelikanAmplitude_mul_eighth_inv hp0 hp1).mul_left (7 / 24 : ℝ)
  rw [hsum.tsum_eq]
  have hp51 : 5 * p - 1 ≠ 0 := by linarith
  field_simp
  ring

/-- Closed-form integral $\int_0^1 \rho_p(x_0) \mathrm{fract}(2^m x_0) x_0\,dx_0$ valid across
$1/2 < p \le 1$ and all $m \in \mathbb{N}$ (including $m = 0$ and $p = 1$). -/
theorem integral_pelikanDensity_fract_pow_le_one {p : ℝ} (hp0 : 1 / 2 < p) (hp1 : p ≤ 1)
    (m : ℕ) :
    ∫ x₀ in Ioo (0 : ℝ) 1, pelikanDensity p x₀ * (Int.fract ((2 : ℝ) ^ m * x₀) * x₀) =
      (2 * p - 1) / (2 * (3 * p - 1)) + (1 / 12) * (2 : ℝ)⁻¹ ^ m -
        (1 - p) * (7 * p - 3) / (4 * (3 * p - 1) * (5 * p - 1)) *
          ((1 - p) / (2 * p)) ^ m := by
  have hint : IntegrableOn
      (fun x ↦ pelikanDensity p x * (Int.fract ((2 : ℝ) ^ m * x) * x)) (Ioo (0 : ℝ) 1) := by
    refine integrableOn_pelikanDensity_mul_bounded hp0 hp1
      ((measurable_fract.comp (measurable_const.mul measurable_id)).mul measurable_id) ?_
    intro x hx
    rw [mem_Ioo] at hx
    have hfr0 : 0 ≤ Int.fract ((2 : ℝ) ^ m * x) := Int.fract_nonneg _
    have hfr1 : Int.fract ((2 : ℝ) ^ m * x) ≤ 1 := le_of_lt (Int.fract_lt_one _)
    rw [abs_of_nonneg (mul_nonneg hfr0 (le_of_lt hx.1))]
    nlinarith [hfr0, hfr1, hx.1, hx.2]
  rw [← iUnion_dyadicInterval] at hint ⊢
  rw [integral_iUnion measurableSet_dyadicInterval pairwise_disjoint_dyadicInterval hint]
  set f : ℕ → ℝ := fun n ↦
    pelikanAmplitude p n * ∫ x in dyadicInterval n, Int.fract ((2 : ℝ) ^ m * x) * x
  set g : ℕ → ℝ := fun n ↦
    ((2 : ℝ) ^ m * (7 / 24 : ℝ)) * (pelikanAmplitude p n * (8 : ℝ)⁻¹ ^ n)
  have hterm : ∀ n : ℕ,
      ∫ x in dyadicInterval n, pelikanDensity p x * (Int.fract ((2 : ℝ) ^ m * x) * x) = f n := by
    intro n
    have hcongr : EqOn (fun x ↦ pelikanDensity p x * (Int.fract ((2 : ℝ) ^ m * x) * x))
        (fun x ↦ pelikanAmplitude p n * (Int.fract ((2 : ℝ) ^ m * x) * x))
        (dyadicInterval n) := by
      intro x hx
      dsimp only
      rw [pelikanDensity_eq_of_mem hx]
    rw [setIntegral_congr_fun (measurableSet_dyadicInterval n) hcongr, integral_const_mul]
  simp_rw [hterm]
  have hg_sum : HasSum g ((2 : ℝ) ^ m * (4 * (2 * p - 1) / (3 * (5 * p - 1)))) := by
    have h := (hasSum_pelikanAmplitude_mul_eighth_inv hp0 hp1).mul_left ((2 : ℝ) ^ m * (7 / 24 : ℝ))
    have hp51 : 5 * p - 1 ≠ 0 := by linarith
    have heq : (2 : ℝ) ^ m * (7 / 24 : ℝ) * ((32 / 7 : ℝ) * (2 * p - 1) / (5 * p - 1)) =
        (2 : ℝ) ^ m * (4 * (2 * p - 1) / (3 * (5 * p - 1))) := by
      field_simp
      ring
    rwa [heq] at h
  have hdiff_eq : ∀ n : ℕ, m ≤ n → f n - g n = 0 := by
    intro n hmn
    dsimp [f, g]
    rw [integral_dyadicInterval_fract_pow_of_le hmn]
    ring
  have hdiff_sum : HasSum (fun n ↦ f n - g n) (∑ n ∈ Finset.range m, (f n - g n)) :=
    hasSum_sum_of_ne_finset_zero fun n hn ↦
      hdiff_eq n (Nat.le_of_not_lt (Finset.mem_range.not.mp hn))
  have hf_sum : ∑' n : ℕ, f n =
      (2 : ℝ) ^ m * (4 * (2 * p - 1) / (3 * (5 * p - 1))) +
        ∑ n ∈ Finset.range m, (f n - g n) := by
    have hadd := hdiff_sum.add hg_sum
    have hfun : (fun n : ℕ ↦ (f n - g n) + g n) = f := by
      ext n
      ring
    rw [hfun] at hadd
    rw [hadd.tsum_eq]
    ring
  rw [hf_sum]
  have hlt_sum : ∑ n ∈ Finset.range m, (f n - g n) =
      (3 / 16 : ℝ) * (∑ n ∈ Finset.range m, pelikanAmplitude p n * (4 : ℝ)⁻¹ ^ n) +
        (1 / 24 : ℝ) * (2 : ℝ)⁻¹ ^ m *
          (∑ n ∈ Finset.range m, pelikanAmplitude p n * (2 : ℝ)⁻¹ ^ n) -
        ((2 : ℝ) ^ m * (7 / 24 : ℝ)) *
          (∑ n ∈ Finset.range m, pelikanAmplitude p n * (8 : ℝ)⁻¹ ^ n) := by
    have hterm_lt : ∀ n ∈ Finset.range m, f n - g n =
        (3 / 16 : ℝ) * (pelikanAmplitude p n * (4 : ℝ)⁻¹ ^ n) +
          (1 / 24 : ℝ) * (2 : ℝ)⁻¹ ^ m * (pelikanAmplitude p n * (2 : ℝ)⁻¹ ^ n) -
          ((2 : ℝ) ^ m * (7 / 24 : ℝ)) * (pelikanAmplitude p n * (8 : ℝ)⁻¹ ^ n) := by
      intro n hn
      dsimp [f, g]
      rw [integral_dyadicInterval_fract_pow_of_lt (Finset.mem_range.mp hn)]
      ring
    rw [Finset.sum_congr rfl hterm_lt, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
  rw [hlt_sum]
  have hp_pos : 0 < p := by linarith
  have hp_ne : p ≠ 0 := ne_of_gt hp_pos
  have h1p4_ne : 1 - (2 * (1 - p) / p) * (4 : ℝ)⁻¹ ≠ 0 := by
    intro h; field_simp at h; linarith
  have h1p2_ne : 1 - (2 * (1 - p) / p) * (2 : ℝ)⁻¹ ≠ 0 := by
    intro h; field_simp at h; linarith
  have h1p8_ne : 1 - (2 * (1 - p) / p) * (8 : ℝ)⁻¹ ≠ 0 := by
    intro h; field_simp at h; linarith
  have hS4 : ∑ n ∈ Finset.range m, pelikanAmplitude p n * (4 : ℝ)⁻¹ ^ n =
      (4 / 3 : ℝ) * ((2 * p - 1) / p - pelikanAmplitude p m * (4 : ℝ)⁻¹ ^ m +
        ((2 * p - 1) / p) * ((2 * (1 - p) / p) * (4 : ℝ)⁻¹) *
          ((1 - ((2 * (1 - p) / p) * (4 : ℝ)⁻¹) ^ m) /
            (1 - (2 * (1 - p) / p) * (4 : ℝ)⁻¹))) := by
    have h := sum_range_pelikanAmplitude_mul_pow (p := p) (q := (4 : ℝ)⁻¹) h1p4_ne m
    have h34 : (1 : ℝ) - (4 : ℝ)⁻¹ = 3 / 4 := by norm_num
    rw [h34] at h
    linarith
  have hS2 : ∑ n ∈ Finset.range m, pelikanAmplitude p n * (2 : ℝ)⁻¹ ^ n =
      (2 : ℝ) * ((2 * p - 1) / p - pelikanAmplitude p m * (2 : ℝ)⁻¹ ^ m +
        ((2 * p - 1) / p) * ((2 * (1 - p) / p) * (2 : ℝ)⁻¹) *
          ((1 - ((2 * (1 - p) / p) * (2 : ℝ)⁻¹) ^ m) /
            (1 - (2 * (1 - p) / p) * (2 : ℝ)⁻¹))) := by
    have h := sum_range_pelikanAmplitude_mul_pow (p := p) (q := (2 : ℝ)⁻¹) h1p2_ne m
    have h12 : (1 : ℝ) - (2 : ℝ)⁻¹ = 1 / 2 := by norm_num
    rw [h12] at h
    linarith
  have hS8 : ∑ n ∈ Finset.range m, pelikanAmplitude p n * (8 : ℝ)⁻¹ ^ n =
      (8 / 7 : ℝ) * ((2 * p - 1) / p - pelikanAmplitude p m * (8 : ℝ)⁻¹ ^ m +
        ((2 * p - 1) / p) * ((2 * (1 - p) / p) * (8 : ℝ)⁻¹) *
          ((1 - ((2 * (1 - p) / p) * (8 : ℝ)⁻¹) ^ m) /
            (1 - (2 * (1 - p) / p) * (8 : ℝ)⁻¹))) := by
    have h := sum_range_pelikanAmplitude_mul_pow (p := p) (q := (8 : ℝ)⁻¹) h1p8_ne m
    have h78 : (1 : ℝ) - (8 : ℝ)⁻¹ = 7 / 8 := by norm_num
    rw [h78] at h
    linarith
  rw [hS4, hS2, hS8]
  set X : ℝ := (2 : ℝ) ^ m
  set Y : ℝ := ((1 - p) / p) ^ m
  have hX_ne : X ≠ 0 := pow_ne_zero _ (by norm_num)
  have h2inv : (2 : ℝ)⁻¹ ^ m = X⁻¹ := inv_pow 2 m
  have h4inv : (4 : ℝ)⁻¹ ^ m = X⁻¹ ^ 2 := by
    rw [inv_pow, inv_pow, ← pow_mul, mul_comm, pow_mul]
    norm_num
  have h8inv : (8 : ℝ)⁻¹ ^ m = X⁻¹ ^ 3 := by
    rw [inv_pow, inv_pow, ← pow_mul, mul_comm, pow_mul]
    norm_num
  have hpow4 : ((2 * (1 - p) / p) * (4 : ℝ)⁻¹) ^ m = Y * X⁻¹ := by
    rw [show 2 * (1 - p) / p * (4 : ℝ)⁻¹ = ((1 - p) / p) * (2 : ℝ)⁻¹ by ring, mul_pow, h2inv]
  have hpow2 : ((2 * (1 - p) / p) * (2 : ℝ)⁻¹) ^ m = Y := by
    rw [show 2 * (1 - p) / p * (2 : ℝ)⁻¹ = (1 - p) / p by ring]
  have hpow8 : ((2 * (1 - p) / p) * (8 : ℝ)⁻¹) ^ m = Y * X⁻¹ ^ 2 := by
    rw [show 2 * (1 - p) / p * (8 : ℝ)⁻¹ = ((1 - p) / p) * (4 : ℝ)⁻¹ by ring, mul_pow, h4inv]
  have hpow_rhs : ((1 - p) / (2 * p)) ^ m = Y * X⁻¹ := by
    rw [show (1 - p) / (2 * p) = ((1 - p) / p) * (2 : ℝ)⁻¹ by ring, mul_pow, h2inv]
  have hd4 : 1 - (2 * (1 - p) / p) * (4 : ℝ)⁻¹ = (3 * p - 1) / (2 * p) := by
    field_simp; ring
  have hd2 : 1 - (2 * (1 - p) / p) * (2 : ℝ)⁻¹ = (2 * p - 1) / p := by
    field_simp; ring
  have hd8 : 1 - (2 * (1 - p) / p) * (8 : ℝ)⁻¹ = (5 * p - 1) / (4 * p) := by
    field_simp; ring
  rw [hpow4, hpow2, hpow8, hpow_rhs, h2inv, h4inv, h8inv, hd4, hd2, hd8]
  generalize pelikanAmplitude p m = am
  field (disch := first | exact hX_ne | linarith)

/-! ### Closed-form semi-Markovian autocorrelations for `k = 2` and `k = 3` (`Appendix E`) -/

/-- Closed-form semi-Markovian approximation to $\langle x_2 x_0 \rangle$ for $1/2 < p \le 1$
(`\label{x2x0-semiM}`, `rds_arxiv.tex:934-938`). -/
theorem approxACF_two {p : ℝ} (hp0 : 1 / 2 < p) (hp1 : p ≤ 1) :
    approxACF p 2 =
      (2 * p - 1) * ((3 * p + 1) ^ 2 / (3 * (5 * p - 1)) - (14 * p + 3) / 16) := by
  rw [approxACF_apply, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  have h0 : ∫ x₀ in Ioo (0 : ℝ) 1, pelikanDensity p x₀ * (commOrbit 0 2 x₀ * x₀) =
      (1 / 4 : ℝ) * (4 * (2 * p - 1) / (3 * (5 * p - 1))) := by
    have hfun : (fun x₀ ↦ pelikanDensity p x₀ * (commOrbit 0 2 x₀ * x₀)) =
        fun x₀ ↦ (1 / 4 : ℝ) * (pelikanDensity p x₀ * (x₀ * x₀)) := by
      ext x₀
      rw [commOrbit_two_zero]
      ring
    rw [hfun, integral_const_mul, integral_pelikanDensity_sq hp0 hp1]
  have h1 : ∫ x₀ in Ioo (0 : ℝ) 1, pelikanDensity p x₀ * (commOrbit 1 2 x₀ * x₀) =
      4 * (2 * p - 1) / (3 * (5 * p - 1)) := by
    simp_rw [commOrbit_two_one]
    exact integral_pelikanDensity_sq hp0 hp1
  have h2 : ∫ x₀ in Ioo (0 : ℝ) 1, pelikanDensity p x₀ * (commOrbit 2 2 x₀ * x₀) =
      (2 * p - 1) / (2 * (3 * p - 1)) + (1 / 12) * (2 : ℝ)⁻¹ ^ 2 -
        (1 - p) * (7 * p - 3) / (4 * (3 * p - 1) * (5 * p - 1)) *
          ((1 - p) / (2 * p)) ^ 2 := by
    have hfun : (fun x₀ ↦ pelikanDensity p x₀ * (commOrbit 2 2 x₀ * x₀)) =
        fun x₀ ↦ pelikanDensity p x₀ * (Int.fract ((2 : ℝ) ^ 2 * x₀) * x₀) := by
      ext x₀
      rw [commOrbit_two_two, show (2 : ℝ) ^ 2 = 4 by norm_num]
    rw [hfun]
    exact integral_pelikanDensity_fract_pow_le_one hp0 hp1 2
  rw [h0, h1, h2]
  simp only [Nat.choose_zero_right, Nat.choose_self, show Nat.choose 2 1 = 2 from rfl,
    Nat.cast_one, Nat.cast_ofNat, pow_zero, pow_one, one_mul, mul_one,
    show (2 : ℝ)⁻¹ ^ 2 = 1 / 4 by norm_num, div_pow, mul_pow]
  field (disch := linarith)

/-- Deterministic doubling-map specialization $\langle x_2 x_0 \rangle = 13 / 48$ at $p = 1$
(whose centered covariance is $13 / 48 - 1 / 4 = 1 / 48 = \frac{1}{12} \cdot 2^{-2}$). -/
theorem approxACF_two_at_one : approxACF 1 2 = 13 / 48 := by
  rw [approxACF_two (by norm_num) le_rfl]
  norm_num

/-- Closed-form semi-Markovian approximation to $\langle x_3 x_0 \rangle$ for $1/2 < p \le 1$
(`\label{x3x0-semiM}`, `rds_arxiv.tex:942`, `1342-1370`). -/
theorem approxACF_three {p : ℝ} (hp0 : 1 / 2 < p) (hp1 : p ≤ 1) :
    approxACF p 3 =
      (2 * p - 1) * ((3 * p + 1) ^ 3 / (6 * (5 * p - 1)) - (27 * p ^ 2 + 47 * p + 3) / 32) := by
  rw [approxACF_apply, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_one]
  have h0 : ∫ x₀ in Ioo (0 : ℝ) 1, pelikanDensity p x₀ * (commOrbit 0 3 x₀ * x₀) =
      (1 / 8 : ℝ) * (4 * (2 * p - 1) / (3 * (5 * p - 1))) := by
    have hfun : (fun x₀ ↦ pelikanDensity p x₀ * (commOrbit 0 3 x₀ * x₀)) =
        fun x₀ ↦ (1 / 8 : ℝ) * (pelikanDensity p x₀ * (x₀ * x₀)) := by
      ext x₀
      rw [commOrbit_three_zero]
      ring
    rw [hfun, integral_const_mul, integral_pelikanDensity_sq hp0 hp1]
  have h1 : ∫ x₀ in Ioo (0 : ℝ) 1, pelikanDensity p x₀ * (commOrbit 1 3 x₀ * x₀) =
      (1 / 2 : ℝ) * (4 * (2 * p - 1) / (3 * (5 * p - 1))) := by
    have hfun : (fun x₀ ↦ pelikanDensity p x₀ * (commOrbit 1 3 x₀ * x₀)) =
        fun x₀ ↦ (1 / 2 : ℝ) * (pelikanDensity p x₀ * (x₀ * x₀)) := by
      ext x₀
      rw [commOrbit_three_one]
      ring
    rw [hfun, integral_const_mul, integral_pelikanDensity_sq hp0 hp1]
  have h2 : ∫ x₀ in Ioo (0 : ℝ) 1, pelikanDensity p x₀ * (commOrbit 2 3 x₀ * x₀) =
      (2 * p - 1) / (2 * (3 * p - 1)) + (1 / 12) * (2 : ℝ)⁻¹ ^ 1 -
        (1 - p) * (7 * p - 3) / (4 * (3 * p - 1) * (5 * p - 1)) *
          ((1 - p) / (2 * p)) ^ 1 := by
    have hfun : (fun x₀ ↦ pelikanDensity p x₀ * (commOrbit 2 3 x₀ * x₀)) =
        fun x₀ ↦ pelikanDensity p x₀ * (Int.fract ((2 : ℝ) ^ 1 * x₀) * x₀) := by
      ext x₀
      rw [commOrbit_three_two, pow_one]
    rw [hfun]
    exact integral_pelikanDensity_fract_pow_le_one hp0 hp1 1
  have h3 : ∫ x₀ in Ioo (0 : ℝ) 1, pelikanDensity p x₀ * (commOrbit 3 3 x₀ * x₀) =
      (2 * p - 1) / (2 * (3 * p - 1)) + (1 / 12) * (2 : ℝ)⁻¹ ^ 3 -
        (1 - p) * (7 * p - 3) / (4 * (3 * p - 1) * (5 * p - 1)) *
          ((1 - p) / (2 * p)) ^ 3 := by
    have hfun : (fun x₀ ↦ pelikanDensity p x₀ * (commOrbit 3 3 x₀ * x₀)) =
        fun x₀ ↦ pelikanDensity p x₀ * (Int.fract ((2 : ℝ) ^ 3 * x₀) * x₀) := by
      ext x₀
      rw [commOrbit_three_three, show (2 : ℝ) ^ 3 = 8 by norm_num]
    rw [hfun]
    exact integral_pelikanDensity_fract_pow_le_one hp0 hp1 3
  rw [h0, h1, h2, h3]
  simp only [Nat.choose_zero_right, Nat.choose_self, show Nat.choose 3 1 = 3 from rfl,
    show Nat.choose 3 2 = 3 from rfl, Nat.cast_one, Nat.cast_ofNat, pow_zero, pow_one,
    one_mul, mul_one, show (2 : ℝ)⁻¹ ^ 3 = 1 / 8 by norm_num, div_pow, mul_pow]
  field (disch := linarith)

/-- Deterministic doubling-map specialization $\langle x_3 x_0 \rangle = 25 / 96$ at $p = 1$
(whose centered covariance is $25 / 96 - 1 / 4 = 1 / 96 = \frac{1}{12} \cdot 2^{-3}$). -/
theorem approxACF_three_at_one : approxACF 1 3 = 25 / 96 := by
  rw [approxACF_three (by norm_num) le_rfl]
  norm_num

/-! ### Truncated binomial tails via Gauss hypergeometric functions and general-`k` theorem -/

/-- Index cutoff $K = k / 2 - 1$ for even $k$ and $K = (k - 1) / 2$ for odd $k$
(`rds_arxiv.tex:971-972`). -/
def halfSub (k : ℕ) : ℕ :=
  if Even k then k / 2 - 1 else (k - 1) / 2

lemma halfSub_def : halfSub = fun k ↦ if Even k then k / 2 - 1 else (k - 1) / 2 := by
  unfold halfSub; rfl

@[simp]
lemma halfSub_apply (k : ℕ) : halfSub k = if Even k then k / 2 - 1 else (k - 1) / 2 := by
  unfold halfSub; rfl

lemma halfSub_even {k : ℕ} (hk : Even k) : halfSub k = k / 2 - 1 := by
  rw [halfSub_apply, ite_eq_left_iff.mpr (fun h ↦ absurd hk h)]

lemma halfSub_odd {k : ℕ} (hk : ¬ Even k) : halfSub k = (k - 1) / 2 := by
  rw [halfSub_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h hk)]

private lemma halfSub_add_one_le {k : ℕ} (hk : 1 ≤ k) : halfSub k + 1 ≤ k := by
  by_cases he : Even k
  · obtain ⟨s, rfl⟩ := he
    rw [halfSub_even ⟨s, rfl⟩]
    omega
  · rw [halfSub_odd he]
    omega

private lemma lt_two_mul_iff_ge_sub_halfSub {k j : ℕ} (hk : 1 ≤ k) :
    k < 2 * j ↔ k - halfSub k ≤ j := by
  by_cases he : Even k
  · obtain ⟨s, rfl⟩ := he
    rw [halfSub_even ⟨s, rfl⟩]
    omega
  · obtain ⟨s, rfl⟩ := Nat.not_even_iff_odd.mp he
    rw [halfSub_odd (Nat.not_even_iff_odd.mpr ⟨s, rfl⟩)]
    omega

/-- Gauss hypergeometric closed form
$B^k (A/B)^{K+1} \binom{k}{K+1} {}_2F_1(1, -k + K + 1; K + 2; -A/B)$
for the upper binomial tail $\sum_{j=K+1}^k \binom{k}{j} A^j B^{k-j}$. -/
def tailBinomHypergeom (k : ℕ) (A B : ℝ) : ℝ :=
  B ^ k * (A / B) ^ (halfSub k + 1) * (Nat.choose k (halfSub k + 1) : ℝ) *
    ordinaryHypergeometric (1 : ℝ) (-((k - halfSub k - 1 : ℕ) : ℝ))
      ((halfSub k + 2 : ℕ) : ℝ) (-(A / B))

lemma tailBinomHypergeom_def (k : ℕ) (A B : ℝ) :
    tailBinomHypergeom k A B =
      B ^ k * (A / B) ^ (halfSub k + 1) * (Nat.choose k (halfSub k + 1) : ℝ) *
        ordinaryHypergeometric (1 : ℝ) (-((k - halfSub k - 1 : ℕ) : ℝ))
          ((halfSub k + 2 : ℕ) : ℝ) (-(A / B)) := by
  unfold tailBinomHypergeom; rfl

@[simp]
lemma tailBinomHypergeom_apply (k : ℕ) (A B : ℝ) :
    tailBinomHypergeom k A B =
      B ^ k * (A / B) ^ (halfSub k + 1) * (Nat.choose k (halfSub k + 1) : ℝ) *
        ordinaryHypergeometric (1 : ℝ) (-((k - halfSub k - 1 : ℕ) : ℝ))
          ((halfSub k + 2 : ℕ) : ℝ) (-(A / B)) := by
  unfold tailBinomHypergeom; rfl

private lemma choose_mul_descFactorial_eq_choose_mul_ascFactorial {K m n k : ℕ}
    (hk : K + 1 + m = k) (hn : n ≤ m) :
    k.choose (K + 1) * m.descFactorial n =
      k.choose (K + 1 + n) * (K + 2).ascFactorial n := by
  have hpos : 0 < Nat.factorial (K + 1) * Nat.factorial (m - n) :=
    Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)
  refine Nat.mul_right_cancel hpos ?_
  have h1 : k.choose (K + 1) * m.descFactorial n *
      (Nat.factorial (K + 1) * Nat.factorial (m - n)) = Nat.factorial k := by
    calc
      k.choose (K + 1) * m.descFactorial n * (Nat.factorial (K + 1) * Nat.factorial (m - n))
        = (k.choose (K + 1) * Nat.factorial (K + 1)) *
            (Nat.factorial (m - n) * m.descFactorial n) := by ring
      _ = (k.choose (K + 1) * Nat.factorial (K + 1)) * Nat.factorial m := by
          rw [Nat.factorial_mul_descFactorial hn]
      _ = k.choose (K + 1) * Nat.factorial (K + 1) * Nat.factorial (k - (K + 1)) := by
          rw [show k - (K + 1) = m by omega]
      _ = Nat.factorial k := Nat.choose_mul_factorial_mul_factorial (by omega)
  have h2 : k.choose (K + 1 + n) * (K + 2).ascFactorial n *
      (Nat.factorial (K + 1) * Nat.factorial (m - n)) = Nat.factorial k := by
    calc
      k.choose (K + 1 + n) * (K + 2).ascFactorial n *
          (Nat.factorial (K + 1) * Nat.factorial (m - n))
        = k.choose (K + 1 + n) * (Nat.factorial (K + 1) * (K + 1 + 1).ascFactorial n) *
            Nat.factorial (m - n) := by ring
      _ = k.choose (K + 1 + n) * Nat.factorial (K + 1 + n) * Nat.factorial (m - n) := by
          rw [Nat.factorial_mul_ascFactorial (K + 1) n]
      _ = k.choose (K + 1 + n) * Nat.factorial (K + 1 + n) *
            Nat.factorial (k - (K + 1 + n)) := by
          rw [show k - (K + 1 + n) = m - n by omega]
      _ = Nat.factorial k := Nat.choose_mul_factorial_mul_factorial (by omega)
  rw [h1, h2]

/-- Exact Gauss hypergeometric evaluation of the upper binomial tail sum
$\sum_{j = K + 1}^k \binom{k}{j} A^j B^{k - j}$. -/
theorem sum_tailBinom_eq_tailBinomHypergeom {k : ℕ} (hk : 1 ≤ k) (A : ℝ) {B : ℝ} (hB : B ≠ 0) :
    ∑ j ∈ Finset.Ico (halfSub k + 1) (k + 1), (Nat.choose k j : ℝ) * A ^ j * B ^ (k - j) =
      tailBinomHypergeom k A B := by
  set K : ℕ := halfSub k
  have hKle : K + 1 ≤ k := halfSub_add_one_le hk
  set m : ℕ := k - (K + 1)
  have hm_eq : k - halfSub k - 1 = m := by omega
  have hKm : K + 1 + m = k := by omega
  have hlen : k + 1 - (K + 1) = m + 1 := by omega
  rw [tailBinomHypergeom_apply, hm_eq, ordinaryHypergeometric_eq_tsum]
  dsimp only
  have htrunc :
      (∑' n : ℕ, (((Nat.factorial n : ℝ)⁻¹) * (ascPochhammer ℝ n).eval 1 *
          (ascPochhammer ℝ n).eval (-((m : ℕ) : ℝ)) *
          ((ascPochhammer ℝ n).eval ((K + 2 : ℕ) : ℝ))⁻¹) • (-(A / B)) ^ n) =
        ∑ n ∈ Finset.range (m + 1), (((Nat.factorial n : ℝ)⁻¹) * (ascPochhammer ℝ n).eval 1 *
          (ascPochhammer ℝ n).eval (-((m : ℕ) : ℝ)) *
          ((ascPochhammer ℝ n).eval ((K + 2 : ℕ) : ℝ))⁻¹) * (-(A / B)) ^ n := by
    rw [tsum_eq_sum (s := Finset.range (m + 1))]
    · refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [smul_eq_mul]
    · intro n hn
      have hmn : m < n := Nat.le_of_not_lt (Finset.mem_range.not.mp hn)
      have hzero : (ascPochhammer ℝ n).eval (-((m : ℕ) : ℝ)) = 0 :=
        ascPochhammer_eval_neg_natCast_of_lt hmn
      simp [hzero]
  rw [htrunc, Finset.mul_sum, Finset.sum_Ico_eq_sum_range, hlen]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  have hn_le : n ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
  have h1 : (ascPochhammer ℝ n).eval (1 : ℝ) = (Nat.factorial n : ℝ) :=
    ascPochhammer_eval_one ℝ n
  have h2 : (ascPochhammer ℝ n).eval (-((m : ℕ) : ℝ)) =
      (-1 : ℝ) ^ n * (m.descFactorial n : ℝ) := by
    rw [ascPochhammer_eval_neg_eq_descPochhammer, descPochhammer_eval_eq_descFactorial]
  have h3 : (ascPochhammer ℝ n).eval ((K + 2 : ℕ) : ℝ) = ((K + 2).ascFactorial n : ℝ) :=
    ascPochhammer_nat_eq_natCast_ascFactorial ℝ (K + 2) n
  have hfact_ne : (Nat.factorial n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hasc_ne : ((K + 2).ascFactorial n : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.ascFactorial_pos (K + 1) n))
  have hchoose : (k.choose (K + 1) : ℝ) * (m.descFactorial n : ℝ) *
      ((K + 2).ascFactorial n : ℝ)⁻¹ = (k.choose (K + 1 + n) : ℝ) := by
    rw [← div_eq_mul_inv, div_eq_iff hasc_ne]
    exact_mod_cast choose_mul_descFactorial_eq_choose_mul_ascFactorial hKm hn_le
  have hpow :
      B ^ k * (A / B) ^ (K + 1) * (A / B) ^ n = A ^ (K + 1 + n) * B ^ (k - (K + 1 + n)) := by
    have hk_split : k = (K + 1 + n) + (k - (K + 1 + n)) := by omega
    have hBk : B ^ k = B ^ (K + 1 + n) * B ^ (k - (K + 1 + n)) := by
      rw [← pow_add, ← hk_split]
    have hAB : (A / B) ^ (K + 1) * (A / B) ^ n = A ^ (K + 1 + n) / B ^ (K + 1 + n) := by
      rw [← pow_add, div_pow]
    have hBpow : B ^ (K + 1 + n) ≠ 0 := pow_ne_zero _ hB
    rw [mul_assoc (B ^ k), hBk, hAB]
    field_simp
  have hneg : (-1 : ℝ) ^ n * (-(A / B)) ^ n = (A / B) ^ n := by
    rw [← mul_pow]
    simp
  rw [h1, h2, h3]
  calc
    (k.choose (K + 1 + n) : ℝ) * A ^ (K + 1 + n) * B ^ (k - (K + 1 + n))
      = (k.choose (K + 1 + n) : ℝ) * (B ^ k * (A / B) ^ (K + 1) * (A / B) ^ n) := by
          rw [hpow, mul_assoc]
    _ = B ^ k * (A / B) ^ (K + 1) *
          ((k.choose (K + 1) : ℝ) * (m.descFactorial n : ℝ) * ((K + 2).ascFactorial n : ℝ)⁻¹) *
          ((-1 : ℝ) ^ n * (-(A / B)) ^ n) := by
        rw [hchoose, hneg]; ring
    _ = B ^ k * (A / B) ^ (K + 1) * (k.choose (K + 1) : ℝ) *
          ((Nat.factorial n : ℝ)⁻¹ * (Nat.factorial n : ℝ) *
            ((-1 : ℝ) ^ n * (m.descFactorial n : ℝ)) *
            ((K + 2).ascFactorial n : ℝ)⁻¹ * (-(A / B)) ^ n) := by
        rw [inv_mul_cancel₀ hfact_ne, one_mul]; ring

private lemma sum_range_halfSub_eq_sub_tailBinomHypergeom {k : ℕ} (hk : 1 ≤ k) (A : ℝ) {B : ℝ}
    (hB : B ≠ 0) :
    ∑ i ∈ Finset.range (halfSub k + 1), (Nat.choose k i : ℝ) * A ^ i * B ^ (k - i) =
      (A + B) ^ k - tailBinomHypergeom k A B := by
  have hbin : (A + B) ^ k =
      ∑ i ∈ Finset.range (k + 1), (Nat.choose k i : ℝ) * A ^ i * B ^ (k - i) := by
    rw [add_pow]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  have hsplit := Finset.sum_range_add_sum_Ico
    (fun i ↦ (Nat.choose k i : ℝ) * A ^ i * B ^ (k - i))
    (Nat.le_succ_of_le (halfSub_add_one_le hk))
  rw [← hbin, sum_tailBinom_eq_tailBinomHypergeom hk A hB] at hsplit
  linarith

/-- General-$k$ Gauss hypergeometric closed form for `approxACF p k` across $1/2 < p < 1$ and
$1 \le k$, expressed via `tailBinomHypergeom`. -/
theorem approxACF_eq_hypergeom {p : ℝ} (hp0 : 1 / 2 < p) (hp1 : p < 1) {k : ℕ} (hk : 1 ≤ k) :
    approxACF p k =
      4 * (2 * p - 1) / (3 * (5 * p - 1)) * tailBinomHypergeom k ((1 - p) / 2) (2 * p) +
        (2 * p - 1) / (2 * (3 * p - 1)) * (1 - tailBinomHypergeom k (1 - p) p) +
        (1 / 12) * (((4 - 3 * p) / 2) ^ k - tailBinomHypergeom k (2 * (1 - p)) (p / 2)) -
        (1 - p) * (7 * p - 3) / (4 * (3 * p - 1) * (5 * p - 1)) *
          (((3 * p + 1) / 2) ^ k - tailBinomHypergeom k (2 * p) ((1 - p) / 2)) := by
  set K : ℕ := halfSub k
  have hKle : K + 1 ≤ k := halfSub_add_one_le hk
  have hsplit_idx : k - K ≤ k + 1 := by omega
  rw [approxACF_apply, ← Finset.sum_range_add_sum_Ico _ hsplit_idx]
  set C0 : ℝ := 4 * (2 * p - 1) / (3 * (5 * p - 1))
  set C1 : ℝ := (2 * p - 1) / (2 * (3 * p - 1))
  set C2 : ℝ := 1 / 12
  set C3 : ℝ := (1 - p) * (7 * p - 3) / (4 * (3 * p - 1) * (5 * p - 1))
  have hp_pos : 0 < p := by linarith
  have h2p_ne : 2 * p ≠ 0 := by linarith
  have hp_ne : p ≠ 0 := ne_of_gt hp_pos
  have hp2_ne : p / 2 ≠ 0 := by linarith
  have h1p2_ne : (1 - p) / 2 ≠ 0 := by linarith
  have hpart1 :
      (∑ j ∈ Finset.range (k - K),
        (k.choose j : ℝ) * p ^ j * (1 - p) ^ (k - j) *
          ∫ x₀ in Ioo (0 : ℝ) 1, pelikanDensity p x₀ * (commOrbit j k x₀ * x₀)) =
        C0 * tailBinomHypergeom k ((1 - p) / 2) (2 * p) := by
    have hterm : ∀ j ∈ Finset.range (k - K),
        (k.choose j : ℝ) * p ^ j * (1 - p) ^ (k - j) *
          ∫ x₀ in Ioo (0 : ℝ) 1, pelikanDensity p x₀ * (commOrbit j k x₀ * x₀) =
          C0 * ((k.choose (k - j) : ℝ) * ((1 - p) / 2) ^ (k - j) * (2 * p) ^ (k - (k - j))) := by
      intro j hj
      have hj_lt : j < k - K := Finset.mem_range.mp hj
      have hnot : ¬ k < 2 * j := by
        rw [lt_two_mul_iff_ge_sub_halfSub hk]
        omega
      have hjk : j ≤ k := by omega
      have hfun : (fun x₀ ↦ pelikanDensity p x₀ * (commOrbit j k x₀ * x₀)) =
          fun x₀ ↦ ((2 : ℝ) ^ (k - 2 * j))⁻¹ * (pelikanDensity p x₀ * (x₀ * x₀)) := by
        ext x₀
        rw [commOrbit_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hnot]
        ring
      rw [hfun, integral_const_mul, integral_pelikanDensity_sq hp0 (le_of_lt hp1),
        Nat.sub_sub_self hjk, ← Nat.choose_symm hjk]
      have hpow : p ^ j * (1 - p) ^ (k - j) * ((2 : ℝ) ^ (k - 2 * j))⁻¹ =
          ((1 - p) / 2) ^ (k - j) * (2 * p) ^ j := by
        have hk_split : k - j = j + (k - 2 * j) := by omega
        have h2pow : (2 : ℝ) ^ (k - j) = (2 : ℝ) ^ j * (2 : ℝ) ^ (k - 2 * j) := by
          rw [← pow_add, ← hk_split]
        have h2j_ne : (2 : ℝ) ^ j ≠ 0 := pow_ne_zero _ (by norm_num)
        have h2k_ne : (2 : ℝ) ^ (k - 2 * j) ≠ 0 := pow_ne_zero _ (by norm_num)
        rw [div_pow, mul_pow, h2pow]
        field_simp
      calc
        (k.choose (k - j) : ℝ) * p ^ j * (1 - p) ^ (k - j) *
            (((2 : ℝ) ^ (k - 2 * j))⁻¹ * C0)
          = C0 * ((k.choose (k - j) : ℝ) *
              (p ^ j * (1 - p) ^ (k - j) * ((2 : ℝ) ^ (k - 2 * j))⁻¹)) := by ring
        _ = C0 * ((k.choose (k - j) : ℝ) * (((1 - p) / 2) ^ (k - j) * (2 * p) ^ j)) := by
            rw [hpow]
        _ = C0 * ((k.choose (k - j) : ℝ) * ((1 - p) / 2) ^ (k - j) * (2 * p) ^ j) := by ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, ← Nat.Ico_zero_eq_range,
      Finset.sum_Ico_reflect (fun i ↦ (k.choose i : ℝ) * ((1 - p) / 2) ^ i * (2 * p) ^ (k - i))
        0 (by omega)]
    have hlo : k + 1 - (k - K) = K + 1 := by omega
    have hhi : k + 1 - 0 = k + 1 := by omega
    rw [hlo, hhi]
    have htail := sum_tailBinom_eq_tailBinomHypergeom hk ((1 - p) / 2) h2p_ne
    dsimp [K] at htail ⊢
    rw [htail]
  have hpart2 :
      (∑ j ∈ Finset.Ico (k - K) (k + 1),
        (k.choose j : ℝ) * p ^ j * (1 - p) ^ (k - j) *
          ∫ x₀ in Ioo (0 : ℝ) 1, pelikanDensity p x₀ * (commOrbit j k x₀ * x₀)) =
        C1 * (1 - tailBinomHypergeom k (1 - p) p) +
          C2 * (((4 - 3 * p) / 2) ^ k - tailBinomHypergeom k (2 * (1 - p)) (p / 2)) -
          C3 * (((3 * p + 1) / 2) ^ k - tailBinomHypergeom k (2 * p) ((1 - p) / 2)) := by
    have hterm : ∀ j ∈ Finset.Ico (k - K) (k + 1),
        (k.choose j : ℝ) * p ^ j * (1 - p) ^ (k - j) *
          ∫ x₀ in Ioo (0 : ℝ) 1, pelikanDensity p x₀ * (commOrbit j k x₀ * x₀) =
          C1 * ((k.choose (k - j) : ℝ) * (1 - p) ^ (k - j) * p ^ j) +
            C2 * ((k.choose (k - j) : ℝ) * (2 * (1 - p)) ^ (k - j) * (p / 2) ^ j) -
            C3 * ((k.choose (k - j) : ℝ) * (2 * p) ^ (k - j) * ((1 - p) / 2) ^ j) := by
      intro j hj
      have hj_mem := Finset.mem_Ico.mp hj
      have hj_gt : k < 2 * j := (lt_two_mul_iff_ge_sub_halfSub hk).mpr hj_mem.1
      have hjk : j ≤ k := Nat.lt_succ_iff.mp hj_mem.2
      have hm1 : 1 ≤ 2 * j - k := by omega
      have hfun : (fun x₀ ↦ pelikanDensity p x₀ * (commOrbit j k x₀ * x₀)) =
          fun x₀ ↦ pelikanDensity p x₀ * (Int.fract ((2 : ℝ) ^ (2 * j - k) * x₀) * x₀) := by
        ext x₀
        rw [commOrbit_apply, ite_eq_left_iff.mpr fun h ↦ absurd hj_gt h]
      rw [hfun, integral_pelikanDensity_fract_pow_le_one hp0 (le_of_lt hp1) (2 * j - k),
        ← Nat.choose_symm hjk]
      have hj_split : j = (k - j) + (2 * j - k) := by omega
      have h2m_ne : (2 : ℝ) ^ (2 * j - k) ≠ 0 := pow_ne_zero _ (by norm_num)
      have hp_2m_ne : p ^ (2 * j - k) ≠ 0 := pow_ne_zero _ hp_ne
      have hpj : p ^ j = p ^ (k - j) * p ^ (2 * j - k) := by rw [← pow_add, ← hj_split]
      have h1pj : (1 - p) ^ j = (1 - p) ^ (k - j) * (1 - p) ^ (2 * j - k) := by
        rw [← pow_add, ← hj_split]
      have h2j : (2 : ℝ) ^ j = (2 : ℝ) ^ (k - j) * (2 : ℝ) ^ (2 * j - k) := by
        rw [← pow_add, ← hj_split]
      have h2j_ne : (2 : ℝ) ^ j ≠ 0 := pow_ne_zero _ (by norm_num)
      have hpow2 : p ^ j * (1 - p) ^ (k - j) * (2 : ℝ)⁻¹ ^ (2 * j - k) =
          (2 * (1 - p)) ^ (k - j) * (p / 2) ^ j := by
        rw [mul_pow, div_pow, inv_pow, h2j]
        field_simp
      have hpow3 : p ^ j * (1 - p) ^ (k - j) * ((1 - p) / (2 * p)) ^ (2 * j - k) =
          (2 * p) ^ (k - j) * ((1 - p) / 2) ^ j := by
        rw [div_pow, mul_pow, div_pow, mul_pow, hpj, h1pj, h2j]
        field [hp_2m_ne, h2m_ne, h2j_ne]
      calc
        (k.choose (k - j) : ℝ) * p ^ j * (1 - p) ^ (k - j) *
            (C1 + C2 * (2 : ℝ)⁻¹ ^ (2 * j - k) - C3 * ((1 - p) / (2 * p)) ^ (2 * j - k))
          = C1 * ((k.choose (k - j) : ℝ) * (1 - p) ^ (k - j) * p ^ j) +
              C2 * ((k.choose (k - j) : ℝ) *
                (p ^ j * (1 - p) ^ (k - j) * (2 : ℝ)⁻¹ ^ (2 * j - k))) -
              C3 * ((k.choose (k - j) : ℝ) *
                (p ^ j * (1 - p) ^ (k - j) * ((1 - p) / (2 * p)) ^ (2 * j - k))) := by ring
        _ = C1 * ((k.choose (k - j) : ℝ) * (1 - p) ^ (k - j) * p ^ j) +
              C2 * ((k.choose (k - j) : ℝ) * (2 * (1 - p)) ^ (k - j) * (p / 2) ^ j) -
              C3 * ((k.choose (k - j) : ℝ) * (2 * p) ^ (k - j) * ((1 - p) / 2) ^ j) := by
            rw [hpow2, hpow3]; ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
    have hrefl (X Y : ℝ) :
        (∑ j ∈ Finset.Ico (k - K) (k + 1),
          (k.choose (k - j) : ℝ) * X ^ (k - j) * Y ^ j) =
          ∑ i ∈ Finset.range (K + 1), (k.choose i : ℝ) * X ^ i * Y ^ (k - i) := by
      have hcongr : ∀ j ∈ Finset.Ico (k - K) (k + 1),
          (k.choose (k - j) : ℝ) * X ^ (k - j) * Y ^ j =
            (k.choose (k - j) : ℝ) * X ^ (k - j) * Y ^ (k - (k - j)) := by
        intro j hj
        have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hj).2
        rw [Nat.sub_sub_self hjk]
      rw [Finset.sum_congr rfl hcongr,
        Finset.sum_Ico_reflect (fun i ↦ (k.choose i : ℝ) * X ^ i * Y ^ (k - i)) (k - K) le_rfl]
      have hlo : k + 1 - (k + 1) = 0 := by omega
      have hhi : k + 1 - (k - K) = K + 1 := by omega
      rw [hlo, hhi, Nat.Ico_zero_eq_range]
    rw [hrefl (1 - p) p, hrefl (2 * (1 - p)) (p / 2), hrefl (2 * p) ((1 - p) / 2)]
    rw [sum_range_halfSub_eq_sub_tailBinomHypergeom hk (1 - p) hp_ne,
      sum_range_halfSub_eq_sub_tailBinomHypergeom hk (2 * (1 - p)) hp2_ne,
      sum_range_halfSub_eq_sub_tailBinomHypergeom hk (2 * p) h1p2_ne]
    have hsum1 : (1 - p) + p = 1 := by ring
    have hsum2 : 2 * (1 - p) + p / 2 = (4 - 3 * p) / 2 := by ring
    have hsum3 : 2 * p + (1 - p) / 2 = (3 * p + 1) / 2 := by ring
    rw [hsum1, one_pow, hsum2, hsum3]
  rw [hpart1, hpart2]
  dsimp [C0, C1, C2, C3]
  ring

/-- Verbatim match of `approxACF p k` with Eq. (21) (`\label{2pt-corre-v2}`,
`rds_arxiv.tex:961-967`) for all $1 / 2 < p < 1$ and $1 \le k$. -/
theorem approxACF_eq_paper {p : ℝ} (hp0 : 1 / 2 < p) (hp1 : p < 1) {k : ℕ} (hk : 1 ≤ k) :
    approxACF p k =
      4 * (2 * p - 1) / (3 * (5 * p - 1)) * ((3 * p + 1) / 2) ^ k -
        ((2 * p - 1) / 2) *
          (8 / (3 * (5 * p - 1)) * (((3 * p + 1) / 2) ^ k -
              (2 * p) ^ k * ((1 - p) / (4 * p)) ^ (halfSub k + 1) *
                (Nat.choose k (halfSub k + 1) : ℝ) *
                ordinaryHypergeometric (1 : ℝ) (-((k - halfSub k - 1 : ℕ) : ℝ))
                  ((halfSub k + 2 : ℕ) : ℝ) (-((1 - p) / (4 * p)))) -
            1 / (3 * p - 1) * (1 -
              p ^ k * ((1 - p) / p) ^ (halfSub k + 1) *
                (Nat.choose k (halfSub k + 1) : ℝ) *
                ordinaryHypergeometric (1 : ℝ) (-((k - halfSub k - 1 : ℕ) : ℝ))
                  ((halfSub k + 2 : ℕ) : ℝ) (-((1 - p) / p))) -
            1 / (6 * (2 * p - 1)) * (((4 - 3 * p) / 2) ^ k -
              (p / 2) ^ k * (4 * (1 - p) / p) ^ (halfSub k + 1) *
                (Nat.choose k (halfSub k + 1) : ℝ) *
                ordinaryHypergeometric (1 : ℝ) (-((k - halfSub k - 1 : ℕ) : ℝ))
                  ((halfSub k + 2 : ℕ) : ℝ) (-(4 * (1 - p) / p))) -
            (7 * p - 3) * (p - 1) / (2 * (2 * p - 1) * (3 * p - 1) * (5 * p - 1)) *
              (((3 * p + 1) / 2) ^ k -
                ((1 - p) / 2) ^ k * (4 * p / (1 - p)) ^ (halfSub k + 1) *
                  (Nat.choose k (halfSub k + 1) : ℝ) *
                  ordinaryHypergeometric (1 : ℝ) (-((k - halfSub k - 1 : ℕ) : ℝ))
                    ((halfSub k + 2 : ℕ) : ℝ) (-(4 * p / (1 - p))))) := by
  have hp_ne : p ≠ 0 := by linarith
  have h1p_ne : 1 - p ≠ 0 := by linarith
  have h2p1 : 2 * p - 1 ≠ 0 := by linarith
  have h3p1 : 3 * p - 1 ≠ 0 := by linarith
  have h5p1 : 5 * p - 1 ≠ 0 := by linarith
  rw [approxACF_eq_hypergeom hp0 hp1 hk]
  simp only [tailBinomHypergeom_apply]
  have hr1 : ((1 - p) / 2) / (2 * p) = (1 - p) / (4 * p) := by field_simp; ring
  have hr3 : (2 * (1 - p)) / (p / 2) = 4 * (1 - p) / p := by field_simp; ring
  have hr4 : (2 * p) / ((1 - p) / 2) = 4 * p / (1 - p) := by field_simp; ring
  rw [hr1, hr3, hr4]
  field_simp
  ring

/-- Even-$k$ specialization of Eq. (21) (`\label{2pt-corre-v2}`, `rds_arxiv.tex:961-967`) with
$K + 1 = k / 2$, $a_2 = -k / 2$, and $b = k / 2 + 1$. -/
theorem approxACF_even_eq_paper {p : ℝ} (hp0 : 1 / 2 < p) (hp1 : p < 1) {k : ℕ} (hk : 1 ≤ k)
    (heven : Even k) :
    approxACF p k =
      4 * (2 * p - 1) / (3 * (5 * p - 1)) * ((3 * p + 1) / 2) ^ k -
        ((2 * p - 1) / 2) *
          (8 / (3 * (5 * p - 1)) * (((3 * p + 1) / 2) ^ k -
              (2 * p) ^ k * ((1 - p) / (4 * p)) ^ (k / 2) *
                (Nat.choose k (k / 2) : ℝ) *
                ordinaryHypergeometric (1 : ℝ) (-((k / 2 : ℕ) : ℝ))
                  ((k / 2 + 1 : ℕ) : ℝ) (-((1 - p) / (4 * p)))) -
            1 / (3 * p - 1) * (1 -
              p ^ k * ((1 - p) / p) ^ (k / 2) *
                (Nat.choose k (k / 2) : ℝ) *
                ordinaryHypergeometric (1 : ℝ) (-((k / 2 : ℕ) : ℝ))
                  ((k / 2 + 1 : ℕ) : ℝ) (-((1 - p) / p))) -
            1 / (6 * (2 * p - 1)) * (((4 - 3 * p) / 2) ^ k -
              (p / 2) ^ k * (4 * (1 - p) / p) ^ (k / 2) *
                (Nat.choose k (k / 2) : ℝ) *
                ordinaryHypergeometric (1 : ℝ) (-((k / 2 : ℕ) : ℝ))
                  ((k / 2 + 1 : ℕ) : ℝ) (-(4 * (1 - p) / p))) -
            (7 * p - 3) * (p - 1) / (2 * (2 * p - 1) * (3 * p - 1) * (5 * p - 1)) *
              (((3 * p + 1) / 2) ^ k -
                ((1 - p) / 2) ^ k * (4 * p / (1 - p)) ^ (k / 2) *
                  (Nat.choose k (k / 2) : ℝ) *
                  ordinaryHypergeometric (1 : ℝ) (-((k / 2 : ℕ) : ℝ))
                    ((k / 2 + 1 : ℕ) : ℝ) (-(4 * p / (1 - p))))) := by
  obtain ⟨s, rfl⟩ := heven
  have hhs : halfSub (s + s) = s - 1 := by
    rw [halfSub_even ⟨s, rfl⟩]
    omega
  have h1 : halfSub (s + s) + 1 = (s + s) / 2 := by rw [hhs]; omega
  have h2 : s + s - halfSub (s + s) - 1 = (s + s) / 2 := by rw [hhs]; omega
  have h3 : halfSub (s + s) + 2 = (s + s) / 2 + 1 := by rw [hhs]; omega
  rw [approxACF_eq_paper hp0 hp1 hk, h1, h2, h3]

/-- Odd-$k$ specialization of Eq. (21) (`\label{2pt-corre-v2}`, `rds_arxiv.tex:961-972`) with
$K + 1 = (k + 1) / 2$, $a_2 = -(k - 1) / 2$, and $b = (k + 3) / 2$. -/
theorem approxACF_odd_eq_paper {p : ℝ} (hp0 : 1 / 2 < p) (hp1 : p < 1) {k : ℕ} (hodd : Odd k) :
    approxACF p k =
      4 * (2 * p - 1) / (3 * (5 * p - 1)) * ((3 * p + 1) / 2) ^ k -
        ((2 * p - 1) / 2) *
          (8 / (3 * (5 * p - 1)) * (((3 * p + 1) / 2) ^ k -
              (2 * p) ^ k * ((1 - p) / (4 * p)) ^ ((k + 1) / 2) *
                (Nat.choose k ((k + 1) / 2) : ℝ) *
                ordinaryHypergeometric (1 : ℝ) (-(((k - 1) / 2 : ℕ) : ℝ))
                  (((k + 3) / 2 : ℕ) : ℝ) (-((1 - p) / (4 * p)))) -
            1 / (3 * p - 1) * (1 -
              p ^ k * ((1 - p) / p) ^ ((k + 1) / 2) *
                (Nat.choose k ((k + 1) / 2) : ℝ) *
                ordinaryHypergeometric (1 : ℝ) (-(((k - 1) / 2 : ℕ) : ℝ))
                  (((k + 3) / 2 : ℕ) : ℝ) (-((1 - p) / p))) -
            1 / (6 * (2 * p - 1)) * (((4 - 3 * p) / 2) ^ k -
              (p / 2) ^ k * (4 * (1 - p) / p) ^ ((k + 1) / 2) *
                (Nat.choose k ((k + 1) / 2) : ℝ) *
                ordinaryHypergeometric (1 : ℝ) (-(((k - 1) / 2 : ℕ) : ℝ))
                  (((k + 3) / 2 : ℕ) : ℝ) (-(4 * (1 - p) / p))) -
            (7 * p - 3) * (p - 1) / (2 * (2 * p - 1) * (3 * p - 1) * (5 * p - 1)) *
              (((3 * p + 1) / 2) ^ k -
                ((1 - p) / 2) ^ k * (4 * p / (1 - p)) ^ ((k + 1) / 2) *
                  (Nat.choose k ((k + 1) / 2) : ℝ) *
                  ordinaryHypergeometric (1 : ℝ) (-(((k - 1) / 2 : ℕ) : ℝ))
                    (((k + 3) / 2 : ℕ) : ℝ) (-(4 * p / (1 - p))))) := by
  obtain ⟨s, rfl⟩ := hodd
  have hk : 1 ≤ 2 * s + 1 := by omega
  have hhs : halfSub (2 * s + 1) = s := by
    rw [halfSub_odd (Nat.not_even_iff_odd.mpr ⟨s, rfl⟩)]
    omega
  have h1 : halfSub (2 * s + 1) + 1 = (2 * s + 1 + 1) / 2 := by rw [hhs]; omega
  have h2 : 2 * s + 1 - halfSub (2 * s + 1) - 1 = (2 * s + 1 - 1) / 2 := by rw [hhs]; omega
  have h3 : halfSub (2 * s + 1) + 2 = (2 * s + 1 + 3) / 2 := by rw [hhs]; omega
  rw [approxACF_eq_paper hp0 hp1 hk, h1, h2, h3]

/-! ### General-`k` exponential decay in the doubling-map limit (`p = 1`) -/

private lemma iterate_pelikanExpectOp_one_id (k : ℕ) {x : ℝ} (hx : x ∈ Ico (0 : ℝ) 1) :
    (pelikanExpectOp 1)^[k] id x = Int.fract ((2 : ℝ) ^ k * x) := by
  induction k generalizing x with
  | zero =>
    simp [Int.fract_eq_self.mpr hx]
  | succ k ih =>
    rw [Function.iterate_succ_apply', pelikanExpectOp_apply, one_mul, sub_self, zero_mul, add_zero,
      ih (pelikanExpand_mem_Ico x), pelikanExpand_apply, Dynamics.betaMap_apply]
    have hshift : (2 : ℝ) ^ k * Int.fract (2 * x) =
        (2 : ℝ) ^ (k + 1) * x + ((-(((2 ^ k : ℕ) : ℤ) * ⌊2 * x⌋) : ℤ) : ℝ) := by
      rw [Int.fract]
      push_cast
      rw [pow_succ']
      ring
    rw [hshift, Int.fract_add_intCast]

/-- Exact position autocorrelation $\langle x_k x_0 \rangle_{p=1} =
\frac{1}{4} + \frac{1}{12} 2^{-k}$ for all $k \in \mathbb{N}$ in the deterministic
doubling-map limit (`rds_arxiv.tex:983-985`). -/
theorem pelikanACF_one_general (k : ℕ) :
    pelikanACF 1 k = 1 / 4 + (1 / 12) * (2 : ℝ)⁻¹ ^ k := by
  rw [pelikanACF_apply]
  have hcongr : pelikanExpect 1 (fun x₀ ↦ (pelikanExpectOp 1)^[k] id x₀ * x₀) =
      pelikanExpect 1 (fun x₀ ↦ Int.fract ((2 : ℝ) ^ k * x₀) * x₀) :=
    pelikanExpect_congr fun x₀ hx₀ ↦ by
      rw [iterate_pelikanExpectOp_one_id k (Ioo_subset_Ico_self hx₀)]
  rw [hcongr, pelikanExpect_apply,
    integral_pelikanDensity_fract_pow_le_one (by norm_num) le_rfl k]
  norm_num

/-- Centered doubling-map covariance $\langle \tilde{x}_k \tilde{x}_0 \rangle_{p=1} =
\frac{1}{12} \left(\frac{1}{2}\right)^k$ for all $k \in \mathbb{N}$ (`rds_arxiv.tex:983-984`). -/
theorem pelikanACF_one_sub_mean_sq (k : ℕ) :
    pelikanACF 1 k - (pelikanMean 1) ^ 2 = (1 / 12) * (2 : ℝ)⁻¹ ^ k := by
  rw [pelikanACF_one_general, pelikanMean_at_one]
  norm_num

/-- Exact exponential decay of the normalized correlation function $\mathrm{nCF}(1, k) = 2^{-k}$
for all $k \in \mathbb{N}$ in the doubling-map limit (`rds_arxiv.tex:983-986`). -/
theorem pelikanNCF_one_general (k : ℕ) : pelikanNCF 1 k = (2 : ℝ)⁻¹ ^ k := by
  rw [pelikanNCF_apply, pelikanACF_one_sub_mean_sq, pelikanVariance_at_one]
  ring

/-- Consistency of the semi-Markovian approximation with the exact doubling-map autocorrelation at
$p = 1$ for every $k \in \mathbb{N}$. -/
theorem approxACF_one_general (k : ℕ) :
    approxACF 1 k = 1 / 4 + (1 / 12) * (2 : ℝ)⁻¹ ^ k := by
  rw [approxACF_apply, Finset.sum_eq_single k]
  · simp only [Nat.choose_self, Nat.cast_one, one_pow, mul_one, Nat.sub_self, pow_zero]
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · have h0 : ∫ x₀ in Ioo (0 : ℝ) 1, pelikanDensity 1 x₀ * (commOrbit 0 0 x₀ * x₀) =
          ∫ x₀ in Ioo (0 : ℝ) 1, pelikanDensity 1 x₀ * (x₀ * x₀) :=
        setIntegral_congr_fun measurableSet_Ioo fun x₀ _ ↦ by
          rw [commOrbit_apply]
          norm_num
      rw [h0, integral_pelikanDensity_sq (by norm_num) le_rfl]
      norm_num
    · have hk2 : k < 2 * k := by omega
      have hpos : ∫ x₀ in Ioo (0 : ℝ) 1, pelikanDensity 1 x₀ * (commOrbit k k x₀ * x₀) =
          ∫ x₀ in Ioo (0 : ℝ) 1, pelikanDensity 1 x₀ * (Int.fract ((2 : ℝ) ^ k * x₀) * x₀) :=
        setIntegral_congr_fun measurableSet_Ioo fun x₀ _ ↦ by
          rw [commOrbit_apply, ite_eq_left_iff.mpr fun hnot ↦ absurd hk2 hnot,
            show 2 * k - k = k by omega]
      rw [hpos, integral_pelikanDensity_fract_pow_le_one (by norm_num) le_rfl k]
      norm_num
  · intro j hj hjk
    have hj_lt : j < k := lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) hjk
    have hpow : (1 - (1 : ℝ)) ^ (k - j) = 0 := by
      rw [sub_self, zero_pow (by omega)]
    rw [hpow, mul_zero, zero_mul]
  · intro hk_not
    exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self k)) hk_not

end

end Papers.arxiv_2308_09269
