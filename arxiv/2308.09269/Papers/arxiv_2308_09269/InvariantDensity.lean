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

import Mathlib.Algebra.Field.GeomSum
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Exact Invariant Density, Recursion Relations, and Boundedness Regimes of the Pelikan Map

Exact piecewise-constant invariant density $\rho_p(x)$, recursion relations, normalization
$\sum_{n=0}^\infty r_n = 1$, Perron–Frobenius invariance $P_p \rho_p = \rho_p$, critical infinite
invariant density $\rho_{1/2}(x)$, boundedness transition at $p = 2/3$, and symmetric-slope
generalization $s_1 = s = 1 / s_2$ (`arXiv:2308.09269v1`, Section 2.2, Table I, Section 2.3, and
Appendices A–B).

## Main declarations

- `Papers.arxiv_2308_09269.pelikanAmplitude`, `Papers.arxiv_2308_09269.pelikanMass`,
  `Papers.arxiv_2308_09269.pelikanDensity`: piecewise-constant invariant density amplitudes
  $a_n$, dyadic subinterval masses $r_n$, and density $\rho_p(x)$ on $(0, 1)$.
- `Papers.arxiv_2308_09269.pelikanAmplitude_eq`,
  `Papers.arxiv_2308_09269.pelikanMass_ratio`,
  `Papers.arxiv_2308_09269.pelikanAmplitude_ratio`,
  `Papers.arxiv_2308_09269.hasSum_pelikanMass`,
  `Papers.arxiv_2308_09269.tsum_pelikanMass_eq_one`: closed-form amplitudes, Pelikan recursion
  relations, and normalization $\sum_{n=0}^\infty r_n = 1$ for $1/2 < p \le 1$.
- `Papers.arxiv_2308_09269.pelikanTransferOp_pelikanDensity`,
  `Papers.arxiv_2308_09269.pelikanDensity_pos`,
  `Papers.arxiv_2308_09269.pelikanCriticalDensity`,
  `Papers.arxiv_2308_09269.pelikanTransferOp_pelikanCriticalDensity`,
  `Papers.arxiv_2308_09269.not_bddAbove_pelikanCriticalDensity`,
  `Papers.arxiv_2308_09269.tendsto_pelikanDensity_div_half_right`: Perron–Frobenius fixed-point
  invariance $P_p \rho_p = \rho_p$, full positivity on $(0, 1)$, and the unbounded
  non-normalizable critical density at $p = 1/2$.
- `Papers.arxiv_2308_09269.strictMono_pelikanAmplitude`,
  `Papers.arxiv_2308_09269.antitoneOn_pelikanDensity`,
  `Papers.arxiv_2308_09269.pelikanDensity_le_coarseA`,
  `Papers.arxiv_2308_09269.not_bddAbove_pelikanDensity`: monotonic decrease on $(0, 1)$,
  boundedness on $(2/3, 1]$, and unboundedness on $(1/2, 2/3]$.
- `Papers.arxiv_2308_09269.genAmplitude`, `Papers.arxiv_2308_09269.genMass`,
  `Papers.arxiv_2308_09269.genDensity`, `Papers.arxiv_2308_09269.genMass_ratio`,
  `Papers.arxiv_2308_09269.tsum_genMass_eq_one`,
  `Papers.arxiv_2308_09269.genTransferOp_genDensity`,
  `Papers.arxiv_2308_09269.genCriticalDensity`,
  `Papers.arxiv_2308_09269.genTransferOp_genCriticalDensity`,
  `Papers.arxiv_2308_09269.tendsto_genDensity_div_half_right`,
  `Papers.arxiv_2308_09269.not_summable_genCriticalMass`,
  `Papers.arxiv_2308_09269.genA`, `Papers.arxiv_2308_09269.genAmplitude_le_genA`,
  `Papers.arxiv_2308_09269.not_bddAbove_genAmplitude`: symmetric-slope amplitudes, masses,
  piecewise-constant density, Perron–Frobenius invariance for integer $s \ge 2$, critical
  infinite density at $p = 1/2$, normalization, and boundedness transition at $p = s / (s + 1)$.

## Source correspondence

- `rds_arxiv.tex:336-340`, `408-461`: invariant density $\rho_p(x)$, amplitudes $a_n$, masses
  $r_n$, recursion relations, and regime transitions.
- `rds_arxiv.tex:632-642` (`Table I`): dynamical regimes across $p \in [0, 1]$.
- `rds_arxiv.tex:653-662`, `1133-1195` (`Appendices A & B`): normalization derivation and general
  symmetric slope case $s_1 = s = 1 / s_2$.

## Formalization Notes

See `README.md#formalization-notes` and `Papers/arxiv_2308_09269/ErrataExamples.lean` for
the Table I boundary at $p = 2/3$ and the Appendix B normalization factor $(s - 1)$.
-/

public section

namespace Papers.arxiv_2308_09269

open scoped BigOperators
open MeasureTheory Set

noncomputable section

/-! ### Piecewise-constant invariant density amplitudes, masses, and transfer invariance -/

/-- Constant amplitude $a_n = \frac{2p - 1}{p} \sum_{j=0}^n \left(\frac{2(1 - p)}{p}\right)^j$
of the Pelikan invariant density $\rho_p$ on the $n$-th dyadic subinterval
$I_n = [2^{-(n+1)}, 2^{-n})$. -/
def pelikanAmplitude (p : ℝ) (n : ℕ) : ℝ :=
  ((2 * p - 1) / p) * ∑ j ∈ Finset.range (n + 1), (2 * (1 - p) / p) ^ j

lemma pelikanAmplitude_def (p : ℝ) (n : ℕ) :
    pelikanAmplitude p n =
      ((2 * p - 1) / p) * ∑ j ∈ Finset.range (n + 1), (2 * (1 - p) / p) ^ j := by
  unfold pelikanAmplitude; rfl

@[simp]
lemma pelikanAmplitude_apply (p : ℝ) (n : ℕ) :
    pelikanAmplitude p n =
      ((2 * p - 1) / p) * ∑ j ∈ Finset.range (n + 1), (2 * (1 - p) / p) ^ j := by
  unfold pelikanAmplitude; rfl

lemma pelikanAmplitude_zero (p : ℝ) : pelikanAmplitude p 0 = (2 * p - 1) / p := by
  simp [pelikanAmplitude_apply]

lemma pelikanAmplitude_succ (p : ℝ) (n : ℕ) :
    pelikanAmplitude p (n + 1) =
      pelikanAmplitude p n + ((2 * p - 1) / p) * (2 * (1 - p) / p) ^ (n + 1) := by
  simp only [pelikanAmplitude_apply, Finset.sum_range_succ]
  ring

lemma pelikanAmplitude_nonneg {p : ℝ} (hp0 : 1 / 2 ≤ p) (hp1 : p ≤ 1) (n : ℕ) :
    0 ≤ pelikanAmplitude p n := by
  rw [pelikanAmplitude_apply]
  have hp_pos : 0 < p := by linarith
  exact mul_nonneg (div_nonneg (by linarith) (le_of_lt hp_pos))
    (Finset.sum_nonneg fun _ _ ↦ pow_nonneg (div_nonneg (by linarith) (le_of_lt hp_pos)) _)

lemma pelikanAmplitude_pos {p : ℝ} (hp0 : 1 / 2 < p) (hp1 : p ≤ 1) (n : ℕ) :
    0 < pelikanAmplitude p n := by
  rw [pelikanAmplitude_apply]
  have hp_pos : 0 < p := by linarith
  have h2 : 0 ≤ 2 * (1 - p) / p := div_nonneg (by linarith) (le_of_lt hp_pos)
  have hsum : 0 < ∑ j ∈ Finset.range (n + 1), (2 * (1 - p) / p) ^ j := by
    rw [Finset.sum_range_succ']
    have hrest : 0 ≤ ∑ k ∈ Finset.range n, (2 * (1 - p) / p) ^ (k + 1) :=
      Finset.sum_nonneg fun _ _ ↦ pow_nonneg h2 _
    simp only [pow_zero]
    linarith
  exact mul_pos (div_pos (by linarith) hp_pos) hsum

/-- Probability mass $r_n = 2^{-(n+1)} a_n = \int_{I_n} \rho_p(x)\,dx$ carried by the $n$-th
dyadic subinterval $I_n = [2^{-(n+1)}, 2^{-n})$. -/
def pelikanMass (p : ℝ) (n : ℕ) : ℝ :=
  (2 : ℝ)⁻¹ ^ (n + 1) * pelikanAmplitude p n

lemma pelikanMass_def (p : ℝ) (n : ℕ) :
    pelikanMass p n = (2 : ℝ)⁻¹ ^ (n + 1) * pelikanAmplitude p n := by
  unfold pelikanMass; rfl

@[simp]
lemma pelikanMass_apply (p : ℝ) (n : ℕ) :
    pelikanMass p n = (2 : ℝ)⁻¹ ^ (n + 1) * pelikanAmplitude p n := by
  unfold pelikanMass; rfl

lemma pelikanMass_nonneg {p : ℝ} (hp0 : 1 / 2 ≤ p) (hp1 : p ≤ 1) (n : ℕ) :
    0 ≤ pelikanMass p n :=
  mul_nonneg (by positivity) (pelikanAmplitude_nonneg hp0 hp1 n)

lemma pelikanMass_pos {p : ℝ} (hp0 : 1 / 2 < p) (hp1 : p ≤ 1) (n : ℕ) :
    0 < pelikanMass p n :=
  mul_pos (by positivity) (pelikanAmplitude_pos hp0 hp1 n)

/-- Piecewise-constant invariant density $\rho_p(x) = \sum_{n=0}^\infty a_n \mathbf{1}_{I_n}(x)$
of the Pelikan map supported on $(0, 1)$. -/
def pelikanDensity (p : ℝ) (x : ℝ) : ℝ :=
  ∑' n : ℕ, (dyadicInterval n).indicator (fun _ ↦ pelikanAmplitude p n) x

lemma pelikanDensity_def (p : ℝ) :
    pelikanDensity p =
      fun x ↦ ∑' n : ℕ, (dyadicInterval n).indicator (fun _ ↦ pelikanAmplitude p n) x := by
  unfold pelikanDensity; rfl

lemma pelikanDensity_eq_of_mem {p : ℝ} {n : ℕ} {x : ℝ} (hx : x ∈ dyadicInterval n) :
    pelikanDensity p x = pelikanAmplitude p n := by
  unfold pelikanDensity
  rw [tsum_eq_single n]
  · simp [hx]
  · intro m hmn
    have hnot : x ∉ dyadicInterval m :=
      Set.disjoint_left.mp (pairwise_disjoint_dyadicInterval hmn.symm) hx
    simp [hnot]

@[simp]
lemma pelikanDensity_eq_zero_of_notMem (p : ℝ) {x : ℝ} (hx : x ∉ Ioo (0 : ℝ) 1) :
    pelikanDensity p x = 0 := by
  unfold pelikanDensity
  have h0 : ∀ n : ℕ, (dyadicInterval n).indicator (fun _ ↦ pelikanAmplitude p n) x = 0 :=
    fun n ↦ indicator_of_notMem (fun hmem ↦ hx (dyadicInterval_subset_Ioo n hmem)) _
  simp only [h0, tsum_zero]

lemma pelikanDensity_nonneg {p : ℝ} (hp0 : 1 / 2 ≤ p) (hp1 : p ≤ 1) (x : ℝ) :
    0 ≤ pelikanDensity p x := by
  unfold pelikanDensity
  exact tsum_nonneg fun n ↦ indicator_nonneg (fun _ _ ↦ pelikanAmplitude_nonneg hp0 hp1 n) x

/-- Positivity of $\rho_p$ throughout $(0, 1)$ for $1 / 2 < p \le 1$ (`rds_arxiv.tex:337`). -/
theorem pelikanDensity_pos {p : ℝ} (hp0 : 1 / 2 < p) (hp1 : p ≤ 1) {x : ℝ}
    (hx : x ∈ Ioo (0 : ℝ) 1) : 0 < pelikanDensity p x := by
  obtain ⟨n, hxn, _⟩ := mem_dyadicInterval_of_mem_Ioo hx
  rw [pelikanDensity_eq_of_mem hxn]
  exact pelikanAmplitude_pos hp0 hp1 n

/-- Closed-form amplitude formula for $p \neq 0, 2/3$. -/
theorem pelikanAmplitude_eq {p : ℝ} (hp0 : p ≠ 0) (hp23 : p ≠ 2 / 3) (n : ℕ) :
    pelikanAmplitude p n =
      ((2 * p - 1) / (3 * p - 2)) * (1 - (2 * (1 - p) / p) ^ (n + 1)) := by
  have hr_ne : 2 * (1 - p) / p ≠ 1 := by
    intro h
    rw [div_eq_iff hp0] at h
    apply hp23
    linarith
  have h3p2 : 3 * p - 2 ≠ 0 := by
    intro h; apply hp23; linarith
  have hr_sub : 2 * (1 - p) / p - 1 = -((3 * p - 2) / p) := by
    field_simp
    ring
  rw [pelikanAmplitude_apply, geom_sum_eq hr_ne, hr_sub]
  generalize (2 * (1 - p) / p) ^ (n + 1) = u
  field_simp
  ring

/-- Special linear-growth amplitude $a_n = (n + 1) / 2$ at the boundedness threshold $p = 2 / 3$. -/
theorem pelikanAmplitude_two_thirds (n : ℕ) :
    pelikanAmplitude (2 / 3) n = (n + 1 : ℝ) / 2 := by
  rw [pelikanAmplitude_apply]
  have hratio : 2 * (1 - (2 / 3 : ℝ)) / (2 / 3) = 1 := by norm_num
  rw [hratio]
  simp only [one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, Nat.cast_add,
    Nat.cast_one]
  ring

/-- Uniform unit amplitude $a_n = 1$ in the deterministic doubling-map limit $p = 1$. -/
theorem pelikanAmplitude_one (n : ℕ) : pelikanAmplitude 1 n = 1 := by
  rw [pelikanAmplitude_apply]
  have hratio : 2 * (1 - (1 : ℝ)) / 1 = 0 := by norm_num
  rw [hratio, Finset.sum_range_succ']
  simp only [zero_pow (Nat.succ_ne_zero _), Finset.sum_const_zero, pow_zero, zero_add]
  norm_num

/-- Uniform invariant density $\rho_1(x) = 1$ on $(0, 1)$ in the doubling-map limit $p = 1$. -/
theorem pelikanDensity_one {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    pelikanDensity 1 x = 1 := by
  obtain ⟨n, hxn, _⟩ := mem_dyadicInterval_of_mem_Ioo hx
  rw [pelikanDensity_eq_of_mem hxn, pelikanAmplitude_one]

lemma pelikanMass_ratio_two_thirds (n : ℕ) :
    pelikanMass (2 / 3) (n + 1) / pelikanMass (2 / 3) n =
      ((n : ℝ) + 2) / (2 * ((n : ℝ) + 1)) := by
  rw [pelikanMass_apply, pelikanMass_apply, pelikanAmplitude_two_thirds,
    pelikanAmplitude_two_thirds, pow_succ' (2 : ℝ)⁻¹ (n + 1)]
  have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
  have hinv : (2 : ℝ)⁻¹ ^ (n + 1) ≠ 0 := by positivity
  push_cast
  field_simp
  ring

private lemma one_sub_ratio_pow_ne_zero {p : ℝ} (hp0 : 1 / 2 < p) (hp1 : p ≤ 1) (hp23 : p ≠ 2 / 3)
    (n : ℕ) : 1 - (2 * (1 - p) / p) ^ (n + 1) ≠ 0 := by
  have hp_pos : 0 < p := by linarith
  have hr_nonneg : 0 ≤ 2 * (1 - p) / p := div_nonneg (by linarith) (le_of_lt hp_pos)
  have hr_ne : 2 * (1 - p) / p ≠ 1 := by
    intro h
    rw [div_eq_iff (ne_of_gt hp_pos)] at h
    apply hp23
    linarith
  intro h
  have hpow : (2 * (1 - p) / p) ^ (n + 1) = 1 := by linarith
  exact hr_ne ((pow_eq_one_iff_of_nonneg hr_nonneg (Nat.succ_ne_zero n)).mp hpow)

/-- Pelikan recursion ratio $r_{n+1} / r_n$. -/
theorem pelikanMass_ratio {p : ℝ} (hp0 : 1 / 2 < p) (hp1 : p ≤ 1) (hp23 : p ≠ 2 / 3) (n : ℕ) :
    pelikanMass p (n + 1) / pelikanMass p n =
      (-1 + (2 * (1 - p) / p) ^ (n + 2)) / (-2 + 2 * (2 * (1 - p) / p) ^ (n + 1)) := by
  have hp_ne : p ≠ 0 := by linarith
  have h3p2 : 3 * p - 2 ≠ 0 := by
    intro h; apply hp23; linarith
  have hden : 1 - (2 * (1 - p) / p) ^ (n + 1) ≠ 0 := one_sub_ratio_pow_ne_zero hp0 hp1 hp23 n
  rw [pelikanMass_apply, pelikanMass_apply, pelikanAmplitude_eq hp_ne hp23 (n + 1),
    pelikanAmplitude_eq hp_ne hp23 n, pow_succ' (2 : ℝ)⁻¹ (n + 1),
    pow_succ' (2 * (1 - p) / p) (n + 1)]
  have hinv_ne : (2 : ℝ)⁻¹ ^ (n + 1) ≠ 0 := pow_ne_zero _ (by norm_num)
  have hC : (2 : ℝ)⁻¹ ^ (n + 1) * ((2 * p - 1) / (3 * p - 2)) ≠ 0 :=
    mul_ne_zero hinv_ne (div_ne_zero (by linarith) h3p2)
  generalize (2 * (1 - p) / p) ^ (n + 1) = u at hden ⊢
  generalize 2 * (1 - p) / p = r
  have h1 :
      ((2 : ℝ)⁻¹ * (2 : ℝ)⁻¹ ^ (n + 1) * (((2 * p - 1) / (3 * p - 2)) * (1 - r * u))) /
          ((2 : ℝ)⁻¹ ^ (n + 1) * (((2 * p - 1) / (3 * p - 2)) * (1 - u))) =
        ((2 : ℝ)⁻¹ * (1 - r * u)) / (1 - u) := by
    rw [show (2 : ℝ)⁻¹ * (2 : ℝ)⁻¹ ^ (n + 1) * (((2 * p - 1) / (3 * p - 2)) * (1 - r * u)) =
          ((2 : ℝ)⁻¹ ^ (n + 1) * ((2 * p - 1) / (3 * p - 2))) * ((2 : ℝ)⁻¹ * (1 - r * u)) by ring,
      show (2 : ℝ)⁻¹ ^ (n + 1) * (((2 * p - 1) / (3 * p - 2)) * (1 - u)) =
          ((2 : ℝ)⁻¹ ^ (n + 1) * ((2 * p - 1) / (3 * p - 2))) * (1 - u) by ring,
      mul_div_mul_left _ _ hC]
  rw [h1, div_eq_div_iff hden (fun h ↦ hden (by linarith))]
  ring

/-- Pelikan amplitude recursion ratio $a_{n+1} / a_n = 2 (r_{n+1} / r_n)$. -/
theorem pelikanAmplitude_ratio {p : ℝ} (hp0 : 1 / 2 < p) (hp1 : p ≤ 1) (hp23 : p ≠ 2 / 3) (n : ℕ) :
    pelikanAmplitude p (n + 1) / pelikanAmplitude p n =
      2 * (pelikanMass p (n + 1) / pelikanMass p n) := by
  have hmass := pelikanMass_ratio hp0 hp1 hp23 n
  have ha_ne : pelikanAmplitude p n ≠ 0 := ne_of_gt (pelikanAmplitude_pos hp0 hp1 n)
  have hinv_ne : (2 : ℝ)⁻¹ ^ (n + 1) ≠ 0 := pow_ne_zero _ (by norm_num)
  have hrel : pelikanAmplitude p (n + 1) / pelikanAmplitude p n =
      2 * (pelikanMass p (n + 1) / pelikanMass p n) := by
    rw [pelikanMass_apply, pelikanMass_apply, pow_succ' (2 : ℝ)⁻¹ (n + 1)]
    field_simp
  rw [hmass] at hrel ⊢
  exact hrel

/-- Perron–Frobenius fixed-point invariance $(P_p \rho_p)(x) = \rho_p(x)$ on $(0, 1)$. -/
theorem pelikanTransferOp_pelikanDensity {p : ℝ} (hp0 : 0 < p) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    pelikanTransferOp p (pelikanDensity p) x = pelikanDensity p x := by
  obtain ⟨n, hxn, _⟩ := mem_dyadicInterval_of_mem_Ioo hx
  have hx_half : x / 2 ∈ dyadicInterval (n + 1) := half_mem_dyadicInterval_succ hxn
  have hx_add : (x + 1) / 2 ∈ dyadicInterval 0 := add_one_div_two_mem_dyadicInterval_zero hx
  rw [pelikanTransferOp_apply, pelikanDensity_eq_of_mem hx_half,
    pelikanDensity_eq_of_mem hx_add, pelikanDensity_eq_of_mem hxn]
  have hp_ne : p ≠ 0 := ne_of_gt hp0
  cases n with
  | zero =>
    have hge : 1 / 2 ≤ x := (dyadicInterval_zero_iff_ge_half hx).mp hxn
    rw [ite_eq_right_iff.mpr fun hlt ↦ absurd hlt (not_lt.mpr hge), add_zero,
      pelikanAmplitude_succ, pelikanAmplitude_zero, pow_one]
    field_simp
    ring
  | succ m =>
    have hxm : x ∈ dyadicInterval (m + 1) := hxn
    have hlt_half : x < 1 / 2 := by
      rw [mem_dyadicInterval_iff] at hxm
      have hpow : (2 : ℝ)⁻¹ ^ (m + 1) ≤ (2 : ℝ)⁻¹ ^ 1 :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      norm_num at hpow
      linarith [hxm.2]
    have hx_two : 2 * x ∈ dyadicInterval m := two_mul_mem_dyadicInterval_pred hxm
    have hamp_rel : (3 * p - 2) * pelikanAmplitude p m =
        (2 * p - 1) * (1 - (2 * (1 - p) / p) ^ (m + 1)) := by
      have hgeom : (∑ j ∈ Finset.range (m + 1), (2 * (1 - p) / p) ^ j) *
          (1 - 2 * (1 - p) / p) = 1 - (2 * (1 - p) / p) ^ (m + 1) := geom_sum_mul_neg _ _
      rw [pelikanAmplitude_apply, ← hgeom]
      generalize ∑ j ∈ Finset.range (m + 1), (2 * (1 - p) / p) ^ j = S
      field_simp
      ring
    rw [ite_eq_left_iff.mpr fun hnot ↦ absurd hlt_half hnot, pelikanDensity_eq_of_mem hx_two,
      pelikanAmplitude_succ p (m + 1), pelikanAmplitude_succ p m, pelikanAmplitude_zero,
      pow_succ' (2 * (1 - p) / p) (m + 1)]
    generalize pelikanAmplitude p m = A at hamp_rel ⊢
    generalize (2 * (1 - p) / p) ^ (m + 1) = u at hamp_rel ⊢
    field_simp
    linear_combination -p * hamp_rel

/-- Critical $\sigma$-finite invariant density $\rho_{1/2}(x) = \sum_{n=0}^\infty (2^{n+1} - 1)
\mathbf{1}_{I_n}(x)$ at the intermittency threshold $p = 1 / 2$, obtained as the rescaled limit
$\lim_{p \to (1/2)^+} \rho_p(x) / (4p - 2)$. -/
def pelikanCriticalDensity (x : ℝ) : ℝ :=
  ∑' n : ℕ, (dyadicInterval n).indicator (fun _ ↦ (2 : ℝ) ^ (n + 1) - 1) x

lemma pelikanCriticalDensity_def :
    pelikanCriticalDensity =
      fun x ↦ ∑' n : ℕ, (dyadicInterval n).indicator (fun _ ↦ (2 : ℝ) ^ (n + 1) - 1) x := by
  unfold pelikanCriticalDensity; rfl

lemma pelikanCriticalDensity_eq_of_mem {n : ℕ} {x : ℝ} (hx : x ∈ dyadicInterval n) :
    pelikanCriticalDensity x = (2 : ℝ) ^ (n + 1) - 1 := by
  unfold pelikanCriticalDensity
  rw [tsum_eq_single n]
  · simp [hx]
  · intro m hmn
    have hnot : x ∉ dyadicInterval m :=
      Set.disjoint_left.mp (pairwise_disjoint_dyadicInterval hmn.symm) hx
    simp [hnot]

@[simp]
lemma pelikanCriticalDensity_eq_zero_of_notMem {x : ℝ} (hx : x ∉ Ioo (0 : ℝ) 1) :
    pelikanCriticalDensity x = 0 := by
  unfold pelikanCriticalDensity
  have h0 : ∀ n : ℕ, (dyadicInterval n).indicator (fun _ ↦ (2 : ℝ) ^ (n + 1) - 1) x = 0 :=
    fun n ↦ indicator_of_notMem (fun hmem ↦ hx (dyadicInterval_subset_Ioo n hmem)) _
  simp only [h0, tsum_zero]

lemma pelikanCriticalDensity_nonneg (x : ℝ) : 0 ≤ pelikanCriticalDensity x := by
  unfold pelikanCriticalDensity
  refine tsum_nonneg fun n ↦ indicator_nonneg (fun _ _ ↦ ?_) x
  have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ (n + 1) := one_le_pow₀ (by norm_num)
  linarith

/-- Invariance $(P_{1/2} \rho_{1/2})(x) = \rho_{1/2}(x)$ on $(0, 1)$ at the critical parameter
$p = 1 / 2$. -/
theorem pelikanTransferOp_pelikanCriticalDensity {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    pelikanTransferOp (1 / 2) pelikanCriticalDensity x = pelikanCriticalDensity x := by
  obtain ⟨n, hxn, _⟩ := mem_dyadicInterval_of_mem_Ioo hx
  have hx_half : x / 2 ∈ dyadicInterval (n + 1) := half_mem_dyadicInterval_succ hxn
  have hx_add : (x + 1) / 2 ∈ dyadicInterval 0 := add_one_div_two_mem_dyadicInterval_zero hx
  rw [pelikanTransferOp_apply, pelikanCriticalDensity_eq_of_mem hx_half,
    pelikanCriticalDensity_eq_of_mem hx_add, pelikanCriticalDensity_eq_of_mem hxn]
  cases n with
  | zero =>
    have hge : 1 / 2 ≤ x := (dyadicInterval_zero_iff_ge_half hx).mp hxn
    rw [ite_eq_right_iff.mpr fun hlt ↦ absurd hlt (not_lt.mpr hge)]
    norm_num
  | succ m =>
    have hxm : x ∈ dyadicInterval (m + 1) := hxn
    have hlt_half : x < 1 / 2 := by
      rw [mem_dyadicInterval_iff] at hxm
      have hpow : (2 : ℝ)⁻¹ ^ (m + 1) ≤ (2 : ℝ)⁻¹ ^ 1 :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      norm_num at hpow
      linarith [hxm.2]
    have hx_two : 2 * x ∈ dyadicInterval m := two_mul_mem_dyadicInterval_pred hxm
    rw [ite_eq_left_iff.mpr fun hnot ↦ absurd hlt_half hnot,
      pelikanCriticalDensity_eq_of_mem hx_two]
    have hp1 : (2 : ℝ) ^ (m + 1 + 1) = 2 * (2 : ℝ) ^ (m + 1) := by rw [pow_succ']
    have hp2 : (2 : ℝ) ^ (m + 1 + 1 + 1) = 4 * (2 : ℝ) ^ (m + 1) := by
      rw [pow_succ', hp1]; ring
    rw [hp1, hp2]
    ring

/-- Non-normalizability of the critical invariant density at $p = 1 / 2$: the subinterval masses
$2^{-(n+1)}(2^{n+1} - 1) = 1 - 2^{-(n+1)}$ converge to $1 \neq 0$, hence fail to be summable. -/
theorem not_summable_pelikanCriticalMass :
    ¬ Summable (fun n : ℕ ↦ (2 : ℝ)⁻¹ ^ (n + 1) * ((2 : ℝ) ^ (n + 1) - 1)) := by
  intro hsum
  have htend := hsum.tendsto_atTop_zero
  have hrew : (fun n : ℕ ↦ (2 : ℝ)⁻¹ ^ (n + 1) * ((2 : ℝ) ^ (n + 1) - 1)) =
      fun n : ℕ ↦ 1 - (2 : ℝ)⁻¹ ^ (n + 1) := by
    ext n
    rw [mul_sub, mul_one, ← mul_pow, inv_mul_cancel₀ (by norm_num), one_pow]
  rw [hrew] at htend
  have hgeom : Filter.Tendsto (fun n : ℕ ↦ (2 : ℝ)⁻¹ ^ (n + 1)) Filter.atTop (nhds 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
      (Filter.tendsto_add_atTop_nat 1)
  have hlim1 : Filter.Tendsto (fun n : ℕ ↦ 1 - (2 : ℝ)⁻¹ ^ (n + 1)) Filter.atTop (nhds 1) := by
    simpa using tendsto_const_nhds.sub hgeom
  have h01 : (0 : ℝ) = 1 := tendsto_nhds_unique htend hlim1
  norm_num at h01

/-- Unboundedness of the critical invariant density $\rho_{1/2}$ near $x = 0$ (`Table I`). -/
theorem not_bddAbove_pelikanCriticalDensity :
    ¬ BddAbove (pelikanCriticalDensity '' Ioo (0 : ℝ) 1) := by
  rintro ⟨M, hM⟩
  obtain ⟨n, hn⟩ := exists_nat_gt M
  have hmem : dyadicMidpoint n ∈ Ioo (0 : ℝ) 1 :=
    dyadicInterval_subset_Ioo n (dyadicMidpoint_mem n)
  have hle : pelikanCriticalDensity (dyadicMidpoint n) ≤ M :=
    hM ⟨dyadicMidpoint n, hmem, rfl⟩
  rw [pelikanCriticalDensity_eq_of_mem (dyadicMidpoint_mem n)] at hle
  have hpow : ((n : ℝ) + 1) < (2 : ℝ) ^ (n + 1) := by
    exact_mod_cast Nat.lt_two_pow_self
  linarith

/-- Rescaled limit of the exact invariant density at the intermittency transition:
$\lim_{p \to (1/2)^+} \rho_p(x) / (4p - 2) = \rho_{1/2}(x)$ on $(0, 1)$. -/
theorem tendsto_pelikanDensity_div_half_right {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    Filter.Tendsto (fun p ↦ pelikanDensity p x / (4 * p - 2))
      (nhdsWithin (1 / 2) (Ioi (1 / 2))) (nhds (pelikanCriticalDensity x)) := by
  obtain ⟨n, hxn, _⟩ := mem_dyadicInterval_of_mem_Ioo hx
  have heq : ∀ᶠ p in nhdsWithin (1 / 2) (Ioi (1 / 2)),
      pelikanDensity p x / (4 * p - 2) =
        (1 / (2 * p)) * ∑ j ∈ Finset.range (n + 1), (2 * (1 - p) / p) ^ j := by
    filter_upwards [self_mem_nhdsWithin] with p hp
    have hp_half : (1 / 2 : ℝ) < p := hp
    rw [pelikanDensity_eq_of_mem hxn, pelikanAmplitude_apply]
    field (disch := linarith)
  refine Filter.Tendsto.congr' (heq.mono fun _ h ↦ h.symm) ?_
  have hcont : ContinuousAt
      (fun p : ℝ ↦ (1 / (2 * p)) * ∑ j ∈ Finset.range (n + 1), (2 * (1 - p) / p) ^ j)
      (1 / 2) := by
    refine ((continuousAt_const.div (continuousAt_id.const_mul 2) (by norm_num)).mul ?_)
    have hsum_cont : ∀ m : ℕ, ContinuousAt
        (fun p : ℝ ↦ ∑ j ∈ Finset.range m, (2 * (1 - p) / p) ^ j) (1 / 2) := by
      intro m
      induction m with
      | zero => simp [continuousAt_const]
      | succ m ih =>
        simp_rw [Finset.sum_range_succ]
        exact ih.add ((((continuousAt_const.sub continuousAt_id).const_mul 2).div continuousAt_id
          (by norm_num)).pow m)
    exact hsum_cont (n + 1)
  have hval : (1 / (2 * (1 / 2 : ℝ))) *
      ∑ j ∈ Finset.range (n + 1), (2 * (1 - (1 / 2 : ℝ)) / (1 / 2 : ℝ)) ^ j =
      pelikanCriticalDensity x := by
    rw [pelikanCriticalDensity_eq_of_mem hxn]
    have hratio : 2 * (1 - (1 / 2 : ℝ)) / (1 / 2 : ℝ) = 2 := by norm_num
    rw [hratio, show (1 : ℝ) / (2 * (1 / 2)) = 1 by norm_num, one_mul]
    have hgeom : (∑ j ∈ Finset.range (n + 1), (2 : ℝ) ^ j) * (2 - 1) = (2 : ℝ) ^ (n + 1) - 1 :=
      geom_sum_mul _ _
    linarith
  rw [← hval]
  exact hcont.tendsto.mono_left nhdsWithin_le_nhds

/-! ### Monotonicity and boundedness transitions of the exact invariant density -/

/-- Strict monotonicity of the dyadic amplitudes $a_n$ for $1 / 2 < p < 1$. -/
theorem strictMono_pelikanAmplitude {p : ℝ} (hp0 : 1 / 2 < p) (hp1 : p < 1) :
    StrictMono (pelikanAmplitude p) := by
  refine strictMono_nat_of_lt_succ fun n ↦ ?_
  rw [pelikanAmplitude_succ]
  have hp_pos : 0 < p := by linarith
  have hterm : 0 < ((2 * p - 1) / p) * (2 * (1 - p) / p) ^ (n + 1) :=
    mul_pos (div_pos (by linarith) hp_pos) (pow_pos (div_pos (by linarith) hp_pos) _)
  linarith

/-- Monotonicity of the dyadic amplitudes $a_n$ across $1 / 2 \le p \le 1$. -/
theorem mono_pelikanAmplitude {p : ℝ} (hp0 : 1 / 2 ≤ p) (hp1 : p ≤ 1) :
    Monotone (pelikanAmplitude p) := by
  refine monotone_nat_of_le_succ fun n ↦ ?_
  rw [pelikanAmplitude_succ]
  have hp_pos : 0 < p := by linarith
  have hterm : 0 ≤ ((2 * p - 1) / p) * (2 * (1 - p) / p) ^ (n + 1) :=
    mul_nonneg (div_nonneg (by linarith) (le_of_lt hp_pos))
      (pow_nonneg (div_nonneg (by linarith) (le_of_lt hp_pos)) _)
  linarith

/-- Monotonic non-increase of the exact invariant density $\rho_p(x)$ on $(0, 1)$ across
$1 / 2 \le p \le 1$ (`rds_arxiv.tex:448-449`). -/
theorem antitoneOn_pelikanDensity {p : ℝ} (hp0 : 1 / 2 ≤ p) (hp1 : p ≤ 1) :
    AntitoneOn (pelikanDensity p) (Ioo (0 : ℝ) 1) := by
  intro x hx y hy hxy
  obtain ⟨m, hxm, _⟩ := mem_dyadicInterval_of_mem_Ioo hx
  obtain ⟨n, hyn, _⟩ := mem_dyadicInterval_of_mem_Ioo hy
  rw [pelikanDensity_eq_of_mem hxm, pelikanDensity_eq_of_mem hyn]
  have hnm : n ≤ m := by
    by_contra hlt
    push Not at hlt
    have hxm' := mem_dyadicInterval_iff.mp hxm
    have hyn' := mem_dyadicInterval_iff.mp hyn
    have hpow : (2 : ℝ)⁻¹ ^ n ≤ (2 : ℝ)⁻¹ ^ (m + 1) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.succ_le_of_lt hlt)
    linarith [hxm'.1, hyn'.2]
  exact mono_pelikanAmplitude hp0 hp1 hnm

/-- Boundedness of the exact invariant density $\rho_p(x) \le \frac{2p - 1}{3p - 2}$ on $(0, 1)$
in the chaotic regime $2/3 < p \le 1$ (`Table I`). -/
theorem pelikanDensity_le_coarseA {p : ℝ} (hp23 : 2 / 3 < p) (hp1 : p ≤ 1) {x : ℝ}
    (hx : x ∈ Ioo (0 : ℝ) 1) : pelikanDensity p x ≤ (2 * p - 1) / (3 * p - 2) := by
  obtain ⟨n, hxn, _⟩ := mem_dyadicInterval_of_mem_Ioo hx
  rw [pelikanDensity_eq_of_mem hxn]
  rcases eq_or_lt_of_le hp1 with rfl | hlt1
  · rw [pelikanAmplitude_one]
    norm_num
  · have hp0 : 0 < p := by linarith
    rw [pelikanAmplitude_eq (ne_of_gt hp0) (ne_of_gt hp23) n]
    have hA : 0 < (2 * p - 1) / (3 * p - 2) := div_pos (by linarith) (by linarith)
    have hr : 0 ≤ (2 * (1 - p) / p) ^ (n + 1) :=
      pow_nonneg (div_nonneg (by linarith) (le_of_lt hp0)) _
    nlinarith

/-- Unboundedness of $\rho_p$ near $x = 0$ across the intermittent regime $1/2 < p \le 2/3$,
including the logarithmic-growth boundary $p = 2/3$ where $a_n = (n + 1) / 2$. -/
theorem not_bddAbove_pelikanDensity {p : ℝ} (hp0 : 1 / 2 < p) (hp23 : p ≤ 2 / 3) :
    ¬ BddAbove (pelikanDensity p '' Ioo (0 : ℝ) 1) := by
  rintro ⟨M, hM⟩
  have hamp_le : ∀ n : ℕ, pelikanAmplitude p n ≤ M := fun n ↦ by
    have hmem : dyadicMidpoint n ∈ Ioo (0 : ℝ) 1 :=
      dyadicInterval_subset_Ioo n (dyadicMidpoint_mem n)
    have hle := hM ⟨dyadicMidpoint n, hmem, rfl⟩
    simpa [pelikanDensity_eq_of_mem (dyadicMidpoint_mem n)] using hle
  rcases eq_or_lt_of_le hp23 with rfl | hlt23
  · obtain ⟨N, hN⟩ := exists_nat_gt (2 * max M 0)
    have hle := hamp_le N
    rw [pelikanAmplitude_two_thirds] at hle
    have hmax : M ≤ max M 0 := le_max_left M 0
    linarith
  · have hp_pos : 0 < p := by linarith
    have h23p : 0 < 2 - 3 * p := by linarith
    have h2p1 : 0 < 2 * p - 1 := by linarith
    set r : ℝ := 2 * (1 - p) / p
    have hr_gt : 1 < r := by
      rw [one_lt_div hp_pos]
      linarith
    set C : ℝ := (2 * p - 1) / (2 - 3 * p)
    have hC_pos : 0 < C := div_pos h2p1 h23p
    obtain ⟨N, hN⟩ := exists_nat_gt (max M 0 / (C * (r - 1)))
    have hle := hamp_le N
    rw [pelikanAmplitude_eq (ne_of_gt hp_pos) (ne_of_lt hlt23) N] at hle
    have heq : ((2 * p - 1) / (3 * p - 2)) * (1 - r ^ (N + 1)) = C * (r ^ (N + 1) - 1) := by
      dsimp [C]
      have hneg : 3 * p - 2 = -(2 - 3 * p) := by ring
      rw [hneg, div_neg, neg_mul]
      ring
    rw [heq] at hle
    have hr_sub_nonneg : 0 ≤ r - 1 := sub_nonneg.mpr (le_of_lt hr_gt)
    have hbern : 1 + ((N + 1 : ℕ) : ℝ) * (r - 1) ≤ r ^ (N + 1) := by
      simpa only [add_sub_cancel] using
        one_add_mul_le_pow (le_trans (by norm_num) hr_sub_nonneg) (N + 1)
    have hcr_pos : 0 < C * (r - 1) := mul_pos hC_pos (sub_pos.mpr hr_gt)
    have hN_lt : max M 0 < C * (r - 1) * (N : ℝ) := by
      have h := (div_lt_iff₀ hcr_pos).mp hN
      rwa [mul_comm] at h
    have hM_lt : M < C * (r - 1) * (N : ℝ) := lt_of_le_of_lt (le_max_left M 0) hN_lt
    push_cast at hbern
    have hbern' : (r - 1) * ((N : ℝ) + 1) ≤ r ^ (N + 1) - 1 := by
      linarith [show (r - 1) * ((N : ℝ) + 1) = ((N : ℝ) + 1) * (r - 1) by ring]
    have hbound : C * (r - 1) * ((N : ℝ) + 1) ≤ C * (r ^ (N + 1) - 1) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hbern' (le_of_lt hC_pos)
    have hstep : C * (r - 1) * (N : ℝ) < C * (r - 1) * ((N : ℝ) + 1) :=
      mul_lt_mul_of_pos_left (lt_add_one (N : ℝ)) hcr_pos
    exact absurd (lt_of_lt_of_le (lt_trans hM_lt (lt_of_lt_of_le hstep hbound)) hle) (lt_irrefl M)

/-! ### General symmetric slope case `s₁ = s = 1 / s₂` (`Section 2.3`, `Appendix B`) -/

/-- Piecewise-constant invariant density amplitude for symmetric slopes $s_1 = s = 1 / s_2$. -/
def genAmplitude (s p : ℝ) (n : ℕ) : ℝ :=
  ((2 * p - 1) / p) * ∑ j ∈ Finset.range (n + 1), (s * (1 - p) / p) ^ j

lemma genAmplitude_def (s p : ℝ) (n : ℕ) :
    genAmplitude s p n =
      ((2 * p - 1) / p) * ∑ j ∈ Finset.range (n + 1), (s * (1 - p) / p) ^ j := by
  unfold genAmplitude; rfl

@[simp]
lemma genAmplitude_apply (s p : ℝ) (n : ℕ) :
    genAmplitude s p n =
      ((2 * p - 1) / p) * ∑ j ∈ Finset.range (n + 1), (s * (1 - p) / p) ^ j := by
  unfold genAmplitude; rfl

lemma genAmplitude_two (p : ℝ) (n : ℕ) : genAmplitude 2 p n = pelikanAmplitude p n := by
  rw [genAmplitude_apply, pelikanAmplitude_apply]

lemma genAmplitude_zero (s p : ℝ) : genAmplitude s p 0 = (2 * p - 1) / p := by
  simp [genAmplitude_apply]

lemma genAmplitude_succ_eq_add_mul (s p : ℝ) (n : ℕ) :
    genAmplitude s p (n + 1) =
      genAmplitude s p 0 + (s * (1 - p) / p) * genAmplitude s p n := by
  rw [genAmplitude_apply, genAmplitude_zero, genAmplitude_apply, Finset.sum_range_succ']
  have hmul : (s * (1 - p) / p) *
      (((2 * p - 1) / p) * ∑ j ∈ Finset.range (n + 1), (s * (1 - p) / p) ^ j) =
      ((2 * p - 1) / p) * ∑ j ∈ Finset.range (n + 1), (s * (1 - p) / p) ^ (j + 1) := by
    rw [← mul_assoc, mul_comm (s * (1 - p) / p) ((2 * p - 1) / p), mul_assoc, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [pow_succ']
  rw [hmul]
  ring

lemma genAmplitude_nonneg {s p : ℝ} (hs : 0 ≤ s) (hp0 : 1 / 2 ≤ p) (hp1 : p ≤ 1) (n : ℕ) :
    0 ≤ genAmplitude s p n := by
  rw [genAmplitude_apply]
  have hp_pos : 0 < p := by linarith
  exact mul_nonneg (div_nonneg (by linarith) hp_pos.le)
    (Finset.sum_nonneg fun _ _ ↦ pow_nonneg (div_nonneg (mul_nonneg hs (by linarith)) hp_pos.le) _)

lemma genAmplitude_pos {s p : ℝ} (hs : 0 ≤ s) (hp0 : 1 / 2 < p) (hp1 : p ≤ 1) (n : ℕ) :
    0 < genAmplitude s p n := by
  rw [genAmplitude_apply]
  have hp_pos : 0 < p := by linarith
  have hratio : 0 ≤ s * (1 - p) / p := div_nonneg (mul_nonneg hs (by linarith)) hp_pos.le
  have hsum : 0 < ∑ j ∈ Finset.range (n + 1), (s * (1 - p) / p) ^ j := by
    rw [Finset.sum_range_succ']
    have hrest : 0 ≤ ∑ k ∈ Finset.range n, (s * (1 - p) / p) ^ (k + 1) :=
      Finset.sum_nonneg fun _ _ ↦ pow_nonneg hratio _
    simp only [pow_zero]
    linarith
  exact mul_pos (div_pos (by linarith) hp_pos) hsum

/-- Subinterval probability mass $r_n = \frac{s - 1}{s^{n+1}} a_n$ on $[s^{-(n+1)}, s^{-n})$
for symmetric slopes $s_1 = s = 1 / s_2$. -/
def genMass (s p : ℝ) (n : ℕ) : ℝ :=
  ((s - 1) / s ^ (n + 1)) * genAmplitude s p n

lemma genMass_def (s p : ℝ) (n : ℕ) :
    genMass s p n = ((s - 1) / s ^ (n + 1)) * genAmplitude s p n := by
  unfold genMass; rfl

@[simp]
lemma genMass_apply (s p : ℝ) (n : ℕ) :
    genMass s p n = ((s - 1) / s ^ (n + 1)) * genAmplitude s p n := by
  unfold genMass; rfl

lemma genMass_two (p : ℝ) (n : ℕ) : genMass 2 p n = pelikanMass p n := by
  rw [genMass_apply, pelikanMass_apply, genAmplitude_two]
  have h1 : ((2 : ℝ) - 1) / (2 : ℝ) ^ (n + 1) = (2 : ℝ)⁻¹ ^ (n + 1) := by
    rw [inv_pow]
    ring
  rw [h1]

lemma genMass_nonneg {s p : ℝ} (hs : 1 ≤ s) (hp0 : 1 / 2 ≤ p) (hp1 : p ≤ 1) (n : ℕ) :
    0 ≤ genMass s p n := by
  rw [genMass_apply]
  have hs_pos : 0 < s := by linarith
  exact mul_nonneg (div_nonneg (by linarith) (by positivity))
    (genAmplitude_nonneg hs_pos.le hp0 hp1 n)

lemma genMass_pos {s p : ℝ} (hs : 1 < s) (hp0 : 1 / 2 < p) (hp1 : p ≤ 1) (n : ℕ) :
    0 < genMass s p n := by
  rw [genMass_apply]
  have hs_pos : 0 < s := by linarith
  exact mul_pos (div_pos (by linarith) (by positivity))
    (genAmplitude_pos hs_pos.le hp0 hp1 n)

/-- Prefactor $A_s(p) = \frac{2p - 1}{(s + 1)p - s}$ of the generalized coarse-grained curve. -/
def genA (s p : ℝ) : ℝ := (2 * p - 1) / ((s + 1) * p - s)

lemma genA_def (s p : ℝ) : genA s p = (2 * p - 1) / ((s + 1) * p - s) := by
  unfold genA; rfl

@[simp]
lemma genA_apply (s p : ℝ) : genA s p = (2 * p - 1) / ((s + 1) * p - s) := by
  unfold genA; rfl

/-- Closed-form amplitude for $s_1 = s = 1 / s_2$ when $s > 1$, $p \neq 0$, and
$p \neq s / (s + 1)$. -/
theorem genAmplitude_eq {s p : ℝ} (hs : 1 < s) (hp0 : p ≠ 0) (hp_crit : p ≠ s / (s + 1)) (n : ℕ) :
    genAmplitude s p n =
      ((2 * p - 1) / ((s + 1) * p - s)) * (1 - (s * (1 - p) / p) ^ (n + 1)) := by
  have hs1 : s + 1 ≠ 0 := by linarith
  have hden : (s + 1) * p - s ≠ 0 := by
    intro h
    apply hp_crit
    rw [eq_div_iff hs1]
    linarith
  have hr_ne : s * (1 - p) / p ≠ 1 := by
    intro h
    rw [div_eq_iff hp0] at h
    apply hden
    linarith
  rw [genAmplitude_apply, geom_sum_eq hr_ne]
  have hr_sub : s * (1 - p) / p - 1 = -(((s + 1) * p - s) / p) := by
    field_simp
    ring
  set r : ℝ := s * (1 - p) / p
  have hr_sub' : r - 1 = -(((s + 1) * p - s) / p) := hr_sub
  rw [hr_sub']
  field_simp
  ring

/-- Linear-growth amplitude at the boundedness threshold $p = s / (s + 1)$ for $s > 1$. -/
theorem genAmplitude_threshold {s : ℝ} (hs : 1 < s) (n : ℕ) :
    genAmplitude s (s / (s + 1)) n = ((s - 1) / s) * (n + 1 : ℝ) := by
  have hs0 : s ≠ 0 := by linarith
  have hs1 : s + 1 ≠ 0 := by linarith
  have hratio : s * (1 - s / (s + 1)) / (s / (s + 1)) = 1 := by
    field_simp
    ring
  have hpref : (2 * (s / (s + 1)) - 1) / (s / (s + 1)) = (s - 1) / s := by
    field_simp
    ring
  rw [genAmplitude_apply, hratio, hpref]
  simp only [one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, Nat.cast_add,
    Nat.cast_one]

/-- Normalization $\sum_{n=0}^\infty r_n = 1$ for general symmetric slopes $s_1 = s = 1 / s_2 > 1$
and $1/2 < p \le 1$ (`Appendix B`). -/
theorem hasSum_genMass {s p : ℝ} (hs : 1 < s) (hp0 : 1 / 2 < p) (hp1 : p ≤ 1) :
    HasSum (genMass s p) 1 := by
  have hs0 : 0 < s := by linarith
  have hsinv_nonneg : 0 ≤ s⁻¹ := inv_nonneg.mpr (le_of_lt hs0)
  have hsinv_lt : s⁻¹ < 1 := inv_lt_one_of_one_lt₀ hs
  by_cases hcrit : p = s / (s + 1)
  · subst hcrit
    have hrew : genMass s (s / (s + 1)) =
        fun n : ℕ ↦ ((s - 1) / s) ^ 2 * (((n : ℝ) + 1) * s⁻¹ ^ n) := by
      ext n
      rw [genMass_apply, genAmplitude_threshold hs n, inv_pow]
      field_simp
      ring
    rw [hrew]
    have hgeom : HasSum (fun n : ℕ ↦ s⁻¹ ^ n) ((1 - s⁻¹)⁻¹) :=
      hasSum_geometric_of_lt_one hsinv_nonneg hsinv_lt
    have hnorm : ‖s⁻¹‖ < 1 := by
      rw [Real.norm_of_nonneg hsinv_nonneg]
      exact hsinv_lt
    have hlin : HasSum (fun n : ℕ ↦ (n : ℝ) * s⁻¹ ^ n) (s⁻¹ / (1 - s⁻¹) ^ 2) :=
      hasSum_coe_mul_geometric_of_norm_lt_one hnorm
    have hcomb : HasSum (fun n : ℕ ↦ ((n : ℝ) + 1) * s⁻¹ ^ n)
        (s⁻¹ / (1 - s⁻¹) ^ 2 + (1 - s⁻¹)⁻¹) := by
      simpa [add_mul, one_mul] using hlin.add hgeom
    have hval : ((s - 1) / s) ^ 2 * (s⁻¹ / (1 - s⁻¹) ^ 2 + (1 - s⁻¹)⁻¹) = 1 := by
      have h1s : 1 - s⁻¹ ≠ 0 := by linarith
      field_simp
      ring
    have hres := hcomb.mul_left (((s - 1) / s) ^ 2)
    rwa [hval] at hres
  · have hp_pos : 0 < p := by linarith
    have hden : (s + 1) * p - s ≠ 0 := by
      intro h
      apply hcrit
      rw [eq_div_iff (by linarith)]
      linarith
    set C : ℝ := (s - 1) * (2 * p - 1) / ((s + 1) * p - s)
    set q : ℝ := (1 - p) / p
    have hq_nonneg : 0 ≤ q := div_nonneg (by linarith) (le_of_lt hp_pos)
    have hq_lt : q < 1 := by
      rw [div_lt_one hp_pos]
      linarith
    have hrew : genMass s p = fun n : ℕ ↦ C * (s⁻¹ ^ (n + 1) - q ^ (n + 1)) := by
      ext n
      rw [genMass_apply, genAmplitude_eq hs (ne_of_gt hp_pos) hcrit n]
      have hratio_eq : s * (1 - p) / p = s * q := by
        dsimp [q]
        ring
      have hterm : ((s - 1) / s ^ (n + 1)) * (s * (1 - p) / p) ^ (n + 1) =
          (s - 1) * q ^ (n + 1) := by
        rw [hratio_eq, mul_pow, div_mul_eq_mul_div, mul_left_comm,
          mul_div_cancel_left₀ _ (pow_ne_zero _ (ne_of_gt hs0))]
      have hsinv_pow : (s - 1) / s ^ (n + 1) = (s - 1) * s⁻¹ ^ (n + 1) := by
        rw [div_eq_mul_inv, inv_pow]
      calc
        ((s - 1) / s ^ (n + 1)) * (((2 * p - 1) / ((s + 1) * p - s)) *
            (1 - (s * (1 - p) / p) ^ (n + 1)))
          = ((2 * p - 1) / ((s + 1) * p - s)) *
              (((s - 1) / s ^ (n + 1)) -
                ((s - 1) / s ^ (n + 1)) * (s * (1 - p) / p) ^ (n + 1)) := by
            ring
        _ = ((2 * p - 1) / ((s + 1) * p - s)) *
              ((s - 1) * s⁻¹ ^ (n + 1) - (s - 1) * q ^ (n + 1)) := by
            rw [hterm, hsinv_pow]
        _ = C * (s⁻¹ ^ (n + 1) - q ^ (n + 1)) := by
            dsimp [C]
            ring
    rw [hrew]
    have hs_sum : HasSum (fun n : ℕ ↦ s⁻¹ ^ (n + 1)) (s⁻¹ * (1 - s⁻¹)⁻¹) := by
      simpa [pow_succ'] using (hasSum_geometric_of_lt_one hsinv_nonneg hsinv_lt).mul_left s⁻¹
    have hq_sum : HasSum (fun n : ℕ ↦ q ^ (n + 1)) (q * (1 - q)⁻¹) := by
      simpa [pow_succ'] using (hasSum_geometric_of_lt_one hq_nonneg hq_lt).mul_left q
    have hval : C * (s⁻¹ * (1 - s⁻¹)⁻¹ - q * (1 - q)⁻¹) = 1 := by
      have hs1_val : s⁻¹ * (1 - s⁻¹)⁻¹ = 1 / (s - 1) := by
        have h1s : 1 - s⁻¹ ≠ 0 := by linarith
        have hs1_ne : s - 1 ≠ 0 := by linarith
        field_simp
      have hq1_val : q * (1 - q)⁻¹ = (1 - p) / (2 * p - 1) := by
        dsimp [q]
        have h1q : 1 - (1 - p) / p ≠ 0 := by
          intro h
          rw [sub_eq_zero, eq_div_iff (ne_of_gt hp_pos)] at h
          linarith
        have h2p1 : 2 * p - 1 ≠ 0 := by linarith
        field_simp
        ring
      rw [hs1_val, hq1_val]
      dsimp [C]
      have hs1_ne : s - 1 ≠ 0 := by linarith
      have h2p1 : 2 * p - 1 ≠ 0 := by linarith
      field_simp
      rw [div_eq_iff (by rw [mul_comm]; exact hden)]
      ring
    have hres := (hs_sum.sub hq_sum).mul_left C
    rwa [hval] at hres

theorem tsum_genMass_eq_one {s p : ℝ} (hs : 1 < s) (hp0 : 1 / 2 < p) (hp1 : p ≤ 1) :
    ∑' n : ℕ, genMass s p n = 1 :=
  (hasSum_genMass hs hp0 hp1).tsum_eq

/-- Probability mass normalization $\sum_{n=0}^\infty r_n = 1$ for the Pelikan map ($s = 2$)
across $1/2 < p \le 1$ (`rds_arxiv.tex:412`, `Appendix A`). -/
theorem hasSum_pelikanMass {p : ℝ} (hp0 : 1 / 2 < p) (hp1 : p ≤ 1) :
    HasSum (pelikanMass p) 1 := by
  have h := hasSum_genMass (by norm_num : (1 : ℝ) < 2) hp0 hp1
  have hfun : genMass 2 p = pelikanMass p := funext (genMass_two p)
  rwa [hfun] at h

theorem tsum_pelikanMass_eq_one {p : ℝ} (hp0 : 1 / 2 < p) (hp1 : p ≤ 1) :
    ∑' n : ℕ, pelikanMass p n = 1 :=
  (hasSum_pelikanMass hp0 hp1).tsum_eq

private lemma one_sub_gen_ratio_pow_ne_zero {s p : ℝ} (hs : 1 < s) (hp0 : 1 / 2 < p)
    (hp1 : p ≤ 1) (hp_crit : p ≠ s / (s + 1)) (n : ℕ) :
    1 - (s * (1 - p) / p) ^ (n + 1) ≠ 0 := by
  have hs_pos : 0 < s := by linarith
  have hp_pos : 0 < p := by linarith
  have hr_nn : 0 ≤ s * (1 - p) / p := div_nonneg (mul_nonneg (le_of_lt hs_pos) (by linarith))
    (le_of_lt hp_pos)
  have hr_ne : s * (1 - p) / p ≠ 1 := by
    intro h
    rw [div_eq_iff (ne_of_gt hp_pos)] at h
    apply hp_crit
    rw [eq_div_iff (by linarith)]
    linarith
  intro h
  have hpow : (s * (1 - p) / p) ^ (n + 1) = 1 := by linarith
  exact hr_ne ((pow_eq_one_iff_of_nonneg hr_nn (Nat.succ_ne_zero n)).mp hpow)

/-- Recursion ratio $r_{n+1} / r_n$ for general symmetric slopes $s_1 = s = 1 / s_2 > 1$
(`rds_arxiv.tex:1185`). -/
theorem genMass_ratio {s p : ℝ} (hs : 1 < s) (hp0 : 1 / 2 < p) (hp1 : p ≤ 1)
    (hp_crit : p ≠ s / (s + 1)) (n : ℕ) :
    genMass s p (n + 1) / genMass s p n =
      (-1 + (s * (1 - p) / p) ^ (n + 2)) / (-s + s * (s * (1 - p) / p) ^ (n + 1)) := by
  have hs_pos : 0 < s := by linarith
  have hp_pos : 0 < p := by linarith
  have hden_crit : (s + 1) * p - s ≠ 0 := by
    intro h
    apply hp_crit
    rw [eq_div_iff (by linarith)]
    linarith
  have hpow_ne : 1 - (s * (1 - p) / p) ^ (n + 1) ≠ 0 :=
    one_sub_gen_ratio_pow_ne_zero hs hp0 hp1 hp_crit n
  have hsn : s ^ (n + 1) ≠ 0 := pow_ne_zero _ (ne_of_gt hs_pos)
  rw [genMass_apply, genMass_apply, genAmplitude_eq hs (ne_of_gt hp_pos) hp_crit (n + 1),
    genAmplitude_eq hs (ne_of_gt hp_pos) hp_crit n, pow_succ' s (n + 1),
    pow_succ' (s * (1 - p) / p) (n + 1)]
  have hC : ((s - 1) / s ^ (n + 1)) * ((2 * p - 1) / ((s + 1) * p - s)) ≠ 0 :=
    mul_ne_zero (div_ne_zero (by linarith) hsn) (div_ne_zero (by linarith) hden_crit)
  generalize (s * (1 - p) / p) ^ (n + 1) = u at hpow_ne ⊢
  generalize s * (1 - p) / p = r
  have h1 :
      (((s - 1) / (s * s ^ (n + 1))) * (((2 * p - 1) / ((s + 1) * p - s)) * (1 - r * u))) /
          (((s - 1) / s ^ (n + 1)) * (((2 * p - 1) / ((s + 1) * p - s)) * (1 - u))) =
        ((1 - r * u) / s) / (1 - u) := by
    rw [show ((s - 1) / (s * s ^ (n + 1))) * (((2 * p - 1) / ((s + 1) * p - s)) * (1 - r * u)) =
          (((s - 1) / s ^ (n + 1)) * ((2 * p - 1) / ((s + 1) * p - s))) * ((1 - r * u) / s) by
          ring,
      show ((s - 1) / s ^ (n + 1)) * (((2 * p - 1) / ((s + 1) * p - s)) * (1 - u)) =
          (((s - 1) / s ^ (n + 1)) * ((2 * p - 1) / ((s + 1) * p - s))) * (1 - u) by ring,
      mul_div_mul_left _ _ hC]
  rw [h1, div_div, div_eq_div_iff (mul_ne_zero (ne_of_gt hs_pos) hpow_ne)
    (fun h ↦ hpow_ne (by
      have : s * (u - 1) = 0 := by linarith
      rcases mul_eq_zero.mp this with hs0 | hu1
      · exact absurd hs0 (ne_of_gt hs_pos)
      · linarith))]
  ring

/-- Boundedness of the generalized amplitudes $a_n \le A_s(p)$ in the chaotic regime
$s / (s + 1) < p \le 1$ (`rds_arxiv.tex:660`). -/
theorem genAmplitude_le_genA {s p : ℝ} (hs : 1 < s) (hp_crit : s / (s + 1) < p) (hp1 : p ≤ 1)
    (n : ℕ) : genAmplitude s p n ≤ genA s p := by
  have hs_pos : 0 < s := by linarith
  have hs1 : 0 < s + 1 := by linarith
  have hden : 0 < (s + 1) * p - s := by
    rw [div_lt_iff₀ hs1] at hp_crit
    linarith
  have hp0 : 1 / 2 < p := by
    have hhalf : (1 : ℝ) / 2 < s / (s + 1) := by
      rw [div_lt_div_iff₀ (by norm_num) hs1]
      linarith
    linarith
  have hp_pos : 0 < p := by linarith
  rw [genAmplitude_eq hs (ne_of_gt hp_pos) (ne_of_gt hp_crit) n, genA_apply]
  have hA : 0 < (2 * p - 1) / ((s + 1) * p - s) := div_pos (by linarith) hden
  have hr : 0 ≤ (s * (1 - p) / p) ^ (n + 1) :=
    pow_nonneg (div_nonneg (mul_nonneg (le_of_lt hs_pos) (by linarith)) (le_of_lt hp_pos)) _
  nlinarith

/-- Unboundedness of the generalized amplitudes $a_n$ when $1 / 2 < p \le s / (s + 1)$
(`rds_arxiv.tex:660`). -/
theorem not_bddAbove_genAmplitude {s p : ℝ} (hs : 1 < s) (hp0 : 1 / 2 < p)
    (hp_crit : p ≤ s / (s + 1)) : ¬ BddAbove (range (genAmplitude s p)) := by
  rintro ⟨M, hM⟩
  have hamp_le : ∀ n : ℕ, genAmplitude s p n ≤ M := fun n ↦ hM ⟨n, rfl⟩
  have hs_pos : 0 < s := by linarith
  have hs1 : 0 < s + 1 := by linarith
  have hp_pos : 0 < p := by linarith
  rcases eq_or_lt_of_le hp_crit with rfl | hlt
  · have hpref : 0 < (s - 1) / s := div_pos (by linarith) hs_pos
    obtain ⟨N, hN⟩ := exists_nat_gt (max M 0 / ((s - 1) / s))
    have hle := hamp_le N
    rw [genAmplitude_threshold hs N] at hle
    have hN_lt : max M 0 < (s - 1) / s * (N : ℝ) := by
      have h := (div_lt_iff₀ hpref).mp hN
      rwa [mul_comm] at h
    have hM_lt : M < (s - 1) / s * ((N : ℝ) + 1) := by
      nlinarith [le_max_left M 0, hpref]
    linarith
  · have hden : 0 < s - (s + 1) * p := by
      rw [lt_div_iff₀ hs1] at hlt
      linarith
    set r : ℝ := s * (1 - p) / p
    have hr_gt : 1 < r := by
      rw [one_lt_div hp_pos]
      linarith
    set C : ℝ := (2 * p - 1) / (s - (s + 1) * p)
    have hC_pos : 0 < C := div_pos (by linarith) hden
    have hcr_pos : 0 < C * (r - 1) := mul_pos hC_pos (sub_pos.mpr hr_gt)
    obtain ⟨N, hN⟩ := exists_nat_gt (max M 0 / (C * (r - 1)))
    have hle := hamp_le N
    rw [genAmplitude_eq hs (ne_of_gt hp_pos) (ne_of_lt hlt) N] at hle
    have heq : ((2 * p - 1) / ((s + 1) * p - s)) * (1 - r ^ (N + 1)) = C * (r ^ (N + 1) - 1) := by
      dsimp [C]
      have hneg : (s + 1) * p - s = -(s - (s + 1) * p) := by ring
      rw [hneg, div_neg, neg_mul]
      ring
    rw [heq] at hle
    have hbern : 1 + ((N + 1 : ℕ) : ℝ) * (r - 1) ≤ r ^ (N + 1) := by
      simpa only [add_sub_cancel] using
        one_add_mul_le_pow (le_trans (by norm_num) (sub_nonneg.mpr (le_of_lt hr_gt))) (N + 1)
    push_cast at hbern
    have hN_lt : max M 0 < C * (r - 1) * (N : ℝ) := by
      have h := (div_lt_iff₀ hcr_pos).mp hN
      rwa [mul_comm] at h
    have hbound : C * (r - 1) * ((N : ℝ) + 1) ≤ C * (r ^ (N + 1) - 1) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (by linarith) (le_of_lt hC_pos)
    have hstep : C * (r - 1) * (N : ℝ) < C * (r - 1) * ((N : ℝ) + 1) :=
      mul_lt_mul_of_pos_left (lt_add_one _) hcr_pos
    have hM_lt : M < C * (r - 1) * ((N : ℝ) + 1) :=
      lt_of_le_of_lt (le_max_left M 0) (lt_trans hN_lt hstep)
    linarith

lemma genMidpoint_mem_genInterval {s : ℝ} (hs : 1 < s) (n : ℕ) :
    (s + 1) / (2 * s ^ (n + 1)) ∈ genInterval s n := by
  have hs0 : 0 < s := by linarith
  have hsn : 0 < s ^ (n + 1) := by positivity
  rw [mem_genInterval_iff, inv_pow, inv_pow]
  refine ⟨?_, ?_⟩
  · rw [le_div_iff₀ (by positivity)]
    have hmul : (s ^ (n + 1))⁻¹ * (2 * s ^ (n + 1)) = 2 := by field_simp
    linarith
  · rw [div_lt_iff₀ (by positivity)]
    have hmul : (s ^ n)⁻¹ * (2 * s ^ (n + 1)) = 2 * s := by
      rw [pow_succ']
      field_simp
    linarith

/-- Piecewise-constant invariant density
$\rho_{s, p}(x) = \sum_{n=0}^\infty a_n \mathbf{1}_{I_{s,n}}(x)$ supported on $(0, 1)$ for
general symmetric slopes $s_1 = s = 1 / s_2 > 1$ (`rds_arxiv.tex:653-656`). -/
def genDensity (s p x : ℝ) : ℝ :=
  ∑' n : ℕ, (genInterval s n).indicator (fun _ ↦ genAmplitude s p n) x

lemma genDensity_def (s p : ℝ) :
    genDensity s p =
      fun x ↦ ∑' n : ℕ, (genInterval s n).indicator (fun _ ↦ genAmplitude s p n) x := by
  unfold genDensity; rfl

lemma genDensity_eq_of_mem {s p : ℝ} (hs : 1 < s) {n : ℕ} {x : ℝ} (hx : x ∈ genInterval s n) :
    genDensity s p x = genAmplitude s p n := by
  unfold genDensity
  rw [tsum_eq_single n]
  · simp [hx]
  · intro m hmn
    have hnot : x ∉ genInterval s m :=
      Set.disjoint_left.mp (pairwise_disjoint_genInterval hs hmn.symm) hx
    simp [hnot]

lemma genDensity_eq_zero_of_notMem {s : ℝ} (hs : 1 < s) (p : ℝ) {x : ℝ}
    (hx : x ∉ Ioo (0 : ℝ) 1) : genDensity s p x = 0 := by
  unfold genDensity
  have h0 : ∀ n : ℕ, (genInterval s n).indicator (fun _ ↦ genAmplitude s p n) x = 0 :=
    fun n ↦ indicator_of_notMem (fun hmem ↦ hx (genInterval_subset_Ioo hs n hmem)) _
  simp only [h0, tsum_zero]

lemma genDensity_two (p x : ℝ) : genDensity 2 p x = pelikanDensity p x := by
  unfold genDensity pelikanDensity
  simp only [genInterval_two, genAmplitude_two]

lemma genDensity_nonneg {s p : ℝ} (hs : 0 ≤ s) (hp0 : 1 / 2 ≤ p) (hp1 : p ≤ 1) (x : ℝ) :
    0 ≤ genDensity s p x := by
  unfold genDensity
  exact tsum_nonneg fun n ↦ indicator_nonneg (fun _ _ ↦ genAmplitude_nonneg hs hp0 hp1 n) x

/-- Positivity of $\rho_{s, p}(x)$ throughout $(0, 1)$ for $s > 1$ and $1 / 2 < p \le 1$
(`rds_arxiv.tex:653-656`). -/
theorem genDensity_pos {s p : ℝ} (hs : 1 < s) (hp0 : 1 / 2 < p) (hp1 : p ≤ 1) {x : ℝ}
    (hx : x ∈ Ioo (0 : ℝ) 1) : 0 < genDensity s p x := by
  obtain ⟨n, hxn, _⟩ := mem_genInterval_of_mem_Ioo hs hx
  rw [genDensity_eq_of_mem hs hxn]
  exact genAmplitude_pos (by linarith) hp0 hp1 n

/-- Boundedness of the generalized density $\rho_{s, p}$ on $(0, 1)$ for $s > 1$ and
$s / (s + 1) < p \le 1$ (`rds_arxiv.tex:660`). -/
theorem genDensity_bddAbove_of_gt {s p : ℝ} (hs : 1 < s) (hp_crit : s / (s + 1) < p)
    (hp1 : p ≤ 1) : BddAbove (genDensity s p '' Ioo (0 : ℝ) 1) := by
  refine ⟨genA s p, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨n, hxn, _⟩ := mem_genInterval_of_mem_Ioo hs hx
  rw [genDensity_eq_of_mem hs hxn]
  exact genAmplitude_le_genA hs hp_crit hp1 n

/-- Unboundedness of $\rho_{s, p}$ near $x = 0$ for $s > 1$ and $1 / 2 < p \le s / (s + 1)$
(`rds_arxiv.tex:660`). -/
theorem not_bddAbove_genDensity {s p : ℝ} (hs : 1 < s) (hp0 : 1 / 2 < p)
    (hp_crit : p ≤ s / (s + 1)) : ¬ BddAbove (genDensity s p '' Ioo (0 : ℝ) 1) := by
  intro hbdd
  apply not_bddAbove_genAmplitude hs hp0 hp_crit
  rcases hbdd with ⟨M, hM⟩
  refine ⟨M, ?_⟩
  rintro _ ⟨n, rfl⟩
  have hmem := genMidpoint_mem_genInterval hs n
  have hle := hM ⟨(s + 1) / (2 * s ^ (n + 1)), genInterval_subset_Ioo hs n hmem, rfl⟩
  simpa [genDensity_eq_of_mem hs hmem] using hle

/-- Perron–Frobenius fixed-point invariance $(P_{s, p} \rho_{s, p})(x) = \rho_{s, p}(x)$ on
$(0, 1)$ for general symmetric integer slopes $s_1 = s = 1 / s_2 \ge 2$ and $p > 0$
(`rds_arxiv.tex:653-656`, `1182`). -/
theorem genTransferOp_genDensity {s : ℕ} (hs : 2 ≤ s) {p : ℝ} (hp0 : 0 < p) {x : ℝ}
    (hx : x ∈ Ioo (0 : ℝ) 1) :
    genTransferOp s p (genDensity (s : ℝ) p) x = genDensity (s : ℝ) p x := by
  have hs1 : (1 : ℝ) < (s : ℝ) := by exact_mod_cast (by omega : 1 < s)
  have hs_pos : (0 : ℝ) < (s : ℝ) := by linarith
  have hs_ne : (s : ℝ) ≠ 0 := ne_of_gt hs_pos
  have hp_ne : p ≠ 0 := ne_of_gt hp0
  obtain ⟨n, hxn, _⟩ := mem_genInterval_of_mem_Ioo hs1 hx
  have hsum :
      (∑ k ∈ Finset.range s, genDensity (s : ℝ) p ((x + (k : ℝ)) / (s : ℝ))) =
        genAmplitude (s : ℝ) p (n + 1) + ((s : ℝ) - 1) * genAmplitude (s : ℝ) p 0 := by
    rw [show Finset.range s = Finset.range (s - 1 + 1) by rw [Nat.sub_add_cancel (by omega)],
      Finset.sum_range_succ']
    have hzero : genDensity (s : ℝ) p ((x + ((0 : ℕ) : ℝ)) / (s : ℝ)) =
        genAmplitude (s : ℝ) p (n + 1) := by
      simp only [Nat.cast_zero, add_zero]
      exact genDensity_eq_of_mem hs1 (div_mem_genInterval_succ hs_pos hxn)
    have hrest : ∀ k ∈ Finset.range (s - 1),
        genDensity (s : ℝ) p ((x + ((k + 1 : ℕ) : ℝ)) / (s : ℝ)) =
          genAmplitude (s : ℝ) p 0 := by
      intro k hk
      have hk_lt : k < s - 1 := Finset.mem_range.mp hk
      exact genDensity_eq_of_mem hs1
        (add_nat_div_mem_genInterval_zero hs (by omega) (by omega) hx)
    rw [hzero, Finset.sum_congr rfl hrest, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      Nat.cast_sub (by omega : 1 ≤ s), Nat.cast_one]
    ring
  rw [genTransferOp_apply, hsum, genDensity_eq_of_mem hs1 hxn]
  cases n with
  | zero =>
    have hge : (s : ℝ)⁻¹ ≤ x := (genInterval_zero_iff hx).mp hxn
    rw [ite_eq_right_iff.mpr fun hlt ↦ absurd hlt (not_lt.mpr hge), add_zero,
      genAmplitude_succ_eq_add_mul (s : ℝ) p 0]
    field_simp
    ring
  | succ m =>
    have hlt : x < (s : ℝ)⁻¹ := by
      have hx2 := (mem_genInterval_iff.mp hxn).2
      have hpow : (s : ℝ)⁻¹ ^ (m + 1) ≤ (s : ℝ)⁻¹ ^ 1 :=
        pow_le_pow_of_le_one (inv_nonneg.mpr hs_pos.le) (inv_le_one_of_one_le₀ hs1.le) (by omega)
      simp only [pow_one] at hpow
      exact lt_of_lt_of_le hx2 hpow
    have hsx : (s : ℝ) * x ∈ genInterval (s : ℝ) m := mul_mem_genInterval_pred hs_pos hxn
    rw [ite_eq_left_iff.mpr fun hnot ↦ absurd hlt hnot, genDensity_eq_of_mem hs1 hsx]
    have hrel1 := genAmplitude_succ_eq_add_mul (s : ℝ) p (m + 1)
    have hrel2 := genAmplitude_succ_eq_add_mul (s : ℝ) p m
    have hsm : (s : ℝ) * (1 - p) * genAmplitude (s : ℝ) p m =
        p * (genAmplitude (s : ℝ) p (m + 1) - genAmplitude (s : ℝ) p 0) := by
      rw [hrel2]
      field_simp
      ring
    rw [hrel1, hsm]
    field_simp
    ring

/-- Critical density amplitude $\sum_{j=0}^n s^j = \frac{s^{n+1} - 1}{s - 1}$ on $I_{s, n}$ at
the intermittency threshold $p = 1 / 2$ for general symmetric slopes $s_1 = s = 1 / s_2 > 1$. -/
def genCriticalAmplitude (s : ℝ) (n : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (n + 1), s ^ j

lemma genCriticalAmplitude_def (s : ℝ) (n : ℕ) :
    genCriticalAmplitude s n = ∑ j ∈ Finset.range (n + 1), s ^ j := by
  unfold genCriticalAmplitude; rfl

@[simp]
lemma genCriticalAmplitude_apply (s : ℝ) (n : ℕ) :
    genCriticalAmplitude s n = ∑ j ∈ Finset.range (n + 1), s ^ j := by
  unfold genCriticalAmplitude; rfl

lemma genCriticalAmplitude_zero (s : ℝ) : genCriticalAmplitude s 0 = 1 := by
  simp [genCriticalAmplitude_apply]

lemma genCriticalAmplitude_succ_eq (s : ℝ) (n : ℕ) :
    genCriticalAmplitude s (n + 1) = 1 + s * genCriticalAmplitude s n := by
  rw [genCriticalAmplitude_apply, genCriticalAmplitude_apply, Finset.sum_range_succ',
    Finset.mul_sum]
  have hsum : (∑ x ∈ Finset.range (n + 1), s ^ (x + 1)) =
      ∑ x ∈ Finset.range (n + 1), s * s ^ x :=
    Finset.sum_congr rfl fun j _ ↦ pow_succ' s j
  rw [hsum, pow_zero]
  ring

lemma genCriticalAmplitude_two (n : ℕ) : genCriticalAmplitude 2 n = (2 : ℝ) ^ (n + 1) - 1 := by
  rw [genCriticalAmplitude_apply]
  have hgeom : (∑ j ∈ Finset.range (n + 1), (2 : ℝ) ^ j) * (2 - 1) = (2 : ℝ) ^ (n + 1) - 1 :=
    geom_sum_mul _ _
  linarith

theorem genCriticalAmplitude_eq {s : ℝ} (hs : s ≠ 1) (n : ℕ) :
    genCriticalAmplitude s n = (s ^ (n + 1) - 1) / (s - 1) := by
  rw [genCriticalAmplitude_apply, geom_sum_eq hs]

lemma genCriticalAmplitude_nonneg {s : ℝ} (hs : 0 ≤ s) (n : ℕ) :
    0 ≤ genCriticalAmplitude s n := by
  rw [genCriticalAmplitude_apply]
  exact Finset.sum_nonneg fun _ _ ↦ pow_nonneg hs _

/-- Critical subinterval weight $\frac{s - 1}{s^{n+1}} \sum_{j=0}^n s^j$ at $p = 1 / 2$ for
general symmetric slopes $s > 1$. -/
def genCriticalMass (s : ℝ) (n : ℕ) : ℝ :=
  ((s - 1) / s ^ (n + 1)) * genCriticalAmplitude s n

lemma genCriticalMass_def (s : ℝ) (n : ℕ) :
    genCriticalMass s n = ((s - 1) / s ^ (n + 1)) * genCriticalAmplitude s n := by
  unfold genCriticalMass; rfl

@[simp]
lemma genCriticalMass_apply (s : ℝ) (n : ℕ) :
    genCriticalMass s n = ((s - 1) / s ^ (n + 1)) * genCriticalAmplitude s n := by
  unfold genCriticalMass; rfl

lemma genCriticalMass_two (n : ℕ) :
    genCriticalMass 2 n = (2 : ℝ)⁻¹ ^ (n + 1) * ((2 : ℝ) ^ (n + 1) - 1) := by
  rw [genCriticalMass_apply, genCriticalAmplitude_two, inv_pow]
  ring

theorem genCriticalMass_eq {s : ℝ} (hs : 1 < s) (n : ℕ) :
    genCriticalMass s n = 1 - s⁻¹ ^ (n + 1) := by
  have hs0 : s ≠ 0 := by linarith
  have hs1 : s - 1 ≠ 0 := by linarith
  rw [genCriticalMass_apply, genCriticalAmplitude_eq (ne_of_gt hs) n, inv_pow]
  field_simp

/-- Critical $\sigma$-finite invariant density $\rho_{s, 1/2}(x) =
\sum_{n=0}^\infty \left(\sum_{j=0}^n s^j\right) \mathbf{1}_{I_{s,n}}(x)$ at $p = 1 / 2$
for general symmetric slopes $s_1 = s = 1 / s_2 > 1$ (`rds_arxiv.tex:656-659`). -/
def genCriticalDensity (s x : ℝ) : ℝ :=
  ∑' n : ℕ, (genInterval s n).indicator (fun _ ↦ genCriticalAmplitude s n) x

lemma genCriticalDensity_def (s : ℝ) :
    genCriticalDensity s =
      fun x ↦ ∑' n : ℕ, (genInterval s n).indicator (fun _ ↦ genCriticalAmplitude s n) x := by
  unfold genCriticalDensity; rfl

lemma genCriticalDensity_eq_of_mem {s : ℝ} (hs : 1 < s) {n : ℕ} {x : ℝ}
    (hx : x ∈ genInterval s n) : genCriticalDensity s x = genCriticalAmplitude s n := by
  unfold genCriticalDensity
  rw [tsum_eq_single n]
  · simp [hx]
  · intro m hmn
    have hnot : x ∉ genInterval s m :=
      Set.disjoint_left.mp (pairwise_disjoint_genInterval hs hmn.symm) hx
    simp [hnot]

lemma genCriticalDensity_eq_zero_of_notMem {s : ℝ} (hs : 1 < s) {x : ℝ}
    (hx : x ∉ Ioo (0 : ℝ) 1) : genCriticalDensity s x = 0 := by
  unfold genCriticalDensity
  have h0 : ∀ n : ℕ, (genInterval s n).indicator (fun _ ↦ genCriticalAmplitude s n) x = 0 :=
    fun n ↦ indicator_of_notMem (fun hmem ↦ hx (genInterval_subset_Ioo hs n hmem)) _
  simp only [h0, tsum_zero]

lemma genCriticalDensity_two (x : ℝ) : genCriticalDensity 2 x = pelikanCriticalDensity x := by
  unfold genCriticalDensity pelikanCriticalDensity
  simp only [genInterval_two, genCriticalAmplitude_two]

lemma genCriticalDensity_nonneg {s : ℝ} (hs : 0 ≤ s) (x : ℝ) :
    0 ≤ genCriticalDensity s x := by
  unfold genCriticalDensity
  exact tsum_nonneg fun n ↦ indicator_nonneg (fun _ _ ↦ genCriticalAmplitude_nonneg hs n) x

/-- Critical Perron–Frobenius invariance $(P_{s, 1/2} \rho_{s, 1/2})(x) = \rho_{s, 1/2}(x)$ on
$(0, 1)$ for general symmetric integer slopes $s_1 = s = 1 / s_2 \ge 2$
(`rds_arxiv.tex:656-659`, `1182`). -/
theorem genTransferOp_genCriticalDensity {s : ℕ} (hs : 2 ≤ s) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    genTransferOp s (1 / 2) (genCriticalDensity (s : ℝ)) x = genCriticalDensity (s : ℝ) x := by
  have hs1 : (1 : ℝ) < (s : ℝ) := by exact_mod_cast (by omega : 1 < s)
  have hs_pos : (0 : ℝ) < (s : ℝ) := by linarith
  have hs_ne : (s : ℝ) ≠ 0 := ne_of_gt hs_pos
  obtain ⟨n, hxn, _⟩ := mem_genInterval_of_mem_Ioo hs1 hx
  have hsum :
      (∑ k ∈ Finset.range s, genCriticalDensity (s : ℝ) ((x + (k : ℝ)) / (s : ℝ))) =
        genCriticalAmplitude (s : ℝ) (n + 1) + ((s : ℝ) - 1) := by
    rw [show Finset.range s = Finset.range (s - 1 + 1) by rw [Nat.sub_add_cancel (by omega)],
      Finset.sum_range_succ']
    have hzero : genCriticalDensity (s : ℝ) ((x + ((0 : ℕ) : ℝ)) / (s : ℝ)) =
        genCriticalAmplitude (s : ℝ) (n + 1) := by
      simp only [Nat.cast_zero, add_zero]
      exact genCriticalDensity_eq_of_mem hs1 (div_mem_genInterval_succ hs_pos hxn)
    have hrest : ∀ k ∈ Finset.range (s - 1),
        genCriticalDensity (s : ℝ) ((x + ((k + 1 : ℕ) : ℝ)) / (s : ℝ)) = 1 := by
      intro k hk
      have hk_lt : k < s - 1 := Finset.mem_range.mp hk
      rw [genCriticalDensity_eq_of_mem hs1
        (add_nat_div_mem_genInterval_zero hs (by omega) (by omega) hx), genCriticalAmplitude_zero]
    rw [hzero, Finset.sum_congr rfl hrest, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      Nat.cast_sub (by omega : 1 ≤ s), Nat.cast_one]
    ring
  rw [genTransferOp_apply, hsum, genCriticalDensity_eq_of_mem hs1 hxn]
  cases n with
  | zero =>
    have hge : (s : ℝ)⁻¹ ≤ x := (genInterval_zero_iff hx).mp hxn
    rw [ite_eq_right_iff.mpr fun hlt ↦ absurd hlt (not_lt.mpr hge), add_zero,
      genCriticalAmplitude_succ_eq (s : ℝ) 0, genCriticalAmplitude_zero]
    field_simp
    ring
  | succ m =>
    have hlt : x < (s : ℝ)⁻¹ := by
      have hx2 := (mem_genInterval_iff.mp hxn).2
      have hpow : (s : ℝ)⁻¹ ^ (m + 1) ≤ (s : ℝ)⁻¹ ^ 1 :=
        pow_le_pow_of_le_one (inv_nonneg.mpr hs_pos.le) (inv_le_one_of_one_le₀ hs1.le) (by omega)
      simp only [pow_one] at hpow
      exact lt_of_lt_of_le hx2 hpow
    have hsx : (s : ℝ) * x ∈ genInterval (s : ℝ) m := mul_mem_genInterval_pred hs_pos hxn
    rw [ite_eq_left_iff.mpr fun hnot ↦ absurd hlt hnot, genCriticalDensity_eq_of_mem hs1 hsx]
    have hrel1 := genCriticalAmplitude_succ_eq (s : ℝ) (m + 1)
    have hrel2 := genCriticalAmplitude_succ_eq (s : ℝ) m
    have hsm : (s : ℝ) * genCriticalAmplitude (s : ℝ) m =
        genCriticalAmplitude (s : ℝ) (m + 1) - 1 := by
      linarith
    rw [hrel1, mul_assoc, mul_comm (1 - (1 / 2 : ℝ)), ← mul_assoc, mul_comm (s : ℝ), hsm]
    field_simp
    ring

/-- Rescaled limit of the symmetric-slope invariant density at the critical transition:
$\lim_{p \to (1/2)^+} \rho_{s, p}(x) / (4p - 2) = \rho_{s, 1/2}(x)$ on $(0, 1)$ for $s > 1$
(`rds_arxiv.tex:656-659`). -/
theorem tendsto_genDensity_div_half_right {s : ℝ} (hs : 1 < s) {x : ℝ}
    (hx : x ∈ Ioo (0 : ℝ) 1) :
    Filter.Tendsto (fun p ↦ genDensity s p x / (4 * p - 2))
      (nhdsWithin (1 / 2) (Ioi (1 / 2))) (nhds (genCriticalDensity s x)) := by
  obtain ⟨n, hxn, _⟩ := mem_genInterval_of_mem_Ioo hs hx
  have heq : ∀ᶠ p in nhdsWithin (1 / 2) (Ioi (1 / 2)),
      genDensity s p x / (4 * p - 2) =
        (1 / (2 * p)) * ∑ j ∈ Finset.range (n + 1), (s * (1 - p) / p) ^ j := by
    filter_upwards [self_mem_nhdsWithin] with p hp
    have hp_half : (1 / 2 : ℝ) < p := hp
    rw [genDensity_eq_of_mem hs hxn, genAmplitude_apply]
    field (disch := linarith)
  refine Filter.Tendsto.congr' (heq.mono fun _ h ↦ h.symm) ?_
  have hcont : ContinuousAt
      (fun p : ℝ ↦ (1 / (2 * p)) * ∑ j ∈ Finset.range (n + 1), (s * (1 - p) / p) ^ j)
      (1 / 2) := by
    refine ((continuousAt_const.div (continuousAt_id.const_mul 2) (by norm_num)).mul ?_)
    have hsum_cont : ∀ m : ℕ, ContinuousAt
        (fun p : ℝ ↦ ∑ j ∈ Finset.range m, (s * (1 - p) / p) ^ j) (1 / 2) := by
      intro m
      induction m with
      | zero => simp [continuousAt_const]
      | succ m ih =>
        simp_rw [Finset.sum_range_succ]
        exact ih.add ((((continuousAt_const.sub continuousAt_id).const_mul s).div continuousAt_id
          (by norm_num)).pow m)
    exact hsum_cont (n + 1)
  have hval : (1 / (2 * (1 / 2 : ℝ))) *
      ∑ j ∈ Finset.range (n + 1), (s * (1 - (1 / 2 : ℝ)) / (1 / 2 : ℝ)) ^ j =
      genCriticalDensity s x := by
    rw [genCriticalDensity_eq_of_mem hs hxn, genCriticalAmplitude_apply]
    have hratio : s * (1 - (1 / 2 : ℝ)) / (1 / 2 : ℝ) = s := by ring
    rw [hratio, show (1 : ℝ) / (2 * (1 / 2)) = 1 by norm_num, one_mul]
  rw [← hval]
  exact hcont.tendsto.mono_left nhdsWithin_le_nhds

/-- Non-normalizability of the critical invariant density at $p = 1 / 2$ for general symmetric
slopes $s > 1$: the subinterval weights $1 - s^{-(n+1)}$ tend to $1 \neq 0$, hence fail to be
summable (`rds_arxiv.tex:656-659`). -/
theorem not_summable_genCriticalMass {s : ℝ} (hs : 1 < s) : ¬ Summable (genCriticalMass s) := by
  intro hsum
  have htend := hsum.tendsto_atTop_zero
  have hrew : genCriticalMass s = fun n : ℕ ↦ 1 - s⁻¹ ^ (n + 1) :=
    funext (genCriticalMass_eq hs)
  rw [hrew] at htend
  have hs_pos : 0 < s := by linarith
  have hgeom : Filter.Tendsto (fun n : ℕ ↦ s⁻¹ ^ (n + 1)) Filter.atTop (nhds 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr hs_pos.le)
      (inv_lt_one_of_one_lt₀ hs)).comp (Filter.tendsto_add_atTop_nat 1)
  have hlim1 : Filter.Tendsto (fun n : ℕ ↦ 1 - s⁻¹ ^ (n + 1)) Filter.atTop (nhds 1) := by
    simpa using tendsto_const_nhds.sub hgeom
  have h01 : (0 : ℝ) = 1 := tendsto_nhds_unique htend hlim1
  norm_num at h01

/-- Unboundedness of the general critical invariant density $\rho_{s, 1/2}$ near $x = 0$ for
$s > 1$ (`rds_arxiv.tex:656-659`). -/
theorem not_bddAbove_genCriticalDensity {s : ℝ} (hs : 1 < s) :
    ¬ BddAbove (genCriticalDensity s '' Ioo (0 : ℝ) 1) := by
  rintro ⟨M, hM⟩
  obtain ⟨n, hn⟩ := exists_nat_gt M
  have hmem := genMidpoint_mem_genInterval hs n
  have hle : genCriticalDensity s ((s + 1) / (2 * s ^ (n + 1))) ≤ M :=
    hM ⟨(s + 1) / (2 * s ^ (n + 1)), genInterval_subset_Ioo hs n hmem, rfl⟩
  rw [genCriticalDensity_eq_of_mem hs hmem, genCriticalAmplitude_apply] at hle
  have hge : ((n : ℝ) + 1) ≤ ∑ j ∈ Finset.range (n + 1), s ^ j := by
    calc
      (n : ℝ) + 1 = ∑ _j ∈ Finset.range (n + 1), (1 : ℝ) := by
        simp [Finset.sum_const, Finset.card_range]
      _ ≤ ∑ j ∈ Finset.range (n + 1), s ^ j :=
        Finset.sum_le_sum fun j _ ↦ one_le_pow₀ hs.le
  linarith

end

end Papers.arxiv_2308_09269
