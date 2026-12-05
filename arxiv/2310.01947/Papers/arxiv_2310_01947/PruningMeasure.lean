module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Henna Koivusalo, Jason Levesley, Benjamin Ward, Xintian Zhang, "The dimension of the set of
psi-badly approximable points in all ambient dimensions; on a question of Beresnevich and Velani",
arXiv:2310.01947 (v1), https://arxiv.org/abs/2310.01947. Original paper copyright (c) 2023 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2310_01947.DelayedPruning
public import Papers.arxiv_2310_01947.StageRemovalBound

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Lebesgue Measure Bounds for the Delayed-Pruning Cantor Set $\mathcal{C}^\tau(N)$

Lebesgue measure lower bounds for $\mathcal{C}^\tau(N)$ and its intersection with every surviving
grid cube $I \in \mathcal{S}_{\ell(n)}$, uniform surviving-cube density, surviving-cube inclusion
inside open balls, and concrete $d = 2$ counterexamples refuting the literal factor `3` in Lemma 4
and the universal-$\varepsilon_N$ claim in Remark 5 of `arXiv:2310.01947v1`.

## Main declarations

- `Papers.«arxiv-2310.01947».volume_stageRemoved_le`,
  `Papers.«arxiv-2310.01947».pruningErrorSeries`,
  `Papers.«arxiv-2310.01947».summable_pruningErrorTerm`,
  `Papers.«arxiv-2310.01947».pruningErrorSeries_le`,
  `Papers.«arxiv-2310.01947».tendsto_pruningErrorSeries_zero`: per-stage removed-volume bound and
  error series $\sum_{n=1}^{\infty} N^{(n - \ell(n))(d+1)/d}$.
- `Papers.«arxiv-2310.01947».volume_prunedCantorSet_ge`,
  `Papers.«arxiv-2310.01947».exists_volume_prunedCantorSet_ge`: exact Lemma 3 quantitative
  ($1 - 3 t^{-d} \sum_n N^{(n - \ell(n))(d+1)/d}$) and asymptotic lower bounds on
  $\lambda_d(\mathcal{C}^\tau(N))$.
- `Papers.«arxiv-2310.01947».cubePruningError`,
  `Papers.«arxiv-2310.01947».cubePruningError_le_uniform`,
  `Papers.«arxiv-2310.01947».volume_inter_prunedCantorSet_ge`: Lemma 4 lower bound on
  $\lambda_d(I \cap \mathcal{C}^\tau(N))$ for every surviving cube $I \in \mathcal{S}_{\ell(n)}$.
- `Papers.«arxiv-2310.01947».exists_uniform_survivingCube_density`,
  `Papers.«arxiv-2310.01947».exists_survivingCube_one_subset_ball`: Remark 5 uniform surviving-cube
  density and level-$\ell(1)$ surviving cube inside any open ball in $[0, 1]^d$.
- `Papers.«arxiv-2310.01947».measure_cC_cubes_factor_three_counterexample`,
  `Papers.«arxiv-2310.01947».remark_uniform_error_counterexample`: concrete `d = 2` diagonal
  counterexamples refuting the leading constant `3` in Lemma 4 and the universal-$\varepsilon_N$
  claim in Remark 5 of `arXiv:2310.01947v1`.

## Source correspondence

`compiler.tex` (`arXiv:2310.01947v1`), Subsection
`\label{cC(N)_measure}` (lines 634–726): Lemma 3 (`\label{measure_cC}`, lines 637–670), Lemma 4
(`\label{measure_cC_cubes}`, lines 674–726), and Remark 5 (line 680).

## Formalization notes

In `compiler.tex` (`arXiv:2310.01947v1`), Lemma 3's quantitative
bound (line 644) holds verbatim under $N = M^d$ via the sharper rational-pair per-stage estimate
`volume_stageRemoved_exact_le` in `StageRemovalBound.lean` (summed in `volume_prunedCantorSet_ge`),
even though Lemma 3's proof (lines 654–663) uses factor `3` and omits $t^d$ from $\# C_n$. By
contrast, Lemma 4's literal factor `3` (lines 677 and 705–724) and Remark 5's claim that Lemma 3's
error $\varepsilon_N$ dominates Lemma 4's cube error uniformly across surviving cubes (lines
680–681) fail on diagonal hyperplanes under the sup-norm metric;
`measure_cC_cubes_factor_three_counterexample` and `remark_uniform_error_counterexample` refute
both at $d = 2, t = 2, M = 2, u = 4, \tau = 2, n = 1$, while `volume_inter_prunedCantorSet_ge`
establishes Lemma 4 with the rigorous factor `5 * d + 1`.
-/

@[expose] public section

namespace Papers.arxiv_2310_01947

open Filter Finset MeasureTheory Metric Set
open scoped ENNReal Topology

/-! ### 1. Subcube Removal Counts and Per-Stage Measure Bounds -/

section SubcubeRemovalCounts

private lemma unitCube_volume (d : ℕ) : volume (Icc (0 : Fin d → ℝ) 1) = 1 := by
  rw [Real.volume_Icc_pi]; simp

private lemma rpow_nat_pow_eq_rpow {d M : ℕ} (hd : 1 ≤ d) (hM : 1 ≤ M) (x : ℝ) :
    ((M ^ d : ℕ) : ℝ) ^ (x * ((d : ℝ) + 1) / (d : ℝ)) = (M : ℝ) ^ (x * ((d : ℝ) + 1)) := by
  have hdR : (0 : ℝ) < d := Nat.cast_pos.2 hd
  have hMR : (0 : ℝ) < M := Nat.cast_pos.2 hM
  rw [Nat.cast_pow, ← Real.rpow_natCast (M : ℝ) d, ← Real.rpow_mul hMR.le]
  congr 1; field_simp [hdR.ne']

private lemma rpow_nat_pow_sub_eq_inv_pow {d M j m : ℕ} (hd : 1 ≤ d) (hM : 1 ≤ M) (hjm : j ≤ m) :
    ((M ^ d : ℕ) : ℝ) ^ (((j : ℝ) - (m : ℝ)) * ((d : ℝ) + 1) / (d : ℝ)) =
      ((M ^ ((m - j) * (d + 1)) : ℕ) : ℝ)⁻¹ := by
  have hMR : (0 : ℝ) < M := Nat.cast_pos.2 hM
  rw [rpow_nat_pow_eq_rpow hd hM]
  have hexp : ((j : ℝ) - (m : ℝ)) * ((d : ℝ) + 1) = -(((m - j) * (d + 1) : ℕ) : ℝ) := by
    rw [Nat.cast_mul, Nat.cast_sub hjm, Nat.cast_add, Nat.cast_one]; ring
  rw [hexp, Real.rpow_neg hMR.le, Real.rpow_natCast, Nat.cast_pow]

private lemma card_subcubes_inter_any_thickenedHyperplane_le {d t M k j m : ℕ}
    (hd : 1 ≤ d) (ht : 0 < t) (ht_fac : d.factorial < t ^ d) (hM : 1 ≤ M)
    (hkj : k ≤ j) (hjm : j ≤ m) (idx : Fin d → Fin (gridCount d t M j))
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ ≤ gridSide d t M m) :
    ((by
        classical
        exact ((subcubes t M j m idx).filter fun idx' ↦
          ∃ idx₀ : Fin d → Fin (gridCount d t M k),
            (gridCube t M m idx' ∩ thickenedHyperplane t M k idx₀ δ).Nonempty) :
          Finset (Fin d → Fin (gridCount d t M m)))).card ≤
      (5 * d + 1) * (M ^ ((m - j) * (d + 1))) ^ (d - 1) := by
  classical
  let pidx := parentIdx t M k j hM hkj idx
  obtain ⟨hH_ne, _, _, _, _⟩ := exists_hyperplane_cubeAffineSpan hd ht ht_fac hM k pidx
  let H := cubeAffineSpan t M k pidx
  let F_same : Finset (Fin d → Fin (gridCount d t M m)) :=
    (subcubes t M j m idx).filter fun idx' ↦ ∃ x ∈ gridCube t M m idx', ∃ a ∈ H, dist x a ≤ δ
  have hsub : ((subcubes t M j m idx).filter fun idx' ↦
        ∃ idx₀ : Fin d → Fin (gridCount d t M k),
          (gridCube t M m idx' ∩ thickenedHyperplane t M k idx₀ δ).Nonempty) ⊆
      F_same ∪ boundarySubcubes t M j m idx := by
    intro idx' hmem
    rcases Finset.mem_filter.1 hmem with ⟨hidx'_sub, idx₀, x, hx_cube, hx_thick⟩
    by_cases hEq : idx₀ = pidx
    · rw [hEq] at hx_thick
      have hx_aff := thickenedHyperplane_subset_thickenedAffine
        (cubeHyperplaneSet_subset_cubeAffineSpan t M k pidx) hx_thick
      exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hidx'_sub, x, hx_cube, hx_aff.2⟩)
    · exact Finset.mem_union_right _
        (mem_boundarySubcubes_of_subset_inter_ne ht hM hkj hjm (mem_subcubes_parentIdx hM hkj idx)
          hidx'_sub hEq ⟨x, hx_cube, thickenedHyperplane_subset_gridCube t M k idx₀ δ hx_thick⟩)
  calc _ ≤ (F_same ∪ boundarySubcubes t M j m idx).card := Finset.card_le_card hsub
    _ ≤ F_same.card + (boundarySubcubes t M j m idx).card := Finset.card_union_le _ _
    _ ≤ (3 * d + 1) * (M ^ ((m - j) * (d + 1))) ^ (d - 1) +
        2 * d * (M ^ ((m - j) * (d + 1))) ^ (d - 1) :=
        Nat.add_le_add (card_subcubes_inter_thickenedAffine_le hd ht hM hjm idx hH_ne hδ0 hδ)
          (card_boundarySubcubes_le hM hjm idx)
    _ = (5 * d + 1) * (M ^ ((m - j) * (d + 1))) ^ (d - 1) := by ring

private lemma volume_removedSubcubes_le {d t M k j m : ℕ}
    (hd : 1 ≤ d) (ht : 0 < t) (ht_fac : d.factorial < t ^ d) (hM : 1 ≤ M)
    (hkj : k ≤ j) (hjm : j ≤ m) (idx : Fin d → Fin (gridCount d t M j))
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ ≤ gridSide d t M m) :
    volume (⋃ (idx' ∈ subcubes t M j m idx)
      (_ : ∃ idx₀ : Fin d → Fin (gridCount d t M k),
        (gridCube t M m idx' ∩ thickenedHyperplane t M k idx₀ δ).Nonempty),
      gridCube t M m idx') ≤
      ENNReal.ofReal ((5 * d + 1 : ℝ) *
        ((M ^ d : ℕ) : ℝ) ^ (((j : ℝ) - (m : ℝ)) * ((d : ℝ) + 1) / (d : ℝ))) *
      volume (gridCube t M j idx) := by
  classical
  let F : Finset (Fin d → Fin (gridCount d t M m)) :=
    (subcubes t M j m idx).filter fun idx' ↦
      ∃ idx₀ : Fin d → Fin (gridCount d t M k),
        (gridCube t M m idx' ∩ thickenedHyperplane t M k idx₀ δ).Nonempty
  have hUnion : (⋃ (idx' ∈ subcubes t M j m idx)
      (_ : ∃ idx₀ : Fin d → Fin (gridCount d t M k),
        (gridCube t M m idx' ∩ thickenedHyperplane t M k idx₀ δ).Nonempty),
      gridCube t M m idx') = ⋃ idx' ∈ F, gridCube t M m idx' := by
    ext x; simp only [mem_iUnion, exists_prop, Finset.mem_filter, F]
    exact ⟨fun ⟨i, hi, h, hx⟩ ↦ ⟨i, ⟨hi, h⟩, hx⟩, fun ⟨i, ⟨hi, h⟩, hx⟩ ↦ ⟨i, hi, h, hx⟩⟩
  rw [hUnion, volume_biUnion_gridCube]
  set K : ℕ := M ^ ((m - j) * (d + 1))
  have hKreal : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.2 (pow_pos hM _)
  have hcard_le : (F.card : ℝ≥0∞) ≤ ENNReal.ofReal ((5 * d + 1 : ℝ) * (K : ℝ) ^ (d - 1)) := by
    have hnat : (F.card : ℝ) ≤ (5 * d + 1 : ℝ) * (K : ℝ) ^ (d - 1) := by
      exact_mod_cast card_subcubes_inter_any_thickenedHyperplane_le hd ht ht_fac hM hkj hjm idx
        hδ0 hδ
    rw [← ENNReal.ofReal_natCast]; exact ENNReal.ofReal_le_ofReal hnat
  have hvol_eq : ((5 * d + 1 : ℝ) * (K : ℝ) ^ (d - 1)) * (gridSide d t M m) ^ d =
      ((5 * d + 1 : ℝ) * (K : ℝ)⁻¹) * (gridSide d t M j) ^ d := by
    rw [show gridSide d t M j = (K : ℝ) * gridSide d t M m from
      by simpa [K] using gridSide_eq_mul_of_le (d := d) (t := t) hM hjm, mul_pow]
    have hKd : (K : ℝ) ^ d = (K : ℝ) ^ (d - 1) * (K : ℝ) := by
      conv_lhs => rw [(Nat.sub_add_cancel hd).symm, pow_succ]
    rw [hKd]; field_simp [hKreal.ne']
  calc (F.card : ℝ≥0∞) * ENNReal.ofReal ((gridSide d t M m) ^ d)
      ≤ ENNReal.ofReal ((5 * d + 1 : ℝ) * (K : ℝ) ^ (d - 1)) *
          ENNReal.ofReal ((gridSide d t M m) ^ d) := by gcongr
    _ = ENNReal.ofReal (((5 * d + 1 : ℝ) * (K : ℝ) ^ (d - 1)) * (gridSide d t M m) ^ d) := by
          rw [← ENNReal.ofReal_mul (by positivity)]
    _ = ENNReal.ofReal ((5 * d + 1 : ℝ) * (K : ℝ)⁻¹) * ENNReal.ofReal ((gridSide d t M j) ^ d) :=
          by rw [hvol_eq, ENNReal.ofReal_mul (by positivity)]
    _ = ENNReal.ofReal ((5 * d + 1 : ℝ) *
          ((M ^ d : ℕ) : ℝ) ^ (((j : ℝ) - (m : ℝ)) * ((d : ℝ) + 1) / (d : ℝ))) *
          volume (gridCube t M j idx) := by
          rw [← volume_gridCube_eq_pow, rpow_nat_pow_sub_eq_inv_pow hd hM hjm]

/-- Per-stage Lebesgue measure upper bound on the union of all level-$\ell(n)$ grid cubes
intersecting any $\delta(n)$-thickened level-$n$ hyperplane. -/
theorem volume_stageRemoved_le {d t M u : ℕ} {τ : ℝ}
    (hd : 1 ≤ d) (ht : 0 < t) (ht_fac : d.factorial < t ^ d) (hM : 2 ≤ M)
    (hu : 3 < u) (hτ : (d : ℝ)⁻¹ < τ) {n : ℕ} (hn : 1 ≤ n) :
    volume (⋃ (idx' : Fin d → Fin (gridCount d t M (pruningLayer d u τ n)))
      (_ : ∃ idx₀ : Fin d → Fin (gridCount d t M n),
        (gridCube t M (pruningLayer d u τ n) idx' ∩
          thickenedHyperplane t M n idx₀ (pruningDelta t (M ^ d) u τ n)).Nonempty),
      gridCube t M (pruningLayer d u τ n) idx') ≤
      ENNReal.ofReal ((5 * d + 1 : ℝ) *
        ((M ^ d : ℕ) : ℝ) ^
          (((n : ℝ) - (pruningLayer d u τ n : ℝ)) * ((d : ℝ) + 1) / (d : ℝ))) := by
  have hM1 : 1 ≤ M := by omega
  have hτ1 : 0 ≤ 1 + τ := by linarith [lt_trans (inv_pos.2 (Nat.cast_pos.2 hd)) hτ]
  have hn_le : n ≤ pruningLayer d u τ n :=
    le_trans (Nat.le_add_right n 3) (add_three_le_pruningLayer hd hu hτ hn)
  have hδ0 : 0 ≤ pruningDelta t (M ^ d) u τ n := (pruningDelta_pos ht (pow_pos hM1 d) u τ n).le
  have hδ := pruningDelta_le_gridSide (t := t) (u := u) hd hM1 hτ1 hn
  have hcov : (⋃ (idx' : Fin d → Fin (gridCount d t M (pruningLayer d u τ n)))
      (_ : ∃ idx₀ : Fin d → Fin (gridCount d t M n),
        (gridCube t M (pruningLayer d u τ n) idx' ∩
          thickenedHyperplane t M n idx₀ (pruningDelta t (M ^ d) u τ n)).Nonempty),
      gridCube t M (pruningLayer d u τ n) idx') ⊆
      ⋃ pidx : Fin d → Fin (gridCount d t M n),
        ⋃ (idx' ∈ subcubes t M n (pruningLayer d u τ n) pidx)
          (_ : ∃ idx₀ : Fin d → Fin (gridCount d t M n),
            (gridCube t M (pruningLayer d u τ n) idx' ∩
              thickenedHyperplane t M n idx₀ (pruningDelta t (M ^ d) u τ n)).Nonempty),
          gridCube t M (pruningLayer d u τ n) idx' := by
    intro x hx; simp only [mem_iUnion, exists_prop] at hx ⊢
    obtain ⟨idx', hex, hx_cube⟩ := hx
    exact ⟨parentIdx t M n (pruningLayer d u τ n) hM1 hn_le idx', idx',
      mem_subcubes_parentIdx hM1 hn_le idx', hex, hx_cube⟩
  set C : ℝ≥0∞ := ENNReal.ofReal ((5 * d + 1 : ℝ) *
    ((M ^ d : ℕ) : ℝ) ^ (((n : ℝ) - (pruningLayer d u τ n : ℝ)) * ((d : ℝ) + 1) / (d : ℝ)))
  have hsum_vol : ∑ pidx : Fin d → Fin (gridCount d t M n), volume (gridCube t M n pidx) = 1 := by
    have hbi := volume_inter_biUnion_gridCube t M n univ
      (Finset.univ : Finset (Fin d → Fin (gridCount d t M n)))
    simp only [univ_inter, Finset.mem_univ, iUnion_true] at hbi
    rw [← hbi, iUnion_gridCube_eq_unitCube ht hM1 n, unitCube_volume]
  calc _ ≤ _ := measure_mono hcov
    _ ≤ ∑ pidx : Fin d → Fin (gridCount d t M n), _ := measure_iUnion_fintype_le _ _
    _ ≤ ∑ pidx : Fin d → Fin (gridCount d t M n), C * volume (gridCube t M n pidx) :=
          Finset.sum_le_sum fun pidx _ ↦
            volume_removedSubcubes_le hd ht ht_fac hM1 le_rfl hn_le pidx hδ0 hδ
    _ = C * ∑ pidx : Fin d → Fin (gridCount d t M n), volume (gridCube t M n pidx) :=
          (Finset.mul_sum _ _ _).symm
    _ = C := by rw [hsum_vol, mul_one]

end SubcubeRemovalCounts

/-! ### 2. Error Series and Lemma 3 ($\lambda_d(\mathcal{C}^\tau(N))$) -/

section PruningErrorAndLemma3

/-- Tail series $\sum_{n=1}^{\infty} N^{(n - \ell(n))(d+1)/d}$ governing the total measure removed
in constructing $\mathcal{C}^\tau(N)$. -/
noncomputable def pruningErrorSeries (d M u : ℕ) (τ : ℝ) : ℝ :=
  ∑' n : ℕ, ((M ^ d : ℕ) : ℝ) ^
    ((((n + 1 : ℕ) : ℝ) - (pruningLayer d u τ (n + 1) : ℝ)) * ((d : ℝ) + 1) / (d : ℝ))

/-- Explicit unfolding formula for `pruningErrorSeries`. -/
theorem pruningErrorSeries_def (d M u : ℕ) (τ : ℝ) :
    pruningErrorSeries d M u τ =
      ∑' n : ℕ, ((M ^ d : ℕ) : ℝ) ^
        ((((n + 1 : ℕ) : ℝ) - (pruningLayer d u τ (n + 1) : ℝ)) * ((d : ℝ) + 1) / (d : ℝ)) :=
  rfl

/-- Nonnegativity of `pruningErrorSeries`. -/
theorem pruningErrorSeries_nonneg (d M u : ℕ) (τ : ℝ) : 0 ≤ pruningErrorSeries d M u τ :=
  tsum_nonneg fun _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _

private lemma pruningRatio_two_rpow_lt_one {d : ℕ} {τ : ℝ} (hd : 1 ≤ d) (hτ : (d : ℝ)⁻¹ < τ) :
    (2 : ℝ) ^ (-(((1 + τ) * (d : ℝ) / ((d : ℝ) + 1) - 1) * ((d : ℝ) + 1))) < 1 := by
  have hρ : 0 < (1 + τ) * (d : ℝ) / ((d : ℝ) + 1) - 1 := sub_pos.2 (one_lt_pruningRatio hd hτ)
  have hd1 : (0 : ℝ) < (d : ℝ) + 1 := by positivity
  exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by nlinarith)

private lemma pruningErrorTerm_le_geom {d M u : ℕ} {τ : ℝ}
    (hd : 1 ≤ d) (hM : 2 ≤ M) (hu : 3 < u) (hτ : (d : ℝ)⁻¹ < τ) (n : ℕ) :
    ((M ^ d : ℕ) : ℝ) ^
      ((((n + 1 : ℕ) : ℝ) - (pruningLayer d u τ (n + 1) : ℝ)) * ((d : ℝ) + 1) / (d : ℝ)) ≤
      (M : ℝ)⁻¹ *
        ((2 : ℝ) ^ (-(((1 + τ) * (d : ℝ) / ((d : ℝ) + 1) - 1) * ((d : ℝ) + 1)))) ^ n := by
  have hM1 : 1 ≤ M := by omega
  have hMpos : (0 : ℝ) < (M : ℝ) := by positivity
  set ρ : ℝ := (1 + τ) * (d : ℝ) / ((d : ℝ) + 1) - 1
  have hρ : 0 < ρ := sub_pos.2 (one_lt_pruningRatio hd hτ)
  have hlin := pruningLayer_sub_self_linear hd hu hτ (Nat.succ_pos n)
  have hd1_ge : (2 : ℝ) ≤ (d : ℝ) + 1 := by
    have : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have hexp_le : (((n + 1 : ℕ) : ℝ) - (pruningLayer d u τ (n + 1) : ℝ)) * ((d : ℝ) + 1) ≤
      (-1) + (n : ℝ) * (-(ρ * ((d : ℝ) + 1))) := by
    have hmul : (((n + 1 : ℕ) : ℝ) - (pruningLayer d u τ (n + 1) : ℝ)) * ((d : ℝ) + 1) ≤
        -(((n + 1 : ℕ) : ℝ) * ρ + 2) * ((d : ℝ) + 1) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    push_cast at hmul ⊢; nlinarith
  rw [rpow_nat_pow_eq_rpow hd hM1]
  have hstep2 : (M : ℝ) ^ ((-1 : ℝ) + (n : ℝ) * (-(ρ * ((d : ℝ) + 1)))) =
      (M : ℝ)⁻¹ * ((M : ℝ) ^ (-(ρ * ((d : ℝ) + 1)))) ^ n := by
    rw [Real.rpow_add hMpos, Real.rpow_neg_one, mul_comm (n : ℝ), Real.rpow_mul hMpos.le,
      Real.rpow_natCast]
  have hbase : (M : ℝ) ^ (-(ρ * ((d : ℝ) + 1))) ≤ (2 : ℝ) ^ (-(ρ * ((d : ℝ) + 1))) :=
    Real.rpow_le_rpow_of_nonpos (by norm_num) (by exact_mod_cast hM) (by nlinarith)
  calc _ ≤ (M : ℝ) ^ ((-1 : ℝ) + (n : ℝ) * (-(ρ * ((d : ℝ) + 1)))) :=
          Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hM1) hexp_le
    _ = (M : ℝ)⁻¹ * ((M : ℝ) ^ (-(ρ * ((d : ℝ) + 1)))) ^ n := hstep2
    _ ≤ (M : ℝ)⁻¹ * ((2 : ℝ) ^ (-(ρ * ((d : ℝ) + 1)))) ^ n :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.rpow_nonneg hMpos.le _) hbase n)
            (inv_nonneg.2 hMpos.le)

/-- Summability of the terms defining `pruningErrorSeries`. -/
theorem summable_pruningErrorTerm {d M u : ℕ} {τ : ℝ}
    (hd : 1 ≤ d) (hM : 2 ≤ M) (hu : 3 < u) (hτ : (d : ℝ)⁻¹ < τ) :
    Summable fun n : ℕ ↦ ((M ^ d : ℕ) : ℝ) ^
      ((((n + 1 : ℕ) : ℝ) - (pruningLayer d u τ (n + 1) : ℝ)) * ((d : ℝ) + 1) / (d : ℝ)) :=
  Summable.of_nonneg_of_le (fun _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _)
    (pruningErrorTerm_le_geom hd hM hu hτ)
    ((summable_geometric_of_lt_one (Real.rpow_nonneg (by norm_num) _)
      (pruningRatio_two_rpow_lt_one hd hτ)).mul_left _)

/-- Explicit `O(M⁻¹)` upper bound on `pruningErrorSeries` uniform in `M ≥ 2`. -/
theorem pruningErrorSeries_le {d M u : ℕ} {τ : ℝ}
    (hd : 1 ≤ d) (hM : 2 ≤ M) (hu : 3 < u) (hτ : (d : ℝ)⁻¹ < τ) :
    pruningErrorSeries d M u τ ≤
      (M : ℝ)⁻¹ *
        (1 - (2 : ℝ) ^ (-(((1 + τ) * (d : ℝ) / ((d : ℝ) + 1) - 1) * ((d : ℝ) + 1))))⁻¹ := by
  set r : ℝ := (2 : ℝ) ^ (-(((1 + τ) * (d : ℝ) / ((d : ℝ) + 1) - 1) * ((d : ℝ) + 1)))
  have hr0 : 0 ≤ r := Real.rpow_nonneg (by norm_num) _
  have hr1 : r < 1 := pruningRatio_two_rpow_lt_one hd hτ
  rw [pruningErrorSeries_def]
  calc _ ≤ ∑' n : ℕ, (M : ℝ)⁻¹ * r ^ n :=
          (summable_pruningErrorTerm hd hM hu hτ).tsum_le_tsum
            (pruningErrorTerm_le_geom hd hM hu hτ)
            ((summable_geometric_of_lt_one hr0 hr1).mul_left _)
    _ = (M : ℝ)⁻¹ * (1 - r)⁻¹ := by rw [tsum_mul_left, tsum_geometric_of_lt_one hr0 hr1]

/-- Decay `pruningErrorSeries d M u τ → 0` as `M → ∞`. -/
theorem tendsto_pruningErrorSeries_zero {d u : ℕ} {τ : ℝ}
    (hd : 1 ≤ d) (hu : 3 < u) (hτ : (d : ℝ)⁻¹ < τ) :
    Tendsto (fun M : ℕ ↦ pruningErrorSeries d M u τ) atTop (𝓝 0) := by
  set C : ℝ := (1 - (2 : ℝ) ^ (-(((1 + τ) * (d : ℝ) / ((d : ℝ) + 1) - 1) * ((d : ℝ) + 1))))⁻¹
  have hlim : Tendsto (fun M : ℕ ↦ (M : ℝ)⁻¹ * C) atTop (𝓝 0) := by
    simpa [zero_mul] using (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).mul_const C
  refine squeeze_zero' (Eventually.of_forall fun M ↦ pruningErrorSeries_nonneg d M u τ) ?_ hlim
  filter_upwards [eventually_ge_atTop 2] with M hM
  exact pruningErrorSeries_le hd hM hu hτ

private lemma volume_inter_ge_of_sdiff_subset_le {d : ℕ} {A B R : Set (Fin d → ℝ)}
    {E : ℝ} (hE0 : 0 ≤ E) (hA_fin : volume A ≠ ⊤) (hsub : A \ B ⊆ R)
    (hR : volume R ≤ ENNReal.ofReal E * volume A) :
    ENNReal.ofReal (1 - E) * volume A ≤ volume (A ∩ B) := by
  by_cases hE1 : 1 ≤ E
  · simp [ENNReal.ofReal_eq_zero.2 (show 1 - E ≤ 0 by linarith)]
  · have hcov : A ⊆ (A ∩ B) ∪ R := fun x hx ↦ by
      by_cases hxB : x ∈ B
      · exact Or.inl ⟨hx, hxB⟩
      · exact Or.inr (hsub ⟨hx, hxB⟩)
    have hsum : ENNReal.ofReal (1 - E) * volume A + ENNReal.ofReal E * volume A ≤
        volume (A ∩ B) + ENNReal.ofReal E * volume A := by
      calc _ = ENNReal.ofReal ((1 - E) + E) * volume A := by
              rw [← add_mul, ← ENNReal.ofReal_add (by linarith) hE0]
        _ = volume A := by simp
        _ ≤ volume (A ∩ B) + volume R := (measure_mono hcov).trans (measure_union_le _ _)
        _ ≤ volume (A ∩ B) + ENNReal.ofReal E * volume A := by gcongr
    exact ENNReal.le_of_add_le_add_right (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hA_fin) hsum

private lemma unitCube_sdiff_prunedCantorSet_subset {d t M u : ℕ} {τ : ℝ}
    (hd : 1 ≤ d) (ht : 0 < t) (hM : 1 ≤ M) (hu : 3 < u) (hτ : (d : ℝ)⁻¹ < τ) :
    Icc (0 : Fin d → ℝ) 1 \ prunedCantorSet d t M u τ ⊆
      ⋃ n : ℕ, ⋃ (idx' : Fin d → Fin (gridCount d t M (pruningLayer d u τ (n + 1))))
        (_ : ∃ idx₀ : Fin d → Fin (gridCount d t M (n + 1)),
          (gridCube t M (pruningLayer d u τ (n + 1)) idx' ∩
            thickenedHyperplane t M (n + 1) idx₀ (pruningDelta t (M ^ d) u τ (n + 1))).Nonempty),
        gridCube t M (pruningLayer d u τ (n + 1)) idx' := by
  rintro x ⟨hx_unit, hx_notC⟩
  by_contra hx_notR
  have hstep : ∀ m : ℕ, ∃ idx ∈ survivingCubes d t M u τ m,
      x ∈ gridCube t M (pruningLayer d u τ m) idx := by
    intro m; induction m with
    | zero =>
      obtain ⟨idx, hidx⟩ := mem_iUnion.1 ((iUnion_gridCube_eq_unitCube ht hM 0).symm ▸ hx_unit)
      exact ⟨idx, by rw [survivingCubes_zero]; exact Finset.mem_univ _,
        by simpa [pruningLayer_zero] using hidx⟩
    | succ m ih =>
      obtain ⟨idx₀, hidx₀_surv, hx₀⟩ := ih
      have hle := pruningLayer_mono hd hu hτ (Nat.le_succ m)
      obtain ⟨idx', hidx'_sub, hx'⟩ :=
        mem_iUnion₂.1 ((biUnion_subcubes_eq_gridCube ht hM hle idx₀).symm ▸ hx₀)
      refine ⟨idx', mem_survivingCubes_succ_iff.2 ⟨⟨idx₀, hidx₀_surv, hidx'_sub⟩, ?_⟩, hx'⟩
      intro idx_hyp _
      rw [Set.disjoint_iff_inter_eq_empty]
      by_contra hne
      exact hx_notR (by
        simp only [mem_iUnion, exists_prop]
        exact ⟨m, idx', ⟨idx_hyp, Set.nonempty_iff_ne_empty.2 hne⟩, hx'⟩)
  exact hx_notC (mem_prunedCantorSet_iff.2 fun n ↦ hstep (n + 1))

/-- **Lemma 3 (quantitative form)**: exact Lebesgue measure lower bound for $\mathcal{C}^\tau(N)$
($N = M^d$) with leading factor $3 t^{-d}$ via `volume_stageRemoved_exact_le`. -/
theorem volume_prunedCantorSet_ge {d t M u : ℕ} {τ : ℝ}
    (hd : 1 ≤ d) (ht : 0 < t) (ht_fac : d.factorial < t ^ d) (hM : 2 ≤ M)
    (hu : 3 < u) (hτ : (d : ℝ)⁻¹ < τ) :
    ENNReal.ofReal (1 - 3 * (t : ℝ) ^ (-(d : ℤ)) * pruningErrorSeries d M u τ) ≤
      volume (prunedCantorSet d t M u τ) := by
  have hM1 : 1 ≤ M := by omega
  let R : Set (Fin d → ℝ) :=
    ⋃ n : ℕ, ⋃ (idx' : Fin d → Fin (gridCount d t M (pruningLayer d u τ (n + 1))))
      (_ : ∃ idx₀ : Fin d → Fin (gridCount d t M (n + 1)),
        (gridCube t M (pruningLayer d u τ (n + 1)) idx' ∩
          thickenedHyperplane t M (n + 1) idx₀ (pruningDelta t (M ^ d) u τ (n + 1))).Nonempty),
      gridCube t M (pruningLayer d u τ (n + 1)) idx'
  have hR_le : volume R ≤ ENNReal.ofReal (3 * (t : ℝ) ^ (-(d : ℤ)) * pruningErrorSeries d M u τ) *
      volume (Icc (0 : Fin d → ℝ) 1) := by
    rw [unitCube_volume, mul_one]
    calc volume R ≤ ∑' n : ℕ, _ := measure_iUnion_le _
      _ ≤ ∑' n : ℕ, ENNReal.ofReal (3 * (t : ℝ) ^ (-(d : ℤ)) * ((M ^ d : ℕ) : ℝ) ^
            ((((n + 1 : ℕ) : ℝ) - (pruningLayer d u τ (n + 1) : ℝ)) * ((d : ℝ) + 1) / (d : ℝ))) :=
          tsum_le_tsum fun n ↦ volume_stageRemoved_exact_le hd ht ht_fac hM hu hτ (Nat.succ_pos n)
      _ = ENNReal.ofReal (3 * (t : ℝ) ^ (-(d : ℤ)) * pruningErrorSeries d M u τ) := by
          rw [← ENNReal.ofReal_tsum_of_nonneg
            (fun _ ↦ mul_nonneg (by positivity) (Real.rpow_nonneg (Nat.cast_nonneg _) _))
            ((summable_pruningErrorTerm hd hM hu hτ).mul_left _),
            tsum_mul_left, pruningErrorSeries_def]
  have hge := volume_inter_ge_of_sdiff_subset_le
    (mul_nonneg (by positivity) (pruningErrorSeries_nonneg d M u τ))
    (by rw [unitCube_volume]; exact ENNReal.one_ne_top)
    (unitCube_sdiff_prunedCantorSet_subset hd ht hM1 hu hτ) hR_le
  rwa [unitCube_volume, mul_one, inter_eq_right.2 (prunedCantorSet_subset_unitCube ht hM1)] at hge

/-- **Lemma 3 (existence form)**: for any $\varepsilon > 0$, choosing $M$ sufficiently large ensures
$\lambda_d(\mathcal{C}^\tau(M^d)) \ge 1 - \varepsilon$. -/
theorem exists_volume_prunedCantorSet_ge {d t u : ℕ} {τ ε : ℝ}
    (hd : 1 ≤ d) (ht : 0 < t) (ht_fac : d.factorial < t ^ d)
    (hu : 3 < u) (hτ : (d : ℝ)⁻¹ < τ) (hε : 0 < ε) :
    ∃ M₀ ≥ 2, ∀ M ≥ M₀, ENNReal.ofReal (1 - ε) ≤ volume (prunedCantorSet d t M u τ) := by
  have hlim : Tendsto (fun M : ℕ ↦ 3 * (t : ℝ) ^ (-(d : ℤ)) * pruningErrorSeries d M u τ)
      atTop (𝓝 0) := by
    simpa [mul_zero] using
      (tendsto_pruningErrorSeries_zero hd hu hτ).const_mul (3 * (t : ℝ) ^ (-(d : ℤ)))
  obtain ⟨M₁, hM₁⟩ := Filter.eventually_atTop.1 (hlim.eventually (gt_mem_nhds hε))
  refine ⟨max M₁ 2, le_max_right _ _, fun M hM ↦ ?_⟩
  have hlt := hM₁ M (le_trans (le_max_left _ _) hM)
  exact (ENNReal.ofReal_le_ofReal (by linarith)).trans
    (volume_prunedCantorSet_ge hd ht ht_fac (le_trans (le_max_right _ _) hM) hu hτ)

end PruningErrorAndLemma3

/-! ### 3. Surviving-Cube Density (Lemma 4, Remark 5) and Ball Inclusion -/

section SurvivingCubeDensity

/-- Error series governing the fraction of volume removed from a stage-$n$ surviving cube
$I \in \mathcal{S}_{\ell(n)}$ across all later stages $k > n$. -/
noncomputable def cubePruningError (d M u : ℕ) (τ : ℝ) (n : ℕ) : ℝ :=
  (∑ k ∈ Finset.Icc (n + 1) (pruningLayer d u τ n),
    ((M ^ d : ℕ) : ℝ) ^
      (((pruningLayer d u τ n : ℝ) - (pruningLayer d u τ k : ℝ)) *
        ((d : ℝ) + 1) / (d : ℝ))) +
  ∑' j : ℕ,
    ((M ^ d : ℕ) : ℝ) ^
      ((((pruningLayer d u τ n + 1 + j : ℕ) : ℝ) -
        (pruningLayer d u τ (pruningLayer d u τ n + 1 + j) : ℝ)) *
        ((d : ℝ) + 1) / (d : ℝ))

/-- Explicit unfolding formula for `cubePruningError`. -/
theorem cubePruningError_def (d M u : ℕ) (τ : ℝ) (n : ℕ) :
    cubePruningError d M u τ n =
      (∑ k ∈ Finset.Icc (n + 1) (pruningLayer d u τ n),
        ((M ^ d : ℕ) : ℝ) ^
          (((pruningLayer d u τ n : ℝ) - (pruningLayer d u τ k : ℝ)) *
            ((d : ℝ) + 1) / (d : ℝ))) +
      ∑' j : ℕ,
        ((M ^ d : ℕ) : ℝ) ^
          ((((pruningLayer d u τ n + 1 + j : ℕ) : ℝ) -
            (pruningLayer d u τ (pruningLayer d u τ n + 1 + j) : ℝ)) *
            ((d : ℝ) + 1) / (d : ℝ)) :=
  rfl

/-- Nonnegativity of `cubePruningError`. -/
theorem cubePruningError_nonneg (d M u : ℕ) (τ : ℝ) (n : ℕ) : 0 ≤ cubePruningError d M u τ n :=
  add_nonneg (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _)
    (tsum_nonneg fun _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _)

private noncomputable def cubeStageRemoved {d : ℕ} (t M u : ℕ) (τ : ℝ) (j k : ℕ)
    (idx : Fin d → Fin (gridCount d t M j)) : Set (Fin d → ℝ) :=
  ⋃ (idx' ∈ subcubes t M j (pruningLayer d u τ k) idx)
    (_ : ∃ idx₀ : Fin d → Fin (gridCount d t M k),
      (gridCube t M (pruningLayer d u τ k) idx' ∩
        thickenedHyperplane t M k idx₀ (pruningDelta t (M ^ d) u τ k)).Nonempty),
    gridCube t M (pruningLayer d u τ k) idx'

private lemma summable_cubePruningTail {d M u : ℕ} {τ : ℝ}
    (hd : 1 ≤ d) (hM : 2 ≤ M) (hu : 3 < u) (hτ : (d : ℝ)⁻¹ < τ) (n : ℕ) :
    Summable fun j : ℕ ↦ ((M ^ d : ℕ) : ℝ) ^
      ((((pruningLayer d u τ n + 1 + j : ℕ) : ℝ) -
        (pruningLayer d u τ (pruningLayer d u τ n + 1 + j) : ℝ)) * ((d : ℝ) + 1) / (d : ℝ)) := by
  refine ((summable_pruningErrorTerm hd hM hu hτ).comp_injective
    (add_left_injective (pruningLayer d u τ n))).congr fun j ↦ ?_
  have hidx : j + pruningLayer d u τ n + 1 = pruningLayer d u τ n + 1 + j := by omega
  simp only [Function.comp_apply, hidx]

private lemma volume_cubeRemoved_stage_le_of_le {d t M u : ℕ} {τ : ℝ}
    (hd : 1 ≤ d) (ht : 0 < t) (ht_fac : d.factorial < t ^ d) (hM : 2 ≤ M)
    (hu : 3 < u) (hτ : (d : ℝ)⁻¹ < τ) {n k : ℕ} (hnk : n + 1 ≤ k)
    (hkle : k ≤ pruningLayer d u τ n)
    (idx : Fin d → Fin (gridCount d t M (pruningLayer d u τ n))) :
    volume (cubeStageRemoved t M u τ (pruningLayer d u τ n) k idx) ≤
      ENNReal.ofReal ((5 * d + 1 : ℝ) * ((M ^ d : ℕ) : ℝ) ^
        (((pruningLayer d u τ n : ℝ) - (pruningLayer d u τ k : ℝ)) * ((d : ℝ) + 1) / (d : ℝ))) *
      volume (gridCube t M (pruningLayer d u τ n) idx) := by
  have hM1 : 1 ≤ M := by omega
  have hτ1 : 0 ≤ 1 + τ := by linarith [lt_trans (inv_pos.2 (Nat.cast_pos.2 hd)) hτ]
  exact volume_removedSubcubes_le hd ht ht_fac hM1 hkle (pruningLayer_mono hd hu hτ (by omega)) idx
    (pruningDelta_pos ht (pow_pos hM1 d) u τ k).le
    (pruningDelta_le_gridSide hd hM1 hτ1 (by omega))

private lemma volume_cubeRemoved_stage_le_of_gt {d t M u : ℕ} {τ : ℝ}
    (hd : 1 ≤ d) (ht : 0 < t) (ht_fac : d.factorial < t ^ d) (hM : 2 ≤ M)
    (hu : 3 < u) (hτ : (d : ℝ)⁻¹ < τ) {n k : ℕ} (hkgt : pruningLayer d u τ n + 1 ≤ k)
    (idx : Fin d → Fin (gridCount d t M (pruningLayer d u τ n))) :
    volume (cubeStageRemoved t M u τ (pruningLayer d u τ n) k idx) ≤
      ENNReal.ofReal ((5 * d + 1 : ℝ) * ((M ^ d : ℕ) : ℝ) ^
        (((k : ℝ) - (pruningLayer d u τ k : ℝ)) * ((d : ℝ) + 1) / (d : ℝ))) *
      volume (gridCube t M (pruningLayer d u τ n) idx) := by
  have hM1 : 1 ≤ M := by omega
  have hτ1 : 0 ≤ 1 + τ := by linarith [lt_trans (inv_pos.2 (Nat.cast_pos.2 hd)) hτ]
  have hlnk : pruningLayer d u τ n ≤ k := by omega
  have hklk : k ≤ pruningLayer d u τ k :=
    le_trans (Nat.le_add_right k 3) (add_three_le_pruningLayer hd hu hτ (by omega))
  have hδ0 : 0 ≤ pruningDelta t (M ^ d) u τ k := (pruningDelta_pos ht (pow_pos hM1 d) u τ k).le
  have hδ := pruningDelta_le_gridSide (t := t) (u := u) hd hM1 hτ1 (by omega : 1 ≤ k)
  have hcov : cubeStageRemoved t M u τ (pruningLayer d u τ n) k idx ⊆
      ⋃ qidx ∈ subcubes t M (pruningLayer d u τ n) k idx, cubeStageRemoved t M u τ k k qidx := by
    intro x hx; simp only [cubeStageRemoved, mem_iUnion, exists_prop] at hx ⊢
    obtain ⟨idx', hidx'_sub, hex, hx_cube⟩ := hx
    let qidx := parentIdx t M k (pruningLayer d u τ k) hM1 hklk idx'
    have hq_parent : parentIdx t M (pruningLayer d u τ n) k hM1 hlnk qidx = idx := by
      rw [parentIdx_trans hM1 hlnk hklk idx']
      exact eq_parentIdx_of_mem_subcubes hM1 (hlnk.trans hklk) hidx'_sub
    exact ⟨qidx, hq_parent ▸ mem_subcubes_parentIdx hM1 hlnk qidx, idx',
      mem_subcubes_parentIdx hM1 hklk idx', hex, hx_cube⟩
  set C : ℝ≥0∞ := ENNReal.ofReal ((5 * d + 1 : ℝ) *
    ((M ^ d : ℕ) : ℝ) ^ (((k : ℝ) - (pruningLayer d u τ k : ℝ)) * ((d : ℝ) + 1) / (d : ℝ)))
  have hsum_vol : ∑ qidx ∈ subcubes t M (pruningLayer d u τ n) k idx, volume (gridCube t M k qidx) =
      volume (gridCube t M (pruningLayer d u τ n) idx) := by
    have hbi := volume_inter_biUnion_gridCube t M k univ (subcubes t M (pruningLayer d u τ n) k idx)
    simp only [univ_inter] at hbi; rw [← hbi, biUnion_subcubes_eq_gridCube ht hM1 hlnk idx]
  calc _ ≤ _ := measure_mono hcov
    _ ≤ ∑ qidx ∈ subcubes t M (pruningLayer d u τ n) k idx, _ := measure_biUnion_finset_le _ _
    _ ≤ ∑ qidx ∈ subcubes t M (pruningLayer d u τ n) k idx, C * volume (gridCube t M k qidx) :=
          Finset.sum_le_sum fun qidx _ ↦
            volume_removedSubcubes_le hd ht ht_fac hM1 le_rfl hklk qidx hδ0 hδ
    _ = C * volume (gridCube t M (pruningLayer d u τ n) idx) := by
          rw [← Finset.mul_sum, hsum_vol]

private lemma gridCube_sdiff_prunedCantorSet_subset {d t M u : ℕ} {τ : ℝ}
    (hd : 1 ≤ d) (ht : 0 < t) (hM : 1 ≤ M) (hu : 3 < u) (hτ : (d : ℝ)⁻¹ < τ)
    {n : ℕ} {idx : Fin d → Fin (gridCount d t M (pruningLayer d u τ n))}
    (hidx : idx ∈ survivingCubes d t M u τ n) :
    gridCube t M (pruningLayer d u τ n) idx \ prunedCantorSet d t M u τ ⊆
      (⋃ k ∈ Finset.Icc (n + 1) (pruningLayer d u τ n),
        cubeStageRemoved t M u τ (pruningLayer d u τ n) k idx) ∪
      (⋃ j : ℕ,
        cubeStageRemoved t M u τ (pruningLayer d u τ n) (pruningLayer d u τ n + 1 + j) idx) := by
  rintro x ⟨hx_cube, hx_notC⟩
  by_contra hx_notR
  have hstep : ∀ k : ℕ, n ≤ k → ∃ idx_k ∈ survivingCubes d t M u τ k,
      idx_k ∈ subcubes t M (pruningLayer d u τ n) (pruningLayer d u τ k) idx ∧
        x ∈ gridCube t M (pruningLayer d u τ k) idx_k := by
    intro k hnk
    induction k, hnk using Nat.le_induction with
    | base => exact ⟨idx, hidx, mem_subcubes_iff.2 fun _ ↦ by simp, hx_cube⟩
    | succ k hnk ih =>
      obtain ⟨idx_k, hsurv_k, hsub_k, hx_k⟩ := ih
      have hle_s := pruningLayer_mono hd hu hτ (Nat.le_succ k)
      have hle_n := pruningLayer_mono hd hu hτ hnk
      obtain ⟨idx', hidx'_sub_k, hx'⟩ :=
        mem_iUnion₂.1 ((biUnion_subcubes_eq_gridCube ht hM hle_s idx_k).symm ▸ hx_k)
      have hidx'_sub_n :
          idx' ∈ subcubes t M (pruningLayer d u τ n) (pruningLayer d u τ (k + 1)) idx := by
        rw [← gridCube_subset_gridCube_iff ht hM (hle_n.trans hle_s)]
        exact ((gridCube_subset_gridCube_iff ht hM hle_s).2 hidx'_sub_k).trans
          ((gridCube_subset_gridCube_iff ht hM hle_n).2 hsub_k)
      refine ⟨idx', mem_survivingCubes_succ_iff.2 ⟨⟨idx_k, hsurv_k, hidx'_sub_k⟩, ?_⟩,
        hidx'_sub_n, hx'⟩
      intro idx_hyp _; rw [Set.disjoint_iff_inter_eq_empty]; by_contra hne
      have hinter := Set.nonempty_iff_ne_empty.2 hne
      apply hx_notR
      by_cases hle_ln : k + 1 ≤ pruningLayer d u τ n
      · left; simp only [cubeStageRemoved, mem_iUnion, exists_prop]
        exact ⟨k + 1, Finset.mem_Icc.2 ⟨by omega, hle_ln⟩, idx', hidx'_sub_n,
          ⟨idx_hyp, hinter⟩, hx'⟩
      · right; refine mem_iUnion.2 ⟨k + 1 - (pruningLayer d u τ n + 1), ?_⟩
        rw [show pruningLayer d u τ n + 1 + (k + 1 - (pruningLayer d u τ n + 1)) = k + 1 by omega]
        simp only [cubeStageRemoved, mem_iUnion, exists_prop]
        exact ⟨idx', hidx'_sub_n, ⟨idx_hyp, hinter⟩, hx'⟩
  apply hx_notC; rw [mem_prunedCantorSet_iff]; intro r
  by_cases hr : r + 1 ≤ n
  · obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.1
      (iUnion_survivingCubes_antitone hd ht hM hu hτ hr (mem_iUnion₂.2 ⟨idx, hidx, hx_cube⟩))
    exact ⟨i, hi, hxi⟩
  · obtain ⟨idx_r, hsurv_r, _, hx_r⟩ := hstep (r + 1) (by omega)
    exact ⟨idx_r, hsurv_r, hx_r⟩

/-- **Lemma 4**: for every $n \in \mathbb{N}$ and surviving cube $I \in \mathcal{S}_{\ell(n)}$,
$\lambda_d(I \cap \mathcal{C}^\tau(N)) \ge (1 - (5d + 1)\,\mathrm{cubePruningError}(n))
\lambda_d(I)$. -/
theorem volume_inter_prunedCantorSet_ge {d t M u : ℕ} {τ : ℝ}
    (hd : 1 ≤ d) (ht : 0 < t) (ht_fac : d.factorial < t ^ d) (hM : 2 ≤ M)
    (hu : 3 < u) (hτ : (d : ℝ)⁻¹ < τ) {n : ℕ}
    {idx : Fin d → Fin (gridCount d t M (pruningLayer d u τ n))}
    (hidx : idx ∈ survivingCubes d t M u τ n) :
    ENNReal.ofReal (1 - (5 * d + 1 : ℝ) * cubePruningError d M u τ n) *
        volume (gridCube t M (pruningLayer d u τ n) idx) ≤
      volume (gridCube t M (pruningLayer d u τ n) idx ∩ prunedCantorSet d t M u τ) := by
  have hM1 : 1 ≤ M := by omega
  let I := gridCube t M (pruningLayer d u τ n) idx
  let R₁ := ⋃ k ∈ Finset.Icc (n + 1) (pruningLayer d u τ n),
    cubeStageRemoved t M u τ (pruningLayer d u τ n) k idx
  let R₂ := ⋃ j : ℕ,
    cubeStageRemoved t M u τ (pruningLayer d u τ n) (pruningLayer d u τ n + 1 + j) idx
  have hR₁_le : volume R₁ ≤ ENNReal.ofReal ((5 * d + 1 : ℝ) *
      ∑ k ∈ Finset.Icc (n + 1) (pruningLayer d u τ n), ((M ^ d : ℕ) : ℝ) ^
        (((pruningLayer d u τ n : ℝ) - (pruningLayer d u τ k : ℝ)) *
          ((d : ℝ) + 1) / (d : ℝ))) * volume I := by
    calc volume R₁ ≤ ∑ k ∈ Finset.Icc (n + 1) (pruningLayer d u τ n), _ :=
          measure_biUnion_finset_le _ _
      _ ≤ ∑ k ∈ Finset.Icc (n + 1) (pruningLayer d u τ n), ENNReal.ofReal ((5 * d + 1 : ℝ) *
            ((M ^ d : ℕ) : ℝ) ^ (((pruningLayer d u τ n : ℝ) - (pruningLayer d u τ k : ℝ)) *
              ((d : ℝ) + 1) / (d : ℝ))) * volume I :=
          Finset.sum_le_sum fun k hk ↦ volume_cubeRemoved_stage_le_of_le hd ht ht_fac hM hu hτ
            (Finset.mem_Icc.1 hk).1 (Finset.mem_Icc.1 hk).2 idx
      _ = _ := by
          rw [← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg fun _ _ ↦
            mul_nonneg (by positivity) (Real.rpow_nonneg (Nat.cast_nonneg _) _), ← Finset.mul_sum]
  have hR₂_le : volume R₂ ≤ ENNReal.ofReal ((5 * d + 1 : ℝ) *
      ∑' j : ℕ, ((M ^ d : ℕ) : ℝ) ^ ((((pruningLayer d u τ n + 1 + j : ℕ) : ℝ) -
        (pruningLayer d u τ (pruningLayer d u τ n + 1 + j) : ℝ)) *
        ((d : ℝ) + 1) / (d : ℝ))) * volume I := by
    calc volume R₂ ≤ ∑' j : ℕ, _ := measure_iUnion_le _
      _ ≤ ∑' j : ℕ, ENNReal.ofReal ((5 * d + 1 : ℝ) * ((M ^ d : ℕ) : ℝ) ^
            ((((pruningLayer d u τ n + 1 + j : ℕ) : ℝ) -
              (pruningLayer d u τ (pruningLayer d u τ n + 1 + j) : ℝ)) *
              ((d : ℝ) + 1) / (d : ℝ))) * volume I :=
          tsum_le_tsum fun j ↦
            volume_cubeRemoved_stage_le_of_gt hd ht ht_fac hM hu hτ (Nat.le_add_right _ j) idx
      _ = _ := by
          rw [ENNReal.tsum_mul_right, ← ENNReal.ofReal_tsum_of_nonneg
            (fun _ ↦ mul_nonneg (by positivity) (Real.rpow_nonneg (Nat.cast_nonneg _) _))
            ((summable_cubePruningTail hd hM hu hτ n).mul_left _), tsum_mul_left]
  have hR_le : volume (R₁ ∪ R₂) ≤
      ENNReal.ofReal ((5 * d + 1 : ℝ) * cubePruningError d M u τ n) * volume I := by
    calc volume (R₁ ∪ R₂) ≤ volume R₁ + volume R₂ := measure_union_le _ _
      _ ≤ _ := add_le_add hR₁_le hR₂_le
      _ = _ := by
          rw [← add_mul, ← ENNReal.ofReal_add
            (mul_nonneg (by positivity)
              (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _))
            (mul_nonneg (by positivity)
              (tsum_nonneg fun _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _)),
            ← mul_add, cubePruningError_def]
  exact volume_inter_ge_of_sdiff_subset_le
    (mul_nonneg (by positivity) (cubePruningError_nonneg d M u τ n))
    (volume_gridCube_ne_top t M (pruningLayer d u τ n) idx)
    (gridCube_sdiff_prunedCantorSet_subset hd ht hM1 hu hτ hidx) hR_le

private lemma stepGeom_eq {d M : ℕ} (hd : 1 ≤ d) (hM : 1 ≤ M) (j : ℕ) :
    ((M ^ d : ℕ) : ℝ) ^ (-(((j + 1 : ℕ) : ℝ) * ((d : ℝ) + 1) / (d : ℝ))) =
      (M : ℝ) ^ (-((d : ℝ) + 1)) * ((M : ℝ) ^ (-((d : ℝ) + 1))) ^ j := by
  have hMpos : (0 : ℝ) < (M : ℝ) := by positivity
  rw [show -(((j + 1 : ℕ) : ℝ) * ((d : ℝ) + 1) / (d : ℝ)) =
      (-((j + 1 : ℕ) : ℝ)) * ((d : ℝ) + 1) / (d : ℝ) by ring,
    rpow_nat_pow_eq_rpow hd hM, ← pow_succ', ← Real.rpow_natCast _ (j + 1),
    ← Real.rpow_mul hMpos.le]
  congr 1; ring

private lemma tsum_stepGeom_le {d M : ℕ} (hd : 1 ≤ d) (hM : 2 ≤ M) :
    (∑' j : ℕ, ((M ^ d : ℕ) : ℝ) ^ (-(((j + 1 : ℕ) : ℝ) * ((d : ℝ) + 1) / (d : ℝ)))) ≤
      2 * (M : ℝ)⁻¹ := by
  have hM1 : 1 ≤ M := by omega
  have hMpos : (0 : ℝ) < (M : ℝ) := by positivity
  set r : ℝ := (M : ℝ) ^ (-((d : ℝ) + 1))
  have hr_eq : r = ((M : ℝ) ^ (d + 1))⁻¹ := by
    dsimp only [r]
    rw [show -((d : ℝ) + 1) = -(((d + 1 : ℕ) : ℝ)) by push_cast; ring,
      Real.rpow_neg hMpos.le, Real.rpow_natCast]
  have hpow4 : (4 : ℝ) ≤ (M : ℝ) ^ (d + 1) := by
    have : 4 ≤ M ^ (d + 1) :=
      (show 4 = 2 ^ 2 by norm_num).le.trans
        ((Nat.pow_le_pow_left hM 2).trans (Nat.pow_le_pow_right hM1 (by omega)))
    exact_mod_cast this
  have hr_half : r ≤ 1 / 2 := by
    rw [hr_eq]; linarith [inv_anti₀ (by norm_num : (0 : ℝ) < 4) hpow4]
  have hr_invM : r ≤ (M : ℝ)⁻¹ := by
    rw [hr_eq]; exact inv_anti₀ hMpos (by exact_mod_cast le_self_pow₀ hM1 (by omega : d + 1 ≠ 0))
  simp_rw [stepGeom_eq hd hM1]
  rw [tsum_mul_left, tsum_geometric_of_lt_one (Real.rpow_nonneg hMpos.le _) (by linarith)]
  have hinv2 : (1 - r)⁻¹ ≤ 2 :=
    (inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 2) (by linarith)).trans_eq (by norm_num)
  calc r * (1 - r)⁻¹ ≤ (M : ℝ)⁻¹ * 2 :=
        mul_le_mul hr_invM hinv2 (inv_nonneg.2 (by linarith)) (inv_nonneg.2 hMpos.le)
    _ = 2 * (M : ℝ)⁻¹ := mul_comm _ _

/-- **Uniform upper bound on `cubePruningError`** (Remark 5): independent of the stage `n ≥ 1`. -/
theorem cubePruningError_le_uniform {d M u : ℕ} {τ : ℝ}
    (hd : 1 ≤ d) (hM : 2 ≤ M) (hu : 3 < u) (hτ : (d : ℝ)⁻¹ < τ) {n : ℕ} (hn : 1 ≤ n) :
    cubePruningError d M u τ n ≤
      (∑' j : ℕ, ((M ^ d : ℕ) : ℝ) ^ (-(((j + 1 : ℕ) : ℝ) * ((d : ℝ) + 1) / (d : ℝ)))) +
        pruningErrorSeries d M u τ := by
  have hM1 : 1 ≤ M := by omega
  have hN1 : (1 : ℝ) ≤ ((M ^ d : ℕ) : ℝ) := by exact_mod_cast one_le_pow₀ hM1
  rw [cubePruningError_def]
  refine add_le_add ?_ ?_
  · have hsumm_g : Summable fun j : ℕ ↦
        ((M ^ d : ℕ) : ℝ) ^ (-(((j + 1 : ℕ) : ℝ) * ((d : ℝ) + 1) / (d : ℝ))) := by
      simp_rw [stepGeom_eq hd hM1]
      exact (summable_geometric_of_lt_one (Real.rpow_nonneg (by positivity) _)
        (Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast (show 1 < M by omega))
          (neg_lt_zero.2 (by positivity)))).mul_left _
    have hreidx : (∑ k ∈ Finset.Icc (n + 1) (pruningLayer d u τ n),
        ((M ^ d : ℕ) : ℝ) ^
          (((pruningLayer d u τ n : ℝ) - (pruningLayer d u τ k : ℝ)) *
            ((d : ℝ) + 1) / (d : ℝ))) =
        ∑ j ∈ Finset.range (pruningLayer d u τ n - n),
          ((M ^ d : ℕ) : ℝ) ^
            (((pruningLayer d u τ n : ℝ) - (pruningLayer d u τ (n + 1 + j) : ℝ)) *
              ((d : ℝ) + 1) / (d : ℝ)) := by
      refine Finset.sum_bij (fun k _ ↦ k - (n + 1)) ?_ ?_ ?_ ?_
      · intro k hk; exact Finset.mem_range.2 (by have := Finset.mem_Icc.1 hk; omega)
      · intro k₁ hk₁ k₂ hk₂ heq
        have := (Finset.mem_Icc.1 hk₁).1; have := (Finset.mem_Icc.1 hk₂).1; omega
      · intro j hj; have := Finset.mem_range.1 hj; have := add_three_le_pruningLayer hd hu hτ hn
        exact ⟨n + 1 + j, Finset.mem_Icc.2 ⟨by omega, by omega⟩, by omega⟩
      · intro k hk; have := (Finset.mem_Icc.1 hk).1
        rw [show n + 1 + (k - (n + 1)) = k by omega]
    rw [hreidx]
    refine (Finset.sum_le_sum fun j _ ↦ Real.rpow_le_rpow_of_exponent_le hN1 ?_).trans
      (hsumm_g.sum_le_tsum _ fun _ _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _)
    have hstep : (pruningLayer d u τ n : ℝ) + ((j + 1 : ℕ) : ℝ) ≤
        (pruningLayer d u τ (n + 1 + j) : ℝ) := by
      have h := le_pruningLayer_add hd hu hτ (m := n) (n := n + 1 + j) (by omega)
      rw [show n + 1 + j - n = j + 1 by omega] at h; exact_mod_cast h
    have hdiff : ((pruningLayer d u τ n : ℝ) - (pruningLayer d u τ (n + 1 + j) : ℝ)) *
        (((d : ℝ) + 1) / (d : ℝ)) ≤ (-((j + 1 : ℕ) : ℝ)) * (((d : ℝ) + 1) / (d : ℝ)) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    linarith [show ((pruningLayer d u τ n : ℝ) - (pruningLayer d u τ (n + 1 + j) : ℝ)) *
        ((d : ℝ) + 1) / (d : ℝ) = ((pruningLayer d u τ n : ℝ) -
        (pruningLayer d u τ (n + 1 + j) : ℝ)) * (((d : ℝ) + 1) / (d : ℝ)) by ring,
      show -(((j + 1 : ℕ) : ℝ) * ((d : ℝ) + 1) / (d : ℝ)) =
        (-((j + 1 : ℕ) : ℝ)) * (((d : ℝ) + 1) / (d : ℝ)) by ring]
  · let f : ℕ → ℝ := fun m ↦ ((M ^ d : ℕ) : ℝ) ^
      ((((m + 1 : ℕ) : ℝ) - (pruningLayer d u τ (m + 1) : ℝ)) * ((d : ℝ) + 1) / (d : ℝ))
    have hsplit := (summable_pruningErrorTerm hd hM hu hτ).sum_add_tsum_nat_add
      (pruningLayer d u τ n)
    have htail_eq : (∑' j : ℕ, ((M ^ d : ℕ) : ℝ) ^
        ((((pruningLayer d u τ n + 1 + j : ℕ) : ℝ) -
          (pruningLayer d u τ (pruningLayer d u τ n + 1 + j) : ℝ)) *
          ((d : ℝ) + 1) / (d : ℝ))) = ∑' j : ℕ, f (j + pruningLayer d u τ n) :=
      tsum_congr fun j ↦ by
        simp only [f, show pruningLayer d u τ n + 1 + j = j + pruningLayer d u τ n + 1 by omega]
    rw [htail_eq, pruningErrorSeries_def]
    linarith [Finset.sum_nonneg (s := Finset.range (pruningLayer d u τ n)) fun m _ ↦
      (Real.rpow_nonneg (Nat.cast_nonneg _) _ : 0 ≤ f m)]

/-- **Remark 5 (uniform surviving-cube density)**: for any $\varepsilon > 0$, choosing $M$
sufficiently large simultaneously ensures $\lambda_d(\mathcal{C}^\tau(M^d)) \ge 1 - \varepsilon$
and $\lambda_d(I \cap \mathcal{C}^\tau(M^d)) \ge (1 - \varepsilon) \lambda_d(I)$ for every
$n \ge 1$ and every $I \in \mathcal{S}_{\ell(n)}$. -/
theorem exists_uniform_survivingCube_density {d t u : ℕ} {τ ε : ℝ}
    (hd : 1 ≤ d) (ht : 0 < t) (ht_fac : d.factorial < t ^ d)
    (hu : 3 < u) (hτ : (d : ℝ)⁻¹ < τ) (hε : 0 < ε) :
    ∃ M₀ ≥ 2, ∀ M ≥ M₀,
      ENNReal.ofReal (1 - ε) ≤ volume (prunedCantorSet d t M u τ) ∧
        ∀ (n : ℕ), 1 ≤ n →
          ∀ idx ∈ survivingCubes d t M u τ n,
            ENNReal.ofReal (1 - ε) * volume (gridCube t M (pruningLayer d u τ n) idx) ≤
              volume (gridCube t M (pruningLayer d u τ n) idx ∩ prunedCantorSet d t M u τ) := by
  have hlim1 : Tendsto (fun M : ℕ ↦ (5 * d + 1 : ℝ) * (2 * (M : ℝ)⁻¹)) atTop (𝓝 0) := by
    simpa [mul_zero] using ((tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul
      (2 : ℝ)).const_mul (5 * d + 1 : ℝ)
  have hlim2 : Tendsto (fun M : ℕ ↦ (5 * d + 1 : ℝ) * pruningErrorSeries d M u τ) atTop (𝓝 0) := by
    simpa [mul_zero] using (tendsto_pruningErrorSeries_zero hd hu hτ).const_mul (5 * d + 1 : ℝ)
  have hlim := hlim1.add hlim2; rw [add_zero] at hlim
  obtain ⟨M₁, hM₁⟩ := Filter.eventually_atTop.1 (hlim.eventually (gt_mem_nhds hε))
  refine ⟨max M₁ 2, le_max_right _ _, fun M hM ↦ ?_⟩
  have hM2 : 2 ≤ M := le_trans (le_max_right _ _) hM
  have hbound := hM₁ M (le_trans (le_max_left _ _) hM)
  have hnn : 0 ≤ (5 * d + 1 : ℝ) * (2 * (M : ℝ)⁻¹) := by positivity
  have ht1 : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
  have hcoeff_le : 3 * (t : ℝ) ^ (-(d : ℤ)) ≤ (5 * d + 1 : ℝ) := by
    have hpow : (t : ℝ) ^ (-(d : ℤ)) ≤ 1 := by
      rw [zpow_neg, zpow_natCast]
      exact inv_le_one_of_one_le₀ (one_le_pow₀ ht1)
    have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have herr_le : 3 * (t : ℝ) ^ (-(d : ℤ)) * pruningErrorSeries d M u τ ≤
      (5 * d + 1 : ℝ) * pruningErrorSeries d M u τ :=
    mul_le_mul_of_nonneg_right hcoeff_le (pruningErrorSeries_nonneg d M u τ)
  refine ⟨(ENNReal.ofReal_le_ofReal (by linarith)).trans
      (volume_prunedCantorSet_ge hd ht ht_fac hM2 hu hτ), fun n hn idx hidx ↦ ?_⟩
  have hcube_err : (5 * d + 1 : ℝ) * cubePruningError d M u τ n < ε := by
    have h1 := cubePruningError_le_uniform hd hM2 hu hτ hn
    have h2 := tsum_stepGeom_le hd hM2
    have : (5 * d + 1 : ℝ) * cubePruningError d M u τ n ≤
        (5 * d + 1 : ℝ) * (2 * (M : ℝ)⁻¹ + pruningErrorSeries d M u τ) := by gcongr; linarith
    linarith
  calc ENNReal.ofReal (1 - ε) * volume (gridCube t M (pruningLayer d u τ n) idx)
      ≤ ENNReal.ofReal (1 - (5 * d + 1 : ℝ) * cubePruningError d M u τ n) *
          volume (gridCube t M (pruningLayer d u τ n) idx) := by gcongr
    _ ≤ volume (gridCube t M (pruningLayer d u τ n) idx ∩ prunedCantorSet d t M u τ) :=
        volume_inter_prunedCantorSet_ge hd ht ht_fac hM2 hu hτ hidx

/-- **Surviving cube inside any open ball**: for any open ball $B(x_0, r_0) \subseteq [0, 1]^d$
with $r_0 > 0$, choosing $M$ sufficiently large guarantees a stage-$1$ surviving cube
$I_0 \in \mathcal{S}_{\ell(1)}$ contained in $B(x_0, r_0)$. -/
theorem exists_survivingCube_one_subset_ball {d t u : ℕ} {τ r₀ : ℝ} {x₀ : Fin d → ℝ}
    (hd : 1 ≤ d) (ht : 0 < t) (ht_fac : d.factorial < t ^ d)
    (hu : 3 < u) (hτ : (d : ℝ)⁻¹ < τ) (hr₀ : 0 < r₀)
    (hball : Metric.ball x₀ r₀ ⊆ Icc (0 : Fin d → ℝ) 1) :
    ∃ M₀ ≥ 2, ∀ M ≥ M₀,
      ∃ idx₀ ∈ survivingCubes d t M u τ 1,
        gridCube t M (pruningLayer d u τ 1) idx₀ ⊆ Metric.ball x₀ r₀ := by
  have hr₁ : 0 < r₀ / 2 := half_pos hr₀
  have hvol_ball : volume (Metric.ball x₀ (r₀ / 2)) = ENNReal.ofReal (r₀ ^ d) := by
    have hpi : Metric.ball x₀ (r₀ / 2) =
        Set.pi univ fun i : Fin d ↦ Ioo (x₀ i - r₀ / 2) (x₀ i + r₀ / 2) := by
      ext x; rw [Metric.mem_ball, dist_pi_lt_iff hr₁, Set.mem_univ_pi]
      exact forall_congr' fun i ↦ by
        rw [Real.dist_eq, abs_lt, Set.mem_Ioo]; constructor <;> intro h <;> constructor <;> linarith
    rw [hpi, Real.volume_pi_Ioo]
    simp only [show ∀ i : Fin d, ENNReal.ofReal ((x₀ i + r₀ / 2) - (x₀ i - r₀ / 2)) =
      ENNReal.ofReal r₀ from fun _ ↦ by congr 1; ring, Finset.prod_const, Finset.card_fin]
    rw [← ENNReal.ofReal_pow hr₀.le]
  obtain ⟨M₁, _, hM₁⟩ := exists_volume_prunedCantorSet_ge hd ht ht_fac hu hτ
    (half_pos (pow_pos hr₀ d))
  obtain ⟨M₂, hM₂⟩ := exists_nat_gt (r₀ / 2)⁻¹
  refine ⟨max M₁ (max M₂ 2), le_trans (le_max_right _ _) (le_max_right _ _), fun M hM ↦ ?_⟩
  have hM_M₁ : M₁ ≤ M := le_trans (le_max_left _ _) hM
  have hM_M₂ : M₂ ≤ M := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hM)
  have hM1 : 1 ≤ M := by have := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hM); omega
  have hne : (Metric.ball x₀ (r₀ / 2) ∩ prunedCantorSet d t M u τ).Nonempty := by
    by_contra hempty
    have hdisj : Disjoint (Metric.ball x₀ (r₀ / 2)) (prunedCantorSet d t M u τ) :=
      Set.disjoint_iff_inter_eq_empty.2 (Set.not_nonempty_iff_eq_empty.1 hempty)
    have hlb : ENNReal.ofReal (r₀ ^ d) + ENNReal.ofReal (1 - r₀ ^ d / 2) ≤ 1 := by
      calc _ ≤ volume (Metric.ball x₀ (r₀ / 2)) + volume (prunedCantorSet d t M u τ) :=
              add_le_add (le_of_eq hvol_ball.symm) (hM₁ M hM_M₁)
        _ = volume (Metric.ball x₀ (r₀ / 2) ∪ prunedCantorSet d t M u τ) :=
              (measure_union hdisj (measurableSet_prunedCantorSet d t M u τ)).symm
        _ ≤ volume (Icc (0 : Fin d → ℝ) 1) := measure_mono (Set.union_subset
              ((Metric.ball_subset_ball (by linarith)).trans hball)
              (prunedCantorSet_subset_unitCube ht hM1))
        _ = 1 := unitCube_volume d
    by_cases hr1 : 1 ≤ r₀ ^ d / 2
    · exact not_lt_of_ge (le_trans le_self_add hlb)
        (ENNReal.ofReal_one ▸ (ENNReal.ofReal_lt_ofReal_iff (pow_pos hr₀ d)).2 (by linarith))
    · rw [← ENNReal.ofReal_add (pow_nonneg hr₀.le d) (by linarith), ← ENNReal.ofReal_one] at hlb
      linarith [(ENNReal.ofReal_le_ofReal_iff zero_le_one).1 hlb, pow_pos hr₀ d]
  obtain ⟨y, hy_ball, hy_C⟩ := hne
  obtain ⟨idx₀, hidx₀_surv, hy_cube⟩ := (mem_prunedCantorSet_iff.1 hy_C) 0
  refine ⟨idx₀, hidx₀_surv, fun z hz ↦ ?_⟩
  have hside_lt : gridSide d t M (pruningLayer d u τ 1) < r₀ / 2 := by
    have hℓ1 : 4 ≤ pruningLayer d u τ 1 := add_three_le_pruningLayer hd hu hτ le_rfl
    have hM_le_cnt : M ≤ gridCount d t M (pruningLayer d u τ 1) := by
      rw [gridCount_def]
      calc M ≤ 1 * M ^ (pruningLayer d u τ 1 * (d + 1)) := by
              simpa using le_self_pow₀ hM1 (by positivity)
        _ ≤ t * M ^ (pruningLayer d u τ 1 * (d + 1)) := Nat.mul_le_mul_right _ ht
    have hinv_lt : (M : ℝ)⁻¹ < r₀ / 2 :=
      (inv_lt_comm₀ (by positivity) hr₁).2 (lt_of_lt_of_le hM₂ (by exact_mod_cast hM_M₂))
    rw [gridSide_def]
    exact (inv_anti₀ (by positivity) (by exact_mod_cast hM_le_cnt)).trans_lt hinv_lt
  rw [Metric.mem_ball] at hy_ball ⊢
  calc dist z x₀ ≤ dist z y + dist y x₀ := dist_triangle z y x₀
    _ ≤ gridSide d t M (pruningLayer d u τ 1) + dist y x₀ := by
        linarith [dist_le_gridSide_of_mem_gridCube hz hy_cube]
    _ < r₀ / 2 + r₀ / 2 := add_lt_add hside_lt hy_ball
    _ = r₀ := add_halves r₀

end SurvivingCubeDensity

/-! ### 4. Counterexample to the Leading Factor `3` in Lemma 4 -/

section FactorThreeCounterexample

private lemma pruningLayer_ce {k : ℕ} (hk : 1 ≤ k) : pruningLayer 2 4 2 k = 2 * k + 6 := by
  rw [pruningLayer_of_pos 2 4 2 hk]
  have hcast : ((k - 1 + 4 : ℕ) : ℝ) * ((1 + (2 : ℝ)) * ((2 : ℕ) : ℝ) / (((2 : ℕ) : ℝ) + 1)) =
      ((2 * k + 6 : ℕ) : ℝ) := by
    rw [show k - 1 + 4 = k + 3 by omega]; push_cast; ring
  rw [hcast, Nat.floor_natCast]

private lemma rpow_four_three_halves (x : ℝ) :
    ((2 ^ 2 : ℕ) : ℝ) ^ (x * (((2 : ℕ) : ℝ) + 1) / ((2 : ℕ) : ℝ)) = (2 : ℝ) ^ (x * 3) := by
  have h := rpow_nat_pow_eq_rpow (d := 2) (M := 2) (by omega) (by omega) x
  have h3 : (((2 : ℕ) : ℝ) + 1) = (3 : ℝ) := by norm_num
  have h2 : ((2 : ℕ) : ℝ) = (2 : ℝ) := by norm_num
  rw [h, h3, h2]

private lemma cubePruningError_ce_lt : cubePruningError 2 2 4 2 1 < 70 / 4096 + 1 / 1000 := by
  rw [cubePruningError_def, pruningLayer_ce (k := 1) le_rfl]
  have hterm₁ : ∀ k : ℕ, 1 ≤ k → ((2 ^ 2 : ℕ) : ℝ) ^
      (((8 : ℝ) - (pruningLayer 2 4 2 k : ℝ)) * (((2 : ℕ) : ℝ) + 1) / ((2 : ℕ) : ℝ)) =
      ((64 : ℝ)⁻¹) ^ (k - 1) := fun k hk ↦ by
    rw [pruningLayer_ce hk, rpow_four_three_halves]
    have hexp : ((8 : ℝ) - ((2 * k + 6 : ℕ) : ℝ)) * 3 = -(((6 * (k - 1) : ℕ) : ℝ)) := by
      have hksub : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub hk, Nat.cast_one]
      push_cast; rw [hksub]; ring
    rw [hexp, Real.rpow_neg (by norm_num), Real.rpow_natCast, pow_mul, ← inv_pow]; norm_num
  have hfin : (∑ k ∈ Finset.Icc 2 8, ((2 ^ 2 : ℕ) : ℝ) ^
      (((8 : ℝ) - (pruningLayer 2 4 2 k : ℝ)) * (((2 : ℕ) : ℝ) + 1) / ((2 : ℕ) : ℝ))) ≤
      70 / 4096 := by
    rw [show Finset.Icc 2 8 = insert 2 (Finset.Icc 3 8) by decide, Finset.sum_insert (by decide),
      hterm₁ 2 (by omega)]
    have hrest : (∑ k ∈ Finset.Icc 3 8, ((2 ^ 2 : ℕ) : ℝ) ^
        (((8 : ℝ) - (pruningLayer 2 4 2 k : ℝ)) * (((2 : ℕ) : ℝ) + 1) / ((2 : ℕ) : ℝ))) ≤
        6 / 4096 := by
      calc _ ≤ ∑ _k ∈ Finset.Icc 3 8, (1 / 4096 : ℝ) := Finset.sum_le_sum fun k hk ↦ by
              have := (Finset.mem_Icc.1 hk).1; rw [hterm₁ k (by omega)]
              exact (pow_le_pow_of_le_one (by norm_num) (by norm_num)
                (by omega : 2 ≤ k - 1)).trans_eq (by norm_num)
        _ = 6 / 4096 := by norm_num
    norm_num at hrest ⊢; linarith
  have htail : (∑' j : ℕ, ((2 ^ 2 : ℕ) : ℝ) ^
      ((((8 + 1 + j : ℕ) : ℝ) - (pruningLayer 2 4 2 (8 + 1 + j) : ℝ)) *
        (((2 : ℕ) : ℝ) + 1) / ((2 : ℕ) : ℝ))) < 1 / 1000 := by
    have hterm₂ : ∀ j : ℕ, ((2 ^ 2 : ℕ) : ℝ) ^
        ((((8 + 1 + j : ℕ) : ℝ) - (pruningLayer 2 4 2 (8 + 1 + j) : ℝ)) *
          (((2 : ℕ) : ℝ) + 1) / ((2 : ℕ) : ℝ)) = ((8 : ℝ)⁻¹) ^ 15 * ((8 : ℝ)⁻¹) ^ j := fun j ↦ by
      rw [pruningLayer_ce (by omega), rpow_four_three_halves]
      have hexp : (((8 + 1 + j : ℕ) : ℝ) - ((2 * (8 + 1 + j) + 6 : ℕ) : ℝ)) * 3 =
          -(((3 * (15 + j) : ℕ) : ℝ)) := by push_cast; ring
      rw [hexp, Real.rpow_neg (by norm_num), Real.rpow_natCast, pow_mul, ← inv_pow, pow_add]
      norm_num
    simp_rw [hterm₂]; rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    norm_num
  linarith

private lemma ce_stage1_survives (k : ℕ) (hk : k = 1)
    (idx₂ : Fin 2 → Fin (gridCount 2 2 2 (k + 1))) (hidx₂ : ∀ i, (idx₂ i : ℕ) = 9)
    (idx' : Fin 2 → Fin (gridCount 2 2 2 (pruningLayer 2 4 2 1)))
    (hidx' : idx' ∈ subcubes 2 2 (k + 1) (pruningLayer 2 4 2 1) idx₂) :
    idx' ∈ survivingCubes 2 2 2 4 2 1 := by
  have hℓ1 : pruningLayer 2 4 2 1 = 8 := pruningLayer_ce le_rfl
  have hs1 : gridSide 2 2 2 1 = (16 : ℝ)⁻¹ := by rw [gridSide_def, gridCount_def]; norm_num
  have hs2 : gridSide 2 2 2 (k + 1) = (128 : ℝ)⁻¹ := by
    rw [hk, gridSide_def, gridCount_def]; norm_num
  let idx₁ : Fin 2 → Fin (gridCount 2 2 2 1) := fun _ ↦ ⟨1, by rw [gridCount_def]; norm_num⟩
  have hrat1_empty : cubeRationals 2 2 1 idx₁ = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]; rintro x hx
    obtain ⟨hx_cube, p, q, hq1, hq4, rfl⟩ := mem_cubeRationals_iff.1 hx
    have h0 := mem_gridCube_iff.1 hx_cube 0
    simp only [idx₁, hs1, ratPoint_apply] at h0
    have hqR : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.2 hq1
    have hloZ : (q : ℤ) ≤ 16 * p 0 := by
      exact_mod_cast (show (q : ℝ) ≤ 16 * (p 0 : ℝ) by linarith [(le_div_iff₀ hqR).1 h0.1])
    have hhiZ : 8 * p 0 ≤ (q : ℤ) := by
      exact_mod_cast (show 8 * (p 0 : ℝ) ≤ (q : ℝ) by linarith [(div_le_iff₀ hqR).1 h0.2])
    omega
  rw [mem_survivingCubes_succ_iff]
  refine ⟨⟨parentIdx 2 2 0 (pruningLayer 2 4 2 1) (by omega) (by omega) idx',
      by rw [survivingCubes_zero]; exact Finset.mem_univ _,
      mem_subcubes_parentIdx _ _ _⟩, fun j _ ↦ ?_⟩
  rw [Set.disjoint_left]; intro x hx_cube hx_thick
  have hx₂ : x ∈ gridCube 2 2 (k + 1) idx₂ :=
    ((gridCube_subset_gridCube_iff (by omega) (by omega) (by omega)).2 hidx') hx_cube
  by_cases hj : j = idx₁
  · subst hj; obtain ⟨_, a, ha, _⟩ := mem_thickenedHyperplane_iff.1 hx_thick
    have hbot : cubeAffineSpan 2 2 1 idx₁ ≤ ⊥ := by
      rw [cubeAffineSpan_def, affineSpan_le, hrat1_empty]; exact Set.empty_subset _
    exact Set.notMem_empty a (hbot (cubeHyperplaneSet_subset_cubeAffineSpan 2 2 1 idx₁ ha))
  · have hex : ∃ i : Fin 2, j i ≠ idx₁ i := by by_contra h; push Not at h; exact hj (funext h)
    obtain ⟨i, hi⟩ := hex
    have hxi₂ := mem_gridCube_iff.1 hx₂ i
    have hxij := mem_gridCube_iff.1 (thickenedHyperplane_subset_gridCube 2 2 1 j _ hx_thick) i
    rw [hidx₂ i, hs2] at hxi₂; rw [hs1] at hxij
    rcases Nat.lt_or_gt_of_ne (fun h : (j i : ℕ) = 1 ↦ hi (Fin.ext h)) with hlt | hgt
    · rw [show (j i : ℕ) = 0 by omega] at hxij; norm_num at hxi₂ hxij; linarith
    · have h2 : (2 : ℝ) ≤ ((j i : ℕ) : ℝ) := by exact_mod_cast (show 2 ≤ (j i : ℕ) by omega)
      norm_num at hxi₂; linarith

private lemma ce_diag_and_active (k : ℕ) (hk : k = 1)
    (idx₂ : Fin 2 → Fin (gridCount 2 2 2 (k + 1))) (hidx₂ : ∀ i, (idx₂ i : ℕ) = 9) :
    idx₂ ∈ activeHyperplaneIndices 2 2 2 4 2 (k + 1) ∧
      ∀ t : ℝ, (fun _ : Fin 2 ↦ t) ∈ cubeAffineSpan 2 2 (k + 1) idx₂ := by
  have hℓ1 : pruningLayer 2 4 2 1 = 8 := pruningLayer_ce le_rfl
  have hs2 : gridSide 2 2 2 (k + 1) = (128 : ℝ)⁻¹ := by
    rw [hk, gridSide_def, gridCount_def]; norm_num
  have hmem_rat : ∀ q : ℕ, 13 ≤ q → q ≤ 14 →
      ratPoint (fun _ : Fin 2 ↦ 1) q ∈ cubeRationals 2 2 (k + 1) idx₂ := fun q hq1 hq2 ↦ by
    rw [mem_cubeRationals_iff]
    refine ⟨mem_gridCube_iff.2 fun i ↦ ?_, fun _ ↦ 1, q, by omega, by rw [hk]; norm_num; omega, rfl⟩
    rw [ratPoint_apply, hidx₂ i, hs2]
    have hqR : (0 : ℝ) < (q : ℝ) := by positivity
    have hqlo : (13 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1
    have hqhi : (q : ℝ) ≤ 14 := by exact_mod_cast hq2
    exact ⟨(le_div_iff₀ hqR).2 (by linarith), (div_le_iff₀ hqR).2 (by linarith)⟩
  have ha14 := hmem_rat 14 (by omega) le_rfl
  have ha13 := hmem_rat 13 le_rfl (by omega)
  refine ⟨?_, fun t ↦ ?_⟩
  · rw [mem_activeHyperplaneIndices_succ_iff]
    refine ⟨fun _ ↦ 1, 14, by rw [hk]; norm_num, by rw [hk]; norm_num, ?_, ?_⟩
    · rw [cubeHyperplaneSet_def, cubeAffineSpan_def]
      exact ⟨subset_affineSpan ℝ _ ha14, (mem_cubeRationals_iff.1 ha14).1⟩
    have ha_cov : ratPoint (fun _ : Fin 2 ↦ 1) 14 ∈
        ⋃ idx' ∈ subcubes 2 2 (k + 1) (pruningLayer 2 4 2 1) idx₂,
          gridCube 2 2 (pruningLayer 2 4 2 1) idx' := by
      rw [biUnion_subcubes_eq_gridCube (by omega) (by omega) (by omega)]
      exact (mem_cubeRationals_iff.1 ha14).1
    obtain ⟨idx', hidx'_sub, ha_idx'⟩ := mem_iUnion₂.1 ha_cov
    refine ⟨ratPoint (fun _ : Fin 2 ↦ 1) 14,
      Metric.mem_ball_self (pruningDelta_pos (by omega) (by norm_num) 4 2 (k + 1)), ?_⟩
    rw [hk]
    exact mem_iUnion₂.2 ⟨idx', ce_stage1_survives k hk idx₂ hidx₂ idx' hidx'_sub, ha_idx'⟩
  · let a : Fin 2 → ℝ := ratPoint (fun _ : Fin 2 ↦ 1) 14
    let b : Fin 2 → ℝ := ratPoint (fun _ : Fin 2 ↦ 1) 13
    have hline : AffineMap.lineMap a b ((t - 1 / 14) / (1 / 13 - 1 / 14)) = fun _ : Fin 2 ↦ t := by
      ext i; simp only [AffineMap.lineMap_apply_module, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        a, b, ratPoint_apply]; norm_num; ring
    rw [← hline, cubeAffineSpan_def]
    exact AffineMap.lineMap_mem _ (subset_affineSpan ℝ _ ha14) (subset_affineSpan ℝ _ ha13)

private lemma ce_bad_not_surviving (k : ℕ) (hk : k = 1)
    (idx₂ : Fin 2 → Fin (gridCount 2 2 2 (k + 1))) (hidx₂ : ∀ i, (idx₂ i : ℕ) = 9)
    (hidx₂_act : idx₂ ∈ activeHyperplaneIndices 2 2 2 4 2 (k + 1))
    (hdiag_aff : ∀ t : ℝ, (fun _ : Fin 2 ↦ t) ∈ cubeAffineSpan 2 2 (k + 1) idx₂)
    (idx' : Fin 2 → Fin (gridCount 2 2 2 (pruningLayer 2 4 2 (k + 1)))) (a b : ℕ)
    (h0 : (idx' 0 : ℕ) = 9 * 2 ^ 24 + a) (h1 : (idx' 1 : ℕ) = 9 * 2 ^ 24 + b)
    (ha : a ≤ 63) (hb : b ≤ 63) (hab1 : a ≤ b + 2) (hab2 : b ≤ a + 2) :
    idx' ∉ survivingCubes 2 2 2 4 2 (k + 1) := by
  have hℓ2 : pruningLayer 2 4 2 (k + 1) = 10 := by rw [hk]; exact pruningLayer_ce (by omega)
  have hs2 : gridSide 2 2 2 (k + 1) = (128 : ℝ)⁻¹ := by
    rw [hk, gridSide_def, gridCount_def]; norm_num
  have hs10 : gridSide 2 2 2 (pruningLayer 2 4 2 (k + 1)) = ((2 ^ 31 : ℕ) : ℝ)⁻¹ := by
    rw [hℓ2, gridSide_def, gridCount_def]; norm_num
  have hδ2 : pruningDelta 2 (2 ^ 2) 4 2 (k + 1) = gridSide 2 2 2 (pruningLayer 2 4 2 (k + 1)) := by
    rw [pruningDelta_def, hs10, hk]
    have hexp : -(((1 + 1 - 1 + 4 : ℕ) : ℝ) * (1 + (2 : ℝ))) = -((15 : ℕ) : ℝ) := by norm_num
    rw [hexp, Real.rpow_neg (by norm_num), Real.rpow_natCast]; norm_num
  intro hsurv
  have hdisj := (mem_survivingCubes_succ_iff.1 hsurv).2 idx₂ hidx₂_act
  rw [hδ2, Set.disjoint_left] at hdisj
  set s : ℝ := gridSide 2 2 2 (pruningLayer 2 4 2 (k + 1))
  have hs_pos : 0 < s := gridSide_pos (by omega) (by omega) _
  have hfin2 : ∀ i : Fin 2, i = 0 ∨ i = 1 := fun i ↦ by fin_cases i <;> simp
  have hsub210 : gridCube 2 2 (pruningLayer 2 4 2 (k + 1)) idx' ⊆ gridCube 2 2 (k + 1) idx₂ := by
    refine (gridCube_subset_gridCube_iff (by omega) (by omega) (by omega)).2
      (mem_subcubes_iff.2 fun i ↦ ?_)
    rw [show 2 ^ ((pruningLayer 2 4 2 (k + 1) - (k + 1)) * (2 + 1)) = 2 ^ 24 by rw [hℓ2, hk],
      hidx₂ i]
    rcases hfin2 i with rfl | rfl
    · rw [h0]; omega
    · rw [h1]; omega
  let cx : ℕ := if a ≤ b then a + 1 else a
  let cy : ℕ := if a ≤ b then b else b + 1
  let dval : ℕ := max a b
  let x : Fin 2 → ℝ := fun i ↦ ((9 * 2 ^ 24 + if i = 0 then cx else cy : ℕ) : ℝ) * s
  let y : Fin 2 → ℝ := fun _ ↦ ((9 * 2 ^ 24 + dval : ℕ) : ℝ) * s
  have hx_cube : x ∈ gridCube 2 2 (pruningLayer 2 4 2 (k + 1)) idx' :=
    mem_gridCube_iff.2 fun i ↦ by
      rcases hfin2 i with rfl | rfl
      · simp only [x, ↓reduceIte, h0]
        exact ⟨mul_le_mul_of_nonneg_right (by exact_mod_cast (show 9 * 2 ^ 24 + a ≤ 9 * 2 ^ 24 + cx
          by dsimp [cx]; split_ifs <;> omega)) hs_pos.le,
          mul_le_mul_of_nonneg_right (by exact_mod_cast (show 9 * 2 ^ 24 + cx ≤ 9 * 2 ^ 24 + a + 1
          by dsimp [cx]; split_ifs <;> omega)) hs_pos.le⟩
      · simp only [x, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte, h1]
        exact ⟨mul_le_mul_of_nonneg_right (by exact_mod_cast (show 9 * 2 ^ 24 + b ≤ 9 * 2 ^ 24 + cy
          by dsimp [cy]; split_ifs <;> omega)) hs_pos.le,
          mul_le_mul_of_nonneg_right (by exact_mod_cast (show 9 * 2 ^ 24 + cy ≤ 9 * 2 ^ 24 + b + 1
          by dsimp [cy]; split_ifs <;> omega)) hs_pos.le⟩
  have hy_hyp : y ∈ cubeHyperplaneSet 2 2 (k + 1) idx₂ := by
    rw [cubeHyperplaneSet_def]
    refine ⟨hdiag_aff _, mem_gridCube_iff.2 fun i ↦ ?_⟩
    rw [hidx₂ i, hs2]; dsimp only [y]; rw [hs10]
    have hd63 : (dval : ℝ) ≤ 63 := by exact_mod_cast (show dval ≤ 63 by omega)
    constructor <;> push_cast <;> linarith
  have hdist : dist x y ≤ s := by
    rw [dist_pi_le_iff hs_pos.le]; intro i
    have hcoord : ∀ u : ℕ, u ≤ dval + 1 → dval ≤ u + 1 →
        |((9 * 2 ^ 24 + u : ℕ) : ℝ) * s - ((9 * 2 ^ 24 + dval : ℕ) : ℝ) * s| ≤ s := by
      intro u hu1 hu2
      rw [show ((9 * 2 ^ 24 + u : ℕ) : ℝ) * s - ((9 * 2 ^ 24 + dval : ℕ) : ℝ) * s =
        ((u : ℝ) - (dval : ℝ)) * s by push_cast; ring, abs_mul, abs_of_pos hs_pos]
      have h1R : (u : ℝ) ≤ (dval : ℝ) + 1 := by exact_mod_cast hu1
      have h2R : (dval : ℝ) ≤ (u : ℝ) + 1 := by exact_mod_cast hu2
      have habs : |(u : ℝ) - (dval : ℝ)| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
      nlinarith
    rcases hfin2 i with rfl | rfl
    · simp only [x, y, ↓reduceIte, Real.dist_eq]
      exact hcoord cx (by dsimp [cx, dval]; split_ifs <;> omega)
        (by dsimp [cx, dval]; split_ifs <;> omega)
    · simp only [x, y, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte, Real.dist_eq]
      exact hcoord cy (by dsimp [cy, dval]; split_ifs <;> omega)
        (by dsimp [cy, dval]; split_ifs <;> omega)
  exact hdisj hx_cube (mem_thickenedHyperplane_iff.2 ⟨hsub210 hx_cube, y, hy_hyp, hdist⟩)

private lemma card_filter_le_sub_image {α β : Type*} [Fintype β]
    (U : Finset α) (P : α → Prop) [DecidablePred P] (f : β → α)
    (hf : Function.Injective f) (hsub : ∀ b, f b ∈ U) (hnot : ∀ b, ¬ P (f b)) :
    (U.filter P).card + Fintype.card β ≤ U.card := by
  classical
  have hdisj : Disjoint (U.filter P) (Finset.univ.image f) :=
    Finset.disjoint_left.2 fun x h1 h2 ↦ by
    obtain ⟨b, _, rfl⟩ := Finset.mem_image.1 h2
    exact hnot b (Finset.mem_filter.1 h1).2
  have himg_sub : Finset.univ.image f ⊆ U := fun x hx ↦ by
    obtain ⟨b, _, rfl⟩ := Finset.mem_image.1 hx; exact hsub b
  have hle := Finset.card_le_card (Finset.union_subset (Finset.filter_subset P U) himg_sub)
  rwa [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ hf,
    Finset.card_univ] at hle

/-- **Compiled-source discrepancy counterexample (Lemma 4 leading factor `3`)**: for
$d = 2, t = 2, M = 2, u = 4, \tau = 2$, there exists a stage-$1$ surviving cube
$I \in \mathcal{S}_{\ell(1)}$ ($\ell(1) = 8$) lying on the diagonal inside
$[9/128, 10/128]^2$ whose intersection with $\mathcal{C}^2(4)$ has Lebesgue measure strictly less
than $(1 - 3\,\mathrm{cubePruningError}(1))\,\lambda_2(I)$. -/
theorem measure_cC_cubes_factor_three_counterexample :
    ∃ idx ∈ survivingCubes 2 2 2 4 2 1,
      volume (gridCube 2 2 (pruningLayer 2 4 2 1) idx ∩ prunedCantorSet 2 2 2 4 2) <
        ENNReal.ofReal (1 - 3 * cubePruningError 2 2 4 2 1) *
          volume (gridCube 2 2 (pruningLayer 2 4 2 1) idx) := by
  classical
  have haux : ∀ k : ℕ, k = 1 →
      ∃ idx ∈ survivingCubes 2 2 2 4 2 1,
        volume (gridCube 2 2 (pruningLayer 2 4 2 1) idx ∩ prunedCantorSet 2 2 2 4 2) <
          ENNReal.ofReal (1 - 3 * cubePruningError 2 2 4 2 1) *
            volume (gridCube 2 2 (pruningLayer 2 4 2 1) idx) := by
    intro k hk
    have hℓ1 : pruningLayer 2 4 2 1 = 8 := pruningLayer_ce le_rfl
    have hℓ2 : pruningLayer 2 4 2 (k + 1) = 10 := by rw [hk]; exact pruningLayer_ce (by omega)
    let idx₂ : Fin 2 → Fin (gridCount 2 2 2 (k + 1)) :=
      fun _ ↦ ⟨9, by rw [hk, gridCount_def]; norm_num⟩
    let idx : Fin 2 → Fin (gridCount 2 2 2 (pruningLayer 2 4 2 1)) :=
      fun _ ↦ ⟨9 * 2 ^ 18, by rw [hℓ1, gridCount_def]; norm_num⟩
    have hidx₂_val : ∀ i, (idx₂ i : ℕ) = 9 := fun _ ↦ rfl
    have hidx_sub : idx ∈ subcubes 2 2 (k + 1) (pruningLayer 2 4 2 1) idx₂ := by
      rw [mem_subcubes_iff]; intro i
      rw [show 2 ^ ((pruningLayer 2 4 2 1 - (k + 1)) * (2 + 1)) = 2 ^ 18 by rw [hℓ1, hk]]
      dsimp only [idx, idx₂]; norm_num
    have hidx_surv : idx ∈ survivingCubes 2 2 2 4 2 1 :=
      ce_stage1_survives k hk idx₂ hidx₂_val idx hidx_sub
    obtain ⟨hidx₂_act, hdiag_aff⟩ := ce_diag_and_active k hk idx₂ hidx₂_val
    let mkBad : Fin 60 × Fin 5 → Fin 2 → Fin (gridCount 2 2 2 (pruningLayer 2 4 2 (k + 1))) :=
      fun p i ↦ ⟨9 * 2 ^ 24 + if i = 0 then (p.1 : ℕ) + 2 else (p.1 : ℕ) + (p.2 : ℕ), by
        rw [hℓ2, gridCount_def]; split_ifs <;> omega⟩
    have hmkBad_inj : Function.Injective mkBad := fun p₁ p₂ heq ↦ by
      have h0 : (p₁.1 : ℕ) + 2 = (p₂.1 : ℕ) + 2 := by
        have := congrArg (fun f ↦ (f 0 : ℕ)) heq; simp only [mkBad, ↓reduceIte] at this; omega
      have h1 : (p₁.1 : ℕ) + (p₁.2 : ℕ) = (p₂.1 : ℕ) + (p₂.2 : ℕ) := by
        have := congrArg (fun f ↦ (f 1 : ℕ)) heq
        simp only [mkBad, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte] at this; omega
      exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
    have hmkBad_sub : ∀ p : Fin 60 × Fin 5,
        mkBad p ∈ subcubes 2 2 (pruningLayer 2 4 2 1) (pruningLayer 2 4 2 (k + 1)) idx := fun p ↦ by
      rw [mem_subcubes_iff]; intro i
      rw [show 2 ^ ((pruningLayer 2 4 2 (k + 1) - pruningLayer 2 4 2 1) * (2 + 1)) = 64 by
        rw [hℓ1, hℓ2]; norm_num]
      dsimp only [mkBad, idx]; split_ifs <;> omega
    let S : Finset (Fin 2 → Fin (gridCount 2 2 2 (pruningLayer 2 4 2 (k + 1)))) :=
      (subcubes 2 2 (pruningLayer 2 4 2 1) (pruningLayer 2 4 2 (k + 1)) idx).filter
        fun idx' ↦ idx' ∈ survivingCubes 2 2 2 4 2 (k + 1)
    have hS_card : S.card ≤ 3796 := by
      have hcard_tot :
          (subcubes 2 2 (pruningLayer 2 4 2 1) (pruningLayer 2 4 2 (k + 1)) idx).card = 4096 := by
        rw [card_subcubes (by omega) (by omega), hℓ1, hℓ2]; norm_num
      have hle := card_filter_le_sub_image
        (subcubes 2 2 (pruningLayer 2 4 2 1) (pruningLayer 2 4 2 (k + 1)) idx)
        (fun idx' ↦ idx' ∈ survivingCubes 2 2 2 4 2 (k + 1)) mkBad hmkBad_inj hmkBad_sub
        fun p ↦ ce_bad_not_surviving k hk idx₂ hidx₂_val hidx₂_act hdiag_aff (mkBad p)
          ((p.1 : ℕ) + 2) ((p.1 : ℕ) + (p.2 : ℕ)) rfl rfl (by omega) (by omega) (by omega)
          (by omega)
      have hcard_fin : Fintype.card (Fin 60 × Fin 5) = 300 := by
        rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
      change S.card + Fintype.card (Fin 60 × Fin 5) ≤ _ at hle
      omega
    have hopen_sub : gridOpenCube 2 2 (pruningLayer 2 4 2 1) idx ∩ prunedCantorSet 2 2 2 4 2 ⊆
        ⋃ idx' ∈ S, gridCube 2 2 (pruningLayer 2 4 2 (k + 1)) idx' := by
      rintro x ⟨hx_open, hx_C⟩
      obtain ⟨idx', hidx_surv2, hx_10⟩ := (mem_prunedCantorSet_iff.1 hx_C) k
      have hidx'_sub :
          idx' ∈ subcubes 2 2 (pruningLayer 2 4 2 1) (pruningLayer 2 4 2 (k + 1)) idx := by
        rw [mem_subcubes_iff]; intro i
        rw [gridOpenCube_def] at hx_open
        have ho := hx_open i (mem_univ i)
        have hc := mem_gridCube_iff.1 hx_10 i
        have hs8 : gridSide 2 2 2 (pruningLayer 2 4 2 1) =
            (64 : ℝ) * gridSide 2 2 2 (pruningLayer 2 4 2 (k + 1)) := by
          have h := gridSide_eq_mul_of_le (d := 2) (t := 2) (M := 2) (by omega)
            (j := pruningLayer 2 4 2 1) (n := pruningLayer 2 4 2 (k + 1)) (by omega)
          have hpow : (((2 : ℕ) : ℝ) ^
              ((pruningLayer 2 4 2 (k + 1) - pruningLayer 2 4 2 1) * (2 + 1))) = 64 := by
            rw [hℓ1, hℓ2]; norm_num
          rwa [hpow] at h
        have hs10_pos : 0 < gridSide 2 2 2 (pruningLayer 2 4 2 (k + 1)) :=
          gridSide_pos (by omega) (by omega) _
        rw [hs8] at ho
        have h1 : ((idx i : ℕ) * 64 : ℕ) < (idx' i : ℕ) + 1 :=
          Nat.cast_lt.1 (lt_of_mul_lt_mul_right
            (by push_cast at ho hc ⊢; linarith [ho.1, hc.2]) hs10_pos.le)
        have h2 : (idx' i : ℕ) < ((idx i : ℕ) + 1) * 64 :=
          Nat.cast_lt.1 (lt_of_mul_lt_mul_right
            (by push_cast at ho hc ⊢; linarith [hc.1, ho.2]) hs10_pos.le)
        rw [show 2 ^ ((pruningLayer 2 4 2 (k + 1) - pruningLayer 2 4 2 1) * (2 + 1)) = 64 by
          rw [hℓ1, hℓ2]; norm_num]
        omega
      exact mem_iUnion₂.2 ⟨idx', Finset.mem_filter.2 ⟨hidx'_sub, hidx_surv2⟩, hx_10⟩
    refine ⟨idx, hidx_surv, ?_⟩
    rw [measure_congr (MeasureTheory.ae_eq_set_inter
      (gridOpenCube_ae_eq_gridCube 2 2 (pruningLayer 2 4 2 1) idx).symm (by rfl))]
    have hvol_le :
        volume (gridOpenCube 2 2 (pruningLayer 2 4 2 1) idx ∩ prunedCantorSet 2 2 2 4 2) ≤
          ENNReal.ofReal (3796 / 4096 : ℝ) * volume (gridCube 2 2 (pruningLayer 2 4 2 1) idx) := by
      have hscale := volume_gridCube_eq_mul_of_le (d := 2) (t := 2) (M := 2)
        (by omega) (by omega) (j := pruningLayer 2 4 2 1) (n := pruningLayer 2 4 2 (k + 1))
        (by omega) idx (mkBad (0, 0))
      rw [show (((2 ^ 2) ^ ((pruningLayer 2 4 2 (k + 1) - pruningLayer 2 4 2 1) * (2 + 1)) : ℕ) :
          ℝ≥0∞) = ENNReal.ofReal 4096 by rw [hℓ1, hℓ2]; norm_num] at hscale
      conv_rhs at hscale => rw [volume_gridCube_eq_pow]
      calc _ ≤ volume (⋃ idx' ∈ S, gridCube 2 2 (pruningLayer 2 4 2 (k + 1)) idx') :=
              measure_mono hopen_sub
        _ = (S.card : ℝ≥0∞) * ENNReal.ofReal ((gridSide 2 2 2 (pruningLayer 2 4 2 (k + 1))) ^ 2) :=
              volume_biUnion_gridCube _ _ _ _
        _ ≤ (3796 : ℝ≥0∞) * ENNReal.ofReal ((gridSide 2 2 2 (pruningLayer 2 4 2 (k + 1))) ^ 2) := by
              gcongr; exact_mod_cast hS_card
        _ = ENNReal.ofReal (3796 / 4096 : ℝ) *
              (ENNReal.ofReal 4096 *
                ENNReal.ofReal ((gridSide 2 2 2 (pruningLayer 2 4 2 (k + 1))) ^ 2)) := by
              rw [← mul_assoc, ← ENNReal.ofReal_mul (by norm_num)]; norm_num
        _ = ENNReal.ofReal (3796 / 4096 : ℝ) * volume (gridCube 2 2 (pruningLayer 2 4 2 1) idx) :=
              by rw [← hscale]
    have hstrict : ENNReal.ofReal (3796 / 4096 : ℝ) <
        ENNReal.ofReal (1 - 3 * cubePruningError 2 2 4 2 1) :=
      (ENNReal.ofReal_lt_ofReal_iff (by linarith [cubePruningError_ce_lt])).2
        (by linarith [cubePruningError_ce_lt])
    refine lt_of_le_of_lt hvol_le ?_
    rw [mul_comm (ENNReal.ofReal (3796 / 4096 : ℝ)),
      mul_comm (ENNReal.ofReal (1 - 3 * cubePruningError 2 2 4 2 1))]
    exact ENNReal.mul_lt_mul_right (volume_gridCube_pos (by omega) (by omega) _ idx).ne'
      (volume_gridCube_ne_top 2 2 _ idx) hstrict
  exact haux 1 rfl

/-- **Compiled-source discrepancy counterexample (Remark 5 universal $\varepsilon_N$ claim)**:
for $d = 2, t = 2, M = 2, u = 4, \tau = 2, n = 1$, Lemma 3's error
$\varepsilon_4 = 3 \cdot 2^{-2} \sum_{k=1}^{\infty} 4^{(k - \ell(k))3/2}$ is strictly smaller than
$3\,\mathrm{cubePruningError}(1)$, and there exists a stage-$1$ surviving cube
$I \in \mathcal{S}_{\ell(1)}$ satisfying
$\lambda_2(I \cap \mathcal{C}^2(4)) < (1 - \varepsilon_4)\,\lambda_2(I)$. -/
theorem remark_uniform_error_counterexample :
    3 * (2 : ℝ) ^ (-(2 : ℤ)) * pruningErrorSeries 2 2 4 2 < 3 * cubePruningError 2 2 4 2 1 ∧
      ∃ idx ∈ survivingCubes 2 2 2 4 2 1,
        volume (gridCube 2 2 (pruningLayer 2 4 2 1) idx ∩ prunedCantorSet 2 2 2 4 2) <
          ENNReal.ofReal (1 - 3 * (2 : ℝ) ^ (-(2 : ℤ)) * pruningErrorSeries 2 2 4 2) *
            volume (gridCube 2 2 (pruningLayer 2 4 2 1) idx) := by
  have hterm : ∀ n : ℕ, ((2 ^ 2 : ℕ) : ℝ) ^
      ((((n + 1 : ℕ) : ℝ) - (pruningLayer 2 4 2 (n + 1) : ℝ)) *
        (((2 : ℕ) : ℝ) + 1) / ((2 : ℕ) : ℝ)) = ((8 : ℝ)⁻¹) ^ 7 * ((8 : ℝ)⁻¹) ^ n := fun n ↦ by
    rw [pruningLayer_ce (Nat.succ_pos n), rpow_four_three_halves]
    have hexp : (((n + 1 : ℕ) : ℝ) - ((2 * (n + 1) + 6 : ℕ) : ℝ)) * 3 =
        -(((3 * (7 + n) : ℕ) : ℝ)) := by push_cast; ring
    rw [hexp, Real.rpow_neg (by norm_num), Real.rpow_natCast, pow_mul, ← inv_pow, pow_add]
    norm_num
  have hser : pruningErrorSeries 2 2 4 2 = 1 / (7 * 8 ^ 6 : ℝ) := by
    rw [pruningErrorSeries_def]
    simp_rw [hterm]
    rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    norm_num
  have hcube_ge : (1 / 64 : ℝ) ≤ cubePruningError 2 2 4 2 1 := by
    rw [cubePruningError_def, pruningLayer_ce (k := 1) le_rfl]
    have htail_nn : 0 ≤ ∑' j : ℕ, ((2 ^ 2 : ℕ) : ℝ) ^
        ((((8 + 1 + j : ℕ) : ℝ) - (pruningLayer 2 4 2 (8 + 1 + j) : ℝ)) *
          (((2 : ℕ) : ℝ) + 1) / ((2 : ℕ) : ℝ)) :=
      tsum_nonneg fun _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _
    have hk2_mem : (2 : ℕ) ∈ Finset.Icc 2 8 := by decide
    have hk2_val : ((2 ^ 2 : ℕ) : ℝ) ^
        (((8 : ℝ) - (pruningLayer 2 4 2 2 : ℝ)) * (((2 : ℕ) : ℝ) + 1) / ((2 : ℕ) : ℝ)) =
        (1 / 64 : ℝ) := by
      rw [pruningLayer_ce (k := 2) (by omega), rpow_four_three_halves]
      have hexp : ((8 : ℝ) - ((2 * 2 + 6 : ℕ) : ℝ)) * 3 = -((6 : ℕ) : ℝ) := by push_cast; ring
      rw [hexp, Real.rpow_neg (by norm_num), Real.rpow_natCast]; norm_num
    have hfin_ge : (1 / 64 : ℝ) ≤ ∑ k ∈ Finset.Icc 2 8, ((2 ^ 2 : ℕ) : ℝ) ^
        (((8 : ℝ) - (pruningLayer 2 4 2 k : ℝ)) * (((2 : ℕ) : ℝ) + 1) / ((2 : ℕ) : ℝ)) := by
      calc (1 / 64 : ℝ) = ((2 ^ 2 : ℕ) : ℝ) ^
            (((8 : ℝ) - (pruningLayer 2 4 2 2 : ℝ)) * (((2 : ℕ) : ℝ) + 1) / ((2 : ℕ) : ℝ)) :=
            hk2_val.symm
        _ ≤ _ := Finset.single_le_sum
            (f := fun k ↦ ((2 ^ 2 : ℕ) : ℝ) ^
              (((8 : ℝ) - (pruningLayer 2 4 2 k : ℝ)) * (((2 : ℕ) : ℝ) + 1) / ((2 : ℕ) : ℝ)))
            (fun _ _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _) hk2_mem
    linarith
  have hlt : 3 * (2 : ℝ) ^ (-(2 : ℤ)) * pruningErrorSeries 2 2 4 2 <
      3 * cubePruningError 2 2 4 2 1 := by
    rw [hser]; norm_num at hcube_ge ⊢; linarith
  refine ⟨hlt, ?_⟩
  obtain ⟨idx, hidx_surv, hvol_lt⟩ := measure_cC_cubes_factor_three_counterexample
  refine ⟨idx, hidx_surv, hvol_lt.trans_le ?_⟩
  gcongr

end FactorThreeCounterexample

end Papers.arxiv_2310_01947
