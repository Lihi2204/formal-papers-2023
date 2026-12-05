module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Henna Koivusalo, Jason Levesley, Benjamin Ward, Xintian Zhang, "The dimension of the set of
psi-badly approximable points in all ambient dimensions; on a question of Beresnevich and Velani",
arXiv:2310.01947 (v1), https://arxiv.org/abs/2310.01947. Original paper copyright (c) 2023 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2310_01947.Defs
public import Papers.arxiv_2310_01947.GridCubes
public import Papers.arxiv_2310_01947.SimplexLemma

import Mathlib.Data.Nat.Log

/-!
# Delayed-Pruning Cantor Set $\mathcal{C}^\tau(N)$

Formalization of the delayed-pruning Cantor set $\mathcal{C}^\tau(N)$ on $[0, 1]^d$ avoiding all
dangerous rational balls $B(p/q, c_N q^{-(1 + \tau)})$, built on the nested grid cubes from
`Papers.«arxiv-2310.01947».GridCubes` and the Simplex Lemma from
`Papers.«arxiv-2310.01947».SimplexLemma`.

## Main declarations

- `cubeRationals`, `cubeAffineSpan`, `cubeHyperplaneSet`, `exists_hyperplane_cubeAffineSpan`,
  `exists_hyperplane_cubeHyperplaneSet`: minimal affine subspaces $L \in \mathcal{L}_n$ spanned
  by rational points $1 \le q < N^n$ inside each level-$n$ cube, bounded in dimension by the
  Simplex Lemma.
- `pruningLayer`, `pruningDelta`, `dangerConst`, `thickenedHyperplane`,
  `activeHyperplaneIndices`, `survivingCubes`, `prunedCantorSet`: delayed-pruning layer $\ell(n)$,
  thickening radius $\delta(n)$, dangerous-ball constant $c_N$, active hyperplanes
  $\mathcal{L}_n^*$, surviving cubes $\mathcal{S}_{\ell(n)}$, and $\mathcal{C}^\tau(N)$.
- `clamping_mem_inter_gridCube`, `ratPoint_mem_unitCube_of_ball_inter_nonempty`: coordinatewise
  clamping lemma and boundary confinement of dangerous rational centers.
- `prunedCantorSet_disjoint_ratBalls`, `prunedCantorSet_disjoint_wellApproxCube`: disjointness
  of $\mathcal{C}^\tau(N)$ from all dangerous balls $B(p/q, c_N q^{-(1+\tau)})$ and from
  $\mathcal{W}_d(c_N \psi_\tau)$.

## Source correspondence

`compiler.tex` (`arXiv:2310.01947v1`), Section `\label{cC(N)}`
(lines 485–626):
- Steps 2–3 (hyperplanes $\mathcal{L}_n$): `cubeRationals`, `cubeAffineSpan`,
  `cubeHyperplaneSet`, `exists_hyperplane_cubeHyperplaneSet`.
- Step 4 (initial parameters $c_N$, $\delta(1)$, $\ell(1)$): `dangerConst`, `pruningDelta`,
  `pruningLayer`.
- Step 5 (thickened hyperplanes, $\mathcal{L}_n^*$, $\mathcal{S}_{\ell(n)}$):
  `thickenedHyperplane`, `activeHyperplaneIndices`, `survivingCubes`.
- Step 6 ($\mathcal{C}^\tau(N)$): `prunedCantorSet`.
- Lemma 2 ($\mathcal{C}^\tau(N)$ avoids dangerous balls, lines 590–625):
  `prunedCantorSet_disjoint_ratBalls`, `prunedCantorSet_disjoint_wellApproxCube`.

-/

@[expose] public section

namespace Papers.arxiv_2310_01947

open Filter Finset MeasureTheory Metric Set
open scoped ENNReal Topology

/-! ### 1. Minimal Affine Subspaces of Rational Points inside Grid Cubes -/

section MinimalHyperplanes

/-- Rational points inside `gridCube t M n idx` with denominator `1 ≤ q < (M ^ d) ^ n`. -/
noncomputable def cubeRationals {d : ℕ} (t M n : ℕ)
    (idx : Fin d → Fin (gridCount d t M n)) : Set (Fin d → ℝ) :=
  {x ∈ gridCube t M n idx |
    ∃ (p : Fin d → ℤ) (q : ℕ), 1 ≤ q ∧ q < (M ^ d) ^ n ∧ x = ratPoint p q}

/-- Explicit formula for `cubeRationals`. -/
theorem cubeRationals_def {d : ℕ} (t M n : ℕ) (idx : Fin d → Fin (gridCount d t M n)) :
    cubeRationals t M n idx =
      {x ∈ gridCube t M n idx |
        ∃ (p : Fin d → ℤ) (q : ℕ), 1 ≤ q ∧ q < (M ^ d) ^ n ∧ x = ratPoint p q} :=
  rfl

@[simp, grind =]
theorem mem_cubeRationals_iff {d : ℕ} {t M n : ℕ} {idx : Fin d → Fin (gridCount d t M n)}
    {x : Fin d → ℝ} :
    x ∈ cubeRationals t M n idx ↔
      x ∈ gridCube t M n idx ∧
        ∃ (p : Fin d → ℤ) (q : ℕ), 1 ≤ q ∧ q < (M ^ d) ^ n ∧ x = ratPoint p q :=
  Iff.rfl

/-- Minimal affine subspace `affineSpan ℝ (cubeRationals t M n idx)` containing all rational
points of denominator `1 ≤ q < (M ^ d) ^ n` inside `gridCube t M n idx`. -/
noncomputable def cubeAffineSpan {d : ℕ} (t M n : ℕ)
    (idx : Fin d → Fin (gridCount d t M n)) : AffineSubspace ℝ (Fin d → ℝ) :=
  affineSpan ℝ (cubeRationals t M n idx)

/-- Explicit formula for `cubeAffineSpan`. -/
theorem cubeAffineSpan_def {d : ℕ} (t M n : ℕ) (idx : Fin d → Fin (gridCount d t M n)) :
    cubeAffineSpan t M n idx = affineSpan ℝ (cubeRationals t M n idx) :=
  rfl

/-- The hyperplane slice `L ∈ \mathcal{L}_n` associated to `gridCube t M n idx`: the minimal
affine subspace intersected with the cube. -/
noncomputable def cubeHyperplaneSet {d : ℕ} (t M n : ℕ)
    (idx : Fin d → Fin (gridCount d t M n)) : Set (Fin d → ℝ) :=
  (cubeAffineSpan t M n idx : Set (Fin d → ℝ)) ∩ gridCube t M n idx

/-- Explicit formula for `cubeHyperplaneSet`. -/
theorem cubeHyperplaneSet_def {d : ℕ} (t M n : ℕ) (idx : Fin d → Fin (gridCount d t M n)) :
    cubeHyperplaneSet t M n idx =
      (cubeAffineSpan t M n idx : Set (Fin d → ℝ)) ∩ gridCube t M n idx :=
  rfl

/-- Any rational point in `gridCube t M n idx` with `1 ≤ q < (M ^ d) ^ n` lies in
`cubeHyperplaneSet t M n idx`. -/
theorem ratPoint_mem_cubeHyperplaneSet {d : ℕ} {t M n : ℕ}
    {idx : Fin d → Fin (gridCount d t M n)} {p : Fin d → ℤ} {q : ℕ}
    (hx : ratPoint p q ∈ gridCube t M n idx) (hq1 : 1 ≤ q) (hq2 : q < (M ^ d) ^ n) :
    ratPoint p q ∈ cubeHyperplaneSet t M n idx :=
  ⟨subset_affineSpan ℝ (cubeRationals t M n idx) ⟨hx, p, q, hq1, hq2, rfl⟩, hx⟩

/-- Every `cubeHyperplaneSet` is contained in its defining `gridCube`. -/
theorem cubeHyperplaneSet_subset_gridCube {d : ℕ} (t M n : ℕ)
    (idx : Fin d → Fin (gridCount d t M n)) :
    cubeHyperplaneSet t M n idx ⊆ gridCube t M n idx :=
  inter_subset_right

/-- Every `cubeHyperplaneSet` is contained in `cubeAffineSpan`. -/
theorem cubeHyperplaneSet_subset_cubeAffineSpan {d : ℕ} (t M n : ℕ)
    (idx : Fin d → Fin (gridCount d t M n)) :
    cubeHyperplaneSet t M n idx ⊆ (cubeAffineSpan t M n idx : Set (Fin d → ℝ)) :=
  inter_subset_left

/-- Any integer base split `t` with `d! < t^d` satisfies `2 ≤ t`. -/
theorem two_le_of_factorial_lt_pow {d t : ℕ} (ht_fac : d.factorial < t ^ d) :
    2 ≤ t := by
  by_contra hlt
  have ht1 : t ≤ 1 := by omega
  have hpow : t ^ d ≤ 1 := by
    calc t ^ d ≤ 1 ^ d := Nat.pow_le_pow_left ht1 d
      _ = 1 := one_pow d
  have hfac : 1 ≤ d.factorial := Nat.factorial_pos d
  omega

/-- Existence of an integer base split `t ≥ 2` satisfying `d! < t^d` for every `d ≥ 1`. -/
theorem exists_baseSplit_factorial_lt_pow {d : ℕ} (hd : 1 ≤ d) :
    ∃ t : ℕ, 2 ≤ t ∧ d.factorial < t ^ d := by
  refine ⟨d.factorial + 1, by have := Nat.factorial_pos d; omega, ?_⟩
  calc d.factorial < d.factorial + 1 := Nat.lt_succ_self _
    _ = (d.factorial + 1) ^ 1 := (pow_one _).symm
    _ ≤ (d.factorial + 1) ^ d := Nat.pow_le_pow_right (Nat.succ_pos _) hd

private lemma volume_gridCube_lt_simplexBound {d t M : ℕ} (ht : 0 < t)
    (ht_fac : d.factorial < t ^ d) (hM : 0 < M) (n : ℕ)
    (idx : Fin d → Fin (gridCount d t M n)) :
    volume (gridCube t M n idx) <
      ENNReal.ofReal ((d.factorial : ℝ)⁻¹ * ((((M ^ d) ^ n : ℕ) : ℝ) ^ (d + 1))⁻¹) := by
  have hfac_pos : (0 : ℝ) < d.factorial := Nat.cast_pos.2 (Nat.factorial_pos d)
  have htd_pos : (0 : ℝ) < (t ^ d : ℕ) := Nat.cast_pos.2 (pow_pos ht d)
  have hinv_lt : ((t ^ d : ℕ) : ℝ)⁻¹ < (d.factorial : ℝ)⁻¹ :=
    (inv_lt_inv₀ htd_pos hfac_pos).2 (Nat.cast_lt.2 ht_fac)
  have hQ_pos : (0 : ℝ) < (((M ^ d) ^ n : ℕ) : ℝ) ^ (d + 1) :=
    pow_pos (Nat.cast_pos.2 (pow_pos (pow_pos hM d) n)) _
  have hvol_eq : (t : ℝ) ^ (-(d : ℤ)) * ((M ^ d : ℕ) : ℝ) ^ (-((n * (d + 1) : ℕ) : ℤ)) =
      ((t ^ d : ℕ) : ℝ)⁻¹ * ((((M ^ d) ^ n : ℕ) : ℝ) ^ (d + 1))⁻¹ := by
    rw [zpow_neg, zpow_natCast, zpow_neg, zpow_natCast]
    push_cast
    rw [pow_mul]
  have hlt : (t : ℝ) ^ (-(d : ℤ)) * ((M ^ d : ℕ) : ℝ) ^ (-((n * (d + 1) : ℕ) : ℤ)) <
      (d.factorial : ℝ)⁻¹ * ((((M ^ d) ^ n : ℕ) : ℝ) ^ (d + 1))⁻¹ := by
    rw [hvol_eq]
    exact mul_lt_mul_of_pos_right hinv_lt (inv_pos.2 hQ_pos)
  rw [volume_gridCube]
  exact ENNReal.ofReal_lt_ofReal_iff (mul_pos (inv_pos.2 hfac_pos) (inv_pos.2 hQ_pos)) |>.2 hlt

/-- Simplex Lemma applied to `gridCube t M n idx`: when `1 ≤ d`, `0 < t`, `d! < t^d`, and
`1 ≤ M`, `cubeAffineSpan t M n idx` has direction dimension strictly less than `d` and is
contained in a codimension-`1` affine hyperplane. -/
theorem exists_hyperplane_cubeAffineSpan {d t M : ℕ} (hd : 1 ≤ d) (ht : 0 < t)
    (ht_fac : d.factorial < t ^ d) (hM : 1 ≤ M) (n : ℕ)
    (idx : Fin d → Fin (gridCount d t M n)) :
    cubeAffineSpan t M n idx ≠ ⊤ ∧
      Module.finrank ℝ (cubeAffineSpan t M n idx).direction < d ∧
      ∃ H : AffineSubspace ℝ (Fin d → ℝ),
        Module.finrank ℝ H.direction + 1 = d ∧
          (cubeAffineSpan t M n idx : Set (Fin d → ℝ)) ⊆ (H : Set (Fin d → ℝ)) := by
  have hvol := volume_gridCube_lt_simplexBound ht ht_fac hM n idx
  obtain ⟨hne, _, H, hHdim, hSH⟩ :=
    simplex_lemma_affineSpan hd (convex_gridCube t M n idx) (Or.inl hvol)
  have hsubS : cubeRationals t M n idx ⊆
      {x ∈ gridCube t M n idx |
        ∃ (p : Fin d → ℤ) (q : ℕ),
          1 ≤ q ∧ q ≤ (M ^ d) ^ n ∧ x = fun j ↦ (p j : ℝ) / (q : ℝ)} := by
    rintro x ⟨hx, p, q, hq1, hq2, rfl⟩
    exact ⟨hx, p, q, hq1, hq2.le, rfl⟩
  have hleH : cubeAffineSpan t M n idx ≤ H := affineSpan_le.2 (hsubS.trans hSH)
  have hle_top : cubeAffineSpan t M n idx ≤ affineSpan ℝ
      {x ∈ gridCube t M n idx |
        ∃ (p : Fin d → ℤ) (q : ℕ),
          1 ≤ q ∧ q ≤ (M ^ d) ^ n ∧ x = fun j ↦ (p j : ℝ) / (q : ℝ)} :=
    affineSpan_mono ℝ hsubS
  refine ⟨fun htop ↦ hne (top_le_iff.1 (htop ▸ hle_top)), ?_, H, hHdim, hleH⟩
  have hdir : (cubeAffineSpan t M n idx).direction ≤ H.direction :=
    AffineSubspace.direction_le hleH
  have hfin := Submodule.finrank_mono hdir
  omega

/-- Every `cubeHyperplaneSet` is contained in a codimension-`1` affine hyperplane when `1 ≤ d`,
`0 < t`, `d! < t^d`, and `1 ≤ M`. -/
theorem exists_hyperplane_cubeHyperplaneSet {d t M : ℕ} (hd : 1 ≤ d) (ht : 0 < t)
    (ht_fac : d.factorial < t ^ d) (hM : 1 ≤ M) (n : ℕ)
    (idx : Fin d → Fin (gridCount d t M n)) :
    ∃ H : AffineSubspace ℝ (Fin d → ℝ),
      Module.finrank ℝ H.direction + 1 = d ∧
        cubeHyperplaneSet t M n idx ⊆ (H : Set (Fin d → ℝ)) := by
  obtain ⟨_, _, H, hHdim, hH⟩ := exists_hyperplane_cubeAffineSpan hd ht ht_fac hM n idx
  exact ⟨H, hHdim, (cubeHyperplaneSet_subset_cubeAffineSpan t M n idx).trans hH⟩

end MinimalHyperplanes

/-! ### 2. Delayed-Pruning Parameters and Cantor Set Construction -/

section DelayedPruningConstruction

/-- Delayed-pruning refinement layer $\ell(n) = \lfloor (n - 1 + u) \frac{(1 + \tau) d}{d + 1}
\rfloor$ for $n \ge 1$, and $\ell(0) = 0$. -/
noncomputable def pruningLayer (d u : ℕ) (τ : ℝ) (n : ℕ) : ℕ :=
  if n = 0 then 0 else ⌊((n - 1 + u : ℕ) : ℝ) * ((1 + τ) * (d : ℝ) / ((d : ℝ) + 1))⌋₊

/-- Explicit formula for `pruningLayer`. -/
theorem pruningLayer_def (d u : ℕ) (τ : ℝ) (n : ℕ) :
    pruningLayer d u τ n =
      if n = 0 then 0 else ⌊((n - 1 + u : ℕ) : ℝ) * ((1 + τ) * (d : ℝ) / ((d : ℝ) + 1))⌋₊ :=
  rfl

@[simp]
theorem pruningLayer_zero (d u : ℕ) (τ : ℝ) : pruningLayer d u τ 0 = 0 :=
  rfl

/-- Explicit formula for `pruningLayer` at `n ≥ 1`. -/
theorem pruningLayer_of_pos (d u : ℕ) (τ : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    pruningLayer d u τ n =
      ⌊((n - 1 + u : ℕ) : ℝ) * ((1 + τ) * (d : ℝ) / ((d : ℝ) + 1))⌋₊ := by
  simp [pruningLayer, show n ≠ 0 by omega]

/-- For `1 ≤ d` and `τ > 1 / d`, the delayed-pruning ratio `(1 + τ) * d / (d + 1)` exceeds `1`. -/
theorem one_lt_pruningRatio {d : ℕ} {τ : ℝ} (hd : 1 ≤ d) (hτ : (d : ℝ)⁻¹ < τ) :
    1 < (1 + τ) * (d : ℝ) / ((d : ℝ) + 1) := by
  have hdR : (0 : ℝ) < d := Nat.cast_pos.2 hd
  have h1 : 1 < τ * (d : ℝ) := (inv_lt_iff_one_lt_mul₀ hdR).1 hτ
  rw [one_lt_div (by positivity)]
  linarith

/-- Linear excess lower bound `(n : ℝ) * ρ + 2 < (pruningLayer d u τ n : ℝ) - n` for `n ≥ 1`,
where `ρ = (1 + τ) * d / (d + 1) - 1 > 0`. -/
theorem pruningLayer_sub_self_linear {d u : ℕ} {τ : ℝ} (hd : 1 ≤ d) (hu : 3 < u)
    (hτ : (d : ℝ)⁻¹ < τ) {n : ℕ} (hn : 1 ≤ n) :
    (n : ℝ) * ((1 + τ) * (d : ℝ) / ((d : ℝ) + 1) - 1) + 2 <
      (pruningLayer d u τ n : ℝ) - (n : ℝ) := by
  set c : ℝ := (1 + τ) * (d : ℝ) / ((d : ℝ) + 1)
  have hc : 1 < c := one_lt_pruningRatio hd hτ
  have hu3 : (3 : ℝ) ≤ ((u - 1 : ℕ) : ℝ) := by
    have : 3 ≤ u - 1 := by omega
    exact_mod_cast this
  have hcast : ((n - 1 + u : ℕ) : ℝ) = (n : ℝ) + ((u - 1 : ℕ) : ℝ) := by
    have hnat : n - 1 + u = n + (u - 1) := by omega
    rw [hnat, Nat.cast_add]
  have hfl : ((n - 1 + u : ℕ) : ℝ) * c - 1 < (pruningLayer d u τ n : ℝ) := by
    rw [pruningLayer_of_pos d u τ hn]
    linarith [Nat.lt_floor_add_one (((n - 1 + u : ℕ) : ℝ) * c)]
  have hlin : (n : ℝ) * (c - 1) + 2 ≤ ((n - 1 + u : ℕ) : ℝ) * c - 1 - (n : ℝ) := by
    rw [hcast]
    nlinarith
  linarith

/-- For `1 ≤ d`, `3 < u`, `τ > 1 / d`, and `1 ≤ n`, `n + 3 ≤ pruningLayer d u τ n`. -/
theorem add_three_le_pruningLayer {d u : ℕ} {τ : ℝ} (hd : 1 ≤ d) (hu : 3 < u)
    (hτ : (d : ℝ)⁻¹ < τ) {n : ℕ} (hn : 1 ≤ n) :
    n + 3 ≤ pruningLayer d u τ n := by
  have hc : 0 < (1 + τ) * (d : ℝ) / ((d : ℝ) + 1) - 1 :=
    sub_pos.2 (one_lt_pruningRatio hd hτ)
  have hlin := pruningLayer_sub_self_linear hd hu hτ hn
  have hnn : 0 ≤ (n : ℝ) * ((1 + τ) * (d : ℝ) / ((d : ℝ) + 1) - 1) :=
    mul_nonneg (Nat.cast_nonneg n) hc.le
  have hltR : ((n + 2 : ℕ) : ℝ) < (pruningLayer d u τ n : ℝ) := by
    push_cast
    linarith
  exact Nat.cast_lt.1 hltR

/-- Strict monotonicity of `pruningLayer d u τ` under `1 ≤ d`, `3 < u`, `τ > 1 / d`. -/
theorem pruningLayer_strictMono {d u : ℕ} {τ : ℝ} (hd : 1 ≤ d) (hu : 3 < u)
    (hτ : (d : ℝ)⁻¹ < τ) :
    StrictMono (pruningLayer d u τ) := by
  refine strictMono_nat_of_lt_succ fun n ↦ ?_
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [pruningLayer_zero]
    have h4 := add_three_le_pruningLayer hd hu hτ (n := 1) le_rfl
    exact lt_of_lt_of_le (by omega) h4
  · rw [pruningLayer_of_pos d u τ hn, pruningLayer_of_pos d u τ (Nat.le_succ_of_le hn)]
    set c : ℝ := (1 + τ) * (d : ℝ) / ((d : ℝ) + 1)
    have hc : 1 < c := one_lt_pruningRatio hd hτ
    have hcast : ((n + 1 - 1 + u : ℕ) : ℝ) = ((n - 1 + u : ℕ) : ℝ) + 1 := by
      have : n + 1 - 1 + u = n - 1 + u + 1 := by omega
      rw [this, Nat.cast_add, Nat.cast_one]
    have harg_nn : 0 ≤ ((n - 1 + u : ℕ) : ℝ) * c :=
      mul_nonneg (Nat.cast_nonneg _) (le_trans zero_le_one hc.le)
    have hle : ((n - 1 + u : ℕ) : ℝ) * c + 1 ≤ ((n + 1 - 1 + u : ℕ) : ℝ) * c := by
      rw [hcast]
      linarith
    have hfl_add : ⌊((n - 1 + u : ℕ) : ℝ) * c⌋₊ + 1 ≤ ⌊((n + 1 - 1 + u : ℕ) : ℝ) * c⌋₊ := by
      rw [← Nat.floor_add_one harg_nn]
      exact Nat.floor_mono hle
    simpa [Nat.succ_eq_add_one] using Nat.lt_of_succ_le hfl_add

/-- Monotonicity of `pruningLayer d u τ`. -/
theorem pruningLayer_mono {d u : ℕ} {τ : ℝ} (hd : 1 ≤ d) (hu : 3 < u)
    (hτ : (d : ℝ)⁻¹ < τ) :
    Monotone (pruningLayer d u τ) :=
  (pruningLayer_strictMono hd hu hτ).monotone

/-- Step growth bound `pruningLayer m + (n - m) ≤ pruningLayer n` for `m ≤ n`. -/
theorem le_pruningLayer_add {d u : ℕ} {τ : ℝ} (hd : 1 ≤ d) (hu : 3 < u)
    (hτ : (d : ℝ)⁻¹ < τ) {m n : ℕ} (hmn : m ≤ n) :
    pruningLayer d u τ m + (n - m) ≤ pruningLayer d u τ n := by
  have hst := pruningLayer_strictMono hd hu hτ
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 := ih (Nat.le_add_right m k)
    have h2 : pruningLayer d u τ (m + k) < pruningLayer d u τ (m + k + 1) :=
      hst (Nat.lt_succ_self _)
    rw [← add_assoc]
    omega

/-- Existence of a positive linear rate `ρ > 0` with `n * ρ ≤ ℓ(n) - n` for all `n ≥ 1`. -/
theorem exists_pos_mul_le_pruningLayer_sub {d u : ℕ} {τ : ℝ} (hd : 1 ≤ d) (hu : 3 < u)
    (hτ : (d : ℝ)⁻¹ < τ) :
    ∃ ρ > 0, ∀ {n : ℕ}, 1 ≤ n → (n : ℝ) * ρ ≤ (pruningLayer d u τ n : ℝ) - (n : ℝ) := by
  refine ⟨(1 + τ) * (d : ℝ) / ((d : ℝ) + 1) - 1,
    sub_pos.2 (one_lt_pruningRatio hd hτ), fun hn ↦ ?_⟩
  linarith [pruningLayer_sub_self_linear hd hu hτ hn]

/-- Thickening radius $\delta(n) = t^{-1} N^{-(n - 1 + u)(1 + \tau)}$ at pruning stage `n`. -/
noncomputable def pruningDelta (t N u : ℕ) (τ : ℝ) (n : ℕ) : ℝ :=
  (t : ℝ)⁻¹ * (N : ℝ) ^ (-(((n - 1 + u : ℕ) : ℝ) * (1 + τ)))

/-- Explicit formula for `pruningDelta`. -/
theorem pruningDelta_def (t N u : ℕ) (τ : ℝ) (n : ℕ) :
    pruningDelta t N u τ n = (t : ℝ)⁻¹ * (N : ℝ) ^ (-(((n - 1 + u : ℕ) : ℝ) * (1 + τ))) :=
  rfl

/-- Dangerous-ball radius constant $c_N = t^{-1} N^{-u(1 + \tau)}$. -/
noncomputable def dangerConst (t N u : ℕ) (τ : ℝ) : ℝ :=
  (t : ℝ)⁻¹ * (N : ℝ) ^ (-((u : ℝ) * (1 + τ)))

/-- Explicit formula for `dangerConst`. -/
theorem dangerConst_def (t N u : ℕ) (τ : ℝ) :
    dangerConst t N u τ = (t : ℝ)⁻¹ * (N : ℝ) ^ (-((u : ℝ) * (1 + τ))) :=
  rfl

@[simp]
theorem pruningDelta_one (t N u : ℕ) (τ : ℝ) :
    pruningDelta t N u τ 1 = dangerConst t N u τ := by
  simp [pruningDelta, dangerConst]

/-- Positivity of `pruningDelta` when `0 < t` and `0 < N`. -/
theorem pruningDelta_pos {t N : ℕ} (ht : 0 < t) (hN : 0 < N) (u : ℕ) (τ : ℝ) (n : ℕ) :
    0 < pruningDelta t N u τ n :=
  mul_pos (inv_pos.2 (Nat.cast_pos.2 ht)) (Real.rpow_pos_of_pos (Nat.cast_pos.2 hN) _)

/-- Positivity of `dangerConst` when `0 < t` and `0 < N`. -/
theorem dangerConst_pos {t N : ℕ} (ht : 0 < t) (hN : 0 < N) (u : ℕ) (τ : ℝ) :
    0 < dangerConst t N u τ :=
  mul_pos (inv_pos.2 (Nat.cast_pos.2 ht)) (Real.rpow_pos_of_pos (Nat.cast_pos.2 hN) _)

/-- Upper bound `dangerConst t N u τ ≤ 1` when `0 < t`, `1 ≤ N`, and `0 ≤ 1 + τ`. -/
theorem dangerConst_le_one {t N : ℕ} (ht : 0 < t) (hN : 1 ≤ N) (u : ℕ) {τ : ℝ}
    (hτ : 0 ≤ 1 + τ) :
    dangerConst t N u τ ≤ 1 := by
  have ht1 : (1 : ℝ) ≤ (t : ℝ) := Nat.one_le_cast.2 ht
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.2 hN
  have h1 : (t : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ ht1
  have h2 : (N : ℝ) ^ (-((u : ℝ) * (1 + τ))) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hN1 (neg_nonpos.2 (mul_nonneg (Nat.cast_nonneg u) hτ))
  calc dangerConst t N u τ
      ≤ (t : ℝ)⁻¹ * 1 := mul_le_mul_of_nonneg_left h2 (inv_nonneg.2 (Nat.cast_nonneg t))
    _ = (t : ℝ)⁻¹ := mul_one _
    _ ≤ 1 := h1

/-- Strict upper bound `dangerConst t N u τ < 1` when `2 ≤ t`, `1 ≤ N`, and `0 ≤ 1 + τ`. -/
theorem dangerConst_lt_one {t N : ℕ} (ht : 2 ≤ t) (hN : 1 ≤ N) (u : ℕ) {τ : ℝ}
    (hτ : 0 ≤ 1 + τ) :
    dangerConst t N u τ < 1 := by
  have ht1 : (1 : ℝ) < (t : ℝ) := by exact_mod_cast (show 1 < t by omega)
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.2 hN
  have h1 : (t : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ ht1
  have h2 : (N : ℝ) ^ (-((u : ℝ) * (1 + τ))) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hN1 (neg_nonpos.2 (mul_nonneg (Nat.cast_nonneg u) hτ))
  calc dangerConst t N u τ
      ≤ (t : ℝ)⁻¹ * 1 := mul_le_mul_of_nonneg_left h2 (inv_nonneg.2 (Nat.cast_nonneg t))
    _ = (t : ℝ)⁻¹ := mul_one _
    _ < 1 := h1

/-- Radius comparison `c_N q^{-(1 + τ)} ≤ δ(k)` whenever `N ^ (k - 1) ≤ q`. -/
theorem dangerConst_mul_rpow_le_pruningDelta {t N u : ℕ} {τ : ℝ}
    (hN : 1 ≤ N) (hτ : 0 ≤ 1 + τ) {k q : ℕ} (hq : N ^ (k - 1) ≤ q) :
    dangerConst t N u τ * (q : ℝ) ^ (-(1 + τ)) ≤ pruningDelta t N u τ k := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have hNk_pos : (0 : ℝ) < ((N ^ (k - 1) : ℕ) : ℝ) := Nat.cast_pos.2 (pow_pos hN _)
  have hrpow_le : (q : ℝ) ^ (-(1 + τ)) ≤ ((N ^ (k - 1) : ℕ) : ℝ) ^ (-(1 + τ)) :=
    Real.rpow_le_rpow_of_nonpos hNk_pos (Nat.cast_le.2 hq) (neg_nonpos.2 hτ)
  have hmul : dangerConst t N u τ * (q : ℝ) ^ (-(1 + τ)) ≤
      dangerConst t N u τ * ((N ^ (k - 1) : ℕ) : ℝ) ^ (-(1 + τ)) :=
    mul_le_mul_of_nonneg_left hrpow_le
      (mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg t)) (Real.rpow_nonneg hNpos.le _))
  refine hmul.trans_eq ?_
  rw [dangerConst_def, pruningDelta_def, mul_assoc, Nat.cast_pow, ← Real.rpow_natCast (N : ℝ),
    ← Real.rpow_mul hNpos.le, ← Real.rpow_add hNpos]
  congr 2
  have hcast : ((k - 1 + u : ℕ) : ℝ) = (u : ℝ) + ((k - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_add, add_comm]
  rw [hcast]
  ring

/-- Key comparison `δ(n) ≤ gridSide d t M (ℓ(n))` for all `n ≥ 1`. -/
theorem pruningDelta_le_gridSide {d t M u : ℕ} {τ : ℝ}
    (hd : 1 ≤ d) (hM : 1 ≤ M) (hτ : 0 ≤ 1 + τ) {n : ℕ} (hn : 1 ≤ n) :
    pruningDelta t (M ^ d) u τ n ≤ gridSide d t M (pruningLayer d u τ n) := by
  have hd_pos : 0 < d := hd
  have hdR : (0 : ℝ) < d := Nat.cast_pos.2 hd_pos
  have hN1 : (1 : ℝ) ≤ ((M ^ d : ℕ) : ℝ) := by
    have : 1 ≤ M ^ d := one_le_pow₀ hM
    exact_mod_cast this
  rw [pruningDelta_def, gridSide_eq_rpow hd_pos hM]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 (Nat.cast_nonneg t))
  refine Real.rpow_le_rpow_of_exponent_le hN1 ?_
  rw [pruningLayer_of_pos d u τ hn]
  have harg_nn : 0 ≤ ((n - 1 + u : ℕ) : ℝ) * ((1 + τ) * (d : ℝ) / ((d : ℝ) + 1)) :=
    mul_nonneg (Nat.cast_nonneg _) (div_nonneg (mul_nonneg hτ hdR.le) (by positivity))
  have hfl : (⌊((n - 1 + u : ℕ) : ℝ) * ((1 + τ) * (d : ℝ) / ((d : ℝ) + 1))⌋₊ : ℝ) ≤
      ((n - 1 + u : ℕ) : ℝ) * ((1 + τ) * (d : ℝ) / ((d : ℝ) + 1)) :=
    Nat.floor_le harg_nn
  have hdiv : ((⌊((n - 1 + u : ℕ) : ℝ) * ((1 + τ) * (d : ℝ) / ((d : ℝ) + 1))⌋₊ : ℝ) *
      ((d : ℝ) + 1) / (d : ℝ)) ≤ ((n - 1 + u : ℕ) : ℝ) * (1 + τ) := by
    calc (⌊((n - 1 + u : ℕ) : ℝ) * ((1 + τ) * (d : ℝ) / ((d : ℝ) + 1))⌋₊ : ℝ) *
          ((d : ℝ) + 1) / (d : ℝ)
        ≤ (((n - 1 + u : ℕ) : ℝ) * ((1 + τ) * (d : ℝ) / ((d : ℝ) + 1))) *
            ((d : ℝ) + 1) / (d : ℝ) := by
          gcongr
      _ = ((n - 1 + u : ℕ) : ℝ) * (1 + τ) := by
          field_simp [hdR.ne', (show (d : ℝ) + 1 ≠ 0 by positivity)]
  linarith

/-- The `δ`-thickened hyperplane slice `L^δ = {x ∈ I' | ∃ a ∈ L, dist x a ≤ δ}` inside
`gridCube t M n idx`. -/
noncomputable def thickenedHyperplane {d : ℕ} (t M n : ℕ)
    (idx : Fin d → Fin (gridCount d t M n)) (δ : ℝ) : Set (Fin d → ℝ) :=
  {x ∈ gridCube t M n idx | ∃ a ∈ cubeHyperplaneSet t M n idx, dist x a ≤ δ}

/-- Explicit formula for `thickenedHyperplane`. -/
theorem thickenedHyperplane_def {d : ℕ} (t M n : ℕ)
    (idx : Fin d → Fin (gridCount d t M n)) (δ : ℝ) :
    thickenedHyperplane t M n idx δ =
      {x ∈ gridCube t M n idx | ∃ a ∈ cubeHyperplaneSet t M n idx, dist x a ≤ δ} :=
  rfl

@[simp, grind =]
theorem mem_thickenedHyperplane_iff {d : ℕ} {t M n : ℕ}
    {idx : Fin d → Fin (gridCount d t M n)} {δ : ℝ} {x : Fin d → ℝ} :
    x ∈ thickenedHyperplane t M n idx δ ↔
      x ∈ gridCube t M n idx ∧ ∃ a ∈ cubeHyperplaneSet t M n idx, dist x a ≤ δ :=
  Iff.rfl

/-- Every `thickenedHyperplane` is contained in its defining `gridCube`. -/
theorem thickenedHyperplane_subset_gridCube {d : ℕ} (t M n : ℕ)
    (idx : Fin d → Fin (gridCount d t M n)) (δ : ℝ) :
    thickenedHyperplane t M n idx δ ⊆ gridCube t M n idx :=
  fun _ hx ↦ hx.1

/-- If a hyperplane `H` contains `cubeHyperplaneSet t M n idx`, then `thickenedHyperplane` is
contained in the `δ`-neighborhood of `H` inside `gridCube t M n idx`. -/
theorem thickenedHyperplane_subset_thickenedAffine {d : ℕ} {t M n : ℕ}
    {idx : Fin d → Fin (gridCount d t M n)} {δ : ℝ} {H : AffineSubspace ℝ (Fin d → ℝ)}
    (hH : cubeHyperplaneSet t M n idx ⊆ (H : Set (Fin d → ℝ))) :
    thickenedHyperplane t M n idx δ ⊆
      {x ∈ gridCube t M n idx | ∃ a ∈ H, dist x a ≤ δ} := by
  rintro x ⟨hx, a, ha, hdist⟩
  exact ⟨hx, a, hH ha, hdist⟩

/-- Surviving grid cubes $\mathcal{S}_{\ell(n)}$ at pruning stage `n : ℕ`.
Stage `0` keeps all level-`0` cubes; stage `n + 1` keeps all level-$\ell(n + 1)$ subcubes of
stage-`n` surviving cubes that are disjoint from all active thickened hyperplanes at level
`n + 1`. -/
noncomputable def survivingCubes (d t M u : ℕ) (τ : ℝ) :
    (n : ℕ) → Finset (Fin d → Fin (gridCount d t M (pruningLayer d u τ n)))
  | 0 => Finset.univ
  | n + 1 => by
    classical
    let prev := survivingCubes d t M u τ n
    let prevUnion : Set (Fin d → ℝ) :=
      ⋃ idx ∈ prev, gridCube t M (pruningLayer d u τ n) idx
    let active : Finset (Fin d → Fin (gridCount d t M (n + 1))) :=
      Finset.univ.filter fun idx' ↦
        ∃ (p : Fin d → ℤ) (q : ℕ),
          (M ^ d) ^ n ≤ q ∧ q < (M ^ d) ^ (n + 1) ∧
            ratPoint p q ∈ cubeHyperplaneSet t M (n + 1) idx' ∧
            (Metric.ball (ratPoint p q) (pruningDelta t (M ^ d) u τ (n + 1)) ∩
              prevUnion).Nonempty
    exact (prev.biUnion (subcubes t M (pruningLayer d u τ n) (pruningLayer d u τ (n + 1)))).filter
      fun idx ↦ ∀ idx' ∈ active,
        Disjoint (gridCube t M (pruningLayer d u τ (n + 1)) idx)
          (thickenedHyperplane t M (n + 1) idx' (pruningDelta t (M ^ d) u τ (n + 1)))

/-- Active hyperplane indices $\mathcal{L}_n^*$ at stage `n`. -/
noncomputable def activeHyperplaneIndices (d t M u : ℕ) (τ : ℝ) (n : ℕ) :
    Finset (Fin d → Fin (gridCount d t M n)) := by
  classical
  exact if n = 0 then ∅
  else
    let prevUnion : Set (Fin d → ℝ) :=
      ⋃ idx ∈ survivingCubes d t M u τ (n - 1), gridCube t M (pruningLayer d u τ (n - 1)) idx
    Finset.univ.filter fun idx' ↦
      ∃ (p : Fin d → ℤ) (q : ℕ),
        (M ^ d) ^ (n - 1) ≤ q ∧ q < (M ^ d) ^ n ∧
          ratPoint p q ∈ cubeHyperplaneSet t M n idx' ∧
          (Metric.ball (ratPoint p q) (pruningDelta t (M ^ d) u τ n) ∩ prevUnion).Nonempty

@[simp]
theorem survivingCubes_zero (d t M u : ℕ) (τ : ℝ) :
    survivingCubes d t M u τ 0 = Finset.univ :=
  rfl

@[simp]
theorem activeHyperplaneIndices_zero (d t M u : ℕ) (τ : ℝ) :
    activeHyperplaneIndices d t M u τ 0 = ∅ := by
  classical
  simp [activeHyperplaneIndices]

@[simp, grind =]
theorem mem_activeHyperplaneIndices_succ_iff {d t M u : ℕ} {τ : ℝ} {n : ℕ}
    {idx' : Fin d → Fin (gridCount d t M (n + 1))} :
    idx' ∈ activeHyperplaneIndices d t M u τ (n + 1) ↔
      ∃ (p : Fin d → ℤ) (q : ℕ),
        (M ^ d) ^ n ≤ q ∧ q < (M ^ d) ^ (n + 1) ∧
          ratPoint p q ∈ cubeHyperplaneSet t M (n + 1) idx' ∧
          (Metric.ball (ratPoint p q) (pruningDelta t (M ^ d) u τ (n + 1)) ∩
            ⋃ idx ∈ survivingCubes d t M u τ n,
              gridCube t M (pruningLayer d u τ n) idx).Nonempty := by
  classical
  simp [activeHyperplaneIndices]

/-- Membership characterization for `survivingCubes` at `n + 1`. -/
theorem mem_survivingCubes_succ_iff {d t M u : ℕ} {τ : ℝ} {n : ℕ}
    {idx : Fin d → Fin (gridCount d t M (pruningLayer d u τ (n + 1)))} :
    idx ∈ survivingCubes d t M u τ (n + 1) ↔
      (∃ idx₀ ∈ survivingCubes d t M u τ n,
        idx ∈ subcubes t M (pruningLayer d u τ n) (pruningLayer d u τ (n + 1)) idx₀) ∧
      ∀ idx' ∈ activeHyperplaneIndices d t M u τ (n + 1),
        Disjoint (gridCube t M (pruningLayer d u τ (n + 1)) idx)
          (thickenedHyperplane t M (n + 1) idx' (pruningDelta t (M ^ d) u τ (n + 1))) := by
  classical
  simp [survivingCubes, activeHyperplaneIndices]

/-- Every surviving cube at stage `n + 1` is contained in a surviving cube at stage `n`. -/
theorem iUnion_survivingCubes_succ_subset {d t M u : ℕ} {τ : ℝ}
    (hd : 1 ≤ d) (ht : 0 < t) (hM : 0 < M) (hu : 3 < u) (hτ : (d : ℝ)⁻¹ < τ) (n : ℕ) :
    (⋃ idx ∈ survivingCubes d t M u τ (n + 1),
        gridCube t M (pruningLayer d u τ (n + 1)) idx) ⊆
      ⋃ idx₀ ∈ survivingCubes d t M u τ n, gridCube t M (pruningLayer d u τ n) idx₀ := by
  refine iUnion₂_subset fun idx hidx ↦ ?_
  obtain ⟨⟨idx₀, hidx₀, hsub⟩, _⟩ := mem_survivingCubes_succ_iff.1 hidx
  have hle : pruningLayer d u τ n ≤ pruningLayer d u τ (n + 1) :=
    pruningLayer_mono hd hu hτ (Nat.le_succ n)
  exact ((gridCube_subset_gridCube_iff ht hM hle).2 hsub).trans (subset_biUnion_of_mem hidx₀)

/-- Antitonicity of the union of surviving cubes across stages `j ≤ n`. -/
theorem iUnion_survivingCubes_antitone {d t M u : ℕ} {τ : ℝ}
    (hd : 1 ≤ d) (ht : 0 < t) (hM : 0 < M) (hu : 3 < u) (hτ : (d : ℝ)⁻¹ < τ)
    {j n : ℕ} (hjn : j ≤ n) :
    (⋃ idx ∈ survivingCubes d t M u τ n, gridCube t M (pruningLayer d u τ n) idx) ⊆
      ⋃ idx₀ ∈ survivingCubes d t M u τ j, gridCube t M (pruningLayer d u τ j) idx₀ := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hjn
  induction k with
  | zero => simp
  | succ k ih =>
    exact (iUnion_survivingCubes_succ_subset hd ht hM hu hτ (j + k)).trans
      (ih (Nat.le_add_right j k))

/-- Delayed-pruning Cantor set $\mathcal{C}^\tau(N) = \bigcap_{n \ge 1}
\bigcup_{I \in \mathcal{S}_{\ell(n)}} I$. -/
noncomputable def prunedCantorSet (d t M u : ℕ) (τ : ℝ) : Set (Fin d → ℝ) :=
  ⋂ n : ℕ, ⋃ idx ∈ survivingCubes d t M u τ (n + 1),
    gridCube t M (pruningLayer d u τ (n + 1)) idx

/-- Explicit formula for `prunedCantorSet`. -/
theorem prunedCantorSet_def (d t M u : ℕ) (τ : ℝ) :
    prunedCantorSet d t M u τ =
      ⋂ n : ℕ, ⋃ idx ∈ survivingCubes d t M u τ (n + 1),
        gridCube t M (pruningLayer d u τ (n + 1)) idx :=
  rfl

@[simp, grind =]
theorem mem_prunedCantorSet_iff {d t M u : ℕ} {τ : ℝ} {x : Fin d → ℝ} :
    x ∈ prunedCantorSet d t M u τ ↔
      ∀ n : ℕ, ∃ idx ∈ survivingCubes d t M u τ (n + 1),
        x ∈ gridCube t M (pruningLayer d u τ (n + 1)) idx := by
  simp [prunedCantorSet]

/-- Inclusion of `prunedCantorSet` into every stage `n : ℕ` (including `n = 0`). -/
theorem prunedCantorSet_subset_iUnion_survivingCubes {d t M u : ℕ} {τ : ℝ}
    (hd : 1 ≤ d) (ht : 0 < t) (hM : 0 < M) (hu : 3 < u) (hτ : (d : ℝ)⁻¹ < τ) (n : ℕ) :
    prunedCantorSet d t M u τ ⊆
      ⋃ idx ∈ survivingCubes d t M u τ n, gridCube t M (pruningLayer d u τ n) idx := by
  cases n with
  | zero =>
    exact (iInter_subset _ 0).trans (iUnion_survivingCubes_succ_subset hd ht hM hu hτ 0)
  | succ n =>
    exact iInter_subset _ n

/-- Inclusion `prunedCantorSet d t M u τ ⊆ [0, 1]^d` when `0 < t` and `0 < M`. -/
theorem prunedCantorSet_subset_unitCube {d t M u : ℕ} {τ : ℝ} (ht : 0 < t) (hM : 0 < M) :
    prunedCantorSet d t M u τ ⊆ Icc (0 : Fin d → ℝ) 1 :=
  (iInter_subset _ 0).trans (iUnion₂_subset fun idx _ ↦ gridCube_subset_unitCube ht hM idx)

/-- `prunedCantorSet` is closed. -/
theorem isClosed_prunedCantorSet (d t M u : ℕ) (τ : ℝ) :
    IsClosed (prunedCantorSet d t M u τ) :=
  isClosed_iInter fun _ ↦
    (Finset.finite_toSet _).isClosed_biUnion fun idx _ ↦ isClosed_gridCube _ _ _ idx

/-- `prunedCantorSet` is compact when `0 < t` and `0 < M`. -/
theorem isCompact_prunedCantorSet {d t M u : ℕ} {τ : ℝ} (ht : 0 < t) (hM : 0 < M) :
    IsCompact (prunedCantorSet d t M u τ) :=
  (isCompact_Icc (a := (0 : Fin d → ℝ)) (b := 1)).of_isClosed_subset
    (isClosed_prunedCantorSet d t M u τ) (prunedCantorSet_subset_unitCube ht hM)

/-- `prunedCantorSet` is measurable. -/
theorem measurableSet_prunedCantorSet (d t M u : ℕ) (τ : ℝ) :
    MeasurableSet (prunedCantorSet d t M u τ) :=
  (isClosed_prunedCantorSet d t M u τ).measurableSet

end DelayedPruningConstruction

/-! ### 3. Clamping Lemma and Avoidance of Dangerous Balls (Lemma 2) -/

section DangerousBalls

/-- Coordinatewise clamping into a coarse cube `gridCube t M j idx'`: if `y ∈ gridCube t M j idx'`,
`x ∈ gridCube t M m idx` (`j ≤ m`), and `dist x y < δ ≤ gridSide d t M m`, then clamping `x`
onto `gridCube t M j idx'` produces a point `z ∈ gridCube t M m idx ∩ gridCube t M j idx'` with
`dist z y ≤ δ`. -/
theorem clamping_mem_inter_gridCube {d t M : ℕ} (ht : 0 < t) (hM : 0 < M)
    {j m : ℕ} (hjm : j ≤ m) {idx' : Fin d → Fin (gridCount d t M j)}
    {idx : Fin d → Fin (gridCount d t M m)} {x y : Fin d → ℝ} {δ : ℝ}
    (hy : y ∈ gridCube t M j idx') (hx : x ∈ gridCube t M m idx)
    (hδ_pos : 0 < δ) (hδ_le : δ ≤ gridSide d t M m) (hdist : dist x y < δ) :
    ∃ z ∈ gridCube t M m idx ∩ gridCube t M j idx', dist z y ≤ δ := by
  set K : ℕ := M ^ ((m - j) * (d + 1))
  have hsm : 0 < gridSide d t M m := gridSide_pos ht hM m
  have hsj : gridSide d t M j = (K : ℝ) * gridSide d t M m := by
    simpa [K] using gridSide_eq_mul_of_le (d := d) (t := t) hM hjm
  let a : Fin d → ℝ := fun i ↦ ((idx' i : ℕ) : ℝ) * gridSide d t M j
  let b : Fin d → ℝ := fun i ↦ (((idx' i : ℕ) + 1 : ℕ) : ℝ) * gridSide d t M j
  let z : Fin d → ℝ := fun i ↦ max (a i) (min (b i) (x i))
  have hab : ∀ i, a i ≤ b i := fun i ↦
    mul_le_mul_of_nonneg_right (Nat.cast_le.2 (Nat.le_succ _)) (gridSide_nonneg d t M j)
  have hz_j : z ∈ gridCube t M j idx' := mem_gridCube_iff.2 fun i ↦
    ⟨le_max_left _ _, max_le (hab i) (min_le_left _ _)⟩
  have hz_dist : dist z y ≤ δ := by
    rw [dist_pi_le_iff hδ_pos.le]
    intro i
    have hyi := mem_gridCube_iff.1 hy i
    have hxyi : |x i - y i| < δ := (dist_le_pi_dist x y i).trans_lt hdist
    have hxy_abs := abs_lt.1 hxyi
    rw [Real.dist_eq, abs_le]
    by_cases hxa : x i < a i
    · have hz_eq : z i = a i := max_eq_left (le_trans (min_le_right _ _) hxa.le)
      rw [hz_eq]
      constructor <;> linarith [hyi.1, hyi.2]
    · by_cases hbx : b i < x i
      · have hz_eq : z i = b i := by
          simp only [z, min_eq_left hbx.le]
          exact max_eq_right (hab i)
        rw [hz_eq]
        constructor <;> linarith [hyi.1, hyi.2]
      · have hz_eq : z i = x i := by
          have h1 : a i ≤ x i := not_lt.1 hxa
          have h2 : x i ≤ b i := not_lt.1 hbx
          simp [z, min_eq_right h2, max_eq_right h1]
        rw [hz_eq]
        exact ⟨hxy_abs.1.le, hxy_abs.2.le⟩
  have hz_m : z ∈ gridCube t M m idx := by
    rw [mem_gridCube_iff]
    intro i
    have hyi := mem_gridCube_iff.1 hy i
    have hxi := mem_gridCube_iff.1 hx i
    have hxyi : |x i - y i| < δ := (dist_le_pi_dist x y i).trans_lt hdist
    have hxy_abs := abs_lt.1 hxyi
    by_cases hxa : x i < a i
    · have hz_eq : z i = a i := max_eq_left (le_trans (min_le_right _ _) hxa.le)
      have ha_eq : a i = (((idx' i : ℕ) * K : ℕ) : ℝ) * gridSide d t M m := by
        simp only [a, hsj]
        push_cast
        ring
      have hlt_nat : (idx i : ℕ) < (idx' i : ℕ) * K := by
        have hR : ((idx i : ℕ) : ℝ) * gridSide d t M m <
            (((idx' i : ℕ) * K : ℕ) : ℝ) * gridSide d t M m :=
          hxi.1.trans_lt (ha_eq ▸ hxa)
        exact Nat.cast_lt.1 (lt_of_mul_lt_mul_right hR hsm.le)
      have hsucc_eq : (idx i : ℕ) + 1 = (idx' i : ℕ) * K := by
        by_contra hne
        have hlt2 : (idx i : ℕ) + 1 < (idx' i : ℕ) * K := Nat.lt_of_le_of_ne hlt_nat hne
        have hle2 : (idx i : ℕ) + 2 ≤ (idx' i : ℕ) * K := hlt2
        have hgap : gridSide d t M m ≤ a i - x i := by
          have hleR : (((idx i : ℕ) + 1 : ℕ) : ℝ) * gridSide d t M m + gridSide d t M m ≤
              (((idx' i : ℕ) * K : ℕ) : ℝ) * gridSide d t M m := by
            have : ((((idx i : ℕ) + 2 : ℕ) : ℝ)) * gridSide d t M m ≤
                (((idx' i : ℕ) * K : ℕ) : ℝ) * gridSide d t M m :=
              mul_le_mul_of_nonneg_right (Nat.cast_le.2 hle2) hsm.le
            push_cast at this ⊢
            linarith
          linarith [hxi.2, ha_eq]
        linarith [hyi.1, hxy_abs.1, hδ_le]
      rw [hz_eq, ha_eq, ← hsucc_eq]
      exact ⟨mul_le_mul_of_nonneg_right (Nat.cast_le.2 (Nat.le_succ _)) hsm.le, le_rfl⟩
    · by_cases hbx : b i < x i
      · have hz_eq : z i = b i := by
          simp only [z, min_eq_left hbx.le]
          exact max_eq_right (hab i)
        have hb_eq : b i = ((((idx' i : ℕ) + 1) * K : ℕ) : ℝ) * gridSide d t M m := by
          simp only [b, hsj]
          push_cast
          ring
        have hlt_nat : ((idx' i : ℕ) + 1) * K < (idx i : ℕ) + 1 := by
          have hR : ((((idx' i : ℕ) + 1) * K : ℕ) : ℝ) * gridSide d t M m <
              (((idx i : ℕ) + 1 : ℕ) : ℝ) * gridSide d t M m :=
            (hb_eq ▸ hbx).trans_le hxi.2
          exact Nat.cast_lt.1 (lt_of_mul_lt_mul_right hR hsm.le)
        have hidx_eq : ((idx' i : ℕ) + 1) * K = (idx i : ℕ) := by
          by_contra hne
          have hlt2 : ((idx' i : ℕ) + 1) * K < (idx i : ℕ) :=
            Nat.lt_of_le_of_ne (Nat.lt_succ_iff.1 hlt_nat) hne
          have hle2 : ((idx' i : ℕ) + 1) * K + 1 ≤ (idx i : ℕ) := hlt2
          have hgap : gridSide d t M m ≤ x i - b i := by
            have hleR : ((((idx' i : ℕ) + 1) * K : ℕ) : ℝ) * gridSide d t M m +
                gridSide d t M m ≤ ((idx i : ℕ) : ℝ) * gridSide d t M m := by
              have : ((((idx' i : ℕ) + 1) * K + 1 : ℕ) : ℝ) * gridSide d t M m ≤
                  ((idx i : ℕ) : ℝ) * gridSide d t M m :=
                mul_le_mul_of_nonneg_right (Nat.cast_le.2 hle2) hsm.le
              push_cast at this ⊢
              linarith
            linarith [hxi.1, hb_eq]
          linarith [hyi.2, hxy_abs.2, hδ_le]
        rw [hz_eq, hb_eq, hidx_eq]
        exact ⟨le_rfl, mul_le_mul_of_nonneg_right (Nat.cast_le.2 (Nat.le_succ _)) hsm.le⟩
      · have hz_eq : z i = x i := by
          have h1 : a i ≤ x i := not_lt.1 hxa
          have h2 : x i ≤ b i := not_lt.1 hbx
          simp [z, min_eq_right h2, max_eq_right h1]
        rw [hz_eq]
        exact hxi
  exact ⟨z, ⟨hz_m, hz_j⟩, hz_dist⟩

/-- Any rational point `p / q` whose open ball of radius `c * q ^ (-(1 + τ))` (`c ≤ 1`,
`0 ≤ τ`) meets `[0, 1]^d` must itself lie in `[0, 1]^d`. -/
theorem ratPoint_mem_unitCube_of_ball_inter_nonempty {d : ℕ} {p : Fin d → ℤ} {q : ℕ}
    {c τ : ℝ} (hc1 : c ≤ 1) (hτ : 0 ≤ τ) (hq : 0 < q)
    {x : Fin d → ℝ} (hx : x ∈ Icc (0 : Fin d → ℝ) 1)
    (hball : x ∈ Metric.ball (ratPoint p q) (c * (q : ℝ) ^ (-(1 + τ)))) :
    ratPoint p q ∈ Icc (0 : Fin d → ℝ) 1 := by
  have hqR : (0 : ℝ) < q := Nat.cast_pos.2 hq
  have hq1 : (1 : ℝ) ≤ q := Nat.one_le_cast.2 hq
  have hrpow : (q : ℝ) ^ (-(1 + τ)) ≤ (q : ℝ)⁻¹ := by
    rw [← Real.rpow_neg_one (q : ℝ)]
    exact Real.rpow_le_rpow_of_exponent_le hq1 (by linarith)
  have hrad : c * (q : ℝ) ^ (-(1 + τ)) ≤ (q : ℝ)⁻¹ := by
    calc c * (q : ℝ) ^ (-(1 + τ))
        ≤ 1 * (q : ℝ) ^ (-(1 + τ)) :=
          mul_le_mul_of_nonneg_right hc1 (Real.rpow_nonneg hqR.le _)
      _ = (q : ℝ) ^ (-(1 + τ)) := one_mul _
      _ ≤ (q : ℝ)⁻¹ := hrpow
  have hr_pos : 0 < c * (q : ℝ) ^ (-(1 + τ)) :=
    lt_of_le_of_lt dist_nonneg (mem_ball.1 hball)
  have hcoord := (dist_ratPoint_lt_iff hr_pos).1 hball
  refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
  · have hi : |x i - (p i : ℝ) / (q : ℝ)| < (q : ℝ)⁻¹ := (hcoord i).trans_le hrad
    have hmul : |(q : ℝ) * x i - (p i : ℝ)| < 1 := by
      have heq : x i - (p i : ℝ) / (q : ℝ) = ((q : ℝ) * x i - (p i : ℝ)) / (q : ℝ) := by
        field_simp [hqR.ne']
      rw [heq, abs_div, abs_of_pos hqR, div_lt_iff₀ hqR, inv_mul_cancel₀ hqR.ne'] at hi
      exact hi
    have hlt1 : (p i : ℝ) > -1 := by
      have h0 : 0 ≤ (q : ℝ) * x i := mul_nonneg hqR.le (hx.1 i)
      linarith [(abs_lt.1 hmul).2]
    have hp0 : (0 : ℤ) ≤ p i := by
      have : (-1 : ℤ) < p i := Int.cast_lt.1 (by simpa using hlt1)
      omega
    exact div_nonneg (Int.cast_nonneg hp0) hqR.le
  · have hi : |x i - (p i : ℝ) / (q : ℝ)| < (q : ℝ)⁻¹ := (hcoord i).trans_le hrad
    have hmul : |(q : ℝ) * x i - (p i : ℝ)| < 1 := by
      have heq : x i - (p i : ℝ) / (q : ℝ) = ((q : ℝ) * x i - (p i : ℝ)) / (q : ℝ) := by
        field_simp [hqR.ne']
      rw [heq, abs_div, abs_of_pos hqR, div_lt_iff₀ hqR, inv_mul_cancel₀ hqR.ne'] at hi
      exact hi
    have hltq : (p i : ℝ) < (q : ℝ) + 1 := by
      have h1 : (q : ℝ) * x i ≤ (q : ℝ) := mul_le_of_le_one_right hqR.le (hx.2 i)
      linarith [(abs_lt.1 hmul).1]
    have hpq : p i ≤ (q : ℤ) := by
      have : p i < (q : ℤ) + 1 := Int.cast_lt.1 (by push_cast; exact hltq)
      omega
    exact (div_le_one hqR).2 (by exact_mod_cast hpq)

/-- **Dangerous-ball avoidance**: for `1 ≤ d`, `0 < t`, `2 ≤ M`, `3 < u`, and `τ > 1 / d`, the
delayed-pruning Cantor set $\mathcal{C}^\tau(N)$ ($N = M^d$) is disjoint from
$\bigcup_{p/q \in \mathbb{Q}^d \cap [0,1]^d} B(p/q, c_N q^{-(1 + \tau)})$. -/
theorem prunedCantorSet_disjoint_ratBalls {d t M u : ℕ} {τ : ℝ}
    (hd : 1 ≤ d) (ht : 0 < t) (hM : 2 ≤ M) (hu : 3 < u) (hτ : (d : ℝ)⁻¹ < τ) :
    prunedCantorSet d t M u τ ∩
      (⋃ (p : Fin d → ℤ) (q : ℕ) (_ : 0 < q) (_ : ratPoint p q ∈ Icc (0 : Fin d → ℝ) 1),
        Metric.ball (ratPoint p q) (dangerConst t (M ^ d) u τ * (q : ℝ) ^ (-(1 + τ)))) = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  rintro x ⟨hxC, hxU⟩
  simp only [mem_iUnion, exists_prop] at hxU
  obtain ⟨p, q, hq_pos, hpq_unit, hx_ball⟩ := hxU
  have hM1 : 1 ≤ M := by omega
  have hN1 : 1 ≤ M ^ d := one_le_pow₀ hM1
  have hN2 : 2 ≤ M ^ d := by
    have : 2 ^ 1 ≤ M ^ d := (Nat.pow_le_pow_iff_left (by omega : 1 ≠ 0)).2 hM |>.trans
      (Nat.pow_le_pow_right hM1 hd)
    omega
  have hτ0 : 0 < τ := lt_trans (inv_pos.2 (Nat.cast_pos.2 hd)) hτ
  have hτ1 : 0 ≤ 1 + τ := by linarith
  set k₀ : ℕ := Nat.log (M ^ d) q
  have hk_pos : 1 ≤ k₀ + 1 := Nat.succ_pos k₀
  have hq_lo : (M ^ d) ^ k₀ ≤ q := Nat.pow_log_le_self (M ^ d) hq_pos.ne'
  have hq_hi : q < (M ^ d) ^ (k₀ + 1) := Nat.lt_pow_succ_log_self hN2 q
  have hball_delta : x ∈ Metric.ball (ratPoint p q) (pruningDelta t (M ^ d) u τ (k₀ + 1)) := by
    refine Metric.ball_subset_ball ?_ hx_ball
    exact dangerConst_mul_rpow_le_pruningDelta hN1 hτ1 (by simpa using hq_lo)
  have hk_le_ell : k₀ + 1 ≤ pruningLayer d u τ (k₀ + 1) :=
    le_trans (Nat.le_add_right (k₀ + 1) 3) (add_three_le_pruningLayer hd hu hτ hk_pos)
  have hdelta_le_side : pruningDelta t (M ^ d) u τ (k₀ + 1) ≤
      gridSide d t M (pruningLayer d u τ (k₀ + 1)) :=
    pruningDelta_le_gridSide hd hM1 hτ1 hk_pos
  have hdelta_pos : 0 < pruningDelta t (M ^ d) u τ (k₀ + 1) :=
    pruningDelta_pos ht (pow_pos hM1 d) u τ (k₀ + 1)
  have hx_surv : x ∈ ⋃ idx ∈ survivingCubes d t M u τ (k₀ + 1),
      gridCube t M (pruningLayer d u τ (k₀ + 1)) idx :=
    prunedCantorSet_subset_iUnion_survivingCubes hd ht hM1 hu hτ (k₀ + 1) hxC
  obtain ⟨idx, hidx_surv, hx_idx⟩ := mem_iUnion₂.1 hx_surv
  have hx_prev : x ∈ ⋃ idx_prev ∈ survivingCubes d t M u τ k₀,
      gridCube t M (pruningLayer d u τ k₀) idx_prev :=
    prunedCantorSet_subset_iUnion_survivingCubes hd ht hM1 hu hτ k₀ hxC
  have hpq_cov : ratPoint p q ∈ ⋃ idx' : Fin d → Fin (gridCount d t M (k₀ + 1)),
      gridCube t M (k₀ + 1) idx' := by
    rw [iUnion_gridCube_eq_unitCube ht hM1 (k₀ + 1)]
    exact hpq_unit
  obtain ⟨idx', hpq_idx'⟩ := mem_iUnion.1 hpq_cov
  have hpq_hyp : ratPoint p q ∈ cubeHyperplaneSet t M (k₀ + 1) idx' :=
    ratPoint_mem_cubeHyperplaneSet hpq_idx' hq_pos hq_hi
  have hinter_prev : (Metric.ball (ratPoint p q) (pruningDelta t (M ^ d) u τ (k₀ + 1)) ∩
      ⋃ idx_prev ∈ survivingCubes d t M u τ k₀,
        gridCube t M (pruningLayer d u τ k₀) idx_prev).Nonempty :=
    ⟨x, hball_delta, hx_prev⟩
  have hidx'_active : idx' ∈ activeHyperplaneIndices d t M u τ (k₀ + 1) :=
    mem_activeHyperplaneIndices_succ_iff.2 ⟨p, q, hq_lo, hq_hi, hpq_hyp, hinter_prev⟩
  have hdisj : Disjoint (gridCube t M (pruningLayer d u τ (k₀ + 1)) idx)
      (thickenedHyperplane t M (k₀ + 1) idx' (pruningDelta t (M ^ d) u τ (k₀ + 1))) :=
    (mem_survivingCubes_succ_iff.1 hidx_surv).2 idx' hidx'_active
  obtain ⟨z, ⟨hz_idx, hz_idx'⟩, hz_dist⟩ :=
    clamping_mem_inter_gridCube ht hM1 hk_le_ell hpq_idx' hx_idx hdelta_pos hdelta_le_side
      (mem_ball.1 hball_delta)
  have hz_thick : z ∈ thickenedHyperplane t M (k₀ + 1) idx' (pruningDelta t (M ^ d) u τ (k₀ + 1)) :=
    ⟨hz_idx', ratPoint p q, hpq_hyp, hz_dist⟩
  exact Set.disjoint_left.1 hdisj hz_idx hz_thick

/-- Consequence of dangerous-ball avoidance: $\mathcal{C}^\tau(N)$ is disjoint from
$\mathcal{W}_d(c_N \psi_\tau)$. -/
theorem prunedCantorSet_disjoint_wellApproxCube {d t M u : ℕ} {τ : ℝ}
    (hd : 1 ≤ d) (ht : 0 < t) (hM : 2 ≤ M) (hu : 3 < u) (hτ : (d : ℝ)⁻¹ < τ) :
    prunedCantorSet d t M u τ ∩
      wellApproxCube d (fun q ↦ dangerConst t (M ^ d) u τ * psiPower τ q) = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  rintro x ⟨hxC, hxW⟩
  rw [mem_wellApproxCube_iff] at hxW
  obtain ⟨hx_unit, hx_inf⟩ := hxW
  obtain ⟨⟨p, q⟩, hq_pos, hp_approx⟩ := hx_inf.nonempty
  have hM1 : 1 ≤ M := by omega
  have hN1 : 1 ≤ M ^ d := one_le_pow₀ hM1
  have hτ0 : 0 < τ := lt_trans (inv_pos.2 (Nat.cast_pos.2 hd)) hτ
  have hc_pos : 0 < dangerConst t (M ^ d) u τ := dangerConst_pos ht (pow_pos hM1 d) u τ
  have hc_le : dangerConst t (M ^ d) u τ ≤ 1 :=
    dangerConst_le_one ht hN1 u (by linarith)
  have hrad_pos : 0 < dangerConst t (M ^ d) u τ * (q : ℝ) ^ (-(1 + τ)) :=
    mul_pos hc_pos (Real.rpow_pos_of_pos (Nat.cast_pos.2 hq_pos) _)
  have hx_ball : x ∈ Metric.ball (ratPoint p q)
      (dangerConst t (M ^ d) u τ * (q : ℝ) ^ (-(1 + τ))) := by
    rw [dist_ratPoint_lt_iff hrad_pos]
    intro i
    have hpi := hp_approx i
    have heq : dangerConst t (M ^ d) u τ * psiPower τ q / (q : ℝ) =
        dangerConst t (M ^ d) u τ * (q : ℝ) ^ (-(1 + τ)) := by
      rw [mul_div_assoc, psiPower_div_eq τ hq_pos]
    rwa [← heq]
  have hpq_unit : ratPoint p q ∈ Icc (0 : Fin d → ℝ) 1 :=
    ratPoint_mem_unitCube_of_ball_inter_nonempty hc_le hτ0.le hq_pos hx_unit hx_ball
  have hmem : x ∈ prunedCantorSet d t M u τ ∩
      (⋃ (p : Fin d → ℤ) (q : ℕ) (_ : 0 < q) (_ : ratPoint p q ∈ Icc (0 : Fin d → ℝ) 1),
        Metric.ball (ratPoint p q) (dangerConst t (M ^ d) u τ * (q : ℝ) ^ (-(1 + τ)))) := by
    refine ⟨hxC, mem_iUnion.2 ⟨p, mem_iUnion.2 ⟨q, mem_iUnion.2 ⟨hq_pos,
      mem_iUnion.2 ⟨hpq_unit, hx_ball⟩⟩⟩⟩⟩
  rwa [prunedCantorSet_disjoint_ratBalls hd ht hM hu hτ] at hmem

end DangerousBalls

end Papers.arxiv_2310_01947
