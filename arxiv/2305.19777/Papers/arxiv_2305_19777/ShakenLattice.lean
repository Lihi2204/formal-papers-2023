module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Yael Eisenberg, Itamar Rot, and Muli Safra, "On the Shortest Lattice Vector vs. the Shortest
Basis", arXiv:2305.19777 (v1), https://arxiv.org/abs/2305.19777v1. Original paper copyright (c) 2023
Yael Eisenberg, Itamar Rot, and Muli Safra, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2305_19777.Construction

import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Stage II Shaken Lattice (`Construction 4.5` – `Corollary 4.8`) and Rank-`n` Isometric Realization

This module formalizes Stage II (`Construction 4.5`, `Lemma 4.6` `\label{prime lat}`, `Lemma 4.7`,
and `Corollary 4.8`, `main.tex:581–668`) of Yael Eisenberg, Itamar Rot, and Muli Safra, *On the
Shortest Lattice Vector vs. the Shortest Basis*, `arXiv:2305.19777v1`, together with the isometric
full-rank realization in `ℝⁿ` (`q = 2`) for any rank-`n` sublattice of `ℝ^{n+1}`.

## Main declarations

- **Stage II definitions**: `shakenBasis`, `shakenUVec`, `shakenLattice`, `shakenAltBasis`.
- **Stage II structural and norm properties (`Lemma 4.6`)**: `linearIndependent_shakenBasis`,
  `shakenUVec_eq_linearComb`, `shakenLattice_mem_props`, `lqNorm_snoc_pow`,
  `lqNorm_shakenBasis_zero`, `lqNorm_shakenBasis_of_ne_zero`,
  `shakenLattice_ball_and_shortest`, `lqSuccessiveMin_zero_shakenLattice`.
- **Exclusion of the shortest vector from shortest and $\ell^{q'}$-minimal bases (`Lemma 4.7` &
  `Corollary 4.8`)**: `isLatticeBasis_shakenAltBasis`, `shakenLattice_no_shortest_basis`,
  `shakenLattice_no_min_lq_basis`.
- **Isometric full-rank realization (`q = 2`)**: `exists_fullRank_q2_of_sublattice`.

## Source correspondence

Corresponds to Section 4.3 of `main.tex` (`arXiv:2305.19777v1`):
- `main.tex:581–596` (Stage II construction): `shakenBasis`, `shakenUVec`, `shakenLattice`.
- `main.tex:601–634`: `linearIndependent_shakenBasis`,
  `shakenLattice_ball_and_shortest`, `lqSuccessiveMin_zero_shakenLattice`.
- `main.tex:638–653` (Lemma 4.7): `shakenAltBasis`, `isLatticeBasis_shakenAltBasis`,
  `shakenLattice_no_shortest_basis`.
- `main.tex:655–668` (Corollary 4.8): `shakenLattice_no_min_lq_basis`.
- `main.tex:332, 611` (`q = 2` full-rank isometric realization):
  `exists_fullRank_q2_of_sublattice`.
-/

public section

open Finset Module Submodule
open scoped ENNReal Matrix NNReal Pointwise Topology

namespace Papers.arxiv_2305_19777

/-! ## Stage II Definitions (`Construction 4.5`) -/

/-- The `(n + 1) × n` matrix whose `j`-th column is `(p • e_j, ε)` for `j = 0` and
`(p • e_j, 2ε)` for `j ≠ 0` (`Construction 4.5`, `main.tex:586`). -/
noncomputable def shakenBasis (p n : ℕ) (ε : ℝ) : Matrix (Fin (n + 1)) (Fin n) ℝ :=
  Matrix.of fun i j ↦
    (Fin.snoc (α := fun _ ↦ ℝ) (Pi.single j (p : ℝ)) (if j.val = 0 then ε else 2 * ε)) i

theorem shakenBasis_def (p n : ℕ) (ε : ℝ) :
    shakenBasis p n ε = Matrix.of fun i j ↦
      (Fin.snoc (α := fun _ ↦ ℝ) (Pi.single j (p : ℝ))
        (if j.val = 0 then ε else 2 * ε)) i := by rfl

/-- The lifted vector `ũ = (u, ((2 ∑ σ_i + 1) / p) ε) ∈ ℝ^{n+1}` (`Construction 4.5`). -/
noncomputable def shakenUVec (p n : ℕ) (σ : Fin (n - 1) → ℤ) (ε : ℝ) : Fin (n + 1) → ℝ :=
  Fin.snoc (stageOneVec n σ) ((2 * (∑ i : Fin (n - 1), (σ i : ℝ)) + 1) / (p : ℝ) * ε)

theorem shakenUVec_def (p n : ℕ) (σ : Fin (n - 1) → ℤ) (ε : ℝ) :
    shakenUVec p n σ ε =
      Fin.snoc (stageOneVec n σ) ((2 * (∑ i : Fin (n - 1), (σ i : ℝ)) + 1) / (p : ℝ) * ε) := by
  rfl

/-- The Stage II shaken lattice `L̃ = L[v₁, ..., vₙ, ũ] ≤ ℝ^{n+1}` (`Construction 4.5`). -/
noncomputable def shakenLattice (p n : ℕ) (σ : Fin (n - 1) → ℤ) (ε : ℝ) :
    Submodule ℤ (Fin (n + 1) → ℝ) :=
  Submodule.span ℤ (Set.range (shakenBasis p n ε).col ∪ {shakenUVec p n σ ε})

theorem shakenLattice_def (p n : ℕ) (σ : Fin (n - 1) → ℤ) (ε : ℝ) :
    shakenLattice p n σ ε =
      Submodule.span ℤ (Set.range (shakenBasis p n ε).col ∪ {shakenUVec p n σ ε}) := by rfl

/-- The alternative `(n + 1) × n` basis matrix `[ũ, v₂, ..., vₙ]` obtained by replacing the first
column `v₁` of `shakenBasis p n ε` with `shakenUVec p n σ ε` (`Lemma 4.7`, `main.tex:644`). -/
noncomputable def shakenAltBasis (p n : ℕ) (σ : Fin (n - 1) → ℤ) (ε : ℝ) :
    Matrix (Fin (n + 1)) (Fin n) ℝ :=
  Matrix.of fun i j ↦ if j.val = 0 then shakenUVec p n σ ε i else shakenBasis p n ε i j

theorem shakenAltBasis_def (p n : ℕ) (σ : Fin (n - 1) → ℤ) (ε : ℝ) :
    shakenAltBasis p n σ ε =
      Matrix.of fun i j ↦ if j.val = 0 then shakenUVec p n σ ε i else shakenBasis p n ε i j := by
  rfl

theorem shakenAltBasis_col (p n : ℕ) (σ : Fin (n - 1) → ℤ) (ε : ℝ) (j : Fin n) :
    (shakenAltBasis p n σ ε).col j =
      if j.val = 0 then shakenUVec p n σ ε else (shakenBasis p n ε).col j := by
  ext i; simp only [Matrix.col_apply, shakenAltBasis, Matrix.of_apply]; split_ifs <;> rfl

@[simp]
theorem init_shakenBasis_col (p n : ℕ) (ε : ℝ) (j : Fin n) :
    Fin.init ((shakenBasis p n ε).col j) = Pi.single j (p : ℝ) := by
  ext r; simp [Fin.init, shakenBasis]

@[simp]
theorem shakenBasis_last (p n : ℕ) (ε : ℝ) (j : Fin n) :
    shakenBasis p n ε (Fin.last n) j = if j.val = 0 then ε else 2 * ε := by
  simp [shakenBasis]

theorem last_shakenBasis_col (p n : ℕ) (ε : ℝ) (j : Fin n) :
    (shakenBasis p n ε).col j (Fin.last n) = if j.val = 0 then ε else 2 * ε := by
  simp [shakenBasis]

@[simp]
theorem init_shakenUVec (p n : ℕ) (σ : Fin (n - 1) → ℤ) (ε : ℝ) :
    Fin.init (shakenUVec p n σ ε) = stageOneVec n σ := by
  ext r; simp [Fin.init, shakenUVec]

@[simp]
theorem last_shakenUVec (p n : ℕ) (σ : Fin (n - 1) → ℤ) (ε : ℝ) :
    shakenUVec p n σ ε (Fin.last n) =
      (2 * (∑ i : Fin (n - 1), (σ i : ℝ)) + 1) / (p : ℝ) * ε := by
  simp [shakenUVec]

/-! ## Linear Independence, Span, and `Lemma 4.6` -/

/-- For `0 < p`, the `n` columns of `shakenBasis p n ε` are `ℝ`-linearly independent. -/
theorem linearIndependent_shakenBasis {p n : ℕ} (hp : 0 < p) (ε : ℝ) :
    LinearIndependent ℝ (shakenBasis p n ε).col := by
  refine Fintype.linearIndependent_iff.mpr fun g hg j ↦ ?_
  have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
  have hj := congrFun hg (Fin.castSucc j)
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
    show ∀ r : Fin n, (shakenBasis p n ε).col r (Fin.castSucc j) =
      Fin.init ((shakenBasis p n ε).col r) j from fun _ ↦ rfl,
    init_shakenBasis_col, Pi.single_apply, mul_ite, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] at hj
  exact (mul_eq_zero.mp hj).resolve_right hp0

/-- For `0 < p` and `1 ≤ n`, `shakenUVec p n σ ε = p⁻¹ • ∑ j, u_j • v_j`. -/
theorem shakenUVec_eq_linearComb {p n : ℕ} (hp : 0 < p) (hn : 1 ≤ n)
    (σ : Fin (n - 1) → ℤ) (ε : ℝ) :
    shakenUVec p n σ ε =
      (p : ℝ)⁻¹ • ∑ j : Fin n, stageOneVec n σ j • (shakenBasis p n ε).col j := by
  have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
  ext i
  refine Fin.lastCases ?_ (fun r ↦ ?_) i
  · rw [last_shakenUVec, Pi.smul_apply, Finset.sum_apply]
    simp only [Pi.smul_apply, smul_eq_mul, last_shakenBasis_col]
    let zeroIdx : Fin n := ⟨0, hn⟩
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ zeroIdx)]
    have h0 : stageOneVec n σ zeroIdx * (if zeroIdx.val = 0 then ε else 2 * ε) = ε := by
      simp [zeroIdx]
    have herase : ∑ j ∈ Finset.univ.erase zeroIdx,
        stageOneVec n σ j * (if j.val = 0 then ε else 2 * ε) =
        2 * (∑ i : Fin (n - 1), (σ i : ℝ)) * ε := by
      have h1 : ∑ j ∈ Finset.univ.erase zeroIdx,
          stageOneVec n σ j * (if j.val = 0 then ε else 2 * ε) =
          ∑ i : Fin (n - 1), (σ i : ℝ) * (2 * ε) := by
        refine (Finset.sum_bij (s := (Finset.univ : Finset (Fin (n - 1))))
          (t := Finset.univ.erase zeroIdx)
          (fun i _ ↦ (⟨i.val + 1, by omega⟩ : Fin n))
          (fun i _ ↦ Finset.mem_erase.mpr
            ⟨Fin.ne_of_val_ne (by simp [zeroIdx]), Finset.mem_univ _⟩)
          (fun _ _ _ _ h ↦ Fin.ext (by simp [Fin.ext_iff] at h; omega))
          (fun j hj ↦ ⟨⟨j.val - 1, by
            have hne : j.val ≠ 0 := fun h0 ↦ (Finset.mem_erase.mp hj).1 (Fin.ext h0)
            omega⟩, Finset.mem_univ _, Fin.ext (by
            have hne : j.val ≠ 0 := fun h0 ↦ (Finset.mem_erase.mp hj).1 (Fin.ext h0)
            dsimp; omega)⟩)
          fun i _ ↦ by
            simp only [stageOneVec_succ, Nat.add_eq_zero_iff, one_ne_zero, and_false,
              ↓reduceIte]).symm
      rw [h1, ← Finset.sum_mul]; ring
    rw [h0, herase]; field_simp; ring
  · rw [show shakenUVec p n σ ε (Fin.castSucc r) = Fin.init (shakenUVec p n σ ε) r from rfl,
      init_shakenUVec, Pi.smul_apply, Finset.sum_apply]
    simp only [Pi.smul_apply, smul_eq_mul,
      show ∀ j : Fin n, (shakenBasis p n ε).col j (Fin.castSucc r) =
        Fin.init ((shakenBasis p n ε).col j) r from fun _ ↦ rfl,
      init_shakenBasis_col, Pi.single_apply, mul_ite, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    field_simp

/-- Every vector in `shakenLattice p n σ ε` lies in the `ℝ`-span of `(shakenBasis p n ε).col`,
and its `Fin.init` projection belongs to `amendedGridLattice p n σ`. -/
theorem shakenLattice_mem_props {p n : ℕ} (hp : 0 < p) (hn : 1 ≤ n)
    (σ : Fin (n - 1) → ℤ) (ε : ℝ) {x : Fin (n + 1) → ℝ}
    (hx : x ∈ shakenLattice p n σ ε) :
    x ∈ Submodule.span ℝ (Set.range (shakenBasis p n ε).col) ∧
      Fin.init x ∈ amendedGridLattice p n σ := by
  rw [shakenLattice, Submodule.span_union, Submodule.mem_sup] at hx
  obtain ⟨w, hw, y, hy, rfl⟩ := hx
  rw [Submodule.mem_span_range_iff_exists_fun] at hw
  rw [Submodule.mem_span_singleton] at hy
  obtain ⟨z, rfl⟩ := hw
  obtain ⟨k, rfl⟩ := hy
  refine ⟨Submodule.add_mem _ (Submodule.sum_mem _ fun j _ ↦ ?_) ?_, ?_⟩
  · rw [← Int.cast_smul_eq_zsmul ℝ]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  · rw [← Int.cast_smul_eq_zsmul ℝ, shakenUVec_eq_linearComb hp hn σ ε, smul_smul]
    exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun j _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩))
  · refine (mem_amendedGridLattice_iff σ _).mpr ⟨k, z, ?_⟩
    ext r
    simp only [Fin.init, Pi.add_apply, Finset.sum_apply, Pi.smul_apply]
    simp only [zsmul_eq_mul, smul_eq_mul,
      show ∀ j : Fin n, (shakenBasis p n ε).col j (Fin.castSucc r) =
        Fin.init ((shakenBasis p n ε).col j) r from fun _ ↦ rfl,
      init_shakenBasis_col, Pi.single_apply, mul_ite, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
      show shakenUVec p n σ ε (Fin.castSucc r) = Fin.init (shakenUVec p n σ ε) r from rfl,
      init_shakenUVec]
    ring

private lemma eq_of_mem_span_shakenBasis_of_init_eq {p n : ℕ} (hp : 0 < p) (ε : ℝ)
    {x y : Fin (n + 1) → ℝ} (hx : x ∈ Submodule.span ℝ (Set.range (shakenBasis p n ε).col))
    (hy : y ∈ Submodule.span ℝ (Set.range (shakenBasis p n ε).col))
    (hinit : Fin.init x = Fin.init y) : x = y := by
  have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
  have hsub : x - y ∈ Submodule.span ℝ (Set.range (shakenBasis p n ε).col) :=
    Submodule.sub_mem _ hx hy
  rw [Submodule.mem_span_range_iff_exists_fun] at hsub
  obtain ⟨c, hc⟩ := hsub
  have hc0 : ∀ j : Fin n, c j = 0 := fun j ↦ by
    have hj := congrFun hc (Fin.castSucc j)
    have hinit_j : (x - y) (Fin.castSucc j) = 0 := by
      have := congrFun hinit j
      simpa [Fin.init] using sub_eq_zero.mpr this
    rw [hinit_j] at hj
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      show ∀ r : Fin n, (shakenBasis p n ε).col r (Fin.castSucc j) =
        Fin.init ((shakenBasis p n ε).col r) j from fun _ ↦ rfl,
      init_shakenBasis_col, Pi.single_apply, mul_ite, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] at hj
    exact (mul_eq_zero.mp hj).resolve_right hp0
  have hxy0 : x - y = 0 := by simp [← hc, hc0]
  exact sub_eq_zero.mp hxy0

/-- Coordinate norm formula `lqNorm q x ^ q = lqNorm q (Fin.init x) ^ q + |x (Fin.last n)| ^ q`. -/
theorem lqNorm_snoc_pow {q n : ℕ} (hq : 1 ≤ q) (x : Fin (n + 1) → ℝ) :
    lqNorm q x ^ q = lqNorm q (Fin.init x) ^ q + |x (Fin.last n)| ^ q := by
  rw [lqNorm_pow_eq_sum hq, lqNorm_pow_eq_sum hq, Fin.sum_univ_castSucc]
  rfl

/-- `lqNorm q (Fin.init x) ≤ lqNorm q x` for `1 ≤ q`. -/
theorem lqNorm_init_le {q n : ℕ} (hq : 1 ≤ q) (x : Fin (n + 1) → ℝ) :
    lqNorm q (Fin.init x) ≤ lqNorm q x := by
  refine le_of_pow_le_pow_left₀ (by omega : q ≠ 0) (lqNorm_nonneg q x) ?_
  rw [lqNorm_snoc_pow hq x]
  linarith [pow_nonneg (abs_nonneg (x (Fin.last n))) q]

/-- `lqNorm q ((shakenBasis p n ε).col 0) = (p ^ q + ε ^ q) ^ (1 / q)` for `1 ≤ q` and `1 ≤ n`. -/
theorem lqNorm_shakenBasis_zero {q p n : ℕ} (hq : 1 ≤ q) (hn : 1 ≤ n) {ε : ℝ} (hε : 0 ≤ ε) :
    lqNorm q ((shakenBasis p n ε).col ⟨0, hn⟩) = ((p : ℝ) ^ q + ε ^ q) ^ (1 / (q : ℝ)) := by
  have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hpow : lqNorm q ((shakenBasis p n ε).col ⟨0, hn⟩) ^ q = (p : ℝ) ^ q + ε ^ q := by
    rw [lqNorm_snoc_pow hq, init_shakenBasis_col, lqNorm_single hq, last_shakenBasis_col]
    simp [abs_of_nonneg, hε]
  calc lqNorm q ((shakenBasis p n ε).col ⟨0, hn⟩)
      = (lqNorm q ((shakenBasis p n ε).col ⟨0, hn⟩) ^ q) ^ (1 / (q : ℝ)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (lqNorm_nonneg _ _), mul_one_div_cancel hq0,
          Real.rpow_one]
    _ = ((p : ℝ) ^ q + ε ^ q) ^ (1 / (q : ℝ)) := by rw [hpow]

/-- `lqNorm q ((shakenBasis p n ε).col j) = (p ^ q + (2 * ε) ^ q) ^ (1 / q)` for `j.val ≠ 0`. -/
theorem lqNorm_shakenBasis_of_ne_zero {q p n : ℕ} (hq : 1 ≤ q) {ε : ℝ} (hε : 0 ≤ ε)
    {j : Fin n} (hj : j.val ≠ 0) :
    lqNorm q ((shakenBasis p n ε).col j) = ((p : ℝ) ^ q + (2 * ε) ^ q) ^ (1 / (q : ℝ)) := by
  have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hpow : lqNorm q ((shakenBasis p n ε).col j) ^ q = (p : ℝ) ^ q + (2 * ε) ^ q := by
    rw [lqNorm_snoc_pow hq, init_shakenBasis_col, lqNorm_single hq, last_shakenBasis_col]
    simp [hj, abs_of_nonneg, hε]
  calc lqNorm q ((shakenBasis p n ε).col j)
      = (lqNorm q ((shakenBasis p n ε).col j) ^ q) ^ (1 / (q : ℝ)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (lqNorm_nonneg _ _), mul_one_div_cancel hq0,
          Real.rpow_one]
    _ = ((p : ℝ) ^ q + (2 * ε) ^ q) ^ (1 / (q : ℝ)) := by rw [hpow]

/-- Lemma 4.6 (`\label{prime lat}`, `main.tex:601–634`): `‖v₁‖_q < ‖v_j‖_q` (`j ≠ 0`),
`‖v₁‖_q < ‖ũ‖_q`, `max (‖v_j‖_q) (‖ũ‖_q) < R`, `shakenLattice ∩ B_q(R) = {0, ± v_j, ± ũ}`, and
`± v₁` are the unique shortest nonzero vectors in `shakenLattice`. -/
theorem shakenLattice_ball_and_shortest {q p n : ℕ} (hq : 1 ≤ q) (hp : Nat.Prime p) (hp3 : 3 ≤ p)
    (hn : 1 ≤ n) {σ : Fin (n - 1) → ℤ}
    (hσ_box : ∀ i, |(σ i : ℝ)| ≤ ((p : ℝ) - 1) / 2)
    (hσ_norm : lqNormMod q p (fun i ↦ (σ i : ℝ)) = ((p : ℝ) ^ q - 1) ^ (1 / (q : ℝ)))
    {R ε : ℝ} (hR : (p : ℝ) < R)
    (hR_ball : ∀ x ∈ amendedGridLattice p n σ, lqNorm q x < R →
      x = 0 ∨ (∃ i : Fin n, x = Pi.single i (p : ℝ) ∨ x = -Pi.single i (p : ℝ)) ∨
        x = stageOneVec n σ ∨ x = -stageOneVec n σ)
    (hε_pos : 0 < ε) (hε_half : ε < (R - (p : ℝ)) / 2)
    (hε_bound : (((n - 1 : ℕ) : ℝ) * ((p : ℝ) - 1) + 1) ^ q / (p : ℝ) ^ q * ε ^ q <
      R ^ q - (p : ℝ) ^ q)
    (hsum_gt_p : (p : ℝ) < 2 * (∑ i : Fin (n - 1), (σ i : ℝ)) + 1) :
    lqNorm q (shakenUVec p n σ ε) < R ∧
      (∀ j : Fin n, lqNorm q ((shakenBasis p n ε).col j) < R) ∧
      (∀ j : Fin n, j.val ≠ 0 →
        lqNorm q ((shakenBasis p n ε).col ⟨0, hn⟩) < lqNorm q ((shakenBasis p n ε).col j)) ∧
      lqNorm q ((shakenBasis p n ε).col ⟨0, hn⟩) < lqNorm q (shakenUVec p n σ ε) ∧
      (∀ x ∈ shakenLattice p n σ ε, lqNorm q x < R →
        x = 0 ∨ (∃ j : Fin n, x = (shakenBasis p n ε).col j ∨ x = -(shakenBasis p n ε).col j) ∨
          x = shakenUVec p n σ ε ∨ x = -shakenUVec p n σ ε) ∧
      (∀ x ∈ shakenLattice p n σ ε, x ≠ 0 →
        lqNorm q ((shakenBasis p n ε).col ⟨0, hn⟩) ≤ lqNorm q x) := by
  have hp_pos : (0 : ℝ) < p := by positivity
  have hsum_pos : 0 < 2 * (∑ i : Fin (n - 1), (σ i : ℝ)) + 1 := by linarith
  have hu_pow : lqNorm q (shakenUVec p n σ ε) ^ q =
      (p : ℝ) ^ q + ((2 * (∑ i : Fin (n - 1), (σ i : ℝ)) + 1) / (p : ℝ) * ε) ^ q := by
    rw [lqNorm_snoc_pow hq, init_shakenUVec, lqNorm_stageOneVec hq hp3 hn hσ_box hσ_norm,
      last_shakenUVec, abs_of_nonneg (by positivity)]
  have hu_lt_R : lqNorm q (shakenUVec p n σ ε) < R := by
    refine lt_of_pow_lt_pow_left₀ q (hp_pos.le.trans hR.le) ?_
    rw [hu_pow]
    have hcoeff_le : (2 * (∑ i : Fin (n - 1), (σ i : ℝ)) + 1) / (p : ℝ) * ε ≤
        (((n - 1 : ℕ) : ℝ) * ((p : ℝ) - 1) + 1) / (p : ℝ) * ε := by
      refine mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right ?_ hp_pos.le) hε_pos.le
      have hsum_le : ∑ i : Fin (n - 1), (σ i : ℝ) ≤
          ((n - 1 : ℕ) : ℝ) * (((p : ℝ) - 1) / 2) := by
        calc ∑ i : Fin (n - 1), (σ i : ℝ)
            ≤ ∑ _ : Fin (n - 1), (((p : ℝ) - 1) / 2) :=
              Finset.sum_le_sum fun i _ ↦ (le_abs_self _).trans (hσ_box i)
          _ = ((n - 1 : ℕ) : ℝ) * (((p : ℝ) - 1) / 2) := by simp
      linarith
    have hpow_le : ((2 * (∑ i : Fin (n - 1), (σ i : ℝ)) + 1) / (p : ℝ) * ε) ^ q ≤
        (((n - 1 : ℕ) : ℝ) * ((p : ℝ) - 1) + 1) ^ q / (p : ℝ) ^ q * ε ^ q := by
      rw [← div_pow, ← mul_pow]
      exact pow_le_pow_left₀ (by positivity) hcoeff_le q
    linarith
  have hv_lt_R : ∀ j : Fin n, lqNorm q ((shakenBasis p n ε).col j) < R := fun j ↦ by
    have hq0 : q ≠ 0 := by omega
    have htri : lqNorm q ((shakenBasis p n ε).col j) ≤
        lqNorm q (Fin.snoc (Pi.single j (p : ℝ)) 0) +
          lqNorm q (Fin.snoc (0 : Fin n → ℝ) ((shakenBasis p n ε).col j (Fin.last n))) := by
      have heq : (shakenBasis p n ε).col j =
          Fin.snoc (Pi.single j (p : ℝ)) 0 +
            Fin.snoc (0 : Fin n → ℝ) ((shakenBasis p n ε).col j (Fin.last n)) := by
        ext i
        refine Fin.lastCases ?_ (fun r ↦ ?_) i
        · simp [Fin.snoc]
        · rw [Pi.add_apply, Fin.snoc_castSucc, Fin.snoc_castSucc, Pi.zero_apply, add_zero]
          exact congrFun (init_shakenBasis_col p n ε j) r
      exact (congrArg (lqNorm q) heq).trans_le (lqNorm_add_le hq _ _)
    have h1 : lqNorm q (Fin.snoc (Pi.single j (p : ℝ)) 0) = p := by
      have hpow : lqNorm q (Fin.snoc (Pi.single j (p : ℝ)) 0) ^ q = (p : ℝ) ^ q := by
        rw [lqNorm_snoc_pow hq]; simp [Fin.init_snoc, lqNorm_single hq, abs_of_pos hp_pos, hq0]
      exact (pow_left_inj₀ (lqNorm_nonneg _ _) hp_pos.le hq0).mp hpow
    have h2 : lqNorm q (Fin.snoc (0 : Fin n → ℝ) ((shakenBasis p n ε).col j (Fin.last n))) ≤
        2 * ε := by
      have hpow : lqNorm q (Fin.snoc (0 : Fin n → ℝ) ((shakenBasis p n ε).col j (Fin.last n))) ^ q =
          |(shakenBasis p n ε).col j (Fin.last n)| ^ q := by
        rw [lqNorm_snoc_pow hq]; simp [Fin.init_snoc, lqNorm_zero, zero_pow hq0]
      have habs : |(shakenBasis p n ε).col j (Fin.last n)| ≤ 2 * ε := by
        rw [last_shakenBasis_col]
        split_ifs
        · rw [abs_of_pos hε_pos]; linarith
        · rw [abs_of_pos (by positivity)]
      refine le_of_pow_le_pow_left₀ hq0 (by positivity) ?_
      rw [hpow]; exact pow_le_pow_left₀ (abs_nonneg _) habs q
    linarith
  have hv0_lt_vj : ∀ j : Fin n, j.val ≠ 0 →
      lqNorm q ((shakenBasis p n ε).col ⟨0, hn⟩) < lqNorm q ((shakenBasis p n ε).col j) :=
    fun j hj ↦ by
      refine lt_of_pow_lt_pow_left₀ q (lqNorm_nonneg _ _) ?_
      rw [lqNorm_snoc_pow hq, init_shakenBasis_col, lqNorm_single hq, last_shakenBasis_col,
        lqNorm_snoc_pow hq, init_shakenBasis_col, lqNorm_single hq, last_shakenBasis_col]
      simp only [hj, ↓reduceIte, abs_of_pos hε_pos, abs_of_pos (by positivity : 0 < 2 * ε)]
      have : ε ^ q < (2 * ε) ^ q := pow_lt_pow_left₀ (by linarith) hε_pos.le (by omega)
      linarith
  have hv0_lt_u : lqNorm q ((shakenBasis p n ε).col ⟨0, hn⟩) < lqNorm q (shakenUVec p n σ ε) := by
    refine lt_of_pow_lt_pow_left₀ q (lqNorm_nonneg _ _) ?_
    rw [lqNorm_snoc_pow hq, init_shakenBasis_col, lqNorm_single hq, last_shakenBasis_col, hu_pow]
    simp only [↓reduceIte, abs_of_pos hε_pos, abs_of_pos hp_pos]
    have hcoeff_gt : ε < (2 * (∑ i : Fin (n - 1), (σ i : ℝ)) + 1) / (p : ℝ) * ε := by
      have h1_lt : 1 < (2 * (∑ i : Fin (n - 1), (σ i : ℝ)) + 1) / (p : ℝ) := by
        rw [lt_div_iff₀ hp_pos]; linarith
      nlinarith
    have : ε ^ q < ((2 * (∑ i : Fin (n - 1), (σ i : ℝ)) + 1) / (p : ℝ) * ε) ^ q :=
      pow_lt_pow_left₀ hcoeff_gt hε_pos.le (by omega)
    linarith
  have hball : ∀ x ∈ shakenLattice p n σ ε, lqNorm q x < R →
      x = 0 ∨ (∃ j : Fin n, x = (shakenBasis p n ε).col j ∨ x = -(shakenBasis p n ε).col j) ∨
        x = shakenUVec p n σ ε ∨ x = -shakenUVec p n σ ε := by
    intro x hxL hxR
    obtain ⟨hx_span, hinit_mem⟩ := shakenLattice_mem_props hp.pos hn σ ε hxL
    have hinit_R : lqNorm q (Fin.init x) < R := (lqNorm_init_le hq x).trans_lt hxR
    rcases hR_ball (Fin.init x) hinit_mem hinit_R with h0 | ⟨j, hj | hj⟩ | hu | hu
    · left
      refine eq_of_mem_span_shakenBasis_of_init_eq hp.pos ε hx_span (Submodule.zero_mem _) ?_
      exact h0.trans (by ext r; rfl)
    · right; left; refine ⟨j, .inl ?_⟩
      refine eq_of_mem_span_shakenBasis_of_init_eq hp.pos ε hx_span
        (Submodule.subset_span ⟨j, rfl⟩) ?_
      rw [init_shakenBasis_col]; exact hj
    · right; left; refine ⟨j, .inr ?_⟩
      refine eq_of_mem_span_shakenBasis_of_init_eq hp.pos ε hx_span
        (Submodule.neg_mem _ (Submodule.subset_span ⟨j, rfl⟩)) ?_
      rw [show Fin.init (-(shakenBasis p n ε).col j) = -Fin.init ((shakenBasis p n ε).col j)
        from rfl, init_shakenBasis_col]
      exact hj
    · right; right; left
      refine eq_of_mem_span_shakenBasis_of_init_eq hp.pos ε hx_span ?_ ?_
      · rw [shakenUVec_eq_linearComb hp.pos hn σ ε]
        exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun j _ ↦
          Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩))
      · rw [init_shakenUVec]; exact hu
    · right; right; right
      refine eq_of_mem_span_shakenBasis_of_init_eq hp.pos ε hx_span ?_ ?_
      · rw [shakenUVec_eq_linearComb hp.pos hn σ ε]
        exact Submodule.neg_mem _ (Submodule.smul_mem _ _ (Submodule.sum_mem _ fun j _ ↦
          Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)))
      · rw [show Fin.init (-shakenUVec p n σ ε) = -Fin.init (shakenUVec p n σ ε) from rfl,
          init_shakenUVec]
        exact hu
  refine ⟨hu_lt_R, hv_lt_R, hv0_lt_vj, hv0_lt_u, hball, fun x hxL hx0 ↦ ?_⟩
  by_cases hxR : lqNorm q x < R
  · rcases hball x hxL hxR with rfl | ⟨j, rfl | rfl⟩ | rfl | rfl
    · exact absurd rfl hx0
    · by_cases hj0 : j.val = 0
      · have hj_eq : j = ⟨0, hn⟩ := Fin.ext hj0
        subst hj_eq; exact le_rfl
      · exact (hv0_lt_vj j hj0).le
    · rw [lqNorm_neg]
      by_cases hj0 : j.val = 0
      · have hj_eq : j = ⟨0, hn⟩ := Fin.ext hj0
        subst hj_eq; exact le_rfl
      · exact (hv0_lt_vj j hj0).le
    · exact hv0_lt_u.le
    · rw [lqNorm_neg]; exact hv0_lt_u.le
  · push Not at hxR
    exact (hv_lt_R ⟨0, hn⟩).le.trans hxR

/-- `shakenAltBasis p n σ ε` is a matrix basis of `shakenLattice p n σ ε` (`Lemma 4.7`,
`main.tex:644`). -/
theorem isLatticeBasis_shakenAltBasis {p n : ℕ} (hp : 0 < p) (hn : 1 ≤ n)
    (σ : Fin (n - 1) → ℤ) (ε : ℝ) :
    IsLatticeBasis (shakenAltBasis p n σ ε) (shakenLattice p n σ ε) := by
  have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
  let zeroIdx : Fin n := ⟨0, hn⟩
  have hspan : colSubmodule (shakenAltBasis p n σ ε) = shakenLattice p n σ ε := by
    refine le_antisymm ?_ ?_
    · rw [colSubmodule_def, Submodule.span_le, Set.range_subset_iff]; intro j
      have hcol : (shakenAltBasis p n σ ε).col j =
          if j.val = 0 then shakenUVec p n σ ε else (shakenBasis p n ε).col j := by
        ext i; simp only [Matrix.col_apply, shakenAltBasis, Matrix.of_apply]; split_ifs <;> rfl
      rw [hcol]
      split_ifs
      · exact Submodule.subset_span (.inr rfl)
      · exact Submodule.subset_span (.inl ⟨j, rfl⟩)
    · rw [shakenLattice, Submodule.span_le, Set.union_subset_iff, Set.range_subset_iff]
      refine ⟨fun j ↦ ?_, Set.singleton_subset_iff.mpr ?_⟩
      · by_cases hj0 : j.val = 0
        · have hj_eq : j = zeroIdx := Fin.ext hj0
          subst hj_eq
          have hrel : (shakenBasis p n ε).col zeroIdx =
              (p : ℤ) • shakenUVec p n σ ε -
                ∑ r ∈ Finset.univ.erase zeroIdx,
                  (if h : r.val = 0 then (1 : ℤ) else σ ⟨r.val - 1, by omega⟩) •
                    (shakenBasis p n ε).col r := by
            have hu := shakenUVec_eq_linearComb hp hn σ ε
            have hpu : (p : ℝ) • shakenUVec p n σ ε =
                ∑ r : Fin n, stageOneVec n σ r • (shakenBasis p n ε).col r := by
              rw [hu, smul_smul, mul_inv_cancel₀ hp0, one_smul]
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ zeroIdx)] at hpu
            have h0 : stageOneVec n σ zeroIdx • (shakenBasis p n ε).col zeroIdx =
                (shakenBasis p n ε).col zeroIdx := by simp [zeroIdx]
            rw [h0] at hpu
            ext i
            have hi := congrFun hpu i
            simp only [Pi.add_apply, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply] at hi ⊢
            simp only [zsmul_eq_mul, smul_eq_mul, Int.cast_natCast] at hi ⊢
            have hsum_eq : ∑ r ∈ Finset.univ.erase zeroIdx,
                ((if h : r.val = 0 then (1 : ℤ) else σ ⟨r.val - 1, by omega⟩ : ℤ) : ℝ) *
                  (shakenBasis p n ε).col r i =
                ∑ r ∈ Finset.univ.erase zeroIdx,
                  stageOneVec n σ r * (shakenBasis p n ε).col r i := by
              refine Finset.sum_congr rfl fun r hr ↦ ?_
              have hne : r.val ≠ 0 := fun h0 ↦ (Finset.mem_erase.mp hr).1 (Fin.ext h0)
              have hif : (if h : r.val = 0 then (1 : ℤ) else σ ⟨r.val - 1, by omega⟩) =
                  σ ⟨r.val - 1, by omega⟩ := by
                split_ifs with h
                · exact absurd h hne
                · rfl
              rw [hif, stageOneVec_of_ne_zero σ hne]
            linarith
          rw [hrel]
          refine Submodule.sub_mem _ (Submodule.smul_mem _ _ ?_)
            (Submodule.sum_mem _ fun r hr ↦ Submodule.smul_mem _ _ ?_)
          · have hcol0 : (shakenAltBasis p n σ ε).col zeroIdx = shakenUVec p n σ ε := by
              ext i; simp [shakenAltBasis, zeroIdx]
            rw [← hcol0, colSubmodule_def]; exact Submodule.subset_span ⟨zeroIdx, rfl⟩
          · have hne0 : r.val ≠ 0 := fun h0 ↦ (Finset.mem_erase.mp hr).1 (Fin.ext h0)
            have hcolr : (shakenAltBasis p n σ ε).col r = (shakenBasis p n ε).col r := by
              ext i; simp [shakenAltBasis, hne0]
            rw [← hcolr, colSubmodule_def]; exact Submodule.subset_span ⟨r, rfl⟩
        · have hcolj : (shakenAltBasis p n σ ε).col j = (shakenBasis p n ε).col j := by
            ext i; simp [shakenAltBasis, hj0]
          rw [← hcolj, colSubmodule_def]; exact Submodule.subset_span ⟨j, rfl⟩
      · have hcol0 : (shakenAltBasis p n σ ε).col zeroIdx = shakenUVec p n σ ε := by
          ext i; simp [shakenAltBasis, zeroIdx]
        rw [← hcol0, colSubmodule_def]; exact Submodule.subset_span ⟨zeroIdx, rfl⟩
  refine (isLatticeBasis_iff _ _).mpr ⟨?_, hspan⟩
  refine Fintype.linearIndependent_iff.mpr fun g hg j ↦ ?_
  have h0_eq : g zeroIdx = 0 := by
    have h0 := congrFun hg (Fin.castSucc zeroIdx)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h0
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ zeroIdx)] at h0
    have hfirst : (shakenAltBasis p n σ ε).col zeroIdx (Fin.castSucc zeroIdx) = 1 := by
      have hcol0 : (shakenAltBasis p n σ ε).col zeroIdx = shakenUVec p n σ ε := by
        ext i; simp [shakenAltBasis, zeroIdx]
      rw [hcol0,
        show shakenUVec p n σ ε (Fin.castSucc zeroIdx) = Fin.init (shakenUVec p n σ ε) zeroIdx
          from rfl, init_shakenUVec, stageOneVec_zero]
    have hrest : ∑ r ∈ Finset.univ.erase zeroIdx,
        g r * (shakenAltBasis p n σ ε).col r (Fin.castSucc zeroIdx) = 0 := by
      refine Finset.sum_eq_zero fun r hr ↦ ?_
      have hne0 : r.val ≠ 0 := fun h0 ↦ (Finset.mem_erase.mp hr).1 (Fin.ext h0)
      have hne_idx : zeroIdx ≠ r := fun h ↦ hne0 (by rw [← h])
      have hcolr : (shakenAltBasis p n σ ε).col r = (shakenBasis p n ε).col r := by
        ext i; simp [shakenAltBasis, hne0]
      rw [hcolr,
        show (shakenBasis p n ε).col r (Fin.castSucc zeroIdx) =
          Fin.init ((shakenBasis p n ε).col r) zeroIdx from rfl,
        init_shakenBasis_col, Pi.single_eq_of_ne hne_idx, mul_zero]
    rw [hfirst, hrest] at h0; linarith
  by_cases hj0 : j = zeroIdx
  · exact hj0 ▸ h0_eq
  · have hjval : j.val ≠ 0 := fun h ↦ hj0 (Fin.ext h)
    have hj := congrFun hg (Fin.castSucc j)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hj
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ zeroIdx), h0_eq, zero_mul, zero_add] at hj
    have hsum_j : ∑ r ∈ Finset.univ.erase zeroIdx,
        g r * (shakenAltBasis p n σ ε).col r (Fin.castSucc j) = g j * (p : ℝ) := by
      rw [Finset.sum_eq_single j]
      · have hcolj : (shakenAltBasis p n σ ε).col j = (shakenBasis p n ε).col j := by
          ext i; simp [shakenAltBasis, hjval]
        rw [hcolj,
          show (shakenBasis p n ε).col j (Fin.castSucc j) =
            Fin.init ((shakenBasis p n ε).col j) j from rfl,
          init_shakenBasis_col, Pi.single_eq_same]
      · intro r hr hrj
        have hne0 : r.val ≠ 0 := fun h0 ↦ (Finset.mem_erase.mp hr).1 (Fin.ext h0)
        have hcolr : (shakenAltBasis p n σ ε).col r = (shakenBasis p n ε).col r := by
          ext i; simp [shakenAltBasis, hne0]
        rw [hcolr,
          show (shakenBasis p n ε).col r (Fin.castSucc j) =
            Fin.init ((shakenBasis p n ε).col r) j from rfl,
          init_shakenBasis_col, Pi.single_eq_of_ne hrj.symm, mul_zero]
      · intro hnot
        exact absurd (Finset.mem_erase.mpr ⟨hj0, Finset.mem_univ j⟩) hnot
    rw [hsum_j] at hj
    exact (mul_eq_zero.mp hj).resolve_right hp0

/-- The first $\ell^q$ successive minimum of `shakenLattice p n σ ε` equals
`lqNorm q ((shakenBasis p n ε).col ⟨0, hn⟩)`. -/
theorem lqSuccessiveMin_zero_shakenLattice {q p n : ℕ} (hq : 1 ≤ q) (hp : Nat.Prime p)
    (hp3 : 3 ≤ p) (hn : 1 ≤ n) {σ : Fin (n - 1) → ℤ}
    (hσ_box : ∀ i, |(σ i : ℝ)| ≤ ((p : ℝ) - 1) / 2)
    (hσ_norm : lqNormMod q p (fun i ↦ (σ i : ℝ)) = ((p : ℝ) ^ q - 1) ^ (1 / (q : ℝ)))
    {R ε : ℝ} (hR : (p : ℝ) < R)
    (hR_ball : ∀ x ∈ amendedGridLattice p n σ, lqNorm q x < R →
      x = 0 ∨ (∃ i : Fin n, x = Pi.single i (p : ℝ) ∨ x = -Pi.single i (p : ℝ)) ∨
        x = stageOneVec n σ ∨ x = -stageOneVec n σ)
    (hε_pos : 0 < ε) (hε_half : ε < (R - (p : ℝ)) / 2)
    (hε_bound : (((n - 1 : ℕ) : ℝ) * ((p : ℝ) - 1) + 1) ^ q / (p : ℝ) ^ q * ε ^ q <
      R ^ q - (p : ℝ) ^ q)
    (hsum_gt_p : (p : ℝ) < 2 * (∑ i : Fin (n - 1), (σ i : ℝ)) + 1) :
    lqSuccessiveMin q (shakenLattice p n σ ε) 0 =
      lqNorm q ((shakenBasis p n ε).col ⟨0, hn⟩) := by
  have hmin := (shakenLattice_ball_and_shortest hq hp hp3 hn hσ_box hσ_norm hR hR_ball hε_pos
    hε_half hε_bound hsum_gt_p).2.2.2.2.2
  have hv0_mem : (shakenBasis p n ε).col ⟨0, hn⟩ ∈ shakenLattice p n σ ε :=
    Submodule.subset_span (.inl ⟨⟨0, hn⟩, rfl⟩)
  have hv0_ne : (shakenBasis p n ε).col ⟨0, hn⟩ ≠ 0 :=
    (linearIndependent_shakenBasis hp.pos ε).ne_zero ⟨0, hn⟩
  exact lqSuccessiveMin_zero_eq_of_min hq hv0_mem hv0_ne hmin

/-- Lemma 4.7 (`main.tex:638–653`): any matrix basis `M` of `shakenLattice p n σ ε` with
`maxColLqNorm q M < R` excludes `± (shakenBasis p n ε).col 0`. Consequently, no shortest
$\ell^q$-basis of `shakenLattice p n σ ε` contains a shortest nonzero vector. -/
theorem shakenLattice_no_shortest_basis {q p n : ℕ} (hq : 1 ≤ q) (hp : Nat.Prime p) (hp3 : 3 ≤ p)
    (hn : 1 ≤ n) {σ : Fin (n - 1) → ℤ}
    (hσ_box : ∀ i, |(σ i : ℝ)| ≤ ((p : ℝ) - 1) / 2)
    (hσ_norm : lqNormMod q p (fun i ↦ (σ i : ℝ)) = ((p : ℝ) ^ q - 1) ^ (1 / (q : ℝ)))
    (hσ_ne_pm1 : ∀ i, σ i ≠ 1 ∧ σ i ≠ -1)
    {R ε : ℝ} (hR : (p : ℝ) < R)
    (hR_ball : ∀ x ∈ amendedGridLattice p n σ, lqNorm q x < R →
      x = 0 ∨ (∃ i : Fin n, x = Pi.single i (p : ℝ) ∨ x = -Pi.single i (p : ℝ)) ∨
        x = stageOneVec n σ ∨ x = -stageOneVec n σ)
    (hε_pos : 0 < ε) (hε_half : ε < (R - (p : ℝ)) / 2)
    (hε_bound : (((n - 1 : ℕ) : ℝ) * ((p : ℝ) - 1) + 1) ^ q / (p : ℝ) ^ q * ε ^ q <
      R ^ q - (p : ℝ) ^ q)
    (hsum_gt_p : (p : ℝ) < 2 * (∑ i : Fin (n - 1), (σ i : ℝ)) + 1) :
    (∀ {k : ℕ} (M : Matrix (Fin (n + 1)) (Fin k) ℝ),
      IsLatticeBasis M (shakenLattice p n σ ε) → maxColLqNorm q M < R →
        ∀ r : Fin k, M.col r ≠ (shakenBasis p n ε).col ⟨0, hn⟩ ∧
          M.col r ≠ -(shakenBasis p n ε).col ⟨0, hn⟩) ∧
      (∀ {k : ℕ} (M : Matrix (Fin (n + 1)) (Fin k) ℝ),
        IsShortestBasis q M (shakenLattice p n σ ε) →
          ∀ r : Fin k, lqSuccessiveMin q (shakenLattice p n σ ε) 0 < lqNorm q (M.col r)) := by
  classical
  have hp_pos : (0 : ℝ) < p := by positivity
  have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  obtain ⟨hu_lt_R, hv_lt_R, hv0_lt_vj, hv0_lt_u, hball, -⟩ :=
    shakenLattice_ball_and_shortest hq hp hp3 hn hσ_box hσ_norm hR hR_ball hε_pos hε_half
      hε_bound hsum_gt_p
  let zeroIdx : Fin n := ⟨0, hn⟩
  have hexcl : ∀ {k : ℕ} (M : Matrix (Fin (n + 1)) (Fin k) ℝ),
      IsLatticeBasis M (shakenLattice p n σ ε) → maxColLqNorm q M < R →
        ∀ r : Fin k, M.col r ≠ (shakenBasis p n ε).col zeroIdx ∧
          M.col r ≠ -(shakenBasis p n ε).col zeroIdx := by
    intro k M hM hMR r₀
    have hk_eq : k = n :=
      hM.card_eq_finrank.trans (isLatticeBasis_shakenAltBasis hp.pos hn σ ε).card_eq_finrank.symm
    subst k
    obtain ⟨hM_lin, hM_span⟩ := (isLatticeBasis_iff M _).mp hM
    refine ⟨?_, ?_⟩ <;> intro hr₀_one <;>
      have hr₀ : M.col r₀ = (shakenBasis p n ε).col zeroIdx ∨
          M.col r₀ = -(shakenBasis p n ε).col zeroIdx := by
        first | exact .inl hr₀_one | exact .inr hr₀_one
    all_goals
    · have hcol_mem : ∀ r : Fin n,
          (∃ j : Fin n, M.col r = (shakenBasis p n ε).col j ∨
            M.col r = -(shakenBasis p n ε).col j) ∨
          (M.col r = shakenUVec p n σ ε ∨ M.col r = -shakenUVec p n σ ε) := fun r ↦ by
        have hmem : M.col r ∈ shakenLattice p n σ ε :=
          hM_span ▸ colSubmodule_def M ▸ Submodule.subset_span ⟨r, rfl⟩
        have hlt : lqNorm q (M.col r) < R := (lqNorm_col_le_maxColLqNorm q M r).trans_lt hMR
        rcases hball (M.col r) hmem hlt with h0 | h1 | h2
        · exfalso; exact hM_lin.ne_zero r h0
        · exact .inl h1
        · exact .inr h2
      let tag : Fin n → Option (Fin n) := fun r ↦
        if h : ∃ j : Fin n, M.col r = (shakenBasis p n ε).col j ∨
            M.col r = -(shakenBasis p n ε).col j then some h.choose else none
      have htag_of_eq : ∀ (r j : Fin n),
          M.col r = (shakenBasis p n ε).col j ∨ M.col r = -(shakenBasis p n ε).col j →
            tag r = some j := fun r j hj ↦ by
        have hex : ∃ j', M.col r = (shakenBasis p n ε).col j' ∨
            M.col r = -(shakenBasis p n ε).col j' := ⟨j, hj⟩
        have hch : hex.choose = j := by
          rcases hex.choose_spec with h1 | h1 <;> rcases hj with h2 | h2
          · have hc := congrFun (congrArg Fin.init (h1.symm.trans h2)) j
            simp only [init_shakenBasis_col, Pi.single_apply, ↓reduceIte] at hc
            by_contra hne; simp only [Ne.symm hne, ↓reduceIte] at hc; linarith
          · have hc := congrFun (congrArg Fin.init (h1.symm.trans h2)) j
            simp only [show Fin.init (-(shakenBasis p n ε).col j) =
              -Fin.init ((shakenBasis p n ε).col j) from rfl, Pi.neg_apply,
              init_shakenBasis_col, Pi.single_apply, ↓reduceIte] at hc
            by_contra hne; simp only [Ne.symm hne, ↓reduceIte] at hc; linarith
          · have hc := congrFun (congrArg Fin.init (h1.symm.trans h2)) j
            simp only [show ∀ x, Fin.init (-(shakenBasis p n ε).col x) =
              -Fin.init ((shakenBasis p n ε).col x) from fun _ ↦ rfl, Pi.neg_apply,
              init_shakenBasis_col, Pi.single_apply, ↓reduceIte] at hc
            by_contra hne; simp only [Ne.symm hne, ↓reduceIte] at hc; linarith
          · have hc := congrFun (congrArg Fin.init (h1.symm.trans h2)) j
            simp only [show ∀ x, Fin.init (-(shakenBasis p n ε).col x) =
              -Fin.init ((shakenBasis p n ε).col x) from fun _ ↦ rfl, Pi.neg_apply,
              init_shakenBasis_col, Pi.single_apply, ↓reduceIte] at hc
            by_contra hne; simp only [Ne.symm hne, ↓reduceIte] at hc; linarith
        simp [tag, hex, hch]
      have hcard_lt :
          (Finset.univ.image tag).card < (Finset.univ : Finset (Option (Fin n))).card := by
        calc (Finset.univ.image tag).card
            ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_image_le
          _ = n := Fintype.card_fin n
          _ < n + 1 := Nat.lt_succ_self n
          _ = (Finset.univ : Finset (Option (Fin n))).card := by simp
      obtain ⟨x_miss, _, hx_not_mem⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard_lt
      cases x_miss with
      | none =>
        have hall_basis : ∀ r : Fin n, ∃ j : Fin n,
            M.col r = (shakenBasis p n ε).col j ∨ M.col r = -(shakenBasis p n ε).col j :=
          fun r ↦ by
            by_contra hnot
            exact hx_not_mem (Finset.mem_image.mpr ⟨r, Finset.mem_univ r, by simp [tag, hnot]⟩)
        have hu_mem : shakenUVec p n σ ε ∈ colSubmodule M :=
          hM_span.symm ▸ Submodule.subset_span (.inr rfl)
        obtain ⟨c, hc⟩ := (mem_colSubmodule_iff_sum M _).mp hu_mem
        have h0 := congrFun hc (Fin.castSucc zeroIdx)
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h0
        rw [show shakenUVec p n σ ε (Fin.castSucc zeroIdx) =
            Fin.init (shakenUVec p n σ ε) zeroIdx from rfl, init_shakenUVec,
          stageOneVec_zero] at h0
        have hdiv_p : ∀ r : Fin n, ∃ a : ℤ,
            M.col r (Fin.castSucc zeroIdx) = (a : ℝ) * (p : ℝ) := fun r ↦ by
          obtain ⟨j, hj | hj⟩ := hall_basis r
          · rw [hj,
              show (shakenBasis p n ε).col j (Fin.castSucc zeroIdx) =
                Fin.init ((shakenBasis p n ε).col j) zeroIdx from rfl,
              init_shakenBasis_col]
            by_cases hji : j = zeroIdx
            · subst hji; exact ⟨1, by simp⟩
            · exact ⟨0, by simp [Pi.single_eq_of_ne (Ne.symm hji)]⟩
          · rw [hj, Pi.neg_apply,
              show (shakenBasis p n ε).col j (Fin.castSucc zeroIdx) =
                Fin.init ((shakenBasis p n ε).col j) zeroIdx from rfl,
              init_shakenBasis_col]
            by_cases hji : j = zeroIdx
            · subst hji; exact ⟨-1, by simp⟩
            · exact ⟨0, by simp [Pi.single_eq_of_ne (Ne.symm hji)]⟩
        choose a ha using hdiv_p
        have hint : ((∑ r : Fin n, c r * a r : ℤ) : ℝ) * (p : ℝ) = 1 := by
          push_cast; rw [Finset.sum_mul]
          calc ∑ r : Fin n, (c r : ℝ) * (a r : ℝ) * (p : ℝ)
              = ∑ r : Fin n, (c r : ℝ) * M.col r (Fin.castSucc zeroIdx) :=
                Finset.sum_congr rfl fun r _ ↦ by rw [ha r]; ring
            _ = 1 := h0
        have hp_le1 : (p : ℤ) ≤ 1 := by
          have hdvd : (p : ℤ) ∣ 1 := ⟨∑ r : Fin n, c r * a r, by
            have : (((p : ℤ) * ∑ r : Fin n, c r * a r : ℤ) : ℝ) = ((1 : ℤ) : ℝ) := by
              rw [Int.cast_mul, mul_comm, Int.cast_natCast, hint]; norm_num
            exact (Int.cast_injective this).symm⟩
          exact Int.le_of_dvd zero_lt_one hdvd
        omega
      | some j₀ =>
        have hj₀_ne : j₀ ≠ zeroIdx := fun h ↦ by
          have hmem := Finset.mem_image.mpr ⟨r₀, Finset.mem_univ r₀, htag_of_eq r₀ zeroIdx hr₀⟩
          rw [← h] at hmem
          exact hx_not_mem hmem
        let i₀ : Fin (n - 1) := ⟨j₀.val - 1, by
          have : j₀.val ≠ 0 := fun h ↦ hj₀_ne (Fin.ext h)
          omega⟩
        let s : ℤ := σ i₀
        have hnot_j₀ : ∀ r : Fin n, M.col r ≠ (shakenBasis p n ε).col j₀ ∧
            M.col r ≠ -(shakenBasis p n ε).col j₀ := fun r ↦
          ⟨fun h ↦ hx_not_mem (Finset.mem_image.mpr
            ⟨r, Finset.mem_univ r, htag_of_eq r j₀ (.inl h)⟩),
           fun h ↦ hx_not_mem (Finset.mem_image.mpr
            ⟨r, Finset.mem_univ r, htag_of_eq r j₀ (.inr h)⟩)⟩
        have hvj₀_mem : (shakenBasis p n ε).col j₀ ∈ colSubmodule M :=
          hM_span.symm ▸ Submodule.subset_span (.inl ⟨j₀, rfl⟩)
        obtain ⟨c, hc⟩ := (mem_colSubmodule_iff_sum M _).mp hvj₀_mem
        have hj := congrFun hc (Fin.castSucc j₀)
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hj
        have hvj₀_coord : (shakenBasis p n ε).col j₀ (Fin.castSucc j₀) = p := by
          rw [show (shakenBasis p n ε).col j₀ (Fin.castSucc j₀) =
            Fin.init ((shakenBasis p n ε).col j₀) j₀ from rfl, init_shakenBasis_col,
            Pi.single_eq_same]
        rw [hvj₀_coord] at hj
        have hdiv_s : ∀ r : Fin n, ∃ a : ℤ,
            M.col r (Fin.castSucc j₀) = (a : ℝ) * (s : ℝ) := fun r ↦ by
          rcases hcol_mem r with ⟨j, hjr | hjr⟩ | (hur | hur)
          · have hne : j ≠ j₀ := fun h ↦ (hnot_j₀ r).1 (h ▸ hjr)
            refine ⟨0, ?_⟩
            rw [hjr,
              show (shakenBasis p n ε).col j (Fin.castSucc j₀) =
                Fin.init ((shakenBasis p n ε).col j) j₀ from rfl,
              init_shakenBasis_col, Pi.single_eq_of_ne (Ne.symm hne)]
            simp
          · have hne : j ≠ j₀ := fun h ↦ (hnot_j₀ r).2 (h ▸ hjr)
            refine ⟨0, ?_⟩
            rw [hjr, Pi.neg_apply,
              show (shakenBasis p n ε).col j (Fin.castSucc j₀) =
                Fin.init ((shakenBasis p n ε).col j) j₀ from rfl,
              init_shakenBasis_col, Pi.single_eq_of_ne (Ne.symm hne)]
            simp
          · refine ⟨1, ?_⟩
            have hne0 : j₀.val ≠ 0 := fun h ↦ hj₀_ne (Fin.ext h)
            rw [hur, show shakenUVec p n σ ε (Fin.castSucc j₀) = Fin.init (shakenUVec p n σ ε) j₀
              from rfl, init_shakenUVec, stageOneVec_of_ne_zero σ hne0]
            dsimp [s, i₀]; ring
          · refine ⟨-1, ?_⟩
            have hne0 : j₀.val ≠ 0 := fun h ↦ hj₀_ne (Fin.ext h)
            rw [hur, Pi.neg_apply,
              show shakenUVec p n σ ε (Fin.castSucc j₀) = Fin.init (shakenUVec p n σ ε) j₀
                from rfl, init_shakenUVec, stageOneVec_of_ne_zero σ hne0]
            dsimp [s, i₀]; ring
        choose a ha using hdiv_s
        have hdvd_s : s ∣ (p : ℤ) := ⟨∑ r : Fin n, c r * a r, by
          have : ((s * ∑ r : Fin n, c r * a r : ℤ) : ℝ) = ((p : ℤ) : ℝ) := by
            rw [Int.cast_mul, mul_comm]
            push_cast; rw [Finset.sum_mul]
            calc ∑ r : Fin n, (c r : ℝ) * (a r : ℝ) * (s : ℝ)
                = ∑ r : Fin n, (c r : ℝ) * M.col r (Fin.castSucc j₀) :=
                  Finset.sum_congr rfl fun r _ ↦ by rw [ha r]; ring
              _ = p := hj
          exact (Int.cast_injective this).symm⟩
        have hs_abs_le : |(s : ℝ)| ≤ ((p : ℝ) - 1) / 2 := hσ_box i₀
        have hs_lt_p : s.natAbs < p := by
          have : ((s.natAbs : ℤ) : ℝ) ≤ ((p : ℝ) - 1) / 2 := by
            rw [← Int.cast_abs, Int.abs_eq_natAbs] at hs_abs_le
            exact hs_abs_le
          have : 2 * (s.natAbs : ℤ) ≤ (p : ℤ) - 1 := by
            have : ((2 * s.natAbs : ℤ) : ℝ) ≤ (p : ℝ) - 1 := by push_cast; linarith
            exact_mod_cast this
          omega
        have hs_dvd_nat : s.natAbs ∣ p := Int.natAbs_dvd_natAbs.mpr hdvd_s
        rcases hp.eq_one_or_self_of_dvd s.natAbs hs_dvd_nat with hs1 | hsp
        · have hs_pm1 : s = 1 ∨ s = -1 := by
            rcases Int.natAbs_eq s with h | h <;> [left; right] <;> omega
          rcases hs_pm1 with hs1' | hsm1'
          · exact (hσ_ne_pm1 i₀).1 hs1'
          · exact (hσ_ne_pm1 i₀).2 hsm1'
        · omega
  refine ⟨hexcl, fun {k} M hM r ↦ ?_⟩
  obtain ⟨hM_basis, hM_min⟩ := (isShortestBasis_iff q M _).mp hM
  obtain ⟨hM_lin, hM_span⟩ := (isLatticeBasis_iff M _).mp hM_basis
  have hMR : maxColLqNorm q M < R := by
    refine (hM_min _ (isLatticeBasis_shakenAltBasis hp.pos hn σ ε)).trans_lt ?_
    obtain ⟨j, hj⟩ := exists_col_lqNorm_eq_maxColLqNorm q hn (shakenAltBasis p n σ ε)
    rw [← hj]
    have hcol : (shakenAltBasis p n σ ε).col j =
        if j.val = 0 then shakenUVec p n σ ε else (shakenBasis p n ε).col j := by
      ext i; simp only [Matrix.col_apply, shakenAltBasis, Matrix.of_apply]; split_ifs <;> rfl
    rw [hcol]
    split_ifs
    · exact hu_lt_R
    · exact hv_lt_R j
  have hmem : M.col r ∈ shakenLattice p n σ ε :=
    hM_span ▸ colSubmodule_def M ▸ Submodule.subset_span ⟨r, rfl⟩
  have hlt : lqNorm q (M.col r) < R := (lqNorm_col_le_maxColLqNorm q M r).trans_lt hMR
  have hne_v0 := hexcl M hM_basis hMR r
  rw [lqSuccessiveMin_zero_shakenLattice hq hp hp3 hn hσ_box hσ_norm hR hR_ball hε_pos hε_half
    hε_bound hsum_gt_p]
  rcases hball (M.col r) hmem hlt with h0 | ⟨j, hj | hj⟩ | hu | hu
  · exact absurd h0 (hM_lin.ne_zero r)
  · have hj0 : j.val ≠ 0 := fun h0 ↦ hne_v0.1 (hj.trans (congrArg _ (Fin.ext h0)))
    rw [hj]; exact hv0_lt_vj j hj0
  · have hj0 : j.val ≠ 0 := fun h0 ↦ hne_v0.2 (hj.trans (congrArg
      (fun x ↦ -(shakenBasis p n ε).col x) (Fin.ext h0)))
    rw [hj, lqNorm_neg]; exact hv0_lt_vj j hj0
  · rw [hu]; exact hv0_lt_u
  · rw [hu, lqNorm_neg]; exact hv0_lt_u

/-- Corollary 4.8 (`main.tex:655–668`): for any `1 ≤ q` and `1 ≤ q'`, there exists `ε > 0` such
that no basis of `shakenLattice p n σ ε` minimizing the $\ell^{q'}$ basis length
`lqBasisLength q q'` contains a shortest nonzero vector of `shakenLattice p n σ ε`. -/
theorem shakenLattice_no_min_lq_basis {q p n : ℕ} {q' : ℝ} (hq : 1 ≤ q) (hq' : 1 ≤ q')
    (hp : Nat.Prime p) (hp3 : 3 ≤ p) (hn : 1 ≤ n) {σ : Fin (n - 1) → ℤ}
    (hσ_box : ∀ i, |(σ i : ℝ)| ≤ ((p : ℝ) - 1) / 2)
    (hσ_norm : lqNormMod q p (fun i ↦ (σ i : ℝ)) = ((p : ℝ) ^ q - 1) ^ (1 / (q : ℝ)))
    (hσ_ne_pm1 : ∀ i, σ i ≠ 1 ∧ σ i ≠ -1)
    {R : ℝ} (hR : (p : ℝ) < R)
    (hR_ball : ∀ x ∈ amendedGridLattice p n σ, lqNorm q x < R →
      x = 0 ∨ (∃ i : Fin n, x = Pi.single i (p : ℝ) ∨ x = -Pi.single i (p : ℝ)) ∨
        x = stageOneVec n σ ∨ x = -stageOneVec n σ)
    (hsum_gt_p : (p : ℝ) < 2 * (∑ i : Fin (n - 1), (σ i : ℝ)) + 1) :
    ∃ ε : ℝ, 0 < ε ∧
      ∀ {k : ℕ} (M : Matrix (Fin (n + 1)) (Fin k) ℝ),
        IsMinLqBasis q q' M (shakenLattice p n σ ε) →
          ∀ r : Fin k, lqSuccessiveMin q (shakenLattice p n σ ε) 0 < lqNorm q (M.col r) := by
  have hp_pos : (0 : ℝ) < p := by positivity
  have hsum_pos : 0 < 2 * (∑ i : Fin (n - 1), (σ i : ℝ)) + 1 := by linarith
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr (by omega)
  have hq'_pos : (0 : ℝ) < q' := lt_of_lt_of_le zero_lt_one hq'
  have hRp_q : 0 < R ^ q - (p : ℝ) ^ q := sub_pos.mpr (pow_lt_pow_left₀ hR hp_pos.le (by omega))
  have hRp_q' : 0 < R ^ q' - (p : ℝ) ^ q' := sub_pos.mpr (Real.rpow_lt_rpow hp_pos.le hR hq'_pos)
  let C : ℝ := max (((n - 1 : ℕ) : ℝ) * ((p : ℝ) - 1) + 1) (2 * (p : ℝ))
  have hC_pos : 0 < C := lt_of_lt_of_le (by positivity) (le_max_right _ _)
  let f : ℝ → ℝ := fun t ↦
    (n : ℝ) * ((p : ℝ) ^ q + (C / (p : ℝ) * t) ^ q) ^ (q' / (q : ℝ))
  have hf_cont : Continuous f := by
    refine continuous_const.mul (Continuous.rpow_const (by fun_prop) fun _ ↦ Or.inr (by positivity))
  have hf_zero : f 0 = (n : ℝ) * (p : ℝ) ^ q' := by
    dsimp [f]
    have h0q : (0 : ℝ) ^ q = 0 := zero_pow (by omega)
    rw [mul_zero, h0q, add_zero, ← Real.rpow_natCast, ← Real.rpow_mul hp_pos.le,
      mul_div_cancel₀ _ hq_pos.ne']
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp (hf_cont.continuousAt (x := 0))
    (R ^ q' - (p : ℝ) ^ q') hRp_q'
  let B₀ : ℝ := (R ^ q - (p : ℝ) ^ q) / (2 * (C / (p : ℝ)) ^ q)
  have hB₀_pos : 0 < B₀ := div_pos hRp_q (by positivity)
  let ε : ℝ := min (min (min ((R - (p : ℝ)) / 4) (δ / 2)) 1) B₀
  have hε_pos : 0 < ε := lt_min (lt_min (lt_min (by linarith) (by linarith)) zero_lt_one) hB₀_pos
  have hε_half : ε < (R - (p : ℝ)) / 2 := by
    have : ε ≤ (R - (p : ℝ)) / 4 :=
      le_trans (min_le_left _ _) (le_trans (min_le_left _ _) (min_le_left _ _))
    linarith
  have hε_δ : ε < δ := by
    have : ε ≤ δ / 2 :=
      le_trans (min_le_left _ _) (le_trans (min_le_left _ _) (min_le_right _ _))
    linarith
  have hε_le1 : ε ≤ 1 := le_trans (min_le_left _ _) (min_le_right _ _)
  have hε_le_B₀ : ε ≤ B₀ := min_le_right _ _
  have hε_bound : (((n - 1 : ℕ) : ℝ) * ((p : ℝ) - 1) + 1) ^ q / (p : ℝ) ^ q * ε ^ q <
      R ^ q - (p : ℝ) ^ q := by
    have h1 : (((n - 1 : ℕ) : ℝ) * ((p : ℝ) - 1) + 1) / (p : ℝ) ≤ C / (p : ℝ) :=
      div_le_div_of_nonneg_right (le_max_left _ _) hp_pos.le
    have h2 : (((n - 1 : ℕ) : ℝ) * ((p : ℝ) - 1) + 1) ^ q / (p : ℝ) ^ q ≤ (C / (p : ℝ)) ^ q := by
      rw [← div_pow]
      have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.one_lt.le
      have hnum_nn : 0 ≤ ((n - 1 : ℕ) : ℝ) * ((p : ℝ) - 1) + 1 := by
        nlinarith [show (0 : ℝ) ≤ (n - 1 : ℕ) from Nat.cast_nonneg _]
      exact pow_le_pow_left₀ (div_nonneg hnum_nn hp_pos.le) h1 q
    have h3 : ε ^ q ≤ ε := pow_le_of_le_one hε_pos.le hε_le1 (by omega)
    have h4 : (C / (p : ℝ)) ^ q * ε ≤ (R ^ q - (p : ℝ) ^ q) / 2 := by
      have := mul_le_mul_of_nonneg_left hε_le_B₀ (by positivity : 0 ≤ (C / (p : ℝ)) ^ q)
      have hcancel : (C / (p : ℝ)) ^ q * B₀ = (R ^ q - (p : ℝ) ^ q) / 2 := by
        dsimp [B₀]; field_simp
      linarith
    have h5 : (C / (p : ℝ)) ^ q * ε ^ q ≤ (C / (p : ℝ)) ^ q * ε :=
      mul_le_mul_of_nonneg_left h3 (by positivity)
    have h6 : (((n - 1 : ℕ) : ℝ) * ((p : ℝ) - 1) + 1) ^ q / (p : ℝ) ^ q * ε ^ q ≤
        (C / (p : ℝ)) ^ q * ε ^ q :=
      mul_le_mul_of_nonneg_right h2 (pow_nonneg hε_pos.le q)
    linarith
  obtain ⟨hu_lt_R, hv_lt_R, hv0_lt_vj, hv0_lt_u, hball, hmin_v0⟩ :=
    shakenLattice_ball_and_shortest hq hp hp3 hn hσ_box hσ_norm hR hR_ball hε_pos hε_half
      hε_bound hsum_gt_p
  obtain ⟨hexcl, -⟩ := shakenLattice_no_shortest_basis hq hp hp3 hn hσ_box hσ_norm hσ_ne_pm1 hR
    hR_ball hε_pos hε_half hε_bound hsum_gt_p
  refine ⟨ε, hε_pos, fun {k} M hM r ↦ ?_⟩
  obtain ⟨hM_basis, hM_min⟩ := (isMinLqBasis_iff q q' M _).mp hM
  obtain ⟨hM_lin, hM_span⟩ := (isLatticeBasis_iff M _).mp hM_basis
  rw [lqSuccessiveMin_zero_shakenLattice hq hp hp3 hn hσ_box hσ_norm hR hR_ball hε_pos hε_half
    hε_bound hsum_gt_p]
  have hmem : M.col r ∈ shakenLattice p n σ ε :=
    hM_span ▸ colSubmodule_def M ▸ Submodule.subset_span ⟨r, rfl⟩
  by_cases hMR : maxColLqNorm q M < R
  · have hne_v0 := hexcl M hM_basis hMR r
    have hlt : lqNorm q (M.col r) < R := (lqNorm_col_le_maxColLqNorm q M r).trans_lt hMR
    rcases hball (M.col r) hmem hlt with h0 | ⟨j, hj | hj⟩ | hu | hu
    · exact absurd h0 (hM_lin.ne_zero r)
    · have hj0 : j.val ≠ 0 := fun h0 ↦ hne_v0.1 (hj.trans (congrArg _ (Fin.ext h0)))
      rw [hj]; exact hv0_lt_vj j hj0
    · have hj0 : j.val ≠ 0 := fun h0 ↦ hne_v0.2 (hj.trans (congrArg
        (fun x ↦ -(shakenBasis p n ε).col x) (Fin.ext h0)))
      rw [hj, lqNorm_neg]; exact hv0_lt_vj j hj0
    · rw [hu]; exact hv0_lt_u
    · rw [hu, lqNorm_neg]; exact hv0_lt_u
  · push Not at hMR
    have hk_eq : k = n :=
      hM_basis.card_eq_finrank.trans
        (isLatticeBasis_shakenAltBasis hp.pos hn σ ε).card_eq_finrank.symm
    subst k
    obtain ⟨r₀, hr₀⟩ := exists_col_lqNorm_eq_maxColLqNorm q hn M
    have hr₀_ge_R : R ≤ lqNorm q (M.col r₀) := hr₀ ▸ hMR
    have hsum_M : R ^ q' + ((n - 1 : ℕ) : ℝ) * (p : ℝ) ^ q' ≤
        ∑ j : Fin n, lqNorm q (M.col j) ^ q' := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r₀)]
      refine add_le_add (Real.rpow_le_rpow (hp_pos.le.trans hR.le) hr₀_ge_R hq'_pos.le) ?_
      have herase_card : ((Finset.univ : Finset (Fin n)).erase r₀).card = n - 1 := by
        simp [Finset.card_erase_of_mem]
      calc ((n - 1 : ℕ) : ℝ) * (p : ℝ) ^ q'
          = ∑ _ ∈ (Finset.univ : Finset (Fin n)).erase r₀, (p : ℝ) ^ q' := by
            rw [Finset.sum_const, herase_card, nsmul_eq_mul]
        _ ≤ ∑ j ∈ (Finset.univ : Finset (Fin n)).erase r₀, lqNorm q (M.col j) ^ q' := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            have hp_le_col : (p : ℝ) ≤ lqNorm q (M.col j) := by
              have hp_le_v0 : (p : ℝ) ≤ lqNorm q ((shakenBasis p n ε).col ⟨0, hn⟩) := by
                rw [lqNorm_shakenBasis_zero hq hn hε_pos.le]
                calc (p : ℝ) = ((p : ℝ) ^ q) ^ (1 / (q : ℝ)) := by
                      rw [← Real.rpow_natCast, ← Real.rpow_mul hp_pos.le,
                        mul_one_div_cancel hq_pos.ne', Real.rpow_one]
                  _ ≤ ((p : ℝ) ^ q + ε ^ q) ^ (1 / (q : ℝ)) :=
                      Real.rpow_le_rpow (by positivity) (by linarith [pow_nonneg hε_pos.le q])
                        (by positivity)
              exact hp_le_v0.trans (hmin_v0 (M.col j)
                (hM_span ▸ colSubmodule_def M ▸ Submodule.subset_span ⟨j, rfl⟩) (hM_lin.ne_zero j))
            exact Real.rpow_le_rpow hp_pos.le hp_le_col hq'_pos.le
    have hsum_alt : ∑ j : Fin n, lqNorm q ((shakenAltBasis p n σ ε).col j) ^ q' ≤ f ε := by
      have hcol_le : ∀ j : Fin n,
          lqNorm q ((shakenAltBasis p n σ ε).col j) ^ q' ≤
            ((p : ℝ) ^ q + (C / (p : ℝ) * ε) ^ q) ^ (q' / (q : ℝ)) := fun j ↦ by
        have hpow_le : lqNorm q ((shakenAltBasis p n σ ε).col j) ^ q ≤
            (p : ℝ) ^ q + (C / (p : ℝ) * ε) ^ q := by
          have hcol : (shakenAltBasis p n σ ε).col j =
              if j.val = 0 then shakenUVec p n σ ε else (shakenBasis p n ε).col j := by
            ext i; simp only [Matrix.col_apply, shakenAltBasis, Matrix.of_apply]; split_ifs <;> rfl
          rw [hcol]
          split_ifs with hj0
          · have hlast_nn : 0 ≤ (2 * (∑ i : Fin (n - 1), (σ i : ℝ)) + 1) / (p : ℝ) * ε :=
              mul_nonneg (div_nonneg hsum_pos.le hp_pos.le) hε_pos.le
            rw [lqNorm_snoc_pow hq, init_shakenUVec,
              lqNorm_stageOneVec hq hp3 hn hσ_box hσ_norm, last_shakenUVec,
              abs_of_nonneg hlast_nn]
            have hsum_le : 2 * (∑ i : Fin (n - 1), (σ i : ℝ)) + 1 ≤ C := by
              have h1 : ∑ i : Fin (n - 1), (σ i : ℝ) ≤
                  ((n - 1 : ℕ) : ℝ) * (((p : ℝ) - 1) / 2) := by
                calc ∑ i : Fin (n - 1), (σ i : ℝ)
                    ≤ ∑ _ : Fin (n - 1), (((p : ℝ) - 1) / 2) :=
                      Finset.sum_le_sum fun i _ ↦ (le_abs_self _).trans (hσ_box i)
                  _ = ((n - 1 : ℕ) : ℝ) * (((p : ℝ) - 1) / 2) := by simp
              have h2 : 2 * (∑ i : Fin (n - 1), (σ i : ℝ)) + 1 ≤
                  ((n - 1 : ℕ) : ℝ) * ((p : ℝ) - 1) + 1 := by linarith
              exact h2.trans (le_max_left _ _)
            have hcoeff : (2 * (∑ i : Fin (n - 1), (σ i : ℝ)) + 1) / (p : ℝ) * ε ≤
                C / (p : ℝ) * ε :=
              mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hsum_le hp_pos.le) hε_pos.le
            linarith [pow_le_pow_left₀ hlast_nn hcoeff q]
          · rw [lqNorm_shakenBasis_of_ne_zero hq hε_pos.le hj0, ← Real.rpow_natCast,
              ← Real.rpow_mul (by positivity), one_div_mul_cancel hq_pos.ne', Real.rpow_one]
            have hcoeff : 2 * ε ≤ C / (p : ℝ) * ε := by
              have h2p : 2 ≤ C / (p : ℝ) := by
                rw [le_div_iff₀ hp_pos]; exact le_max_right _ _
              nlinarith
            linarith [pow_le_pow_left₀ (by positivity) hcoeff q]
        calc lqNorm q ((shakenAltBasis p n σ ε).col j) ^ q'
            = (lqNorm q ((shakenAltBasis p n σ ε).col j) ^ q) ^ (q' / (q : ℝ)) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul (lqNorm_nonneg _ _),
                mul_div_cancel₀ _ hq_pos.ne']
          _ ≤ ((p : ℝ) ^ q + (C / (p : ℝ) * ε) ^ q) ^ (q' / (q : ℝ)) :=
              Real.rpow_le_rpow (pow_nonneg (lqNorm_nonneg _ _) q) hpow_le (by positivity)
      calc ∑ j : Fin n, lqNorm q ((shakenAltBasis p n σ ε).col j) ^ q'
          ≤ ∑ _ : Fin n, ((p : ℝ) ^ q + (C / (p : ℝ) * ε) ^ q) ^ (q' / (q : ℝ)) :=
            Finset.sum_le_sum fun j _ ↦ hcol_le j
        _ = f ε := by simp [f]
    have hf_lt : f ε < R ^ q' + ((n - 1 : ℕ) : ℝ) * (p : ℝ) ^ q' := by
      have hdist : |f ε - f 0| < R ^ q' - (p : ℝ) ^ q' := by
        simpa [Real.dist_eq] using hδ (by simpa [Real.dist_eq, abs_of_pos hε_pos] using hε_δ)
      have hsub : f ε - f 0 < R ^ q' - (p : ℝ) ^ q' := (le_abs_self _).trans_lt hdist
      have hn1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub hn, Nat.cast_one]
      rw [hf_zero] at hsub; rw [hn1]; linarith
    have hle_alt := ((isMinLqBasis_iff_sum_rpow_le hq'_pos M _).mp hM).2
      (shakenAltBasis p n σ ε) (isLatticeBasis_shakenAltBasis hp.pos hn σ ε)
    linarith

/-- Isometric full-rank realization for `q = 2` (`main.tex:611`): any rank-`n` sublattice
`L ≤ ℝ^{n+1}` with matrix basis `B : Matrix (Fin (n + 1)) (Fin n) ℝ` is linearly isometric to a
full-rank `ℤ`-lattice `L_full ≤ ℝⁿ` (`IsZLattice ℝ L_full`, `ZLattice.rank L_full = n`),
preserving $\ell^2$ norms, shortest vectors, shortest bases, and $\ell^{q'}$-minimal bases. -/
theorem exists_fullRank_q2_of_sublattice {n : ℕ} {L : Submodule ℤ (Fin (n + 1) → ℝ)}
    {B : Matrix (Fin (n + 1)) (Fin n) ℝ} (hB : IsLatticeBasis B L) :
    ∃ (L_full : Submodule ℤ (Fin n → ℝ)) (φ : (Fin n → ℝ) →ₗ[ℝ] (Fin (n + 1) → ℝ))
      (_ : DiscreteTopology L_full),
      IsZLattice ℝ L_full ∧
      Function.Injective φ ∧
      (∀ y : Fin n → ℝ, lqNorm 2 (φ y) = lqNorm 2 y) ∧
      (∀ y : Fin n → ℝ, y ∈ L_full ↔ φ y ∈ L) ∧
      (∀ x ∈ L, ∃ y ∈ L_full, φ y = x) ∧
      lqSuccessiveMin 2 L_full 0 = lqSuccessiveMin 2 L 0 ∧
      (∀ {k : ℕ} (M : Matrix (Fin n) (Fin k) ℝ),
        IsShortestBasis 2 M L_full →
          IsShortestBasis 2 (Matrix.of fun i r ↦ φ (M.col r) i) L) ∧
      (∀ {q' : ℝ} {k : ℕ} (M : Matrix (Fin n) (Fin k) ℝ),
        IsMinLqBasis 2 q' M L_full →
          IsMinLqBasis 2 q' (Matrix.of fun i r ↦ φ (M.col r) i) L) := by
  obtain ⟨hB_lin, hB_span⟩ := (isLatticeBasis_iff B L).mp hB
  let eE : EuclideanSpace ℝ (Fin (n + 1)) ≃ₗ[ℝ] (Fin (n + 1) → ℝ) :=
    WithLp.linearEquiv 2 ℝ (Fin (n + 1) → ℝ)
  let V : Submodule ℝ (EuclideanSpace ℝ (Fin (n + 1))) :=
    Submodule.span ℝ (Set.range fun j : Fin n ↦ eE.symm (B.col j))
  have hb₀_lin : LinearIndependent ℝ (fun j : Fin n ↦ eE.symm (B.col j)) :=
    hB_lin.map' eE.symm.toLinearMap (LinearMap.ker_eq_bot.mpr eE.symm.injective)
  have hfinrank : Module.finrank ℝ V = n :=
    (finrank_span_eq_card hb₀_lin).trans (Fintype.card_fin n)
  let b : OrthonormalBasis (Fin n) ℝ V := (stdOrthonormalBasis ℝ V).reindex (finCongr hfinrank)
  let ψ : V ≃ₗ[ℝ] (Fin n → ℝ) :=
    b.repr.toLinearEquiv.trans (WithLp.linearEquiv 2 ℝ (Fin n → ℝ))
  let φ : (Fin n → ℝ) →ₗ[ℝ] (Fin (n + 1) → ℝ) :=
    eE.toLinearMap.comp (V.subtype.comp ψ.symm.toLinearMap)
  have hφ_inj : Function.Injective φ :=
    eE.injective.comp (Subtype.val_injective.comp ψ.symm.injective)
  have hφ_norm : ∀ y : Fin n → ℝ, lqNorm 2 (φ y) = lqNorm 2 y := fun y ↦ by
    rw [lqNorm_two_eq_euclidean, lqNorm_two_eq_euclidean]
    have h1 : WithLp.toLp (2 : ℝ≥0∞) (φ y) = (ψ.symm y : EuclideanSpace ℝ (Fin (n + 1))) := rfl
    have h2 : b.repr (ψ.symm y) = WithLp.toLp (2 : ℝ≥0∞) y := b.repr.apply_symm_apply _
    rw [h1, Submodule.norm_coe, ← b.repr.norm_map, h2]
  let L_full : Submodule ℤ (Fin n → ℝ) := L.comap (φ.restrictScalars ℤ)
  have hmem_iff : ∀ y : Fin n → ℝ, y ∈ L_full ↔ φ y ∈ L := fun _ ↦ Iff.rfl
  have hsurj : ∀ x ∈ L, ∃ y ∈ L_full, φ y = x := fun x hxL ↦ by
    have hx_span : x ∈ colSubmodule B := hB_span ▸ hxL
    obtain ⟨c, hc⟩ := (mem_colSubmodule_iff_sum B x).mp hx_span
    have heE_mem : eE.symm x ∈ V := by
      rw [← hc, map_sum]
      refine Submodule.sum_mem _ fun j _ ↦ ?_
      rw [map_smul]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
    refine ⟨ψ ⟨eE.symm x, heE_mem⟩, ?_, ?_⟩
    · change φ (ψ ⟨eE.symm x, heE_mem⟩) ∈ L
      have : φ (ψ ⟨eE.symm x, heE_mem⟩) = x := by
        dsimp [φ]; rw [ψ.symm_apply_apply]; exact eE.apply_symm_apply x
      rwa [this]
    · dsimp [φ]; rw [ψ.symm_apply_apply]; exact eE.apply_symm_apply x
  let liftMat : ∀ {k : ℕ}, Matrix (Fin n) (Fin k) ℝ → Matrix (Fin (n + 1)) (Fin k) ℝ :=
    fun M ↦ Matrix.of fun i r ↦ φ (M.col r) i
  have hlift_col : ∀ {k : ℕ} (M : Matrix (Fin n) (Fin k) ℝ) (r : Fin k),
      (liftMat M).col r = φ (M.col r) := fun _ _ ↦ rfl
  have hbasis_iff : ∀ {k : ℕ} (M : Matrix (Fin n) (Fin k) ℝ),
      IsLatticeBasis M L_full ↔ IsLatticeBasis (liftMat M) L := fun {k} M ↦ by
    rw [isLatticeBasis_iff, isLatticeBasis_iff]
    refine ⟨fun ⟨hlin, hspan⟩ ↦ ⟨?_, ?_⟩, fun ⟨hlin, hspan⟩ ↦ ⟨?_, ?_⟩⟩
    · have : (liftMat M).col = φ ∘ M.col := funext fun r ↦ hlift_col M r
      rw [this]; exact hlin.map' φ (LinearMap.ker_eq_bot.mpr hφ_inj)
    · refine le_antisymm ?_ ?_
      · rw [colSubmodule_def, Submodule.span_le, Set.range_subset_iff]
        intro r; rw [hlift_col]; change φ (M.col r) ∈ L; rw [← hmem_iff]
        exact hspan ▸ colSubmodule_def M ▸ Submodule.subset_span ⟨r, rfl⟩
      · intro x hxL
        obtain ⟨y, hyL, rfl⟩ := hsurj x hxL
        rw [← hspan, colSubmodule_def] at hyL
        obtain ⟨c, hc⟩ := (mem_colSubmodule_iff_sum M y).mp (colSubmodule_def M ▸ hyL)
        rw [← hc, map_sum]
        refine Submodule.sum_mem _ fun r _ ↦ ?_
        rw [map_smul, Int.cast_smul_eq_zsmul ℝ, ← hlift_col]
        exact Submodule.smul_mem _ (c r) (colSubmodule_def _ ▸ Submodule.subset_span ⟨r, rfl⟩)
    · have hcomp : φ ∘ M.col = (liftMat M).col := funext fun r ↦ (hlift_col M r).symm
      exact LinearIndependent.of_comp φ (hcomp ▸ hlin)
    · refine le_antisymm ?_ ?_
      · rw [colSubmodule_def, Submodule.span_le, Set.range_subset_iff]
        intro r; change φ (M.col r) ∈ L; rw [← hlift_col]
        exact hspan ▸ colSubmodule_def _ ▸ Submodule.subset_span ⟨r, rfl⟩
      · intro y hyL
        have hφy : φ y ∈ colSubmodule (liftMat M) := hspan ▸ hyL
        obtain ⟨c, hc⟩ := (mem_colSubmodule_iff_sum (liftMat M) (φ y)).mp hφy
        have heq : φ y = φ (∑ r : Fin k, (c r : ℝ) • M.col r) := by
          rw [map_sum]
          refine hc.symm.trans (Finset.sum_congr rfl fun r _ ↦ ?_)
          rw [map_smul, hlift_col]
        rw [hφ_inj heq]
        refine Submodule.sum_mem _ fun r _ ↦ ?_
        rw [Int.cast_smul_eq_zsmul ℝ]
        exact Submodule.smul_mem _ (c r) (colSubmodule_def M ▸ Submodule.subset_span ⟨r, rfl⟩)
  let B_full : Matrix (Fin n) (Fin n) ℝ :=
    Matrix.of fun i j ↦ ψ ⟨eE.symm (B.col j), Submodule.subset_span ⟨j, rfl⟩⟩ i
  have hB_full_lift : liftMat B_full = B := by
    ext i j
    have hcol_eq : B_full.col j = ψ ⟨eE.symm (B.col j), Submodule.subset_span ⟨j, rfl⟩⟩ := by
      ext r; rfl
    have hcol : φ (B_full.col j) = B.col j := by
      rw [hcol_eq]; dsimp [φ]; rw [ψ.symm_apply_apply]; exact eE.apply_symm_apply (B.col j)
    exact congrFun hcol i
  have hB_full : IsLatticeBasis B_full L_full := (hbasis_iff B_full).mpr (hB_full_lift ▸ hB)
  obtain ⟨hB_full_lin, hB_full_span⟩ := (isLatticeBasis_iff B_full L_full).mp hB_full
  let hL_full_disc : DiscreteTopology L_full :=
    hB_full_span ▸ discreteTopology_colSubmodule hB_full_lin
  have hL_full_zlattice : IsZLattice ℝ L_full := ⟨by
    rw [← hB_full_span]
    exact (isZLattice_colSubmodule hB_full_lin).span_top⟩
  let _ : DiscreteTopology L := hB_span ▸ discreteTopology_colSubmodule hB_lin
  have hsucc_eq : lqSuccessiveMin 2 L_full 0 = lqSuccessiveMin 2 L 0 := by
    by_cases hn0 : n = 0
    · subst hn0
      have hL0 : L = ⊥ := by
        rw [← hB_span, colSubmodule_def]
        exact Submodule.span_eq_bot.mpr fun x hx ↦ by rcases hx with ⟨j, _⟩; exact j.elim0
      have hLF0 : L_full = ⊥ :=
        (Submodule.eq_bot_iff _).mpr fun x _ ↦ by ext i; exact i.elim0
      have hset0 : ∀ (m : ℕ), {r : ℝ | 0 < r ∧
          0 + 1 ≤ Set.finrank ℝ (((⊥ : Submodule ℤ (Fin m → ℝ)) : Set (Fin m → ℝ)) ∩
            lqOpenBall 2 m r)} = ∅ := fun m ↦ by
        ext r
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and, Set.finrank]
        intro _
        have hbot : Submodule.span ℝ (((⊥ : Submodule ℤ (Fin m → ℝ)) : Set (Fin m → ℝ)) ∩
            lqOpenBall 2 m r) = ⊥ :=
          Submodule.span_eq_bot.mpr fun x hx ↦ hx.1
        rw [hbot, finrank_bot]; omega
      rw [hL0, hLF0, lqSuccessiveMin_def, lqSuccessiveMin_def, hset0 0, hset0 1]
    · have hpos : 0 < n := Nat.pos_of_ne_zero hn0
      have hne_botL : L ≠ ⊥ := fun hbotL ↦ by
        have hmemL : B.col ⟨0, hpos⟩ ∈ L :=
          hB_span ▸ colSubmodule_def B ▸ Submodule.subset_span ⟨⟨0, hpos⟩, rfl⟩
        rw [hbotL, Submodule.mem_bot] at hmemL
        exact hB_lin.ne_zero ⟨0, hpos⟩ hmemL
      have hne_bot : L_full ≠ ⊥ := fun hbot ↦ by
        obtain ⟨x, hxL, hx0, _⟩ :=
          exists_mem_lqNorm_eq_lqSuccessiveMin_zero (by decide : 1 ≤ 2) hne_botL
        obtain ⟨y, hyL, rfl⟩ := hsurj x hxL
        have hy0 : y ≠ 0 := fun h ↦ hx0 (by simp [h])
        rw [hbot, Submodule.mem_bot] at hyL
        exact hy0 hyL
      refine le_antisymm ?_ ?_
      · obtain ⟨x, hxL, hx0, hx_eq⟩ :=
          exists_mem_lqNorm_eq_lqSuccessiveMin_zero (by decide : 1 ≤ 2) hne_botL
        obtain ⟨y, hyL, rfl⟩ := hsurj x hxL
        have hy0 : y ≠ 0 := fun h ↦ hx0 (by simp [h])
        calc lqSuccessiveMin 2 L_full 0 ≤ lqNorm 2 y :=
              lqSuccessiveMin_zero_le_lqNorm (by decide : 1 ≤ 2) hyL hy0
          _ = lqNorm 2 (φ y) := (hφ_norm y).symm
          _ = lqSuccessiveMin 2 L 0 := hx_eq
      · obtain ⟨y, hyL, hy0, hy_eq⟩ :=
          exists_mem_lqNorm_eq_lqSuccessiveMin_zero (by decide : 1 ≤ 2) hne_bot
        calc lqSuccessiveMin 2 L 0 ≤ lqNorm 2 (φ y) :=
              lqSuccessiveMin_zero_le_lqNorm (by decide : 1 ≤ 2) (hmem_iff y |>.mp hyL)
                (fun h ↦ hy0 (hφ_inj (h.trans (map_zero φ).symm)))
          _ = lqNorm 2 y := hφ_norm y
          _ = lqSuccessiveMin 2 L_full 0 := hy_eq
  refine ⟨L_full, φ, hL_full_disc, hL_full_zlattice, hφ_inj, hφ_norm, hmem_iff, hsurj,
    hsucc_eq, ?_, ?_⟩
  · intro k M hM
    obtain ⟨hM_basis, hM_min⟩ := (isShortestBasis_iff 2 M L_full).mp hM
    refine (isShortestBasis_iff 2 _ L).mpr ⟨(hbasis_iff M).mp hM_basis, fun {k'} M' hM' ↦ ?_⟩
    obtain ⟨hM'_lin, hM'_span⟩ := (isLatticeBasis_iff M' L).mp hM'
    let N' : Matrix (Fin n) (Fin k') ℝ := Matrix.of fun i r ↦
      ψ ⟨eE.symm (M'.col r), by
        have hcolL : M'.col r ∈ L :=
          hM'_span ▸ colSubmodule_def M' ▸ Submodule.subset_span ⟨r, rfl⟩
        obtain ⟨y, _, hy⟩ := hsurj (M'.col r) hcolL
        rw [← hy]; dsimp [φ]; rw [eE.symm_apply_apply]; exact (ψ.symm y).2⟩ i
    have hN'_lift : liftMat N' = M' := by
      ext i r
      have hcol_eq : N'.col r = ψ ⟨eE.symm (M'.col r), by
          have hcolL : M'.col r ∈ L :=
            hM'_span ▸ colSubmodule_def M' ▸ Submodule.subset_span ⟨r, rfl⟩
          obtain ⟨y, _, hy⟩ := hsurj (M'.col r) hcolL
          rw [← hy]; dsimp [φ]; rw [eE.symm_apply_apply]; exact (ψ.symm y).2⟩ := by
        ext j; rfl
      have hcol : φ (N'.col r) = M'.col r := by
        rw [hcol_eq]; dsimp [φ]; rw [ψ.symm_apply_apply]; exact eE.apply_symm_apply _
      exact congrFun hcol i
    have hN' : IsLatticeBasis N' L_full := (hbasis_iff N').mpr (hN'_lift ▸ hM')
    have hmax1 : maxColLqNorm 2 (liftMat M) = maxColLqNorm 2 M := by
      simp only [maxColLqNorm_def, hlift_col, hφ_norm]
    have hmax2 : maxColLqNorm 2 M' = maxColLqNorm 2 N' := by
      rw [← hN'_lift]; simp only [maxColLqNorm_def, hlift_col, hφ_norm]
    change maxColLqNorm 2 (liftMat M) ≤ maxColLqNorm 2 M'
    rw [hmax1, hmax2]; exact hM_min N' hN'
  · intro q' k M hM
    obtain ⟨hM_basis, hM_min⟩ := (isMinLqBasis_iff 2 q' M L_full).mp hM
    refine (isMinLqBasis_iff 2 q' _ L).mpr ⟨(hbasis_iff M).mp hM_basis, fun {k'} M' hM' ↦ ?_⟩
    obtain ⟨hM'_lin, hM'_span⟩ := (isLatticeBasis_iff M' L).mp hM'
    let N' : Matrix (Fin n) (Fin k') ℝ := Matrix.of fun i r ↦
      ψ ⟨eE.symm (M'.col r), by
        have hcolL : M'.col r ∈ L :=
          hM'_span ▸ colSubmodule_def M' ▸ Submodule.subset_span ⟨r, rfl⟩
        obtain ⟨y, _, hy⟩ := hsurj (M'.col r) hcolL
        rw [← hy]; dsimp [φ]; rw [eE.symm_apply_apply]; exact (ψ.symm y).2⟩ i
    have hN'_lift : liftMat N' = M' := by
      ext i r
      have hcol_eq : N'.col r = ψ ⟨eE.symm (M'.col r), by
          have hcolL : M'.col r ∈ L :=
            hM'_span ▸ colSubmodule_def M' ▸ Submodule.subset_span ⟨r, rfl⟩
          obtain ⟨y, _, hy⟩ := hsurj (M'.col r) hcolL
          rw [← hy]; dsimp [φ]; rw [eE.symm_apply_apply]; exact (ψ.symm y).2⟩ := by
        ext j; rfl
      have hcol : φ (N'.col r) = M'.col r := by
        rw [hcol_eq]; dsimp [φ]; rw [ψ.symm_apply_apply]; exact eE.apply_symm_apply _
      exact congrFun hcol i
    have hN' : IsLatticeBasis N' L_full := (hbasis_iff N').mpr (hN'_lift ▸ hM')
    have hlen1 : lqBasisLength 2 q' (liftMat M) = lqBasisLength 2 q' M := by
      simp only [lqBasisLength_def, hlift_col, hφ_norm]
    have hlen2 : lqBasisLength 2 q' M' = lqBasisLength 2 q' N' := by
      rw [← hN'_lift]; simp only [lqBasisLength_def, hlift_col, hφ_norm]
    change lqBasisLength 2 q' (liftMat M) ≤ lqBasisLength 2 q' M'
    rw [hlen1, hlen2]; exact hM_min N' hN'

end Papers.arxiv_2305_19777
