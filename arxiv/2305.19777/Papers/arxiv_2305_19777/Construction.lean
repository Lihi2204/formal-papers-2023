module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Yael Eisenberg, Itamar Rot, and Muli Safra, "On the Shortest Lattice Vector vs. the Shortest
Basis", arXiv:2305.19777 (v2), https://arxiv.org/abs/2305.19777v2. Original paper copyright (c) 2023
Yael Eisenberg, Itamar Rot, and Muli Safra, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2305_19777.NonStandard

import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Failed Attempt and Stage I Amended Grid (`Construction 4.3` & `Lemma 4.4`)

This module formalizes Sections 4.1–4.2 (`main.tex:488–572`) and Figure 1 (`draw.tex:1–293`) of
Yael Eisenberg, Itamar Rot, and Muli Safra, *On the Shortest Lattice Vector vs. the Shortest
Basis*, `arXiv:2305.19777v2`:
- the Section 4.1 failed attempt with `(2, ..., 2, 1)` (`failedAttemptVec`,
  `lqNorm_two_failedAttemptShortVec_lt`);
- Stage I (`Construction 4.3` `\label{construction: n shorts}` and `Lemma 4.4`), adding `u = (1, σ)`
  of $\ell^q$ norm `p` to `pℤⁿ` to obtain `amendedGridLattice` whose only vectors of norm `≤ p`
  are `± p e_i` and `± u`, together with existence of a discreteness radius `R > p`
  (`exists_radius_amendedGridLattice`).

## Main declarations

- **Section 4.1 failed attempt**: `failedAttemptVec`, `failedAttemptShortVec`,
  `failedAttemptShortVec_mem`, `lqNorm_two_failedAttemptVec`,
  `lqNorm_two_failedAttemptShortVec_lt`.
- **Stage I (amended grid)**: `stageOneVec`, `amendedGridLattice`, `lqNorm_stageOneVec`,
  `discreteTopology_amendedGridLattice`, `amendedGridLattice_short_vectors`,
  `exists_radius_amendedGridLattice`.

## Source correspondence

Corresponds to Sections 4.1–4.2 and Figure 1 of `main.tex` and
`draw.tex` (`arXiv:2305.19777v2`):
- `main.tex:514–518` (failed `(2, ..., 2, 1)` attempt): `failedAttemptVec`,
  `failedAttemptShortVec_mem`, `lqNorm_two_failedAttemptShortVec_lt`.
- `main.tex:548–572` (`\label{construction: n shorts}` and Lemma 4.4): `stageOneVec`,
  `amendedGridLattice`, `amendedGridLattice_short_vectors`, `exists_radius_amendedGridLattice`.
- `draw.tex:1–293`: Stage I amended grid construction preceding
  Stage II in `ShakenLattice.lean`.

## Formalization Notes

Minor parameter and proof clarifications in Section 4 of `arXiv:2305.19777v2`:
- On `main.tex:583`, the upper bound on `ε` writes `p^q (R^q - p^q) / ((n - 1)(p - 1) + 1)^q`
  (the bound on `ε^q` used on `main.tex:620`), i.e.,
  `0 < ε < p * (R^q - p^q)^(1 / q) / ((n - 1)(p - 1) + 1)`.
- On `main.tex:622`, `2 * p < 2 * ∑_{i=1}^{n-1} σ_i + 1` requires `2 * p < 2 * ∑ σ_i + 1`
  (automatic for `σ ∈ {2, 3}^{n-1}` with `p < n - 1` via `Remark A.3`, and also satisfied by the
  `p = 19, n = 18` vector `sigma19` where `2 * ∑ σ_i + 1 = 145 > 38 = 2 * 19`).
- On `main.tex:660–667`, Corollary 4.8 compares `‖M'‖_q^{q'}` against `‖M‖_q^{q'}` for sufficiently
  small `ε > 0` and excludes `± v₁` (written `v_n` on `main.tex:667`).
-/

public section

open Finset Module Submodule
open scoped ENNReal Matrix NNReal Pointwise Topology

namespace Papers.arxiv_2305_19777

/-! ## Section 4.1 Failed Attempt: `(2, ..., 2, 1)` -/

/-- The candidate vector `(2, ..., 2, 1) ∈ ℝⁿ` considered in Section 4.1 (`main.tex:514`). -/
noncomputable def failedAttemptVec (n : ℕ) : Fin n → ℝ :=
  fun i ↦ if i.val + 1 = n then 1 else 2

theorem failedAttemptVec_def (n : ℕ) :
    failedAttemptVec n = fun i ↦ if i.val + 1 = n then 1 else 2 := by rfl

theorem failedAttemptVec_apply {n : ℕ} (i : Fin n) :
    failedAttemptVec n i = if i.val + 1 = n then 1 else 2 := by rfl

/-- The combination `((p + 1) / 2) • u - p • (e₁ + ... + eₙ) = (1, ..., 1, (-p + 1) / 2)`. -/
noncomputable def failedAttemptShortVec (n : ℕ) (p : ℝ) : Fin n → ℝ :=
  fun i ↦ if i.val + 1 = n then (-p + 1) / 2 else 1

theorem failedAttemptShortVec_def (n : ℕ) (p : ℝ) :
    failedAttemptShortVec n p = fun i ↦ if i.val + 1 = n then (-p + 1) / 2 else 1 := by rfl

theorem failedAttemptShortVec_apply {n : ℕ} (p : ℝ) (i : Fin n) :
    failedAttemptShortVec n p i = if i.val + 1 = n then (-p + 1) / 2 else 1 := by rfl

/-- When `m : ℕ` is odd and `1 ≤ n`, `failedAttemptShortVec n m` belongs to the `ℤ`-span of `mℤⁿ`
and `failedAttemptVec n`. -/
theorem failedAttemptShortVec_mem {n m : ℕ} (_hn : 1 ≤ n) (hm : Odd m) :
    failedAttemptShortVec n m ∈
      Submodule.span ℤ (Set.range (fun i : Fin n ↦ Pi.single i (m : ℝ)) ∪
        {failedAttemptVec n}) := by
  obtain ⟨t, rfl⟩ := hm
  let S := Set.range (fun i : Fin n ↦ Pi.single i ((2 * t + 1 : ℕ) : ℝ)) ∪ {failedAttemptVec n}
  have hu : failedAttemptVec n ∈ Submodule.span ℤ S := Submodule.subset_span (.inr rfl)
  have he : ∀ i : Fin n, Pi.single i ((2 * t + 1 : ℕ) : ℝ) ∈ Submodule.span ℤ S := fun i ↦
    Submodule.subset_span (.inl ⟨i, rfl⟩)
  have hcomb : (((t + 1 : ℤ)) • failedAttemptVec n -
      ∑ i : Fin n, (1 : ℤ) • Pi.single i ((2 * t + 1 : ℕ) : ℝ)) ∈ Submodule.span ℤ S :=
    Submodule.sub_mem _ (Submodule.smul_mem _ _ hu)
      (Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (he i))
  have heq : (((t + 1 : ℤ)) • failedAttemptVec n -
      ∑ i : Fin n, (1 : ℤ) • Pi.single i ((2 * t + 1 : ℕ) : ℝ)) =
      failedAttemptShortVec n (2 * t + 1 : ℕ) := by
    ext i
    simp only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, one_zsmul]
    rw [Finset.sum_eq_single i (fun _ _ h ↦ by simp [Pi.single_eq_of_ne (Ne.symm h)])
      (fun h ↦ absurd (Finset.mem_univ i) h)]
    simp only [zsmul_eq_mul, Pi.single_eq_same, failedAttemptVec_apply,
      failedAttemptShortVec_apply]
    push_cast
    split_ifs <;> ring
  exact heq ▸ hcomb

/-- For `1 ≤ n`, `failedAttemptVec n` has Euclidean norm `Real.sqrt (4 * n - 3)`. -/
theorem lqNorm_two_failedAttemptVec {n : ℕ} (hn : 1 ≤ n) :
    lqNorm 2 (failedAttemptVec n) = Real.sqrt (4 * (n : ℝ) - 3) := by
  have hq2 : 1 ≤ 2 := by decide
  rw [lqNorm_eq_sum_rpow hq2]
  let last : Fin n := ⟨n - 1, by omega⟩
  have hlast : ∀ i : Fin n, i.val + 1 = n ↔ i = last := fun i ↦
    ⟨fun h ↦ Fin.ext (by dsimp [last]; omega), fun h ↦ by subst h; dsimp [last]; omega⟩
  have hsum : ∑ i : Fin n, |failedAttemptVec n i| ^ 2 = 4 * (n : ℝ) - 3 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ last)]
    have h1 : |failedAttemptVec n last| ^ 2 = 1 := by
      simp [failedAttemptVec, hlast]
    have h2 : ∑ i ∈ Finset.univ.erase last, |failedAttemptVec n i| ^ 2 = ((n - 1 : ℕ) : ℝ) * 4 := by
      have hterm : ∀ i ∈ Finset.univ.erase last, |failedAttemptVec n i| ^ 2 = 4 := fun i hi ↦ by
        have hne : i ≠ last := Finset.ne_of_mem_erase hi
        simp [failedAttemptVec, hlast, hne]; norm_num
      rw [Finset.sum_congr rfl hterm, Finset.sum_const,
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
    rw [h1, h2, Nat.cast_sub hn, Nat.cast_one]; ring
  rw [hsum, Nat.cast_ofNat, Real.sqrt_eq_rpow]

/-- For `3 ≤ n` and `p = Real.sqrt (4 * n - 3)`, `failedAttemptShortVec n p` has Euclidean norm
strictly less than `p`. -/
theorem lqNorm_two_failedAttemptShortVec_lt {n : ℕ} (hn : 3 ≤ n) :
    let p : ℝ := Real.sqrt (4 * (n : ℝ) - 3)
    lqNorm 2 (failedAttemptShortVec n p) < p := by
  intro p
  have hq2 : 1 ≤ 2 := by decide
  have hnR : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hp_sq : p ^ 2 = 4 * (n : ℝ) - 3 := Real.sq_sqrt (by linarith)
  have hp_pos : 0 < p := Real.sqrt_pos.mpr (by linarith)
  refine lt_of_pow_lt_pow_left₀ 2 hp_pos.le ?_
  rw [lqNorm_pow_eq_sum hq2]
  let last : Fin n := ⟨n - 1, by omega⟩
  have hlast : ∀ i : Fin n, i.val + 1 = n ↔ i = last := fun i ↦
    ⟨fun h ↦ Fin.ext (by dsimp [last]; omega), fun h ↦ by subst h; dsimp [last]; omega⟩
  have hsum : ∑ i : Fin n, |failedAttemptShortVec n p i| ^ 2 =
      ((n - 1 : ℕ) : ℝ) + ((-p + 1) / 2) ^ 2 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ last)]
    have h1 : |failedAttemptShortVec n p last| ^ 2 = ((-p + 1) / 2) ^ 2 := by
      simp [failedAttemptShortVec, hlast, sq_abs]
    have h2 : ∑ i ∈ Finset.univ.erase last, |failedAttemptShortVec n p i| ^ 2 =
        ((n - 1 : ℕ) : ℝ) := by
      have hterm : ∀ i ∈ Finset.univ.erase last, |failedAttemptShortVec n p i| ^ 2 = 1 :=
        fun i hi ↦ by
          have hne : i ≠ last := Finset.ne_of_mem_erase hi
          simp [failedAttemptShortVec, hlast, hne]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const,
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one]
    rw [h1, h2]; ring
  rw [hsum, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  nlinarith

/-! ## Stage I: Amending the Grid (`Construction 4.3` and `Lemma 4.4`) -/

/-- The Stage I vector `u = (1, σ) ∈ ℝⁿ` (`1 ≤ n`). -/
noncomputable def stageOneVec (n : ℕ) (σ : Fin (n - 1) → ℤ) : Fin n → ℝ :=
  fun i ↦ if h : i.val = 0 then 1 else (σ ⟨i.val - 1, by omega⟩ : ℝ)

theorem stageOneVec_def (n : ℕ) (σ : Fin (n - 1) → ℤ) :
    stageOneVec n σ = fun i ↦ if h : i.val = 0 then 1 else (σ ⟨i.val - 1, by omega⟩ : ℝ) := by
  rfl

theorem stageOneVec_apply {n : ℕ} (σ : Fin (n - 1) → ℤ) (i : Fin n) :
    stageOneVec n σ i =
      if h : i.val = 0 then 1 else (σ ⟨i.val - 1, by omega⟩ : ℝ) := by rfl

@[simp]
theorem stageOneVec_zero {n : ℕ} (hn : 1 ≤ n) (σ : Fin (n - 1) → ℤ) :
    stageOneVec n σ ⟨0, hn⟩ = 1 := by simp [stageOneVec]

theorem stageOneVec_succ {n : ℕ} (σ : Fin (n - 1) → ℤ) (i : Fin (n - 1)) :
    stageOneVec n σ ⟨i.val + 1, by omega⟩ = (σ i : ℝ) := by
  simp [stageOneVec]

@[simp]
theorem stageOneVec_of_ne_zero {n : ℕ} (σ : Fin (n - 1) → ℤ) {i : Fin n} (hi : i.val ≠ 0) :
    stageOneVec n σ i = (σ ⟨i.val - 1, by omega⟩ : ℝ) := by
  simp [stageOneVec, hi]

/-- Stage I lattice `L₊ = L[p e₁, ..., p eₙ, u] ≤ ℝⁿ` (`Construction 4.3`). -/
noncomputable def amendedGridLattice (p n : ℕ) (σ : Fin (n - 1) → ℤ) : Submodule ℤ (Fin n → ℝ) :=
  Submodule.span ℤ (Set.range (fun i : Fin n ↦ Pi.single i (p : ℝ)) ∪ {stageOneVec n σ})

theorem amendedGridLattice_def (p n : ℕ) (σ : Fin (n - 1) → ℤ) :
    amendedGridLattice p n σ =
      Submodule.span ℤ (Set.range (fun i : Fin n ↦ Pi.single i (p : ℝ)) ∪
        {stageOneVec n σ}) := by rfl

/-- Membership in `amendedGridLattice p n σ` as `k • u + p • z` for `k : ℤ` and `z : Fin n → ℤ`. -/
theorem mem_amendedGridLattice_iff {p n : ℕ} (σ : Fin (n - 1) → ℤ) (x : Fin n → ℝ) :
    x ∈ amendedGridLattice p n σ ↔
      ∃ (k : ℤ) (z : Fin n → ℤ),
        x = (k : ℝ) • stageOneVec n σ + fun i ↦ (z i : ℝ) * (p : ℝ) := by
  rw [amendedGridLattice, Submodule.span_union, Submodule.mem_sup]
  constructor
  · rintro ⟨w, hw, y, hy, rfl⟩
    rw [Submodule.mem_span_range_iff_exists_fun] at hw
    rw [Submodule.mem_span_singleton] at hy
    obtain ⟨z, rfl⟩ := hw
    obtain ⟨k, rfl⟩ := hy
    refine ⟨k, z, ?_⟩
    ext i
    simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply]
    simp only [zsmul_eq_mul, smul_eq_mul, Pi.single_apply, mul_ite, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    ring
  · rintro ⟨k, z, rfl⟩
    refine ⟨∑ i : Fin n, (z i : ℤ) • Pi.single i (p : ℝ),
      Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩),
      (k : ℤ) • stageOneVec n σ,
      Submodule.smul_mem _ _ (Submodule.subset_span rfl), ?_⟩
    ext i
    simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply]
    simp only [zsmul_eq_mul, smul_eq_mul, Pi.single_apply, mul_ite, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    ring

/-- The standard scaled basis vectors `p • eᵢ` belong to `amendedGridLattice p n σ`. -/
theorem single_mem_amendedGridLattice (p n : ℕ) (σ : Fin (n - 1) → ℤ) (i : Fin n) :
    Pi.single i (p : ℝ) ∈ amendedGridLattice p n σ :=
  Submodule.subset_span (.inl ⟨i, rfl⟩)

/-- The vector `stageOneVec n σ` belongs to `amendedGridLattice p n σ`. -/
theorem stageOneVec_mem_amendedGridLattice (p n : ℕ) (σ : Fin (n - 1) → ℤ) :
    stageOneVec n σ ∈ amendedGridLattice p n σ :=
  Submodule.subset_span (.inr rfl)

/-- Every vector in `amendedGridLattice p n σ` has integer coordinates. -/
theorem amendedGridLattice_le_intSpan (p n : ℕ) (σ : Fin (n - 1) → ℤ) :
    amendedGridLattice p n σ ≤ colSubmodule (1 : Matrix (Fin n) (Fin n) ℝ) := by
  intro x hx
  obtain ⟨k, z, rfl⟩ := (mem_amendedGridLattice_iff σ x).mp hx
  refine (mem_colSubmodule_iff _ _).mpr ⟨fun i ↦ k * (if h : i.val = 0 then 1 else
    σ ⟨i.val - 1, by omega⟩) + z i * p, ?_⟩
  ext i
  simp only [Matrix.mulVec, dotProduct, Matrix.one_apply, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    stageOneVec]
  split_ifs <;> push_cast <;> ring

/-- `amendedGridLattice p n σ` is discrete in `ℝⁿ`. -/
theorem discreteTopology_amendedGridLattice (p n : ℕ) (σ : Fin (n - 1) → ℤ) :
    DiscreteTopology (amendedGridLattice p n σ) := by
  have hle := amendedGridLattice_le_intSpan p n σ
  let _ : DiscreteTopology (colSubmodule (1 : Matrix (Fin n) (Fin n) ℝ)) :=
    discreteTopology_colSubmodule
      (Matrix.mulVec_injective_iff.mp fun v w h ↦ by simpa using h)
  exact DiscreteTopology.of_continuous_injective
    (continuous_inclusion hle) (Set.inclusion_injective hle)

/-- For `1 ≤ q`, `3 ≤ p`, `1 ≤ n`, and `σ` with `|σ i| ≤ (p - 1) / 2` and
`lqNormMod q p σ = (p ^ q - 1) ^ (1 / q)`, we have `lqNorm q (stageOneVec n σ) = p`. -/
theorem lqNorm_stageOneVec {q p n : ℕ} (hq : 1 ≤ q) (hp : 3 ≤ p) (hn : 1 ≤ n)
    {σ : Fin (n - 1) → ℤ}
    (hσ_box : ∀ i, |(σ i : ℝ)| ≤ ((p : ℝ) - 1) / 2)
    (hσ_norm : lqNormMod q p (fun i ↦ (σ i : ℝ)) = ((p : ℝ) ^ q - 1) ^ (1 / (q : ℝ))) :
    lqNorm q (stageOneVec n σ) = p := by
  have hp_pos : (0 : ℝ) < p := by positivity
  have hp1R : (1 : ℝ) ≤ p := by exact_mod_cast (by omega : 1 ≤ p)
  have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hσ_eq : lqNorm q (fun i ↦ (σ i : ℝ)) = lqNormMod q p (fun i ↦ (σ i : ℝ)) := by
    refine ((lqNormMod_eq_lqNorm_iff hq hp_pos _).mpr fun i ↦ ?_).symm
    rw [Set.mem_Icc, neg_div, ← abs_le]
    exact (hσ_box i).trans (by linarith)
  have hσ_pow : ∑ i : Fin (n - 1), |(σ i : ℝ)| ^ q = (p : ℝ) ^ q - 1 := by
    rw [← lqNorm_pow_eq_sum hq, hσ_eq, hσ_norm, ← Real.rpow_natCast,
      ← Real.rpow_mul (by have : (1 : ℝ) ≤ (p : ℝ) ^ q := one_le_pow₀ hp1R; linarith),
      one_div_mul_cancel hq0, Real.rpow_one]
  have hsum : ∑ i : Fin n, |stageOneVec n σ i| ^ q = (p : ℝ) ^ q := by
    let zeroIdx : Fin n := ⟨0, hn⟩
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ zeroIdx)]
    have h0 : |stageOneVec n σ zeroIdx| ^ q = 1 := by simp [zeroIdx]
    have herase : ∑ j ∈ Finset.univ.erase zeroIdx, |stageOneVec n σ j| ^ q =
        ∑ i : Fin (n - 1), |(σ i : ℝ)| ^ q := by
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
        fun i _ ↦ by rw [stageOneVec_succ]).symm
    rw [h0, herase, hσ_pow]; ring
  calc lqNorm q (stageOneVec n σ)
      = (∑ i : Fin n, |stageOneVec n σ i| ^ q) ^ (1 / (q : ℝ)) := lqNorm_eq_sum_rpow hq _
    _ = ((p : ℝ) ^ q) ^ (1 / (q : ℝ)) := by rw [hsum]
    _ = p := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hp_pos.le, mul_one_div_cancel hq0, Real.rpow_one]

/-- Lemma 4.4 (`main.tex:555–572`): the only nonzero vectors in `amendedGridLattice p n σ` of
$\ell^q$ norm at most `p` are `± p • e₁, ..., ± p • eₙ` and `± u`. -/
theorem amendedGridLattice_short_vectors {q p n : ℕ} (hq : 1 ≤ q) (hp : Nat.Prime p) (hp3 : 3 ≤ p)
    (hn : 1 ≤ n) {σ : Fin (n - 1) → ℤ}
    (hσ_box : ∀ i, |(σ i : ℝ)| ≤ ((p : ℝ) - 1) / 2)
    (hσ_norm : lqNormMod q p (fun i ↦ (σ i : ℝ)) = ((p : ℝ) ^ q - 1) ^ (1 / (q : ℝ)))
    (hσ_min : ∀ k : ℤ, ¬ ((p : ℤ) ∣ k) → ¬ ((p : ℤ) ∣ k - 1) → ¬ ((p : ℤ) ∣ k + 1) →
      lqNormMod q p (fun i ↦ (σ i : ℝ)) <
        lqNormMod q p (fun i ↦ ((k * σ i : ℤ) : ℝ)))
    {x : Fin n → ℝ} (hxL : x ∈ amendedGridLattice p n σ) (hx0 : x ≠ 0) (hx_le : lqNorm q x ≤ p) :
    (∃ i : Fin n, x = Pi.single i (p : ℝ) ∨ x = -Pi.single i (p : ℝ)) ∨
      x = stageOneVec n σ ∨ x = -stageOneVec n σ := by
  have hp_pos : (0 : ℝ) < p := by positivity
  have hp1R : (1 : ℝ) ≤ p := by exact_mod_cast (by omega : 1 ≤ p)
  have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  obtain ⟨k, z, rfl⟩ := (mem_amendedGridLattice_iff σ x).mp hxL
  by_cases hdvd : (p : ℤ) ∣ k
  · obtain ⟨t, rfl⟩ := hdvd
    let w : Fin n → ℤ := fun i ↦ t * (if h : i.val = 0 then 1 else σ ⟨i.val - 1, by omega⟩) + z i
    have hxw : (((p : ℤ) * t : ℤ) : ℝ) • stageOneVec n σ + (fun i ↦ (z i : ℝ) * (p : ℝ)) =
        fun i ↦ (w i : ℝ) * (p : ℝ) := by
      ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, stageOneVec, w]
      split_ifs <;> push_cast <;> ring
    rw [hxw] at hx0 hx_le ⊢
    obtain ⟨i, hi0⟩ := Function.ne_iff.mp hx0
    have hwi0 : w i ≠ 0 := fun h ↦ hi0 (by simp [h])
    have hw_abs1 : (1 : ℝ) ≤ |(w i : ℝ)| := by exact_mod_cast Int.one_le_abs hwi0
    have hsum_le : ∑ j : Fin n, |(w j : ℝ) * (p : ℝ)| ^ q ≤ (p : ℝ) ^ q :=
      (lqNorm_pow_eq_sum hq _).symm.trans_le (pow_le_pow_left₀ (lqNorm_nonneg q _) hx_le q)
    have hterm_ge : (p : ℝ) ^ q ≤ |(w i : ℝ) * (p : ℝ)| ^ q := by
      have : (p : ℝ) ≤ |(w i : ℝ) * (p : ℝ)| := by
        rw [abs_mul, abs_of_pos hp_pos]; nlinarith
      exact pow_le_pow_left₀ hp_pos.le this q
    have hsplit := Finset.add_sum_erase Finset.univ
      (fun j : Fin n ↦ |(w j : ℝ) * (p : ℝ)| ^ q) (Finset.mem_univ i)
    have herase_nonneg : 0 ≤ ∑ j ∈ Finset.univ.erase i, |(w j : ℝ) * (p : ℝ)| ^ q :=
      Finset.sum_nonneg fun _ _ ↦ pow_nonneg (abs_nonneg _) q
    have herase_zero : ∑ j ∈ Finset.univ.erase i, |(w j : ℝ) * (p : ℝ)| ^ q = 0 :=
      le_antisymm (by linarith) herase_nonneg
    have hwi_pow : |(w i : ℝ) * (p : ℝ)| ^ q = (p : ℝ) ^ q := le_antisymm (by linarith) hterm_ge
    have hwi_abs : |(w i : ℝ)| = 1 := by
      have h1 : |(w i : ℝ) * (p : ℝ)| = (p : ℝ) :=
        (pow_left_inj₀ (abs_nonneg _) hp_pos.le (by omega : q ≠ 0)).mp hwi_pow
      rw [abs_mul, abs_of_pos hp_pos] at h1
      exact mul_right_cancel₀ hp_pos.ne' (by linarith)
    have hother : ∀ j : Fin n, j ≠ i → w j = 0 := fun j hji ↦ by
      have hj0 := (Finset.sum_eq_zero_iff_of_nonneg
        fun r _ ↦ pow_nonneg (abs_nonneg _) q).mp herase_zero j
        (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩)
      by_contra hwj
      have hne : |(w j : ℝ) * (p : ℝ)| ≠ 0 :=
        abs_ne_zero.mpr (mul_ne_zero (Int.cast_ne_zero.mpr hwj) hp_pos.ne')
      exact pow_ne_zero q hne hj0
    rcases eq_or_eq_neg_of_abs_eq hwi_abs with hpos | hneg
    · refine .inl ⟨i, .inl (funext fun j ↦ ?_)⟩
      by_cases hji : j = i
      · subst hji; simp [hpos]
      · simp [Pi.single_eq_of_ne hji, hother j hji]
    · refine .inl ⟨i, .inr (funext fun j ↦ ?_)⟩
      by_cases hji : j = i
      · subst hji; simp [hneg]
      · simp [Pi.single_eq_of_ne hji, hother j hji]
  · right
    have hmod_le : lqNormMod q p ((k : ℝ) • stageOneVec n σ) ≤ p := by
      have hinv : lqNormMod q p ((k : ℝ) • stageOneVec n σ + fun i ↦ (z i : ℝ) * (p : ℝ)) =
          lqNormMod q p ((k : ℝ) • stageOneVec n σ) := lqNormMod_add_int_mul q p _ z
      exact hinv ▸ (lqNormMod_le_lqNorm hq p _).trans hx_le
    have h_eq_pm1 : (p : ℤ) ∣ k - 1 ∨ (p : ℤ) ∣ k + 1 := by
      by_contra hneither; push Not at hneither
      have hstrict := hσ_min k hdvd hneither.1 hneither.2
      have hpow_gt : (p : ℝ) ^ q < lqNormMod q p ((k : ℝ) • stageOneVec n σ) ^ q := by
        rw [lqNormMod_pow_eq_sum hq]
        let zeroIdx : Fin n := ⟨0, hn⟩
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ zeroIdx)]
        have h0_ge : 1 ≤ absMod p (((k : ℝ) • stageOneVec n σ) zeroIdx) ^ q := by
          have h1 : (1 : ℝ) ≤ absMod p (k : ℝ) := one_le_absMod_intCast_of_not_dvd hp.pos hdvd
          simpa [zeroIdx] using pow_le_pow_left₀ zero_le_one h1 q
        have herase : ∑ j ∈ Finset.univ.erase zeroIdx,
            absMod p (((k : ℝ) • stageOneVec n σ) j) ^ q =
            ∑ i : Fin (n - 1), absMod p (((k * σ i : ℤ) : ℝ)) ^ q := by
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
              simp only [Pi.smul_apply, smul_eq_mul, stageOneVec_succ, Int.cast_mul]).symm
        rw [herase, ← lqNormMod_pow_eq_sum hq]
        have hlt_pow : lqNormMod q p (fun i ↦ (σ i : ℝ)) ^ q <
            lqNormMod q p (fun i ↦ ((k * σ i : ℤ) : ℝ)) ^ q :=
          pow_lt_pow_left₀ hstrict (lqNormMod_nonneg _ _ _) (by omega)
        have hσ_pow : lqNormMod q p (fun i ↦ (σ i : ℝ)) ^ q = (p : ℝ) ^ q - 1 := by
          rw [hσ_norm, ← Real.rpow_natCast,
            ← Real.rpow_mul (by have : (1 : ℝ) ≤ (p : ℝ) ^ q := one_le_pow₀ hp1R; linarith),
            one_div_mul_cancel hq0, Real.rpow_one]
        linarith
      have hpow_le : lqNormMod q p ((k : ℝ) • stageOneVec n σ) ^ q ≤ (p : ℝ) ^ q :=
        pow_le_pow_left₀ (lqNormMod_nonneg _ _ _) hmod_le q
      linarith
    rcases h_eq_pm1 with ⟨t, ht⟩ | ⟨t, ht⟩
    · have hk_eq : k = 1 + t * (p : ℤ) := by linarith
      let w : Fin n → ℤ := fun i ↦ t * (if h : i.val = 0 then 1 else σ ⟨i.val - 1, by omega⟩) + z i
      have hxw : (k : ℝ) • stageOneVec n σ + (fun i ↦ (z i : ℝ) * (p : ℝ)) =
          stageOneVec n σ + fun i ↦ (w i : ℝ) * (p : ℝ) := by
        ext i; simp only [hk_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul, stageOneVec, w]
        split_ifs <;> push_cast <;> ring
      rw [hxw] at hx_le ⊢
      have hbox_full : ∀ i : Fin n, stageOneVec n σ i ∈ Set.Icc (-(p : ℝ) / 2) ((p : ℝ) / 2) :=
        fun i ↦ by
          rw [Set.mem_Icc, neg_div, ← abs_le]; dsimp [stageOneVec]; split_ifs
          · simp; linarith [show (3 : ℝ) ≤ p from by exact_mod_cast hp3]
          · exact (hσ_box _).trans (by linarith)
      have heq_norm : lqNormMod q p (stageOneVec n σ) = lqNorm q (stageOneVec n σ) :=
        (lqNormMod_eq_lqNorm_iff hq hp_pos _).mpr hbox_full
      have hnorm_p : lqNorm q (stageOneVec n σ + fun i ↦ (w i : ℝ) * (p : ℝ)) = p := by
        refine le_antisymm hx_le ?_
        calc (p : ℝ) = lqNorm q (stageOneVec n σ) :=
              (lqNorm_stageOneVec hq hp3 hn hσ_box hσ_norm).symm
          _ = lqNormMod q p (stageOneVec n σ) := heq_norm.symm
          _ = lqNormMod q p (stageOneVec n σ + fun i ↦ (w i : ℝ) * (p : ℝ)) :=
              (lqNormMod_add_int_mul q p _ w).symm
          _ ≤ lqNorm q (stageOneVec n σ + fun i ↦ (w i : ℝ) * (p : ℝ)) :=
              lqNormMod_le_lqNorm hq (p : ℝ) _
      have hw0 : w = 0 := by
        have hmod_eq : lqNormMod q p (stageOneVec n σ + fun i ↦ (w i : ℝ) * (p : ℝ)) =
            lqNorm q (stageOneVec n σ + fun i ↦ (w i : ℝ) * (p : ℝ)) := by
          calc lqNormMod q p (stageOneVec n σ + fun i ↦ (w i : ℝ) * (p : ℝ))
              = lqNormMod q p (stageOneVec n σ) := lqNormMod_add_int_mul q p _ w
            _ = lqNorm q (stageOneVec n σ) := heq_norm
            _ = (p : ℝ) := lqNorm_stageOneVec hq hp3 hn hσ_box hσ_norm
            _ = lqNorm q (stageOneVec n σ + fun i ↦ (w i : ℝ) * (p : ℝ)) := hnorm_p.symm
        have hmem := (lqNormMod_eq_lqNorm_iff hq hp_pos _).mp hmod_eq
        ext i
        have hi_mem := hmem i
        rw [Set.mem_Icc, neg_div, ← abs_le] at hi_mem
        simp only [Pi.add_apply] at hi_mem
        have hsi_abs : |stageOneVec n σ i| ≤ ((p : ℝ) - 1) / 2 := by
          dsimp [stageOneVec]; split_ifs
          · simp; linarith [show (3 : ℝ) ≤ p from by exact_mod_cast hp3]
          · exact hσ_box _
        have hwp : |(w i : ℝ) * (p : ℝ)| < p := by
          have htri : |(w i : ℝ) * (p : ℝ)| ≤ |stageOneVec n σ i + (w i : ℝ) * (p : ℝ)| +
              |stageOneVec n σ i| := by
            calc |(w i : ℝ) * (p : ℝ)|
                = |(stageOneVec n σ i + (w i : ℝ) * (p : ℝ)) - stageOneVec n σ i| := by ring_nf
              _ ≤ |stageOneVec n σ i + (w i : ℝ) * (p : ℝ)| + |stageOneVec n σ i| := abs_sub _ _
          linarith
        rw [abs_mul, abs_of_pos hp_pos] at hwp
        have hwi1 : |(w i : ℝ)| < 1 := by nlinarith
        by_contra hne
        have : (1 : ℝ) ≤ |(w i : ℝ)| := by exact_mod_cast Int.one_le_abs hne
        linarith
      exact .inl (by ext i; simp [hw0])
    · have hk_eq : k = -1 + t * (p : ℤ) := by linarith
      let w : Fin n → ℤ := fun i ↦ t * (if h : i.val = 0 then 1 else σ ⟨i.val - 1, by omega⟩) + z i
      have hxw : (k : ℝ) • stageOneVec n σ + (fun i ↦ (z i : ℝ) * (p : ℝ)) =
          -stageOneVec n σ + fun i ↦ (w i : ℝ) * (p : ℝ) := by
        ext i; simp only [hk_eq, Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul,
          stageOneVec, w]
        split_ifs <;> push_cast <;> ring
      rw [hxw] at hx_le ⊢
      have hbox_full : ∀ i : Fin n, (-stageOneVec n σ) i ∈ Set.Icc (-(p : ℝ) / 2) ((p : ℝ) / 2) :=
        fun i ↦ by
          rw [Set.mem_Icc, neg_div, ← abs_le, Pi.neg_apply, abs_neg]; dsimp [stageOneVec]
          split_ifs
          · simp; linarith [show (3 : ℝ) ≤ p from by exact_mod_cast hp3]
          · exact (hσ_box _).trans (by linarith)
      have heq_norm : lqNormMod q p (-stageOneVec n σ) = lqNorm q (-stageOneVec n σ) :=
        (lqNormMod_eq_lqNorm_iff hq hp_pos _).mpr hbox_full
      have hnorm_p : lqNorm q (-stageOneVec n σ + fun i ↦ (w i : ℝ) * (p : ℝ)) = p := by
        refine le_antisymm hx_le ?_
        calc (p : ℝ) = lqNorm q (stageOneVec n σ) :=
              (lqNorm_stageOneVec hq hp3 hn hσ_box hσ_norm).symm
          _ = lqNorm q (-stageOneVec n σ) := (lqNorm_neg q (stageOneVec n σ)).symm
          _ = lqNormMod q p (-stageOneVec n σ) := heq_norm.symm
          _ = lqNormMod q p (-stageOneVec n σ + fun i ↦ (w i : ℝ) * (p : ℝ)) :=
              (lqNormMod_add_int_mul q p _ w).symm
          _ ≤ lqNorm q (-stageOneVec n σ + fun i ↦ (w i : ℝ) * (p : ℝ)) :=
              lqNormMod_le_lqNorm hq (p : ℝ) _
      have hw0 : w = 0 := by
        have hmod_eq : lqNormMod q p (-stageOneVec n σ + fun i ↦ (w i : ℝ) * (p : ℝ)) =
            lqNorm q (-stageOneVec n σ + fun i ↦ (w i : ℝ) * (p : ℝ)) := by
          calc lqNormMod q p (-stageOneVec n σ + fun i ↦ (w i : ℝ) * (p : ℝ))
              = lqNormMod q p (-stageOneVec n σ) := lqNormMod_add_int_mul q p _ w
            _ = lqNorm q (-stageOneVec n σ) := heq_norm
            _ = lqNorm q (stageOneVec n σ) := lqNorm_neg q _
            _ = (p : ℝ) := lqNorm_stageOneVec hq hp3 hn hσ_box hσ_norm
            _ = lqNorm q (-stageOneVec n σ + fun i ↦ (w i : ℝ) * (p : ℝ)) := hnorm_p.symm
        have hmem := (lqNormMod_eq_lqNorm_iff hq hp_pos _).mp hmod_eq
        ext i
        have hi_mem := hmem i
        rw [Set.mem_Icc, neg_div, ← abs_le] at hi_mem
        simp only [Pi.add_apply] at hi_mem
        have hsi_abs : |(-stageOneVec n σ) i| ≤ ((p : ℝ) - 1) / 2 := by
          rw [Pi.neg_apply, abs_neg]; dsimp [stageOneVec]; split_ifs
          · simp; linarith [show (3 : ℝ) ≤ p from by exact_mod_cast hp3]
          · exact hσ_box _
        have hwp : |(w i : ℝ) * (p : ℝ)| < p := by
          have htri : |(w i : ℝ) * (p : ℝ)| ≤ |(-stageOneVec n σ) i + (w i : ℝ) * (p : ℝ)| +
              |(-stageOneVec n σ) i| := by
            calc |(w i : ℝ) * (p : ℝ)|
                = |((-stageOneVec n σ) i + (w i : ℝ) * (p : ℝ)) - (-stageOneVec n σ) i| := by
                  ring_nf
              _ ≤ |(-stageOneVec n σ) i + (w i : ℝ) * (p : ℝ)| + |(-stageOneVec n σ) i| :=
                  abs_sub _ _
          linarith
        rw [abs_mul, abs_of_pos hp_pos] at hwp
        have hwi1 : |(w i : ℝ)| < 1 := by nlinarith
        by_contra hne
        have : (1 : ℝ) ≤ |(w i : ℝ)| := by exact_mod_cast Int.one_le_abs hne
        linarith
      exact .inr (by ext i; simp [hw0])

/-- Because `amendedGridLattice p n σ` is discrete, there exists `R > p` such that every vector
in `amendedGridLattice p n σ` of $\ell^q$ norm strictly less than `R` is either `0` or one of the
`2 * (n + 1)` vectors `± p e_i`, `± u` (`Construction 4.5`, `main.tex:582`). -/
theorem exists_radius_amendedGridLattice {q p n : ℕ} (hq : 1 ≤ q) (hp : Nat.Prime p) (hp3 : 3 ≤ p)
    (hn : 1 ≤ n) {σ : Fin (n - 1) → ℤ}
    (hσ_box : ∀ i, |(σ i : ℝ)| ≤ ((p : ℝ) - 1) / 2)
    (hσ_norm : lqNormMod q p (fun i ↦ (σ i : ℝ)) = ((p : ℝ) ^ q - 1) ^ (1 / (q : ℝ)))
    (hσ_min : ∀ k : ℤ, ¬ ((p : ℤ) ∣ k) → ¬ ((p : ℤ) ∣ k - 1) → ¬ ((p : ℤ) ∣ k + 1) →
      lqNormMod q p (fun i ↦ (σ i : ℝ)) <
        lqNormMod q p (fun i ↦ ((k * σ i : ℤ) : ℝ))) :
    ∃ R : ℝ, (p : ℝ) < R ∧
      ∀ x ∈ amendedGridLattice p n σ, lqNorm q x < R →
        x = 0 ∨ (∃ i : Fin n, x = Pi.single i (p : ℝ) ∨ x = -Pi.single i (p : ℝ)) ∨
          x = stageOneVec n σ ∨ x = -stageOneVec n σ := by
  let _ := discreteTopology_amendedGridLattice p n σ
  let B : Set (Fin n → ℝ) :=
    {x | x ∈ amendedGridLattice p n σ ∧ (p : ℝ) < lqNorm q x ∧ lqNorm q x ≤ (p : ℝ) + 1}
  have hB_fin : B.Finite := by
    let S : Set (Fin n → ℝ) :=
      Metric.closedBall (0 : Fin n → ℝ) ((p : ℝ) + 1) ∩
        (amendedGridLattice p n σ : Set (Fin n → ℝ))
    have hcomp : IsCompact S :=
      (isCompact_closedBall (0 : Fin n → ℝ) ((p : ℝ) + 1)).inter_right
        (amendedGridLattice p n σ).toAddSubgroup.isClosed_of_discreteTopology
    have hdisc : DiscreteTopology S :=
      DiscreteTopology.of_continuous_injective
        (f := fun x : S ↦ (⟨x.1, x.2.2⟩ : amendedGridLattice p n σ))
        (by fun_prop)
        (fun a b h ↦ Subtype.ext (congrArg (fun z : amendedGridLattice p n σ ↦ (z : Fin n → ℝ)) h))
    refine (hcomp.finite (isDiscrete_iff_discreteTopology.mpr hdisc)).subset
      fun x ⟨hxL, _, hle⟩ ↦ ?_
    refine ⟨mem_closedBall_zero_iff.mpr ((pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i ↦ ?_),
      hxL⟩
    rw [Real.norm_eq_abs]; exact (abs_le_lqNorm hq x i).trans hle
  by_cases hB : B.Nonempty
  · obtain ⟨y₀, hy₀, hmin⟩ := Set.exists_min_image B (lqNorm q) hB_fin hB
    refine ⟨lqNorm q y₀, hy₀.2.1, fun x hxL hlt ↦ ?_⟩
    by_cases hx0 : x = 0
    · exact .inl hx0
    · right
      have hx_le_p : lqNorm q x ≤ p := by
        by_contra hgt; push Not at hgt
        have hxB : x ∈ B := ⟨hxL, hgt, hlt.le.trans hy₀.2.2⟩
        exact hlt.not_ge (hmin x hxB)
      exact amendedGridLattice_short_vectors hq hp hp3 hn hσ_box hσ_norm hσ_min hxL hx0 hx_le_p
  · rw [Set.not_nonempty_iff_eq_empty] at hB
    refine ⟨(p : ℝ) + 1, lt_add_one _, fun x hxL hlt ↦ ?_⟩
    by_cases hx0 : x = 0
    · exact .inl hx0
    · right
      have hx_le_p : lqNorm q x ≤ p := by
        by_contra hgt; push Not at hgt
        have hxB : x ∈ B := ⟨hxL, hgt, hlt.le⟩
        rw [hB] at hxB; exact hxB
      exact amendedGridLattice_short_vectors hq hp hp3 hn hσ_box hσ_norm hσ_min hxL hx0 hx_le_p

end Papers.arxiv_2305_19777
