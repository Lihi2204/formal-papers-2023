module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Geoffrey B. Campbell, "Visible Point Vector
   Partition Identities for Hyperpyramid Lattices", arXiv:2309.16094,
   https://arxiv.org/abs/2309.16094. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_16094.UpperVPV

import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.Normed.Ring.InfiniteSum

/-!
# Two-Line 2D & 3D Generating Series and `z ≤ 15` Coefficient Grids

This module formalizes the Section 2 two-line generating functions (unrestricted `2D`, unrestricted
`3D`, and distinct `2D`), their formal Cauchy-product factorizations, complex analytic Euler
products, and complete `z ≤ 15, y ≤ 7` coefficient tables from Geoffrey B. Campbell's *Visible
Point Vector Partition Identities for Hyperpyramid Lattices* (`arXiv:2309.16094`) in Lean with
standard Lean axioms.

## Main declarations

- **2-line 2D unrestricted (`S₁ = raySet ![1, 2]`, `S₂ = raySet ![1, 3]`)**:
  - `Papers.arxiv_2309_16094.twoLine2DSeries`,
    `Papers.arxiv_2309_16094.twoLine2DSeries_eq_mul`,
    `Papers.arxiv_2309_16094.twoLine2D_complex`,
    `Papers.arxiv_2309_16094.twoLine2DTable`,
    `Papers.arxiv_2309_16094.twoLine2D_grid_le_15`,
    `Papers.arxiv_2309_16094.twoLine2D_examples`: formal & analytic generating function,
    all `128` verified grid entries for `z ≤ 15`, and the repaired `(7, 14) = 15` entry.
- **2-line 3D unrestricted (`S₃ = raySet ![1, 2, 3]`, `S₄ = raySet ![1, 3, 4]`)**:
  - `Papers.arxiv_2309_16094.twoLine3DSeries`,
    `Papers.arxiv_2309_16094.twoLine3DSeries_eq_mul`,
    `Papers.arxiv_2309_16094.twoLine3D_complex`,
    `Papers.arxiv_2309_16094.twoLine3D_examples`: formal & analytic 3D generating function
    and degree `≤ 3` counts.
- **2-line 2D distinct (`S₁ = raySet ![1, 2]`, `S₂ = raySet ![1, 3]`)**:
  - `Papers.arxiv_2309_16094.twoLine2DDistinctSeries`,
    `Papers.arxiv_2309_16094.twoLine2DDistinctSeries_eq_mul`,
    `Papers.arxiv_2309_16094.twoLine2D_distinct_complex`,
    `Papers.arxiv_2309_16094.twoLine2DDistinctTable`,
    `Papers.arxiv_2309_16094.twoLine2D_distinct_grid_le_15`,
    `Papers.arxiv_2309_16094.twoLine2D_distinct_errata`: formal & analytic generating function,
    all `128` verified grid entries for `z ≤ 15` (repaired `(7, 14) = 5`), and repaired values
    `4, 3, 2, 0` at the four grid example points.

## Source correspondence

- Section 2 (`2-line 2D & 3D examples` and `z ≤ 15` unrestricted & distinct grids): formal series,
  complex infinite products, and exact grid tables.

## Formalization Notes

- Section 2 (`z ≤ 15` grids): at `(y, z) = (7, 14)`, the unrestricted count is `15` (printed as
  `14`) and the distinct count is `5` (printed as `4`); the four example interpretations below the
  distinct grid repeat the unrestricted numbers `11, 7, 3, 0` instead of `4, 3, 2, 0`.
-/

public section

namespace Papers.arxiv_2309_16094

open scoped BigOperators Finset PowerSeries

private lemma coeff_subst_monomial_ray_zero {R : Type*} [CommRing R] {D : ℕ}
    {d : Fin D → ℕ} (hd : d ≠ 0) (p : R⟦X⟧) {f : Fin D →₀ ℕ}
    (hf : ∀ m : ℕ, f ≠ m • finsuppOfVec d) :
    MvPowerSeries.coeff f
      (PowerSeries.subst (MvPowerSeries.monomial (finsuppOfVec d) (1 : R)) p) = 0 := by
  have hsub : PowerSeries.HasSubst (MvPowerSeries.monomial (finsuppOfVec d) (1 : R)) :=
    PowerSeries.HasSubst.monomial (finsuppOfVec_ne_zero.mpr hd) 1
  rw [PowerSeries.coeff_subst hsub, finsum_eq_zero_of_forall_eq_zero]
  intro j
  have hpow : (MvPowerSeries.monomial (finsuppOfVec d) (1 : R)) ^ j =
      MvPowerSeries.monomial (j • finsuppOfVec d) (1 : R) := by
    clear hsub; induction j with
    | zero => simp [MvPowerSeries.monomial_zero_eq_C]
    | succ j ih => rw [pow_succ, ih, MvPowerSeries.monomial_mul_monomial, one_mul, succ_nsmul]
  rw [hpow, MvPowerSeries.coeff_monomial, ite_eq_right (hf j), smul_zero]

private lemma off_ray_pair_coeff_zero {R : Type*} [CommRing R] {D : ℕ}
    {d₁ d₂ : Fin D → ℕ} (hd₁ : d₁ ≠ 0) (hd₂ : d₂ ≠ 0) (p₁ p₂ : R⟦X⟧)
    {f g : Fin D →₀ ℕ}
    (hfg : ∀ m n : ℕ, (f, g) ≠ (m • finsuppOfVec d₁, n • finsuppOfVec d₂)) :
    MvPowerSeries.coeff f
        (PowerSeries.subst (MvPowerSeries.monomial (finsuppOfVec d₁) (1 : R)) p₁) *
      MvPowerSeries.coeff g
        (PowerSeries.subst (MvPowerSeries.monomial (finsuppOfVec d₂) (1 : R)) p₂) = 0 := by
  by_cases hf : ∃ m : ℕ, f = m • finsuppOfVec d₁
  · obtain ⟨m, rfl⟩ := hf
    have hg : ∀ n : ℕ, g ≠ n • finsuppOfVec d₂ := fun n hn ↦
      hfg m n (Prod.ext rfl hn)
    rw [coeff_subst_monomial_ray_zero hd₂ p₂ hg, mul_zero]
  · push Not at hf
    rw [coeff_subst_monomial_ray_zero hd₁ p₁ hf, zero_mul]

private lemma card_partition_val {k : ℕ} (hk : k < 8) :
    Fintype.card k.Partition = ![1, 1, 2, 3, 5, 7, 11, 15] ⟨k, hk⟩ :=
  card_partition_lt_eight ⟨k, hk⟩

private lemma card_distincts_val {k : ℕ} (hk : k < 8) :
    #(Nat.Partition.distincts k) = ![1, 1, 1, 2, 2, 3, 4, 5] ⟨k, hk⟩ :=
  card_distincts_lt_eight ⟨k, hk⟩

/-! ### Two-Line 2D Unrestricted Generating Series and `z ≤ 15` Grid -/

section TwoLine2D

/-- Generating series for 2D vector partitions into parts on `S₁ = raySet ![1, 2]` and
`S₂ = raySet ![1, 3]`. -/
@[expose] noncomputable def twoLine2DSeries (R : Type*) [Semiring R] : MvPowerSeries (Fin 2) R :=
  fun e ↦ (Nat.card (VectorPartition (raySet ![1, 2] ∪ raySet ![1, 3]) (fun i ↦ e i)) : R)

/-- Coefficient extraction for `twoLine2DSeries`. -/
@[simp, grind =]
theorem coeff_twoLine2DSeries (R : Type*) [Semiring R] (e : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff e (twoLine2DSeries R) =
      (Nat.card (VectorPartition (raySet ![1, 2] ∪ raySet ![1, 3]) (fun i ↦ e i)) : R) := rfl

private lemma ant_pair_12_13 {e : Fin 2 →₀ ℕ} {m' n' : ℕ}
    (hsum : m' • finsuppOfVec ![1, 2] + n' • finsuppOfVec ![1, 3] = e) :
    2 * e 0 ≤ e 1 ∧ e 1 ≤ 3 * e 0 ∧ m' = 3 * e 0 - e 1 ∧ n' = e 1 - 2 * e 0 := by
  have h0 := DFunLike.congr_fun hsum 0; have h1 := DFunLike.congr_fun hsum 1
  simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, finsuppOfVec_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, mul_one] at h0 h1
  omega

/-- Formal Cauchy product identity: `twoLine2DSeries R` is the product of `rayPartitionSeries`
along `![1, 2]` and `![1, 3]`. -/
theorem twoLine2DSeries_eq_mul (R : Type*) [CommRing R] :
    twoLine2DSeries R = rayPartitionSeries R ![1, 2] * rayPartitionSeries R ![1, 3] := by
  classical
  have hd₁ : (![1, 2] : Fin 2 → ℕ) ≠ 0 := by decide
  have hd₂ : (![1, 3] : Fin 2 → ℕ) ≠ 0 := by decide
  ext e
  rw [coeff_twoLine2DSeries, MvPowerSeries.coeff_mul]
  have hvec : (fun i ↦ e i) = ![e 0, e 1] := by ext i; fin_cases i <;> rfl
  rw [hvec, natCard_twoLine2D, rayPartitionSeries_eq_subst R hd₁, rayPartitionSeries_eq_subst R hd₂]
  by_cases hr : 2 * e 0 ≤ e 1 ∧ e 1 ≤ 3 * e 0
  · rw [ite_eq_left hr]
    let m := 3 * e 0 - e 1
    let n := e 1 - 2 * e 0
    have hmem : m • finsuppOfVec ![1, 2] + n • finsuppOfVec ![1, 3] = e := by
      ext i; fin_cases i <;> simp [m, n] <;> omega
    rw [Finset.sum_eq_single_of_mem (m • finsuppOfVec ![1, 2], n • finsuppOfVec ![1, 3])
      (by simp [hmem])]
    · rw [← rayPartitionSeries_eq_subst R hd₁, ← rayPartitionSeries_eq_subst R hd₂]
      change ((Fintype.card m.Partition * Fintype.card n.Partition : ℕ) : R) =
        (Nat.card (VectorPartition (raySet ![1, 2])
          (fun i ↦ (m • finsuppOfVec ![1, 2]) i)) : R) *
        (Nat.card (VectorPartition (raySet ![1, 3])
          (fun i ↦ (n • finsuppOfVec ![1, 3]) i)) : R)
      have hv1 : (fun i ↦ (m • finsuppOfVec ![1, 2]) i) = m • ![1, 2] := by ext i; simp
      have hv2 : (fun i ↦ (n • finsuppOfVec ![1, 3]) i) = n • ![1, 3] := by ext i; simp
      rw [hv1, hv2, natCard_rayVectorPartition hd₁ m, natCard_rayVectorPartition hd₂ n]
      push_cast; rfl
    · intro x hx hne
      by_cases hrange : ∃ m' n' : ℕ, x = (m' • finsuppOfVec ![1, 2], n' • finsuppOfVec ![1, 3])
      · obtain ⟨m', n', rfl⟩ := hrange
        have hx' := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
        have heq := ant_pair_12_13 hx'
        exfalso; apply hne; ext1 <;> simp [heq.2.2.1, heq.2.2.2, m, n]
      · push Not at hrange
        exact off_ray_pair_coeff_zero hd₁ hd₂ _ _ hrange
  · rw [ite_eq_right hr, Nat.cast_zero]
    symm
    refine Finset.sum_eq_zero fun x hx ↦ ?_
    by_cases hrange : ∃ m' n' : ℕ, x = (m' • finsuppOfVec ![1, 2], n' • finsuppOfVec ![1, 3])
    · obtain ⟨m', n', rfl⟩ := hrange
      have hx' := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
      have heq := ant_pair_12_13 hx'
      exact absurd ⟨heq.1, heq.2.1⟩ hr
    · push Not at hrange
      exact off_ray_pair_coeff_zero hd₁ hd₂ _ _ hrange

/-- Complex analytic 2-line 2D unrestricted generating identity for `‖y * z^2‖ < 1` and
`‖y * z^3‖ < 1`. -/
theorem twoLine2D_complex {y z : ℂ} (h1 : ‖y * z ^ 2‖ < 1) (h2 : ‖y * z ^ 3‖ < 1) :
    (∏' n : ℕ+, (1 - (y * z ^ 2) ^ (n : ℕ))⁻¹) *
        (∏' n : ℕ+, (1 - (y * z ^ 3) ^ (n : ℕ))⁻¹) =
      ∑' ab : ℕ × ℕ,
        (Nat.card (VectorPartition (raySet ![1, 2] ∪ raySet ![1, 3]) ![ab.1, ab.2]) : ℂ) *
          y ^ ab.1 * z ^ ab.2 := by
  have h1' : ‖y ^ 1 * z ^ 2‖ < 1 := by simpa using h1
  have h2' : ‖y ^ 1 * z ^ 3‖ < 1 := by simpa using h2
  have hs1 := Combinatorics.summable_norm_complex_weightedPartitionCount_mul_pow
    Combinatorics.hasPolyWeightGrowth_const_one h1
  have hs2 := Combinatorics.summable_norm_complex_weightedPartitionCount_mul_pow
    Combinatorics.hasPolyWeightGrowth_const_one h2
  have hsum1 : Summable (fun m : ℕ ↦ ‖(Fintype.card m.Partition : ℂ) * (y * z ^ 2) ^ m‖) :=
    hs1.congr fun m ↦ by simp [Combinatorics.weightedPartitionCount_const_one]
  have hsum2 : Summable (fun n : ℕ ↦ ‖(Fintype.card n.Partition : ℂ) * (y * z ^ 3) ^ n‖) :=
    hs2.congr fun n ↦ by simp [Combinatorics.weightedPartitionCount_const_one]
  have hd₁ : (![1, 2] : Fin 2 → ℕ) ≠ 0 := by decide
  have hd₂ : (![1, 3] : Fin 2 → ℕ) ≠ 0 := by decide
  have hl1 : (∏' n : ℕ+, (1 - (y * z ^ 2) ^ (n : ℕ))⁻¹) =
      ∑' m : ℕ, (Fintype.card m.Partition : ℂ) * (y * z ^ 2) ^ m := by
    have hline := line2D_complex_tprod (by decide : 0 < 1) h1'
    rw [pow_one] at hline
    refine hline.trans (tsum_congr fun m ↦ ?_)
    have hv : ![m * 1, m * 2] = m • ![1, 2] := by ext i; fin_cases i <;> simp
    rw [hv, natCard_rayVectorPartition hd₁ m, mul_pow, ← pow_mul, mul_one, mul_comm m 2]
    ring
  have hl2 : (∏' n : ℕ+, (1 - (y * z ^ 3) ^ (n : ℕ))⁻¹) =
      ∑' n : ℕ, (Fintype.card n.Partition : ℂ) * (y * z ^ 3) ^ n := by
    have hline := line2D_complex_tprod (by decide : 0 < 1) h2'
    rw [pow_one] at hline
    refine hline.trans (tsum_congr fun n ↦ ?_)
    have hv : ![n * 1, n * 3] = n • ![1, 3] := by ext i; fin_cases i <;> simp
    rw [hv, natCard_rayVectorPartition hd₂ n, mul_pow, ← pow_mul, mul_one, mul_comm n 3]
    ring
  rw [hl1, hl2, tsum_mul_tsum_of_summable_norm hsum1 hsum2]
  let emb : ℕ × ℕ → ℕ × ℕ := fun mn ↦ (mn.1 + mn.2, 2 * mn.1 + 3 * mn.2)
  have hemb : Function.Injective emb := fun ⟨m₁, n₁⟩ ⟨m₂, n₂⟩ h ↦ by
    have h0 := (Prod.ext_iff.mp h).1; have h1' := (Prod.ext_iff.mp h).2
    dsimp [emb] at h0 h1'; exact Prod.ext (by omega) (by omega)
  let F : ℕ × ℕ → ℂ := fun ab ↦
    (Nat.card (VectorPartition (raySet ![1, 2] ∪ raySet ![1, 3]) ![ab.1, ab.2]) : ℂ) *
      y ^ ab.1 * z ^ ab.2
  have hstep1 : (∑' mn : ℕ × ℕ,
      ((Fintype.card mn.1.Partition : ℂ) * (y * z ^ 2) ^ mn.1) *
        ((Fintype.card mn.2.Partition : ℂ) * (y * z ^ 3) ^ mn.2)) =
      ∑' mn : ℕ × ℕ, F (emb mn) := by
    refine tsum_congr fun ⟨m, n⟩ ↦ ?_
    dsimp only [F, emb]
    rw [natCard_twoLine2D]
    have hr : 2 * (m + n) ≤ 2 * m + 3 * n ∧ 2 * m + 3 * n ≤ 3 * (m + n) := by omega
    rw [ite_eq_left hr, show 3 * (m + n) - (2 * m + 3 * n) = m by omega,
      show 2 * m + 3 * n - 2 * (m + n) = n by omega]
    simp only [Nat.cast_mul, pow_add, mul_pow, ← pow_mul]
    ring
  rw [hstep1]
  refine hemb.tsum_eq fun ab hab ↦ ?_
  by_contra hnot
  apply hab
  have hr : ¬ (2 * ab.1 ≤ ab.2 ∧ ab.2 ≤ 3 * ab.1) := fun h ↦
    hnot ⟨(3 * ab.1 - ab.2, ab.2 - 2 * ab.1), by dsimp only [emb]; ext <;> omega⟩
  dsimp only [F]
  rw [natCard_twoLine2D, ite_eq_right hr, Nat.cast_zero, zero_mul, zero_mul]

/-- Explicit `16 × 8` coefficient table (`z = 0..15`, `y = 0..7`) for 2D unrestricted 2-line
vector partitions, correcting `(y, z) = (7, 14)` from `14` to `15`. -/
def twoLine2DTable (b : Fin 16) (a : Fin 8) : ℕ :=
  (#[
    #[1, 0, 0, 0, 0, 0, 0, 0],
    #[0, 0, 0, 0, 0, 0, 0, 0],
    #[0, 1, 0, 0, 0, 0, 0, 0],
    #[0, 1, 0, 0, 0, 0, 0, 0],
    #[0, 0, 2, 0, 0, 0, 0, 0],
    #[0, 0, 1, 0, 0, 0, 0, 0],
    #[0, 0, 2, 3, 0, 0, 0, 0],
    #[0, 0, 0, 2, 0, 0, 0, 0],
    #[0, 0, 0, 2, 5, 0, 0, 0],
    #[0, 0, 0, 3, 3, 0, 0, 0],
    #[0, 0, 0, 0, 4, 7, 0, 0],
    #[0, 0, 0, 0, 3, 5, 0, 0],
    #[0, 0, 0, 0, 5, 6, 11, 0],
    #[0, 0, 0, 0, 0, 6, 7, 0],
    #[0, 0, 0, 0, 0, 5, 10, 15],
    #[0, 0, 0, 0, 0, 7, 9, 11]
  ][b.1])[a.1]!

/-- Complete verification of all `128` entries (`z ≤ 15, y ≤ 7`) of `twoLine2DTable`. -/
theorem twoLine2D_grid_le_15 (b : Fin 16) (a : Fin 8) :
    Nat.card (VectorPartition (raySet ![1, 2] ∪ raySet ![1, 3]) ![a.1, b.1]) =
      twoLine2DTable b a := by
  rw [natCard_twoLine2D]
  by_cases hr : 2 * a.1 ≤ b.1 ∧ b.1 ≤ 3 * a.1
  · rw [ite_eq_left hr, card_partition_val (by omega), card_partition_val (by omega)]
    revert a b hr; decide
  · rw [ite_eq_right hr]
    revert a b hr; decide

/-- Paper example interpretations and `(7, 14) = 15` erratum fix for the 2D unrestricted
grid. -/
theorem twoLine2D_examples :
    Nat.card (VectorPartition (raySet ![1, 2] ∪ raySet ![1, 3]) ![7, 15]) = 11 ∧
    Nat.card (VectorPartition (raySet ![1, 2] ∪ raySet ![1, 3]) ![5, 10]) = 7 ∧
    Nat.card (VectorPartition (raySet ![1, 2] ∪ raySet ![1, 3]) ![4, 9]) = 3 ∧
    Nat.card (VectorPartition (raySet ![1, 2] ∪ raySet ![1, 3]) ![4, 7]) = 0 ∧
    Nat.card (VectorPartition (raySet ![1, 2] ∪ raySet ![1, 3]) ![7, 14]) = 15 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simpa [twoLine2DTable] using twoLine2D_grid_le_15 15 7
  · simpa [twoLine2DTable] using twoLine2D_grid_le_15 10 5
  · simpa [twoLine2DTable] using twoLine2D_grid_le_15 9 4
  · simpa [twoLine2DTable] using twoLine2D_grid_le_15 7 4
  · simpa [twoLine2DTable] using twoLine2D_grid_le_15 14 7

end TwoLine2D

/-! ### Two-Line 3D Unrestricted Generating Series -/

section TwoLine3D

/-- Generating series for 3D vector partitions into parts on `S₃ = raySet ![1, 2, 3]` and
`S₄ = raySet ![1, 3, 4]`. -/
@[expose] noncomputable def twoLine3DSeries (R : Type*) [Semiring R] : MvPowerSeries (Fin 3) R :=
  fun e ↦ (Nat.card (VectorPartition (raySet ![1, 2, 3] ∪ raySet ![1, 3, 4]) (fun i ↦ e i)) : R)

/-- Coefficient extraction for `twoLine3DSeries`. -/
@[simp, grind =]
theorem coeff_twoLine3DSeries (R : Type*) [Semiring R] (e : Fin 3 →₀ ℕ) :
    MvPowerSeries.coeff e (twoLine3DSeries R) =
      (Nat.card (VectorPartition (raySet ![1, 2, 3] ∪ raySet ![1, 3, 4]) (fun i ↦ e i)) : R) := rfl

private lemma ant_pair_123_134 {e : Fin 3 →₀ ℕ} {m' n' : ℕ}
    (hsum : m' • finsuppOfVec ![1, 2, 3] + n' • finsuppOfVec ![1, 3, 4] = e) :
    2 * e 0 ≤ e 1 ∧ e 1 ≤ 3 * e 0 ∧ e 2 = e 0 + e 1 ∧ m' = 3 * e 0 - e 1 ∧ n' = e 1 - 2 * e 0 := by
  have h0 := DFunLike.congr_fun hsum 0
  have h1 := DFunLike.congr_fun hsum 1
  have h2 := DFunLike.congr_fun hsum 2
  simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, finsuppOfVec_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, mul_one] at h0 h1 h2
  omega

/-- Formal Cauchy product identity: `twoLine3DSeries R` is the product of `rayPartitionSeries`
along `![1, 2, 3]` and `![1, 3, 4]`. -/
theorem twoLine3DSeries_eq_mul (R : Type*) [CommRing R] :
    twoLine3DSeries R = rayPartitionSeries R ![1, 2, 3] * rayPartitionSeries R ![1, 3, 4] := by
  classical
  have hd₁ : (![1, 2, 3] : Fin 3 → ℕ) ≠ 0 := by decide
  have hd₂ : (![1, 3, 4] : Fin 3 → ℕ) ≠ 0 := by decide
  ext e
  rw [coeff_twoLine3DSeries, MvPowerSeries.coeff_mul]
  have hvec : (fun i ↦ e i) = ![e 0, e 1, e 2] := by ext i; fin_cases i <;> rfl
  rw [hvec, natCard_twoLine3D, rayPartitionSeries_eq_subst R hd₁, rayPartitionSeries_eq_subst R hd₂]
  by_cases hr : 2 * e 0 ≤ e 1 ∧ e 1 ≤ 3 * e 0 ∧ e 2 = e 0 + e 1
  · rw [ite_eq_left hr]
    let m := 3 * e 0 - e 1
    let n := e 1 - 2 * e 0
    have hmem : m • finsuppOfVec ![1, 2, 3] + n • finsuppOfVec ![1, 3, 4] = e := by
      ext i; fin_cases i <;> simp [m, n] <;> omega
    rw [Finset.sum_eq_single_of_mem (m • finsuppOfVec ![1, 2, 3], n • finsuppOfVec ![1, 3, 4])
      (by simp [hmem])]
    · rw [← rayPartitionSeries_eq_subst R hd₁, ← rayPartitionSeries_eq_subst R hd₂]
      change ((Fintype.card m.Partition * Fintype.card n.Partition : ℕ) : R) =
        (Nat.card (VectorPartition (raySet ![1, 2, 3])
          (fun i ↦ (m • finsuppOfVec ![1, 2, 3]) i)) : R) *
        (Nat.card (VectorPartition (raySet ![1, 3, 4])
          (fun i ↦ (n • finsuppOfVec ![1, 3, 4]) i)) : R)
      have hv1 : (fun i ↦ (m • finsuppOfVec ![1, 2, 3]) i) = m • ![1, 2, 3] := by ext i; simp
      have hv2 : (fun i ↦ (n • finsuppOfVec ![1, 3, 4]) i) = n • ![1, 3, 4] := by ext i; simp
      rw [hv1, hv2, natCard_rayVectorPartition hd₁ m, natCard_rayVectorPartition hd₂ n]
      push_cast; rfl
    · intro x hx hne
      by_cases hrange : ∃ m' n' : ℕ,
          x = (m' • finsuppOfVec ![1, 2, 3], n' • finsuppOfVec ![1, 3, 4])
      · obtain ⟨m', n', rfl⟩ := hrange
        have hx' := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
        have heq := ant_pair_123_134 hx'
        exfalso; apply hne; ext1 <;> simp [heq.2.2.2.1, heq.2.2.2.2, m, n]
      · push Not at hrange
        exact off_ray_pair_coeff_zero hd₁ hd₂ _ _ hrange
  · rw [ite_eq_right hr, Nat.cast_zero]
    symm
    refine Finset.sum_eq_zero fun x hx ↦ ?_
    by_cases hrange : ∃ m' n' : ℕ,
        x = (m' • finsuppOfVec ![1, 2, 3], n' • finsuppOfVec ![1, 3, 4])
    · obtain ⟨m', n', rfl⟩ := hrange
      have hx' := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
      have heq := ant_pair_123_134 hx'
      exact absurd ⟨heq.1, heq.2.1, heq.2.2.1⟩ hr
    · push Not at hrange
      exact off_ray_pair_coeff_zero hd₁ hd₂ _ _ hrange

/-- Complex analytic 2-line 3D unrestricted generating identity for `‖x * y^2 * z^3‖ < 1` and
`‖x * y^3 * z^4‖ < 1`. -/
theorem twoLine3D_complex {x y z : ℂ} (h1 : ‖x * y ^ 2 * z ^ 3‖ < 1)
    (h2 : ‖x * y ^ 3 * z ^ 4‖ < 1) :
    (∏' n : ℕ+, (1 - (x * y ^ 2 * z ^ 3) ^ (n : ℕ))⁻¹) *
        (∏' n : ℕ+, (1 - (x * y ^ 3 * z ^ 4) ^ (n : ℕ))⁻¹) =
      ∑' abc : ℕ × ℕ × ℕ,
        (Nat.card (VectorPartition (raySet ![1, 2, 3] ∪ raySet ![1, 3, 4])
          ![abc.1, abc.2.1, abc.2.2]) : ℂ) * x ^ abc.1 * y ^ abc.2.1 * z ^ abc.2.2 := by
  have h1' : ‖x ^ 1 * y ^ 2 * z ^ 3‖ < 1 := by simpa using h1
  have h2' : ‖x ^ 1 * y ^ 3 * z ^ 4‖ < 1 := by simpa using h2
  have hs1 := Combinatorics.summable_norm_complex_weightedPartitionCount_mul_pow
    Combinatorics.hasPolyWeightGrowth_const_one h1
  have hs2 := Combinatorics.summable_norm_complex_weightedPartitionCount_mul_pow
    Combinatorics.hasPolyWeightGrowth_const_one h2
  have hsum1 : Summable (fun m : ℕ ↦ ‖(Fintype.card m.Partition : ℂ) * (x * y ^ 2 * z ^ 3) ^ m‖) :=
    hs1.congr fun m ↦ by simp [Combinatorics.weightedPartitionCount_const_one]
  have hsum2 : Summable (fun n : ℕ ↦ ‖(Fintype.card n.Partition : ℂ) * (x * y ^ 3 * z ^ 4) ^ n‖) :=
    hs2.congr fun n ↦ by simp [Combinatorics.weightedPartitionCount_const_one]
  have hd₁ : (![1, 2, 3] : Fin 3 → ℕ) ≠ 0 := by decide
  have hd₂ : (![1, 3, 4] : Fin 3 → ℕ) ≠ 0 := by decide
  have hl1 : (∏' n : ℕ+, (1 - (x * y ^ 2 * z ^ 3) ^ (n : ℕ))⁻¹) =
      ∑' m : ℕ, (Fintype.card m.Partition : ℂ) * (x * y ^ 2 * z ^ 3) ^ m := by
    have hline := line3D_complex_tprod (b := 2) (c := 3) (by decide : 0 < 1) h1'
    rw [pow_one] at hline
    refine hline.trans (tsum_congr fun m ↦ ?_)
    have hv : ![m * 1, m * 2, m * 3] = m • ![1, 2, 3] := by ext i; fin_cases i <;> simp
    rw [hv, natCard_rayVectorPartition hd₁ m, mul_pow, mul_pow, ← pow_mul, ← pow_mul, mul_one,
      mul_comm m 2, mul_comm m 3]
    ring
  have hl2 : (∏' n : ℕ+, (1 - (x * y ^ 3 * z ^ 4) ^ (n : ℕ))⁻¹) =
      ∑' n : ℕ, (Fintype.card n.Partition : ℂ) * (x * y ^ 3 * z ^ 4) ^ n := by
    have hline := line3D_complex_tprod (b := 3) (c := 4) (by decide : 0 < 1) h2'
    rw [pow_one] at hline
    refine hline.trans (tsum_congr fun n ↦ ?_)
    have hv : ![n * 1, n * 3, n * 4] = n • ![1, 3, 4] := by ext i; fin_cases i <;> simp
    rw [hv, natCard_rayVectorPartition hd₂ n, mul_pow, mul_pow, ← pow_mul, ← pow_mul, mul_one,
      mul_comm n 3, mul_comm n 4]
    ring
  rw [hl1, hl2, tsum_mul_tsum_of_summable_norm hsum1 hsum2]
  let emb : ℕ × ℕ → ℕ × ℕ × ℕ := fun mn ↦ (mn.1 + mn.2, 2 * mn.1 + 3 * mn.2, 3 * mn.1 + 4 * mn.2)
  have hemb : Function.Injective emb := fun ⟨m₁, n₁⟩ ⟨m₂, n₂⟩ h ↦ by
    have h0 := (Prod.ext_iff.mp h).1; have h1' := (Prod.ext_iff.mp (Prod.ext_iff.mp h).2).1
    dsimp [emb] at h0 h1'; exact Prod.ext (by omega) (by omega)
  let F : ℕ × ℕ × ℕ → ℂ := fun abc ↦
    (Nat.card (VectorPartition (raySet ![1, 2, 3] ∪ raySet ![1, 3, 4])
      ![abc.1, abc.2.1, abc.2.2]) : ℂ) * x ^ abc.1 * y ^ abc.2.1 * z ^ abc.2.2
  have hstep1 : (∑' mn : ℕ × ℕ,
      ((Fintype.card mn.1.Partition : ℂ) * (x * y ^ 2 * z ^ 3) ^ mn.1) *
        ((Fintype.card mn.2.Partition : ℂ) * (x * y ^ 3 * z ^ 4) ^ mn.2)) =
      ∑' mn : ℕ × ℕ, F (emb mn) := by
    refine tsum_congr fun ⟨m, n⟩ ↦ ?_
    dsimp only [F, emb]
    rw [natCard_twoLine3D]
    have hr : 2 * (m + n) ≤ 2 * m + 3 * n ∧ 2 * m + 3 * n ≤ 3 * (m + n) ∧
        3 * m + 4 * n = (m + n) + (2 * m + 3 * n) := by omega
    rw [ite_eq_left hr, show 3 * (m + n) - (2 * m + 3 * n) = m by omega,
      show 2 * m + 3 * n - 2 * (m + n) = n by omega]
    simp only [Nat.cast_mul, pow_add, mul_pow, ← pow_mul]
    ring
  rw [hstep1]
  refine hemb.tsum_eq fun abc hab ↦ ?_
  by_contra hnot
  apply hab
  have hr : ¬ (2 * abc.1 ≤ abc.2.1 ∧ abc.2.1 ≤ 3 * abc.1 ∧ abc.2.2 = abc.1 + abc.2.1) := fun h ↦
    hnot ⟨(3 * abc.1 - abc.2.1, abc.2.1 - 2 * abc.1), by
      dsimp only [emb]
      exact Prod.ext (by omega) (Prod.ext (by dsimp only; omega) (by dsimp only; omega))⟩
  dsimp only [F]
  rw [natCard_twoLine3D, ite_eq_right hr, Nat.cast_zero, zero_mul, zero_mul, zero_mul]

/-- Exact 3D 2-line partition counts through degree `3` in `x`. -/
theorem twoLine3D_examples :
    Nat.card (VectorPartition (raySet ![1, 2, 3] ∪ raySet ![1, 3, 4]) ![1, 2, 3]) = 1 ∧
    Nat.card (VectorPartition (raySet ![1, 2, 3] ∪ raySet ![1, 3, 4]) ![1, 3, 4]) = 1 ∧
    Nat.card (VectorPartition (raySet ![1, 2, 3] ∪ raySet ![1, 3, 4]) ![2, 4, 6]) = 2 ∧
    Nat.card (VectorPartition (raySet ![1, 2, 3] ∪ raySet ![1, 3, 4]) ![2, 5, 7]) = 1 ∧
    Nat.card (VectorPartition (raySet ![1, 2, 3] ∪ raySet ![1, 3, 4]) ![2, 6, 8]) = 2 ∧
    Nat.card (VectorPartition (raySet ![1, 2, 3] ∪ raySet ![1, 3, 4]) ![3, 6, 9]) = 3 ∧
    Nat.card (VectorPartition (raySet ![1, 2, 3] ∪ raySet ![1, 3, 4]) ![3, 7, 10]) = 2 ∧
    Nat.card (VectorPartition (raySet ![1, 2, 3] ∪ raySet ![1, 3, 4]) ![3, 8, 11]) = 2 ∧
    Nat.card (VectorPartition (raySet ![1, 2, 3] ∪ raySet ![1, 3, 4]) ![3, 9, 12]) = 3 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · rw [natCard_twoLine3D, ite_eq_left (by decide)]
    repeat rw [card_partition_val (by decide)]
    decide

end TwoLine3D

/-! ### Two-Line 2D Distinct Generating Series and `z ≤ 15` Grid -/

section TwoLine2DDistinct

/-- Generating series for 2D vector partitions into distinct parts on `S₁ = raySet ![1, 2]` and
`S₂ = raySet ![1, 3]`. -/
@[expose] noncomputable def twoLine2DDistinctSeries (R : Type*) [Semiring R] :
    MvPowerSeries (Fin 2) R :=
  fun e ↦ (Nat.card {q : VectorPartition (raySet ![1, 2] ∪ raySet ![1, 3])
    (fun i ↦ e i) // q.parts.Nodup} : R)

/-- Coefficient extraction for `twoLine2DDistinctSeries`. -/
@[simp, grind =]
theorem coeff_twoLine2DDistinctSeries (R : Type*) [Semiring R] (e : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff e (twoLine2DDistinctSeries R) =
      (Nat.card {q : VectorPartition (raySet ![1, 2] ∪ raySet ![1, 3])
        (fun i ↦ e i) // q.parts.Nodup} : R) := rfl

/-- Formal Cauchy product identity: `twoLine2DDistinctSeries R` is the product of
`rayDistinctSeries` along `![1, 2]` and `![1, 3]`. -/
theorem twoLine2DDistinctSeries_eq_mul (R : Type*) [CommRing R] :
    twoLine2DDistinctSeries R = rayDistinctSeries R ![1, 2] * rayDistinctSeries R ![1, 3] := by
  classical
  have hd₁ : (![1, 2] : Fin 2 → ℕ) ≠ 0 := by decide
  have hd₂ : (![1, 3] : Fin 2 → ℕ) ≠ 0 := by decide
  ext e
  rw [coeff_twoLine2DDistinctSeries, MvPowerSeries.coeff_mul]
  have hvec : (fun i ↦ e i) = ![e 0, e 1] := by ext i; fin_cases i <;> rfl
  rw [hvec, natCard_twoLine2D_distinct, rayDistinctSeries_eq_subst R hd₁,
    rayDistinctSeries_eq_subst R hd₂]
  by_cases hr : 2 * e 0 ≤ e 1 ∧ e 1 ≤ 3 * e 0
  · rw [ite_eq_left hr]
    let m := 3 * e 0 - e 1
    let n := e 1 - 2 * e 0
    have hmem : m • finsuppOfVec ![1, 2] + n • finsuppOfVec ![1, 3] = e := by
      ext i; fin_cases i <;> simp [m, n] <;> omega
    rw [Finset.sum_eq_single_of_mem (m • finsuppOfVec ![1, 2], n • finsuppOfVec ![1, 3])
      (by simp [hmem])]
    · rw [← rayDistinctSeries_eq_subst R hd₁, ← rayDistinctSeries_eq_subst R hd₂]
      change ((#(Nat.Partition.distincts m) * #(Nat.Partition.distincts n) : ℕ) : R) =
        (Nat.card {q : VectorPartition (raySet ![1, 2])
          (fun i ↦ (m • finsuppOfVec ![1, 2]) i) // q.parts.Nodup} : R) *
        (Nat.card {q : VectorPartition (raySet ![1, 3])
          (fun i ↦ (n • finsuppOfVec ![1, 3]) i) // q.parts.Nodup} : R)
      have hv1 : (fun i ↦ (m • finsuppOfVec ![1, 2]) i) = m • ![1, 2] := by ext i; simp
      have hv2 : (fun i ↦ (n • finsuppOfVec ![1, 3]) i) = n • ![1, 3] := by ext i; simp
      rw [hv1, hv2, natCard_rayVectorPartition_distinct hd₁ m,
        natCard_rayVectorPartition_distinct hd₂ n]
      push_cast; rfl
    · intro x hx hne
      by_cases hrange : ∃ m' n' : ℕ, x = (m' • finsuppOfVec ![1, 2], n' • finsuppOfVec ![1, 3])
      · obtain ⟨m', n', rfl⟩ := hrange
        have hx' := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
        have heq := ant_pair_12_13 hx'
        exfalso; apply hne; ext1 <;> simp [heq.2.2.1, heq.2.2.2, m, n]
      · push Not at hrange
        exact off_ray_pair_coeff_zero hd₁ hd₂ _ _ hrange
  · rw [ite_eq_right hr, Nat.cast_zero]
    symm
    refine Finset.sum_eq_zero fun x hx ↦ ?_
    by_cases hrange : ∃ m' n' : ℕ, x = (m' • finsuppOfVec ![1, 2], n' • finsuppOfVec ![1, 3])
    · obtain ⟨m', n', rfl⟩ := hrange
      have hx' := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
      have heq := ant_pair_12_13 hx'
      exact absurd ⟨heq.1, heq.2.1⟩ hr
    · push Not at hrange
      exact off_ray_pair_coeff_zero hd₁ hd₂ _ _ hrange

/-- Complex analytic 2-line 2D distinct generating identity for `‖y * z^2‖ < 1` and
`‖y * z^3‖ < 1`. -/
theorem twoLine2D_distinct_complex {y z : ℂ} (h1 : ‖y * z ^ 2‖ < 1) (h2 : ‖y * z ^ 3‖ < 1) :
    (∏' n : ℕ+, (1 + (y * z ^ 2) ^ (n : ℕ))) * (∏' n : ℕ+, (1 + (y * z ^ 3) ^ (n : ℕ))) =
      ∑' ab : ℕ × ℕ,
        (Nat.card {q : VectorPartition (raySet ![1, 2] ∪ raySet ![1, 3])
          ![ab.1, ab.2] // q.parts.Nodup} : ℂ) * y ^ ab.1 * z ^ ab.2 := by
  have hs1 := Combinatorics.summable_norm_complex_weightedPartitionCount_mul_pow
    Combinatorics.hasPolyWeightGrowth_const_one h1
  have hs2 := Combinatorics.summable_norm_complex_weightedPartitionCount_mul_pow
    Combinatorics.hasPolyWeightGrowth_const_one h2
  have hsum1 : Summable (fun m : ℕ ↦ ‖(#(Nat.Partition.distincts m) : ℂ) * (y * z ^ 2) ^ m‖) :=
    Summable.of_norm_bounded hs1 fun m ↦ by
      rw [Real.norm_of_nonneg (norm_nonneg _), norm_mul, Complex.norm_natCast, norm_mul,
        Complex.norm_natCast, Combinatorics.weightedPartitionCount_const_one]
      gcongr
      simpa using (Nat.Partition.distincts m).card_le_univ
  have hsum2 : Summable (fun n : ℕ ↦ ‖(#(Nat.Partition.distincts n) : ℂ) * (y * z ^ 3) ^ n‖) :=
    Summable.of_norm_bounded hs2 fun n ↦ by
      rw [Real.norm_of_nonneg (norm_nonneg _), norm_mul, Complex.norm_natCast, norm_mul,
        Complex.norm_natCast, Combinatorics.weightedPartitionCount_const_one]
      gcongr
      simpa using (Nat.Partition.distincts n).card_le_univ
  rw [tprod_pnat_one_add_eq_tsum_distinct h1, tprod_pnat_one_add_eq_tsum_distinct h2,
    tsum_mul_tsum_of_summable_norm hsum1 hsum2]
  let emb : ℕ × ℕ → ℕ × ℕ := fun mn ↦ (mn.1 + mn.2, 2 * mn.1 + 3 * mn.2)
  have hemb : Function.Injective emb := fun ⟨m₁, n₁⟩ ⟨m₂, n₂⟩ h ↦ by
    have h0 := (Prod.ext_iff.mp h).1; have h1' := (Prod.ext_iff.mp h).2
    dsimp [emb] at h0 h1'; exact Prod.ext (by omega) (by omega)
  let F : ℕ × ℕ → ℂ := fun ab ↦
    (Nat.card {q : VectorPartition (raySet ![1, 2] ∪ raySet ![1, 3])
      ![ab.1, ab.2] // q.parts.Nodup} : ℂ) * y ^ ab.1 * z ^ ab.2
  have hstep1 : (∑' mn : ℕ × ℕ,
      ((#(Nat.Partition.distincts mn.1) : ℂ) * (y * z ^ 2) ^ mn.1) *
        ((#(Nat.Partition.distincts mn.2) : ℂ) * (y * z ^ 3) ^ mn.2)) =
      ∑' mn : ℕ × ℕ, F (emb mn) := by
    refine tsum_congr fun ⟨m, n⟩ ↦ ?_
    dsimp only [F, emb]
    rw [natCard_twoLine2D_distinct]
    have hr : 2 * (m + n) ≤ 2 * m + 3 * n ∧ 2 * m + 3 * n ≤ 3 * (m + n) := by omega
    rw [ite_eq_left hr, show 3 * (m + n) - (2 * m + 3 * n) = m by omega,
      show 2 * m + 3 * n - 2 * (m + n) = n by omega]
    simp only [Nat.cast_mul, pow_add, mul_pow, ← pow_mul]
    ring
  rw [hstep1]
  refine hemb.tsum_eq fun ab hab ↦ ?_
  by_contra hnot
  apply hab
  have hr : ¬ (2 * ab.1 ≤ ab.2 ∧ ab.2 ≤ 3 * ab.1) := fun h ↦
    hnot ⟨(3 * ab.1 - ab.2, ab.2 - 2 * ab.1), by dsimp only [emb]; ext <;> omega⟩
  dsimp only [F]
  rw [natCard_twoLine2D_distinct, ite_eq_right hr, Nat.cast_zero, zero_mul, zero_mul]

/-- Explicit `16 × 8` coefficient table (`z = 0..15`, `y = 0..7`) for 2D distinct 2-line vector
partitions, correcting `(y, z) = (7, 14)` from `4` to `5`. -/
def twoLine2DDistinctTable (b : Fin 16) (a : Fin 8) : ℕ :=
  (#[
    #[1, 0, 0, 0, 0, 0, 0, 0],
    #[0, 0, 0, 0, 0, 0, 0, 0],
    #[0, 1, 0, 0, 0, 0, 0, 0],
    #[0, 1, 0, 0, 0, 0, 0, 0],
    #[0, 0, 1, 0, 0, 0, 0, 0],
    #[0, 0, 1, 0, 0, 0, 0, 0],
    #[0, 0, 1, 2, 0, 0, 0, 0],
    #[0, 0, 0, 1, 0, 0, 0, 0],
    #[0, 0, 0, 1, 2, 0, 0, 0],
    #[0, 0, 0, 2, 2, 0, 0, 0],
    #[0, 0, 0, 0, 1, 3, 0, 0],
    #[0, 0, 0, 0, 2, 2, 0, 0],
    #[0, 0, 0, 0, 2, 2, 4, 0],
    #[0, 0, 0, 0, 0, 2, 3, 0],
    #[0, 0, 0, 0, 0, 2, 2, 5],
    #[0, 0, 0, 0, 0, 3, 4, 4]
  ][b.1])[a.1]!

/-- Complete verification of all `128` entries (`z ≤ 15, y ≤ 7`) of `twoLine2DDistinctTable`. -/
theorem twoLine2D_distinct_grid_le_15 (b : Fin 16) (a : Fin 8) :
    Nat.card {q : VectorPartition (raySet ![1, 2] ∪ raySet ![1, 3])
        ![a.1, b.1] // q.parts.Nodup} =
      twoLine2DDistinctTable b a := by
  rw [natCard_twoLine2D_distinct]
  by_cases hr : 2 * a.1 ≤ b.1 ∧ b.1 ≤ 3 * a.1
  · rw [ite_eq_left hr, card_distincts_val (by omega), card_distincts_val (by omega)]
    revert a b hr; decide
  · rw [ite_eq_right hr]
    revert a b hr; decide

/-- Repaired distinct values `4, 3, 2, 0` (versus the paper's repeated unrestricted values
`11, 7, 3, 0`) and `(7, 14) = 5` (versus `4`). -/
theorem twoLine2D_distinct_errata :
    Nat.card {q : VectorPartition (raySet ![1, 2] ∪ raySet ![1, 3])
      ![7, 15] // q.parts.Nodup} = 4 ∧
    Nat.card {q : VectorPartition (raySet ![1, 2] ∪ raySet ![1, 3])
      ![5, 10] // q.parts.Nodup} = 3 ∧
    Nat.card {q : VectorPartition (raySet ![1, 2] ∪ raySet ![1, 3])
      ![4, 9] // q.parts.Nodup} = 2 ∧
    Nat.card {q : VectorPartition (raySet ![1, 2] ∪ raySet ![1, 3])
      ![4, 7] // q.parts.Nodup} = 0 ∧
    Nat.card {q : VectorPartition (raySet ![1, 2] ∪ raySet ![1, 3])
      ![7, 14] // q.parts.Nodup} = 5 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simpa [twoLine2DDistinctTable] using twoLine2D_distinct_grid_le_15 15 7
  · simpa [twoLine2DDistinctTable] using twoLine2D_distinct_grid_le_15 10 5
  · simpa [twoLine2DDistinctTable] using twoLine2D_distinct_grid_le_15 9 4
  · simpa [twoLine2DDistinctTable] using twoLine2D_distinct_grid_le_15 7 4
  · simpa [twoLine2DDistinctTable] using twoLine2D_distinct_grid_le_15 14 7

end TwoLine2DDistinct

end Papers.arxiv_2309_16094
