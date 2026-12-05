module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Miloslav Znojil, "Calogero-like model
   without rearrangement symmetry", arXiv:2312.13667 (v1), https://arxiv.org/abs/2312.13667,
   DOI: https://doi.org/10.3390/sym16010027. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2312_13667.Basic
public import PaperLib.Analysis.OrthogonalPolynomials.GenLaguerre
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Algebraic Identities, Relative Norm, and Jastrow–Gaussian States for `A` Bodies (`Section 4.1`)

Translation-invariant relative radial coordinate `relSqNorm`, Calogero–Moser partial-fraction
identities, chamber Vandermonde products `chamberVandermonde`, exact Jastrow–Gaussian ground states
`jastrowGaussianGroundState`, and generalized-Laguerre radial excited states
`manyBodyRadialEigenfun` for arbitrary particle number `A` (`arXiv:2312.13667v1`, Section 4.1).

## Main Definitions and Theorems

* `Papers.arxiv_2312_13667.relSqNorm`: translation-invariant squared relative radius
  `(1 / A) ∑_{i < j} (x_i - x_j)^2 = ∑_m (x_m - \bar{x})^2`.
* `Papers.arxiv_2312_13667.sum_off_diag_inv_prod_eq_zero`: vanishing of the off-diagonal
  three-body inverse-difference sum for any injective configuration `x`.
* `Papers.arxiv_2312_13667.chamberVandermonde`, `jastrowGaussianGroundState`, and
  `manyBodyRadialEigenfun`: single-chamber eigenfunctions and first-derivative formulas.
-/

public section

namespace Papers.arxiv_2312_13667

open scoped BigOperators
open Set

/-! ### 1. Pairwise Sum Identities and Translation-Invariant Relative Norm -/

private lemma sum_Iio_eq_sum_Ioi {A : ℕ} (f : Fin A → Fin A → ℝ) :
    ∑ i : Fin A, ∑ j ∈ Finset.Iio i, f i j =
      ∑ j : Fin A, ∑ i ∈ Finset.Ioi j, f i j := by
  rw [← Finset.sum_sigma (f := fun p : Σ _ : Fin A, Fin A => f p.1 p.2),
    ← Finset.sum_sigma (f := fun p : Σ _ : Fin A, Fin A => f p.2 p.1)]
  refine Finset.sum_nbij (fun p : Σ _ : Fin A, Fin A => ⟨p.2, p.1⟩)
    (fun p hp => by
      simp only [Finset.mem_sigma, Finset.mem_univ, true_and, Finset.mem_Iio, Finset.mem_Ioi]
        at hp ⊢
      exact hp)
    (fun p₁ _ p₂ _ h => by cases p₁; cases p₂; cases h; rfl)
    (fun q hq =>
      ⟨⟨q.2, q.1⟩,
        Finset.mem_sigma.mpr ⟨Finset.mem_univ _,
          Finset.mem_Iio.mpr (Finset.mem_Ioi.mp (Finset.mem_sigma.mp (Finset.mem_coe.mp hq)).2)⟩,
        rfl⟩)
    (fun _ _ => rfl)

private lemma sum_erase_comm {A : ℕ} (g : Fin A → Fin A → ℝ) :
    ∑ m : Fin A, ∑ j ∈ Finset.univ.erase m, g m j =
      ∑ j : Fin A, ∑ m ∈ Finset.univ.erase j, g m j := by
  rw [← Finset.sum_sigma (f := fun p : Σ _ : Fin A, Fin A => g p.1 p.2),
    ← Finset.sum_sigma (f := fun p : Σ _ : Fin A, Fin A => g p.2 p.1)]
  refine Finset.sum_nbij (fun p : Σ _ : Fin A, Fin A => ⟨p.2, p.1⟩)
    (fun p hp => by
      simp only [Finset.mem_sigma, Finset.mem_univ, true_and, Finset.mem_erase, and_true] at hp ⊢
      exact hp.symm)
    (fun p₁ _ p₂ _ h => by cases p₁; cases p₂; cases h; rfl)
    (fun q hq =>
      ⟨⟨q.2, q.1⟩,
        Finset.mem_sigma.mpr ⟨Finset.mem_univ _,
          Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp (Finset.mem_sigma.mp
            (Finset.mem_coe.mp hq)).2).1.symm, Finset.mem_univ _⟩⟩,
        rfl⟩)
    (fun _ _ => rfl)

/-- Sum of squared pairwise differences equals `A ∑ x_m^2 - (∑ x_m)^2`. -/
theorem sum_pair_sq_eq {A : ℕ} (x : Fin A → ℝ) :
    ∑ i : Fin A, ∑ j ∈ Finset.Ioi i, (x i - x j) ^ 2 =
      (A : ℝ) * (∑ m : Fin A, x m ^ 2) - (∑ m : Fin A, x m) ^ 2 := by
  have hdouble :
      2 * (∑ i : Fin A, ∑ j ∈ Finset.Ioi i, (x i - x j) ^ 2) =
        ∑ i : Fin A, ∑ j : Fin A, (x i - x j) ^ 2 := by
    have hsplit :
        ∑ i : Fin A, ∑ j : Fin A, (x i - x j) ^ 2 =
          (∑ i : Fin A, ∑ j ∈ Finset.Ioi i, (x i - x j) ^ 2) +
            (∑ i : Fin A, ∑ j ∈ Finset.Iio i, (x i - x j) ^ 2) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      have huniv : (Finset.univ : Finset (Fin A)) =
          insert i (Finset.Ioi i ∪ Finset.Iio i) := by
        ext j
        simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_union, Finset.mem_Ioi,
          Finset.mem_Iio, true_iff]
        rcases lt_trichotomy i j with hij | rfl | hji
        · right; left; exact hij
        · left; rfl
        · right; right; exact hji
      have hdisj : Disjoint (Finset.Ioi i) (Finset.Iio i) := by
        rw [Finset.disjoint_left]
        intro j hj1 hj2
        exact lt_asymm (Finset.mem_Ioi.mp hj1) (Finset.mem_Iio.mp hj2)
      have hnotmem : i ∉ Finset.Ioi i ∪ Finset.Iio i := by
        simp [Finset.mem_union, Finset.mem_Ioi, Finset.mem_Iio]
      rw [huniv, Finset.sum_insert hnotmem, Finset.sum_union hdisj]
      simp [sub_self]
    have hswap :
        ∑ i : Fin A, ∑ j ∈ Finset.Iio i, (x i - x j) ^ 2 =
          ∑ j : Fin A, ∑ i ∈ Finset.Ioi j, (x j - x i) ^ 2 := by
      rw [sum_Iio_eq_sum_Ioi]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
    linarith
  have hexpand :
      ∑ i : Fin A, ∑ j : Fin A, (x i - x j) ^ 2 =
        2 * ((A : ℝ) * (∑ m : Fin A, x m ^ 2) - (∑ m : Fin A, x m) ^ 2) := by
    have h1 :
        ∑ i : Fin A, ∑ j : Fin A, (x i - x j) ^ 2 =
          (∑ i : Fin A, ∑ _j : Fin A, x i ^ 2) -
            2 * (∑ i : Fin A, x i) * (∑ j : Fin A, x j) +
            (∑ _i : Fin A, ∑ j : Fin A, x j ^ 2) := by
      simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        ← Finset.sum_mul]
    rw [h1]
    have h2 : (∑ i : Fin A, ∑ _j : Fin A, x i ^ 2) = (A : ℝ) * ∑ m : Fin A, x m ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have h3 : (∑ _i : Fin A, ∑ j : Fin A, x j ^ 2) = (A : ℝ) * ∑ m : Fin A, x m ^ 2 := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [h2, h3]
    ring
  linarith

/-- Translation-invariant relative squared norm `(1 / A) ∑_{i < j} (x_i - x_j)^2`, equal to
`∑_m (x_m - \bar{x})^2` for `A ≥ 1`. -/
@[expose] noncomputable def relSqNorm {A : ℕ} (x : Fin A → ℝ) : ℝ :=
  (1 / (A : ℝ)) * ∑ i : Fin A, ∑ j ∈ Finset.Ioi i, (x i - x j) ^ 2

theorem relSqNorm_def {A : ℕ} (x : Fin A → ℝ) :
    relSqNorm x = (1 / (A : ℝ)) * ∑ i : Fin A, ∑ j ∈ Finset.Ioi i, (x i - x j) ^ 2 := rfl

theorem relSqNorm_eq_sub_mean_sq {A : ℕ} (hA : 1 ≤ A) (x : Fin A → ℝ) :
    relSqNorm x = (∑ m : Fin A, x m ^ 2) - (1 / (A : ℝ)) * (∑ m : Fin A, x m) ^ 2 := by
  have hA0 : (A : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp only [relSqNorm, sum_pair_sq_eq]
  field_simp [hA0]

theorem relSqNorm_eq_sum_sub_mean {A : ℕ} (hA : 1 ≤ A) (x : Fin A → ℝ) :
    relSqNorm x = ∑ m : Fin A, (x m - (∑ r : Fin A, x r) / (A : ℝ)) ^ 2 := by
  have hA0 : (A : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  set μ : ℝ := (∑ r : Fin A, x r) / (A : ℝ)
  have hsum_μ : ∑ m : Fin A, x m = (A : ℝ) * μ := by
    dsimp only [μ]; field_simp [hA0]
  have hexp :
      ∑ m : Fin A, (x m - μ) ^ 2 =
        (∑ m : Fin A, x m ^ 2) - 2 * μ * (∑ m : Fin A, x m) + (A : ℝ) * μ ^ 2 := by
    have hterm : ∀ m : Fin A, (x m - μ) ^ 2 = x m ^ 2 - (2 * μ) * x m + μ ^ 2 :=
      fun m => by ring
    simp only [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [relSqNorm_eq_sub_mean_sq hA, hexp, hsum_μ]
  field_simp [hA0]; ring

theorem relSqNorm_on_comFree {A : ℕ} (hA : 1 ≤ A) {x : Fin A → ℝ}
    (hx : x ∈ comFreeSubspace A) :
    relSqNorm x = ∑ m : Fin A, x m ^ 2 := by
  rw [relSqNorm_eq_sub_mean_sq hA, mem_comFreeSubspace_iff.mp hx]
  simp

theorem relSqNorm_add_const {A : ℕ} (x : Fin A → ℝ) (c : ℝ) :
    relSqNorm (fun m => x m + c) = relSqNorm x := by
  simp only [relSqNorm]
  congr 1
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem relSqNorm_smul {A : ℕ} (c : ℝ) (x : Fin A → ℝ) :
    relSqNorm (c • x) = c ^ 2 * relSqNorm x := by
  simp only [relSqNorm, Pi.smul_apply, smul_eq_mul]
  have hsub : ∀ i j : Fin A, (c * x i - c * x j) ^ 2 = c ^ 2 * (x i - x j) ^ 2 :=
    fun i j => by ring
  simp only [hsub, ← Finset.mul_sum]
  ring

theorem relSqNorm_nonneg {A : ℕ} (x : Fin A → ℝ) : 0 ≤ relSqNorm x := by
  rw [relSqNorm_def]
  exact mul_nonneg (by positivity)
    (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)

theorem relSqNorm_pos_of_mem_openWeylChamber {A : ℕ} (hA : 2 ≤ A) {a : Equiv.Perm (Fin A)}
    {x : Fin A → ℝ} (hx : x ∈ openWeylChamber a) : 0 < relSqNorm x := by
  have hsum_pos : 0 < ∑ i : Fin A, ∑ j ∈ Finset.Ioi i, (x i - x j) ^ 2 := by
    let p₀ : Fin A := ⟨0, by omega⟩
    let p₁ : Fin A := ⟨1, by omega⟩
    have hne : p₀ ≠ p₁ := by simp [p₀, p₁]
    let i₀ := min p₀ p₁
    let i₁ := max p₀ p₁
    have hlt : i₀ < i₁ := min_lt_max.mpr hne
    have hinj := injective_of_mem_openWeylChamber hx
    have hpair_pos : 0 < (x i₀ - x i₁) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr (hinj.ne hlt.ne))
    have hle_inner : (x i₀ - x i₁) ^ 2 ≤ ∑ j ∈ Finset.Ioi i₀, (x i₀ - x j) ^ 2 :=
      Finset.single_le_sum (fun j _ => sq_nonneg (x i₀ - x j)) (Finset.mem_Ioi.mpr hlt)
    have hle_outer :
        (∑ j ∈ Finset.Ioi i₀, (x i₀ - x j) ^ 2) ≤
          ∑ i : Fin A, ∑ j ∈ Finset.Ioi i, (x i - x j) ^ 2 :=
      Finset.single_le_sum (fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg (x i - x j))
        (Finset.mem_univ i₀)
    linarith
  rw [relSqNorm_def]
  have hApos : (0 : ℝ) < 1 / (A : ℝ) := by
    have : (0 : ℝ) < (A : ℝ) := by exact_mod_cast (by omega : 0 < A)
    exact div_pos one_pos this
  exact mul_pos hApos hsum_pos

theorem sum_pairHarmonicTerm_eq_relSqNorm {A : ℕ} (hA : 1 ≤ A) (ω : ℝ) (x : Fin A → ℝ) :
    ∑ i : Fin A, ∑ j ∈ Finset.Ioi i, pairHarmonicTerm ω (x i) (x j) =
      ((A : ℝ) / 8) * ω ^ 2 * relSqNorm x := by
  have hA0 : (A : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp only [pairHarmonicTerm_def, relSqNorm_def, ← Finset.mul_sum]
  field_simp [hA0]

/-! ### 2. Partial-Fraction and Inverse-Difference Identities -/

/-- Three-term partial-fraction identity for distinct reals `u, v, w`:
`1/((u - v)(u - w)) + 1/((v - u)(v - w)) + 1/((w - u)(w - v)) = 0`. -/
theorem three_term_inv_identity {u v w : ℝ} (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) :
    1 / ((u - v) * (u - w)) + 1 / ((v - u) * (v - w)) + 1 / ((w - u) * (w - v)) = 0 := by
  have h1 : u - v ≠ 0 := sub_ne_zero.mpr huv
  have h2 : u - w ≠ 0 := sub_ne_zero.mpr huw
  have h3 : v - w ≠ 0 := sub_ne_zero.mpr hvw
  have h4 : v - u ≠ 0 := sub_ne_zero.mpr huv.symm
  have h5 : w - u ≠ 0 := sub_ne_zero.mpr huw.symm
  have h6 : w - v ≠ 0 := sub_ne_zero.mpr hvw.symm
  field_simp [h1, h2, h3, h4, h5, h6]
  ring

/-- Vanishing of the off-diagonal inverse-difference sum for any injective configuration `x`. -/
theorem sum_off_diag_inv_prod_eq_zero {A : ℕ} {x : Fin A → ℝ} (hx : Function.Injective x) :
    ∑ m : Fin A, ∑ j ∈ Finset.univ.erase m, ∑ k ∈ (Finset.univ.erase m).erase j,
      1 / ((x m - x j) * (x m - x k)) = 0 := by
  let f : Fin A × Fin A × Fin A → ℝ := fun t => 1 / ((x t.1 - x t.2.1) * (x t.1 - x t.2.2))
  let S : Finset (Fin A × Fin A × Fin A) :=
    Finset.univ.filter fun t => t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2
  have hsumS :
      ∑ m : Fin A, ∑ j ∈ Finset.univ.erase m, ∑ k ∈ (Finset.univ.erase m).erase j, f (m, j, k) =
        ∑ t ∈ S, f t := by
    rw [Finset.sum_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Fintype.sum_prod_type]
    have h1 :
        ∑ j ∈ Finset.univ.erase m, ∑ k ∈ (Finset.univ.erase m).erase j, f (m, j, k) =
          ∑ j ∈ Finset.univ.erase m, ∑ k : Fin A,
            if m ≠ j ∧ m ≠ k ∧ j ≠ k then f (m, j, k) else 0 := by
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjm : j ≠ m := (Finset.mem_erase.mp hj).1
      rw [← Finset.sum_filter]
      congr 1
      ext k
      simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and, and_true]
      exact ⟨fun ⟨hkj, hkm⟩ => ⟨hjm.symm, hkm.symm, hkj.symm⟩,
        fun ⟨_, hmk, hjk⟩ => ⟨hjk.symm, hmk.symm⟩⟩
    rw [h1]
    refine Finset.sum_subset (Finset.subset_univ _) fun j _ hjn => ?_
    simp only [Finset.mem_erase, Finset.mem_univ, and_true, not_not] at hjn
    subst hjn
    simp
  rw [hsumS]
  let σ : Fin A × Fin A × Fin A → Fin A × Fin A × Fin A := fun t => (t.2.1, t.2.2, t.1)
  have hσ_mem : ∀ t ∈ S, σ t ∈ S := by
    intro t ht
    rcases Finset.mem_filter.mp ht with ⟨_, h12, h13, h23⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h23, h12.symm, h13.symm⟩
  have hσ_inj : Set.InjOn σ (S : Set (Fin A × Fin A × Fin A)) := by
    intro t₁ _ t₂ _ h
    simp only [σ, Prod.mk.injEq] at h
    exact Prod.ext h.2.2 (Prod.ext h.1 h.2.1)
  have hσ_surj :
      Set.SurjOn σ (S : Set (Fin A × Fin A × Fin A)) (S : Set (Fin A × Fin A × Fin A)) := by
    intro t ht
    rcases Finset.mem_filter.mp ht with ⟨_, h12, h13, h23⟩
    refine ⟨(t.2.2, t.1, t.2.1),
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, h13.symm, h23.symm, h12⟩, rfl⟩
  have hrot1 : ∑ t ∈ S, f t = ∑ t ∈ S, f (σ t) :=
    (Finset.sum_nbij σ hσ_mem hσ_inj hσ_surj (fun _ _ => rfl)).symm
  have hrot2 : ∑ t ∈ S, f t = ∑ t ∈ S, f (σ (σ t)) := by
    rw [hrot1]
    exact (Finset.sum_nbij σ hσ_mem hσ_inj hσ_surj (fun _ _ => rfl)).symm
  have h3sum : 3 * ∑ t ∈ S, f t = ∑ t ∈ S, (f t + f (σ t) + f (σ (σ t))) := by
    calc
      3 * ∑ t ∈ S, f t = ∑ t ∈ S, f t + ∑ t ∈ S, f t + ∑ t ∈ S, f t := by ring
      _ = ∑ t ∈ S, f t + ∑ t ∈ S, f (σ t) + ∑ t ∈ S, f (σ (σ t)) := by
          rw [← hrot1, ← hrot2]
      _ = ∑ t ∈ S, (f t + f (σ t) + f (σ (σ t))) := by simp only [Finset.sum_add_distrib]
  have hzero : ∑ t ∈ S, (f t + f (σ t) + f (σ (σ t))) = 0 := by
    refine Finset.sum_eq_zero fun t ht => ?_
    rcases Finset.mem_filter.mp ht with ⟨_, h12, h13, h23⟩
    have hid := three_term_inv_identity (hx.ne h12) (hx.ne h13) (hx.ne h23)
    have hmul : (x t.2.1 - x t.2.2) * (x t.2.1 - x t.1) =
        (x t.2.1 - x t.1) * (x t.2.1 - x t.2.2) := mul_comm _ _
    simp only [f, σ, hmul]
    exact hid
  linarith

theorem sum_erase_inv_sub_eq_zero {A : ℕ} (x : Fin A → ℝ) :
    ∑ m : Fin A, ∑ j ∈ Finset.univ.erase m, (x m - x j)⁻¹ = 0 := by
  have hneg :
      ∑ m : Fin A, ∑ j ∈ Finset.univ.erase m, (x m - x j)⁻¹ =
        -(∑ m : Fin A, ∑ j ∈ Finset.univ.erase m, (x m - x j)⁻¹) := by
    conv_lhs => rw [sum_erase_comm]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [← neg_sub, inv_neg]
  linarith

theorem sum_inv_sub_mul_eq_half_choose {A : ℕ} {x : Fin A → ℝ} (hx : Function.Injective x) :
    ∑ m : Fin A, ∑ j ∈ Finset.univ.erase m, x m * (x m - x j)⁻¹ =
      (A : ℝ) * ((A : ℝ) - 1) / 2 := by
  have hdouble :
      2 * (∑ m : Fin A, ∑ j ∈ Finset.univ.erase m, x m * (x m - x j)⁻¹) =
        ∑ m : Fin A, ∑ j ∈ Finset.univ.erase m, (1 : ℝ) := by
    have hswap :
        ∑ m : Fin A, ∑ j ∈ Finset.univ.erase m, x m * (x m - x j)⁻¹ =
          ∑ m : Fin A, ∑ j ∈ Finset.univ.erase m, (-x j * (x m - x j)⁻¹) := by
      rw [sum_erase_comm]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun m _ => ?_
      have hinv : (x j - x m)⁻¹ = -(x m - x j)⁻¹ := by rw [← neg_sub, inv_neg]
      rw [hinv]; ring
    calc
      2 * (∑ m : Fin A, ∑ j ∈ Finset.univ.erase m, x m * (x m - x j)⁻¹)
        = (∑ m : Fin A, ∑ j ∈ Finset.univ.erase m, x m * (x m - x j)⁻¹) +
            (∑ m : Fin A, ∑ j ∈ Finset.univ.erase m, (-x j * (x m - x j)⁻¹)) := by
            rw [← hswap]; ring
      _ = ∑ m : Fin A, ∑ j ∈ Finset.univ.erase m, (x m - x j) * (x m - x j)⁻¹ := by
            simp only [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun j _ => by ring
      _ = ∑ m : Fin A, ∑ j ∈ Finset.univ.erase m, (1 : ℝ) := by
            refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun j hj => ?_
            exact mul_inv_cancel₀ (sub_ne_zero.mpr (hx.ne (Finset.mem_erase.mp hj).1.symm))
  have hcard : (∑ m : Fin A, ∑ j ∈ Finset.univ.erase m, (1 : ℝ)) =
      (A : ℝ) * ((A : ℝ) - 1) := by
    by_cases hA0 : A = 0
    · subst hA0; simp
    · have hA1 : 1 ≤ A := Nat.one_le_iff_ne_zero.mpr hA0
      simp only [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      rw [Nat.cast_sub hA1]
      ring
  linarith

theorem sum_inv_sub_rel_mul_eq_half_choose {A : ℕ} {x : Fin A → ℝ} (hx : Function.Injective x)
    (c : ℝ) :
    ∑ m : Fin A, (x m - c) * ∑ j ∈ Finset.univ.erase m, (x m - x j)⁻¹ =
      (A : ℝ) * ((A : ℝ) - 1) / 2 := by
  have hsplit :
      ∑ m : Fin A, (x m - c) * ∑ j ∈ Finset.univ.erase m, (x m - x j)⁻¹ =
        (∑ m : Fin A, ∑ j ∈ Finset.univ.erase m, x m * (x m - x j)⁻¹) -
          c * ∑ m : Fin A, ∑ j ∈ Finset.univ.erase m, (x m - x j)⁻¹ := by
    simp only [sub_mul, Finset.sum_sub_distrib, Finset.mul_sum]
  rw [hsplit, sum_inv_sub_mul_eq_half_choose hx, sum_erase_inv_sub_eq_zero]
  ring

theorem sum_erase_inv_sq_eq_two_mul_pairs {A : ℕ} (x : Fin A → ℝ) :
    ∑ m : Fin A, ∑ j ∈ Finset.univ.erase m, ((x m - x j) ^ 2)⁻¹ =
      2 * ∑ i : Fin A, ∑ j ∈ Finset.Ioi i, ((x i - x j) ^ 2)⁻¹ := by
  have hsplit :
      ∑ m : Fin A, ∑ j ∈ Finset.univ.erase m, ((x m - x j) ^ 2)⁻¹ =
        (∑ m : Fin A, ∑ j ∈ Finset.Ioi m, ((x m - x j) ^ 2)⁻¹) +
          (∑ m : Fin A, ∑ j ∈ Finset.Iio m, ((x m - x j) ^ 2)⁻¹) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    have herase : Finset.univ.erase m = Finset.Ioi m ∪ Finset.Iio m := by
      ext j
      simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union, Finset.mem_Ioi,
        Finset.mem_Iio]
      exact ⟨fun h => lt_or_gt_of_ne h.symm, fun h => h.elim ne_of_gt ne_of_lt⟩
    have hdisj : Disjoint (Finset.Ioi m) (Finset.Iio m) := by
      rw [Finset.disjoint_left]; intro j h1 h2
      exact lt_asymm (Finset.mem_Ioi.mp h1) (Finset.mem_Iio.mp h2)
    rw [herase, Finset.sum_union hdisj]
  have hswap :
      ∑ m : Fin A, ∑ j ∈ Finset.Iio m, ((x m - x j) ^ 2)⁻¹ =
        ∑ j : Fin A, ∑ m ∈ Finset.Ioi j, ((x j - x m) ^ 2)⁻¹ := by
    rw [sum_Iio_eq_sum_Ioi]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun m _ => by ring
  linarith

/-! ### 3. Chamber Vandermonde, Energies, and Single-Chamber Eigenfunctions -/

/-- Chamber Vandermonde product `Δ_a(x) = ∏_{r < s} (x_{a(s)} - x_{a(r)})`, strictly positive on
`openWeylChamber a`. -/
@[expose] noncomputable def chamberVandermonde {A : ℕ} (a : Equiv.Perm (Fin A))
    (x : Fin A → ℝ) : ℝ :=
  ∏ r : Fin A, ∏ s ∈ Finset.Ioi r, (x (a s) - x (a r))

theorem chamberVandermonde_pos {A : ℕ} {a : Equiv.Perm (Fin A)} {x : Fin A → ℝ}
    (hx : x ∈ openWeylChamber a) : 0 < chamberVandermonde a x := by
  refine Finset.prod_pos fun r _ => Finset.prod_pos fun s hs => ?_
  exact sub_pos.mpr (hx r s (Finset.mem_Ioi.mp hs))

/-- Oscillator length scale `β(A, ω) = √A · ω / (2√2)` for the `A`-body Calogero model. -/
@[expose] noncomputable def manyBodyOscScale (A : ℕ) (ω : ℝ) : ℝ :=
  Real.sqrt A * ω / (2 * Real.sqrt 2)

/-- Center-of-mass-free ground-state energy
`E_0(A, ω, ℓ) = β(A, ω) ((A - 1) + A(A - 1)(ℓ + 1))` on `ℝ^A`. -/
@[expose] noncomputable def manyBodyGroundEnergy (A : ℕ) (ω ℓ : ℝ) : ℝ :=
  manyBodyOscScale A ω * (((A : ℝ) - 1) + (A : ℝ) * ((A : ℝ) - 1) * (ℓ + 1))

/-- Radial excitation energy `E_k(A, ω, ℓ) = E_0(A, ω, ℓ) + 4 β(A, ω) k` (`k ∈ ℕ`). -/
@[expose] noncomputable def manyBodyRadialEnergy (A : ℕ) (ω ℓ : ℝ) (k : ℕ) : ℝ :=
  manyBodyGroundEnergy A ω ℓ + 4 * manyBodyOscScale A ω * (k : ℝ)

/-- Generalized-Laguerre index `α_A = ((A - 1) + A(A - 1)(ℓ + 1)) / 2 - 1`. -/
@[expose] noncomputable def manyBodyLaguerreParam (A : ℕ) (ℓ : ℝ) : ℝ :=
  (((A : ℝ) - 1) + (A : ℝ) * ((A : ℝ) - 1) * (ℓ + 1)) / 2 - 1

theorem manyBodyLaguerreParam_gt_neg_one {A : ℕ} (hA : 2 ≤ A) {ℓ : ℝ} (hℓ : -(1 / 2 : ℝ) < ℓ) :
    -1 < manyBodyLaguerreParam A ℓ := by
  have hA_pos : (0 : ℝ) < (A : ℝ) := by exact_mod_cast (by omega : 0 < A)
  have hA1_pos : (0 : ℝ) < (A : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hA
    linarith
  have hprod : 0 < (A : ℝ) * ((A : ℝ) - 1) * (ℓ + 1) :=
    mul_pos (mul_pos hA_pos hA1_pos) (by linarith)
  simp only [manyBodyLaguerreParam]
  linarith

/-- Translation-invariant Jastrow–Gaussian single-chamber ground-state wave function
`Ψ_0^{(a)}(x) = 1_{W_a}(x) Δ_a(x)^{ℓ+1} exp(- (β(A, ω) / 2) relSqNorm x)`. -/
noncomputable def jastrowGaussianGroundState {A : ℕ} (ω ℓ : ℝ) (a : Equiv.Perm (Fin A)) :
    (Fin A → ℝ) → ℝ :=
  Set.indicator (openWeylChamber a) fun x =>
    chamberVandermonde a x ^ (ℓ + 1) *
      Real.exp (-(manyBodyOscScale A ω / 2) * relSqNorm x)

/-- Radial generalized-Laguerre single-chamber excited state
`Ψ_k^{(a)}(x) = Ψ_0^{(a)}(x) L_k^{(α_A)}(β(A, ω) relSqNorm x)`. -/
noncomputable def manyBodyRadialEigenfun {A : ℕ} (ω ℓ : ℝ) (a : Equiv.Perm (Fin A)) (k : ℕ) :
    (Fin A → ℝ) → ℝ :=
  fun x =>
    jastrowGaussianGroundState ω ℓ a x *
      (Polynomial.genLaguerre ℝ (manyBodyLaguerreParam A ℓ) k).eval
        (manyBodyOscScale A ω * relSqNorm x)

theorem manyBodyOscScale_def (A : ℕ) (ω : ℝ) :
    manyBodyOscScale A ω = Real.sqrt A * ω / (2 * Real.sqrt 2) := rfl

theorem manyBodyGroundEnergy_def (A : ℕ) (ω ℓ : ℝ) :
    manyBodyGroundEnergy A ω ℓ =
      manyBodyOscScale A ω * (((A : ℝ) - 1) + (A : ℝ) * ((A : ℝ) - 1) * (ℓ + 1)) := rfl

theorem manyBodyRadialEnergy_def (A : ℕ) (ω ℓ : ℝ) (k : ℕ) :
    manyBodyRadialEnergy A ω ℓ k =
      manyBodyGroundEnergy A ω ℓ + 4 * manyBodyOscScale A ω * (k : ℝ) := rfl

theorem manyBodyLaguerreParam_def (A : ℕ) (ℓ : ℝ) :
    manyBodyLaguerreParam A ℓ =
      (((A : ℝ) - 1) + (A : ℝ) * ((A : ℝ) - 1) * (ℓ + 1)) / 2 - 1 := rfl

theorem jastrowGaussianGroundState_def {A : ℕ} (ω ℓ : ℝ) (a : Equiv.Perm (Fin A))
    (x : Fin A → ℝ) :
    jastrowGaussianGroundState ω ℓ a x =
      Set.indicator (openWeylChamber a) (fun y =>
        chamberVandermonde a y ^ (ℓ + 1) *
          Real.exp (-(manyBodyOscScale A ω / 2) * relSqNorm y)) x := by
  simp only [jastrowGaussianGroundState]

theorem jastrowGaussianGroundState_of_mem {A : ℕ} (ω ℓ : ℝ) {a : Equiv.Perm (Fin A)}
    {x : Fin A → ℝ} (hx : x ∈ openWeylChamber a) :
    jastrowGaussianGroundState ω ℓ a x =
      chamberVandermonde a x ^ (ℓ + 1) *
        Real.exp (-(manyBodyOscScale A ω / 2) * relSqNorm x) := by
  simp only [jastrowGaussianGroundState, Set.indicator_of_mem hx]

theorem manyBodyRadialEigenfun_def {A : ℕ} (ω ℓ : ℝ) (a : Equiv.Perm (Fin A)) (k : ℕ)
    (x : Fin A → ℝ) :
    manyBodyRadialEigenfun ω ℓ a k x =
      jastrowGaussianGroundState ω ℓ a x *
        (Polynomial.genLaguerre ℝ (manyBodyLaguerreParam A ℓ) k).eval
          (manyBodyOscScale A ω * relSqNorm x) := by
  simp only [manyBodyRadialEigenfun]

theorem jastrowGaussianGroundState_eq_zero_of_notMem {A : ℕ} (ω ℓ : ℝ)
    {a : Equiv.Perm (Fin A)} {x : Fin A → ℝ} (hx : x ∉ openWeylChamber a) :
    jastrowGaussianGroundState ω ℓ a x = 0 :=
  Set.indicator_of_notMem hx _

theorem manyBodyRadialEigenfun_eq_zero_of_notMem {A : ℕ} (ω ℓ : ℝ)
    {a : Equiv.Perm (Fin A)} {k : ℕ} {x : Fin A → ℝ} (hx : x ∉ openWeylChamber a) :
    manyBodyRadialEigenfun ω ℓ a k x = 0 := by
  simp [manyBodyRadialEigenfun, jastrowGaussianGroundState_eq_zero_of_notMem ω ℓ hx]

theorem jastrowGaussianGroundState_pos_of_mem {A : ℕ} (ω ℓ : ℝ)
    {a : Equiv.Perm (Fin A)} {x : Fin A → ℝ} (hx : x ∈ openWeylChamber a) :
    0 < jastrowGaussianGroundState ω ℓ a x := by
  simp only [jastrowGaussianGroundState, Set.indicator_of_mem hx]
  exact mul_pos (Real.rpow_pos_of_pos (chamberVandermonde_pos hx) _) (Real.exp_pos _)

/-! ### 4. Coordinate Derivatives of `relSqNorm`, `chamberVandermonde`, and `Ψ_0^{(a)}` -/

private lemma hasDerivAt_finset_prod {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (f : ι → ℝ → ℝ) (f' : ι → ℝ) (x : ℝ)
    (hf : ∀ i ∈ s, HasDerivAt (f i) (f' i) x) :
    HasDerivAt (fun t => ∏ i ∈ s, f i t)
      (∑ i ∈ s, f' i * ∏ j ∈ s.erase i, f j x) x := by
  induction s using Finset.induction_on with
  | empty => simpa using hasDerivAt_const x (1 : ℝ)
  | @insert a s ha ih =>
    have hfa := hf a (Finset.mem_insert_self a s)
    have ihs := ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hfn : (fun t => ∏ i ∈ insert a s, f i t) = fun t => f a t * ∏ i ∈ s, f i t := by
      ext t; exact Finset.prod_insert ha
    rw [hfn, Finset.sum_insert ha, Finset.erase_insert ha]
    convert hfa.mul ihs using 1
    have hsum :
        (∑ i ∈ s, f' i * ∏ j ∈ (insert a s).erase i, f j x) =
          f a x * ∑ i ∈ s, f' i * ∏ j ∈ s.erase i, f j x := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hne : a ≠ i := fun h => ha (h ▸ hi)
      rw [Finset.erase_insert_of_ne hne, Finset.prod_insert (by simp [ha]),
        ← mul_assoc, mul_comm (f' i), mul_assoc]
    rw [hsum]

theorem relSqNorm_update_eq {A : ℕ} (hA : 1 ≤ A) (x : Fin A → ℝ) (m : Fin A) (t : ℝ) :
    relSqNorm (Function.update x m t) =
      (t ^ 2 + ∑ k ∈ Finset.univ.erase m, x k ^ 2) -
        (1 / (A : ℝ)) * (t + ∑ k ∈ Finset.univ.erase m, x k) ^ 2 := by
  rw [relSqNorm_eq_sub_mean_sq hA]
  have hsum_sq :
      ∑ k : Fin A, (Function.update x m t k) ^ 2 =
        t ^ 2 + ∑ k ∈ Finset.univ.erase m, x k ^ 2 := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ m), Function.update_self]
    congr 1; exact Finset.sum_congr rfl fun k hk => by simp [(Finset.mem_erase.mp hk).1]
  have hsum_lin :
      ∑ k : Fin A, Function.update x m t k = t + ∑ k ∈ Finset.univ.erase m, x k := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ m), Function.update_self]
    congr 1; exact Finset.sum_congr rfl fun k hk => by simp [(Finset.mem_erase.mp hk).1]
  rw [hsum_sq, hsum_lin]

theorem hasDerivAt_relSqNorm_at {A : ℕ} (hA : 1 ≤ A) (x : Fin A → ℝ) (m : Fin A) (t₀ : ℝ) :
    HasDerivAt (fun t => relSqNorm (Function.update x m t))
      (2 * (Function.update x m t₀ m - (∑ r : Fin A, Function.update x m t₀ r) / (A : ℝ)))
      t₀ := by
  have heq : (fun t => relSqNorm (Function.update x m t)) =
      fun t => (t ^ 2 + ∑ k ∈ Finset.univ.erase m, x k ^ 2) -
        (1 / (A : ℝ)) * (t + ∑ k ∈ Finset.univ.erase m, x k) ^ 2 :=
    funext (relSqNorm_update_eq hA x m)
  rw [heq]
  have hd1 : HasDerivAt (fun t => t ^ 2 + ∑ k ∈ Finset.univ.erase m, x k ^ 2) (2 * t₀) t₀ :=
    ((hasDerivAt_pow 2 t₀).add_const (∑ k ∈ Finset.univ.erase m, x k ^ 2)).congr_deriv (by ring)
  have hd2 : HasDerivAt
      (fun t => (1 / (A : ℝ)) * (t + ∑ k ∈ Finset.univ.erase m, x k) ^ 2)
      ((1 / (A : ℝ)) * (2 * (t₀ + ∑ k ∈ Finset.univ.erase m, x k))) t₀ := by
    have ha := (hasDerivAt_id t₀).add_const (∑ k ∈ Finset.univ.erase m, x k)
    exact ((ha.pow 2).const_mul (1 / (A : ℝ))).congr_deriv (by norm_num)
  refine (hd1.sub hd2).congr_deriv ?_
  have hsum_lin :
      ∑ r : Fin A, Function.update x m t₀ r = t₀ + ∑ k ∈ Finset.univ.erase m, x k := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ m), Function.update_self]
    congr 1; exact Finset.sum_congr rfl fun k hk => by simp [(Finset.mem_erase.mp hk).1]
  rw [Function.update_self, hsum_lin]; ring

theorem hasDerivAt_relSqNorm {A : ℕ} (hA : 1 ≤ A) (x : Fin A → ℝ) (m : Fin A) :
    HasDerivAt (fun t => relSqNorm (Function.update x m t))
      (2 * (x m - (∑ r : Fin A, x r) / (A : ℝ))) (x m) := by
  simpa only [Function.update_eq_self] using hasDerivAt_relSqNorm_at hA x m (x m)

theorem hasDerivAt_chamberVandermonde {A : ℕ} (a : Equiv.Perm (Fin A))
    {x : Fin A → ℝ} (hx : x ∈ openWeylChamber a) (m : Fin A) :
    HasDerivAt (fun t => chamberVandermonde a (Function.update x m t))
      (chamberVandermonde a x * ∑ j ∈ Finset.univ.erase m, (x m - x j)⁻¹) (x m) := by
  let p := a.symm m
  have hap : a p = m := a.apply_symm_apply m
  have hprod_eq : ∀ t : ℝ,
      chamberVandermonde a (Function.update x m t) =
        (∏ r ∈ Finset.univ.erase p, ∏ s ∈ (Finset.Ioi r).erase p, (x (a s) - x (a r))) *
          ((∏ s ∈ Finset.Ioi p, (x (a s) - t)) * (∏ r ∈ Finset.Iio p, (t - x (a r)))) := by
    intro t
    simp only [chamberVandermonde]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ p)]
    have hp_term :
        (∏ s ∈ Finset.Ioi p,
          (Function.update x m t (a s) - Function.update x m t (a p))) =
        ∏ s ∈ Finset.Ioi p, (x (a s) - t) := by
      refine Finset.prod_congr rfl fun s hs => ?_
      have hsp : a s ≠ m :=
        fun h => ne_of_gt (Finset.mem_Ioi.mp hs) (a.injective (h.trans hap.symm))
      simp only [hap, Function.update_self, Function.update_of_ne hsp]
    have hother :
        (∏ r ∈ Finset.univ.erase p, ∏ s ∈ Finset.Ioi r,
          (Function.update x m t (a s) - Function.update x m t (a r))) =
        (∏ r ∈ Finset.univ.erase p, ∏ s ∈ (Finset.Ioi r).erase p, (x (a s) - x (a r))) *
          ∏ r ∈ Finset.Iio p, (t - x (a r)) := by
      have hsplit : ∀ r ∈ Finset.univ.erase p,
          (∏ s ∈ Finset.Ioi r, (Function.update x m t (a s) - Function.update x m t (a r))) =
            (∏ s ∈ (Finset.Ioi r).erase p, (x (a s) - x (a r))) *
              (if p ∈ Finset.Ioi r then t - x (a r) else 1) := by
        intro r hr
        have hrp : a r ≠ m := fun h => (Finset.mem_erase.mp hr).1 (a.injective (h.trans hap.symm))
        split_ifs with hpr
        · rw [← Finset.mul_prod_erase (Finset.Ioi r) _ hpr, mul_comm]
          congr 1
          · refine Finset.prod_congr rfl fun s hs => ?_
            have hsp : a s ≠ m := fun h =>
              (Finset.mem_erase.mp hs).1 (a.injective (h.trans hap.symm))
            simp [hsp, hrp]
          · simp [hap, hrp]
        · rw [mul_one, Finset.erase_eq_of_notMem hpr]
          refine Finset.prod_congr rfl fun s hs => ?_
          have hsp : a s ≠ m := fun h => hpr (by rw [← a.injective (h.trans hap.symm)]; exact hs)
          simp [hsp, hrp]
      rw [Finset.prod_congr rfl hsplit, Finset.prod_mul_distrib]
      congr 1
      rw [← Finset.prod_filter]
      congr 1
      ext r
      simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_Ioi,
        Finset.mem_Iio]
      exact ⟨fun h => h.2, fun h => ⟨ne_of_lt h, h⟩⟩
    rw [hp_term, hother]; ring
  rw [funext hprod_eq]
  have hd1 : HasDerivAt (fun t => ∏ s ∈ Finset.Ioi p, (x (a s) - t))
      ((∏ s ∈ Finset.Ioi p, (x (a s) - x m)) * ∑ s ∈ Finset.Ioi p, (x m - x (a s))⁻¹) (x m) := by
    convert hasDerivAt_finset_prod (Finset.Ioi p) (fun s t => x (a s) - t) (fun _ => -1) (x m)
      (fun s _ => (hasDerivAt_id (x m)).const_sub (x (a s))) using 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s hs => ?_
    have hne : x (a s) - x m ≠ 0 := by
      have hlt := hx p s (Finset.mem_Ioi.mp hs); rw [hap] at hlt; linarith
    rw [← Finset.mul_prod_erase (Finset.Ioi p) (fun r => x (a r) - x m) hs,
      show (x m - x (a s))⁻¹ = -(x (a s) - x m)⁻¹ by rw [← neg_sub, inv_neg]]
    field_simp [hne]
  have hd2 : HasDerivAt (fun t => ∏ r ∈ Finset.Iio p, (t - x (a r)))
      ((∏ r ∈ Finset.Iio p, (x m - x (a r))) * ∑ r ∈ Finset.Iio p, (x m - x (a r))⁻¹) (x m) := by
    convert hasDerivAt_finset_prod (Finset.Iio p) (fun r t => t - x (a r)) (fun _ => 1) (x m)
      (fun r _ => (hasDerivAt_id (x m)).sub_const (x (a r))) using 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r hr => ?_
    have hne : x m - x (a r) ≠ 0 := by
      have hlt := hx r p (Finset.mem_Iio.mp hr); rw [hap] at hlt; linarith
    rw [← Finset.mul_prod_erase (Finset.Iio p) (fun s => x m - x (a s)) hr]
    field_simp [hne]
  have hd_prod := (hd1.mul hd2).const_mul
    (∏ r ∈ Finset.univ.erase p, ∏ s ∈ (Finset.Ioi r).erase p, (x (a s) - x (a r)))
  have hval : chamberVandermonde a x =
      (∏ r ∈ Finset.univ.erase p, ∏ s ∈ (Finset.Ioi r).erase p, (x (a s) - x (a r))) *
        ((∏ s ∈ Finset.Ioi p, (x (a s) - x m)) * (∏ r ∈ Finset.Iio p, (x m - x (a r)))) := by
    simpa [Function.update_eq_self] using hprod_eq (x m)
  have hsum_erase :
      (∑ s ∈ Finset.Ioi p, (x m - x (a s))⁻¹) + (∑ r ∈ Finset.Iio p, (x m - x (a r))⁻¹) =
        ∑ j ∈ Finset.univ.erase m, (x m - x j)⁻¹ := by
    have huniv : Finset.univ.erase p = Finset.Ioi p ∪ Finset.Iio p := by
      ext q
      simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union, Finset.mem_Ioi,
        Finset.mem_Iio]
      exact ⟨fun h => lt_or_gt_of_ne h.symm, fun h => h.elim ne_of_gt ne_of_lt⟩
    have hdisj : Disjoint (Finset.Ioi p) (Finset.Iio p) := by
      rw [Finset.disjoint_left]
      intro q h1 h2
      exact lt_asymm (Finset.mem_Ioi.mp h1) (Finset.mem_Iio.mp h2)
    rw [← Finset.sum_union hdisj, ← huniv]
    refine Finset.sum_nbij (fun q => a q)
      (fun q hq => by
        simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hq ⊢
        exact fun h => hq (a.injective (h.trans hap.symm)))
      (fun _ _ _ _ h => a.injective h)
      (fun j hj => ⟨a.symm j, by
        simp only [Finset.mem_coe, Finset.mem_erase, Finset.mem_univ, and_true] at hj ⊢
        exact fun h => hj (by rw [← a.apply_symm_apply j, h, hap]), a.apply_symm_apply j⟩)
      (fun _ _ => rfl)
  convert hd_prod using 1
  rw [hval, ← hsum_erase]; ring

theorem mem_nhds_update_openWeylChamber {A : ℕ} (a : Equiv.Perm (Fin A))
    {x : Fin A → ℝ} (hx : x ∈ openWeylChamber a) (m : Fin A) :
    {t : ℝ | Function.update x m t ∈ openWeylChamber a} ∈ nhds (x m) := by
  have hcont : Continuous (fun t : ℝ => Function.update x m t) := by
    rw [continuous_pi_iff]
    intro k
    by_cases hk : k = m
    · subst hk; simp only [Function.update_self]; exact continuous_id
    · simp [hk, continuous_const]
  have hnhds : openWeylChamber a ∈ nhds (Function.update x m (x m)) := by
    simpa [Function.update_eq_self] using (isOpen_openWeylChamber a).mem_nhds hx
  exact hcont.continuousAt hnhds

theorem hasDerivAt_jastrowGround {A : ℕ} (hA : 1 ≤ A) (ω ℓ : ℝ) (a : Equiv.Perm (Fin A))
    {y : Fin A → ℝ} (hy : y ∈ openWeylChamber a) (m : Fin A) :
    HasDerivAt (fun t => jastrowGaussianGroundState ω ℓ a (Function.update y m t))
      (((ℓ + 1) * (∑ j ∈ Finset.univ.erase m, (y m - y j)⁻¹) -
          manyBodyOscScale A ω * (y m - (∑ r : Fin A, y r) / (A : ℝ))) *
        jastrowGaussianGroundState ω ℓ a y) (y m) := by
  let β := manyBodyOscScale A ω
  have hev : (fun t => jastrowGaussianGroundState ω ℓ a (Function.update y m t)) =ᶠ[nhds (y m)]
      fun t => chamberVandermonde a (Function.update y m t) ^ (ℓ + 1) *
        Real.exp (-(β / 2) * relSqNorm (Function.update y m t)) := by
    filter_upwards [mem_nhds_update_openWeylChamber a hy m] with t ht
    simp only [jastrowGaussianGroundState, Set.indicator_of_mem ht, β]
  refine HasDerivAt.congr_of_eventuallyEq ?_ hev
  have hV_pos : 0 < chamberVandermonde a y := chamberVandermonde_pos hy
  have hV_upd : chamberVandermonde a (Function.update y m (y m)) ≠ 0 := by
    rw [Function.update_eq_self]; exact ne_of_gt hV_pos
  have hpow : HasDerivAt (fun t => chamberVandermonde a (Function.update y m t) ^ (ℓ + 1))
      ((ℓ + 1) * chamberVandermonde a y ^ ((ℓ + 1) - 1) *
        (chamberVandermonde a y * ∑ j ∈ Finset.univ.erase m, (y m - y j)⁻¹)) (y m) := by
    convert (hasDerivAt_chamberVandermonde a hy m).rpow_const (p := ℓ + 1) (Or.inl hV_upd) using 1
    simp only [Function.update_eq_self, add_sub_cancel_right]; ring
  have hexp_arg : HasDerivAt (fun t => -(β / 2) * relSqNorm (Function.update y m t))
      (-(β * (y m - (∑ r : Fin A, y r) / (A : ℝ)))) (y m) := by
    convert (hasDerivAt_relSqNorm hA y m).const_mul (-(β / 2)) using 1
    ring
  have hg_eq : jastrowGaussianGroundState ω ℓ a y =
      chamberVandermonde a y ^ (ℓ + 1) * Real.exp (-(β / 2) * relSqNorm y) := by
    simp [jastrowGaussianGroundState, Set.indicator_of_mem hy, β]
  have hrpow_id : chamberVandermonde a y ^ ((ℓ + 1) - 1) * chamberVandermonde a y =
      chamberVandermonde a y ^ (ℓ + 1) := by
    rw [← Real.rpow_add_one (ne_of_gt hV_pos)]; ring_nf
  convert hpow.mul hexp_arg.exp using 1
  simp only [Function.update_eq_self, hg_eq]
  calc
    ((ℓ + 1) * ∑ j ∈ Finset.univ.erase m, (y m - y j)⁻¹ -
          β * (y m - (∑ r : Fin A, y r) / (A : ℝ))) *
        (chamberVandermonde a y ^ (ℓ + 1) * Real.exp (-(β / 2) * relSqNorm y))
      = (ℓ + 1) * (chamberVandermonde a y ^ ((ℓ + 1) - 1) * chamberVandermonde a y) *
          (∑ j ∈ Finset.univ.erase m, (y m - y j)⁻¹) *
          Real.exp (-(β / 2) * relSqNorm y) +
        chamberVandermonde a y ^ (ℓ + 1) *
          (Real.exp (-(β / 2) * relSqNorm y) *
            -(β * (y m - (∑ r : Fin A, y r) / (A : ℝ)))) := by
        rw [hrpow_id]; ring
    _ = (ℓ + 1) * chamberVandermonde a y ^ ((ℓ + 1) - 1) *
          (chamberVandermonde a y * ∑ j ∈ Finset.univ.erase m, (y m - y j)⁻¹) *
          Real.exp (-(β / 2) * relSqNorm y) +
        chamberVandermonde a y ^ (ℓ + 1) *
          (Real.exp (-(β / 2) * relSqNorm y) *
            -(β * (y m - (∑ r : Fin A, y r) / (A : ℝ)))) := by
        ring

end Papers.arxiv_2312_13667
