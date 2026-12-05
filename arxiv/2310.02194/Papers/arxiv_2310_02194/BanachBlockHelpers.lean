module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vakhtang Tsagareishvili, Giorgi Tutberidze,
   Giorgi Cagareishvili, "Unconditional convergence of general Fourier series",
   arXiv:2310.02194v2, https://arxiv.org/abs/2310.02194v2. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.PosDef
public import Papers.arxiv_2310_02194.Defs
public import Papers.arxiv_2310_02194.BanachKernelBounds

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.ConjSqrt
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Nat.Log
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Single-Block Schur-Complement and Pointwise Amplitude Helpers

This module provides auxiliary matrix positive-semidefiniteness, discrete Hilbert column-sum lower
bounds, localized high-frequency Haar family construction, and pointwise partial-sum amplification
lemmas used in `BanachSingleBlock.lean`.

## Main declarations

* `Papers.«arxiv-2310.02194».schur_complement_posSemidef`: positive semidefiniteness of the Schur
  complement `I - J - B Bᵀ` for the `1/32`-scaled discrete Hilbert matrix `B`.
* `Papers.«arxiv-2310.02194».hilbert_col_sum_ge`: logarithmic lower bound on initial column sums of
  the discrete Hilbert matrix.
* `Papers.«arxiv-2310.02194».single_banach_pointwise`: pointwise partial-sum lower bound on good
  dyadic cells outside the exceptional set `G_err`.
* `Papers.«arxiv-2310.02194».single_banach_z_family`: localized high-frequency orthonormal Haar
  family orthogonal to `f` and `haarSpan (L + 1)` with lower-bounded amplitude on an active half.
-/

public section

namespace Papers.arxiv_2310_02194

open MeasureTheory Set Filter
open scoped NNReal ENNReal Matrix MatrixOrder

private lemma nat_log_two_pow_add {p r : ℕ} (hr : r < 2 ^ p) : Nat.log 2 (2 ^ p + r) = p := by
  have hk0 : 2 ^ p + r ≠ 0 := by positivity
  refine le_antisymm ?_ (Nat.le_log_of_pow_le (by norm_num) (Nat.le_add_right _ _))
  by_contra hgt; push Not at hgt
  have h1 := Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) (by omega : p + 1 ≤ Nat.log 2 (2 ^ p + r))
  have h2 := Nat.pow_log_le_self 2 hk0
  rw [pow_succ'] at h1; omega

private lemma stepIntervalFun_eq_zero_of_not {a b c x : ℝ} (hx : ¬(a ≤ x ∧ x < b)) :
    stepIntervalFun a b c x = 0 := by
  rw [stepIntervalFun_def]; exact ite_eq_right hx

/-- Positive semidefiniteness of `I - J - B Bᵀ` for the `1/32`-scaled Hilbert matrix `B`. -/
lemma schur_complement_posSemidef (N : ℕ) (hN : 0 < N) {δ : ℝ}
    (hδ_pos : 0 < δ) (hδ_le : δ ≤ 1 / 8) :
    let B : Matrix (Fin N) (Fin N) ℝ :=
      Matrix.of fun i j ↦ (1 / 32 : ℝ) / ((j.val : ℝ) - (i.val : ℝ) + 1 / 2)
    let J : Matrix (Fin N) (Fin N) ℝ := Matrix.of fun _ _ ↦ δ ^ 2 / (N : ℝ)
    (1 - J - B * Matrix.transpose B).PosSemidef := by
  intro B J
  refine ⟨?_, fun x ↦ ?_⟩
  · ext i j
    simp [Matrix.sub_apply, Matrix.one_apply, Matrix.mul_apply, Matrix.transpose_apply, J,
      eq_comm, mul_comm]
  · have hquad :
        x.sum (fun i xi ↦ x.sum fun j xj ↦ star xi * (1 - J - B * Matrix.transpose B) i j * xj) =
        ∑ i : Fin N, ∑ j : Fin N, x i * (1 - J - B * Matrix.transpose B) i j * x j := by
      simp [Finsupp.sum_fintype]
    rw [hquad]
    simp only [Matrix.sub_apply, Matrix.one_apply, Matrix.mul_apply,
      Matrix.transpose_apply, B, J, Matrix.of_apply]
    have hquad_rew : ∑ i : Fin N, ∑ j : Fin N,
        x i * ((if i = j then 1 else 0) - δ ^ 2 / (N : ℝ) -
          ∑ r : Fin N, ((1 / 32 : ℝ) / ((r.val : ℝ) - (i.val : ℝ) + 1 / 2)) *
            ((1 / 32 : ℝ) / ((r.val : ℝ) - (j.val : ℝ) + 1 / 2))) *
        x j = (∑ i : Fin N, x i ^ 2) - (δ ^ 2 / (N : ℝ)) * (∑ i : Fin N, x i) ^ 2 -
          ∑ r : Fin N, (∑ i : Fin N,
            ((1 / 32 : ℝ) / ((r.val : ℝ) - (i.val : ℝ) + 1 / 2)) * x i) ^ 2 := by
      simp only [mul_sub, sub_mul, mul_ite, ite_mul, mul_one, mul_zero, zero_mul]
      simp only [Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      have h1 : ∑ i : Fin N, x i * x i = ∑ i : Fin N, x i ^ 2 :=
        Finset.sum_congr rfl fun i _ ↦ (sq (x i)).symm
      have h2 : ∑ i : Fin N, ∑ j : Fin N, x i * (δ ^ 2 / (N : ℝ)) * x j =
          (δ ^ 2 / (N : ℝ)) * (∑ i : Fin N, x i) ^ 2 := by
        simp only [sq, Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
      have h3 : ∑ i : Fin N, ∑ j : Fin N,
          x i * (∑ r : Fin N, ((1 / 32 : ℝ) / ((r.val : ℝ) - (i.val : ℝ) + 1 / 2)) *
            ((1 / 32 : ℝ) / ((r.val : ℝ) - (j.val : ℝ) + 1 / 2))) * x j =
          ∑ r : Fin N, (∑ i : Fin N,
            ((1 / 32 : ℝ) / ((r.val : ℝ) - (i.val : ℝ) + 1 / 2)) * x i) ^ 2 := by
        simp_rw [sq, Finset.sum_mul_sum]
        simp only [Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm, Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
          Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [h1, h2, h3]
    have hcs : (∑ i : Fin N, x i) ^ 2 ≤ (N : ℝ) * ∑ i : Fin N, x i ^ 2 := by
      have hnn : 0 ≤ ∑ i : Fin N, ∑ j : Fin N, (x i - x j) ^ 2 :=
        Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg _
      have hexp : ∑ i : Fin N, ∑ j : Fin N, (x i - x j) ^ 2 =
          2 * ((N : ℝ) * ∑ i : Fin N, x i ^ 2 - (∑ i : Fin N, x i) ^ 2) := by
        simp only [sub_sq]
        simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib,
          Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          ← Finset.mul_sum, ← Finset.sum_mul, sq]
        ring
      linarith
    have hJ_le :
        (δ ^ 2 / (N : ℝ)) * (∑ i : Fin N, x i) ^ 2 ≤ (1 / 64 : ℝ) * ∑ i : Fin N, x i ^ 2 := by
      calc (δ ^ 2 / (N : ℝ)) * (∑ i : Fin N, x i) ^ 2
          ≤ (δ ^ 2 / (N : ℝ)) * ((N : ℝ) * ∑ i : Fin N, x i ^ 2) :=
            mul_le_mul_of_nonneg_left hcs (by positivity)
        _ = δ ^ 2 * ∑ i : Fin N, x i ^ 2 := by rw [← mul_assoc, div_mul_cancel₀ _ (by positivity)]
        _ ≤ (1 / 64 : ℝ) * ∑ i : Fin N, x i ^ 2 := by gcongr; nlinarith
    have hB_le :
        ∑ r : Fin N, (∑ i : Fin N,
          ((1 / 32 : ℝ) / ((r.val : ℝ) - (i.val : ℝ) + 1 / 2)) * x i) ^ 2 ≤
          (1 / 2 : ℝ) * ∑ i : Fin N, x i ^ 2 := by
      have hB_scale : ∑ r : Fin N, (∑ i : Fin N,
          ((1 / 32 : ℝ) / ((r.val : ℝ) - (i.val : ℝ) + 1 / 2)) * x i) ^ 2 =
          (1 / 4 : ℝ) * ∑ r : Fin N,
            (∑ i : Fin N, ((1 / 16 : ℝ) / ((r.val : ℝ) - (i.val : ℝ) + 1 / 2)) * x i) ^ 2 := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ ↦ ?_
        have hin : ∑ i : Fin N, ((1 / 32 : ℝ) / ((r.val : ℝ) - (i.val : ℝ) + 1 / 2)) * x i =
            (1 / 2 : ℝ) * ∑ i : Fin N,
              ((1 / 16 : ℝ) / ((r.val : ℝ) - (i.val : ℝ) + 1 / 2)) * x i := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
        rw [hin]; ring
      have h1 :=
        mul_le_mul_of_nonneg_left (hilbert_mat_op_bound N x) (by norm_num : (0 : ℝ) ≤ 1 / 4)
      have hnn := Finset.sum_nonneg (s := Finset.univ) fun i _ ↦ sq_nonneg (x i)
      linarith
    rw [hquad_rew]
    linarith [Finset.sum_nonneg (s := Finset.univ) fun i _ ↦ sq_nonneg (x i)]

/-- Logarithmic lower bound on initial column sums of the `1/32`-scaled Hilbert matrix. -/
lemma hilbert_col_sum_ge (N : ℕ) (j₀ : Fin N) {M : ℕ} (hM : 1 ≤ M)
    (hMj : M ≤ j₀.val + 1) :
    (1 / 32 : ℝ) * Real.log (M : ℝ) ≤
      ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ j.val ≤ j₀.val),
        (1 / 32 : ℝ) / ((j₀.val : ℝ) - (j.val : ℝ) + 1 / 2) := by
  have hharm : ∀ k : ℕ, Real.log ((k + 1 : ℕ) : ℝ) ≤
      ∑ r ∈ Finset.range k, (1 : ℝ) / ((r + 1 : ℕ) : ℝ) := by
    intro k; induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ]
      have hlog_step : Real.log ((k + 1 + 1 : ℕ) : ℝ) - Real.log ((k + 1 : ℕ) : ℝ) ≤
          (1 : ℝ) / ((k + 1 : ℕ) : ℝ) := by
        have h1 : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
        have h2 : (0 : ℝ) < ((k + 1 + 1 : ℕ) : ℝ) := by positivity
        rw [← Real.log_div h2.ne' h1.ne']
        have hle := Real.log_le_sub_one_of_pos (div_pos h2 h1)
        have hsub :
            ((k + 1 + 1 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ) - 1 = (1 : ℝ) / ((k + 1 : ℕ) : ℝ) := by
          push_cast; field_simp; ring
        rwa [hsub] at hle
      linarith
  have hrew_B : ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ j.val ≤ j₀.val),
      (1 / 32 : ℝ) / ((j₀.val : ℝ) - (j.val : ℝ) + 1 / 2) =
      (1 / 32 : ℝ) * ∑ r ∈ Finset.range (j₀.val + 1), (1 : ℝ) / ((r : ℝ) + 1 / 2) := by
    have hidx : Finset.univ.filter (fun j : Fin N ↦ j.val ≤ j₀.val) =
        (Finset.range (j₀.val + 1)).attach.image fun t ↦
          ⟨j₀.val - t.1, by have := Finset.mem_range.mp t.2; omega⟩ := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
        Finset.mem_attach, Finset.mem_range, Subtype.exists, Fin.ext_iff]
      exact ⟨fun h ↦ ⟨j₀.val - j.val, by have := j.isLt; have := j₀.isLt; omega, by omega⟩,
        fun ⟨t, ht, heq⟩ ↦ by omega⟩
    rw [hidx, Finset.sum_image (fun a _ b _ h ↦ by
      have := congrArg Fin.val h; dsimp at this
      have := Finset.mem_range.mp a.2; have := Finset.mem_range.mp b.2
      exact Subtype.ext (by omega)),
      Finset.mul_sum, ← Finset.sum_attach (Finset.range (j₀.val + 1))
        (fun r ↦ (1 / 32 : ℝ) * ((1 : ℝ) / ((r : ℝ) + 1 / 2)))]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    have ht := Finset.mem_range.mp t.2; rw [div_eq_mul_one_div]; congr 2
    rw [Nat.cast_sub (by omega)]; ring
  rw [hrew_B]
  have hrange_le : ∑ r ∈ Finset.range j₀.val, (1 : ℝ) / ((r + 1 : ℕ) : ℝ) ≤
      ∑ r ∈ Finset.range (j₀.val + 1), (1 : ℝ) / ((r + 1 : ℕ) : ℝ) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.le_succ _))
      (fun _ _ _ ↦ by positivity)
  have hterm_le : ∑ r ∈ Finset.range (j₀.val + 1), (1 : ℝ) / ((r + 1 : ℕ) : ℝ) ≤
      ∑ r ∈ Finset.range (j₀.val + 1), (1 : ℝ) / ((r : ℝ) + 1 / 2) :=
    Finset.sum_le_sum fun r _ ↦ one_div_le_one_div_of_le (by positivity) (by push_cast; linarith)
  have hlog_ge : Real.log (M : ℝ) ≤ Real.log ((j₀.val + 1 : ℕ) : ℝ) :=
    Real.log_le_log (by positivity) (Nat.cast_le.mpr hMj)
  have hlog_nn : 0 ≤ Real.log (M : ℝ) := Real.log_nonneg (Nat.one_le_cast.mpr hM)
  linarith [hharm j₀.val]

private lemma single_banach_pointwise_bound {f g û₀ : L2Unit} (hg_le_f : ‖g‖ ≤ ‖f‖)
    (hû₀_norm : ‖û₀‖ = 1) (d L N M2 R₀ K_err : ℕ)
    (hN_pos : 0 < N) (hN_def : N = 2 ^ L) (hM2_eq : M2 = 2 * N)
    (hR₀_le_L : R₀ ≤ L) (hL_pos : 0 < L)
    (v : Fin d → L2Unit) (ψ : Fin N → L2Unit) (zk₀ : L2Unit)
    (M δ cMin : ℝ) (hδ_pos : 0 < δ) (hδ_le : δ ≤ 1 / 8) (hcMin_pos : 0 < cMin)
    (hR₀_amp : |M| + (K_err : ℝ) + δ * ‖f‖ * (K_err : ℝ) ≤
      (cMin * Real.sqrt 2 / 64) * Real.log ((2 ^ (R₀ - 1) : ℕ) : ℝ))
    (B : Matrix (Fin N) (Fin N) ℝ)
    (hB_def : ∀ i j : Fin N, B i j = (1 / 32 : ℝ) / ((j.val : ℝ) - (i.val : ℝ) + 1 / 2))
    (hf_ψ : ∀ j : Fin N, inner ℝ f (ψ j) = (δ / Real.sqrt (N : ℝ)) * inner ℝ g û₀)
    (hgu_ge : cMin ≤ δ * inner ℝ g û₀)
    (j₀ : Fin N) (hj₀_lo : N / 2 ≤ j₀.val) (x : ℝ)
    (hx_Sd : |∑ i : Fin d, inner ℝ f (v i) * (v i : ℝ → ℝ) x| ≤ (K_err : ℝ))
    (hx_u0 : |(û₀ : ℝ → ℝ) x| ≤ (K_err : ℝ))
    (hz'_k₀ : Real.sqrt (M2 : ℝ) ≤ |(zk₀ : ℝ → ℝ) x|)
    (hψ_at_x : ∀ j : Fin N, (ψ j : ℝ → ℝ) x =
      (δ / Real.sqrt (N : ℝ)) * (û₀ : ℝ → ℝ) x + B j j₀ * (zk₀ : ℝ → ℝ) x) :
    M ≤ |∑ i ∈ Finset.univ.filter (fun i : Fin (d + N) ↦ i.val < d + j₀.val + 1),
      inner ℝ f (Fin.append v ψ i) * ((Fin.append v ψ i : L2Unit) : ℝ → ℝ) x| := by
  have hsplit_idx : Finset.univ.filter (fun i : Fin (d + N) ↦ i.val < d + j₀.val + 1) =
      (Finset.univ.image (Fin.castAdd N)) ∪
        ((Finset.univ.filter fun j : Fin N ↦ j.val ≤ j₀.val).image (Fin.natAdd d)) := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
      Finset.mem_image]
    refine Fin.addCases (fun a ↦ ?_) (fun j ↦ ?_) i
    · simp only [Fin.val_castAdd]; exact ⟨fun _ ↦ Or.inl ⟨a, rfl⟩, fun _ ↦ by omega⟩
    · simp only [Fin.val_natAdd]; constructor
      · intro h; right; exact ⟨j, by omega, rfl⟩
      · rintro (⟨a, ha⟩ | ⟨j', hj', heq⟩)
        · have := congrArg Fin.val ha; dsimp at this; omega
        · have := congrArg Fin.val heq; dsimp at this; omega
  have hdisj_idx : Disjoint (Finset.univ.image (Fin.castAdd N) : Finset (Fin (d + N)))
      ((Finset.univ.filter fun j : Fin N ↦ j.val ≤ j₀.val).image (Fin.natAdd d)) := by
    rw [Finset.disjoint_left]; rintro _ h1 h2
    rcases Finset.mem_image.mp h1 with ⟨a, _, rfl⟩
    rcases Finset.mem_image.mp h2 with ⟨j, _, heq⟩
    have := congrArg Fin.val heq; dsimp at this; omega
  rw [hsplit_idx, Finset.sum_union hdisj_idx,
    Finset.sum_image (fun a _ b _ h ↦
      Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)),
    Finset.sum_image (fun a _ b _ h ↦
      Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))]
  have hsum_d :
      ∑ a : Fin d, inner ℝ f (Fin.append v ψ (Fin.castAdd N a)) *
        ((Fin.append v ψ (Fin.castAdd N a) : L2Unit) : ℝ → ℝ) x =
      ∑ i : Fin d, inner ℝ f (v i) * (v i : ℝ → ℝ) x :=
    Finset.sum_congr rfl fun a _ ↦ by simp
  let α : ℝ := (δ / Real.sqrt (N : ℝ)) * inner ℝ g û₀
  have hsum_tail : ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ j.val ≤ j₀.val),
      inner ℝ f (Fin.append v ψ (Fin.natAdd d j)) *
        ((Fin.append v ψ (Fin.natAdd d j) : L2Unit) : ℝ → ℝ) x =
      (((j₀.val + 1 : ℕ) : ℝ) * α * (δ / Real.sqrt (N : ℝ)) * (û₀ : ℝ → ℝ) x) +
        (α * (∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ j.val ≤ j₀.val), B j j₀) *
          (zk₀ : ℝ → ℝ) x) := by
    have hcard_le : (Finset.univ.filter (fun j : Fin N ↦ j.val ≤ j₀.val)).card = j₀.val + 1 := by
      have : Finset.univ.filter (fun j : Fin N ↦ j.val ≤ j₀.val) =
          (Finset.range (j₀.val + 1)).attach.image fun t ↦
            ⟨t.1, by have := Finset.mem_range.mp t.2; omega⟩ := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
          Finset.mem_attach, Fin.ext_iff]
        exact ⟨fun h ↦ ⟨⟨j.val, Finset.mem_range.mpr (by omega)⟩, rfl⟩,
          fun ⟨t, heq⟩ ↦ by have := Finset.mem_range.mp t.2; omega⟩
      rw [this, Finset.card_image_of_injective _ (fun a b h ↦ Subtype.ext (Fin.mk.inj h)),
        Finset.card_attach, Finset.card_range]
    simp only [Fin.append_right, hf_ψ, hψ_at_x]; dsimp [α]
    simp_rw [mul_add, Finset.sum_add_distrib, Finset.sum_const, hcard_le, nsmul_eq_mul,
      ← Finset.mul_sum, ← Finset.sum_mul]
    ring
  rw [hsum_d, hsum_tail]
  have hN_rpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
  have hdrift_le : |((j₀.val + 1 : ℕ) : ℝ) * α * (δ / Real.sqrt (N : ℝ)) * (û₀ : ℝ → ℝ) x| ≤
      δ * ‖f‖ * (K_err : ℝ) := by
    have hgu_le : |inner ℝ g û₀| ≤ ‖f‖ := by
      have h1 : |inner ℝ g û₀| ≤ ‖g‖ := by simpa [hû₀_norm] using abs_real_inner_le_norm g û₀
      exact h1.trans hg_le_f
    have hj_le_N : ((j₀.val + 1 : ℕ) : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr (by omega)
    have hα_abs : |α| = (δ / Real.sqrt (N : ℝ)) * |inner ℝ g û₀| := by
      dsimp [α]; rw [abs_mul, abs_of_pos (show 0 < δ / Real.sqrt (N : ℝ) by positivity)]
    rw [abs_mul, abs_mul, abs_mul, Nat.abs_cast, hα_abs,
      abs_of_pos (show 0 < δ / Real.sqrt (N : ℝ) by positivity)]
    have hsqN :
        ((j₀.val + 1 : ℕ) : ℝ) * ((δ / Real.sqrt (N : ℝ)) * (δ / Real.sqrt (N : ℝ))) ≤ δ := by
      rw [div_mul_div_comm, ← sq, ← sq, Real.sq_sqrt (by positivity), ← mul_div_assoc]
      calc ((j₀.val + 1 : ℕ) : ℝ) * δ ^ 2 / (N : ℝ) ≤ (N : ℝ) * δ ^ 2 / (N : ℝ) := by gcongr
        _ = δ ^ 2 := mul_div_cancel_left₀ _ (by positivity)
        _ ≤ δ := by nlinarith
    calc ((j₀.val + 1 : ℕ) : ℝ) * ((δ / Real.sqrt (N : ℝ)) * |inner ℝ g û₀|) *
          (δ / Real.sqrt (N : ℝ)) * |(û₀ : ℝ → ℝ) x|
        = (((j₀.val + 1 : ℕ) : ℝ) * ((δ / Real.sqrt (N : ℝ)) * (δ / Real.sqrt (N : ℝ)))) *
            |inner ℝ g û₀| * |(û₀ : ℝ → ℝ) x| := by ring
      _ ≤ δ * ‖f‖ * (K_err : ℝ) := by gcongr
  have hB_sum_ge : (1 / 32 : ℝ) * Real.log ((2 ^ (R₀ - 1) : ℕ) : ℝ) ≤
      ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ j.val ≤ j₀.val), B j j₀ := by
    have hpow_le : 2 ^ (R₀ - 1) ≤ N / 2 := by
      have hL1 : R₀ - 1 ≤ L - 1 := by omega
      have hNdiv : N / 2 = 2 ^ (L - 1) := by
        rw [hN_def]; cases L with | zero => omega | succ L' => simp [pow_succ']
      rw [hNdiv]; exact Nat.pow_le_pow_right (by norm_num) hL1
    have hB_eq : ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ j.val ≤ j₀.val), B j j₀ =
        ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ j.val ≤ j₀.val),
          (1 / 32 : ℝ) / ((j₀.val : ℝ) - (j.val : ℝ) + 1 / 2) :=
      Finset.sum_congr rfl fun j _ ↦ hB_def j j₀
    rw [hB_eq]
    exact hilbert_col_sum_ge N j₀ Nat.one_le_two_pow
      (hpow_le.trans (hj₀_lo.trans (Nat.le_succ _)))
  have hmain_ge : (cMin * Real.sqrt 2 / 32) * Real.log ((2 ^ (R₀ - 1) : ℕ) : ℝ) ≤
      |α * (∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ j.val ≤ j₀.val), B j j₀) *
        (zk₀ : ℝ → ℝ) x| := by
    have hα_ge : cMin / Real.sqrt (N : ℝ) ≤ α := by
      dsimp [α]; rw [div_mul_eq_mul_div]; gcongr
    have hα_pos : 0 < α :=
      lt_of_lt_of_le (div_pos hcMin_pos (Real.sqrt_pos.mpr hN_rpos)) hα_ge
    have hB_nn : 0 ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ j.val ≤ j₀.val), B j j₀ := by
      refine Finset.sum_nonneg fun j hj ↦ ?_
      have hjle : (j.val : ℝ) ≤ (j₀.val : ℝ) :=
        Nat.cast_le.mpr (Finset.mem_filter.mp hj).2
      rw [hB_def]; positivity
    rw [abs_mul, abs_mul, abs_of_pos hα_pos, abs_of_nonneg hB_nn]
    have hM2_sqrt : Real.sqrt 2 * Real.sqrt (N : ℝ) = Real.sqrt (M2 : ℝ) := by
      rw [← Real.sqrt_mul zero_le_two]; congr 1; exact_mod_cast hM2_eq.symm
    calc (cMin * Real.sqrt 2 / 32) * Real.log ((2 ^ (R₀ - 1) : ℕ) : ℝ)
        = ((cMin / Real.sqrt (N : ℝ)) * (Real.sqrt 2 * Real.sqrt (N : ℝ))) *
            ((1 / 32 : ℝ) * Real.log ((2 ^ (R₀ - 1) : ℕ) : ℝ)) := by field_simp
      _ ≤ (α * Real.sqrt (M2 : ℝ)) *
            (∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ j.val ≤ j₀.val), B j j₀) := by
          rw [hM2_sqrt]
          exact mul_le_mul (mul_le_mul_of_nonneg_right hα_ge (Real.sqrt_nonneg _)) hB_sum_ge
            (by positivity) (mul_nonneg hα_pos.le (Real.sqrt_nonneg _))
      _ ≤ (α * |(zk₀ : ℝ → ℝ) x|) *
            (∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ j.val ≤ j₀.val), B j j₀) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hz'_k₀ hα_pos.le) hB_nn
      _ = α * (∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ j.val ≤ j₀.val), B j j₀) *
            |(zk₀ : ℝ → ℝ) x| := by ring
  generalize (∑ i : Fin d, inner ℝ f (v i) * (v i : ℝ → ℝ) x) = S₀ at hx_Sd ⊢
  generalize (((j₀.val + 1 : ℕ) : ℝ) * α * (δ / Real.sqrt (N : ℝ)) * (û₀ : ℝ → ℝ) x) = D₀
    at hdrift_le ⊢
  generalize (α * (∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ j.val ≤ j₀.val), B j j₀) *
    (zk₀ : ℝ → ℝ) x) = M₀ at hmain_ge ⊢
  have htri : |M₀| - |S₀| - |D₀| ≤ |S₀ + (D₀ + M₀)| := by
    have h1 := abs_sub_abs_le_abs_sub M₀ (-S₀ - D₀)
    have h2 : |-S₀ - D₀| ≤ |S₀| + |D₀| := by
      simpa [sub_eq_add_neg] using abs_add_le (-S₀) (-D₀)
    have h3 : M₀ - (-S₀ - D₀) = S₀ + (D₀ + M₀) := by ring
    rw [h3] at h1; linarith
  have hlog_nn : 0 ≤ Real.log ((2 ^ (R₀ - 1) : ℕ) : ℝ) :=
    Real.log_nonneg (by exact_mod_cast Nat.one_le_two_pow)
  have hamp_half : (cMin * Real.sqrt 2 / 64) * Real.log ((2 ^ (R₀ - 1) : ℕ) : ℝ) ≤
      (cMin * Real.sqrt 2 / 32) * Real.log ((2 ^ (R₀ - 1) : ℕ) : ℝ) :=
    mul_le_mul_of_nonneg_right (by linarith [show 0 ≤ cMin * Real.sqrt 2 by positivity]) hlog_nn
  rcases abs_cases M with ⟨hM, _⟩ | ⟨hM, _⟩ <;> linarith

/-- Pointwise partial-sum lower bound on newly covered good dyadic cells outside `G_err`. -/
lemma single_banach_pointwise {f g û₀ : L2Unit} (hg_le_f : ‖g‖ ≤ ‖f‖)
    (hû₀_norm : ‖û₀‖ = 1) (d lvl L N M2 Q_sub R₀ K_err : ℕ)
    (hN_pos : 0 < N) (hN_def : N = 2 ^ L) (hM2_eq : M2 = 2 * N) (hM2_def : M2 = 2 ^ (L + 1))
    (h2_lvl'_nat : 2 ^ (L + 3) = 2 ^ lvl * (4 * Q_sub))
    (hQ_pos : 0 < Q_sub) (hR₀_le_L : R₀ ≤ L) (hL_pos : 0 < L)
    (v : Fin d → L2Unit) (Bad : Finset (Fin (2 ^ lvl)))
    (M δ cMin : ℝ) (hδ_pos : 0 < δ) (hδ_le : δ ≤ 1 / 8) (hcMin_pos : 0 < cMin)
    (hR₀_amp : |M| + (K_err : ℝ) + δ * ‖f‖ * (K_err : ℝ) ≤
      (cMin * Real.sqrt 2 / 64) * Real.log ((2 ^ (R₀ - 1) : ℕ) : ℝ))
    (B C : Matrix (Fin N) (Fin N) ℝ)
    (hB_def : ∀ i j : Fin N, B i j = (1 / 32 : ℝ) / ((j.val : ℝ) - (i.val : ℝ) + 1 / 2))
    (A : Finset (Fin M2)) (hA_good : ∀ k ∈ A, N / 2 ≤ k.val ∧ k.val < N)
    (σ_bad : Fin M2 ≃ Fin M2) (activeHalf : Fin M2 → Fin 2)
    (z' : Fin M2 → L2Unit) (zRaw' : Fin M2 → ℝ → ℝ)
    (hz'_act : ∀ k : Fin M2, ∀ x : ℝ,
      ((2 * (σ_bad k).val + (activeHalf (σ_bad k)).val : ℕ) : ℝ) / ((2 ^ (L + 2) : ℕ) : ℝ) < x →
      x < ((2 * (σ_bad k).val + (activeHalf (σ_bad k)).val + 1 : ℕ) : ℝ) /
        ((2 ^ (L + 2) : ℕ) : ℝ) →
      Real.sqrt (M2 : ℝ) ≤ |zRaw' k x|)
    (hz'_zero : ∀ k : Fin M2, ∀ x : ℝ,
      (x < ((σ_bad k).val : ℝ) / (M2 : ℝ) ∨ (((σ_bad k).val + 1 : ℕ) : ℝ) / (M2 : ℝ) ≤ x) →
      zRaw' k x = 0)
    (eM2 : Fin (N + N) ≃ Fin M2) (heM2_val : ∀ k : Fin (N + N), (eM2 k).val = k.val)
    (ψ : Fin N → L2Unit)
    (hf_ψ : ∀ j : Fin N, inner ℝ f (ψ j) = (δ / Real.sqrt (N : ℝ)) * inner ℝ g û₀)
    (hgu_ge : cMin ≤ δ * inner ℝ g û₀)
    (goodCells BadNext : Finset (Fin (2 ^ (L + 3))))
    (hgood_eq : goodCells = A.biUnion fun k ↦ Finset.image (fun b : Fin 2 ↦
      ⟨2 * (2 * (σ_bad k).val + (activeHalf (σ_bad k)).val) + b.val, by
        have := (σ_bad k).isLt; have := (activeHalf (σ_bad k)).isLt; have := b.isLt
        rw [hM2_def, pow_succ'] at *; rw [pow_succ', pow_succ']; omega⟩) Finset.univ)
    (hBadNext_eq : BadNext = (Finset.univ.filter fun c : Fin (2 ^ (L + 3)) ↦
      ⟨c.val / (4 * Q_sub), Nat.div_lt_of_lt_mul (by linarith [c.isLt])⟩ ∈ Bad) \ goodCells)
    (G_err : Set ℝ)
    (hG_err_eq : G_err =
      ({x ∈ Set.Ioc (0 : ℝ) 1 |
          (K_err : ℝ) < |∑ i : Fin d, inner ℝ f (v i) * (v i : ℝ → ℝ) x|} ∪
        {x ∈ Set.Ioc (0 : ℝ) 1 | (K_err : ℝ) < |(û₀ : ℝ → ℝ) x|}) ∪
      (Set.Ioc 0 1 \ {x : ℝ | (∀ k : Fin M2, (z' k : ℝ → ℝ) x = zRaw' k x) ∧
        (∀ j : Fin N, (ψ j : ℝ → ℝ) x =
          (δ / Real.sqrt (N : ℝ)) * (û₀ : ℝ → ℝ) x +
            (∑ r : Fin N, B j r * zRaw' (eM2 (Fin.castAdd N r)) x) +
            (∑ r : Fin N, C j r * zRaw' (eM2 (Fin.natAdd N r)) x)) ∧
        ∀ r : ℕ, r ≤ 2 ^ (L + 3) → x ≠ (r : ℝ) / ((2 ^ (L + 3) : ℕ) : ℝ)})) :
    dyadicUnion lvl Bad \ dyadicUnion (L + 3) BadNext ⊆
      {x ∈ Set.Ioc (0 : ℝ) 1 | x ∉ G_err →
        ∃ n ∈ Set.Icc d (d + N),
          M ≤ |∑ i ∈ Finset.univ.filter (fun i : Fin (d + N) ↦ i.val < n),
            inner ℝ f (Fin.append v ψ i) * ((Fin.append v ψ i : L2Unit) : ℝ → ℝ) x|} := by
  intro x ⟨hx_bad, hx_not_next⟩
  have hx_Ioc : x ∈ Set.Ioc (0 : ℝ) 1 := by
    simp only [dyadicUnion_def, dyadicLeft_def, dyadicRight_def, Set.mem_iUnion,
      exists_prop] at hx_bad
    rcases hx_bad with ⟨r, _, hxr⟩
    exact ⟨lt_of_le_of_lt (by positivity) hxr.1,
      hxr.2.trans ((div_le_one (by positivity)).mpr (Nat.cast_le.mpr r.isLt))⟩
  refine ⟨hx_Ioc, fun hx_not_err ↦ ?_⟩
  rw [hG_err_eq] at hx_not_err
  have hx_Sd : |∑ i : Fin d, inner ℝ f (v i) * (v i : ℝ → ℝ) x| ≤ (K_err : ℝ) := by
    by_contra hgt; exact hx_not_err (Or.inl (Or.inl ⟨hx_Ioc, not_le.mp hgt⟩))
  have hx_u0 : |(û₀ : ℝ → ℝ) x| ≤ (K_err : ℝ) := by
    by_contra hgt; exact hx_not_err (Or.inl (Or.inr ⟨hx_Ioc, not_le.mp hgt⟩))
  have hx_ae : (∀ k : Fin M2, (z' k : ℝ → ℝ) x = zRaw' k x) ∧
      (∀ j : Fin N, (ψ j : ℝ → ℝ) x =
        (δ / Real.sqrt (N : ℝ)) * (û₀ : ℝ → ℝ) x +
          (∑ r : Fin N, B j r * zRaw' (eM2 (Fin.castAdd N r)) x) +
          (∑ r : Fin N, C j r * zRaw' (eM2 (Fin.natAdd N r)) x)) ∧
      ∀ r : ℕ, r ≤ 2 ^ (L + 3) → x ≠ (r : ℝ) / ((2 ^ (L + 3) : ℕ) : ℝ) := by
    by_contra hnot; exact hx_not_err (Or.inr ⟨hx_Ioc, hnot⟩)
  rcases hx_ae with ⟨hx_z, hx_ψ, hx_ndyad⟩
  let c_val : ℕ := Nat.floor (x * ((2 ^ (L + 3) : ℕ) : ℝ))
  have hc_lt : c_val < 2 ^ (L + 3) := by
    have hpos : (0 : ℝ) < ((2 ^ (L + 3) : ℕ) : ℝ) := by positivity
    have hx_lt_one : x < 1 := lt_of_le_of_ne hx_Ioc.2 fun h1 ↦
      hx_ndyad (2 ^ (L + 3)) le_rfl (by rw [h1, div_self hpos.ne'])
    rw [Nat.floor_lt (mul_nonneg hx_Ioc.1.le hpos.le)]
    simpa using mul_lt_mul_of_pos_right hx_lt_one hpos
  let c : Fin (2 ^ (L + 3)) := ⟨c_val, hc_lt⟩
  have hx_in_c : x ∈ Set.Ioc ((c.val : ℝ) / ((2 ^ (L + 3) : ℕ) : ℝ))
      (((c.val + 1 : ℕ) : ℝ) / ((2 ^ (L + 3) : ℕ) : ℝ)) := by
    have hpos : (0 : ℝ) < ((2 ^ (L + 3) : ℕ) : ℝ) := by positivity
    constructor
    · rw [div_lt_iff₀ hpos]
      rcases eq_or_lt_of_le (Nat.floor_le (mul_nonneg hx_Ioc.1.le hpos.le)) with heq | hlt
      · exfalso; apply hx_ndyad c.val c.isLt.le; rw [eq_div_iff hpos.ne']; exact heq.symm
      · exact hlt
    · rw [le_div_iff₀ hpos]
      simpa [c, c_val] using (Nat.lt_floor_add_one (x * ((2 ^ (L + 3) : ℕ) : ℝ))).le
  have hc_badcell : c ∈ Finset.univ.filter fun c : Fin (2 ^ (L + 3)) ↦
      ⟨c.val / (4 * Q_sub), Nat.div_lt_of_lt_mul (by linarith [c.isLt])⟩ ∈ Bad := by
    simp only [dyadicUnion_def, dyadicLeft_def, dyadicRight_def, Set.mem_iUnion,
      exists_prop] at hx_bad
    rcases hx_bad with ⟨r, hr, hxr⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have h2_rel : ((2 ^ (L + 3) : ℕ) : ℝ) = ((2 ^ lvl : ℕ) : ℝ) * (4 * (Q_sub : ℝ)) := by
      exact_mod_cast h2_lvl'_nat
    have hr_le : r.val * (4 * Q_sub) ≤ c.val := by
      by_contra hlt; push Not at hlt
      have h1 : (((c.val + 1 : ℕ) : ℝ) / ((2 ^ (L + 3) : ℕ) : ℝ)) ≤
          (r.val : ℝ) / ((2 ^ lvl : ℕ) : ℝ) := by
        rw [h2_rel, div_le_div_iff₀ (by positivity) (by positivity)]
        exact_mod_cast show (c.val + 1) * 2 ^ lvl ≤ r.val * (2 ^ lvl * (4 * Q_sub)) by
          nlinarith [show 0 < 2 ^ lvl by positivity]
      linarith [hx_in_c.2, hxr.1]
    have hr_gt : c.val < (r.val + 1) * (4 * Q_sub) := by
      by_contra hge; push Not at hge
      have h1 : (((r.val + 1 : ℕ) : ℝ) / ((2 ^ lvl : ℕ) : ℝ)) ≤
          (c.val : ℝ) / ((2 ^ (L + 3) : ℕ) : ℝ) := by
        rw [h2_rel, div_le_div_iff₀ (by positivity) (by positivity)]
        exact_mod_cast show (r.val + 1) * (2 ^ lvl * (4 * Q_sub)) ≤ c.val * 2 ^ lvl by
          nlinarith [show 0 < 2 ^ lvl by positivity]
      linarith [hxr.2, hx_in_c.1]
    have hdiv_eq : c.val / (4 * Q_sub) = r.val :=
      le_antisymm (Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul (by positivity)).mpr hr_gt))
        ((Nat.le_div_iff_mul_le (by positivity)).mpr hr_le)
    convert hr using 2
  have hc_good : c ∈ goodCells := by
    by_contra hc_not; apply hx_not_next
    rw [hBadNext_eq]
    simp only [dyadicUnion_def, dyadicLeft_def, dyadicRight_def, Set.mem_iUnion, exists_prop]
    exact ⟨c, Finset.mem_sdiff.mpr ⟨hc_badcell, hc_not⟩, hx_in_c⟩
  rw [hgood_eq] at hc_good
  rcases Finset.mem_biUnion.mp hc_good with ⟨k₀, hk₀A, hc_img⟩
  rcases Finset.mem_image.mp hc_img with ⟨b₀, _, hc_eq⟩
  have hc_val_eq : c.val =
      2 * (2 * (σ_bad k₀).val + (activeHalf (σ_bad k₀)).val) + b₀.val :=
    (congrArg Fin.val hc_eq).symm
  have hx_lt_right : x < (((c.val + 1 : ℕ) : ℝ) / ((2 ^ (L + 3) : ℕ) : ℝ)) := by
    rcases lt_or_eq_of_le hx_in_c.2 with hlt | heq
    · exact hlt
    · exfalso; exact hx_ndyad (c.val + 1) c.isLt heq
  have h2lvl'_2 : ((2 ^ (L + 3) : ℕ) : ℝ) = 2 * ((2 ^ (L + 2) : ℕ) : ℝ) := by
    rw [pow_succ']; push_cast; ring
  have h2L2_pos : (0 : ℝ) < (2 : ℝ) ^ (L + 2) := by positivity
  have hx_act_l : ((2 * (σ_bad k₀).val + (activeHalf (σ_bad k₀)).val : ℕ) : ℝ) /
      ((2 ^ (L + 2) : ℕ) : ℝ) < x := by
    refine lt_of_le_of_lt ?_ hx_in_c.1
    rw [h2lvl'_2, div_le_div_iff₀ (by positivity) (by positivity), hc_val_eq]; push_cast
    have hb₀_nn : (0 : ℝ) ≤ (b₀.val : ℝ) := Nat.cast_nonneg _
    nlinarith [h2L2_pos, hb₀_nn]
  have hx_act_r : x < ((2 * (σ_bad k₀).val + (activeHalf (σ_bad k₀)).val + 1 : ℕ) : ℝ) /
      ((2 ^ (L + 2) : ℕ) : ℝ) := by
    refine hx_lt_right.trans_le ?_
    rw [h2lvl'_2, div_le_div_iff₀ (by positivity) (by positivity), hc_val_eq]; push_cast
    have hb₀_le : b₀.val ≤ 1 := by have := b₀.isLt; omega
    have hb₀_le' : (b₀.val : ℝ) ≤ 1 := by exact_mod_cast hb₀_le
    nlinarith [h2L2_pos, hb₀_le']
  have hz'_k₀ : Real.sqrt (M2 : ℝ) ≤ |(z' k₀ : ℝ → ℝ) x| := by
    rw [hx_z k₀]; exact hz'_act k₀ x hx_act_l hx_act_r
  have hz'_other : ∀ k : Fin M2, k ≠ k₀ → (z' k : ℝ → ℝ) x = 0 := fun k hne ↦ by
    rw [hx_z k]; refine hz'_zero k x ?_
    have hσ_ne : (σ_bad k).val ≠ (σ_bad k₀).val := fun h ↦ hne (σ_bad.injective (Fin.ext h))
    have h2M : ((2 ^ (L + 2) : ℕ) : ℝ) = 2 * (M2 : ℝ) := by
      rw [hM2_def, pow_succ']; push_cast; ring
    have hM2_pos : (0 : ℝ) < (M2 : ℝ) := by
      have : 0 < M2 := by rw [hM2_def]; positivity
      exact Nat.cast_pos.mpr this
    rcases lt_or_gt_of_ne hσ_ne with hlt | hgt
    · right; refine le_of_lt (lt_of_le_of_lt ?_ hx_act_l)
      rw [h2M, div_le_div_iff₀ (by positivity) (by positivity)]; push_cast
      have hact_nn : (0 : ℝ) ≤ ((activeHalf (σ_bad k₀)).val : ℝ) := Nat.cast_nonneg _
      have hlt_r : ((σ_bad k).val : ℝ) + 1 ≤ ((σ_bad k₀).val : ℝ) := by exact_mod_cast hlt
      nlinarith [hM2_pos, hact_nn, hlt_r]
    · left; refine hx_act_r.trans_le ?_
      rw [h2M, div_le_div_iff₀ (by positivity) (by positivity)]; push_cast
      have hact_le : (activeHalf (σ_bad k₀)).val ≤ 1 := by
        have := (activeHalf (σ_bad k₀)).isLt; omega
      have hact_le' : ((activeHalf (σ_bad k₀)).val : ℝ) ≤ 1 := by exact_mod_cast hact_le
      have hgt_r : ((σ_bad k₀).val : ℝ) + 1 ≤ ((σ_bad k).val : ℝ) := by exact_mod_cast hgt
      nlinarith [hM2_pos, hact_le', hgt_r]
  have hk₀_good := hA_good k₀ hk₀A
  let j₀ : Fin N := ⟨k₀.val, hk₀_good.2⟩
  refine ⟨d + j₀.val + 1, Set.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
  have hψ_at_x : ∀ j : Fin N, (ψ j : ℝ → ℝ) x =
      (δ / Real.sqrt (N : ℝ)) * (û₀ : ℝ → ℝ) x + B j j₀ * (z' k₀ : ℝ → ℝ) x := fun j ↦ by
    rw [hx_ψ j]
    have hC0 : ∑ r : Fin N, C j r * zRaw' (eM2 (Fin.natAdd N r)) x = 0 :=
      Finset.sum_eq_zero fun r _ ↦ by
        have hne : eM2 (Fin.natAdd N r) ≠ k₀ := fun h ↦ by
          have := heM2_val (Fin.natAdd N r); rw [h] at this; dsimp [j₀] at this; omega
        have := hz'_other _ hne; rw [hx_z] at this; rw [this, mul_zero]
    have hB_single : ∑ r : Fin N, B j r * zRaw' (eM2 (Fin.castAdd N r)) x =
        B j j₀ * (z' k₀ : ℝ → ℝ) x := by
      rw [Finset.sum_eq_single j₀]
      · have heq : eM2 (Fin.castAdd N j₀) = k₀ := Fin.ext (heM2_val (Fin.castAdd N j₀))
        rw [heq, hx_z k₀]
      · intro r _ hne
        have hne' : eM2 (Fin.castAdd N r) ≠ k₀ := fun h ↦ hne (Fin.ext (by
          have := heM2_val (Fin.castAdd N r); rw [h] at this; exact this.symm))
        have := hz'_other _ hne'; rw [hx_z] at this; rw [this, mul_zero]
      · intro h; exact absurd (Finset.mem_univ j₀) h
    rw [hC0, hB_single, add_zero]
  exact single_banach_pointwise_bound hg_le_f hû₀_norm d L N M2 R₀ K_err hN_pos hN_def hM2_eq
    hR₀_le_L hL_pos v ψ (z' k₀) M δ cMin hδ_pos hδ_le hcMin_pos hR₀_amp B hB_def hf_ψ hgu_ge
    j₀ hk₀_good.1 x hx_Sd hx_u0 hz'_k₀ hψ_at_x

/-- Localized high-frequency orthonormal Haar family orthogonal to `f` and `haarSpan (L + 1)`. -/
lemma single_banach_z_family (f : L2Unit) (L M2 : ℕ) (hM2_def : M2 = 2 ^ (L + 1)) :
    ∃ (z : Fin M2 → L2Unit) (zRaw : Fin M2 → ℝ → ℝ) (activeHalf : Fin M2 → Fin 2),
      Orthonormal ℝ z ∧
      (∀ (k : Fin M2) (u : L2Unit), u ∈ haarSpan (L + 1) → inner ℝ (z k) u = 0) ∧
      (∀ k : Fin M2, z k ∈ haarSpan (L + 3)) ∧
      (∀ k : Fin M2, inner ℝ f (z k) = 0) ∧
      (∀ k : Fin M2, (z k : ℝ → ℝ) =ᵐ[unitMeasure] zRaw k) ∧
      (∀ (k : Fin M2) (x : ℝ),
        (x < (k.val : ℝ) / (M2 : ℝ) ∨ (((k.val + 1 : ℕ) : ℝ) / (M2 : ℝ)) ≤ x) → zRaw k x = 0) ∧
      (∀ (k : Fin M2) (x : ℝ),
        ((2 * k.val + (activeHalf k).val : ℕ) : ℝ) / ((2 ^ (L + 2) : ℕ) : ℝ) < x →
        x < ((2 * k.val + (activeHalf k).val + 1 : ℕ) : ℝ) / ((2 ^ (L + 2) : ℕ) : ℝ) →
        Real.sqrt (M2 : ℝ) ≤ |zRaw k x|) ∧
      (∀ k : Fin M2, Measurable (zRaw k)) := by
  let hL0 : Fin M2 → L2Unit := fun k ↦ haarLp (2 ^ (L + 2) + 2 * k.val)
  let hL1 : Fin M2 → L2Unit := fun k ↦ haarLp (2 ^ (L + 2) + 2 * k.val + 1)
  have hhL_orth : ∀ (k₁ k₂ : Fin M2) (b₁ b₂ : Fin 2),
      inner ℝ (haarLp (2 ^ (L + 2) + 2 * k₁.val + b₁.val))
        (haarLp (2 ^ (L + 2) + 2 * k₂.val + b₂.val)) =
      if k₁ = k₂ ∧ b₁ = b₂ then 1 else 0 := fun k₁ k₂ b₁ b₂ ↦ by
    by_cases heq : k₁ = k₂ ∧ b₁ = b₂
    · rcases heq with ⟨rfl, rfl⟩
      simp only [↓reduceIte, and_self, real_inner_self_eq_norm_sq, orthonormal_haarLp.1, one_pow]
    · simp only [heq, ↓reduceIte]
      exact orthonormal_haarLp.2 fun h ↦ heq ⟨Fin.ext (by omega), Fin.ext (by omega)⟩
  let za : Fin M2 → ℝ := fun k ↦ inner ℝ f (hL0 k)
  let zb : Fin M2 → ℝ := fun k ↦ inner ℝ f (hL1 k)
  let zs : Fin M2 → ℝ := fun k ↦ Real.sqrt (za k ^ 2 + zb k ^ 2)
  let z : Fin M2 → L2Unit := fun k ↦
    if zs k = 0 then hL0 k else (zb k / zs k) • hL0 k - (za k / zs k) • hL1 k
  have hz_orth : Orthonormal ℝ z := by
    refine ⟨fun k ↦ ?_, fun {k₁ k₂} hne ↦ ?_⟩
    · by_cases hs0 : zs k = 0
      · simp only [z, hs0, ↓reduceIte]; exact orthonormal_haarLp.1 _
      · simp only [z, hs0, ↓reduceIte]
        have hsq : ‖(zb k / zs k) • hL0 k - (za k / zs k) • hL1 k‖ ^ 2 = 1 := by
          rw [norm_sub_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
            orthonormal_haarLp.1, orthonormal_haarLp.1, mul_one, mul_one, sq_abs, sq_abs,
            inner_smul_left, inner_smul_right, RCLike.conj_to_real]
          have hor : inner ℝ (hL0 k) (hL1 k) = 0 := by
            simpa [hL0, hL1] using hhL_orth k k ⟨0, by omega⟩ ⟨1, by omega⟩
          rw [hor]; have hzs_sq : zs k ^ 2 = za k ^ 2 + zb k ^ 2 := Real.sq_sqrt (by positivity)
          calc (zb k / zs k) ^ 2 - 2 * ((zb k / zs k) * ((za k / zs k) * 0)) + (za k / zs k) ^ 2
              = (za k ^ 2 + zb k ^ 2) / zs k ^ 2 := by ring
            _ = 1 := by rw [← hzs_sq, div_self (pow_ne_zero 2 hs0)]
        nlinarith [norm_nonneg ((zb k / zs k) • hL0 k - (za k / zs k) • hL1 k)]
    · have ho00 : inner ℝ (hL0 k₁) (hL0 k₂) = 0 := by
        simpa [hL0, hne] using hhL_orth k₁ k₂ ⟨0, by omega⟩ ⟨0, by omega⟩
      have ho01 : inner ℝ (hL0 k₁) (hL1 k₂) = 0 := by
        simpa [hL0, hL1, hne] using hhL_orth k₁ k₂ ⟨0, by omega⟩ ⟨1, by omega⟩
      have ho10 : inner ℝ (hL1 k₁) (hL0 k₂) = 0 := by
        simpa [hL0, hL1, hne] using hhL_orth k₁ k₂ ⟨1, by omega⟩ ⟨0, by omega⟩
      have ho11 : inner ℝ (hL1 k₁) (hL1 k₂) = 0 := by
        simpa [hL1, hne] using hhL_orth k₁ k₂ ⟨1, by omega⟩ ⟨1, by omega⟩
      dsimp [z]; split_ifs <;>
        simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
          RCLike.conj_to_real, ho00, ho01, ho10, ho11, mul_zero, sub_self]
  have hz_orth_span : ∀ (k : Fin M2) (u : L2Unit),
      u ∈ haarSpan (L + 1) → inner ℝ (z k) u = 0 := by
    intro k u hu
    have hpow_le : 2 ^ (L + 1) ≤ 2 ^ (L + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have ho0 : inner ℝ (hL0 k) u = 0 := haarLp_orth_haarSpan (by omega) hu
    have ho1 : inner ℝ (hL1 k) u = 0 := haarLp_orth_haarSpan (by omega) hu
    dsimp [z]; split_ifs
    · exact ho0
    · simp only [inner_sub_left, inner_smul_left, RCLike.conj_to_real,
        ho0, ho1, mul_zero, sub_self]
  have hz_span : ∀ k : Fin M2, z k ∈ haarSpan (L + 3) := fun k ↦ by
    have h2L3 : 2 ^ (L + 3) = 2 * 2 ^ (L + 2) := by rw [pow_succ']
    have h2L2 : 2 ^ (L + 2) = 2 * M2 := by rw [hM2_def, pow_succ']
    have := k.isLt
    have hm0 : hL0 k ∈ haarSpan (L + 3) := mem_haarSpan_of_lt (by omega)
    have hm1 : hL1 k ∈ haarSpan (L + 3) := mem_haarSpan_of_lt (by omega)
    dsimp [z]; split_ifs
    · exact hm0
    · exact Submodule.sub_mem _ (Submodule.smul_mem _ _ hm0) (Submodule.smul_mem _ _ hm1)
  have hfz : ∀ k : Fin M2, inner ℝ f (z k) = 0 := fun k ↦ by
    dsimp [z]; split_ifs with hs0
    · have hsq0 : za k ^ 2 + zb k ^ 2 = 0 := by
        have := congrArg (· ^ 2) hs0
        rwa [Real.sq_sqrt (by positivity), zero_pow (by norm_num)] at this
      nlinarith
    · simp only [inner_sub_right, inner_smul_right]
      change (zb k / zs k) * za k - (za k / zs k) * zb k = 0; ring
  let zRaw : Fin M2 → ℝ → ℝ := fun k x ↦
    if zs k = 0 then haarRaw (2 ^ (L + 2) + 2 * k.val) x
    else (zb k / zs k) * haarRaw (2 ^ (L + 2) + 2 * k.val) x -
      (za k / zs k) * haarRaw (2 ^ (L + 2) + 2 * k.val + 1) x
  have hz_coe : ∀ k : Fin M2, (z k : ℝ → ℝ) =ᵐ[unitMeasure] zRaw k := fun k ↦ by
    dsimp [z, zRaw]; split_ifs
    · exact haarLp_coe _
    · filter_upwards [MeasureTheory.Lp.coeFn_sub ((zb k / zs k) • hL0 k) ((za k / zs k) • hL1 k),
        MeasureTheory.Lp.coeFn_smul (zb k / zs k) (hL0 k),
        MeasureTheory.Lp.coeFn_smul (za k / zs k) (hL1 k),
        haarLp_coe (2 ^ (L + 2) + 2 * k.val),
        haarLp_coe (2 ^ (L + 2) + 2 * k.val + 1)] with x h1 h2 h3 h4 h5
      rw [h1, Pi.sub_apply, h2, h3, Pi.smul_apply, Pi.smul_apply,
        smul_eq_mul, smul_eq_mul, h4, h5]
  have hlog_L2 : ∀ (k : Fin M2) {b : ℕ},
      b < 2 → Nat.log 2 (2 ^ (L + 2) + 2 * k.val + b) = L + 2 := by
    intro k b hb; rw [add_assoc]
    have hklt : k.val < 2 ^ (L + 1) := by simpa [hM2_def] using k.isLt
    exact @nat_log_two_pow_add (L + 2) (2 * k.val + b)
      (by rw [show L + 2 = (L + 1) + 1 by omega, pow_succ']; omega)
  have hzRaw_zero_outside : ∀ (k : Fin M2) (x : ℝ),
      (x < (k.val : ℝ) / (M2 : ℝ) ∨ (((k.val + 1 : ℕ) : ℝ) / (M2 : ℝ)) ≤ x) → zRaw k x = 0 := by
    intro k x hxout
    have hM2_pos : 0 < M2 := by rw [hM2_def]; positivity
    have hraw0 : ∀ (b : ℕ) (hb : b < 2),
        haarRaw (2 ^ (L + 2) + 2 * k.val + b) x = 0 := fun b hb ↦ by
      have hk0 : 2 ^ (L + 2) + 2 * k.val + b ≠ 0 := by positivity
      have hlog := hlog_L2 k hb
      have hrem : 2 ^ (L + 2) + 2 * k.val + b - 2 ^ (L + 2) = 2 * k.val + b := by omega
      have h2M : ((2 ^ (L + 2) : ℕ) : ℝ) = 2 * (M2 : ℝ) := by
        rw [hM2_def, pow_succ']; push_cast; ring
      rw [haarRaw_def]
      simp only [hk0, ↓reduceIte, hlog, hrem]
      have hmid_ge : dyadicLeft (L + 2) (2 * k.val + b) ≤
          dyadicLeft (L + 2 + 1) (2 * (2 * k.val + b) + 1) := by
        rw [dyadicLeft_def, dyadicLeft_def, div_le_div_iff₀ (by positivity) (by positivity)]
        norm_cast; rw [pow_succ (2 : ℕ) (L + 2), ← Nat.mul_assoc, Nat.mul_right_comm]
        refine Nat.mul_le_mul_right (2 ^ (L + 2)) ?_; omega
      have hmid_le : dyadicLeft (L + 2 + 1) (2 * (2 * k.val + b) + 1) ≤
          dyadicRight (L + 2) (2 * k.val + b) := by
        rw [dyadicLeft_def, dyadicRight_def, div_le_div_iff₀ (by positivity) (by positivity)]
        norm_cast; rw [pow_succ (2 : ℕ) (L + 2), ← Nat.mul_assoc, Nat.mul_right_comm]
        refine Nat.mul_le_mul_right (2 ^ (L + 2)) ?_; omega
      rcases hxout with hlt | hge
      · have hle1 : (k.val : ℝ) / (M2 : ℝ) ≤ dyadicLeft (L + 2) (2 * k.val + b) := by
          rw [dyadicLeft_def, h2M, div_le_div_iff₀ (by positivity) (by positivity)]
          push_cast; nlinarith [show (0 : ℝ) ≤ (b : ℝ) * (M2 : ℝ) by positivity]
        rw [stepIntervalFun_eq_zero_of_not
              (fun h ↦ lt_irrefl _ ((h.1.trans_lt hlt).trans_le hle1)),
          stepIntervalFun_eq_zero_of_not
            (fun h ↦ lt_irrefl _ (((h.1.trans_lt hlt).trans_le hle1).trans_le hmid_ge)),
          add_zero]
      · have hge1 : dyadicRight (L + 2) (2 * k.val + b) ≤ (((k.val + 1 : ℕ) : ℝ) / (M2 : ℝ)) := by
          rw [dyadicRight_def, h2M, div_le_div_iff₀ (by positivity) (by positivity)]
          push_cast
          have hb1 : (b : ℝ) ≤ 1 := by exact_mod_cast (show b ≤ 1 by omega)
          nlinarith [show (0 : ℝ) < (M2 : ℝ) by positivity]
        rw [stepIntervalFun_eq_zero_of_not
            (fun h ↦ lt_irrefl x (((h.2.trans_le hmid_le).trans_le hge1).trans_le hge)),
          stepIntervalFun_eq_zero_of_not
            (fun h ↦ lt_irrefl x ((h.2.trans_le hge1).trans_le hge)),
          add_zero]
    have hr0 : haarRaw (2 ^ (L + 2) + 2 * k.val) x = 0 := by simpa using hraw0 0 (by omega)
    dsimp [zRaw]; rw [hr0, hraw0 1 (by omega)]; split_ifs <;> ring
  have hactive_half : ∀ k : Fin M2, ∃ b : Fin 2, ∀ x : ℝ,
      ((2 * k.val + b.val : ℕ) : ℝ) / ((2 ^ (L + 2) : ℕ) : ℝ) < x →
      x < ((2 * k.val + b.val + 1 : ℕ) : ℝ) / ((2 ^ (L + 2) : ℕ) : ℝ) →
      Real.sqrt (M2 : ℝ) ≤ |zRaw k x| := by
    intro k
    have hval : ∀ (b : Fin 2) (x : ℝ),
        ((2 * k.val + b.val : ℕ) : ℝ) / ((2 ^ (L + 2) : ℕ) : ℝ) < x →
        x < ((2 * k.val + b.val + 1 : ℕ) : ℝ) / ((2 ^ (L + 2) : ℕ) : ℝ) →
        |zRaw k x| = (if zs k = 0 then (if b.val = 0 then 1 else 0)
          else (if b.val = 0 then |zb k / zs k| else |za k / zs k|)) *
          (2 : ℝ) ^ (((L + 2 : ℕ) : ℝ) / 2) := by
      intro b x hxa hxb
      have hraw_same : |haarRaw (2 ^ (L + 2) + 2 * k.val + b.val) x| =
          (2 : ℝ) ^ (((L + 2 : ℕ) : ℝ) / 2) := by
        have hk0 : 2 ^ (L + 2) + 2 * k.val + b.val ≠ 0 := by positivity
        have hlog := hlog_L2 k b.isLt
        have hrem : 2 ^ (L + 2) + 2 * k.val + b.val - 2 ^ (L + 2) = 2 * k.val + b.val := by omega
        rw [haarRaw_def]
        simp only [hk0, ↓reduceIte, hlog, hrem, stepIntervalFun_def]
        have hlo : dyadicLeft (L + 2) (2 * k.val + b.val) ≤ x := by
          rw [dyadicLeft_def]; exact hxa.le
        have hhi : x < dyadicRight (L + 2) (2 * k.val + b.val) := by
          rw [dyadicRight_def]; exact hxb
        by_cases hm : x < dyadicLeft (L + 2 + 1) (2 * (2 * k.val + b.val) + 1)
        · have h1 : dyadicLeft (L + 2) (2 * k.val + b.val) ≤ x ∧
              x < dyadicLeft (L + 2 + 1) (2 * (2 * k.val + b.val) + 1) := ⟨hlo, hm⟩
          have h2 : ¬(dyadicLeft (L + 2 + 1) (2 * (2 * k.val + b.val) + 1) ≤ x ∧
              x < dyadicRight (L + 2) (2 * k.val + b.val)) :=
            fun h ↦ lt_irrefl x (hm.trans_le h.1)
          simp only [h1, h2, and_self, ↓reduceIte, add_zero]
          exact abs_of_pos (Real.rpow_pos_of_pos zero_lt_two _)
        · push Not at hm
          have h1 : ¬(dyadicLeft (L + 2) (2 * k.val + b.val) ≤ x ∧
              x < dyadicLeft (L + 2 + 1) (2 * (2 * k.val + b.val) + 1)) :=
            fun h ↦ lt_irrefl x (h.2.trans_le hm)
          have h2 : dyadicLeft (L + 2 + 1) (2 * (2 * k.val + b.val) + 1) ≤ x ∧
              x < dyadicRight (L + 2) (2 * k.val + b.val) := ⟨hm, hhi⟩
          simp only [h1, h2, and_self, ↓reduceIte, zero_add]
          rw [abs_neg]
          exact abs_of_pos (Real.rpow_pos_of_pos zero_lt_two _)
      have hraw_other : ∀ (b' : Fin 2), b' ≠ b →
          haarRaw (2 ^ (L + 2) + 2 * k.val + b'.val) x = 0 := fun b' hb' ↦ by
        have hk0 : 2 ^ (L + 2) + 2 * k.val + b'.val ≠ 0 := by positivity
        have hlog := hlog_L2 k b'.isLt
        have hrem : 2 ^ (L + 2) + 2 * k.val + b'.val - 2 ^ (L + 2) = 2 * k.val + b'.val := by omega
        rw [haarRaw_def]
        simp only [hk0, ↓reduceIte, hlog, hrem]
        have hmid_ge : dyadicLeft (L + 2) (2 * k.val + b'.val) ≤
            dyadicLeft (L + 2 + 1) (2 * (2 * k.val + b'.val) + 1) := by
          rw [dyadicLeft_def, dyadicLeft_def, div_le_div_iff₀ (by positivity) (by positivity)]
          norm_cast; rw [pow_succ (2 : ℕ) (L + 2), ← Nat.mul_assoc, Nat.mul_right_comm]
          refine Nat.mul_le_mul_right (2 ^ (L + 2)) ?_; omega
        have hmid_le : dyadicLeft (L + 2 + 1) (2 * (2 * k.val + b'.val) + 1) ≤
            dyadicRight (L + 2) (2 * k.val + b'.val) := by
          rw [dyadicLeft_def, dyadicRight_def, div_le_div_iff₀ (by positivity) (by positivity)]
          norm_cast; rw [pow_succ (2 : ℕ) (L + 2), ← Nat.mul_assoc, Nat.mul_right_comm]
          refine Nat.mul_le_mul_right (2 ^ (L + 2)) ?_; omega
        have hb'_ne : b'.val ≠ b.val := fun h ↦ hb' (Fin.ext h)
        have := b.isLt; have := b'.isLt
        rcases lt_or_gt_of_ne hb'_ne with hlt | hgt
        · have hle1 : dyadicRight (L + 2) (2 * k.val + b'.val) ≤
              dyadicLeft (L + 2) (2 * k.val + b.val) := by
            rw [dyadicRight_def, dyadicLeft_def]
            exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (by omega)) (by positivity)
          have hlt_x : dyadicRight (L + 2) (2 * k.val + b'.val) < x := by
            rw [dyadicLeft_def] at hle1; exact hle1.trans_lt hxa
          rw [stepIntervalFun_eq_zero_of_not
              (fun h ↦ lt_irrefl x (h.2.trans_le (hmid_le.trans hlt_x.le))),
            stepIntervalFun_eq_zero_of_not (fun h ↦ lt_irrefl x (h.2.trans_le hlt_x.le)),
            add_zero]
        · have hle1 : dyadicRight (L + 2) (2 * k.val + b.val) ≤
              dyadicLeft (L + 2) (2 * k.val + b'.val) := by
            rw [dyadicRight_def, dyadicLeft_def]
            exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (by omega)) (by positivity)
          have hgt_x : x < dyadicLeft (L + 2) (2 * k.val + b'.val) := by
            rw [dyadicRight_def] at hle1; exact hxb.trans_le hle1
          rw [stepIntervalFun_eq_zero_of_not (fun h ↦ lt_irrefl _ (h.1.trans_lt hgt_x)),
            stepIntervalFun_eq_zero_of_not
              (fun h ↦ lt_irrefl _ (h.1.trans_lt (hgt_x.trans_le hmid_ge))),
            add_zero]
      rcases b with ⟨_ | _ | b, hb⟩
      · have hr0 : |haarRaw (2 ^ (L + 2) + 2 * k.val) x| =
            (2 : ℝ) ^ (((L + 2 : ℕ) : ℝ) / 2) := by simpa using hraw_same
        have hr1 : haarRaw (2 ^ (L + 2) + 2 * k.val + 1) x = 0 :=
          hraw_other ⟨1, by omega⟩ (by intro h; have := congrArg Fin.val h; dsimp at this; omega)
        dsimp [zRaw]; rw [hr1]; split_ifs <;> simp [abs_mul, hr0]
      · have hr0 : haarRaw (2 ^ (L + 2) + 2 * k.val) x = 0 := by
          simpa using hraw_other ⟨0, by omega⟩
            (by intro h; have := congrArg Fin.val h; dsimp at this; omega)
        have hr1 : |haarRaw (2 ^ (L + 2) + 2 * k.val + 1) x| =
            (2 : ℝ) ^ (((L + 2 : ℕ) : ℝ) / 2) := hraw_same
        dsimp [zRaw]; rw [hr0]; split_ifs <;> simp [abs_mul, hr1]
      · omega
    have hamp_eq :
        (1 / Real.sqrt 2) * (2 : ℝ) ^ (((L + 2 : ℕ) : ℝ) / 2) = Real.sqrt (M2 : ℝ) := by
      have h1 : (2 : ℝ) ^ (((L + 2 : ℕ) : ℝ) / 2) = Real.sqrt 2 * Real.sqrt (M2 : ℝ) := by
        rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow]
        have hM_cast : ((M2 : ℕ) : ℝ) = (2 : ℝ) ^ ((L + 1 : ℕ) : ℝ) := by
          rw [hM2_def, Nat.cast_pow, Nat.cast_ofNat, Real.rpow_natCast]
        rw [hM_cast, ← Real.rpow_mul zero_le_two, ← Real.rpow_add zero_lt_two]
        congr 1; push_cast; ring
      rw [h1]; field_simp
    by_cases hs0 : zs k = 0
    · refine ⟨⟨0, by omega⟩, fun x hxa hxb ↦ ?_⟩
      rw [hval ⟨0, by omega⟩ x hxa hxb, ← hamp_eq]; simp only [hs0, ↓reduceIte, one_mul]
      exact mul_le_of_le_one_left (by positivity)
        (div_le_one_of_le₀ (Real.le_sqrt_of_sq_le (by norm_num)) (by positivity))
    · by_cases hb_big : 1 / Real.sqrt 2 ≤ |zb k / zs k|
      · refine ⟨⟨0, by omega⟩, fun x hxa hxb ↦ ?_⟩
        rw [hval ⟨0, by omega⟩ x hxa hxb]; simp only [hs0, ↓reduceIte, ← hamp_eq]
        exact mul_le_mul_of_nonneg_right hb_big (by positivity)
      · push Not at hb_big
        have ha_big : 1 / Real.sqrt 2 ≤ |za k / zs k| := by
          by_contra ha_lt; push Not at ha_lt
          have hzs_sq : zs k ^ 2 = za k ^ 2 + zb k ^ 2 := Real.sq_sqrt (by positivity)
          have hsum1 : |za k / zs k| ^ 2 + |zb k / zs k| ^ 2 = 1 := by
            rw [sq_abs, sq_abs, div_pow, div_pow, ← add_div, ← hzs_sq]
            exact div_self (pow_ne_zero 2 hs0)
          have hhalf : (1 / Real.sqrt 2) * (1 / Real.sqrt 2) = 1 / 2 := by
            rw [← sq, div_pow, one_pow, Real.sq_sqrt zero_le_two]
          have hsq_a := mul_self_lt_mul_self (abs_nonneg _) ha_lt
          have hsq_b := mul_self_lt_mul_self (abs_nonneg _) hb_big
          linarith
        refine ⟨⟨1, by omega⟩, fun x hxa hxb ↦ ?_⟩
        rw [hval ⟨1, by omega⟩ x hxa hxb]; simp only [hs0, ↓reduceIte, ← hamp_eq]
        exact mul_le_mul_of_nonneg_right ha_big (by positivity)
  have hmeas_haarRaw : ∀ m : ℕ, Measurable (haarRaw m) := fun m ↦ by
    have heq : haarRaw m = fun x ↦ if m = 0 then 1
        else
          let p := Nat.log 2 m; let r := m - 2 ^ p
          let amp := (2 : ℝ) ^ ((p : ℝ) / 2)
          stepIntervalFun (dyadicLeft p r) (dyadicLeft (p + 1) (2 * r + 1)) amp x +
            stepIntervalFun (dyadicLeft (p + 1) (2 * r + 1)) (dyadicRight p r) (-amp) x :=
      funext (haarRaw_def m)
    rw [heq]; split_ifs
    · exact measurable_const
    · exact (measurable_stepIntervalFun _ _ _).add (measurable_stepIntervalFun _ _ _)
  let activeHalf : Fin M2 → Fin 2 := fun k ↦ Classical.choose (hactive_half k)
  exact ⟨z, zRaw, activeHalf, hz_orth, hz_orth_span, hz_span, hfz, hz_coe, hzRaw_zero_outside,
    (fun k x hxa hxb ↦ Classical.choose_spec (hactive_half k) x hxa hxb),
    fun k ↦ by
      dsimp [zRaw]; split_ifs
      · exact hmeas_haarRaw _
      · exact (measurable_const.mul (hmeas_haarRaw _)).sub
          (measurable_const.mul (hmeas_haarRaw _))⟩

end Papers.arxiv_2310_02194
