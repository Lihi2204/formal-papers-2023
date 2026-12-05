module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ole Christensen, Marzieh Hasannasab,
   Friedrich Philipp, Diana Stoeva, "The mystery of Carleson frames", arXiv:2312.11978,
   https://arxiv.org/abs/2312.11978, DOI: https://doi.org/10.1016/j.acha.2024.101659. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2312_11978/README.md.
-/

public import Papers.arxiv_2312_11978.CarlesonSubsampling
public import PaperLib.Analysis.InnerProductSpace.WeavingFrame

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Tail Difference Bound and Tail Weaving for Carleson Frames

Formalization of Lemma `10918c`, Theorem `10918f`, and the Section 2 tail-weaving remarks and open
conjecture (`main.tex:864-929`) from Christensen, Hasannasab, Philipp, and Stoeva,
*The mystery of Carleson frames* (`arXiv:2312.11978`):

* `lemma_10918c`: summability and explicit bound
  `∑' k : ℕ, ‖(T ^ ((N : ℕ) * k)) φ - (T ^ ((N : ℕ) * k + j k)) φ‖ ^ 2 ≤ (C₂ / C₁) ^ 2 * ‖φ‖ ^ 2`.
* `theorem_10918f`: existence of a cutoff `J : ℕ` preserving the frame property when replacing
  `{T^{Nk} φ}_{k ≥ J}` by `{T^{Nk + j k} φ}_{k ≥ J}`.
* `theorem_10918f_weave_two`: `N = 2` tail-weaving formulation in terms of
  `InnerProductSpace.AreHilbertWeavingFrames` and `InnerProductSpace.weaveFamily`.
* `theorem_10918f_zero_of_weavingConjecture`: deduction of the `J = 0` weaving property from the
  explicit hypothesis `(hconj : carlesonFrameWeavingConjecture)`.

All declarations live in `Papers.arxiv_2312_11978` and use only standard Lean axioms.
-/

public noncomputable section

namespace Papers.arxiv_2312_11978

open Filter Metric Set Topology
open scoped ENNReal InnerProductSpace lp

/-! ### Lemma 10918c and Theorem 10918f: Tail Difference Bound and Weaving -/

section TailWeaving

private lemma repr_pow_sub_pow_add_carlesonSeedVector
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (e : HilbertBasis ℕ+ ℂ H) {Λ : ℕ+ → ℝ} {m : ℕ+ → ℂ}
    (hpos : ∀ k : ℕ+, 0 < Λ k) (hlt : ∀ k : ℕ+, Λ k < 1)
    (hΛ : carlesonCondition (fun k : ℕ+ ↦ (Λ k : ℂ)))
    {T : H →L[ℂ] H} (hT : ∀ k : ℕ+, T (e k) = (Λ k : ℂ) • e k)
    {C₂ : ℝ} (hhi : ∀ k : ℕ+, ‖m k‖ ≤ C₂)
    (N : ℕ+) (k : ℕ) (j : ℕ) (hj : j < (N : ℕ)) (n : ℕ+) :
    ‖e.repr ((T ^ ((N : ℕ) * k)) (carlesonSeedVector e (fun i ↦ (Λ i : ℂ)) m) -
        (T ^ ((N : ℕ) * k + j)) (carlesonSeedVector e (fun i ↦ (Λ i : ℂ)) m)) n‖ ^ 2 ≤
      C₂ ^ 2 * (1 - Λ n ^ 2) * (1 - Λ n ^ (N : ℕ)) ^ 2 * (Λ n ^ (2 * (N : ℕ))) ^ k := by
  let φ := carlesonSeedVector e (fun i ↦ (Λ i : ℂ)) m
  have hsep : Complex.IsUniformlySeparatedSeq (fun i : ℕ+ ↦ (Λ i : ℂ)) :=
    carlesonCondition_iff_isUniformlySeparatedSeq.mp hΛ
  have hrepr :
      e.repr ((T ^ ((N : ℕ) * k)) φ - (T ^ ((N : ℕ) * k + j)) φ) n =
        (Λ n : ℂ) ^ ((N : ℕ) * k) * (1 - (Λ n : ℂ) ^ j) *
          (m n * (√(1 - ‖(Λ n : ℂ)‖ ^ 2) : ℂ)) := by
    rw [map_sub, lp.coeFn_sub, Pi.sub_apply,
      repr_pow_apply_of_basis_eigen e hT ((N : ℕ) * k) φ n,
      repr_pow_apply_of_basis_eigen e hT ((N : ℕ) * k + j) φ n,
      repr_carlesonSeedVector e hsep ⟨C₂, hhi⟩ n, pow_add]
    ring
  have hnorm_Λ : ‖(Λ n : ℂ)‖ = Λ n := Complex.norm_of_nonneg (hpos n).le
  have h1_sub : 1 - (Λ n : ℂ) ^ j = ((1 - Λ n ^ j : ℝ) : ℂ) := by
    simp only [Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_pow]
  have h1Λ_nn : 0 ≤ 1 - Λ n ^ 2 := by nlinarith [(hpos n).le, (hlt n).le]
  have hnorm_sq :
      ‖e.repr ((T ^ ((N : ℕ) * k)) φ - (T ^ ((N : ℕ) * k + j)) φ) n‖ ^ 2 =
        ‖m n‖ ^ 2 * (1 - Λ n ^ 2) * (Λ n ^ (2 * (N : ℕ))) ^ k * (1 - Λ n ^ j) ^ 2 := by
    rw [hrepr, h1_sub, norm_mul, norm_mul, norm_mul, norm_pow, hnorm_Λ,
      Complex.norm_of_nonneg (sub_nonneg.mpr (pow_le_one₀ (hpos n).le (hlt n).le)),
      Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, mul_pow, mul_pow,
      Real.sq_sqrt h1Λ_nn]
    have hexp : k * (N : ℕ) * 2 = 2 * (N : ℕ) * k := by ring
    rw [← pow_mul, ← pow_mul, mul_comm (N : ℕ) k, hexp, pow_mul]
    ring
  have hm_sq : ‖m n‖ ^ 2 ≤ C₂ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hhi n) 2
  have hpow_mono : Λ n ^ (N : ℕ) ≤ Λ n ^ j :=
    pow_le_pow_of_le_one (hpos n).le (hlt n).le hj.le
  have h1_sub_le : 1 - Λ n ^ j ≤ 1 - Λ n ^ (N : ℕ) := sub_le_sub_left hpow_mono 1
  have h1_sub_nn : 0 ≤ 1 - Λ n ^ j := sub_nonneg.mpr (pow_le_one₀ (hpos n).le (hlt n).le)
  have hj_sq : (1 - Λ n ^ j) ^ 2 ≤ (1 - Λ n ^ (N : ℕ)) ^ 2 :=
    pow_le_pow_left₀ h1_sub_nn h1_sub_le 2
  have hpow_nn : 0 ≤ (Λ n ^ (2 * (N : ℕ))) ^ k := pow_nonneg (pow_nonneg (hpos n).le _) k
  rw [hnorm_sq]
  calc ‖m n‖ ^ 2 * (1 - Λ n ^ 2) * (Λ n ^ (2 * (N : ℕ))) ^ k * (1 - Λ n ^ j) ^ 2
      ≤ C₂ ^ 2 * (1 - Λ n ^ 2) * (Λ n ^ (2 * (N : ℕ))) ^ k * (1 - Λ n ^ (N : ℕ)) ^ 2 := by
        gcongr
    _ = C₂ ^ 2 * (1 - Λ n ^ 2) * (1 - Λ n ^ (N : ℕ)) ^ 2 * (Λ n ^ (2 * (N : ℕ))) ^ k := by
        ring

private lemma ennreal_tsum_uniform_envelope_le
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (e : HilbertBasis ℕ+ ℂ H) {Λ : ℕ+ → ℝ} {m : ℕ+ → ℂ}
    (hpos : ∀ k : ℕ+, 0 < Λ k) (hlt : ∀ k : ℕ+, Λ k < 1)
    (hΛ : carlesonCondition (fun k : ℕ+ ↦ (Λ k : ℂ)))
    {C₁ C₂ : ℝ} (hC₁ : 0 < C₁) (hlo : ∀ k : ℕ+, C₁ ≤ ‖m k‖) (hhi : ∀ k : ℕ+, ‖m k‖ ≤ C₂)
    (N : ℕ+) :
    let φ := carlesonSeedVector e (fun i ↦ (Λ i : ℂ)) m
    let g : ℕ+ → ℕ → ℝ := fun n k ↦
      C₂ ^ 2 * (1 - Λ n ^ 2) * (1 - Λ n ^ (N : ℕ)) ^ 2 * (Λ n ^ (2 * (N : ℕ))) ^ k
    (∑' k : ℕ, ∑' n : ℕ+, ENNReal.ofReal (g n k)) ≤
      ENNReal.ofReal ((C₂ / C₁) ^ 2 * ‖φ‖ ^ 2) := by
  intro φ g
  have hsep : Complex.IsUniformlySeparatedSeq (fun i : ℕ+ ↦ (Λ i : ℂ)) :=
    carlesonCondition_iff_isUniformlySeparatedSeq.mp hΛ
  have hhas_φ := hasSum_norm_sq_carlesonSeedVector e hsep ⟨C₂, hhi⟩
  have hterm_φ : ∀ n : ℕ+, C₁ ^ 2 * (1 - Λ n ^ 2) ≤ ‖m n‖ ^ 2 * (1 - ‖(Λ n : ℂ)‖ ^ 2) := by
    intro n
    rw [Complex.norm_of_nonneg (hpos n).le]
    have h1n : 0 ≤ 1 - Λ n ^ 2 := by nlinarith [(hpos n).le, (hlt n).le]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hC₁.le (hlo n) 2) h1n
  have hsumm_base : Summable (fun n : ℕ+ ↦ 1 - Λ n ^ 2) := by
    refine Summable.of_nonneg_of_le (fun n ↦ by nlinarith [(hpos n).le, (hlt n).le])
      (fun n ↦ ?_) (hhas_φ.summable.mul_left (C₁ ^ 2)⁻¹)
    calc 1 - Λ n ^ 2 = (C₁ ^ 2)⁻¹ * (C₁ ^ 2 * (1 - Λ n ^ 2)) := by
          rw [← mul_assoc, inv_mul_cancel₀ (pow_ne_zero 2 hC₁.ne'), one_mul]
      _ ≤ (C₁ ^ 2)⁻¹ * (‖m n‖ ^ 2 * (1 - ‖(Λ n : ℂ)‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left (hterm_φ n) (by positivity)
  have hsumm_one_sub : Summable (fun n : ℕ+ ↦ C₂ ^ 2 * (1 - Λ n ^ 2)) :=
    hsumm_base.mul_left (C₂ ^ 2)
  have htsum_C2_le : (∑' n : ℕ+, C₂ ^ 2 * (1 - Λ n ^ 2)) ≤ (C₂ / C₁) ^ 2 * ‖φ‖ ^ 2 := by
    have h1 : (∑' n : ℕ+, C₁ ^ 2 * (1 - Λ n ^ 2)) ≤ ‖φ‖ ^ 2 := by
      have hsumm_C1 : Summable (fun n : ℕ+ ↦ C₁ ^ 2 * (1 - Λ n ^ 2)) :=
        hsumm_base.mul_left (C₁ ^ 2)
      calc (∑' n : ℕ+, C₁ ^ 2 * (1 - Λ n ^ 2))
          ≤ ∑' n : ℕ+, ‖m n‖ ^ 2 * (1 - ‖(Λ n : ℂ)‖ ^ 2) :=
            hsumm_C1.tsum_le_tsum hterm_φ hhas_φ.summable
        _ = ‖φ‖ ^ 2 := hhas_φ.tsum_eq
    have hC1_sq : (∑' n : ℕ+, C₁ ^ 2 * (1 - Λ n ^ 2)) =
        C₁ ^ 2 * ∑' n : ℕ+, (1 - Λ n ^ 2) := tsum_mul_left
    have hC2_sq : (∑' n : ℕ+, C₂ ^ 2 * (1 - Λ n ^ 2)) =
        C₂ ^ 2 * ∑' n : ℕ+, (1 - Λ n ^ 2) := tsum_mul_left
    rw [hC1_sq] at h1
    rw [hC2_sq]
    have hle_div : (∑' n : ℕ+, (1 - Λ n ^ 2)) ≤ ‖φ‖ ^ 2 / C₁ ^ 2 :=
      (le_div_iff₀' (pow_pos hC₁ 2)).mpr h1
    calc C₂ ^ 2 * ∑' n : ℕ+, (1 - Λ n ^ 2)
        ≤ C₂ ^ 2 * (‖φ‖ ^ 2 / C₁ ^ 2) := mul_le_mul_of_nonneg_left hle_div (sq_nonneg C₂)
      _ = (C₂ / C₁) ^ 2 * ‖φ‖ ^ 2 := by ring
  have hinner_bound : ∀ n : ℕ+,
      (∑' k : ℕ, ENNReal.ofReal (g n k)) ≤ ENNReal.ofReal (C₂ ^ 2 * (1 - Λ n ^ 2)) := by
    intro n
    have hr_nn : 0 ≤ Λ n ^ (2 * (N : ℕ)) := pow_nonneg (hpos n).le _
    have hr_lt : Λ n ^ (2 * (N : ℕ)) < 1 :=
      pow_lt_one₀ (hpos n).le (hlt n) (by have := N.pos; omega)
    have hgeom : Summable (fun k : ℕ ↦ (Λ n ^ (2 * (N : ℕ))) ^ k) :=
      summable_geometric_of_lt_one hr_nn hr_lt
    have hgn_summ : Summable (g n) :=
      hgeom.mul_left (C₂ ^ 2 * (1 - Λ n ^ 2) * (1 - Λ n ^ (N : ℕ)) ^ 2)
    have h1Λ_nn : 0 ≤ 1 - Λ n ^ 2 := by nlinarith [(hpos n).le, (hlt n).le]
    have h1N_nn : 0 ≤ 1 - Λ n ^ (N : ℕ) :=
      sub_nonneg.mpr (pow_le_one₀ (hpos n).le (hlt n).le)
    have hgn_nn : ∀ k : ℕ, 0 ≤ g n k := fun k ↦
      mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) h1Λ_nn) (sq_nonneg _)) (pow_nonneg hr_nn k)
    rw [← ENNReal.ofReal_tsum_of_nonneg hgn_nn hgn_summ]
    apply ENNReal.ofReal_le_ofReal
    have hgn_tsum : (∑' k : ℕ, g n k) =
        C₂ ^ 2 * (1 - Λ n ^ 2) * (1 - Λ n ^ (N : ℕ)) ^ 2 * (1 - Λ n ^ (2 * (N : ℕ)))⁻¹ := by
      dsimp only [g]
      rw [tsum_mul_left, tsum_geometric_of_lt_one hr_nn hr_lt]
    rw [hgn_tsum]
    have h1N_le1 : 1 - Λ n ^ (N : ℕ) ≤ 1 := by
      have : 0 ≤ Λ n ^ (N : ℕ) := pow_nonneg (hpos n).le _
      linarith
    have h1N_le_2N : 1 - Λ n ^ (N : ℕ) ≤ 1 - Λ n ^ (2 * (N : ℕ)) :=
      sub_le_sub_left (pow_le_pow_of_le_one (hpos n).le (hlt n).le (by omega)) 1
    have hden_pos : 0 < 1 - Λ n ^ (2 * (N : ℕ)) := sub_pos.mpr hr_lt
    have hfrac : (1 - Λ n ^ (N : ℕ)) ^ 2 * (1 - Λ n ^ (2 * (N : ℕ)))⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv, div_le_one hden_pos]
      calc (1 - Λ n ^ (N : ℕ)) ^ 2 = (1 - Λ n ^ (N : ℕ)) * (1 - Λ n ^ (N : ℕ)) := sq _
        _ ≤ (1 - Λ n ^ (N : ℕ)) * 1 := mul_le_mul_of_nonneg_left h1N_le1 h1N_nn
        _ = 1 - Λ n ^ (N : ℕ) := mul_one _
        _ ≤ 1 - Λ n ^ (2 * (N : ℕ)) := h1N_le_2N
    have hC2_1Λ : 0 ≤ C₂ ^ 2 * (1 - Λ n ^ 2) := mul_nonneg (sq_nonneg _) h1Λ_nn
    calc C₂ ^ 2 * (1 - Λ n ^ 2) * (1 - Λ n ^ (N : ℕ)) ^ 2 * (1 - Λ n ^ (2 * (N : ℕ)))⁻¹
        = (C₂ ^ 2 * (1 - Λ n ^ 2)) * ((1 - Λ n ^ (N : ℕ)) ^ 2 * (1 - Λ n ^ (2 * (N : ℕ)))⁻¹) := by
          ring
      _ ≤ (C₂ ^ 2 * (1 - Λ n ^ 2)) * 1 := mul_le_mul_of_nonneg_left hfrac hC2_1Λ
      _ = C₂ ^ 2 * (1 - Λ n ^ 2) := mul_one _
  calc (∑' k : ℕ, ∑' n : ℕ+, ENNReal.ofReal (g n k))
      = ∑' n : ℕ+, ∑' k : ℕ, ENNReal.ofReal (g n k) := tsum_comm
    _ ≤ ∑' n : ℕ+, ENNReal.ofReal (C₂ ^ 2 * (1 - Λ n ^ 2)) :=
        tsum_le_tsum hinner_bound
    _ = ENNReal.ofReal (∑' n : ℕ+, C₂ ^ 2 * (1 - Λ n ^ 2)) :=
        (ENNReal.ofReal_tsum_of_nonneg
          (fun n ↦ mul_nonneg (sq_nonneg C₂) (by nlinarith [(hpos n).le, (hlt n).le]))
          hsumm_one_sub).symm
    _ ≤ ENNReal.ofReal ((C₂ / C₁) ^ 2 * ‖φ‖ ^ 2) := ENNReal.ofReal_le_ofReal htsum_C2_le

/-- **Lemma 10918c** (`main.tex:870-887`): for a positive
Carleson sequence `Λ : ℕ+ → ℝ` in `(0, 1)`, any `N : ℕ+`, and any selector `j : ℕ → ℕ` with
`j k < N`, the difference series `∑' k, ‖T^{Nk}φ - T^{Nk + j k}φ‖^2` is summable and bounded by
`(C₂ / C₁)^2 * ‖φ‖^2` (omitting the unused `StrictMono Λ` and `CompleteSpace H` assumptions). -/
theorem lemma_10918c
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (e : HilbertBasis ℕ+ ℂ H) {Λ : ℕ+ → ℝ} {m : ℕ+ → ℂ}
    (hpos : ∀ k : ℕ+, 0 < Λ k) (hlt : ∀ k : ℕ+, Λ k < 1)
    (hΛ : carlesonCondition (fun k : ℕ+ ↦ (Λ k : ℂ)))
    {T : H →L[ℂ] H} (hT : ∀ k : ℕ+, T (e k) = (Λ k : ℂ) • e k)
    {C₁ C₂ : ℝ} (hC₁ : 0 < C₁) (hlo : ∀ k : ℕ+, C₁ ≤ ‖m k‖) (hhi : ∀ k : ℕ+, ‖m k‖ ≤ C₂)
    (N : ℕ+) (j : ℕ → ℕ) (hj : ∀ k : ℕ, j k < (N : ℕ)) :
    let φ := carlesonSeedVector e (fun k : ℕ+ ↦ (Λ k : ℂ)) m
    Summable (fun k : ℕ ↦ ‖(T ^ ((N : ℕ) * k)) φ - (T ^ ((N : ℕ) * k + j k)) φ‖ ^ 2) ∧
      (∑' k : ℕ, ‖(T ^ ((N : ℕ) * k)) φ - (T ^ ((N : ℕ) * k + j k)) φ‖ ^ 2) ≤
        (C₂ / C₁) ^ 2 * ‖φ‖ ^ 2 := by
  intro φ
  let a : ℕ → ℝ := fun k ↦ ‖(T ^ ((N : ℕ) * k)) φ - (T ^ ((N : ℕ) * k + j k)) φ‖ ^ 2
  let g : ℕ+ → ℕ → ℝ := fun n k ↦
    C₂ ^ 2 * (1 - Λ n ^ 2) * (1 - Λ n ^ (N : ℕ)) ^ 2 * (Λ n ^ (2 * (N : ℕ))) ^ k
  have ha_eq : ∀ k : ℕ, ENNReal.ofReal (a k) =
      ∑' n : ℕ+, ENNReal.ofReal
        (‖e.repr ((T ^ ((N : ℕ) * k)) φ - (T ^ ((N : ℕ) * k + j k)) φ) n‖ ^ 2) := fun k ↦ by
    have hparseval :=
      hasSum_norm_sq_repr e ((T ^ ((N : ℕ) * k)) φ - (T ^ ((N : ℕ) * k + j k)) φ)
    dsimp only [a]
    rw [← hparseval.tsum_eq]
    exact ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) hparseval.summable
  have hle_env : (∑' k : ℕ, ENNReal.ofReal (a k)) ≤
      ENNReal.ofReal ((C₂ / C₁) ^ 2 * ‖φ‖ ^ 2) := by
    calc (∑' k : ℕ, ENNReal.ofReal (a k))
        = ∑' k : ℕ, ∑' n : ℕ+, ENNReal.ofReal
            (‖e.repr ((T ^ ((N : ℕ) * k)) φ - (T ^ ((N : ℕ) * k + j k)) φ) n‖ ^ 2) := by
          refine tsum_congr ha_eq
      _ ≤ ∑' k : ℕ, ∑' n : ℕ+, ENNReal.ofReal (g n k) := by
          refine tsum_le_tsum fun k ↦ tsum_le_tsum fun n ↦
            ENNReal.ofReal_le_ofReal ?_
          exact repr_pow_sub_pow_add_carlesonSeedVector e hpos hlt hΛ hT hhi N k (j k) (hj k) n
      _ ≤ ENNReal.ofReal ((C₂ / C₁) ^ 2 * ‖φ‖ ^ 2) :=
          ennreal_tsum_uniform_envelope_le e hpos hlt hΛ hC₁ hlo hhi N
  have hne_top : (∑' k : ℕ, ENNReal.ofReal (a k)) ≠ ⊤ :=
    (hle_env.trans_lt ENNReal.ofReal_lt_top).ne
  have hs_toReal : Summable (fun k : ℕ ↦ (ENNReal.ofReal (a k)).toReal) :=
    ENNReal.summable_toReal hne_top
  have hs_a : Summable a :=
    hs_toReal.congr fun k ↦ ENNReal.toReal_ofReal (sq_nonneg _)
  refine ⟨hs_a, ?_⟩
  rw [← ENNReal.ofReal_le_ofReal_iff (by positivity)]
  rwa [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) hs_a]

private lemma theorem_10918f_uniform
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (e : HilbertBasis ℕ+ ℂ H) {Λ : ℕ+ → ℝ} {m : ℕ+ → ℂ}
    (hpos : ∀ k : ℕ+, 0 < Λ k) (hlt : ∀ k : ℕ+, Λ k < 1)
    (hmono : StrictMono Λ)
    (hΛ : carlesonCondition (fun k : ℕ+ ↦ (Λ k : ℂ)))
    {T : H →L[ℂ] H} (hT : ∀ k : ℕ+, T (e k) = (Λ k : ℂ) • e k)
    {C₁ C₂ : ℝ} (hC₁ : 0 < C₁) (hlo : ∀ k : ℕ+, C₁ ≤ ‖m k‖) (hhi : ∀ k : ℕ+, ‖m k‖ ≤ C₂)
    (N : ℕ+) :
    let φ := carlesonSeedVector e (fun k : ℕ+ ↦ (Λ k : ℂ)) m
    ∃ J : ℕ, ∃ A B : ℝ, 0 < A ∧ A ≤ B ∧
      ∀ (j : ℕ → ℕ), (∀ k : ℕ, j k < (N : ℕ)) →
        InnerProductSpace.IsHilbertFrame ℂ
          (fun k : ℕ ↦ if k < J then (T ^ ((N : ℕ) * k)) φ else (T ^ ((N : ℕ) * k + j k)) φ)
          A B := by
  intro φ
  have hballC : ∀ k : ℕ+, (Λ k : ℂ) ∈ Metric.ball (0 : ℂ) 1 := fun k ↦ by
    rw [mem_ball_zero_iff, Complex.norm_of_nonneg (hpos k).le]
    exact hlt k
  have hmonoC : StrictMono (fun k : ℕ+ ↦ ‖(Λ k : ℂ)‖) := fun i j hij ↦ by
    dsimp only
    rw [Complex.norm_of_nonneg (hpos i).le, Complex.norm_of_nonneg (hpos j).le]
    exact hmono hij
  have heq_abs : (fun k : ℕ+ ↦ (‖(Λ k : ℂ)‖ : ℂ)) = fun k : ℕ+ ↦ (Λ k : ℂ) :=
    funext fun k ↦ by rw [Complex.norm_of_nonneg (hpos k).le]
  have habsC : carlesonCondition (fun k : ℕ+ ↦ (‖(Λ k : ℂ)‖ : ℂ)) := heq_abs ▸ hΛ
  obtain ⟨A₀, B₀, hf₀⟩ := theorem_19408b_i e hballC hmonoC habsC hT hC₁ hlo hhi N
  obtain ⟨hA₀, _, _⟩ := InnerProductSpace.isHilbertFrame_iff.mp hf₀
  let g : ℕ+ → ℕ → ℝ := fun n k ↦
    C₂ ^ 2 * (1 - Λ n ^ 2) * (1 - Λ n ^ (N : ℕ)) ^ 2 * (Λ n ^ (2 * (N : ℕ))) ^ k
  let G : ℕ → ℝ≥0∞ := fun k ↦ ∑' n : ℕ+, ENNReal.ofReal (g n k)
  have hG_le : (∑' k : ℕ, G k) ≤ ENNReal.ofReal ((C₂ / C₁) ^ 2 * ‖φ‖ ^ 2) :=
    ennreal_tsum_uniform_envelope_le e hpos hlt hΛ hC₁ hlo hhi N
  have hG_ne_top : (∑' k : ℕ, G k) ≠ ⊤ := (hG_le.trans_lt ENNReal.ofReal_lt_top).ne
  have htend : Tendsto (fun J : ℕ ↦ ∑' k : ℕ, G (k + J)) atTop (𝓝 0) :=
    ENNReal.tendsto_sum_nat_add G hG_ne_top
  obtain ⟨J, hJ⟩ :=
    eventually_atTop.mp (htend.eventually (Iio_mem_nhds (ENNReal.ofReal_pos.mpr hA₀)))
  let δ : ℝ := (∑' k : ℕ, G (k + J)).toReal
  let μ : ℝ := √δ
  have hδ_lt_top : (∑' k : ℕ, G (k + J)) < ⊤ := (hJ J le_rfl).trans ENNReal.ofReal_lt_top
  have hδ_eq : ENNReal.ofReal δ = ∑' k : ℕ, G (k + J) := ENNReal.ofReal_toReal hδ_lt_top.ne
  have hδ_nn : 0 ≤ δ := ENNReal.toReal_nonneg
  have hδ_lt_A : δ < A₀ := (ENNReal.ofReal_lt_ofReal_iff hA₀).mp (hδ_eq.symm ▸ hJ J le_rfl)
  have hμ_nn : 0 ≤ μ := Real.sqrt_nonneg δ
  have hθ : 0 + μ / √A₀ < 1 := by
    rw [zero_add, div_lt_one (Real.sqrt_pos.mpr hA₀)]
    exact Real.sqrt_lt_sqrt hδ_nn hδ_lt_A
  let A' : ℝ := A₀ * (1 - (0 + μ / √A₀)) ^ 2
  let B' : ℝ := B₀ * (1 + 0 + μ / √B₀) ^ 2
  have hframe_j : ∀ (j : ℕ → ℕ), (∀ k : ℕ, j k < (N : ℕ)) →
      InnerProductSpace.IsHilbertFrame ℂ
        (fun k : ℕ ↦ if k < J then (T ^ ((N : ℕ) * k)) φ else (T ^ ((N : ℕ) * k + j k)) φ)
        A' B' := fun j hj ↦ by
    refine hf₀.of_perturbation_synthesis_bound le_rfl hμ_nn hθ fun s c ↦ ?_
    let v : ℕ → H := fun k ↦ (T ^ ((N : ℕ) * k)) φ
    let w : ℕ → H := fun k ↦ if k < J then v k else (T ^ ((N : ℕ) * k + j k)) φ
    have hdiff_sum : (∑ k ∈ s, ‖v k - w k‖ ^ 2) ≤ δ := by
      rw [← ENNReal.ofReal_le_ofReal_iff hδ_nn, hδ_eq,
        ENNReal.ofReal_sum_of_nonneg fun k _ ↦ sq_nonneg _]
      have hterm_le : ∀ k ∈ s, ENNReal.ofReal (‖v k - w k‖ ^ 2) ≤
          if k < J then (0 : ℝ≥0∞) else G k := fun k _ ↦ by
        by_cases hk : k < J
        · simp [w, hk]
        · have hvw : w k = (T ^ ((N : ℕ) * k + j k)) φ := ite_eq_right_iff.mpr fun h ↦ absurd h hk
          have hite : (if k < J then (0 : ℝ≥0∞) else G k) = G k :=
            ite_eq_right_iff.mpr fun h ↦ absurd h hk
          have hparseval :=
            hasSum_norm_sq_repr e (v k - (T ^ ((N : ℕ) * k + j k)) φ)
          rw [hvw, hite, ← hparseval.tsum_eq,
            ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) hparseval.summable]
          refine tsum_le_tsum fun n ↦ ENNReal.ofReal_le_ofReal ?_
          exact repr_pow_sub_pow_add_carlesonSeedVector e hpos hlt hΛ hT hhi N k (j k) (hj k) n
      calc ∑ k ∈ s, ENNReal.ofReal (‖v k - w k‖ ^ 2)
          ≤ ∑ k ∈ s, (if k < J then (0 : ℝ≥0∞) else G k) := Finset.sum_le_sum hterm_le
        _ = ∑ k ∈ s.filter (fun k ↦ J ≤ k), G k := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          by_cases hk : k < J
          · simp [hk, not_le.mpr hk]
          · have hjk : J ≤ k := le_of_not_gt hk
            simp [hk, hjk]
        _ = ∑ m ∈ (s.filter (fun k ↦ J ≤ k)).image (· - J), G (m + J) := by
          symm
          rw [Finset.sum_image (f := fun m ↦ G (m + J))]
          · refine Finset.sum_congr rfl fun k hk ↦ ?_
            rw [Nat.sub_add_cancel (Finset.mem_filter.mp hk).2]
          · intro x hx y hy hxy
            rw [Finset.mem_coe, Finset.mem_filter] at hx hy
            dsimp only at hxy
            omega
        _ ≤ ∑' m : ℕ, G (m + J) := sum_le_tsum _
    have hcs : (∑ k ∈ s, ‖c k‖ * ‖v k - w k‖) ^ 2 ≤
        (∑ k ∈ s, ‖c k‖ ^ 2) * (∑ k ∈ s, ‖v k - w k‖ ^ 2) :=
      Finset.sum_mul_sq_le_sq_mul_sq s (fun k ↦ ‖c k‖) (fun k ↦ ‖v k - w k‖)
    have hprod : (∑ k ∈ s, ‖c k‖ * ‖v k - w k‖) ^ 2 ≤
        (μ * √(∑ k ∈ s, ‖c k‖ ^ 2)) ^ 2 := by
      calc (∑ k ∈ s, ‖c k‖ * ‖v k - w k‖) ^ 2
          ≤ (∑ k ∈ s, ‖c k‖ ^ 2) * δ :=
            hcs.trans (mul_le_mul_of_nonneg_left hdiff_sum
              (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
        _ = (μ * √(∑ k ∈ s, ‖c k‖ ^ 2)) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt hδ_nn, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
          ring
    have hbound : ∑ k ∈ s, ‖c k‖ * ‖v k - w k‖ ≤ μ * √(∑ k ∈ s, ‖c k‖ ^ 2) :=
      (sq_le_sq₀ (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _))
        (mul_nonneg hμ_nn (Real.sqrt_nonneg _))).mp hprod
    calc ‖∑ k ∈ s, c k • (v k - w k)‖
        ≤ ∑ k ∈ s, ‖c k • (v k - w k)‖ := norm_sum_le s _
      _ = ∑ k ∈ s, ‖c k‖ * ‖v k - w k‖ := by simp only [norm_smul]
      _ ≤ 0 * ‖∑ k ∈ s, c k • v k‖ + μ * √(∑ k ∈ s, ‖c k‖ ^ 2) := by
        simpa only [zero_mul, zero_add] using hbound
  obtain ⟨hA', hA'B', _⟩ :=
    InnerProductSpace.isHilbertFrame_iff.mp (hframe_j (fun _ ↦ 0) fun _ ↦ N.pos)
  exact ⟨J, A', B', hA', hA'B', hframe_j⟩

/-- **Theorem 10918f** (`main.tex:889-908`): for a positive
strictly increasing Carleson sequence `Λ : ℕ+ → ℝ` in `(0, 1)`, any `N : ℕ+`, and any selector
`j : ℕ → ℕ` with `j k < N`, there exists `J : ℕ` such that replacing `{T^{Nk} φ}_{k ≥ J}` by
`{T^{Nk + j k} φ}_{k ≥ J}` preserves the frame property. -/
theorem theorem_10918f
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (e : HilbertBasis ℕ+ ℂ H) {Λ : ℕ+ → ℝ} {m : ℕ+ → ℂ}
    (hpos : ∀ k : ℕ+, 0 < Λ k) (hlt : ∀ k : ℕ+, Λ k < 1)
    (hmono : StrictMono Λ)
    (hΛ : carlesonCondition (fun k : ℕ+ ↦ (Λ k : ℂ)))
    {T : H →L[ℂ] H} (hT : ∀ k : ℕ+, T (e k) = (Λ k : ℂ) • e k)
    {C₁ C₂ : ℝ} (hC₁ : 0 < C₁) (hlo : ∀ k : ℕ+, C₁ ≤ ‖m k‖) (hhi : ∀ k : ℕ+, ‖m k‖ ≤ C₂)
    (N : ℕ+) (j : ℕ → ℕ) (hj : ∀ k : ℕ, j k < (N : ℕ)) :
    let φ := carlesonSeedVector e (fun k : ℕ+ ↦ (Λ k : ℂ)) m
    ∃ J : ℕ, ∃ A B : ℝ, InnerProductSpace.IsHilbertFrame ℂ
      (fun k : ℕ ↦ if k < J then (T ^ ((N : ℕ) * k)) φ else (T ^ ((N : ℕ) * k + j k)) φ)
      A B := by
  intro φ
  obtain ⟨J, A, B, _, _, hframe⟩ :=
    theorem_10918f_uniform e hpos hlt hmono hΛ hT hC₁ hlo hhi N
  exact ⟨J, A, B, hframe j hj⟩

/-- **Theorem 10918f (`N = 2` tail-weaving formulation)** (`main.tex:911-915`): for `N = 2`,
there exists a uniform cutoff `J : ℕ` and uniform frame bounds `0 < A ≤ B` such that
`{T^{2k} φ}` and the `J`-headed tail `{T^{2k} φ}_{k < J} ∪ {T^{2k+1} φ}_{k ≥ J}` form
Hilbert weaving frames, equivalently `InnerProductSpace.weaveFamily (σ ∪ {k : ℕ | k < J})`
is an `(A, B)`-Hilbert frame for every selector set `σ : Set ℕ`. -/
theorem theorem_10918f_weave_two
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (e : HilbertBasis ℕ+ ℂ H) {Λ : ℕ+ → ℝ} {m : ℕ+ → ℂ}
    (hpos : ∀ k : ℕ+, 0 < Λ k) (hlt : ∀ k : ℕ+, Λ k < 1)
    (hmono : StrictMono Λ)
    (hΛ : carlesonCondition (fun k : ℕ+ ↦ (Λ k : ℂ)))
    {T : H →L[ℂ] H} (hT : ∀ k : ℕ+, T (e k) = (Λ k : ℂ) • e k)
    {C₁ C₂ : ℝ} (hC₁ : 0 < C₁) (hlo : ∀ k : ℕ+, C₁ ≤ ‖m k‖) (hhi : ∀ k : ℕ+, ‖m k‖ ≤ C₂) :
    let φ := carlesonSeedVector e (fun k : ℕ+ ↦ (Λ k : ℂ)) m
    ∃ J : ℕ,
      InnerProductSpace.AreHilbertWeavingFrames ℂ
        (fun k : ℕ ↦ (T ^ (2 * k)) φ)
        (fun k : ℕ ↦ if k < J then (T ^ (2 * k)) φ else (T ^ (2 * k + 1)) φ) ∧
      (∃ A B : ℝ, 0 < A ∧ A ≤ B ∧ ∀ σ : Set ℕ,
        InnerProductSpace.IsHilbertFrame ℂ
          (InnerProductSpace.weaveFamily (σ ∪ {k : ℕ | k < J})
            (fun k : ℕ ↦ (T ^ (2 * k)) φ) (fun k : ℕ ↦ (T ^ (2 * k + 1)) φ))
          A B) := by
  intro φ
  obtain ⟨J, A, B, hA, hAB, hframe⟩ :=
    theorem_10918f_uniform e hpos hlt hmono hΛ hT hC₁ hlo hhi (2 : ℕ+)
  have hweave_eq : ∀ σ : Set ℕ,
      InnerProductSpace.weaveFamily σ
        (fun k : ℕ ↦ (T ^ (2 * k)) φ)
        (fun k : ℕ ↦ if k < J then (T ^ (2 * k)) φ else (T ^ (2 * k + 1)) φ) =
      InnerProductSpace.weaveFamily (σ ∪ {k : ℕ | k < J})
        (fun k : ℕ ↦ (T ^ (2 * k)) φ) (fun k : ℕ ↦ (T ^ (2 * k + 1)) φ) := by
    intro σ
    funext k
    by_cases hkJ : k < J <;> by_cases hkσ : k ∈ σ
    · simp [InnerProductSpace.weaveFamily_apply_of_mem, hkσ, hkJ]
    · have hmem : k ∈ σ ∪ {k : ℕ | k < J} := Or.inr hkJ
      rw [InnerProductSpace.weaveFamily_apply_of_notMem _ _ hkσ,
        InnerProductSpace.weaveFamily_apply_of_mem _ _ hmem]
      exact ite_eq_left_iff.mpr fun h ↦ absurd hkJ h
    · have hmem : k ∈ σ ∪ {k : ℕ | k < J} := Or.inl hkσ
      rw [InnerProductSpace.weaveFamily_apply_of_mem _ _ hkσ,
        InnerProductSpace.weaveFamily_apply_of_mem _ _ hmem]
    · have hnmem : k ∉ σ ∪ {k : ℕ | k < J} := by simp [hkσ, hkJ]
      rw [InnerProductSpace.weaveFamily_apply_of_notMem _ _ hkσ,
        InnerProductSpace.weaveFamily_apply_of_notMem _ _ hnmem]
      exact ite_eq_right_iff.mpr fun h ↦ absurd h hkJ
  have hσ_frame : ∀ σ : Set ℕ, InnerProductSpace.IsHilbertFrame ℂ
      (InnerProductSpace.weaveFamily (σ ∪ {k : ℕ | k < J})
        (fun k : ℕ ↦ (T ^ (2 * k)) φ) (fun k : ℕ ↦ (T ^ (2 * k + 1)) φ)) A B := by
    intro σ
    let j : ℕ → ℕ := fun k ↦ @ite _ (k ∈ σ) (Classical.propDecidable _) 0 1
    have hj : ∀ k : ℕ, j k < ((2 : ℕ+) : ℕ) := fun k ↦ by
      dsimp only [j]
      split_ifs <;> norm_num
    have heq : (fun k : ℕ ↦ if k < J then (T ^ (((2 : ℕ+) : ℕ) * k)) φ else
          (T ^ (((2 : ℕ+) : ℕ) * k + j k)) φ) =
        InnerProductSpace.weaveFamily (σ ∪ {k : ℕ | k < J})
          (fun k : ℕ ↦ (T ^ (2 * k)) φ) (fun k : ℕ ↦ (T ^ (2 * k + 1)) φ) := by
      funext k
      by_cases hkJ : k < J <;> by_cases hkσ : k ∈ σ
      · simp [InnerProductSpace.weaveFamily_apply_of_mem, hkσ, hkJ]
      · have hmem : k ∈ σ ∪ {k : ℕ | k < J} := Or.inr hkJ
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hkJ h,
          InnerProductSpace.weaveFamily_apply_of_mem _ _ hmem]
        rfl
      · have hmem : k ∈ σ ∪ {k : ℕ | k < J} := Or.inl hkσ
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hkJ,
          InnerProductSpace.weaveFamily_apply_of_mem _ _ hmem]
        simp [j, hkσ]
      · have hnmem : k ∉ σ ∪ {k : ℕ | k < J} := by simp [hkσ, hkJ]
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hkJ,
          InnerProductSpace.weaveFamily_apply_of_notMem _ _ hnmem]
        simp [j, hkσ]
    exact heq ▸ hframe j hj
  refine ⟨J, ⟨A, B, hA, hAB, fun σ ↦ (hweave_eq σ).symm ▸ hσ_frame σ⟩, ⟨A, B, hA, hAB, hσ_frame⟩⟩

section
universe u

/-- **Conditional `J = 0` tail weaving (`main.tex:917-922`)**: under the explicit hypothesis
`hconj : carlesonFrameWeavingConjecture.{u}`, Theorem `10918f` holds with cutoff `J = 0` for any
`N ≥ 2` and any selector `j : ℕ → ℕ` with `j k < N`. -/
theorem theorem_10918f_zero_of_weavingConjecture
    {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (hconj : carlesonFrameWeavingConjecture.{u})
    (e : HilbertBasis ℕ+ ℂ H) {Λ : ℕ+ → ℝ} {m : ℕ+ → ℂ}
    (hpos : ∀ k : ℕ+, 0 < Λ k) (hlt : ∀ k : ℕ+, Λ k < 1)
    (hmono : StrictMono Λ)
    (hΛ : carlesonCondition (fun k : ℕ+ ↦ (Λ k : ℂ)))
    {T : H →L[ℂ] H} (hT : ∀ k : ℕ+, T (e k) = (Λ k : ℂ) • e k)
    {C₁ C₂ : ℝ} (hC₁ : 0 < C₁) (hlo : ∀ k : ℕ+, C₁ ≤ ‖m k‖) (hhi : ∀ k : ℕ+, ‖m k‖ ≤ C₂)
    (N : ℕ+) (hN : 2 ≤ (N : ℕ)) (j : ℕ → ℕ) (hj : ∀ k : ℕ, j k < (N : ℕ)) :
    let φ := carlesonSeedVector e (fun k : ℕ+ ↦ (Λ k : ℂ)) m
    ∃ A B : ℝ, InnerProductSpace.IsHilbertFrame ℂ
      (fun k : ℕ ↦ (T ^ ((N : ℕ) * k + j k)) φ) A B := by
  rw [carlesonFrameWeavingConjecture_def] at hconj
  exact hconj e hpos hlt hmono hΛ hT hC₁ hlo hhi N hN j hj

end

end TailWeaving

end Papers.arxiv_2312_11978
