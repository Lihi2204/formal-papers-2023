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

public import Papers.arxiv_2310_02194.Defs
public import Papers.arxiv_2310_02194.BanachKernelBounds
public import Papers.arxiv_2310_02194.BanachBlockHelpers

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.ConjSqrt
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Single-Block Dyadic Haar Extension for Banach's Divergence Theorem

This module constructs one inductive extension step (`single_banach_block`) for the proof of
Banach's divergence theorem (`banach_not_summable_rpow`), using a positive-semidefinite square root
`CFC.sqrt` (`TauCeti.Analysis.Matrix.Sqrt`) of `I - J - B Bᵀ` for the `1/32`-scaled discrete
Hilbert matrix `B` (`hilbert_mat_op_bound`) to cancel the auxiliary high-frequency direction `û₀`
while concentrating large partial sums on a `1/16`-fraction of bad dyadic cells.

## Main declarations

* `Papers.«arxiv-2310.02194».single_banach_block`: single inductive extension step adding `N = 2^L`
  orthonormal Haar-span vectors with bounded energy loss `≤ η`, `ℓ_{2 - ε₀}` coefficient mass
  `≥ 1`, and partial-sum lower bound `≥ M` outside an exceptional set of measure `≤ τ` and a
  contracted bad-cell union of measure `≤ (15 / 16) * μ(Bad)`.
-/

public section

namespace Papers.arxiv_2310_02194

open MeasureTheory Set Filter
open scoped NNReal ENNReal Matrix MatrixOrder

private lemma single_banach_measure_bounds {f û₀ : L2Unit} (hû₀_norm : ‖û₀‖ = 1)
    (d lvl L N M2 Q_sub K_err m_match : ℕ) (v : Fin d → L2Unit) (hv : Orthonormal ℝ v)
    (hN_pos : 0 < N) (hN_def : N = 2 ^ L) (hM2_eq : M2 = 2 * N) (hM2_def : M2 = 2 ^ (L + 1))
    (hQ_pos : 0 < Q_sub) (hM2_split : 2 ^ lvl * Q_sub = M2) (hlvl_le : lvl + 5 ≤ L)
    (Bad : Finset (Fin (2 ^ lvl))) (BadSub : Finset (Fin M2))
    (hBadSub_mem : ∀ k : Fin M2, k ∈ BadSub ↔
      ⟨k.val / Q_sub, Nat.div_lt_of_lt_mul (by linarith [k.isLt])⟩ ∈ Bad)
    (hBadSub_card : BadSub.card = Bad.card * Q_sub)
    (hm_match : m_match = min (N / 2) BadSub.card)
    (A : Finset (Fin M2)) (hA_card : A.card = m_match)
    (σ_bad : Fin M2 ≃ Fin M2) (hσ_A : ∀ k ∈ A, σ_bad k ∈ BadSub)
    (activeHalf : Fin M2 → Fin 2) (z' : Fin M2 → L2Unit) (zRaw : Fin M2 → ℝ → ℝ)
    (hz'_coe : ∀ k : Fin M2, (z' k : ℝ → ℝ) =ᵐ[unitMeasure] fun x ↦ zRaw (σ_bad k) x)
    (hzRaw_meas : ∀ k : Fin M2, Measurable (zRaw k))
    (δ τ' : ℝ) (hτ'_pos : 0 < τ')
    (hK_err : 1 ≤ K_err ∧ (‖f‖ ^ 2 + 1) / ((K_err : ℝ) ^ 2) ≤ τ' / 2)
    (eM2 : Fin (N + N) ≃ Fin M2) (B C : Matrix (Fin N) (Fin N) ℝ) (ψ : Fin N → L2Unit)
    (hψ_def : ∀ j : Fin N, ψ j = (δ / Real.sqrt (N : ℝ)) • û₀ +
      (∑ r : Fin N, B j r • z' (eM2 (Fin.castAdd N r))) +
      (∑ r : Fin N, C j r • z' (eM2 (Fin.natAdd N r)))) :
    let zRaw' : Fin M2 → ℝ → ℝ := fun k x ↦ zRaw (σ_bad k) x
    let ψRaw : Fin N → ℝ → ℝ := fun j x ↦
      (δ / Real.sqrt (N : ℝ)) * (û₀ : ℝ → ℝ) x +
        (∑ r : Fin N, B j r * zRaw' (eM2 (Fin.castAdd N r)) x) +
        (∑ r : Fin N, C j r * zRaw' (eM2 (Fin.natAdd N r)) x)
    let Sd_fun : ℝ → ℝ := fun x ↦ ∑ i : Fin d, inner ℝ f (v i) * (v i : ℝ → ℝ) x
    let G_ae : Set ℝ := {x : ℝ | (∀ k : Fin M2, (z' k : ℝ → ℝ) x = zRaw' k x) ∧
      (∀ j : Fin N, (ψ j : ℝ → ℝ) x = ψRaw j x) ∧
      ∀ r : ℕ, r ≤ 2 ^ (L + 3) → x ≠ (r : ℝ) / ((2 ^ (L + 3) : ℕ) : ℝ)}
    let G_err : Set ℝ := ({x ∈ Set.Ioc (0 : ℝ) 1 | (K_err : ℝ) < |Sd_fun x|} ∪
      {x ∈ Set.Ioc (0 : ℝ) 1 | (K_err : ℝ) < |(û₀ : ℝ → ℝ) x|}) ∪ (Set.Ioc 0 1 \ G_ae)
    let goodCells : Finset (Fin (2 ^ (L + 3))) :=
      A.biUnion fun k ↦ Finset.image (fun b : Fin 2 ↦
        ⟨2 * (2 * (σ_bad k).val + (activeHalf (σ_bad k)).val) + b.val, by
          have := (σ_bad k).isLt; have := (activeHalf (σ_bad k)).isLt; have := b.isLt
          rw [hM2_def, pow_succ'] at *; rw [pow_succ', pow_succ']; omega⟩) Finset.univ
    let BadNext : Finset (Fin (2 ^ (L + 3))) := (Finset.univ.filter fun c : Fin (2 ^ (L + 3)) ↦
      ⟨c.val / (4 * Q_sub), Nat.div_lt_of_lt_mul (by
        have h2_lvl' : 2 ^ (L + 3) = 2 ^ lvl * (4 * Q_sub) := by
          have hm : 2 ^ (L + 3) = 4 * 2 ^ (L + 1) := by
            rw [show L + 3 = 2 + (L + 1) by omega, pow_add]; norm_num
          rw [hm, ← hM2_def, ← hM2_split]; ring
        linarith [c.isLt])⟩ ∈ Bad) \ goodCells
    MeasurableSet G_err ∧ unitMeasure G_err ≤ ENNReal.ofReal τ' ∧
      dyadicUnion (L + 3) BadNext ⊆ dyadicUnion lvl Bad ∧
      unitMeasure (dyadicUnion (L + 3) BadNext) ≤
        (15 / 16 : ℝ≥0∞) * unitMeasure (dyadicUnion lvl Bad) := by
  intro zRaw' ψRaw Sd_fun G_ae G_err goodCells BadNext
  have hsum_coe : ∀ {n : ℕ} (c : Fin n → ℝ) (u : Fin n → L2Unit) (g : Fin n → ℝ → ℝ)
      (_ : ∀ r, (u r : ℝ → ℝ) =ᵐ[unitMeasure] g r),
      ((∑ r : Fin n, c r • u r : L2Unit) : ℝ → ℝ) =ᵐ[unitMeasure]
        fun x ↦ ∑ r : Fin n, c r * g r x := by
    intro n c u g hu; clear * - hu
    induction (Finset.univ : Finset (Fin n)) using Finset.induction with
    | empty =>
      simp only [Finset.sum_empty]
      filter_upwards [MeasureTheory.Lp.coeFn_zero ℝ 2 unitMeasure] with _ hx; simpa using hx
    | @insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      filter_upwards [MeasureTheory.Lp.coeFn_add (c a • u a) (∑ r ∈ s, c r • u r),
        MeasureTheory.Lp.coeFn_smul (c a) (u a), hu a, ih] with x h1 h2 h3 h4
      rw [h1, Pi.add_apply, h2, Pi.smul_apply, smul_eq_mul, h3, h4]
  have hψ_coe : ∀ j : Fin N, (ψ j : ℝ → ℝ) =ᵐ[unitMeasure] ψRaw j := fun j ↦ by
    have hadd1 := MeasureTheory.Lp.coeFn_add
      ((δ / Real.sqrt (N : ℝ)) • û₀ + ∑ r : Fin N, B j r • z' (eM2 (Fin.castAdd N r)))
      (∑ r : Fin N, C j r • z' (eM2 (Fin.natAdd N r)))
    have hadd2 := MeasureTheory.Lp.coeFn_add ((δ / Real.sqrt (N : ℝ)) • û₀)
      (∑ r : Fin N, B j r • z' (eM2 (Fin.castAdd N r)))
    have hsm := MeasureTheory.Lp.coeFn_smul (δ / Real.sqrt (N : ℝ)) û₀
    have hB := hsum_coe (B j) (fun r ↦ z' (eM2 (Fin.castAdd N r)))
      (fun r ↦ zRaw' (eM2 (Fin.castAdd N r))) (fun r ↦ hz'_coe (eM2 (Fin.castAdd N r)))
    have hC := hsum_coe (C j) (fun r ↦ z' (eM2 (Fin.natAdd N r)))
      (fun r ↦ zRaw' (eM2 (Fin.natAdd N r))) (fun r ↦ hz'_coe (eM2 (Fin.natAdd N r)))
    filter_upwards [hadd1, hadd2, hsm, hB, hC] with x h1 h2 h3 h4 h5
    rw [hψ_def j, h1, Pi.add_apply, h2, Pi.add_apply, h3, Pi.smul_apply, smul_eq_mul, h4, h5]
  have hG_ae_meas : MeasurableSet G_ae := by
    have h1 : MeasurableSet {x : ℝ | ∀ k : Fin M2, (z' k : ℝ → ℝ) x = zRaw' k x} := by
      rw [show {x : ℝ | ∀ k : Fin M2, (z' k : ℝ → ℝ) x = zRaw' k x} =
          ⋂ k : Fin M2, {x : ℝ | (z' k : ℝ → ℝ) x = zRaw' k x} by ext; simp]
      exact MeasurableSet.iInter fun k ↦ measurableSet_eq_fun
        (MeasureTheory.Lp.stronglyMeasurable (z' k)).measurable (hzRaw_meas (σ_bad k))
    have h2 : MeasurableSet {x : ℝ | ∀ j : Fin N, (ψ j : ℝ → ℝ) x = ψRaw j x} := by
      rw [show {x : ℝ | ∀ j : Fin N, (ψ j : ℝ → ℝ) x = ψRaw j x} =
          ⋂ j : Fin N, {x : ℝ | (ψ j : ℝ → ℝ) x = ψRaw j x} by ext; simp]
      refine MeasurableSet.iInter fun j ↦
        measurableSet_eq_fun (MeasureTheory.Lp.stronglyMeasurable (ψ j)).measurable ?_
      dsimp [ψRaw, zRaw']
      exact (measurable_const.mul (MeasureTheory.Lp.stronglyMeasurable û₀).measurable).add
        (Finset.measurable_sum _ fun _ _ ↦ measurable_const.mul (hzRaw_meas _))
        |>.add (Finset.measurable_sum _ fun _ _ ↦ measurable_const.mul (hzRaw_meas _))
    have h3 : MeasurableSet
        {x : ℝ | ∀ r : ℕ, r ≤ 2 ^ (L + 3) → x ≠ (r : ℝ) / ((2 ^ (L + 3) : ℕ) : ℝ)} := by
      rw [show {x : ℝ | ∀ r : ℕ, r ≤ 2 ^ (L + 3) → x ≠ (r : ℝ) / ((2 ^ (L + 3) : ℕ) : ℝ)} =
          ⋂ r : ℕ, ⋂ _ : r ≤ 2 ^ (L + 3), ({(r : ℝ) / ((2 ^ (L + 3) : ℕ) : ℝ)} : Set ℝ)ᶜ by
        ext; simp]
      exact MeasurableSet.iInter fun _ ↦ MeasurableSet.iInter fun _ ↦
        (measurableSet_singleton _).compl
    exact h1.inter (h2.inter h3)
  have hG_ae_null : unitMeasure (Set.Ioc 0 1 \ G_ae) = 0 := by
    have hae_pts : ∀ᵐ x ∂unitMeasure,
        ∀ r : ℕ, r ≤ 2 ^ (L + 3) → x ≠ (r : ℝ) / ((2 ^ (L + 3) : ℕ) : ℝ) := by
      rw [ae_iff]
      have hsub : {x : ℝ | ¬ ∀ r : ℕ, r ≤ 2 ^ (L + 3) → x ≠ (r : ℝ) / ((2 ^ (L + 3) : ℕ) : ℝ)} ⊆
          Set.image (fun r : ℕ ↦ (r : ℝ) / ((2 ^ (L + 3) : ℕ) : ℝ)) (Set.Iic (2 ^ (L + 3))) := by
        intro x hx; push Not at hx; rcases hx with ⟨r, hr, rfl⟩; exact ⟨r, hr, rfl⟩
      have hfin : (Set.image (fun r : ℕ ↦ (r : ℝ) / ((2 ^ (L + 3) : ℕ) : ℝ))
          (Set.Iic (2 ^ (L + 3)))).Finite := (Set.finite_Iic _).image _
      have hzero : unitMeasure (Set.image (fun r : ℕ ↦ (r : ℝ) / ((2 ^ (L + 3) : ℕ) : ℝ))
          (Set.Iic (2 ^ (L + 3)))) = 0 := by
        rw [← Set.biUnion_of_singleton (Set.image _ _)]
        refine (measure_biUnion_null_iff hfin.countable).mpr fun y _ ↦ ?_
        rw [unitMeasure_eq_Ioc, Measure.restrict_apply (measurableSet_singleton y)]
        exact le_bot_iff.mp ((measure_mono Set.inter_subset_left).trans (measure_singleton y).le)
      exact le_bot_iff.mp ((measure_mono hsub).trans hzero.le)
    have hae : ∀ᵐ x ∂unitMeasure, x ∈ G_ae := by
      filter_upwards [ae_all_iff.mpr hz'_coe, ae_all_iff.mpr hψ_coe, hae_pts] with x hx1 hx2 hx3
      exact ⟨hx1, hx2, hx3⟩
    rw [ae_iff] at hae
    exact le_bot_iff.mp ((measure_mono
      (show Set.Ioc 0 1 \ G_ae ⊆ {x | ¬ x ∈ G_ae} from fun _ hx ↦ hx.2)).trans hae.le)
  have hSd_norm_sq : ‖∑ i : Fin d, inner ℝ f (v i) • v i‖ ^ 2 ≤ ‖f‖ ^ 2 := by
    have hpyth : ‖f‖ ^ 2 = ‖f - ∑ i : Fin d, inner ℝ (v i) f • v i‖ ^ 2 +
        ‖∑ i : Fin d, inner ℝ (v i) f • v i‖ ^ 2 := by
      have h1 : inner ℝ f (∑ i : Fin d, inner ℝ (v i) f • v i) =
          ∑ i : Fin d, (inner ℝ (v i) f) ^ 2 := by
        rw [inner_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [inner_smul_right, real_inner_comm f, sq]
      have h3 : inner ℝ (∑ i : Fin d, inner ℝ (v i) f • v i)
          (∑ i : Fin d, inner ℝ (v i) f • v i) = ∑ i : Fin d, (inner ℝ (v i) f) ^ 2 := by
        rw [inner_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [inner_smul_right, sum_inner]; simp [inner_smul_left, orthonormal_inner_eq_ite hv, sq]
      rw [norm_sub_sq_real, h1, ← real_inner_self_eq_norm_sq f,
        ← real_inner_self_eq_norm_sq (∑ i : Fin d, inner ℝ (v i) f • v i), h3]; ring
    have hsum_eq : ∑ i : Fin d, inner ℝ f (v i) • v i = ∑ i : Fin d, inner ℝ (v i) f • v i :=
      Finset.sum_congr rfl fun i _ ↦ by rw [real_inner_comm]
    rw [hsum_eq]; nlinarith [sq_nonneg ‖f - ∑ i : Fin d, inner ℝ (v i) f • v i‖]
  have hmarkov : ∀ (u : L2Unit) (_ : ‖u‖ ^ 2 ≤ ‖f‖ ^ 2 + 1),
      unitMeasure {x ∈ Set.Ioc (0 : ℝ) 1 | (K_err : ℝ) < |(u : ℝ → ℝ) x|} ≤
        ENNReal.ofReal (τ' / 2) := fun u hu_le ↦ by
    have hK_pos : (0 : ℝ) < (K_err : ℝ) := Nat.cast_pos.mpr hK_err.1
    have hm := MeasureTheory.Lp.mul_meas_ge_le_pow_eNorm' u (by norm_num) (by norm_num)
      (ENNReal.ofReal (K_err : ℝ))
    simp only [ENNReal.toReal_ofNat] at hm
    have hset : {x ∈ Set.Ioc (0 : ℝ) 1 | (K_err : ℝ) < |(u : ℝ → ℝ) x|} ⊆
        {x | ENNReal.ofReal (K_err : ℝ) ≤ ‖(u : ℝ → ℝ) x‖ₑ} := fun x hx ↦ by
      change ENNReal.ofReal (K_err : ℝ) ≤ ‖(u : ℝ → ℝ) x‖ₑ
      rw [Real.eNorm_eq_ofReal_abs]; exact ENNReal.ofReal_le_ofReal hx.2.le
    have hpow2 : ∀ {r : ℝ}, 0 ≤ r → ENNReal.ofReal r ^ (2 : ℝ) = ENNReal.ofReal (r ^ 2) :=
      fun hr ↦ by rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast,
        ← ENNReal.ofReal_pow hr]
    rw [hpow2 hK_pos.le, hpow2 (norm_nonneg u)] at hm
    have hle1 : unitMeasure {x ∈ Set.Ioc (0 : ℝ) 1 | (K_err : ℝ) < |(u : ℝ → ℝ) x|} *
        ENNReal.ofReal ((K_err : ℝ) ^ 2) ≤ ENNReal.ofReal (‖f‖ ^ 2 + 1) := by
      rw [mul_comm]
      exact (mul_le_mul_right (measure_mono hset) _).trans
        (hm.trans (ENNReal.ofReal_le_ofReal hu_le))
    rw [← ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.mpr (sq_pos_of_pos hK_pos)).ne')
        (Or.inl ENNReal.ofReal_ne_top), ← ENNReal.ofReal_div_of_pos (sq_pos_of_pos hK_pos)] at hle1
    exact hle1.trans (ENNReal.ofReal_le_ofReal hK_err.2)
  have hG_err_meas : MeasurableSet G_err := by
    refine MeasurableSet.union (MeasurableSet.union ?_ ?_) (measurableSet_Ioc.diff hG_ae_meas)
    · exact measurableSet_Ioc.inter (measurableSet_lt measurable_const (Measurable.norm
        (Finset.measurable_sum _ fun i _ ↦
          measurable_const.mul (MeasureTheory.Lp.stronglyMeasurable (v i)).measurable)))
    · exact measurableSet_Ioc.inter (measurableSet_lt measurable_const
        (MeasureTheory.Lp.stronglyMeasurable û₀).measurable.norm)
  have hG_err_meas_le : unitMeasure G_err ≤ ENNReal.ofReal τ' := by
    have hSd_coe : ((∑ i : Fin d, inner ℝ f (v i) • v i : L2Unit) : ℝ → ℝ) =ᵐ[unitMeasure]
        Sd_fun := by
      dsimp [Sd_fun]; exact hsum_coe (fun i ↦ inner ℝ f (v i)) v (fun i x ↦ (v i : ℝ → ℝ) x)
        fun i ↦ Filter.EventuallyEq.refl _ _
    have hSd_set : unitMeasure {x ∈ Set.Ioc (0 : ℝ) 1 | (K_err : ℝ) < |Sd_fun x|} ≤
        ENNReal.ofReal (τ' / 2) := by
      have hae_eq : {x ∈ Set.Ioc (0 : ℝ) 1 | (K_err : ℝ) < |Sd_fun x|} =ᵐ[unitMeasure]
          {x ∈ Set.Ioc (0 : ℝ) 1 | (K_err : ℝ) <
            |((∑ i : Fin d, inner ℝ f (v i) • v i : L2Unit) : ℝ → ℝ) x|} := by
        filter_upwards [hSd_coe] with x hx; exact and_congr_right fun _ ↦ by rw [hx]
      rw [measure_congr hae_eq]
      exact hmarkov (∑ i : Fin d, inner ℝ f (v i) • v i)
        (hSd_norm_sq.trans (le_add_of_nonneg_right zero_le_one))
    have hu₀_set : unitMeasure {x ∈ Set.Ioc (0 : ℝ) 1 | (K_err : ℝ) < |(û₀ : ℝ → ℝ) x|} ≤
        ENNReal.ofReal (τ' / 2) := hmarkov û₀ (by rw [hû₀_norm, one_pow]; linarith [sq_nonneg ‖f‖])
    calc unitMeasure G_err
        ≤ unitMeasure ({x ∈ Set.Ioc (0 : ℝ) 1 | (K_err : ℝ) < |Sd_fun x|} ∪
            {x ∈ Set.Ioc (0 : ℝ) 1 | (K_err : ℝ) < |(û₀ : ℝ → ℝ) x|}) +
          unitMeasure (Set.Ioc 0 1 \ G_ae) := measure_union_le _ _
      _ ≤ unitMeasure {x ∈ Set.Ioc (0 : ℝ) 1 | (K_err : ℝ) < |Sd_fun x|} +
          unitMeasure {x ∈ Set.Ioc (0 : ℝ) 1 | (K_err : ℝ) < |(û₀ : ℝ → ℝ) x|} + 0 := by
          rw [hG_ae_null]; exact add_le_add (measure_union_le _ _) le_rfl
      _ ≤ ENNReal.ofReal (τ' / 2) + ENNReal.ofReal (τ' / 2) + 0 :=
          add_le_add (add_le_add hSd_set hu₀_set) le_rfl
      _ = ENNReal.ofReal τ' := by
          rw [add_zero, ← ENNReal.ofReal_add (by positivity) (by positivity)]; ring_nf
  have h2_lvl'_nat : 2 ^ (L + 3) = 2 ^ lvl * (4 * Q_sub) := by
    have hmul : 2 ^ (L + 3) = 4 * 2 ^ (L + 1) := by ring
    rw [hmul, ← hM2_def, ← hM2_split]; ring
  let BadCells' : Finset (Fin (2 ^ (L + 3))) := Finset.univ.filter fun c : Fin (2 ^ (L + 3)) ↦
    ⟨c.val / (4 * Q_sub), Nat.div_lt_of_lt_mul (by linarith [c.isLt])⟩ ∈ Bad
  have hcell_sub_bad : ∀ c ∈ BadCells',
      Set.Ioc ((c.val : ℝ) / ((2 ^ (L + 3) : ℕ) : ℝ))
        (((c.val + 1 : ℕ) : ℝ) / ((2 ^ (L + 3) : ℕ) : ℝ)) ⊆ dyadicUnion lvl Bad := by
    intro c hc x hx_c; simp only [BadCells', Finset.mem_filter, Finset.mem_univ, true_and] at hc
    simp only [dyadicUnion_def, dyadicLeft_def, dyadicRight_def, Set.mem_iUnion, exists_prop]
    refine ⟨⟨c.val / (4 * Q_sub), Nat.div_lt_of_lt_mul (by linarith [c.isLt])⟩, hc, ?_⟩
    have h2_rel : ((2 ^ (L + 3) : ℕ) : ℝ) = ((2 ^ lvl : ℕ) : ℝ) * (4 * (Q_sub : ℝ)) := by
      exact_mod_cast h2_lvl'_nat
    constructor
    · refine lt_of_le_of_lt ?_ hx_c.1; rw [h2_rel, div_le_div_iff₀ (by positivity) (by positivity)]
      exact_mod_cast show (c.val / (4 * Q_sub)) * (2 ^ lvl * (4 * Q_sub)) ≤ c.val * 2 ^ lvl by
        have := Nat.div_mul_le_self c.val (4 * Q_sub); nlinarith [show 0 < 2 ^ lvl by positivity]
    · refine hx_c.2.trans ?_; rw [h2_rel, div_le_div_iff₀ (by positivity) (by positivity)]
      exact_mod_cast
        show (c.val + 1) * 2 ^ lvl ≤ (c.val / (4 * Q_sub) + 1) * (2 ^ lvl * (4 * Q_sub)) by
        have := Nat.lt_div_mul_add (a := c.val) (b := 4 * Q_sub) (by positivity)
        nlinarith [show 0 < 2 ^ lvl by positivity]
  have hBadNext_sub : dyadicUnion (L + 3) BadNext ⊆ dyadicUnion lvl Bad := fun x hx ↦ by
    simp only [dyadicUnion_def, dyadicLeft_def, dyadicRight_def, Set.mem_iUnion, exists_prop] at hx
    rcases hx with ⟨c, hc, hxc⟩; exact hcell_sub_bad c (Finset.mem_sdiff.mp hc).1 hxc
  have hgood_sub_bad : dyadicUnion (L + 3) goodCells ⊆ dyadicUnion lvl Bad := fun x hx ↦ by
    simp only [dyadicUnion_def, dyadicLeft_def, dyadicRight_def, Set.mem_iUnion, exists_prop] at hx
    rcases hx with ⟨c, hc, hx_c⟩; refine hcell_sub_bad c ?_ hx_c
    rcases Finset.mem_biUnion.mp hc with ⟨k, hkA, hc_img⟩
    rcases Finset.mem_image.mp hc_img with ⟨b, _, rfl⟩
    have hσk_bad := (hBadSub_mem (σ_bad k)).mp (hσ_A k hkA)
    simp only [BadCells', Finset.mem_filter, Finset.mem_univ, true_and] at hσk_bad ⊢
    have hdiv_eq : (2 * (2 * (σ_bad k).val + (activeHalf (σ_bad k)).val) + b.val) / (4 * Q_sub) =
        (σ_bad k).val / Q_sub := by
      have hrem_lt : 2 * (activeHalf (σ_bad k)).val + b.val < 4 := by
        have := (activeHalf (σ_bad k)).isLt; have := b.isLt; omega
      have hrewrite : 2 * (2 * (σ_bad k).val + (activeHalf (σ_bad k)).val) + b.val =
          (σ_bad k).val * 4 + (2 * (activeHalf (σ_bad k)).val + b.val) := by ring
      rw [hrewrite, ← Nat.div_div_eq_div_mul, mul_comm, Nat.mul_add_div (by norm_num),
        Nat.div_eq_of_lt hrem_lt, add_zero]
    rw [show (⟨(2 * (2 * (σ_bad k).val + (activeHalf (σ_bad k)).val) + b.val) / (4 * Q_sub),
        _⟩ : Fin (2 ^ lvl)) = ⟨(σ_bad k).val / Q_sub, _⟩ from Fin.ext hdiv_eq]
    exact hσk_bad
  have hgood_card : goodCells.card = 2 * m_match := by
    rw [Finset.card_biUnion]
    · rw [Finset.sum_congr rfl fun k _ ↦ Finset.card_image_of_injective Finset.univ (fun a b h ↦ by
        have hv : 2 * (2 * (σ_bad k).val + (activeHalf (σ_bad k)).val) + a.val =
            2 * (2 * (σ_bad k).val + (activeHalf (σ_bad k)).val) + b.val := congrArg Fin.val h
        exact Fin.ext (by omega))]
      simp [hA_card, mul_comm]
    · intro k₁ _ k₂ _ hne; change Disjoint _ _; rw [Finset.disjoint_left]; rintro c hc₁ hc₂
      rcases Finset.mem_image.mp hc₁ with ⟨b₁, _, rfl⟩
      rcases Finset.mem_image.mp hc₂ with ⟨b₂, _, heq⟩
      have hval := congrArg Fin.val heq
      change 2 * (2 * (σ_bad k₂).val + (activeHalf (σ_bad k₂)).val) + b₂.val =
        2 * (2 * (σ_bad k₁).val + (activeHalf (σ_bad k₁)).val) + b₁.val at hval
      have hb₁ := b₁.isLt; have hb₂ := b₂.isLt
      have ha₁ := (activeHalf (σ_bad k₁)).isLt; have ha₂ := (activeHalf (σ_bad k₂)).isLt
      exact hne (σ_bad.injective (Fin.ext (by omega)))
  have hcontr : unitMeasure (dyadicUnion (L + 3) BadNext) ≤
      (15 / 16 : ℝ≥0∞) * unitMeasure (dyadicUnion lvl Bad) := by
    by_cases hBad0 : Bad = ∅
    · subst hBad0; have hBN0 : BadNext = ∅ := by ext c; simp [BadNext]
      rw [hBN0, dyadicUnion_def, dyadicUnion_def]; simp
    · have hdisj_gn : Disjoint (dyadicUnion (L + 3) BadNext) (dyadicUnion (L + 3) goodCells) := by
        rw [Set.disjoint_left]; intro x hx1 hx2
        simp only [dyadicUnion_def, dyadicLeft_def, dyadicRight_def, Set.mem_iUnion,
          exists_prop] at hx1 hx2
        rcases hx1 with ⟨c₁, hc₁, hxc₁⟩; rcases hx2 with ⟨c₂, hc₂, hxc₂⟩
        have hc_eq : c₁ = c₂ := by
          by_contra hne; have hne_v : c₁.val ≠ c₂.val := fun h ↦ hne (Fin.ext h)
          rcases lt_or_gt_of_ne hne_v with hlt | hgt
          · have : (((c₁.val + 1 : ℕ) : ℝ) / ((2 ^ (L + 3) : ℕ) : ℝ)) ≤
                (c₂.val : ℝ) / ((2 ^ (L + 3) : ℕ) : ℝ) := by
              gcongr; exact Nat.cast_le.mpr (Nat.succ_le_of_lt hlt)
            linarith [hxc₁.2, hxc₂.1]
          · have : (((c₂.val + 1 : ℕ) : ℝ) / ((2 ^ (L + 3) : ℕ) : ℝ)) ≤
                (c₁.val : ℝ) / ((2 ^ (L + 3) : ℕ) : ℝ) := by
              gcongr; exact Nat.cast_le.mpr (Nat.succ_le_of_lt hgt)
            linarith [hxc₂.2, hxc₁.1]
        subst hc_eq; exact (Finset.mem_sdiff.mp hc₁).2 hc₂
      have hgood_ge : ENNReal.ofReal ((1 / 16 : ℝ) * ((Bad.card : ℝ) / ((2 ^ lvl : ℕ) : ℝ))) ≤
          unitMeasure (dyadicUnion (L + 3) goodCells) := by
        rw [unitMeasure_dyadicUnion, hgood_card]; refine ENNReal.ofReal_le_ofReal ?_
        have h2lvl' : ((2 ^ (L + 3) : ℕ) : ℝ) = 8 * (N : ℝ) := by
          exact_mod_cast (by rw [hN_def]; ring : 2 ^ (L + 3) = 8 * N)
        have hBad_ratio :
            (Bad.card : ℝ) / ((2 ^ lvl : ℕ) : ℝ) = (BadSub.card : ℝ) / (2 * (N : ℝ)) := by
          have h1 : ((M2 : ℕ) : ℝ) = ((2 ^ lvl : ℕ) : ℝ) * (Q_sub : ℝ) := by
            exact_mod_cast hM2_split.symm
          have h2 : ((M2 : ℕ) : ℝ) = 2 * (N : ℝ) := by exact_mod_cast hM2_eq
          rw [hBadSub_card, Nat.cast_mul, ← h2, h1,
            mul_div_mul_right _ _ (by positivity : ((Q_sub : ℕ) : ℝ) ≠ 0)]
        rw [h2lvl', hBad_ratio, hm_match]
        rcases le_total (N / 2) BadSub.card with hle | hlt
        · rw [min_eq_left hle]
          have h2N : (2 * (N / 2 : ℕ) : ℝ) = (N : ℝ) := by
            exact_mod_cast Nat.mul_div_cancel'
              (by rw [hN_def]; exact dvd_pow_self 2 (by omega : L ≠ 0))
          have hBS_le : (BadSub.card : ℝ) ≤ 2 * (N : ℝ) := by
            have : (BadSub.card : ℝ) ≤ (M2 : ℝ) :=
              Nat.cast_le.mpr ((Finset.card_le_univ _).trans_eq (Fintype.card_fin M2))
            linarith [show ((M2 : ℕ) : ℝ) = 2 * (N : ℝ) by exact_mod_cast hM2_eq]
          rw [Nat.cast_mul, Nat.cast_ofNat, h2N]
          have hq : (N : ℝ) / (8 * (N : ℝ)) = 1 / 8 := by field_simp
          have hbs : (BadSub.card : ℝ) / (2 * (N : ℝ)) ≤ 1 := by
            rw [div_le_one (by positivity)]; exact hBS_le
          linarith
        · rw [min_eq_right hlt, Nat.cast_mul]
          have : ((2 : ℕ) : ℝ) * (BadSub.card : ℝ) / (8 * (N : ℝ)) =
              (1 / 2 : ℝ) * ((BadSub.card : ℝ) / (2 * (N : ℝ))) := by push_cast; ring
          rw [this]; linarith [show 0 ≤ (BadSub.card : ℝ) / (2 * (N : ℝ)) by positivity]
      calc unitMeasure (dyadicUnion (L + 3) BadNext)
          ≤ unitMeasure (dyadicUnion lvl Bad \ dyadicUnion (L + 3) goodCells) :=
            measure_mono fun x hx1 ↦
              ⟨hBadNext_sub hx1, fun hxg ↦ Set.disjoint_left.mp hdisj_gn hx1 hxg⟩
        _ = unitMeasure (dyadicUnion lvl Bad) - unitMeasure (dyadicUnion (L + 3) goodCells) :=
            measure_sdiff hgood_sub_bad
              (measurableSet_dyadicUnion (L + 3) goodCells).nullMeasurableSet
              (by rw [unitMeasure_dyadicUnion]; exact ENNReal.ofReal_lt_top.ne)
        _ ≤ unitMeasure (dyadicUnion lvl Bad) -
              ENNReal.ofReal ((1 / 16 : ℝ) * ((Bad.card : ℝ) / ((2 ^ lvl : ℕ) : ℝ))) :=
            tsub_le_tsub_left hgood_ge _
        _ = (15 / 16 : ℝ≥0∞) * unitMeasure (dyadicUnion lvl Bad) := by
            rw [unitMeasure_dyadicUnion, ← ENNReal.ofReal_sub _ (by positivity)]
            have h15 : (15 / 16 : ℝ≥0∞) = ENNReal.ofReal (15 / 16 : ℝ) := by
              rw [ENNReal.ofReal_div_of_pos (by norm_num)]; norm_num
            rw [h15, ← ENNReal.ofReal_mul (by norm_num)]; congr 1; ring
  exact ⟨hG_err_meas, hG_err_meas_le, hBadNext_sub, hcontr⟩

/-- Single inductive orthonormal extension step for Banach's divergence construction. -/
theorem single_banach_block {f : L2Unit} (hf : f ≠ 0)
    (d : ℕ) (v : Fin d → L2Unit) (lvl : ℕ)
    (hv : Orthonormal ℝ v) (hv_span : ∀ i : Fin d, v i ∈ haarSpan lvl)
    (Bad : Finset (Fin (2 ^ lvl)))
    (M : ℝ) {ε₀ : ℝ} (hε₀_pos : 0 < ε₀) (hε₀_le : ε₀ ≤ 1)
    {η : ℝ} {δ : ℝ} (hδ_pos : 0 < δ) (hδ_le : δ ≤ 1 / 8)
    (hδ_sq : δ ^ 2 * ‖f‖ ^ 2 ≤ η) {τ : ℝ} (hτ_pos : 0 < τ)
    (hrem_pos : 0 < ‖f - ∑ i : Fin d, inner ℝ (v i) f • v i‖ ^ 2) :
    ∃ (d' : ℕ) (v' : Fin d' → L2Unit) (lvl' : ℕ) (hgt : d < d')
      (BadNext : Finset (Fin (2 ^ lvl'))) (G_err : Set ℝ),
      Orthonormal ℝ v' ∧ (∀ i : Fin d', v' i ∈ haarSpan lvl') ∧
      (∀ i : Fin d, v' ⟨i.val, Nat.lt_trans i.isLt hgt⟩ = v i) ∧
      ‖f - ∑ i : Fin d, inner ℝ (v i) f • v i‖ ^ 2 - η ≤
        ‖f - ∑ i : Fin d', inner ℝ (v' i) f • v' i‖ ^ 2 ∧
      (1 ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin d' ↦ d ≤ i.val),
        |inner ℝ f (v' i)| ^ (2 - ε₀)) ∧
      MeasurableSet G_err ∧ unitMeasure G_err ≤ ENNReal.ofReal τ ∧
      dyadicUnion lvl Bad \ dyadicUnion lvl' BadNext ⊆
        {x ∈ Set.Ioc (0 : ℝ) 1 | x ∉ G_err →
          ∃ n ∈ Set.Icc d d',
            M ≤ |∑ i ∈ Finset.univ.filter (fun i : Fin d' ↦ i.val < n),
              inner ℝ f (v' i) * (v' i : ℝ → ℝ) x|} ∧
      dyadicUnion lvl' BadNext ⊆ dyadicUnion lvl Bad ∧
      unitMeasure (dyadicUnion lvl' BadNext) ≤
        (15 / 16 : ℝ≥0∞) * unitMeasure (dyadicUnion lvl Bad) := by
  have hf_norm_pos : 0 < ‖f‖ := norm_pos_iff.mpr hf
  let g : L2Unit := f - ∑ i : Fin d, inner ℝ (v i) f • v i
  have hg_pos : 0 < ‖g‖ := by have : 0 < ‖g‖ ^ 2 := hrem_pos; nlinarith [norm_nonneg g]
  have hg_ne : g ≠ 0 := norm_pos_iff.mp hg_pos
  have hg_le_f : ‖g‖ ≤ ‖f‖ := by
    have hpyth : ‖f‖ ^ 2 = ‖g‖ ^ 2 + ∑ i : Fin d, (inner ℝ (v i) f) ^ 2 := by
      dsimp [g]; rw [norm_sub_sq_real, inner_sum]; simp only [inner_smul_right, real_inner_comm f]
      have h3 : ‖∑ i : Fin d, inner ℝ f (v i) • v i‖ ^ 2 =
          ∑ i : Fin d, inner ℝ f (v i) * inner ℝ f (v i) := by
        rw [← real_inner_self_eq_norm_sq, inner_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [inner_smul_right, sum_inner]
        simp only [inner_smul_left, RCLike.conj_to_real, orthonormal_inner_eq_ite hv,
          mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      rw [h3]; simp only [sq]; ring
    have hsum_nn : 0 ≤ ∑ i : Fin d, (inner ℝ (v i) f) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    nlinarith only [norm_nonneg g, norm_nonneg f, hpyth, hsum_nn]
  have hgv : ∀ i : Fin d, inner ℝ (v i) g = 0 := fun i ↦ by
    dsimp [g]; rw [inner_sub_right]
    simp only [inner_sum, inner_smul_right, orthonormal_inner_eq_ite hv, mul_ite, mul_one,
      mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, sub_self]
  let τ' : ℝ := min τ ((1 / 16 : ℝ) * (1 / 2 : ℝ) ^ lvl)
  have hτ'_pos : 0 < τ' := by dsimp [τ']; positivity
  obtain ⟨K_err, hK_err⟩ : ∃ K_err : ℕ, 1 ≤ K_err ∧ (‖f‖ ^ 2 + 1) / ((K_err : ℝ) ^ 2) ≤ τ' / 2 := by
    obtain ⟨K₀, hK₀⟩ := exists_nat_gt (Real.sqrt ((‖f‖ ^ 2 + 1) / (τ' / 2)))
    refine ⟨max 1 K₀, le_max_left _ _, ?_⟩
    rw [div_le_iff₀ (sq_pos_of_pos (by positivity)), mul_comm, ← div_le_iff₀ (by positivity)]
    have hle : Real.sqrt ((‖f‖ ^ 2 + 1) / (τ' / 2)) ≤ ((max 1 K₀ : ℕ) : ℝ) :=
      hK₀.le.trans (Nat.cast_le.mpr (le_max_right 1 K₀))
    have hsq := mul_self_le_mul_self (Real.sqrt_nonneg _) hle
    rwa [Real.mul_self_sqrt (by positivity), ← sq] at hsq
  let cMin : ℝ := (‖g‖ / 4) * δ
  have hcMin_pos : 0 < cMin := by positivity
  have hpow_rpow : ∀ s : ℕ, ((2 ^ s : ℕ) : ℝ) * (cMin / Real.sqrt ((2 ^ s : ℕ) : ℝ)) ^ (2 - ε₀) =
      (cMin ^ (2 - ε₀)) * ((2 : ℝ) ^ ((ε₀ / 2) * (s : ℝ))) := fun s ↦ by
    have hNs : ((2 ^ s : ℕ) : ℝ) = (2 : ℝ) ^ (s : ℝ) := by
      rw [Nat.cast_pow, Nat.cast_ofNat, Real.rpow_natCast]
    rw [hNs, div_eq_mul_inv, Real.mul_rpow hcMin_pos.le (by positivity), Real.sqrt_eq_rpow,
      ← Real.rpow_mul zero_le_two, ← Real.rpow_neg zero_le_two, ← Real.rpow_mul zero_le_two,
      ← mul_assoc, mul_comm ((2 : ℝ) ^ (s : ℝ)) _, mul_assoc, ← Real.rpow_add zero_lt_two]
    congr 2; ring
  obtain ⟨R₀, hR₀_ge, hR₀_amp, hR₀_sum⟩ : ∃ R₀ : ℕ, 2 ≤ R₀ ∧
      |M| + (K_err : ℝ) + δ * ‖f‖ * (K_err : ℝ) ≤
        (cMin * Real.sqrt 2 / 64) * Real.log ((2 ^ (R₀ - 1) : ℕ) : ℝ) ∧
      1 ≤ ((2 ^ R₀ : ℕ) : ℝ) * (cMin / Real.sqrt ((2 ^ R₀ : ℕ) : ℝ)) ^ (2 - ε₀) := by
    have ht1 : Tendsto (fun s : ℕ ↦ (cMin * Real.sqrt 2 / 64) * Real.log ((2 ^ (s - 1) : ℕ) : ℝ))
        atTop atTop :=
      Tendsto.const_mul_atTop (by positivity) (Real.tendsto_log_atTop.comp
        (tendsto_natCast_atTop_atTop.comp (Filter.tendsto_atTop_atTop.mpr fun B ↦
          ⟨B + 1, fun s hs ↦ le_trans (by omega : B ≤ s - 1) Nat.lt_two_pow_self.le⟩)))
    have ht2 : Tendsto (fun s : ℕ ↦
        ((2 ^ s : ℕ) : ℝ) * (cMin / Real.sqrt ((2 ^ s : ℕ) : ℝ)) ^ (2 - ε₀)) atTop atTop := by
      simp_rw [hpow_rpow]; refine Tendsto.const_mul_atTop (Real.rpow_pos_of_pos hcMin_pos _) ?_
      have hlog : 0 < Real.log 2 * (ε₀ / 2) := mul_pos (Real.log_pos one_lt_two) (by positivity)
      exact (Real.tendsto_exp_atTop.comp
        (Tendsto.const_mul_atTop hlog tendsto_natCast_atTop_atTop)).congr fun s ↦ by
        dsimp only [Function.comp_apply]; rw [Real.rpow_def_of_pos zero_lt_two, mul_assoc]
    obtain ⟨s₁, hs₁⟩ := eventually_atTop.mp
      (ht1.eventually_ge_atTop (|M| + (K_err : ℝ) + δ * ‖f‖ * (K_err : ℝ)))
    obtain ⟨s₂, hs₂⟩ := eventually_atTop.mp (ht2.eventually_ge_atTop 1)
    refine ⟨max 2 (max s₁ s₂), le_max_left _ _,
      hs₁ _ ((le_max_left s₁ s₂).trans (le_max_right 2 _)),
      hs₂ _ ((le_max_right s₁ s₂).trans (le_max_right 2 _))⟩
  let L₀ := max (lvl + 5) R₀
  let g_proj : L2Unit := ∑ k ∈ Finset.range (2 ^ L₀), inner ℝ (haarLp k) g • haarLp k
  let g_rem : L2Unit := g - g_proj
  have hg_rem_orth : ∀ k < 2 ^ L₀, inner ℝ (haarLp k) g_rem = 0 := fun k hk ↦ by
    dsimp [g_rem, g_proj]; rw [inner_sub_right]
    simp only [inner_sum, inner_smul_right, orthonormal_inner_eq_ite orthonormal_haarLp,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_range.mpr hk, ↓reduceIte, sub_self]
  have hg_proj_mem : g_proj ∈ haarSpan L₀ :=
    Submodule.sum_mem _ fun k hk ↦
      Submodule.smul_mem _ _ (mem_haarSpan_of_lt (Finset.mem_range.mp hk))
  have hg_rem_norm : ‖g‖ ≤ ‖g_rem‖ + ‖g_proj‖ := by
    calc ‖g‖ = ‖g_rem + g_proj‖ := by dsimp [g_rem]; rw [sub_add_cancel]
      _ ≤ ‖g_rem‖ + ‖g_proj‖ := norm_add_le _ _
  have horth_v_of_low : ∀ (u : L2Unit),
      (∀ k < 2 ^ L₀, inner ℝ (haarLp k) u = 0) → ∀ i : Fin d, inner ℝ (v i) u = 0 := fun u hu i ↦
    inner_eq_zero_of_mem_haarSpan hu (haarSpan_mono (by omega) (hv_span i))
  obtain ⟨L, hL_ge, û₀, hû₀_norm, hv_û₀, hû₀_span, hu_û₀⟩ :
      ∃ L ≥ L₀, ∃ û₀ : L2Unit, ‖û₀‖ = 1 ∧ (∀ i : Fin d, inner ℝ (v i) û₀ = 0) ∧
        û₀ ∈ haarSpan (L + 1) ∧ (1 / 4 : ℝ) * ‖g‖ ≤ inner ℝ g û₀ := by
    by_cases hproj_big : (1 / 2 : ℝ) * ‖g‖ ≤ ‖g_proj‖
    · have hgp_orth_v : ∀ i : Fin d, inner ℝ (v i) g_proj = 0 := fun i ↦ by
        have hdiff_i := horth_v_of_low g_rem hg_rem_orth i
        have h1 := hgv i; dsimp [g_rem] at hdiff_i; rw [inner_sub_right] at hdiff_i
        linarith only [h1, hdiff_i]
      have hgp_pos : 0 < ‖g_proj‖ := by linarith only [hg_pos, hproj_big]
      refine ⟨L₀, le_rfl, ‖g_proj‖⁻¹ • g_proj, ?_, ?_,
        haarSpan_mono (Nat.le_succ L₀) (Submodule.smul_mem _ _ hg_proj_mem), ?_⟩
      · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hgp_pos),
          inv_mul_cancel₀ hgp_pos.ne']
      · intro i; rw [inner_smul_right, hgp_orth_v i, mul_zero]
      · rw [inner_smul_right]
        have hgp_inn : inner ℝ g g_proj = ‖g_proj‖ ^ 2 := by
          dsimp [g_proj]; rw [← real_inner_self_eq_norm_sq, inner_sum, inner_sum]
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          rw [inner_smul_right, inner_smul_right, sum_inner]
          simp only [inner_smul_left, RCLike.conj_to_real,
            orthonormal_inner_eq_ite orthonormal_haarLp, mul_ite, mul_one, mul_zero,
            Finset.sum_ite_eq', hk, ↓reduceIte, real_inner_comm g]
        rw [hgp_inn, sq, inv_mul_cancel_left₀ hgp_pos.ne']; linarith only [hproj_big, norm_nonneg g]
    · push Not at hproj_big
      have hg_rem_ne : g_rem ≠ 0 := fun h0 ↦ by
        rw [h0, norm_zero, zero_add] at hg_rem_norm
        linarith only [hg_rem_norm, hproj_big, norm_nonneg g]
      obtain ⟨L, hL_gt, û₀, hû₀_norm, hû₀_low, hû₀_sp, hu_û₀_rem⟩ :=
        exists_haar_span_approx hg_rem_ne L₀ hg_rem_orth
      refine ⟨L, hL_gt.le, û₀, hû₀_norm, horth_v_of_low û₀ hû₀_low, hû₀_sp, ?_⟩
      have hgp_û₀ : inner ℝ g_proj û₀ = 0 := by
        dsimp [g_proj]; rw [sum_inner]; exact Finset.sum_eq_zero fun k hk ↦ by
          rw [inner_smul_left, RCLike.conj_to_real, hû₀_low k (Finset.mem_range.mp hk), mul_zero]
      have hsub : inner ℝ g_rem û₀ = inner ℝ g û₀ - inner ℝ g_proj û₀ :=
        inner_sub_left g g_proj û₀
      linarith only [hsub, hgp_û₀, hu_û₀_rem, hg_rem_norm, hproj_big]
  obtain ⟨N, hN_def⟩ : ∃ N, N = 2 ^ L := ⟨_, rfl⟩
  obtain ⟨M2, hM2_def⟩ : ∃ M2, M2 = 2 ^ (L + 1) := ⟨_, rfl⟩
  have hN_pos : 0 < N := by rw [hN_def]; positivity
  have hM2_eq : M2 = 2 * N := by rw [hM2_def, hN_def, pow_succ']
  obtain ⟨z, zRaw, activeHalf, hz_orth, hz_orth_span, hz_span, hfz, hz_coe,
    hzRaw_zero_outside, hactive_half, hzRaw_meas⟩ := single_banach_z_family f L M2 hM2_def
  let B : Matrix (Fin N) (Fin N) ℝ :=
    Matrix.of fun i j ↦ (1 / 32 : ℝ) / ((j.val : ℝ) - (i.val : ℝ) + 1 / 2)
  let J : Matrix (Fin N) (Fin N) ℝ := Matrix.of fun _ _ ↦ δ ^ 2 / (N : ℝ)
  let S : Matrix (Fin N) (Fin N) ℝ := 1 - J - B * Matrix.transpose B
  have hS_psd : S.PosSemidef := schur_complement_posSemidef N hN_pos hδ_pos hδ_le
  let C : Matrix (Fin N) (Fin N) ℝ := CFC.sqrt S
  have hBC : B * Matrix.transpose B + C * Matrix.transpose C = 1 - J := by
    have h1 := Matrix.PosSemidef.sqrt_mul_transpose_sqrt hS_psd
    dsimp [C, S] at h1 ⊢; rw [h1]; abel
  have h2N : 2 * (N / 2) = N :=
    Nat.mul_div_cancel' (by rw [hN_def]; exact dvd_pow_self 2 (by omega))
  let goodK : Finset (Fin M2) := Finset.univ.filter fun k : Fin M2 ↦ N / 2 ≤ k.val ∧ k.val < N
  have hgoodK_eq : goodK = (Finset.range (N / 2)).attach.image (fun t ↦ ⟨N / 2 + t.1, by
      have := hM2_eq; have := Finset.mem_range.mp t.2; omega⟩) := by
    ext k; simp only [goodK, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
      Finset.mem_attach, Subtype.exists, Finset.mem_range, Fin.ext_iff]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨k.val - N / 2, by omega, by omega⟩, fun ⟨t, ht, heq⟩ ↦ by omega⟩
  have hgoodK_card : goodK.card = N / 2 := by
    rw [hgoodK_eq, Finset.card_image_of_injective _ (fun a b h ↦ by
      have hv : N / 2 + a.1 = N / 2 + b.1 := congrArg Fin.val h; exact Subtype.ext (by omega)),
      Finset.card_attach, Finset.card_range]
  let Q_sub : ℕ := 2 ^ (L + 1 - lvl)
  have hQ_pos : 0 < Q_sub := by dsimp [Q_sub]; positivity
  have hM2_split : 2 ^ lvl * Q_sub = M2 := by
    rw [hM2_def]; dsimp [Q_sub]; rw [← pow_add]; congr 1; omega
  have h2_lvl'_nat : 2 ^ (L + 3) = 2 ^ lvl * (4 * Q_sub) := by
    have hm : 2 ^ (L + 3) = 4 * 2 ^ (L + 1) := by ring
    rw [hm, ← hM2_def, ← hM2_split]; ring
  let BadSub : Finset (Fin M2) := Finset.univ.filter fun k : Fin M2 ↦
    ⟨k.val / Q_sub, Nat.div_lt_of_lt_mul (by clear * - k hM2_split; linarith [k.isLt])⟩ ∈ Bad
  let fSub : Fin (2 ^ lvl) → Finset (Fin M2) := fun r ↦
    (Finset.range Q_sub).attach.image fun q ↦ ⟨r.val * Q_sub + q.1, by
      have hr := r.isLt; have hq := Finset.mem_range.mp q.2
      clear * - hr hq hM2_split; nlinarith⟩
  have hBadSub_eq : BadSub = Bad.biUnion fSub := by
    ext k; simp only [BadSub, fSub, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_biUnion, Finset.mem_image, Finset.mem_attach, Subtype.exists, Finset.mem_range,
      Fin.ext_iff]
    constructor
    · intro hk
      refine ⟨⟨k.val / Q_sub, Nat.div_lt_of_lt_mul (by linarith [k.isLt])⟩, hk,
        k.val % Q_sub, Nat.mod_lt _ hQ_pos, by linarith [Nat.div_add_mod k.val Q_sub]⟩
    · rintro ⟨r, hr, q, hq, heq⟩
      have hdiv : k.val / Q_sub = r.val := by
        rw [← heq, mul_comm, Nat.mul_add_div hQ_pos, Nat.div_eq_of_lt hq, add_zero]
      convert hr
  have hBadSub_card : BadSub.card = Bad.card * Q_sub := by
    have hfSub_card : ∀ r : Fin (2 ^ lvl), (fSub r).card = Q_sub := fun r ↦ by
      dsimp [fSub]
      rw [Finset.card_image_of_injective _ (fun a b h ↦ by
        have hv : r.val * Q_sub + a.1 = r.val * Q_sub + b.1 := congrArg Fin.val h
        exact Subtype.ext (by omega)), Finset.card_attach, Finset.card_range]
    rw [hBadSub_eq, Finset.card_biUnion]
    · simp only [hfSub_card, Finset.sum_const, smul_eq_mul]
    · intro r₁ _ r₂ _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
      rintro k hk₁ hk₂; dsimp [fSub] at hk₁ hk₂
      rcases Finset.mem_image.mp hk₁ with ⟨q₁, _, rfl⟩
      rcases Finset.mem_image.mp hk₂ with ⟨q₂, _, heq⟩
      have hval : r₁.val * Q_sub + q₁.1 = r₂.val * Q_sub + q₂.1 := (congrArg Fin.val heq).symm
      have hq₁' := Finset.mem_range.mp q₁.2; have hq₂' := Finset.mem_range.mp q₂.2
      have hr : r₁.val = r₂.val := by
        have h1 : (r₁.val * Q_sub + q₁.1) / Q_sub = r₁.val := by
          rw [mul_comm, Nat.mul_add_div hQ_pos, Nat.div_eq_of_lt hq₁', add_zero]
        have h2 : (r₂.val * Q_sub + q₂.1) / Q_sub = r₂.val := by
          rw [mul_comm, Nat.mul_add_div hQ_pos, Nat.div_eq_of_lt hq₂', add_zero]
        rw [← h1, ← h2, hval]
      exact hne (Fin.ext hr)
  obtain ⟨eGood, -⟩ : ∃ e : Fin (N / 2) ≃ goodK, True :=
    ⟨(goodK.equivFinOfCardEq hgoodK_card).symm, trivial⟩
  obtain ⟨eBadSub, -⟩ : ∃ e : Fin BadSub.card ≃ BadSub, True :=
    ⟨(BadSub.equivFinOfCardEq rfl).symm, trivial⟩
  let m_match : ℕ := min (N / 2) BadSub.card
  let A : Finset (Fin M2) := (Finset.range m_match).attach.image fun t ↦
    (eGood ⟨t.1, lt_of_lt_of_le (Finset.mem_range.mp t.2) (min_le_left _ _)⟩).1
  let B_sub : Finset (Fin M2) := (Finset.range m_match).attach.image fun t ↦
    (eBadSub ⟨t.1, lt_of_lt_of_le (Finset.mem_range.mp t.2) (min_le_right _ _)⟩).1
  have hA_sub : A ⊆ goodK := fun k hk ↦ by
    rcases Finset.mem_image.mp hk with ⟨t, _, heq⟩; rw [← heq]; exact (eGood _).2
  have hB_sub : B_sub ⊆ BadSub := fun k hk ↦ by
    rcases Finset.mem_image.mp hk with ⟨t, _, heq⟩; rw [← heq]; exact (eBadSub _).2
  have hA_card : A.card = m_match := by
    dsimp [A]; exact (Finset.card_image_of_injective _ fun a b h ↦ Subtype.ext (Fin.mk.inj
      (eGood.injective (Subtype.ext h)))).trans (by simp)
  have hB_card : B_sub.card = m_match := by
    dsimp [B_sub]; exact (Finset.card_image_of_injective _ fun a b h ↦ Subtype.ext (Fin.mk.inj
      (eBadSub.injective (Subtype.ext h)))).trans (by simp)
  have hcard_sdiff : ∀ S : Finset (Fin M2), S.card = m_match →
      (Finset.univ \ S : Finset (Fin M2)).card = M2 - m_match := fun S hS ↦ by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, hS]
  let eAB : A ≃ B_sub :=
    (A.equivFinOfCardEq hA_card).trans (B_sub.equivFinOfCardEq hB_card).symm
  let eAcBc : (Finset.univ \ A : Finset (Fin M2)) ≃ (Finset.univ \ B_sub : Finset (Fin M2)) :=
    ((Finset.univ \ A).equivFinOfCardEq (hcard_sdiff A hA_card)).trans
      ((Finset.univ \ B_sub).equivFinOfCardEq (hcard_sdiff B_sub hB_card)).symm
  let σ_bad : Fin M2 ≃ Fin M2 :=
    { toFun := fun k ↦ if hk : k ∈ A then (eAB ⟨k, hk⟩).1
        else (eAcBc ⟨k, Finset.mem_sdiff.mpr ⟨Finset.mem_univ k, hk⟩⟩).1
      invFun := fun y ↦ if hy : y ∈ B_sub then (eAB.symm ⟨y, hy⟩).1
        else (eAcBc.symm ⟨y, Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, hy⟩⟩).1
      left_inv := fun k ↦ by
        by_cases hk : k ∈ A
        · simp [hk, (eAB ⟨k, hk⟩).2]
        · have hy : (eAcBc ⟨k, Finset.mem_sdiff.mpr ⟨Finset.mem_univ k, hk⟩⟩).1 ∉ B_sub :=
            (Finset.mem_sdiff.mp (eAcBc ⟨k, Finset.mem_sdiff.mpr ⟨Finset.mem_univ k, hk⟩⟩).2).2
          simp [hk, hy]
      right_inv := fun y ↦ by
        by_cases hy : y ∈ B_sub
        · simp [hy, (eAB.symm ⟨y, hy⟩).2]
        · have hk : (eAcBc.symm ⟨y, Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, hy⟩⟩).1 ∉ A :=
            (Finset.mem_sdiff.mp (eAcBc.symm ⟨y, Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, hy⟩⟩).2).2
          simp [hy, hk] }
  have hσ_A : ∀ k ∈ A, σ_bad k ∈ BadSub := fun k hk ↦ by
    simp only [σ_bad, Equiv.coe_fn_mk, hk, ↓reduceDIte]; exact hB_sub (eAB ⟨k, hk⟩).2
  let z' : Fin M2 → L2Unit := fun k ↦ z (σ_bad k)
  have hz'_orth : Orthonormal ℝ z' := hz_orth.comp (f := σ_bad) σ_bad.injective
  have hz'_orth_span : ∀ (k : Fin M2) (u : L2Unit), u ∈ haarSpan (L + 1) → inner ℝ (z' k) u = 0 :=
    fun k u hu ↦ hz_orth_span (σ_bad k) u hu
  have hz'_span : ∀ k : Fin M2, z' k ∈ haarSpan (L + 3) := fun k ↦ hz_span (σ_bad k)
  have hfz' : ∀ k : Fin M2, inner ℝ f (z' k) = 0 := fun k ↦ hfz (σ_bad k)
  let eM2 : Fin (N + N) ≃ Fin M2 := finCongr (by omega : N + N = M2)
  have heM2_val : ∀ k : Fin (N + N), (eM2 k).val = k.val := fun _ ↦ rfl
  let ψ : Fin N → L2Unit := fun i ↦
    (δ / Real.sqrt (N : ℝ)) • û₀ + (∑ j : Fin N, B i j • z' (eM2 (Fin.castAdd N j))) +
      (∑ j : Fin N, C i j • z' (eM2 (Fin.natAdd N j)))
  have hψ_orth : Orthonormal ℝ ψ := by
    have hinner_ψ : ∀ i₁ i₂ : Fin N,
        inner ℝ (ψ i₁) (ψ i₂) = (1 : Matrix (Fin N) (Fin N) ℝ) i₁ i₂ := fun i₁ i₂ ↦ by
      dsimp [ψ]
      simp only [inner_add_left, inner_add_right, sum_inner, inner_sum, inner_smul_left,
        inner_smul_right, RCLike.conj_to_real, real_inner_self_eq_norm_sq, hû₀_norm, one_pow,
        real_inner_comm _ û₀]
      have h01 : ∀ j₁ j₂ : Fin N,
          inner ℝ (z' (eM2 (Fin.castAdd N j₁))) (z' (eM2 (Fin.natAdd N j₂))) = 0 :=
        fun j₁ j₂ ↦ hz'_orth.2 fun h ↦ by
          have := congrArg Fin.val (eM2.injective h); rw [Fin.val_castAdd, Fin.val_natAdd] at this
          omega
      have h10 : ∀ j₁ j₂ : Fin N,
          inner ℝ (z' (eM2 (Fin.natAdd N j₁))) (z' (eM2 (Fin.castAdd N j₂))) = 0 :=
        fun j₁ j₂ ↦ by rw [real_inner_comm]; exact h01 j₂ j₁
      have h00 : ∀ j₁ j₂ : Fin N,
          inner ℝ (z' (eM2 (Fin.castAdd N j₁))) (z' (eM2 (Fin.castAdd N j₂))) =
            if j₁ = j₂ then 1 else 0 := fun j₁ j₂ ↦ by
        by_cases h : j₁ = j₂
        · subst h; simp [hz'_orth.1]
        · simp only [h, ↓reduceIte]
          exact hz'_orth.2 fun heq ↦ h (Fin.ext (by
            have hv := congrArg Fin.val (eM2.injective heq)
            rwa [Fin.val_castAdd, Fin.val_castAdd] at hv))
      have h11 : ∀ j₁ j₂ : Fin N,
          inner ℝ (z' (eM2 (Fin.natAdd N j₁))) (z' (eM2 (Fin.natAdd N j₂))) =
            if j₁ = j₂ then 1 else 0 := fun j₁ j₂ ↦ by
        by_cases h : j₁ = j₂
        · subst h; simp [hz'_orth.1]
        · simp only [h, ↓reduceIte]
          exact hz'_orth.2 fun heq ↦ h (Fin.ext (by
            have hv := congrArg Fin.val (eM2.injective heq)
            rw [Fin.val_natAdd, Fin.val_natAdd] at hv; omega))
      have hu_z' : ∀ k : Fin M2, inner ℝ (z' k) û₀ = 0 := fun k ↦ hz'_orth_span k û₀ hû₀_span
      simp only [hu_z', h01, h10, h00, h11, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte, zero_add]
      have hmat := congrFun (congrFun hBC i₁) i₂
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.mul_apply, Matrix.transpose_apply,
        J, Matrix.of_apply] at hmat
      have hd : (δ / Real.sqrt (N : ℝ)) * (δ / Real.sqrt (N : ℝ)) = δ ^ 2 / (N : ℝ) := by
        rw [div_mul_div_comm, ← sq, Real.mul_self_sqrt (by positivity)]
      have hsum_comm : ∑ x : Fin N, (B i₂ x * B i₁ x + C i₂ x * C i₁ x) =
          (∑ x : Fin N, B i₁ x * B i₂ x) + (∑ x : Fin N, C i₁ x * C i₂ x) := by
        rw [Finset.sum_add_distrib]
        congr 1 <;> refine Finset.sum_congr rfl fun x _ ↦ mul_comm _ _
      simp only [Finset.sum_const_zero, add_zero, zero_add]
      rw [hd, add_assoc, ← Finset.sum_add_distrib, hsum_comm, hmat]; ring
    refine ⟨fun i ↦ ?_, fun {i₁ i₂} hne ↦ ?_⟩
    · have h1 := hinner_ψ i i; rw [real_inner_self_eq_norm_sq, Matrix.one_apply_eq] at h1
      have hnn : 0 ≤ ‖ψ i‖ := norm_nonneg (ψ i); nlinarith only [h1, hnn]
    · change inner ℝ (ψ i₁) (ψ i₂) = 0; rw [hinner_ψ i₁ i₂, Matrix.one_apply_ne hne]
  have hf_ψ : ∀ i : Fin N, inner ℝ f (ψ i) = (δ / Real.sqrt (N : ℝ)) * inner ℝ g û₀ := fun i ↦ by
    dsimp [ψ]
    simp only [inner_add_right, inner_sum, inner_smul_right, hfz', mul_zero,
      Finset.sum_const_zero, add_zero]
    rw [show inner ℝ f û₀ = inner ℝ g û₀ by
      dsimp [g]; rw [inner_sub_left, sum_inner, Finset.sum_eq_zero (fun k _ ↦ by
        rw [inner_smul_left, RCLike.conj_to_real, hv_û₀ k, mul_zero]), sub_zero]]
  let d' := d + N; let v' : Fin d' → L2Unit := Fin.append v ψ; let lvl' := L + 3
  have hgt : d < d' := Nat.lt_add_of_pos_right hN_pos
  have hv'_orth : Orthonormal ℝ v' := by
    have hv_z : ∀ (i : Fin d) (k : Fin M2), inner ℝ (v i) (z' k) = 0 := fun i k ↦ by
      rw [real_inner_comm]; exact hz'_orth_span k (v i) (haarSpan_mono (by omega) (hv_span i))
    have hv_ψ : ∀ (i : Fin d) (j : Fin N), inner ℝ (v i) (ψ j) = 0 := fun i j ↦ by
      dsimp [ψ]
      simp only [inner_add_right, inner_sum, inner_smul_right, hv_û₀, hv_z, mul_zero,
        Finset.sum_const_zero, add_zero]
    refine ⟨fun k ↦ Fin.addCases (fun i ↦ by simp only [v', Fin.append_left]; exact hv.1 i)
        (fun j ↦ by simp only [v', Fin.append_right]; exact hψ_orth.1 j) k, fun {k₁ k₂} hne ↦ ?_⟩
    revert hne
    refine Fin.addCases (fun i₁ ↦ Fin.addCases
        (fun i₂ hne ↦ by
          simp only [v', Fin.append_left]; exact hv.2 fun h ↦ hne (congrArg (Fin.castAdd N) h))
        (fun j₂ _ ↦ by simp only [v', Fin.append_left, Fin.append_right, hv_ψ]) k₂)
      (fun j₁ ↦ Fin.addCases
        (fun i₂ _ ↦ by
          simp only [v', Fin.append_left, Fin.append_right]; rw [real_inner_comm]
          exact hv_ψ i₂ j₁)
        (fun j₂ hne ↦ by
          simp only [v', Fin.append_right]; exact hψ_orth.2 fun h ↦ hne (congrArg (Fin.natAdd d) h))
        k₂)
      k₁
  have hv'_span : ∀ k : Fin d', v' k ∈ haarSpan lvl' := fun k ↦ by
    refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
    · simp only [v', Fin.append_left]; exact haarSpan_mono (by omega) (hv_span i)
    · simp only [v', Fin.append_right, ψ]
      exact Submodule.add_mem _ (Submodule.add_mem _
        (Submodule.smul_mem _ _ (haarSpan_mono (by omega) hû₀_span))
        (Submodule.sum_mem _ fun _ _ ↦ Submodule.smul_mem _ _ (hz'_span _)))
        (Submodule.sum_mem _ fun _ _ ↦ Submodule.smul_mem _ _ (hz'_span _))
  have hv'_ext : ∀ i : Fin d, v' ⟨i.val, Nat.lt_trans i.isLt hgt⟩ = v i := Fin.append_left v ψ
  have hrem' : ‖g‖ ^ 2 - η ≤ ‖f - ∑ k : Fin d', inner ℝ (v' k) f • v' k‖ ^ 2 := by
    have hsplit_sum : ∑ k : Fin d', inner ℝ (v' k) f • v' k =
        (∑ i : Fin d, inner ℝ (v i) f • v i) + (∑ j : Fin N, inner ℝ (ψ j) f • ψ j) := by
      have hs := Fin.sum_univ_add (fun k : Fin (d + N) ↦ inner ℝ (v' k) f • v' k)
      simpa only [v', Fin.append_left, Fin.append_right] using hs
    have hdiff_eq : f - ∑ k : Fin d', inner ℝ (v' k) f • v' k =
        g - ∑ j : Fin N, inner ℝ (ψ j) f • ψ j := by rw [hsplit_sum]; dsimp [g]; abel
    have hpyth : ‖g - ∑ j : Fin N, inner ℝ (ψ j) f • ψ j‖ ^ 2 =
        ‖g‖ ^ 2 - ∑ j : Fin N, (inner ℝ (ψ j) f) ^ 2 := by
      rw [norm_sub_sq_real, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
        inner_sum, sum_inner]
      simp only [inner_sum, inner_smul_left, inner_smul_right, RCLike.conj_to_real,
        orthonormal_inner_eq_ite hψ_orth, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
        Finset.mem_univ, ↓reduceIte, sq]
      have hgψ : ∀ j : Fin N, inner ℝ g (ψ j) = inner ℝ (ψ j) f := fun j ↦ by
        rw [real_inner_comm]; dsimp [g]; rw [inner_sub_right, inner_sum]
        rw [Finset.sum_eq_zero fun i _ ↦ by
          have := hv'_orth.2 (show (Fin.natAdd d j : Fin d') ≠ Fin.castAdd N i by
            intro h; have := congrArg Fin.val h; rw [Fin.val_natAdd, Fin.val_castAdd] at this
            omega)
          simp only [v', Fin.append_left, Fin.append_right] at this
          rw [inner_smul_right, this, mul_zero], sub_zero]
      simp only [hgψ]; ring
    rw [hdiff_eq, hpyth]
    have hinner_f_ψ : ∀ j : Fin N,
        (inner ℝ (ψ j) f) ^ 2 ≤ (δ ^ 2 * ‖g‖ ^ 2) / (N : ℝ) := fun j ↦ by
      rw [real_inner_comm, hf_ψ j, mul_pow, div_pow, Real.sq_sqrt (by positivity),
        div_mul_eq_mul_div]
      have hcs : |inner ℝ g û₀| ≤ ‖g‖ := by simpa [hû₀_norm] using abs_real_inner_le_norm g û₀
      have hsq_le : (inner ℝ g û₀) ^ 2 ≤ ‖g‖ ^ 2 :=
        by nlinarith only [abs_nonneg (inner ℝ g û₀), sq_abs (inner ℝ g û₀), hcs]
      gcongr
    have hsum_le : ∑ j : Fin N, (inner ℝ (ψ j) f) ^ 2 ≤ η := by
      calc ∑ j : Fin N, (inner ℝ (ψ j) f) ^ 2 ≤ ∑ _j : Fin N, (δ ^ 2 * ‖g‖ ^ 2) / (N : ℝ) :=
            Finset.sum_le_sum fun j _ ↦ hinner_f_ψ j
        _ = δ ^ 2 * ‖g‖ ^ 2 := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            exact mul_div_cancel₀ _ (by positivity)
        _ ≤ δ ^ 2 * ‖f‖ ^ 2 := by gcongr
        _ ≤ η := hδ_sq
    linarith only [hsum_le]
  have hsum_rpow : 1 ≤ ∑ k ∈ Finset.univ.filter (fun k : Fin d' ↦ d ≤ k.val),
      |inner ℝ f (v' k)| ^ (2 - ε₀) := by
    have hbi : Finset.univ.filter (fun k : Fin d' ↦ d ≤ k.val) =
        Finset.image (Fin.natAdd d) Finset.univ := by
      ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      exact ⟨fun hk ↦ ⟨⟨k.val - d, by omega⟩, Fin.ext (by dsimp; omega)⟩,
        fun ⟨j, hj⟩ ↦ by subst hj; dsimp; omega⟩
    rw [hbi, Finset.sum_image (fun a _ b _ h ↦
      Fin.ext (by have := congrArg Fin.val h; simp only [Fin.val_natAdd] at this; omega))]
    have hterm_ge : ∀ j : Fin N, (cMin / Real.sqrt (N : ℝ)) ^ (2 - ε₀) ≤
        |inner ℝ f (v' (Fin.natAdd d j))| ^ (2 - ε₀) := fun j ↦ by
      simp only [v', Fin.append_right]
      rw [hf_ψ j, div_mul_eq_mul_div, abs_div, abs_of_pos (Real.sqrt_pos.mpr (by positivity))]
      refine Real.rpow_le_rpow (by positivity) ?_ (by linarith only [hε₀_le]); gcongr
      have hgu : cMin ≤ inner ℝ g û₀ * δ := by
        dsimp [cMin]; nlinarith only [norm_nonneg g, hδ_pos, hu_û₀]
      exact (by linarith only [hgu] : cMin ≤ δ * inner ℝ g û₀).trans (le_abs_self _)
    have hmono : ((2 ^ R₀ : ℕ) : ℝ) * (cMin / Real.sqrt ((2 ^ R₀ : ℕ) : ℝ)) ^ (2 - ε₀) ≤
        (N : ℝ) * (cMin / Real.sqrt (N : ℝ)) ^ (2 - ε₀) := by
      rw [hN_def, hpow_rpow R₀, hpow_rpow L]
      refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le one_le_two
        (by gcongr; exact (le_max_right _ _).trans hL_ge)) (by positivity)
    calc 1 ≤ ((2 ^ R₀ : ℕ) : ℝ) * (cMin / Real.sqrt ((2 ^ R₀ : ℕ) : ℝ)) ^ (2 - ε₀) := hR₀_sum
      _ ≤ (N : ℝ) * (cMin / Real.sqrt (N : ℝ)) ^ (2 - ε₀) := hmono
      _ = ∑ _j : Fin N, (cMin / Real.sqrt (N : ℝ)) ^ (2 - ε₀) := by
          simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ j : Fin N, |inner ℝ f (v' (Fin.natAdd d j))| ^ (2 - ε₀) :=
          Finset.sum_le_sum fun j _ ↦ hterm_ge j
  let zRaw' : Fin M2 → ℝ → ℝ := fun k x ↦ zRaw (σ_bad k) x
  let ψRaw : Fin N → ℝ → ℝ := fun j x ↦
    (δ / Real.sqrt (N : ℝ)) * (û₀ : ℝ → ℝ) x +
      (∑ r : Fin N, B j r * zRaw' (eM2 (Fin.castAdd N r)) x) +
      (∑ r : Fin N, C j r * zRaw' (eM2 (Fin.natAdd N r)) x)
  let Sd_fun : ℝ → ℝ := fun x ↦ ∑ i : Fin d, inner ℝ f (v i) * (v i : ℝ → ℝ) x
  let G_ae : Set ℝ := {x : ℝ | (∀ k : Fin M2, (z' k : ℝ → ℝ) x = zRaw' k x) ∧
    (∀ j : Fin N, (ψ j : ℝ → ℝ) x = ψRaw j x) ∧
    ∀ r : ℕ, r ≤ 2 ^ lvl' → x ≠ (r : ℝ) / ((2 ^ lvl' : ℕ) : ℝ)}
  let G_err : Set ℝ := ({x ∈ Set.Ioc (0 : ℝ) 1 | (K_err : ℝ) < |Sd_fun x|} ∪
    {x ∈ Set.Ioc (0 : ℝ) 1 | (K_err : ℝ) < |(û₀ : ℝ → ℝ) x|}) ∪ (Set.Ioc 0 1 \ G_ae)
  let goodCells : Finset (Fin (2 ^ lvl')) :=
    A.biUnion fun k ↦ Finset.image (fun b : Fin 2 ↦
      ⟨2 * (2 * (σ_bad k).val + (activeHalf (σ_bad k)).val) + b.val, by
        have hk : (σ_bad k).val < 2 ^ (L + 1) := (σ_bad k).isLt.trans_eq hM2_def
        have ha := (activeHalf (σ_bad k)).isLt; have hb := b.isLt
        have h4 : 2 ^ lvl' = 4 * 2 ^ (L + 1) := by dsimp [lvl']; ring
        clear * - hk ha hb h4; omega⟩) Finset.univ
  let BadCells' : Finset (Fin (2 ^ lvl')) := Finset.univ.filter fun c : Fin (2 ^ lvl') ↦
    ⟨c.val / (4 * Q_sub), Nat.div_lt_of_lt_mul (by
      clear * - h2_lvl'_nat c; have hc := c.isLt
      rw [mul_comm, ← h2_lvl'_nat]; exact hc)⟩ ∈ Bad
  let BadNext : Finset (Fin (2 ^ lvl')) := BadCells' \ goodCells
  obtain ⟨hG_err_meas, hG_err_meas_le, hsub_bad, hcontr⟩ :=
    single_banach_measure_bounds hû₀_norm d lvl L N M2 Q_sub K_err m_match v hv
      hN_pos hN_def hM2_eq hM2_def hQ_pos hM2_split ((le_max_left _ _).trans hL_ge)
      Bad BadSub (fun _ ↦ by simp [BadSub]) hBadSub_card rfl A hA_card
      σ_bad hσ_A activeHalf z' zRaw (fun k ↦ hz_coe (σ_bad k)) hzRaw_meas
      δ τ' hτ'_pos hK_err eM2 B C ψ (fun _ ↦ rfl)
  have hpointwise : dyadicUnion lvl Bad \ dyadicUnion lvl' BadNext ⊆
      {x ∈ Set.Ioc (0 : ℝ) 1 | x ∉ G_err → ∃ n ∈ Set.Icc d d',
        M ≤ |∑ i ∈ Finset.univ.filter (fun i : Fin d' ↦ i.val < n),
          inner ℝ f (Fin.append v ψ i) * ((Fin.append v ψ i : L2Unit) : ℝ → ℝ) x|} :=
    single_banach_pointwise hg_le_f hû₀_norm d lvl L N M2 Q_sub R₀ K_err
      hN_pos hN_def hM2_eq hM2_def h2_lvl'_nat hQ_pos ((le_max_right _ _).trans hL_ge)
      (by omega) v Bad M δ cMin hδ_pos hδ_le hcMin_pos hR₀_amp B C (fun _ _ ↦ rfl) A
      (fun k hk ↦ (Finset.mem_filter.mp (hA_sub hk)).2) σ_bad activeHalf z' zRaw'
      (fun k x hxa hxb ↦ hactive_half (σ_bad k) x hxa hxb)
      (fun k x hxout ↦ hzRaw_zero_outside (σ_bad k) x hxout)
      eM2 heM2_val ψ hf_ψ (by dsimp [cMin]; nlinarith only [norm_nonneg g, hδ_pos, hu_û₀])
      goodCells BadNext rfl rfl G_err rfl
  exact ⟨d', v', lvl', hgt, BadNext, G_err, hv'_orth, hv'_span, hv'_ext, hrem', hsum_rpow,
    hG_err_meas, hG_err_meas_le.trans (ENNReal.ofReal_le_ofReal (min_le_left _ _)),
    hpointwise, hsub_bad, hcontr⟩
end Papers.arxiv_2310_02194
