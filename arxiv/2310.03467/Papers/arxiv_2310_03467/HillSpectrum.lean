module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabio Natali, Gabriel E. Bittencourt
   Moraes, "Transverse instability of periodic standing waves for the generalized nonlinear
   Schrodinger equation", arXiv:2310.03467, https://arxiv.org/abs/2310.03467. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Fourier.PeriodicSobolev.Compactness
public import PaperLib.Analysis.Spectral.CompactCoercive
public import Papers.arxiv_2310_03467.Defs
public import Papers.arxiv_2310_03467.Regularity
public import Papers.arxiv_2310_03467.SobolevEmbedding
public import TauCeti.Analysis.InnerProductSpace.Variational.Spectrum

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import TauCeti.Analysis.InnerProductSpace.Variational.Rayleigh

/-!
# Periodic Hill Operator Forms and Discrete Spectral Theory (arXiv:2310.03467)

This module establishes quadratic form identities, symmetry, compact embedding
$H^1_{\mathrm{per}}(\mathbb{T}_L) \hookrightarrow L^2_{\mathrm{per}}(\mathbb{T}_L)$, and discrete
orthonormal spectral resolutions for periodic Hill operators $-\partial_x^2 + q$ on
$L^2_{\mathrm{per}}(\mathbb{T}_L)$, $L^2_{\mathrm{per,even}}(\mathbb{T}_L)$, and
$L^2_{\mathrm{per,odd}}(\mathbb{T}_L)$.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Metric Set Topology UnitAddTorus
open scoped ComplexConjugate ENNReal InnerProductSpace NNReal

namespace Papers.arxiv_2310_03467

private theorem ne_neg_of_ne_zero_oneD {k : Fin 1 → ℤ} (hk : k ≠ 0) : k ≠ -k := fun h ↦
  hk (funext fun i ↦ eq_zero_of_neg_eq (by simpa only [Pi.neg_apply] using (congrFun h i).symm))

private def cosModeH1 {L : ℝ} [Fact (0 < L)] (k : Fin 1 → ℤ) : H1Per L :=
  PeriodicSobolev.ofRealFourierCoeffs
    (fun j ↦ if j = k ∨ j = -k then 1 else 0) (fun _ ↦ 0)
    (fun j ↦ by
      have h : (-j = k ∨ -j = -k) ↔ (j = k ∨ j = -k) := by
        constructor <;> rintro (h | h)
        · exact Or.inr (neg_eq_iff_eq_neg.1 h)
        · exact Or.inl (neg_inj.1 h)
        · exact Or.inr (by rw [h])
        · exact Or.inl (by rw [h, neg_neg])
      simp only [h])
    (fun _ ↦ by simp)
    (summable_of_ne_finset_zero (s := {k, -k}) fun j hj ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj; simp [hj.1, hj.2])

private def sinModeH1 {L : ℝ} [Fact (0 < L)] (k : Fin 1 → ℤ) : H1Per L :=
  PeriodicSobolev.ofRealFourierCoeffs
    (fun _ ↦ 0) (fun j ↦ if k = 0 then 0 else if j = k then 1 else if j = -k then -1 else 0)
    (fun _ ↦ rfl)
    (fun j ↦ by
      by_cases hk : k = 0
      · simp [hk]
      · have hne := ne_neg_of_ne_zero_oneD hk
        by_cases hjk : j = k
        · subst hjk; simp [hk, hne.symm]
        · by_cases hjnk : j = -k
          · subst hjnk; simp [hk, hjk]
          · have h1 : -j ≠ k := fun h ↦ hjnk (neg_eq_iff_eq_neg.1 h)
            have h2 : -j ≠ -k := fun h ↦ hjk (neg_inj.1 h)
            simp [hk, hjk, hjnk, h1, h2])
    (summable_of_ne_finset_zero (s := {k, -k}) fun j hj ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
      by_cases hk : k = 0 <;> simp [hk, hj.1, hj.2])

private theorem cosModeH1_mem_even {L : ℝ} [Fact (0 < L)] (k : Fin 1 → ℤ) :
    cosModeH1 (L := L) k ∈ evenSubmodule L 1 := by
  rw [mem_evenSubmodule_iff, isEvenL2_def]; intro j
  exact PeriodicSobolev.torusSinCoeff_ofRealFourierCoeffs _ _ _ _ _ j

private theorem sinModeH1_mem_odd {L : ℝ} [Fact (0 < L)] (k : Fin 1 → ℤ) :
    sinModeH1 (L := L) k ∈ oddSubmodule L 1 := by
  rw [mem_oddSubmodule_iff, isOddL2_def]; intro j
  exact PeriodicSobolev.torusCosCoeff_ofRealFourierCoeffs _ _ _ _ _ j

/-- Quadratic form identity for any periodic Hill operator $-\partial_x^2 + q$ on
$H^2_{\mathrm{per}}(\mathbb{T}_L) \times H^1_{\mathrm{per}}(\mathbb{T}_L)$. -/
theorem hillFormGen_eq_inner_hillOpGen {L : ℝ} [Fact (0 < L)]
    {q : ℝ → ℝ} (hq_cont : Continuous q) (hq_per : Function.Periodic q L)
    (u : H2Per L) (v : H1Per L) :
    periodicGradInner 1 L (PeriodicSobolev.toLower (by omega) u) v +
      ⟪mulPotentialCLM L q hq_cont hq_per (PeriodicSobolev.toL2 u), PeriodicSobolev.toL2 v⟫_ℝ =
      ⟪-PeriodicSobolev.toL2 (periodicLaplacianL 1 L 0 u) +
        mulPotentialCLM L q hq_cont hq_per (PeriodicSobolev.toL2 u), PeriodicSobolev.toL2 v⟫_ℝ := by
  rw [inner_add_left, inner_neg_periodicLaplacianL_eq_periodicGradInner]

/-- Symmetry of any periodic Hill operator $-\partial_x^2 + q$ on
$H^2_{\mathrm{per}}(\mathbb{T}_L)$. -/
theorem inner_hillOpGen_symm {L : ℝ} [Fact (0 < L)]
    {q : ℝ → ℝ} (hq_cont : Continuous q) (hq_per : Function.Periodic q L) (u v : H2Per L) :
    ⟪-PeriodicSobolev.toL2 (periodicLaplacianL 1 L 0 u) +
        mulPotentialCLM L q hq_cont hq_per (PeriodicSobolev.toL2 u), PeriodicSobolev.toL2 v⟫_ℝ =
      ⟪PeriodicSobolev.toL2 u, -PeriodicSobolev.toL2 (periodicLaplacianL 1 L 0 v) +
        mulPotentialCLM L q hq_cont hq_per (PeriodicSobolev.toL2 v)⟫_ℝ := by
  have hv := hillFormGen_eq_inner_hillOpGen hq_cont hq_per u (PeriodicSobolev.toLower (by omega) v)
  have hu := hillFormGen_eq_inner_hillOpGen hq_cont hq_per v (PeriodicSobolev.toLower (by omega) u)
  rw [PeriodicSobolev.toL2_toLower] at hv hu
  rw [← hv, real_inner_comm _ (PeriodicSobolev.toL2 u), ← hu, periodicGradInner_symm,
    inner_mulPotentialCLM_symm, real_inner_comm (PeriodicSobolev.toL2 u)]

/-- Compactness of the Sobolev inclusion
$H^1_{\mathrm{per}}(\mathbb{T}_L) \hookrightarrow L^2_{\mathrm{per}}(\mathbb{T}_L)$. -/
theorem isCompactOperator_toL2_oneD (L : ℝ) [Fact (0 < L)] :
    IsCompactOperator (PeriodicSobolev.toL2 (d := 1) (L := L) (m := 1)) := by
  have hcomp : PeriodicSobolev.toL2 (d := 1) (L := L) (m := 1) =
      (PeriodicSobolev.toL2 (d := 1) (L := L) (m := 0)).comp
        (PeriodicSobolev.toLower (d := 1) (L := L) (by omega : 0 ≤ 1)) :=
    ContinuousLinearMap.ext fun u ↦ by simp
  rw [hcomp]
  exact (PeriodicSobolev.isCompactOperator_toLower (d := 1) (L := L) (by omega : 0 < 1)).clm_comp _

private theorem exists_freqTrunc_H1_close {L : ℝ} [hL : Fact (0 < L)] (f : L2Per L)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (S : Finset (Fin 1 → ℤ)) (w : H1Per L),
      w.val = (PeriodicSobolev.freqTrunc S ⟨f, memPeriodicSobolev_zero_order hL.out f⟩).val ∧
      dist (PeriodicSobolev.toL2 w) f < ε := by
  let u0 : PeriodicSobolev 1 L 0 := ⟨f, memPeriodicSobolev_zero_order hL.out f⟩
  have htend := ((PeriodicSobolev.toL2 (d := 1) (L := L) (m := 0)).continuous.tendsto u0).comp
    (PeriodicSobolev.tendsto_freqTrunc u0)
  obtain ⟨S, hS⟩ := Metric.tendsto_atTop.1 htend ε hε
  let w : H1Per L := ⟨(PeriodicSobolev.freqTrunc S u0).val, memH1_freqTrunc_L2 u0 S⟩
  refine ⟨S, w, rfl, ?_⟩
  simpa only [Function.comp_def, PeriodicSobolev.toL2_apply] using hS S le_rfl

private theorem denseRange_toL2_oneD (L : ℝ) [Fact (0 < L)] :
    DenseRange (PeriodicSobolev.toL2 (d := 1) (L := L) (m := 1)) := by
  intro f; rw [Metric.mem_closure_iff]; intro ε hε
  obtain ⟨_, w, -, hdist⟩ := exists_freqTrunc_H1_close f hε
  exact ⟨PeriodicSobolev.toL2 w, ⟨w, rfl⟩, by rwa [dist_comm]⟩

private theorem not_finiteDimensional_of_orthonormal_nat {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {e : ℕ → E} (he : Orthonormal ℝ e) :
    ¬ FiniteDimensional ℝ E := fun _ ↦ by
  have hle := (he.linearIndependent.comp (Fin.val : Fin (Module.finrank ℝ E + 1) → ℕ)
    Fin.val_injective).fintype_card_le_finrank
  rw [Fintype.card_fin] at hle
  omega

private theorem not_finiteDimensional_evenL2Submodule (L : ℝ) [hL : Fact (0 < L)] :
    ¬ FiniteDimensional ℝ (evenL2Submodule L) := by
  have hLpos : 0 < L := hL.out
  let k : ℕ → (Fin 1 → ℤ) := fun n _ ↦ (n + 1 : ℤ)
  let e : ℕ → evenL2Submodule L := fun n ↦
    ⟨(Real.sqrt (2 * L))⁻¹ • PeriodicSobolev.toL2 (cosModeH1 (k n)),
      (evenL2Submodule L).smul_mem _ ((mem_evenL2Submodule_iff _).2 (by
        rw [PeriodicSobolev.toL2_apply]
        exact (mem_evenSubmodule_iff _).1 (cosModeH1_mem_even (k n))))⟩
  refine not_finiteDimensional_of_orthonormal_nat (e := e) ?_
  rw [orthonormal_iff_ite]; intro m n
  have hkm : k m ≠ 0 := fun h ↦ by have := congrFun h 0; dsimp [k] at this; omega
  have hne_m := ne_neg_of_ne_zero_oneD hkm
  have hinner : ⟪PeriodicSobolev.toL2 (cosModeH1 (L := L) (k m)),
      PeriodicSobolev.toL2 (cosModeH1 (L := L) (k n))⟫_ℝ = if m = n then 2 * L else 0 := by
    rw [PeriodicSobolev.toL2_apply, PeriodicSobolev.toL2_apply,
      ← (hasSum_inner_periodicBoxMeasure hLpos _ _).tsum_eq,
      tsum_eq_sum (s := {k m, -k m}) fun j hj ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
        simp [cosModeH1, hj.1, hj.2], Finset.sum_pair hne_m]
    by_cases hmn : m = n
    · subst hmn; simp [cosModeH1]; ring
    · have h1 : k m ≠ k n := fun h ↦ hmn (by have := congrFun h 0; dsimp [k] at this; omega)
      have h2 : k m ≠ -k n := fun h ↦ by have := congrFun h 0; dsimp [k] at this; omega
      simp [cosModeH1, hmn, h1, h2]
  change ⟪(Real.sqrt (2 * L))⁻¹ • PeriodicSobolev.toL2 (cosModeH1 (L := L) (k m)),
    (Real.sqrt (2 * L))⁻¹ • PeriodicSobolev.toL2 (cosModeH1 (L := L) (k n))⟫_ℝ = _
  rw [inner_smul_left, inner_smul_right, conj_trivial, hinner]
  split_ifs
  · rw [← mul_assoc, ← mul_inv, Real.mul_self_sqrt (by positivity),
      inv_mul_cancel₀ (show (2 * L : ℝ) ≠ 0 by positivity)]
  · simp

private theorem not_finiteDimensional_oddL2Submodule (L : ℝ) [hL : Fact (0 < L)] :
    ¬ FiniteDimensional ℝ (oddL2Submodule L) := by
  have hLpos : 0 < L := hL.out
  let k : ℕ → (Fin 1 → ℤ) := fun n _ ↦ (n + 1 : ℤ)
  let e : ℕ → oddL2Submodule L := fun n ↦
    ⟨(Real.sqrt (2 * L))⁻¹ • PeriodicSobolev.toL2 (sinModeH1 (k n)),
      (oddL2Submodule L).smul_mem _ ((mem_oddL2Submodule_iff _).2 (by
        rw [PeriodicSobolev.toL2_apply]
        exact (mem_oddSubmodule_iff _).1 (sinModeH1_mem_odd (k n))))⟩
  refine not_finiteDimensional_of_orthonormal_nat (e := e) ?_
  rw [orthonormal_iff_ite]; intro m n
  have hkm : k m ≠ 0 := fun h ↦ by have := congrFun h 0; dsimp [k] at this; omega
  have hkn : k n ≠ 0 := fun h ↦ by have := congrFun h 0; dsimp [k] at this; omega
  have hne_m := ne_neg_of_ne_zero_oneD hkm
  have hinner : ⟪PeriodicSobolev.toL2 (sinModeH1 (L := L) (k m)),
      PeriodicSobolev.toL2 (sinModeH1 (L := L) (k n))⟫_ℝ = if m = n then 2 * L else 0 := by
    rw [PeriodicSobolev.toL2_apply, PeriodicSobolev.toL2_apply,
      ← (hasSum_inner_periodicBoxMeasure hLpos _ _).tsum_eq,
      tsum_eq_sum (s := {k m, -k m}) fun j hj ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
        simp [sinModeH1, hkm, hj.1, hj.2], Finset.sum_pair hne_m]
    by_cases hmn : m = n
    · subst hmn; simp [sinModeH1, hkm]; ring
    · have h1 : k m ≠ k n := fun h ↦ hmn (by have := congrFun h 0; dsimp [k] at this; omega)
      have h2 : k m ≠ -k n := fun h ↦ by have := congrFun h 0; dsimp [k] at this; omega
      simp [sinModeH1, hkm, hkn, hmn, h1, h2]
  change ⟪(Real.sqrt (2 * L))⁻¹ • PeriodicSobolev.toL2 (sinModeH1 (L := L) (k m)),
    (Real.sqrt (2 * L))⁻¹ • PeriodicSobolev.toL2 (sinModeH1 (L := L) (k n))⟫_ℝ = _
  rw [inner_smul_left, inner_smul_right, conj_trivial, hinner]
  split_ifs
  · rw [← mul_assoc, ← mul_inv, Real.mul_self_sqrt (by positivity),
      inv_mul_cancel₀ (show (2 * L : ℝ) ≠ 0 by positivity)]
  · simp

private theorem not_finiteDimensional_L2Per (L : ℝ) [Fact (0 < L)] :
    ¬ FiniteDimensional ℝ (L2Per L) :=
  fun _ ↦ not_finiteDimensional_evenL2Submodule L inferInstance

private def shiftedHillFormLin (L : ℝ) [Fact (0 < L)] {q : ℝ → ℝ}
    (hq_cont : Continuous q) (hq_per : Function.Periodic q L) (C : ℝ) :
    H1Per L →ₗ[ℝ] H1Per L →ₗ[ℝ] ℝ :=
  { toFun := fun u ↦
      { toFun := fun v ↦
          ⟪u, v⟫_ℝ - ⟪PeriodicSobolev.toL2 u, PeriodicSobolev.toL2 v⟫_ℝ +
            ⟪mulPotentialCLM L q hq_cont hq_per (PeriodicSobolev.toL2 u),
              PeriodicSobolev.toL2 v⟫_ℝ +
            C * ⟪PeriodicSobolev.toL2 u, PeriodicSobolev.toL2 v⟫_ℝ
        map_add' := fun _ _ ↦ by simp only [map_add, inner_add_right]; ring
        map_smul' := fun _ _ ↦ by
          simp only [map_smul, inner_smul_right, RingHom.id_apply, smul_eq_mul]; ring }
    map_add' := fun _ _ ↦ by
      ext v; simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, map_add,
        inner_add_left]; ring
    map_smul' := fun _ _ ↦ by
      ext v; simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, map_smul,
        inner_smul_left, conj_trivial, RingHom.id_apply, smul_eq_mul]; ring }

private theorem shiftedHillFormLin_apply (L : ℝ) [Fact (0 < L)] {q : ℝ → ℝ}
    (hq_cont : Continuous q) (hq_per : Function.Periodic q L) (C : ℝ) (u v : H1Per L) :
    shiftedHillFormLin L hq_cont hq_per C u v =
      periodicGradInner 1 L u v +
        ⟪mulPotentialCLM L q hq_cont hq_per (PeriodicSobolev.toL2 u), PeriodicSobolev.toL2 v⟫_ℝ +
        C * ⟪PeriodicSobolev.toL2 u, PeriodicSobolev.toL2 v⟫_ℝ := by
  change (⟪u, v⟫_ℝ - ⟪PeriodicSobolev.toL2 u, PeriodicSobolev.toL2 v⟫_ℝ) + _ + _ = _
  rw [inner_one_eq_L2_add_periodicGradInner]; ring

private theorem shiftedHillFormLin_props (L : ℝ) [Fact (0 < L)] {q : ℝ → ℝ}
    (hq_cont : Continuous q) (hq_per : Function.Periodic q L) :
    let Q := mulPotentialCLM L q hq_cont hq_per
    let C := ‖Q‖ + 1
    let B := shiftedHillFormLin L hq_cont hq_per C
    (∀ u v : H1Per L, B u v ≤ (2 + ‖Q‖ + C) * ‖u‖ * ‖v‖) ∧
    (∀ u : H1Per L, 1 * ‖u‖ ^ 2 ≤ B u u) ∧
    (∀ u v : H1Per L, B u v = B v u) := by
  intro Q C B
  refine ⟨fun u v ↦ ?_, fun u ↦ ?_, fun u v ↦ ?_⟩
  · change ⟪u, v⟫_ℝ - ⟪PeriodicSobolev.toL2 u, PeriodicSobolev.toL2 v⟫_ℝ +
        ⟪Q (PeriodicSobolev.toL2 u), PeriodicSobolev.toL2 v⟫_ℝ +
        C * ⟪PeriodicSobolev.toL2 u, PeriodicSobolev.toL2 v⟫_ℝ ≤ _
    have h1 : ⟪u, v⟫_ℝ ≤ ‖u‖ * ‖v‖ := real_inner_le_norm u v
    have h2 : -⟪PeriodicSobolev.toL2 u, PeriodicSobolev.toL2 v⟫_ℝ ≤ ‖u‖ * ‖v‖ := by
      have := (abs_real_inner_le_norm (PeriodicSobolev.toL2 u) (PeriodicSobolev.toL2 v)).trans
        (mul_le_mul (PeriodicSobolev.norm_toL2_le u) (PeriodicSobolev.norm_toL2_le v)
          (norm_nonneg _) (norm_nonneg _))
      linarith [neg_le_abs ⟪PeriodicSobolev.toL2 u, PeriodicSobolev.toL2 v⟫_ℝ]
    have h3 : ⟪Q (PeriodicSobolev.toL2 u), PeriodicSobolev.toL2 v⟫_ℝ ≤ ‖Q‖ * ‖u‖ * ‖v‖ :=
      (real_inner_le_norm _ _).trans <|
        (mul_le_mul_of_nonneg_right (Q.le_opNorm _) (norm_nonneg _)).trans <|
          mul_le_mul (mul_le_mul_of_nonneg_left (PeriodicSobolev.norm_toL2_le u) (norm_nonneg _))
            (PeriodicSobolev.norm_toL2_le v) (norm_nonneg _) (by positivity)
    have h4 : C * ⟪PeriodicSobolev.toL2 u, PeriodicSobolev.toL2 v⟫_ℝ ≤ C * (‖u‖ * ‖v‖) :=
      mul_le_mul_of_nonneg_left ((real_inner_le_norm _ _).trans
        (mul_le_mul (PeriodicSobolev.norm_toL2_le u) (PeriodicSobolev.norm_toL2_le v)
          (norm_nonneg _) (norm_nonneg _))) (by dsimp [C]; positivity)
    linarith
  · rw [show B u u = _ from shiftedHillFormLin_apply L hq_cont hq_per C u u,
      norm_sq_one_eq_L2_add_periodicGradEnergy, one_mul, real_inner_self_eq_norm_sq]
    have habs : |⟪Q (PeriodicSobolev.toL2 u), PeriodicSobolev.toL2 u⟫_ℝ| ≤
        ‖Q‖ * ‖PeriodicSobolev.toL2 u‖ ^ 2 := by
      calc |⟪Q (PeriodicSobolev.toL2 u), PeriodicSobolev.toL2 u⟫_ℝ|
          ≤ ‖Q (PeriodicSobolev.toL2 u)‖ * ‖PeriodicSobolev.toL2 u‖ := abs_real_inner_le_norm _ _
        _ ≤ (‖Q‖ * ‖PeriodicSobolev.toL2 u‖) * ‖PeriodicSobolev.toL2 u‖ :=
            mul_le_mul_of_nonneg_right (Q.le_opNorm _) (norm_nonneg _)
        _ = ‖Q‖ * ‖PeriodicSobolev.toL2 u‖ ^ 2 := by ring
    have hgrad : periodicGradInner 1 L u u = periodicGradEnergy 1 L u := by
      rw [periodicGradInner_def, periodicGradEnergy_def]; exact tsum_congr fun k ↦ by ring
    dsimp [C]; linarith [(abs_le.1 habs).1]
  · simp only [B, shiftedHillFormLin_apply]
    rw [periodicGradInner_symm, inner_mulPotentialCLM_symm,
      real_inner_comm (PeriodicSobolev.toL2 u), real_inner_comm (PeriodicSobolev.toL2 v)]

private theorem hill_eigen_c2_of_H2 {L : ℝ} [hL : Fact (0 < L)]
    {q : ℝ → ℝ} (hq_cont : Continuous q) (hq_per : Function.Periodic q L)
    (lam : ℝ) (φ : H2Per L)
    (heig : -PeriodicSobolev.toL2 (periodicLaplacianL 1 L 0 φ) +
      mulPotentialCLM L q hq_cont hq_per (PeriodicSobolev.toL2 φ) =
      lam • PeriodicSobolev.toL2 φ) :
    ContDiff ℝ 2 (eval1D (PeriodicSobolev.toLower (by omega) φ)) ∧
    ∀ x : ℝ, -(deriv (deriv (eval1D (PeriodicSobolev.toLower (by omega) φ))) x) +
      q x * eval1D (PeriodicSobolev.toLower (by omega) φ) x =
      lam * eval1D (PeriodicSobolev.toLower (by omega) φ) x := by
  let ψ : H1Per L := PeriodicSobolev.toLower (by omega) φ
  let F : ℝ → ℝ := fun x ↦ lam * eval1D ψ x - q x * eval1D ψ x
  have hF_cont : Continuous F :=
    (continuous_const.mul (continuous_eval1D ψ)).sub (hq_cont.mul (continuous_eval1D ψ))
  have hF_per : Function.Periodic F L := fun x ↦ by
    dsimp [F]; rw [eval1D_periodic hL.out.ne' ψ x, hq_per x]
  have hlap_eq : -PeriodicSobolev.toL2 (periodicLaplacianL 1 L 0 φ) =
      lam • PeriodicSobolev.toL2 φ -
        mulPotentialCLM L q hq_cont hq_per (PeriodicSobolev.toL2 φ) :=
    eq_sub_of_add_eq heig
  have hae : ((-(PeriodicSobolev.toL2 (periodicLaplacianL 1 L 0 φ)) : L2Per L) :
      UnitAddTorus (Fin 1) → ℝ) =ᵐ[periodicBoxMeasure 1 L] liftPeriodicToTorus L F hF_per := by
    rw [hlap_eq]
    filter_upwards [Lp.coeFn_sub (lam • PeriodicSobolev.toL2 φ)
        (mulPotentialCLM L q hq_cont hq_per (PeriodicSobolev.toL2 φ)),
      Lp.coeFn_smul lam (PeriodicSobolev.toL2 φ),
      mulPotentialCLM_coeFn hq_cont hq_per (PeriodicSobolev.toL2 φ),
      evalTorus_ae_eq ψ] with z hsub hsm hq hψ
    simp only [ψ, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, PeriodicSobolev.toL2_apply,
      PeriodicSobolev.val_toLower] at hsub hsm hq hψ ⊢
    rw [hsub, hsm, hq, hψ]
    obtain ⟨a, ha⟩ := QuotientAddGroup.mk_surjective (z 0)
    have hz : z = toTorus1 L (L * a) := funext fun i ↦ by
      rw [Subsingleton.elim i 0, toTorus1_def, mul_div_cancel_left₀ a hL.out.ne', ha]
    rw [hz, liftPeriodicToTorus_toTorus1 hL.out.ne', liftPeriodicToTorus_toTorus1 hL.out.ne']
    dsimp [F]; rw [eval1D_eq_evalTorus]
  obtain ⟨hc2, hode⟩ := contDiff_two_of_H2_laplacian_eq_cont φ hF_cont hF_per hae
  exact ⟨hc2, fun x ↦ by have := hode x; dsimp [F, ψ] at this; linarith⟩

/-- Discrete orthonormal spectral resolution for any periodic Hill operator
$-\partial_x^2 + q$ on $L^2_{\mathrm{per}}(\mathbb{T}_L)$. -/
theorem exists_hill_hilbertBasis (L : ℝ) [Fact (0 < L)]
    {q : ℝ → ℝ} (hq_cont : Continuous q) (hq_per : Function.Periodic q L) :
    ∃ (basis : HilbertBasis ℕ ℝ (L2Per L)) (eigval : ℕ → ℝ) (eigvec : ℕ → H2Per L),
      Monotone eigval ∧
      Tendsto eigval atTop atTop ∧
      (∀ n, PeriodicSobolev.toL2 (eigvec n) = basis n) ∧
      (∀ n, -PeriodicSobolev.toL2 (periodicLaplacianL 1 L 0 (eigvec n)) +
          mulPotentialCLM L q hq_cont hq_per (PeriodicSobolev.toL2 (eigvec n)) =
          eigval n • PeriodicSobolev.toL2 (eigvec n)) ∧
      (∀ n (v : H1Per L),
        periodicGradInner 1 L (PeriodicSobolev.toLower (by omega) (eigvec n)) v +
          ⟪mulPotentialCLM L q hq_cont hq_per (PeriodicSobolev.toL2 (eigvec n)),
            PeriodicSobolev.toL2 v⟫_ℝ =
          eigval n * ⟪PeriodicSobolev.toL2 (eigvec n), PeriodicSobolev.toL2 v⟫_ℝ) ∧
      (∀ n, ContDiff ℝ 2 (eval1D (PeriodicSobolev.toLower (by omega) (eigvec n))) ∧
        ∀ x : ℝ, -(deriv (deriv (eval1D (PeriodicSobolev.toLower (by omega) (eigvec n)))) x) +
          q x * eval1D (PeriodicSobolev.toLower (by omega) (eigvec n)) x =
          eigval n * eval1D (PeriodicSobolev.toLower (by omega) (eigvec n)) x) := by
  let Q := mulPotentialCLM L q hq_cont hq_per
  let C : ℝ := ‖Q‖ + 1
  obtain ⟨hbd, hcoerc, hsymm⟩ := shiftedHillFormLin_props L hq_cont hq_per
  obtain ⟨basis, μ, u, -, hmono, htend, hJu, heig⟩ :=
    IsCoercive.exists_hilbertBasis_nat_of_linear_oneSidedBound
      (shiftedHillFormLin L hq_cont hq_per C) zero_lt_one hbd hcoerc hsymm
      (isCompactOperator_toL2_oneD L) (denseRange_toL2_oneD L) (not_finiteDimensional_L2Per L)
  have hlift (n : ℕ) : ∃ φ : H2Per L, PeriodicSobolev.toLower (by omega) φ = u n ∧
      -PeriodicSobolev.toL2 (periodicLaplacianL 1 L 0 φ) + Q (PeriodicSobolev.toL2 φ) =
        (μ n - C) • PeriodicSobolev.toL2 φ := by
    obtain ⟨φ, hlo, hlap⟩ := exists_H2_of_weak_laplacian (u := u n)
      (f := (μ n - C) • PeriodicSobolev.toL2 (u n) - Q (PeriodicSobolev.toL2 (u n))) fun v ↦ by
        have h := heig n v
        rw [shiftedHillFormLin_apply] at h
        rw [inner_sub_left, inner_smul_left, conj_trivial]; linarith
    have hφL2 : PeriodicSobolev.toL2 φ = PeriodicSobolev.toL2 (u n) := by
      rw [← PeriodicSobolev.toL2_toLower (by omega : 1 ≤ 2) φ, hlo]
    exact ⟨φ, hlo, by rw [hφL2, hlap, sub_add_cancel]⟩
  choose eigvec hlo hstrong using hlift
  refine ⟨basis, fun n ↦ μ n - C, eigvec, fun m n hmn ↦ sub_le_sub_right (hmono hmn) C,
    htend.atTop_add tendsto_const_nhds,
    fun n ↦ by rw [← PeriodicSobolev.toL2_toLower (by omega : 1 ≤ 2) (eigvec n), hlo n, hJu n],
    hstrong, fun n v ↦ ?_,
    fun n ↦ hill_eigen_c2_of_H2 hq_cont hq_per (μ n - C) (eigvec n) (hstrong n)⟩
  rw [hillFormGen_eq_inner_hillOpGen hq_cont hq_per (eigvec n) v, hstrong n,
    inner_smul_left, conj_trivial]

private theorem exists_hill_hilbertBasis_sub (L : ℝ) [Fact (0 < L)]
    {q : ℝ → ℝ} (hq_cont : Continuous q) (hq_per : Function.Periodic q L)
    (V : Submodule ℝ (H1Per L)) [CompleteSpace V]
    (H : Submodule ℝ (L2Per L)) (hH_closed : IsClosed (H : Set (L2Per L)))
    [CompleteSpace H] (hinf : ¬ FiniteDimensional ℝ H)
    (hmaps : ∀ u : H1Per L, u ∈ V → PeriodicSobolev.toL2 u ∈ H)
    (hdense : DenseRange (((PeriodicSobolev.toL2 (d := 1) (L := L) (m := 1)).comp
      V.subtypeL).codRestrict H fun u ↦ hmaps u.val u.property)) :
    ∃ (basis : HilbertBasis ℕ ℝ H) (eigval : ℕ → ℝ) (u : ℕ → V),
      Monotone eigval ∧ Tendsto eigval atTop atTop ∧
      (∀ n, PeriodicSobolev.toL2 (u n).val = (basis n : L2Per L)) ∧
      (∀ n (v : H1Per L), v ∈ V →
        periodicGradInner 1 L (u n).val v =
          ⟪eigval n • PeriodicSobolev.toL2 (u n).val -
            mulPotentialCLM L q hq_cont hq_per (PeriodicSobolev.toL2 (u n).val),
            PeriodicSobolev.toL2 v⟫_ℝ) := by
  let Q := mulPotentialCLM L q hq_cont hq_per
  let C : ℝ := ‖Q‖ + 1
  obtain ⟨hbd, hcoerc, hsymm⟩ := shiftedHillFormLin_props L hq_cont hq_per
  let BV : V →ₗ[ℝ] V →ₗ[ℝ] ℝ :=
    { toFun := fun u ↦ (shiftedHillFormLin L hq_cont hq_per C u.val).comp V.subtype
      map_add' := fun _ _ ↦ by ext v; simp [map_add]
      map_smul' := fun _ _ ↦ by ext v; simp [map_smul] }
  let J : V →L[ℝ] H :=
    ((PeriodicSobolev.toL2 (d := 1) (L := L) (m := 1)).comp V.subtypeL).codRestrict H
      fun u ↦ hmaps u.val u.property
  have hJ_comp : IsCompactOperator J :=
    ((isCompactOperator_toL2_oneD L).comp_clm _).codRestrict _ hH_closed
  obtain ⟨basis, μ, u, -, hmono, htend, hJu, heig⟩ :=
    IsCoercive.exists_hilbertBasis_nat_of_linear_oneSidedBound BV zero_lt_one
      (fun u v ↦ hbd u.val v.val) (fun u ↦ hcoerc u.val) (fun u v ↦ hsymm u.val v.val)
      hJ_comp hdense hinf
  refine ⟨basis, fun n ↦ μ n - C, u, fun m n hmn ↦ sub_le_sub_right (hmono hmn) C,
    htend.atTop_add tendsto_const_nhds,
    fun n ↦ congrArg Subtype.val (hJu n), fun n v hv ↦ ?_⟩
  have h := heig n ⟨v, hv⟩
  change shiftedHillFormLin L hq_cont hq_per C (u n).val v =
    μ n * ⟪PeriodicSobolev.toL2 (u n).val, PeriodicSobolev.toL2 v⟫_ℝ at h
  rw [shiftedHillFormLin_apply] at h
  rw [inner_sub_left, inner_smul_left, conj_trivial]; linarith

/-- Discrete orthonormal spectral resolution for an even periodic Hill operator
$-\partial_x^2 + q$ restricted to $L^2_{\mathrm{per,even}}(\mathbb{T}_L)$. -/
theorem exists_hill_hilbertBasis_even (L : ℝ) [Fact (0 < L)]
    {q : ℝ → ℝ} (hq_cont : Continuous q) (hq_per : Function.Periodic q L)
    (hq_even : ∀ x, q (-x) = q x) :
    ∃ (basis : HilbertBasis ℕ ℝ (evenL2Submodule L)) (eigval : ℕ → ℝ) (eigvec : ℕ → H2Per L),
      Monotone eigval ∧
      Tendsto eigval atTop atTop ∧
      (∀ n, eigvec n ∈ evenSubmodule L 2) ∧
      (∀ n, PeriodicSobolev.toL2 (eigvec n) = (basis n : L2Per L)) ∧
      (∀ n, -PeriodicSobolev.toL2 (periodicLaplacianL 1 L 0 (eigvec n)) +
          mulPotentialCLM L q hq_cont hq_per (PeriodicSobolev.toL2 (eigvec n)) =
          eigval n • PeriodicSobolev.toL2 (eigvec n)) ∧
      (∀ n, ContDiff ℝ 2 (eval1D (PeriodicSobolev.toLower (by omega) (eigvec n))) ∧
        ∀ x : ℝ, -(deriv (deriv (eval1D (PeriodicSobolev.toLower (by omega) (eigvec n)))) x) +
          q x * eval1D (PeriodicSobolev.toLower (by omega) (eigvec n)) x =
          eigval n * eval1D (PeriodicSobolev.toLower (by omega) (eigvec n)) x) := by
  have hmaps : ∀ u : H1Per L, u ∈ evenSubmodule L 1 →
      PeriodicSobolev.toL2 u ∈ evenL2Submodule L := fun u hu ↦
    (mem_evenL2Submodule_iff _).2 (by
      rw [PeriodicSobolev.toL2_apply]; exact (mem_evenSubmodule_iff u).1 hu)
  have hdense : DenseRange (((PeriodicSobolev.toL2 (d := 1) (L := L) (m := 1)).comp
      (evenSubmodule L 1).subtypeL).codRestrict (evenL2Submodule L) fun u ↦ hmaps u.val u.2) := by
    intro ⟨f, hf⟩; rw [Metric.mem_closure_iff]; intro ε hε
    obtain ⟨S, w, hw_val, hdist⟩ := exists_freqTrunc_H1_close f hε
    have hw : w ∈ evenSubmodule L 1 := by
      rw [mem_evenSubmodule_iff, isEvenL2_def]; intro k
      rw [hw_val, PeriodicSobolev.torusSinCoeff_freqTrunc]
      split_ifs
      · exact (isEvenL2_def f).1 ((mem_evenL2Submodule_iff f).1 hf) k
      · rfl
    refine ⟨⟨PeriodicSobolev.toL2 w, hmaps w hw⟩, ⟨⟨w, hw⟩, rfl⟩, ?_⟩
    rw [dist_comm, Subtype.dist_eq]; exact hdist
  obtain ⟨basis, lam, u, hmono, htend, hJu, hweak⟩ := exists_hill_hilbertBasis_sub L hq_cont hq_per
    (evenSubmodule L 1) (evenL2Submodule L) (isClosed_evenL2Submodule L)
    (not_finiteDimensional_evenL2Submodule L) hmaps hdense
  have hlift (n : ℕ) : ∃ φ : H2Per L, φ ∈ evenSubmodule L 2 ∧
      PeriodicSobolev.toLower (by omega) φ = (u n).val ∧
      -PeriodicSobolev.toL2 (periodicLaplacianL 1 L 0 φ) +
        mulPotentialCLM L q hq_cont hq_per (PeriodicSobolev.toL2 φ) =
        lam n • PeriodicSobolev.toL2 φ := by
    have hun : PeriodicSobolev.toL2 (u n).val ∈ evenL2Submodule L := hmaps _ (u n).property
    have hf_e : IsEvenL2 (lam n • PeriodicSobolev.toL2 (u n).val -
        mulPotentialCLM L q hq_cont hq_per (PeriodicSobolev.toL2 (u n).val)) :=
      (mem_evenL2Submodule_iff _).1 ((evenL2Submodule L).sub_mem
        ((evenL2Submodule L).smul_mem _ hun) (mulPotentialCLM_maps_even hq_cont hq_per hq_even hun))
    obtain ⟨φ, hφ_e, hlo, hlap⟩ := exists_H2_even_of_weak_laplacian_even
      ((mem_evenSubmodule_iff _).1 (u n).property) hf_e (hweak n)
    have hφL2 : PeriodicSobolev.toL2 φ = PeriodicSobolev.toL2 (u n).val := by
      rw [← PeriodicSobolev.toL2_toLower (by omega : 1 ≤ 2) φ, hlo]
    exact ⟨φ, hφ_e, hlo, by rw [hφL2, hlap, sub_add_cancel]⟩
  choose eigvec heven hlo hstrong using hlift
  exact ⟨basis, lam, eigvec, hmono, htend, heven,
    fun n ↦ by rw [← PeriodicSobolev.toL2_toLower (by omega : 1 ≤ 2) (eigvec n), hlo n, hJu n],
    hstrong, fun n ↦ hill_eigen_c2_of_H2 hq_cont hq_per (lam n) (eigvec n) (hstrong n)⟩

/-- Discrete orthonormal spectral resolution for an even periodic Hill operator
$-\partial_x^2 + q$ restricted to $L^2_{\mathrm{per,odd}}(\mathbb{T}_L)$. -/
theorem exists_hill_hilbertBasis_odd (L : ℝ) [Fact (0 < L)]
    {q : ℝ → ℝ} (hq_cont : Continuous q) (hq_per : Function.Periodic q L)
    (hq_even : ∀ x, q (-x) = q x) :
    ∃ (basis : HilbertBasis ℕ ℝ (oddL2Submodule L)) (eigval : ℕ → ℝ) (eigvec : ℕ → H2Per L),
      Monotone eigval ∧
      Tendsto eigval atTop atTop ∧
      (∀ n, eigvec n ∈ oddSubmodule L 2) ∧
      (∀ n, PeriodicSobolev.toL2 (eigvec n) = (basis n : L2Per L)) ∧
      (∀ n, -PeriodicSobolev.toL2 (periodicLaplacianL 1 L 0 (eigvec n)) +
          mulPotentialCLM L q hq_cont hq_per (PeriodicSobolev.toL2 (eigvec n)) =
          eigval n • PeriodicSobolev.toL2 (eigvec n)) ∧
      (∀ n, ContDiff ℝ 2 (eval1D (PeriodicSobolev.toLower (by omega) (eigvec n))) ∧
        ∀ x : ℝ, -(deriv (deriv (eval1D (PeriodicSobolev.toLower (by omega) (eigvec n)))) x) +
          q x * eval1D (PeriodicSobolev.toLower (by omega) (eigvec n)) x =
          eigval n * eval1D (PeriodicSobolev.toLower (by omega) (eigvec n)) x) := by
  have hmaps : ∀ u : H1Per L, u ∈ oddSubmodule L 1 →
      PeriodicSobolev.toL2 u ∈ oddL2Submodule L := fun u hu ↦
    (mem_oddL2Submodule_iff _).2 (by
      rw [PeriodicSobolev.toL2_apply]; exact (mem_oddSubmodule_iff u).1 hu)
  have hdense : DenseRange (((PeriodicSobolev.toL2 (d := 1) (L := L) (m := 1)).comp
      (oddSubmodule L 1).subtypeL).codRestrict (oddL2Submodule L) fun u ↦ hmaps u.val u.2) := by
    intro ⟨f, hf⟩; rw [Metric.mem_closure_iff]; intro ε hε
    obtain ⟨S, w, hw_val, hdist⟩ := exists_freqTrunc_H1_close f hε
    have hw : w ∈ oddSubmodule L 1 := by
      rw [mem_oddSubmodule_iff, isOddL2_def]; intro k
      rw [hw_val, PeriodicSobolev.torusCosCoeff_freqTrunc]
      split_ifs
      · exact (isOddL2_def f).1 ((mem_oddL2Submodule_iff f).1 hf) k
      · rfl
    refine ⟨⟨PeriodicSobolev.toL2 w, hmaps w hw⟩, ⟨⟨w, hw⟩, rfl⟩, ?_⟩
    rw [dist_comm, Subtype.dist_eq]; exact hdist
  obtain ⟨basis, lam, u, hmono, htend, hJu, hweak⟩ := exists_hill_hilbertBasis_sub L hq_cont hq_per
    (oddSubmodule L 1) (oddL2Submodule L) (isClosed_oddL2Submodule L)
    (not_finiteDimensional_oddL2Submodule L) hmaps hdense
  have hlift (n : ℕ) : ∃ φ : H2Per L, φ ∈ oddSubmodule L 2 ∧
      PeriodicSobolev.toLower (by omega) φ = (u n).val ∧
      -PeriodicSobolev.toL2 (periodicLaplacianL 1 L 0 φ) +
        mulPotentialCLM L q hq_cont hq_per (PeriodicSobolev.toL2 φ) =
        lam n • PeriodicSobolev.toL2 φ := by
    have hun : PeriodicSobolev.toL2 (u n).val ∈ oddL2Submodule L := hmaps _ (u n).property
    have hf_o : IsOddL2 (lam n • PeriodicSobolev.toL2 (u n).val -
        mulPotentialCLM L q hq_cont hq_per (PeriodicSobolev.toL2 (u n).val)) :=
      (mem_oddL2Submodule_iff _).1 ((oddL2Submodule L).sub_mem
        ((oddL2Submodule L).smul_mem _ hun) (mulPotentialCLM_maps_odd hq_cont hq_per hq_even hun))
    obtain ⟨φ, hφ_o, hlo, hlap⟩ := exists_H2_odd_of_weak_laplacian_odd
      ((mem_oddSubmodule_iff _).1 (u n).property) hf_o (hweak n)
    have hφL2 : PeriodicSobolev.toL2 φ = PeriodicSobolev.toL2 (u n).val := by
      rw [← PeriodicSobolev.toL2_toLower (by omega : 1 ≤ 2) φ, hlo]
    exact ⟨φ, hφ_o, hlo, by rw [hφL2, hlap, sub_add_cancel]⟩
  choose eigvec hodd hlo hstrong using hlift
  exact ⟨basis, lam, eigvec, hmono, htend, hodd,
    fun n ↦ by rw [← PeriodicSobolev.toL2_toLower (by omega : 1 ≤ 2) (eigvec n), hlo n, hJu n],
    hstrong, fun n ↦ hill_eigen_c2_of_H2 hq_cont hq_per (lam n) (eigvec n) (hstrong n)⟩

end Papers.arxiv_2310_03467

end
