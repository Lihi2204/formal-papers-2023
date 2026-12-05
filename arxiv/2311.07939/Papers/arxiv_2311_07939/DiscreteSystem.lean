module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammadreza Doostmohammadian, Wei Jiang,
   Muwahida Liaquat, Alireza Aghasi, Houman Zarrabi, "Discretized Distributed Optimization over
   Dynamic Digraphs", arXiv:2311.07939, https://arxiv.org/abs/2311.07939. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2311_07939.CharacteristicFactorization

import PaperLib.Analysis.Matrix.Perturbation
import PaperLib.LinearAlgebra.Matrix.ConsensusProjection
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.MetricSpace.Sequences

/-!
# Continuous- and Discrete-Time Spectral Stability of `M(α)` and `M_d(η, α)`

Formalizes Theorem 1 (`\label{thm_zeroeig}`, `exists_alpha_systemMatrix_spectrum_lhp`),
the Section IV.A discrete-time spectral stability theorem for `M_d(η, α) = I + η M(α)`
(`exists_eta_eulerSystemMatrix_spectrum_unitDisk`), and the symmetric-graph perturbation derivative
identities Eqs. (32)–(34) (`\label{eq_dmalpha1}`, `\label{eq_dmalpha2}`, `\label{eq_dmalpha3}`)
(`undirected_perturbation_case_identities`).

## Main declarations

* `Papers.«arxiv-2311.07939».exists_alpha_systemMatrix_spectrum_lhp`: **Theorem 1
  (`\label{thm_zeroeig}`)**: for strongly connected weight-balanced `W, A` and positive definite
  local Hessians `H_i`, there exists `α₀ > 0` such that for all `α ∈ (0, α₀)`, every eigenvalue
  of `M(α)` has non-positive real part, `0` has algebraic multiplicity `Fintype.card M`, and
  every nonzero eigenvalue has strictly negative real part.
* `Papers.«arxiv-2311.07939».exists_eta_eulerSystemMatrix_spectrum_unitDisk`: discrete-time
  spectral stability of `M_d(η, α) = I + η M(α)` in the closed unit disk with isolated simple
  eigenvalue `1` of multiplicity `Fintype.card M` for small `α > 0` and small `η > 0`.
* `Papers.«arxiv-2311.07939».undirected_perturbation_case_identities`: exact block and quadratic
  perturbation identities Eqs. (32)–(34) for symmetric networks.

## Source correspondence

* `main_dsvm2.tex` (`arXiv:2311.07939`):
  * Theorem 1 (`\label{thm_zeroeig}`): `exists_alpha_systemMatrix_spectrum_lhp`.
  * Section IV.A (`M_d = I + η M(α)` discrete-time spectral stability):
    `exists_eta_eulerSystemMatrix_spectrum_unitDisk`.
  * Section IV.A Eqs. (32)–(34) (`\label{eq_dmalpha1}`, `\label{eq_dmalpha2}`,
    `\label{eq_dmalpha3}`): `undirected_perturbation_case_identities`.
-/

@[expose] public section

open Matrix Polynomial
open scoped Kronecker Matrix Polynomial

namespace Papers.arxiv_2311_07939

section DiscreteSystem

variable {V M : Type*} [Fintype V] [DecidableEq V] [Fintype M] [DecidableEq M]

/-- **Theorem 1 (`\label{thm_zeroeig}`)**: Let `W, A` be nonnegative, weight-balanced, strongly
connected weight matrices on a nonempty finite vertex set `V`, and let `H i : Matrix M M ℝ` be
positive definite for every node `i`. Then there exists `α₀ > 0` such that for all `α ∈ (0, α₀)`:
1. Every complex eigenvalue `z` of `M(α)` has non-positive real part `z.re ≤ 0`;
2. Every nonzero complex eigenvalue `z` of `M(α)` has strictly negative real part `z.re < 0`;
3. The algebraic multiplicity of eigenvalue `0` in `M(α)` is exactly `Fintype.card M`. -/
theorem exists_alpha_systemMatrix_spectrum_lhp [Nonempty V]
    {W A : Matrix V V ℝ}
    (hW_nn : W.IsNonnegWeightMatrix) (hW_bal : W.IsWeightBalanced) (hW_conn : W.IsStronglyConnected)
    (hA_nn : A.IsNonnegWeightMatrix) (hA_bal : A.IsWeightBalanced) (hA_conn : A.IsStronglyConnected)
    {H : V → Matrix M M ℝ} (hH : ∀ i, (H i).PosDef) :
    ∃ α₀ : ℝ, 0 < α₀ ∧ ∀ α : ℝ, 0 < α → α < α₀ →
      ((systemMatrix W A H α).map Complex.ofReal).charpoly.rootMultiplicity 0 = Fintype.card M ∧
      ∀ z : ℂ, ((systemMatrix W A H α).map Complex.ofReal).charpoly.IsRoot z →
        z.re ≤ 0 ∧ (z ≠ 0 → z.re < 0) := by
  obtain ⟨B, hB⟩ := Matrix.exists_isDisagreementBasis (ι := V)
  suffices hbad : ∃ α₀ : ℝ, 0 < α₀ ∧ ∀ α : ℝ, 0 < α → α < α₀ →
      ∀ z : ℂ, (reducedSystemDetMatrix W A H B (α : ℂ) z).det = 0 → z.re < 0 by
    obtain ⟨α₀, hα₀, hspec⟩ := hbad
    refine ⟨α₀, hα₀, fun α hα_pos hα_lt ↦
      ⟨systemMatrix_zero_rootMultiplicity_eq_card hW_nn hW_bal hW_conn
        hA_nn hA_bal hA_conn hH hα_pos, fun z hz ↦ ?_⟩⟩
    by_cases hz0 : z = 0
    · subst hz0; exact ⟨by simp, fun h ↦ absurd rfl h⟩
    · have hfac := eval_charpoly_systemMatrix_eq_pow_mul_det_reduced hW_bal hA_bal H hB α z
      rw [hz.eq_zero] at hfac
      have hdet0 : (reducedSystemDetMatrix W A H B (α : ℂ) z).det = 0 :=
        (mul_eq_zero.mp hfac.symm).resolve_left (pow_ne_zero _ hz0)
      have hlt := hspec α hα_pos hα_lt z hdet0
      exact ⟨hlt.le, fun _ ↦ hlt⟩
  by_contra hnot
  push Not at hnot
  choose α hα_pos hα_lt z hz_det hz_re using fun k : ℕ ↦
    hnot ((k : ℝ) + 1)⁻¹ (inv_pos.mpr (by positivity))
  have hα_le1 : ∀ k, α k ≤ 1 := fun k ↦
    (hα_lt k).le.trans (inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) k]))
  have hz_bdd : ∃ R : ℝ, ∀ k, ‖z k‖ ≤ R := by
    let M0 := systemMatrix₀ W A H
    let M1 := systemMatrix₁ H
    let R : ℝ := ∑ p, ∑ q, (|M0 p q| + |M1 p q|)
    refine ⟨R, fun k ↦ ?_⟩
    have hz_root : ((systemMatrix W A H (α k)).map Complex.ofReal).charpoly.IsRoot (z k) := by
      rw [Polynomial.IsRoot, eval_charpoly_systemMatrix_eq_pow_mul_det_reduced hW_bal hA_bal H hB,
        hz_det k, mul_zero]
    have hdet : ((systemMatrix W A H (α k)).map Complex.ofReal - z k • 1).det = 0 := by
      have h0 := (Matrix.eval_charpoly ((systemMatrix W A H (α k)).map Complex.ofReal)
        (z k)).symm.trans hz_root
      have hsc : Matrix.scalar ((V × M) ⊕ (V × M)) (z k) =
          z k • (1 : Matrix ((V × M) ⊕ (V × M)) ((V × M) ⊕ (V × M)) ℂ) := by
        ext i j; simp [Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.one_apply]
      rw [hsc] at h0
      have hneg : (systemMatrix W A H (α k)).map Complex.ofReal - z k • 1 =
          -(z k • 1 - (systemMatrix W A H (α k)).map Complex.ofReal) := by simp [neg_sub]
      rw [hneg, Matrix.det_neg, h0, mul_zero]
    obtain ⟨v, hv_ne, hv_eq⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
    have heig : ((systemMatrix W A H (α k)).map Complex.ofReal) *ᵥ v = z k • v := by
      simpa [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero] using hv_eq
    obtain ⟨p, hp⟩ := Matrix.exists_mem_gershgorinRowDisk_of_mulVec_eq_smul heig hv_ne
    rw [Matrix.mem_gershgorinRowDisk_iff, Matrix.offDiagRowSum_def] at hp
    have htri : ‖z k‖ ≤ ∑ q, ‖((systemMatrix W A H (α k)).map Complex.ofReal) p q‖ := by
      have h1 : ‖z k‖ ≤ ‖z k - ((systemMatrix W A H (α k)).map Complex.ofReal) p p‖ +
          ‖((systemMatrix W A H (α k)).map Complex.ofReal) p p‖ := by
        simpa using norm_add_le (z k - ((systemMatrix W A H (α k)).map Complex.ofReal) p p)
          (((systemMatrix W A H (α k)).map Complex.ofReal) p p)
      have hsum := Finset.add_sum_erase Finset.univ
        (fun q ↦ ‖((systemMatrix W A H (α k)).map Complex.ofReal) p q‖) (Finset.mem_univ p)
      linarith
    calc ‖z k‖ ≤ ∑ q, ‖((systemMatrix W A H (α k)).map Complex.ofReal) p q‖ := htri
      _ ≤ ∑ q, (|M0 p q| + |M1 p q|) := by
          refine Finset.sum_le_sum fun q _ ↦ ?_
          rw [Matrix.map_apply, Complex.norm_real, Real.norm_eq_abs, systemMatrix_eq_add_smul,
            Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
          have h1 : |M0 p q + α k * M1 p q| ≤ |M0 p q| + |α k * M1 p q| := abs_add_le _ _
          have h2 : |α k * M1 p q| = α k * |M1 p q| := by
            rw [abs_mul, abs_of_pos (hα_pos k)]
          have h3 : α k * |M1 p q| ≤ 1 * |M1 p q| :=
            mul_le_mul_of_nonneg_right (hα_le1 k) (abs_nonneg _)
          linarith
      _ ≤ R := Finset.single_le_sum (fun r _ ↦ Finset.sum_nonneg fun q _ ↦
          add_nonneg (abs_nonneg _) (abs_nonneg _)) (Finset.mem_univ p) (f := fun r ↦
          ∑ q, (|M0 r q| + |M1 r q|))
  obtain ⟨R, hR⟩ := hz_bdd
  have hcomp : IsCompact (Metric.closedBall (0 : ℂ) R) := isCompact_closedBall 0 R
  have hz_mem : ∀ k, z k ∈ Metric.closedBall (0 : ℂ) R := fun k ↦ by
    simpa [Metric.mem_closedBall, dist_zero_right] using hR k
  obtain ⟨zstar, _, φ, hφ_mono, hz_lim⟩ := hcomp.tendsto_subseq hz_mem
  have hα_lim : Filter.Tendsto (fun k ↦ (α (φ k) : ℂ)) Filter.atTop (nhds 0) := by
    have hreal : Filter.Tendsto (fun k ↦ α (φ k)) Filter.atTop (nhds 0) := by
      refine squeeze_zero (fun k ↦ (hα_pos (φ k)).le) (fun k ↦ (hα_lt (φ k)).le) ?_
      have hinv : Filter.Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) Filter.atTop (nhds 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      exact hinv.comp hφ_mono.tendsto_atTop
    simpa [Function.comp_def] using Complex.continuous_ofReal.tendsto 0 |>.comp hreal
  have hzstar_re : 0 ≤ zstar.re :=
    ge_of_tendsto' (Complex.continuous_re.tendsto zstar |>.comp hz_lim) (fun k ↦ hz_re (φ k))
  have hcont_red : Continuous fun p : ℂ × ℂ ↦ (reducedSystemDetMatrix W A H B p.1 p.2).det := by
    refine Continuous.matrix_det ?_
    refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
    cases i <;> cases j <;>
      simp only [reducedSystemDetMatrix_def, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
        Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.add_apply, Matrix.sub_apply,
        Matrix.smul_apply, Matrix.mul_apply, smul_eq_mul]
    · fun_prop
    · fun_prop
    · fun_prop
    · fun_prop
  have hdet_lim : (reducedSystemDetMatrix W A H B 0 zstar).det = 0 := by
    have hlim := (hcont_red.tendsto (0, zstar)).comp (hα_lim.prodMk_nhds hz_lim)
    have hzero : Filter.Tendsto
        (fun k ↦ (reducedSystemDetMatrix W A H B (α (φ k) : ℂ) (z (φ k))).det)
        Filter.atTop (nhds 0) := by
      simp only [hz_det]; exact tendsto_const_nhds
    exact tendsto_nhds_unique hlim hzero
  have hzstar_eq_zero : zstar = 0 := by
    have h0_eq : reducedSystemDetMatrix W A H B 0 zstar =
        Matrix.fromBlocks (zstar • (1 : Matrix (Unit × M) (Unit × M) ℂ)) 0 0
          ((zstar • 1 - ((Bᵀ * negOutLaplacian A * B).map Complex.ofReal) ⊗ₖ (1 : Matrix M M ℂ)) *
            (zstar • 1 - ((Bᵀ * negOutLaplacian W * B).map Complex.ofReal) ⊗ₖ
              (1 : Matrix M M ℂ))) := by
      ext (a | a) (b | b) <;> simp [reducedSystemDetMatrix_def]
    rw [h0_eq, Matrix.det_fromBlocks_zero₁₂, Matrix.det_smul, Matrix.det_one, mul_one] at hdet_lim
    have hdet22 := reducedLaplacianProd_det_ne_zero (M := M) hW_nn hW_bal hW_conn
      hA_nn hA_bal hA_conn hB hzstar_re
    have hpow0 := (mul_eq_zero.mp hdet_lim).resolve_right hdet22
    by_cases hM : IsEmpty M
    · have hcard0 : Fintype.card (Unit × M) = 0 := Fintype.card_eq_zero
      rw [hcard0, pow_zero] at hpow0
      exact absurd hpow0 one_ne_zero
    · have : Nonempty M := not_isEmpty_iff.mp hM
      exact (pow_eq_zero_iff Fintype.card_ne_zero).mp hpow0
  have : Nonempty M := by
    by_contra hM
    rw [not_nonempty_iff] at hM
    have h0_eq : reducedSystemDetMatrix W A H B 0 zstar =
        Matrix.fromBlocks (zstar • (1 : Matrix (Unit × M) (Unit × M) ℂ)) 0 0
          ((zstar • 1 - ((Bᵀ * negOutLaplacian A * B).map Complex.ofReal) ⊗ₖ (1 : Matrix M M ℂ)) *
            (zstar • 1 - ((Bᵀ * negOutLaplacian W * B).map Complex.ofReal) ⊗ₖ
              (1 : Matrix M M ℂ))) := by
      ext (a | a) (b | b) <;> simp [reducedSystemDetMatrix_def]
    rw [h0_eq, Matrix.det_fromBlocks_zero₁₂, Matrix.det_smul, Matrix.det_one, mul_one,
      Fintype.card_eq_zero, pow_zero, one_mul] at hdet_lim
    exact reducedLaplacianProd_det_ne_zero (M := M) hW_nn hW_bal hW_conn
      hA_nn hA_bal hA_conn hB hzstar_re hdet_lim
  let n : ℕ := Fintype.card V - 1
  let scaledRed : ℂ → ℂ → ℂ → ℂ →
      Matrix ((Unit × M) ⊕ (Fin n × M)) ((Unit × M) ⊕ (Fin n × M)) ℂ := fun c1 c2 a w ↦
    let Q1 : Matrix V Unit ℂ := Matrix.of fun i _ ↦ (Matrix.consensusUnitVec V i : ℂ)
    let Q2 : Matrix V (Fin n) ℂ := B.map Complex.ofReal
    let HC : Matrix (V × M) (V × M) ℂ := (hessianBlockDiag H).map Complex.ofReal
    let H11 : Matrix (Unit × M) (Unit × M) ℂ := (Q1ᵀ ⊗ₖ 1) * HC * (Q1 ⊗ₖ 1)
    let H12 : Matrix (Unit × M) (Fin n × M) ℂ := (Q1ᵀ ⊗ₖ 1) * HC * (Q2 ⊗ₖ 1)
    let H21 : Matrix (Fin n × M) (Unit × M) ℂ := (Q2ᵀ ⊗ₖ 1) * HC * (Q1 ⊗ₖ 1)
    let H22 : Matrix (Fin n × M) (Fin n × M) ℂ := (Q2ᵀ ⊗ₖ 1) * HC * (Q2 ⊗ₖ 1)
    let Wred : Matrix (Fin n × M) (Fin n × M) ℂ :=
      ((Bᵀ * negOutLaplacian W * B).map Complex.ofReal) ⊗ₖ (1 : Matrix M M ℂ)
    let Ared : Matrix (Fin n × M) (Fin n × M) ℂ :=
      ((Bᵀ * negOutLaplacian A * B).map Complex.ofReal) ⊗ₖ (1 : Matrix M M ℂ)
    Matrix.fromBlocks
      (c1 • 1 + c2 • H11)
      (c2 • H12)
      ((a * w) • H21)
      ((w • 1 - Ared) * (w • 1 - Wred) + (a * w) • H22)
  have hcont_scaled : Continuous fun p : (ℂ × ℂ) × (ℂ × ℂ) ↦
      (scaledRed p.1.1 p.1.2 p.2.1 p.2.2).det := by
    refine Continuous.matrix_det ?_
    refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
    cases i <;> cases j <;>
      simp only [scaledRed, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
        Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.add_apply, Matrix.sub_apply,
        Matrix.smul_apply, Matrix.mul_apply, smul_eq_mul]
    · fun_prop
    · fun_prop
    · fun_prop
    · fun_prop
  have hscaled_det_zero : ∀ (k : ℕ) (s : ℂ), s ≠ 0 →
      (scaledRed (z (φ k) / s) ((α (φ k) : ℂ) / s) (α (φ k) : ℂ) (z (φ k))).det = 0 := by
    intro k s hs
    have hfac : Matrix.fromBlocks (s • (1 : Matrix (Unit × M) (Unit × M) ℂ)) 0 0 1 *
        scaledRed (z (φ k) / s) ((α (φ k) : ℂ) / s) (α (φ k) : ℂ) (z (φ k)) =
        reducedSystemDetMatrix W A H B (α (φ k) : ℂ) (z (φ k)) := by
      dsimp only [scaledRed]
      rw [reducedSystemDetMatrix_def, Matrix.fromBlocks_multiply]
      simp only [Matrix.zero_mul, zero_add, Matrix.one_mul, Matrix.smul_mul,
        Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one, smul_smul, smul_zero, add_zero]
      have hdiv1 : z (φ k) / s * s = z (φ k) := div_mul_cancel₀ _ hs
      have hdiv2 : (α (φ k) : ℂ) / s * s = (α (φ k) : ℂ) := div_mul_cancel₀ _ hs
      rw [hdiv1, hdiv2]
    have hmul0 : (Matrix.fromBlocks (s • (1 : Matrix (Unit × M) (Unit × M) ℂ)) 0 0 1 *
        scaledRed (z (φ k) / s) ((α (φ k) : ℂ) / s) (α (φ k) : ℂ) (z (φ k))).det = 0 := by
      rw [hfac]; exact hz_det (φ k)
    rw [Matrix.det_mul, Matrix.det_fromBlocks_zero₁₂, Matrix.det_smul, Matrix.det_one,
      Matrix.det_one, mul_one, mul_one] at hmul0
    exact (mul_eq_zero.mp hmul0).resolve_left (pow_ne_zero _ hs)
  set s : ℕ → ℝ := fun k ↦ max ‖z (φ k)‖ (α (φ k))
  have hs_pos : ∀ k, 0 < s k := fun k ↦ lt_of_lt_of_le (hα_pos (φ k)) (le_max_right _ _)
  have hc1_le : ∀ k, ‖z (φ k) / (s k : ℂ)‖ ≤ 1 := fun k ↦ by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (hs_pos k).le]
    exact (div_le_one (hs_pos k)).mpr (le_max_left _ _)
  have hc2_mem : ∀ k, α (φ k) / s k ∈ Set.Icc (0 : ℝ) 1 := fun k ↦
    ⟨div_nonneg (hα_pos (φ k)).le (hs_pos k).le, (div_le_one (hs_pos k)).mpr (le_max_right _ _)⟩
  have hcomp_prod : IsCompact (Metric.closedBall (0 : ℂ) 1 ×ˢ Set.Icc (0 : ℝ) 1) :=
    (isCompact_closedBall 0 1).prod isCompact_Icc
  obtain ⟨⟨u, t⟩, ⟨_, ht_mem⟩, ψ, hψ_mono, hut_lim⟩ := hcomp_prod.tendsto_subseq
    (x := fun k ↦ (z (φ k) / (s k : ℂ), α (φ k) / s k))
    (fun k ↦ ⟨by simpa [Metric.mem_closedBall, dist_zero_right] using hc1_le k, hc2_mem k⟩)
  have hu_lim : Filter.Tendsto (fun k ↦ z (φ (ψ k)) / (s (ψ k) : ℂ)) Filter.atTop (nhds u) :=
    (continuous_fst.tendsto (u, t)).comp hut_lim
  have ht_lim : Filter.Tendsto (fun k ↦ α (φ (ψ k)) / s (ψ k)) Filter.atTop (nhds t) :=
    (continuous_snd.tendsto (u, t)).comp hut_lim
  have htC_lim : Filter.Tendsto (fun k ↦ (α (φ (ψ k)) : ℂ) / (s (ψ k) : ℂ)) Filter.atTop
      (nhds (t : ℂ)) := by
    simpa [Function.comp_def, Complex.ofReal_div] using
      (Complex.continuous_ofReal.tendsto t).comp ht_lim
  have hmax1 : max ‖u‖ t = 1 := by
    have h1 : ∀ k, max ‖z (φ (ψ k)) / (s (ψ k) : ℂ)‖ (α (φ (ψ k)) / s (ψ k)) = 1 := fun k ↦ by
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (hs_pos (ψ k)).le]
      rcases le_total ‖z (φ (ψ k))‖ (α (φ (ψ k))) with hle | hle
      · have hs_eq : s (ψ k) = α (φ (ψ k)) := max_eq_right hle
        rw [hs_eq, div_self (hα_pos (φ (ψ k))).ne',
          max_eq_right ((div_le_one (hα_pos (φ (ψ k)))).mpr hle)]
      · have hs_eq : s (ψ k) = ‖z (φ (ψ k))‖ := max_eq_left hle
        have hnorm_pos : 0 < ‖z (φ (ψ k))‖ := hs_eq ▸ hs_pos (ψ k)
        rw [hs_eq, div_self hnorm_pos.ne', max_eq_left ((div_le_one hnorm_pos).mpr hle)]
    have hlim_max : Filter.Tendsto
        (fun k ↦ max ‖z (φ (ψ k)) / (s (ψ k) : ℂ)‖ (α (φ (ψ k)) / s (ψ k)))
        Filter.atTop (nhds (max ‖u‖ t)) :=
      (continuous_norm.tendsto u |>.comp hu_lim).max ht_lim
    have hlim_one : Filter.Tendsto
        (fun k ↦ max ‖z (φ (ψ k)) / (s (ψ k) : ℂ)‖ (α (φ (ψ k)) / s (ψ k)))
        Filter.atTop (nhds (1 : ℝ)) := by simp only [h1]; exact tendsto_const_nhds
    exact tendsto_nhds_unique hlim_max hlim_one
  have hu_re : 0 ≤ u.re := by
    refine ge_of_tendsto' (Complex.continuous_re.tendsto u |>.comp hu_lim) fun k ↦ ?_
    dsimp only [Function.comp_apply]
    have hdiv_re : (z (φ (ψ k)) / (s (ψ k) : ℂ)).re = (z (φ (ψ k))).re / s (ψ k) := by
      simp [Complex.div_ofReal_re]
    rw [hdiv_re]
    exact div_nonneg (hz_re (φ (ψ k))) (hs_pos (ψ k)).le
  have hdet_ut : (scaledRed u (t : ℂ) 0 0).det = 0 := by
    have hα_sub := hα_lim.comp hψ_mono.tendsto_atTop
    have hz_sub : Filter.Tendsto (fun k ↦ z (φ (ψ k))) Filter.atTop (nhds 0) := by
      rw [← hzstar_eq_zero]; exact hz_lim.comp hψ_mono.tendsto_atTop
    have hlim := (hcont_scaled.tendsto ((u, (t : ℂ)), (0, 0))).comp
      ((hu_lim.prodMk_nhds htC_lim).prodMk_nhds (hα_sub.prodMk_nhds hz_sub))
    have hzero : Filter.Tendsto
        (fun k ↦ (scaledRed (z (φ (ψ k)) / (s (ψ k) : ℂ)) ((α (φ (ψ k)) : ℂ) / (s (ψ k) : ℂ))
          (α (φ (ψ k)) : ℂ) (z (φ (ψ k)))).det) Filter.atTop (nhds 0) := by
      have h0 : ∀ k, (scaledRed (z (φ (ψ k)) / (s (ψ k) : ℂ))
          ((α (φ (ψ k)) : ℂ) / (s (ψ k) : ℂ)) (α (φ (ψ k)) : ℂ) (z (φ (ψ k)))).det = 0 :=
        fun k ↦ hscaled_det_zero (ψ k) (s (ψ k) : ℂ)
          (Complex.ofReal_ne_zero.mpr (hs_pos (ψ k)).ne')
      simp only [h0]; exact tendsto_const_nhds
    exact tendsto_nhds_unique hlim hzero
  let he : Unit × M ≃ M := Equiv.punitProd M
  have hhe : ∀ x : Unit × M, he x = x.2 := fun _ ↦ rfl
  have hscaled0 : scaledRed u (t : ℂ) 0 0 =
      Matrix.fromBlocks
        (u • 1 + (t : ℂ) •
          (((Fintype.card V : ℝ)⁻¹ • ∑ i : V, H i).map Complex.ofReal).submatrix he he)
        ((t : ℂ) • (((Matrix.of fun i (_ : Unit) ↦ (Matrix.consensusUnitVec V i : ℂ))ᵀ ⊗ₖ 1) *
          (hessianBlockDiag H).map Complex.ofReal * (B.map Complex.ofReal ⊗ₖ 1)))
        0
        (((0 : ℂ) • 1 -
            ((Bᵀ * negOutLaplacian A * B).map Complex.ofReal) ⊗ₖ (1 : Matrix M M ℂ)) *
          ((0 : ℂ) • 1 -
            ((Bᵀ * negOutLaplacian W * B).map Complex.ofReal) ⊗ₖ (1 : Matrix M M ℂ))) := by
    ext (pa | pa) (pb | pb)
    · simp only [scaledRed, Matrix.fromBlocks_apply₁₁, Matrix.add_apply, Matrix.smul_apply,
        Matrix.one_apply, Matrix.submatrix_apply, Matrix.map_apply, smul_eq_mul, hhe]
      rw [reducedSystemDetMatrix_H11_eq H pa pb]
      simp [Matrix.smul_apply, smul_eq_mul]
    · simp [scaledRed]
    · simp [scaledRed]
    · simp [scaledRed]
  rw [hscaled0, Matrix.det_fromBlocks_zero₂₁] at hdet_ut
  have hdet22 := reducedLaplacianProd_det_ne_zero (M := M) hW_nn hW_bal hW_conn
    hA_nn hA_bal hA_conn hB (z := (0 : ℂ)) (by simp)
  have hdet11_zero := (mul_eq_zero.mp hdet_ut).resolve_right hdet22
  have hdetM : (u • (1 : Matrix M M ℂ) +
      (t : ℂ) • ((Fintype.card V : ℝ)⁻¹ • ∑ i : V, H i).map Complex.ofReal).det = 0 := by
    rw [← Matrix.det_submatrix_equiv_self he]
    convert hdet11_zero using 1
    congr 1
    ext p q
    simp [Matrix.submatrix_apply, Matrix.one_apply, hhe, Prod.ext_iff]
  have ht_nonneg : (0 : ℝ) ≤ t := ht_mem.1
  rcases eq_or_lt_of_le ht_nonneg with ht0 | ht_pos
  · rw [← ht0, Complex.ofReal_zero, zero_smul, add_zero, Matrix.det_smul, Matrix.det_one,
      mul_one] at hdetM
    have hu0 : u = 0 := (pow_eq_zero_iff Fintype.card_ne_zero).mp hdetM
    rw [hu0, norm_zero, ← ht0, max_self] at hmax1
    norm_num at hmax1
  · have hdiv : ((u / (t : ℂ)) • (1 : Matrix M M ℂ) +
        ((Fintype.card V : ℝ)⁻¹ • ∑ i : V, H i).map Complex.ofReal).det = 0 := by
      have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht_pos.ne'
      have hsc : u • (1 : Matrix M M ℂ) +
          (t : ℂ) • ((Fintype.card V : ℝ)⁻¹ • ∑ i : V, H i).map Complex.ofReal =
          (t : ℂ) • ((u / (t : ℂ)) • 1 +
            ((Fintype.card V : ℝ)⁻¹ • ∑ i : V, H i).map Complex.ofReal) := by
        rw [smul_add, smul_smul, mul_div_cancel₀ u htC]
      rw [hsc, Matrix.det_smul] at hdetM
      exact (mul_eq_zero.mp hdetM).resolve_left (pow_ne_zero _ htC)
    have hlt := re_neg_of_det_add_posDef_eq_zero (avgHessian_posDef hH) hdiv
    have hre_div : (u / (t : ℂ)).re = u.re / t := by simp [Complex.div_ofReal_re]
    rw [hre_div] at hlt
    have hnonneg : 0 ≤ u.re / t := div_nonneg hu_re ht_pos.le
    linarith

/-- **Section IV.A (Discrete-time spectral stability of `M_d(η, α) = I + η M(α)`)**:
Under strongly connected weight-balanced `W, A`, positive definite local Hessians `H_i`, and
any `0 < α < α₀` (from `exists_alpha_systemMatrix_spectrum_lhp`), for sufficiently small Euler
step-size `η > 0`, every eigenvalue `μ` of `M_d(η, α) = I + η M(α)` satisfies `‖μ‖ ≤ 1`,
eigenvalue `1` has algebraic multiplicity `Fintype.card M`, and every eigenvalue `μ ≠ 1` lies
strictly inside the open unit disk `‖μ‖ < 1`. -/
theorem exists_eta_eulerSystemMatrix_spectrum_unitDisk [Nonempty V]
    {W A : Matrix V V ℝ}
    (hW_nn : W.IsNonnegWeightMatrix) (hW_bal : W.IsWeightBalanced) (hW_conn : W.IsStronglyConnected)
    (hA_nn : A.IsNonnegWeightMatrix) (hA_bal : A.IsWeightBalanced) (hA_conn : A.IsStronglyConnected)
    {H : V → Matrix M M ℝ} (hH : ∀ i, (H i).PosDef) :
    ∃ α₀ : ℝ, 0 < α₀ ∧ ∀ α : ℝ, 0 < α → α < α₀ →
      ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ η : ℝ, 0 < η → η < η₀ →
        ((eulerSystemMatrix W A H η α).map Complex.ofReal).charpoly.rootMultiplicity 1 =
          Fintype.card M ∧
        ∀ μ : ℂ, ((eulerSystemMatrix W A H η α).map Complex.ofReal).charpoly.IsRoot μ →
          ‖μ‖ ≤ 1 ∧ (μ ≠ 1 → ‖μ‖ < 1) := by
  obtain ⟨α₀, hα₀, hspec⟩ :=
    exists_alpha_systemMatrix_spectrum_lhp hW_nn hW_bal hW_conn hA_nn hA_bal hA_conn hH
  refine ⟨α₀, hα₀, fun α hα_pos hα_lt ↦ ?_⟩
  obtain ⟨hrm0, hlhp⟩ := hspec α hα_pos hα_lt
  set p : ℂ[X] := ((systemMatrix W A H α).map Complex.ofReal).charpoly
  have hp_ne : p ≠ 0 := (Matrix.charpoly_monic _).ne_zero
  classical
  set S : Finset ℂ := p.roots.toFinset.erase 0
  have hS_pos : ∀ z ∈ S, 0 < 2 * |z.re| / ‖z‖ ^ 2 := by
    intro z hz
    have hne : z ≠ 0 := (Finset.mem_erase.mp hz).1
    have hroot : p.IsRoot z := (Polynomial.mem_roots hp_ne).mp
      (Multiset.mem_toFinset.mp (Finset.mem_erase.mp hz).2)
    have hre : z.re < 0 := (hlhp z hroot).2 hne
    exact div_pos (mul_pos two_pos (abs_pos.mpr hre.ne)) (sq_pos_of_pos (norm_pos_iff.mpr hne))
  set η₀ : ℝ := if hS : S.Nonempty then S.inf' hS (fun z ↦ 2 * |z.re| / ‖z‖ ^ 2) else 1
  have hη₀_pos : 0 < η₀ := by
    dsimp [η₀]
    split_ifs with hS
    · rw [Finset.lt_inf'_iff]; exact hS_pos
    · exact zero_lt_one
  refine ⟨η₀, hη₀_pos, fun η hη_pos hη_lt ↦ ?_⟩
  have hηC : (η : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hη_pos.ne'
  set q : ℂ[X] := ((eulerSystemMatrix W A H η α).map Complex.ofReal).charpoly
  have hq_eval : ∀ μ : ℂ,
      q.eval μ = (η : ℂ) ^ Fintype.card ((V × M) ⊕ (V × M)) * p.eval ((μ - 1) / (η : ℂ)) := by
    intro μ
    rw [Matrix.eval_charpoly, Matrix.eval_charpoly]
    have hsc : ∀ c : ℂ, Matrix.scalar ((V × M) ⊕ (V × M)) c =
        c • (1 : Matrix ((V × M) ⊕ (V × M)) ((V × M) ⊕ (V × M)) ℂ) := fun c ↦ by
      ext i j; simp [Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.one_apply]
    rw [hsc, hsc]
    have hmat : μ • 1 - (eulerSystemMatrix W A H η α).map Complex.ofReal =
        (η : ℂ) • (((μ - 1) / (η : ℂ)) • 1 - (systemMatrix W A H α).map Complex.ofReal) := by
      ext i j
      simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.map_apply, eulerSystemMatrix_def,
        Matrix.add_apply, Matrix.one_apply, smul_eq_mul]
      by_cases hij : i = j
      · subst hij
        simp only [↓reduceIte, mul_one, Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_mul]
        field_simp [hηC]
        ring
      · simp [hij]
    rw [hmat, Matrix.det_smul]
  have hq_eq : q = Polynomial.C ((η : ℂ) ^ Fintype.card ((V × M) ⊕ (V × M))) *
      p.comp (Polynomial.C (η : ℂ)⁻¹ * (Polynomial.X - Polynomial.C 1)) := by
    apply Polynomial.funext
    intro μ
    rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_comp, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
      show (η : ℂ)⁻¹ * (μ - 1) = (μ - 1) / (η : ℂ) by ring]
    exact hq_eval μ
  have hrm1 : q.rootMultiplicity 1 = Fintype.card M := by
    have hq_ne : q ≠ 0 := (Matrix.charpoly_monic _).ne_zero
    have hdvd_iff : ∀ k : ℕ,
        (Polynomial.X - Polynomial.C (1 : ℂ)) ^ k ∣ q ↔
          (Polynomial.X - Polynomial.C (0 : ℂ)) ^ k ∣ p := by
      intro k
      constructor
      · rintro ⟨r, hr⟩
        have hcomp : p = Polynomial.C ((η : ℂ)⁻¹ ^ Fintype.card ((V × M) ⊕ (V × M))) *
            q.comp (Polynomial.C (η : ℂ) * Polynomial.X + Polynomial.C 1) := by
          apply Polynomial.funext
          intro z
          rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_comp, Polynomial.eval_add,
            Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_C,
            hq_eval]
          have hsimp : ((η : ℂ) * z + 1 - 1) / (η : ℂ) = z := by field_simp [hηC]; ring
          rw [hsimp, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ hηC, one_pow, one_mul]
        rw [hcomp, hr, Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.sub_comp,
          Polynomial.X_comp, Polynomial.C_comp, add_sub_cancel_right]
        refine ⟨Polynomial.C ((η : ℂ)⁻¹ ^ Fintype.card ((V × M) ⊕ (V × M))) *
            (Polynomial.C (η : ℂ)) ^ k *
            r.comp (Polynomial.C (η : ℂ) * Polynomial.X + Polynomial.C 1), ?_⟩
        simp only [map_zero, sub_zero, mul_pow]; ring
      · rintro ⟨r, hr⟩
        rw [hq_eq, hr, Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.sub_comp,
          Polynomial.X_comp, Polynomial.C_comp, map_zero, sub_zero]
        refine ⟨Polynomial.C ((η : ℂ) ^ Fintype.card ((V × M) ⊕ (V × M))) *
            (Polynomial.C (η : ℂ)⁻¹) ^ k *
            r.comp (Polynomial.C (η : ℂ)⁻¹ * (Polynomial.X - Polynomial.C 1)), ?_⟩
        rw [mul_pow]; ring
    apply le_antisymm
    · by_contra hgt
      push Not at hgt
      have h1 : (Polynomial.X - Polynomial.C (1 : ℂ)) ^ (Fintype.card M + 1) ∣ q :=
        (Polynomial.le_rootMultiplicity_iff hq_ne).mp hgt
      have h2 := (hdvd_iff (Fintype.card M + 1)).mp h1
      have h3 := (Polynomial.le_rootMultiplicity_iff hp_ne).mpr h2
      omega
    · rw [Polynomial.le_rootMultiplicity_iff hq_ne, hdvd_iff,
        ← Polynomial.le_rootMultiplicity_iff hp_ne, hrm0]
  refine ⟨hrm1, fun μ hμ ↦ ?_⟩
  by_cases hμ1 : μ = 1
  · subst hμ1; exact ⟨by simp, fun h ↦ absurd rfl h⟩
  · set z : ℂ := (μ - 1) / (η : ℂ)
    have hz_ne : z ≠ 0 := div_ne_zero (sub_ne_zero.mpr hμ1) hηC
    have hz_root : p.IsRoot z := by
      have h0 := hq_eval μ
      rw [hμ.eq_zero] at h0
      exact (mul_eq_zero.mp h0.symm).resolve_left (pow_ne_zero _ hηC)
    have hz_re : z.re < 0 := (hlhp z hz_root).2 hz_ne
    have hz_mem : z ∈ S := Finset.mem_erase.mpr
      ⟨hz_ne, Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hp_ne).mpr hz_root)⟩
    have hη_bound : η < 2 * |z.re| / ‖z‖ ^ 2 := by
      have hle : η₀ ≤ 2 * |z.re| / ‖z‖ ^ 2 := by
        dsimp [η₀]
        simp only [show S.Nonempty from ⟨z, hz_mem⟩, ↓reduceDIte]
        exact Finset.inf'_le _ hz_mem
      exact hη_lt.trans_le hle
    have hμ_eq : μ = 1 + (η : ℂ) * z := by dsimp [z]; field_simp [hηC]; ring
    have hlt1 : ‖μ‖ < 1 := by
      rw [hμ_eq]
      exact (eulerStep_eigenvalue_norm_lt_one_iff hz_re hη_pos).mpr hη_bound
    exact ⟨hlt1.le, fun _ ↦ hlt1⟩

end DiscreteSystem

section UndirectedPerturbationCases

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Eqs. (32)–(34) (`\label{eq_dmalpha1}`, `\label{eq_dmalpha2}`, `\label{eq_dmalpha3}`)**:
Exact quadratic/block evaluations of `M₁ = [[0, -I], [0, -H]]` on the symmetric-graph
eigenvector blocks `[v_w; 0]` and `[0; v_a]` for `m = 1` (with `H = diag(h)` positive definite):
1. `[v_w; 0]ᵀ M₁ [v_w; 0] = 0` (Eq. (32));
2. `[0; v_a]ᵀ M₁ [0; v_a] = -∑ i, h_i * (v_a i)^2 < 0` for `v_a ≠ 0` and `h_i > 0` (Eq. (33));
3. The `2 × 2` block projection onto `[[v_w, 0], [0, v_a]]` is upper triangular with diagonal
   entries `0` and `-∑ i, h_i * (v_a i)^2` (Eq. (34)). -/
theorem undirected_perturbation_case_identities (h : V → ℝ) (vw va : V → ℝ) :
    let M₁ : Matrix (V ⊕ V) (V ⊕ V) ℝ :=
      Matrix.fromBlocks 0 (-(1 : Matrix V V ℝ)) 0 (-(Matrix.diagonal h))
    let u₁ : V ⊕ V → ℝ := Sum.elim vw 0
    let u₂ : V ⊕ V → ℝ := Sum.elim 0 va
    u₁ ⬝ᵥ (M₁ *ᵥ u₁) = 0 ∧
      u₂ ⬝ᵥ (M₁ *ᵥ u₂) = -∑ i, h i * (va i) ^ 2 ∧
      u₂ ⬝ᵥ (M₁ *ᵥ u₁) = 0 ∧
      ((∀ i, 0 < h i) → va ≠ 0 → u₂ ⬝ᵥ (M₁ *ᵥ u₂) < 0) := by
  dsimp only
  set M₁ : Matrix (V ⊕ V) (V ⊕ V) ℝ :=
    Matrix.fromBlocks 0 (-(1 : Matrix V V ℝ)) 0 (-(Matrix.diagonal h))
  have h11 : Sum.elim vw 0 ⬝ᵥ (M₁ *ᵥ Sum.elim vw 0) = 0 := by
    simp [M₁, Matrix.fromBlocks_mulVec, dotProduct]
  have h21 : Sum.elim 0 va ⬝ᵥ (M₁ *ᵥ Sum.elim vw 0) = 0 := by
    simp [M₁, Matrix.fromBlocks_mulVec, dotProduct]
  have h22 : Sum.elim 0 va ⬝ᵥ (M₁ *ᵥ Sum.elim 0 va) = -∑ i, h i * (va i) ^ 2 := by
    simp only [M₁, Matrix.fromBlocks_mulVec, Matrix.zero_mulVec, Matrix.neg_mulVec,
      Matrix.mulVec_diagonal, Sum.elim_comp_inl, Sum.elim_comp_inr, dotProduct,
      Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, zero_mul,
      Finset.sum_const_zero, zero_add, Pi.neg_apply, mul_neg, Finset.sum_neg_distrib, neg_zero]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  refine ⟨h11, h22, h21, fun hh hva ↦ ?_⟩
  rw [h22, neg_lt_zero]
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hva
  exact lt_of_lt_of_le (mul_pos (hh i₀) (sq_pos_of_ne_zero hi₀))
    (Finset.single_le_sum (fun i _ ↦ mul_nonneg (hh i).le (sq_nonneg _)) (Finset.mem_univ i₀))

end UndirectedPerturbationCases

end Papers.arxiv_2311_07939
