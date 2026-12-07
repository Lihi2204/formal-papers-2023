module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maria Manfredini, Stefano Pagliarani,
   Sergio Polidoro, "Intrinsic H\"older spaces for fractional kinetic operators",
   arXiv:2309.16350 (v2), https://arxiv.org/abs/2309.16350, DOI:
   https://doi.org/10.1007/s00028-025-01062-0. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2309_16350.LocalDomainTaylorAux

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Compactness.Compact

/-!
# Bounded-Domain Theorem 16 (`th:main_loc`) under `InDomainLocalIntrinsicHolder`

Proves the three forms of Section 5 Theorem 16 (`th:main_loc`) directly for the literal
bounded-subdomain local spaces `InDomainLocalIntrinsicHolder` (`def:intrinsic_alpha_Holder_local`,
`def:C_alpha_spaces_local`), building on `LocalDomainTaylorAux.lean`:
1. General rank-$d$ non-degenerate drift `B` with `domainInhomogeneousNorm`:
   `domainIntrinsicHolder_characterization` and `domainTaylor_bound`.
2. Homogeneous drift ($B_{11} = B_{21} = B_{22} = 0$, arbitrary invertible $B_{12}$) with
   `domainIntrinsicHolderSeminorm`: `domainIntrinsicHolder_homogeneous_characterization` and
   `domainTaylor_homogeneous_bound`.
3. Galilean drift (`galileanBlockDrift d`) with constant $1$ and `domainIntrinsicHolderSeminorm`:
   `domainIntrinsicHolder_galilean_characterization` and `domainTaylor_galilean_bound`.
-/

public section

noncomputable section

namespace Papers.arxiv_2309_16350

open Finset Filter KineticTransport Metric Set Topology
open scoped NNReal

variable {d : ℕ}

/-! ### 1. Spatial Commutator and Spatial Multi-Index Step for Bounded-Domain Spaces -/

private lemma domain_XBi_commutator {B : BlockDrift d} (hB : B.NonDegenerate)
    {Ω : Set (KolmogorovGroup B.toCLM)} (hΩ : IsOpen Ω) {θ δ : ℝ} (hθ : 0 < θ)
    (hδ : 1 + θ < δ) {u : KolmogorovGroup B.toCLM → ℝ}
    (hu : InDomainLocalIntrinsicHolder B Ω θ δ u) :
    (∀ (j : Fin d), ∀ z ∈ Ω, XBiDifferentiableAt B j u z ∧
      XBiDeriv B j u z = ∑ i : Fin d, (B.invB₁₂ hB (coordBasis j)).ofLp i *
        (ZBiDeriv B i (YBDeriv B u) z - YBDeriv B (ZBiDeriv B i u) z -
          ∑ m : Fin d, (B.B₂₂ (coordBasis i)).ofLp m * ZBiDeriv B m u z)) := by
  intro j z hz
  obtain ⟨U, hU, hzU⟩ := exists_ball_boundedDomainSubset B hΩ hz
  obtain ⟨hU_open, _, hU_comp, hU_sub⟩ := (isBoundedDomainSubset_def B Ω U).mp hU
  have huU := inDomainLocalIntrinsicHolder_restrict hΩ hU_comp hU_sub hu
  obtain ⟨hd, heq⟩ := localXBiDeriv_eq_commutator hB hU_open hθ hδ huU j hzU
  refine ⟨hd, heq.trans (Finset.sum_congr rfl fun i _ ↦ ?_)⟩
  rw [ZBDeriv_eq_sum_ZBiDeriv hB hU_open hθ (by linarith : 1 < δ) huU (B.B₂₂ (coordBasis i)) hzU]

private lemma domain_XBi_step_general {B : BlockDrift d} (hB : B.NonDegenerate)
    {Ω : Set (KolmogorovGroup B.toCLM)} (hΩ : IsOpen Ω) {θ δ : ℝ} (hθ : 0 < θ)
    (hδ : 1 + θ < δ) :
    ∃ C_δ ≥ (1 : ℝ), ∀ {u : KolmogorovGroup B.toCLM → ℝ},
      InDomainLocalIntrinsicHolder B Ω θ δ u →
      (∀ (j : Fin d), ∀ z ∈ Ω, XBiDifferentiableAt B j u z) ∧
      (∀ j : Fin d, InDomainLocalIntrinsicHolder B Ω θ (δ - (1 + θ)) (XBiDeriv B j u)) ∧
      (∀ j : Fin d, ∀ Ω₀, IsBoundedDomainSubset B Ω Ω₀ →
        domainInhomogeneousNorm B Ω Ω₀ θ (δ - (1 + θ)) (XBiDeriv B j u) ≤
          C_δ * domainInhomogeneousNorm B Ω Ω₀ θ δ u) := by
  have hrem_pos : 0 < δ - (1 + θ) := sub_pos.mpr hδ
  obtain ⟨C_m, hCm, hmono⟩ :=
    domainInhomogeneousNorm_mono hB hΩ hθ hrem_pos (by linarith : δ - (1 + θ) ≤ δ - 1)
  let C_δ : ℝ := 1 + ∑ j : Fin d, ∑ i : Fin d, |(B.invB₁₂ hB (coordBasis j)).ofLp i| *
    (2 + C_m * ∑ m : Fin d, |(B.B₂₂ (coordBasis i)).ofLp m|)
  have hC_ge1 : 1 ≤ C_δ := le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ mul_nonneg (abs_nonneg _) (by positivity))
  refine ⟨C_δ, hC_ge1, fun {u} hu ↦ ?_⟩
  have hcomm := domain_XBi_commutator hB hΩ hθ hδ hu
  have hY_step := domainStepYB_of_theta_lt hθ (by linarith : θ < δ) hu
  have hZ_step := domainStepZBi_of_one_lt hθ (by linarith : 1 < δ) hu
  have hZY := domainStepZBi_of_one_lt hθ (by linarith : 1 < δ - θ) hY_step.2.1
  have hYZ := fun i ↦ domainStepYB_of_theta_lt hθ (by linarith : θ < δ - 1) (hZ_step.2.1 i)
  have hZ_mono : ∀ m : Fin d,
      InDomainLocalIntrinsicHolder B Ω θ (δ - (1 + θ)) (ZBiDeriv B m u) := fun m ↦
    inDomainLocalIntrinsicHolder_mono hB hΩ hθ hrem_pos (by linarith) (hZ_step.2.1 m)
  let term_i : Fin d → KolmogorovGroup B.toCLM → ℝ := fun i ↦
    ZBiDeriv B i (YBDeriv B u) + (-1 : ℝ) • YBDeriv B (ZBiDeriv B i u) +
      ∑ m : Fin d, (-(B.B₂₂ (coordBasis i)).ofLp m) • ZBiDeriv B m u
  have hZY_reg : ∀ i, InDomainLocalIntrinsicHolder B Ω θ (δ - (1 + θ))
      (ZBiDeriv B i (YBDeriv B u)) := fun i ↦ by
    simpa only [show δ - θ - 1 = δ - (1 + θ) by ring] using hZY.2.1 i
  have hYZ_reg : ∀ i, InDomainLocalIntrinsicHolder B Ω θ (δ - (1 + θ))
      (YBDeriv B (ZBiDeriv B i u)) := fun i ↦ by
    simpa only [show δ - 1 - θ = δ - (1 + θ) by ring] using (hYZ i).2.1
  have hterm_reg : ∀ i : Fin d, InDomainLocalIntrinsicHolder B Ω θ (δ - (1 + θ)) (term_i i) := by
    intro i
    have hsum_reg := (inDomainLocalIntrinsicHolder_lincomb_finset hB hΩ hθ hrem_pos Finset.univ
      (fun m ↦ -(B.B₂₂ (coordBasis i)).ofLp m) (fun m ↦ ZBiDeriv B m u)
      (fun m _ ↦ hZ_mono m)).1
    simpa [term_i] using (inDomainLocalIntrinsicHolder_lincomb hΩ 1 1
      ((inDomainLocalIntrinsicHolder_lincomb hΩ 1 (-1) (hZY_reg i) (hYZ_reg i)).1) hsum_reg).1
  have hX_congr : ∀ j : Fin d, Set.EqOn (XBiDeriv B j u)
      (∑ i : Fin d, (B.invB₁₂ hB (coordBasis j)).ofLp i • term_i i) Ω := fun j z hz ↦ by
    rw [(hcomm j z hz).2]
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul, term_i]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [neg_mul, Finset.sum_neg_distrib]; ring
  have hlin := fun j ↦ inDomainLocalIntrinsicHolder_lincomb_finset hB hΩ hθ hrem_pos Finset.univ
    (fun i ↦ (B.invB₁₂ hB (coordBasis j)).ofLp i) term_i (fun i _ ↦ hterm_reg i)
  refine ⟨fun j z hz ↦ (hcomm j z hz).1,
    fun j ↦ (inDomainLocalIntrinsicHolder_congrOn hΩ (hX_congr j)).mpr (hlin j).1,
    fun j Ω₀ hΩ₀ ↦ ?_⟩
  rw [domainInhomogeneousNorm_congrOn hΩ hΩ₀.subset hθ hrem_pos (hX_congr j)]
  have hterm_le : ∀ i : Fin d, domainInhomogeneousNorm B Ω Ω₀ θ (δ - (1 + θ)) (term_i i) ≤
      (2 + C_m * ∑ m : Fin d, |(B.B₂₂ (coordBasis i)).ofLp m|) *
        domainInhomogeneousNorm B Ω Ω₀ θ δ u := fun i ↦ by
    have hsum_lin := (inDomainLocalIntrinsicHolder_lincomb_finset hB hΩ hθ hrem_pos Finset.univ
      (fun m ↦ -(B.B₂₂ (coordBasis i)).ofLp m) (fun m ↦ ZBiDeriv B m u)
      (fun m _ ↦ hZ_mono m)).2.2 Ω₀ hΩ₀
    have h12 := (inDomainLocalIntrinsicHolder_lincomb hΩ 1 (-1) (hZY_reg i)
      (hYZ_reg i)).2.2 hB Ω₀ hΩ₀
    have h123 := (inDomainLocalIntrinsicHolder_lincomb hΩ 1 1
      ((inDomainLocalIntrinsicHolder_lincomb hΩ 1 (-1) (hZY_reg i) (hYZ_reg i)).1)
      ((inDomainLocalIntrinsicHolder_lincomb_finset hB hΩ hθ hrem_pos Finset.univ
        (fun m ↦ -(B.B₂₂ (coordBasis i)).ofLp m) (fun m ↦ ZBiDeriv B m u)
        (fun m _ ↦ hZ_mono m)).1)).2.2 hB Ω₀ hΩ₀
    simp only [one_smul, abs_one, one_mul, abs_neg] at h12 h123 hsum_lin
    have hzy_le : domainInhomogeneousNorm B Ω Ω₀ θ (δ - (1 + θ))
        (ZBiDeriv B i (YBDeriv B u)) ≤ domainInhomogeneousNorm B Ω Ω₀ θ δ u := by
      have h1 := (Finset.single_le_sum (fun m _ ↦ domainInhomogeneousNorm_nonneg B Ω Ω₀ θ
        (δ - θ - 1) (ZBiDeriv B m (YBDeriv B u))) (Finset.mem_univ i)).trans (hZY.2.2.2 Ω₀)
      rw [show δ - θ - 1 = δ - (1 + θ) by ring] at h1
      exact h1.trans (hY_step.2.2.2 Ω₀)
    have hyz_le : domainInhomogeneousNorm B Ω Ω₀ θ (δ - (1 + θ))
        (YBDeriv B (ZBiDeriv B i u)) ≤ domainInhomogeneousNorm B Ω Ω₀ θ δ u := by
      have h1 : domainInhomogeneousNorm B Ω Ω₀ θ (δ - (1 + θ)) (YBDeriv B (ZBiDeriv B i u)) ≤
          domainInhomogeneousNorm B Ω Ω₀ θ (δ - 1) (ZBiDeriv B i u) := by
        simpa only [show δ - 1 - θ = δ - (1 + θ) by ring] using (hYZ i).2.2.2 Ω₀
      have h2 := (Finset.single_le_sum (fun m _ ↦ domainInhomogeneousNorm_nonneg B Ω Ω₀ θ
        (δ - 1) (ZBiDeriv B m u)) (Finset.mem_univ i)).trans (hZ_step.2.2.2 Ω₀)
      exact h1.trans h2
    have hzm_le : ∀ m : Fin d,
        domainInhomogeneousNorm B Ω Ω₀ θ (δ - (1 + θ)) (ZBiDeriv B m u) ≤
          C_m * domainInhomogeneousNorm B Ω Ω₀ θ δ u := fun m ↦ by
      have h1 := hmono (hZ_step.2.1 m) Ω₀ hΩ₀
      have h2 := (Finset.single_le_sum (fun m' _ ↦ domainInhomogeneousNorm_nonneg B Ω Ω₀ θ
        (δ - 1) (ZBiDeriv B m' u)) (Finset.mem_univ m)).trans (hZ_step.2.2.2 Ω₀)
      exact h1.trans (mul_le_mul_of_nonneg_left h2 (zero_le_one.trans hCm))
    have hsum_zm : ∑ m : Fin d, |(B.B₂₂ (coordBasis i)).ofLp m| *
          domainInhomogeneousNorm B Ω Ω₀ θ (δ - (1 + θ)) (ZBiDeriv B m u) ≤
        (C_m * ∑ m : Fin d, |(B.B₂₂ (coordBasis i)).ofLp m|) *
          domainInhomogeneousNorm B Ω Ω₀ θ δ u := by
      calc ∑ m : Fin d, |(B.B₂₂ (coordBasis i)).ofLp m| *
            domainInhomogeneousNorm B Ω Ω₀ θ (δ - (1 + θ)) (ZBiDeriv B m u)
        _ ≤ ∑ m : Fin d, |(B.B₂₂ (coordBasis i)).ofLp m| *
              (C_m * domainInhomogeneousNorm B Ω Ω₀ θ δ u) :=
            Finset.sum_le_sum fun m _ ↦ mul_le_mul_of_nonneg_left (hzm_le m) (abs_nonneg _)
        _ = (C_m * ∑ m : Fin d, |(B.B₂₂ (coordBasis i)).ofLp m|) *
              domainInhomogeneousNorm B Ω Ω₀ θ δ u := by
            rw [← Finset.sum_mul]; ring
    have hfull : domainInhomogeneousNorm B Ω Ω₀ θ (δ - (1 + θ)) (term_i i) ≤
        domainInhomogeneousNorm B Ω Ω₀ θ (δ - (1 + θ)) (ZBiDeriv B i (YBDeriv B u)) +
        domainInhomogeneousNorm B Ω Ω₀ θ (δ - (1 + θ)) (YBDeriv B (ZBiDeriv B i u)) +
        ∑ m : Fin d, |(B.B₂₂ (coordBasis i)).ofLp m| *
          domainInhomogeneousNorm B Ω Ω₀ θ (δ - (1 + θ)) (ZBiDeriv B m u) := by
      have h0 : term_i i = (ZBiDeriv B i (YBDeriv B u) + (-1 : ℝ) • YBDeriv B (ZBiDeriv B i u)) +
          ∑ m : Fin d, (-(B.B₂₂ (coordBasis i)).ofLp m) • ZBiDeriv B m u := rfl
      rw [h0]; exact h123.trans (add_le_add h12 hsum_lin)
    exact hfull.trans (by linarith)
  have htot := ((hlin j).2.2 Ω₀ hΩ₀).trans (Finset.sum_le_sum fun i _ ↦
    mul_le_mul_of_nonneg_left (hterm_le i) (abs_nonneg _))
  have hsingle : ∑ i : Fin d, |(B.invB₁₂ hB (coordBasis j)).ofLp i| *
        ((2 + C_m * ∑ m : Fin d, |(B.B₂₂ (coordBasis i)).ofLp m|) *
          domainInhomogeneousNorm B Ω Ω₀ θ δ u) ≤
      C_δ * domainInhomogeneousNorm B Ω Ω₀ θ δ u := by
    have hle := Finset.single_le_sum
      (f := fun j' : Fin d ↦ ∑ i : Fin d, |(B.invB₁₂ hB (coordBasis j')).ofLp i| *
        (2 + C_m * ∑ m : Fin d, |(B.B₂₂ (coordBasis i)).ofLp m|))
      (fun j' _ ↦ Finset.sum_nonneg fun _ _ ↦ mul_nonneg (abs_nonneg _) (by positivity))
      (Finset.mem_univ j)
    have hfac : ∑ i : Fin d, |(B.invB₁₂ hB (coordBasis j)).ofLp i| *
          ((2 + C_m * ∑ m : Fin d, |(B.B₂₂ (coordBasis i)).ofLp m|) *
            domainInhomogeneousNorm B Ω Ω₀ θ δ u) =
        (∑ i : Fin d, |(B.invB₁₂ hB (coordBasis j)).ofLp i| *
          (2 + C_m * ∑ m : Fin d, |(B.B₂₂ (coordBasis i)).ofLp m|)) *
            domainInhomogeneousNorm B Ω Ω₀ θ δ u := by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hfac]
    exact mul_le_mul_of_nonneg_right (hle.trans (le_add_of_nonneg_left zero_le_one))
      (domainInhomogeneousNorm_nonneg _ _ _ _ _ _)
  exact htot.trans hsingle

private lemma domain_XBi_step_homogeneous {B : BlockDrift d} (hB : B.NonDegenerate)
    (h22 : B.B₂₂ = 0) {Ω : Set (KolmogorovGroup B.toCLM)} (hΩ : IsOpen Ω) {θ δ : ℝ}
    (hθ : 0 < θ) (hδ : 1 + θ < δ) {u : KolmogorovGroup B.toCLM → ℝ}
    (hu : InDomainLocalIntrinsicHolder B Ω θ δ u) :
    (∀ (j : Fin d), ∀ z ∈ Ω, XBiDifferentiableAt B j u z) ∧
    (∀ j : Fin d, InDomainLocalIntrinsicHolder B Ω θ (δ - (1 + θ)) (XBiDeriv B j u)) ∧
    ∀ j : Fin d, ∀ Ω₀, IsBoundedDomainSubset B Ω Ω₀ →
      domainIntrinsicHolderSeminorm B Ω Ω₀ θ (δ - (1 + θ)) (XBiDeriv B j u) ≤
        (1 + 2 * ∑ j' : Fin d, ∑ i : Fin d, |(B.invB₁₂ hB (coordBasis j')).ofLp i|) *
          domainIntrinsicHolderSeminorm B Ω Ω₀ θ δ u := by
  have hrem_pos : 0 < δ - (1 + θ) := sub_pos.mpr hδ
  have hcomm := domain_XBi_commutator hB hΩ hθ hδ hu
  have hY_step := domainStepYB_of_theta_lt hθ (by linarith : θ < δ) hu
  have hZ_step := domainStepZBi_of_one_lt hθ (by linarith : 1 < δ) hu
  have hZY := domainStepZBi_of_one_lt hθ (by linarith : 1 < δ - θ) hY_step.2.1
  have hYZ := fun i ↦ domainStepYB_of_theta_lt hθ (by linarith : θ < δ - 1) (hZ_step.2.1 i)
  let term_i : Fin d → KolmogorovGroup B.toCLM → ℝ := fun i ↦
    ZBiDeriv B i (YBDeriv B u) + (-1 : ℝ) • YBDeriv B (ZBiDeriv B i u)
  have hZY_reg : ∀ i, InDomainLocalIntrinsicHolder B Ω θ (δ - (1 + θ))
      (ZBiDeriv B i (YBDeriv B u)) := fun i ↦ by
    simpa only [show δ - θ - 1 = δ - (1 + θ) by ring] using hZY.2.1 i
  have hYZ_reg : ∀ i, InDomainLocalIntrinsicHolder B Ω θ (δ - (1 + θ))
      (YBDeriv B (ZBiDeriv B i u)) := fun i ↦ by
    simpa only [show δ - 1 - θ = δ - (1 + θ) by ring] using (hYZ i).2.1
  have hterm_reg : ∀ i : Fin d, InDomainLocalIntrinsicHolder B Ω θ (δ - (1 + θ)) (term_i i) :=
    fun i ↦ by
      simpa [term_i] using
        (inDomainLocalIntrinsicHolder_lincomb hΩ 1 (-1) (hZY_reg i) (hYZ_reg i)).1
  have hX_congr : ∀ j : Fin d, Set.EqOn (XBiDeriv B j u)
      (∑ i : Fin d, (B.invB₁₂ hB (coordBasis j)).ofLp i • term_i i) Ω := fun j z hz ↦ by
    rw [(hcomm j z hz).2]
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul, term_i, h22,
      zero_apply, PiLp.zero_apply, zero_mul, Finset.sum_const_zero, sub_zero]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  have hlin := fun j ↦ inDomainLocalIntrinsicHolder_lincomb_finset hB hΩ hθ hrem_pos Finset.univ
    (fun i ↦ (B.invB₁₂ hB (coordBasis j)).ofLp i) term_i (fun i _ ↦ hterm_reg i)
  refine ⟨fun j z hz ↦ (hcomm j z hz).1,
    fun j ↦ (inDomainLocalIntrinsicHolder_congrOn hΩ (hX_congr j)).mpr (hlin j).1,
    fun j Ω₀ hΩ₀ ↦ ?_⟩
  rw [domainIntrinsicHolderSeminorm_congrOn hΩ hΩ₀.subset hθ hrem_pos (hX_congr j)]
  have hterm_le : ∀ i : Fin d,
      domainIntrinsicHolderSeminorm B Ω Ω₀ θ (δ - (1 + θ)) (term_i i) ≤
        2 * domainIntrinsicHolderSeminorm B Ω Ω₀ θ δ u := fun i ↦ by
    have h12 := (inDomainLocalIntrinsicHolder_lincomb hΩ 1 (-1) (hZY_reg i)
      (hYZ_reg i)).2.1 Ω₀ hΩ₀
    simp only [one_smul, abs_one, one_mul, abs_neg] at h12
    have hzy_le : domainIntrinsicHolderSeminorm B Ω Ω₀ θ (δ - (1 + θ))
        (ZBiDeriv B i (YBDeriv B u)) ≤ domainIntrinsicHolderSeminorm B Ω Ω₀ θ δ u := by
      have h1 := (Finset.single_le_sum (fun m _ ↦ domainIntrinsicHolderSeminorm_nonneg B Ω Ω₀ θ
        (δ - θ - 1) (ZBiDeriv B m (YBDeriv B u))) (Finset.mem_univ i)).trans (hZY.2.2.1 Ω₀)
      rw [show δ - θ - 1 = δ - (1 + θ) by ring] at h1
      exact h1.trans (hY_step.2.2.1 Ω₀)
    have hyz_le : domainIntrinsicHolderSeminorm B Ω Ω₀ θ (δ - (1 + θ))
        (YBDeriv B (ZBiDeriv B i u)) ≤ domainIntrinsicHolderSeminorm B Ω Ω₀ θ δ u := by
      have h1 : domainIntrinsicHolderSeminorm B Ω Ω₀ θ (δ - (1 + θ))
          (YBDeriv B (ZBiDeriv B i u)) ≤
          domainIntrinsicHolderSeminorm B Ω Ω₀ θ (δ - 1) (ZBiDeriv B i u) := by
        simpa only [show δ - 1 - θ = δ - (1 + θ) by ring] using (hYZ i).2.2.1 Ω₀
      have h2 := (Finset.single_le_sum (fun m _ ↦ domainIntrinsicHolderSeminorm_nonneg B Ω Ω₀ θ
        (δ - 1) (ZBiDeriv B m u)) (Finset.mem_univ i)).trans (hZ_step.2.2.1 Ω₀)
      exact h1.trans h2
    exact h12.trans (by linarith)
  have hsum_le : ∑ i : Fin d, |(B.invB₁₂ hB (coordBasis j)).ofLp i| *
        domainIntrinsicHolderSeminorm B Ω Ω₀ θ (δ - (1 + θ)) (term_i i) ≤
      (2 * ∑ i : Fin d, |(B.invB₁₂ hB (coordBasis j)).ofLp i|) *
        domainIntrinsicHolderSeminorm B Ω Ω₀ θ δ u := by
    calc ∑ i : Fin d, |(B.invB₁₂ hB (coordBasis j)).ofLp i| *
          domainIntrinsicHolderSeminorm B Ω Ω₀ θ (δ - (1 + θ)) (term_i i)
      _ ≤ ∑ i : Fin d, |(B.invB₁₂ hB (coordBasis j)).ofLp i| *
            (2 * domainIntrinsicHolderSeminorm B Ω Ω₀ θ δ u) :=
          Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hterm_le i) (abs_nonneg _)
      _ = (2 * ∑ i : Fin d, |(B.invB₁₂ hB (coordBasis j)).ofLp i|) *
            domainIntrinsicHolderSeminorm B Ω Ω₀ θ δ u := by
          rw [← Finset.sum_mul]; ring
  have hsingle : 2 * ∑ i : Fin d, |(B.invB₁₂ hB (coordBasis j)).ofLp i| ≤
      1 + 2 * ∑ j' : Fin d, ∑ i : Fin d, |(B.invB₁₂ hB (coordBasis j')).ofLp i| := by
    have hle := Finset.single_le_sum
      (f := fun j' : Fin d ↦ ∑ i : Fin d, |(B.invB₁₂ hB (coordBasis j')).ofLp i|)
      (fun j' _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ j)
    linarith
  exact ((hlin j).2.1 Ω₀ hΩ₀).trans (hsum_le.trans (mul_le_mul_of_nonneg_right hsingle
    (domainIntrinsicHolderSeminorm_nonneg _ _ _ _ _ _)))

private lemma domain_XBi_step_galilean
    {Ω : Set (KolmogorovGroup (galileanBlockDrift d).toCLM)} (hΩ : IsOpen Ω) {θ δ : ℝ}
    (hθ : 0 < θ) (hδ : 1 + θ < δ) {u : KolmogorovGroup (galileanBlockDrift d).toCLM → ℝ}
    (hu : InDomainLocalIntrinsicHolder (galileanBlockDrift d) Ω θ δ u) :
    (∀ (j : Fin d), ∀ z ∈ Ω, XBiDifferentiableAt (galileanBlockDrift d) j u z) ∧
    (∀ j : Fin d, InDomainLocalIntrinsicHolder (galileanBlockDrift d) Ω θ (δ - (1 + θ))
      (XBiDeriv (galileanBlockDrift d) j u)) ∧
    ∀ Ω₀, IsBoundedDomainSubset (galileanBlockDrift d) Ω Ω₀ →
      ∑ j : Fin d, domainIntrinsicHolderSeminorm (galileanBlockDrift d) Ω Ω₀ θ (δ - (1 + θ))
        (XBiDeriv (galileanBlockDrift d) j u) ≤
        domainIntrinsicHolderSeminorm (galileanBlockDrift d) Ω Ω₀ θ δ u := by
  let B := galileanBlockDrift d
  have hB : B.NonDegenerate := galileanBlockDrift_nonDegenerate d
  have hrem_pos : 0 < δ - (1 + θ) := sub_pos.mpr hδ
  have hcomm := domain_XBi_commutator hB hΩ hθ hδ hu
  have hY_step := domainStepYB_of_theta_lt hθ (by linarith : θ < δ) hu
  have hZ_step := domainStepZBi_of_one_lt hθ (by linarith : 1 < δ) hu
  have hZY := domainStepZBi_of_one_lt hθ (by linarith : 1 < δ - θ) hY_step.2.1
  have hYZ := fun j ↦ domainStepYB_of_theta_lt hθ (by linarith : θ < δ - 1) (hZ_step.2.1 j)
  have hinv_apply : ∀ (j i : Fin d), (B.invB₁₂ hB (coordBasis j)).ofLp i =
      if i = j then 1 else 0 := fun j i ↦ by
    dsimp only [B]; rw [galileanBlockDrift_invB₁₂, ContinuousLinearMap.id_apply, coordBasis_apply]
  have hX_congr : ∀ j : Fin d, Set.EqOn (XBiDeriv B j u)
      (ZBiDeriv B j (YBDeriv B u) + (-1 : ℝ) • YBDeriv B (ZBiDeriv B j u)) Ω := fun j z hz ↦ by
    rw [(hcomm j z hz).2]
    simp_rw [hinv_apply j, show ∀ i, B.B₂₂ (coordBasis i) = 0 from fun _ ↦ by simp [B],
      PiLp.zero_apply, zero_mul, Finset.sum_const_zero, sub_zero, ite_mul, one_mul, zero_mul]
    rw [Finset.sum_ite_eq' Finset.univ j _]
    simp [Finset.mem_univ, sub_eq_add_neg]
  have hZY_reg : ∀ j, InDomainLocalIntrinsicHolder B Ω θ (δ - (1 + θ))
      (ZBiDeriv B j (YBDeriv B u)) := fun j ↦ by
    simpa only [show δ - θ - 1 = δ - (1 + θ) by ring] using hZY.2.1 j
  have hYZ_reg : ∀ j, InDomainLocalIntrinsicHolder B Ω θ (δ - (1 + θ))
      (YBDeriv B (ZBiDeriv B j u)) := fun j ↦ by
    simpa only [show δ - 1 - θ = δ - (1 + θ) by ring] using (hYZ j).2.1
  refine ⟨fun j z hz ↦ (hcomm j z hz).1, fun j ↦ by
      have hlin_j := (inDomainLocalIntrinsicHolder_lincomb hΩ 1 (-1) (hZY_reg j) (hYZ_reg j)).1
      simp only [one_smul] at hlin_j
      exact (inDomainLocalIntrinsicHolder_congrOn hΩ (hX_congr j)).mpr hlin_j,
    fun Ω₀ hΩ₀ ↦ ?_⟩
  have hj_le : ∀ j : Fin d, domainIntrinsicHolderSeminorm B Ω Ω₀ θ (δ - (1 + θ))
        (XBiDeriv B j u) ≤
      domainIntrinsicHolderSeminorm B Ω Ω₀ θ (δ - (1 + θ)) (ZBiDeriv B j (YBDeriv B u)) +
        domainIntrinsicHolderSeminorm B Ω Ω₀ θ (δ - (1 + θ)) (YBDeriv B (ZBiDeriv B j u)) :=
    fun j ↦ by
      rw [domainIntrinsicHolderSeminorm_congrOn hΩ hΩ₀.subset hθ hrem_pos (hX_congr j)]
      have h12 := (inDomainLocalIntrinsicHolder_lincomb hΩ 1 (-1) (hZY_reg j)
        (hYZ_reg j)).2.1 Ω₀ hΩ₀
      simpa only [one_smul, abs_one, one_mul, abs_neg] using h12
  have hsum_zy : ∑ j : Fin d, domainIntrinsicHolderSeminorm B Ω Ω₀ θ (δ - (1 + θ))
        (ZBiDeriv B j (YBDeriv B u)) ≤
      domainIntrinsicHolderSeminorm B Ω Ω₀ θ (δ - θ) (YBDeriv B u) := by
    simpa only [show δ - θ - 1 = δ - (1 + θ) by ring] using hZY.2.2.1 Ω₀
  have hsum_yz : ∑ j : Fin d, domainIntrinsicHolderSeminorm B Ω Ω₀ θ (δ - (1 + θ))
        (YBDeriv B (ZBiDeriv B j u)) ≤
      ∑ j : Fin d, domainIntrinsicHolderSeminorm B Ω Ω₀ θ (δ - 1) (ZBiDeriv B j u) :=
    Finset.sum_le_sum fun j _ ↦ by
      simpa only [show δ - 1 - θ = δ - (1 + θ) by ring] using (hYZ j).2.2.1 Ω₀
  have hmax : max 1 θ < δ := max_lt (by linarith) (by linarith)
  calc ∑ j : Fin d, domainIntrinsicHolderSeminorm B Ω Ω₀ θ (δ - (1 + θ)) (XBiDeriv B j u)
    _ ≤ ∑ j : Fin d, (domainIntrinsicHolderSeminorm B Ω Ω₀ θ (δ - (1 + θ))
          (ZBiDeriv B j (YBDeriv B u)) +
          domainIntrinsicHolderSeminorm B Ω Ω₀ θ (δ - (1 + θ)) (YBDeriv B (ZBiDeriv B j u))) :=
      Finset.sum_le_sum fun j _ ↦ hj_le j
    _ = (∑ j : Fin d, domainIntrinsicHolderSeminorm B Ω Ω₀ θ (δ - (1 + θ))
          (ZBiDeriv B j (YBDeriv B u))) +
        ∑ j : Fin d, domainIntrinsicHolderSeminorm B Ω Ω₀ θ (δ - (1 + θ))
          (YBDeriv B (ZBiDeriv B j u)) := Finset.sum_add_distrib
    _ ≤ domainIntrinsicHolderSeminorm B Ω Ω₀ θ (δ - θ) (YBDeriv B u) +
        ∑ j : Fin d, domainIntrinsicHolderSeminorm B Ω Ω₀ θ (δ - 1) (ZBiDeriv B j u) :=
      add_le_add hsum_zy hsum_yz
    _ = domainIntrinsicHolderSeminorm B Ω Ω₀ θ δ u :=
      (domainIntrinsicHolderSeminorm_eq_gt_max B Ω Ω₀ hθ hmax u).symm

private lemma domain_foldr_XBi_general {B : BlockDrift d} (hB : B.NonDegenerate)
    {Ω : Set (KolmogorovGroup B.toCLM)} (hΩ : IsOpen Ω) {θ α : ℝ} (hθ : 0 < θ) (idx : Fin d → ℕ) :
    ∀ l : List (Fin d), l.Nodup → (1 + θ) * (∑ j ∈ l.toFinset, (idx j : ℝ)) < α →
      ∃ C_l ≥ (1 : ℝ), ∀ {u : KolmogorovGroup B.toCLM → ℝ},
        InDomainLocalIntrinsicHolder B Ω θ α u →
        LocalFoldDiffExists (XBiDifferentiableAt B) (XBiDeriv B) Ω idx l u ∧
        InDomainLocalIntrinsicHolder B Ω θ (α - (1 + θ) * (∑ j ∈ l.toFinset, (idx j : ℝ)))
          (l.foldr (fun j f ↦ (XBiDeriv B j)^[idx j] f) u) ∧
        ∀ Ω₀, IsBoundedDomainSubset B Ω Ω₀ →
          domainInhomogeneousNorm B Ω Ω₀ θ (α - (1 + θ) * (∑ j ∈ l.toFinset, (idx j : ℝ)))
              (l.foldr (fun j f ↦ (XBiDeriv B j)^[idx j] f) u) ≤
            C_l * domainInhomogeneousNorm B Ω Ω₀ θ α u := by
  intro l; induction l with
  | nil =>
    intro _ _
    simp only [localFoldDiffExists_nil, List.toFinset_nil, Finset.sum_empty, mul_zero, sub_zero,
      List.foldr_nil]
    exact ⟨1, le_rfl, fun hu ↦ ⟨trivial, hu, fun _ _ ↦ by rw [one_mul]⟩⟩
  | cons i l ih =>
    intro hnd hlt; rw [List.nodup_cons] at hnd
    have hsum_eq : ∑ j ∈ (i :: l).toFinset, (idx j : ℝ) =
        (idx i : ℝ) + ∑ j ∈ l.toFinset, (idx j : ℝ) := by
      rw [List.toFinset_cons, Finset.sum_insert (List.mem_toFinset.not.mpr hnd.1)]
    have hlt' : (1 + θ) * (∑ j ∈ l.toFinset, (idx j : ℝ)) < α := by
      have : 0 ≤ (1 + θ) * (idx i : ℝ) := by positivity
      rw [hsum_eq, mul_add] at hlt; linarith
    obtain ⟨C_l, hCl1, hrec_l⟩ := ih hnd.2 hlt'
    let δ₀ := α - (1 + θ) * (∑ j ∈ l.toFinset, (idx j : ℝ))
    have hstep_i : ∀ r : ℕ, r ≤ idx i → ∃ C_r ≥ (1 : ℝ), ∀ {u : KolmogorovGroup B.toCLM → ℝ},
        InDomainLocalIntrinsicHolder B Ω θ α u →
        (∀ m < r, ∀ z ∈ Ω, XBiDifferentiableAt B i
          ((XBiDeriv B i)^[m] (l.foldr (fun j f ↦ (XBiDeriv B j)^[idx j] f) u)) z) ∧
        InDomainLocalIntrinsicHolder B Ω θ (δ₀ - (1 + θ) * (r : ℝ))
          ((XBiDeriv B i)^[r] (l.foldr (fun j f ↦ (XBiDeriv B j)^[idx j] f) u)) ∧
        ∀ Ω₀, IsBoundedDomainSubset B Ω Ω₀ →
          domainInhomogeneousNorm B Ω Ω₀ θ (δ₀ - (1 + θ) * (r : ℝ))
              ((XBiDeriv B i)^[r] (l.foldr (fun j f ↦ (XBiDeriv B j)^[idx j] f) u)) ≤
            C_r * C_l * domainInhomogeneousNorm B Ω Ω₀ θ α u := by
      intro r; induction r with
      | zero =>
        intro _; refine ⟨1, le_rfl, fun hu ↦ ?_⟩
        obtain ⟨_, hreg, hnorm⟩ := hrec_l hu
        refine ⟨fun _ hm ↦ absurd hm (Nat.not_lt_zero _), by simpa [δ₀] using hreg,
          fun Ω₀ hΩ₀ ↦ by simpa [δ₀, one_mul] using hnorm Ω₀ hΩ₀⟩
      | succ r ihr =>
        intro hr
        obtain ⟨C_r, hCr1, hrec_r⟩ := ihr (Nat.le_of_succ_le hr)
        have hgt : 1 + θ < δ₀ - (1 + θ) * (r : ℝ) := by
          have hr1 : ((r : ℝ) + 1) ≤ (idx i : ℝ) := by exact_mod_cast hr
          rw [hsum_eq, mul_add] at hlt; dsimp [δ₀]; nlinarith
        obtain ⟨C_s, hCs1, hstep_s⟩ := domain_XBi_step_general hB hΩ hθ hgt
        refine ⟨C_s * C_r, one_le_mul_of_one_le_of_one_le hCs1 hCr1, fun {u} hu ↦ ?_⟩
        obtain ⟨hm, hreg_r, hnorm_r⟩ := hrec_r hu
        obtain ⟨hd_s, hreg_s, hnorm_s⟩ := hstep_s hreg_r
        have heq_sub : δ₀ - (1 + θ) * (r : ℝ) - (1 + θ) = δ₀ - (1 + θ) * ((r + 1 : ℕ) : ℝ) := by
          push_cast; ring
        rw [Function.iterate_succ_apply', ← heq_sub]
        refine ⟨fun m hmlt ↦ (Nat.lt_succ_iff_lt_or_eq.mp hmlt).elim (hm m) (fun h ↦ h ▸ hd_s i),
          hreg_s i, fun Ω₀ hΩ₀ ↦ ?_⟩
        have h1 := hnorm_s i Ω₀ hΩ₀
        have h2 := hnorm_r Ω₀ hΩ₀
        calc domainInhomogeneousNorm B Ω Ω₀ θ (δ₀ - (1 + θ) * (r : ℝ) - (1 + θ)) _
          _ ≤ C_s * (C_r * C_l * domainInhomogeneousNorm B Ω Ω₀ θ α u) :=
            h1.trans (mul_le_mul_of_nonneg_left h2 (zero_le_one.trans hCs1))
          _ = C_s * C_r * C_l * domainInhomogeneousNorm B Ω Ω₀ θ α u := by ring
    obtain ⟨C_i, hCi1, hfn_i⟩ := hstep_i (idx i) le_rfl
    have heq_tot :
        δ₀ - (1 + θ) * (idx i : ℝ) = α - (1 + θ) * (∑ j ∈ (i :: l).toFinset, (idx j : ℝ)) := by
      rw [hsum_eq]; dsimp [δ₀]; ring
    refine ⟨C_i * C_l, one_le_mul_of_one_le_of_one_le hCi1 hCl1, fun hu ↦ ?_⟩
    obtain ⟨hfd, _, _⟩ := hrec_l hu
    obtain ⟨hdiff_i, hreg_f, hnorm_f⟩ := hfn_i hu
    rw [List.foldr_cons, ← heq_tot, localFoldDiffExists_cons]
    exact ⟨⟨hfd, hdiff_i⟩, hreg_f, hnorm_f⟩

private lemma domain_foldr_XBi_homogeneous {B : BlockDrift d} (hB : B.NonDegenerate)
    (h22 : B.B₂₂ = 0) {Ω : Set (KolmogorovGroup B.toCLM)} (hΩ : IsOpen Ω) {θ α C_step : ℝ}
    (hθ : 0 < θ) (hC1 : 1 ≤ C_step)
    (hstep_def : C_step = 1 + 2 * ∑ j' : Fin d, ∑ i : Fin d,
      |(B.invB₁₂ hB (coordBasis j')).ofLp i|)
    {u : KolmogorovGroup B.toCLM → ℝ} (hu : InDomainLocalIntrinsicHolder B Ω θ α u)
    (idx : Fin d → ℕ) :
    ∀ l : List (Fin d), l.Nodup → (1 + θ) * (∑ j ∈ l.toFinset, (idx j : ℝ)) < α →
      LocalFoldDiffExists (XBiDifferentiableAt B) (XBiDeriv B) Ω idx l u ∧
        InDomainLocalIntrinsicHolder B Ω θ (α - (1 + θ) * (∑ j ∈ l.toFinset, (idx j : ℝ)))
          (l.foldr (fun j f ↦ (XBiDeriv B j)^[idx j] f) u) ∧
        ∀ Ω₀, IsBoundedDomainSubset B Ω Ω₀ →
          domainIntrinsicHolderSeminorm B Ω Ω₀ θ
              (α - (1 + θ) * (∑ j ∈ l.toFinset, (idx j : ℝ)))
              (l.foldr (fun j f ↦ (XBiDeriv B j)^[idx j] f) u) ≤
            C_step ^ (∑ j ∈ l.toFinset, idx j) * domainIntrinsicHolderSeminorm B Ω Ω₀ θ α u := by
  intro l; induction l with
  | nil =>
    intro _ _
    simp only [localFoldDiffExists_nil, List.toFinset_nil, Finset.sum_empty, mul_zero, sub_zero,
      pow_zero, one_mul, List.foldr_nil]
    exact ⟨trivial, hu, fun _ _ ↦ le_rfl⟩
  | cons i l ih =>
    intro hnd hlt; rw [List.nodup_cons] at hnd
    have hsum_eq : ∑ j ∈ (i :: l).toFinset, (idx j : ℝ) =
        (idx i : ℝ) + ∑ j ∈ l.toFinset, (idx j : ℝ) := by
      rw [List.toFinset_cons, Finset.sum_insert (List.mem_toFinset.not.mpr hnd.1)]
    have hsum_nat : ∑ j ∈ (i :: l).toFinset, idx j = idx i + ∑ j ∈ l.toFinset, idx j := by
      rw [List.toFinset_cons, Finset.sum_insert (List.mem_toFinset.not.mpr hnd.1)]
    have hlt' : (1 + θ) * (∑ j ∈ l.toFinset, (idx j : ℝ)) < α := by
      have : 0 ≤ (1 + θ) * (idx i : ℝ) := by positivity
      rw [hsum_eq, mul_add] at hlt; linarith
    obtain ⟨hfd, hreg0, hsem0⟩ := ih hnd.2 hlt'
    let f₀ := l.foldr (fun j f ↦ (XBiDeriv B j)^[idx j] f) u
    let δ₀ := α - (1 + θ) * (∑ j ∈ l.toFinset, (idx j : ℝ))
    have hC0 : 0 ≤ C_step := zero_le_one.trans hC1
    have hstep_i : ∀ r : ℕ, r ≤ idx i → (∀ m < r, ∀ z ∈ Ω, XBiDifferentiableAt B i
          ((XBiDeriv B i)^[m] f₀) z) ∧
        InDomainLocalIntrinsicHolder B Ω θ (δ₀ - (1 + θ) * (r : ℝ)) ((XBiDeriv B i)^[r] f₀) ∧
        ∀ Ω₀, IsBoundedDomainSubset B Ω Ω₀ →
          domainIntrinsicHolderSeminorm B Ω Ω₀ θ (δ₀ - (1 + θ) * (r : ℝ))
              ((XBiDeriv B i)^[r] f₀) ≤
            C_step ^ (r + ∑ j ∈ l.toFinset, idx j) *
              domainIntrinsicHolderSeminorm B Ω Ω₀ θ α u := by
      intro r; induction r with
      | zero =>
        intro _; exact ⟨fun _ hm ↦ absurd hm (Nat.not_lt_zero _),
          by simpa [δ₀, f₀] using hreg0, fun Ω₀ hΩ₀ ↦ by simpa [δ₀, f₀] using hsem0 Ω₀ hΩ₀⟩
      | succ r ihr =>
        intro hr; obtain ⟨hm, hreg_r, hsem_r⟩ := ihr (Nat.le_of_succ_le hr)
        have hgt : 1 + θ < δ₀ - (1 + θ) * (r : ℝ) := by
          have hr1 : ((r : ℝ) + 1) ≤ (idx i : ℝ) := by exact_mod_cast hr
          rw [hsum_eq, mul_add] at hlt; dsimp [δ₀]; nlinarith
        obtain ⟨hd_n, hreg_n, hstep_n⟩ := domain_XBi_step_homogeneous hB h22 hΩ hθ hgt hreg_r
        have heq_sub : δ₀ - (1 + θ) * (r : ℝ) - (1 + θ) = δ₀ - (1 + θ) * ((r + 1 : ℕ) : ℝ) := by
          push_cast; ring
        rw [Function.iterate_succ_apply', ← heq_sub]
        refine ⟨fun m hmlt ↦ (Nat.lt_succ_iff_lt_or_eq.mp hmlt).elim (hm m) (fun h ↦ h ▸ hd_n i),
          hreg_n i, fun Ω₀ hΩ₀ ↦ ?_⟩
        have hsingle : domainIntrinsicHolderSeminorm B Ω Ω₀ θ
              (δ₀ - (1 + θ) * (r : ℝ) - (1 + θ)) (XBiDeriv B i ((XBiDeriv B i)^[r] f₀)) ≤
            C_step * domainIntrinsicHolderSeminorm B Ω Ω₀ θ (δ₀ - (1 + θ) * (r : ℝ))
              ((XBiDeriv B i)^[r] f₀) := by
          rw [hstep_def]; exact hstep_n i Ω₀ hΩ₀
        have hrpow : C_step ^ (r + 1 + ∑ j ∈ l.toFinset, idx j) =
            C_step * C_step ^ (r + ∑ j ∈ l.toFinset, idx j) := by
          rw [show r + 1 + ∑ j ∈ l.toFinset, idx j = (r + ∑ j ∈ l.toFinset, idx j) + 1 by ring,
            pow_succ']
        rw [hrpow, mul_assoc]
        exact hsingle.trans (mul_le_mul_of_nonneg_left (hsem_r Ω₀ hΩ₀) hC0)
    obtain ⟨hdiff_i, hreg_f, hsem_f⟩ := hstep_i (idx i) le_rfl
    have heq_tot :
        δ₀ - (1 + θ) * (idx i : ℝ) = α - (1 + θ) * (∑ j ∈ (i :: l).toFinset, (idx j : ℝ)) := by
      rw [hsum_eq]; dsimp [δ₀]; ring
    rw [List.foldr_cons, ← heq_tot, hsum_nat, localFoldDiffExists_cons]
    exact ⟨⟨hfd, hdiff_i⟩, hreg_f, hsem_f⟩

/-! ### 2. Bounded-Domain Local-to-Compact Seminorm Bridge and Theorem 16 (`th:main_loc`) -/

private lemma local_le_domain_seminorm_and_norm {B : BlockDrift d} (hB : B.NonDegenerate)
    {Ω Ω₁ Ω₀ : Set (KolmogorovGroup B.toCLM)} (hΩ : IsOpen Ω) (hΩ₁Ω : Ω₁ ⊆ Ω)
    (hΩ₀ : IsBoundedDomainSubset B Ω₁ Ω₀) {θ α : ℝ} (hθ : 0 < θ) (hα : 0 < α)
    {u : KolmogorovGroup B.toCLM → ℝ} (hu : InDomainLocalIntrinsicHolder B Ω θ α u) :
    localIntrinsicHolderSeminorm B Ω₁ (closure Ω₀) θ α u ≤
      domainIntrinsicHolderSeminorm B Ω Ω₀ θ α u ∧
    localInhomogeneousNorm B Ω₁ (closure Ω₀) θ α u ≤
      domainInhomogeneousNorm B Ω Ω₀ θ α u := by
  obtain ⟨hΩ₀_open, hΩ₀_conn, hΩ₀_comp, hΩ₀_sub⟩ := (isBoundedDomainSubset_def B Ω₁ Ω₀).mp hΩ₀
  have hΩ₀_subΩ : closure Ω₀ ⊆ Ω := hΩ₀_sub.trans hΩ₁Ω
  have hΩ₀_dom : IsBoundedDomainSubset B Ω Ω₀ :=
    (isBoundedDomainSubset_def B Ω Ω₀).mpr ⟨hΩ₀_open, hΩ₀_conn, hΩ₀_comp, hΩ₀_subΩ⟩
  have hflow_le : ∀ (flow : ℝ → KolmogorovGroup B.toCLM → KolmogorovGroup B.toCLM) (e : ℝ),
      Continuous (fun p : ℝ × KolmogorovGroup B.toCLM ↦ flow p.1 p.2) →
      (∀ z ∈ closure Ω₀, ∀ τ : ℝ, |τ| < domainExitRadius B Ω₁ (closure Ω₀) → flow τ z ∈ Ω) →
      ∀ (f : KolmogorovGroup B.toCLM → ℝ), ContinuousOn f Ω →
      BddAbove {r : ℝ | ∃ z ∈ Ω₀, ∃ τ : ℝ, 0 < |τ| ∧
          |τ| < domainExitRadius B Ω (closure Ω₀) ∧
          r = |f (flow τ z) - f z| / |τ| ^ e} →
      sSup {r : ℝ | ∃ z ∈ closure Ω₀, ∃ τ : ℝ, 0 < |τ| ∧
          |τ| < domainExitRadius B Ω₁ (closure Ω₀) ∧
          r = |f (flow τ z) - f z| / |τ| ^ e} ≤
        sSup {r : ℝ | ∃ z ∈ Ω₀, ∃ τ : ℝ, 0 < |τ| ∧
          |τ| < domainExitRadius B Ω (closure Ω₀) ∧
          r = |f (flow τ z) - f z| / |τ| ^ e} := by
    intro flow e hflow_cont hflow_mem f hf_cont hbdd
    let M : ℝ := sSup {r : ℝ | ∃ z ∈ Ω₀, ∃ τ : ℝ, 0 < |τ| ∧
      |τ| < domainExitRadius B Ω (closure Ω₀) ∧ r = |f (flow τ z) - f z| / |τ| ^ e}
    have hM_nn : 0 ≤ M := Real.sSup_nonneg (by rintro _ ⟨_, _, _, _, _, rfl⟩; positivity)
    refine Real.sSup_le ?_ hM_nn
    rintro _ ⟨z, hz_cl, τ, hτ0, hτlt, rfl⟩
    have hτ_dom : |τ| < domainExitRadius B Ω (closure Ω₀) :=
      hτlt.trans_le (domainExitRadius_mono_domain hΩ₁Ω hΩ₀.nonempty_closure)
    have h_on : ∀ w ∈ Ω₀, |f (flow τ w) - f w| / |τ| ^ e ≤ M := fun w hw ↦
      le_csSup hbdd ⟨w, hw, τ, hτ0, hτ_dom, rfl⟩
    have h_cont_z : ContinuousAt (fun w ↦ |f (flow τ w) - f w| / |τ| ^ e) z := by
      have hzΩ : z ∈ Ω := hΩ₀_subΩ hz_cl
      have hfzΩ : flow τ z ∈ Ω := hflow_mem z hz_cl τ hτlt
      have hf1 : ContinuousAt (fun w ↦ f (flow τ w)) z :=
        (hf_cont.continuousAt (hΩ.mem_nhds hfzΩ)).comp
          (hflow_cont.comp (continuous_const.prodMk continuous_id)).continuousAt
      have hf2 : ContinuousAt f z := hf_cont.continuousAt (hΩ.mem_nhds hzΩ)
      exact ((hf1.sub hf2).abs).div_const _
    have h_nhds : Filter.Tendsto (fun w ↦ |f (flow τ w) - f w| / |τ| ^ e)
        (nhdsWithin z Ω₀) (nhds (|f (flow τ z) - f z| / |τ| ^ e)) :=
      h_cont_z.continuousWithinAt
    have : (nhdsWithin z Ω₀).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hz_cl
    exact le_of_tendsto h_nhds (eventually_nhdsWithin_of_forall h_on)
  refine dom_split_induction B θ hθ
    (fun a f ↦ InDomainLocalIntrinsicHolder B Ω θ a f →
      localIntrinsicHolderSeminorm B Ω₁ (closure Ω₀) θ a f ≤
        domainIntrinsicHolderSeminorm B Ω Ω₀ θ a f ∧
      localInhomogeneousNorm B Ω₁ (closure Ω₀) θ a f ≤
        domainInhomogeneousNorm B Ω Ω₀ θ a f)
    (fun a f ha ihY ihZ hf ↦ ?_) α u hα hu
  have hf_ori := hf
  have hf_cont := continuousOn_of_inDomainLocalIntrinsicHolder hB hΩ hθ ha hf_ori
  rw [inDomainLocalIntrinsicHolder_iff_split B Ω hθ ha] at hf
  rw [localIntrinsicHolderSeminorm_eq_split B Ω₁ (closure Ω₀) hθ ha,
    domainIntrinsicHolderSeminorm_eq_split B Ω Ω₀ hθ ha,
    localInhomogeneousNorm_eq_split B Ω₁ (closure Ω₀) hθ ha,
    domainInhomogeneousNorm_eq_split B Ω Ω₀ hθ ha]
  have hsup_le : sSup ((fun z ↦ |f z|) '' closure Ω₀) ≤ sSup ((fun z ↦ |f z|) '' Ω₀) := by
    let M₀ : ℝ := sSup ((fun z ↦ |f z|) '' Ω₀)
    have hM₀_nn : 0 ≤ M₀ := Real.sSup_nonneg (by rintro _ ⟨_, _, rfl⟩; positivity)
    refine Real.sSup_le ?_ hM₀_nn
    rintro _ ⟨z, hz_cl, rfl⟩
    have hbdd₀ : BddAbove ((fun w ↦ |f w|) '' Ω₀) :=
      (hΩ₀_comp.bddAbove_image (hf_cont.mono hΩ₀_subΩ).norm).mono
        (Set.image_mono subset_closure)
    have h_on : ∀ w ∈ Ω₀, |f w| ≤ M₀ := fun w hw ↦ le_csSup hbdd₀ ⟨w, hw, rfl⟩
    have h_cont_z : ContinuousAt (fun w ↦ |f w|) z :=
      (hf_cont.continuousAt (hΩ.mem_nhds (hΩ₀_subΩ hz_cl))).abs
    have : (nhdsWithin z Ω₀).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hz_cl
    exact le_of_tendsto h_cont_z.continuousWithinAt (eventually_nhdsWithin_of_forall h_on)
  have hY_le :
      (if a ≤ θ then localYHolderSeminorm B Ω₁ (closure Ω₀) θ a f
        else localIntrinsicHolderSeminorm B Ω₁ (closure Ω₀) θ (a - θ) (YBDeriv B f)) ≤
      (if a ≤ θ then domainYHolderSeminorm B Ω Ω₀ θ a f
        else domainIntrinsicHolderSeminorm B Ω Ω₀ θ (a - θ) (YBDeriv B f)) ∧
      (if a ≤ θ then localYHolderSeminorm B Ω₁ (closure Ω₀) θ a f
        else localInhomogeneousNorm B Ω₁ (closure Ω₀) θ (a - θ) (YBDeriv B f)) ≤
      (if a ≤ θ then domainYHolderSeminorm B Ω Ω₀ θ a f
        else domainInhomogeneousNorm B Ω Ω₀ θ (a - θ) (YBDeriv B f)) := by
    by_cases haθ : a ≤ θ <;> simp only [haθ, ↓reduceIte] at hf ⊢
    · have h1 := hflow_le (expYB B) (a / θ) (continuous_expYB B)
        (fun z hz_cl τ hτ ↦ hΩ₁Ω (expYB_mem_of_lt_domainExitRadius hz_cl hτ))
        f hf_cont ((inDomainLocalYHolder_def B Ω θ a f).mp hf.1 Ω₀ hΩ₀_dom)
      rw [localYHolderSeminorm_def, domainYHolderSeminorm_def]
      exact ⟨h1, h1⟩
    · exact ihY (lt_of_not_ge haθ) hf.1.2
  have hZ_le :
      (∑ i : Fin d, if a ≤ 1 then localZHolderSeminorm B Ω₁ (closure Ω₀) i a f
        else localIntrinsicHolderSeminorm B Ω₁ (closure Ω₀) θ (a - 1) (ZBiDeriv B i f)) ≤
      (∑ i : Fin d, if a ≤ 1 then domainZHolderSeminorm B Ω Ω₀ i a f
        else domainIntrinsicHolderSeminorm B Ω Ω₀ θ (a - 1) (ZBiDeriv B i f)) ∧
      (∑ i : Fin d, if a ≤ 1 then localZHolderSeminorm B Ω₁ (closure Ω₀) i a f
        else localInhomogeneousNorm B Ω₁ (closure Ω₀) θ (a - 1) (ZBiDeriv B i f)) ≤
      (∑ i : Fin d, if a ≤ 1 then domainZHolderSeminorm B Ω Ω₀ i a f
        else domainInhomogeneousNorm B Ω Ω₀ θ (a - 1) (ZBiDeriv B i f)) := by
    by_cases ha1 : a ≤ 1 <;> simp only [ha1, ↓reduceIte] at hf ⊢
    · have hi : ∀ i : Fin d, localZHolderSeminorm B Ω₁ (closure Ω₀) i a f ≤
          domainZHolderSeminorm B Ω Ω₀ i a f := fun i ↦ by
        rw [localZHolderSeminorm_def, domainZHolderSeminorm_def]
        exact hflow_le (expZB B (coordBasis i)) a (continuous_expZB B _)
          (fun z hz_cl τ hτ ↦ hΩ₁Ω (expZB_mem_of_lt_domainExitRadius hz_cl i hτ))
          f hf_cont ((inDomainLocalZHolder_def B Ω i a f).mp (hf.2 i) Ω₀ hΩ₀_dom)
      exact ⟨Finset.sum_le_sum fun i _ ↦ hi i, Finset.sum_le_sum fun i _ ↦ hi i⟩
    · exact ⟨Finset.sum_le_sum fun i _ ↦ (ihZ (lt_of_not_ge ha1) i (hf.2.2 i)).1,
        Finset.sum_le_sum fun i _ ↦ (ihZ (lt_of_not_ge ha1) i (hf.2.2 i)).2⟩
  exact ⟨add_le_add hY_le.1 hZ_le.1, add_le_add hsup_le (add_le_add hY_le.2 hZ_le.2)⟩

/-- Theorem `16` (`th:main_loc`, Part 1, repaired with `domainInhomogeneousNorm`) directly under
`InDomainLocalIntrinsicHolder`: for every $\vartheta, \alpha > 0$ and rank-$d$ non-degenerate
drift $B$, there exists $C \ge 1$ independent of $u$ and $\Omega_0$ such that for every
$u \in C^\alpha_{\mathrm{dom}}(\Omega)$ and $\vartheta k + (1 + \vartheta)|\gamma| + |\beta| <
\alpha$, $Y_B^k \partial_v^\beta \partial_x^\gamma u$ exists on $\Omega$, belongs to
$C^{\alpha - \deg}_{\mathrm{dom}}(\Omega)$, and satisfies
$\|Y_B^k \partial_v^\beta \partial_x^\gamma u\|_{\widetilde{C}^{\alpha - \deg}(\Omega_0)} \le
C \|u\|_{\widetilde{C}^\alpha(\Omega_0)}$ on every bounded connected open $\Omega_0$ with
$\overline{\Omega_0} \subseteq \Omega$. -/
theorem domainIntrinsicHolder_characterization {B : BlockDrift d} (hB : B.NonDegenerate)
    {Ω : Set (KolmogorovGroup B.toCLM)} (hΩ : IsOpen Ω) {θ α : ℝ} (hθ : 0 < θ) (_hα : 0 < α) :
    ∃ C ≥ (1 : ℝ), ∀ {u : KolmogorovGroup B.toCLM → ℝ},
      InDomainLocalIntrinsicHolder B Ω θ α u →
      ∀ (k : ℕ) (γ β : Fin d → ℕ), homDeg θ k γ β < α →
        localMixedDerivExists B Ω k γ β u ∧
          InDomainLocalIntrinsicHolder B Ω θ (α - homDeg θ k γ β) (mixedDerivB B k γ β u) ∧
          ∀ Ω₀, IsBoundedDomainSubset B Ω Ω₀ →
            domainInhomogeneousNorm B Ω Ω₀ θ (α - homDeg θ k γ β) (mixedDerivB B k γ β u) ≤
              C * domainInhomogeneousNorm B Ω Ω₀ θ α u := by
  let SX : Finset (Fin d → ℕ) :=
    Fintype.piFinset fun _ : Fin d ↦ Finset.range (Nat.floor (α / (1 + θ)) + 1)
  have hX_all : ∀ γ : Fin d → ℕ, (1 + θ) * (multiNorm γ : ℝ) < α →
      ∃ C_γ ≥ (1 : ℝ), ∀ {u : KolmogorovGroup B.toCLM → ℝ},
        InDomainLocalIntrinsicHolder B Ω θ α u →
        localPartialXExists B Ω γ u ∧
        InDomainLocalIntrinsicHolder B Ω θ (α - (1 + θ) * (multiNorm γ : ℝ)) (partialXB B γ u) ∧
        ∀ Ω₀, IsBoundedDomainSubset B Ω Ω₀ →
          domainInhomogeneousNorm B Ω Ω₀ θ (α - (1 + θ) * (multiNorm γ : ℝ)) (partialXB B γ u) ≤
            C_γ * domainInhomogeneousNorm B Ω Ω₀ θ α u := fun γ hγ ↦ by
    obtain ⟨C_l, hCl1, hfn⟩ := domain_foldr_XBi_general hB hΩ hθ γ (List.finRange d)
      (List.nodup_finRange d) (by simpa [multiNorm_apply, List.toFinset_finRange] using hγ)
    refine ⟨C_l, hCl1, fun {u} hu ↦ ?_⟩
    obtain ⟨hfd, hreg, hnorm⟩ := hfn hu
    have hsum : (1 + θ) * ∑ j ∈ (List.finRange d).toFinset, (γ j : ℝ) =
        (1 + θ) * (multiNorm γ : ℝ) := by
      simp [multiNorm_apply, List.toFinset_finRange]
    have hpx : (List.finRange d).foldr (fun j f ↦ (XBiDeriv B j)^[γ j] f) u = partialXB B γ u :=
      funext fun z ↦ (partialXB_apply B γ u z).symm
    rw [hsum, hpx] at hreg hnorm
    rw [localPartialXExists_def]
    exact ⟨hfd, hreg, hnorm⟩
  let CX_fun : (Fin d → ℕ) → ℝ := fun γ ↦
    if hγ : (1 + θ) * (multiNorm γ : ℝ) < α then Classical.choose (hX_all γ hγ) else 0
  have hCX_spec : ∀ γ, (hγ : (1 + θ) * (multiNorm γ : ℝ) < α) → 1 ≤ CX_fun γ ∧
      ∀ {u : KolmogorovGroup B.toCLM → ℝ}, InDomainLocalIntrinsicHolder B Ω θ α u →
        localPartialXExists B Ω γ u ∧
        InDomainLocalIntrinsicHolder B Ω θ (α - (1 + θ) * (multiNorm γ : ℝ)) (partialXB B γ u) ∧
        ∀ Ω₀, IsBoundedDomainSubset B Ω Ω₀ →
          domainInhomogeneousNorm B Ω Ω₀ θ (α - (1 + θ) * (multiNorm γ : ℝ)) (partialXB B γ u) ≤
            CX_fun γ * domainInhomogeneousNorm B Ω Ω₀ θ α u := fun γ hγ ↦ by
    dsimp only [CX_fun]; split_ifs; exact Classical.choose_spec (hX_all γ hγ)
  have hCX_nn : ∀ γ, 0 ≤ CX_fun γ := fun γ ↦ by
    by_cases hγ : (1 + θ) * (multiNorm γ : ℝ) < α
    · exact zero_le_one.trans (hCX_spec γ hγ).1
    · dsimp only [CX_fun]; split_ifs; rfl
  let C : ℝ := 1 + ∑ γ ∈ SX, CX_fun γ
  have hC1 : 1 ≤ C := le_add_of_nonneg_right (Finset.sum_nonneg fun γ _ ↦ hCX_nn γ)
  refine ⟨C, hC1, fun {u} hu k γ β hdeg ↦ ?_⟩
  have hγ_lt : (1 + θ) * (multiNorm γ : ℝ) < α := by
    have : 0 ≤ θ * (k : ℝ) := by positivity
    have : 0 ≤ (multiNorm β : ℝ) := Nat.cast_nonneg _
    rw [homDeg_apply] at hdeg; linarith
  have hγ_mem : γ ∈ SX := by
    refine Fintype.mem_piFinset.mpr fun j ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le ?_)
    refine Nat.le_floor ?_
    have hj : γ j ≤ multiNorm γ := by
      rw [multiNorm_apply]
      exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
    have hlt := (lt_div_iff₀' (by linarith : 0 < 1 + θ)).mpr hγ_lt
    exact (Nat.cast_le.mpr hj).trans hlt.le
  obtain ⟨_, hX_spec⟩ := hCX_spec γ hγ_lt
  obtain ⟨hX_ex, hX_reg, hX_norm⟩ := hX_spec hu
  have hβ_lt : (multiNorm β : ℝ) < α - (1 + θ) * (multiNorm γ : ℝ) := by
    have : 0 ≤ θ * (k : ℝ) := by positivity
    rw [homDeg_apply] at hdeg; linarith
  obtain ⟨hV_ex, hV_reg, _, hV_norm⟩ :=
    domainPartialVExists_of_inDomainLocalIntrinsicHolder hθ hX_reg hβ_lt
  have hk_lt : θ * (k : ℝ) < α - (1 + θ) * (multiNorm γ : ℝ) - (multiNorm β : ℝ) := by
    rw [homDeg_apply] at hdeg; linarith
  obtain ⟨hY_ex, hY_reg, _, hY_norm⟩ :=
    domainIterYExists_of_inDomainLocalIntrinsicHolder hθ hV_reg hk_lt
  have heq_exp : α - (1 + θ) * (multiNorm γ : ℝ) - (multiNorm β : ℝ) - θ * (k : ℝ) =
      α - homDeg θ k γ β := by rw [homDeg_apply]; ring
  rw [heq_exp] at hY_reg hY_norm
  rw [show mixedDerivB B k γ β u = iterYBDeriv B k (partialVB B β (partialXB B γ u)) from
    funext fun z ↦ mixedDerivB_apply B k γ β u z]
  refine ⟨(localMixedDerivExists_iff B Ω k γ β u).mpr ⟨hX_ex, hV_ex, hY_ex⟩, hY_reg,
    fun Ω₀ hΩ₀ ↦ ?_⟩
  have hCX_le : CX_fun γ ≤ C :=
    le_add_of_nonneg_of_le zero_le_one (Finset.single_le_sum (fun γ' _ ↦ hCX_nn γ') hγ_mem)
  exact ((hY_norm Ω₀ hΩ₀).trans (hV_norm Ω₀ hΩ₀)).trans ((hX_norm Ω₀ hΩ₀).trans
    (mul_le_mul_of_nonneg_right hCX_le (domainInhomogeneousNorm_nonneg B Ω Ω₀ θ α u)))

private lemma domainTaylor_lift {B : BlockDrift d} (hB : B.NonDegenerate)
    {Ω : Set (KolmogorovGroup B.toCLM)} (hΩ : IsOpen Ω)
    {ζ₀ : KolmogorovGroup B.toCLM} (hζ₀ : ζ₀ ∈ Ω) {θ α : ℝ} (_hθ : 0 < θ) (_hα : 0 < α)
    (Nloc : Set (KolmogorovGroup B.toCLM) → Set (KolmogorovGroup B.toCLM) →
      (KolmogorovGroup B.toCLM → ℝ) → ℝ)
    (Ndom : Set (KolmogorovGroup B.toCLM) → (KolmogorovGroup B.toCLM → ℝ) → ℝ)
    (hNle : ∀ {Ω₁ Ω₀ u}, Ω₁ ⊆ Ω → IsBoundedDomainSubset B Ω₁ Ω₀ →
      InDomainLocalIntrinsicHolder B Ω θ α u → Nloc Ω₁ Ω₀ u ≤ Ndom Ω₀ u)
    (hlocal : ∀ {Ω₁ : Set (KolmogorovGroup B.toCLM)}, IsOpen Ω₁ → ζ₀ ∈ Ω₁ →
      ∃ (U Ω₀ : Set (KolmogorovGroup B.toCLM)),
        IsOpen U ∧ IsOpen Ω₀ ∧ IsConnected U ∧ IsConnected Ω₀ ∧
        ζ₀ ∈ U ∧ closure U ⊆ Ω₀ ∧ IsCompact (closure Ω₀) ∧ closure Ω₀ ⊆ Ω₁ ∧
        ∃ c > 0, ∀ {u : KolmogorovGroup B.toCLM → ℝ}, InLocalIntrinsicHolder B Ω₁ θ α u →
          ∀ z₀ ∈ U, ∀ z ∈ U,
            |u z - intrinsicTaylorPolyB B θ α u z₀ z| ≤
              c * Nloc Ω₁ Ω₀ u * quasiDistB θ B z z₀ ^ α) :
    ∃ (U Ω₀ : Set (KolmogorovGroup B.toCLM)),
      IsOpen U ∧ IsOpen Ω₀ ∧ IsConnected U ∧ IsConnected Ω₀ ∧
      ζ₀ ∈ U ∧ closure U ⊆ Ω₀ ∧ IsCompact (closure Ω₀) ∧ closure Ω₀ ⊆ Ω ∧
      ∃ c > 0, ∀ {u : KolmogorovGroup B.toCLM → ℝ}, InDomainLocalIntrinsicHolder B Ω θ α u →
        ∀ z₀ ∈ U, ∀ z ∈ U,
          |u z - intrinsicTaylorPolyB B θ α u z₀ z| ≤
            c * Ndom Ω₀ u * quasiDistB θ B z z₀ ^ α := by
  have _ := hB
  obtain ⟨Ω₁, hΩ₁, hζ₀Ω₁⟩ := exists_ball_boundedDomainSubset B hΩ hζ₀
  obtain ⟨hΩ₁_open, _, hΩ₁_comp, hΩ₁_sub⟩ := (isBoundedDomainSubset_def B Ω Ω₁).mp hΩ₁
  obtain ⟨U, Ω₀, hUo, hΩ₀o, hUc, hΩ₀c, hζ₀U, hUΩ₀, hclK, hclΩ₁, c, hc, hbd⟩ :=
    hlocal hΩ₁_open hζ₀Ω₁
  have hΩ₀_sub : IsBoundedDomainSubset B Ω₁ Ω₀ :=
    (isBoundedDomainSubset_def B Ω₁ Ω₀).mpr ⟨hΩ₀o, hΩ₀c, hclK, hclΩ₁⟩
  refine ⟨U, Ω₀, hUo, hΩ₀o, hUc, hΩ₀c, hζ₀U, hUΩ₀, hclK, hclΩ₁.trans hΩ₁.subset, c, hc,
    fun {u} hu z₀ hz₀ z hz ↦ ?_⟩
  have hu₁ := inDomainLocalIntrinsicHolder_restrict hΩ hΩ₁_comp hΩ₁_sub hu
  have hnorm_le := hNle hΩ₁.subset hΩ₀_sub hu
  exact (hbd hu₁ z₀ hz₀ z hz).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hnorm_le hc.le) (Real.rpow_nonneg (quasiDistB_nonneg _ _ _ _) _))

/-- Theorem `16` (`th:main_loc`, Part 2, `eq:estim_tay_n_loc`, repaired with
`domainInhomogeneousNorm`) directly under `InDomainLocalIntrinsicHolder`. -/
theorem domainTaylor_bound {B : BlockDrift d} (hB : B.NonDegenerate)
    {Ω : Set (KolmogorovGroup B.toCLM)} (hΩ : IsOpen Ω)
    (ζ₀ : KolmogorovGroup B.toCLM) (hζ₀ : ζ₀ ∈ Ω) {θ α : ℝ} (hθ : 0 < θ) (hα : 0 < α) :
    ∃ (U Ω₀ : Set (KolmogorovGroup B.toCLM)),
      IsOpen U ∧ IsOpen Ω₀ ∧ IsConnected U ∧ IsConnected Ω₀ ∧
      ζ₀ ∈ U ∧ closure U ⊆ Ω₀ ∧ IsCompact (closure Ω₀) ∧ closure Ω₀ ⊆ Ω ∧
      ∃ c > 0, ∀ {u : KolmogorovGroup B.toCLM → ℝ}, InDomainLocalIntrinsicHolder B Ω θ α u →
        ∀ z₀ ∈ U, ∀ z ∈ U,
          |u z - intrinsicTaylorPolyB B θ α u z₀ z| ≤
            c * domainInhomogeneousNorm B Ω Ω₀ θ α u * quasiDistB θ B z z₀ ^ α :=
  domainTaylor_lift hB hΩ hζ₀ hθ hα
    (fun Ω₁ Ω₀ u ↦ localInhomogeneousNorm B Ω₁ (closure Ω₀) θ α u)
    (fun Ω₀ u ↦ domainInhomogeneousNorm B Ω Ω₀ θ α u)
    (fun hΩ₁ hΩ₀_sub hu ↦ (local_le_domain_seminorm_and_norm hB hΩ hΩ₁ hΩ₀_sub hθ hα hu).2)
    (fun hΩ₁_open hζ₀Ω₁ ↦ localTaylor_bound hB hΩ₁_open ζ₀ hζ₀Ω₁ hθ hα)

/-- Homogeneous Part-1 characterization for arbitrary invertible $B_{12}$ with
$B_{11} = B_{21} = B_{22} = 0$ directly under `InDomainLocalIntrinsicHolder` and
`domainIntrinsicHolderSeminorm`. -/
theorem domainIntrinsicHolder_homogeneous_characterization {B : BlockDrift d} (hB : B.NonDegenerate)
    (_h11 : B.B₁₁ = 0) (_h21 : B.B₂₁ = 0) (h22 : B.B₂₂ = 0)
    {Ω : Set (KolmogorovGroup B.toCLM)} (hΩ : IsOpen Ω) {θ α : ℝ} (hθ : 0 < θ) (_hα : 0 < α) :
    ∃ C ≥ (1 : ℝ), ∀ {u : KolmogorovGroup B.toCLM → ℝ},
      InDomainLocalIntrinsicHolder B Ω θ α u →
      ∀ (k : ℕ) (γ β : Fin d → ℕ), homDeg θ k γ β < α →
        localMixedDerivExists B Ω k γ β u ∧
          InDomainLocalIntrinsicHolder B Ω θ (α - homDeg θ k γ β) (mixedDerivB B k γ β u) ∧
          ∀ Ω₀, IsBoundedDomainSubset B Ω Ω₀ →
            domainIntrinsicHolderSeminorm B Ω Ω₀ θ (α - homDeg θ k γ β)
                (mixedDerivB B k γ β u) ≤
              C * domainIntrinsicHolderSeminorm B Ω Ω₀ θ α u := by
  let C_step : ℝ := 1 + 2 * ∑ j' : Fin d, ∑ i : Fin d, |(B.invB₁₂ hB (coordBasis j')).ofLp i|
  have hC1 : 1 ≤ C_step := by
    dsimp [C_step]
    have hnn : 0 ≤ ∑ j' : Fin d, ∑ i : Fin d, |(B.invB₁₂ hB (coordBasis j')).ofLp i| :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    linarith
  let C : ℝ := C_step ^ (Nat.floor (α / (1 + θ)))
  have hC_ge1 : 1 ≤ C := one_le_pow₀ hC1
  refine ⟨C, hC_ge1, fun {u} hu k γ β hdeg ↦ ?_⟩
  have hγ_lt : (1 + θ) * (multiNorm γ : ℝ) < α := by
    have : 0 ≤ θ * (k : ℝ) := by positivity
    have : 0 ≤ (multiNorm β : ℝ) := Nat.cast_nonneg _
    rw [homDeg_apply] at hdeg; linarith
  have hX_all := domain_foldr_XBi_homogeneous hB h22 hΩ hθ hC1 rfl hu γ
    (List.finRange d) (List.nodup_finRange d)
    (by simpa [multiNorm_apply, List.toFinset_finRange] using hγ_lt)
  have hsum : (1 + θ) * ∑ j ∈ (List.finRange d).toFinset, (γ j : ℝ) =
      (1 + θ) * (multiNorm γ : ℝ) := by simp [multiNorm_apply, List.toFinset_finRange]
  have hnorm_nat : ∑ j ∈ (List.finRange d).toFinset, γ j = multiNorm γ := by
    simp [multiNorm_apply, List.toFinset_finRange]
  have hpx : (List.finRange d).foldr (fun j f ↦ (XBiDeriv B j)^[γ j] f) u = partialXB B γ u :=
    funext fun z ↦ (partialXB_apply B γ u z).symm
  rw [hsum, hnorm_nat, hpx] at hX_all
  rw [← localPartialXExists_def] at hX_all
  obtain ⟨hX_ex, hX_reg, hX_sem⟩ := hX_all
  have hβ_lt : (multiNorm β : ℝ) < α - (1 + θ) * (multiNorm γ : ℝ) := by
    have : 0 ≤ θ * (k : ℝ) := by positivity
    rw [homDeg_apply] at hdeg; linarith
  obtain ⟨hV_ex, hV_reg, hV_sem, _⟩ :=
    domainPartialVExists_of_inDomainLocalIntrinsicHolder hθ hX_reg hβ_lt
  have hk_lt : θ * (k : ℝ) < α - (1 + θ) * (multiNorm γ : ℝ) - (multiNorm β : ℝ) := by
    rw [homDeg_apply] at hdeg; linarith
  obtain ⟨hY_ex, hY_reg, hY_sem, _⟩ :=
    domainIterYExists_of_inDomainLocalIntrinsicHolder hθ hV_reg hk_lt
  have heq_exp : α - (1 + θ) * (multiNorm γ : ℝ) - (multiNorm β : ℝ) - θ * (k : ℝ) =
      α - homDeg θ k γ β := by rw [homDeg_apply]; ring
  rw [heq_exp] at hY_reg hY_sem
  rw [show mixedDerivB B k γ β u = iterYBDeriv B k (partialVB B β (partialXB B γ u)) from
    funext fun z ↦ mixedDerivB_apply B k γ β u z]
  refine ⟨(localMixedDerivExists_iff B Ω k γ β u).mpr ⟨hX_ex, hV_ex, hY_ex⟩, hY_reg,
    fun Ω₀ hΩ₀ ↦ ?_⟩
  have hmn_le : multiNorm γ ≤ Nat.floor (α / (1 + θ)) :=
    Nat.le_floor ((lt_div_iff₀' (by linarith : 0 < 1 + θ)).mpr hγ_lt).le
  have hpow_le : C_step ^ (multiNorm γ) ≤ C := pow_right_mono₀ hC1 hmn_le
  exact ((hY_sem Ω₀ hΩ₀).trans (hV_sem Ω₀ hΩ₀)).trans ((hX_sem Ω₀ hΩ₀).trans
    (mul_le_mul_of_nonneg_right hpow_le (domainIntrinsicHolderSeminorm_nonneg _ _ _ _ _ _)))

/-- Homogeneous Part-2 Taylor approximation for arbitrary invertible $B_{12}$ with
$B_{11} = B_{21} = B_{22} = 0$ directly under `InDomainLocalIntrinsicHolder` and
`domainIntrinsicHolderSeminorm`. -/
theorem domainTaylor_homogeneous_bound {B : BlockDrift d} (hB : B.NonDegenerate)
    (h11 : B.B₁₁ = 0) (h21 : B.B₂₁ = 0) (h22 : B.B₂₂ = 0)
    {Ω : Set (KolmogorovGroup B.toCLM)} (hΩ : IsOpen Ω)
    (ζ₀ : KolmogorovGroup B.toCLM) (hζ₀ : ζ₀ ∈ Ω) {θ α : ℝ} (hθ : 0 < θ) (hα : 0 < α) :
    ∃ (U Ω₀ : Set (KolmogorovGroup B.toCLM)),
      IsOpen U ∧ IsOpen Ω₀ ∧ IsConnected U ∧ IsConnected Ω₀ ∧
      ζ₀ ∈ U ∧ closure U ⊆ Ω₀ ∧ IsCompact (closure Ω₀) ∧ closure Ω₀ ⊆ Ω ∧
      ∃ c > 0, ∀ {u : KolmogorovGroup B.toCLM → ℝ}, InDomainLocalIntrinsicHolder B Ω θ α u →
        ∀ z₀ ∈ U, ∀ z ∈ U,
          |u z - intrinsicTaylorPolyB B θ α u z₀ z| ≤
            c * domainIntrinsicHolderSeminorm B Ω Ω₀ θ α u * quasiDistB θ B z z₀ ^ α :=
  domainTaylor_lift hB hΩ hζ₀ hθ hα
    (fun Ω₁ Ω₀ u ↦ localIntrinsicHolderSeminorm B Ω₁ (closure Ω₀) θ α u)
    (fun Ω₀ u ↦ domainIntrinsicHolderSeminorm B Ω Ω₀ θ α u)
    (fun hΩ₁ hΩ₀_sub hu ↦ (local_le_domain_seminorm_and_norm hB hΩ hΩ₁ hΩ₀_sub hθ hα hu).1)
    (fun hΩ₁_open hζ₀Ω₁ ↦ localTaylor_homogeneous_bound hB h11 h21 h22 hΩ₁_open ζ₀ hζ₀Ω₁ hθ hα)

/-- Galilean sharp Part-1 characterization (`B = galileanBlockDrift d`) directly under
`InDomainLocalIntrinsicHolder`: the homogeneous seminorm inequality holds with constant $1$ on
every bounded connected open subset $\Omega_0$ with $\overline{\Omega_0} \subseteq \Omega$. -/
theorem domainIntrinsicHolder_galilean_characterization
    {Ω : Set (KolmogorovGroup (galileanBlockDrift d).toCLM)} (hΩ : IsOpen Ω)
    {θ α : ℝ} (hθ : 0 < θ) (_hα : 0 < α)
    {u : KolmogorovGroup (galileanBlockDrift d).toCLM → ℝ}
    (hu : InDomainLocalIntrinsicHolder (galileanBlockDrift d) Ω θ α u)
    (k : ℕ) (γ β : Fin d → ℕ) (hdeg : homDeg θ k γ β < α) :
    localMixedDerivExists (galileanBlockDrift d) Ω k γ β u ∧
      InDomainLocalIntrinsicHolder (galileanBlockDrift d) Ω θ (α - homDeg θ k γ β)
        (mixedDerivB (galileanBlockDrift d) k γ β u) ∧
      ∀ Ω₀, IsBoundedDomainSubset (galileanBlockDrift d) Ω Ω₀ →
        domainIntrinsicHolderSeminorm (galileanBlockDrift d) Ω Ω₀ θ (α - homDeg θ k γ β)
            (mixedDerivB (galileanBlockDrift d) k γ β u) ≤
          domainIntrinsicHolderSeminorm (galileanBlockDrift d) Ω Ω₀ θ α u := by
  let B := galileanBlockDrift d
  have hγ_lt : (1 + θ) * (multiNorm γ : ℝ) < α := by
    have : 0 ≤ θ * (k : ℝ) := by positivity
    have : 0 ≤ (multiNorm β : ℝ) := Nat.cast_nonneg _
    rw [homDeg_apply] at hdeg; linarith
  have hX_all := domFoldDiffExists_of_step (by linarith : 0 < 1 + θ)
    (fun Ω₀ δ f ↦ domainIntrinsicHolderSeminorm B Ω Ω₀ θ δ f)
    (fun Ω₀ δ f ↦ domainIntrinsicHolderSeminorm B Ω Ω₀ θ δ f)
    (fun Ω₀ δ f ↦ domainIntrinsicHolderSeminorm_nonneg B Ω Ω₀ θ δ f)
    (fun Ω₀ δ f ↦ domainIntrinsicHolderSeminorm_nonneg B Ω Ω₀ θ δ f)
    (fun {f δ} h1 _ hf ↦ by
      have hs := domain_XBi_step_galilean hΩ hθ h1 hf
      exact ⟨hs.1, hs.2.1, hs.2.2, hs.2.2⟩)
    hu γ (List.finRange d) (List.nodup_finRange d)
    (by simpa [multiNorm_apply, List.toFinset_finRange] using hγ_lt)
  have hsum : (1 + θ) * ∑ j ∈ (List.finRange d).toFinset, (γ j : ℝ) =
      (1 + θ) * (multiNorm γ : ℝ) := by simp [multiNorm_apply, List.toFinset_finRange]
  have hpx : (List.finRange d).foldr (fun j f ↦ (XBiDeriv B j)^[γ j] f) u = partialXB B γ u :=
    funext fun z ↦ (partialXB_apply B γ u z).symm
  rw [hsum, hpx] at hX_all
  rw [← localPartialXExists_def] at hX_all
  obtain ⟨hX_ex, hX_reg, hX_sem, _⟩ := hX_all
  have hβ_lt : (multiNorm β : ℝ) < α - (1 + θ) * (multiNorm γ : ℝ) := by
    have : 0 ≤ θ * (k : ℝ) := by positivity
    rw [homDeg_apply] at hdeg; linarith
  obtain ⟨hV_ex, hV_reg, hV_sem, _⟩ :=
    domainPartialVExists_of_inDomainLocalIntrinsicHolder hθ hX_reg hβ_lt
  have hk_lt : θ * (k : ℝ) < α - (1 + θ) * (multiNorm γ : ℝ) - (multiNorm β : ℝ) := by
    rw [homDeg_apply] at hdeg; linarith
  obtain ⟨hY_ex, hY_reg, hY_sem, _⟩ :=
    domainIterYExists_of_inDomainLocalIntrinsicHolder hθ hV_reg hk_lt
  have heq_exp : α - (1 + θ) * (multiNorm γ : ℝ) - (multiNorm β : ℝ) - θ * (k : ℝ) =
      α - homDeg θ k γ β := by rw [homDeg_apply]; ring
  rw [heq_exp] at hY_reg hY_sem
  rw [show mixedDerivB B k γ β u = iterYBDeriv B k (partialVB B β (partialXB B γ u)) from
    funext fun z ↦ mixedDerivB_apply B k γ β u z]
  refine ⟨(localMixedDerivExists_iff B Ω k γ β u).mpr ⟨hX_ex, hV_ex, hY_ex⟩, hY_reg,
    fun Ω₀ hΩ₀ ↦ ((hY_sem Ω₀ hΩ₀).trans (hV_sem Ω₀ hΩ₀)).trans (hX_sem Ω₀ hΩ₀)⟩

/-- Galilean sharp Part-2 Taylor approximation (`B = galileanBlockDrift d`) directly under
`InDomainLocalIntrinsicHolder` and `domainIntrinsicHolderSeminorm`. -/
theorem domainTaylor_galilean_bound
    {Ω : Set (KolmogorovGroup (galileanBlockDrift d).toCLM)} (hΩ : IsOpen Ω)
    (ζ₀ : KolmogorovGroup (galileanBlockDrift d).toCLM) (hζ₀ : ζ₀ ∈ Ω)
    {θ α : ℝ} (hθ : 0 < θ) (hα : 0 < α) :
    ∃ (U Ω₀ : Set (KolmogorovGroup (galileanBlockDrift d).toCLM)),
      IsOpen U ∧ IsOpen Ω₀ ∧ IsConnected U ∧ IsConnected Ω₀ ∧
      ζ₀ ∈ U ∧ closure U ⊆ Ω₀ ∧ IsCompact (closure Ω₀) ∧ closure Ω₀ ⊆ Ω ∧
      ∃ c > 0, ∀ {u : KolmogorovGroup (galileanBlockDrift d).toCLM → ℝ},
        InDomainLocalIntrinsicHolder (galileanBlockDrift d) Ω θ α u →
        ∀ z₀ ∈ U, ∀ z ∈ U,
          |u z - intrinsicTaylorPolyB (galileanBlockDrift d) θ α u z₀ z| ≤
            c * domainIntrinsicHolderSeminorm (galileanBlockDrift d) Ω Ω₀ θ α u *
              quasiDistB θ (galileanBlockDrift d) z z₀ ^ α :=
  domainTaylor_lift (galileanBlockDrift_nonDegenerate d) hΩ hζ₀ hθ hα
    (fun Ω₁ Ω₀ u ↦ localIntrinsicHolderSeminorm (galileanBlockDrift d) Ω₁ (closure Ω₀) θ α u)
    (fun Ω₀ u ↦ domainIntrinsicHolderSeminorm (galileanBlockDrift d) Ω Ω₀ θ α u)
    (fun hΩ₁ hΩ₀_sub hu ↦ (local_le_domain_seminorm_and_norm
      (galileanBlockDrift_nonDegenerate d) hΩ hΩ₁ hΩ₀_sub hθ hα hu).1)
    (fun hΩ₁_open hζ₀Ω₁ ↦ localTaylor_galilean_bound hΩ₁_open ζ₀ hζ₀Ω₁ hθ hα)

end Papers.arxiv_2309_16350
