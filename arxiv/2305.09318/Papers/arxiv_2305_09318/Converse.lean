module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xueyan Niu, Deniz Gündüz, Bo Bai, Wei Han,
   "Conditional Rate-Distortion-Perception Trade-Off", arXiv:2305.09318 (v1),
   https://arxiv.org/abs/2305.09318. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_09318.Achievability
public import Papers.arxiv_2305_09318.ConverseChannels
public import Papers.arxiv_2305_09318.SupportReduction

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Section V Converse Theorem (Theorem 2), Operational-Informational RDP Equalities (Theorems 3–4),
# and Section VI Unconstrained Reductions

Formalization of Theorem 2 (`\label{thm:converse}`, Section V, lines 296–299 & 538–604),
Theorems 3 & 4 (`\label{eq:s-rdp}`, Section II, lines 320–335), Section VI unconstrained
distortion and perception reductions (`\label{sec:discussion}`, lines 609–621), and a strict
`Bool × Unit` rate-distortion-perception trade-off witness from Niu–Gündüz–Bai–Han
(`arXiv:2305.09318v1`).

## Main declarations

- `Papers.arxiv_2305_09318.IsAchievableEmpirical.mem_closure_empiricalRegion`:
  Theorem 2 for empirical perception.
- `Papers.arxiv_2305_09318.IsAchievableStrongIID.mem_closure_strongFullRegion`,
  `Papers.arxiv_2305_09318.IsAchievableStrongIID.mem_closure_strongRegion`:
  Theorem 2 for strong perception under i.i.d. $(Y^n, Z^n)$.
- `Papers.arxiv_2305_09318.operationalEmpiricalRDP_le_infoEmpiricalRDP`,
  `Papers.arxiv_2305_09318.infoEmpiricalRDP_le_operationalEmpiricalRDP`,
  `Papers.arxiv_2305_09318.operationalEmpiricalRDP_eq_infoEmpiricalRDP`,
  `Papers.arxiv_2305_09318.sInf_empiricalRegion_eq_infoEmpiricalRDP`:
  Theorem 3 (`\label{eq:s-rdp}` empirical characterization).
- `Papers.arxiv_2305_09318.operationalStrongRDP_le_infoStrongRDP`,
  `Papers.arxiv_2305_09318.operationalStrongRDP_le_operationalStrongIIDRDP`,
  `Papers.arxiv_2305_09318.infoStrongRDP_le_operationalStrongIIDRDP`,
  `Papers.arxiv_2305_09318.sInf_strongFullRegion_eq_infoStrongRDP`:
  Theorem 4 (`\label{eq:s-rdp}` strong characterization with $R_0 = \infty$).
- `Papers.arxiv_2305_09318.infoEmpiricalRDP_eq_condRateDistortion_of_one_le`,
  `Papers.arxiv_2305_09318.infoStrongRDP_eq_condRateDistortion_of_one_le`,
  `Papers.arxiv_2305_09318.infoEmpiricalRDP_eq_condRateDistortion_of_perceptionThreshold_le`,
  `Papers.arxiv_2305_09318.infoStrongRDP_eq_condRateDistortion_of_perceptionThreshold_le`,
  `Papers.arxiv_2305_09318.condRateDistortion_eq_zero_of_unconstrained_distortion`,
  `Papers.arxiv_2305_09318.infoEmpiricalRDP_eq_zero_of_unconstrained_distortion`,
  `Papers.arxiv_2305_09318.infoStrongRDP_eq_zero_of_unconstrained_distortion`,
  `Papers.arxiv_2305_09318.exists_bool_infoRDP_strict_tradeoff`:
  Section VI unconstrained perception and distortion reductions and strict trade-off witness.

## Source correspondence

In `main.tex`:
- Theorem 2 (`\label{thm:converse}`, lines 296–299 & 538–604):
  `IsAchievableEmpirical.mem_closure_empiricalRegion`,
  `IsAchievableStrongIID.mem_closure_strongFullRegion`,
  `IsAchievableStrongIID.mem_closure_strongRegion`.
- Theorem 3 (lines 320–325): `operationalEmpiricalRDP_eq_infoEmpiricalRDP`,
  `sInf_empiricalRegion_eq_infoEmpiricalRDP`.
- Theorem 4 (`\label{eq:s-rdp}`, lines 328–335): `operationalStrongRDP_le_infoStrongRDP`,
  `operationalStrongRDP_le_operationalStrongIIDRDP`,
  `infoStrongRDP_le_operationalStrongIIDRDP`, `sInf_strongFullRegion_eq_infoStrongRDP`.
- Section VI (`\label{sec:discussion}`, lines 609–621):
  `infoEmpiricalRDP_eq_condRateDistortion_of_one_le` through `exists_bool_infoRDP_strict_tradeoff`.

## Formalization Notes

None in this module (see `ConverseChannels.lean` for the $U = (T, M, K, Z^n)$ conditioning
note in Section V, line 554).
-/

public section
noncomputable section
open scoped BigOperators ENNReal NNReal Topology
open Filter InformationTheory MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2305_09318

/-! ### Section V Converse Theorem (Theorem 2) -/

section ConverseTheorem2
variable {X Z : Type*}

private lemma neZero_M_of_condRDPCode {n M M₀ : ℕ} [NeZero M₀] (P_XZ : PMF (X × Z))
    (C : CondRDPCode X Z n M M₀) : NeZero M := by
  rcases P_XZ.support_nonempty with ⟨⟨x₀, z₀⟩, _⟩
  let k₀ : Fin M₀ := ⟨0, NeZero.pos M₀⟩
  rcases (C.enc (fun _ ↦ x₀) (fun _ ↦ z₀) k₀).support_nonempty with ⟨m₀, _⟩
  exact ⟨Nat.ne_of_gt (Nat.zero_le m₀.1 |>.trans_lt m₀.isLt)⟩

private lemma div_n_logb_le_of_le_rpow {n M : ℕ} [NeZero n] [NeZero M] {r : ℝ}
    (hM : (M : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * r)) :
    Real.logb 2 (M : ℝ) / (n : ℝ) ≤ r := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr (NeZero.pos M)
  have hlog : Real.logb 2 (M : ℝ) ≤ (n : ℝ) * r := by
    calc Real.logb 2 (M : ℝ)
        ≤ Real.logb 2 ((2 : ℝ) ^ ((n : ℝ) * r)) :=
          Real.logb_le_logb_of_le (by norm_num) hM_pos hM
      _ = (n : ℝ) * r := Real.logb_rpow (by norm_num) (by norm_num)
  exact (div_le_iff₀ hn).mpr (by linarith)

private lemma pi_map_coord {α β : Type*} [Finite α] (n : ℕ) (μ : PMF α) (f : α → β) :
    (PMF.pi fun _ : Fin n ↦ μ).map (fun x i ↦ f (x i)) = PMF.pi fun _ : Fin n ↦ μ.map f := by
  classical
  let _ : Fintype α := Fintype.ofFinite α
  ext y
  rw [PMF.map_apply, tsum_fintype, PMF.pi_apply]
  have hprod : (∏ i : Fin n, (μ.map f) (y i)) =
      ∏ i : Fin n, ∑ a : α, if y i = f a then μ a else 0 :=
    Finset.prod_congr rfl fun i _ ↦ by rw [PMF.map_apply, tsum_fintype]
  rw [hprod, Fintype.prod_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases hy : y = fun i ↦ f (x i)
  · simp [hy, PMF.pi_apply]
  · have hnot : ¬ ∀ i : Fin n, y i = f (x i) := fun hall ↦ hy (funext hall)
    rw [not_forall] at hnot
    rcases hnot with ⟨i₀, hi₀⟩
    simp only [hy, ↓reduceIte]
    symm
    exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀])

private lemma codeOutputPMF_eq_pi_of_iid {n M M₀ : ℕ} [NeZero M₀] [Finite X] [Finite Z]
    {P_XZ : PMF (X × Z)} {C : CondRDPCode X Z n M M₀} {W_YZ : Z → PMF X}
    (h_iid : codeOutputSideInfoPMF P_XZ C =
      (PMF.pi fun _ : Fin n ↦ channelJointPMF (P_XZ.map Prod.snd) W_YZ).map
        (fun zy ↦ (fun i ↦ (zy i).2, fun i ↦ (zy i).1))) :
    codeOutputPMF P_XZ C =
      PMF.pi fun _ : Fin n ↦ (channelJointPMF (P_XZ.map Prod.snd) W_YZ).map Prod.snd := by
  have hfst : codeOutputPMF P_XZ C = (codeOutputSideInfoPMF P_XZ C).map Prod.fst := by
    rw [codeOutputPMF_def, codeOutputSideInfoPMF_def, PMF.map_comp]; rfl
  rw [hfst, h_iid, PMF.map_comp]
  exact pi_map_coord n (channelJointPMF (P_XZ.map Prod.snd) W_YZ) Prod.snd

/-- **Theorem 2 (`\label{thm:converse}`, empirical perception)**:
if $(R, R_0, \Delta, \Pi)$ is operationally achievable under empirical perception, then
$(R, R_0, \Delta, \Pi) \in \mathrm{cl}(\mathcal{R}^{(e)})$. -/
theorem IsAchievableEmpirical.mem_closure_empiricalRegion [Fintype X] [Fintype Z]
    {P_XZ : PMF (X × Z)} {D : X → X → ℝ} {R R₀ Δ «Π» : ℝ}
    (h : IsAchievableEmpirical P_XZ D R R₀ Δ «Π») :
    (R, R₀, Δ, «Π») ∈ closure (empiricalRegion P_XZ D) := by
  rcases h with ⟨_, hR₀, hcode⟩
  rw [Metric.mem_closure_iff]
  intro δ hδ
  let ε : ℝ := δ / 2
  have hε : 0 < ε := half_pos hδ
  have hε_lt : ε < δ := half_lt_self hδ
  obtain ⟨n, hn, M, M₀, hM₀, C, hM_le, _, hΔ_le, hPi_le⟩ :=
    (hcode (ε / 2) (half_pos hε)).exists
  have _ : NeZero M := neZero_M_of_condRDPCode P_XZ C
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  let W_Y := codeTimeMixedChannel P_XZ C
  have hI_le : singleLetterCondMutualInfo P_XZ W_Y + (ε / 2) ≤ R + ε := by
    have h1 := mul_singleLetterCondMutualInfo_codeTimeMixedChannel_le_logb P_XZ C
    have h2 : singleLetterCondMutualInfo P_XZ W_Y ≤ Real.logb 2 (M : ℝ) / (n : ℝ) :=
      (le_div_iff₀ hn_pos).mpr (by linarith)
    have h3 := div_n_logb_le_of_le_rpow hM_le
    linarith
  have hΔW : singleLetterDistortion P_XZ D W_Y ≤ Δ + ε := by
    rw [singleLetterDistortion_codeTimeMixedChannel]; linarith
  have hPiW : pmfTVDist (P_XZ.map Prod.fst) (singleLetterOutputPMF P_XZ W_Y) ≤ «Π» + ε := by
    linarith [pmfTVDist_singleLetterOutputPMF_codeTimeMixedChannel_le_empirical P_XZ C]
  have hmem : (R + ε, R₀ + ε, Δ + ε, «Π» + ε) ∈ empiricalRegion P_XZ D := by
    rw [empiricalRegion_def, Set.mem_iUnion₂]
    exact ⟨ε / 2, half_pos hε, W_Y, by linarith, hI_le, hΔW, hPiW⟩
  refine ⟨(R + ε, R₀ + ε, Δ + ε, «Π» + ε), hmem, ?_⟩
  simp only [Prod.dist_eq, Real.dist_eq, sub_add_cancel_left, abs_neg, abs_of_pos hε,
    max_self]
  exact hε_lt

private lemma IsAchievableStrongIID.exists_ball_strongFullRegionGamma [Fintype X] [Fintype Z]
    {P_XZ : PMF (X × Z)} {D : X → X → ℝ} {R R₀ Δ «Π» : ℝ}
    (h : IsAchievableStrongIID P_XZ D R R₀ Δ «Π») {δ : ℝ} (hδ : 0 < δ) :
    ∃ γ > 0, ∃ t ∈ strongFullRegionGamma P_XZ D γ,
      0 < t.2.1 ∧ dist (R, R₀, Δ, «Π») t < δ := by
  rcases h with ⟨_, hR₀, hcode⟩
  let ε : ℝ := if 1 ≤ «Π» then δ / 2 else min (δ / 2) ((1 - «Π») / 3)
  have hε : 0 < ε := by
    dsimp [ε]
    split_ifs with h1
    · exact half_pos hδ
    · push Not at h1
      exact lt_min (half_pos hδ) (by linarith)
  have hε_le : ε ≤ δ / 2 := by
    dsimp [ε]
    split_ifs
    · exact le_rfl
    · exact min_le_left _ _
  let K : ℕ := 2 * Fintype.card X * Fintype.card Z + 3
  have hev := hcode (ε / 2) (half_pos hε)
  have hstep : ∀ {n M M₀ : ℕ} [NeZero n] [NeZero M₀] (C : CondRDPCode X Z n M M₀)
      (W_YZ : Z → PMF X),
      (M : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * (R + ε / 2)) →
      (M₀ : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * (R₀ + ε / 2)) →
      codeOutputSideInfoPMF P_XZ C =
        (PMF.pi fun _ : Fin n ↦ channelJointPMF (P_XZ.map Prod.snd) W_YZ).map
          (fun zy ↦ (fun i ↦ (zy i).2, fun i ↦ (zy i).1)) →
      codeExpectedDistortion P_XZ D C ≤ Δ + ε / 2 →
      ∃ (W_U : X × Z → PMF (Fin (K + 1))) (W_Y : Fin (K + 1) × Z → PMF X),
        singleLetterCondMutualInfo P_XZ W_U ≤ R + ε / 2 ∧
        auxOutputCondMutualInfo P_XZ W_U W_Y ≤ R + R₀ + ε ∧
        singleLetterDistortion P_XZ D (auxInducedChannel W_U W_Y) ≤ Δ + ε / 2 ∧
        singleLetterOutputPMF P_XZ (auxInducedChannel W_U W_Y) =
          (channelJointPMF (P_XZ.map Prod.snd) W_YZ).map Prod.snd := by
    intro n M M₀ hn hM₀ C W_YZ hM_le hM₀_le h_iid hΔ_le
    have _ : NeZero M := neZero_M_of_condRDPCode P_XZ C
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
    obtain ⟨W_U, W_Y, hIU_eq, hIY_eq, hΔ_eq, hout_eq⟩ :=
      exists_auxChannels_card_le P_XZ D (codeAuxEncoderChannel P_XZ C) (codeAuxDecoderChannel C)
    refine ⟨W_U, W_Y, ?_, ?_, ?_, ?_⟩
    · rw [hIU_eq]
      have h1 := mul_singleLetterCondMutualInfo_codeAuxEncoderChannel_le_logb P_XZ C
      have h2 : singleLetterCondMutualInfo P_XZ (codeAuxEncoderChannel P_XZ C) ≤
          Real.logb 2 (M : ℝ) / (n : ℝ) := (le_div_iff₀ hn_pos).mpr (by linarith)
      exact h2.trans (div_n_logb_le_of_le_rpow hM_le)
    · rw [hIY_eq]
      have h1 := mul_auxOutputCondMutualInfo_codeAux_le_logb_of_iid P_XZ C h_iid
      have hprod_le : ((M * M₀ : ℕ) : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * (R + R₀ + ε)) := by
        rw [Nat.cast_mul]
        calc (M : ℝ) * (M₀ : ℝ)
            ≤ (2 : ℝ) ^ ((n : ℝ) * (R + ε / 2)) * (2 : ℝ) ^ ((n : ℝ) * (R₀ + ε / 2)) :=
              mul_le_mul hM_le hM₀_le (Nat.cast_nonneg _) (by positivity)
          _ = (2 : ℝ) ^ ((n : ℝ) * (R + ε / 2) + (n : ℝ) * (R₀ + ε / 2)) :=
              (Real.rpow_add (by norm_num) _ _).symm
          _ = (2 : ℝ) ^ ((n : ℝ) * (R + R₀ + ε)) := by congr 1; ring
      have h2 : auxOutputCondMutualInfo P_XZ (codeAuxEncoderChannel P_XZ C)
          (codeAuxDecoderChannel C) ≤ Real.logb 2 ((M * M₀ : ℕ) : ℝ) / (n : ℝ) :=
        (le_div_iff₀ hn_pos).mpr (by linarith)
      exact h2.trans (div_n_logb_le_of_le_rpow hprod_le)
    · rw [hΔ_eq, auxInducedChannel_codeAux, singleLetterDistortion_codeTimeMixedChannel]
      exact hΔ_le
    · rw [hout_eq, auxInducedChannel_codeAux, singleLetterOutputPMF_codeTimeMixedChannel,
        codeOutputPMF_eq_pi_of_iid h_iid, timeMixedMarginal_pi]
  have hex_aux :
      ∃ (W_U : X × Z → PMF (Fin (K + 1))) (W_Y : Fin (K + 1) × Z → PMF X),
        singleLetterCondMutualInfo P_XZ W_U + (ε / 2) ≤ R + ε ∧
        auxOutputCondMutualInfo P_XZ W_U W_Y + (ε / 2) ≤ (R + ε) + (R₀ + ε) ∧
        singleLetterDistortion P_XZ D (auxInducedChannel W_U W_Y) ≤ Δ + ε ∧
        asympProductTV (P_XZ.map Prod.fst)
          (singleLetterOutputPMF P_XZ (auxInducedChannel W_U W_Y)) ≤ «Π» + ε := by
    by_cases h1 : 1 ≤ «Π»
    · obtain ⟨n, hn, M, M₀, hM₀, C, W_YZ, hM_le, hM₀_le, h_iid, hΔ_le, _⟩ := hev.exists
      obtain ⟨W_U, W_Y, hIU, hIY, hΔW, _⟩ := hstep C W_YZ hM_le hM₀_le h_iid hΔ_le
      exact ⟨W_U, W_Y, by linarith, by linarith, by linarith,
        (asympProductTV_le_one _ _).trans (by linarith)⟩
    · push Not at h1
      have hε_lt : «Π» + ε / 2 < 1 := by
        have hmin : ε ≤ (1 - «Π») / 3 := by
          dsimp [ε]; simp only [not_le.mpr h1, ↓reduceIte]; exact min_le_right _ _
        linarith
      obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp hev
      have hseq_ex : ∀ m : ℕ,
          ∃ (W_U : X × Z → PMF (Fin (K + 1))) (W_Y : Fin (K + 1) × Z → PMF X),
            singleLetterCondMutualInfo P_XZ W_U ≤ R + ε / 2 ∧
            auxOutputCondMutualInfo P_XZ W_U W_Y ≤ R + R₀ + ε ∧
            singleLetterDistortion P_XZ D (auxInducedChannel W_U W_Y) ≤ Δ + ε / 2 ∧
            pmfTVDist (P_XZ.map Prod.fst)
              (singleLetterOutputPMF P_XZ (auxInducedChannel W_U W_Y)) ≤
                3 * (Fintype.card X : ℝ) /
                  ((1 - («Π» + ε / 2)) * Real.sqrt ((m + N₀ + 1 : ℕ) : ℝ)) := fun m ↦ by
        obtain ⟨hn, M, M₀, hM₀, C, W_YZ, hM_le, hM₀_le, h_iid, hΔ_le, hPi_le⟩ :=
          hN₀ (m + N₀ + 1) (by omega)
        obtain ⟨W_U, W_Y, hIU, hIY, hΔW, hout⟩ := hstep C W_YZ hM_le hM₀_le h_iid hΔ_le
        refine ⟨W_U, W_Y, hIU, hIY, hΔW, ?_⟩
        rw [hout]
        have hstr : pmfTVDist (PMF.pi fun _ : Fin (m + N₀ + 1) ↦ P_XZ.map Prod.fst)
            (PMF.pi fun _ : Fin (m + N₀ + 1) ↦
              (channelJointPMF (P_XZ.map Prod.snd) W_YZ).map Prod.snd) ≤ «Π» + ε / 2 := by
          rw [← codeOutputPMF_eq_pi_of_iid h_iid]
          simpa [codeStrongPerception_def, codeSourcePMF_def] using hPi_le
        exact pmfTVDist_le_of_pmfTVDist_pi_le (P_XZ.map Prod.fst) _ hε_lt hstr
      choose W_U W_Y hIU_seq hIY_seq hΔ_seq hTV_seq using hseq_ex
      have hTV_tendsto : Filter.Tendsto
          (fun m ↦ pmfTVDist (P_XZ.map Prod.fst)
            (singleLetterOutputPMF P_XZ (auxInducedChannel (W_U m) (W_Y m))))
          Filter.atTop (nhds 0) := by
        have hbound_zero : Filter.Tendsto
            (fun m : ℕ ↦ 3 * (Fintype.card X : ℝ) /
              ((1 - («Π» + ε / 2)) * Real.sqrt ((m + N₀ + 1 : ℕ) : ℝ)))
            Filter.atTop (nhds 0) := by
          have hsqrt_atTop : Filter.Tendsto
              (fun m : ℕ ↦ (1 - («Π» + ε / 2)) * Real.sqrt ((m + N₀ + 1 : ℕ) : ℝ))
              Filter.atTop Filter.atTop :=
            Filter.Tendsto.const_mul_atTop (sub_pos.mpr hε_lt)
              ((Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).comp
                (tendsto_add_atTop_nat (N₀ + 1)))
          exact tendsto_const_nhds.div_atTop hsqrt_atTop
        exact squeeze_zero (fun m ↦ pmfTVDist_nonneg _ _) hTV_seq hbound_zero
      obtain ⟨W_U', W_Y', hIU', hIY', hΔ', hout'⟩ :=
        exists_limit_auxChannels_of_seq P_XZ D W_U W_Y hIU_seq hIY_seq hΔ_seq hTV_tendsto
      have hPi0 : 0 ≤ «Π» + ε / 2 := by
        obtain ⟨_, _, _, _, C₀, _, _, _, _, _, hPi₀⟩ := hN₀ (N₀ + 1) (by omega)
        exact (pmfTVDist_nonneg _ _).trans hPi₀
      refine ⟨W_U', W_Y', by linarith, by linarith, by linarith, ?_⟩
      rw [hout', asympProductTV_self]
      linarith
  obtain ⟨W_U, W_Y, hI_U, hI_Y, hΔW, hPiW⟩ := hex_aux
  refine ⟨ε / 2, half_pos hε, (R + ε, R₀ + ε, Δ + ε, «Π» + ε),
    ⟨K, W_U, W_Y, by linarith, hI_U, hI_Y, hΔW, hPiW⟩, by linarith, ?_⟩
  simp only [Prod.dist_eq, Real.dist_eq, sub_add_cancel_left, abs_neg, abs_of_pos hε, max_self]
  linarith

/-- **Theorem 2 (`\label{thm:converse}`, unsplit strong perception under i.i.d. $(Y^n, Z^n)$)**:
if $(R, R_0, \Delta, \Pi)$ is operationally achievable under strong perception with jointly i.i.d.
$(Y^n, Z^n)$, then $(R, R_0, \Delta, \Pi) \in \mathrm{cl}(\mathcal{R}^{(s),\mathrm{full}})$. -/
theorem IsAchievableStrongIID.mem_closure_strongFullRegion [Fintype X] [Fintype Z]
    {P_XZ : PMF (X × Z)} {D : X → X → ℝ} {R R₀ Δ «Π» : ℝ}
    (h : IsAchievableStrongIID P_XZ D R R₀ Δ «Π») :
    (R, R₀, Δ, «Π») ∈ closure (strongFullRegion P_XZ D) := by
  rw [Metric.mem_closure_iff]
  intro δ hδ
  obtain ⟨γ, hγ, t, ht, _, hdist⟩ := h.exists_ball_strongFullRegionGamma hδ
  refine ⟨t, ?_, hdist⟩
  rw [strongFullRegion_def, Set.mem_iUnion₂]
  exact ⟨γ, hγ, ht⟩

/-- **Theorem 2 (`\label{thm:converse}`, split strong perception under i.i.d. $(Y^n, Z^n)$)**:
if $(R, R_0, \Delta, \Pi)$ is operationally achievable under strong perception with jointly i.i.d.
$(Y^n, Z^n)$, then $(R, R_0, \Delta, \Pi) \in \mathrm{cl}(\mathcal{R}^{(s)})$. -/
theorem IsAchievableStrongIID.mem_closure_strongRegion [Fintype X] [Fintype Z]
    {P_XZ : PMF (X × Z)} {D : X → X → ℝ} {R R₀ Δ «Π» : ℝ}
    (h : IsAchievableStrongIID P_XZ D R R₀ Δ «Π») :
    (R, R₀, Δ, «Π») ∈ closure (strongRegion P_XZ D) := by
  rw [Metric.mem_closure_iff]
  intro δ hδ
  obtain ⟨γ, hγ, t, ht, hR₀, hdist⟩ := h.exists_ball_strongFullRegionGamma hδ
  refine ⟨t, ?_, hdist⟩
  rw [strongRegion_def, Set.mem_iUnion₂]
  exact ⟨γ, hγ, mem_strongRegionGamma_of_mem_strongFullRegionGamma ht hR₀⟩

end ConverseTheorem2

/-! ### Theorems 3 & 4: Operational-Informational RDP Characterizations -/

section Theorems3And4
variable {X Z : Type*}

/-- **Theorem 3 (achievability direction, lines 320–325)**: under bounded distortion,
$R_{\mathrm{op}}^{(e)}(\Delta, \Pi) \le R^{(e)}(\Delta, \Pi)$ whenever the informational
constraint set is nonempty. -/
theorem operationalEmpiricalRDP_le_infoEmpiricalRDP [Fintype X] [Fintype Z]
    {P_XZ : PMF (X × Z)} {D : X → X → ℝ} {dMax Δ «Π» : ℝ}
    (hD : IsBoundedDistortion D dMax)
    (hne : ∃ W_Y : X × Z → PMF X,
      singleLetterDistortion P_XZ D W_Y ≤ Δ ∧
      pmfTVDist (P_XZ.map Prod.fst) (singleLetterOutputPMF P_XZ W_Y) ≤ «Π») :
    operationalEmpiricalRDP P_XZ D Δ «Π» ≤ infoEmpiricalRDP P_XZ D Δ «Π» := by
  rw [infoEmpiricalRDP_def]
  rcases hne with ⟨W₀, hΔ₀, hPi₀⟩
  refine le_csInf ⟨singleLetterCondMutualInfo P_XZ W₀, W₀, hΔ₀, hPi₀, rfl⟩ ?_
  rintro _ ⟨W_Y, hΔW, hPiW, rfl⟩
  refine le_of_forall_pos_le_add fun γ hγ ↦ ?_
  have hmem : (singleLetterCondMutualInfo P_XZ W_Y + γ, (0 : ℝ), Δ, «Π») ∈
      empiricalRegionGamma P_XZ D γ :=
    ⟨W_Y, le_rfl, le_rfl, hΔW, hPiW⟩
  have hach : IsAchievableEmpirical P_XZ D
      (singleLetterCondMutualInfo P_XZ W_Y + γ) 0 Δ «Π» :=
    hD.isAchievableEmpirical_of_mem_empiricalRegionGamma hγ hmem
  rw [operationalEmpiricalRDP_def]
  exact csInf_le ⟨0, fun _ ⟨_, hR, _, _⟩ ↦ hR⟩ ⟨0, hach⟩

/-- **Theorem 3 (converse direction, lines 320–325)**:
$R^{(e)}(\Delta, \Pi) \le R_{\mathrm{op}}^{(e)}(\Delta, \Pi)$ whenever the operational
constraint set is nonempty. -/
theorem infoEmpiricalRDP_le_operationalEmpiricalRDP [Fintype X] [Fintype Z]
    (P_XZ : PMF (X × Z)) (D : X → X → ℝ) {Δ «Π» : ℝ}
    (hne : ∃ R R₀ : ℝ, IsAchievableEmpirical P_XZ D R R₀ Δ «Π») :
    infoEmpiricalRDP P_XZ D Δ «Π» ≤ operationalEmpiricalRDP P_XZ D Δ «Π» := by
  rw [operationalEmpiricalRDP_def]
  rcases hne with ⟨R₀', R₀'', hach₀⟩
  refine le_csInf ⟨R₀', R₀'', hach₀⟩ ?_
  rintro R ⟨R₀, hach⟩
  refine infoEmpiricalRDP_le_of_tendsto P_XZ D fun ε hε ↦ ?_
  have hcl := hach.mem_closure_empiricalRegion
  rw [Metric.mem_closure_iff] at hcl
  obtain ⟨t, ht_mem, hdist⟩ := hcl ε hε
  rw [empiricalRegion_def, Set.mem_iUnion₂] at ht_mem
  rcases ht_mem with ⟨γ, hγ, W_Y, _, hI_le, hΔ_le, hPi_le⟩
  have hdist' : |R - t.1| < ε ∧ |R₀ - t.2.1| < ε ∧ |Δ - t.2.2.1| < ε ∧ |«Π» - t.2.2.2| < ε := by
    simpa [Prod.dist_eq, Real.dist_eq, max_lt_iff] using hdist
  rcases hdist' with ⟨hR_near, _, hΔ_near, hPi_near⟩
  rw [abs_sub_lt_iff] at hR_near hΔ_near hPi_near
  exact ⟨W_Y, by linarith, by linarith, by linarith⟩

private lemma exists_feasible_infoEmpirical_of_isAchievableEmpirical [Fintype X] [Fintype Z]
    {P_XZ : PMF (X × Z)} {D : X → X → ℝ} {R R₀ Δ «Π» : ℝ}
    (hach : IsAchievableEmpirical P_XZ D R R₀ Δ «Π») :
    ∃ W_Y : X × Z → PMF X,
      singleLetterDistortion P_XZ D W_Y ≤ Δ ∧
      pmfTVDist (P_XZ.map Prod.fst) (singleLetterOutputPMF P_XZ W_Y) ≤ «Π» := by
  let ε : ℕ → ℝ := fun m ↦ 1 / ((m + 1 : ℕ) : ℝ)
  have hε_pos : ∀ m, 0 < ε m := fun m ↦ by positivity
  have hε_tendsto : Tendsto ε atTop (nhds 0) :=
    tendsto_one_div_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)
  have hfeas_m : ∀ m : ℕ, ∃ W_m : X × Z → PMF X,
      singleLetterDistortion P_XZ D W_m ≤ Δ + ε m ∧
      pmfTVDist (P_XZ.map Prod.fst) (singleLetterOutputPMF P_XZ W_m) ≤ «Π» + ε m := fun m ↦ by
    have hcl := hach.mem_closure_empiricalRegion
    rw [Metric.mem_closure_iff] at hcl
    obtain ⟨t, ht_mem, hdist⟩ := hcl (ε m) (hε_pos m)
    rw [empiricalRegion_def, Set.mem_iUnion₂] at ht_mem
    rcases ht_mem with ⟨_, _, W_m, _, _, hΔ_le, hPi_le⟩
    have hdist' :
        |R - t.1| < ε m ∧ |R₀ - t.2.1| < ε m ∧ |Δ - t.2.2.1| < ε m ∧ |«Π» - t.2.2.2| < ε m := by
      simpa [Prod.dist_eq, Real.dist_eq, max_lt_iff] using hdist
    rcases hdist' with ⟨_, _, hΔ_near, hPi_near⟩
    rw [abs_sub_lt_iff] at hΔ_near hPi_near
    exact ⟨W_m, by linarith, by linarith⟩
  choose W hWΔ hWPi using hfeas_m
  let K : Set ((X × Z) × X → ℝ) :=
    {w | (∀ xzy, 0 ≤ w xzy) ∧ (∀ xz, ∑ y : X, w (xz, y) = 1)}
  have hK_closed : IsClosed K := by
    have heq : K =
        (⋂ xzy : (X × Z) × X, {w : (X × Z) × X → ℝ | 0 ≤ w xzy}) ∩
        (⋂ xz : X × Z, {w : (X × Z) × X → ℝ | ∑ y : X, w (xz, y) = 1}) := by
      ext w; simp [K]
    rw [heq]
    exact (isClosed_iInter fun xzy ↦ isClosed_le continuous_const (continuous_apply xzy)).inter
      (isClosed_iInter fun xz ↦ isClosed_eq (by fun_prop) continuous_const)
  have hK_comp : IsCompact K :=
    (isCompact_Icc (a := (0 : (X × Z) × X → ℝ)) (b := 1)).of_isClosed_subset hK_closed
      fun w ⟨hw0, hw1⟩ ↦ ⟨hw0, fun ⟨xz, y⟩ ↦ (Finset.single_le_sum (fun y' _ ↦ hw0 (xz, y'))
        (Finset.mem_univ y)).trans_eq (hw1 xz)⟩
  let wSeq : ℕ → ((X × Z) × X → ℝ) := fun m xzy ↦ (W m xzy.1 xzy.2).toReal
  have hw_mem : ∀ m, wSeq m ∈ K := fun m ↦
    ⟨fun _ ↦ ENNReal.toReal_nonneg, fun xz ↦ (W m xz).sum_toReal_eq_one⟩
  obtain ⟨wLim, hwLim_mem, φ, hφ_mono, hφ_tendsto⟩ := hK_comp.tendsto_subseq hw_mem
  let WLim : X × Z → PMF X := fun xz ↦ PMF.ofFintype (fun y ↦ ENNReal.ofReal (wLim (xz, y))) (by
    rw [← ENNReal.ofReal_sum_of_nonneg fun y _ ↦ hwLim_mem.1 (xz, y), hwLim_mem.2 xz,
      ENNReal.ofReal_one])
  have hWLim_toReal : ∀ xz y, (WLim xz y).toReal = wLim (xz, y) := fun xz y ↦
    ENNReal.toReal_ofReal (hwLim_mem.1 (xz, y))
  have hε_sub : Tendsto (ε ∘ φ) atTop (nhds 0) := hε_tendsto.comp hφ_mono.tendsto_atTop
  have hwLim_fn : (fun xzy : (X × Z) × X ↦ (WLim xzy.1 xzy.2).toReal) = wLim :=
    funext fun ⟨xz, y⟩ ↦ hWLim_toReal xz y
  refine ⟨WLim, ?_, ?_⟩
  · let fΔ : ((X × Z) × X → ℝ) → ℝ :=
      fun w ↦ ∑ xz : X × Z, ∑ y : X, (P_XZ xz).toReal * w (xz, y) * D xz.1 y
    have hfΔ_cont : Continuous fΔ := by unfold fΔ; fun_prop
    have hΔ_eq : ∀ W' : X × Z → PMF X,
        fΔ (fun xzy ↦ (W' xzy.1 xzy.2).toReal) = singleLetterDistortion P_XZ D W' :=
      fun _ ↦ (singleLetterDistortion_def _ _ _).symm
    have hlim := le_of_tendsto_of_tendsto ((hfΔ_cont.tendsto wLim).comp hφ_tendsto)
      (by simpa using (tendsto_const_nhds (x := Δ)).add hε_sub)
      (Eventually.of_forall fun m ↦ by dsimp [wSeq]; rw [hΔ_eq]; exact hWΔ (φ m))
    rwa [← hwLim_fn, hΔ_eq] at hlim
  · let fTV : ((X × Z) × X → ℝ) → ℝ := fun w ↦
      2⁻¹ * ∑ y : X, |(P_XZ.map Prod.fst y).toReal - ∑ xz : X × Z, (P_XZ xz).toReal * w (xz, y)|
    have hfTV_cont : Continuous fTV := by unfold fTV; fun_prop
    have hTV_eq : ∀ W' : X × Z → PMF X,
        fTV (fun xzy ↦ (W' xzy.1 xzy.2).toReal) =
          pmfTVDist (P_XZ.map Prod.fst) (singleLetterOutputPMF P_XZ W') := fun W' ↦ by
      dsimp only [fTV]
      rw [pmfTVDist_eq_half_sum_abs]
      congr 1; refine Finset.sum_congr rfl fun y _ ↦ ?_
      congr 2; rw [singleLetterOutputPMF_def, toReal_channelOutputPMF_apply]
    have hlim := le_of_tendsto_of_tendsto ((hfTV_cont.tendsto wLim).comp hφ_tendsto)
      (by simpa using (tendsto_const_nhds (x := «Π»)).add hε_sub)
      (Eventually.of_forall fun m ↦ by dsimp [wSeq]; rw [hTV_eq]; exact hWPi (φ m))
    rwa [← hwLim_fn, hTV_eq] at hlim

/-- **Theorem 3 (lines 320–325)**: under bounded distortion, the operational empirical
rate-distortion-perception function equals the informational conditional RDP function,
$R_{\mathrm{op}}^{(e)}(\Delta, \Pi) = R^{(e)}(\Delta, \Pi)$. -/
theorem operationalEmpiricalRDP_eq_infoEmpiricalRDP [Fintype X] [Fintype Z]
    (P_XZ : PMF (X × Z)) {D : X → X → ℝ} {dMax : ℝ} (hD : IsBoundedDistortion D dMax)
    (Δ «Π» : ℝ) :
    operationalEmpiricalRDP P_XZ D Δ «Π» = infoEmpiricalRDP P_XZ D Δ «Π» := by
  by_cases hne : ∃ W_Y : X × Z → PMF X,
      singleLetterDistortion P_XZ D W_Y ≤ Δ ∧
      pmfTVDist (P_XZ.map Prod.fst) (singleLetterOutputPMF P_XZ W_Y) ≤ «Π»
  · rcases hne with ⟨W₀, hΔ₀, hPi₀⟩
    have hop_ne : ∃ R R₀ : ℝ, IsAchievableEmpirical P_XZ D R R₀ Δ «Π» :=
      ⟨singleLetterCondMutualInfo P_XZ W₀ + 1, 0,
        hD.isAchievableEmpirical_of_mem_empiricalRegionGamma zero_lt_one
          ⟨W₀, le_rfl, le_rfl, hΔ₀, hPi₀⟩⟩
    exact le_antisymm
      (operationalEmpiricalRDP_le_infoEmpiricalRDP hD ⟨W₀, hΔ₀, hPi₀⟩)
      (infoEmpiricalRDP_le_operationalEmpiricalRDP P_XZ D hop_ne)
  · have hemp_info : {r : ℝ | ∃ W_Y : X × Z → PMF X,
        singleLetterDistortion P_XZ D W_Y ≤ Δ ∧
        pmfTVDist (P_XZ.map Prod.fst) (singleLetterOutputPMF P_XZ W_Y) ≤ «Π» ∧
        singleLetterCondMutualInfo P_XZ W_Y = r} = ∅ := by
      ext r; simp only [Set.mem_empty_iff_false, iff_false]
      rintro ⟨W_Y, hΔW, hPiW, _⟩
      exact hne ⟨W_Y, hΔW, hPiW⟩
    have hemp_op : {R : ℝ | ∃ R₀ : ℝ, IsAchievableEmpirical P_XZ D R R₀ Δ «Π»} = ∅ := by
      ext R; simp only [Set.mem_empty_iff_false, iff_false]
      rintro ⟨R₀, hach⟩
      exact hne (exists_feasible_infoEmpirical_of_isAchievableEmpirical hach)
    rw [operationalEmpiricalRDP_def, infoEmpiricalRDP_def, hemp_op, hemp_info]

/-- Infimum characterization of `infoEmpiricalRDP` over `empiricalRegion`. -/
theorem sInf_empiricalRegion_eq_infoEmpiricalRDP [Fintype X] [Fintype Z]
    (P_XZ : PMF (X × Z)) (D : X → X → ℝ) (Δ «Π» : ℝ) :
    sInf {R : ℝ | ∃ R₀ : ℝ, (R, R₀, Δ, «Π») ∈ empiricalRegion P_XZ D} =
      infoEmpiricalRDP P_XZ D Δ «Π» := by
  by_cases hne : ∃ W_Y : X × Z → PMF X,
      singleLetterDistortion P_XZ D W_Y ≤ Δ ∧
      pmfTVDist (P_XZ.map Prod.fst) (singleLetterOutputPMF P_XZ W_Y) ≤ «Π»
  · rcases hne with ⟨W₀, hΔ₀, hPi₀⟩
    refine le_antisymm ?_ ?_
    · rw [infoEmpiricalRDP_def]
      refine le_csInf ⟨singleLetterCondMutualInfo P_XZ W₀, W₀, hΔ₀, hPi₀, rfl⟩ ?_
      rintro _ ⟨W_Y, hΔW, hPiW, rfl⟩
      refine le_of_forall_pos_le_add fun γ hγ ↦ ?_
      have hmem : (singleLetterCondMutualInfo P_XZ W_Y + γ, (0 : ℝ), Δ, «Π») ∈
          empiricalRegion P_XZ D := by
        rw [empiricalRegion_def, Set.mem_iUnion₂]
        exact ⟨γ, hγ, W_Y, le_rfl, le_rfl, hΔW, hPiW⟩
      exact csInf_le ⟨0, fun _ ⟨R₀, hR₀⟩ ↦ by
          rw [empiricalRegion_def, Set.mem_iUnion₂] at hR₀
          rcases hR₀ with ⟨γ', hγ', W', _, hI', _, _⟩
          linarith [singleLetterCondMutualInfo_nonneg P_XZ W']⟩
        ⟨0, hmem⟩
    · refine le_csInf ⟨singleLetterCondMutualInfo P_XZ W₀ + 1, 0, by
          rw [empiricalRegion_def, Set.mem_iUnion₂]
          exact ⟨1, zero_lt_one, W₀, le_rfl, le_rfl, hΔ₀, hPi₀⟩⟩ ?_
      rintro R ⟨R₀, hmem⟩
      rw [empiricalRegion_def, Set.mem_iUnion₂] at hmem
      rcases hmem with ⟨γ, hγ, W_Y, _, hI_le, hΔ_le, hPi_le⟩
      have hle_inf : infoEmpiricalRDP P_XZ D Δ «Π» ≤ singleLetterCondMutualInfo P_XZ W_Y := by
        rw [infoEmpiricalRDP_def]
        exact csInf_le ⟨0, fun _ ⟨W, _, _, hr⟩ ↦ hr ▸ singleLetterCondMutualInfo_nonneg P_XZ W⟩
          ⟨W_Y, hΔ_le, hPi_le, rfl⟩
      linarith
  · have hemp1 : {R : ℝ | ∃ R₀ : ℝ, (R, R₀, Δ, «Π») ∈ empiricalRegion P_XZ D} = ∅ := by
      ext R; simp only [Set.mem_empty_iff_false, iff_false]
      rintro ⟨R₀, hmem⟩
      rw [empiricalRegion_def, Set.mem_iUnion₂] at hmem
      rcases hmem with ⟨_, _, W_Y, _, _, hΔ_le, hPi_le⟩
      exact hne ⟨W_Y, hΔ_le, hPi_le⟩
    have hemp2 : {r : ℝ | ∃ W_Y : X × Z → PMF X,
        singleLetterDistortion P_XZ D W_Y ≤ Δ ∧
        pmfTVDist (P_XZ.map Prod.fst) (singleLetterOutputPMF P_XZ W_Y) ≤ «Π» ∧
        singleLetterCondMutualInfo P_XZ W_Y = r} = ∅ := by
      ext r; simp only [Set.mem_empty_iff_false, iff_false]
      rintro ⟨W_Y, hΔW, hPiW, _⟩
      exact hne ⟨W_Y, hΔW, hPiW⟩
    rw [hemp1, infoEmpiricalRDP_def, hemp2]

/-- **Theorem 4 (achievability bound with $R_0 = \infty$, lines 328–335)**:
under bounded distortion, $R_{\mathrm{op}}^{(s)}(\Delta, \Pi) \le R^{(s)}(\Delta, \Pi)$ whenever
the strong informational constraint set is nonempty. -/
theorem operationalStrongRDP_le_infoStrongRDP [Fintype X] [Fintype Z]
    {P_XZ : PMF (X × Z)} {D : X → X → ℝ} {dMax Δ «Π» : ℝ}
    (hD : IsBoundedDistortion D dMax)
    (hne : ∃ W_Y : X × Z → PMF X,
      singleLetterDistortion P_XZ D W_Y ≤ Δ ∧
      asympProductTV (P_XZ.map Prod.fst) (singleLetterOutputPMF P_XZ W_Y) ≤ «Π») :
    operationalStrongRDP P_XZ D Δ «Π» ≤ infoStrongRDP P_XZ D Δ «Π» := by
  rw [infoStrongRDP_def]
  rcases hne with ⟨W₀, hΔ₀, hPi₀⟩
  have hX_pos : 0 < Fintype.card X := by
    rcases P_XZ.support_nonempty with ⟨⟨x₀, _⟩, _⟩
    exact Fintype.card_pos_iff.mpr ⟨x₀⟩
  let k : ℕ := Fintype.card X - 1
  have hk_card : Fintype.card X = k + 1 := (Nat.sub_add_cancel hX_pos).symm
  let eX : X ≃ Fin (k + 1) := Fintype.equivFinOfCardEq hk_card
  refine le_csInf ⟨singleLetterCondMutualInfo P_XZ W₀, W₀, hΔ₀, hPi₀, rfl⟩ ?_
  rintro _ ⟨W_Y, hΔW, hPiW, rfl⟩
  refine le_of_forall_pos_le_add fun γ hγ ↦ ?_
  let W_U : X × Z → PMF (Fin (k + 1)) := fun xz ↦ (W_Y xz).map eX
  let W_dec : Fin (k + 1) × Z → PMF X := fun uz ↦ PMF.pure (eX.symm uz.1)
  have hind : auxInducedChannel W_U W_dec = W_Y := by
    funext xz; rw [auxInducedChannel_def]; dsimp only [W_U, W_dec]
    rw [PMF.bind_map]; dsimp only [Function.comp_def]
    simp only [Equiv.symm_apply_apply, PMF.bind_pure]
  have hIU : singleLetterCondMutualInfo P_XZ W_U = singleLetterCondMutualInfo P_XZ W_Y :=
    singleLetterCondMutualInfo_map_equiv P_XZ W_Y eX
  let R₀ : ℝ := max 1 (auxOutputCondMutualInfo P_XZ W_U W_dec + γ)
  have hR₀_pos : 0 < R₀ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hmem : (singleLetterCondMutualInfo P_XZ W_Y + γ, R₀, Δ, «Π») ∈
      strongFullRegionGamma P_XZ D γ := by
    refine ⟨k, W_U, W_dec, hR₀_pos.le, by linarith, ?_, by rwa [hind], by rwa [hind]⟩
    have h1 : auxOutputCondMutualInfo P_XZ W_U W_dec + γ ≤ R₀ := le_max_right _ _
    have h2 : 0 ≤ singleLetterCondMutualInfo P_XZ W_Y := singleLetterCondMutualInfo_nonneg P_XZ W_Y
    linarith
  have hach : IsAchievableStrong P_XZ D (singleLetterCondMutualInfo P_XZ W_Y + γ) R₀ Δ «Π» :=
    hD.isAchievableStrong_of_mem_strongFullRegionGamma hγ hmem
  rw [operationalStrongRDP_def]
  exact csInf_le ⟨0, fun _ ⟨_, hR, _, _⟩ ↦ hR⟩ ⟨R₀, hach⟩

/-- Every operationally achievable strong-perception tuple with jointly i.i.d. $(Y^n, Z^n)$ is
operationally achievable under strong perception without the i.i.d. restriction, hence
$R_{\mathrm{op}}^{(s)}(\Delta, \Pi) \le R_{\mathrm{op}}^{(s),\mathrm{iid}}(\Delta, \Pi)$
whenever the i.i.d. operational constraint set is nonempty. -/
theorem operationalStrongRDP_le_operationalStrongIIDRDP [Fintype X]
    (P_XZ : PMF (X × Z)) (D : X → X → ℝ) {Δ «Π» : ℝ}
    (hne : ∃ R R₀ : ℝ, IsAchievableStrongIID P_XZ D R R₀ Δ «Π») :
    operationalStrongRDP P_XZ D Δ «Π» ≤ operationalStrongIIDRDP P_XZ D Δ «Π» := by
  rw [operationalStrongRDP_def, operationalStrongIIDRDP_def]
  rcases hne with ⟨R₀', R₀'', hach₀⟩
  exact csInf_le_csInf
    ⟨0, fun _ ⟨_, hR, _, _⟩ ↦ hR⟩
    ⟨R₀', R₀'', hach₀⟩
    (fun _ ⟨R₀, hach⟩ ↦ ⟨R₀, hach.isAchievableStrong⟩)

/-- **Theorem 4 (tightness under i.i.d. $(Y^n, Z^n)$, lines 330–335)**:
for $0 \le \Pi$, $R^{(s)}(\Delta, \Pi) \le R_{\mathrm{op}}^{(s),\mathrm{iid}}(\Delta, \Pi)$
whenever the i.i.d.-output operational constraint set is nonempty. -/
theorem infoStrongRDP_le_operationalStrongIIDRDP [Fintype X] [Fintype Z]
    (P_XZ : PMF (X × Z)) (D : X → X → ℝ) {Δ «Π» : ℝ} (hPi0 : 0 ≤ «Π»)
    (hne : ∃ R R₀ : ℝ, IsAchievableStrongIID P_XZ D R R₀ Δ «Π») :
    infoStrongRDP P_XZ D Δ «Π» ≤ operationalStrongIIDRDP P_XZ D Δ «Π» := by
  rw [operationalStrongIIDRDP_def]
  rcases hne with ⟨R₀', R₀'', hach₀⟩
  refine le_csInf ⟨R₀', R₀'', hach₀⟩ ?_
  rintro R ⟨R₀, hach⟩
  refine infoStrongRDP_le_of_tendsto P_XZ D hPi0 fun ε hε ↦ ?_
  have hcl := hach.mem_closure_strongFullRegion
  rw [Metric.mem_closure_iff] at hcl
  obtain ⟨t, ht_mem, hdist⟩ := hcl ε hε
  rw [strongFullRegion_def, Set.mem_iUnion₂] at ht_mem
  rcases ht_mem with ⟨γ, hγ, k, W_U, W_dec, _, hI_U, _, hΔ_le, hPi_le⟩
  have hdist' : |R - t.1| < ε ∧ |R₀ - t.2.1| < ε ∧ |Δ - t.2.2.1| < ε ∧ |«Π» - t.2.2.2| < ε := by
    simpa [Prod.dist_eq, Real.dist_eq, max_lt_iff] using hdist
  rcases hdist' with ⟨hR_near, _, hΔ_near, hPi_near⟩
  rw [abs_sub_lt_iff] at hR_near hΔ_near hPi_near
  let W_Y := auxInducedChannel W_U W_dec
  have hIY_le : singleLetterCondMutualInfo P_XZ W_Y ≤ singleLetterCondMutualInfo P_XZ W_U :=
    singleLetterCondMutualInfo_auxInducedChannel_le P_XZ W_U W_dec
  exact ⟨W_Y, by linarith, by linarith, by linarith⟩

/-- Infimum characterization of `infoStrongRDP` over `strongFullRegion` when $R_0 = \infty$. -/
theorem sInf_strongFullRegion_eq_infoStrongRDP [Fintype X] [Fintype Z]
    (P_XZ : PMF (X × Z)) (D : X → X → ℝ) (Δ «Π» : ℝ) :
    sInf {R : ℝ | ∃ R₀ : ℝ, (R, R₀, Δ, «Π») ∈ strongFullRegion P_XZ D} =
      infoStrongRDP P_XZ D Δ «Π» := by
  by_cases hne : ∃ W_Y : X × Z → PMF X,
      singleLetterDistortion P_XZ D W_Y ≤ Δ ∧
      asympProductTV (P_XZ.map Prod.fst) (singleLetterOutputPMF P_XZ W_Y) ≤ «Π»
  · rcases hne with ⟨W₀, hΔ₀, hPi₀⟩
    have hX_pos : 0 < Fintype.card X := by
      rcases P_XZ.support_nonempty with ⟨⟨x₀, _⟩, _⟩
      exact Fintype.card_pos_iff.mpr ⟨x₀⟩
    let k : ℕ := Fintype.card X - 1
    have hk_card : Fintype.card X = k + 1 := (Nat.sub_add_cancel hX_pos).symm
    let eX : X ≃ Fin (k + 1) := Fintype.equivFinOfCardEq hk_card
    let W_U₀ : X × Z → PMF (Fin (k + 1)) := fun xz ↦ (W₀ xz).map eX
    let W_dec₀ : Fin (k + 1) × Z → PMF X := fun uz ↦ PMF.pure (eX.symm uz.1)
    have hind₀ : auxInducedChannel W_U₀ W_dec₀ = W₀ := by
      funext xz; rw [auxInducedChannel_def]; dsimp only [W_U₀, W_dec₀]
      rw [PMF.bind_map]; dsimp only [Function.comp_def]
      simp only [Equiv.symm_apply_apply, PMF.bind_pure]
    let R₀_wit : ℝ := max 1 (auxOutputCondMutualInfo P_XZ W_U₀ W_dec₀ + 1)
    have hmem₀ : (singleLetterCondMutualInfo P_XZ W₀ + 1, R₀_wit, Δ, «Π») ∈
        strongFullRegion P_XZ D := by
      rw [strongFullRegion_def, Set.mem_iUnion₂]
      refine ⟨1, zero_lt_one, k, W_U₀, W_dec₀,
        (lt_of_lt_of_le zero_lt_one (le_max_left _ _)).le, ?_, ?_,
        by rwa [hind₀], by rwa [hind₀]⟩
      · rw [singleLetterCondMutualInfo_map_equiv]
      · have h1 : auxOutputCondMutualInfo P_XZ W_U₀ W_dec₀ + 1 ≤ R₀_wit := le_max_right _ _
        linarith [singleLetterCondMutualInfo_nonneg P_XZ W₀]
    refine le_antisymm ?_ ?_
    · rw [infoStrongRDP_def]
      refine le_csInf ⟨singleLetterCondMutualInfo P_XZ W₀, W₀, hΔ₀, hPi₀, rfl⟩ ?_
      rintro _ ⟨W_Y, hΔW, hPiW, rfl⟩
      refine le_of_forall_pos_le_add fun γ hγ ↦ ?_
      let W_U : X × Z → PMF (Fin (k + 1)) := fun xz ↦ (W_Y xz).map eX
      let W_dec : Fin (k + 1) × Z → PMF X := fun uz ↦ PMF.pure (eX.symm uz.1)
      have hind : auxInducedChannel W_U W_dec = W_Y := by
        funext xz; rw [auxInducedChannel_def]; dsimp only [W_U, W_dec]
        rw [PMF.bind_map]; dsimp only [Function.comp_def]
        simp only [Equiv.symm_apply_apply, PMF.bind_pure]
      let R₀ : ℝ := max 1 (auxOutputCondMutualInfo P_XZ W_U W_dec + γ)
      have hmem : (singleLetterCondMutualInfo P_XZ W_Y + γ, R₀, Δ, «Π») ∈
          strongFullRegion P_XZ D := by
        rw [strongFullRegion_def, Set.mem_iUnion₂]
        refine ⟨γ, hγ, k, W_U, W_dec,
          (lt_of_lt_of_le zero_lt_one (le_max_left _ _)).le, ?_, ?_,
          by rwa [hind], by rwa [hind]⟩
        · rw [singleLetterCondMutualInfo_map_equiv]
        · have h1 : auxOutputCondMutualInfo P_XZ W_U W_dec + γ ≤ R₀ := le_max_right _ _
          linarith [singleLetterCondMutualInfo_nonneg P_XZ W_Y]
      exact csInf_le ⟨0, fun _ ⟨R₀', hR₀'⟩ ↦ by
          rw [strongFullRegion_def, Set.mem_iUnion₂] at hR₀'
          rcases hR₀' with ⟨γ', hγ', k', W_U', _, _, hI', _, _, _⟩
          linarith [singleLetterCondMutualInfo_nonneg P_XZ W_U']⟩
        ⟨R₀, hmem⟩
    · refine le_csInf ⟨singleLetterCondMutualInfo P_XZ W₀ + 1, R₀_wit, hmem₀⟩ ?_
      rintro R ⟨R₀, hmem⟩
      rw [strongFullRegion_def, Set.mem_iUnion₂] at hmem
      rcases hmem with ⟨γ, hγ, k', W_U, W_dec, _, hI_le, _, hΔ_le, hPi_le⟩
      have hIY := singleLetterCondMutualInfo_auxInducedChannel_le P_XZ W_U W_dec
      have hle_inf : infoStrongRDP P_XZ D Δ «Π» ≤
          singleLetterCondMutualInfo P_XZ (auxInducedChannel W_U W_dec) := by
        rw [infoStrongRDP_def]
        exact csInf_le ⟨0, fun _ ⟨W, _, _, hr⟩ ↦ hr ▸ singleLetterCondMutualInfo_nonneg P_XZ W⟩
          ⟨auxInducedChannel W_U W_dec, hΔ_le, hPi_le, rfl⟩
      linarith
  · have hemp1 : {R : ℝ | ∃ R₀ : ℝ, (R, R₀, Δ, «Π») ∈ strongFullRegion P_XZ D} = ∅ := by
      ext R; simp only [Set.mem_empty_iff_false, iff_false]
      rintro ⟨R₀, hmem⟩
      rw [strongFullRegion_def, Set.mem_iUnion₂] at hmem
      rcases hmem with ⟨_, _, k', W_U, W_dec, _, _, _, hΔ_le, hPi_le⟩
      exact hne ⟨auxInducedChannel W_U W_dec, hΔ_le, hPi_le⟩
    have hemp2 : {r : ℝ | ∃ W_Y : X × Z → PMF X,
        singleLetterDistortion P_XZ D W_Y ≤ Δ ∧
        asympProductTV (P_XZ.map Prod.fst) (singleLetterOutputPMF P_XZ W_Y) ≤ «Π» ∧
        singleLetterCondMutualInfo P_XZ W_Y = r} = ∅ := by
      ext r; simp only [Set.mem_empty_iff_false, iff_false]
      rintro ⟨W_Y, hΔW, hPiW, _⟩
      exact hne ⟨W_Y, hΔW, hPiW⟩
    rw [hemp1, infoStrongRDP_def, hemp2]

end Theorems3And4

/-! ### Section VI Unconstrained Perception and Distortion Reductions -/

section UnconstrainedReductions
variable {X Z : Type*}

/-- **Section VI (`\label{sec:discussion}`, line 611)**: when $1 \le \Pi$, the empirical
perceptual constraint is inactive and $R^{(e)}(\Delta, \Pi) = R(\Delta)$. -/
theorem infoEmpiricalRDP_eq_condRateDistortion_of_one_le [Fintype X] [Fintype Z]
    (P_XZ : PMF (X × Z)) (D : X → X → ℝ) (Δ : ℝ) {«Π» : ℝ} (hPi : 1 ≤ «Π») :
    infoEmpiricalRDP P_XZ D Δ «Π» = condRateDistortion P_XZ D Δ := by
  rw [infoEmpiricalRDP_def, condRateDistortion_def]
  congr 1; ext r
  exact ⟨fun ⟨W, hΔ, _, hr⟩ ↦ ⟨W, hΔ, hr⟩,
    fun ⟨W, hΔ, hr⟩ ↦ ⟨W, hΔ, (pmfTVDist_le_one _ _).trans hPi, hr⟩⟩

/-- **Section VI (`\label{sec:discussion}`, line 611)**: when $1 \le \Pi$, the strong
perceptual constraint is inactive and $R^{(s)}(\Delta, \Pi) = R(\Delta)$. -/
theorem infoStrongRDP_eq_condRateDistortion_of_one_le [Fintype X] [Fintype Z]
    (P_XZ : PMF (X × Z)) (D : X → X → ℝ) (Δ : ℝ) {«Π» : ℝ} (hPi : 1 ≤ «Π») :
    infoStrongRDP P_XZ D Δ «Π» = condRateDistortion P_XZ D Δ := by
  rw [infoStrongRDP_def, condRateDistortion_def]
  congr 1; ext r
  exact ⟨fun ⟨W, hΔ, _, hr⟩ ↦ ⟨W, hΔ, hr⟩,
    fun ⟨W, hΔ, hr⟩ ↦ ⟨W, hΔ, (asympProductTV_le_one _ _).trans hPi, hr⟩⟩

/-- **Section VI (`\label{sec:discussion}`, line 611)**: whenever $f(\Delta) \le \Pi$, the
empirical perceptual constraint is inactive and $R^{(e)}(\Delta, \Pi) = R(\Delta)$. -/
theorem infoEmpiricalRDP_eq_condRateDistortion_of_perceptionThreshold_le [Fintype X] [Fintype Z]
    (P_XZ : PMF (X × Z)) (D : X → X → ℝ) (Δ : ℝ) {«Π» : ℝ}
    (hPi : perceptionThreshold P_XZ D Δ ≤ «Π») :
    infoEmpiricalRDP P_XZ D Δ «Π» = condRateDistortion P_XZ D Δ := by
  by_cases hne : ∃ W : X × Z → PMF X, singleLetterDistortion P_XZ D W ≤ Δ
  · by_cases hex : ∃ W₀ : X × Z → PMF X,
        singleLetterCondMutualInfo P_XZ W₀ ≤ condRateDistortion P_XZ D Δ ∧
        singleLetterDistortion P_XZ D W₀ ≤ Δ ∧
        singleLetterOutputPMF P_XZ W₀ = P_XZ.map Prod.fst
    · rcases hex with ⟨W₀, hI₀, hΔ₀, hout₀⟩
      have hf_nn : 0 ≤ perceptionThreshold P_XZ D Δ := by
        rw [perceptionThreshold_def, perceptionThresholdAux_def]
        exact le_csInf ⟨0, W₀, hI₀, hΔ₀, by rw [hout₀, asympProductTV_self]⟩
          fun _ ⟨W, _, _, hp⟩ ↦ hp ▸ (pmfTVDist_nonneg _ _).trans (pmfTVDist_le_asympProductTV _ _)
      have hPi₀ : pmfTVDist (P_XZ.map Prod.fst) (singleLetterOutputPMF P_XZ W₀) ≤ «Π» := by
        rw [hout₀, pmfTVDist_self]; exact hf_nn.trans hPi
      refine le_antisymm ?_ ?_
      · have hle : infoEmpiricalRDP P_XZ D Δ «Π» ≤ singleLetterCondMutualInfo P_XZ W₀ := by
          rw [infoEmpiricalRDP_def]
          exact csInf_le ⟨0, fun _ ⟨W, _, _, hr⟩ ↦ hr ▸ singleLetterCondMutualInfo_nonneg P_XZ W⟩
            ⟨W₀, hΔ₀, hPi₀, rfl⟩
        exact hle.trans hI₀
      · rw [condRateDistortion_def, infoEmpiricalRDP_def]
        exact csInf_le_csInf
          ⟨0, fun _ ⟨W, _, hr⟩ ↦ hr ▸ singleLetterCondMutualInfo_nonneg P_XZ W⟩
          ⟨singleLetterCondMutualInfo P_XZ W₀, W₀, hΔ₀, hPi₀, rfl⟩
          fun _ ⟨W, hΔW, _, hr⟩ ↦ ⟨W, hΔW, hr⟩
    · obtain ⟨W₁, hΔ₁, hI₁⟩ := exists_min_singleLetterCondMutualInfo P_XZ D hne
      have hf_ge_one : 1 ≤ perceptionThreshold P_XZ D Δ := by
        rw [perceptionThreshold_def, perceptionThresholdAux_def]
        refine le_csInf
          ⟨asympProductTV (P_XZ.map Prod.fst) (singleLetterOutputPMF P_XZ W₁),
            W₁, hI₁.le, hΔ₁, rfl⟩ ?_
        rintro _ ⟨W, hIW, hΔW, rfl⟩
        have hne_out : P_XZ.map Prod.fst ≠ singleLetterOutputPMF P_XZ W := fun heq ↦
          hex ⟨W, hIW, hΔW, heq.symm⟩
        rw [asympProductTV_eq_one_of_ne hne_out]
      exact infoEmpiricalRDP_eq_condRateDistortion_of_one_le P_XZ D Δ (hf_ge_one.trans hPi)
  · have hemp_emp : {r : ℝ | ∃ W_Y : X × Z → PMF X,
        singleLetterDistortion P_XZ D W_Y ≤ Δ ∧
        pmfTVDist (P_XZ.map Prod.fst) (singleLetterOutputPMF P_XZ W_Y) ≤ «Π» ∧
        singleLetterCondMutualInfo P_XZ W_Y = r} = ∅ := by
      ext r; simp only [Set.mem_empty_iff_false, iff_false]
      rintro ⟨W, hΔW, _, _⟩; exact hne ⟨W, hΔW⟩
    have hemp_rd : {r : ℝ | ∃ W_Y : X × Z → PMF X,
        singleLetterDistortion P_XZ D W_Y ≤ Δ ∧
        singleLetterCondMutualInfo P_XZ W_Y = r} = ∅ := by
      ext r; simp only [Set.mem_empty_iff_false, iff_false]
      rintro ⟨W, hΔW, _⟩; exact hne ⟨W, hΔW⟩
    rw [infoEmpiricalRDP_def, condRateDistortion_def, hemp_emp, hemp_rd]

/-- **Section VI (`\label{sec:discussion}`, line 611)**: whenever $f(\Delta) \le \Pi$, the
strong perceptual constraint is inactive and $R^{(s)}(\Delta, \Pi) = R(\Delta)$. -/
theorem infoStrongRDP_eq_condRateDistortion_of_perceptionThreshold_le [Fintype X] [Fintype Z]
    (P_XZ : PMF (X × Z)) (D : X → X → ℝ) (Δ : ℝ) {«Π» : ℝ}
    (hPi : perceptionThreshold P_XZ D Δ ≤ «Π») :
    infoStrongRDP P_XZ D Δ «Π» = condRateDistortion P_XZ D Δ := by
  by_cases hne : ∃ W : X × Z → PMF X, singleLetterDistortion P_XZ D W ≤ Δ
  · by_cases hex : ∃ W₀ : X × Z → PMF X,
        singleLetterCondMutualInfo P_XZ W₀ ≤ condRateDistortion P_XZ D Δ ∧
        singleLetterDistortion P_XZ D W₀ ≤ Δ ∧
        singleLetterOutputPMF P_XZ W₀ = P_XZ.map Prod.fst
    · rcases hex with ⟨W₀, hI₀, hΔ₀, hout₀⟩
      have hf_nn : 0 ≤ perceptionThreshold P_XZ D Δ := by
        rw [perceptionThreshold_def, perceptionThresholdAux_def]
        exact le_csInf ⟨0, W₀, hI₀, hΔ₀, by rw [hout₀, asympProductTV_self]⟩
          fun _ ⟨W, _, _, hp⟩ ↦ hp ▸ (pmfTVDist_nonneg _ _).trans (pmfTVDist_le_asympProductTV _ _)
      have hPi₀ : asympProductTV (P_XZ.map Prod.fst) (singleLetterOutputPMF P_XZ W₀) ≤ «Π» := by
        rw [hout₀, asympProductTV_self]; exact hf_nn.trans hPi
      refine le_antisymm ?_ ?_
      · have hle : infoStrongRDP P_XZ D Δ «Π» ≤ singleLetterCondMutualInfo P_XZ W₀ := by
          rw [infoStrongRDP_def]
          exact csInf_le ⟨0, fun _ ⟨W, _, _, hr⟩ ↦ hr ▸ singleLetterCondMutualInfo_nonneg P_XZ W⟩
            ⟨W₀, hΔ₀, hPi₀, rfl⟩
        exact hle.trans hI₀
      · rw [condRateDistortion_def, infoStrongRDP_def]
        exact csInf_le_csInf
          ⟨0, fun _ ⟨W, _, hr⟩ ↦ hr ▸ singleLetterCondMutualInfo_nonneg P_XZ W⟩
          ⟨singleLetterCondMutualInfo P_XZ W₀, W₀, hΔ₀, hPi₀, rfl⟩
          fun _ ⟨W, hΔW, _, hr⟩ ↦ ⟨W, hΔW, hr⟩
    · obtain ⟨W₁, hΔ₁, hI₁⟩ := exists_min_singleLetterCondMutualInfo P_XZ D hne
      have hf_ge_one : 1 ≤ perceptionThreshold P_XZ D Δ := by
        rw [perceptionThreshold_def, perceptionThresholdAux_def]
        refine le_csInf
          ⟨asympProductTV (P_XZ.map Prod.fst) (singleLetterOutputPMF P_XZ W₁),
            W₁, hI₁.le, hΔ₁, rfl⟩ ?_
        rintro _ ⟨W, hIW, hΔW, rfl⟩
        have hne_out : P_XZ.map Prod.fst ≠ singleLetterOutputPMF P_XZ W := fun heq ↦
          hex ⟨W, hIW, hΔW, heq.symm⟩
        rw [asympProductTV_eq_one_of_ne hne_out]
      exact infoStrongRDP_eq_condRateDistortion_of_one_le P_XZ D Δ (hf_ge_one.trans hPi)
  · have hemp_str : {r : ℝ | ∃ W_Y : X × Z → PMF X,
        singleLetterDistortion P_XZ D W_Y ≤ Δ ∧
        asympProductTV (P_XZ.map Prod.fst) (singleLetterOutputPMF P_XZ W_Y) ≤ «Π» ∧
        singleLetterCondMutualInfo P_XZ W_Y = r} = ∅ := by
      ext r; simp only [Set.mem_empty_iff_false, iff_false]
      rintro ⟨W, hΔW, _, _⟩; exact hne ⟨W, hΔW⟩
    have hemp_rd : {r : ℝ | ∃ W_Y : X × Z → PMF X,
        singleLetterDistortion P_XZ D W_Y ≤ Δ ∧
        singleLetterCondMutualInfo P_XZ W_Y = r} = ∅ := by
      ext r; simp only [Set.mem_empty_iff_false, iff_false]
      rintro ⟨W, hΔW, _⟩; exact hne ⟨W, hΔW⟩
    rw [infoStrongRDP_def, condRateDistortion_def, hemp_str, hemp_rd]

private lemma singleLetterOutputPMF_const (P_XZ : PMF (X × Z)) (Q : PMF X) :
    singleLetterOutputPMF P_XZ (fun _ ↦ Q) = Q := by
  rw [singleLetterOutputPMF_def, channelOutputPMF_def, PMF.bind_const]

private lemma toMeasure_real_eq_sum {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (p : PMF α) (S : Set α) :
    p.toMeasure.real S = ∑ ω : α, S.indicator (fun ω ↦ (p ω).toReal) ω := by
  rw [Measure.real, PMF.toMeasure_apply_fintype,
    ENNReal.toReal_sum fun ω _ ↦ by
      by_cases hω : ω ∈ S <;> simp [Set.indicator, hω, p.apply_ne_top]]
  exact Finset.sum_congr rfl fun ω _ ↦ by by_cases hω : ω ∈ S <;> simp [Set.indicator, hω]

private lemma singleLetterCondMutualInfo_eq_zero_iff [Fintype X] [Fintype Z]
    (P_XZ : PMF (X × Z)) (W : X × Z → PMF X) :
    singleLetterCondMutualInfo P_XZ W = 0 ↔
      ∀ (x y : X) (z : Z),
        (P_XZ (x, z)).toReal * (W (x, z) y).toReal * ((P_XZ.map Prod.snd) z).toReal =
          (P_XZ (x, z)).toReal *
            (∑ x' : X, (P_XZ (x', z)).toReal * (W (x', z) y).toReal) := by
  classical
  let _ : MeasurableSpace X := ⊤
  let _ : MeasurableSpace Z := ⊤
  have _ : MeasurableSingletonClass X := ⟨fun _ ↦ trivial⟩
  have _ : MeasurableSingletonClass Z := ⟨fun _ ↦ trivial⟩
  set J := channelJointPMF P_XZ W
  have hX : AEMeasurable (fun ω : (X × Z) × X ↦ ω.1.1) J.toMeasure :=
    Measurable.of_discrete.aemeasurable
  have hY : AEMeasurable (fun ω : (X × Z) × X ↦ ω.2) J.toMeasure :=
    Measurable.of_discrete.aemeasurable
  have hZ : AEMeasurable (fun ω : (X × Z) × X ↦ ω.1.2) J.toMeasure :=
    Measurable.of_discrete.aemeasurable
  have hdiv : singleLetterCondMutualInfo P_XZ W = 0 ↔
      condMutualInfoRVReal (fun ω : (X × Z) × X ↦ ω.1.1)
        (fun ω : (X × Z) × X ↦ ω.2) (fun ω : (X × Z) × X ↦ ω.1.2) J.toMeasure = 0 := by
    rw [singleLetterCondMutualInfo_eq_condMutualInfoRVReal_div_log_two, div_eq_zero_iff]
    exact ⟨fun h ↦ h.resolve_right (ne_of_gt (Real.log_pos (by norm_num))), Or.inl⟩
  rw [hdiv, condMutualInfoRVReal_eq_zero_iff hX hY hZ]
  refine forall₃_congr fun x y z ↦ ?_
  have hp_all : J.toMeasure.real
      ((fun ω : (X × Z) × X ↦ ω.1.1) ⁻¹' {x} ∩
        ((fun ω ↦ ω.2) ⁻¹' {y} ∩ (fun ω ↦ ω.1.2) ⁻¹' {z})) =
      (P_XZ (x, z)).toReal * (W (x, z) y).toReal := by
    rw [toMeasure_real_eq_sum, Finset.sum_eq_single ((x, z), y)]
    · simp [Set.indicator, J, channelJointPMF_apply, ENNReal.toReal_mul]
    · rintro ⟨⟨a, b⟩, c⟩ _ hne
      have hnot : ((a, b), c) ∉
          ((fun ω : (X × Z) × X ↦ ω.1.1) ⁻¹' {x} ∩
            ((fun ω ↦ ω.2) ⁻¹' {y} ∩ (fun ω ↦ ω.1.2) ⁻¹' {z})) := by
        rintro ⟨rfl, rfl, rfl⟩; exact hne rfl
      simp [Set.indicator, hnot]
    · intro h; exact False.elim (h (Finset.mem_univ _))
  have hp_xz : J.toMeasure.real
      ((fun ω : (X × Z) × X ↦ ω.1.1) ⁻¹' {x} ∩ (fun ω ↦ ω.1.2) ⁻¹' {z}) =
      (P_XZ (x, z)).toReal := by
    rw [toMeasure_real_eq_sum, Fintype.sum_prod_type, Finset.sum_eq_single (x, z)]
    · have hrow : ∀ c : X,
          (((fun ω : (X × Z) × X ↦ ω.1.1) ⁻¹' {x} ∩ (fun ω ↦ ω.1.2) ⁻¹' {z}).indicator
            (fun ω ↦ (J ω).toReal) ((x, z), c)) =
            (P_XZ (x, z)).toReal * (W (x, z) c).toReal := fun c ↦ by
        simp [Set.indicator, J, channelJointPMF_apply, ENNReal.toReal_mul]
      simp_rw [hrow, ← Finset.mul_sum]
      rw [(W (x, z)).sum_toReal_eq_one, mul_one]
    · rintro ⟨a, b⟩ _ hne
      refine Finset.sum_eq_zero fun c _ ↦ ?_
      have hnot : ((a, b), c) ∉
          ((fun ω : (X × Z) × X ↦ ω.1.1) ⁻¹' {x} ∩ (fun ω ↦ ω.1.2) ⁻¹' {z}) := by
        rintro ⟨rfl, rfl⟩; exact hne rfl
      simp [Set.indicator, hnot]
    · intro h; exact False.elim (h (Finset.mem_univ _))
  have hp_yz : J.toMeasure.real
      ((fun ω : (X × Z) × X ↦ ω.2) ⁻¹' {y} ∩ (fun ω ↦ ω.1.2) ⁻¹' {z}) =
      ∑ x' : X, (P_XZ (x', z)).toReal * (W (x', z) y).toReal := by
    rw [toMeasure_real_eq_sum, Fintype.sum_prod_type, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x' _ ↦ ?_
    rw [Finset.sum_eq_single z]
    · rw [Finset.sum_eq_single y]
      · simp [Set.indicator, J, channelJointPMF_apply, ENNReal.toReal_mul]
      · intro c _ hc
        have hnot : ((x', z), c) ∉
            ((fun ω : (X × Z) × X ↦ ω.2) ⁻¹' {y} ∩ (fun ω ↦ ω.1.2) ⁻¹' {z}) :=
          fun h ↦ hc h.1
        simp [Set.indicator, hnot]
      · intro hy; exact False.elim (hy (Finset.mem_univ y))
    · intro b _ hb
      refine Finset.sum_eq_zero fun c _ ↦ ?_
      have hnot : ((x', b), c) ∉
          ((fun ω : (X × Z) × X ↦ ω.2) ⁻¹' {y} ∩ (fun ω ↦ ω.1.2) ⁻¹' {z}) :=
        fun h ↦ hb h.2
      simp [Set.indicator, hnot]
    · intro hz; exact False.elim (hz (Finset.mem_univ z))
  have hp_z : J.toMeasure.real ((fun ω : (X × Z) × X ↦ ω.1.2) ⁻¹' {z}) =
      ((P_XZ.map Prod.snd) z).toReal := by
    rw [toMeasure_real_eq_sum, Fintype.sum_prod_type, Fintype.sum_prod_type]
    have hrow : ∀ x' : X,
        (∑ b : Z, ∑ c : X,
          ((fun ω : (X × Z) × X ↦ ω.1.2) ⁻¹' {z}).indicator (fun ω ↦ (J ω).toReal)
            ((x', b), c)) = (P_XZ (x', z)).toReal := fun x' ↦ by
      rw [Finset.sum_eq_single z]
      · have hc : ∀ c : X,
            (((fun ω : (X × Z) × X ↦ ω.1.2) ⁻¹' {z}).indicator (fun ω ↦ (J ω).toReal)
              ((x', z), c)) = (P_XZ (x', z)).toReal * (W (x', z) c).toReal := fun c ↦ by
          simp [Set.indicator, J, channelJointPMF_apply, ENNReal.toReal_mul]
        simp_rw [hc, ← Finset.mul_sum]
        rw [(W (x', z)).sum_toReal_eq_one, mul_one]
      · intro b _ hb
        refine Finset.sum_eq_zero fun c _ ↦ ?_
        have hnot : ((x', b), c) ∉ ((fun ω : (X × Z) × X ↦ ω.1.2) ⁻¹' {z}) := fun h ↦ hb h
        simp [Set.indicator, hnot]
      · intro hz; exact False.elim (hz (Finset.mem_univ z))
    simp_rw [hrow]
    rw [PMF.map_snd_apply_fintype, ENNReal.toReal_sum fun x' _ ↦ P_XZ.apply_ne_top (x', z)]
  rw [hp_all, hp_xz, hp_yz, hp_z]

private lemma singleLetterCondMutualInfo_const [Fintype X] [Fintype Z]
    (P_XZ : PMF (X × Z)) (Q : PMF X) :
    singleLetterCondMutualInfo P_XZ (fun _ ↦ Q) = 0 := by
  rw [singleLetterCondMutualInfo_eq_zero_iff]
  intro x y z
  rw [← Finset.sum_mul, PMF.map_snd_apply_fintype,
    ENNReal.toReal_sum fun x' _ ↦ P_XZ.apply_ne_top (x', z)]
  ring

/-- **Section VI (`\label{sec:discussion}`, line 614)**: when distortion is unconstrained
($d_{\max} \le \Delta$), the conditional rate-distortion function vanishes: $R(\Delta) = 0$. -/
theorem condRateDistortion_eq_zero_of_unconstrained_distortion [Fintype X] [Fintype Z]
    (P_XZ : PMF (X × Z)) {D : X → X → ℝ} {dMax Δ : ℝ}
    (hD : IsBoundedDistortion D dMax) (hΔ : dMax ≤ Δ) :
    condRateDistortion P_XZ D Δ = 0 := by
  let W_ind : X × Z → PMF X := fun _ ↦ P_XZ.map Prod.fst
  rw [condRateDistortion_def]
  refine le_antisymm
    (csInf_le ⟨0, fun _ ⟨W, _, hr⟩ ↦ hr ▸ singleLetterCondMutualInfo_nonneg P_XZ W⟩
      ⟨W_ind, (hD.singleLetterDistortion_le P_XZ W_ind).trans hΔ,
        singleLetterCondMutualInfo_const P_XZ _⟩)
    (le_csInf ⟨0, W_ind, (hD.singleLetterDistortion_le P_XZ W_ind).trans hΔ,
      singleLetterCondMutualInfo_const P_XZ _⟩
      fun _ ⟨W, _, hr⟩ ↦ hr ▸ singleLetterCondMutualInfo_nonneg P_XZ W)

/-- **Section VI (`\label{sec:discussion}`, line 614)**: when distortion is unconstrained
($d_{\max} \le \Delta$) and $0 \le \Pi$, $R^{(e)}(\Delta, \Pi) = 0$. -/
theorem infoEmpiricalRDP_eq_zero_of_unconstrained_distortion [Fintype X] [Fintype Z]
    (P_XZ : PMF (X × Z)) {D : X → X → ℝ} {dMax Δ «Π» : ℝ}
    (hD : IsBoundedDistortion D dMax) (hΔ : dMax ≤ Δ) (hPi : 0 ≤ «Π») :
    infoEmpiricalRDP P_XZ D Δ «Π» = 0 := by
  let W_ind : X × Z → PMF X := fun _ ↦ P_XZ.map Prod.fst
  have hPi_ind : pmfTVDist (P_XZ.map Prod.fst) (singleLetterOutputPMF P_XZ W_ind) ≤ «Π» := by
    rw [singleLetterOutputPMF_const, pmfTVDist_self]; exact hPi
  rw [infoEmpiricalRDP_def]
  refine le_antisymm
    (csInf_le ⟨0, fun _ ⟨W, _, _, hr⟩ ↦ hr ▸ singleLetterCondMutualInfo_nonneg P_XZ W⟩
      ⟨W_ind, (hD.singleLetterDistortion_le P_XZ W_ind).trans hΔ, hPi_ind,
        singleLetterCondMutualInfo_const P_XZ _⟩)
    (le_csInf ⟨0, W_ind, (hD.singleLetterDistortion_le P_XZ W_ind).trans hΔ, hPi_ind,
      singleLetterCondMutualInfo_const P_XZ _⟩
      fun _ ⟨W, _, _, hr⟩ ↦ hr ▸ singleLetterCondMutualInfo_nonneg P_XZ W)

/-- **Section VI (`\label{sec:discussion}`, line 614)**: when distortion is unconstrained
($d_{\max} \le \Delta$) and $0 \le \Pi$, $R^{(s)}(\Delta, \Pi) = 0$. -/
theorem infoStrongRDP_eq_zero_of_unconstrained_distortion [Fintype X] [Fintype Z]
    (P_XZ : PMF (X × Z)) {D : X → X → ℝ} {dMax Δ «Π» : ℝ}
    (hD : IsBoundedDistortion D dMax) (hΔ : dMax ≤ Δ) (hPi : 0 ≤ «Π») :
    infoStrongRDP P_XZ D Δ «Π» = 0 := by
  let W_ind : X × Z → PMF X := fun _ ↦ P_XZ.map Prod.fst
  have hPi_ind : asympProductTV (P_XZ.map Prod.fst) (singleLetterOutputPMF P_XZ W_ind) ≤ «Π» := by
    rw [singleLetterOutputPMF_const, asympProductTV_self]; exact hPi
  rw [infoStrongRDP_def]
  refine le_antisymm
    (csInf_le ⟨0, fun _ ⟨W, _, _, hr⟩ ↦ hr ▸ singleLetterCondMutualInfo_nonneg P_XZ W⟩
      ⟨W_ind, (hD.singleLetterDistortion_le P_XZ W_ind).trans hΔ, hPi_ind,
        singleLetterCondMutualInfo_const P_XZ _⟩)
    (le_csInf ⟨0, W_ind, (hD.singleLetterDistortion_le P_XZ W_ind).trans hΔ, hPi_ind,
      singleLetterCondMutualInfo_const P_XZ _⟩
      fun _ ⟨W, _, _, hr⟩ ↦ hr ▸ singleLetterCondMutualInfo_nonneg P_XZ W)

/-- **Strict rate-distortion-perception trade-off witness on `Bool × Unit`**: for
$X \sim \mathrm{Bern}(1/4)$ with Hamming distortion and $\Delta = 1/4$, unconstrained perception
($\Pi = 1$) achieves zero rate $R^{(e)}(1/4, 1) = R^{(s)}(1/4, 1) = 0$, whereas perfect
perception ($\Pi = 0$) requires strictly positive rate $0 < R^{(e)}(1/4, 0) \le R^{(s)}(1/4, 0)$. -/
theorem exists_bool_infoRDP_strict_tradeoff :
    ∃ (P_XZ : PMF (Bool × Unit)) (D : Bool → Bool → ℝ),
      IsBoundedDistortion D 1 ∧
      infoEmpiricalRDP P_XZ D (1 / 4) 1 = 0 ∧
      infoStrongRDP P_XZ D (1 / 4) 1 = 0 ∧
      0 < infoEmpiricalRDP P_XZ D (1 / 4) 0 ∧
      infoEmpiricalRDP P_XZ D (1 / 4) 0 ≤ infoStrongRDP P_XZ D (1 / 4) 0 := by
  let pX : PMF Bool :=
    PMF.ofFintype
      (fun b : Bool ↦ if b then ENNReal.ofReal (1 / 4) else ENNReal.ofReal (3 / 4)) (by
        rw [Fintype.sum_bool]
        simp only [↓reduceIte, Bool.false_eq_true]
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        norm_num)
  let P_XZ : PMF (Bool × Unit) := pX.map (fun b ↦ (b, ()))
  let D : Bool → Bool → ℝ := fun x y ↦ if x = y then 0 else 1
  have hD : IsBoundedDistortion D 1 :=
    ⟨fun x y ↦ by dsimp [D]; split_ifs <;> norm_num,
      fun x y ↦ by dsimp [D]; split_ifs <;> norm_num⟩
  have hP_true : (P_XZ (true, ())).toReal = 1 / 4 := by
    dsimp [P_XZ, pX]
    rw [PMF.map_apply, tsum_eq_single true]
    · simp
    · intro b hb; simp [hb]
  have hP_false : (P_XZ (false, ())).toReal = 3 / 4 := by
    dsimp [P_XZ, pX]
    rw [PMF.map_apply, tsum_eq_single false]
    · simp [ENNReal.toReal_ofReal (by positivity : (0 : ℝ) ≤ 3 / 4)]
    · intro b hb; simp [hb]
  have hW_const_dist : singleLetterDistortion P_XZ D (fun _ ↦ PMF.pure false) ≤ 1 / 4 := by
    rw [singleLetterDistortion_def, Fintype.sum_prod_type]
    simp only [Fintype.sum_unique, Fintype.sum_bool, PMF.pure_apply]
    dsimp [D]
    rw [hP_true, hP_false]
    norm_num
  have hRD_zero : condRateDistortion P_XZ D (1 / 4) = 0 := by
    rw [condRateDistortion_def]
    refine le_antisymm
      (csInf_le ⟨0, fun _ ⟨W, _, hr⟩ ↦ hr ▸ singleLetterCondMutualInfo_nonneg P_XZ W⟩
        ⟨fun _ ↦ PMF.pure false, hW_const_dist, singleLetterCondMutualInfo_const P_XZ _⟩)
      (le_csInf ⟨0, fun _ ↦ PMF.pure false, hW_const_dist, singleLetterCondMutualInfo_const P_XZ _⟩
        fun _ ⟨W, _, hr⟩ ↦ hr ▸ singleLetterCondMutualInfo_nonneg P_XZ W)
  have hEmp1 : infoEmpiricalRDP P_XZ D (1 / 4) 1 = 0 := by
    rw [infoEmpiricalRDP_eq_condRateDistortion_of_one_le P_XZ D (1 / 4) le_rfl, hRD_zero]
  have hStr1 : infoStrongRDP P_XZ D (1 / 4) 1 = 0 := by
    rw [infoStrongRDP_eq_condRateDistortion_of_one_le P_XZ D (1 / 4) le_rfl, hRD_zero]
  have hout_id : singleLetterOutputPMF P_XZ (fun xz : Bool × Unit ↦ PMF.pure xz.1) =
      P_XZ.map Prod.fst := by
    ext b
    rw [singleLetterOutputPMF_def, channelOutputPMF_def, PMF.bind_apply, PMF.map_apply]
    refine tsum_congr fun xz ↦ ?_
    by_cases h : b = xz.1 <;> simp [h]
  have hId_dist : singleLetterDistortion P_XZ D (fun xz ↦ PMF.pure xz.1) ≤ 1 / 4 := by
    rw [singleLetterDistortion_def, Fintype.sum_prod_type]
    simp only [Fintype.sum_unique, Fintype.sum_bool, PMF.pure_apply]
    dsimp [D]
    norm_num
  have hId_tv : pmfTVDist (P_XZ.map Prod.fst)
      (singleLetterOutputPMF P_XZ (fun xz : Bool × Unit ↦ PMF.pure xz.1)) ≤ 0 := by
    rw [hout_id, pmfTVDist_self]
  have hEmp0_nn : 0 ≤ infoEmpiricalRDP P_XZ D (1 / 4) 0 := by
    rw [infoEmpiricalRDP_def]
    exact le_csInf ⟨singleLetterCondMutualInfo P_XZ (fun xz ↦ PMF.pure xz.1),
      fun xz ↦ PMF.pure xz.1, hId_dist, hId_tv, rfl⟩
      fun _ ⟨W, _, _, hr⟩ ↦ hr ▸ singleLetterCondMutualInfo_nonneg P_XZ W
  have hEmp0_pos : 0 < infoEmpiricalRDP P_XZ D (1 / 4) 0 := by
    by_contra hle; push Not at hle
    have heq0 : infoEmpiricalRDP P_XZ D (1 / 4) 0 = 0 := le_antisymm hle hEmp0_nn
    obtain ⟨W₀, hΔ₀, hPi₀, hI₀⟩ := exists_min_infoEmpiricalRDP P_XZ D
      ⟨fun xz ↦ PMF.pure xz.1, hId_dist, hId_tv⟩
    rw [heq0, singleLetterCondMutualInfo_eq_zero_iff] at hI₀
    have hout₀ : singleLetterOutputPMF P_XZ W₀ = P_XZ.map Prod.fst :=
      (pmfTVDist_eq_zero_iff.mp (le_antisymm hPi₀ (pmfTVDist_nonneg _ _))).symm
    have hp_z1 : ((P_XZ.map Prod.snd) ()).toReal = 1 := by
      have h1 := (P_XZ.map Prod.snd).sum_toReal_eq_one
      rwa [Fintype.sum_unique] at h1
    have hfact : ∀ x y : Bool,
        (P_XZ (x, ())).toReal * (W₀ (x, ()) y).toReal =
          ((P_XZ.map Prod.fst) x).toReal * ((P_XZ.map Prod.fst) y).toReal := fun x y ↦ by
      have hc := hI₀ x y ()
      rw [hp_z1, mul_one] at hc
      have hout_y := congrArg (fun q : PMF Bool ↦ (q y).toReal) hout₀
      rw [singleLetterOutputPMF_def, toReal_channelOutputPMF_apply,
        Fintype.sum_prod_type] at hout_y
      simp only [Fintype.sum_unique] at hout_y
      have hpx : (P_XZ (x, ())).toReal = ((P_XZ.map Prod.fst) x).toReal := by
        rw [PMF.map_fst_apply_fintype, Fintype.sum_unique]
      rw [hc, hpx, hout_y]
    have hpx_t : ((P_XZ.map Prod.fst) true).toReal = 1 / 4 := by
      rw [PMF.map_fst_apply_fintype, Fintype.sum_unique]; exact hP_true
    have hpx_f : ((P_XZ.map Prod.fst) false).toReal = 3 / 4 := by
      rw [PMF.map_fst_apply_fintype, Fintype.sum_unique]; exact hP_false
    rw [singleLetterDistortion_def, Fintype.sum_prod_type] at hΔ₀
    simp only [Fintype.sum_unique, Fintype.sum_bool] at hΔ₀
    rw [hfact true true, hfact true false, hfact false true, hfact false false,
      hpx_t, hpx_f] at hΔ₀
    dsimp [D] at hΔ₀
    norm_num at hΔ₀
  have hEmp_le_Str : infoEmpiricalRDP P_XZ D (1 / 4) 0 ≤ infoStrongRDP P_XZ D (1 / 4) 0 := by
    rw [infoEmpiricalRDP_def, infoStrongRDP_def]
    refine le_csInf ⟨singleLetterCondMutualInfo P_XZ (fun xz ↦ PMF.pure xz.1),
      fun xz ↦ PMF.pure xz.1, hId_dist, ?_, rfl⟩ ?_
    · rw [hout_id, asympProductTV_self]
    · rintro _ ⟨W, hΔW, hPiW, rfl⟩
      exact csInf_le ⟨0, fun _ ⟨W', _, _, hr⟩ ↦ hr ▸ singleLetterCondMutualInfo_nonneg P_XZ W'⟩
        ⟨W, hΔW, (pmfTVDist_le_asympProductTV _ _).trans hPiW, rfl⟩
  exact ⟨P_XZ, D, hD, hEmp1, hStr1, hEmp0_pos, hEmp_le_Str⟩

end UnconstrainedReductions

end Papers.arxiv_2305_09318
end
