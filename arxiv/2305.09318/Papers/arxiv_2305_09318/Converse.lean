module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xueyan Niu, Deniz Gündüz, Bo Bai, Wei Han,
   "Conditional Rate-Distortion-Perception Trade-Off", arXiv:2305.09318 (v2),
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
# Section V Converse Theorem (Theorem 2.2), Operational-Informational RDP Equalities
# (Theorems 2.3–2.4), and Section VI Unconstrained Reductions

Formalization of Theorem 2.2 (Section V, lines 296–299 & 538–604),
Theorems 2.3 & 2.4 (Section II, lines 320–335), Section VI unconstrained
distortion and perception reductions (lines 609–621), and concrete non-vacuity and
strict trade-off witnesses from Niu–Gündüz–Bai–Han (`arXiv:2305.09318v2`).

## Main declarations

- `Papers.arxiv_2305_09318.IsAchievableEmpirical.mem_closure_empiricalRegion`:
  Theorem 2.2 for empirical perception.
- `Papers.arxiv_2305_09318.IsAchievableStrongIID.mem_closure_strongFullRegion`,
  `Papers.arxiv_2305_09318.IsAchievableStrongIID.mem_closure_strongRegion`:
  Theorem 2.2 for strong perception under i.i.d. $(Y^n, Z^n)$.
- `Papers.arxiv_2305_09318.operationalEmpiricalRDP_le_infoEmpiricalRDP`,
  `Papers.arxiv_2305_09318.infoEmpiricalRDP_le_operationalEmpiricalRDP`,
  `Papers.arxiv_2305_09318.operationalEmpiricalRDP_eq_infoEmpiricalRDP`,
  `Papers.arxiv_2305_09318.sInf_empiricalRegion_eq_infoEmpiricalRDP`:
  Theorem 2.3 (empirical characterization).
- `Papers.arxiv_2305_09318.operationalStrongRDP_le_infoStrongRDP`,
  `Papers.arxiv_2305_09318.operationalStrongRDP_le_operationalStrongIIDRDP`,
  `Papers.arxiv_2305_09318.infoStrongRDP_le_operationalStrongIIDRDP`,
  `Papers.arxiv_2305_09318.sInf_strongFullRegion_eq_infoStrongRDP`:
  Theorem 2.4 (strong characterization with $R_0 = \infty$).
- `Papers.arxiv_2305_09318.infoEmpiricalRDP_eq_condRateDistortion_of_one_le`,
  `Papers.arxiv_2305_09318.infoStrongRDP_eq_condRateDistortion_of_one_le`,
  `Papers.arxiv_2305_09318.infoEmpiricalRDP_eq_condRateDistortion_of_perceptionThreshold_le`,
  `Papers.arxiv_2305_09318.infoStrongRDP_eq_condRateDistortion_of_perceptionThreshold_le`,
  `Papers.arxiv_2305_09318.condRateDistortion_eq_zero_of_unconstrained_distortion`,
  `Papers.arxiv_2305_09318.infoEmpiricalRDP_eq_zero_of_unconstrained_distortion`,
  `Papers.arxiv_2305_09318.infoStrongRDP_eq_zero_of_unconstrained_distortion`,
  `Papers.arxiv_2305_09318.exists_bool_infoRDP_strict_tradeoff`,
  `Papers.arxiv_2305_09318.exists_bool_mem_strongMinusRegionGamma`,
  `Papers.arxiv_2305_09318.exists_bool_isAchievableStrongIID`:
  Section VI unconstrained perception and distortion reductions, strict trade-off witness,
  and non-vacuity witnesses.

## Source correspondence

In `main.tex`:
- Theorem 2.2 (lines 296–299 & 538–604):
  `IsAchievableEmpirical.mem_closure_empiricalRegion`,
  `IsAchievableStrongIID.mem_closure_strongFullRegion`,
  `IsAchievableStrongIID.mem_closure_strongRegion`.
- Theorem 2.3 (lines 320–325): `operationalEmpiricalRDP_eq_infoEmpiricalRDP`,
  `sInf_empiricalRegion_eq_infoEmpiricalRDP`.
- Theorem 2.4 (lines 328–335): `operationalStrongRDP_le_infoStrongRDP`,
  `operationalStrongRDP_le_operationalStrongIIDRDP`,
  `infoStrongRDP_le_operationalStrongIIDRDP`, `sInf_strongFullRegion_eq_infoStrongRDP`.
- Section VI (lines 609–621):
  `infoEmpiricalRDP_eq_condRateDistortion_of_one_le` through
  `exists_bool_isAchievableStrongIID`.

## Formalization Notes

- Under Lean's `Real.sInf ∅ = 0` convention (where extended-real $\inf \emptyset = +\infty$),
  `operationalStrongRDP_le_infoStrongRDP` and `operationalStrongRDP_le_operationalStrongIIDRDP`
  (Theorem 2.4, lines 328–335) carry explicit constraint-set nonemptiness hypotheses `hne`
  (as do the auxiliary one-sided bounds `operationalEmpiricalRDP_le_infoEmpiricalRDP` and
  `infoEmpiricalRDP_le_operationalEmpiricalRDP` before their unconditional combination
  `operationalEmpiricalRDP_eq_infoEmpiricalRDP`). By contrast,
  `infoStrongRDP_le_operationalStrongIIDRDP` holds unconditionally for all
  $\Delta, \Pi \in \mathbb{R}$. See `ConverseChannels.lean` for the $U = (T, M, K, Z^n)$
  conditioning note in Section V, line 554.
-/

public section
noncomputable section
open scoped BigOperators ENNReal NNReal Topology
open Filter InformationTheory MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2305_09318

/-! ### Section V Converse Theorem (Theorem 2.2) -/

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

/-- **Theorem 2.2 (empirical perception, lines 296–299)**:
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
        rw [codeStrongPerception_def] at hPi₀
        exact (pmfTVDist_nonneg _ _).trans hPi₀
      refine ⟨W_U', W_Y', by linarith, by linarith, by linarith, ?_⟩
      rw [hout', asympProductTV_self]
      linarith
  obtain ⟨W_U, W_Y, hI_U, hI_Y, hΔW, hPiW⟩ := hex_aux
  refine ⟨ε / 2, half_pos hε, (R + ε, R₀ + ε, Δ + ε, «Π» + ε),
    ⟨K, W_U, W_Y, by linarith, hI_U, hI_Y, hΔW, hPiW⟩, by linarith, ?_⟩
  simp only [Prod.dist_eq, Real.dist_eq, sub_add_cancel_left, abs_neg, abs_of_pos hε, max_self]
  linarith

/-- **Theorem 2.2 (unsplit strong perception under i.i.d. $(Y^n, Z^n)$, lines 296–299)**:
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

/-- **Theorem 2.2 (split strong perception under i.i.d. $(Y^n, Z^n)$, lines 296–299)**:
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

/-! ### Theorems 2.3 & 2.4: Operational-Informational RDP Characterizations -/

section Theorems3And4
variable {X Z : Type*}

/-- **Theorem 2.3 (achievability direction, lines 320–325)**: under bounded distortion,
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

/-- **Theorem 2.3 (converse direction, lines 320–325)**:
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

/-- **Theorem 2.3 (lines 320–325)**: under bounded distortion, the operational empirical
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

/-- **Theorem 2.4 (achievability bound with $R_0 = \infty$, lines 328–335)**:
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

private lemma exists_isAchievableStrongIID_of_feasible [Fintype X] [Fintype Z]
    {P_XZ : PMF (X × Z)} {D : X → X → ℝ} {Δ «Π» : ℝ}
    (hne : ∃ W_Y : X × Z → PMF X,
      singleLetterDistortion P_XZ D W_Y ≤ Δ ∧
      asympProductTV (P_XZ.map Prod.fst) (singleLetterOutputPMF P_XZ W_Y) ≤ «Π») :
    ∃ R R₀ : ℝ, IsAchievableStrongIID P_XZ D R R₀ Δ «Π» := by
  rcases P_XZ.support_nonempty with ⟨⟨x₀, z₀⟩, _⟩
  have _ : Nonempty X := ⟨x₀⟩
  rcases hne with ⟨W_Y, hΔW, hPiW⟩
  let R : ℝ := Real.logb 2 (Fintype.card X : ℝ)
  have hX_pos : (0 : ℝ) < (Fintype.card X : ℝ) :=
    Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨x₀⟩)
  have hX_one_le : (1 : ℝ) ≤ (Fintype.card X : ℝ) :=
    Nat.one_le_cast.mpr (Nat.succ_le_of_lt (Fintype.card_pos_iff.mpr ⟨x₀⟩))
  have hR_nn : 0 ≤ R := Real.logb_nonneg (by norm_num) hX_one_le
  let W_YZ : Z → PMF X := fun z ↦ (condSourceGivenZ P_XZ z).bind (fun x ↦ W_Y (x, z))
  have hW_YZ_joint : ∀ z y,
      channelJointPMF (P_XZ.map Prod.snd) W_YZ (z, y) =
        ∑ x : X, P_XZ (x, z) * W_Y (x, z) y := fun z y ↦ by
    rw [channelJointPMF_apply]
    dsimp [W_YZ]
    rw [tsum_fintype, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [← mul_assoc, map_snd_mul_condSourceGivenZ_apply]
  refine ⟨R, 0, hR_nn, le_rfl, fun ε hε ↦ Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩⟩
  have hn_pos : 0 < n := by omega
  let _ : NeZero n := ⟨Nat.pos_iff_ne_zero.mp hn_pos⟩
  let M : ℕ := (Fintype.card X) ^ n
  have hM_pos : 0 < M := pow_pos (Fintype.card_pos_iff.mpr ⟨x₀⟩) n
  let _ : NeZero M := ⟨Nat.pos_iff_ne_zero.mp hM_pos⟩
  let e : (Fin n → X) ≃ Fin M := Fintype.equivFinOfCardEq (by simp [M])
  let C : CondRDPCode X Z n M 1 :=
    { enc := fun x _ _ ↦ PMF.pure (e x)
      dec := fun m z _ ↦ PMF.pi fun i ↦ W_Y (e.symm m i, z i) }
  have hM_le : (M : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * (R + ε)) := by
    have hpow : (M : ℝ) = (2 : ℝ) ^ ((n : ℝ) * R) := by
      dsimp [M, R]
      rw [Nat.cast_pow, ← Real.rpow_natCast, mul_comm, Real.rpow_mul (by norm_num),
        Real.rpow_logb (by norm_num) (by norm_num) hX_pos]
    rw [hpow]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg n))
  have hM₀_le : ((1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * (0 + ε)) := by
    rw [Nat.cast_one]
    exact Real.one_le_rpow (by norm_num) (by positivity)
  have hmap_joint :
      (codeJointPMF P_XZ C).map (fun w ↦ (w.1, w.2.1, w.2.2.2.2)) =
        (PMF.pi fun _ : Fin n ↦ P_XZ).bind fun xz ↦
          (PMF.pi fun i ↦ W_Y (xz i)).map fun y ↦
            (fun i ↦ (xz i).1, fun i ↦ (xz i).2, y) := by
    rw [codeJointPMF_def, PMF.map_bind]
    congr 1; funext xz
    dsimp only [C]
    simp only [PMF.map_bind, PMF.pure_bind, Equiv.symm_apply_apply, PMF.map_comp,
      Function.comp_def, PMF.bind_const]
  have hsrc_out : codeSourceOutputPMF P_XZ C =
      (PMF.pi fun _ : Fin n ↦ singleLetterSourceOutputPMF P_XZ W_Y).map
        (fun w ↦ (fun i ↦ (w i).1, fun i ↦ (w i).2)) := by
    ext ⟨x, y⟩
    have hlhs : codeSourceOutputPMF P_XZ C (x, y) =
        ∑ z : Fin n → Z, ∏ i : Fin n, P_XZ (x i, z i) * W_Y (x i, z i) (y i) := by
      have hcomp : codeSourceOutputPMF P_XZ C =
          ((codeJointPMF P_XZ C).map (fun w ↦ (w.1, w.2.1, w.2.2.2.2))).map
            (fun p ↦ (p.1, p.2.2)) := by
        rw [codeSourceOutputPMF_def, PMF.map_comp]; rfl
      rw [hcomp, hmap_joint, PMF.map_bind, PMF.bind_apply, tsum_fintype]
      let eXZ : (Fin n → X × Z) ≃ ((Fin n → X) × (Fin n → Z)) :=
        ⟨fun xz ↦ (fun i ↦ (xz i).1, fun i ↦ (xz i).2), fun p i ↦ (p.1 i, p.2 i),
          fun _ ↦ rfl, fun ⟨_, _⟩ ↦ rfl⟩
      have heq := Fintype.sum_equiv eXZ
        (fun xz ↦ (PMF.pi fun _ : Fin n ↦ P_XZ) xz *
          (((PMF.pi fun i ↦ W_Y (xz i)).map fun y' ↦
            (fun i ↦ (xz i).1, fun i ↦ (xz i).2, y')).map fun p ↦ (p.1, p.2.2)) (x, y))
        (fun p ↦ (PMF.pi fun _ : Fin n ↦ P_XZ) (eXZ.symm p) *
          (((PMF.pi fun i ↦ W_Y (eXZ.symm p i)).map fun y' ↦
            (p.1, p.2, y')).map fun p' ↦ (p'.1, p'.2.2)) (x, y)) fun _ ↦ rfl
      rw [heq, Fintype.sum_prod_type, Finset.sum_eq_single x]
      · refine Finset.sum_congr rfl fun z _ ↦ ?_
        rw [PMF.map_comp, PMF.map_apply, tsum_eq_single y]
        · simp [eXZ, PMF.pi_apply, Finset.prod_mul_distrib]
        · intro y' hy'; simp [hy'.symm]
      · intro x' _ hx'
        refine Finset.sum_eq_zero fun z _ ↦ mul_eq_zero_of_right _ ?_
        rw [PMF.map_comp, PMF.map_apply, tsum_fintype]
        exact Finset.sum_eq_zero fun y' _ ↦ by simp [hx'.symm]
      · intro h; exact False.elim (h (Finset.mem_univ _))
    rw [hlhs, ← Fintype.prod_sum fun i z ↦ P_XZ (x i, z) * W_Y (x i, z) (y i)]
    let eW : ((Fin n → X) × (Fin n → X)) ≃ (Fin n → X × X) :=
      ⟨fun p i ↦ (p.1 i, p.2 i), fun w ↦ (fun i ↦ (w i).1, fun i ↦ (w i).2),
        fun ⟨_, _⟩ ↦ rfl, fun _ ↦ rfl⟩
    rw [PMF.map_apply, tsum_eq_single (eW (x, y))]
    · split_ifs with hxy; swap; · exact absurd rfl hxy
      rw [PMF.pi_apply]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [singleLetterSourceOutputPMF_def, PMF.map_apply, tsum_fintype, Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type, channelJointPMF_apply]
      rw [Finset.sum_eq_single (x i)]
      · refine Finset.sum_congr rfl fun z _ ↦ ?_
        rw [Finset.sum_eq_single (y i)]
        · simp [eW]
        · intro y' _ hy'; simp [eW, hy'.symm]
        · intro hy; exact False.elim (hy (Finset.mem_univ _))
      · intro x' _ hx'
        exact Finset.sum_eq_zero fun z _ ↦ Finset.sum_eq_zero fun y' _ ↦ by simp [eW, hx'.symm]
      · intro hx; exact False.elim (hx (Finset.mem_univ _))
    · intro w hw
      simp [show (x, y) ≠ (fun i ↦ (w i).1, fun i ↦ (w i).2) from fun h ↦
        hw (eW.symm.injective h.symm)]
  have hout_side : codeOutputSideInfoPMF P_XZ C =
      (PMF.pi fun _ : Fin n ↦ channelJointPMF (P_XZ.map Prod.snd) W_YZ).map
        (fun zy ↦ (fun i ↦ (zy i).2, fun i ↦ (zy i).1)) := by
    ext ⟨y, z⟩
    have hlhs : codeOutputSideInfoPMF P_XZ C (y, z) =
        ∑ x : Fin n → X, ∏ i : Fin n, P_XZ (x i, z i) * W_Y (x i, z i) (y i) := by
      have hcomp : codeOutputSideInfoPMF P_XZ C =
          ((codeJointPMF P_XZ C).map (fun w ↦ (w.1, w.2.1, w.2.2.2.2))).map
            (fun p ↦ (p.2.2, p.2.1)) := by rw [codeOutputSideInfoPMF_def, PMF.map_comp]; rfl
      rw [hcomp, hmap_joint, PMF.map_bind, PMF.bind_apply, tsum_fintype]
      let eXZ : (Fin n → X × Z) ≃ ((Fin n → X) × (Fin n → Z)) :=
        ⟨fun xz ↦ (fun i ↦ (xz i).1, fun i ↦ (xz i).2), fun p i ↦ (p.1 i, p.2 i),
          fun _ ↦ rfl, fun ⟨_, _⟩ ↦ rfl⟩
      have heq := Fintype.sum_equiv eXZ
        (fun xz ↦ (PMF.pi fun _ : Fin n ↦ P_XZ) xz *
          (((PMF.pi fun i ↦ W_Y (xz i)).map fun y' ↦
            (fun i ↦ (xz i).1, fun i ↦ (xz i).2, y')).map fun p ↦ (p.2.2, p.2.1)) (y, z))
        (fun p ↦ (PMF.pi fun _ : Fin n ↦ P_XZ) (eXZ.symm p) *
          (((PMF.pi fun i ↦ W_Y (eXZ.symm p i)).map fun y' ↦
            (p.1, p.2, y')).map fun p' ↦ (p'.2.2, p'.2.1)) (y, z)) fun _ ↦ rfl
      rw [heq, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Finset.sum_eq_single z]
      · rw [PMF.map_comp, PMF.map_apply, tsum_eq_single y]
        · simp [eXZ, PMF.pi_apply, Finset.prod_mul_distrib]
        · intro y' hy'; simp [hy'.symm]
      · intro z' _ hz'
        refine mul_eq_zero_of_right _ ?_
        rw [PMF.map_comp, PMF.map_apply, tsum_fintype]
        exact Finset.sum_eq_zero fun y' _ ↦ by simp [hz'.symm]
      · intro h; exact False.elim (h (Finset.mem_univ _))
    rw [hlhs, ← Fintype.prod_sum fun i x ↦ P_XZ (x, z i) * W_Y (x, z i) (y i)]
    let eZY : ((Fin n → X) × (Fin n → Z)) ≃ (Fin n → Z × X) :=
      ⟨fun p i ↦ (p.2 i, p.1 i), fun zy ↦ (fun i ↦ (zy i).2, fun i ↦ (zy i).1),
        fun ⟨_, _⟩ ↦ rfl, fun _ ↦ rfl⟩
    rw [PMF.map_apply, tsum_eq_single (eZY (y, z))]
    · split_ifs with hyz; swap; · exact absurd rfl hyz
      rw [PMF.pi_apply]
      exact Finset.prod_congr rfl fun i _ ↦ (hW_YZ_joint (z i) (y i)).symm
    · intro zy hzy
      simp [show (y, z) ≠ (fun i ↦ (zy i).2, fun i ↦ (zy i).1) from fun h ↦
        hzy (eZY.symm.injective h.symm)]
  have hΔ_le : codeExpectedDistortion P_XZ D C ≤ Δ + ε := by
    rw [codeExpectedDistortion_def, hsrc_out]
    let W_id : X × Z → PMF X := fun xz ↦ PMF.pure xz.1
    have hind : auxInducedChannel W_id W_Y = W_Y := by
      funext xz; rw [auxInducedChannel_def]; simp [W_id]
    have hprod_dist := prod_target_expected_distortion (n := n) P_XZ D W_id W_Y
    rw [hind] at hprod_dist
    linarith
  have hPi_le : codeStrongPerception P_XZ C ≤ «Π» + ε := by
    classical
    have hout_eq : codeOutputPMF P_XZ C =
        PMF.pi fun _ : Fin n ↦ singleLetterOutputPMF P_XZ W_Y := by
      rw [← map_fst_codeOutputSideInfoPMF, hout_side, PMF.map_comp]
      change (PMF.pi fun _ : Fin n ↦ channelJointPMF (P_XZ.map Prod.snd) W_YZ).map
          (fun zy i ↦ (zy i).2) = _
      rw [pi_map_coord]
      congr 1; funext _
      ext y
      rw [PMF.map_apply, tsum_fintype, singleLetterOutputPMF_def, channelOutputPMF_def,
        PMF.bind_apply, tsum_fintype]
      have hlhs :
          (∑ a : Z × X, if y = a.2 then channelJointPMF (P_XZ.map Prod.snd) W_YZ a else 0) =
          ∑ z : Z, channelJointPMF (P_XZ.map Prod.snd) W_YZ (z, y) := by
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun z _ ↦ ?_
        rw [Finset.sum_eq_single y]
        · simp
        · intro y' _ hy'; simp [hy'.symm]
        · intro hy; exact False.elim (hy (Finset.mem_univ _))
      rw [hlhs]
      simp_rw [hW_YZ_joint]
      rw [Fintype.sum_prod_type, Finset.sum_comm]
    rw [codeStrongPerception_def, codeSourcePMF_def, pi_map_coord, hout_eq]
    exact (pmfTVDist_pi_le_asympProductTV _ _).trans (by linarith)
  exact ⟨‹NeZero n›, M, 1, inferInstance, C, W_YZ, hM_le, hM₀_le, hout_side, hΔ_le, hPi_le⟩

/-- **Theorem 2.4 (tightness under i.i.d. $(Y^n, Z^n)$, lines 330–335)**:
$R^{(s)}(\Delta, \Pi) \le R_{\mathrm{op}}^{(s),\mathrm{iid}}(\Delta, \Pi)$. -/
theorem infoStrongRDP_le_operationalStrongIIDRDP [Fintype X] [Fintype Z]
    (P_XZ : PMF (X × Z)) (D : X → X → ℝ) (Δ «Π» : ℝ) :
    infoStrongRDP P_XZ D Δ «Π» ≤ operationalStrongIIDRDP P_XZ D Δ «Π» := by
  by_cases hne : ∃ R R₀ : ℝ, IsAchievableStrongIID P_XZ D R R₀ Δ «Π»
  · rcases hne with ⟨R₀', R₀'', hach₀⟩
    have hPi0 : 0 ≤ «Π» := by
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      obtain ⟨n, _, M, M₀, hM₀, C, W_YZ, _, _, _, _, hPi_le⟩ := (hach₀.2.2 ε hε).exists
      have h0 : 0 ≤ codeStrongPerception P_XZ C := by
        rw [codeStrongPerception_def]; exact pmfTVDist_nonneg _ _
      linarith
    rw [operationalStrongIIDRDP_def]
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
  · have hemp_op : {R : ℝ | ∃ R₀ : ℝ, IsAchievableStrongIID P_XZ D R R₀ Δ «Π»} = ∅ := by
      ext R; simp only [Set.mem_empty_iff_false, iff_false]
      rintro ⟨R₀, hach⟩; exact hne ⟨R, R₀, hach⟩
    have hemp_info : {r : ℝ | ∃ W_Y : X × Z → PMF X,
        singleLetterDistortion P_XZ D W_Y ≤ Δ ∧
        asympProductTV (P_XZ.map Prod.fst) (singleLetterOutputPMF P_XZ W_Y) ≤ «Π» ∧
        singleLetterCondMutualInfo P_XZ W_Y = r} = ∅ := by
      ext r; simp only [Set.mem_empty_iff_false, iff_false]
      rintro ⟨W_Y, hΔW, hPiW, _⟩
      exact hne (exists_isAchievableStrongIID_of_feasible ⟨W_Y, hΔW, hPiW⟩)
    rw [infoStrongRDP_def, operationalStrongIIDRDP_def, hemp_info, hemp_op]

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

/-- **Section VI (line 611)**: when $1 \le \Pi$, the empirical
perceptual constraint is inactive and $R^{(e)}(\Delta, \Pi) = R(\Delta)$. -/
theorem infoEmpiricalRDP_eq_condRateDistortion_of_one_le [Fintype X] [Fintype Z]
    (P_XZ : PMF (X × Z)) (D : X → X → ℝ) (Δ : ℝ) {«Π» : ℝ} (hPi : 1 ≤ «Π») :
    infoEmpiricalRDP P_XZ D Δ «Π» = condRateDistortion P_XZ D Δ := by
  rw [infoEmpiricalRDP_def, condRateDistortion_def]
  congr 1; ext r
  exact ⟨fun ⟨W, hΔ, _, hr⟩ ↦ ⟨W, hΔ, hr⟩,
    fun ⟨W, hΔ, hr⟩ ↦ ⟨W, hΔ, (pmfTVDist_le_one _ _).trans hPi, hr⟩⟩

/-- **Section VI (line 611)**: when $1 \le \Pi$, the strong
perceptual constraint is inactive and $R^{(s)}(\Delta, \Pi) = R(\Delta)$. -/
theorem infoStrongRDP_eq_condRateDistortion_of_one_le [Fintype X] [Fintype Z]
    (P_XZ : PMF (X × Z)) (D : X → X → ℝ) (Δ : ℝ) {«Π» : ℝ} (hPi : 1 ≤ «Π») :
    infoStrongRDP P_XZ D Δ «Π» = condRateDistortion P_XZ D Δ := by
  rw [infoStrongRDP_def, condRateDistortion_def]
  congr 1; ext r
  exact ⟨fun ⟨W, hΔ, _, hr⟩ ↦ ⟨W, hΔ, hr⟩,
    fun ⟨W, hΔ, hr⟩ ↦ ⟨W, hΔ, (asympProductTV_le_one _ _).trans hPi, hr⟩⟩

/-- **Section VI (line 611)**: whenever $f(\Delta) \le \Pi$, the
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

/-- **Section VI (line 611)**: whenever $f(\Delta) \le \Pi$, the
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

/-- **Section VI (line 614)**: when distortion is unconstrained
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

/-- **Section VI (line 614)**: when distortion is unconstrained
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

/-- **Section VI (line 614)**: when distortion is unconstrained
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
    PMF.ofFintype (fun b : Bool ↦ if b then ENNReal.ofReal (1 / 4) else ENNReal.ofReal (3 / 4))
      (by
        rw [Fintype.sum_bool]; simp only [↓reduceIte, Bool.false_eq_true]
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; norm_num)
  let P_XZ : PMF (Bool × Unit) := pX.map (fun b ↦ (b, ()))
  let D : Bool → Bool → ℝ := fun x y ↦ if x = y then 0 else 1
  have hD : IsBoundedDistortion D 1 :=
    ⟨fun x y ↦ by dsimp [D]; split_ifs <;> norm_num,
      fun x y ↦ by dsimp [D]; split_ifs <;> norm_num⟩
  have hP_true : (P_XZ (true, ())).toReal = 1 / 4 := by
    dsimp [P_XZ, pX]; rw [PMF.map_apply, tsum_eq_single true]
    · simp
    · intro b hb; simp [hb]
  have hP_false : (P_XZ (false, ())).toReal = 3 / 4 := by
    dsimp [P_XZ, pX]; rw [PMF.map_apply, tsum_eq_single false]
    · simp [ENNReal.toReal_ofReal (by positivity : (0 : ℝ) ≤ 3 / 4)]
    · intro b hb; simp [hb]
  have hW_const_dist : singleLetterDistortion P_XZ D (fun _ ↦ PMF.pure false) ≤ 1 / 4 := by
    rw [singleLetterDistortion_def, Fintype.sum_prod_type]
    simp only [Fintype.sum_unique, Fintype.sum_bool, PMF.pure_apply]
    dsimp [D]; rw [hP_true, hP_false]; norm_num
  have hRD_zero : condRateDistortion P_XZ D (1 / 4) = 0 := by
    rw [condRateDistortion_def]; exact le_antisymm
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
    ext b; rw [singleLetterOutputPMF_def, channelOutputPMF_def, PMF.bind_apply, PMF.map_apply]
    exact tsum_congr fun xz ↦ by by_cases h : b = xz.1 <;> simp [h]
  have hId_dist : singleLetterDistortion P_XZ D (fun xz ↦ PMF.pure xz.1) ≤ 1 / 4 := by
    rw [singleLetterDistortion_def, Fintype.sum_prod_type]
    simp only [Fintype.sum_unique, Fintype.sum_bool, PMF.pure_apply]; dsimp [D]; norm_num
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
      have h1 := (P_XZ.map Prod.snd).sum_toReal_eq_one; rwa [Fintype.sum_unique] at h1
    have hfact : ∀ x y : Bool,
        (P_XZ (x, ())).toReal * (W₀ (x, ()) y).toReal =
          ((P_XZ.map Prod.fst) x).toReal * ((P_XZ.map Prod.fst) y).toReal := fun x y ↦ by
      have hc := hI₀ x y (); rw [hp_z1, mul_one] at hc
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
      hpx_t, hpx_f] at hΔ₀; dsimp [D] at hΔ₀; norm_num at hΔ₀
  have hEmp_le_Str : infoEmpiricalRDP P_XZ D (1 / 4) 0 ≤ infoStrongRDP P_XZ D (1 / 4) 0 := by
    rw [infoEmpiricalRDP_def, infoStrongRDP_def]
    refine le_csInf ⟨singleLetterCondMutualInfo P_XZ (fun xz ↦ PMF.pure xz.1),
      fun xz ↦ PMF.pure xz.1, hId_dist, ?_, rfl⟩ ?_
    · rw [hout_id, asympProductTV_self]
    · rintro _ ⟨W, hΔW, hPiW, rfl⟩
      exact csInf_le ⟨0, fun _ ⟨W', _, _, hr⟩ ↦ hr ▸ singleLetterCondMutualInfo_nonneg P_XZ W'⟩
        ⟨W, hΔW, (pmfTVDist_le_asympProductTV _ _).trans hPiW, rfl⟩
  exact ⟨P_XZ, D, hD, hEmp1, hStr1, hEmp0_pos, hEmp_le_Str⟩

/-- **Non-vacuity witness on `Bool × Bool`**: for $X \sim \mathrm{Bern}(1/4)$ independent of
$Z \sim \mathrm{Bern}(1/2)$, Hamming distortion, $\Delta = 1/4$, $\Pi = 0$, and $\gamma = 1/10$,
we have $0 < f(1/4)$ and $(5, 1, 1/4, 0) \in \mathcal{R}_{1/10}^{(s)-}(P_{XZ}, D)$,
yielding non-degenerate joint witnesses for `strongMinusRegionGamma`, `strongFullRegionGamma`,
`empiricalRegionGamma`, `IsAchievableStrong`, and `IsAchievableEmpirical`. -/
theorem exists_bool_mem_strongMinusRegionGamma :
    ∃ (P_XZ : PMF (Bool × Bool)) (D : Bool → Bool → ℝ),
      IsBoundedDistortion D 1 ∧
      0 < perceptionThreshold P_XZ D (1 / 4) ∧
      ((5 : ℝ), (1 : ℝ), (1 / 4 : ℝ), (0 : ℝ)) ∈
        strongMinusRegionGamma P_XZ D (1 / 10) ∧
      IsAchievableStrong P_XZ D 5 1 (1 / 4) 0 ∧
      IsAchievableEmpirical P_XZ D 5 1 (1 / 4) 0 := by
  let pX : PMF Bool :=
    PMF.ofFintype (fun b : Bool ↦ if b then ENNReal.ofReal (1 / 4) else ENNReal.ofReal (3 / 4))
      (by
        rw [Fintype.sum_bool]; simp only [↓reduceIte, Bool.false_eq_true]
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; norm_num)
  let pZ : PMF Bool := PMF.uniformFintype Bool
  let P_XZ : PMF (Bool × Bool) := pX.bind fun x ↦ pZ.map fun z ↦ (x, z)
  let D : Bool → Bool → ℝ := fun x y ↦ if x = y then 0 else 1
  have hD : IsBoundedDistortion D 1 :=
    ⟨fun x y ↦ by dsimp [D]; split_ifs <;> norm_num,
      fun x y ↦ by dsimp [D]; split_ifs <;> norm_num⟩
  have hP_apply : ∀ x z : Bool, (P_XZ (x, z)).toReal = (pX x).toReal * (1 / 2) := fun x z ↦ by
    dsimp [P_XZ]; rw [tsum_eq_single x]
    · rw [PMF.map_apply, tsum_eq_single z]
      · simp [pZ, PMF.uniformFintype_apply, Fintype.card_bool, ENNReal.toReal_mul]
      · intro z' hz'; simp [hz'.symm]
    · intro x' hx'; rw [PMF.map_apply, tsum_fintype]; simp [hx'.symm]
  have hpX_t : (pX true).toReal = 1 / 4 := by simp [pX]
  have hpX_f : (pX false).toReal = 3 / 4 := by
    simp [pX, ENNReal.toReal_ofReal (by positivity : (0 : ℝ) ≤ 3 / 4)]
  have hP_fst : P_XZ.map Prod.fst = pX := by
    dsimp [P_XZ]
    have hconst : ∀ a : Bool, pZ.map (fun _ ↦ a) = PMF.pure a := fun a ↦ PMF.ext fun b ↦ by
      rw [PMF.map_apply, tsum_fintype]
      by_cases hb : b = a <;> simp [hb, pZ, ENNReal.mul_inv_cancel]
    simp [PMF.map_bind, PMF.map_comp, Function.comp_def, hconst]
  have hP_snd : P_XZ.map Prod.snd = pZ := by
    dsimp [P_XZ]; simp only [PMF.map_bind, PMF.map_comp, Function.comp_def]
    exact (PMF.bind_const pX (pZ.map id)).trans (PMF.map_id pZ)
  have hW_const_dist : singleLetterDistortion P_XZ D (fun _ ↦ PMF.pure false) ≤ 1 / 4 := by
    rw [singleLetterDistortion_def, Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, PMF.pure_apply, hP_apply, hpX_t, hpX_f]; dsimp [D]; norm_num
  have hRD_zero : condRateDistortion P_XZ D (1 / 4) = 0 := by
    rw [condRateDistortion_def]; refine le_antisymm
      (csInf_le ⟨0, fun _ ⟨W, _, hr⟩ ↦ hr ▸ singleLetterCondMutualInfo_nonneg P_XZ W⟩
        ⟨fun _ ↦ PMF.pure false, hW_const_dist, singleLetterCondMutualInfo_const P_XZ _⟩)
      (le_csInf ⟨0, fun _ ↦ PMF.pure false, hW_const_dist, singleLetterCondMutualInfo_const P_XZ _⟩
        fun _ ⟨W, _, hr⟩ ↦ hr ▸ singleLetterCondMutualInfo_nonneg P_XZ W)
  have hf_eq_one : perceptionThreshold P_XZ D (1 / 4) = 1 := by
    rw [perceptionThreshold_def, hRD_zero, perceptionThresholdAux_def]
    refine le_antisymm (csInf_le ⟨0, fun _ ⟨W, _, _, hp⟩ ↦
        hp ▸ (pmfTVDist_nonneg _ _).trans (pmfTVDist_le_asympProductTV _ _)⟩
      ⟨fun _ ↦ PMF.pure false, (singleLetterCondMutualInfo_const P_XZ _).le, hW_const_dist, by
        rw [singleLetterOutputPMF_const, asympProductTV_eq_one_of_ne]
        intro h; have h1 := congrArg (fun q : PMF Bool ↦ (q true).toReal) h
        rw [hP_fst, hpX_t] at h1; simp at h1⟩)
      (le_csInf ⟨asympProductTV (P_XZ.map Prod.fst)
          (singleLetterOutputPMF P_XZ (fun _ ↦ PMF.pure false)),
        fun _ ↦ PMF.pure false, (singleLetterCondMutualInfo_const P_XZ _).le,
        hW_const_dist, rfl⟩ ?_)
    rintro _ ⟨W, hIW, hΔW, rfl⟩
    have hI0 : singleLetterCondMutualInfo P_XZ W = 0 :=
      le_antisymm hIW (singleLetterCondMutualInfo_nonneg P_XZ W)
    rw [singleLetterCondMutualInfo_eq_zero_iff] at hI0
    have hq_eq : ∀ z : Bool, (W (true, z) true).toReal = (W (false, z) true).toReal := fun z ↦ by
      have hc := hI0 true true z
      have hpc : ((P_XZ.map Prod.snd) z).toReal = 1 / 2 := by
        rw [hP_snd]; simp [pZ, PMF.uniformFintype_apply, Fintype.card_bool]
      simp only [hP_apply, hpX_t, hpX_f, hpc, Fintype.sum_bool] at hc; linarith
    have hq_zero : ∀ z : Bool, (W (false, z) true).toReal = 0 := fun z ↦ by
      have hsum1 : ∀ x z', (W (x, z') false).toReal = 1 - (W (x, z') true).toReal := fun x z' ↦ by
        have hs := (W (x, z')).sum_toReal_eq_one; rw [Fintype.sum_bool] at hs; linarith
      rw [singleLetterDistortion_def, Fintype.sum_prod_type] at hΔW
      simp only [Fintype.sum_bool, hP_apply, hpX_t, hpX_f, hq_eq, hsum1] at hΔW; dsimp [D] at hΔW
      have : 0 ≤ (W (false, false) true).toReal := ENNReal.toReal_nonneg
      have : 0 ≤ (W (false, true) true).toReal := ENNReal.toReal_nonneg
      cases z <;> nlinarith
    have hout_ne : P_XZ.map Prod.fst ≠ singleLetterOutputPMF P_XZ W := by
      intro h; have h1 := congrArg (fun q : PMF Bool ↦ (q true).toReal) h
      rw [hP_fst, hpX_t, singleLetterOutputPMF_def, toReal_channelOutputPMF_apply,
        Fintype.sum_prod_type] at h1
      simp only [Fintype.sum_bool, hP_apply, hq_eq, hq_zero] at h1; norm_num at h1
    rw [asympProductTV_eq_one_of_ne hout_ne]
  let eB : Bool ≃ Fin 2 := ⟨fun b ↦ if b then 1 else 0, fun i ↦ i = 1,
    fun b ↦ by cases b <;> decide, fun i ↦ by fin_cases i <;> decide⟩
  let W_U : Bool × Bool → PMF (Fin 2) := fun xz ↦ PMF.pure (eB xz.1)
  let W_Y : Fin 2 × Bool → PMF Bool := fun uz ↦ PMF.pure (eB.symm uz.1)
  have hind : auxInducedChannel W_U W_Y = fun xz : Bool × Bool ↦ PMF.pure xz.1 := by
    funext xz; rw [auxInducedChannel_def]; dsimp [W_U, W_Y]; simp
  have hout_id : singleLetterOutputPMF P_XZ (auxInducedChannel W_U W_Y) = P_XZ.map Prod.fst := by
    rw [hind]; ext x
    rw [singleLetterOutputPMF_def, channelOutputPMF_def, PMF.bind_apply, PMF.map_apply]
    exact tsum_congr fun xz ↦ by by_cases h : x = xz.1 <;> simp [h]
  have hdist_id : singleLetterDistortion P_XZ D (auxInducedChannel W_U W_Y) ≤ 1 / 4 := by
    rw [hind, singleLetterDistortion_def, Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, PMF.pure_apply]; dsimp [D]; norm_num
  have hle4 : ∀ {A B : Type} [Fintype A] [Fintype B],
      Fintype.card A = 2 → Fintype.card B = 2 → ∀ q : PMF (A × B), pmfEntropyBase 2 q ≤ 2 :=
    fun hA hB q ↦ by
      rw [pmfEntropyBase_def, Nat.cast_ofNat, ← pmfShannonEntropyReal_def]
      have hle := pmfShannonEntropyReal_le_log_card q
      rw [Fintype.card_prod, hA, hB] at hle
      have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have hlog4 : Real.log ((2 * 2 : ℕ) : ℝ) = 2 * Real.log 2 := by
        rw [show ((2 * 2 : ℕ) : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]; norm_num
      rw [div_le_iff₀ hlog2]; linarith
  have hIU_le : singleLetterCondMutualInfo P_XZ W_U + (1 / 10 : ℝ) ≤ 5 := by
    rw [singleLetterCondMutualInfo_def]
    linarith [hle4 Fintype.card_bool Fintype.card_bool P_XZ,
      hle4 (Fintype.card_fin 2) Fintype.card_bool
        ((channelJointPMF P_XZ W_U).map (fun xzu ↦ (xzu.2, xzu.1.2))),
      pmfEntropyBase_nonneg 2 (P_XZ.map Prod.snd),
      pmfEntropyBase_nonneg 2 (channelJointPMF P_XZ W_U)]
  have hIYU_le : auxOutputCondMutualInfo P_XZ W_U W_Y + (1 / 10 : ℝ) ≤ 5 + 1 := by
    rw [auxOutputCondMutualInfo_def, singleLetterCondMutualInfo_def]
    linarith [hle4 (Fintype.card_fin 2) Fintype.card_bool
        ((channelJointPMF P_XZ W_U).map (fun xzu ↦ (xzu.2, xzu.1.2))),
      hle4 Fintype.card_bool Fintype.card_bool
        ((channelJointPMF ((channelJointPMF P_XZ W_U).map (fun xzu ↦ (xzu.2, xzu.1.2))) W_Y).map
          (fun xzy ↦ (xzy.2, xzy.1.2))),
      pmfEntropyBase_nonneg 2
        (((channelJointPMF P_XZ W_U).map (fun xzu ↦ (xzu.2, xzu.1.2))).map Prod.snd),
      pmfEntropyBase_nonneg 2
        (channelJointPMF ((channelJointPMF P_XZ W_U).map (fun xzu ↦ (xzu.2, xzu.1.2))) W_Y)]
  have hmem_minus : ((5 : ℝ), (1 : ℝ), (1 / 4 : ℝ), (0 : ℝ)) ∈
      strongMinusRegionGamma P_XZ D (1 / 10) :=
    ⟨1, W_U, W_Y, by rw [hf_eq_one]; norm_num, by norm_num, hIU_le, hIYU_le, hdist_id,
      by rw [hout_id, asympProductTV_self]⟩
  refine ⟨P_XZ, D, hD, by rw [hf_eq_one]; norm_num, hmem_minus,
    hD.isAchievableStrong_of_mem_strongMinusRegionGamma (by norm_num) hmem_minus,
    hD.isAchievableEmpirical_of_mem_empiricalRegionGamma (by norm_num)
      (strongMinusRegionGamma_subset_empiricalRegionGamma P_XZ D (1 / 10) hmem_minus)⟩

/-- Unconditional non-vacuity witness for `IsAchievableStrongIID` on uniform `Bool × Bool` with
Hamming distortion. -/
theorem exists_bool_isAchievableStrongIID :
    ∃ (P_XZ : PMF (Bool × Bool)) (D : Bool → Bool → ℝ) (R R₀ Δ «Π» : ℝ),
      IsBoundedDistortion D 1 ∧ IsAchievableStrongIID P_XZ D R R₀ Δ «Π» := by
  let P_XZ : PMF (Bool × Bool) := PMF.uniformFintype (Bool × Bool)
  let D : Bool → Bool → ℝ := fun x y ↦ if x = y then 0 else 1
  have hD : IsBoundedDistortion D 1 :=
    ⟨fun x y ↦ by dsimp [D]; split_ifs <;> norm_num,
      fun x y ↦ by dsimp [D]; split_ifs <;> norm_num⟩
  let W_id : Bool × Bool → PMF Bool := fun xz ↦ PMF.pure xz.1
  have hout : singleLetterOutputPMF P_XZ W_id = P_XZ.map Prod.fst := by
    ext x
    rw [singleLetterOutputPMF_def, channelOutputPMF_def, PMF.bind_apply, PMF.map_apply]
    exact tsum_congr fun xz ↦ by by_cases h : x = xz.1 <;> simp [W_id, h]
  have hΔ : singleLetterDistortion P_XZ D W_id ≤ 0 := by
    rw [singleLetterDistortion_def]
    exact (Finset.sum_eq_zero fun xz _ ↦ Finset.sum_eq_zero fun y _ ↦ by
      by_cases h : y = xz.1 <;> simp [W_id, D, h, eq_comm]).le
  have hPi : asympProductTV (P_XZ.map Prod.fst) (singleLetterOutputPMF P_XZ W_id) ≤ 0 := by
    rw [hout, asympProductTV_self]
  obtain ⟨R, R₀, hach⟩ := exists_isAchievableStrongIID_of_feasible ⟨W_id, hΔ, hPi⟩
  exact ⟨P_XZ, D, R, R₀, 0, 0, hD, hach⟩

end UnconstrainedReductions

end Papers.arxiv_2305_09318
end
