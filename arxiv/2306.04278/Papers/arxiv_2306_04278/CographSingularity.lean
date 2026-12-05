module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Valentin Féray, Kelvin Rivera-Lopez, "The
   permuton limit of random recursive separable permutations", arXiv:2306.04278,
   https://arxiv.org/abs/2306.04278. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_04278.Cographs
public import Papers.arxiv_2306_04278.Defs
public import Papers.arxiv_2306_04278.ExpectedDensities

import Mathlib.Probability.Independence.Integration

/-!
# Proposition 1.12: Mutual Singularity of Recursive and Brownian Cographons

This module formalizes Proposition 1.12 (`prop:singularity_graphs`) of Valentin Féray and Kelvin
Rivera-Lopez, *The permuton limit of random recursive separable permutations* (`arXiv:2306.04278`),
built on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2306.04278».ae_cographDescentDensity_recGraphonClass`,
  `Papers.«arxiv-2306.04278».ae_tendsto_cographDescentDensity_recGraphon`:
  almost-sure descent convergence `cographDescentDensity (n + 2) W^{rec}_p → 1 - p`.
* `Papers.«arxiv-2306.04278».ae_not_tendsto_cographSplitDensity_zero_recGraphon`:
  almost-sure non-vanishing of `cographSplitDensity` for `W^{rec}_p`.
* `Papers.«arxiv-2306.04278».prop_singularity_graphs`:
  Proposition 1.12 establishing all six pairwise mutual singularities among `W^{rec}_p`,
  `W^{rec}_q`, `W^{Br}_p`, and `W^{Br}_q` for fixed `p ≠ q` in `(0, 1)`.
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal unitInterval

namespace Papers.arxiv_2306_04278

/-! ### 1. Descent Density Convergence for `W^{rec}_p` -/

/-- Sampled cograph descent identity for `recGraphonClass`: for `n > 0`, `recProbMeasure p`-almost
surely `cographDescentDensity n (recGraphonClass ω.1 ω.2)` equals the normalized expected descent
count of `(recPermuton ω.1 ω.2).sampledPermLaw n hn`. -/
theorem ae_cographDescentDensity_recGraphonClass (p : unitInterval) {n : ℕ} (hn : 0 < n) :
    ∀ᵐ ω ∂(recProbMeasure p),
      cographDescentDensity n (recGraphonClass ω.1 ω.2) =
        ((n - 1 : ℕ) : ℝ)⁻¹ * ∫ π, (π.des : ℝ) ∂((recPermuton ω.1 ω.2).sampledPermLaw n hn) := by
  by_cases hn1 : n ≤ 1
  · obtain rfl : n = 1 := by omega
    exact Eventually.of_forall fun _ ↦ by simp
  · push Not at hn1
    have hae_sep : ∀ᵐ ω : ΩSeq ∂(recProbMeasure p), ∀ π ∈ PatternPerm.permsOfSize n,
        ¬ π.IsSeparablePerm → (recPermuton ω.1 ω.2).patternDensity π = 0 :=
      (Finset.eventually_all _).mpr fun π _ ↦
        if hsep : π.IsSeparablePerm then Eventually.of_forall fun _ h ↦ absurd hsep h
        else (ae_patternDensity_eq_zero_of_not_isSeparablePerm p hsep).mono fun _ h _ ↦ h
    filter_upwards [ae_isAEContinuumTotalOrder_recRel p, hae_sep] with ω hR hzero
    rw [cographDescentDensity_of_one_lt hn1, sum_mul_indHomDensityOnSpace_recGraphonClass]; congr 1
    have hlaw_sep : ∀ᵐ π ∂((recPermuton ω.1 ω.2).sampledPermLaw n hn), π.IsSeparablePerm := by
      refine ae_iff.mpr ?_
      rw [Permuton.sampledPermLaw_eq_sum_dirac _ n hn, sum_apply]
      refine Finset.sum_eq_zero fun π hπ ↦ ?_
      by_cases hs : π.IsSeparablePerm
      · have hnot : π ∉ {τ : PatternPerm | ¬ τ.IsSeparablePerm} := not_not.mpr hs
        rw [smul_apply, Measure.dirac_apply' _ MeasurableSet.of_discrete,
          Set.indicator_of_notMem hnot, smul_zero]
      · simp [hzero π hπ hs]
    have hφ_eq : recPhi ω.1 ω.2 = orderLevelFun (recRel ω.1 ω.2) := funext (recPhi_def ω.1 ω.2)
    have hφ : Measurable (recPhi ω.1 ω.2) := by
      rw [hφ_eq]; exact measurable_orderLevelFun hR.measurableSet
    have htu : Measurable (fun y : Fin n → ℝ ↦ fun i ↦ (y i, recPhi ω.1 ω.2 (y i))) :=
      measurable_pi_iff.mpr fun i ↦ (measurable_pi_apply i).prodMk
        (hφ.comp (measurable_pi_apply i))
    have hlaw : (recPermuton ω.1 ω.2).sampledPermLaw n hn =
        (Measure.pi fun _ : Fin n ↦ (volume : Measure I)).map
          ((inducedPatternPerm hn ∘ fun y i ↦ (y i, recPhi ω.1 ω.2 (y i))) ∘
            fun x i ↦ (x i : ℝ)) := by
      rw [Permuton.sampledPermLaw_def, toMeasure_recPermuton_of_isAEContinuumTotalOrder hR]
      simp_rw [graphMeasure_def]
      rw [← (Measure.pi_map_pi (μ := fun _ : Fin n ↦ unitUniformMeasure)
          fun _ ↦ ((measurable_id' : Measurable fun x : ℝ ↦ x).prodMk hφ).aemeasurable),
        Measure.map_map (measurable_inducedPatternPerm hn) htu,
        ← (measurePreserving_pi_coe n).map_eq,
        Measure.map_map ((measurable_inducedPatternPerm hn).comp htu)
          (measurePreserving_pi_coe n).measurable]
    have hx_sep : ∀ᵐ x : Fin n → I ∂(Measure.pi fun _ : Fin n ↦ (volume : Measure I)),
        (inducedPatternPerm hn fun i ↦ ((x i : ℝ), recPhi ω.1 ω.2 (x i : ℝ))).IsSeparablePerm := by
      have hm : Measurable (fun x : Fin n → I ↦
          inducedPatternPerm hn fun i ↦ ((x i : ℝ), recPhi ω.1 ω.2 (x i : ℝ))) :=
        ((measurable_inducedPatternPerm hn).comp htu).comp (measurePreserving_pi_coe n).measurable
      rw [hlaw] at hlaw_sep
      exact (ae_map_iff hm.aemeasurable MeasurableSet.of_discrete).mp hlaw_sep
    calc (∫ x : Fin n → I,
          ((n - 1 - (sampledRecGraph ω.1 ω.2 x).cographZeroCount : ℕ) : ℝ)
            ∂(Measure.pi fun _ : Fin n ↦ (volume : Measure I)))
        = ∫ x : Fin n → I,
            ((inducedPatternPerm hn fun i ↦
                ((x i : ℝ), recPhi ω.1 ω.2 (x i : ℝ))).des : ℝ)
              ∂(Measure.pi fun _ : Fin n ↦ (volume : Measure I)) := by
          refine integral_congr_ae ?_
          filter_upwards [ae_sampledRecGraph_iso_inducedPatternPerm hR hn, hx_sep]
            with x ⟨_, _, ⟨e⟩⟩ hsep
          let π := inducedPatternPerm hn fun i ↦ ((x i : ℝ), recPhi ω.1 ω.2 (x i : ℝ))
          have hsz : π.size = n := size_inducedPatternPerm hn _
          have := π.des_le_pred
          rw [SimpleGraph.cographZeroCount_eq_sub_des_of_isSeparablePerm hsep ⟨e⟩, hsz]
          exact congrArg Nat.cast (by omega : n - 1 - (n - 1 - π.des) = π.des)
      _ = ∫ π, (π.des : ℝ) ∂((recPermuton ω.1 ω.2).sampledPermLaw n hn) :=
          integral_sampledRec_eq_sampledPermLaw hR hn (fun π ↦ (π.des : ℝ))

private lemma map_recTreePath_minusCount (p : unitInterval) (m : ℕ) :
    (recMarkovMeasure p).map (fun c : ΩMarkov ↦ (recTreePath c m).minusCount) =
      ProbabilityTheory.binomial m (unitInterval.symm p) := by
  have hbern : ∀ s : Bool, bernoulliMeasure true false p {s} =
      if s then ENNReal.ofReal (p : ℝ) else ENNReal.ofReal (1 - (p : ℝ)) := fun s ↦ by
    cases s
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [bernoulliMeasure_apply_of_notMem_of_mem p (measurableSet_singleton false)
        (by simp) (Set.mem_singleton false), ENNReal.ofReal_eq_coe_nnreal (sub_nonneg.mpr p.2.2)]
      congr 1
    · simp only [↓reduceIte]
      rw [bernoulliMeasure_apply_of_mem_of_notMem p (measurableSet_singleton true)
        (Set.mem_singleton true) (by simp), ENNReal.ofReal_eq_coe_nnreal p.2.1]; congr 1
  induction m with
  | zero =>
    have h0 : (fun c : ΩMarkov ↦ (recTreePath c 0).minusCount) = fun _ ↦ 0 := funext fun c ↦ by
      rw [← SignedIncBinTree.des_evalPerm, evalPerm_recTreePath, recSepPermPath_zero,
        PatternPerm.des_perm1]
    rw [h0, Measure.map_const, measure_univ, one_smul, ProbabilityTheory.binomial_zero]
  | succ m ih =>
    let step : ℕ × Bool → ℕ := fun x ↦ x.1 + if x.2 then 0 else 1
    have hcomp1 : (fun c : ΩMarkov ↦ (recTreePath c (m + 1)).minusCount) =
        step ∘ (Prod.map SignedIncBinTree.minusCount Prod.snd ∘
          fun c : ΩMarkov ↦ (recTreePath c m, c m)) := funext fun c ↦ by
      simp [step, recTreePath_succ, ← SignedIncBinTree.des_evalPerm,
        SignedIncBinTree.evalPerm_inflateLeaf, PatternPerm.des_inflate]
    have hm_pair : Measurable (fun c : ΩMarkov ↦ (recTreePath c m, c m)) :=
      (measurable_recTreePath m).prodMk (measurable_pi_apply m)
    have hprod_law :
        ((recMarkovMeasure p).map (fun c : ΩMarkov ↦ (recTreePath c m, c m))).map
          (Prod.map SignedIncBinTree.minusCount Prod.snd) =
          (ProbabilityTheory.binomial m (unitInterval.symm p)).prod
            (bernoulliMeasure true false p) := by
      have : IsProbabilityMeasure
          ((uniformOn (Set.univ : Set (Fin (m + 1)))).prod (bernoulliMeasure true false p)) := by
        have : IsProbabilityMeasure (uniformOn (Set.univ : Set (Fin (m + 1)))) :=
          isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty
        infer_instance
      rw [map_recTreePath_prod_coord p m,
        ← Measure.map_prod_map _ _ Measurable.of_discrete measurable_snd,
        Measure.map_map Measurable.of_discrete (measurable_recTreePath m),
        show (SignedIncBinTree.minusCount ∘ fun c : ΩMarkov ↦ recTreePath c m) =
          fun c ↦ (recTreePath c m).minusCount from rfl, ih, Measure.map_snd_prod,
        measure_univ, one_smul]
    rw [hcomp1, ← Measure.map_map Measurable.of_discrete
        ((Measurable.of_discrete.prodMap measurable_snd).comp hm_pair),
      ← Measure.map_map (Measurable.of_discrete.prodMap measurable_snd) hm_pair, hprod_law]
    refine Measure.ext_of_singleton fun k ↦ ?_
    rw [Measure.map_apply Measurable.of_discrete (measurableSet_singleton k),
      ProbabilityTheory.binomial_singleton]
    have hp0 : 0 ≤ (p : ℝ) := p.2.1; have hp1 : 0 ≤ 1 - (p : ℝ) := sub_nonneg.mpr p.2.2
    have hsymm : (unitInterval.symm p : ℝ) = 1 - (p : ℝ) := rfl
    cases k with
    | zero =>
      rw [show step ⁻¹' {0} = ({0} : Set ℕ) ×ˢ ({true} : Set Bool) from by
          ext ⟨a, b⟩; cases b <;> simp [step],
        Measure.prod_prod, ProbabilityTheory.binomial_singleton, hbern true]
      simp only [↓reduceIte, Nat.choose_zero_right, Nat.cast_one, pow_zero, one_mul, Nat.sub_zero,
        hsymm, sub_sub_cancel]
      rw [← ENNReal.ofReal_mul (pow_nonneg hp0 m), pow_succ]
    | succ r =>
      have hdisj : Disjoint (({r + 1} : Set ℕ) ×ˢ ({true} : Set Bool))
          (({r} : Set ℕ) ×ˢ ({false} : Set Bool)) :=
        Set.disjoint_left.mpr fun ⟨_, _⟩ ⟨_, hb1⟩ ⟨_, hb2⟩ ↦ by simp_all
      rw [show step ⁻¹' {r + 1} = (({r + 1} : Set ℕ) ×ˢ ({true} : Set Bool)) ∪
            (({r} : Set ℕ) ×ˢ ({false} : Set Bool)) from by ext ⟨a, b⟩; cases b <;> simp [step],
        measure_union hdisj (MeasurableSet.prod (measurableSet_singleton _)
          (measurableSet_singleton _)),
        Measure.prod_prod, Measure.prod_prod, ProbabilityTheory.binomial_singleton,
        ProbabilityTheory.binomial_singleton, hbern true, hbern false]
      simp only [↓reduceIte, Bool.false_eq_true, hsymm, sub_sub_cancel]
      have hnn1 : 0 ≤ (m.choose (r + 1) : ℝ) * (1 - (p : ℝ)) ^ (r + 1) * (p : ℝ) ^ (m - (r + 1)) :=
        mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hp1 _)) (pow_nonneg hp0 _)
      have hnn2 : 0 ≤ (m.choose r : ℝ) * (1 - (p : ℝ)) ^ r * (p : ℝ) ^ (m - r) :=
        mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hp1 _)) (pow_nonneg hp0 _)
      rw [← ENNReal.ofReal_mul hnn1, ← ENNReal.ofReal_mul hnn2,
        ← ENNReal.ofReal_add (mul_nonneg hnn1 hp0) (mul_nonneg hnn2 hp1)]; congr 1
      rcases lt_trichotomy r m with hrm | rfl | hmr
      · have hm1 : m + 1 - (r + 1) = m - r := by omega
        have hm2 : m - (r + 1) + 1 = m - r := by omega
        rw [hm1, mul_assoc _ ((p : ℝ) ^ (m - (r + 1))) (p : ℝ), ← pow_succ, hm2,
          mul_assoc _ ((1 - (p : ℝ)) ^ r) _, mul_comm ((1 - (p : ℝ)) ^ r) ((p : ℝ) ^ (m - r)),
          ← mul_assoc, mul_assoc _ ((1 - (p : ℝ)) ^ r) (1 - (p : ℝ)), ← pow_succ,
          Nat.choose_succ_succ m r, Nat.cast_add]; ring
      · simp [pow_succ]
      · simp [Nat.choose_eq_zero_of_lt (by omega : m < r + 1),
          Nat.choose_eq_zero_of_lt hmr, Nat.choose_eq_zero_of_lt (by omega : m + 1 < r + 1)]

/-- Almost surely under `recProbMeasure p`, `cographDescentDensity (n + 2)` of
`recGraphonClass ω.1 ω.2` converges to `1 - p` as `n → ∞`. -/
theorem ae_tendsto_cographDescentDensity_recGraphon (p : unitInterval) :
    ∀ᵐ ω ∂(recProbMeasure p),
      Tendsto (fun n ↦ cographDescentDensity (n + 2) (recGraphonClass ω.1 ω.2))
        atTop (𝓝 (1 - (p : ℝ))) := by
  have hbin : ∀ n : ℕ, (hn : 2 ≤ n) →
      (Permuton.annealedSampledPermLaw (recProbMeasure p)
        (fun ω ↦ recPermuton ω.1 ω.2) n (by omega)).map PatternPerm.des =
        ProbabilityTheory.binomial (n - 1) (unitInterval.symm p) := fun n hn ↦ by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    rw [annealedSampledPermLaw_recPermuton p (by omega),
      Measure.map_map Measurable.of_discrete (measurable_recSepPerm (m + 1)),
      show PatternPerm.des ∘ (fun c : ΩMarkov ↦ recSepPerm c (m + 1)) =
        fun c ↦ (recTreePath c m).minusCount from funext fun c ↦ by
          simp [recSepPerm_succ, ← evalPerm_recTreePath, SignedIncBinTree.des_evalPerm],
      Nat.succ_sub_one, map_recTreePath_minusCount]
  have hperm := Permuton.ae_tendsto_descentDensity_of_map_des_eq_binomial
    measurable_recPermuton (unitInterval.symm p) hbin
  have hbridge : ∀ᵐ ω ∂(recProbMeasure p), ∀ n : ℕ,
      cographDescentDensity (n + 2) (recGraphonClass ω.1 ω.2) =
        (recPermuton ω.1 ω.2).descentDensity (n + 2) :=
    ae_all_iff.mpr fun n ↦ (ae_cographDescentDensity_recGraphonClass p (n := n + 2)
      (by omega)).mono fun ω hω ↦ hω.trans ((recPermuton ω.1 ω.2).descentDensity_eq_integral
        (by omega)).symm
  filter_upwards [hperm, hbridge] with ω hω heq
  simpa only [unitInterval.coe_symm_eq] using hω.congr fun n ↦ (heq n).symm

/-! ### 2. Split Density Non-Vanishing and Proposition 1.12 (`prop:singularity_graphs`) -/

/-- Almost surely under `recProbMeasure p`, `cographSplitDensity (n + 1) (recGraphonClass ω.1 ω.2)`
does not converge to `0`. -/
theorem ae_not_tendsto_cographSplitDensity_zero_recGraphon (p : unitInterval) :
    ∀ᵐ ω ∂(recProbMeasure p),
      ¬ Tendsto (fun n ↦ cographSplitDensity (n + 1) (recGraphonClass ω.1 ω.2))
        atTop (𝓝 0) := by
  have hfst : MeasurePreserving Prod.fst (recProbMeasure p)
      (Measure.infinitePi fun _ : ℕ ↦ unitUniformMeasure) :=
    ⟨measurable_fst, map_fst_recProbMeasure p⟩
  have hev : MeasurePreserving (fun u : ℕ → ℝ ↦ u 1)
      (Measure.infinitePi fun _ : ℕ ↦ unitUniformMeasure) unitUniformMeasure :=
    ⟨measurable_pi_apply 1, Measure.infinitePi_map_eval _ 1⟩
  filter_upwards [(hev.comp hfst).quasiMeasurePreserving.ae ae_mem_Ioo_unitUniformMeasure]
    with ω hu1
  let u₁ : ℝ := ω.1 1
  have hu1' : u₁ ∈ Set.Ioo (0 : ℝ) 1 := hu1
  let c : ℝ := min u₁ (1 - u₁)
  have hc_pos : 0 < c := lt_min hu1'.1 (sub_pos.mpr hu1'.2)
  have hsplit_lb : ∀ n : ℕ, ∃ e : ℝ, 0 ≤ e ∧ e ^ 2 ≤ ((n + 1 : ℕ) : ℝ)⁻¹ ∧
      c - e ≤ cographSplitDensity (n + 1) (recGraphonClass ω.1 ω.2) := fun n ↦ by
    let k := n + 1; let μIk := Measure.pi fun _ : Fin k ↦ (volume : Measure I)
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos n)
    let g : I → ℝ := fun t ↦ (if (t : ℝ) < u₁ then (1 : ℝ) else 0) - u₁
    have hg_m : Measurable g :=
      (Measurable.ite (measurableSet_lt measurable_subtype_coe measurable_const)
        measurable_const measurable_const).sub measurable_const
    have hg_bd : ∀ t : I, |g t| ≤ 1 := fun t ↦ by
      dsimp only [g]; split_ifs <;> exact abs_le.mpr ⟨by linarith [hu1'.2], by linarith [hu1'.1]⟩
    have hg_int : ∫ t : I, g t ∂(volume : Measure I) = 0 := by
      let u₀ : I := ⟨u₁, hu1'.1.le, hu1'.2.le⟩
      have hind_eq : (fun t : I ↦ if (t : ℝ) < u₁ then (1 : ℝ) else 0) =
          (Set.Iio u₀).indicator (fun _ ↦ (1 : ℝ)) := funext fun t ↦ by
        by_cases h : (t : ℝ) < u₁
        · rw [ite_eq_left h, Set.indicator_of_mem (Subtype.coe_lt_coe.mp h)]
        · rw [ite_eq_right h, Set.indicator_of_notMem (mt Subtype.coe_lt_coe.mpr h)]
      have hm_ind : Integrable (fun t : I ↦ if (t : ℝ) < u₁ then (1 : ℝ) else 0)
          (volume : Measure I) := Integrable.of_bound
        ((Measurable.ite (measurableSet_lt measurable_subtype_coe measurable_const)
          measurable_const measurable_const).aestronglyMeasurable) 1
        (Eventually.of_forall fun t ↦ by rw [Real.norm_eq_abs]; split_ifs <;> norm_num)
      rw [integral_sub hm_ind (integrable_const u₁), hind_eq, integral_indicator_const _
        measurableSet_Iio, smul_eq_mul, mul_one, measureReal_def, unitInterval.volume_Iio,
        ENNReal.toReal_ofReal (show 0 ≤ (u₀ : ℝ) from hu1'.1.le), integral_const, probReal_univ,
        smul_eq_mul, one_mul, sub_self]
    let Z : Fin k → (Fin k → I) → ℝ := fun i x ↦ g (x i)
    have hZ_m : ∀ i : Fin k, Measurable (Z i) := fun i ↦ hg_m.comp (measurable_pi_apply i)
    have hZ_bd : ∀ i x, |Z i x| ≤ 1 := fun i x ↦ hg_bd (x i)
    have hZ_mean : ∀ i : Fin k, ∫ x, Z i x ∂μIk = 0 := fun i ↦ by
      have hmp := measurePreserving_eval (fun _ : Fin k ↦ (volume : Measure I)) i
      rw [← hmp.map_eq] at hg_int
      exact (integral_map hmp.measurable.aemeasurable hg_m.aestronglyMeasurable).symm.trans hg_int
    let B : (Fin k → I) → Finset (Fin k) := fun x ↦ Finset.univ.filter fun i ↦ (x i : ℝ) < u₁
    let r : (Fin k → I) → ℝ := fun x ↦ ((B x).card : ℝ) / (k : ℝ)
    have hr_sub : ∀ x, r x - u₁ = (k : ℝ)⁻¹ * ∑ i : Fin k, Z i x := fun x ↦ by
      have hcard : ((B x).card : ℝ) = ∑ i : Fin k, if (x i : ℝ) < u₁ then (1 : ℝ) else 0 := by
        dsimp only [B]; rw [Finset.card_filter]
        simp only [Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
      rw [show r x = (k : ℝ)⁻¹ * ((B x).card : ℝ) from by
          dsimp only [r]; rw [div_eq_mul_inv, mul_comm], hcard]
      simp_rw [Z, g, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_sub, ← mul_assoc, inv_mul_cancel₀ hk_pos.ne', one_mul]
    have hr_m : Measurable (fun x ↦ r x - u₁) := by
      rw [show (fun x ↦ r x - u₁) = fun x ↦ (k : ℝ)⁻¹ * ∑ i : Fin k, Z i x from funext hr_sub]
      exact measurable_const.mul (Finset.measurable_sum _ fun i _ ↦ hZ_m i)
    have hr_abs_int : Integrable (fun x ↦ |r x - u₁|) μIk := Integrable.of_bound
      (continuous_abs.measurable.comp hr_m).aestronglyMeasurable 1 (Eventually.of_forall fun x ↦ by
        have hr0 : 0 ≤ r x := div_nonneg (Nat.cast_nonneg _) hk_pos.le
        have hr1 : r x ≤ 1 := div_le_one_of_le₀
          (Nat.cast_le.mpr ((Finset.card_le_univ _).trans_eq (Fintype.card_fin k))) hk_pos.le
        rw [Real.norm_eq_abs, abs_abs]
        exact abs_le.mpr ⟨by linarith [hu1'.2], by linarith [hu1'.1]⟩)
    have hr_sq_int : Integrable (fun x ↦ (r x - u₁) ^ 2) μIk := Integrable.of_bound
      ((continuous_pow 2).measurable.comp hr_m).aestronglyMeasurable 1
      (Eventually.of_forall fun x ↦ by
        have hr0 : 0 ≤ r x := div_nonneg (Nat.cast_nonneg _) hk_pos.le
        have hr1 : r x ≤ 1 := div_le_one_of_le₀
          (Nat.cast_le.mpr ((Finset.card_le_univ _).trans_eq (Fintype.card_fin k))) hk_pos.le
        have hbd : |r x - u₁| ≤ 1 := abs_le.mpr ⟨by linarith [hu1'.2], by linarith [hu1'.1]⟩
        rw [Real.norm_eq_abs, abs_pow, sq]
        exact (mul_le_of_le_one_left (abs_nonneg _) hbd).trans hbd)
    have hsq_le : (∫ x, |r x - u₁| ∂μIk) ^ 2 ≤ ∫ x, (r x - u₁) ^ 2 ∂μIk := by
      let m := ∫ x, |r x - u₁| ∂μIk
      have hnn : 0 ≤ ∫ x, (|r x - u₁| - m) ^ 2 ∂μIk := integral_nonneg fun _ ↦ sq_nonneg _
      have hint_sub : Integrable (fun x ↦ (r x - u₁) ^ 2 - 2 * m * |r x - u₁|) μIk :=
        hr_sq_int.sub (hr_abs_int.const_mul _)
      have hexp : ∫ x, (|r x - u₁| - m) ^ 2 ∂μIk =
          (∫ x, (r x - u₁) ^ 2 ∂μIk) - 2 * m * m + m ^ 2 := by
        have hfn : (fun x ↦ (|r x - u₁| - m) ^ 2) =
            fun x ↦ ((r x - u₁) ^ 2 - 2 * m * |r x - u₁|) + m ^ 2 := funext fun x ↦ by
          rw [← sq_abs (r x - u₁)]; ring
        rw [hfn, integral_add hint_sub (integrable_const _),
          integral_sub hr_sq_int (hr_abs_int.const_mul _), integral_const_mul,
          integral_const, probReal_univ, smul_eq_mul, one_mul]
      linarith
    have hl2 : ∫ x, (r x - u₁) ^ 2 ∂μIk ≤ (k : ℝ)⁻¹ := by
      have hprod_int : ∀ i j : Fin k, Integrable (fun x ↦ Z i x * Z j x) μIk := fun i j ↦
        Integrable.of_bound ((hZ_m i).mul (hZ_m j)).aestronglyMeasurable 1
          (Eventually.of_forall fun x ↦ by
            rw [Real.norm_eq_abs, abs_mul]
            exact (mul_le_of_le_one_right (abs_nonneg _) (hZ_bd j x)).trans (hZ_bd i x))
      have hsum_ij : ∀ i : Fin k, (∑ j : Fin k, ∫ x, Z i x * Z j x ∂μIk) ≤ 1 := fun i ↦ by
        rw [Finset.sum_eq_single i]
        · refine (integral_mono (hprod_int i i) (integrable_const (1 : ℝ)) fun x ↦ ?_).trans_eq
            (by simp)
          calc Z i x * Z i x ≤ |Z i x * Z i x| := le_abs_self _
            _ = |Z i x| * |Z i x| := abs_mul _ _
            _ ≤ 1 := (mul_le_of_le_one_right (abs_nonneg _) (hZ_bd i x)).trans (hZ_bd i x)
        · intro j _ hji
          have hind : IndepFun (Z i) (Z j) μIk :=
            ((iIndepFun_pi (μ := fun _ : Fin k ↦ (volume : Measure I))
              (fun _ ↦ measurable_id.aemeasurable)).indepFun hji.symm).comp hg_m hg_m
          rw [hind.integral_fun_mul_eq_mul_integral (hZ_m i).aestronglyMeasurable
            (hZ_m j).aestronglyMeasurable, hZ_mean i, zero_mul]
        · intro h; exact absurd (Finset.mem_univ i) h
      have hsq_eq : (fun x ↦ (r x - u₁) ^ 2) =
          fun x ↦ (k : ℝ)⁻¹ ^ 2 * ∑ i : Fin k, ∑ j : Fin k, Z i x * Z j x := funext fun x ↦ by
        rw [hr_sub x, mul_pow, sq (∑ i : Fin k, Z i x), Finset.sum_mul_sum]
      rw [hsq_eq, integral_const_mul, integral_finsetSum _ fun i _ ↦
          integrable_finsetSum _ fun j _ ↦ hprod_int i j]
      simp_rw [integral_finsetSum _ fun j _ ↦ hprod_int _ j]
      have hle_sum : (∑ i : Fin k, ∑ j : Fin k, ∫ x, Z i x * Z j x ∂μIk) ≤ (k : ℝ) := by
        calc ∑ i : Fin k, ∑ j : Fin k, ∫ x, Z i x * Z j x ∂μIk
            ≤ ∑ _i : Fin k, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ hsum_ij i
          _ = (k : ℝ) := by simp
      calc (k : ℝ)⁻¹ ^ 2 * ∑ i : Fin k, ∑ j : Fin k, ∫ x, Z i x * Z j x ∂μIk
          ≤ (k : ℝ)⁻¹ ^ 2 * (k : ℝ) := mul_le_mul_of_nonneg_left hle_sum (by positivity)
        _ = (k : ℝ)⁻¹ := by field_simp [hk_pos.ne']
    have hne_x : ∀ᵐ x : Fin k → I ∂μIk, ∀ i : Fin k, (x i : ℝ) ≠ u₁ :=
      ae_all_iff.mpr fun i ↦ (measurePreserving_eval (fun _ : Fin k ↦ (volume : Measure I))
        i).quasiMeasurePreserving.ae (by
          simpa [Subtype.ext_iff] using
            Measure.ae_ne (volume : Measure I) (⟨u₁, hu1'.1.le, hu1'.2.le⟩ : I))
    have hae_le : (fun x ↦ c - |r x - u₁|) ≤ᵐ[μIk]
        fun x ↦ (k : ℝ)⁻¹ * ((sampledRecGraph ω.1 ω.2 x).maxHomogeneousCutSide : ℝ) := by
      filter_upwards [hne_x] with x hx
      have hcut : (∀ i ∈ B x, ∀ j ∉ B x, ¬ (sampledRecGraph ω.1 ω.2 x).Adj i j) ∨
          (∀ i ∈ B x, ∀ j ∉ B x, (sampledRecGraph ω.1 ω.2 x).Adj i j) := by
        have hstep : ∀ i ∈ B x, ∀ j ∉ B x,
            x i < x j ∧ recFirstIdx ω.1 (x j : ℝ) (x i : ℝ) = (1 : ℕ) := fun i hi j hj ↦ by
          have hxi : (x i : ℝ) < u₁ := (Finset.mem_filter.mp hi).2
          have hxj : u₁ < (x j : ℝ) := lt_of_le_of_ne
            (not_lt.mp fun h ↦ hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h⟩)) (hx j).symm
          have hmem : ω.1 1 ∈ recInterval (x j : ℝ) (x i : ℝ) := by
            rw [recInterval_def, Set.mem_Ioc, min_eq_right (hxi.trans hxj).le,
              max_eq_left (hxi.trans hxj).le]; exact ⟨hxi, hxj.le⟩
          exact ⟨Subtype.coe_lt_coe.mp (hxi.trans hxj),
            le_antisymm (recFirstIdx_le_of_mem _ le_rfl hmem) (one_le_recFirstIdx _ _ _)⟩
        cases hs1 : ω.2 1
        · refine Or.inr fun i hi j hj ↦ ?_
          obtain ⟨hlt, hidx⟩ := hstep i hi j hj
          rw [sampledRecGraph_adj]
          exact Or.inl ⟨hlt, (recRel_def _ _ _ _).mpr
            ⟨(x j).2, (x i).2, 1, hidx, Or.inr ⟨Subtype.coe_lt_coe.mp hlt, hs1⟩⟩⟩
        · refine Or.inl fun i hi j hj hadj ↦ ?_
          obtain ⟨hlt, hidx⟩ := hstep i hi j hj
          rw [sampledRecGraph_adj] at hadj
          rcases hadj with ⟨_, hrec⟩ | ⟨hji, _⟩
          · rw [recRel_def] at hrec
            rcases hrec with ⟨_, _, m, hm, ⟨hji, _⟩ | ⟨_, hsf⟩⟩
            · exact hlt.asymm (Subtype.coe_lt_coe.mp hji)
            · rw [← ENat.natCast_inj.mp (hidx.symm.trans hm)] at hsf
              exact Bool.noConfusion (hs1.symm.trans hsf)
          · exact hlt.asymm hji
      have hcard_le : (B x).card ≤ k := (Finset.card_le_univ _).trans_eq (Fintype.card_fin k)
      have hmin_r : c - |r x - u₁| ≤ min (r x) (1 - r x) := by
        have ha := abs_le.mp (le_rfl : |r x - u₁| ≤ |r x - u₁|)
        exact le_min (by linarith [min_le_left u₁ (1 - u₁), ha.1])
          (by linarith [min_le_right u₁ (1 - u₁), ha.2])
      have hmin_cast : min (r x) (1 - r x) =
          (k : ℝ)⁻¹ * ((min (B x).card (k - (B x).card) : ℕ) : ℝ) := by
        rw [Nat.cast_min, Nat.cast_sub hcard_le, mul_min_of_nonneg _ _ (inv_nonneg.mpr hk_pos.le)]
        congr 1
        · simp [r, div_eq_mul_inv, mul_comm]
        · rw [mul_sub, inv_mul_cancel₀ hk_pos.ne']; simp [r, div_eq_mul_inv, mul_comm]
      exact hmin_r.trans (hmin_cast ▸ mul_le_mul_of_nonneg_left (Nat.cast_le.mpr
        (SimpleGraph.le_maxHomogeneousCutSide_of_isHomogeneousCut hcut)) (inv_nonneg.mpr hk_pos.le))
    have hcut_int : Integrable (fun x : Fin k → I ↦
        ((sampledRecGraph ω.1 ω.2 x).maxHomogeneousCutSide : ℝ)) μIk := by
      classical
      rw [show (fun x : Fin k → I ↦ ((sampledRecGraph ω.1 ω.2 x).maxHomogeneousCutSide : ℝ)) =
          fun x ↦ ∑ H : SimpleGraph (Fin k), (H.maxHomogeneousCutSide : ℝ) *
            TauCeti.DenseGraphLimits.indHomIntegrand H (recGraphon ω.1 ω.2) x by
        ext x; simp_rw [indHomIntegrand_recGraphon]
        rw [Finset.sum_eq_single (sampledRecGraph ω.1 ω.2 x) (fun H _ hne ↦ by simp [hne])
          (fun h ↦ absurd (Finset.mem_univ _) h)]; simp]
      exact integrable_finsetSum _ fun H _ ↦
        (TauCeti.DenseGraphLimits.integrable_indHomIntegrand H (recGraphon ω.1 ω.2)).const_mul _
    refine ⟨∫ x, |r x - u₁| ∂μIk, integral_nonneg fun _ ↦ abs_nonneg _, hsq_le.trans hl2, ?_⟩
    rw [cographSplitDensity_of_ne_zero (Nat.succ_ne_zero n),
      sum_mul_indHomDensityOnSpace_recGraphonClass, ← integral_const_mul]
    calc c - ∫ x, |r x - u₁| ∂μIk
        = ∫ x, (c - |r x - u₁|) ∂μIk := by
          rw [integral_sub (integrable_const c) hr_abs_int, integral_const, probReal_univ,
            smul_eq_mul, one_mul]
      _ ≤ ∫ x, (k : ℝ)⁻¹ * ((sampledRecGraph ω.1 ω.2 x).maxHomogeneousCutSide : ℝ) ∂μIk :=
          integral_mono_ae ((integrable_const c).sub hr_abs_int) (hcut_int.const_mul _) hae_le
  intro htend
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt (pow_pos (half_pos hc_pos) 2)
  obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp htend (c / 2) (half_pos hc_pos)
  let n := max N M
  obtain ⟨e, he0, he2, hlb⟩ := hsplit_lb n
  have hinv_lt : ((n + 1 : ℕ) : ℝ)⁻¹ < (c / 2) ^ 2 := by
    have hle : ((N + 1 : ℕ) : ℝ) ≤ ((n + 1 : ℕ) : ℝ) :=
      Nat.cast_le.mpr (Nat.succ_le_succ (le_max_left N M))
    have hN1 : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos N)
    exact (inv_anti₀ hN1 hle).trans_lt (by simpa [one_div] using hN)
  have he_lt : e < c / 2 := (pow_lt_pow_iff_left₀ he0 (half_pos hc_pos).le
    (by decide : 2 ≠ 0)).mp (he2.trans_lt hinv_lt)
  have hM_lt := hM n (le_max_right N M)
  rw [Real.dist_eq, sub_zero,
    abs_of_nonneg (cographSplitDensity_nonneg (n + 1) (recGraphonClass ω.1 ω.2))] at hM_lt
  linarith

private lemma mutuallySingular_of_ae_disjoint_sets {α : Type*} [MeasurableSpace α]
    {μ ν : Measure α} {S T : Set α} (hT : MeasurableSet T)
    (hdisj : T ⊆ Sᶜ) (hμ : ∀ᵐ x ∂μ, x ∈ S) (hν : ∀ᵐ x ∂ν, x ∈ T) :
    μ.MutuallySingular ν :=
  ⟨T, hT, measure_mono_null hdisj (ae_iff.mp hμ), ae_iff.mp hν⟩

/-- **Proposition 1.12 (`prop:singularity_graphs`)**: for fixed `p ≠ q` in `(0, 1)`, the four
distributions of `W^{rec}_p`, `W^{rec}_q`, `W^{Br}_p`, and `W^{Br}_q` on `GraphonSpaceI` are
pairwise mutually singular. -/
theorem prop_singularity_graphs {p q : unitInterval} (hp₀ : 0 < (p : ℝ)) (hp₁ : (p : ℝ) < 1)
    (hq₀ : 0 < (q : ℝ)) (hq₁ : (q : ℝ) < 1) (hpq : (p : ℝ) ≠ (q : ℝ)) :
    (recCographonLawMeas p).MutuallySingular (recCographonLawMeas q) ∧
    (recCographonLawMeas p).MutuallySingular (brownianCographonLawMeas q) ∧
    (brownianCographonLawMeas p).MutuallySingular (recCographonLawMeas q) ∧
    (brownianCographonLawMeas p).MutuallySingular (brownianCographonLawMeas q) ∧
    (recCographonLawMeas p).MutuallySingular (brownianCographonLawMeas p) ∧
    (recCographonLawMeas q).MutuallySingular (brownianCographonLawMeas q) := by
  let Sdesc (r : ℝ) : Set TauCeti.DenseGraphLimits.GraphonSpaceI :=
    {W | Tendsto (fun n ↦ cographDescentDensity (n + 2) W) atTop (𝓝 r)}
  have hSdesc_m : ∀ r : ℝ, MeasurableSet (Sdesc r) := fun r ↦
    measurableSet_tendsto (𝓝 r) fun n ↦ (continuous_cographDescentDensity (n + 2)).measurable
  let Ssplit0 : Set TauCeti.DenseGraphLimits.GraphonSpaceI :=
    {W | Tendsto (fun n ↦ cographSplitDensity (n + 1) W) atTop (𝓝 0)}
  have hSsplit0_m : MeasurableSet Ssplit0 :=
    measurableSet_tendsto (𝓝 0) fun n ↦ (continuous_cographSplitDensity (n + 1)).measurable
  have hrec_desc : ∀ r : unitInterval, ∀ᵐ W ∂(recCographonLawMeas r), W ∈ Sdesc (1 - (r : ℝ)) :=
    fun r ↦ by
      rw [recCographonLawMeas_def]
      exact (ae_map_iff measurable_recGraphonClass.aemeasurable (hSdesc_m _)).mpr
        (ae_tendsto_cographDescentDensity_recGraphon r)
  have hbr_desc : ∀ r : unitInterval,
      ∀ᵐ W ∂(brownianCographonLawMeas r), W ∈ Sdesc (1 - (r : ℝ)) := fun r ↦ by
    rw [brownianCographonLawMeas_def]
    exact (ae_map_iff measurable_brownianSeparableGraphonClass.aemeasurable (hSdesc_m _)).mpr
      (ae_tendsto_cographDescentDensity_brownianSeparable r)
  have hrec_split : ∀ r : unitInterval, ∀ᵐ W ∂(recCographonLawMeas r), W ∈ Ssplit0ᶜ := fun r ↦ by
    rw [recCographonLawMeas_def]
    exact (ae_map_iff measurable_recGraphonClass.aemeasurable hSsplit0_m.compl).mpr
      (ae_not_tendsto_cographSplitDensity_zero_recGraphon r)
  have hbr_split : ∀ {r : unitInterval}, 0 < (r : ℝ) → (r : ℝ) < 1 →
      ∀ᵐ W ∂(brownianCographonLawMeas r), W ∈ Ssplit0 := fun hr₀ hr₁ ↦ by
    rw [brownianCographonLawMeas_def]
    exact (ae_map_iff measurable_brownianSeparableGraphonClass.aemeasurable hSsplit0_m).mpr
      (ae_tendsto_cographSplitDensity_brownianSeparable hr₀ hr₁)
  have hne : 1 - (p : ℝ) ≠ 1 - (q : ℝ) := fun h ↦ hpq (by linarith)
  have hdisj : Sdesc (1 - (q : ℝ)) ⊆ (Sdesc (1 - (p : ℝ)))ᶜ := fun _ hq hp ↦
    hne (tendsto_nhds_unique hp hq)
  exact ⟨mutuallySingular_of_ae_disjoint_sets (hSdesc_m _) hdisj (hrec_desc p) (hrec_desc q),
    mutuallySingular_of_ae_disjoint_sets (hSdesc_m _) hdisj (hrec_desc p) (hbr_desc q),
    mutuallySingular_of_ae_disjoint_sets (hSdesc_m _) hdisj (hbr_desc p) (hrec_desc q),
    mutuallySingular_of_ae_disjoint_sets (hSdesc_m _) hdisj (hbr_desc p) (hbr_desc q),
    mutuallySingular_of_ae_disjoint_sets hSsplit0_m (fun _ h ↦ not_not.mpr h)
      (hrec_split p) (hbr_split hp₀ hp₁),
    mutuallySingular_of_ae_disjoint_sets hSsplit0_m (fun _ h ↦ not_not.mpr h)
      (hrec_split q) (hbr_split hq₀ hq₁)⟩

end Papers.arxiv_2306_04278
