module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Prathamesh Mayekar, Jonathan Scarlett,
   Vincent Y. F. Tan, "Communication-Constrained Bandits under Additive Gaussian Noise",
   arXiv:2304.12680 (v1), https://arxiv.org/abs/2304.12680. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2304_12680.Defs
public import Papers.arxiv_2304_12680.InformationBounds

import PaperLib.MeasureTheory.Measure.QuasiInvariantMap
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Information-Theoretic Minimax Regret Lower Bound

This module formalizes Section 3 and Appendix B of Mayekar, Scarlett, and Tan
(`arXiv:2304.12680v1`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

* **Rademacher arm reward distributions** (`rademacherArmDist`,
  `isArmRewardDist_rademacherArmDist`): $\pm 1$-valued arm distributions with mean
  $\mu \in [-1, 1]$, belonging to `IsArmRewardDist B` for $B \ge 1$ via Hoeffding's lemma.
* **Small-horizon $c_1 K B$ lower bound** (`exists_regret_ge_mul_arms_bound`, Appendix B lines
  1061–1068): worst-case regret at least $\frac{1}{3} K B$ whenever $K \ge 2$ and $T \ge \lfloor K/2
  \rfloor$, proved by coupling $K$ deterministic single-good-arm instances to the uniform-$-B$
  reference instance over the first $\lfloor K/2 \rfloor$ rounds.
* **Information-theoretic $\sqrt{K T / (\frac{1}{2}\log_2(1 + \mathrm{SNR}) \wedge 1)}$ lower
  bound** (`exists_regret_ge_info_bound`, Appendix B lines 1073–1197): multi-instance hypothesis
  test combining Pinsker's inequality, Lemma B.1 (`klDiv_transcriptLaw_le_sum_lintegral`), and
  the Rademacher AWGN channel bound (`klDiv_rademacher_awgn_le`) under the unconditional power
  constraint (`SatisfiesPowerConstraint`).
* **Theorem 3.1 (`\ref{t:lb}`) and Corollary 3.2** (`minimax_regret_lower_bound`,
  `minimax_regret_lower_bound_snr`, `minimax_regret_lower_bound_nonvacuous`): minimax regret lower
  bounds over all measurable randomized bandit algorithms, side-information spaces, and
  unconditional-power-constrained memoryless encoders.
-/

@[expose] public section

namespace Papers.arxiv_2304_12680

open MeasureTheory ProbabilityTheory InformationTheory Real Set Filter
open scoped ENNReal NNReal BigOperators Topology

/-! ### Rademacher arm reward distributions on `[-1, 1]` -/

section RademacherArms

/-- Two-point Rademacher reward distribution supported on `{-1, 1}` with mean `μ ∈ [-1, 1]`. -/
noncomputable def rademacherArmDist (μ : ℝ) : Measure ℝ :=
  ENNReal.ofReal ((1 + μ) / 2) • Measure.dirac 1 +
    ENNReal.ofReal ((1 - μ) / 2) • Measure.dirac (-1)

theorem isProbabilityMeasure_rademacherArmDist {μ : ℝ} (hμ : |μ| ≤ 1) :
    IsProbabilityMeasure (rademacherArmDist μ) := by
  refine ⟨?_⟩
  simp only [rademacherArmDist, add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one]
  rw [← ENNReal.ofReal_add (by linarith [(abs_le.mp hμ).1]) (by linarith [(abs_le.mp hμ).2]),
    show (1 + μ) / 2 + (1 - μ) / 2 = 1 by ring]; norm_num

private lemma integral_rademacherArmDist {μ : ℝ} (hμ : |μ| ≤ 1) (g : ℝ → ℝ) :
    ∫ x, g x ∂(rademacherArmDist μ) = ((1 + μ) / 2) * g 1 + ((1 - μ) / 2) * g (-1) := by
  rw [rademacherArmDist, integral_add_measure, integral_smul_measure,
    integral_smul_measure, integral_dirac, integral_dirac]
  · simp [ENNReal.toReal_ofReal (by linarith [(abs_le.mp hμ).1] : 0 ≤ (1 + μ) / 2),
      ENNReal.toReal_ofReal (by linarith [(abs_le.mp hμ).2] : 0 ≤ (1 - μ) / 2)]
  · exact (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  · exact (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top

theorem armMean_rademacherArmDist {μ : ℝ} (hμ : |μ| ≤ 1) :
    armMean (rademacherArmDist μ) = μ := by
  rw [armMean_def, integral_rademacherArmDist hμ]; ring

theorem isArmRewardDist_rademacherArmDist {B μ : ℝ} (hB : 1 ≤ B) (hμ : |μ| ≤ 1) :
    IsArmRewardDist B (rademacherArmDist μ) where
  isProb := isProbabilityMeasure_rademacherArmDist hμ
  subgaussian_centered := by
    have : IsProbabilityMeasure (rademacherArmDist μ) := isProbabilityMeasure_rademacherArmDist hμ
    have hae : ∀ᵐ x ∂(rademacherArmDist μ), x ∈ Set.Icc (-1 : ℝ) 1 := by
      rw [ae_iff]; simp [rademacherArmDist]
    have hsg := ProbabilityTheory.hasSubgaussianMGF_of_mem_Icc (a := -1) (b := 1)
      aemeasurable_id hae
    have hv : (‖(1 : ℝ) - (-1 : ℝ)‖₊ / 2) ^ 2 = (1 : ℝ≥0) := by ext; norm_num
    rwa [hv] at hsg
  second_moment_le := by
    rw [integral_rademacherArmDist hμ]; nlinarith

theorem integral_sq_rademacherArmDist_zero (g : ℝ → ℝ) :
    ∫ x, g x ^ 2 ∂(rademacherArmDist 0) = (2⁻¹ : ℝ) * (g 1 ^ 2 + g (-1) ^ 2) := by
  rw [integral_rademacherArmDist (by simp)]; ring

theorem channelOutDist_rademacher_eq {Ωalg S : Type*} [MeasurableSpace Ωalg] [MeasurableSpace S]
    {K T : ℕ} {B : ℝ} (sch : ChannelScheme Ωalg K S T) (ν : BanditInstance K B)
    (vNoise : ℝ≥0) (t : Fin T) (k : Fin K) (s : S) {μ : ℝ}
    (hk : ν.armDist k = rademacherArmDist μ) :
    channelOutDist sch ν vNoise t k s =
      ENNReal.ofReal ((1 + μ) / 2) • gaussianReal (sch.enc t 1 s) vNoise +
        ENNReal.ofReal ((1 - μ) / 2) • gaussianReal (sch.enc t (-1) s) vNoise := by
  have hm : Measurable (fun xz : ℝ × ℝ ↦ sch.enc t xz.1 s + xz.2) :=
    ((sch.measurable_enc t).comp (measurable_fst.prodMk measurable_const)).add measurable_snd
  refine Measure.ext fun A hA ↦ ?_
  have hshift (x : ℝ) :
      (gaussianReal 0 vNoise) (Prod.mk x ⁻¹' (fun xz : ℝ × ℝ ↦ sch.enc t xz.1 s + xz.2) ⁻¹' A) =
        gaussianReal (sch.enc t x s) vNoise A := by
    have hmap : (gaussianReal 0 vNoise).map (fun z : ℝ ↦ sch.enc t x s + z) =
        gaussianReal (sch.enc t x s) vNoise := by
      rw [← add_zero (sch.enc t x s), ← zero_add (sch.enc t x s)]
      simpa [add_comm] using (gaussianReal_add_const (μ := (0 : ℝ)) (v := vNoise)
        (⟨aemeasurable_id, Measure.map_id⟩ :
          HasLaw id (gaussianReal 0 vNoise) (gaussianReal 0 vNoise))
        (sch.enc t x s)).map_eq
    rw [← hmap, Measure.map_apply (by fun_prop) hA]; rfl
  rw [channelOutDist_def, hk, rademacherArmDist, Measure.map_apply hm hA,
    Measure.prod_apply (hm hA), lintegral_add_measure, lintegral_smul_measure,
    lintegral_smul_measure, lintegral_dirac, lintegral_dirac, add_apply, smul_apply, smul_apply,
    hshift 1, hshift (-1)]

end RademacherArms

/-! ### Small-horizon `c₁ * K * B` lower bound (Appendix B, lines 1061–1068) -/

section SmallHorizonBound

private lemma integrable_finset_sum_helper {α ι : Type*} [MeasurableSpace α]
    (μ : Measure α) (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun a ↦ ∑ i ∈ s, f i a) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_helper {α ι : Type*} [MeasurableSpace α]
    (μ : Measure α) (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ a, ∑ i ∈ s, f i a ∂μ = ∑ i ∈ s, ∫ a, f i a ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_finset_sum_helper μ s f fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma prob_sum_arm_eq_one {Ωalg S : Type*} [MeasurableSpace Ωalg] [MeasurableSpace S]
    {K T : ℕ} {B : ℝ} (sch : ChannelScheme Ωalg K S T)
    (ρ : BanditInstance K B) (vNoise : ℝ≥0) (t : Fin T) :
    ∑ k : Fin K, (@protocolMeasure Ωalg _ K T 1 B sch.μalg sch.isProb_alg ρ vNoise).real
      {ω | chosenArm sch.alg sch.enc t ω = k} = 1 := by
  have : IsProbabilityMeasure sch.μalg := sch.isProb_alg
  have : IsProbabilityMeasure (protocolMeasure (T := T) sch.μalg ρ vNoise) :=
    isProbabilityMeasure_protocolMeasure _ _ _
  have htot : (∑ k ∈ (Finset.univ : Finset (Fin K)),
      (protocolMeasure (T := T) sch.μalg ρ vNoise)
        {ω | chosenArm sch.alg sch.enc t ω = k}) = 1 := by
    rw [← measure_biUnion_finset
      (fun _ _ _ _ hij ↦ Set.disjoint_left.mpr fun _ hi hj ↦ hij (Eq.trans (Eq.symm hi) hj))
      (fun _ _ ↦ measurableSet_eq_fun (measurable_chosenArm sch t) measurable_const),
      show (⋃ k ∈ (Finset.univ : Finset (Fin K)),
        {ω : GameSampleSpace Ωalg K T | chosenArm sch.alg sch.enc t ω = k}) =
        Set.univ by ext ω; simp, measure_univ]
  simp only [Measure.real_def]
  rw [← ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top _ _), htot, ENNReal.toReal_one]

private noncomputable def negConstInstance (K : ℕ) (B : ℝ) : BanditInstance K B where
  armDist _ := Measure.dirac (-B)
  arm_valid _ := IsArmRewardDist.of_dirac (by ring_nf; exact le_rfl)

private noncomputable def singleGoodInstance {K : ℕ} (B : ℝ) (i : Fin K) : BanditInstance K B where
  armDist k := if k = i then Measure.dirac B else Measure.dirac (-B)
  arm_valid k := by
    split_ifs
    · exact IsArmRewardDist.of_dirac le_rfl
    · exact IsArmRewardDist.of_dirac (by ring_nf; exact le_rfl)

private lemma singleGoodInstance_gap {K : ℕ} [NeZero K] {B : ℝ} (hB : 0 ≤ B) (i k : Fin K) :
    (singleGoodInstance B i).gap k = if k = i then 0 else 2 * B := by
  have hmean : ∀ j : Fin K, (singleGoodInstance B i).mean j = if j = i then B else -B := fun j ↦ by
    change armMean ((singleGoodInstance B i).armDist j) = _
    simp only [singleGoodInstance, armMean_def]; split_ifs <;> simp [integral_dirac]
  have hle : (singleGoodInstance B i).mean i ≤ (singleGoodInstance B i).optimalMean :=
    Finset.le_sup' (singleGoodInstance B i).mean (Finset.mem_univ i)
  rw [hmean] at hle; simp only [↓reduceIte] at hle
  have hopt : (singleGoodInstance B i).optimalMean = B :=
    le_antisymm (Finset.sup'_le _ _ fun j _ ↦ by rw [hmean]; split_ifs <;> linarith) hle
  have hgap : (singleGoodInstance B i).gap k =
      (singleGoodInstance B i).optimalMean - (singleGoodInstance B i).mean k := rfl
  rw [hgap, hopt, hmean]; split_ifs <;> ring

private def clampArm {Ωalg : Type*} {K T : ℕ} (B : ℝ) (i : Fin K)
    (ω : GameSampleSpace Ωalg K T) : GameSampleSpace Ωalg K T :=
  (ω.1, (fun p ↦ if p.2 = i then B else ω.2.1 p, ω.2.2))

private lemma measurable_clampArm {Ωalg : Type*} [MeasurableSpace Ωalg] {K T : ℕ}
    (B : ℝ) (i : Fin K) : Measurable (clampArm (Ωalg := Ωalg) (K := K) (T := T) B i) := by
  refine measurable_fst.prodMk ((Measurable.of_eval fun p : Fin T × Fin K ↦ ?_).prodMk
    (measurable_snd.comp measurable_snd))
  split_ifs
  · exact measurable_const
  · exact (measurable_pi_apply p).comp (measurable_fst.comp measurable_snd)

private lemma map_protocolMeasure_clampArm {Ωalg : Type*} [MeasurableSpace Ωalg]
    {K T : ℕ} (μalg : Measure Ωalg) [IsProbabilityMeasure μalg]
    (B : ℝ) (vNoise : ℝ≥0) (i : Fin K) :
    (protocolMeasure (T := T) μalg (negConstInstance K B) vNoise).map (clampArm B i) =
      protocolMeasure (T := T) μalg (singleGoodInstance B i) vNoise := by
  have : ∀ k : Fin K, IsProbabilityMeasure ((negConstInstance K B).armDist k) :=
    fun k ↦ ((negConstInstance K B).arm_valid k).isProb
  have : ∀ k : Fin K, IsProbabilityMeasure ((singleGoodInstance B i).armDist k) :=
    fun k ↦ ((singleGoodInstance B i).arm_valid k).isProb
  let f : (Fin T × Fin K → ℝ) → (Fin T × Fin K → ℝ) := fun x p ↦ if p.2 = i then B else x p
  have hf : Measurable f := Measurable.of_eval fun p ↦ by
    dsimp only [f]; split_ifs; · exact measurable_const
    · exact measurable_pi_apply p
  have hpi : (Measure.pi fun p : Fin T × Fin K ↦ (negConstInstance K B).armDist p.2).map f =
      Measure.pi fun p : Fin T × Fin K ↦ (singleGoodInstance B i).armDist p.2 := by
    refine (Measure.pi_eq (μ := fun p : Fin T × Fin K ↦ (singleGoodInstance B i).armDist p.2)
      fun E hE ↦ ?_).symm
    rw [Measure.map_apply hf (MeasurableSet.univ_pi hE),
      show f ⁻¹' (Set.univ.pi E) = (Set.univ : Set (Fin T × Fin K)).pi
        (fun p ↦ if p.2 = i then {x : ℝ | B ∈ E p} else E p) by
        ext x; simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left, f]
        refine forall_congr' fun p ↦ ?_; split_ifs <;> simp,
      Measure.pi_pi]
    refine Finset.prod_congr rfl fun p _ ↦ ?_
    simp only [negConstInstance, singleGoodInstance]
    split_ifs with hp
    · by_cases hB : B ∈ E p <;> simp [hB]
    · rfl
  let P1 := Measure.pi fun p : Fin T × Fin K ↦ (negConstInstance K B).armDist p.2
  let P1' := Measure.pi fun p : Fin T × Fin K ↦ (singleGoodInstance B i).armDist p.2
  let P2 := Measure.pi fun _ : Fin T ↦ gaussianReal 0 vNoise
  have hmf : Measurable (Prod.map f id : (Fin T × Fin K → ℝ) × (Fin T → ℝ) → _) :=
    (hf.comp measurable_fst).prodMk measurable_snd
  have h23 : (P1.prod P2).map (Prod.map f id) = P1'.prod P2 := by
    refine (Measure.prod_eq fun C D hC hD ↦ ?_).symm
    rw [Measure.map_apply hmf (hC.prod hD),
      show Prod.map f id ⁻¹' (C ×ˢ D) = (f ⁻¹' C) ×ˢ D by ext xz; rfl,
      Measure.prod_prod, ← Measure.map_apply hf hC, hpi]
  change (μalg.prod (P1.prod P2)).map (clampArm B i) = μalg.prod (P1'.prod P2)
  refine (Measure.prod_eq fun A BC hA hBC ↦ ?_).symm
  rw [Measure.map_apply (measurable_clampArm B i) (hA.prod hBC),
    show clampArm (Ωalg := Ωalg) (K := K) (T := T) B i ⁻¹' (A ×ˢ BC) =
      A ×ˢ ((Prod.map f id) ⁻¹' BC) by ext ω; rfl,
    Measure.prod_prod, ← Measure.map_apply hmf hBC, h23]

private lemma simulatePrefix_clampArm_eq {Ωalg S : Type*} {K T : ℕ}
    (alg : BanditAlgorithm Ωalg K S T) (enc : MemorylessEncoder S T) (B : ℝ) (i : Fin K)
    (ω : GameSampleSpace Ωalg K T) (m : ℕ) (hm : m ≤ T)
    (havoid : ∀ s : Fin T, s.val < m → chosenArm alg enc s ω ≠ i) :
    ∀ (n : ℕ) (hn : n ≤ m),
      simulatePrefix alg enc (clampArm B i ω) n (hn.trans hm) =
        simulatePrefix alg enc ω n (hn.trans hm) := by
  intro n; induction n with
  | zero => intro _; funext j; exact Fin.elim0 j
  | succ r ih =>
    intro hr
    have hprev := ih (Nat.le_of_succ_le hr)
    funext j
    change (if hj : j.val < r then
        simulatePrefix alg enc (clampArm B i ω) r ((Nat.le_of_succ_le hr).trans hm) ⟨j.val, hj⟩
      else
        let t : Fin T := ⟨r, hr.trans hm⟩
        let a := alg.arm t (clampArm B i ω).1
          (simulatePrefix alg enc (clampArm B i ω) r ((Nat.le_of_succ_le hr).trans hm))
        (a, enc t ((clampArm B i ω).2.1 (t, a))
          (alg.sideInfo t (clampArm B i ω).1
            (simulatePrefix alg enc (clampArm B i ω) r ((Nat.le_of_succ_le hr).trans hm))) +
          (clampArm B i ω).2.2 t)) =
      (if hj : j.val < r then
        simulatePrefix alg enc ω r ((Nat.le_of_succ_le hr).trans hm) ⟨j.val, hj⟩
      else
        let t : Fin T := ⟨r, hr.trans hm⟩
        let a := alg.arm t ω.1 (simulatePrefix alg enc ω r ((Nat.le_of_succ_le hr).trans hm))
        (a, enc t (ω.2.1 (t, a))
          (alg.sideInfo t ω.1 (simulatePrefix alg enc ω r ((Nat.le_of_succ_le hr).trans hm))) +
          ω.2.2 t))
    split_ifs with hj
    · exact congrFun hprev ⟨j.val, hj⟩
    · have hne : alg.arm ⟨r, hr.trans hm⟩ ω.1
          (simulatePrefix alg enc ω r ((Nat.le_of_succ_le hr).trans hm)) ≠ i :=
        havoid ⟨r, hr.trans hm⟩ hr
      rw [hprev]; dsimp only [clampArm] at hne ⊢; simp only [hne, ↓reduceIte]

/-- **Small-horizon lower bound** (Appendix B, lines 1061–1068): for `2 ≤ K`, `K / 2 ≤ T`, `0 ≤ B`,
and `0 < vNoise`, any scheme incurs regret at least `(1 / 3) * K * B` on one of the `K`
single-`+B` / `(-B)` deterministic instances. -/
theorem exists_regret_ge_mul_arms_bound {Ωalg S : Type*} [MeasurableSpace Ωalg]
    [MeasurableSpace S] {K T : ℕ} (hK : 2 ≤ K) (hT : K / 2 ≤ T) {B : ℝ} (hB : 0 ≤ B)
    (vNoise : ℝ≥0) (sch : ChannelScheme Ωalg K S T) :
    have : NeZero K := ⟨by omega⟩
    ∃ ν : BanditInstance K B, (1 / 3) * (K : ℝ) * B ≤ expectedRegret sch ν vNoise := by
  have : NeZero K := ⟨by omega⟩
  have : IsProbabilityMeasure sch.μalg := sch.isProb_alg
  set m : ℕ := K / 2
  let μ₀ := protocolMeasure (T := T) sch.μalg (negConstInstance K B) vNoise
  have : IsProbabilityMeasure μ₀ := isProbabilityMeasure_protocolMeasure _ _ _
  let avoid (i : Fin K) : Set (GameSampleSpace Ωalg K T) :=
    {ω | ∀ s : Fin T, s.val < m → chosenArm sch.alg sch.enc s ω ≠ i}
  have havoid_meas (i : Fin K) : MeasurableSet (avoid i) := by
    rw [show avoid i = ⋂ s : {s : Fin T // s.val < m},
      {ω | chosenArm sch.alg sch.enc s.1 ω ≠ i} by ext ω; simp [avoid]]
    exact MeasurableSet.iInter fun s ↦
      (measurableSet_eq_fun (measurable_chosenArm sch s.1) measurable_const).compl
  have hsingle_reg (i : Fin K) :
      2 * B * (m : ℝ) * μ₀.real (avoid i) ≤
        expectedRegret sch (singleGoodInstance B i) vNoise := by
    let μᵢ := protocolMeasure (T := T) sch.μalg (singleGoodInstance B i) vNoise
    have : IsProbabilityMeasure μᵢ := isProbabilityMeasure_protocolMeasure _ _ _
    have hsub : avoid i ⊆ clampArm B i ⁻¹' (avoid i) := by
      intro ω hω s hs
      have hpref := simulatePrefix_clampArm_eq sch.alg sch.enc B i ω m hT hω s.val hs.le
      have harm : chosenArm sch.alg sch.enc s (clampArm B i ω) =
          chosenArm sch.alg sch.enc s ω := by
        change sch.alg.arm s ω.1 (simulatePrefix sch.alg sch.enc (clampArm B i ω) s.val _) = _
        rw [hpref]; rfl
      rw [harm]; exact hω s hs
    have hprob_le : μ₀.real (avoid i) ≤ μᵢ.real (avoid i) := by
      dsimp only [μᵢ]
      rw [measureReal_def, measureReal_def, ← map_protocolMeasure_clampArm sch.μalg B vNoise i,
        Measure.map_apply (measurable_clampArm B i) (havoid_meas i)]
      exact ENNReal.toReal_mono (measure_ne_top μ₀ _) (measure_mono hsub)
    rcases hB.eq_or_lt with rfl | hB_pos
    · rw [expectedRegret_eq_sum_gap]; simp [singleGoodInstance_gap le_rfl]
    · rw [expectedRegret_eq_sum_gap]
      have hcard : (Finset.univ.filter fun t : Fin T ↦ t.val < m).card = m := by
        refine Eq.trans ?_ (Finset.card_range m)
        refine Finset.card_bij (fun t _ ↦ t.val)
          (fun _ ht ↦ Finset.mem_range.mpr (Finset.mem_filter.mp ht).2)
          (fun _ _ _ _ h ↦ Fin.ext h)
          (fun k hk ↦ ⟨⟨k, Nat.lt_of_lt_of_le (Finset.mem_range.mp hk) hT⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hk⟩, rfl⟩)
      have hterm : ∀ t ∈ Finset.univ.filter (fun t : Fin T ↦ t.val < m),
          2 * B * μ₀.real (avoid i) ≤
            ∑ k : Fin K, μᵢ.real {ω | chosenArm sch.alg sch.enc t ω = k} *
              (singleGoodInstance B i).gap k := by
        intro t ht
        have hle_ne : μᵢ.real (avoid i) ≤ μᵢ.real {ω | chosenArm sch.alg sch.enc t ω ≠ i} :=
          measureReal_mono fun ω hω ↦ hω t (Finset.mem_filter.mp ht).2
        have hpart := prob_sum_arm_eq_one sch (singleGoodInstance B i) vNoise t
        have herase := Finset.add_sum_erase Finset.univ
          (fun k : Fin K ↦ μᵢ.real {ω | chosenArm sch.alg sch.enc t ω = k}) (Finset.mem_univ i)
        have hcompl : μᵢ.real {ω | chosenArm sch.alg sch.enc t ω ≠ i} =
            1 - μᵢ.real {ω | chosenArm sch.alg sch.enc t ω = i} := by
          have hm_eq := measurableSet_eq_fun (measurable_chosenArm sch t)
            (measurable_const (a := i))
          rw [show {ω : GameSampleSpace Ωalg K T | chosenArm sch.alg sch.enc t ω ≠ i} =
              {ω | chosenArm sch.alg sch.enc t ω = i}ᶜ by ext ω; simp,
            measureReal_def, measure_compl hm_eq (measure_ne_top μᵢ _), measure_univ,
            ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top, ENNReal.toReal_one,
            measureReal_def]
        have hsum_ne :
            ∑ k : Fin K, μᵢ.real {ω | chosenArm sch.alg sch.enc t ω = k} *
              (singleGoodInstance B i).gap k =
            (2 * B) * μᵢ.real {ω | chosenArm sch.alg sch.enc t ω ≠ i} := by
          have hite : ∀ k : Fin K,
              μᵢ.real {ω | chosenArm sch.alg sch.enc t ω = k} * (singleGoodInstance B i).gap k =
                if k ≠ i then
                  (2 * B) * μᵢ.real {ω | chosenArm sch.alg sch.enc t ω = k} else 0 := fun k ↦ by
            rw [singleGoodInstance_gap hB i]; by_cases h : k = i <;> simp [h, mul_comm]
          simp_rw [hite, ← Finset.sum_filter, show (Finset.univ.filter fun k : Fin K ↦ k ≠ i) =
            Finset.univ.erase i by ext k; simp, ← Finset.mul_sum]
          nlinarith [show ∑ k : Fin K,
            μᵢ.real {ω | chosenArm sch.alg sch.enc t ω = k} = 1 from hpart]
        nlinarith
      calc 2 * B * (m : ℝ) * μ₀.real (avoid i)
          = ∑ _ ∈ Finset.univ.filter (fun t : Fin T ↦ t.val < m),
              2 * B * μ₀.real (avoid i) := by rw [Finset.sum_const, hcard, nsmul_eq_mul]; ring
        _ ≤ ∑ t ∈ Finset.univ.filter (fun t : Fin T ↦ t.val < m),
              ∑ k : Fin K, μᵢ.real {ω | chosenArm sch.alg sch.enc t ω = k} *
                (singleGoodInstance B i).gap k := Finset.sum_le_sum hterm
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦
              Finset.sum_nonneg fun k _ ↦
                mul_nonneg measureReal_nonneg (BanditInstance.gap_nonneg _ k)
  have hsum_avoid : ((K - m : ℕ) : ℝ) ≤ ∑ i : Fin K, μ₀.real (avoid i) := by
    have hpt : ∀ ω : GameSampleSpace Ωalg K T,
        ((K - m : ℕ) : ℝ) ≤ ∑ i : Fin K, (avoid i).indicator (fun _ ↦ (1 : ℝ)) ω := by
      intro ω
      let pulled : Finset (Fin K) :=
        (Finset.univ.filter fun s : Fin T ↦ s.val < m).image
          (fun s ↦ chosenArm sch.alg sch.enc s ω)
      have hpulled_card : pulled.card ≤ m := by
        have hsub : (Finset.univ.filter fun s : Fin T ↦ s.val < m).image Fin.val ⊆
            Finset.range m := fun _ hx ↦ by
          obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hx
          exact Finset.mem_range.mpr (Finset.mem_filter.mp hs).2
        calc pulled.card ≤ (Finset.univ.filter fun s : Fin T ↦ s.val < m).card :=
              Finset.card_image_le
          _ = ((Finset.univ.filter fun s : Fin T ↦ s.val < m).image Fin.val).card :=
              (Finset.card_image_of_injective _ Fin.val_injective).symm
          _ ≤ (Finset.range m).card := Finset.card_le_card hsub
          _ = m := Finset.card_range m
      have hunpulled : K - m ≤ (Finset.univ \ pulled).card := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
        omega
      have hmem : ∀ i : Fin K, ω ∈ avoid i ↔ i ∈ Finset.univ \ pulled := fun i ↦ by
        simp only [avoid, Set.mem_ofPred_eq, Finset.mem_sdiff, Finset.mem_univ, true_and,
          pulled, Finset.mem_image, Finset.mem_filter, not_exists, not_and]
      have hcard_eq : (Finset.univ.filter fun i : Fin K ↦ i ∈ Finset.univ \ pulled).card =
          (Finset.univ \ pulled).card := by congr 1; ext i; simp
      simp_rw [Set.indicator, hmem]; rw [Finset.sum_boole, hcard_eq]
      exact Nat.cast_le.mpr hunpulled
    have hint (i : Fin K) : Integrable ((avoid i).indicator (fun _ ↦ (1 : ℝ))) μ₀ :=
      (integrable_const (1 : ℝ)).indicator (havoid_meas i)
    calc ((K - m : ℕ) : ℝ) = ∫ _, ((K - m : ℕ) : ℝ) ∂μ₀ := by simp
      _ ≤ ∫ ω, ∑ i : Fin K, (avoid i).indicator (fun _ ↦ (1 : ℝ)) ω ∂μ₀ :=
          integral_mono (integrable_const _)
            (integrable_finset_sum_helper μ₀ Finset.univ _ fun i _ ↦ hint i) hpt
      _ = ∑ i : Fin K, μ₀.real (avoid i) := by
          rw [integral_finset_sum_helper μ₀ Finset.univ _ fun i _ ↦ hint i]
          exact Finset.sum_congr rfl fun i _ ↦ by
            rw [integral_indicator_const 1 (havoid_meas i), smul_eq_mul, mul_one]
  by_contra hlt
  have hall : ∀ ν : BanditInstance K B, expectedRegret sch ν vNoise < (1 / 3) * (K : ℝ) * B :=
    fun ν ↦ not_le.mp fun hle ↦ hlt ⟨ν, hle⟩
  have hsum_reg : ∑ i : Fin K, expectedRegret sch (singleGoodInstance B i) vNoise <
      (K : ℝ) * ((1 / 3) * (K : ℝ) * B) := by
    simpa using Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
      fun i _ ↦ hall (singleGoodInstance B i)
  have hm_ge : (K : ℝ) ≤ 3 * (m : ℝ) := by exact_mod_cast (by omega : K ≤ 3 * (K / 2))
  have hKm_ge : (K : ℝ) ≤ 2 * ((K - m : ℕ) : ℝ) := by
    exact_mod_cast (by omega : K ≤ 2 * (K - K / 2))
  have hlow : (K : ℝ) * ((1 / 3) * (K : ℝ) * B) ≤
      ∑ i : Fin K, expectedRegret sch (singleGoodInstance B i) vNoise := by
    calc (K : ℝ) * ((1 / 3) * (K : ℝ) * B)
        = (1 / 3) * ((K : ℝ) * (K : ℝ) * B) := by ring
      _ ≤ (1 / 3) * ((3 * (m : ℝ)) * (2 * ((K - m : ℕ) : ℝ)) * B) := by gcongr
      _ = 2 * B * (m : ℝ) * ((K - m : ℕ) : ℝ) := by ring
      _ ≤ 2 * B * (m : ℝ) * ∑ i : Fin K, μ₀.real (avoid i) := by gcongr
      _ = ∑ i : Fin K, 2 * B * (m : ℝ) * μ₀.real (avoid i) := Finset.mul_sum _ _ _
      _ ≤ ∑ i : Fin K, expectedRegret sch (singleGoodInstance B i) vNoise :=
          Finset.sum_le_sum fun i _ ↦ hsingle_reg i
  linarith

end SmallHorizonBound

/-! ### Information-theoretic lower bound and Theorem 3.1 / Corollary 3.2 -/

section InfoLowerBound

private noncomputable def baseRademacherInstance (K : ℕ) [NeZero K] {B : ℝ} (hB : 1 ≤ B)
    {Δ : ℝ} (hΔ : |Δ| ≤ 1) : BanditInstance K B where
  armDist k := if k = 0 then rademacherArmDist Δ else rademacherArmDist 0
  arm_valid k := by
    split_ifs
    · exact isArmRewardDist_rademacherArmDist hB hΔ
    · exact isArmRewardDist_rademacherArmDist hB (by simp)

private noncomputable def altRademacherInstance (K : ℕ) [NeZero K] {B : ℝ} (hB : 1 ≤ B)
    (j : Fin K) {Δ : ℝ} (hΔ : |Δ| ≤ 1 / 4) : BanditInstance K B where
  armDist k :=
    if k = 0 then rademacherArmDist Δ
    else if k = j then rademacherArmDist (2 * Δ)
    else rademacherArmDist 0
  arm_valid k := by
    split_ifs
    · exact isArmRewardDist_rademacherArmDist hB (by linarith [abs_nonneg Δ])
    · exact isArmRewardDist_rademacherArmDist hB
        (by rw [abs_mul, abs_of_pos zero_lt_two]; linarith)
    · exact isArmRewardDist_rademacherArmDist hB (by simp)

private lemma baseRademacherInstance_gap {K : ℕ} [NeZero K] {B : ℝ} (hB : 1 ≤ B)
    {Δ : ℝ} (hΔ0 : 0 ≤ Δ) (hΔ : |Δ| ≤ 1) (k : Fin K) :
    (baseRademacherInstance K hB hΔ).gap k = if k = 0 then 0 else Δ := by
  have hmean : ∀ i : Fin K,
      (baseRademacherInstance K hB hΔ).mean i = if i = 0 then Δ else 0 := fun i ↦ by
    change armMean ((baseRademacherInstance K hB hΔ).armDist i) = _
    dsimp only [baseRademacherInstance]; split_ifs
    · exact armMean_rademacherArmDist hΔ
    · exact armMean_rademacherArmDist (by simp)
  have hle : (baseRademacherInstance K hB hΔ).mean 0 ≤
      (baseRademacherInstance K hB hΔ).optimalMean :=
    Finset.le_sup' (baseRademacherInstance K hB hΔ).mean (Finset.mem_univ 0)
  rw [hmean] at hle; simp only [↓reduceIte] at hle
  have hopt : (baseRademacherInstance K hB hΔ).optimalMean = Δ :=
    le_antisymm (Finset.sup'_le _ _ fun i _ ↦ by rw [hmean]; split_ifs <;> linarith) hle
  have hgap : (baseRademacherInstance K hB hΔ).gap k =
      (baseRademacherInstance K hB hΔ).optimalMean - (baseRademacherInstance K hB hΔ).mean k := rfl
  rw [hgap, hopt, hmean]; split_ifs <;> ring

private lemma altRademacherInstance_gap_ge {K : ℕ} [NeZero K] {B : ℝ} (hB : 1 ≤ B)
    {j : Fin K} (hj : j ≠ 0) {Δ : ℝ} (hΔ0 : 0 ≤ Δ) (hΔ : |Δ| ≤ 1 / 4) (k : Fin K) :
    (if k = j then 0 else Δ) ≤ (altRademacherInstance K hB j hΔ).gap k := by
  have hmean : ∀ i : Fin K,
      (altRademacherInstance K hB j hΔ).mean i =
        if i = 0 then Δ else if i = j then 2 * Δ else 0 := fun i ↦ by
    change armMean ((altRademacherInstance K hB j hΔ).armDist i) = _
    dsimp only [altRademacherInstance]; split_ifs
    · exact armMean_rademacherArmDist (by linarith)
    · exact armMean_rademacherArmDist (by rw [abs_mul, abs_of_pos zero_lt_two]; linarith)
    · exact armMean_rademacherArmDist (by simp)
  have hle : (altRademacherInstance K hB j hΔ).mean j ≤
      (altRademacherInstance K hB j hΔ).optimalMean :=
    Finset.le_sup' (altRademacherInstance K hB j hΔ).mean (Finset.mem_univ j)
  rw [hmean] at hle; simp only [hj, ↓reduceIte] at hle
  have hopt : (altRademacherInstance K hB j hΔ).optimalMean = 2 * Δ :=
    le_antisymm (Finset.sup'_le _ _ fun i _ ↦ by rw [hmean]; split_ifs <;> linarith) hle
  have hgap : (altRademacherInstance K hB j hΔ).gap k =
      (altRademacherInstance K hB j hΔ).optimalMean -
        (altRademacherInstance K hB j hΔ).mean k := rfl
  rw [hgap, hopt, hmean]; split_ifs <;> linarith

private lemma half_le_log_two : (1 / 2 : ℝ) ≤ Real.log 2 := by
  have hlog := Real.log_le_log (Real.exp_pos 1)
    (by have h1 := Real.exp_one_lt_d9; norm_num at h1 ⊢; linarith : Real.exp 1 ≤ (2 : ℝ) ^ 2)
  rw [Real.log_exp, Real.log_pow] at hlog; norm_num at hlog; linarith

private lemma log_two_le_one : Real.log 2 ≤ 1 := by
  linarith [Real.log_le_sub_one_of_pos zero_lt_two]

private lemma measurable_totalPullCount {K T : ℕ} (k : Fin K) :
    Measurable (fun tr : Transcript K T ↦ totalPullCount tr k) := by
  rw [show (fun tr : Transcript K T ↦ totalPullCount tr k) =
      fun tr ↦ ∑ t : Fin T, if (tr t).1 = k then 1 else 0 by
    ext tr; change (Finset.univ.filter fun t : Fin T ↦ (tr t).1 = k).card = _
    simp [Finset.sum_boole]]
  exact Finset.measurable_sum Finset.univ fun t _ ↦
    Measurable.ite (measurableSet_eq_fun (measurable_fst.comp (measurable_pi_apply t))
      measurable_const) measurable_const measurable_const

private lemma simulatePrefix_apply_fst {Ωalg S : Type*} {K T : ℕ}
    (alg : BanditAlgorithm Ωalg K S T) (enc : MemorylessEncoder S T)
    (ω : GameSampleSpace Ωalg K T) :
    ∀ (n : ℕ) (hn : n ≤ T) (t : Fin T) (ht : t.val < n),
      (simulatePrefix alg enc ω n hn ⟨t.val, ht⟩).1 = chosenArm alg enc t ω
  | 0, _, _, ht => by omega
  | m + 1, hm, t, ht => by
    dsimp only [simulatePrefix]
    split_ifs with hlt
    · exact simulatePrefix_apply_fst alg enc ω m (Nat.le_of_succ_le hm) t hlt
    · have hval : m = t.val := by omega
      have htm : (⟨m, hm⟩ : Fin T) = t := Fin.ext hval
      subst htm; rfl

private lemma totalPullCount_runTranscript_cast {Ωalg S : Type*} {K T : ℕ}
    (alg : BanditAlgorithm Ωalg K S T) (enc : MemorylessEncoder S T)
    (ω : GameSampleSpace Ωalg K T) (k : Fin K) :
    (totalPullCount (runTranscript alg enc ω) k : ℝ) =
      ∑ t : Fin T, ({ω' | chosenArm alg enc t ω' = k}).indicator (fun _ ↦ (1 : ℝ)) ω := by
  have hfst (t : Fin T) : (runTranscript alg enc ω t).1 = chosenArm alg enc t ω :=
    simulatePrefix_apply_fst alg enc ω T le_rfl t t.isLt
  have htpc : totalPullCount (runTranscript alg enc ω) k =
      (Finset.univ.filter fun t : Fin T ↦ (runTranscript alg enc ω t).1 = k).card := rfl
  simp only [htpc, hfst, Finset.sum_boole, Set.indicator, Set.mem_ofPred_eq]

private lemma lintegral_finset_sum_helper {α ι : Type*} [MeasurableSpace α]
    (μ : Measure α) (s : Finset ι) (f : ι → α → ℝ≥0∞) (hf : ∀ i ∈ s, Measurable (f i)) :
    ∫⁻ a, ∑ i ∈ s, f i a ∂μ = ∑ i ∈ s, ∫⁻ a, f i a ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [lintegral_add_left (hf a (Finset.mem_insert_self a s)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma klDiv_channelOutDist_rademacher_le
    {Ωalg S : Type*} [MeasurableSpace Ωalg] [MeasurableSpace S]
    {K T : ℕ} [NeZero K] {B Δ : ℝ} (hB : 1 ≤ B) (hΔ : |Δ| ≤ 1 / 4)
    (sch : ChannelScheme Ωalg K S T) (vNoise : ℝ≥0) (hv : 0 < vNoise)
    {j : Fin K} (hj : j ≠ 0) (t : Fin T) (s : S) :
    klDiv
        (channelOutDist sch (baseRademacherInstance K hB (by linarith [abs_nonneg Δ]))
          vNoise t j s)
        (channelOutDist sch (altRademacherInstance K hB j hΔ) vNoise t j s) ≤
      ENNReal.ofReal (32 * Δ ^ 2 *
        (Real.log 2 * min ((1 / 2) * Real.logb 2
          (1 + snr ((2⁻¹ : ℝ) * (sch.enc t 1 s ^ 2 + sch.enc t (-1) s ^ 2)) vNoise)) 1)) := by
  let ν := baseRademacherInstance K hB (by linarith [abs_nonneg Δ] : |Δ| ≤ 1)
  let ν' := altRademacherInstance K hB j hΔ
  let f : Bool → ℝ := fun b ↦ sch.enc t (if b then 1 else -1) s
  let p_s : ℝ := (2⁻¹ : ℝ) * (f true ^ 2 + f false ^ 2)
  have hp_s : 0 ≤ p_s := by dsimp [p_s]; positivity
  have hm_eq : channelOutDist sch ν vNoise t j s =
      (2⁻¹ : ℝ≥0) • gaussianReal (f true) vNoise +
        (2⁻¹ : ℝ≥0) • gaussianReal (f false) vNoise := by
    rw [channelOutDist_rademacher_eq sch ν vNoise t j s (μ := 0)
      (by simp [ν, baseRademacherInstance, hj])]
    have hhalf : ENNReal.ofReal ((1 + (0 : ℝ)) / 2) = ((2⁻¹ : ℝ≥0) : ℝ≥0∞) := by
      rw [show (1 + (0 : ℝ)) / 2 = ((2⁻¹ : ℝ≥0) : ℝ) by norm_num, ENNReal.ofReal_coe_nnreal]
    have hhalf' : ENNReal.ofReal ((1 - (0 : ℝ)) / 2) = ((2⁻¹ : ℝ≥0) : ℝ≥0∞) := by
      rw [show (1 - (0 : ℝ)) / 2 = ((2⁻¹ : ℝ≥0) : ℝ) by norm_num, ENNReal.ofReal_coe_nnreal]
    dsimp [f]; rw [hhalf, hhalf']; rfl
  have hq_eq : channelOutDist sch ν' vNoise t j s =
      ENNReal.ofReal (1 / 2 + Δ) • gaussianReal (f true) vNoise +
        ENNReal.ofReal (1 / 2 - Δ) • gaussianReal (f false) vNoise := by
    rw [channelOutDist_rademacher_eq sch ν' vNoise t j s (μ := 2 * Δ)
      (by simp [ν', altRademacherInstance, hj]),
      show (1 + 2 * Δ) / 2 = 1 / 2 + Δ by ring, show (1 - 2 * Δ) / 2 = 1 / 2 - Δ by ring]
    rfl
  change klDiv (channelOutDist sch ν vNoise t j s) (channelOutDist sch ν' vNoise t j s) ≤ _
  rw [hm_eq, hq_eq]
  have hkl_r := klDiv_rademacher_awgn_le f hp_s hv hΔ le_rfl
  dsimp only at hkl_r
  rw [← ENNReal.ofReal_toReal (klDiv_symm_mix_ne_top
    (gaussianReal (f true) vNoise) (gaussianReal (f false) vNoise) hΔ)]
  exact ENNReal.ofReal_le_ofReal hkl_r

private lemma lintegral_indicator_rademacher_power_eq
    {Ωalg S : Type*} [MeasurableSpace Ωalg] [MeasurableSpace S]
    {K T : ℕ} [NeZero K] {B Δ : ℝ} (hB : 1 ≤ B) (hΔ : |Δ| ≤ 1)
    (sch : ChannelScheme Ωalg K S T) (vNoise : ℝ≥0)
    {j : Fin K} (hj : j ≠ 0) (t : Fin T) :
    have : IsProbabilityMeasure sch.μalg := sch.isProb_alg
    let ν := baseRademacherInstance K hB hΔ
    let μ_ν := protocolMeasure (T := T) sch.μalg ν vNoise
    ∫⁻ ω, ({ω' | chosenArm sch.alg sch.enc t ω' = j}).indicator
        (fun ω' ↦ ENNReal.ofReal ((2⁻¹ : ℝ) *
          (sch.enc t 1 (chosenSideInfo sch.alg sch.enc t ω') ^ 2 +
           sch.enc t (-1) (chosenSideInfo sch.alg sch.enc t ω') ^ 2))) ω ∂μ_ν =
      ∫⁻ ω, ({ω' | chosenArm sch.alg sch.enc t ω' = j}).indicator
        (fun ω' ↦ ENNReal.ofReal (encodedSymbol sch.alg sch.enc t ω' ^ 2)) ω ∂μ_ν := by
  have : IsProbabilityMeasure sch.μalg := sch.isProb_alg
  let ν := baseRademacherInstance K hB hΔ
  let μ_ν := protocolMeasure (T := T) sch.μalg ν vNoise
  have : IsProbabilityMeasure μ_ν := isProbabilityMeasure_protocolMeasure _ _ _
  let U : GameSampleSpace Ωalg K T → Fin K × S :=
    fun ω ↦ (chosenArm sch.alg sch.enc t ω, chosenSideInfo sch.alg sch.enc t ω)
  let Xj : GameSampleSpace Ωalg K T → ℝ := fun ω ↦ ω.2.1 (t, j)
  have hU : Measurable U := (measurable_chosenArm sch t).prodMk (measurable_chosenSideInfo sch t)
  have hXj : Measurable Xj :=
    (measurable_pi_apply (t, j)).comp (measurable_fst.comp measurable_snd)
  have hind : IndepFun U Xj μ_ν :=
    (indepFun_chosenArm_sideInfo_round sch ν vNoise t).comp
      measurable_id ((measurable_pi_apply j).comp measurable_fst)
  have : IsProbabilityMeasure (μ_ν.map U) :=
    ⟨by rw [Measure.map_apply hU MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have : IsProbabilityMeasure (μ_ν.map Xj) :=
    ⟨by rw [Measure.map_apply hXj MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hlaw_Xj : μ_ν.map Xj = rademacherArmDist 0 := by
    rw [(hasLaw_reward_protocolMeasure sch.μalg ν vNoise t j).map_eq]
    simp [ν, baseRademacherInstance, hj]
  have hmap_prod : μ_ν.map (fun ω ↦ (U ω, Xj ω)) = (μ_ν.map U).prod (μ_ν.map Xj) :=
    (indepFun_iff_map_prod_eq_prod_map_map hU.aemeasurable hXj.aemeasurable).mp hind
  let F : (Fin K × S) × ℝ → ℝ≥0∞ :=
    fun q ↦ if q.1.1 = j then ENNReal.ofReal (sch.enc t q.2 q.1.2 ^ 2) else 0
  let G : Fin K × S → ℝ≥0∞ :=
    fun u ↦ if u.1 = j then
      ENNReal.ofReal ((2⁻¹ : ℝ) * (sch.enc t 1 u.2 ^ 2 + sch.enc t (-1) u.2 ^ 2)) else 0
  have hF_meas : Measurable F := by
    refine Measurable.ite
      (measurableSet_eq_fun (measurable_fst.comp measurable_fst) measurable_const) ?_
      measurable_const
    exact ENNReal.measurable_ofReal.comp
      (((sch.measurable_enc t).comp
        (measurable_snd.prodMk (measurable_snd.comp measurable_fst))).pow_const 2)
  have hG_meas : Measurable G := by
    refine Measurable.ite (measurableSet_eq_fun measurable_fst measurable_const) ?_
      measurable_const
    have hm1 : Measurable (fun u : Fin K × S ↦ sch.enc t 1 u.2) :=
      (sch.measurable_enc t).comp (measurable_const.prodMk measurable_snd)
    have hm2 : Measurable (fun u : Fin K × S ↦ sch.enc t (-1) u.2) :=
      (sch.measurable_enc t).comp (measurable_const.prodMk measurable_snd)
    exact ENNReal.measurable_ofReal.comp
      (measurable_const.mul ((hm1.pow_const 2).add (hm2.pow_const 2)))
  have hLHS_eq :
      (fun ω ↦ ({ω' | chosenArm sch.alg sch.enc t ω' = j}).indicator
        (fun ω' ↦ ENNReal.ofReal ((2⁻¹ : ℝ) *
          (sch.enc t 1 (chosenSideInfo sch.alg sch.enc t ω') ^ 2 +
           sch.enc t (-1) (chosenSideInfo sch.alg sch.enc t ω') ^ 2))) ω) =
      fun ω ↦ G (U ω) := by
    ext ω; by_cases h : chosenArm sch.alg sch.enc t ω = j <;> simp [U, G, h]
  have hRHS_eq :
      (fun ω ↦ ({ω' | chosenArm sch.alg sch.enc t ω' = j}).indicator
        (fun ω' ↦ ENNReal.ofReal (encodedSymbol sch.alg sch.enc t ω' ^ 2)) ω) =
      fun ω ↦ F (U ω, Xj ω) := by
    ext ω; by_cases h : chosenArm sch.alg sch.enc t ω = j
    · simp [U, Xj, F, encodedSymbol_def, h]
    · simp [U, F, h]
  change ∫⁻ ω, _ ∂μ_ν = ∫⁻ ω, _ ∂μ_ν
  rw [hLHS_eq, hRHS_eq, ← lintegral_map hG_meas hU,
    ← lintegral_map hF_meas (hU.prodMk hXj), hmap_prod, lintegral_prod F hF_meas.aemeasurable]
  refine lintegral_congr fun u ↦ ?_
  rw [hlaw_Xj]
  by_cases hu : u.1 = j
  · simp only [G, F, hu, ↓reduceIte]
    rw [rademacherArmDist, lintegral_add_measure, lintegral_smul_measure,
      lintegral_smul_measure, lintegral_dirac, lintegral_dirac]
    have hhalf1 : ENNReal.ofReal ((1 + (0 : ℝ)) / 2) = ENNReal.ofReal (2⁻¹ : ℝ) := by norm_num
    have hhalf2 : ENNReal.ofReal ((1 - (0 : ℝ)) / 2) = ENNReal.ofReal (2⁻¹ : ℝ) := by norm_num
    rw [hhalf1, hhalf2, smul_eq_mul, smul_eq_mul,
      ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    ring_nf
  · simp [G, F, hu]

private lemma sum_klDiv_transcriptLaw_rademacher_le
    {Ωalg S : Type*} [MeasurableSpace Ωalg] [MeasurableSpace S]
    {K T : ℕ} [NeZero K] {B P Δ : ℝ} (hB : 1 ≤ B) (hP : 0 < P)
    {vNoise : ℝ≥0} (hv : 0 < vNoise) (hΔ : |Δ| ≤ 1 / 4)
    (sch : ChannelScheme Ωalg K S T)
    (hpow : SatisfiesPowerConstraint B P vNoise sch) :
    let nonZeroArms : Finset (Fin K) := Finset.univ.filter (fun k : Fin K ↦ k ≠ 0)
    let ν := baseRademacherInstance K hB (by linarith [abs_nonneg Δ])
    let Icap : ℝ := Real.log 2 * min ((1 / 2) * Real.logb 2 (1 + snr P vNoise)) 1
    ∑ j ∈ nonZeroArms,
        klDiv (transcriptLaw sch ν vNoise)
          (transcriptLaw sch (altRademacherInstance K hB j hΔ) vNoise) ≤
      ENNReal.ofReal (64 * Δ ^ 2 * (T : ℝ) * Icap) := by
  intro nonZeroArms ν Icap
  have : IsProbabilityMeasure sch.μalg := sch.isProb_alg
  let μ_ν := protocolMeasure (T := T) sch.μalg ν vNoise
  have : IsProbabilityMeasure μ_ν := isProbabilityMeasure_protocolMeasure _ _ _
  have hprob_nonZero (t : Fin T) :
      ∑ j ∈ nonZeroArms, μ_ν {ω | chosenArm sch.alg sch.enc t ω = j} ≤ 1 := by
    have hdisj : Pairwise fun i j : Fin K ↦
        Disjoint {ω | chosenArm sch.alg sch.enc t ω = i}
          {ω | chosenArm sch.alg sch.enc t ω = j} := fun i j hij ↦
      Set.disjoint_left.mpr fun ω hi hj ↦ hij (hi.symm.trans hj)
    have hmeas : ∀ k : Fin K, MeasurableSet {ω | chosenArm sch.alg sch.enc t ω = k} :=
      fun k ↦ measurableSet_eq_fun (measurable_chosenArm sch t) measurable_const
    rw [← measure_biUnion_finset (fun i _ j _ hij ↦ hdisj hij) (fun i _ ↦ hmeas i)]
    exact (measure_mono (Set.subset_univ _)).trans (by simp)
  have hagree : ∀ (j : Fin K), j ≠ 0 → ∀ k : Fin K, k ≠ j →
      ν.armDist k = (altRademacherInstance K hB j hΔ).armDist k := by
    intro j _ k hkj
    simp only [ν, baseRademacherInstance, altRademacherInstance, hkj, ↓reduceIte]
  have hIcap_eq : Icap = min ((1 / 2) * Real.log (1 + snr P vNoise)) (Real.log 2) := by
    dsimp [Icap]
    rw [mul_min_of_nonneg _ _ (Real.log_nonneg one_le_two), mul_one]
    congr 1
    rw [Real.logb]
    field_simp [(Real.log_pos one_lt_two).ne']
  rcases le_total ((1 / 2) * Real.log (1 + snr P vNoise)) (Real.log 2) with hmin | hmin
  · have hIcap_val : Icap = (1 / 2) * Real.log (1 + snr P vNoise) :=
      hIcap_eq.trans (min_eq_left hmin)
    let p_t : Fin T → GameSampleSpace Ωalg K T → ℝ := fun t ω ↦
      (2⁻¹ : ℝ) * (sch.enc t 1 (chosenSideInfo sch.alg sch.enc t ω) ^ 2 +
        sch.enc t (-1) (chosenSideInfo sch.alg sch.enc t ω) ^ 2)
    have hp_nonneg (t : Fin T) (ω : GameSampleSpace Ωalg K T) : 0 ≤ p_t t ω := by
      dsimp [p_t]; positivity
    have hp_meas (t : Fin T) : Measurable (p_t t) := by
      have hm1 : Measurable (fun ω : GameSampleSpace Ωalg K T ↦
          sch.enc t 1 (chosenSideInfo sch.alg sch.enc t ω)) :=
        (sch.measurable_enc t).comp (measurable_const.prodMk (measurable_chosenSideInfo sch t))
      have hm2 : Measurable (fun ω : GameSampleSpace Ωalg K T ↦
          sch.enc t (-1) (chosenSideInfo sch.alg sch.enc t ω)) :=
        (sch.measurable_enc t).comp (measurable_const.prodMk (measurable_chosenSideInfo sch t))
      exact measurable_const.mul ((hm1.pow_const 2).add (hm2.pow_const 2))
    let A_log : ℝ := 32 * Δ ^ 2 * Icap
    have hA_log_nonneg : 0 ≤ A_log := by
      have hlog_nn : 0 ≤ Real.log (1 + snr P vNoise) :=
        Real.log_nonneg (by linarith [snr_pos hP hv])
      dsimp [A_log]; rw [hIcap_val]; positivity
    have hpt_kl (j : Fin K) (hj : j ≠ 0) (t : Fin T) (ω : GameSampleSpace Ωalg K T) :
        klDiv (channelOutDist sch ν vNoise t j (chosenSideInfo sch.alg sch.enc t ω))
          (channelOutDist sch (altRademacherInstance K hB j hΔ) vNoise t j
            (chosenSideInfo sch.alg sch.enc t ω)) ≤
          ENNReal.ofReal A_log * (1 + ENNReal.ofReal (p_t t ω) / ENNReal.ofReal P) := by
      refine (klDiv_channelOutDist_rademacher_le hB hΔ sch vNoise hv hj t
        (chosenSideInfo sch.alg sch.enc t ω)).trans ?_
      have hdiv : ENNReal.ofReal (p_t t ω) / ENNReal.ofReal P = ENNReal.ofReal (p_t t ω / P) :=
        (ENNReal.ofReal_div_of_pos hP).symm
      have hadd : (1 : ℝ≥0∞) + ENNReal.ofReal (p_t t ω / P) =
          ENNReal.ofReal (1 + p_t t ω / P) := by
        rw [← ENNReal.ofReal_one,
          ← ENNReal.ofReal_add zero_le_one (div_nonneg (hp_nonneg t ω) hP.le)]
      rw [hdiv, hadd, ← ENNReal.ofReal_mul hA_log_nonneg]
      refine ENNReal.ofReal_le_ofReal ?_
      have hlog_step :
          Real.log 2 * min ((1 / 2) * Real.logb 2 (1 + snr (p_t t ω) vNoise)) 1 ≤
            Icap * (1 + p_t t ω / P) := by
        calc Real.log 2 * min ((1 / 2) * Real.logb 2 (1 + snr (p_t t ω) vNoise)) 1
            ≤ Real.log 2 * ((1 / 2) * Real.logb 2 (1 + snr (p_t t ω) vNoise)) :=
              mul_le_mul_of_nonneg_left (min_le_left _ _) (Real.log_nonneg one_le_two)
          _ = (1 / 2) * Real.log (1 + snr (p_t t ω) vNoise) := by
              rw [Real.logb]; field_simp [(Real.log_pos one_lt_two).ne']
          _ ≤ (1 / 2) * (Real.log (1 + snr P vNoise) *
                (1 + snr (p_t t ω) vNoise / snr P vNoise)) := by
              gcongr
              exact log_one_add_le_log_one_add_mul_one_add_div
                (div_nonneg (hp_nonneg t ω) (NNReal.coe_nonneg vNoise)) (snr_pos hP hv)
          _ = Icap * (1 + p_t t ω / P) := by
              rw [hIcap_val, snr_def, snr_def,
                div_div_div_cancel_right₀ (NNReal.coe_pos.mpr hv).ne']
              ring
      calc 32 * Δ ^ 2 *
            (Real.log 2 * min ((1 / 2) * Real.logb 2 (1 + snr (p_t t ω) vNoise)) 1)
          ≤ 32 * Δ ^ 2 * (Icap * (1 + p_t t ω / P)) :=
            mul_le_mul_of_nonneg_left hlog_step (by positivity)
        _ = A_log * (1 + p_t t ω / P) := by dsimp [A_log]; ring
    have hround_kl (j : Fin K) (hj : j ≠ 0) (t : Fin T) :
        ∫⁻ ω, ({ω' | chosenArm sch.alg sch.enc t ω' = j}).indicator
            (fun ω' ↦ klDiv
              (channelOutDist sch ν vNoise t j (chosenSideInfo sch.alg sch.enc t ω'))
              (channelOutDist sch (altRademacherInstance K hB j hΔ) vNoise t j
                (chosenSideInfo sch.alg sch.enc t ω'))) ω ∂μ_ν ≤
          ENNReal.ofReal A_log *
            (μ_ν {ω | chosenArm sch.alg sch.enc t ω = j} +
             (ENNReal.ofReal P)⁻¹ *
               ∫⁻ ω, ({ω' | chosenArm sch.alg sch.enc t ω' = j}).indicator
                 (fun ω' ↦ ENNReal.ofReal (encodedSymbol sch.alg sch.enc t ω' ^ 2)) ω ∂μ_ν) := by
      let E : Set (GameSampleSpace Ωalg K T) := {ω' | chosenArm sch.alg sch.enc t ω' = j}
      have hE : MeasurableSet E :=
        measurableSet_eq_fun (measurable_chosenArm sch t) measurable_const
      have hsplit :
          (fun ω ↦ E.indicator
            (fun ω' ↦ ENNReal.ofReal A_log * (1 + ENNReal.ofReal (p_t t ω') / ENNReal.ofReal P))
            ω) =
          fun ω ↦ ENNReal.ofReal A_log *
            (E.indicator (fun _ ↦ (1 : ℝ≥0∞)) ω +
             (ENNReal.ofReal P)⁻¹ * E.indicator (fun ω' ↦ ENNReal.ofReal (p_t t ω')) ω) := by
        ext ω; by_cases hω : ω ∈ E
        · simp [E, hω, div_eq_mul_inv, mul_comm]
        · simp [E, hω]
      have hm1 : Measurable (E.indicator (fun _ : GameSampleSpace Ωalg K T ↦ (1 : ℝ≥0∞))) :=
        measurable_const.indicator hE
      have hm2 : Measurable (E.indicator (fun ω' ↦ ENNReal.ofReal (p_t t ω'))) :=
        (ENNReal.measurable_ofReal.comp (hp_meas t)).indicator hE
      calc ∫⁻ ω, E.indicator
              (fun ω' ↦ klDiv
                (channelOutDist sch ν vNoise t j (chosenSideInfo sch.alg sch.enc t ω'))
                (channelOutDist sch (altRademacherInstance K hB j hΔ) vNoise t j
                  (chosenSideInfo sch.alg sch.enc t ω'))) ω ∂μ_ν
          ≤ ∫⁻ ω, E.indicator
              (fun ω' ↦ ENNReal.ofReal A_log *
                (1 + ENNReal.ofReal (p_t t ω') / ENNReal.ofReal P)) ω ∂μ_ν :=
            lintegral_mono fun ω ↦ Set.indicator_le_indicator' fun _ ↦ hpt_kl j hj t ω
        _ = ∫⁻ ω, ENNReal.ofReal A_log *
              (E.indicator (fun _ ↦ (1 : ℝ≥0∞)) ω +
               (ENNReal.ofReal P)⁻¹ * E.indicator (fun ω' ↦ ENNReal.ofReal (p_t t ω')) ω)
              ∂μ_ν := by rw [hsplit]
        _ = ENNReal.ofReal A_log *
              (∫⁻ ω, E.indicator (fun _ ↦ (1 : ℝ≥0∞)) ω ∂μ_ν +
               (ENNReal.ofReal P)⁻¹ *
                 ∫⁻ ω, E.indicator (fun ω' ↦ ENNReal.ofReal (p_t t ω')) ω ∂μ_ν) := by
            rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
              lintegral_add_left hm1 _, lintegral_const_mul _ hm2]
        _ = ENNReal.ofReal A_log *
              (μ_ν E + (ENNReal.ofReal P)⁻¹ *
                ∫⁻ ω, E.indicator
                  (fun ω' ↦ ENNReal.ofReal (encodedSymbol sch.alg sch.enc t ω' ^ 2)) ω ∂μ_ν) := by
            rw [show (fun _ : GameSampleSpace Ωalg K T ↦ (1 : ℝ≥0∞)) = 1 from rfl,
              lintegral_indicator_one hE,
              lintegral_indicator_rademacher_power_eq hB
                (by linarith [abs_nonneg Δ]) sch vNoise hj t]
    have hsum_pow_t (t : Fin T) :
        ∑ j ∈ nonZeroArms,
          ∫⁻ ω, ({ω' | chosenArm sch.alg sch.enc t ω' = j}).indicator
            (fun ω' ↦ ENNReal.ofReal (encodedSymbol sch.alg sch.enc t ω' ^ 2)) ω ∂μ_ν ≤
          ENNReal.ofReal P := by
      have hm_ind : ∀ j ∈ nonZeroArms, Measurable (fun ω : GameSampleSpace Ωalg K T ↦
          ({ω' | chosenArm sch.alg sch.enc t ω' = j}).indicator
            (fun ω' ↦ ENNReal.ofReal (encodedSymbol sch.alg sch.enc t ω' ^ 2)) ω) :=
        fun j _ ↦
          (ENNReal.measurable_ofReal.comp ((measurable_encodedSymbol sch t).pow_const 2)).indicator
            (measurableSet_eq_fun (measurable_chosenArm sch t) measurable_const)
      rw [← lintegral_finset_sum_helper μ_ν nonZeroArms _ hm_ind]
      have hpt_le : ∀ ω : GameSampleSpace Ωalg K T,
          (∑ j ∈ nonZeroArms,
            ({ω' | chosenArm sch.alg sch.enc t ω' = j}).indicator
              (fun ω' ↦ ENNReal.ofReal (encodedSymbol sch.alg sch.enc t ω' ^ 2)) ω) ≤
            ENNReal.ofReal (encodedSymbol sch.alg sch.enc t ω ^ 2) := by
        intro ω
        by_cases hmem : chosenArm sch.alg sch.enc t ω ∈ nonZeroArms
        · rw [Finset.sum_eq_single (chosenArm sch.alg sch.enc t ω)]
          · simp
          · intro j _ hjne; simp [hjne.symm]
          · intro habs; exact absurd hmem habs
        · have hzero : ∑ j ∈ nonZeroArms,
              ({ω' | chosenArm sch.alg sch.enc t ω' = j}).indicator
                (fun ω' ↦ ENNReal.ofReal (encodedSymbol sch.alg sch.enc t ω' ^ 2)) ω = 0 :=
            Finset.sum_eq_zero fun j hj ↦ by
              have hne : chosenArm sch.alg sch.enc t ω ≠ j := fun heq ↦ hmem (heq ▸ hj)
              simp [hne]
          rw [hzero]; exact bot_le
      calc ∫⁻ ω, ∑ j ∈ nonZeroArms,
              ({ω' | chosenArm sch.alg sch.enc t ω' = j}).indicator
                (fun ω' ↦ ENNReal.ofReal (encodedSymbol sch.alg sch.enc t ω' ^ 2)) ω ∂μ_ν
          ≤ ∫⁻ ω, ENNReal.ofReal (encodedSymbol sch.alg sch.enc t ω ^ 2) ∂μ_ν :=
            lintegral_mono hpt_le
        _ = ENNReal.ofReal (∫ ω, encodedSymbol sch.alg sch.enc t ω ^ 2 ∂μ_ν) :=
            (ofReal_integral_eq_lintegral_ofReal (hpow ν t).1
              (Filter.Eventually.of_forall fun ω ↦ sq_nonneg _)).symm
        _ ≤ ENNReal.ofReal P := ENNReal.ofReal_le_ofReal (hpow ν t).2
    calc ∑ j ∈ nonZeroArms,
          klDiv (transcriptLaw sch ν vNoise)
            (transcriptLaw sch (altRademacherInstance K hB j hΔ) vNoise)
        ≤ ∑ j ∈ nonZeroArms, ∑ t : Fin T,
            ∫⁻ ω, ({ω' | chosenArm sch.alg sch.enc t ω' = j}).indicator
              (fun ω' ↦ klDiv
                (channelOutDist sch ν vNoise t j (chosenSideInfo sch.alg sch.enc t ω'))
                (channelOutDist sch (altRademacherInstance K hB j hΔ) vNoise t j
                  (chosenSideInfo sch.alg sch.enc t ω'))) ω ∂μ_ν :=
          Finset.sum_le_sum fun j hj ↦
            klDiv_transcriptLaw_le_sum_lintegral sch ν (altRademacherInstance K hB j hΔ)
              vNoise j (hagree j (Finset.mem_filter.mp hj).2)
      _ ≤ ∑ j ∈ nonZeroArms, ∑ t : Fin T,
            ENNReal.ofReal A_log *
              (μ_ν {ω | chosenArm sch.alg sch.enc t ω = j} +
               (ENNReal.ofReal P)⁻¹ *
                 ∫⁻ ω, ({ω' | chosenArm sch.alg sch.enc t ω' = j}).indicator
                   (fun ω' ↦ ENNReal.ofReal (encodedSymbol sch.alg sch.enc t ω' ^ 2)) ω
                   ∂μ_ν) :=
          Finset.sum_le_sum fun j hj ↦ Finset.sum_le_sum fun t _ ↦
            hround_kl j (Finset.mem_filter.mp hj).2 t
      _ = ∑ t : Fin T, ENNReal.ofReal A_log *
            ((∑ j ∈ nonZeroArms, μ_ν {ω | chosenArm sch.alg sch.enc t ω = j}) +
             (ENNReal.ofReal P)⁻¹ *
               ∑ j ∈ nonZeroArms,
                 ∫⁻ ω, ({ω' | chosenArm sch.alg sch.enc t ω' = j}).indicator
                   (fun ω' ↦ ENNReal.ofReal (encodedSymbol sch.alg sch.enc t ω' ^ 2)) ω
                   ∂μ_ν) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun t _ ↦ ?_
          rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
      _ ≤ ∑ _ : Fin T, ENNReal.ofReal A_log *
            ((1 : ℝ≥0∞) + (ENNReal.ofReal P)⁻¹ * ENNReal.ofReal P) := by
          gcongr with t _
          · exact hprob_nonZero t
          · exact hsum_pow_t t
      _ = ∑ _ : Fin T, ENNReal.ofReal A_log * ENNReal.ofReal 2 := by
          rw [ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hP).ne' ENNReal.ofReal_ne_top]
          norm_num
      _ = ENNReal.ofReal (64 * Δ ^ 2 * (T : ℝ) * Icap) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul hA_log_nonneg,
            ← ENNReal.ofReal_mul (Nat.cast_nonneg T)]
          congr 1; dsimp [A_log]; ring
  · have hIcap_val : Icap = Real.log 2 := hIcap_eq.trans (min_eq_right hmin)
    have hj_bound : ∀ j ∈ nonZeroArms,
        klDiv (transcriptLaw sch ν vNoise)
          (transcriptLaw sch (altRademacherInstance K hB j hΔ) vNoise) ≤
        (∑ t : Fin T, μ_ν {ω | chosenArm sch.alg sch.enc t ω = j}) *
          ENNReal.ofReal (32 * Δ ^ 2 * Real.log 2) := by
      intro j hj
      have hj_ne : j ≠ 0 := (Finset.mem_filter.mp hj).2
      refine klDiv_transcriptLaw_le sch ν (altRademacherInstance K hB j hΔ)
        vNoise j (hagree j hj_ne) fun t s ↦ ?_
      refine (klDiv_channelOutDist_rademacher_le hB hΔ sch vNoise hv hj_ne t s).trans ?_
      refine ENNReal.ofReal_le_ofReal ?_
      have hmin1 : min ((1 / 2) * Real.logb 2
          (1 + snr ((2⁻¹ : ℝ) * (sch.enc t 1 s ^ 2 + sch.enc t (-1) s ^ 2)) vNoise)) 1 ≤ 1 :=
        min_le_right _ _
      have h32 : 0 ≤ 32 * Δ ^ 2 * Real.log 2 := by positivity
      nlinarith
    calc ∑ j ∈ nonZeroArms,
          klDiv (transcriptLaw sch ν vNoise)
            (transcriptLaw sch (altRademacherInstance K hB j hΔ) vNoise)
        ≤ ∑ j ∈ nonZeroArms,
            (∑ t : Fin T, μ_ν {ω | chosenArm sch.alg sch.enc t ω = j}) *
              ENNReal.ofReal (32 * Δ ^ 2 * Real.log 2) :=
          Finset.sum_le_sum hj_bound
      _ = (∑ t : Fin T, ∑ j ∈ nonZeroArms, μ_ν {ω | chosenArm sch.alg sch.enc t ω = j}) *
            ENNReal.ofReal (32 * Δ ^ 2 * Real.log 2) := by
          rw [← Finset.sum_mul, Finset.sum_comm]
      _ ≤ (∑ _ : Fin T, (1 : ℝ≥0∞)) * ENNReal.ofReal (32 * Δ ^ 2 * Real.log 2) := by
          gcongr with t _
          exact hprob_nonZero t
      _ = ENNReal.ofReal (T : ℝ) * ENNReal.ofReal (32 * Δ ^ 2 * Real.log 2) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
            ENNReal.ofReal_natCast]
      _ = ENNReal.ofReal (32 * Δ ^ 2 * (T : ℝ) * Real.log 2) := by
          rw [← ENNReal.ofReal_mul (Nat.cast_nonneg T)]; ring_nf
      _ ≤ ENNReal.ofReal (64 * Δ ^ 2 * (T : ℝ) * Icap) := by
          rw [hIcap_val]
          refine ENNReal.ofReal_le_ofReal ?_
          have hnonneg : 0 ≤ Δ ^ 2 * (T : ℝ) * Real.log 2 := by positivity
          linarith

/-- **Information-theoretic regret lower bound** (Appendix B, lines 1073–1197): for `2 ≤ K`,
`1 ≤ B`, `0 < P`, `0 < vNoise`, and
`T ≥ (K - 1) / (Real.log 2 * min ((1 / 2) * Real.logb 2 (1 + snr P vNoise)) 1)`, any scheme
satisfying the unconditional power constraint (`SatisfiesPowerConstraint`) incurs regret at least
`(1 / 128) * (Real.sqrt (K * T) / Real.sqrt (min ((1 / 2) * Real.logb 2 (1 + snr P vNoise)) 1))`
on one of the Rademacher test instances. -/
theorem exists_regret_ge_info_bound {Ωalg S : Type*} [MeasurableSpace Ωalg]
    [MeasurableSpace S] {K T : ℕ} (hK : 2 ≤ K) {B P : ℝ} (hB : 1 ≤ B) (hP : 0 < P)
    {vNoise : ℝ≥0} (hv : 0 < vNoise) (sch : ChannelScheme Ωalg K S T)
    (hpow : SatisfiesPowerConstraint B P vNoise sch)
    (hT : (K - 1 : ℝ) /
      (Real.log 2 * min ((1 / 2) * Real.logb 2 (1 + snr P vNoise)) 1) ≤ (T : ℝ)) :
    have : NeZero K := ⟨by omega⟩
    ∃ ν : BanditInstance K B,
      (1 / 128) *
        (Real.sqrt ((K : ℝ) * (T : ℝ)) /
          Real.sqrt (min ((1 / 2) * Real.logb 2 (1 + snr P vNoise)) 1)) ≤
        expectedRegret sch ν vNoise := by
  have : NeZero K := ⟨by omega⟩
  have : IsProbabilityMeasure sch.μalg := sch.isProb_alg
  set u : ℝ := min ((1 / 2) * Real.logb 2 (1 + snr P vNoise)) 1
  set Icap : ℝ := Real.log 2 * u
  have hu_pos : 0 < u := lt_min (mul_pos (by norm_num)
    (Real.logb_pos one_lt_two (by linarith [snr_pos hP hv]))) zero_lt_one
  have hu_le_one : u ≤ 1 := min_le_right _ _
  have hIcap_pos : 0 < Icap := mul_pos (Real.log_pos one_lt_two) hu_pos
  have hIcap_le_one : Icap ≤ 1 := by nlinarith [half_le_log_two, log_two_le_one]
  have hK1_pos : (0 : ℝ) < (K - 1 : ℝ) := by
    have : (2 : ℝ) ≤ (K : ℝ) := Nat.cast_le.mpr hK; linarith
  have hT_ge_K1 : (K - 1 : ℝ) ≤ (T : ℝ) := by
    calc (K - 1 : ℝ) = (K - 1 : ℝ) / 1 := (div_one _).symm
      _ ≤ (K - 1 : ℝ) / Icap := div_le_div_of_nonneg_left hK1_pos.le hIcap_pos hIcap_le_one
      _ ≤ (T : ℝ) := hT
  have hT_pos : (0 : ℝ) < (T : ℝ) := lt_of_lt_of_le hK1_pos hT_ge_K1
  set Δ : ℝ := Real.sqrt ((K - 1 : ℝ) / (128 * Icap * (T : ℝ)))
  have hΔ_pos : 0 < Δ := Real.sqrt_pos.mpr (div_pos hK1_pos (by positivity))
  have hΔ_sq : Δ ^ 2 = (K - 1 : ℝ) / (128 * Icap * (T : ℝ)) :=
    Real.sq_sqrt (div_nonneg hK1_pos.le (by positivity))
  have hΔ_le_quarter : Δ ≤ 1 / 4 := by
    have hsq : Δ ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := by
      rw [hΔ_sq, div_le_iff₀ (by positivity)]
      linarith [(div_le_iff₀ hIcap_pos).mp hT]
    nlinarith
  have hΔ_le_one_abs : |Δ| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hΔ_le_quarter_abs : |Δ| ≤ 1 / 4 := abs_le.mpr ⟨by linarith, hΔ_le_quarter⟩
  let ν := baseRademacherInstance K hB hΔ_le_one_abs
  let μ_ν := protocolMeasure (T := T) sch.μalg ν vNoise
  have : IsProbabilityMeasure μ_ν := isProbabilityMeasure_protocolMeasure _ _ _
  have hround_part (ρ : BanditInstance K B) (t : Fin T) :
      (protocolMeasure (T := T) sch.μalg ρ vNoise).real
        {ω | chosenArm sch.alg sch.enc t ω = 0} +
      ∑ k ∈ Finset.univ.erase (0 : Fin K),
        (protocolMeasure (T := T) sch.μalg ρ vNoise).real
          {ω | chosenArm sch.alg sch.enc t ω = k} = 1 := by
    rw [Finset.add_sum_erase Finset.univ
      (fun k : Fin K ↦ (protocolMeasure (T := T) sch.μalg ρ vNoise).real
        {ω | chosenArm sch.alg sch.enc t ω = k}) (Finset.mem_univ (0 : Fin K))]
    exact prob_sum_arm_eq_one sch ρ vNoise t
  let nonZeroArms : Finset (Fin K) := Finset.univ.filter (fun k : Fin K ↦ k ≠ 0)
  have hnonZero_ne : nonZeroArms.Nonempty :=
    ⟨⟨1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [Fin.ext_iff]⟩⟩
  have hnonZero_card : nonZeroArms.card = K - 1 := by
    rw [show nonZeroArms = Finset.univ.erase (0 : Fin K) by ext k; simp [nonZeroArms],
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  obtain ⟨j, hj_mem, hj_min⟩ := Finset.exists_min_image nonZeroArms
    (fun k : Fin K ↦
      klDiv (transcriptLaw sch ν vNoise)
        (transcriptLaw sch (altRademacherInstance K hB k hΔ_le_quarter_abs) vNoise))
    hnonZero_ne
  have hj_ne : j ≠ 0 := (Finset.mem_filter.mp hj_mem).2
  let ν' := altRademacherInstance K hB j hΔ_le_quarter_abs
  let μ_ν' := protocolMeasure (T := T) sch.μalg ν' vNoise
  have : IsProbabilityMeasure μ_ν' := isProbabilityMeasure_protocolMeasure _ _ _
  let E_tr : Set (Transcript K T) := {tr | (totalPullCount tr 0 : ℝ) ≤ (T : ℝ) / 2}
  have hE_tr : MeasurableSet E_tr :=
    measurableSet_le (measurable_from_top.comp (measurable_totalPullCount 0)) measurable_const
  let A_half : Set (GameSampleSpace Ωalg K T) := (runTranscript sch.alg sch.enc) ⁻¹' E_tr
  have hA_half : MeasurableSet A_half := (measurable_runTranscript sch) hE_tr
  have hint_pulls0 (ρ : BanditInstance K B) :
      let μρ := protocolMeasure (T := T) sch.μalg ρ vNoise
      ∫ ω, (totalPullCount (runTranscript sch.alg sch.enc ω) 0 : ℝ) ∂μρ =
        ∑ t : Fin T, μρ.real {ω | chosenArm sch.alg sch.enc t ω = 0} := by
    intro μρ; have : IsProbabilityMeasure μρ := isProbabilityMeasure_protocolMeasure _ _ _
    simp_rw [totalPullCount_runTranscript_cast]
    rw [integral_finset_sum_helper _ _ _ fun t _ ↦ (integrable_const (1 : ℝ)).indicator
      (measurableSet_eq_fun (measurable_chosenArm sch t) measurable_const)]
    exact Finset.sum_congr rfl fun t _ ↦ by
      rw [integral_indicator_const 1
        (measurableSet_eq_fun (measurable_chosenArm sch t) measurable_const), smul_eq_mul, mul_one]
  have hint_bd (ρ : BanditInstance K B) :
      let μρ := protocolMeasure (T := T) sch.μalg ρ vNoise
      Integrable (fun ω : GameSampleSpace Ωalg K T ↦
        (totalPullCount (runTranscript sch.alg sch.enc ω) 0 : ℝ)) μρ := by
    intro μρ; have : IsProbabilityMeasure μρ := isProbabilityMeasure_protocolMeasure _ _ _
    exact Integrable.of_bound
      ((measurable_from_top.comp
        ((measurable_totalPullCount 0).comp (measurable_runTranscript sch))).aestronglyMeasurable)
      (T : ℝ) (Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
        exact Nat.cast_le.mpr ((Finset.card_filter_le _ _).trans (by simp)))
  have hreg_ν : ((T : ℝ) * Δ / 2) * μ_ν.real A_half ≤ expectedRegret sch ν vNoise := by
    have hlow_int : ((T : ℝ) / 2) * μ_ν.real A_half ≤
        (T : ℝ) - ∑ t : Fin T, μ_ν.real {ω | chosenArm sch.alg sch.enc t ω = 0} := by
      have hsub : ∫ ω, ((T : ℝ) - (totalPullCount (runTranscript sch.alg sch.enc ω) 0 : ℝ)) ∂μ_ν =
          (T : ℝ) - ∫ ω, (totalPullCount (runTranscript sch.alg sch.enc ω) 0 : ℝ) ∂μ_ν := by
        dsimp only [μ_ν]
        rw [integral_sub (integrable_const _) (hint_bd ν)]; simp [probReal_univ]
      rw [← hint_pulls0 ν, ← hsub]
      calc ((T : ℝ) / 2) * μ_ν.real A_half
          = ∫ ω, A_half.indicator (fun _ ↦ (T : ℝ) / 2) ω ∂μ_ν := by
            rw [integral_indicator_const _ hA_half, smul_eq_mul]; ring
        _ ≤ ∫ ω, ((T : ℝ) - (totalPullCount (runTranscript sch.alg sch.enc ω) 0 : ℝ)) ∂μ_ν := by
            refine integral_mono ((integrable_const _).indicator hA_half)
              ((integrable_const _).sub (hint_bd ν)) fun ω ↦ ?_
            by_cases hω : ω ∈ A_half
            · have hω' : (totalPullCount (runTranscript sch.alg sch.enc ω) 0 : ℝ) ≤ (T : ℝ) / 2 :=
                hω
              rw [Set.indicator_of_mem hω]; linarith
            · rw [Set.indicator_of_notMem hω, sub_nonneg]
              exact Nat.cast_le.mpr ((Finset.card_filter_le _ _).trans (by simp))
    rw [expectedRegret_eq_sum_gap]
    have hsum_eq : ∑ t : Fin T, ∑ k : Fin K,
        μ_ν.real {ω | chosenArm sch.alg sch.enc t ω = k} * ν.gap k =
        Δ * ((T : ℝ) - ∑ t : Fin T, μ_ν.real {ω | chosenArm sch.alg sch.enc t ω = 0}) := by
      have h1 (t : Fin T) : ∑ k : Fin K,
          μ_ν.real {ω | chosenArm sch.alg sch.enc t ω = k} * ν.gap k =
          Δ * (1 - μ_ν.real {ω | chosenArm sch.alg sch.enc t ω = 0}) := by
        have hite : ∀ k : Fin K,
            μ_ν.real {ω | chosenArm sch.alg sch.enc t ω = k} * ν.gap k =
              if k ≠ 0 then
                μ_ν.real {ω | chosenArm sch.alg sch.enc t ω = k} * Δ else 0 := fun k ↦ by
          rw [baseRademacherInstance_gap hB hΔ_pos.le hΔ_le_one_abs]
          by_cases h : k = 0 <;> simp [h]
        simp_rw [hite, ← Finset.sum_filter, show (Finset.univ.filter fun k : Fin K ↦ k ≠ 0) =
          Finset.univ.erase (0 : Fin K) by ext k; simp, ← Finset.sum_mul]
        nlinarith [hround_part ν t]
      simp_rw [h1, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    rw [hsum_eq]; nlinarith
  have hreg_ν' : ((T : ℝ) * Δ / 2) * μ_ν'.real A_halfᶜ ≤ expectedRegret sch ν' vNoise := by
    have hlow_int : ((T : ℝ) / 2) * μ_ν'.real A_halfᶜ ≤
        ∑ t : Fin T, μ_ν'.real {ω | chosenArm sch.alg sch.enc t ω = 0} := by
      rw [← hint_pulls0 ν']
      calc ((T : ℝ) / 2) * μ_ν'.real A_halfᶜ
          = ∫ ω, A_halfᶜ.indicator (fun _ ↦ (T : ℝ) / 2) ω ∂μ_ν' := by
            rw [integral_indicator_const _ hA_half.compl, smul_eq_mul]; ring
        _ ≤ ∫ ω, (totalPullCount (runTranscript sch.alg sch.enc ω) 0 : ℝ) ∂μ_ν' := by
            refine integral_mono ((integrable_const _).indicator hA_half.compl)
              (hint_bd ν') fun ω ↦ ?_
            by_cases hω : ω ∈ A_halfᶜ
            · have hω' : (T : ℝ) / 2 <
                  (totalPullCount (runTranscript sch.alg sch.enc ω) 0 : ℝ) := by
                simpa [A_half, E_tr] using hω
              rw [Set.indicator_of_mem hω]; exact hω'.le
            · rw [Set.indicator_of_notMem hω]; exact Nat.cast_nonneg _
    rw [expectedRegret_eq_sum_gap]
    have hsum_ge : Δ * ∑ t : Fin T, μ_ν'.real {ω | chosenArm sch.alg sch.enc t ω = 0} ≤
        ∑ t : Fin T, ∑ k : Fin K,
          μ_ν'.real {ω | chosenArm sch.alg sch.enc t ω = k} * ν'.gap k := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun t _ ↦ ?_
      have hterm := mul_le_mul_of_nonneg_left
        (altRademacherInstance_gap_ge hB hj_ne hΔ_pos.le hΔ_le_quarter_abs 0)
        (measureReal_nonneg (μ := μ_ν') (s := {ω | chosenArm sch.alg sch.enc t ω = 0}))
      simp only [hj_ne.symm, ↓reduceIte] at hterm
      rw [mul_comm Δ]
      exact hterm.trans (Finset.single_le_sum (f := fun k : Fin K ↦
        μ_ν'.real {ω | chosenArm sch.alg sch.enc t ω = k} * ν'.gap k)
        (fun k _ ↦ mul_nonneg measureReal_nonneg (BanditInstance.gap_nonneg _ k))
        (Finset.mem_univ 0))
    nlinarith
  have hkl_le : klDiv (transcriptLaw sch ν vNoise) (transcriptLaw sch ν' vNoise) ≤
      ENNReal.ofReal (1 / 2) := by
    have hcard_pos : 0 < nonZeroArms.card := by omega
    have hcard_ne0 : (nonZeroArms.card : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hcard_pos.ne'
    have hcard_ne_top : (nonZeroArms.card : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top _
    have hmul_le :
        (nonZeroArms.card : ℝ≥0∞) *
          klDiv (transcriptLaw sch ν vNoise) (transcriptLaw sch ν' vNoise) ≤
        (nonZeroArms.card : ℝ≥0∞) * ENNReal.ofReal (1 / 2) := by
      calc (nonZeroArms.card : ℝ≥0∞) *
            klDiv (transcriptLaw sch ν vNoise) (transcriptLaw sch ν' vNoise)
          = ∑ _ ∈ nonZeroArms,
              klDiv (transcriptLaw sch ν vNoise) (transcriptLaw sch ν' vNoise) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ k ∈ nonZeroArms,
              klDiv (transcriptLaw sch ν vNoise)
                (transcriptLaw sch (altRademacherInstance K hB k hΔ_le_quarter_abs) vNoise) :=
            Finset.sum_le_sum fun k hk ↦ hj_min k hk
        _ ≤ ENNReal.ofReal (64 * Δ ^ 2 * (T : ℝ) * Icap) :=
            sum_klDiv_transcriptLaw_rademacher_le hB hP hv hΔ_le_quarter_abs sch hpow
        _ = ENNReal.ofReal ((nonZeroArms.card : ℝ) * (1 / 2)) := by
            congr 1
            rw [hnonZero_card, Nat.cast_sub (by omega), Nat.cast_one, hΔ_sq]
            field_simp [hIcap_pos.ne', hT_pos.ne']
            ring
        _ = (nonZeroArms.card : ℝ≥0∞) * ENNReal.ofReal (1 / 2) := by
            rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    exact (ENNReal.mul_le_mul_iff_right hcard_ne0 hcard_ne_top).mp hmul_le
  have hpinsker : (transcriptLaw sch ν' vNoise).real E_tr -
      (transcriptLaw sch ν vNoise).real E_tr ≤ 1 / 2 := by
    have hp := (TauCeti.two_mul_sq_measureReal_sub_le_klDiv
      (μ := transcriptLaw sch ν vNoise) (ν := transcriptLaw sch ν' vNoise) hE_tr).trans hkl_le
    rw [ENNReal.ofReal_le_ofReal_iff (by norm_num)] at hp
    have hsq : ((transcriptLaw sch ν' vNoise).real E_tr -
        (transcriptLaw sch ν vNoise).real E_tr) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by linarith
    nlinarith
  have htr_def (ρ : BanditInstance K B) :
      transcriptLaw sch ρ vNoise =
        (protocolMeasure (T := T) sch.μalg ρ vNoise).map (runTranscript sch.alg sch.enc) := rfl
  have hprob_sum : (1 / 2 : ℝ) ≤ μ_ν.real A_half + μ_ν'.real A_halfᶜ := by
    have h1 : μ_ν.real A_half = (transcriptLaw sch ν vNoise).real E_tr := by
      rw [measureReal_def, htr_def, measureReal_def,
        Measure.map_apply (measurable_runTranscript sch) hE_tr]
    have h2 : μ_ν'.real A_halfᶜ = 1 - (transcriptLaw sch ν' vNoise).real E_tr := by
      rw [measureReal_def, measure_compl hA_half (measure_ne_top μ_ν' _), measure_univ,
        ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top, ENNReal.toReal_one,
        htr_def, measureReal_def,
        Measure.map_apply (measurable_runTranscript sch) hE_tr]
    linarith
  have hsum_reg : (T : ℝ) * Δ / 4 ≤ expectedRegret sch ν vNoise + expectedRegret sch ν' vNoise := by
    nlinarith [show 0 < (T : ℝ) * Δ / 2 by positivity]
  have halg_scale :
      (1 / 128 : ℝ) * (Real.sqrt ((K : ℝ) * (T : ℝ)) / Real.sqrt u) ≤
        (T : ℝ) * Δ / 8 := by
    have hK_le : (K : ℝ) ≤ 2 * (K - 1 : ℝ) := by
      have : (2 : ℝ) ≤ (K : ℝ) := Nat.cast_le.mpr hK; linarith
    have hIcap_le_u : Icap ≤ u := mul_le_of_le_one_left hu_pos.le log_two_le_one
    have hratio : ((K : ℝ) * (T : ℝ)) / u ≤ 2 * ((K - 1 : ℝ) * (T : ℝ) / Icap) := by
      calc ((K : ℝ) * (T : ℝ)) / u
          ≤ ((2 * (K - 1 : ℝ)) * (T : ℝ)) / Icap :=
            div_le_div₀ (by positivity) (by gcongr) hIcap_pos hIcap_le_u
        _ = 2 * ((K - 1 : ℝ) * (T : ℝ) / Icap) := by ring
    have hsqrt_le : Real.sqrt ((K : ℝ) * (T : ℝ)) / Real.sqrt u ≤
        Real.sqrt 2 * Real.sqrt ((K - 1 : ℝ) * (T : ℝ) / Icap) := by
      rw [← Real.sqrt_div (by positivity), ← Real.sqrt_mul zero_le_two]
      exact Real.sqrt_le_sqrt hratio
    have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
    have hsqrt128 : Real.sqrt (1 / 128 : ℝ) = 1 / (8 * Real.sqrt 2) := by
      rw [show (1 / 128 : ℝ) = (1 / (8 * Real.sqrt 2)) ^ 2 by
        rw [div_pow, one_pow, mul_pow, Real.sq_sqrt zero_le_two]; norm_num]
      exact Real.sqrt_sq (by positivity)
    have hTΔ : (T : ℝ) * Δ / 8 =
        (1 / (64 * Real.sqrt 2)) * Real.sqrt ((K - 1 : ℝ) * (T : ℝ) / Icap) := by
      calc (T : ℝ) * Δ / 8
          = (1 / 8) * (Real.sqrt ((T : ℝ) ^ 2) *
              Real.sqrt ((K - 1 : ℝ) / (128 * Icap * (T : ℝ)))) := by
            rw [Real.sqrt_sq hT_pos.le]; ring
        _ = (1 / 8) * Real.sqrt ((T : ℝ) ^ 2 * ((K - 1 : ℝ) / (128 * Icap * (T : ℝ)))) := by
            rw [← Real.sqrt_mul (sq_nonneg _)]
        _ = (1 / 8) * Real.sqrt ((1 / 128) * ((K - 1 : ℝ) * (T : ℝ) / Icap)) := by
            congr 2; field_simp [hIcap_pos.ne', hT_pos.ne']
        _ = (1 / (64 * Real.sqrt 2)) * Real.sqrt ((K - 1 : ℝ) * (T : ℝ) / Icap) := by
            rw [Real.sqrt_mul (by norm_num), hsqrt128]; ring
    have h128_eq : (1 / 128 : ℝ) * Real.sqrt 2 = 1 / (64 * Real.sqrt 2) := by
      have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt zero_le_two
      field_simp [hsqrt2_pos.ne']
      linarith
    rw [hTΔ]
    calc (1 / 128 : ℝ) * (Real.sqrt ((K : ℝ) * (T : ℝ)) / Real.sqrt u)
        ≤ (1 / 128 : ℝ) * (Real.sqrt 2 * Real.sqrt ((K - 1 : ℝ) * (T : ℝ) / Icap)) :=
          mul_le_mul_of_nonneg_left hsqrt_le (by positivity)
      _ = (1 / (64 * Real.sqrt 2)) * Real.sqrt ((K - 1 : ℝ) * (T : ℝ) / Icap) := by
          rw [← mul_assoc, h128_eq]
  rcases le_total (expectedRegret sch ν vNoise) (expectedRegret sch ν' vNoise) with hle | hge
  · exact ⟨ν', by linarith⟩
  · exact ⟨ν, by linarith⟩

private lemma bddAbove_expectedRegret {Ωalg S : Type*} [MeasurableSpace Ωalg] [MeasurableSpace S]
    {K T : ℕ} [NeZero K] {B : ℝ} (sch : ChannelScheme Ωalg K S T) (hB : 0 ≤ B) (vNoise : ℝ≥0) :
    BddAbove {expectedRegret sch ν vNoise | ν : BanditInstance K B} := by
  have : IsProbabilityMeasure sch.μalg := sch.isProb_alg
  refine ⟨(T : ℝ) * (2 * B), ?_⟩
  rintro _ ⟨ν, rfl⟩
  rw [expectedRegret_eq_sum_gap]
  calc ∑ t : Fin T, ∑ k : Fin K,
        (protocolMeasure (T := T) sch.μalg ν vNoise).real
          {ω | chosenArm sch.alg sch.enc t ω = k} * ν.gap k
      ≤ ∑ t : Fin T, ∑ k : Fin K,
          (protocolMeasure (T := T) sch.μalg ν vNoise).real
            {ω | chosenArm sch.alg sch.enc t ω = k} * (2 * B) :=
        Finset.sum_le_sum fun t _ ↦ Finset.sum_le_sum fun k _ ↦
          mul_le_mul_of_nonneg_left (ν.gap_le_two_mul hB k) measureReal_nonneg
    _ = (T : ℝ) * (2 * B) := by
        simp_rw [← Finset.sum_mul]
        congr 1
        rw [Finset.sum_congr rfl (fun t _ ↦ prob_sum_arm_eq_one sch ν vNoise t),
          Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]

private theorem minimax_regret_lower_bound_explicit
    (K T : ℕ) [NeZero K] {B P : ℝ} {vNoise : ℝ≥0}
    (hK : 2 ≤ K) (hB : 1 ≤ B) (hP : 0 < P) (hv : 0 < vNoise)
    (hT : 2 * (K : ℝ) / min ((1 / 2) * Real.logb 2 (1 + snr P vNoise)) 1 ≤ (T : ℝ)) :
    (1 / 256 : ℝ) *
      (min (Real.sqrt ((K : ℝ) * (T : ℝ)) /
          Real.sqrt (min ((1 / 2) * Real.logb 2 (1 + snr P vNoise)) 1))
        (2 * (T : ℝ)) + (K : ℝ) * B) ≤
      minimaxRegret K T B P vNoise := by
  let c₁ : ℝ := 1 / 256
  set u : ℝ := min ((1 / 2) * Real.logb 2 (1 + snr P vNoise)) 1
  have hu_pos : 0 < u := lt_min (mul_pos (by norm_num)
    (Real.logb_pos one_lt_two (by linarith [snr_pos hP hv]))) zero_lt_one
  have hIcap_pos : 0 < Real.log 2 * u := mul_pos (Real.log_pos one_lt_two) hu_pos
  have hIcap_le_one : Real.log 2 * u ≤ 1 := by
    have : u ≤ 1 := min_le_right _ _
    nlinarith [half_le_log_two, log_two_le_one]
  have hT_info : (K - 1 : ℝ) / (Real.log 2 * u) ≤ (T : ℝ) := by
    calc (K - 1 : ℝ) / (Real.log 2 * u)
        ≤ (K : ℝ) / ((1 / 2) * u) :=
          div_le_div₀ (Nat.cast_nonneg K) (by linarith) (by positivity)
            (mul_le_mul_of_nonneg_right half_le_log_two hu_pos.le)
      _ = 2 * (K : ℝ) / u := by ring
      _ ≤ (T : ℝ) := hT
  have hT_small : K / 2 ≤ T := by
    have hK1_le_T : (K - 1 : ℝ) ≤ (T : ℝ) := by
      have hK1_nn : (0 : ℝ) ≤ (K - 1 : ℝ) := by
        have : (2 : ℝ) ≤ (K : ℝ) := Nat.cast_le.mpr hK; linarith
      calc (K - 1 : ℝ) = (K - 1 : ℝ) / 1 := (div_one _).symm
        _ ≤ (K - 1 : ℝ) / (Real.log 2 * u) :=
          div_le_div_of_nonneg_left hK1_nn hIcap_pos hIcap_le_one
        _ ≤ (T : ℝ) := hT_info
    have hK1_nat : K - 1 ≤ T := Nat.cast_le.mp
      (by rwa [Nat.cast_sub (by omega), Nat.cast_one] : ((K - 1 : ℕ) : ℝ) ≤ (T : ℝ))
    omega
  refine le_csInf ?_ ?_
  · let sch₀ : ChannelScheme Unit K Unit T :=
      { μalg := Measure.dirac ()
        isProb_alg := inferInstance
        alg := { arm := fun _ _ _ ↦ 0, sideInfo := fun _ _ _ ↦ (),
                 decode := fun _ _ _ _ _ ↦ 0 }
        enc := fun _ _ _ ↦ 0
        measurable_arm := fun _ ↦ measurable_const
        measurable_sideInfo := fun _ ↦ measurable_const
        measurable_decode := fun _ ↦ measurable_const
        measurable_enc := fun _ ↦ measurable_const }
    refine ⟨sSup {expectedRegret sch₀ ν vNoise | ν : BanditInstance K B},
      Unit, inferInstance, Unit, inferInstance, sch₀, ?_, rfl⟩
    intro ν t
    simp [sch₀, encodedSymbol_def, hP.le]
  · rintro _ ⟨Ωalg, _, S, _, sch, hpow, rfl⟩
    have hbdd := bddAbove_expectedRegret sch (by linarith : 0 ≤ B) vNoise
    obtain ⟨ν₁, hν₁⟩ := exists_regret_ge_mul_arms_bound hK hT_small (by linarith : 0 ≤ B) vNoise sch
    obtain ⟨ν₂, hν₂⟩ := exists_regret_ge_info_bound hK hB hP hv sch hpow hT_info
    have hs1 : expectedRegret sch ν₁ vNoise ≤
        sSup {expectedRegret sch ν vNoise | ν : BanditInstance K B} := le_csSup hbdd ⟨ν₁, rfl⟩
    have hs2 : expectedRegret sch ν₂ vNoise ≤
        sSup {expectedRegret sch ν vNoise | ν : BanditInstance K B} := le_csSup hbdd ⟨ν₂, rfl⟩
    have hmin_le : min (Real.sqrt ((K : ℝ) * (T : ℝ)) / Real.sqrt u) (2 * (T : ℝ)) ≤
        Real.sqrt ((K : ℝ) * (T : ℝ)) / Real.sqrt u := min_le_left _ _
    have hc1_eq : 2 * c₁ = 1 / 128 := by dsimp [c₁]; norm_num
    have hKB_nn : 0 ≤ (K : ℝ) * B := by positivity
    calc c₁ * (min (Real.sqrt ((K : ℝ) * (T : ℝ)) / Real.sqrt u) (2 * (T : ℝ)) + (K : ℝ) * B)
        ≤ c₁ * (Real.sqrt ((K : ℝ) * (T : ℝ)) / Real.sqrt u + (K : ℝ) * B) := by gcongr
      _ = (2⁻¹ : ℝ) * ((2 * c₁) * (Real.sqrt ((K : ℝ) * (T : ℝ)) / Real.sqrt u)) +
            (2⁻¹ : ℝ) * ((2 * c₁) * ((K : ℝ) * B)) := by ring
      _ ≤ (2⁻¹ : ℝ) * expectedRegret sch ν₂ vNoise +
            (2⁻¹ : ℝ) * expectedRegret sch ν₁ vNoise := by
          refine add_le_add ?_ ?_
          · rw [hc1_eq]; exact mul_le_mul_of_nonneg_left hν₂ (by norm_num)
          · have h2c1 : (2 * c₁) * ((K : ℝ) * B) ≤ (1 / 3) * (K : ℝ) * B := by
              rw [hc1_eq]; nlinarith
            exact mul_le_mul_of_nonneg_left (h2c1.trans hν₁) (by norm_num)
      _ ≤ sSup {expectedRegret sch ν vNoise | ν : BanditInstance K B} := by linarith

/-- **Theorem 3.1 (`\ref{t:lb}`)**: there exist universal constants `c₁ ∈ (0, 1)` and `c₂ > 0`
such that for all `K ≥ 2`, `B ≥ 1`, `P > 0`, `vNoise > 0`, and
`T ≥ c₂ * K / ((1 / 2) * Real.logb 2 (1 + snr P vNoise) ∧ 1)`, `minimaxRegret K T B P vNoise`
is at least
`c₁ * ((Real.sqrt (K * T) / Real.sqrt ((1 / 2) * Real.logb 2 (1 + snr P vNoise) ∧ 1)) ∧ (c₂ * T)`
`+ K * B)`. -/
theorem minimax_regret_lower_bound :
    ∃ (c₁ c₂ : ℝ), 0 < c₁ ∧ c₁ < 1 ∧ 0 < c₂ ∧
      ∀ (K T : ℕ) [NeZero K] {B P : ℝ} {vNoise : ℝ≥0},
        2 ≤ K → 1 ≤ B → 0 < P → 0 < vNoise →
        c₂ * (K : ℝ) / min ((1 / 2) * Real.logb 2 (1 + snr P vNoise)) 1 ≤ (T : ℝ) →
        c₁ * (min (Real.sqrt ((K : ℝ) * (T : ℝ)) /
            Real.sqrt (min ((1 / 2) * Real.logb 2 (1 + snr P vNoise)) 1))
          (c₂ * (T : ℝ)) + (K : ℝ) * B) ≤
          minimaxRegret K T B P vNoise :=
  ⟨1 / 256, 2, by norm_num, by norm_num, zero_lt_two,
    fun K T _ _ _ _ hK hB hP hv hT ↦ minimax_regret_lower_bound_explicit K T hK hB hP hv hT⟩

/-- **Corollary 3.2**: simplified minimax regret lower bound in terms of `snr P vNoise ∧ 1`,
derived from Theorem 3.1 (`minimax_regret_lower_bound`) via `Real.log (1 + x) ≤ x` for `0 ≤ x`. -/
theorem minimax_regret_lower_bound_snr :
    ∃ (c₁ c₂ : ℝ), 0 < c₁ ∧ c₁ < 1 ∧ 0 < c₂ ∧
      ∀ (K T : ℕ) [NeZero K] {B P : ℝ} {vNoise : ℝ≥0},
        2 ≤ K → 1 ≤ B → 0 < P → 0 < vNoise →
        c₂ * (K : ℝ) / min ((1 / 2) * Real.logb 2 (1 + snr P vNoise)) 1 ≤ (T : ℝ) →
        c₁ * (Real.sqrt ((K : ℝ) * (T : ℝ)) / Real.sqrt (min (snr P vNoise) 1) +
          (K : ℝ) * B) ≤
          minimaxRegret K T B P vNoise := by
  refine ⟨1 / 256, 2, by norm_num, by norm_num, zero_lt_two, ?_⟩
  intro K T _ B P vNoise hK hB hP hv hT
  set u : ℝ := min ((1 / 2) * Real.logb 2 (1 + snr P vNoise)) 1
  have hu_pos : 0 < u := lt_min (mul_pos (by norm_num)
    (Real.logb_pos one_lt_two (by linarith [snr_pos hP hv]))) zero_lt_one
  have hu_le_snr : u ≤ min (snr P vNoise) 1 := by
    refine min_le_min ?_ le_rfl
    have hlog : Real.log (1 + snr P vNoise) ≤ snr P vNoise := by
      linarith [Real.log_le_sub_one_of_pos (by linarith [snr_pos hP hv] : 0 < 1 + snr P vNoise)]
    rw [Real.logb]
    have h2log : 1 ≤ 2 * Real.log 2 := by linarith [half_le_log_two]
    calc (1 / 2) * (Real.log (1 + snr P vNoise) / Real.log 2)
        = Real.log (1 + snr P vNoise) / (2 * Real.log 2) := by ring
      _ ≤ Real.log (1 + snr P vNoise) / 1 :=
          div_le_div_of_nonneg_left
            (Real.log_nonneg (by linarith [snr_pos hP hv])) zero_lt_one h2log
      _ = Real.log (1 + snr P vNoise) := div_one _
      _ ≤ snr P vNoise := hlog
  have hdiv_le :
      Real.sqrt ((K : ℝ) * (T : ℝ)) / Real.sqrt (min (snr P vNoise) 1) ≤
        Real.sqrt ((K : ℝ) * (T : ℝ)) / Real.sqrt u :=
    div_le_div_of_nonneg_left (Real.sqrt_nonneg _) (Real.sqrt_pos.mpr hu_pos)
      (Real.sqrt_le_sqrt hu_le_snr)
  have hsqrt_ge :
      Real.sqrt ((K : ℝ) * (T : ℝ)) / Real.sqrt (min (snr P vNoise) 1) ≤
        min (Real.sqrt ((K : ℝ) * (T : ℝ)) / Real.sqrt u) (2 * (T : ℝ)) := by
    refine le_min hdiv_le ?_
    have hT_pos : (0 : ℝ) < (T : ℝ) :=
      lt_of_lt_of_le (div_pos (mul_pos zero_lt_two
        (Nat.cast_pos.mpr (by omega))) hu_pos) hT
    have huT : 2 * (K : ℝ) ≤ (T : ℝ) * u := (div_le_iff₀ hu_pos).mp hT
    have hsq : (Real.sqrt ((K : ℝ) * (T : ℝ)) / Real.sqrt u) ^ 2 ≤ (2 * (T : ℝ)) ^ 2 := by
      rw [div_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hu_pos.le, div_le_iff₀ hu_pos]
      have hK_le : (K : ℝ) ≤ (T : ℝ) * u := by linarith [Nat.cast_nonneg (α := ℝ) K]
      calc (K : ℝ) * (T : ℝ)
          ≤ ((T : ℝ) * u) * (T : ℝ) := mul_le_mul_of_nonneg_right hK_le hT_pos.le
        _ = ((T : ℝ) ^ 2) * u := by ring
        _ ≤ ((2 * (T : ℝ)) ^ 2) * u := by nlinarith [sq_nonneg (T : ℝ), hu_pos.le]
    exact hdiv_le.trans (abs_le_of_sq_le_sq' hsq (by positivity)).2
  calc (1 / 256 : ℝ) *
        (Real.sqrt ((K : ℝ) * (T : ℝ)) / Real.sqrt (min (snr P vNoise) 1) + (K : ℝ) * B)
      ≤ (1 / 256 : ℝ) *
          (min (Real.sqrt ((K : ℝ) * (T : ℝ)) / Real.sqrt u) (2 * (T : ℝ)) + (K : ℝ) * B) :=
        mul_le_mul_of_nonneg_left (add_le_add_left hsqrt_ge _) (by positivity)
    _ ≤ minimaxRegret K T B P vNoise :=
        minimax_regret_lower_bound_explicit K T hK hB hP hv hT

/-- Non-vacuity witness for Theorem 3.1 (`minimax_regret_lower_bound`) and Corollary 3.2
(`minimax_regret_lower_bound_snr`): for concrete parameters `K = 2`, `T = 10`, `B = 2`, `P = 1`,
`vNoise = 1` (with `c₁ = 1 / 256`, `c₂ = 2`), all theorem hypotheses hold and
`0 < minimaxRegret 2 10 2 1 1`. -/
theorem minimax_regret_lower_bound_nonvacuous :
    (2 : ℕ) ≤ 2 ∧ (1 : ℝ) ≤ 2 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ≥0) < 1 ∧
      (2 : ℝ) * (2 : ℕ) / min ((1 / 2) * Real.logb 2 (1 + snr 1 1)) 1 ≤ (10 : ℕ) ∧
      0 < minimaxRegret 2 10 2 1 1 := by
  have hsnr : (1 : ℝ) + snr 1 (1 : ℝ≥0) = 2 := by rw [snr_def]; norm_num
  have hlogb : Real.logb 2 (1 + snr 1 (1 : ℝ≥0)) = 1 := by
    rw [hsnr, Real.logb_self_eq_one one_lt_two]
  have hmin : min ((1 / 2) * Real.logb 2 (1 + snr 1 (1 : ℝ≥0))) 1 = 1 / 2 := by
    rw [hlogb]; norm_num
  have hT : (2 : ℝ) * (2 : ℕ) / min ((1 / 2) * Real.logb 2 (1 + snr 1 1)) 1 ≤ (10 : ℕ) := by
    rw [hmin]; norm_num
  have hlb := minimax_regret_lower_bound_explicit 2 10 (B := 2) (P := 1)
    (by omega) (by norm_num) zero_lt_one zero_lt_one hT
  have hmin_nn : 0 ≤ min (Real.sqrt ((2 : ℝ) * (10 : ℝ)) /
      Real.sqrt (min ((1 / 2) * Real.logb 2 (1 + snr 1 (1 : ℝ≥0))) 1)) (2 * (10 : ℝ)) :=
    le_min (div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) (by norm_num)
  have hpos : (0 : ℝ) < (1 / 256 : ℝ) *
      (min (Real.sqrt ((2 : ℝ) * (10 : ℝ)) /
          Real.sqrt (min ((1 / 2) * Real.logb 2 (1 + snr 1 (1 : ℝ≥0))) 1))
        (2 * (10 : ℝ)) + (2 : ℝ) * 2) := by
    linarith
  exact ⟨by omega, by norm_num, zero_lt_one, zero_lt_one, hT, lt_of_lt_of_le hpos hlb⟩

end InfoLowerBound

end Papers.arxiv_2304_12680
