module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Prathamesh Mayekar, Jonathan Scarlett,
   Vincent Y. F. Tan, "Communication-Constrained Bandits under Additive Gaussian Noise",
   arXiv:2304.12680 (v2), https://arxiv.org/abs/2304.12680. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2304_12680.EncodersAndUCB0

import Mathlib.Probability.Independence.Integration

/-!
# Two-Phase `CAS` + `UCB` Analysis Helpers

This module provides reusable prefix-history, conditional-independence, uniform-exploration
MSE, Phase-2 UCB transfer, and parameterized decoded-UCB measurability lemmas for the multi-phase
bandit schemes `UEUCB` (Section 4.3) and `UEUCBPlus` (Section 4.4 / Appendix A) of Mayekar,
Scarlett, and Tan (`arXiv:2304.12680v2`) under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

* `Papers.«arxiv-2304.12680».prefixHistory`: truncate a `History K n` to its prefix of length
  `m ≤ n`.
* `Papers.«arxiv-2304.12680».subphase_mean_est_mse_le`: square-integrability and MSE bound
  $\mathbb{E}[(\hat{\mu}_k - \mu_k)^2] \le (1 + \sigma^2 / \theta^2) / \tau$ for a uniform
  exploration block of $\tau$ pulls per arm under `CAS` scaling $\theta$.
* `Papers.«arxiv-2304.12680».phase2_ucb_mse_and_regret`: Phase-2 centered-reward second-moment
  bound $\mathbb{E}[(X_{t, A_t} - S_t)^2] \le 1 + \mathrm{mseBound}$ and two-phase regret bound
  $2 B T_1 + 8\sqrt{\eta_2 K T \ln T} + 6 K B$.
* `Papers.«arxiv-2304.12680».measurable_ucbSelectArmDecoded_param`: measurability of decoded UCB
  arm selection when the decoder depends measurably on the history `h : History K t.val`.
-/

@[expose] public section

namespace Papers.arxiv_2304_12680

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal BigOperators

/-! ### Reusable Phase-1 / Phase-2 helpers for multi-phase `CAS` + `UCB` schemes -/

section TwoPhaseHelpers

/-- Truncate a history `h : History K n` to its prefix `History K m` for `m ≤ n`. -/
def prefixHistory {K n m : ℕ} (h : History K n) (hm : m ≤ n) : History K m :=
  fun i ↦ h ⟨i.val, Nat.lt_of_lt_of_le i.isLt hm⟩

theorem measurable_prefixHistory {K n m : ℕ} (hm : m ≤ n) :
    Measurable (fun h : History K n ↦ prefixHistory h hm) :=
  Measurable.of_eval fun i ↦ measurable_pi_apply (⟨i.val, Nat.lt_of_lt_of_le i.isLt hm⟩ : Fin n)

theorem prefixHistory_simulatePrefix {Ωalg S : Type*} {K T : ℕ}
    (alg : BanditAlgorithm Ωalg K S T) (enc : MemorylessEncoder S T)
    (ω : GameSampleSpace Ωalg K T) {m n : ℕ} (hmn : m ≤ n) (hn : n ≤ T) :
    prefixHistory (simulatePrefix alg enc ω n hn) hmn =
      simulatePrefix alg enc ω m (le_trans hmn hn) := by
  ext i : 1
  exact simulatePrefix_eq_of_le alg enc ω hmn hn i

/-- Future rewards and noises from round `T₁` onward (`T₁ ≤ s.val`). -/
abbrev FutureState (K T T₁ : ℕ) : Type :=
  ({p : Fin T × Fin K // T₁ ≤ p.1.val} → ℝ) × ({s : Fin T // T₁ ≤ s.val} → ℝ)

/-- Project `ω : GameSampleSpace Unit K T` onto `FutureState K T T₁`. -/
def futureState {K T : ℕ} (T₁ : ℕ) (ω : GameSampleSpace Unit K T) : FutureState K T T₁ :=
  (fun p ↦ ω.2.1 p.1, fun s ↦ ω.2.2 s.1)

theorem measurable_futureState {K T : ℕ} (T₁ : ℕ) :
    Measurable (futureState (K := K) (T := T) T₁) :=
  (Measurable.of_eval fun p ↦
      (measurable_pi_apply p.1).comp (measurable_fst.comp measurable_snd)).prodMk
    (Measurable.of_eval fun s ↦
      (measurable_pi_apply s.1).comp (measurable_snd.comp measurable_snd))

/-- Under `protocolMeasure (Measure.dirac ()) ν vNoise`, `pastState T₁` (rounds `< T₁`) is
independent of `futureState T₁` (rounds `≥ T₁`). -/
theorem indepFun_pastState_futureState {K T : ℕ} {B : ℝ} (ν : BanditInstance K B)
    (vNoise : ℝ≥0) (T₁ : ℕ) :
    IndepFun (pastState (Ωalg := Unit) (K := K) (T := T) T₁) (futureState (K := K) (T := T) T₁)
      (protocolMeasure (T := T) (Measure.dirac ()) ν vNoise) := by
  have : ∀ k : Fin K, IsProbabilityMeasure (ν.armDist k) := fun k ↦ (ν.arm_valid k).isProb
  let μX : Measure (Fin T × Fin K → ℝ) := Measure.pi fun p : Fin T × Fin K ↦ ν.armDist p.2
  let μZ : Measure (Fin T → ℝ) := Measure.pi fun _ : Fin T ↦ gaussianReal 0 vNoise
  have hiX : iIndepFun (fun (p : Fin T × Fin K) (f : Fin T × Fin K → ℝ) ↦ f p) μX :=
    iIndepFun_pi (X := fun _ ↦ id) (fun _ ↦ aemeasurable_id)
  let SX : Finset (Fin T × Fin K) := Finset.univ.filter (fun p ↦ p.1.val < T₁)
  let TX : Finset (Fin T × Fin K) := Finset.univ.filter (fun p ↦ T₁ ≤ p.1.val)
  have hdisjX : Disjoint SX TX := by
    rw [Finset.disjoint_left]
    intro p h1 h2
    simp only [SX, TX, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    omega
  have hindX : IndepFun (fun f : Fin T × Fin K → ℝ ↦ fun p : {p // p.1.val < T₁} ↦ f p.1)
      (fun f : Fin T × Fin K → ℝ ↦ fun p : {p // T₁ ≤ p.1.val} ↦ f p.1) μX :=
    (hiX.indepFun_finset SX TX hdisjX (fun p ↦ measurable_pi_apply p)).comp
      (Measurable.of_eval fun p : {p : Fin T × Fin K // p.1.val < T₁} ↦
        measurable_pi_apply (⟨p.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, p.2⟩⟩ : SX))
      (Measurable.of_eval fun p : {p : Fin T × Fin K // T₁ ≤ p.1.val} ↦
        measurable_pi_apply (⟨p.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, p.2⟩⟩ : TX))
  have hiZ : iIndepFun (fun (s : Fin T) (f : Fin T → ℝ) ↦ f s) μZ :=
    iIndepFun_pi (X := fun _ ↦ id) (fun _ ↦ aemeasurable_id)
  let SZ : Finset (Fin T) := Finset.univ.filter (fun s ↦ s.val < T₁)
  let TZ : Finset (Fin T) := Finset.univ.filter (fun s ↦ T₁ ≤ s.val)
  have hdisjZ : Disjoint SZ TZ := by
    rw [Finset.disjoint_left]
    intro s h1 h2
    simp only [SZ, TZ, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    omega
  have hindZ : IndepFun (fun f : Fin T → ℝ ↦ fun s : {s // s.val < T₁} ↦ f s.1)
      (fun f : Fin T → ℝ ↦ fun s : {s // T₁ ≤ s.val} ↦ f s.1) μZ :=
    (hiZ.indepFun_finset SZ TZ hdisjZ (fun s ↦ measurable_pi_apply s)).comp
      (Measurable.of_eval fun s : {s : Fin T // s.val < T₁} ↦
        measurable_pi_apply (⟨s.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, s.2⟩⟩ : SZ))
      (Measurable.of_eval fun s : {s : Fin T // T₁ ≤ s.val} ↦
        measurable_pi_apply (⟨s.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, s.2⟩⟩ : TZ))
  let F : (Fin T × Fin K → ℝ) × (Fin T → ℝ) →
      ({p : Fin T × Fin K // p.1.val < T₁} → ℝ) × ({s : Fin T // s.val < T₁} → ℝ) :=
    fun q ↦ (fun p ↦ q.1 p.1, fun s ↦ q.2 s.1)
  let G : (Fin T × Fin K → ℝ) × (Fin T → ℝ) → FutureState K T T₁ :=
    fun q ↦ (fun p ↦ q.1 p.1, fun s ↦ q.2 s.1)
  have hF : Measurable F :=
    (Measurable.of_eval fun p : {p : Fin T × Fin K // p.1.val < T₁} ↦
        (measurable_pi_apply p.1).comp measurable_fst).prodMk
      (Measurable.of_eval fun s : {s : Fin T // s.val < T₁} ↦
        (measurable_pi_apply s.1).comp measurable_snd)
  have hG : Measurable G :=
    (measurable_futureState T₁).comp ((measurable_const (a := ())).prodMk measurable_id)
  have hindFG : IndepFun F G (μX.prod μZ) := by
    let X₁ : (Fin T × Fin K → ℝ) → ({p : Fin T × Fin K // p.1.val < T₁} → ℝ) :=
      fun f p ↦ f p.1
    let X₂ : (Fin T × Fin K → ℝ) → ({p : Fin T × Fin K // T₁ ≤ p.1.val} → ℝ) :=
      fun f p ↦ f p.1
    let Z₁ : (Fin T → ℝ) → ({s : Fin T // s.val < T₁} → ℝ) :=
      fun f s ↦ f s.1
    let Z₂ : (Fin T → ℝ) → ({s : Fin T // T₁ ≤ s.val} → ℝ) :=
      fun f s ↦ f s.1
    have hX₁ : Measurable X₁ := Measurable.of_eval fun p ↦ measurable_pi_apply p.1
    have hX₂ : Measurable X₂ := Measurable.of_eval fun p ↦ measurable_pi_apply p.1
    have hZ₁ : Measurable Z₁ := Measurable.of_eval fun s ↦ measurable_pi_apply s.1
    have hZ₂ : Measurable Z₂ := Measurable.of_eval fun s ↦ measurable_pi_apply s.1
    have hindX_prod : μX.map (fun f ↦ (X₁ f, X₂ f)) = (μX.map X₁).prod (μX.map X₂) :=
      (indepFun_iff_map_prod_eq_prod_map_map hX₁.aemeasurable hX₂.aemeasurable).mp hindX
    have hindZ_prod : μZ.map (fun f ↦ (Z₁ f, Z₂ f)) = (μZ.map Z₁).prod (μZ.map Z₂) :=
      (indepFun_iff_map_prod_eq_prod_map_map hZ₁.aemeasurable hZ₂.aemeasurable).mp hindZ
    let m₁ := μX.map X₁
    let m₂ := μX.map X₂
    let m₃ := μZ.map Z₁
    let m₄ := μZ.map Z₂
    have : IsProbabilityMeasure m₁ :=
      ⟨by rw [Measure.map_apply hX₁ MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
    have : IsProbabilityMeasure m₂ :=
      ⟨by rw [Measure.map_apply hX₂ MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
    have : IsProbabilityMeasure m₃ :=
      ⟨by rw [Measure.map_apply hZ₁ MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
    have : IsProbabilityMeasure m₄ :=
      ⟨by rw [Measure.map_apply hZ₂ MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
    let φ : ((({p : Fin T × Fin K // p.1.val < T₁} → ℝ) ×
          ({p : Fin T × Fin K // T₁ ≤ p.1.val} → ℝ)) ×
        (({s : Fin T // s.val < T₁} → ℝ) ×
          ({s : Fin T // T₁ ≤ s.val} → ℝ))) →
        ((({p : Fin T × Fin K // p.1.val < T₁} → ℝ) ×
          ({s : Fin T // s.val < T₁} → ℝ)) ×
        (({p : Fin T × Fin K // T₁ ≤ p.1.val} → ℝ) ×
          ({s : Fin T // T₁ ≤ s.val} → ℝ))) :=
      fun p ↦ ((p.1.1, p.2.1), (p.1.2, p.2.2))
    have hφ_mp : MeasurePreserving φ ((m₁.prod m₂).prod (m₃.prod m₄))
        ((m₁.prod m₃).prod (m₂.prod m₄)) := by
      have h1 := measurePreserving_prodAssoc m₁ m₂ (m₃.prod m₄)
      have h2 := (MeasurePreserving.id m₁).prod (measurePreserving_prodAssoc m₂ m₃ m₄).symm
      have h3 := (MeasurePreserving.id m₁).prod
        ((Measure.measurePreserving_swap (μ := m₂) (ν := m₃)).prod (MeasurePreserving.id m₄))
      have h4 := (MeasurePreserving.id m₁).prod (measurePreserving_prodAssoc m₃ m₂ m₄)
      have h5 := (measurePreserving_prodAssoc m₁ m₃ (m₂.prod m₄)).symm
      exact h5.comp (h4.comp (h3.comp (h2.comp h1)))
    refine (indepFun_iff_map_prod_eq_prod_map_map hF.aemeasurable hG.aemeasurable).mpr ?_
    have hLHS : (μX.prod μZ).map (fun q ↦ (F q, G q)) =
        ((m₁.prod m₂).prod (m₃.prod m₄)).map φ := by
      have hpm : (μX.prod μZ).map (Prod.map (fun f ↦ (X₁ f, X₂ f)) (fun f ↦ (Z₁ f, Z₂ f))) =
          (m₁.prod m₂).prod (m₃.prod m₄) := by
        rw [← Measure.map_prod_map μX μZ (hX₁.prodMk hX₂) (hZ₁.prodMk hZ₂),
          hindX_prod, hindZ_prod]
      rw [← hpm, Measure.map_map (by fun_prop) ((hX₁.prodMk hX₂).prodMap (hZ₁.prodMk hZ₂))]
      rfl
    have hRHS : ((μX.prod μZ).map F).prod ((μX.prod μZ).map G) =
        (m₁.prod m₃).prod (m₂.prod m₄) := by
      have hF' : (μX.prod μZ).map F = m₁.prod m₃ := (Measure.map_prod_map μX μZ hX₁ hZ₁).symm
      have hG' : (μX.prod μZ).map G = m₂.prod m₄ := (Measure.map_prod_map μX μZ hX₂ hZ₂).symm
      rw [hF', hG']
    rw [hLHS, hRHS, hφ_mp.map_eq]
  have hpast_eq : pastState (Ωalg := Unit) (K := K) (T := T) T₁ =
      fun ω : GameSampleSpace Unit K T ↦ (ω.1, F ω.2) := rfl
  have hfut_eq : futureState (K := K) (T := T) T₁ =
      fun ω : GameSampleSpace Unit K T ↦ G ω.2 := rfl
  rw [hpast_eq, hfut_eq, indepFun_iff_measure_inter_preimage_eq_mul]
  intro U V hU hV
  rw [indepFun_iff_measure_inter_preimage_eq_mul] at hindFG
  have hpreU : (fun ω : GameSampleSpace Unit K T ↦ (ω.1, F ω.2)) ⁻¹' U =
      Set.univ ×ˢ (F ⁻¹' (Prod.mk () ⁻¹' U)) := by
    ext ⟨u, q⟩
    cases u
    simp
  have hpreV : (fun ω : GameSampleSpace Unit K T ↦ G ω.2) ⁻¹' V = Set.univ ×ˢ (G ⁻¹' V) := by
    ext ⟨u, q⟩; simp
  rw [hpreU, hpreV, Set.prod_inter_prod, Set.univ_inter, protocolMeasure_def, Measure.prod_prod,
    Measure.prod_prod, Measure.prod_prod, measure_univ, one_mul, one_mul, one_mul]
  exact hindFG (Prod.mk () ⁻¹' U) V (hU.preimage measurable_prodMk_left) hV

private lemma integrable_finset_sum_ue {α ι : Type*} [MeasurableSpace α]
    (μ : Measure α) (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun a ↦ ∑ i ∈ s, f i a) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_ue {α ι : Type*} [MeasurableSpace α]
    (μ : Measure α) (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ a, ∑ i ∈ s, f i a ∂μ = ∑ i ∈ s, ∫ a, f i a ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_finset_sum_ue μ s f fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-- Square-integrability and MSE bound for a uniform-exploration sub-phase of `τ ≥ 1` pulls per
arm starting at `t₀` (`t₀ + K * τ ≤ T`) with `CAS` scaling `θ ≠ 0`:
if `est k ω = (1 / τ) * ∑ r : Fin τ, (ω.2.1 (t(k, r), k) + ω.2.2 t(k, r) / θ)`, then
`(est k ω - ν.mean k)^2` is integrable and
`∫ ω, (est k ω - ν.mean k) ^ 2 ∂μ ≤ (1 + (vNoise : ℝ) / θ ^ 2) / τ`. -/
theorem subphase_mean_est_mse_le {K T : ℕ} {B : ℝ} (ν : BanditInstance K B) (vNoise : ℝ≥0)
    {t₀ τ : ℕ} (hτ : 1 ≤ τ) (ht_bound : t₀ + K * τ ≤ T) {θ : ℝ} (hθ : θ ≠ 0)
    (est : Fin K → GameSampleSpace Unit K T → ℝ)
    (hest_eq : ∀ (k : Fin K) (ω : GameSampleSpace Unit K T),
      est k ω = (1 / (τ : ℝ)) * ∑ r : Fin τ,
        let tr : Fin T := ⟨t₀ + k.val * τ + r.val, by
          have hk1 : (k.val + 1) * τ ≤ K * τ := Nat.mul_le_mul_right τ k.isLt
          have hk2 : k.val * τ + τ ≤ K * τ := by linarith
          omega⟩
        (ω.2.1 (tr, k) + ω.2.2 tr / θ))
    (k : Fin K) :
    Integrable (fun ω ↦ (est k ω - ν.mean k) ^ 2)
      (protocolMeasure (T := T) (Measure.dirac ()) ν vNoise) ∧
    ∫ ω, (est k ω - ν.mean k) ^ 2
      ∂(protocolMeasure (T := T) (Measure.dirac ()) ν vNoise) ≤
        (1 + (vNoise : ℝ) / θ ^ 2) / (τ : ℝ) := by
  let μ := protocolMeasure (T := T) (Measure.dirac ()) ν vNoise
  have hτ_pos : (0 : ℝ) < τ := Nat.cast_pos.mpr (by omega)
  let tr : Fin τ → Fin T := fun r ↦ ⟨t₀ + k.val * τ + r.val, by
    have hk1 : (k.val + 1) * τ ≤ K * τ := Nat.mul_le_mul_right τ k.isLt
    have hk2 : k.val * τ + τ ≤ K * τ := by linarith
    omega⟩
  have htr_inj : Function.Injective tr := by
    intro r₁ r₂ h
    have hval := congrArg Fin.val h
    dsimp [tr] at hval
    exact Fin.ext (by omega)
  let W : Fin τ → GameSampleSpace Unit K T → ℝ := fun r ω ↦
    (ω.2.1 (tr r, k) - ν.mean k) + θ⁻¹ * ω.2.2 (tr r)
  let c : ℝ := 1 + (vNoise : ℝ) / θ ^ 2
  have hc_nonneg : 0 ≤ c := by positivity
  have hW_subg : ∀ r : Fin τ, HasSubgaussianMGF (W r) (NNReal.mk c hc_nonneg) μ := by
    intro r
    have hlawX := hasLaw_reward_protocolMeasure (Measure.dirac ()) ν vNoise (tr r) k
    have hlawZ := hasLaw_noise_protocolMeasure (Measure.dirac ()) ν vNoise (tr r)
    have h1 := (ν.arm_valid k).subgaussian_centered
    change HasSubgaussianMGF (fun x : ℝ ↦ x - ν.mean k) 1 (ν.armDist k) at h1
    have hX : HasSubgaussianMGF (fun ω : GameSampleSpace Unit K T ↦ ω.2.1 (tr r, k) - ν.mean k)
        (NNReal.mk 1 zero_le_one) μ := by
      refine ⟨fun lam ↦ ?_, fun lam ↦ ?_⟩
      · have hi := h1.integrable_exp_mul lam
        rw [← hlawX.map_eq] at hi
        exact (integrable_map_measure hi.aestronglyMeasurable hlawX.aemeasurable).mp hi
      · have hmgf : mgf (fun ω : GameSampleSpace Unit K T ↦ ω.2.1 (tr r, k) - ν.mean k) μ lam =
            mgf (fun x : ℝ ↦ x - ν.mean k) (ν.armDist k) lam := by
          rw [mgf, mgf, ← hlawX.map_eq, integral_map hlawX.aemeasurable (by fun_prop)]
        rw [hmgf]
        exact h1.mgf_le lam
    have hindXZ : IndepFun (fun ω : GameSampleSpace Unit K T ↦ ω.2.1 (tr r, k))
        (fun ω : GameSampleSpace Unit K T ↦ ω.2.2 (tr r)) μ :=
      indepFun_reward_noise_protocolMeasure (Measure.dirac ()) ν vNoise (tr r) k
    have hadd := HasSubgaussianMGF.add_const_mul_gaussian (a := θ⁻¹) hX hlawZ
      (hindXZ.comp (measurable_id.sub measurable_const) measurable_id)
    have hparam : NNReal.mk 1 zero_le_one + NNReal.mk (θ⁻¹ ^ 2) (sq_nonneg _) * vNoise =
        NNReal.mk c hc_nonneg := by
      ext
      simp only [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_mk, c]
      field_simp [hθ]
    rwa [hparam] at hadd
  have hW_mean : ∀ r : Fin τ, ∫ ω, W r ω ∂μ = 0 := fun r ↦ (hW_subg r).integral_eq_zero
  have hW_sq : ∀ r : Fin τ, ∫ ω, W r ω ^ 2 ∂μ ≤ c := fun r ↦
    HasSubgaussianMGF.integral_sq_le (hW_subg r)
  have hW_int : ∀ r : Fin τ, Integrable (W r) μ := fun r ↦
    ((hW_subg r).memLp 2).integrable one_le_two
  have hW_int_sq : ∀ r : Fin τ, Integrable (fun ω ↦ W r ω ^ 2) μ := fun r ↦
    ((hW_subg r).memLp 2).integrable_sq
  have hW_indep : ∀ r₁ r₂ : Fin τ, r₁ ≠ r₂ → IndepFun (W r₁) (W r₂) μ := by
    intro r₁ r₂ hne
    have htr_ne : tr r₁ ≠ tr r₂ := fun h ↦ hne (htr_inj h)
    have hr1_lt_r2_or : (tr r₁).val < (tr r₂).val ∨ (tr r₂).val < (tr r₁).val := by
      have : (tr r₁).val ≠ (tr r₂).val := fun h ↦ htr_ne (Fin.ext h)
      omega
    rcases hr1_lt_r2_or with hlt | hgt
    · have hind := indepFun_pastState_round (Measure.dirac ()) ν vNoise (tr r₂)
      let proj : PastState Unit K T (tr r₂).val → ℝ := fun st ↦
        (st.2.1 ⟨(tr r₁, k), hlt⟩ - ν.mean k) + θ⁻¹ * st.2.2 ⟨tr r₁, hlt⟩
      have hproj : Measurable proj :=
        (((measurable_pi_apply (⟨(tr r₁, k), hlt⟩ :
              {p : Fin T × Fin K // p.1.val < (tr r₂).val})).comp
            (measurable_fst.comp measurable_snd)).sub measurable_const).add
          (measurable_const.mul
            ((measurable_pi_apply (⟨tr r₁, hlt⟩ : {s : Fin T // s.val < (tr r₂).val})).comp
              (measurable_snd.comp measurable_snd)))
      let eval2 : (Fin K → ℝ) × ℝ → ℝ := fun q ↦ (q.1 k - ν.mean k) + θ⁻¹ * q.2
      have heval2 : Measurable eval2 :=
        (((measurable_pi_apply k).comp measurable_fst).sub measurable_const).add
          (measurable_const.mul measurable_snd)
      exact hind.comp hproj heval2
    · have hind := indepFun_pastState_round (Measure.dirac ()) ν vNoise (tr r₁)
      let proj : PastState Unit K T (tr r₁).val → ℝ := fun st ↦
        (st.2.1 ⟨(tr r₂, k), hgt⟩ - ν.mean k) + θ⁻¹ * st.2.2 ⟨tr r₂, hgt⟩
      have hproj : Measurable proj :=
        (((measurable_pi_apply (⟨(tr r₂, k), hgt⟩ :
              {p : Fin T × Fin K // p.1.val < (tr r₁).val})).comp
            (measurable_fst.comp measurable_snd)).sub measurable_const).add
          (measurable_const.mul
            ((measurable_pi_apply (⟨tr r₂, hgt⟩ : {s : Fin T // s.val < (tr r₁).val})).comp
              (measurable_snd.comp measurable_snd)))
      let eval1 : (Fin K → ℝ) × ℝ → ℝ := fun q ↦ (q.1 k - ν.mean k) + θ⁻¹ * q.2
      have heval1 : Measurable eval1 :=
        (((measurable_pi_apply k).comp measurable_fst).sub measurable_const).add
          (measurable_const.mul measurable_snd)
      exact (hind.comp hproj heval1).symm
  have hdiff_eq : (fun ω : GameSampleSpace Unit K T ↦ (est k ω - ν.mean k) ^ 2) =
      fun ω ↦ (1 / (τ : ℝ)) ^ 2 * (∑ r : Fin τ, W r ω) ^ 2 := by
    ext ω
    rw [hest_eq]
    have hsum : (∑ r : Fin τ, (ω.2.1 (tr r, k) + ω.2.2 (tr r) / θ)) - (τ : ℝ) * ν.mean k =
        ∑ r : Fin τ, W r ω := by
      have hconst : (τ : ℝ) * ν.mean k = ∑ _r : Fin τ, ν.mean k := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [hconst, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      dsimp [W, div_eq_mul_inv]
      ring
    have hlin : (1 / (τ : ℝ)) * (∑ r : Fin τ, (ω.2.1 (tr r, k) + ω.2.2 (tr r) / θ)) - ν.mean k =
        (1 / (τ : ℝ)) * (∑ r : Fin τ, W r ω) := by
      have hsum' : ∑ r : Fin τ, (ω.2.1 (tr r, k) + ω.2.2 (tr r) / θ) =
          (∑ r : Fin τ, W r ω) + (τ : ℝ) * ν.mean k := by linarith
      rw [hsum', mul_add, ← mul_assoc, one_div_mul_cancel hτ_pos.ne', one_mul, add_sub_cancel_right]
    rw [hlin, mul_pow]
  have hsq_expand : (fun ω : GameSampleSpace Unit K T ↦ (∑ r : Fin τ, W r ω) ^ 2) =
      fun ω ↦ ∑ r₁ : Fin τ, ∑ r₂ : Fin τ, W r₁ ω * W r₂ ω := by
    ext ω
    rw [sq, Finset.sum_mul_sum]
  have hpair_int : ∀ r₁ r₂ : Fin τ, Integrable (fun ω ↦ W r₁ ω * W r₂ ω) μ := by
    intro r₁ r₂
    by_cases h : r₁ = r₂
    · subst h
      simpa [sq] using hW_int_sq r₁
    · exact (hW_indep r₁ r₂ h).integrable_mul (hW_int r₁) (hW_int r₂)
  have hsq_int : Integrable (fun ω ↦ (∑ r : Fin τ, W r ω) ^ 2) μ := by
    rw [hsq_expand]
    exact integrable_finset_sum_ue μ Finset.univ _ fun r₁ _ ↦
      integrable_finset_sum_ue μ Finset.univ _ fun r₂ _ ↦ hpair_int r₁ r₂
  refine ⟨?_, ?_⟩
  · rw [hdiff_eq]
    exact hsq_int.const_mul _
  · rw [hdiff_eq, integral_const_mul]
    have hsum_int : ∫ ω, (∑ r : Fin τ, W r ω) ^ 2 ∂μ ≤ (τ : ℝ) * c := by
      rw [hsq_expand, integral_finset_sum_ue μ Finset.univ _ fun r₁ _ ↦
        integrable_finset_sum_ue μ Finset.univ _ fun r₂ _ ↦ hpair_int r₁ r₂]
      calc ∑ r₁ : Fin τ, ∫ ω, ∑ r₂ : Fin τ, W r₁ ω * W r₂ ω ∂μ
          = ∑ r₁ : Fin τ, ∑ r₂ : Fin τ, ∫ ω, W r₁ ω * W r₂ ω ∂μ := by
            refine Finset.sum_congr rfl fun r₁ _ ↦ ?_
            exact integral_finset_sum_ue μ Finset.univ _ fun r₂ _ ↦ hpair_int r₁ r₂
        _ = ∑ r₁ : Fin τ, ∫ ω, W r₁ ω ^ 2 ∂μ := by
            refine Finset.sum_congr rfl fun r₁ _ ↦ ?_
            rw [Finset.sum_eq_single r₁]
            · simp [sq]
            · intro r₂ _ hne
              change ∫ ω, (W r₁ * W r₂) ω ∂μ = 0
              rw [(hW_indep r₁ r₂ hne.symm).integral_mul_eq_mul_integral
                (hW_int r₁).aestronglyMeasurable (hW_int r₂).aestronglyMeasurable,
                hW_mean r₁, zero_mul]
            · intro hmem
              exact absurd (Finset.mem_univ r₁) hmem
        _ ≤ ∑ _r₁ : Fin τ, c := Finset.sum_le_sum fun r₁ _ ↦ hW_sq r₁
        _ = (τ : ℝ) * c := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    calc (1 / (τ : ℝ)) ^ 2 * ∫ ω, (∑ r : Fin τ, W r ω) ^ 2 ∂μ
        ≤ (1 / (τ : ℝ)) ^ 2 * ((τ : ℝ) * c) := mul_le_mul_of_nonneg_left hsum_int (sq_nonneg _)
      _ = c / (τ : ℝ) := by field_simp [hτ_pos.ne']

/-- Phase-2 UCB bridge lemma: if `sch` runs Phase 1 on rounds `< T₁` (`T₁ ≤ T`) and in Phase 2
(`T₁ ≤ t.val`) runs UCB with parameter `η₂`, sends side information `S_t = est (prefixHistory h T₁)
A_t`, encodes with `casEncode θ₂`, and decodes with `casDecode θ₂`, where `est` on Phase 1 is
square-integrable with per-arm MSE at most `mseBound`, then:
1. For every Phase-2 round `t` (`T₁ ≤ t.val`), `∫ ω, (ω.2.1 (t, A_t) - S_t)^2 ∂μ ≤ 1 + mseBound`.
2. When `1 + (vNoise : ℝ) / θ₂ ^ 2 ≤ η₂`, the two-phase expected cumulative regret is at most
   `2 * B * (T₁ : ℝ) + 8 * Real.sqrt (η₂ * K * T * Real.log T) + 6 * K * B`. -/
theorem phase2_ucb_mse_and_regret {K T T₁ : ℕ} [NeZero K] {B θ₂ η₂ mseBound : ℝ}
    (hT₁ : T₁ ≤ T) (hB : 0 ≤ B) (hθ₂ : θ₂ ≠ 0) (hη₂ : 0 < η₂)
    (sch : ChannelScheme Unit K ℝ T) (hμalg : sch.μalg = Measure.dirac ())
    (est : History K T₁ → Fin K → ℝ)
    (hest_meas : ∀ k : Fin K, Measurable (fun h : History K T₁ ↦ est h k))
    (hside2 : ∀ (t : Fin T) (ht : T₁ ≤ t.val) (h : History K t.val),
      sch.alg.sideInfo t () h = est (prefixHistory h ht) (sch.alg.arm t () h))
    (henc2 : ∀ (t : Fin T) (_ht : T₁ ≤ t.val) (x s : ℝ), sch.enc t x s = casEncode θ₂ x s)
    (hdec2 : ∀ (t : Fin T) (_ht : T₁ ≤ t.val) (h : History K t.val) (y s : ℝ),
      sch.alg.decode t () h y s = casDecode θ₂ y s)
    (harm2 : ∀ (t : Fin T) (ht : T₁ ≤ t.val) (h : History K t.val),
      sch.alg.arm t () h = ucbSelectArmDecoded T₁ η₂ t
        (fun s y ↦ if T₁ ≤ s.val then
          casDecode θ₂ y (est (prefixHistory h ht) (h s).1) else 0) h)
    (ν : BanditInstance K B) (vNoise : ℝ≥0)
    (hest_int : ∀ k : Fin K,
      Integrable (fun ω ↦ (est (simulatePrefix sch.alg sch.enc ω T₁ hT₁) k - ν.mean k) ^ 2)
        (protocolMeasure (T := T) (Measure.dirac ()) ν vNoise))
    (hest_mse : ∀ k : Fin K,
      ∫ ω, (est (simulatePrefix sch.alg sch.enc ω T₁ hT₁) k - ν.mean k) ^ 2
        ∂(protocolMeasure (T := T) (Measure.dirac ()) ν vNoise) ≤ mseBound) :
    (∀ (t : Fin T) (_ht : T₁ ≤ t.val),
      Integrable (fun ω ↦ (ω.2.1 (t, chosenArm sch.alg sch.enc t ω) -
        chosenSideInfo sch.alg sch.enc t ω) ^ 2)
        (protocolMeasure (T := T) (Measure.dirac ()) ν vNoise) ∧
      ∫ ω, (ω.2.1 (t, chosenArm sch.alg sch.enc t ω) - chosenSideInfo sch.alg sch.enc t ω) ^ 2
        ∂(protocolMeasure (T := T) (Measure.dirac ()) ν vNoise) ≤ 1 + mseBound) ∧
    (1 + (vNoise : ℝ) / θ₂ ^ 2 ≤ η₂ →
      expectedRegret sch ν vNoise ≤
        2 * B * (T₁ : ℝ) + 8 * Real.sqrt (η₂ * K * T * Real.log T) + 6 * K * B) := by
  let μ := protocolMeasure (T := T) (Measure.dirac ()) ν vNoise
  have hdec2_val : ∀ (s : Fin T) (hs : T₁ ≤ s.val) (ω : GameSampleSpace Unit K T),
      decodedReward sch.alg sch.enc s ω = ω.2.1 (s, chosenArm sch.alg sch.enc s ω) +
        ω.2.2 s / θ₂ := by
    intro s hs ω
    simp only [decodedReward_def, channelOutput_def, encodedSymbol_def]
    rw [hdec2 s hs, henc2 s hs, casDecode_casEncode_add_noise hθ₂]
  have hfuture_factor : ∀ (n : ℕ) (hnT₁ : T₁ ≤ n) (hnT : n ≤ T),
      ∃ Φ : FutureState K T T₁ →
          (∀ s : Fin T, T₁ ≤ s.val → s.val < n → Fin K × ℝ),
        (∀ s hs1 hs2, Measurable (fun fut : FutureState K T T₁ ↦ Φ fut s hs1 hs2)) ∧
        ∀ (ω : GameSampleSpace Unit K T) (s : Fin T) (hs1 : T₁ ≤ s.val) (hs2 : s.val < n),
          Φ (futureState T₁ ω) s hs1 hs2 =
            (chosenArm sch.alg sch.enc s ω, decodedReward sch.alg sch.enc s ω) := by
    intro n
    induction n with
    | zero =>
      intro hnT₁ _
      refine ⟨fun _ s _ hs2 ↦ absurd hs2 (by omega), fun _ _ hs2 ↦ absurd hs2 (by omega),
        fun _ _ _ hs2 ↦ absurd hs2 (by omega)⟩
    | succ m ih =>
      intro hnT₁ hnT
      rcases Nat.eq_or_lt_of_le hnT₁ with rfl | hlt
      · refine ⟨fun _ s hs1 hs2 ↦ absurd (lt_of_le_of_lt hs1 hs2) (lt_irrefl _),
          fun _ hs1 hs2 ↦ absurd (lt_of_le_of_lt hs1 hs2) (lt_irrefl _),
          fun _ _ hs1 hs2 ↦ absurd (lt_of_le_of_lt hs1 hs2) (lt_irrefl _)⟩
      · have hmT₁ : T₁ ≤ m := Nat.le_of_lt_succ hlt
        have hmT : m ≤ T := Nat.le_of_succ_le hnT
        obtain ⟨Φprev, hΦprev_meas, hΦprev_eq⟩ := ih hmT₁ hmT
        let tm : Fin T := ⟨m, hnT⟩
        let histFrom : FutureState K T T₁ → History K tm.val := fun fut r ↦
          if hr : T₁ ≤ r.val then Φprev fut ⟨r.val, lt_trans r.isLt hnT⟩ hr r.isLt
          else (⟨0, NeZero.pos K⟩, 0)
        have hhistFrom_meas : Measurable histFrom := by
          refine Measurable.of_eval fun r ↦ ?_
          dsimp [histFrom]
          split_ifs with hr
          · exact hΦprev_meas ⟨r.val, lt_trans r.isLt hnT⟩ hr r.isLt
          · exact measurable_const
        let nextArm : FutureState K T T₁ → Fin K := fun fut ↦
          ucbSelectArm T₁ η₂ tm (histFrom fut)
        have hnextArm_meas : Measurable nextArm :=
          (measurable_ucbSelectArm T₁ η₂ tm).comp hhistFrom_meas
        let nextDec : FutureState K T T₁ → ℝ := fun fut ↦
          fut.1 ⟨(tm, nextArm fut), hmT₁⟩ + fut.2 ⟨tm, hmT₁⟩ / θ₂
        have hnextDec_meas : Measurable nextDec := by
          classical
          have heval : Measurable (fun fut : FutureState K T T₁ ↦
              fut.1 ⟨(tm, nextArm fut), hmT₁⟩) := by
            have heq : (fun fut : FutureState K T T₁ ↦ fut.1 ⟨(tm, nextArm fut), hmT₁⟩) =
                fun fut ↦ ∑ k : Fin K, if nextArm fut = k then fut.1 ⟨(tm, k), hmT₁⟩ else 0 := by
              ext fut; simp
            rw [heq]
            refine Finset.measurable_sum Finset.univ fun k _ ↦ ?_
            exact Measurable.ite (measurableSet_eq_fun hnextArm_meas measurable_const)
              ((measurable_pi_apply (⟨(tm, k), hmT₁⟩ : {p : Fin T × Fin K // T₁ ≤ p.1.val})).comp
                measurable_fst) measurable_const
          exact heval.add (((measurable_pi_apply (⟨tm, hmT₁⟩ : {s : Fin T // T₁ ≤ s.val})).comp
            measurable_snd).div_const _)
        let Φ : FutureState K T T₁ → (∀ s : Fin T, T₁ ≤ s.val → s.val < m + 1 → Fin K × ℝ) :=
          fun fut s hs1 hs2 ↦
            if hsm : s.val < m then Φprev fut s hs1 hsm else (nextArm fut, nextDec fut)
        refine ⟨Φ, fun s hs1 hs2 ↦ ?_, fun ω s hs1 hs2 ↦ ?_⟩
        · dsimp [Φ]
          split_ifs with hsm
          · exact hΦprev_meas s hs1 hsm
          · exact hnextArm_meas.prodMk hnextDec_meas
        · dsimp [Φ]
          split_ifs with hsm
          · exact hΦprev_eq ω s hs1 hsm
          · have hstm : s = tm := Fin.ext (by dsimp [tm]; omega)
            subst hstm
            have harm_eq : nextArm (futureState T₁ ω) = chosenArm sch.alg sch.enc tm ω := by
              let h := simulatePrefix sch.alg sch.enc ω tm.val tm.isLt.le
              let dec : Fin tm.val → ℝ → ℝ := fun r y ↦
                if hr : T₁ ≤ r.val then
                  casDecode θ₂ y (est (prefixHistory h hmT₁) (h r).1)
                else 0
              have harm_tm : chosenArm sch.alg sch.enc tm ω =
                  ucbSelectArmDecoded T₁ η₂ tm dec h := harm2 tm hmT₁ h
              rw [harm_tm]
              dsimp [nextArm]
              rw [ucbSelectArm_def, ucbSelectArmDecoded_def]
              congr 1
              ext a
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              have hidx_eq : ∀ j : Fin K,
                  ucbIndexFrom T₁ (extendHistory tm (histFrom (futureState T₁ ω)))
                    (fun r ↦ (extendHistory tm (histFrom (futureState T₁ ω)) r).2) η₂ tm j =
                    ucbIndexFrom T₁ (extendHistory tm h)
                      (decodedHistoryRewards tm dec h) η₂ tm j := by
                intro j
                have htr : ∀ (r : Fin T) (hr : r.val < tm.val),
                    runTranscript sch.alg sch.enc ω r = h ⟨r.val, hr⟩ := fun r hr ↦
                  simulatePrefix_eq_of_le sch.alg sch.enc ω tm.isLt.le le_rfl ⟨r.val, hr⟩
                have hfilt : (Finset.univ.filter fun r : Fin T ↦
                    T₁ ≤ r.val ∧ r < tm ∧
                      (extendHistory tm (histFrom (futureState T₁ ω)) r).1 = j) =
                    (Finset.univ.filter fun r : Fin T ↦
                      T₁ ≤ r.val ∧ r < tm ∧ (extendHistory tm h r).1 = j) := by
                  ext r
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                  constructor
                  · rintro ⟨hr1, hr2, hr3⟩
                    have hlt_r : r.val < tm.val := hr2
                    rw [extendHistory_of_lt tm _ hlt_r] at hr3 ⊢
                    dsimp [histFrom] at hr3
                    rw [dite_eq_left hr1, congrArg Prod.fst (hΦprev_eq ω r hr1 hlt_r)] at hr3
                    dsimp only at hr3
                    rw [← htr r hlt_r, runTranscript_eq_channelOutput]
                    exact ⟨hr1, hr2, hr3⟩
                  · rintro ⟨hr1, hr2, hr3⟩
                    have hlt_r : r.val < tm.val := hr2
                    refine ⟨hr1, hr2, ?_⟩
                    rw [extendHistory_of_lt tm _ hlt_r] at hr3 ⊢
                    dsimp [histFrom]
                    rw [dite_eq_left hr1, congrArg Prod.fst (hΦprev_eq ω r hr1 hlt_r)]
                    dsimp only
                    rw [← htr r hlt_r, runTranscript_eq_channelOutput] at hr3
                    exact hr3
                have hcnt : pullCountFrom T₁ (extendHistory tm (histFrom (futureState T₁ ω))) tm j =
                    pullCountFrom T₁ (extendHistory tm h) tm j := by
                  simp [pullCountFrom_def, hfilt]
                have hmean : empMeanFrom T₁ (extendHistory tm (histFrom (futureState T₁ ω)))
                    (fun r ↦ (extendHistory tm (histFrom (futureState T₁ ω)) r).2) tm j =
                    empMeanFrom T₁ (extendHistory tm h) (decodedHistoryRewards tm dec h) tm j := by
                  simp only [empMeanFrom_def, hcnt]
                  congr 1
                  rw [hfilt]
                  refine Finset.sum_congr rfl fun r hr ↦ ?_
                  obtain ⟨_, hr1, hr2, _⟩ := Finset.mem_filter.mp hr
                  have hlt_r : r.val < tm.val := hr2
                  rw [extendHistory_of_lt tm (histFrom (futureState T₁ ω)) hlt_r]
                  dsimp [histFrom]
                  rw [dite_eq_left hr1, congrArg Prod.snd (hΦprev_eq ω r hr1 hlt_r),
                    hdec2_val r hr1 ω]
                  simp only [decodedHistoryRewards_def, dec, dite_eq_left hlt_r, dite_eq_left hr1]
                  rw [← htr r hlt_r, runTranscript_eq_channelOutput]
                  have hside_r : chosenSideInfo sch.alg sch.enc r ω =
                      est (prefixHistory h hmT₁) (chosenArm sch.alg sch.enc r ω) := by
                    simp only [chosenSideInfo_def, chosenArm_def]
                    rw [Subsingleton.elim ω.1 (), hside2 r hr1,
                      prefixHistory_simulatePrefix, prefixHistory_simulatePrefix]
                  rw [← hside_r]
                  simp only [channelOutput_def, encodedSymbol_def]
                  rw [henc2 r hr1, casDecode_casEncode_add_noise hθ₂]
                simp [ucbIndexFrom_def, hcnt, hmean]
              simp only [hidx_eq]
            refine Prod.ext harm_eq ?_
            rw [hdec2_val tm hmT₁ ω, ← harm_eq]
            rfl
  -- Part 1: Phase-2 centered-reward square-integrability and second-moment bound
  have hpart1 : ∀ (t : Fin T) (_ht : T₁ ≤ t.val),
      Integrable (fun ω ↦ (ω.2.1 (t, chosenArm sch.alg sch.enc t ω) -
        chosenSideInfo sch.alg sch.enc t ω) ^ 2) μ ∧
      ∫ ω, (ω.2.1 (t, chosenArm sch.alg sch.enc t ω) - chosenSideInfo sch.alg sch.enc t ω) ^ 2
        ∂μ ≤ 1 + mseBound := by
    intro t ht
    obtain ⟨Φ, hΦ_meas, hΦ_eq⟩ := hfuture_factor (t.val + 1) (Nat.le_succ_of_le ht) t.isLt
    have harm_fut : Measurable (fun fut : FutureState K T T₁ ↦
        (Φ fut t ht (Nat.lt_succ_self t.val)).1) :=
      measurable_fst.comp (hΦ_meas t ht (Nat.lt_succ_self t.val))
    have harm_eq_fut : ∀ ω, chosenArm sch.alg sch.enc t ω =
        (Φ (futureState T₁ ω) t ht (Nat.lt_succ_self t.val)).1 := fun ω ↦
      (congrArg Prod.fst (hΦ_eq ω t ht (Nat.lt_succ_self t.val))).symm
    let estPast : PastState Unit K T T₁ → Fin K → ℝ := fun st k ↦
      est (simulatePrefix sch.alg sch.enc (st.1, fun p ↦ if hp : p.1.val < T₁ then st.2.1 ⟨p, hp⟩
        else 0, fun s ↦ if hs : s.val < T₁ then st.2.2 ⟨s, hs⟩ else 0) T₁ hT₁) k
    have hest_past_eq : ∀ (ω : GameSampleSpace Unit K T) (k : Fin K),
        est (simulatePrefix sch.alg sch.enc ω T₁ hT₁) k = estPast (pastState T₁ ω) k := by
      intro ω k
      congr 1
      have hsim_eq : ∀ (n : ℕ) (hn : n ≤ T₁),
          simulatePrefix sch.alg sch.enc ω n (le_trans hn hT₁) =
            simulatePrefix sch.alg sch.enc
              (ω.1, fun p ↦ if hp : p.1.val < T₁ then ω.2.1 p else 0,
                fun s ↦ if hs : s.val < T₁ then ω.2.2 s else 0) n (le_trans hn hT₁) := by
        intro n
        induction n with
        | zero => intro _; rfl
        | succ m ih =>
          intro hm
          ext i : 1
          rw [simulatePrefix_succ, simulatePrefix_succ]
          dsimp only
          rw [ih (Nat.le_of_succ_le hm)]
          by_cases hi : i.val < m
          · rw [dite_eq_left hi, dite_eq_left hi]
          · have hm_lt : m < T₁ := hm
            rw [dite_eq_right hi, dite_eq_right hi]
            rw [dite_eq_left hm_lt, dite_eq_left hm_lt]
      exact hsim_eq T₁ le_rfl
    have hest_meas_ω : ∀ k : Fin K,
        Measurable (fun ω : GameSampleSpace Unit K T ↦
          est (simulatePrefix sch.alg sch.enc ω T₁ hT₁) k) := fun k ↦
      (hest_meas k).comp (measurable_simulatePrefix sch T₁ hT₁)
    have hside_eq : ∀ ω, chosenSideInfo sch.alg sch.enc t ω =
        est (simulatePrefix sch.alg sch.enc ω T₁ hT₁) (chosenArm sch.alg sch.enc t ω) := by
      intro ω
      simp only [chosenSideInfo_def, chosenArm_def]
      rw [Subsingleton.elim ω.1 (), hside2 t ht, prefixHistory_simulatePrefix]
    have hind_arm_est : ∀ k : Fin K,
        IndepFun (fun ω : GameSampleSpace Unit K T ↦ chosenArm sch.alg sch.enc t ω)
          (fun ω ↦ est (simulatePrefix sch.alg sch.enc ω T₁ hT₁) k) μ := by
      intro k
      have hestPast_meas : Measurable (fun st : PastState Unit K T T₁ ↦ estPast st k) := by
        have hinj_meas : Measurable (fun st : PastState Unit K T T₁ ↦
            (st.1, fun p : Fin T × Fin K ↦ if hp : p.1.val < T₁ then st.2.1 ⟨p, hp⟩ else 0,
              fun s : Fin T ↦ if hs : s.val < T₁ then st.2.2 ⟨s, hs⟩ else 0)) := by
          refine measurable_fst.prodMk
            ((Measurable.of_eval fun p ↦ ?_).prodMk (Measurable.of_eval fun s ↦ ?_))
          · by_cases hp : p.1.val < T₁
            · simp only [hp, ↓reduceDIte]
              exact (measurable_pi_apply (⟨p, hp⟩ : {p : Fin T × Fin K // p.1.val < T₁})).comp
                (measurable_fst.comp measurable_snd)
            · simp [hp]
          · by_cases hs : s.val < T₁
            · simp only [hs, ↓reduceDIte]
              exact (measurable_pi_apply (⟨s, hs⟩ : {s : Fin T // s.val < T₁})).comp
                (measurable_snd.comp measurable_snd)
            · simp [hs]
        exact (hest_meas k).comp ((measurable_simulatePrefix sch T₁ hT₁).comp hinj_meas)
      have h1 : (fun ω : GameSampleSpace Unit K T ↦ chosenArm sch.alg sch.enc t ω) =
          (fun fut ↦ (Φ fut t ht (Nat.lt_succ_self t.val)).1) ∘ futureState T₁ :=
        funext harm_eq_fut
      have h2 : (fun ω : GameSampleSpace Unit K T ↦
          est (simulatePrefix sch.alg sch.enc ω T₁ hT₁) k) =
          (fun st ↦ estPast st k) ∘ pastState T₁ :=
        funext fun ω ↦ hest_past_eq ω k
      rw [h1, h2]
      exact ((indepFun_pastState_futureState ν vNoise T₁).symm).comp harm_fut hestPast_meas
    have hind_past_round : ∀ k : Fin K,
        IndepFun
          (fun ω : GameSampleSpace Unit K T ↦
            (chosenArm sch.alg sch.enc t ω, est (simulatePrefix sch.alg sch.enc ω T₁ hT₁) k))
          (fun ω : GameSampleSpace Unit K T ↦ ω.2.1 (t, k) - ν.mean k) μ := by
      intro k
      have hind := indepFun_simulatePrefix_round sch ν vNoise t
      have hμ_eq : @protocolMeasure Unit _ K T 1 B sch.μalg sch.isProb_alg ν vNoise = μ := by
        dsimp [μ]
        rw [protocolMeasure_def]
        congr 1
      rw [hμ_eq] at hind
      let φ : Unit × History K t.val → Fin K × ℝ := fun p ↦
        (sch.alg.arm t p.1 p.2, est (prefixHistory p.2 ht) k)
      have hφ : Measurable φ :=
        (sch.measurable_arm t).prodMk
          ((hest_meas k).comp ((measurable_prefixHistory ht).comp measurable_snd))
      have hcomp : φ ∘ (fun ω : GameSampleSpace Unit K T ↦
          (ω.1, simulatePrefix sch.alg sch.enc ω t.val t.isLt.le)) =
          fun ω ↦ (chosenArm sch.alg sch.enc t ω,
            est (simulatePrefix sch.alg sch.enc ω T₁ hT₁) k) := by
        funext ω
        dsimp [φ]
        rw [chosenArm_def, prefixHistory_simulatePrefix]
      rw [← hcomp]
      exact hind.comp hφ
        (((measurable_pi_apply k).comp measurable_fst).sub measurable_const)
    have hsplit : (fun ω : GameSampleSpace Unit K T ↦
        (ω.2.1 (t, chosenArm sch.alg sch.enc t ω) - chosenSideInfo sch.alg sch.enc t ω) ^ 2) =
        fun ω ↦ ∑ k : Fin K,
          ({ω' | chosenArm sch.alg sch.enc t ω' = k}).indicator (fun _ ↦ (1 : ℝ)) ω *
            (ω.2.1 (t, k) - est (simulatePrefix sch.alg sch.enc ω T₁ hT₁) k) ^ 2 := by
      ext ω
      rw [hside_eq]
      simp [Set.indicator, eq_comm]
    have hterm_bound : ∀ k : Fin K,
        Integrable (fun ω ↦
          ({ω' | chosenArm sch.alg sch.enc t ω' = k}).indicator (fun _ ↦ (1 : ℝ)) ω *
            (ω.2.1 (t, k) - est (simulatePrefix sch.alg sch.enc ω T₁ hT₁) k) ^ 2) μ ∧
        ∫ ω, ({ω' | chosenArm sch.alg sch.enc t ω' = k}).indicator (fun _ ↦ (1 : ℝ)) ω *
            (ω.2.1 (t, k) - est (simulatePrefix sch.alg sch.enc ω T₁ hT₁) k) ^ 2 ∂μ ≤
          μ.real {ω' | chosenArm sch.alg sch.enc t ω' = k} * (1 + mseBound) := by
      intro k
      have hset : MeasurableSet {ω' | chosenArm sch.alg sch.enc t ω' = k} :=
        measurableSet_eq_fun (measurable_chosenArm sch t) measurable_const
      let I_k : GameSampleSpace Unit K T → ℝ :=
        ({ω' | chosenArm sch.alg sch.enc t ω' = k}).indicator (fun _ ↦ (1 : ℝ))
      let D_k : GameSampleSpace Unit K T → ℝ := fun ω ↦ ω.2.1 (t, k) - ν.mean k
      let E_k : GameSampleSpace Unit K T → ℝ :=
        fun ω ↦ ν.mean k - est (simulatePrefix sch.alg sch.enc ω T₁ hT₁) k
      have hI_meas : Measurable I_k := measurable_const.indicator hset
      have hD_meas : Measurable D_k :=
        ((measurable_pi_apply (t, k)).comp (measurable_fst.comp measurable_snd)).sub
          measurable_const
      have hE_meas : Measurable E_k := measurable_const.sub (hest_meas_ω k)
      have hlawX := hasLaw_reward_protocolMeasure (Measure.dirac ()) ν vNoise t k
      have h1_subg : HasSubgaussianMGF (fun x : ℝ ↦ x - ν.mean k) 1 (ν.armDist k) :=
        (ν.arm_valid k).subgaussian_centered
      have hD_subg : HasSubgaussianMGF D_k (NNReal.mk 1 zero_le_one) μ := by
        refine ⟨fun lam ↦ ?_, fun lam ↦ ?_⟩
        · have hi := h1_subg.integrable_exp_mul lam
          rw [← hlawX.map_eq] at hi
          exact (integrable_map_measure hi.aestronglyMeasurable hlawX.aemeasurable).mp hi
        · have hmgf : mgf D_k μ lam = mgf (fun x : ℝ ↦ x - ν.mean k) (ν.armDist k) lam := by
            rw [mgf, mgf, ← hlawX.map_eq, integral_map hlawX.aemeasurable (by fun_prop)]
          rw [hmgf]
          exact h1_subg.mgf_le lam
      have hD_int : Integrable D_k μ := (hD_subg.memLp 2).integrable one_le_two
      have hD_sq_int : Integrable (fun ω ↦ D_k ω ^ 2) μ :=
        (hD_subg.memLp 2).integrable_sq
      have hD_mean : ∫ ω, D_k ω ∂μ = 0 := hD_subg.integral_eq_zero
      have hD_sq_le : ∫ ω, D_k ω ^ 2 ∂μ ≤ 1 := HasSubgaussianMGF.integral_sq_le hD_subg
      have hE_sq_int : Integrable (fun ω ↦ E_k ω ^ 2) μ := by
        refine (hest_int k).congr (Filter.Eventually.of_forall fun ω ↦ ?_)
        dsimp [E_k]; ring
      have hE_int : Integrable E_k μ :=
        ((memLp_two_iff_integrable_sq hE_meas.aestronglyMeasurable).mpr hE_sq_int).integrable
          one_le_two
      have hI_int : Integrable I_k μ := (integrable_const (1 : ℝ)).indicator hset
      have hIE_indep : IndepFun I_k E_k μ :=
        (hind_arm_est k).comp (measurable_const.indicator (measurableSet_singleton k))
          (measurable_const.sub measurable_id)
      have hIE_sq_indep : IndepFun I_k (fun ω ↦ E_k ω ^ 2) μ :=
        hIE_indep.comp measurable_id (measurable_id.pow_const 2)
      have hIE_int : Integrable (fun ω ↦ I_k ω * E_k ω) μ :=
        ProbabilityTheory.IndepFun.integrable_mul hIE_indep hI_int hE_int
      have hID_indep : IndepFun I_k D_k μ :=
        (hind_past_round k).comp
          ((measurable_const.indicator (measurableSet_singleton k)).comp measurable_fst)
          measurable_id
      have hID_sq_indep : IndepFun I_k (fun ω ↦ D_k ω ^ 2) μ :=
        hID_indep.comp measurable_id (measurable_id.pow_const 2)
      have hIED_indep : IndepFun (fun ω ↦ 2 * (I_k ω * E_k ω)) D_k μ :=
        ((hind_past_round k).comp
          (measurable_const.mul
            (((measurable_const.indicator (measurableSet_singleton k)).comp measurable_fst).mul
              (measurable_const.sub measurable_snd)))
          measurable_id)
      have ht1_int : Integrable (fun ω ↦ I_k ω * D_k ω ^ 2) μ :=
        ProbabilityTheory.IndepFun.integrable_mul hID_sq_indep hI_int hD_sq_int
      have ht2_int : Integrable (fun ω ↦ (2 * (I_k ω * E_k ω)) * D_k ω) μ :=
        ProbabilityTheory.IndepFun.integrable_mul hIED_indep (hIE_int.const_mul 2) hD_int
      have ht3_int : Integrable (fun ω ↦ I_k ω * E_k ω ^ 2) μ :=
        ProbabilityTheory.IndepFun.integrable_mul hIE_sq_indep hI_int hE_sq_int
      have hexp : (fun ω ↦ I_k ω *
          (ω.2.1 (t, k) - est (simulatePrefix sch.alg sch.enc ω T₁ hT₁) k) ^ 2) =
          fun ω ↦ (I_k ω * D_k ω ^ 2 + (2 * (I_k ω * E_k ω)) * D_k ω) + I_k ω * E_k ω ^ 2 := by
        ext ω
        dsimp [D_k, E_k]
        ring
      refine ⟨?_, ?_⟩
      · rw [hexp]
        exact (ht1_int.add ht2_int).add ht3_int
      · have hint12 : Integrable (fun ω ↦ I_k ω * D_k ω ^ 2 + (2 * (I_k ω * E_k ω)) * D_k ω) μ :=
          ht1_int.add ht2_int
        rw [hexp, integral_add hint12 ht3_int, integral_add ht1_int ht2_int]
        change (∫ a, (I_k * fun ω ↦ D_k ω ^ 2) a ∂μ) +
              (∫ a, ((fun ω ↦ 2 * (I_k ω * E_k ω)) * D_k) a ∂μ) +
            (∫ a, (I_k * fun ω ↦ E_k ω ^ 2) a ∂μ) ≤
          μ.real {ω' | chosenArm sch.alg sch.enc t ω' = k} * (1 + mseBound)
        rw [ProbabilityTheory.IndepFun.integral_mul_eq_mul_integral hID_sq_indep
            hI_meas.aestronglyMeasurable (hD_meas.pow_const 2).aestronglyMeasurable,
          ProbabilityTheory.IndepFun.integral_mul_eq_mul_integral hIED_indep
            (measurable_const.mul (hI_meas.mul hE_meas)).aestronglyMeasurable
            hD_meas.aestronglyMeasurable,
          ProbabilityTheory.IndepFun.integral_mul_eq_mul_integral hIE_sq_indep
            hI_meas.aestronglyMeasurable (hE_meas.pow_const 2).aestronglyMeasurable,
          hD_mean, mul_zero, add_zero]
        have hI_val : ∫ ω, I_k ω ∂μ = μ.real {ω' | chosenArm sch.alg sch.enc t ω' = k} := by
          dsimp [I_k]
          rw [integral_indicator_const 1 hset, smul_eq_mul, mul_one]
        have hE_val : ∫ ω, E_k ω ^ 2 ∂μ ≤ mseBound := by
          have heqE : (fun ω ↦ E_k ω ^ 2) =
              fun ω ↦ (est (simulatePrefix sch.alg sch.enc ω T₁ hT₁) k - ν.mean k) ^ 2 := by
            ext ω; dsimp [E_k]; ring
          rw [heqE]
          exact hest_mse k
        rw [hI_val]
        have hprob_nn : 0 ≤ μ.real {ω' | chosenArm sch.alg sch.enc t ω' = k} := measureReal_nonneg
        calc μ.real {ω' | chosenArm sch.alg sch.enc t ω' = k} * (∫ ω, D_k ω ^ 2 ∂μ) +
              μ.real {ω' | chosenArm sch.alg sch.enc t ω' = k} * (∫ ω, E_k ω ^ 2 ∂μ)
            ≤ μ.real {ω' | chosenArm sch.alg sch.enc t ω' = k} * 1 +
              μ.real {ω' | chosenArm sch.alg sch.enc t ω' = k} * mseBound :=
              add_le_add (mul_le_mul_of_nonneg_left hD_sq_le hprob_nn)
                (mul_le_mul_of_nonneg_left hE_val hprob_nn)
          _ = μ.real {ω' | chosenArm sch.alg sch.enc t ω' = k} * (1 + mseBound) := by ring
    refine ⟨?_, ?_⟩
    · rw [hsplit]
      exact integrable_finset_sum_ue μ Finset.univ _ fun k _ ↦ (hterm_bound k).1
    · rw [hsplit, integral_finset_sum_ue μ Finset.univ _ fun k _ ↦ (hterm_bound k).1]
      have hpart : ∑ k : Fin K, μ.real {ω' | chosenArm sch.alg sch.enc t ω' = k} = 1 := by
        have hdisj : Pairwise fun i j : Fin K ↦
            Disjoint {ω' | chosenArm sch.alg sch.enc t ω' = i}
              {ω' | chosenArm sch.alg sch.enc t ω' = j} := by
          intro i j hij
          rw [Set.disjoint_left]
          intro ω hi hj
          exact hij (hi.symm.trans hj)
        have hunion : (⋃ k : Fin K, {ω' | chosenArm sch.alg sch.enc t ω' = k}) = Set.univ := by
          ext ω; simp
        rw [← measureReal_iUnion_fintype hdisj (fun k ↦
          measurableSet_eq_fun (measurable_chosenArm sch t) measurable_const), hunion,
          Measure.real_def, measure_univ]
        simp
      calc ∑ k : Fin K, ∫ ω, ({ω' | chosenArm sch.alg sch.enc t ω' = k}).indicator
            (fun _ ↦ (1 : ℝ)) ω *
            (ω.2.1 (t, k) - est (simulatePrefix sch.alg sch.enc ω T₁ hT₁) k) ^ 2 ∂μ
          ≤ ∑ k : Fin K, μ.real {ω' | chosenArm sch.alg sch.enc t ω' = k} * (1 + mseBound) :=
            Finset.sum_le_sum fun k _ ↦ (hterm_bound k).2
        _ = (∑ k : Fin K, μ.real {ω' | chosenArm sch.alg sch.enc t ω' = k}) * (1 + mseBound) := by
            rw [Finset.sum_mul]
        _ = 1 + mseBound := by rw [hpart, one_mul]
  -- Part 2: Two-phase regret decomposition (`< T₁` linear regret + `≥ T₁` UCB regret)
  refine ⟨hpart1, fun hvar_le ↦ ?_⟩
  have hucb : IsUCBFrom sch T₁ η₂ := by
    intro t ht ω k
    let h := simulatePrefix sch.alg sch.enc ω t.val t.isLt.le
    let dec : Fin t.val → ℝ → ℝ := fun s y ↦
      if hs : T₁ ≤ s.val then casDecode θ₂ y (est (prefixHistory h ht) (h s).1) else 0
    have harm_eq : chosenArm sch.alg sch.enc t ω = ucbSelectArmDecoded T₁ η₂ t dec h :=
      harm2 t ht h
    have hidx_eq : ∀ j : Fin K,
        ucbIndexFrom T₁ (extendHistory t h) (decodedHistoryRewards t dec h) η₂ t j =
          ucbIndexFrom T₁ (runTranscript sch.alg sch.enc ω)
            (fun s ↦ decodedReward sch.alg sch.enc s ω) η₂ t j := by
      intro j
      have htr : ∀ (s : Fin T) (hs : s.val < t.val),
          runTranscript sch.alg sch.enc ω s = h ⟨s.val, hs⟩ := fun s hs ↦
        simulatePrefix_eq_of_le sch.alg sch.enc ω t.isLt.le le_rfl ⟨s.val, hs⟩
      have hfilt : (Finset.univ.filter fun s : Fin T ↦
          T₁ ≤ s.val ∧ s < t ∧ (extendHistory t h s).1 = j) =
          (Finset.univ.filter fun s : Fin T ↦
            T₁ ≤ s.val ∧ s < t ∧ (runTranscript sch.alg sch.enc ω s).1 = j) := by
        ext s
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨h1, h2, h3⟩
          rw [extendHistory_of_lt t h h2, ← htr s h2] at h3
          exact ⟨h1, h2, h3⟩
        · rintro ⟨h1, h2, h3⟩
          refine ⟨h1, h2, ?_⟩
          rw [extendHistory_of_lt t h h2, ← htr s h2]
          exact h3
      have hcnt : pullCountFrom T₁ (extendHistory t h) t j =
          pullCountFrom T₁ (runTranscript sch.alg sch.enc ω) t j := by
        simp [pullCountFrom_def, hfilt]
      have hmean : empMeanFrom T₁ (extendHistory t h) (decodedHistoryRewards t dec h) t j =
          empMeanFrom T₁ (runTranscript sch.alg sch.enc ω)
            (fun s ↦ decodedReward sch.alg sch.enc s ω) t j := by
        simp only [empMeanFrom_def, hcnt]
        congr 1
        rw [hfilt]
        refine Finset.sum_congr rfl fun s hs ↦ ?_
        obtain ⟨_, hs1, hs2, _⟩ := Finset.mem_filter.mp hs
        have hlt : s.val < t.val := hs2
        simp only [decodedHistoryRewards_def, dec, decodedReward_def,
          dite_eq_left hlt, dite_eq_left hs1]
        rw [hdec2 s hs1, ← htr s hlt, runTranscript_eq_channelOutput]
        have hside_s : chosenSideInfo sch.alg sch.enc s ω =
            est (prefixHistory h ht) (chosenArm sch.alg sch.enc s ω) := by
          simp only [chosenSideInfo_def, chosenArm_def]
          rw [Subsingleton.elim ω.1 (), hside2 s hs1,
            prefixHistory_simulatePrefix, prefixHistory_simulatePrefix]
        rw [← hside_s]
      simp [ucbIndexFrom_def, hcnt, hmean]
    rw [harm_eq, ← hidx_eq k, ← hidx_eq (ucbSelectArmDecoded T₁ η₂ t dec h)]
    exact ucbSelectArmDecoded_spec T₁ η₂ t dec h k
  have : IsProbabilityMeasure sch.μalg := sch.isProb_alg
  let W2 : Fin T → Fin K → GameSampleSpace Unit K T → ℝ :=
    fun t k ω ↦ ω.2.1 (t, k) + ω.2.2 t / θ₂
  have hW2_indep : ∀ t : Fin T, T₁ ≤ t.val → ∀ k : Fin K,
      IndepFun (fun ω ↦ (ω.1, simulatePrefix sch.alg sch.enc ω t.val t.isLt.le)) (W2 t k)
        (@protocolMeasure Unit _ K T 1 B sch.μalg sch.isProb_alg ν vNoise) := by
    intro t _ k
    let φ : (Fin K → ℝ) × ℝ → ℝ := fun q ↦ q.1 k + q.2 / θ₂
    have hφ : Measurable φ :=
      ((measurable_pi_apply k).comp measurable_fst).add (measurable_snd.div_const _)
    exact (indepFun_simulatePrefix_round sch ν vNoise t).comp measurable_id hφ
  have hW2_subg : ∀ t : Fin T, T₁ ≤ t.val → ∀ k : Fin K,
      HasSubgaussianMGF (fun ω ↦ W2 t k ω - ν.mean k) (NNReal.mk η₂ hη₂.le)
        (@protocolMeasure Unit _ K T 1 B sch.μalg sch.isProb_alg ν vNoise) := by
    intro t _ k
    have hlawX := hasLaw_reward_protocolMeasure sch.μalg ν vNoise t k
    have hlawZ := hasLaw_noise_protocolMeasure sch.μalg ν vNoise t
    have h1 : HasSubgaussianMGF (fun x : ℝ ↦ x - ν.mean k) 1 (ν.armDist k) :=
      (ν.arm_valid k).subgaussian_centered
    have hX : HasSubgaussianMGF (fun ω : GameSampleSpace Unit K T ↦ ω.2.1 (t, k) - ν.mean k)
        (NNReal.mk 1 zero_le_one)
        (@protocolMeasure Unit _ K T 1 B sch.μalg sch.isProb_alg ν vNoise) := by
      refine ⟨fun lam ↦ ?_, fun lam ↦ ?_⟩
      · have hi := h1.integrable_exp_mul lam
        rw [← hlawX.map_eq] at hi
        exact (integrable_map_measure hi.aestronglyMeasurable hlawX.aemeasurable).mp hi
      · have hmgf : mgf (fun ω : GameSampleSpace Unit K T ↦ ω.2.1 (t, k) - ν.mean k)
            (@protocolMeasure Unit _ K T 1 B sch.μalg sch.isProb_alg ν vNoise) lam =
            mgf (fun x : ℝ ↦ x - ν.mean k) (ν.armDist k) lam := by
          rw [mgf, mgf, ← hlawX.map_eq, integral_map hlawX.aemeasurable (by fun_prop)]
        rw [hmgf]
        exact h1.mgf_le lam
    have hindXZ : IndepFun
        (fun ω : GameSampleSpace Unit K T ↦ ω.2.1 (t, k))
        (fun ω : GameSampleSpace Unit K T ↦ ω.2.2 t)
        (@protocolMeasure Unit _ K T 1 B sch.μalg sch.isProb_alg ν vNoise) :=
      indepFun_reward_noise_protocolMeasure sch.μalg ν vNoise t k
    have hadd := HasSubgaussianMGF.add_const_mul_gaussian (a := θ₂⁻¹) hX hlawZ
      (hindXZ.comp (measurable_id.sub measurable_const) measurable_id)
    have hfun : (fun ω : GameSampleSpace Unit K T ↦
        (ω.2.1 (t, k) - ν.mean k) + θ₂⁻¹ * ω.2.2 t) =
        fun ω ↦ W2 t k ω - ν.mean k := by
      ext ω; dsimp [W2, div_eq_mul_inv]; ring
    rw [hfun] at hadd
    refine ⟨hadd.integrable_exp_mul, fun lam ↦ ?_⟩
    refine (hadd.mgf_le lam).trans (Real.exp_le_exp.mpr ?_)
    simp only [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_mk]
    have hsq : θ₂⁻¹ ^ 2 * (vNoise : ℝ) = (vNoise : ℝ) / θ₂ ^ 2 := by
      field_simp [hθ₂]
    nlinarith [sq_nonneg lam]
  have hW2_eq : ∀ t : Fin T, ∀ ht : T₁ ≤ t.val, ∀ k : Fin K, ∀ ω,
      chosenArm sch.alg sch.enc t ω = k → decodedReward sch.alg sch.enc t ω = W2 t k ω := by
    intro t ht k ω harm
    rw [hdec2_val t ht ω, harm]
  have hreg2 := ucb_phase_regret_bound_from hB hη₂ sch hucb ν vNoise W2
    hW2_indep hW2_subg hW2_eq
  rw [expectedRegret_eq_sum_gap]
  let μs := @protocolMeasure Unit _ K T 1 B sch.μalg sch.isProb_alg ν vNoise
  have hsplit_sum : (∑ t : Fin T, ∑ k : Fin K,
      μs.real {ω | chosenArm sch.alg sch.enc t ω = k} * ν.gap k) =
      (∑ t ∈ Finset.univ.filter (fun t : Fin T ↦ t.val < T₁), ∑ k : Fin K,
        μs.real {ω | chosenArm sch.alg sch.enc t ω = k} * ν.gap k) +
      (∑ t ∈ Finset.univ.filter (fun t : Fin T ↦ T₁ ≤ t.val), ∑ k : Fin K,
        μs.real {ω | chosenArm sch.alg sch.enc t ω = k} * ν.gap k) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun t : Fin T ↦ t.val < T₁)]
    congr 2
    ext t
    simp
  have hphase1_le : (∑ t ∈ Finset.univ.filter (fun t : Fin T ↦ t.val < T₁), ∑ k : Fin K,
      μs.real {ω | chosenArm sch.alg sch.enc t ω = k} * ν.gap k) ≤ 2 * B * (T₁ : ℝ) := by
    have hround_le : ∀ t : Fin T,
        (∑ k : Fin K, μs.real {ω | chosenArm sch.alg sch.enc t ω = k} * ν.gap k) ≤ 2 * B := by
      intro t
      have hpart : ∑ k : Fin K, μs.real {ω | chosenArm sch.alg sch.enc t ω = k} = 1 := by
        have hdisj : Pairwise fun i j : Fin K ↦
            Disjoint {ω | chosenArm sch.alg sch.enc t ω = i}
              {ω | chosenArm sch.alg sch.enc t ω = j} := by
          intro i j hij
          rw [Set.disjoint_left]
          intro ω hi hj
          exact hij (hi.symm.trans hj)
        have hunion : (⋃ k : Fin K, {ω | chosenArm sch.alg sch.enc t ω = k}) = Set.univ := by
          ext ω; simp
        rw [← measureReal_iUnion_fintype hdisj (fun k ↦
          measurableSet_eq_fun (measurable_chosenArm sch t) measurable_const), hunion,
          Measure.real_def, measure_univ]
        simp
      calc ∑ k : Fin K, μs.real {ω | chosenArm sch.alg sch.enc t ω = k} * ν.gap k
          ≤ ∑ k : Fin K, μs.real {ω | chosenArm sch.alg sch.enc t ω = k} * (2 * B) :=
            Finset.sum_le_sum fun k _ ↦
              mul_le_mul_of_nonneg_left (ν.gap_le_two_mul hB k) measureReal_nonneg
        _ = (∑ k : Fin K, μs.real {ω | chosenArm sch.alg sch.enc t ω = k}) * (2 * B) := by
            rw [Finset.sum_mul]
        _ = 2 * B := by rw [hpart, one_mul]
    have hcard_le : ((Finset.univ.filter (fun t : Fin T ↦ t.val < T₁)).card : ℝ) ≤ (T₁ : ℝ) := by
      have hc : (Finset.univ.filter (fun t : Fin T ↦ t.val < T₁)).card = T₁ := by
        suffices h : (Finset.univ.filter (fun t : Fin T ↦ t.val < T₁)).card =
            (Finset.univ : Finset (Fin T₁)).card by simpa using h
        refine Finset.card_bij (fun (t : Fin T) (ht : t ∈ Finset.univ.filter _) ↦
          (⟨t.val, (Finset.mem_filter.mp ht).2⟩ : Fin T₁))
          (fun _ _ ↦ Finset.mem_univ _)
          (fun a _ b _ h ↦ Fin.ext (Fin.mk.inj h))
          (fun i _ ↦ ⟨⟨i.val, Nat.lt_of_lt_of_le i.isLt hT₁⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩, rfl⟩)
      exact_mod_cast hc.le
    calc (∑ t ∈ Finset.univ.filter (fun t : Fin T ↦ t.val < T₁), ∑ k : Fin K,
          μs.real {ω | chosenArm sch.alg sch.enc t ω = k} * ν.gap k)
        ≤ ∑ _t ∈ Finset.univ.filter (fun t : Fin T ↦ t.val < T₁), 2 * B :=
          Finset.sum_le_sum fun t _ ↦ hround_le t
      _ = ((Finset.univ.filter (fun t : Fin T ↦ t.val < T₁)).card : ℝ) * (2 * B) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (T₁ : ℝ) * (2 * B) := mul_le_mul_of_nonneg_right hcard_le (by positivity)
      _ = 2 * B * (T₁ : ℝ) := by ring
  rw [hsplit_sum]
  dsimp only [μs] at hphase1_le
  linarith [hphase1_le, hreg2]

/-- Parametric measurability of `ucbSelectArmDecoded T₀ η t (dec h) h` when `dec` is jointly
measurable in `(h, y)`. -/
theorem measurable_ucbSelectArmDecoded_param {K T : ℕ} [NeZero K] (T₀ : ℕ) (η : ℝ) (t : Fin T)
    (dec : History K t.val → Fin t.val → ℝ → ℝ)
    (hdec : ∀ i : Fin t.val, Measurable (fun p : History K t.val × ℝ ↦ dec p.1 i p.2)) :
    Measurable (fun h : History K t.val ↦
      ucbSelectArmDecoded (K := K) (T := T) T₀ η t (dec h) h) := by
  classical
  let S : Finset (Fin T) := Finset.univ.filter fun s : Fin T ↦ T₀ ≤ s.val ∧ s < t
  have hmeas_ext : ∀ s : Fin T, Measurable (fun h : History K t.val ↦ extendHistory t h s) := by
    intro s
    simp_rw [extendHistory_def]
    split_ifs with hs
    · exact measurable_pi_apply (⟨s.val, hs⟩ : Fin t.val)
    · exact measurable_const
  have hmeas_rew : ∀ s : Fin T,
      Measurable (fun h : History K t.val ↦ decodedHistoryRewards t (dec h) h s) := by
    intro s
    simp_rw [decodedHistoryRewards_def]
    split_ifs with hs
    · exact (hdec ⟨s.val, hs⟩).comp
        (measurable_id.prodMk (measurable_snd.comp (measurable_pi_apply (⟨s.val, hs⟩ : Fin t.val))))
    · exact measurable_const
  have hidx : ∀ j : Fin K, Measurable (fun h : History K t.val ↦
      ucbIndexFrom T₀ (extendHistory t h) (decodedHistoryRewards t (dec h) h) η t j) := by
    intro j
    have hcnt_eq : ∀ h : History K t.val,
        pullCountFrom T₀ (extendHistory t h) t j =
          ∑ s ∈ S, if (extendHistory t h s).1 = j then 1 else 0 := by
      intro h
      have hfilt : (Finset.univ.filter fun s : Fin T ↦
          T₀ ≤ s.val ∧ s < t ∧ (extendHistory t h s).1 = j) =
          S.filter (fun s ↦ (extendHistory t h s).1 = j) := by
        ext s; simp [S, and_assoc]
      rw [pullCountFrom_def, hfilt, Finset.card_filter]
    have hsum_eq : ∀ h : History K t.val,
        (∑ s ∈ Finset.univ.filter (fun s : Fin T ↦
            T₀ ≤ s.val ∧ s < t ∧ (extendHistory t h s).1 = j),
          decodedHistoryRewards t (dec h) h s) =
          ∑ s ∈ S,
            if (extendHistory t h s).1 = j then decodedHistoryRewards t (dec h) h s else 0 := by
      intro h
      rw [← Finset.sum_filter]
      congr 1
      ext s
      simp [S, and_assoc]
    have hmeas_cnt : Measurable (fun h : History K t.val ↦
        pullCountFrom T₀ (extendHistory t h) t j) := by
      simp_rw [hcnt_eq]
      refine Finset.measurable_sum S fun s _ ↦ ?_
      exact Measurable.ite
        (measurableSet_eq_fun (measurable_fst.comp (hmeas_ext s)) measurable_const)
        measurable_const measurable_const
    have hmeas_sum : Measurable (fun h : History K t.val ↦
        ∑ s ∈ Finset.univ.filter (fun s : Fin T ↦
          T₀ ≤ s.val ∧ s < t ∧ (extendHistory t h s).1 = j),
          decodedHistoryRewards t (dec h) h s) := by
      simp_rw [hsum_eq]
      refine Finset.measurable_sum S fun s _ ↦ ?_
      exact Measurable.ite
        (measurableSet_eq_fun (measurable_fst.comp (hmeas_ext s)) measurable_const)
        (hmeas_rew s) measurable_const
    have hmeas_mean : Measurable (fun h : History K t.val ↦
        empMeanFrom T₀ (extendHistory t h) (decodedHistoryRewards t (dec h) h) t j) :=
      hmeas_sum.div (measurable_from_top.comp hmeas_cnt)
    have hmeas_bonus : Measurable (fun h : History K t.val ↦
        Real.sqrt (4 * η * Real.log T / (pullCountFrom T₀ (extendHistory t h) t j : ℝ))) :=
      (measurable_const.div (measurable_from_top.comp hmeas_cnt)).sqrt
    simp_rw [ucbIndexFrom_def]
    exact Measurable.ite
      (measurableSet_eq_fun hmeas_cnt measurable_const)
      measurable_const
      (measurable_coe_real_ereal.comp (hmeas_mean.add hmeas_bonus))
  let idx : Fin K → History K t.val → EReal := fun j h ↦
    ucbIndexFrom T₀ (extendHistory t h) (decodedHistoryRewards t (dec h) h) η t j
  refine measurable_to_countable' fun k ↦ ?_
  have hset : (fun h : History K t.val ↦ ucbSelectArmDecoded T₀ η t (dec h) h) ⁻¹' {k} =
      (⋂ j : Fin K, {h | idx j h ≤ idx k h}) ∩
        (⋂ k' ∈ Finset.univ.filter (fun k' : Fin K ↦ k' < k),
          (⋂ j : Fin K, {h | idx j h ≤ idx k' h})ᶜ) := by
    ext h
    let M : Finset (Fin K) := Finset.univ.filter fun a : Fin K ↦ ∀ j : Fin K, idx j h ≤ idx a h
    have hM_ne : M.Nonempty := ucb_decoded_maximizer_nonempty T₀ η t (dec h) h
    have hsel : ucbSelectArmDecoded T₀ η t (dec h) h = M.min' hM_ne := rfl
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_inter_iff, Set.mem_iInter,
      Set.mem_ofPred_eq, Set.mem_compl_iff, Finset.mem_filter, Finset.mem_univ, true_and,
      not_forall]
    constructor
    · intro heq
      have hmem : M.min' hM_ne ∈ M := Finset.min'_mem M hM_ne
      rw [← hsel, heq] at hmem
      refine ⟨(Finset.mem_filter.mp hmem).2, fun k' hk' ↦ ?_⟩
      by_contra hall
      push Not at hall
      have hmem' : k' ∈ M := Finset.mem_filter.mpr ⟨Finset.mem_univ k', hall⟩
      have hle : M.min' hM_ne ≤ k' := Finset.min'_le M k' hmem'
      rw [← hsel, heq] at hle
      exact not_lt_of_ge hle hk'
    · rintro ⟨hmax, hmin⟩
      have hmem : k ∈ M := Finset.mem_filter.mpr ⟨Finset.mem_univ k, hmax⟩
      rw [hsel]
      refine le_antisymm (Finset.min'_le M k hmem) ?_
      by_contra hlt
      push Not at hlt
      obtain ⟨j, hj⟩ := hmin (M.min' hM_ne) hlt
      exact hj ((Finset.mem_filter.mp (Finset.min'_mem M hM_ne)).2 j)
  rw [hset]
  refine MeasurableSet.inter
    (MeasurableSet.iInter fun j ↦ measurableSet_le (hidx j) (hidx k))
    (Finset.measurableSet_biInter _ fun k' _ ↦ MeasurableSet.compl ?_)
  exact MeasurableSet.iInter fun j ↦ measurableSet_le (hidx j) (hidx k')

end TwoPhaseHelpers

end Papers.arxiv_2304_12680
