module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ragesh Jaiswal, Amit Kumar, "Universal Weak
   Coreset", arXiv:2305.16890, https://arxiv.org/abs/2305.16890. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_16890.Defs
public import Papers.arxiv_2305_16890.Duality
public import Papers.arxiv_2305_16890.WeightedPMF
public import Papers.arxiv_2305_16890.KMeansPP
public import Papers.arxiv_2305_16890.CenterList
public import Papers.arxiv_2305_16890.UniformConv
public import Papers.arxiv_2305_16890.ClusterSample

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.EventBind

/-!
# Assignment-Preserving Coreset Sampling (Theorems 3 and 4)

This module proves **Theorem 3** (`focs22_assignment_coreset`, `main.tex:414-424`, citing
`[focs22]`) and **Theorem 4** (`consS_theorem`, `main.tex:428-439`)
unconditionally under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2305_16890

open scoped BigOperators NNReal ENNReal

universe u

/-- Target uniform-convergence accuracy `η` per Voronoi cluster. -/
noncomputable def coresetEta (z k : ℕ) (ε : ℝ) : ℝ :=
  ε / (2304 * truncBoundConst z (ε / 4) * ((k : ℝ) + 1))

/-- Number of IID importance samples per Voronoi cluster for failure probability `δ`. -/
noncomputable def coresetSamplesPerCluster (z k : ℕ) (ε δ : ℝ) : ℕ :=
  let η := coresetEta z k ε
  let M := Nat.ceil (8 / η) + 1
  let δ_cl := δ / (2 * (k : ℝ))
  max (Nat.ceil ((256 * (k : ℝ) / η ^ 2) ^ 2) + 1)
      (Nat.ceil ((32 / η ^ 2) * Real.log (4 * (M : ℝ) / δ_cl)) + 1)

/-- Explicit coreset size bound `k · m = O(poly(k / ε) · (1 + log(1 / δ)))`. -/
noncomputable def coresetSizeBound (z k : ℕ) (ε δ : ℝ) : ℕ :=
  k * coresetSamplesPerCluster z k ε δ

/-- Generic parameterized coreset sampling `MetricProg` with `r + 1` `k`-means++ trials and `m`
importance samples per Voronoi cluster. -/
noncomputable def coresetSampleProgWith {𝒳 : Type u} [DecidableEq 𝒳]
    (X : Finset 𝒳) (w : 𝒳 → ℝ≥0) (z k r m : ℕ) : MetricProg 𝒳 (WeightedSubset 𝒳) :=
  if hw : 0 < ∑ x ∈ X, w x then
    (boostedKMeansPPProg X w hw z k r).bind fun p ↦
      if hB : p.1.Nonempty ∧ p.1.card ≤ k then
        (assignVoronoiListProg p.1 hB.1 X.toList).bind fun owner ↦
          sampleClustersListProg X w z owner m p.1.toList
      else
        .ret ⟨∅, fun _ ↦ 0⟩
  else
    .ret ⟨∅, fun _ ↦ 0⟩

/-- **Theorem 3 (`[focs22]`, `main.tex:414-424`) sampling `MetricProg`**. -/
noncomputable def coresetSampleProg {𝒳 : Type u} [DecidableEq 𝒳]
    (X : Finset 𝒳) (w : 𝒳 → ℝ≥0) (z k : ℕ) (ε δ : ℝ) : MetricProg 𝒳 (WeightedSubset 𝒳) :=
  coresetSampleProgWith X w z k (gjkKMeansReps δ) (coresetSamplesPerCluster z k ε δ)

/-- **Theorem 4 (`thm:consS`, `main.tex:428-439`) sampling `MetricProg`** given center list `J`. -/
noncomputable def consSProg {𝒳 : Type u} [DecidableEq 𝒳]
    (X : Finset 𝒳) (w : 𝒳 → ℝ≥0) (z k : ℕ) (ε δ : ℝ) (J : Finset 𝒳) :
    MetricProg 𝒳 (WeightedSubset 𝒳) :=
  coresetSampleProgWith X w z k (gjkKMeansReps δ)
    (coresetSamplesPerCluster z k ε (δ / ((J.card : ℝ) ^ k + 1)))

/-- Explicit size bound for Theorem 4 (`thm:consS`): `poly(k / ε) · (log |J| + log(1/δ) + 1)`. -/
noncomputable def consSSizeBound (z k : ℕ) (ε δ : ℝ) (jCard : ℕ) : ℕ :=
  coresetSizeBound z k ε (δ / ((jCard : ℝ) ^ k + 1))

theorem coresetSamplesPerCluster_pos (z k : ℕ) (ε δ : ℝ) :
    0 < coresetSamplesPerCluster z k ε δ := by
  unfold coresetSamplesPerCluster
  dsimp only
  exact lt_of_lt_of_le (Nat.succ_pos _) (le_max_left _ _)

theorem coresetSamplesPerCluster_anti_delta {z k : ℕ} (hk : 0 < k) {ε δ₁ δ₂ : ℝ}
    (hε0 : 0 < ε) (hδ₁ : 0 < δ₁) (hle : δ₁ ≤ δ₂) :
    coresetSamplesPerCluster z k ε δ₂ ≤ coresetSamplesPerCluster z k ε δ₁ := by
  unfold coresetSamplesPerCluster
  dsimp only
  refine max_le_max_left _ (Nat.succ_le_succ (Nat.ceil_mono ?_))
  set η := coresetEta z k ε
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hKpos : 0 < truncBoundConst z (ε / 4) := truncBoundConst_pos (by positivity)
  have hηpos : 0 < η := by dsimp only [η, coresetEta]; positivity
  refine mul_le_mul_of_nonneg_left (Real.log_le_log ?_ ?_) (by positivity)
  · have hMpos : (0 : ℝ) < ((Nat.ceil (8 / η) + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos _)
    have hδ₂ : 0 < δ₂ := lt_of_lt_of_le hδ₁ hle
    positivity
  · have hMpos : (0 : ℝ) < ((Nat.ceil (8 / η) + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos _)
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (div_le_div_of_nonneg_right hle (by positivity))

theorem consSSizeBound_mono_card {z k : ℕ} (hk : 0 < k) {ε δ : ℝ} (hε0 : 0 < ε) (hδ0 : 0 < δ)
    {j₁ j₂ : ℕ} (hj : j₁ ≤ j₂) :
    consSSizeBound z k ε δ j₁ ≤ consSSizeBound z k ε δ j₂ := by
  unfold consSSizeBound coresetSizeBound
  refine Nat.mul_le_mul_left k (coresetSamplesPerCluster_anti_delta hk hε0 (by positivity) ?_)
  have hpow : ((j₁ : ℝ) ^ k) ≤ ((j₂ : ℝ) ^ k) :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr hj) k
  exact div_le_div_of_nonneg_left hδ0.le (by positivity) (by linarith)

theorem coresetSampleProgWith_cost_le {𝒳 : Type u} [MetricSpace 𝒳] [DecidableEq 𝒳]
    (X : Finset 𝒳) (w : 𝒳 → ℝ≥0) {z k r m : ℕ} (hk : 0 < k) (hm : 0 < m) :
    (coresetSampleProgWith X w z k r m).cost ≤ (2 * (r + 1) + 2) * X.card * (k * m) := by
  unfold coresetSampleProgWith
  by_cases hw : 0 < ∑ x ∈ X, w x
  · simp only [hw, ↓reduceDIte]
    have hcont : ∀ p : Finset 𝒳 × (𝒳 → ℝ),
        (if hB : p.1.Nonempty ∧ p.1.card ≤ k then
          (assignVoronoiListProg p.1 hB.1 X.toList).bind fun owner ↦
            sampleClustersListProg X w z owner m p.1.toList
        else MetricProg.ret ⟨∅, fun _ ↦ 0⟩).cost ≤ k * X.card + k * m * X.card := by
      intro p
      by_cases hB : p.1.Nonempty ∧ p.1.card ≤ k
      · simp only [hB, and_self, ↓reduceDIte]
        have hbind := MetricProg.cost_bind_le (B := p.1.card * m * X.card)
          (assignVoronoiListProg p.1 hB.1 X.toList)
          (fun owner ↦ sampleClustersListProg X w z owner m p.1.toList)
          (fun owner ↦ by
            simpa [Finset.length_toList] using
              sampleClustersListProg_cost_le X w z owner m p.1.toList)
        have hassign := assignVoronoiListProg_cost p.1 hB.1 X.toList
        rw [Finset.length_toList] at hassign
        have h1 : X.card * p.1.card ≤ k * X.card := by
          rw [mul_comm]; exact Nat.mul_le_mul_right X.card hB.2
        have h2 : p.1.card * m * X.card ≤ k * m * X.card :=
          Nat.mul_le_mul_right X.card (Nat.mul_le_mul_right m hB.2)
        exact hbind.trans (Nat.add_le_add (hassign.trans h1) h2)
      · simp only [hB, ↓reduceDIte, MetricProg.cost_ret]
        exact Nat.zero_le _
    have hbind := MetricProg.cost_bind_le (B := k * X.card + k * m * X.card)
      (boostedKMeansPPProg X w hw z k r) _ hcont
    have hkm := boostedKMeansPPProg_cost_le X w hw z k hk r
    have hle1 : k ≤ k * m := Nat.le_mul_of_pos_right k hm
    have h1 : 2 * (r + 1) * k * X.card ≤ 2 * (r + 1) * X.card * (k * m) := by
      calc
        2 * (r + 1) * k * X.card = 2 * (r + 1) * X.card * k := by ring
        _ ≤ 2 * (r + 1) * X.card * (k * m) := Nat.mul_le_mul_left _ hle1
    have h2 : k * X.card ≤ X.card * (k * m) := by
      calc
        k * X.card = X.card * k := by ring
        _ ≤ X.card * (k * m) := Nat.mul_le_mul_left _ hle1
    have h3 : k * m * X.card = X.card * (k * m) := by ring
    calc
      _ ≤ 2 * (r + 1) * k * X.card + (k * X.card + k * m * X.card) :=
        hbind.trans (Nat.add_le_add_right hkm _)
      _ ≤ 2 * (r + 1) * X.card * (k * m) + (X.card * (k * m) + X.card * (k * m)) :=
        Nat.add_le_add h1 (Nat.add_le_add h2 h3.le)
      _ = (2 * (r + 1) + 2) * X.card * (k * m) := by ring
  · simp only [hw, ↓reduceDIte, MetricProg.cost_ret]
    exact Nat.zero_le _

theorem coresetSampleProgWith_support {𝒳 : Type u} [MetricSpace 𝒳] [DecidableEq 𝒳]
    (X : Finset 𝒳) (w : 𝒳 → ℝ≥0) {z k r m : ℕ} (hz : z = 1 ∨ z = 2) (hk : 0 < k) (hm : 0 < m)
    {T : WeightedSubset 𝒳} (hT : T ∈ (coresetSampleProgWith X w z k r m).eval.support) :
    T.points ⊆ X ∧ T.points.card ≤ k * m ∧ totalWeight T.points T.weight = totalWeight X w := by
  unfold coresetSampleProgWith at hT
  by_cases hw : 0 < ∑ x ∈ X, w x
  · simp only [hw, ↓reduceDIte, MetricProg.eval_bind, PMF.mem_support_bind_iff] at hT
    obtain ⟨p, hp, hT1⟩ := hT
    have hp_inv := boostedKMeansPPProg_support X w hw z k hk r hp
    have hB : p.1.Nonempty ∧ p.1.card ≤ k := ⟨hp_inv.2.1, hp_inv.2.2.1⟩
    simp only [hB, and_self, ↓reduceDIte, MetricProg.eval_bind, PMF.mem_support_bind_iff] at hT1
    obtain ⟨owner, hown_supp, hT2⟩ := hT1
    obtain ⟨owner₀, hown_eval, hown_spec⟩ := assignVoronoiListProg_eval p.1 hB.1 X.toList
    rw [hown_eval, PMF.mem_support_pure_iff] at hown_supp
    subst hown_supp
    have howner : ∀ x ∈ X, (owner x).2 = dist x (owner x).1 := fun x hx ↦
      (hown_spec x (Finset.mem_toList.mpr hx)).2.1
    have hcl := sampleClustersListProg_support hz howner hm (Finset.nodup_toList p.1) hT2
    refine ⟨hcl.1, ?_, ?_⟩
    · rw [Finset.length_toList] at hcl
      exact hcl.2.1.trans (Nat.mul_le_mul_right m hB.2)
    · have htoF : p.1.toList.toFinset = p.1 := by ext x; simp
      rw [totalWeight_eq_sum, totalWeight_eq_sum, hcl.2.2.2, htoF]
      exact Finset.sum_fiberwise_of_maps_to
        (fun x hx ↦ (hown_spec x (Finset.mem_toList.mpr hx)).1) w
  · simp only [hw, ↓reduceDIte, MetricProg.eval_ret, PMF.mem_support_pure_iff] at hT
    subst hT
    have hW0 : ∑ x ∈ X, w x = 0 := le_antisymm (not_lt.mp hw) bot_le
    refine ⟨Finset.empty_subset _, Nat.zero_le _, ?_⟩
    rw [totalWeight_eq_sum, totalWeight_eq_sum, Finset.sum_empty, hW0]

/-- Algebraic verification that `coresetSamplesPerCluster` satisfies the Rademacher, union-bound,
and Hoeffding thresholds of `sampleClustersListProg_dual_prob_bad_le`. -/
private theorem coresetSamplesPerCluster_thresholds {z k : ℕ} (hk : 0 < k)
    {ε δ_u : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hδu : 0 < δ_u) :
    let η := coresetEta z k ε
    let m := coresetSamplesPerCluster z k ε δ_u
    let δ_cl := δ_u / (2 * (k : ℝ))
    let M := Nat.ceil (8 / η) + 1
    0 < η ∧ η ≤ 1 / 2 ∧
    Real.sqrt (2 * ((k : ℝ) * Real.log ((m : ℝ) + 1)) / (m : ℝ)) ≤ η / 8 ∧
    Real.sqrt (Real.log (2 * (M : ℝ) / (δ_cl / 2)) / (2 * (m : ℝ))) ≤ η / 8 ∧
    2 * Real.exp (-((m : ℝ) * (η / 2) ^ 2) / 2) ≤ δ_cl / 2 := by
  intro η m δ_cl M
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hKge1 : (1 : ℝ) ≤ truncBoundConst z (ε / 4) := one_le_truncBoundConst (by positivity)
  have hKpos : 0 < truncBoundConst z (ε / 4) := lt_of_lt_of_le one_pos hKge1
  have hη0 : 0 < η := by dsimp only [η, coresetEta]; positivity
  have hη_half : η ≤ 1 / 2 := by
    dsimp only [η, coresetEta]
    rw [div_le_iff₀ (by positivity)]
    have hden : 2 ≤ 2304 * truncBoundConst z (ε / 4) * ((k : ℝ) + 1) := by nlinarith
    nlinarith
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (coresetSamplesPerCluster_pos z k ε δ_u)
  have hm_ge1 : (256 * (k : ℝ) / η ^ 2) ^ 2 ≤ (m : ℝ) := by
    have h1 : Nat.ceil ((256 * (k : ℝ) / η ^ 2) ^ 2) ≤ m :=
      (Nat.le_succ _).trans (le_max_left _ _)
    exact (Nat.le_ceil _).trans (Nat.cast_le.mpr h1)
  have hm_ge2 : (32 / η ^ 2) * Real.log (4 * (M : ℝ) / δ_cl) ≤ (m : ℝ) := by
    have h2 : Nat.ceil ((32 / η ^ 2) * Real.log (4 * (M : ℝ) / δ_cl)) ≤ m :=
      (Nat.le_succ _).trans (le_max_right _ _)
    exact (Nat.le_ceil _).trans (Nat.cast_le.mpr h2)
  have hrad : Real.sqrt (2 * ((k : ℝ) * Real.log ((m : ℝ) + 1)) / (m : ℝ)) ≤ η / 8 := by
    rw [Real.sqrt_le_left (by positivity)]
    have hlog := real_log_add_one_le_two_sqrt m
    have hsqrt_ge : 256 * (k : ℝ) / η ^ 2 ≤ Real.sqrt (m : ℝ) := by
      have hsq := Real.sqrt_le_sqrt hm_ge1
      rwa [Real.sqrt_sq (by positivity)] at hsq
    have hsqrt_pos : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr hm_pos
    have h1 : 2 * ((k : ℝ) * Real.log ((m : ℝ) + 1)) / (m : ℝ) ≤
      4 * (k : ℝ) / Real.sqrt (m : ℝ) := by
      have hnum : 2 * ((k : ℝ) * Real.log ((m : ℝ) + 1)) ≤ 4 * (k : ℝ) * Real.sqrt (m : ℝ) := by
        nlinarith [hlog]
      calc
        2 * ((k : ℝ) * Real.log ((m : ℝ) + 1)) / (m : ℝ)
            ≤ (4 * (k : ℝ) * Real.sqrt (m : ℝ)) / (m : ℝ) :=
          div_le_div_of_nonneg_right hnum hm_pos.le
        _ = 4 * (k : ℝ) / Real.sqrt (m : ℝ) := by
          rw [div_eq_div_iff hm_pos.ne' hsqrt_pos.ne']
          calc
            4 * (k : ℝ) * Real.sqrt (m : ℝ) * Real.sqrt (m : ℝ) =
                4 * (k : ℝ) * (Real.sqrt (m : ℝ) * Real.sqrt (m : ℝ)) := by ring
            _ = 4 * (k : ℝ) * (m : ℝ) := by rw [Real.mul_self_sqrt hm_pos.le]
    have h2 : 4 * (k : ℝ) / Real.sqrt (m : ℝ) ≤ (η / 8) ^ 2 := by
      rw [div_le_iff₀ hsqrt_pos]
      have hmul := mul_le_mul_of_nonneg_left hsqrt_ge (show (0 : ℝ) ≤ (η / 8) ^ 2 by positivity)
      have hcancel : (η / 8) ^ 2 * (256 * (k : ℝ) / η ^ 2) = 4 * (k : ℝ) := by
        field_simp [hη0.ne']; ring
      linarith
    exact h1.trans h2
  have hrew_log : 2 * (M : ℝ) / (δ_cl / 2) = 4 * (M : ℝ) / δ_cl := by
    have hδcl_pos : 0 < δ_cl := by positivity
    field_simp [hδcl_pos.ne']; ring
  have hdev : Real.sqrt (Real.log (2 * (M : ℝ) / (δ_cl / 2)) / (2 * (m : ℝ))) ≤ η / 8 := by
    rw [hrew_log, Real.sqrt_le_left (by positivity), div_le_iff₀ (by positivity)]
    have hmul := mul_le_mul_of_nonneg_left hm_ge2 (show (0 : ℝ) ≤ η ^ 2 / 32 by positivity)
    have hcancel : (η ^ 2 / 32) * ((32 / η ^ 2) * Real.log (4 * (M : ℝ) / δ_cl)) =
        Real.log (4 * (M : ℝ) / δ_cl) := by field_simp [hη0.ne']
    have hrhs : (η / 8) ^ 2 * (2 * (m : ℝ)) = (η ^ 2 / 32) * (m : ℝ) := by ring
    linarith
  have hhoeff : 2 * Real.exp (-((m : ℝ) * (η / 2) ^ 2) / 2) ≤ δ_cl / 2 := by
    have hδcl_pos : 0 < δ_cl := by positivity
    have hMge1 : (1 : ℝ) ≤ (M : ℝ) := by dsimp only [M]; exact_mod_cast Nat.succ_pos _
    have hlog_mono : Real.log (4 / δ_cl) ≤ Real.log (4 * (M : ℝ) / δ_cl) :=
      Real.log_le_log (by positivity)
        (div_le_div_of_nonneg_right (by nlinarith) hδcl_pos.le)
    have hm_exp : Real.log (4 / δ_cl) ≤ (m : ℝ) * (η / 2) ^ 2 / 2 := by
      have hmul := mul_le_mul_of_nonneg_left hm_ge2 (show (0 : ℝ) ≤ η ^ 2 / 32 by positivity)
      have hcancel : (η ^ 2 / 32) * ((32 / η ^ 2) * Real.log (4 * (M : ℝ) / δ_cl)) =
          Real.log (4 * (M : ℝ) / δ_cl) := by field_simp [hη0.ne']
      have hquad : (η ^ 2 / 32) * (m : ℝ) ≤ (m : ℝ) * (η / 2) ^ 2 / 2 := by
        have : (m : ℝ) * (η / 2) ^ 2 / 2 = (η ^ 2 / 8) * (m : ℝ) := by ring
        rw [this]
        nlinarith [sq_nonneg η, hm_pos]
      linarith
    calc
      2 * Real.exp (-((m : ℝ) * (η / 2) ^ 2) / 2)
          ≤ 2 * Real.exp (-Real.log (4 / δ_cl)) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by norm_num)
      _ = 2 * (4 / δ_cl)⁻¹ := by rw [Real.exp_neg, Real.exp_log (by positivity)]
      _ = δ_cl / 2 := by field_simp [hδcl_pos.ne']; ring
  exact ⟨hη0, hη_half, hrad, hdev, hhoeff⟩

/-- Core deterministic transfer: if `(T, v)` preserves total weight and has truncated dual
discrepancy `≤ (ε / 12) * constrainedCost X w z C Γ`, then `cost_z(X, w, C, Γ) ∈ (1 ± ε) * cost_z(T,
  v, C, Γ)`. -/
private theorem cost_preservation_of_dual_bound {𝒳 : Type*} [MetricSpace 𝒳] {z k : ℕ}
    (hz : z = 1 ∨ z = 2) (hk : 0 < k) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    {X T : Finset 𝒳} {w v : 𝒳 → ℝ≥0} (hW : totalWeight T v = totalWeight X w)
    (a : 𝒳 → 𝒳) (C : Fin k → 𝒳) {Γ : Fin k → ℝ≥0} (hΓ : IsValidTarget X w Γ)
    (hdual : ∀ lam : Fin k → ℝ,
      |(∑ x ∈ X, (w x : ℝ) * dualMin hk (truncCost a z (ε / 4) C) lam x) -
        (∑ y ∈ T, (v y : ℝ) * dualMin hk (truncCost a z (ε / 4) C) lam y)| ≤
        (ε / 12) * constrainedCost X w z C Γ) :
    (1 - ε) * constrainedCost T v z C Γ ≤ constrainedCost X w z C Γ ∧
    constrainedCost X w z C Γ ≤ (1 + ε) * constrainedCost T v z C Γ := by
  let cT := truncCost a z (ε / 4) C
  have hΓT : IsValidTarget T v Γ := by
    rw [isValidTarget_iff] at hΓ ⊢; exact hΓ.trans hW.symm
  have hX_approx : (1 - ε / 12) * genConstrainedCost X w cT Γ ≤ constrainedCost X w z C Γ ∧
      constrainedCost X w z C Γ ≤ (1 + ε / 12) * genConstrainedCost X w cT Γ := by
    have hpt : ∀ x i, (1 - ε / 12) * cT x i ≤ dist x (C i) ^ z ∧
        dist x (C i) ^ z ≤ (1 + ε / 12) * cT x i := fun x i ↦ by
      have h := truncCost_approx a hz (by positivity : 0 < ε / 4) (by linarith : ε / 4 ≤
        1 / 2) C x i
      simpa only [show (ε / 4) / 3 = ε / 12 by ring] using h
    rw [← genConstrainedCost_dist_eq]
    constructor
    · exact genConstrainedCost_mul_le hΓ (by linarith) fun x _ i ↦ (hpt x i).1
    · exact genConstrainedCost_le_mul hΓ (by positivity) fun x _ i ↦ (hpt x i).2
  have hT_approx : (1 - ε / 12) * genConstrainedCost T v cT Γ ≤ constrainedCost T v z C Γ ∧
      constrainedCost T v z C Γ ≤ (1 + ε / 12) * genConstrainedCost T v cT Γ := by
    have hpt : ∀ x i, (1 - ε / 12) * cT x i ≤ dist x (C i) ^ z ∧
        dist x (C i) ^ z ≤ (1 + ε / 12) * cT x i := fun x i ↦ by
      have h := truncCost_approx a hz (by positivity : 0 < ε / 4) (by linarith : ε / 4 ≤
        1 / 2) C x i
      simpa only [show (ε / 4) / 3 = ε / 12 by ring] using h
    rw [← genConstrainedCost_dist_eq]
    constructor
    · exact genConstrainedCost_mul_le hΓT (by linarith) fun x _ i ↦ (hpt x i).1
    · exact genConstrainedCost_le_mul hΓT (by positivity) fun x _ i ↦ (hpt x i).2
  have hdiff := abs_genConstrainedCost_sub_le hk (c := cT) hW hdual hΓ
  have hdiff_lo := (abs_le.mp hdiff).2
  have hdiff_hi := (abs_le.mp hdiff).1
  have hcostX_nn : 0 ≤ constrainedCost X w z C Γ := constrainedCost_nonneg X w z C Γ
  have hgenX_nn : 0 ≤ genConstrainedCost X w cT Γ :=
    genConstrainedCost_nonneg hΓ fun x _ i ↦ truncCost_nonneg a z (ε / 4) C x i
  have hgenT_nn : 0 ≤ genConstrainedCost T v cT Γ :=
    genConstrainedCost_nonneg hΓT fun x _ i ↦ truncCost_nonneg a z (ε / 4) C x i
  have hgenX_lo : (1 - ε / 12) * constrainedCost X w z C Γ ≤ genConstrainedCost X w cT Γ := by
    have h1 := mul_le_mul_of_nonneg_left hX_approx.2 (show (0 : ℝ) ≤ 1 - ε / 12 by linarith)
    have h2 : (1 - ε / 12) * (1 + ε / 12) ≤ 1 := by nlinarith
    have h3 : (1 - ε / 12) * ((1 + ε / 12) * genConstrainedCost X w cT Γ) ≤
        genConstrainedCost X w cT Γ := by nlinarith
    linarith
  have hgenX_hi : genConstrainedCost X w cT Γ ≤ (1 + ε / 6) * constrainedCost X w z C Γ := by
    have h1 := mul_le_mul_of_nonneg_left hX_approx.1 (show (0 : ℝ) ≤ 1 + ε / 6 by linarith)
    have h2 : 1 ≤ (1 + ε / 6) * (1 - ε / 12) := by nlinarith
    have h3 : genConstrainedCost X w cT Γ ≤
        (1 + ε / 6) * ((1 - ε / 12) * genConstrainedCost X w cT Γ) := by nlinarith
    linarith
  constructor
  · have hgenT_hi : genConstrainedCost T v cT Γ ≤ (1 + ε / 4) * constrainedCost X w z C Γ := by
      linarith
    have hT_hi : constrainedCost T v z C Γ ≤
      (1 + ε / 12) * ((1 + ε / 4) * constrainedCost X w z C Γ) :=
      hT_approx.2.trans (mul_le_mul_of_nonneg_left hgenT_hi (by linarith))
    have hmul : (1 - ε) * ((1 + ε / 12) * (1 + ε / 4)) ≤ 1 := by
      have : 1 - (1 - ε) * ((1 + ε / 12) * (1 + ε / 4)) =
          ε * (2 / 3 + 15 / 48 * ε + 1 / 48 * ε ^ 2) := by ring
      have hnn : 0 ≤ ε * (2 / 3 + 15 / 48 * ε + 1 / 48 * ε ^ 2) := by positivity
      linarith
    have h1 := mul_le_mul_of_nonneg_left hT_hi (show (0 : ℝ) ≤ 1 - ε by linarith)
    have h2 : (1 - ε) * ((1 + ε / 12) * ((1 + ε / 4) * constrainedCost X w z C Γ)) ≤
        constrainedCost X w z C Γ := by
      calc
        _ = ((1 - ε) * ((1 + ε / 12) * (1 + ε / 4))) * constrainedCost X w z C Γ := by ring
        _ ≤ 1 * constrainedCost X w z C Γ := mul_le_mul_of_nonneg_right hmul hcostX_nn
        _ = constrainedCost X w z C Γ := one_mul _
    linarith
  · have hgenT_lo : (1 - ε / 6) * constrainedCost X w z C Γ ≤ genConstrainedCost T v cT Γ := by
      linarith
    have hT_lo : (1 - ε / 12) * ((1 - ε / 6) * constrainedCost X w z C Γ) ≤
        constrainedCost T v z C Γ :=
      (mul_le_mul_of_nonneg_left hgenT_lo (by linarith)).trans hT_approx.1
    have hmul : 1 ≤ (1 + ε) * ((1 - ε / 12) * (1 - ε / 6)) := by
      have : (1 + ε) * ((1 - ε / 12) * (1 - ε / 6)) - 1 =
          ε * (3 / 4 - 17 / 72 * ε + 1 / 72 * ε ^ 2) := by ring
      have hnn : 0 ≤ ε * (3 / 4 - 17 / 72 * ε + 1 / 72 * ε ^ 2) :=
        mul_nonneg hε0.le (by nlinarith)
      linarith
    have h1 := mul_le_mul_of_nonneg_left hT_lo (show (0 : ℝ) ≤ 1 + ε by linarith)
    have h2 : constrainedCost X w z C Γ ≤
        (1 + ε) * ((1 - ε / 12) * ((1 - ε / 6) * constrainedCost X w z C Γ)) := by
      calc
        constrainedCost X w z C Γ = 1 * constrainedCost X w z C Γ := (one_mul _).symm
        _ ≤ ((1 + ε) * ((1 - ε / 12) * (1 - ε / 6))) * constrainedCost X w z C Γ :=
          mul_le_mul_of_nonneg_right hmul hcostX_nn
        _ = _ := by ring
    linarith

/-- Conditional failure bound for a single fixed `C` given a good `k`-means++ seed `(B, cur)`. -/
private theorem single_center_cond_prob_bad_le {𝒳 : Type u} [MetricSpace 𝒳] [DecidableEq 𝒳]
    (X : Finset 𝒳) (w : 𝒳 → ℝ≥0) {z k : ℕ} (hz : z = 1 ∨ z = 2) (hk : 0 < k)
    {ε δ_u : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hδu : 0 < δ_u)
    {B : Finset 𝒳} (hBne : B.Nonempty) (hBcard : B.card ≤ k)
    (hBgood : unconstrainedCostSet X w z B ≤
      kmeansPPFactor z k * unconstrainedOpt ⟨X, Set.univ, w, k⟩ z)
    (C : Fin k → 𝒳) :
    let m := coresetSamplesPerCluster z k ε δ_u
    (((assignVoronoiListProg B hBne X.toList).bind fun owner ↦
        sampleClustersListProg X w z owner m B.toList).eval.toOuterMeasure
      { T : WeightedSubset 𝒳 | ∃ Γ : Fin k → ℝ≥0, IsValidTarget X w Γ ∧
        ¬ ((1 - ε) * constrainedCost T.points T.weight z C Γ ≤ constrainedCost X w z C Γ ∧
          constrainedCost X w z C Γ ≤ (1 + ε) * constrainedCost T.points T.weight z C Γ) }).toReal
      ≤ δ_u / 2 := by
  intro m
  obtain ⟨owner, hown_eval, hown_spec⟩ := assignVoronoiListProg_eval B hBne X.toList
  rw [MetricProg.eval_bind, hown_eval, PMF.pure_bind]
  have howner_mem : ∀ x ∈ X, (owner x).1 ∈ B := fun x hx ↦
    (hown_spec x (Finset.mem_toList.mpr hx)).1
  have howner_dist : ∀ x ∈ X, (owner x).2 = dist x (owner x).1 := fun x hx ↦
    (hown_spec x (Finset.mem_toList.mpr hx)).2.1
  have howner_min : ∀ x ∈ X, ∀ b ∈ B, dist x (owner x).1 ≤ dist x b := fun x hx b hb ↦ by
    rw [← howner_dist x hx]; exact (hown_spec x (Finset.mem_toList.mpr hx)).2.2 b hb
  have hΦ_sum : ∑ b ∈ B.toList.toFinset, ∑ x ∈ X.filter (fun x ↦ (owner x).1 = b),
      (w x : ℝ) * dist x b ^ z = unconstrainedCostSet X w z B := by
    have htoF : B.toList.toFinset = B := by ext x; simp
    rw [htoF, unconstrainedCostSet_eq_sum]
    have hrew : ∑ b ∈ B, ∑ x ∈ X.filter (fun x ↦ (owner x).1 = b), (w x : ℝ) * dist x b ^ z =
        ∑ b ∈ B, ∑ x ∈ X.filter (fun x ↦ (owner x).1 = b), (w x : ℝ) * pointDistPow z x B := by
      refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun x hx ↦ ?_
      have hxX : x ∈ X := (Finset.mem_filter.mp hx).1
      have hxb : (owner x).1 = b := (Finset.mem_filter.mp hx).2
      congr 1
      apply le_antisymm
      · obtain ⟨b', hb', hb'eq⟩ := exists_mem_pointDistPow_eq z x hBne
        rw [← hb'eq]
        exact pow_le_pow_left₀ dist_nonneg (hxb ▸ howner_min x hxX b' hb') z
      · exact pointDistPow_le z x (hxb ▸ howner_mem x hxX)
    rw [hrew]
    exact Finset.sum_fiberwise_of_maps_to howner_mem (fun x ↦ (w x : ℝ) * pointDistPow z x B)
  have hthr := coresetSamplesPerCluster_thresholds (z := z) hk hε0 hε1 hδu
  set η := coresetEta z k ε
  set δ_cl := δ_u / (2 * (k : ℝ))
  have hm_pos : 0 < m := coresetSamplesPerCluster_pos z k ε δ_u
  have hcl_bad := sampleClustersListProg_dual_prob_bad_le hz hk hm_pos hε0 hthr.1 hthr.2.1
    (by positivity : 0 < δ_cl) X w howner_dist C ⟨hthr.2.2.1, hthr.2.2.2.1⟩ hthr.2.2.2.2
    B.toList (Finset.nodup_toList B)
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hlen_le : (B.toList.length : ℝ) * δ_cl ≤ δ_u / 2 := by
    rw [Finset.length_toList]
    have hBle : (B.card : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hBcard
    calc
      (B.card : ℝ) * (δ_u / (2 * (k : ℝ))) ≤ (k : ℝ) * (δ_u / (2 * (k : ℝ))) :=
        mul_le_mul_of_nonneg_right hBle (by positivity)
      _ = δ_u / 2 := by field_simp [hkpos.ne']
  refine (ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _) ?_).trans
    (hcl_bad.trans hlen_le)
  rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply]
  refine CompleteLattice.summable.tsum_le_tsum (fun T ↦ ?_) CompleteLattice.summable
  by_cases hT : T ∈ (sampleClustersListProg X w z owner m B.toList).eval.support
  · have hsT := sampleClustersListProg_support hz howner_dist hm_pos (Finset.nodup_toList B) hT
    have htoF : B.toList.toFinset = B := by ext x; simp
    have hWT : totalWeight T.points T.weight = totalWeight X w := by
      rw [totalWeight_eq_sum, totalWeight_eq_sum, hsT.2.2.2, htoF]
      exact Finset.sum_fiberwise_of_maps_to howner_mem w
    by_cases hmem : T ∈ { T : WeightedSubset 𝒳 | ∃ Γ : Fin k → ℝ≥0, IsValidTarget X w Γ ∧
        ¬ ((1 - ε) * constrainedCost T.points T.weight z C Γ ≤ constrainedCost X w z C Γ ∧
          constrainedCost X w z C Γ ≤ (1 + ε) * constrainedCost T.points T.weight z C Γ) }
    · have hmem2 : T ∈ { T : WeightedSubset 𝒳 | ∃ lam : Fin k → ℝ,
          6 * η * truncBoundConst z (ε / 4) *
              (∑ b ∈ B.toList.toFinset, ∑ x ∈ X.filter (fun x ↦ (owner x).1 = b),
                (w x : ℝ) * dist x b ^ z) <
            |(∑ b ∈ B.toList.toFinset, ∑ x ∈ X.filter (fun x ↦ (owner x).1 = b),
                (w x : ℝ) * dualMin hk (truncCost (fun x ↦ (owner x).1) z (ε / 4) C) lam x) -
              (∑ y ∈ T.points, (T.weight y : ℝ) *
                dualMin hk (truncCost (fun x ↦ (owner x).1) z (ε / 4) C) lam y)| } := by
        obtain ⟨Γ, hΓ, hnot⟩ := hmem
        by_contra hgood
        simp only [Set.mem_ofPred_eq, not_exists, not_lt] at hgood
        apply hnot
        refine cost_preservation_of_dual_bound hz hk hε0 hε1 hWT (fun x ↦ (owner x).1) C hΓ
          fun lam ↦ ?_
        have hsum_X : ∑ b ∈ B.toList.toFinset, ∑ x ∈ X.filter (fun x ↦ (owner x).1 = b),
            (w x : ℝ) * dualMin hk (truncCost (fun x ↦ (owner x).1) z (ε / 4) C) lam x =
            ∑ x ∈ X, (w x : ℝ) *
              dualMin hk (truncCost (fun x ↦ (owner x).1) z (ε / 4) C) lam x := by
          rw [htoF]
          exact Finset.sum_fiberwise_of_maps_to howner_mem _
        have h1 := hgood lam
        rw [hΦ_sum, hsum_X] at h1
        have hopt_le : unconstrainedOpt ⟨X, Set.univ, w, k⟩ z ≤ constrainedCost X w z C Γ :=
          unconstrainedOpt_le_constrainedCost ⟨X, Set.univ, w, k⟩ hk z (fun _ ↦ Set.mem_univ _) hΓ
        have hΦ_le : unconstrainedCostSet X w z B ≤
            32 * ((k : ℝ) + 1) * constrainedCost X w z C Γ :=
          hBgood.trans (mul_le_mul (kmeansPPFactor_le z k hz) hopt_le
            (unconstrainedOpt_nonneg _ z) (by positivity))
        have hKpos : 0 < truncBoundConst z (ε / 4) := truncBoundConst_pos (by positivity)
        have hcoef : 6 * η * truncBoundConst z (ε / 4) * (32 * ((k : ℝ) + 1)) = ε / 12 := by
          dsimp only [η, coresetEta]
          field_simp [hKpos.ne', show (k : ℝ) + 1 ≠ 0 by positivity]
          ring
        calc
          _ ≤ 6 * η * truncBoundConst z (ε / 4) * unconstrainedCostSet X w z B := h1
          _ ≤ 6 * η * truncBoundConst z (ε / 4) *
                (32 * ((k : ℝ) + 1) * constrainedCost X w z C Γ) :=
            mul_le_mul_of_nonneg_left hΦ_le (by have := hthr.1; positivity)
          _ = (6 * η * truncBoundConst z (ε / 4) * (32 * ((k : ℝ) + 1))) *
                constrainedCost X w z C Γ := by ring
          _ = (ε / 12) * constrainedCost X w z C Γ := by rw [hcoef]
      rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hmem2]
    · rw [Set.indicator_of_notMem hmem]
      exact zero_le
  · rw [PMF.mem_support_iff, not_not] at hT
    simp [Set.indicator, hT]

/-- **Theorem 3 (`[focs22]`, `main.tex:414-424`)**: For `z ∈ {1, 2}`, `0 < k`, `0 < ε ≤ 1`,
`0 < δ`, `coresetSampleProg` runs in `O(n · |T_bound|)` metric oracle queries and outputs a
weighted subset `(T, v)` of size `|T| ≤ coresetSizeBound z k ε δ = O(poly(k / ε) · (1 + log(1/δ)))`
with `T ⊆ X` and `∑_T v = ∑_X w` such that, for any fixed `k`-tuple of centers `C`, with
probability at least `1 - δ`, `cost_z(X, w, C, Γ) ∈ (1 ± ε) · cost_z(T, v, C, Γ)` simultaneously
for ALL valid targets `Γ`. -/
theorem focs22_assignment_coreset {𝒳 : Type u} [MetricSpace 𝒳] [DecidableEq 𝒳]
    (X : Finset 𝒳) (w : 𝒳 → ℝ≥0) {z k : ℕ} (hz : z = 1 ∨ z = 2) (hk : 0 < k)
    {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hδ0 : 0 < δ) :
    let prog := coresetSampleProg X w z k ε δ
    prog.cost ≤ (2 * (gjkKMeansReps δ + 1) + 2) * X.card * coresetSizeBound z k ε δ ∧
    (∀ T ∈ prog.eval.support, T.points ⊆ X ∧ T.points.card ≤ coresetSizeBound z k ε δ ∧
      totalWeight T.points T.weight = totalWeight X w) ∧
    ∀ C : Fin k → 𝒳,
      1 - δ ≤ (prog.eval.toOuterMeasure
        { T : WeightedSubset 𝒳 | ∀ Γ : Fin k → ℝ≥0, IsValidTarget X w Γ →
          (1 - ε) * constrainedCost T.points T.weight z C Γ ≤ constrainedCost X w z C Γ ∧
          constrainedCost X w z C Γ ≤
            (1 + ε) * constrainedCost T.points T.weight z C Γ }).toReal := by
  intro prog
  have hm_pos : 0 < coresetSamplesPerCluster z k ε δ := coresetSamplesPerCluster_pos z k ε δ
  refine ⟨coresetSampleProgWith_cost_le X w hk hm_pos,
    fun T hT ↦ coresetSampleProgWith_support X w hz hk hm_pos hT, fun C ↦ ?_⟩
  let GoodE : Set (WeightedSubset 𝒳) :=
    { T | ∀ Γ : Fin k → ℝ≥0, IsValidTarget X w Γ →
      (1 - ε) * constrainedCost T.points T.weight z C Γ ≤ constrainedCost X w z C Γ ∧
      constrainedCost X w z C Γ ≤ (1 + ε) * constrainedCost T.points T.weight z C Γ }
  have hcompl := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl prog.eval GoodE
  suffices hbad : (prog.eval.toOuterMeasure GoodEᶜ).toReal ≤ δ by linarith
  unfold prog coresetSampleProg coresetSampleProgWith
  by_cases hw : 0 < ∑ x ∈ X, w x
  · simp only [hw, ↓reduceDIte, MetricProg.eval_bind]
    let r := gjkKMeansReps δ
    let instU : ClusteringInstance 𝒳 := ⟨X, Set.univ, w, k⟩
    let GoodB : Set (Finset 𝒳 × (𝒳 → ℝ)) :=
      { p | unconstrainedCostSet X w z p.1 ≤ kmeansPPFactor z k * unconstrainedOpt instU z }
    have hpre_fail : ((boostedKMeansPPProg X w hw z k r).eval.toOuterMeasure GoodBᶜ).toReal ≤
        δ / 2 := by
      have hXne : X.Nonempty := by
        by_contra hemp
        rw [Finset.not_nonempty_iff_eq_empty.mp hemp, Finset.sum_empty] at hw
        exact lt_irrefl 0 hw
      have h1 := boostedKMeansPPProg_prob_bad_le instU hz hk
        (⟨hXne.choose, Set.mem_univ _⟩ : instU.facilities.Nonempty) hw r
      have hcomplB : GoodBᶜ = { p | kmeansPPFactor z k * unconstrainedOpt instU z <
          unconstrainedCostSet X w z p.1 } := by
        ext p; simp [GoodB]
      rw [hcomplB]
      exact h1.trans (half_pow_gjkKMeansReps_le hδ0)
    refine (Cslib.Probability.PMF.toOuterMeasure_bind_failure_toReal_le
      (boostedKMeansPPProg X w hw z k r).eval _ GoodB _ (error := δ / 2)
      (by positivity) ?_).trans (by linarith)
    intro p hp_supp hp_good
    have hp_inv := boostedKMeansPPProg_support X w hw z k hk r hp_supp
    have hB : p.1.Nonempty ∧ p.1.card ≤ k := ⟨hp_inv.2.1, hp_inv.2.2.1⟩
    simp only [hB, and_self, ↓reduceDIte]
    have hbad_eq : GoodEᶜ = { T : WeightedSubset 𝒳 | ∃ Γ : Fin k → ℝ≥0, IsValidTarget X w Γ ∧
        ¬ ((1 - ε) * constrainedCost T.points T.weight z C Γ ≤ constrainedCost X w z C Γ ∧
          constrainedCost X w z C Γ ≤ (1 + ε) * constrainedCost T.points T.weight z C Γ) } := by
      ext T; simp [GoodE]
    rw [hbad_eq]
    exact single_center_cond_prob_bad_le X w hz hk hε0 hε1 hδ0 hB.1 hB.2 hp_good C
  · simp only [hw, ↓reduceDIte, MetricProg.eval_ret]
    have hW0 : ∑ x ∈ X, w x = 0 := le_antisymm (not_lt.mp hw) bot_le
    have hinG : (⟨∅, fun _ ↦ 0⟩ : WeightedSubset 𝒳) ∈ GoodE := by
      intro Γ hΓ
      have hΓ0 : ∑ i : Fin k, Γ i = 0 := by
        rw [isValidTarget_iff] at hΓ; rw [hΓ, totalWeight_eq_sum, hW0]
      have hΓi : ∀ i : Fin k, Γ i = 0 := fun i ↦
        (Finset.sum_eq_zero_iff.mp hΓ0) i (Finset.mem_univ i)
      have hX0 : constrainedCost X w z C Γ = 0 := by
        apply le_antisymm _ (constrainedCost_nonneg X w z C Γ)
        have hzero_cons : IsConsistentWith X w Γ (fun _ _ ↦ 0) := by
          rw [isConsistentWith_iff, isAssignment_iff]
          refine ⟨fun x hx ↦ ?_, fun i ↦ by simp [hΓi i]⟩
          simp [(Finset.sum_eq_zero_iff.mp hW0) x hx]
        have hle := constrainedCost_le_assignCost (z := z) (C := C) hzero_cons
        rw [assignCost_eq_sum] at hle
        simpa using hle
      have hT0 : constrainedCost (∅ : Finset 𝒳) (fun _ ↦ 0) z C Γ = 0 := by
        apply le_antisymm _ (constrainedCost_nonneg _ _ z C Γ)
        have hzero_cons : IsConsistentWith (∅ : Finset 𝒳) (fun _ ↦ 0) Γ (fun _ _ ↦ 0) := by
          rw [isConsistentWith_iff, isAssignment_iff]
          exact ⟨fun _ hx ↦ False.elim (Finset.notMem_empty _ hx), fun i ↦ by simp [hΓi i]⟩
        have hle := constrainedCost_le_assignCost (z := z) (C := C) hzero_cons
        rw [assignCost_eq_sum] at hle
        simpa using hle
      rw [hX0, hT0, mul_zero, mul_zero]; exact ⟨le_rfl, le_rfl⟩
    rw [PMF.toOuterMeasure_pure_apply]
    simp only [Set.mem_compl_iff, hinG, not_true_eq_false, ↓reduceIte, ENNReal.toReal_zero]
    exact hδ0.le

/-- **Theorem 4 (`thm:consS`, `main.tex:428-439`)**: Given a finite center list `J`, `consSProg`
runs in `O(n · |S_bound|)` metric oracle queries and outputs a weighted subset `(S, v)` of size
`|S| ≤ consSSizeBound z k ε δ J.card = poly(k / ε) · (log |J| + log(1/δ) + 1)` with `S ⊆ X` and
`∑_S v = ∑_X w` such that, with probability at least `1 - δ`, `SatisfiesCostPreservation` holds
simultaneously for ALL `C : Fin k → J` and ALL valid targets `Γ`. -/
theorem consS_theorem {𝒳 : Type u} [MetricSpace 𝒳] [DecidableEq 𝒳]
    (inst : ClusteringInstance 𝒳) {z : ℕ} (hz : z = 1 ∨ z = 2) (hk : 0 < inst.k)
    {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hδ0 : 0 < δ) (J : Finset 𝒳) :
    let prog := consSProg inst.clients inst.weight z inst.k ε δ J
    prog.cost ≤ (2 * (gjkKMeansReps δ + 1) + 2) * inst.clients.card *
        consSSizeBound z inst.k ε δ J.card ∧
    (∀ S ∈ prog.eval.support, S.points ⊆ inst.clients ∧
      S.points.card ≤ consSSizeBound z inst.k ε δ J.card ∧
      totalWeight S.points S.weight = totalWeight inst.clients inst.weight) ∧
    1 - δ ≤ (prog.eval.toOuterMeasure
      { S : WeightedSubset 𝒳 | SatisfiesCostPreservation inst z ε ⟨J, S⟩ }).toReal := by
  intro prog
  set X := inst.clients
  set w := inst.weight
  set k := inst.k
  set δ_u : ℝ := δ / ((J.card : ℝ) ^ k + 1)
  have hδu_pos : 0 < δ_u := div_pos hδ0 (by positivity)
  have hm_pos : 0 < coresetSamplesPerCluster z k ε δ_u := coresetSamplesPerCluster_pos z k ε δ_u
  refine ⟨coresetSampleProgWith_cost_le X w hk hm_pos,
    fun S hS ↦ coresetSampleProgWith_support X w hz hk hm_pos hS, ?_⟩
  let GoodE : Set (WeightedSubset 𝒳) :=
    { S | SatisfiesCostPreservation inst z ε ⟨J, S⟩ }
  have hcompl := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl prog.eval GoodE
  suffices hbad : (prog.eval.toOuterMeasure GoodEᶜ).toReal ≤ δ by linarith
  -- Show `GoodEᶜ` on support is contained in union over all `C : Fin k → J` of per-`C` bad events
  let BadAllC : Set (WeightedSubset 𝒳) :=
    ⋃ C : Fin k → { y : 𝒳 // y ∈ J },
      { T : WeightedSubset 𝒳 | ∃ Γ : Fin k → ℝ≥0, IsValidTarget X w Γ ∧
        ¬ ((1 - ε) * constrainedCost T.points T.weight z (fun i ↦ (C i).1) Γ ≤
            constrainedCost X w z (fun i ↦ (C i).1) Γ ∧
          constrainedCost X w z (fun i ↦ (C i).1) Γ ≤
            (1 + ε) * constrainedCost T.points T.weight z (fun i ↦ (C i).1) Γ) }
  have hbad_le_allC : (prog.eval.toOuterMeasure GoodEᶜ).toReal ≤
      (prog.eval.toOuterMeasure BadAllC).toReal := by
    refine ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _) ?_
    rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply]
    refine CompleteLattice.summable.tsum_le_tsum (fun S ↦ ?_) CompleteLattice.summable
    by_cases hS : S ∈ prog.eval.support
    · have hsS := coresetSampleProgWith_support X w hz hk hm_pos hS
      by_cases hmem : S ∈ GoodEᶜ
      · have hmem2 : S ∈ BadAllC := by
          have hnotG : ¬ SatisfiesCostPreservation inst z ε ⟨J, S⟩ := hmem
          rw [satisfiesCostPreservation_iff] at hnotG
          have hnotAll : ¬ ∀ (C : Fin k → 𝒳), (∀ i, C i ∈ J) →
              ∀ (Γ : Fin k → ℝ≥0), IsValidTarget X w Γ →
                (1 - ε) * constrainedCost S.points S.weight z C Γ ≤
                  constrainedCost X w z C Γ ∧
                constrainedCost X w z C Γ ≤
                  (1 + ε) * constrainedCost S.points S.weight z C Γ :=
            fun hAll ↦ hnotG ⟨hsS.1, hsS.2.2, hAll⟩
          simp only [not_forall] at hnotAll
          obtain ⟨C, hCJ, Γ, hΓ, hbadΓ⟩ := hnotAll
          exact Set.mem_iUnion.mpr ⟨fun i ↦ ⟨C i, hCJ i⟩, ⟨Γ, hΓ, hbadΓ⟩⟩
        simp [Set.indicator, hmem, hmem2]
      · simp [Set.indicator, hmem]
    · rw [PMF.mem_support_iff, not_not] at hS
      simp [Set.indicator, hS]
  refine hbad_le_allC.trans ?_
  change ((coresetSampleProgWith X w z k (gjkKMeansReps δ)
    (coresetSamplesPerCluster z k ε δ_u)).eval.toOuterMeasure BadAllC).toReal ≤ δ
  unfold coresetSampleProgWith
  by_cases hw : 0 < ∑ x ∈ X, w x
  · simp only [hw, ↓reduceDIte, MetricProg.eval_bind]
    let r := gjkKMeansReps δ
    let instU : ClusteringInstance 𝒳 := ⟨X, Set.univ, w, k⟩
    let GoodB : Set (Finset 𝒳 × (𝒳 → ℝ)) :=
      { p | unconstrainedCostSet X w z p.1 ≤ kmeansPPFactor z k * unconstrainedOpt instU z }
    have hpre_fail : ((boostedKMeansPPProg X w hw z k r).eval.toOuterMeasure GoodBᶜ).toReal ≤
        δ / 2 := by
      have hXne : X.Nonempty := by
        by_contra hemp
        rw [Finset.not_nonempty_iff_eq_empty.mp hemp, Finset.sum_empty] at hw
        exact lt_irrefl 0 hw
      have h1 := boostedKMeansPPProg_prob_bad_le instU hz hk
        (⟨hXne.choose, Set.mem_univ _⟩ : instU.facilities.Nonempty) hw r
      have hcomplB : GoodBᶜ = { p | kmeansPPFactor z k * unconstrainedOpt instU z <
          unconstrainedCostSet X w z p.1 } := by
        ext p; simp [GoodB]
      rw [hcomplB]
      exact h1.trans (half_pow_gjkKMeansReps_le hδ0)
    refine (Cslib.Probability.PMF.toOuterMeasure_bind_failure_toReal_le
      (boostedKMeansPPProg X w hw z k r).eval _ GoodB _ (error := δ / 2)
      (by positivity) ?_).trans (by linarith)
    intro p hp_supp hp_good
    have hp_inv := boostedKMeansPPProg_support X w hw z k hk r hp_supp
    have hB : p.1.Nonempty ∧ p.1.card ≤ k := ⟨hp_inv.2.1, hp_inv.2.2.1⟩
    simp only [hB, and_self, ↓reduceDIte]
    set qS : PMF (WeightedSubset 𝒳) :=
      ((assignVoronoiListProg p.1 hB.1 X.toList).bind fun owner ↦
        sampleClustersListProg X w z owner (coresetSamplesPerCluster z k ε δ_u) p.1.toList).eval
    have hunion : qS.toOuterMeasure BadAllC ≤
        ∑ C : Fin k → { y : 𝒳 // y ∈ J }, qS.toOuterMeasure
          { T : WeightedSubset 𝒳 | ∃ Γ : Fin k → ℝ≥0, IsValidTarget X w Γ ∧
            ¬ ((1 - ε) * constrainedCost T.points T.weight z (fun i ↦ (C i).1) Γ ≤
                constrainedCost X w z (fun i ↦ (C i).1) Γ ∧
              constrainedCost X w z (fun i ↦ (C i).1) Γ ≤
                (1 + ε) * constrainedCost T.points T.weight z (fun i ↦ (C i).1) Γ) } := by
      calc
        qS.toOuterMeasure BadAllC
            ≤ ∑' C : Fin k → { y : 𝒳 // y ∈ J }, qS.toOuterMeasure _ :=
          MeasureTheory.measure_iUnion_le _
        _ = _ := tsum_fintype _
    have htoR : (qS.toOuterMeasure BadAllC).toReal ≤
        ∑ C : Fin k → { y : 𝒳 // y ∈ J }, (qS.toOuterMeasure
          { T : WeightedSubset 𝒳 | ∃ Γ : Fin k → ℝ≥0, IsValidTarget X w Γ ∧
            ¬ ((1 - ε) * constrainedCost T.points T.weight z (fun i ↦ (C i).1) Γ ≤
                constrainedCost X w z (fun i ↦ (C i).1) Γ ∧
              constrainedCost X w z (fun i ↦ (C i).1) Γ ≤
                (1 + ε) * constrainedCost T.points T.weight z (fun i ↦ (C i).1) Γ) }).toReal := by
      calc
        _ ≤ (∑ C : Fin k → { y : 𝒳 // y ∈ J }, qS.toOuterMeasure _).toReal :=
          ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr fun _ _ ↦
            Cslib.Probability.PMF.toOuterMeasure_ne_top _ _) hunion
        _ = _ := ENNReal.toReal_sum fun _ _ ↦ Cslib.Probability.PMF.toOuterMeasure_ne_top _ _
    calc
      (qS.toOuterMeasure BadAllC).toReal
          ≤ ∑ _C : Fin k → { y : 𝒳 // y ∈ J }, δ_u / 2 :=
        htoR.trans (Finset.sum_le_sum fun C _ ↦
          single_center_cond_prob_bad_le X w hz hk hε0 hε1 hδu_pos hB.1 hB.2 hp_good
            (fun i ↦ (C i).1))
      _ = ((J.card : ℝ) ^ k) * (δ_u / 2) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_coe,
          Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow]
      _ ≤ δ / 2 := by
        dsimp only [δ_u]
        have hfrac : (J.card : ℝ) ^ k / ((J.card : ℝ) ^ k + 1) ≤ 1 :=
          (div_le_one (by positivity)).mpr (by linarith)
        have hrew : (J.card : ℝ) ^ k * (δ / ((J.card : ℝ) ^ k + 1) / 2) =
            ((J.card : ℝ) ^ k / ((J.card : ℝ) ^ k + 1)) * (δ / 2) := by ring
        rw [hrew]
        exact mul_le_of_le_one_left (by positivity) hfrac
  · simp only [hw, ↓reduceDIte, MetricProg.eval_ret]
    have hW0 : ∑ x ∈ X, w x = 0 := le_antisymm (not_lt.mp hw) bot_le
    have hnot : (⟨∅, fun _ ↦ 0⟩ : WeightedSubset 𝒳) ∉ BadAllC := by
      rintro ⟨_, ⟨C, rfl⟩, Γ, hΓ, hbadΓ⟩
      apply hbadΓ
      have hΓ0 : ∑ i : Fin k, Γ i = 0 := by
        rw [isValidTarget_iff] at hΓ; rw [hΓ, totalWeight_eq_sum, hW0]
      have hΓi : ∀ i : Fin k, Γ i = 0 := fun i ↦
        (Finset.sum_eq_zero_iff.mp hΓ0) i (Finset.mem_univ i)
      have hX0 : constrainedCost X w z (fun i ↦ (C i).1) Γ = 0 := by
        apply le_antisymm _ (constrainedCost_nonneg X w z _ Γ)
        have hzero_cons : IsConsistentWith X w Γ (fun _ _ ↦ 0) := by
          rw [isConsistentWith_iff, isAssignment_iff]
          exact ⟨fun x hx ↦ by simp [(Finset.sum_eq_zero_iff.mp hW0) x hx],
            fun i ↦ by simp [hΓi i]⟩
        have hle := constrainedCost_le_assignCost (z := z) (C := fun i ↦ (C i).1) hzero_cons
        rw [assignCost_eq_sum] at hle
        simpa using hle
      have hT0 : constrainedCost (∅ : Finset 𝒳) (fun _ ↦ 0) z (fun i ↦ (C i).1) Γ = 0 := by
        apply le_antisymm _ (constrainedCost_nonneg _ _ z _ Γ)
        have hzero_cons : IsConsistentWith (∅ : Finset 𝒳) (fun _ ↦ 0) Γ (fun _ _ ↦ 0) := by
          rw [isConsistentWith_iff, isAssignment_iff]
          exact ⟨fun _ hx ↦ False.elim (Finset.notMem_empty _ hx), fun i ↦ by simp [hΓi i]⟩
        have hle := constrainedCost_le_assignCost (z := z) (C := fun i ↦ (C i).1) hzero_cons
        rw [assignCost_eq_sum] at hle
        simpa using hle
      rw [hX0, hT0, mul_zero, mul_zero]; exact ⟨le_rfl, le_rfl⟩
    rw [PMF.toOuterMeasure_pure_apply]
    simp only [hnot, ↓reduceIte, ENNReal.toReal_zero]
    exact hδ0.le

end Papers.arxiv_2305_16890
