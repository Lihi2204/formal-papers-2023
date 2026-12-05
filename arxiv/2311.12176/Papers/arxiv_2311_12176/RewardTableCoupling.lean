module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Meng-Che Chang, Matthieu R. Bloch, "Covert
   Online Decision Making: From Sequential Hypothesis Testing to Stochastic Bandits",
   arXiv:2311.12176 (v1), https://arxiv.org/abs/2311.12176. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See Papers/arxiv-2311.12176/README.md. -/

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Probability.ProductMeasure
public import Papers.arxiv_2311_12176.BanditDivergenceTools
public import Papers.arxiv_2311_12176.DivergenceTools

import Mathlib.Probability.Independence.InfinitePi
import TauCeti.Probability.Independence.InfinitePi

/-!
# Reward-Table Trajectory Coupling and Anytime Gaussian Bandit Confidence Bound

Formalizes the pre-generated reward-table coupling of Chang–Bloch (`arXiv:2311.12176v1`,
Sec. 8.2.2, `main.tex:1171-1186`) for arbitrary `[MeasurableSpace 𝒴]`, `[MeasurableSpace 𝒵]`,
`[MeasurableSpace Dec]` under standard Lean axioms, and derives the anytime self-normalized KL
confidence bound `(1181)–(1185)` for unit-variance Gaussian bandits. -/

public section

open Finset Function InformationTheory MeasurableSpace MeasureTheory Preorder ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2311_12176

section UniformFinSampling

/-- Uniform probability measure on `(0, 1]`, given by `volume.restrict (Set.Ioc 0 1)`. -/
noncomputable def unifMeasure : Measure ℝ := volume.restrict (Set.Ioc 0 1)
lemma unifMeasure_def : unifMeasure = volume.restrict (Set.Ioc 0 1) := by rfl
instance instIsProbabilityMeasureUnifMeasure : IsProbabilityMeasure unifMeasure :=
  ⟨by rw [unifMeasure_def, Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero,
    ENNReal.ofReal_one]⟩
/-- Cumulative probability threshold `∑_{j < k} μ.real {j}` on `Fin (K + 1)`. -/
noncomputable def cumProb {K : ℕ} (μ : Measure (Fin (K + 1))) (k : Fin (K + 1)) : ℝ :=
  ∑ j ∈ univ.filter (fun j : Fin (K + 1) ↦ j.1 < k.1), μ.real {j}
lemma cumProb_def {K : ℕ} (μ : Measure (Fin (K + 1))) (k : Fin (K + 1)) :
    cumProb μ k = ∑ j ∈ univ.filter (fun j : Fin (K + 1) ↦ j.1 < k.1), μ.real {j} := by rfl
/-- Inverse-CDF sampling on `Fin (K + 1)`: smallest `k` with `u ≤ cumProb μ k + μ.real {k}`. -/
noncomputable def sampleFin {K : ℕ} (μ : Measure (Fin (K + 1))) (u : ℝ) : Fin (K + 1) :=
  if h : (univ.filter fun k : Fin (K + 1) ↦ u ≤ cumProb μ k + μ.real {k}).Nonempty then
    (univ.filter fun k : Fin (K + 1) ↦ u ≤ cumProb μ k + μ.real {k}).min' h else 0
lemma sampleFin_def {K : ℕ} (μ : Measure (Fin (K + 1))) (u : ℝ) : sampleFin μ u =
    if h : (univ.filter fun k : Fin (K + 1) ↦ u ≤ cumProb μ k + μ.real {k}).Nonempty then
      (univ.filter fun k : Fin (K + 1) ↦ u ≤ cumProb μ k + μ.real {k}).min' h else 0 := by rfl
private lemma sampleFin_eq_iff {K : ℕ} (μ : Measure (Fin (K + 1))) (u : ℝ) (k : Fin (K + 1)) :
    sampleFin μ u = k ↔
      (u ≤ cumProb μ k + μ.real {k} ∧ ∀ j : Fin (K + 1), j < k → cumProb μ j + μ.real {j} < u) ∨
        (k = 0 ∧ ∀ j : Fin (K + 1), cumProb μ j + μ.real {j} < u) := by
  let S := univ.filter fun j : Fin (K + 1) ↦ u ≤ cumProb μ j + μ.real {j}
  rw [sampleFin_def]; change (if h : S.Nonempty then S.min' h else 0) = k ↔ _
  by_cases hS : S.Nonempty
  · simp only [hS, ↓reduceDIte]; obtain ⟨j₀, hj₀⟩ := hS
    have hnot : ¬ ∀ j : Fin (K + 1), cumProb μ j + μ.real {j} < u := fun hall ↦
      (not_lt_of_ge (mem_filter.mp hj₀).2) (hall j₀)
    simp only [hnot, and_false, or_false]; refine ⟨fun hmin ↦ ?_, fun ⟨hk_le, hlt⟩ ↦ le_antisymm
      (min'_le S k (mem_filter.mpr ⟨mem_univ k, hk_le⟩)) (le_min' S ⟨j₀, hj₀⟩ k fun j hj ↦ by
        by_contra! hjk; exact (not_lt_of_ge (mem_filter.mp hj).2) (hlt j hjk))⟩
    subst hmin; refine ⟨(mem_filter.mp (min'_mem S ⟨j₀, hj₀⟩)).2, fun j hj ↦ ?_⟩
    by_contra! hle; exact (not_le_of_gt hj) (min'_le S j (mem_filter.mpr ⟨mem_univ j, hle⟩))
  · have hall (j : Fin (K + 1)) : cumProb μ j + μ.real {j} < u := by
      by_contra! hle; exact hS ⟨j, mem_filter.mpr ⟨mem_univ j, hle⟩⟩
    simp only [hS, ↓reduceDIte, not_le_of_gt (hall k), hall, implies_true, and_true, false_or,
      eq_comm]
private lemma cumProb_add_singleton {K : ℕ} (μ : Measure (Fin (K + 1))) (k : Fin (K + 1)) :
    cumProb μ k + μ.real {k} = ∑ j ∈ univ.filter (· ≤ k), μ.real {j} := by
  have hins : insert k (univ.filter fun j : Fin (K + 1) ↦ j.1 < k.1) = univ.filter (· ≤ k) := by
    ext j; simp only [mem_insert, mem_filter, mem_univ, true_and, Fin.ext_iff, Fin.le_def]; omega
  rw [cumProb_def, ← hins, sum_insert (by simp), add_comm]
private lemma cumProb_last_add_singleton {K : ℕ} (μ : Measure (Fin (K + 1)))
    [IsProbabilityMeasure μ] : cumProb μ (Fin.last K) + μ.real {Fin.last K} = 1 := by
  rw [cumProb_add_singleton, show univ.filter (· ≤ Fin.last K) = univ by ext j; simp [Fin.le_last],
    ← measureReal_biUnion_finset (fun _ _ _ _ hij ↦ Set.disjoint_singleton.mpr hij)
      (fun j _ ↦ measurableSet_singleton j),
    show (⋃ j ∈ (univ : Finset (Fin (K + 1))), ({j} : Set (Fin (K + 1)))) = Set.univ
      by ext j; simp, probReal_univ]
/-- Joint measurability of kernel-parameterized `sampleFin`. -/
theorem measurable_sampleFin_kernel {K : ℕ} {α : Type*} [MeasurableSpace α]
    (κ : Kernel α (Fin (K + 1))) : Measurable fun p : α × ℝ ↦ sampleFin (κ p.1) p.2 := by
  have hsing (j) : Measurable fun a : α ↦ (κ a).real {j} :=
    ENNReal.measurable_toReal.comp (κ.measurable_coe (measurableSet_singleton j))
  have hcum (j) : Measurable fun a : α ↦ cumProb (κ a) j := by
    rw [show (fun a ↦ cumProb (κ a) j) = fun a ↦
      ∑ i ∈ univ.filter (fun i : Fin (K + 1) ↦ i.1 < j.1), (κ a).real {i} from
      funext fun a ↦ cumProb_def (κ a) j]; exact measurable_sum _ fun i _ ↦ hsing i
  have hle (j) : MeasurableSet {p : α × ℝ | p.2 ≤ cumProb (κ p.1) j + (κ p.1).real {j}} :=
    measurableSet_le measurable_snd (((hcum j).add (hsing j)).comp measurable_fst)
  have hlt (j) : MeasurableSet {p : α × ℝ | cumProb (κ p.1) j + (κ p.1).real {j} < p.2} := by
    convert (hle j).compl using 1; ext p; simp
  refine measurable_to_countable' fun k ↦ ?_
  rw [show (fun p : α × ℝ ↦ sampleFin (κ p.1) p.2) ⁻¹' {k} =
      ({p | p.2 ≤ cumProb (κ p.1) k + (κ p.1).real {k}} ∩
        ⋂ j ∈ univ.filter (· < k), {p | cumProb (κ p.1) j + (κ p.1).real {j} < p.2}) ∪
      (if k = 0 then ⋂ j : Fin (K + 1), {p | cumProb (κ p.1) j + (κ p.1).real {j} < p.2} else ∅)
    by ext p; by_cases hk0 : k = 0 <;> simp [sampleFin_eq_iff, hk0]]
  refine ((hle k).inter (measurableSet_biInter _ fun j _ ↦ hlt j)).union ?_
  split_ifs; exacts [MeasurableSet.iInter hlt, MeasurableSet.empty]
@[fun_prop] lemma measurable_sampleFin {K : ℕ} (μ : Measure (Fin (K + 1))) :
    Measurable (sampleFin μ) := (measurable_sampleFin_kernel (Kernel.const Unit μ)).comp
  ((measurable_const : Measurable fun _ : ℝ ↦ ()).prodMk measurable_id)
/-- Pushing `unifMeasure` forward by `sampleFin μ` recovers `μ`. -/
theorem map_sampleFin_unifMeasure {K : ℕ} (μ : Measure (Fin (K + 1))) [IsProbabilityMeasure μ] :
    unifMeasure.map (sampleFin μ) = μ := by
  rw [Measure.ext_iff_singleton]; intro k
  rw [Measure.map_apply (measurable_sampleFin μ) (measurableSet_singleton k), unifMeasure_def,
    Measure.restrict_apply ((measurable_sampleFin μ) (measurableSet_singleton k))]
  have hmono {j : Fin (K + 1)} (hj : j < k) : cumProb μ j + μ.real {j} ≤ cumProb μ k := by
    rw [cumProb_add_singleton, cumProb_def]
    exact sum_le_sum_of_subset_of_nonneg (fun i hi ↦ by
      simp only [mem_filter, mem_univ, true_and] at hi ⊢; exact lt_of_le_of_lt hi hj)
      fun _ _ _ ↦ measureReal_nonneg
  have hset : sampleFin μ ⁻¹' {k} ∩ Set.Ioc 0 1 =
      Set.Ioc (cumProb μ k) (cumProb μ k + μ.real {k}) := by
    ext u; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff,
      sampleFin_eq_iff, Set.mem_Ioc]; refine ⟨?_, fun ⟨hgt, hle⟩ ↦ ?_⟩
    · rintro ⟨⟨hu_le, hlt⟩ | ⟨rfl, hall⟩, hu0, hu1⟩
      · refine ⟨?_, hu_le⟩; rcases eq_or_ne k 0 with rfl | hk0; · simpa [cumProb_def] using hu0
        have hk_pos : 0 < k.1 := Fin.pos_iff_ne_zero.mpr hk0; have hk_lt := k.2
        let k' : Fin (K + 1) := ⟨k.1 - 1, by omega⟩
        have heq : cumProb μ k' + μ.real {k'} = cumProb μ k := by
          rw [cumProb_add_singleton, cumProb_def]; congr 1; ext j
          simp only [mem_filter, mem_univ, true_and, Fin.le_def, k']; omega
        exact heq ▸ hlt k' (show k'.1 < k.1 by dsimp [k']; omega)
      · exact absurd (hall (Fin.last K))
          (not_lt_of_ge (hu1.trans_eq (cumProb_last_add_singleton μ).symm))
    · have hnn : 0 ≤ cumProb μ k := by
        rw [cumProb_def]; exact sum_nonneg fun _ _ ↦ measureReal_nonneg
      have hle1 : cumProb μ k + μ.real {k} ≤ 1 := by
        rw [← cumProb_last_add_singleton μ, cumProb_add_singleton, cumProb_add_singleton]
        exact sum_le_sum_of_subset_of_nonneg (fun j _ ↦ by simp [Fin.le_last])
          fun _ _ _ ↦ measureReal_nonneg
      exact ⟨Or.inl ⟨hle, fun j hj ↦ lt_of_le_of_lt (hmono hj) hgt⟩,
        lt_of_le_of_lt hnn hgt, hle.trans hle1⟩
  rw [hset, Real.volume_Ioc, add_sub_cancel_left, ofReal_measureReal]

end UniformFinSampling

section RewardTableSimulation

/-- Pre-generated reward, randomization, and adversary observation table carrier. -/
abbrev RewardTable (K : ℕ) (𝒴 𝒵 : Type*) :=
  ((Fin (K + 1) × ℕ) → 𝒴) × (ℕ → ℝ) × ((ℕ × Fin (K + 1)) → 𝒵)
private abbrev StepRand (K : ℕ) (𝒴 𝒵 : Type*) := (Fin (K + 1) → 𝒴) × ℝ × (Fin (K + 1) → 𝒵)

variable {K : ℕ} {𝒴 𝒵 Dec : Type*} [MeasurableSpace 𝒴] [MeasurableSpace 𝒵] [MeasurableSpace Dec]

/-- Product probability law on `RewardTable K 𝒴 𝒵` for arm laws `ν` and adversary laws `q`. -/
noncomputable def rewardTableMeasure (ν : Fin (K + 1) → Measure 𝒴)
    (q : Fin (K + 1) → Measure 𝒵) : Measure (RewardTable K 𝒴 𝒵) :=
  (Measure.infinitePi (fun p : Fin (K + 1) × ℕ ↦ ν p.1)).prod
    ((Measure.infinitePi (fun _ : ℕ ↦ unifMeasure)).prod
      (Measure.infinitePi (fun p : ℕ × Fin (K + 1) ↦ q p.2)))
lemma rewardTableMeasure_def (ν : Fin (K + 1) → Measure 𝒴) (q : Fin (K + 1) → Measure 𝒵) :
    rewardTableMeasure ν q = (Measure.infinitePi (fun p : Fin (K + 1) × ℕ ↦ ν p.1)).prod
      ((Measure.infinitePi (fun _ : ℕ ↦ unifMeasure)).prod
        (Measure.infinitePi (fun p : ℕ × Fin (K + 1) ↦ q p.2))) := by rfl
instance instIsProbabilityMeasureRewardTableMeasure (ν : Fin (K + 1) → Measure 𝒴)
    (q : Fin (K + 1) → Measure 𝒵) [∀ x, IsProbabilityMeasure (ν x)]
    [∀ x, IsProbabilityMeasure (q x)] : IsProbabilityMeasure (rewardTableMeasure ν q) := by
  rw [rewardTableMeasure_def]; infer_instance

private lemma sum_Iic_eq_sum_range {M : Type*} [AddCommMonoid M] (n : ℕ) (f : ℕ → M) :
    (∑ i : Iic n, f i.1) = ∑ m ∈ range (n + 1), f m := by
  rw [Finset.sum_coe_sort (Iic n) f]; congr 1; ext m; simp [mem_Iic, mem_range]

/-- Pull count of arm `x` on an Alice prefix history `h : Iic r → Fin (K + 1) × 𝒴`. -/
def histPulls (x : Fin (K + 1)) (r : ℕ) (h : Iic r → Fin (K + 1) × 𝒴) : ℕ :=
  ∑ i : Iic r, if (h i).1 = x then 1 else 0
omit [MeasurableSpace 𝒴] in
lemma histPulls_def (x : Fin (K + 1)) (r : ℕ) (h : Iic r → Fin (K + 1) × 𝒴) :
    histPulls x r h = ∑ i : Iic r, if (h i).1 = x then 1 else 0 := by rfl
@[fun_prop] lemma measurable_histPulls (x : Fin (K + 1)) (r : ℕ) :
    Measurable (histPulls (𝒴 := 𝒴) x r) := by
  rw [show histPulls (𝒴 := 𝒴) x r = fun h ↦ ∑ i : Iic r, if (h i).1 = x then 1 else 0
    from funext (histPulls_def x r)]; exact measurable_sum _ fun i _ ↦ Measurable.ite
    ((measurable_fst.comp (measurable_pi_apply i)) (measurableSet_singleton x))
    measurable_const measurable_const
omit [MeasurableSpace 𝒴] [MeasurableSpace 𝒵] in
@[simp] lemma histPulls_aliceHist (x : Fin (K + 1)) (r : ℕ) (ω : ℕ → StepCoord K 𝒴 𝒵) :
    histPulls x r (aliceHist r ω) = armCount x (r + 1) ω := by
  rw [histPulls_def, armCount_def, aliceHist_def, alicePrefix_def]
  exact sum_Iic_eq_sum_range r fun m ↦ if (ω m).1 = x then 1 else 0
omit [MeasurableSpace 𝒴] in
private lemma histPulls_lt_succ_succ (x : Fin (K + 1)) (r : ℕ) (h : Iic r → Fin (K + 1) × 𝒴) :
    histPulls x r h < r + 2 := by
  have hle : histPulls x r h ≤ ∑ _ : Iic r, 1 := by
    rw [histPulls_def]; exact sum_le_sum fun _ _ ↦ by split_ifs <;> omega
  have hcard : (∑ _ : Iic r, 1) = r + 1 := by simp
  omega
private lemma histPulls_alicePrefix_prefixStepEquiv (x : Fin (K + 1)) (n : ℕ)
    (h : Iic n → StepCoord K 𝒴 𝒵) (s : StepCoord K 𝒴 𝒵) :
    histPulls x (n + 1) (alicePrefix (n + 1) (prefixStepEquiv n (StepCoord K 𝒴 𝒵) (h, s))) =
      histPulls x n (alicePrefix n h) + (if s.1 = x then 1 else 0) := by
  rw [histPulls_def, histPulls_def, alicePrefix_def, alicePrefix_def]
  let emb : Iic n ↪ Iic (n + 1) :=
    ⟨fun i ↦ ⟨i.1, mem_Iic.mpr ((mem_Iic.mp i.2).trans (Nat.le_succ n))⟩,
      fun _ _ hij ↦ Subtype.ext (Subtype.mk.inj hij)⟩
  let lastIdx : Iic (n + 1) := ⟨n + 1, mem_Iic.mpr le_rfl⟩
  have huniv : (univ : Finset (Iic (n + 1))) =
      insert lastIdx ((univ : Finset (Iic n)).map emb) := by
    ext ⟨m, hm⟩; simp only [mem_univ, mem_insert, mem_map, Subtype.ext_iff, emb, lastIdx,
      true_and, true_iff]
    rcases eq_or_lt_of_le (mem_Iic.mp hm) with rfl | hlt
    · exact Or.inl rfl
    · exact Or.inr ⟨⟨m, mem_Iic.mpr (Nat.lt_succ_iff.mp hlt)⟩, rfl⟩
  have hnotmem : lastIdx ∉ (univ : Finset (Iic n)).map emb := by
    simp only [mem_map, mem_univ, true_and, not_exists, Subtype.ext_iff, emb, lastIdx]
    exact fun ⟨m, hm⟩ h ↦ absurd h (Nat.ne_of_lt (Nat.lt_succ_of_le (mem_Iic.mp hm)))
  rw [huniv, sum_insert hnotmem, sum_map, add_comm]; congr 1
  · refine sum_congr rfl fun i _ ↦ ?_
    change (if (prefixStepEquiv n (StepCoord K 𝒴 𝒵) (h, s)
        ⟨i.1, mem_Iic.mpr ((mem_Iic.mp i.2).trans (Nat.le_succ n))⟩).1 = x
      then 1 else 0) = if (h i).1 = x then 1 else 0
    rw [prefixStepEquiv_apply_of_le (h, s) (mem_Iic.mp i.2)]
  · simp [lastIdx, prefixStepEquiv_apply_last]

/-- Simulated prefix trajectory up to round `n` from a pre-generated `RewardTable`. -/
noncomputable def simPrefix (π : Policy K 𝒴 Dec) :
    (n : ℕ) → RewardTable K 𝒴 𝒵 → (Iic n → StepCoord K 𝒴 𝒵)
  | 0, w => let x₀ := sampleFin π.initCtrl (w.2.1 0); fun _ ↦ (x₀, w.1 (x₀, 0), w.2.2 (0, x₀))
  | n + 1, w =>
    let h := simPrefix π n w
    let x := sampleFin (π.effectiveCtrl n (alicePrefix n h)) (w.2.1 (n + 1))
    prefixStepEquiv n (StepCoord K 𝒴 𝒵)
      (h, (x, w.1 (x, histPulls x n (alicePrefix n h)), w.2.2 (n + 1, x)))
@[simp] lemma simPrefix_zero (π : Policy K 𝒴 Dec) (w : RewardTable K 𝒴 𝒵) (i : Iic 0) :
    simPrefix π 0 w i = (sampleFin π.initCtrl (w.2.1 0), w.1 (sampleFin π.initCtrl (w.2.1 0), 0),
      w.2.2 (0, sampleFin π.initCtrl (w.2.1 0))) := by rfl
lemma simPrefix_succ (π : Policy K 𝒴 Dec) (n : ℕ) (w : RewardTable K 𝒴 𝒵) :
    simPrefix π (n + 1) w = let h := simPrefix π n w
      let x := sampleFin (π.effectiveCtrl n (alicePrefix n h)) (w.2.1 (n + 1))
      prefixStepEquiv n (StepCoord K 𝒴 𝒵)
        (h, (x, w.1 (x, histPulls x n (alicePrefix n h)), w.2.2 (n + 1, x))) := by rfl

/-- Simulated infinite trajectory `ℕ → StepCoord K 𝒴 𝒵` generated from a `RewardTable`. -/
noncomputable def simTraj (π : Policy K 𝒴 Dec) (w : RewardTable K 𝒴 𝒵) (n : ℕ) :
    StepCoord K 𝒴 𝒵 := simPrefix π n w ⟨n, mem_Iic.mpr le_rfl⟩
lemma simTraj_def (π : Policy K 𝒴 Dec) (w : RewardTable K 𝒴 𝒵) (n : ℕ) :
    simTraj π w n = simPrefix π n w ⟨n, mem_Iic.mpr le_rfl⟩ := by rfl
lemma restrictPrefix_simPrefix (π : Policy K 𝒴 Dec) {m n : ℕ} (hmn : m ≤ n)
    (w : RewardTable K 𝒴 𝒵) : restrictPrefix hmn (simPrefix π n w) = simPrefix π m w := by
  induction n with
  | zero => rcases Nat.eq_zero_of_le_zero hmn with rfl; rfl
  | succ r ih =>
    rcases eq_or_lt_of_le hmn with rfl | hlt; · rfl
    rw [simPrefix_succ, restrictPrefix_prefixStepEquiv (Nat.lt_succ_iff.mp hlt),
      ih (Nat.lt_succ_iff.mp hlt)]
@[simp] lemma frestrictLe_simTraj (π : Policy K 𝒴 Dec) (n : ℕ) (w : RewardTable K 𝒴 𝒵) :
    frestrictLe n (simTraj π w) = simPrefix π n w := by
  funext ⟨i, hi⟩; change simTraj π w i = simPrefix π n w ⟨i, hi⟩
  rw [simTraj_def, ← restrictPrefix_simPrefix π (mem_Iic.mp hi) w]; rfl

private def projStepAt (idx : Fin (K + 1) → ℕ) (k : ℕ) (w : RewardTable K 𝒴 𝒵) :
    StepRand K 𝒴 𝒵 := (fun x ↦ w.1 (x, idx x), w.2.1 k, fun x ↦ w.2.2 (k, x))
private lemma measurable_projStepAt (idx : Fin (K + 1) → ℕ) (k : ℕ) :
    Measurable (projStepAt (𝒴 := 𝒴) (𝒵 := 𝒵) idx k) :=
  (Measurable.of_eval fun x ↦ (measurable_pi_apply (x, idx x)).comp measurable_fst).prodMk
    (((measurable_pi_apply k).comp (measurable_fst.comp measurable_snd)).prodMk
      (Measurable.of_eval fun x ↦
        (measurable_pi_apply (k, x)).comp (measurable_snd.comp measurable_snd)))
private lemma measurable_eval_countable {Ω ι β : Type*} [Countable ι] [MeasurableSpace Ω]
    [MeasurableSpace β] {f : Ω → ι → β} (hf : ∀ i, Measurable fun ω ↦ f ω i)
    {idx : Ω → ι} (hidx : ∀ i, MeasurableSet {ω | idx ω = i}) :
    Measurable fun ω ↦ f ω (idx ω) := fun s hs ↦ by
  rw [show (fun ω ↦ f ω (idx ω)) ⁻¹' s = ⋃ i : ι, {ω | idx ω = i} ∩ (fun ω ↦ f ω i) ⁻¹' s by
    ext ω; simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq]
    exact ⟨fun h ↦ ⟨idx ω, rfl, h⟩, fun ⟨_, hi, h⟩ ↦ hi ▸ h⟩]
  exact MeasurableSet.iUnion fun i ↦ (hidx i).inter (hf i hs)
private noncomputable def mkStepCoord (μ : Measure (Fin (K + 1))) (v : StepRand K 𝒴 𝒵) :
    StepCoord K 𝒴 𝒵 := (sampleFin μ v.2.1, v.1 (sampleFin μ v.2.1), v.2.2 (sampleFin μ v.2.1))
private lemma measurable_mkStepCoord_kernel {α : Type*} [MeasurableSpace α]
    (κ : Kernel α (Fin (K + 1))) :
    Measurable fun p : α × StepRand K 𝒴 𝒵 ↦ mkStepCoord (κ p.1) p.2 := by
  have hx : Measurable fun p : α × StepRand K 𝒴 𝒵 ↦ sampleFin (κ p.1) p.2.2.1 :=
    (measurable_sampleFin_kernel κ).comp
      (measurable_fst.prodMk (measurable_fst.comp (measurable_snd.comp measurable_snd)))
  exact hx.prodMk ((measurable_eval_countable
    (fun x ↦ (measurable_pi_apply x).comp (measurable_fst.comp measurable_snd))
    (fun x ↦ hx (measurableSet_singleton x))).prodMk (measurable_eval_countable
      (fun x ↦ (measurable_pi_apply x).comp (measurable_snd.comp (measurable_snd.comp
        measurable_snd))) (fun x ↦ hx (measurableSet_singleton x))))
private lemma measurable_mkStepCoord (μ : Measure (Fin (K + 1))) :
    Measurable (mkStepCoord (𝒴 := 𝒴) (𝒵 := 𝒵) μ) :=
  (measurable_mkStepCoord_kernel (Kernel.const Unit μ)).comp
    ((measurable_const : Measurable fun _ ↦ ()).prodMk measurable_id)
private noncomputable def simNextStep (π : Policy K 𝒴 Dec) (m : ℕ) (w : RewardTable K 𝒴 𝒵) :
    StepCoord K 𝒴 𝒵 :=
  let h := simPrefix π m w
  let x := sampleFin (π.effectiveCtrl m (alicePrefix m h)) (w.2.1 (m + 1))
  (x, w.1 (x, histPulls x m (alicePrefix m h)), w.2.2 (m + 1, x))
private lemma measurable_simNextStep_of_prefix (π : Policy K 𝒴 Dec) {m : ℕ}
    (hm : Measurable (simPrefix (𝒵 := 𝒵) π m)) : Measurable (simNextStep (𝒵 := 𝒵) π m) := by
  have halice := (measurable_alicePrefix m).comp hm
  have hx : Measurable fun w : RewardTable K 𝒴 𝒵 ↦
      sampleFin (π.effectiveCtrl m (alicePrefix m (simPrefix π m w))) (w.2.1 (m + 1)) :=
    (measurable_sampleFin_kernel (π.effectiveCtrl m)).comp
      (halice.prodMk ((measurable_pi_apply (m + 1)).comp (measurable_fst.comp measurable_snd)))
  have hidx := hx.prodMk (measurable_eval_countable
    (fun x ↦ (measurable_histPulls x m).comp halice) (fun x ↦ hx (measurableSet_singleton x)))
  exact hx.prodMk ((measurable_eval_countable
      (fun p ↦ (measurable_pi_apply p).comp measurable_fst)
      (fun p ↦ hidx (measurableSet_singleton p))).prodMk (measurable_eval_countable
      (fun p ↦ (measurable_pi_apply p).comp (measurable_snd.comp measurable_snd))
      (fun p ↦ ((measurable_const : Measurable fun _ : RewardTable K 𝒴 𝒵 ↦ m + 1).prodMk hx)
        (measurableSet_singleton p))))

/-- Measurability of the simulated prefix map `simPrefix π n`. -/
@[fun_prop] theorem measurable_simPrefix (π : Policy K 𝒴 Dec) (n : ℕ) :
    Measurable (simPrefix (𝒵 := 𝒵) π n) := by
  induction n with
  | zero => exact Measurable.of_eval fun _ ↦
      (measurable_mkStepCoord π.initCtrl).comp (measurable_projStepAt (fun _ ↦ 0) 0)
  | succ r ih =>
    exact (prefixStepEquiv r (StepCoord K 𝒴 𝒵)).measurable.comp
      (ih.prodMk (measurable_simNextStep_of_prefix π ih))

/-- Measurability of the simulated trajectory map `simTraj π`. -/
@[fun_prop] theorem measurable_simTraj (π : Policy K 𝒴 Dec) : Measurable (simTraj (𝒵 := 𝒵) π) :=
  Measurable.of_eval fun n ↦ (measurable_pi_apply _).comp (measurable_simPrefix π n)

end RewardTableSimulation

section PushforwardAndEmpiricalSum

variable {K : ℕ} {𝒴 𝒵 Dec : Type*} [MeasurableSpace 𝒴] [MeasurableSpace 𝒵] [MeasurableSpace Dec]

private lemma nonempty_of_isProbabilityMeasure {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] : Nonempty α := by
  by_contra! h; have h1 : μ Set.univ = 1 := measure_univ
  rw [Set.eq_empty_of_isEmpty Set.univ, measure_empty] at h1; exact zero_ne_one h1
private lemma lintegral_finset_sum_meas {α ι : Type*} [MeasurableSpace α] (μ : Measure α)
    (s : Finset ι) (f : ι → α → ℝ≥0∞) (hf : ∀ i ∈ s, Measurable (f i)) :
    (∫⁻ a, ∑ i ∈ s, f i a ∂μ) = ∑ i ∈ s, ∫⁻ a, f i a ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp_rw [sum_insert hi]; rw [lintegral_add_left (hf i (mem_insert_self i s)),
      ih fun j hj ↦ hf j (mem_insert_of_mem hj)]
private noncomputable def stepRandMeasure (ν : Fin (K + 1) → Measure 𝒴)
    (q : Fin (K + 1) → Measure 𝒵) : Measure (StepRand K 𝒴 𝒵) :=
  (Measure.pi ν).prod (unifMeasure.prod (Measure.pi q))
private instance instIsProbabilityMeasureStepRandMeasure (ν : Fin (K + 1) → Measure 𝒴)
    (q : Fin (K + 1) → Measure 𝒵) [∀ x, IsProbabilityMeasure (ν x)]
    [∀ x, IsProbabilityMeasure (q x)] : IsProbabilityMeasure (stepRandMeasure ν q) := by
  unfold stepRandMeasure; infer_instance
private lemma map_mkStepCoord_stepRandMeasure (ν : Fin (K + 1) → Measure 𝒴)
    (q : Fin (K + 1) → Measure 𝒵) [∀ x, IsProbabilityMeasure (ν x)]
    [∀ x, IsProbabilityMeasure (q x)] (μ : Measure (Fin (K + 1))) [IsProbabilityMeasure μ] :
    (stepRandMeasure ν q).map (mkStepCoord μ) = μ ⊗ₘ obsKernel ν q := by
  ext A hA; let f : StepRand K 𝒴 𝒵 → ℝ≥0∞ := (mkStepCoord μ ⁻¹' A).indicator 1
  have hf : Measurable f := measurable_one.indicator ((measurable_mkStepCoord μ) hA)
  rw [Measure.map_apply (measurable_mkStepCoord μ) hA, Measure.compProd_apply hA,
    ← lintegral_indicator_one ((measurable_mkStepCoord μ) hA)]
  change ∫⁻ v, f v ∂((Measure.pi ν).prod (unifMeasure.prod (Measure.pi q))) = _
  rw [lintegral_prod f hf.aemeasurable]
  simp_rw [show ∀ yv, (∫⁻ uz, f (yv, uz) ∂unifMeasure.prod (Measure.pi q)) =
    ∫⁻ u, ∫⁻ zv, f (yv, u, zv) ∂Measure.pi q ∂unifMeasure from fun _ ↦
      lintegral_prod _ (hf.comp (measurable_const.prodMk measurable_id)).aemeasurable]
  rw [lintegral_lintegral_swap]
  · have hinner (u : ℝ) : (∫⁻ yv, ∫⁻ zv, f (yv, u, zv) ∂Measure.pi q ∂Measure.pi ν) =
        obsKernel ν q (sampleFin μ u) (Prod.mk (sampleFin μ u) ⁻¹' A) := by
      let x := sampleFin μ u
      have hpair : Measurable fun p : (Fin (K + 1) → 𝒴) × (Fin (K + 1) → 𝒵) ↦ (p.1 x, p.2 x) :=
        ((measurable_pi_apply x).comp measurable_fst).prodMk
          ((measurable_pi_apply x).comp measurable_snd)
      have hsec : MeasurableSet (Prod.mk x ⁻¹' A) := (measurable_const.prodMk measurable_id) hA
      have hmap_yz : ((Measure.pi ν).prod (Measure.pi q)).map
          (fun p : (Fin (K + 1) → 𝒴) × (Fin (K + 1) → 𝒵) ↦ (p.1 x, p.2 x)) = obsKernel ν q x := by
        change ((Measure.pi ν).prod (Measure.pi q)).map (Prod.map (eval x) (eval x)) =
          (ν x).prod (q x)
        rw [← Measure.map_prod_map _ _ (measurable_pi_apply x) (measurable_pi_apply x),
          (measurePreserving_eval ν x).map_eq, (measurePreserving_eval q x).map_eq]
      rw [← lintegral_prod (fun p : (Fin (K + 1) → 𝒴) × (Fin (K + 1) → 𝒵) ↦ f (p.1, u, p.2))
        (hf.comp (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))).aemeasurable,
        show (fun p : (Fin (K + 1) → 𝒴) × (Fin (K + 1) → 𝒵) ↦ f (p.1, u, p.2)) =
          ((fun p ↦ (p.1 x, p.2 x)) ⁻¹' (Prod.mk x ⁻¹' A)).indicator 1 by
          ext p; by_cases hp : (x, p.1 x, p.2 x) ∈ A <;> simp [f, mkStepCoord, x, hp],
        lintegral_indicator_one (hpair hsec), ← Measure.map_apply hpair hsec, hmap_yz]
    simp_rw [hinner]
    rw [← lintegral_map (Kernel.measurable_kernel_prodMk_left hA) (measurable_sampleFin μ),
      map_sampleFin_unifMeasure]
  · exact (hf.comp ((measurable_fst.comp measurable_fst).prodMk
      ((measurable_snd.comp measurable_fst).prodMk measurable_snd))).aemeasurable
      |>.lintegral_prod_right'
private lemma stepKernel_apply_eq_compProd (π : Policy K 𝒴 Dec) (ν : Fin (K + 1) → Measure 𝒴)
    (q : Fin (K + 1) → Measure 𝒵) [∀ x, IsProbabilityMeasure (ν x)]
    [∀ x, IsProbabilityMeasure (q x)] (n : ℕ) (h : Iic n → StepCoord K 𝒴 𝒵) :
    stepKernel π ν q n h = (π.effectiveCtrl n (alicePrefix n h)) ⊗ₘ obsKernel ν q := by
  ext s hs; rw [stepKernel_def, Kernel.compProd_apply hs, Measure.compProd_apply hs]; simp
private lemma map_prod_interleave {Ω₁ Ω₂ A₁ A₂ B₁ B₂ : Type*} [MeasurableSpace Ω₁]
    [MeasurableSpace Ω₂] [MeasurableSpace A₁] [MeasurableSpace A₂] [MeasurableSpace B₁]
    [MeasurableSpace B₂] {M₁ : Measure Ω₁} {M₂ : Measure Ω₂} [IsProbabilityMeasure M₂]
    {N₁ : Measure A₁} {N₂ : Measure A₂} {R₁ : Measure B₁} {R₂ : Measure B₂}
    [IsProbabilityMeasure N₁] [IsProbabilityMeasure N₂]
    [IsProbabilityMeasure R₁] [IsProbabilityMeasure R₂]
    {u₁ : Ω₁ → A₁} {v₁ : Ω₁ → B₁} {u₂ : Ω₂ → A₂} {v₂ : Ω₂ → B₂}
    (hu₁ : Measurable u₁) (hv₁ : Measurable v₁) (hu₂ : Measurable u₂) (hv₂ : Measurable v₂)
    (h₁ : M₁.map (fun x ↦ (u₁ x, v₁ x)) = N₁.prod R₁)
    (h₂ : M₂.map (fun y ↦ (u₂ y, v₂ y)) = N₂.prod R₂) :
    (M₁.prod M₂).map (fun p ↦ ((u₁ p.1, u₂ p.2), (v₁ p.1, v₂ p.2))) =
      (N₁.prod N₂).prod (R₁.prod R₂) := by
  have he := ((measurePreserving_prodAssoc N₁ N₂ (R₁.prod R₂)).symm.comp
    ((MeasurePreserving.id N₁).prod ((measurePreserving_prodAssoc N₂ R₁ R₂).comp
      (((Measure.measurePreserving_swap (μ := R₁) (ν := N₂)).prod (MeasurePreserving.id R₂)).comp
        (measurePreserving_prodAssoc R₁ N₂ R₂).symm)))).comp
    (measurePreserving_prodAssoc N₁ R₁ (N₂.prod R₂))
  exact (he.comp ⟨(hu₁.prodMk hv₁).prodMap (hu₂.prodMk hv₂), by
    rw [← Measure.map_prod_map M₁ M₂ (hu₁.prodMk hv₁) (hu₂.prodMk hv₂), h₁, h₂]⟩).map_eq
private lemma infinitePi_map_domRestrict_and_fin {ι β : Type*} [MeasurableSpace β]
    (P : ι → Measure β) [∀ i, IsProbabilityMeasure (P i)] {S : Set ι} {g : Fin (K + 1) → ι}
    (hg : Injective g) (hdisj : Disjoint S (Set.range g)) :
    (Measure.infinitePi P).map (fun x : ι → β ↦ (S.domRestrict x, fun k ↦ x (g k))) =
      ((Measure.infinitePi P).map S.domRestrict).prod (Measure.pi fun k ↦ P (g k)) := by
  have h := TauCeti.Probability.infinitePi_map_pair_comp P hg (e := (Subtype.val : S → ι))
    (by rwa [Subtype.range_coe]); rwa [Measure.infinitePi_eq_pi (ι := Fin (K + 1))] at h
private lemma infinitePi_map_domRestrict_and_eval {ι β : Type*} [MeasurableSpace β]
    (P : ι → Measure β) [∀ i, IsProbabilityMeasure (P i)] {S : Set ι} {i₀ : ι} (hi₀ : i₀ ∉ S) :
    (Measure.infinitePi P).map (fun x : ι → β ↦ (S.domRestrict x, x i₀)) =
      ((Measure.infinitePi P).map S.domRestrict).prod (P i₀) := by
  have hind : IndepFun (S.domRestrict : (ι → β) → _) (fun x ↦ x i₀) (Measure.infinitePi P) :=
    (TauCeti.Probability.indepFun_domRestrict_infinitePi P
      (Set.disjoint_singleton_right.mpr hi₀)).comp measurable_id
      (measurable_pi_apply (⟨i₀, Set.mem_singleton i₀⟩ : ({i₀} : Set ι)))
  rw [hind.map_prod_eq_prod_map_map (Set.measurable_restrict S).aemeasurable
    (measurable_pi_apply i₀).aemeasurable, Measure.infinitePi_map_eval]
private lemma map_past_and_step (ν : Fin (K + 1) → Measure 𝒴) (q : Fin (K + 1) → Measure 𝒵)
    [∀ x, IsProbabilityMeasure (ν x)] [∀ x, IsProbabilityMeasure (q x)]
    {S₁ : Set (Fin (K + 1) × ℕ)} {S₂ : Set ℕ} {S₃ : Set (ℕ × Fin (K + 1))}
    {idx : Fin (K + 1) → ℕ} {k : ℕ} (h₁ : ∀ x, (x, idx x) ∉ S₁) (h₂ : k ∉ S₂)
    (h₃ : ∀ x, (k, x) ∉ S₃) :
    (rewardTableMeasure ν q).map (fun w ↦
      ((S₁.domRestrict w.1, S₂.domRestrict w.2.1, S₃.domRestrict w.2.2), projStepAt idx k w)) =
      ((rewardTableMeasure ν q).map fun w ↦
        (S₁.domRestrict w.1, S₂.domRestrict w.2.1, S₃.domRestrict w.2.2)).prod
        (stepRandMeasure ν q) := by
  let μ₁ := Measure.infinitePi (fun p : Fin (K + 1) × ℕ ↦ ν p.1)
  let μ₂ := Measure.infinitePi (fun _ : ℕ ↦ unifMeasure)
  let μ₃ := Measure.infinitePi (fun p : ℕ × Fin (K + 1) ↦ q p.2)
  have hf1 := infinitePi_map_domRestrict_and_fin (fun p : Fin (K + 1) × ℕ ↦ ν p.1) (S := S₁)
    (g := fun x ↦ (x, idx x)) (fun _ _ h ↦ congrArg Prod.fst h)
    (Set.disjoint_left.mpr (by rintro _ ha ⟨x, rfl⟩; exact h₁ x ha))
  have hf2 := infinitePi_map_domRestrict_and_eval (fun _ : ℕ ↦ unifMeasure) (S := S₂) h₂
  have hf3 := infinitePi_map_domRestrict_and_fin (fun p : ℕ × Fin (K + 1) ↦ q p.2) (S := S₃)
    (g := fun x ↦ (k, x)) (fun _ _ h ↦ congrArg Prod.snd h)
    (Set.disjoint_left.mpr (by rintro _ ha ⟨x, rfl⟩; exact h₃ x ha))
  have hf23 := map_prod_interleave (Set.measurable_restrict S₂) (measurable_pi_apply k)
    (Set.measurable_restrict S₃) (Measurable.of_eval fun x ↦ measurable_pi_apply (k, x)) hf2 hf3
  have hf123 := map_prod_interleave (Set.measurable_restrict S₁)
    (Measurable.of_eval fun x ↦ measurable_pi_apply (x, idx x))
    ((Set.measurable_restrict S₂).prodMap (Set.measurable_restrict S₃))
    ((measurable_pi_apply k).prodMap (Measurable.of_eval fun x ↦ measurable_pi_apply (k, x)))
    hf1 hf23
  have hpast : (rewardTableMeasure ν q).map (fun w ↦
      (S₁.domRestrict w.1, S₂.domRestrict w.2.1, S₃.domRestrict w.2.2)) =
      (μ₁.map S₁.domRestrict).prod ((μ₂.map S₂.domRestrict).prod (μ₃.map S₃.domRestrict)) := by
    rw [rewardTableMeasure_def]; change (μ₁.prod (μ₂.prod μ₃)).map
      (Prod.map S₁.domRestrict (Prod.map S₂.domRestrict S₃.domRestrict)) = _
    rw [← Measure.map_prod_map _ _ (Set.measurable_restrict S₁)
        ((Set.measurable_restrict S₂).prodMap (Set.measurable_restrict S₃)),
      ← Measure.map_prod_map _ _ (Set.measurable_restrict S₂) (Set.measurable_restrict S₃)]
  rw [hpast, rewardTableMeasure_def, stepRandMeasure]; exact hf123
private lemma simPrefix_congr (π : Policy K 𝒴 Dec) : ∀ (m : ℕ) (w w' : RewardTable K 𝒴 𝒵),
      (∀ k ≤ m, w.2.1 k = w'.2.1 k) → (∀ k ≤ m, ∀ x, w.2.2 (k, x) = w'.2.2 (k, x)) →
      (∀ x, ∀ j < histPulls x m (alicePrefix m (simPrefix π m w)), w.1 (x, j) = w'.1 (x, j)) →
      simPrefix π m w = simPrefix π m w'
  | 0, w, w', hu, hz, hy => by
    funext i; let x₀ := sampleFin π.initCtrl (w.2.1 0)
    have hx₀ : sampleFin π.initCtrl (w'.2.1 0) = x₀ :=
      congrArg (sampleFin π.initCtrl) (hu 0 le_rfl).symm
    have hp0 : 0 < histPulls x₀ 0 (alicePrefix 0 (simPrefix π 0 w)) := by
      rw [histPulls_def, alicePrefix_def]
      exact lt_of_lt_of_le zero_lt_one ((single_le_sum (fun _ _ ↦ Nat.zero_le _)
        (mem_univ (⟨0, mem_Iic.mpr le_rfl⟩ : Iic 0))).trans' (by simp [x₀]))
    rw [simPrefix_zero, simPrefix_zero, hx₀]
    change (x₀, w.1 (x₀, 0), w.2.2 (0, x₀)) = (x₀, w'.1 (x₀, 0), w'.2.2 (0, x₀))
    rw [hy x₀ 0 hp0, hz 0 le_rfl x₀]
  | m + 1, w, w', hu, hz, hy => by
    let x := sampleFin (π.effectiveCtrl m (alicePrefix m (simPrefix π m w))) (w.2.1 (m + 1))
    have hpulls (y : Fin (K + 1)) :
        histPulls y (m + 1) (alicePrefix (m + 1) (simPrefix π (m + 1) w)) =
          histPulls y m (alicePrefix m (simPrefix π m w)) + (if x = y then 1 else 0) := by
      rw [simPrefix_succ]; exact histPulls_alicePrefix_prefixStepEquiv y m (simPrefix π m w) _
    have hm_eq := simPrefix_congr π m w w' (fun k hk ↦ hu k (hk.trans (Nat.le_succ m)))
      (fun k hk y ↦ hz k (hk.trans (Nat.le_succ m)) y)
      (fun y j hj ↦ hy y j (lt_of_lt_of_le hj (by rw [hpulls y]; exact Nat.le_add_right _ _)))
    have hx_eq : sampleFin (π.effectiveCtrl m (alicePrefix m (simPrefix π m w')))
        (w'.2.1 (m + 1)) = x := by dsimp [x]; rw [hm_eq, hu (m + 1) le_rfl]
    have hj_lt : histPulls x m (alicePrefix m (simPrefix π m w)) <
        histPulls x (m + 1) (alicePrefix (m + 1) (simPrefix π (m + 1) w)) := by rw [hpulls x]; simp
    rw [simPrefix_succ, simPrefix_succ]; dsimp only; rw [hx_eq, ← hm_eq]
    change prefixStepEquiv m (StepCoord K 𝒴 𝒵) (simPrefix π m w,
        (x, w.1 (x, histPulls x m (alicePrefix m (simPrefix π m w))), w.2.2 (m + 1, x))) =
      prefixStepEquiv m (StepCoord K 𝒴 𝒵) (simPrefix π m w,
        (x, w'.1 (x, histPulls x m (alicePrefix m (simPrefix π m w))), w'.2.2 (m + 1, x)))
    rw [hy x _ hj_lt, hz (m + 1) le_rfl x]

/-- Finite-horizon pushforward law identity for `simPrefix π n`. -/
theorem map_simPrefix_rewardTableMeasure (π : Policy K 𝒴 Dec) (ν : Fin (K + 1) → Measure 𝒴)
    (q : Fin (K + 1) → Measure 𝒵) [∀ x, IsProbabilityMeasure (ν x)]
    [∀ x, IsProbabilityMeasure (q x)] (n : ℕ) :
    (rewardTableMeasure ν q).map (simPrefix π n) = (trajLaw π ν q).map (frestrictLe n) := by
  classical
  obtain ⟨y_def⟩ := nonempty_of_isProbabilityMeasure (ν 0)
  obtain ⟨z_def⟩ := nonempty_of_isProbabilityMeasure (q 0)
  induction n with
  | zero =>
    have hp0_m := measurable_projStepAt (K := K) (𝒴 := 𝒴) (𝒵 := 𝒵) (fun _ ↦ 0) 0
    have hmap0 : (rewardTableMeasure ν q).map (projStepAt (fun _ ↦ 0) 0) = stepRandMeasure ν q := by
      have h0 := congrArg (Measure.map Prod.snd) (map_past_and_step ν q
        (S₁ := ∅) (S₂ := ∅) (S₃ := ∅) (idx := fun _ ↦ 0) (k := 0)
        (fun _ ↦ Set.notMem_empty _) (Set.notMem_empty _) (fun _ ↦ Set.notMem_empty _))
      have hem : Measurable fun w : RewardTable K 𝒴 𝒵 ↦
          ((∅ : Set _).domRestrict w.1, (∅ : Set ℕ).domRestrict w.2.1,
            (∅ : Set _).domRestrict w.2.2) :=
        ((Set.measurable_restrict _).comp measurable_fst).prodMk
          (((Set.measurable_restrict _).comp (measurable_fst.comp measurable_snd)).prodMk
            ((Set.measurable_restrict _).comp (measurable_snd.comp measurable_snd)))
      rwa [Measure.map_map measurable_snd (hem.prodMk hp0_m), Measure.map_snd_prod,
        measure_univ, one_smul] at h0
    rw [trajLaw_map_frestrictLe_zero, show simPrefix (𝒵 := 𝒵) π 0 =
        (MeasurableEquiv.piUnique (fun _ : Iic 0 ↦ StepCoord K 𝒴 𝒵)).symm ∘
          mkStepCoord π.initCtrl ∘ projStepAt (fun _ ↦ 0) 0 by funext w i; rw [simPrefix_zero]; rfl,
      ← Measure.map_map (MeasurableEquiv.piUnique _).symm.measurable
        ((measurable_mkStepCoord π.initCtrl).comp hp0_m),
      ← Measure.map_map (measurable_mkStepCoord π.initCtrl) hp0_m,
      hmap0, map_mkStepCoord_stepRandMeasure, initStepMeasure_def]
  | succ m ih =>
    have hnext_m := measurable_simNextStep_of_prefix π (measurable_simPrefix (𝒵 := 𝒵) π m)
    have hpair_law : (rewardTableMeasure ν q).map (fun w ↦ (simPrefix π m w, simNextStep π m w)) =
        ((rewardTableMeasure ν q).map (simPrefix π m)) ⊗ₘ stepKernel π ν q m := by
      ext E hE; let Idx := Fin (K + 1) → Fin (m + 2)
      let F (c : Idx) : Set (Iic m → StepCoord K 𝒴 𝒵) :=
        {h | ∀ x, histPulls x m (alicePrefix m h) = (c x).1}
      have hF_m (c) : MeasurableSet (F c) := by
        rw [show F c = ⋂ x, (fun h ↦ histPulls x m (alicePrefix m h)) ⁻¹' {(c x).1} by
          ext h; simp [F]]; exact MeasurableSet.iInter fun x ↦
          ((measurable_histPulls x m).comp (measurable_alicePrefix m)) (measurableSet_singleton _)
      have hF_disj : Set.PairwiseDisjoint (↑(univ : Finset Idx)) F := fun _ _ _ _ hne ↦
        Set.disjoint_left.mpr fun _ hc₁ hc₂ ↦
          hne (funext fun x ↦ Fin.ext ((hc₁ x).symm.trans (hc₂ x)))
      have hF_cov (h : Iic m → StepCoord K 𝒴 𝒵) : ∃ c, h ∈ F c :=
        ⟨fun x ↦ ⟨histPulls x m (alicePrefix m h), histPulls_lt_succ_succ x m _⟩, fun _ ↦ rfl⟩
      let pairMap (w : RewardTable K 𝒴 𝒵) := (simPrefix π m w, simNextStep π m w)
      have hpair_m : Measurable pairMap := (measurable_simPrefix π m).prodMk hnext_m
      let G (c : Idx) := {w | simPrefix π m w ∈ F c ∧ pairMap w ∈ E}
      have hG_m (c) : MeasurableSet (G c) :=
        ((measurable_simPrefix π m) (hF_m c)).inter (hpair_m hE)
      have hG_disj : Set.PairwiseDisjoint (↑(univ : Finset Idx)) G := fun _ hc₁ _ hc₂ hne ↦
        Set.disjoint_left.mpr fun _ hw₁ hw₂ ↦ Set.disjoint_left.mp (hF_disj hc₁ hc₂ hne) hw₁.1 hw₂.1
      have hG_un : (⋃ c ∈ (univ : Finset Idx), G c) = pairMap ⁻¹' E := by
        ext w; simp only [Set.mem_iUnion, mem_univ, Set.mem_preimage, Set.mem_ofPred_eq, G,
          exists_true_left]
        exact ⟨fun ⟨_, _, hw⟩ ↦ hw, fun hw ↦ let ⟨c, hc⟩ := hF_cov (simPrefix π m w); ⟨c, hc, hw⟩⟩
      have hGc_eq (c : Idx) : rewardTableMeasure ν q (G c) =
          ∫⁻ h, (F c).indicator (fun h' ↦ stepKernel π ν q m h' (Prod.mk h' ⁻¹' E)) h
            ∂(rewardTableMeasure ν q).map (simPrefix π m) := by
        let S₁ : Set (Fin (K + 1) × ℕ) := {p | p.2 < (c p.1).1}
        let S₂ : Set ℕ := Set.Iic m; let S₃ : Set (ℕ × Fin (K + 1)) := {p | p.1 ≤ m}
        let projPast (w : RewardTable K 𝒴 𝒵) : (S₁ → 𝒴) × (S₂ → ℝ) × (S₃ → 𝒵) :=
          (S₁.domRestrict w.1, S₂.domRestrict w.2.1, S₃.domRestrict w.2.2)
        have hpP_m : Measurable projPast :=
          ((Set.measurable_restrict S₁).comp measurable_fst).prodMk
            (((Set.measurable_restrict S₂).comp (measurable_fst.comp measurable_snd)).prodMk
              ((Set.measurable_restrict S₃).comp (measurable_snd.comp measurable_snd)))
        let projStep := projStepAt (𝒴 := 𝒴) (𝒵 := 𝒵) (fun x ↦ (c x).1) (m + 1)
        have hpS_m : Measurable projStep := measurable_projStepAt _ _
        let extPast (u : (S₁ → 𝒴) × (S₂ → ℝ) × (S₃ → 𝒵)) : RewardTable K 𝒴 𝒵 :=
          (fun p ↦ if hp : p ∈ S₁ then u.1 ⟨p, hp⟩ else y_def,
           fun k ↦ if hk : k ∈ S₂ then u.2.1 ⟨k, hk⟩ else 0,
           fun p ↦ if hp : p ∈ S₃ then u.2.2 ⟨p, hp⟩ else z_def)
        have hext_m : Measurable extPast := by
          refine (Measurable.of_eval fun p ↦ ?_).prodMk
            ((Measurable.of_eval fun k ↦ ?_).prodMk (Measurable.of_eval fun p ↦ ?_))
          · by_cases hp : p ∈ S₁ <;> simp only [hp, ↓reduceDIte]
            exacts [(measurable_pi_apply (⟨p, hp⟩ : S₁)).comp measurable_fst, measurable_const]
          · by_cases hk : k ∈ S₂ <;> simp only [hk, ↓reduceDIte]
            exacts [(measurable_pi_apply (⟨k, hk⟩ : S₂)).comp
              (measurable_fst.comp measurable_snd), measurable_const]
          · by_cases hp : p ∈ S₃ <;> simp only [hp, ↓reduceDIte]
            exacts [(measurable_pi_apply (⟨p, hp⟩ : S₃)).comp
              (measurable_snd.comp measurable_snd), measurable_const]
        let recon := fun u ↦ simPrefix π m (extPast u)
        have hrec_m : Measurable recon := (measurable_simPrefix π m).comp hext_m
        have hcg {a b : RewardTable K 𝒴 𝒵} (ha : simPrefix π m a ∈ F c)
            (hab : projPast a = projPast b) : simPrefix π m a = simPrefix π m b :=
          simPrefix_congr π m a b (fun k hk ↦ congrFun (congrArg (·.2.1) hab) ⟨k, hk⟩)
            (fun k hk x ↦ congrFun (congrArg (·.2.2) hab) ⟨(k, x), hk⟩)
            fun x j hj ↦ congrFun (congrArg Prod.fst hab) ⟨(x, j), by simpa [S₁, ha x] using hj⟩
        have hpP_ext (w) : projPast (extPast (projPast w)) = projPast w := by
          ext <;> simp [projPast, extPast]
        have hrecon_eq (w : RewardTable K 𝒴 𝒵) :
            (simPrefix π m w ∈ F c ↔ recon (projPast w) ∈ F c) ∧
              (simPrefix π m w ∈ F c → simPrefix π m w = recon (projPast w)) :=
          ⟨⟨fun hw ↦ by dsimp only [recon]; rwa [← hcg hw (hpP_ext w).symm],
            fun hu ↦ by dsimp only [recon] at hu; rwa [← hcg hu (hpP_ext w)]⟩,
            fun hw ↦ hcg hw (hpP_ext w).symm⟩
        have hsplit_law : (rewardTableMeasure ν q).map (fun w ↦ (projPast w, projStep w)) =
            ((rewardTableMeasure ν q).map projPast).prod (stepRandMeasure ν q) :=
          map_past_and_step ν q (fun x ↦ Nat.lt_irrefl (c x).1) (by simp [S₂])
            fun _ ↦ Nat.not_succ_le_self m
        let Ec : Set (((S₁ → 𝒴) × (S₂ → ℝ) × (S₃ → 𝒵)) × StepRand K 𝒴 𝒵) :=
          {uv | recon uv.1 ∈ F c ∧
            (recon uv.1, mkStepCoord (π.effectiveCtrl m (alicePrefix m (recon uv.1))) uv.2) ∈ E}
        have hEc_meas : MeasurableSet Ec := ((hrec_m.comp measurable_fst) (hF_m c)).inter
          (((hrec_m.comp measurable_fst).prodMk
            ((measurable_mkStepCoord_kernel (𝒴 := 𝒴) (𝒵 := 𝒵) (π.effectiveCtrl m)).comp
              (((measurable_alicePrefix m).comp (hrec_m.comp measurable_fst)).prodMk
                measurable_snd))) hE)
        have hG_pre : G c = (fun w ↦ (projPast w, projStep w)) ⁻¹' Ec := by
          ext w; obtain ⟨hiff, heq_on⟩ := hrecon_eq w
          have hpair_on (hwF : simPrefix π m w ∈ F c) : pairMap w = (recon (projPast w),
              mkStepCoord (π.effectiveCtrl m (alicePrefix m (recon (projPast w))))
                (projStep w)) := Prod.ext (heq_on hwF) (by
            dsimp [pairMap, simNextStep, mkStepCoord, projStep, projStepAt]
            rw [← heq_on hwF, hwF _])
          simp only [G, Ec, Set.mem_ofPred_eq, Set.mem_preimage]
          exact ⟨fun ⟨hwF, hwE⟩ ↦ ⟨hiff.mp hwF, hpair_on hwF ▸ hwE⟩,
            fun ⟨huF, huE⟩ ↦ ⟨hiff.mpr huF, (hpair_on (hiff.mpr huF)).symm ▸ huE⟩⟩
        rw [hG_pre, ← Measure.map_apply (hpP_m.prodMk hpS_m) hEc_meas,
          hsplit_law, Measure.prod_apply hEc_meas]
        have hslice (u : (S₁ → 𝒴) × (S₂ → ℝ) × (S₃ → 𝒵)) :
            stepRandMeasure ν q (Prod.mk u ⁻¹' Ec) =
              (F c).indicator (fun h' ↦ stepKernel π ν q m h' (Prod.mk h' ⁻¹' E)) (recon u) := by
          by_cases hu : recon u ∈ F c
          · have hsec_E : MeasurableSet (Prod.mk (recon u) ⁻¹' E) :=
              ((measurable_const : Measurable fun _ : StepCoord K 𝒴 𝒵 ↦ recon u).prodMk
                measurable_id) hE
            rw [Set.indicator_of_mem hu, show Prod.mk u ⁻¹' Ec =
                mkStepCoord (π.effectiveCtrl m (alicePrefix m (recon u))) ⁻¹'
                  (Prod.mk (recon u) ⁻¹' E) by ext v; simp [Ec, hu],
              ← Measure.map_apply (measurable_mkStepCoord _) hsec_E,
              map_mkStepCoord_stepRandMeasure, stepKernel_apply_eq_compProd]
          · rw [Set.indicator_of_notMem hu, show Prod.mk u ⁻¹' Ec = ∅ by ext v; simp [Ec, hu],
              measure_empty]
        simp_rw [hslice]
        let φ := (F c).indicator fun h' ↦ stepKernel π ν q m h' (Prod.mk h' ⁻¹' E)
        have hφ_m : Measurable φ := (Kernel.measurable_kernel_prodMk_left hE).indicator (hF_m c)
        change (∫⁻ u, (φ ∘ recon) u ∂(rewardTableMeasure ν q).map projPast) =
          ∫⁻ h, φ h ∂(rewardTableMeasure ν q).map (simPrefix π m)
        rw [lintegral_map (hφ_m.comp hrec_m) hpP_m, lintegral_map hφ_m (measurable_simPrefix π m)]
        refine lintegral_congr fun w ↦ ?_; obtain ⟨hiff, heq_on⟩ := hrecon_eq w
        by_cases hwF : simPrefix π m w ∈ F c
        · rw [comp_apply, ← heq_on hwF]
        · dsimp [φ]; rw [Set.indicator_of_notMem fun hu ↦ hwF (hiff.mpr hu),
            Set.indicator_of_notMem hwF]
      rw [Measure.map_apply hpair_m hE, ← hG_un, measure_biUnion_finset hG_disj fun c _ ↦ hG_m c]
      simp_rw [hGc_eq]; rw [← lintegral_finset_sum_meas _ _ _ fun c _ ↦
        (Kernel.measurable_kernel_prodMk_left hE).indicator (hF_m c), Measure.compProd_apply hE]
      refine lintegral_congr fun h ↦ ?_; obtain ⟨c₀, hc₀⟩ := hF_cov h
      rw [sum_eq_single c₀ (fun c _ hne ↦ Set.indicator_of_notMem (fun hc ↦
        Set.disjoint_left.mp (hF_disj (mem_univ c₀) (mem_univ c) hne.symm) hc₀ hc) _)
        (fun hc₀_mem ↦ absurd (mem_univ c₀) hc₀_mem)]; exact Set.indicator_of_mem hc₀ _
    rw [show simPrefix (𝒵 := 𝒵) π (m + 1) =
        prefixStepEquiv m (StepCoord K 𝒴 𝒵) ∘ fun w ↦ (simPrefix π m w, simNextStep π m w) by
        funext w; rw [simPrefix_succ]; rfl,
      ← Measure.map_map (prefixStepEquiv m _).measurable
        ((measurable_simPrefix π m).prodMk hnext_m),
      hpair_law, ih, trajLaw_map_frestrictLe_succ]

/-- Simulated trajectory `simTraj π` under `rewardTableMeasure ν q` has law `trajLaw π ν q`. -/
theorem map_simTraj_rewardTableMeasure (π : Policy K 𝒴 Dec) (ν : Fin (K + 1) → Measure 𝒴)
    (q : Fin (K + 1) → Measure 𝒵) [∀ x, IsProbabilityMeasure (ν x)]
    [∀ x, IsProbabilityMeasure (q x)] :
    (rewardTableMeasure ν q).map (simTraj π) = trajLaw π ν q := by
  have : IsProbabilityMeasure ((rewardTableMeasure ν q).map (simTraj π)) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_simTraj π).aemeasurable).mpr inferInstance
  rw [← klDiv_eq_zero_iff, klDiv_eq_iSup_map_frestrictLe]
  refine ENNReal.iSup_eq_zero.mpr fun n ↦ ?_
  rw [Measure.map_map (measurable_frestrictLe n) (measurable_simTraj π),
    show frestrictLe n ∘ simTraj π = simPrefix π n from funext (frestrictLe_simTraj π n),
    map_simPrefix_rewardTableMeasure, klDiv_self]

private lemma simTraj_obs_eq (π : Policy K 𝒴 Dec) (ω_tab : RewardTable K 𝒴 𝒵) (m : ℕ) :
    (simTraj π ω_tab m).2.1 =
      ω_tab.1 ((simTraj π ω_tab m).1, armCount (simTraj π ω_tab m).1 m (simTraj π ω_tab)) := by
  cases m with
  | zero => simp [simTraj_def, armCount_def]
  | succ r =>
    rw [simTraj_def, simPrefix_succ]; dsimp only
    rw [prefixStepEquiv_apply_last]; dsimp only
    rw [← frestrictLe_simTraj π r ω_tab, ← aliceHist_def, histPulls_aliceHist]

omit [MeasurableSpace 𝒴] in
/-- For every table `ω_tab`, arm `x`, and horizon `t`, the cumulative reward observed on arm `x` up
to round `t` equals the sum of the first `armCount x t (simTraj π ω_tab)` entries of `ω_tab.1`. -/
theorem sum_simTraj_obs_eq_sum_table (π : Policy K ℝ Dec) (ω_tab : RewardTable K ℝ 𝒵)
    (x : Fin (K + 1)) (t : ℕ) :
    (∑ i ∈ range t, if (simTraj π ω_tab i).1 = x then (simTraj π ω_tab i).2.1 else 0) =
      ∑ k ∈ range (armCount x t (simTraj π ω_tab)), ω_tab.1 (x, k) := by
  induction t with
  | zero => simp [armCount_def]
  | succ m ih =>
    have hcnt : armCount x (m + 1) (simTraj π ω_tab) =
        armCount x m (simTraj π ω_tab) + (if (simTraj π ω_tab m).1 = x then 1 else 0) := by
      rw [armCount_def, armCount_def, sum_range_succ]
    rw [sum_range_succ, ih, hcnt]; by_cases hx : (simTraj π ω_tab m).1 = x
    · simp only [hx, ↓reduceIte]; rw [sum_range_succ, simTraj_obs_eq, hx]
    · simp [hx]

end PushforwardAndEmpiricalSum

section GaussianBanditConfidence

/-- Guarded logarithmic confidence penalty `g(m) = log(m^2 + m)` for `m ≥ 1` and `0` at `m = 0`. -/
noncomputable def banditLogTerm (m : ℕ) : ℝ :=
  if m = 0 then 0 else Real.log ((m : ℝ) ^ 2 + (m : ℝ))
lemma banditLogTerm_def (m : ℕ) :
    banditLogTerm m = if m = 0 then 0 else Real.log ((m : ℝ) ^ 2 + (m : ℝ)) := by rfl
@[simp] lemma banditLogTerm_zero : banditLogTerm 0 = 0 := by rfl
lemma banditLogTerm_of_ne_zero {m : ℕ} (hm : m ≠ 0) :
    banditLogTerm m = Real.log ((m : ℝ) ^ 2 + (m : ℝ)) := by
  rw [banditLogTerm_def, ite_eq_right_iff.mpr fun h ↦ absurd h hm]
lemma banditLogTerm_nonneg (m : ℕ) : 0 ≤ banditLogTerm m := by
  by_cases hm : m = 0; · simp [hm]
  rw [banditLogTerm_of_ne_zero hm]
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hm
  exact Real.log_nonneg (by nlinarith)
/-- `banditLogTerm` is monotone on `ℕ`. -/
theorem banditLogTerm_monotone : Monotone banditLogTerm := fun a b hab ↦ by
  by_cases ha : a = 0; · subst ha; simpa using banditLogTerm_nonneg b
  have hb : b ≠ 0 := Nat.ne_of_gt (lt_of_lt_of_le (Nat.pos_of_ne_zero ha) hab)
  rw [banditLogTerm_of_ne_zero ha, banditLogTerm_of_ne_zero hb]
  have ha1 : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero ha
  have habR : (a : ℝ) ≤ (b : ℝ) := Nat.cast_le.mpr hab
  exact Real.log_le_log (by nlinarith) (by nlinarith)
/-- Pathwise empirical mean of arm `x` over the first `t` rounds on trajectory `ω`. -/
noncomputable def trajEmpMean {K : ℕ} {𝒵 : Type*} (x : Fin (K + 1)) (t : ℕ)
    (ω : ℕ → StepCoord K ℝ 𝒵) : ℝ := if armCount x t ω = 0 then 0
  else (∑ i ∈ range t, if (ω i).1 = x then (ω i).2.1 else 0) / (armCount x t ω : ℝ)
lemma trajEmpMean_def {K : ℕ} {𝒵 : Type*} (x : Fin (K + 1)) (t : ℕ) (ω : ℕ → StepCoord K ℝ 𝒵) :
    trajEmpMean x t ω = if armCount x t ω = 0 then 0
      else (∑ i ∈ range t, if (ω i).1 = x then (ω i).2.1 else 0) / (armCount x t ω : ℝ) := by rfl
/-- Empirical mean of arm `x` on an Alice prefix history `h : Iic r → Fin (K + 1) × ℝ`. -/
noncomputable def histEmpMean {K : ℕ} (x : Fin (K + 1)) (r : ℕ)
    (h : Iic r → Fin (K + 1) × ℝ) : ℝ := if histPulls x r h = 0 then 0
  else (∑ i : Iic r, if (h i).1 = x then (h i).2 else 0) / (histPulls x r h : ℝ)
lemma histEmpMean_def {K : ℕ} (x : Fin (K + 1)) (r : ℕ) (h : Iic r → Fin (K + 1) × ℝ) :
    histEmpMean x r h = if histPulls x r h = 0 then 0
      else (∑ i : Iic r, if (h i).1 = x then (h i).2 else 0) / (histPulls x r h : ℝ) := by rfl
@[simp] lemma histEmpMean_aliceHist {K : ℕ} {𝒵 : Type*} (x : Fin (K + 1)) (r : ℕ)
    (ω : ℕ → StepCoord K ℝ 𝒵) : histEmpMean x r (aliceHist r ω) = trajEmpMean x (r + 1) ω := by
  rw [histEmpMean_def, trajEmpMean_def, histPulls_aliceHist x r ω]; split_ifs; · rfl
  congr 1; rw [aliceHist_def, alicePrefix_def]
  exact sum_Iic_eq_sum_range r fun m ↦ if (ω m).1 = x then (ω m).2.1 else 0
@[fun_prop] lemma measurable_histEmpMean {K : ℕ} (x : Fin (K + 1)) (r : ℕ) :
    Measurable (histEmpMean x r) := by
  rw [show histEmpMean x r = fun h : Iic r → Fin (K + 1) × ℝ ↦ if histPulls x r h = 0 then 0
    else (∑ i : Iic r, if (h i).1 = x then (h i).2 else 0) / (histPulls x r h : ℝ) from
    funext (histEmpMean_def x r)]
  refine Measurable.ite ((measurable_histPulls x r) (measurableSet_singleton 0)) measurable_const
    ((measurable_sum _ fun i _ ↦ ?_).div
      ((measurable_from_top : Measurable (Nat.cast : ℕ → ℝ)).comp (measurable_histPulls x r)))
  exact Measurable.ite ((measurable_fst.comp (measurable_pi_apply i)) (measurableSet_singleton x))
    (measurable_snd.comp (measurable_pi_apply i)) measurable_const
@[fun_prop] lemma measurable_activePulls {K : ℕ} {𝒴 𝒵 : Type*} [MeasurableSpace 𝒴]
    [MeasurableSpace 𝒵] (t : ℕ) : Measurable (activePulls (K := K) (𝒴 := 𝒴) (𝒵 := 𝒵) t) := by
  rw [show activePulls (K := K) (𝒴 := 𝒴) (𝒵 := 𝒵) t = fun ω ↦
    ∑ i ∈ range t, if (ω i).1 ≠ 0 then 1 else 0 from funext (activePulls_def t)]
  exact measurable_sum _ fun i _ ↦ Measurable.ite
    ((measurable_fst.comp (measurable_pi_apply i)) (measurableSet_singleton 0).compl)
    measurable_const measurable_const
@[fun_prop] lemma measurable_trajEmpMean {K : ℕ} {𝒵 : Type*} [MeasurableSpace 𝒵]
    (x : Fin (K + 1)) (t : ℕ) : Measurable (trajEmpMean (𝒵 := 𝒵) x t) := by
  rcases t with _ | r
  · rw [show trajEmpMean (𝒵 := 𝒵) x 0 = fun _ ↦ 0 by ext ω; simp [trajEmpMean_def, armCount_def]]
    exact measurable_const
  · rw [show trajEmpMean (𝒵 := 𝒵) x (r + 1) = histEmpMean x r ∘ aliceHist r from
      funext fun ω ↦ (histEmpMean_aliceHist x r ω).symm]
    exact (measurable_histEmpMean x r).comp (measurable_aliceHist r)
lemma activePulls_eq_sum_armCount_succ {K : ℕ} {𝒴 𝒵 : Type*} (t : ℕ)
    (ω : ℕ → StepCoord K 𝒴 𝒵) : activePulls t ω = ∑ x : Fin K, armCount x.succ t ω := by
  simp only [activePulls_def, armCount_def]; rw [sum_comm]; refine sum_congr rfl fun i _ ↦ ?_
  cases h : (ω i).1 using Fin.cases with
  | zero => simp [show ∀ x : Fin K, ¬ ((0 : Fin (K + 1)) = x.succ) from
      fun x ↦ (Fin.succ_ne_zero x).symm]
  | succ y => simp [Fin.succ_ne_zero, Fin.succ_inj]
private lemma sum_erase_zero_eq_sum_succ {K : ℕ} (f : Fin (K + 1) → ℝ) :
    (∑ x ∈ univ.erase (0 : Fin (K + 1)), f x) = ∑ x : Fin K, f x.succ := by
  have h1 := add_sum_erase (univ : Finset (Fin (K + 1))) f (mem_univ 0)
  rw [Fin.sum_univ_succ] at h1; linarith
/-- Under `trajLaw π V.armLaw q`, the probability that at some round `r + 1` the active empirical
KL sum reaches `K * banditLogTerm (activePulls (r + 1) ω) + bandThresholdInv K δ` is at most `δ`. -/
theorem trajLaw_exists_round_gaussian_kl_sum_ge_le {K : ℕ} {𝒵 Dec : Type*} [MeasurableSpace 𝒵]
    [MeasurableSpace Dec] (hK : 1 ≤ K) (π : Policy K ℝ Dec) (V : GaussianBandit K)
    (q : Fin (K + 1) → Measure 𝒵) [∀ x, IsProbabilityMeasure (q x)] {δ : ℝ} (hδ0 : 0 < δ)
    (hδ1 : δ ≤ 1) : (trajLaw π V.armLaw q).real
      {ω | ∃ r : ℕ, (K : ℝ) * banditLogTerm (activePulls (r + 1) ω) + bandThresholdInv K δ ≤
        ∑ x ∈ univ.erase (0 : Fin (K + 1)),
          (armCount x (r + 1) ω : ℝ) * (trajEmpMean x (r + 1) ω - V.mean x) ^ 2 / 2} ≤ δ := by
  let B (r : ℕ) : Set (ℕ → StepCoord K ℝ 𝒵) :=
    {ω | (K : ℝ) * banditLogTerm (activePulls (r + 1) ω) + bandThresholdInv K δ ≤
      ∑ x ∈ univ.erase (0 : Fin (K + 1)),
        (armCount x (r + 1) ω : ℝ) * (trajEmpMean x (r + 1) ω - V.mean x) ^ 2 / 2}
  let E_traj : Set (ℕ → StepCoord K ℝ 𝒵) := {ω | ∃ r, ω ∈ B r}
  have hE_traj : MeasurableSet E_traj := by
    rw [show E_traj = ⋃ r, B r by ext ω; simp [E_traj]]
    exact MeasurableSet.iUnion fun r ↦ measurableSet_le
      ((measurable_const.mul ((measurable_from_top : Measurable banditLogTerm).comp
        (measurable_activePulls (r + 1)))).add measurable_const) (measurable_sum _ fun x _ ↦
        ((((measurable_from_top : Measurable (Nat.cast : ℕ → ℝ)).comp
          (measurable_armCount x (r + 1))).mul
            (((measurable_trajEmpMean x (r + 1)).sub measurable_const).pow_const 2)).div_const 2))
  change (trajLaw π V.armLaw q).real E_traj ≤ δ
  rw [← map_simTraj_rewardTableMeasure π V.armLaw q,
    map_measureReal_apply (measurable_simTraj π) hE_traj]
  let P_cur : Measure (Fin (K + 1) → ℕ → ℝ) :=
    Measure.infinitePi fun y : Fin (K + 1) ↦ Measure.infinitePi fun _ : ℕ ↦ V.armLaw y
  let S_arm (x : Fin K) (seq : ℕ → ℝ) (n : ℕ) : ℝ := if n = 0 then 0
    else ((n : ℝ) / 2) * (((∑ k ∈ range n, seq k) / (n : ℝ)) - V.mean x.succ) ^ 2
  have hS_arm_m (x : Fin K) (n : ℕ) : Measurable fun seq : ℕ → ℝ ↦ S_arm x seq n := by
    dsimp [S_arm]; split_ifs; · exact measurable_const
    exact measurable_const.mul ((((measurable_sum _ fun k _ ↦ measurable_pi_apply k
      ).div_const _).sub measurable_const).pow_const 2)
  let S (x : Fin K) (n : ℕ) (v : Fin (K + 1) → ℕ → ℝ) : ℝ := S_arm x (v x.succ) n
  have hS_meas (x : Fin K) (n : ℕ) : Measurable (S x n) :=
    (hS_arm_m x n).comp (measurable_pi_apply x.succ)
  have hS_indep : iIndepFun (fun x v n ↦ S x n v) P_cur :=
    ((TauCeti.Probability.iIndepFun_eval_infinitePi
      (fun y : Fin (K + 1) ↦ Measure.infinitePi fun _ : ℕ ↦ V.armLaw y)).precomp
        (Fin.succ_injective K)).comp S_arm fun x ↦ Measurable.of_eval fun n ↦ hS_arm_m x n
  have hS_bound (x : Fin K) (δ' : ℝ) (hδ'0 : 0 < δ') (hδ'1 : δ' < 1) :
      P_cur.real {v | ∃ n : ℕ, banditLogTerm n + (-Real.log δ') ≤ S x n v} ≤ δ' := by
    let P_x : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ ↦ V.armLaw x.succ
    let A_x : Set (ℕ → ℝ) := {seq | ∃ n : ℕ, banditLogTerm n + (-Real.log δ') ≤ S_arm x seq n}
    have hAx_m : MeasurableSet A_x := by
      rw [show A_x = ⋃ n, {seq | banditLogTerm n + (-Real.log δ') ≤ S_arm x seq n} by
        ext seq; simp [A_x]]; exact MeasurableSet.iUnion fun n ↦
        measurableSet_le measurable_const (hS_arm_m x n)
    have hreal_eq : P_cur.real {v | ∃ n : ℕ, banditLogTerm n + (-Real.log δ') ≤ S x n v} =
        P_x.real A_x := by
      rw [show P_x = P_cur.map (fun v : Fin (K + 1) → ℕ → ℝ ↦ v x.succ) from
        (Measure.infinitePi_map_eval
          (fun y : Fin (K + 1) ↦ Measure.infinitePi fun _ : ℕ ↦ V.armLaw y) x.succ).symm,
        map_measureReal_apply (measurable_pi_apply x.succ) hAx_m]; rfl
    have hAx_eq : A_x = {seq : ℕ → ℝ | ∃ n : ℕ, 1 ≤ n ∧
        (-Real.log δ' + Real.log ((n : ℝ) * ((n : ℝ) + 1))) ≤
          ((n : ℝ) / 2) * (((∑ k ∈ range n, seq k) / (n : ℝ)) - V.mean x.succ) ^ 2} := by
      ext seq; simp only [A_x, Set.mem_ofPred_eq]
      have hpos (n : ℕ) (hn0 : n ≠ 0) : (banditLogTerm n + -Real.log δ' ≤ S_arm x seq n) ↔
          (-Real.log δ' + Real.log ((n : ℝ) * ((n : ℝ) + 1)) ≤
            ((n : ℝ) / 2) * (((∑ k ∈ range n, seq k) / (n : ℝ)) - V.mean x.succ) ^ 2) := by
        rw [banditLogTerm_of_ne_zero hn0, show (n : ℝ) ^ 2 + (n : ℝ) = (n : ℝ) * ((n : ℝ) + 1)
          by ring, add_comm]; simp [S_arm, hn0]
      refine ⟨fun ⟨n, hn⟩ ↦ ?_, fun ⟨n, hn1, hn⟩ ↦ ⟨n, (hpos n (Nat.ne_of_gt hn1)).mpr hn⟩⟩
      rcases eq_or_ne n 0 with rfl | hn0
      · simp only [banditLogTerm_zero, zero_add, S_arm, ↓reduceIte] at hn
        linarith [Real.log_neg hδ'0 hδ'1]
      · exact ⟨n, Nat.pos_of_ne_zero hn0, (hpos n hn0).mp hn⟩
    rw [hreal_eq, hAx_eq]
    exact gaussian_anytime_mean_bound (TauCeti.Probability.iIndepFun_eval_infinitePi _)
      (fun k ↦ (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ V.armLaw x.succ) k).hasLaw) hδ'0
  let E_c : Set (Fin (K + 1) → ℕ → ℝ) := {v | ∃ t : Fin K → ℕ,
    (K : ℝ) * banditLogTerm (∑ x, t x) + bandThresholdInv K δ ≤ ∑ x, S x (t x) v}
  have hEc_m : MeasurableSet E_c := by
    rw [show E_c = ⋃ t : Fin K → ℕ,
      {v | (K : ℝ) * banditLogTerm (∑ x, t x) + bandThresholdInv K δ ≤ ∑ x, S x (t x) v}
      by ext v; simp [E_c]]; exact MeasurableSet.iUnion fun t ↦
      measurableSet_le measurable_const (measurable_sum _ fun x _ ↦ hS_meas x (t x))
  let toCur (w : RewardTable K ℝ 𝒵) : Fin (K + 1) → ℕ → ℝ :=
    MeasurableEquiv.curry (Fin (K + 1)) ℕ ℝ w.1
  have htoC : Measurable toCur :=
    (MeasurableEquiv.curry (Fin (K + 1)) ℕ ℝ).measurable.comp measurable_fst
  have hmap_c : (rewardTableMeasure V.armLaw q).map toCur = P_cur := by
    have hfst : (rewardTableMeasure V.armLaw q).map Prod.fst =
        Measure.infinitePi (fun p : Fin (K + 1) × ℕ ↦ V.armLaw p.1) := by
      rw [rewardTableMeasure_def, Measure.map_fst_prod, measure_univ, one_smul]
    rw [show toCur = (MeasurableEquiv.curry (Fin (K + 1)) ℕ ℝ) ∘ Prod.fst from rfl,
      ← Measure.map_map (MeasurableEquiv.curry (Fin (K + 1)) ℕ ℝ).measurable measurable_fst, hfst]
    exact Measure.infinitePi_map_curry (fun y _ ↦ V.armLaw y)
  have hsub : simTraj π ⁻¹' E_traj ⊆ toCur ⁻¹' E_c := fun w ⟨r, hr⟩ ↦ by
    refine ⟨fun x ↦ armCount x.succ (r + 1) (simTraj π w), ?_⟩
    rw [← activePulls_eq_sum_armCount_succ (r + 1) (simTraj π w)]; refine hr.trans_eq ?_
    rw [sum_erase_zero_eq_sum_succ]; refine sum_congr rfl fun x _ ↦ ?_
    dsimp [S, S_arm, toCur]; by_cases hm : armCount x.succ (r + 1) (simTraj π w) = 0
    · simp [hm]
    · simp only [hm, ↓reduceIte, trajEmpMean_def, sum_simTraj_obs_eq_sum_table]
      simp_rw [show ∀ k, (MeasurableEquiv.curry (Fin (K + 1)) ℕ ℝ w.1) x.succ k =
        w.1 (x.succ, k) from fun _ ↦ rfl]; ring
  have hle_Ec : (rewardTableMeasure V.armLaw q).real (simTraj π ⁻¹' E_traj) ≤ P_cur.real E_c :=
    (measureReal_mono hsub).trans_eq (by rw [← hmap_c, map_measureReal_apply htoC hEc_m])
  have hsup := sup_sum_process_tail_le hK banditLogTerm_monotone hS_indep hS_meas hS_bound
    (le_bandThresholdInv K hδ0)
  exact hle_Ec.trans (hsup.trans_eq (by
    rw [mul_comm, ← bandThresholdFun_def, bandThresholdFun_bandThresholdInv hK hδ0 hδ1]))

end GaussianBanditConfidence

end Papers.arxiv_2311_12176
