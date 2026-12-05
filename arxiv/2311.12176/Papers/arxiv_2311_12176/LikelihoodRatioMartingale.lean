module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Meng-Che Chang, Matthieu R. Bloch, "Covert
   Online Decision Making: From Sequential Hypothesis Testing to Stochastic Bandits",
   arXiv:2311.12176 (v1), https://arxiv.org/abs/2311.12176. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2311_12176.BlochDivergence
public import Papers.arxiv_2311_12176.ModelConstraints
public import Papers.arxiv_2311_12176.SequentialDivergence

import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym

/-!
# Likelihood-Ratio Martingales, ML Estimator, and Stopping Change of Measure

Sequential log-likelihood ratio martingales, maximum-likelihood estimator measurability and
tail-concentration bounds (Lemma 1), and the stopped Wald-type change-of-measure inequality of
Sections 6–8 and Appendix A of Chang–Bloch (`arXiv:2311.12176v1`), under standard Lean axioms.

## Main declarations
* `Papers.«arxiv-2311.12176».stepLLR`, `Papers.«arxiv-2311.12176».pathLLR`,
  `Papers.«arxiv-2311.12176».mlScore`, `Papers.«arxiv-2311.12176».mlEst`,
  `Papers.«arxiv-2311.12176».exists_llr_bound_of_fintype`.
* `Papers.«arxiv-2311.12176».gatedStep_martingale_and_qv`,
  `Papers.«arxiv-2311.12176».gatedStep_freedman_ge_le`,
  `Papers.«arxiv-2311.12176».pathLLR_le_and_cumDrift_ge_prob_le`.
* `Papers.«arxiv-2311.12176».IsMLControlPolicy`,
  `Papers.«arxiv-2311.12176».lem1_mlWrong_tail_bound`,
  `Papers.«arxiv-2311.12176».lem1_mlWrong_tail_bound_of_actionProb_ge`,
  `Papers.«arxiv-2311.12176».lem1_mlWrong_tail_bound_of_mutual_drift`,
  `Papers.«arxiv-2311.12176».trajLaw_stopped_change_of_measure_le`.

## Source correspondence
* `\label{sec:prof_thm1}`: `stepLLR`, `pathLLR`, `mlEst`, `IsMLControlPolicy`.
* `\label{lem:1}`: `lem1_mlWrong_tail_bound`, `lem1_mlWrong_tail_bound_of_actionProb_ge`,
  `lem1_mlWrong_tail_bound_of_mutual_drift`.
* `\label{sec:prof_thm2}`: `trajLaw_stopped_change_of_measure_le`.
-/

@[expose] public section

open Filter Finset Function InformationTheory MeasurableSpace MeasureTheory Preorder
  ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2311_12176

variable {K : ℕ} {Θ 𝒴 𝒵 Dec : Type*} [MeasurableSpace 𝒴] [MeasurableSpace 𝒵] [MeasurableSpace Dec]

/-- One-step log-likelihood ratio `llr (ν θ x) (ν θ' x) y` on `Fin (K + 1) × 𝒴`. -/
noncomputable def stepLLR (ν : Θ → Fin (K + 1) → Measure 𝒴) (θ θ' : Θ)
    (s : Fin (K + 1) × 𝒴) : ℝ := llr (ν θ s.1) (ν θ' s.1) s.2
lemma stepLLR_def (ν : Θ → Fin (K + 1) → Measure 𝒴) (θ θ' : Θ) (s : Fin (K + 1) × 𝒴) :
    stepLLR ν θ θ' s = llr (ν θ s.1) (ν θ' s.1) s.2 := rfl

/-- Joint measurability on `Fin (K + 1) × 𝒴` from fiberwise measurability in each action `x`. -/
lemma measurable_fin_apply {α : Type*} [MeasurableSpace α]
    (f : Fin (K + 1) → 𝒴 → α) (hf : ∀ x, Measurable (f x)) :
    Measurable fun s : Fin (K + 1) × 𝒴 ↦ f s.1 s.2 := fun s hs ↦ by
  rw [show (fun p : Fin (K + 1) × 𝒴 ↦ f p.1 p.2) ⁻¹' s =
      ⋃ x : Fin (K + 1), ({x} : Set (Fin (K + 1))) ×ˢ (f x ⁻¹' s) from by ext ⟨x, y⟩; simp]
  exact MeasurableSet.iUnion fun x ↦ (measurableSet_singleton x).prod (hf x hs)

@[fun_prop] lemma measurable_stepLLR (ν : Θ → Fin (K + 1) → Measure 𝒴) (θ θ' : Θ) :
    Measurable (stepLLR ν θ θ') :=
  measurable_fin_apply (fun x ↦ llr (ν θ x) (ν θ' x)) fun _ ↦ measurable_llr _ _

/-- Cumulative log-likelihood ratio over prefix `Iic r`. -/
noncomputable def pathLLR (ν : Θ → Fin (K + 1) → Measure 𝒴) (θ θ' : Θ) (r : ℕ)
    (h : Iic r → Fin (K + 1) × 𝒴) : ℝ := ∑ i : Iic r, stepLLR ν θ θ' (h i)
lemma pathLLR_def (ν : Θ → Fin (K + 1) → Measure 𝒴) (θ θ' : Θ) (r : ℕ)
    (h : Iic r → Fin (K + 1) × 𝒴) : pathLLR ν θ θ' r h = ∑ i : Iic r, stepLLR ν θ θ' (h i) := rfl

@[fun_prop] lemma measurable_pathLLR (ν : Θ → Fin (K + 1) → Measure 𝒴) (θ θ' : Θ) (r : ℕ) :
    Measurable (pathLLR ν θ θ' r) :=
  Finset.measurable_sum _ fun i _ ↦ (measurable_stepLLR ν θ θ').comp (measurable_pi_apply i)

/-- Radon–Nikodym product likelihood score relative to `∑ θ'', ν θ'' x` over `Iic r`. -/
noncomputable def mlScore [Fintype Θ] (ν : Θ → Fin (K + 1) → Measure 𝒴) (r : ℕ)
    (h : Iic r → Fin (K + 1) × 𝒴) (θ : Θ) : ℝ :=
  ∏ i : Iic r, ((ν θ (h i).1).rnDeriv (∑ θ'' : Θ, ν θ'' (h i).1) (h i).2).toReal
lemma mlScore_def [Fintype Θ] (ν : Θ → Fin (K + 1) → Measure 𝒴) (r : ℕ)
    (h : Iic r → Fin (K + 1) × 𝒴) (θ : Θ) : mlScore ν r h θ =
    ∏ i : Iic r, ((ν θ (h i).1).rnDeriv (∑ θ'' : Θ, ν θ'' (h i).1) (h i).2).toReal := rfl

@[fun_prop] lemma measurable_mlScore [Fintype Θ] (ν : Θ → Fin (K + 1) → Measure 𝒴)
    (r : ℕ) (θ : Θ) : Measurable fun h : Iic r → Fin (K + 1) × 𝒴 ↦ mlScore ν r h θ :=
  Finset.measurable_prod _ fun i _ ↦ (measurable_fin_apply
    (fun x y ↦ ((ν θ x).rnDeriv (∑ θ'' : Θ, ν θ'' x) y).toReal)
    fun _ ↦ (Measure.measurable_rnDeriv _ _).ennreal_toReal).comp (measurable_pi_apply i)

/-- Maximum-likelihood estimator breaking ties canonically via `Fintype.equivFin Θ`. -/
noncomputable def mlEst [Fintype Θ] [Nonempty Θ] (ν : Θ → Fin (K + 1) → Measure 𝒴)
    (r : ℕ) (h : Iic r → Fin (K + 1) × 𝒴) : Θ := by
  classical
  let cands : Finset (Fin (Fintype.card Θ)) := Finset.univ.filter fun k ↦
    mlScore ν r h ((Fintype.equivFin Θ).symm k) =
      Finset.univ.sup' Finset.univ_nonempty (mlScore ν r h)
  have hne : cands.Nonempty := by
    obtain ⟨θ, _, hθ⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (mlScore ν r h)
    exact ⟨Fintype.equivFin Θ θ,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hθ.symm⟩⟩
  exact (Fintype.equivFin Θ).symm (cands.min' hne)

lemma mlScore_le_mlScore_mlEst [Fintype Θ] [Nonempty Θ] (ν : Θ → Fin (K + 1) → Measure 𝒴)
    (r : ℕ) (h : Iic r → Fin (K + 1) × 𝒴) (θ : Θ) :
    mlScore ν r h θ ≤ mlScore ν r h (mlEst ν r h) := by
  classical
  let cands : Finset (Fin (Fintype.card Θ)) := Finset.univ.filter fun k ↦
    mlScore ν r h ((Fintype.equivFin Θ).symm k) =
      Finset.univ.sup' Finset.univ_nonempty (mlScore ν r h)
  have hne : cands.Nonempty := by
    obtain ⟨θ₀, _, hθ⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (mlScore ν r h)
    exact ⟨Fintype.equivFin Θ θ₀,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hθ.symm⟩⟩
  have hml : mlEst ν r h = (Fintype.equivFin Θ).symm (cands.min' hne) := by
    simp only [mlEst]; congr 1
  rw [hml, (Finset.mem_filter.mp (Finset.min'_mem cands hne)).2]
  exact Finset.le_sup' (mlScore ν r h) (Finset.mem_univ θ)

private lemma measurable_sup'_finset {ι α : Type*} [MeasurableSpace α]
    (s : Finset ι) (hs : s.Nonempty) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Measurable (f i)) :
    Measurable fun a ↦ s.sup' hs (fun i ↦ f i a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp at hs
  | insert i s _ ih =>
    rcases s.eq_empty_or_nonempty with rfl | hs'
    · simpa using hf i (Finset.mem_insert_self i ∅)
    · simpa [Finset.sup'_insert hs'] using (hf i (Finset.mem_insert_self i s)).max
        (ih hs' fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

lemma measurableSet_mlEst_eq [Fintype Θ] [Nonempty Θ] (ν : Θ → Fin (K + 1) → Measure 𝒴)
    (r : ℕ) (θ : Θ) : MeasurableSet {h : Iic r → Fin (K + 1) × 𝒴 | mlEst ν r h = θ} := by
  classical
  let e := Fintype.equivFin Θ; let k₀ := e θ
  let maxS (h : Iic r → Fin (K + 1) × 𝒴) := Finset.univ.sup' Finset.univ_nonempty (mlScore ν r h)
  have hmax : Measurable maxS := measurable_sup'_finset _ _ _ fun θ' _ ↦ measurable_mlScore ν r θ'
  have heq : {h : Iic r → Fin (K + 1) × 𝒴 | mlEst ν r h = θ} =
      {h | mlScore ν r h (e.symm k₀) = maxS h} ∩ ⋂ j : Fin (Fintype.card Θ),
        if j < k₀ then {h | mlScore ν r h (e.symm j) ≠ maxS h} else Set.univ := by
    ext h; simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
    let cands := Finset.univ.filter fun k ↦ mlScore ν r h (e.symm k) = maxS h
    have hc : cands.Nonempty := by
      obtain ⟨θ₀, _, hθ⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (mlScore ν r h)
      exact ⟨e θ₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [maxS] using hθ.symm⟩⟩
    have hml : mlEst ν r h = e.symm (cands.min' hc) := by simp only [mlEst]; congr 1
    refine ⟨fun hθ ↦ ?_, fun ⟨hk₀, hlt⟩ ↦ ?_⟩
    · have hmin : cands.min' hc = k₀ :=
        e.symm.injective (hml ▸ hθ.trans (e.symm_apply_apply θ).symm)
      have hm := Finset.min'_mem cands hc; rw [hmin] at hm
      refine ⟨(Finset.mem_filter.mp hm).2, fun j ↦ ?_⟩; split_ifs with hj
      · exact fun hej ↦ (not_lt_of_ge (hmin ▸ Finset.min'_le cands j
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hej⟩))) hj
      · trivial
    · have hmin : cands.min' hc = k₀ := le_antisymm
        (Finset.min'_le cands k₀ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk₀⟩)) (by
          by_contra! hgt; have hm := Finset.min'_mem cands hc
          have hne_m : mlScore ν r h (e.symm (cands.min' hc)) ≠ maxS h := by
            simpa [hgt] using hlt (cands.min' hc)
          exact hne_m (Finset.mem_filter.mp hm).2)
      rw [hml, hmin]; exact e.symm_apply_apply θ
  rw [heq]; refine (measurableSet_eq_fun (measurable_mlScore ν r _) hmax).inter
    (MeasurableSet.iInter fun j ↦ ?_)
  split_ifs; exacts [(measurableSet_eq_fun (measurable_mlScore ν r _) hmax).compl, .univ]

lemma measurable_comp_mlEst {α : Type*} [Fintype Θ] [Nonempty Θ] [MeasurableSpace α]
    (ν : Θ → Fin (K + 1) → Measure 𝒴) (r : ℕ) (f : Θ → α) :
    Measurable fun h : Iic r → Fin (K + 1) × 𝒴 ↦ f (mlEst ν r h) := fun A _ ↦ by
  classical
  rw [show (fun h ↦ f (mlEst ν r h)) ⁻¹' A =
      ⋃ θ : Θ, if hc : f θ ∈ A then {h | mlEst ν r h = θ} else ∅ from by
    ext h; simp only [Set.mem_preimage, Set.mem_iUnion]
    exact ⟨fun hm ↦ ⟨mlEst ν r h, by simp [hm]⟩,
      fun ⟨θ, hθ⟩ ↦ by split_ifs at hθ with hA; exacts [hθ ▸ hA, hθ.elim]⟩]
  exact MeasurableSet.iUnion fun θ ↦ by split_ifs; exacts [measurableSet_mlEst_eq ν r θ, .empty]

@[fun_prop] lemma mlEst_measurable [Fintype Θ] [Nonempty Θ] [MeasurableSpace Θ]
    (ν : Θ → Fin (K + 1) → Measure 𝒴) (r : ℕ) : Measurable (mlEst ν r) :=
  measurable_comp_mlEst ν r id

/-- Almost-sure lifting of a fiberwise `(ν x)`-a.e. predicate to all trajectory steps. -/
lemma trajLaw_ae_step_y (π : Policy K 𝒴 Dec) (ν : Fin (K + 1) → Measure 𝒴)
    (q : Fin (K + 1) → Measure 𝒵) [∀ x, IsProbabilityMeasure (ν x)]
    [∀ x, IsProbabilityMeasure (q x)] (P : Fin (K + 1) → 𝒴 → Prop)
    (hPm : ∀ x, MeasurableSet {y | P x y}) (hPae : ∀ x, ∀ᵐ y ∂(ν x), P x y) :
    ∀ᵐ ω ∂(trajLaw π ν q), ∀ i : ℕ, P (ω i).1 (ω i).2.1 := by
  let S : Set (StepCoord K 𝒴 𝒵) := {s | ¬ P s.1 s.2.1}; have hS : MeasurableSet S := by
    rw [show S = ⋃ x : Fin (K + 1), (Prod.fst ⁻¹' {x}) ∩
      ((Prod.fst ∘ Prod.snd) ⁻¹' {y | ¬ P x y}) from by ext ⟨x, y, z⟩; simp [S]]
    exact MeasurableSet.iUnion fun x ↦ (measurable_fst (measurableSet_singleton x)).inter
      ((measurable_fst.comp measurable_snd) (hPm x).compl)
  have hobs : ∀ x : Fin (K + 1), (obsKernel ν q x) {yz | ¬ P x yz.1} = 0 := fun x ↦ by
    rw [obsKernel_apply, show {yz : 𝒴 × 𝒵 | ¬ P x yz.1} = {y | ¬ P x y} ×ˢ Set.univ from by
      ext ⟨y, z⟩; simp, Measure.prod_prod, ae_iff.mp (hPae x), zero_mul]
  rw [ae_all_iff]; intro i; rw [ae_iff]; change (trajLaw π ν q) {ω | ω i ∈ S} = 0
  cases i with
  | zero =>
    let S₀ : Set (Iic 0 → StepCoord K 𝒴 𝒵) :=
      (fun h : Iic 0 → StepCoord K 𝒴 𝒵 ↦ h ⟨0, Finset.mem_Iic.mpr le_rfl⟩) ⁻¹' S
    let e₀ := MeasurableEquiv.piUnique (fun _ : Iic 0 ↦ StepCoord K 𝒴 𝒵)
    have hS₀m : MeasurableSet S₀ := (measurable_pi_apply _) hS
    rw [show {ω : ℕ → StepCoord K 𝒴 𝒵 | ω 0 ∈ S} = frestrictLe 0 ⁻¹' S₀ from rfl,
      ← Measure.map_apply (measurable_frestrictLe 0) hS₀m, trajLaw_map_frestrictLe_zero,
      Measure.map_apply e₀.symm.measurable hS₀m, initStepMeasure_def,
      Measure.compProd_apply (e₀.symm.measurable hS₀m)]
    refine lintegral_eq_zero_of_ae_eq_zero (ae_of_all _ fun x ↦ ?_)
    have hsl : Prod.mk x ⁻¹' (e₀.symm ⁻¹' S₀) = {yz : 𝒴 × 𝒵 | ¬ P x yz.1} := by
      ext ⟨y, z⟩; simp [S₀, S, e₀]
    dsimp only; rw [hsl, hobs x]; rfl
  | succ r =>
    let T : Set ((Iic r → StepCoord K 𝒴 𝒵) × StepCoord K 𝒴 𝒵) := Prod.snd ⁻¹' S
    rw [show {ω : ℕ → StepCoord K 𝒴 𝒵 | ω (r + 1) ∈ S} =
        (fun ω ↦ (frestrictLe r ω, ω (r + 1))) ⁻¹' T from rfl,
      ← Measure.map_apply ((measurable_frestrictLe r).prodMk (measurable_pi_apply (r + 1)))
        (measurable_snd hS), trajLaw_def,
      ← Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure,
      Measure.compProd_apply (measurable_snd hS)]
    refine lintegral_eq_zero_of_ae_eq_zero (ae_of_all _ fun h ↦ ?_)
    dsimp only; rw [show Prod.mk h ⁻¹' T = S from rfl, stepKernel_def, Kernel.compProd_apply hS,
      Kernel.comap_apply]
    exact lintegral_eq_zero_of_ae_eq_zero (ae_of_all _ fun x ↦ by
      dsimp only; rw [Kernel.comap_apply]; exact hobs x)

private lemma trajLaw_ae_log_mlScore_sub [Fintype Θ] (π : Policy K 𝒴 Dec)
    (ν : Θ → Fin (K + 1) → Measure 𝒴) (q : Θ → Fin (K + 1) → Measure 𝒵)
    [∀ θ x, IsProbabilityMeasure (ν θ x)] [∀ θ x, IsProbabilityMeasure (q θ x)]
    (hac : ∀ θ₁ θ₂ x, ν θ₁ x ≪ ν θ₂ x) (θ : Θ) :
    ∀ᵐ ω ∂(trajLaw π (ν θ) (q θ)), ∀ (r : ℕ) (θ₁ θ₂ : Θ),
      0 < mlScore ν r (aliceHist r ω) θ₁ ∧
        Real.log (mlScore ν r (aliceHist r ω) θ₁) - Real.log (mlScore ν r (aliceHist r ω) θ₂) =
          pathLLR ν θ₁ θ₂ r (aliceHist r ω) := by
  let μsum : Fin (K + 1) → Measure 𝒴 := fun x ↦ ∑ θ'' : Θ, ν θ'' x
  have hsum_fin : ∀ x, IsFiniteMeasure (μsum x) := fun x ↦ by dsimp only [μsum]; infer_instance
  let P (x : Fin (K + 1)) (y : 𝒴) : Prop := ∀ θ₁ θ₂ : Θ,
    0 < ((ν θ₁ x).rnDeriv (μsum x) y).toReal ∧ Real.log ((ν θ₁ x).rnDeriv (μsum x) y).toReal -
      Real.log ((ν θ₂ x).rnDeriv (μsum x) y).toReal = llr (ν θ₁ x) (ν θ₂ x) y
  have hPm : ∀ x, MeasurableSet {y | P x y} := fun x ↦ by
    rw [show {y | P x y} = ⋂ θ₁ : Θ, ⋂ θ₂ : Θ, {y | 0 < ((ν θ₁ x).rnDeriv (μsum x) y).toReal} ∩
      {y | Real.log ((ν θ₁ x).rnDeriv (μsum x) y).toReal -
        Real.log ((ν θ₂ x).rnDeriv (μsum x) y).toReal = llr (ν θ₁ x) (ν θ₂ x) y} from by
      ext y; simp [P]]
    exact MeasurableSet.iInter fun _ ↦ MeasurableSet.iInter fun _ ↦
      (measurableSet_lt measurable_const (Measure.measurable_rnDeriv _ _).ennreal_toReal).inter
        (measurableSet_eq_fun (((Measure.measurable_rnDeriv _ _).ennreal_toReal.log).sub
          ((Measure.measurable_rnDeriv _ _).ennreal_toReal.log)) (measurable_llr _ _))
  have hPae : ∀ x, ∀ᵐ y ∂(ν θ x), P x y := fun x ↦ by
    have hac_sum : ∀ θ', ν θ' x ≪ μsum x := fun θ' s hs ↦ by
      dsimp only [μsum] at hs; rw [FunLike.coe_sum, Finset.sum_apply] at hs
      exact le_antisymm ((Finset.single_le_sum (fun _ _ ↦ zero_le)
        (Finset.mem_univ θ')).trans hs.le) bot_le
    rw [ae_all_iff]; intro θ₁; rw [ae_all_iff]; intro θ₂
    filter_upwards [(hac θ θ₂ x).ae_eq (Measure.rnDeriv_eq_div (hac_sum θ₁) (hac_sum θ₂)),
      (hac θ θ₁ x).ae_le (Measure.rnDeriv_pos (hac_sum θ₁)),
      (hac θ θ₂ x).ae_le (Measure.rnDeriv_pos (hac_sum θ₂)),
      (hac_sum θ).ae_le (Measure.rnDeriv_lt_top (ν θ₁ x) (μsum x)),
      (hac_sum θ).ae_le (Measure.rnDeriv_lt_top (ν θ₂ x) (μsum x))] with y hy hp1 hp2 h1t h2t
    have h1 := ENNReal.toReal_pos hp1.ne' h1t.ne; have h2 := ENNReal.toReal_pos hp2.ne' h2t.ne
    rw [llr_def]; refine ⟨h1, ?_⟩
    dsimp only; rw [hy, ENNReal.toReal_div, Real.log_div h1.ne' h2.ne']
  filter_upwards [trajLaw_ae_step_y π (ν θ) (q θ) P hPm hPae] with ω hω r θ₁ θ₂
  have hp (θ₀ : Θ) (i : Iic r) : 0 < ((ν θ₀ (aliceHist r ω i).1).rnDeriv
      (μsum (aliceHist r ω i).1) (aliceHist r ω i).2).toReal := (hω i.1 θ₀ θ₀).1
  refine ⟨Finset.prod_pos fun i _ ↦ hp θ₁ i, ?_⟩
  rw [mlScore_def, mlScore_def, Real.log_prod (fun i _ ↦ (hp θ₁ i).ne'),
    Real.log_prod (fun i _ ↦ (hp θ₂ i).ne'), ← Finset.sum_sub_distrib, pathLLR_def]
  exact Finset.sum_congr rfl fun i _ ↦ (hω i.1 θ₁ θ₂).2

lemma trajLaw_ae_mlEst_eq_imp_pathLLR_nonpos [Fintype Θ] [Nonempty Θ]
    (π : Policy K 𝒴 Dec) (ν : Θ → Fin (K + 1) → Measure 𝒴) (q : Θ → Fin (K + 1) → Measure 𝒵)
    [∀ θ x, IsProbabilityMeasure (ν θ x)] [∀ θ x, IsProbabilityMeasure (q θ x)]
    (hac : ∀ θ₁ θ₂ x, ν θ₁ x ≪ ν θ₂ x) (θ : Θ) :
    ∀ᵐ ω ∂(trajLaw π (ν θ) (q θ)), ∀ (r : ℕ) (θ₀ θ' : Θ),
      mlEst ν r (aliceHist r ω) = θ' → pathLLR ν θ₀ θ' r (aliceHist r ω) ≤ 0 := by
  filter_upwards [trajLaw_ae_log_mlScore_sub π ν q hac θ] with ω hω r θ₀ θ' hest
  obtain ⟨hp₀, hlog⟩ := hω r θ₀ θ'; rw [← hlog, sub_nonpos]
  exact Real.log_le_log hp₀ (hest ▸ mlScore_le_mlScore_mlEst ν r (aliceHist r ω) θ₀)

lemma trajLaw_ae_pathLLR_pos_imp_mlEst_eq_of [Fintype Θ] [Nonempty Θ]
    (π : Policy K 𝒴 Dec) (ν : Θ → Fin (K + 1) → Measure 𝒴) (q : Θ → Fin (K + 1) → Measure 𝒵)
    [∀ θ x, IsProbabilityMeasure (ν θ x)] [∀ θ x, IsProbabilityMeasure (q θ x)]
    (hac : ∀ θ₁ θ₂ x, ν θ₁ x ≪ ν θ₂ x) (θ : Θ) :
    ∀ᵐ ω ∂(trajLaw π (ν θ) (q θ)), ∀ (r : ℕ) (θ₀ : Θ),
      (∀ θ' ≠ θ₀, 0 < pathLLR ν θ₀ θ' r (aliceHist r ω)) → mlEst ν r (aliceHist r ω) = θ₀ := by
  filter_upwards [trajLaw_ae_log_mlScore_sub π ν q hac θ] with ω hω r θ₀ hpos
  by_contra hne; obtain ⟨hp₀, hlog⟩ := hω r θ₀ (mlEst ν r (aliceHist r ω))
  obtain ⟨hp_ml, _⟩ := hω r (mlEst ν r (aliceHist r ω)) θ₀
  have hlt := hpos (mlEst ν r (aliceHist r ω)) hne; rw [← hlog, sub_pos] at hlt
  exact not_lt_of_ge (mlScore_le_mlScore_mlEst ν r (aliceHist r ω) θ₀)
    ((Real.log_lt_log_iff hp_ml hp₀).mp hlt)

lemma trajLaw_ae_pathLLR_pos_imp_mlEst_eq [Fintype Θ] [Nonempty Θ]
    (π : Policy K 𝒴 Dec) (ν : Θ → Fin (K + 1) → Measure 𝒴) (q : Θ → Fin (K + 1) → Measure 𝒵)
    [∀ θ x, IsProbabilityMeasure (ν θ x)] [∀ θ x, IsProbabilityMeasure (q θ x)]
    (hac : ∀ θ₁ θ₂ x, ν θ₁ x ≪ ν θ₂ x) (θ : Θ) :
    ∀ᵐ ω ∂(trajLaw π (ν θ) (q θ)), ∀ (r : ℕ),
      (∀ θ' ≠ θ, 0 < pathLLR ν θ θ' r (aliceHist r ω)) → mlEst ν r (aliceHist r ω) = θ := by
  filter_upwards [trajLaw_ae_pathLLR_pos_imp_mlEst_eq_of π ν q hac θ] with ω hω r using hω r θ

/-- Finite-alphabet bounded-LLR helper: when `𝒴` is finite and all `klDiv (ν θ x) (ν θ' x)` are
finite, `|llr (ν θ x) (ν θ' x) y|` is uniformly a.e. bounded by a positive constant `M`. -/
lemma exists_llr_bound_of_fintype [Finite Θ] [Finite 𝒴]
    (ν : Θ → Fin (K + 1) → Measure 𝒴) [∀ θ x, IsProbabilityMeasure (ν θ x)]
    (hkl : ∀ θ θ' x, klDiv (ν θ x) (ν θ' x) ≠ ∞) :
    ∃ M : ℝ, 0 < M ∧ ∀ θ θ' x, ∀ᵐ y ∂(ν θ x), |llr (ν θ x) (ν θ' x) y| ≤ M := by
  let f : Θ × Θ × Fin (K + 1) × 𝒴 → ℝ := fun p ↦ |llr (ν p.1 p.2.2.1) (ν p.2.1 p.2.2.1) p.2.2.2|
  obtain ⟨M₀, hM₀⟩ := (Set.finite_range f).bddAbove
  refine ⟨max 1 M₀, by positivity, fun θ θ' x ↦ ?_⟩
  filter_upwards [Measure.rnDeriv_pos (klDiv_ne_top_iff.mp (hkl θ θ' x)).1] with y _
  exact (hM₀ ⟨(θ, θ', x, y), rfl⟩).trans (le_max_right _ _)

/-- ML-guided control policy: `π.ctrlStep r h = P_X (mlEst ν r h)` at every step `r` and `h`. -/
def IsMLControlPolicy [Fintype Θ] [Nonempty Θ] (π : Policy K 𝒴 Dec)
    (ν : Θ → Fin (K + 1) → Measure 𝒴) (P_X : Θ → Measure (Fin (K + 1))) : Prop :=
  ∀ r h, π.ctrlStep r h = P_X (mlEst ν r h)
lemma IsMLControlPolicy_def [Fintype Θ] [Nonempty Θ] (π : Policy K 𝒴 Dec)
    (ν : Θ → Fin (K + 1) → Measure 𝒴) (P_X : Θ → Measure (Fin (K + 1))) :
    IsMLControlPolicy π ν P_X ↔ ∀ r h, π.ctrlStep r h = P_X (mlEst ν r h) := Iff.rfl

private lemma sum_measureReal_singleton {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (μ : Measure α) [IsProbabilityMeasure μ] :
    ∑ x : α, μ.real {x} = 1 := by
  rw [← measureReal_biUnion_finset (s := Finset.univ) (f := fun x : α ↦ ({x} : Set α))
    (fun a _ b _ hab ↦ Set.disjoint_singleton.mpr hab) (fun x _ ↦ measurableSet_singleton x),
    show (⋃ x ∈ Finset.univ, ({x} : Set α)) = Set.univ from by ext x; simp, probReal_univ]

private lemma measurable_step_piLE (k : ℕ) :
    Measurable[Filtration.piLE (X := fun _ : ℕ ↦ StepCoord K 𝒴 𝒵) k]
      (fun ω : ℕ → StepCoord K 𝒴 𝒵 ↦ ω k) := by
  rw [Filtration.piLE_eq_comap_frestrictLe]
  exact (measurable_pi_apply (⟨k, Finset.mem_Iic.mpr le_rfl⟩ : Iic k)).comp
    (comap_measurable (frestrictLe (π := fun _ : ℕ ↦ StepCoord K 𝒴 𝒵) k))

private lemma condExp_piLE_step_trajLaw (π : Policy K 𝒴 Dec) (ν : Fin (K + 1) → Measure 𝒴)
    (q : Fin (K + 1) → Measure 𝒵) [∀ x, IsProbabilityMeasure (ν x)]
    [∀ x, IsProbabilityMeasure (q x)] (k : ℕ) (f : Fin (K + 1) × 𝒴 → ℝ) (hf_meas : Measurable f)
    {C : ℝ} (hf_bdd : ∀ x, ∀ᵐ y ∂(ν x), |f (x, y)| ≤ C) :
    let ℱ := Filtration.piLE (X := fun _ : ℕ ↦ StepCoord K 𝒴 𝒵)
    let rhs : (ℕ → StepCoord K 𝒴 𝒵) → ℝ := fun ω ↦ ∑ x : Fin (K + 1),
      (π.effectiveCtrl k (aliceHist k ω)).real {x} * ∫ y, f (x, y) ∂(ν x)
    StronglyMeasurable[ℱ k] rhs ∧ (∀ ω, |rhs ω| ≤ C) ∧ Integrable rhs (trajLaw π ν q) ∧
      Integrable (fun ω : ℕ → StepCoord K 𝒴 𝒵 ↦ f ((ω (k + 1)).1, (ω (k + 1)).2.1))
        (trajLaw π ν q) ∧
      (trajLaw π ν q)[fun ω : ℕ → StepCoord K 𝒴 𝒵 ↦ f ((ω (k + 1)).1, (ω (k + 1)).2.1) |
          ℱ k] =ᵐ[trajLaw π ν q] rhs := by
  intro ℱ rhs; let μ := trajLaw π ν q
  let g : (ℕ → StepCoord K 𝒴 𝒵) → ℝ := fun ω ↦ f ((ω (k + 1)).1, (ω (k + 1)).2.1)
  have hg_meas : Measurable g :=
    hf_meas.comp ((measurable_fst.comp (measurable_pi_apply _)).prodMk
      (measurable_fst.comp (measurable_snd.comp (measurable_pi_apply _))))
  have hg_int : Integrable g μ := Integrable.of_bound hg_meas.aestronglyMeasurable C (by
    filter_upwards [trajLaw_ae_step_y π ν q (fun x y ↦ |f (x, y)| ≤ C) (fun x ↦ measurableSet_le
      (continuous_abs.measurable.comp (hf_meas.comp (measurable_const.prodMk measurable_id)))
      measurable_const) hf_bdd] with ω hω; simpa only [Real.norm_eq_abs] using hω (k + 1))
  let h_exp (a : Iic k → Fin (K + 1) × 𝒴) : ℝ :=
    ∑ x : Fin (K + 1), (π.effectiveCtrl k a).real {x} * ∫ y, f (x, y) ∂(ν x)
  have hh_meas : Measurable h_exp := Finset.measurable_sum _ fun x _ ↦
    ((Kernel.measurable_coe (π.effectiveCtrl k)
      (measurableSet_singleton x)).ennreal_toReal).mul_const _
  have hrhs_sm : StronglyMeasurable[ℱ k] rhs :=
    (hh_meas.comp (measurable_aliceHist_piLE k)).stronglyMeasurable
  have hrhs_bdd : ∀ ω, |rhs ω| ≤ C := fun ω ↦ by
    have hf_int_x : ∀ x, Integrable (fun y ↦ f (x, y)) (ν x) := fun x ↦ Integrable.of_bound
      (hf_meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable C
      (by filter_upwards [hf_bdd x] with y hy; simpa [Real.norm_eq_abs] using hy)
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum
      (g := fun x ↦ (π.effectiveCtrl k (aliceHist k ω)).real {x} * C) fun x _ ↦ ?_).trans_eq
        (by rw [← Finset.sum_mul, sum_measureReal_singleton (π.effectiveCtrl k _), one_mul]))
    rw [abs_mul, abs_of_nonneg measureReal_nonneg]
    exact mul_le_mul_of_nonneg_left (abs_integral_le_integral_abs.trans
      ((integral_mono_ae (hf_int_x x).abs (integrable_const _) (hf_bdd x)).trans_eq
        (by simp))) measureReal_nonneg
  have hrhs_int : Integrable rhs μ := Integrable.of_bound
    (hrhs_sm.mono (ℱ.le k)).aestronglyMeasurable C
    (ae_of_all _ fun ω ↦ by simpa [Real.norm_eq_abs] using hrhs_bdd ω)
  refine ⟨hrhs_sm, hrhs_bdd, hrhs_int, hg_int, ?_⟩
  refine (ae_eq_condExp_of_forall_setIntegral_eq (ℱ.le k) hg_int
    (fun _ _ _ ↦ hrhs_int.integrableOn) (fun A hA _ ↦ ?_) hrhs_sm.aestronglyMeasurable).symm
  rw [Filtration.piLE_eq_comap_frestrictLe] at hA; obtain ⟨B, hB, rfl⟩ := hA
  let φ : (Iic k → StepCoord K 𝒴 𝒵) × StepCoord K 𝒴 𝒵 → ℝ := fun p ↦ f (p.2.1, p.2.2.1)
  have hφ_meas : Measurable φ := hf_meas.comp ((measurable_fst.comp measurable_snd).prodMk
    (measurable_fst.comp (measurable_snd.comp measurable_snd)))
  let pair := fun ω : ℕ → StepCoord K 𝒴 𝒵 ↦ (frestrictLe k ω, ω (k + 1))
  have hpair_meas : Measurable pair := (measurable_frestrictLe k).prodMk (measurable_pi_apply _)
  have hmap_pair : μ.map pair = (μ.map (frestrictLe k)) ⊗ₘ stepKernel π ν q k := by
    rw [show μ = trajLaw π ν q from rfl, trajLaw_def,
      ← Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure]
  have hφ_int_map : Integrable φ ((μ.map (frestrictLe k)) ⊗ₘ stepKernel π ν q k) := by
    rwa [← hmap_pair, integrable_map_measure hφ_meas.aestronglyMeasurable hpair_meas.aemeasurable]
  have hstep_int : ∀ h : Iic k → StepCoord K 𝒴 𝒵,
      (∫ s, f (s.1, s.2.1) ∂(stepKernel π ν q k h)) = h_exp (alicePrefix k h) := fun h ↦ by
    let ψ : StepCoord K 𝒴 𝒵 → ℝ := fun s ↦ f (s.1, s.2.1)
    have hψ_meas : Measurable ψ :=
      hf_meas.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
    have hψ_ae : ∀ᵐ s ∂(stepKernel π ν q k h), |ψ s| ≤ C := by
      rw [ae_iff, stepKernel_def, Kernel.compProd_apply (show MeasurableSet {s | ¬ |ψ s| ≤ C} from
        (measurableSet_le (continuous_abs.measurable.comp hψ_meas) measurable_const).compl),
        Kernel.comap_apply]
      exact lintegral_eq_zero_of_ae_eq_zero (ae_of_all _ fun x ↦ by
        dsimp only; rw [Kernel.comap_apply, obsKernel_apply,
          show Prod.mk x ⁻¹' {s : StepCoord K 𝒴 𝒵 | ¬ |ψ s| ≤ C} =
            {y : 𝒴 | ¬ |f (x, y)| ≤ C} ×ˢ Set.univ from by ext ⟨y, z⟩; simp [ψ],
          Measure.prod_prod, ae_iff.mp (hf_bdd x), zero_mul]; rfl)
    rw [stepKernel_def, ProbabilityTheory.integral_compProd (Integrable.of_bound
      hψ_meas.aestronglyMeasurable C (hψ_ae.mono fun _ hs ↦ by simpa using hs)),
      Kernel.comap_apply]
    change ∫ x, (∫ y, f (x, y.1) ∂((obsKernel ν q) x)) ∂(π.effectiveCtrl k (alicePrefix k h)) = _
    rw [integral_fintype Integrable.of_finite]; refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [smul_eq_mul, obsKernel_apply]; congr 1
    have hprod_ae : ∀ᵐ yz ∂((ν x).prod (q x)), |f (x, yz.1)| ≤ C := by
      rw [ae_iff, show {yz : 𝒴 × 𝒵 | ¬ |f (x, yz.1)| ≤ C} =
          {y : 𝒴 | ¬ |f (x, y)| ≤ C} ×ˢ Set.univ from by ext ⟨y, z⟩; simp,
        Measure.prod_prod, ae_iff.mp (hf_bdd x), zero_mul]
    rw [integral_prod (fun yz : 𝒴 × 𝒵 ↦ f (x, yz.1)) (Integrable.of_bound
      (hf_meas.comp (measurable_const.prodMk measurable_fst)).aestronglyMeasurable C
      (hprod_ae.mono fun _ hyz ↦ by simpa using hyz))]; simp
  rw [show frestrictLe k ⁻¹' B = pair ⁻¹' (B ×ˢ Set.univ) from by ext ω; simp [pair],
    ← setIntegral_map (hB.prod .univ) hφ_meas.aestronglyMeasurable hpair_meas.aemeasurable,
    hmap_pair, Measure.setIntegral_compProd hB .univ hφ_int_map.integrableOn,
    show pair ⁻¹' (B ×ˢ Set.univ) = frestrictLe k ⁻¹' B from by ext ω; simp [pair],
    show rhs = fun x ↦ (h_exp ∘ alicePrefix k) (frestrictLe k x) from rfl,
    ← setIntegral_map hB (hh_meas.comp (measurable_alicePrefix k)).aestronglyMeasurable
      (measurable_frestrictLe k).aemeasurable]
  exact setIntegral_congr_fun hB fun h _ ↦ by rw [setIntegral_univ]; exact (hstep_int h).symm

private lemma martingale_of_adapted_bounded_condExp_zero {Ω : Type*} {m0 : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ m0}
    (Δ : ℕ → Ω → ℝ) (hΔ_sm : ∀ k, StronglyMeasurable[ℱ (k + 1)] (Δ k))
    (hΔ_int : ∀ k, Integrable (Δ k) μ) (hΔ_cond : ∀ k, μ[Δ k | ℱ k] =ᵐ[μ] 0) :
    Martingale (fun t ω ↦ ∑ k ∈ Finset.range t, Δ k ω) ℱ μ := by
  let M : ℕ → Ω → ℝ := fun t ω ↦ ∑ k ∈ Finset.range t, Δ k ω
  have hadp : StronglyAdapted ℱ M := fun t ↦ by
    rw [show M t = ∑ k ∈ Finset.range t, Δ k from by ext ω; simp [M]]
    exact Finset.stronglyMeasurable_sum _ fun k hk ↦
      (hΔ_sm k).mono (ℱ.mono (Nat.succ_le_of_lt (Finset.mem_range.mp hk)))
  have hint : ∀ t, Integrable (M t) μ := fun t ↦ by
    rw [show M t = ∑ k ∈ Finset.range t, Δ k from by ext ω; simp [M]]
    exact integrable_finsetSum' _ fun k _ ↦ hΔ_int k
  refine ⟨hadp, fun s t hst ↦ ?_⟩
  induction t, hst using Nat.le_induction with
  | base => exact (condExp_of_stronglyMeasurable (ℱ.le s) (hadp s) (hint s)).eventuallyEq
  | succ k hsk ih =>
    change μ[M (k + 1) | ℱ s] =ᵐ[μ] M s
    rw [show M (k + 1) = M k + Δ k from by ext ω; simp [M, Finset.sum_range_succ]]
    have htower : μ[Δ k | ℱ s] =ᵐ[μ] 0 := (ℱ.condExp_condExp (Δ k) hsk).symm.trans
      ((condExp_congr_ae (hΔ_cond k)).trans (by simp only [condExp_zero]; rfl))
    filter_upwards [condExp_add (hint k) (hΔ_int k) (ℱ s), ih, htower] with ω ha h1 h2
    simp only [Pi.add_apply, Pi.zero_apply] at ha h1 h2 ⊢; rw [ha, h1, h2, add_zero]

/-- Predictability-gated centered step martingale and conditional quadratic-variation bound under
`trajLaw π ν q`. -/
lemma gatedStep_martingale_and_qv (π : Policy K 𝒴 Dec) (ν : Fin (K + 1) → Measure 𝒴)
    (q : Fin (K + 1) → Measure 𝒵) [∀ x, IsProbabilityMeasure (ν x)]
    [∀ x, IsProbabilityMeasure (q x)] (f : Fin (K + 1) × 𝒴 → ℝ) (hf_meas : Measurable f)
    {C : ℝ} (hC : 0 ≤ C) (hf_bdd : ∀ x, ∀ᵐ y ∂(ν x), |f (x, y)| ≤ C)
    (gate : (k : ℕ) → (Iic k → Fin (K + 1) × 𝒴) → ℝ) (hg_meas : ∀ k, Measurable (gate k))
    (hg_bdd : ∀ k h, 0 ≤ gate k h ∧ gate k h ≤ 1) :
    let μ := trajLaw π ν q; let ℱ := Filtration.piLE (X := fun _ : ℕ ↦ StepCoord K 𝒴 𝒵)
    let E₀ : ℕ → (ℕ → StepCoord K 𝒴 𝒵) → ℝ := fun k ω ↦
      ∑ x : Fin (K + 1), (π.effectiveCtrl k (aliceHist k ω)).real {x} * ∫ y, f (x, y) ∂(ν x)
    let M : ℕ → (ℕ → StepCoord K 𝒴 𝒵) → ℝ := fun t ω ↦ ∑ k ∈ Finset.range t,
      gate k (aliceHist k ω) * (E₀ k ω - f ((ω (k + 1)).1, (ω (k + 1)).2.1))
    Martingale M ℱ μ ∧ M 0 =ᵐ[μ] 0 ∧ (∀ t, MemLp (M t) 2 μ) ∧
      (∀ k, ∀ᵐ ω ∂μ, |M (k + 1) ω - M k ω| ≤ 2 * C) ∧
      ∀ k, μ[fun ω' ↦ ‖M (k + 1) ω' - M k ω'‖ ^ 2 | ℱ k] ≤ᵐ[μ] fun ω ↦ gate k (aliceHist k ω) *
        ∑ x : Fin (K + 1), (π.effectiveCtrl k (aliceHist k ω)).real {x} *
          ∫ y, f (x, y) ^ 2 ∂(ν x) := by
  intro μ ℱ E₀ M
  let Y : ℕ → (ℕ → StepCoord K 𝒴 𝒵) → ℝ := fun k ω ↦ f ((ω (k + 1)).1, (ω (k + 1)).2.1)
  let G : ℕ → (ℕ → StepCoord K 𝒴 𝒵) → ℝ := fun k ω ↦ gate k (aliceHist k ω)
  let Δ : ℕ → (ℕ → StepCoord K 𝒴 𝒵) → ℝ := fun k ω ↦ G k ω * (E₀ k ω - Y k ω)
  have hY_ae := trajLaw_ae_step_y π ν q (fun x y ↦ |f (x, y)| ≤ C) (fun x ↦ measurableSet_le
    (continuous_abs.measurable.comp (hf_meas.comp (measurable_const.prodMk measurable_id)))
    measurable_const) hf_bdd
  have hce_Y := fun k ↦ condExp_piLE_step_trajLaw π ν q k f hf_meas hf_bdd
  have hE₀_sm : ∀ k, StronglyMeasurable[ℱ k] (E₀ k) := fun k ↦ (hce_Y k).1
  have hE₀_bdd : ∀ k ω, |E₀ k ω| ≤ C := fun k ↦ (hce_Y k).2.1
  have hE₀_int : ∀ k, Integrable (E₀ k) μ := fun k ↦ (hce_Y k).2.2.1
  have hG_sm : ∀ k, StronglyMeasurable[ℱ k] (G k) :=
    fun k ↦ ((hg_meas k).comp (measurable_aliceHist_piLE k)).stronglyMeasurable
  have hY_sm : ∀ k, StronglyMeasurable[ℱ (k + 1)] (Y k) := fun k ↦ (hf_meas.comp
    ((measurable_fst.comp (measurable_step_piLE (k + 1))).prodMk (measurable_fst.comp
      (measurable_snd.comp (measurable_step_piLE (k + 1)))))).stronglyMeasurable
  have hG_bdd : ∀ k ω, ‖G k ω‖ ≤ 1 := fun k ω ↦ by
    rw [Real.norm_of_nonneg (hg_bdd k _).1]; exact (hg_bdd k _).2
  have hΔ_cond : ∀ k, μ[Δ k | ℱ k] =ᵐ[μ] 0 := fun k ↦ by
    have hGE : Integrable (G k * E₀ k) μ := (hE₀_int k).bdd_mul
      ((hG_sm k).mono (ℱ.le k)).aestronglyMeasurable (ae_of_all _ (hG_bdd k))
    have hGY : Integrable (G k * Y k) μ := (hce_Y k).2.2.2.1.bdd_mul
      ((hG_sm k).mono (ℱ.le k)).aestronglyMeasurable (ae_of_all _ (hG_bdd k))
    rw [show Δ k = G k * E₀ k - G k * Y k from by ext ω; simp [Δ]; ring]
    filter_upwards [condExp_sub hGE hGY (ℱ k), (hce_Y k).2.2.2.2,
      condExp_mul_of_stronglyMeasurable_left (hG_sm k) hGY (hce_Y k).2.2.2.1] with ω hs hY hp
    change (μ[G k * E₀ k - G k * Y k | ℱ k]) ω = 0
    rw [hs, Pi.sub_apply, condExp_of_stronglyMeasurable (ℱ.le k) ((hG_sm k).mul (hE₀_sm k)) hGE,
      hp, Pi.mul_apply, Pi.mul_apply, hY, sub_self]
  have hM_mart := martingale_of_adapted_bounded_condExp_zero Δ
    (fun k ↦ ((hG_sm k).mono (ℱ.mono (Nat.le_succ k))).mul
      (((hE₀_sm k).mono (ℱ.mono (Nat.le_succ k))).sub (hY_sm k)))
    (fun k ↦ ((hE₀_int k).sub (hce_Y k).2.2.2.1).bdd_mul
      ((hG_sm k).mono (ℱ.le k)).aestronglyMeasurable (ae_of_all _ (hG_bdd k))) hΔ_cond
  have hM0 : M 0 =ᵐ[μ] 0 := EventuallyEq.of_eq (by ext ω; simp [M])
  have hΔ_ae : ∀ k, ∀ᵐ ω ∂μ, |M (k + 1) ω - M k ω| ≤ 2 * C := fun k ↦ (hY_ae).mono fun ω hω ↦ by
    rw [show M (k + 1) ω - M k ω = G k ω * (E₀ k ω - Y k ω) from by
      simp [M, Finset.sum_range_succ]; ring, abs_mul, abs_of_nonneg (hg_bdd k _).1]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hg_bdd k _).2).trans
      ((abs_sub _ _).trans (by linarith [hE₀_bdd k ω, hω (k + 1)]))
  have hM_L2 : ∀ t, MemLp (M t) 2 μ := fun t ↦ MemLp.of_bound
    ((hM_mart.stronglyAdapted t).mono (ℱ.le t)).aestronglyMeasurable (t * (2 * C))
    ((ae_all_iff.mpr hΔ_ae).mono fun ω hω ↦ by
      rw [Real.norm_eq_abs, show M t ω = ∑ k ∈ Finset.range t, (M (k + 1) ω - M k ω) from by
        simp [M, Finset.sum_range_succ]]
      exact (Finset.abs_sum_le_sum_abs _ _).trans
        ((Finset.sum_le_sum fun k _ ↦ hω k).trans_eq (by simp)))
  refine ⟨hM_mart, hM0, hM_L2, hΔ_ae, fun k ↦ ?_⟩
  let G2 : (ℕ → StepCoord K 𝒴 𝒵) → ℝ := fun ω ↦ (G k ω) ^ 2
  have hG2_sm : StronglyMeasurable[ℱ k] G2 := (hG_sm k).pow 2
  have hG2_bdd : ∀ ω, ‖G2 ω‖ ≤ 1 := fun ω ↦ by
    rw [Real.norm_of_nonneg (sq_nonneg _)]; exact pow_le_one₀ (hg_bdd k _).1 (hg_bdd k _).2
  have hce_Y2 := condExp_piLE_step_trajLaw π ν q k (fun s ↦ f s ^ 2) (hf_meas.pow_const 2)
    (fun x ↦ (hf_bdd x).mono fun y hy ↦ by
      rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
      exact sq_le_sq' (by linarith [abs_nonneg (f (x, y))]) hy)
  let Y2 : (ℕ → StepCoord K 𝒴 𝒵) → ℝ := fun ω' ↦ f ((ω' (k + 1)).1, (ω' (k + 1)).2.1) ^ 2
  let T1 : (ℕ → StepCoord K 𝒴 𝒵) → ℝ := fun ω' ↦ G2 ω' * (E₀ k ω') ^ 2
  let T2L : (ℕ → StepCoord K 𝒴 𝒵) → ℝ := fun ω' ↦ (2 * G2 ω') * E₀ k ω'
  have hfn_eq : (fun ω' ↦ ‖M (k + 1) ω' - M k ω'‖ ^ 2) = (T1 - T2L * Y k) + G2 * Y2 := by
    ext ω'; have hinc : M (k + 1) ω' - M k ω' = G k ω' * (E₀ k ω' - Y k ω') := by
      simp only [M, Finset.sum_range_succ]; ring
    simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, T1, T2L, G2, Y2, Y]
    rw [hinc, Real.norm_eq_abs, sq_abs]; ring
  have hT1_sm : StronglyMeasurable[ℱ k] T1 := hG2_sm.mul ((hE₀_sm k).pow 2)
  have hT1_int : Integrable T1 μ := Integrable.of_bound
    (hT1_sm.mono (ℱ.le k)).aestronglyMeasurable (C ^ 2) (ae_of_all _ fun ω' ↦ by
      rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
      have h1 : G2 ω' ≤ 1 := by simpa [G2, Real.norm_of_nonneg (sq_nonneg _)] using hG2_bdd ω'
      nlinarith [sq_le_sq' (by linarith [abs_nonneg (E₀ k ω')]) (hE₀_bdd k ω'), sq_abs (E₀ k ω')])
  have hT2L_sm : StronglyMeasurable[ℱ k] T2L := (hG2_sm.const_mul 2).mul (hE₀_sm k)
  have hT2_int : Integrable (T2L * Y k) μ := (hce_Y k).2.2.2.1.bdd_mul
    (hT2L_sm.mono (ℱ.le k)).aestronglyMeasurable (ae_of_all _ fun ω' ↦ by
      have h1 : G2 ω' ≤ 1 := by simpa [G2, Real.norm_of_nonneg (sq_nonneg _)] using hG2_bdd ω'
      change ‖(2 * G2 ω') * E₀ k ω'‖ ≤ 2 * C
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * G2 ω')]
      nlinarith [hE₀_bdd k ω', abs_nonneg (E₀ k ω')])
  have hT3_int : Integrable (G2 * Y2) μ :=
    hce_Y2.2.2.2.1.bdd_mul (hG2_sm.mono (ℱ.le k)).aestronglyMeasurable (ae_of_all _ hG2_bdd)
  rw [hfn_eq]; filter_upwards [condExp_add (hT1_int.sub hT2_int) hT3_int (ℱ k),
    condExp_sub hT1_int hT2_int (ℱ k),
    condExp_mul_of_stronglyMeasurable_left hT2L_sm hT2_int (hce_Y k).2.2.2.1,
    condExp_mul_of_stronglyMeasurable_left hG2_sm hT3_int hce_Y2.2.2.2.1,
    (hce_Y k).2.2.2.2, hce_Y2.2.2.2.2] with ω hadd hsub hp2 hp3 hY hY2
  have hadd' : (μ[(T1 - T2L * Y k) + G2 * Y2 | ℱ k]) ω =
      (μ[T1 - T2L * Y k | ℱ k] + μ[G2 * Y2 | ℱ k]) ω := hadd
  have hp3' : (μ[G2 * Y2 | ℱ k]) ω = (G2 * μ[Y2 | ℱ k]) ω := hp3
  have hY' : (μ[Y k | ℱ k]) ω = E₀ k ω := hY
  have hY2' : (μ[Y2 | ℱ k]) ω = ∑ x : Fin (K + 1),
      (π.effectiveCtrl k (aliceHist k ω)).real {x} * ∫ y, f (x, y) ^ 2 ∂(ν x) := hY2
  change (μ[(T1 - T2L * Y k) + G2 * Y2 | ℱ k]) ω ≤ _
  rw [hadd', Pi.add_apply, hsub, Pi.sub_apply,
    condExp_of_stronglyMeasurable (ℱ.le k) hT1_sm hT1_int, hp2, hp3', Pi.mul_apply, Pi.mul_apply,
    hY', hY2']
  have hsum_nn : 0 ≤ ∑ x : Fin (K + 1),
      (π.effectiveCtrl k (aliceHist k ω)).real {x} * ∫ y, f (x, y) ^ 2 ∂(ν x) :=
    Finset.sum_nonneg fun _ _ ↦
      mul_nonneg measureReal_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)
  have hG2_le : G2 ω ≤ G k ω := by
    dsimp only [G2, G]; nlinarith [(hg_bdd k (aliceHist k ω)).1, (hg_bdd k (aliceHist k ω)).2]
  dsimp only [T1, T2L, G2]; nlinarith [mul_nonneg (sq_nonneg (G k ω)) (sq_nonneg (E₀ k ω)),
    mul_le_mul_of_nonneg_right hG2_le hsum_nn]

/-- Freedman upper-tail bound for a predictability-gated centered step sum under `trajLaw`. -/
lemma gatedStep_freedman_ge_le (π : Policy K 𝒴 Dec) (ν : Fin (K + 1) → Measure 𝒴)
    (q : Fin (K + 1) → Measure 𝒵) [∀ x, IsProbabilityMeasure (ν x)]
    [∀ x, IsProbabilityMeasure (q x)] (f : Fin (K + 1) × 𝒴 → ℝ) (hf_meas : Measurable f)
    {C : ℝ} (hC : 0 ≤ C) (hf_bdd : ∀ x, ∀ᵐ y ∂(ν x), |f (x, y)| ≤ C)
    (gate : (k : ℕ) → (Iic k → Fin (K + 1) × 𝒴) → ℝ) (hg_meas : ∀ k, Measurable (gate k))
    (hg_bdd : ∀ k h, 0 ≤ gate k h ∧ gate k h ≤ 1) (T : ℕ) {S : Set (ℕ → StepCoord K 𝒴 𝒵)}
    {v δ : ℝ} (hδ : 0 ≤ δ) (hv : 0 < v)
    (hqv : ∀ ω : ℕ → StepCoord K 𝒴 𝒵, (∑ k ∈ Finset.range T, gate k (aliceHist k ω) *
      ∑ x : Fin (K + 1), (π.effectiveCtrl k (aliceHist k ω)).real {x} *
        ∫ y, f (x, y) ^ 2 ∂(ν x)) ≤ v)
    (hS : ∀ᵐ ω ∂(trajLaw π ν q), ω ∈ S → δ ≤ ∑ k ∈ Finset.range T, gate k (aliceHist k ω) *
      ((∑ x : Fin (K + 1), (π.effectiveCtrl k (aliceHist k ω)).real {x} *
        ∫ y, f (x, y) ∂(ν x)) - f ((ω (k + 1)).1, (ω (k + 1)).2.1))) :
    (trajLaw π ν q).real S ≤ Real.exp (-δ ^ 2 / (2 * (v + 2 * C * δ / 3))) := by
  let μ := trajLaw π ν q; let ℱ := Filtration.piLE (X := fun _ : ℕ ↦ StepCoord K 𝒴 𝒵)
  let M : ℕ → (ℕ → StepCoord K 𝒴 𝒵) → ℝ := fun t ω ↦ ∑ k ∈ Finset.range t,
    gate k (aliceHist k ω) * ((∑ x : Fin (K + 1),
      (π.effectiveCtrl k (aliceHist k ω)).real {x} * ∫ y, f (x, y) ∂(ν x)) -
      f ((ω (k + 1)).1, (ω (k + 1)).2.1))
  obtain ⟨hM, hM0, hL2, hinc, hqv_step⟩ := gatedStep_martingale_and_qv π ν q f hf_meas hC hf_bdd
    gate hg_meas hg_bdd
  have hpq : ∀ᵐ ω ∂μ, predictableQuadVariation M ℱ μ T ω ≤ v :=
    (ae_all_iff.mpr hqv_step).mono fun ω hω ↦ by
      rw [predictableQuadVariation_def]; exact (Finset.sum_le_sum fun k _ ↦ hω k).trans (hqv ω)
  have hsub : ∀ᵐ ω ∂μ, ω ∈ S →
      ω ∈ {ω | ∃ t : ℕ, δ ≤ M t ω ∧ predictableQuadVariation M ℱ μ t ω ≤ v} :=
    (hpq.and hS).mono fun ω ⟨hpqω, hsω⟩ hω ↦ ⟨T, hsω hω, hpqω⟩
  have hmono :
      μ.real S ≤ μ.real {ω | ∃ t, δ ≤ M t ω ∧ predictableQuadVariation M ℱ μ t ω ≤ v} := by
    simp only [Measure.real_def]
    exact ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono_ae hsub)
  exact hmono.trans (freedman_supermartingale_ge_le hM.supermartingale hM0 hL2 (by positivity)
    (fun k ↦ (hinc k).mono fun _ hω ↦ (le_abs_self _).trans hω) hδ hv)

/-- Nonnegativity, integral representation, and upper bound of `(klDiv μ ν).toReal` under bounded
log-likelihood ratio. -/
lemma toReal_klDiv_eq_integral_llr_and_le {μ ν : Measure 𝒴}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hfin : klDiv μ ν ≠ ∞) {M : ℝ} (hbdd : ∀ᵐ y ∂μ, |llr μ ν y| ≤ M) :
    0 ≤ (klDiv μ ν).toReal ∧ (klDiv μ ν).toReal = ∫ y, llr μ ν y ∂μ ∧ (klDiv μ ν).toReal ≤ M := by
  have heq : (klDiv μ ν).toReal = ∫ y, llr μ ν y ∂μ :=
    toReal_klDiv_of_measure_eq (klDiv_ne_top_iff.mp hfin).1 (by simp)
  refine ⟨ENNReal.toReal_nonneg, heq, heq ▸ (integral_mono_ae (klDiv_ne_top_iff.mp hfin).2
    (integrable_const _) (by filter_upwards [hbdd] with y hy; exact (le_abs_self _).trans hy)
      |>.trans_eq (by simp))⟩

/-- Second-moment versus KL-divergence domination across finite action channels under bounded
log-likelihood ratio. -/
lemma integrable_llr_sq_le_mul_klDiv (ν ν' : Fin (K + 1) → Measure 𝒴)
    [∀ x, IsProbabilityMeasure (ν x)] [∀ x, IsProbabilityMeasure (ν' x)]
    (hfin : ∀ x, klDiv (ν x) (ν' x) ≠ ∞) {M : ℝ} (hM_pos : 0 < M)
    (hbdd : ∀ x, ∀ᵐ y ∂(ν x), |llr (ν x) (ν' x) y| ≤ M) :
    ∃ C_var : ℝ, 0 < C_var ∧ ∀ x : Fin (K + 1),
      ∫ y, (llr (ν x) (ν' x) y) ^ 2 ∂(ν x) ≤ C_var * (klDiv (ν x) (ν' x)).toReal := by
  classical
  let S : Finset (Fin (K + 1)) := Finset.univ.filter fun x ↦ klDiv (ν x) (ν' x) ≠ 0
  have hsq_le : ∀ x, ∫ y, (llr (ν x) (ν' x) y) ^ 2 ∂(ν x) ≤ M ^ 2 := fun x ↦ by
    have h2 : ∀ᵐ y ∂(ν x), (llr (ν x) (ν' x) y) ^ 2 ≤ M ^ 2 := (hbdd x).mono fun y hy ↦ by
      rw [← sq_abs]; exact sq_le_sq' (by linarith [abs_nonneg (llr (ν x) (ν' x) y)]) hy
    have hint := Integrable.of_bound ((measurable_llr _ _).pow_const 2).aestronglyMeasurable
      (M ^ 2) (h2.mono fun _ hy ↦ by rwa [Real.norm_of_nonneg (sq_nonneg _)])
    exact (integral_mono_ae hint (integrable_const _) h2).trans_eq (by simp)
  have hzero : ∀ x, x ∉ S → ∫ y, (llr (ν x) (ν' x) y) ^ 2 ∂(ν x) ≤
      0 * (klDiv (ν x) (ν' x)).toReal := fun x hxS ↦ by
    have hx0 : klDiv (ν x) (ν' x) = 0 := by
      by_contra hne; exact hxS (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hne⟩)
    rw [klDiv_eq_zero_iff.mp hx0, zero_mul]
    have hae : (fun y ↦ (llr (ν' x) (ν' x) y) ^ 2) =ᵐ[ν' x] 0 :=
      (llr_self (ν' x)).mono fun _ hy ↦ by simp [hy]
    simp [integral_congr_ae hae]
  by_cases hS : S.Nonempty
  · let d_min : ℝ := S.inf' hS fun x ↦ (klDiv (ν x) (ν' x)).toReal
    have hd_pos : 0 < d_min := (Finset.lt_inf'_iff _).mpr fun x hx ↦
      ENNReal.toReal_pos (Finset.mem_filter.mp hx).2 (hfin x)
    refine ⟨M ^ 2 / d_min, div_pos (sq_pos_of_pos hM_pos) hd_pos, fun x ↦ ?_⟩
    by_cases hxS : x ∈ S
    · exact (hsq_le x).trans ((show M ^ 2 = (M ^ 2 / d_min) * d_min by
        field_simp [hd_pos.ne']).trans_le
        (mul_le_mul_of_nonneg_left (Finset.inf'_le (fun y ↦ (klDiv (ν y) (ν' y)).toReal) hxS)
          (div_nonneg (sq_pos_of_pos hM_pos).le hd_pos.le)))
    · exact (hzero x hxS).trans (by rw [zero_mul]; positivity)
  · refine ⟨1, zero_lt_one, fun x ↦ ?_⟩
    exact (hzero x fun hx ↦ hS ⟨x, hx⟩).trans (by rw [zero_mul]; positivity)

omit [MeasurableSpace 𝒵] in
/-- Decomposition of `pathLLR` into round `0` plus subsequent steps `1 .. r`. -/
lemma pathLLR_eq_step_add_sum (ν : Θ → Fin (K + 1) → Measure 𝒴) (θ θ' : Θ) (r : ℕ)
    (ω : ℕ → StepCoord K 𝒴 𝒵) : pathLLR ν θ θ' r (aliceHist r ω) =
    stepLLR ν θ θ' ((ω 0).1, (ω 0).2.1) +
      ∑ k ∈ Finset.range r, stepLLR ν θ θ' ((ω (k + 1)).1, (ω (k + 1)).2.1) := by
  have heq : (∑ i : Iic r, stepLLR ν θ θ' (aliceHist r ω i)) =
      ∑ k ∈ Finset.range (r + 1), stepLLR ν θ θ' ((ω k).1, (ω k).2.1) := by
    rw [show Finset.range (r + 1) = Finset.Iic r from by ext k; simp,
      ← Finset.sum_coe_sort (Finset.Iic r)]
    exact Finset.sum_congr rfl fun _ _ ↦ rfl
  rw [pathLLR_def, heq, Finset.sum_range_succ', add_comm]
private lemma mul_measureReal_le_integral_of_nonneg {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {f : Ω → ℝ} {s : Set Ω} (hs : MeasurableSet s)
    (hf0 : 0 ≤ᵐ[μ] f) (hf_int : Integrable f μ) {c : ℝ}
    (hcs : ∀ᵐ ω ∂μ, ω ∈ s → c ≤ f ω) : c * μ.real s ≤ ∫ ω, f ω ∂μ := by
  have hle : s.indicator (fun _ ↦ c) ≤ᵐ[μ] f := (hf0.and hcs).mono fun ω ⟨h0, hcω⟩ ↦ by
    by_cases hω : ω ∈ s; · simp [hω, hcω hω]
    · have h0' : 0 ≤ f ω := h0; simp [hω, h0']
  exact (by rw [integral_indicator hs, setIntegral_const, smul_eq_mul, mul_comm] :
    c * μ.real s = ∫ ω, s.indicator (fun _ ↦ c) ω ∂μ).trans_le
      (integral_mono_ae ((integrable_const c).indicator hs) hf_int hle)

/-- Exponential supermartingale bound on the joint event that `pathLLR ν θ θ' r ≤ Γ` while
cumulative expected one-step KL drift up to round `r` is at least `D`. -/
lemma pathLLR_le_and_cumDrift_ge_prob_le (ν : Θ → Fin (K + 1) → Measure 𝒴)
    (q : Θ → Fin (K + 1) → Measure 𝒵) [∀ θ x, IsProbabilityMeasure (ν θ x)]
    [∀ θ x, IsProbabilityMeasure (q θ x)] (θ θ' : Θ) (hkl_fin : ∀ x, klDiv (ν θ x) (ν θ' x) ≠ ∞)
    {M : ℝ} (hM_pos : 0 < M) (hM_bdd : ∀ x, ∀ᵐ y ∂(ν θ x), |llr (ν θ x) (ν θ' x) y| ≤ M) :
    ∃ lam : ℝ, 0 < lam ∧ ∀ (π : Policy K 𝒴 Dec) (D Γ : ℝ) (r : ℕ), 0 ≤ D →
      (trajLaw π (ν θ) (q θ)).real {ω | pathLLR ν θ θ' r (aliceHist r ω) ≤ Γ ∧
        D ≤ ∑ k ∈ Finset.range r, ∑ x : Fin (K + 1),
          (π.effectiveCtrl k (aliceHist k ω)).real {x} * (klDiv (ν θ x) (ν θ' x)).toReal} ≤
        Real.exp (lam * (M + Γ) - (lam / 2) * D) := by
  obtain ⟨C_var, hC_pos, hC_le⟩ :=
    integrable_llr_sq_le_mul_klDiv (ν θ) (ν' := ν θ') hkl_fin hM_pos hM_bdd
  let lam : ℝ := min (3 / (4 * M)) (1 / (2 * (C_var + 1)))
  have hlam_pos : 0 < lam := lt_min (by positivity) (by positivity)
  have hlam_2M : lam * (2 * M) ≤ 3 / 2 := (mul_le_mul_of_nonneg_right (min_le_left _ _)
    (by positivity)).trans_eq (by field_simp [hM_pos.ne']; ring)
  have hlam_2M_lt : lam * (2 * M) < 3 := lt_of_le_of_lt hlam_2M (by norm_num)
  have hcum_le : freedmanCumulant (2 * M) lam * C_var ≤ lam / 2 := by
    have hfc : freedmanCumulant (2 * M) lam ≤ lam ^ 2 := by
      rw [freedmanCumulant_def, div_le_iff₀ (by linarith)]; nlinarith [sq_nonneg lam]
    have hlam_C : lam * C_var ≤ 1 / 2 := (mul_le_mul_of_nonneg_right (min_le_right _ _)
      hC_pos.le).trans ((mul_le_mul_of_nonneg_left (by linarith : C_var ≤ C_var + 1)
        (by positivity)).trans_eq (by field_simp [show C_var + 1 ≠ 0 by linarith]))
    nlinarith
  refine ⟨lam, hlam_pos, fun π D Γ r _ ↦ ?_⟩
  let μ := trajLaw π (ν θ) (q θ); let ℱ := Filtration.piLE (X := fun _ : ℕ ↦ StepCoord K 𝒴 𝒵)
  obtain ⟨hM_mart, hM0, hM_L2, hM_inc, hstep_qv⟩ := gatedStep_martingale_and_qv π (ν θ) (q θ)
    (stepLLR ν θ θ') (measurable_stepLLR ν θ θ') hM_pos.le hM_bdd (fun _ _ ↦ 1)
    (fun _ ↦ measurable_const) (fun _ _ ↦ ⟨zero_le_one, le_rfl⟩)
  have hkl_props (x : Fin (K + 1)) :=
    (⟨ENNReal.toReal_nonneg, (toReal_klDiv_eq_integral_llr_and_le (hkl_fin x) (hM_bdd x)).2.1⟩ :
      0 ≤ (klDiv (ν θ x) (ν θ' x)).toReal ∧
        (klDiv (ν θ x) (ν θ' x)).toReal = ∫ y, llr (ν θ x) (ν θ' x) y ∂(ν θ x))
  have hL_ae_bdd := trajLaw_ae_step_y π (ν θ) (q θ) (fun x y ↦ |llr (ν θ x) (ν θ' x) y| ≤ M)
    (fun x ↦ measurableSet_le (continuous_abs.measurable.comp (measurable_llr _ _))
      measurable_const) hM_bdd
  let Estep (k : ℕ) (ω : ℕ → StepCoord K 𝒴 𝒵) : ℝ := ∑ x : Fin (K + 1),
    (π.effectiveCtrl k (aliceHist k ω)).real {x} * (klDiv (ν θ x) (ν θ' x)).toReal
  have hEstep_meas : Measurable fun ω ↦ ∑ k ∈ Finset.range r, Estep k ω :=
    Finset.measurable_sum _ fun k _ ↦ Finset.measurable_sum _ fun x _ ↦
      (((Kernel.measurable_coe (π.effectiveCtrl k)
        (measurableSet_singleton x)).ennreal_toReal).comp (measurable_aliceHist k)).mul_const _
  let Mproc (t : ℕ) (ω : ℕ → StepCoord K 𝒴 𝒵) : ℝ := ∑ k ∈ Finset.range t, 1 *
    ((∑ x : Fin (K + 1), (π.effectiveCtrl k (aliceHist k ω)).real {x} *
      ∫ y, stepLLR ν θ θ' (x, y) ∂(ν θ x)) - stepLLR ν θ θ' ((ω (k + 1)).1, (ω (k + 1)).2.1))
  have hM_pos_inc : ∀ k, ∀ᵐ ω ∂μ, Mproc (k + 1) ω - Mproc k ω ≤ 2 * M := fun k ↦
    (hM_inc k).mono fun _ hω ↦ (le_abs_self _).trans hω
  have hqv_le : ∀ᵐ ω ∂μ, predictableQuadVariation Mproc ℱ μ r ω ≤
      C_var * ∑ k ∈ Finset.range r, Estep k ω :=
    (ae_all_iff.mpr fun k ↦ (hstep_qv k).mono fun ω hω ↦ hω.trans
      (show _ ≤ C_var * Estep k ω from by
        dsimp only; rw [one_mul, Finset.mul_sum]; exact Finset.sum_le_sum fun x _ ↦
          (mul_le_mul_of_nonneg_left (hC_le x) measureReal_nonneg).trans_eq (by ring))).mono
      fun ω hω ↦ by
        rw [predictableQuadVariation_def, Finset.mul_sum]; exact Finset.sum_le_sum fun k _ ↦ hω k
  let S_ev := {ω | pathLLR ν θ θ' r (aliceHist r ω) ≤ Γ ∧ D ≤ ∑ k ∈ Finset.range r, Estep k ω}
  have hcs : ∀ᵐ ω ∂μ, ω ∈ S_ev →
      Real.exp ((lam / 2) * D - lam * (M + Γ)) ≤ freedmanProcess Mproc ℱ μ (2 * M) lam r ω := by
    filter_upwards [hL_ae_bdd, hqv_le] with ω hL hqv ⟨hω_llr, hω_D⟩
    have hL0 : -M ≤ stepLLR ν θ θ' ((ω 0).1, (ω 0).2.1) := (abs_le.mp (hL 0)).1
    have hM_eq : Mproc r ω = (∑ k ∈ Finset.range r, Estep k ω) -
        ∑ k ∈ Finset.range r, stepLLR ν θ θ' ((ω (k + 1)).1, (ω (k + 1)).2.1) := by
      dsimp only [Mproc]; simp_rw [one_mul, Finset.sum_sub_distrib, stepLLR_def]; congr 1
      exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun x _ ↦ by rw [(hkl_props x).2]
    have hS_nn : 0 ≤ ∑ k ∈ Finset.range r, Estep k ω := Finset.sum_nonneg fun k _ ↦
      Finset.sum_nonneg fun x _ ↦ mul_nonneg measureReal_nonneg (hkl_props x).1
    have hqv_term : freedmanCumulant (2 * M) lam * predictableQuadVariation Mproc ℱ μ r ω ≤
        (lam / 2) * ∑ k ∈ Finset.range r, Estep k ω :=
      (mul_le_mul_of_nonneg_left hqv (freedmanCumulant_nonneg hlam_2M_lt)).trans
        (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hcum_le hS_nn)
    rw [freedmanProcess_def, Real.exp_le_exp]
    have hpath_le := pathLLR_eq_step_add_sum ν θ θ' r ω ▸ hω_llr
    have hlam_Mproc : lam * ((∑ k ∈ Finset.range r, Estep k ω) - (M + Γ)) ≤ lam * Mproc r ω :=
      mul_le_mul_of_nonneg_left (by linarith) hlam_pos.le
    linarith [mul_le_mul_of_nonneg_left hω_D (show 0 ≤ lam / 2 by positivity)]
  have hS_meas : MeasurableSet S_ev :=
    (measurableSet_le ((measurable_pathLLR ν θ θ' r).comp (measurable_aliceHist r))
      measurable_const).inter (measurableSet_le measurable_const hEstep_meas)
  have hmarkov := mul_measureReal_le_integral_of_nonneg hS_meas
    (ae_of_all _ (freedmanProcess_nonneg Mproc ℱ μ (2 * M) lam r))
    ((hM_mart.supermartingale.freedmanProcess hM0 hM_L2 (by positivity) hM_pos_inc hlam_pos.le
      hlam_2M_lt).integrable r) hcs
  have hZ_le_one := hM_mart.supermartingale.integral_freedmanProcess_le_one hM0 hM_L2
    (by positivity) hM_pos_inc hlam_pos.le hlam_2M_lt r
  refine ((le_div_iff₀' (Real.exp_pos _)).mpr (hmarkov.trans hZ_le_one)).trans_eq
    (by rw [one_div, ← Real.exp_neg]; congr 1; ring)
private lemma one_sub_exp_neg_ge {x : ℝ} (hx : 0 < x) : x / (1 + x) ≤ 1 - Real.exp (-x) := by
  have h1 : Real.exp (-x) ≤ 1 / (1 + x) := by
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ (by positivity) (by linarith [Real.add_one_le_exp x])
  linarith [show 1 - 1 / (1 + x) = x / (1 + x) by field_simp [show 1 + x ≠ 0 by linarith]; ring]

/-- Stretched-exponential decay `n^γ * exp(-c * n^ε) → 0` as `n → ∞` for `c > 0`, `ε > 0`. -/
lemma tendsto_rpow_mul_exp_neg_rpow {γ c ε : ℝ} (hc : 0 < c) (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ γ * Real.exp (-c * (n : ℝ) ^ ε)) atTop (𝓝 0) := by
  refine ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (γ / ε) c hc).comp
    ((tendsto_rpow_atTop hε).comp tendsto_natCast_atTop_atTop)).congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n _; simp only [Function.comp_apply]
  rw [← Real.rpow_mul (by positivity : (0 : ℝ) ≤ n), mul_div_cancel₀ _ hε.ne']
private lemma lem1_tsum_exp_le {lam_max M c₁ α : ℝ} (hc₁ : 0 < c₁) {n : ℕ} (hn : 1 ≤ n)
    (R₀ : ℕ) {ε : ℝ} (hR₀ : (n : ℝ) ^ (α + ε) ≤ (R₀ : ℝ)) :
    let a_n : ℝ := c₁ / (n : ℝ) ^ α
    (∑' j : ℕ, ENNReal.ofReal (Real.exp (lam_max * M - a_n * ((R₀ + j : ℕ) : ℝ)))) ≤
      ENNReal.ofReal (Real.exp (lam_max * M) * (1 + 1 / c₁ * (n : ℝ) ^ α) *
        Real.exp (-c₁ * (n : ℝ) ^ ε)) := by
  intro a_n; have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have ha_pos : 0 < a_n := div_pos hc₁ (Real.rpow_pos_of_pos hn_pos α)
  let q_n : ℝ := Real.exp (-a_n)
  have hq_lt1 : q_n < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ha_pos)
  have hterm : ∀ j : ℕ, ENNReal.ofReal (Real.exp (lam_max * M - a_n * ((R₀ + j : ℕ) : ℝ))) =
      ENNReal.ofReal (Real.exp (lam_max * M - a_n * (R₀ : ℝ))) * (ENNReal.ofReal q_n) ^ j :=
    fun j ↦ by
      rw [show Real.exp (lam_max * M - a_n * ((R₀ + j : ℕ) : ℝ)) =
          Real.exp (lam_max * M - a_n * (R₀ : ℝ)) * q_n ^ j from by
        push_cast; rw [show lam_max * M - a_n * ((R₀ : ℝ) + (j : ℝ)) =
          (lam_max * M - a_n * (R₀ : ℝ)) + (j : ℝ) * (-a_n) by ring,
          Real.exp_add, Real.exp_nat_mul],
        ENNReal.ofReal_mul (Real.exp_nonneg _), ENNReal.ofReal_pow (Real.exp_nonneg _)]
  simp_rw [hterm, ENNReal.tsum_mul_left, ENNReal.tsum_geometric]; dsimp only [q_n]
  rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (Real.exp_nonneg _),
    ← ENNReal.ofReal_inv_of_pos (sub_pos.mpr hq_lt1), ← ENNReal.ofReal_mul (Real.exp_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hinv_le : (1 - Real.exp (-a_n))⁻¹ ≤ 1 + 1 / c₁ * (n : ℝ) ^ α := by
    have h1 := inv_anti₀ (div_pos ha_pos (by positivity)) (one_sub_exp_neg_ge ha_pos)
    have h2 : (a_n / (1 + a_n))⁻¹ = 1 + 1 / a_n := by field_simp [ha_pos.ne']; ring
    have h3 : 1 / a_n = 1 / c₁ * (n : ℝ) ^ α := by dsimp [a_n]; field_simp [hc₁.ne']
    linarith
  have hexp_le : Real.exp (lam_max * M - a_n * (R₀ : ℝ)) ≤
      Real.exp (lam_max * M) * Real.exp (-c₁ * (n : ℝ) ^ ε) := by
    rw [← Real.exp_add, Real.exp_le_exp]; have hc1_rpow : c₁ * (n : ℝ) ^ ε ≤ a_n * (R₀ : ℝ) :=
      (by dsimp [a_n]; rw [Real.rpow_add hn_pos α ε]
          field_simp [(Real.rpow_pos_of_pos hn_pos α).ne'] :
        c₁ * (n : ℝ) ^ ε = a_n * (n : ℝ) ^ (α + ε)).trans_le
        (mul_le_mul_of_nonneg_left hR₀ ha_pos.le)
    linarith
  exact (mul_le_mul hexp_le hinv_le (inv_nonneg.mpr (sub_pos.mpr hq_lt1).le)
    (by positivity)).trans_eq (by ring)

/-- Mutual KL-drift ML error tail bound: under one-step KL drift `≥ c_drift / n^α` from `P_X n θ`
to every `θ' ≠ θ` and from each `P_X n θ''` (`θ'' ≠ θ`) to `θ''`, the ML error tail past
`n^(α + ε)` decays super-polynomially. -/
theorem lem1_mlWrong_tail_bound_of_mutual_drift [Fintype Θ] [Nonempty Θ]
    (π : ℕ → Policy K 𝒴 Dec) (ν : Θ → Fin (K + 1) → Measure 𝒴) (q : Θ → Fin (K + 1) → Measure 𝒵)
    [∀ θ x, IsProbabilityMeasure (ν θ x)] [∀ θ x, IsProbabilityMeasure (q θ x)]
    (P_X : ℕ → Θ → Measure (Fin (K + 1))) [∀ n θ, IsProbabilityMeasure (P_X n θ)]
    (hML : ∀ n, IsMLControlPolicy (π n) ν (P_X n))
    (hkl_fin : ∀ θ₁ θ₂ x, klDiv (ν θ₁ x) (ν θ₂ x) ≠ ∞) {M : ℝ} (hM_pos : 0 < M)
    (hM_bdd : ∀ θ₁ θ₂ x, ∀ᵐ y ∂(ν θ₁ x), |llr (ν θ₁ x) (ν θ₂ x) y| ≤ M)
    (θ : Θ) {α c_drift : ℝ} (hc_pos : 0 < c_drift) (hdrift_self : ∀ (n : ℕ) (θ' : Θ), θ' ≠ θ →
      c_drift / (n : ℝ) ^ α ≤ ∑ x ∈ Finset.univ.filter (· ≠ 0),
        (P_X n θ).real {x} * (klDiv (ν θ x) (ν θ' x)).toReal)
    (hdrift_other : ∀ (n : ℕ) (θ'' : Θ), θ'' ≠ θ →
      c_drift / (n : ℝ) ^ α ≤ ∑ x ∈ Finset.univ.filter (· ≠ 0),
        (P_X n θ'').real {x} * (klDiv (ν θ x) (ν θ'' x)).toReal) {ε : ℝ} (hε : 0 < ε) (β : ℝ) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ β * (trajLaw (π n).dummyPolicy (ν θ) (q θ)).real
      {ω | ∃ r : ℕ, (n : ℝ) ^ (α + ε) ≤ (r : ℝ) ∧ mlEst ν r (aliceHist r ω) ≠ θ})
      atTop (𝓝 0) := by
  classical
  have hac : ∀ θ₁ θ₂ x, ν θ₁ x ≪ ν θ₂ x := fun θ₁ θ₂ x ↦ (klDiv_ne_top_iff.mp (hkl_fin θ₁ θ₂ x)).1
  let alt : Finset Θ := Finset.univ.filter (· ≠ θ)
  rcases alt.eq_empty_or_nonempty with halt | halt
  · refine tendsto_const_nhds.congr fun n ↦ ?_
    have hemp : {ω : ℕ → StepCoord K 𝒴 𝒵 |
        ∃ r : ℕ, (n : ℝ) ^ (α + ε) ≤ (r : ℝ) ∧ mlEst ν r (aliceHist r ω) ≠ θ} = ∅ :=
      Set.eq_empty_of_forall_notMem fun ω ⟨r, _, hne⟩ ↦ by
        have hm : mlEst ν r (aliceHist r ω) ∈ alt :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩
        simp [halt] at hm
    simp [hemp]
  have ⟨θ'₀, hθ'₀⟩ := halt; let NΘ : ℝ := Fintype.card Θ
  have hNΘ_pos : 0 < NΘ := Nat.cast_pos.mpr Fintype.card_pos
  have hNΘ_ge1 : 1 ≤ NΘ := Nat.one_le_cast.mpr Fintype.card_pos
  have hdrift_le_M : ∀ n : ℕ, c_drift / (n : ℝ) ^ α ≤ M := fun n ↦
    (hdrift_self n θ'₀ (Finset.mem_filter.mp hθ'₀).2).trans
      ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦
        mul_nonneg measureReal_nonneg ENNReal.toReal_nonneg).trans
        ((Finset.sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left
          (toReal_klDiv_eq_integral_llr_and_le (hkl_fin θ θ'₀ x) (hM_bdd θ θ'₀ x)).2.2
          measureReal_nonneg).trans_eq
          (by rw [← Finset.sum_mul, sum_measureReal_singleton, one_mul])))
  have hlam : ∀ θ' : Θ, ∃ lam : ℝ, 0 < lam ∧ ∀ (π₀ : Policy K 𝒴 Dec) (D : ℝ) (m : ℕ), 0 ≤ D →
      (trajLaw π₀ (ν θ) (q θ)).real {ω | pathLLR ν θ θ' m (aliceHist m ω) ≤ 0 ∧
        D ≤ ∑ k ∈ Finset.range m, ∑ x : Fin (K + 1),
          (π₀.effectiveCtrl k (aliceHist k ω)).real {x} * (klDiv (ν θ x) (ν θ' x)).toReal} ≤
        Real.exp (lam * M - (lam / 2) * D) := fun θ' ↦ by
    obtain ⟨lam, hl, hbd⟩ := pathLLR_le_and_cumDrift_ge_prob_le (Dec := Dec) ν q θ θ'
      (hkl_fin θ θ') hM_pos (hM_bdd θ θ')
    exact ⟨lam, hl, fun π₀ D m hD ↦ by simpa only [add_zero] using hbd π₀ D 0 m hD⟩
  choose lam hlam_pos hprob_bd using hlam
  let lam_min := alt.inf' halt lam; let lam_max := alt.sup' halt lam
  have hlam_min_pos : 0 < lam_min := (Finset.lt_inf'_iff _).mpr fun θ' _ ↦ hlam_pos θ'
  have hlam_min_le_max : lam_min ≤ lam_max :=
    (Finset.inf'_le lam hθ'₀).trans (Finset.le_sup' lam hθ'₀)
  let c₁ : ℝ := lam_min * c_drift / (8 * NΘ); have hc₁_pos : 0 < c₁ := by positivity
  let C_pre : ℝ := ((alt.card : ℝ) / c₁) * Real.exp (2 * lam_max * M)
  let g_ub : ℕ → ℝ := fun n ↦ C_pre * ((n : ℝ) ^ (α + β) * Real.exp (-c₁ * (n : ℝ) ^ ε)) +
    (C_pre / c₁) * ((n : ℝ) ^ (2 * α + β) * Real.exp (-c₁ * (n : ℝ) ^ ε))
  have hg_lim : Tendsto g_ub atTop (𝓝 0) := by
    simpa [g_ub] using
      ((tendsto_rpow_mul_exp_neg_rpow hc₁_pos hε (γ := α + β)).const_mul C_pre).add
        ((tendsto_rpow_mul_exp_neg_rpow hc₁_pos hε (γ := 2 * α + β)).const_mul (C_pre / c₁))
  refine squeeze_zero' (Eventually.of_forall fun n ↦ mul_nonneg
    (Real.rpow_nonneg (Nat.cast_nonneg _) _) measureReal_nonneg) ?_ hg_lim
  filter_upwards [eventually_ge_atTop (1 : ℕ), ((tendsto_rpow_atTop hε).comp
    tendsto_natCast_atTop_atTop).eventually_ge_atTop (2 * NΘ * M / c_drift)] with n hn hn_eps
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn_2N : 2 * NΘ ≤ (n : ℝ) ^ (α + ε) := by
    have hα : c_drift / M ≤ (n : ℝ) ^ α := (div_le_iff₀ hM_pos).mpr
      (by linarith [(div_le_iff₀ (Real.rpow_pos_of_pos hn_pos α)).mp (hdrift_le_M n)])
    calc 2 * NΘ = (c_drift / M) * (2 * NΘ * M / c_drift) := by field_simp [hM_pos.ne', hc_pos.ne']
      _ ≤ (n : ℝ) ^ α * (n : ℝ) ^ ε :=
          mul_le_mul hα hn_eps (by positivity) (Real.rpow_nonneg hn_pos.le _)
      _ = (n : ℝ) ^ (α + ε) := (Real.rpow_add hn_pos α ε).symm
  let μ := trajLaw (π n).dummyPolicy (ν θ) (q θ); let R₀ : ℕ := Nat.ceil ((n : ℝ) ^ (α + ε))
  let d_n : ℝ := c_drift / (n : ℝ) ^ α
  have hd_pos : 0 < d_n := div_pos hc_pos (Real.rpow_pos_of_pos hn_pos α)
  let D : ℕ → ℝ := fun r ↦ ((r : ℝ) / (2 * NΘ)) * d_n
  have hD_nn : ∀ r, 0 ≤ D r := fun r ↦ by dsimp [D]; positivity
  let Estep : Θ → ℕ → (ℕ → StepCoord K 𝒴 𝒵) → ℝ := fun θ' k ω ↦ ∑ x : Fin (K + 1),
    ((π n).dummyPolicy.effectiveCtrl k (aliceHist k ω)).real {x} * (klDiv (ν θ x) (ν θ' x)).toReal
  let E_ev : Θ → ℕ → ℕ → Set (ℕ → StepCoord K 𝒴 𝒵) := fun θ' r m ↦
    {ω | pathLLR ν θ θ' m (aliceHist m ω) ≤ 0 ∧ D r ≤ ∑ k ∈ Finset.range m, Estep θ' k ω}
  let U : Set (ℕ → StepCoord K 𝒴 𝒵) :=
    ⋃ θ' ∈ alt, ⋃ j : ℕ, ⋃ m ∈ Finset.range (R₀ + j + 1), E_ev θ' (R₀ + j) m
  have hEstep_nn : ∀ θ' k ω, 0 ≤ Estep θ' k ω := fun θ' k ω ↦
    Finset.sum_nonneg fun x _ ↦ mul_nonneg measureReal_nonneg ENNReal.toReal_nonneg
  have hsub_ae : ∀ᵐ ω ∂μ,
      (∃ r : ℕ, (n : ℝ) ^ (α + ε) ≤ (r : ℝ) ∧ mlEst ν r (aliceHist r ω) ≠ θ) → ω ∈ U := by
    filter_upwards [trajLaw_ae_mlEst_eq_imp_pathLLR_nonpos (π n).dummyPolicy ν q hac θ] with
      ω hω ⟨r, hr, hne⟩
    obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le (Nat.ceil_le.mpr hr)
    have h2_le : 2 ≤ (r : ℝ) / NΘ := (le_div_iff₀ hNΘ_pos).mpr (hn_2N.trans hr)
    let S_fib (θ'' : Θ) : Finset ℕ :=
      (Finset.range r).filter fun k ↦ mlEst ν k (aliceHist k ω) = θ''
    have hcard_sum : (∑ θ'' : Θ, ((S_fib θ'').card : ℝ)) = (r : ℝ) := by
      have hc := Finset.card_eq_sum_card_fiberwise (f := fun k ↦ mlEst ν k (aliceHist k ω))
        (s := Finset.range r) (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)
      exact_mod_cast hc.symm.trans (Finset.card_range r)
    have hpig : ∃ θ'' : Θ, (r : ℝ) / NΘ ≤ ((S_fib θ'').card : ℝ) := by
      by_contra! hlt
      have hs := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun θ'' _ ↦ hlt θ''
      rw [hcard_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hs
      have heq : NΘ * ((r : ℝ) / NΘ) = (r : ℝ) := mul_div_cancel₀ _ hNΘ_pos.ne'
      dsimp only [NΘ] at heq; linarith
    obtain ⟨θ'', hθ''_cnt⟩ := hpig
    have hstep_ml (θ_e θ_a : Θ) (k : ℕ) (hml : mlEst ν k (aliceHist k ω) = θ_e)
        (hdr : d_n ≤ ∑ x ∈ Finset.univ.filter (· ≠ 0),
          (P_X n θ_e).real {x} * (klDiv (ν θ x) (ν θ_a x)).toReal) : d_n ≤ Estep θ_a k ω := by
      dsimp only [Estep]; rw [Policy.effectiveCtrl_dummyPolicy,
        (IsMLControlPolicy_def _ _ _).mp (hML n), hml]
      exact hdr.trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        fun _ _ _ ↦ mul_nonneg measureReal_nonneg ENNReal.toReal_nonneg)
    have hD_sub (θ_a : Θ) (m : ℕ) (T : Finset ℕ) (hTm : T ⊆ Finset.range m)
        (hcard : (r : ℝ) / (2 * NΘ) ≤ (T.card : ℝ)) (hstep : ∀ k ∈ T, d_n ≤ Estep θ_a k ω) :
        D r ≤ ∑ k ∈ Finset.range m, Estep θ_a k ω :=
      (mul_le_mul_of_nonneg_right hcard hd_pos.le).trans
        ((by simp : (T.card : ℝ) * d_n = ∑ _k ∈ T, d_n).trans_le ((Finset.sum_le_sum hstep).trans
          (Finset.sum_le_sum_of_subset_of_nonneg hTm fun k _ _ ↦ hEstep_nn θ_a k ω)))
    by_cases hθ''_eq : θ'' = θ
    · rw [hθ''_eq] at hθ''_cnt; let θ' := mlEst ν r (aliceHist r ω)
      have hdr_sum := hD_sub θ' r (S_fib θ) (Finset.filter_subset _ _)
        (by linarith [show (r : ℝ) / (2 * NΘ) = ((r : ℝ) / NΘ) / 2 by ring])
        fun k hk ↦ hstep_ml θ θ' k (Finset.mem_filter.mp hk).2 (hdrift_self n θ' hne)
      exact Set.mem_biUnion (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
        (Set.mem_iUnion.mpr ⟨j, Set.mem_biUnion (Finset.mem_range.mpr (by omega))
          ⟨hω r θ θ' rfl, hj ▸ hdr_sum⟩⟩)
    · have hcard_ge1 : 1 ≤ (S_fib θ'').card := by
        exact_mod_cast (show (1 : ℝ) ≤ ((S_fib θ'').card : ℝ) by linarith)
      have hS_ne : (S_fib θ'').Nonempty := Finset.card_pos.mp (by omega)
      let m := (S_fib θ'').max' hS_ne; have hm_mem := Finset.max'_mem (S_fib θ'') hS_ne
      have hm_lt : m < r := Finset.mem_range.mp (Finset.mem_filter.mp hm_mem).1
      let S' := (S_fib θ'').erase m
      have hS'_card : (r : ℝ) / (2 * NΘ) ≤ (S'.card : ℝ) := by
        have hc1 : (S'.card : ℝ) = ((S_fib θ'').card : ℝ) - 1 := by
          rw [Finset.card_erase_of_mem hm_mem, Nat.cast_sub hcard_ge1, Nat.cast_one]
        linarith [show (r : ℝ) / (2 * NΘ) = ((r : ℝ) / NΘ) / 2 by ring]
      have hdr_sum := hD_sub θ'' m S' (fun k hk ↦ Finset.mem_range.mpr <|
        lt_of_le_of_ne (Finset.le_max' _ k (Finset.mem_of_mem_erase hk))
          (Finset.mem_erase.mp hk).1) hS'_card fun k hk ↦
        hstep_ml θ'' θ'' k (Finset.mem_filter.mp (Finset.mem_of_mem_erase hk)).2
          (hdrift_other n θ'' hθ''_eq)
      exact Set.mem_biUnion (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hθ''_eq⟩)
        (Set.mem_iUnion.mpr ⟨j, Set.mem_biUnion (Finset.mem_range.mpr (by omega))
          ⟨hω m θ θ'' (Finset.mem_filter.mp hm_mem).2, hj ▸ hdr_sum⟩⟩)
  have hμ_le_U : μ.real
      {ω | ∃ r : ℕ, (n : ℝ) ^ (α + ε) ≤ (r : ℝ) ∧ mlEst ν r (aliceHist r ω) ≠ θ} ≤ μ.real U := by
    simp only [Measure.real_def]
    exact ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono_ae hsub_ae)
  let a_n : ℝ := c₁ / (n : ℝ) ^ α
  have ha_pos : 0 < a_n := div_pos hc₁_pos (Real.rpow_pos_of_pos hn_pos α)
  have ha_le : a_n ≤ lam_max * M := by
    have h1 : lam_min / (8 * NΘ) ≤ lam_max := (div_le_iff₀ (by positivity)).mpr
      (by nlinarith [hlam_min_pos, hlam_min_le_max, hNΘ_ge1])
    exact (by dsimp [a_n, c₁]; ring :
      a_n = (lam_min / (8 * NΘ)) * (c_drift / (n : ℝ) ^ α)).trans_le
        (mul_le_mul h1 (hdrift_le_M n) hd_pos.le (hlam_min_pos.le.trans hlam_min_le_max))
  have hU_enn : μ U ≤ ∑ θ' ∈ alt, ENNReal.ofReal (1 / c₁ * (n : ℝ) ^ α) *
      ∑' j : ℕ, ENNReal.ofReal (Real.exp ((2 * lam_max) * M - a_n * ((R₀ + j : ℕ) : ℝ))) := by
    refine (measure_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun θ' hθ' ↦ ?_)
    rw [← ENNReal.tsum_mul_left]
    refine (measure_iUnion_le _).trans (CompleteLattice.summable.tsum_le_tsum (fun j ↦ ?_)
      CompleteLattice.summable)
    let r := R₀ + j; have hm_bd : ∀ m ∈ Finset.range (r + 1),
        μ (E_ev θ' r m) ≤ ENNReal.ofReal (Real.exp (lam_max * M - 2 * a_n * (r : ℝ))) :=
      fun m _ ↦ by
        rw [← ofReal_measureReal]; refine ENNReal.ofReal_le_ofReal
          ((hprob_bd θ' (π n).dummyPolicy (D r) m (hD_nn r)).trans (Real.exp_le_exp.mpr ?_))
        have hlam_M := mul_le_mul_of_nonneg_right (Finset.le_sup' lam hθ') hM_pos.le
        have h1 : (lam_min / 2) * D r ≤ (lam θ' / 2) * D r := mul_le_mul_of_nonneg_right
          (by dsimp only [lam_min]; linarith [Finset.inf'_le lam hθ']) (hD_nn r)
        have h2 : 2 * a_n * (r : ℝ) = (lam_min / 2) * D r := by
          dsimp [a_n, c₁, D, d_n]
          field_simp [hNΘ_pos.ne', (Real.rpow_pos_of_pos hn_pos α).ne']; ring
        linarith
    refine (measure_biUnion_finset_le _ _).trans ((Finset.sum_le_sum hm_bd).trans ?_)
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hr1_le :
        ((r + 1 : ℕ) : ℝ) ≤ (1 / c₁ * (n : ℝ) ^ α) * Real.exp (a_n * ((r : ℝ) + 1)) := by
      have hdiv : (r : ℝ) + 1 ≤ (1 / a_n) * Real.exp (a_n * ((r : ℝ) + 1)) := by
        rw [one_div, le_inv_mul_iff₀ ha_pos]; linarith [Real.add_one_le_exp (a_n * ((r : ℝ) + 1))]
      have hinv : 1 / a_n = 1 / c₁ * (n : ℝ) ^ α := by dsimp [a_n]; field_simp [hc₁_pos.ne']
      push_cast; rwa [hinv] at hdiv
    refine (mul_le_mul_of_nonneg_right hr1_le (Real.exp_nonneg _)).trans ?_
    rw [mul_assoc, ← Real.exp_add]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by positivity)
  have hU_enn2 : μ U ≤ ENNReal.ofReal
      (C_pre * (n : ℝ) ^ α * (1 + 1 / c₁ * (n : ℝ) ^ α) * Real.exp (-c₁ * (n : ℝ) ^ ε)) := by
    refine hU_enn.trans ((Finset.sum_le_sum fun _ _ ↦ mul_le_mul_of_nonneg_left
      (lem1_tsum_exp_le (lam_max := 2 * lam_max) (M := M) hc₁_pos hn R₀ (Nat.le_ceil _))
        zero_le).trans_eq ?_)
    rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    congr 1; dsimp [C_pre]; ring
  have hU_bd : μ.real U ≤
      C_pre * (n : ℝ) ^ α * (1 + 1 / c₁ * (n : ℝ) ^ α) * Real.exp (-c₁ * (n : ℝ) ^ ε) := by
    have hbd := ENNReal.toReal_mono ENNReal.ofReal_ne_top hU_enn2
    rwa [ENNReal.toReal_ofReal (by positivity)] at hbd
  refine (mul_le_mul_of_nonneg_left (hμ_le_U.trans hU_bd)
    (Real.rpow_nonneg (Nat.cast_nonneg _) _)).trans_eq ?_
  dsimp [g_ub]; rw [Real.rpow_add hn_pos α β, Real.rpow_add hn_pos (2 * α) β,
    show 2 * α = α + α by ring, Real.rpow_add hn_pos α α]; ring

/-- General KL-drift ML error tail bound: when every `P_X n θ''` maintains one-step KL drift at
least `c_drift / n^α` away from every `θ' ≠ θ`, the ML error tail decays super-polynomially. -/
theorem lem1_mlWrong_tail_bound [Fintype Θ] [Nonempty Θ]
    (π : ℕ → Policy K 𝒴 Dec) (ν : Θ → Fin (K + 1) → Measure 𝒴) (q : Θ → Fin (K + 1) → Measure 𝒵)
    [∀ θ x, IsProbabilityMeasure (ν θ x)] [∀ θ x, IsProbabilityMeasure (q θ x)]
    (P_X : ℕ → Θ → Measure (Fin (K + 1))) [∀ n θ, IsProbabilityMeasure (P_X n θ)]
    (hML : ∀ n, IsMLControlPolicy (π n) ν (P_X n))
    (hkl_fin : ∀ θ₁ θ₂ x, klDiv (ν θ₁ x) (ν θ₂ x) ≠ ∞) {M : ℝ} (hM_pos : 0 < M)
    (hM_bdd : ∀ θ₁ θ₂ x, ∀ᵐ y ∂(ν θ₁ x), |llr (ν θ₁ x) (ν θ₂ x) y| ≤ M)
    (θ : Θ) {α c_drift : ℝ} (hc_pos : 0 < c_drift) (hdrift : ∀ (n : ℕ) (θ'' θ' : Θ), θ' ≠ θ →
      c_drift / (n : ℝ) ^ α ≤ ∑ x ∈ Finset.univ.filter (· ≠ 0),
        (P_X n θ'').real {x} * (klDiv (ν θ x) (ν θ' x)).toReal) {ε : ℝ} (hε : 0 < ε) (β : ℝ) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ β * (trajLaw (π n).dummyPolicy (ν θ) (q θ)).real
      {ω | ∃ r : ℕ, (n : ℝ) ^ (α + ε) ≤ (r : ℝ) ∧ mlEst ν r (aliceHist r ω) ≠ θ})
      atTop (𝓝 0) :=
  lem1_mlWrong_tail_bound_of_mutual_drift π ν q P_X hML hkl_fin hM_pos hM_bdd θ hc_pos
    (fun n θ' hθ' ↦ hdrift n θ θ' hθ') (fun n θ'' hθ'' ↦ hdrift n θ'' θ'' hθ'') hε β

/-- Active-arm ML error tail bound: when active arms `x ≠ 0` distinguish `θ₁ ≠ θ₂` and `P_X n θ''`
puts mass `≥ c_lo / n^α` on `x ≠ 0`, the ML error tail decays super-polynomially. -/
theorem lem1_mlWrong_tail_bound_of_actionProb_ge [Fintype Θ] [Nonempty Θ]
    (π : ℕ → Policy K 𝒴 Dec) (ν : Θ → Fin (K + 1) → Measure 𝒴) (q : Θ → Fin (K + 1) → Measure 𝒵)
    [∀ θ x, IsProbabilityMeasure (ν θ x)] [∀ θ x, IsProbabilityMeasure (q θ x)]
    (P_X : ℕ → Θ → Measure (Fin (K + 1))) [∀ n θ, IsProbabilityMeasure (P_X n θ)]
    (hML : ∀ n, IsMLControlPolicy (π n) ν (P_X n))
    (hkl_fin : ∀ θ₁ θ₂ x, klDiv (ν θ₁ x) (ν θ₂ x) ≠ ∞)
    (hkl_pos : ∀ θ₁ θ₂, θ₁ ≠ θ₂ → ∀ x ≠ 0, 0 < klDiv (ν θ₁ x) (ν θ₂ x))
    {M : ℝ} (hM_pos : 0 < M) (hM_bdd : ∀ θ₁ θ₂ x, ∀ᵐ y ∂(ν θ₁ x), |llr (ν θ₁ x) (ν θ₂ x) y| ≤ M)
    (θ : Θ) {α c_lo : ℝ} (hc_pos : 0 < c_lo) (hact : ∀ (n : ℕ) (θ'' : Θ),
      c_lo / (n : ℝ) ^ α ≤ ∑ x ∈ Finset.univ.filter (· ≠ 0), (P_X n θ'').real {x})
    {ε : ℝ} (hε : 0 < ε) (β : ℝ) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ β * (trajLaw (π n).dummyPolicy (ν θ) (q θ)).real
      {ω | ∃ r : ℕ, (n : ℝ) ^ (α + ε) ≤ (r : ℝ) ∧ mlEst ν r (aliceHist r ω) ≠ θ})
      atTop (𝓝 0) := by
  classical
  let alt : Finset Θ := Finset.univ.filter (· ≠ θ)
  let nonNullActs : Finset (Fin (K + 1)) := Finset.univ.filter (· ≠ 0)
  by_cases halt : alt.Nonempty
  · have hact_ne : nonNullActs.Nonempty := by
      by_contra hem; rw [Finset.not_nonempty_iff_eq_empty] at hem; have h1 := hact 1 θ
      change c_lo / ((1 : ℕ) : ℝ) ^ α ≤ ∑ x ∈ nonNullActs, (P_X 1 θ).real {x} at h1
      rw [hem, Finset.sum_empty, Nat.cast_one, Real.one_rpow, div_one] at h1; linarith
    let pairs := alt ×ˢ nonNullActs
    let d_min := pairs.inf' (halt.product hact_ne) fun p ↦ (klDiv (ν θ p.2) (ν p.1 p.2)).toReal
    have hd_pos : 0 < d_min := (Finset.lt_inf'_iff _).mpr fun p hp ↦
      ENNReal.toReal_pos (hkl_pos θ p.1 (Finset.mem_filter.mp (Finset.mem_product.mp hp).1).2.symm
        p.2 (Finset.mem_filter.mp (Finset.mem_product.mp hp).2).2).ne' (hkl_fin θ p.1 p.2)
    refine lem1_mlWrong_tail_bound π ν q P_X hML hkl_fin hM_pos hM_bdd θ
      (mul_pos hc_pos hd_pos) (fun n θ'' θ' hθ' ↦ ?_) hε β
    have hθ'm : θ' ∈ alt := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hθ'⟩
    calc (c_lo * d_min) / (n : ℝ) ^ α = (c_lo / (n : ℝ) ^ α) * d_min := by ring
      _ ≤ (∑ x ∈ nonNullActs, (P_X n θ'').real {x}) * d_min :=
          mul_le_mul_of_nonneg_right (hact n θ'') hd_pos.le
      _ = ∑ x ∈ nonNullActs, (P_X n θ'').real {x} * d_min := Finset.sum_mul _ _ _
      _ ≤ ∑ x ∈ nonNullActs, (P_X n θ'').real {x} * (klDiv (ν θ x) (ν θ' x)).toReal :=
          Finset.sum_le_sum fun x hx ↦ mul_le_mul_of_nonneg_left
            (Finset.inf'_le (s := pairs) (b := (θ', x))
              (fun p : Θ × Fin (K + 1) ↦ (klDiv (ν θ p.2) (ν p.1 p.2)).toReal)
              (Finset.mem_product.mpr ⟨hθ'm, hx⟩)) measureReal_nonneg
  · exact lem1_mlWrong_tail_bound π ν q P_X hML hkl_fin hM_pos hM_bdd θ zero_lt_one
      (fun _ _ θ' hθ' ↦ absurd ⟨θ', Finset.mem_filter.mpr ⟨Finset.mem_univ _, hθ'⟩⟩ halt) hε β
private lemma lintegral_compProd_obsKernel_rnDeriv (μ_x : Measure (Fin (K + 1)))
    (ν : Θ → Fin (K + 1) → Measure 𝒴) (q : Θ → Fin (K + 1) → Measure 𝒵)
    [∀ θ x, IsProbabilityMeasure (ν θ x)] [∀ θ x, IsProbabilityMeasure (q θ x)]
    (θ θ' : Θ) (hac : ∀ x, ν θ x ≪ ν θ' x) {g : Fin (K + 1) × 𝒴 → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ s : StepCoord K 𝒴 𝒵, g (s.1, s.2.1) ∂(μ_x ⊗ₘ obsKernel (ν θ) (q θ)) =
      ∫⁻ s : StepCoord K 𝒴 𝒵, (ν θ s.1).rnDeriv (ν θ' s.1) s.2.1 * g (s.1, s.2.1)
        ∂(μ_x ⊗ₘ obsKernel (ν θ') (q θ')) := by
  have hpA : Measurable fun s : StepCoord K 𝒴 𝒵 ↦ (s.1, s.2.1) :=
    measurable_fst.prodMk (measurable_fst.comp measurable_snd)
  have hrn : Measurable fun xy : Fin (K + 1) × 𝒴 ↦ (ν θ xy.1).rnDeriv (ν θ' xy.1) xy.2 :=
    measurable_fin_apply _ fun _ ↦ Measure.measurable_rnDeriv _ _
  rw [Measure.lintegral_compProd (show Measurable fun s : StepCoord K 𝒴 𝒵 ↦ g (s.1, s.2.1) from
      hg.comp hpA), Measure.lintegral_compProd (show Measurable fun s : StepCoord K 𝒴 𝒵 ↦
      (ν θ s.1).rnDeriv (ν θ' s.1) s.2.1 * g (s.1, s.2.1) from (hrn.comp hpA).mul (hg.comp hpA))]
  refine lintegral_congr fun x ↦ ?_
  rw [obsKernel_apply, obsKernel_apply]; dsimp only
  rw [lintegral_prod _ (show Measurable fun b : 𝒴 × 𝒵 ↦ g (x, b.1) from
      hg.comp (measurable_const.prodMk measurable_fst)).aemeasurable,
    lintegral_prod _ (show Measurable fun b : 𝒴 × 𝒵 ↦
      (ν θ x).rnDeriv (ν θ' x) b.1 * g (x, b.1) from
        ((Measure.measurable_rnDeriv (ν θ x) (ν θ' x)).comp measurable_fst).mul
          (hg.comp (measurable_const.prodMk measurable_fst))).aemeasurable]
  simp only [lintegral_const, measure_univ, mul_one]
  exact (MeasureTheory.lintegral_rnDeriv_mul (hac x) (show Measurable fun y : 𝒴 ↦ g (x, y) from
    hg.comp (measurable_const.prodMk measurable_id)).aemeasurable).symm
private lemma measurable_lintegral_compProd_obsKernel {α : Type*} [MeasurableSpace α]
    (κ : Kernel α (Fin (K + 1))) (ν₀ : Fin (K + 1) → Measure 𝒴) (q₀ : Fin (K + 1) → Measure 𝒵)
    [∀ x, IsProbabilityMeasure (ν₀ x)] [∀ x, IsProbabilityMeasure (q₀ x)]
    {Ψ : α × (Fin (K + 1) × 𝒴) → ℝ≥0∞} (hΨ : Measurable Ψ) :
    Measurable fun a ↦ ∫⁻ s : StepCoord K 𝒴 𝒵, Ψ (a, (s.1, s.2.1)) ∂(κ a ⊗ₘ obsKernel ν₀ q₀) := by
  have hpA : Measurable fun s : StepCoord K 𝒴 𝒵 ↦ (s.1, s.2.1) :=
    measurable_fst.prodMk (measurable_fst.comp measurable_snd)
  have hsum : (fun a ↦ ∫⁻ s : StepCoord K 𝒴 𝒵, Ψ (a, (s.1, s.2.1)) ∂(κ a ⊗ₘ obsKernel ν₀ q₀)) =
      fun a ↦ ∑ x : Fin (K + 1), (∫⁻ y, Ψ (a, (x, y)) ∂(ν₀ x)) * κ a {x} := by
    funext a; rw [Measure.lintegral_compProd (show Measurable fun s : StepCoord K 𝒴 𝒵 ↦
      Ψ (a, (s.1, s.2.1)) from hΨ.comp (measurable_const.prodMk hpA)), lintegral_fintype]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [obsKernel_apply]; dsimp only; rw [lintegral_prod _
      (show Measurable fun b : 𝒴 × 𝒵 ↦ Ψ (a, (x, b.1)) from
        hΨ.comp (measurable_const.prodMk (measurable_const.prodMk measurable_fst))).aemeasurable]
    simp [lintegral_const, measure_univ]
  rw [hsum]; refine Finset.measurable_sum _ fun x _ ↦ ?_
  have hmΨ : Measurable (Function.uncurry fun (a : α) (y : 𝒴) ↦ Ψ (a, (x, y))) :=
    hΨ.comp (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))
  exact hmΨ.lintegral_prod_right.mul (Kernel.measurable_coe κ (measurableSet_singleton x))
private lemma lintegral_aliceHist_eq_lintegral_rnDeriv
    (π : Policy K 𝒴 Dec) (ν : Θ → Fin (K + 1) → Measure 𝒴) (q : Θ → Fin (K + 1) → Measure 𝒵)
    [∀ θ x, IsProbabilityMeasure (ν θ x)] [∀ θ x, IsProbabilityMeasure (q θ x)]
    (θ θ' : Θ) (hac : ∀ x, ν θ x ≪ ν θ' x) (r : ℕ) :
    ∀ {F : (Iic r → Fin (K + 1) × 𝒴) → ℝ≥0∞}, Measurable F →
      ∫⁻ ω, F (aliceHist r ω) ∂(trajLaw π (ν θ) (q θ)) =
        ∫⁻ ω, (∏ i : Iic r, (ν θ (aliceHist r ω i).1).rnDeriv
          (ν θ' (aliceHist r ω i).1) (aliceHist r ω i).2) * F (aliceHist r ω)
            ∂(trajLaw π (ν θ') (q θ')) := by
  let rn : Fin (K + 1) × 𝒴 → ℝ≥0∞ := fun s ↦ (ν θ s.1).rnDeriv (ν θ' s.1) s.2
  have hrn : Measurable rn := measurable_fin_apply _ fun _ ↦ Measure.measurable_rnDeriv _ _
  induction r with
  | zero =>
    intro F hF; let e₀ := MeasurableEquiv.piUnique (fun _ : Iic 0 ↦ StepCoord K 𝒴 𝒵)
    let i₀ : Iic 0 := ⟨0, Finset.mem_Iic.mpr le_rfl⟩
    let c₀ : Fin (K + 1) × 𝒴 → (Iic 0 → Fin (K + 1) × 𝒴) := fun xy _ ↦ xy
    have hc₀ : Measurable c₀ := Measurable.of_eval fun _ ↦ measurable_id
    have hmap0 : ∀ (θ₀ : Θ) {H : (Iic 0 → Fin (K + 1) × 𝒴) → ℝ≥0∞}, Measurable H →
        ∫⁻ ω, H (aliceHist 0 ω) ∂(trajLaw π (ν θ₀) (q θ₀)) = ∫⁻ s : StepCoord K 𝒴 𝒵,
          H (c₀ (s.1, s.2.1)) ∂(π.initCtrl ⊗ₘ obsKernel (ν θ₀) (q θ₀)) := fun θ₀ H hH ↦ by
      rw [show (fun ω ↦ H (aliceHist 0 ω)) =
        fun ω ↦ (H ∘ alicePrefix 0) (frestrictLe (π := fun _ : ℕ ↦ StepCoord K 𝒴 𝒵) 0 ω) from rfl,
        ← lintegral_map (hH.comp (measurable_alicePrefix 0)) (measurable_frestrictLe 0),
        trajLaw_map_frestrictLe_zero, lintegral_map (hH.comp (measurable_alicePrefix 0))
          e₀.symm.measurable, initStepMeasure_def]
      refine lintegral_congr fun s ↦ congrArg H (funext fun ⟨k, hk⟩ ↦ ?_)
      obtain rfl : k = 0 := Nat.le_zero.mp (Finset.mem_Iic.mp hk)
      rw [alicePrefix_def]; simp [e₀, c₀]
    rw [hmap0 θ hF, lintegral_compProd_obsKernel_rnDeriv π.initCtrl ν q θ θ' hac
        (g := fun xy ↦ F (c₀ xy)) (hF.comp hc₀),
      hmap0 θ' (show Measurable fun a : Iic 0 → Fin (K + 1) × 𝒴 ↦ (∏ i : Iic 0, rn (a i)) * F a
        from (Finset.measurable_prod _ fun i _ ↦ hrn.comp (measurable_pi_apply i)).mul hF)]
    have huniv : (Finset.univ : Finset (Iic 0)) = {i₀} := by
      ext ⟨k, hk⟩; simp only [Finset.mem_univ, Finset.mem_singleton, Subtype.mk.injEq, i₀]
      exact ⟨fun _ ↦ Nat.le_zero.mp (Finset.mem_Iic.mp hk), fun _ ↦ trivial⟩
    refine lintegral_congr fun s ↦ by rw [huniv, Finset.prod_singleton]
  | succ r ih =>
    intro F hF; let eA := prefixStepEquiv r (Fin (K + 1) × 𝒴)
    let pA : StepCoord K 𝒴 𝒵 → Fin (K + 1) × 𝒴 := fun s ↦ (s.1, s.2.1)
    have hpA : Measurable pA := measurable_fst.prodMk (measurable_fst.comp measurable_snd)
    have halice_succ : ∀ ω : ℕ → StepCoord K 𝒴 𝒵,
        aliceHist (r + 1) ω = eA (aliceHist r ω, pA (ω (r + 1))) := fun ω ↦ by
      funext ⟨i, hi⟩; by_cases hir : i ≤ r
      · exact (prefixStepEquiv_apply_of_le
          (aliceHist r ω, pA (ω (r + 1))) (i := ⟨i, hi⟩) hir).symm
      · obtain rfl : i = r + 1 := by have := Finset.mem_Iic.mp hi; omega
        exact (prefixStepEquiv_apply_last (aliceHist r ω, pA (ω (r + 1)))).symm
    have hprod_succ : ∀ (a : Iic r → Fin (K + 1) × 𝒴) (xy : Fin (K + 1) × 𝒴),
        (∏ i : Iic (r + 1), rn (eA (a, xy) i)) = (∏ j : Iic r, rn (a j)) * rn xy := fun a xy ↦ by
      let i_last : Iic (r + 1) := ⟨r + 1, Finset.mem_Iic.mpr le_rfl⟩
      have hle_er : ∀ i ∈ (Finset.univ : Finset (Iic (r + 1))).erase i_last, i.1 ≤ r :=
        fun i hi ↦ by
          have := Finset.mem_Iic.mp i.2
          have : i.1 ≠ r + 1 := fun h ↦ (Finset.mem_erase.mp hi).1 (Subtype.ext h); omega
      rw [← Finset.prod_erase_mul Finset.univ _ (Finset.mem_univ i_last),
        show eA (a, xy) i_last = xy from prefixStepEquiv_apply_last _]; congr 1
      refine Finset.prod_bij (fun i hi ↦ (⟨i.1, Finset.mem_Iic.mpr (hle_er i hi)⟩ : Iic r))
        (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Subtype.ext (Subtype.mk.inj h))
        (fun j _ ↦ ⟨⟨j.1, Finset.mem_Iic.mpr ((Finset.mem_Iic.mp j.2).trans (Nat.le_succ r))⟩,
          Finset.mem_erase.mpr ⟨fun h ↦ by
            have := Finset.mem_Iic.mp j.2; have := Subtype.mk.inj h; omega, Finset.mem_univ _⟩,
          rfl⟩)
        fun i hi ↦ by rw [prefixStepEquiv_apply_of_le _ (hle_er i hi)]
    have hpair_int : ∀ (θ₀ : Θ) {Ψ : (Iic r → Fin (K + 1) × 𝒴) × (Fin (K + 1) × 𝒴) → ℝ≥0∞},
        Measurable Ψ → ∫⁻ ω, Ψ (aliceHist r ω, pA (ω (r + 1))) ∂(trajLaw π (ν θ₀) (q θ₀)) =
          ∫⁻ ω, (∫⁻ s, Ψ (aliceHist r ω, pA s)
            ∂((π.effectiveCtrl r (aliceHist r ω)) ⊗ₘ obsKernel (ν θ₀) (q θ₀)))
              ∂(trajLaw π (ν θ₀) (q θ₀)) := fun θ₀ Ψ hΨ ↦ by
      let μ₀ := trajLaw π (ν θ₀) (q θ₀)
      let pair := fun ω : ℕ → StepCoord K 𝒴 𝒵 ↦ (frestrictLe r ω, ω (r + 1))
      have hpair_m : Measurable pair := (measurable_frestrictLe r).prodMk (measurable_pi_apply _)
      have hmap_p : μ₀.map pair = (μ₀.map (frestrictLe r)) ⊗ₘ stepKernel π (ν θ₀) (q θ₀) r := by
        rw [show μ₀ = trajLaw π (ν θ₀) (q θ₀) from rfl, trajLaw_def,
          ← Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure]
      let Ψ' : (Iic r → StepCoord K 𝒴 𝒵) × StepCoord K 𝒴 𝒵 → ℝ≥0∞ :=
        fun p ↦ Ψ (alicePrefix r p.1, pA p.2)
      have hΨ' : Measurable Ψ' := hΨ.comp
        (((measurable_alicePrefix r).comp measurable_fst).prodMk (hpA.comp measurable_snd))
      rw [show (fun ω ↦ Ψ (aliceHist r ω, pA (ω (r + 1)))) = fun ω ↦ Ψ' (pair ω) from rfl,
        ← lintegral_map hΨ' hpair_m, hmap_p, Measure.lintegral_compProd hΨ']
      let G₀ : (Iic r → Fin (K + 1) × 𝒴) → ℝ≥0∞ := fun a ↦ ∫⁻ s : StepCoord K 𝒴 𝒵,
        Ψ (a, (s.1, s.2.1)) ∂((π.effectiveCtrl r a) ⊗ₘ obsKernel (ν θ₀) (q θ₀))
      have hG_m := measurable_lintegral_compProd_obsKernel (π.effectiveCtrl r) (ν θ₀) (q θ₀) hΨ
      have hinner_eq : (fun h ↦ ∫⁻ s, Ψ' (h, s) ∂(stepKernel π (ν θ₀) (q θ₀) r h)) =
          G₀ ∘ alicePrefix r := by
        funext h; dsimp only [Function.comp_apply, G₀]
        have hΦ : Measurable fun s : StepCoord K 𝒴 𝒵 ↦ Ψ (alicePrefix r h, (s.1, s.2.1)) :=
          hΨ.comp (measurable_const.prodMk hpA)
        rw [stepKernel_def, Kernel.lintegral_compProd _ _ _ hΦ, Measure.lintegral_compProd hΦ,
          Kernel.comap_apply]; simp only [Kernel.comap_apply]
      rw [hinner_eq, lintegral_map (hG_m.comp (measurable_alicePrefix r))
        (measurable_frestrictLe r)]; rfl
    let G : (Iic r → Fin (K + 1) × 𝒴) → ℝ≥0∞ := fun a ↦
      ∫⁻ s, rn (pA s) * F (eA (a, pA s)) ∂((π.effectiveCtrl r a) ⊗ₘ obsKernel (ν θ') (q θ'))
    have hG_meas : Measurable G :=
      measurable_lintegral_compProd_obsKernel (π.effectiveCtrl r) (ν θ') (q θ')
        ((hrn.comp measurable_snd).mul (hF.comp eA.measurable))
    calc ∫⁻ ω, F (aliceHist (r + 1) ω) ∂(trajLaw π (ν θ) (q θ))
      _ = ∫⁻ ω, (F ∘ eA) (aliceHist r ω, pA (ω (r + 1))) ∂(trajLaw π (ν θ) (q θ)) :=
          lintegral_congr fun ω ↦ congrArg F (halice_succ ω)
      _ = ∫⁻ ω, G (aliceHist r ω) ∂(trajLaw π (ν θ) (q θ)) := by
          rw [hpair_int θ (hF.comp eA.measurable)]
          exact lintegral_congr fun ω ↦ lintegral_compProd_obsKernel_rnDeriv _ ν q θ θ' hac
            (g := fun xy ↦ F (eA (aliceHist r ω, xy)))
            (hF.comp (eA.measurable.comp (measurable_const.prodMk measurable_id)))
      _ = ∫⁻ ω, (∏ j : Iic r, rn (aliceHist r ω j)) * G (aliceHist r ω)
            ∂(trajLaw π (ν θ') (q θ')) := ih hG_meas
      _ = ∫⁻ ω, (∏ i : Iic (r + 1), rn (aliceHist (r + 1) ω i)) * F (aliceHist (r + 1) ω)
            ∂(trajLaw π (ν θ') (q θ')) := by
          let Ψ₂ : (Iic r → Fin (K + 1) × 𝒴) × (Fin (K + 1) × 𝒴) → ℝ≥0∞ :=
            fun p ↦ ((∏ j : Iic r, rn (p.1 j)) * rn p.2) * F (eA p)
          have hΨ₂ : Measurable Ψ₂ := (((Finset.measurable_prod _ fun j _ ↦
            hrn.comp ((measurable_pi_apply j).comp measurable_fst)).mul
              (hrn.comp measurable_snd)).mul (hF.comp eA.measurable))
          have hrhs : ∫⁻ ω, (∏ i : Iic (r + 1), rn (aliceHist (r + 1) ω i)) *
              F (aliceHist (r + 1) ω) ∂(trajLaw π (ν θ') (q θ')) =
              ∫⁻ ω, Ψ₂ (aliceHist r ω, pA (ω (r + 1))) ∂(trajLaw π (ν θ') (q θ')) :=
            lintegral_congr fun ω ↦ by dsimp only [Ψ₂]; rw [halice_succ ω, hprod_succ]
          rw [hrhs, hpair_int θ' hΨ₂]; refine lintegral_congr fun ω ↦ ?_
          dsimp only [G, Ψ₂]; have hm_s : Measurable fun s : StepCoord K 𝒴 𝒵 ↦
              rn (pA s) * F (eA (aliceHist r ω, pA s)) :=
            (hrn.comp hpA).mul (hF.comp (eA.measurable.comp (measurable_const.prodMk hpA)))
          rw [← lintegral_const_mul _ hm_s]; exact lintegral_congr fun s ↦ by rw [mul_assoc]

/-- Stopped log-likelihood-ratio change of measure: if `pathLLR ν θ θ' r ≤ -γ` on measurable
stopping predicates `P_stop r` depending on the trajectory prefix, stopping with `P_stop` under
`(ν θ, q θ)` occurs with probability at most `exp(-γ)` times that under `(ν θ', q θ')`. -/
theorem trajLaw_stopped_change_of_measure_le
    (π : Policy K 𝒴 Dec) (ν : Θ → Fin (K + 1) → Measure 𝒴) (q : Θ → Fin (K + 1) → Measure 𝒵)
    [∀ θ x, IsProbabilityMeasure (ν θ x)] [∀ θ x, IsProbabilityMeasure (q θ x)]
    (θ θ' : Θ) (hac : ∀ x, ν θ x ≪ ν θ' x) {γ : ℝ}
    (P_stop : (r : ℕ) → (Iic r → Fin (K + 1) × 𝒴) → Prop)
    (hPm : ∀ r, MeasurableSet {h | P_stop r h})
    (hllr : ∀ r h, P_stop r h → pathLLR ν θ θ' r h ≤ -γ) :
    (trajLaw π (ν θ) (q θ)).real
      {ω | ∃ r : ℕ, π.stopIdx ω = (r : WithTop ℕ) ∧ P_stop r (aliceHist r ω)} ≤
    Real.exp (-γ) * (trajLaw π (ν θ') (q θ')).real
      {ω | ∃ r : ℕ, π.stopIdx ω = (r : WithTop ℕ) ∧ P_stop r (aliceHist r ω)} := by
  let stopAt : (r : ℕ) → (Iic r → Fin (K + 1) × 𝒴) → Prop := fun r a ↦
    π.hasStopped r a = true ∧ ∀ k (hk : k < r), π.stopRule k (restrictPrefix hk.le a) = false
  have hstopAt_iff : ∀ (r : ℕ) (ω : ℕ → StepCoord K 𝒴 𝒵),
      π.stopIdx ω = (r : WithTop ℕ) ↔ stopAt r (aliceHist r ω) := fun r ω ↦ by
    rw [le_antisymm_iff, π.stopIdx_le_iff_hasStopped, ← π.notStoppedBefore_frestrictLe_iff]; rfl
  let B : (r : ℕ) → Set (Iic r → Fin (K + 1) × 𝒴) := fun r ↦ {a | stopAt r a ∧ P_stop r a}
  have hBm : ∀ r, MeasurableSet (B r) := fun r ↦ by
    have hns : {a : Iic r → Fin (K + 1) × 𝒴 |
        ∀ k (hk : k < r), π.stopRule k (restrictPrefix hk.le a) = false} =
        ⋂ k : Fin r, (fun a ↦ π.stopRule k.1 (restrictPrefix k.2.le a)) ⁻¹' {false} := by
      ext a; simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_preimage,
        Set.mem_singleton_iff]
      exact ⟨fun h k ↦ h k.1 k.2, fun h k hk ↦ h ⟨k, hk⟩⟩
    rw [show B r = ({a | π.hasStopped r a = true} ∩
      {a | ∀ k (hk : k < r), π.stopRule k (restrictPrefix hk.le a) = false}) ∩
        {a | P_stop r a} from rfl, hns]
    exact ((π.measurableSet_hasStopped r).inter (MeasurableSet.iInter fun k : Fin r ↦
      ((π.stopRule_measurable k.1).comp
        (measurable_frestrictLe₂ (X := fun _ : ℕ ↦ Fin (K + 1) × 𝒴) k.2.le))
        (measurableSet_singleton false))).inter (hPm r)
  let E (r : ℕ) : Set (ℕ → StepCoord K 𝒴 𝒵) :=
    {ω | π.stopIdx ω = (r : WithTop ℕ) ∧ P_stop r (aliceHist r ω)}
  have hE_eq : ∀ r, E r = aliceHist r ⁻¹' (B r) := fun r ↦ by ext ω; simp [E, B, hstopAt_iff]
  have hEm : ∀ r, MeasurableSet (E r) := fun r ↦ (hE_eq r).symm ▸ measurable_aliceHist r (hBm r)
  have hE_disj : Pairwise (Disjoint on E) := fun r₁ r₂ hne ↦
    Set.disjoint_left.mpr fun ω h1 h2 ↦ hne (WithTop.coe_inj.mp (h1.1.symm.trans h2.1))
  have hEr_le : ∀ r : ℕ, (trajLaw π (ν θ) (q θ)) (E r) ≤
      ENNReal.ofReal (Real.exp (-γ)) * (trajLaw π (ν θ') (q θ')) (E r) := fun r ↦ by
    let F : (Iic r → Fin (K + 1) × 𝒴) → ℝ≥0∞ := (B r).indicator 1
    have hind_eq : (fun ω ↦ F (aliceHist r ω)) = (E r).indicator 1 := by
      ext ω; by_cases hω : ω ∈ E r <;>
        (have hb : (aliceHist r ω ∈ B r) ↔ ω ∈ E r := (Set.ext_iff.mp (hE_eq r) ω).symm
         simp [F, hω, hb.mpr, mt hb.mp])
    rw [← lintegral_indicator_one (hEm r), ← hind_eq,
      lintegral_aliceHist_eq_lintegral_rnDeriv π ν q θ θ' hac r
        (show Measurable F from measurable_const.indicator (hBm r))]
    have hrn_lt := trajLaw_ae_step_y π (ν θ') (q θ') (fun x y ↦ (ν θ x).rnDeriv (ν θ' x) y < ∞)
      (fun x ↦ measurableSet_lt (Measure.measurable_rnDeriv _ _) measurable_const)
      (fun x ↦ Measure.rnDeriv_lt_top (ν θ x) (ν θ' x))
    have hae_le : ∀ᵐ ω ∂(trajLaw π (ν θ') (q θ')),
        (∏ i : Iic r, (ν θ (aliceHist r ω i).1).rnDeriv
          (ν θ' (aliceHist r ω i).1) (aliceHist r ω i).2) * F (aliceHist r ω) ≤
          (E r).indicator (fun _ ↦ ENNReal.ofReal (Real.exp (-γ))) ω := by
      filter_upwards [hrn_lt] with ω hfin; by_cases hω : ω ∈ E r
      · have hb : aliceHist r ω ∈ B r := by rwa [hE_eq r] at hω
        simp only [F, Set.indicator_of_mem hb, Set.indicator_of_mem hω, Pi.one_apply, mul_one]
        let a := aliceHist r ω; let f (i : Iic r) := (ν θ (a i).1).rnDeriv (ν θ' (a i).1) (a i).2
        by_cases h0 : ∃ i : Iic r, f i = 0
        · obtain ⟨i, hi⟩ := h0; rw [Finset.prod_eq_zero (Finset.mem_univ i) hi]; exact zero_le
        · push Not at h0
          have hpos : ∀ i : Iic r, 0 < (f i).toReal :=
            fun i ↦ ENNReal.toReal_pos (h0 i) (hfin i.1).ne
          have hlog : Real.log ((∏ i : Iic r, f i).toReal) = pathLLR ν θ θ' r a := by
            rw [ENNReal.toReal_prod, Real.log_prod (fun i _ ↦ (hpos i).ne'), pathLLR_def]
            exact Finset.sum_congr rfl fun i _ ↦ (congrFun (llr_def _ _) (a i).2).symm
          have hprod_pos : 0 < (∏ i : Iic r, f i).toReal := by
            rw [ENNReal.toReal_prod]; exact Finset.prod_pos fun i _ ↦ hpos i
          rw [← ENNReal.ofReal_toReal (ENNReal.prod_ne_top fun i _ ↦ (hfin i.1).ne)]
          exact ENNReal.ofReal_le_ofReal
            (by rw [← Real.exp_log hprod_pos, Real.exp_le_exp, hlog]; exact hllr r a hb.2)
      · have hb : aliceHist r ω ∉ B r := by rwa [hE_eq r] at hω
        simp [F, hb, hω]
    exact (lintegral_mono_ae hae_le).trans_eq (lintegral_indicator_const (hEm r) _)
  have hiU : {ω | ∃ r : ℕ, π.stopIdx ω = (r : WithTop ℕ) ∧ P_stop r (aliceHist r ω)} =
      ⋃ r : ℕ, E r := by ext ω; simp [E]
  have henn : (trajLaw π (ν θ) (q θ)) (⋃ r, E r) ≤
      ENNReal.ofReal (Real.exp (-γ)) * (trajLaw π (ν θ') (q θ')) (⋃ r, E r) := by
    rw [measure_iUnion hE_disj hEm, measure_iUnion hE_disj hEm, ← ENNReal.tsum_mul_left]
    exact CompleteLattice.summable.tsum_le_tsum hEr_le CompleteLattice.summable
  rw [hiU]; simp only [Measure.real_def]
  exact (ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))
    henn).trans_eq (by rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_nonneg _)])

end Papers.arxiv_2311_12176
