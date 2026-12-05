module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mevan Wijewardena, Michael J. Neely, "A
   Two-Player Resource-Sharing Game with Asymmetric Information", arXiv:2306.08791 (v3),
   https://arxiv.org/abs/2306.08791. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.GameTheory.PotentialGame
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Papers.arxiv_2306_08791.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Integration
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Conditional Utility Disintegration and Potential-Game Equilibrium Convergence

Formalizes Section 2's conditional utility derivations and Section 3's potential-game and
$\epsilon$-Nash equilibrium convergence analysis from `arXiv:2306.08791v3`
(`main_v3.tex`, lines 112–181).

## Source correspondence

- `main_v3.tex` Section 2 (Eqs. 118, 122) and Section 3 (lines 124–181: `eqn:As_rwd`,
  `eqn:Bs_rwd`, `lemma:best_response`, `eqn:A_best_response`, `thm:pot_f`, `eqn:potential`,
  `eqn:pot_f_1`, `eqn:pot_f_2`, and line 181).
-/

public section

namespace Papers.arxiv_2306_08791

open MeasureTheory ProbabilityTheory Finset

section Helpers
private def idxW {n : ℕ} (k : Fin n) : Fin (n + 2) := ⟨k.1, by omega⟩
private def idxUA (n : ℕ) : Fin (n + 2) := ⟨n, by omega⟩
private def idxUB (n : ℕ) : Fin (n + 2) := ⟨n + 1, by omega⟩
private lemma idxW_inj {n : ℕ} {j k : Fin n} (h : idxW j = idxW k) : j = k :=
  Fin.ext (congrArg (Fin.val : Fin (n + 2) → ℕ) h)
private lemma idxW_ne_of_le {n : ℕ} {m : Fin (n + 2)} (hm : n ≤ m.1) (k : Fin n) :
    idxW k ≠ m := fun h ↦ by
  have hv := congrArg (Fin.val : Fin (n + 2) → ℕ) h; simp [idxW] at hv; omega
private lemma sum_sub_half_mul {ι : Type*} (s : Finset ι) (f g h : ι → ℝ)
    (hfg : ∀ k ∈ s, f k - (1 / 2 : ℝ) * g k = h k) :
    (∑ k ∈ s, f k) - (1 / 2 : ℝ) * (∑ k ∈ s, g k) = ∑ k ∈ s, h k := by
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl hfg
private lemma sum_mul_ite_eq {n : ℕ} (f : Fin n → ℝ) (k₀ : Fin n) :
    ∑ k : Fin n, f k * (if k₀ = k then (1 : ℝ) else 0) = f k₀ := by
  have h : ∀ k ∈ Finset.univ, f k * (if k₀ = k then (1 : ℝ) else 0) =
      if k = k₀ then f k₀ else 0 := fun k _ ↦ by
    by_cases hk : k = k₀
    · subst hk; simp
    · simp [hk, Ne.symm hk]
  rw [Finset.sum_congr rfl h, Finset.sum_ite_eq']; simp
private lemma measurable_mul_fun {α : Type*} [MeasurableSpace α] {f g : α → ℝ}
    (hf : Measurable f) (hg : Measurable g) : Measurable (fun a ↦ f a * g a) := hf.mul hg
private lemma measurable_sub_fun {α : Type*} [MeasurableSpace α] {f g : α → ℝ}
    (hf : Measurable f) (hg : Measurable g) : Measurable (fun a ↦ f a - g a) := hf.sub hg
private lemma measurable_comp_fun {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] {g : β → γ} {f : α → β} (hg : Measurable g) (hf : Measurable f) :
    Measurable (fun x ↦ g (f x)) := hg.comp hf
private lemma aesm_mul {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {f g : Ω → ℝ}
    (hf : Measurable f) (hg : Measurable g) : AEStronglyMeasurable (fun ω ↦ f ω * g ω) μ :=
  (hf.mul hg).aestronglyMeasurable
private lemma mem_CAB_of_notMem {n : ℕ} {P : ResourcePartition n} {k : Fin n} (hA : k ∉ P.A)
    (hB : k ∉ P.B) : k ∈ P.C ∪ P.AB := by
  have hk := P.union_eq_univ ▸ Finset.mem_univ k; simp only [Finset.mem_union] at hk ⊢; tauto
end Helpers

variable {n : ℕ} {Ω : Type*}

/-! ### 1. Fixed-`z` Disintegration and Conditional Expectations -/

section FixedZ
variable (P : ResourcePartition n) (W : Fin n → Ω → ℝ)

/-- Reward realization vector with commonly observed coordinates `k ∈ P.AB` fixed to `z`. -/
def substZ (z : P.AB → ℝ) (k : Fin n) (ω : Ω) : ℝ :=
  if hk : k ∈ P.AB then z ⟨k, hk⟩ else W k ω
theorem substZ_def (z : P.AB → ℝ) (k : Fin n) (ω : Ω) :
    substZ P W z k ω = if hk : k ∈ P.AB then z ⟨k, hk⟩ else W k ω := (rfl)
@[simp] theorem substZ_of_mem_AB (z : P.AB → ℝ) {k : Fin n} (hk : k ∈ P.AB) (ω : Ω) :
    substZ P W z k ω = z ⟨k, hk⟩ := by rw [substZ_def]; split_ifs; rfl
@[simp] theorem substZ_of_notMem_AB (z : P.AB → ℝ) {k : Fin n} (hk : k ∉ P.AB) (ω : Ω) :
    substZ P W z k ω = W k ω := by rw [substZ_def]; split_ifs; rfl
@[simp] theorem substZ_self (k : Fin n) (ω : Ω) :
    substZ P W (fun j : P.AB ↦ W j.1 ω) k ω = W k ω := by by_cases hk : k ∈ P.AB <;> simp [hk]
theorem actionA_substZ {P : ResourcePartition n} (gA : StrategyA P) (W : Fin n → Ω → ℝ)
    (UA : Ω → ℝ) (z : P.AB → ℝ) (ω : Ω) :
    actionA gA (substZ P W z) UA ω = gA (UA ω) (fun j : P.A ↦ W j.1 ω) z := by
  rw [actionA_apply, show (fun j : P.A ↦ substZ P W z j.1 ω) = fun j : P.A ↦ W j.1 ω from
      funext fun j ↦ substZ_of_notMem_AB P W z (Finset.disjoint_left.mp P.disjoint_AAB j.2) ω,
    show (fun j : P.AB ↦ substZ P W z j.1 ω) = z from funext fun j ↦ substZ_of_mem_AB P W z j.2 ω]
theorem actionB_substZ {P : ResourcePartition n} (gB : StrategyB P) (W : Fin n → Ω → ℝ)
    (UB : Ω → ℝ) (z : P.AB → ℝ) (ω : Ω) :
    actionB gB (substZ P W z) UB ω = gB (UB ω) (fun j : P.B ↦ W j.1 ω) z := by
  rw [actionB_apply, show (fun j : P.B ↦ substZ P W z j.1 ω) = fun j : P.B ↦ W j.1 ω from
      funext fun j ↦ substZ_of_notMem_AB P W z (Finset.disjoint_left.mp P.disjoint_BAB j.2) ω,
    show (fun j : P.AB ↦ substZ P W z j.1 ω) = z from funext fun j ↦ substZ_of_mem_AB P W z j.2 ω]

/-- Realized utility of player A when commonly observed rewards `Z` are fixed to `z`. -/
noncomputable def pluggedUtilityA (UA UB : Ω → ℝ) (gA : StrategyA P) (gB : StrategyB P)
    (z : P.AB → ℝ) (ω : Ω) : ℝ :=
  utilityA (substZ P W z) (actionA gA (substZ P W z) UA) (actionB gB (substZ P W z) UB) ω
/-- Realized utility of player B when commonly observed rewards `Z` are fixed to `z`. -/
noncomputable def pluggedUtilityB (UA UB : Ω → ℝ) (gA : StrategyA P) (gB : StrategyB P)
    (z : P.AB → ℝ) (ω : Ω) : ℝ :=
  utilityB (substZ P W z) (actionA gA (substZ P W z) UA) (actionB gB (substZ P W z) UB) ω
theorem pluggedUtilityA_def (UA UB : Ω → ℝ) (gA : StrategyA P) (gB : StrategyB P)
    (z : P.AB → ℝ) (ω : Ω) : pluggedUtilityA P W UA UB gA gB z ω = utilityA (substZ P W z)
      (actionA gA (substZ P W z) UA) (actionB gB (substZ P W z) UB) ω := (rfl)
theorem pluggedUtilityB_def (UA UB : Ω → ℝ) (gA : StrategyA P) (gB : StrategyB P)
    (z : P.AB → ℝ) (ω : Ω) : pluggedUtilityB P W UA UB gA gB z ω = utilityB (substZ P W z)
      (actionA gA (substZ P W z) UA) (actionB gB (substZ P W z) UB) ω := (rfl)
theorem pluggedUtilityA_self (UA UB : Ω → ℝ) (gA : StrategyA P) (gB : StrategyB P) (ω : Ω) :
    pluggedUtilityA P W UA UB gA gB (fun j : P.AB ↦ W j.1 ω) ω =
      utilityA W (actionA gA W UA) (actionB gB W UB) ω := by
  simp only [pluggedUtilityA_def, utilityA_def, substZ_self, actionA_apply, actionB_apply]
theorem pluggedUtilityB_self (UA UB : Ω → ℝ) (gA : StrategyA P) (gB : StrategyB P) (ω : Ω) :
    pluggedUtilityB P W UA UB gA gB (fun j : P.AB ↦ W j.1 ω) ω =
      utilityB W (actionA gA W UA) (actionB gB W UB) ω := by
  simp only [pluggedUtilityB_def, utilityB_def, substZ_self, actionA_apply, actionB_apply]
end FixedZ

section MeasurableContext
variable [MeasurableSpace Ω]

private lemma measurable_jointRV {W : Fin n → Ω → ℝ} {UA UB : Ω → ℝ}
    (hW : ∀ k, Measurable (W k)) (hUA : Measurable UA) (hUB : Measurable UB) (i : Fin (n + 2)) :
    Measurable (jointRV W UA UB i) := by
  rcases i with ⟨i, hi⟩
  by_cases h1 : i < n
  · exact (jointRV_of_lt W UA UB ⟨i, h1⟩).symm ▸ hW ⟨i, h1⟩
  · by_cases h2 : i = n
    · subst h2; simpa only [jointRV_left] using hUA
    · have h3 : i = n + 1 := by omega
      subst h3; simpa only [jointRV_right] using hUB
private lemma measurable_ind_eq {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    [DecidableEq α] {f : Ω → α} (hf : Measurable f) (k : α) :
    Measurable (fun ω ↦ if f ω = k then (1 : ℝ) else 0) :=
  Measurable.ite (hf (measurableSet_singleton k)) measurable_const measurable_const
private lemma measurable_action_z {P : ResourcePartition n} {S : Finset (Fin n)}
    {W : Fin n → Ω → ℝ} {U : Ω → ℝ} (hW : ∀ k, Measurable (W k)) (hU : Measurable U)
    (g : ℝ → (S → ℝ) → (P.AB → ℝ) → Fin n)
    (hg : Measurable (fun p : ℝ × (S → ℝ) × (P.AB → ℝ) ↦ g p.1 p.2.1 p.2.2)) (z : P.AB → ℝ) :
    Measurable (fun ω ↦ g (U ω) (fun j : S ↦ W j.1 ω) z) :=
  hg.comp (hU.prodMk ((Measurable.of_eval fun j : S ↦ hW j.1).prodMk measurable_const))
private lemma measurable_proj_ne {S : Finset (Fin n)} {k : Fin n} (hk : ∀ j : S, j.1 ≠ k) :
    Measurable (fun q : ℝ × ℝ × ({j : Fin n // j ≠ k} → ℝ) ↦ fun j : S ↦ q.2.2 ⟨j.1, hk j⟩) :=
  Measurable.of_eval fun j ↦ measurable_comp_fun
    (measurable_pi_apply (⟨j.1, hk j⟩ : {j : Fin n // j ≠ k})) (measurable_snd.comp measurable_snd)
private lemma indepFun_subset_compl {β γ : Type*} [MeasurableSpace β] [MeasurableSpace γ]
    {μ : Measure Ω} {W : Fin n → Ω → ℝ} {UA UB : Ω → ℝ} (hIndep : iIndepFun (jointRV W UA UB) μ)
    (hW : ∀ k, Measurable (W k)) (hUA : Measurable UA) (hUB : Measurable UB)
    (S : Finset (Fin (n + 2))) {f : (S → ℝ) → β} {g : ((Finset.univ \ S : Finset _) → ℝ) → γ}
    (hf : Measurable f) (hg : Measurable g) :
    (fun ω ↦ f fun m ↦ jointRV W UA UB m.1 ω) ⟂ᵢ[μ]
      (fun ω ↦ g fun m ↦ jointRV W UA UB m.1 ω) :=
  (hIndep.indepFun_finset S (Finset.univ \ S) disjoint_sdiff_self_right
    (measurable_jointRV hW hUA hUB)).comp hf hg
private lemma indepFun_obsA_obsB {β γ : Type*} [MeasurableSpace β] [MeasurableSpace γ]
    {μ : Measure Ω} {P : ResourcePartition n} {W : Fin n → Ω → ℝ} {UA UB : Ω → ℝ}
    (hIndep : iIndepFun (jointRV W UA UB) μ) (hW : ∀ k, Measurable (W k))
    (hUA : Measurable UA) (hUB : Measurable UB) {f : ℝ × (P.A → ℝ) → β} {g : ℝ × (P.B → ℝ) → γ}
    (hf : Measurable f) (hg : Measurable g) :
    (fun ω ↦ f (UA ω, fun j : P.A ↦ W j.1 ω)) ⟂ᵢ[μ]
      (fun ω ↦ g (UB ω, fun j : P.B ↦ W j.1 ω)) := by
  let S := insert (idxUA n) (P.A.image idxW); let T := insert (idxUB n) (P.B.image idxW)
  have hdisj : Disjoint S T := by
    rw [Finset.disjoint_left]; intro x hxA hxB
    simp only [S, T, Finset.mem_insert, Finset.mem_image] at hxA hxB
    rcases hxA with rfl | ⟨j, hjA, rfl⟩ <;> rcases hxB with h | ⟨k, hkB, hk⟩
    · exact absurd (congrArg (Fin.val : Fin (n + 2) → ℕ) h) (by simp [idxUA, idxUB])
    · exact idxW_ne_of_le (by simp [idxUA]) k hk
    · exact idxW_ne_of_le (by simp [idxUB]) j h
    · obtain rfl := idxW_inj hk; exact Finset.disjoint_left.mp P.disjoint_AB hjA hkB
  let pA : (S → ℝ) → ℝ × (P.A → ℝ) := fun v ↦ (v ⟨idxUA n, Finset.mem_insert_self _ _⟩,
    fun j ↦ v ⟨idxW j.1, Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ j.2)⟩)
  let pB : (T → ℝ) → ℝ × (P.B → ℝ) := fun v ↦ (v ⟨idxUB n, Finset.mem_insert_self _ _⟩,
    fun j ↦ v ⟨idxW j.1, Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ j.2)⟩)
  have hpA : Measurable pA :=
    (measurable_pi_apply _).prodMk (Measurable.of_eval fun _ ↦ measurable_pi_apply _)
  have hpB : Measurable pB :=
    (measurable_pi_apply _).prodMk (Measurable.of_eval fun _ ↦ measurable_pi_apply _)
  convert (hIndep.indepFun_finset S T hdisj (measurable_jointRV hW hUA hUB)).comp
    (hf.comp hpA) (hg.comp hpB) using 1 <;> ext ω <;> simp [pA, pB, idxUA, idxUB, idxW]
private lemma indepFun_W_rest {β : Type*} [MeasurableSpace β] {μ : Measure Ω}
    {W : Fin n → Ω → ℝ} {UA UB : Ω → ℝ} (hIndep : iIndepFun (jointRV W UA UB) μ)
    (hW : ∀ k, Measurable (W k)) (hUA : Measurable UA) (hUB : Measurable UB) (k : Fin n)
    {f : ℝ × ℝ × ({j : Fin n // j ≠ k} → ℝ) → β} (hf : Measurable f) :
    W k ⟂ᵢ[μ] fun ω ↦ f (UA ω, UB ω, fun j : {j : Fin n // j ≠ k} ↦ W j.1 ω) := by
  let S : Finset (Fin (n + 2)) := {idxW k}
  have hU : ∀ m : Fin (n + 2), n ≤ m.1 → m ∈ Finset.univ \ S := fun m hm ↦ Finset.mem_sdiff.mpr
    ⟨Finset.mem_univ _, Finset.notMem_singleton.mpr (idxW_ne_of_le hm k).symm⟩
  have hW' : ∀ j : {j : Fin n // j ≠ k}, idxW j.1 ∈ Finset.univ \ S := fun j ↦
    Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, Finset.notMem_singleton.mpr fun h ↦ j.2 (idxW_inj h)⟩
  let pT : ((Finset.univ \ S : Finset _) → ℝ) → ℝ × ℝ × ({j : Fin n // j ≠ k} → ℝ) := fun v ↦
    (v ⟨idxUA n, hU _ (by simp [idxUA])⟩, v ⟨idxUB n, hU _ (by simp [idxUB])⟩,
      fun j ↦ v ⟨idxW j.1, hW' j⟩)
  have hpT : Measurable pT := (measurable_pi_apply _).prodMk
    ((measurable_pi_apply _).prodMk (Measurable.of_eval fun _ ↦ measurable_pi_apply _))
  convert indepFun_subset_compl hIndep hW hUA hUB S
    (measurable_pi_apply (⟨idxW k, Finset.mem_singleton_self _⟩ : S)) (hf.comp hpT) using 1 <;>
    ext ω <;> simp [pT, idxW, idxUA, idxUB]
private lemma integrable_substZ {μ : Measure Ω} [IsFiniteMeasure μ] (P : ResourcePartition n)
    {W : Fin n → Ω → ℝ} (hW_int : ∀ k, Integrable (W k) μ) (z : P.AB → ℝ) (k : Fin n) :
    Integrable (substZ P W z k) μ := by
  by_cases hk : k ∈ P.AB
  · exact (integrable_const (z ⟨k, hk⟩)).congr
      (ae_of_all _ fun ω ↦ (substZ_of_mem_AB P W z hk ω).symm)
  · exact (hW_int k).congr (ae_of_all _ fun ω ↦ (substZ_of_notMem_AB P W z hk ω).symm)
private lemma integrable_mul_ind {μ : Measure Ω} {f : Ω → ℝ} (hf : Integrable f μ)
    {p : Ω → Prop} [DecidablePred p] (hp : MeasurableSet {ω | p ω}) :
    Integrable (fun ω ↦ f ω * if p ω then (1 : ℝ) else 0) μ :=
  hf.norm.mono'
    (hf.1.mul (Measurable.ite hp measurable_const measurable_const).aestronglyMeasurable)
    (ae_of_all _ fun ω ↦ by rw [Real.norm_eq_abs, Real.norm_eq_abs]; split_ifs <;> simp)

section Disintegration
variable {μ : Measure Ω} [IsProbabilityMeasure μ] {P : ResourcePartition n} {W : Fin n → Ω → ℝ}
  {UA UB : Ω → ℝ} (hIndep : iIndepFun (jointRV W UA UB) μ) (hW_meas : ∀ k, Measurable (W k))
  (hUA : Measurable UA) (hUB : Measurable UB) (hW_int : ∀ k, Integrable (W k) μ)
include hIndep hW_meas hUA hUB hW_int

private lemma integral_pluggedReward_gen {S : Finset (Fin n)} (hSAB : Disjoint S P.AB) (isA : Bool)
    (g : ℝ → (S → ℝ) → (P.AB → ℝ) → Fin n)
    (hg : Measurable (fun p : ℝ × (S → ℝ) × (P.AB → ℝ) ↦ g p.1 p.2.1 p.2.2)) (z : P.AB → ℝ) :
    ∫ ω, (∑ k : Fin n, substZ P W z k ω * (if g (if isA then UA ω else UB ω)
        (fun j : S ↦ W j.1 ω) z = k then (1 : ℝ) else 0)) ∂μ =
      (∑ k ∈ S, ∫ ω, W k ω * (if g (if isA then UA ω else UB ω) (fun j : S ↦ W j.1 ω) z = k
          then (1 : ℝ) else 0) ∂μ) + ∑ k ∈ Finset.univ \ S, condMeanReward P μ W z k *
          ∫ ω, (if g (if isA then UA ω else UB ω) (fun j : S ↦ W j.1 ω) z = k
            then (1 : ℝ) else 0) ∂μ := by
  have hU : Measurable (fun ω ↦ if isA then UA ω else UB ω) := by cases isA <;> simpa
  have hα := measurable_action_z hW_meas hU g hg z
  rw [integral_finsetSum Finset.univ (f := fun k ω ↦ substZ P W z k ω *
        (if g (if isA then UA ω else UB ω) (fun j : S ↦ W j.1 ω) z = k then (1 : ℝ) else 0))
      (fun k _ ↦ integrable_mul_ind (integrable_substZ P hW_int z k)
        (hα (measurableSet_singleton k))), ← Finset.sum_sdiff (Finset.subset_univ S), add_comm]
  congr 1
  · refine Finset.sum_congr rfl fun k hk ↦ integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
    dsimp only; rw [substZ_of_notMem_AB P W z (Finset.disjoint_left.mp hSAB hk) ω]
  · refine Finset.sum_congr rfl fun k hk ↦ ?_
    by_cases hkAB : k ∈ P.AB
    · simp_rw [substZ_of_mem_AB P W z hkAB, condMeanReward_of_mem_AB P μ W z hkAB]
      exact integral_const_mul _ _
    · simp_rw [substZ_of_notMem_AB P W z hkAB, condMeanReward_of_notMem_AB P μ W z hkAB]
      have hqU : Measurable (fun q : ℝ × ℝ × ({j : Fin n // j ≠ k} → ℝ) ↦
          if isA then q.1 else q.2.1) := by
        cases isA <;> [exact measurable_fst.comp measurable_snd; exact measurable_fst]
      have hqS := measurable_proj_ne fun j : S ↦ ne_of_mem_of_not_mem j.2 (Finset.mem_sdiff.mp hk).2
      have hfm := measurable_ind_eq (hg.comp
        (hqU.prodMk (hqS.prodMk (measurable_const : Measurable fun _ ↦ z)))) k
      exact (indepFun_W_rest hIndep hW_meas hUA hUB k hfm).integral_fun_mul_eq_mul_integral
        (hW_meas k).aestronglyMeasurable (measurable_ind_eq hα k).aestronglyMeasurable

/-- Expected first-order reward of player A conditioned on `Z = z`. -/
theorem integral_pluggedRewardA_eq (gA : StrategyA P) (z : P.AB → ℝ) :
    ∫ ω, (∑ k : Fin n, substZ P W z k ω *
        (if actionA gA (substZ P W z) UA ω = k then (1 : ℝ) else 0)) ∂μ =
      (∑ k ∈ P.A, rewardMassA P μ W UA gA z k) +
        ∑ k ∈ P.Ac, condMeanReward P μ W z k * probA P μ W UA gA z k := by
  have hAc : Finset.univ \ P.A = P.Ac := by ext k; simp [P.mem_Ac_iff]
  simp_rw [actionA_substZ]
  simpa only [↓reduceIte, rewardMassA_def, probA_def, hAc] using integral_pluggedReward_gen
    hIndep hW_meas hUA hUB hW_int P.disjoint_AAB true gA.toFun gA.measurable_toFun z

private theorem integral_pluggedRewardB_eq (gB : StrategyB P) (z : P.AB → ℝ) :
    ∫ ω, (∑ k : Fin n, substZ P W z k ω *
        (if actionB gB (substZ P W z) UB ω = k then (1 : ℝ) else 0)) ∂μ =
      (∑ k ∈ P.B, rewardMassB P μ W UB gB z k) +
        ∑ k ∈ P.Bc, condMeanReward P μ W z k * probB P μ W UB gB z k := by
  have hBc : Finset.univ \ P.B = P.Bc := by ext k; simp [P.mem_Bc_iff]
  simp_rw [actionB_substZ]
  simpa only [Bool.false_eq_true, ↓reduceIte, rewardMassB_def, probB_def, hBc] using
    integral_pluggedReward_gen hIndep hW_meas hUA hUB hW_int P.disjoint_BAB false
      gB.toFun gB.measurable_toFun z

/-- Expected collision reward term conditioned on `Z = z`. -/
theorem integral_pluggedCollision_eq (gA : StrategyA P) (gB : StrategyB P) (z : P.AB → ℝ) :
    ∫ ω, (∑ k : Fin n, substZ P W z k ω *
        (if actionA gA (substZ P W z) UA ω = k then (1 : ℝ) else 0) *
        (if actionB gB (substZ P W z) UB ω = k then 1 else 0)) ∂μ =
      (∑ k ∈ P.A, rewardMassA P μ W UA gA z k * probB P μ W UB gB z k) +
        (∑ k ∈ P.B, probA P μ W UA gA z k * rewardMassB P μ W UB gB z k) +
        ∑ k ∈ P.C ∪ P.AB,
          condMeanReward P μ W z k * probA P μ W UA gA z k * probB P μ W UB gB z k := by
  have hαA := measurable_action_z hW_meas hUA gA.toFun gA.measurable_toFun z
  have hαB := measurable_action_z hW_meas hUB gB.toFun gB.measurable_toFun z
  have hindA : ∀ k, Measurable (fun p : ℝ × (P.A → ℝ) ↦ if gA p.1 p.2 z = k then (1 : ℝ) else 0) :=
    fun k ↦ measurable_ind_eq
      (gA.measurable_toFun.comp (measurable_fst.prodMk (measurable_snd.prodMk measurable_const))) k
  have hindB : ∀ k, Measurable (fun p : ℝ × (P.B → ℝ) ↦ if gB p.1 p.2 z = k then (1 : ℝ) else 0) :=
    fun k ↦ measurable_ind_eq
      (gB.measurable_toFun.comp (measurable_fst.prodMk (measurable_snd.prodMk measurable_const))) k
  simp_rw [actionA_substZ, actionB_substZ]
  rw [integral_finsetSum Finset.univ (f := fun k ω ↦ substZ P W z k ω *
        (if gA (UA ω) (fun j : P.A ↦ W j.1 ω) z = k then (1 : ℝ) else 0) *
        (if gB (UB ω) (fun j : P.B ↦ W j.1 ω) z = k then 1 else 0))
      (fun k _ ↦ integrable_mul_ind (integrable_mul_ind (integrable_substZ P hW_int z k)
        (hαA (measurableSet_singleton k))) (hαB (measurableSet_singleton k))),
    P.sum_eq_sum_A_add_sum_Ac, P.sum_Ac_eq, ← add_assoc]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_
  · refine Finset.sum_congr rfl fun k hk ↦ ?_
    simp_rw [substZ_of_notMem_AB P W z (Finset.disjoint_left.mp P.disjoint_AAB hk),
      rewardMassA_def, probB_def]
    exact (indepFun_obsA_obsB hIndep hW_meas hUA hUB (measurable_mul_fun
      ((measurable_pi_apply (⟨k, hk⟩ : P.A)).comp measurable_snd) (hindA k))
      (hindB k)).integral_fun_mul_eq_mul_integral (aesm_mul (hW_meas k) (measurable_ind_eq hαA k))
      (measurable_ind_eq hαB k).aestronglyMeasurable
  · refine Finset.sum_congr rfl fun k hk ↦ ?_
    simp_rw [substZ_of_notMem_AB P W z (Finset.disjoint_left.mp P.disjoint_BAB hk),
      probA_def, rewardMassB_def]
    have h := (indepFun_obsA_obsB hIndep hW_meas hUA hUB (hindA k) (measurable_mul_fun
      ((measurable_pi_apply (⟨k, hk⟩ : P.B)).comp measurable_snd)
      (hindB k))).integral_fun_mul_eq_mul_integral (measurable_ind_eq hαA k).aestronglyMeasurable
      (aesm_mul (hW_meas k) (measurable_ind_eq hαB k))
    exact (integral_congr_ae
      (ae_of_all _ fun _ ↦ by dsimp only [Function.comp_apply]; ring)).trans h
  · refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hAB := (indepFun_obsA_obsB hIndep hW_meas hUA hUB (hindA k)
      (hindB k)).integral_fun_mul_eq_mul_integral (measurable_ind_eq hαA k).aestronglyMeasurable
      (measurable_ind_eq hαB k).aestronglyMeasurable
    by_cases hkAB : k ∈ P.AB
    · simp_rw [substZ_of_mem_AB P W z hkAB, condMeanReward_of_mem_AB P μ W z hkAB,
        probA_def, probB_def, mul_assoc, integral_const_mul, hAB]
    · have hkC : k ∈ P.C := (Finset.mem_union.mp hk).resolve_right hkAB
      simp_rw [substZ_of_notMem_AB P W z hkAB, condMeanReward_of_notMem_AB P μ W z hkAB,
        probA_def, probB_def, mul_assoc]
      have hqA := measurable_ind_eq (gA.measurable_toFun.comp (measurable_fst.prodMk
        ((measurable_proj_ne (k := k) fun j : P.A ↦ ne_of_mem_of_not_mem j.2
          (Finset.disjoint_right.mp P.disjoint_AC hkC)).prodMk
          (measurable_const : Measurable fun _ ↦ z)))) k
      have hqB := measurable_ind_eq (gB.measurable_toFun.comp ((measurable_fst.comp
        measurable_snd).prodMk ((measurable_proj_ne (k := k) fun j : P.B ↦ ne_of_mem_of_not_mem
          j.2 (Finset.disjoint_right.mp P.disjoint_BC hkC)).prodMk
          (measurable_const : Measurable fun _ ↦ z)))) k
      have hind := (indepFun_W_rest hIndep hW_meas hUA hUB k
        (measurable_mul_fun hqA hqB)).integral_fun_mul_eq_mul_integral
        (hW_meas k).aestronglyMeasurable
        (aesm_mul (measurable_ind_eq hαA k) (measurable_ind_eq hαB k))
      simp only [Function.comp_apply] at hind; rw [hind, hAB]

omit hIndep hW_meas hUA hUB in
private lemma integral_pluggedUtility_sub {αSelf αA αB : Ω → Fin n} (hSelf : Measurable αSelf)
    (hA : Measurable αA) (hB : Measurable αB) (z : P.AB → ℝ) :
    ∫ ω, (∑ k : Fin n, substZ P W z k ω * ((if αSelf ω = k then (1 : ℝ) else 0) -
          (1 / 2 : ℝ) * (if αA ω = k then 1 else 0) * (if αB ω = k then 1 else 0))) ∂μ =
      (∫ ω, ∑ k : Fin n, substZ P W z k ω * (if αSelf ω = k then (1 : ℝ) else 0) ∂μ) -
        (1 / 2 : ℝ) * ∫ ω, ∑ k : Fin n, substZ P W z k ω *
          (if αA ω = k then (1 : ℝ) else 0) * (if αB ω = k then 1 else 0) ∂μ := by
  have h1 : Integrable (fun ω ↦ ∑ k : Fin n, substZ P W z k ω *
      (if αSelf ω = k then (1 : ℝ) else 0)) μ := integrable_finsetSum Finset.univ fun k _ ↦
    integrable_mul_ind (integrable_substZ P hW_int z k) (hSelf (measurableSet_singleton k))
  have h2 : Integrable (fun ω ↦ (1 / 2 : ℝ) * ∑ k : Fin n, substZ P W z k ω *
      (if αA ω = k then (1 : ℝ) else 0) * (if αB ω = k then 1 else 0)) μ :=
    (integrable_finsetSum Finset.univ fun k _ ↦ integrable_mul_ind (integrable_mul_ind
      (integrable_substZ P hW_int z k) (hA (measurableSet_singleton k)))
      (hB (measurableSet_singleton k))).const_mul (1 / 2 : ℝ)
  rw [show (fun ω ↦ ∑ k : Fin n, substZ P W z k ω * ((if αSelf ω = k then (1 : ℝ) else 0) -
        (1 / 2 : ℝ) * (if αA ω = k then 1 else 0) * (if αB ω = k then 1 else 0))) =
      fun ω ↦ (∑ k : Fin n, substZ P W z k ω * (if αSelf ω = k then (1 : ℝ) else 0)) -
        (1 / 2 : ℝ) * ∑ k : Fin n, substZ P W z k ω *
          (if αA ω = k then (1 : ℝ) else 0) * (if αB ω = k then 1 else 0) from funext fun ω ↦ by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring,
    integral_sub h1 h2, integral_const_mul]

/-- Conditional expected utility of player A given `Z = z`. -/
theorem integral_pluggedUtilityA_eq_condUtilityA (gA : StrategyA P) (gB : StrategyB P)
    (z : P.AB → ℝ) :
    ∫ ω, pluggedUtilityA P W UA UB gA gB z ω ∂μ = condUtilityA P μ W UA UB gA gB z := by
  have hαA : Measurable (fun ω ↦ actionA gA (substZ P W z) UA ω) := by
    simpa only [actionA_substZ] using measurable_action_z hW_meas hUA gA.toFun gA.measurable_toFun z
  have hαB : Measurable (fun ω ↦ actionB gB (substZ P W z) UB ω) := by
    simpa only [actionB_substZ] using measurable_action_z hW_meas hUB gB.toFun gB.measurable_toFun z
  simp_rw [pluggedUtilityA_def, utilityA_def]
  rw [integral_pluggedUtility_sub hW_int hαA hαA hαB z,
    integral_pluggedRewardA_eq hIndep hW_meas hUA hUB hW_int gA z,
    integral_pluggedCollision_eq hIndep hW_meas hUA hUB hW_int gA gB z, condUtilityA_def]

/-- Conditional expected utility of player B given `Z = z`. -/
theorem integral_pluggedUtilityB_eq_condUtilityB (gA : StrategyA P) (gB : StrategyB P)
    (z : P.AB → ℝ) :
    ∫ ω, pluggedUtilityB P W UA UB gA gB z ω ∂μ = condUtilityB P μ W UA UB gA gB z := by
  have hαA : Measurable (fun ω ↦ actionA gA (substZ P W z) UA ω) := by
    simpa only [actionA_substZ] using measurable_action_z hW_meas hUA gA.toFun gA.measurable_toFun z
  have hαB : Measurable (fun ω ↦ actionB gB (substZ P W z) UB ω) := by
    simpa only [actionB_substZ] using measurable_action_z hW_meas hUB gB.toFun gB.measurable_toFun z
  simp_rw [pluggedUtilityB_def, utilityB_def]
  rw [integral_pluggedUtility_sub hW_int hαB hαA hαB z,
    integral_pluggedRewardB_eq hIndep hW_meas hUA hUB hW_int gB z,
    integral_pluggedCollision_eq hIndep hW_meas hUA hUB hW_int gA gB z, condUtilityB_def]

omit hIndep hW_meas hUA hUB hW_int in
private lemma condExp_indep_disintegrate {α β : Type*} [mα : MeasurableSpace α]
    [MeasurableSpace β] {Z : Ω → α} {R : Ω → β} (hZ : Measurable Z) (hR : Measurable R)
    (hZR : Z ⟂ᵢ[μ] R) {G : α × β → ℝ} (hG : Measurable G)
    (hG_int : Integrable (fun ω ↦ G (Z ω, R ω)) μ) :
    μ[fun ω ↦ G (Z ω, R ω) | mα.comap Z] =ᵐ[μ] fun ω ↦ ∫ ω', G (Z ω, R ω') ∂μ := by
  let φ : α → ℝ := fun z ↦ ∫ b, G (z, b) ∂(μ.map R)
  have hφ_sm : StronglyMeasurable φ := hG.stronglyMeasurable.integral_prod_right'
  have hg_eq : (fun ω ↦ ∫ ω', G (Z ω, R ω') ∂μ) = φ ∘ Z := funext fun ω ↦
    (integral_map hR.aemeasurable (hG.comp (measurable_const.prodMk
      measurable_id)).stronglyMeasurable.aestronglyMeasurable).symm
  have hG_prod : Integrable G ((μ.map Z).prod (μ.map R)) := by
    rw [← hZR.map_prod_eq_prod_map_map hZ.aemeasurable hR.aemeasurable]
    exact (integrable_map_measure hG.stronglyMeasurable.aestronglyMeasurable
      (hZ.prodMk hR).aemeasurable).mpr hG_int
  have hg_int : Integrable (fun ω ↦ ∫ ω', G (Z ω, R ω') ∂μ) μ := by
    rw [hg_eq]; exact (integrable_map_measure hφ_sm.aestronglyMeasurable
      hZ.aemeasurable).mp hG_prod.integral_prod_left
  refine (ae_eq_condExp_of_forall_setIntegral_eq hZ.comap_le hG_int
    (fun _ _ _ ↦ hg_int.integrableOn) (fun s hs _ ↦ ?_) (by rw [hg_eq]; exact
      (hφ_sm.comp_measurable (Measurable.of_comap_le le_rfl)).aestronglyMeasurable)).symm
  obtain ⟨t, ht, rfl⟩ := hs; rw [hg_eq]
  calc ∫ ω in Z ⁻¹' t, (φ ∘ Z) ω ∂μ = ∫ z in t, φ z ∂(μ.map Z) :=
      (setIntegral_map ht hφ_sm.aestronglyMeasurable hZ.aemeasurable).symm
    _ = ∫ z in t, ∫ b in Set.univ, G (z, b) ∂(μ.map R) ∂(μ.map Z) := by
      dsimp only [φ]; simp_rw [setIntegral_univ]
    _ = ∫ p in t ×ˢ Set.univ, G p ∂((μ.map Z).prod (μ.map R)) :=
      (setIntegral_prod G hG_prod.integrableOn).symm
    _ = ∫ p in t ×ˢ Set.univ, G p ∂(μ.map (fun ω ↦ (Z ω, R ω))) := by
      rw [hZR.map_prod_eq_prod_map_map hZ.aemeasurable hR.aemeasurable]
    _ = ∫ ω in (fun ω ↦ (Z ω, R ω)) ⁻¹' (t ×ˢ Set.univ), G (Z ω, R ω) ∂μ :=
      setIntegral_map (ht.prod MeasurableSet.univ)
        hG.stronglyMeasurable.aestronglyMeasurable (hZ.prodMk hR).aemeasurable
    _ = ∫ ω in Z ⁻¹' t, G (Z ω, R ω) ∂μ := by
      rw [show (fun ω ↦ (Z ω, R ω)) ⁻¹' (t ×ˢ Set.univ) = Z ⁻¹' t by ext ω; simp]

omit hIndep hW_meas hUA hUB hW_int in
private noncomputable def payoffKernel (P : ResourcePartition n) (gA : StrategyA P)
    (gB : StrategyB P) (isA : Bool)
    (p : (P.AB → ℝ) × (ℝ × ℝ × ({k : Fin n // k ∉ P.AB} → ℝ))) : ℝ :=
  ∑ k : Fin n, (if hk : k ∈ P.AB then p.1 ⟨k, hk⟩ else p.2.2.2 ⟨k, hk⟩) *
    ((if (if isA then gA p.2.1
          (fun j : P.A ↦ p.2.2.2 ⟨j.1, Finset.disjoint_left.mp P.disjoint_AAB j.2⟩) p.1
        else gB p.2.2.1
          (fun j : P.B ↦ p.2.2.2 ⟨j.1, Finset.disjoint_left.mp P.disjoint_BAB j.2⟩) p.1) = k
      then (1 : ℝ) else 0) - (1 / 2 : ℝ) *
      (if gA p.2.1 (fun j : P.A ↦ p.2.2.2 ⟨j.1, Finset.disjoint_left.mp P.disjoint_AAB j.2⟩)
          p.1 = k then 1 else 0) *
      (if gB p.2.2.1 (fun j : P.B ↦ p.2.2.2 ⟨j.1, Finset.disjoint_left.mp P.disjoint_BAB j.2⟩)
          p.1 = k then 1 else 0))

omit hIndep hW_meas hUA hUB hW_int in
private lemma measurable_payoffKernel (P : ResourcePartition n) (gA : StrategyA P)
    (gB : StrategyB P) (isA : Bool) : Measurable (payoffKernel P gA gB isA) := by
  let PDom := (P.AB → ℝ) × (ℝ × ℝ × ({k : Fin n // k ∉ P.AB} → ℝ))
  have hwR : Measurable (fun p : PDom ↦ p.2.2.2) :=
    measurable_snd.comp (measurable_snd.comp measurable_snd)
  have hXA : Measurable (fun p : PDom ↦ fun j : P.A ↦
      p.2.2.2 ⟨j.1, Finset.disjoint_left.mp P.disjoint_AAB j.2⟩) := Measurable.of_eval fun j ↦
    measurable_comp_fun (measurable_pi_apply (⟨j.1, _⟩ : {k : Fin n // k ∉ P.AB})) hwR
  have hYB : Measurable (fun p : PDom ↦ fun j : P.B ↦
      p.2.2.2 ⟨j.1, Finset.disjoint_left.mp P.disjoint_BAB j.2⟩) := Measurable.of_eval fun j ↦
    measurable_comp_fun (measurable_pi_apply (⟨j.1, _⟩ : {k : Fin n // k ∉ P.AB})) hwR
  have haA : Measurable (fun p : PDom ↦ gA p.2.1
      (fun j : P.A ↦ p.2.2.2 ⟨j.1, Finset.disjoint_left.mp P.disjoint_AAB j.2⟩) p.1) :=
    gA.measurable_toFun.comp
      ((measurable_fst.comp measurable_snd).prodMk (hXA.prodMk measurable_fst))
  have haB : Measurable (fun p : PDom ↦ gB p.2.2.1
      (fun j : P.B ↦ p.2.2.2 ⟨j.1, Finset.disjoint_left.mp P.disjoint_BAB j.2⟩) p.1) :=
    gB.measurable_toFun.comp ((measurable_fst.comp
      (measurable_snd.comp measurable_snd)).prodMk (hYB.prodMk measurable_fst))
  have haS : Measurable (fun p : PDom ↦ if isA then
      gA p.2.1 (fun j : P.A ↦ p.2.2.2 ⟨j.1, Finset.disjoint_left.mp P.disjoint_AAB j.2⟩) p.1
    else gB p.2.2.1
      (fun j : P.B ↦ p.2.2.2 ⟨j.1, Finset.disjoint_left.mp P.disjoint_BAB j.2⟩) p.1) := by
    cases isA with | false => simpa using haB | true => simpa using haA
  refine Finset.measurable_sum _ fun k _ ↦ ?_
  have hw : Measurable (fun p : PDom ↦
      if hk : k ∈ P.AB then p.1 ⟨k, hk⟩ else p.2.2.2 ⟨k, hk⟩) := by
    by_cases hk : k ∈ P.AB
    · simp only [hk, ↓reduceDIte]
      exact measurable_comp_fun (measurable_pi_apply (⟨k, hk⟩ : P.AB)) measurable_fst
    · simp only [hk, ↓reduceDIte]
      exact measurable_comp_fun (measurable_pi_apply (⟨k, hk⟩ : {k : Fin n // k ∉ P.AB})) hwR
  exact measurable_mul_fun hw (measurable_sub_fun (measurable_ind_eq haS k)
    (measurable_mul_fun (measurable_mul_fun measurable_const (measurable_ind_eq haA k))
      (measurable_ind_eq haB k)))

private lemma condExp_utility_ae_eq_bool (gA : StrategyA P) (gB : StrategyB P) (isA : Bool) :
    μ[fun ω ↦ if isA then utilityA W (actionA gA W UA) (actionB gB W UB) ω
          else utilityB W (actionA gA W UA) (actionB gB W UB) ω |
        MeasurableSpace.comap (fun ω (k : P.AB) ↦ W k.1 ω) inferInstance] =ᵐ[μ]
      fun ω ↦ if isA then condUtilityA P μ W UA UB gA gB (fun k : P.AB ↦ W k.1 ω)
        else condUtilityB P μ W UA UB gA gB (fun k : P.AB ↦ W k.1 ω) := by
  let Z : Ω → P.AB → ℝ := fun ω k ↦ W k.1 ω
  let R : Ω → ℝ × ℝ × ({k : Fin n // k ∉ P.AB} → ℝ) := fun ω ↦ (UA ω, UB ω, fun k ↦ W k.1 ω)
  have hZ : Measurable Z := Measurable.of_eval fun k ↦ hW_meas k.1
  have hR : Measurable R := hUA.prodMk (hUB.prodMk (Measurable.of_eval fun k ↦ hW_meas k.1))
  have hG := measurable_payoffKernel P gA gB isA
  have hZR : Z ⟂ᵢ[μ] R := by
    let S := P.AB.image idxW
    have hU : ∀ m : Fin (n + 2), n ≤ m.1 → m ∈ Finset.univ \ S := fun m hm ↦ Finset.mem_sdiff.mpr
      ⟨Finset.mem_univ _, fun h ↦ by
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp h; exact idxW_ne_of_le hm j rfl⟩
    have hNot : ∀ k : {k : Fin n // k ∉ P.AB}, idxW k.1 ∈ Finset.univ \ S := fun k ↦
      Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h ↦ by
        obtain ⟨j, hj, hjk⟩ := Finset.mem_image.mp h; exact k.2 (idxW_inj hjk ▸ hj)⟩
    let fZ : (S → ℝ) → (P.AB → ℝ) := fun v k ↦ v ⟨idxW k.1, Finset.mem_image_of_mem _ k.2⟩
    let fR : ((Finset.univ \ S : Finset _) → ℝ) → ℝ × ℝ × ({k : Fin n // k ∉ P.AB} → ℝ) :=
      fun v ↦ (v ⟨idxUA n, hU _ (by simp [idxUA])⟩, v ⟨idxUB n, hU _ (by simp [idxUB])⟩,
        fun k ↦ v ⟨idxW k.1, hNot k⟩)
    have hfZ : Measurable fZ := Measurable.of_eval fun _ ↦ measurable_pi_apply _
    have hfR : Measurable fR := (measurable_pi_apply _).prodMk
      ((measurable_pi_apply _).prodMk (Measurable.of_eval fun _ ↦ measurable_pi_apply _))
    convert indepFun_subset_compl hIndep hW_meas hUA hUB S hfZ hfR using 1 <;>
      ext ω <;> simp [Z, R, fZ, fR, idxW, idxUA, idxUB]
  have heq : ∀ ω, payoffKernel P gA gB isA (Z ω, R ω) =
      if isA then utilityA W (actionA gA W UA) (actionB gB W UB) ω
      else utilityB W (actionA gA W UA) (actionB gB W UB) ω := fun ω ↦ by
    cases isA <;> simp [payoffKernel, Z, R, utilityA_def, utilityB_def]
  have hG_int : Integrable (fun ω ↦ payoffKernel P gA gB isA (Z ω, R ω)) μ := by
    refine (integrable_finsetSum Finset.univ fun k _ ↦ (hW_int k).norm).mono'
      (hG.comp (hZ.prodMk hR)).aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
    have hbd : ∀ a : Fin n, ‖W a ω‖ ≤ ∑ k : Fin n, ‖W k ω‖ := fun a ↦
      Finset.single_le_sum (f := fun k ↦ ‖W k ω‖) (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ a)
    have hbd2 : ∀ a : Fin n, ‖W a ω / 2‖ ≤ ∑ k : Fin n, ‖W k ω‖ := fun a ↦ by
      rw [norm_div, Real.norm_ofNat]; exact (half_le_self (norm_nonneg _)).trans (hbd a)
    rw [heq]; cases isA <;> simp only [Bool.false_eq_true, ↓reduceIte, utilityA_eq_ite,
      utilityB_eq_ite] <;> split_ifs <;> [exact hbd2 _; exact hbd _; exact hbd2 _; exact hbd _]
  have hdis := condExp_indep_disintegrate hZ hR hZR hG hG_int
  simp_rw [heq] at hdis; filter_upwards [hdis] with ω hω; rw [hω]
  cases isA with
  | false =>
    have hplug : (fun ω' ↦ payoffKernel P gA gB false (Z ω, R ω')) =
        pluggedUtilityB P W UA UB gA gB (fun k : P.AB ↦ W k.1 ω) := by
      ext ω'; rw [pluggedUtilityB_def, utilityB_def, payoffKernel]
      dsimp only [Z, R]; simp only [actionA_substZ, actionB_substZ]
      exact Finset.sum_congr rfl fun k _ ↦ by by_cases hk : k ∈ P.AB <;> simp [hk]
    simpa [hplug] using
      integral_pluggedUtilityB_eq_condUtilityB hIndep hW_meas hUA hUB hW_int gA gB _
  | true =>
    have hplug : (fun ω' ↦ payoffKernel P gA gB true (Z ω, R ω')) =
        pluggedUtilityA P W UA UB gA gB (fun k : P.AB ↦ W k.1 ω) := by
      ext ω'; rw [pluggedUtilityA_def, utilityA_def, payoffKernel]
      dsimp only [Z, R]; simp only [actionA_substZ, actionB_substZ]
      exact Finset.sum_congr rfl fun k _ ↦ by by_cases hk : k ∈ P.AB <;> simp [hk]
    simpa [hplug] using
      integral_pluggedUtilityA_eq_condUtilityA hIndep hW_meas hUA hUB hW_int gA gB _

/-- Conditional expectation of player A's utility given `Z` equals `condUtilityA` a.e. -/
theorem condExp_utilityA_ae_eq (gA : StrategyA P) (gB : StrategyB P) :
    μ[fun ω ↦ utilityA W (actionA gA W UA) (actionB gB W UB) ω |
        MeasurableSpace.comap (fun ω (k : P.AB) ↦ W k.1 ω) inferInstance] =ᵐ[μ]
      fun ω ↦ condUtilityA P μ W UA UB gA gB (fun k : P.AB ↦ W k.1 ω) := by
  simpa using condExp_utility_ae_eq_bool hIndep hW_meas hUA hUB hW_int gA gB true
/-- Conditional expectation of player B's utility given `Z` equals `condUtilityB` a.e. -/
theorem condExp_utilityB_ae_eq (gA : StrategyA P) (gB : StrategyB P) :
    μ[fun ω ↦ utilityB W (actionA gA W UA) (actionB gB W UB) ω |
        MeasurableSpace.comap (fun ω (k : P.AB) ↦ W k.1 ω) inferInstance] =ᵐ[μ]
      fun ω ↦ condUtilityB P μ W UA UB gA gB (fun k : P.AB ↦ W k.1 ω) := by
  simpa using condExp_utility_ae_eq_bool hIndep hW_meas hUA hUB hW_int gA gB false
/-- Unconditional expected utility of player A equals the expectation of `condUtilityA`. -/
theorem integral_utilityA_eq_integral_condUtilityA (gA : StrategyA P) (gB : StrategyB P) :
    ∫ ω, utilityA W (actionA gA W UA) (actionB gB W UB) ω ∂μ =
      ∫ ω, condUtilityA P μ W UA UB gA gB (fun k : P.AB ↦ W k.1 ω) ∂μ :=
  (integral_condExp (Measurable.of_eval fun k : P.AB ↦ hW_meas k.1).comap_le).symm.trans
    (integral_congr_ae (condExp_utilityA_ae_eq hIndep hW_meas hUA hUB hW_int gA gB))
/-- Unconditional expected utility of player B equals the expectation of `condUtilityB`. -/
theorem integral_utilityB_eq_integral_condUtilityB (gA : StrategyA P) (gB : StrategyB P) :
    ∫ ω, utilityB W (actionA gA W UA) (actionB gB W UB) ω ∂μ =
      ∫ ω, condUtilityB P μ W UA UB gA gB (fun k : P.AB ↦ W k.1 ω) ∂μ :=
  (integral_condExp (Measurable.of_eval fun k : P.AB ↦ hW_meas k.1).comap_le).symm.trans
    (integral_congr_ae (condExp_utilityB_ae_eq hIndep hW_meas hUA hUB hW_int gA gB))
end Disintegration

/-! ### 2. Two-Player Conditional Game Profile and Best Responses (`lemma:best_response`) -/

/-- Strategy type for player `i : Fin 2`: `StrategyA P` for `0` and `StrategyB P` for `1`. -/
abbrev PlayerStrategy (P : ResourcePartition n) : Fin 2 → Type
  | ⟨0, _⟩ => StrategyA P
  | ⟨1, _⟩ => StrategyB P

section CondGameAPI
variable (P : ResourcePartition n) (μ : Measure Ω) (W : Fin n → Ω → ℝ)

/-- Conditional expected utility profile for the two-player game at fixed `Z = z`. -/
noncomputable def condUtilityProfile (UA UB : Ω → ℝ) (z : P.AB → ℝ) (i : Fin 2)
    (x : ∀ j, PlayerStrategy P j) : ℝ :=
  if i = 0 then condUtilityA P μ W UA UB (x 0) (x 1) z
  else condUtilityB P μ W UA UB (x 0) (x 1) z
theorem condUtilityProfile_def (UA UB : Ω → ℝ) (z : P.AB → ℝ) (i : Fin 2)
    (x : ∀ j, PlayerStrategy P j) : condUtilityProfile P μ W UA UB z i x =
      if i = 0 then condUtilityA P μ W UA UB (x 0) (x 1) z
      else condUtilityB P μ W UA UB (x 0) (x 1) z := (rfl)
@[simp] theorem condUtilityProfile_zero (UA UB : Ω → ℝ) (z : P.AB → ℝ)
    (x : ∀ j, PlayerStrategy P j) :
    condUtilityProfile P μ W UA UB z 0 x = condUtilityA P μ W UA UB (x 0) (x 1) z := (rfl)
@[simp] theorem condUtilityProfile_one (UA UB : Ω → ℝ) (z : P.AB → ℝ)
    (x : ∀ j, PlayerStrategy P j) :
    condUtilityProfile P μ W UA UB z 1 x = condUtilityB P μ W UA UB (x 0) (x 1) z := (rfl)

/-- Index weights `A_k` defining player A's best response against `gB`. -/
noncomputable def bestWeightA (UB : Ω → ℝ) (gB : StrategyB P) (x : P.A → ℝ) (z : P.AB → ℝ)
    (k : Fin n) : ℝ :=
  if hkA : k ∈ P.A then x ⟨k, hkA⟩ * (1 - probB P μ W UB gB z k / 2)
  else if k ∈ P.B then condMeanReward P μ W z k - rewardMassB P μ W UB gB z k / 2
  else condMeanReward P μ W z k * (1 - probB P μ W UB gB z k / 2)
/-- Index weights `B_k` defining player B's best response against `gA`. -/
noncomputable def bestWeightB (UA : Ω → ℝ) (gA : StrategyA P) (y : P.B → ℝ) (z : P.AB → ℝ)
    (k : Fin n) : ℝ :=
  if hkB : k ∈ P.B then y ⟨k, hkB⟩ * (1 - probA P μ W UA gA z k / 2)
  else if k ∈ P.A then condMeanReward P μ W z k - rewardMassA P μ W UA gA z k / 2
  else condMeanReward P μ W z k * (1 - probA P μ W UA gA z k / 2)
theorem bestWeightA_def (UB : Ω → ℝ) (gB : StrategyB P) (x : P.A → ℝ) (z : P.AB → ℝ) (k : Fin n) :
    bestWeightA P μ W UB gB x z k =
      if hkA : k ∈ P.A then x ⟨k, hkA⟩ * (1 - probB P μ W UB gB z k / 2)
      else if k ∈ P.B then condMeanReward P μ W z k - rewardMassB P μ W UB gB z k / 2
      else condMeanReward P μ W z k * (1 - probB P μ W UB gB z k / 2) := (rfl)
theorem bestWeightB_def (UA : Ω → ℝ) (gA : StrategyA P) (y : P.B → ℝ) (z : P.AB → ℝ) (k : Fin n) :
    bestWeightB P μ W UA gA y z k =
      if hkB : k ∈ P.B then y ⟨k, hkB⟩ * (1 - probA P μ W UA gA z k / 2)
      else if k ∈ P.A then condMeanReward P μ W z k - rewardMassA P μ W UA gA z k / 2
      else condMeanReward P μ W z k * (1 - probA P μ W UA gA z k / 2) := (rfl)
@[simp] theorem bestWeightA_of_mem_A (UB : Ω → ℝ) (gB : StrategyB P) (x : P.A → ℝ) (z : P.AB → ℝ)
    {k : Fin n} (hk : k ∈ P.A) :
    bestWeightA P μ W UB gB x z k = x ⟨k, hk⟩ * (1 - probB P μ W UB gB z k / 2) := by
  rw [bestWeightA_def]; split_ifs; rfl
@[simp] theorem bestWeightA_of_mem_B (UB : Ω → ℝ) (gB : StrategyB P) (x : P.A → ℝ) (z : P.AB → ℝ)
    {k : Fin n} (hk : k ∈ P.B) : bestWeightA P μ W UB gB x z k =
      condMeanReward P μ W z k - rewardMassB P μ W UB gB z k / 2 := by
  have := Finset.disjoint_right.mp P.disjoint_AB hk; rw [bestWeightA_def]; split_ifs; rfl
@[simp] theorem bestWeightA_of_mem_CAB (UB : Ω → ℝ) (gB : StrategyB P) (x : P.A → ℝ) (z : P.AB → ℝ)
    {k : Fin n} (hk : k ∈ P.C ∪ P.AB) : bestWeightA P μ W UB gB x z k =
      condMeanReward P μ W z k * (1 - probB P μ W UB gB z k / 2) := by
  have := Finset.disjoint_right.mp P.disjoint_A_CAB hk
  have := Finset.disjoint_right.mp P.disjoint_B_CAB hk; rw [bestWeightA_def]; split_ifs; rfl
@[simp] theorem bestWeightB_of_mem_B (UA : Ω → ℝ) (gA : StrategyA P) (y : P.B → ℝ) (z : P.AB → ℝ)
    {k : Fin n} (hk : k ∈ P.B) :
    bestWeightB P μ W UA gA y z k = y ⟨k, hk⟩ * (1 - probA P μ W UA gA z k / 2) := by
  rw [bestWeightB_def]; split_ifs; rfl
@[simp] theorem bestWeightB_of_mem_A (UA : Ω → ℝ) (gA : StrategyA P) (y : P.B → ℝ) (z : P.AB → ℝ)
    {k : Fin n} (hk : k ∈ P.A) : bestWeightB P μ W UA gA y z k =
      condMeanReward P μ W z k - rewardMassA P μ W UA gA z k / 2 := by
  have := Finset.disjoint_left.mp P.disjoint_AB hk; rw [bestWeightB_def]; split_ifs; rfl
@[simp] theorem bestWeightB_of_mem_CAB (UA : Ω → ℝ) (gA : StrategyA P) (y : P.B → ℝ) (z : P.AB → ℝ)
    {k : Fin n} (hk : k ∈ P.C ∪ P.AB) : bestWeightB P μ W UA gA y z k =
      condMeanReward P μ W z k * (1 - probA P μ W UA gA z k / 2) := by
  have := Finset.disjoint_right.mp P.disjoint_A_CAB hk
  have := Finset.disjoint_right.mp P.disjoint_B_CAB hk; rw [bestWeightB_def]; split_ifs; rfl
end CondGameAPI

private lemma measurable_bestWeight_gen (P : ResourcePartition n) (μ : Measure Ω) [SFinite μ]
    {S1 S2 : Finset (Fin n)} (W : Fin n → Ω → ℝ) (U : Ω → ℝ) (hW : ∀ k, Measurable (W k))
    (hU : Measurable U) (g : ℝ → (S2 → ℝ) → (P.AB → ℝ) → Fin n)
    (hg : Measurable (fun p : ℝ × (S2 → ℝ) × (P.AB → ℝ) ↦ g p.1 p.2.1 p.2.2)) (k : Fin n) :
    Measurable (fun p : (S1 → ℝ) × (P.AB → ℝ) ↦
      if hk1 : k ∈ S1 then p.1 ⟨k, hk1⟩ *
        (1 - (∫ ω, (if g (U ω) (fun j : S2 ↦ W j.1 ω) p.2 = k then (1 : ℝ) else 0) ∂μ) / 2)
      else if k ∈ S2 then condMeanReward P μ W p.2 k -
        (∫ ω, W k ω * (if g (U ω) (fun j : S2 ↦ W j.1 ω) p.2 = k then (1 : ℝ) else 0) ∂μ) / 2
      else condMeanReward P μ W p.2 k *
        (1 - (∫ ω, (if g (U ω) (fun j : S2 ↦ W j.1 ω) p.2 = k then (1 : ℝ) else 0) ∂μ) / 2)) := by
  have mint : ∀ c : Ω → ℝ, Measurable c → Measurable (fun z : P.AB → ℝ ↦
      ∫ ω, c ω * (if g (U ω) (fun j : S2 ↦ W j.1 ω) z = k then (1 : ℝ) else 0) ∂μ) :=
    fun c hc ↦ ((hc.comp measurable_snd).mul (measurable_ind_eq (hg.comp
      ((hU.comp measurable_snd).prodMk ((Measurable.of_eval fun j : S2 ↦
        (hW j.1).comp measurable_snd).prodMk measurable_fst))) k))
      |>.stronglyMeasurable.integral_prod_right'.measurable
  have hp : Measurable (fun z : P.AB → ℝ ↦
      ∫ ω, (if g (U ω) (fun j : S2 ↦ W j.1 ω) z = k then (1 : ℝ) else 0) ∂μ) := by
    simpa only [one_mul] using mint (fun _ ↦ 1) measurable_const
  have hq := mint (W k) (hW k)
  have hE : Measurable (fun z : P.AB → ℝ ↦ condMeanReward P μ W z k) := by
    by_cases hk : k ∈ P.AB
    · simp_rw [condMeanReward_of_mem_AB _ _ _ _ hk]; exact measurable_pi_apply (⟨k, hk⟩ : P.AB)
    · simp_rw [condMeanReward_of_notMem_AB _ _ _ _ hk]; exact measurable_const
  split_ifs with hk1 hk2
  · exact ((measurable_pi_apply (⟨k, hk1⟩ : S1)).comp measurable_fst).mul
      (measurable_const.sub ((hp.comp measurable_snd).div_const 2))
  · exact (hE.comp measurable_snd).sub ((hq.comp measurable_snd).div_const 2)
  · exact (hE.comp measurable_snd).mul (measurable_const.sub ((hp.comp measurable_snd).div_const 2))

section BestResponseDefs
variable [NeZero n] (P : ResourcePartition n) (μ : Measure Ω) [SFinite μ] (W : Fin n → Ω → ℝ)

/-- Pure best-response strategy for player A against `gB`. -/
noncomputable def bestResponseA (UB : Ω → ℝ) (gB : StrategyB P) (hW : ∀ k, Measurable (W k))
    (hUB : Measurable UB) : StrategyA P :=
  StrategyA.ofPure P (fun x z ↦ argMaxFin (bestWeightA P μ W UB gB x z))
    (measurable_argMaxFin _ fun k ↦ by
      simpa only [bestWeightA_def, probB_def, rewardMassB_def] using
        measurable_bestWeight_gen P μ W UB hW hUB gB.toFun gB.measurable_toFun k)
/-- Pure best-response strategy for player B against `gA`. -/
noncomputable def bestResponseB (UA : Ω → ℝ) (gA : StrategyA P) (hW : ∀ k, Measurable (W k))
    (hUA : Measurable UA) : StrategyB P :=
  StrategyB.ofPure P (fun y z ↦ argMaxFin (bestWeightB P μ W UA gA y z))
    (measurable_argMaxFin _ fun k ↦ by
      simpa only [bestWeightB_def, probA_def, rewardMassA_def] using
        measurable_bestWeight_gen P μ W UA hW hUA gA.toFun gA.measurable_toFun k)
@[simp] theorem bestResponseA_apply (UB : Ω → ℝ) (gB : StrategyB P) (hW : ∀ k, Measurable (W k))
    (hUB : Measurable UB) (u : ℝ) (x : P.A → ℝ) (z : P.AB → ℝ) :
    bestResponseA P μ W UB gB hW hUB u x z = argMaxFin (bestWeightA P μ W UB gB x z) :=
  StrategyA.ofPure_apply P _ _ u x z
@[simp] theorem bestResponseB_apply (UA : Ω → ℝ) (gA : StrategyA P) (hW : ∀ k, Measurable (W k))
    (hUA : Measurable UA) (u : ℝ) (y : P.B → ℝ) (z : P.AB → ℝ) :
    bestResponseB P μ W UA gA hW hUA u y z = argMaxFin (bestWeightB P μ W UA gA y z) :=
  StrategyB.ofPure_apply P _ _ u y z
theorem isPureStrategyA_bestResponseA (UB : Ω → ℝ) (gB : StrategyB P)
    (hW : ∀ k, Measurable (W k)) (hUB : Measurable UB) :
    IsPureStrategyA (bestResponseA P μ W UB gB hW hUB) := isPureStrategyA_ofPure P _ _
theorem isPureStrategyB_bestResponseB (UA : Ω → ℝ) (gA : StrategyA P)
    (hW : ∀ k, Measurable (W k)) (hUA : Measurable UA) :
    IsPureStrategyB (bestResponseB P μ W UA gA hW hUA) := isPureStrategyB_ofPure P _ _
end BestResponseDefs

private lemma rearrange_condUtility_aux {ι : Type*} (s1 s2 s3 : Finset ι) (q1 q2 p1 p2 E : ι → ℝ) :
    (∑ k ∈ s1, q1 k) + ((∑ k ∈ s2, E k * p1 k) + ∑ k ∈ s3, E k * p1 k) -
      (1 / 2 : ℝ) * ((∑ k ∈ s1, q1 k * p2 k) + (∑ k ∈ s2, p1 k * q2 k) +
        ∑ k ∈ s3, E k * p1 k * p2 k) =
      (∑ k ∈ s1, q1 k * (1 - p2 k / 2)) + (∑ k ∈ s2, p1 k * (E k - q2 k / 2)) +
        ∑ k ∈ s3, p1 k * (E k * (1 - p2 k / 2)) := by
  have h1 := sum_sub_half_mul s1 q1 (fun k ↦ q1 k * p2 k) (fun k ↦ q1 k * (1 - p2 k / 2))
    fun _ _ ↦ by ring
  have h2 := sum_sub_half_mul s2 (fun k ↦ E k * p1 k) (fun k ↦ p1 k * q2 k)
    (fun k ↦ p1 k * (E k - q2 k / 2)) fun _ _ ↦ by ring
  have h3 := sum_sub_half_mul s3 (fun k ↦ E k * p1 k) (fun k ↦ E k * p1 k * p2 k)
    (fun k ↦ p1 k * (E k * (1 - p2 k / 2))) fun _ _ ↦ by ring
  linarith

section Rearranged
variable (P : ResourcePartition n) (μ : Measure Ω) (W : Fin n → Ω → ℝ)

/-- Algebraic rearrangement of `condUtilityA` into a linear form in player A's moments. -/
theorem condUtilityA_eq_rearranged (UA UB : Ω → ℝ) (gA : StrategyA P) (gB : StrategyB P)
    (z : P.AB → ℝ) : condUtilityA P μ W UA UB gA gB z =
      (∑ k ∈ P.A, rewardMassA P μ W UA gA z k * (1 - probB P μ W UB gB z k / 2)) +
        (∑ k ∈ P.B, probA P μ W UA gA z k *
          (condMeanReward P μ W z k - rewardMassB P μ W UB gB z k / 2)) +
        ∑ k ∈ P.C ∪ P.AB, probA P μ W UA gA z k *
          (condMeanReward P μ W z k * (1 - probB P μ W UB gB z k / 2)) := by
  rw [condUtilityA_def, P.sum_Ac_eq]; exact rearrange_condUtility_aux P.A P.B (P.C ∪ P.AB) _ _ _ _ _

/-- Algebraic rearrangement of `condUtilityB` into a linear form in player B's moments. -/
theorem condUtilityB_eq_rearranged (UA UB : Ω → ℝ) (gA : StrategyA P) (gB : StrategyB P)
    (z : P.AB → ℝ) : condUtilityB P μ W UA UB gA gB z =
      (∑ k ∈ P.B, rewardMassB P μ W UB gB z k * (1 - probA P μ W UA gA z k / 2)) +
        (∑ k ∈ P.A, probB P μ W UB gB z k *
          (condMeanReward P μ W z k - rewardMassA P μ W UA gA z k / 2)) +
        ∑ k ∈ P.C ∪ P.AB, probB P μ W UB gB z k *
          (condMeanReward P μ W z k * (1 - probA P μ W UA gA z k / 2)) := by
  rw [condUtilityB_def, P.sum_Bc_eq]
  have h := rearrange_condUtility_aux P.B P.A (P.C ∪ P.AB) (rewardMassB P μ W UB gB z)
    (rewardMassA P μ W UA gA z) (probB P μ W UB gB z) (probA P μ W UA gA z)
    (condMeanReward P μ W z)
  have hm1 : ∀ k, rewardMassB P μ W UB gB z k * probA P μ W UA gA z k =
      probA P μ W UA gA z k * rewardMassB P μ W UB gB z k := fun _ ↦ mul_comm _ _
  have hm2 : ∀ k, probB P μ W UB gB z k * rewardMassA P μ W UA gA z k =
      rewardMassA P μ W UA gA z k * probB P μ W UB gB z k := fun _ ↦ mul_comm _ _
  have hm3 : ∀ k, condMeanReward P μ W z k * probB P μ W UB gB z k * probA P μ W UA gA z k =
      condMeanReward P μ W z k * probA P μ W UA gA z k * probB P μ W UB gB z k :=
    fun _ ↦ mul_right_comm _ _ _
  simp_rw [hm1, hm2, hm3] at h; linarith
end Rearranged

private lemma integrable_bestWeightA_eval {μ : Measure Ω} [IsFiniteMeasure μ]
    (P : ResourcePartition n) (W : Fin n → Ω → ℝ) (UB : Ω → ℝ) (hW : ∀ k, Integrable (W k) μ)
    (gB : StrategyB P) (z : P.AB → ℝ) (k : Fin n) :
    Integrable (fun ω ↦ bestWeightA P μ W UB gB (fun j : P.A ↦ W j.1 ω) z k) μ := by
  by_cases hkA : k ∈ P.A
  · simp_rw [bestWeightA_of_mem_A P μ W UB gB _ _ hkA]; exact (hW k).mul_const _
  · by_cases hkB : k ∈ P.B
    · simp_rw [bestWeightA_of_mem_B P μ W UB gB _ _ hkB]; exact integrable_const _
    · simp_rw [bestWeightA_of_mem_CAB P μ W UB gB _ _ (mem_CAB_of_notMem hkA hkB)]
      exact integrable_const _
private lemma integrable_bestWeightB_eval {μ : Measure Ω} [IsFiniteMeasure μ]
    (P : ResourcePartition n) (W : Fin n → Ω → ℝ) (UA : Ω → ℝ) (hW : ∀ k, Integrable (W k) μ)
    (gA : StrategyA P) (z : P.AB → ℝ) (k : Fin n) :
    Integrable (fun ω ↦ bestWeightB P μ W UA gA (fun j : P.B ↦ W j.1 ω) z k) μ := by
  by_cases hkB : k ∈ P.B
  · simp_rw [bestWeightB_of_mem_B P μ W UA gA _ _ hkB]; exact (hW k).mul_const _
  · by_cases hkA : k ∈ P.A
    · simp_rw [bestWeightB_of_mem_A P μ W UA gA _ _ hkA]; exact integrable_const _
    · simp_rw [bestWeightB_of_mem_CAB P μ W UA gA _ _ (mem_CAB_of_notMem hkA hkB)]
      exact integrable_const _
private lemma integrable_eval_of_integrable {μ : Measure Ω} {w : Fin n → Ω → ℝ}
    (hw : ∀ k, Integrable (w k) μ) {α : Ω → Fin n} (hα : Measurable α) :
    Integrable (fun ω ↦ w (α ω) ω) μ := by
  rw [show (fun ω ↦ w (α ω) ω) = fun ω ↦ ∑ k : Fin n, w k ω * (if α ω = k then (1 : ℝ) else 0)
    from funext fun ω ↦ (sum_mul_ite_eq (fun k ↦ w k ω) (α ω)).symm]
  exact integrable_finsetSum _ fun k _ ↦ integrable_mul_ind (hw k) (hα (measurableSet_singleton k))
private lemma sum_three_blocks_eq_integral {μ : Measure Ω} (S1 S2 S3 : Finset (Fin n))
    (hsum : ∀ f : Fin n → ℝ,
      ∑ k : Fin n, f k = (∑ k ∈ S1, f k) + (∑ k ∈ S2, f k) + ∑ k ∈ S3, f k)
    (W : Fin n → Ω → ℝ) (α : Ω → Fin n) (bw : Fin n → Ω → ℝ) (hbw : ∀ k, Integrable (bw k) μ)
    (hα : Measurable α) (c1 c2 c3 : Fin n → ℝ)
    (h1 : ∀ k ∈ S1, ∀ ω, bw k ω = W k ω * c1 k) (h2 : ∀ k ∈ S2, ∀ ω, bw k ω = c2 k)
    (h3 : ∀ k ∈ S3, ∀ ω, bw k ω = c3 k) :
    (∑ k ∈ S1, (∫ ω, W k ω * (if α ω = k then (1 : ℝ) else 0) ∂μ) * c1 k) +
      (∑ k ∈ S2, (∫ ω, (if α ω = k then (1 : ℝ) else 0) ∂μ) * c2 k) +
      (∑ k ∈ S3, (∫ ω, (if α ω = k then (1 : ℝ) else 0) ∂μ) * c3 k) =
      ∫ ω, bw (α ω) ω ∂μ := by
  have sw : ∀ (s : Finset (Fin n)) (u : Fin n → Ω → ℝ) (c : Fin n → ℝ),
      (∀ k ∈ s, ∀ ω, bw k ω = u k ω * c k) →
      ∑ k ∈ s, (∫ ω, u k ω * (if α ω = k then (1 : ℝ) else 0) ∂μ) * c k =
        ∑ k ∈ s, ∫ ω, bw k ω * (if α ω = k then (1 : ℝ) else 0) ∂μ := fun s u c hc ↦
    Finset.sum_congr rfl fun k hk ↦ (integral_mul_const _ _).symm.trans
      (integral_congr_ae (ae_of_all _ fun ω ↦ by dsimp only; rw [hc k hk ω]; ring))
  have sw1 : ∀ (s : Finset (Fin n)) (c : Fin n → ℝ), (∀ k ∈ s, ∀ ω, bw k ω = c k) →
      ∑ k ∈ s, (∫ ω, (if α ω = k then (1 : ℝ) else 0) ∂μ) * c k =
        ∑ k ∈ s, ∫ ω, bw k ω * (if α ω = k then (1 : ℝ) else 0) ∂μ := fun s c hc ↦ by
    simpa only [one_mul] using sw s (fun _ _ ↦ 1) c fun k hk ω ↦ (hc k hk ω).trans (one_mul _).symm
  rw [sw S1 W c1 h1, sw1 S2 c2 h2, sw1 S3 c3 h3, ← hsum,
    ← integral_finsetSum Finset.univ (f := fun k ω ↦ bw k ω * (if α ω = k then (1 : ℝ) else 0))
      fun k _ ↦ integrable_mul_ind (hbw k) (hα (measurableSet_singleton k))]
  exact integral_congr_ae (ae_of_all _ fun ω ↦ sum_mul_ite_eq _ _)

/-- Integral representation `condUtilityA = ∫ bestWeightA(α^A)` at fixed `Z = z`. -/
theorem condUtilityA_eq_integral_bestWeightA {μ : Measure Ω} [IsFiniteMeasure μ]
    (P : ResourcePartition n) (W : Fin n → Ω → ℝ) (UA UB : Ω → ℝ)
    (hW_meas : ∀ k, Measurable (W k)) (hUA : Measurable UA) (hW_int : ∀ k, Integrable (W k) μ)
    (gA : StrategyA P) (gB : StrategyB P) (z : P.AB → ℝ) :
    condUtilityA P μ W UA UB gA gB z = ∫ ω, bestWeightA P μ W UB gB
      (fun j : P.A ↦ W j.1 ω) z (gA (UA ω) (fun j : P.A ↦ W j.1 ω) z) ∂μ := by
  rw [condUtilityA_eq_rearranged]; simp_rw [rewardMassA_def, probA_def]
  exact sum_three_blocks_eq_integral P.A P.B (P.C ∪ P.AB)
    (fun f ↦ by rw [P.sum_eq_sum_A_add_sum_Ac, P.sum_Ac_eq, add_assoc]) W _ _
    (integrable_bestWeightA_eval P W UB hW_int gB z)
    (measurable_action_z hW_meas hUA gA.toFun gA.measurable_toFun z) _ _ _
    (fun k hk _ ↦ bestWeightA_of_mem_A P μ W UB gB _ z hk)
    (fun k hk _ ↦ bestWeightA_of_mem_B P μ W UB gB _ z hk)
    (fun k hk _ ↦ bestWeightA_of_mem_CAB P μ W UB gB _ z hk)

/-- Integral representation `condUtilityB = ∫ bestWeightB(α^B)` at fixed `Z = z`. -/
theorem condUtilityB_eq_integral_bestWeightB {μ : Measure Ω} [IsFiniteMeasure μ]
    (P : ResourcePartition n) (W : Fin n → Ω → ℝ) (UA UB : Ω → ℝ)
    (hW_meas : ∀ k, Measurable (W k)) (hUB : Measurable UB) (hW_int : ∀ k, Integrable (W k) μ)
    (gA : StrategyA P) (gB : StrategyB P) (z : P.AB → ℝ) :
    condUtilityB P μ W UA UB gA gB z = ∫ ω, bestWeightB P μ W UA gA
      (fun j : P.B ↦ W j.1 ω) z (gB (UB ω) (fun j : P.B ↦ W j.1 ω) z) ∂μ := by
  rw [condUtilityB_eq_rearranged]; simp_rw [rewardMassB_def, probB_def]
  exact sum_three_blocks_eq_integral P.B P.A (P.C ∪ P.AB)
    (fun f ↦ by rw [P.sum_eq_sum_B_add_sum_Bc, P.sum_Bc_eq, add_assoc]) W _ _
    (integrable_bestWeightB_eval P W UA hW_int gA z)
    (measurable_action_z hW_meas hUB gB.toFun gB.measurable_toFun z) _ _ _
    (fun k hk _ ↦ bestWeightB_of_mem_B P μ W UA gA _ z hk)
    (fun k hk _ ↦ bestWeightB_of_mem_A P μ W UA gA _ z hk)
    (fun k hk _ ↦ bestWeightB_of_mem_CAB P μ W UA gA _ z hk)

section BestResponseOpt
variable [NeZero n] {μ : Measure Ω} [IsFiniteMeasure μ] (P : ResourcePartition n)
  (W : Fin n → Ω → ℝ) (UA UB : Ω → ℝ) (hW_meas : ∀ k, Measurable (W k)) (hUA : Measurable UA)
  (hUB : Measurable UB) (hW_int : ∀ k, Integrable (W k) μ)
include hW_meas hUA hUB hW_int

/-- Player A's conditional expected utility is maximized by `bestResponseA`. -/
theorem condUtilityA_le_bestResponseA (gA : StrategyA P) (gB : StrategyB P) (z : P.AB → ℝ) :
    condUtilityA P μ W UA UB gA gB z ≤
      condUtilityA P μ W UA UB (bestResponseA P μ W UB gB hW_meas hUB) gB z := by
  have hint : ∀ g : StrategyA P, Integrable (fun ω ↦ bestWeightA P μ W UB gB
      (fun j : P.A ↦ W j.1 ω) z (g (UA ω) (fun j : P.A ↦ W j.1 ω) z)) μ := fun g ↦
    integrable_eval_of_integrable (integrable_bestWeightA_eval P W UB hW_int gB z)
      (measurable_action_z hW_meas hUA g.toFun g.measurable_toFun z)
  rw [condUtilityA_eq_integral_bestWeightA P W UA UB hW_meas hUA hW_int gA gB z,
    condUtilityA_eq_integral_bestWeightA P W UA UB hW_meas hUA hW_int
      (bestResponseA P μ W UB gB hW_meas hUB) gB z]
  refine integral_mono (hint gA) (hint _) fun ω ↦ ?_
  rw [bestResponseA_apply]; exact le_apply_argMaxFin _ _

/-- Player B's conditional expected utility is maximized by `bestResponseB`. -/
theorem condUtilityB_le_bestResponseB (gA : StrategyA P) (gB : StrategyB P) (z : P.AB → ℝ) :
    condUtilityB P μ W UA UB gA gB z ≤
      condUtilityB P μ W UA UB gA (bestResponseB P μ W UA gA hW_meas hUA) z := by
  have hint : ∀ g : StrategyB P, Integrable (fun ω ↦ bestWeightB P μ W UA gA
      (fun j : P.B ↦ W j.1 ω) z (g (UB ω) (fun j : P.B ↦ W j.1 ω) z)) μ := fun g ↦
    integrable_eval_of_integrable (integrable_bestWeightB_eval P W UA hW_int gA z)
      (measurable_action_z hW_meas hUB g.toFun g.measurable_toFun z)
  rw [condUtilityB_eq_integral_bestWeightB P W UA UB hW_meas hUB hW_int gA gB z,
    condUtilityB_eq_integral_bestWeightB P W UA UB hW_meas hUB hW_int gA
      (bestResponseB P μ W UA gA hW_meas hUA) z]
  refine integral_mono (hint gB) (hint _) fun ω ↦ ?_
  rw [bestResponseB_apply]; exact le_apply_argMaxFin _ _

/-- `bestResponseA` is a `GameTheory.IsBestResponse` for player `0` in `condUtilityProfile`. -/
theorem isBestResponse_bestResponseA (z : P.AB → ℝ) (x : ∀ j, PlayerStrategy P j) :
    GameTheory.IsBestResponse (condUtilityProfile P μ W UA UB z) 0 x
      (bestResponseA P μ W UB (x 1) hW_meas hUB) := fun gA ↦ by
  simp only [condUtilityProfile_zero, Function.update_self,
    Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0)]
  exact condUtilityA_le_bestResponseA P W UA UB hW_meas hUA hUB hW_int gA (x 1) z

/-- `bestResponseB` is a `GameTheory.IsBestResponse` for player `1` in `condUtilityProfile`. -/
theorem isBestResponse_bestResponseB (z : P.AB → ℝ) (x : ∀ j, PlayerStrategy P j) :
    GameTheory.IsBestResponse (condUtilityProfile P μ W UA UB z) 1 x
      (bestResponseB P μ W UA (x 0) hW_meas hUA) := fun gB ↦ by
  simp only [condUtilityProfile_one, Function.update_self,
    Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1)]
  exact condUtilityB_le_bestResponseB P W UA UB hW_meas hUA hUB hW_int (x 0) gB z
end BestResponseOpt

/-! ### 3. Potential Function and Bounds (`thm:pot_f`) -/

section PotentialAPI
variable (P : ResourcePartition n) (μ : Measure Ω) (W : Fin n → Ω → ℝ)

/-- Exact potential function `H(g^A, g^B)` for the conditional game at `Z = z`. -/
noncomputable def potentialFun (UA UB : Ω → ℝ) (gA : StrategyA P) (gB : StrategyB P)
    (z : P.AB → ℝ) : ℝ :=
  let pA := probA P μ W UA gA z; let qA := rewardMassA P μ W UA gA z
  let pB := probB P μ W UB gB z; let qB := rewardMassB P μ W UB gB z
  let E := condMeanReward P μ W z
  (∑ k ∈ P.A, (qA k + E k * pB k)) + (∑ k ∈ P.B, (qB k + E k * pA k)) +
    (∑ k ∈ P.C ∪ P.AB, E k * (pA k + pB k)) - (1 / 2 : ℝ) *
      ((∑ k ∈ P.A, qA k * pB k) + (∑ k ∈ P.B, pA k * qB k) + ∑ k ∈ P.C ∪ P.AB, E k * pA k * pB k)
theorem potentialFun_def (UA UB : Ω → ℝ) (gA : StrategyA P) (gB : StrategyB P) (z : P.AB → ℝ) :
    potentialFun P μ W UA UB gA gB z =
      (∑ k ∈ P.A, (rewardMassA P μ W UA gA z k +
          condMeanReward P μ W z k * probB P μ W UB gB z k)) +
        (∑ k ∈ P.B, (rewardMassB P μ W UB gB z k +
          condMeanReward P μ W z k * probA P μ W UA gA z k)) +
        (∑ k ∈ P.C ∪ P.AB, condMeanReward P μ W z k *
          (probA P μ W UA gA z k + probB P μ W UB gB z k)) -
        (1 / 2 : ℝ) * ((∑ k ∈ P.A, rewardMassA P μ W UA gA z k * probB P μ W UB gB z k) +
          (∑ k ∈ P.B, probA P μ W UA gA z k * rewardMassB P μ W UB gB z k) +
          ∑ k ∈ P.C ∪ P.AB, condMeanReward P μ W z k *
            probA P μ W UA gA z k * probB P μ W UB gB z k) := (rfl)

/-- Separation of `H(g^A, g^B)` into `condUtilityA` plus a `g^B`-only term. -/
theorem potentialFun_eq_condUtilityA_add (UA UB : Ω → ℝ) (gA : StrategyA P) (gB : StrategyB P)
    (z : P.AB → ℝ) : potentialFun P μ W UA UB gA gB z = condUtilityA P μ W UA UB gA gB z +
      (∑ k ∈ P.Bc, condMeanReward P μ W z k * probB P μ W UB gB z k) +
      ∑ k ∈ P.B, rewardMassB P μ W UB gB z k := by
  rw [potentialFun_def, condUtilityA_def, P.sum_Ac_eq, P.sum_Bc_eq]
  simp only [Finset.sum_add_distrib, mul_add]; ring

/-- Separation of `H(g^A, g^B)` into `condUtilityB` plus a `g^A`-only term. -/
theorem potentialFun_eq_condUtilityB_add (UA UB : Ω → ℝ) (gA : StrategyA P) (gB : StrategyB P)
    (z : P.AB → ℝ) : potentialFun P μ W UA UB gA gB z = condUtilityB P μ W UA UB gA gB z +
      (∑ k ∈ P.A, rewardMassA P μ W UA gA z k) +
      ∑ k ∈ P.Ac, condMeanReward P μ W z k * probA P μ W UA gA z k := by
  rw [potentialFun_def, condUtilityB_def, P.sum_Ac_eq, P.sum_Bc_eq]
  simp only [Finset.sum_add_distrib, mul_add]; ring

/-- `potentialFun` is an exact potential for `condUtilityProfile`. -/
theorem isExactPotential_potentialFun (UA UB : Ω → ℝ) (z : P.AB → ℝ) :
    GameTheory.IsExactPotential (condUtilityProfile P μ W UA UB z)
      (fun x ↦ potentialFun P μ W UA UB (x 0) (x 1) z) := by
  intro x i y; fin_cases i
  · simp only [Fin.zero_eta, condUtilityProfile_zero, Function.update_self,
      Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0)]
    rw [potentialFun_eq_condUtilityA_add P μ W UA UB y (x 1) z,
      potentialFun_eq_condUtilityA_add P μ W UA UB (x 0) (x 1) z]; ring
  · simp only [Fin.mk_one, condUtilityProfile_one, Function.update_self,
      Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1)]
    rw [potentialFun_eq_condUtilityB_add P μ W UA UB (x 0) y z,
      potentialFun_eq_condUtilityB_add P μ W UA UB (x 0) (x 1) z]; ring
end PotentialAPI

private lemma potential_data_bounds (P : ResourcePartition n) (μ : Measure Ω)
    [IsProbabilityMeasure μ] {W : Fin n → Ω → ℝ} {UA UB : Ω → ℝ}
    (hW_meas : ∀ k, Measurable (W k)) (hUA : Measurable UA) (hUB : Measurable UB)
    (hW_nonneg : ∀ k ω, 0 ≤ W k ω) {z : P.AB → ℝ} (hz_nonneg : ∀ k, 0 ≤ z k)
    (gA : StrategyA P) (gB : StrategyB P) :
    (∀ k, 0 ≤ probA P μ W UA gA z k ∧ probA P μ W UA gA z k ≤ 1) ∧
      (∀ k, 0 ≤ probB P μ W UB gB z k ∧ probB P μ W UB gB z k ≤ 1) ∧
      (∀ k, 0 ≤ rewardMassA P μ W UA gA z k) ∧
      (∀ k, 0 ≤ rewardMassB P μ W UB gB z k) ∧
      (∀ k, 0 ≤ condMeanReward P μ W z k) := by
  have ind_bd : ∀ {α : Ω → Fin n}, Measurable α → ∀ k,
      0 ≤ (∫ ω, (if α ω = k then (1 : ℝ) else 0) ∂μ) ∧
        (∫ ω, (if α ω = k then (1 : ℝ) else 0) ∂μ) ≤ 1 := fun hα k ↦
    ⟨integral_nonneg fun _ ↦ by split_ifs <;> norm_num,
     (integral_mono ((integrable_const (1 : ℝ)).mono' (measurable_ind_eq hα k).aestronglyMeasurable
       (ae_of_all _ fun ω ↦ by rw [Real.norm_eq_abs]; split_ifs <;> norm_num))
       (integrable_const 1) fun ω ↦ by split_ifs <;> norm_num).trans_eq (by simp)⟩
  refine ⟨fun k ↦ by
      rw [probA_def]
      exact ind_bd (measurable_action_z hW_meas hUA gA.toFun gA.measurable_toFun z) k,
    fun k ↦ by
      rw [probB_def]
      exact ind_bd (measurable_action_z hW_meas hUB gB.toFun gB.measurable_toFun z) k,
    fun k ↦ by rw [rewardMassA_def]; exact integral_nonneg fun ω ↦
      mul_nonneg (hW_nonneg k ω) (by split_ifs <;> norm_num),
    fun k ↦ by rw [rewardMassB_def]; exact integral_nonneg fun ω ↦
      mul_nonneg (hW_nonneg k ω) (by split_ifs <;> norm_num),
    condMeanReward_nonneg P μ hW_nonneg hz_nonneg⟩

private lemma rewardMass_integral_le (μ : Measure Ω) {w : Ω → ℝ} (hw_int : Integrable w μ)
    (hw_nn : ∀ ω, 0 ≤ w ω) {α : Ω → Fin n} (hα : Measurable α) (k : Fin n) :
    ∫ ω, w ω * (if α ω = k then (1 : ℝ) else 0) ∂μ ≤ ∫ ω, w ω ∂μ :=
  integral_mono (integrable_mul_ind hw_int (hα (measurableSet_singleton k))) hw_int fun ω ↦ by
    split_ifs <;> [linarith; exact (mul_zero (w ω)).symm ▸ hw_nn ω]

/-- Nonnegativity of `potentialFun` under nonnegative rewards. -/
theorem potentialFun_nonneg (P : ResourcePartition n) (μ : Measure Ω) [IsProbabilityMeasure μ]
    {W : Fin n → Ω → ℝ} {UA UB : Ω → ℝ} (hW_meas : ∀ k, Measurable (W k))
    (hUA : Measurable UA) (hUB : Measurable UB) (hW_nonneg : ∀ k ω, 0 ≤ W k ω)
    {z : P.AB → ℝ} (hz_nonneg : ∀ k, 0 ≤ z k) (gA : StrategyA P) (gB : StrategyB P) :
    0 ≤ potentialFun P μ W UA UB gA gB z := by
  rw [potentialFun_def]
  obtain ⟨hpA, hpB, hqA, hqB, hE⟩ :=
    potential_data_bounds P μ hW_meas hUA hUB hW_nonneg hz_nonneg gA gB
  let pA := probA P μ W UA gA z; let qA := rewardMassA P μ W UA gA z
  let pB := probB P μ W UB gB z; let qB := rewardMassB P μ W UB gB z
  let E := condMeanReward P μ W z
  have hA := sum_sub_half_mul P.A (fun k ↦ qA k + E k * pB k) (fun k ↦ qA k * pB k)
    (fun k ↦ qA k * (1 - pB k / 2) + E k * pB k) fun _ _ ↦ by ring
  have hB := sum_sub_half_mul P.B (fun k ↦ qB k + E k * pA k) (fun k ↦ pA k * qB k)
    (fun k ↦ qB k * (1 - pA k / 2) + E k * pA k) fun _ _ ↦ by ring
  have hC := sum_sub_half_mul (P.C ∪ P.AB) (fun k ↦ E k * (pA k + pB k))
    (fun k ↦ E k * pA k * pB k) (fun k ↦ E k * (pA k * (1 - pB k / 2) + pB k))
    fun _ _ ↦ by ring
  have h1 : 0 ≤ ∑ k ∈ P.A, (qA k * (1 - pB k / 2) + E k * pB k) := Finset.sum_nonneg fun k _ ↦
    add_nonneg (mul_nonneg (hqA k) (by linarith [(hpB k).2])) (mul_nonneg (hE k) (hpB k).1)
  have h2 : 0 ≤ ∑ k ∈ P.B, (qB k * (1 - pA k / 2) + E k * pA k) := Finset.sum_nonneg fun k _ ↦
    add_nonneg (mul_nonneg (hqB k) (by linarith [(hpA k).2])) (mul_nonneg (hE k) (hpA k).1)
  have h3 : 0 ≤ ∑ k ∈ P.C ∪ P.AB, E k * (pA k * (1 - pB k / 2) + pB k) :=
    Finset.sum_nonneg fun k _ ↦ mul_nonneg (hE k)
      (add_nonneg (mul_nonneg (hpA k).1 (by linarith [(hpB k).2])) (hpB k).1)
  linarith

/-- Upper bound `H(g^A, g^B) ≤ 2 ∑_k E_k` on the exact potential function. -/
theorem potentialFun_le (P : ResourcePartition n) (μ : Measure Ω) [IsProbabilityMeasure μ]
    {W : Fin n → Ω → ℝ} {UA UB : Ω → ℝ} (hW_meas : ∀ k, Measurable (W k))
    (hUA : Measurable UA) (hUB : Measurable UB) (hW_int : ∀ k, Integrable (W k) μ)
    (hW_nonneg : ∀ k ω, 0 ≤ W k ω) {z : P.AB → ℝ} (hz_nonneg : ∀ k, 0 ≤ z k)
    (gA : StrategyA P) (gB : StrategyB P) :
    potentialFun P μ W UA UB gA gB z ≤ 2 * ∑ k : Fin n, condMeanReward P μ W z k := by
  rw [potentialFun_def]
  obtain ⟨hpA, hpB, hqA, hqB, hE⟩ :=
    potential_data_bounds P μ hW_meas hUA hUB hW_nonneg hz_nonneg gA gB
  let pA := probA P μ W UA gA z; let qA := rewardMassA P μ W UA gA z
  let pB := probB P μ W UB gB z; let qB := rewardMassB P μ W UB gB z
  let E := condMeanReward P μ W z
  have hcol : 0 ≤ (1 / 2 : ℝ) * ((∑ k ∈ P.A, qA k * pB k) + (∑ k ∈ P.B, pA k * qB k) +
      ∑ k ∈ P.C ∪ P.AB, E k * pA k * pB k) :=
    mul_nonneg (by positivity) (add_nonneg (add_nonneg
      (Finset.sum_nonneg fun k _ ↦ mul_nonneg (hqA k) (hpB k).1)
      (Finset.sum_nonneg fun k _ ↦ mul_nonneg (hpA k).1 (hqB k)))
      (Finset.sum_nonneg fun k _ ↦ mul_nonneg (mul_nonneg (hE k) (hpA k).1) (hpB k).1))
  have hA : ∑ k ∈ P.A, (qA k + E k * pB k) ≤ ∑ k ∈ P.A, (2 * E k) :=
    Finset.sum_le_sum fun k hk ↦ by
      have hq : qA k ≤ E k := by
        simpa only [qA, E, rewardMassA_def, condMeanReward_of_notMem_AB P μ W z
          (Finset.disjoint_left.mp P.disjoint_AAB hk)] using rewardMass_integral_le μ (hW_int k)
          (hW_nonneg k) (measurable_action_z hW_meas hUA gA.toFun gA.measurable_toFun z) k
      linarith [mul_le_mul_of_nonneg_left (hpB k).2 (hE k)]
  have hB : ∑ k ∈ P.B, (qB k + E k * pA k) ≤ ∑ k ∈ P.B, (2 * E k) :=
    Finset.sum_le_sum fun k hk ↦ by
      have hq : qB k ≤ E k := by
        simpa only [qB, E, rewardMassB_def, condMeanReward_of_notMem_AB P μ W z
          (Finset.disjoint_left.mp P.disjoint_BAB hk)] using rewardMass_integral_le μ (hW_int k)
          (hW_nonneg k) (measurable_action_z hW_meas hUB gB.toFun gB.measurable_toFun z) k
      linarith [mul_le_mul_of_nonneg_left (hpA k).2 (hE k)]
  have hCAB : ∑ k ∈ P.C ∪ P.AB, E k * (pA k + pB k) ≤ ∑ k ∈ P.C ∪ P.AB, (2 * E k) :=
    Finset.sum_le_sum fun k _ ↦ by
      linarith [mul_le_mul_of_nonneg_left
        (show pA k + pB k ≤ 2 by linarith [(hpA k).2, (hpB k).2]) (hE k)]
  have hsum_eq : (∑ k ∈ P.A, (2 * E k)) + (∑ k ∈ P.B, (2 * E k)) +
      (∑ k ∈ P.C ∪ P.AB, (2 * E k)) = 2 * ∑ k : Fin n, E k := by
    rw [P.sum_four_blocks, Finset.sum_union P.disjoint_CAB]; simp only [← Finset.mul_sum]; ring
  linarith

/-! ### 4. Iterative Best-Response Convergence (`line 181`) -/

section ConvergenceBounds
variable {μ : Measure Ω} [IsProbabilityMeasure μ] (P : ResourcePartition n) {W : Fin n → Ω → ℝ}
  {UA UB : Ω → ℝ} (hW_meas : ∀ k, Measurable (W k)) (hUA : Measurable UA) (hUB : Measurable UB)
  (hW_int : ∀ k, Integrable (W k) μ) (hW_nonneg : ∀ k ω, 0 ≤ W k ω)
  {z : P.AB → ℝ} (hz_nonneg : ∀ k, 0 ≤ z k)
include hW_meas hUA hUB hW_int hW_nonneg hz_nonneg

/-- Strict trajectory bound for nonempty sequences (`0 < T`): `(T : ℝ) * ε < 2 * ∑ k, E_k`. -/
theorem unilateral_eps_improvement_steps_lt (seq : ℕ → ∀ i, PlayerStrategy P i) {T : ℕ}
    (hT : 0 < T) (ε : ℝ) (hstep : ∀ t < T, ∃ i : Fin 2, ∃ y : PlayerStrategy P i,
      seq (t + 1) = Function.update (seq t) i y ∧
        condUtilityProfile P μ W UA UB z i (seq t) + ε <
          condUtilityProfile P μ W UA UB z i (seq (t + 1))) :
    (T : ℝ) * ε < 2 * ∑ k : Fin n, condMeanReward P μ W z k := by
  let H : (∀ i, PlayerStrategy P i) → ℝ := fun x ↦ potentialFun P μ W UA UB (x 0) (x 1) z
  have hsum : ∑ _t ∈ Finset.range T, ε < ∑ t ∈ Finset.range T, (H (seq (t + 1)) - H (seq t)) :=
    Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr hT.ne') fun t ht ↦ by
      obtain ⟨i, y, hupd, himp⟩ := hstep t (Finset.mem_range.mp ht)
      have heq := (GameTheory.isExactPotential_iff.mp
        (isExactPotential_potentialFun P μ W UA UB z)) (seq t) i y
      rw [← hupd] at heq; linarith
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    Finset.sum_range_sub (fun t ↦ H (seq t))] at hsum
  have h0 := potentialFun_nonneg P μ hW_meas hUA hUB hW_nonneg hz_nonneg (seq 0 0) (seq 0 1)
  have hTN := potentialFun_le P μ hW_meas hUA hUB hW_int hW_nonneg hz_nonneg (seq T 0) (seq T 1)
  linarith

/-- General trajectory potential bound: along `T` unilateral steps improving player payoff by
`> ε`, `(T : ℝ) * ε ≤ 2 * ∑ k, condMeanReward P μ W z k`. -/
theorem unilateral_eps_improvement_steps_le (seq : ℕ → ∀ i, PlayerStrategy P i) (T : ℕ) (ε : ℝ)
    (hstep : ∀ t < T, ∃ i : Fin 2, ∃ y : PlayerStrategy P i,
      seq (t + 1) = Function.update (seq t) i y ∧
        condUtilityProfile P μ W UA UB z i (seq t) + ε <
          condUtilityProfile P μ W UA UB z i (seq (t + 1))) :
    (T : ℝ) * ε ≤ 2 * ∑ k : Fin n, condMeanReward P μ W z k := by
  rcases Nat.eq_zero_or_pos T with rfl | hT
  · simpa only [Nat.cast_zero, zero_mul] using mul_nonneg (by positivity)
      (Finset.sum_nonneg fun k _ ↦ condMeanReward_nonneg P μ hW_nonneg hz_nonneg k)
  · exact (unilateral_eps_improvement_steps_lt P hW_meas hUA hUB hW_int hW_nonneg hz_nonneg
      seq hT ε hstep).le

/-- Any positive-length sequence of unilateral best-response improvements exceeding `ε` has length
strictly less than `(2 * ∑ k, E_k) / ε`. -/
theorem bestResponse_eps_improvement_steps_lt (seq : ℕ → ∀ i, PlayerStrategy P i) {T : ℕ}
    (hT : 0 < T) {ε : ℝ} (hε : 0 < ε) (hstep : ∀ t < T, ∃ i : Fin 2, ∃ y : PlayerStrategy P i,
      GameTheory.IsBestResponse (condUtilityProfile P μ W UA UB z) i (seq t) y ∧
        seq (t + 1) = Function.update (seq t) i y ∧
        condUtilityProfile P μ W UA UB z i (seq t) + ε <
          condUtilityProfile P μ W UA UB z i (seq (t + 1))) :
    (T : ℝ) * ε < 2 * ∑ k : Fin n, condMeanReward P μ W z k ∧
      (T : ℝ) < (2 * ∑ k : Fin n, condMeanReward P μ W z k) / ε := by
  have hlt := unilateral_eps_improvement_steps_lt P hW_meas hUA hUB hW_int hW_nonneg hz_nonneg
    seq hT ε fun t ht ↦ let ⟨i, y, _, hupd, himp⟩ := hstep t ht; ⟨i, y, hupd, himp⟩
  exact ⟨hlt, (lt_div_iff₀ hε).mpr hlt⟩
end ConvergenceBounds

section IterBestResponse
variable [NeZero n] (P : ResourcePartition n) (μ : Measure Ω) [SFinite μ] (W : Fin n → Ω → ℝ)
  (UA UB : Ω → ℝ) (hW : ∀ k, Measurable (W k)) (hUA : Measurable UA) (hUB : Measurable UB)
  (z : P.AB → ℝ) (ε : ℝ)

/-- One step of the iterative best-response dynamics: switches whichever player has a best response
improving conditional payoff by `> ε`, or stays fixed at an `ε`-Nash equilibrium. -/
noncomputable def iterBestResponseStep (x : ∀ i, PlayerStrategy P i) : ∀ i, PlayerStrategy P i :=
  if condUtilityProfile P μ W UA UB z 0 x + ε <
      condUtilityProfile P μ W UA UB z 0 (Function.update x 0 (bestResponseA P μ W UB (x 1) hW hUB))
  then Function.update x 0 (bestResponseA P μ W UB (x 1) hW hUB)
  else if condUtilityProfile P μ W UA UB z 1 x + ε <
      condUtilityProfile P μ W UA UB z 1 (Function.update x 1 (bestResponseB P μ W UA (x 0) hW hUA))
  then Function.update x 1 (bestResponseB P μ W UA (x 0) hW hUA)
  else x
theorem iterBestResponseStep_def (x : ∀ i, PlayerStrategy P i) :
    iterBestResponseStep P μ W UA UB hW hUA hUB z ε x =
      if condUtilityProfile P μ W UA UB z 0 x + ε <
          condUtilityProfile P μ W UA UB z 0
            (Function.update x 0 (bestResponseA P μ W UB (x 1) hW hUB)) then
        Function.update x 0 (bestResponseA P μ W UB (x 1) hW hUB)
      else if condUtilityProfile P μ W UA UB z 1 x + ε <
          condUtilityProfile P μ W UA UB z 1
            (Function.update x 1 (bestResponseB P μ W UA (x 0) hW hUA)) then
        Function.update x 1 (bestResponseB P μ W UA (x 0) hW hUA)
      else x := (rfl)

/-- Explicit sequence generated by the iterative best-response algorithm starting from `x₀`. -/
noncomputable def iterBestResponseSeq (x₀ : ∀ i, PlayerStrategy P i) :
    ℕ → ∀ i, PlayerStrategy P i
  | 0 => x₀
  | t + 1 => iterBestResponseStep P μ W UA UB hW hUA hUB z ε (iterBestResponseSeq x₀ t)
@[simp] theorem iterBestResponseSeq_zero (x₀ : ∀ i, PlayerStrategy P i) :
    iterBestResponseSeq P μ W UA UB hW hUA hUB z ε x₀ 0 = x₀ := (rfl)
@[simp] theorem iterBestResponseSeq_succ (x₀ : ∀ i, PlayerStrategy P i) (t : ℕ) :
    iterBestResponseSeq P μ W UA UB hW hUA hUB z ε x₀ (t + 1) =
      iterBestResponseStep P μ W UA UB hW hUA hUB z ε
        (iterBestResponseSeq P μ W UA UB hW hUA hUB z ε x₀ t) := (rfl)

/-- Any `ε`-Nash equilibrium is a fixed point of `iterBestResponseStep`. -/
theorem iterBestResponseStep_eq_self_of_isEpsNashEquilibriumOn {x : ∀ i, PlayerStrategy P i}
    (hEq : GameTheory.IsEpsNashEquilibriumOn (fun _ ↦ Set.univ)
      (condUtilityProfile P μ W UA UB z) ε x) :
    iterBestResponseStep P μ W UA UB hW hUA hUB z ε x = x := by
  rw [iterBestResponseStep_def]
  have h0 : ¬ condUtilityProfile P μ W UA UB z 0 x + ε < condUtilityProfile P μ W UA UB z 0
      (Function.update x 0 (bestResponseA P μ W UB (x 1) hW hUB)) :=
    not_lt.mpr (hEq.2 0 (bestResponseA P μ W UB (x 1) hW hUB) trivial)
  have h1 : ¬ condUtilityProfile P μ W UA UB z 1 x + ε < condUtilityProfile P μ W UA UB z 1
      (Function.update x 1 (bestResponseB P μ W UA (x 0) hW hUA)) :=
    not_lt.mpr (hEq.2 1 (bestResponseB P μ W UA (x 0) hW hUA) trivial)
  split_ifs; rfl
end IterBestResponse

section IterConvergence
variable [NeZero n] {μ : Measure Ω} [IsProbabilityMeasure μ] (P : ResourcePartition n)
  {W : Fin n → Ω → ℝ} {UA UB : Ω → ℝ} (hW_meas : ∀ k, Measurable (W k)) (hUA : Measurable UA)
  (hUB : Measurable UB) (hW_int : ∀ k, Integrable (W k) μ) (hW_nonneg : ∀ k ω, 0 ≤ W k ω)
  {z : P.AB → ℝ} (hz_nonneg : ∀ k, 0 ≤ z k) {ε : ℝ} (hε : 0 < ε)
include hW_meas hUA hUB hW_int hW_nonneg hz_nonneg hε

/-- `iterBestResponseSeq` visits an `ε`-approximate Nash equilibrium within
`Nat.floor ((2 * ∑ k, condMeanReward P μ W z k) / ε)` steps. -/
theorem iterBestResponseSeq_reaches_isEpsNashEquilibriumOn (x₀ : ∀ i, PlayerStrategy P i) :
    ∃ t ≤ Nat.floor ((2 * ∑ k : Fin n, condMeanReward P μ W z k) / ε),
      GameTheory.IsEpsNashEquilibriumOn (fun _ ↦ Set.univ)
        (condUtilityProfile P μ W UA UB z) ε
        (iterBestResponseSeq P μ W UA UB hW_meas hUA hUB z ε x₀ t) := by
  by_contra! hno
  let N := Nat.floor ((2 * ∑ k : Fin n, condMeanReward P μ W z k) / ε)
  let seq := iterBestResponseSeq P μ W UA UB hW_meas hUA hUB z ε x₀
  have hstep : ∀ t < N + 1, ∃ i : Fin 2, ∃ y : PlayerStrategy P i,
      seq (t + 1) = Function.update (seq t) i y ∧
        condUtilityProfile P μ W UA UB z i (seq t) + ε <
          condUtilityProfile P μ W UA UB z i (seq (t + 1)) := fun t ht ↦ by
    dsimp only [seq]; rw [iterBestResponseSeq_succ, iterBestResponseStep_def]
    split_ifs with h0 h1
    · exact ⟨0, bestResponseA P μ W UB (seq t 1) hW_meas hUB, rfl, h0⟩
    · exact ⟨1, bestResponseB P μ W UA (seq t 0) hW_meas hUA, rfl, h1⟩
    · refine False.elim (hno t (Nat.lt_succ_iff.mp ht) ⟨fun _ ↦ trivial, fun i y _ ↦ ?_⟩)
      fin_cases i
      · have hbr := isBestResponse_bestResponseA P W UA UB hW_meas hUA hUB hW_int z (seq t) y
        simp only [Fin.zero_eta] at *; linarith [not_lt.mp h0]
      · have hbr := isBestResponse_bestResponseB P W UA UB hW_meas hUA hUB hW_int z (seq t) y
        simp only [Fin.mk_one] at *; linarith [not_lt.mp h1]
  have hdiv : ((N + 1 : ℕ) : ℝ) < (2 * ∑ k : Fin n, condMeanReward P μ W z k) / ε :=
    (lt_div_iff₀ hε).mpr (unilateral_eps_improvement_steps_lt P hW_meas hUA hUB hW_int hW_nonneg
      hz_nonneg seq (Nat.succ_pos N) ε hstep)
  have hfloor := Nat.lt_floor_add_one ((2 * ∑ k : Fin n, condMeanReward P μ W z k) / ε)
  rw [Nat.cast_add, Nat.cast_one] at hdiv; linarith

/-- The profile at step `Nat.floor ((2 * ∑ k, condMeanReward P μ W z k) / ε)` of
`iterBestResponseSeq` is an `ε`-approximate Nash equilibrium. -/
theorem iterBestResponseSeq_isEpsNashEquilibriumOn_floor (x₀ : ∀ i, PlayerStrategy P i) :
    GameTheory.IsEpsNashEquilibriumOn (fun _ ↦ Set.univ)
      (condUtilityProfile P μ W UA UB z) ε
      (iterBestResponseSeq P μ W UA UB hW_meas hUA hUB z ε x₀
        (Nat.floor ((2 * ∑ k : Fin n, condMeanReward P μ W z k) / ε))) := by
  obtain ⟨t, htN, hEq⟩ := iterBestResponseSeq_reaches_isEpsNashEquilibriumOn P hW_meas hUA hUB
    hW_int hW_nonneg hz_nonneg hε x₀
  have hconst : ∀ d : ℕ, iterBestResponseSeq P μ W UA UB hW_meas hUA hUB z ε x₀ (t + d) =
      iterBestResponseSeq P μ W UA UB hW_meas hUA hUB z ε x₀ t := fun d ↦ by
    induction d with
    | zero => rfl
    | succ d ih =>
      rw [← add_assoc, iterBestResponseSeq_succ, ih]
      exact iterBestResponseStep_eq_self_of_isEpsNashEquilibriumOn P μ W UA UB hW_meas
        hUA hUB z ε hEq
  rw [(Nat.add_sub_of_le htN).symm, hconst]; exact hEq
end IterConvergence

end MeasurableContext

end Papers.arxiv_2306_08791
