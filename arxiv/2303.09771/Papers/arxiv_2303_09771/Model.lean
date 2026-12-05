module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sayar Karmakar, Moumanti Podder, Souvik
   Roy, Soumyarup Sadhukhan, "The spread of an epidemic: a game-theoretic approach",
   arXiv:2303.09771 (v1), https://arxiv.org/abs/2303.09771v1. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.GameTheory.Basic
public import Mathlib.Topology.UnitInterval
public import Papers.arxiv_2303_09771.Schedule

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Epidemic Game Model, Best Responses, and Deterministic Virus Spread Dynamics

States, viral exposure, agent utility, best-response uniqueness, deterministic
virus spread process (`dvsp`), off-diagonal scaling invariance (`g_{ij} = c`), cylinder
measurability, and permutation equivariance for the epidemic game on `Fin n`.

## Main declarations

- `Papers.arxiv_2303_09771.EpidemicState`: state $(I(S), a_N(S))$ on `Fin n`.
- `Papers.arxiv_2303_09771.completeGraph`, `constImmunity`, `initialState`: Section 3
  homogeneous parameters (`g_{ij} = 1` for `i ≠ j`, `τ(i) = τ`, `I(S_0) = {0}`, `a_i(S_0) = a`).
- `Papers.arxiv_2303_09771.viralExposure`, `agentUtility`, `bestResponseSet`, `bestResponse`:
  exposure $r_i(S)$, utility $u_i(S)$, best-response correspondence via `GameTheory.IsBestResponse`,
  and closed-form best response $b_i(S)$.
- `Papers.arxiv_2303_09771.bestResponseSet_eq_singleton`: unique best response.
- `Papers.arxiv_2303_09771.dvspMid`, `dvspStep`, `dvsp`, `dvspMidAt`: DVSP evolution.
- `Papers.arxiv_2303_09771.dvsp_const_offDiag_eq`: invariance under nonzero scaling `g_{ij} = c`.
- `Papers.arxiv_2303_09771.dvsp_perm`: permutation equivariance fixing `0`.

## Source correspondence

Source: `diseasepaper.tex` (`arXiv:2303.09771v1`):
- `diseasepaper.tex:174-246, 1200-1232`:
  `EpidemicState`, `viralExposure`, `agentUtility`, `bestResponseSet`, `bestResponse`,
  `bestResponseSet_eq_singleton`, `dvspMid`, `dvspStep`, `dvsp`, `dvspMidAt`.
- `diseasepaper.tex:385-393`: `completeGraph`, `constImmunity`, `initialState`, and
  `dvsp_const_offDiag_eq`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Finset

namespace Papers.arxiv_2303_09771

section StatesAndParameters

/-- A state $S = (I(S), a_N(S))$ of the epidemic game on `Fin n`. -/
@[ext]
structure EpidemicState (n : ℕ) where
  /-- The set $I(S)$ of currently infected agents. -/
  infected : Finset (Fin n)
  /-- The current action profile $a_N(S) \in [0, 1]^n$. -/
  action : Fin n → unitInterval

/-- Update agent `i`'s action in state `S` to `a`, leaving `infected` and other actions fixed. -/
def EpidemicState.updateAction {n : ℕ} (S : EpidemicState n) (i : Fin n) (a : unitInterval) :
    EpidemicState n := ⟨S.infected, Function.update S.action i a⟩

theorem EpidemicState.updateAction_def {n : ℕ} (S : EpidemicState n) (i : Fin n)
    (a : unitInterval) : S.updateAction i a = ⟨S.infected, Function.update S.action i a⟩ := rfl

@[simp, grind =] theorem EpidemicState.infected_updateAction {n : ℕ} (S : EpidemicState n)
    (i : Fin n) (a : unitInterval) : (S.updateAction i a).infected = S.infected := rfl

@[simp, grind =] theorem EpidemicState.action_updateAction {n : ℕ} (S : EpidemicState n)
    (i : Fin n) (a : unitInterval) :
    (S.updateAction i a).action = Function.update S.action i a := rfl

/-- Unit off-diagonal interaction matrix $g_{ij} = \mathbf{1}_{i \neq j}$ on `Fin n`. -/
def completeGraph (n : ℕ) : Fin n → Fin n → ℝ := fun i j ↦ if i = j then 0 else 1

theorem completeGraph_def (n : ℕ) :
    completeGraph n = fun i j ↦ if i = j then 0 else 1 := rfl

@[simp, grind =] theorem completeGraph_self {n : ℕ} (i : Fin n) : completeGraph n i i = 0 := by
  simp [completeGraph]

theorem completeGraph_of_ne {n : ℕ} {i j : Fin n} (h : i ≠ j) : completeGraph n i j = 1 := by
  simp [completeGraph, h]

theorem completeGraph_nonneg {n : ℕ} (i j : Fin n) : 0 ≤ completeGraph n i j := by
  by_cases h : i = j <;> simp [completeGraph, h]

/-- Homogeneous immunity profile assigning `τ` to every agent in `Fin n`. -/
def constImmunity (n : ℕ) (τ : ℝ) : Fin n → ℝ := fun _ ↦ τ

theorem constImmunity_def (n : ℕ) (τ : ℝ) : constImmunity n τ = fun _ ↦ τ := rfl

@[simp, grind =] theorem constImmunity_apply {n : ℕ} (τ : ℝ) (i : Fin n) :
    constImmunity n τ i = τ := rfl

/-- Homogeneous initial epidemic state on `Fin n` with `infected = {0}` and uniform action `a`. -/
def initialState (n : ℕ) [NeZero n] (a : unitInterval) : EpidemicState n := ⟨{0}, fun _ ↦ a⟩

theorem initialState_def (n : ℕ) [NeZero n] (a : unitInterval) :
    initialState n a = ⟨{0}, fun _ ↦ a⟩ := rfl

@[simp, grind =] theorem infected_initialState (n : ℕ) [NeZero n] (a : unitInterval) :
    (initialState n a).infected = {0} := rfl

@[simp, grind =] theorem action_initialState (n : ℕ) [NeZero n] (a : unitInterval) (i : Fin n) :
    (initialState n a).action i = a := rfl

end StatesAndParameters

section ExposureUtilityBestResponse

/-- Viral exposure $r_i(S)$ of agent `i` in state `S` under interaction weights `g`. -/
noncomputable def viralExposure {n : ℕ} (g : Fin n → Fin n → ℝ) (S : EpidemicState n)
    (i : Fin n) : ℝ :=
  let denom := ∑ j ∈ Finset.univ.erase i, g i j * (S.action j : ℝ)
  if denom = 0 then 0 else (∑ j ∈ S.infected.erase i, g i j * (S.action j : ℝ)) / denom

theorem viralExposure_def {n : ℕ} (g : Fin n → Fin n → ℝ) (S : EpidemicState n) (i : Fin n) :
    viralExposure g S i =
      let denom := ∑ j ∈ Finset.univ.erase i, g i j * (S.action j : ℝ)
      if denom = 0 then 0
      else (∑ j ∈ S.infected.erase i, g i j * (S.action j : ℝ)) / denom := rfl

/-- Ratio formula for `viralExposure g S i` using totalized real division (`x / 0 = 0`). -/
theorem viralExposure_eq_div {n : ℕ} (g : Fin n → Fin n → ℝ) (S : EpidemicState n) (i : Fin n) :
    viralExposure g S i = (∑ j ∈ S.infected.erase i, g i j * (S.action j : ℝ)) /
      (∑ j ∈ Finset.univ.erase i, g i j * (S.action j : ℝ)) := by
  rw [viralExposure_def]; dsimp only; split_ifs with h <;> simp [h]

/-- Nonnegativity of `viralExposure g S i` under nonnegative off-diagonal weights from `i`. -/
theorem viralExposure_nonneg {n : ℕ} {g : Fin n → Fin n → ℝ} {S : EpidemicState n} {i : Fin n}
    (hg : ∀ j ≠ i, 0 ≤ g i j) : 0 ≤ viralExposure g S i := by
  rw [viralExposure_eq_div]
  exact div_nonneg
    (Finset.sum_nonneg fun j hj ↦ mul_nonneg (hg j (Finset.ne_of_mem_erase hj)) (S.action j).2.1)
    (Finset.sum_nonneg fun j hj ↦ mul_nonneg (hg j (Finset.ne_of_mem_erase hj)) (S.action j).2.1)

/-- Upper bound `viralExposure g S i ≤ 1` under nonnegative off-diagonal weights from `i`. -/
theorem viralExposure_le_one {n : ℕ} {g : Fin n → Fin n → ℝ} {S : EpidemicState n} {i : Fin n}
    (hg : ∀ j ≠ i, 0 ≤ g i j) : viralExposure g S i ≤ 1 := by
  rw [viralExposure_eq_div]
  exact div_le_one_of_le₀
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset_erase i (Finset.subset_univ _))
      fun j hj _ ↦ mul_nonneg (hg j (Finset.ne_of_mem_erase hj)) (S.action j).2.1)
    (Finset.sum_nonneg fun j hj ↦ mul_nonneg (hg j (Finset.ne_of_mem_erase hj)) (S.action j).2.1)

@[simp, grind =] theorem viralExposure_updateAction_self {n : ℕ} (g : Fin n → Fin n → ℝ)
    (S : EpidemicState n) (i : Fin n) (a : unitInterval) :
    viralExposure g (S.updateAction i a) i = viralExposure g S i := by
  simp only [viralExposure_eq_div, EpidemicState.infected_updateAction,
    EpidemicState.action_updateAction]
  congr 1 <;> exact Finset.sum_congr rfl fun j hj ↦ by
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]

/-- On `completeGraph n`, `viralExposure` is the unweighted action ratio excluding `i`. -/
theorem viralExposure_completeGraph {n : ℕ} (S : EpidemicState n) (i : Fin n) :
    viralExposure (completeGraph n) S i =
      (∑ j ∈ S.infected.erase i, (S.action j : ℝ)) /
        (∑ j ∈ Finset.univ.erase i, (S.action j : ℝ)) := by
  rw [viralExposure_eq_div]
  congr 1 <;> exact Finset.sum_congr rfl fun j hj ↦ by
    rw [completeGraph_of_ne (Finset.ne_of_mem_erase hj).symm, one_mul]

/-- Utility $u_i(S)$ of agent `i` in state `S` under reward `f`, weights `g`, and immunity `τ`. -/
noncomputable def agentUtility {n : ℕ} (f : unitInterval → unitInterval) (g : Fin n → Fin n → ℝ)
    (τ : Fin n → ℝ) (S : EpidemicState n) (i : Fin n) : ℝ :=
  if i ∉ S.infected ∧ (S.action i : ℝ) * viralExposure g S i ≤ τ i
  then 1 + (f (S.action i) : ℝ)
  else (f (S.action i) : ℝ)

theorem agentUtility_def {n : ℕ} (f : unitInterval → unitInterval) (g : Fin n → Fin n → ℝ)
    (τ : Fin n → ℝ) (S : EpidemicState n) (i : Fin n) :
    agentUtility f g τ S i =
      if i ∉ S.infected ∧ (S.action i : ℝ) * viralExposure g S i ≤ τ i
      then 1 + (f (S.action i) : ℝ)
      else (f (S.action i) : ℝ) := rfl

/-- Strategic-form payoff induced by fixing the infected set `I` of `S`. -/
noncomputable def strategicUtility {n : ℕ} (f : unitInterval → unitInterval)
    (g : Fin n → Fin n → ℝ) (τ : Fin n → ℝ) (I : Finset (Fin n)) (i : Fin n)
    (x : Fin n → unitInterval) : ℝ :=
  agentUtility f g τ ⟨I, x⟩ i

theorem strategicUtility_def {n : ℕ} (f : unitInterval → unitInterval) (g : Fin n → Fin n → ℝ)
    (τ : Fin n → ℝ) (I : Finset (Fin n)) (i : Fin n) (x : Fin n → unitInterval) :
    strategicUtility f g τ I i x = agentUtility f g τ ⟨I, x⟩ i := rfl

/-- Argmax best-response set $\arg\max_{a \in [0, 1]} u_i(I(S), (a \vee a_{-i}(S)))$,
formulated directly using `GameTheory.IsBestResponse`. -/
def bestResponseSet {n : ℕ} (f : unitInterval → unitInterval) (g : Fin n → Fin n → ℝ)
    (τ : Fin n → ℝ) (S : EpidemicState n) (i : Fin n) : Set unitInterval :=
  {a : unitInterval | GameTheory.IsBestResponse (strategicUtility f g τ S.infected) i S.action a}

theorem bestResponseSet_def {n : ℕ} (f : unitInterval → unitInterval) (g : Fin n → Fin n → ℝ)
    (τ : Fin n → ℝ) (S : EpidemicState n) (i : Fin n) :
    bestResponseSet f g τ S i =
      {a | GameTheory.IsBestResponse (strategicUtility f g τ S.infected) i S.action a} := rfl

@[simp, grind =]
theorem mem_bestResponseSet_iff {n : ℕ} {f : unitInterval → unitInterval}
    {g : Fin n → Fin n → ℝ} {τ : Fin n → ℝ} {S : EpidemicState n} {i : Fin n}
    {a : unitInterval} :
    a ∈ bestResponseSet f g τ S i ↔
      IsMaxOn (fun x ↦ agentUtility f g τ (S.updateAction i x) i) Set.univ a := by
  simp only [bestResponseSet_def, Set.mem_ofPred_eq, GameTheory.isBestResponse_iff,
    strategicUtility_def, EpidemicState.updateAction_def, isMaxOn_univ_iff]

/-- Unique best-response action $b_i(S) \in [0, 1]$ of agent `i` in state `S`. -/
noncomputable def bestResponse {n : ℕ} (g : Fin n → Fin n → ℝ) (τ : Fin n → ℝ)
    (S : EpidemicState n) (i : Fin n) : unitInterval :=
  if i ∈ S.infected then 1 else if viralExposure g S i = 0 then 1
  else Set.projIcc 0 1 zero_le_one (min 1 (τ i / viralExposure g S i))

theorem bestResponse_def {n : ℕ} (g : Fin n → Fin n → ℝ) (τ : Fin n → ℝ) (S : EpidemicState n)
    (i : Fin n) :
    bestResponse g τ S i =
      if i ∈ S.infected then 1 else if viralExposure g S i = 0 then 1
      else Set.projIcc 0 1 zero_le_one (min 1 (τ i / viralExposure g S i)) := rfl

theorem bestResponse_of_mem_infected {n : ℕ} {g : Fin n → Fin n → ℝ} {τ : Fin n → ℝ}
    {S : EpidemicState n} {i : Fin n} (hi : i ∈ S.infected) : bestResponse g τ S i = 1 := by
  simp [bestResponse, hi]

theorem bestResponse_of_viralExposure_eq_zero {n : ℕ} {g : Fin n → Fin n → ℝ} {τ : Fin n → ℝ}
    {S : EpidemicState n} {i : Fin n} (hr : viralExposure g S i = 0) :
    bestResponse g τ S i = 1 := by by_cases hi : i ∈ S.infected <;> simp [bestResponse, hi, hr]

/-- Real coercion of `bestResponse g τ S i` when `i ∉ S.infected` and `0 < viralExposure g S i`. -/
theorem coe_bestResponse_of_notMem_of_pos {n : ℕ} {g : Fin n → Fin n → ℝ} {τ : Fin n → ℝ}
    {S : EpidemicState n} {i : Fin n} (hi : i ∉ S.infected) (hr : 0 < viralExposure g S i)
    (hτ : 0 ≤ τ i) : (bestResponse g τ S i : ℝ) = min 1 (τ i / viralExposure g S i) := by
  have hmem : min 1 (τ i / viralExposure g S i) ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨le_min zero_le_one (div_nonneg hτ hr.le), min_le_left _ _⟩
  simp [bestResponse, hi, hr.ne', Set.projIcc_of_mem zero_le_one hmem]

/-- Playing `bestResponse g τ S i` keeps an uninfected agent's exposure product `≤ τ i`. -/
theorem coe_bestResponse_mul_viralExposure_le {n : ℕ} {g : Fin n → Fin n → ℝ} {τ : Fin n → ℝ}
    {S : EpidemicState n} {i : Fin n} (hi : i ∉ S.infected) (hg : ∀ j ≠ i, 0 ≤ g i j)
    (hτ : 0 ≤ τ i) : (bestResponse g τ S i : ℝ) * viralExposure g S i ≤ τ i := by
  rcases (viralExposure_nonneg (S := S) hg).eq_or_lt with hr0 | hrpos
  · simp [← hr0, hτ]
  · rw [coe_bestResponse_of_notMem_of_pos hi hrpos hτ]
    exact (mul_le_mul_of_nonneg_right (min_le_right _ _) hrpos.le).trans_eq
      (div_mul_cancel₀ (τ i) hrpos.ne')

/-- For strictly increasing `f : [0, 1] → [0, 1]`, nonnegative off-diagonal weights from `i`, and
`0 < τ i`, `bestResponse g τ S i` is the unique utility maximizer of agent `i`. -/
theorem bestResponseSet_eq_singleton {n : ℕ} {f : unitInterval → unitInterval}
    {g : Fin n → Fin n → ℝ} {τ : Fin n → ℝ} (S : EpidemicState n) (i : Fin n)
    (hf : StrictMono f) (hg : ∀ j ≠ i, 0 ≤ g i j) (hτ : 0 < τ i) :
    bestResponseSet f g τ S i = {bestResponse g τ S i} := by
  let b := bestResponse g τ S i
  let u : unitInterval → ℝ := fun x ↦ agentUtility f g τ (S.updateAction i x) i
  have hu : ∀ x, u x = if i ∉ S.infected ∧ (x : ℝ) * viralExposure g S i ≤ τ i
      then 1 + (f x : ℝ) else (f x : ℝ) := fun x ↦ by simp [u, agentUtility]
  suffices hstrict : ∀ x : unitInterval, x ≠ b → u x < u b by
    ext a
    simp only [mem_bestResponseSet_iff, Set.mem_singleton_iff, isMaxOn_univ_iff]
    refine ⟨fun ha ↦ by_contra fun hne ↦ (hstrict a hne).not_ge (ha b), ?_⟩
    rintro rfl x; exact (eq_or_ne x b).elim (fun h ↦ h ▸ le_rfl) fun hne ↦ (hstrict x hne).le
  intro x hxb
  by_cases hi : i ∈ S.infected
  · have hb : b = 1 := bestResponse_of_mem_infected hi
    simp only [hu, hi, not_true_eq_false, false_and, ↓reduceIte, hb]
    exact Subtype.coe_lt_coe.mpr (hf (lt_of_le_of_ne x.2.2 (hb ▸ hxb)))
  · rcases (viralExposure_nonneg (S := S) hg).eq_or_lt with hr0 | hrpos
    · have hb : b = 1 := bestResponse_of_viralExposure_eq_zero hr0.symm
      simp only [hu, hi, not_false_eq_true, ← hr0, mul_zero, hτ.le, and_self, ↓reduceIte, hb]
      linarith [Subtype.coe_lt_coe.mpr (hf (lt_of_le_of_ne x.2.2 (hb ▸ hxb)))]
    · have hb_le : (b : ℝ) * viralExposure g S i ≤ τ i :=
        coe_bestResponse_mul_viralExposure_le hi hg hτ.le
      have hb_coe : (b : ℝ) = min 1 (τ i / viralExposure g S i) :=
        coe_bestResponse_of_notMem_of_pos hi hrpos hτ.le
      have hb_pos : (0 : unitInterval) < b := by
        rw [← unitInterval.coe_pos, hb_coe]; exact lt_min zero_lt_one (div_pos hτ hrpos)
      have hfb_pos : (0 : ℝ) < (f b : ℝ) :=
        lt_of_le_of_lt (f 0).2.1 (Subtype.coe_lt_coe.mpr (hf hb_pos))
      rw [show u b = 1 + (f b : ℝ) by simp [hu, hi, hb_le], hu x]
      rcases lt_or_gt_of_ne hxb with hlt | hgt
      · have hfx : (f x : ℝ) < (f b : ℝ) := Subtype.coe_lt_coe.mpr (hf hlt)
        by_cases hx_le : (x : ℝ) * viralExposure g S i ≤ τ i <;>
          simp only [hi, not_false_eq_true, hx_le, and_self, and_false, ↓reduceIte] <;> linarith
      · have hb_lt_one : (b : ℝ) < 1 := lt_of_lt_of_le (Subtype.coe_lt_coe.mpr hgt) x.2.2
        have hb_eq_div : (b : ℝ) = τ i / viralExposure g S i := by
          rcases le_total 1 (τ i / viralExposure g S i) with hge | hle
          · rw [hb_coe, min_eq_left hge] at hb_lt_one; exact absurd hb_lt_one (lt_irrefl _)
          · rw [hb_coe, min_eq_right hle]
        have hx_gt : ¬ ((x : ℝ) * viralExposure g S i ≤ τ i) := by
          rw [not_le, ← div_lt_iff₀ hrpos, ← hb_eq_div]; exact Subtype.coe_lt_coe.mpr hgt
        simp only [hi, not_false_eq_true, hx_gt, and_false, ↓reduceIte]; linarith [(f x).2.2]

end ExposureUtilityBestResponse

section DvspDynamics

/-- Midpoint state $\hat{S}$ after selected agent `i` plays `bestResponse g τ S i`. -/
noncomputable def dvspMid {n : ℕ} (g : Fin n → Fin n → ℝ) (τ : Fin n → ℝ) (S : EpidemicState n)
    (i : Fin n) : EpidemicState n := S.updateAction i (bestResponse g τ S i)

theorem dvspMid_def {n : ℕ} (g : Fin n → Fin n → ℝ) (τ : Fin n → ℝ) (S : EpidemicState n)
    (i : Fin n) : dvspMid g τ S i = S.updateAction i (bestResponse g τ S i) := rfl

@[simp, grind =] theorem infected_dvspMid {n : ℕ} (g : Fin n → Fin n → ℝ) (τ : Fin n → ℝ)
    (S : EpidemicState n) (i : Fin n) : (dvspMid g τ S i).infected = S.infected := rfl

@[simp, grind =] theorem action_dvspMid {n : ℕ} (g : Fin n → Fin n → ℝ) (τ : Fin n → ℝ)
    (S : EpidemicState n) (i : Fin n) :
    (dvspMid g τ S i).action = Function.update S.action i (bestResponse g τ S i) := rfl

@[simp, grind =] theorem viralExposure_dvspMid_self {n : ℕ} (g : Fin n → Fin n → ℝ)
    (τ : Fin n → ℝ) (S : EpidemicState n) (i : Fin n) :
    viralExposure g (dvspMid g τ S i) i = viralExposure g S i :=
  viralExposure_updateAction_self g S i _

/-- Single-epoch DVSP transition from `S` when agent `i` moves. -/
noncomputable def dvspStep {n : ℕ} (g : Fin n → Fin n → ℝ) (τ : Fin n → ℝ) (S : EpidemicState n)
    (i : Fin n) : EpidemicState n :=
  let S_hat := dvspMid g τ S i
  ⟨S.infected ∪ Finset.univ.filter (fun j ↦ τ j < (S_hat.action j : ℝ) * viralExposure g S_hat j),
    S_hat.action⟩

theorem dvspStep_def {n : ℕ} (g : Fin n → Fin n → ℝ) (τ : Fin n → ℝ) (S : EpidemicState n)
    (i : Fin n) :
    dvspStep g τ S i =
      let S_hat := dvspMid g τ S i
      ⟨S.infected ∪
          Finset.univ.filter (fun j ↦ τ j < (S_hat.action j : ℝ) * viralExposure g S_hat j),
        S_hat.action⟩ := rfl

@[simp, grind =] theorem infected_dvspStep {n : ℕ} (g : Fin n → Fin n → ℝ) (τ : Fin n → ℝ)
    (S : EpidemicState n) (i : Fin n) :
    (dvspStep g τ S i).infected =
      S.infected ∪ Finset.univ.filter
        (fun j ↦ τ j < ((dvspMid g τ S i).action j : ℝ) *
          viralExposure g (dvspMid g τ S i) j) := rfl

@[simp, grind =] theorem action_dvspStep {n : ℕ} (g : Fin n → Fin n → ℝ) (τ : Fin n → ℝ)
    (S : EpidemicState n) (i : Fin n) :
    (dvspStep g τ S i).action = (dvspMid g τ S i).action := rfl

/-- Deterministic virus spread process (DVSP) $S_t(\undertilde{v})$ starting at `S₀`. -/
noncomputable def dvsp {n : ℕ} (g : Fin n → Fin n → ℝ) (τ : Fin n → ℝ) (S₀ : EpidemicState n)
    (v : ℕ → Fin n) : ℕ → EpidemicState n
  | 0 => S₀
  | t + 1 => dvspStep g τ (dvsp g τ S₀ v t) (v t)

/-- Midpoint state $\hat{S}_t(\undertilde{v})$ at epoch `t` along the DVSP trajectory. -/
noncomputable def dvspMidAt {n : ℕ} (g : Fin n → Fin n → ℝ) (τ : Fin n → ℝ)
    (S₀ : EpidemicState n) (v : ℕ → Fin n) (t : ℕ) : EpidemicState n :=
  dvspMid g τ (dvsp g τ S₀ v t) (v t)

theorem dvspMidAt_def {n : ℕ} (g : Fin n → Fin n → ℝ) (τ : Fin n → ℝ) (S₀ : EpidemicState n)
    (v : ℕ → Fin n) (t : ℕ) : dvspMidAt g τ S₀ v t = dvspMid g τ (dvsp g τ S₀ v t) (v t) := rfl

@[simp, grind =] theorem dvsp_zero {n : ℕ} (g : Fin n → Fin n → ℝ) (τ : Fin n → ℝ)
    (S₀ : EpidemicState n) (v : ℕ → Fin n) : dvsp g τ S₀ v 0 = S₀ := rfl

@[simp, grind =] theorem dvsp_succ {n : ℕ} (g : Fin n → Fin n → ℝ) (τ : Fin n → ℝ)
    (S₀ : EpidemicState n) (v : ℕ → Fin n) (t : ℕ) :
    dvsp g τ S₀ v (t + 1) = dvspStep g τ (dvsp g τ S₀ v t) (v t) := rfl

/-- Midpoint infected set equals start-of-epoch infected set: $I(\hat{S}_t) = I(S_t)$. -/
@[simp, grind =] theorem infected_dvspMidAt {n : ℕ} (g : Fin n → Fin n → ℝ) (τ : Fin n → ℝ)
    (S₀ : EpidemicState n) (v : ℕ → Fin n) (t : ℕ) :
    (dvspMidAt g τ S₀ v t).infected = (dvsp g τ S₀ v t).infected := rfl

/-- Midpoint action profile equals `Function.update` with `bestResponse`. -/
@[simp, grind =] theorem action_dvspMidAt {n : ℕ} (g : Fin n → Fin n → ℝ) (τ : Fin n → ℝ)
    (S₀ : EpidemicState n) (v : ℕ → Fin n) (t : ℕ) :
    (dvspMidAt g τ S₀ v t).action =
      Function.update (dvsp g τ S₀ v t).action (v t)
        (bestResponse g τ (dvsp g τ S₀ v t) (v t)) := rfl

/-- Midpoint viral exposure of the moving agent `v t` equals its pre-move exposure. -/
@[simp, grind =] theorem viralExposure_dvspMidAt_self {n : ℕ} (g : Fin n → Fin n → ℝ)
    (τ : Fin n → ℝ) (S₀ : EpidemicState n) (v : ℕ → Fin n) (t : ℕ) :
    viralExposure g (dvspMidAt g τ S₀ v t) (v t) =
      viralExposure g (dvsp g τ S₀ v t) (v t) :=
  viralExposure_updateAction_self g _ _ _

/-- Next-epoch action profile equals midpoint action profile: $a_N(S_{t+1}) = a_N(\hat{S}_t)$. -/
@[simp, grind =] theorem action_dvsp_succ_eq_dvspMidAt {n : ℕ} (g : Fin n → Fin n → ℝ)
    (τ : Fin n → ℝ) (S₀ : EpidemicState n) (v : ℕ → Fin n) (t : ℕ) :
    (dvsp g τ S₀ v (t + 1)).action = (dvspMidAt g τ S₀ v t).action := rfl

theorem infected_dvsp_succ {n : ℕ} (g : Fin n → Fin n → ℝ) (τ : Fin n → ℝ)
    (S₀ : EpidemicState n) (v : ℕ → Fin n) (t : ℕ) :
    (dvsp g τ S₀ v (t + 1)).infected = (dvsp g τ S₀ v t).infected ∪
      Finset.univ.filter fun j ↦
        τ j < ((dvspMidAt g τ S₀ v t).action j : ℝ) *
          viralExposure g (dvspMidAt g τ S₀ v t) j :=
  rfl

theorem infected_subset_infected_succ {n : ℕ} (g : Fin n → Fin n → ℝ) (τ : Fin n → ℝ)
    (S₀ : EpidemicState n) (v : ℕ → Fin n) (t : ℕ) :
    (dvsp g τ S₀ v t).infected ⊆ (dvsp g τ S₀ v (t + 1)).infected := Finset.subset_union_left

/-- Monotonicity of `I(S_t)` along any DVSP trajectory. -/
theorem infected_dvsp_mono {n : ℕ} (g : Fin n → Fin n → ℝ) (τ : Fin n → ℝ) (S₀ : EpidemicState n)
    (v : ℕ → Fin n) : Monotone (fun t ↦ (dvsp g τ S₀ v t).infected) :=
  monotone_nat_of_le_succ fun t ↦ infected_subset_infected_succ g τ S₀ v t

private lemma sum_erase_const_offDiag {n : ℕ} (c : ℝ) (A : Finset (Fin n)) (f : Fin n → ℝ)
    (i : Fin n) :
    ∑ j ∈ A.erase i, (if i = j then 0 else c) * f j = c * ∑ j ∈ A.erase i, f j := by
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j hj ↦ by simp [(Finset.ne_of_mem_erase hj).symm]

/-- Scaling off-diagonal weights by `c ≠ 0` preserves `viralExposure`. -/
theorem viralExposure_const_offDiag_eq {n : ℕ} {c : ℝ} (hc : c ≠ 0) (S : EpidemicState n)
    (i : Fin n) :
    viralExposure (fun p q ↦ if p = q then 0 else c) S i = viralExposure (completeGraph n) S i := by
  rw [viralExposure_eq_div, viralExposure_completeGraph, sum_erase_const_offDiag,
    sum_erase_const_offDiag, mul_div_mul_left _ _ hc]

/-- Scaling off-diagonal weights by `c ≠ 0` induces the same DVSP trajectory as `completeGraph`. -/
theorem dvsp_const_offDiag_eq {n : ℕ} {c : ℝ} (hc : c ≠ 0) (τ : Fin n → ℝ)
    (S₀ : EpidemicState n) (v : ℕ → Fin n) :
    dvsp (fun i j ↦ if i = j then 0 else c) τ S₀ v = dvsp (completeGraph n) τ S₀ v := by
  have hstep : ∀ (S : EpidemicState n) (i : Fin n),
      dvspStep (fun p q ↦ if p = q then 0 else c) τ S i = dvspStep (completeGraph n) τ S i := by
    intro S i
    have hmid : dvspMid (fun p q ↦ if p = q then 0 else c) τ S i =
        dvspMid (completeGraph n) τ S i := by
      rw [dvspMid_def, dvspMid_def, bestResponse_def, bestResponse_def,
        viralExposure_const_offDiag_eq hc]
    rw [dvspStep_def, dvspStep_def]; dsimp only; rw [hmid]
    refine EpidemicState.ext ?_ rfl
    ext j; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      viralExposure_const_offDiag_eq hc]
  ext t : 1
  induction t with
  | zero => rfl
  | succ t ih => rw [dvsp_succ, dvsp_succ, ih, hstep]

/-- `dvsp g τ S₀ v t` depends on `v` only through `v 0, …, v (t - 1)`. -/
theorem dvsp_congr_Iio {n : ℕ} {g : Fin n → Fin n → ℝ} {τ : Fin n → ℝ} {S₀ : EpidemicState n}
    {v₁ v₂ : ℕ → Fin n} {t : ℕ} (h : ∀ s < t, v₁ s = v₂ s) :
    dvsp g τ S₀ v₁ t = dvsp g τ S₀ v₂ t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [dvsp_succ]; rw [ih fun s hs ↦ h s (Nat.lt_succ_of_lt hs), h t (Nat.lt_succ_self t)]

/-- Any predicate on `dvsp g τ S₀ v t` is cylinder-measurable in `ℕ → Fin n`. -/
theorem measurableSet_dvsp_pred {n : ℕ} (g : Fin n → Fin n → ℝ) (τ : Fin n → ℝ)
    (S₀ : EpidemicState n) (t : ℕ) (P : EpidemicState n → Prop) :
    MeasurableSet {v : ℕ → Fin n | P (dvsp g τ S₀ v t)} := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [show {v : ℕ → Fin 0 | P (dvsp g τ S₀ v t)} = ∅ by ext v; exact Fin.elim0 (v 0)]
    exact MeasurableSet.empty
  · let extPref : (Fin t → Fin n) → (ℕ → Fin n) :=
      fun w s ↦ if hs : s < t then w ⟨s, hs⟩ else ⟨0, hn⟩
    let resPref : (ℕ → Fin n) → (Fin t → Fin n) := fun v k ↦ v k.1
    have hfactor : {v : ℕ → Fin n | P (dvsp g τ S₀ v t)} =
        resPref ⁻¹' {w : Fin t → Fin n | P (dvsp g τ S₀ (extPref w) t)} := by
      ext v; simp only [Set.mem_ofPred_eq, Set.mem_preimage]
      rw [show dvsp g τ S₀ v t = dvsp g τ S₀ (extPref (resPref v)) t from
        dvsp_congr_Iio fun s hs ↦ by simp [extPref, resPref, hs]]
    rw [hfactor]
    exact (Measurable.of_eval fun k ↦ measurable_pi_apply k.1) (Set.to_countable _).measurableSet

private def permState {n : ℕ} (σ : Equiv.Perm (Fin n)) (S : EpidemicState n) : EpidemicState n :=
  ⟨S.infected.map σ.toEmbedding, fun i ↦ S.action (σ.symm i)⟩

@[simp] private lemma infected_permState {n : ℕ} (σ : Equiv.Perm (Fin n)) (S : EpidemicState n) :
    (permState σ S).infected = S.infected.map σ.toEmbedding := rfl

@[simp] private lemma action_permState {n : ℕ} (σ : Equiv.Perm (Fin n)) (S : EpidemicState n)
    (i : Fin n) : (permState σ S).action i = S.action (σ.symm i) := rfl

private lemma sum_erase_perm {n : ℕ} (σ : Equiv.Perm (Fin n)) (A : Finset (Fin n)) (f : Fin n → ℝ)
    (i : Fin n) :
    ∑ j ∈ (A.map σ.toEmbedding).erase (σ i), f (σ.symm j) = ∑ k ∈ A.erase i, f k := by
  refine Finset.sum_bij (fun j _ ↦ σ.symm j) ?_ (fun _ _ _ _ h ↦ σ.symm.injective h) ?_
    fun _ _ ↦ rfl
  · intro j hj; rw [Finset.mem_erase] at hj ⊢
    rcases Finset.mem_map.mp hj.2 with ⟨k, hk, rfl⟩
    exact ⟨fun h ↦ hj.1 (by simpa using congrArg σ h), by simpa using hk⟩
  · intro k hk; rw [Finset.mem_erase] at hk
    exact ⟨σ k, Finset.mem_erase.mpr ⟨σ.injective.ne hk.1, Finset.mem_map.mpr ⟨k, hk.2, rfl⟩⟩,
      σ.symm_apply_apply k⟩

private lemma viralExposure_permState {n : ℕ} (σ : Equiv.Perm (Fin n)) (S : EpidemicState n)
    (i : Fin n) : viralExposure (completeGraph n) (permState σ S) (σ i) =
      viralExposure (completeGraph n) S i := by
  rw [viralExposure_completeGraph, viralExposure_completeGraph]
  have huniv : (Finset.univ : Finset (Fin n)).map σ.toEmbedding = Finset.univ := by ext j; simp
  have hden := sum_erase_perm σ Finset.univ (fun k ↦ (S.action k : ℝ)) i
  rw [huniv] at hden
  exact congrArg₂ (· / ·) (sum_erase_perm σ S.infected (fun k ↦ (S.action k : ℝ)) i) hden

private lemma dvspStep_permState {n : ℕ} (τ : ℝ) (σ : Equiv.Perm (Fin n)) (S : EpidemicState n)
    (i : Fin n) : dvspStep (completeGraph n) (constImmunity n τ) (permState σ S) (σ i) =
      permState σ (dvspStep (completeGraph n) (constImmunity n τ) S i) := by
  have hbr : bestResponse (completeGraph n) (constImmunity n τ) (permState σ S) (σ i) =
      bestResponse (completeGraph n) (constImmunity n τ) S i := by
    have hmem : σ i ∈ (permState σ S).infected ↔ i ∈ S.infected := by simp
    simp only [bestResponse_def, hmem, viralExposure_permState, constImmunity_apply]
  let M := dvspMid (completeGraph n) (constImmunity n τ) S i
  have hmid : dvspMid (completeGraph n) (constImmunity n τ) (permState σ S) (σ i) =
      permState σ M := by
    refine EpidemicState.ext (by simp [M, dvspMid]) (funext fun j ↦ ?_)
    simp only [M, dvspMid_def, EpidemicState.action_updateAction, action_permState, hbr]
    by_cases hj : j = σ i
    · subst hj; simp
    · have hjs : σ.symm j ≠ i := fun h ↦ hj (by simpa using congrArg σ h)
      simp [Function.update_of_ne hj, Function.update_of_ne hjs]
  rw [dvspStep_def, dvspStep_def]; dsimp only; rw [hmid]
  refine EpidemicState.ext ?_ rfl
  ext j
  simp only [infected_permState, Finset.mem_union, Finset.mem_map, Equiv.coe_toEmbedding,
    Finset.mem_filter, Finset.mem_univ, true_and]
  simp only [constImmunity_apply, action_permState]
  refine ⟨?_, ?_⟩
  · rintro (⟨k, hk, rfl⟩ | hlt)
    · exact ⟨k, Or.inl hk, rfl⟩
    · refine ⟨σ.symm j, Or.inr ?_, σ.apply_symm_apply j⟩
      have hv := viralExposure_permState σ M (σ.symm j)
      rw [σ.apply_symm_apply] at hv; rwa [← hv]
  · rintro ⟨k, hk | hlt, rfl⟩
    · exact Or.inl ⟨k, hk, rfl⟩
    · refine Or.inr ?_; rw [σ.symm_apply_apply, viralExposure_permState]; exact hlt

/-- Permutation equivariance of homogeneous DVSP under `σ : Equiv.Perm (Fin n)` with `σ 0 = 0`. -/
theorem dvsp_perm {n : ℕ} [NeZero n] (τ : ℝ) (a : unitInterval) (σ : Equiv.Perm (Fin n))
    (hσ0 : σ 0 = 0) (v : ℕ → Fin n) (t : ℕ) :
    (dvsp (completeGraph n) (constImmunity n τ) (initialState n a) (fun s ↦ σ (v s)) t).infected =
        (dvsp (completeGraph n) (constImmunity n τ) (initialState n a) v t).infected.map
          σ.toEmbedding ∧
      ∀ i : Fin n,
        (dvsp (completeGraph n) (constImmunity n τ) (initialState n a)
          (fun s ↦ σ (v s)) t).action (σ i) =
          (dvsp (completeGraph n) (constImmunity n τ) (initialState n a) v t).action i := by
  suffices hstate :
      dvsp (completeGraph n) (constImmunity n τ) (initialState n a) (fun s ↦ σ (v s)) t =
        permState σ (dvsp (completeGraph n) (constImmunity n τ) (initialState n a) v t) by
    rw [hstate]; exact ⟨rfl, fun i ↦ by simp⟩
  induction t with
  | zero => exact EpidemicState.ext (by simp [hσ0]) (funext fun _ ↦ rfl)
  | succ t ih => simp only [dvsp_succ, ih, dvspStep_permState]

end DvspDynamics

end Papers.arxiv_2303_09771
