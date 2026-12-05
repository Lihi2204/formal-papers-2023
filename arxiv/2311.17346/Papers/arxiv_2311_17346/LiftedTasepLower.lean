module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xusheng Zhang, Werner Krauth, "Diameters of
   symmetric and lifted simple exclusion models", arXiv:2311.17346 (v1),
   https://arxiv.org/abs/2311.17346, DOI: https://doi.org/10.1007/s10955-024-03312-w. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_17346.Models

/-!
# Lifted TASEP Diameter Lower Bound, Conjecture, and Single-Particle Cycle

Formalization under standard Lean axioms of the canonical extremal configurations `A`, `B`,
and `B'`, the exact diameter conjecture for the lifted TASEP (`LiftedTasepDiameterConjecture`),
the tight directed distance theorem `dist A B = N * (L - N) + 2 * N - 3` for `2 ≤ N < L`, the
single-particle cycle diameter `diam = L - 1` for `N = 1` and `2 ≤ L`, and a concrete
verification at `N = 2, L = 3`.

## Main declarations

- `Papers.«arxiv-2311.17346».configA`, `Papers.«arxiv-2311.17346».configB`,
  `Papers.«arxiv-2311.17346».configB'`: canonical packed lifted TASEP configurations.
- `Papers.«arxiv-2311.17346».LiftedTasepDiameterConjecture`,
  `Papers.«arxiv-2311.17346».liftedTasepDiameterConjecture_def`,
  `Papers.«arxiv-2311.17346».liftedTasepDiameterConjecture_iff`,
  `Papers.«arxiv-2311.17346».diam_liftedTasep_eq_of_conjecture`: exact diameter conjecture
  predicate, unfolding API, and conditional diameter formula.
- `Papers.«arxiv-2311.17346».liftedTasep_edist_configA_configB_le`,
  `Papers.«arxiv-2311.17346».le_liftedTasep_edist_configA_configB`,
  `Papers.«arxiv-2311.17346».liftedTasep_edist_configA_configB`,
  `Papers.«arxiv-2311.17346».liftedTasep_dist_configA_configB`: matching upper and lower bounds
  establishing `dist A B = N * (L - N) + 2 * N - 3` for `2 ≤ N < L`.
- `Papers.«arxiv-2311.17346».liftedTasep_one_isStronglyConnected`,
  `Papers.«arxiv-2311.17346».liftedTasep_one_diam`: strong connectivity and exact diameter
  `L - 1` for `N = 1` and `2 ≤ L`.
- `Papers.«arxiv-2311.17346».liftedTasep_trajectory_two_three`,
  `Papers.«arxiv-2311.17346».liftedTasep_dist_configA_configB_two_three`: concrete verification
  at `N = 2, L = 3`.
- `Papers.«arxiv-2311.17346».not_liftedTasep_conjecture_at_one_three`,
  `Papers.«arxiv-2311.17346».not_liftedTasep_conjecture_at_one`: counterexample disproving the
  literal `0 < N → N < L` reading of Conjecture 1 at `N = 1, L = 3`.

## Source correspondence

- `LTASEPDiameterArxiv.tex`:
  - Section 2.2 (`\label{sec:Diameter}`), `\label{conj:TASEP}` and
    `\label{equ:LTASEPFamousFormula}` (`.tex:702-710`):
    `LiftedTasepDiameterConjecture`, `liftedTasepDiameterConjecture_def`,
    `liftedTasepDiameterConjecture_iff`, `diam_liftedTasep_eq_of_conjecture`, and
    `not_liftedTasep_conjecture_at_one`.
  - `\label{equ:ABDefinition}` (`.tex:711-720`) and `B'` definition (`.tex:813-818`):
    `configA`, `configB`, `configB'`.
  - `\label{lem:moveA2B}` (`.tex:746-808`): `liftedTasep_edist_configA_configB_le`,
    `le_liftedTasep_edist_configA_configB`, `liftedTasep_edist_configA_configB`,
    `liftedTasep_dist_configA_configB`.
-/

@[expose] public section

open Finset Function Relation
open scoped BigOperators

namespace Papers.arxiv_2311_17346

/-! ### 1. Canonical packed configurations `A`, `B`, and `B'` -/

/-- Canonical initial configuration `A` with `N` particles packed at `{0, ..., N - 1}` and the
active pointer at site `0`. -/
def configA (N L : ℕ) (hN : 0 < N) (hNL : N ≤ L) : LiftedTasepConfig N L where
  config := ssepLeftPacked N L hNL
  active := ⟨0, lt_of_lt_of_le hN hNL⟩
  active_mem := (mem_ssepLeftPacked_iff hNL ⟨0, lt_of_lt_of_le hN hNL⟩).mpr hN

/-- Underlying particle configuration of `configA`. -/
theorem configA_config (N L : ℕ) (hN : 0 < N) (hNL : N ≤ L) :
    (configA N L hN hNL).config = ssepLeftPacked N L hNL := rfl

/-- Active site of `configA`. -/
@[simp]
theorem configA_active (N L : ℕ) (hN : 0 < N) (hNL : N ≤ L) :
    (configA N L hN hNL).active = ⟨0, lt_of_lt_of_le hN hNL⟩ := rfl

/-- Occupied sites of `configA`. -/
@[simp]
theorem mem_configA_sites_iff {N L : ℕ} (hN : 0 < N) (hNL : N ≤ L) (s : Fin L) :
    s ∈ (configA N L hN hNL).config.sites ↔ s.val < N :=
  mem_ssepLeftPacked_iff hNL s

/-- Canonical target configuration `B` with `N` particles packed at `{L - N, ..., L - 1}` and
the active pointer at site `L - 2`. -/
def configB (N L : ℕ) (hN : 2 ≤ N) (hNL : N ≤ L) : LiftedTasepConfig N L where
  config := ssepRightPacked N L hNL
  active := ⟨L - 2, by omega⟩
  active_mem := (mem_ssepRightPacked_iff hNL ⟨L - 2, by omega⟩).mpr (by dsimp; omega)

/-- Underlying particle configuration of `configB`. -/
theorem configB_config (N L : ℕ) (hN : 2 ≤ N) (hNL : N ≤ L) :
    (configB N L hN hNL).config = ssepRightPacked N L hNL := rfl

/-- Active site of `configB`. -/
@[simp]
theorem configB_active (N L : ℕ) (hN : 2 ≤ N) (hNL : N ≤ L) :
    (configB N L hN hNL).active = ⟨L - 2, by omega⟩ := rfl

/-- Occupied sites of `configB`. -/
@[simp]
theorem mem_configB_sites_iff {N L : ℕ} (hN : 2 ≤ N) (hNL : N ≤ L) (s : Fin L) :
    s ∈ (configB N L hN hNL).config.sites ↔ L - N ≤ s.val :=
  mem_ssepRightPacked_iff hNL s

/-- Canonical configuration `B'` with `N` particles packed at `{L - N, ..., L - 1}` and the
active pointer at site `L - 1`. -/
def configB' (N L : ℕ) (hN : 0 < N) (hNL : N ≤ L) : LiftedTasepConfig N L where
  config := ssepRightPacked N L hNL
  active := ⟨L - 1, by omega⟩
  active_mem := (mem_ssepRightPacked_iff hNL ⟨L - 1, by omega⟩).mpr (by dsimp; omega)

/-- Underlying particle configuration of `configB'`. -/
theorem configB'_config (N L : ℕ) (hN : 0 < N) (hNL : N ≤ L) :
    (configB' N L hN hNL).config = ssepRightPacked N L hNL := rfl

/-- Active site of `configB'`. -/
@[simp]
theorem configB'_active (N L : ℕ) (hN : 0 < N) (hNL : N ≤ L) :
    (configB' N L hN hNL).active = ⟨L - 1, by omega⟩ := rfl

/-- Occupied sites of `configB'`. -/
@[simp]
theorem mem_configB'_sites_iff {N L : ℕ} (hN : 0 < N) (hNL : N ≤ L) (s : Fin L) :
    s ∈ (configB' N L hN hNL).config.sites ↔ L - N ≤ s.val :=
  mem_ssepRightPacked_iff hNL s

private lemma ssepLeftPacked_sites_ne_ssepRightPacked_sites {N L : ℕ}
    (hN : 0 < N) (hNL : N < L) :
    (ssepLeftPacked N L hNL.le).sites ≠ (ssepRightPacked N L hNL.le).sites := by
  intro heq
  have h0L : (⟨0, by omega⟩ : Fin L) ∈ (ssepLeftPacked N L hNL.le).sites :=
    (mem_ssepLeftPacked_iff hNL.le ⟨0, by omega⟩).mpr hN
  rw [heq, mem_ssepRightPacked_iff] at h0L
  dsimp at h0L
  omega

/-! ### 2. Exact diameter conjecture for lifted TASEP -/

/-- Exact diameter conjecture for the lifted TASEP transition digraph for `2 ≤ N < L`: the
digraph is strongly connected, its diameter equals `N * (L - N) + 2 * N - 3`, and the pairs
realizing the diameter are precisely the spatial shifts of `(configA, configB)`. -/
def LiftedTasepDiameterConjecture : Prop :=
  ∀ {N L : ℕ}, (hN : 2 ≤ N) → (hNL : N < L) →
    (liftedTasepDigraph N L).IsStronglyConnected ∧
      (liftedTasepDigraph N L).diam = N * (L - N) + 2 * N - 3 ∧
      ∀ c₁ c₂ : LiftedTasepConfig N L,
        (liftedTasepDigraph N L).dist c₁ c₂ = (liftedTasepDigraph N L).diam ↔
          ∃ s : Fin L,
            c₁ = shiftLiftedTasep s (configA N L (by omega) hNL.le) ∧
            c₂ = shiftLiftedTasep s (configB N L hN hNL.le)

/-- Definitional unfolding of `LiftedTasepDiameterConjecture`. -/
lemma liftedTasepDiameterConjecture_def :
    LiftedTasepDiameterConjecture ↔
      ∀ {N L : ℕ}, (hN : 2 ≤ N) → (hNL : N < L) →
        (liftedTasepDigraph N L).IsStronglyConnected ∧
          (liftedTasepDigraph N L).diam = N * (L - N) + 2 * N - 3 ∧
          ∀ c₁ c₂ : LiftedTasepConfig N L,
            (liftedTasepDigraph N L).dist c₁ c₂ = (liftedTasepDigraph N L).diam ↔
              ∃ s : Fin L,
                c₁ = shiftLiftedTasep s (configA N L (by omega) hNL.le) ∧
                c₂ = shiftLiftedTasep s (configB N L hN hNL.le) :=
  Iff.rfl

/-- Characterization of `LiftedTasepDiameterConjecture`. -/
@[simp, grind =]
theorem liftedTasepDiameterConjecture_iff :
    LiftedTasepDiameterConjecture ↔
      ∀ {N L : ℕ}, (hN : 2 ≤ N) → (hNL : N < L) →
        (liftedTasepDigraph N L).IsStronglyConnected ∧
          (liftedTasepDigraph N L).diam = N * (L - N) + 2 * N - 3 ∧
          ∀ c₁ c₂ : LiftedTasepConfig N L,
            (liftedTasepDigraph N L).dist c₁ c₂ = (liftedTasepDigraph N L).diam ↔
              ∃ s : Fin L,
                c₁ = shiftLiftedTasep s (configA N L (by omega) hNL.le) ∧
                c₂ = shiftLiftedTasep s (configB N L hN hNL.le) :=
  Iff.rfl

/-- Conditional diameter formula for the lifted TASEP assuming `LiftedTasepDiameterConjecture`. -/
theorem diam_liftedTasep_eq_of_conjecture (hconj : LiftedTasepDiameterConjecture)
    {N L : ℕ} (hN : 2 ≤ N) (hNL : N < L) :
    (liftedTasepDigraph N L).diam = N * (L - N) + 2 * N - 3 :=
  (hconj hN hNL).2.1

/-! ### 3. Explicit trajectory upper bound from `A` to `B` -/

private lemma forwardStep_apply {N L : ℕ} (c : LiftedTasepConfig N L) :
    forwardStep c = forwardStepFun c := rfl

private lemma pullbackStep_apply {N L : ℕ} (c : LiftedTasepConfig N L) :
    pullbackStep c = pullbackStepFun c := rfl

private lemma edist_forwardStep_le {N L : ℕ} (c : LiftedTasepConfig N L) :
    (liftedTasepDigraph N L).edist c (forwardStep c) ≤ 1 :=
  Digraph.edist_le_of_adj (Or.inl rfl)

private lemma edist_pullbackStep_le {N L : ℕ} (c : LiftedTasepConfig N L) :
    (liftedTasepDigraph N L).edist c (pullbackStep c) ≤ 1 :=
  Digraph.edist_le_of_adj (Or.inr rfl)

private lemma edist_forwardStep_iterate_le {N L : ℕ} (c : LiftedTasepConfig N L) (k : ℕ) :
    (liftedTasepDigraph N L).edist c (forwardStep^[k] c) ≤ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    calc
      (liftedTasepDigraph N L).edist c (forwardStep (forwardStep^[k] c))
        ≤ (liftedTasepDigraph N L).edist c (forwardStep^[k] c) +
            (liftedTasepDigraph N L).edist (forwardStep^[k] c) (forwardStep (forwardStep^[k] c)) :=
          (liftedTasepDigraph N L).edist_triangle _ _ _
      _ ≤ (k : ℕ∞) + 1 := add_le_add ih (edist_forwardStep_le _)
      _ = ((k + 1 : ℕ) : ℕ∞) := by simp

private lemma nextSite_eq_add_one {L : ℕ} (s : Fin L) (hs : s.val + 1 < L) :
    nextSite s = ⟨s.val + 1, hs⟩ := by
  ext
  exact Nat.mod_eq_of_lt hs

private lemma forwardStep_iterate_of_blocked {N L : ℕ} (c : LiftedTasepConfig N L) (k : ℕ)
    (hk : c.active.val + k < L)
    (hmem : ∀ (j : ℕ) (hj : j < k),
      (⟨c.active.val + j + 1, by omega⟩ : Fin L) ∈ c.config.sites) :
    (forwardStep^[k] c).config = c.config ∧
      (forwardStep^[k] c).active = ⟨c.active.val + k, hk⟩ := by
  induction k with
  | zero =>
    refine ⟨rfl, Fin.ext rfl⟩
  | succ k ih =>
    obtain ⟨hc, ha⟩ := ih (by omega) (fun j hj ↦ hmem j (by omega))
    have hstep : forwardStep^[k + 1] c = forwardStep (forwardStep^[k] c) :=
      Function.iterate_succ_apply' forwardStep k c
    have hnext : nextSite (forwardStep^[k] c).active = ⟨c.active.val + k + 1, hk⟩ := by
      rw [ha]
      exact nextSite_eq_add_one ⟨c.active.val + k, by omega⟩ hk
    have hnextMem : nextSite (forwardStep^[k] c).active ∈ (forwardStep^[k] c).config.sites := by
      rw [hnext, hc]
      exact hmem k (Nat.lt_succ_self k)
    have hfun : forwardStep (forwardStep^[k] c) =
        ⟨(forwardStep^[k] c).config, nextSite (forwardStep^[k] c).active, hnextMem⟩ :=
      forwardStepFun_of_mem hnextMem
    rw [hstep, hfun]
    exact ⟨hc, hnext⟩

private lemma forwardStep_iterate_of_unblocked {N L : ℕ} (c : LiftedTasepConfig N L) (k : ℕ)
    (hk : c.active.val + k < L)
    (hnot : ∀ (j : ℕ) (_hj1 : 1 ≤ j) (hjk : j ≤ k),
      (⟨c.active.val + j, by omega⟩ : Fin L) ∉ c.config.sites) :
    (forwardStep^[k] c).config.sites =
        insert ⟨c.active.val + k, hk⟩ (c.config.sites.erase c.active) ∧
      (forwardStep^[k] c).active = ⟨c.active.val + k, hk⟩ := by
  induction k with
  | zero =>
    have ha : (⟨c.active.val + 0, hk⟩ : Fin L) = c.active := Fin.ext rfl
    rw [ha, Finset.insert_erase c.active_mem]
    exact ⟨rfl, rfl⟩
  | succ k ih =>
    obtain ⟨hsites, ha⟩ := ih (by omega) (fun j hj1 hjk ↦ hnot j hj1 (by omega))
    have hstep : forwardStep^[k + 1] c = forwardStep (forwardStep^[k] c) :=
      Function.iterate_succ_apply' forwardStep k c
    have hnext : nextSite (forwardStep^[k] c).active = ⟨c.active.val + k + 1, hk⟩ := by
      rw [ha]
      exact nextSite_eq_add_one ⟨c.active.val + k, by omega⟩ hk
    have hnextNot :
        nextSite (forwardStep^[k] c).active ∉ (forwardStep^[k] c).config.sites := by
      rw [hnext, hsites, Finset.mem_insert]
      push Not
      refine ⟨?_, ?_⟩
      · intro heq
        have hval := Fin.ext_iff.mp heq
        dsimp at hval
        omega
      · intro hmem
        exact hnot (k + 1) (by omega) le_rfl (Finset.erase_subset _ _ hmem)
    have hfb := forwardStepFun_of_notMem hnextNot
    rw [hstep, forwardStep_apply]
    refine ⟨?_, ?_⟩
    · rw [hfb.1, hnext, ha, hsites]
      have hnotMem :
          (⟨c.active.val + k, by omega⟩ : Fin L) ∉ c.config.sites.erase c.active := by
        rcases eq_or_ne k 0 with rfl | hk0
        · exact Finset.notMem_erase _ _
        · exact fun h ↦ hnot k (by omega) (by omega) (Finset.erase_subset _ _ h)
      rw [Finset.erase_insert hnotMem]
      congr 2
    · rw [hfb.2, hnext]
      ext
      dsimp
      omega

private def midSites (N L m : ℕ) : Finset (Fin L) :=
  Finset.univ.filter fun s : Fin L ↦ s.val < m ∨ L - N + m ≤ s.val

private lemma mem_midSites_iff {N L m : ℕ} (s : Fin L) :
    s ∈ midSites N L m ↔ s.val < m ∨ L - N + m ≤ s.val := by
  simp [midSites]

private lemma card_midSites {N L m : ℕ} (hm : m ≤ N) (hNL : N ≤ L) :
    (midSites N L m).card = N := by
  have hdisj : Disjoint
      (Finset.univ.filter fun s : Fin L ↦ s.val < m)
      (Finset.univ.filter fun s : Fin L ↦ L - N + m ≤ s.val) := by
    rw [Finset.disjoint_left]
    intro s hs1 hs2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs1 hs2
    omega
  have hunion : midSites N L m =
      (Finset.univ.filter fun s : Fin L ↦ s.val < m) ∪
        (Finset.univ.filter fun s : Fin L ↦ L - N + m ≤ s.val) := by
    ext s
    simp [midSites]
  have hc1 : (Finset.univ.filter fun s : Fin L ↦ s.val < m).card = m := by
    trans (Finset.univ : Finset (Fin m)).card
    · refine Finset.card_bij (fun s hs ↦ ⟨s.val, (Finset.mem_filter.mp hs).2⟩) ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro _ _ _ _ h; exact Fin.ext (Fin.mk.inj h)
      · intro i _
        exact ⟨⟨i.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩, rfl⟩
    · simp
  have hc2 : (Finset.univ.filter fun s : Fin L ↦ L - N + m ≤ s.val).card = N - m := by
    trans (Finset.univ : Finset (Fin (N - m))).card
    · refine Finset.card_bij (fun s hs ↦ ⟨s.val - (L - N + m), by
        have := (Finset.mem_filter.mp hs).2; have := s.isLt; omega⟩) ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro s₁ hs₁ s₂ hs₂ h
        have h1 := (Finset.mem_filter.mp hs₁).2
        have h2 := (Finset.mem_filter.mp hs₂).2
        exact Fin.ext (by have := Fin.mk.inj h; omega)
      · intro i _
        exact ⟨⟨L - N + m + i.val, by omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩,
          Fin.ext (by dsimp; omega)⟩
    · simp
  rw [hunion, Finset.card_union_of_disjoint hdisj, hc1, hc2]
  omega

private def midConfig (N L m : ℕ) (hm1 : 1 ≤ m) (hmN : m ≤ N) (hNL : N ≤ L) :
    LiftedTasepConfig N L where
  config := ⟨midSites N L m, card_midSites hmN hNL⟩
  active := ⟨m - 1, by omega⟩
  active_mem := (mem_midSites_iff _).mpr (Or.inl (by dsimp; omega))

private lemma prevIn_midSites {N L m : ℕ} (hm1 : 1 ≤ m) (hmN : m < N) (hNL : N < L) :
    prevIn (midSites N L m) ⟨L - N + m, by omega⟩ = ⟨m - 1, by omega⟩ := by
  let b : Fin L := ⟨L - N + m, by omega⟩
  let m0 : Fin L := ⟨m - 1, by omega⟩
  have hm0_lt : m0 < b := Fin.mk_lt_mk.mpr (by omega)
  have hm0_mem : m0 ∈ ((midSites N L m).erase b).filter (· < b) := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hm0_lt.ne, ?_⟩, hm0_lt⟩
    exact (mem_midSites_iff m0).mpr (Or.inl (by dsimp [m0]; omega))
  have hb_ne : (((midSites N L m).erase b).filter (· < b)).Nonempty := ⟨m0, hm0_mem⟩
  change (if hb : (((midSites N L m).erase b).filter (· < b)).Nonempty then
      (((midSites N L m).erase b).filter (· < b)).max' hb
    else if hr : ((midSites N L m).erase b).Nonempty then
      ((midSites N L m).erase b).max' hr
    else b) = m0
  rw [dite_eq_left hb_ne]
  apply le_antisymm
  · apply Finset.max'_le
    intro s hs
    rw [Finset.mem_filter, Finset.mem_erase] at hs
    have hs_sites := (mem_midSites_iff s).mp hs.1.2
    have hs_lt : s.val < L - N + m := hs.2
    refine Fin.mk_le_mk.mpr ?_
    omega
  · exact Finset.le_max' _ m0 hm0_mem

private lemma edist_configA_midConfig_top {N L : ℕ} (hN : 2 ≤ N) (hNL : N < L) :
    (liftedTasepDigraph N L).edist (configA N L (by omega) hNL.le)
      (midConfig N L N (by omega) le_rfl hNL.le) ≤ ((N - 1 : ℕ) : ℕ∞) := by
  let c₀ := configA N L (by omega) hNL.le
  have hit := forwardStep_iterate_of_blocked c₀ (N - 1) (by dsimp [c₀]; omega) (by
    intro j hj
    rw [mem_configA_sites_iff]
    dsimp [c₀]
    omega)
  have heq : forwardStep^[N - 1] c₀ = midConfig N L N (by omega) le_rfl hNL.le := by
    apply LiftedTasepConfig.ext
    · apply SsepConfig.ext
      ext s
      have h1 : s ∈ (forwardStep^[N - 1] c₀).config.sites ↔ s.val < N := by
        rw [hit.1, mem_configA_sites_iff]
      have h2 : s ∈ midSites N L N ↔ s.val < N := by
        rw [mem_midSites_iff]
        have hsLt : s.val < L := s.isLt
        omega
      exact h1.trans h2.symm
    · rw [hit.2]
      ext
      simp [c₀, midConfig]
  rw [← heq]
  exact edist_forwardStep_iterate_le c₀ (N - 1)

private lemma edist_midConfig_step {N L m : ℕ} (hm1 : 1 ≤ m) (hmN : m + 1 ≤ N) (hNL : N < L) :
    (liftedTasepDigraph N L).edist
      (midConfig N L (m + 1) (by omega) hmN hNL.le)
      (midConfig N L m hm1 (by omega) hNL.le) ≤ ((L - N : ℕ) : ℕ∞) := by
  let c := midConfig N L (m + 1) (by omega) hmN hNL.le
  let k := L - N - 1
  have hk_lt : c.active.val + k < L := by dsimp [c, midConfig, k]; omega
  have hit := forwardStep_iterate_of_unblocked c k hk_lt (by
    intro j hj1 hjk
    change (⟨c.active.val + j, _⟩ : Fin L) ∉ midSites N L (m + 1)
    rw [mem_midSites_iff]
    dsimp [c, midConfig, k] at *
    omega)
  let c₁ := forwardStep^[k] c
  have hnext : nextSite c₁.active = ⟨L - N + m, by omega⟩ := by
    rw [hit.2, nextSite_eq_add_one _ (by dsimp [c, midConfig, k]; omega)]
    ext
    dsimp [c, midConfig, k]
    omega
  have hnotMem : nextSite c₁.active ∉ c₁.config.sites := by
    rw [hnext, hit.1, Finset.mem_insert]
    push Not
    refine ⟨?_, ?_⟩
    · intro heq
      have hval := Fin.ext_iff.mp heq
      dsimp [c, midConfig, k] at hval
      omega
    · intro hmem
      have hsub : (⟨L - N + m, by omega⟩ : Fin L) ∈ midSites N L (m + 1) :=
        Finset.erase_subset _ _ hmem
      rw [mem_midSites_iff] at hsub
      dsimp at hsub
      omega
  have hpb := pullbackStepFun_of_notMem hnotMem
  have hsites_eq : (pullbackStep c₁).config.sites = midSites N L m := by
    rw [pullbackStep_apply, hpb.1, hnext, hit.1]
    have herase :
        (insert (⟨c.active.val + k, hk_lt⟩ : Fin L) (c.config.sites.erase c.active)).erase
          c₁.active = c.config.sites.erase c.active := by
      rw [hit.2]
      rcases eq_or_ne k 0 with hk0 | hk0
      · have hact : (⟨c.active.val + k, hk_lt⟩ : Fin L) = c.active := by
          ext
          dsimp [c, midConfig, k]
          omega
        rw [hact, Finset.insert_erase c.active_mem]
      · refine Finset.erase_insert fun hmem ↦ ?_
        have hsub : (⟨c.active.val + k, hk_lt⟩ : Fin L) ∈ midSites N L (m + 1) :=
          Finset.erase_subset _ _ hmem
        rw [mem_midSites_iff] at hsub
        have hsub' : c.active.val + k < m + 1 ∨ L - N + (m + 1) ≤ c.active.val + k := hsub
        dsimp [c, midConfig, k] at hsub'
        omega
    rw [herase]
    ext s
    have hcs : s ∈ c.config.sites ↔ s ∈ midSites N L (m + 1) := Iff.rfl
    have hc_act : c.active = ⟨m, by omega⟩ := rfl
    have hs1 : (s = ⟨L - N + m, by omega⟩) ↔ s.val = L - N + m := Fin.ext_iff
    have hs2 : (s = ⟨m, by omega⟩) ↔ s.val = m := Fin.ext_iff
    rw [Finset.mem_insert, Finset.mem_erase, ne_eq, hc_act, hcs, mem_midSites_iff,
      mem_midSites_iff, hs1, hs2]
    omega
  have hpb_eq : pullbackStep c₁ = midConfig N L m hm1 (by omega) hNL.le := by
    apply LiftedTasepConfig.ext
    · exact SsepConfig.ext hsites_eq
    · rw [pullbackStep_apply]
      change (pullbackStepFun c₁).active = ⟨m - 1, _⟩
      rw [hpb.2]
      have heq1 :
          prevIn (insert (nextSite c₁.active) (c₁.config.sites.erase c₁.active))
            (nextSite c₁.active) = prevIn (midSites N L m) ⟨L - N + m, by omega⟩ := by
        have h1 : insert (nextSite c₁.active) (c₁.config.sites.erase c₁.active) =
            midSites N L m := by
          rw [← hpb.1, ← pullbackStep_apply]
          exact hsites_eq
        rw [h1, hnext]
      rw [heq1]
      exact prevIn_midSites hm1 (by omega) hNL
  calc
    (liftedTasepDigraph N L).edist c (midConfig N L m hm1 (by omega) hNL.le)
      = (liftedTasepDigraph N L).edist c (pullbackStep c₁) := by rw [hpb_eq]
    _ ≤ (liftedTasepDigraph N L).edist c c₁ +
          (liftedTasepDigraph N L).edist c₁ (pullbackStep c₁) :=
        (liftedTasepDigraph N L).edist_triangle _ _ _
    _ ≤ ((k : ℕ) : ℕ∞) + ((1 : ℕ) : ℕ∞) :=
        add_le_add (edist_forwardStep_iterate_le c k) (edist_pullbackStep_le c₁)
    _ = ((L - N : ℕ) : ℕ∞) := by
        norm_cast
        dsimp [k]
        omega

private lemma edist_midConfig_chain {N L : ℕ} (hN : 2 ≤ N) (hNL : N < L) (r : ℕ)
    (hr : r ≤ N - 1) :
    (liftedTasepDigraph N L).edist
      (midConfig N L N (by omega) le_rfl hNL.le)
      (midConfig N L (N - r) (by omega) (by omega) hNL.le) ≤ ((r * (L - N) : ℕ) : ℕ∞) := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hstep := edist_midConfig_step (N := N) (L := L) (m := N - (r + 1))
      (by omega) (by omega) hNL
    have hrew : N - (r + 1) + 1 = N - r := by omega
    have hmid_eq :
        midConfig N L (N - (r + 1) + 1) (by omega) (by omega) hNL.le =
          midConfig N L (N - r) (by omega) (by omega) hNL.le := by
      apply LiftedTasepConfig.ext
      · apply SsepConfig.ext
        simp [hrew]
      · ext
        simp [hrew]
    rw [hmid_eq] at hstep
    calc
      (liftedTasepDigraph N L).edist
          (midConfig N L N (by omega) le_rfl hNL.le)
          (midConfig N L (N - (r + 1)) (by omega) (by omega) hNL.le)
        ≤ (liftedTasepDigraph N L).edist
            (midConfig N L N (by omega) le_rfl hNL.le)
            (midConfig N L (N - r) (by omega) (by omega) hNL.le) +
          (liftedTasepDigraph N L).edist
            (midConfig N L (N - r) (by omega) (by omega) hNL.le)
            (midConfig N L (N - (r + 1)) (by omega) (by omega) hNL.le) :=
          (liftedTasepDigraph N L).edist_triangle _ _ _
      _ ≤ ((r * (L - N) : ℕ) : ℕ∞) + ((L - N : ℕ) : ℕ∞) := add_le_add (ih (by omega)) hstep
      _ = (((r + 1) * (L - N) : ℕ) : ℕ∞) := by
          norm_cast
          rw [Nat.add_mul, Nat.one_mul]

private lemma edist_midConfig_one_to_configB {N L : ℕ} (hN : 2 ≤ N) (hNL : N < L) :
    (liftedTasepDigraph N L).edist
      (midConfig N L 1 le_rfl (by omega) hNL.le)
      (configB N L hN hNL.le) ≤ (((L - N) + (N - 2) : ℕ) : ℕ∞) := by
  let c₁ := midConfig N L 1 le_rfl (by omega) hNL.le
  have hk₁ : c₁.active.val + (L - N) < L := by dsimp [c₁, midConfig]; omega
  have hit₁ := forwardStep_iterate_of_unblocked c₁ (L - N) hk₁ (by
    intro j hj1 hjk
    change (⟨c₁.active.val + j, _⟩ : Fin L) ∉ midSites N L 1
    rw [mem_midSites_iff]
    dsimp [c₁, midConfig] at *
    omega)
  let c₂ := forwardStep^[L - N] c₁
  have hc₂_sites : c₂.config.sites = (ssepRightPacked N L hNL.le).sites := by
    rw [hit₁.1]
    ext s
    have hc₁s : s ∈ c₁.config.sites ↔ s ∈ midSites N L 1 := Iff.rfl
    have hs1 : (s = ⟨c₁.active.val + (L - N), hk₁⟩) ↔ s.val = 0 + (L - N) := Fin.ext_iff
    have hs2 : (s = c₁.active) ↔ s.val = 0 := Fin.ext_iff
    rw [Finset.mem_insert, Finset.mem_erase, ne_eq, mem_ssepRightPacked_iff, hc₁s,
      mem_midSites_iff, hs1, hs2]
    omega
  have hk₂ : c₂.active.val + (N - 2) < L := by rw [hit₁.2]; dsimp [c₁, midConfig]; omega
  have hit₂ := forwardStep_iterate_of_blocked c₂ (N - 2) hk₂ (by
    intro j hj
    rw [hc₂_sites, mem_ssepRightPacked_iff]
    change L - N ≤ c₂.active.val + j + 1
    rw [hit₁.2]
    dsimp [c₁, midConfig]
    omega)
  have hc₃_eq : forwardStep^[N - 2] c₂ = configB N L hN hNL.le := by
    apply LiftedTasepConfig.ext
    · apply SsepConfig.ext
      rw [hit₂.1, hc₂_sites]
      rfl
    · ext
      rw [hit₂.2]
      dsimp
      rw [hit₁.2]
      dsimp [c₁, midConfig]
      omega
  calc
    (liftedTasepDigraph N L).edist c₁ (configB N L hN hNL.le)
      = (liftedTasepDigraph N L).edist c₁ (forwardStep^[N - 2] c₂) := by rw [hc₃_eq]
    _ ≤ (liftedTasepDigraph N L).edist c₁ c₂ +
          (liftedTasepDigraph N L).edist c₂ (forwardStep^[N - 2] c₂) :=
        (liftedTasepDigraph N L).edist_triangle _ _ _
    _ ≤ ((L - N : ℕ) : ℕ∞) + ((N - 2 : ℕ) : ℕ∞) :=
        add_le_add (edist_forwardStep_iterate_le c₁ (L - N))
          (edist_forwardStep_iterate_le c₂ (N - 2))
    _ = (((L - N) + (N - 2) : ℕ) : ℕ∞) := by norm_cast

private lemma natCast_enat_formula (N L : ℕ) :
    ((N * (L - N) + 2 * N - 3 : ℕ) : ℕ∞) = N * (L - N) + 2 * N - 3 := by
  rw [ENat.natCast_sub, ENat.natCast_add, ENat.natCast_mul, ENat.natCast_mul, ENat.natCast_sub]
  rfl

/-- Upper bound on the directed distance from `configA` to `configB` in `liftedTasepDigraph N L`
for `2 ≤ N < L`. -/
theorem liftedTasep_edist_configA_configB_le {N L : ℕ} (hN : 2 ≤ N) (hNL : N < L) :
    (liftedTasepDigraph N L).edist (configA N L (by omega) hNL.le)
      (configB N L hN hNL.le) ≤ N * (L - N) + 2 * N - 3 := by
  let cA := configA N L (by omega) hNL.le
  let cTop := midConfig N L N (by omega) le_rfl hNL.le
  let cOne := midConfig N L 1 le_rfl (by omega) hNL.le
  let cB := configB N L hN hNL.le
  have h1 := edist_configA_midConfig_top hN hNL
  have h2 := edist_midConfig_chain hN hNL (N - 1) le_rfl
  have hrew : N - (N - 1) = 1 := by omega
  have hcOne_eq : midConfig N L (N - (N - 1)) (by omega) (by omega) hNL.le = cOne := by
    apply LiftedTasepConfig.ext
    · apply SsepConfig.ext
      simp [cOne, hrew]
    · ext
      simp [cOne, hrew]
  rw [hcOne_eq] at h2
  have h3 := edist_midConfig_one_to_configB hN hNL
  have harith : (N - 1) + (N - 1) * (L - N) + ((L - N) + (N - 2)) = N * (L - N) + 2 * N - 3 := by
    have hmul : (N - 1) * (L - N) + (L - N) = N * (L - N) := by
      calc
        (N - 1) * (L - N) + (L - N)
          = (N - 1) * (L - N) + 1 * (L - N) := by rw [Nat.one_mul]
        _ = (N - 1 + 1) * (L - N) := (Nat.add_mul (N - 1) 1 (L - N)).symm
        _ = N * (L - N) := by rw [Nat.sub_add_cancel (by omega)]
    omega
  rw [← natCast_enat_formula N L]
  calc
    (liftedTasepDigraph N L).edist cA cB
      ≤ (liftedTasepDigraph N L).edist cA cTop +
          (liftedTasepDigraph N L).edist cTop cB :=
        (liftedTasepDigraph N L).edist_triangle _ _ _
    _ ≤ (liftedTasepDigraph N L).edist cA cTop +
          ((liftedTasepDigraph N L).edist cTop cOne +
            (liftedTasepDigraph N L).edist cOne cB) :=
        add_le_add_right ((liftedTasepDigraph N L).edist_triangle _ _ _) _
    _ ≤ ((N - 1 : ℕ) : ℕ∞) +
          (((N - 1) * (L - N) : ℕ) : ℕ∞) +
          (((L - N) + (N - 2) : ℕ) : ℕ∞) := by
        rw [← add_assoc]
        exact add_le_add (add_le_add h1 h2) h3
    _ = ((N * (L - N) + 2 * N - 3 : ℕ) : ℕ∞) := by
        norm_cast

/-! ### 4. Lifted-position and predecessor lower bound from `A` to `B` -/

private def siteOfNat {L : ℕ} (hL : 0 < L) (n : ℕ) : Fin L :=
  ⟨n % L, Nat.mod_lt n hL⟩

private lemma nextSite_val_eq {L : ℕ} (s : Fin L) :
    (nextSite s).val = (s.val + 1) % L := rfl

private lemma siteOfNat_succ {L : ℕ} (hL : 0 < L) (n : ℕ) :
    siteOfNat hL (n + 1) = nextSite (siteOfNat hL n) := by
  ext
  rw [nextSite_val_eq]
  simp [siteOfNat, Nat.add_mod]

private lemma siteOfNat_add_self {L : ℕ} (hL : 0 < L) (n : ℕ) :
    siteOfNat hL (n + L) = siteOfNat hL n := by
  ext
  simp [siteOfNat]

private lemma siteOfNat_inj_of_span {N L : ℕ} (hL : 0 < L) {z : Fin N → ℕ}
    (hz : StrictMono z) (hspan : ∀ i j : Fin N, z j < z i + L) :
    Function.Injective (fun i ↦ siteOfNat hL (z i)) := by
  intro i j hij
  have hmod : z i % L = z j % L := Fin.ext_iff.mp hij
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · have hzij : z i < z j := hz hlt
    have hspan_ij : z j < z i + L := hspan i j
    have hdiv_i := Nat.div_add_mod (z i) L
    have hdiv_j := Nat.div_add_mod (z j) L
    rcases lt_or_ge (z i / L) (z j / L) with hdiv | hdiv
    · have h1 : L * (z i / L + 1) ≤ L * (z j / L) := Nat.mul_le_mul_left L hdiv
      rw [Nat.mul_add, Nat.mul_one] at h1
      omega
    · have h1 : L * (z j / L) ≤ L * (z i / L) := Nat.mul_le_mul_left L hdiv
      omega
  · rfl
  · have hzji : z j < z i := hz hgt
    have hspan_ji : z i < z j + L := hspan j i
    have hdiv_i := Nat.div_add_mod (z i) L
    have hdiv_j := Nat.div_add_mod (z j) L
    rcases lt_or_ge (z j / L) (z i / L) with hdiv | hdiv
    · have h1 : L * (z j / L + 1) ≤ L * (z i / L) := Nat.mul_le_mul_left L hdiv
      rw [Nat.mul_add, Nat.mul_one] at h1
      omega
    · have h1 : L * (z i / L) ≤ L * (z j / L) := Nat.mul_le_mul_left L hdiv
      omega

private def LiftedPosInv {N L : ℕ} (hL : 0 < L) (c : LiftedTasepConfig N L)
    (z : Fin N → ℕ) : Prop :=
  StrictMono z ∧
    (∀ i j : Fin N, z j < z i + L) ∧
    Finset.univ.image (fun i : Fin N ↦ siteOfNat hL (z i)) = c.config.sites

private lemma liftedPosInv_configA {N L : ℕ} (hN : 0 < N) (hNL : N < L) :
    LiftedPosInv (by omega : 0 < L) (configA N L hN hNL.le) (fun i : Fin N ↦ i.val) := by
  refine ⟨fun _ _ h ↦ h, fun i j ↦ ?_, ?_⟩
  · have hi := i.isLt
    have hj := j.isLt
    dsimp
    omega
  · ext s
    rw [Finset.mem_image, mem_configA_sites_iff]
    constructor
    · rintro ⟨i, _, rfl⟩
      simp [siteOfNat, Nat.mod_eq_of_lt (lt_trans i.isLt hNL)]
    · intro hs
      refine ⟨⟨s.val, hs⟩, Finset.mem_univ _, ?_⟩
      ext
      simp [siteOfNat, Nat.mod_eq_of_lt s.isLt]

private lemma liftedPosInv_step {N L : ℕ} (hN : 2 ≤ N) (hNL : N < L)
    {x y : LiftedTasepConfig N L} (hadj : (liftedTasepDigraph N L).Adj x y)
    {z : Fin N → ℕ} (hz : LiftedPosInv (by omega : 0 < L) x z) :
    ∃ z' : Fin N → ℕ,
      LiftedPosInv (by omega : 0 < L) y z' ∧
      ∑ i : Fin N, z' i ≤ (∑ i : Fin N, z i) + 1 ∧
      (y.config.sites = x.config.sites → ∑ i : Fin N, z' i = ∑ i : Fin N, z i) := by
  have hL : 0 < L := by omega
  rcases hz with ⟨hmono, hspan, hsites⟩
  by_cases hb : nextSite x.active ∈ x.config.sites
  · have hy_config : y.config = x.config := by
      rcases hadj with rfl | rfl
      · rw [forwardStep_apply]
        have hf := forwardStepFun_of_mem hb
        rw [hf]
      · rw [pullbackStep_apply]
        have hp := pullbackStepFun_of_mem hb
        rw [hp]
    refine ⟨z, ⟨hmono, hspan, ?_⟩, Nat.le_succ _, fun _ ↦ rfl⟩
    rw [hy_config, hsites]
  · have hy_sites :
        y.config.sites = insert (nextSite x.active) (x.config.sites.erase x.active) := by
      rcases hadj with rfl | rfl
      · rw [forwardStep_apply]
        exact (forwardStepFun_of_notMem hb).1
      · rw [pullbackStep_apply]
        exact (pullbackStepFun_of_notMem hb).1
    have hact_mem : x.active ∈ Finset.univ.image (fun i : Fin N ↦ siteOfNat hL (z i)) := by
      rw [hsites]
      exact x.active_mem
    obtain ⟨i₀, _, hi₀⟩ := Finset.mem_image.mp hact_mem
    let z' : Fin N → ℕ := fun i ↦ if i = i₀ then z i + 1 else z i
    have hmono' : StrictMono z' := by
      intro j k hjk
      by_cases hj : j = i₀
      · subst hj
        have hk : k ≠ j := hjk.ne'
        have hlt : z j < z k := hmono hjk
        have hne : z j + 1 ≠ z k := by
          intro heq
          have hmem : nextSite x.active ∈ x.config.sites := by
            rw [← hsites, Finset.mem_image]
            refine ⟨k, Finset.mem_univ k, ?_⟩
            rw [← heq, siteOfNat_succ, hi₀]
          exact hb hmem
        dsimp [z']
        rw [ite_eq_left rfl, ite_eq_right hk]
        omega
      · dsimp [z']
        rw [ite_eq_right hj]
        have hjk' : z j < z k := hmono hjk
        by_cases hk : k = i₀
        · rw [ite_eq_left hk]
          omega
        · rw [ite_eq_right hk]
          exact hjk'
    have hspan' : ∀ j k : Fin N, z' k < z' j + L := by
      intro j k
      by_cases hk : k = i₀
      · subst hk
        by_cases hj : j = k
        · subst hj
          dsimp [z']
          rw [ite_eq_left rfl]
          omega
        · dsimp [z']
          rw [ite_eq_left rfl, ite_eq_right hj]
          rcases lt_or_gt_of_ne hj with hjk | hkj
          · have h1 := hmono hjk
            have h2 := hspan j k
            have hne : z k + 1 ≠ z j + L := by
              intro heq
              have hmem : nextSite x.active ∈ x.config.sites := by
                rw [← hsites, Finset.mem_image]
                refine ⟨j, Finset.mem_univ j, ?_⟩
                rw [← siteOfNat_add_self hL (z j), ← heq, siteOfNat_succ, hi₀]
              exact hb hmem
            omega
          · have h1 := hmono hkj
            omega
      · dsimp [z']
        rw [ite_eq_right hk]
        have h2 := hspan j k
        by_cases hj : j = i₀
        · rw [ite_eq_left hj]
          omega
        · rw [ite_eq_right hj]
          exact h2
    have hsites' : Finset.univ.image (fun i : Fin N ↦ siteOfNat hL (z' i)) = y.config.sites := by
      have hinj := siteOfNat_inj_of_span hL hmono hspan
      rw [hy_sites]
      ext s
      rw [Finset.mem_image, Finset.mem_insert, Finset.mem_erase, ← hsites, Finset.mem_image]
      constructor
      · rintro ⟨i, _, rfl⟩
        by_cases hi : i = i₀
        · subst hi
          left
          dsimp [z']
          rw [ite_eq_left rfl, siteOfNat_succ, hi₀]
        · right
          dsimp [z']
          rw [ite_eq_right hi]
          exact ⟨fun heq ↦ hi (hinj (heq.trans hi₀.symm)), ⟨i, Finset.mem_univ i, rfl⟩⟩
      · rintro (rfl | ⟨hne, ⟨i, _, rfl⟩⟩)
        · refine ⟨i₀, Finset.mem_univ i₀, ?_⟩
          dsimp [z']
          rw [ite_eq_left rfl, siteOfNat_succ, hi₀]
        · have hi : i ≠ i₀ := fun heq ↦ hne (heq ▸ hi₀)
          refine ⟨i, Finset.mem_univ i, ?_⟩
          dsimp [z']
          rw [ite_eq_right hi]
    have hsum : ∑ i : Fin N, z' i = (∑ i : Fin N, z i) + 1 := by
      rw [← Finset.add_sum_erase _ z' (Finset.mem_univ i₀),
        ← Finset.add_sum_erase _ z (Finset.mem_univ i₀)]
      have hrest :
          ∑ i ∈ Finset.univ.erase i₀, z' i = ∑ i ∈ Finset.univ.erase i₀, z i := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        exact ite_eq_right (Finset.ne_of_mem_erase hi)
      rw [hrest]
      dsimp [z']
      rw [ite_eq_left rfl]
      omega
    refine ⟨z', ⟨hmono', hspan', hsites'⟩, by omega, fun hsame ↦ ?_⟩
    exfalso
    have hmem : nextSite x.active ∈ y.config.sites := by
      rw [hy_sites]
      exact Finset.mem_insert_self _ _
    rw [hsame] at hmem
    exact hb hmem

private lemma strictMono_nat_add_le {N : ℕ} {z : Fin N → ℕ} (hz : StrictMono z)
    (hN : 0 < N) (i : Fin N) : z ⟨0, hN⟩ + i.val ≤ z i := by
  obtain ⟨k, hk⟩ := i
  induction k with
  | zero => simp
  | succ k ih =>
    have hk' : k < N := Nat.lt_of_succ_lt hk
    have hlt : z ⟨k, hk'⟩ < z ⟨k + 1, hk⟩ := hz (Fin.mk_lt_mk.mpr (Nat.lt_succ_self k))
    have hle := ih hk'
    dsimp at hlt hle ⊢
    omega

private lemma sum_ge_of_liftedPosInv_configB {N L : ℕ} (hN : 2 ≤ N) (hNL : N < L)
    {z : Fin N → ℕ} (hz : LiftedPosInv (by omega : 0 < L) (configB N L hN hNL.le) z) :
    (∑ i : Fin N, i.val) + N * (L - N) ≤ ∑ i : Fin N, z i := by
  have hL : 0 < L := by omega
  have h0 : 0 < N := by omega
  rcases hz with ⟨hmono, _, hsites⟩
  have hmem0 : siteOfNat hL (z ⟨0, h0⟩) ∈ (configB N L hN hNL.le).config.sites := by
    rw [← hsites]
    exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
  rw [mem_configB_sites_iff] at hmem0
  have hmod_le : z ⟨0, h0⟩ % L ≤ z ⟨0, h0⟩ := Nat.mod_le (z ⟨0, h0⟩) L
  have hz0 : L - N ≤ z ⟨0, h0⟩ := le_trans hmem0 hmod_le
  have hzi : ∀ i : Fin N, L - N + i.val ≤ z i := fun i ↦ by
    have := strictMono_nat_add_le hmono h0 i
    omega
  calc
    (∑ i : Fin N, i.val) + N * (L - N)
      = (∑ i : Fin N, i.val) + (∑ _i : Fin N, (L - N)) := by
        simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    _ = ∑ i : Fin N, (L - N + i.val) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        omega
    _ ≤ ∑ i : Fin N, z i := Finset.sum_le_sum fun i _ ↦ hzi i

private lemma prevSite_eq_sub_one {L : ℕ} (s : Fin L) (hs : 0 < s.val) :
    prevSite s = ⟨s.val - 1, by omega⟩ := by
  ext
  have hsLt : s.val < L := s.isLt
  change (s.val + L - 1) % L = s.val - 1
  have heq : s.val + L - 1 = (s.val - 1) + L := by omega
  rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

private lemma pred_of_mem_ssepRightPacked {N L : ℕ} (hNL : N < L)
    {x y : LiftedTasepConfig N L} (hadj : (liftedTasepDigraph N L).Adj x y)
    (hy_sites : y.config.sites = (ssepRightPacked N L hNL.le).sites)
    (hy_lo : L - N < y.active.val) (hy_hi : y.active.val ≤ L - 2) :
    x.config.sites = (ssepRightPacked N L hNL.le).sites ∧
      L - N ≤ x.active.val ∧ x.active.val ≤ L - 2 ∧ y.active.val ≤ x.active.val + 1 := by
  rcases hadj with hy | hy
  · have ha_eq : prevSite y.active = ⟨y.active.val - 1, by omega⟩ :=
      prevSite_eq_sub_one y.active (by omega)
    have ha_mem : prevSite y.active ∈ y.config.sites := by
      rw [hy_sites, mem_ssepRightPacked_iff, ha_eq]
      dsimp
      omega
    let x₀ : LiftedTasepConfig N L := ⟨y.config, prevSite y.active, ha_mem⟩
    have hb_mem : nextSite x₀.active ∈ x₀.config.sites := by
      change nextSite (prevSite y.active) ∈ y.config.sites
      rw [nextSite_prevSite]
      exact y.active_mem
    have hx₀ : forwardStep x₀ = y := by
      rw [forwardStep_apply, forwardStepFun_of_mem hb_mem]
      ext
      · rfl
      · exact Fin.ext_iff.mp (nextSite_prevSite y.active)
    have hx_eq : x = x₀ := forwardStep.injective (hy.symm.trans hx₀.symm)
    rw [hx_eq]
    refine ⟨hy_sites, ?_, ?_, ?_⟩
    · change L - N ≤ (prevSite y.active).val
      rw [ha_eq]
      dsimp
      omega
    · change (prevSite y.active).val ≤ L - 2
      rw [ha_eq]
      dsimp
      omega
    · change y.active.val ≤ (prevSite y.active).val + 1
      rw [ha_eq]
      dsimp
      omega
  · have hb_eq : nextSite y.active = ⟨y.active.val + 1, by omega⟩ :=
      nextSite_eq_add_one y.active (by omega)
    have hb_mem : nextSite y.active ∈ y.config.sites := by
      rw [hy_sites, mem_ssepRightPacked_iff, hb_eq]
      dsimp
      omega
    have hy_pb : pullbackStep y = y := by
      rw [pullbackStep_apply]
      exact pullbackStepFun_of_mem hb_mem
    have hx_eq : x = y := pullbackStep.injective (hy.symm.trans hy_pb.symm)
    rw [hx_eq]
    exact ⟨hy_sites, by omega, hy_hi, by omega⟩

private def prefixPot (N L : ℕ) (hNL : N ≤ L) (c : LiftedTasepConfig N L) : ℕ :=
  if c.config.sites = (ssepLeftPacked N L hNL).sites then
    min c.active.val (N - 1)
  else
    N - 1

private def suffixPot (N L : ℕ) (hNL : N ≤ L) (c : LiftedTasepConfig N L) : ℕ :=
  if c.config.sites = (ssepRightPacked N L hNL).sites ∧ c.active.val ≤ L - 2 then
    c.active.val - (L - N)
  else
    0

private lemma prefixPot_le {N L : ℕ} (hNL : N ≤ L) (c : LiftedTasepConfig N L) :
    prefixPot N L hNL c ≤ N - 1 := by
  dsimp only [prefixPot]
  split_ifs
  · exact min_le_right _ _
  · exact le_rfl

private lemma lifted_potential_step {N L : ℕ} (hN : 2 ≤ N) (hNL : N < L)
    {x y : LiftedTasepConfig N L} (hadj : (liftedTasepDigraph N L).Adj x y)
    {z : Fin N → ℕ} (hz : LiftedPosInv (by omega : 0 < L) x z) :
    ∃ z' : Fin N → ℕ,
      LiftedPosInv (by omega : 0 < L) y z' ∧
      (∑ i : Fin N, z' i) + prefixPot N L hNL.le y + suffixPot N L hNL.le y ≤
        (∑ i : Fin N, z i) + prefixPot N L hNL.le x + suffixPot N L hNL.le x + 1 := by
  obtain ⟨z', hz', hsum_le, hsum_eq⟩ := liftedPosInv_step hN hNL hadj hz
  refine ⟨z', hz', ?_⟩
  by_cases hqy : suffixPot N L hNL.le y = 0
  · rw [hqy, add_zero]
    have hpy_le : prefixPot N L hNL.le y ≤ N - 1 := prefixPot_le hNL.le y
    by_cases hpx_top : prefixPot N L hNL.le x = N - 1
    · rw [hpx_top]
      omega
    · have hx_left : x.config.sites = (ssepLeftPacked N L hNL.le).sites := by
        by_contra hne
        exact hpx_top (ite_eq_right hne)
      have hx_act : x.active.val < N - 1 := by
        dsimp only [prefixPot] at hpx_top
        rw [ite_eq_left hx_left] at hpx_top
        omega
      have hb_eq : nextSite x.active = ⟨x.active.val + 1, by omega⟩ :=
        nextSite_eq_add_one x.active (by omega)
      have hb_mem : nextSite x.active ∈ x.config.sites := by
        rw [hx_left, mem_ssepLeftPacked_iff, hb_eq]
        dsimp
        omega
      have hy_sites : y.config.sites = x.config.sites := by
        rcases hadj with rfl | rfl
        · rw [forwardStep_apply]
          exact congrArg (fun c ↦ c.config.sites) (forwardStepFun_of_mem hb_mem)
        · rw [pullbackStep_apply]
          exact congrArg (fun c ↦ c.config.sites) (pullbackStepFun_of_mem hb_mem)
      have hsum_same : ∑ i : Fin N, z' i = ∑ i : Fin N, z i := hsum_eq hy_sites
      have hy_act : y.active.val ≤ x.active.val + 1 := by
        rcases hadj with rfl | rfl
        · have hf : forwardStep x = ⟨x.config, nextSite x.active, hb_mem⟩ := by
            rw [forwardStep_apply]
            exact forwardStepFun_of_mem hb_mem
          rw [hf]
          change (nextSite x.active).val ≤ x.active.val + 1
          rw [hb_eq]
        · have hp : pullbackStep x = x := by
            rw [pullbackStep_apply]
            exact pullbackStepFun_of_mem hb_mem
          rw [hp]
          omega
      have hpy_le' : prefixPot N L hNL.le y ≤ x.active.val + 1 := by
        dsimp only [prefixPot]
        rw [ite_eq_left (hy_sites.trans hx_left)]
        exact le_trans (min_le_left _ _) hy_act
      have hpx_eq : prefixPot N L hNL.le x = x.active.val := by
        dsimp only [prefixPot]
        rw [ite_eq_left hx_left]
        exact min_eq_left hx_act.le
      omega
  · have hqy_pos : 0 < suffixPot N L hNL.le y := Nat.pos_of_ne_zero hqy
    have hy_cond :
        y.config.sites = (ssepRightPacked N L hNL.le).sites ∧
          L - N < y.active.val ∧ y.active.val ≤ L - 2 := by
      dsimp only [suffixPot] at hqy_pos
      split_ifs at hqy_pos with hcond
      · exact ⟨hcond.1, by omega, hcond.2⟩
      · simp at hqy_pos
    obtain ⟨hx_sites, _, hx_hi, hy_act⟩ :=
      pred_of_mem_ssepRightPacked hNL hadj hy_cond.1 hy_cond.2.1 hy_cond.2.2
    have hsum_same : ∑ i : Fin N, z' i = ∑ i : Fin N, z i :=
      hsum_eq (hy_cond.1.trans hx_sites.symm)
    have hne_lr := ssepLeftPacked_sites_ne_ssepRightPacked_sites (by omega : 0 < N) hNL
    have hpx_eq : prefixPot N L hNL.le x = N - 1 := by
      dsimp only [prefixPot]
      exact ite_eq_right (hx_sites ▸ hne_lr.symm)
    have hpy_eq : prefixPot N L hNL.le y = N - 1 := by
      dsimp only [prefixPot]
      exact ite_eq_right (hy_cond.1 ▸ hne_lr.symm)
    have hqx_eq : suffixPot N L hNL.le x = x.active.val - (L - N) := by
      dsimp only [suffixPot]
      exact ite_eq_left ⟨hx_sites, hx_hi⟩
    have hqy_eq : suffixPot N L hNL.le y = y.active.val - (L - N) := by
      dsimp only [suffixPot]
      exact ite_eq_left ⟨hy_cond.1, hy_cond.2.2⟩
    omega

private lemma lifted_potential_walk {N L : ℕ} (hN : 2 ≤ N) (hNL : N < L)
    {u v : LiftedTasepConfig N L}
    (p : TauCeti.ArrowWalk (liftedTasepDigraph N L).AdjHom u v)
    {z : Fin N → ℕ} (hz : LiftedPosInv (by omega : 0 < L) u z) :
    ∃ z' : Fin N → ℕ,
      LiftedPosInv (by omega : 0 < L) v z' ∧
      (∑ i : Fin N, z' i) + prefixPot N L hNL.le v + suffixPot N L hNL.le v ≤
        (∑ i : Fin N, z i) + prefixPot N L hNL.le u + suffixPot N L hNL.le u + p.length := by
  induction p with
  | nil => exact ⟨z, hz, by simp⟩
  | @cons x y q e ih =>
    obtain ⟨zx, hzx, hle⟩ := ih
    obtain ⟨zy, hzy, hstep⟩ := lifted_potential_step hN hNL e.down hzx
    have hlen :
        TauCeti.ArrowWalk.length (Q := (liftedTasepDigraph N L).AdjHom)
            (TauCeti.ArrowWalk.cons (Q := (liftedTasepDigraph N L).AdjHom) q e) =
          TauCeti.ArrowWalk.length (Q := (liftedTasepDigraph N L).AdjHom) q + 1 := rfl
    refine ⟨zy, hzy, ?_⟩
    rw [hlen]
    omega

private lemma length_walk_configA_configB {N L : ℕ} (hN : 2 ≤ N) (hNL : N < L)
    (p : TauCeti.ArrowWalk (liftedTasepDigraph N L).AdjHom
      (configA N L (by omega) hNL.le) (configB N L hN hNL.le)) :
    N * (L - N) + 2 * N - 3 ≤ p.length := by
  let cA := configA N L (by omega) hNL.le
  let cB := configB N L hN hNL.le
  obtain ⟨zB, hzB, hle⟩ :=
    lifted_potential_walk hN hNL p (liftedPosInv_configA (by omega : 0 < N) hNL)
  have hsumB := sum_ge_of_liftedPosInv_configB hN hNL hzB
  have hne_lr := ssepLeftPacked_sites_ne_ssepRightPacked_sites (by omega : 0 < N) hNL
  have hcA_sites : cA.config.sites = (ssepLeftPacked N L hNL.le).sites := rfl
  have hcB_sites : cB.config.sites = (ssepRightPacked N L hNL.le).sites := rfl
  have hpA : prefixPot N L hNL.le cA = 0 := by
    dsimp only [prefixPot]
    rw [ite_eq_left hcA_sites]
    simp [cA]
  have hqA : suffixPot N L hNL.le cA = 0 := by
    dsimp only [suffixPot]
    exact ite_eq_right (fun h ↦ hne_lr h.1)
  have hpB : prefixPot N L hNL.le cB = N - 1 := by
    dsimp only [prefixPot]
    exact ite_eq_right hne_lr.symm
  have hqB : suffixPot N L hNL.le cB = N - 2 := by
    dsimp only [suffixPot]
    rw [ite_eq_left ⟨hcB_sites, by simp [cB]⟩]
    simp [cB]
    omega
  rw [hpA, hqA, hpB, hqB] at hle
  omega

/-- Lower bound on the directed distance from `configA` to `configB` in `liftedTasepDigraph N L`
for `2 ≤ N < L`. -/
theorem le_liftedTasep_edist_configA_configB {N L : ℕ} (hN : 2 ≤ N) (hNL : N < L) :
    (N * (L - N) + 2 * N - 3 : ℕ∞) ≤
      (liftedTasepDigraph N L).edist (configA N L (by omega) hNL.le)
        (configB N L hN hNL.le) := by
  rw [← natCast_enat_formula N L]
  by_contra! hlt
  have hne : (liftedTasepDigraph N L).edist (configA N L (by omega) hNL.le)
      (configB N L hN hNL.le) ≠ ⊤ := ne_top_of_lt hlt
  lift (liftedTasepDigraph N L).edist (configA N L (by omega) hNL.le)
    (configB N L hN hNL.le) to ℕ using hne with d hd
  have hd_lt : d < N * (L - N) + 2 * N - 3 := Nat.cast_lt.mp hlt
  obtain ⟨p, hp⟩ := Digraph.edist_le_iff_exists_arrowWalk.mp hd.symm.le
  have hlen := length_walk_configA_configB hN hNL p
  have hp_len : p.length ≤ d := hp
  omega

/-- Exact extended directed distance from `configA` to `configB` in `liftedTasepDigraph N L`
for `2 ≤ N < L`. -/
theorem liftedTasep_edist_configA_configB {N L : ℕ} (hN : 2 ≤ N) (hNL : N < L) :
    (liftedTasepDigraph N L).edist (configA N L (by omega) hNL.le)
      (configB N L hN hNL.le) = N * (L - N) + 2 * N - 3 :=
  le_antisymm (liftedTasep_edist_configA_configB_le hN hNL)
    (le_liftedTasep_edist_configA_configB hN hNL)

/-- Exact directed distance from `configA` to `configB` in `liftedTasepDigraph N L` for
`2 ≤ N < L`. -/
theorem liftedTasep_dist_configA_configB {N L : ℕ} (hN : 2 ≤ N) (hNL : N < L) :
    (liftedTasepDigraph N L).dist (configA N L (by omega) hNL.le)
      (configB N L hN hNL.le) = N * (L - N) + 2 * N - 3 := by
  rw [Digraph.dist_def, liftedTasep_edist_configA_configB hN hNL, ← natCast_enat_formula N L,
    ENat.toNat_natCast]

/-! ### 5. Single-particle cycle (`N = 1`, `2 ≤ L`) and concrete `N = 2, L = 3` witness -/

private def liftedTasepOneEquiv (L : ℕ) : LiftedTasepConfig 1 L ≃ Fin L where
  toFun c := c.active
  invFun s := ⟨⟨{s}, Finset.card_singleton s⟩, s, Finset.mem_singleton_self s⟩
  left_inv c := by
    apply LiftedTasepConfig.ext
    · apply SsepConfig.ext
      ext s
      obtain ⟨a, ha⟩ := Finset.card_eq_one.mp c.config.card_eq
      have hact := c.active_mem
      rw [ha, Finset.mem_singleton] at hact ⊢
      subst hact
      simp
    · rfl
  right_inv _ := rfl

private lemma liftedTasep_one_sites_eq_singleton {L : ℕ} (c : LiftedTasepConfig 1 L) :
    c.config.sites = {c.active} :=
  (congrArg (fun x : LiftedTasepConfig 1 L ↦ x.config.sites)
    ((liftedTasepOneEquiv L).left_inv c)).symm

private lemma nextSite_ne_self_of_two_le {L : ℕ} (hL : 2 ≤ L) (s : Fin L) :
    nextSite s ≠ s := by
  intro heq
  have hval : (s.val + 1) % L = s.val := Fin.ext_iff.mp heq
  rcases lt_or_eq_of_le (by omega : s.val + 1 ≤ L) with hs | hs
  · rw [Nat.mod_eq_of_lt hs] at hval
    omega
  · rw [hs, Nat.mod_self] at hval
    omega

private lemma liftedTasep_one_forwardStep {L : ℕ} (hL : 2 ≤ L) (c : LiftedTasepConfig 1 L) :
    forwardStep c = (liftedTasepOneEquiv L).symm (nextSite c.active) := by
  have hnot : nextSite c.active ∉ c.config.sites := by
    rw [liftedTasep_one_sites_eq_singleton, Finset.mem_singleton]
    exact nextSite_ne_self_of_two_le hL c.active
  have hfb := forwardStepFun_of_notMem hnot
  apply LiftedTasepConfig.ext
  · apply SsepConfig.ext
    rw [forwardStep_apply, hfb.1, liftedTasep_one_sites_eq_singleton, Finset.erase_singleton]
    simp only [Finset.insert_empty]
    rfl
  · exact hfb.2

private lemma liftedTasep_one_pullbackStep {L : ℕ} (hL : 2 ≤ L) (c : LiftedTasepConfig 1 L) :
    pullbackStep c = (liftedTasepOneEquiv L).symm (nextSite c.active) := by
  have hnot : nextSite c.active ∉ c.config.sites := by
    rw [liftedTasep_one_sites_eq_singleton, Finset.mem_singleton]
    exact nextSite_ne_self_of_two_le hL c.active
  have hpb := pullbackStepFun_of_notMem hnot
  have hsites : (pullbackStepFun c).config.sites = {nextSite c.active} := by
    rw [hpb.1, liftedTasep_one_sites_eq_singleton, Finset.erase_singleton]
    simp
  apply LiftedTasepConfig.ext
  · exact SsepConfig.ext hsites
  · rw [pullbackStep_apply]
    change (pullbackStepFun c).active = nextSite c.active
    rw [hpb.2]
    have hset : insert (nextSite c.active) (c.config.sites.erase c.active) =
        {nextSite c.active} := by
      rw [← hpb.1]
      exact hsites
    rw [hset]
    exact Finset.mem_singleton.mp (prevIn_mem (Finset.mem_singleton_self _))

private lemma liftedTasep_one_forwardStep_iterate {L : ℕ} (hL : 2 ≤ L)
    (c : LiftedTasepConfig 1 L) (k : ℕ) :
    forwardStep^[k] c =
      (liftedTasepOneEquiv L).symm ⟨(c.active.val + k) % L, Nat.mod_lt _ (by omega)⟩ := by
  induction k with
  | zero =>
    simp only [Function.iterate_zero, id_eq, add_zero, Nat.mod_eq_of_lt c.active.isLt, Fin.eta]
    exact ((liftedTasepOneEquiv L).left_inv c).symm
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, liftedTasep_one_forwardStep hL]
    congr 1
    have hact : ∀ x : Fin L, ((liftedTasepOneEquiv L).symm x).active = x := fun _ ↦ rfl
    rw [hact]
    ext
    change (((c.active.val + k) % L) + 1) % L = (c.active.val + (k + 1)) % L
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, add_assoc]

private lemma liftedTasep_one_reach_step {L : ℕ} (hL : 2 ≤ L)
    (c₁ c₂ : LiftedTasepConfig 1 L) :
    ∃ k < L, forwardStep^[k] c₁ = c₂ := by
  let k : ℕ := (c₂.active.val + L - c₁.active.val) % L
  refine ⟨k, Nat.mod_lt _ (by omega), ?_⟩
  rw [liftedTasep_one_forwardStep_iterate hL]
  have hval : (c₁.active.val + k) % L = c₂.active.val := by
    dsimp [k]
    rw [Nat.add_mod_mod]
    have h1 : c₁.active.val + (c₂.active.val + L - c₁.active.val) = c₂.active.val + L := by
      have := c₁.active.isLt
      omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt c₂.active.isLt]
  have hfin : (⟨(c₁.active.val + k) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) = c₂.active :=
    Fin.ext hval
  rw [hfin]
  exact (liftedTasepOneEquiv L).left_inv c₂

private lemma reflTransGen_forwardStep_iterate {N L : ℕ} (c : LiftedTasepConfig N L) (k : ℕ) :
    ReflTransGen (liftedTasepDigraph N L).Adj c (forwardStep^[k] c) := by
  induction k with
  | zero => exact ReflTransGen.refl
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact ih.tail (Or.inl rfl)

/-- For a single particle (`N = 1`) on `L ≥ 2` sites, the lifted TASEP transition digraph is
strongly connected. -/
theorem liftedTasep_one_isStronglyConnected {L : ℕ} (hL : 2 ≤ L) :
    (liftedTasepDigraph 1 L).IsStronglyConnected := by
  intro c₁ c₂
  obtain ⟨k, _, rfl⟩ := liftedTasep_one_reach_step hL c₁ c₂
  exact reflTransGen_forwardStep_iterate c₁ k

private lemma liftedTasep_one_walk_active_le {L : ℕ} (hL : 2 ≤ L)
    {u v : LiftedTasepConfig 1 L}
    (p : TauCeti.ArrowWalk (liftedTasepDigraph 1 L).AdjHom u v) :
    v.active.val ≤ u.active.val + p.length := by
  induction p with
  | nil => simp
  | @cons x y q e ih =>
    have hlen :
        TauCeti.ArrowWalk.length (Q := (liftedTasepDigraph 1 L).AdjHom)
            (TauCeti.ArrowWalk.cons (Q := (liftedTasepDigraph 1 L).AdjHom) q e) =
          TauCeti.ArrowWalk.length (Q := (liftedTasepDigraph 1 L).AdjHom) q + 1 := rfl
    rw [hlen]
    have hstep : y.active.val ≤ x.active.val + 1 := by
      rcases e.down with rfl | rfl
      · rw [liftedTasep_one_forwardStep hL]
        exact Nat.mod_le (x.active.val + 1) L
      · rw [liftedTasep_one_pullbackStep hL]
        exact Nat.mod_le (x.active.val + 1) L
    omega

/-- For a single particle (`N = 1`) on `L ≥ 2` sites, the lifted TASEP transition digraph has
diameter `L - 1`. -/
theorem liftedTasep_one_diam {L : ℕ} (hL : 2 ≤ L) :
    (liftedTasepDigraph 1 L).diam = L - 1 := by
  have hsc := liftedTasep_one_isStronglyConnected hL
  refine le_antisymm ?_ ?_
  · rw [hsc.diam_le_iff]
    intro c₁ c₂
    obtain ⟨k, hk, rfl⟩ := liftedTasep_one_reach_step hL c₁ c₂
    have hed := edist_forwardStep_iterate_le c₁ k
    rw [← hsc.natCast_dist_eq_edist] at hed
    exact (Nat.cast_le.mp hed).trans (by omega)
  · let c₁ : LiftedTasepConfig 1 L := (liftedTasepOneEquiv L).symm ⟨0, by omega⟩
    let c₂ : LiftedTasepConfig 1 L := (liftedTasepOneEquiv L).symm ⟨L - 1, by omega⟩
    have hle_diam := hsc.dist_le_diam c₁ c₂
    have hle_dist : L - 1 ≤ (liftedTasepDigraph 1 L).dist c₁ c₂ := by
      have hed : ((L - 1 : ℕ) : ℕ∞) ≤ (liftedTasepDigraph 1 L).edist c₁ c₂ := by
        by_contra! hlt
        have hne : (liftedTasepDigraph 1 L).edist c₁ c₂ ≠ ⊤ := ne_top_of_lt hlt
        lift (liftedTasepDigraph 1 L).edist c₁ c₂ to ℕ using hne with d hd
        have hd_lt : d < L - 1 := Nat.cast_lt.mp hlt
        obtain ⟨p, hp⟩ := Digraph.edist_le_iff_exists_arrowWalk.mp hd.symm.le
        have hp_len : p.length ≤ d := hp
        have hact := liftedTasep_one_walk_active_le hL p
        have hc₁ : c₁.active.val = 0 := rfl
        have hc₂ : c₂.active.val = L - 1 := rfl
        omega
      rw [← hsc.natCast_dist_eq_edist] at hed
      exact Nat.cast_le.mp hed
    exact hle_dist.trans hle_diam

/-- Concrete 3-step witness trajectory from `configA 2 3` to `configB 2 3`: forward, pullback,
then forward. -/
theorem liftedTasep_trajectory_two_three :
    forwardStep (pullbackStep (forwardStep (configA 2 3 (by decide) (by decide)))) =
      configB 2 3 (by decide) (by decide) := by
  decide

/-- Concrete verification that the directed distance from `configA 2 3` to `configB 2 3` equals
`3`. -/
theorem liftedTasep_dist_configA_configB_two_three :
    (liftedTasepDigraph 2 3).dist (configA 2 3 (by decide) (by decide))
      (configB 2 3 (by decide) (by decide)) = 3 := by
  simpa using liftedTasep_dist_configA_configB (N := 2) (L := 3) (by decide) (by decide)

/-- Counterexample at `N = 1, L = 3` to the literal `N < L` domain of Conjecture 1
(`\label{conj:TASEP}`, `.tex:702-710`): `(liftedTasepDigraph 1 3).diam = 2 ≠ 1`. -/
theorem not_liftedTasep_conjecture_at_one_three :
    (liftedTasepDigraph 1 3).diam ≠ 1 * (3 - 1) + 2 * 1 - 3 := by
  rw [liftedTasep_one_diam (by decide : 2 ≤ 3)]
  decide

/-- Counterexample showing that for every `L ≥ 2`, the `N = 1` lifted TASEP diameter `L - 1`
differs from `N * (L - N) + 2 * N - 3`, refuting the unguarded `0 < N → N < L` reading of
Conjecture 1 (`\label{conj:TASEP}`, `.tex:702-710`). -/
theorem not_liftedTasep_conjecture_at_one :
    ¬ (∀ {N L : ℕ}, 0 < N → N < L → (liftedTasepDigraph N L).diam = N * (L - N) + 2 * N - 3) := by
  intro h
  exact not_liftedTasep_conjecture_at_one_three (h (by decide : 0 < 1) (by decide : 1 < 3))

end Papers.arxiv_2311_17346
