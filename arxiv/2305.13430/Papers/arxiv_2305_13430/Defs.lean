module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Beth Bjorkman, Esther Conrad, "Introduction
   to Robust Power Domination", arXiv:2305.13430 (v1), https://arxiv.org/abs/2305.13430.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.PowerDomination.SpiderCover
public import Mathlib.Data.ENat.Lattice
public import Mathlib.Data.Multiset.Count
public import Mathlib.Algebra.Order.Floor.Ring

import Mathlib.Algebra.Order.Floor.Div
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Multiset.Bind
import Mathlib.Data.Multiset.Fintype
import Mathlib.Data.Set.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Definitions and Preliminaries for Robust Power Domination

This module defines vertex-fault-tolerant power domination, PMU-defect-robust power domination,
the uniform power domination parameter `s(G)`, and terminal paths and terminal cycles on a
`SimpleGraph`, together with the introductory `S_{16}` example (Section 1), Observations 2.2–2.3,
and the floor/ceiling propositions (`ceil_ceil_add_div_eq`, `ceil_div_eq_floor_sub_one_div_add_one`,
`ceil_neg_eq_neg_floor`, `ceil_add_ceil_sub_one_le`, `nat_mul_ceil_le_ceil_mul`, Section 2.3) from
Bjorkman and Conrad, *Introduction to Robust Power Domination* (`arXiv:2305.13430v1`).
-/

public section

namespace Papers.arxiv_2305_13430

open SimpleGraph

universe u v

variable {V : Type u} {W : Type v}

/-! ### Multiset splitting helper -/

/-- Any multiset `S` of cardinality at least `m` splits as `S = F + R` with `F.card = m`. -/
lemma exists_add_eq_card_eq {α : Type*} {S : Multiset α} {m : ℕ} (hm : m ≤ S.card) :
    ∃ F R : Multiset α, F + R = S ∧ F.card = m := by
  induction S using Multiset.induction_on generalizing m with
  | empty =>
    have hm0 : m = 0 := Nat.le_zero.mp (by simpa using hm)
    exact ⟨0, 0, by simp, hm0.symm⟩
  | @cons a s ih =>
    cases m with
    | zero => exact ⟨0, a ::ₘ s, by simp, rfl⟩
    | succ m' =>
      rw [Multiset.card_cons] at hm
      obtain ⟨F, R, hFR, hFc⟩ := ih (m := m') (by omega)
      refine ⟨a ::ₘ F, R, ?_, by simp [hFc]⟩
      rw [Multiset.cons_add, hFR]

/-! ### Fault-tolerant and robust power domination -/

/-- A subset `S ⊆ V` is a *`k`-fault-tolerant power dominating set* of `G` (Pai–Chang–Wang, 2010)
if `S \ F` is a power dominating set of `G` for every finite subset `F ⊆ V` of size at most `k`. -/
def IsFaultTolerantPowerDominatingSet (G : SimpleGraph V) (k : ℕ) (S : Set V) : Prop :=
  ∀ F : Set V, F.Finite → F.ncard ≤ k → G.IsPowerDominatingSet (S \ F)

lemma isFaultTolerantPowerDominatingSet_def (G : SimpleGraph V) (k : ℕ) (S : Set V) :
    IsFaultTolerantPowerDominatingSet G k S =
      ∀ F : Set V, F.Finite → F.ncard ≤ k → G.IsPowerDominatingSet (S \ F) := by rfl

lemma isFaultTolerantPowerDominatingSet_iff (G : SimpleGraph V) (k : ℕ) (S : Set V) :
    IsFaultTolerantPowerDominatingSet G k S ↔
      ∀ F : Set V, F.Finite → F.ncard ≤ k → G.IsPowerDominatingSet (S \ F) := by rfl

/-- The *`k`-fault-tolerant power domination number* `γ_P^k(G)` in `ℕ∞` (taking `⊤` when no
`k`-fault-tolerant power dominating set exists). -/
noncomputable def faultTolerantPowerDominationNumber (G : SimpleGraph V) (k : ℕ) : ℕ∞ :=
  sInf {m : ℕ∞ | ∃ S : Set V, IsFaultTolerantPowerDominatingSet G k S ∧ S.encard = m}

lemma faultTolerantPowerDominationNumber_def (G : SimpleGraph V) (k : ℕ) :
    faultTolerantPowerDominationNumber G k =
      sInf {m : ℕ∞ | ∃ S : Set V, IsFaultTolerantPowerDominatingSet G k S ∧ S.encard = m} := by
  rfl

/-- A multiset `S` of vertices of `G` is a *`k`-robust power dominating set* (`k`-rPDS) of `G`
if whenever `S = F + R` with `F.card ≤ k`, the remaining support `{w | w ∈ R}` is a power
dominating set of `G`. For nonempty graphs this is equivalent to `k ≤ S.card` together with the
condition for all `F ≤ S` with `F.card = k` (see `isRobustPowerDominatingSet_iff_card_eq`). -/
def IsRobustPowerDominatingSet (G : SimpleGraph V) (k : ℕ) (S : Multiset V) : Prop :=
  ∀ F R : Multiset V, F + R = S → F.card ≤ k → G.IsPowerDominatingSet {w : V | w ∈ R}

lemma isRobustPowerDominatingSet_def (G : SimpleGraph V) (k : ℕ) (S : Multiset V) :
    IsRobustPowerDominatingSet G k S =
      ∀ F R : Multiset V, F + R = S → F.card ≤ k → G.IsPowerDominatingSet {w : V | w ∈ R} := by
  rfl

lemma isRobustPowerDominatingSet_iff (G : SimpleGraph V) (k : ℕ) (S : Multiset V) :
    IsRobustPowerDominatingSet G k S ↔
      ∀ F R : Multiset V, F + R = S → F.card ≤ k → G.IsPowerDominatingSet {w : V | w ∈ R} := by
  rfl

/-- Characterization of `k`-rPDS via multiset subtraction `S - F`. -/
lemma isRobustPowerDominatingSet_iff_sub [DecidableEq V] {G : SimpleGraph V} {k : ℕ}
    {S : Multiset V} :
    IsRobustPowerDominatingSet G k S ↔
      ∀ F : Multiset V, F ≤ S → F.card ≤ k → G.IsPowerDominatingSet {w : V | w ∈ S - F} := by
  constructor
  · intro hS F hFS hFk
    exact hS F (S - F) (add_tsub_cancel_of_le hFS) hFk
  · intro hS F R hFR hFk
    have hFS : F ≤ S := hFR ▸ Multiset.le_add_right F R
    have hR : R = S - F := by
      rw [← hFR, add_tsub_cancel_left]
    rw [hR]
    exact hS F hFS hFk

/-- Equivalence with the exact-size removal definition (`|F| = k`) on any nonempty graph. -/
theorem isRobustPowerDominatingSet_iff_card_eq [Nonempty V] [DecidableEq V] {G : SimpleGraph V}
    {k : ℕ} {S : Multiset V} :
    IsRobustPowerDominatingSet G k S ↔
      k ≤ S.card ∧
        ∀ F : Multiset V, F ≤ S → F.card = k → G.IsPowerDominatingSet {w : V | w ∈ S - F} := by
  rw [isRobustPowerDominatingSet_iff_sub]
  constructor
  · intro hS
    refine ⟨?_, fun F hFS hFk ↦ hS F hFS (le_of_eq hFk)⟩
    by_contra hlt
    have h0 := hS S le_rfl (by omega)
    have hempty : {w : V | w ∈ S - S} = ∅ := by simp
    rw [hempty, isPowerDominatingSet_empty_iff] at h0
    exact not_isEmpty_of_nonempty V h0
  · rintro ⟨hkS, hS⟩ F hFS hFk
    have hrem : k - F.card ≤ (S - F).card := by
      rw [Multiset.card_sub hFS]; omega
    obtain ⟨A, B, hAB, hAc⟩ := exists_add_eq_card_eq hrem
    let F' : Multiset V := F + A
    have hF'S : F' ≤ S := by
      calc F + A ≤ F + (A + B) := add_le_add_right (Multiset.le_add_right A B) F
        _ = F + (S - F) := by rw [hAB]
        _ = S := add_tsub_cancel_of_le hFS
    have hF'k : F'.card = k := by rw [Multiset.card_add, hAc]; omega
    have hsub : {w : V | w ∈ S - F'} ⊆ {w : V | w ∈ S - F} := by
      intro w hw
      change w ∈ S - F
      change w ∈ S - F' at hw
      rw [Multiset.mem_sub] at hw ⊢
      have hle : F.count w ≤ F'.count w := Multiset.count_le_of_le w (Multiset.le_add_right F A)
      omega
    exact (hS F' hF'S hF'k).mono hsub

lemma IsRobustPowerDominatingSet.mono {G : SimpleGraph V} {k : ℕ} {S T : Multiset V}
    (hS : IsRobustPowerDominatingSet G k S) (hST : S ≤ T) :
    IsRobustPowerDominatingSet G k T := by
  classical
  rw [isRobustPowerDominatingSet_iff_sub] at hS ⊢
  intro F hFT hFk
  let F₀ : Multiset V := F ∩ S
  have hF₀S : F₀ ≤ S := Multiset.inter_le_right
  have hF₀k : F₀.card ≤ k := (Multiset.card_le_card Multiset.inter_le_left).trans hFk
  refine (hS F₀ hF₀S hF₀k).mono ?_
  intro w hw
  change w ∈ T - F
  change w ∈ S - F₀ at hw
  rw [Multiset.mem_sub] at hw ⊢
  have h1 : F₀.count w = min (F.count w) (S.count w) := Multiset.count_inter w F S
  have h2 : S.count w ≤ T.count w := Multiset.count_le_of_le w hST
  omega

/-- Replicating every vertex of a power dominating set `k + 1` times yields a `k`-rPDS. -/
theorem isRobustPowerDominatingSet_replicate_finset {G : SimpleGraph V} (k : ℕ)
    {A : Finset V} (hA : G.IsPowerDominatingSet (A : Set V)) :
    IsRobustPowerDominatingSet G k (A.val.bind (Multiset.replicate (k + 1))) := by
  classical
  set S : Multiset V := A.val.bind (Multiset.replicate (k + 1)) with hSdef
  rw [isRobustPowerDominatingSet_iff_sub]
  intro F hFS hFk
  refine hA.mono ?_
  intro w hw
  change w ∈ S - F
  rw [Multiset.mem_sub]
  have hcnt : k + 1 ≤ S.count w := by
    have hmem : w ∈ A.val := Finset.mem_val.mpr hw
    have hle : Multiset.replicate (k + 1) w ≤ S := by
      rw [hSdef, ← Multiset.cons_erase hmem, Multiset.cons_bind]
      exact Multiset.le_add_right _ _
    simpa [Multiset.count_replicate_self] using Multiset.count_le_of_le w hle
  have hFcnt : F.count w ≤ k := (Multiset.count_le_card w F).trans hFk
  omega

/-- The *`k`-robust power domination number* `γ̈_P^k(G)` of `G`. -/
noncomputable def robustPowerDominationNumber (G : SimpleGraph V) (k : ℕ) : ℕ :=
  sInf {m : ℕ | ∃ S : Multiset V, IsRobustPowerDominatingSet G k S ∧ S.card = m}

lemma robustPowerDominationNumber_def (G : SimpleGraph V) (k : ℕ) :
    robustPowerDominationNumber G k =
      sInf {m : ℕ | ∃ S : Multiset V, IsRobustPowerDominatingSet G k S ∧ S.card = m} := by rfl

/-- A multiset `S` is a *minimum `k`-rPDS* (a `γ̈_P^k`-set) of `G`. -/
def IsMinRobustPowerDominatingSet (G : SimpleGraph V) (k : ℕ) (S : Multiset V) : Prop :=
  IsRobustPowerDominatingSet G k S ∧ S.card = robustPowerDominationNumber G k

lemma isMinRobustPowerDominatingSet_def (G : SimpleGraph V) (k : ℕ) (S : Multiset V) :
    IsMinRobustPowerDominatingSet G k S =
      (IsRobustPowerDominatingSet G k S ∧ S.card = robustPowerDominationNumber G k) := by rfl

lemma isMinRobustPowerDominatingSet_iff (G : SimpleGraph V) (k : ℕ) (S : Multiset V) :
    IsMinRobustPowerDominatingSet G k S ↔
      IsRobustPowerDominatingSet G k S ∧ S.card = robustPowerDominationNumber G k := by rfl

/-- Every finite simple graph admits a minimum `k`-robust power dominating set. -/
theorem exists_isMinRobustPowerDominatingSet [Finite V] (G : SimpleGraph V) (k : ℕ) :
    ∃ S : Multiset V, IsMinRobustPowerDominatingSet G k S := by
  classical
  have _ : Fintype V := Fintype.ofFinite V
  have huniv : G.IsPowerDominatingSet ((Finset.univ : Finset V) : Set V) := by simp
  have hne : {m : ℕ | ∃ S : Multiset V, IsRobustPowerDominatingSet G k S ∧ S.card = m}.Nonempty :=
    ⟨_, _, isRobustPowerDominatingSet_replicate_finset k huniv, rfl⟩
  obtain ⟨S, hS, hcard⟩ := Nat.sInf_mem hne
  exact ⟨S, hS, hcard⟩

lemma robustPowerDominationNumber_le_of_isRobustPowerDominatingSet {G : SimpleGraph V} {k : ℕ}
    {S : Multiset V} (hS : IsRobustPowerDominatingSet G k S) :
    robustPowerDominationNumber G k ≤ S.card := by
  rw [robustPowerDominationNumber_def]
  exact Nat.sInf_le ⟨S, hS, rfl⟩

lemma le_robustPowerDominationNumber_iff [Finite V] {G : SimpleGraph V} {k m : ℕ} :
    m ≤ robustPowerDominationNumber G k ↔
      ∀ S : Multiset V, IsRobustPowerDominatingSet G k S → m ≤ S.card := by
  constructor
  · intro hm S hS
    exact hm.trans (robustPowerDominationNumber_le_of_isRobustPowerDominatingSet hS)
  · intro h
    obtain ⟨S, hS, hcard⟩ := exists_isMinRobustPowerDominatingSet G k
    rw [← hcard]
    exact h S hS

lemma isRobustPowerDominatingSet_map_iff {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (k : ℕ) (S : Multiset V) :
    IsRobustPowerDominatingSet H k (S.map e) ↔ IsRobustPowerDominatingSet G k S := by
  classical
  rw [isRobustPowerDominatingSet_iff_sub, isRobustPowerDominatingSet_iff_sub]
  constructor
  · intro hS F hFS hFk
    have hF' : F.map e ≤ S.map e := Multiset.map_le_map hFS
    have hFk' : (F.map e).card ≤ k := by simpa using hFk
    have hH := hS (F.map e) hF' hFk'
    have himg : e '' {w : V | w ∈ S - F} = {y : W | y ∈ S.map e - F.map e} := by
      ext y
      simp only [Set.mem_image, Set.mem_ofPred_eq, Multiset.mem_sub]
      constructor
      · rintro ⟨x, hx, rfl⟩
        rwa [Multiset.count_map_eq_count' e S e.injective,
          Multiset.count_map_eq_count' e F e.injective]
      · intro hy
        refine ⟨e.symm y, ?_, e.apply_symm_apply y⟩
        have h1 : (S.map e).count (e (e.symm y)) = S.count (e.symm y) :=
          Multiset.count_map_eq_count' e S e.injective (e.symm y)
        have h2 : (F.map e).count (e (e.symm y)) = F.count (e.symm y) :=
          Multiset.count_map_eq_count' e F e.injective (e.symm y)
        rw [e.apply_symm_apply] at h1 h2
        omega
    rw [← himg, e.isPowerDominatingSet_image_iff] at hH
    exact hH
  · intro hS F' hF'S hF'k
    let F : Multiset V := F'.map e.symm
    have hmap : F.map e = F' := by
      simp [F, Multiset.map_map]
    have hFS : F ≤ S := by
      have := Multiset.map_le_map (f := e.symm) hF'S
      simpa [F, Multiset.map_map] using this
    have hFk : F.card ≤ k := by simpa [F] using hF'k
    have hG := hS F hFS hFk
    have himg : e '' {w : V | w ∈ S - F} = {y : W | y ∈ S.map e - F'} := by
      rw [← hmap]
      ext y
      simp only [Set.mem_image, Set.mem_ofPred_eq, Multiset.mem_sub]
      constructor
      · rintro ⟨x, hx, rfl⟩
        rwa [Multiset.count_map_eq_count' e S e.injective,
          Multiset.count_map_eq_count' e F e.injective]
      · intro hy
        refine ⟨e.symm y, ?_, e.apply_symm_apply y⟩
        have h1 : (S.map e).count (e (e.symm y)) = S.count (e.symm y) :=
          Multiset.count_map_eq_count' e S e.injective (e.symm y)
        have h2 : (F.map e).count (e (e.symm y)) = F.count (e.symm y) :=
          Multiset.count_map_eq_count' e F e.injective (e.symm y)
        rw [e.apply_symm_apply] at h1 h2
        omega
    rw [← himg, e.isPowerDominatingSet_image_iff]
    exact hG

lemma robustPowerDominationNumber_eq_of_iso {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (k : ℕ) :
    robustPowerDominationNumber G k = robustPowerDominationNumber H k := by
  simp only [robustPowerDominationNumber_def]
  congr 1
  ext m
  constructor
  · rintro ⟨S, hS, rfl⟩
    exact ⟨S.map e, (isRobustPowerDominatingSet_map_iff e k S).mpr hS, by simp⟩
  · rintro ⟨T, hT, rfl⟩
    refine ⟨T.map e.symm, ?_, by simp⟩
    have h := (isRobustPowerDominatingSet_map_iff e k (T.map e.symm)).mp
    exact h (by simpa [Multiset.map_map, Function.comp_def] using hT)

/-! ### Uniform power domination parameter `s(G)`, terminal paths, and terminal cycles -/

/-- The parameter `s(G)` (Section 3): the maximum cardinality of a subset `A ⊆ V` such that every
subset `B ⊆ A` of size `γ_P(G)` is a power dominating set of `G`. -/
noncomputable def maxUniformPowerDomSetSize (G : SimpleGraph V) : ℕ :=
  sSup {m : ℕ | ∃ A : Finset V, A.card = m ∧
    ∀ B ⊆ A, B.card = G.powerDomNumber → G.IsPowerDominatingSet (B : Set V)}

lemma maxUniformPowerDomSetSize_def (G : SimpleGraph V) :
    maxUniformPowerDomSetSize G =
      sSup {m : ℕ | ∃ A : Finset V, A.card = m ∧
        ∀ B ⊆ A, B.card = G.powerDomNumber → G.IsPowerDominatingSet (B : Set V)} := by rfl

/-- Every finite graph admits a `Finset` realizing `s(G)`. -/
theorem exists_maxUniformPowerDomSet [Finite V] (G : SimpleGraph V) :
    ∃ A : Finset V, A.card = maxUniformPowerDomSetSize G ∧
      ∀ B ⊆ A, B.card = G.powerDomNumber → G.IsPowerDominatingSet (B : Set V) := by
  classical
  have _ : Fintype V := Fintype.ofFinite V
  let M : Set ℕ := {m : ℕ | ∃ A : Finset V, A.card = m ∧
    ∀ B ⊆ A, B.card = G.powerDomNumber → G.IsPowerDominatingSet (B : Set V)}
  have hne : M.Nonempty := by
    obtain ⟨S, hS, hcard⟩ := G.exists_isPowerDominatingSet_finset_card_eq
    refine ⟨S.card, S, rfl, fun B hBS hBcard ↦ ?_⟩
    have hEq : B = S := Finset.eq_of_subset_of_card_le hBS (by omega)
    rwa [hEq]
  have hbdd : BddAbove M := ⟨Fintype.card V, by rintro m ⟨A, rfl, _⟩; exact Finset.card_le_univ A⟩
  exact Nat.sSup_mem hne hbdd

lemma powerDomNumber_le_maxUniformPowerDomSetSize [Finite V] (G : SimpleGraph V) :
    G.powerDomNumber ≤ maxUniformPowerDomSetSize G := by
  classical
  have _ : Fintype V := Fintype.ofFinite V
  obtain ⟨S, hS, hcard⟩ := G.exists_isPowerDominatingSet_finset_card_eq
  rw [maxUniformPowerDomSetSize_def]
  apply le_csSup ⟨Fintype.card V, by rintro m ⟨A, rfl, _⟩; exact Finset.card_le_univ A⟩
  refine ⟨S, hcard, fun B hBS hBcard ↦ ?_⟩
  have hEq : B = S := Finset.eq_of_subset_of_card_le hBS (by omega)
  rwa [hEq]

lemma le_maxUniformPowerDomSetSize [Finite V] {G : SimpleGraph V} {A : Finset V}
    (hA : ∀ B ⊆ A, B.card = G.powerDomNumber → G.IsPowerDominatingSet (B : Set V)) :
    A.card ≤ maxUniformPowerDomSetSize G := by
  classical
  have _ : Fintype V := Fintype.ofFinite V
  rw [maxUniformPowerDomSetSize_def]
  exact le_csSup ⟨Fintype.card V, by rintro m ⟨A', rfl, _⟩; exact Finset.card_le_univ A'⟩
    ⟨A, rfl, hA⟩

/-- A *terminal path* from `v` to `u` in `G` (Section 3): a path from `v` to `u` such that
`deg(u) = 1` and every internal vertex has degree `2`. -/
def IsTerminalPath (G : SimpleGraph V) {v u : V} (p : G.Walk v u) : Prop :=
  p.IsPath ∧ (G.neighborSet u).encard = 1 ∧
    ∀ x ∈ p.support.tail.dropLast, (G.neighborSet x).encard = 2

lemma isTerminalPath_def (G : SimpleGraph V) {v u : V} (p : G.Walk v u) :
    IsTerminalPath G p =
      (p.IsPath ∧ (G.neighborSet u).encard = 1 ∧
        ∀ x ∈ p.support.tail.dropLast, (G.neighborSet x).encard = 2) := by rfl

/-- A *terminal cycle* from `v` in `G` (Section 3): a cycle starting and ending at `v` in which
every vertex other than `v` has degree `2`. -/
def IsTerminalCycle (G : SimpleGraph V) {v : V} (c : G.Walk v v) : Prop :=
  c.IsCycle ∧ ∀ x ∈ c.support.tail.dropLast, (G.neighborSet x).encard = 2

lemma isTerminalCycle_def (G : SimpleGraph V) {v : V} (c : G.Walk v v) :
    IsTerminalCycle G c =
      (c.IsCycle ∧ ∀ x ∈ c.support.tail.dropLast, (G.neighborSet x).encard = 2) := by rfl

/-! ### Observations 2.2 and 2.3 -/

/-- **Observation 2.2 (1)** (`obs:comparing`): `γ̈_P^0(G) = γ_P(G)`. -/
theorem robustPowerDominationNumber_zero [Finite V] (G : SimpleGraph V) :
    robustPowerDominationNumber G 0 = G.powerDomNumber := by
  classical
  apply le_antisymm
  · obtain ⟨A, hA, hcard⟩ := G.exists_isPowerDominatingSet_finset_card_eq
    have hR : IsRobustPowerDominatingSet G 0 A.val := by
      rw [isRobustPowerDominatingSet_iff_sub]
      intro F _ hF0
      have hFe : F = 0 := Multiset.card_eq_zero.mp (Nat.le_zero.mp hF0)
      subst hFe
      simpa using hA
    calc robustPowerDominationNumber G 0
        ≤ A.val.card := robustPowerDominationNumber_le_of_isRobustPowerDominatingSet hR
      _ = G.powerDomNumber := hcard
  · rw [le_robustPowerDominationNumber_iff]
    intro S hS
    have h0 := (isRobustPowerDominatingSet_iff_sub.mp hS) 0 (Multiset.zero_le S) le_rfl
    have hset : {w : V | w ∈ S - 0} = (S.toFinset : Set V) := by
      ext w; simp
    rw [hset] at h0
    calc G.powerDomNumber
        ≤ S.toFinset.card := G.powerDomNumber_le_card_of_isPowerDominatingSet h0
      _ ≤ S.card := Multiset.toFinset_card_le S

/-- **Observation 2.2 (1)** (`obs:comparing`): `γ_P^0(G) = γ_P(G)`. -/
theorem faultTolerantPowerDominationNumber_zero [Finite V] (G : SimpleGraph V) :
    faultTolerantPowerDominationNumber G 0 = (G.powerDomNumber : ℕ∞) := by
  classical
  apply le_antisymm
  · obtain ⟨A, hA, hcard⟩ := G.exists_isPowerDominatingSet_finset_card_eq
    rw [faultTolerantPowerDominationNumber_def]
    refine sInf_le ⟨(A : Set V), ?_, by rw [Set.encard_coe_eq_coe_finsetCard, hcard]⟩
    intro F hFfin hF0
    have hFe : F = ∅ := (Set.ncard_eq_zero hFfin).mp (Nat.le_zero.mp hF0)
    simpa [hFe] using hA
  · rw [faultTolerantPowerDominationNumber_def]
    refine le_sInf ?_
    rintro m ⟨S, hS, rfl⟩
    have h0 : G.IsPowerDominatingSet S := by simpa using hS ∅ Set.finite_empty (by simp)
    have hle := G.powerDomNumber_le_of_isPowerDominatingSet h0
    rw [← (Set.toFinite S).cast_ncard_eq]
    exact Nat.cast_le.mpr hle

/-- **Observation 2.2 (2)** (`obs:comparing`): `γ̈_P^k(G) ≤ γ_P^k(G)`. -/
theorem robustPowerDominationNumber_le_faultTolerantPowerDominationNumber
    [Finite V] (G : SimpleGraph V) (k : ℕ) :
    (robustPowerDominationNumber G k : ℕ∞) ≤ faultTolerantPowerDominationNumber G k := by
  classical
  rw [faultTolerantPowerDominationNumber_def]
  refine le_sInf ?_
  rintro m ⟨S, hS, rfl⟩
  let A : Finset V := (Set.toFinite S).toFinset
  have hR : IsRobustPowerDominatingSet G k A.val := by
    rw [isRobustPowerDominatingSet_iff_sub]
    intro F hFA hFk
    have hcard : (F.toFinset : Set V).ncard ≤ k := by
      rw [Set.ncard_coe_finset]
      exact (Multiset.toFinset_card_le F).trans hFk
    have hFT := hS (F.toFinset : Set V) (Set.toFinite _) hcard
    refine hFT.mono ?_
    intro w ⟨hwS, hwF⟩
    change w ∈ A.val - F
    rw [Multiset.mem_sub]
    have hcntA : A.val.count w = 1 :=
      Multiset.count_eq_one_of_mem A.nodup
        (Finset.mem_val.mpr ((Set.Finite.mem_toFinset _).mpr hwS))
    have hcntF : F.count w = 0 := by
      rw [Multiset.count_eq_zero]
      intro hmem
      exact hwF (Multiset.mem_toFinset.mpr hmem)
    omega
  have hle := robustPowerDominationNumber_le_of_isRobustPowerDominatingSet hR
  have henc : S.encard = (A.card : ℕ∞) := by
    rw [← (Set.toFinite S).cast_ncard_eq, Set.ncard_eq_toFinset_card S (Set.toFinite S)]
  rw [henc]
  exact Nat.cast_le.mpr hle

/-- **Observation 2.2 (3)** (`obs:comparing`): for every finite nonempty graph `G` and `k ≥ 0`,
`γ_P(G) = 1 ↔ γ̈_P^k(G) = k + 1`. -/
theorem powerDomNumber_eq_one_iff_robust [Finite V] [Nonempty V]
    (G : SimpleGraph V) (k : ℕ) :
    G.powerDomNumber = 1 ↔ robustPowerDominationNumber G k = k + 1 := by
  classical
  constructor
  · intro h1
    apply le_antisymm
    · obtain ⟨A, hA, hcard⟩ := G.exists_isPowerDominatingSet_finset_card_eq
      have hR := isRobustPowerDominatingSet_replicate_finset k hA
      have hle := robustPowerDominationNumber_le_of_isRobustPowerDominatingSet hR
      have hS_card : (A.val.bind (Multiset.replicate (k + 1))).card = (k + 1) * A.card := by
        simp [Multiset.card_bind, mul_comm]
      rw [hS_card, hcard, h1, mul_one] at hle
      exact hle
    · rw [le_robustPowerDominationNumber_iff]
      intro S hS
      obtain ⟨hkS, hEq⟩ := isRobustPowerDominatingSet_iff_card_eq.mp hS
      by_contra hlt
      have hSk : S.card = k := by omega
      have h0 := hEq S le_rfl hSk
      have hempty : {w : V | w ∈ S - S} = ∅ := by simp
      rw [hempty, isPowerDominatingSet_empty_iff] at h0
      exact not_isEmpty_of_nonempty V h0
  · intro hk1
    obtain ⟨S, hS, hScard⟩ := exists_isMinRobustPowerDominatingSet G k
    have hcard : S.card = k + 1 := hScard.trans hk1
    obtain ⟨F, R, hFR, hFcard⟩ := exists_add_eq_card_eq (by omega : k ≤ S.card)
    have hPDS := hS F R hFR (le_of_eq hFcard)
    have hrem : R.card = 1 := by
      have : F.card + R.card = S.card := by rw [← Multiset.card_add, hFR]
      omega
    have hle : G.powerDomNumber ≤ 1 := by
      have hset : {w : V | w ∈ R} = (R.toFinset : Set V) := by ext w; simp
      rw [hset] at hPDS
      calc G.powerDomNumber
          ≤ R.toFinset.card := G.powerDomNumber_le_card_of_isPowerDominatingSet hPDS
        _ ≤ R.card := Multiset.toFinset_card_le _
        _ = 1 := hrem
    have hge := G.one_le_powerDomNumber
    omega

/-- **Observation 2.3** (`obs:numpmusleqk+1`): in any minimum `k`-rPDS `S`, every vertex has
multiplicity at most `k + 1`. -/
theorem count_le_succ_of_isMinRobustPowerDominatingSet [DecidableEq V] {G : SimpleGraph V}
    {k : ℕ} {S : Multiset V} (hS : IsMinRobustPowerDominatingSet G k S) (v : V) :
    S.count v ≤ k + 1 := by
  by_contra hgt
  have hge : k + 2 ≤ S.count v := by omega
  have hvS : v ∈ S := Multiset.count_pos.mp (by omega)
  let S' : Multiset V := S.erase v
  have hS'_rPDS : IsRobustPowerDominatingSet G k S' := by
    rw [isRobustPowerDominatingSet_iff_sub]
    intro F hFS' hFk
    have hFS : F ≤ S := hFS'.trans (Multiset.erase_le v S)
    have hPDS := (isRobustPowerDominatingSet_iff_sub.mp hS.1) F hFS hFk
    have hEq : {w : V | w ∈ S' - F} = {w : V | w ∈ S - F} := by
      ext w
      simp only [Set.mem_ofPred_eq, Multiset.mem_sub, S']
      by_cases hw : w = v
      · subst hw
        rw [Multiset.count_erase_self]
        have hFcnt : F.count w ≤ k := (Multiset.count_le_card w F).trans hFk
        omega
      · rw [Multiset.count_erase_of_ne hw]
    rw [hEq]
    exact hPDS
  have hle := robustPowerDominationNumber_le_of_isRobustPowerDominatingSet hS'_rPDS
  have hcard : S'.card + 1 = S.card := by
    have h1 := Multiset.card_erase_add_one hvS
    exact h1
  rw [hS.2] at hcard
  omega

/-! ### Floor and ceiling identities (Section 2.3) -/

/-- **Proposition 2.4** (`prop:ceilfracfix`, Graham–Knuth–Patashnik Eq. 3.11):
`⌈(⌈x⌉ + m) / n⌉ = ⌈(x + m) / n⌉` for `m : ℤ`, `n > 0`, and `x : ℝ`. -/
theorem ceil_ceil_add_div_eq (m : ℤ) {n : ℕ} (hn : 0 < n) (x : ℝ) :
    ⌈((⌈x⌉ : ℝ) + m) / n⌉ = ⌈(x + m) / n⌉ := by
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  apply le_antisymm
  · rw [Int.ceil_le, div_le_iff₀ hnR]
    have h1 : (x + m) / n ≤ (⌈(x + m) / n⌉ : ℝ) := Int.le_ceil _
    rw [div_le_iff₀ hnR] at h1
    have h2 : x ≤ (⌈(x + m) / n⌉ * (n : ℤ) - m : ℤ) := by push_cast; linarith
    have h3 : ⌈x⌉ ≤ ⌈(x + m) / n⌉ * (n : ℤ) - m := Int.ceil_le.mpr h2
    have h4 : (⌈x⌉ : ℝ) ≤ (⌈(x + m) / n⌉ : ℝ) * n - m := by exact_mod_cast h3
    linarith
  · exact Int.ceil_mono (div_le_div_of_nonneg_right (add_le_add_left (Int.le_ceil x) _) hnR.le)

/-- **Proposition 2.5** (`prop:ceiltofloor`, Graham–Knuth–Patashnik Ch. 3 Problem 12):
`⌈m / n⌉ = ⌊(m - 1) / n⌋ + 1` for `m : ℤ` and `n > 0`. -/
theorem ceil_div_eq_floor_sub_one_div_add_one (m : ℤ) {n : ℕ} (hn : 0 < n) :
    ⌈(m : ℝ) / n⌉ = ⌊((m : ℝ) - 1) / n⌋ + 1 := by
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  set k : ℤ := ⌊((m : ℝ) - 1) / n⌋
  have hk1 : (k : ℝ) ≤ ((m : ℝ) - 1) / n := Int.floor_le _
  have hk2 : ((m : ℝ) - 1) / n < (k : ℝ) + 1 := Int.lt_floor_add_one _
  rw [le_div_iff₀ hnR] at hk1
  rw [div_lt_iff₀ hnR] at hk2
  have h1 : (k : ℤ) * n ≤ m - 1 := by exact_mod_cast hk1
  have h2 : m - 1 < (k + 1) * (n : ℤ) := by
    have : ((m - 1 : ℤ) : ℝ) < (((k + 1) * (n : ℤ) : ℤ) : ℝ) := by push_cast; linarith
    exact_mod_cast this
  have hlow : (k : ℝ) < (m : ℝ) / n := by
    rw [lt_div_iff₀ hnR]
    have : ((k * (n : ℤ) : ℤ) : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : k * n < m)
    simpa using this
  have hhigh : (m : ℝ) / n ≤ (k + 1 : ℤ) := by
    rw [div_le_iff₀ hnR]
    have : (m : ℝ) ≤ (((k + 1) * (n : ℤ) : ℤ) : ℝ) := by
      exact_mod_cast (by omega : m ≤ (k + 1) * n)
    simpa using this
  apply le_antisymm
  · exact Int.ceil_le.mpr hhigh
  · have hlt : k < ⌈(m : ℝ) / n⌉ := by
      have : (k : ℝ) < (⌈(m : ℝ) / n⌉ : ℝ) := lt_of_lt_of_le hlow (Int.le_ceil _)
      exact_mod_cast this
    omega

/-- **Proposition 2.6** (`prop:ceilneg`, Graham–Knuth–Patashnik Eq. 3.4):
`⌈-x⌉ = -⌊x⌋` for every `x : ℝ`. -/
theorem ceil_neg_eq_neg_floor (x : ℝ) : ⌈-x⌉ = -⌊x⌋ :=
  Int.ceil_neg

/-- **Proposition 2.7** (`prop:ceilfuncbound`): `⌈x⌉ + ⌈y⌉ - 1 ≤ ⌈x + y⌉` for all `x, y : ℝ`. -/
theorem ceil_add_ceil_sub_one_le (x y : ℝ) : ⌈x⌉ + ⌈y⌉ - 1 ≤ ⌈x + y⌉ := by
  have hx : (⌈x⌉ : ℝ) - 1 < x := Int.ceil_lt_add_one x |> fun h ↦ by linarith
  have hy : (⌈y⌉ : ℝ) - 1 < y := Int.ceil_lt_add_one y |> fun h ↦ by linarith
  have hsum : ((⌈x⌉ + ⌈y⌉ - 2 : ℤ) : ℝ) < (⌈x + y⌉ : ℝ) := by
    push_cast
    linarith [Int.le_ceil (x + y)]
  have hint : ⌈x⌉ + ⌈y⌉ - 2 < ⌈x + y⌉ := by exact_mod_cast hsum
  omega

/-- **Corollary 2.8** (`cor:ceilfuncmultbound`): `a * ⌈x⌉ ≤ ⌈a * x⌉ + a - 1` for `a ≥ 1`. -/
theorem nat_mul_ceil_le_ceil_mul (x : ℝ) {a : ℕ} (ha : 1 ≤ a) :
    (a : ℤ) * ⌈x⌉ ≤ ⌈(a : ℝ) * x⌉ + (a : ℤ) - 1 := by
  induction a, ha using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    have hstep := ceil_add_ceil_sub_one_le ((m : ℝ) * x) x
    have hmul : ((m + 1 : ℕ) : ℝ) * x = (m : ℝ) * x + x := by push_cast; ring
    rw [hmul]
    push_cast
    linarith

/-! ### Introductory example: Star on 16 vertices (`S_{16}`, Figure 1) -/

/-- **Section 1 Example** (`fig:starmulti`): `γ̈_P^1(S_{16}) = 2`. -/
theorem robustPowerDominationNumber_star16 :
    robustPowerDominationNumber (starGraph (0 : Fin 16)) 1 = 2 := by
  have h1 : (starGraph (0 : Fin 16)).powerDomNumber = 1 :=
    powerDomNumber_starGraph (0 : Fin 16)
  exact (powerDomNumber_eq_one_iff_robust (starGraph (0 : Fin 16)) 1).mp h1

/-- **Section 1 Example** (`fig:starmulti`): `γ_P^1(S_{16}) = 15`. -/
theorem faultTolerantPowerDominationNumber_star16 :
    faultTolerantPowerDominationNumber (starGraph (0 : Fin 16)) 1 = 15 := by
  classical
  set G : SimpleGraph (Fin 16) := starGraph (0 : Fin 16)
  have hleaf_pds : ∀ A : Set (Fin 16), 0 ∉ A →
      (G.IsPowerDominatingSet A ↔ 14 ≤ A.ncard) := by
    intro A h0A
    have hclosed_iff : ∀ u v : Fin 16, u ≠ 0 → v ≠ 0 → u ≠ v → u ∉ A → v ∉ A →
        ¬ G.IsPowerDominatingSet A := by
      intro u v hu0 hv0 huv huA hvA hPDS
      by_cases hAe : A = ∅
      · rw [hAe, isPowerDominatingSet_empty_iff] at hPDS
        exact hPDS.false 0
      · have hB : G.setClosedNeighborSet A = A ∪ {0} := by
          ext x
          rw [mem_setClosedNeighborSet]
          by_cases hx0 : x = 0
          · subst hx0
            obtain ⟨a, ha⟩ := Set.nonempty_iff_ne_empty.mpr hAe
            have ha0 : a ≠ 0 := fun h ↦ h0A (h ▸ ha)
            simp only [Set.mem_union, Set.mem_singleton_iff, or_true, iff_true]
            exact Or.inr ⟨a, ha, by simp [G, starGraph_adj, ha0]⟩
          · simp only [Set.mem_union, Set.mem_singleton_iff, hx0, or_false]
            refine ⟨fun h ↦ h.elim id ?_, Or.inl⟩
            rintro ⟨w, hw, hadj⟩
            rw [starGraph_adj] at hadj
            rcases hadj.2 with rfl | rfl
            · exact absurd hw h0A
            · exact absurd rfl hx0
        have hfix : G.zeroForcingStep (A ∪ {0}) = A ∪ {0} := by
          apply Set.Subset.antisymm _ (subset_zeroForcingStep G _)
          intro y hy
          rw [mem_zeroForcingStep] at hy
          rcases hy with hy | ⟨x, hx⟩
          · exact hy
          · obtain ⟨_, hyB, hxy, huniq⟩ := (zeroForces_iff G _ x y).mp hx
            rw [starGraph_adj] at hxy
            rcases hxy.2 with rfl | rfl
            · have h1 := huniq u (by simp [G, starGraph_adj, hu0.symm]) (by simp [huA, hu0])
              have h2 := huniq v (by simp [G, starGraph_adj, hv0.symm]) (by simp [hvA, hv0])
              exact absurd (h1.trans h2.symm) huv
            · exact absurd (Or.inr rfl) hyB
        have hcl : G.zeroForcingClosure (A ∪ {0}) = A ∪ {0} := by
          rw [← zeroForcingStep_iterate_natCard_eq_zeroForcingClosure]
          have hiter : ∀ t, (G.zeroForcingStep)^[t] (A ∪ {0}) = A ∪ {0} := by
            intro t; induction t with
            | zero => rfl
            | succ t ih => rw [Function.iterate_succ_apply', ih, hfix]
          exact hiter _
        rw [isPowerDominatingSet_iff_isZeroForcingSet, isZeroForcingSet_iff, hB, hcl] at hPDS
        have : u ∈ A ∪ {0} := by rw [hPDS]; trivial
        simp [huA, hu0] at this
    constructor
    · intro hPDS
      by_contra hlt
      let U : Finset (Fin 16) := Finset.univ.filter (fun x : Fin 16 ↦ x ≠ 0 ∧ x ∉ A)
      have hUcard : 2 ≤ U.card := by
        have hsub : A ⊆ (Finset.univ.erase (0 : Fin 16) : Set (Fin 16)) := by
          intro x hx; simp [show x ≠ 0 from fun h ↦ h0A (h ▸ hx)]
        have hUeq : (U : Set (Fin 16)) =
            (Finset.univ.erase (0 : Fin 16) : Set (Fin 16)) \ A := by
          ext x; simp [U]
        have h1 : U.card = ((Finset.univ.erase (0 : Fin 16) : Set (Fin 16)) \ A).ncard := by
          rw [← hUeq, Set.ncard_coe_finset]
        rw [Set.ncard_sdiff hsub (Set.toFinite _), Set.ncard_coe_finset,
          Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin] at h1
        omega
      obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp (by omega : 1 < U.card)
      exact hclosed_iff u v (Finset.mem_filter.mp hu).2.1 (Finset.mem_filter.mp hv).2.1 huv
        (Finset.mem_filter.mp hu).2.2 (Finset.mem_filter.mp hv).2.2 hPDS
    · intro h14
      obtain ⟨a, ha⟩ := Set.nonempty_of_ncard_ne_zero (by omega : A.ncard ≠ 0)
      have ha0 : a ≠ 0 := fun h ↦ h0A (h ▸ ha)
      rw [isPowerDominatingSet_iff_isZeroForcingSet, isZeroForcingSet_iff]
      apply Set.eq_univ_of_forall
      intro x
      by_cases hx0 : x = 0
      · subst hx0
        exact subset_zeroForcingClosure G _
          ((mem_setClosedNeighborSet G A 0).mpr (Or.inr ⟨a, ha, by simp [G, starGraph_adj, ha0]⟩))
      · by_cases hxA : x ∈ A
        · exact subset_zeroForcingClosure G _ ((mem_setClosedNeighborSet G A x).mpr (Or.inl hxA))
        · apply zeroForcingStep_subset_zeroForcingClosure
          rw [mem_zeroForcingStep]
          have h0B : (0 : Fin 16) ∈ G.setClosedNeighborSet A :=
            (mem_setClosedNeighborSet G A 0).mpr (Or.inr ⟨a, ha, by simp [G, starGraph_adj, ha0]⟩)
          have hxB : x ∉ G.setClosedNeighborSet A := by
            intro hmem
            rw [mem_setClosedNeighborSet] at hmem
            rcases hmem with h | ⟨w, hw, hadj⟩
            · exact hxA h
            · rw [starGraph_adj] at hadj
              rcases hadj.2 with rfl | rfl
              · exact h0A hw
              · exact hx0 rfl
          refine Or.inr ⟨0, (zeroForces_iff _ _ _ _).mpr
            ⟨h0B, hxB, by simp [G, starGraph_adj, Ne.symm hx0], ?_⟩⟩
          intro w hadj hw
          by_contra hwx
          have hw0 : w ≠ 0 := (starGraph_adj.mp hadj).1.symm
          have hwA : w ∉ A := fun h ↦ hw ((mem_setClosedNeighborSet G A w).mpr (Or.inl h))
          have hsub : A ⊆ (Set.univ : Set (Fin 16)) \ ({0, x, w} : Set (Fin 16)) := by
            intro z hz
            refine ⟨Set.mem_univ z, ?_⟩
            rintro (rfl | rfl | rfl)
            · exact h0A hz
            · exact hxA hz
            · exact hwA hz
          have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
          have h3 : ({0, x, w} : Set (Fin 16)).ncard = 3 := by
            rw [Set.ncard_insert_of_notMem, Set.ncard_insert_of_notMem, Set.ncard_singleton]
            · exact fun h ↦ hwx (Set.mem_singleton_iff.mp h).symm
            · simp [Ne.symm hx0, Ne.symm hw0]
          rw [Set.ncard_sdiff (Set.subset_univ _) (Set.toFinite _), Set.ncard_univ,
            Nat.card_fin, h3] at hle
          omega
  apply le_antisymm
  · rw [faultTolerantPowerDominationNumber_def]
    let S : Set (Fin 16) := (Finset.univ.erase (15 : Fin 16) : Set (Fin 16))
    refine sInf_le ⟨S, ?_, ?_⟩
    · intro F hFfin hF1
      by_cases h0SF : (0 : Fin 16) ∈ S \ F
      · have hdom : G.IsDominatingSet (S \ F) := by
          rw [isDominatingSet_iff]
          intro u hu
          refine ⟨0, h0SF, ?_⟩
          rw [starGraph_adj]
          exact ⟨fun h ↦ hu (h ▸ h0SF), Or.inr rfl⟩
        exact hdom.isPowerDominatingSet
      · rw [hleaf_pds (S \ F) h0SF]
        have h0S : (0 : Fin 16) ∈ S := by simp [S]
        have h0F : (0 : Fin 16) ∈ F := by
          by_contra h; exact h0SF ⟨h0S, h⟩
        have hFeq : F = {0} := by
          have hsub : ({0} : Set (Fin 16)) ⊆ F := Set.singleton_subset_iff.mpr h0F
          have hcard : F.ncard = 1 := by
            have := Set.ncard_le_ncard hsub hFfin
            rw [Set.ncard_singleton] at this
            omega
          exact (Set.eq_of_subset_of_ncard_le hsub (by rw [Set.ncard_singleton, hcard]) hFfin).symm
        rw [hFeq, Set.ncard_sdiff (Set.singleton_subset_iff.mpr h0S) (Set.toFinite _),
          Set.ncard_coe_finset, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
          Fintype.card_fin, Set.ncard_singleton]
    · rw [Set.encard_coe_eq_coe_finsetCard, Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_univ, Fintype.card_fin]
      rfl
  · rw [faultTolerantPowerDominationNumber_def]
    refine le_sInf ?_
    rintro m ⟨S, hS, rfl⟩
    have h0 := hS {0} (Set.finite_singleton 0) (by simp)
    have h14 : 14 ≤ (S \ {0}).ncard := (hleaf_pds (S \ {0}) (by simp)).mp h0
    by_cases h0S : (0 : Fin 16) ∈ S
    · have hcard : S.ncard = (S \ {0}).ncard + 1 := by
        have := Set.ncard_sdiff (Set.singleton_subset_iff.mpr h0S) (Set.finite_singleton 0)
        rw [Set.ncard_singleton] at this
        have : 1 ≤ S.ncard := by
          have h1 := Set.ncard_le_ncard (Set.singleton_subset_iff.mpr h0S) (Set.toFinite S)
          simpa using h1
        omega
      rw [← (Set.toFinite S).cast_ncard_eq]
      exact_mod_cast (by omega : 15 ≤ S.ncard)
    · have hS15 : 15 ≤ S.ncard := by
        by_contra hlt
        have hS14 : S.ncard = 14 := by
          have : S \ {0} = S := Set.sdiff_singleton_eq_self h0S
          rw [this] at h14; omega
        obtain ⟨a, ha⟩ := Set.nonempty_of_ncard_ne_zero (by omega : S.ncard ≠ 0)
        have hFa := hS {a} (Set.finite_singleton a) (by simp)
        have h14' : 14 ≤ (S \ {a}).ncard := (hleaf_pds (S \ {a}) (fun h ↦ h0S h.1)).mp hFa
        have hdiff := Set.ncard_sdiff (Set.singleton_subset_iff.mpr ha) (Set.finite_singleton a)
        rw [Set.ncard_singleton] at hdiff
        omega
      rw [← (Set.toFinite S).cast_ncard_eq]
      exact_mod_cast hS15

end Papers.arxiv_2305_13430

end
