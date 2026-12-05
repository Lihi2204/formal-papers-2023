module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Harmony Morris, "On the singular pebbling
   number of a graph", arXiv:2307.08113 (v1), https://arxiv.org/abs/2307.08113v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.GraphPebbling.Defs
public import PaperLib.Combinatorics.GraphPebbling.PebblingNumber

import Mathlib.Data.Nat.ModEq

/-!
# Singular Pebbling Numbers and Preliminary Reachability Facts

Formalizes the definitions and Section 2 preliminary results from Harmony Morris,
*On the singular pebbling number of a graph* (`arXiv:2307.08113v1`):

1. **Singular pebbling definitions and blocking characterization**:
   `SingularReachable`, `IsSingularBlocking`, `IsSingularUniversal`, and
   `singularPebblingNumber` ($\pi_s(G)$), together with the Galois threshold equivalence,
   the blocking-supremum formula matching the adversarial player--opponent game formulation,
   inequality $\pi(G) \le \pi_s(G)$, graph-isomorphism invariance, and supergraph antitonicity.
2. **Preliminary facts**:
   - **Fact 2.1**: A non-isolated target vertex starting with `≥ 3` pebbles can always be
     singularly pebbled (`singularReachable_of_three_le_of_adj`,
     `singularReachable_of_three_le_of_not_isIsolated`).
   - **Fact 2.2**: From `0` pebbles at the target, `1`-reachability equals singular reachability
     (`singularReachable_iff_pebblingReachable_of_eq_zero`), so any singular-blocking
     configuration of size `≥ π(G)` must place `2` pebbles on the target unless the target is
     isolated (`eq_two_or_isIsolated_of_isSingularBlocking_of_pebblingNumber_le`,
     `exists_isSingularBlocking_of_singularPebblingNumber_ne`).
   - **Fact 2.3**: If the target holds `2` pebbles and an adjacent vertex ever becomes occupied,
     the target is singularly reachable (`singularReachable_of_eq_two_of_adj_pos`,
     `not_pebblingReachable_adj_of_isSingularBlocking_add_two`).

## Main declarations

- `Papers.arxiv_2307_08113.SingularReachable`
- `Papers.arxiv_2307_08113.IsSingularBlocking`
- `Papers.arxiv_2307_08113.IsSingularUniversal`
- `Papers.arxiv_2307_08113.singularPebblingNumber`
- `Papers.arxiv_2307_08113.singularPebblingNumber_eq_sSup_blocking_add_one`
- `Papers.arxiv_2307_08113.pebblingNumber_le_singularPebblingNumber`
- `Papers.arxiv_2307_08113.singularReachable_of_three_le_of_not_isIsolated`
- `Papers.arxiv_2307_08113.singularReachable_iff_pebblingReachable_of_eq_zero`
- `Papers.arxiv_2307_08113.exists_isSingularBlocking_of_singularPebblingNumber_ne`
- `Papers.arxiv_2307_08113.singularReachable_of_eq_two_of_adj_pos`
- `Papers.arxiv_2307_08113.not_pebblingReachable_adj_of_isSingularBlocking_add_two`

## Source correspondence

Corresponds to `main.tex` (`arXiv:2307.08113v1`):
- Section 1 (`main.tex:65-79`): `SimpleGraph.pebblingNumber`, `SingularReachable`,
  `IsSingularBlocking`, `IsSingularUniversal`, `singularPebblingNumber`, and
  `singularPebblingNumber_eq_sSup_blocking_add_one`.
- Fact  (`main.tex:83-97`):
  `singularReachable_of_three_le_of_adj`, `singularReachable_of_three_le_of_not_isIsolated`,
  `lt_three_of_isSingularBlocking_of_not_isIsolated`.
- Fact  (`main.tex:99-105`):
  `singularReachable_iff_pebblingReachable_of_eq_zero`,
  `eq_two_or_isIsolated_of_isSingularBlocking_of_pebblingNumber_le`,
  `exists_isSingularBlocking_of_singularPebblingNumber_ne`,
  `exists_optimal_isSingularBlocking_of_ne`,
  `singularPebblingNumber_eq_pebblingNumber_of_forall_blocking_zero`.
- Fact  (`main.tex:107-113`):
  `singularReachable_of_eq_two_of_adj_pos`,
  `singularReachable_add_two_of_pebblingReachable_adj`,
  `not_pebblingReachable_adj_of_isSingularBlocking_add_two`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2307_08113

open SimpleGraph

/-! ### 1. Singular Pebbling Reachability, Universal Thresholds, and Blocking Formulation -/

section SingularDefs

variable {V W : Type*}

/-- Target vertex `v` is singularly reachable from distribution `D` on `G` if some multi-step
pebbling sequence places exactly `1` pebble at `v`. -/
def SingularReachable (G : SimpleGraph V) (D : V → ℕ) (v : V) : Prop :=
  ∃ D' : V → ℕ, G.PebblingSteps D D' ∧ D' v = 1

lemma singularReachable_def (G : SimpleGraph V) (D : V → ℕ) (v : V) :
    SingularReachable G D v = (∃ D' : V → ℕ, G.PebblingSteps D D' ∧ D' v = 1) := by rfl

@[simp, grind =]
lemma singularReachable_iff {G : SimpleGraph V} {D : V → ℕ} {v : V} :
    SingularReachable G D v ↔ ∃ D' : V → ℕ, G.PebblingSteps D D' ∧ D' v = 1 := by rfl

/-- If `D` already places `1` pebble on `v`, then `v` is singularly reachable from `D`. -/
theorem singularReachable_of_eq_one {G : SimpleGraph V} {D : V → ℕ} {v : V} (hv : D v = 1) :
    SingularReachable G D v :=
  ⟨D, .refl D, hv⟩

/-- Singular reachability implies standard unit-demand (`≥ 1`) pebbling reachability. -/
theorem SingularReachable.pebblingReachable {G : SimpleGraph V} {D : V → ℕ} {v : V}
    (h : SingularReachable G D v) : G.PebblingReachable D v := by
  rcases h with ⟨D', hsteps, hv⟩
  exact ⟨D', hsteps, by omega⟩

/-- Pre-composing singular reachability with an initial multi-step pebbling sequence. -/
theorem SingularReachable.of_pebblingSteps {G : SimpleGraph V} {D D' : V → ℕ} {v : V}
    (hsteps : G.PebblingSteps D D') (hreach : SingularReachable G D' v) :
    SingularReachable G D v := by
  rcases hreach with ⟨D'', hsteps', hv⟩
  exact ⟨D'', hsteps.trans hsteps', hv⟩

/-- Supergraph monotonicity of `SingularReachable`. -/
theorem SingularReachable.mono_graph {G G' : SimpleGraph V} (hle : G ≤ G') {D : V → ℕ} {v : V}
    (h : SingularReachable G D v) : SingularReachable G' D v := by
  rcases h with ⟨D', hsteps, hv⟩
  exact ⟨D', hsteps.mono_graph hle, hv⟩

/-- Graph isomorphisms preserve and reflect singular reachability. -/
theorem singularReachable_iso_iff {G : SimpleGraph V} {G' : SimpleGraph W} (e : G ≃g G')
    {D : V → ℕ} {v : V} :
    SingularReachable G' (D ∘ e.symm) (e v) ↔ SingularReachable G D v := by
  constructor
  · rintro ⟨E', hsteps, hv⟩
    have hEq : (E' ∘ e) ∘ e.symm = E' := by ext x; simp
    refine ⟨E' ∘ e, (e.pebblingSteps_iff (D := D) (D' := E' ∘ e)).mp (by rwa [hEq]), ?_⟩
    simpa using hv
  · rintro ⟨D', hsteps, hv⟩
    exact ⟨D' ∘ e.symm, (e.pebblingSteps_iff).mpr hsteps, by simpa using hv⟩

/-- Singular-blocking configuration predicate: target `v` cannot end with exactly `1` pebble
from distribution `D` in `G`. -/
def IsSingularBlocking (G : SimpleGraph V) (D : V → ℕ) (v : V) : Prop :=
  ¬ SingularReachable G D v

lemma isSingularBlocking_def (G : SimpleGraph V) (D : V → ℕ) (v : V) :
    IsSingularBlocking G D v = ¬ SingularReachable G D v := by rfl

@[simp, grind =]
lemma isSingularBlocking_iff {G : SimpleGraph V} {D : V → ℕ} {v : V} :
    IsSingularBlocking G D v ↔ ¬ SingularReachable G D v := by rfl

/-- Every classical unit-demand blocking configuration is also singular-blocking. -/
theorem isSingularBlocking_of_isPebblingBlocking {G : SimpleGraph V} {D : V → ℕ} {v : V}
    (h : G.IsPebblingBlocking D v) : IsSingularBlocking G D v :=
  fun hs ↦ h hs.pebblingReachable

/-- Universal singular pebbling predicate at threshold `t`: every distribution of at least `t`
pebbles on finite `G` can singularly reach every target vertex `v : V`. -/
def IsSingularUniversal (G : SimpleGraph V) [Fintype V] (t : ℕ) : Prop :=
  ∀ D : V → ℕ, t ≤ pebblingSize D → ∀ v : V, SingularReachable G D v

lemma isSingularUniversal_def (G : SimpleGraph V) [Fintype V] (t : ℕ) :
    IsSingularUniversal G t =
      (∀ D : V → ℕ, t ≤ pebblingSize D → ∀ v : V, SingularReachable G D v) := by rfl

@[simp, grind =]
lemma isSingularUniversal_iff {G : SimpleGraph V} [Fintype V] {t : ℕ} :
    IsSingularUniversal G t ↔
      ∀ D : V → ℕ, t ≤ pebblingSize D → ∀ v : V, SingularReachable G D v := by rfl

/-- Upward monotonicity of `IsSingularUniversal` in the threshold `t`. -/
theorem IsSingularUniversal.mono_size {G : SimpleGraph V} [Fintype V] {t₁ t₂ : ℕ}
    (h : IsSingularUniversal G t₁) (hle : t₁ ≤ t₂) : IsSingularUniversal G t₂ :=
  fun D ht₂ v ↦ h D (hle.trans ht₂) v

/-- Universal singular pebbling at `t` implies classical universal pebbling at `t`. -/
theorem IsSingularUniversal.isPebblingUniversal {G : SimpleGraph V} [Fintype V] {t : ℕ}
    (h : IsSingularUniversal G t) : G.IsPebblingUniversal t :=
  isPebblingUniversal_iff_forall.mpr fun D hD v ↦ (h D hD.symm.le v).pebblingReachable

/-- Supergraph monotonicity of `IsSingularUniversal`. -/
theorem IsSingularUniversal.mono_graph {G G' : SimpleGraph V} [Fintype V] (hle : G ≤ G') {t : ℕ}
    (h : IsSingularUniversal G t) : IsSingularUniversal G' t :=
  fun D hD v ↦ (h D hD v).mono_graph hle

/-- Graph isomorphisms preserve and reflect `IsSingularUniversal`. -/
theorem isSingularUniversal_iso_iff {G : SimpleGraph V} {G' : SimpleGraph W} [Fintype V]
    [Fintype W] (e : G ≃g G') {t : ℕ} :
    IsSingularUniversal G t ↔ IsSingularUniversal G' t := by
  constructor
  · intro h E hE w
    have hcomp : ((E ∘ e) ∘ e.symm) = E := by ext x; simp
    have hsz : t ≤ pebblingSize (E ∘ e) := (pebblingSize_comp_equiv e.toEquiv E).symm ▸ hE
    have hreach := (singularReachable_iso_iff e (D := E ∘ e) (v := e.symm w)).mpr
      (h (E ∘ e) hsz (e.symm w))
    simpa [hcomp, e.apply_symm_apply w] using hreach
  · intro h D hD v
    have hsz : t ≤ pebblingSize (D ∘ e.symm) :=
      (pebblingSize_comp_equiv e.toEquiv.symm D).symm ▸ hD
    exact (singularReachable_iso_iff e).mp (h (D ∘ e.symm) hsz (e v))

/-- The singular pebbling number $\pi_s(G) \in \mathbb{N} \cup \{\infty\}$ of a finite simple
graph `G`: the infimum in `ℕ∞` of all `t : ℕ` such that every distribution of at least `t`
pebbles singularly reaches every target vertex. -/
noncomputable def singularPebblingNumber (G : SimpleGraph V) [Fintype V] : ℕ∞ :=
  sInf ((Nat.cast '' {t : ℕ | IsSingularUniversal G t}) : Set ℕ∞)

lemma singularPebblingNumber_def (G : SimpleGraph V) [Fintype V] :
    singularPebblingNumber G =
      sInf ((Nat.cast '' {t : ℕ | IsSingularUniversal G t}) : Set ℕ∞) := by rfl

/-- Galois connection for `singularPebblingNumber`: `singularPebblingNumber G ≤ (t : ℕ∞)` holds
iff `IsSingularUniversal G t`. -/
@[simp, grind =]
theorem singularPebblingNumber_le_coe_iff {G : SimpleGraph V} [Fintype V] {t : ℕ} :
    singularPebblingNumber G ≤ (t : ℕ∞) ↔ IsSingularUniversal G t := by
  refine ⟨fun h ↦ ?_, fun h ↦ sInf_le ⟨t, h, rfl⟩⟩
  by_contra hnot
  have hlt : singularPebblingNumber G < (t + 1 : ℕ) :=
    lt_of_le_of_lt h (Nat.cast_lt.mpr (Nat.lt_succ_self t))
  obtain ⟨x, ⟨s, hs, rfl⟩, hxs⟩ := sInf_lt_iff.mp hlt
  have hst : s ≤ t := Nat.lt_succ_iff.mp (Nat.cast_lt.mp hxs)
  exact hnot (hs.mono_size hst)

/-- Strict lower-bound characterization of `singularPebblingNumber`. -/
theorem lt_singularPebblingNumber_iff {G : SimpleGraph V} [Fintype V] {t : ℕ} :
    (t : ℕ∞) < singularPebblingNumber G ↔
      ∃ D : V → ℕ, t ≤ pebblingSize D ∧ ∃ v : V, IsSingularBlocking G D v := by
  rw [← not_le, singularPebblingNumber_le_coe_iff, isSingularUniversal_iff]
  push Not
  simp [isSingularBlocking_iff]

/-- `singularPebblingNumber G = ⊤` iff no finite `t : ℕ` satisfies `IsSingularUniversal G t`. -/
theorem singularPebblingNumber_eq_top_iff {G : SimpleGraph V} [Fintype V] :
    singularPebblingNumber G = ⊤ ↔ ∀ t : ℕ, ¬ IsSingularUniversal G t := by
  rw [singularPebblingNumber_def, sInf_eq_top]
  constructor
  · intro h t ht
    exact ENat.natCast_ne_top t (h (t : ℕ∞) ⟨t, ht, rfl⟩)
  · rintro h _ ⟨t, ht, rfl⟩
    exact absurd ht (h t)

/-- Blocking-supremum characterization of `singularPebblingNumber` on any nonempty finite graph:
$\pi_s(G)$ equals one more than the supremum in `ℕ∞` of sizes of singular-blocking
configurations. -/
theorem singularPebblingNumber_eq_sSup_blocking_add_one [Fintype V] [Nonempty V]
    (G : SimpleGraph V) :
    singularPebblingNumber G =
      sSup ((Nat.cast '' {t : ℕ | ∃ D : V → ℕ, pebblingSize D = t ∧
        ∃ v : V, IsSingularBlocking G D v}) : Set ℕ∞) + 1 := by
  let S : Set ℕ∞ := Nat.cast '' {t : ℕ | ∃ D : V → ℕ, pebblingSize D = t ∧
    ∃ v : V, IsSingularBlocking G D v}
  change singularPebblingNumber G = sSup S + 1
  have hzero_blocking : ∃ v : V, IsSingularBlocking G (0 : V → ℕ) v := by
    let v₀ : V := Classical.arbitrary V
    refine ⟨v₀, ?_⟩
    rintro ⟨D', hsteps, hv₀⟩
    rw [hsteps.eq_of_forall_lt_two (fun _ ↦ by simp)] at hv₀
    simp at hv₀
  have hzero_lt : (0 : ℕ∞) < singularPebblingNumber G := by
    rw [← Nat.cast_zero, lt_singularPebblingNumber_iff]
    exact ⟨0, Nat.zero_le _, hzero_blocking⟩
  cases hπ : singularPebblingNumber G with
  | top =>
    have hSup : sSup S = ⊤ := by
      rw [sSup_eq_top]
      intro b hb
      cases b with
      | top => exact absurd hb (lt_irrefl ⊤)
      | coe n =>
        have hlt : ((n + 1 : ℕ) : ℕ∞) < singularPebblingNumber G := by simp [hπ]
        obtain ⟨D, hsz, v, hblk⟩ := lt_singularPebblingNumber_iff.mp hlt
        refine ⟨(pebblingSize D : ℕ∞), ⟨pebblingSize D, ⟨D, rfl, v, hblk⟩, rfl⟩, ?_⟩
        exact_mod_cast Nat.lt_of_lt_of_le (Nat.lt_succ_self n) hsz
    rw [hSup, top_add]
  | coe m =>
    have hm_pos : 1 ≤ m := by
      rw [hπ] at hzero_lt
      exact_mod_cast hzero_lt
    have hm_univ : IsSingularUniversal G m :=
      singularPebblingNumber_le_coe_iff.mp hπ.le
    have hpred_lt : ((m - 1 : ℕ) : ℕ∞) < singularPebblingNumber G := by
      rw [hπ]
      exact_mod_cast Nat.sub_lt hm_pos zero_lt_one
    obtain ⟨D, hsz_ge, v, hblk⟩ := lt_singularPebblingNumber_iff.mp hpred_lt
    have hsz_lt : pebblingSize D < m := by
      by_contra hge
      exact hblk (hm_univ D (Nat.le_of_not_lt hge) v)
    have hsz_eq : pebblingSize D = m - 1 := by omega
    have hm_pred_mem : ((m - 1 : ℕ) : ℕ∞) ∈ S :=
      ⟨m - 1, ⟨D, hsz_eq, v, hblk⟩, rfl⟩
    have hSup_le : sSup S ≤ ((m - 1 : ℕ) : ℕ∞) := by
      refine sSup_le ?_
      rintro _ ⟨t, ⟨D', rfl, v', hblk'⟩, rfl⟩
      have hlt : pebblingSize D' < m := by
        by_contra hge
        exact hblk' (hm_univ D' (Nat.le_of_not_lt hge) v')
      exact_mod_cast Nat.le_sub_one_of_lt hlt
    have hSup_eq : sSup S = ((m - 1 : ℕ) : ℕ∞) := le_antisymm hSup_le (le_sSup hm_pred_mem)
    rw [hSup_eq]
    exact_mod_cast (Nat.sub_add_cancel hm_pos).symm

/-- For every finite simple graph `G`, $\pi(G) \le \pi_s(G)$. -/
theorem pebblingNumber_le_singularPebblingNumber [Fintype V] (G : SimpleGraph V) :
    G.pebblingNumber ≤ singularPebblingNumber G := by
  cases h : singularPebblingNumber G with
  | top => exact le_top
  | coe t =>
    rw [pebblingNumber_le_coe_iff]
    exact (singularPebblingNumber_le_coe_iff.mp h.le).isPebblingUniversal

/-- On an empty vertex type `[IsEmpty V]`, `singularPebblingNumber G = 0`. -/
@[simp]
theorem singularPebblingNumber_of_isEmpty [Fintype V] [IsEmpty V] (G : SimpleGraph V) :
    singularPebblingNumber G = 0 := by
  rw [← nonpos_iff_eq_zero]
  simpa using (singularPebblingNumber_le_coe_iff (G := G) (t := 0)).mpr fun _ _ v ↦ isEmptyElim v

/-- Supergraph antitonicity of `singularPebblingNumber`. -/
theorem singularPebblingNumber_anti_graph [Fintype V] {G G' : SimpleGraph V} (hle : G ≤ G') :
    singularPebblingNumber G' ≤ singularPebblingNumber G := by
  cases h : singularPebblingNumber G with
  | top => exact le_top
  | coe t =>
    rw [singularPebblingNumber_le_coe_iff]
    exact (singularPebblingNumber_le_coe_iff.mp h.le).mono_graph hle

/-- Graph isomorphism invariance of `singularPebblingNumber`. -/
theorem singularPebblingNumber_iso_eq [Fintype V] [Fintype W] {G : SimpleGraph V}
    {G' : SimpleGraph W} (e : G ≃g G') :
    singularPebblingNumber G = singularPebblingNumber G' := by
  simp only [singularPebblingNumber_def, isSingularUniversal_iso_iff e]

end SingularDefs

/-! ### 2. Preliminary Results (Facts 2.1–2.3) -/

section PreliminaryResults

variable {V : Type*}

/-- If `v` has an adjacent vertex `w` in `G` and begins with `3 ≤ D v` pebbles, then `v` is
singularly reachable from `D` in `G`. -/
theorem singularReachable_of_three_le_of_adj {G : SimpleGraph V} {D : V → ℕ} {v w : V}
    (hadj : G.Adj v w) (hv : 3 ≤ D v) : SingularReachable G D v := by
  classical
  let k : ℕ := D v / 2
  have hk : 1 ≤ k := by omega
  let D₀ : V → ℕ := Function.update D v (D v - 2 * k)
  have hD_eq : D = D₀ + pebblingSingleStack v (2 * k) := funext fun z ↦ by
    obtain rfl | hzv := eq_or_ne z v
    · simp only [D₀, Pi.add_apply, Function.update_self, pebblingSingleStack_self]
      omega
    · simp only [D₀, Pi.add_apply, Function.update_of_ne hzv, pebblingSingleStack_of_ne _ hzv,
        add_zero]
  have hmove : G.PebblingSteps D (D₀ + pebblingSingleStack w k) := by
    rw [hD_eq]
    exact (PebblingSteps.pebblingSingleStack_adj hadj k).add_left D₀
  rcases Nat.mod_two_eq_zero_or_one (D v) with heven | hodd
  · have h2k : 2 * k = D v := by omega
    have hk2 : 2 ≤ k := by omega
    let D₁ : V → ℕ := D₀ + pebblingSingleStack w k
    have hD₁_v : D₁ v = 0 := by
      simp only [D₁, D₀, Pi.add_apply, Function.update_self,
        pebblingSingleStack_of_ne k hadj.ne, add_zero]
      omega
    have hD₁_w : 2 ≤ D₁ w := by
      simp only [D₁, D₀, Pi.add_apply, Function.update_of_ne hadj.ne.symm,
        pebblingSingleStack_self]
      omega
    have hstep : G.PebblingStep D₁ (pebblingMove D₁ w v) :=
      pebblingStep_pebblingMove hadj.symm hD₁_w
    refine ⟨pebblingMove D₁ w v, hmove.tail hstep, ?_⟩
    simp only [pebblingMove_apply_target, hD₁_v]
  · refine ⟨D₀ + pebblingSingleStack w k, hmove, ?_⟩
    simp only [D₀, Pi.add_apply, Function.update_self, pebblingSingleStack_of_ne k hadj.ne,
      add_zero]
    omega

/-- If `v` is not isolated in `G` and `3 ≤ D v`, then `v` is singularly reachable from `D` in
`G`. -/
theorem singularReachable_of_three_le_of_not_isIsolated {G : SimpleGraph V} {D : V → ℕ} {v : V}
    (hiso : ¬ G.IsIsolated v) (hv : 3 ≤ D v) : SingularReachable G D v := by
  obtain ⟨w, hadj⟩ := exists_adj_iff_not_isIsolated.mpr hiso
  exact singularReachable_of_three_le_of_adj hadj hv

/-- In any singular-blocking configuration `(D, v)` on a non-isolated vertex `v`, the target
starts with strictly fewer than `3` pebbles. -/
theorem lt_three_of_isSingularBlocking_of_not_isIsolated {G : SimpleGraph V} {D : V → ℕ} {v : V}
    (hblk : IsSingularBlocking G D v) (hiso : ¬ G.IsIsolated v) : D v < 3 := by
  by_contra hle
  exact hblk (singularReachable_of_three_le_of_not_isIsolated hiso (Nat.le_of_not_lt hle))

private lemma singularReachable_of_pebblingSteps_of_eq_zero {G : SimpleGraph V} {D D' : V → ℕ}
    {v : V} (hsteps : G.PebblingSteps D D') :
    D v = 0 → 1 ≤ D' v → SingularReachable G D v := by
  induction hsteps using PebblingSteps.tail_induction_on with
  | refl =>
    intro h0 h1
    omega
  | @tail D₁ D₂ hinit hstep ih =>
    intro h0 h1
    rcases Nat.eq_zero_or_pos (D₁ v) with hD₁_0 | hD₁_pos
    · have hle : D₂ v ≤ D₁ v + 1 := hstep.apply_le_add_one v
      exact ⟨D₂, hinit.tail hstep, by omega⟩
    · exact ih h0 hD₁_pos

/-- If `D v = 0`, then `v` is singularly reachable from `D` in `G` if and only if `v` is
`1`-reachable from `D` in `G`. -/
theorem singularReachable_iff_pebblingReachable_of_eq_zero {G : SimpleGraph V} {D : V → ℕ}
    {v : V} (hv : D v = 0) :
    SingularReachable G D v ↔ G.PebblingReachable D v := by
  refine ⟨fun h ↦ h.pebblingReachable, fun ⟨D', hsteps, h1⟩ ↦ ?_⟩
  exact singularReachable_of_pebblingSteps_of_eq_zero hsteps hv h1

/-- Every singular-blocking configuration `(D, v)` on a finite graph `G` of size at least
`G.pebblingNumber` satisfies `D v = 2` or `G.IsIsolated v`. -/
theorem eq_two_or_isIsolated_of_isSingularBlocking_of_pebblingNumber_le {G : SimpleGraph V}
    [Fintype V] {D : V → ℕ} {v : V} (hblk : IsSingularBlocking G D v)
    (hsz : G.pebblingNumber ≤ (pebblingSize D : ℕ∞)) :
    D v = 2 ∨ G.IsIsolated v := by
  by_cases hiso : G.IsIsolated v
  · exact Or.inr hiso
  · left
    have hlt3 : D v < 3 := lt_three_of_isSingularBlocking_of_not_isIsolated hblk hiso
    have hne1 : D v ≠ 1 := fun h1 ↦ hblk (singularReachable_of_eq_one h1)
    have hne0 : D v ≠ 0 := fun h0 ↦ by
      have huniv : G.IsPebblingUniversal (pebblingSize D) :=
        pebblingNumber_le_coe_iff.mp hsz
      have hreach : G.PebblingReachable D v :=
        isPebblingUniversal_iff_forall.mp huniv D rfl v
      exact hblk ((singularReachable_iff_pebblingReachable_of_eq_zero h0).mpr hreach)
    omega

/-- If $\pi_s(G) \ne \pi(G)$, then $\pi(G) < \pi_s(G)$ and there exists a singular-blocking
configuration `(D, v)` of size at least $\pi(G)$ satisfying `D v = 2 ∨ G.IsIsolated v`. -/
theorem exists_isSingularBlocking_of_singularPebblingNumber_ne [Fintype V] (G : SimpleGraph V)
    (hne : singularPebblingNumber G ≠ G.pebblingNumber) :
    G.pebblingNumber < singularPebblingNumber G ∧
      ∃ D : V → ℕ, ∃ v : V, G.pebblingNumber ≤ (pebblingSize D : ℕ∞) ∧
        IsSingularBlocking G D v ∧ (D v = 2 ∨ G.IsIsolated v) := by
  have hlt : G.pebblingNumber < singularPebblingNumber G :=
    lt_of_le_of_ne (pebblingNumber_le_singularPebblingNumber G) hne.symm
  cases hπ : G.pebblingNumber with
  | top =>
    rw [hπ] at hlt
    exact absurd hlt (not_lt_of_ge le_top)
  | coe m =>
    have hm_lt : (m : ℕ∞) < singularPebblingNumber G := hπ ▸ hlt
    obtain ⟨D, hsz, v, hblk⟩ := lt_singularPebblingNumber_iff.mp hm_lt
    have hsz_enat : G.pebblingNumber ≤ (pebblingSize D : ℕ∞) := by
      rw [hπ]
      exact_mod_cast hsz
    rw [← hπ]
    exact ⟨hlt, D, v, hsz_enat, hblk,
      eq_two_or_isIsolated_of_isSingularBlocking_of_pebblingNumber_le hblk hsz_enat⟩

/-- Whenever $\pi_s(G) \ne \pi(G)$ and $\pi_s(G) < \infty$, there exists a maximum-size
singular-blocking configuration `(D, v)` attaining `|D| + 1 = π_s(G)`, and every such
configuration satisfies `D v = 2 ∨ G.IsIsolated v`. -/
theorem exists_optimal_isSingularBlocking_of_ne [Fintype V] (G : SimpleGraph V)
    (hne : singularPebblingNumber G ≠ G.pebblingNumber)
    (hfin : singularPebblingNumber G < ⊤) :
    (∃ D : V → ℕ, ∃ v : V, (pebblingSize D : ℕ∞) + 1 = singularPebblingNumber G ∧
      IsSingularBlocking G D v) ∧
    (∀ D : V → ℕ, ∀ v : V, (pebblingSize D : ℕ∞) + 1 = singularPebblingNumber G →
      IsSingularBlocking G D v → D v = 2 ∨ G.IsIsolated v) := by
  have hlt_pi : G.pebblingNumber < singularPebblingNumber G :=
    lt_of_le_of_ne (pebblingNumber_le_singularPebblingNumber G) hne.symm
  cases hπs : singularPebblingNumber G with
  | top =>
    rw [hπs] at hfin
    exact absurd hfin (lt_irrefl ⊤)
  | coe n =>
    have hn_pos : 1 ≤ n := by
      have hz : (0 : ℕ∞) < (n : ℕ∞) :=
        hπs ▸ lt_of_le_of_lt (bot_le : (0 : ℕ∞) ≤ G.pebblingNumber) hlt_pi
      exact_mod_cast hz
    have hpred : ((n - 1 : ℕ) : ℕ∞) < singularPebblingNumber G := by
      rw [hπs]
      exact_mod_cast Nat.sub_lt hn_pos zero_lt_one
    obtain ⟨D₀, hsz₀, v₀, hblk₀⟩ := lt_singularPebblingNumber_iff.mp hpred
    have huniv : IsSingularUniversal G n := singularPebblingNumber_le_coe_iff.mp hπs.le
    have hlt_n : pebblingSize D₀ < n := by
      by_contra hge
      exact hblk₀ (huniv D₀ (Nat.le_of_not_lt hge) v₀)
    have hD₀_eq : (pebblingSize D₀ : ℕ∞) + 1 = (n : ℕ∞) := by
      exact_mod_cast (by omega : pebblingSize D₀ + 1 = n)
    refine ⟨⟨D₀, v₀, hD₀_eq, hblk₀⟩, fun D v hsz hblk ↦ ?_⟩
    have hpi_le : G.pebblingNumber ≤ (pebblingSize D : ℕ∞) := by
      cases hπ : G.pebblingNumber with
      | top =>
        rw [hπ, hπs] at hlt_pi
        exact absurd hlt_pi (not_lt_of_ge le_top)
      | coe m =>
        rw [hπ, hπs] at hlt_pi
        have hmn : m < n := Nat.cast_lt.mp hlt_pi
        have hDn : pebblingSize D + 1 = n := by exact_mod_cast hsz
        exact_mod_cast (by omega : m ≤ pebblingSize D)
    exact eq_two_or_isIsolated_of_isSingularBlocking_of_pebblingNumber_le hblk hpi_le

/-- If every singular-blocking configuration of size at least $\pi(G)$ can be replaced by a
singular-blocking configuration of at least the same size with `0` pebbles on its target vertex,
then $\pi_s(G) = \pi(G)$. -/
theorem singularPebblingNumber_eq_pebblingNumber_of_forall_blocking_zero [Fintype V]
    (G : SimpleGraph V)
    (hrep : ∀ D : V → ℕ, ∀ v : V, G.pebblingNumber ≤ (pebblingSize D : ℕ∞) →
      IsSingularBlocking G D v →
      ∃ D' : V → ℕ, ∃ v' : V, pebblingSize D ≤ pebblingSize D' ∧ D' v' = 0 ∧
        IsSingularBlocking G D' v') :
    singularPebblingNumber G = G.pebblingNumber := by
  by_contra hne
  obtain ⟨_, D, v, hsz, hblk, _⟩ :=
    exists_isSingularBlocking_of_singularPebblingNumber_ne G hne
  obtain ⟨D', v', hle, hv'0, hblk'⟩ := hrep D v hsz hblk
  have hle_pi : G.pebblingNumber ≤ (pebblingSize D' : ℕ∞) :=
    hsz.trans (Nat.cast_le.mpr hle)
  have huniv : G.IsPebblingUniversal (pebblingSize D') :=
    pebblingNumber_le_coe_iff.mp hle_pi
  have hreach : G.PebblingReachable D' v' :=
    isPebblingUniversal_iff_forall.mp huniv D' rfl v'
  exact hblk' ((singularReachable_iff_pebblingReachable_of_eq_zero hv'0).mpr hreach)

/-- If target `v` currently holds `2` pebbles and an adjacent vertex `w` holds at least `1`
pebble, then moving the two pebbles off `v` to `w` and back places `1` pebble on `v`. -/
theorem singularReachable_of_eq_two_of_adj_pos {G : SimpleGraph V} {D : V → ℕ} {v w : V}
    (hv : D v = 2) (hadj : G.Adj v w) (hw : 1 ≤ D w) : SingularReachable G D v := by
  classical
  let D₁ : V → ℕ := pebblingMove D v w
  have hstep₁ : G.PebblingStep D D₁ := pebblingStep_pebblingMove hadj (by omega)
  have hD₁_v : D₁ v = 0 := by
    simp only [D₁, pebblingMove_apply_source D hadj.ne, hv]
  have hD₁_w : 2 ≤ D₁ w := by
    simp only [D₁, pebblingMove_apply_target]
    omega
  let D₂ : V → ℕ := pebblingMove D₁ w v
  have hstep₂ : G.PebblingStep D₁ D₂ := pebblingStep_pebblingMove hadj.symm hD₁_w
  refine ⟨D₂, (PebblingSteps.single hstep₁).tail hstep₂, ?_⟩
  simp only [D₂, pebblingMove_apply_target, hD₁_v]

/-- If some neighbor `w` of `v` is `1`-reachable from `D₀`, then `v` is singularly reachable
from `D₀ + pebblingSingleStack v 2`. -/
theorem singularReachable_add_two_of_pebblingReachable_adj {G : SimpleGraph V} {D₀ : V → ℕ}
    {v w : V} (hadj : G.Adj v w) (hw : G.PebblingReachable D₀ w) :
    SingularReachable G (D₀ + pebblingSingleStack v 2) v := by
  rcases hw with ⟨D₀', hsteps, hD₀'w⟩
  have hsteps' : G.PebblingSteps (D₀ + pebblingSingleStack v 2) (D₀' + pebblingSingleStack v 2) :=
    hsteps.add_right (pebblingSingleStack v 2)
  refine SingularReachable.of_pebblingSteps hsteps' ?_
  rcases Nat.eq_zero_or_pos (D₀' v) with hv0 | hvpos
  · apply singularReachable_of_eq_two_of_adj_pos _ hadj
    · simp only [Pi.add_apply, pebblingSingleStack_of_ne 2 hadj.ne.symm, add_zero]
      exact hD₀'w
    · simp only [Pi.add_apply, pebblingSingleStack_self, hv0, zero_add]
  · refine singularReachable_of_three_le_of_adj hadj ?_
    simp only [Pi.add_apply, pebblingSingleStack_self]
    omega

/-- If `D₀ + pebblingSingleStack v 2` is singular-blocking for target `v`, then no neighbor `w`
of `v` is `1`-reachable from `D₀`. -/
theorem not_pebblingReachable_adj_of_isSingularBlocking_add_two {G : SimpleGraph V}
    {D₀ : V → ℕ} {v : V} (hblk : IsSingularBlocking G (D₀ + pebblingSingleStack v 2) v) :
    ∀ w : V, G.Adj v w → ¬ G.PebblingReachable D₀ w :=
  fun _ hadj hreach ↦ hblk (singularReachable_add_two_of_pebblingReachable_adj hadj hreach)

end PreliminaryResults

end Papers.arxiv_2307_08113
