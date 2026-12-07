module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liao Qianfen, Liu Weijun, Zhang Pengli,
   "Some properties of generalized Cayley graphs", arXiv:2310.19370,
   https://arxiv.org/abs/2310.19370. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_19370.GenCayleyGraph

/-!
# Even-Length Walks and Connected Components in Generalized Cayley Graphs

This module develops the walk-parity and subgroup-closure machinery for generalized Cayley graphs
`genCayleyGraph α S` (`GC(G, S, α)`), identifying length-two walks with `S⁻¹ * S`, the even-walk
equivalence class `Θ` of `1` with `⟨S⁻¹ * S⟩`, the automorphism image `α(⟨S⁻¹ * S⟩) = ⟨S * S⁻¹⟩`,
and the connected component of `1` with `⟨S⁻¹ * S⟩ ∪ ⟨S * S⁻¹⟩ * {s}`.

## Main declarations

* **Length-two walks and `Cay(G, S⁻¹ * S)`**:
  `Papers.«arxiv-2310.19370».genCayleyGraph_empty`,
  `Papers.«arxiv-2310.19370».IsGenCayleySet.inv_mul_mem_inv_mul_self_iff_exists_walk_two`,
  `Papers.«arxiv-2310.19370».IsGenCayleySet.mulCayley_inv_mul_self_adj_iff_exists_walk_two`.
* **Even-walk equivalence relation, class `Θ` of `1`, and index bound**:
  `Papers.«arxiv-2310.19370».genCayleyEvenWalkRel`,
  `Papers.«arxiv-2310.19370».equivalence_genCayleyEvenWalkRel`,
  `Papers.«arxiv-2310.19370».genCayleyEvenWalkSetoid`,
  `Papers.«arxiv-2310.19370».genCayleyEvenClassOne`,
  `Papers.«arxiv-2310.19370».IsGenCayleySet.genCayleyEvenWalkRel_iff_inv_mul_mem_closure`,
  `Papers.«arxiv-2310.19370».IsGenCayleySet.genCayleyEvenClassOne_eq_closure`,
  `Papers.«arxiv-2310.19370».IsGenCayleySet.natCard_le_two_mul_closure_inv_mul`,
  `Papers.«arxiv-2310.19370».IsGenCayleySet.index_closure_inv_mul_le_two`,
  `Papers.«arxiv-2310.19370».IsGenCayleySet.genCayleyEvenClassOne_eq_and_natCard_le`.
* **Automorphism action on `⟨S⁻¹ * S⟩` and connected component of `1`**:
  `Papers.«arxiv-2310.19370».IsGenCayleySet.map_closure_inv_mul`,
  `Papers.«arxiv-2310.19370».IsGenCayleySet.map_closure_mul_inv`,
  `Papers.«arxiv-2310.19370».IsGenCayleySet.setOf_reachable_one_eq`,
  `Papers.«arxiv-2310.19370».IsGenCayleySet.connectedComponent_one_supp_eq`.

## Source correspondence

Corresponds to Q. Liao, W. Liu, and P.-L. Zhang, *Some properties of generalized Cayley graphs*,
`arXiv:2310.19370v2`, Section 3:

* Section 3, Proposition 3.1 (`\label{pro3.0}`):
  `genCayleyGraph_empty`,
  `IsGenCayleySet.inv_mul_mem_inv_mul_self_iff_exists_walk_two`,
  `IsGenCayleySet.mulCayley_inv_mul_self_adj_iff_exists_walk_two`.
* Section 3, even-walk equivalence relation and equivalence class $\Theta$:
  `genCayleyEvenWalkRel`, `genCayleyEvenWalkRel_def`, `genCayleyEvenWalkRel_iff`,
  `equivalence_genCayleyEvenWalkRel`, `genCayleyEvenWalkSetoid`, `genCayleyEvenWalkSetoid_def`,
  `genCayleyEvenClassOne`, `genCayleyEvenClassOne_def`, `mem_genCayleyEvenClassOne`,
  `one_mem_genCayleyEvenClassOne`.
* Section 3, Lemma 3.2 (`\label{lem3.0}`):
  `IsGenCayleySet.genCayleyEvenWalkRel_iff_inv_mul_mem_closure`,
  `IsGenCayleySet.genCayleyEvenClassOne_eq_closure`,
  `IsGenCayleySet.natCard_le_two_mul_closure_inv_mul`,
  `IsGenCayleySet.index_closure_inv_mul_le_two`,
  `IsGenCayleySet.genCayleyEvenClassOne_eq_and_natCard_le`.
* Section 3, Lemma 3.3 (`\label{lem3.1}`):
  `IsGenCayleySet.map_closure_inv_mul`,
  `IsGenCayleySet.map_closure_mul_inv`.
* Section 3, Lemma 3.4 (`\label{lem3.2}`):
  `IsGenCayleySet.setOf_reachable_one_eq`,
  `IsGenCayleySet.connectedComponent_one_supp_eq`.
-/

public section

namespace Papers.arxiv_2310_19370

open SimpleGraph
open scoped Pointwise

/-! ### 1. Length-Two Walks and `Cay(G, S⁻¹ * S)` -/

section WalkTwo

variable {G : Type*} [Group G]

/-- The generalized Cayley graph on the empty subset is the empty graph `⊥`. -/
@[simp]
theorem genCayleyGraph_empty (α : MulAut G) : genCayleyGraph α (∅ : Set G) = ⊥ := by
  ext x y
  simp [genCayleyGraph_adj']

/-- For a generalized Cayley subset `S` induced by `α`, `x⁻¹ * y ∈ S⁻¹ * S` if and only if there
exists a walk of length `2` from `x` to `y` in `genCayleyGraph α S` (including closed walks of
length `2` at `x = y` whenever `S` is nonempty). -/
theorem IsGenCayleySet.inv_mul_mem_inv_mul_self_iff_exists_walk_two {α : MulAut G} {S : Set G}
    (hS : IsGenCayleySet α S) {x y : G} :
    x⁻¹ * y ∈ S⁻¹ * S ↔ ∃ w : (genCayleyGraph α S).Walk x y, w.length = 2 := by
  constructor
  · rintro ⟨u, hu, b, hb, hub⟩
    dsimp only at hub
    have ha : u⁻¹ ∈ S := Set.mem_inv.mp hu
    set z : G := α x * α u with hz_def
    have hadj₁ : (genCayleyGraph α S).Adj x z :=
      hS.genCayleyGraph_adj_iff_exists.mpr ⟨α u, by simpa using hS.apply_inv_mem ha, rfl⟩
    have hadj₂ : (genCayleyGraph α S).Adj z y := by
      refine hS.genCayleyGraph_adj_iff_exists.mpr ⟨b, hb, ?_⟩
      calc y = x * (x⁻¹ * y) := by group
        _ = x * (u * b) := by rw [← hub]
        _ = (x * u) * b := by group
        _ = α z * b := by simp [hz_def, map_mul, hS.apply_apply]
    exact ⟨Walk.cons hadj₁ (Walk.cons hadj₂ Walk.nil), rfl⟩
  · rintro ⟨w, hw⟩
    rcases w with _ | @⟨_, z, _, hadj₁, w₁⟩
    · simp at hw
    rcases w₁ with _ | @⟨_, _, _, hadj₂, w₂⟩
    · simp at hw
    rcases w₂ with _ | @⟨_, _, _, _, w₃⟩
    · obtain ⟨s₁, hs₁, rfl⟩ := hS.genCayleyGraph_adj_iff_exists.mp hadj₁
      obtain ⟨s₂, hs₂, rfl⟩ := hS.genCayleyGraph_adj_iff_exists.mp hadj₂
      have hαs₁ : α s₁ ∈ S⁻¹ := hS.image_eq_inv ▸ ⟨s₁, hs₁, rfl⟩
      have hprod : α s₁ * s₂ ∈ S⁻¹ * S := Set.mul_mem_mul hαs₁ hs₂
      have hcalc : x⁻¹ * (α (α x * s₁) * s₂) = α s₁ * s₂ := by
        simp [map_mul, hS.apply_apply, mul_assoc]
      rwa [hcalc]
    · simp at hw

/-- For distinct vertices `x ≠ y`, adjacency in the loopless Cayley graph
`SimpleGraph.mulCayley (S⁻¹ * S)` is equivalent to the existence of a walk of length `2` from `x`
to `y` in `genCayleyGraph α S`. -/
theorem IsGenCayleySet.mulCayley_inv_mul_self_adj_iff_exists_walk_two {α : MulAut G} {S : Set G}
    (hS : IsGenCayleySet α S) {x y : G} (hxy : x ≠ y) :
    (SimpleGraph.mulCayley (S⁻¹ * S)).Adj x y ↔
      ∃ w : (genCayleyGraph α S).Walk x y, w.length = 2 := by
  rw [SimpleGraph.mulCayley_adj, ← hS.inv_mul_mem_inv_mul_self_iff_exists_walk_two]
  have hsymm : y⁻¹ * x ∈ S⁻¹ * S ↔ x⁻¹ * y ∈ S⁻¹ * S := by
    have hinv : (S⁻¹ * S)⁻¹ = S⁻¹ * S := by simp [mul_inv_rev]
    rw [← Set.inv_mem_inv, hinv]
    simp [mul_inv_rev]
  simp [hxy, hsymm]

end WalkTwo

/-! ### 2. Even-Walk Equivalence Relation and Class `Θ` -/

section EvenWalkRel

variable {G : Type*} [Group G]

/-- Two vertices `x, y : G` are related by `genCayleyEvenWalkRel α S` if there exists a walk of
even length from `x` to `y` in `genCayleyGraph α S`. -/
def genCayleyEvenWalkRel (α : MulAut G) (S : Set G) (x y : G) : Prop :=
  ∃ w : (genCayleyGraph α S).Walk x y, Even w.length

/-- Definitional equality for `genCayleyEvenWalkRel`. -/
theorem genCayleyEvenWalkRel_def (α : MulAut G) (S : Set G) (x y : G) :
    genCayleyEvenWalkRel α S x y = (∃ w : (genCayleyGraph α S).Walk x y, Even w.length) := by rfl

@[simp, grind =]
theorem genCayleyEvenWalkRel_iff {α : MulAut G} {S : Set G} {x y : G} :
    genCayleyEvenWalkRel α S x y ↔ ∃ w : (genCayleyGraph α S).Walk x y, Even w.length := Iff.rfl

/-- `genCayleyEvenWalkRel α S` is an equivalence relation on `G`. -/
theorem equivalence_genCayleyEvenWalkRel (α : MulAut G) (S : Set G) :
    Equivalence (genCayleyEvenWalkRel α S) where
  refl _ := ⟨Walk.nil, Even.zero⟩
  symm := fun ⟨w, hw⟩ ↦ ⟨w.reverse, by simpa using hw⟩
  trans := fun ⟨w₁, hw₁⟩ ⟨w₂, hw₂⟩ ↦
    ⟨w₁.append w₂, by rw [Walk.length_append]; exact hw₁.add hw₂⟩

/-- The `Setoid G` induced by `genCayleyEvenWalkRel α S`. -/
def genCayleyEvenWalkSetoid (α : MulAut G) (S : Set G) : Setoid G :=
  ⟨genCayleyEvenWalkRel α S, equivalence_genCayleyEvenWalkRel α S⟩

/-- Definitional equality for `genCayleyEvenWalkSetoid`. -/
theorem genCayleyEvenWalkSetoid_def (α : MulAut G) (S : Set G) :
    genCayleyEvenWalkSetoid α S =
      ⟨genCayleyEvenWalkRel α S, equivalence_genCayleyEvenWalkRel α S⟩ := by rfl

/-- The even-walk equivalence class `Θ` of the identity element `1 : G` in `genCayleyGraph α S`. -/
def genCayleyEvenClassOne (α : MulAut G) (S : Set G) : Set G :=
  {y : G | genCayleyEvenWalkRel α S 1 y}

/-- Definitional equality for `genCayleyEvenClassOne`. -/
theorem genCayleyEvenClassOne_def (α : MulAut G) (S : Set G) :
    genCayleyEvenClassOne α S = {y : G | genCayleyEvenWalkRel α S 1 y} := by rfl

@[simp, grind =]
theorem mem_genCayleyEvenClassOne {α : MulAut G} {S : Set G} {y : G} :
    y ∈ genCayleyEvenClassOne α S ↔ genCayleyEvenWalkRel α S 1 y := Iff.rfl

/-- The identity element `1` belongs to `genCayleyEvenClassOne α S`. -/
theorem one_mem_genCayleyEvenClassOne (α : MulAut G) (S : Set G) :
    (1 : G) ∈ genCayleyEvenClassOne α S :=
  ⟨Walk.nil, Even.zero⟩

private lemma evenWalkRel_mul_left {α : MulAut G} {S : Set G} (hS : IsGenCayleySet α S) (c : G) :
    ∀ {x y : G}, genCayleyEvenWalkRel α S x y → genCayleyEvenWalkRel α S (c * x) (c * y) := by
  intro x y ⟨w, k, hk⟩
  rw [← two_mul] at hk
  induction k generalizing x y with
  | zero =>
    have hnil : w.Nil := Walk.length_eq_zero_iff.mp hk
    cases hnil
    exact (equivalence_genCayleyEvenWalkRel α S).refl (c * x)
  | succ k ih =>
    rcases w with _ | @⟨_, u, _, hadj₁, w₁⟩
    · simp only [Walk.length_nil] at hk
      omega
    rcases w₁ with _ | @⟨_, z, _, hadj₂, w₂⟩
    · simp only [Walk.length_cons, Walk.length_nil] at hk
      omega
    have hw₂ : w₂.length = 2 * k := by
      simp only [Walk.length_cons] at hk
      omega
    have hstep : x⁻¹ * z ∈ S⁻¹ * S :=
      hS.inv_mul_mem_inv_mul_self_iff_exists_walk_two.mpr
        ⟨Walk.cons hadj₁ (Walk.cons hadj₂ Walk.nil), rfl⟩
    have hstep_c : (c * x)⁻¹ * (c * z) ∈ S⁻¹ * S := by
      have hcalc : (c * x)⁻¹ * (c * z) = x⁻¹ * z := by group
      rwa [hcalc]
    obtain ⟨w_step, hw_step⟩ :=
      hS.inv_mul_mem_inv_mul_self_iff_exists_walk_two.mp hstep_c
    have hrec : genCayleyEvenWalkRel α S (c * z) (c * y) := ih w₂ hw₂
    exact (equivalence_genCayleyEvenWalkRel α S).trans ⟨w_step, ⟨1, hw_step⟩⟩ hrec

private lemma inv_mul_mem_closure_of_evenWalkRel {α : MulAut G} {S : Set G}
    (hS : IsGenCayleySet α S) {x y : G} (h : genCayleyEvenWalkRel α S x y) :
    x⁻¹ * y ∈ Subgroup.closure (S⁻¹ * S) := by
  obtain ⟨w, k, hk⟩ := h
  rw [← two_mul] at hk
  induction k generalizing x y with
  | zero =>
    have hnil : w.Nil := Walk.length_eq_zero_iff.mp hk
    cases hnil
    simp
  | succ k ih =>
    rcases w with _ | @⟨_, u, _, hadj₁, w₁⟩
    · simp only [Walk.length_nil] at hk
      omega
    rcases w₁ with _ | @⟨_, z, _, hadj₂, w₂⟩
    · simp only [Walk.length_cons, Walk.length_nil] at hk
      omega
    have hw₂ : w₂.length = 2 * k := by
      simp only [Walk.length_cons] at hk
      omega
    have hxz : x⁻¹ * z ∈ Subgroup.closure (S⁻¹ * S) :=
      Subgroup.subset_closure <|
        hS.inv_mul_mem_inv_mul_self_iff_exists_walk_two.mpr
          ⟨Walk.cons hadj₁ (Walk.cons hadj₂ Walk.nil), rfl⟩
    have hzy : z⁻¹ * y ∈ Subgroup.closure (S⁻¹ * S) := ih w₂ hw₂
    have hmul : (x⁻¹ * z) * (z⁻¹ * y) = x⁻¹ * y := by group
    exact hmul ▸ Subgroup.mul_mem _ hxz hzy

/-- For a generalized Cayley subset `S` induced by `α`, two vertices `x` and `y` are connected by
an even-length walk in `genCayleyGraph α S` if and only if `x⁻¹ * y ∈ Subgroup.closure (S⁻¹ * S)`.
-/
theorem IsGenCayleySet.genCayleyEvenWalkRel_iff_inv_mul_mem_closure {α : MulAut G} {S : Set G}
    (hS : IsGenCayleySet α S) {x y : G} :
    genCayleyEvenWalkRel α S x y ↔ x⁻¹ * y ∈ Subgroup.closure (S⁻¹ * S) := by
  refine ⟨inv_mul_mem_closure_of_evenWalkRel hS, fun hmem ↦ ?_⟩
  suffices h1 : ∀ g ∈ Subgroup.closure (S⁻¹ * S), genCayleyEvenWalkRel α S 1 g by
    have htr := evenWalkRel_mul_left hS x (h1 (x⁻¹ * y) hmem)
    have hmul : x * (x⁻¹ * y) = y := by group
    simpa [hmul] using htr
  intro g hg
  induction hg using Subgroup.closure_induction with
  | mem u hu =>
    obtain ⟨w, hw⟩ :=
      (hS.inv_mul_mem_inv_mul_self_iff_exists_walk_two (x := 1) (y := u)).mp (by simpa using hu)
    exact ⟨w, ⟨1, hw⟩⟩
  | one => exact one_mem_genCayleyEvenClassOne α S
  | mul u v _ _ hu hv =>
    have htr := evenWalkRel_mul_left hS u hv
    rw [mul_one] at htr
    exact (equivalence_genCayleyEvenWalkRel α S).trans hu htr
  | inv u _ hu =>
    have htr := evenWalkRel_mul_left hS u⁻¹ hu
    rw [mul_one, inv_mul_cancel] at htr
    exact (equivalence_genCayleyEvenWalkRel α S).symm htr

/-- For any generalized Cayley subset `S` induced by `α`, the even-walk equivalence class of `1`
coincides with the subgroup `Subgroup.closure (S⁻¹ * S)`. -/
theorem IsGenCayleySet.genCayleyEvenClassOne_eq_closure {α : MulAut G} {S : Set G}
    (hS : IsGenCayleySet α S) :
    genCayleyEvenClassOne α S = (Subgroup.closure (S⁻¹ * S) : Set G) := by
  ext y
  simpa [mem_genCayleyEvenClassOne] using
    hS.genCayleyEvenWalkRel_iff_inv_mul_mem_closure (x := 1)

end EvenWalkRel

/-! ### 3. Index Bound for `⟨S⁻¹ * S⟩` under Connectedness -/

section ConnectedIndexBound

variable {G : Type*} [Group G] [Finite G]

/-- If `genCayleyGraph α S` is connected on a finite group `G`, then `|G| ≤ 2 * |⟨S⁻¹ * S⟩|`. -/
theorem IsGenCayleySet.natCard_le_two_mul_closure_inv_mul {α : MulAut G} {S : Set G}
    (hS : IsGenCayleySet α S) (hConn : (genCayleyGraph α S).Connected) :
    Nat.card G ≤ 2 * Nat.card (Subgroup.closure (S⁻¹ * S)) := by
  set Θ : Set G := genCayleyEvenClassOne α S
  have hΘ_eq : Θ = (Subgroup.closure (S⁻¹ * S) : Set G) := hS.genCayleyEvenClassOne_eq_closure
  have hΘ_card : Θ.ncard = Nat.card (Subgroup.closure (S⁻¹ * S)) := by
    rw [hΘ_eq, ← Nat.card_coe_set_eq]
    rfl
  suffices hbound : Nat.card G ≤ 2 * Θ.ncard by
    rwa [← hΘ_card]
  have huniv : Nat.card G = Θ.ncard + Θᶜ.ncard := by
    rw [← Set.ncard_univ, ← Set.union_compl_self Θ, Set.ncard_union_eq disjoint_compl_right]
  by_cases hcompl : Θᶜ = ∅
  · rw [huniv, hcompl, Set.ncard_empty]
    omega
  · obtain ⟨z₀, hz₀⟩ := Set.nonempty_iff_ne_empty.mpr hcompl
    have hz₀_ne : (1 : G) ≠ z₀ := fun hEq ↦ hz₀ (hEq ▸ one_mem_genCayleyEvenClassOne α S)
    obtain ⟨w₀⟩ := hConn 1 z₀
    have hs_ex : ∃ s : G, s ∈ S := by
      rcases w₀ with _ | @⟨_, u, _, hadj₀, _⟩
      · exact absurd rfl hz₀_ne
      · obtain ⟨s, hs, _⟩ := hS.genCayleyGraph_adj_iff_exists.mp hadj₀
        exact ⟨s, hs⟩
    obtain ⟨s, hs⟩ := hs_ex
    let f : G → G := fun z ↦ α z * s
    have hf_inj : Function.Injective f := fun z₁ z₂ hEq ↦
      α.injective (mul_right_cancel hEq)
    have hf_maps : f '' Θᶜ ⊆ Θ := by
      rintro _ ⟨z, hz, rfl⟩
      obtain ⟨w⟩ := hConn 1 z
      have hodd : Odd w.length :=
        Nat.not_even_iff_odd.mp fun heven ↦ hz ⟨w, heven⟩
      have hadj : (genCayleyGraph α S).Adj z (α z * s) :=
        hS.genCayleyGraph_adj_iff_exists.mpr ⟨s, hs, rfl⟩
      exact ⟨w.concat hadj, by rw [Walk.length_concat]; exact hodd.add_one⟩
    have hle : Θᶜ.ncard ≤ Θ.ncard := by
      calc Θᶜ.ncard = (f '' Θᶜ).ncard := (Set.ncard_image_of_injective Θᶜ hf_inj).symm
        _ ≤ Θ.ncard := Set.ncard_le_ncard hf_maps
    omega

/-- If `genCayleyGraph α S` is connected on a finite group `G`, then `Subgroup.closure (S⁻¹ * S)`
has index at most `2` in `G`. -/
theorem IsGenCayleySet.index_closure_inv_mul_le_two {α : MulAut G} {S : Set G}
    (hS : IsGenCayleySet α S) (hConn : (genCayleyGraph α S).Connected) :
    (Subgroup.closure (S⁻¹ * S)).index ≤ 2 := by
  set H : Subgroup G := Subgroup.closure (S⁻¹ * S)
  have hpos : 0 < Nat.card H := Nat.card_pos
  have hle : Nat.card H * H.index ≤ Nat.card H * 2 := by
    calc Nat.card H * H.index = Nat.card G := H.card_mul_index
      _ ≤ 2 * Nat.card H := hS.natCard_le_two_mul_closure_inv_mul hConn
      _ = Nat.card H * 2 := mul_comm 2 _
  exact Nat.le_of_mul_le_mul_left hle hpos

/-- Combined characterization for connected `genCayleyGraph α S` on a finite group `G`: the
even-walk class `Θ` equals `Subgroup.closure (S⁻¹ * S)` and `|G| ≤ 2 * |⟨S⁻¹ * S⟩|`. -/
theorem IsGenCayleySet.genCayleyEvenClassOne_eq_and_natCard_le {α : MulAut G} {S : Set G}
    (hS : IsGenCayleySet α S) (hConn : (genCayleyGraph α S).Connected) :
    genCayleyEvenClassOne α S = (Subgroup.closure (S⁻¹ * S) : Set G) ∧
      Nat.card G ≤ 2 * Nat.card (Subgroup.closure (S⁻¹ * S)) :=
  ⟨hS.genCayleyEvenClassOne_eq_closure, hS.natCard_le_two_mul_closure_inv_mul hConn⟩

end ConnectedIndexBound

/-! ### 4. Automorphism Image of `⟨S⁻¹ * S⟩` and Connected Component of `1` -/

section ComponentOfOne

variable {G : Type*} [Group G]

/-- For a generalized Cayley subset `S` induced by `α`, applying `α` maps
`Subgroup.closure (S⁻¹ * S)` onto `Subgroup.closure (S * S⁻¹)`. -/
theorem IsGenCayleySet.map_closure_inv_mul {α : MulAut G} {S : Set G} (hS : IsGenCayleySet α S) :
    (Subgroup.closure (S⁻¹ * S)).map α.toMonoidHom = Subgroup.closure (S * S⁻¹) := by
  rw [MonoidHom.map_closure, Set.image_mul α.toMonoidHom, MulEquiv.coe_toMonoidHom,
    hS.image_inv_eq, hS.image_eq_inv]

/-- For a generalized Cayley subset `S` induced by `α`, applying `α` maps
`Subgroup.closure (S * S⁻¹)` onto `Subgroup.closure (S⁻¹ * S)`. -/
theorem IsGenCayleySet.map_closure_mul_inv {α : MulAut G} {S : Set G} (hS : IsGenCayleySet α S) :
    (Subgroup.closure (S * S⁻¹)).map α.toMonoidHom = Subgroup.closure (S⁻¹ * S) := by
  rw [MonoidHom.map_closure, Set.image_mul α.toMonoidHom, MulEquiv.coe_toMonoidHom,
    hS.image_eq_inv, hS.image_inv_eq]

/-- For any `s ∈ S` in a generalized Cayley subset `S` induced by `α`, the set of vertices
reachable from `1` in `genCayleyGraph α S` is `⟨S⁻¹ * S⟩ ∪ ⟨S * S⁻¹⟩ * {s}`. -/
theorem IsGenCayleySet.setOf_reachable_one_eq {α : MulAut G} {S : Set G} (hS : IsGenCayleySet α S)
    {s : G} (hs : s ∈ S) :
    {x : G | (genCayleyGraph α S).Reachable 1 x} =
      (Subgroup.closure (S⁻¹ * S) : Set G) ∪ (Subgroup.closure (S * S⁻¹) : Set G) * {s} := by
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_union, SetLike.mem_coe]
  constructor
  · rintro ⟨w⟩
    rcases Nat.even_or_odd w.length with heven | hodd
    · left
      have hx : x ∈ genCayleyEvenClassOne α S := ⟨w, heven⟩
      rwa [hS.genCayleyEvenClassOne_eq_closure] at hx
    · right
      have hadj : (genCayleyGraph α S).Adj x (α x * α s⁻¹) :=
        hS.genCayleyGraph_adj_iff_exists.mpr ⟨α s⁻¹, hS.apply_inv_mem hs, rfl⟩
      have heven' : α x * α s⁻¹ ∈ genCayleyEvenClassOne α S :=
        ⟨w.concat hadj, by rw [Walk.length_concat]; exact hodd.add_one⟩
      rw [hS.genCayleyEvenClassOne_eq_closure] at heven'
      have hmap : α.toMonoidHom (α x * α s⁻¹) ∈ (Subgroup.closure (S⁻¹ * S)).map α.toMonoidHom :=
        Subgroup.mem_map_of_mem _ heven'
      rw [hS.map_closure_inv_mul] at hmap
      have hxs : x * s⁻¹ ∈ Subgroup.closure (S * S⁻¹) := by
        simpa [map_mul, hS.apply_apply] using hmap
      exact ⟨x * s⁻¹, hxs, s, rfl, by group⟩
  · rintro (hx | ⟨k, hk, b, hb_eq, rfl⟩)
    · have hx' : x ∈ genCayleyEvenClassOne α S := by
        rwa [hS.genCayleyEvenClassOne_eq_closure]
      obtain ⟨w, _⟩ := hx'
      exact ⟨w⟩
    · rw [Set.mem_singleton_iff] at hb_eq
      rw [hb_eq]
      have hαk_mem : α.toMonoidHom k ∈ (Subgroup.closure (S * S⁻¹)).map α.toMonoidHom :=
        Subgroup.mem_map_of_mem _ hk
      rw [hS.map_closure_mul_inv] at hαk_mem
      have hαk_even : α k ∈ genCayleyEvenClassOne α S := by
        rw [hS.genCayleyEvenClassOne_eq_closure]
        exact hαk_mem
      obtain ⟨w, _⟩ := hαk_even
      have hadj : (genCayleyGraph α S).Adj (α k) (k * s) :=
        hS.genCayleyGraph_adj_iff_exists.mpr ⟨s, hs, by simp [hS.apply_apply]⟩
      exact ⟨w.concat hadj⟩

/-- For any `s ∈ S` in a generalized Cayley subset `S` induced by `α`, the vertex support of the
connected component of `1` in `genCayleyGraph α S` equals `⟨S⁻¹ * S⟩ ∪ ⟨S * S⁻¹⟩ * {s}`. -/
theorem IsGenCayleySet.connectedComponent_one_supp_eq {α : MulAut G} {S : Set G}
    (hS : IsGenCayleySet α S) {s : G} (hs : s ∈ S) :
    ((genCayleyGraph α S).connectedComponentMk 1).supp =
      (Subgroup.closure (S⁻¹ * S) : Set G) ∪ (Subgroup.closure (S * S⁻¹) : Set G) * {s} := by
  rw [← hS.setOf_reachable_one_eq hs]
  ext x
  simp [ConnectedComponent.mem_supp_iff, ConnectedComponent.eq, reachable_comm]

end ComponentOfOne

end Papers.arxiv_2310_19370
