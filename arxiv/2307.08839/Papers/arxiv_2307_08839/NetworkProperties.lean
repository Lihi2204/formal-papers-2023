module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giuseppe Cotardo, Gretchen L. Matthews,
   Alberto Ravagnani, Julia Shapiro, "Multishot Adversarial Network Decoding", arXiv:2307.08839
   (v1), https://arxiv.org/abs/2307.08839. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2307_08839.Networks

import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Fintype.Pi
import Mathlib.Order.Lattice.Nat

/-!
# Diamond Channel Characterization, Forward Cuts, and Multishot Capacity Definitions

This module develops structural characterizations and multishot capacity definitions built on
`Papers.arxiv_2307_08839.Networks`:

* **Diamond transfer channel**: `diamondMap₁`, `diamondMap₂`, `diamondInEquiv`, `diamondOutEquiv`,
  `mem_diamondTransferChannel_iff`, `diamond_disjoint_rows_cols`, and `exists_diamondColoring`
  (proving a canonical `(|A| - 1)`-coloring of the Diamond disjointness graph).
* **Forward cuts for families `C_t` and `D_t`**: `isForwardCut_source`, `forwardCutEdges_source`,
  `isForwardCut_source_midZero`, `familyC_cut_exponent`, and `familyD_cut_exponent`.
* **Regime I and Regime II multishot capacities**: `multishotCapacityRegimeI`,
  `IsUnambiguousRoundCode`, `maxRoundCodeCard`, `multishotCapacityRegimeII`,
  `maxRoundCodeCard_pow_ge`, and `oneShotCapacity_le_multishotCapacityRegimeII`.
-/

public section

open InformationTheory

namespace Papers.arxiv_2307_08839

section DiamondChannel

private lemma fin1_eq_zero (m : Fin 1) : m = 0 := by
  rcases m with ⟨_ | m, hm⟩
  · rfl
  · omega

private lemma fin2_cases (k : Fin 2) : k = 0 ∨ k = 1 := by
  rcases k with ⟨_ | _ | k, hk⟩
  · left; rfl
  · right; rfl
  · omega

/-- First-intermediate-node encoding map `A → A` extracted from a network code on
`diamondNet`. -/
def diamondMap₁ {A : Type*} (F : diamondNet.NetworkCode A) (z : A) : A :=
  extractTwoLevelMap (twoBranch 1 2) (twoBranch 1 1) F 0 (fun _ ↦ z) 0

@[simp]
theorem diamondMap₁_mkTwoLevelCode {A : Type*}
    (f : ∀ k : Fin 2, (Fin (twoBranch 1 2 k) → A) → (Fin (twoBranch 1 1 k) → A)) (z : A) :
    diamondMap₁ (mkTwoLevelCode (twoBranch 1 2) (twoBranch 1 1) f) z = f 0 (fun _ ↦ z) 0 := by
  simp [diamondMap₁]

/-- Second-intermediate-node encoding map `A × A → A` extracted from a network code on
`diamondNet`. -/
def diamondMap₂ {A : Type*} (F : diamondNet.NetworkCode A) (p : A × A) : A :=
  extractTwoLevelMap (twoBranch 1 2) (twoBranch 1 1) F 1
    (fun m ↦ if m.1 = 0 then p.1 else p.2) 0

@[simp]
theorem diamondMap₂_mkTwoLevelCode {A : Type*}
    (f : ∀ k : Fin 2, (Fin (twoBranch 1 2 k) → A) → (Fin (twoBranch 1 1 k) → A)) (p : A × A) :
    diamondMap₂ (mkTwoLevelCode (twoBranch 1 2) (twoBranch 1 1) f) p =
      f 1 (fun m ↦ if m.1 = 0 then p.1 else p.2) 0 := by
  simp [diamondMap₂]

/-- Identification of the Diamond Network input space with `A × A × A` (`(e_1, e_2, e_3)`). -/
def diamondInEquiv (A : Type*) :
    (diamondNet.graph.outEdges diamondNet.source → A) ≃ A × A × A where
  toFun u :=
    let v := twoLevelInEquiv (twoBranch 1 2) (twoBranch 1 1) A u
    (v 0 0, v 1 0, v 1 1)
  invFun p := (twoLevelInEquiv (twoBranch 1 2) (twoBranch 1 1) A).symm fun k ↦
    match k with
    | ⟨0, _⟩ => fun _ ↦ p.1
    | ⟨1, _⟩ => fun m ↦ if m.1 = 0 then p.2.1 else p.2.2
  left_inv u := by
    apply (twoLevelInEquiv (twoBranch 1 2) (twoBranch 1 1) A).injective
    ext k m
    simp only [Equiv.apply_symm_apply]
    rcases fin2_cases k with rfl | rfl
    · obtain rfl := fin1_eq_zero m
      rfl
    · rcases fin2_cases m with rfl | rfl <;> rfl
  right_inv p := by
    rcases p with ⟨a₁, a₂, a₃⟩
    simp only [Equiv.apply_symm_apply]
    rfl

@[simp]
theorem diamondInEquiv_symm_eval (A : Type*) (p : A × A × A) :
    (twoLevelInEquiv (twoBranch 1 2) (twoBranch 1 1) A ((diamondInEquiv A).symm p) 0 0 = p.1 ∧
      twoLevelInEquiv (twoBranch 1 2) (twoBranch 1 1) A ((diamondInEquiv A).symm p) 1 0 = p.2.1) ∧
      twoLevelInEquiv (twoBranch 1 2) (twoBranch 1 1) A ((diamondInEquiv A).symm p) 1 1 =
        p.2.2 := by
  simp [diamondInEquiv]

/-- Identification of the Diamond Network terminal-input space with `A × A` (`(e_4, e_5)`). -/
def diamondOutEquiv (A : Type*) :
    (diamondNet.graph.inEdges .terminal → A) ≃ A × A where
  toFun u :=
    let v := twoLevelOutEquiv (twoBranch 1 2) (twoBranch 1 1) A u
    (v 0 0, v 1 0)
  invFun p := (twoLevelOutEquiv (twoBranch 1 2) (twoBranch 1 1) A).symm fun k _ ↦
    match k with
    | ⟨0, _⟩ => p.1
    | ⟨1, _⟩ => p.2
  left_inv u := by
    apply (twoLevelOutEquiv (twoBranch 1 2) (twoBranch 1 1) A).injective
    ext k m
    simp only [Equiv.apply_symm_apply]
    rcases fin2_cases k with rfl | rfl <;> obtain rfl := fin1_eq_zero m <;> rfl
  right_inv p := by
    rcases p with ⟨b₁, b₂⟩
    simp only [Equiv.apply_symm_apply]

/-- Exact 3-branch characterization of `diamondNet` transfer channel outputs on `A × A × A`. -/
theorem mem_diamondTransferChannel_iff (A : Type*) [Nonempty A]
    (F : diamondNet.NetworkCode A)
    (u : diamondNet.graph.outEdges diamondNet.source → A)
    (y : diamondNet.graph.inEdges .terminal → A) :
    y ∈ diamondNet.transferChannel diamondAdv A (twoLevelGraph_isAcyclic _ _) F
        (diamondNet.graph.outEdges diamondNet.source)
        (diamondNet.graph.inEdges .terminal) u ↔
      let (a₁, a₂, a₃) := diamondInEquiv A u
      let (b₁, b₂) := diamondOutEquiv A y
      (∃ a₁' : A, b₁ = diamondMap₁ F a₁' ∧ b₂ = diamondMap₂ F (a₂, a₃)) ∨
        (∃ a₂' : A, b₁ = diamondMap₁ F a₁ ∧ b₂ = diamondMap₂ F (a₂', a₃)) ∨
        (∃ a₃' : A, b₁ = diamondMap₁ F a₁ ∧ b₂ = diamondMap₂ F (a₂, a₃')) := by
  classical
  rw [mem_twoLevelTransferChannel_iff]
  dsimp only [diamondInEquiv, diamondOutEquiv, Equiv.coe_fn_mk]
  let S : TwoLevelIn (twoBranch 1 2) A → Set ((k : Fin 2) × Fin (twoBranch 1 2 k)) :=
    fun u' ↦ {p | u' p.1 p.2 ≠ twoLevelInEquiv (twoBranch 1 2) (twoBranch 1 1) A u p.1 p.2}
  have two_le_of_pair : ∀ (u' : TwoLevelIn (twoBranch 1 2) A)
      (p q : (k : Fin 2) × Fin (twoBranch 1 2 k)), p ≠ q → p ∈ S u' → q ∈ S u' →
      2 ≤ (S u').ncard := by
    intro u' p q hpq hp hq
    have hsub : (({p, q} : Finset ((k : Fin 2) × Fin (twoBranch 1 2 k))) : Set _) ⊆ S u' := by
      intro r hr
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hr
      rcases hr with rfl | rfl <;> assumption
    have hcard := Set.ncard_le_ncard hsub (Set.toFinite _)
    rwa [Set.ncard_coe_finset, Finset.card_pair hpq] at hcard
  constructor
  · rintro ⟨u', hcard, hout⟩
    change (S u').ncard ≤ 1 at hcard
    have h0 : twoLevelOutEquiv (twoBranch 1 2) (twoBranch 1 1) A y 0 0 =
        diamondMap₁ F (u' 0 0) := by
      have h0' := congrFun (hout 0) 0
      rw [h0']
      dsimp only [diamondMap₁]
      congr 1
      ext m
      obtain rfl := fin1_eq_zero m
      rfl
    have h1 : twoLevelOutEquiv (twoBranch 1 2) (twoBranch 1 1) A y 1 0 =
        diamondMap₂ F (u' 1 0, u' 1 1) := by
      have h1' := congrFun (hout 1) 0
      rw [h1']
      dsimp only [diamondMap₂]
      congr 1
      ext m
      rcases fin2_cases m with rfl | rfl <;> rfl
    by_cases hc0 : u' 0 0 = twoLevelInEquiv (twoBranch 1 2) (twoBranch 1 1) A u 0 0
    · by_cases hc1 : u' 1 0 = twoLevelInEquiv (twoBranch 1 2) (twoBranch 1 1) A u 1 0
      · right; right
        refine ⟨u' 1 1, ?_, ?_⟩
        · rw [h0, hc0]
        · rw [h1, hc1]
      · by_cases hc2 : u' 1 1 = twoLevelInEquiv (twoBranch 1 2) (twoBranch 1 1) A u 1 1
        · right; left
          refine ⟨u' 1 0, ?_, ?_⟩
          · rw [h0, hc0]
          · rw [h1, hc2]
        · exfalso
          have hne : (⟨1, 0⟩ : (k : Fin 2) × Fin (twoBranch 1 2 k)) ≠ ⟨1, 1⟩ := by decide
          have := two_le_of_pair u' ⟨1, 0⟩ ⟨1, 1⟩ hne hc1 hc2
          omega
    · by_cases hc1 : u' 1 0 = twoLevelInEquiv (twoBranch 1 2) (twoBranch 1 1) A u 1 0
      · by_cases hc2 : u' 1 1 = twoLevelInEquiv (twoBranch 1 2) (twoBranch 1 1) A u 1 1
        · left
          refine ⟨u' 0 0, h0, ?_⟩
          rw [h1, hc1, hc2]
        · exfalso
          have hne : (⟨0, 0⟩ : (k : Fin 2) × Fin (twoBranch 1 2 k)) ≠ ⟨1, 1⟩ := by decide
          have := two_le_of_pair u' ⟨0, 0⟩ ⟨1, 1⟩ hne hc0 hc2
          omega
      · exfalso
        have hne : (⟨0, 0⟩ : (k : Fin 2) × Fin (twoBranch 1 2 k)) ≠ ⟨1, 0⟩ := by decide
        have := two_le_of_pair u' ⟨0, 0⟩ ⟨1, 0⟩ hne hc0 hc1
        omega
  · rintro (⟨a₁', hb₁, hb₂⟩ | ⟨a₂', hb₁, hb₂⟩ | ⟨a₃', hb₁, hb₂⟩)
    · let u' : TwoLevelIn (twoBranch 1 2) A := fun
        | ⟨0, _⟩ => fun _ ↦ a₁'
        | ⟨1, _⟩ => twoLevelInEquiv (twoBranch 1 2) (twoBranch 1 1) A u 1
      refine ⟨u', ?_, ?_⟩
      · have hsub : S u' ⊆ (({⟨0, 0⟩} : Finset ((k : Fin 2) × Fin (twoBranch 1 2 k))) : Set _) := by
          rintro ⟨k, m⟩ hp
          rcases fin2_cases k with rfl | rfl
          · obtain rfl := fin1_eq_zero m
            simp
          · rcases fin2_cases m with rfl | rfl
            · exact False.elim (hp rfl)
            · exact False.elim (hp rfl)
        exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans (by simp)
      · intro k; ext m
        rcases fin2_cases k with rfl | rfl <;> obtain rfl := fin1_eq_zero m
        · exact hb₁
        · rw [hb₂]
          dsimp only [diamondMap₂]
          congr 1
          ext m
          rcases fin2_cases m with rfl | rfl <;> rfl
    · let u' : TwoLevelIn (twoBranch 1 2) A := fun
        | ⟨0, _⟩ => twoLevelInEquiv (twoBranch 1 2) (twoBranch 1 1) A u 0
        | ⟨1, _⟩ => fun m ↦ if m.1 = 0 then a₂' else
            twoLevelInEquiv (twoBranch 1 2) (twoBranch 1 1) A u 1 1
      refine ⟨u', ?_, ?_⟩
      · have hsub : S u' ⊆ (({⟨1, 0⟩} : Finset ((k : Fin 2) × Fin (twoBranch 1 2 k))) : Set _) := by
          rintro ⟨k, m⟩ hp
          rcases fin2_cases k with rfl | rfl
          · obtain rfl := fin1_eq_zero m
            exact False.elim (hp rfl)
          · rcases fin2_cases m with rfl | rfl
            · simp
            · exact False.elim (hp rfl)
        exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans (by simp)
      · intro k; ext m
        rcases fin2_cases k with rfl | rfl <;> obtain rfl := fin1_eq_zero m
        · rw [hb₁]
          dsimp only [diamondMap₁]
          congr 1
          ext m
          obtain rfl := fin1_eq_zero m
          rfl
        · exact hb₂
    · let u' : TwoLevelIn (twoBranch 1 2) A := fun
        | ⟨0, _⟩ => twoLevelInEquiv (twoBranch 1 2) (twoBranch 1 1) A u 0
        | ⟨1, _⟩ => fun m ↦
            if m.1 = 0 then twoLevelInEquiv (twoBranch 1 2) (twoBranch 1 1) A u 1 0 else a₃'
      refine ⟨u', ?_, ?_⟩
      · have hsub : S u' ⊆ (({⟨1, 1⟩} : Finset ((k : Fin 2) × Fin (twoBranch 1 2 k))) : Set _) := by
          rintro ⟨k, m⟩ hp
          rcases fin2_cases k with rfl | rfl
          · obtain rfl := fin1_eq_zero m
            exact False.elim (hp rfl)
          · rcases fin2_cases m with rfl | rfl
            · exact False.elim (hp rfl)
            · simp
        exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans (by simp)
      · intro k; ext m
        rcases fin2_cases k with rfl | rfl <;> obtain rfl := fin1_eq_zero m
        · rw [hb₁]
          dsimp only [diamondMap₁]
          congr 1
          ext m
          obtain rfl := fin1_eq_zero m
          rfl
        · exact hb₂

/-- If two codewords `u, v` have disjoint `diamondNet` output sets under `F`, then their second
intermediate node inputs `(a₂, a₃)` and `(b₂, b₃)` cannot appear in each other's row or column of
the `diamondMap₂ F` table. -/
theorem diamond_disjoint_rows_cols (A : Type*) [Nonempty A] (F : diamondNet.NetworkCode A)
    {u v : diamondNet.graph.outEdges diamondNet.source → A}
    (hdisj : Disjoint
      (diamondNet.transferChannel diamondAdv A (twoLevelGraph_isAcyclic _ _) F
        (diamondNet.graph.outEdges diamondNet.source)
        (diamondNet.graph.inEdges .terminal) u)
      (diamondNet.transferChannel diamondAdv A (twoLevelGraph_isAcyclic _ _) F
        (diamondNet.graph.outEdges diamondNet.source)
        (diamondNet.graph.inEdges .terminal) v)) :
    let p := (diamondInEquiv A u).2
    let q := (diamondInEquiv A v).2
    (∀ a : A, diamondMap₂ F p ≠ diamondMap₂ F (a, q.2) ∧
        diamondMap₂ F p ≠ diamondMap₂ F (q.1, a)) ∧
      (∀ a : A, diamondMap₂ F q ≠ diamondMap₂ F (a, p.2) ∧
        diamondMap₂ F q ≠ diamondMap₂ F (p.1, a)) := by
  intro p q
  have helper : ∀ x y : diamondNet.graph.outEdges diamondNet.source → A,
      Disjoint
        (diamondNet.transferChannel diamondAdv A (twoLevelGraph_isAcyclic _ _) F
          (diamondNet.graph.outEdges diamondNet.source)
          (diamondNet.graph.inEdges .terminal) x)
        (diamondNet.transferChannel diamondAdv A (twoLevelGraph_isAcyclic _ _) F
          (diamondNet.graph.outEdges diamondNet.source)
          (diamondNet.graph.inEdges .terminal) y) →
      ∀ a : A,
        diamondMap₂ F (diamondInEquiv A x).2 ≠
            diamondMap₂ F (a, (diamondInEquiv A y).2.2) ∧
          diamondMap₂ F (diamondInEquiv A x).2 ≠
            diamondMap₂ F ((diamondInEquiv A y).2.1, a) := by
    intro x y hxy a
    let out := (diamondOutEquiv A).symm
      (diamondMap₁ F (diamondInEquiv A y).1, diamondMap₂ F (diamondInEquiv A x).2)
    have hxin : out ∈ diamondNet.transferChannel diamondAdv A (twoLevelGraph_isAcyclic _ _) F
        (diamondNet.graph.outEdges diamondNet.source)
        (diamondNet.graph.inEdges .terminal) x := by
      rw [mem_diamondTransferChannel_iff]
      left
      refine ⟨(diamondInEquiv A y).1, by simp [out], by simp [out]⟩
    refine ⟨fun heq ↦ ?_, fun heq ↦ ?_⟩
    · have hyin : out ∈ diamondNet.transferChannel diamondAdv A (twoLevelGraph_isAcyclic _ _) F
          (diamondNet.graph.outEdges diamondNet.source)
          (diamondNet.graph.inEdges .terminal) y := by
        rw [mem_diamondTransferChannel_iff]
        right; left
        refine ⟨a, by simp [out], by simp [out, ← heq]⟩
      exact Set.disjoint_left.mp hxy hxin hyin
    · have hyin : out ∈ diamondNet.transferChannel diamondAdv A (twoLevelGraph_isAcyclic _ _) F
          (diamondNet.graph.outEdges diamondNet.source)
          (diamondNet.graph.inEdges .terminal) y := by
        rw [mem_diamondTransferChannel_iff]
        right; right
        refine ⟨a, by simp [out], by simp [out, ← heq]⟩
      exact Set.disjoint_left.mp hxy hxin hyin
  exact ⟨helper u v hdisj, helper v u hdisj.symm⟩

/-- For any finite alphabet `A` with `|A| ≥ 2` and any function `f₂ : A × A → A`, the Diamond
disjointness relation on `A × A` admits a proper coloring using `|A| - 1` colors (`A \ {a₀}`). -/
theorem exists_diamondColoring (A : Type*) [Fintype A] (hA : 2 ≤ Fintype.card A)
    (f₂ : A × A → A) :
    ∃ (a₀ : A) (col : A × A → {a : A // a ≠ a₀}),
      ∀ p q : A × A,
        (∀ a : A, f₂ p ≠ f₂ (a, q.2) ∧ f₂ p ≠ f₂ (q.1, a)) →
        (∀ a : A, f₂ q ≠ f₂ (a, p.2) ∧ f₂ q ≠ f₂ (p.1, a)) →
        col p ≠ col q := by
  classical
  have ha₀ : ∃ a₀ : A, ∀ p : A × A, f₂ p = a₀ →
      ∃ b : A, b ≠ a₀ ∧ ((∃ a : A, b = f₂ (a, p.2)) ∨ ∃ a : A, b = f₂ (p.1, a)) := by
    by_contra hall
    push Not at hall
    choose p hp_eq hp_rc using hall
    have h1lt : 1 < (Finset.univ : Finset A).card := by rw [Finset.card_univ]; omega
    obtain ⟨a₁, _, a₂, _, ha₁₂⟩ := Finset.one_lt_card.mp h1lt
    let x := f₂ ((p a₁).1, (p a₂).2)
    have hx1 : x = a₁ := by
      by_contra hne
      exact (hp_rc a₁ x hne).2 (p a₂).2 rfl
    have hx2 : x = a₂ := by
      by_contra hne
      exact (hp_rc a₂ x hne).1 (p a₁).1 rfl
    exact ha₁₂ (hx1.symm.trans hx2)
  obtain ⟨a₀, ha₀⟩ := ha₀
  let col : A × A → {a : A // a ≠ a₀} := fun p ↦
    if h : f₂ p = a₀ then ⟨Classical.choose (ha₀ p h), (Classical.choose_spec (ha₀ p h)).1⟩
    else ⟨f₂ p, h⟩
  refine ⟨a₀, col, fun p q hpq hqp heq ↦ ?_⟩
  by_cases hp : f₂ p = a₀ <;> by_cases hq : f₂ q = a₀
  · have hq' : f₂ p = f₂ (q.1, q.2) := by rw [hp, hq]
    exact (hpq q.1).1 hq'
  · have hval : Classical.choose (ha₀ p hp) = f₂ q := by
      have := congrArg Subtype.val heq
      simpa [col, hp, hq] using this
    rcases (Classical.choose_spec (ha₀ p hp)).2 with ⟨a, ha⟩ | ⟨a, ha⟩
    · exact (hqp a).1 (hval.symm.trans ha)
    · exact (hqp a).2 (hval.symm.trans ha)
  · have hval : f₂ p = Classical.choose (ha₀ q hq) := by
      have := congrArg Subtype.val heq
      simpa [col, hp, hq] using this
    rcases (Classical.choose_spec (ha₀ q hq)).2 with ⟨a, ha⟩ | ⟨a, ha⟩
    · exact (hpq a).1 (hval.trans ha)
    · exact (hpq a).2 (hval.trans ha)
  · have hval : f₂ p = f₂ q := by
      have := congrArg Subtype.val heq
      simpa [col, hp, hq] using this
    exact (hpq q.1).1 hval

end DiamondChannel

section ForwardCuts

/-- The singleton `{.source}` is a forward cut separating `.source` from `.terminal`. -/
theorem isForwardCut_source {j : ℕ} (x y : Fin j → ℕ) :
    (twoLevelGraph x y).IsForwardCut .source .terminal {.source} := by
  rw [DirectedMultigraph.isForwardCut_iff]
  refine ⟨Finset.mem_singleton_self _, by simp, fun e he ↦ ?_⟩
  cases e <;> simp at he

/-- Forward cut edges of `{.source}` are all first-level edges. -/
theorem forwardCutEdges_source {j : ℕ} (x y : Fin j → ℕ) :
    (twoLevelGraph x y).forwardCutEdges {.source} =
      Finset.univ.filter fun e : TwoLevelEdge x y ↦ isFirstLevelEdge e = true := by
  ext e
  cases e <;> simp

/-- On a 2-branch two-level network, `{.source, .mid 0}` is a forward cut separating `.source`
from `.terminal`. -/
theorem isForwardCut_source_midZero (x y : Fin 2 → ℕ) :
    (twoLevelGraph x y).IsForwardCut .source .terminal {.source, .mid 0} := by
  rw [DirectedMultigraph.isForwardCut_iff]
  refine ⟨by simp, by simp, fun e he ↦ ?_⟩
  cases e with
  | first k _ => simp
  | second k _ =>
    simp only [Finset.mem_insert, Finset.mem_singleton, reduceCtorEq, or_self] at he

/-- Cut-set exponent for `familyC t` at `{.source}` equals `1` (`0 + ((2t + 1) - 2t) = 1`). -/
theorem familyC_cut_exponent (t : ℕ) :
    (((familyC t).graph.forwardCutEdges {.source} \ (familyCAdv t).vulnerable).card) +
      (((familyC t).graph.forwardCutEdges {.source} ∩ (familyCAdv t).vulnerable).card -
        2 * (familyCAdv t).budget) = 1 := by
  have hcut : (familyC t).graph.forwardCutEdges {.source} = (familyCAdv t).vulnerable :=
    forwardCutEdges_source _ _
  have hcard : (familyCAdv t).vulnerable.card = 2 * t + 1 := by
    let eEquiv : {e : TwoLevelEdge (twoBranch t (t + 1)) (twoBranch t t) //
        e ∈ (familyCAdv t).vulnerable} ≃ Fin t ⊕ Fin (t + 1) :=
      { toFun := fun ⟨e, he⟩ ↦ match e, he with
          | .first ⟨0, _⟩ m, _ => .inl m
          | .first ⟨1, _⟩ m, _ => .inr m
          | .second _ _, he => by
            exfalso
            simp at he
        invFun := fun
          | .inl m => ⟨.first 0 m, by simp⟩
          | .inr m => ⟨.first 1 m, by simp⟩
        left_inv := fun ⟨e, he⟩ ↦ by
          cases e with
          | first k m => fin_cases k <;> rfl
          | second _ _ => simp at he
        right_inv := fun x ↦ by rcases x with _ | _ <;> rfl }
    have := Fintype.card_congr eEquiv
    simp only [Fintype.card_coe, Fintype.card_sum, Fintype.card_fin] at this
    change (familyCAdv t).vulnerable.card = t + (t + 1) at this
    omega
  rw [hcut, Finset.sdiff_self, Finset.inter_self, Finset.card_empty, zero_add, hcard]
  change 2 * t + 1 - 2 * t = 1
  omega

/-- Cut-set exponent for `familyD t` at `{.source, .mid 0}` equals `1` (`1 + (2t - 2t) = 1`). -/
theorem familyD_cut_exponent (t : ℕ) :
    (((familyD t).graph.forwardCutEdges {.source, .mid 0} \ (familyDAdv t).vulnerable).card) +
      (((familyD t).graph.forwardCutEdges {.source, .mid 0} ∩ (familyDAdv t).vulnerable).card -
        2 * (familyDAdv t).budget) = 1 := by
  let W : Finset (TwoLevelVertex 2) := {.source, .mid 0}
  have hsdiff : (familyD t).graph.forwardCutEdges W \ (familyDAdv t).vulnerable =
      {.second 0 0} := by
    ext e
    cases e with
    | first k m => simp [W]
    | second k m =>
      fin_cases k <;> fin_cases m <;> simp [W]
  have hinter : ((familyD t).graph.forwardCutEdges W ∩ (familyDAdv t).vulnerable).card =
      2 * t := by
    let eEquiv : {e : TwoLevelEdge (twoBranch (2 * t) (2 * t)) (twoBranch 1 1) //
        e ∈ (familyD t).graph.forwardCutEdges W ∩ (familyDAdv t).vulnerable} ≃ Fin (2 * t) :=
      { toFun := fun ⟨e, he⟩ ↦ match e, he with
          | .first ⟨0, _⟩ _, he => by
            exfalso
            simp [W] at he
          | .first ⟨1, _⟩ m, _ => m
          | .second _ _, he => by
            exfalso
            simp at he
        invFun := fun m ↦ ⟨.first 1 m, by simp [W]⟩
        left_inv := fun ⟨e, he⟩ ↦ by
          cases e with
          | first k m =>
            fin_cases k
            · simp [W] at he
            · rfl
          | second _ _ => simp at he
        right_inv := fun _ ↦ rfl }
    have := Fintype.card_congr eEquiv
    simpa only [Fintype.card_coe, Fintype.card_fin] using this
  rw [hsdiff, hinter, Finset.card_singleton]
  change 1 + (2 * t - 2 * t) = 1
  omega

end ForwardCuts

section MultishotDefinitions

/-- **Regime I (Scenario A.1) `i`-shot capacity** `C_i(N, adv) = log_{|A|}(M₁(N, adv; A^i)) / i`,
where the adversary corrupts up to `t` fixed edges over all `i` transmission rounds. -/
noncomputable def multishotCapacityRegimeI {V E : Type*} [Fintype E] [DecidableEq V] [DecidableEq E]
    (N : AdversarialNetwork V E) (adv : RestrictedAdversary E) (A : Type*)
    [Fintype A] [Nonempty A] (hacyc : N.graph.IsAcyclic) (i : ℕ) : ℝ :=
  Real.logb (Fintype.card A) (N.maxCodeCard adv (Fin i → A) hacyc) / i

/-- Definitional unfolding of `multishotCapacityRegimeI`. -/
theorem multishotCapacityRegimeI_def {V E : Type*} [Fintype E] [DecidableEq V] [DecidableEq E]
    (N : AdversarialNetwork V E) (adv : RestrictedAdversary E) (A : Type*)
    [Fintype A] [Nonempty A] (hacyc : N.graph.IsAcyclic) (i : ℕ) :
    multishotCapacityRegimeI N adv A hacyc i =
      Real.logb (Fintype.card A) (N.maxCodeCard adv (Fin i → A) hacyc) / i := by
  rfl

/-- An `i`-round outer code `C ⊆ (Fin i → out(S) → A)` is **unambiguous** in **Regime II**
(Scenario A.2, round-by-round network codes `F : Fin i → N.NetworkCode A`) if it is unambiguous for
the `i`-fold product transfer channel across all terminals `T ∈ N.terminals`. -/
def IsUnambiguousRoundCode {V E : Type*} [Fintype E] [DecidableEq V] [DecidableEq E]
    (N : AdversarialNetwork V E) (adv : RestrictedAdversary E) (A : Type*) [Nonempty A]
    (hacyc : N.graph.IsAcyclic) {i : ℕ} (F : Fin i → N.NetworkCode A)
    (C : Set (Fin i → N.graph.outEdges N.source → A)) : Prop :=
  ∀ T ∈ N.terminals,
    (AdversarialChannel.pi fun r : Fin i ↦
      N.transferChannel adv A hacyc (F r) (N.graph.outEdges N.source)
        (N.graph.inEdges T)).IsUnambiguous C

/-- Definitional unfolding of `IsUnambiguousRoundCode`. -/
theorem isUnambiguousRoundCode_def {V E : Type*} [Fintype E] [DecidableEq V] [DecidableEq E]
    (N : AdversarialNetwork V E) (adv : RestrictedAdversary E) (A : Type*) [Nonempty A]
    (hacyc : N.graph.IsAcyclic) {i : ℕ} (F : Fin i → N.NetworkCode A)
    (C : Set (Fin i → N.graph.outEdges N.source → A)) :
    IsUnambiguousRoundCode N adv A hacyc F C ↔
      ∀ T ∈ N.terminals,
        (AdversarialChannel.pi fun r : Fin i ↦
          N.transferChannel adv A hacyc (F r) (N.graph.outEdges N.source)
            (N.graph.inEdges T)).IsUnambiguous C := by
  rfl

/-- Characterization of `IsUnambiguousRoundCode`. -/
@[simp, grind =]
theorem isUnambiguousRoundCode_iff {V E : Type*} [Fintype E] [DecidableEq V] [DecidableEq E]
    (N : AdversarialNetwork V E) (adv : RestrictedAdversary E) (A : Type*) [Nonempty A]
    (hacyc : N.graph.IsAcyclic) {i : ℕ} (F : Fin i → N.NetworkCode A)
    (C : Set (Fin i → N.graph.outEdges N.source → A)) :
    IsUnambiguousRoundCode N adv A hacyc F C ↔
      ∀ T ∈ N.terminals,
        (AdversarialChannel.pi fun r : Fin i ↦
          N.transferChannel adv A hacyc (F r) (N.graph.outEdges N.source)
            (N.graph.inEdges T)).IsUnambiguous C := by
  rfl

/-- Maximum cardinality of a nonempty finite unambiguous `i`-round outer code over all
round-by-round network code families `F : Fin i → N.NetworkCode A`. -/
noncomputable def maxRoundCodeCard {V E : Type*} [Fintype E] [DecidableEq V] [DecidableEq E]
    (N : AdversarialNetwork V E) (adv : RestrictedAdversary E) (A : Type*)
    [Fintype A] [Nonempty A] (hacyc : N.graph.IsAcyclic) (i : ℕ) : ℕ :=
  sSup {n : ℕ | ∃ (F : Fin i → N.NetworkCode A),
    ∃ C ∈ (Finset.univ : Finset (Fin i → N.graph.outEdges N.source → A)).powerset,
      C.Nonempty ∧ C.card = n ∧ IsUnambiguousRoundCode N adv A hacyc F (C : Set _)}

/-- **Regime II (Scenario A.2) round-by-round `i`-shot capacity** `C_i^round(N, adv)`. -/
noncomputable def multishotCapacityRegimeII {V E : Type*} [Fintype E] [DecidableEq V]
    [DecidableEq E] (N : AdversarialNetwork V E) (adv : RestrictedAdversary E) (A : Type*)
    [Fintype A] [Nonempty A] (hacyc : N.graph.IsAcyclic) (i : ℕ) : ℝ :=
  Real.logb (Fintype.card A) (maxRoundCodeCard N adv A hacyc i) / i

/-- Definitional unfolding of `multishotCapacityRegimeII`. -/
theorem multishotCapacityRegimeII_def {V E : Type*} [Fintype E] [DecidableEq V] [DecidableEq E]
    (N : AdversarialNetwork V E) (adv : RestrictedAdversary E) (A : Type*)
    [Fintype A] [Nonempty A] (hacyc : N.graph.IsAcyclic) (i : ℕ) :
    multishotCapacityRegimeII N adv A hacyc i =
      Real.logb (Fintype.card A) (maxRoundCodeCard N adv A hacyc i) / i := by
  rfl

private lemma bddAbove_roundCodeCard {V E : Type*} [Fintype E] [DecidableEq V] [DecidableEq E]
    (N : AdversarialNetwork V E) (adv : RestrictedAdversary E) (A : Type*)
    [Fintype A] [Nonempty A] (hacyc : N.graph.IsAcyclic) (i : ℕ) :
    BddAbove {n : ℕ | ∃ (F : Fin i → N.NetworkCode A),
      ∃ C ∈ (Finset.univ : Finset (Fin i → N.graph.outEdges N.source → A)).powerset,
        C.Nonempty ∧ C.card = n ∧ IsUnambiguousRoundCode N adv A hacyc F (C : Set _)} := by
  refine ⟨Fintype.card (Fin i → N.graph.outEdges N.source → A), ?_⟩
  rintro n ⟨_, C, _, -, rfl, -⟩
  exact Finset.card_le_univ C

/-- Every nonempty finite unambiguous `i`-round outer code has cardinality at most
`maxRoundCodeCard N adv A hacyc i`. -/
theorem card_le_maxRoundCodeCard {V E : Type*} [Fintype E] [DecidableEq V] [DecidableEq E]
    (N : AdversarialNetwork V E) (adv : RestrictedAdversary E) (A : Type*)
    [Fintype A] [Nonempty A] (hacyc : N.graph.IsAcyclic) {i : ℕ}
    (F : Fin i → N.NetworkCode A) {C : Finset (Fin i → N.graph.outEdges N.source → A)}
    (hne : C.Nonempty) (hC : IsUnambiguousRoundCode N adv A hacyc F (C : Set _)) :
    C.card ≤ maxRoundCodeCard N adv A hacyc i :=
  le_csSup (bddAbove_roundCodeCard N adv A hacyc i)
    ⟨F, C, Finset.mem_powerset.mpr (Finset.subset_univ C), hne, rfl, hC⟩

/-- Existence of a round-by-round network code family `F` and nonempty unambiguous `i`-round outer
code `C` attaining `maxRoundCodeCard N adv A hacyc i`. -/
theorem exists_isUnambiguousRoundCode_card_eq {V E : Type*} [Fintype E] [DecidableEq V]
    [DecidableEq E] (N : AdversarialNetwork V E) (adv : RestrictedAdversary E) (A : Type*)
    [Fintype A] [Nonempty A] (hacyc : N.graph.IsAcyclic) (i : ℕ) :
    ∃ (F : Fin i → N.NetworkCode A) (C : Finset (Fin i → N.graph.outEdges N.source → A)),
      C.Nonempty ∧ C.card = maxRoundCodeCard N adv A hacyc i ∧
        IsUnambiguousRoundCode N adv A hacyc F (C : Set _) := by
  let F₀ : Fin i → N.NetworkCode A := fun _ _ _ _ _ _ ↦ Classical.arbitrary A
  obtain ⟨x₀⟩ := (inferInstance : Nonempty (Fin i → N.graph.outEdges N.source → A))
  have hne : {n : ℕ | ∃ (F : Fin i → N.NetworkCode A),
      ∃ C ∈ (Finset.univ : Finset (Fin i → N.graph.outEdges N.source → A)).powerset,
        C.Nonempty ∧ C.card = n ∧ IsUnambiguousRoundCode N adv A hacyc F (C : Set _)}.Nonempty :=
    ⟨1, F₀, {x₀}, Finset.mem_powerset.mpr (Finset.subset_univ _), Finset.singleton_nonempty x₀,
      Finset.card_singleton x₀, fun _ _ ↦ by simp⟩
  obtain ⟨F, C, _, hCne, hcard, hC⟩ :=
    Nat.sSup_mem hne (bddAbove_roundCodeCard N adv A hacyc i)
  exact ⟨F, C, hCne, hcard, hC⟩

/-- On any network with nonempty alphabet, `1 ≤ maxRoundCodeCard N adv A hacyc i`. -/
theorem one_le_maxRoundCodeCard {V E : Type*} [Fintype E] [DecidableEq V] [DecidableEq E]
    (N : AdversarialNetwork V E) (adv : RestrictedAdversary E) (A : Type*)
    [Fintype A] [Nonempty A] (hacyc : N.graph.IsAcyclic) (i : ℕ) :
    1 ≤ maxRoundCodeCard N adv A hacyc i := by
  let F₀ : Fin i → N.NetworkCode A := fun _ _ _ _ _ _ ↦ Classical.arbitrary A
  obtain ⟨x₀⟩ := (inferInstance : Nonempty (Fin i → N.graph.outEdges N.source → A))
  simpa using card_le_maxRoundCodeCard N adv A hacyc F₀ (Finset.singleton_nonempty x₀)
    fun _ _ ↦ by simp

/-- Lower bound `M₁(N, adv; A)^i ≤ maxRoundCodeCard N adv A i` via `[ravagnani2018, Prop 12]`. -/
theorem maxRoundCodeCard_pow_ge {V E : Type*} [Fintype E] [DecidableEq V] [DecidableEq E]
    (N : AdversarialNetwork V E) (adv : RestrictedAdversary E) (A : Type*)
    [Fintype A] [Nonempty A] (hacyc : N.graph.IsAcyclic) (i : ℕ) :
    (N.maxCodeCard adv A hacyc) ^ i ≤ maxRoundCodeCard N adv A hacyc i := by
  classical
  obtain ⟨F, C, hCne, hcard, hC⟩ := N.exists_isUnambiguousCode_card_eq_maxCodeCard adv A hacyc
  let fC : Fin i → Finset (N.graph.outEdges N.source → A) := fun _ ↦ C
  let Ci : Finset (Fin i → N.graph.outEdges N.source → A) := Fintype.piFinset fC
  have hCi_ne : Ci.Nonempty := by
    obtain ⟨x, hx⟩ := hCne
    exact ⟨fun _ ↦ x, Fintype.mem_piFinset.mpr fun _ ↦ hx⟩
  have hCi_coe :
      (Ci : Set (Fin i → N.graph.outEdges N.source → A)) =
        (Set.univ : Set (Fin i)).pi fun _ ↦ (C : Set (N.graph.outEdges N.source → A)) := by
    ext x
    dsimp only [Ci, fC]
    rw [Finset.mem_coe, Fintype.mem_piFinset]
    simp only [Set.mem_pi, Set.mem_univ, Finset.mem_coe, forall_true_left]
  have hCi_unamb :
      IsUnambiguousRoundCode N adv A hacyc (fun _ ↦ F)
        (Ci : Set (Fin i → N.graph.outEdges N.source → A)) := by
    intro T hT
    rw [hCi_coe]
    exact AdversarialChannel.IsUnambiguous.pi fun _ : Fin i ↦
      (N.isUnambiguousCode_iff adv A hacyc F (C : Set _)).mp hC T hT
  have hCi_card : Ci.card = C.card ^ i := by
    simp [Ci, fC, Fintype.card_piFinset]
  calc (N.maxCodeCard adv A hacyc) ^ i
      = C.card ^ i := by rw [hcard]
    _ = Ci.card := hCi_card.symm
    _ ≤ maxRoundCodeCard N adv A hacyc i :=
        card_le_maxRoundCodeCard N adv A hacyc (fun _ ↦ F) hCi_ne hCi_unamb

/-- Capacity lower bound `C₁(N, adv) ≤ C_i^round(N, adv)` for `i ≥ 1`
(`[ravagnani2018, Prop 12]`). -/
theorem oneShotCapacity_le_multishotCapacityRegimeII {V E : Type*} [Fintype E]
    [DecidableEq V] [DecidableEq E] (N : AdversarialNetwork V E) (adv : RestrictedAdversary E)
    (A : Type*) [Fintype A] [Nonempty A] (hacyc : N.graph.IsAcyclic)
    (hA : 2 ≤ Fintype.card A) {i : ℕ} (hi : 0 < i) :
    N.oneShotCapacity adv A hacyc ≤ multishotCapacityRegimeII N adv A hacyc i := by
  rw [AdversarialNetwork.oneShotCapacity_def, multishotCapacityRegimeII]
  have h1q : (1 : ℝ) < Fintype.card A := by exact_mod_cast (by omega : 1 < Fintype.card A)
  have hi_pos : (0 : ℝ) < i := by exact_mod_cast hi
  have hm_pos : (0 : ℝ) < N.maxCodeCard adv A hacyc := by
    exact_mod_cast N.one_le_maxCodeCard adv A hacyc
  have hpow : ((N.maxCodeCard adv A hacyc : ℝ) ^ i) ≤
      (maxRoundCodeCard N adv A hacyc i : ℝ) := by
    exact_mod_cast maxRoundCodeCard_pow_ge N adv A hacyc i
  have hlog : (i : ℝ) * Real.logb (Fintype.card A) (N.maxCodeCard adv A hacyc) ≤
      Real.logb (Fintype.card A) (maxRoundCodeCard N adv A hacyc i) := by
    calc (i : ℝ) * Real.logb (Fintype.card A) (N.maxCodeCard adv A hacyc)
        = Real.logb (Fintype.card A) ((N.maxCodeCard adv A hacyc : ℝ) ^ i) := by
          rw [Real.logb_pow]
      _ ≤ Real.logb (Fintype.card A) (maxRoundCodeCard N adv A hacyc i) :=
          Real.logb_le_logb_of_le h1q (pow_pos hm_pos i) hpow
  exact (le_div_iff₀ hi_pos).mpr (by linarith)

end MultishotDefinitions

end Papers.arxiv_2307_08839
