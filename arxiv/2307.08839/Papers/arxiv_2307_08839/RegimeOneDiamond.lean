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

public import Papers.arxiv_2307_08839.NetworkProperties

import Mathlib.Data.Fintype.Pi

/-!
# Multishot Regime I Capacity of the Diamond Network

This module formalizes Section 3.1 of *Multishot Adversarial Network Decoding*
(`arXiv:2307.08839v1`), establishing the exact `i`-shot capacity of the Diamond Network
`D = ([1, 2], [1, 1])` under the Scenario A.1 restricted adversary `diamondAdv` (`t = 1` fixed
vulnerable edge corrupted across all `i` transmission rounds).

## Main declarations

* `diamondNet_regimeI_lower_bound`: construction of an explicit `i`-shot unambiguous outer code of
  cardinality `|A|^i - 1` on `diamondNet` using block-repetition and all-equal detection at `V_2`.
* `diamondProj₁`, `diamondProj₂`, `diamondProj₃`: coordinate projections `(out(S) → A^i) → A^i`
  corresponding to edges `e_1, e_2, e_3`.
* `diamondAdversaryChannel`, `isUnambiguous_diamondAdversaryChannel_pow_iff`: the single-shot
  adversary channel on `A × A × A` (Hamming radius `1` on `Fin 3 → A`) and its `i`-th power
  unambiguity criterion.
* `diamondProj₁_injOn`, `diamondMap₁_injOn_proj₁`,
  `card_singleton_diamondNode₂OutputSet_le_one`: injectivity and output-variation lemmas for any
  unambiguous `i`-shot code on `diamondNet`.
* `diamondNet_regimeI_quad_bound`, `diamondNet_regimeI_int_bound`,
  `diamondNet_regimeI_upper_bound`: quadratic cardinality bound `|C|^2 + |C| ≤ |A|^{2i} + 1`
  implying `|C| ≤ |A|^i - 1`.
* `maxCodeCard_diamondNet_regimeI`, `multishotCapacityRegimeI_diamondNet`: exact formulas
  `M_1(D, A_D; A^i) = |A|^i - 1` and `C_i(D, A_D) = log_{|A|}(|A|^i - 1) / i`.

## Source correspondence

* `main.tex` (`\label{sec:regI}`, Section 3.1):
  * `\label{prop:lowA1}`: `diamondNet_regimeI_lower_bound` (existential statement).
  * `main.tex:363-370`: `diamondProj₁`, `diamondProj₂`, `diamondProj₃`,
    `diamondAdversaryChannel`, `mem_diamondAdversaryChannel_iff_hammingDist`,
    `isUnambiguous_diamondAdversaryChannel_pow_iff`.
  * `main.tex:371-376`: `diamondProj₁_injOn`, `card_image_diamondProj₁`.
  * `main.tex:380-389`: `diamondMap₁_injOn_proj₁`.
  * `main.tex:398-413`: `diamondNode₂OutputSet`,
    `card_singleton_diamondNode₂OutputSet_le_one`.
  * `\label{prop:upA1}` (`main.tex:417-443`): `diamondNet_regimeI_quad_bound`,
    `diamondNet_regimeI_int_bound`, `diamondNet_regimeI_upper_bound`.
  * `main.tex:331, 445`: `maxCodeCard_diamondNet_regimeI`,
    `multishotCapacityRegimeI_diamondNet`.

## Formalization Notes

* `\label{prop:lowA1}` (`main.tex:336`) states `|C| ≥ |A|^i - 1` universally over every network
  code `F` and unambiguous code `C` (an inversion of the existential lower-bound quantifier; a
  singleton code `{x}` is always unambiguous of size `1 < |A|^i - 1` when `|A|^i ≥ 3`). Formalized
  here in its intended existential form `diamondNet_regimeI_lower_bound`.
* `\label{prop:upA1}` (`main.tex:436`) has a sign typo `|C|^2 - |C| - 1` in the intermediate sum
  display, though the stated bound `|C|^2 + |C| - 1 - |A|^{2i} ≤ 0` (`main.tex:420`) is valid and
  proved directly here.
-/

public section

open InformationTheory

namespace Papers.arxiv_2307_08839

section LowerBound

private lemma two_le_card_pow {A : Type*} [Fintype A] (hA : 2 ≤ Fintype.card A)
    {i : ℕ} (hi : 1 ≤ i) : 2 ≤ Fintype.card A ^ i := by
  calc 2 = 2 ^ 1 := by norm_num
    _ ≤ Fintype.card A ^ 1 := Nat.pow_le_pow_left hA 1
    _ ≤ Fintype.card A ^ i := Nat.pow_le_pow_right (by omega) hi

/-- Existence of a network code and an `i`-shot unambiguous outer code of cardinality `|A|^i - 1`
on `diamondNet` under `diamondAdv` whenever `|A| ≥ 2` and `i ≥ 1`. -/
theorem diamondNet_regimeI_lower_bound (A : Type*) [Fintype A] [Nonempty A]
    (hA : 2 ≤ Fintype.card A) {i : ℕ} (hi : 1 ≤ i) :
    ∃ (F : diamondNet.NetworkCode (Fin i → A))
      (C : Finset (diamondNet.graph.outEdges diamondNet.source → (Fin i → A))),
      C.Nonempty ∧ C.card = Fintype.card A ^ i - 1 ∧
        diamondNet.IsUnambiguousCode diamondAdv (Fin i → A) (twoLevelGraph_isAcyclic _ _) F
          (C : Set _) := by
  classical
  let a₀ : A := Classical.arbitrary A
  let star : Fin i → A := fun _ ↦ a₀
  let f : ∀ k : Fin 2,
      (Fin (twoBranch 1 2 k) → (Fin i → A)) → (Fin (twoBranch 1 1 k) → (Fin i → A)) :=
    fun
    | ⟨0, _⟩ => fun u _ ↦ u 0
    | ⟨1, _⟩ => fun u _ ↦ if u 0 = u 1 then u 0 else star
  let F : diamondNet.NetworkCode (Fin i → A) :=
    mkTwoLevelCode (twoBranch 1 2) (twoBranch 1 1) f
  let enc : (Fin i → A) → (diamondNet.graph.outEdges diamondNet.source → (Fin i → A)) :=
    fun w ↦ (diamondInEquiv (Fin i → A)).symm (w, w, w)
  let C : Finset (diamondNet.graph.outEdges diamondNet.source → (Fin i → A)) :=
    (Finset.univ.filter fun w : Fin i → A ↦ w ≠ star).image enc
  have henc_inj : Function.Injective enc := fun w₁ w₂ h ↦ by
    have h' := congrArg (diamondInEquiv (Fin i → A)) h
    simp only [enc, Equiv.apply_symm_apply, Prod.mk.injEq] at h'
    exact h'.1
  have hfilter : (Finset.univ.filter fun w : Fin i → A ↦ w ≠ star) = Finset.univ.erase star := by
    ext w; simp
  have hcard : C.card = Fintype.card A ^ i - 1 := by
    rw [Finset.card_image_of_injective _ henc_inj, hfilter,
      Finset.card_erase_of_mem (Finset.mem_univ star), Finset.card_univ, Fintype.card_fun,
      Fintype.card_fin]
  have hpow2 := two_le_card_pow hA hi
  have hne : C.Nonempty := Finset.card_pos.mp (by omega)
  have hf1 : ∀ z : Fin i → A, diamondMap₁ F z = z := fun z ↦ by simp [F, f]
  have hf2 : ∀ p : (Fin i → A) × (Fin i → A),
      diamondMap₂ F p = if p.1 = p.2 then p.1 else star := fun p ↦ by simp [F, f]
  have hout_char : ∀ (w : Fin i → A) (y : diamondNet.graph.inEdges .terminal → (Fin i → A)),
      y ∈ diamondNet.transferChannel diamondAdv (Fin i → A) (twoLevelGraph_isAcyclic _ _) F
          (diamondNet.graph.outEdges diamondNet.source)
          (diamondNet.graph.inEdges .terminal) (enc w) →
        (diamondOutEquiv (Fin i → A) y).2 = w ∨
          ((diamondOutEquiv (Fin i → A) y).1 = w ∧
            ((diamondOutEquiv (Fin i → A) y).2 = w ∨
              (diamondOutEquiv (Fin i → A) y).2 = star)) := by
    intro w y hy
    rw [mem_diamondTransferChannel_iff] at hy
    dsimp only [Equiv.toFun_as_coe] at hy
    have henc_eval : diamondInEquiv (Fin i → A) (enc w) = (w, w, w) :=
      (diamondInEquiv (Fin i → A)).apply_symm_apply (w, w, w)
    rcases hy with ⟨a₁', _, hb₂⟩ | ⟨a₂', hb₁, hb₂⟩ | ⟨a₃', hb₁, hb₂⟩
    · exact Or.inl (by rw [hb₂, henc_eval, hf2]; simp)
    · refine Or.inr ⟨by rw [hb₁, henc_eval, hf1], ?_⟩
      rw [hb₂, henc_eval, hf2]
      split_ifs with h
      · exact Or.inl h
      · exact Or.inr rfl
    · refine Or.inr ⟨by rw [hb₁, henc_eval, hf1], ?_⟩
      rw [hb₂, henc_eval, hf2]
      split_ifs with h
      · exact Or.inl rfl
      · exact Or.inr rfl
  refine ⟨F, C, hne, hcard, ?_⟩
  rw [isUnambiguousCode_twoLevel_iff, AdversarialChannel.isUnambiguous_iff]
  intro x hx y hy hxy
  rw [Finset.mem_coe, Finset.mem_image] at hx hy
  obtain ⟨w₁, hw₁, rfl⟩ := hx
  obtain ⟨w₂, hw₂, rfl⟩ := hy
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw₁ hw₂
  have hw12 : w₁ ≠ w₂ := fun h ↦ hxy (congrArg enc h)
  rw [Set.disjoint_left]
  intro z hz₁ hz₂
  rcases hout_char w₁ z hz₁ with h1b | ⟨h1a, h1b | h1b⟩ <;>
    rcases hout_char w₂ z hz₂ with h2b | ⟨h2a, h2b | h2b⟩ <;>
    first
    | exact hw12 (h1b.symm.trans h2b)
    | exact hw12 (h1a.symm.trans h2a)
    | exact hw₁ (h1b.symm.trans h2b)
    | exact hw₂ (h2b.symm.trans h1b)

/-- Lower bound `|A|^i - 1 ≤ M_1(D, A_D; A^i)` for `|A| ≥ 2` and `i ≥ 1`. -/
theorem le_maxCodeCard_diamondNet_regimeI (A : Type*) [Fintype A] [Nonempty A]
    (hA : 2 ≤ Fintype.card A) {i : ℕ} (hi : 1 ≤ i) :
    Fintype.card A ^ i - 1 ≤
      diamondNet.maxCodeCard diamondAdv (Fin i → A) (twoLevelGraph_isAcyclic _ _) := by
  obtain ⟨F, C, hne, hcard, hC⟩ := diamondNet_regimeI_lower_bound A hA hi
  exact hcard ▸ AdversarialNetwork.card_le_maxCodeCard diamondNet diamondAdv (Fin i → A)
    (twoLevelGraph_isAcyclic _ _) F hne hC

end LowerBound

section ProjectionsAndAdversary

/-- Projection of an `i`-shot Diamond Network source vector onto the `i` symbols of edge `e_1`. -/
def diamondProj₁ {A : Type*} {i : ℕ}
    (x : diamondNet.graph.outEdges diamondNet.source → (Fin i → A)) : Fin i → A :=
  fun r ↦ (diamondInEquiv (Fin i → A) x).1 r

/-- Projection of an `i`-shot Diamond Network source vector onto the `i` symbols of edge `e_2`. -/
def diamondProj₂ {A : Type*} {i : ℕ}
    (x : diamondNet.graph.outEdges diamondNet.source → (Fin i → A)) : Fin i → A :=
  fun r ↦ (diamondInEquiv (Fin i → A) x).2.1 r

/-- Projection of an `i`-shot Diamond Network source vector onto the `i` symbols of edge `e_3`. -/
def diamondProj₃ {A : Type*} {i : ℕ}
    (x : diamondNet.graph.outEdges diamondNet.source → (Fin i → A)) : Fin i → A :=
  fun r ↦ (diamondInEquiv (Fin i → A) x).2.2 r

@[simp]
theorem diamondProj₁_symm {A : Type*} {i : ℕ} (a₁ a₂ a₃ : Fin i → A) :
    diamondProj₁ ((diamondInEquiv (Fin i → A)).symm (a₁, a₂, a₃)) = a₁ := by
  change (fun r ↦ ((diamondInEquiv (Fin i → A))
    ((diamondInEquiv (Fin i → A)).symm (a₁, a₂, a₃))).1 r) = a₁
  rw [Equiv.apply_symm_apply]

@[simp]
theorem diamondProj₂_symm {A : Type*} {i : ℕ} (a₁ a₂ a₃ : Fin i → A) :
    diamondProj₂ ((diamondInEquiv (Fin i → A)).symm (a₁, a₂, a₃)) = a₂ := by
  change (fun r ↦ ((diamondInEquiv (Fin i → A))
    ((diamondInEquiv (Fin i → A)).symm (a₁, a₂, a₃))).2.1 r) = a₂
  rw [Equiv.apply_symm_apply]

@[simp]
theorem diamondProj₃_symm {A : Type*} {i : ℕ} (a₁ a₂ a₃ : Fin i → A) :
    diamondProj₃ ((diamondInEquiv (Fin i → A)).symm (a₁, a₂, a₃)) = a₃ := by
  change (fun r ↦ ((diamondInEquiv (Fin i → A))
    ((diamondInEquiv (Fin i → A)).symm (a₁, a₂, a₃))).2.2 r) = a₃
  rw [Equiv.apply_symm_apply]

/-- Decomposition of `diamondInEquiv` into the three edge coordinate projections. -/
theorem diamondInEquiv_eq_proj {A : Type*} {i : ℕ}
    (x : diamondNet.graph.outEdges diamondNet.source → (Fin i → A)) :
    diamondInEquiv (Fin i → A) x = (diamondProj₁ x, diamondProj₂ x, diamondProj₃ x) := by
  rfl

/-- Single-shot Diamond adversary channel `H_D : A × A × A ⇢ A × A × A` corrupting at most one of
the three incoming edges `(e_1, e_2, e_3)`. -/
def diamondAdversaryChannel (A : Type*) : AdversarialChannel (A × A × A) (A × A × A) :=
  fun x ↦ {y | (y.2.1 = x.2.1 ∧ y.2.2 = x.2.2) ∨
    (y.1 = x.1 ∧ y.2.2 = x.2.2) ∨ (y.1 = x.1 ∧ y.2.1 = x.2.1)}

@[simp]
theorem mem_diamondAdversaryChannel {A : Type*} (x y : A × A × A) :
    y ∈ diamondAdversaryChannel A x ↔
      (y.2.1 = x.2.1 ∧ y.2.2 = x.2.2) ∨
        (y.1 = x.1 ∧ y.2.2 = x.2.2) ∨ (y.1 = x.1 ∧ y.2.1 = x.2.1) := by
  rfl

/-- Equivalence between `diamondAdversaryChannel A` and Hamming distance at most `1` on
`Fin 3 → A`. -/
theorem mem_diamondAdversaryChannel_iff_hammingDist {A : Type*} [DecidableEq A]
    (x y : A × A × A) :
    y ∈ diamondAdversaryChannel A x ↔
      hammingDist ![x.1, x.2.1, x.2.2] ![y.1, y.2.1, y.2.2] ≤ 1 := by
  rw [mem_diamondAdversaryChannel]
  let S : Finset (Fin 3) :=
    Finset.univ.filter fun k : Fin 3 ↦ ![x.1, x.2.1, x.2.2] k ≠ ![y.1, y.2.1, y.2.2] k
  change _ ↔ S.card ≤ 1
  have hpair : ∀ {a b : Fin 3}, a ≠ b → a ∈ S → b ∈ S → ¬ S.card ≤ 1 := by
    intro a b hab ha hb hle
    have hsub : ({a, b} : Finset (Fin 3)) ⊆ S :=
      Finset.insert_subset_iff.mpr ⟨ha, Finset.singleton_subset_iff.mpr hb⟩
    have := (Finset.card_le_card hsub).trans hle
    rw [Finset.card_pair hab] at this
    omega
  constructor
  · rintro (⟨h2, h3⟩ | ⟨h1, h3⟩ | ⟨h1, h2⟩)
    · exact (Finset.card_le_card (t := {0}) fun k hk ↦ by fin_cases k <;> simp_all [S]).trans
        (by simp)
    · exact (Finset.card_le_card (t := {1}) fun k hk ↦ by fin_cases k <;> simp_all [S]).trans
        (by simp)
    · exact (Finset.card_le_card (t := {2}) fun k hk ↦ by fin_cases k <;> simp_all [S]).trans
        (by simp)
  · intro hcard
    by_cases h1 : y.1 = x.1
    · by_cases h2 : y.2.1 = x.2.1
      · exact Or.inr (Or.inr ⟨h1, h2⟩)
      · by_cases h3 : y.2.2 = x.2.2
        · exact Or.inr (Or.inl ⟨h1, h3⟩)
        · exact False.elim (hpair (by decide : (1 : Fin 3) ≠ 2)
            (by simp [S, Ne.symm, h2]) (by simp [S, Ne.symm, h3]) hcard)
    · by_cases h2 : y.2.1 = x.2.1
      · by_cases h3 : y.2.2 = x.2.2
        · exact Or.inl ⟨h2, h3⟩
        · exact False.elim (hpair (by decide : (0 : Fin 3) ≠ 2)
            (by simp [S, Ne.symm, h1]) (by simp [S, Ne.symm, h3]) hcard)
      · exact False.elim (hpair (by decide : (0 : Fin 3) ≠ 1)
          (by simp [S, Ne.symm, h1]) (by simp [S, Ne.symm, h2]) hcard)

/-- A code `C ⊆ (Fin i → A × A × A)` is unambiguous for `(diamondAdversaryChannel A).pow i` if and
only if every two distinct codewords differ in all three edge coordinates in at least one round
`r : Fin i`. -/
theorem isUnambiguous_diamondAdversaryChannel_pow_iff {A : Type*} {i : ℕ}
    (C : Set (Fin i → A × A × A)) :
    ((diamondAdversaryChannel A).pow i).IsUnambiguous C ↔
      ∀ x ∈ C, ∀ y ∈ C, x ≠ y →
        ∃ r : Fin i, (x r).1 ≠ (y r).1 ∧ (x r).2.1 ≠ (y r).2.1 ∧ (x r).2.2 ≠ (y r).2.2 := by
  classical
  rw [AdversarialChannel.isUnambiguous_iff]
  refine ⟨fun h x hx y hy hxy ↦ ?_, fun h x hx y hy hxy ↦ ?_⟩
  · by_contra hall
    push Not at hall
    let z : Fin i → A × A × A := fun r ↦
      ((x r).1, (y r).2.1, if (x r).1 = (y r).1 then (x r).2.2 else (y r).2.2)
    have hzx : z ∈ (diamondAdversaryChannel A).pow i x := by
      rw [AdversarialChannel.mem_pow_apply]
      intro r
      rw [mem_diamondAdversaryChannel]
      by_cases h1 : (x r).1 = (y r).1
      · right; left; simp [z, h1]
      · by_cases h2 : (x r).2.1 = (y r).2.1
        · right; right; simp [z, h2]
        · have h3 := hall r h1 h2
          right; left; simp [z, h1, h3]
    have hzy : z ∈ (diamondAdversaryChannel A).pow i y := by
      rw [AdversarialChannel.mem_pow_apply]
      intro r
      rw [mem_diamondAdversaryChannel]
      by_cases h1 : (x r).1 = (y r).1
      · right; right; simp [z, h1]
      · left; simp [z, h1]
    exact Set.disjoint_left.mp (h x hx y hy hxy) hzx hzy
  · rw [Set.disjoint_left]
    intro z hzx hzy
    obtain ⟨r, h1, h2, h3⟩ := h x hx y hy hxy
    have hxr := (AdversarialChannel.mem_pow_apply _ _ _ _).mp hzx r
    have hyr := (AdversarialChannel.mem_pow_apply _ _ _ _).mp hzy r
    rw [mem_diamondAdversaryChannel] at hxr hyr
    rcases hxr with ⟨hx2, hx3⟩ | ⟨hx1, hx3⟩ | ⟨hx1, hx2⟩ <;>
      rcases hyr with ⟨hy2, hy3⟩ | ⟨hy1, hy3⟩ | ⟨hy1, hy2⟩ <;>
      first
      | exact h1 (hx1.symm.trans hy1)
      | exact h2 (hx2.symm.trans hy2)
      | exact h3 (hx3.symm.trans hy3)

end ProjectionsAndAdversary

section StructuralLemmas

private lemma not_disjoint_transferChannel_of_map₁_eq {A : Type*} [Nonempty A] {i : ℕ}
    (F : diamondNet.NetworkCode (Fin i → A))
    {x y : diamondNet.graph.outEdges diamondNet.source → (Fin i → A)}
    (h1 : diamondMap₁ F (diamondProj₁ x) = diamondMap₁ F (diamondProj₁ y)) :
    ¬ Disjoint
      (diamondNet.transferChannel diamondAdv (Fin i → A) (twoLevelGraph_isAcyclic _ _) F
        (diamondNet.graph.outEdges diamondNet.source)
        (diamondNet.graph.inEdges .terminal) x)
      (diamondNet.transferChannel diamondAdv (Fin i → A) (twoLevelGraph_isAcyclic _ _) F
        (diamondNet.graph.outEdges diamondNet.source)
        (diamondNet.graph.inEdges .terminal) y) := by
  intro hdisj
  let out := (diamondOutEquiv (Fin i → A)).symm
    (diamondMap₁ F (diamondProj₁ x), diamondMap₂ F (diamondProj₂ x, diamondProj₃ y))
  have hxin : out ∈ diamondNet.transferChannel diamondAdv (Fin i → A)
      (twoLevelGraph_isAcyclic _ _) F
      (diamondNet.graph.outEdges diamondNet.source)
      (diamondNet.graph.inEdges .terminal) x := by
    rw [mem_diamondTransferChannel_iff]
    exact Or.inr (Or.inr ⟨diamondProj₃ y, by simp [out]; rfl, by simp [out]; rfl⟩)
  have hyin : out ∈ diamondNet.transferChannel diamondAdv (Fin i → A)
      (twoLevelGraph_isAcyclic _ _) F
      (diamondNet.graph.outEdges diamondNet.source)
      (diamondNet.graph.inEdges .terminal) y := by
    rw [mem_diamondTransferChannel_iff]
    exact Or.inr (Or.inl ⟨diamondProj₂ x, by simp [out, h1]; rfl, by simp [out]; rfl⟩)
  exact Set.disjoint_left.mp hdisj hxin hyin

/-- Any unambiguous `i`-shot code `C` on `diamondNet` projects injectively onto edge `e_1`. -/
theorem diamondProj₁_injOn {A : Type*} [Nonempty A] {i : ℕ}
    (F : diamondNet.NetworkCode (Fin i → A))
    {C : Set (diamondNet.graph.outEdges diamondNet.source → (Fin i → A))}
    (hC : diamondNet.IsUnambiguousCode diamondAdv (Fin i → A) (twoLevelGraph_isAcyclic _ _) F C) :
    Set.InjOn diamondProj₁ C := by
  rw [isUnambiguousCode_twoLevel_iff, AdversarialChannel.isUnambiguous_iff] at hC
  intro x hx y hy hproj
  by_contra hxy
  exact not_disjoint_transferChannel_of_map₁_eq F (congrArg (diamondMap₁ F) hproj)
    (hC x hx y hy hxy)

/-- Finset cardinality form of `diamondProj₁_injOn`: `|(C.image diamondProj₁)| = |C|`. -/
theorem card_image_diamondProj₁ {A : Type*} [DecidableEq A] [Nonempty A] {i : ℕ}
    (F : diamondNet.NetworkCode (Fin i → A))
    {C : Finset (diamondNet.graph.outEdges diamondNet.source → (Fin i → A))}
    (hC : diamondNet.IsUnambiguousCode diamondAdv (Fin i → A) (twoLevelGraph_isAcyclic _ _) F
      (C : Set _)) :
    (C.image diamondProj₁).card = C.card :=
  Finset.card_image_of_injOn (diamondProj₁_injOn F hC)

/-- For any unambiguous `i`-shot code `C` on `diamondNet`, the first intermediate node map
`diamondMap₁ F` is injective on `diamondProj₁ '' C`. -/
theorem diamondMap₁_injOn_proj₁ {A : Type*} [Nonempty A] {i : ℕ}
    (F : diamondNet.NetworkCode (Fin i → A))
    {C : Set (diamondNet.graph.outEdges diamondNet.source → (Fin i → A))}
    (hC : diamondNet.IsUnambiguousCode diamondAdv (Fin i → A) (twoLevelGraph_isAcyclic _ _) F C) :
    Set.InjOn (diamondMap₁ F) (diamondProj₁ '' C) := by
  rw [isUnambiguousCode_twoLevel_iff, AdversarialChannel.isUnambiguous_iff] at hC
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hmap
  by_cases hxy : x = y
  · rw [hxy]
  · exact False.elim (not_disjoint_transferChannel_of_map₁_eq F hmap (hC x hx y hy hxy))

/-- Set of possible outputs at intermediate node `V_2` when `x` is transmitted and at most one
edge in `{e_2, e_3}` is corrupted. -/
def diamondNode₂OutputSet {A : Type*} {i : ℕ}
    (F : diamondNet.NetworkCode (Fin i → A))
    (x : diamondNet.graph.outEdges diamondNet.source → (Fin i → A)) : Set (Fin i → A) :=
  {b₂ | (∃ a₂' : Fin i → A, b₂ = diamondMap₂ F (a₂', diamondProj₃ x)) ∨
    (∃ a₃' : Fin i → A, b₂ = diamondMap₂ F (diamondProj₂ x, a₃'))}

@[simp]
theorem mem_diamondNode₂OutputSet {A : Type*} {i : ℕ}
    (F : diamondNet.NetworkCode (Fin i → A))
    (x : diamondNet.graph.outEdges diamondNet.source → (Fin i → A)) (b₂ : Fin i → A) :
    b₂ ∈ diamondNode₂OutputSet F x ↔
      (∃ a₂' : Fin i → A, b₂ = diamondMap₂ F (a₂', diamondProj₃ x)) ∨
        (∃ a₃' : Fin i → A, b₂ = diamondMap₂ F (diamondProj₂ x, a₃')) := by
  rfl

/-- At most one codeword `x ∈ C` in an unambiguous `i`-shot code on `diamondNet` can have a
subsingleton `V_2`-output set `diamondNode₂OutputSet F x`. -/
theorem card_singleton_diamondNode₂OutputSet_le_one {A : Type*} [Nonempty A] {i : ℕ}
    (F : diamondNet.NetworkCode (Fin i → A))
    {C : Finset (diamondNet.graph.outEdges diamondNet.source → (Fin i → A))}
    (hC : diamondNet.IsUnambiguousCode diamondAdv (Fin i → A) (twoLevelGraph_isAcyclic _ _) F
      (C : Set _)) :
    {x ∈ (C : Set _) | Set.Subsingleton (diamondNode₂OutputSet F x)}.ncard ≤ 1 := by
  rw [isUnambiguousCode_twoLevel_iff, AdversarialChannel.isUnambiguous_iff] at hC
  rw [Set.ncard_le_one_iff (C.finite_toSet.subset (Set.sep_subset _ _))]
  intro x y hx hy
  by_contra hxy
  have hx1 : diamondMap₂ F (diamondProj₂ x, diamondProj₃ x) ∈ diamondNode₂OutputSet F x :=
    Or.inl ⟨diamondProj₂ x, rfl⟩
  have hx2 : diamondMap₂ F (diamondProj₂ x, diamondProj₃ y) ∈ diamondNode₂OutputSet F x :=
    Or.inr ⟨diamondProj₃ y, rfl⟩
  have hy1 : diamondMap₂ F (diamondProj₂ x, diamondProj₃ y) ∈ diamondNode₂OutputSet F y :=
    Or.inl ⟨diamondProj₂ x, rfl⟩
  have hy2 : diamondMap₂ F (diamondProj₂ y, diamondProj₃ y) ∈ diamondNode₂OutputSet F y :=
    Or.inl ⟨diamondProj₂ y, rfl⟩
  have heq : diamondMap₂ F (diamondProj₂ x, diamondProj₃ x) =
      diamondMap₂ F (diamondProj₂ y, diamondProj₃ y) :=
    (hx.2 hx1 hx2).trans (hy.2 hy1 hy2)
  let out := (diamondOutEquiv (Fin i → A)).symm
    (diamondMap₁ F (diamondProj₁ y), diamondMap₂ F (diamondProj₂ x, diamondProj₃ x))
  have hxin : out ∈ diamondNet.transferChannel diamondAdv (Fin i → A)
      (twoLevelGraph_isAcyclic _ _) F
      (diamondNet.graph.outEdges diamondNet.source)
      (diamondNet.graph.inEdges .terminal) x := by
    rw [mem_diamondTransferChannel_iff]
    exact Or.inl ⟨diamondProj₁ y, by simp [out], by simp [out]; rfl⟩
  have hyin : out ∈ diamondNet.transferChannel diamondAdv (Fin i → A)
      (twoLevelGraph_isAcyclic _ _) F
      (diamondNet.graph.outEdges diamondNet.source)
      (diamondNet.graph.inEdges .terminal) y := by
    rw [mem_diamondTransferChannel_iff]
    exact Or.inl ⟨diamondProj₁ y, by simp [out], by simp [out, heq]; rfl⟩
  exact Set.disjoint_left.mp (hC x hx.1 y hy.1 hxy) hxin hyin

end StructuralLemmas

section UpperBoundAndCapacity

/-- Quadratic upper bound `|C|^2 + |C| ≤ |A|^{2i} + 1` on any finite unambiguous `i`-shot outer code
`C` on `diamondNet`. -/
theorem diamondNet_regimeI_quad_bound {A : Type*} [Fintype A] [Nonempty A] {i : ℕ}
    (F : diamondNet.NetworkCode (Fin i → A))
    {C : Finset (diamondNet.graph.outEdges diamondNet.source → (Fin i → A))}
    (hC : diamondNet.IsUnambiguousCode diamondAdv (Fin i → A) (twoLevelGraph_isAcyclic _ _) F
      (C : Set _)) :
    C.card ^ 2 + C.card ≤ Fintype.card A ^ (2 * i) + 1 := by
  classical
  have hC' := (isUnambiguousCode_twoLevel_iff _ _ _ _ _ _).mp hC
  rw [AdversarialChannel.isUnambiguous_iff] at hC'
  let Ω₁ x : Finset ((Fin i → A) × (Fin i → A)) := C.image fun y ↦
    (diamondMap₁ F (diamondProj₁ y), diamondMap₂ F (diamondProj₂ x, diamondProj₃ x))
  let Ω₂ x : Finset (Fin i → A) :=
    (Finset.univ.image fun a₂' : Fin i → A ↦ diamondMap₂ F (a₂', diamondProj₃ x)) ∪
      (Finset.univ.image fun a₃' : Fin i → A ↦ diamondMap₂ F (diamondProj₂ x, a₃'))
  let Ω₂pair x : Finset ((Fin i → A) × (Fin i → A)) :=
    (Ω₂ x).image fun b₂ ↦ (diamondMap₁ F (diamondProj₁ x), b₂)
  let Ω x : Finset ((Fin i → A) × (Fin i → A)) := Ω₁ x ∪ Ω₂pair x
  have hmem_tc : ∀ x p, p ∈ Ω x →
      (diamondOutEquiv (Fin i → A)).symm p ∈
        diamondNet.transferChannel diamondAdv (Fin i → A) (twoLevelGraph_isAcyclic _ _) F
          (diamondNet.graph.outEdges diamondNet.source)
          (diamondNet.graph.inEdges .terminal) x := by
    intro x p hp
    rw [mem_diamondTransferChannel_iff]
    simp only [Ω, Ω₁, Ω₂pair, Finset.mem_union, Finset.mem_image] at hp
    rcases hp with ⟨y, _, hpy⟩ | ⟨b₂, hb₂_mem, hpb⟩
    · rw [← hpy]
      exact Or.inl ⟨diamondProj₁ y, by simp, by simp; rfl⟩
    · simp only [Ω₂, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hb₂_mem
      rcases hb₂_mem with ⟨a₂', hb₂⟩ | ⟨a₃', hb₂⟩
      · rw [← hpb, ← hb₂]
        exact Or.inr (Or.inl ⟨a₂', by simp; rfl, by simp; rfl⟩)
      · rw [← hpb, ← hb₂]
        exact Or.inr (Or.inr ⟨a₃', by simp; rfl, by simp; rfl⟩)
  have hdisj_Ω : (C : Set _).PairwiseDisjoint Ω := by
    intro x hx y hy hxy
    change Disjoint (Ω x) (Ω y)
    rw [Finset.disjoint_left]
    intro p hpx hpy
    exact Set.disjoint_left.mp (hC' x hx y hy hxy) (hmem_tc x p hpx) (hmem_tc y p hpy)
  have hsum_ub : ∑ x ∈ C, (Ω x).card ≤ Fintype.card A ^ (2 * i) := by
    rw [← Finset.card_biUnion hdisj_Ω]
    calc (C.biUnion Ω).card
        ≤ Fintype.card ((Fin i → A) × (Fin i → A)) := Finset.card_le_univ _
      _ = Fintype.card A ^ i * Fintype.card A ^ i := by simp [Fintype.card_prod]
      _ = Fintype.card A ^ (2 * i) := by rw [← pow_add, two_mul]
  have hcard_Ω₁ : ∀ x, (Ω₁ x).card = C.card := fun x ↦
    Finset.card_image_of_injOn fun y₁ hy₁ y₂ hy₂ heq ↦
      diamondProj₁_injOn F hC hy₁ hy₂
        (diamondMap₁_injOn_proj₁ F hC ⟨y₁, hy₁, rfl⟩ ⟨y₂, hy₂, rfl⟩ (Prod.mk.inj heq).1)
  have hcard_Ω₂pair : ∀ x, (Ω₂pair x).card = (Ω₂ x).card := fun x ↦
    Finset.card_image_of_injOn fun _ _ _ _ h ↦ (Prod.mk.inj h).2
  have hcard_inter : ∀ x, (Ω₁ x ∩ Ω₂pair x).card ≤ 1 := by
    intro x
    rw [Finset.card_le_one]
    intro p hp q hq
    simp only [Ω₁, Ω₂pair, Finset.mem_inter, Finset.mem_image] at hp hq
    obtain ⟨⟨y₁, _, hp1⟩, ⟨b₁, _, hp2⟩⟩ := hp
    obtain ⟨⟨y₂, _, hq1⟩, ⟨b₂, _, hq2⟩⟩ := hq
    rw [← hp1, ← hq1]
    congr 1
    exact ((congrArg Prod.fst hp1).trans (congrArg Prod.fst hp2).symm).trans
      ((congrArg Prod.fst hq2).trans (congrArg Prod.fst hq1).symm)
  have hΩ₂_coe : ∀ x, (Ω₂ x : Set (Fin i → A)) = diamondNode₂OutputSet F x := fun x ↦ by
    ext b₂
    simp only [Ω₂, Finset.coe_union, Finset.coe_image, Finset.coe_univ, Set.image_univ,
      Set.mem_union, Set.mem_range, mem_diamondNode₂OutputSet, eq_comm]
  let S := C.filter fun x ↦ Set.Subsingleton (diamondNode₂OutputSet F x)
  have hS_le : S.card ≤ 1 := by
    rw [← Set.ncard_coe_finset]
    simpa [S, Finset.coe_filter] using card_singleton_diamondNode₂OutputSet_le_one F hC
  have hpointwise : ∀ x ∈ C, C.card + 1 ≤ (Ω x).card + if x ∈ S then 1 else 0 := by
    intro x hxC
    have hunion := Finset.card_union_add_card_inter (Ω₁ x) (Ω₂pair x)
    change (Ω x).card + (Ω₁ x ∩ Ω₂pair x).card = (Ω₁ x).card + (Ω₂pair x).card at hunion
    rw [hcard_Ω₁, hcard_Ω₂pair] at hunion
    have hinter := hcard_inter x
    have hpos₂ : 1 ≤ (Ω₂ x).card := Finset.card_pos.mpr
      ⟨diamondMap₂ F (diamondProj₂ x, diamondProj₃ x), by
        simp only [Ω₂, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
        exact Or.inl ⟨diamondProj₂ x, rfl⟩⟩
    by_cases hxS : x ∈ S
    · simp only [hxS, ↓reduceIte]; omega
    · simp only [hxS, ↓reduceIte, add_zero]
      have hnot_sub : ¬ Set.Subsingleton (diamondNode₂OutputSet F x) := fun hsub ↦
        hxS (Finset.mem_filter.mpr ⟨hxC, hsub⟩)
      have htwo₂ : 2 ≤ (Ω₂ x).card := by
        by_contra hlt
        have hsub : (Ω₂ x : Set (Fin i → A)).Subsingleton :=
          Finset.card_le_one.mp (by omega : (Ω₂ x).card ≤ 1)
        rw [hΩ₂_coe x] at hsub
        exact hnot_sub hsub
      omega
  have hsum_lb : C.card ^ 2 + C.card ≤ ∑ x ∈ C, (Ω x).card + 1 := by
    have hsum := Finset.sum_le_sum hpointwise
    rw [Finset.sum_const, smul_eq_mul, Finset.sum_add_distrib, Finset.sum_boole,
      Nat.cast_id, Finset.filter_mem_eq_inter] at hsum
    have hfilt_le : (C ∩ S).card ≤ 1 :=
      (Finset.card_le_card Finset.inter_subset_right).trans hS_le
    have hmul : C.card ^ 2 + C.card = C.card * (C.card + 1) := by ring
    omega
  omega

/-- Integer inequality `|C|^2 + |C| - 1 - |A|^{2i} ≤ 0` for any finite unambiguous `i`-shot
outer code `C` on `diamondNet`. -/
theorem diamondNet_regimeI_int_bound {A : Type*} [Fintype A] [Nonempty A] {i : ℕ}
    (F : diamondNet.NetworkCode (Fin i → A))
    {C : Finset (diamondNet.graph.outEdges diamondNet.source → (Fin i → A))}
    (hC : diamondNet.IsUnambiguousCode diamondAdv (Fin i → A) (twoLevelGraph_isAcyclic _ _) F
      (C : Set _)) :
    (C.card : ℤ) ^ 2 + (C.card : ℤ) - 1 - (Fintype.card A : ℤ) ^ (2 * i) ≤ 0 := by
  have hz : ((C.card ^ 2 + C.card : ℕ) : ℤ) ≤ ((Fintype.card A ^ (2 * i) + 1 : ℕ) : ℤ) :=
    Int.ofNat_le.mpr (diamondNet_regimeI_quad_bound F hC)
  push_cast at hz; linarith

/-- Cardinality upper bound `|C| ≤ |A|^i - 1` for every finite unambiguous `i`-shot outer code `C`
on `diamondNet` when `|A| ≥ 2` and `i ≥ 1`. -/
theorem diamondNet_regimeI_upper_bound {A : Type*} [Fintype A] [Nonempty A]
    (hA : 2 ≤ Fintype.card A) {i : ℕ} (hi : 1 ≤ i)
    (F : diamondNet.NetworkCode (Fin i → A))
    {C : Finset (diamondNet.graph.outEdges diamondNet.source → (Fin i → A))}
    (hC : diamondNet.IsUnambiguousCode diamondAdv (Fin i → A) (twoLevelGraph_isAcyclic _ _) F
      (C : Set _)) :
    C.card ≤ Fintype.card A ^ i - 1 := by
  have hquad := diamondNet_regimeI_quad_bound F hC
  have hpow2 := two_le_card_pow hA hi
  rw [mul_comm, pow_mul] at hquad
  by_contra hlt
  have hsq : (Fintype.card A ^ i) ^ 2 ≤ C.card ^ 2 := Nat.pow_le_pow_left (by omega) 2
  omega

/-- Exact maximum unambiguous `i`-shot code cardinality `M_1(D, A_D; A^i) = |A|^i - 1` on the
Diamond Network in Regime I for `|A| ≥ 2` and `i ≥ 1`. -/
theorem maxCodeCard_diamondNet_regimeI (A : Type*) [Fintype A] [Nonempty A]
    (hA : 2 ≤ Fintype.card A) {i : ℕ} (hi : 1 ≤ i) :
    diamondNet.maxCodeCard diamondAdv (Fin i → A) (twoLevelGraph_isAcyclic _ _) =
      Fintype.card A ^ i - 1 :=
  le_antisymm ((AdversarialNetwork.maxCodeCard_le_iff _ _ _ _ _).mpr fun F _ _ hC ↦
      diamondNet_regimeI_upper_bound hA hi F hC)
    (le_maxCodeCard_diamondNet_regimeI A hA hi)

/-- Exact `i`-shot capacity `C_i(D, A_D) = log_{|A|}(|A|^i - 1) / i` of the Diamond Network in
Regime I for `|A| ≥ 2` and `i ≥ 1`. -/
theorem multishotCapacityRegimeI_diamondNet (A : Type*) [Fintype A] [Nonempty A]
    (hA : 2 ≤ Fintype.card A) {i : ℕ} (hi : 1 ≤ i) :
    multishotCapacityRegimeI diamondNet diamondAdv A (twoLevelGraph_isAcyclic _ _) i =
      Real.logb (Fintype.card A) ((Fintype.card A : ℝ) ^ i - 1) / i := by
  rw [multishotCapacityRegimeI_def, maxCodeCard_diamondNet_regimeI A hA hi,
    Nat.cast_sub (Nat.one_le_pow i (Fintype.card A) (by omega)), Nat.cast_pow, Nat.cast_one]

end UpperBoundAndCapacity

end Papers.arxiv_2307_08839
