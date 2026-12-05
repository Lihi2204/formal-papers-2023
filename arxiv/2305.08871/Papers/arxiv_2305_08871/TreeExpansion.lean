module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kurusch Ebrahimi-Fard, Frederic Patras,
   "Effective Action in Free Probability", arXiv:2305.08871, https://arxiv.org/abs/2305.08871,
   DOI: https://doi.org/10.61102/1024-2953-mprf.2024.30.1.006. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_08871.GraphicalCalculus

import Mathlib.Tactic.Ring

/-!
# Characteristic-Path Generation and General Tree Expansion

Formalization of Section 6.2 (part 2) of Ebrahimi-Fard and Patras, *Effective Action in Free
Probability* (`arXiv:2305.08871v1`), proving the recursive characteristic-path generation of
admissible trees and Theorem `\label{thm:treeexpansion}` (`\eqref{Feynman}`) for all `n ≥ 2`
under standard Lean axioms.

## Main declarations

- `treeEdgeSubst`, `treeEdgeSubst_def`, `numLeaves_treeEdgeSubst`, `treeVertexAppend`,
  `treeVertexAppend_def`, `numLeaves_treeVertexAppend`, `arity_succ_three_cases`.
- `feynmanRule_treeEdgeSubst`, `feynmanRule_treeVertexAppend`, `yDerivInPhi_sum_feynmanRule`.
- `treeExpansion`, `treeExpansion_word`, `wordDeriv_constantCoeff_eq_sum_offTree`.

## Source correspondence

- `1PI_final-arXiv-1.tex`, Section `\label{ssec:planargraphcalc}`
  (recursive characteristic-path generation `L1471–1691`, Feynman-rule derivative correspondence
  `L1886–1891`, and Theorem `\label{thm:treeexpansion}`, `\eqref{Feynman}`).
-/

public section
noncomputable section
namespace Papers.arxiv_2305_08871

open Finset TauCeti
open ReducedPlanarTree (numLeaves_node numLeaves_leaf numLeaves_pos numLeaves_eq_one_iff
  corolla corolla_def)

/-! ### Characteristic-path local operations and 3-way tree partition -/

section TreePartition

/-- Edge substitution on the root-most characteristic-path edge (`L1611–1689`): grafts a new
leaf as the second input of a new binary root whose first input is `t`. -/
def treeEdgeSubst (t : ReducedPlanarTree) : ReducedPlanarTree :=
  .node 0 ![t, .leaf]

theorem treeEdgeSubst_def (t : ReducedPlanarTree) :
    treeEdgeSubst t = .node 0 ![t, .leaf] := by
  rfl

@[simp] theorem numLeaves_treeEdgeSubst (t : ReducedPlanarTree) :
    (treeEdgeSubst t).numLeaves = t.numLeaves + 1 := by
  simp [treeEdgeSubst_def, Fin.sum_univ_two]

theorem treeEdgeSubst_injective : Function.Injective treeEdgeSubst := by
  intro t₁ t₂ h
  have hfn : (![t₁, .leaf] : Fin 2 → ReducedPlanarTree) = ![t₂, .leaf] := by
    simpa [treeEdgeSubst_def] using h
  exact congrFun hfn 0

/-- Vertex attachment on the characteristic path (`L1530–1609`): appends a new leaf as the
last child of a root vertex `node m c`. -/
def treeVertexAppend {m : ℕ} (c : Fin (m + 2) → ReducedPlanarTree) : ReducedPlanarTree :=
  .node (m + 1) (Fin.snoc c .leaf)

theorem treeVertexAppend_def {m : ℕ} (c : Fin (m + 2) → ReducedPlanarTree) :
    treeVertexAppend c = .node (m + 1) (Fin.snoc c .leaf) := by
  rfl

@[simp] theorem numLeaves_treeVertexAppend {m : ℕ} (c : Fin (m + 2) → ReducedPlanarTree) :
    (treeVertexAppend c).numLeaves = (ReducedPlanarTree.node m c).numLeaves + 1 := by
  simp [treeVertexAppend_def, Fin.sum_univ_castSucc]

/-- Three-way characteristic-path partition of `ReducedPlanarTree.Arity (k + 1)` for `0 < k`:
every `(k + 1)`-leaf tree arises either by deepening the last subtree (when it has `≥ 2` leaves),
by vertex attachment onto a `k`-leaf non-leaf tree, or by edge substitution on a `k`-leaf tree. -/
theorem arity_succ_three_cases {k : ℕ} (hk : 0 < k) (T' : ReducedPlanarTree.Arity (k + 1)) :
    (∃ (m' : ℕ) (c' : Fin (m' + 2) → ReducedPlanarTree),
      T'.1 = .node m' c' ∧ 2 ≤ (c' (Fin.last (m' + 1))).numLeaves ∧
        ∑ j : Fin (m' + 1), (c' j.castSucc).numLeaves < k ∧
        (c' (Fin.last (m' + 1))).numLeaves =
          k + 1 - ∑ j : Fin (m' + 1), (c' j.castSucc).numLeaves) ∨
    (∃ (m : ℕ) (c : Fin (m + 2) → ReducedPlanarTree),
      (ReducedPlanarTree.node m c).numLeaves = k ∧ T'.1 = treeVertexAppend c) ∨
    (∃ t : ReducedPlanarTree.Arity k, T'.1 = treeEdgeSubst t.1) := by
  rcases T' with ⟨t', ht'⟩
  cases t' with
  | leaf =>
    simp only [numLeaves_leaf] at ht'
    omega
  | node m' c' =>
    have hsum : (∑ j : Fin (m' + 1), (c' j.castSucc).numLeaves) +
        (c' (Fin.last (m' + 1))).numLeaves = k + 1 := by
      simpa [numLeaves_node, Fin.sum_univ_castSucc] using ht'
    have hpos := (c' (Fin.last (m' + 1))).numLeaves_pos
    by_cases hlast : 2 ≤ (c' (Fin.last (m' + 1))).numLeaves
    · refine Or.inl ⟨m', c', rfl, hlast, by omega, by omega⟩
    · have hleaf : c' (Fin.last (m' + 1)) = .leaf :=
        (numLeaves_eq_one_iff _).mp (by omega)
      cases m' with
      | zero =>
        have h1 : (c' (Fin.last 1)).numLeaves = 1 := by
          simpa using congrArg ReducedPlanarTree.numLeaves hleaf
        have hsum' : (c' 0).numLeaves + (c' (Fin.last 1)).numLeaves = k + 1 := by
          simpa [numLeaves_node, Fin.sum_univ_two, Fin.last] using ht'
        refine Or.inr (Or.inr ⟨⟨c' 0, by omega⟩, ?_⟩)
        simp only [treeEdgeSubst_def]
        congr 1
        ext i
        fin_cases i
        · rfl
        · exact hleaf
      | succ m =>
        have h1 : (c' (Fin.last (m + 2))).numLeaves = 1 := by
          simpa using congrArg ReducedPlanarTree.numLeaves hleaf
        have hsum' : (∑ j : Fin (m + 2), (c' j.castSucc).numLeaves) +
            (c' (Fin.last (m + 2))).numLeaves = k + 1 := by
          simpa [numLeaves_node, Fin.sum_univ_castSucc] using ht'
        refine Or.inr (Or.inl ⟨m, fun j => c' j.castSucc, ?_, ?_⟩)
        · simp only [numLeaves_node]
          omega
        · simp only [treeVertexAppend_def]
          congr 1
          ext i
          refine Fin.lastCases ?_ ?_ i
          · simp [hleaf]
          · intro j; simp

private abbrev Trunk (k : ℕ) : Type :=
  Σ m : Fin k, {c : Fin (m.1 + 1) → ReducedPlanarTree // ∑ j, (c j).numLeaves < k}

private lemma trunk_child_le {k m : ℕ} {c : Fin (m + 1) → ReducedPlanarTree}
    (hc : ∑ j : Fin (m + 1), (c j).numLeaves < k) (j : Fin (m + 1)) :
    (c j).numLeaves ≤ k := by
  have hle := Finset.single_le_sum (f := fun i : Fin (m + 1) => (c i).numLeaves)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
  omega

private instance (k : ℕ) : Finite (Trunk k) := by
  have hfin : ∀ m : Fin k,
      Finite {c : Fin (m.1 + 1) → ReducedPlanarTree // ∑ j, (c j).numLeaves < k} := by
    intro m
    let f : {c : Fin (m.1 + 1) → ReducedPlanarTree // ∑ j, (c j).numLeaves < k} →
        (Fin (m.1 + 1) → {t : ReducedPlanarTree // t.numLeaves ≤ k}) :=
      fun ⟨c, hc⟩ j => ⟨c j, trunk_child_le hc j⟩
    refine Finite.of_injective f fun ⟨c₁, h₁⟩ ⟨c₂, h₂⟩ heq => Subtype.ext ?_
    ext j
    exact congrArg Subtype.val (congrFun heq j)
  infer_instance

private noncomputable instance (k : ℕ) : Fintype (Trunk k) :=
  Fintype.ofFinite _

private abbrev trunkOffSum {k : ℕ} (p : Trunk k) : ℕ :=
  ∑ j : Fin (p.1.1 + 1), (p.2.1 j).numLeaves

private lemma one_le_trunkOffSum {k : ℕ} (p : Trunk k) : 1 ≤ trunkOffSum p := by
  have h0 : (0 : Fin (p.1.1 + 1)) ∈ univ := mem_univ _
  have hle := Finset.single_le_sum (f := fun j : Fin (p.1.1 + 1) => (p.2.1 j).numLeaves)
    (fun _ _ => Nat.zero_le _) h0
  have hpos := (p.2.1 0).numLeaves_pos
  exact le_trans hpos hle

private lemma offSum_lt_of_node {k m : ℕ} (c : Fin (m + 2) → ReducedPlanarTree)
    (hc : (ReducedPlanarTree.node m c).numLeaves = k) :
    ∑ j : Fin (m + 1), (c j.castSucc).numLeaves < k := by
  have hsum : (∑ j : Fin (m + 1), (c j.castSucc).numLeaves) +
      (c (Fin.last (m + 1))).numLeaves = k := by
    simpa [numLeaves_node, Fin.sum_univ_castSucc] using hc
  have hpos := (c (Fin.last (m + 1))).numLeaves_pos
  omega

private lemma arity_lt_of_offSum {k m : ℕ} (c : Fin (m + 1) → ReducedPlanarTree)
    (hc : ∑ j : Fin (m + 1), (c j).numLeaves < k) : m < k := by
  have h := Finset.sum_le_sum (s := (univ : Finset (Fin (m + 1))))
    (fun j _ => Nat.succ_le_iff.mpr (c j).numLeaves_pos)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Nat.nsmul_eq_mul] at h
  omega

private def arityVertexAppend {k : ℕ} (hk : 2 ≤ k) (T : ReducedPlanarTree.Arity k) :
    ReducedPlanarTree.Arity (k + 1) :=
  match T with
  | ⟨.leaf, ht⟩ => absurd ht (by simp; omega)
  | ⟨.node _ c, ht⟩ => ⟨treeVertexAppend c, by simpa [numLeaves_treeVertexAppend] using ht⟩

private lemma sigma_arity_ext {α : Type*} {f : α → ℕ} {a₁ a₂ : α} (ha : a₁ = a₂)
    {x₁ : ReducedPlanarTree.Arity (f a₁)} {x₂ : ReducedPlanarTree.Arity (f a₂)}
    (hx : x₁.1 = x₂.1) :
    (⟨a₁, x₁⟩ : Σ a, ReducedPlanarTree.Arity (f a)) = ⟨a₂, x₂⟩ := by
  subst ha
  congr 1
  exact Subtype.ext hx

private def arityEquivTrunkSigma (k : ℕ) (hk : 2 ≤ k) :
    ReducedPlanarTree.Arity k ≃ Σ p : Trunk k, ReducedPlanarTree.Arity (k - trunkOffSum p) where
  toFun T :=
    match T with
    | ⟨.leaf, ht⟩ => absurd ht (by simp; omega)
    | ⟨.node m c, ht⟩ =>
      have hoff : ∑ j : Fin (m + 1), (c j.castSucc).numLeaves < k := offSum_lt_of_node c ht
      have hm : m < k := arity_lt_of_offSum (fun j => c j.castSucc) hoff
      have hsum : (∑ j : Fin (m + 1), (c j.castSucc).numLeaves) +
          (c (Fin.last (m + 1))).numLeaves = k := by
        simpa [numLeaves_node, Fin.sum_univ_castSucc] using ht
      ⟨⟨⟨m, hm⟩, ⟨fun j => c j.castSucc, hoff⟩⟩, ⟨c (Fin.last (m + 1)), by
        dsimp only [trunkOffSum]; omega⟩⟩
  invFun x :=
    ⟨.node x.1.1.1 (Fin.snoc x.1.2.1 x.2.1), by
      have hoff : ∑ j : Fin (x.1.1.1 + 1), (x.1.2.1 j).numLeaves < k := x.1.2.2
      have hx : x.2.1.numLeaves = k - ∑ j : Fin (x.1.1.1 + 1), (x.1.2.1 j).numLeaves := x.2.2
      rw [numLeaves_node, Fin.sum_univ_castSucc]
      simp only [Fin.snoc_castSucc, Fin.snoc_last]
      omega⟩
  left_inv T := by
    rcases T with ⟨t, ht⟩
    cases t with
    | leaf =>
      simp only [numLeaves_leaf] at ht
      omega
    | node m c =>
      apply Subtype.ext
      dsimp only
      congr 1
      ext i
      refine Fin.lastCases ?_ ?_ i
      · simp
      · intro j; simp
  right_inv x := by
    rcases x with ⟨⟨⟨m, hm⟩, ⟨c_off, hoff⟩⟩, ⟨s, hs⟩⟩
    dsimp only
    refine sigma_arity_ext (f := fun p : Trunk k => k - trunkOffSum p) ?_ ?_
    · refine Sigma.ext rfl (heq_of_eq (Subtype.ext ?_))
      ext j; simp
    · simp

private def aritySuccPartitionEquiv (k : ℕ) (hk : 2 ≤ k) :
    ReducedPlanarTree.Arity (k + 1) ≃
      (Σ p : Trunk k, ReducedPlanarTree.Arity (k - trunkOffSum p + 1)) ⊕
        ReducedPlanarTree.Arity k ⊕ ReducedPlanarTree.Arity k where
  toFun T' :=
    match T' with
    | ⟨.leaf, ht'⟩ => absurd ht' (by simp; omega)
    | ⟨.node m' c', ht'⟩ =>
      if hlast : 2 ≤ (c' (Fin.last (m' + 1))).numLeaves then
        have hsum : (∑ j : Fin (m' + 1), (c' j.castSucc).numLeaves) +
            (c' (Fin.last (m' + 1))).numLeaves = k + 1 := by
          simpa [numLeaves_node, Fin.sum_univ_castSucc] using ht'
        have hoff : ∑ j : Fin (m' + 1), (c' j.castSucc).numLeaves < k := by omega
        have hm' : m' < k := arity_lt_of_offSum (fun j => c' j.castSucc) hoff
        Sum.inl ⟨⟨⟨m', hm'⟩, ⟨fun j => c' j.castSucc, hoff⟩⟩,
          ⟨c' (Fin.last (m' + 1)), by dsimp only [trunkOffSum]; omega⟩⟩
      else
        match m', c', ht', hlast with
        | 0, c', ht', hlast =>
          have hpos := (c' 1).numLeaves_pos
          have hlast' : (c' 1).numLeaves < 2 := by simpa [Fin.last] using hlast
          have hsum : (c' 0).numLeaves + (c' 1).numLeaves = k + 1 := by
            simpa [numLeaves_node, Fin.sum_univ_two] using ht'
          Sum.inr (Sum.inr ⟨c' 0, by omega⟩)
        | m + 1, c', ht', hlast =>
          have hpos := (c' (Fin.last (m + 2))).numLeaves_pos
          have hlast' : (c' (Fin.last (m + 2))).numLeaves < 2 := by simpa using hlast
          have hsum : (∑ j : Fin (m + 2), (c' j.castSucc).numLeaves) +
              (c' (Fin.last (m + 2))).numLeaves = k + 1 := by
            simpa [numLeaves_node, Fin.sum_univ_castSucc] using ht'
          Sum.inr (Sum.inl ⟨.node m (fun j => c' j.castSucc), by
            simp only [numLeaves_node]; omega⟩)
  invFun x :=
    match x with
    | Sum.inl ⟨p, s'⟩ =>
      ⟨.node p.1.1 (Fin.snoc p.2.1 s'.1), by
        have hoff : ∑ j : Fin (p.1.1 + 1), (p.2.1 j).numLeaves < k := p.2.2
        have hs' : s'.1.numLeaves = k - ∑ j : Fin (p.1.1 + 1), (p.2.1 j).numLeaves + 1 := s'.2
        rw [numLeaves_node, Fin.sum_univ_castSucc]
        simp only [Fin.snoc_castSucc, Fin.snoc_last]
        omega⟩
    | Sum.inr (Sum.inl T) => arityVertexAppend hk T
    | Sum.inr (Sum.inr T) => ⟨treeEdgeSubst T.1, by simp [T.2]⟩
  left_inv T' := by
    rcases T' with ⟨t', ht'⟩
    cases t' with
    | leaf =>
      simp only [numLeaves_leaf] at ht'
      omega
    | node m' c' =>
      dsimp only
      by_cases hlast : 2 ≤ (c' (Fin.last (m' + 1))).numLeaves
      · rw [dite_eq_left hlast]
        apply Subtype.ext
        dsimp only
        congr 1
        ext i
        refine Fin.lastCases ?_ ?_ i
        · simp
        · intro j; simp
      · rw [dite_eq_right hlast]
        have hpos := (c' (Fin.last (m' + 1))).numLeaves_pos
        have hleaf : c' (Fin.last (m' + 1)) = .leaf :=
          (numLeaves_eq_one_iff _).mp (by omega)
        cases m' with
        | zero =>
          apply Subtype.ext
          simp only [treeEdgeSubst_def]
          congr 1
          ext i
          fin_cases i
          · rfl
          · exact hleaf.symm
        | succ m =>
          apply Subtype.ext
          simp only [arityVertexAppend, treeVertexAppend_def]
          congr 1
          ext i
          refine Fin.lastCases ?_ ?_ i
          · simp [hleaf]
          · intro j; simp
  right_inv x := by
    rcases x with ⟨⟨⟨m, hm⟩, ⟨c_off, hoff⟩⟩, ⟨s', hs'⟩⟩ | ⟨T | T⟩
    · dsimp only [trunkOffSum] at hs'
      have hoff' : ∑ j : Fin (m + 1), (c_off j).numLeaves < k := hoff
      have hs2 : 2 ≤ s'.numLeaves := by omega
      have hdif : 2 ≤ ((Fin.snoc c_off s' : Fin (m + 2) → ReducedPlanarTree)
          (Fin.last (m + 1))).numLeaves := by
        simpa [Fin.snoc_last] using hs2
      dsimp only
      rw [dite_eq_left hdif]
      refine congrArg Sum.inl (sigma_arity_ext (f := fun p : Trunk k => k - trunkOffSum p + 1)
        ?_ ?_)
      · refine Sigma.ext rfl (heq_of_eq (Subtype.ext ?_))
        ext j; simp
      · simp
    · rcases T with ⟨t, ht⟩
      cases t with
      | leaf =>
        simp only [numLeaves_leaf] at ht
        omega
      | node m c =>
        dsimp only [arityVertexAppend, treeVertexAppend]
        have hdif : ¬ 2 ≤ ((Fin.snoc c ReducedPlanarTree.leaf : Fin (m + 3) → ReducedPlanarTree)
            (Fin.last (m + 2))).numLeaves := by
          simp
        rw [dite_eq_right hdif]
        apply congrArg (Sum.inr ∘ Sum.inl)
        apply Subtype.ext
        dsimp only
        congr 1
        ext j
        simp
    · dsimp only [treeEdgeSubst]
      have hdif : ¬ 2 ≤ (![T.1, ReducedPlanarTree.leaf] (Fin.last 1)).numLeaves := by
        simp [Fin.last]
      rw [dite_eq_right hdif]
      apply congrArg (Sum.inr ∘ Sum.inr)
      apply Subtype.ext
      rfl

private lemma sum_arity_congr {M : Type*} [AddCommMonoid M] {m n : ℕ} (h : m = n)
    (f : ReducedPlanarTree → M) :
    (∑ T : ReducedPlanarTree.Arity m, f T.1) = ∑ T : ReducedPlanarTree.Arity n, f T.1 := by
  subst h
  rfl

end TreePartition

/-! ### Feynman-rule identities for local operations and `D_b` derivative (`L1886–1891`) -/

section TreeExpansionDeriv

variable {ι K : Type*} [CommRing K]

private lemma list_ofFn_snoc {α : Type*} {n : ℕ} (d : Fin n → α) (x : α) :
    List.ofFn (Fin.snoc d x : Fin (n + 1) → α) = List.ofFn d ++ [x] := by
  rw [List.ofFn_succ']
  simp [Fin.snoc_castSucc, Fin.snoc_last]

private lemma C4_mul (a b c d : K) (R : WordSeries ι K) :
    WordSeries.C a * (WordSeries.C b * (WordSeries.C c * (WordSeries.C d * R))) =
      WordSeries.C (d * (c * (a * b))) * R := by
  simp only [← mul_assoc (WordSeries.C _), ← map_mul]
  exact congrArg (WordSeries.C · * R) (by ring)

private lemma subTreeWord_snoc_castSucc_any {m : ℕ} (c_off : Fin (m + 1) → ReducedPlanarTree)
    (s : ReducedPlanarTree) (u : List ι) (j : Fin (m + 1)) :
    subTreeWord (Fin.snoc c_off s) u j.castSucc = subTreeWord c_off u j := by
  have hoff : subTreeOffset (Fin.snoc c_off s) j.castSucc = subTreeOffset c_off j := by
    rw [subTreeOffset_def, subTreeOffset_def, Finset.sum_filter, Finset.sum_filter,
      Fin.sum_univ_castSucc]
    have hl : ¬ Fin.last (m + 1) < j.castSucc := by simp [Fin.lt_def]
    simp [hl, Fin.snoc_castSucc, Fin.castSucc_lt_castSucc_iff]
  rw [subTreeWord_def, subTreeWord_def, hoff, Fin.snoc_castSucc]

private lemma subTreeWord_prefix_append {m : ℕ} (c_off : Fin (m + 1) → ReducedPlanarTree)
    {u : List ι} (hu : ∑ i : Fin (m + 1), (c_off i).numLeaves ≤ u.length)
    (b : ι) (j : Fin (m + 1)) :
    subTreeWord c_off (u ++ [b]) j = subTreeWord c_off u j := by
  have hle := subTreeOffset_add_numLeaves_le c_off j
  rw [subTreeWord_def, subTreeWord_def, List.drop_append_of_le_length (by omega),
    List.take_append_of_le_length (by rw [List.length_drop]; omega)]

private lemma subTreeWord_snoc_last_eq_drop {m : ℕ} (c_off : Fin (m + 1) → ReducedPlanarTree)
    (s : ReducedPlanarTree) {u : List ι}
    (hu : (∑ i : Fin (m + 1), (c_off i).numLeaves) + s.numLeaves = u.length) :
    subTreeWord (Fin.snoc c_off s) u (Fin.last (m + 1)) =
      u.drop (∑ i : Fin (m + 1), (c_off i).numLeaves) := by
  have hoff : subTreeOffset (Fin.snoc c_off s) (Fin.last (m + 1)) =
      ∑ i : Fin (m + 1), (c_off i).numLeaves := by
    rw [subTreeOffset_def, Finset.sum_filter, Fin.sum_univ_castSucc]
    simp [Fin.castSucc_lt_last, Fin.snoc_castSucc]
  rw [subTreeWord_def, hoff, Fin.snoc_last,
    List.take_of_length_le (by rw [List.length_drop]; omega)]

private lemma subTreeWord_snoc_last_append {m : ℕ} (c_off : Fin (m + 1) → ReducedPlanarTree)
    (s' : ReducedPlanarTree) {u : List ι}
    (hoff : ∑ i : Fin (m + 1), (c_off i).numLeaves < u.length)
    (hs' : s'.numLeaves = u.length - (∑ i : Fin (m + 1), (c_off i).numLeaves) + 1) (b : ι) :
    subTreeWord (Fin.snoc c_off s') (u ++ [b]) (Fin.last (m + 1)) =
      u.drop (∑ i : Fin (m + 1), (c_off i).numLeaves) ++ [b] := by
  have hoff_eq : subTreeOffset (Fin.snoc c_off s') (Fin.last (m + 1)) =
      ∑ i : Fin (m + 1), (c_off i).numLeaves := by
    rw [subTreeOffset_def, Finset.sum_filter, Fin.sum_univ_castSucc]
    simp [Fin.castSucc_lt_last, Fin.snoc_castSucc]
  rw [subTreeWord_def, hoff_eq, Fin.snoc_last, List.drop_append_of_le_length (by omega),
    List.take_of_length_le (by
      rw [List.length_append, List.length_drop, List.length_singleton]; omega)]

variable [Fintype ι]

private lemma sum_finTwo_pi {α M : Type*} [Fintype α] [AddCommMonoid M] (f : (Fin 2 → α) → M) :
    (∑ d : Fin 2 → α, f d) = ∑ x : α, ∑ y : α, f ![x, y] := by
  simpa only [Fintype.sum_prod_type] using Fintype.sum_equiv
    ⟨fun d => (d 0, d 1), fun p => ![p.1, p.2], fun _ => by ext i; fin_cases i <;> rfl,
      fun _ => by ext <;> rfl⟩
    f (fun p => f ![p.1, p.2]) fun _ => by congr 1; ext i; fin_cases i <;> rfl

private lemma sum_snoc_pi {α M : Type*} [Fintype α] [AddCommMonoid M] {n : ℕ}
    (f : (Fin (n + 1) → α) → M) :
    (∑ d' : Fin (n + 1) → α, f d') = ∑ d : Fin n → α, ∑ x : α, f (Fin.snoc d x) := by
  let e : (Fin (n + 1) → α) ≃ (Fin n → α) × α :=
    ⟨fun d' => (fun j => d' j.castSucc, d' (Fin.last n)), fun p => Fin.snoc p.1 p.2,
      fun d' => by ext i; refine Fin.lastCases ?_ ?_ i <;> simp,
      fun p => by ext <;> simp⟩
  simpa only [Fintype.sum_prod_type] using
    Fintype.sum_equiv e f (fun p => f (Fin.snoc p.1 p.2)) fun _ => by
      dsimp only [e]; congr 1; ext i; refine Fin.lastCases ?_ ?_ i <;> simp

private lemma sum5_swap23 {α₁ α₂ α₃ α₄ α₅ M : Type*} [Fintype α₁] [Fintype α₂] [Fintype α₃]
    [Fintype α₄] [Fintype α₅] [AddCommMonoid M] (f : α₁ → α₂ → α₃ → α₄ → α₅ → M) :
    (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, f a b c d e) = ∑ c, ∑ d, ∑ e, ∑ a, ∑ b, f a b c d e := by
  let σ : (α₁ × α₂ × α₃ × α₄ × α₅) ≃ (α₃ × α₄ × α₅ × α₁ × α₂) :=
    ⟨fun ⟨a, b, c, d, e⟩ => ⟨c, d, e, a, b⟩, fun ⟨c, d, e, a, b⟩ => ⟨a, b, c, d, e⟩,
      fun ⟨_, _, _, _, _⟩ => rfl, fun ⟨_, _, _, _, _⟩ => rfl⟩
  simpa only [Fintype.sum_prod_type] using Fintype.sum_equiv σ
    (fun p => f p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
    (fun p => f p.2.2.2.1 p.2.2.2.2 p.1 p.2.1 p.2.2.1) fun _ => rfl

variable [DecidableEq ι]

/-- Feynman rule evaluated on an edge-substituted tree `treeEdgeSubst t` at word `u ++ [b]`
(assuming `u.length = t.numLeaves`). -/
theorem feynmanRule_treeEdgeSubst (Kser : WordSeries ι K) (e_out b : ι)
    (t : ReducedPlanarTree) {u : List ι} (hu : u.length = t.numLeaves) :
    feynmanRule Kser e_out (treeEdgeSubst t) (u ++ [b]) =
      - ∑ e₁ : ι, ∑ e₂ : ι, ∑ e₃ : ι,
        WordSeries.C (offTree Kser e₂ t u) *
          (WordSeries.subst (hessK Kser e₃ b) (yInPhi Kser) *
            (wordDeriv [e₁, e₂, e₃] (effectiveAction Kser) *
              WordSeries.subst (hessK Kser e_out e₁) (yInPhi Kser))) := by
  rw [treeEdgeSubst_def, feynmanRule_node]
  refine congrArg Neg.neg (sum_congr rfl fun e₁ _ => ?_)
  rw [sum_finTwo_pi]
  refine sum_congr rfl fun e₂ _ => sum_congr rfl fun e₃ _ => ?_
  have h0 : subTreeWord ![t, .leaf] (u ++ [b]) 0 = u := by
    rw [subTreeWord_pair_zero, ← hu, List.take_left]
  have h1 : subTreeWord ![t, .leaf] (u ++ [b]) 1 = [b] := by
    rw [subTreeWord_pair_one, ← hu, List.drop_left, numLeaves_leaf]; simp
  simp only [Fin.prod_univ_succ, Finset.univ_eq_empty, Finset.prod_empty, mul_one,
    Fin.castSucc_zero, Fin.isValue, Matrix.cons_val_zero, h0]
  have h1' : subTreeWord ![t, .leaf] (u ++ [b]) (Fin.last 1) = [b] := by simpa [Fin.last] using h1
  rw [h1', show (![t, .leaf] : Fin 2 → ReducedPlanarTree) (Fin.last 1) = .leaf from rfl,
    feynmanRule_leaf_cons]
  rfl

/-- Feynman rule evaluated on a vertex-appended tree `treeVertexAppend c` at word `u ++ [b]`
(assuming `u.length = (node m c).numLeaves`). -/
theorem feynmanRule_treeVertexAppend (Kser : WordSeries ι K) (e_out b : ι)
    {m : ℕ} (c : Fin (m + 2) → ReducedPlanarTree) {u : List ι}
    (hu : u.length = (ReducedPlanarTree.node m c).numLeaves) :
    feynmanRule Kser e_out (treeVertexAppend c) (u ++ [b]) =
      - ∑ e_in : ι, ∑ d : Fin (m + 2) → ι, ∑ e_new : ι,
        WordSeries.C (∏ j : Fin (m + 2), offTree Kser (d j) (c j) (subTreeWord c u j)) *
          ((WordSeries.subst (hessK Kser e_new b) (yInPhi Kser) *
            wordDeriv ((e_in :: List.ofFn d) ++ [e_new]) (effectiveAction Kser)) *
            WordSeries.subst (hessK Kser e_out e_in) (yInPhi Kser)) := by
  rw [treeVertexAppend_def, feynmanRule_node]
  refine congrArg Neg.neg (sum_congr rfl fun e_in _ => ?_)
  rw [sum_snoc_pi]
  refine sum_congr rfl fun d _ => sum_congr rfl fun e_new _ => ?_
  have hprod : (∏ j : Fin (m + 2), offTree Kser
      ((Fin.snoc d e_new : Fin (m + 3) → ι) j.castSucc)
      ((Fin.snoc c ReducedPlanarTree.leaf : Fin (m + 3) → ReducedPlanarTree) j.castSucc)
      (subTreeWord (Fin.snoc c ReducedPlanarTree.leaf) (u ++ [b]) j.castSucc)) =
      ∏ j : Fin (m + 2), offTree Kser (d j) (c j) (subTreeWord c u j) := by
    refine prod_congr rfl fun j _ => ?_
    rw [Fin.snoc_castSucc, Fin.snoc_castSucc, subTreeWord_snoc_castSucc c .leaf hu b j]
  rw [hprod, Fin.snoc_last, Fin.snoc_last, subTreeWord_snoc_last c hu b, feynmanRule_leaf_cons,
    list_ofFn_snoc, List.cons_append, mul_assoc (WordSeries.subst (hessK Kser e_new b) _)]

private def feynmanRuleLastDeriv (Kser : WordSeries ι K) (e_out b : ι)
    (t : ReducedPlanarTree) (u : List ι) : WordSeries ι K :=
  match t with
  | .leaf => 0
  | .node m c => - ∑ e_in : ι, ∑ d : Fin (m + 2) → ι,
      WordSeries.C (∏ j : Fin (m + 1), offTree Kser (d j.castSucc) (c j.castSucc)
        (subTreeWord c u j.castSucc)) *
        (yDerivInPhi Kser b (feynmanRule Kser (d (Fin.last (m + 1))) (c (Fin.last (m + 1)))
          (subTreeWord c u (Fin.last (m + 1)))) *
          (wordDeriv (e_in :: List.ofFn d) (effectiveAction Kser) *
            WordSeries.subst (hessK Kser e_out e_in) (yInPhi Kser)))

private lemma yDerivInPhi_feynmanRule_node {Kser : WordSeries ι K}
    (hreg : IsRegularConjField Kser) (e_out b : ι) {m : ℕ}
    (c : Fin (m + 2) → ReducedPlanarTree) {u : List ι}
    (hu : u.length = (ReducedPlanarTree.node m c).numLeaves) :
    yDerivInPhi Kser b (feynmanRule Kser e_out (.node m c) u) =
      feynmanRuleLastDeriv Kser e_out b (.node m c) u +
        feynmanRule Kser e_out (treeVertexAppend c) (u ++ [b]) +
        feynmanRule Kser e_out (treeEdgeSubst (.node m c)) (u ++ [b]) := by
  rw [feynmanRule_node]
  simp only [yDerivInPhi_neg, yDerivInPhi_sum, yDerivInPhi_C_mul]
  simp only [yDerivInPhi_mul, constantCoeff_feynmanRule, constantCoeff_wordDeriv,
    ← onePICoeff_eq_coeff, mul_add, sum_add_distrib, neg_add, ← add_assoc]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) rfl ?_) ?_
  · rw [feynmanRule_treeVertexAppend Kser e_out b c hu]
    refine congrArg Neg.neg (sum_congr rfl fun e_in _ => sum_congr rfl fun d _ => ?_)
    rw [yDerivInPhi_wordDeriv_L, sum_mul, mul_sum, mul_sum]
    refine sum_congr rfl fun e_new _ => ?_
    rw [← mul_assoc (WordSeries.C _), ← map_mul]
    conv_rhs => rw [Fin.prod_univ_castSucc]
  · rw [feynmanRule_treeEdgeSubst Kser e_out b (.node m c) hu]
    simp_rw [yDerivInPhi_hessK hreg, mul_neg, sum_neg_distrib, neg_neg, offTree_node,
      map_neg, neg_mul, sum_neg_distrib, neg_neg, map_sum, map_mul, map_sum,
      sum_mul, mul_sum, sum_mul]
    rw [sum5_swap23]
    refine sum_congr rfl fun e₁ _ => sum_congr rfl fun e₂ _ => sum_congr rfl fun e₃ _ =>
      sum_congr rfl fun e_in _ => sum_congr rfl fun d _ => ?_
    rw [C4_mul, ← map_mul]
    conv_rhs => rw [Fin.prod_univ_castSucc]

/-- Derivative compatibility of the Feynman-rule sum (`L1886–1891`): applying `D_{y_b}` to the
order-`k` Feynman-rule sum over `Arity u.length` produces the order-`(k + 1)` Feynman-rule sum
over `Arity (u.length + 1)` for `u ++ [b]`. -/
theorem yDerivInPhi_sum_feynmanRule {Kser : WordSeries ι K} (hreg : IsRegularConjField Kser)
    (e_out b : ι) {u : List ι} (hu : 0 < u.length) :
    yDerivInPhi Kser b (∑ T : ReducedPlanarTree.Arity u.length,
        feynmanRule Kser e_out T.1 u) =
      ∑ T' : ReducedPlanarTree.Arity (u.length + 1),
        feynmanRule Kser e_out T'.1 (u ++ [b]) := by
  suffices h : ∀ (k : ℕ) (e_out b : ι) (u : List ι),
      0 < k → u.length = k →
      yDerivInPhi Kser b (∑ T : ReducedPlanarTree.Arity u.length,
          feynmanRule Kser e_out T.1 u) =
        ∑ T' : ReducedPlanarTree.Arity (u.length + 1),
          feynmanRule Kser e_out T'.1 (u ++ [b]) from
    h u.length e_out b u hu rfl
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro e_out b u hk0 huk
    by_cases hk1 : k = 1
    · subst hk1
      rcases u with _ | ⟨a, _ | ⟨_, _⟩⟩
      · simp at huk
      · rw [Fintype.sum_unique, Fintype.sum_unique]
        change yDerivInPhi Kser b (feynmanRule Kser e_out .leaf [a]) =
          feynmanRule Kser e_out (corolla 0) ([a] ++ [b])
        have hc0 : corolla 0 = treeEdgeSubst .leaf := by
          rw [corolla_def, treeEdgeSubst_def]
          congr 1; ext i; fin_cases i <;> rfl
        rw [hc0, feynmanRule_treeEdgeSubst Kser e_out b .leaf (u := [a]) (by simp),
          feynmanRule_leaf_cons, yDerivInPhi_hessK hreg e_out a b]
        simp only [offTree_leaf_cons]
      · simp at huk
    · have hk2 : 2 ≤ k := by omega
      rw [sum_arity_congr huk (fun t => feynmanRule Kser e_out t u),
        sum_arity_congr (congrArg (· + 1) huk) (fun t => feynmanRule Kser e_out t (u ++ [b])),
        yDerivInPhi_sum]
      have hterm : ∀ T : ReducedPlanarTree.Arity k,
          yDerivInPhi Kser b (feynmanRule Kser e_out T.1 u) =
            feynmanRuleLastDeriv Kser e_out b T.1 u +
              feynmanRule Kser e_out (arityVertexAppend hk2 T).1 (u ++ [b]) +
              feynmanRule Kser e_out (treeEdgeSubst T.1) (u ++ [b]) := by
        intro ⟨t, ht⟩
        cases t with
        | leaf => simp only [numLeaves_leaf] at ht; omega
        | node m c => exact yDerivInPhi_feynmanRule_node hreg e_out b c (huk.trans ht.symm)
      simp_rw [hterm, sum_add_distrib]
      rw [Fintype.sum_equiv (aritySuccPartitionEquiv k hk2)
        (fun T' : ReducedPlanarTree.Arity (k + 1) => feynmanRule Kser e_out T'.1 (u ++ [b]))
        (fun x => feynmanRule Kser e_out ((aritySuccPartitionEquiv k hk2).symm x).1 (u ++ [b]))
        (fun T' => by simp)]
      simp only [Fintype.sum_sum_type, aritySuccPartitionEquiv, Equiv.coe_fn_symm_mk]
      rw [← add_assoc]
      refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ rfl) rfl
      rw [Fintype.sum_equiv (arityEquivTrunkSigma k hk2)
        (fun T : ReducedPlanarTree.Arity k => feynmanRuleLastDeriv Kser e_out b T.1 u)
        (fun x => feynmanRuleLastDeriv Kser e_out b
          ((arityEquivTrunkSigma k hk2).symm x).1 u)
        (fun T => by simp)]
      simp only [Fintype.sum_sigma, arityEquivTrunkSigma, Equiv.coe_fn_symm_mk]
      refine sum_congr rfl fun p _ => ?_
      rcases p with ⟨⟨m, hm⟩, ⟨c_off, hoff⟩⟩
      change Fin (m + 1) → ReducedPlanarTree at c_off
      change ∑ i : Fin (m + 1), (c_off i).numLeaves < k at hoff
      dsimp only
      let u_last : List ι := u.drop (∑ i : Fin (m + 1), (c_off i).numLeaves)
      have h1_off : 1 ≤ ∑ i : Fin (m + 1), (c_off i).numLeaves :=
        one_le_trunkOffSum ⟨⟨m, hm⟩, ⟨c_off, hoff⟩⟩
      have hul : u_last.length = k - ∑ i : Fin (m + 1), (c_off i).numLeaves := by
        simp [u_last, List.length_drop, huk]
      have hterm_s : ∀ s : ReducedPlanarTree.Arity
          (k - ∑ i : Fin (m + 1), (c_off i).numLeaves),
          feynmanRuleLastDeriv Kser e_out b (.node m (Fin.snoc c_off s.1)) u =
            - ∑ e_in : ι, ∑ d : Fin (m + 2) → ι,
              WordSeries.C (∏ j : Fin (m + 1), offTree Kser (d j.castSucc) (c_off j)
                (subTreeWord c_off u j)) *
                (yDerivInPhi Kser b (feynmanRule Kser (d (Fin.last (m + 1))) s.1 u_last) *
                  (wordDeriv (e_in :: List.ofFn d) (effectiveAction Kser) *
                    WordSeries.subst (hessK Kser e_out e_in) (yInPhi Kser))) := by
        intro ⟨s, hs⟩
        dsimp only [feynmanRuleLastDeriv]
        refine congrArg Neg.neg (sum_congr rfl fun e_in _ => sum_congr rfl fun d _ => ?_)
        have hprod : (∏ j : Fin (m + 1), offTree Kser (d j.castSucc)
            ((Fin.snoc c_off s : Fin (m + 2) → ReducedPlanarTree) j.castSucc)
            (subTreeWord (Fin.snoc c_off s) u j.castSucc)) =
            ∏ j : Fin (m + 1), offTree Kser (d j.castSucc) (c_off j)
              (subTreeWord c_off u j) :=
          prod_congr rfl fun j _ => by
            rw [Fin.snoc_castSucc, subTreeWord_snoc_castSucc_any]
        rw [hprod, Fin.snoc_last, subTreeWord_snoc_last_eq_drop c_off s (by omega)]
      simp_rw [hterm_s, sum_neg_distrib, feynmanRule_node]
      rw [sum_neg_distrib]
      refine congrArg Neg.neg ?_
      rw [Finset.sum_comm]
      conv_rhs => rw [Finset.sum_comm]
      refine sum_congr rfl fun e_in _ => ?_
      rw [Finset.sum_comm]
      conv_rhs => rw [Finset.sum_comm]
      refine sum_congr rfl fun d _ => ?_
      simp_rw [← mul_sum, ← sum_mul, ← yDerivInPhi_sum]
      rw [sum_arity_congr hul.symm (fun s => feynmanRule Kser (d (Fin.last (m + 1))) s u_last),
        ih u_last.length (by omega) (d (Fin.last (m + 1))) b u_last (by omega) rfl,
        sum_arity_congr (congrArg (· + 1) hul)
          (fun s' => feynmanRule Kser (d (Fin.last (m + 1))) s' (u_last ++ [b]))]
      simp_rw [sum_mul, mul_sum]
      refine sum_congr rfl fun s' _ => ?_
      have hprod' : (∏ j : Fin (m + 1), offTree Kser (d j.castSucc) (c_off j)
          (subTreeWord c_off u j)) =
          ∏ j : Fin (m + 1), offTree Kser (d j.castSucc)
            ((Fin.snoc c_off s'.1 : Fin (m + 2) → ReducedPlanarTree) j.castSucc)
            (subTreeWord (Fin.snoc c_off s'.1) (u ++ [b]) j.castSucc) :=
        prod_congr rfl fun j _ => by
          rw [Fin.snoc_castSucc, subTreeWord_snoc_castSucc_any,
            subTreeWord_prefix_append c_off (by omega) b j]
      have hlast' : u_last ++ [b] =
          subTreeWord (Fin.snoc c_off s'.1) (u ++ [b]) (Fin.last (m + 1)) :=
        (subTreeWord_snoc_last_append c_off s'.1 (by omega) (by rw [huk]; exact s'.2) b).symm
      rw [hprod', hlast', Fin.snoc_last]

end TreeExpansionDeriv

/-! ### Theorem `\label{thm:treeexpansion}` (`\eqref{Feynman}`) -/

section MainTheorem

variable {ι K : Type*} [CommRing K] [Fintype ι] [DecidableEq ι]

/-- Theorem `\label{thm:treeexpansion}` (`\eqref{Feynman}`): for every regular conjugate field
and every word `w = i₁ :: u` of length `≥ 2` (`0 < u.length`),
`K(y(Φ))_{y_{i₁} ⋯ y_{iₙ}} = ∑ T ∈ Arity u.length, feynmanRule Kser i₁ T.1 u`. -/
theorem treeExpansion {Kser : WordSeries ι K} (hreg : IsRegularConjField Kser)
    (i₁ : ι) {u : List ι} (hu : 0 < u.length) :
    WordSeries.subst (wordDeriv (i₁ :: u) Kser) (yInPhi Kser) =
      ∑ T : ReducedPlanarTree.Arity u.length, feynmanRule Kser i₁ T.1 u := by
  induction u using List.reverseRecOn with
  | nil => simp at hu
  | append_singleton v b ih =>
    by_cases hv : v.length = 0
    · rcases List.length_eq_zero_iff.mp hv with rfl
      rw [List.nil_append, twoPoint_tree_expansion Kser i₁ b]
      exact sum_arity_congr (by simp) (fun t => feynmanRule Kser i₁ t [b])
    · have hvpos : 0 < v.length := Nat.pos_of_ne_zero hv
      have hw : wordDeriv (i₁ :: (v ++ [b])) Kser =
          partialDeriv b (wordDeriv (i₁ :: v) Kser) := by
        rw [← List.cons_append, wordDeriv_append, wordDeriv_cons, wordDeriv_nil]
      rw [hw, ← yDerivInPhi_subst_yInPhi hreg b, ih hvpos,
        yDerivInPhi_sum_feynmanRule hreg i₁ b hvpos]
      exact sum_arity_congr (by simp) (fun t => feynmanRule Kser i₁ t (v ++ [b]))

/-- Theorem `\label{thm:treeexpansion}` (`\eqref{Feynman}`) phrased directly on a word `w` with
`2 ≤ w.length`. -/
theorem treeExpansion_word {Kser : WordSeries ι K} (hreg : IsRegularConjField Kser)
    {w : List ι} (hw : 2 ≤ w.length) :
    WordSeries.subst (wordDeriv w Kser) (yInPhi Kser) =
      ∑ T : ReducedPlanarTree.Arity (w.length - 1),
        feynmanRule Kser (w.head (by intro h; simp [h] at hw)) T.1 w.tail := by
  rcases w with _ | ⟨i₁, u⟩
  · simp at hw
  · have hu : 0 < u.length := by simp at hw; omega
    simpa using treeExpansion hreg i₁ hu

/-- Evaluating Theorem `\label{thm:treeexpansion}` at the origin `Φ = 0` yields the scalar
cumulant expansion `k^{(n)}_{i₁⋯iₙ} = ∑ T ∈ Arity u.length, offTree Kser i₁ T.1 u`. -/
theorem wordDeriv_constantCoeff_eq_sum_offTree {Kser : WordSeries ι K}
    (hreg : IsRegularConjField Kser) (i₁ : ι) {u : List ι} (hu : 0 < u.length) :
    WordSeries.constantCoeff (wordDeriv (i₁ :: u) Kser) =
      ∑ T : ReducedPlanarTree.Arity u.length, offTree Kser i₁ T.1 u := by
  have h := congrArg WordSeries.constantCoeff (treeExpansion hreg i₁ hu)
  rw [WordSeries.constantCoeff_subst, map_sum] at h
  simpa only [constantCoeff_feynmanRule] using h

/-- Scalar cumulant coefficient expansion
`k^{(n)}_{i₁⋯iₙ} = ∑ T ∈ Arity u.length, offTree Kser i₁ T.1 u`. -/
theorem coeff_eq_sum_offTree {Kser : WordSeries ι K}
    (hreg : IsRegularConjField Kser) (i₁ : ι) {u : List ι} (hu : 0 < u.length) :
    WordSeries.coeff (FreeMonoid.ofList (i₁ :: u)) Kser =
      ∑ T : ReducedPlanarTree.Arity u.length, offTree Kser i₁ T.1 u := by
  rw [← constantCoeff_wordDeriv]
  exact wordDeriv_constantCoeff_eq_sum_offTree hreg i₁ hu

end MainTheorem

end Papers.arxiv_2305_08871
