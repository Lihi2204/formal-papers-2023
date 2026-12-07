module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David E. Roberson, Tim Seppelt, "Lasserre
   Hierarchy for Graph Isomorphism and Homomorphism Indistinguishability", arXiv:2302.10538,
   https://arxiv.org/abs/2302.10538, DOI: https://doi.org/10.46298/theoretics.24.20. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.GraphMinor.Treewidth
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.List.TFAE
public import Papers.arxiv_2302_10538.Bilabelled
public import Papers.arxiv_2302_10538.Defs
public import Papers.arxiv_2302_10538.SheraliAdamsLogic

import PaperLib.Combinatorics.GraphMinor.NiceTreeDecomp
import PaperLib.Combinatorics.GraphMinor.TreeAttachment
import PaperLib.Combinatorics.SimpleGraph.RootedTree
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Tactic.TFAE
import TauCeti.Combinatorics.SimpleGraph.Counting

/-!
# Bounded Treewidth Homomorphism Indistinguishability and Full Theorem 2.8 (`thm:sa`)

Formalizes Dvořák's characterization of counting-logic equivalence via homomorphism
indistinguishability over graphs of bounded treewidth and completes Theorem 2.8 (`thm:sa`) of
Section 2.4 of `final-theoretics.tex` (`arXiv:2302.10538v3`) under standard Lean
axioms: for all `t ≥ 1` and finite graphs `G` and `H`,
$$G \simeq_t^{\textup{SA}} H \iff G \equiv_{\mathsf{C}^t} H \iff
  G \equiv_{\mathcal{TW}_{t-1}} H \iff G \equiv_{(t-1)\text{-WL}} H.$$

## Main declarations

* `Papers.arxiv_2302_10538.countingEquiv_implies_homIndistSimple_treewidth`: $\mathsf{C}^t$
  equivalence implies homomorphism indistinguishability over treewidth `≤ t - 1` via nice tree
  decompositions and bottom-up counting formulas.
* `Papers.arxiv_2302_10538.homIndistSimple_treewidth_implies_wlEquiv`: homomorphism
  indistinguishability over treewidth `≤ t - 1` implies `(t - 1)`-WL equivalence via root-bagged
  `t`-labelled quantum graphs and Lagrange polynomial interpolation.
* `Papers.arxiv_2302_10538.countingEquiv_iff_homIndistSimple_treewidth`: Dvořák's theorem
  `CountingEquiv t G H ↔ HomIndistSimple (fun F ↦ F.HasTreewidthLe (t - 1)) G H`.
* `Papers.arxiv_2302_10538.sheraliAdamsEquiv_tfae`: full four-way equivalence (Theorem 2.8 /
  `thm:sa`).

## Source correspondence

Corresponds to Section 2.4 (Theorem 2.8 / `thm:sa`, `(2) ↔ (3)` and full `(1) ↔ (2) ↔ (3) ↔ (4)`)
of `final-theoretics.tex` (`arXiv:2302.10538v3`), following Dvořák (2010).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2302_10538

open SimpleGraph

private lemma natCard_unique_mk {α : Type*} (d : α) (u : ∀ x : α, x = d) : Nat.card α = 1 :=
  Nat.card_eq_one_iff_unique.mpr ⟨⟨fun a b ↦ (u a).trans (u b).symm⟩, ⟨d⟩⟩

section CountingToTreewidth

private lemma eval_count_iff_card_filter {t : ℕ} {V : Type*} [Fintype V]
    (G : SimpleGraph V) (n : ℕ) (i : Fin t) (φ : CountingFormula t) (a : Fin t → V)
    [DecidablePred fun v : V ↦ φ.Eval G (Function.update a i v)] :
    (CountingFormula.count n i φ).Eval G a ↔
      n ≤ (Finset.univ.filter fun v : V ↦ φ.Eval G (Function.update a i v)).card :=
  ⟨fun ⟨_, hs_eq, hs⟩ ↦ hs_eq ▸ Finset.card_le_card fun v hv ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ v, hs v hv⟩,
    fun hn ↦ let ⟨s, hs_sub, hs_card⟩ := Finset.exists_subset_card_eq hn
      ⟨s, hs_card, fun _ hv ↦ (Finset.mem_filter.mp (hs_sub hv)).2⟩⟩

private def ttFormula (t : ℕ) (ht : 1 ≤ t) : CountingFormula t :=
  .count 0 ⟨0, ht⟩ (.eq ⟨0, ht⟩ ⟨0, ht⟩)

private def ffFormula (t : ℕ) (ht : 1 ≤ t) : CountingFormula t := .not (ttFormula t ht)

private def exactCount {t : ℕ} (n : ℕ) (i : Fin t) (φ : CountingFormula t) : CountingFormula t :=
  .and (.count n i φ) (.not (.count (n + 1) i φ))

private def conjList {t : ℕ} (base : CountingFormula t) :
    List (CountingFormula t) → CountingFormula t
  | [] => base | φ :: l => .and φ (conjList base l)

private def disjList {t : ℕ} (ht : 1 ≤ t) (l : List (CountingFormula t)) : CountingFormula t :=
  .not (conjList (ttFormula t ht) (l.map .not))

@[simp] private lemma freeVars_ttFormula (t : ℕ) (ht : 1 ≤ t) : (ttFormula t ht).freeVars = ∅ := by
  simp [ttFormula]

@[simp] private lemma eval_ttFormula {t : ℕ} (ht : 1 ≤ t) {V : Type*} (G : SimpleGraph V)
    (a : Fin t → V) : (ttFormula t ht).Eval G a :=
  ⟨∅, Finset.card_empty, fun _ hv ↦ absurd hv (Finset.notMem_empty _)⟩

@[simp] private lemma freeVars_ffFormula (t : ℕ) (ht : 1 ≤ t) : (ffFormula t ht).freeVars = ∅ := by
  simp [ffFormula]

@[simp] private lemma eval_ffFormula {t : ℕ} (ht : 1 ≤ t) {V : Type*} (G : SimpleGraph V)
    (a : Fin t → V) : ¬ (ffFormula t ht).Eval G a := by simp [ffFormula]

private lemma mem_freeVars_exactCount {t : ℕ} {n : ℕ} {i j : Fin t} {φ : CountingFormula t} :
    j ∈ (exactCount n i φ).freeVars ↔ j ≠ i ∧ j ∈ φ.freeVars := by simp [exactCount]

private lemma eval_exactCount {t : ℕ} {V : Type*} [Fintype V] (G : SimpleGraph V) (n : ℕ)
    (i : Fin t) (φ : CountingFormula t) (a : Fin t → V)
    [DecidablePred fun v : V ↦ φ.Eval G (Function.update a i v)] :
    (exactCount n i φ).Eval G a ↔
      (Finset.univ.filter fun v : V ↦ φ.Eval G (Function.update a i v)).card = n := by
  simp only [exactCount, CountingFormula.eval_and, CountingFormula.eval_not,
    eval_count_iff_card_filter]; omega

private lemma mem_freeVars_conjList {t : ℕ} (base : CountingFormula t)
    (l : List (CountingFormula t)) (hbase : base.freeVars = ∅) (j : Fin t) :
    j ∈ (conjList base l).freeVars ↔ ∃ φ ∈ l, j ∈ φ.freeVars := by
  induction l with | nil => simp [conjList, hbase] | cons _ _ ih => simp [conjList, ih]

private lemma eval_conjList {t : ℕ} {V : Type*} (G : SimpleGraph V) (base : CountingFormula t)
    (l : List (CountingFormula t)) (a : Fin t → V) :
    (conjList base l).Eval G a ↔ base.Eval G a ∧ ∀ φ ∈ l, φ.Eval G a := by
  induction l with | nil => simp [conjList] | cons _ _ ih => simp [conjList, ih]; tauto

private lemma mem_freeVars_disjList {t : ℕ} (ht : 1 ≤ t) (l : List (CountingFormula t))
    (j : Fin t) : j ∈ (disjList ht l).freeVars ↔ ∃ φ ∈ l, j ∈ φ.freeVars := by
  simp [disjList, mem_freeVars_conjList _ _ (freeVars_ttFormula t ht)]

private lemma eval_disjList {t : ℕ} (ht : 1 ≤ t) {V : Type*} (G : SimpleGraph V)
    (l : List (CountingFormula t)) (a : Fin t → V) :
    (disjList ht l).Eval G a ↔ ∃ φ ∈ l, φ.Eval G a := by simp [disjList, eval_conjList]

private def sumBounded {t : ℕ} (ht : 1 ≤ t) (φ : ℕ → CountingFormula t) (i : Fin t) :
    ℕ → ℕ → CountingFormula t
  | 0, k => if k = 0 then ttFormula t ht else ffFormula t ht
  | j + 1, k => disjList ht ((List.range (k + 1)).map fun c ↦
      if c * (j + 1) ≤ k then
        .and (exactCount c i (φ (j + 1))) (sumBounded ht φ i j (k - c * (j + 1)))
      else ffFormula t ht)

private lemma mem_freeVars_sumBounded {t : ℕ} (ht : 1 ≤ t) (φ : ℕ → CountingFormula t)
    (i : Fin t) {S : Finset (Fin t)} (hS : ∀ m, (φ m).freeVars ⊆ S) :
    ∀ j k x, x ∈ (sumBounded ht φ i j k).freeVars → x ∈ S.erase i := by
  intro j; induction j with
  | zero => intro k x hx; by_cases hk : k = 0 <;> simp [sumBounded, hk] at hx
  | succ j ih =>
    intro k x hx; rw [sumBounded, mem_freeVars_disjList] at hx
    rcases hx with ⟨_, hc, hxc⟩; rcases List.mem_map.mp hc with ⟨c, _, rfl⟩
    by_cases hle : c * (j + 1) ≤ k
    · simp only [hle, ↓reduceIte, CountingFormula.freeVars_and, Finset.mem_union] at hxc
      exact hxc.elim
        (fun h ↦ by rw [mem_freeVars_exactCount] at h; exact Finset.mem_erase.mpr ⟨h.1, hS _ h.2⟩)
        (ih _ x)
    · simp [hle] at hxc

private lemma eval_sumBounded {t : ℕ} (ht : 1 ≤ t) {V : Type*} [Fintype V]
    (G : SimpleGraph V) (φ : ℕ → CountingFormula t) (i : Fin t) (a : Fin t → V)
    (val : V → ℕ) (hval : ∀ v : V, ∀ m : ℕ, (φ m).Eval G (Function.update a i v) ↔ val v = m) :
    ∀ j k : ℕ, (sumBounded ht φ i j k).Eval G a ↔
      (∑ v ∈ Finset.univ.filter (fun v : V ↦ 1 ≤ val v ∧ val v ≤ j), val v) = k := by
  classical
  intro j; induction j with
  | zero =>
    intro k; have hfilt : (Finset.univ.filter fun v : V ↦ 1 ≤ val v ∧ val v ≤ 0) = ∅ :=
      Finset.filter_eq_empty_iff.mpr fun v _ hv ↦ by omega
    rw [hfilt, Finset.sum_empty]; by_cases hk : k = 0 <;> simp [sumBounded, hk, eq_comm]
  | succ j ih =>
    intro k
    let A := Finset.univ.filter fun v : V ↦ 1 ≤ val v ∧ val v ≤ j
    let B := Finset.univ.filter fun v : V ↦ val v = j + 1
    have hdisj : Disjoint A B := Finset.disjoint_left.mpr fun v hvA hvB ↦ by
      simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and] at hvA hvB; omega
    have hunion : Finset.univ.filter (fun v : V ↦ 1 ≤ val v ∧ val v ≤ j + 1) = A ∪ B := by
      ext v; simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]; omega
    have hsumB : ∑ v ∈ B, val v = B.card * (j + 1) := by
      rw [← smul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_congr rfl fun v hv ↦ (Finset.mem_filter.mp hv).2
    have hB_eq : (Finset.univ.filter fun v : V ↦ (φ (j + 1)).Eval G (Function.update a i v)) = B :=
      Finset.ext fun v ↦ by simp only [B, Finset.mem_filter, Finset.mem_univ, true_and, hval v]
    rw [sumBounded, eval_disjList, hunion, Finset.sum_union hdisj, hsumB]; constructor
    · rintro ⟨_, hc, hce⟩; rcases List.mem_map.mp hc with ⟨c, _, rfl⟩
      by_cases hle : c * (j + 1) ≤ k
      · simp only [hle, ↓reduceIte, CountingFormula.eval_and, eval_exactCount, hB_eq] at hce
        rw [hce.1, (ih (k - c * (j + 1))).mp hce.2]; exact Nat.sub_add_cancel hle
      · simp [hle] at hce
    · intro hsum; have hle : B.card * (j + 1) ≤ k := hsum ▸ Nat.le_add_left _ _
      refine ⟨_, List.mem_map.mpr ⟨B.card, List.mem_range.mpr
        (Nat.lt_succ_of_le ((Nat.le_mul_of_pos_right _ (Nat.succ_pos j)).trans hle)), rfl⟩, ?_⟩
      simp only [hle, ↓reduceIte, CountingFormula.eval_and]
      exact ⟨(eval_exactCount G B.card i (φ (j + 1)) a).mpr (by rw [hB_eq]),
        (ih (k - B.card * (j + 1))).mpr (Nat.eq_sub_of_add_eq hsum)⟩

private lemma sum_filter_one_le_eq {V : Type*} [Fintype V] (val : V → ℕ) {M : ℕ}
    (hM : ∀ v : V, val v ≤ M) :
    (∑ v ∈ Finset.univ.filter (fun v : V ↦ 1 ≤ val v ∧ val v ≤ M), val v) = ∑ v : V, val v := by
  rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun v _ ↦ ?_
  by_cases hv : val v = 0 <;> [simp [hv]; simp [show 1 ≤ val v by omega, hM v]]

private def prodFormula {t : ℕ} (ht : 1 ≤ t) (φ₁ φ₂ : ℕ → CountingFormula t)
    (M k : ℕ) : CountingFormula t :=
  disjList ht ((List.range (M + 1)).flatMap fun m₁ ↦ (List.range (M + 1)).map fun m₂ ↦
    if m₁ * m₂ = k then .and (φ₁ m₁) (φ₂ m₂) else ffFormula t ht)

private lemma mem_freeVars_prodFormula {t : ℕ} (ht : 1 ≤ t) (φ₁ φ₂ : ℕ → CountingFormula t)
    (M k : ℕ) {S : Finset (Fin t)} (h₁ : ∀ m, (φ₁ m).freeVars ⊆ S)
    (h₂ : ∀ m, (φ₂ m).freeVars ⊆ S) {x : Fin t} (hx : x ∈ (prodFormula ht φ₁ φ₂ M k).freeVars) :
    x ∈ S := by
  rw [prodFormula, mem_freeVars_disjList] at hx; rcases hx with ⟨_, hm, hxm⟩
  rcases List.mem_flatMap.mp hm with ⟨m₁, _, hm₂⟩; rcases List.mem_map.mp hm₂ with ⟨m₂, _, rfl⟩
  by_cases heq : m₁ * m₂ = k
  · simp only [heq, ↓reduceIte, CountingFormula.freeVars_and, Finset.mem_union] at hxm
    exact hxm.elim (h₁ m₁ ·) (h₂ m₂ ·)
  · simp [heq] at hxm

private lemma eval_prodFormula {t : ℕ} (ht : 1 ≤ t) {V : Type*} (G : SimpleGraph V)
    (φ₁ φ₂ : ℕ → CountingFormula t) (M k : ℕ) (a : Fin t → V) (n₁ n₂ : ℕ)
    (hn₁ : n₁ ≤ M) (hn₂ : n₂ ≤ M)
    (h₁ : ∀ m : ℕ, (φ₁ m).Eval G a ↔ n₁ = m) (h₂ : ∀ m : ℕ, (φ₂ m).Eval G a ↔ n₂ = m) :
    (prodFormula ht φ₁ φ₂ M k).Eval G a ↔ n₁ * n₂ = k := by
  rw [prodFormula, eval_disjList]; constructor
  · rintro ⟨_, hm, hma⟩; rcases List.mem_flatMap.mp hm with ⟨m₁, _, hm₂⟩
    rcases List.mem_map.mp hm₂ with ⟨m₂, _, rfl⟩; by_cases heq : m₁ * m₂ = k
    · simp only [heq, ↓reduceIte, CountingFormula.eval_and] at hma
      rw [(h₁ m₁).mp hma.1, (h₂ m₂).mp hma.2, heq]
    · simp [heq] at hma
  · intro hmul; refine ⟨_, List.mem_flatMap.mpr ⟨n₁, List.mem_range.mpr (Nat.lt_succ_of_le hn₁),
      List.mem_map.mpr ⟨n₂, List.mem_range.mpr (Nat.lt_succ_of_le hn₂), rfl⟩⟩, ?_⟩
    simp only [hmul, ↓reduceIte, CountingFormula.eval_and]; exact ⟨(h₁ n₁).mpr rfl, (h₂ n₂).mpr rfl⟩

private noncomputable def extCount {U V' : Type*} (F : SimpleGraph U) (G' : SimpleGraph V')
    {I : Type*} {T : SimpleGraph I} (hT : T.IsTree) (r : I) (X : I → Set U) (q : I)
    (α : X q → V') : ℕ :=
  Nat.card {f : F.induce (belowBagSet hT r X q ∪ X q) →g G' //
    ∀ x : X q, f ⟨x.1, Set.subset_union_right x.2⟩ = α x}

private lemma extCount_le {U V' : Type*} [Finite U] [Finite V'] [Nonempty V']
    (F : SimpleGraph U) (G' : SimpleGraph V') {I : Type*} {T : SimpleGraph I} (hT : T.IsTree)
    (r : I) (X : I → Set U) (q : I) (α : X q → V') :
    extCount F G' hT r X q α ≤ Nat.card V' ^ Nat.card U :=
  (Nat.card_le_card_of_injective Subtype.val Subtype.coe_injective).trans <|
    (SimpleGraph.card_hom_le _ _).trans <|
      Nat.pow_le_pow_right Nat.card_pos (Finite.card_subtype_le _)

private lemma extCount_root {U V' : Type*} (F : SimpleGraph U) (G' : SimpleGraph V')
    {I : Type*} {T : SimpleGraph I} (X : I → Set U) {r : I}
    (hTD : F.IsTreeDecomposition T X) (hXr : X r = ∅) (α : X r → V') :
    extCount F G' hTD.isTree r X r α = Nat.card (F →g G') := by
  have huniv : belowBagSet hTD.isTree r X r ∪ X r = Set.univ := by
    rw [hTD.belowBagSet_root_of_bag_eq_empty hXr, Set.univ_union]
  let eIso : F.induce (belowBagSet hTD.isTree r X r ∪ X r) ≃g F :=
    ⟨⟨fun x ↦ x.1, fun u ↦ ⟨u, huniv.symm ▸ Set.mem_univ u⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩, Iff.rfl⟩
  exact Nat.card_congr
    { toFun := fun f : {f : F.induce (belowBagSet hTD.isTree r X r ∪ X r) →g G' //
          ∀ x : X r, f ⟨x.1, Set.subset_union_right x.2⟩ = α x} ↦ f.1.comp eIso.symm.toHom
      invFun := fun g ↦ ⟨g.comp eIso.toHom, fun x ↦ False.elim (hXr.subset x.2)⟩
      left_inv := fun _ ↦ Subtype.ext (by ext x; simp), right_inv := fun _ ↦ by ext u; simp }

private lemma extCount_base {U V' : Type*} (F : SimpleGraph U) (G' : SimpleGraph V')
    {I : Type*} {T : SimpleGraph I} {hT : T.IsTree} {r : I} {X : I → Set U} {q : I}
    (hb : IsBaseNode hT r X q) (α : X q → V') : extCount F G' hT r X q α = 1 := by
  have hemp : belowBagSet hT r X q ∪ X q = ∅ := by
    rw [hb.belowBagSet_eq_empty, hb.2.2, Set.empty_union]
  have : IsEmpty ↥(belowBagSet hT r X q ∪ X q) := ⟨fun x ↦ hemp.subset x.2⟩
  have : IsEmpty (X q) := ⟨fun x ↦ hb.2.2.subset x.2⟩
  exact natCard_unique_mk ⟨default, fun x ↦ isEmptyElim x⟩
    fun _ ↦ Subtype.ext (Subsingleton.elim _ _)

private lemma extCount_introduce_pos {U V' : Type*} (F : SimpleGraph U) (G' : SimpleGraph V')
    {I : Type*} {T : SimpleGraph I} {X : I → Set U} {r q c : I} {u : U}
    (hTD : F.IsTreeDecomposition T X) (hc : ∀ c', hTD.isTree.IsChild r q c' ↔ c' = c)
    (hu : u ∉ X c) (hX : X q = insert u (X c)) (hfin_c : (X c).Finite) (α : X q → V')
    (hedge : ∀ v : X c, F.Adj u v.1 →
      G'.Adj (α ⟨u, hX.symm.subset (Set.mem_insert u _)⟩)
        (α ⟨v.1, hX.symm.subset (Set.mem_insert_of_mem u v.2)⟩)) :
    extCount F G' hTD.isTree r X q α = extCount F G' hTD.isTree r X c
      (fun x ↦ α ⟨x.1, hX.symm.subset (Set.mem_insert_of_mem u x.2)⟩) := by
  classical
  let hT := hTD.isTree; have huq : u ∈ X q := hX.symm.subset (Set.mem_insert u _)
  have hsub : X c ⊆ X q := fun _ hx ↦ hX.symm.subset (Set.mem_insert_of_mem u hx)
  have hbag_eq := IsIntroduceNode.belowBagSet_eq hTD hc hX
  have hu_not_Sc : u ∉ belowBagSet hT r X c ∪ X c := fun h ↦
    h.elim (fun hmem ↦ ((mem_belowBagSet_iff hT).mp (hbag_eq ▸ hmem)).2 huq) hu
  have hno_adj_Hc : ∀ w ∈ belowBagSet hT r X c, ¬ F.Adj u w := fun w hw hadj ↦
    (hTD.isSeparationTriple_belowBagSet r c hfin_c le_rfl).not_adj hw hu_not_Sc hadj.symm
  have hSq_eq : belowBagSet hT r X q ∪ X q = insert u (belowBagSet hT r X c ∪ X c) := by
    rw [hbag_eq, hX]; ext w; simp only [Set.mem_union, Set.mem_insert_iff]; tauto
  let e : {f : F.induce (belowBagSet hT r X q ∪ X q) →g G' //
      ∀ x : X q, f ⟨x.1, Set.subset_union_right x.2⟩ = α x} ≃
      {f' : F.induce (belowBagSet hT r X c ∪ X c) →g G' //
      ∀ x : X c, f' ⟨x.1, Set.subset_union_right x.2⟩ = α ⟨x.1, hsub x.2⟩} :=
    { toFun := fun ⟨f, hf⟩ ↦ ⟨⟨fun w ↦ f ⟨w.1, hSq_eq.symm.subset (Set.mem_insert_of_mem u w.2)⟩,
        fun hadj ↦ f.map_rel hadj⟩, fun x ↦ hf ⟨x.1, hsub x.2⟩⟩
      invFun := fun ⟨f', hf'⟩ ↦
        have h_adj {w} (hw : w ∈ belowBagSet hT r X c ∪ X c) (hadj : F.Adj u w) :
            G'.Adj (α ⟨u, huq⟩) (f' ⟨w, hw⟩) := by
          have hwX : w ∈ X c := hw.elim (fun h ↦ absurd hadj (hno_adj_Hc w h)) id
          rw [hf' ⟨w, hwX⟩]; exact hedge ⟨w, hwX⟩ hadj
        ⟨⟨fun w ↦ if hw : w.1 = u then α ⟨u, huq⟩
          else f' ⟨w.1, (hSq_eq.subset w.2).resolve_left hw⟩, by
            intro ⟨w₁, hw₁⟩ ⟨w₂, hw₂⟩ hadj; change F.Adj w₁ w₂ at hadj
            by_cases h1 : w₁ = u
            · subst h1; rw [dite_eq_left rfl, dite_eq_right hadj.ne.symm]
              exact h_adj ((hSq_eq.subset hw₂).resolve_left hadj.ne.symm) hadj
            · by_cases h2 : w₂ = u
              · subst h2; rw [dite_eq_right h1, dite_eq_left rfl]
                exact (h_adj ((hSq_eq.subset hw₁).resolve_left h1) hadj.symm).symm
              · rw [dite_eq_right h1, dite_eq_right h2]; exact f'.map_rel hadj⟩,
         fun x ↦ by
           by_cases hx : x.1 = u
           · exact (dite_eq_left hx).trans (congrArg α (Subtype.ext hx.symm))
           · exact (dite_eq_right hx).trans (hf' ⟨x.1, (hX.subset x.2).resolve_left hx⟩)⟩
      left_inv := fun ⟨f, hf⟩ ↦ Subtype.ext (DFunLike.ext _ _ fun ⟨w, hw⟩ ↦ by
        by_cases hwu : w = u
        · subst hwu; exact (dite_eq_left rfl).trans (hf ⟨w, huq⟩).symm
        · exact dite_eq_right hwu)
      right_inv := fun ⟨_, _⟩ ↦ Subtype.ext (DFunLike.ext _ _ fun ⟨w, hw⟩ ↦
        dite_eq_right fun (h : w = u) ↦ hu_not_Sc (h ▸ hw)) }
  exact Nat.card_congr e

private lemma extCount_introduce_zero {U V' : Type*} (F : SimpleGraph U) (G' : SimpleGraph V')
    {I : Type*} {T : SimpleGraph I} {X : I → Set U} {r q c : I} {u : U}
    (hTD : F.IsTreeDecomposition T X) (hX : X q = insert u (X c)) (α : X q → V')
    (v : X c) (hadj : F.Adj u v.1)
    (hbad : ¬ G'.Adj (α ⟨u, hX.symm.subset (Set.mem_insert u _)⟩)
      (α ⟨v.1, hX.symm.subset (Set.mem_insert_of_mem u v.2)⟩)) :
    extCount F G' hTD.isTree r X q α = 0 :=
  @Nat.card_of_isEmpty _ ⟨fun ⟨f, hf⟩ ↦ hbad <| by
    have hadj' := f.map_rel
      (a := ⟨u, Set.subset_union_right (hX.symm.subset (Set.mem_insert u _))⟩)
      (b := ⟨v.1, Set.subset_union_right (hX.symm.subset (Set.mem_insert_of_mem u v.2))⟩) hadj
    rwa [hf ⟨u, _⟩, hf ⟨v.1, _⟩] at hadj'⟩

private lemma extCount_introduce_ite {U V' : Type*} (F : SimpleGraph U) (G' : SimpleGraph V')
    {I : Type*} {T : SimpleGraph I} {X : I → Set U} {r q c : I} {u : U}
    (hTD : F.IsTreeDecomposition T X) (hc : ∀ c', hTD.isTree.IsChild r q c' ↔ c' = c)
    (hu : u ∉ X c) (hXq : X q = insert u (X c)) (hfin_c : (X c).Finite) (P : Prop)
    [Decidable P] (α : X q → V')
    (hev : P ↔ ∀ v : X c, F.Adj u v.1 →
      G'.Adj (α ⟨u, hXq.symm.subset (Set.mem_insert u _)⟩)
        (α ⟨v.1, hXq.symm.subset (Set.mem_insert_of_mem u v.2)⟩)) :
    extCount F G' hTD.isTree r X q α = if P then extCount F G' hTD.isTree r X c
      (fun x ↦ α ⟨x.1, hXq.symm.subset (Set.mem_insert_of_mem u x.2)⟩) else 0 := by
  classical
  split_ifs with h
  · exact extCount_introduce_pos F G' hTD hc hu hXq hfin_c α (hev.mp h)
  · obtain ⟨v, hadj, hbad⟩ : ∃ v : X c, F.Adj u v.1 ∧ ¬ G'.Adj
        (α ⟨u, hXq.symm.subset (Set.mem_insert u _)⟩)
        (α ⟨v.1, hXq.symm.subset (Set.mem_insert_of_mem u v.2)⟩) := by
      by_contra hno; exact h (hev.mpr fun v hadj ↦ by_contra fun hbad ↦ hno ⟨v, hadj, hbad⟩)
    exact extCount_introduce_zero F G' hTD hXq α v hadj hbad

private lemma extCount_forget {U V' : Type*} [DecidableEq U] [Finite U] [Fintype V']
    (F : SimpleGraph U) (G' : SimpleGraph V') {I : Type*} {T : SimpleGraph I} {X : I → Set U}
    {r q c : I} {u : U} (hTD : F.IsTreeDecomposition T X)
    (hc : ∀ c', hTD.isTree.IsChild r q c' ↔ c' = c) (hu : u ∉ X q) (hX : X c = insert u (X q))
    (α : X q → V') :
    extCount F G' hTD.isTree r X q α = ∑ v : V', extCount F G' hTD.isTree r X c
      (fun x : X c ↦ if hx : x.1 = u then v else α ⟨x.1, (hX.subset x.2).resolve_left hx⟩) := by
  let hT := hTD.isTree
  have hS_eq : belowBagSet hT r X q ∪ X q = belowBagSet hT r X c ∪ X c := by
    rw [IsForgetNode.belowBagSet_eq_insert hTD hc hu hX, hX]
    ext w; simp only [Set.mem_union, Set.mem_insert_iff]; tauto
  let eIso : F.induce (belowBagSet hT r X q ∪ X q) ≃g F.induce (belowBagSet hT r X c ∪ X c) :=
    ⟨⟨fun w ↦ ⟨w.1, hS_eq.subset w.2⟩, fun w ↦ ⟨w.1, hS_eq.symm.subset w.2⟩,
      fun _ ↦ rfl, fun _ ↦ rfl⟩, Iff.rfl⟩
  let αExt (v : V') (x : X c) : V' :=
    if hx : x.1 = u then v else α ⟨x.1, (hX.subset x.2).resolve_left hx⟩
  let S (v : V') := {f' : F.induce (belowBagSet hT r X c ∪ X c) →g G' //
    ∀ x : X c, f' ⟨x.1, Set.subset_union_right x.2⟩ = αExt v x}
  have hu_mem : u ∈ X c := hX.symm.subset (Set.mem_insert u _)
  let eSig : {f : F.induce (belowBagSet hT r X q ∪ X q) →g G' //
      ∀ x : X q, f ⟨x.1, Set.subset_union_right x.2⟩ = α x} ≃ Σ v : V', S v :=
    { toFun := fun ⟨f, hf⟩ ↦ ⟨f ⟨u, hS_eq.symm.subset (Set.subset_union_right hu_mem)⟩,
        ⟨f.comp eIso.symm.toHom, fun x ↦ by
          dsimp only [αExt]; split_ifs with hx
          · subst hx; rfl
          · exact hf ⟨x.1, (hX.subset x.2).resolve_left hx⟩⟩⟩
      invFun := fun ⟨v, ⟨f', hf'⟩⟩ ↦ ⟨f'.comp eIso.toHom, fun x ↦ by
        have hxu : x.1 ≠ u := fun h ↦ hu (h ▸ x.2)
        exact (hf' ⟨x.1, hX.symm.subset (Set.mem_insert_of_mem u x.2)⟩).trans
          (dite_eq_right hxu)⟩
      left_inv := fun ⟨_, _⟩ ↦ Subtype.ext (DFunLike.ext _ _ fun _ ↦ rfl)
      right_inv := fun ⟨v, ⟨f', hf'⟩⟩ ↦ by
        have hv : f' ⟨u, Set.subset_union_right hu_mem⟩ = v := by
          have h := hf' ⟨u, hu_mem⟩; dsimp only [αExt] at h; rwa [dite_eq_left rfl] at h
        subst hv; exact Sigma.ext rfl (heq_of_eq (Subtype.ext (DFunLike.ext _ _ fun _ ↦ rfl))) }
  let _ : ∀ v : V', Fintype (S v) := fun v ↦ Fintype.ofFinite (S v)
  change Nat.card _ = ∑ v : V', Nat.card (S v)
  rw [Nat.card_congr eSig, Nat.card_eq_fintype_card, Fintype.card_sigma]
  exact Finset.sum_congr rfl fun _ _ ↦ (Nat.card_eq_fintype_card).symm

private lemma extCount_join {U V' : Type*} (F : SimpleGraph U) (G' : SimpleGraph V')
    {I : Type*} {T : SimpleGraph I} {X : I → Set U} {r q c₁ c₂ : I}
    (hTD : F.IsTreeDecomposition T X) (hne : c₁ ≠ c₂)
    (hc : ∀ c, hTD.isTree.IsChild r q c ↔ c = c₁ ∨ c = c₂)
    (hX₁ : X q = X c₁) (hX₂ : X q = X c₂) (α : X q → V') :
    extCount F G' hTD.isTree r X q α =
      extCount F G' hTD.isTree r X c₁ (fun x : X c₁ ↦ α ⟨x.1, hX₁.symm.subset x.2⟩) *
        extCount F G' hTD.isTree r X c₂ (fun x : X c₂ ↦ α ⟨x.1, hX₂.symm.subset x.2⟩) := by
  classical
  let hT := hTD.isTree; have hc₁ : hT.IsChild r q c₁ := (hc c₁).mpr (.inl rfl)
  have hc₂ : hT.IsChild r q c₂ := (hc c₂).mpr (.inr rfl)
  have hbag_eq := IsJoinNode.belowBagSet_eq_union hTD hc hX₁ hX₂
  have hdisj := IsJoinNode.disjoint_belowBagSet hTD hc₁ hc₂ hne
  have hno_adj {w₁ w₂ : U} (h₁ : w₁ ∈ belowBagSet hT r X c₁) (h₂ : w₂ ∈ belowBagSet hT r X c₂) :
      ¬ F.Adj w₁ w₂ := IsJoinNode.not_adj_belowBagSet hTD hc₁ hc₂ hne h₁ h₂
  have hdisjX₁ (w : U) (hw : w ∈ belowBagSet hT r X c₁) : w ∉ X q :=
    ((mem_belowBagSet_iff hT).mp (hbag_eq ▸ Set.mem_union_left _ hw)).2
  have hS_eq : belowBagSet hT r X q ∪ X q =
      (belowBagSet hT r X c₁ ∪ X c₁) ∪ (belowBagSet hT r X c₂ ∪ X c₂) := by
    rw [hbag_eq, ← hX₁, ← hX₂]; ext w; simp only [Set.mem_union]; tauto
  let eProd : {f : F.induce (belowBagSet hT r X q ∪ X q) →g G' //
      ∀ x : X q, f ⟨x.1, Set.subset_union_right x.2⟩ = α x} ≃
      {f₁ : F.induce (belowBagSet hT r X c₁ ∪ X c₁) →g G' //
        ∀ x : X c₁, f₁ ⟨x.1, Set.subset_union_right x.2⟩ = α ⟨x.1, hX₁.symm.subset x.2⟩} ×
      {f₂ : F.induce (belowBagSet hT r X c₂ ∪ X c₂) →g G' //
        ∀ x : X c₂, f₂ ⟨x.1, Set.subset_union_right x.2⟩ = α ⟨x.1, hX₂.symm.subset x.2⟩} :=
    { toFun := fun ⟨f, hf⟩ ↦
        (⟨⟨fun w ↦ f ⟨w.1, hS_eq.symm.subset (.inl w.2)⟩, fun hadj ↦ f.map_rel hadj⟩,
          fun x ↦ hf ⟨x.1, hX₁.symm.subset x.2⟩⟩,
         ⟨⟨fun w ↦ f ⟨w.1, hS_eq.symm.subset (.inr w.2)⟩, fun hadj ↦ f.map_rel hadj⟩,
          fun x ↦ hf ⟨x.1, hX₂.symm.subset x.2⟩⟩)
      invFun := fun ⟨⟨f₁, hf₁⟩, ⟨f₂, hf₂⟩⟩ ↦
        have hagree (w : U) (hw₁ : w ∈ belowBagSet hT r X c₁ ∪ X c₁)
            (hw₂ : w ∈ belowBagSet hT r X c₂ ∪ X c₂) : f₁ ⟨w, hw₁⟩ = f₂ ⟨w, hw₂⟩ := by
          have hwX : w ∈ X q := hw₁.elim (fun h1 ↦ hw₂.elim
            (fun h2 ↦ absurd h2 (Set.disjoint_left.mp hdisj h1)) fun h ↦ hX₂.symm.subset h)
            fun h ↦ hX₁.symm.subset h
          rw [hf₁ ⟨w, hX₁.subset hwX⟩, hf₂ ⟨w, hX₂.subset hwX⟩]
        have hcross {w₁ w₂ : U} (h1 : w₁ ∈ belowBagSet hT r X c₁ ∪ X c₁)
            (h2 : w₂ ∉ belowBagSet hT r X c₁ ∪ X c₁) (hw₂ : w₂ ∈ belowBagSet hT r X q ∪ X q)
            (hadj : F.Adj w₁ w₂) :
            G'.Adj (f₁ ⟨w₁, h1⟩) (f₂ ⟨w₂, (hS_eq.subset hw₂).resolve_left h2⟩) := by
          have hw₂c₂ : w₂ ∈ belowBagSet hT r X c₂ := ((hS_eq.subset hw₂).resolve_left
            h2).resolve_right fun h ↦ h2 (.inr (hX₁.subset (hX₂.symm.subset h)))
          have hw₁X := h1.elim (fun h ↦ absurd hadj (hno_adj h hw₂c₂)) id
          rw [hagree w₁ h1 (.inr (hX₂.subset (hX₁.symm.subset hw₁X)))]; exact f₂.map_rel hadj
        ⟨⟨fun w ↦ if hw₁ : w.1 ∈ belowBagSet hT r X c₁ ∪ X c₁ then f₁ ⟨w.1, hw₁⟩
          else f₂ ⟨w.1, (hS_eq.subset w.2).resolve_left hw₁⟩, by
            intro ⟨w₁, hw₁⟩ ⟨w₂, hw₂⟩ hadj; change F.Adj w₁ w₂ at hadj
            by_cases h1 : w₁ ∈ belowBagSet hT r X c₁ ∪ X c₁ <;>
              by_cases h2 : w₂ ∈ belowBagSet hT r X c₁ ∪ X c₁
            · rw [dite_eq_left h1, dite_eq_left h2]; exact f₁.map_rel hadj
            · rw [dite_eq_left h1, dite_eq_right h2]; exact hcross h1 h2 hw₂ hadj
            · rw [dite_eq_right h1, dite_eq_left h2]; exact (hcross h2 h1 hw₁ hadj.symm).symm
            · rw [dite_eq_right h1, dite_eq_right h2]; exact f₂.map_rel hadj⟩,
         fun x ↦ (dite_eq_left (.inr (hX₁.subset x.2))).trans (hf₁ ⟨x.1, hX₁.subset x.2⟩)⟩
      left_inv := fun ⟨_, _⟩ ↦ Subtype.ext (DFunLike.ext _ _ fun _ ↦ by
        change (if hw₁ : _ then _ else _) = _; split_ifs <;> rfl)
      right_inv := fun ⟨⟨f₁, hf₁⟩, ⟨f₂, hf₂⟩⟩ ↦ Prod.ext
        (Subtype.ext (DFunLike.ext _ _ fun ⟨_, hw⟩ ↦ dite_eq_left hw))
        (Subtype.ext (DFunLike.ext _ _ fun ⟨w, hw⟩ ↦ by
          by_cases h1 : w ∈ belowBagSet hT r X c₁ ∪ X c₁
          · have hwX : w ∈ X q := h1.elim (fun h ↦ absurd hw (fun h2 ↦ h2.elim
              (Set.disjoint_left.mp hdisj h) fun hx ↦ hdisjX₁ w h (hX₂.symm.subset hx)))
              fun h ↦ hX₁.symm.subset h
            exact (dite_eq_left h1).trans
              ((hf₁ ⟨w, hX₁.subset hwX⟩).trans (hf₂ ⟨w, hX₂.subset hwX⟩).symm)
          · exact dite_eq_right h1)) }
  rw [extCount, Nat.card_congr eProd, Nat.card_prod]; rfl

private lemma exists_unused_var {U : Type*} {t : ℕ} {B : Set U} (hBfin : B.Finite)
    (hBcard : B.ncard < t) (π : B ↪ Fin t) : ∃ i : Fin t, ∀ x : B, π x ≠ i := by
  classical
  let used := hBfin.toFinset.attach.image fun x ↦ π ⟨x.1, hBfin.mem_toFinset.mp x.2⟩
  have hle : used.card ≤ B.ncard := Finset.card_image_le.trans
    (by rw [Finset.card_attach, ← Set.ncard_coe_finset, hBfin.coe_toFinset])
  have hlt : used.card < (Finset.univ : Finset (Fin t)).card := by
    rw [Finset.card_univ, Fintype.card_fin]; exact lt_of_le_of_lt hle hBcard
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  exact ⟨i, fun x hx ↦ hi (Finset.mem_image.mpr
    ⟨⟨x.1, hBfin.mem_toFinset.mpr x.2⟩, Finset.mem_attach _ _, hx⟩)⟩

private lemma introduce_eval_iff {t : ℕ} (ht : 1 ≤ t) {U V' : Type*} {F : SimpleGraph U}
    (G' : SimpleGraph V') {I : Type*} {T : SimpleGraph I} {X : I → Set U} {r q c : I} {u : U}
    (hTD : F.IsTreeDecomposition T X) (hc : ∀ c', hTD.isTree.IsChild r q c' ↔ c' = c)
    (hu : u ∉ X c) (hXq : X q = insert u (X c)) (hfin_c : (X c).Finite) (π : X q ↪ Fin t)
    (edges : List (X c)) (hedges : ∀ v : X c, v ∈ edges ↔ F.Adj u v.1)
    (φc : CountingFormula t) (k : ℕ) (a : Fin t → V')
    (hφc : φc.Eval G' a ↔ extCount F G' hTD.isTree r X c
      (fun x ↦ a (π ⟨x.1, hXq.symm.subset (Set.mem_insert_of_mem u x.2)⟩)) = k) :
    (let huq : u ∈ X q := hXq.symm.subset (Set.mem_insert u _)
     let hsub : X c ⊆ X q := fun _ hx ↦ hXq.symm.subset (Set.mem_insert_of_mem u hx)
     let edgeCheck := conjList (ttFormula t ht)
       (edges.map fun v ↦ .adj (π ⟨u, huq⟩) (π ⟨v.1, hsub v.2⟩))
     let ψ := if k = 0 then CountingFormula.not (.and edgeCheck (.not φc)) else .and edgeCheck φc
     ψ.Eval G' a ↔ extCount F G' hTD.isTree r X q (fun x ↦ a (π x)) = k) := by
  classical
  intro huq hsub edgeCheck ψ
  rw [extCount_introduce_ite F G' hTD hc hu hXq hfin_c (edgeCheck.Eval G' a) _ (by
    simp only [edgeCheck, eval_conjList, eval_ttFormula, true_and, List.mem_map]
    exact ⟨fun h v hadj ↦ h _ ⟨v, (hedges v).mpr hadj, rfl⟩,
      fun h _ ⟨v, hv, hveq⟩ ↦ hveq ▸ h v ((hedges v).mp hv)⟩)]
  by_cases hk0 : k = 0
  · subst hk0; simp only [ψ, ↓reduceIte, CountingFormula.eval_not, CountingFormula.eval_and,
      not_and, not_not, hφc]; split_ifs <;> simp [*]
  · simp only [ψ, hk0, ↓reduceIte, CountingFormula.eval_and, hφc]
    split_ifs with he <;> simp [he, Ne.symm hk0]

private lemma forget_eval_iff {t : ℕ} (ht : 1 ≤ t) {U V' : Type*} [DecidableEq U] [Finite U]
    [Finite V'] [Nonempty V'] {F : SimpleGraph U} (G' : SimpleGraph V') {I : Type*}
    {T : SimpleGraph I} {X : I → Set U} {r q c : I} {u : U} (hTD : F.IsTreeDecomposition T X)
    (hc : ∀ c', hTD.isTree.IsChild r q c' ↔ c' = c) (hu : u ∉ X q) (hXc : X c = insert u (X q))
    (π : X q ↪ Fin t) (iu : Fin t) (hiu : ∀ x : X q, π x ≠ iu) (πc : X c ↪ Fin t)
    (hπc : ∀ x : X c, πc x = if hx : x.1 = u then iu else π ⟨x.1, (hXc.subset x.2).resolve_left hx⟩)
    (φc : ℕ → CountingFormula t) (M k : ℕ) (hM : Nat.card V' ^ Nat.card U ≤ M)
    (hφc : ∀ a' : Fin t → V', ∀ m, (φc m).Eval G' a' ↔
      extCount F G' hTD.isTree r X c (fun x ↦ a' (πc x)) = m)
    (a : Fin t → V') :
    (sumBounded ht φc iu M k).Eval G' a ↔
      extCount F G' hTD.isTree r X q (fun x ↦ a (π x)) = k := by
  let _ : Fintype V' := Fintype.ofFinite V'
  have hupd (v : V') : (fun x : X c ↦ Function.update a iu v (πc x)) =
      (fun x : X c ↦ if hx : x.1 = u then v
        else a (π ⟨x.1, (hXc.subset x.2).resolve_left hx⟩)) := funext fun x ↦ by
    rw [hπc]; by_cases hx : x.1 = u
    · rw [dite_eq_left hx, dite_eq_left hx, Function.update_self]
    · rw [dite_eq_right hx, dite_eq_right hx, Function.update_of_ne (hiu _)]
  let val (v : V') : ℕ := extCount F G' hTD.isTree r X c (fun x ↦ Function.update a iu v (πc x))
  rw [eval_sumBounded ht G' φc iu a val (fun v m ↦ hφc (Function.update a iu v) m) M k,
    sum_filter_one_le_eq val fun v ↦ (extCount_le F G' hTD.isTree r X c _).trans hM,
    extCount_forget F G' hTD hc hu hXc]; simp_rw [val, hupd]

private lemma exists_countingFormula_extCount {t : ℕ} (ht : 1 ≤ t) {U V W : Type*}
    [Finite U] [Finite V] [Finite W] [Nonempty V] [Nonempty W]
    {F : SimpleGraph U} {G : SimpleGraph V} {H : SimpleGraph W}
    (hcard : Nat.card V = Nat.card W) {n : ℕ} {T : SimpleGraph (Fin n)} {X : Fin n → Set U}
    {r : Fin n} (hNice : F.IsNiceTreeDecomposition T X r)
    (hWidth : F.IsTreeDecompositionOfWidthLe T X (t - 1)) :
    ∀ q : Fin n, ∀ (π : X q ↪ Fin t) (k : ℕ),
      ∃ φ : CountingFormula t, (∀ i ∈ φ.freeVars, ∃ x : X q, π x = i) ∧
        (∀ a : Fin t → V, φ.Eval G a ↔
          extCount F G hNice.isTree r X q (fun x ↦ a (π x)) = k) ∧
        (∀ b : Fin t → W, φ.Eval H b ↔
          extCount F H hNice.isTree r X q (fun x ↦ b (π x)) = k) := by
  classical
  let _ : Fintype U := Fintype.ofFinite U; let hTD := hNice.isTreeDecomposition
  let hT := hNice.isTree; let M := Nat.card V ^ Nat.card U
  let Goal (q : Fin n) : Prop := ∀ (π : X q ↪ Fin t) (k : ℕ),
    ∃ φ : CountingFormula t, (∀ i ∈ φ.freeVars, ∃ x : X q, π x = i) ∧
      (∀ a : Fin t → V, φ.Eval G a ↔ extCount F G hT r X q (fun x ↦ a (π x)) = k) ∧
      (∀ b : Fin t → W, φ.Eval H b ↔ extCount F H hT r X q (fun x ↦ b (π x)) = k)
  suffices hstrong : ∀ m : ℕ, ∀ q : Fin n, (hT.sector r q).ncard = m → Goal q from
    fun q ↦ hstrong (hT.sector r q).ncard q rfl
  intro m; induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro q hm π k
    have child_lt {c : Fin n} (hc : hT.IsChild r q c) : (hT.sector r c).ncard < m := by
      rw [← hm]; exact Set.ncard_lt_ncard (Set.ssubset_iff_subset_ne.mpr
        ⟨fun _ hx ↦ hT.isAncestor_trans hc.isAncestor hx,
         fun heq ↦ hT.notMem_sector_of_isChild hc (heq.symm ▸ hT.self_mem_sector r q)⟩)
        (Set.toFinite _)
    let subEmb {B : Set U} (hB : B ⊆ X q) : B ↪ Fin t :=
      ⟨fun x ↦ π ⟨x.1, hB x.2⟩, fun _ _ hab ↦ Subtype.ext (Subtype.mk.inj (π.injective hab))⟩
    rcases hNice.node_cases q with hb | ⟨c, hc, u, hu, hXq⟩ | ⟨c, hc, u, hu, hXc⟩ |
        ⟨c₁, c₂, hne, hc, hX₁, hX₂⟩
    · by_cases hk : k = 1
      · subst hk; exact ⟨ttFormula t ht, fun _ hi ↦ by simp at hi,
          fun _ ↦ by simp [extCount_base F G hb], fun _ ↦ by simp [extCount_base F H hb]⟩
      · exact ⟨ffFormula t ht, fun _ hi ↦ by simp at hi,
          fun _ ↦ by simp [extCount_base F G hb, Ne.symm hk],
          fun _ ↦ by simp [extCount_base F H hb, Ne.symm hk]⟩
    · have huq : u ∈ X q := hXq.symm.subset (Set.mem_insert u _)
      have hsub : X c ⊆ X q := fun _ hx ↦ hXq.symm.subset (Set.mem_insert_of_mem u hx)
      obtain ⟨φc, hφc_fv, hφc_G, hφc_H⟩ := ih _ (child_lt ((hc c).mpr rfl)) c rfl (subEmb hsub) k
      let edges := (Finset.univ.filter fun v : X c ↦ F.Adj u v.1).toList
      let edgeCheck := conjList (ttFormula t ht)
        (edges.map fun v ↦ .adj (π ⟨u, huq⟩) (π ⟨v.1, hsub v.2⟩))
      let ψ := if k = 0 then CountingFormula.not (.and edgeCheck (.not φc)) else .and edgeCheck φc
      have hedges (v : X c) : v ∈ edges ↔ F.Adj u v.1 := by simp [edges]
      refine ⟨ψ, fun i hi ↦ ?_,
        fun a ↦ introduce_eval_iff ht G hTD hc hu hXq (hWidth.2 c).1 π edges hedges φc k a
          (hφc_G a),
        fun b ↦ introduce_eval_iff ht H hTD hc hu hXq (hWidth.2 c).1 π edges hedges φc k b
          (hφc_H b)⟩
      have hfv_e : ∀ j ∈ edgeCheck.freeVars, ∃ x : X q, π x = j := fun j hj ↦ by
        rw [mem_freeVars_conjList _ _ (freeVars_ttFormula t ht)] at hj
        rcases hj with ⟨_, hm_adj, hj_mem⟩; rcases List.mem_map.mp hm_adj with ⟨v, _, rfl⟩
        simp only [CountingFormula.freeVars_adj, Finset.mem_insert, Finset.mem_singleton] at hj_mem
        rcases hj_mem with rfl | rfl <;> [exact ⟨⟨u, huq⟩, rfl⟩; exact ⟨⟨v.1, hsub v.2⟩, rfl⟩]
      by_cases hk0 : k = 0 <;> simp only [ψ, hk0, ↓reduceIte, CountingFormula.freeVars_not,
        CountingFormula.freeVars_and, Finset.mem_union] at hi <;>
        exact hi.elim (hfv_e i) fun hj ↦ let ⟨x, hx⟩ := hφc_fv i hj; ⟨⟨x.1, hsub x.2⟩, hx⟩
    · have hcard_lt : (X q).ncard < t := by
        have hnc := (hWidth.2 c).2
        rw [hXc, Set.ncard_insert_of_notMem hu (hWidth.2 q).1] at hnc; omega
      obtain ⟨iu, hiu⟩ := exists_unused_var (hWidth.2 q).1 hcard_lt π
      let πc : X c ↪ Fin t :=
        ⟨fun x ↦ if hx : x.1 = u then iu else π ⟨x.1, (hXc.subset x.2).resolve_left hx⟩,
         fun x₁ x₂ heq ↦ by
           dsimp only at heq; by_cases h1 : x₁.1 = u <;> by_cases h2 : x₂.1 = u
           · exact Subtype.ext (h1.trans h2.symm)
           · rw [dite_eq_left h1, dite_eq_right h2] at heq; exact absurd heq.symm (hiu _)
           · rw [dite_eq_right h1, dite_eq_left h2] at heq; exact absurd heq (hiu _)
           · rw [dite_eq_right h1, dite_eq_right h2] at heq
             exact Subtype.ext (Subtype.mk.inj (π.injective heq))⟩
      have hih := fun m ↦ ih _ (child_lt ((hc c).mpr rfl)) c rfl πc m
      let φc : ℕ → CountingFormula t := fun m ↦ (hih m).choose
      refine ⟨sumBounded ht φc iu M k, fun i hi ↦ ?_,
        forget_eval_iff ht G hTD hc hu hXc π iu hiu πc (fun _ ↦ rfl) φc M k le_rfl
          (fun a m ↦ (hih m).choose_spec.2.1 a),
        forget_eval_iff ht H hTD hc hu hXc π iu hiu πc (fun _ ↦ rfl) φc M k (by rw [← hcard])
          (fun b m ↦ (hih m).choose_spec.2.2 b)⟩
      obtain ⟨hne, hiS'⟩ := Finset.mem_erase.mp <| mem_freeVars_sumBounded ht φc iu
        (fun m i hi ↦ let ⟨x, hx⟩ := (hih m).choose_spec.1 i hi
          Finset.mem_image.mpr ⟨x, Finset.mem_univ x, hx⟩) M k i hi
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hiS'
      by_cases hxu : x.1 = u
      · exact absurd (dite_eq_left hxu : πc x = iu) hne
      · exact ⟨⟨x.1, (hXc.subset x.2).resolve_left hxu⟩, (dite_eq_right hxu : πc x = _).symm⟩
    · have ih₁ := fun m ↦ ih _ (child_lt ((hc c₁).mpr (.inl rfl))) c₁ rfl (subEmb hX₁.symm.subset) m
      have ih₂ := fun m ↦ ih _ (child_lt ((hc c₂).mpr (.inr rfl))) c₂ rfl (subEmb hX₂.symm.subset) m
      let φ₁ : ℕ → CountingFormula t := fun m ↦ (ih₁ m).choose
      let φ₂ : ℕ → CountingFormula t := fun m ↦ (ih₂ m).choose
      have hS₁ : ∀ m, (φ₁ m).freeVars ⊆ Finset.univ.image π := fun m i hi ↦
        let ⟨x, hx⟩ := (ih₁ m).choose_spec.1 i hi
        Finset.mem_image.mpr ⟨⟨x.1, hX₁.symm.subset x.2⟩, Finset.mem_univ _, hx⟩
      have hS₂ : ∀ m, (φ₂ m).freeVars ⊆ Finset.univ.image π := fun m i hi ↦
        let ⟨x, hx⟩ := (ih₂ m).choose_spec.1 i hi
        Finset.mem_image.mpr ⟨⟨x.1, hX₂.symm.subset x.2⟩, Finset.mem_univ _, hx⟩
      refine ⟨prodFormula ht φ₁ φ₂ M k, fun i hi ↦ ?_, fun a ↦ ?_, fun b ↦ ?_⟩
      · obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp (mem_freeVars_prodFormula ht φ₁ φ₂ M k hS₁ hS₂ hi)
        exact ⟨x, rfl⟩
      · rw [extCount_join F G hTD hne hc hX₁ hX₂]
        exact eval_prodFormula ht G φ₁ φ₂ M k a _ _
          (extCount_le F G hT r X c₁ _) (extCount_le F G hT r X c₂ _)
          (fun m ↦ (ih₁ m).choose_spec.2.1 a) (fun m ↦ (ih₂ m).choose_spec.2.1 a)
      · rw [extCount_join F H hTD hne hc hX₁ hX₂]
        exact eval_prodFormula ht H φ₁ φ₂ M k b _ _
          ((extCount_le F H hT r X c₁ _).trans_eq (by dsimp [M]; rw [hcard]))
          ((extCount_le F H hT r X c₂ _).trans_eq (by dsimp [M]; rw [hcard]))
          (fun m ↦ (ih₁ m).choose_spec.2.2 b) (fun m ↦ (ih₂ m).choose_spec.2.2 b)

end CountingToTreewidth

section TreewidthToWL

private lemma count_map_univ {α β : Type*} [Fintype α] [DecidableEq β] (f : α → β) (b : β) :
    (Finset.univ.val.map f).count b = (Finset.univ.filter fun a ↦ f a = b).card := by
  classical
  rw [Multiset.count_map, ← Finset.card_val, ← Finset.filter_val]
  exact congrArg Multiset.card (Multiset.filter_congr fun _ _ ↦ eq_comm)

private def finSnocEquiv (m : ℕ) (α : Type*) : (Fin m → α) × α ≃ (Fin (m + 1) → α) where
  toFun p := Fin.snoc p.1 p.2
  invFun u := (Fin.init u, u (Fin.last m))
  left_inv p := Prod.ext (funext fun i ↦ by simp) (by simp)
  right_inv u := Fin.snoc_init_self u

private lemma fin_init_comp_swap {k : ℕ} {α : Type*} (u : Fin (k + 1) → α) (j : Fin k) :
    Fin.init (u ∘ Equiv.swap j.castSucc (Fin.last k)) =
      Function.update (Fin.init u) j (u (Fin.last k)) := by
  funext m; by_cases hm : m = j
  · subst hm; simp [Fin.init]
  · simp [Fin.init, Function.update, hm, Equiv.swap_apply_of_ne_of_ne
      ((Fin.castSucc_injective k).ne hm) (Fin.castSucc_ne_last m)]

private structure LabelledTWGraph (t : ℕ) where
  Vertex : Type
  finite : Finite Vertex
  graph : LoopGraph Vertex
  label : Fin t → Vertex
  twRoot : ∃ (n : ℕ) (T : SimpleGraph (Fin n)) (X : Fin n → Set Vertex) (r : Fin n),
    graph.toSimpleGraph.IsTreeDecompositionOfWidthLe T X (t - 1) ∧ Set.range label ⊆ X r

private noncomputable def homVec {t : ℕ} {V : Type*} (F : LabelledTWGraph t)
    (G : SimpleGraph V) (x : Fin t → V) : ℝ :=
  (Nat.card {h : F.graph.Hom G // ∀ i, h (F.label i) = x i} : ℝ)

private noncomputable def homVecSum {t : ℕ} {V W : Type*} (F : LabelledTWGraph t)
    (G : SimpleGraph V) (H : SimpleGraph W) : (Fin t → V) ⊕ (Fin t → W) → ℝ
  | .inl x => homVec F G x | .inr y => homVec F H y

private abbrev twSpan (t : ℕ) {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W) :
    Submodule ℝ ((Fin t → V) ⊕ (Fin t → W) → ℝ) :=
  Submodule.span ℝ {g | ∃ F : LabelledTWGraph t, g = homVecSum F G H}

private lemma sum_homVec {t : ℕ} {V : Type*} [Fintype V] (F : LabelledTWGraph t)
    (G : SimpleGraph V) : (∑ x : Fin t → V, homVec F G x) = (F.graph.homCount G : ℝ) := by
  classical
  have := F.finite; let _ : Fintype F.Vertex := Fintype.ofFinite F.Vertex
  have : Finite (F.graph.Hom G) := Finite.of_injective _ DFunLike.coe_injective
  let _ : Fintype (F.graph.Hom G) := Fintype.ofFinite _
  let e : (Σ x : Fin t → V, {h : F.graph.Hom G // ∀ i, h (F.label i) = x i}) ≃ F.graph.Hom G :=
    { toFun := fun ⟨_, h⟩ ↦ h.1, invFun := fun h ↦ ⟨fun i ↦ h (F.label i), ⟨h, fun _ ↦ rfl⟩⟩
      left_inv := fun ⟨_, ⟨_, hx⟩⟩ ↦ by cases funext hx; rfl, right_inv := fun _ ↦ rfl }
  rw [LoopGraph.homCount_def, ← Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_sigma,
    Nat.cast_sum]
  refine Finset.sum_congr rfl fun _ _ ↦ ?_; dsimp only [homVec]; rw [Nat.card_eq_fintype_card]

private lemma homCount_eq_of_homIndist {t : ℕ} {V W : Type*} {G : SimpleGraph V}
    {H : SimpleGraph W} (hHom : HomIndistSimple (fun K ↦ K.HasTreewidthLe (t - 1)) G H)
    (F : LabelledTWGraph t) : F.graph.homCount G = F.graph.homCount H := by
  let _ := F.finite; by_cases hsimp : F.graph.IsSimple
  · obtain ⟨n, T, X, _, hTD, _⟩ := F.twRoot
    rw [LoopGraph.homCount_eq_card_simpleGraphHom hsimp,
      LoopGraph.homCount_eq_card_simpleGraphHom hsimp]
    exact hHom F.graph.toSimpleGraph ⟨n, T, X, hTD⟩
  · simp [LoopGraph.homCount_eq_zero_of_not_isSimple hsimp]

private lemma sum_homVecSum_eq {t : ℕ} {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W}
    (hHom : HomIndistSimple (fun K ↦ K.HasTreewidthLe (t - 1)) G H)
    {f : (Fin t → V) ⊕ (Fin t → W) → ℝ} (hf : f ∈ twSpan t G H) :
    (∑ x : Fin t → V, f (.inl x)) = ∑ y : Fin t → W, f (.inr y) := by
  induction hf using Submodule.span_induction with
  | mem _ hmem =>
    obtain ⟨F, rfl⟩ := hmem; simp only [homVecSum, sum_homVec, homCount_eq_of_homIndist hHom F]
  | zero => simp
  | add _ _ _ _ ih₁ ih₂ => simp only [Pi.add_apply, Finset.sum_add_distrib, ih₁, ih₂]
  | smul c _ _ ih => simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, ih]

private def constTW (t : ℕ) (_ht : 1 ≤ t) : LabelledTWGraph t where
  Vertex := Fin t; finite := inferInstance; graph := LoopGraph.bot (Fin t); label := id
  twRoot := ⟨1, ⊥, fun _ ↦ Set.univ, 0,
    ⟨(LoopGraph.bot (Fin t)).toSimpleGraph.isTreeDecomposition_trivial, fun _ ↦
      ⟨Set.finite_univ, by rw [Set.ncard_univ, Nat.card_fin]; omega⟩⟩, Set.subset_univ _⟩

private lemma homVec_constTW {t : ℕ} (ht : 1 ≤ t) {V : Type*} (G : SimpleGraph V)
    (x : Fin t → V) : homVec (constTW t ht) G x = 1 := by
  rw [homVec, natCard_unique_mk ⟨⟨x, fun h ↦ h.elim⟩, fun _ ↦ rfl⟩
    fun ⟨_, hh⟩ ↦ Subtype.ext (by ext i; exact hh i), Nat.cast_one]

private def eqSetoid (t : ℕ) (i j : Fin t) : Setoid (Fin t) :=
  Relation.EqvGen.setoid (fun a b ↦ a = i ∧ b = j)

private def eqTW (t : ℕ) (_ht : 1 ≤ t) (i j : Fin t) : LabelledTWGraph t where
  Vertex := Quotient (eqSetoid t i j)
  finite := Finite.of_surjective _ Quotient.mk_surjective
  graph := LoopGraph.bot _; label p := Quotient.mk (eqSetoid t i j) p
  twRoot := ⟨1, ⊥, fun _ ↦ Set.univ, 0,
    ⟨(LoopGraph.bot (Quotient (eqSetoid t i j))).toSimpleGraph.isTreeDecomposition_trivial,
     fun _ ↦ ⟨Set.finite_univ, by
       have hle := Nat.card_le_card_of_surjective _ (Quotient.mk_surjective (s := eqSetoid t i j))
       rw [Set.ncard_univ]; rw [Nat.card_fin] at hle; omega⟩⟩, Set.subset_univ _⟩

private lemma homVec_eqTW {t : ℕ} (ht : 1 ≤ t) {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (i j : Fin t) (x : Fin t → V) :
    homVec (eqTW t ht i j) G x = if x i = x j then 1 else 0 := by
  rw [homVec]; by_cases heq : x i = x j
  · have hinv : ∀ a b : Fin t, (eqSetoid t i j).r a b → x a = x b := fun a b hab ↦ by
      change Relation.EqvGen _ a b at hab; induction hab with
      | rel _ _ r => rcases r with ⟨rfl, rfl⟩; exact heq | refl _ => rfl
      | symm _ _ _ ih => exact ih.symm | trans _ _ _ _ _ h₁ h₂ => exact h₁.trans h₂
    rw [ite_eq_left heq, natCard_unique_mk ⟨⟨Quotient.lift x hinv, fun h ↦ h.elim⟩, fun _ ↦ rfl⟩
      fun ⟨_, hh⟩ ↦ Subtype.ext (by ext ⟨p⟩; exact hh p), Nat.cast_one]
  · have hemp : IsEmpty {h : (eqTW t ht i j).graph.Hom G //
        ∀ p, h ((eqTW t ht i j).label p) = x p} := ⟨fun ⟨h, hh⟩ ↦ heq <| by
      rw [← hh i, ← hh j]; exact congrArg h (Quotient.sound (Relation.EqvGen.rel _ _ ⟨rfl, rfl⟩))⟩
    rw [ite_eq_right heq, @Nat.card_of_isEmpty _ hemp, Nat.cast_zero]

private def adjTW (t : ℕ) (_ht : 1 ≤ t) (i j : Fin t) : LabelledTWGraph t where
  Vertex := Fin t; finite := inferInstance; label := id
  graph := ⟨fun a b ↦ (a = i ∧ b = j) ∨ (a = j ∧ b = i), by
    rintro _ _ (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> [exact .inr ⟨rfl, rfl⟩; exact .inl ⟨rfl, rfl⟩]⟩
  twRoot := ⟨1, ⊥, fun _ ↦ Set.univ, 0, ⟨isTreeDecomposition_trivial _, fun _ ↦
    ⟨Set.finite_univ, by rw [Set.ncard_univ, Nat.card_fin]; omega⟩⟩, Set.subset_univ _⟩

private lemma homVec_adjTW {t : ℕ} (ht : 1 ≤ t) {V : Type*} (G : SimpleGraph V)
    [DecidableRel G.Adj] (i j : Fin t) (x : Fin t → V) :
    homVec (adjTW t ht i j) G x = if G.Adj (x i) (x j) then 1 else 0 := by
  rw [homVec]; by_cases hadj : G.Adj (x i) (x j)
  · have hmap : ∀ {a b : Fin t}, (adjTW t ht i j).graph.adj a b → G.Adj (x a) (x b) := by
      rintro a b (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> [exact hadj; exact hadj.symm]
    rw [ite_eq_left hadj, natCard_unique_mk ⟨⟨x, hmap⟩, fun _ ↦ rfl⟩
      fun ⟨_, hh⟩ ↦ Subtype.ext (by ext p; exact hh p), Nat.cast_one]
  · have hemp : IsEmpty {h : (adjTW t ht i j).graph.Hom G //
        ∀ p, h ((adjTW t ht i j).label p) = x p} :=
      ⟨fun ⟨h, hh⟩ ↦ hadj <| by rw [← hh i, ← hh j]; exact h.map_adj (Or.inl ⟨rfl, rfl⟩)⟩
    rw [ite_eq_right hadj, @Nat.card_of_isEmpty _ hemp, Nat.cast_zero]

private def glueSetoid {t : ℕ} (F₁ F₂ : LabelledTWGraph t) : Setoid (F₁.Vertex ⊕ F₂.Vertex) :=
  Relation.EqvGen.setoid (fun a b ↦ ∃ i : Fin t, a = .inl (F₁.label i) ∧ b = .inr (F₂.label i))

private lemma glueSetoid_mem_range_of_ne {t : ℕ} {F₁ F₂ : LabelledTWGraph t}
    {a b : F₁.Vertex ⊕ F₂.Vertex} (hab : (glueSetoid F₁ F₂).r a b) :
    a = b ∨
      ((∀ u, a = .inl u → u ∈ Set.range F₁.label) ∧ (∀ v, a = .inr v → v ∈ Set.range F₂.label)) ∧
      ((∀ u, b = .inl u → u ∈ Set.range F₁.label) ∧
        (∀ v, b = .inr v → v ∈ Set.range F₂.label)) := by
  change Relation.EqvGen _ a b at hab; induction hab with
  | rel _ _ r =>
    rcases r with ⟨i, rfl, rfl⟩
    exact .inr ⟨⟨(by rintro _ ⟨⟩; exact ⟨i, rfl⟩), by rintro _ ⟨⟩⟩,
      ⟨(by rintro _ ⟨⟩), by rintro _ ⟨⟩; exact ⟨i, rfl⟩⟩⟩
  | refl _ => exact .inl rfl
  | symm _ _ _ ih => rcases ih with rfl | ⟨ha, hb⟩; exacts [.inl rfl, .inr ⟨hb, ha⟩]
  | trans _ _ _ _ _ ih₁ ih₂ =>
    rcases ih₁ with rfl | ⟨ha, _⟩; · exact ih₂
    · rcases ih₂ with rfl | ⟨_, hc⟩ <;> exact .inr ⟨ha, ‹_›⟩

private def glueGraph {t : ℕ} (F₁ F₂ : LabelledTWGraph t) :
    LoopGraph (Quotient (glueSetoid F₁ F₂)) where
  adj x y := ∃ a b : F₁.Vertex ⊕ F₂.Vertex,
    Quotient.mk (glueSetoid F₁ F₂) a = x ∧ Quotient.mk (glueSetoid F₁ F₂) b = y ∧
      ((∃ u v : F₁.Vertex, a = .inl u ∧ b = .inl v ∧ F₁.graph.adj u v) ∨
       (∃ u v : F₂.Vertex, a = .inr u ∧ b = .inr v ∧ F₂.graph.adj u v))
  symm := by
    rintro _ _ ⟨_, _, rfl, rfl, ⟨u, v, rfl, rfl, h⟩ | ⟨u, v, rfl, rfl, h⟩⟩
    · exact ⟨.inl v, .inl u, rfl, rfl, .inl ⟨v, u, rfl, rfl, F₁.graph.symm h⟩⟩
    · exact ⟨.inr v, .inr u, rfl, rfl, .inr ⟨v, u, rfl, rfl, F₂.graph.symm h⟩⟩

private noncomputable def glueTW {t : ℕ} (F₁ F₂ : LabelledTWGraph t) : LabelledTWGraph t where
  Vertex := Quotient (glueSetoid F₁ F₂)
  finite := have := F₁.finite; have := F₂.finite; Finite.of_surjective _ Quotient.mk_surjective
  graph := glueGraph F₁ F₂
  label i := Quotient.mk (glueSetoid F₁ F₂) (.inl (F₁.label i))
  twRoot := by
    classical
    obtain ⟨n₁, T₁, X₁, r₁, ⟨hTD₁, hbags₁⟩, hR₁⟩ := F₁.twRoot
    obtain ⟨n₂, T₂, X₂, r₂, ⟨hTD₂, hbags₂⟩, hR₂⟩ := F₂.twRoot
    let π := Quotient.mk (glueSetoid F₁ F₂); let Tsum := attachTree T₁ T₂ r₁ r₂
    let Xsum : Fin n₁ ⊕ Fin n₂ → Set (Quotient (glueSetoid F₁ F₂)) :=
      Sum.elim (fun t₁ ↦ π '' (.inl '' X₁ t₁)) (fun t₂ ↦ π '' (.inr '' X₂ t₂))
    have hTDsum : (glueGraph F₁ F₂).toSimpleGraph.IsTreeDecomposition Tsum Xsum := by
      refine ⟨isTree_attachTree hTD₁.isTree hTD₂.isTree r₁ r₂, ?_, ?_, ?_⟩
      · ext q; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
        refine Quotient.inductionOn q ?_; rintro (u | v)
        · obtain ⟨t₁, ht₁⟩ := hTD₁.exists_mem_of_vertex u
          exact ⟨.inl t₁, .inl u, ⟨u, ht₁, rfl⟩, rfl⟩
        · obtain ⟨t₂, ht₂⟩ := hTD₂.exists_mem_of_vertex v
          exact ⟨.inr t₂, .inr v, ⟨v, ht₂, rfl⟩, rfl⟩
      · rintro _ _ ⟨hne, _, _, rfl, rfl, ⟨u, v, rfl, rfl, huv⟩ | ⟨u, v, rfl, rfl, huv⟩⟩
        · obtain ⟨t₁, hu, hv⟩ := hTD₁.exists_bag_of_adj
            ⟨fun h ↦ hne (congrArg (fun z ↦ π (.inl z)) h), huv⟩
          exact ⟨.inl t₁, ⟨.inl u, ⟨u, hu, rfl⟩, rfl⟩, ⟨.inl v, ⟨v, hv, rfl⟩, rfl⟩⟩
        · obtain ⟨t₂, hu, hv⟩ := hTD₂.exists_bag_of_adj
            ⟨fun h ↦ hne (congrArg (fun z ↦ π (.inr z)) h), huv⟩
          exact ⟨.inr t₂, ⟨.inr u, ⟨u, hu, rfl⟩, rfl⟩, ⟨.inr v, ⟨v, hv, rfl⟩, rfl⟩⟩
      · intro q; rw [preconnected_induce_attachTree_iff]
        let φ₁ (u : F₁.Vertex) (hq : π (.inl u) = q) :
            T₁.induce {s | u ∈ X₁ s} →g T₁.induce (Sum.inl ⁻¹' {s | q ∈ Xsum s}) :=
          ⟨fun z ↦ ⟨z.1, .inl u, ⟨u, z.2, rfl⟩, hq⟩, fun h ↦ h⟩
        let φ₂ (u : F₂.Vertex) (hq : π (.inr u) = q) :
            T₂.induce {s | u ∈ X₂ s} →g T₂.induce (Sum.inr ⁻¹' {s | q ∈ Xsum s}) :=
          ⟨fun z ↦ ⟨z.1, .inr u, ⟨u, z.2, rfl⟩, hq⟩, fun h ↦ h⟩
        refine ⟨?_, ?_, ?_⟩
        · rintro ⟨t₁, _, ⟨u₁, hu₁, rfl⟩, hq₁⟩ ⟨t₁', _, ⟨u₁', hu₁', rfl⟩, hq₁'⟩
          by_cases heq : u₁ = u₁'
          · subst heq; obtain ⟨p⟩ := hTD₁.preconnected_fiber u₁ ⟨t₁, hu₁⟩ ⟨t₁', hu₁'⟩
            exact ⟨p.map (φ₁ u₁ hq₁)⟩
          · rcases glueSetoid_mem_range_of_ne (Quotient.exact (hq₁.trans hq₁'.symm)) with
                h_eq | ⟨⟨ha, _⟩, ⟨hb, _⟩⟩
            · exact absurd (Sum.inl.inj h_eq) heq
            · obtain ⟨p₁⟩ := hTD₁.preconnected_fiber u₁ ⟨t₁, hu₁⟩ ⟨r₁, hR₁ (ha u₁ rfl)⟩
              obtain ⟨p₂⟩ := hTD₁.preconnected_fiber u₁' ⟨r₁, hR₁ (hb u₁' rfl)⟩ ⟨t₁', hu₁'⟩
              exact ⟨((p₁.map (φ₁ u₁ hq₁)).copy rfl rfl).append
                ((p₂.map (φ₁ u₁' hq₁')).copy rfl rfl)⟩
        · rintro ⟨t₂, _, ⟨u₂, hu₂, rfl⟩, hq₂⟩ ⟨t₂', _, ⟨u₂', hu₂', rfl⟩, hq₂'⟩
          by_cases heq : u₂ = u₂'
          · subst heq; obtain ⟨p⟩ := hTD₂.preconnected_fiber u₂ ⟨t₂, hu₂⟩ ⟨t₂', hu₂'⟩
            exact ⟨p.map (φ₂ u₂ hq₂)⟩
          · rcases glueSetoid_mem_range_of_ne (Quotient.exact (hq₂.trans hq₂'.symm)) with
                h_eq | ⟨⟨_, ha⟩, ⟨_, hb⟩⟩
            · exact absurd (Sum.inr.inj h_eq) heq
            · obtain ⟨p₁⟩ := hTD₂.preconnected_fiber u₂ ⟨t₂, hu₂⟩ ⟨r₂, hR₂ (ha u₂ rfl)⟩
              obtain ⟨p₂⟩ := hTD₂.preconnected_fiber u₂' ⟨r₂, hR₂ (hb u₂' rfl)⟩ ⟨t₂', hu₂'⟩
              exact ⟨((p₁.map (φ₂ u₂ hq₂)).copy rfl rfl).append
                ((p₂.map (φ₂ u₂' hq₂')).copy rfl rfl)⟩
        · rintro ⟨t₁, _, ⟨u₁, hu₁, rfl⟩, hq₁⟩ ⟨t₂, _, ⟨u₂, hu₂, rfl⟩, hq₂⟩
          rcases glueSetoid_mem_range_of_ne (Quotient.exact (hq₁.trans hq₂.symm)) with
              h_eq | ⟨⟨ha, _⟩, ⟨_, hb⟩⟩
          · cases h_eq
          · exact ⟨⟨.inl u₁, ⟨u₁, hR₁ (ha u₁ rfl), rfl⟩, hq₁⟩,
              ⟨.inr u₂, ⟨u₂, hR₂ (hb u₂ rfl), rfl⟩, hq₂⟩⟩
    have hbags_sum : ∀ s : Fin n₁ ⊕ Fin n₂, (Xsum s).Finite ∧ (Xsum s).ncard ≤ (t - 1) + 1 := by
      rintro (t₁ | t₂)
      · exact ⟨((hbags₁ t₁).1.image Sum.inl).image π,
          (Set.ncard_image_le ((hbags₁ t₁).1.image Sum.inl)).trans
            ((Set.ncard_image_of_injective _ Sum.inl_injective).trans_le (hbags₁ t₁).2)⟩
      · exact ⟨((hbags₂ t₂).1.image Sum.inr).image π,
          (Set.ncard_image_le ((hbags₂ t₂).1.image Sum.inr)).trans
            ((Set.ncard_image_of_injective _ Sum.inr_injective).trans_le (hbags₂ t₂).2)⟩
    let e : Fin (n₁ + n₂) ≃ Fin n₁ ⊕ Fin n₂ := finSumFinEquiv.symm
    refine ⟨n₁ + n₂, Tsum.comap e, Xsum ∘ e, e.symm (.inl r₁),
      ⟨hTDsum.comap_treeIso ⟨e, Iff.rfl⟩, fun s ↦ hbags_sum (e s)⟩, ?_⟩
    rintro q ⟨i, rfl⟩; simp only [Function.comp_apply, Equiv.apply_symm_apply]
    exact ⟨.inl (F₁.label i), ⟨F₁.label i, hR₁ ⟨i, rfl⟩, rfl⟩, rfl⟩

private lemma homVec_glueTW {t : ℕ} {V : Type*} (F₁ F₂ : LabelledTWGraph t)
    (G : SimpleGraph V) (x : Fin t → V) :
    homVec (glueTW F₁ F₂) G x = homVec F₁ G x * homVec F₂ G x := by
  simp only [homVec]
  let e : {h : (glueTW F₁ F₂).graph.Hom G // ∀ i, h ((glueTW F₁ F₂).label i) = x i} ≃
      {h : F₁.graph.Hom G // ∀ i, h (F₁.label i) = x i} ×
      {h : F₂.graph.Hom G // ∀ i, h (F₂.label i) = x i} :=
    { toFun := fun ⟨h, hx⟩ ↦
        (⟨⟨fun u ↦ h (Quotient.mk _ (.inl u)), fun hab ↦
            h.map_adj ⟨_, _, rfl, rfl, .inl ⟨_, _, rfl, rfl, hab⟩⟩⟩, hx⟩,
         ⟨⟨fun v ↦ h (Quotient.mk _ (.inr v)), fun hab ↦
            h.map_adj ⟨_, _, rfl, rfl, .inr ⟨_, _, rfl, rfl, hab⟩⟩⟩,
          fun i ↦ (congrArg h (Quotient.sound
            (Relation.EqvGen.rel _ _ ⟨i, rfl, rfl⟩))).symm.trans (hx i)⟩)
      invFun := fun ⟨⟨h₁, hx₁⟩, ⟨h₂, hx₂⟩⟩ ↦
        have hinv : ∀ a b : F₁.Vertex ⊕ F₂.Vertex,
            (glueSetoid F₁ F₂).r a b → Sum.elim h₁ h₂ a = Sum.elim h₁ h₂ b := fun a b hab ↦ by
          change Relation.EqvGen _ a b at hab; induction hab with
          | rel _ _ r => rcases r with ⟨i, rfl, rfl⟩; exact (hx₁ i).trans (hx₂ i).symm
          | refl _ => rfl | symm _ _ _ ih => exact ih.symm
          | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
        ⟨⟨Quotient.lift (Sum.elim h₁ h₂) hinv, by
            rintro ⟨a⟩ ⟨b⟩ ⟨_, _, ha, hb, huv⟩; change G.Adj (Sum.elim h₁ h₂ a) (Sum.elim h₁ h₂ b)
            rw [hinv _ _ (Quotient.exact ha).symm, hinv _ _ (Quotient.exact hb).symm]
            rcases huv with ⟨_, _, rfl, rfl, h1⟩ | ⟨_, _, rfl, rfl, h2⟩
            exacts [h₁.map_adj h1, h₂.map_adj h2]⟩, hx₁⟩
      left_inv := fun ⟨_, _⟩ ↦ by ext ⟨a⟩; cases a <;> rfl
      right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl }
  rw [Nat.card_congr e, Nat.card_prod]; push_cast; rfl

private def relabelTW {t : ℕ} (σ : Equiv.Perm (Fin t)) (F : LabelledTWGraph t) :
    LabelledTWGraph t where
  Vertex := F.Vertex; finite := F.finite; graph := F.graph; label i := F.label (σ.symm i)
  twRoot := let ⟨n, T, X, r, hTD, hR⟩ := F.twRoot
    ⟨n, T, X, r, hTD, fun _ ⟨i, hi⟩ ↦ hR ⟨σ.symm i, hi⟩⟩

private lemma homVec_relabelTW {t : ℕ} {V : Type*} (σ : Equiv.Perm (Fin t))
    (F : LabelledTWGraph t) (G : SimpleGraph V) (x : Fin t → V) :
    homVec (relabelTW σ F) G x = homVec F G (x ∘ σ) := by
  refine congrArg Nat.cast (Nat.card_congr (Equiv.subtypeEquivRight fun h ↦ ⟨fun hh i ↦ ?_,
    fun hh i ↦ ?_⟩))
  · have h' := hh (σ i); dsimp only [relabelTW] at h'; rwa [Equiv.symm_apply_apply] at h'
  · have h' := hh (σ.symm i); dsimp only [relabelTW]
    change h (F.label (σ.symm i)) = x i; rwa [Function.comp_apply, Equiv.apply_symm_apply] at h'

private def forgetReintroduceGraph {t : ℕ} (F : LabelledTWGraph t) :
    LoopGraph (F.Vertex ⊕ Unit) where
  adj a b := ∃ u v : F.Vertex, a = .inl u ∧ b = .inl v ∧ F.graph.adj u v
  symm := by rintro _ _ ⟨u, v, rfl, rfl, hadj⟩; exact ⟨v, u, rfl, rfl, F.graph.symm hadj⟩

private noncomputable def forgetReintroduceTW {t : ℕ} (F : LabelledTWGraph t) (i : Fin t) :
    LabelledTWGraph t where
  Vertex := F.Vertex ⊕ Unit; finite := have := F.finite; inferInstance
  graph := forgetReintroduceGraph F; label j := if j = i then .inr () else .inl (F.label j)
  twRoot := by
    classical
    have := F.finite; obtain ⟨n, T, X, r, ⟨hTD, hbags⟩, hR⟩ := F.twRoot
    let T' := attachTree T (⊥ : SimpleGraph Unit) r ()
    let rootBag : Set (F.Vertex ⊕ Unit) :=
      insert (.inr ()) (Sum.inl '' (F.label '' {j : Fin t | j ≠ i}))
    let X' : Fin n ⊕ Unit → Set (F.Vertex ⊕ Unit) :=
      Sum.elim (fun q ↦ Sum.inl '' X q) (fun _ ↦ rootBag)
    have hTD' : (forgetReintroduceGraph F).toSimpleGraph.IsTreeDecomposition T' X' := by
      refine ⟨isTree_attachTree hTD.isTree IsTree.of_subsingleton r (), ?_, ?_, ?_⟩
      · ext (u | ⟨⟩) <;> simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
        · obtain ⟨q, hq⟩ := hTD.exists_mem_of_vertex u; exact ⟨.inl q, u, hq, rfl⟩
        · exact ⟨.inr (), .inl rfl⟩
      · rintro _ _ ⟨hne, u, v, rfl, rfl, hadj⟩
        obtain ⟨q, hu, hv⟩ := hTD.exists_bag_of_adj ⟨fun h ↦ hne (congrArg Sum.inl h), hadj⟩
        exact ⟨.inl q, ⟨u, hu, rfl⟩, ⟨v, hv, rfl⟩⟩
      · intro x; rw [preconnected_induce_attachTree_iff]; rcases x with u | ⟨⟩
        · refine ⟨?_, Preconnected.of_subsingleton, fun _ ⟨⟨⟩, hmem⟩ ↦ ?_⟩
          · have hset : (Sum.inl ⁻¹' {s | Sum.inl u ∈ X' s}) = {q | u ∈ X q} := by ext q; simp [X']
            rw [hset]; exact hTD.preconnected_fiber u
          · rcases hmem with h | ⟨_, ⟨j, hj, rfl⟩, heq⟩
            · cases h
            · exact ⟨⟨u, hR (by cases heq; exact ⟨j, rfl⟩), rfl⟩,
                Set.mem_insert_of_mem _ ⟨F.label j, ⟨j, hj, rfl⟩, heq⟩⟩
        · refine ⟨fun ⟨_, h⟩ ↦ ?_, Preconnected.of_subsingleton, fun ⟨_, h⟩ ↦ ?_⟩ <;>
            rcases h with ⟨_, _, h'⟩ <;> cases h'
    have hbags' : ∀ s : Fin n ⊕ Unit, (X' s).Finite ∧ (X' s).ncard ≤ (t - 1) + 1 := by
      rintro (q | ⟨⟩)
      · exact ⟨(hbags q).1.image Sum.inl,
          (Set.ncard_image_of_injective _ Sum.inl_injective).trans_le (hbags q).2⟩
      · have hS_eq : F.label '' {j : Fin t | j ≠ i} =
            ((Finset.univ.erase i).image F.label : Set F.Vertex) := by ext v; simp [eq_comm]
        refine ⟨Set.toFinite _, (Set.ncard_insert_le _ _).trans (Nat.add_le_add_right ?_ 1)⟩
        refine (Set.ncard_image_le (Set.toFinite _)).trans ?_; rw [hS_eq, Set.ncard_coe_finset]
        exact Finset.card_image_le.trans (by
          rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin])
    let eFin1 : Fin 1 ≃ Unit :=
      ⟨fun _ ↦ (), fun _ ↦ 0, fun x ↦ Subsingleton.elim 0 x, fun _ ↦ rfl⟩
    let e : Fin (n + 1) ≃ Fin n ⊕ Unit :=
      finSumFinEquiv.symm.trans (Equiv.sumCongr (Equiv.refl _) eFin1)
    refine ⟨n + 1, T'.comap e, X' ∘ e, e.symm (.inr ()),
      ⟨hTD'.comap_treeIso ⟨e, Iff.rfl⟩, fun s ↦ hbags' (e s)⟩, ?_⟩
    rintro _ ⟨j, rfl⟩; simp only [Function.comp_apply, Equiv.apply_symm_apply]
    by_cases hj : j = i
    · simp only [hj, ↓reduceIte, X', Sum.elim_inr, rootBag, Set.mem_insert_iff, true_or]
    · simp only [hj, ↓reduceIte, X', Sum.elim_inr]
      exact Set.mem_insert_of_mem _ ⟨F.label j, ⟨j, hj, rfl⟩, rfl⟩

private lemma homVec_forgetReintroduceTW {t : ℕ} {V : Type*} [Fintype V]
    (F : LabelledTWGraph t) (i : Fin t) (G : SimpleGraph V) (x : Fin t → V) :
    homVec (forgetReintroduceTW F i) G x = ∑ v : V, homVec F G (Function.update x i v) := by
  classical
  have := F.finite; let _ : Fintype F.Vertex := Fintype.ofFinite F.Vertex
  have : Finite (F.graph.Hom G) := Finite.of_injective _ DFunLike.coe_injective
  simp only [homVec]
  let S (v : V) := {h₀ : F.graph.Hom G // ∀ j, h₀ (F.label j) = Function.update x i v j}
  let e : {h : (forgetReintroduceTW F i).graph.Hom G //
      ∀ j, h ((forgetReintroduceTW F i).label j) = x j} ≃ Σ v : V, S v :=
    { toFun := fun ⟨h, hh⟩ ↦ ⟨h (.inl (F.label i)),
        ⟨⟨fun u ↦ h (.inl u), fun hadj ↦ h.map_adj ⟨_, _, rfl, rfl, hadj⟩⟩, fun j ↦ by
          by_cases hj : j = i
          · subst hj; simp
          · have hhj := hh j; dsimp only [forgetReintroduceTW] at hhj
            rw [ite_eq_right hj] at hhj; rw [Function.update_of_ne hj]; exact hhj⟩⟩
      invFun := fun ⟨_, ⟨h₀, hh₀⟩⟩ ↦
        ⟨⟨fun a ↦ match a with | .inl u => h₀ u | .inr () => x i,
          fun {a b} hab ↦ by rcases hab with ⟨u, w, rfl, rfl, hadj⟩; exact h₀.map_adj hadj⟩,
         fun j ↦ by
           dsimp only [forgetReintroduceTW]; by_cases hj : j = i
           · subst hj; rw [ite_eq_left rfl]; rfl
           · rw [ite_eq_right hj]; exact (hh₀ j).trans (Function.update_of_ne hj _ x)⟩
      left_inv := fun ⟨_, hh⟩ ↦ Subtype.ext (by
        ext (u | ⟨⟩); · rfl
        · have hhi := hh i; dsimp only [forgetReintroduceTW] at hhi
          rw [ite_eq_left rfl] at hhi; exact hhi.symm)
      right_inv := fun ⟨v, ⟨h₀, hh₀⟩⟩ ↦ by
        have hv : h₀ (F.label i) = v := by simpa using hh₀ i
        subst hv; exact Sigma.ext rfl (heq_of_eq (Subtype.ext (by ext u; rfl))) }
  let _ : ∀ v : V, Fintype (S v) := fun v ↦ Fintype.ofFinite (S v)
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_sigma, Nat.cast_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ congrArg Nat.cast Nat.card_eq_fintype_card.symm

private lemma one_mem_twSpan {t : ℕ} (ht : 1 ≤ t) {V W : Type*}
    (G : SimpleGraph V) (H : SimpleGraph W) :
    (1 : (Fin t → V) ⊕ (Fin t → W) → ℝ) ∈ twSpan t G H :=
  have h1 : (1 : (Fin t → V) ⊕ (Fin t → W) → ℝ) = homVecSum (constTW t ht) G H := by
    ext (x | y) <;> simp [homVecSum, homVec_constTW]
  h1 ▸ Submodule.subset_span ⟨constTW t ht, rfl⟩

private lemma mul_mem_twSpan {t : ℕ} {V W : Type*}
    (G : SimpleGraph V) (H : SimpleGraph W) {f₁ f₂ : (Fin t → V) ⊕ (Fin t → W) → ℝ}
    (h₁ : f₁ ∈ twSpan t G H) (h₂ : f₂ ∈ twSpan t G H) : f₁ * f₂ ∈ twSpan t G H := by
  induction h₁ using Submodule.span_induction with
  | mem _ hx =>
    obtain ⟨F₁, rfl⟩ := hx; induction h₂ using Submodule.span_induction with
    | mem _ hy =>
      obtain ⟨F₂, rfl⟩ := hy
      have hprod : homVecSum F₁ G H * homVecSum F₂ G H = homVecSum (glueTW F₁ F₂) G H := by
        ext (x | y) <;> simp [homVecSum, homVec_glueTW]
      exact hprod ▸ Submodule.subset_span ⟨glueTW F₁ F₂, rfl⟩
    | zero => simp | add _ _ _ _ ih₁ ih₂ => simpa [mul_add] using Submodule.add_mem _ ih₁ ih₂
    | smul c _ _ ih => simpa [mul_smul_comm] using Submodule.smul_mem _ c ih
  | zero => simp | add _ _ _ _ ih₁ ih₂ => simpa [add_mul] using Submodule.add_mem _ ih₁ ih₂
  | smul c _ _ ih => simpa [smul_mul_assoc] using Submodule.smul_mem _ c ih

private lemma prod_mem_twSpan {t : ℕ} (ht : 1 ≤ t) {V W ι : Type*}
    (G : SimpleGraph V) (H : SimpleGraph W) (s : Finset ι)
    (f : ι → (Fin t → V) ⊕ (Fin t → W) → ℝ) (hf : ∀ a ∈ s, f a ∈ twSpan t G H) :
    (∏ a ∈ s, f a) ∈ twSpan t G H := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using one_mem_twSpan ht G H
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact mul_mem_twSpan G H (hf a (Finset.mem_insert_self a s))
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

private def permVec {t : ℕ} {V W : Type*} (σ : Equiv.Perm (Fin t)) :
    ((Fin t → V) ⊕ (Fin t → W) → ℝ) →ₗ[ℝ] ((Fin t → V) ⊕ (Fin t → W) → ℝ) where
  toFun f := f ∘ Sum.map (· ∘ σ) (· ∘ σ); map_add' _ _ := rfl; map_smul' _ _ := rfl

private lemma permVec_mem_twSpan {t : ℕ} {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W)
    (σ : Equiv.Perm (Fin t)) {f : (Fin t → V) ⊕ (Fin t → W) → ℝ} (hf : f ∈ twSpan t G H) :
    permVec σ f ∈ twSpan t G H := by
  induction hf using Submodule.span_induction with
  | mem _ hx =>
    obtain ⟨F, rfl⟩ := hx
    exact (by ext (x | y) <;> simp [permVec, homVecSum, homVec_relabelTW] :
      permVec σ (homVecSum F G H) = homVecSum (relabelTW σ F) G H) ▸
      Submodule.subset_span ⟨relabelTW σ F, rfl⟩
  | zero => simp | add _ _ _ _ ih₁ ih₂ => rw [map_add]; exact Submodule.add_mem _ ih₁ ih₂
  | smul c _ _ ih => rw [map_smul]; exact Submodule.smul_mem _ c ih

private def projVec {t : ℕ} {V W : Type*} [Fintype V] [Fintype W] (i : Fin t) :
    ((Fin t → V) ⊕ (Fin t → W) → ℝ) →ₗ[ℝ] ((Fin t → V) ⊕ (Fin t → W) → ℝ) where
  toFun f := Sum.elim (fun x ↦ ∑ v : V, f (.inl (Function.update x i v)))
    (fun y ↦ ∑ w : W, f (.inr (Function.update y i w)))
  map_add' f g := by ext (x | y) <;> simp [Finset.sum_add_distrib]
  map_smul' c f := by ext (x | y) <;> simp [Finset.mul_sum]

private lemma projVec_mem_twSpan {t : ℕ} {V W : Type*} [Fintype V] [Fintype W]
    (G : SimpleGraph V) (H : SimpleGraph W) (i : Fin t) {f : (Fin t → V) ⊕ (Fin t → W) → ℝ}
    (hf : f ∈ twSpan t G H) : projVec i f ∈ twSpan t G H := by
  induction hf using Submodule.span_induction with
  | mem _ hx =>
    obtain ⟨F, rfl⟩ := hx
    exact (by ext (x | y) <;> simp [projVec, homVecSum, homVec_forgetReintroduceTW] :
      projVec i (homVecSum F G H) = homVecSum (forgetReintroduceTW F i) G H) ▸
      Submodule.subset_span ⟨forgetReintroduceTW F i, rfl⟩
  | zero => simp | add _ _ _ _ ih₁ ih₂ => rw [map_add]; exact Submodule.add_mem _ ih₁ ih₂
  | smul c _ _ ih => rw [map_smul]; exact Submodule.smul_mem _ c ih

private noncomputable def polyEvalFun {α : Type*} (P : Polynomial ℝ) (f : α → ℝ) (x : α) : ℝ :=
  P.eval (f x)

private lemma polyEvalFun_mem_twSpan {t : ℕ} (ht : 1 ≤ t) {V W : Type*}
    (G : SimpleGraph V) (H : SimpleGraph W) (P : Polynomial ℝ)
    {f : (Fin t → V) ⊕ (Fin t → W) → ℝ} (hf : f ∈ twSpan t G H) :
    polyEvalFun P f ∈ twSpan t G H := by
  induction P using Polynomial.induction_on' with
  | add P Q ihP ihQ =>
    exact (by ext x; simp [polyEvalFun] :
      polyEvalFun (P + Q) f = polyEvalFun P f + polyEvalFun Q f) ▸ Submodule.add_mem _ ihP ihQ
  | monomial n c =>
    rw [(by ext x; simp [polyEvalFun] : polyEvalFun (Polynomial.monomial n c) f = c • f ^ n)]
    refine Submodule.smul_mem _ c ?_
    induction n with
    | zero => simpa using one_mem_twSpan ht G H
    | succ n ihn => simpa [pow_succ] using mul_mem_twSpan G H ihn hf

private lemma exists_lagrange_indicator_poly (N m : ℕ) :
    ∃ P : Polynomial ℝ, ∀ a : ℕ, a ≤ N → P.eval (a : ℝ) = if a = m then 1 else 0 := by
  let nodes : Fin (N + 1) → ℝ := fun j ↦ (j.1 : ℝ)
  let vals : Fin (N + 1) → ℝ := fun j ↦ if j.1 = m then 1 else 0
  have hinj : Function.Injective nodes := fun _ _ hab ↦ Fin.ext (Nat.cast_injective (R := ℝ) hab)
  refine ⟨Lagrange.interpolate Finset.univ nodes vals, fun a ha ↦ ?_⟩
  simpa [nodes, vals] using Lagrange.eval_interpolate_at_node vals hinj.injOn
    (Finset.mem_univ (⟨a, Nat.lt_succ_of_le ha⟩ : Fin (N + 1)))

private lemma relMat_apply_eq {m : ℕ} {V' : Type*} [DecidableEq V']
    (G' : SimpleGraph V') [DecidableRel G'.Adj] (v : Fin m → V') (a b : Fin m) :
    relMat G' v a b = (decide (v a = v b), decide (G'.Adj (v a) (v b))) := rfl

private lemma wlStepItem_apply_eq {V' : Type*} [DecidableEq V'] (G' : SimpleGraph V')
    [DecidableRel G'.Adj] (k r : ℕ) (wl : (Fin k → V') → WLColor k r) (v : Fin k → V') (w : V') :
    wlStepItem G' k r wl v w =
      (relMat G' (Fin.snoc v w), fun j ↦ wl (Function.update v j w)) := rfl

private noncomputable def relMatInd {k : ℕ} {V W : Type*}
    (G : SimpleGraph V) (H : SimpleGraph W) {m : ℕ} (hm : m ≤ k + 1)
    (M : Matrix (Fin m) (Fin m) (Bool × Bool)) :
    (Fin (k + 1) → V) ⊕ (Fin (k + 1) → W) → ℝ :=
  ∏ a : Fin m, ∏ b : Fin m,
    (let p : Fin (k + 1) := ⟨a.1, lt_of_lt_of_le a.isLt hm⟩
     let q : Fin (k + 1) := ⟨b.1, lt_of_lt_of_le b.isLt hm⟩
     let eqA := homVecSum (eqTW (k + 1) (Nat.succ_pos k) p q) G H
     let adjA := homVecSum (adjTW (k + 1) (Nat.succ_pos k) p q) G H
     (if (M a b).1 then eqA else 1 - eqA) * (if (M a b).2 then adjA else 1 - adjA))

private lemma relMatInd_inl {k : ℕ} {V W : Type*} [DecidableEq V]
    (G : SimpleGraph V) (H : SimpleGraph W) [DecidableRel G.Adj] {m : ℕ} (hm : m ≤ k + 1)
    (M : Matrix (Fin m) (Fin m) (Bool × Bool)) (g : Fin (k + 1) → V) :
    relMatInd G H hm M (.inl g) =
      if relMat G (fun a : Fin m ↦ g ⟨a.1, lt_of_lt_of_le a.isLt hm⟩) = M then 1 else 0 := by
  classical
  have hfactor (a b : Fin m) :
      (let p : Fin (k + 1) := ⟨a.1, lt_of_lt_of_le a.isLt hm⟩
       let q : Fin (k + 1) := ⟨b.1, lt_of_lt_of_le b.isLt hm⟩
       let eqA := homVecSum (eqTW (k + 1) (Nat.succ_pos k) p q) G H
       let adjA := homVecSum (adjTW (k + 1) (Nat.succ_pos k) p q) G H
       ((if (M a b).1 then eqA else 1 - eqA) * (if (M a b).2 then adjA else 1 - adjA)) (.inl g)) =
      if relMat G (fun x : Fin m ↦ g ⟨x.1, lt_of_lt_of_le x.isLt hm⟩) a b = M a b
      then (1 : ℝ) else 0 := by
    dsimp only; cases h1 : (M a b).1 <;> cases h2 : (M a b).2 <;>
      by_cases he : g ⟨a.1, lt_of_lt_of_le a.isLt hm⟩ = g ⟨b.1, lt_of_lt_of_le b.isLt hm⟩ <;>
      by_cases ha : G.Adj (g ⟨a.1, lt_of_lt_of_le a.isLt hm⟩)
        (g ⟨b.1, lt_of_lt_of_le b.isLt hm⟩) <;>
      simp [h1, h2, he, ha, Prod.ext_iff, homVecSum, homVec_eqTW, homVec_adjTW, relMat_apply_eq]
  simp only [relMatInd, Finset.prod_apply]
  rw [Finset.prod_congr rfl fun a _ ↦ Finset.prod_congr rfl fun b _ ↦ hfactor a b]
  by_cases hmat : relMat G (fun a : Fin m ↦ g ⟨a.1, lt_of_lt_of_le a.isLt hm⟩) = M
  · simp [hmat]
  · simp only [hmat, ↓reduceIte]
    have ⟨a₀, b₀, hab₀⟩ : ∃ a b : Fin m,
        relMat G (fun x : Fin m ↦ g ⟨x.1, lt_of_lt_of_le x.isLt hm⟩) a b ≠ M a b := by
      by_contra hno; push Not at hno; exact hmat (Matrix.ext fun a b ↦ hno a b)
    exact Finset.prod_eq_zero (Finset.mem_univ a₀)
      (Finset.prod_eq_zero (Finset.mem_univ b₀) (by simp [hab₀]))

private lemma relMatInd_inr {k : ℕ} {V W : Type*} [DecidableEq W]
    (G : SimpleGraph V) (H : SimpleGraph W) [DecidableRel H.Adj] {m : ℕ} (hm : m ≤ k + 1)
    (M : Matrix (Fin m) (Fin m) (Bool × Bool)) (h : Fin (k + 1) → W) :
    relMatInd G H hm M (.inr h) =
      if relMat H (fun a : Fin m ↦ h ⟨a.1, lt_of_lt_of_le a.isLt hm⟩) = M then 1 else 0 := by
  rw [← relMatInd_inl H G hm M h]; simp only [relMatInd, Finset.prod_apply, Pi.mul_apply]
  exact Finset.prod_congr rfl fun _ _ ↦ Finset.prod_congr rfl fun _ _ ↦ by
    split_ifs <;> simp [homVecSum]

private lemma relMatInd_mem_twSpan {k : ℕ} {V W : Type*}
    (G : SimpleGraph V) (H : SimpleGraph W) {m : ℕ} (hm : m ≤ k + 1)
    (M : Matrix (Fin m) (Fin m) (Bool × Bool)) :
    relMatInd G H hm M ∈ twSpan (k + 1) G H := by
  refine prod_mem_twSpan (Nat.succ_pos k) G H Finset.univ _ fun a _ ↦
    prod_mem_twSpan (Nat.succ_pos k) G H Finset.univ _ fun b _ ↦ ?_
  let p : Fin (k + 1) := ⟨a.1, lt_of_lt_of_le a.isLt hm⟩
  let q : Fin (k + 1) := ⟨b.1, lt_of_lt_of_le b.isLt hm⟩
  have heqA : homVecSum (eqTW (k + 1) (Nat.succ_pos k) p q) G H ∈ twSpan (k + 1) G H :=
    Submodule.subset_span ⟨_, rfl⟩
  have hadjA : homVecSum (adjTW (k + 1) (Nat.succ_pos k) p q) G H ∈ twSpan (k + 1) G H :=
    Submodule.subset_span ⟨_, rfl⟩
  refine mul_mem_twSpan G H ?_ ?_ <;> split_ifs
  exacts [heqA, Submodule.sub_mem _ (one_mem_twSpan (Nat.succ_pos k) G H) heqA,
    hadjA, Submodule.sub_mem _ (one_mem_twSpan (Nat.succ_pos k) G H) hadjA]

private noncomputable def wlIndOne {V' : Type*} [Fintype V'] [DecidableEq V']
    (G' : SimpleGraph V') [DecidableRel G'.Adj] (k r : ℕ) (c : WLColor k r)
    (g : Fin (k + 1) → V') : ℝ :=
  @ite ℝ (wlColor G' k r (Fin.init g) = c) (Classical.propDecidable _) 1 0

private noncomputable def wlInd {V W : Type*} [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W] (G : SimpleGraph V) (H : SimpleGraph W)
    [DecidableRel G.Adj] [DecidableRel H.Adj] (k r : ℕ) (c : WLColor k r) :
    (Fin (k + 1) → V) ⊕ (Fin (k + 1) → W) → ℝ :=
  Sum.elim (wlIndOne G k r c) (wlIndOne H k r c)

private noncomputable def wlStepTuple {V' : Type*} [Fintype V'] [DecidableEq V']
    (G' : SimpleGraph V') [DecidableRel G'.Adj] (k r : ℕ) (x : Fin (k + 1) → V') :
    Matrix (Fin (k + 1)) (Fin (k + 1)) (Bool × Bool) × (Fin k → WLColor k r) :=
  (relMat G' x, fun j ↦ wlColor G' k r (Function.update (Fin.init x) j (x (Fin.last k))))

private lemma wlStepTuple_update_last {V' : Type*} [Fintype V'] [DecidableEq V']
    (G' : SimpleGraph V') [DecidableRel G'.Adj] (k r : ℕ) (g : Fin (k + 1) → V') (v : V') :
    wlStepTuple G' k r (Function.update g (Fin.last k) v) =
      wlStepItem G' k r (wlColor G' k r) (Fin.init g) v := by
  have hsnoc : Function.update g (Fin.last k) v = Fin.snoc (Fin.init g) v := by
    funext j; induction j using Fin.lastCases with | last => simp | cast _ => simp [Fin.init]
  rw [wlStepTuple, wlStepItem_apply_eq, hsnoc, Fin.init_snoc, Fin.snoc_last]

private lemma itemIndOne_eq {V' : Type*} [Fintype V'] [DecidableEq V']
    (G' : SimpleGraph V') [DecidableRel G'.Adj] (k r : ℕ) [DecidableEq (WLColor k r)]
    (item : Matrix (Fin (k + 1)) (Fin (k + 1)) (Bool × Bool) × (Fin k → WLColor k r))
    (x : Fin (k + 1) → V') :
    (if relMat G' x = item.1 then (1 : ℝ) else 0) *
      ∏ j : Fin k, wlIndOne G' k r (item.2 j) (x ∘ Equiv.swap j.castSucc (Fin.last k)) =
      if wlStepTuple G' k r x = item then 1 else 0 := by
  simp only [wlIndOne, fin_init_comp_swap]
  by_cases hs : wlStepTuple G' k r x = item
  · have h1 : relMat G' x = item.1 := congrArg Prod.fst hs
    rw [ite_eq_left hs, ite_eq_left h1, one_mul]
    exact Finset.prod_eq_one fun j _ ↦ ite_eq_left (congrFun (congrArg Prod.snd hs) j)
  · rw [ite_eq_right hs]; by_cases h1 : relMat G' x = item.1
    · have hex : ∃ j : Fin k, wlColor G' k r
          (Function.update (Fin.init x) j (x (Fin.last k))) ≠ item.2 j := by
        by_contra hno; push Not at hno; exact hs (Prod.ext h1 (funext hno))
      rcases hex with ⟨j₀, hj₀⟩
      rw [Finset.prod_eq_zero (Finset.mem_univ j₀) (ite_eq_right hj₀), mul_zero]
    · rw [ite_eq_right h1, zero_mul]

private lemma fullExprOne_eq {V' : Type*} [Fintype V'] [DecidableEq V']
    (G' : SimpleGraph V') [DecidableRel G'.Adj] (k r : ℕ) [DecidableEq (WLColor k r)]
    (c₀ : WLColor k r)
    (bag : Multiset (Matrix (Fin (k + 1)) (Fin (k + 1)) (Bool × Bool) × (Fin k → WLColor k r)))
    (items : Finset (Matrix (Fin (k + 1)) (Fin (k + 1)) (Bool × Bool) × (Fin k → WLColor k r)))
    (hbag_sub : ∀ item ∈ bag, item ∈ items)
    (himg_sub : ∀ g : Fin (k + 1) → V', wlStepTuple G' k r g ∈ items)
    (Pitem : Matrix (Fin (k + 1)) (Fin (k + 1)) (Bool × Bool) × (Fin k → WLColor k r) →
      Polynomial ℝ) (N : ℕ) (hcard : Fintype.card V' ≤ N)
    (hP : ∀ item, ∀ a ≤ N, (Pitem item).eval (a : ℝ) = if a = bag.count item then 1 else 0)
    (g : Fin (k + 1) → V') :
    wlIndOne G' k r c₀ g * ∏ item ∈ items, (Pitem item).eval
        (∑ v : V', if wlStepTuple G' k r (Function.update g (Fin.last k) v) = item
          then (1 : ℝ) else 0) = wlIndOne G' k (r + 1) (c₀, bag) g := by
  have hsum_eq (item) : (∑ v : V', if wlStepTuple G' k r (Function.update g (Fin.last k) v) = item
      then (1 : ℝ) else 0) = (((wlColor G' k (r + 1) (Fin.init g)).2.count item : ℕ) : ℝ) := by
    simp only [wlStepTuple_update_last, wlColor_succ, count_map_univ, Finset.card_filter]
    push_cast; rfl
  have hcnt_le (item) : (wlColor G' k (r + 1) (Fin.init g)).2.count item ≤ N := by
    rw [wlColor_succ, count_map_univ]
    exact ((Finset.card_filter_le _ _).trans_eq Finset.card_univ).trans hcard
  simp_rw [hsum_eq, fun item ↦ hP item _ (hcnt_le item)]
  have hbag_iff : (wlColor G' k (r + 1) (Fin.init g)).2 = bag ↔
      ∀ item ∈ items, (wlColor G' k (r + 1) (Fin.init g)).2.count item = bag.count item := by
    refine ⟨fun heq item _ ↦ heq ▸ rfl, fun hall ↦ Multiset.ext.mpr fun item ↦ ?_⟩
    by_cases hit : item ∈ items
    · exact hall item hit
    · have h2 : item ∉ (wlColor G' k (r + 1) (Fin.init g)).2 := fun hm ↦ by
        rw [wlColor_succ] at hm; rcases Multiset.mem_map.mp hm with ⟨v, _, rfl⟩
        rw [← wlStepTuple_update_last] at hit; exact hit (himg_sub _)
      rw [Multiset.count_eq_zero.mpr fun hb ↦ hit (hbag_sub item hb), Multiset.count_eq_zero.mpr h2]
  simp only [wlIndOne]; by_cases hc : wlColor G' k (r + 1) (Fin.init g) = (c₀, bag)
  · have hc1 : wlColor G' k r (Fin.init g) = c₀ := congrArg Prod.fst hc
    rw [ite_eq_left hc, ite_eq_left hc1, one_mul]
    exact Finset.prod_eq_one fun item hit ↦ ite_eq_left (hbag_iff.mp (congrArg Prod.snd hc) _ hit)
  · rw [ite_eq_right hc]; by_cases hc1 : wlColor G' k r (Fin.init g) = c₀
    · have hne2 : (wlColor G' k (r + 1) (Fin.init g)).2 ≠ bag := fun heq ↦ hc (Prod.ext hc1 heq)
      have hex : ∃ item ∈ items,
          (wlColor G' k (r + 1) (Fin.init g)).2.count item ≠ bag.count item := by
        by_contra hno; push Not at hno; exact hne2 (hbag_iff.mpr hno)
      rcases hex with ⟨item₀, hit₀, hne⟩
      rw [Finset.prod_eq_zero hit₀ (ite_eq_right hne), mul_zero]
    · rw [ite_eq_right hc1, zero_mul]

private lemma wlInd_mem_twSpan {k : ℕ} {V W : Type*} [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W] (G : SimpleGraph V) (H : SimpleGraph W)
    [DecidableRel G.Adj] [DecidableRel H.Adj] (hcard : Fintype.card V = Fintype.card W) :
    ∀ r : ℕ, ∀ c : WLColor k r, wlInd G H k r c ∈ twSpan (k + 1) G H := by
  intro r; induction r with
  | zero =>
    intro c; let c' : Matrix (Fin k) (Fin k) (Bool × Bool) := c
    have heq : wlInd G H k 0 c = relMatInd G H (Nat.le_succ k) c' := by
      ext (g | h)
      · rw [wlInd, Sum.elim_inl, relMatInd_inl]; dsimp only [wlIndOne]
        split_ifs <;> first | rfl | contradiction
      · rw [wlInd, Sum.elim_inr, relMatInd_inr]; dsimp only [wlIndOne]
        split_ifs <;> first | rfl | contradiction
    exact heq ▸ relMatInd_mem_twSpan G H (Nat.le_succ k) c'
  | succ r ih =>
    classical
    intro ⟨c₀, bag⟩; let _ : DecidableEq (WLColor k r) := Classical.decEq (WLColor k r)
    let ι := Matrix (Fin (k + 1)) (Fin (k + 1)) (Bool × Bool) × (Fin k → WLColor k r)
    let items : Finset ι := bag.toFinset ∪ Finset.univ.image (wlStepTuple G k r) ∪
      Finset.univ.image (wlStepTuple H k r)
    let itemInd (item : ι) : (Fin (k + 1) → V) ⊕ (Fin (k + 1) → W) → ℝ :=
      relMatInd G H le_rfl item.1 *
        ∏ j : Fin k, permVec (Equiv.swap j.castSucc (Fin.last k)) (wlInd G H k r (item.2 j))
    have hitemInd_mem (item : ι) : itemInd item ∈ twSpan (k + 1) G H :=
      mul_mem_twSpan G H (relMatInd_mem_twSpan G H le_rfl item.1)
        (prod_mem_twSpan (Nat.succ_pos k) G H Finset.univ _ fun j _ ↦
          permVec_mem_twSpan G H _ (ih (item.2 j)))
    have hitemInd_inl (item : ι) (x : Fin (k + 1) → V) :
        itemInd item (.inl x) = if wlStepTuple G k r x = item then 1 else 0 := by
      simpa [itemInd, permVec, wlInd, relMatInd_inl] using itemIndOne_eq G k r item x
    have hitemInd_inr (item : ι) (y : Fin (k + 1) → W) :
        itemInd item (.inr y) = if wlStepTuple H k r y = item then 1 else 0 := by
      simpa [itemInd, permVec, wlInd, relMatInd_inr] using itemIndOne_eq H k r item y
    have hP : ∀ item : ι, ∃ P : Polynomial ℝ, ∀ a : ℕ, a ≤ Fintype.card V →
        P.eval (a : ℝ) = if a = bag.count item then 1 else 0 :=
      fun item ↦ exists_lagrange_indicator_poly (Fintype.card V) (bag.count item)
    let Pitem (item : ι) := (hP item).choose
    let fullExpr : (Fin (k + 1) → V) ⊕ (Fin (k + 1) → W) → ℝ :=
      wlInd G H k r c₀ *
        ∏ item ∈ items, polyEvalFun (Pitem item) (projVec (Fin.last k) (itemInd item))
    have hfull_mem : fullExpr ∈ twSpan (k + 1) G H :=
      mul_mem_twSpan G H (ih c₀) (prod_mem_twSpan (Nat.succ_pos k) G H items _ fun item _ ↦
        polyEvalFun_mem_twSpan (Nat.succ_pos k) G H (Pitem item)
          (projVec_mem_twSpan G H (Fin.last k) (hitemInd_mem item)))
    have hfull_eq : fullExpr = wlInd G H k (r + 1) (c₀, bag) := by
      ext (g | h)
      · simpa [fullExpr, wlInd, projVec, polyEvalFun, hitemInd_inl] using
          fullExprOne_eq G k r c₀ bag items (fun _ hb ↦ by simp [items, hb])
            (fun _ ↦ by simp [items]) Pitem (Fintype.card V) le_rfl
            (fun item ↦ (hP item).choose_spec) g
      · simpa [fullExpr, wlInd, projVec, polyEvalFun, hitemInd_inr] using
          fullExprOne_eq H k r c₀ bag items (fun _ hb ↦ by simp [items, hb])
            (fun _ ↦ by simp [items]) Pitem (Fintype.card V) hcard.ge
            (fun item ↦ (hP item).choose_spec) h
    exact hfull_eq ▸ hfull_mem

private lemma card_hom_K1 {V' : Type*} (G' : SimpleGraph V') :
    Nat.card ((completeGraph (Fin 1)) →g G') = Nat.card V' :=
  Nat.card_congr
    { toFun := fun f ↦ f 0
      invFun := fun v ↦ ⟨fun _ ↦ v, fun {a b} hab ↦ absurd (Subsingleton.elim a b) hab⟩
      left_inv := fun f ↦ by ext i; rw [Subsingleton.elim i 0]; rfl, right_inv := fun _ ↦ rfl }

private lemma card_eq_of_homIndist_treewidth {t : ℕ} {V W : Type*}
    {G : SimpleGraph V} {H : SimpleGraph W}
    (hHom : HomIndistSimple (fun F ↦ F.HasTreewidthLe (t - 1)) G H) :
    Nat.card V = Nat.card W := by
  have hcard := hHom (completeGraph (Fin 1))
    ((completeGraph (Fin 1)).hasTreewidthLe_natCard_sub_one.mono (by simp))
  rwa [card_hom_K1, card_hom_K1] at hcard

private lemma sum_wlIndOne {V' : Type*} [Fintype V'] [DecidableEq V']
    (G' : SimpleGraph V') [DecidableRel G'.Adj] (k r : ℕ) [DecidableEq (WLColor k r)]
    (c : WLColor k r) :
    (∑ g : Fin (k + 1) → V', wlIndOne G' k r c g) = (Fintype.card V' : ℝ) *
      ((Finset.univ.filter fun g' : Fin k → V' ↦ wlColor G' k r g' = c).card : ℝ) := by
  rw [← Equiv.sum_comp (finSnocEquiv k V'), Fintype.sum_prod_type]
  simp only [wlIndOne, finSnocEquiv, Equiv.coe_fn_mk, Fin.init_snoc, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum, Finset.card_filter, Nat.cast_sum]
  congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> simp

end TreewidthToWL

section MainTheorems

/-- `thm:sa` `(2) → (3)`: $\mathsf{C}^t$-equivalence implies homomorphism indistinguishability
over finite simple graphs of treewidth at most `t - 1` for all `t ≥ 1`. -/
theorem countingEquiv_implies_homIndistSimple_treewidth {t : ℕ} (ht : 1 ≤ t)
    {V W : Type*} [Finite V] [Finite W] {G : SimpleGraph V} {H : SimpleGraph W}
    (hC : CountingEquiv t G H) :
    HomIndistSimple (fun F ↦ F.HasTreewidthLe (t - 1)) G H := by
  classical
  rw [homIndistSimple_def]; intro U _ F hF
  by_cases hU : IsEmpty U
  · exact (Nat.card_unique).trans (Nat.card_unique).symm
  · obtain ⟨u₀⟩ := not_isEmpty_iff.mp hU; by_cases hV : IsEmpty V
    · have hW : IsEmpty W :=
        not_nonempty_iff.mp fun hw ↦ (not_nonempty_iff.mpr hV) ((hC.nonempty_iff ht).mpr hw)
      exact (@Nat.card_of_isEmpty _ ⟨fun f ↦ hV.false (f u₀)⟩).trans
        (@Nat.card_of_isEmpty _ ⟨fun f ↦ hW.false (f u₀)⟩).symm
    · have hneV : Nonempty V := not_isEmpty_iff.mp hV
      have hneW : Nonempty W := (hC.nonempty_iff ht).mp hneV
      have hcard : Nat.card V = Nat.card W := by
        let _ : Fintype V := Fintype.ofFinite V; let _ : Fintype W := Fintype.ofFinite W
        simpa only [Nat.card_eq_fintype_card] using
          (countingEquiv_implies_wlEquiv ht hC).card_eq ht
      obtain ⟨n, T, X, r, hNice, hWidth⟩ := hF.exists_isNice
      let π₀ : X r ↪ Fin t := ⟨fun x ↦ absurd x.2 (by simp [hNice.bag_root_eq_empty]),
        fun x ↦ absurd x.2 (by simp [hNice.bag_root_eq_empty])⟩
      obtain ⟨φ, hφ_fv, hφ_G, hφ_H⟩ :=
        exists_countingFormula_extCount ht hcard hNice hWidth r π₀ (Nat.card (F →g G))
      have hsent : φ.IsSentence := CountingFormula.isSentence_iff.mpr <|
        Finset.eq_empty_iff_forall_notMem.mpr fun i hi ↦ by
          obtain ⟨x, _⟩ := hφ_fv i hi; simpa [hNice.bag_root_eq_empty] using x.2
      obtain ⟨b, hb⟩ := (hC φ hsent).mp ⟨fun _ ↦ hneV.some, (hφ_G _).mpr
        (extCount_root F G X hNice.isTreeDecomposition hNice.bag_root_eq_empty _)⟩
      exact ((extCount_root F H X hNice.isTreeDecomposition hNice.bag_root_eq_empty _).symm.trans
        ((hφ_H b).mp hb)).symm

/-- `thm:sa` `(3) → (4)`: homomorphism indistinguishability over finite simple graphs of
treewidth at most `t - 1` implies `(t - 1)`-WL indistinguishability for all `t ≥ 1`. -/
theorem homIndistSimple_treewidth_implies_wlEquiv {t : ℕ} (ht : 1 ≤ t)
    {V W : Type*} [Finite V] [Finite W] {G : SimpleGraph V} {H : SimpleGraph W}
    (hHom : HomIndistSimple (fun F ↦ F.HasTreewidthLe (t - 1)) G H) : WLEquiv t G H := by
  classical
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
  let _ : Fintype V := Fintype.ofFinite V; let _ : Fintype W := Fintype.ofFinite W
  let _ : DecidableEq V := Classical.decEq V; let _ : DecidableEq W := Classical.decEq W
  let _ := Classical.decRel G.Adj; let _ := Classical.decRel H.Adj
  have hcard : Fintype.card V = Fintype.card W := by
    simpa only [Nat.card_eq_fintype_card] using card_eq_of_homIndist_treewidth hHom
  intro r; rw [wlEquivAt_def]; dsimp only; rw [show (k + 1) - 1 = k by omega]
  by_cases hne : IsEmpty V
  · have hneW : IsEmpty W := Fintype.card_eq_zero_iff.mp (hcard ▸ Fintype.card_eq_zero)
    by_cases hk0 : k = 0
    · subst hk0
      rw [Finset.univ_unique (α := Fin 0 → V), Finset.univ_unique (α := Fin 0 → W)]
      have h0 : wlColor G 0 r default = wlColor H 0 r default := by
        induction r with
        | zero => exact Matrix.ext fun i _ ↦ Fin.elim0 i
        | succ _ ih => exact Prod.ext ih (by simp [wlColor_succ, Finset.univ_eq_empty])
      simp only [Finset.singleton_val, Multiset.map_singleton]
      exact congrArg (fun x ↦ ({x} : Multiset (WLColor 0 r))) h0
    · have : IsEmpty (Fin k → V) := ⟨fun g ↦ hne.false (g ⟨0, Nat.pos_of_ne_zero hk0⟩)⟩
      have : IsEmpty (Fin k → W) := ⟨fun h ↦ hneW.false (h ⟨0, Nat.pos_of_ne_zero hk0⟩)⟩
      simp [Finset.univ_eq_empty]
  · have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr (not_isEmpty_iff.mp hne)
    refine Multiset.ext.mpr fun c ↦ ?_; rw [count_map_univ, count_map_univ]
    have hsum := sum_homVecSum_eq hHom (wlInd_mem_twSpan G H hcard r c)
    simp only [wlInd, Sum.elim_inl, Sum.elim_inr, sum_wlIndOne, ← hcard] at hsum
    exact_mod_cast mul_left_cancel₀ (Nat.cast_ne_zero.mpr hpos.ne') hsum

/-- `thm:sa` `(3) → (2)`: homomorphism indistinguishability over finite simple graphs of
treewidth at most `t - 1` implies $\mathsf{C}^t$-equivalence for all `t ≥ 1`. -/
theorem homIndistSimple_treewidth_implies_countingEquiv {t : ℕ} (ht : 1 ≤ t)
    {V W : Type*} [Finite V] [Finite W] {G : SimpleGraph V} {H : SimpleGraph W}
    (hHom : HomIndistSimple (fun F ↦ F.HasTreewidthLe (t - 1)) G H) : CountingEquiv t G H :=
  wlEquiv_implies_countingEquiv ht (homIndistSimple_treewidth_implies_wlEquiv ht hHom)

/-- **Dvořák's Theorem** (`thm:sa` `(2) ↔ (3)`): for all `t ≥ 1` and finite simple graphs `G` and
`H`, $\mathsf{C}^t$-equivalence coincides with homomorphism indistinguishability over graphs of
treewidth at most `t - 1`. -/
theorem countingEquiv_iff_homIndistSimple_treewidth {t : ℕ} (ht : 1 ≤ t)
    {V W : Type*} [Finite V] [Finite W] (G : SimpleGraph V) (H : SimpleGraph W) :
    CountingEquiv t G H ↔ HomIndistSimple (fun F ↦ F.HasTreewidthLe (t - 1)) G H :=
  ⟨countingEquiv_implies_homIndistSimple_treewidth ht,
   homIndistSimple_treewidth_implies_countingEquiv ht⟩

/-- `thm:sa` `(3) ↔ (4)`: homomorphism indistinguishability over graphs of treewidth at most
`t - 1` coincides with `(t - 1)`-WL indistinguishability for all `t ≥ 1`. -/
theorem homIndistSimple_treewidth_iff_wlEquiv {t : ℕ} (ht : 1 ≤ t)
    {V W : Type*} [Finite V] [Finite W] (G : SimpleGraph V) (H : SimpleGraph W) :
    HomIndistSimple (fun F ↦ F.HasTreewidthLe (t - 1)) G H ↔ WLEquiv t G H :=
  ⟨homIndistSimple_treewidth_implies_wlEquiv ht,
   fun hWL ↦ countingEquiv_implies_homIndistSimple_treewidth ht
     (wlEquiv_implies_countingEquiv ht hWL)⟩

/-- `thm:sa` `(1) ↔ (3)`: feasibility of the level-`t` Sherali--Adams relaxation coincides with
homomorphism indistinguishability over graphs of treewidth at most `t - 1` for all `t ≥ 1`. -/
theorem sheraliAdamsEquiv_iff_homIndistSimple_treewidth {t : ℕ} (ht : 1 ≤ t)
    {V W : Type*} [Finite V] [Finite W] (G : SimpleGraph V) (H : SimpleGraph W) :
    SheraliAdamsEquiv t G H ↔ HomIndistSimple (fun F ↦ F.HasTreewidthLe (t - 1)) G H :=
  (sheraliAdamsEquiv_iff_countingEquiv ht G H).trans
    (countingEquiv_iff_homIndistSimple_treewidth ht G H)

/-- **Theorem `thm:sa`**: for all `t ≥ 1` and finite simple graphs `G` and `H`, level-`t`
Sherali--Adams feasibility, $\mathsf{C}^t$-equivalence, homomorphism indistinguishability over
graphs of treewidth at most `t - 1`, and `(t - 1)`-WL indistinguishability are equivalent. -/
theorem sheraliAdamsEquiv_tfae {t : ℕ} (ht : 1 ≤ t) {V W : Type*} [Finite V] [Finite W]
    (G : SimpleGraph V) (H : SimpleGraph W) :
    List.TFAE [SheraliAdamsEquiv t G H, CountingEquiv t G H,
      HomIndistSimple (fun F ↦ F.HasTreewidthLe (t - 1)) G H, WLEquiv t G H] := by
  tfae_have 1 ↔ 2 := sheraliAdamsEquiv_iff_countingEquiv ht G H
  tfae_have 2 ↔ 3 := countingEquiv_iff_homIndistSimple_treewidth ht G H
  tfae_have 2 ↔ 4 := (wlEquiv_iff_countingEquiv ht G H).symm
  tfae_finish

end MainTheorems

end Papers.arxiv_2302_10538
