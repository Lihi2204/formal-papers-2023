module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Krajíček, "Extended Nullstellensatz
   proof systems", arXiv:2301.10617v3, https://arxiv.org/abs/2301.10617, DOI:
   https://doi.org/10.1090/proc/16709. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_10617.Prerequisites.Logic.ProofComplexity.ExtendedNullstellensatz
public import Mathlib.Analysis.Complex.Exponential

import Papers.arxiv_2301_10617.BinaryTreePebbling
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Full Separation for Corollary 2.6 (`|\mathcal{E}| < e^{h/p}` Necessity)

This module proves that the extra size hypothesis $|\mathcal{E}| < e^{h / p}$ in Corollary
2.6 (`ens_to_uens_simulation` in `Systems.lean`) is genuinely required not merely to
preserve the extension-polynomial count, but for **existence** of any fixed-accuracy `UENS`
refutation of degree $O(p d)$ over $\mathbb{F}_2$:

- Using the complete binary tree implication system `binF H` (`BinaryTreePebbling.lean`),
  constructs an explicit accuracy-$1$, degree-$\le 6$ `ENS` refutation (`extCard ≥ 2 ≥
  e^{1/2}`), while `uens_h1_to_ns_two_deg` and `patersonHewittDesign` rule out any `UENS`
  refutation of `binF 62` of accuracy $1$ and degree $\le (2 + 3) \cdot \mathrm{pf.degree}$
  (and in fact any constant multiple $C \cdot \mathrm{pf.degree}$).

## Main declarations

- `Papers.arxiv_2301_10617.errata_ens_to_uens_requires_card_bound`.
- `Papers.arxiv_2301_10617.errata_ens_to_uens_requires_card_bound_all_const`.

## Source correspondence

- `main.tex` (Corollary 2.6, `main.tex:358–362`):
  complements `errata_ens_to_uens_hcard_obstruction` in `Systems.lean`.

## Formalization Notes

- **Corollary 2.6** (`arXiv:2301.10617v3`, `main.tex:358–362`): fixed-accuracy
  simulation from `ENS` to `UENS` at degree $O(p d)$ fails without $|\mathcal{E}| < e^{h / p}$
  (`errata_ens_to_uens_requires_card_bound`,
  `errata_ens_to_uens_requires_card_bound_all_const`).
-/

public section

namespace Papers.arxiv_2301_10617

open ProofComplexity

section BinaryTreeENS

private def allNodes (H : ℕ) : List (BinNode H) :=
  (List.finRange (H + 1)).reverse.flatMap fun d ↦
    (List.finRange (2 ^ d.1)).map fun j ↦ (⟨d, j⟩ : BinNode H)

private lemma mem_allNodes {H : ℕ} (u : BinNode H) : u ∈ allNodes H :=
  List.mem_flatMap.mpr ⟨u.1, List.mem_reverse.mpr (List.mem_finRange u.1),
    List.mem_map.mpr ⟨u.2, List.mem_finRange u.2, rfl⟩⟩

private lemma pairwise_depth_allNodes (H : ℕ) :
    (allNodes H).Pairwise fun a b : BinNode H ↦ b.1.1 ≤ a.1.1 := by
  refine List.pairwise_flatMap.mpr ⟨fun d _ ↦ ?_, ?_⟩
  · rw [List.pairwise_map]
    exact List.pairwise_iff_getElem.mpr fun _ _ _ _ _ ↦ le_rfl
  · have hrev : (List.finRange (H + 1)).reverse.Pairwise fun d₁ d₂ : Fin (H + 1) ↦ d₂.1 ≤ d₁.1 := by
      rw [List.pairwise_reverse]
      have hmono : (List.finRange (H + 1)).Pairwise fun d₁ d₂ : Fin (H + 1) ↦ d₁.1 ≤ d₂.1 := by
        rw [List.pairwise_iff_getElem]
        intro i j hi hj hij
        simp only [List.getElem_finRange]
        exact hij.le
      exact List.Pairwise.imp (fun h ↦ h) hmono
    refine List.Pairwise.imp (fun {d₁ d₂} hle ↦ ?_) hrev
    intro a ha b hb
    obtain ⟨j₁, _, rfl⟩ := List.mem_map.mp ha
    obtain ⟨j₂, _, rfl⟩ := List.mem_map.mp hb
    exact hle

private lemma allNodes_pos_len (H : ℕ) : 0 < (allNodes H).length :=
  List.length_pos_of_mem (mem_allNodes (rootNode H))

private lemma allNodes_head_leaf {H : ℕ} :
    ((allNodes H)[0]'(allNodes_pos_len H)).1.1 = H := by
  let l₀ : BinNode H := ⟨⟨H, Nat.lt_succ_self H⟩, ⟨0, pow_pos (by decide) H⟩⟩
  obtain ⟨k, hk, hkl⟩ := List.getElem_of_mem (mem_allNodes l₀)
  have hle : l₀.1.1 ≤ ((allNodes H)[0]'(allNodes_pos_len H)).1.1 := by
    by_cases hk0 : k = 0
    · subst hk0; rw [hkl]
    · have hp := (List.pairwise_iff_getElem.mp (pairwise_depth_allNodes H)) 0 k
        (allNodes_pos_len H) hk (Nat.pos_of_ne_zero hk0)
      rwa [hkl] at hp
  have hhi : ((allNodes H)[0]'(allNodes_pos_len H)).1.1 ≤ H :=
    Nat.le_of_lt_succ ((allNodes H)[0]'(allNodes_pos_len H)).1.isLt
  have hl0 : l₀.1.1 = H := rfl
  omega

private lemma allNodes_last_root {H : ℕ} :
    (allNodes H)[(allNodes H).length - 1]'(Nat.sub_lt (allNodes_pos_len H) zero_lt_one) =
      rootNode H := by
  let K := (allNodes H).length
  have hK : 0 < K := allNodes_pos_len H
  obtain ⟨k, hk, hkr⟩ := List.getElem_of_mem (mem_allNodes (rootNode H))
  have hle : ((allNodes H)[K - 1]'(Nat.sub_lt hK zero_lt_one)).1.1 ≤ (rootNode H).1.1 := by
    by_cases hk_last : k = K - 1
    · subst hk_last; rw [hkr]
    · have hlt : k < K - 1 := by omega
      have hp := (List.pairwise_iff_getElem.mp (pairwise_depth_allNodes H)) k (K - 1) hk
        (Nat.sub_lt hK zero_lt_one) hlt
      rwa [hkr] at hp
  have hd0 : ((allNodes H)[K - 1]'(Nat.sub_lt hK zero_lt_one)).1.1 = 0 := by
    change _ ≤ (rootNode H).1.1 at hle
    rw [rootNode_def] at hle
    change _ ≤ 0 at hle
    omega
  ext
  · rw [rootNode_def]; exact hd0
  · refine Fin.heq_ext_iff (by rw [rootNode_def, hd0, pow_zero]) |>.mpr ?_
    have hpow : 2 ^ ((allNodes H)[K - 1]'(Nat.sub_lt hK zero_lt_one)).1.1 = 1 := by
      rw [hd0, pow_zero]
    have hlt2 : ((allNodes H)[K - 1]'(Nat.sub_lt hK zero_lt_one)).2.1 < 1 :=
      lt_of_lt_of_eq ((allNodes H)[K - 1]'(Nat.sub_lt hK zero_lt_one)).2.isLt hpow
    rw [rootNode_def]
    change ((allNodes H)[K - 1]'(Nat.sub_lt hK zero_lt_one)).2.1 = 0
    omega

private lemma disjPoly_h1 {p m : ℕ} {σ τ : Type*}
    (g : Fin m → MvPolynomial (σ ⊕ τ) (ZMod p)) (r : Fin 1 → Fin m → τ) :
    disjPoly g r = 1 - companionFactor g r 0 := by
  rw [disjPoly_def, Fin.prod_univ_one]

private lemma companionExtPoly_h1 {p m : ℕ} {σ τ : Type*}
    (g : Fin m → MvPolynomial (σ ⊕ τ) (ZMod p)) (r : Fin 1 → Fin m → τ) (i : Fin m) :
    companionExtPoly g r i = g i * (1 - disjPoly g r) := by
  rw [companionExtPoly_def, Fin.prod_univ_one, disjPoly_h1, companionFactor_def, sub_sub_cancel]

private lemma td_X {R : Type*} [CommRing R] {σ : Type*} (x : σ) :
    (MvPolynomial.X x : MvPolynomial σ R).totalDegree ≤ 1 := by
  rw [MvPolynomial.X]
  simpa using MvPolynomial.totalDegree_monomial_le (Finsupp.single x 1) (1 : R)

private lemma td_neg_X {R : Type*} [CommRing R] {σ : Type*} (x : σ) :
    (-(MvPolynomial.X x : MvPolynomial σ R)).totalDegree ≤ 1 := by
  rw [MvPolynomial.totalDegree_neg]
  exact td_X x

private lemma td_one_sub_X {R : Type*} [CommRing R] {σ : Type*} (x : σ) :
    ((1 : MvPolynomial σ R) - MvPolynomial.X x).totalDegree ≤ 1 :=
  (MvPolynomial.totalDegree_sub _ _).trans (max_le (by simp) (td_X x))

private lemma not_mem_vars_inr_one_sub_X_inl {σ τ : Type*} (x : σ) (r : τ) :
    Sum.inr r ∉ (1 - MvPolynomial.X (Sum.inl x) : MvPolynomial (σ ⊕ τ) (ZMod 2)).vars := by
  classical
  intro hr
  rcases Finset.mem_union.mp (MvPolynomial.vars_sub_subset (p := 1) hr) with h1 | hX
  · simp at h1
  · rw [MvPolynomial.vars_X, Finset.mem_singleton] at hX
    exact Sum.inr_ne_inl hX

private lemma mem_foldr_union_iff {α : Type*} [DecidableEq α] {x : α} {L : List (Finset α)} :
    x ∈ L.foldr (· ∪ ·) ∅ ↔ ∃ s ∈ L, x ∈ s := by
  induction L with
  | nil => simp
  | cons s ss ih =>
    simp only [List.foldr_cons, Finset.mem_union, List.mem_cons, exists_eq_or_imp, ih]

private lemma list_sum_mul {R : Type*} [Ring R] (l : List R) (a : R) :
    l.sum * a = (l.map (· * a)).sum := by
  induction l with
  | nil => simp
  | cons x xs ih => simp [add_mul, ih]

private lemma totalDegree_listSum_le {R : Type*} [CommRing R] {σ : Type*}
    {l : List (MvPolynomial σ R)} {d : ℕ}
    (h : ∀ p ∈ l, p.totalDegree ≤ d) : l.sum.totalDegree ≤ d := by
  induction l with
  | nil => simp
  | cons p ps ih =>
    rw [List.sum_cons]
    exact (MvPolynomial.totalDegree_add _ _).trans
      (max_le (h p List.mem_cons_self) (ih fun q hq ↦ h q (List.mem_cons_of_mem _ hq)))

private lemma sum_map_finRange {M : Type*} [AddCommMonoid M] (n : ℕ) (f : Fin n → M) :
    ((List.finRange n).map f).sum = ∑ j : Fin n, f j := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.finRange_succ_last, List.map_append, List.map_singleton, List.sum_append,
      List.sum_singleton, List.map_map, Fin.sum_univ_castSucc]
    exact congrArg (· + f (Fin.last n)) (ih (fun j ↦ f (Fin.castSucc j)))

private lemma levelsPolys_eq_local {p h : ℕ} {σ τ : Type*}
    (levels : List (List (ExtensionBlock p σ τ h))) :
    levelsPolys levels =
      let _ := Classical.decEq (MvPolynomial (σ ⊕ τ) (ZMod p))
      (levels.flatten.map ExtensionBlock.polys).foldr (· ∪ ·) ∅ := rfl

private noncomputable def nodeIdx {H : ℕ} (a : BinNode H) : ℕ :=
  Classical.choose (List.getElem_of_mem (mem_allNodes a))

private lemma nodeIdx_lt {H : ℕ} (a : BinNode H) : nodeIdx a < (allNodes H).length :=
  (Classical.choose_spec (List.getElem_of_mem (mem_allNodes a))).1

private lemma getElem_allNodes_nodeIdx {H : ℕ} (a : BinNode H) :
    (allNodes H)[nodeIdx a]'(nodeIdx_lt a) = a :=
  (Classical.choose_spec (List.getElem_of_mem (mem_allNodes a))).2

private lemma allNodes_getElem_congr {H i j : ℕ} (hi : i < (allNodes H).length)
    (hj : j < (allNodes H).length) (hij : i = j) :
    (allNodes H)[i]'hi = (allNodes H)[j]'hj := by
  subst hij; rfl

private lemma nodeIdx_left_lt {H m : ℕ} (hm : m + 1 < (allNodes H).length)
    (hu : ((allNodes H)[m + 1]'hm).1.1 < H) :
    nodeIdx (leftChild ((allNodes H)[m + 1]'hm) hu) < m + 1 := by
  let a := leftChild ((allNodes H)[m + 1]'hm) hu
  have hadep : a.1.1 = ((allNodes H)[m + 1]'hm).1.1 + 1 := by
    dsimp only [a]; rw [leftChild_def]
  by_contra hge
  have hle : m + 1 ≤ nodeIdx a := Nat.le_of_not_lt hge
  rcases hle.eq_or_lt with heq | hlt
  · have hnd := allNodes_getElem_congr (nodeIdx_lt a) hm heq.symm
    rw [getElem_allNodes_nodeIdx a] at hnd
    have had := congrArg (fun z : BinNode H ↦ z.1.1) hnd
    omega
  · have hp := (List.pairwise_iff_getElem.mp (pairwise_depth_allNodes H))
      (m + 1) (nodeIdx a) hm (nodeIdx_lt a) hlt
    rw [getElem_allNodes_nodeIdx a] at hp
    omega

private lemma nodeIdx_right_lt {H m : ℕ} (hm : m + 1 < (allNodes H).length)
    (hu : ((allNodes H)[m + 1]'hm).1.1 < H) :
    nodeIdx (rightChild ((allNodes H)[m + 1]'hm) hu) < m + 1 := by
  let b := rightChild ((allNodes H)[m + 1]'hm) hu
  have hbdep : b.1.1 = ((allNodes H)[m + 1]'hm).1.1 + 1 := by
    dsimp only [b]; rw [rightChild_def]
  by_contra hge
  have hle : m + 1 ≤ nodeIdx b := Nat.le_of_not_lt hge
  rcases hle.eq_or_lt with heq | hlt
  · have hnd := allNodes_getElem_congr (nodeIdx_lt b) hm heq.symm
    rw [getElem_allNodes_nodeIdx b] at hnd
    have hbd := congrArg (fun z : BinNode H ↦ z.1.1) hnd
    omega
  · have hp := (List.pairwise_iff_getElem.mp (pairwise_depth_allNodes H))
      (m + 1) (nodeIdx b) hm (nodeIdx_lt b) hlt
    rw [getElem_allNodes_nodeIdx b] at hp
    omega

private noncomputable def binBlock (H : ℕ) (k : Fin (allNodes H).length) :
    ExtensionBlock 2 (BinNode H) (Fin (allNodes H).length × Fin (allNodes H).length) 1 where
  arity := k.1 + 1
  g := fun j ↦ 1 - MvPolynomial.X (Sum.inl ((allNodes H)[j.1]'(by omega)))
  extVar := fun _ j ↦ (k, ⟨j.1, by omega⟩)
  extVar_injective := fun u₁ u₂ j₁ j₂ h ↦ by
    have hu : u₁ = u₂ := Fin.ext (by omega)
    have hj : j₁ = j₂ := Fin.ext (by simpa using congrArg Fin.val (Prod.mk.inj h).2)
    exact ⟨hu, hj⟩

private lemma binBlock_arity (H : ℕ) (k : Fin (allNodes H).length) :
    (binBlock H k).arity = k.1 + 1 := rfl

private lemma binBlock_g (H : ℕ) (k : Fin (allNodes H).length) (j : Fin (binBlock H k).arity) :
    (binBlock H k).g j =
      1 - MvPolynomial.X (Sum.inl ((allNodes H)[j.1]'(lt_of_lt_of_le
        (lt_of_lt_of_eq j.isLt (binBlock_arity H k)) (Nat.succ_le_of_lt k.isLt)))) := rfl

private lemma binBlock_extVar (H : ℕ) (k : Fin (allNodes H).length) (u : Fin 1)
    (j : Fin (k.1 + 1)) :
    (binBlock H k).extVar u j = (k, ⟨j.1, by omega⟩) := rfl

private noncomputable def binLvls (H : ℕ) :
    List (List (ExtensionBlock 2 (BinNode H)
      (Fin (allNodes H).length × Fin (allNodes H).length) 1)) :=
  [List.ofFn (binBlock H)]

private lemma binLvls_def (H : ℕ) : binLvls H = [List.ofFn (binBlock H)] := rfl

private lemma binLvls_stratified (H : ℕ) : AreLevelsStratified (binLvls H) := by
  have hblk_vars :
      ∀ {B₁ B₂ : ExtensionBlock 2 (BinNode H)
          (Fin (allNodes H).length × Fin (allNodes H).length) 1},
        B₁ = B₂ → ∀ (j : Fin B₁.arity) (r : Fin (allNodes H).length × Fin (allNodes H).length),
          Sum.inr r ∈ (B₁.g j).vars → ∃ j' : Fin B₂.arity, Sum.inr r ∈ (B₂.g j').vars := by
    rintro B₁ _ rfl j r hr; exact ⟨j, hr⟩
  refine ⟨?_, ?_⟩
  · intro t₁ ht₁ t₂ ht₂ ib₁ hib₁ ib₂ hib₂ hne
    simp only [binLvls, List.length_singleton] at ht₁ ht₂
    have ht1 : t₁ = 0 := by omega
    have ht2 : t₂ = 0 := by omega
    subst ht1; subst ht2
    have hne_ib : ib₁ ≠ ib₂ := fun heq ↦ hne (Prod.ext rfl heq)
    simp only [binLvls, List.getElem_cons_zero, List.length_ofFn] at hib₁ hib₂
    simp only [binLvls, List.getElem_cons_zero, List.getElem_ofFn, Finset.disjoint_left,
      ExtensionBlock.mem_usedExtVars_iff]
    rintro r ⟨u₁, j₁, hr₁⟩ ⟨u₂, j₂, hr₂⟩
    have heq := hr₁.trans hr₂.symm
    exact hne_ib (congrArg Fin.val (Prod.mk.inj heq).1)
  · intro t ht ib hib k_j r hr
    simp only [binLvls, List.length_singleton] at ht
    have ht0 : t = 0 := by omega
    subst ht0
    have hib' : ib < (allNodes H).length := by simpa [binLvls] using hib
    have hblk_eq : (binLvls H)[0][ib] = binBlock H ⟨ib, hib'⟩ := by
      simp only [binLvls, List.getElem_cons_zero, List.getElem_ofFn]
    obtain ⟨j', hr'⟩ := hblk_vars hblk_eq k_j r hr
    exact False.elim (not_mem_vars_inr_one_sub_X_inl _ r hr')

private noncomputable def binP (H : ℕ) (k : Fin (allNodes H).length) :
    MvPolynomial (BinNode H ⊕ (Fin (allNodes H).length × Fin (allNodes H).length)) (ZMod 2) :=
  disjPoly (binBlock H k).g (binBlock H k).extVar

private lemma binP_def (H : ℕ) (k : Fin (allNodes H).length) :
    binP H k = disjPoly (binBlock H k).g (binBlock H k).extVar := rfl

private lemma binP_totalDegree_le (H : ℕ) (k : Fin (allNodes H).length) :
    (binP H k).totalDegree ≤ 2 := by
  rw [binP_def]
  refine (totalDegree_disjPoly_le (binBlock H k).g (binBlock H k).extVar).trans ?_
  rw [one_mul]
  have hsup : (Finset.univ : Finset (Fin (binBlock H k).arity)).sup
      (fun j ↦ ((binBlock H k).g j).totalDegree) ≤ 1 := by
    refine Finset.sup_le fun j _ ↦ ?_
    rw [binBlock_g]
    exact td_one_sub_X _
  exact Nat.add_le_add_left hsup 1

private lemma bin1P_totalDegree_le (H : ℕ) (k : Fin (allNodes H).length) :
    (1 - binP H k).totalDegree ≤ 2 :=
  (MvPolynomial.totalDegree_sub _ _).trans (max_le (by simp) (binP_totalDegree_le H k))

private lemma binE_totalDegree_le (H : ℕ) (k : Fin (allNodes H).length)
    (j : Fin (binBlock H k).arity) :
    (companionExtPoly (binBlock H k).g (binBlock H k).extVar j).totalDegree ≤ 3 := by
  rw [companionExtPoly_h1]
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  have hg_deg : ((binBlock H k).g j).totalDegree ≤ 1 := by
    rw [binBlock_g]
    exact td_one_sub_X _
  have h1p : (1 - disjPoly (binBlock H k).g (binBlock H k).extVar).totalDegree ≤ 2 := by
    simpa [binP_def] using bin1P_totalDegree_le H k
  omega

private lemma binP_expand (H : ℕ) (k : Fin (allNodes H).length) :
    binP H k = ∑ j : Fin (k.1 + 1),
      MvPolynomial.X (Sum.inr (k,
          (⟨j.1, lt_of_lt_of_le j.isLt (Nat.succ_le_of_lt k.isLt)⟩ :
            Fin (allNodes H).length))) *
        ((1 : MvPolynomial
            (BinNode H ⊕ (Fin (allNodes H).length × Fin (allNodes H).length)) (ZMod 2)) -
          MvPolynomial.X (Sum.inl
            ((allNodes H)[j.1]'(lt_of_lt_of_le j.isLt (Nat.succ_le_of_lt k.isLt))))) := by
  rw [binP_def, disjPoly_h1, companionFactor_def, sub_sub_cancel]
  refine Finset.sum_bij
    (fun j _ ↦ ⟨j.1, lt_of_lt_of_eq j.isLt (binBlock_arity H k)⟩)
    (fun _ _ ↦ Finset.mem_univ _)
    (fun j₁ j₂ _ _ h ↦ Fin.ext (Fin.mk.inj h))
    (fun j _ ↦ ⟨⟨j.1, by rw [binBlock_arity]; exact j.isLt⟩, Finset.mem_univ _, rfl⟩)
    (fun _ _ ↦ rfl)

private noncomputable def binBaseTerms (H : ℕ) :
    List (MvPolynomial (BinNode H ⊕ (Fin (allNodes H).length × Fin (allNodes H).length)) (ZMod 2) ×
      MvPolynomial (BinNode H ⊕ (Fin (allNodes H).length × Fin (allNodes H).length)) (ZMod 2)) :=
  [(MvPolynomial.X (Sum.inr (⟨0, allNodes_pos_len H⟩, ⟨0, allNodes_pos_len H⟩)),
    MvPolynomial.rename Sum.inl (nodeAxiom ((allNodes H)[0]'(allNodes_pos_len H))))]

private noncomputable def binRootTerms (H : ℕ) :
    List (MvPolynomial (BinNode H ⊕ (Fin (allNodes H).length × Fin (allNodes H).length)) (ZMod 2) ×
      MvPolynomial (BinNode H ⊕ (Fin (allNodes H).length × Fin (allNodes H).length)) (ZMod 2)) :=
  let hK := allNodes_pos_len H
  let kLast : Fin (allNodes H).length := ⟨(allNodes H).length - 1, Nat.sub_lt hK zero_lt_one⟩
  let jLast : Fin (binBlock H kLast).arity :=
    ⟨(allNodes H).length - 1, by rw [binBlock_arity]; exact Nat.lt_succ_self _⟩
  [(1 - binP H kLast, MvPolynomial.rename Sum.inl (MvPolynomial.X (rootNode H))),
   (1, companionExtPoly (binBlock H kLast).g (binBlock H kLast).extVar jLast)]

private noncomputable def binStepTerms (H m : ℕ) (hm : m + 1 < (allNodes H).length) :
    List (MvPolynomial (BinNode H ⊕ (Fin (allNodes H).length × Fin (allNodes H).length)) (ZMod 2) ×
      MvPolynomial (BinNode H ⊕ (Fin (allNodes H).length × Fin (allNodes H).length)) (ZMod 2)) :=
  let Term :=
    MvPolynomial (BinNode H ⊕ (Fin (allNodes H).length × Fin (allNodes H).length)) (ZMod 2) ×
    MvPolynomial (BinNode H ⊕ (Fin (allNodes H).length × Fin (allNodes H).length)) (ZMod 2)
  let k : Fin (allNodes H).length := ⟨m + 1, hm⟩
  let k' : Fin (allNodes H).length := ⟨m, Nat.lt_of_succ_lt hm⟩
  let B := binBlock H
  let list1 : List Term := (List.finRange (m + 1)).map fun j ↦
    (-MvPolynomial.X (Sum.inr ((B k').extVar 0
        ⟨j.1, by rw [binBlock_arity]; dsimp only [k']; exact j.isLt⟩)),
      companionExtPoly (B k).g (B k).extVar
        ⟨j.1, by rw [binBlock_arity]; dsimp only [k]; exact Nat.lt_succ_of_lt j.isLt⟩)
  let list2 : List Term := (List.finRange (m + 1)).map fun j ↦
    (MvPolynomial.X (Sum.inr ((B k).extVar 0
        ⟨j.1, by rw [binBlock_arity]; dsimp only [k]; exact Nat.lt_succ_of_lt j.isLt⟩)),
      companionExtPoly (B k').g (B k').extVar
        ⟨j.1, by rw [binBlock_arity]; dsimp only [k']; exact j.isLt⟩)
  let u := (allNodes H)[m + 1]'hm
  let list3 : List Term :=
    if hu : u.1.1 < H then
      let a := leftChild u hu
      let b := rightChild u hu
      have hka_lt : nodeIdx a < m + 1 := nodeIdx_left_lt hm hu
      have hkb_lt : nodeIdx b < m + 1 := nodeIdx_right_lt hm hu
      [(MvPolynomial.X (Sum.inr ((B k).extVar 0
            ⟨m + 1, by rw [binBlock_arity]; dsimp only [k]; exact Nat.lt_succ_self (m + 1)⟩)) *
          ((1 : MvPolynomial
              (BinNode H ⊕ (Fin (allNodes H).length × Fin (allNodes H).length)) (ZMod 2)) -
            MvPolynomial.X (Sum.inl u)),
          companionExtPoly (B k').g (B k').extVar
            ⟨nodeIdx a, by rw [binBlock_arity]; dsimp only [k']; exact hka_lt⟩),
       (MvPolynomial.X (Sum.inr ((B k).extVar 0
            ⟨m + 1, by rw [binBlock_arity]; dsimp only [k]; exact Nat.lt_succ_self (m + 1)⟩)) *
          MvPolynomial.X (Sum.inl a) *
          ((1 : MvPolynomial
              (BinNode H ⊕ (Fin (allNodes H).length × Fin (allNodes H).length)) (ZMod 2)) -
            MvPolynomial.X (Sum.inl u)),
          companionExtPoly (B k').g (B k').extVar
            ⟨nodeIdx b, by rw [binBlock_arity]; dsimp only [k']; exact hkb_lt⟩),
       (MvPolynomial.X (Sum.inr ((B k).extVar 0
            ⟨m + 1, by rw [binBlock_arity]; dsimp only [k]; exact Nat.lt_succ_self (m + 1)⟩)) *
          (1 - binP H k'),
          MvPolynomial.rename Sum.inl (nodeAxiom u))]
    else
      [(MvPolynomial.X (Sum.inr ((B k).extVar 0
            ⟨m + 1, by rw [binBlock_arity]; dsimp only [k]; exact Nat.lt_succ_self (m + 1)⟩)) *
          (1 - binP H k'),
          MvPolynomial.rename Sum.inl (nodeAxiom u))]
  list1 ++ list2 ++ list3

private noncomputable def binAllStepTerms (H : ℕ) :
    List (MvPolynomial (BinNode H ⊕ (Fin (allNodes H).length × Fin (allNodes H).length)) (ZMod 2) ×
      MvPolynomial (BinNode H ⊕ (Fin (allNodes H).length × Fin (allNodes H).length)) (ZMod 2)) :=
  (List.finRange ((allNodes H).length - 1)).flatMap fun m ↦
    binStepTerms H m.1 (Nat.add_lt_of_lt_sub m.isLt)

private noncomputable def binTerms (H : ℕ) :
    List (MvPolynomial (BinNode H ⊕ (Fin (allNodes H).length × Fin (allNodes H).length)) (ZMod 2) ×
      MvPolynomial (BinNode H ⊕ (Fin (allNodes H).length × Fin (allNodes H).length)) (ZMod 2)) :=
  binBaseTerms H ++ binAllStepTerms H ++ binRootTerms H

private lemma binStepTerms_deg_le (H m : ℕ) (hm : m + 1 < (allNodes H).length)
    {t : MvPolynomial (BinNode H ⊕ (Fin (allNodes H).length × Fin (allNodes H).length)) (ZMod 2) ×
      MvPolynomial (BinNode H ⊕ (Fin (allNodes H).length × Fin (allNodes H).length)) (ZMod 2)}
    (ht : t ∈ binStepTerms H m hm) : (t.1 * t.2).totalDegree ≤ 6 := by
  dsimp only [binStepTerms] at ht
  have hm0 : m < (allNodes H).length := Nat.lt_of_succ_lt hm
  rcases List.mem_append.mp ht with h12 | h3
  · rcases List.mem_append.mp h12 with hl1 | hl2
    · obtain ⟨j, _, rfl⟩ := List.mem_map.mp hl1
      refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      have hd1 : (-MvPolynomial.X (Sum.inr ((binBlock H ⟨m, hm0⟩).extVar 0
          ⟨j.1, by rw [binBlock_arity]; exact j.isLt⟩) :
          BinNode H ⊕ (Fin (allNodes H).length × Fin (allNodes H).length)) :
          MvPolynomial (BinNode H ⊕ (Fin (allNodes H).length × Fin (allNodes H).length))
            (ZMod 2)).totalDegree ≤ 1 := td_neg_X _
      have hd2 := binE_totalDegree_le H ⟨m + 1, hm⟩
        ⟨j.1, by rw [binBlock_arity]; exact Nat.lt_succ_of_lt j.isLt⟩
      exact (Nat.add_le_add hd1 hd2).trans (by decide)
    · obtain ⟨j, _, rfl⟩ := List.mem_map.mp hl2
      refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      have hd1 : (MvPolynomial.X (Sum.inr ((binBlock H ⟨m + 1, hm⟩).extVar 0
          ⟨j.1, by rw [binBlock_arity]; exact Nat.lt_succ_of_lt j.isLt⟩) :
          BinNode H ⊕ (Fin (allNodes H).length × Fin (allNodes H).length)) :
          MvPolynomial (BinNode H ⊕ (Fin (allNodes H).length × Fin (allNodes H).length))
            (ZMod 2)).totalDegree ≤ 1 := td_X _
      have hd2 := binE_totalDegree_le H ⟨m, hm0⟩ ⟨j.1, by rw [binBlock_arity]; exact j.isLt⟩
      exact (Nat.add_le_add hd1 hd2).trans (by decide)
  · split_ifs at h3 with hu
    · rcases List.mem_cons.mp h3 with rfl | h3'
      · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
        have hd1 : (MvPolynomial.X (Sum.inr ((binBlock H ⟨m + 1, hm⟩).extVar 0
            ⟨m + 1, by rw [binBlock_arity]; exact Nat.lt_succ_self (m + 1)⟩) :
            BinNode H ⊕ (Fin (allNodes H).length × Fin (allNodes H).length)) *
            ((1 : MvPolynomial
                (BinNode H ⊕ (Fin (allNodes H).length × Fin (allNodes H).length)) (ZMod 2)) -
              MvPolynomial.X (Sum.inl ((allNodes H)[m + 1]'hm)))).totalDegree ≤ 2 :=
          (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add (td_X _) (td_one_sub_X _))
        have hd2 := binE_totalDegree_le H ⟨m, hm0⟩ ⟨nodeIdx (leftChild ((allNodes H)[m + 1]'hm) hu),
          by rw [binBlock_arity]; exact nodeIdx_left_lt hm hu⟩
        exact (Nat.add_le_add hd1 hd2).trans (by decide)
      · rcases List.mem_cons.mp h3' with rfl | h3''
        · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
          have h12 : (MvPolynomial.X (Sum.inr ((binBlock H ⟨m + 1, hm⟩).extVar 0
              ⟨m + 1, by rw [binBlock_arity]; exact Nat.lt_succ_self (m + 1)⟩) :
              BinNode H ⊕ (Fin (allNodes H).length × Fin (allNodes H).length)) *
              (MvPolynomial.X (Sum.inl (leftChild ((allNodes H)[m + 1]'hm) hu)) :
                MvPolynomial
                  (BinNode H ⊕ (Fin (allNodes H).length × Fin (allNodes H).length))
                  (ZMod 2))).totalDegree ≤ 2 :=
            (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add (td_X _) (td_X _))
          have hd1 : (MvPolynomial.X (Sum.inr ((binBlock H ⟨m + 1, hm⟩).extVar 0
              ⟨m + 1, by rw [binBlock_arity]; exact Nat.lt_succ_self (m + 1)⟩) :
              BinNode H ⊕ (Fin (allNodes H).length × Fin (allNodes H).length)) *
              MvPolynomial.X (Sum.inl (leftChild ((allNodes H)[m + 1]'hm) hu)) *
              ((1 : MvPolynomial
                  (BinNode H ⊕ (Fin (allNodes H).length × Fin (allNodes H).length)) (ZMod 2)) -
                MvPolynomial.X (Sum.inl ((allNodes H)[m + 1]'hm)))).totalDegree ≤ 3 :=
            (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add h12 (td_one_sub_X _))
          have hd2 := binE_totalDegree_le H ⟨m, hm0⟩
            ⟨nodeIdx (rightChild ((allNodes H)[m + 1]'hm) hu),
              by rw [binBlock_arity]; exact nodeIdx_right_lt hm hu⟩
          exact (Nat.add_le_add hd1 hd2).trans (by decide)
        · obtain rfl := List.mem_singleton.mp h3''
          refine (MvPolynomial.totalDegree_mul _ _).trans ?_
          have hd1 : (MvPolynomial.X (Sum.inr ((binBlock H ⟨m + 1, hm⟩).extVar 0
              ⟨m + 1, by rw [binBlock_arity]; exact Nat.lt_succ_self (m + 1)⟩) :
              BinNode H ⊕ (Fin (allNodes H).length × Fin (allNodes H).length)) *
              (1 - binP H ⟨m, hm0⟩)).totalDegree ≤ 3 :=
            (MvPolynomial.totalDegree_mul _ _).trans
              (Nat.add_le_add (td_X _) (bin1P_totalDegree_le H ⟨m, hm0⟩))
          have hd2 : (MvPolynomial.rename
              (Sum.inl : BinNode H →
                BinNode H ⊕ (Fin (allNodes H).length × Fin (allNodes H).length))
              (nodeAxiom ((allNodes H)[m + 1]'hm))).totalDegree ≤ 3 :=
            (MvPolynomial.totalDegree_rename_le _ _).trans (nodeAxiom_totalDegree_internal hu).le
          exact (Nat.add_le_add hd1 hd2).trans (by decide)
    · obtain rfl := List.mem_singleton.mp h3
      refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      have hd1 : (MvPolynomial.X (Sum.inr ((binBlock H ⟨m + 1, hm⟩).extVar 0
          ⟨m + 1, by rw [binBlock_arity]; exact Nat.lt_succ_self (m + 1)⟩) :
          BinNode H ⊕ (Fin (allNodes H).length × Fin (allNodes H).length)) *
          (1 - binP H ⟨m, hm0⟩)).totalDegree ≤ 3 :=
        (MvPolynomial.totalDegree_mul _ _).trans
          (Nat.add_le_add (td_X _) (bin1P_totalDegree_le H ⟨m, hm0⟩))
      have hd2 : (MvPolynomial.rename
          (Sum.inl : BinNode H →
            BinNode H ⊕ (Fin (allNodes H).length × Fin (allNodes H).length))
          (nodeAxiom ((allNodes H)[m + 1]'hm))).totalDegree ≤ 1 :=
        (MvPolynomial.totalDegree_rename_le _ _).trans (nodeAxiom_totalDegree_leaf hu).le
      exact (Nat.add_le_add hd1 hd2).trans (by decide)

private lemma binTerms_deg_le (H : ℕ)
    {t : MvPolynomial (BinNode H ⊕ (Fin (allNodes H).length × Fin (allNodes H).length)) (ZMod 2) ×
      MvPolynomial (BinNode H ⊕ (Fin (allNodes H).length × Fin (allNodes H).length)) (ZMod 2)}
    (ht : t ∈ binTerms H) : (t.1 * t.2).totalDegree ≤ 6 := by
  dsimp only [binTerms] at ht
  rcases List.mem_append.mp ht with h1 | hroot
  · rcases List.mem_append.mp h1 with hbase | hsteps
    · dsimp only [binBaseTerms] at hbase
      obtain rfl := List.mem_singleton.mp hbase
      have hd1 : (MvPolynomial.X (Sum.inr (⟨0, allNodes_pos_len H⟩, ⟨0, allNodes_pos_len H⟩) :
          BinNode H ⊕ (Fin (allNodes H).length × Fin (allNodes H).length)) :
          MvPolynomial (BinNode H ⊕ (Fin (allNodes H).length × Fin (allNodes H).length))
            (ZMod 2)).totalDegree ≤ 1 := td_X _
      have hleaf : ¬ ((allNodes H)[0]'(allNodes_pos_len H)).1.1 < H := by
        rw [allNodes_head_leaf]; omega
      have hd2 : (MvPolynomial.rename
          (Sum.inl : BinNode H →
            BinNode H ⊕ (Fin (allNodes H).length × Fin (allNodes H).length))
          (nodeAxiom ((allNodes H)[0]'(allNodes_pos_len H)))).totalDegree ≤ 1 :=
        (MvPolynomial.totalDegree_rename_le _ _).trans (nodeAxiom_totalDegree_leaf hleaf).le
      exact (MvPolynomial.totalDegree_mul _ _).trans ((Nat.add_le_add hd1 hd2).trans (by decide))
    · dsimp only [binAllStepTerms] at hsteps
      obtain ⟨m, _, htm⟩ := List.mem_flatMap.mp hsteps
      exact binStepTerms_deg_le H m.1 (Nat.add_lt_of_lt_sub m.isLt) htm
  · dsimp only [binRootTerms] at hroot
    rcases List.mem_cons.mp hroot with rfl | hroot'
    · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      have hd1 := bin1P_totalDegree_le H ⟨(allNodes H).length - 1,
        Nat.sub_lt (allNodes_pos_len H) zero_lt_one⟩
      have hd2 : (MvPolynomial.rename
          (Sum.inl : BinNode H →
            BinNode H ⊕ (Fin (allNodes H).length × Fin (allNodes H).length))
          (MvPolynomial.X (rootNode H) : MvPolynomial (BinNode H) (ZMod 2))).totalDegree ≤ 1 := by
        rw [MvPolynomial.rename_X]; exact td_X _
      exact (Nat.add_le_add hd1 hd2).trans (by decide)
    · obtain rfl := List.mem_singleton.mp hroot'
      have hd2 := binE_totalDegree_le H
        ⟨(allNodes H).length - 1, Nat.sub_lt (allNodes_pos_len H) zero_lt_one⟩
        ⟨(allNodes H).length - 1, by rw [binBlock_arity]; exact Nat.lt_succ_self _⟩
      dsimp only
      rw [one_mul]
      exact hd2.trans (by decide)

private lemma binBaseTerms_sum (H : ℕ) :
    ((binBaseTerms H).map fun t ↦ t.1 * t.2).sum = binP H ⟨0, allNodes_pos_len H⟩ := by
  have hleaf : ¬ ((allNodes H)[0]'(allNodes_pos_len H)).1.1 < H := by
    rw [allNodes_head_leaf]; omega
  simp only [binBaseTerms, List.map_singleton, List.sum_singleton]
  rw [nodeAxiom_def, dite_eq_right hleaf, map_sub, map_one, MvPolynomial.rename_X,
    binP_expand H ⟨0, allNodes_pos_len H⟩, Fin.sum_univ_one]
  rfl

private lemma binRootTerms_sum (H : ℕ) :
    ((binRootTerms H).map fun t ↦ t.1 * t.2).sum =
      1 - binP H ⟨(allNodes H).length - 1, Nat.sub_lt (allNodes_pos_len H) zero_lt_one⟩ := by
  dsimp only [binRootTerms]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, one_mul]
  rw [MvPolynomial.rename_X, companionExtPoly_h1, ← allNodes_last_root]
  have hgk : (binBlock H ⟨(allNodes H).length - 1,
        Nat.sub_lt (allNodes_pos_len H) zero_lt_one⟩).g
      ⟨(allNodes H).length - 1, by rw [binBlock_arity]; exact Nat.lt_succ_self _⟩ =
      (1 : MvPolynomial
          (BinNode H ⊕ (Fin (allNodes H).length × Fin (allNodes H).length)) (ZMod 2)) -
        MvPolynomial.X (Sum.inl ((allNodes H)[(allNodes H).length - 1]'(
          Nat.sub_lt (allNodes_pos_len H) zero_lt_one))) := rfl
  rw [hgk, ← binP_def]
  ring

private lemma binStepTerms_sum (H m : ℕ) (hm : m + 1 < (allNodes H).length) :
    ((binStepTerms H m hm).map fun t ↦ t.1 * t.2).sum =
      binP H ⟨m + 1, hm⟩ - binP H ⟨m, Nat.lt_of_succ_lt hm⟩ := by
  let nodes := allNodes H
  let K := nodes.length
  let k : Fin K := ⟨m + 1, hm⟩
  let k' : Fin K := ⟨m, Nat.lt_of_succ_lt hm⟩
  let B := binBlock H
  dsimp only [binStepTerms]
  rw [List.map_append, List.sum_append, List.map_append, List.sum_append]
  have hsum1 :
      (((List.finRange (m + 1)).map fun j ↦
        (-MvPolynomial.X (Sum.inr ((B k').extVar 0
            ⟨j.1, by rw [binBlock_arity]; dsimp only [k']; exact j.isLt⟩)),
          companionExtPoly (B k).g (B k).extVar
            ⟨j.1, by rw [binBlock_arity]; dsimp only [k]; exact Nat.lt_succ_of_lt j.isLt⟩)).map
        fun t ↦ t.1 * t.2).sum = - (binP H k' * (1 - binP H k)) := by
    simp only [List.map_map, Function.comp_def]
    rw [sum_map_finRange]
    simp only [companionExtPoly_h1, neg_mul, Finset.sum_neg_distrib]
    congr 1
    rw [binP_expand H k', Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    change MvPolynomial.X (Sum.inr (k',
        (⟨j.1, lt_trans j.isLt hm⟩ : Fin K))) *
        (((1 : MvPolynomial (BinNode H ⊕ (Fin K × Fin K)) (ZMod 2)) -
          MvPolynomial.X (Sum.inl (nodes[j.1]'(lt_trans j.isLt hm)))) * (1 - binP H k)) =
      MvPolynomial.X (Sum.inr (k',
        (⟨j.1, lt_trans j.isLt hm⟩ : Fin K))) *
        ((1 : MvPolynomial (BinNode H ⊕ (Fin K × Fin K)) (ZMod 2)) -
          MvPolynomial.X (Sum.inl (nodes[j.1]'(lt_trans j.isLt hm)))) * (1 - binP H k)
    ring
  let P_pref : MvPolynomial (BinNode H ⊕ (Fin K × Fin K)) (ZMod 2) :=
    ∑ j : Fin (m + 1),
      MvPolynomial.X (Sum.inr (k, (⟨j.1, lt_trans j.isLt hm⟩ : Fin K))) *
        ((1 : MvPolynomial (BinNode H ⊕ (Fin K × Fin K)) (ZMod 2)) -
          MvPolynomial.X (Sum.inl (nodes[j.1]'(lt_trans j.isLt hm))))
  have hsum2 :
      (((List.finRange (m + 1)).map fun j ↦
        (MvPolynomial.X (Sum.inr ((B k).extVar 0
            ⟨j.1, by rw [binBlock_arity]; dsimp only [k]; exact Nat.lt_succ_of_lt j.isLt⟩)),
          companionExtPoly (B k').g (B k').extVar
            ⟨j.1, by rw [binBlock_arity]; dsimp only [k']; exact j.isLt⟩)).map
        fun t ↦ t.1 * t.2).sum = P_pref * (1 - binP H k') := by
    simp only [List.map_map, Function.comp_def]
    rw [sum_map_finRange]
    dsimp only [P_pref]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [companionExtPoly_h1]
    change MvPolynomial.X (Sum.inr (k, (⟨j.1, lt_trans j.isLt hm⟩ : Fin K))) *
        (((1 : MvPolynomial (BinNode H ⊕ (Fin K × Fin K)) (ZMod 2)) -
          MvPolynomial.X (Sum.inl (nodes[j.1]'(lt_trans j.isLt hm)))) * (1 - binP H k')) =
      MvPolynomial.X (Sum.inr (k, (⟨j.1, lt_trans j.isLt hm⟩ : Fin K))) *
        ((1 : MvPolynomial (BinNode H ⊕ (Fin K × Fin K)) (ZMod 2)) -
          MvPolynomial.X (Sum.inl (nodes[j.1]'(lt_trans j.isLt hm)))) * (1 - binP H k')
    ring
  have hP_split : binP H k =
      P_pref +
      MvPolynomial.X (Sum.inr ((B k).extVar 0
          ⟨m + 1, by rw [binBlock_arity]; dsimp only [k]; exact Nat.lt_succ_self (m + 1)⟩)) *
        ((1 : MvPolynomial (BinNode H ⊕ (Fin K × Fin K)) (ZMod 2)) -
          MvPolynomial.X (Sum.inl (nodes[m + 1]'hm))) := by
    rw [binP_expand H k, Fin.sum_univ_castSucc]
    rfl
  let Term := MvPolynomial (BinNode H ⊕ (Fin K × Fin K)) (ZMod 2) ×
    MvPolynomial (BinNode H ⊕ (Fin K × Fin K)) (ZMod 2)
  have hsum3 :
      List.sum (List.map (fun t : Term ↦ t.1 * t.2) (if hu : (nodes[m + 1]'hm).1.1 < H then
        let a := leftChild (nodes[m + 1]'hm) hu
        let b := rightChild (nodes[m + 1]'hm) hu
        [(MvPolynomial.X (Sum.inr ((B k).extVar 0
              ⟨m + 1, by rw [binBlock_arity]; dsimp only [k]; exact Nat.lt_succ_self (m + 1)⟩)) *
            ((1 : MvPolynomial (BinNode H ⊕ (Fin K × Fin K)) (ZMod 2)) -
              MvPolynomial.X (Sum.inl (nodes[m + 1]'hm))),
            companionExtPoly (B k').g (B k').extVar
              ⟨nodeIdx a, by rw [binBlock_arity]; dsimp only [k']; exact nodeIdx_left_lt hm hu⟩),
         (MvPolynomial.X (Sum.inr ((B k).extVar 0
              ⟨m + 1, by rw [binBlock_arity]; dsimp only [k]; exact Nat.lt_succ_self (m + 1)⟩)) *
            MvPolynomial.X (Sum.inl a) *
            ((1 : MvPolynomial (BinNode H ⊕ (Fin K × Fin K)) (ZMod 2)) -
              MvPolynomial.X (Sum.inl (nodes[m + 1]'hm))),
            companionExtPoly (B k').g (B k').extVar
              ⟨nodeIdx b, by rw [binBlock_arity]; dsimp only [k']; exact nodeIdx_right_lt hm hu⟩),
         (MvPolynomial.X (Sum.inr ((B k).extVar 0
              ⟨m + 1, by rw [binBlock_arity]; dsimp only [k]; exact Nat.lt_succ_self (m + 1)⟩)) *
            (1 - binP H k'),
            MvPolynomial.rename Sum.inl (nodeAxiom (nodes[m + 1]'hm)))]
      else
        [(MvPolynomial.X (Sum.inr ((B k).extVar 0
              ⟨m + 1, by rw [binBlock_arity]; dsimp only [k]; exact Nat.lt_succ_self (m + 1)⟩)) *
            (1 - binP H k'),
          MvPolynomial.rename Sum.inl (nodeAxiom (nodes[m + 1]'hm)))])) =
      MvPolynomial.X (Sum.inr ((B k).extVar 0
          ⟨m + 1, by rw [binBlock_arity]; dsimp only [k]; exact Nat.lt_succ_self (m + 1)⟩)) *
        ((1 : MvPolynomial (BinNode H ⊕ (Fin K × Fin K)) (ZMod 2)) -
          MvPolynomial.X (Sum.inl (nodes[m + 1]'hm))) * (1 - binP H k') := by
    split_ifs with hu
    · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      let a := leftChild (nodes[m + 1]'hm) hu
      let b := rightChild (nodes[m + 1]'hm) hu
      have hka2 : nodes[nodeIdx a]'(nodeIdx_lt a) = a := getElem_allNodes_nodeIdx a
      have hkb2 : nodes[nodeIdx b]'(nodeIdx_lt b) = b := getElem_allNodes_nodeIdx b
      rw [companionExtPoly_h1, companionExtPoly_h1, nodeAxiom_def, dite_eq_left hu]
      rw [show disjPoly (B k').g (B k').extVar = binP H k' from rfl]
      simp only [map_mul, map_sub, map_one, MvPolynomial.rename_X]
      have hga : (B k').g ⟨nodeIdx a,
            by rw [binBlock_arity]; dsimp only [k']; exact nodeIdx_left_lt hm hu⟩ =
          (1 : MvPolynomial (BinNode H ⊕ (Fin K × Fin K)) (ZMod 2)) -
            MvPolynomial.X (Sum.inl a) := by
        dsimp only [B]; rw [binBlock_g]
        exact congrArg (fun z ↦ 1 - MvPolynomial.X (Sum.inl z)) hka2
      have hgb : (B k').g ⟨nodeIdx b,
            by rw [binBlock_arity]; dsimp only [k']; exact nodeIdx_right_lt hm hu⟩ =
          (1 : MvPolynomial (BinNode H ⊕ (Fin K × Fin K)) (ZMod 2)) -
            MvPolynomial.X (Sum.inl b) := by
        dsimp only [B]; rw [binBlock_g]
        exact congrArg (fun z ↦ 1 - MvPolynomial.X (Sum.inl z)) hkb2
      rw [hga, hgb]
      dsimp only [a, b]
      ring
    · simp only [List.map_singleton, List.sum_singleton]
      rw [nodeAxiom_def, dite_eq_right hu, map_sub, map_one, MvPolynomial.rename_X]
      ring
  rw [hsum1, hsum2, hsum3]
  have hcomb : -(binP H k' * (1 - binP H k)) +
      (P_pref * (1 - binP H k') +
       MvPolynomial.X (Sum.inr ((B k).extVar 0
          ⟨m + 1, by rw [binBlock_arity]; dsimp only [k]; exact Nat.lt_succ_self (m + 1)⟩)) *
        ((1 : MvPolynomial (BinNode H ⊕ (Fin K × Fin K)) (ZMod 2)) -
          MvPolynomial.X (Sum.inl (nodes[m + 1]'hm))) * (1 - binP H k')) =
      binP H k * (1 - binP H k') - binP H k' * (1 - binP H k) := by
    rw [hP_split]
    ring
  rw [add_assoc, hcomb]
  ring

private lemma binAllStepTerms_sum (H : ℕ) :
    ((binAllStepTerms H).map fun t ↦ t.1 * t.2).sum =
      binP H ⟨(allNodes H).length - 1, Nat.sub_lt (allNodes_pos_len H) zero_lt_one⟩ -
        binP H ⟨0, allNodes_pos_len H⟩ := by
  have hK := allNodes_pos_len H
  have haux : ∀ n (hn : n ≤ (allNodes H).length - 1),
      (((List.finRange n).flatMap fun m ↦
        binStepTerms H m.1 (by omega)).map fun t ↦ t.1 * t.2).sum =
        binP H ⟨n, by omega⟩ - binP H ⟨0, hK⟩ := by
    intro n
    induction n with
    | zero => intro _; simp
    | succ n ih =>
      intro hn
      rw [List.finRange_succ_last, List.flatMap_append, List.flatMap_singleton, List.map_append,
        List.sum_append, List.flatMap_map]
      have heq_sub : ((List.finRange n).flatMap fun m ↦
          binStepTerms H (Fin.castSucc m).1 (by omega)) =
          (List.finRange n).flatMap fun m ↦ binStepTerms H m.1 (by omega) := rfl
      have heq_last : binStepTerms H (Fin.last n).1 (by omega) =
          binStepTerms H n (by omega) := rfl
      rw [heq_sub, heq_last, ih (Nat.le_of_succ_le hn), binStepTerms_sum H n (by omega)]
      ring
  simpa [binAllStepTerms] using haux ((allNodes H).length - 1) le_rfl

private lemma binENS_exists {H : ℕ} (hH : 1 ≤ H) :
    ∃ (τ : Type) (pf : ENSRefutation 2 τ (binF H)),
      pf.accuracy = 1 ∧ pf.degree ≤ 6 ∧
      Real.exp ((pf.accuracy : ℝ) / 2) ≤ (pf.extCard : ℝ) := by
  classical
  let K := (allNodes H).length
  have hK : 0 < K := allNodes_pos_len H
  have hK2 : 2 ≤ K := by
    have hne : (allNodes H)[0] ≠ (allNodes H)[K - 1] := by
      intro heq
      have hd := congrArg (fun u : BinNode H ↦ u.1.1) heq
      rw [allNodes_head_leaf, allNodes_last_root, rootNode_def] at hd
      simp at hd
      omega
    by_contra hlt
    have hK1 : K = 1 := by omega
    have hi : (0 : ℕ) = K - 1 := by omega
    exact hne (by congr 1)
  let B := binBlock H
  let lvls := binLvls H
  let F' : Finset (MvPolynomial (BinNode H ⊕ (Fin K × Fin K)) (ZMod 2)) :=
    (binF H).image (MvPolynomial.rename Sum.inl)
  let E_all : Finset (MvPolynomial (BinNode H ⊕ (Fin K × Fin K)) (ZMod 2)) :=
    levelsPolys lvls
  let R_all : Finset (MvPolynomial (BinNode H ⊕ (Fin K × Fin K)) (ZMod 2)) :=
    extFieldAxioms 2 (levelsExtVars lvls)
  let S_all := F' ∪ E_all ∪ R_all
  have hE_mem : ∀ (k : Fin K) (j : Fin (B k).arity),
      companionExtPoly (B k).g (B k).extVar j ∈ S_all := fun k j ↦ by
    refine Finset.mem_union_left _ (Finset.mem_union_right _ ?_)
    dsimp only [E_all, lvls]
    rw [binLvls_def, levelsPolys_eq_local, List.flatten_cons, List.flatten_nil, List.append_nil]
    refine (@mem_foldr_union_iff _
      (Classical.decEq (MvPolynomial (BinNode H ⊕ (Fin K × Fin K)) (ZMod 2))) _ _).mpr
      ⟨(B k).polys, List.mem_map.mpr ⟨B k, List.mem_ofFn.mpr ⟨k, rfl⟩, rfl⟩, ?_⟩
    exact (B k).mem_polys_iff.mpr ⟨j, rfl⟩
  have hF_mem : ∀ f ∈ binF H, MvPolynomial.rename Sum.inl f ∈ S_all := fun f hf ↦
    Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hf))
  have hterms_mem : ∀ t ∈ binTerms H, t.2 ∈ S_all := by
    intro t ht
    dsimp only [binTerms] at ht
    rcases List.mem_append.mp ht with h1 | hroot
    · rcases List.mem_append.mp h1 with hbase | hsteps
      · dsimp only [binBaseTerms] at hbase
        obtain rfl := List.mem_singleton.mp hbase
        exact hF_mem _ (mem_binF_nodeAxiom _)
      · dsimp only [binAllStepTerms] at hsteps
        obtain ⟨m, _, htm⟩ := List.mem_flatMap.mp hsteps
        dsimp only [binStepTerms] at htm
        rcases List.mem_append.mp htm with h12 | h3
        · rcases List.mem_append.mp h12 with hl1 | hl2
          · obtain ⟨j, _, rfl⟩ := List.mem_map.mp hl1; exact hE_mem _ _
          · obtain ⟨j, _, rfl⟩ := List.mem_map.mp hl2; exact hE_mem _ _
        · split_ifs at h3 with hu
          · rcases List.mem_cons.mp h3 with rfl | h3'
            · exact hE_mem _ _
            · rcases List.mem_cons.mp h3' with rfl | h3''
              · exact hE_mem _ _
              · obtain rfl := List.mem_singleton.mp h3''
                exact hF_mem _ (mem_binF_nodeAxiom _)
          · obtain rfl := List.mem_singleton.mp h3
            exact hF_mem _ (mem_binF_nodeAxiom _)
    · dsimp only [binRootTerms] at hroot
      rcases List.mem_cons.mp hroot with rfl | hroot'
      · exact hF_mem _ (mem_binF_root H)
      · obtain rfl := List.mem_singleton.mp hroot'
        exact hE_mem _ _
  let Term := MvPolynomial (BinNode H ⊕ (Fin K × Fin K)) (ZMod 2) ×
    MvPolynomial (BinNode H ⊕ (Fin K × Fin K)) (ZMod 2)
  let coeffFn (q : MvPolynomial (BinNode H ⊕ (Fin K × Fin K)) (ZMod 2)) :
      MvPolynomial (BinNode H ⊕ (Fin K × Fin K)) (ZMod 2) :=
    (((binTerms H).filter fun t ↦ decide (t.2 = q)).map Prod.fst).sum
  have hfib : ∑ q ∈ S_all, coeffFn q * q = ((binTerms H).map fun t ↦ t.1 * t.2).sum := by
    simp_rw [coeffFn, list_sum_mul, List.map_map, Function.comp_def]
    have hcongr : ∀ q ∈ S_all,
        (((binTerms H).filter fun t ↦ decide (t.2 = q)).map fun t ↦ t.1 * q).sum =
          (((binTerms H).filter fun t ↦ decide (t.2 = q)).map fun t ↦ t.1 * t.2).sum := by
      intro q _
      congr 1
      refine List.map_congr_left fun t ht ↦ ?_
      have hteq : t.2 = q := of_decide_eq_true (List.mem_filter.mp ht).2
      rw [hteq]
    rw [Finset.sum_congr rfl hcongr]
    have hfib_gen : ∀ L : List Term, (∀ t ∈ L, t.2 ∈ S_all) →
        ∑ q ∈ S_all, ((L.filter fun t ↦ decide (t.2 = q)).map fun t ↦ t.1 * t.2).sum =
          (L.map fun t ↦ t.1 * t.2).sum := by
      intro L hL
      induction L with
      | nil => simp
      | cons hd tl ih =>
        have hhd_mem : hd.2 ∈ S_all := hL hd List.mem_cons_self
        have htl_mem : ∀ t ∈ tl, t.2 ∈ S_all := fun t ht ↦ hL t (List.mem_cons_of_mem _ ht)
        have hterm_eq : ∀ q ∈ S_all,
            (((hd :: tl).filter fun t ↦ decide (t.2 = q)).map fun t ↦ t.1 * t.2).sum =
              (if hd.2 = q then hd.1 * hd.2 else 0) +
                ((tl.filter fun t ↦ decide (t.2 = q)).map fun t ↦ t.1 * t.2).sum := by
          intro q _
          by_cases hq : hd.2 = q <;> simp [hq]
        rw [Finset.sum_congr rfl hterm_eq, Finset.sum_add_distrib, Finset.sum_ite_eq S_all hd.2,
          ite_eq_left hhd_mem, List.map_cons, List.sum_cons, ih htl_mem]
    exact hfib_gen (binTerms H) hterms_mem
  let ref :
      let _ := Classical.decEq (MvPolynomial (BinNode H ⊕ (Fin K × Fin K)) (ZMod 2))
      NSRefutation ((binF H).image (MvPolynomial.rename Sum.inl) ∪
        levelsPolys lvls ∪ extFieldAxioms 2 (levelsExtVars lvls)) :=
    let _ := Classical.decEq (MvPolynomial (BinNode H ⊕ (Fin K × Fin K)) (ZMod 2))
    { coeff := coeffFn
      sum_eq_one := by
        have hS_eq : ((binF H).image (MvPolynomial.rename Sum.inl) ∪
            levelsPolys lvls ∪ extFieldAxioms 2 (levelsExtVars lvls)) = S_all := by
          ext x
          simp only [S_all, F', E_all, R_all, Finset.mem_union, Finset.mem_image]
        rw [hS_eq, hfib]
        simp only [binTerms, List.map_append, List.sum_append,
          binBaseTerms_sum H, binAllStepTerms_sum H, binRootTerms_sum H]
        ring }
  let pf : ENSRefutation 2 (Fin K × Fin K) (binF H) :=
    { accuracy := 1
      one_le_accuracy := le_rfl
      levels := lvls
      one_le_levels := by dsimp only [lvls]; rw [binLvls_def]; exact le_rfl
      stratified := binLvls_stratified H
      refutation := ref }
  have href_deg : ref.degree ≤ 6 := by
    rw [NSRefutation.degree_le_iff]
    intro q _
    dsimp only [ref, coeffFn]
    rw [list_sum_mul, List.map_map]
    refine totalDegree_listSum_le ?_
    intro x hx
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hx
    have htf := List.mem_filter.mp ht
    have hteq : t.2 = q := of_decide_eq_true htf.2
    rw [← hteq]
    exact binTerms_deg_le H htf.1
  have hdeg6 : pf.degree ≤ 6 := href_deg
  let kLast : Fin K := ⟨K - 1, Nat.sub_lt hK zero_lt_one⟩
  let jLast : Fin (B kLast).arity := ⟨K - 1, by rw [binBlock_arity]; dsimp only [kLast]; omega⟩
  let j0 : Fin (B ⟨0, hK⟩).arity := ⟨0, by rw [binBlock_arity]; simp⟩
  let E0 := companionExtPoly (B ⟨0, hK⟩).g (B ⟨0, hK⟩).extVar j0
  let EK := companionExtPoly (B kLast).g (B kLast).extVar jLast
  have hE0_eval : ∀ w : BinNode H ⊕ (Fin K × Fin K) → ZMod 2,
      MvPolynomial.eval w E0 =
        (1 - w (Sum.inl ((allNodes H)[0]'hK))) *
          (1 - w (Sum.inr (⟨0, hK⟩, ⟨0, hK⟩)) *
            (1 - w (Sum.inl ((allNodes H)[0]'hK)))) := fun w ↦ by
    dsimp only [E0]
    have hg0 : (B ⟨0, hK⟩).g j0 =
        (1 : MvPolynomial (BinNode H ⊕ (Fin K × Fin K)) (ZMod 2)) -
          MvPolynomial.X (Sum.inl ((allNodes H)[0]'hK)) := rfl
    rw [companionExtPoly_h1, hg0, map_mul, map_sub, map_one, map_sub, map_one, MvPolynomial.eval_X]
    change (1 - w (Sum.inl ((allNodes H)[0]'hK))) *
        (1 - MvPolynomial.eval w (binP H ⟨0, hK⟩)) = _
    rw [binP_expand H ⟨0, hK⟩, Fin.sum_univ_one]
    simp only [map_mul, map_sub, map_one, MvPolynomial.eval_X]
    rfl
  have hEK_eval : ∀ w : BinNode H ⊕ (Fin K × Fin K) → ZMod 2,
      MvPolynomial.eval w EK =
        (1 - w (Sum.inl ((allNodes H)[K - 1]'kLast.isLt))) *
          (1 - ∑ j : Fin (kLast.1 + 1),
            w (Sum.inr (kLast, (⟨j.1, by dsimp only [kLast]; omega⟩ : Fin K))) *
              (1 - w (Sum.inl ((allNodes H)[j.1]'(by dsimp only [kLast]; omega))))) := fun w ↦ by
    dsimp only [EK]
    have hgK : (B kLast).g jLast =
        (1 : MvPolynomial (BinNode H ⊕ (Fin K × Fin K)) (ZMod 2)) -
          MvPolynomial.X (Sum.inl ((allNodes H)[K - 1]'kLast.isLt)) := rfl
    rw [companionExtPoly_h1, hgK, map_mul, map_sub, map_one, map_sub, map_one, MvPolynomial.eval_X]
    change (1 - w (Sum.inl ((allNodes H)[K - 1]'kLast.isLt))) *
        (1 - MvPolynomial.eval w (binP H kLast)) = _
    rw [binP_expand H kLast]
    simp only [map_sum, map_mul, map_sub, map_one, MvPolynomial.eval_X]
  have hE0_mem : E0 ∈ levelsPolys pf.levels := by
    have hm := hE_mem ⟨0, hK⟩ j0
    rcases Finset.mem_union.mp hm with hFE | hR
    · rcases Finset.mem_union.mp hFE with hF | hE
      · exact False.elim (by
          obtain ⟨f, _, heq⟩ := Finset.mem_image.mp hF
          have h0 : MvPolynomial.eval (Sum.elim (fun _ ↦ (0 : ZMod 2))
              (fun r ↦ if r = (⟨0, hK⟩, ⟨0, hK⟩) then 1 else 0)) E0 =
              MvPolynomial.eval (Sum.elim (fun _ ↦ (0 : ZMod 2))
              (fun _ ↦ (0 : ZMod 2))) E0 := by
            dsimp only [E0]; rw [← heq]; simp only [MvPolynomial.eval_rename]; rfl
          rw [hE0_eval, hE0_eval] at h0
          simp at h0)
      · exact hE
    · exact False.elim (by
        obtain ⟨r, _, heq⟩ := mem_extFieldAxioms_iff.mp hR
        have h0 : MvPolynomial.eval (Sum.elim (fun _ ↦ (0 : ZMod 2))
            (fun _ ↦ (0 : ZMod 2))) E0 = 0 := by
          dsimp only [E0]; rw [← heq, fieldAxiom_def]; simp
        rw [hE0_eval] at h0
        simp at h0)
  have hEK_mem : EK ∈ levelsPolys pf.levels := by
    have hm := hE_mem kLast jLast
    rcases Finset.mem_union.mp hm with hFE | hR
    · rcases Finset.mem_union.mp hFE with hF | hE
      · exact False.elim (by
          obtain ⟨f, _, heq⟩ := Finset.mem_image.mp hF
          have h0 : MvPolynomial.eval (Sum.elim (fun _ ↦ (0 : ZMod 2))
              (fun r ↦ if r = (kLast, kLast) then 1 else 0)) EK =
              MvPolynomial.eval (Sum.elim (fun _ ↦ (0 : ZMod 2))
              (fun _ ↦ (0 : ZMod 2))) EK := by
            dsimp only [EK]; rw [← heq]; simp only [MvPolynomial.eval_rename]; rfl
          rw [hEK_eval, hEK_eval] at h0
          simp only [Sum.elim_inl, Sum.elim_inr, sub_zero, one_mul, mul_one] at h0
          have hsum1 : (∑ j : Fin (kLast.1 + 1),
              (if ((kLast, ⟨j.1, by dsimp only [kLast]; omega⟩) : Fin K × Fin K) = (kLast, kLast)
                then (1 : ZMod 2) else 0)) = 1 := by
            have hk_lt : K - 1 < kLast.1 + 1 := by dsimp only [kLast]; omega
            rw [Finset.sum_eq_single ⟨K - 1, hk_lt⟩]
            · simp [kLast]
            · intro j _ hj
              have hne : ((kLast, ⟨j.1, by dsimp only [kLast]; omega⟩) : Fin K × Fin K) ≠
                  (kLast, kLast) := by
                intro h
                exact hj (Fin.ext (by simpa [kLast] using congrArg Fin.val (Prod.mk.inj h).2))
              simp [hne]
            · intro hk_mem; exact False.elim (hk_mem (Finset.mem_univ _))
          have hsum0 : (∑ j : Fin (kLast.1 + 1), (0 : ZMod 2)) = 0 := Finset.sum_const_zero
          rw [hsum1, hsum0, sub_self, sub_zero] at h0
          exact zero_ne_one h0)
      · exact hE
    · exact False.elim (by
        obtain ⟨r, _, heq⟩ := mem_extFieldAxioms_iff.mp hR
        have h0 : MvPolynomial.eval (Sum.elim (fun _ ↦ (0 : ZMod 2))
            (fun _ ↦ (0 : ZMod 2))) EK = 0 := by
          dsimp only [EK]; rw [← heq, fieldAxiom_def]; simp
        rw [hEK_eval] at h0
        simp at h0)
  have hE0_ne_EK : E0 ≠ EK := by
    intro heq
    let v : BinNode H ⊕ (Fin K × Fin K) → ZMod 2 :=
      Sum.elim (fun _ ↦ 0) (fun r ↦ if r = (⟨0, hK⟩, ⟨0, hK⟩) then 1 else 0)
    have hv := congrArg (MvPolynomial.eval v) heq
    rw [hE0_eval, hEK_eval] at hv
    have hk_ne0 : kLast ≠ ⟨0, hK⟩ := fun h ↦ by
      have := congrArg Fin.val h
      change K - 1 = 0 at this
      omega
    have hsum0 : (∑ j : Fin (kLast.1 + 1),
        v (Sum.inr (kLast, (⟨j.1, by dsimp only [kLast]; omega⟩ : Fin K))) *
          (1 - v (Sum.inl ((allNodes H)[j.1]'(by dsimp only [kLast]; omega))))) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by simp [v, Prod.ext_iff, hk_ne0]
    rw [hsum0] at hv
    simp [v] at hv
  have hext2 : 2 ≤ pf.extCard := by
    have hsub : {E0, EK} ⊆ levelsPolys pf.levels := by
      intro E hE
      rcases Finset.mem_insert.mp hE with rfl | h2
      · exact hE0_mem
      · rw [Finset.mem_singleton.mp h2]; exact hEK_mem
    have := Finset.card_le_card hsub
    rwa [Finset.card_pair hE0_ne_EK] at this
  have hexp_le2 : Real.exp ((1 : ℝ) / 2) ≤ (pf.extCard : ℝ) := by
    have hhalf : (1 / 2 : ℝ) < Real.exp (-1 / 2) := by
      linarith [Real.add_one_lt_exp (by norm_num : (-1 / 2 : ℝ) ≠ 0)]
    have hmul : (1 / 2 : ℝ) * Real.exp (1 / 2) < 1 := by
      calc (1 / 2 : ℝ) * Real.exp (1 / 2) < Real.exp (-1 / 2) * Real.exp (1 / 2) :=
            mul_lt_mul_of_pos_right hhalf (Real.exp_pos _)
        _ = Real.exp (-1 / 2 + 1 / 2) := (Real.exp_add _ _).symm
        _ = 1 := by norm_num
    have h2 : (2 : ℝ) ≤ (pf.extCard : ℝ) := by exact_mod_cast hext2
    linarith
  have hexp_acc : Real.exp ((pf.accuracy : ℝ) / 2) ≤ (pf.extCard : ℝ) := by
    have hacc1 : pf.accuracy = 1 := rfl
    rw [hacc1]; norm_num; exact hexp_le2
  exact ⟨Fin K × Fin K, pf, rfl, hdeg6, hexp_acc⟩

/-- Full obstruction for Corollary 2.6 (`arXiv:2301.10617v3`, `main.tex:358–362`):
without the size hypothesis $|\mathcal{E}| < e^{h / p}$, fixed-accuracy `UENS` simulation of
degree $O(p d)$ fails altogether. Over $\mathbb{F}_2$, the binary-tree implication system `binF 62`
contains all Boolean axioms and admits an accuracy-$1$, degree-$\le 6$ `ENSRefutation` `pf` (with
$e^{1/2} \le |\mathcal{E}|$), yet **no** `UENSRefutation` of `binF 62` (over any extension variable
type `τ'`) can simultaneously achieve `pf'.accuracy = pf.accuracy` and
`pf'.degree ≤ (2 + 3) * pf.degree`. -/
theorem errata_ens_to_uens_requires_card_bound :
    ∃ (σ : Type) (F : Finset (MvPolynomial σ (ZMod 2)))
      (τ : Type) (pf : ENSRefutation 2 τ F),
      HasBooleanAxioms F ∧ pf.accuracy = 1 ∧ pf.degree ≤ 6 ∧
      Real.exp ((pf.accuracy : ℝ) / 2) ≤ (pf.extCard : ℝ) ∧
      ∀ {τ' : Type*} (pf' : UENSRefutation 2 τ' F),
        pf'.accuracy = pf.accuracy → (2 + 3) * pf.degree < pf'.degree := by
  obtain ⟨τ, pf, hacc1, hdeg6, hexp⟩ := binENS_exists (by decide : 1 ≤ 62)
  refine ⟨BinNode 62, binF 62, τ, pf, binF_hasBooleanAxioms 62, hacc1, hdeg6, hexp, ?_⟩
  intro τ' pf' hacc'
  by_contra hle
  push Not at hle
  obtain ⟨ref, href_deg⟩ :=
    uens_h1_to_ns_two_deg (binF_hasBooleanAxioms 62) pf' (hacc'.trans hacc1)
  have href_60 : ref.degree ≤ 60 := href_deg.trans (by omega)
  let ω : Design (ZMod 2) (binF 62) 60 := patersonHewittDesign 62 60 (by decide)
  have hdeg_each : ∀ f ∈ binF 62, (ref.coeff f * f).totalDegree ≤ 60 := fun f hf ↦
    (ref.totalDegree_coeff_mul_le hf).trans href_60
  have heval1 : ω.eval (∑ f ∈ binF 62, ref.coeff f * f) = 1 := by
    rw [ref.sum_eq_one, ω.eval_one]
  rw [ω.eval_sum (binF 62) _ hdeg_each] at heval1
  have heval0 : ∑ f ∈ binF 62, ω.eval (ref.coeff f * f) = 0 := by
    refine Finset.sum_eq_zero fun f hf ↦ ?_
    rw [mul_comm]
    have hdeg' : (f * ref.coeff f).totalDegree ≤ 60 := by
      rw [mul_comm]; exact hdeg_each f hf
    exact ω.eval_mul_of_mem hf (ref.coeff f) hdeg'
  rw [heval0] at heval1
  exact zero_ne_one heval1

/-- Asymptotic obstruction for Corollary 2.6 (`arXiv:2301.10617v3`, `main.tex:358–362`):
for **every** constant `C : ℕ`, there is a Boolean-axiom system over $\mathbb{F}_2$ admitting an
accuracy-$1$, degree-$\le 6$ `ENSRefutation` `pf` (with $e^{1/2} \le |\mathcal{E}|$) such that
every accuracy-$1$ `UENSRefutation` `pf'` has `C * pf.degree < pf'.degree`. -/
theorem errata_ens_to_uens_requires_card_bound_all_const (C : ℕ) :
    ∃ (σ : Type) (F : Finset (MvPolynomial σ (ZMod 2)))
      (τ : Type) (pf : ENSRefutation 2 τ F),
      HasBooleanAxioms F ∧ pf.accuracy = 1 ∧ pf.degree ≤ 6 ∧
      Real.exp ((pf.accuracy : ℝ) / 2) ≤ (pf.extCard : ℝ) ∧
      ∀ {τ' : Type*} (pf' : UENSRefutation 2 τ' F),
        pf'.accuracy = pf.accuracy → C * pf.degree < pf'.degree := by
  let H := 12 * C + 2
  obtain ⟨τ, pf, hacc1, hdeg6, hexp⟩ := binENS_exists (by omega : 1 ≤ H)
  refine ⟨BinNode H, binF H, τ, pf, binF_hasBooleanAxioms H, hacc1, hdeg6, hexp, ?_⟩
  intro τ' pf' hacc'
  by_contra hle
  push Not at hle
  obtain ⟨ref, href_deg⟩ :=
    uens_h1_to_ns_two_deg (binF_hasBooleanAxioms H) pf' (hacc'.trans hacc1)
  have hmul_le : 2 * (C * pf.degree) ≤ 12 * C := by
    calc 2 * (C * pf.degree) = C * (2 * pf.degree) := by ring
      _ ≤ C * (2 * 6) := Nat.mul_le_mul_left C (by omega)
      _ = 12 * C := by ring
  have href_deg' : ref.degree ≤ 12 * C := href_deg.trans (by omega)
  let ω : Design (ZMod 2) (binF H) (12 * C) :=
    patersonHewittDesign H (12 * C) (by dsimp only [H]; omega)
  have hdeg_each : ∀ f ∈ binF H, (ref.coeff f * f).totalDegree ≤ 12 * C := fun f hf ↦
    (ref.totalDegree_coeff_mul_le hf).trans href_deg'
  have heval1 : ω.eval (∑ f ∈ binF H, ref.coeff f * f) = 1 := by
    rw [ref.sum_eq_one, ω.eval_one]
  rw [ω.eval_sum (binF H) _ hdeg_each] at heval1
  have heval0 : ∑ f ∈ binF H, ω.eval (ref.coeff f * f) = 0 := by
    refine Finset.sum_eq_zero fun f hf ↦ ?_
    rw [mul_comm (ref.coeff f) f]
    have hdeg' : (f * ref.coeff f).totalDegree ≤ 12 * C := by
      rw [mul_comm]; exact hdeg_each f hf
    exact ω.eval_mul_of_mem hf (ref.coeff f) hdeg'
  rw [heval0] at heval1
  exact zero_ne_one heval1

end BinaryTreeENS

end Papers.arxiv_2301_10617
