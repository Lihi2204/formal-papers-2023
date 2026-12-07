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

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.List.TFAE
public import Papers.arxiv_2302_10538.Bilabelled
public import Papers.arxiv_2302_10538.Defs
public import Papers.arxiv_2302_10538.LPlusQuantumGraphs
public import Papers.arxiv_2302_10538.MTLogic
public import Papers.arxiv_2302_10538.MWLAlgorithm

import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.TFAE
import Papers.arxiv_2302_10538.HomIndist

/-!
# $\mathsf{mwl}$ Coloring, $\mathsf{M}^t$-Logic, and $\mathcal{L}_t^+$-Homomorphism
Indistinguishability

Formalizes Theorem 5.3 (`thm:l+logic-global`) and Theorem 5.4 (`thm:l+logic`) from Section 5
(`sec:polytime`) of `final-theoretics.tex` (`arXiv:2302.10538v3`) under standard Lean axioms:
* `mwlColorInf_eq_tfae` (Theorem 5.4 / `thm:l+logic`): local three-way equivalence between
  stabilized $\mathsf{mwl}$ colors, $\mathcal{L}_t^+$-homomorphism tensor equality, and
  $\mathsf{M}^t$-formula equivalence.
* `mwlEquiv_homIndist_mtEquiv_tfae` (Theorem 5.3 / `thm:l+logic-global`): global three-way
  equivalence between $t$-dimensional $\mathsf{mwl}$, homomorphism indistinguishability over
  $\mathcal{L}_t^+$, and $\mathsf{M}^t$-sentence equivalence.
* `lasserrePlusEquiv_mwl_mt_tfae`: equivalence of level-$t$ Lasserre feasibility with
  non-negativity constraints, $\mathsf{mwl}$, $\mathcal{L}_t^+$-homomorphism indistinguishability,
  and $\mathsf{M}^t$-equivalence.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2302_10538

open SimpleGraph

section LocalAndGlobalEquiv

private lemma homTensor_eq_of_isAtomic {t : ℕ} {V W : Type*} [DecidableEq V] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    {F : BilabelledGraph t t} (hF : IsAtomic F) {r s : Fin t → V} {u v : Fin t → W}
    (hrel : relMatMWL G (concatTuple r s) = relMatMWL H (concatTuple u v)) :
    F.homTensor G r s = F.homTensor H u v := by
  classical
  have hsrt : SameRelType G H (concatTuple r s) (concatTuple u v) := relMatMWL_eq_iff.mp hrel
  let idx (x : F.Vertex) : Fin (2 * t) :=
    if hi : ∃ i, F.inLabel i = x then joinFin t (.inl hi.choose)
    else joinFin t (.inr (Or.resolve_left (hF x) (by simpa [Set.mem_range] using hi)).choose)
  have hval_G (h : F.graph.Hom G) (hi : ∀ i, h (F.inLabel i) = r i)
      (ho : ∀ j, h (F.outLabel j) = s j) (x : F.Vertex) : h x = concatTuple r s (idx x) := by
    dsimp only [idx]; split_ifs with h1
    · rw [concatTuple_inl, ← hi, h1.choose_spec]
    · rw [concatTuple_inr, ← ho,
        (Or.resolve_left (hF x) (by simpa [Set.mem_range] using h1)).choose_spec]
  have hval_H (h : F.graph.Hom H) (hi : ∀ i, h (F.inLabel i) = u i)
      (ho : ∀ j, h (F.outLabel j) = v j) (x : F.Vertex) : h x = concatTuple u v (idx x) := by
    dsimp only [idx]; split_ifs with h1
    · rw [concatTuple_inl, ← hi, h1.choose_spec]
    · rw [concatTuple_inr, ← ho,
        (Or.resolve_left (hF x) (by simpa [Set.mem_range] using h1)).choose_spec]
  rw [BilabelledGraph.homTensor_apply, BilabelledGraph.homTensor_apply]
  congr 1; refine Nat.card_congr ?_
  refine
    { toFun := fun ⟨h, hi, ho⟩ ↦
        ⟨⟨fun x ↦ concatTuple u v (idx x), fun {a b} hab ↦ (hsrt (idx a) (idx b)).2.mp
          (by rw [← hval_G h hi ho a, ← hval_G h hi ho b]; exact h.map_adj hab)⟩,
          fun i ↦ ((hsrt (idx (F.inLabel i)) (joinFin t (.inl i))).1.mp
            (by rw [← hval_G h hi ho, hi, concatTuple_inl])).trans (concatTuple_inl u v i),
          fun j ↦ ((hsrt (idx (F.outLabel j)) (joinFin t (.inr j))).1.mp
            (by rw [← hval_G h hi ho, ho, concatTuple_inr])).trans (concatTuple_inr u v j)⟩
      invFun := fun ⟨h, hi, ho⟩ ↦
        ⟨⟨fun x ↦ concatTuple r s (idx x), fun {a b} hab ↦ (hsrt (idx a) (idx b)).2.mpr
          (by rw [← hval_H h hi ho a, ← hval_H h hi ho b]; exact h.map_adj hab)⟩,
          fun i ↦ ((hsrt (idx (F.inLabel i)) (joinFin t (.inl i))).1.mpr
            (by rw [← hval_H h hi ho, hi, concatTuple_inl])).trans (concatTuple_inl r s i),
          fun j ↦ ((hsrt (idx (F.outLabel j)) (joinFin t (.inr j))).1.mpr
            (by rw [← hval_H h hi ho, ho, concatTuple_inr])).trans (concatTuple_inr r s j)⟩
      left_inv := fun ⟨h, hi, ho⟩ ↦ by ext x; exact (hval_G h hi ho x).symm
      right_inv := fun ⟨h, hi, ho⟩ ↦ by ext x; exact (hval_H h hi ho x).symm }

private lemma homTensor_eq_of_mwlColorInf_eq {t : ℕ} {V W : Type*} [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W] {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] {F : BilabelledGraph t t} (hF : InLasserrePlus t F) :
    ∀ {r s : Fin t → V} {u v : Fin t → W},
      mwlColorInf G t r s = mwlColorInf H t u v → F.homTensor G r s = F.homTensor H u v := by
  induction hF with
  | atomic hA => intro r s u v h; exact homTensor_eq_of_isAtomic hA (congrFun h 0)
  | parallel _ _ ih1 ih2 =>
    intro r s u v h; simp [BilabelledGraph.homTensor_parallel, ih1 h, ih2 h]
  | iso e _ ih =>
    intro r s u v h; rw [← e.homTensor_eq G, ← e.homTensor_eq H]; exact ih h
  | permAct σ _ ih =>
    intro r s u v h
    have h1 : mwlColorInf G t (permLeft σ⁻¹ r s) (permRight σ⁻¹ r s) =
        mwlColorInf H t (permLeft σ⁻¹ u v) (permRight σ⁻¹ u v) := mwlColorInf_eq_iff.mpr fun k ↦ by
      have hk := congrFun (congrArg Prod.fst (congrFun h (k + 1))) σ⁻¹
      simpa [mwlColorInf_apply, mwlColor_succ, mwlHalfColor_apply] using hk
    rw [BilabelledGraph.homTensor_permAct, BilabelledGraph.homTensor_permAct,
      permActMatrix_apply, permActMatrix_apply]
    have hL₁ : (splitLeft fun k ↦ concatTuple r s (σ⁻¹ k)) = permLeft σ⁻¹ r s :=
      funext fun i ↦ by rw [splitLeft_apply, permLeft_apply]
    have hR₁ : (splitRight fun k ↦ concatTuple r s (σ⁻¹ k)) = permRight σ⁻¹ r s :=
      funext fun i ↦ by rw [splitRight_apply, permRight_apply]
    have hL₂ : (splitLeft fun k ↦ concatTuple u v (σ⁻¹ k)) = permLeft σ⁻¹ u v :=
      funext fun i ↦ by rw [splitLeft_apply, permLeft_apply]
    have hR₂ : (splitRight fun k ↦ concatTuple u v (σ⁻¹ k)) = permRight σ⁻¹ u v :=
      funext fun i ↦ by rw [splitRight_apply, permRight_apply]
    rw [hL₁, hR₁, hL₂, hR₂]
    exact ih h1
  | series _ _ ih1 ih2 =>
    intro r s u v h
    let R := (Fintype.card V) ^ (2 * t) + (Fintype.card W) ^ (2 * t)
    have hbag := congrArg Prod.snd (congrFun h (R + 1))
    simp only [mwlColorInf_apply, mwlColor_succ] at hbag
    obtain ⟨π, hπ⟩ := exists_equiv_of_map_univ_eq _ _ hbag
    have hinf (x : Fin t → V) :
        mwlColorInf G t r x = mwlColorInf H t u (π x) ∧
          mwlColorInf G t x s = mwlColorInf H t (π x) v := by
      have h1 := congrFun (congrArg Prod.fst (hπ x)) 1
      have h2 := congrFun (congrArg Prod.snd (hπ x)) 1
      simp only [mwlHalfColor_apply, permLeft_one, permRight_one] at h1 h2
      exact ⟨(mwlColorInf_eq_iff_bound t).mpr h1, (mwlColorInf_eq_iff_bound t).mpr h2⟩
    rw [BilabelledGraph.homTensor_series, BilabelledGraph.homTensor_series,
      Matrix.mul_apply, Matrix.mul_apply]
    exact Fintype.sum_equiv π _ _ fun x ↦ by rw [ih1 (hinf x).1, ih2 (hinf x).2]

private def swapYZFun (t : ℕ) (k : Fin (3 * t)) : Fin (3 * t) :=
  if h1 : k.1 < t then k
  else if h2 : k.1 < 2 * t then ⟨k.1 + t, by omega⟩
  else ⟨k.1 - t, by have := k.isLt; omega⟩

private lemma swapYZFun_invol (t : ℕ) (k : Fin (3 * t)) : swapYZFun t (swapYZFun t k) = k := by
  have hk := k.isLt
  by_cases h1 : k.1 < t
  · simp [swapYZFun, h1]
  · by_cases h2 : k.1 < 2 * t
    · have ha : swapYZFun t k = ⟨k.1 + t, by omega⟩ := by simp [swapYZFun, h1, h2]
      rw [ha]; apply Fin.ext; dsimp only [swapYZFun]; split_ifs <;> dsimp only at * <;> omega
    · have ha : swapYZFun t k = ⟨k.1 - t, by omega⟩ := by simp [swapYZFun, h1, h2]
      rw [ha]; apply Fin.ext; dsimp only [swapYZFun]; split_ifs <;> dsimp only at * <;> omega

private def swapYZ (t : ℕ) : Equiv.Perm (Fin (3 * t)) :=
  ⟨swapYZFun t, swapYZFun t, swapYZFun_invol t, swapYZFun_invol t⟩

private def swapXZFun (t : ℕ) (k : Fin (3 * t)) : Fin (3 * t) :=
  if h1 : k.1 < t then ⟨k.1 + 2 * t, by omega⟩
  else if h2 : k.1 < 2 * t then k
  else ⟨k.1 - 2 * t, by have := k.isLt; omega⟩

private lemma swapXZFun_invol (t : ℕ) (k : Fin (3 * t)) : swapXZFun t (swapXZFun t k) = k := by
  have hk := k.isLt
  by_cases h1 : k.1 < t
  · have ha : swapXZFun t k = ⟨k.1 + 2 * t, by omega⟩ := by simp [swapXZFun, h1]
    rw [ha]; apply Fin.ext; dsimp only [swapXZFun]; split_ifs <;> dsimp only at * <;> omega
  · by_cases h2 : k.1 < 2 * t
    · simp [swapXZFun, h1, h2]
    · have ha : swapXZFun t k = ⟨k.1 - 2 * t, by omega⟩ := by simp [swapXZFun, h1, h2]
      rw [ha]; apply Fin.ext; dsimp only [swapXZFun]; split_ifs <;> dsimp only at * <;> omega

private def swapXZ (t : ℕ) : Equiv.Perm (Fin (3 * t)) :=
  ⟨swapXZFun t, swapXZFun t, swapXZFun_invol t, swapXZFun_invol t⟩

private lemma swapYZ_canonicalX (t : ℕ) (i : Fin t) : swapYZ t (canonicalX t i) = canonicalX t i :=
  Fin.ext (by simp [swapYZ, swapYZFun, i.isLt])
private lemma swapYZ_canonicalY (t : ℕ) (i : Fin t) : swapYZ t (canonicalY t i) = canonicalZ t i :=
  Fin.ext (by
    have hi := i.isLt
    simp [swapYZ, swapYZFun, show ¬ t + i.1 < t by omega, show t + i.1 < 2 * t by omega]; omega)
private lemma swapXZ_canonicalX (t : ℕ) (i : Fin t) : swapXZ t (canonicalX t i) = canonicalZ t i :=
  Fin.ext (by simp [swapXZ, swapXZFun, i.isLt]; omega)
private lemma swapXZ_canonicalY (t : ℕ) (i : Fin t) : swapXZ t (canonicalY t i) = canonicalY t i :=
  Fin.ext (by
    have hi := i.isLt
    simp [swapXZ, swapXZFun, show ¬ t + i.1 < t by omega, show t + i.1 < 2 * t by omega])

private lemma freeVars_rename_swapYZ {t : ℕ} {φ : MTFormula t}
    (hφ : ∀ k ∈ φ.freeVars, k.1 < 2 * t) :
    (φ.rename (swapYZ t)).freeVars ⊆
      Finset.univ.image (canonicalX t) ∪ Finset.univ.image (canonicalZ t) := by
  intro k hk; rw [MTFormula.freeVars_rename] at hk
  obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hk
  rcases Finset.mem_union.mp ((mem_image_canonicalXY_iff m).mpr (hφ m hm)) with hm | hm <;>
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hm
  · rw [swapYZ_canonicalX]
    exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
  · rw [swapYZ_canonicalY]
    exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))

private lemma freeVars_rename_swapXZ {t : ℕ} {φ : MTFormula t}
    (hφ : ∀ k ∈ φ.freeVars, k.1 < 2 * t) :
    (φ.rename (swapXZ t)).freeVars ⊆
      Finset.univ.image (canonicalZ t) ∪ Finset.univ.image (canonicalY t) := by
  intro k hk; rw [MTFormula.freeVars_rename] at hk
  obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hk
  rcases Finset.mem_union.mp ((mem_image_canonicalXY_iff m).mpr (hφ m hm)) with hm | hm <;>
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hm
  · rw [swapXZ_canonicalX]
    exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
  · rw [swapXZ_canonicalY]
    exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))

private lemma eval_rename_swapYZ {t : ℕ} (ht : 1 ≤ t) {V : Type*} (G : SimpleGraph V)
    {φ : MTFormula t} (hφ : ∀ k ∈ φ.freeVars, k.1 < 2 * t) (r w s : Fin t → V) :
    (φ.rename (swapYZ t)).Eval G (assignTuple (canonicalZ t) w (padAssign2t ht r s)) ↔
      φ.Eval G (padAssign2t ht r w) := by
  rw [MTFormula.eval_rename]
  refine MTFormula.eval_eq_of_eq_on_freeVars fun k hk ↦ ?_
  rcases Finset.mem_union.mp ((mem_image_canonicalXY_iff k).mpr (hφ k hk)) with h | h <;>
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h
  · simp only [Function.comp_apply, swapYZ_canonicalX]
    rw [assignTuple_apply_of_notMem _ _ _ (Set.disjoint_left.mp (disjoint_canonicalX_canonicalZ t)
      (Set.mem_range_self i))]
    exact (congrFun (padAssign2t_comp_canonicalX ht r s) i).trans
      (congrFun (padAssign2t_comp_canonicalX ht r w) i).symm
  · simp only [Function.comp_apply, swapYZ_canonicalY, assignTuple_apply_self]
    exact (congrFun (padAssign2t_comp_canonicalY ht r w) i).symm

private lemma eval_rename_swapXZ {t : ℕ} (ht : 1 ≤ t) {V : Type*} (G : SimpleGraph V)
    {φ : MTFormula t} (hφ : ∀ k ∈ φ.freeVars, k.1 < 2 * t) (r w s : Fin t → V) :
    (φ.rename (swapXZ t)).Eval G (assignTuple (canonicalZ t) w (padAssign2t ht r s)) ↔
      φ.Eval G (padAssign2t ht w s) := by
  rw [MTFormula.eval_rename]
  refine MTFormula.eval_eq_of_eq_on_freeVars fun k hk ↦ ?_
  rcases Finset.mem_union.mp ((mem_image_canonicalXY_iff k).mpr (hφ k hk)) with h | h <;>
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h
  · simp only [Function.comp_apply, swapXZ_canonicalX, assignTuple_apply_self]
    exact (congrFun (padAssign2t_comp_canonicalX ht w s) i).symm
  · simp only [Function.comp_apply, swapXZ_canonicalY]
    rw [assignTuple_apply_of_notMem _ _ _ (Set.disjoint_left.mp (disjoint_canonicalY_canonicalZ t)
      (Set.mem_range_self i))]
    exact (congrFun (padAssign2t_comp_canonicalY ht r s) i).trans
      (congrFun (padAssign2t_comp_canonicalY ht w s) i).symm

private def extendPerm2t (t : ℕ) (σ : Equiv.Perm (Fin (2 * t))) : Equiv.Perm (Fin (3 * t)) where
  toFun k := if hk : k.1 < 2 * t then ⟨(σ ⟨k.1, hk⟩).1, by omega⟩ else k
  invFun k := if hk : k.1 < 2 * t then ⟨(σ⁻¹ ⟨k.1, hk⟩).1, by omega⟩ else k
  left_inv k := by
    dsimp only; by_cases hk : k.1 < 2 * t
    · simp [hk, (σ ⟨k.1, hk⟩).isLt]
    · simp [hk]
  right_inv k := by
    dsimp only; by_cases hk : k.1 < 2 * t
    · simp [hk]
    · simp [hk]

private def listAnd {t : ℕ} (ht : 1 ≤ t) : List (MTFormula t) → MTFormula t
  | [] => .eq (canonicalX t ⟨0, ht⟩) (canonicalX t ⟨0, ht⟩)
  | φ :: l => .and φ (listAnd ht l)

private lemma listAnd_freeVars_lt {t : ℕ} (ht : 1 ≤ t) {l : List (MTFormula t)}
    (hl : ∀ φ ∈ l, ∀ k ∈ φ.freeVars, k.1 < 2 * t) :
    ∀ k ∈ (listAnd ht l).freeVars, k.1 < 2 * t := by
  induction l with
  | nil => intro k hk; simp only [listAnd, MTFormula.freeVars_eq, Finset.mem_insert,
      Finset.mem_singleton, or_self] at hk; subst hk; simp; omega
  | cons φ l ih =>
    intro k hk; simp only [listAnd, MTFormula.freeVars_and, Finset.mem_union] at hk
    rcases hk with hk | hk
    · exact hl φ (List.mem_cons_self) k hk
    · exact ih (fun ψ hψ ↦ hl ψ (List.mem_cons_of_mem _ hψ)) k hk

private lemma listAnd_eval {t : ℕ} (ht : 1 ≤ t) {V : Type*} (G : SimpleGraph V)
    (l : List (MTFormula t)) (a : Fin (3 * t) → V) :
    (listAnd ht l).Eval G a ↔ ∀ φ ∈ l, φ.Eval G a := by
  induction l with
  | nil => simp [listAnd]
  | cons φ l ih => simp [listAnd, ih]

private lemma eval_rename_extendPerm2t {t : ℕ} (ht : 1 ≤ t) {U : Type*} (K : SimpleGraph U)
    (σ : Equiv.Perm (Fin (2 * t))) {φ : MTFormula t}
    (hφ : ∀ i ∈ φ.freeVars, i.1 < 2 * t) (a b : Fin t → U) :
    (φ.rename (extendPerm2t t σ)).Eval K (padAssign2t ht a b) ↔
      φ.Eval K (padAssign2t ht (permLeft σ a b) (permRight σ a b)) := by
  rw [MTFormula.eval_rename]
  refine MTFormula.eval_eq_of_eq_on_freeVars fun m hm ↦ ?_
  have hm2 := hφ m hm
  simp only [Function.comp_apply, extendPerm2t, Equiv.coe_fn_mk, dite_eq_left hm2]
  rw [padAssign2t_apply_of_lt ht a b (σ ⟨m.1, hm2⟩).isLt,
    padAssign2t_apply_of_lt ht (permLeft σ a b) (permRight σ a b) hm2,
    ← concatTuple_permLeft_permRight]

private lemma exists_mwlColor_mtFormula {t : ℕ} (ht : 1 ≤ t) {V W : Type*}
    [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    (G : SimpleGraph V) (H : SimpleGraph W) [DecidableRel G.Adj] [DecidableRel H.Adj] :
    ∀ (k : ℕ) (c : MWLColor t k), ∃ φ : MTFormula t, (∀ i ∈ φ.freeVars, i.1 < 2 * t) ∧
      (∀ r s : Fin t → V, φ.Eval G (padAssign2t ht r s) ↔ mwlColor G t k r s = c) ∧
      (∀ u v : Fin t → W, φ.Eval H (padAssign2t ht u v) ↔ mwlColor H t k u v = c) := by
  classical
  intro k; induction k with
  | zero =>
    intro c
    let in2t (i : Fin (2 * t)) : Fin (3 * t) := ⟨i.1, by omega⟩
    let atomEq (b : Bool) (i j : Fin (2 * t)) : MTFormula t :=
      if b then .eq (in2t i) (in2t j) else .not (.eq (in2t i) (in2t j))
    let atomAdj (b : Bool) (i j : Fin (2 * t)) : MTFormula t :=
      if b then .adj (in2t i) (in2t j) else .not (.adj (in2t i) (in2t j))
    let fs : List (MTFormula t) :=
      (Finset.univ : Finset (Fin (2 * t) × Fin (2 * t))).toList.flatMap fun p ↦
        [atomEq (c p.1 p.2).1 p.1 p.2, atomAdj (c p.1 p.2).2 p.1 p.2]
    refine ⟨listAnd ht fs, listAnd_freeVars_lt ht fun ψ hψ ↦ ?_, ?_, ?_⟩
    · simp only [fs, List.mem_flatMap, Finset.mem_toList, Finset.mem_univ, true_and,
        List.mem_cons, List.not_mem_nil, or_false] at hψ
      rcases hψ with ⟨p, rfl | rfl⟩ <;> intro k hk
      · have hfv : (atomEq (c p.1 p.2).1 p.1 p.2).freeVars ⊆ {in2t p.1, in2t p.2} := by
          cases (c p.1 p.2).1 <;> simp [atomEq]
        rcases Finset.mem_insert.mp (hfv hk) with rfl | h2
        · exact p.1.isLt
        · rw [Finset.mem_singleton.mp h2]; exact p.2.isLt
      · have hfv : (atomAdj (c p.1 p.2).2 p.1 p.2).freeVars ⊆ {in2t p.1, in2t p.2} := by
          cases (c p.1 p.2).2 <;> simp [atomAdj]
        rcases Finset.mem_insert.mp (hfv hk) with rfl | h2
        · exact p.1.isLt
        · rw [Finset.mem_singleton.mp h2]; exact p.2.isLt
    · intro r s; rw [listAnd_eval, mwlColor_zero]
      have h1 (i j : Fin (2 * t)) :
          (atomEq (c i j).1 i j).Eval G (padAssign2t ht r s) ↔
            decide (concatTuple r s i = concatTuple r s j) = (c i j).1 := by
        have hi := padAssign2t_apply_of_lt ht r s (k := in2t i) i.isLt
        have hj := padAssign2t_apply_of_lt ht r s (k := in2t j) j.isLt
        cases (c i j).1 <;> simp [atomEq, in2t, hi, hj]
      have h2 (i j : Fin (2 * t)) :
          (atomAdj (c i j).2 i j).Eval G (padAssign2t ht r s) ↔
            decide (G.Adj (concatTuple r s i) (concatTuple r s j)) = (c i j).2 := by
        have hi := padAssign2t_apply_of_lt ht r s (k := in2t i) i.isLt
        have hj := padAssign2t_apply_of_lt ht r s (k := in2t j) j.isLt
        cases (c i j).2 <;> simp [atomAdj, in2t, hi, hj]
      simp only [fs, List.mem_flatMap, Finset.mem_toList, Finset.mem_univ, true_and,
        List.mem_cons, List.not_mem_nil, or_false]
      constructor
      · intro h; refine Matrix.ext fun i j ↦ Prod.ext ?_ ?_
        · exact (h1 i j).mp (h _ ⟨(i, j), Or.inl rfl⟩)
        · exact (h2 i j).mp (h _ ⟨(i, j), Or.inr rfl⟩)
      · rintro rfl _ ⟨p, rfl | rfl⟩
        · exact (h1 p.1 p.2).mpr rfl
        · exact (h2 p.1 p.2).mpr rfl
    · intro u v; rw [listAnd_eval, mwlColor_zero]
      have h1 (i j : Fin (2 * t)) :
          (atomEq (c i j).1 i j).Eval H (padAssign2t ht u v) ↔
            decide (concatTuple u v i = concatTuple u v j) = (c i j).1 := by
        have hi := padAssign2t_apply_of_lt ht u v (k := in2t i) i.isLt
        have hj := padAssign2t_apply_of_lt ht u v (k := in2t j) j.isLt
        cases (c i j).1 <;> simp [atomEq, in2t, hi, hj]
      have h2 (i j : Fin (2 * t)) :
          (atomAdj (c i j).2 i j).Eval H (padAssign2t ht u v) ↔
            decide (H.Adj (concatTuple u v i) (concatTuple u v j)) = (c i j).2 := by
        have hi := padAssign2t_apply_of_lt ht u v (k := in2t i) i.isLt
        have hj := padAssign2t_apply_of_lt ht u v (k := in2t j) j.isLt
        cases (c i j).2 <;> simp [atomAdj, in2t, hi, hj]
      simp only [fs, List.mem_flatMap, Finset.mem_toList, Finset.mem_univ, true_and,
        List.mem_cons, List.not_mem_nil, or_false]
      constructor
      · intro h; refine Matrix.ext fun i j ↦ Prod.ext ?_ ?_
        · exact (h1 i j).mp (h _ ⟨(i, j), Or.inl rfl⟩)
        · exact (h2 i j).mp (h _ ⟨(i, j), Or.inr rfl⟩)
      · rintro rfl _ ⟨p, rfl | rfl⟩
        · exact (h1 p.1 p.2).mpr rfl
        · exact (h2 p.1 p.2).mpr rfl
  | succ k ih =>
    have hhalf (h : MWLHalfColor t k) : ∃ ψ : MTFormula t, (∀ i ∈ ψ.freeVars, i.1 < 2 * t) ∧
        (∀ r s : Fin t → V, ψ.Eval G (padAssign2t ht r s) ↔ mwlHalfColor G t k r s = h) ∧
        (∀ u v : Fin t → W, ψ.Eval H (padAssign2t ht u v) ↔ mwlHalfColor H t k u v = h) := by
      have : Finite (Equiv.Perm (Fin (2 * t))) :=
        Finite.of_injective (fun σ : Equiv.Perm (Fin (2 * t)) ↦ (σ : Fin (2 * t) → Fin (2 * t)))
          DFunLike.coe_injective
      let _ := Fintype.ofFinite (Equiv.Perm (Fin (2 * t)))
      let ψσ (σ : Equiv.Perm (Fin (2 * t))) : MTFormula t :=
        (ih (h σ)).choose.rename (extendPerm2t t σ)
      have hψσ_fv (σ : Equiv.Perm (Fin (2 * t))) : ∀ i ∈ (ψσ σ).freeVars, i.1 < 2 * t := by
        intro i hi; rw [MTFormula.freeVars_rename] at hi
        obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hi
        have hm2 := (ih (h σ)).choose_spec.1 m hm
        simp only [extendPerm2t, Equiv.coe_fn_mk, dite_eq_left hm2]
        exact (σ ⟨m.1, hm2⟩).isLt
      refine ⟨listAnd ht (Finset.univ.toList.map ψσ), listAnd_freeVars_lt ht ?_, ?_, ?_⟩
      · intro φ hφ; obtain ⟨σ, _, rfl⟩ := List.mem_map.mp hφ; exact hψσ_fv σ
      · intro r s; rw [listAnd_eval]
        simp only [List.mem_map, Finset.mem_toList, Finset.mem_univ, true_and,
          forall_exists_index, forall_apply_eq_imp_iff]
        constructor
        · intro hall; funext σ
          exact ((ih (h σ)).choose_spec.2.1 _ _).mp
            ((eval_rename_extendPerm2t ht G σ (ih (h σ)).choose_spec.1 r s).mp (hall σ))
        · rintro rfl σ
          exact (eval_rename_extendPerm2t ht G σ (ih _).choose_spec.1 r s).mpr
            (((ih _).choose_spec.2.1 _ _).mpr rfl)
      · intro u v; rw [listAnd_eval]
        simp only [List.mem_map, Finset.mem_toList, Finset.mem_univ, true_and,
          forall_exists_index, forall_apply_eq_imp_iff]
        constructor
        · intro hall; funext σ
          exact ((ih (h σ)).choose_spec.2.2 _ _).mp
            ((eval_rename_extendPerm2t ht H σ (ih (h σ)).choose_spec.1 u v).mp (hall σ))
        · rintro rfl σ
          exact (eval_rename_extendPerm2t ht H σ (ih _).choose_spec.1 u v).mpr
            (((ih _).choose_spec.2.2 _ _).mpr rfl)
    intro c
    let h₀ := c.1; let M := c.2
    obtain ⟨ψ₀, hψ₀_fv, hψ₀_G, hψ₀_H⟩ := hhalf h₀
    let P : Finset (MWLHalfColor t k × MWLHalfColor t k) :=
      M.toFinset ∪
        Finset.univ.image (fun p : (Fin t → V) × (Fin t → V) × (Fin t → V) ↦
          (mwlHalfColor G t k p.1 p.2.1, mwlHalfColor G t k p.2.1 p.2.2)) ∪
        Finset.univ.image (fun q : (Fin t → W) × (Fin t → W) × (Fin t → W) ↦
          (mwlHalfColor H t k q.1 q.2.1, mwlHalfColor H t k q.2.1 q.2.2))
    let pairCnt (m : ℕ) (a b : MWLHalfColor t k) : MTFormula t :=
      let ψa := (hhalf a).choose; let ψb := (hhalf b).choose
      MTFormula.count m (canonicalX t) (canonicalZ t) (canonicalY t)
        (disjoint_canonicalX_canonicalZ t) (disjoint_canonicalY_canonicalZ t).symm
        (ψa.rename (swapYZ t)) (ψb.rename (swapXZ t))
        (freeVars_rename_swapYZ (hhalf a).choose_spec.1)
        (freeVars_rename_swapXZ (hhalf b).choose_spec.1)
    let pairEq (p : MWLHalfColor t k × MWLHalfColor t k) : MTFormula t :=
      .and (pairCnt (M.count p) p.1 p.2) (.not (pairCnt (M.count p + 1) p.1 p.2))
    have hpairCnt_fv (m : ℕ) (a b : MWLHalfColor t k) :
        ∀ i ∈ (pairCnt m a b).freeVars, i.1 < 2 * t := fun i hi ↦
      (mem_image_canonicalXY_iff i).mp (MTFormula.count_freeVars_subset _ _ _ _ _ _ _ _ _ _ hi)
    have hpairEq_G (p : MWLHalfColor t k × MWLHalfColor t k) (r s : Fin t → V) :
        (pairEq p).Eval G (padAssign2t ht r s) ↔
          (Finset.univ.val.map fun w : Fin t → V ↦
            (mwlHalfColor G t k r w, mwlHalfColor G t k w s)).count p = M.count p := by
      simp only [pairEq, MTFormula.eval_and, MTFormula.eval_not, pairCnt,
        mt_eval_count_iff_card_filter, eval_rename_swapYZ ht G (hhalf p.1).choose_spec.1,
        eval_rename_swapXZ ht G (hhalf p.2).choose_spec.1,
        (hhalf p.1).choose_spec.2.1, (hhalf p.2).choose_spec.2.1]
      have hcard : (Finset.univ.filter fun w : Fin t → V ↦
          mwlHalfColor G t k r w = p.1 ∧ mwlHalfColor G t k w s = p.2).card =
          (Finset.univ.val.map fun w : Fin t → V ↦
            (mwlHalfColor G t k r w, mwlHalfColor G t k w s)).count p := by
        rw [count_map_univ]
        exact congrArg Finset.card (Finset.filter_congr fun w _ ↦ by simp [Prod.ext_iff])
      rw [hcard]; omega
    have hpairEq_H (p : MWLHalfColor t k × MWLHalfColor t k) (u v : Fin t → W) :
        (pairEq p).Eval H (padAssign2t ht u v) ↔
          (Finset.univ.val.map fun w : Fin t → W ↦
            (mwlHalfColor H t k u w, mwlHalfColor H t k w v)).count p = M.count p := by
      simp only [pairEq, MTFormula.eval_and, MTFormula.eval_not, pairCnt,
        mt_eval_count_iff_card_filter, eval_rename_swapYZ ht H (hhalf p.1).choose_spec.1,
        eval_rename_swapXZ ht H (hhalf p.2).choose_spec.1,
        (hhalf p.1).choose_spec.2.2, (hhalf p.2).choose_spec.2.2]
      have hcard : (Finset.univ.filter fun w : Fin t → W ↦
          mwlHalfColor H t k u w = p.1 ∧ mwlHalfColor H t k w v = p.2).card =
          (Finset.univ.val.map fun w : Fin t → W ↦
            (mwlHalfColor H t k u w, mwlHalfColor H t k w v)).count p := by
        rw [count_map_univ]
        exact congrArg Finset.card (Finset.filter_congr fun w _ ↦ by simp [Prod.ext_iff])
      rw [hcard]; omega
    refine ⟨.and ψ₀ (listAnd ht (P.toList.map pairEq)), ?_, ?_, ?_⟩
    · intro i hi; simp only [MTFormula.freeVars_and, Finset.mem_union] at hi
      rcases hi with hi | hi
      · exact hψ₀_fv i hi
      · exact listAnd_freeVars_lt ht (fun ψ hψ ↦ by
          obtain ⟨p, _, rfl⟩ := List.mem_map.mp hψ
          intro j hj; simp only [pairEq, MTFormula.freeVars_and, MTFormula.freeVars_not,
            Finset.mem_union] at hj
          rcases hj with hj | hj <;> exact hpairCnt_fv _ _ _ j hj) i hi
    · intro r s
      simp only [MTFormula.eval_and, hψ₀_G, listAnd_eval, List.mem_map, Finset.mem_toList,
        mwlColor_succ]
      constructor
      · rintro ⟨h1, h2⟩; refine Prod.ext h1 (Multiset.ext.mpr fun q ↦ ?_)
        by_cases hq : q ∈ P
        · exact (hpairEq_G q r s).mp (h2 _ ⟨q, hq, rfl⟩)
        · have hm1 : q ∉ Finset.univ.val.map fun w : Fin t → V ↦
              (mwlHalfColor G t k r w, mwlHalfColor G t k w s) := fun hm ↦ by
            obtain ⟨w, _, rfl⟩ := Multiset.mem_map.mp hm
            exact hq (Finset.mem_union_left _ (Finset.mem_union_right _
              (Finset.mem_image.mpr ⟨(r, w, s), Finset.mem_univ _, rfl⟩)))
          have hm2 : q ∉ M := fun hm ↦
            hq (Finset.mem_union_left _ (Finset.mem_union_left _ (Multiset.mem_toFinset.mpr hm)))
          rw [Multiset.count_eq_zero.mpr hm1, Multiset.count_eq_zero.mpr hm2]
      · intro hc
        refine ⟨congrArg Prod.fst hc, ?_⟩
        rintro _ ⟨p, _, rfl⟩
        rw [hpairEq_G, show M = c.2 from rfl, ← hc]
    · intro u v
      simp only [MTFormula.eval_and, hψ₀_H, listAnd_eval, List.mem_map, Finset.mem_toList,
        mwlColor_succ]
      constructor
      · rintro ⟨h1, h2⟩; refine Prod.ext h1 (Multiset.ext.mpr fun q ↦ ?_)
        by_cases hq : q ∈ P
        · exact (hpairEq_H q u v).mp (h2 _ ⟨q, hq, rfl⟩)
        · have hm1 : q ∉ Finset.univ.val.map fun w : Fin t → W ↦
              (mwlHalfColor H t k u w, mwlHalfColor H t k w v) := fun hm ↦ by
            obtain ⟨w, _, rfl⟩ := Multiset.mem_map.mp hm
            exact hq (Finset.mem_union_right _
              (Finset.mem_image.mpr ⟨(u, w, v), Finset.mem_univ _, rfl⟩))
          have hm2 : q ∉ M := fun hm ↦
            hq (Finset.mem_union_left _ (Finset.mem_union_left _ (Multiset.mem_toFinset.mpr hm)))
          rw [Multiset.count_eq_zero.mpr hm1, Multiset.count_eq_zero.mpr hm2]
      · intro hc
        refine ⟨congrArg Prod.fst hc, ?_⟩
        rintro _ ⟨p, _, rfl⟩
        rw [hpairEq_H, show M = c.2 from rfl, ← hc]

/-- Theorem `thm:l+logic`: local three-way equivalence between stabilized $\mathsf{mwl}$
colors, $\mathcal{L}_t^+$-homomorphism tensor equality, and $\mathsf{M}^t$-formula
equivalence on `(r, s)` and `(u, v)`. -/
theorem mwlColorInf_eq_tfae {t : ℕ} (ht : 1 ≤ t) {V W : Type*} [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W] (G : SimpleGraph V) (H : SimpleGraph W)
    [DecidableRel G.Adj] [DecidableRel H.Adj] (r s : Fin t → V) (u v : Fin t → W) :
    List.TFAE [
      mwlColorInf G t r s = mwlColorInf H t u v,
      ∀ F : BilabelledGraph t t, InLasserrePlus t F → F.homTensor G r s = F.homTensor H u v,
      ∀ φ : MTFormula t, (∀ k ∈ φ.freeVars, k.1 < 2 * t) →
        (φ.Eval G (padAssign2t ht r s) ↔ φ.Eval H (padAssign2t ht u v))] := by
  tfae_have 1 → 2 := fun h F hF ↦ homTensor_eq_of_mwlColorInf_eq hF h
  tfae_have 2 → 3 := fun h2 φ hfv ↦ by
    have hJJ := h2 ((atomicJ t).series (atomicJ t))
      (.series (.atomic (isAtomic_atomicJ t)) (.atomic (isAtomic_atomicJ t)))
    simp only [BilabelledGraph.homTensor_series, Matrix.mul_apply, homTensor_atomicJ, mul_one,
      Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul] at hJJ
    have hcard : Fintype.card V = Fintype.card W := by
      have hc : Fintype.card V ^ t = Fintype.card W ^ t := by exact_mod_cast hJJ
      exact Nat.pow_left_injective (by omega : t ≠ 0) hc
    obtain ⟨Q, hQG, hQH⟩ := exists_lPlusQuantumGraph_of_mtFormula_pair ht hcard φ hfv
    have hev := LPlusQuantumGraph.evalTensor_eq_of_homTensor_eq h2 Q
    rw [hQG G r s, hQH H u v] at hev
    by_cases hG : φ.Eval G (padAssign2t ht r s) <;> by_cases hH : φ.Eval H (padAssign2t ht u v)
    · exact iff_of_true hG hH
    · simp [hG, hH] at hev
    · simp [hG, hH] at hev
    · exact iff_of_false hG hH
  tfae_have 3 → 1 := fun h3 ↦ mwlColorInf_eq_iff.mpr fun k ↦ by
    obtain ⟨φ, hfv, hG, hH⟩ := exists_mwlColor_mtFormula ht G H k (mwlColor G t k r s)
    exact ((hH u v).mp ((h3 φ hfv).mp ((hG r s).mpr rfl))).symm
  tfae_finish

private lemma sum_eq_sum_range_filter {α : Type*} [Fintype α] (M : ℕ) (h : α → ℕ)
    (hb : ∀ a, h a ≤ M) :
    ∑ a : α, h a = ∑ k ∈ Finset.range M, (Finset.univ.filter fun a : α ↦ k + 1 ≤ h a).card := by
  have h1 (a : α) : ∑ k ∈ Finset.range M, (if k + 1 ≤ h a then 1 else 0) = h a := by
    have hflt : (Finset.range M).filter (fun k ↦ k + 1 ≤ h a) = Finset.range (h a) := by
      ext k; simp only [Finset.mem_filter, Finset.mem_range]; have := hb a; omega
    rw [Finset.sum_boole, Nat.cast_id, hflt, Finset.card_range]
  conv_lhs => arg 2; ext a; rw [← h1 a]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ ↦ by simp only [Finset.sum_boole, Nat.cast_id]

/-- Theorem `thm:l+logic-global`: global three-way equivalence between $t$-dimensional
$\mathsf{mwl}$ indistinguishability, homomorphism indistinguishability over $\mathcal{L}_t^+$,
and $\mathsf{M}^t$-sentence equivalence. -/
theorem mwlEquiv_homIndist_mtEquiv_tfae {t : ℕ} (ht : 1 ≤ t) {V W : Type*}
    [Finite V] [Finite W] (G : SimpleGraph V) (H : SimpleGraph W) :
    List.TFAE [MWLEquiv t G H, HomIndistBilabelled (InLasserrePlus t) G H, MTEquiv t G H] := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let _ : Fintype W := Fintype.ofFinite W
  let _ : DecidableEq V := Classical.decEq V
  let _ : DecidableEq W := Classical.decEq W
  let _ := Classical.decRel G.Adj
  let _ := Classical.decRel H.Adj
  tfae_have 1 → 2 := fun h1 F hF ↦ by
    rw [mwlEquiv_iff_mwlColorInf_multiset] at h1
    dsimp only at h1
    have h1' : (Finset.univ.val.map fun p : (Fin t → V) × (Fin t → V) ↦ mwlColorInf G t p.1 p.2) =
        Finset.univ.val.map fun q : (Fin t → W) × (Fin t → W) ↦ mwlColorInf H t q.1 q.2 := by
      convert h1
    obtain ⟨π, hπ⟩ := exists_equiv_of_map_univ_eq _ _ h1'
    have hsum : (F.graph.homCount G : ℂ) = (F.graph.homCount H : ℂ) := by
      have hG_prod : ∑ p : (Fin t → V) × (Fin t → V), F.homTensor G p.1 p.2 =
          ∑ x, ∑ y, F.homTensor G x y := Fintype.sum_prod_type _
      have hH_prod : ∑ q : (Fin t → W) × (Fin t → W), F.homTensor H q.1 q.2 =
          ∑ x, ∑ y, F.homTensor H x y := Fintype.sum_prod_type _
      rw [← BilabelledGraph.homTensor_soe F G, ← BilabelledGraph.homTensor_soe F H,
        ← hG_prod, ← hH_prod]
      exact Fintype.sum_equiv π _ _ fun p ↦ homTensor_eq_of_mwlColorInf_eq hF (hπ p)
    exact_mod_cast hsum
  tfae_have 2 → 3 := fun h2 ↦ by
    have hJ : (Fintype.card V) ^ (2 * t) = (Fintype.card W) ^ (2 * t) := by
      have hcnt : ((atomicJ t).graph.homCount G : ℂ) = ((atomicJ t).graph.homCount H : ℂ) :=
        congrArg Nat.cast (h2 (atomicJ t) (.atomic (isAtomic_atomicJ t)))
      simp only [← BilabelledGraph.homTensor_soe, homTensor_atomicJ, Finset.sum_const,
        Finset.card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul, mul_one] at hcnt
      have hc : (Fintype.card V ^ t) * (Fintype.card V ^ t) =
          (Fintype.card W ^ t) * (Fintype.card W ^ t) := by exact_mod_cast hcnt
      simpa [two_mul, pow_add] using hc
    have hcard : Fintype.card V = Fintype.card W := Nat.pow_left_injective (by omega : 2 * t ≠ 0) hJ
    by_cases hV : IsEmpty V
    · have hW : IsEmpty W := Fintype.card_eq_zero_iff.mp (hcard.symm.trans Fintype.card_eq_zero)
      intro φ _
      exact iff_of_false (fun ⟨a, _⟩ ↦ hV.false (a ⟨0, by omega⟩))
        (fun ⟨b, _⟩ ↦ hW.false (b ⟨0, by omega⟩))
    · obtain ⟨v₀⟩ := not_isEmpty_iff.mp hV
      have hWpos : 0 < Fintype.card W := hcard ▸ (@Fintype.card_pos V _ ⟨v₀⟩)
      obtain ⟨w₀⟩ := Fintype.card_pos_iff.mp hWpos
      intro φ hsent
      have hfv : ∀ k ∈ φ.freeVars, k.1 < 2 * t := fun k hk ↦ by
        rw [MTFormula.isSentence_iff] at hsent; simp [hsent] at hk
      obtain ⟨Q, hQG, hQH⟩ := exists_lPlusQuantumGraph_of_mtFormula_pair ht hcard φ hfv
      have hsum := LPlusQuantumGraph.sum_evalTensor_eq_of_homIndist h2 Q
      let a₀ : Fin (3 * t) → V := fun _ ↦ v₀
      let b₀ : Fin (3 * t) → W := fun _ ↦ w₀
      have hG : (∑ r : Fin t → V, ∑ s : Fin t → V, Q.evalTensor G r s) =
          ((Fintype.card V : ℝ) ^ (2 * t)) *
            (@ite ℝ (φ.Eval G a₀) (Classical.propDecidable _) 1 0) := by
        have hterm (r s : Fin t → V) :
            Q.evalTensor G r s = @ite ℝ (φ.Eval G a₀) (Classical.propDecidable _) 1 0 := by
          rw [hQG G r s]
          by_cases h : φ.Eval G a₀
          · have h' := (hsent.eval_const (padAssign2t ht r s) a₀).mpr h
            rw [ite_eq_left_iff.mpr fun hn ↦ absurd h' hn,
              ite_eq_left_iff.mpr fun hn ↦ absurd h hn]
          · have h' := mt (hsent.eval_const (padAssign2t ht r s) a₀).mp h
            rw [ite_eq_right_iff.mpr fun hp ↦ absurd hp h',
              ite_eq_right_iff.mpr fun hp ↦ absurd hp h]
        simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
          nsmul_eq_mul, ← mul_assoc]
        push_cast; rw [← pow_add, ← two_mul]
      have hH : (∑ u : Fin t → W, ∑ v : Fin t → W, Q.evalTensor H u v) =
          ((Fintype.card W : ℝ) ^ (2 * t)) *
            (@ite ℝ (φ.Eval H b₀) (Classical.propDecidable _) 1 0) := by
        have hterm (u v : Fin t → W) :
            Q.evalTensor H u v = @ite ℝ (φ.Eval H b₀) (Classical.propDecidable _) 1 0 := by
          rw [hQH H u v]
          by_cases h : φ.Eval H b₀
          · have h' := (hsent.eval_const (padAssign2t ht u v) b₀).mpr h
            rw [ite_eq_left_iff.mpr fun hn ↦ absurd h' hn,
              ite_eq_left_iff.mpr fun hn ↦ absurd h hn]
          · have h' := mt (hsent.eval_const (padAssign2t ht u v) b₀).mp h
            rw [ite_eq_right_iff.mpr fun hp ↦ absurd hp h',
              ite_eq_right_iff.mpr fun hp ↦ absurd hp h]
        simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
          nsmul_eq_mul, ← mul_assoc]
        push_cast; rw [← pow_add, ← two_mul]
      rw [hG, hH, hcard] at hsum
      have hpow_ne : ((Fintype.card W : ℝ) ^ (2 * t)) ≠ 0 := by positivity
      have hind := mul_left_cancel₀ hpow_ne hsum
      have hev : φ.Eval G a₀ ↔ φ.Eval H b₀ := by
        by_cases hGa : φ.Eval G a₀ <;> by_cases hHb : φ.Eval H b₀
        · exact iff_of_true hGa hHb
        · simp [hGa, hHb] at hind
        · simp [hGa, hHb] at hind
        · exact iff_of_false hGa hHb
      exact ⟨fun ⟨a, ha⟩ ↦ ⟨b₀, hev.mp ((hsent.eval_const a a₀).mp ha)⟩,
        fun ⟨b, hb⟩ ↦ ⟨a₀, hev.mpr ((hsent.eval_const b b₀).mp hb)⟩⟩
  tfae_have 3 → 1 := fun h3 ↦ by
    by_cases hV : IsEmpty V
    · have hW : IsEmpty W := not_nonempty_iff.mp fun hw ↦
        (not_nonempty_iff.mpr hV) ((MTEquiv.nonempty_iff ht h3).mpr hw)
      intro r; rw [mwlEquivAt_def]; dsimp only
      have heV : IsEmpty ((Fin t → V) × (Fin t → V)) :=
        ⟨fun p ↦ hV.false (p.1 ⟨0, ht⟩)⟩
      have heW : IsEmpty ((Fin t → W) × (Fin t → W)) :=
        ⟨fun q ↦ hW.false (q.1 ⟨0, ht⟩)⟩
      simp [Finset.univ_eq_empty]
    · obtain ⟨v₀⟩ := not_isEmpty_iff.mp hV
      obtain ⟨w₀⟩ := (MTEquiv.nonempty_iff ht h3).mp ⟨v₀⟩
      by_contra hnot
      rw [mwlEquiv_def, not_forall] at hnot
      obtain ⟨r, hr⟩ := hnot
      rw [mwlEquivAt_def] at hr; dsimp only at hr
      have hr' : (Finset.univ.val.map fun p : (Fin t → V) × (Fin t → V) ↦
          mwlColor G t r p.1 p.2) ≠
          Finset.univ.val.map fun q : (Fin t → W) × (Fin t → W) ↦ mwlColor H t r q.1 q.2 := by
        intro heq; apply hr; convert heq
      have hex : ∃ c : MWLColor t r,
          (Finset.univ.val.map fun p : (Fin t → V) × (Fin t → V) ↦
            mwlColor G t r p.1 p.2).count c ≠
          (Finset.univ.val.map fun q : (Fin t → W) × (Fin t → W) ↦
            mwlColor H t r q.1 q.2).count c := by
        by_contra! hall; exact hr' (Multiset.ext.mpr hall)
      obtain ⟨c, hc⟩ := hex
      let f (x : Fin t → V) : ℕ :=
        (Finset.univ.filter fun y : Fin t → V ↦ mwlColor G t r x y = c).card
      let g (u : Fin t → W) : ℕ :=
        (Finset.univ.filter fun v : Fin t → W ↦ mwlColor H t r u v = c).card
      have hsumf : ∑ x : Fin t → V, f x =
          (Finset.univ.val.map fun p : (Fin t → V) × (Fin t → V) ↦
            mwlColor G t r p.1 p.2).count c := by
        rw [count_map_univ, ← Fintype.card_subtype]
        have heqv : (Σ x : Fin t → V, {y : Fin t → V // mwlColor G t r x y = c}) ≃
            {p : (Fin t → V) × (Fin t → V) // mwlColor G t r p.1 p.2 = c} :=
          { toFun := fun ⟨x, y, hy⟩ ↦ ⟨(x, y), hy⟩
            invFun := fun ⟨p, hp⟩ ↦ ⟨p.1, p.2, hp⟩
            left_inv := fun ⟨_, _, _⟩ ↦ rfl
            right_inv := fun ⟨_, _⟩ ↦ rfl }
        rw [← Fintype.card_congr heqv, Fintype.card_sigma]
        exact Finset.sum_congr rfl fun x _ ↦ (Fintype.card_subtype _).symm
      have hsumg : ∑ u : Fin t → W, g u =
          (Finset.univ.val.map fun q : (Fin t → W) × (Fin t → W) ↦
            mwlColor H t r q.1 q.2).count c := by
        rw [count_map_univ, ← Fintype.card_subtype]
        have heqv : (Σ u : Fin t → W, {v : Fin t → W // mwlColor H t r u v = c}) ≃
            {q : (Fin t → W) × (Fin t → W) // mwlColor H t r q.1 q.2 = c} :=
          { toFun := fun ⟨u, v, hv⟩ ↦ ⟨(u, v), hv⟩
            invFun := fun ⟨q, hq⟩ ↦ ⟨q.1, q.2, hq⟩
            left_inv := fun ⟨_, _, _⟩ ↦ rfl
            right_inv := fun ⟨_, _⟩ ↦ rfl }
        rw [← Fintype.card_congr heqv, Fintype.card_sigma]
        exact Finset.sum_congr rfl fun u _ ↦ (Fintype.card_subtype _).symm
      let M := (Fintype.card V) ^ t + (Fintype.card W) ^ t
      have hfb (x : Fin t → V) : f x ≤ M :=
        (Finset.card_filter_le _ _).trans (by simp [M, Fintype.card_fin])
      have hgb (u : Fin t → W) : g u ≤ M :=
        (Finset.card_filter_le _ _).trans (by simp [M, Fintype.card_fin])
      have hex_N₂ : ∃ N₂ : ℕ,
          (Finset.univ.filter fun x : Fin t → V ↦ N₂ ≤ f x).card ≠
          (Finset.univ.filter fun u : Fin t → W ↦ N₂ ≤ g u).card := by
        by_contra! hall
        apply hc
        have hf_eq := sum_eq_sum_range_filter M f hfb
        have hg_eq := sum_eq_sum_range_filter M g hgb
        rw [← hsumf, ← hsumg, hf_eq, hg_eq]
        exact Finset.sum_congr rfl fun k _ ↦ hall (k + 1)
      obtain ⟨N₂, hN₂⟩ := hex_N₂
      let A := Finset.univ.filter fun x : Fin t → V ↦ N₂ ≤ f x
      let B := Finset.univ.filter fun u : Fin t → W ↦ N₂ ≤ g u
      let N₁ := max A.card B.card
      obtain ⟨φ, hfv, hGφ, hHφ⟩ := exists_mwlColor_mtFormula ht G H r c
      let i0 : Fin t := ⟨0, ht⟩
      have hsub_φ : φ.freeVars ⊆
          Finset.univ.image (canonicalX t) ∪ Finset.univ.image (canonicalY t) :=
        fun k hk ↦ (mem_image_canonicalXY_iff k).mpr (hfv k hk)
      have hsub_topY : (MTFormula.eq (canonicalY t i0) (canonicalY t i0)).freeVars ⊆
          Finset.univ.image (canonicalY t) ∪ Finset.univ.image (canonicalZ t) := by
        intro k hk; simp only [MTFormula.freeVars_eq, Finset.mem_insert,
          Finset.mem_singleton, or_self] at hk
        subst hk; exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
      let ψ : MTFormula t := MTFormula.count N₂ (canonicalX t) (canonicalY t) (canonicalZ t)
        (disjoint_canonicalX_canonicalY t) (disjoint_canonicalY_canonicalZ t)
        φ (.eq (canonicalY t i0) (canonicalY t i0)) hsub_φ hsub_topY
      have hsub_ψ : ψ.freeVars ⊆
          Finset.univ.image (canonicalY t) ∪ Finset.univ.image (canonicalX t) := by
        intro k hk
        simp only [ψ, MTFormula.freeVars_count, MTFormula.freeVars_eq, Finset.mem_sdiff,
          Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, or_self] at hk
        rcases hk with ⟨h1 | h2, hy⟩
        · exact Finset.mem_union_right _ ((Finset.mem_union.mp (hsub_φ h1)).resolve_right hy)
        · subst h2; exact absurd (Finset.mem_image_of_mem _ (Finset.mem_univ _)) hy
      have hsub_topX : (MTFormula.eq (canonicalX t i0) (canonicalX t i0)).freeVars ⊆
          Finset.univ.image (canonicalX t) ∪ Finset.univ.image (canonicalZ t) := by
        intro k hk; simp only [MTFormula.freeVars_eq, Finset.mem_insert,
          Finset.mem_singleton, or_self] at hk
        subst hk; exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
      let Φ : MTFormula t := MTFormula.count N₁ (canonicalY t) (canonicalX t) (canonicalZ t)
        (disjoint_canonicalX_canonicalY t).symm (disjoint_canonicalX_canonicalZ t)
        ψ (.eq (canonicalX t i0) (canonicalX t i0)) hsub_ψ hsub_topX
      have hsent : Φ.IsSentence := by
        rw [MTFormula.isSentence_iff]; ext k
        simp only [Φ, MTFormula.freeVars_count, MTFormula.freeVars_eq, Finset.mem_sdiff,
          Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, or_self,
          Finset.notMem_empty, iff_false, not_and]
        rintro (hk | rfl)
        · exact (Finset.mem_union.mp (hsub_ψ hk)).elim
            (fun hy ↦ absurd hy (by
              intro hx; obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hx
              simp only [ψ, MTFormula.freeVars_count, Finset.mem_sdiff] at hk
              exact hk.2 (hj ▸ Finset.mem_image_of_mem _ (Finset.mem_univ _))))
            (fun hx ↦ not_not.mpr hx)
        · exact not_not.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ _))
      have hψ_G (x : Fin t → V) (a : Fin (3 * t) → V) :
          ψ.Eval G (assignTuple (canonicalX t) x a) ↔ N₂ ≤ f x := by
        dsimp only [ψ]; rw [mt_eval_count_iff_card_filter]; simp only [MTFormula.eval_eq, and_true]
        have hflt : (Finset.univ.filter fun y : Fin t → V ↦
            φ.Eval G (assignTuple (canonicalY t) y (assignTuple (canonicalX t) x a))) =
            Finset.univ.filter fun y : Fin t → V ↦ mwlColor G t r x y = c := by
          ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and, ← hGφ x y]
          refine MTFormula.eval_eq_of_eq_on_freeVars fun k hk ↦ ?_
          rcases Finset.mem_union.mp (hsub_φ hk) with h | h <;>
            obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp h
          · rw [assignTuple_apply_of_notMem _ _ _
                (Set.disjoint_left.mp (disjoint_canonicalX_canonicalY t)
                  (Set.mem_range_self j)), assignTuple_apply_self]
            exact (congrFun (padAssign2t_comp_canonicalX ht x y) j).symm
          · rw [assignTuple_apply_self]
            exact (congrFun (padAssign2t_comp_canonicalY ht x y) j).symm
        rw [hflt]
      have hψ_H (u : Fin t → W) (b : Fin (3 * t) → W) :
          ψ.Eval H (assignTuple (canonicalX t) u b) ↔ N₂ ≤ g u := by
        dsimp only [ψ]; rw [mt_eval_count_iff_card_filter]; simp only [MTFormula.eval_eq, and_true]
        have hflt : (Finset.univ.filter fun v : Fin t → W ↦
            φ.Eval H (assignTuple (canonicalY t) v (assignTuple (canonicalX t) u b))) =
            Finset.univ.filter fun v : Fin t → W ↦ mwlColor H t r u v = c := by
          ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, ← hHφ u v]
          refine MTFormula.eval_eq_of_eq_on_freeVars fun k hk ↦ ?_
          rcases Finset.mem_union.mp (hsub_φ hk) with h | h <;>
            obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp h
          · rw [assignTuple_apply_of_notMem _ _ _
                (Set.disjoint_left.mp (disjoint_canonicalX_canonicalY t)
                  (Set.mem_range_self j)), assignTuple_apply_self]
            exact (congrFun (padAssign2t_comp_canonicalX ht u v) j).symm
          · rw [assignTuple_apply_self]
            exact (congrFun (padAssign2t_comp_canonicalY ht u v) j).symm
        rw [hflt]
      have hΦ_G : (∃ a : Fin (3 * t) → V, Φ.Eval G a) ↔ N₁ ≤ A.card := by
        constructor
        · rintro ⟨a, ha⟩
          dsimp only [Φ] at ha; rw [mt_eval_count_iff_card_filter] at ha
          simpa [A, f, hψ_G] using ha
        · intro hle
          refine ⟨fun _ ↦ v₀, ?_⟩
          dsimp only [Φ]; rw [mt_eval_count_iff_card_filter]
          simpa [A, f, hψ_G] using hle
      have hΦ_H : (∃ b : Fin (3 * t) → W, Φ.Eval H b) ↔ N₁ ≤ B.card := by
        constructor
        · rintro ⟨b, hb⟩
          dsimp only [Φ] at hb; rw [mt_eval_count_iff_card_filter] at hb
          simpa [B, g, hψ_H] using hb
        · intro hle
          refine ⟨fun _ ↦ w₀, ?_⟩
          dsimp only [Φ]; rw [mt_eval_count_iff_card_filter]
          simpa [B, g, hψ_H] using hle
      have hAB := hΦ_G.symm.trans ((h3 Φ hsent).trans hΦ_H)
      dsimp only [N₁, A, B] at hAB
      omega
  tfae_finish

/-- Corollary combining Theorem `thm:l+logic-global` with the Lasserre equivalence
(`thm:main5`): level-`t` Lasserre feasibility with non-negativity constraints,
$t$-dimensional $\mathsf{mwl}$, $\mathcal{L}_t^+$-homomorphism indistinguishability, and
$\mathsf{M}^t$-equivalence coincide for all `t ≥ 1`. -/
theorem lasserrePlusEquiv_mwl_mt_tfae {t : ℕ} (ht : 1 ≤ t) {V W : Type*}
    [Finite V] [Finite W] (G : SimpleGraph V) (H : SimpleGraph W) :
    List.TFAE [LasserrePlusEquiv t G H, MWLEquiv t G H,
      HomIndistBilabelled (InLasserrePlus t) G H, MTEquiv t G H] := by
  have h3 := mwlEquiv_homIndist_mtEquiv_tfae ht G H
  tfae_have 1 ↔ 3 := lasserrePlusEquiv_iff_homIndistBilabelled_inLasserrePlus ht G H
  tfae_have 2 ↔ 3 := h3.out 1 2
  tfae_have 3 ↔ 4 := h3.out 2 3
  tfae_finish

end LocalAndGlobalEquiv

end Papers.arxiv_2302_10538
