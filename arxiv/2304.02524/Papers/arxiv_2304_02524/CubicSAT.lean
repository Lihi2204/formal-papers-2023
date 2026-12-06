module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tuomas Laakkonen, Konstantinos
   Meichanetzidis, John van de Wetering, "Picturing Counting Reductions with the ZH-Calculus",
   arXiv:2304.02524, https://arxiv.org/abs/2304.02524, DOI: https://doi.org/10.4204/EPTCS.384.6.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_02524.CubicSATSpec

import CslibFrontier.Computability.Complexity.Problems.SAT.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Logics.Propositional.CNF.Eval
import CslibFrontier.Logics.Propositional.CNF.ModelCount.Declared
import CslibFrontier.Logics.Propositional.CNF.PolyTime
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Fib.Basic
import Mathlib.Data.Nat.ModEq

/-!
# Appendix B.1 (Part 2): Lemma 13a (`sattocubicsatlemma`) and Theorem 6 (`sattocubicsattheorem`)

Formalizes the modular model-counting specification of `toCubicDeclaredCNF` (**Lemma 13a**,
, `qpl_paper.tex:649–658`) and **Theorem 6**
(, `qpl_paper.tex:660–676`):
1. `#_M 3DEG-kSAT` and `#_M 3DEG-SAT` are `#_M P`-complete for any `M ≥ 1` and `k ≥ 2`.
2. `#3DEG-kSAT` and `#3DEG-SAT` are `#P`-complete for any `k ≥ 2`.
-/

public section

namespace Papers.arxiv_2304_02524

open Cslib.Complexity Cslib.Logic.PL PaperLib PaperLib.Complexity Turing.MultiTapeTM
open scoped BigOperators

/-! ### 1. Positive Chain Cardinality and Modular Product Helpers -/

private def singleChainOK (m : ℕ) (a b : Bool) (u : Fin m → Bool) : Prop :=
  ∀ t : Fin (m + 1),
    ((if h0 : t.1 = 0 then a else u ⟨t.1 - 1, by omega⟩) ||
     (if h1 : t.1 = m then b else u ⟨t.1, by omega⟩)) = true

private noncomputable def singleChainCard (m : ℕ) (a b : Bool) : ℕ := by
  classical exact Fintype.card {u : Fin m → Bool // singleChainOK m a b u}

private lemma singleChainCard_zero (a b : Bool) :
    singleChainCard 0 a b = if (a || b) = true then 1 else 0 := by
  classical
  dsimp only [singleChainCard]
  have hiff : ∀ u : Fin 0 → Bool, singleChainOK 0 a b u ↔ (a || b) = true := fun u ↦ by
    simp [singleChainOK]
  split_ifs with hab
  · rw [Fintype.card_eq_one_iff]
    exact ⟨⟨fun x ↦ x.elim0, (hiff _).mpr hab⟩, fun ⟨u, _⟩ ↦ Subtype.ext (Subsingleton.elim _ _)⟩
  · rw [Fintype.card_eq_zero_iff]
    exact ⟨fun ⟨u, hu⟩ ↦ hab ((hiff u).mp hu)⟩

private lemma singleChainCard_succ (m : ℕ) (a b : Bool) :
    singleChainCard (m + 1) a b =
      ∑ c : Bool, if (c || b) = true then singleChainCard m a c else 0 := by
  classical
  dsimp only [singleChainCard]
  let snocB (v : Fin m → Bool) (c : Bool) : Fin (m + 1) → Bool :=
    fun i ↦ if h : i.1 < m then v ⟨i.1, h⟩ else c
  let eSnoc : (Fin (m + 1) → Bool) ≃ Σ _ : Bool, (Fin m → Bool) :=
    { toFun := fun u ↦ ⟨u ⟨m, Nat.lt_succ_self m⟩, fun i ↦ u i.castSucc⟩
      invFun := fun ⟨c, v⟩ ↦ snocB v c
      left_inv := fun u ↦ by
        ext ⟨i, hi⟩
        dsimp only [snocB]
        by_cases him : i < m
        · rw [dite_eq_left him]; rfl
        · rw [dite_eq_right him]; congr 1; ext; dsimp only; omega
      right_inv := fun ⟨c, v⟩ ↦ by
        refine Sigma.ext (by dsimp only [snocB]; rw [dite_eq_right (lt_irrefl m)]) ?_
        refine heq_of_eq (funext fun i ↦ ?_)
        dsimp only [snocB, Fin.val_castSucc]
        rw [dite_eq_left i.2] }
  let Q (c : Bool) (v : Fin m → Bool) : Prop :=
    singleChainOK m a c v ∧ (c || b) = true
  have hiff : ∀ u : Fin (m + 1) → Bool,
      singleChainOK (m + 1) a b u ↔ Q (eSnoc u).1 (eSnoc u).2 := by
    intro u
    rcases hs : eSnoc u with ⟨c, v⟩
    have hu_eq : u = snocB v c := by
      rw [← eSnoc.symm_apply_apply u, hs]; rfl
    subst hu_eq
    dsimp only [Q, singleChainOK]
    have hstep : ∀ i : Fin (m + 1),
        ((if h0 : i.1 = 0 then a else snocB v c ⟨i.1 - 1, by have := i.2; omega⟩) ||
         (if h1 : i.1 = m + 1 then b else snocB v c ⟨i.1, by have := i.2; omega⟩)) =
        ((if h0 : i.1 = 0 then a else v ⟨i.1 - 1, by have := i.2; omega⟩) ||
         (if h1 : i.1 = m then c else v ⟨i.1, by have := i.2; omega⟩)) := by
      intro i
      have hne_succ : i.1 ≠ m + 1 := by omega
      congr 1
      · by_cases hi0 : i.1 = 0
        · simp [hi0]
        · have hlt : i.1 - 1 < m := by omega
          rw [dite_eq_right hi0, dite_eq_right hi0]
          dsimp only [snocB]; rw [dite_eq_left hlt]
      · rw [dite_eq_right hne_succ]
        by_cases him : i.1 = m
        · rw [dite_eq_left him]
          dsimp only [snocB]; rw [dite_eq_right (by omega)]
        · have hlt : i.1 < m := by omega
          rw [dite_eq_right him]
          dsimp only [snocB]; rw [dite_eq_left hlt]
    have hlast :
        ((if h0 : m + 1 = 0 then a else snocB v c ⟨(m + 1) - 1, by omega⟩) ||
         (if h1 : m + 1 = m + 1 then b else snocB v c ⟨m + 1, by omega⟩)) = (c || b) := by
      rw [dite_eq_right (Nat.succ_ne_zero m), dite_eq_left rfl]
      dsimp only [snocB]; rw [dite_eq_right (by omega)]
    constructor
    · intro hall
      refine ⟨fun i ↦ hstep i ▸ hall ⟨i.1, by omega⟩, hlast ▸ hall ⟨m + 1, by omega⟩⟩
    · rintro ⟨hinit, hcb⟩ t
      by_cases ht : t.1 < m + 1
      · exact (hstep ⟨t.1, ht⟩).trans (hinit ⟨t.1, ht⟩)
      · have hteq : t.1 = m + 1 := by omega
        have ht_fin : t = ⟨m + 1, by omega⟩ := Fin.ext hteq
        rw [ht_fin]
        exact hlast.trans hcb
  have h1 : Fintype.card {u : Fin (m + 1) → Bool // singleChainOK (m + 1) a b u} =
      Fintype.card {q : Σ _ : Bool, (Fin m → Bool) // Q q.1 q.2} :=
    Fintype.card_congr (Equiv.subtypeEquiv eSnoc
      (q := fun q : Σ _ : Bool, (Fin m → Bool) ↦ Q q.1 q.2) hiff)
  let eSig : {q : Σ _ : Bool, (Fin m → Bool) // Q q.1 q.2} ≃
      Σ c : Bool, {v : Fin m → Bool // Q c v} :=
    { toFun := fun ⟨⟨c, v⟩, h⟩ ↦ ⟨c, ⟨v, h⟩⟩
      invFun := fun ⟨c, ⟨v, h⟩⟩ ↦ ⟨⟨c, v⟩, h⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
      right_inv := fun ⟨_, ⟨_, _⟩⟩ ↦ rfl }
  rw [h1, Fintype.card_congr eSig, Fintype.card_sigma]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  split_ifs with hcb
  · refine Fintype.card_congr (Equiv.subtypeEquivRight fun v ↦ ?_)
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hcb⟩⟩
  · rw [Fintype.card_eq_zero_iff]
    exact ⟨fun ⟨v, hv⟩ ↦ hcb hv.2⟩

private lemma singleChainCard_eq_fib : ∀ m : ℕ,
    singleChainCard m false false = Nat.fib m ∧
    singleChainCard m false true = Nat.fib (m + 1) ∧
    singleChainCard m true false = Nat.fib (m + 1) ∧
    singleChainCard m true true = Nat.fib (m + 2)
  | 0 => by simp [singleChainCard_zero]
  | m + 1 => by
    obtain ⟨hff, hft, htf, htt⟩ := singleChainCard_eq_fib m
    rw [singleChainCard_succ, singleChainCard_succ, singleChainCard_succ, singleChainCard_succ]
    simp only [Fintype.sum_bool, Bool.or_false, Bool.or_true, ↓reduceIte]
    refine ⟨hft, ?_, htt, ?_⟩
    · rw [hff, hft, add_comm, ← Nat.fib_add_two]
    · rw [htf, htt, add_comm, ← Nat.fib_add_two]

/-- Satisfaction predicate for a `(2 * k)`-clause positive `2-SAT` wire with `2 * k - 1` internal
variables connecting endpoints with Boolean values `a` and `b`. -/
@[expose]
def doubleChainOK (k : ℕ) (hk : 1 ≤ k) (a b : Bool)
    (w : Fin (2 * k - 1) → Bool) : Prop :=
  ∀ t : Fin (2 * k),
    ((if h0 : t.1 = 0 then a else w ⟨t.1 - 1, by omega⟩) ||
     (if h1 : t.1 + 1 = 2 * k then b else w ⟨t.1, by omega⟩)) = true

theorem doubleChainOK_card_mod (k M : ℕ) (hk : 1 ≤ k) (hM : M ∣ Nat.fib k) (a b : Bool) :
    (by classical exact Fintype.card {w : Fin (2 * k - 1) → Bool // doubleChainOK k hk a b w}) ≡
      (if a = b then Nat.fib (k - 1) ^ 2 else 0) [MOD M] := by
  classical
  let splitMid : (Fin (2 * k - 1) → Bool) ≃
      Σ _ : Bool, (Fin (k - 1) → Bool) × (Fin (k - 1) → Bool) :=
    { toFun := fun w ↦
        ⟨w ⟨k - 1, by omega⟩,
         (fun i ↦ w ⟨i.1, by omega⟩, fun i ↦ w ⟨k + i.1, by omega⟩)⟩
      invFun := fun ⟨mid, zL, zR⟩ s ↦
        if hsL : s.1 < k - 1 then zL ⟨s.1, hsL⟩
        else if hsM : s.1 = k - 1 then mid
        else zR ⟨s.1 - k, by omega⟩
      left_inv := by
        intro w; ext s; dsimp only
        by_cases hsL : s.1 < k - 1
        · rw [dite_eq_left hsL]
        · rw [dite_eq_right hsL]
          by_cases hsM : s.1 = k - 1
          · rw [dite_eq_left hsM]; congr 1; ext; exact hsM.symm
          · rw [dite_eq_right hsM]; congr 1; ext; dsimp only; omega
      right_inv := by
        rintro ⟨mid, zL, zR⟩
        refine Sigma.ext ?_ (heq_of_eq (Prod.ext ?_ ?_))
        · dsimp only
          have hnotL : ¬ (k - 1 < k - 1) := lt_irrefl _
          rw [dite_eq_right hnotL, dite_eq_left rfl]
        · ext i; dsimp only; rw [dite_eq_left i.2]
        · ext i; dsimp only
          have hnotL : ¬ (k + i.1 < k - 1) := by omega
          have hnotM : ¬ (k + i.1 = k - 1) := by omega
          rw [dite_eq_right hnotL, dite_eq_right hnotM]
          congr 1; ext; dsimp only; omega }
  let Q (mid : Bool) (p : (Fin (k - 1) → Bool) × (Fin (k - 1) → Bool)) : Prop :=
    singleChainOK (k - 1) a mid p.1 ∧ singleChainOK (k - 1) mid b p.2
  have hk_add : (k - 1) + 1 = k := by omega
  have hiff : ∀ w : Fin (2 * k - 1) → Bool,
      doubleChainOK k hk a b w ↔ Q (splitMid w).1 (splitMid w).2 := by
    intro w
    rcases hsw : splitMid w with ⟨mid, zL, zR⟩
    have hw_eq : w = splitMid.symm ⟨mid, (zL, zR)⟩ := by
      have h1 := congrArg splitMid.symm hsw; simpa using h1
    subst hw_eq
    dsimp only [Q, doubleChainOK, singleChainOK]
    have hL : ∀ i : Fin ((k - 1) + 1),
        ((if h0 : i.1 = 0 then a
          else splitMid.symm ⟨mid, (zL, zR)⟩ ⟨i.1 - 1, by have := i.2; omega⟩) ||
         (if h1 : i.1 + 1 = 2 * k then b
          else splitMid.symm ⟨mid, (zL, zR)⟩ ⟨i.1, by have := i.2; omega⟩)) =
        ((if h0 : i.1 = 0 then a else zL ⟨i.1 - 1, by have := i.2; omega⟩) ||
         (if h1 : i.1 = k - 1 then mid else zL ⟨i.1, by have := i.2; omega⟩)) := by
      intro i
      have hnot2k : ¬ (i.1 + 1 = 2 * k) := by omega
      congr 1
      · by_cases hi0 : i.1 = 0
        · simp [hi0]
        · have hlt : i.1 - 1 < k - 1 := by omega
          simp [hi0, splitMid, hlt]
      · simp only [hnot2k, ↓reduceDIte]
        by_cases him : i.1 = k - 1
        · have hnotL : ¬ (i.1 < k - 1) := by omega
          rw [dite_eq_left him]
          dsimp only [splitMid, Equiv.coe_fn_symm_mk]
          rw [dite_eq_right hnotL, dite_eq_left him]
        · have hlt : i.1 < k - 1 := by omega
          simp [him, splitMid, hlt]
    have hR : ∀ i : Fin ((k - 1) + 1),
        ((if h0 : k + i.1 = 0 then a
          else splitMid.symm ⟨mid, (zL, zR)⟩ ⟨(k + i.1) - 1, by have := i.2; omega⟩) ||
         (if h1 : (k + i.1) + 1 = 2 * k then b
          else splitMid.symm ⟨mid, (zL, zR)⟩ ⟨k + i.1, by have := i.2; omega⟩)) =
        ((if h0 : i.1 = 0 then mid else zR ⟨i.1 - 1, by have := i.2; omega⟩) ||
         (if h1 : i.1 = k - 1 then b else zR ⟨i.1, by have := i.2; omega⟩)) := by
      intro i
      have hne0_k : k + i.1 ≠ 0 := by omega
      congr 1
      · simp only [hne0_k, ↓reduceDIte]
        by_cases hi0 : i.1 = 0
        · have hnotL : ¬ ((k + i.1) - 1 < k - 1) := by omega
          have heqM : (k + i.1) - 1 = k - 1 := by omega
          rw [dite_eq_left hi0]
          dsimp only [splitMid, Equiv.coe_fn_symm_mk]
          rw [dite_eq_right hnotL, dite_eq_left heqM]
        · have hnotL : ¬ ((k + i.1) - 1 < k - 1) := by omega
          have hnotM : ¬ ((k + i.1) - 1 = k - 1) := by omega
          simp only [hi0, splitMid, Equiv.coe_fn_symm_mk, hnotL, hnotM, ↓reduceDIte]
          congr 1; ext; dsimp only; omega
      · by_cases him : i.1 = k - 1
        · have h2k : (k + i.1) + 1 = 2 * k := by omega
          rw [dite_eq_left h2k, dite_eq_left him]
        · have hnot2k : ¬ ((k + i.1) + 1 = 2 * k) := by omega
          have hnotL : ¬ (k + i.1 < k - 1) := by omega
          have hnotM : ¬ (k + i.1 = k - 1) := by omega
          simp only [him, hnot2k, splitMid, Equiv.coe_fn_symm_mk, hnotL, hnotM, ↓reduceDIte]
          congr 1; ext; dsimp only; omega
    constructor
    · intro hall
      refine ⟨fun i ↦ (hL i).symm.trans (hall ⟨i.1, by omega⟩),
              fun i ↦ (hR i).symm.trans (hall ⟨k + i.1, by omega⟩)⟩
    · rintro ⟨h1, h2⟩ t
      by_cases htk : t.1 < k
      · exact (hL ⟨t.1, by omega⟩).trans (h1 ⟨t.1, by omega⟩)
      · have hsub : t.1 - k < (k - 1) + 1 := by omega
        have ht_eq : t = ⟨k + (t.1 - k), by omega⟩ := Fin.ext (by dsimp only; omega)
        rw [ht_eq]
        exact (hR ⟨t.1 - k, hsub⟩).trans (h2 ⟨t.1 - k, hsub⟩)
  let eSig : {q : Σ _ : Bool, (Fin (k - 1) → Bool) × (Fin (k - 1) → Bool) // Q q.1 q.2} ≃
      Σ mid : Bool,
        {zL : Fin (k - 1) → Bool // singleChainOK (k - 1) a mid zL} ×
        {zR : Fin (k - 1) → Bool // singleChainOK (k - 1) mid b zR} :=
    { toFun := fun ⟨⟨mid, zL, zR⟩, ⟨h1, h2⟩⟩ ↦ ⟨mid, (⟨zL, h1⟩, ⟨zR, h2⟩)⟩
      invFun := fun ⟨mid, (⟨zL, h1⟩, ⟨zR, h2⟩)⟩ ↦ ⟨⟨mid, zL, zR⟩, ⟨h1, h2⟩⟩
      left_inv := fun ⟨⟨_, _, _⟩, ⟨_, _⟩⟩ ↦ rfl
      right_inv := fun ⟨_, (⟨_, _⟩, ⟨_, _⟩)⟩ ↦ rfl }
  have hcard_eq : Fintype.card {w : Fin (2 * k - 1) → Bool // doubleChainOK k hk a b w} =
      ∑ mid : Bool, singleChainCard (k - 1) a mid * singleChainCard (k - 1) mid b := by
    rw [Fintype.card_congr ((Equiv.subtypeEquiv splitMid
      (q := fun q : Σ _ : Bool, (Fin (k - 1) → Bool) × (Fin (k - 1) → Bool) ↦ Q q.1 q.2)
      hiff).trans eSig), Fintype.card_sigma]
    refine Finset.sum_congr rfl fun mid _ ↦ ?_
    rw [Fintype.card_prod]
    rfl
  rw [hcard_eq, Fintype.sum_bool]
  obtain ⟨hff, hft, htf, htt⟩ := singleChainCard_eq_fib (k - 1)
  have hk_add1 : k - 1 + 1 = k := by omega
  have hk_add2 : k - 1 + 2 = k + 1 := by omega
  rw [hk_add1] at hft htf
  rw [hk_add2] at htt
  have hm0 : Nat.fib k ≡ 0 [MOD M] := Nat.modEq_zero_iff_dvd.mpr hM
  have hm1 : Nat.fib (k + 1) ≡ Nat.fib (k - 1) [MOD M] := by
    have hfib : Nat.fib (k + 1) = Nat.fib (k - 1) + Nat.fib k := by
      rw [show k + 1 = (k - 1) + 2 by omega, Nat.fib_add_two, hk_add1]
    rw [hfib]
    simpa using hm0.add_left (Nat.fib (k - 1))
  have hs_mod : ∀ x y : Bool,
      singleChainCard (k - 1) x y ≡ (if x = y then Nat.fib (k - 1) else 0) [MOD M] := by
    intro x y
    cases x <;> cases y <;> simp only [↓reduceIte, Bool.false_eq_true, Bool.true_eq_false]
    · rw [hff]
    · rw [hft]; exact hm0
    · rw [htf]; exact hm0
    · rw [htt]; exact hm1
  have hsum := ((hs_mod a true).mul (hs_mod true b)).add ((hs_mod a false).mul (hs_mod false b))
  cases a <;> cases b <;> simpa [pow_two] using hsum

theorem prod_modEq {ι : Type*} (M : ℕ) (s : Finset ι) (f g : ι → ℕ)
    (h : ∀ i ∈ s, f i ≡ g i [MOD M]) :
    (∏ i ∈ s, f i) ≡ (∏ i ∈ s, g i) [MOD M] := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Nat.ModEq]
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact (h a (Finset.mem_insert_self a s)).mul
      (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

theorem sum_modEq {ι : Type*} (M : ℕ) (s : Finset ι) (f g : ι → ℕ)
    (h : ∀ i ∈ s, f i ≡ g i [MOD M]) :
    (∑ i ∈ s, f i) ≡ (∑ i ∈ s, g i) [MOD M] := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Nat.ModEq]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

/-! ### 2. Modular Model-Count Specification (`SharpDeclaredSAT_toCubicDeclaredCNF_mod`) -/

/-- For every `k ≥ 1`, modulus `M ∣ F_k`, and `φ : DeclaredCNF`,
`SharpDeclaredSAT (toCubicDeclaredCNF k φ) ≡ F_{k - 1}^{2 L(φ)} * SharpDeclaredSAT φ [MOD M]`. -/
theorem SharpDeclaredSAT_toCubicDeclaredCNF_mod (k M : ℕ) (hk : 1 ≤ k) (hM : M ∣ Nat.fib k)
    (φ : DeclaredCNF) :
    SharpDeclaredSAT (toCubicDeclaredCNF k φ) ≡
      Nat.fib (k - 1) ^ (2 * cubicChainNumOccs φ) * SharpDeclaredSAT φ [MOD M] := by
  classical
  have hk0 : k ≠ 0 := by omega
  by_cases hwf : φ.WellFormed
  · have hwft : φ.wellFormed = true := φ.wellFormed_eq_true_iff.mpr hwf
    rw [SharpDeclaredSAT_of_wellFormed (toCubicDeclaredCNF_wellFormed k φ),
      SharpDeclaredSAT_of_wellFormed hwf, toCubicDeclaredCNF_of_wellFormed hk0 hwft,
      cubicChainNumOccs_of_wellFormed hwft]
    set n := φ.numVars
    set Cs := normCNF n φ.formula
    set lits := flatLits Cs
    set L := lits.length
    let N' := n + L + L * (2 * k - 1)
    have hlits_v : ∀ e : Fin L, lits[e.1].1 < n :=
      fun e ↦ flatLits_vars_lt lits[e.1] (List.getElem_mem e.2)
    let splitAssign : (Fin N' → Bool) ≃
        Σ _ : (Fin n → Bool) × (Fin L → Bool), (Fin L → Fin (2 * k - 1) → Bool) :=
      { toFun := fun σ ↦
          ⟨(fun v ↦ σ ⟨v.1, by dsimp only [N']; omega⟩,
            fun e ↦ σ ⟨n + e.1, by dsimp only [N']; omega⟩),
           fun e s ↦ σ ⟨n + L + e.1 * (2 * k - 1) + s.1, by
             have : e.1 * (2 * k - 1) + s.1 < L * (2 * k - 1) := by
               calc e.1 * (2 * k - 1) + s.1 < e.1 * (2 * k - 1) + (2 * k - 1) := by omega
                 _ = (e.1 + 1) * (2 * k - 1) := by ring
                 _ ≤ L * (2 * k - 1) := Nat.mul_le_mul_right _ e.2
             dsimp only [N']; omega⟩⟩
        invFun := fun ⟨(x, y), z⟩ u ↦
          if hu0 : u.1 < n then x ⟨u.1, hu0⟩
          else if hu1 : u.1 < n + L then y ⟨u.1 - n, by omega⟩
          else
            let rem := u.1 - (n + L)
            have hrem : rem < L * (2 * k - 1) := by have := u.2; dsimp only [N'] at this; omega
            z ⟨rem / (2 * k - 1), (Nat.div_lt_iff_lt_mul (by omega)).mpr hrem⟩
              ⟨rem % (2 * k - 1), Nat.mod_lt _ (by omega)⟩
        left_inv := by
          intro σ; ext u; dsimp only
          by_cases hu0 : u.1 < n
          · rw [dite_eq_left hu0]
          · rw [dite_eq_right hu0]
            by_cases hu1 : u.1 < n + L
            · rw [dite_eq_left hu1]; congr 1; ext; dsimp only; omega
            · rw [dite_eq_right hu1]; congr 1; ext; dsimp only
              have hdiv := Nat.div_add_mod (u.1 - (n + L)) (2 * k - 1)
              have hmul : (2 * k - 1) * ((u.1 - (n + L)) / (2 * k - 1)) =
                  ((u.1 - (n + L)) / (2 * k - 1)) * (2 * k - 1) := mul_comm _ _
              omega
        right_inv := by
          rintro ⟨⟨x, y⟩, z⟩
          refine Sigma.ext (Prod.ext ?_ ?_) (heq_of_eq ?_)
          · ext v; dsimp only; rw [dite_eq_left v.2]
          · ext e; dsimp only
            have hn0 : ¬ (n + e.1 < n) := by omega
            have hn1 : n + e.1 < n + L := by omega
            rw [dite_eq_right hn0, dite_eq_left hn1]
            congr 1; ext; simp
          · ext e s; dsimp only
            have hn0 : ¬ (n + L + e.1 * (2 * k - 1) + s.1 < n) := by omega
            have hn1 : ¬ (n + L + e.1 * (2 * k - 1) + s.1 < n + L) := by omega
            rw [dite_eq_right hn0, dite_eq_right hn1]
            have hrem : n + L + e.1 * (2 * k - 1) + s.1 - (n + L) = s.1 + (2 * k - 1) * e.1 := by
              have := mul_comm e.1 (2 * k - 1); omega
            have hdiv : (n + L + e.1 * (2 * k - 1) + s.1 - (n + L)) / (2 * k - 1) = e.1 := by
              rw [hrem, Nat.add_mul_div_left _ _ (by omega),
                Nat.div_eq_zero_iff.mpr (Or.inr s.2), zero_add]
            have hmod : (n + L + e.1 * (2 * k - 1) + s.1 - (n + L)) % (2 * k - 1) = s.1 := by
              rw [hrem, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt s.2]
            congr 1 <;> ext <;> simp [hdiv, hmod] }
    let anchorVal (x : Fin n → Bool) (y : Fin L → Bool) (e : Fin L) : Bool :=
      match hgl : (prevSameOccs lits e.1).getLast? with
      | none => x ⟨lits[e.1].1, hlits_v e⟩
      | some ep =>
        have hep : ep < L :=
          lt_trans (List.mem_range.mp (List.mem_filter.mp (List.mem_of_getLast? hgl)).1) e.2
        y ⟨ep, hep⟩
    let assignOf (x : Fin n → Bool) (y : Fin L → Bool) (z : Fin L → Fin (2 * k - 1) → Bool)
        (v : ℕ) : Bool :=
      if hv : v < N' then splitAssign.symm ⟨(x, y), z⟩ ⟨v, hv⟩ else false
    have hassign_occ : ∀ x y z (e : Fin L), assignOf x y z (n + e.1) = y e := by
      intro x y z e
      have hlt : n + e.1 < N' := by dsimp only [N']; omega
      have hn0 : ¬ (n + e.1 < n) := by omega
      have hn1 : n + e.1 < n + L := by omega
      dsimp only [assignOf, splitAssign]
      rw [dite_eq_left hlt, Equiv.coe_fn_symm_mk]
      dsimp only
      rw [dite_eq_right hn0, dite_eq_left hn1]
      congr 1; ext; simp
    have hassign_chain : ∀ x y z (e : Fin L) (s : Fin (2 * k - 1)),
        assignOf x y z (n + L + e.1 * (2 * k - 1) + s.1) = z e s := by
      intro x y z e s
      have hlt : n + L + e.1 * (2 * k - 1) + s.1 < N' := by
        have : e.1 * (2 * k - 1) + s.1 < L * (2 * k - 1) := by
          calc e.1 * (2 * k - 1) + s.1 < e.1 * (2 * k - 1) + (2 * k - 1) := by omega
            _ = (e.1 + 1) * (2 * k - 1) := by ring
            _ ≤ L * (2 * k - 1) := Nat.mul_le_mul_right _ e.2
        dsimp only [N']; omega
      have hn0 : ¬ (n + L + e.1 * (2 * k - 1) + s.1 < n) := by omega
      have hn1 : ¬ (n + L + e.1 * (2 * k - 1) + s.1 < n + L) := by omega
      dsimp only [assignOf, splitAssign]
      rw [dite_eq_left hlt, Equiv.coe_fn_symm_mk]
      dsimp only
      rw [dite_eq_right hn0, dite_eq_right hn1]
      have hrem : n + L + e.1 * (2 * k - 1) + s.1 - (n + L) = s.1 + (2 * k - 1) * e.1 := by
        have := mul_comm e.1 (2 * k - 1); omega
      have hdiv : (n + L + e.1 * (2 * k - 1) + s.1 - (n + L)) / (2 * k - 1) = e.1 := by
        rw [hrem, Nat.add_mul_div_left _ _ (by omega),
          Nat.div_eq_zero_iff.mpr (Or.inr s.2), zero_add]
      have hmod : (n + L + e.1 * (2 * k - 1) + s.1 - (n + L)) % (2 * k - 1) = s.1 := by
        rw [hrem, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt s.2]
      congr 1 <;> ext <;> simp [hdiv, hmod]
    have hassign_pa : ∀ x y z (e : Fin L),
        assignOf x y z (prevAnchor n lits e.1) = anchorVal x y e := by
      intro x y z e
      dsimp only [anchorVal]
      split
      next hgl =>
        have hps_nil : prevSameOccs lits e.1 = [] := List.getLast?_eq_none_iff.mp hgl
        have hpa_eq : prevAnchor n lits e.1 = lits[e.1].1 := by
          rw [prevAnchor_eq_headD, hps_nil, List.getD_eq_getElem _ _ e.2]; rfl
        have hv_lt : lits[e.1].1 < n := hlits_v e
        have hltN : lits[e.1].1 < N' := by dsimp only [N']; omega
        rw [hpa_eq]
        dsimp only [assignOf, splitAssign]
        rw [dite_eq_left hltN, Equiv.coe_fn_symm_mk]
        dsimp only
        rw [dite_eq_left hv_lt]
      next ep hgl =>
        obtain ⟨ep', hgl', hep_lt, _, hpa_eq⟩ :=
          (prevAnchor_cases n lits e.1).resolve_left fun ⟨hnil, _⟩ ↦ by simp [hnil] at hgl
        have hep_eq : ep' = ep := Option.some.inj (hgl'.symm.trans hgl)
        subst ep'
        have hep_L : ep < L := lt_trans hep_lt e.2
        rw [hpa_eq]
        exact hassign_occ x y z ⟨ep, hep_L⟩
    let mainClauses : CNF ℕ :=
      (List.range Cs.length).map fun j ↦
        (List.range (Cs.getD j []).length).map fun i ↦
          (n + litPrefixLen Cs j + i, ((Cs.getD j []).getD i (0, false)).2)
    let chainClauses : CNF ℕ :=
      (List.range L).flatMap fun e ↦
        (List.range (2 * k)).map fun t ↦ cubicChainClause n L k lits e t
    let φ' : DeclaredCNF := ⟨N', mainClauses ++ chainClauses⟩
    change φ'.modelCount ≡ _ [MOD M]
    let mainOK (y : Fin L → Bool) : Prop :=
      ∀ j : Fin Cs.length, ∃ i : Fin Cs[j.1].length,
        (y ⟨litPrefixLen Cs j.1 + i.1, litPrefixLen_lt_add Cs j.2 i.2⟩ == Cs[j.1][i.1].2) = true
    have heval_iff : ∀ x y z,
        evalDeclaredCNF φ' (splitAssign.symm ⟨(x, y), z⟩) = true ↔
          mainOK y ∧ ∀ e : Fin L, doubleChainOK k hk (anchorVal x y e) (y e) (z e) := by
      intro x y z
      change (mainClauses ++ chainClauses).eval (assignOf x y z) = true ↔ _
      rw [CNF.eval_append, Bool.and_eq_true]
      refine and_congr ?_ ?_
      · simp only [CNF.eval, mainClauses, List.all_map, List.all_eq_true, List.mem_range]
        constructor
        · intro hall j
          have hj := hall j.1 j.2
          dsimp only [Function.comp_apply] at hj
          rw [List.getD_eq_getElem _ _ j.2, Clause.eval, List.any_map, List.any_eq_true] at hj
          obtain ⟨i, hiR, hlit⟩ := hj
          have hi : i < Cs[j.1].length := List.mem_range.mp hiR
          have he : litPrefixLen Cs j.1 + i < L := litPrefixLen_lt_add Cs j.2 hi
          dsimp only [Function.comp_apply, Literal.eval] at hlit
          rw [List.getD_eq_getElem _ _ hi, show n + litPrefixLen Cs j.1 + i =
            n + (litPrefixLen Cs j.1 + i) by omega, hassign_occ x y z ⟨_, he⟩] at hlit
          exact ⟨⟨i, hi⟩, hlit⟩
        · intro hm j hj
          obtain ⟨i, hi_sat⟩ := hm ⟨j, hj⟩
          dsimp only [Function.comp_apply]
          rw [List.getD_eq_getElem _ _ hj, Clause.eval, List.any_map, List.any_eq_true]
          refine ⟨i.1, List.mem_range.mpr i.2, ?_⟩
          have he : litPrefixLen Cs j + i.1 < L := litPrefixLen_lt_add Cs hj i.2
          dsimp only [Function.comp_apply, Literal.eval]
          rw [List.getD_eq_getElem _ _ i.2, show n + litPrefixLen Cs j + i.1 =
            n + (litPrefixLen Cs j + i.1) by omega, hassign_occ x y z ⟨_, he⟩]
          exact hi_sat
      · simp only [CNF.eval, chainClauses, List.all_flatMap, List.all_map, List.all_eq_true,
          List.mem_range]
        have hstep_eval : ∀ (e : Fin L) (t : Fin (2 * k)),
            (cubicChainClause n L k lits e.1 t.1).eval (assignOf x y z) =
              ((if h0 : t.1 = 0 then anchorVal x y e else z e ⟨t.1 - 1, by omega⟩) ||
               (if h1 : t.1 + 1 = 2 * k then y e else z e ⟨t.1, by omega⟩)) := by
          intro e t
          rw [cubicChainClause_eq_pair]
          dsimp only [Clause.eval, Literal.eval]
          simp only [List.any_cons, List.any_nil, Bool.or_false]
          congr 1
          · by_cases ht0 : t.1 = 0
            · simp [ht0, hassign_pa]
            · simp only [ht0, decide_false, Bool.false_eq_true, ↓reduceIte, ↓reduceDIte]
              exact hassign_chain x y z e ⟨t.1 - 1, by omega⟩
          · by_cases htl : t.1 + 1 = 2 * k
            · simp [htl, hassign_occ]
            · simp only [htl, decide_false, Bool.false_eq_true, ↓reduceIte, ↓reduceDIte]
              exact hassign_chain x y z e ⟨t.1, by omega⟩
        constructor
        · intro hall e t
          exact (hstep_eval e t).symm.trans (hall e.1 e.2 t.1 t.2)
        · intro hall e he t ht
          exact (hstep_eval ⟨e, he⟩ ⟨t, ht⟩).trans (hall ⟨e, he⟩ ⟨t, ht⟩)
    rw [modelCount_eq_card_satisfying φ', ← Fintype.card_subtype]
    have hcard_sig :
        Fintype.card {σ : Fin N' → Bool // evalDeclaredCNF φ' σ = true} =
        ∑ xy : (Fin n → Bool) × (Fin L → Bool),
          if mainOK xy.2 then
            ∏ e : Fin L,
              Fintype.card {w : Fin (2 * k - 1) → Bool //
                doubleChainOK k hk (anchorVal xy.1 xy.2 e) (xy.2 e) w}
          else 0 := by
      let eSub : {σ : Fin N' → Bool // evalDeclaredCNF φ' σ = true} ≃
          Σ xy : (Fin n → Bool) × (Fin L → Bool),
            {z : Fin L → Fin (2 * k - 1) → Bool //
              mainOK xy.2 ∧ ∀ e : Fin L,
                doubleChainOK k hk (anchorVal xy.1 xy.2 e) (xy.2 e) (z e)} :=
        (Equiv.subtypeEquiv splitAssign
          (q := fun p : Σ _ : (Fin n → Bool) × (Fin L → Bool),
              (Fin L → Fin (2 * k - 1) → Bool) ↦
            mainOK p.1.2 ∧ ∀ e : Fin L,
              doubleChainOK k hk (anchorVal p.1.1 p.1.2 e) (p.1.2 e) (p.2 e))
          fun σ ↦ by
            rcases hs : splitAssign σ with ⟨⟨x, y⟩, z⟩
            have hσ : σ = splitAssign.symm ⟨(x, y), z⟩ := by
              simpa using congrArg splitAssign.symm hs
            dsimp only
            exact hσ ▸ heval_iff x y z).trans
          { toFun := fun ⟨⟨xy, z⟩, h⟩ ↦ ⟨xy, ⟨z, h⟩⟩
            invFun := fun ⟨xy, ⟨z, h⟩⟩ ↦ ⟨⟨xy, z⟩, h⟩
            left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
            right_inv := fun ⟨_, ⟨_, _⟩⟩ ↦ rfl }
      rw [Fintype.card_congr eSub, Fintype.card_sigma]
      refine Finset.sum_congr rfl fun xy _ ↦ ?_
      split_ifs with hm
      · let ePi : {z : Fin L → Fin (2 * k - 1) → Bool //
            mainOK xy.2 ∧ ∀ e : Fin L, doubleChainOK k hk (anchorVal xy.1 xy.2 e) (xy.2 e) (z e)} ≃
            ∀ e : Fin L, {w : Fin (2 * k - 1) → Bool //
              doubleChainOK k hk (anchorVal xy.1 xy.2 e) (xy.2 e) w} :=
          { toFun := fun ⟨z, ⟨_, hz⟩⟩ e ↦ ⟨z e, hz e⟩
            invFun := fun f ↦ ⟨fun e ↦ (f e).1, ⟨hm, fun e ↦ (f e).2⟩⟩
            left_inv := fun ⟨_, _⟩ ↦ rfl
            right_inv := fun _ ↦ rfl }
        rw [Fintype.card_congr ePi, Fintype.card_pi]
      · rw [Fintype.card_eq_zero_iff]
        exact ⟨fun ⟨_, h⟩ ↦ hm h.1⟩
    rw [hcard_sig]
    let yCanon (x : Fin n → Bool) (e : Fin L) : Bool := x ⟨lits[e.1].1, hlits_v e⟩
    have hanchor_iff : ∀ (x : Fin n → Bool) (y : Fin L → Bool),
        (∀ e : Fin L, anchorVal x y e = y e) ↔ y = yCanon x := by
      intro x y
      constructor
      · intro hall
        ext e
        have hstrong : ∀ m : ℕ, ∀ hm : m < L, y ⟨m, hm⟩ = x ⟨lits[m].1, hlits_v ⟨m, hm⟩⟩ := by
          intro m
          refine Nat.strong_induction_on m fun m ih hm ↦ ?_
          have heq := (hall ⟨m, hm⟩).symm
          dsimp only [anchorVal] at heq
          split at heq
          next hgl => exact heq
          next ep hgl =>
            have hmem := List.mem_of_getLast? hgl
            have hf := List.mem_filter.mp hmem
            have hep_lt : ep < m := List.mem_range.mp hf.1
            have hvar_eq : (lits.getD ep (0, false)).1 = (lits.getD m (0, false)).1 :=
              of_decide_eq_true hf.2
            have hep_L : ep < L := lt_trans hep_lt hm
            rw [List.getD_eq_getElem _ _ hep_L, List.getD_eq_getElem _ _ hm] at hvar_eq
            rw [heq, ih ep hep_lt hep_L]
            congr 1; ext; exact hvar_eq
        exact hstrong e.1 e.2
      · rintro rfl e
        dsimp only [anchorVal, yCanon]
        split
        next hgl => rfl
        next ep hgl =>
          have hmem := List.mem_of_getLast? hgl
          have hf := List.mem_filter.mp hmem
          have hep_L : ep < L := lt_trans (List.mem_range.mp hf.1) e.2
          have hvar_eq : (lits.getD ep (0, false)).1 = (lits.getD e.1 (0, false)).1 :=
            of_decide_eq_true hf.2
          rw [List.getD_eq_getElem _ _ hep_L, List.getD_eq_getElem _ _ e.2] at hvar_eq
          congr 1; ext; exact hvar_eq
    have hmain_yCanon : ∀ x : Fin n → Bool,
        mainOK (yCanon x) ↔ evalDeclaredCNF φ x = true := by
      intro x
      rw [evalDeclaredCNF_eq_eval]
      rw [← eval_normCNF_eq hwf]
      dsimp only [mainOK, yCanon]
      simp only [CNF.eval, List.all_eq_true]
      constructor
      · intro hm c hc
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hc
        obtain ⟨i, hi_sat⟩ := hm ⟨j, hj⟩
        rw [Clause.eval, List.any_eq_true]
        refine ⟨Cs[j][i.1], List.getElem_mem i.2, ?_⟩
        have he_lt : litPrefixLen Cs j + i.1 < L := litPrefixLen_lt_add Cs hj i.2
        have hget : lits[litPrefixLen Cs j + i.1]'he_lt = Cs[j][i.1] :=
          getElem_flatLits_add Cs hj i.2
        have hv_lt : Cs[j][i.1].1 < n := hget ▸ hlits_v ⟨litPrefixLen Cs j + i.1, he_lt⟩
        dsimp only [Literal.eval]
        rw [dite_eq_left hv_lt]
        convert hi_sat using 2
        congr 1; ext; exact congrArg Prod.fst hget.symm
      · intro hsat j
        have hcj := hsat Cs[j.1] (List.getElem_mem j.2)
        rw [Clause.eval, List.any_eq_true] at hcj
        obtain ⟨lit, hlit_mem, hlit_ev⟩ := hcj
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hlit_mem
        refine ⟨⟨i, hi⟩, ?_⟩
        have he_lt : litPrefixLen Cs j.1 + i < L := litPrefixLen_lt_add Cs j.2 hi
        have hget : lits[litPrefixLen Cs j.1 + i]'he_lt = Cs[j.1][i] :=
          getElem_flatLits_add Cs j.2 hi
        have hv_lt : Cs[j.1][i].1 < n := hget ▸ hlits_v ⟨litPrefixLen Cs j.1 + i, he_lt⟩
        dsimp only [Literal.eval] at hlit_ev
        rw [dite_eq_left hv_lt] at hlit_ev
        convert hlit_ev using 2
        congr 1; ext; exact congrArg Prod.fst hget
    -- Reduce the sum modulo `M`
    have hterm_mod : ∀ xy : (Fin n → Bool) × (Fin L → Bool),
        (if mainOK xy.2 then
          ∏ e : Fin L,
            Fintype.card {w : Fin (2 * k - 1) → Bool //
              doubleChainOK k hk (anchorVal xy.1 xy.2 e) (xy.2 e) w}
         else 0) ≡
        (if xy.2 = yCanon xy.1 ∧ evalDeclaredCNF φ xy.1 = true then
          Nat.fib (k - 1) ^ (2 * L)
         else 0) [MOD M] := by
      rintro ⟨x, y⟩
      dsimp only
      have hprod_m :
          (∏ e : Fin L,
            Fintype.card {w : Fin (2 * k - 1) → Bool //
              doubleChainOK k hk (anchorVal x y e) (y e) w}) ≡
          (∏ e : Fin L, if anchorVal x y e = y e then Nat.fib (k - 1) ^ 2 else 0) [MOD M] :=
        prod_modEq M Finset.univ _ _ fun e _ ↦ doubleChainOK_card_mod k M hk hM _ _
      by_cases hy : y = yCanon x
      · subst hy
        have hall : ∀ e : Fin L, anchorVal x (yCanon x) e = yCanon x e :=
          (hanchor_iff x (yCanon x)).mpr rfl
        have hprod_val :
            (∏ e : Fin L,
              if anchorVal x (yCanon x) e = yCanon x e then Nat.fib (k - 1) ^ 2 else 0) =
            Nat.fib (k - 1) ^ (2 * L) := by
          simp [hall, Finset.prod_const, ← Nat.pow_mul]
        rw [hprod_val] at hprod_m
        by_cases hsat : evalDeclaredCNF φ x = true
        · have hm : mainOK (yCanon x) := (hmain_yCanon x).mpr hsat
          simpa [hm, hsat] using hprod_m
        · have hm : ¬ mainOK (yCanon x) := mt (hmain_yCanon x).mp hsat
          simp [hm, hsat, Nat.ModEq]
      · obtain ⟨e₀, he₀⟩ := not_forall.mp (mt (hanchor_iff x y).mp hy)
        have hzero :
            (∏ e : Fin L, if anchorVal x y e = y e then Nat.fib (k - 1) ^ 2 else 0) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ e₀) (by simp [he₀])
        rw [hzero] at hprod_m
        by_cases hm : mainOK y
        · simpa [hm, hy] using hprod_m
        · simp [hm, hy, Nat.ModEq]
    have hsum1 := sum_modEq M Finset.univ _ _ fun xy _ ↦ hterm_mod xy
    have hsum_eval :
        (∑ xy : (Fin n → Bool) × (Fin L → Bool),
          if xy.2 = yCanon xy.1 ∧ evalDeclaredCNF φ xy.1 = true then
            Nat.fib (k - 1) ^ (2 * L)
          else 0) =
        Nat.fib (k - 1) ^ (2 * L) * φ.modelCount := by
      rw [Fintype.sum_prod_type]
      have hinner : ∀ x : Fin n → Bool,
          (∑ y : Fin L → Bool,
            if y = yCanon x ∧ evalDeclaredCNF φ x = true then Nat.fib (k - 1) ^ (2 * L) else 0) =
          if evalDeclaredCNF φ x = true then Nat.fib (k - 1) ^ (2 * L) else 0 := by
        intro x
        rw [Finset.sum_eq_single (yCanon x)]
        · simp
        · intro y _ hne; simp [hne]
        · intro habs; exact (habs (Finset.mem_univ _)).elim
      simp_rw [hinner]
      rw [modelCount_eq_card_satisfying φ, ← Finset.sum_filter, Finset.sum_const,
        smul_eq_mul, mul_comm]
    exact hsum1.trans (by rw [hsum_eval])
  · have hwff : φ.wellFormed = false :=
      Bool.eq_false_iff.mpr (mt φ.wellFormed_eq_true_iff.mp hwf)
    have h0_in : SharpDeclaredSAT φ = 0 := SharpDeclaredSAT_of_wellFormed_false hwff
    have h0_out : SharpDeclaredSAT (toCubicDeclaredCNF k φ) = 0 := by
      rw [SharpDeclaredSAT_of_wellFormed (toCubicDeclaredCNF_wellFormed k φ),
        toCubicDeclaredCNF_of_not_wellFormed k hwff]
      exact CNF.modelCountOn_eq_zero_of_nil_mem (List.mem_singleton_self _) _
    rw [h0_in, h0_out, mul_zero]

/-! ### 3. Lemma 13a (`sattocubicsatlemma`) and Theorem 6 (`sattocubicsattheorem`) -/

/-- **Lemma 13 (`sattocubicsatlemma`, `qpl_paper.tex:643–658`)**: given `k > 1`,
`toCubicDeclaredCNF k` is a polynomial-time procedure (uniformly in unary `k` and `φ`) mapping any
CNF formula `φ` (`n` variables, `m` clauses) to a `3DEG-SAT` instance with `O(nmk)` variables and
clauses preserving maximum clause width (`w ≥ 2`), positivity/monotonicity, and bipartiteness, such
that `#(toCubicDeclaredCNF k φ) ≡ F_{k - 1}^{K(φ)} * #φ [MOD F_k]` for polynomial-time computable
`K(φ) = 2 * cubicChainNumOccs φ`. -/
theorem sattocubicsatlemma (k : ℕ) (hk : 1 < k) :
    ComputableInPolyTime (toCubicDeclaredCNF k) encUnaryDeclaredCNF encUnaryDeclaredCNF ∧
    ComputableInPolyTime (fun p : ℕ × DeclaredCNF ↦ toCubicDeclaredCNF p.1 p.2)
      (encPair encUnary encUnaryDeclaredCNF) encUnaryDeclaredCNF ∧
    ComputableInPolyTime (fun φ ↦ 2 * cubicChainNumOccs φ) encUnaryDeclaredCNF encUnary ∧
    (∀ φ, IsThreeDegCNF (toCubicDeclaredCNF k φ)) ∧
    (∀ w ≥ 2, ∀ φ, IsKSAT w φ → IsKSAT w (toCubicDeclaredCNF k φ)) ∧
    (∀ φ, IsPositiveCNF φ → IsPositiveCNF (toCubicDeclaredCNF k φ)) ∧
    (∀ φ, IsBipartiteCNF φ → IsBipartiteCNF (toCubicDeclaredCNF k φ)) ∧
    (∀ φ, (toCubicDeclaredCNF k φ).numVars ≤
        φ.numVars + 2 * φ.numVars * φ.formula.length * k ∧
      (toCubicDeclaredCNF k φ).formula.length ≤
        φ.formula.length + 2 * φ.numVars * φ.formula.length * k + 1) ∧
    (∀ φ, SharpDeclaredSAT (toCubicDeclaredCNF k φ) ≡
      Nat.fib (k - 1) ^ (2 * cubicChainNumOccs φ) * SharpDeclaredSAT φ [MOD Nat.fib k]) := by
  have hk_cnt : ComputableInPolyTime (fun φ ↦ 2 * cubicChainNumOccs φ)
      encUnaryDeclaredCNF encUnary := by
    have h1 : ComputableInPolyTime (fun φ ↦ cubicChainNumOccs φ + cubicChainNumOccs φ)
        encUnaryDeclaredCNF encUnary := by
      have hc := computableInPolyTime_cubicChainNumOccs
      fun_prop
    exact h1.of_enc_eq fun φ ↦ by congr 1; omega
  have hsize : ∀ φ, (toCubicDeclaredCNF k φ).numVars ≤
      φ.numVars + 2 * φ.numVars * φ.formula.length * k ∧
      (toCubicDeclaredCNF k φ).formula.length ≤
        φ.formula.length + 2 * φ.numVars * φ.formula.length * k + 1 := by
    intro φ
    by_cases hwf : φ.wellFormed = true
    · have hk0 : k ≠ 0 := by omega
      rw [toCubicDeclaredCNF_of_wellFormed hk0 hwf]
      dsimp only
      set Cs := normCNF φ.numVars φ.formula
      set L := (flatLits Cs).length
      have hCs_len : Cs.length ≤ φ.formula.length := length_normCNF_le φ.numVars φ.formula
      have hL_le : L ≤ φ.numVars * φ.formula.length := by
        have hlen_sum : ∀ r ≤ Cs.length, litPrefixLen Cs r ≤ φ.numVars * r := by
          intro r
          induction r with
          | zero => intro _; rw [litPrefixLen_zero]; exact Nat.zero_le _
          | succ r ih =>
            intro hr
            have hr' : r < Cs.length := hr
            rw [litPrefixLen_succ, List.getD_eq_getElem _ _ hr']
            obtain ⟨c₀, _, _, hc_eq⟩ := mem_normCNF_iff.mp (List.getElem_mem hr')
            have hc_len : Cs[r].length ≤ φ.numVars := by
              rw [← hc_eq]; exact length_normClause_le_n φ.numVars c₀
            have := ih (Nat.le_of_succ_le hr)
            nlinarith
        rw [show L = litPrefixLen Cs Cs.length from flatLits_length Cs]
        exact (hlen_sum Cs.length le_rfl).trans (Nat.mul_le_mul_left _ hCs_len)
      have h2k : L + L * (2 * k - 1) = 2 * L * k := by
        have : 1 + (2 * k - 1) = 2 * k := by omega
        calc L + L * (2 * k - 1) = L * (1 + (2 * k - 1)) := by ring
          _ = L * (2 * k) := by rw [this]
          _ = 2 * L * k := by ring
      have h2Lk_le : 2 * L * k ≤ 2 * φ.numVars * φ.formula.length * k := by
        have h1 : 2 * L * k ≤ 2 * (φ.numVars * φ.formula.length) * k :=
          Nat.mul_le_mul_right k (Nat.mul_le_mul_left 2 hL_le)
        nlinarith
      constructor
      · omega
      · simp only [List.length_append, List.length_map, List.length_range, List.length_flatMap]
        have hsum_2k : ((List.range L).map fun _ ↦ 2 * k).sum = L * (2 * k) := by
          simp
        rw [hsum_2k]
        have hL2k_eq : L * (2 * k) = 2 * L * k := by ring
        omega
    · have hwf_f : φ.wellFormed = false := Bool.eq_false_iff.mpr hwf
      rw [toCubicDeclaredCNF_of_not_wellFormed k hwf_f]
      simp
  exact ⟨computableInPolyTime_toCubicDeclaredCNF k, computableInPolyTime_toCubicDeclaredCNF_pair,
    hk_cnt,
    toCubicDeclaredCNF_isThreeDeg k,
    fun w hw φ hφ ↦ toCubicDeclaredCNF_isKSAT hw k hφ,
    fun φ hφ ↦ toCubicDeclaredCNF_isPositive k hφ,
    fun φ hφ ↦ toCubicDeclaredCNF_isBipartite k hφ,
    hsize,
    fun φ ↦ SharpDeclaredSAT_toCubicDeclaredCNF_mod k (Nat.fib k) (by omega) (dvd_refl _) φ⟩

/-- Exact congruence modulo `M` at any even parameter `2 * m` (`m ≥ 1`) when `M ∣ F_{2 m}`:
`SharpModDeclaredSAT M (toCubicDeclaredCNF (2 * m) φ) = SharpModDeclaredSAT M φ`. -/
theorem SharpModDeclaredSAT_toCubicDeclaredCNF_even {m M : ℕ} (hm : 1 ≤ m)
    (hdvd : M ∣ Nat.fib (2 * m)) (φ : DeclaredCNF) :
    SharpModDeclaredSAT M (toCubicDeclaredCNF (2 * m) φ) = SharpModDeclaredSAT M φ := by
  have hmod := SharpDeclaredSAT_toCubicDeclaredCNF_mod (2 * m) M (by omega) hdvd φ
  have hpow1 : Nat.fib (2 * m - 1) ^ (2 * cubicChainNumOccs φ) ≡ 1 [MOD M] := by
    rw [Nat.pow_mul]
    simpa using (fib_two_mul_pred_sq_modEq_one hm hdvd).pow (cubicChainNumOccs φ)
  exact hmod.trans ((hpow1.mul_right (SharpDeclaredSAT φ)).trans (by rw [one_mul]))

/-- Restricted domain `3DEG-kSAT`. -/
def threeDegKSATSet (w : ℕ) : Set DeclaredCNF :=
  {φ | IsThreeDegCNF φ ∧ IsKSAT w φ}

/-- Restricted domain `3DEG-SAT`. -/
def threeDegSATSet : Set DeclaredCNF :=
  {φ | IsThreeDegCNF φ}

/-- **Theorem 6, Part 1 (, `qpl_paper.tex:660–664`)**: for every
`M ≥ 1` and `w ≥ 2`, `#_M 3DEG-wSAT` and `#_M 3DEG-SAT` are `#_M P`-complete. -/
theorem sattocubicsattheorem_part1 (M : ℕ) (hM : 1 ≤ M) (w : ℕ) (hw : 2 ≤ w) :
    SharpModPComplete M (encRestricted (threeDegKSATSet w))
      (sharpModRestricted M (threeDegKSATSet w)) ∧
    SharpModPComplete M (encRestricted threeDegSATSet)
      (sharpModRestricted M threeDegSATSet) := by
  obtain ⟨m, hm1, hdvd_m⟩ := lemma10_exists_fib_dvd M hM
  have hdvd_2m : M ∣ Nat.fib (2 * m) := dvd_trans hdvd_m (fib_dvd_two_mul m)
  let rFn (φ : DeclaredCNF) : DeclaredCNF := toCubicDeclaredCNF (2 * m) (toTwoSATMod M φ)
  have hr_pt : ComputableInPolyTime rFn encUnaryDeclaredCNF encUnaryDeclaredCNF :=
    (computableInPolyTime_toCubicDeclaredCNF (2 * m)).comp (computableInPolyTime_toTwoSATMod M)
  have hbound : ComputableInPolyTime (fun φ : DeclaredCNF ↦ (rFn φ).numVars + 1)
      encUnaryDeclaredCNF encUnary :=
    ComputableInPolyTime.unary_add' (computableInPolyTime_declaredNumVars.comp hr_pt)
      (ComputableInPolyTime.const 1)
  rcases eq_or_lt_of_le hM with rfl | hM2
  · have htriv : ∀ (S : Set DeclaredCNF) (φ₀ : S),
        SharpModPComplete 1 (encRestricted S) (sharpModRestricted 1 S) := by
      intro S φ₀
      refine ⟨sharpModRestricted_mem_SharpModP 1 S, fun α encA f hf ↦ ?_⟩
      have hf0 : f = 0 := mem_SharpModP_one.mp hf
      subst hf0
      exact countingTuringReducible_of_singleQuery (fun _ ↦ φ₀) (fun _ ↦ 1) (fun _ ↦ 0)
        (ComputableInPolyTime.const φ₀) (ComputableInPolyTime.const 1)
        (ComputableInPolyTime.const 0)
        (fun _ ↦ by
          change (SharpDeclaredSAT φ₀.1 % 1).size ≤ 1
          rw [Nat.mod_one]; decide)
        (fun _ ↦ rfl)
    have hmem0 : (⟨0, [[]]⟩ : DeclaredCNF) ∈ threeDegKSATSet w :=
      ⟨⟨fun v hv ↦ by simp [CNF.vars] at hv, fun _ _ ↦ by simp⟩,
       ⟨fun v hv ↦ by simp [CNF.vars] at hv,
        fun c hc ↦ List.mem_singleton.mp hc ▸ by simp⟩⟩
    exact ⟨htriv _ ⟨⟨0, [[]]⟩, hmem0⟩, htriv _ ⟨⟨0, [[]]⟩, hmem0.1⟩⟩
  · have hmem_k : ∀ φ, rFn φ ∈ threeDegKSATSet w := fun φ ↦
      have h2 := (toTwoSATMod_spec hM2 φ).1
      ⟨toCubicDeclaredCNF_isThreeDeg (2 * m) _,
       toCubicDeclaredCNF_isKSAT hw (2 * m) ⟨h2.1, fun c hc ↦ (h2.2 c hc).trans hw⟩⟩
    have hspec : ∀ φ, SharpModDeclaredSAT M (rFn φ) = SharpModDeclaredSAT M φ := fun φ ↦ by
      dsimp only [rFn]
      rw [SharpModDeclaredSAT_toCubicDeclaredCNF_even hm1 hdvd_2m, (toTwoSATMod_spec hM2 φ).2.2.2]
    have hred_k : CountingTuringReducible encUnaryDeclaredCNF (encRestricted (threeDegKSATSet w))
        (SharpModDeclaredSAT M) (sharpModRestricted M (threeDegKSATSet w)) :=
      countingTuringReducible_to_modRestricted rFn (fun φ ↦ (rFn φ).numVars + 1) (fun p ↦ p.2)
        hmem_k hr_pt hbound (ComputableInPolyTime.snd _ _)
        (fun _ ↦ (Nat.size_le_size (Nat.mod_le _ _)).trans (SharpDeclaredSAT_size_le _)) hspec
    have hred_all : CountingTuringReducible encUnaryDeclaredCNF (encRestricted threeDegSATSet)
        (SharpModDeclaredSAT M) (sharpModRestricted M threeDegSATSet) :=
      countingTuringReducible_to_modRestricted rFn (fun φ ↦ (rFn φ).numVars + 1) (fun p ↦ p.2)
        (fun φ ↦ (hmem_k φ).1) hr_pt hbound (ComputableInPolyTime.snd _ _)
        (fun _ ↦ (Nat.size_le_size (Nat.mod_le _ _)).trans (SharpDeclaredSAT_size_le _)) hspec
    exact ⟨⟨sharpModRestricted_mem_SharpModP M _,
        SharpModPHard.trans unaryDeclaredCNFDecoder
          (SharpModDeclaredSAT_sharpModPComplete M).2 hred_k⟩,
      ⟨sharpModRestricted_mem_SharpModP M _,
        SharpModPHard.trans unaryDeclaredCNFDecoder
          (SharpModDeclaredSAT_sharpModPComplete M).2 hred_all⟩⟩

private lemma sharpDeclaredSAT_toCubic_exact_mod (ψ : DeclaredCNF) :
    SharpDeclaredSAT (toCubicDeclaredCNF (2 * (ψ.numVars + 3)) ψ) %
      Nat.fib (2 * (ψ.numVars + 3)) = SharpDeclaredSAT ψ := by
  have hm1 : 1 ≤ ψ.numVars + 3 := Nat.le_add_left 1 _
  have hmod := SharpModDeclaredSAT_toCubicDeclaredCNF_even hm1
    (dvd_refl (Nat.fib (2 * (ψ.numVars + 3)))) ψ
  simp only [SharpModDeclaredSAT_eq_mod] at hmod
  exact hmod.trans (Nat.mod_eq_of_lt
    ((SharpDeclaredSAT_le_two_pow ψ).trans_lt (two_pow_lt_fib_even ψ.numVars)))

/-- **Theorem 6, Part 2 (, `qpl_paper.tex:660–676`)**: for every
`w ≥ 2`, `#3DEG-wSAT` and `#3DEG-SAT` are `#P`-complete. -/
theorem sattocubicsattheorem_part2 (w : ℕ) (hw : 2 ≤ w) :
    CountingTuringComplete (encRestricted (threeDegKSATSet w))
      (sharpRestricted (threeDegKSATSet w)) ∧
    CountingTuringComplete (encRestricted threeDegSATSet)
      (sharpRestricted threeDegSATSet) := by
  let twoOf (φ : DeclaredCNF) : DeclaredCNF := toTwoSATExact φ
  let mOf (φ : DeclaredCNF) : ℕ := (twoOf φ).numVars + 3
  let kOf (φ : DeclaredCNF) : ℕ := 2 * mOf φ
  let rFn (φ : DeclaredCNF) : DeclaredCNF := toCubicDeclaredCNF (kOf φ) (twoOf φ)
  have htwo_pt : ComputableInPolyTime twoOf encUnaryDeclaredCNF encUnaryDeclaredCNF :=
    computableInPolyTime_toTwoSATExact
  have hm_pt : ComputableInPolyTime mOf encUnaryDeclaredCNF encUnary :=
    ComputableInPolyTime.unary_add' (computableInPolyTime_declaredNumVars.comp htwo_pt)
      (ComputableInPolyTime.const 3)
  have hk_pt : ComputableInPolyTime kOf encUnaryDeclaredCNF encUnary :=
    (ComputableInPolyTime.unary_add' hm_pt hm_pt).of_enc_eq fun φ ↦
      congrArg encUnary (Nat.two_mul (mOf φ))
  have hr_pt : ComputableInPolyTime rFn encUnaryDeclaredCNF encUnaryDeclaredCNF :=
    (computableInPolyTime_toCubicDeclaredCNF_pair.comp (hk_pt.prod htwo_pt)).of_enc_eq fun _ ↦ rfl
  have hbound : ComputableInPolyTime (fun φ : DeclaredCNF ↦ (rFn φ).numVars + 1)
      encUnaryDeclaredCNF encUnary :=
    ComputableInPolyTime.unary_add' (computableInPolyTime_declaredNumVars.comp hr_pt)
      (ComputableInPolyTime.const 1)
  let postFn (p : DeclaredCNF × ℕ) : ℕ :=
    (p.2 % Nat.fib (kOf p.1)) % (2 ^ p.1.numVars + 1)
  have hpost_pt : ComputableInPolyTime postFn (encPair encUnaryDeclaredCNF encNat) encNat := by
    have hfib_p : ComputableInPolyTime (fun p : DeclaredCNF × ℕ ↦ Nat.fib (kOf p.1))
        (encPair encUnaryDeclaredCNF encNat) encNat :=
      computableInPolyTime_fib_unary.comp (hk_pt.comp (ComputableInPolyTime.fst _ _))
    have hmod1 := ComputableInPolyTime.binary_mod' (ComputableInPolyTime.snd _ _) hfib_p
    have hpow_p : ComputableInPolyTime (fun p : DeclaredCNF × ℕ ↦ 2 ^ p.1.numVars + 1)
        (encPair encUnaryDeclaredCNF encNat) encNat := by
      have hn := computableInPolyTime_declaredNumVars.comp
        (ComputableInPolyTime.fst encUnaryDeclaredCNF encNat)
      have hp := ComputableInPolyTime.binary_two_pow.comp hn
      exact ComputableInPolyTime.binary_add' hp (ComputableInPolyTime.const 1)
    exact (ComputableInPolyTime.binary_mod' hmod1 hpow_p).of_enc_eq fun _ ↦ rfl
  have hspec : ∀ φ, postFn (φ, SharpDeclaredSAT (rFn φ)) = SharpDeclaredSAT φ := fun φ ↦
    (congrArg (· % (2 ^ φ.numVars + 1)) (sharpDeclaredSAT_toCubic_exact_mod (twoOf φ))).trans
      (SharpDeclaredSAT_eq_mod_toTwoSATExact φ)
  have hmem_k : ∀ φ, rFn φ ∈ threeDegKSATSet w := fun φ ↦
    have h2 := toTwoSATPowSucc_isKSAT le_rfl φ.numVars φ
    ⟨toCubicDeclaredCNF_isThreeDeg _ _,
     toCubicDeclaredCNF_isKSAT hw _ ⟨h2.1, fun c hc ↦ (h2.2 c hc).trans hw⟩⟩
  have hred_k : CountingTuringReducible encUnaryDeclaredCNF (encRestricted (threeDegKSATSet w))
      SharpDeclaredSAT (sharpRestricted (threeDegKSATSet w)) :=
    countingTuringReducible_to_restricted rFn (fun φ ↦ (rFn φ).numVars + 1) postFn
      hmem_k hr_pt hbound hpost_pt (fun _ ↦ SharpDeclaredSAT_size_le _) hspec
  have hred_all : CountingTuringReducible encUnaryDeclaredCNF (encRestricted threeDegSATSet)
      SharpDeclaredSAT (sharpRestricted threeDegSATSet) :=
    countingTuringReducible_to_restricted rFn (fun φ ↦ (rFn φ).numVars + 1) postFn
      (fun φ ↦ (hmem_k φ).1) hr_pt hbound hpost_pt (fun _ ↦ SharpDeclaredSAT_size_le _) hspec
  refine ⟨?_, ?_⟩
  · rw [← SharpModPComplete_zero_iff]
    exact ⟨by rw [SharpModP_zero]; exact sharpRestricted_mem_SharpP _,
      SharpModPHard.trans unaryDeclaredCNFDecoder
        ((SharpModPComplete_zero_iff.mpr SharpDeclaredSAT_countingTuringComplete).2) hred_k⟩
  · rw [← SharpModPComplete_zero_iff]
    exact ⟨by rw [SharpModP_zero]; exact sharpRestricted_mem_SharpP _,
      SharpModPHard.trans unaryDeclaredCNFDecoder
        ((SharpModPComplete_zero_iff.mpr SharpDeclaredSAT_countingTuringComplete).2) hred_all⟩

end Papers.arxiv_2304_02524

end
