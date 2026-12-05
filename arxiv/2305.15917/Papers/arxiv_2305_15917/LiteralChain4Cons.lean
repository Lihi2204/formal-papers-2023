module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leif Eriksson, Victor Lagerkvist, "A Fast
   Algorithm for Consistency Checking Partially Ordered Time", arXiv:2305.15917,
   https://arxiv.org/abs/2305.15917. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_15917.LiteralChainBase
import Mathlib.Tactic.Linarith

/-!
# 4-Consistency of the Literal Chain Reduction (`lem:Rpoly`, `main.tex:707`)

This module establishes `satBuildInstance_fourConsistent_and_consistent`: every `r ∈ f u v` in
`satBuildInstance φ` extends to a globally consistent height-≤3 poset, yielding `IsTOP P`,
`composePO P f = f`, `IsFourConsistent f`, and `IsConsistentMultiRelNet f`.
-/

public section

namespace Papers.arxiv_2305_15917

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM

/-! ### Factored Node-Kind & Layer Helpers -/

/-- Adjacent literal pair nodes `(a_t, b_t)` carry identical `(var, pol)` metadata. -/
public theorem satNodes_samePair_val_eq (φ : CNF ℕ) (u v : Fin (satNodes φ).length)
    (hu3 : ((satNodes φ)[u.val]).1.1.2 = 3) (hv4 : ((satNodes φ)[v.val]).1.1.2 = 4)
    (hstep : u.val + 1 = v.val) :
    ((satNodes φ)[u.val]).2 = ((satNodes φ)[v.val]).2 := by
  have hinv_u := satNodes_invariants φ u
  have hinv_v := satNodes_invariants φ v
  have hlen := satNodes_length φ
  set K := (flatLits φ).length
  have hu_ge : 3 ≤ u.val := by
    by_contra hlt
    have : u.val = 0 ∨ u.val = 1 ∨ u.val = 2 := by omega
    rcases this with h | h | h
    · have := hinv_u.1.mp h; omega
    · have := hinv_u.2.1.mp h; omega
    · have := hinv_u.2.2.1.mp h; omega
  have hv_lt : v.val < 3 + 2 * K := by
    by_contra hge
    have : v.val = 3 + 2 * K ∨ v.val = 4 + 2 * K ∨ v.val = 5 + 2 * K := by omega
    rcases this with h | h | h
    · have := hinv_v.2.2.2.1.mp h; omega
    · have := hinv_v.2.2.2.2.1.mp h; omega
    · have := hinv_v.2.2.2.2.2.1.mp h; omega
  have hu_m := satNodes_mid_getElem φ u.val hu_ge (by omega)
  have hv_m := satNodes_mid_getElem φ v.val (by omega) hv_lt
  have heven : (u.val - 3) % 2 = 0 := by
    by_contra hodd; simp only [hodd, ↓reduceIte] at hu_m
    have := congrArg (fun s : SatNode => s.1.1.2) hu_m; dsimp at this; omega
  have hodd : (v.val - 3) % 2 ≠ 0 := by omega
  have hdiv : (u.val - 3) / 2 = (v.val - 3) / 2 := by omega
  simp only [heven, hodd, ↓reduceIte] at hu_m hv_m
  have h1 := congrArg Prod.snd hu_m; have h2 := congrArg Prod.snd hv_m
  dsimp at h1 h2; rw [h1, h2]; congr 1; simp [hdiv]

private theorem satNodes_kind_cases (φ : CNF ℕ) (i : Fin (satNodes φ).length) :
    (((satNodes φ)[i.val]).1.1.2 = 0 ∧ ((satNodes φ)[i.val]).1.2 = 0) ∨
    ((((satNodes φ)[i.val]).1.1.2 = 1 ∨ ((satNodes φ)[i.val]).1.1.2 = 2) ∧
      ((satNodes φ)[i.val]).1.2 = 1) ∨
    ((((satNodes φ)[i.val]).1.1.2 = 3 ∨ ((satNodes φ)[i.val]).1.1.2 = 4) ∧
      2 ≤ ((satNodes φ)[i.val]).1.2 ∧ ((satNodes φ)[i.val]).1.2 < φ.length + 2) ∨
    ((((satNodes φ)[i.val]).1.1.2 = 5 ∨ ((satNodes φ)[i.val]).1.1.2 = 6) ∧
      ((satNodes φ)[i.val]).1.2 = φ.length + 2) ∨
    (((satNodes φ)[i.val]).1.1.2 = 7 ∧ ((satNodes φ)[i.val]).1.2 = φ.length + 3) := by
  have hinv := satNodes_invariants φ i
  have hk := hinv.2.2.2.2.2.2.2.2.2.2.2.1
  have hcases : ((satNodes φ)[i.val]).1.1.2 = 0 ∨ ((satNodes φ)[i.val]).1.1.2 = 1 ∨
      ((satNodes φ)[i.val]).1.1.2 = 2 ∨ ((satNodes φ)[i.val]).1.1.2 = 3 ∨
      ((satNodes φ)[i.val]).1.1.2 = 4 ∨ ((satNodes φ)[i.val]).1.1.2 = 5 ∨
      ((satNodes φ)[i.val]).1.1.2 = 6 ∨ ((satNodes φ)[i.val]).1.1.2 = 7 := by omega
  rcases hcases with h | h | h | h | h | h | h | h
  · exact Or.inl ⟨h, hinv.2.2.2.2.2.2.1 h⟩
  · exact Or.inr (Or.inl ⟨Or.inl h, hinv.2.2.2.2.2.2.2.1 (Or.inl h)⟩)
  · exact Or.inr (Or.inl ⟨Or.inr h, hinv.2.2.2.2.2.2.2.1 (Or.inr h)⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨Or.inl h, hinv.2.2.2.2.2.2.2.2.1 (Or.inl h)⟩))
  · exact Or.inr (Or.inr (Or.inl ⟨Or.inr h, hinv.2.2.2.2.2.2.2.2.1 (Or.inr h)⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨Or.inl h, hinv.2.2.2.2.2.2.2.2.2.1 (Or.inl h)⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨Or.inr h, hinv.2.2.2.2.2.2.2.2.2.1 (Or.inr h)⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨h, hinv.2.2.2.2.2.2.2.2.2.2.1 h⟩)))

/-- Only node kind `0` (`x`) resides in clause layer `0`. -/
public theorem satNodes_kind_of_layer0 (φ : CNF ℕ) (i : Fin (satNodes φ).length)
    (hl : ((satNodes φ)[i.val]).1.2 = 0) : ((satNodes φ)[i.val]).1.1.2 = 0 := by
  rcases satNodes_kind_cases φ i with ⟨h, _⟩ | ⟨_, h⟩ | ⟨_, h, _⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> omega

/-- Only node kind `7` (`y`) resides in clause layer `φ.length + 3`. -/
public theorem satNodes_kind_of_layer_last (φ : CNF ℕ) (i : Fin (satNodes φ).length)
    (hl : ((satNodes φ)[i.val]).1.2 = φ.length + 3) : ((satNodes φ)[i.val]).1.1.2 = 7 := by
  rcases satNodes_kind_cases φ i with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, _, h⟩ | ⟨_, h⟩ | ⟨h, _⟩ <;> omega

/-- Any node of kind `≠ 7` has clause layer `< φ.length + 3`. -/
public theorem satNodes_kind_lt_7_layer_lt (φ : CNF ℕ) (i : Fin (satNodes φ).length)
    (hne : ((satNodes φ)[i.val]).1.1.2 ≠ 7) :
    ((satNodes φ)[i.val]).1.2 < φ.length + 3 := by
  rcases satNodes_kind_cases φ i with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, _, h⟩ | ⟨_, h⟩ | ⟨h, _⟩ <;> omega

/-- Any node of kind `≠ 0` has positive clause layer. -/
public theorem satNodes_kind_gt_0_layer_pos (φ : CNF ℕ) (i : Fin (satNodes φ).length)
    (hne : ((satNodes φ)[i.val]).1.1.2 ≠ 0) :
    0 < ((satNodes φ)[i.val]).1.2 := by
  by_contra h
  exact hne (satNodes_kind_of_layer0 φ i (by omega))

/-- Strictly smaller clause layer implies strictly smaller node index. -/
public theorem satNodes_lt_of_layer_lt (φ : CNF ℕ) (i j : Fin (satNodes φ).length)
    (hl : ((satNodes φ)[i.val]).1.2 < ((satNodes φ)[j.val]).1.2) : i.val < j.val := by
  by_contra hge
  have := (satNodes_invariants φ j).2.2.2.2.2.2.2.2.2.2.2.2 i (by omega)
  omega

/-- Build a `PartialOrder` from any strict partial order `R`. -/
@[instance_reducible]
private def mkStrictPO {V : Type*} (R : V → V → Prop)
    (hirr : ∀ i, ¬ R i i) (htr : ∀ i j k, R i j → R j k → R i k) : PartialOrder V where
  le a b := a = b ∨ R a b
  lt := R
  le_refl _ := Or.inl rfl
  le_trans _ _ _ h1 h2 := by
    rcases h1 with rfl | h1
    · exact h2
    · rcases h2 with rfl | h2
      · exact Or.inr h1
      · exact Or.inr (htr _ _ _ h1 h2)
  le_antisymm a _ h1 h2 := by
    rcases h1 with rfl | h1
    · rfl
    · rcases h2 with rfl | h2
      · rfl
      · exact absurd (htr _ _ _ h1 h2) (hirr a)
  lt_iff_le_not_ge a b :=
    ⟨fun h => ⟨Or.inr h, fun h2 => by
      rcases h2 with rfl | h2
      · exact hirr b h
      · exact hirr a (htr _ _ _ h h2)⟩,
     fun ⟨h1, h2⟩ => by
      rcases h1 with rfl | h1
      · exact absurd (Or.inl rfl) h2
      · exact h1⟩

/-! ### Global-Extension 4-Consistency Proof -/

private abbrev satF (φ : CNF ℕ) : MultiRelNet (Fin (satNodes φ).length) :=
  (satBuildInstance φ).pot.toMultiRelNet

private abbrev satIsL0 (φ : CNF ℕ) (i : Fin (satNodes φ).length) : Bool :=
  let k := ((satNodes φ)[i.val]).1.1.2
  k == 0 || k == 1 || k == 3 || k == 5

private abbrev satIsL1 (φ : CNF ℕ) (i : Fin (satNodes φ).length) : Bool :=
  let k := ((satNodes φ)[i.val]).1.1.2
  k == 2 || k == 4 || k == 6 || k == 7

private abbrev satIsSamePair (φ : CNF ℕ) (i j : Fin (satNodes φ).length) : Prop :=
  i.val < j.val ∧ ((satNodes φ)[i.val]).1.2 = ((satNodes φ)[j.val]).1.2 ∧
    let ku := ((satNodes φ)[i.val]).1.1.2
    let kv := ((satNodes φ)[j.val]).1.1.2
    (ku == 1 && kv == 2) || (ku == 5 && kv == 6) || (ku == 3 && kv == 4 && i.val + 1 == j.val)

private abbrev satLt0 (φ : CNF ℕ) (i j : Fin (satNodes φ).length) : Prop :=
  i.val < j.val ∧ (satF φ i j = {.lt} ∨ satIsSamePair φ i j)

private theorem satMrn_lt (φ : CNF ℕ) (i j : Fin (satNodes φ).length) (hij : i.val < j.val) :
    satF φ i j = (RawConstraint.mk 0 0
      (satEdgeMask (satNodes φ)[i.val] (satNodes φ)[j.val]).1.1
      (satEdgeMask (satNodes φ)[i.val] (satNodes φ)[j.val]).1.2
      (satEdgeMask (satNodes φ)[i.val] (satNodes φ)[j.val]).2.1
      (satEdgeMask (satNodes φ)[i.val] (satNodes φ)[j.val]).2.2).allowedSet :=
  satBuildInstance_mrn_of_lt φ i j hij

private theorem satMrn_lt_same (φ : CNF ℕ) (i j : Fin (satNodes φ).length) (hij : i.val < j.val)
    (hl : ((satNodes φ)[i.val]).1.2 = ((satNodes φ)[j.val]).1.2) :
    satF φ i j =
      (let m := if (((satNodes φ)[i.val]).1.1.2 == 1 && ((satNodes φ)[j.val]).1.1.2 == 2) ||
            (((satNodes φ)[i.val]).1.1.2 == 5 && ((satNodes φ)[j.val]).1.1.2 == 6) ||
            (((satNodes φ)[i.val]).1.1.2 == 3 && ((satNodes φ)[j.val]).1.1.2 == 4 &&
              i.val + 1 == j.val) then
          ((true, true), (false, false))
        else ((false, false), (true, false))
       (RawConstraint.mk 0 0 m.1.1 m.1.2 m.2.1 m.2.2).allowedSet) := by
  have hm := satEdgeMask_sameLayer ((satNodes φ)[i.val]) ((satNodes φ)[j.val]) hl
  rw [satNodes_idx_eq φ i.val i.isLt, satNodes_idx_eq φ j.val j.isLt] at hm
  exact (satMrn_lt φ i j hij).trans
    (congrArg (fun m : (Bool × Bool) × (Bool × Bool) =>
      (RawConstraint.mk 0 0 m.1.1 m.1.2 m.2.1 m.2.2).allowedSet) hm)

private theorem satMrn_lt_diff (φ : CNF ℕ) (i j : Fin (satNodes φ).length) (hij : i.val < j.val)
    (hl : ((satNodes φ)[i.val]).1.2 ≠ ((satNodes φ)[j.val]).1.2) :
    satF φ i j =
      (let ku := ((satNodes φ)[i.val]).1.1.2; let kv := ((satNodes φ)[j.val]).1.1.2
       let isA := fun k => k == 1 || k == 3 || k == 5
       let isB := fun k => k == 2 || k == 4 || k == 6
       let isComp := (ku == 3 || ku == 4) && (kv == 3 || kv == 4) &&
         (((satNodes φ)[i.val]).2.1 == ((satNodes φ)[j.val]).2.1) &&
         (((satNodes φ)[i.val]).2.2 != ((satNodes φ)[j.val]).2.2)
       let m := if (ku == 0 && kv == 7) || (ku == 0 && kv == 5) ||
             (ku == 2 && kv == 7) || (ku == 2 && kv == 5) || (ku == 4 && isA kv) then
           ((false, false), (true, false))
         else if (ku == 0 && kv == 2) || (ku == 5 && kv == 7) ||
             (isA ku && isB kv && (((satNodes φ)[j.val]).1.2 == ((satNodes φ)[i.val]).1.2 + 1) &&
               !isComp) then
           ((true, false), (false, false))
         else if ((isA ku && isA kv) || (isB ku && isB kv)) && isComp then
           ((false, false), (true, false))
         else ((true, false), (true, false))
       (RawConstraint.mk 0 0 m.1.1 m.1.2 m.2.1 m.2.2).allowedSet) :=
  (satMrn_lt φ i j hij).trans
    (congrArg (fun m : (Bool × Bool) × (Bool × Bool) =>
      (RawConstraint.mk 0 0 m.1.1 m.1.2 m.2.1 m.2.2).allowedSet)
      (satEdgeMask_diffLayer ((satNodes φ)[i.val]) ((satNodes φ)[j.val]) hl))

private theorem satMrn_self (φ : CNF ℕ) (i : Fin (satNodes φ).length) : satF φ i i = {.eq} :=
  satBuildInstance_mrn_self φ i

private theorem satMrn_gt (φ : CNF ℕ) (i j : Fin (satNodes φ).length) (hji : j.val < i.val) :
    satF φ i j = PotRel.invSet (satF φ j i) :=
  satBuildInstance_mrn_of_gt φ i j hji

private theorem satL0_L1_disj (φ : CNF ℕ) (i : Fin (satNodes φ).length) :
    ¬ (satIsL0 φ i = true ∧ satIsL1 φ i = true) := by
  rintro ⟨h0, h1⟩
  have hk := (satNodes_invariants φ i).2.2.2.2.2.2.2.2.2.2.2.1
  dsimp only [satIsL0, satIsL1] at h0 h1
  set k := ((satNodes φ)[i.val]).1.1.2
  have hxor : (k == 0 || k == 1 || k == 3 || k == 5) = true ↔
      (k == 2 || k == 4 || k == 6 || k == 7) = false := by
    interval_cases k <;> decide
  rw [hxor.mp h0] at h1; exact Bool.false_ne_true h1

private theorem satSym_f (φ : CNF ℕ) (i j : Fin (satNodes φ).length) (r : PotRel) :
    r ∈ satF φ i j ↔ r.inv ∈ satF φ j i := by
  rcases lt_trichotomy i.val j.val with hij | heq | hji
  · rw [satMrn_gt φ j i hij, PotRel.mem_invSet]
    have : r.inv.inv = r := by cases r <;> rfl
    rw [this]
  · have : i = j := Fin.ext heq; subst this; rw [satMrn_self φ]
    cases r <;> decide
  · rw [satMrn_gt φ i j hji, PotRel.mem_invSet]

private theorem satLt0_L0_L1 (φ : CNF ℕ) (i j : Fin (satNodes φ).length)
    (h : satLt0 φ i j) : satIsL0 φ i = true ∧ satIsL1 φ j = true := by
  rcases h with ⟨hij, hlt | ⟨_, _, hsp⟩⟩
  · dsimp only [satIsL0, satIsL1]
    by_cases hl : ((satNodes φ)[i.val]).1.2 = ((satNodes φ)[j.val]).1.2
    · rw [satMrn_lt_same φ i j hij hl] at hlt; dsimp only at hlt
      split_ifs at hlt <;> exact absurd hlt (by decide)
    · rw [satMrn_lt_diff φ i j hij hl] at hlt; dsimp only at hlt
      split_ifs at hlt with c1 c2 c3
      · exact absurd hlt (by decide)
      · simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at c2
        rcases c2 with (⟨h1, h2⟩ | ⟨h1, h2⟩) | ⟨⟨⟨hA, hB⟩, _⟩, _⟩
        · simp [h1, h2]
        · simp [h1, h2]
        · rcases hA with (h1 | h1) | h1 <;> rcases hB with (h2 | h2) | h2 <;> simp [h1, h2]
      · exact absurd hlt (by decide)
      · exact absurd hlt (by decide)
  · dsimp only [satIsL0, satIsL1]; revert hsp
    have hki := (satNodes_invariants φ i).2.2.2.2.2.2.2.2.2.2.2.1
    have hkj := (satNodes_invariants φ j).2.2.2.2.2.2.2.2.2.2.2.1
    set ku := ((satNodes φ)[i.val]).1.1.2; set kv := ((satNodes φ)[j.val]).1.1.2
    interval_cases ku <;> interval_cases kv <;> simp

private theorem satLt0_layer (φ : CNF ℕ) (i j : Fin (satNodes φ).length)
    (h : satLt0 φ i j) : ((satNodes φ)[i.val]).1.2 ≤ ((satNodes φ)[j.val]).1.2 :=
  (satNodes_invariants φ i).2.2.2.2.2.2.2.2.2.2.2.2 j (le_of_lt h.1)

private theorem satLt0_mem (φ : CNF ℕ) (i j : Fin (satNodes φ).length)
    (h : satLt0 φ i j) : PotRel.lt ∈ satF φ i j := by
  rcases h with ⟨hij, hlt | ⟨_, hlay, hsp⟩⟩
  · rw [hlt]; simp
  · rw [satMrn_lt_same φ i j hij hlay]; dsimp only
    simp only [hsp, ↓reduceIte]; decide

private theorem satPar_of_not_lt0 (φ : CNF ℕ) (i j : Fin (satNodes φ).length)
    (hij : i.val < j.val) (hnot : ¬ satLt0 φ i j) : PotRel.par ∈ satF φ i j := by
  by_cases hl : ((satNodes φ)[i.val]).1.2 = ((satNodes φ)[j.val]).1.2
  · rw [satMrn_lt_same φ i j hij hl]; dsimp only
    have hsp_b : ((((satNodes φ)[i.val]).1.1.2 == 1 && ((satNodes φ)[j.val]).1.1.2 == 2) ||
        (((satNodes φ)[i.val]).1.1.2 == 5 && ((satNodes φ)[j.val]).1.1.2 == 6) ||
        (((satNodes φ)[i.val]).1.1.2 == 3 && ((satNodes φ)[j.val]).1.1.2 == 4 &&
          i.val + 1 == j.val)) = false := by
      cases h : (((satNodes φ)[i.val]).1.1.2 == 1 && ((satNodes φ)[j.val]).1.1.2 == 2) ||
          (((satNodes φ)[i.val]).1.1.2 == 5 && ((satNodes φ)[j.val]).1.1.2 == 6) ||
          (((satNodes φ)[i.val]).1.1.2 == 3 && ((satNodes φ)[j.val]).1.1.2 == 4 &&
            i.val + 1 == j.val)
      · rfl
      · exact absurd ⟨hij, Or.inr ⟨hij, hl, h⟩⟩ hnot
    simp only [hsp_b, Bool.false_eq_true, ↓reduceIte]; decide
  · have hnot_lt : satF φ i j ≠ {.lt} := fun h => hnot ⟨hij, Or.inl h⟩
    rw [satMrn_lt_diff φ i j hij hl] at hnot_lt ⊢; dsimp only at hnot_lt ⊢
    split_ifs at hnot_lt ⊢ <;> first | exact absurd rfl hnot_lt | decide

private theorem satLt0_from_0 (φ : CNF ℕ) (i u : Fin (satNodes φ).length)
    (hiu : satLt0 φ i u) (hi0 : ((satNodes φ)[i.val]).1.1.2 = 0) :
    ((satNodes φ)[u.val]).1.1.2 = 2 := by
  rcases hiu.2 with hflt | ⟨_, _, hsp⟩
  · have hl : ((satNodes φ)[i.val]).1.2 < ((satNodes φ)[u.val]).1.2 := by
      have hli := (satNodes_invariants φ i).2.2.2.2.2.2.1 hi0
      have hu_ne0 : ((satNodes φ)[u.val]).1.1.2 ≠ 0 := fun h => by
        have := (satNodes_invariants φ i).1.mpr hi0
        have := (satNodes_invariants φ u).1.mpr h; have := hiu.1; omega
      have := satNodes_kind_gt_0_layer_pos φ u hu_ne0; omega
    rw [satMrn_lt_diff φ i u hiu.1 (ne_of_lt hl)] at hflt; dsimp only at hflt
    simp only [hi0] at hflt
    split_ifs at hflt with d1 d2 d3
    · exact absurd hflt (by decide)
    · simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at d2
      rcases d2 with (⟨_, h⟩ | ⟨h, _⟩) | ⟨⟨⟨hA, _⟩, _⟩, _⟩
      · exact h
      · omega
      · rcases hA with (h | h) | h <;> omega
    · exact absurd hflt (by decide)
    · exact absurd hflt (by decide)
  · simp only [hi0] at hsp; simp at hsp

private theorem satLt0_to_7 (φ : CNF ℕ) (v j : Fin (satNodes φ).length)
    (hvj : satLt0 φ v j) (hj7 : ((satNodes φ)[j.val]).1.1.2 = 7) :
    ((satNodes φ)[v.val]).1.1.2 = 5 := by
  rcases hvj.2 with hflt | ⟨_, _, hsp⟩
  · have hl : ((satNodes φ)[v.val]).1.2 < ((satNodes φ)[j.val]).1.2 := by
      have hlj := (satNodes_invariants φ j).2.2.2.2.2.2.2.2.2.2.1 hj7
      have hv_ne7 : ((satNodes φ)[v.val]).1.1.2 ≠ 7 := fun h => by
        have := (satNodes_invariants φ v).2.2.2.2.2.1.mpr h
        have := (satNodes_invariants φ j).2.2.2.2.2.1.mpr hj7; have := hvj.1; omega
      have := satNodes_kind_lt_7_layer_lt φ v hv_ne7; omega
    rw [satMrn_lt_diff φ v j hvj.1 (ne_of_lt hl)] at hflt; dsimp only at hflt
    simp only [hj7] at hflt
    split_ifs at hflt with d1 d2 d3
    · exact absurd hflt (by decide)
    · simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at d2
      rcases d2 with (⟨_, h⟩ | ⟨h, _⟩) | ⟨⟨⟨_, hB⟩, _⟩, _⟩
      · omega
      · exact h
      · rcases hB with (h | h) | h <;> omega
    · exact absurd hflt (by decide)
    · exact absurd hflt (by decide)
  · simp only [hj7] at hsp; simp at hsp

private theorem satCons_of_R (φ : CNF ℕ)
    (R : Fin (satNodes φ).length → Fin (satNodes φ).length → Prop)
    (hirr : ∀ i, ¬ R i i) (htr : ∀ i j k, R i j → R j k → R i k)
    (hchk : ∀ i j, i.val < j.val →
      (R i j → PotRel.lt ∈ satF φ i j) ∧ (R j i → PotRel.gt ∈ satF φ i j) ∧
      (¬ R i j → ¬ R j i → PotRel.par ∈ satF φ i j)) :
    ∀ i j : Fin (satNodes φ).length, inducedRel (mkStrictPO R hirr htr) i j ∈ satF φ i j := by
  intro i j
  rcases lt_trichotomy i.val j.val with hij | heq | hji
  · obtain ⟨h1, h2, h3⟩ := hchk i j hij
    by_cases hR : R i j
    · rw [(inducedRel_eq_lt_iff (mkStrictPO R hirr htr) i j).mpr hR]; exact h1 hR
    · by_cases hR' : R j i
      · rw [(inducedRel_eq_gt_iff (mkStrictPO R hirr htr) i j).mpr hR']; exact h2 hR'
      · have hrel : inducedRel (mkStrictPO R hirr htr) i j = .par := by
          rw [inducedRel_eq_par_iff]
          have hne : i ≠ j := fun h => by subst h; omega
          exact ⟨fun h => h.elim (fun he => hne he) hR,
            fun h => h.elim (fun he => hne he.symm) hR'⟩
        rw [hrel]; exact h3 hR hR'
  · have : i = j := Fin.ext heq; subst this
    rw [inducedRel_self, satMrn_self φ]; simp
  · rw [satSym_f φ, ← inducedRel_swap]
    obtain ⟨h1, h2, h3⟩ := hchk j i hji
    by_cases hR : R j i
    · rw [(inducedRel_eq_lt_iff (mkStrictPO R hirr htr) j i).mpr hR]; exact h1 hR
    · by_cases hR' : R i j
      · rw [(inducedRel_eq_gt_iff (mkStrictPO R hirr htr) j i).mpr hR']; exact h2 hR'
      · have hrel : inducedRel (mkStrictPO R hirr htr) j i = .par := by
          rw [inducedRel_eq_par_iff]
          have hne : j ≠ i := fun h => by subst h; omega
          exact ⟨fun h => h.elim (fun he => hne he) hR,
            fun h => h.elim (fun he => hne he.symm) hR'⟩
        rw [hrel]; exact h3 hR hR'

private theorem satLt0_irr (φ : CNF ℕ) (i : Fin (satNodes φ).length) : ¬ satLt0 φ i i :=
  fun ⟨h, _⟩ => Nat.lt_irrefl _ h

private theorem satLt0_tr (φ : CNF ℕ) (i j k : Fin (satNodes φ).length)
    (h1 : satLt0 φ i j) (h2 : satLt0 φ j k) : satLt0 φ i k :=
  False.elim (satL0_L1_disj φ j ⟨(satLt0_L0_L1 φ j k h2).1, (satLt0_L0_L1 φ i j h1).2⟩)

private theorem satLt0_valid (φ : CNF ℕ) :
    ∀ i j : Fin (satNodes φ).length,
      inducedRel (mkStrictPO (satLt0 φ) (satLt0_irr φ) (satLt0_tr φ)) i j ∈ satF φ i j :=
  satCons_of_R φ (satLt0 φ) (satLt0_irr φ) (satLt0_tr φ) fun i j hij =>
    ⟨satLt0_mem φ i j, fun hji => absurd hji.1 (by omega),
      fun h _ => satPar_of_not_lt0 φ i j hij h⟩

private theorem satBuildInstance_composePO (φ : CNF ℕ) :
    let P : PartialOrder (Fin (satNodes φ).length) :=
      poOfLayer fun i => (satTopLayers φ).getD i.val 0
    composePO P (satF φ) = satF φ := by
  intro P
  have hcls := satTopLayers_getD φ
  have hgt_same_top : ∀ i j : Fin (satNodes φ).length, i.val < j.val →
      PotRel.gt ∈ satF φ i j → (i.val + 1) / 2 = (j.val + 1) / 2 := by
    intro i j hij hgt
    by_cases hl : ((satNodes φ)[i.val]).1.2 = ((satNodes φ)[j.val]).1.2
    · rw [satMrn_lt_same φ i j hij hl] at hgt; dsimp only at hgt
      split_ifs at hgt with hsp
      · simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hsp
        have hinv_i := satNodes_invariants φ i; have hinv_j := satNodes_invariants φ j
        rcases hsp with (⟨h1, h2⟩ | ⟨h1, h2⟩) | ⟨⟨h1, _⟩, hstep⟩
        · rw [hinv_i.2.1.mpr h1, hinv_j.2.2.1.mpr h2]
        · rw [hinv_i.2.2.2.1.mpr h1, hinv_j.2.2.2.2.1.mpr h2]; omega
        · have hi_ge3 : 3 ≤ i.val := by
            by_contra hlt; have : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 := by omega
            rcases this with h | h | h
            · have := hinv_i.1.mp h; omega
            · have := hinv_i.2.1.mp h; omega
            · have := hinv_i.2.2.1.mp h; omega
          have hi_lt_mid : i.val < 3 + 2 * (flatLits φ).length := by
            by_contra hge
            have : i.val = 3 + 2 * (flatLits φ).length ∨
                i.val = 4 + 2 * (flatLits φ).length ∨
                i.val = 5 + 2 * (flatLits φ).length := by
              have := satNodes_length φ; omega
            rcases this with h | h | h
            · have := hinv_i.2.2.2.1.mp h; omega
            · have := hinv_i.2.2.2.2.1.mp h; omega
            · have := hinv_i.2.2.2.2.2.1.mp h; omega
          have hm := satNodes_mid_getElem φ i.val hi_ge3 hi_lt_mid
          have heven : (i.val - 3) % 2 = 0 := by
            by_contra hodd; simp only [hodd, ↓reduceIte] at hm
            have := congrArg (fun s : SatNode => s.1.1.2) hm; dsimp at this; omega
          omega
      · exact absurd hgt (by decide)
    · rw [satMrn_lt_diff φ i j hij hl] at hgt; dsimp only at hgt
      split_ifs at hgt <;> exact absurd hgt (by decide)
  funext i j; ext r
  rw [mem_composePO_iff, and_iff_left_iff_imp]
  intro hr
  rw [inducedRel_poOfLayer]; simp only [hcls]
  refine ⟨?_, ?_, ?_⟩
  · intro hlt
    by_cases heq : i = j
    · simp [heq] at hlt
    · simp only [heq, ↓reduceIte] at hlt
      by_cases h1 : (i.val + 1) / 2 < (j.val + 1) / 2
      · rintro rfl; have := hgt_same_top i j (by omega) hr; omega
      · simp only [h1, ↓reduceIte] at hlt
        split_ifs at hlt
  · intro hgt
    by_cases heq : i = j
    · simp [heq] at hgt
    · simp only [heq, ↓reduceIte] at hgt
      by_cases h1 : (i.val + 1) / 2 < (j.val + 1) / 2
      · simp [h1] at hgt
      · simp only [h1, ↓reduceIte] at hgt
        by_cases h2 : (j.val + 1) / 2 < (i.val + 1) / 2
        · rintro rfl
          have hr' : PotRel.gt ∈ satF φ j i := (satSym_f φ i j .lt).mp hr
          have := hgt_same_top j i (by omega) hr'; omega
        · simp [h2] at hgt
  · intro heq
    have hij : i = j := by
      by_cases h : i = j; · exact h
      · simp only [h, ↓reduceIte] at heq; split_ifs at heq
    subst hij; rw [satMrn_self φ] at hr; exact Finset.mem_singleton.mp hr

private theorem satGlobal_gt_iu (φ : CNF ℕ) (u v i : Fin (satNodes φ).length)
    (hiu_lt : i.val < u.val) (hsp_uv : satIsSamePair φ u v) (h1 : satLt0 φ i v)
    (hfiv : satF φ i v = {.lt})
    (hlay_iv : ((satNodes φ)[i.val]).1.2 + 1 = ((satNodes φ)[v.val]).1.2) :
    PotRel.lt ∈ satF φ i u := by
  have hlay_iu : ((satNodes φ)[i.val]).1.2 < ((satNodes φ)[u.val]).1.2 := by
    have := hsp_uv.2.1; omega
  rw [satMrn_lt_diff φ i u hiu_lt (ne_of_lt hlay_iu)]; dsimp only
  have hL0i := (satLt0_L0_L1 φ i v h1).1
  split_ifs with c1 c2 c3
  · exfalso; simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at c1
    rcases c1 with (((⟨hi0, hu7⟩ | ⟨hi0, hu5⟩) | ⟨hi2, _⟩) | ⟨hi2, _⟩) | ⟨hi4, _⟩
    · have hsp := hsp_uv.2.2; simp [hu7] at hsp
    · have := (satNodes_invariants φ i).2.2.2.2.2.2.1 hi0
      have := (satNodes_invariants φ u).2.2.2.2.2.2.2.2.2.1 (Or.inl hu5); omega
    · revert hL0i; simp [hi2]
    · revert hL0i; simp [hi2]
    · revert hL0i; simp [hi4]
  · decide
  · exfalso
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at c3
    have hi3 : ((satNodes φ)[i.val]).1.1.2 = 3 :=
      c3.2.1.1.1.resolve_right (fun h => by revert hL0i; simp [h])
    have hu3 : ((satNodes φ)[u.val]).1.1.2 = 3 :=
      c3.2.1.1.2.resolve_right (fun h => by have hsp := hsp_uv.2.2; simp [h] at hsp)
    have hv4_step : ((satNodes φ)[v.val]).1.1.2 = 4 ∧ u.val + 1 = v.val := by
      have hsp := hsp_uv.2.2
      simp only [hu3, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hsp
      rcases hsp with (⟨h, _⟩ | ⟨h, _⟩) | ⟨⟨_, h1'⟩, h2'⟩
      · omega
      · omega
      · exact ⟨h1', h2'⟩
    have huv_eq := satNodes_samePair_val_eq φ u v hu3 hv4_step.1 hv4_step.2
    rw [satMrn_lt_diff φ i v h1.1 (by omega)] at hfiv; dsimp only at hfiv
    have hc_iv :
        ((((satNodes φ)[i.val]).1.1.2 == 3 || ((satNodes φ)[i.val]).1.1.2 == 4) &&
        (((satNodes φ)[v.val]).1.1.2 == 3 || ((satNodes φ)[v.val]).1.1.2 == 4) &&
        (((satNodes φ)[i.val]).2.1 == ((satNodes φ)[v.val]).2.1) &&
        (((satNodes φ)[i.val]).2.2 != ((satNodes φ)[v.val]).2.2)) = true := by
      rw [← huv_eq]; simp [hi3, hv4_step.1, c3.2.1.2, c3.2.2]
    rw [hc_iv] at hfiv
    simp only [hi3, hv4_step.1, Bool.not_true, Bool.and_false, Bool.false_and, Bool.false_or,
      Bool.false_eq_true, Nat.reduceBEq, ↓reduceIte] at hfiv
    exact absurd hfiv (by decide)
  · decide

private theorem satGlobal_gt_vj (φ : CNF ℕ) (u v j : Fin (satNodes φ).length)
    (hvj_lt : v.val < j.val) (hsp_uv : satIsSamePair φ u v) (hL1v : satIsL1 φ v = true)
    (h2 : satLt0 φ u j) (hfuj : satF φ u j = {.lt})
    (hlay_uj : ((satNodes φ)[u.val]).1.2 + 1 = ((satNodes φ)[j.val]).1.2) :
    PotRel.lt ∈ satF φ v j := by
  have hlay_vj : ((satNodes φ)[v.val]).1.2 < ((satNodes φ)[j.val]).1.2 := by
    have := hsp_uv.2.1; omega
  rw [satMrn_lt_diff φ v j hvj_lt (ne_of_lt hlay_vj)]; dsimp only
  have hL1j := (satLt0_L0_L1 φ u j h2).2
  split_ifs with c1 c2 c3
  · exfalso; simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at c1
    rcases c1 with (((⟨hv0, _⟩ | ⟨hv0, _⟩) | ⟨hv2, hj7⟩) | ⟨_, hj5⟩) | ⟨_, hjA⟩
    · revert hL1v; simp [hv0]
    · revert hL1v; simp [hv0]
    · have := (satNodes_invariants φ v).2.2.2.2.2.2.2.1 (Or.inr hv2)
      have := (satNodes_invariants φ j).2.2.2.2.2.2.2.2.2.2.1 hj7; omega
    · revert hL1j; simp [hj5]
    · revert hL1j; rcases hjA with (h | h) | h <;> simp [h]
  · decide
  · exfalso
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at c3
    have hv4 : ((satNodes φ)[v.val]).1.1.2 = 4 :=
      c3.2.1.1.1.resolve_left (fun h => by revert hL1v; simp [h])
    have hj4 : ((satNodes φ)[j.val]).1.1.2 = 4 :=
      c3.2.1.1.2.resolve_left (fun h => by revert hL1j; simp [h])
    have hu3_step : ((satNodes φ)[u.val]).1.1.2 = 3 ∧ u.val + 1 = v.val := by
      have hsp := hsp_uv.2.2
      simp only [hv4, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hsp
      rcases hsp with (⟨_, h⟩ | ⟨_, h⟩) | ⟨⟨h1', _⟩, h2'⟩
      · omega
      · omega
      · exact ⟨h1', h2'⟩
    have huv_eq := satNodes_samePair_val_eq φ u v hu3_step.1 hv4 hu3_step.2
    rw [satMrn_lt_diff φ u j h2.1 (by omega)] at hfuj; dsimp only at hfuj
    have hc_uj :
        ((((satNodes φ)[u.val]).1.1.2 == 3 || ((satNodes φ)[u.val]).1.1.2 == 4) &&
        (((satNodes φ)[j.val]).1.1.2 == 3 || ((satNodes φ)[j.val]).1.1.2 == 4) &&
        (((satNodes φ)[u.val]).2.1 == ((satNodes φ)[j.val]).2.1) &&
        (((satNodes φ)[u.val]).2.2 != ((satNodes φ)[j.val]).2.2)) = true := by
      rw [huv_eq]; simp [hu3_step.1, hj4, c3.2.1.2, c3.2.2]
    rw [hc_uj] at hfuj
    simp only [hu3_step.1, hj4, Bool.not_true, Bool.and_false, Bool.false_and, Bool.false_or,
      Bool.false_eq_true, Nat.reduceBEq, ↓reduceIte] at hfuj
    exact absurd hfuj (by decide)
  · decide

private theorem satGlobal_gt_ij (φ : CNF ℕ) (u v i j : Fin (satNodes φ).length)
    (hij_lt : i.val < j.val) (hsp_uv : satIsSamePair φ u v)
    (h1 : satLt0 φ i v) (h2 : satLt0 φ u j)
    (hlay_iv : ((satNodes φ)[i.val]).1.2 + 1 = ((satNodes φ)[v.val]).1.2)
    (hlay_uj : ((satNodes φ)[u.val]).1.2 + 1 = ((satNodes φ)[j.val]).1.2) :
    PotRel.lt ∈ satF φ i j := by
  have hlay_ij : ((satNodes φ)[i.val]).1.2 < ((satNodes φ)[j.val]).1.2 := by
    have := hsp_uv.2.1; omega
  rw [satMrn_lt_diff φ i j hij_lt (ne_of_lt hlay_ij)]; dsimp only
  have hL0i := (satLt0_L0_L1 φ i v h1).1; have hL1j := (satLt0_L0_L1 φ u j h2).2
  split_ifs with c1 c2 c3
  · exfalso; simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at c1
    rcases c1 with (((⟨hi0, hj7⟩ | ⟨_, hj5⟩) | ⟨hi2, _⟩) | ⟨hi2, _⟩) | ⟨hi4, _⟩
    · have := (satNodes_invariants φ i).2.2.2.2.2.2.1 hi0
      have := (satNodes_invariants φ j).2.2.2.2.2.2.2.2.2.2.1 hj7; omega
    · revert hL1j; simp [hj5]
    · revert hL0i; simp [hi2]
    · revert hL0i; simp [hi2]
    · revert hL0i; simp [hi4]
  · decide
  · exfalso; simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at c3
    rcases c3.1 with ⟨_, hjA⟩ | ⟨hiB, _⟩
    · revert hL1j; rcases hjA with (h | h) | h <;> simp [h]
    · revert hL0i; rcases hiB with (h | h) | h <;> simp [h]
  · decide

private theorem satGlobal_gt (φ : CNF ℕ) (u v : Fin (satNodes φ).length)
    (huv_lt : u.val < v.val) (hr : PotRel.gt ∈ satF φ u v) :
    ∃ g : RelNet (Fin (satNodes φ).length), IsConsistentRelNet g ∧
      (∀ i j, g i j ∈ satF φ i j) ∧ g u v = .gt := by
  let f := satF φ
  let lt0 := satLt0 φ
  have hL0_L1_disj := satL0_L1_disj φ
  have hlt0_L0_L1 := satLt0_L0_L1 φ
  have hlt0_mem := satLt0_mem φ
  have hpar_of_not_lt0 := satPar_of_not_lt0 φ
  have hcons_of_R := satCons_of_R φ
  have hlt0_irr := satLt0_irr φ
  have hsp_uv : satIsSamePair φ u v := by
    by_cases hl : ((satNodes φ)[u.val]).1.2 = ((satNodes φ)[v.val]).1.2
    · rw [satMrn_lt_same φ u v huv_lt hl] at hr; dsimp only at hr
      split_ifs at hr with hsp
      · exact ⟨huv_lt, hl, hsp⟩
      · exact absurd hr (by decide)
    · rw [satMrn_lt_diff φ u v huv_lt hl] at hr; dsimp only at hr
      split_ifs at hr <;> exact absurd hr (by decide)
  have hL1v := (hlt0_L0_L1 u v ⟨huv_lt, Or.inr hsp_uv⟩).2
  have hlt0_to_v : ∀ i, lt0 i v → i ≠ u →
      satF φ i v = {.lt} ∧ ((satNodes φ)[i.val]).1.2 + 1 = ((satNodes φ)[v.val]).1.2 := by
    intro i ⟨hiv, h⟩ hiu
    rcases h with hflt | ⟨_, _, hsp_iv⟩
    · have hflt_orig : satF φ i v = {.lt} := hflt
      by_cases hl : ((satNodes φ)[i.val]).1.2 = ((satNodes φ)[v.val]).1.2
      · rw [satMrn_lt_same φ i v hiv hl] at hflt; dsimp only at hflt
        split_ifs at hflt <;> exact absurd hflt (by decide)
      · rw [satMrn_lt_diff φ i v hiv hl] at hflt; dsimp only at hflt
        split_ifs at hflt with c1 c2 c3
        · exact absurd hflt (by decide)
        · refine ⟨hflt_orig, ?_⟩
          have hinv_i := satNodes_invariants φ i; have hinv_v := satNodes_invariants φ v
          simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at c2
          rcases c2 with (⟨h1, h2⟩ | ⟨h1, h2⟩) | ⟨⟨⟨_, _⟩, h12⟩, _⟩
          · rw [hinv_i.2.2.2.2.2.2.1 h1, hinv_v.2.2.2.2.2.2.2.1 (Or.inr h2)]
          · rw [hinv_i.2.2.2.2.2.2.2.2.2.1 (Or.inl h1), hinv_v.2.2.2.2.2.2.2.2.2.2.1 h2]
          · omega
        · exact absurd hflt (by decide)
        · exact absurd hflt (by decide)
    · exfalso; apply hiu; apply Fin.ext
      have h1 := hsp_uv.2.2; have h2 := hsp_iv
      have hi := satNodes_invariants φ i; have hu := satNodes_invariants φ u
      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h1 h2
      rcases h1 with (⟨hu1, hv1⟩ | ⟨hu1, hv1⟩) | ⟨⟨hu1, hv1⟩, hu2⟩ <;>
        rcases h2 with (⟨hi1, hv2⟩ | ⟨hi1, hv2⟩) | ⟨⟨hi1, hv2⟩, hi2⟩
      · rw [hi.2.1.mpr hi1, hu.2.1.mpr hu1]
      · rw [hv1] at hv2; omega
      · rw [hv1] at hv2; omega
      · rw [hv1] at hv2; omega
      · rw [hi.2.2.2.1.mpr hi1, hu.2.2.2.1.mpr hu1]
      · rw [hv1] at hv2; omega
      · rw [hv1] at hv2; omega
      · rw [hv1] at hv2; omega
      · omega
  have hlt0_from_u : ∀ j, lt0 u j → j ≠ v →
      satF φ u j = {.lt} ∧ ((satNodes φ)[u.val]).1.2 + 1 = ((satNodes φ)[j.val]).1.2 := by
    intro j ⟨huj, h⟩ hjv
    rcases h with hflt | ⟨_, _, hsp_uj⟩
    · have hflt_orig : satF φ u j = {.lt} := hflt
      by_cases hl : ((satNodes φ)[u.val]).1.2 = ((satNodes φ)[j.val]).1.2
      · rw [satMrn_lt_same φ u j huj hl] at hflt; dsimp only at hflt
        split_ifs at hflt <;> exact absurd hflt (by decide)
      · rw [satMrn_lt_diff φ u j huj hl] at hflt; dsimp only at hflt
        split_ifs at hflt with c1 c2 c3
        · exact absurd hflt (by decide)
        · refine ⟨hflt_orig, ?_⟩
          have hinv_u := satNodes_invariants φ u; have hinv_j := satNodes_invariants φ j
          simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at c2
          rcases c2 with (⟨h1, h2⟩ | ⟨h1, h2⟩) | ⟨⟨⟨_, _⟩, h12⟩, _⟩
          · rw [hinv_u.2.2.2.2.2.2.1 h1, hinv_j.2.2.2.2.2.2.2.1 (Or.inr h2)]
          · rw [hinv_u.2.2.2.2.2.2.2.2.2.1 (Or.inl h1), hinv_j.2.2.2.2.2.2.2.2.2.2.1 h2]
          · omega
        · exact absurd hflt (by decide)
        · exact absurd hflt (by decide)
    · exfalso; apply hjv; apply Fin.ext
      have h1 := hsp_uv.2.2; have h2 := hsp_uj
      have hv := satNodes_invariants φ v; have hj := satNodes_invariants φ j
      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h1 h2
      rcases h1 with (⟨hu1, hv1⟩ | ⟨hu1, hv1⟩) | ⟨⟨hu1, hv1⟩, hu2⟩ <;>
        rcases h2 with (⟨hu2', hj1⟩ | ⟨hu2', hj1⟩) | ⟨⟨hu2', hj1⟩, hj2⟩
      · rw [hj.2.2.1.mpr hj1, hv.2.2.1.mpr hv1]
      · rw [hu1] at hu2'; omega
      · rw [hu1] at hu2'; omega
      · rw [hu1] at hu2'; omega
      · rw [hj.2.2.2.2.1.mpr hj1, hv.2.2.2.2.1.mpr hv1]
      · rw [hu1] at hu2'; omega
      · rw [hu1] at hu2'; omega
      · rw [hu1] at hu2'; omega
      · omega
  let ltFlip : Fin (satNodes φ).length → Fin (satNodes φ).length → Prop := fun i j =>
    (lt0 i j ∧ ¬ (i = u ∧ j = v)) ∨ (i = v ∧ j = u) ∨
    (lt0 i v ∧ i ≠ u ∧ j = u) ∨ (i = v ∧ lt0 u j ∧ j ≠ v) ∨
    (lt0 i v ∧ i ≠ u ∧ lt0 u j ∧ j ≠ v)
  have huv_succ : u.val + 1 = v.val := by
    have hsp := hsp_uv.2.2
    have hu := satNodes_invariants φ u; have hv := satNodes_invariants φ v
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hsp
    rcases hsp with (⟨h1, h2⟩ | ⟨h1, h2⟩) | ⟨⟨_, _⟩, h3⟩
    · rw [hu.2.1.mpr h1, hv.2.2.1.mpr h2]
    · rw [hu.2.2.2.1.mpr h1, hv.2.2.2.2.1.mpr h2]; omega
    · exact h3
  have hltFlip_irr : ∀ i, ¬ ltFlip i i := by
    intro i h
    rcases h with ⟨h1, _⟩ | ⟨hi_v, hi_u⟩ | ⟨_, hne, hi_u⟩ | ⟨hi_v, _, hne⟩ | ⟨h1, _, h2, _⟩
    · exact hlt0_irr i h1
    · exact absurd (hi_u.symm.trans hi_v) (Fin.ne_of_lt huv_lt)
    · exact hne hi_u
    · exact hne hi_v
    · exact hL0_L1_disj i ⟨(hlt0_L0_L1 i v h1).1, (hlt0_L0_L1 u i h2).2⟩
  have hltFlip_tr : ∀ i j k, ltFlip i j → ltFlip j k → ltFlip i k := by
    intro i j k hij hjk
    have huv_ne : u ≠ v := Fin.ne_of_lt huv_lt
    rcases hij with ⟨h1, hne1⟩ | ⟨hi_v, hj_u⟩ | ⟨h1, hiu, hj_u⟩ | ⟨hi_v, h2, hjv⟩ |
        ⟨h1, hiu, h2, hjv⟩ <;>
      rcases hjk with ⟨h3, hne3⟩ | ⟨hj_v, hk_u⟩ | ⟨h3, hju, hk_u⟩ | ⟨hj_v, h4, hkv⟩ |
        ⟨h3, hju, h4, hkv⟩
    · exact absurd ⟨(hlt0_L0_L1 j k h3).1, (hlt0_L0_L1 i j h1).2⟩ (hL0_L1_disj j)
    · subst hj_v; exact Or.inr (Or.inr (Or.inl ⟨h1, fun he => hne1 ⟨he, rfl⟩, hk_u⟩))
    · exact absurd ⟨(hlt0_L0_L1 j v h3).1, (hlt0_L0_L1 i j h1).2⟩ (hL0_L1_disj j)
    · subst hj_v; exact Or.inr (Or.inr (Or.inr (Or.inr ⟨h1, fun he => hne1 ⟨he, rfl⟩, h4, hkv⟩)))
    · exact absurd ⟨(hlt0_L0_L1 j v h3).1, (hlt0_L0_L1 i j h1).2⟩ (hL0_L1_disj j)
    · subst hj_u; exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hi_v, h3, fun he => hne3 ⟨rfl, he⟩⟩)))
    · exact absurd (hj_u.symm.trans hj_v) huv_ne
    · exact absurd hj_u hju
    · exact absurd (hj_u.symm.trans hj_v) huv_ne
    · exact absurd hj_u hju
    · subst hj_u; exact Or.inr (Or.inr (Or.inr (Or.inr ⟨h1, hiu, h3, fun he => hne3 ⟨rfl, he⟩⟩)))
    · exact absurd (hj_u.symm.trans hj_v) huv_ne
    · exact absurd hj_u hju
    · exact absurd (hj_u.symm.trans hj_v) huv_ne
    · exact absurd hj_u hju
    · exact absurd ⟨(hlt0_L0_L1 j k h3).1, (hlt0_L0_L1 u j h2).2⟩ (hL0_L1_disj j)
    · exact absurd hj_v hjv
    · exact absurd ⟨(hlt0_L0_L1 j v h3).1, (hlt0_L0_L1 u j h2).2⟩ (hL0_L1_disj j)
    · exact absurd hj_v hjv
    · exact absurd ⟨(hlt0_L0_L1 j v h3).1, (hlt0_L0_L1 u j h2).2⟩ (hL0_L1_disj j)
    · exact absurd ⟨(hlt0_L0_L1 j k h3).1, (hlt0_L0_L1 u j h2).2⟩ (hL0_L1_disj j)
    · exact absurd hj_v hjv
    · exact absurd ⟨(hlt0_L0_L1 j v h3).1, (hlt0_L0_L1 u j h2).2⟩ (hL0_L1_disj j)
    · exact absurd hj_v hjv
    · exact absurd ⟨(hlt0_L0_L1 j v h3).1, (hlt0_L0_L1 u j h2).2⟩ (hL0_L1_disj j)
  have hltFlip_valid : ∀ i j,
      inducedRel (mkStrictPO ltFlip hltFlip_irr hltFlip_tr) i j ∈ f i j := by
    refine hcons_of_R ltFlip hltFlip_irr hltFlip_tr fun i j hij => ⟨?_, ?_, ?_⟩
    · intro hfl
      rcases hfl with ⟨h1, _⟩ | ⟨hi_v, hj_u⟩ | ⟨h1, hiu, hj_u⟩ | ⟨hi_v, h2, hjv⟩ |
          ⟨h1, hiu, h2, hjv⟩
      · exact hlt0_mem i j h1
      · subst hi_v; subst hj_u; omega
      · subst j
        obtain ⟨hfiv, hlay_iv⟩ := hlt0_to_v i h1 hiu
        exact satGlobal_gt_iu φ u v i hij hsp_uv h1 hfiv hlay_iv
      · subst i
        obtain ⟨hfuj, hlay_uj⟩ := hlt0_from_u j h2 hjv
        exact satGlobal_gt_vj φ u v j hij hsp_uv hL1v h2 hfuj hlay_uj
      · obtain ⟨_, hlay_iv⟩ := hlt0_to_v i h1 hiu
        obtain ⟨_, hlay_uj⟩ := hlt0_from_u j h2 hjv
        exact satGlobal_gt_ij φ u v i j hij hsp_uv h1 h2 hlay_iv hlay_uj
    · intro hfl
      have : j = v ∧ i = u := by
        rcases hfl with ⟨h1, _⟩ | ⟨hj_v, hi_u⟩ | ⟨h1, _, hi_u⟩ | ⟨hj_v, h2, _⟩ | ⟨h1, _, h2, _⟩
        · exact absurd h1.1 (by omega)
        · exact ⟨hj_v, hi_u⟩
        · have := h1.1; subst hi_u; omega
        · have := h2.1; subst hj_v; omega
        · have := h1.1; have := h2.1; omega
      rcases this with ⟨rfl, rfl⟩; exact hr
    · intro hnot1 hnot2
      have hnot_lt0 : ¬ lt0 i j := fun h =>
        if he : i = u ∧ j = v then hnot2 (Or.inr (Or.inl ⟨he.2, he.1⟩))
        else hnot1 (Or.inl ⟨h, he⟩)
      exact hpar_of_not_lt0 i j hij hnot_lt0
  refine ⟨inducedRel (mkStrictPO ltFlip hltFlip_irr hltFlip_tr),
    ⟨_, mkStrictPO ltFlip hltFlip_irr hltFlip_tr, id, fun _ _ => rfl⟩, hltFlip_valid,
    (inducedRel_eq_gt_iff _ _ _).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩

private theorem satGlobal_lt_uj (φ : CNF ℕ) (u v j : Fin (satNodes φ).length)
    (huv_lt : u.val < v.val) (huj : u.val < j.val)
    (hlay_uv : ((satNodes φ)[u.val]).1.2 < ((satNodes φ)[v.val]).1.2)
    (hr : PotRel.lt ∈ satF φ u v) (hj_lt : satLt0 φ v j) :
    PotRel.lt ∈ satF φ u j := by
  rw [satMrn_lt_diff φ u v huv_lt (ne_of_lt hlay_uv)] at hr; dsimp only at hr
  have hlay_ij : ((satNodes φ)[u.val]).1.2 < ((satNodes φ)[j.val]).1.2 :=
    lt_of_lt_of_le hlay_uv (satLt0_layer φ v j hj_lt)
  have hL0v := (satLt0_L0_L1 φ v j hj_lt).1; have hL1j := (satLt0_L0_L1 φ v j hj_lt).2
  rw [satMrn_lt_diff φ u j huj (ne_of_lt hlay_ij)]; dsimp only
  split_ifs with c1 c2 c3
  · exfalso; simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at c1
    rcases c1 with (((⟨hu0, hj7⟩ | ⟨_, hj5⟩) | ⟨hu2, hj7⟩) | ⟨_, hj5⟩) | ⟨_, hjA⟩
    · have hv5 := satLt0_to_7 φ v j hj_lt hj7; simp [hu0, hv5] at hr
    · revert hL1j; simp [hj5]
    · have hv5 := satLt0_to_7 φ v j hj_lt hj7; simp [hu2, hv5] at hr
    · revert hL1j; simp [hj5]
    · revert hL1j; rcases hjA with (h | h) | h <;> simp [h]
  · decide
  · exfalso; simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at c3
    rcases c3.1 with ⟨_, hjA⟩ | ⟨huB, _⟩
    · revert hL1j; rcases hjA with (h | h) | h <;> simp [h]
    · rcases huB with (hu2 | hu4) | hu6
      · simp [hu2] at c3
      · have hvA :
            (((satNodes φ)[v.val]).1.1.2 == 1 || ((satNodes φ)[v.val]).1.1.2 == 3 ||
              ((satNodes φ)[v.val]).1.1.2 == 5) = true := by
          simp only [satIsL0, Bool.or_eq_true, beq_iff_eq] at hL0v
          rcases hL0v with ((hv0 | h) | h) | h
          · have := (satNodes_invariants φ v).2.2.2.2.2.2.1 hv0; omega
          · simp [h]
          · simp [h]
          · simp [h]
        simp [hu4, hvA] at hr
      · have hlu := (satNodes_invariants φ u).2.2.2.2.2.2.2.2.2.1 (Or.inr hu6)
        have hv7 := satNodes_kind_of_layer_last φ v (by
          have := satNodes_kind_lt_7_layer_lt φ v; by_contra h
          have := this fun h7 =>
            h (by rw [(satNodes_invariants φ v).2.2.2.2.2.2.2.2.2.2.1 h7])
          omega)
        revert hL0v; simp [hv7]
  · decide

private theorem satGlobal_lt_iv (φ : CNF ℕ) (u v i : Fin (satNodes φ).length)
    (huv_lt : u.val < v.val) (hiv : i.val < v.val)
    (hlay_uv : ((satNodes φ)[u.val]).1.2 < ((satNodes φ)[v.val]).1.2)
    (hr : PotRel.lt ∈ satF φ u v) (hi_lt : satLt0 φ i u) :
    PotRel.lt ∈ satF φ i v := by
  rw [satMrn_lt_diff φ u v huv_lt (ne_of_lt hlay_uv)] at hr; dsimp only at hr
  have hlay_ij : ((satNodes φ)[i.val]).1.2 < ((satNodes φ)[v.val]).1.2 :=
    lt_of_le_of_lt (satLt0_layer φ i u hi_lt) hlay_uv
  have hL0i := (satLt0_L0_L1 φ i u hi_lt).1; have hL1u := (satLt0_L0_L1 φ i u hi_lt).2
  rw [satMrn_lt_diff φ i v hiv (ne_of_lt hlay_ij)]; dsimp only
  split_ifs with c1 c2 c3
  · exfalso; simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at c1
    rcases c1 with (((⟨hi0, hv7⟩ | ⟨hi0, hv5⟩) | ⟨hi2, _⟩) | ⟨hi2, _⟩) | ⟨hi4, _⟩
    · have hu2 := satLt0_from_0 φ i u hi_lt hi0; simp [hu2, hv7] at hr
    · have hu2 := satLt0_from_0 φ i u hi_lt hi0; simp [hu2, hv5] at hr
    · revert hL0i; simp [hi2]
    · revert hL0i; simp [hi2]
    · revert hL0i; simp [hi4]
  · decide
  · exfalso; simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at c3
    rcases c3.1 with ⟨_, hvA⟩ | ⟨hiB, _⟩
    · have hu2 : ((satNodes φ)[u.val]).1.1.2 = 2 := by
        have hku := (satNodes_invariants φ u).2.2.2.2.2.2.2.2.2.2.2.1
        have hcases : ((satNodes φ)[u.val]).1.1.2 = 0 ∨
            ((satNodes φ)[u.val]).1.1.2 = 1 ∨ ((satNodes φ)[u.val]).1.1.2 = 2 ∨
            ((satNodes φ)[u.val]).1.1.2 = 3 ∨ ((satNodes φ)[u.val]).1.1.2 = 4 ∨
            ((satNodes φ)[u.val]).1.1.2 = 5 ∨ ((satNodes φ)[u.val]).1.1.2 = 6 ∨
            ((satNodes φ)[u.val]).1.1.2 = 7 := by omega
        rcases hcases with h | h | h | h | h | h | h | h
        · revert hL1u; simp [h]
        · revert hL1u; simp [h]
        · exact h
        · revert hL1u; simp [h]
        · have hvA' :
              (((satNodes φ)[v.val]).1.1.2 == 1 ||
                ((satNodes φ)[v.val]).1.1.2 == 3 ||
                ((satNodes φ)[v.val]).1.1.2 == 5) = true := by
            rcases hvA with (h' | h') | h' <;> simp [h']
          simp [h, hvA'] at hr
        · revert hL1u; simp [h]
        · have hlu := (satNodes_invariants φ u).2.2.2.2.2.2.2.2.2.1 (Or.inr h)
          rcases hvA with (h' | h') | h'
          · have := (satNodes_invariants φ v).2.2.2.2.2.2.2.1 (Or.inl h'); omega
          · have := (satNodes_invariants φ v).2.2.2.2.2.2.2.2.1 (Or.inl h'); omega
          · have := (satNodes_invariants φ v).2.2.2.2.2.2.2.2.2.1 (Or.inl h'); omega
        · have hlu := (satNodes_invariants φ u).2.2.2.2.2.2.2.2.2.2.1 h
          rcases hvA with (h' | h') | h'
          · have := (satNodes_invariants φ v).2.2.2.2.2.2.2.1 (Or.inl h'); omega
          · have := (satNodes_invariants φ v).2.2.2.2.2.2.2.2.1 (Or.inl h'); omega
          · have := (satNodes_invariants φ v).2.2.2.2.2.2.2.2.2.1 (Or.inl h'); omega
      have hi_not3 : ((satNodes φ)[i.val]).1.1.2 ≠ 3 := fun hi3 => by
        have := (satNodes_invariants φ i).2.2.2.2.2.2.2.2.1 (Or.inl hi3)
        have := (satNodes_invariants φ u).2.2.2.2.2.2.2.1 (Or.inr hu2)
        have := satLt0_layer φ i u hi_lt; omega
      have hi_not4 : ((satNodes φ)[i.val]).1.1.2 ≠ 4 :=
        fun h => by revert hL0i; simp [h]
      simp [hi_not3, hi_not4] at c3
    · revert hL0i; rcases hiB with (h | h) | h <;> simp [h]
  · decide

private theorem satGlobal_lt_ij (φ : CNF ℕ) (u v i j : Fin (satNodes φ).length)
    (huv_lt : u.val < v.val) (hij : i.val < j.val)
    (hlay_uv : ((satNodes φ)[u.val]).1.2 < ((satNodes φ)[v.val]).1.2)
    (hr : PotRel.lt ∈ satF φ u v) (hi_lt : satLt0 φ i u) (hj_lt : satLt0 φ v j) :
    PotRel.lt ∈ satF φ i j := by
  rw [satMrn_lt_diff φ u v huv_lt (ne_of_lt hlay_uv)] at hr; dsimp only at hr
  have hlay_ij : ((satNodes φ)[i.val]).1.2 < ((satNodes φ)[j.val]).1.2 :=
    lt_of_le_of_lt (satLt0_layer φ i u hi_lt) (lt_of_lt_of_le hlay_uv (satLt0_layer φ v j hj_lt))
  have hL0i := (satLt0_L0_L1 φ i u hi_lt).1; have hL1j := (satLt0_L0_L1 φ v j hj_lt).2
  rw [satMrn_lt_diff φ i j hij (ne_of_lt hlay_ij)]; dsimp only
  split_ifs with c1 c2 c3
  · exfalso; simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at c1
    rcases c1 with (((⟨hi0, hj7⟩ | ⟨_, hj5⟩) | ⟨hi2, _⟩) | ⟨hi2, _⟩) | ⟨hi4, _⟩
    · have hu2 := satLt0_from_0 φ i u hi_lt hi0
      have hv5 := satLt0_to_7 φ v j hj_lt hj7; simp [hu2, hv5] at hr
    · revert hL1j; simp [hj5]
    · revert hL0i; simp [hi2]
    · revert hL0i; simp [hi2]
    · revert hL0i; simp [hi4]
  · decide
  · exfalso; simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at c3
    rcases c3.1 with ⟨_, hjA⟩ | ⟨hiB, _⟩
    · revert hL1j; rcases hjA with (h | h) | h <;> simp [h]
    · revert hL0i; rcases hiB with (h | h) | h <;> simp [h]
  · decide

private theorem satGlobal_lt (φ : CNF ℕ) (u v : Fin (satNodes φ).length)
    (huv_lt : u.val < v.val) (hr : PotRel.lt ∈ satF φ u v) :
    ∃ g : RelNet (Fin (satNodes φ).length), IsConsistentRelNet g ∧
      (∀ i j, g i j ∈ satF φ i j) ∧ g u v = .lt := by
  let f := satF φ
  let lt0 := satLt0 φ
  have hL0_L1_disj := satL0_L1_disj φ
  have hlt0_L0_L1 := satLt0_L0_L1 φ
  have hlt0_layer := satLt0_layer φ
  have hlt0_mem := satLt0_mem φ
  have hpar_of_not_lt0 := satPar_of_not_lt0 φ
  have hcons_of_R := satCons_of_R φ
  have hlt0_irr := satLt0_irr φ
  have hlt0_tr := satLt0_tr φ
  have hlt0_valid := satLt0_valid φ
  by_cases hlt0_uv : lt0 u v
  · exact ⟨inducedRel (mkStrictPO lt0 hlt0_irr hlt0_tr),
      ⟨_, mkStrictPO lt0 hlt0_irr hlt0_tr, id, fun _ _ => rfl⟩, hlt0_valid,
      (inducedRel_eq_lt_iff _ _ _).mpr hlt0_uv⟩
  · have hlay_uv : ((satNodes φ)[u.val]).1.2 < ((satNodes φ)[v.val]).1.2 := by
      have hle := (satNodes_invariants φ u).2.2.2.2.2.2.2.2.2.2.2.2 v (le_of_lt huv_lt)
      refine lt_of_le_of_ne hle fun heq_l => ?_
      rw [satMrn_lt_same φ u v huv_lt heq_l] at hr; dsimp only at hr
      split_ifs at hr with hsp
      · exact hlt0_uv ⟨huv_lt, Or.inr ⟨huv_lt, heq_l, hsp⟩⟩
      · exact absurd hr (by decide)
    let ltAdd : Fin (satNodes φ).length → Fin (satNodes φ).length → Prop := fun i j =>
      lt0 i j ∨ ((i = u ∨ lt0 i u) ∧ (j = v ∨ lt0 v j))
    have hltAdd_irr : ∀ i, ¬ ltAdd i i := fun i h => by
      rcases h with h1 | ⟨hiu, hvi⟩
      · exact hlt0_irr i h1
      · have h1 : ((satNodes φ)[i.val]).1.2 ≤ ((satNodes φ)[u.val]).1.2 :=
          hiu.elim (fun h => h ▸ le_rfl) (hlt0_layer i u)
        have h2 : ((satNodes φ)[v.val]).1.2 ≤ ((satNodes φ)[i.val]).1.2 :=
          hvi.elim (fun h => h ▸ le_rfl) (hlt0_layer v i)
        omega
    have hltAdd_tr : ∀ i j k, ltAdd i j → ltAdd j k → ltAdd i k := fun i j k hij hjk => by
      rcases hij with h1 | ⟨hiu, hvj⟩ <;> rcases hjk with h2 | ⟨hju, hvk⟩
      · exact Or.inl (hlt0_tr i j k h1 h2)
      · rcases hju with rfl | h2
        · exact Or.inr ⟨Or.inr h1, hvk⟩
        · exact absurd ⟨(hlt0_L0_L1 j u h2).1, (hlt0_L0_L1 i j h1).2⟩ (hL0_L1_disj j)
      · rcases hvj with rfl | h1
        · exact Or.inr ⟨hiu, Or.inr h2⟩
        · exact absurd ⟨(hlt0_L0_L1 j k h2).1, (hlt0_L0_L1 v j h1).2⟩ (hL0_L1_disj j)
      · have h1 : ((satNodes φ)[j.val]).1.2 ≤ ((satNodes φ)[u.val]).1.2 :=
          hju.elim (fun h => h ▸ le_rfl) (hlt0_layer j u)
        have h2 : ((satNodes φ)[v.val]).1.2 ≤ ((satNodes φ)[j.val]).1.2 :=
          hvj.elim (fun h => h ▸ le_rfl) (hlt0_layer v j)
        omega
    have hltAdd_valid : ∀ i j,
        inducedRel (mkStrictPO ltAdd hltAdd_irr hltAdd_tr) i j ∈ f i j := by
      refine hcons_of_R ltAdd hltAdd_irr hltAdd_tr fun i j hij => ⟨?_, ?_, ?_⟩
      · intro hadd
        rcases hadd with h1 | ⟨hiu, hvj⟩
        · exact hlt0_mem i j h1
        · rcases hiu with hi_u | hi_lt <;> rcases hvj with hj_v | hj_lt
          · subst i; subst j; exact hr
          · subst i; exact satGlobal_lt_uj φ u v j huv_lt hij hlay_uv hr hj_lt
          · subst j; exact satGlobal_lt_iv φ u v i huv_lt hij hlay_uv hr hi_lt
          · exact satGlobal_lt_ij φ u v i j huv_lt hij hlay_uv hr hi_lt hj_lt
      · intro hadd
        rcases hadd with h1 | ⟨hju, hvi⟩
        · exact absurd h1.1 (by omega)
        · have h1 : ((satNodes φ)[j.val]).1.2 ≤ ((satNodes φ)[u.val]).1.2 :=
            hju.elim (fun h => h ▸ le_rfl) (hlt0_layer j u)
          have h2 : ((satNodes φ)[v.val]).1.2 ≤ ((satNodes φ)[i.val]).1.2 :=
            hvi.elim (fun h => h ▸ le_rfl) (hlt0_layer v i)
          have h3 := (satNodes_invariants φ i).2.2.2.2.2.2.2.2.2.2.2.2 j (le_of_lt hij)
          omega
      · intro hnot1 _
        exact hpar_of_not_lt0 i j hij (fun h => hnot1 (Or.inl h))
    exact ⟨inducedRel (mkStrictPO ltAdd hltAdd_irr hltAdd_tr),
      ⟨_, mkStrictPO ltAdd hltAdd_irr hltAdd_tr, id, fun _ _ => rfl⟩, hltAdd_valid,
      (inducedRel_eq_lt_iff _ _ _).mpr (Or.inr ⟨Or.inl rfl, Or.inl rfl⟩)⟩

/-- Every `r ∈ f u v` in `satBuildInstance φ` extends to a globally consistent height-≤3 poset,
establishing `composePO P f = f`, `IsFourConsistent f`, and `IsConsistentMultiRelNet f`. -/
public theorem satBuildInstance_fourConsistent_and_consistent (φ : CNF ℕ) :
    let inst := satBuildInstance φ
    let P : PartialOrder (Fin inst.pot.numVars) := poOfLayer fun i => inst.cls.getD i.val 0
    let f := inst.pot.toMultiRelNet
    IsTOP P ∧ composePO P f = f ∧ IsFourConsistent f ∧ IsConsistentMultiRelNet f := by
  let P : PartialOrder (Fin (satNodes φ).length) :=
    poOfLayer fun i => (satTopLayers φ).getD i.val 0
  let f : MultiRelNet (Fin (satNodes φ).length) := satF φ
  suffices IsTOP P ∧ composePO P f = f ∧ IsFourConsistent f ∧ IsConsistentMultiRelNet f by
    exact this
  have hcls := satTopLayers_getD φ
  have hTOP : IsTOP P := isTOP_poOfLayer _ fun a b c hba hca hab hac => by
    rw [hcls, hcls] at hab hac
    have : b.val ≠ a.val := fun h => hba (Fin.ext h)
    have : c.val ≠ a.val := fun h => hca (Fin.ext h)
    apply Fin.ext; omega
  have hPf : composePO P f = f := satBuildInstance_composePO φ
  have hcons : IsConsistentMultiRelNet f :=
    ⟨inducedRel (mkStrictPO (satLt0 φ) (satLt0_irr φ) (satLt0_tr φ)),
      ⟨_, mkStrictPO (satLt0 φ) (satLt0_irr φ) (satLt0_tr φ), id, fun _ _ => rfl⟩,
      satLt0_valid φ⟩
  have hglobal : ∀ (u v : Fin (satNodes φ).length) (r : PotRel), r ∈ satF φ u v →
      ∃ g : RelNet (Fin (satNodes φ).length), IsConsistentRelNet g ∧
        (∀ i j, g i j ∈ satF φ i j) ∧ g u v = r := by
    suffices hle : ∀ (u v : Fin (satNodes φ).length) (r : PotRel), u.val ≤ v.val →
        r ∈ satF φ u v →
        ∃ g : RelNet (Fin (satNodes φ).length), IsConsistentRelNet g ∧
          (∀ i j, g i j ∈ satF φ i j) ∧ g u v = r by
      intro u v r hr
      rcases le_or_gt u.val v.val with h | h
      · exact hle u v r h hr
      · obtain ⟨g, hg, hgm, hvu⟩ := hle v u r.inv (le_of_lt h) ((satSym_f φ u v r).mp hr)
        refine ⟨g, hg, hgm, ?_⟩
        rcases hg with ⟨S, PS, ψ, hψ⟩
        rw [← hψ u v, inducedRel_swap, hψ v u, hvu]; cases r <;> rfl
    intro u v r huv hr
    by_cases heq : u = v
    · subst heq
      rw [satMrn_self φ] at hr
      have hreq : r = .eq := Finset.mem_singleton.mp hr; subst hreq
      exact ⟨inducedRel (mkStrictPO (satLt0 φ) (satLt0_irr φ) (satLt0_tr φ)),
        ⟨_, mkStrictPO (satLt0 φ) (satLt0_irr φ) (satLt0_tr φ), id, fun _ _ => rfl⟩,
        satLt0_valid φ, (inducedRel_eq_eq_iff _ _ _).mpr rfl⟩
    · have huv_lt : u.val < v.val := lt_of_le_of_ne huv (fun h => heq (Fin.ext h))
      cases r with
      | eq =>
        rw [satMrn_lt φ u v huv_lt] at hr
        simp [satEdgeMask_hasEq_false] at hr
      | par =>
        refine ⟨inducedRel (mkStrictPO (satLt0 φ) (satLt0_irr φ) (satLt0_tr φ)),
          ⟨_, mkStrictPO (satLt0 φ) (satLt0_irr φ) (satLt0_tr φ), id, fun _ _ => rfl⟩,
          satLt0_valid φ, ?_⟩
        rw [inducedRel_eq_par_iff]
        have hnot_lt0 : ¬ satLt0 φ u v := fun h => by
          rcases h.2 with heq_lt | ⟨_, hlay, hsp⟩
          · rw [heq_lt] at hr; exact absurd hr (by decide)
          · rw [satMrn_lt_same φ u v huv_lt hlay] at hr; dsimp only at hr
            simp only [hsp, ↓reduceIte] at hr; exact absurd hr (by decide)
        exact ⟨fun h => h.elim (fun h' => heq h') hnot_lt0,
               fun h => h.elim (fun h' => heq h'.symm)
                 (fun h' => Nat.not_lt.mpr (le_of_lt huv_lt) h'.1)⟩
      | gt => exact satGlobal_gt φ u v huv_lt hr
      | lt => exact satGlobal_lt φ u v huv_lt hr
  have h4 : IsFourConsistent f := by
    intro a b c d x hx y hy r
    constructor
    · intro hr
      obtain ⟨g, ⟨S, PS, ψ, hψ⟩, hgm, hxy⟩ := hglobal x y r hr
      exact ⟨fun p q => g p.1 q.1, ⟨S, PS, fun p => ψ p.1, fun p q => hψ p.1 q.1⟩,
        fun p q => hgm p.1 q.1, hxy⟩
    · rintro ⟨g, _, hgm, rfl⟩
      exact hgm ⟨x, hx⟩ ⟨y, hy⟩
  exact ⟨hTOP, hPf, h4, hcons⟩

end Papers.arxiv_2305_15917
