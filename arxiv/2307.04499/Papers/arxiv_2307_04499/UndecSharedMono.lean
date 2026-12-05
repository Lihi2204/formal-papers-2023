module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julien Grange, Mathieu Lehaut, "First order
   synthesis for data words revisited", arXiv:2307.04499, https://arxiv.org/abs/2307.04499.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_04499.Defs
public import Papers.arxiv_2307_04499.Minsky
public import Papers.arxiv_2307_04499.UndecSharedDef
public import Papers.arxiv_2307_04499.UndecSharedProf

/-!
# Profile Updates and Environment-Monotonicity for `SharedSynth(FO^2[~])`

This module proves single-event profile update rules (`sharedProfile_append_inl`,
`sharedProfile_append_inr`) and Environment-monotonicity of `¬ ProfSError` and `ProfEError`.

## Main results

* `Papers.arxiv_2307_04499.sharedProfile_append_inl`: profile update on appending a System event.
* `Papers.arxiv_2307_04499.sharedProfile_append_inr`: profile update on appending an Env event.
* `Papers.arxiv_2307_04499.not_profSError_of_leE`: `¬ ProfSError` is preserved by Env moves.
* `Papers.arxiv_2307_04499.profEError_of_leE`: `ProfEError` is preserved by Env moves when
  `¬ ProfSError`.
-/

public section

namespace Papers.arxiv_2307_04499

/-! ### Single-event profile updates and pure-player orderings -/

/-- Increment the 2-capped System count for `(p, a)` in profile `P`. -/
@[expose]
def SharedProfile.addS {M : MinskyMachine} {nSE : ℕ} (P : SharedProfile M nSE) (p : Fin nSE)
    (a : Fin (shAS M)) : SharedProfile M nSE where
  cntS p' a' := if p' = p ∧ a' = a then ⟨min 2 ((P.cntS p a).val + 1), by omega⟩ else P.cntS p' a'
  cntE := P.cntE

/-- Increment the 2-capped Environment count for `(p, b)` in profile `P`. -/
@[expose]
def SharedProfile.addE {M : MinskyMachine} {nSE : ℕ} (P : SharedProfile M nSE) (p : Fin nSE)
    (b : Fin 8) : SharedProfile M nSE where
  cntS := P.cntS
  cntE p' b' := if p' = p ∧ b' = b then ⟨min 2 ((P.cntE p b).val + 1), by omega⟩ else P.cntE p' b'

/-- Pure-System profile ordering: System counts can only increase; Env counts are equal. -/
@[expose]
def SharedProfile.LeS {M : MinskyMachine} {nSE : ℕ} (P Q : SharedProfile M nSE) : Prop :=
  (∀ p a, (P.cntS p a).val ≤ (Q.cntS p a).val) ∧ P.cntE = Q.cntE

/-- Pure-Environment profile ordering: System counts are equal; Env counts can only increase. -/
@[expose]
def SharedProfile.LeE {M : MinskyMachine} {nSE : ℕ} (P Q : SharedProfile M nSE) : Prop :=
  P.cntS = Q.cntS ∧ (∀ p b, (P.cntE p b).val ≤ (Q.cntE p b).val)

theorem SharedProfile.leE_addE {M : MinskyMachine} {nSE : ℕ} (P : SharedProfile M nSE)
    (p : Fin nSE) (b : Fin 8) : P.LeE (P.addE p b) := by
  refine ⟨rfl, fun p' b' => ?_⟩
  dsimp only [SharedProfile.addE]
  split_ifs
  · rename_i h; obtain ⟨rfl, rfl⟩ := h
    dsimp only; have := (P.cntE p' b').isLt; omega
  · exact le_rfl

theorem SharedProfile.addE_eq_self_of_eq_two {M : MinskyMachine} {nSE : ℕ}
    (P : SharedProfile M nSE) {p : Fin nSE} {b : Fin 8} (hmax : (P.cntE p b).val = 2) :
    P.addE p b = P := by
  cases P with
  | mk cntS cntE =>
    dsimp only [SharedProfile.addE]
    congr 1; funext p' x
    split_ifs with h
    · obtain ⟨rfl, rfl⟩ := h; dsimp only at hmax; exact Fin.ext (by dsimp only; omega)
    · rfl

theorem SharedProfile.addS_ne_self_of_lt_two {M : MinskyMachine} {nSE : ℕ}
    (P : SharedProfile M nSE) {p : Fin nSE} {a : Fin (shAS M)} (hlt : (P.cntS p a).val < 2) :
    P.addS p a ≠ P := fun heq => by
  have h1 := congrArg (fun Q => (Q.cntS p a).val) heq
  simp only [SharedProfile.addS, and_self, ↓reduceIte] at h1; omega

theorem SharedProfile.getS_addS {M : MinskyMachine} {nSE : ℕ} (P : SharedProfile M nSE)
    (p p' : Fin nSE) (a : Fin (shAS M)) (a' : ℕ) :
    (P.addS p a).getS p' a' =
      if p' = p ∧ a' = a.val then ⟨min 2 ((P.cntS p a).val + 1), by omega⟩ else P.getS p' a' := by
  by_cases hlt : a' < shAS M
  · simp only [SharedProfile.getS_eq, SharedProfile.addS, hlt, ↓reduceDIte]
    by_cases hp : p' = p
    · subst hp
      by_cases ha : a' = a.val
      · simp [ha]
      · have hfin : (⟨a', hlt⟩ : Fin (shAS M)) ≠ a := fun h => ha (congrArg Fin.val h)
        simp [ha, hfin]
    · simp [hp]
  · have hne : a' ≠ a.val := fun h => hlt (h ▸ a.isLt)
    simp [SharedProfile.getS_eq, hlt, hne]

theorem SharedProfile.getE_addS {M : MinskyMachine} {nSE : ℕ} (P : SharedProfile M nSE)
    (p p' : Fin nSE) (a : Fin (shAS M)) (b' : ℕ) :
    (P.addS p a).getE p' b' = P.getE p' b' := rfl

theorem SharedProfile.getS_addE {M : MinskyMachine} {nSE : ℕ} (P : SharedProfile M nSE)
    (p p' : Fin nSE) (b : Fin 8) (a' : ℕ) :
    (P.addE p b).getS p' a' = P.getS p' a' := rfl

theorem SharedProfile.getE_addE {M : MinskyMachine} {nSE : ℕ} (P : SharedProfile M nSE)
    (p p' : Fin nSE) (b : Fin 8) (b' : ℕ) :
    (P.addE p b).getE p' b' =
      if p' = p ∧ b' = b.val then ⟨min 2 ((P.cntE p b).val + 1), by omega⟩ else P.getE p' b' := by
  by_cases hlt : b' < 8
  · simp only [SharedProfile.getE_eq, SharedProfile.addE, hlt, ↓reduceDIte]
    by_cases hp : p' = p
    · subst hp
      by_cases hb : b' = b.val
      · simp [hb]
      · have hfin : (⟨b', hlt⟩ : Fin 8) ≠ b := fun h => hb (congrArg Fin.val h)
        simp [hb, hfin]
    · simp [hp]
  · have hne : b' ≠ b.val := fun h => hlt (h ▸ b.isLt)
    simp [SharedProfile.getE_eq, hlt, hne]

theorem SharedProfile.getS_eq_of_leE {M : MinskyMachine} {nSE : ℕ} {P Q : SharedProfile M nSE}
    (h : P.LeE Q) (p : Fin nSE) (a : ℕ) : Q.getS p a = P.getS p a := by
  simp only [SharedProfile.getS_eq, h.1]

theorem SharedProfile.getE_le_of_leE {M : MinskyMachine} {nSE : ℕ} {P Q : SharedProfile M nSE}
    (h : P.LeE Q) (p : Fin nSE) (b : ℕ) : (P.getE p b).val ≤ (Q.getE p b).val := by
  by_cases hlt : b < 8
  · simp only [SharedProfile.getE_eq, hlt, ↓reduceDIte]; exact h.2 p ⟨b, hlt⟩
  · simp only [SharedProfile.getE_eq, hlt, ↓reduceDIte]; exact le_rfl

theorem sharedProfile_nil {M : MinskyMachine} {nSE : ℕ} :
    sharedProfile (.fin ([] : List (Event (shAS M) 8 0 0 nSE))) =
      ⟨fun _ _ => 0, fun _ _ => 0⟩ := by
  ext p a
  · have h1 : ¬ 1 ≤ ((sharedProfile (.fin ([] : List (Event (shAS M) 8 0 0 nSE)))).cntS p a).val :=
      by rw [sharedProfile_cntS_ge1]; rintro ⟨i, _⟩; exact Fin.elim0 i
    dsimp only; omega
  · have h1 : ¬ 1 ≤ ((sharedProfile (.fin ([] : List (Event (shAS M) 8 0 0 nSE)))).cntE p a).val :=
      by rw [sharedProfile_cntE_ge1]; rintro ⟨i, _⟩; exact Fin.elim0 i
    dsimp only; omega

theorem sharedProfile_append_inl {M : MinskyMachine} {nSE : ℕ}
    (h : List (Event (shAS M) 8 0 0 nSE)) (a : Fin (shAS M)) (p : Fin nSE) :
    sharedProfile (.fin (h ++ [.inl (a, .inr p)])) =
      (sharedProfile (.fin h)).addS p a := by
  ext p' x
  · dsimp only [SharedProfile.addS]
    have hge1 : 1 ≤ ((sharedProfile (.fin (h ++ [.inl (a, .inr p)]))).cntS p' x).val ↔
        (p' = p ∧ x = a) ∨ 1 ≤ ((sharedProfile (.fin h)).cntS p' x).val := by
      rw [sharedProfile_cntS_ge1, sharedProfile_cntS_ge1]
      constructor
      · rintro ⟨i, hi⟩
        dsimp only [DataWord.pos_fin] at i
        rw [DataWord.eventAt_fin] at hi
        by_cases hlt : i.val < h.length
        · right; refine ⟨⟨i.val, hlt⟩, ?_⟩
          rw [DataWord.eventAt_fin]; rwa [List.getElem_append_left hlt] at hi
        · have heq : i.val = h.length := by have := i.isLt; simp at this; omega
          simp only [heq, List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_cons_zero,
            Sum.inl.injEq, Prod.mk.injEq, Sum.inr.injEq] at hi
          left; exact ⟨hi.2.symm, hi.1.symm⟩
      · rintro (⟨rfl, rfl⟩ | ⟨i, hi⟩)
        · refine ⟨⟨h.length, by simp⟩, ?_⟩
          rw [DataWord.eventAt_fin]; simp
        · dsimp only [DataWord.pos_fin] at i
          rw [DataWord.eventAt_fin] at hi
          refine ⟨⟨i.val, by simp; omega⟩, ?_⟩
          rw [DataWord.eventAt_fin]; rwa [List.getElem_append_left i.isLt]
    have hge2 : 2 ≤ ((sharedProfile (.fin (h ++ [.inl (a, .inr p)]))).cntS p' x).val ↔
        ((p' = p ∧ x = a) ∧ 1 ≤ ((sharedProfile (.fin h)).cntS p' x).val) ∨
        2 ≤ ((sharedProfile (.fin h)).cntS p' x).val := by
      rw [sharedProfile_cntS_ge2, sharedProfile_cntS_ge1, sharedProfile_cntS_ge2]
      constructor
      · rintro ⟨i1, i2, hne, h1, h2⟩
        dsimp only [DataWord.pos_fin] at i1 i2
        rw [DataWord.eventAt_fin] at h1 h2
        by_cases h1lt : i1.val < h.length <;> by_cases h2lt : i2.val < h.length
        · right
          refine ⟨⟨i1.val, h1lt⟩, ⟨i2.val, h2lt⟩, fun h => hne (Fin.ext (Fin.mk.inj h)), ?_,
            ?_⟩ <;> rw [DataWord.eventAt_fin]
          · rwa [List.getElem_append_left h1lt] at h1
          · rwa [List.getElem_append_left h2lt] at h2
        · have h2eq : i2.val = h.length := by have := i2.isLt; simp at this; omega
          simp only [h2eq, List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_cons_zero,
            Sum.inl.injEq, Prod.mk.injEq, Sum.inr.injEq] at h2
          left; refine ⟨⟨h2.2.symm, h2.1.symm⟩, ⟨⟨i1.val, h1lt⟩, ?_⟩⟩
          rw [DataWord.eventAt_fin]; rwa [List.getElem_append_left h1lt] at h1
        · have h1eq : i1.val = h.length := by have := i1.isLt; simp at this; omega
          simp only [h1eq, List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_cons_zero,
            Sum.inl.injEq, Prod.mk.injEq, Sum.inr.injEq] at h1
          left; refine ⟨⟨h1.2.symm, h1.1.symm⟩, ⟨⟨i2.val, h2lt⟩, ?_⟩⟩
          rw [DataWord.eventAt_fin]; rwa [List.getElem_append_left h2lt] at h2
        · have h1l := i1.isLt; have h2l := i2.isLt
          simp only [List.length_append, List.length_singleton] at h1l h2l
          exact False.elim (hne (Fin.ext (by omega)))
      · rintro (⟨⟨rfl, rfl⟩, ⟨i, hi⟩⟩ | ⟨i1, i2, hne, h1, h2⟩)
        · dsimp only [DataWord.pos_fin] at i; rw [DataWord.eventAt_fin] at hi
          refine ⟨⟨i.val, by simp; omega⟩, ⟨h.length, by simp⟩,
            fun heq => by have := congrArg Fin.val heq; dsimp only at this; omega, ?_, ?_⟩
          · rw [DataWord.eventAt_fin]; rwa [List.getElem_append_left i.isLt]
          · rw [DataWord.eventAt_fin]; simp
        · dsimp only [DataWord.pos_fin] at i1 i2; rw [DataWord.eventAt_fin] at h1 h2
          refine ⟨⟨i1.val, by simp; omega⟩, ⟨i2.val, by simp; omega⟩,
            fun heq => hne (Fin.ext (Fin.mk.inj heq)), ?_, ?_⟩ <;> rw [DataWord.eventAt_fin]
          · rwa [List.getElem_append_left i1.isLt]
          · rwa [List.getElem_append_left i2.isLt]
    have hlt1 := ((sharedProfile (.fin (h ++ [.inl (a, .inr p)]))).cntS p' x).isLt
    have hlt2 := ((sharedProfile (.fin h)).cntS p' x).isLt
    split_ifs with heq
    · obtain ⟨rfl, rfl⟩ := heq
      have h1 := hge1.mpr (Or.inl ⟨rfl, rfl⟩)
      simp only [and_self, true_and] at hge2
      dsimp only; omega
    · simp only [heq, false_or, false_and] at hge1 hge2; omega
  · dsimp only [SharedProfile.addS]
    have hge1 : 1 ≤ ((sharedProfile (.fin (h ++ [.inl (a, .inr p)]))).cntE p' x).val ↔
        1 ≤ ((sharedProfile (.fin h)).cntE p' x).val := by
      rw [sharedProfile_cntE_ge1, sharedProfile_cntE_ge1]
      constructor
      · rintro ⟨i, hi⟩
        dsimp only [DataWord.pos_fin] at i; rw [DataWord.eventAt_fin] at hi
        by_cases hlt : i.val < h.length
        · refine ⟨⟨i.val, hlt⟩, ?_⟩; rw [DataWord.eventAt_fin]
          rwa [List.getElem_append_left hlt] at hi
        · have heq : i.val = h.length := by have := i.isLt; simp at this; omega
          simp [heq] at hi
      · rintro ⟨i, hi⟩
        dsimp only [DataWord.pos_fin] at i; rw [DataWord.eventAt_fin] at hi
        refine ⟨⟨i.val, by simp; omega⟩, ?_⟩
        rw [DataWord.eventAt_fin]; rwa [List.getElem_append_left i.isLt]
    have hge2 : 2 ≤ ((sharedProfile (.fin (h ++ [.inl (a, .inr p)]))).cntE p' x).val ↔
        2 ≤ ((sharedProfile (.fin h)).cntE p' x).val := by
      rw [sharedProfile_cntE_ge2, sharedProfile_cntE_ge2]
      constructor
      · rintro ⟨i1, i2, hne, h1, h2⟩
        dsimp only [DataWord.pos_fin] at i1 i2; rw [DataWord.eventAt_fin] at h1 h2
        have h1lt : i1.val < h.length := by
          by_contra hge
          have heq : i1.val = h.length := by have := i1.isLt; simp at this; omega
          simp [heq] at h1
        have h2lt : i2.val < h.length := by
          by_contra hge
          have heq : i2.val = h.length := by have := i2.isLt; simp at this; omega
          simp [heq] at h2
        refine ⟨⟨i1.val, h1lt⟩, ⟨i2.val, h2lt⟩, fun h => hne (Fin.ext (Fin.mk.inj h)), ?_,
          ?_⟩ <;> rw [DataWord.eventAt_fin]
        · rwa [List.getElem_append_left h1lt] at h1
        · rwa [List.getElem_append_left h2lt] at h2
      · rintro ⟨i1, i2, hne, h1, h2⟩
        dsimp only [DataWord.pos_fin] at i1 i2; rw [DataWord.eventAt_fin] at h1 h2
        refine ⟨⟨i1.val, by simp; omega⟩, ⟨i2.val, by simp; omega⟩,
          fun heq => hne (Fin.ext (Fin.mk.inj heq)), ?_, ?_⟩ <;> rw [DataWord.eventAt_fin]
        · rwa [List.getElem_append_left i1.isLt]
        · rwa [List.getElem_append_left i2.isLt]
    have hlt1 := ((sharedProfile (.fin (h ++ [.inl (a, .inr p)]))).cntE p' x).isLt
    have hlt2 := ((sharedProfile (.fin h)).cntE p' x).isLt
    omega

theorem sharedProfile_append_inr {M : MinskyMachine} {nSE : ℕ}
    (h : List (Event (shAS M) 8 0 0 nSE)) (b : Fin 8) (p : Fin nSE) :
    sharedProfile (.fin (h ++ [.inr (b, .inr p)])) =
      (sharedProfile (.fin h)).addE p b := by
  ext p' x
  · dsimp only [SharedProfile.addE]
    have hge1 : 1 ≤ ((sharedProfile (.fin (h ++ [.inr (b, .inr p)]))).cntS p' x).val ↔
        1 ≤ ((sharedProfile (.fin h)).cntS p' x).val := by
      rw [sharedProfile_cntS_ge1, sharedProfile_cntS_ge1]
      constructor
      · rintro ⟨i, hi⟩
        dsimp only [DataWord.pos_fin] at i; rw [DataWord.eventAt_fin] at hi
        by_cases hlt : i.val < h.length
        · refine ⟨⟨i.val, hlt⟩, ?_⟩; rw [DataWord.eventAt_fin]
          rwa [List.getElem_append_left hlt] at hi
        · have heq : i.val = h.length := by have := i.isLt; simp at this; omega
          simp [heq] at hi
      · rintro ⟨i, hi⟩
        dsimp only [DataWord.pos_fin] at i; rw [DataWord.eventAt_fin] at hi
        refine ⟨⟨i.val, by simp; omega⟩, ?_⟩
        rw [DataWord.eventAt_fin]; rwa [List.getElem_append_left i.isLt]
    have hge2 : 2 ≤ ((sharedProfile (.fin (h ++ [.inr (b, .inr p)]))).cntS p' x).val ↔
        2 ≤ ((sharedProfile (.fin h)).cntS p' x).val := by
      rw [sharedProfile_cntS_ge2, sharedProfile_cntS_ge2]
      constructor
      · rintro ⟨i1, i2, hne, h1, h2⟩
        dsimp only [DataWord.pos_fin] at i1 i2; rw [DataWord.eventAt_fin] at h1 h2
        have h1lt : i1.val < h.length := by
          by_contra hge
          have heq : i1.val = h.length := by have := i1.isLt; simp at this; omega
          simp [heq] at h1
        have h2lt : i2.val < h.length := by
          by_contra hge
          have heq : i2.val = h.length := by have := i2.isLt; simp at this; omega
          simp [heq] at h2
        refine ⟨⟨i1.val, h1lt⟩, ⟨i2.val, h2lt⟩, fun h => hne (Fin.ext (Fin.mk.inj h)), ?_,
          ?_⟩ <;> rw [DataWord.eventAt_fin]
        · rwa [List.getElem_append_left h1lt] at h1
        · rwa [List.getElem_append_left h2lt] at h2
      · rintro ⟨i1, i2, hne, h1, h2⟩
        dsimp only [DataWord.pos_fin] at i1 i2; rw [DataWord.eventAt_fin] at h1 h2
        refine ⟨⟨i1.val, by simp; omega⟩, ⟨i2.val, by simp; omega⟩,
          fun heq => hne (Fin.ext (Fin.mk.inj heq)), ?_, ?_⟩ <;> rw [DataWord.eventAt_fin]
        · rwa [List.getElem_append_left i1.isLt]
        · rwa [List.getElem_append_left i2.isLt]
    have hlt1 := ((sharedProfile (.fin (h ++ [.inr (b, .inr p)]))).cntS p' x).isLt
    have hlt2 := ((sharedProfile (.fin h)).cntS p' x).isLt
    omega
  · dsimp only [SharedProfile.addE]
    have hge1 : 1 ≤ ((sharedProfile (.fin (h ++ [.inr (b, .inr p)]))).cntE p' x).val ↔
        (p' = p ∧ x = b) ∨ 1 ≤ ((sharedProfile (.fin h)).cntE p' x).val := by
      rw [sharedProfile_cntE_ge1, sharedProfile_cntE_ge1]
      constructor
      · rintro ⟨i, hi⟩
        dsimp only [DataWord.pos_fin] at i; rw [DataWord.eventAt_fin] at hi
        by_cases hlt : i.val < h.length
        · right; refine ⟨⟨i.val, hlt⟩, ?_⟩
          rw [DataWord.eventAt_fin]; rwa [List.getElem_append_left hlt] at hi
        · have heq : i.val = h.length := by have := i.isLt; simp at this; omega
          simp only [heq, List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_cons_zero,
            Sum.inr.injEq, Prod.mk.injEq] at hi
          left; exact ⟨hi.2.symm, hi.1.symm⟩
      · rintro (⟨rfl, rfl⟩ | ⟨i, hi⟩)
        · refine ⟨⟨h.length, by simp⟩, ?_⟩
          rw [DataWord.eventAt_fin]; simp
        · dsimp only [DataWord.pos_fin] at i; rw [DataWord.eventAt_fin] at hi
          refine ⟨⟨i.val, by simp; omega⟩, ?_⟩
          rw [DataWord.eventAt_fin]; rwa [List.getElem_append_left i.isLt]
    have hge2 : 2 ≤ ((sharedProfile (.fin (h ++ [.inr (b, .inr p)]))).cntE p' x).val ↔
        ((p' = p ∧ x = b) ∧ 1 ≤ ((sharedProfile (.fin h)).cntE p' x).val) ∨
        2 ≤ ((sharedProfile (.fin h)).cntE p' x).val := by
      rw [sharedProfile_cntE_ge2, sharedProfile_cntE_ge1, sharedProfile_cntE_ge2]
      constructor
      · rintro ⟨i1, i2, hne, h1, h2⟩
        dsimp only [DataWord.pos_fin] at i1 i2; rw [DataWord.eventAt_fin] at h1 h2
        by_cases h1lt : i1.val < h.length <;> by_cases h2lt : i2.val < h.length
        · right
          refine ⟨⟨i1.val, h1lt⟩, ⟨i2.val, h2lt⟩, fun h => hne (Fin.ext (Fin.mk.inj h)), ?_,
            ?_⟩ <;> rw [DataWord.eventAt_fin]
          · rwa [List.getElem_append_left h1lt] at h1
          · rwa [List.getElem_append_left h2lt] at h2
        · have h2eq : i2.val = h.length := by have := i2.isLt; simp at this; omega
          simp only [h2eq, List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_cons_zero,
            Sum.inr.injEq, Prod.mk.injEq] at h2
          left; refine ⟨⟨h2.2.symm, h2.1.symm⟩, ⟨⟨i1.val, h1lt⟩, ?_⟩⟩
          rw [DataWord.eventAt_fin]; rwa [List.getElem_append_left h1lt] at h1
        · have h1eq : i1.val = h.length := by have := i1.isLt; simp at this; omega
          simp only [h1eq, List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_cons_zero,
            Sum.inr.injEq, Prod.mk.injEq] at h1
          left; refine ⟨⟨h1.2.symm, h1.1.symm⟩, ⟨⟨i2.val, h2lt⟩, ?_⟩⟩
          rw [DataWord.eventAt_fin]; rwa [List.getElem_append_left h2lt] at h2
        · have h1l := i1.isLt; have h2l := i2.isLt
          simp only [List.length_append, List.length_singleton] at h1l h2l
          exact False.elim (hne (Fin.ext (by omega)))
      · rintro (⟨⟨rfl, rfl⟩, ⟨i, hi⟩⟩ | ⟨i1, i2, hne, h1, h2⟩)
        · dsimp only [DataWord.pos_fin] at i; rw [DataWord.eventAt_fin] at hi
          refine ⟨⟨i.val, by simp; omega⟩, ⟨h.length, by simp⟩,
            fun heq => by have := congrArg Fin.val heq; dsimp only at this; omega, ?_, ?_⟩
          · rw [DataWord.eventAt_fin]; rwa [List.getElem_append_left i.isLt]
          · rw [DataWord.eventAt_fin]; simp
        · dsimp only [DataWord.pos_fin] at i1 i2; rw [DataWord.eventAt_fin] at h1 h2
          refine ⟨⟨i1.val, by simp; omega⟩, ⟨i2.val, by simp; omega⟩,
            fun heq => hne (Fin.ext (Fin.mk.inj heq)), ?_, ?_⟩ <;> rw [DataWord.eventAt_fin]
          · rwa [List.getElem_append_left i1.isLt]
          · rwa [List.getElem_append_left i2.isLt]
    have hlt1 := ((sharedProfile (.fin (h ++ [.inr (b, .inr p)]))).cntE p' x).isLt
    have hlt2 := ((sharedProfile (.fin h)).cntE p' x).isLt
    split_ifs with heq
    · obtain ⟨rfl, rfl⟩ := heq
      have h1 := hge1.mpr (Or.inl ⟨rfl, rfl⟩)
      simp only [and_self, true_and] at hge2
      dsimp only; omega
    · simp only [heq, false_or, false_and] at hge1 hge2; omega

/-! ### Environment-monotonicity of `¬ ProfSError` and `ProfEError` -/

private lemma profMidInc_back_of_leE {M : MinskyMachine} {nSE : ℕ} {P Q : SharedProfile M nSE}
    (hS : ¬ ProfSError P) (hle : P.LeE Q) {c : Bool} {p : Fin nSE} (h : ProfMidInc Q c p) :
    ProfMidInc P c p := by
  have hloc : ¬ ProfLocalSErr P p := fun hl => hS (Or.inl ⟨p, hl⟩)
  have hcnt : ¬ ((2 ≤ (P.getS p (shA1 M c)).val ∧ ¬ 1 ≤ (P.getE p (shB2 c)).val) ∨
      (1 ≤ (P.getS p (shA2 M c)).val ∧ ¬ 1 ≤ (P.getE p (shB1 c)).val) ∨
      (2 ≤ (P.getS p (shA2 M c)).val ∧ ¬ 2 ≤ (P.getE p (shB1 c)).val)) := by
    intro hbad; apply hloc
    cases c
    · exact Or.inr (Or.inr (Or.inl hbad))
    · exact Or.inr (Or.inr (Or.inr hbad))
  have hs1 := P.getS_eq_of_leE hle p (shA1 M c)
  have hs2 := P.getS_eq_of_leE hle p (shA2 M c)
  have he1 := P.getE_le_of_leE hle p (shB1 c)
  have he2 := P.getE_le_of_leE hle p (shB2 c)
  rcases h with ⟨ha1, hb1, ha2, hb2⟩ | ⟨ha1, hb1, ha2, hb2⟩ | ⟨ha1, hb1, ha2, hb2⟩
  · rw [hs1] at ha1; rw [hs2] at ha2
    have h1 : P.getE p (shB1 c) = 0 := Fin.ext (by rw [hb1] at he1; omega)
    have h2 : P.getE p (shB2 c) = 0 := Fin.ext (by rw [hb2] at he2; omega)
    exact Or.inl ⟨ha1, h1, ha2, h2⟩
  · rw [hs1] at ha1; rw [hs2] at ha2
    have h2 : P.getE p (shB2 c) = 0 := Fin.ext (by rw [hb2] at he2; omega)
    have h1lt : (P.getE p (shB1 c)).val ≤ 1 := by rw [hb1] at he1; exact he1
    by_cases h1z : (P.getE p (shB1 c)).val = 0
    · exact Or.inl ⟨ha1, Fin.ext h1z, ha2, h2⟩
    · exact Or.inr (Or.inl ⟨ha1, Fin.ext (by omega), ha2, h2⟩)
  · rw [hs1] at ha1; rw [hs2] at ha2
    have h2 : P.getE p (shB2 c) = 0 := Fin.ext (by rw [hb2] at he2; omega)
    have h1ge : 1 ≤ (P.getE p (shB1 c)).val := by
      by_contra hlt; apply hcnt; right; left; exact ⟨by rw [ha2]; decide, hlt⟩
    have h1 : P.getE p (shB1 c) = 1 := Fin.ext (by rw [hb1] at he1; omega)
    exact Or.inr (Or.inr ⟨ha1, h1, ha2, h2⟩)

private lemma profMidDec_back_of_leE {M : MinskyMachine} {nSE : ℕ} {P Q : SharedProfile M nSE}
    (hS : ¬ ProfSError P) (hle : P.LeE Q) {c : Bool} {p : Fin nSE} (h : ProfMidDec Q c p) :
    ProfMidDec P c p := by
  have hloc : ¬ ProfLocalSErr P p := fun hl => hS (Or.inl ⟨p, hl⟩)
  have hcnt : ¬ ((2 ≤ (P.getS p (shA1 M c)).val ∧ ¬ 1 ≤ (P.getE p (shB2 c)).val) ∨
      (1 ≤ (P.getS p (shA2 M c)).val ∧ ¬ 1 ≤ (P.getE p (shB1 c)).val) ∨
      (2 ≤ (P.getS p (shA2 M c)).val ∧ ¬ 2 ≤ (P.getE p (shB1 c)).val)) := by
    intro hbad; apply hloc
    cases c
    · exact Or.inr (Or.inr (Or.inl hbad))
    · exact Or.inr (Or.inr (Or.inr hbad))
  have hs1 := P.getS_eq_of_leE hle p (shA1 M c)
  have hs2 := P.getS_eq_of_leE hle p (shA2 M c)
  have he1 := P.getE_le_of_leE hle p (shB1 c)
  have he2 := P.getE_le_of_leE hle p (shB2 c)
  rcases h with ⟨ha1, hb1, ha2, hb2⟩ | ⟨ha1, hb1, ha2, hb2⟩ | ⟨ha1, hb1, ha2, hb2⟩
  · rw [hs1] at ha1; rw [hs2] at ha2
    have h1ge : 1 ≤ (P.getE p (shB1 c)).val := by
      by_contra hlt; apply hcnt; right; left; exact ⟨by rw [ha2]; decide, hlt⟩
    have h2ge : 1 ≤ (P.getE p (shB2 c)).val := by
      by_contra hlt; apply hcnt; left; exact ⟨by rw [ha1]; decide, hlt⟩
    exact Or.inl ⟨ha1, Fin.ext (by rw [hb1] at he1; omega), ha2,
      Fin.ext (by rw [hb2] at he2; omega)⟩
  · rw [hs1] at ha1; rw [hs2] at ha2
    have h1ge : 1 ≤ (P.getE p (shB1 c)).val := by
      by_contra hlt; apply hcnt; right; left; exact ⟨by rw [ha2]; decide, hlt⟩
    have h2ge : 1 ≤ (P.getE p (shB2 c)).val := by
      by_contra hlt; apply hcnt; left; exact ⟨by rw [ha1]; decide, hlt⟩
    have h2 : P.getE p (shB2 c) = 1 := Fin.ext (by rw [hb2] at he2; omega)
    have h1lt : (P.getE p (shB1 c)).val ≤ 2 := by rw [hb1] at he1; exact he1
    by_cases h1eq : (P.getE p (shB1 c)).val = 1
    · exact Or.inl ⟨ha1, Fin.ext h1eq, ha2, h2⟩
    · exact Or.inr (Or.inl ⟨ha1, Fin.ext (by omega), ha2, h2⟩)
  · rw [hs1] at ha1; rw [hs2] at ha2
    have h1ge : 2 ≤ (P.getE p (shB1 c)).val := by
      by_contra hlt; apply hcnt; right; right; exact ⟨by rw [ha2]; decide, hlt⟩
    have h2ge : 1 ≤ (P.getE p (shB2 c)).val := by
      by_contra hlt; apply hcnt; left; exact ⟨by rw [ha1]; decide, hlt⟩
    exact Or.inr (Or.inr ⟨ha1, Fin.ext (by rw [hb1] at he1; omega), ha2,
      Fin.ext (by rw [hb2] at he2; omega)⟩)

/-- `ProfMidAny` is downward-closed under Environment-only extensions when `¬ ProfSError P`. -/
theorem profMidAny_back_of_leE {M : MinskyMachine} {nSE : ℕ} {P Q : SharedProfile M nSE}
    (hS : ¬ ProfSError P) (hle : P.LeE Q) {p : Fin nSE} (h : ProfMidAny Q p) :
    ProfMidAny P p := by
  rcases h with (h | h) | (h | h)
  · exact Or.inl (Or.inl (profMidInc_back_of_leE hS hle h))
  · exact Or.inl (Or.inr (profMidInc_back_of_leE hS hle h))
  · exact Or.inr (Or.inl (profMidDec_back_of_leE hS hle h))
  · exact Or.inr (Or.inr (profMidDec_back_of_leE hS hle h))

private lemma profONE_back_of_leE {M : MinskyMachine} {nSE : ℕ} {P Q : SharedProfile M nSE}
    (hS : ¬ ProfSError P) (hle : P.LeE Q) {c : Bool} {p : Fin nSE} (h : ProfONE Q c p) :
    ProfONE P c p ∨ ProfMidInc P c p := by
  have hloc : ¬ ProfLocalSErr P p := fun hl => hS (Or.inl ⟨p, hl⟩)
  have hcnt : ¬ (1 ≤ (P.getS p (shA2 M c)).val ∧ ¬ 1 ≤ (P.getE p (shB1 c)).val) := by
    intro hbad; apply hloc
    cases c
    · exact Or.inr (Or.inr (Or.inl (Or.inr (Or.inl hbad))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hbad))))
  rcases h with ⟨ha1, hb1, ha2, hb2⟩
  rw [P.getS_eq_of_leE hle] at ha1 ha2
  have he1 := P.getE_le_of_leE hle p (shB1 c)
  have he2 := P.getE_le_of_leE hle p (shB2 c)
  have h1ge : 1 ≤ (P.getE p (shB1 c)).val := by
    by_contra hlt; exact hcnt ⟨by rw [ha2]; decide, hlt⟩
  have h1 : P.getE p (shB1 c) = 1 := Fin.ext (by rw [hb1] at he1; omega)
  have h2le : (P.getE p (shB2 c)).val ≤ 1 := by rw [hb2] at he2; exact he2
  by_cases h2z : (P.getE p (shB2 c)).val = 0
  · exact Or.inr (Or.inr (Or.inr ⟨ha1, h1, ha2, Fin.ext h2z⟩))
  · exact Or.inl ⟨ha1, h1, ha2, Fin.ext (by omega)⟩

private lemma profIs12_back_of_leE {M : MinskyMachine} {nSE : ℕ} {P Q : SharedProfile M nSE}
    (hS : ¬ ProfSError P) (hle : P.LeE Q) {p : Fin nSE}
    (h : ProfIs1 Q p ∨ ProfIs2 Q p) : ProfIs1 P p ∨ ProfIs2 P p := by
  have hloc : ¬ ProfLocalSErr P p := fun hl => hS (Or.inl ⟨p, hl⟩)
  have hcnt : ∀ c, ¬ ((2 ≤ (P.getS p (shA1 M c)).val ∧ ¬ 1 ≤ (P.getE p (shB2 c)).val) ∨
      (1 ≤ (P.getS p (shA2 M c)).val ∧ ¬ 1 ≤ (P.getE p (shB1 c)).val)) := fun c hbad => by
    apply hloc
    cases c
    · rcases hbad with h1 | h2
      · exact Or.inr (Or.inr (Or.inl (Or.inl h1)))
      · exact Or.inr (Or.inr (Or.inl (Or.inr (Or.inl h2))))
    · rcases hbad with h1 | h2
      · exact Or.inr (Or.inr (Or.inr (Or.inl h1)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h2))))
  have hinc : ∀ c, ProfINC1 Q c p ∨ ProfINC2 Q c p → ProfINC1 P c p ∨ ProfINC2 P c p := fun c hx =>
    by
    have hs1 := P.getS_eq_of_leE hle p (shA1 M c)
    have hs2 := P.getS_eq_of_leE hle p (shA2 M c)
    have he1 := P.getE_le_of_leE hle p (shB1 c)
    have he2 := P.getE_le_of_leE hle p (shB2 c)
    rcases hx with ⟨ha1, hb1, ha2, hb2⟩ | ⟨ha1, hb1, ha2, hb2⟩
    · rw [hs1] at ha1; rw [hs2] at ha2
      exact Or.inl ⟨ha1, Fin.ext (by rw [hb1] at he1; omega), ha2,
        Fin.ext (by rw [hb2] at he2; omega)⟩
    · rw [hs1] at ha1; rw [hs2] at ha2
      have h2 : P.getE p (shB2 c) = 0 := Fin.ext (by rw [hb2] at he2; omega)
      have h1le : (P.getE p (shB1 c)).val ≤ 1 := by rw [hb1] at he1; exact he1
      by_cases h1z : (P.getE p (shB1 c)).val = 0
      · exact Or.inl ⟨ha1, Fin.ext h1z, ha2, h2⟩
      · exact Or.inr ⟨ha1, Fin.ext (by omega), ha2, h2⟩
  have hdec : ∀ c, ProfDEC1 Q c p ∨ ProfDEC2 Q c p → ProfDEC1 P c p ∨ ProfDEC2 P c p := fun c hx =>
    by
    have hs1 := P.getS_eq_of_leE hle p (shA1 M c)
    have hs2 := P.getS_eq_of_leE hle p (shA2 M c)
    have he1 := P.getE_le_of_leE hle p (shB1 c)
    have he2 := P.getE_le_of_leE hle p (shB2 c)
    rcases hx with ⟨ha1, hb1, ha2, hb2⟩ | ⟨ha1, hb1, ha2, hb2⟩
    · rw [hs1] at ha1; rw [hs2] at ha2
      have h1ge : 1 ≤ (P.getE p (shB1 c)).val := by
        by_contra hlt; exact hcnt c (Or.inr ⟨by rw [ha2]; decide, hlt⟩)
      have h2ge : 1 ≤ (P.getE p (shB2 c)).val := by
        by_contra hlt; exact hcnt c (Or.inl ⟨by rw [ha1]; decide, hlt⟩)
      exact Or.inl ⟨ha1, Fin.ext (by rw [hb1] at he1; omega), ha2,
        Fin.ext (by rw [hb2] at he2; omega)⟩
    · rw [hs1] at ha1; rw [hs2] at ha2
      have h1ge : 1 ≤ (P.getE p (shB1 c)).val := by
        by_contra hlt; exact hcnt c (Or.inr ⟨by rw [ha2]; decide, hlt⟩)
      have h2ge : 1 ≤ (P.getE p (shB2 c)).val := by
        by_contra hlt; exact hcnt c (Or.inl ⟨by rw [ha1]; decide, hlt⟩)
      have h2 : P.getE p (shB2 c) = 1 := Fin.ext (by rw [hb2] at he2; omega)
      have h1le : (P.getE p (shB1 c)).val ≤ 2 := by rw [hb1] at he1; exact he1
      by_cases h1eq : (P.getE p (shB1 c)).val = 1
      · exact Or.inl ⟨ha1, Fin.ext h1eq, ha2, h2⟩
      · exact Or.inr ⟨ha1, Fin.ext (by omega), ha2, h2⟩
  rcases h with ((h | h) | (h | h)) | ((h | h) | (h | h))
  · rcases hinc false (Or.inl h) with h' | h'
    · exact Or.inl (Or.inl (Or.inl h'))
    · exact Or.inr (Or.inl (Or.inl h'))
  · rcases hinc true (Or.inl h) with h' | h'
    · exact Or.inl (Or.inl (Or.inr h'))
    · exact Or.inr (Or.inl (Or.inr h'))
  · rcases hdec false (Or.inl h) with h' | h'
    · exact Or.inl (Or.inr (Or.inl h'))
    · exact Or.inr (Or.inr (Or.inl h'))
  · rcases hdec true (Or.inl h) with h' | h'
    · exact Or.inl (Or.inr (Or.inr h'))
    · exact Or.inr (Or.inr (Or.inr h'))
  · rcases hinc false (Or.inr h) with h' | h'
    · exact Or.inl (Or.inl (Or.inl h'))
    · exact Or.inr (Or.inl (Or.inl h'))
  · rcases hinc true (Or.inr h) with h' | h'
    · exact Or.inl (Or.inl (Or.inr h'))
    · exact Or.inr (Or.inl (Or.inr h'))
  · rcases hdec false (Or.inr h) with h' | h'
    · exact Or.inl (Or.inr (Or.inl h'))
    · exact Or.inr (Or.inr (Or.inl h'))
  · rcases hdec true (Or.inr h) with h' | h'
    · exact Or.inl (Or.inr (Or.inr h'))
    · exact Or.inr (Or.inr (Or.inr h'))

/-- Environment moves can never create a System error (`ProfSError`) from a clean profile. -/
theorem not_profSError_of_leE {M : MinskyMachine} {nSE : ℕ} {P Q : SharedProfile M nSE}
    (hS : ¬ ProfSError P) (hle : P.LeE Q) : ¬ ProfSError Q := by
  have hSt : ∀ p, ProfHasSt Q p ↔ ProfHasSt P p := fun p => by
    simp only [profHasSt_iff, P.getS_eq_of_leE hle]
  have hTr : ∀ p, ProfHasTr Q p ↔ ProfHasTr P p := fun p => by
    simp only [profHasTr_iff, P.getS_eq_of_leE hle]
  have hTrOp : ∀ op p, ProfHasTrOp Q op p ↔ ProfHasTrOp P op p := fun op p => by
    simp only [profHasTrOp_iff, P.getS_eq_of_leE hle]
  have hSysCtrl : ∀ p, ProfHasSysCtrl Q p ↔ ProfHasSysCtrl P p := fun p => by
    simp only [profHasSysCtrl_iff, hSt, hTr, P.getS_eq_of_leE hle]
  have hSysCnt : ∀ c p, ProfHasSysCnt Q c p ↔ ProfHasSysCnt P c p := fun c p => by
    simp only [profHasSysCnt_iff, P.getS_eq_of_leE hle]
  have hC7 : ∀ p, ProfC7 Q p → ProfC7 P p := fun p ⟨h1, h2⟩ =>
    ⟨by rwa [P.getS_eq_of_leE hle] at h1,
      fun h => h2 (le_trans h (P.getE_le_of_leE hle p shEFin))⟩
  have hC12 : ∀ p, ProfC12 Q p ↔ ProfC12 P p := fun p => by
    simp only [profC12_iff, hSt, hTr]
  have hC36 : ∀ p, ProfC36 Q p ↔ ProfC36 P p := fun p => by
    simp only [profC36_iff, hTr, P.getS_eq_of_leE hle]
  have hC37 : ∀ p, ProfC37 Q p → ProfC37 P p := fun p ⟨h1, h2⟩ =>
    ⟨(hTr p).mp h1, fun h => h2 (le_trans h (P.getE_le_of_leE hle p shEFin))⟩
  have hAct : ∀ p, ProfActiveCtrl Q p → ProfActiveCtrl P p := fun p ⟨h1, h2⟩ =>
    ⟨(hSysCtrl p).mp h1, fun h => h2 (le_trans h (P.getE_le_of_leE hle p shEFin))⟩
  have hActNC7 : ∀ p, ProfActiveNonC7 Q p ↔ ProfActiveNonC7 P p := fun p => by
    simp only [profActiveNonC7_iff, hSysCtrl, P.getS_eq_of_leE hle]
  have hC8 : ∀ p, ProfC8 P p → ProfC8 Q p := fun p h =>
    le_trans h (P.getE_le_of_leE hle p shEFin)
  intro hQ
  apply hS
  rcases hQ with h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11
  · left
    obtain ⟨p, hp⟩ := h1
    refine ⟨p, ?_⟩
    rcases hp with ((hm1 | hm2) | hm3) | (hc1 | hc2 | hc3 | hc4 | hc5) | (hf1 | hf2 | hf3) |
        (ht1 | ht2 | ht3)
    · exact Or.inl (Or.inl (Or.inl ⟨(hSysCtrl p).mp hm1.1, (hSysCnt false p).mp hm1.2⟩))
    · exact Or.inl (Or.inl (Or.inr ⟨(hSysCtrl p).mp hm2.1, (hSysCnt true p).mp hm2.2⟩))
    · exact Or.inl (Or.inr ⟨(hSysCnt false p).mp hm3.1, (hSysCnt true p).mp hm3.2⟩)
    · refine Or.inr (Or.inl (Or.inl ?_))
      simpa only [P.getS_eq_of_leE hle] using hc1
    · refine Or.inr (Or.inl (Or.inr (Or.inl ?_)))
      simpa only [P.getS_eq_of_leE hle] using hc2
    · obtain ⟨k, hk, htr, hbad⟩ := hc3
      refine Or.inr (Or.inl (Or.inr (Or.inr (Or.inl ⟨k, hk, ?_, ?_⟩))))
      · rwa [P.getS_eq_of_leE hle] at htr
      · rcases hbad with hb | hb
        · left; rwa [P.getS_eq_of_leE hle] at hb
        · right; exact fun h => hb (le_trans h (P.getE_le_of_leE hle p shESt))
    · refine Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inl ⟨?_, ?_⟩)))))
      · have := hc4.1; rwa [P.getS_eq_of_leE hle] at this
      · rcases hc4.2 with hb | hb
        · left; exact fun h => hb ((hTr p).mpr h)
        · right; exact fun h => hb (le_trans h (P.getE_le_of_leE hle p shETr))
    · refine Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr ⟨?_, ?_⟩)))))
      · have := hc5.1; rwa [P.getS_eq_of_leE hle] at this
      · rcases hc5.2 with hb | hb
        · left; rwa [P.getS_eq_of_leE hle] at hb
        · right; exact fun h => hb (le_trans h (P.getE_le_of_leE hle p shEAck))
    · refine Or.inr (Or.inr (Or.inl (Or.inl ⟨?_, ?_⟩)))
      · have := hf1.1; rwa [P.getS_eq_of_leE hle] at this
      · exact fun h => hf1.2 (le_trans h (P.getE_le_of_leE hle p (shB2 false)))
    · refine Or.inr (Or.inr (Or.inl (Or.inr (Or.inl ⟨?_, ?_⟩))))
      · have := hf2.1; rwa [P.getS_eq_of_leE hle] at this
      · exact fun h => hf2.2 (le_trans h (P.getE_le_of_leE hle p (shB1 false)))
    · refine Or.inr (Or.inr (Or.inl (Or.inr (Or.inr ⟨?_, ?_⟩))))
      · have := hf3.1; rwa [P.getS_eq_of_leE hle] at this
      · exact fun h => hf3.2 (le_trans h (P.getE_le_of_leE hle p (shB1 false)))
    · refine Or.inr (Or.inr (Or.inr (Or.inl ⟨?_, ?_⟩)))
      · have := ht1.1; rwa [P.getS_eq_of_leE hle] at this
      · exact fun h => ht1.2 (le_trans h (P.getE_le_of_leE hle p (shB2 true)))
    · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨?_, ?_⟩))))
      · have := ht2.1; rwa [P.getS_eq_of_leE hle] at this
      · exact fun h => ht2.2 (le_trans h (P.getE_le_of_leE hle p (shB1 true)))
    · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨?_, ?_⟩))))
      · have := ht3.1; rwa [P.getS_eq_of_leE hle] at this
      · exact fun h => ht3.2 (le_trans h (P.getE_le_of_leE hle p (shB1 true)))
  · right; left
    exact fun hu => h2 fun p1 p2 ha hb => hu p1 p2 ((hActNC7 p1).mp ha) ((hActNC7 p2).mp hb)
  · right; right; left; exact fun hu => h3 fun p1 p2 ha hb => hu p1 p2 (hC7 p1 ha) (hC7 p2 hb)
  · right; right; right; left
    obtain ⟨⟨p1, hp1⟩, ⟨p2, hp2⟩⟩ := h4
    exact ⟨⟨p1, hC7 p1 hp1⟩, ⟨p2, (hC36 p2).mp hp2⟩⟩
  · right; right; right; right; left
    obtain ⟨⟨⟨p1, hp1⟩, ⟨p2, hp2⟩⟩, ⟨p3, hp3⟩⟩ := h5
    exact ⟨⟨⟨p1, hC7 p1 hp1⟩, ⟨p2, (hC12 p2).mp hp2⟩⟩, ⟨p3, profMidAny_back_of_leE hS hle hp3⟩⟩
  · right; right; right; right; right; left
    obtain ⟨k, hk, ⟨p1, hp1, hk1⟩, ⟨p2, hp2, hd2⟩⟩ := h6
    refine ⟨k, hk, ⟨p1, hC7 p1 hp1, ?_⟩, ⟨p2, (hC12 p2).mp hp2, ?_⟩⟩
    · rwa [P.getS_eq_of_leE hle] at hk1
    · rwa [P.getS_eq_of_leE hle] at hd2
  · right; right; right; right; right; right; left
    obtain ⟨⟨hno8, hno7⟩, ⟨p, hp, hni⟩⟩ := h7
    refine ⟨⟨fun ⟨q, hq⟩ => hno8 ⟨q, hC8 q hq⟩, fun ⟨q, hq⟩ => ?_⟩,
      ⟨p, (hC12 p).mp hp, by rwa [P.getS_eq_of_leE hle] at hni⟩⟩
    by_cases hqe : 1 ≤ (Q.getE q shEFin).val
    · exact hno8 ⟨q, hqe⟩
    · exact hno7 ⟨q, by rw [P.getS_eq_of_leE hle]; exact hq.1, hqe⟩
  · right; right; right; right; right; right; right; left
    exact fun hu => h8 fun p1 p2 ha hb =>
      hu p1 p2 (profMidAny_back_of_leE hS hle ha) (profMidAny_back_of_leE hS hle hb)
  · obtain ⟨⟨⟨pm, hpmQ⟩, hno37Q⟩, hactOrNo8Q⟩ := h9
    have hpmP : ProfMidAny P pm := profMidAny_back_of_leE hS hle hpmQ
    by_cases h37P : ∃ q, ProfC37 P q
    · obtain ⟨q, hqTr, hqNoFinP⟩ := h37P
      have hqC8Q : ProfC8 Q q := by
        by_contra hno
        exact hno37Q ⟨q, (hTr q).mpr hqTr, hno⟩
      rcases hactOrNo8Q with ⟨r, hrQ⟩ | hno8Q
      · have hrP : ProfActiveCtrl P r := hAct r hrQ
        have hrne : r ≠ q := fun heq => hrQ.2 (heq ▸ hqC8Q)
        have hqC7P : ProfC7 P q := by
          by_contra hnot7
          have hqNoSFin : ¬ 1 ≤ (P.getS q (shSFin M)).val := fun hs => hnot7 ⟨hs, hqNoFinP⟩
          have hqANC7 : ProfActiveNonC7 P q := ⟨Or.inl (Or.inr hqTr), hqNoSFin⟩
          by_cases hrSFin : 1 ≤ (P.getS r (shSFin M)).val
          · exact hS (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨r, hrSFin, hrP.2⟩, ⟨q, hqTr, hqNoSFin⟩⟩))))
          · have hreq : r = q := by
              by_contra hne
              exact hS (Or.inr (Or.inl fun hu => hne (hu r q ⟨hrP.1, hrSFin⟩ hqANC7)))
            exact hrne hreq
        have hrNC7 : ¬ 1 ≤ (P.getS r (shSFin M)).val := fun hs => by
          have hrC7P : ProfC7 P r := ⟨hs, hrP.2⟩
          exact hS (Or.inr (Or.inr (Or.inl fun hu => hrne (hu r q hrC7P hqC7P))))
        have hrNoTr : ¬ ProfHasTr P r := fun htr =>
          hS (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨q, hqC7P⟩, ⟨r, htr, hrNC7⟩⟩))))
        have hrNoAck : ¬ 1 ≤ (P.getS r (shSAck M)).val := fun hack =>
          hS (Or.inl ⟨r, Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inl ⟨hack, Or.inl hrNoTr⟩)))))⟩)
        have hrSt : ProfHasSt P r := by
          rcases hrP.1 with (hst | htr) | (hack | hfin)
          · exact hst
          · exact False.elim (hrNoTr htr)
          · exact False.elim (hrNoAck hack)
          · exact False.elim (hrNC7 hfin)
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          ⟨⟨⟨q, hqC7P⟩, ⟨r, hrSt, hrNoTr⟩⟩, ⟨pm, hpmP⟩⟩))))
      · exact False.elim (hno8Q ⟨q, hqC8Q⟩)
    · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_))))))))
      refine ⟨⟨⟨pm, hpmP⟩, h37P⟩, ?_⟩
      rcases hactOrNo8Q with ⟨r, hr⟩ | hno8
      · exact Or.inl ⟨r, hAct r hr⟩
      · exact Or.inr fun ⟨r, hr⟩ => hno8 ⟨r, hC8 r hr⟩
  · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_)))))))))
    rcases h10 with h0 | h1 | h2 | h3 | h4 | h5
    · left
      obtain ⟨⟨p1, hp1, hop⟩, hm | ho⟩ := h0
      · exact ⟨⟨p1, hC37 p1 hp1, (hTrOp _ p1).mp hop⟩,
          Or.inl (let ⟨p2, hp2⟩ := hm; ⟨p2, profMidAny_back_of_leE hS hle hp2⟩)⟩
      · obtain ⟨p2, hp2⟩ := ho
        refine ⟨⟨p1, hC37 p1 hp1, (hTrOp _ p1).mp hop⟩, ?_⟩
        rcases profONE_back_of_leE hS hle hp2 with ho' | hm'
        · exact Or.inr ⟨p2, ho'⟩
        · exact Or.inl ⟨p2, Or.inl (Or.inl hm')⟩
    · right; left
      obtain ⟨⟨p1, hp1, hop⟩, hm | ho⟩ := h1
      · exact ⟨⟨p1, hC37 p1 hp1, (hTrOp _ p1).mp hop⟩,
          Or.inl (let ⟨p2, hp2⟩ := hm; ⟨p2, profMidAny_back_of_leE hS hle hp2⟩)⟩
      · obtain ⟨p2, hp2⟩ := ho
        refine ⟨⟨p1, hC37 p1 hp1, (hTrOp _ p1).mp hop⟩, ?_⟩
        rcases profONE_back_of_leE hS hle hp2 with ho' | hm'
        · exact Or.inr ⟨p2, ho'⟩
        · exact Or.inl ⟨p2, Or.inl (Or.inr hm')⟩
    · right; right; left
      obtain ⟨⟨p1, hp1, hop⟩, ⟨p2, hbad⟩⟩ := h2
      refine ⟨⟨p1, hC37 p1 hp1, (hTrOp _ p1).mp hop⟩, ⟨p2, ?_⟩⟩
      rcases hbad with hm | hm | hm
      · exact Or.inl (profMidInc_back_of_leE hS hle hm)
      · exact Or.inr (Or.inl (profMidDec_back_of_leE hS hle hm))
      · exact Or.inr (Or.inr (profMidDec_back_of_leE hS hle hm))
    · right; right; right; left
      obtain ⟨⟨p1, hp1, hop⟩, ⟨p2, hbad⟩⟩ := h3
      refine ⟨⟨p1, hC37 p1 hp1, (hTrOp _ p1).mp hop⟩, ⟨p2, ?_⟩⟩
      rcases hbad with hm | hm | hm
      · exact Or.inl (profMidInc_back_of_leE hS hle hm)
      · exact Or.inr (Or.inl (profMidDec_back_of_leE hS hle hm))
      · exact Or.inr (Or.inr (profMidDec_back_of_leE hS hle hm))
    · right; right; right; right; left
      obtain ⟨⟨p1, hp1, hop⟩, ⟨p2, hbad⟩⟩ := h4
      refine ⟨⟨p1, hC37 p1 hp1, (hTrOp _ p1).mp hop⟩, ⟨p2, ?_⟩⟩
      rcases hbad with hm | hm | hm
      · exact Or.inl (profMidDec_back_of_leE hS hle hm)
      · exact Or.inr (Or.inl (profMidInc_back_of_leE hS hle hm))
      · exact Or.inr (Or.inr (profMidInc_back_of_leE hS hle hm))
    · right; right; right; right; right
      obtain ⟨⟨p1, hp1, hop⟩, ⟨p2, hbad⟩⟩ := h5
      refine ⟨⟨p1, hC37 p1 hp1, (hTrOp _ p1).mp hop⟩, ⟨p2, ?_⟩⟩
      rcases hbad with hm | hm | hm
      · exact Or.inl (profMidDec_back_of_leE hS hle hm)
      · exact Or.inr (Or.inl (profMidInc_back_of_leE hS hle hm))
      · exact Or.inr (Or.inr (profMidInc_back_of_leE hS hle hm))
  · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ?_)))))))))
    obtain ⟨⟨p1, hp1⟩, ⟨p2, hp2⟩⟩ := h11
    exact ⟨⟨p1, hC7 p1 hp1⟩, ⟨p2, profIs12_back_of_leE hS hle hp2⟩⟩

/-- Once an Environment error (`ProfEError`) occurs on a System-clean profile, all subsequent
Environment moves preserve `ProfEError`. -/
theorem profEError_of_leE {M : MinskyMachine} {nSE : ℕ} {P Q : SharedProfile M nSE}
    (hS : ¬ ProfSError P) (hE : ProfEError P) (hle : P.LeE Q) : ProfEError Q := by
  have hSt : ∀ p, ProfHasSt Q p ↔ ProfHasSt P p := fun p => by
    simp only [profHasSt_iff, P.getS_eq_of_leE hle]
  have hTr : ∀ p, ProfHasTr Q p ↔ ProfHasTr P p := fun p => by
    simp only [profHasTr_iff, P.getS_eq_of_leE hle]
  have hTrOp : ∀ op p, ProfHasTrOp Q op p ↔ ProfHasTrOp P op p := fun op p => by
    simp only [profHasTrOp_iff, P.getS_eq_of_leE hle]
  have hIncDec : ∀ p, ProfHasTrIncDec Q p ↔ ProfHasTrIncDec P p := fun p => by
    simp only [profHasTrIncDec_iff, hTrOp]
  have hSysCtrl : ∀ p, ProfHasSysCtrl Q p ↔ ProfHasSysCtrl P p := fun p => by
    simp only [profHasSysCtrl_iff, hSt, hTr, P.getS_eq_of_leE hle]
  have hSysCnt : ∀ c p, ProfHasSysCnt Q c p ↔ ProfHasSysCnt P c p := fun c p => by
    simp only [profHasSysCnt_iff, P.getS_eq_of_leE hle]
  have hlocCnt : ∀ c p,
      ((1 ≤ (Q.getE p (shB1 c)).val ∧ ¬ 1 ≤ (Q.getS p (shA1 M c)).val) ∨
       (2 ≤ (Q.getE p (shB1 c)).val ∧ ¬ 2 ≤ (Q.getS p (shA1 M c)).val) ∨
       (1 ≤ (Q.getE p (shB2 c)).val ∧ ¬ 1 ≤ (Q.getS p (shA2 M c)).val) ∨
       (2 ≤ (Q.getE p (shB2 c)).val ∧ ¬ 2 ≤ (Q.getS p (shA2 M c)).val)) → ProfEError Q := by
    intro c p hbad
    left; refine ⟨p, ?_⟩
    cases c
    · exact Or.inr (Or.inr (Or.inl hbad))
    · exact Or.inr (Or.inr (Or.inr hbad))
  rcases hE with h1 | h2 | h3 | h4 | h5 | h6
  · left
    obtain ⟨p, hp⟩ := h1
    refine ⟨p, ?_⟩
    rcases hp with ((hm1 | hm2) | hm3) | (hc1 | hc2 | hc3 | hc4) | (hf1 | hf2 | hf3 | hf4) |
        (ht1 | ht2 | ht3 | ht4)
    · refine Or.inl (Or.inl (Or.inl ⟨?_, fun h => hm1.2 ((hSysCtrl p).mp h)⟩))
      rcases hm1.1 with (h | h) | (h | h)
      · exact Or.inl (Or.inl (le_trans h (P.getE_le_of_leE hle p shESt)))
      · exact Or.inl (Or.inr (le_trans h (P.getE_le_of_leE hle p shETr)))
      · exact Or.inr (Or.inl (le_trans h (P.getE_le_of_leE hle p shEAck)))
      · exact Or.inr (Or.inr (le_trans h (P.getE_le_of_leE hle p shEFin)))
    · refine Or.inl (Or.inl (Or.inr ⟨?_, fun h => hm2.2 ((hSysCnt false p).mp h)⟩))
      rcases hm2.1 with h | h
      · exact Or.inl (le_trans h (P.getE_le_of_leE hle p (shB1 false)))
      · exact Or.inr (le_trans h (P.getE_le_of_leE hle p (shB2 false)))
    · refine Or.inl (Or.inr ⟨?_, fun h => hm3.2 ((hSysCnt true p).mp h)⟩)
      rcases hm3.1 with h | h
      · exact Or.inl (le_trans h (P.getE_le_of_leE hle p (shB1 true)))
      · exact Or.inr (le_trans h (P.getE_le_of_leE hle p (shB2 true)))
    · exact Or.inr (Or.inl (Or.inl ⟨le_trans hc1.1 (P.getE_le_of_leE hle p shESt),
        fun h => hc1.2 ((hSt p).mp h)⟩))
    · exact Or.inr (Or.inl (Or.inr (Or.inl ⟨le_trans hc2.1 (P.getE_le_of_leE hle p shETr),
        fun h => hc2.2 ((hTr p).mp h)⟩)))
    · exact Or.inr (Or.inl (Or.inr (Or.inr (Or.inl ⟨le_trans hc3.1 (P.getE_le_of_leE hle p shEAck),
        by rw [P.getS_eq_of_leE hle]; exact hc3.2⟩))))
    · exact Or.inr (Or.inl (Or.inr (Or.inr (Or.inr ⟨le_trans hc4.1 (P.getE_le_of_leE hle p shEFin),
        by rw [P.getS_eq_of_leE hle]; exact hc4.2⟩))))
    · exact Or.inr (Or.inr (Or.inl (Or.inl ⟨le_trans hf1.1 (P.getE_le_of_leE hle p (shB1 false)),
        by rw [P.getS_eq_of_leE hle]; exact hf1.2⟩)))
    · exact Or.inr (Or.inr (Or.inl (Or.inr (Or.inl
        ⟨le_trans hf2.1 (P.getE_le_of_leE hle p (shB1 false)),
          by rw [P.getS_eq_of_leE hle]; exact hf2.2⟩))))
    · exact Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inl
        ⟨le_trans hf3.1 (P.getE_le_of_leE hle p (shB2 false)),
          by rw [P.getS_eq_of_leE hle]; exact hf3.2⟩)))))
    · exact Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr
        ⟨le_trans hf4.1 (P.getE_le_of_leE hle p (shB2 false)),
          by rw [P.getS_eq_of_leE hle]; exact hf4.2⟩)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨le_trans ht1.1 (P.getE_le_of_leE hle p (shB1 true)),
        by rw [P.getS_eq_of_leE hle]; exact ht1.2⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨le_trans ht2.1 (P.getE_le_of_leE hle p (shB1 true)),
          by rw [P.getS_eq_of_leE hle]; exact ht2.2⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨le_trans ht3.1 (P.getE_le_of_leE hle p (shB2 true)),
          by rw [P.getS_eq_of_leE hle]; exact ht3.2⟩)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        ⟨le_trans ht4.1 (P.getE_le_of_leE hle p (shB2 true)),
          by rw [P.getS_eq_of_leE hle]; exact ht4.2⟩)))))
  · right; left
    obtain ⟨⟨p, hp⟩, hno⟩ := h2
    exact ⟨⟨p, le_trans hp (P.getE_le_of_leE hle p shEFin)⟩, fun ⟨q, hq1, hq2⟩ =>
      hno ⟨q, (hSysCtrl q).mp hq1, fun h => hq2 (le_trans h (P.getE_le_of_leE hle q shEFin))⟩⟩
  · right; right; left
    obtain ⟨⟨p, ⟨h1, h2⟩, hid⟩, hnom⟩ := h3
    refine ⟨⟨p, ⟨le_trans h1 (P.getE_le_of_leE hle p shETr),
      by rw [P.getS_eq_of_leE hle]; exact h2⟩, (hIncDec p).mpr hid⟩,
      fun ⟨q, hq⟩ => hnom ⟨q, profMidAny_back_of_leE hS hle hq⟩⟩
  · obtain ⟨⟨p1, hp1⟩, ⟨p2, hp2⟩⟩ := h4
    have hp1Q : ProfC3 Q p1 ∨ ProfC4 Q p1 := by
      rcases hp1 with ⟨htr, hnoet⟩ | ⟨het, hnoack⟩
      · have hnoack : ¬ 1 ≤ (P.getS p1 (shSAck M)).val := fun hack =>
          hS (Or.inl ⟨p1, Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inl ⟨hack, Or.inr hnoet⟩)))))⟩)
        by_cases hetQ : 1 ≤ (Q.getE p1 shETr).val
        · exact Or.inr ⟨hetQ, by rw [P.getS_eq_of_leE hle]; exact hnoack⟩
        · exact Or.inl ⟨(hTr p1).mpr htr, hetQ⟩
      · exact Or.inr ⟨le_trans het (P.getE_le_of_leE hle p1 shETr),
          by rw [P.getS_eq_of_leE hle]; exact hnoack⟩
    have hstep2 : ProfIs2 Q p2 ∨ ProfEError Q := by
      have hinc2 : ∀ c, ProfINC2 P c p2 → ProfINC2 Q c p2 ∨ ProfEError Q :=
        fun c ⟨a1, b1, a2, b2⟩ =>
        by
        have qa1 : Q.getS p2 (shA1 M c) = 1 := by rw [P.getS_eq_of_leE hle, a1]
        have qa2 : Q.getS p2 (shA2 M c) = 0 := by rw [P.getS_eq_of_leE hle, a2]
        have qb1ge : 1 ≤ (Q.getE p2 (shB1 c)).val := by
          have := P.getE_le_of_leE hle p2 (shB1 c); rw [b1] at this; exact this
        by_cases qb1_2 : 2 ≤ (Q.getE p2 (shB1 c)).val
        · exact Or.inr (hlocCnt c p2 (Or.inr (Or.inl ⟨qb1_2, by rw [qa1]; decide⟩)))
        · by_cases qb2_1 : 1 ≤ (Q.getE p2 (shB2 c)).val
          · exact Or.inr (hlocCnt c p2 (Or.inr (Or.inr (Or.inl ⟨qb2_1, by rw [qa2]; decide⟩))))
          · exact Or.inl ⟨qa1, Fin.ext (by omega), qa2, Fin.ext (by omega)⟩
      have hdec2 : ∀ c, ProfDEC2 P c p2 → ProfDEC2 Q c p2 ∨ ProfEError Q :=
        fun c ⟨a1, b1, a2, b2⟩ =>
        by
        have qa1 : Q.getS p2 (shA1 M c) = 2 := by rw [P.getS_eq_of_leE hle, a1]
        have qa2 : Q.getS p2 (shA2 M c) = 1 := by rw [P.getS_eq_of_leE hle, a2]
        have qb1 : Q.getE p2 (shB1 c) = 2 := Fin.ext (by
          have := P.getE_le_of_leE hle p2 (shB1 c); rw [b1] at this
          have := (Q.getE p2 (shB1 c)).isLt; omega)
        have qb2ge : 1 ≤ (Q.getE p2 (shB2 c)).val := by
          have := P.getE_le_of_leE hle p2 (shB2 c); rw [b2] at this; exact this
        by_cases qb2_2 : 2 ≤ (Q.getE p2 (shB2 c)).val
        · exact Or.inr (hlocCnt c p2 (Or.inr (Or.inr (Or.inr ⟨qb2_2, by rw [qa2]; decide⟩))))
        · exact Or.inl ⟨qa1, qb1, qa2, Fin.ext (by omega)⟩
      rcases hp2 with (h | h) | (h | h)
      · exact (hinc2 false h).imp (fun h' => Or.inl (Or.inl h')) id
      · exact (hinc2 true h).imp (fun h' => Or.inl (Or.inr h')) id
      · exact (hdec2 false h).imp (fun h' => Or.inr (Or.inl h')) id
      · exact (hdec2 true h).imp (fun h' => Or.inr (Or.inr h')) id
    rcases hstep2 with his2 | herr
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨p1, hp1Q⟩, ⟨p2, his2⟩⟩)))
    · exact herr
  · obtain ⟨⟨p1, h1a, h1b⟩, ⟨p2, hp2⟩⟩ := h5
    have hp1Q : ProfC6 Q p1 := ⟨le_trans h1a (P.getE_le_of_leE hle p1 shEAck),
      by rw [P.getS_eq_of_leE hle]; exact h1b⟩
    have hstep12 : (ProfIs1 Q p2 ∨ ProfIs2 Q p2) ∨ ProfEError Q := by
      have hinc12 : ∀ c, ProfINC1 P c p2 ∨ ProfINC2 P c p2 →
          (ProfINC1 Q c p2 ∨ ProfINC2 Q c p2) ∨ ProfEError Q := fun c hx => by
        have ⟨qa1, qa2⟩ : Q.getS p2 (shA1 M c) = 1 ∧ Q.getS p2 (shA2 M c) = 0 := by
          rcases hx with ⟨a1, _, a2, _⟩ | ⟨a1, _, a2, _⟩ <;>
            exact ⟨by rw [P.getS_eq_of_leE hle, a1], by rw [P.getS_eq_of_leE hle, a2]⟩
        by_cases qb1_2 : 2 ≤ (Q.getE p2 (shB1 c)).val
        · exact Or.inr (hlocCnt c p2 (Or.inr (Or.inl ⟨qb1_2, by rw [qa1]; decide⟩)))
        · by_cases qb2_1 : 1 ≤ (Q.getE p2 (shB2 c)).val
          · exact Or.inr (hlocCnt c p2 (Or.inr (Or.inr (Or.inl ⟨qb2_1, by rw [qa2]; decide⟩))))
          · have qb2 : Q.getE p2 (shB2 c) = 0 := Fin.ext (by omega)
            by_cases qb1_0 : (Q.getE p2 (shB1 c)).val = 0
            · exact Or.inl (Or.inl ⟨qa1, Fin.ext qb1_0, qa2, qb2⟩)
            · exact Or.inl (Or.inr ⟨qa1, Fin.ext (by omega), qa2, qb2⟩)
      have hdec12 : ∀ c, ProfDEC1 P c p2 ∨ ProfDEC2 P c p2 →
          (ProfDEC1 Q c p2 ∨ ProfDEC2 Q c p2) ∨ ProfEError Q := fun c hx => by
        have ⟨qa1, qa2, qb1ge, qb2ge⟩ : Q.getS p2 (shA1 M c) = 2 ∧ Q.getS p2 (shA2 M c) = 1 ∧
            1 ≤ (Q.getE p2 (shB1 c)).val ∧ 1 ≤ (Q.getE p2 (shB2 c)).val := by
          have he1 := P.getE_le_of_leE hle p2 (shB1 c)
          have he2 := P.getE_le_of_leE hle p2 (shB2 c)
          rcases hx with ⟨a1, b1, a2, b2⟩ | ⟨a1, b1, a2, b2⟩ <;>
            refine ⟨by rw [P.getS_eq_of_leE hle, a1], by rw [P.getS_eq_of_leE hle, a2], ?_, ?_⟩ <;>
            (rw [b1] at he1; rw [b2] at he2; omega)
        by_cases qb2_2 : 2 ≤ (Q.getE p2 (shB2 c)).val
        · exact Or.inr (hlocCnt c p2 (Or.inr (Or.inr (Or.inr ⟨qb2_2, by rw [qa2]; decide⟩))))
        · have qb2 : Q.getE p2 (shB2 c) = 1 := Fin.ext (by omega)
          have qb1lt := (Q.getE p2 (shB1 c)).isLt
          by_cases qb1_1 : (Q.getE p2 (shB1 c)).val = 1
          · exact Or.inl (Or.inl ⟨qa1, Fin.ext qb1_1, qa2, qb2⟩)
          · exact Or.inl (Or.inr ⟨qa1, Fin.ext (by omega), qa2, qb2⟩)
      rcases hp2 with ((h | h) | (h | h)) | ((h | h) | (h | h))
      · rcases hinc12 false (Or.inl h) with (h' | h') | he
        · exact Or.inl (Or.inl (Or.inl (Or.inl h')))
        · exact Or.inl (Or.inr (Or.inl (Or.inl h')))
        · exact Or.inr he
      · rcases hinc12 true (Or.inl h) with (h' | h') | he
        · exact Or.inl (Or.inl (Or.inl (Or.inr h')))
        · exact Or.inl (Or.inr (Or.inl (Or.inr h')))
        · exact Or.inr he
      · rcases hdec12 false (Or.inl h) with (h' | h') | he
        · exact Or.inl (Or.inl (Or.inr (Or.inl h')))
        · exact Or.inl (Or.inr (Or.inr (Or.inl h')))
        · exact Or.inr he
      · rcases hdec12 true (Or.inl h) with (h' | h') | he
        · exact Or.inl (Or.inl (Or.inr (Or.inr h')))
        · exact Or.inl (Or.inr (Or.inr (Or.inr h')))
        · exact Or.inr he
      · rcases hinc12 false (Or.inr h) with (h' | h') | he
        · exact Or.inl (Or.inl (Or.inl (Or.inl h')))
        · exact Or.inl (Or.inr (Or.inl (Or.inl h')))
        · exact Or.inr he
      · rcases hinc12 true (Or.inr h) with (h' | h') | he
        · exact Or.inl (Or.inl (Or.inl (Or.inr h')))
        · exact Or.inl (Or.inr (Or.inl (Or.inr h')))
        · exact Or.inr he
      · rcases hdec12 false (Or.inr h) with (h' | h') | he
        · exact Or.inl (Or.inl (Or.inr (Or.inl h')))
        · exact Or.inl (Or.inr (Or.inr (Or.inl h')))
        · exact Or.inr he
      · rcases hdec12 true (Or.inr h) with (h' | h') | he
        · exact Or.inl (Or.inl (Or.inr (Or.inr h')))
        · exact Or.inl (Or.inr (Or.inr (Or.inr h')))
        · exact Or.inr he
    rcases hstep12 with his | herr
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨p1, hp1Q⟩, ⟨p2, his⟩⟩))))
    · exact herr
  · right; right; right; right; right
    obtain ⟨⟨p1, hp1, hid⟩, hnom⟩ := h6
    have hp1Q : ProfC5 Q p1 ∨ ProfC6 Q p1 := by
      rcases hp1 with ⟨hsack, hnoeack⟩ | ⟨heack, hnosfin⟩
      · have hnosfin : ¬ 1 ≤ (P.getS p1 (shSFin M)).val := fun hsf =>
          hS (Or.inl ⟨p1, Or.inr (Or.inl (Or.inr (Or.inr
            (Or.inr (Or.inr ⟨hsf, Or.inr hnoeack⟩)))))⟩)
        by_cases heackQ : 1 ≤ (Q.getE p1 shEAck).val
        · exact Or.inr ⟨heackQ, by rw [P.getS_eq_of_leE hle]; exact hnosfin⟩
        · exact Or.inl ⟨by rw [P.getS_eq_of_leE hle]; exact hsack, heackQ⟩
      · exact Or.inr ⟨le_trans heack (P.getE_le_of_leE hle p1 shEAck),
          by rw [P.getS_eq_of_leE hle]; exact hnosfin⟩
    exact ⟨⟨p1, hp1Q, (hIncDec p1).mpr hid⟩,
      fun ⟨q, hq⟩ => hnom ⟨q, profMidAny_back_of_leE hS hle hq⟩⟩


end Papers.arxiv_2307_04499
