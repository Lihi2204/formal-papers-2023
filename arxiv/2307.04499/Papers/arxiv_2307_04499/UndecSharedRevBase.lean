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
public import Papers.arxiv_2307_04499.UndecCommon
public import Papers.arxiv_2307_04499.UndecSharedDef
public import Papers.arxiv_2307_04499.UndecSharedProf
public import Papers.arxiv_2307_04499.UndecSharedMono
public import Mathlib.Data.Finset.Card

/-!
# Reverse Simulation Base Helpers for `SharedSynth(FO^2[~])` (Theorem 5)

This module provides pure-System profile monotonicity lemmas, the `SimState` invariant, and the
base case `sim_init` for the reverse direction of Theorem 5 (`th:twomixed`).

## Main definitions

* `Papers.arxiv_2307_04499.SimState`: simulation state invariant at step `r`.

## Main results

* `Papers.arxiv_2307_04499.not_profEError_of_leS`: preservation of `¬ ProfEError` under `LeS`.
* `Papers.arxiv_2307_04499.sim_init`: base case `Nonempty (SimState M nSE σ 0)`.
-/

public section

namespace Papers.arxiv_2307_04499

/-! ### Pure-System extension and profile monotonicity helpers -/

/-- Helper `getS_le_of_leS` for the Theorem 5 reverse simulation. -/
theorem getS_le_of_leS {M : MinskyMachine} {nSE : ℕ} {P Q : SharedProfile M nSE}
    (h : P.LeS Q) (p : Fin nSE) (a : ℕ) : (P.getS p a).val ≤ (Q.getS p a).val := by
  by_cases hlt : a < shAS M
  · simp only [SharedProfile.getS_eq, hlt, ↓reduceDIte]; exact h.1 p ⟨a, hlt⟩
  · simp only [SharedProfile.getS_eq, hlt, ↓reduceDIte]; exact le_rfl

/-- Helper `getE_eq_of_leS` for the Theorem 5 reverse simulation. -/
theorem getE_eq_of_leS {M : MinskyMachine} {nSE : ℕ} {P Q : SharedProfile M nSE}
    (h : P.LeS Q) (p : Fin nSE) (b : ℕ) : Q.getE p b = P.getE p b := by
  simp only [SharedProfile.getE_eq, h.2]

/-- Helper `prefixCompatible_takePrefix` for the Theorem 5 reverse simulation. -/
theorem prefixCompatible_takePrefix {aS aE nS nE nSE : ℕ}
    {σ : Strategy aS aE nS nE nSE} {w : DataWord aS aE nS nE nSE}
    (hcomp : Compatible σ w) (m : ℕ) : PrefixCompatible σ (w.takePrefix m) := by
  cases w with
  | fin l =>
    rw [compatible_fin_iff] at hcomp
    rw [DataWord.takePrefix_fin]
    intro i s hi
    have hlt : i.val < l.length := by have := i.isLt; simp at this; omega
    have hle : i.val ≤ m := by have := i.isLt; simp at this; omega
    rw [List.getElem_take] at hi
    rw [List.take_take, Nat.min_eq_left hle]
    exact hcomp.1 ⟨i.val, hlt⟩ s hi
  | inf f =>
    rw [compatible_inf_iff] at hcomp
    rw [DataWord.takePrefix_inf]
    intro i s hi
    have him : i.val < m := by
      have := i.isLt; simp only [List.length_map, List.length_range] at this; exact this
    simp only [List.getElem_map, List.getElem_range] at hi
    have htake : ((List.range m).map f).take i.val = (List.range i.val).map f := by
      refine List.ext_getElem (by simp; omega) fun j hj1 hj2 => ?_
      simp only [List.getElem_take, List.getElem_map, List.getElem_range]
    rw [htake]
    exact hcomp i.val s hi

/-- Helper `pureSys_step` for the Theorem 5 reverse simulation. -/
theorem pureSys_step {M : MinskyMachine} {nSE : ℕ}
    {σ : Strategy (shAS M) 8 0 0 nSE} (hwin : IsWinning σ (phiShared M))
    {h₀ : List (Event (shAS M) 8 0 0 nSE)} (hpc : PrefixCompatible σ h₀) :
    ∃ h₁, PrefixCompatible σ h₁ ∧
      (sharedProfile (.fin h₀)).LeS (sharedProfile (.fin h₁)) ∧
      0 < nSE ∧ ProfWin (sharedProfile (.fin h₁)) := by
  obtain ⟨w, hcomp, hfair, htake, hallL, hlen⟩ := extendPureSys σ h₀ hpc
  obtain ⟨N0, hstab⟩ := sharedProfile_stabilizes w
  let m := max N0 h₀.length
  let h₁ := w.takePrefix m
  have hprof_eq : sharedProfile (.fin h₁) = sharedProfile w := hstab m (le_max_left _ _)
  have hmod : w.Models (phiShared M) := isWinning_iff.mp hwin w hcomp hfair
  obtain ⟨hnSE, hpwin⟩ := (realize_phiShared_iff w).mp hmod
  rw [← hprof_eq] at hpwin
  have htake0 : h₁.take h₀.length = h₀ := by
    cases w with
    | fin l =>
      dsimp only [h₁]
      rw [DataWord.takePrefix_fin] at htake ⊢
      rw [List.take_take, Nat.min_eq_left (le_max_right _ _)]
      exact htake
    | inf f =>
      dsimp only [h₁]
      rw [DataWord.takePrefix_inf] at htake ⊢
      rw [← htake]
      refine List.ext_getElem (by simp [m]) fun j hj1 hj2 => ?_
      simp only [List.getElem_take, List.getElem_map, List.getElem_range]
  have hlen01 : h₀.length ≤ h₁.length := by
    have := congrArg List.length htake0
    rw [List.length_take] at this; omega
  have hget0 : ∀ (i : Fin h₀.length), h₁[i.val]'(by omega) = h₀[i.val] := fun i => by
    have h1 : (h₁.take h₀.length)[i.val]'(by rw [htake0]; exact i.isLt) = h₀[i.val] := by
      simp [htake0]
    rwa [List.getElem_take] at h1
  have hgetL : ∀ (i : Fin h₁.length), h₀.length ≤ i.val → (h₁[i.val]).isLeft := by
    intro i hge
    cases w with
    | fin l =>
      dsimp only [h₁] at i ⊢
      have hilt : i.val < l.length := by
        have := i.isLt; simp only [DataWord.takePrefix_fin, List.length_take] at this; omega
      have hev := hallL ⟨i.val, hilt⟩ (by rw [DataWord.posIdx_fin]; exact hge)
      rw [DataWord.eventAt_fin] at hev
      simp only [DataWord.takePrefix_fin, List.getElem_take]; exact hev
    | inf f =>
      dsimp only [h₁] at i ⊢
      have hev := hallL i.val (by rw [DataWord.posIdx_inf]; exact hge)
      rw [DataWord.eventAt_inf] at hev
      simp only [DataWord.takePrefix_inf, List.getElem_map, List.getElem_range]; exact hev
  have hleS : (sharedProfile (.fin h₀)).LeS (sharedProfile (.fin h₁)) := by
    refine ⟨fun p a => ?_, ?_⟩
    · have h1 : 1 ≤ ((sharedProfile (.fin h₀)).cntS p a).val →
          1 ≤ ((sharedProfile (.fin h₁)).cntS p a).val := by
        rw [sharedProfile_cntS_ge1, sharedProfile_cntS_ge1]
        rintro ⟨i, hi⟩
        dsimp only [DataWord.pos_fin] at i
        rw [DataWord.eventAt_fin] at hi
        exact ⟨⟨i.val, by omega⟩, by rw [DataWord.eventAt_fin, hget0 i]; exact hi⟩
      have h2 : 2 ≤ ((sharedProfile (.fin h₀)).cntS p a).val →
          2 ≤ ((sharedProfile (.fin h₁)).cntS p a).val := by
        rw [sharedProfile_cntS_ge2, sharedProfile_cntS_ge2]
        rintro ⟨i, j, hij, hi, hj⟩
        dsimp only [DataWord.pos_fin] at i j
        rw [DataWord.eventAt_fin] at hi hj
        refine ⟨⟨i.val, by omega⟩, ⟨j.val, by omega⟩,
          fun heq => by
            dsimp only [DataWord.pos_fin] at heq
            exact hij (Fin.ext (congrArg (Fin.val (n := h₁.length)) heq)),
          by rw [DataWord.eventAt_fin, hget0 i]; exact hi,
          by rw [DataWord.eventAt_fin, hget0 j]; exact hj⟩
      omega
    · funext p b
      have h1 : 1 ≤ ((sharedProfile (.fin h₀)).cntE p b).val ↔
          1 ≤ ((sharedProfile (.fin h₁)).cntE p b).val := by
        rw [sharedProfile_cntE_ge1, sharedProfile_cntE_ge1]
        constructor
        · rintro ⟨i, hi⟩
          dsimp only [DataWord.pos_fin] at i; rw [DataWord.eventAt_fin] at hi
          exact ⟨⟨i.val, by omega⟩, by rw [DataWord.eventAt_fin, hget0 i]; exact hi⟩
        · rintro ⟨i, hi⟩
          dsimp only [DataWord.pos_fin] at i; rw [DataWord.eventAt_fin] at hi
          have hilt : i.val < h₀.length := by
            by_contra hge
            have hL := hgetL i (by omega); rw [hi] at hL; simp at hL
          exact ⟨⟨i.val, hilt⟩, by rw [DataWord.eventAt_fin, ← hget0 ⟨i.val, hilt⟩]; exact hi⟩
      have h2 : 2 ≤ ((sharedProfile (.fin h₀)).cntE p b).val ↔
          2 ≤ ((sharedProfile (.fin h₁)).cntE p b).val := by
        rw [sharedProfile_cntE_ge2, sharedProfile_cntE_ge2]
        constructor
        · rintro ⟨i, j, hij, hi, hj⟩
          dsimp only [DataWord.pos_fin] at i j; rw [DataWord.eventAt_fin] at hi hj
          refine ⟨⟨i.val, by omega⟩, ⟨j.val, by omega⟩,
            fun heq => by
              dsimp only [DataWord.pos_fin] at heq
              exact hij (Fin.ext (congrArg (Fin.val (n := h₁.length)) heq)),
            by rw [DataWord.eventAt_fin, hget0 i]; exact hi,
            by rw [DataWord.eventAt_fin, hget0 j]; exact hj⟩
        · rintro ⟨i, j, hij, hi, hj⟩
          dsimp only [DataWord.pos_fin] at i j; rw [DataWord.eventAt_fin] at hi hj
          have hilt : i.val < h₀.length := by
            by_contra hge; have hL := hgetL i (by omega); rw [hi] at hL; simp at hL
          have hjlt : j.val < h₀.length := by
            by_contra hge; have hL := hgetL j (by omega); rw [hj] at hL; simp at hL
          refine ⟨⟨i.val, hilt⟩, ⟨j.val, hjlt⟩,
            fun heq => by
              dsimp only [DataWord.pos_fin] at heq
              exact hij (Fin.ext (congrArg (Fin.val (n := h₀.length)) heq)),
            by rw [DataWord.eventAt_fin, ← hget0 ⟨i.val, hilt⟩]; exact hi,
            by rw [DataWord.eventAt_fin, ← hget0 ⟨j.val, hjlt⟩]; exact hj⟩
      exact Fin.ext (by omega)
  exact ⟨h₁, prefixCompatible_takePrefix hcomp m, hleS, hnSE, hpwin⟩

/-! ### Stability of local predicates and `¬ ProfEError` under `LeS` -/

/-- Helper `localSCnt_of_not_sErr` for the Theorem 5 reverse simulation. -/
theorem localSCnt_of_not_sErr {M : MinskyMachine} {nSE : ℕ} {P : SharedProfile M nSE}
    (hS : ¬ ProfSError P) (c : Bool) (p : Fin nSE) :
    (2 ≤ (P.getS p (shA1 M c)).val → 1 ≤ (P.getE p (shB2 c)).val) ∧
    (1 ≤ (P.getS p (shA2 M c)).val → 1 ≤ (P.getE p (shB1 c)).val) ∧
    (2 ≤ (P.getS p (shA2 M c)).val → 2 ≤ (P.getE p (shB1 c)).val) := by
  have hloc : ¬ ProfLocalSErr P p := fun h => hS (Or.inl ⟨p, h⟩)
  cases c
  · exact ⟨fun h => by by_contra h'; exact hloc (Or.inr (Or.inr (Or.inl (Or.inl ⟨h, h'⟩)))),
      fun h => by by_contra h'; exact hloc (Or.inr (Or.inr (Or.inl (Or.inr (Or.inl ⟨h, h'⟩))))),
      fun h => by by_contra h'; exact hloc (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr ⟨h, h'⟩)))))⟩
  · exact ⟨fun h => by by_contra h'; exact hloc (Or.inr (Or.inr (Or.inr (Or.inl ⟨h, h'⟩)))),
      fun h => by by_contra h'; exact hloc (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h, h'⟩))))),
      fun h => by by_contra h'; exact hloc (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h, h'⟩)))))⟩

/-- Helper `localECnt_of_not_eErr` for the Theorem 5 reverse simulation. -/
theorem localECnt_of_not_eErr {M : MinskyMachine} {nSE : ℕ} {P : SharedProfile M nSE}
    (hE : ¬ ProfEError P) (c : Bool) (p : Fin nSE) :
    (1 ≤ (P.getE p (shB1 c)).val → 1 ≤ (P.getS p (shA1 M c)).val) ∧
    (2 ≤ (P.getE p (shB1 c)).val → 2 ≤ (P.getS p (shA1 M c)).val) ∧
    (1 ≤ (P.getE p (shB2 c)).val → 1 ≤ (P.getS p (shA2 M c)).val) ∧
    (2 ≤ (P.getE p (shB2 c)).val → 2 ≤ (P.getS p (shA2 M c)).val) := by
  have hloc : ¬ ProfLocalEErr P p := fun h => hE (Or.inl ⟨p, h⟩)
  cases c
  · exact ⟨fun h => by by_contra h'; exact hloc (Or.inr (Or.inr (Or.inl (Or.inl ⟨h, h'⟩)))),
      fun h => by by_contra h'; exact hloc (Or.inr (Or.inr (Or.inl (Or.inr (Or.inl ⟨h, h'⟩))))),
      fun h => by
        by_contra h'; exact hloc (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inl ⟨h, h'⟩)))))),
      fun h => by
        by_contra h'; exact hloc (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr ⟨h, h'⟩))))))⟩
  · exact ⟨fun h => by by_contra h'; exact hloc (Or.inr (Or.inr (Or.inr (Or.inl ⟨h, h'⟩)))),
      fun h => by by_contra h'; exact hloc (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h, h'⟩))))),
      fun h => by
        by_contra h'; exact hloc (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h, h'⟩)))))),
      fun h => by
        by_contra h'; exact hloc (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h, h'⟩))))))⟩

/-- Helper `profMidInc_mono_of_leS` for the Theorem 5 reverse simulation. -/
theorem profMidInc_mono_of_leS {M : MinskyMachine} {nSE : ℕ} {P Q : SharedProfile M nSE}
    (hS' : ¬ ProfSError Q) (hle : P.LeS Q) {c : Bool} {p : Fin nSE} :
    (ProfINC1 P c p → ProfINC1 Q c p) ∧
    (ProfINC2 P c p → ProfINC2 Q c p ∨ ProfINC3 Q c p) ∧
    (ProfINC3 P c p → ProfINC3 Q c p) := by
  obtain ⟨hA1, hA2_1, hA2_2⟩ := localSCnt_of_not_sErr hS' c p
  have h1 := getS_le_of_leS hle p (shA1 M c)
  have h2 := getS_le_of_leS hle p (shA2 M c)
  have hb1 := getE_eq_of_leS hle p (shB1 c)
  have hb2 := getE_eq_of_leS hle p (shB2 c)
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨ha1, hbb1, ha2, hbb2⟩
    have hq1 : Q.getS p (shA1 M c) = 1 := Fin.ext (by
      have hlt := (Q.getS p (shA1 M c)).isLt
      have hn2 : ¬ 2 ≤ (Q.getS p (shA1 M c)).val := fun h => by
        have := hA1 h; rw [hb2, hbb2] at this; exact absurd this (by decide)
      rw [ha1] at h1; omega)
    have hq2 : Q.getS p (shA2 M c) = 0 := Fin.ext (by
      have hn1 : ¬ 1 ≤ (Q.getS p (shA2 M c)).val := fun h => by
        have := hA2_1 h; rw [hb1, hbb1] at this; exact absurd this (by decide)
      omega)
    exact ⟨hq1, hb1.trans hbb1, hq2, hb2.trans hbb2⟩
  · rintro ⟨ha1, hbb1, ha2, hbb2⟩
    have hq1 : Q.getS p (shA1 M c) = 1 := Fin.ext (by
      have hlt := (Q.getS p (shA1 M c)).isLt
      have hn2 : ¬ 2 ≤ (Q.getS p (shA1 M c)).val := fun h => by
        have := hA1 h; rw [hb2, hbb2] at this; exact absurd this (by decide)
      rw [ha1] at h1; omega)
    have hn2 : ¬ 2 ≤ (Q.getS p (shA2 M c)).val := fun h => by
      have := hA2_2 h; rw [hb1, hbb1] at this; exact absurd this (by decide)
    have h01 : (Q.getS p (shA2 M c)).val = 0 ∨ (Q.getS p (shA2 M c)).val = 1 := by omega
    rcases h01 with h0 | h1'
    · left; exact ⟨hq1, hb1.trans hbb1, Fin.ext h0, hb2.trans hbb2⟩
    · right; exact ⟨hq1, hb1.trans hbb1, Fin.ext h1', hb2.trans hbb2⟩
  · rintro ⟨ha1, hbb1, ha2, hbb2⟩
    have hq1 : Q.getS p (shA1 M c) = 1 := Fin.ext (by
      have hlt := (Q.getS p (shA1 M c)).isLt
      have hn2 : ¬ 2 ≤ (Q.getS p (shA1 M c)).val := fun h => by
        have := hA1 h; rw [hb2, hbb2] at this; exact absurd this (by decide)
      rw [ha1] at h1; omega)
    have hq2 : Q.getS p (shA2 M c) = 1 := Fin.ext (by
      have hn2 : ¬ 2 ≤ (Q.getS p (shA2 M c)).val := fun h => by
        have := hA2_2 h; rw [hb1, hbb1] at this; exact absurd this (by decide)
      rw [ha2] at h2; omega)
    exact ⟨hq1, hb1.trans hbb1, hq2, hb2.trans hbb2⟩

/-- Helper `profMidDec_mono_of_leS` for the Theorem 5 reverse simulation. -/
theorem profMidDec_mono_of_leS {M : MinskyMachine} {nSE : ℕ} {P Q : SharedProfile M nSE}
    (hS' : ¬ ProfSError Q) (hle : P.LeS Q) {c : Bool} {p : Fin nSE} :
    (ProfDEC1 P c p → ProfDEC1 Q c p) ∧
    (ProfDEC2 P c p → ProfDEC2 Q c p ∨ ProfDEC3 Q c p) ∧
    (ProfDEC3 P c p → ProfDEC3 Q c p) := by
  obtain ⟨_, _, hA2_2⟩ := localSCnt_of_not_sErr hS' c p
  have h1 := getS_le_of_leS hle p (shA1 M c)
  have h2 := getS_le_of_leS hle p (shA2 M c)
  have hb1 := getE_eq_of_leS hle p (shB1 c)
  have hb2 := getE_eq_of_leS hle p (shB2 c)
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨ha1, hbb1, ha2, hbb2⟩
    have hq1 : Q.getS p (shA1 M c) = 2 := Fin.ext (by
      have := (Q.getS p (shA1 M c)).isLt; rw [ha1] at h1; omega)
    have hq2 : Q.getS p (shA2 M c) = 1 := Fin.ext (by
      have hn2 : ¬ 2 ≤ (Q.getS p (shA2 M c)).val := fun h => by
        have := hA2_2 h; rw [hb1, hbb1] at this; exact absurd this (by decide)
      rw [ha2] at h2; omega)
    exact ⟨hq1, hb1.trans hbb1, hq2, hb2.trans hbb2⟩
  · rintro ⟨ha1, hbb1, ha2, hbb2⟩
    have hq1 : Q.getS p (shA1 M c) = 2 := Fin.ext (by
      have := (Q.getS p (shA1 M c)).isLt; rw [ha1] at h1; omega)
    have hlt2 := (Q.getS p (shA2 M c)).isLt
    rw [ha2] at h2
    have h12 : (Q.getS p (shA2 M c)).val = 1 ∨ (Q.getS p (shA2 M c)).val = 2 := by omega
    rcases h12 with h1' | h2'
    · left; exact ⟨hq1, hb1.trans hbb1, Fin.ext h1', hb2.trans hbb2⟩
    · right; exact ⟨hq1, hb1.trans hbb1, Fin.ext h2', hb2.trans hbb2⟩
  · rintro ⟨ha1, hbb1, ha2, hbb2⟩
    have hq1 : Q.getS p (shA1 M c) = 2 := Fin.ext (by
      have := (Q.getS p (shA1 M c)).isLt; rw [ha1] at h1; omega)
    have hq2 : Q.getS p (shA2 M c) = 2 := Fin.ext (by
      have := (Q.getS p (shA2 M c)).isLt; rw [ha2] at h2; omega)
    exact ⟨hq1, hb1.trans hbb1, hq2, hb2.trans hbb2⟩

/-- Helper `profMidAny_mono_of_leS` for the Theorem 5 reverse simulation. -/
theorem profMidAny_mono_of_leS {M : MinskyMachine} {nSE : ℕ} {P Q : SharedProfile M nSE}
    (hS' : ¬ ProfSError Q) (hle : P.LeS Q) {p : Fin nSE} (h : ProfMidAny P p) :
    ProfMidAny Q p := by
  rcases h with ((h | h | h) | (h | h | h)) | ((h | h | h) | (h | h | h))
  · exact Or.inl (Or.inl (Or.inl ((profMidInc_mono_of_leS hS' hle).1 h)))
  · rcases (profMidInc_mono_of_leS hS' hle).2.1 h with h' | h'
    · exact Or.inl (Or.inl (Or.inr (Or.inl h')))
    · exact Or.inl (Or.inl (Or.inr (Or.inr h')))
  · exact Or.inl (Or.inl (Or.inr (Or.inr ((profMidInc_mono_of_leS hS' hle).2.2 h))))
  · exact Or.inl (Or.inr (Or.inl ((profMidInc_mono_of_leS hS' hle).1 h)))
  · rcases (profMidInc_mono_of_leS hS' hle).2.1 h with h' | h'
    · exact Or.inl (Or.inr (Or.inr (Or.inl h')))
    · exact Or.inl (Or.inr (Or.inr (Or.inr h')))
  · exact Or.inl (Or.inr (Or.inr (Or.inr ((profMidInc_mono_of_leS hS' hle).2.2 h))))
  · exact Or.inr (Or.inl (Or.inl ((profMidDec_mono_of_leS hS' hle).1 h)))
  · rcases (profMidDec_mono_of_leS hS' hle).2.1 h with h' | h'
    · exact Or.inr (Or.inl (Or.inr (Or.inl h')))
    · exact Or.inr (Or.inl (Or.inr (Or.inr h')))
  · exact Or.inr (Or.inl (Or.inr (Or.inr ((profMidDec_mono_of_leS hS' hle).2.2 h))))
  · exact Or.inr (Or.inr (Or.inl ((profMidDec_mono_of_leS hS' hle).1 h)))
  · rcases (profMidDec_mono_of_leS hS' hle).2.1 h with h' | h'
    · exact Or.inr (Or.inr (Or.inr (Or.inl h')))
    · exact Or.inr (Or.inr (Or.inr (Or.inr h')))
  · exact Or.inr (Or.inr (Or.inr (Or.inr ((profMidDec_mono_of_leS hS' hle).2.2 h))))

/-- Helper `profIs3_mono_of_leS` for the Theorem 5 reverse simulation. -/
theorem profIs3_mono_of_leS {M : MinskyMachine} {nSE : ℕ} {P Q : SharedProfile M nSE}
    (hS' : ¬ ProfSError Q) (hle : P.LeS Q) {p : Fin nSE} (h : ProfIs3 P p) :
    ProfIs3 Q p := by
  rcases h with (h | h) | (h | h)
  · exact Or.inl (Or.inl ((profMidInc_mono_of_leS hS' hle).2.2 h))
  · exact Or.inl (Or.inr ((profMidInc_mono_of_leS hS' hle).2.2 h))
  · exact Or.inr (Or.inl ((profMidDec_mono_of_leS hS' hle).2.2 h))
  · exact Or.inr (Or.inr ((profMidDec_mono_of_leS hS' hle).2.2 h))

/-- Helper `profIs2_back_of_leS` for the Theorem 5 reverse simulation. -/
theorem profIs2_back_of_leS {M : MinskyMachine} {nSE : ℕ} {P Q : SharedProfile M nSE}
    (hE : ¬ ProfEError P) (hle : P.LeS Q) {p : Fin nSE} (h : ProfIs2 Q p) :
    ProfIs2 P p := by
  have hinc : ∀ c, ProfINC2 Q c p → ProfINC2 P c p := fun c ⟨ha1, hb1, ha2, hb2⟩ => by
    obtain ⟨he1, _, _, _⟩ := localECnt_of_not_eErr hE c p
    have h1 := getS_le_of_leS hle p (shA1 M c)
    have h2 := getS_le_of_leS hle p (shA2 M c)
    have hbb1 : P.getE p (shB1 c) = 1 := (getE_eq_of_leS hle p (shB1 c)).symm.trans hb1
    have hbb2 : P.getE p (shB2 c) = 0 := (getE_eq_of_leS hle p (shB2 c)).symm.trans hb2
    have hpa1 := he1 (by rw [hbb1]; decide)
    exact ⟨Fin.ext (by rw [ha1] at h1; omega), hbb1,
      Fin.ext (by rw [ha2] at h2; omega), hbb2⟩
  have hdec : ∀ c, ProfDEC2 Q c p → ProfDEC2 P c p := fun c ⟨ha1, hb1, ha2, hb2⟩ => by
    obtain ⟨_, he2, he3, _⟩ := localECnt_of_not_eErr hE c p
    have h1 := getS_le_of_leS hle p (shA1 M c)
    have h2 := getS_le_of_leS hle p (shA2 M c)
    have hbb1 : P.getE p (shB1 c) = 2 := (getE_eq_of_leS hle p (shB1 c)).symm.trans hb1
    have hbb2 : P.getE p (shB2 c) = 1 := (getE_eq_of_leS hle p (shB2 c)).symm.trans hb2
    have hpa1 := he2 (by rw [hbb1]; decide)
    have hpa2 := he3 (by rw [hbb2]; decide)
    exact ⟨Fin.ext (by rw [ha1] at h1; omega), hbb1,
      Fin.ext (by rw [ha2] at h2; omega), hbb2⟩
  rcases h with (h | h) | (h | h)
  · exact Or.inl (Or.inl (hinc false h))
  · exact Or.inl (Or.inr (hinc true h))
  · exact Or.inr (Or.inl (hdec false h))
  · exact Or.inr (Or.inr (hdec true h))

/-- Helper `profONE_back_of_leS` for the Theorem 5 reverse simulation. -/
theorem profONE_back_of_leS {M : MinskyMachine} {nSE : ℕ} {P Q : SharedProfile M nSE}
    (hE : ¬ ProfEError P) (hle : P.LeS Q) {c : Bool} {p : Fin nSE} (h : ProfONE Q c p) :
    ProfONE P c p := by
  obtain ⟨ha1, hb1, ha2, hb2⟩ := h
  obtain ⟨he1, _, he3, _⟩ := localECnt_of_not_eErr hE c p
  have h1 := getS_le_of_leS hle p (shA1 M c)
  have h2 := getS_le_of_leS hle p (shA2 M c)
  have hbb1 : P.getE p (shB1 c) = 1 := (getE_eq_of_leS hle p (shB1 c)).symm.trans hb1
  have hbb2 : P.getE p (shB2 c) = 1 := (getE_eq_of_leS hle p (shB2 c)).symm.trans hb2
  have hpa1 := he1 (by rw [hbb1]; decide)
  have hpa2 := he3 (by rw [hbb2]; decide)
  exact ⟨Fin.ext (by rw [ha1] at h1; omega), hbb1,
    Fin.ext (by rw [ha2] at h2; omega), hbb2⟩

/-- Helper `profONE_fwd_of_leS` for the Theorem 5 reverse simulation. -/
theorem profONE_fwd_of_leS {M : MinskyMachine} {nSE : ℕ} {P Q : SharedProfile M nSE}
    (hS' : ¬ ProfSError Q) (hle : P.LeS Q) {c : Bool} {p : Fin nSE}
    (h : ProfONE P c p) (hndec : ¬ ProfDEC1 Q c p) : ProfONE Q c p := by
  obtain ⟨ha1, hb1, ha2, hb2⟩ := h
  obtain ⟨_, _, hA2_2⟩ := localSCnt_of_not_sErr hS' c p
  have h1 := getS_le_of_leS hle p (shA1 M c)
  have h2 := getS_le_of_leS hle p (shA2 M c)
  have hbb1 : Q.getE p (shB1 c) = 1 := (getE_eq_of_leS hle p (shB1 c)).trans hb1
  have hbb2 : Q.getE p (shB2 c) = 1 := (getE_eq_of_leS hle p (shB2 c)).trans hb2
  have hq2 : Q.getS p (shA2 M c) = 1 := Fin.ext (by
    have hn2 : ¬ 2 ≤ (Q.getS p (shA2 M c)).val := fun h' => by
      have := hA2_2 h'; rw [hbb1] at this; exact absurd this (by decide)
    rw [ha2] at h2; omega)
  have hq1 : Q.getS p (shA1 M c) = 1 := Fin.ext (by
    have hlt := (Q.getS p (shA1 M c)).isLt
    rw [ha1] at h1
    by_contra hne
    have h2' : Q.getS p (shA1 M c) = 2 := Fin.ext (by omega)
    exact hndec ⟨h2', hbb1, hq2, hbb2⟩)
  exact ⟨hq1, hbb1, hq2, hbb2⟩

/-- Helper `profLocalEErr_back_of_leS` for the Theorem 5 reverse simulation. -/
theorem profLocalEErr_back_of_leS {M : MinskyMachine} {nSE : ℕ} {P Q : SharedProfile M nSE}
    (hle : P.LeS Q) {p : Fin nSE} (h : ProfLocalEErr Q p) : ProfLocalEErr P p := by
  have hS := getS_le_of_leS hle p
  have hE := getE_eq_of_leS hle p
  have hSC : ProfHasSysCtrl P p → ProfHasSysCtrl Q p := by
    rintro ((⟨q, hq, h1⟩ | ⟨k, hk, h1⟩) | (h1 | h1))
    · exact Or.inl (Or.inl ⟨q, hq, le_trans h1 (hS q)⟩)
    · exact Or.inl (Or.inr ⟨k, hk, le_trans h1 (hS _)⟩)
    · exact Or.inr (Or.inl (le_trans h1 (hS _)))
    · exact Or.inr (Or.inr (le_trans h1 (hS _)))
  have hEC : ProfHasEnvCtrl Q p → ProfHasEnvCtrl P p := by
    simp only [profHasEnvCtrl_iff, hE]; exact id
  have hSCnt : ∀ c, ProfHasSysCnt P c p → ProfHasSysCnt Q c p := fun c => by
    rintro (h1 | h1)
    · exact Or.inl (le_trans h1 (hS _))
    · exact Or.inr (le_trans h1 (hS _))
  have hECnt : ∀ c, ProfHasEnvCnt Q c p → ProfHasEnvCnt P c p := fun c => by
    simp only [profHasEnvCnt_iff, hE]; exact id
  rcases h with (((h1 | h2) | h3) | (h1 | h2 | h3 | h4) | (h1 | h2 | h3 | h4) |
      (h1 | h2 | h3 | h4))
  · exact Or.inl (Or.inl (Or.inl ⟨hEC h1.1, fun hc => h1.2 (hSC hc)⟩))
  · exact Or.inl (Or.inl (Or.inr ⟨hECnt false h2.1, fun hc => h2.2 (hSCnt false hc)⟩))
  · exact Or.inl (Or.inr ⟨hECnt true h3.1, fun hc => h3.2 (hSCnt true hc)⟩)
  · exact Or.inr (Or.inl (Or.inl ⟨by simpa only [hE] using h1.1,
      fun ⟨q, hq, hq1⟩ => h1.2 ⟨q, hq, le_trans hq1 (hS q)⟩⟩))
  · exact Or.inr (Or.inl (Or.inr (Or.inl ⟨by simpa only [hE] using h2.1,
      fun ⟨k, hk, hk1⟩ => h2.2 ⟨k, hk, le_trans hk1 (hS _)⟩⟩)))
  · exact Or.inr (Or.inl (Or.inr (Or.inr (Or.inl ⟨by simpa only [hE] using h3.1,
      fun hs => h3.2 (le_trans hs (hS _))⟩))))
  · exact Or.inr (Or.inl (Or.inr (Or.inr (Or.inr ⟨by simpa only [hE] using h4.1,
      fun hs => h4.2 (le_trans hs (hS _))⟩))))
  · exact Or.inr (Or.inr (Or.inl (Or.inl ⟨by simpa only [hE] using h1.1,
      fun hs => h1.2 (le_trans hs (hS _))⟩)))
  · exact Or.inr (Or.inr (Or.inl (Or.inr (Or.inl ⟨by simpa only [hE] using h2.1,
      fun hs => h2.2 (le_trans hs (hS _))⟩))))
  · exact Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inl ⟨by simpa only [hE] using h3.1,
      fun hs => h3.2 (le_trans hs (hS _))⟩)))))
  · exact Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr ⟨by simpa only [hE] using h4.1,
      fun hs => h4.2 (le_trans hs (hS _))⟩)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by simpa only [hE] using h1.1,
      fun hs => h1.2 (le_trans hs (hS _))⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by simpa only [hE] using h2.1,
      fun hs => h2.2 (le_trans hs (hS _))⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by simpa only [hE] using h3.1,
      fun hs => h3.2 (le_trans hs (hS _))⟩)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by simpa only [hE] using h4.1,
      fun hs => h4.2 (le_trans hs (hS _))⟩)))))

/-- Helper `profTr_back_of_leS` for the Theorem 5 reverse simulation. -/
theorem profTr_back_of_leS {M : MinskyMachine} {nSE : ℕ} {P Q : SharedProfile M nSE}
    (hE : ¬ ProfEError P) (hS' : ¬ ProfSError Q) (hle : P.LeS Q) {p : Fin nSE}
    (hetr : 1 ≤ (P.getE p shETr).val) {k : ℕ} (hk : k < M.trans.length)
    (hk1 : 1 ≤ (Q.getS p (M.numStates + k)).val) :
    1 ≤ (P.getS p (M.numStates + k)).val := by
  have htrP : ProfHasTr P p := by
    by_contra hno; exact hE (Or.inl ⟨p, Or.inr (Or.inl (Or.inr (Or.inl ⟨hetr, hno⟩)))⟩)
  obtain ⟨k0, hk0, hk01⟩ := htrP
  have hkeq : k0 = k := by
    by_contra hne
    exact hS' (Or.inl ⟨p, Or.inr (Or.inl (Or.inr (Or.inl ⟨k0, hk0, k, hk, hne,
      le_trans hk01 (getS_le_of_leS hle p _), hk1⟩)))⟩)
  rwa [← hkeq]

/-- Helper `profHasTrIncDec_back_of_leS` for the Theorem 5 reverse simulation. -/
theorem profHasTrIncDec_back_of_leS {M : MinskyMachine} {nSE : ℕ}
    {P Q : SharedProfile M nSE} (hE : ¬ ProfEError P) (hS' : ¬ ProfSError Q) (hle : P.LeS Q)
    {p : Fin nSE} (hetr : 1 ≤ (P.getE p shETr).val) (hid : ProfHasTrIncDec Q p) :
    ProfHasTrIncDec P p := by
  have hb : ∀ op, ProfHasTrOp Q op p → ProfHasTrOp P op p := fun op ⟨k, hk, hop, hk1⟩ =>
    ⟨k, hk, hop, profTr_back_of_leS hE hS' hle hetr hk hk1⟩
  rcases hid with (h | h) | (h | h)
  · exact Or.inl (Or.inl (hb _ h))
  · exact Or.inl (Or.inr (hb _ h))
  · exact Or.inr (Or.inl (hb _ h))
  · exact Or.inr (Or.inr (hb _ h))

/-- Master lemma: `¬ ProfEError` is preserved under pure-System extensions `LeS` whenever
`¬ ProfSError Q` and `P` satisfies the two clean handshake invariants. -/
theorem not_profEError_of_leS {M : MinskyMachine} {nSE : ℕ} {P Q : SharedProfile M nSE}
    (hE : ¬ ProfEError P) (hS' : ¬ ProfSError Q) (hle : P.LeS Q)
    (h4 : (∃ q, ProfIs2 P q) → ∃ p, ProfC5 P p)
    (h5 : (∃ p, ProfC6 P p) → (∃ pm, ProfIs3 P pm) ∨ (∀ p, ProfC6 P p → ProfHasTrZero P p)) :
    ¬ ProfEError Q := by
  rintro (h1 | h2 | h3 | h4' | h5' | h6)
  · obtain ⟨p, hp⟩ := h1
    exact hE (Or.inl ⟨p, profLocalEErr_back_of_leS hle hp⟩)
  · obtain ⟨⟨p, hp⟩, hno⟩ := h2
    apply hE; right; left
    refine ⟨⟨p, by rw [profC8_iff, getE_eq_of_leS hle] at hp; exact hp⟩,
      fun ⟨q, hq1, hq2⟩ => hno ⟨q, ?_, ?_⟩⟩
    · rcases hq1 with (⟨st, hst, h1⟩ | ⟨k, hk, h1⟩) | (h1 | h1)
      · exact Or.inl (Or.inl ⟨st, hst, le_trans h1 (getS_le_of_leS hle q st)⟩)
      · exact Or.inl (Or.inr ⟨k, hk, le_trans h1 (getS_le_of_leS hle q _)⟩)
      · exact Or.inr (Or.inl (le_trans h1 (getS_le_of_leS hle q _)))
      · exact Or.inr (Or.inr (le_trans h1 (getS_le_of_leS hle q _)))
    · rwa [getE_eq_of_leS hle]
  · obtain ⟨⟨p, ⟨hetr, hnoack⟩, hid⟩, hnom⟩ := h3
    have hetrP : 1 ≤ (P.getE p shETr).val := by rwa [getE_eq_of_leS hle] at hetr
    have hnoackP : ¬ 1 ≤ (P.getS p (shSAck M)).val := fun h =>
      hnoack (le_trans h (getS_le_of_leS hle p _))
    apply hE; right; right; left
    exact ⟨⟨p, ⟨hetrP, hnoackP⟩, profHasTrIncDec_back_of_leS hE hS' hle hetrP hid⟩,
      fun ⟨q, hq⟩ => hnom ⟨q, profMidAny_mono_of_leS hS' hle hq⟩⟩
  · obtain ⟨⟨p', hp'⟩, ⟨q, hq⟩⟩ := h4'
    obtain ⟨p, hsa, hnea⟩ := h4 ⟨q, profIs2_back_of_leS hE hle hq⟩
    have hsaQ : 1 ≤ (Q.getS p (shSAck M)).val := le_trans hsa (getS_le_of_leS hle p _)
    have hneaQ : ¬ 1 ≤ (Q.getE p shEAck).val := by rwa [getE_eq_of_leS hle]
    have hnsfQ : ¬ 1 ≤ (Q.getS p (shSFin M)).val := fun h =>
      hS' (Or.inl ⟨p, Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr ⟨h, Or.inr hneaQ⟩)))))⟩)
    have hp_act : ProfActiveNonC7 Q p := ⟨Or.inr (Or.inl hsaQ), hnsfQ⟩
    have hnoack' : ¬ 1 ≤ (Q.getS p' (shSAck M)).val := by
      rcases hp' with ⟨_, hnetr⟩ | ⟨_, hna⟩
      · intro hsa'
        exact hS' (Or.inl ⟨p',
          Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inl ⟨hsa', Or.inr hnetr⟩)))))⟩)
      · exact hna
    have htr' : ProfHasTr Q p' := by
      rcases hp' with ⟨htr, _⟩ | ⟨hetr, _⟩
      · exact htr
      · by_contra hno
        have hlocQ : ProfLocalEErr Q p' := Or.inr (Or.inl (Or.inr (Or.inl ⟨hetr, hno⟩)))
        exact hE (Or.inl ⟨p', profLocalEErr_back_of_leS hle hlocQ⟩)
    have hnsf' : ¬ 1 ≤ (Q.getS p' (shSFin M)).val := fun h =>
      hS' (Or.inl ⟨p', Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr ⟨h, Or.inl hnoack'⟩)))))⟩)
    have hp'_act : ProfActiveNonC7 Q p' := ⟨Or.inl (Or.inr htr'), hnsf'⟩
    have huniq : ∀ p1 p2, ProfActiveNonC7 Q p1 → ProfActiveNonC7 Q p2 → p1 = p2 := by
      by_contra h; exact hS' (Or.inr (Or.inl h))
    have heq := huniq p p' hp_act hp'_act
    subst heq; exact hnoack' hsaQ
  · obtain ⟨⟨p, heack, hnsf⟩, ⟨q, hq12⟩⟩ := h5'
    have hp6 : ProfC6 P p := ⟨by rwa [getE_eq_of_leS hle] at heack,
      fun h => hnsf (le_trans h (getS_le_of_leS hle p _))⟩
    have hqm : ProfMidAny Q q := by
      rcases hq12 with ((h | h) | (h | h)) | ((h | h) | (h | h))
      · exact Or.inl (Or.inl (Or.inl h))
      · exact Or.inl (Or.inr (Or.inl h))
      · exact Or.inr (Or.inl (Or.inl h))
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inl (Or.inl (Or.inr (Or.inl h)))
      · exact Or.inl (Or.inr (Or.inr (Or.inl h)))
      · exact Or.inr (Or.inl (Or.inr (Or.inl h)))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    rcases h5 ⟨p, hp6⟩ with ⟨pm, hpm3⟩ | hallZ
    · have hpm3Q := profIs3_mono_of_leS hS' hle hpm3
      have hpmM : ProfMidAny Q pm := by
        rcases hpm3Q with (h | h) | (h | h)
        · exact Or.inl (Or.inl (Or.inr (Or.inr h)))
        · exact Or.inl (Or.inr (Or.inr (Or.inr h)))
        · exact Or.inr (Or.inl (Or.inr (Or.inr h)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
      have huniq : ∀ p1 p2, ProfMidAny Q p1 → ProfMidAny Q p2 → p1 = p2 := by
        by_contra h
        exact hS' (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))
      have heq := huniq q pm hqm hpmM
      subst heq
      have hnoMix : ∀ c, ProfHasSysCnt Q c q → ¬ ProfHasSysCnt Q (!c) q := fun c hc hnc => by
        cases c
        · exact hS' (Or.inl ⟨q, Or.inl (Or.inr ⟨hc, hnc⟩)⟩)
        · exact hS' (Or.inl ⟨q, Or.inl (Or.inr ⟨hnc, hc⟩)⟩)
      rcases hpm3Q with (h3 | h3) | (h3 | h3) <;>
        rcases hq12 with ((h | h) | (h | h)) | ((h | h) | (h | h))
      all_goals
        first
        | (have := h3.1.symm.trans h.1; exact absurd this (by decide))
        | (have := h3.2.1.symm.trans h.2.1; exact absurd this (by decide))
        | (have := h3.2.2.1.symm.trans h.2.2.1; exact absurd this (by decide))
        | exact hnoMix false (Or.inl (by rw [h3.1]; decide))
            (Or.inl (by change 1 ≤ (Q.getS q (shA1 M true)).val; rw [h.1]; decide))
        | exact hnoMix true (Or.inl (by rw [h3.1]; decide))
            (Or.inl (by change 1 ≤ (Q.getS q (shA1 M false)).val; rw [h.1]; decide))
    · have hzP := hallZ p hp6
      have hnefQ : ¬ 1 ≤ (Q.getE p shEFin).val := fun hef => by
        have hlocQ : ProfLocalEErr Q p := Or.inr (Or.inl (Or.inr (Or.inr (Or.inr ⟨hef, hnsf⟩))))
        exact hE (Or.inl ⟨p, profLocalEErr_back_of_leS hle hlocQ⟩)
      rcases hzP with ⟨k, hk, hop, hk1⟩ | ⟨k, hk, hop, hk1⟩
      · exact hS' (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          (Or.inl ⟨⟨p, ⟨⟨k, hk, le_trans hk1 (getS_le_of_leS hle p _)⟩, hnefQ⟩,
            ⟨k, hk, hop, le_trans hk1 (getS_le_of_leS hle p _)⟩⟩, Or.inl ⟨q, hqm⟩⟩)))))))))))
      · exact hS' (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          (Or.inr (Or.inl ⟨⟨p, ⟨⟨k, hk, le_trans hk1 (getS_le_of_leS hle p _)⟩, hnefQ⟩,
            ⟨k, hk, hop, le_trans hk1 (getS_le_of_leS hle p _)⟩⟩, Or.inl ⟨q, hqm⟩⟩))))))))))))
  · obtain ⟨⟨p, hp56, hid⟩, hnom⟩ := h6
    have hsaQ : 1 ≤ (Q.getS p (shSAck M)).val := by
      rcases hp56 with ⟨hsa, _⟩ | ⟨hea, _⟩
      · exact hsa
      · by_contra hna
        exact hE (Or.inl ⟨p, profLocalEErr_back_of_leS hle
          (Or.inr (Or.inl (Or.inr (Or.inr (Or.inl ⟨hea, hna⟩)))))⟩)
    have hnsfQ : ¬ 1 ≤ (Q.getS p (shSFin M)).val := by
      rcases hp56 with ⟨_, hnea⟩ | ⟨_, hnsf⟩
      · intro hsf
        exact hS' (Or.inl ⟨p,
          Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr ⟨hsf, Or.inr hnea⟩)))))⟩)
      · exact hnsf
    have hetrQ : 1 ≤ (Q.getE p shETr).val := by
      by_contra hne
      exact hS' (Or.inl ⟨p, Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inl ⟨hsaQ, Or.inr hne⟩)))))⟩)
    have hetrP : 1 ≤ (P.getE p shETr).val := by rwa [getE_eq_of_leS hle] at hetrQ
    have hidP := profHasTrIncDec_back_of_leS hE hS' hle hetrP hid
    have hnomP : ¬ ∃ q, ProfMidAny P q := fun ⟨q, hq⟩ => hnom ⟨q, profMidAny_mono_of_leS hS' hle hq⟩
    by_cases hsaP : 1 ≤ (P.getS p (shSAck M)).val
    · apply hE; right; right; right; right; right
      refine ⟨⟨p, ?_, hidP⟩, hnomP⟩
      by_cases heaP : 1 ≤ (P.getE p shEAck).val
      · right; exact ⟨heaP, fun hsf => hnsfQ (le_trans hsf (getS_le_of_leS hle p _))⟩
      · left; exact ⟨hsaP, heaP⟩
    · apply hE; right; right; left
      exact ⟨⟨p, ⟨hetrP, hsaP⟩, hidP⟩, hnomP⟩

/-! ### Reverse simulation invariant and step construction -/

/-- Reverse-simulation invariant at step `r` for `SharedSynth(FO^2[~])`. -/
structure SimState (M : MinskyMachine) (nSE : ℕ)
    (σ : Strategy (shAS M) 8 0 0 nSE) (r : ℕ) where
  /-- Prefix-compatible event history reached after `r` simulated transitions. -/
  hist : List (Event (shAS M) 8 0 0 nSE)
  /-- Current control state index of `M`. -/
  q : ℕ
  /-- Current active control process holding state `q` in phase `C2`. -/
  pC : Fin nSE
  hpc : PrefixCompatible σ hist
  hS : ¬ ProfSError (sharedProfile (.fin hist))
  hE : ¬ ProfEError (sharedProfile (.fin hist))
  hqlt : q < M.numStates
  hqne : q ≠ M.haltState
  hC2 : ProfC2 (sharedProfile (.fin hist)) pC
  hSt : 1 ≤ ((sharedProfile (.fin hist)).getS pC q).val
  hAct : ∀ p, ProfActiveCtrl (sharedProfile (.fin hist)) p → p = pC
  hNoMid : ¬ ∃ p, ProfMidAny (sharedProfile (.fin hist)) p
  hCard8 : (Finset.univ.filter (ProfC8 (sharedProfile (.fin hist)))).card = r
  hReach : Relation.ReflTransGen (fun c c' => ∃ t, MinskyStep M t c c') (M.initState, 0, 0)
    (q, (Finset.univ.filter (ProfONE (sharedProfile (.fin hist)) false)).card,
      (Finset.univ.filter (ProfONE (sharedProfile (.fin hist)) true)).card)

theorem not_c8_of_c2 {M : MinskyMachine} {nSE : ℕ} {P : SharedProfile M nSE}
    (hS : ¬ ProfSError P) (hE : ¬ ProfEError P) {p : Fin nSE} (hC2 : ProfC2 P p) :
    ¬ ProfC8 P p := fun hef => by
  have hsf : 1 ≤ (P.getS p (shSFin M)).val := by
    by_contra h; exact hE (Or.inl ⟨p, Or.inr (Or.inl (Or.inr (Or.inr (Or.inr ⟨hef, h⟩))))⟩)
  have hsa : 1 ≤ (P.getS p (shSAck M)).val := by
    by_contra h
    exact hS (Or.inl ⟨p, Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr ⟨hsf, Or.inl h⟩)))))⟩)
  exact hS (Or.inl ⟨p, Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inl ⟨hsa, Or.inl hC2.2⟩)))))⟩)

/-- Helper `activeCtrl_of_c12` for the Theorem 5 reverse simulation. -/
theorem activeCtrl_of_c12 {M : MinskyMachine} {nSE : ℕ} {P : SharedProfile M nSE}
    (hS : ¬ ProfSError P) (hE : ¬ ProfEError P) {p : Fin nSE} (h : ProfC12 P p) :
    ProfActiveCtrl P p := by
  refine ⟨Or.inl (Or.inl h.1), fun hef => ?_⟩
  have hsf : 1 ≤ (P.getS p (shSFin M)).val := by
    by_contra h'; exact hE (Or.inl ⟨p, Or.inr (Or.inl (Or.inr (Or.inr (Or.inr ⟨hef, h'⟩))))⟩)
  have hsa : 1 ≤ (P.getS p (shSAck M)).val := by
    by_contra h'
    exact hS (Or.inl ⟨p, Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr ⟨hsf, Or.inl h'⟩)))))⟩)
  exact hS (Or.inl ⟨p, Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inl ⟨hsa, Or.inl h.2⟩)))))⟩)

/-- Helper `activeCtrl_of_c2` for the Theorem 5 reverse simulation. -/
theorem activeCtrl_of_c2 {M : MinskyMachine} {nSE : ℕ} {P : SharedProfile M nSE}
    (hS : ¬ ProfSError P) (hE : ¬ ProfEError P) {p : Fin nSE} (hC2 : ProfC2 P p) :
    ProfActiveCtrl P p :=
  ⟨Or.inl (Or.inl hC2.1.1), not_c8_of_c2 hS hE hC2⟩

/-- Helper `profC1_getE_ctrl_zero` for the Theorem 5 reverse simulation. -/
theorem profC1_getE_ctrl_zero {M : MinskyMachine} {nSE : ℕ} {P : SharedProfile M nSE}
    (hS : ¬ ProfSError P) (hE : ¬ ProfEError P) {p : Fin nSE} (hC1 : ProfC1 P p) :
    ¬ ProfHasTr P p ∧ ¬ 1 ≤ (P.getE p shETr).val ∧
    ¬ 1 ≤ (P.getS p (shSAck M)).val ∧ ¬ 1 ≤ (P.getE p shEAck).val ∧
    ¬ 1 ≤ (P.getS p (shSFin M)).val ∧ ¬ 1 ≤ (P.getE p shEFin).val := by
  have hntr : ¬ ProfHasTr P p := fun ⟨k, hk, hk1⟩ =>
    hS (Or.inl ⟨p, Or.inr (Or.inl (Or.inr (Or.inr (Or.inl ⟨k, hk, hk1, Or.inr hC1.2⟩))))⟩)
  have hnetr : ¬ 1 ≤ (P.getE p shETr).val := fun h =>
    hE (Or.inl ⟨p, Or.inr (Or.inl (Or.inr (Or.inl ⟨h, hntr⟩)))⟩)
  have hnsa : ¬ 1 ≤ (P.getS p (shSAck M)).val := fun h =>
    hS (Or.inl ⟨p, Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inl ⟨h, Or.inl hntr⟩)))))⟩)
  have hnea : ¬ 1 ≤ (P.getE p shEAck).val := fun h =>
    hE (Or.inl ⟨p, Or.inr (Or.inl (Or.inr (Or.inr (Or.inl ⟨h, hnsa⟩))))⟩)
  have hnsf : ¬ 1 ≤ (P.getS p (shSFin M)).val := fun h =>
    hS (Or.inl ⟨p, Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr ⟨h, Or.inl hnsa⟩)))))⟩)
  have hnef : ¬ 1 ≤ (P.getE p shEFin).val := fun h =>
    hE (Or.inl ⟨p, Or.inr (Or.inl (Or.inr (Or.inr (Or.inr ⟨h, hnsf⟩))))⟩)
  exact ⟨hntr, hnetr, hnsa, hnea, hnsf, hnef⟩

/-- Helper `addE_ctrl_not_localEErr` for the Theorem 5 reverse simulation. -/
theorem addE_ctrl_not_localEErr {M : MinskyMachine} {nSE : ℕ} {P : SharedProfile M nSE}
    (hE : ¬ ProfEError P) {p : Fin nSE} {b : Fin 8} (hb4 : b.val < 4)
    (hSC : ProfHasSysCtrl P p)
    (hmatch : (b.val = shESt → ProfHasSt P p) ∧
      (b.val = shETr → ProfHasTr P p) ∧
      (b.val = shEAck → 1 ≤ (P.getS p (shSAck M)).val) ∧
      (b.val = shEFin → 1 ≤ (P.getS p (shSFin M)).val)) :
    ¬ ∃ q, ProfLocalEErr (P.addE p b) q := by
  rintro ⟨q, hq⟩
  by_cases hqp : q = p
  · subst q
    have hE0 : ∀ x, x ≠ b.val → (P.addE p b).getE p x = P.getE p x := fun x hx => by
      rw [P.getE_addE, ite_eq_right (fun h => hx h.2)]
    have hloc := fun h : ProfLocalEErr P p => hE (Or.inl ⟨p, h⟩)
    rcases hq with (((h1 | h2) | h3) | (h1 | h2 | h3 | h4) | h5 | h6)
    · exact h1.2 (by
        simpa only [profHasSysCtrl_iff, profHasSt_iff, profHasTr_iff,
          SharedProfile.getS_addE] using hSC)
    · apply hloc; left; left; right
      refine ⟨?_, h2.2⟩
      rcases h2.1 with h | h
      · left; rwa [hE0 (shB1 false) (by dsimp [shB1_eq]; omega)] at h
      · right; rwa [hE0 (shB2 false) (by dsimp [shB2_eq]; omega)] at h
    · apply hloc; left; right
      refine ⟨?_, h3.2⟩
      rcases h3.1 with h | h
      · left; rwa [hE0 (shB1 true) (by dsimp [shB1_eq]; omega)] at h
      · right; rwa [hE0 (shB2 true) (by dsimp [shB2_eq]; omega)] at h
    · by_cases hb : b.val = shESt
      · exact h1.2 (by simpa only [profHasSt_iff, SharedProfile.getS_addE] using hmatch.1 hb)
      · exact hloc (Or.inr (Or.inl (Or.inl
          ⟨by simpa only [hE0 shESt (Ne.symm hb)] using h1.1, h1.2⟩)))
    · by_cases hb : b.val = shETr
      · exact h2.2 (by simpa only [profHasTr_iff, SharedProfile.getS_addE] using hmatch.2.1 hb)
      · exact hloc (Or.inr (Or.inl (Or.inr (Or.inl
          ⟨by simpa only [hE0 shETr (Ne.symm hb)] using h2.1, h2.2⟩))))
    · by_cases hb : b.val = shEAck
      · exact h3.2 (hmatch.2.2.1 hb)
      · exact hloc (Or.inr (Or.inl (Or.inr (Or.inr (Or.inl
          ⟨by simpa only [hE0 shEAck (Ne.symm hb)] using h3.1, h3.2⟩)))))
    · by_cases hb : b.val = shEFin
      · exact h4.2 (hmatch.2.2.2 hb)
      · exact hloc (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr
          ⟨by simpa only [hE0 shEFin (Ne.symm hb)] using h4.1, h4.2⟩)))))
    · apply hloc; right; right; left
      rcases h5 with h | h | h | h
      · exact Or.inl ⟨by simpa only [hE0 (shB1 false) (by dsimp [shB1_eq]; omega)] using h.1, h.2⟩
      · exact Or.inr (Or.inl
          ⟨by simpa only [hE0 (shB1 false) (by dsimp [shB1_eq]; omega)] using h.1, h.2⟩)
      · exact Or.inr (Or.inr (Or.inl
          ⟨by simpa only [hE0 (shB2 false) (by dsimp [shB2_eq]; omega)] using h.1, h.2⟩))
      · exact Or.inr (Or.inr (Or.inr
          ⟨by simpa only [hE0 (shB2 false) (by dsimp [shB2_eq]; omega)] using h.1, h.2⟩))
    · apply hloc; right; right; right
      rcases h6 with h | h | h | h
      · exact Or.inl ⟨by simpa only [hE0 (shB1 true) (by dsimp [shB1_eq]; omega)] using h.1, h.2⟩
      · exact Or.inr (Or.inl
          ⟨by simpa only [hE0 (shB1 true) (by dsimp [shB1_eq]; omega)] using h.1, h.2⟩)
      · exact Or.inr (Or.inr (Or.inl
          ⟨by simpa only [hE0 (shB2 true) (by dsimp [shB2_eq]; omega)] using h.1, h.2⟩))
      · exact Or.inr (Or.inr (Or.inr
          ⟨by simpa only [hE0 (shB2 true) (by dsimp [shB2_eq]; omega)] using h.1, h.2⟩))
  · have hE0 : ∀ x, (P.addE p b).getE q x = P.getE q x := fun x => by
      rw [P.getE_addE, ite_eq_right (fun h => hqp h.1)]
    have hS0 : ∀ x, (P.addE p b).getS q x = P.getS q x := fun _ => rfl
    apply hE; left; refine ⟨q, ?_⟩
    simpa only [profLocalEErr_iff, profHasEnvCtrl_iff, profHasSysCtrl_iff, profHasEnvCnt_iff,
      profHasSysCnt_iff,
      profHasSt_iff, profHasTr_iff, hE0, hS0] using hq

/-- Helper `addE_cnt_not_localEErr` for the Theorem 5 reverse simulation. -/
theorem addE_cnt_not_localEErr {M : MinskyMachine} {nSE : ℕ} {P : SharedProfile M nSE}
    (hE : ¬ ProfEError P) {c : Bool} {pm : Fin nSE} {b : Fin 8}
    (hbc : b.val = shB1 c ∨ b.val = shB2 c)
    (hSCnt : ProfHasSysCnt P c pm)
    (hmatch : (b.val = shB1 c → ((P.addE pm b).getE pm (shB1 c)).val ≤ (P.getS pm (shA1 M c)).val) ∧
      (b.val = shB2 c → ((P.addE pm b).getE pm (shB2 c)).val ≤ (P.getS pm (shA2 M c)).val)) :
    ¬ ∃ q, ProfLocalEErr (P.addE pm b) q := by
  rintro ⟨q, hq⟩
  by_cases hqp : q = pm
  · subst q
    have hb4 : 4 ≤ b.val := by
      rcases hbc with h | h <;> cases c <;> dsimp [shB1_eq, shB2_eq] at h <;> omega
    have hE0 : ∀ x, x ≠ b.val → (P.addE pm b).getE pm x = P.getE pm x := fun x hx => by
      rw [P.getE_addE, ite_eq_right (fun h => hx h.2)]
    have hloc := fun h : ProfLocalEErr P pm => hE (Or.inl ⟨pm, h⟩)
    have hokC : ∀ (c' : Bool),
        ¬ ((1 ≤ ((P.addE pm b).getE pm (shB1 c')).val ∧ ¬ 1 ≤ (P.getS pm (shA1 M c')).val) ∨
           (2 ≤ ((P.addE pm b).getE pm (shB1 c')).val ∧ ¬ 2 ≤ (P.getS pm (shA1 M c')).val) ∨
           (1 ≤ ((P.addE pm b).getE pm (shB2 c')).val ∧ ¬ 1 ≤ (P.getS pm (shA2 M c')).val) ∨
           (2 ≤ ((P.addE pm b).getE pm (shB2 c')).val ∧ ¬ 2 ≤ (P.getS pm (shA2 M c')).val)) := by
      intro c' hbad
      obtain ⟨he1, he2, he3, he4⟩ := localECnt_of_not_eErr hE c' pm
      by_cases hcc : c' = c
      · subst hcc
        rcases hbad with ⟨h1, hn⟩ | ⟨h2, hn⟩ | ⟨h3, hn⟩ | ⟨h4, hn⟩
        · by_cases hb : b.val = shB1 c'
          · exact hn (le_trans h1 (hmatch.1 hb))
          · exact hn (he1 (by rwa [hE0 (shB1 c') (Ne.symm hb)] at h1))
        · by_cases hb : b.val = shB1 c'
          · exact hn (le_trans h2 (hmatch.1 hb))
          · exact hn (he2 (by rwa [hE0 (shB1 c') (Ne.symm hb)] at h2))
        · by_cases hb : b.val = shB2 c'
          · exact hn (le_trans h3 (hmatch.2 hb))
          · exact hn (he3 (by rwa [hE0 (shB2 c') (Ne.symm hb)] at h3))
        · by_cases hb : b.val = shB2 c'
          · exact hn (le_trans h4 (hmatch.2 hb))
          · exact hn (he4 (by rwa [hE0 (shB2 c') (Ne.symm hb)] at h4))
      · have hne1 : shB1 c' ≠ b.val := by
          rcases hbc with h | h <;> cases c <;> cases c' <;>
            dsimp [shB1_eq, shB2_eq] at h ⊢ <;> first | exact absurd rfl hcc | omega
        have hne2 : shB2 c' ≠ b.val := by
          rcases hbc with h | h <;> cases c <;> cases c' <;>
            dsimp [shB1_eq, shB2_eq] at h ⊢ <;> first | exact absurd rfl hcc | omega
        rcases hbad with ⟨h1, hn⟩ | ⟨h2, hn⟩ | ⟨h3, hn⟩ | ⟨h4, hn⟩
        · exact hn (he1 (by rwa [hE0 _ hne1] at h1))
        · exact hn (he2 (by rwa [hE0 _ hne1] at h2))
        · exact hn (he3 (by rwa [hE0 _ hne2] at h3))
        · exact hn (he4 (by rwa [hE0 _ hne2] at h4))
    rcases hq with (((h1 | h2) | h3) | (h1 | h2 | h3 | h4) | h5 | h6)
    · apply hloc; left; left; left
      refine ⟨?_, h1.2⟩
      rcases h1.1 with (h | h) | (h | h)
      · exact Or.inl (Or.inl (by rwa [hE0 shESt (by dsimp [shESt_eq]; omega)] at h))
      · exact Or.inl (Or.inr (by rwa [hE0 shETr (by dsimp [shETr_eq]; omega)] at h))
      · exact Or.inr (Or.inl (by rwa [hE0 shEAck (by dsimp [shEAck_eq]; omega)] at h))
      · exact Or.inr (Or.inr (by rwa [hE0 shEFin (by dsimp [shEFin_eq]; omega)] at h))
    · cases c
      · exact h2.2 (by simpa only [profHasSysCnt_iff, SharedProfile.getS_addE] using hSCnt)
      · apply hloc; left; left; right
        have hne1 : shB1 false ≠ b.val := by
          rcases hbc with h | h <;> dsimp [shB1_eq, shB2_eq] at h ⊢ <;> omega
        have hne2 : shB2 false ≠ b.val := by
          rcases hbc with h | h <;> dsimp [shB1_eq, shB2_eq] at h ⊢ <;> omega
        refine ⟨?_, h2.2⟩
        rcases h2.1 with h | h
        · exact Or.inl (by rwa [hE0 _ hne1] at h)
        · exact Or.inr (by rwa [hE0 _ hne2] at h)
    · cases c
      · apply hloc; left; right
        have hne1 : shB1 true ≠ b.val := by
          rcases hbc with h | h <;> dsimp [shB1_eq, shB2_eq] at h ⊢ <;> omega
        have hne2 : shB2 true ≠ b.val := by
          rcases hbc with h | h <;> dsimp [shB1_eq, shB2_eq] at h ⊢ <;> omega
        refine ⟨?_, h3.2⟩
        rcases h3.1 with h | h
        · exact Or.inl (by rwa [hE0 _ hne1] at h)
        · exact Or.inr (by rwa [hE0 _ hne2] at h)
      · exact h3.2 (by simpa only [profHasSysCnt_iff, SharedProfile.getS_addE] using hSCnt)
    · exact hloc (Or.inr (Or.inl (Or.inl
        ⟨by simpa only [hE0 shESt (by dsimp [shESt_eq]; omega)] using h1.1, h1.2⟩)))
    · exact hloc (Or.inr (Or.inl (Or.inr (Or.inl
        ⟨by simpa only [hE0 shETr (by dsimp [shETr_eq]; omega)] using h2.1, h2.2⟩))))
    · exact hloc (Or.inr (Or.inl (Or.inr (Or.inr (Or.inl
        ⟨by simpa only [hE0 shEAck (by dsimp [shEAck_eq]; omega)] using h3.1, h3.2⟩)))))
    · exact hloc (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr
        ⟨by simpa only [hE0 shEFin (by dsimp [shEFin_eq]; omega)] using h4.1, h4.2⟩)))))
    · exact hokC false h5
    · exact hokC true h6
  · have hE0 : ∀ x, (P.addE pm b).getE q x = P.getE q x := fun x => by
      rw [P.getE_addE, ite_eq_right (fun h => hqp h.1)]
    have hS0 : ∀ x, (P.addE pm b).getS q x = P.getS q x := fun _ => rfl
    apply hE; left; refine ⟨q, ?_⟩
    simpa only [profLocalEErr_iff, profHasEnvCtrl_iff, profHasSysCtrl_iff, profHasEnvCnt_iff,
      profHasSysCnt_iff,
      profHasSt_iff, profHasTr_iff, hE0, hS0] using hq

/-! ### Base case `SimState 0` and inductive step `SimState r → SimState (r + 1)` -/

/-- Helper `sim_init` for the Theorem 5 reverse simulation. -/
theorem sim_init {M : MinskyMachine} (hM : M.Valid) {nSE : ℕ}
    {σ : Strategy (shAS M) 8 0 0 nSE} (hwin : IsWinning σ (phiShared M)) :
    Nonempty (SimState M nSE σ 0) := by
  classical
  rw [MinskyMachine.valid_iff] at hM
  obtain ⟨h1, hpc1, hle1, _, hS1, hW1⟩ := pureSys_step hwin (prefixCompatible_nil σ)
  set P1 := sharedProfile (.fin h1)
  have hE0 : ∀ p b, P1.getE p b = 0 := fun p b => by
    have := getE_eq_of_leS hle1 p b
    rw [sharedProfile_nil] at this
    simpa [SharedProfile.getE_eq] using this
  have hnotE1 : ¬ ProfEError P1 := by
    rintro (⟨p, hp⟩ | ⟨⟨p, hp⟩, _⟩ | ⟨⟨p, ⟨h, _⟩, _⟩, _⟩ | ⟨_, ⟨q, hq⟩⟩ | ⟨⟨p, h, _⟩, _⟩ |
        ⟨⟨p, hp, _⟩, _⟩)
    · rcases hp with (((h | h) | h) | (h | h | h | h) | (h | h | h | h) | (h | h | h | h))
      · rcases h.1 with (h' | h') | (h' | h') <;> (rw [hE0] at h'; exact absurd h' (by decide))
      · rcases h.1 with h' | h' <;> (rw [hE0] at h'; exact absurd h' (by decide))
      · rcases h.1 with h' | h' <;> (rw [hE0] at h'; exact absurd h' (by decide))
      · rw [hE0] at h; exact absurd h.1 (by decide)
      · rw [hE0] at h; exact absurd h.1 (by decide)
      · rw [hE0] at h; exact absurd h.1 (by decide)
      · rw [hE0] at h; exact absurd h.1 (by decide)
      · rw [hE0] at h; exact absurd h.1 (by decide)
      · rw [hE0] at h; exact absurd h.1 (by decide)
      · rw [hE0] at h; exact absurd h.1 (by decide)
      · rw [hE0] at h; exact absurd h.1 (by decide)
      · rw [hE0] at h; exact absurd h.1 (by decide)
      · rw [hE0] at h; exact absurd h.1 (by decide)
      · rw [hE0] at h; exact absurd h.1 (by decide)
      · rw [hE0] at h; exact absurd h.1 (by decide)
    · rw [profC8_iff, hE0] at hp; exact absurd hp (by decide)
    · rw [hE0] at h; exact absurd h (by decide)
    · rcases hq with (h | h) | (h | h) <;>
        (have := h.2.1; rw [hE0] at this; exact absurd this (by decide))
    · rw [hE0] at h; exact absurd h (by decide)
    · rcases hp with ⟨hsa, _⟩ | ⟨hea, _⟩
      · exact hS1 (Or.inl ⟨p, Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inl
          ⟨hsa, Or.inr (by rw [hE0]; decide)⟩)))))⟩)
      · rw [hE0] at hea; exact absurd hea (by decide)
  have hnotH1 : ¬ ProfHalted P1 := fun ⟨p, ⟨⟨_, he⟩, _⟩, _⟩ => by
    rw [hE0] at he; exact absurd he (by decide)
  have hET1 : ProfETurn P1 := by
    rcases hW1 with hE | hET | hH
    · exact False.elim (hnotE1 hE)
    · exact hET
    · exact False.elim (hnotH1 hH)
  have hnoC7 : ¬ ∃ p, ProfC7 P1 p := fun ⟨p, hsf, _⟩ =>
    hS1 (Or.inl ⟨p, Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr
      ⟨hsf, Or.inr (by rw [hE0]; decide)⟩)))))⟩)
  have hnoTr : ∀ p, ¬ ProfHasTr P1 p := fun p ⟨k, hk, hk1⟩ =>
    hS1 (Or.inl ⟨p, Or.inr (Or.inl (Or.inr (Or.inr (Or.inl
      ⟨k, hk, hk1, Or.inr (by rw [hE0]; decide)⟩))))⟩)
  have hnoC5 : ¬ ∃ p, ProfC5 P1 p := fun ⟨p, hsa, _⟩ =>
    hS1 (Or.inl ⟨p, Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨hsa, Or.inl (hnoTr p)⟩)))))⟩)
  obtain ⟨pC, hpC1⟩ : ∃ pC, ProfC1 P1 pC := by
    rcases hET1 with h1 | ⟨h7, _⟩ | ⟨p, ⟨htr, _⟩, _⟩ | ⟨⟨p, ⟨htr, _⟩, _⟩, _⟩ | ⟨h5, _⟩ | ⟨h7, _⟩
    · exact h1
    · exact False.elim (hnoC7 h7)
    · exact False.elim (hnoTr p htr)
    · exact False.elim (hnoTr p htr)
    · exact False.elim (hnoC5 h5)
    · exact False.elim (hnoC7 h7)
  have hnoC8 : ¬ ∃ p, ProfC8 P1 p := fun ⟨p, hp⟩ => by
    rw [profC8_iff, hE0] at hp; exact absurd hp (by decide)
  have hStInit : 1 ≤ (P1.getS pC M.initState).val := by
    by_contra hno
    exact hS1 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨⟨hnoC8, hnoC7⟩, ⟨pC, ⟨hpC1.1, hnoTr pC⟩, hno⟩⟩)))))))
  have hNoMid1 : ¬ ∃ p, ProfMidAny P1 p := fun ⟨p, hp⟩ =>
    hS1 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨⟨⟨p, hp⟩, fun ⟨q, hq, _⟩ => hnoTr q hq⟩, Or.inr hnoC8⟩)))))))))
  have hAct1 : ∀ p, ProfActiveCtrl P1 p → p = pC := by
    intro p ⟨hSC, _⟩
    have huniq : ∀ p1 p2, ProfActiveNonC7 P1 p1 → ProfActiveNonC7 P1 p2 → p1 = p2 := by
      by_contra h; exact hS1 (Or.inr (Or.inl h))
    have hnsf : ∀ q, ¬ 1 ≤ (P1.getS q (shSFin M)).val := fun q hsf =>
      hS1 (Or.inl ⟨q, Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr
        ⟨hsf, Or.inr (by rw [hE0]; decide)⟩)))))⟩)
    exact huniq p pC ⟨hSC, hnsf p⟩ ⟨Or.inl (Or.inl hpC1.1), hnsf pC⟩
  -- Env plays `shESt` on `pC`!
  let eSt : Fin 8 := ⟨shESt, by decide⟩
  let h2 := h1 ++ [.inr (eSt, .inr pC)]
  have hP2 : sharedProfile (.fin h2) = P1.addE pC eSt := sharedProfile_append_inr h1 eSt pC
  have hpc2 : PrefixCompatible σ h2 := prefixCompatible_append_inr hpc1 (eSt, .inr pC)
  have hS2 : ¬ ProfSError (P1.addE pC eSt) := not_profSError_of_leE hS1 (P1.leE_addE pC eSt)
  have hE2 : ¬ ProfEError (P1.addE pC eSt) := by
    have hnoL := addE_ctrl_not_localEErr hnotE1 (p := pC) (b := eSt) (by decide)
      (Or.inl (Or.inl hpC1.1)) ⟨fun _ => hpC1.1, (fun h => by cases h), (fun h => by cases h),
        (fun h => by cases h)⟩
    have hE2_ne : ∀ p x, x ≠ shESt → (P1.addE pC eSt).getE p x = 0 := fun p x hx => by
      rw [P1.getE_addE, ite_eq_right (fun h => hx h.2), hE0]
    rintro (h1 | ⟨⟨p, hp⟩, _⟩ | ⟨⟨p, ⟨h, _⟩, _⟩, _⟩ | ⟨_, ⟨q, hq⟩⟩ | ⟨⟨p, h, _⟩, _⟩ |
        ⟨⟨p, hp, _⟩, _⟩)
    · exact hnoL h1
    · rw [profC8_iff, hE2_ne p shEFin (by decide)] at hp; exact absurd hp (by decide)
    · rw [hE2_ne p shETr (by decide)] at h; exact absurd h (by decide)
    · rcases hq with (h | h) | (h | h)
      · have := h.2.1; rw [hE2_ne q (shB1 false) (by decide)] at this; exact absurd this (by decide)
      · have := h.2.1; rw [hE2_ne q (shB1 true) (by decide)] at this; exact absurd this (by decide)
      · have := h.2.1; rw [hE2_ne q (shB1 false) (by decide)] at this; exact absurd this (by decide)
      · have := h.2.1; rw [hE2_ne q (shB1 true) (by decide)] at this; exact absurd this (by decide)
    · rw [hE2_ne p shEAck (by decide)] at h; exact absurd h (by decide)
    · rcases hp with ⟨hsa, _⟩ | ⟨hea, _⟩
      · exact hS2 (Or.inl ⟨p, Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inl
          ⟨hsa, Or.inr (by rw [hE2_ne p shETr (by decide)]; decide)⟩)))))⟩)
      · rw [hE2_ne p shEAck (by decide)] at hea; exact absurd hea (by decide)
  have hC2_2 : ProfC2 (P1.addE pC eSt) pC :=
    ⟨⟨hpC1.1, by rw [P1.getE_addE, ite_eq_left ⟨rfl, rfl⟩]; dsimp only; omega⟩, hnoTr pC⟩
  have hNoMid2 : ¬ ∃ p, ProfMidAny (P1.addE pC eSt) p := fun ⟨p, hp⟩ =>
    hNoMid1 ⟨p, profMidAny_back_of_leE hS1 (P1.leE_addE pC eSt) hp⟩
  have hCard8_2 : (Finset.univ.filter (ProfC8 (P1.addE pC eSt))).card = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro p _ hp
    rw [profC8_iff, P1.getE_addE, ite_eq_right (fun h => by cases h.2), hE0] at hp
    exact absurd hp (by decide)
  have hONE0 : ∀ c, (Finset.univ.filter (ProfONE (P1.addE pC eSt) c)).card = 0 := fun c => by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro p _ hp
    have hb1 := hp.2.1
    rw [P1.getE_addE,
      ite_eq_right (fun h => by cases c <;> dsimp [shB1_eq, eSt, shESt_eq] at h <;> omega),
      hE0] at hb1
    exact absurd hb1 (by decide)
  refine ⟨⟨h2, M.initState, pC, hpc2, by rwa [hP2], by rwa [hP2], hM.1, hM.2.2.1,
    by rwa [hP2], by rwa [hP2], fun p hp => ?_, by rwa [hP2], by rwa [hP2], ?_⟩⟩
  · rw [hP2] at hp
    exact hAct1 p ⟨by
      simpa only [profHasSysCtrl_iff, profHasSt_iff, profHasTr_iff, P1.getS_addE] using hp.1,
      fun h => by rw [hE0] at h; exact absurd h (by decide)⟩
  · rw [hP2, hONE0 false, hONE0 true]


end Papers.arxiv_2307_04499
