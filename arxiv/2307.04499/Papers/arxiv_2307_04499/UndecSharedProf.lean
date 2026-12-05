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
public import Papers.arxiv_2307_04499.UndecSharedProfDef
import Papers.arxiv_2307_04499.UndecCommon
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Prod

/-!
# Profile Semantics and Stabilization for `SharedSynth(FO^2[~])`

This module proves the exact equivalence `realize_phiShared_iff` between `w.Models (phiShared M)`
and `0 < nSE ∧ ProfWin (sharedProfile w)`, together with finite-prefix stabilization
`sharedProfile_stabilizes`.

## Main results

* `Papers.arxiv_2307_04499.realize_phiShared_iff`: exact profile characterization of
  `w.Models (phiShared M)`.
* `Papers.arxiv_2307_04499.sharedProfile_stabilizes`: every finite or infinite word attains its
  full 2-capped profile on a finite prefix.
-/

public section

namespace Papers.arxiv_2307_04499

open Cslib.Logic.FO

/-- Realization of `shGe1S a v` at a shared process `p`. -/
theorem realize_shGe1S {M : MinskyMachine} {nSE : ℕ} (w : SHWord M nSE) (a v : ℕ)
    (env : ℕ → Option w.Dom) (p : Fin nSE) (hv : v < 2)
    (hx : env v = some (.inr (.inr (.inr p)))) :
    realizeOpt w.interp (shGe1S a v) env ↔ 1 ≤ ((sharedProfile w).getS p a).val := by
  have hne : v ≠ 1 - v := by omega
  rw [shGe1S_eq, realizeOpt_ex]
  constructor
  · rintro ⟨m, hm⟩
    rw [realizeOpt_conj] at hm
    have hsim := (realize_fSim_at_gen w _ (x := .inr (.inr (.inr p))) (y := m)
      (by simp [hne, hx]) (by simp)).mp hm.1
    obtain ⟨i, a', p' | p', rfl, hev, ha⟩ :=
      (realize_fActS_at_gen w a (1 - v) _ (x := m) (by simp)).mp hm.2
    · exact Fin.elim0 p'
    · simp only [DataWord.domProc_inr, DataWord.domProc_inl, hev, Event.proc_inl_inr,
        Sum.inr.injEq] at hsim
      subst hsim
      have hlt : a < shAS M := by omega
      simp only [SharedProfile.getS_eq, hlt, ↓reduceDIte, sharedProfile_cntS_ge1]
      exact ⟨i, by rw [hev]; congr 2; exact Fin.ext ha⟩
  · intro hge
    by_cases hlt : a < shAS M
    · simp only [SharedProfile.getS_eq, hlt, ↓reduceDIte, sharedProfile_cntS_ge1] at hge
      obtain ⟨i, hi⟩ := hge
      refine ⟨.inl i, ?_⟩
      rw [realizeOpt_conj,
        realize_fSim_at_gen w _ (x := .inr (.inr (.inr p))) (y := .inl i)
          (by simp [hne, hx]) (by simp),
        realize_fActS_at_gen w a (1 - v) _ (x := .inl i) (by simp)]
      exact ⟨by simp [hi], i, ⟨a, hlt⟩, .inr p, rfl, hi, rfl⟩
    · simp only [SharedProfile.getS_eq, hlt, ↓reduceDIte] at hge; omega

/-- Realization of `shGe2S a v` at a shared process `p`. -/
theorem realize_shGe2S {M : MinskyMachine} {nSE : ℕ} (w : SHWord M nSE) (a v : ℕ)
    (env : ℕ → Option w.Dom) (p : Fin nSE) (hv : v < 2)
    (hx : env v = some (.inr (.inr (.inr p)))) :
    realizeOpt w.interp (shGe2S a v) env ↔ 2 ≤ ((sharedProfile w).getS p a).val := by
  have hne : v ≠ 1 - v := by omega
  rw [shGe2S_eq, realizeOpt_ex]
  constructor
  · rintro ⟨m1, hm1⟩
    rw [realizeOpt_conj, realizeOpt_conj] at hm1
    have hsim1 := (realize_fSim_at_gen w _ (x := .inr (.inr (.inr p))) (y := m1)
      (by simp [hne, hx]) (by simp)).mp hm1.1
    obtain ⟨i1, a1, p1 | p1, rfl, hev1, ha1⟩ :=
      (realize_fActS_at_gen w a (1 - v) _ (x := m1) (by simp)).mp hm1.2.1
    · exact Fin.elim0 p1
    · simp only [DataWord.domProc_inr, DataWord.domProc_inl, hev1, Event.proc_inl_inr,
        Sum.inr.injEq] at hsim1
      subst hsim1
      rw [realizeOpt_ex] at hm1; obtain ⟨m2, hm2⟩ := hm1.2.2
      rw [realizeOpt_conj, realizeOpt_conj, realizeOpt_neg] at hm2
      have hsim2 := (realize_fSim_at_gen w _ (x := m2) (y := .inl i1)
        (by simp) (by simp [hne.symm])).mp hm2.1
      obtain ⟨i2, a2, p2 | p2, rfl, hev2, ha2⟩ :=
        (realize_fActS_at_gen w a v _ (x := m2) (by simp)).mp hm2.2.2
      · exact Fin.elim0 p2
      · simp only [DataWord.domProc_inl, hev1, hev2, Event.proc_inl_inr, Sum.inr.injEq] at hsim2
        subst hsim2
        have hij : i2 ≠ i1 := fun heq => by
          apply hm2.2.1; rw [realizeOpt_equal]
          exact ⟨.inl i2, .inl i1, by simp, by simp [hne.symm], congrArg Sum.inl heq⟩
        have hlt : a < shAS M := by omega
        simp only [SharedProfile.getS_eq, hlt, ↓reduceDIte, sharedProfile_cntS_ge2]
        exact ⟨i2, i1, hij, by rw [hev2]; congr 2; exact Fin.ext ha2,
          by rw [hev1]; congr 2; exact Fin.ext ha1⟩
  · intro hge
    by_cases hlt : a < shAS M
    · simp only [SharedProfile.getS_eq, hlt, ↓reduceDIte, sharedProfile_cntS_ge2] at hge
      obtain ⟨i1, i2, hij, hi1, hi2⟩ := hge
      refine ⟨.inl i1, ?_⟩
      rw [realizeOpt_conj, realizeOpt_conj,
        realize_fSim_at_gen w _ (x := .inr (.inr (.inr p))) (y := .inl i1)
          (by simp [hne, hx]) (by simp),
        realize_fActS_at_gen w a (1 - v) _ (x := .inl i1) (by simp)]
      refine ⟨by simp [hi1], ⟨i1, ⟨a, hlt⟩, .inr p, rfl, hi1, rfl⟩, ?_⟩
      rw [realizeOpt_ex]; refine ⟨.inl i2, ?_⟩
      rw [realizeOpt_conj, realizeOpt_conj, realizeOpt_neg,
        realize_fSim_at_gen w _ (x := .inl i2) (y := .inl i1) (by simp) (by simp [hne.symm]),
        realize_fActS_at_gen w a v _ (x := .inl i2) (by simp)]
      refine ⟨by simp [hi1, hi2], fun heq => ?_, ⟨i2, ⟨a, hlt⟩, .inr p, rfl, hi2, rfl⟩⟩
      rw [realizeOpt_equal] at heq
      obtain ⟨mx, my, hx', hy', hxy⟩ := heq
      simp only [Function.update_self, Function.update_of_ne hne.symm, Option.some.injEq] at hx' hy'
      subst hx'; subst hy'
      exact hij (Sum.inl.inj hxy).symm
    · simp only [SharedProfile.getS_eq, hlt, ↓reduceDIte] at hge; omega

/-- Realization of `shGe1E b v` at a shared process `p`. -/
theorem realize_shGe1E {M : MinskyMachine} {nSE : ℕ} (w : SHWord M nSE) (b v : ℕ)
    (env : ℕ → Option w.Dom) (p : Fin nSE) (hv : v < 2)
    (hx : env v = some (.inr (.inr (.inr p)))) :
    realizeOpt w.interp (shGe1E b v) env ↔ 1 ≤ ((sharedProfile w).getE p b).val := by
  have hne : v ≠ 1 - v := by omega
  rw [shGe1E_eq, realizeOpt_ex]
  constructor
  · rintro ⟨m, hm⟩
    rw [realizeOpt_conj] at hm
    have hsim := (realize_fSim_at_gen w _ (x := .inr (.inr (.inr p))) (y := m)
      (by simp [hne, hx]) (by simp)).mp hm.1
    obtain ⟨i, b', p' | p', rfl, hev, hb⟩ :=
      (realize_fActE_at_gen w b (1 - v) _ (x := m) (by simp)).mp hm.2
    · exact Fin.elim0 p'
    · simp only [DataWord.domProc_inr, DataWord.domProc_inl, hev, Event.proc_inr_inr,
        Sum.inr.injEq] at hsim
      subst hsim
      have hlt : b < 8 := by omega
      simp only [SharedProfile.getE_eq, hlt, ↓reduceDIte, sharedProfile_cntE_ge1]
      exact ⟨i, by rw [hev]; congr 2; exact Fin.ext hb⟩
  · intro hge
    by_cases hlt : b < 8
    · simp only [SharedProfile.getE_eq, hlt, ↓reduceDIte, sharedProfile_cntE_ge1] at hge
      obtain ⟨i, hi⟩ := hge
      refine ⟨.inl i, ?_⟩
      rw [realizeOpt_conj,
        realize_fSim_at_gen w _ (x := .inr (.inr (.inr p))) (y := .inl i)
          (by simp [hne, hx]) (by simp),
        realize_fActE_at_gen w b (1 - v) _ (x := .inl i) (by simp)]
      exact ⟨by simp [hi], i, ⟨b, hlt⟩, .inr p, rfl, hi, rfl⟩
    · simp only [SharedProfile.getE_eq, hlt, ↓reduceDIte] at hge; omega

/-- Realization of `shGe2E b v` at a shared process `p`. -/
theorem realize_shGe2E {M : MinskyMachine} {nSE : ℕ} (w : SHWord M nSE) (b v : ℕ)
    (env : ℕ → Option w.Dom) (p : Fin nSE) (hv : v < 2)
    (hx : env v = some (.inr (.inr (.inr p)))) :
    realizeOpt w.interp (shGe2E b v) env ↔ 2 ≤ ((sharedProfile w).getE p b).val := by
  have hne : v ≠ 1 - v := by omega
  rw [shGe2E_eq, realizeOpt_ex]
  constructor
  · rintro ⟨m1, hm1⟩
    rw [realizeOpt_conj, realizeOpt_conj] at hm1
    have hsim1 := (realize_fSim_at_gen w _ (x := .inr (.inr (.inr p))) (y := m1)
      (by simp [hne, hx]) (by simp)).mp hm1.1
    obtain ⟨i1, b1, p1 | p1, rfl, hev1, hb1⟩ :=
      (realize_fActE_at_gen w b (1 - v) _ (x := m1) (by simp)).mp hm1.2.1
    · exact Fin.elim0 p1
    · simp only [DataWord.domProc_inr, DataWord.domProc_inl, hev1, Event.proc_inr_inr,
        Sum.inr.injEq] at hsim1
      subst hsim1
      rw [realizeOpt_ex] at hm1; obtain ⟨m2, hm2⟩ := hm1.2.2
      rw [realizeOpt_conj, realizeOpt_conj, realizeOpt_neg] at hm2
      have hsim2 := (realize_fSim_at_gen w _ (x := m2) (y := .inl i1)
        (by simp) (by simp [hne.symm])).mp hm2.1
      obtain ⟨i2, b2, p2 | p2, rfl, hev2, hb2⟩ :=
        (realize_fActE_at_gen w b v _ (x := m2) (by simp)).mp hm2.2.2
      · exact Fin.elim0 p2
      · simp only [DataWord.domProc_inl, hev1, hev2, Event.proc_inr_inr, Sum.inr.injEq] at hsim2
        subst hsim2
        have hij : i2 ≠ i1 := fun heq => by
          apply hm2.2.1; rw [realizeOpt_equal]
          exact ⟨.inl i2, .inl i1, by simp, by simp [hne.symm], congrArg Sum.inl heq⟩
        have hlt : b < 8 := by omega
        simp only [SharedProfile.getE_eq, hlt, ↓reduceDIte, sharedProfile_cntE_ge2]
        exact ⟨i2, i1, hij, by rw [hev2]; congr 2; exact Fin.ext hb2,
          by rw [hev1]; congr 2; exact Fin.ext hb1⟩
  · intro hge
    by_cases hlt : b < 8
    · simp only [SharedProfile.getE_eq, hlt, ↓reduceDIte, sharedProfile_cntE_ge2] at hge
      obtain ⟨i1, i2, hij, hi1, hi2⟩ := hge
      refine ⟨.inl i1, ?_⟩
      rw [realizeOpt_conj, realizeOpt_conj,
        realize_fSim_at_gen w _ (x := .inr (.inr (.inr p))) (y := .inl i1)
          (by simp [hne, hx]) (by simp),
        realize_fActE_at_gen w b (1 - v) _ (x := .inl i1) (by simp)]
      refine ⟨by simp [hi1], ⟨i1, ⟨b, hlt⟩, .inr p, rfl, hi1, rfl⟩, ?_⟩
      rw [realizeOpt_ex]; refine ⟨.inl i2, ?_⟩
      rw [realizeOpt_conj, realizeOpt_conj, realizeOpt_neg,
        realize_fSim_at_gen w _ (x := .inl i2) (y := .inl i1) (by simp) (by simp [hne.symm]),
        realize_fActE_at_gen w b v _ (x := .inl i2) (by simp)]
      refine ⟨by simp [hi1, hi2], fun heq => ?_, ⟨i2, ⟨b, hlt⟩, .inr p, rfl, hi2, rfl⟩⟩
      rw [realizeOpt_equal] at heq
      obtain ⟨mx, my, hx', hy', hxy⟩ := heq
      simp only [Function.update_self, Function.update_of_ne hne.symm, Option.some.injEq] at hx' hy'
      subst hx'; subst hy'
      exact hij (Sum.inl.inj hxy).symm
    · simp only [SharedProfile.getE_eq, hlt, ↓reduceDIte] at hge; omega

/-- Realization of `shCntS a m v` at a shared process `p`. -/
theorem realize_shCntS {M : MinskyMachine} {nSE : ℕ} (w : SHWord M nSE) (a : ℕ) (m : Fin 3)
    (v : ℕ) (env : ℕ → Option w.Dom) (p : Fin nSE) (hv : v < 2)
    (hx : env v = some (.inr (.inr (.inr p)))) :
    realizeOpt w.interp (shCntS a m v) env ↔ (sharedProfile w).getS p a = m := by
  have hm : m = 0 ∨ m = 1 ∨ m = 2 := by
    rcases m with ⟨_ | _ | _ | _, h⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
    · omega
  rcases hm with rfl | rfl | rfl
  · change realizeOpt w.interp (shGe1S a v).neg env ↔ (sharedProfile w).getS p a = 0
    simp only [realizeOpt_neg, realize_shGe1S w a v env p hv hx]
    exact ⟨fun h => Fin.ext (by omega), fun h => by rw [h]; decide⟩
  · change realizeOpt w.interp ((shGe1S a v).conj (shGe2S a v).neg) env ↔
      (sharedProfile w).getS p a = 1
    simp only [realizeOpt_conj, realizeOpt_neg,
      realize_shGe1S w a v env p hv hx, realize_shGe2S w a v env p hv hx]
    exact ⟨fun h => Fin.ext (by omega), fun h => by rw [h]; decide⟩
  · change realizeOpt w.interp (shGe2S a v) env ↔ (sharedProfile w).getS p a = 2
    simp only [realize_shGe2S w a v env p hv hx]
    exact ⟨fun h => Fin.ext (by have := ((sharedProfile w).getS p a).isLt; omega),
      fun h => by rw [h]; decide⟩

/-- Realization of `shCntE b m v` at a shared process `p`. -/
theorem realize_shCntE {M : MinskyMachine} {nSE : ℕ} (w : SHWord M nSE) (b : ℕ) (m : Fin 3)
    (v : ℕ) (env : ℕ → Option w.Dom) (p : Fin nSE) (hv : v < 2)
    (hx : env v = some (.inr (.inr (.inr p)))) :
    realizeOpt w.interp (shCntE b m v) env ↔ (sharedProfile w).getE p b = m := by
  have hm : m = 0 ∨ m = 1 ∨ m = 2 := by
    rcases m with ⟨_ | _ | _ | _, h⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
    · omega
  rcases hm with rfl | rfl | rfl
  · change realizeOpt w.interp (shGe1E b v).neg env ↔ (sharedProfile w).getE p b = 0
    simp only [realizeOpt_neg, realize_shGe1E w b v env p hv hx]
    exact ⟨fun h => Fin.ext (by omega), fun h => by rw [h]; decide⟩
  · change realizeOpt w.interp ((shGe1E b v).conj (shGe2E b v).neg) env ↔
      (sharedProfile w).getE p b = 1
    simp only [realizeOpt_conj, realizeOpt_neg,
      realize_shGe1E w b v env p hv hx, realize_shGe2E w b v env p hv hx]
    exact ⟨fun h => Fin.ext (by omega), fun h => by rw [h]; decide⟩
  · change realizeOpt w.interp (shGe2E b v) env ↔ (sharedProfile w).getE p b = 2
    simp only [realize_shGe2E w b v env p hv hx]
    exact ⟨fun h => Fin.ext (by have := ((sharedProfile w).getE p b).isLt; omega),
      fun h => by rw [h]; decide⟩

/-- Realization of `shExists P` whenever `P 0` realizes `Q : Fin nSE → Prop`. -/
theorem realize_shExists {M : MinskyMachine} {nSE : ℕ} (w : SHWord M nSE) (P : ℕ → RawFormula)
    (Q : Fin nSE → Prop) (env : ℕ → Option w.Dom)
    (hP : ∀ p : Fin nSE, realizeOpt w.interp (P 0)
      (Function.update env 0 (some (.inr (.inr (.inr p))))) ↔ Q p) :
    realizeOpt w.interp (shExists P) env ↔ ∃ p : Fin nSE, Q p := by
  rw [shExists_eq, realizeOpt_ex]
  constructor
  · rintro ⟨m, hm⟩
    rw [realizeOpt_conj] at hm
    obtain ⟨p, rfl⟩ := (realize_fProcSE_at_gen w 0 _ (x := m) (by simp)).mp hm.1
    exact ⟨p, (hP p).mp hm.2⟩
  · rintro ⟨p, hp⟩
    refine ⟨.inr (.inr (.inr p)), ?_⟩
    rw [realizeOpt_conj]
    exact ⟨(realize_fProcSE_at_gen w 0 _ (by simp)).mpr ⟨p, rfl⟩, (hP p).mpr hp⟩

/-- Realization of `shAtMostOne P` whenever `P 0` and `P 1` realize `Q : Fin nSE → Prop`. -/
theorem realize_shAtMostOne {M : MinskyMachine} {nSE : ℕ} (w : SHWord M nSE) (P : ℕ → RawFormula)
    (Q : Fin nSE → Prop) (env : ℕ → Option w.Dom)
    (hP0 : ∀ p : Fin nSE, realizeOpt w.interp (P 0)
      (Function.update env 0 (some (.inr (.inr (.inr p))))) ↔ Q p)
    (hP1 : ∀ p0 p1 : Fin nSE, realizeOpt w.interp (P 1)
      (Function.update (Function.update env 0 (some (.inr (.inr (.inr p0))))) 1
        (some (.inr (.inr (.inr p1))))) ↔ Q p1) :
    realizeOpt w.interp (shAtMostOne P) env ↔ ∀ p1 p2 : Fin nSE, Q p1 → Q p2 → p1 = p2 := by
  rw [shAtMostOne_eq, realizeOpt_neg, realizeOpt_ex]
  constructor
  · intro hno p1 p2 h1 h2
    by_contra hne
    apply hno
    refine ⟨.inr (.inr (.inr p1)), ?_⟩
    rw [realizeOpt_conj, realizeOpt_conj]
    refine ⟨(realize_fProcSE_at_gen w 0 _ (by simp)).mpr ⟨p1, rfl⟩, (hP0 p1).mpr h1, ?_⟩
    rw [realizeOpt_ex]; refine ⟨.inr (.inr (.inr p2)), ?_⟩
    rw [realizeOpt_conj, realizeOpt_conj, realizeOpt_neg]
    refine ⟨(realize_fProcSE_at_gen w 1 _ (by simp)).mpr ⟨p2, rfl⟩, fun heq => ?_,
      (hP1 p1 p2).mpr h2⟩
    rw [realizeOpt_equal] at heq
    obtain ⟨mx, my, hx, hy, hxy⟩ := heq
    simp only [Function.update_of_ne (by decide : (0 : ℕ) ≠ 1), Function.update_self,
      Option.some.injEq] at hx hy
    subst hx; subst hy
    exact hne (Sum.inr.inj (Sum.inr.inj (Sum.inr.inj hxy)))
  · intro huniq ⟨m1, hm1⟩
    rw [realizeOpt_conj, realizeOpt_conj] at hm1
    obtain ⟨p1, rfl⟩ := (realize_fProcSE_at_gen w 0 _ (x := m1) (by simp)).mp hm1.1
    have hq1 := (hP0 p1).mp hm1.2.1
    rw [realizeOpt_ex] at hm1; obtain ⟨m2, hm2⟩ := hm1.2.2
    rw [realizeOpt_conj, realizeOpt_conj, realizeOpt_neg] at hm2
    obtain ⟨p2, rfl⟩ := (realize_fProcSE_at_gen w 1 _ (x := m2) (by simp)).mp hm2.1
    have hq2 := (hP1 p1 p2).mp hm2.2.2
    have hpeq := huniq p1 p2 hq1 hq2
    subst hpeq
    apply hm2.2.1; rw [realizeOpt_equal]
    exact ⟨.inr (.inr (.inr p1)), .inr (.inr (.inr p1)), by simp, by simp, rfl⟩


/-! ### Equivalence `w.Models (phiShared M) ↔ 0 < nSE ∧ ProfWin (sharedProfile w)` -/

private lemma realize_shHasSt {M : MinskyMachine} {nSE : ℕ} (w : SHWord M nSE) (v : ℕ)
    (env : ℕ → Option w.Dom) (p : Fin nSE) (hv : v < 2)
    (hx : env v = some (.inr (.inr (.inr p)))) :
    realizeOpt w.interp (shHasSt M v) env ↔ ProfHasSt (sharedProfile w) p := by
  simp only [shHasSt_eq, profHasSt_iff, realizeOpt_bigDisj, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨_, ⟨q, hq, rfl⟩, h⟩
    exact ⟨q, hq, (realize_shGe1S w q v env p hv hx).mp h⟩
  · rintro ⟨q, hq, h⟩
    exact ⟨shGe1S q v, ⟨q, hq, rfl⟩, (realize_shGe1S w q v env p hv hx).mpr h⟩

private lemma realize_shHasTr {M : MinskyMachine} {nSE : ℕ} (w : SHWord M nSE) (v : ℕ)
    (env : ℕ → Option w.Dom) (p : Fin nSE) (hv : v < 2)
    (hx : env v = some (.inr (.inr (.inr p)))) :
    realizeOpt w.interp (shHasTr M v) env ↔ ProfHasTr (sharedProfile w) p := by
  simp only [shHasTr_eq, profHasTr_iff, realizeOpt_bigDisj, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨_, ⟨k, hk, rfl⟩, h⟩
    exact ⟨k, hk, (realize_shGe1S w _ v env p hv hx).mp h⟩
  · rintro ⟨k, hk, h⟩
    exact ⟨shGe1S (M.numStates + k) v, ⟨k, hk, rfl⟩, (realize_shGe1S w _ v env p hv hx).mpr h⟩

private lemma realize_shHasTrOp {M : MinskyMachine} {nSE : ℕ} (w : SHWord M nSE) (op : MinskyOp)
    (v : ℕ) (env : ℕ → Option w.Dom) (p : Fin nSE) (hv : v < 2)
    (hx : env v = some (.inr (.inr (.inr p)))) :
    realizeOpt w.interp (shHasTrOp M op v) env ↔ ProfHasTrOp (sharedProfile w) op p := by
  simp only [shHasTrOp_eq, profHasTrOp_iff, realizeOpt_bigDisj, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨_, ⟨k, hk, rfl⟩, h⟩
    rw [List.getElem?_eq_getElem hk] at h; dsimp only at h
    split_ifs at h with hop
    · exact ⟨k, hk, hop, (realize_shGe1S w _ v env p hv hx).mp h⟩
    · rw [realizeOpt_falsum] at h; exact False.elim h
  · rintro ⟨k, hk, hop, h⟩
    refine ⟨shGe1S (M.numStates + k) v, ⟨k, hk, ?_⟩, (realize_shGe1S w _ v env p hv hx).mpr h⟩
    rw [List.getElem?_eq_getElem hk]; simp [hop]

private lemma realize_shCntState {M : MinskyMachine} {nSE : ℕ} (w : SHWord M nSE) (c : Bool)
    (x1 y1 x2 y2 : Fin 3) (v : ℕ) (env : ℕ → Option w.Dom) (p : Fin nSE) (hv : v < 2)
    (hx : env v = some (.inr (.inr (.inr p)))) :
    realizeOpt w.interp (shCntState M c x1 y1 x2 y2 v) env ↔
      ProfCntState (sharedProfile w) c x1 y1 x2 y2 p := by
  simp only [shCntState_eq, profCntState_iff, realizeOpt_conj,
    realize_shCntS w _ _ v env p hv hx, realize_shCntE w _ _ v env p hv hx, and_assoc]

private lemma realize_shMidAny {M : MinskyMachine} {nSE : ℕ} (w : SHWord M nSE) (v : ℕ)
    (env : ℕ → Option w.Dom) (p : Fin nSE) (hv : v < 2)
    (hx : env v = some (.inr (.inr (.inr p)))) :
    realizeOpt w.interp (shMidAny M v) env ↔ ProfMidAny (sharedProfile w) p := by
  simp only [shMidAny_eq, shMidInc_eq, shMidDec_eq, shINC1_eq, shINC2_eq, shINC3_eq, shDEC1_eq,
    shDEC2_eq, shDEC3_eq,
    profMidAny_iff, profMidInc_iff, profMidDec_iff, realizeOpt_disj,
    realize_shCntState w _ _ _ _ _ v env p hv hx, or_assoc]

private lemma realize_shIs1 {M : MinskyMachine} {nSE : ℕ} (w : SHWord M nSE) (v : ℕ)
    (env : ℕ → Option w.Dom) (p : Fin nSE) (hv : v < 2)
    (hx : env v = some (.inr (.inr (.inr p)))) :
    realizeOpt w.interp (shIs1 M v) env ↔ ProfIs1 (sharedProfile w) p := by
  simp only [shIs1_eq, shINC1_eq, shDEC1_eq, profIs1_iff, realizeOpt_disj,
    realize_shCntState w _ _ _ _ _ v env p hv hx]

private lemma realize_shIs2 {M : MinskyMachine} {nSE : ℕ} (w : SHWord M nSE) (v : ℕ)
    (env : ℕ → Option w.Dom) (p : Fin nSE) (hv : v < 2)
    (hx : env v = some (.inr (.inr (.inr p)))) :
    realizeOpt w.interp (shIs2 M v) env ↔ ProfIs2 (sharedProfile w) p := by
  simp only [shIs2_eq, shINC2_eq, shDEC2_eq, profIs2_iff, realizeOpt_disj,
    realize_shCntState w _ _ _ _ _ v env p hv hx]

private lemma realize_shIs3 {M : MinskyMachine} {nSE : ℕ} (w : SHWord M nSE) (v : ℕ)
    (env : ℕ → Option w.Dom) (p : Fin nSE) (hv : v < 2)
    (hx : env v = some (.inr (.inr (.inr p)))) :
    realizeOpt w.interp (shIs3 M v) env ↔ ProfIs3 (sharedProfile w) p := by
  simp only [shIs3_eq, shINC3_eq, shDEC3_eq, profIs3_iff, realizeOpt_disj,
    realize_shCntState w _ _ _ _ _ v env p hv hx]

private lemma realize_shTwoStates {M : MinskyMachine} {nSE : ℕ} (w : SHWord M nSE)
    (env : ℕ → Option w.Dom) (p : Fin nSE) (hx : env 0 = some (.inr (.inr (.inr p)))) :
    realizeOpt w.interp (shTwoStates M 0) env ↔
      ∃ q1 < M.numStates, ∃ q2 < M.numStates, q1 ≠ q2 ∧
        1 ≤ ((sharedProfile w).getS p q1).val ∧ 1 ≤ ((sharedProfile w).getS p q2).val := by
  simp only [shTwoStates_eq, realizeOpt_bigDisj, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨_, ⟨q1, hq1, rfl⟩, h1⟩
    simp only [realizeOpt_bigDisj, List.mem_map, List.mem_range] at h1
    obtain ⟨_, ⟨q2, hq2, rfl⟩, h2⟩ := h1
    split_ifs at h2 with heq
    · rw [realizeOpt_falsum] at h2; exact False.elim h2
    · rw [realizeOpt_conj, realize_shGe1S w q1 0 env p (by omega) hx,
        realize_shGe1S w q2 0 env p (by omega) hx] at h2
      exact ⟨q1, hq1, q2, hq2, heq, h2.1, h2.2⟩
  · rintro ⟨q1, hq1, q2, hq2, hne, h1, h2⟩
    refine ⟨_, ⟨q1, hq1, rfl⟩, ?_⟩
    simp only [realizeOpt_bigDisj, List.mem_map, List.mem_range]
    refine ⟨_, ⟨q2, hq2, rfl⟩, ?_⟩
    simp only [hne, ↓reduceIte, realizeOpt_conj, realize_shGe1S w q1 0 env p (by omega) hx,
      realize_shGe1S w q2 0 env p (by omega) hx]
    exact ⟨h1, h2⟩

private lemma realize_shTwoTrans {M : MinskyMachine} {nSE : ℕ} (w : SHWord M nSE)
    (env : ℕ → Option w.Dom) (p : Fin nSE) (hx : env 0 = some (.inr (.inr (.inr p)))) :
    realizeOpt w.interp (shTwoTrans M 0) env ↔
      ∃ k1 < M.trans.length, ∃ k2 < M.trans.length, k1 ≠ k2 ∧
        1 ≤ ((sharedProfile w).getS p (M.numStates + k1)).val ∧
        1 ≤ ((sharedProfile w).getS p (M.numStates + k2)).val := by
  simp only [shTwoTrans_eq, realizeOpt_bigDisj, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨_, ⟨k1, hk1, rfl⟩, h1⟩
    simp only [realizeOpt_bigDisj, List.mem_map, List.mem_range] at h1
    obtain ⟨_, ⟨k2, hk2, rfl⟩, h2⟩ := h1
    split_ifs at h2 with heq
    · rw [realizeOpt_falsum] at h2; exact False.elim h2
    · rw [realizeOpt_conj, realize_shGe1S w (M.numStates + k1) 0 env p (by omega) hx,
        realize_shGe1S w (M.numStates + k2) 0 env p (by omega) hx] at h2
      exact ⟨k1, hk1, k2, hk2, heq, h2.1, h2.2⟩
  · rintro ⟨k1, hk1, k2, hk2, hne, h1, h2⟩
    refine ⟨_, ⟨k1, hk1, rfl⟩, ?_⟩
    simp only [realizeOpt_bigDisj, List.mem_map, List.mem_range]
    refine ⟨_, ⟨k2, hk2, rfl⟩, ?_⟩
    simp only [hne, ↓reduceIte, realizeOpt_conj,
      realize_shGe1S w (M.numStates + k1) 0 env p (by omega) hx,
      realize_shGe1S w (M.numStates + k2) 0 env p (by omega) hx]
    exact ⟨h1, h2⟩

private lemma realize_shBadTrOnCtrl {M : MinskyMachine} {nSE : ℕ} (w : SHWord M nSE)
    (env : ℕ → Option w.Dom) (p : Fin nSE) (hx : env 0 = some (.inr (.inr (.inr p)))) :
    realizeOpt w.interp (shBadTrOnCtrl M 0) env ↔
      ∃ (k : ℕ) (hk : k < M.trans.length),
        1 ≤ ((sharedProfile w).getS p (M.numStates + k)).val ∧
        (¬ 1 ≤ ((sharedProfile w).getS p M.trans[k].src).val ∨
          ¬ 1 ≤ ((sharedProfile w).getE p shESt).val) := by
  simp only [shBadTrOnCtrl_eq, realizeOpt_bigDisj, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨_, ⟨k, hk, rfl⟩, h⟩
    rw [List.getElem?_eq_getElem hk] at h; dsimp only at h
    rw [realizeOpt_conj, realizeOpt_disj, realizeOpt_neg, realizeOpt_neg,
      realize_shGe1S w _ 0 env p (by omega) hx, realize_shGe1S w _ 0 env p (by omega) hx,
      realize_shGe1E w _ 0 env p (by omega) hx] at h
    exact ⟨k, hk, h⟩
  · rintro ⟨k, hk, h⟩
    refine ⟨_, ⟨k, hk, rfl⟩, ?_⟩
    rw [List.getElem?_eq_getElem hk]; dsimp only
    rw [realizeOpt_conj, realizeOpt_disj, realizeOpt_neg, realizeOpt_neg,
      realize_shGe1S w _ 0 env p (by omega) hx, realize_shGe1S w _ 0 env p (by omega) hx,
      realize_shGe1E w _ 0 env p (by omega) hx]
    exact h

private lemma r0_ge1S {M : MinskyMachine} {nSE : ℕ} (w : SHWord M nSE) (p : Fin nSE) (a : ℕ) :
    realizeOpt w.interp (shGe1S a 0)
      (Function.update (fun _ => none) 0 (some (.inr (.inr (.inr p))))) ↔
      1 ≤ ((sharedProfile w).getS p a).val :=
  realize_shGe1S w a 0 _ p (by omega) (by simp)

private lemma r0_ge2S {M : MinskyMachine} {nSE : ℕ} (w : SHWord M nSE) (p : Fin nSE) (a : ℕ) :
    realizeOpt w.interp (shGe2S a 0)
      (Function.update (fun _ => none) 0 (some (.inr (.inr (.inr p))))) ↔
      2 ≤ ((sharedProfile w).getS p a).val :=
  realize_shGe2S w a 0 _ p (by omega) (by simp)

private lemma r0_ge1E {M : MinskyMachine} {nSE : ℕ} (w : SHWord M nSE) (p : Fin nSE) (b : ℕ) :
    realizeOpt w.interp (shGe1E b 0)
      (Function.update (fun _ => none) 0 (some (.inr (.inr (.inr p))))) ↔
      1 ≤ ((sharedProfile w).getE p b).val :=
  realize_shGe1E w b 0 _ p (by omega) (by simp)

private lemma r0_ge2E {M : MinskyMachine} {nSE : ℕ} (w : SHWord M nSE) (p : Fin nSE) (b : ℕ) :
    realizeOpt w.interp (shGe2E b 0)
      (Function.update (fun _ => none) 0 (some (.inr (.inr (.inr p))))) ↔
      2 ≤ ((sharedProfile w).getE p b).val :=
  realize_shGe2E w b 0 _ p (by omega) (by simp)

private lemma r0_hasSt {M : MinskyMachine} {nSE : ℕ} (w : SHWord M nSE) (p : Fin nSE) :
    realizeOpt w.interp (shHasSt M 0)
      (Function.update (fun _ => none) 0 (some (.inr (.inr (.inr p))))) ↔
      ProfHasSt (sharedProfile w) p :=
  realize_shHasSt w 0 _ p (by omega) (by simp)

private lemma r0_hasTr {M : MinskyMachine} {nSE : ℕ} (w : SHWord M nSE) (p : Fin nSE) :
    realizeOpt w.interp (shHasTr M 0)
      (Function.update (fun _ => none) 0 (some (.inr (.inr (.inr p))))) ↔
      ProfHasTr (sharedProfile w) p :=
  realize_shHasTr w 0 _ p (by omega) (by simp)

private lemma r0_hasTrOp {M : MinskyMachine} {nSE : ℕ} (w : SHWord M nSE) (p : Fin nSE)
    (op : MinskyOp) :
    realizeOpt w.interp (shHasTrOp M op 0)
      (Function.update (fun _ => none) 0 (some (.inr (.inr (.inr p))))) ↔
      ProfHasTrOp (sharedProfile w) op p :=
  realize_shHasTrOp w op 0 _ p (by omega) (by simp)

private lemma r0_cntState {M : MinskyMachine} {nSE : ℕ} (w : SHWord M nSE) (p : Fin nSE)
    (c : Bool) (x1 y1 x2 y2 : Fin 3) :
    realizeOpt w.interp (shCntState M c x1 y1 x2 y2 0)
      (Function.update (fun _ => none) 0 (some (.inr (.inr (.inr p))))) ↔
      ProfCntState (sharedProfile w) c x1 y1 x2 y2 p :=
  realize_shCntState w c x1 y1 x2 y2 0 _ p (by omega) (by simp)

private lemma r0_is1 {M : MinskyMachine} {nSE : ℕ} (w : SHWord M nSE) (p : Fin nSE) :
    realizeOpt w.interp (shIs1 M 0)
      (Function.update (fun _ => none) 0 (some (.inr (.inr (.inr p))))) ↔
      ProfIs1 (sharedProfile w) p :=
  realize_shIs1 w 0 _ p (by omega) (by simp)

private lemma r0_is2 {M : MinskyMachine} {nSE : ℕ} (w : SHWord M nSE) (p : Fin nSE) :
    realizeOpt w.interp (shIs2 M 0)
      (Function.update (fun _ => none) 0 (some (.inr (.inr (.inr p))))) ↔
      ProfIs2 (sharedProfile w) p :=
  realize_shIs2 w 0 _ p (by omega) (by simp)

private lemma r0_is3 {M : MinskyMachine} {nSE : ℕ} (w : SHWord M nSE) (p : Fin nSE) :
    realizeOpt w.interp (shIs3 M 0)
      (Function.update (fun _ => none) 0 (some (.inr (.inr (.inr p))))) ↔
      ProfIs3 (sharedProfile w) p :=
  realize_shIs3 w 0 _ p (by omega) (by simp)

private lemma r0_twoStates {M : MinskyMachine} {nSE : ℕ} (w : SHWord M nSE) (p : Fin nSE) :
    realizeOpt w.interp (shTwoStates M 0)
      (Function.update (fun _ => none) 0 (some (.inr (.inr (.inr p))))) ↔
      ∃ q1 < M.numStates, ∃ q2 < M.numStates, q1 ≠ q2 ∧
        1 ≤ ((sharedProfile w).getS p q1).val ∧ 1 ≤ ((sharedProfile w).getS p q2).val :=
  realize_shTwoStates w _ p (by simp)

private lemma r0_twoTrans {M : MinskyMachine} {nSE : ℕ} (w : SHWord M nSE) (p : Fin nSE) :
    realizeOpt w.interp (shTwoTrans M 0)
      (Function.update (fun _ => none) 0 (some (.inr (.inr (.inr p))))) ↔
      ∃ k1 < M.trans.length, ∃ k2 < M.trans.length, k1 ≠ k2 ∧
        1 ≤ ((sharedProfile w).getS p (M.numStates + k1)).val ∧
        1 ≤ ((sharedProfile w).getS p (M.numStates + k2)).val :=
  realize_shTwoTrans w _ p (by simp)

private lemma r0_badTr {M : MinskyMachine} {nSE : ℕ} (w : SHWord M nSE) (p : Fin nSE) :
    realizeOpt w.interp (shBadTrOnCtrl M 0)
      (Function.update (fun _ => none) 0 (some (.inr (.inr (.inr p))))) ↔
      ∃ (k : ℕ) (hk : k < M.trans.length),
        1 ≤ ((sharedProfile w).getS p (M.numStates + k)).val ∧
        (¬ 1 ≤ ((sharedProfile w).getS p M.trans[k].src).val ∨
          ¬ 1 ≤ ((sharedProfile w).getE p shESt).val) :=
  realize_shBadTrOnCtrl w _ p (by simp)

private lemma r1_ge1S {M : MinskyMachine} {nSE : ℕ} (w : SHWord M nSE) (p0 p : Fin nSE) (a : ℕ) :
    realizeOpt w.interp (shGe1S a 1)
      (Function.update (Function.update (fun _ => none) 0 (some (.inr (.inr (.inr p0))))) 1
        (some (.inr (.inr (.inr p))))) ↔
      1 ≤ ((sharedProfile w).getS p a).val :=
  realize_shGe1S w a 1 _ p (by omega) (by simp)

private lemma r1_ge1E {M : MinskyMachine} {nSE : ℕ} (w : SHWord M nSE) (p0 p : Fin nSE) (b : ℕ) :
    realizeOpt w.interp (shGe1E b 1)
      (Function.update (Function.update (fun _ => none) 0 (some (.inr (.inr (.inr p0))))) 1
        (some (.inr (.inr (.inr p))))) ↔
      1 ≤ ((sharedProfile w).getE p b).val :=
  realize_shGe1E w b 1 _ p (by omega) (by simp)

private lemma r1_hasSt {M : MinskyMachine} {nSE : ℕ} (w : SHWord M nSE) (p0 p : Fin nSE) :
    realizeOpt w.interp (shHasSt M 1)
      (Function.update (Function.update (fun _ => none) 0 (some (.inr (.inr (.inr p0))))) 1
        (some (.inr (.inr (.inr p))))) ↔
      ProfHasSt (sharedProfile w) p :=
  realize_shHasSt w 1 _ p (by omega) (by simp)

private lemma r1_hasTr {M : MinskyMachine} {nSE : ℕ} (w : SHWord M nSE) (p0 p : Fin nSE) :
    realizeOpt w.interp (shHasTr M 1)
      (Function.update (Function.update (fun _ => none) 0 (some (.inr (.inr (.inr p0))))) 1
        (some (.inr (.inr (.inr p))))) ↔
      ProfHasTr (sharedProfile w) p :=
  realize_shHasTr w 1 _ p (by omega) (by simp)

private lemma realize_shEError {M : MinskyMachine} {nSE : ℕ} (w : SHWord M nSE) :
    realizeOpt w.interp (shEError M) (fun _ => none) ↔ ProfEError (sharedProfile w) := by
  simp only [shEError_eq, profEError_iff, realizeOpt_bigDisj, List.mem_cons, List.not_mem_nil,
    or_false]
  have h1 : realizeOpt w.interp (shExists fun v =>
      ((shLocalEMix M v).disj (shLocalECtrl M v)).disj
        ((shLocalECnt M false v).disj (shLocalECnt M true v))) (fun _ => none) ↔
      ∃ p, ProfLocalEErr (sharedProfile w) p := by
    refine realize_shExists w _ (ProfLocalEErr (sharedProfile w)) _ fun p => ?_
    simp only [shLocalEMix_eq, shLocalECtrl_eq, shLocalECnt_eq, shHasEnvCtrl_eq,
      shHasSysCtrl_eq, shHasEnvCnt_eq,
      shHasSysCnt_eq, profLocalEErr_iff, profHasEnvCtrl_iff, profHasSysCtrl_iff,
        profHasEnvCnt_iff, profHasSysCnt_iff,
      realizeOpt_disj, realizeOpt_conj, realizeOpt_neg, realizeOpt_bigDisj, List.mem_cons,
      List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left,
      r0_ge1S w p, r0_ge2S w p, r0_ge1E w p, r0_ge2E w p, r0_hasSt w p, r0_hasTr w p, or_assoc]
  have h2 : realizeOpt w.interp ((shExists shC8).conj (shExists (shActiveCtrl M)).neg)
      (fun _ => none) ↔
      (∃ p, ProfC8 (sharedProfile w) p) ∧ ¬ ∃ p, ProfActiveCtrl (sharedProfile w) p := by
    rw [realizeOpt_conj, realizeOpt_neg,
      realize_shExists w shC8 (ProfC8 (sharedProfile w)) _ (fun p => r0_ge1E w p shEFin),
      realize_shExists w (shActiveCtrl M) (ProfActiveCtrl (sharedProfile w)) _ fun p => by
        simp only [shActiveCtrl_eq, shHasSysCtrl_eq, profActiveCtrl_iff, profHasSysCtrl_iff,
          realizeOpt_conj,
          realizeOpt_disj, realizeOpt_neg, r0_hasSt w p, r0_hasTr w p, r0_ge1S w p, r0_ge1E w p]]
  have h3 : realizeOpt w.interp
      ((shExists fun v => (shC4 M v).conj (shHasTrIncDec M v)).conj (shExists (shMidAny M)).neg)
      (fun _ => none) ↔
      (∃ p, ProfC4 (sharedProfile w) p ∧ ProfHasTrIncDec (sharedProfile w) p) ∧
        ¬ ∃ p, ProfMidAny (sharedProfile w) p := by
    rw [realizeOpt_conj, realizeOpt_neg,
      realize_shExists w _
        (fun p => ProfC4 (sharedProfile w) p ∧ ProfHasTrIncDec (sharedProfile w) p)
        _ fun p => by
        simp only [shC4_eq, shHasTrIncDec_eq, profC4_iff, profHasTrIncDec_iff, realizeOpt_conj,
          realizeOpt_disj,
          realizeOpt_neg, r0_ge1E w p, r0_ge1S w p, r0_hasTrOp w p],
      realize_shExists w (shMidAny M) (ProfMidAny (sharedProfile w)) _
        (fun p => realize_shMidAny w 0 _ p (by omega) (by simp))]
  have h4 : realizeOpt w.interp
      ((shExists fun v => (shC3 M v).disj (shC4 M v)).conj (shExists (shIs2 M))) (fun _ => none) ↔
      (∃ p, ProfC3 (sharedProfile w) p ∨ ProfC4 (sharedProfile w) p) ∧
        ∃ p, ProfIs2 (sharedProfile w) p := by
    rw [realizeOpt_conj,
      realize_shExists w _ (fun p => ProfC3 (sharedProfile w) p ∨ ProfC4 (sharedProfile w) p)
        _ fun p => by
        simp only [shC3_eq, shC4_eq, profC3_iff, profC4_iff, realizeOpt_disj, realizeOpt_conj,
          realizeOpt_neg,
          r0_hasTr w p, r0_ge1E w p, r0_ge1S w p],
      realize_shExists w (shIs2 M) (ProfIs2 (sharedProfile w)) _
        (fun p => realize_shIs2 w 0 _ p (by omega) (by simp))]
  have h5 : realizeOpt w.interp
      ((shExists (shC6 M)).conj (shExists fun v => (shIs1 M v).disj (shIs2 M v))) (fun _ => none) ↔
      (∃ p, ProfC6 (sharedProfile w) p) ∧
        ∃ p, ProfIs1 (sharedProfile w) p ∨ ProfIs2 (sharedProfile w) p := by
    rw [realizeOpt_conj,
      realize_shExists w (shC6 M) (ProfC6 (sharedProfile w)) _ fun p => by
        simp only [shC6_eq, profC6_iff, realizeOpt_conj, realizeOpt_neg, r0_ge1E w p, r0_ge1S w p],
      realize_shExists w _ (fun p => ProfIs1 (sharedProfile w) p ∨ ProfIs2 (sharedProfile w) p)
        _ fun p => by simp only [realizeOpt_disj, r0_is1 w p, r0_is2 w p]]
  have h6 : realizeOpt w.interp
      ((shExists fun v => ((shC5 M v).disj (shC6 M v)).conj (shHasTrIncDec M v)).conj
        (shExists (shMidAny M)).neg) (fun _ => none) ↔
      (∃ p, (ProfC5 (sharedProfile w) p ∨ ProfC6 (sharedProfile w) p) ∧
        ProfHasTrIncDec (sharedProfile w) p) ∧ ¬ ∃ p, ProfMidAny (sharedProfile w) p := by
    rw [realizeOpt_conj, realizeOpt_neg,
      realize_shExists w _
        (fun p => (ProfC5 (sharedProfile w) p ∨ ProfC6 (sharedProfile w) p) ∧
          ProfHasTrIncDec (sharedProfile w) p) _ fun p => by
        simp only [shC5_eq, shC6_eq, shHasTrIncDec_eq, profC5_iff, profC6_iff,
          profHasTrIncDec_iff, realizeOpt_conj,
          realizeOpt_disj, realizeOpt_neg, r0_ge1S w p, r0_ge1E w p, r0_hasTrOp w p],
      realize_shExists w (shMidAny M) (ProfMidAny (sharedProfile w)) _
        (fun p => realize_shMidAny w 0 _ p (by omega) (by simp))]
  simp only [exists_eq_or_imp, exists_eq_left, h1, h2, h3, h4, h5, h6]

private lemma realize_shSError {M : MinskyMachine} {nSE : ℕ} (w : SHWord M nSE) :
    realizeOpt w.interp (shSError M) (fun _ => none) ↔ ProfSError (sharedProfile w) := by
  simp only [shSError_eq, profSError_iff, realizeOpt_bigDisj, List.mem_cons, List.not_mem_nil,
    or_false]
  have h1 : realizeOpt w.interp (shExists fun v =>
      ((shLocalSMix M v).disj (shLocalSCtrl M v)).disj
        ((shLocalSCnt M false v).disj (shLocalSCnt M true v))) (fun _ => none) ↔
      ∃ p, ProfLocalSErr (sharedProfile w) p := by
    refine realize_shExists w _ (ProfLocalSErr (sharedProfile w)) _ fun p => ?_
    simp only [shLocalSMix_eq, shLocalSCtrl_eq, shLocalSCnt_eq, shHasSysCtrl_eq,
      shHasSysCnt_eq, profLocalSErr_iff,
      profHasSysCtrl_iff, profHasSysCnt_iff, realizeOpt_disj, realizeOpt_conj, realizeOpt_neg,
      realizeOpt_bigDisj, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
      exists_eq_left, r0_twoStates w p, r0_twoTrans w p, r0_badTr w p,
      r0_ge1S w p, r0_ge2S w p, r0_ge1E w p, r0_ge2E w p, r0_hasSt w p, r0_hasTr w p, or_assoc]
  have h2 : realizeOpt w.interp (shAtMostOne (shActiveNonC7 M)).neg (fun _ => none) ↔
      ¬ ∀ p1 p2, ProfActiveNonC7 (sharedProfile w) p1 → ProfActiveNonC7 (sharedProfile w) p2 →
        p1 = p2 := by
    rw [realizeOpt_neg,
      realize_shAtMostOne w (shActiveNonC7 M) (ProfActiveNonC7 (sharedProfile w)) _
      (fun p => by
        simp only [shActiveNonC7_eq, shHasSysCtrl_eq, profActiveNonC7_iff, profHasSysCtrl_iff,
          realizeOpt_conj,
          realizeOpt_disj, realizeOpt_neg, r0_hasSt w p, r0_hasTr w p, r0_ge1S w p])
      (fun p0 p => by
        simp only [shActiveNonC7_eq, shHasSysCtrl_eq, profActiveNonC7_iff, profHasSysCtrl_iff,
          realizeOpt_conj,
          realizeOpt_disj, realizeOpt_neg, r1_hasSt w p0 p, r1_hasTr w p0 p, r1_ge1S w p0 p])]
  have h3 : realizeOpt w.interp (shAtMostOne (shC7 M)).neg (fun _ => none) ↔
      ¬ ∀ p1 p2, ProfC7 (sharedProfile w) p1 → ProfC7 (sharedProfile w) p2 → p1 = p2 := by
    rw [realizeOpt_neg, realize_shAtMostOne w (shC7 M) (ProfC7 (sharedProfile w)) _
      (fun p => by
        simp only [shC7_eq, profC7_iff, realizeOpt_conj, realizeOpt_neg, r0_ge1S w p, r0_ge1E w p])
      (fun p0 p => by
        simp only [shC7_eq, profC7_iff, realizeOpt_conj, realizeOpt_neg,
          r1_ge1S w p0 p, r1_ge1E w p0 p])]
  have hC7ex : realizeOpt w.interp (shExists (shC7 M)) (fun _ => none) ↔
      ∃ p, ProfC7 (sharedProfile w) p :=
    realize_shExists w (shC7 M) (ProfC7 (sharedProfile w)) _ fun p => by
      simp only [shC7_eq, profC7_iff, realizeOpt_conj, realizeOpt_neg, r0_ge1S w p, r0_ge1E w p]
  have hC12ex : realizeOpt w.interp (shExists (shC12 M)) (fun _ => none) ↔
      ∃ p, ProfC12 (sharedProfile w) p :=
    realize_shExists w (shC12 M) (ProfC12 (sharedProfile w)) _ fun p => by
      simp only [shC12_eq, profC12_iff, realizeOpt_conj, realizeOpt_neg, r0_hasSt w p, r0_hasTr w p]
  have hC36ex : realizeOpt w.interp (shExists (shC36 M)) (fun _ => none) ↔
      ∃ p, ProfC36 (sharedProfile w) p :=
    realize_shExists w (shC36 M) (ProfC36 (sharedProfile w)) _ fun p => by
      simp only [shC36_eq, profC36_iff, realizeOpt_conj, realizeOpt_neg, r0_hasTr w p, r0_ge1S w p]
  have hC37ex : realizeOpt w.interp (shExists (shC37 M)) (fun _ => none) ↔
      ∃ p, ProfC37 (sharedProfile w) p :=
    realize_shExists w (shC37 M) (ProfC37 (sharedProfile w)) _ fun p => by
      simp only [shC37_eq, profC37_iff, realizeOpt_conj, realizeOpt_neg, r0_hasTr w p, r0_ge1E w p]
  have hMidex : realizeOpt w.interp (shExists (shMidAny M)) (fun _ => none) ↔
      ∃ p, ProfMidAny (sharedProfile w) p :=
    realize_shExists w (shMidAny M) (ProfMidAny (sharedProfile w)) _
      (fun p => realize_shMidAny w 0 _ p (by omega) (by simp))
  have h6 : realizeOpt w.interp (shBadHandover M) (fun _ => none) ↔
      ∃ (k : ℕ) (hk : k < M.trans.length),
        (∃ p, ProfC7 (sharedProfile w) p ∧
          1 ≤ ((sharedProfile w).getS p (M.numStates + k)).val) ∧
        (∃ p, ProfC12 (sharedProfile w) p ∧
          ¬ 1 ≤ ((sharedProfile w).getS p M.trans[k].dst).val) := by
    simp only [shBadHandover_eq, realizeOpt_bigDisj, List.mem_map, List.mem_range]
    constructor
    · rintro ⟨_, ⟨k, hk, rfl⟩, h⟩
      rw [List.getElem?_eq_getElem hk] at h; dsimp only at h
      rw [realizeOpt_conj,
        realize_shExists w _ (fun p => ProfC7 (sharedProfile w) p ∧
          1 ≤ ((sharedProfile w).getS p (M.numStates + k)).val) _ fun p => by
          simp only [shC7_eq, profC7_iff, realizeOpt_conj, realizeOpt_neg, r0_ge1S w p,
            r0_ge1E w p],
        realize_shExists w _ (fun p => ProfC12 (sharedProfile w) p ∧
          ¬ 1 ≤ ((sharedProfile w).getS p M.trans[k].dst).val) _ fun p => by
          simp only [shC12_eq, profC12_iff, realizeOpt_conj, realizeOpt_neg,
            r0_hasSt w p, r0_hasTr w p, r0_ge1S w p]] at h
      exact ⟨k, hk, h⟩
    · rintro ⟨k, hk, h⟩
      refine ⟨_, ⟨k, hk, rfl⟩, ?_⟩
      rw [List.getElem?_eq_getElem hk]; dsimp only
      rw [realizeOpt_conj,
        realize_shExists w _ (fun p => ProfC7 (sharedProfile w) p ∧
          1 ≤ ((sharedProfile w).getS p (M.numStates + k)).val) _ fun p => by
          simp only [shC7_eq, profC7_iff, realizeOpt_conj, realizeOpt_neg, r0_ge1S w p,
            r0_ge1E w p],
        realize_shExists w _ (fun p => ProfC12 (sharedProfile w) p ∧
          ¬ 1 ≤ ((sharedProfile w).getS p M.trans[k].dst).val) _ fun p => by
          simp only [shC12_eq, profC12_iff, realizeOpt_conj, realizeOpt_neg,
            r0_hasSt w p, r0_hasTr w p, r0_ge1S w p]]
      exact h
  have h7 : realizeOpt w.interp
      ((((shExists shC8).neg).conj (shExists (shC7 M)).neg).conj
        (shExists fun v => (shC12 M v).conj (shGe1S M.initState v).neg)) (fun _ => none) ↔
      ((¬ ∃ p, ProfC8 (sharedProfile w) p) ∧ ¬ ∃ p, ProfC7 (sharedProfile w) p) ∧
        ∃ p, ProfC12 (sharedProfile w) p ∧ ¬ 1 ≤ ((sharedProfile w).getS p M.initState).val := by
    rw [realizeOpt_conj, realizeOpt_conj, realizeOpt_neg, realizeOpt_neg, hC7ex,
      realize_shExists w shC8 (ProfC8 (sharedProfile w)) _ (fun p => r0_ge1E w p shEFin),
      realize_shExists w _ (fun p => ProfC12 (sharedProfile w) p ∧
        ¬ 1 ≤ ((sharedProfile w).getS p M.initState).val) _ fun p => by
        simp only [shC12_eq, profC12_iff, realizeOpt_conj, realizeOpt_neg,
          r0_hasSt w p, r0_hasTr w p, r0_ge1S w p]]
  have h8 : realizeOpt w.interp (shAtMostOne (shMidAny M)).neg (fun _ => none) ↔
      ¬ ∀ p1 p2, ProfMidAny (sharedProfile w) p1 → ProfMidAny (sharedProfile w) p2 → p1 = p2 := by
    rw [realizeOpt_neg, realize_shAtMostOne w (shMidAny M) (ProfMidAny (sharedProfile w)) _
      (fun p => realize_shMidAny w 0 _ p (by omega) (by simp))
      (fun _ p => realize_shMidAny w 1 _ p (by omega) (by simp))]
  have h10 : realizeOpt w.interp (shBadMidOp M) (fun _ => none) ↔
      (((∃ p, ProfC37 (sharedProfile w) p ∧ ProfHasTrOp (sharedProfile w) (.zero false) p) ∧
          ((∃ p, ProfMidAny (sharedProfile w) p) ∨ ∃ p, ProfONE (sharedProfile w) false p)) ∨
       ((∃ p, ProfC37 (sharedProfile w) p ∧ ProfHasTrOp (sharedProfile w) (.zero true) p) ∧
          ((∃ p, ProfMidAny (sharedProfile w) p) ∨ ∃ p, ProfONE (sharedProfile w) true p)) ∨
       ((∃ p, ProfC37 (sharedProfile w) p ∧ ProfHasTrOp (sharedProfile w) (.inc false) p) ∧
          ∃ p, ProfMidInc (sharedProfile w) true p ∨ ProfMidDec (sharedProfile w) false p ∨
            ProfMidDec (sharedProfile w) true p) ∨
       ((∃ p, ProfC37 (sharedProfile w) p ∧ ProfHasTrOp (sharedProfile w) (.inc true) p) ∧
          ∃ p, ProfMidInc (sharedProfile w) false p ∨ ProfMidDec (sharedProfile w) false p ∨
            ProfMidDec (sharedProfile w) true p) ∨
       ((∃ p, ProfC37 (sharedProfile w) p ∧ ProfHasTrOp (sharedProfile w) (.dec false) p) ∧
          ∃ p, ProfMidDec (sharedProfile w) true p ∨ ProfMidInc (sharedProfile w) false p ∨
            ProfMidInc (sharedProfile w) true p) ∨
       ((∃ p, ProfC37 (sharedProfile w) p ∧ ProfHasTrOp (sharedProfile w) (.dec true) p) ∧
          ∃ p, ProfMidDec (sharedProfile w) false p ∨ ProfMidInc (sharedProfile w) false p ∨
            ProfMidInc (sharedProfile w) true p)) := by
    have hC37op : ∀ op, realizeOpt w.interp
        (shExists fun v => (shC37 M v).conj (shHasTrOp M op v)) (fun _ => none) ↔
        ∃ p, ProfC37 (sharedProfile w) p ∧ ProfHasTrOp (sharedProfile w) op p := fun op =>
      realize_shExists w _
        (fun p => ProfC37 (sharedProfile w) p ∧ ProfHasTrOp (sharedProfile w) op p)
        _ fun p => by
        simp only [shC37_eq, profC37_iff, realizeOpt_conj, realizeOpt_neg,
          r0_hasTr w p, r0_ge1E w p, r0_hasTrOp w p]
    have hONEex : ∀ c, realizeOpt w.interp (shExists (shONE M c)) (fun _ => none) ↔
        ∃ p, ProfONE (sharedProfile w) c p := fun c =>
      realize_shExists w (shONE M c) (ProfONE (sharedProfile w) c) _
        (fun p => r0_cntState w p c 1 1 1 1)
    have hMIp : ∀ c p, realizeOpt w.interp (shMidInc M c 0)
        (Function.update (fun _ => none) 0 (some (.inr (.inr (.inr p))))) ↔
        ProfMidInc (sharedProfile w) c p := fun c p => by
      simp only [shMidInc_eq, shINC1_eq, shINC2_eq, shINC3_eq, profMidInc_iff, realizeOpt_disj,
        r0_cntState w p, or_assoc]
    have hMDp : ∀ c p, realizeOpt w.interp (shMidDec M c 0)
        (Function.update (fun _ => none) 0 (some (.inr (.inr (.inr p))))) ↔
        ProfMidDec (sharedProfile w) c p := fun c p => by
      simp only [shMidDec_eq, shDEC1_eq, shDEC2_eq, shDEC3_eq, profMidDec_iff, realizeOpt_disj,
        r0_cntState w p, or_assoc]
    have hB1 : realizeOpt w.interp
        (shExists fun v =>
          (shMidInc M true v).disj ((shMidDec M false v).disj (shMidDec M true v)))
        (fun _ => none) ↔
        ∃ p, ProfMidInc (sharedProfile w) true p ∨ ProfMidDec (sharedProfile w) false p ∨
          ProfMidDec (sharedProfile w) true p :=
      realize_shExists w _ _ _ fun p => by simp only [realizeOpt_disj, hMIp, hMDp]
    have hB2 : realizeOpt w.interp
        (shExists fun v =>
          (shMidInc M false v).disj ((shMidDec M false v).disj (shMidDec M true v)))
        (fun _ => none) ↔
        ∃ p, ProfMidInc (sharedProfile w) false p ∨ ProfMidDec (sharedProfile w) false p ∨
          ProfMidDec (sharedProfile w) true p :=
      realize_shExists w _ _ _ fun p => by simp only [realizeOpt_disj, hMIp, hMDp]
    have hB3 : realizeOpt w.interp
        (shExists fun v =>
          (shMidDec M true v).disj ((shMidInc M false v).disj (shMidInc M true v)))
        (fun _ => none) ↔
        ∃ p, ProfMidDec (sharedProfile w) true p ∨ ProfMidInc (sharedProfile w) false p ∨
          ProfMidInc (sharedProfile w) true p :=
      realize_shExists w _ _ _ fun p => by simp only [realizeOpt_disj, hMIp, hMDp]
    have hB4 : realizeOpt w.interp
        (shExists fun v =>
          (shMidDec M false v).disj ((shMidInc M false v).disj (shMidInc M true v)))
        (fun _ => none) ↔
        ∃ p, ProfMidDec (sharedProfile w) false p ∨ ProfMidInc (sharedProfile w) false p ∨
          ProfMidInc (sharedProfile w) true p :=
      realize_shExists w _ _ _ fun p => by simp only [realizeOpt_disj, hMIp, hMDp]
    simp only [shBadMidOp_eq, realizeOpt_bigDisj, List.mem_cons, List.not_mem_nil, or_false,
      exists_eq_or_imp, exists_eq_left, realizeOpt_conj, realizeOpt_disj,
      hC37op, hMidex, hONEex, hB1, hB2, hB3, hB4]
  have hActex : realizeOpt w.interp (shExists (shActiveCtrl M)) (fun _ => none) ↔
      ∃ p, ProfActiveCtrl (sharedProfile w) p :=
    realize_shExists w (shActiveCtrl M) (ProfActiveCtrl (sharedProfile w)) _ fun p => by
      simp only [shActiveCtrl_eq, shHasSysCtrl_eq, profActiveCtrl_iff, profHasSysCtrl_iff,
        realizeOpt_conj,
        realizeOpt_disj, realizeOpt_neg, r0_hasSt w p, r0_hasTr w p, r0_ge1S w p, r0_ge1E w p]
  have hC8ex : realizeOpt w.interp (shExists shC8) (fun _ => none) ↔
      ∃ p, ProfC8 (sharedProfile w) p :=
    realize_shExists w shC8 (ProfC8 (sharedProfile w)) _ (fun p => r0_ge1E w p shEFin)
  have h11 : realizeOpt w.interp
      ((shExists (shC7 M)).conj (shExists fun v => (shIs1 M v).disj (shIs2 M v))) (fun _ => none) ↔
      (∃ p, ProfC7 (sharedProfile w) p) ∧
        ∃ p, ProfIs1 (sharedProfile w) p ∨ ProfIs2 (sharedProfile w) p := by
    rw [realizeOpt_conj, hC7ex,
      realize_shExists w _ (fun p => ProfIs1 (sharedProfile w) p ∨ ProfIs2 (sharedProfile w) p)
        _ fun p => by simp only [realizeOpt_disj, r0_is1 w p, r0_is2 w p]]
  simp only [exists_eq_or_imp, exists_eq_left, realizeOpt_conj, realizeOpt_disj, realizeOpt_neg,
    h1, h2, h3, hC7ex, hC12ex, hC36ex, hC37ex, hMidex, hActex, hC8ex, h6, h7, h8, h10, h11]

private lemma realize_shETurn {M : MinskyMachine} {nSE : ℕ} (w : SHWord M nSE) :
    realizeOpt w.interp (shETurn M) (fun _ => none) ↔ ProfETurn (sharedProfile w) := by
  simp only [shETurn_eq, profETurn_iff, realizeOpt_bigDisj, List.mem_cons, List.not_mem_nil,
    or_false,
    exists_eq_or_imp, exists_eq_left, realizeOpt_conj, realizeOpt_disj]
  have hC1 : realizeOpt w.interp (shExists (shC1 M)) (fun _ => none) ↔
      ∃ p, ProfC1 (sharedProfile w) p :=
    realize_shExists w (shC1 M) (ProfC1 (sharedProfile w)) _ fun p => by
      simp only [shC1_eq, profC1_iff, realizeOpt_conj, realizeOpt_neg, r0_hasSt w p, r0_ge1E w p]
  have hC2 : realizeOpt w.interp (shExists (shC2 M)) (fun _ => none) ↔
      ∃ p, ProfC2 (sharedProfile w) p :=
    realize_shExists w (shC2 M) (ProfC2 (sharedProfile w)) _ fun p => by
      simp only [shC2_eq, profC2_iff, realizeOpt_conj, realizeOpt_neg,
        r0_hasSt w p, r0_ge1E w p, r0_hasTr w p]
  have hC5 : realizeOpt w.interp (shExists (shC5 M)) (fun _ => none) ↔
      ∃ p, ProfC5 (sharedProfile w) p :=
    realize_shExists w (shC5 M) (ProfC5 (sharedProfile w)) _ fun p => by
      simp only [shC5_eq, profC5_iff, realizeOpt_conj, realizeOpt_neg, r0_ge1S w p, r0_ge1E w p]
  have hC7 : realizeOpt w.interp (shExists (shC7 M)) (fun _ => none) ↔
      ∃ p, ProfC7 (sharedProfile w) p :=
    realize_shExists w (shC7 M) (ProfC7 (sharedProfile w)) _ fun p => by
      simp only [shC7_eq, profC7_iff, realizeOpt_conj, realizeOpt_neg, r0_ge1S w p, r0_ge1E w p]
  have hC3Z : realizeOpt w.interp (shExists fun v => (shC3 M v).conj (shHasTrZero M v))
      (fun _ => none) ↔ ∃ p, ProfC3 (sharedProfile w) p ∧ ProfHasTrZero (sharedProfile w) p :=
    realize_shExists w _ (fun p => ProfC3 (sharedProfile w) p ∧ ProfHasTrZero (sharedProfile w) p)
      _ fun p => by
      simp only [shC3_eq, shHasTrZero_eq, profC3_iff, profHasTrZero_iff, realizeOpt_conj,
        realizeOpt_disj,
        realizeOpt_neg, r0_hasTr w p, r0_ge1E w p, r0_hasTrOp w p]
  have hC3ID : realizeOpt w.interp (shExists fun v => (shC3 M v).conj (shHasTrIncDec M v))
      (fun _ => none) ↔ ∃ p, ProfC3 (sharedProfile w) p ∧ ProfHasTrIncDec (sharedProfile w) p :=
    realize_shExists w _ (fun p => ProfC3 (sharedProfile w) p ∧ ProfHasTrIncDec (sharedProfile w) p)
      _ fun p => by
      simp only [shC3_eq, shHasTrIncDec_eq, profC3_iff, profHasTrIncDec_iff, realizeOpt_conj,
        realizeOpt_disj,
        realizeOpt_neg, r0_hasTr w p, r0_ge1E w p, r0_hasTrOp w p]
  have hC5Z : realizeOpt w.interp (shExists fun v => (shC5 M v).conj (shHasTrZero M v))
      (fun _ => none) ↔ ∃ p, ProfC5 (sharedProfile w) p ∧ ProfHasTrZero (sharedProfile w) p :=
    realize_shExists w _ (fun p => ProfC5 (sharedProfile w) p ∧ ProfHasTrZero (sharedProfile w) p)
      _ fun p => by
      simp only [shC5_eq, shHasTrZero_eq, profC5_iff, profHasTrZero_iff, realizeOpt_conj,
        realizeOpt_disj,
        realizeOpt_neg, r0_ge1S w p, r0_ge1E w p, r0_hasTrOp w p]
  have hI1 : realizeOpt w.interp (shExists (shIs1 M)) (fun _ => none) ↔
      ∃ p, ProfIs1 (sharedProfile w) p :=
    realize_shExists w (shIs1 M) (ProfIs1 (sharedProfile w)) _
      (fun p => realize_shIs1 w 0 _ p (by omega) (by simp))
  have hI3 : realizeOpt w.interp (shExists (shIs3 M)) (fun _ => none) ↔
      ∃ p, ProfIs3 (sharedProfile w) p :=
    realize_shExists w (shIs3 M) (ProfIs3 (sharedProfile w)) _
      (fun p => realize_shIs3 w 0 _ p (by omega) (by simp))
  have hI13 : realizeOpt w.interp (shExists fun v => (shIs1 M v).disj (shIs3 M v))
      (fun _ => none) ↔ ∃ p, ProfIs1 (sharedProfile w) p ∨ ProfIs3 (sharedProfile w) p :=
    realize_shExists w _ (fun p => ProfIs1 (sharedProfile w) p ∨ ProfIs3 (sharedProfile w) p)
      _ fun p => by simp only [realizeOpt_disj, r0_is1 w p, r0_is3 w p]
  simp only [hC1, hC2, hC5, hC7, hC3Z, hC3ID, hC5Z, hI1, hI3, hI13]

private lemma realize_shHalted {M : MinskyMachine} {nSE : ℕ} (w : SHWord M nSE) :
    realizeOpt w.interp (shHalted M) (fun _ => none) ↔ ProfHalted (sharedProfile w) :=
  realize_shExists w _
    (fun p => ProfC2 (sharedProfile w) p ∧ 1 ≤ ((sharedProfile w).getS p M.haltState).val)
    _ fun p => by
    simp only [shC2_eq, profC2_iff, realizeOpt_conj, realizeOpt_neg,
      r0_hasSt w p, r0_ge1E w p, r0_hasTr w p, r0_ge1S w p]

/-- Exact profile equivalence for `phiShared M`: a shared data word `w` models `phiShared M` iff
`0 < nSE` and its 2-capped profile satisfies `ProfWin (sharedProfile w)`. -/
theorem realize_phiShared_iff {M : MinskyMachine} {nSE : ℕ} (w : SHWord M nSE) :
    w.Models (phiShared M) ↔ 0 < nSE ∧ ProfWin (sharedProfile w) := by
  rw [DataWord.models_iff, phiShared_eq, realizeOpt_conj, realizeOpt_conj, realizeOpt_neg,
    realizeOpt_disj, realizeOpt_disj, profWin_iff]
  have hproc : realizeOpt w.interp (RawFormula.ex 0 (fProcSE 0)) (fun _ => none) ↔ 0 < nSE := by
    simpa [DataWord.models_iff] using realize_hasSharedProc_gen w
  rw [hproc, realize_shSError, realize_shEError, realize_shETurn, realize_shHalted]

/-! ### Profile monotonicity and finite stabilization -/

/-- Monotonicity of 2-capped counts along prefixes of any word `w`. -/
theorem sharedProfile_takePrefix_le {M : MinskyMachine} {nSE : ℕ} (w : SHWord M nSE) (m : ℕ) :
    (∀ p a, ((sharedProfile (.fin (w.takePrefix m))).cntS p a).val ≤
        ((sharedProfile w).cntS p a).val) ∧
    (∀ p b, ((sharedProfile (.fin (w.takePrefix m))).cntE p b).val ≤
        ((sharedProfile w).cntE p b).val) := by
  have hlift : ∀ (i : Fin (w.takePrefix m).length),
      ∃ j : w.Pos, DataWord.posIdx j = i.val ∧ w.eventAt j = (w.takePrefix m)[i.val] := by
    intro i
    cases w with
    | fin l =>
      have hilt : i.val < l.length := by
        have := i.isLt; simp only [DataWord.takePrefix_fin, List.length_take] at this; omega
      refine ⟨⟨i.val, hilt⟩, DataWord.posIdx_fin l ⟨i.val, hilt⟩, ?_⟩
      simp [DataWord.takePrefix_fin]
    | inf f =>
      have him : i.val < m := by
        have := i.isLt
        simp only [DataWord.takePrefix_inf, List.length_map, List.length_range] at this
        exact this
      refine ⟨(i.val : ℕ), DataWord.posIdx_inf f i.val, ?_⟩
      simp [DataWord.takePrefix_inf]
  constructor
  · intro p a
    have h1 : 1 ≤ ((sharedProfile (.fin (w.takePrefix m))).cntS p a).val →
        1 ≤ ((sharedProfile w).cntS p a).val := by
      rw [sharedProfile_cntS_ge1, sharedProfile_cntS_ge1]
      rintro ⟨i, hi⟩
      dsimp only [DataWord.pos_fin] at i; rw [DataWord.eventAt_fin] at hi
      obtain ⟨j, _, hj⟩ := hlift i
      exact ⟨j, by rw [hj]; exact hi⟩
    have h2 : 2 ≤ ((sharedProfile (.fin (w.takePrefix m))).cntS p a).val →
        2 ≤ ((sharedProfile w).cntS p a).val := by
      rw [sharedProfile_cntS_ge2, sharedProfile_cntS_ge2]
      rintro ⟨i1, i2, hne, hi1, hi2⟩
      dsimp only [DataWord.pos_fin] at i1 i2; rw [DataWord.eventAt_fin] at hi1 hi2
      obtain ⟨j1, hj1idx, hj1⟩ := hlift i1
      obtain ⟨j2, hj2idx, hj2⟩ := hlift i2
      refine ⟨j1, j2, fun heq => hne (Fin.ext (by rw [← hj1idx, ← hj2idx, heq])),
        by rw [hj1]; exact hi1, by rw [hj2]; exact hi2⟩
    have hlt := ((sharedProfile (.fin (w.takePrefix m))).cntS p a).isLt
    omega
  · intro p b
    have h1 : 1 ≤ ((sharedProfile (.fin (w.takePrefix m))).cntE p b).val →
        1 ≤ ((sharedProfile w).cntE p b).val := by
      rw [sharedProfile_cntE_ge1, sharedProfile_cntE_ge1]
      rintro ⟨i, hi⟩
      dsimp only [DataWord.pos_fin] at i; rw [DataWord.eventAt_fin] at hi
      obtain ⟨j, _, hj⟩ := hlift i
      exact ⟨j, by rw [hj]; exact hi⟩
    have h2 : 2 ≤ ((sharedProfile (.fin (w.takePrefix m))).cntE p b).val →
        2 ≤ ((sharedProfile w).cntE p b).val := by
      rw [sharedProfile_cntE_ge2, sharedProfile_cntE_ge2]
      rintro ⟨i1, i2, hne, hi1, hi2⟩
      dsimp only [DataWord.pos_fin] at i1 i2; rw [DataWord.eventAt_fin] at hi1 hi2
      obtain ⟨j1, hj1idx, hj1⟩ := hlift i1
      obtain ⟨j2, hj2idx, hj2⟩ := hlift i2
      refine ⟨j1, j2, fun heq => hne (Fin.ext (by rw [← hj1idx, ← hj2idx, heq])),
        by rw [hj1]; exact hi1, by rw [hj2]; exact hi2⟩
    have hlt := ((sharedProfile (.fin (w.takePrefix m))).cntE p b).isLt
    omega

/-- Every finite or infinite shared data word `w` attains its full 2-capped profile on some finite
prefix `w.takePrefix N` (and on all longer prefixes `m ≥ N`). -/
theorem sharedProfile_stabilizes {M : MinskyMachine} {nSE : ℕ} (w : SHWord M nSE) :
    ∃ N : ℕ, ∀ m ≥ N, sharedProfile (.fin (w.takePrefix m)) = sharedProfile w := by
  classical
  cases w with
  | fin l =>
    refine ⟨l.length, fun m hm => ?_⟩
    rw [DataWord.takePrefix_fin, List.take_of_length_le hm]
  | inf f =>
    -- Collect witnesses for each `(p, a)` and `(p, b)` attaining count `≥ 1` or `≥ 2`.
    let wS : Fin nSE × Fin (shAS M) → ℕ := fun pa =>
      if h2 : ∃ i j : ℕ, i ≠ j ∧ f i = .inl (pa.2, .inr pa.1) ∧ f j = .inl (pa.2, .inr pa.1) then
        max (Classical.choose h2) (Classical.choose (Classical.choose_spec h2)) + 1
      else if h1 : ∃ i : ℕ, f i = .inl (pa.2, .inr pa.1) then
        Classical.choose h1 + 1
      else 0
    let wE : Fin nSE × Fin 8 → ℕ := fun pb =>
      if h2 : ∃ i j : ℕ, i ≠ j ∧ f i = .inr (pb.2, .inr pb.1) ∧ f j = .inr (pb.2, .inr pb.1) then
        max (Classical.choose h2) (Classical.choose (Classical.choose_spec h2)) + 1
      else if h1 : ∃ i : ℕ, f i = .inr (pb.2, .inr pb.1) then
        Classical.choose h1 + 1
      else 0
    let N := max (Finset.univ.sup wS) (Finset.univ.sup wE)
    refine ⟨N, fun m hm => ?_⟩
    have hle := sharedProfile_takePrefix_le (.inf f) m
    ext p a
    · apply le_antisymm (hle.1 p a)
      have hpa : wS (p, a) ≤ m := le_trans (le_trans (Finset.le_sup (Finset.mem_univ (p, a)))
        (le_max_left _ _)) hm
      have hge1 : 1 ≤ ((sharedProfile (.inf f)).cntS p a).val →
          1 ≤ ((sharedProfile (.fin ((DataWord.inf f).takePrefix m))).cntS p a).val := by
        rw [sharedProfile_cntS_ge1, sharedProfile_cntS_ge1]
        intro h1
        dsimp only [wS] at hpa
        split_ifs at hpa with h2 h1'
        · let i := Classical.choose h2
          have hi : f i = .inl (a, .inr p) := (Classical.choose_spec (Classical.choose_spec h2)).2.1
          have him : i < m := by omega
          refine ⟨⟨i, by simp [DataWord.takePrefix_inf, him]⟩, ?_⟩
          simp [DataWord.takePrefix_inf, hi]
        · let i := Classical.choose h1'
          have hi : f i = .inl (a, .inr p) := Classical.choose_spec h1'
          have him : i < m := by omega
          refine ⟨⟨i, by simp [DataWord.takePrefix_inf, him]⟩, ?_⟩
          simp [DataWord.takePrefix_inf, hi]
        · exact False.elim (h1' (by simpa [DataWord.eventAt_inf] using h1))
      have hge2 : 2 ≤ ((sharedProfile (.inf f)).cntS p a).val →
          2 ≤ ((sharedProfile (.fin ((DataWord.inf f).takePrefix m))).cntS p a).val := by
        rw [sharedProfile_cntS_ge2, sharedProfile_cntS_ge2]
        intro h2
        have h2f : ∃ i j : ℕ, i ≠ j ∧ f i = .inl (a, .inr p) ∧ f j = .inl (a, .inr p) := by
          simpa [DataWord.eventAt_inf] using h2
        dsimp only [wS] at hpa
        simp only [h2f, ↓reduceDIte] at hpa
        let i := Classical.choose h2f
        let j := Classical.choose (Classical.choose_spec h2f)
        obtain ⟨hne, hi, hj⟩ := Classical.choose_spec (Classical.choose_spec h2f)
        have him : i < m := by omega
        have hjm : j < m := by omega
        refine ⟨⟨i, by simp [DataWord.takePrefix_inf, him]⟩,
          ⟨j, by simp [DataWord.takePrefix_inf, hjm]⟩,
          fun heq => hne (congrArg Fin.val heq),
          by simp only [DataWord.eventAt_fin, DataWord.takePrefix_inf,
            List.getElem_map, List.getElem_range]; exact hi,
          by simp only [DataWord.eventAt_fin, DataWord.takePrefix_inf,
            List.getElem_map, List.getElem_range]; exact hj⟩
      have hlt := ((sharedProfile (.inf f)).cntS p a).isLt
      omega
    · apply le_antisymm (hle.2 p a)
      have hpb : wE (p, a) ≤ m := le_trans (le_trans (Finset.le_sup (Finset.mem_univ (p, a)))
        (le_max_right _ _)) hm
      have hge1 : 1 ≤ ((sharedProfile (.inf f)).cntE p a).val →
          1 ≤ ((sharedProfile (.fin ((DataWord.inf f).takePrefix m))).cntE p a).val := by
        rw [sharedProfile_cntE_ge1, sharedProfile_cntE_ge1]
        intro h1
        dsimp only [wE] at hpb
        split_ifs at hpb with h2 h1'
        · let i := Classical.choose h2
          have hi : f i = .inr (a, .inr p) := (Classical.choose_spec (Classical.choose_spec h2)).2.1
          have him : i < m := by omega
          refine ⟨⟨i, by simp [DataWord.takePrefix_inf, him]⟩, ?_⟩
          simp [DataWord.takePrefix_inf, hi]
        · let i := Classical.choose h1'
          have hi : f i = .inr (a, .inr p) := Classical.choose_spec h1'
          have him : i < m := by omega
          refine ⟨⟨i, by simp [DataWord.takePrefix_inf, him]⟩, ?_⟩
          simp [DataWord.takePrefix_inf, hi]
        · exact False.elim (h1' (by simpa [DataWord.eventAt_inf] using h1))
      have hge2 : 2 ≤ ((sharedProfile (.inf f)).cntE p a).val →
          2 ≤ ((sharedProfile (.fin ((DataWord.inf f).takePrefix m))).cntE p a).val := by
        rw [sharedProfile_cntE_ge2, sharedProfile_cntE_ge2]
        intro h2
        have h2f : ∃ i j : ℕ, i ≠ j ∧ f i = .inr (a, .inr p) ∧ f j = .inr (a, .inr p) := by
          simpa [DataWord.eventAt_inf] using h2
        dsimp only [wE] at hpb
        simp only [h2f, ↓reduceDIte] at hpb
        let i := Classical.choose h2f
        let j := Classical.choose (Classical.choose_spec h2f)
        obtain ⟨hne, hi, hj⟩ := Classical.choose_spec (Classical.choose_spec h2f)
        have him : i < m := by omega
        have hjm : j < m := by omega
        refine ⟨⟨i, by simp [DataWord.takePrefix_inf, him]⟩,
          ⟨j, by simp [DataWord.takePrefix_inf, hjm]⟩,
          fun heq => hne (congrArg Fin.val heq),
          by simp only [DataWord.eventAt_fin, DataWord.takePrefix_inf,
            List.getElem_map, List.getElem_range]; exact hi,
          by simp only [DataWord.eventAt_fin, DataWord.takePrefix_inf,
            List.getElem_map, List.getElem_range]; exact hj⟩
      have hlt := ((sharedProfile (.inf f)).cntE p a).isLt
      omega

end Papers.arxiv_2307_04499
