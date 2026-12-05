module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giacomo Molinari, "A global accuracy
   characterisation of trust", arXiv:2304.11166 (v1), https://arxiv.org/abs/2304.11166. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_11166.Defs
public import Papers.arxiv_2304_11166.LocalAccuracy

import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Section 2 Errata Counterexamples for Global Accuracy Characterisation of Trust

This module constructs compiling finite-world counterexamples establishing three discrepancies in
Section 2 of `globalAccTrust.tex` (`arXiv:2304.11166v1`):

1. **Typographical RHS in local strict propriety (`globalAccTrust.tex:199`)**: Under the literal
   formula `p(I_X(p, ·)) ≤ q(I_X(q, ·))` (instead of `p(I_X(p, ·)) ≤ p(I_X(q, ·))` from Dorst et
   al. 2021), no locally strictly proper score exists on `Bool` for non-constant `X`, making the
   right-hand side of Theorem 1 vacuously true even when `¬ TotallyTrustsWRT π P X`.
2. **One-sided local Total Trust (`globalAccTrust.tex:162-164` and `206-212`)**: Under the
   one-sided condition `∀ t, π([P(X) ≥ t]) ≠ 0 → t ≤ π(X | [P(X) ≥ t])` without the symmetric
   lower-threshold clause `∀ t, π([P(X) ≤ t]) ≠ 0 → π(X | [P(X) ≤ t]) ≤ t`, a coherent pair
   `(π, P)` on `Bool` satisfies the one-sided condition yet assigns strictly higher expected
   quadratic (Brier) inaccuracy to `P` than to `π`.
3. **Omission of `X`-extensionality in Theorem 1 (`globalAccTrust.tex:190-191` and `206-212`)**:
   Without requiring `I_X` to depend on `q` solely through `q(X)` (`IsXExtensional X I_X`), a
   coherent pair `(π, P)` on `Fin 3` satisfies `TotallyTrustsWRT π P X` yet has strictly higher
   expected inaccuracy under `P` than under `π` for a locally strictly proper score `I_X`.

## Main declarations

* `Papers.arxiv_2304_11166.IsLiteralLocallyStrictlyProper`: literal formula from
  `globalAccTrust.tex:199`.
* `Papers.arxiv_2304_11166.not_exists_isLiteralLocallyStrictlyProper_bool`,
  `Papers.arxiv_2304_11166.exists_vacuous_literal_local_accuracy_bool`: non-existence of
  literal locally strictly proper scores and vacuity of the literal Theorem 1 RHS on `Bool`.
* `Papers.arxiv_2304_11166.OneSidedTotallyTrustsWRT`: one-sided local Total Trust from
  `globalAccTrust.tex:162-164`.
* `Papers.arxiv_2304_11166.exists_oneSidedTotallyTrustsWRT_not_accuracy_bool`: two-world
  counterexample showing one-sided local Total Trust fails Theorem 1 for the Brier score.
* `Papers.arxiv_2304_11166.totallyTrusts_iff_forall_oneSided`: equivalence of global Total Trust
  with the one-sided condition quantified over all gambles `X : W → ℝ`.
* `Papers.arxiv_2304_11166.exists_totallyTrustsWRT_not_nonExtensional_accuracy_fin3`:
  three-world counterexample showing Theorem 1 requires `X`-extensionality of `I_X`.

## Source correspondence

* Section 2 (`globalAccTrust.tex:199`): `IsLiteralLocallyStrictlyProper`,
  `not_exists_isLiteralLocallyStrictlyProper_bool`, `exists_vacuous_literal_local_accuracy_bool`.
* Section 2 (`globalAccTrust.tex:162-164`, `206-212`): `OneSidedTotallyTrustsWRT`,
  `exists_oneSidedTotallyTrustsWRT_not_accuracy_bool`.
* Section 2 (`globalAccTrust.tex:190-191`, `206-212`):
  `exists_totallyTrustsWRT_not_nonExtensional_accuracy_fin3`.

## Formalization Notes

* Every result in this file documents a compiled statement in `globalAccTrust.tex`
  (`arXiv:2304.11166v1`) that fails without the corresponding Dorst et al. (2021) condition
  formalized in `Defs.lean` and `LocalAccuracy.lean`.
-/

public section

namespace Papers.arxiv_2304_11166

/-! ### 1. Typographical RHS in local strict propriety (`globalAccTrust.tex:199`) -/

section LiteralStrictPropriety

/-- Literal strict propriety formula from `globalAccTrust.tex:199`, comparing `p(I_X(p, ·))`
with `q(I_X(q, ·))` instead of `p(I_X(q, ·))`. -/
@[expose] def IsLiteralLocallyStrictlyProper {W : Type*} [Fintype W]
    (X : W → ℝ) (I_X : Prevision W → W → ℝ) : Prop :=
  ∀ (p q : Prevision W), IsCoherentPrevision p →
    p (fun w ↦ I_X p w) ≤ q (fun w ↦ I_X q w) ∧
      (p (fun w ↦ I_X p w) = q (fun w ↦ I_X q w) ↔ p X = q X)

/-- Unapplied definition of `IsLiteralLocallyStrictlyProper`. -/
theorem isLiteralLocallyStrictlyProper_def {W : Type*} [Fintype W]
    (X : W → ℝ) (I_X : Prevision W → W → ℝ) :
    IsLiteralLocallyStrictlyProper X I_X =
      ∀ (p q : Prevision W), IsCoherentPrevision p →
        p (fun w ↦ I_X p w) ≤ q (fun w ↦ I_X q w) ∧
          (p (fun w ↦ I_X p w) = q (fun w ↦ I_X q w) ↔ p X = q X) := rfl

/-- Unfolding characterization of `IsLiteralLocallyStrictlyProper`. -/
@[simp] theorem isLiteralLocallyStrictlyProper_iff {W : Type*} [Fintype W]
    {X : W → ℝ} {I_X : Prevision W → W → ℝ} :
    IsLiteralLocallyStrictlyProper X I_X ↔
      ∀ (p q : Prevision W), IsCoherentPrevision p →
        p (fun w ↦ I_X p w) ≤ q (fun w ↦ I_X q w) ∧
          (p (fun w ↦ I_X p w) = q (fun w ↦ I_X q w) ↔ p X = q X) := Iff.rfl

/-- For the indicator gamble `X b = if b then 1 else 0` on `Bool`, no score satisfies
`IsLiteralLocallyStrictlyProper X I_X`. -/
theorem not_exists_isLiteralLocallyStrictlyProper_bool :
    ¬ ∃ I_X : Prevision Bool → Bool → ℝ,
      IsLiteralLocallyStrictlyProper (fun b ↦ if b then 1 else 0) I_X := by
  rintro ⟨I_X, hI⟩
  let X : Bool → ℝ := fun b ↦ if b then 1 else 0
  let p₁ : Prevision Bool := fun Y ↦ Y true
  let p₂ : Prevision Bool := fun Y ↦ Y false
  have hp₁ : IsCoherentPrevision p₁ := isCoherentPrevision_eval true
  have hp₂ : IsCoherentPrevision p₂ := isCoherentPrevision_eval false
  have hX_ne : p₁ X ≠ p₂ X := by
    simp [p₁, p₂, X]
  obtain ⟨hle₁, heq₁⟩ := hI p₁ p₂ hp₁
  obtain ⟨hle₂, _⟩ := hI p₂ p₁ hp₂
  have hne₁ : p₁ (fun w ↦ I_X p₁ w) ≠ p₂ (fun w ↦ I_X p₂ w) := fun h ↦ hX_ne (heq₁.mp h)
  have hlt₁ : p₁ (fun w ↦ I_X p₁ w) < p₂ (fun w ↦ I_X p₂ w) := lt_of_le_of_ne hle₁ hne₁
  linarith

/-- Under `IsLiteralLocallyStrictlyProper`, the accuracy inequality in Theorem 1 holds vacuously
on `Bool` even for coherent `(π, P)` failing `TotallyTrustsWRT π P X`. -/
theorem exists_vacuous_literal_local_accuracy_bool :
    ∃ (π : Prevision Bool) (P : Bool → Prevision Bool) (X : Bool → ℝ),
      IsCoherentPrevision π ∧ (∀ b, IsCoherentPrevision (P b)) ∧
        ¬ TotallyTrustsWRT π P X ∧
        ∀ I_X : Prevision Bool → Bool → ℝ, IsLiteralLocallyStrictlyProper X I_X →
          π (fun w ↦ I_X (P w) w) ≤ π (fun w ↦ I_X π w) := by
  refine ⟨fun Y ↦ Y false, fun _ Y ↦ Y true, fun b ↦ if b then 1 else 0,
    isCoherentPrevision_eval false, fun _ ↦ isCoherentPrevision_eval true, ?_, ?_⟩
  · intro hTT
    have huniv : expertGeEvent (fun (_ : Bool) Y ↦ Y true) (fun b ↦ if b then 1 else 0) 1 =
        Set.univ := by
      ext b
      simp
    have h1 := hTT.1 1 (by
      rw [huniv]
      simp)
    rw [huniv] at h1
    simp [condPrevision_apply] at h1
    linarith
  · intro I_X hI
    exact absurd ⟨I_X, hI⟩ not_exists_isLiteralLocallyStrictlyProper_bool

end LiteralStrictPropriety

/-! ### 2. One-sided local Total Trust (`globalAccTrust.tex:162-164`) -/

section OneSidedLocalTrust

/-- One-sided local Total Trust from `globalAccTrust.tex:162-164`, asserting only the upper
threshold inequality `π(X | [P(X) ≥ t]) ≥ t`. -/
@[expose] def OneSidedTotallyTrustsWRT {W : Type*} (π : Prevision W) (P : W → Prevision W)
    (X : W → ℝ) : Prop :=
  ∀ t : ℝ, π ((expertGeEvent P X t).indicator 1) ≠ 0 →
    t ≤ condPrevision π (expertGeEvent P X t) X

/-- Unapplied definition of `OneSidedTotallyTrustsWRT`. -/
theorem oneSidedTotallyTrustsWRT_def {W : Type*} (π : Prevision W) (P : W → Prevision W)
    (X : W → ℝ) :
    OneSidedTotallyTrustsWRT π P X =
      ∀ t : ℝ, π ((expertGeEvent P X t).indicator 1) ≠ 0 →
        t ≤ condPrevision π (expertGeEvent P X t) X := rfl

/-- Unfolding characterization of `OneSidedTotallyTrustsWRT`. -/
@[simp] theorem oneSidedTotallyTrustsWRT_iff {W : Type*} {π : Prevision W}
    {P : W → Prevision W} {X : W → ℝ} :
    OneSidedTotallyTrustsWRT π P X ↔
      ∀ t : ℝ, π ((expertGeEvent P X t).indicator 1) ≠ 0 →
        t ≤ condPrevision π (expertGeEvent P X t) X := Iff.rfl

/-- Two-world counterexample on `Bool`: `π = δ_false`, `P false = δ_true`, `P true = δ_false`,
and `X false = 1, X true = 0` satisfies `OneSidedTotallyTrustsWRT π P X`, yet fails
`TotallyTrustsWRT π P X` and assigns strictly higher expected Brier inaccuracy to `P` than to `π`.
-/
theorem exists_oneSidedTotallyTrustsWRT_not_accuracy_bool :
    ∃ (π : Prevision Bool) (P : Bool → Prevision Bool) (X : Bool → ℝ),
      IsCoherentPrevision π ∧ (∀ b, IsCoherentPrevision (P b)) ∧
        OneSidedTotallyTrustsWRT π P X ∧
        ¬ TotallyTrustsWRT π P X ∧
        IsXExtensional X (brierLocalScore X) ∧
        IsLocallyStrictlyProper X (brierLocalScore X) ∧
        π (fun w ↦ brierLocalScore X π w) < π (fun w ↦ brierLocalScore X (P w) w) := by
  let π : Prevision Bool := fun Y ↦ Y false
  let P : Bool → Prevision Bool := fun b Y ↦ Y (!b)
  let X : Bool → ℝ := fun b ↦ if b then 0 else 1
  refine ⟨π, P, X, isCoherentPrevision_eval false, fun b ↦ isCoherentPrevision_eval (!b),
    ?_, ?_, isXExtensional_brierLocalScore X, isLocallyStrictlyProper_brierLocalScore X, ?_⟩
  · intro t ht
    by_cases ht0 : t ≤ 0
    · have huniv : expertGeEvent P X t = Set.univ := by
        ext b
        cases b <;> simp [P, X] <;> linarith
      rw [huniv]
      simp only [condPrevision_apply, Set.indicator_univ, Pi.one_apply, π, X,
        Bool.false_eq_true, ↓reduceIte, div_one]
      linarith
    · push Not at ht0
      have hnot_mem : false ∉ expertGeEvent P X t := by
        simp only [mem_expertGeEvent, P, Bool.not_false, X, ↓reduceIte, not_le]
        exact ht0
      exfalso
      apply ht
      simp [π, Set.indicator_of_notMem hnot_mem]
  · intro hTT
    have hmem_false : false ∈ expertLeEvent P X 0 := by simp [P, X]
    have h0 := hTT.2 0 (by
      simp [π, Set.indicator_of_mem hmem_false])
    have hcond : condPrevision π (expertLeEvent P X 0) X = 1 := by
      simp [condPrevision_apply, π, Set.indicator_of_mem hmem_false, X]
    linarith
  · simp [π, P, X, brierLocalScore_apply]

/-- Globally over all gambles `X : W → ℝ`, `TotallyTrusts π P` is equivalent to the one-sided
condition `∀ X, OneSidedTotallyTrustsWRT π P X`; thus Erratum 2 affects only local Total Trust
and Theorem 1, leaving global Total Trust and Section 3 unchanged. -/
theorem totallyTrusts_iff_forall_oneSided {W : Type*} [Fintype W]
    {π : Prevision W} {P : W → Prevision W}
    (hπ : IsCoherentPrevision π) (hP : ∀ w, IsCoherentPrevision (P w)) :
    TotallyTrusts π P ↔ ∀ X : W → ℝ, OneSidedTotallyTrustsWRT π P X :=
  ⟨fun hTT X t ht ↦ (hTT X).1 t ht,
    fun hOS ↦ (totallyTrusts_iff_zero hπ hP).mpr (fun X h0 ↦ hOS X 0 h0)⟩

end OneSidedLocalTrust

/-! ### 3. Omission of `X`-extensionality in Theorem 1 (`globalAccTrust.tex:190-191`) -/

section NonExtensionalCounterexample

/-- Three-world counterexample on `Fin 3`: `X = ![0, 1 / 2, 1]`, `π = (1 / 2) δ_0 + (1 / 2) δ_2`,
`P 0 = (1 / 4) δ_0 + (1 / 2) δ_1 + (1 / 4) δ_2`, `P 1 = π`, and
`P 2 = (1 / 6) δ_0 + (2 / 3) δ_1 + (1 / 6) δ_2` satisfies `TotallyTrustsWRT π P X` (as
`P w X = 1 / 2` for all `w`), yet fails Theorem 1 for a locally strictly proper score `I_X`
that violates `X`-extensionality. -/
theorem exists_totallyTrustsWRT_not_nonExtensional_accuracy_fin3 :
    ∃ (π : Prevision (Fin 3)) (P : Fin 3 → Prevision (Fin 3)) (X : Fin 3 → ℝ)
      (I_X : Prevision (Fin 3) → Fin 3 → ℝ),
      IsCoherentPrevision π ∧ (∀ w, IsCoherentPrevision (P w)) ∧
        TotallyTrustsWRT π P X ∧
        IsLocallyStrictlyProper X I_X ∧
        π (fun w ↦ I_X π w) < π (fun w ↦ I_X (P w) w) := by
  classical
  let X : Fin 3 → ℝ := ![0, 1 / 2, 1]
  let π : Prevision (Fin 3) := fun Y ↦ (1 / 2 : ℝ) * Y 0 + (1 / 2 : ℝ) * Y 2
  let P0 : Prevision (Fin 3) :=
    fun Y ↦ (1 / 4 : ℝ) * Y 0 + (1 / 2 : ℝ) * Y 1 + (1 / 4 : ℝ) * Y 2
  let P2 : Prevision (Fin 3) :=
    fun Y ↦ (1 / 6 : ℝ) * Y 0 + (2 / 3 : ℝ) * Y 1 + (1 / 6 : ℝ) * Y 2
  let P : Fin 3 → Prevision (Fin 3) := ![P0, π, P2]
  have hπ_coh : IsCoherentPrevision π := by
    have h := (isCoherentPrevision_eval (0 : Fin 3)).convex_combo
      (isCoherentPrevision_eval (2 : Fin 3)) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    convert h using 2
    ring
  have hP0_coh : IsCoherentPrevision P0 := by
    have h01 := (isCoherentPrevision_eval (0 : Fin 3)).convex_combo
      (isCoherentPrevision_eval (1 : Fin 3)) (by norm_num : (0 : ℝ) ≤ 2 / 3) (by norm_num)
    have h012 := h01.convex_combo (isCoherentPrevision_eval (2 : Fin 3))
      (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num)
    convert h012 using 2
    ring
  have hP2_coh : IsCoherentPrevision P2 := by
    have h01 := (isCoherentPrevision_eval (0 : Fin 3)).convex_combo
      (isCoherentPrevision_eval (1 : Fin 3)) (by norm_num : (0 : ℝ) ≤ 4 / 5) (by norm_num)
    have h012 := h01.convex_combo (isCoherentPrevision_eval (2 : Fin 3))
      (by norm_num : (0 : ℝ) ≤ 1 / 6) (by norm_num)
    convert h012 using 2
    ring
  have hP_coh : ∀ w : Fin 3, IsCoherentPrevision (P w) := by
    intro w
    fin_cases w <;> dsimp [P] <;> assumption
  have hπ_X : π X = 1 / 2 := by
    simp [π, X]
  have hP0_X : P0 X = 1 / 2 := by
    simp [P0, X]
    norm_num
  have hP2_X : P2 X = 1 / 2 := by
    simp [P2, X]
    norm_num
  have hPw_X : ∀ w : Fin 3, P w X = 1 / 2 := by
    intro w
    fin_cases w <;> dsimp [P] <;> assumption
  let I_X : Prevision (Fin 3) → Fin 3 → ℝ := fun q w ↦
    thresholdBrierScore X (1 / 2) 1 q w + if q = P2 then X w - 1 / 2 else 0
  have hπ_ne_P2 : π ≠ P2 := by
    intro h
    have hev := congrFun h ![1, 0, 0]
    simp [π, P2] at hev
  have hP0_ne_P2 : P0 ≠ P2 := by
    intro h
    have hev := congrFun h ![1, 0, 0]
    simp [P0, P2] at hev
  refine ⟨π, P, X, I_X, hπ_coh, hP_coh, ?_, ?_, ?_⟩
  · refine ⟨fun t ht ↦ ?_, fun t ht ↦ ?_⟩
    · by_cases ht_le : t ≤ 1 / 2
      · have huniv : expertGeEvent P X t = Set.univ := by
          ext w
          rw [mem_expertGeEvent, hPw_X w]
          simp only [Set.mem_univ, iff_true]
          linarith
        rw [huniv, condPrevision_apply]
        simp only [Set.indicator_univ]
        rw [hπ_X, hπ_coh.apply_one, div_one]
        exact ht_le
      · have hemp : expertGeEvent P X t = ∅ := by
          ext w
          rw [mem_expertGeEvent, hPw_X w]
          simp only [Set.mem_empty_iff_false, iff_false]
          linarith
        exfalso
        apply ht
        rw [hemp, Set.indicator_empty]
        exact hπ_coh.map_zero
    · by_cases ht_ge : 1 / 2 ≤ t
      · have huniv : expertLeEvent P X t = Set.univ := by
          ext w
          rw [mem_expertLeEvent, hPw_X w]
          simp only [Set.mem_univ, iff_true]
          linarith
        rw [huniv, condPrevision_apply]
        simp only [Set.indicator_univ]
        rw [hπ_X, hπ_coh.apply_one, div_one]
        exact ht_ge
      · have hemp : expertLeEvent P X t = ∅ := by
          ext w
          rw [mem_expertLeEvent, hPw_X w]
          simp only [Set.mem_empty_iff_false, iff_false]
          linarith
        exfalso
        apply ht
        rw [hemp, Set.indicator_empty]
        exact hπ_coh.map_zero
  · intro p q hp
    have hp_self : p (fun w ↦ I_X p w) = p (fun w ↦ thresholdBrierScore X (1 / 2) 1 p w) := by
      by_cases hp2 : p = P2
      · subst hp2
        have hpt : (fun w ↦ I_X P2 w) =
            (fun w ↦ thresholdBrierScore X (1 / 2) 1 P2 w) + (X - fun _ ↦ 1 / 2) := by
          ext w
          simp [I_X]
        rw [hpt, hP2_coh.map_add, hP2_coh.map_sub, hP2_coh.apply_const, hP2_X]
        ring
      · have hpt : (fun w ↦ I_X p w) = (fun w ↦ thresholdBrierScore X (1 / 2) 1 p w) := by
          ext w
          simp [I_X, hp2]
        rw [hpt]
    rw [hp_self]
    by_cases hq2 : q = P2
    · subst hq2
      have hpt : (fun w ↦ I_X P2 w) =
          (fun w ↦ thresholdBrierScore X (1 / 2) 1 P2 w) + (X - fun _ ↦ 1 / 2) := by
        ext w
        simp [I_X]
      rw [hpt, hp.map_add, hp.map_sub, hp.apply_const, hP2_X]
      obtain ⟨hle0, heq0⟩ :=
        isLocallyStrictlyProper_thresholdBrierScore X (1 / 2) zero_lt_one p P2 hp
      rw [hP2_X] at heq0
      have hdiff_base :
          p (fun w ↦ thresholdBrierScore X (1 / 2) 1 P2 w) -
            p (fun w ↦ thresholdBrierScore X (1 / 2) 1 p w) =
              (p X - 1 / 2) * ((if 1 / 2 ≤ p X then 1 else 0) - 1) +
                (1 / 2 - p X) ^ 2 := by
        have heval : ∀ r : Prevision (Fin 3),
            p (fun w ↦ thresholdBrierScore X (1 / 2) 1 r w) =
              -(if 1 / 2 ≤ r X then 1 else 0) * (p X - 1 / 2) +
                p (fun w ↦ brierLocalScore X r w) := by
          intro r
          let c : ℝ := -(if 1 / 2 ≤ r X then 1 else 0)
          have hpt' : (fun w ↦ thresholdBrierScore X (1 / 2) 1 r w) =
              c • (X - fun _ ↦ 1 / 2) + (1 : ℝ) • (fun w ↦ brierLocalScore X r w) := by
            ext w
            dsimp [c]
            by_cases hr : 1 / 2 ≤ r X
            · rw [ite_eq_left_iff.mpr fun h ↦ absurd hr h]
              ring
            · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hr]
              ring
          have hsub1 : p (X - fun _ ↦ 1 / 2) = p X - 1 / 2 := by
            rw [hp.map_sub, hp.apply_const]
          rw [hpt', hp.map_add, hp.map_smul, hp.map_smul, hsub1]
          ring
        rw [heval P2, heval p, hP2_X]
        have hbr : p (fun w ↦ brierLocalScore X P2 w) - p (fun w ↦ brierLocalScore X p w) =
            (1 / 2 - p X) ^ 2 := by
          have hpt_b : (fun w ↦ brierLocalScore X P2 w) =
              (fun w ↦ brierLocalScore X p w) +
                ((fun _ : Fin 3 ↦ (1 / 2 - p X) ^ 2) +
                  (2 * (1 / 2 - p X)) • (fun w ↦ p X - X w)) := by
            ext w
            simp only [brierLocalScore_apply, hP2_X, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
            ring
          have hsub_b : p (fun w ↦ p X - X w) = 0 := by
            have h := hp.map_sub (fun _ ↦ p X) X
            rw [hp.apply_const] at h
            change p (fun w ↦ p X - X w) = p X - p X at h
            linarith
          rw [hpt_b, hp.map_add, hp.map_add, hp.apply_const, hp.map_smul, hsub_b]
          ring
        have hlin :
            (-(if (1 / 2 : ℝ) ≤ 1 / 2 then 1 else 0) * (p X - 1 / 2) +
                p (fun w ↦ brierLocalScore X P2 w)) -
              (-(if 1 / 2 ≤ p X then 1 else 0) * (p X - 1 / 2) +
                p (fun w ↦ brierLocalScore X p w)) =
            (p X - 1 / 2) * ((if 1 / 2 ≤ p X then 1 else 0) - 1) +
              (p (fun w ↦ brierLocalScore X P2 w) - p (fun w ↦ brierLocalScore X p w)) := by
          rw [ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h]
          ring
        rw [hlin, hbr]
      by_cases hp_half : 1 / 2 ≤ p X
      · simp only [hp_half, ↓reduceIte, sub_self, mul_zero, zero_add] at hdiff_base
        refine ⟨by nlinarith [sq_nonneg (1 / 2 - p X)], ⟨fun heq ↦ ?_, fun hpX ↦ ?_⟩⟩
        · have hsq : (1 / 2 - p X) ^ 2 + (p X - 1 / 2) = 0 := by linarith
          nlinarith [sq_nonneg (1 / 2 - p X)]
        · rw [hpX] at hdiff_base
          linarith
      · simp only [hp_half, ↓reduceIte, zero_sub, mul_neg, mul_one] at hdiff_base
        refine ⟨by nlinarith [sq_nonneg (1 / 2 - p X)], ⟨fun heq ↦ ?_, fun hpX ↦ ?_⟩⟩
        · have hsq : (1 / 2 - p X) ^ 2 = 0 := by linarith
          linarith [sq_eq_zero_iff.mp hsq]
        · linarith
    · have hpt : (fun w ↦ I_X q w) = (fun w ↦ thresholdBrierScore X (1 / 2) 1 q w) := by
        ext w
        simp [I_X, hq2]
      rw [hpt]
      exact isLocallyStrictlyProper_thresholdBrierScore X (1 / 2) zero_lt_one p q hp
  · have hπ_val : π (fun w ↦ I_X π w) = 1 / 4 := by
      have h0 : I_X π 0 = 3 / 4 := by
        dsimp only [I_X, thresholdBrierScore_apply]
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hπ_ne_P2, hπ_X,
          ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h]
        dsimp only [X]
        norm_num
      have h2 : I_X π 2 = -(1 / 4) := by
        dsimp only [I_X, thresholdBrierScore_apply]
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hπ_ne_P2, hπ_X,
          ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h]
        dsimp only [X]
        norm_num
      dsimp only [π]
      rw [h0, h2]
      norm_num
    have hP_val : π (fun w ↦ I_X (P w) w) = 1 / 2 := by
      have hP0_eq : P 0 = P0 := rfl
      have hP2_eq : P 2 = P2 := rfl
      have h0 : I_X (P 0) 0 = 3 / 4 := by
        rw [hP0_eq]
        dsimp only [I_X, thresholdBrierScore_apply]
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hP0_ne_P2, hP0_X,
          ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h]
        dsimp only [X]
        norm_num
      have h2 : I_X (P 2) 2 = 1 / 4 := by
        rw [hP2_eq]
        dsimp only [I_X, thresholdBrierScore_apply]
        rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h, hP2_X,
          ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h]
        dsimp only [X]
        norm_num
      dsimp only [π]
      rw [h0, h2]
      norm_num
    linarith

end NonExtensionalCounterexample

end Papers.arxiv_2304_11166
