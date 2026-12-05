module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dan Xie, "On rank two theories with eight
   supercharges part II: Lefschetz pencils", arXiv:2311.15986 (v1),
   https://arxiv.org/abs/2311.15986. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_15986.GenusTwoMCG

import Mathlib.Algebra.Group.Commute.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group

/-!
# Positive Dehn Twist Factorizations and Global Seiberg–Witten Words in Genus Two

This module formalizes positive Dehn twist factorizations in `GenusTwoMCG` under standard Lean
axioms, distinguishing non-separating (`I_1`) and separating (`Ĩ_1`) positive Dehn twists, proving
invariance of products and `(n, m)` counts under Hurwitz moves and global conjugation, establishing
all periodic monodromy factorizations, singular `I_4` configurations, global Seiberg–Witten
identity factorizations of types `(20, 0)`, `(18, 1)`, and `(16, 2)`, and word-level factorizations
for rank-two gauge and Kaluza–Klein theories.

## Main definitions

* `Papers.arxiv_2311_15986.IsNonSepDehnTwist`, `IsSepDehnTwist`: conjugacy classes of `tau1`
  and `sepTwist` in `GenusTwoMCG`.
* `Papers.arxiv_2311_15986.IsPositiveTwistFactorization`, `HasPositiveFactorization`: positive
  Dehn twist factorizations with `(n, m)` non-separating and separating twist counts.
* `Papers.arxiv_2311_15986.phi4Tilde`, `eps3Word`, `zetaRev`, `phiA`, `twist1_32`, `twist2_43`,
  `twist3_54`, `zeta5`, `su3Bulk`, `su3Inf`: named positive words and conjugated twists.

## Main results

* Disjointness `not_isNonSepDehnTwist_and_isSepDehnTwist`, uniqueness of `(n, m)` counts,
  invariance under `HurwitzEquiv` and `globalConj`, `twist_counts_of_local_invariants`, and
  `local_invariants_iff_twist_counts`.
* Verifications 1–5 (`eta_pow_four_eq`, `eps_pow_three_eq`, `zeta_pow_three_eq`,
  `zeta_pow_four_eq`, `eta_pow_seven_eq`, `phi4_eq_conj_zeta_sq_mul_I`, `phi4_pow_three_eq_I`,
  `phi4_eq_conj_zeta_cube_zetaRev`, `isConj_phi4_inv_phi4`) and periodic family `(n, m)` counts.
* Singular configurations and all five undeformable `I_4` configurations (`i4_config_8_6`,
  `i4_config_10_4`, `i4_config_5_3`, `i4_config_4_2`, `i4_config_2_2_chain`).
* Global identity factorizations (`global_type_20_0`, `global_type_18_1`, `global_type_16_2`),
  all ten rows `gl1_row_1`–`gl1_row_10`, and all nine rows `gl2_row_1`–`gl2_row_9`.
* Gauge/KK word factorizations (`zetaRev_sq_eq_su3`, `su3_global_identity`,
  `su3_flavor_split_identity`, `su2_su2_global_identity`, `kk5d_so20_global_identity`,
  `kk6d_i111_hurwitz_chain`).

## Source correspondence

Formalizes Sections 3.3.1, 3.3.2, and the word-level factorizations in Sections 4.4 and 4.5 of
Dan Xie, *On rank two theories with eight supercharges part II: Lefschetz pencils*,
`arXiv:2311.15986v1` (`lefchetz.tex`, lines 2710–3060 and
3307–3455; Tables `fac1`–`fac4`, `gl1`, `gl2`, and equations `crucial`, `type1`–`type3`, `su3`).
-/

public section

namespace Papers.arxiv_2311_15986

open TauCeti

/-! ### Positive Non-Separating and Separating Dehn Twists -/

/-- Positive Dehn twists along non-separating curves in `GenusTwoMCG`, as conjugates of `tau1`. -/
def IsNonSepDehnTwist (g : GenusTwoMCG) : Prop := ∃ h : GenusTwoMCG, g = h * tau1 * h⁻¹
/-- Defining formula for `IsNonSepDehnTwist`. -/
theorem isNonSepDehnTwist_def :
    IsNonSepDehnTwist = fun g ↦ ∃ h : GenusTwoMCG, g = h * tau1 * h⁻¹ := (rfl)
/-- Unfolding equivalence for `IsNonSepDehnTwist`. -/
@[simp] theorem isNonSepDehnTwist_iff {g : GenusTwoMCG} :
    IsNonSepDehnTwist g ↔ ∃ h : GenusTwoMCG, g = h * tau1 * h⁻¹ := Iff.rfl
/-- `IsNonSepDehnTwist g` holds if and only if `g` is conjugate to `tau1`. -/
theorem isNonSepDehnTwist_iff_isConj (g : GenusTwoMCG) :
    IsNonSepDehnTwist g ↔ IsConj tau1 g := by
  rw [isNonSepDehnTwist_iff, isConj_iff]
  exact ⟨fun ⟨h, hg⟩ ↦ ⟨h, hg.symm⟩, fun ⟨h, hg⟩ ↦ ⟨h, hg.symm⟩⟩
/-- `tau1` is a positive non-separating Dehn twist. -/
theorem isNonSepDehnTwist_tau1 : IsNonSepDehnTwist tau1 := isNonSepDehnTwist_iff.mpr ⟨1, by group⟩
/-- Conjugation preserves `IsNonSepDehnTwist`. -/
theorem IsNonSepDehnTwist.conj {g : GenusTwoMCG} (hg : IsNonSepDehnTwist g) (φ : GenusTwoMCG) :
    IsNonSepDehnTwist (φ * g * φ⁻¹) := by
  obtain ⟨h, rfl⟩ := isNonSepDehnTwist_iff.mp hg; exact isNonSepDehnTwist_iff.mpr ⟨φ * h, by group⟩
/-- Conjugacy preserves `IsNonSepDehnTwist`. -/
theorem isNonSepDehnTwist_iff_of_isConj {x y : GenusTwoMCG} (h : IsConj x y) :
    IsNonSepDehnTwist x ↔ IsNonSepDehnTwist y := by
  rw [isNonSepDehnTwist_iff_isConj, isNonSepDehnTwist_iff_isConj]
  exact ⟨fun hx ↦ hx.trans h, fun hy ↦ hy.trans h.symm⟩

/-- Adjacent Dehn twists are conjugate via `(τᵢ τⱼ) τᵢ (τᵢ τⱼ)⁻¹ = τⱼ`. -/
theorem conj_tau_adjacent {i j : Fin 5} (h : (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i) :
    (tau i * tau j) * tau i * (tau i * tau j)⁻¹ = tau j := by
  calc (tau i * tau j) * tau i * (tau i * tau j)⁻¹
      = (tau i * tau j * tau i) * (tau i * tau j)⁻¹ := by group
    _ = (tau j * tau i * tau j) * (tau i * tau j)⁻¹ := by rw [tau_braid h]
    _ = tau j := by group

/-- Every Lickorish–Birman–Hilden generator `tau i` is a non-separating positive Dehn twist. -/
theorem isNonSepDehnTwist_tau (i : Fin 5) : IsNonSepDehnTwist (tau i) := by
  have h0 : IsNonSepDehnTwist (tau 0) := tau1_def ▸ isNonSepDehnTwist_tau1
  have h1 := conj_tau_adjacent (i := 0) (j := 1) (Or.inl rfl) ▸ h0.conj _
  have h2 := conj_tau_adjacent (i := 1) (j := 2) (Or.inl rfl) ▸ h1.conj _
  have h3 := conj_tau_adjacent (i := 2) (j := 3) (Or.inl rfl) ▸ h2.conj _
  have h4 := conj_tau_adjacent (i := 3) (j := 4) (Or.inl rfl) ▸ h3.conj _
  fin_cases i <;> assumption

/-- `tau2` is a positive non-separating Dehn twist. -/
theorem isNonSepDehnTwist_tau2 : IsNonSepDehnTwist tau2 := tau2_def ▸ isNonSepDehnTwist_tau 1
/-- `tau3` is a positive non-separating Dehn twist. -/
theorem isNonSepDehnTwist_tau3 : IsNonSepDehnTwist tau3 := tau3_def ▸ isNonSepDehnTwist_tau 2
/-- `tau4` is a positive non-separating Dehn twist. -/
theorem isNonSepDehnTwist_tau4 : IsNonSepDehnTwist tau4 := tau4_def ▸ isNonSepDehnTwist_tau 3
/-- `tau5` is a positive non-separating Dehn twist. -/
theorem isNonSepDehnTwist_tau5 : IsNonSepDehnTwist tau5 := tau5_def ▸ isNonSepDehnTwist_tau 4

/-- Positive Dehn twists along separating curves in `GenusTwoMCG`, as conjugates of `sepTwist`. -/
def IsSepDehnTwist (g : GenusTwoMCG) : Prop := ∃ h : GenusTwoMCG, g = h * sepTwist * h⁻¹
/-- Defining formula for `IsSepDehnTwist`. -/
theorem isSepDehnTwist_def :
    IsSepDehnTwist = fun g ↦ ∃ h : GenusTwoMCG, g = h * sepTwist * h⁻¹ := (rfl)
/-- Unfolding equivalence for `IsSepDehnTwist`. -/
@[simp] theorem isSepDehnTwist_iff {g : GenusTwoMCG} :
    IsSepDehnTwist g ↔ ∃ h : GenusTwoMCG, g = h * sepTwist * h⁻¹ := Iff.rfl
/-- `IsSepDehnTwist g` holds if and only if `g` is conjugate to `sepTwist`. -/
theorem isSepDehnTwist_iff_isConj (g : GenusTwoMCG) :
    IsSepDehnTwist g ↔ IsConj sepTwist g := by
  rw [isSepDehnTwist_iff, isConj_iff]
  exact ⟨fun ⟨h, hg⟩ ↦ ⟨h, hg.symm⟩, fun ⟨h, hg⟩ ↦ ⟨h, hg.symm⟩⟩
/-- `sepTwist` is a positive separating Dehn twist. -/
theorem isSepDehnTwist_sepTwist : IsSepDehnTwist sepTwist := isSepDehnTwist_iff.mpr ⟨1, by group⟩
/-- Conjugation preserves `IsSepDehnTwist`. -/
theorem IsSepDehnTwist.conj {g : GenusTwoMCG} (hg : IsSepDehnTwist g) (φ : GenusTwoMCG) :
    IsSepDehnTwist (φ * g * φ⁻¹) := by
  obtain ⟨h, rfl⟩ := isSepDehnTwist_iff.mp hg; exact isSepDehnTwist_iff.mpr ⟨φ * h, by group⟩
/-- Conjugacy preserves `IsSepDehnTwist`. -/
theorem isSepDehnTwist_iff_of_isConj {x y : GenusTwoMCG} (h : IsConj x y) :
    IsSepDehnTwist x ↔ IsSepDehnTwist y := by
  rw [isSepDehnTwist_iff_isConj, isSepDehnTwist_iff_isConj]
  exact ⟨fun hx ↦ hx.trans h, fun hy ↦ hy.trans h.symm⟩

/-- The separating twist `sepTwist` acts trivially on the six Weierstrass points. -/
@[simp] theorem toPerm_sepTwist : GenusTwoMCG.toPerm sepTwist = 1 := by
  rw [sepTwist_def, map_pow, map_mul, tau1_def, tau2_def, GenusTwoMCG.toPerm_tau,
    GenusTwoMCG.toPerm_tau]
  let p : Equiv.Perm (Fin 6) :=
    BraidGroup.transposition (n := 6) 0 * BraidGroup.transposition (n := 6) 1
  have hp3 : p ^ 3 = 1 := by
    change p * (p * p) = 1; ext k
    simp only [p, BraidGroup.transposition_eq_swap_castSucc_succ, Equiv.Perm.mul_apply,
      Equiv.Perm.one_apply]
    fin_cases k <;> decide
  exact (pow_mul p 3 2).trans (by rw [hp3, one_pow])

/-- Every separating positive Dehn twist acts trivially on the six Weierstrass points. -/
theorem IsSepDehnTwist.toPerm_eq_one {g : GenusTwoMCG} (hg : IsSepDehnTwist g) :
    GenusTwoMCG.toPerm g = 1 := by obtain ⟨h, rfl⟩ := isSepDehnTwist_iff.mp hg; simp

/-- Every non-separating positive Dehn twist acts nontrivially on the six Weierstrass points. -/
theorem IsNonSepDehnTwist.toPerm_ne_one {g : GenusTwoMCG} (hg : IsNonSepDehnTwist g) :
    GenusTwoMCG.toPerm g ≠ 1 := by
  obtain ⟨h, rfl⟩ := isNonSepDehnTwist_iff.mp hg; intro h1; simp only [map_mul, map_inv] at h1
  have ht1 : GenusTwoMCG.toPerm tau1 = 1 := by
    have hc := congrArg (fun x ↦ (GenusTwoMCG.toPerm h)⁻¹ * x * GenusTwoMCG.toPerm h) h1
    simpa [mul_assoc] using hc
  have happ := congrArg (fun σ : Equiv.Perm (Fin 6) ↦ σ 0) ht1
  rw [tau1_def, GenusTwoMCG.toPerm_tau, BraidGroup.transposition_eq_swap_castSucc_succ] at happ
  exact absurd happ (by decide)

/-- Non-separating and separating positive Dehn twists are disjoint in `GenusTwoMCG`. -/
theorem not_isNonSepDehnTwist_and_isSepDehnTwist (g : GenusTwoMCG) :
    ¬ (IsNonSepDehnTwist g ∧ IsSepDehnTwist g) :=
  fun ⟨hnon, hsep⟩ ↦ hnon.toPerm_ne_one hsep.toPerm_eq_one

/-! ### Positive Twist Factorizations, Hurwitz Invariance, and Local Invariant Formulas -/

/-- Inductive predicate stating that `w : List GenusTwoMCG` is a positive Dehn twist factorization
consisting of `n` non-separating (`I_1`) twists and `m` separating (`Ĩ_1`) twists. -/
inductive IsPositiveTwistFactorization : ℕ → ℕ → List GenusTwoMCG → Prop
  /-- The empty word has `0` non-separating and `0` separating twists. -/
  | nil : IsPositiveTwistFactorization 0 0 []
  /-- Prepending a non-separating positive Dehn twist increments `n`. -/
  | cons_nonSep {n m : ℕ} {g : GenusTwoMCG} {w : List GenusTwoMCG}
      (hg : IsNonSepDehnTwist g) (hw : IsPositiveTwistFactorization n m w) :
      IsPositiveTwistFactorization (n + 1) m (g :: w)
  /-- Prepending a separating positive Dehn twist increments `m`. -/
  | cons_sep {n m : ℕ} {g : GenusTwoMCG} {w : List GenusTwoMCG}
      (hg : IsSepDehnTwist g) (hw : IsPositiveTwistFactorization n m w) :
      IsPositiveTwistFactorization n (m + 1) (g :: w)

/-- Characterization of `IsPositiveTwistFactorization` on the empty word. -/
@[simp] theorem isPositiveTwistFactorization_nil_iff {n m : ℕ} :
    IsPositiveTwistFactorization n m [] ↔ n = 0 ∧ m = 0 :=
  ⟨fun h ↦ by cases h; exact ⟨rfl, rfl⟩, fun ⟨hn, hm⟩ ↦ hn ▸ hm ▸ .nil⟩

/-- Characterization of `IsPositiveTwistFactorization` on `g :: w`. -/
theorem isPositiveTwistFactorization_cons_iff {n m : ℕ} {g : GenusTwoMCG}
    {w : List GenusTwoMCG} :
    IsPositiveTwistFactorization n m (g :: w) ↔
      (IsNonSepDehnTwist g ∧ ∃ n', n = n' + 1 ∧ IsPositiveTwistFactorization n' m w) ∨
        (IsSepDehnTwist g ∧ ∃ m', m = m' + 1 ∧ IsPositiveTwistFactorization n m' w) := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · cases h with
    | cons_nonSep hg hw => exact Or.inl ⟨hg, _, rfl, hw⟩
    | cons_sep hg hw => exact Or.inr ⟨hg, _, rfl, hw⟩
  · rcases h with ⟨hg, _, rfl, hw⟩ | ⟨hg, _, rfl, hw⟩
    · exact .cons_nonSep hg hw
    · exact .cons_sep hg hw

/-- Singleton positive factorization for a non-separating Dehn twist. -/
theorem IsPositiveTwistFactorization.singleton_nonSep {g : GenusTwoMCG}
    (hg : IsNonSepDehnTwist g) : IsPositiveTwistFactorization 1 0 [g] := .cons_nonSep hg .nil
/-- Singleton positive factorization for a separating Dehn twist. -/
theorem IsPositiveTwistFactorization.singleton_sep {g : GenusTwoMCG}
    (hg : IsSepDehnTwist g) : IsPositiveTwistFactorization 0 1 [g] := .cons_sep hg .nil

/-- Total word length of a positive `(n, m)` twist factorization equals `n + m`. -/
theorem IsPositiveTwistFactorization.length_eq {n m : ℕ} {w : List GenusTwoMCG}
    (hw : IsPositiveTwistFactorization n m w) : w.length = n + m := by
  induction hw <;> simp_all <;> omega

/-- Disjointness of `I_1` and `Ĩ_1` twists makes the `(n, m)` counts of `w` unique. -/
theorem IsPositiveTwistFactorization.counts_unique {n₁ m₁ n₂ m₂ : ℕ} {w : List GenusTwoMCG}
    (h₁ : IsPositiveTwistFactorization n₁ m₁ w) (h₂ : IsPositiveTwistFactorization n₂ m₂ w) :
    n₁ = n₂ ∧ m₁ = m₂ := by
  induction h₁ generalizing n₂ m₂ with
  | nil => exact (isPositiveTwistFactorization_nil_iff.mp h₂).imp Eq.symm Eq.symm
  | cons_nonSep hg _ ih =>
    cases h₂ with
    | cons_nonSep _ hw₂ => exact (ih hw₂).imp (congrArg (· + 1)) id
    | cons_sep hg' _ => exact absurd ⟨hg, hg'⟩ (not_isNonSepDehnTwist_and_isSepDehnTwist _)
  | cons_sep hg _ ih =>
    cases h₂ with
    | cons_nonSep hg' _ => exact absurd ⟨hg', hg⟩ (not_isNonSepDehnTwist_and_isSepDehnTwist _)
    | cons_sep _ hw₂ => exact (ih hw₂).imp id (congrArg (· + 1))

/-- Concatenation of positive twist factorizations adds their `(n, m)` counts. -/
theorem IsPositiveTwistFactorization.append {n₁ m₁ n₂ m₂ : ℕ} {w₁ w₂ : List GenusTwoMCG}
    (h₁ : IsPositiveTwistFactorization n₁ m₁ w₁) (h₂ : IsPositiveTwistFactorization n₂ m₂ w₂) :
    IsPositiveTwistFactorization (n₁ + n₂) (m₁ + m₂) (w₁ ++ w₂) := by
  induction h₁ with
  | nil => simpa using h₂
  | cons_nonSep hg _ ih => simpa only [List.cons_append, Nat.succ_add] using .cons_nonSep hg ih
  | cons_sep hg _ ih => simpa only [List.cons_append, Nat.succ_add] using .cons_sep hg ih

/-- Splitting characterization of `IsPositiveTwistFactorization` across list concatenation. -/
theorem isPositiveTwistFactorization_append_iff {n m : ℕ} {w₁ w₂ : List GenusTwoMCG} :
    IsPositiveTwistFactorization n m (w₁ ++ w₂) ↔
      ∃ n₁ m₁ n₂ m₂, n = n₁ + n₂ ∧ m = m₁ + m₂ ∧
        IsPositiveTwistFactorization n₁ m₁ w₁ ∧ IsPositiveTwistFactorization n₂ m₂ w₂ := by
  refine ⟨?_, fun ⟨n₁, m₁, n₂, m₂, hn, hm, h₁, h₂⟩ ↦ hn ▸ hm ▸ h₁.append h₂⟩
  induction w₁ generalizing n m with
  | nil => exact fun h ↦ ⟨0, 0, n, m, by simp, by simp, .nil, by simpa using h⟩
  | cons g t ih =>
    intro h; simp only [List.cons_append] at h
    cases h with
    | cons_nonSep hg ht =>
      obtain ⟨n₁, m₁, n₂, m₂, rfl, rfl, h₁, h₂⟩ := ih ht
      exact ⟨n₁ + 1, m₁, n₂, m₂, by omega, rfl, .cons_nonSep hg h₁, h₂⟩
    | cons_sep hg ht =>
      obtain ⟨n₁, m₁, n₂, m₂, rfl, rfl, h₁, h₂⟩ := ih ht
      exact ⟨n₁, m₁ + 1, n₂, m₂, rfl, by omega, .cons_sep hg h₁, h₂⟩

/-- A single Hurwitz step preserves `(n, m)` positive twist counts. -/
theorem HurwitzStep.preserves_isPositiveTwistFactorization {n m : ℕ}
    {w₁ w₂ : List GenusTwoMCG} (hstep : HurwitzStep w₁ w₂)
    (hw : IsPositiveTwistFactorization n m w₁) :
    IsPositiveTwistFactorization n m w₂ := by
  cases hstep with
  | left pre suf a b =>
    obtain ⟨_, _, _, _, rfl, rfl, hpre, htail⟩ := isPositiveTwistFactorization_append_iff.mp hw
    refine hpre.append ?_
    cases htail with
    | cons_nonSep ha h' => cases h' with
      | cons_nonSep hb hs => exact .cons_nonSep (hb.conj a) (.cons_nonSep ha hs)
      | cons_sep hb hs => exact .cons_sep (hb.conj a) (.cons_nonSep ha hs)
    | cons_sep ha h' => cases h' with
      | cons_nonSep hb hs => exact .cons_nonSep (hb.conj a) (.cons_sep ha hs)
      | cons_sep hb hs => exact .cons_sep (hb.conj a) (.cons_sep ha hs)
  | right pre suf a b =>
    obtain ⟨_, _, _, _, rfl, rfl, hpre, htail⟩ := isPositiveTwistFactorization_append_iff.mp hw
    refine hpre.append ?_
    cases htail with
    | cons_nonSep ha h' =>
      have ha' : IsNonSepDehnTwist (b⁻¹ * a * b) := by simpa only [inv_inv] using ha.conj b⁻¹
      cases h' with
      | cons_nonSep hb hs => exact .cons_nonSep hb (.cons_nonSep ha' hs)
      | cons_sep hb hs => exact .cons_sep hb (.cons_nonSep ha' hs)
    | cons_sep ha h' =>
      have ha' : IsSepDehnTwist (b⁻¹ * a * b) := by simpa only [inv_inv] using ha.conj b⁻¹
      cases h' with
      | cons_nonSep hb hs => exact .cons_nonSep hb (.cons_sep ha' hs)
      | cons_sep hb hs => exact .cons_sep hb (.cons_sep ha' hs)

/-- Hurwitz equivalence preserves `(n, m)` positive twist counts. -/
theorem HurwitzEquiv.isPositiveTwistFactorization_iff {n m : ℕ} {w₁ w₂ : List GenusTwoMCG}
    (h : HurwitzEquiv w₁ w₂) :
    IsPositiveTwistFactorization n m w₁ ↔ IsPositiveTwistFactorization n m w₂ := by
  rw [hurwitzEquiv_def] at h
  induction h with
  | rel _ _ hs => exact ⟨hs.preserves_isPositiveTwistFactorization,
      hs.symm.preserves_isPositiveTwistFactorization⟩
  | refl _ => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Hurwitz equivalence preserves both the ordered product and the `(n, m)` twist counts. -/
theorem HurwitzEquiv.preserves_prod_and_counts {n m : ℕ} {w₁ w₂ : List GenusTwoMCG}
    (h : HurwitzEquiv w₁ w₂) :
    w₁.prod = w₂.prod ∧
      (IsPositiveTwistFactorization n m w₁ ↔ IsPositiveTwistFactorization n m w₂) :=
  ⟨h.prod_eq, h.isPositiveTwistFactorization_iff⟩

/-- Global conjugation preserves `(n, m)` positive twist counts. -/
theorem IsPositiveTwistFactorization.globalConj {n m : ℕ} {w : List GenusTwoMCG}
    (φ : GenusTwoMCG) (hw : IsPositiveTwistFactorization n m w) :
    IsPositiveTwistFactorization n m (globalConj φ w) := by
  rw [globalConj_def]; induction hw with
  | nil => exact .nil
  | cons_nonSep hg _ ih => exact .cons_nonSep (hg.conj φ) ih
  | cons_sep hg _ ih => exact .cons_sep (hg.conj φ) ih

/-- Global conjugation is an equivalence on `(n, m)` positive twist factorizations. -/
@[simp] theorem isPositiveTwistFactorization_globalConj_iff {n m : ℕ} (φ : GenusTwoMCG)
    (w : List GenusTwoMCG) :
    IsPositiveTwistFactorization n m (globalConj φ w) ↔ IsPositiveTwistFactorization n m w := by
  refine ⟨fun h ↦ ?_, IsPositiveTwistFactorization.globalConj φ⟩
  have hinv := h.globalConj φ⁻¹
  have hmap : globalConj φ⁻¹ (globalConj φ w) = w := by
    rw [globalConj_def, globalConj_def, List.map_map]
    have hid : ((fun x ↦ φ⁻¹ * x * (φ⁻¹)⁻¹) ∘ fun x ↦ φ * x * φ⁻¹) = id := by
      funext x; simp only [Function.comp_apply, id_eq]; group
    rw [hid, List.map_id]
  rwa [hmap] at hinv

/-- Global conjugation conjugates the product while preserving `(n, m)` twist counts. -/
theorem globalConj_prod_and_counts {n m : ℕ} (φ : GenusTwoMCG) (w : List GenusTwoMCG) :
    (globalConj φ w).prod = φ * w.prod * φ⁻¹ ∧
      (IsPositiveTwistFactorization n m (globalConj φ w) ↔
        IsPositiveTwistFactorization n m w) :=
  ⟨globalConj_prod φ w, isPositiveTwistFactorization_globalConj_iff φ w⟩

/-- Moving an element `a` to the right past a sublist `mid` via forward Hurwitz moves. -/
theorem HurwitzEquiv.move_right_list {G : Type*} [Group G] (pre : List G) (a : G)
    (mid suf : List G) :
    HurwitzEquiv (pre ++ a :: (mid ++ suf)) (pre ++ globalConj a mid ++ a :: suf) := by
  induction mid generalizing pre with
  | nil => simp only [globalConj_def, List.map_nil, List.nil_append, List.append_nil]; exact .refl _
  | cons b t ih =>
    have h1 := HurwitzEquiv.of_step (HurwitzStep.left pre (t ++ suf) a b)
    have h2 := ih (pre ++ [a * b * a⁻¹])
    simp only [List.append_assoc, globalConj_def, List.map_cons, List.cons_append] at h1 h2 ⊢
    exact h1.trans h2

/-- Moving an element `b` to the left past a sublist `mid` via inverse Hurwitz moves. -/
theorem HurwitzEquiv.move_left_list {G : Type*} [Group G] (pre mid : List G) (b : G)
    (suf : List G) :
    HurwitzEquiv (pre ++ (mid ++ b :: suf)) (pre ++ b :: (globalConj b⁻¹ mid ++ suf)) := by
  induction mid generalizing pre with
  | nil => simp only [globalConj_def, List.map_nil, List.nil_append]; exact .refl _
  | cons a t ih =>
    have h1 := ih (pre ++ [a])
    have h2 := HurwitzEquiv.of_step (HurwitzStep.right pre (globalConj b⁻¹ t ++ suf) a b)
    simp only [List.append_assoc, globalConj_def, List.map_cons, List.cons_append, inv_inv]
      at h1 h2 ⊢
    exact h1.trans h2

/-- Existence of a positive `(n, m)` Dehn twist factorization of `g : GenusTwoMCG`. -/
def HasPositiveFactorization (n m : ℕ) (g : GenusTwoMCG) : Prop :=
  ∃ w : List GenusTwoMCG, w.prod = g ∧ IsPositiveTwistFactorization n m w
/-- Defining formula for `HasPositiveFactorization`. -/
theorem hasPositiveFactorization_def (n m : ℕ) (g : GenusTwoMCG) :
    HasPositiveFactorization n m g =
      ∃ w : List GenusTwoMCG, w.prod = g ∧ IsPositiveTwistFactorization n m w := (rfl)
/-- Unfolding equivalence for `HasPositiveFactorization`. -/
@[simp] theorem hasPositiveFactorization_iff {n m : ℕ} {g : GenusTwoMCG} :
    HasPositiveFactorization n m g ↔
      ∃ w : List GenusTwoMCG, w.prod = g ∧ IsPositiveTwistFactorization n m w := Iff.rfl
/-- The identity element admits the empty `(0, 0)` positive factorization. -/
theorem HasPositiveFactorization.one : HasPositiveFactorization 0 0 (1 : GenusTwoMCG) :=
  ⟨[], List.prod_nil, .nil⟩
/-- Every non-separating positive Dehn twist admits a `(1, 0)` positive factorization. -/
theorem IsNonSepDehnTwist.hasPositiveFactorization {g : GenusTwoMCG} (hg : IsNonSepDehnTwist g) :
    HasPositiveFactorization 1 0 g := ⟨[g], List.prod_singleton, .singleton_nonSep hg⟩
/-- Every generator `tau i` admits a `(1, 0)` positive factorization. -/
theorem hasPositiveFactorization_tau (i : Fin 5) : HasPositiveFactorization 1 0 (tau i) :=
  (isNonSepDehnTwist_tau i).hasPositiveFactorization
/-- Every separating positive Dehn twist admits a `(0, 1)` positive factorization. -/
theorem IsSepDehnTwist.hasPositiveFactorization {g : GenusTwoMCG} (hg : IsSepDehnTwist g) :
    HasPositiveFactorization 0 1 g := ⟨[g], List.prod_singleton, .singleton_sep hg⟩
/-- `sepTwist` admits a `(0, 1)` positive factorization. -/
theorem hasPositiveFactorization_sepTwist : HasPositiveFactorization 0 1 sepTwist :=
  isSepDehnTwist_sepTwist.hasPositiveFactorization
/-- Multiplication of mapping classes adds `(n, m)` positive factorization counts. -/
theorem HasPositiveFactorization.mul {n₁ m₁ n₂ m₂ : ℕ} {g₁ g₂ : GenusTwoMCG}
    (h₁ : HasPositiveFactorization n₁ m₁ g₁) (h₂ : HasPositiveFactorization n₂ m₂ g₂) :
    HasPositiveFactorization (n₁ + n₂) (m₁ + m₂) (g₁ * g₂) := by
  obtain ⟨w₁, rfl, hw₁⟩ := h₁; obtain ⟨w₂, rfl, hw₂⟩ := h₂
  exact ⟨w₁ ++ w₂, List.prod_append, hw₁.append hw₂⟩
/-- Squaring a mapping class doubles `(n, m)` positive factorization counts. -/
theorem HasPositiveFactorization.pow_two {n m : ℕ} {g : GenusTwoMCG}
    (h : HasPositiveFactorization n m g) :
    HasPositiveFactorization (n + n) (m + m) (g ^ 2) := by rw [sq]; exact h.mul h
/-- Taking the `k`-th power multiplies `(n, m)` positive factorization counts by `k`. -/
theorem HasPositiveFactorization.pow {n m : ℕ} {g : GenusTwoMCG}
    (h : HasPositiveFactorization n m g) (k : ℕ) :
    HasPositiveFactorization (k * n) (k * m) (g ^ k) := by
  induction k with
  | zero => simpa using HasPositiveFactorization.one
  | succ k ih => rw [pow_succ, Nat.succ_mul, Nat.succ_mul]; exact ih.mul h
/-- Conjugation preserves `HasPositiveFactorization`. -/
theorem HasPositiveFactorization.conj {n m : ℕ} {g : GenusTwoMCG}
    (h : HasPositiveFactorization n m g) (φ : GenusTwoMCG) :
    HasPositiveFactorization n m (φ * g * φ⁻¹) := by
  obtain ⟨w, rfl, hw⟩ := h; exact ⟨globalConj φ w, globalConj_prod φ w, hw.globalConj φ⟩
/-- Conjugate elements in `GenusTwoMCG` admit the same `(n, m)` positive factorizations. -/
theorem hasPositiveFactorization_iff_of_isConj {n m : ℕ} {x y : GenusTwoMCG} (h : IsConj x y) :
    HasPositiveFactorization n m x ↔ HasPositiveFactorization n m y :=
  ⟨fun hx ↦ by obtain ⟨φ, rfl⟩ := isConj_iff.mp h; exact hx.conj φ,
   fun hy ↦ by obtain ⟨φ, rfl⟩ := isConj_iff.mp h.symm; exact hy.conj φ⟩

/-- Local invariant formula: `n = 2 δ_x - d_x` and `m = d_x - δ_x` (with `δ_x ≤ d_x ≤ 2 δ_x`)
imply `n + 2 m = d_x` and `n + m = δ_x`. -/
theorem twist_counts_of_local_invariants {n m dx deltax : ℕ}
    (hδd : deltax ≤ dx) (hdδ : dx ≤ 2 * deltax)
    (hn : n = 2 * deltax - dx) (hm : m = dx - deltax) :
    n + 2 * m = dx ∧ n + m = deltax := by omega

/-- Equivalence between `(d_x, δ_x) = (n + 2 m, n + m)` and `n = 2 δ_x - d_x`, `m = d_x - δ_x`. -/
theorem local_invariants_iff_twist_counts {n m dx deltax : ℕ} :
    (dx = n + 2 * m ∧ deltax = n + m) ↔
      (deltax ≤ dx ∧ dx ≤ 2 * deltax ∧ n = 2 * deltax - dx ∧ m = dx - deltax) := by omega

/-! ### Named Positive Words and Conjugated Dehn Twists -/

/-- Positive 6-letter word `φ_{4̃} = τ₅² τ₄ τ₃ τ₂ τ₁` representing `η⁴`. -/
def phi4Tilde : GenusTwoMCG := tau5 ^ 2 * tau4 * tau3 * tau2 * tau1
/-- Defining formula for `phi4Tilde`. -/
theorem phi4Tilde_def : phi4Tilde = tau5 ^ 2 * tau4 * tau3 * tau2 * tau1 := (rfl)
/-- Positive 5-letter word `τ₅² τ₄ τ₃ τ₂` representing `ε³`. -/
def eps3Word : GenusTwoMCG := tau5 ^ 2 * tau4 * tau3 * tau2
/-- Defining formula for `eps3Word`. -/
theorem eps3Word_def : eps3Word = tau5 ^ 2 * tau4 * tau3 * tau2 := (rfl)
/-- Reversed 5-letter Coxeter word `τ₅ τ₄ τ₃ τ₂ τ₁`. -/
def zetaRev : GenusTwoMCG := tau5 * tau4 * tau3 * tau2 * tau1
/-- Defining formula for `zetaRev`. -/
theorem zetaRev_def : zetaRev = tau5 * tau4 * tau3 * tau2 * tau1 := (rfl)
/-- Positive 10-letter word `φ_A = (τ₅ τ₄ τ₃ τ₂ τ₁)²` representing `ζ⁴`. -/
def phiA : GenusTwoMCG := zetaRev ^ 2
/-- Defining formula for `phiA`. -/
theorem phiA_def : phiA = zetaRev ^ 2 := (rfl)
/-- First conjugated Dehn twist `1_{32} = (τ₃ τ₂) τ₁ (τ₃ τ₂)⁻¹`. -/
def twist1_32 : GenusTwoMCG := (tau3 * tau2) * tau1 * (tau3 * tau2)⁻¹
/-- Defining formula for `twist1_32`. -/
theorem twist1_32_def : twist1_32 = (tau3 * tau2) * tau1 * (tau3 * tau2)⁻¹ := (rfl)
/-- Second conjugated Dehn twist `2_{43} = (τ₄ τ₃) τ₂ (τ₄ τ₃)⁻¹`. -/
def twist2_43 : GenusTwoMCG := (tau4 * tau3) * tau2 * (tau4 * tau3)⁻¹
/-- Defining formula for `twist2_43`. -/
theorem twist2_43_def : twist2_43 = (tau4 * tau3) * tau2 * (tau4 * tau3)⁻¹ := (rfl)
/-- Third conjugated Dehn twist `3_{54} = (τ₅ τ₄) τ₃ (τ₅ τ₄)⁻¹`. -/
def twist3_54 : GenusTwoMCG := (tau5 * tau4) * tau3 * (tau5 * tau4)⁻¹
/-- Defining formula for `twist3_54`. -/
theorem twist3_54_def : twist3_54 = (tau5 * tau4) * tau3 * (tau5 * tau4)⁻¹ := (rfl)
/-- Product `ζ₅ = 1_{32} · 2_{43} · 3_{54}` of three non-separating positive Dehn twists. -/
def zeta5 : GenusTwoMCG := twist1_32 * twist2_43 * twist3_54
/-- Defining formula for `zeta5`. -/
theorem zeta5_def : zeta5 = twist1_32 * twist2_43 * twist3_54 := (rfl)

/-- `twist1_32` is a non-separating positive Dehn twist. -/
theorem isNonSepDehnTwist_twist1_32 : IsNonSepDehnTwist twist1_32 :=
  isNonSepDehnTwist_tau1.conj (tau3 * tau2)
/-- `twist2_43` is a non-separating positive Dehn twist. -/
theorem isNonSepDehnTwist_twist2_43 : IsNonSepDehnTwist twist2_43 :=
  isNonSepDehnTwist_tau2.conj (tau4 * tau3)
/-- `twist3_54` is a non-separating positive Dehn twist. -/
theorem isNonSepDehnTwist_twist3_54 : IsNonSepDehnTwist twist3_54 :=
  isNonSepDehnTwist_tau3.conj (tau5 * tau4)

/-- `zeta * zetaRev = hyperellipticInv`. -/
theorem zeta_mul_zetaRev : zeta * zetaRev = hyperellipticInv := by
  rw [zeta_def, zetaRev_def, hyperellipticInv_def, sq]; group
/-- `zetaRev * zeta = hyperellipticInvAlt`. -/
theorem zetaRev_mul_zeta : zetaRev * zeta = hyperellipticInvAlt := by
  rw [zeta_def, zetaRev_def, hyperellipticInvAlt_def, sq]; group

private theorem pos1 : HasPositiveFactorization 1 0 tau1 :=
  isNonSepDehnTwist_tau1.hasPositiveFactorization
private theorem pos2 : HasPositiveFactorization 1 0 tau2 :=
  isNonSepDehnTwist_tau2.hasPositiveFactorization
private theorem pos3 : HasPositiveFactorization 1 0 tau3 :=
  isNonSepDehnTwist_tau3.hasPositiveFactorization
private theorem pos4 : HasPositiveFactorization 1 0 tau4 :=
  isNonSepDehnTwist_tau4.hasPositiveFactorization
private theorem pos5 : HasPositiveFactorization 1 0 tau5 :=
  isNonSepDehnTwist_tau5.hasPositiveFactorization

/-- Positive `(4, 0)` factorization of `eta`. -/
theorem hasPositiveFactorization_eta : HasPositiveFactorization 4 0 eta :=
  eta_def ▸ ((pos1.mul pos2).mul pos3).mul pos4
/-- Positive `(5, 0)` factorization of `eps`. -/
theorem hasPositiveFactorization_eps : HasPositiveFactorization 5 0 eps :=
  eps_def ▸ ((pos1.pow_two.mul pos2).mul pos3).mul pos4
/-- Positive `(5, 0)` factorization of `zeta`. -/
theorem hasPositiveFactorization_zeta : HasPositiveFactorization 5 0 zeta :=
  zeta_def ▸ (((pos1.mul pos2).mul pos3).mul pos4).mul pos5
/-- Positive `(5, 0)` factorization of `zetaRev`. -/
theorem hasPositiveFactorization_zetaRev : HasPositiveFactorization 5 0 zetaRev :=
  zetaRev_def ▸ (((pos5.mul pos4).mul pos3).mul pos2).mul pos1
/-- Positive `(6, 0)` factorization of `phi4Tilde`. -/
theorem hasPositiveFactorization_phi4Tilde : HasPositiveFactorization 6 0 phi4Tilde :=
  phi4Tilde_def ▸ (((pos5.pow_two.mul pos4).mul pos3).mul pos2).mul pos1
/-- Positive `(5, 0)` factorization of `eps3Word`. -/
theorem hasPositiveFactorization_eps3Word : HasPositiveFactorization 5 0 eps3Word :=
  eps3Word_def ▸ ((pos5.pow_two.mul pos4).mul pos3).mul pos2
/-- Positive `(10, 0)` factorization of `phiA`. -/
theorem hasPositiveFactorization_phiA : HasPositiveFactorization 10 0 phiA :=
  phiA_def ▸ hasPositiveFactorization_zetaRev.pow_two
/-- Positive `(10, 0)` factorization of `hyperellipticInv`. -/
theorem hasPositiveFactorization_hyperellipticInv :
    HasPositiveFactorization 10 0 hyperellipticInv :=
  zeta_mul_zetaRev ▸ hasPositiveFactorization_zeta.mul hasPositiveFactorization_zetaRev
/-- Positive `(10, 0)` factorization of `hyperellipticInvAlt`. -/
theorem hasPositiveFactorization_hyperellipticInvAlt :
    HasPositiveFactorization 10 0 hyperellipticInvAlt :=
  zetaRev_mul_zeta ▸ hasPositiveFactorization_zetaRev.mul hasPositiveFactorization_zeta
/-- Positive `(3, 0)` factorization of `zeta5`. -/
theorem hasPositiveFactorization_zeta5 : HasPositiveFactorization 3 0 zeta5 :=
  zeta5_def ▸ (isNonSepDehnTwist_twist1_32.hasPositiveFactorization.mul
    isNonSepDehnTwist_twist2_43.hasPositiveFactorization).mul
    isNonSepDehnTwist_twist3_54.hasPositiveFactorization

/-! ### Five Explicit Periodic Factorizations and Periodic Family Tables (`fac1`–`fac4`) -/

private theorem comm_13 : Commute tau1 tau3 := tau1_def ▸ tau3_def ▸ tau_comm (Or.inl (by decide))
private theorem comm_14 : Commute tau1 tau4 := tau1_def ▸ tau4_def ▸ tau_comm (Or.inl (by decide))
private theorem comm_15 : Commute tau1 tau5 := tau1_def ▸ tau5_def ▸ tau_comm (Or.inl (by decide))
private theorem comm_24 : Commute tau2 tau4 := tau2_def ▸ tau4_def ▸ tau_comm (Or.inl (by decide))
private theorem comm_25 : Commute tau2 tau5 := tau2_def ▸ tau5_def ▸ tau_comm (Or.inl (by decide))
private theorem comm_35 : Commute tau3 tau5 := tau3_def ▸ tau5_def ▸ tau_comm (Or.inl (by decide))
private theorem inv_braid_12 : tau1⁻¹ * tau2 * tau1 = tau2 * tau1 * tau2⁻¹ :=
  tau1_def ▸ tau2_def ▸ tau_inv_braid (Or.inr rfl)
private theorem inv_braid_23 : tau2⁻¹ * tau3 * tau2 = tau3 * tau2 * tau3⁻¹ :=
  tau2_def ▸ tau3_def ▸ tau_inv_braid (Or.inr rfl)
private theorem inv_braid_34 : tau3⁻¹ * tau4 * tau3 = tau4 * tau3 * tau4⁻¹ :=
  tau3_def ▸ tau4_def ▸ tau_inv_braid (Or.inr rfl)
private theorem inv_braid_45 : tau4⁻¹ * tau5 * tau4 = tau5 * tau4 * tau5⁻¹ :=
  tau4_def ▸ tau5_def ▸ tau_inv_braid (Or.inr rfl)
private theorem inv_braid_54 : tau5⁻¹ * tau4 * tau5 = tau4 * tau5 * tau4⁻¹ :=
  tau4_def ▸ tau5_def ▸ tau_inv_braid (Or.inl rfl)
private theorem ht_tau1 : halfTwist 0 4 * tau1 * (halfTwist 0 4)⁻¹ = tau5 :=
  tau1_def ▸ tau5_def ▸ conj_halfTwist_full_tau 0
private theorem ht_tau2 : halfTwist 0 4 * tau2 * (halfTwist 0 4)⁻¹ = tau4 :=
  tau2_def ▸ tau4_def ▸ conj_halfTwist_full_tau 1
private theorem ht_tau3 : halfTwist 0 4 * tau3 * (halfTwist 0 4)⁻¹ = tau3 :=
  tau3_def ▸ conj_halfTwist_full_tau 2
private theorem ht_tau4 : halfTwist 0 4 * tau4 * (halfTwist 0 4)⁻¹ = tau2 :=
  tau4_def ▸ tau2_def ▸ conj_halfTwist_full_tau 3
private theorem ht_tau5 : halfTwist 0 4 * tau5 * (halfTwist 0 4)⁻¹ = tau1 :=
  tau5_def ▸ tau1_def ▸ conj_halfTwist_full_tau 4

/-- Positive factorization `η⁴ = φ_{4̃} = τ₅² τ₄ τ₃ τ₂ τ₁`. -/
theorem eta_pow_four_eq : eta ^ 4 = phi4Tilde := by
  have e0 : eta = (zeta ^ 1)⁻¹ * tau1⁻¹ * zeta ^ 2 := tau1_def ▸ eta_eq_zeta_tau 0
  have e1 : eta = (zeta ^ 2)⁻¹ * tau2⁻¹ * zeta ^ 3 := tau2_def ▸ eta_eq_zeta_tau 1
  have e2 : eta = (zeta ^ 3)⁻¹ * tau3⁻¹ * zeta ^ 4 := tau3_def ▸ eta_eq_zeta_tau 2
  have e3 : eta = (zeta ^ 4)⁻¹ * tau4⁻¹ * zeta ^ 5 := tau4_def ▸ eta_eq_zeta_tau 3
  have hz5 : zeta ^ 5 = zeta⁻¹ :=
    mul_left_cancel ((pow_succ' zeta 5).symm.trans (by rw [zeta_pow_six]; group))
  have heta4 : eta ^ 4 = (zeta * tau4 * tau3 * tau2 * tau1 * zeta)⁻¹ := by
    calc eta ^ 4 = eta * eta * eta * eta := by rw [pow_succ, pow_succ, pow_succ, pow_one]
      _ = ((zeta ^ 1)⁻¹ * tau1⁻¹ * zeta ^ 2) * ((zeta ^ 2)⁻¹ * tau2⁻¹ * zeta ^ 3) *
            ((zeta ^ 3)⁻¹ * tau3⁻¹ * zeta ^ 4) * ((zeta ^ 4)⁻¹ * tau4⁻¹ * zeta ^ 5) := by
          nth_rw 1 [e0]; nth_rw 1 [e1]; nth_rw 1 [e2]; nth_rw 1 [e3]
      _ = (zeta * tau4 * tau3 * tau2 * tau1 * zeta)⁻¹ := by rw [pow_one, hz5]; group
  have hprod : phi4Tilde * (zeta * tau4 * tau3 * tau2 * tau1 * zeta) = 1 := by
    apply mul_left_cancel (a := zeta); apply mul_right_cancel (b := zeta⁻¹)
    calc zeta * (phi4Tilde * (zeta * tau4 * tau3 * tau2 * tau1 * zeta)) * zeta⁻¹
        = zeta * tau5 * (zetaRev * zeta) * (tau4 * tau3 * tau2 * tau1) := by
          rw [phi4Tilde_def, zetaRev_def, sq]; group
      _ = zeta * (tau5 * hyperellipticInv) * (tau4 * tau3 * tau2 * tau1) := by
          rw [zetaRev_mul_zeta, hyperellipticInvAlt_eq_hyperellipticInv]; group
      _ = (zeta * hyperellipticInv) * (tau5 * tau4 * tau3 * tau2 * tau1) := by
          rw [← hyperellipticInv_mul_comm tau5]; group
      _ = hyperellipticInv * (zeta * zetaRev) := by
          rw [← hyperellipticInv_mul_comm zeta, ← zetaRev_def]; group
      _ = zeta * 1 * zeta⁻¹ := by rw [zeta_mul_zetaRev, ← sq, hyperellipticInv_sq]; group
  rw [heta4]; exact (eq_inv_of_mul_eq_one_left hprod).symm
/-- Sixth power factorization `η⁶ = η Ĩ` of length `14`. -/
theorem eta_pow_six_eq : eta ^ 6 = eta * hyperellipticInvAlt := by
  rw [pow_succ', eta_pow_five_eq_hyperellipticInvAlt]
/-- Eighth power factorization `η⁸ = φ_{4̃}²` of length `12`. -/
theorem eta_pow_eight_eq : eta ^ 8 = phi4Tilde ^ 2 :=
  (pow_mul eta 4 2).trans (by rw [eta_pow_four_eq])
/-- Ninth power factorization `η⁹ = Ĩ φ_{4̃}` of length `16`. -/
theorem eta_pow_nine_eq : eta ^ 9 = hyperellipticInvAlt * phi4Tilde :=
  (pow_add eta 5 4).trans (by rw [eta_pow_five_eq_hyperellipticInvAlt, eta_pow_four_eq])

/-- Positive factorization `ε³ = τ₅² τ₄ τ₃ τ₂` derived from `ε⁴ = Ĩ` and `Ĩ² = 1`. -/
theorem eps_pow_three_eq : eps ^ 3 = eps3Word := by
  have h1 : eps ^ 3 * (hyperellipticInv * eps) = 1 := by
    calc eps ^ 3 * (hyperellipticInv * eps)
        = (eps ^ 3 * eps) * hyperellipticInv := by rw [hyperellipticInv_mul_comm eps]; group
      _ = 1 := by rw [← pow_succ, eps_pow_four_eq_hyperellipticInv, ← sq, hyperellipticInv_sq]
  have h2 : eps3Word * (hyperellipticInv * eps) = 1 := by
    apply mul_left_cancel (a := tau5⁻¹); apply mul_right_cancel (b := tau5)
    calc tau5⁻¹ * (eps3Word * (hyperellipticInv * eps)) * tau5
        = (tau5 * tau4 * tau3 * tau2) * hyperellipticInv *
            (tau1 ^ 2 * tau2 * tau3 * tau4 * tau5) := by rw [eps3Word_def, eps_def, sq]; group
      _ = hyperellipticInv * hyperellipticInvAlt := by
          rw [← hyperellipticInv_mul_comm (tau5 * tau4 * tau3 * tau2), hyperellipticInvAlt_def]
          group
      _ = tau5⁻¹ * 1 * tau5 := by
          rw [hyperellipticInvAlt_eq_hyperellipticInv, ← sq, hyperellipticInv_sq]; group
  exact mul_right_cancel (h1.trans h2.symm)
/-- Fourth power factorization `ε⁴ = Ĩ`. -/
theorem eps_pow_four_eq_hyperellipticInvAlt : eps ^ 4 = hyperellipticInvAlt := by
  rw [eps_pow_four_eq_eta_pow_five, eta_pow_five_eq_hyperellipticInvAlt]
/-- Fifth power factorization `ε⁵ = ε Ĩ` of length `15`. -/
theorem eps_pow_five_eq : eps ^ 5 = eps * hyperellipticInvAlt := by
  rw [pow_succ', eps_pow_four_eq_hyperellipticInvAlt]
/-- Sixth power factorization `ε⁶ = (τ₅² τ₄ τ₃ τ₂)²` of length `10`. -/
theorem eps_pow_six_eq : eps ^ 6 = eps3Word ^ 2 :=
  (pow_mul eps 3 2).trans (by rw [eps_pow_three_eq])
/-- Seventh power factorization `ε⁷ = (τ₅² τ₄ τ₃ τ₂) Ĩ` of length `15`. -/
theorem eps_pow_seven_eq : eps ^ 7 = eps3Word * hyperellipticInvAlt :=
  (pow_add eps 3 4).trans (by rw [eps_pow_three_eq, eps_pow_four_eq_hyperellipticInvAlt])

private theorem zeta_pow_three_braid_part1 :
    zeta ^ 3 =
      (tau1 * tau2) ^ 3 * (tau3 * tau2 * tau1 * tau4 * tau3 * tau2 * tau5 * tau4 * tau3) := by
  have c45_1 := (comm_14.mul_right comm_15).symm.eq
  have c54_12 := ((comm_15.mul_left comm_25).mul_right (comm_14.mul_left comm_24)).symm.eq
  have hcube : (tau1 * tau2) ^ 3 = (tau1 * tau2) ^ 2 * (tau1 * tau2) := pow_succ _ 2
  calc zeta ^ 3
      = tau1 * tau2 * tau3 * ((tau4 * tau5) * tau1) * tau2 * tau3 * tau4 * tau5 * zeta := by
        rw [zeta_def, pow_succ, pow_succ, pow_one]; group
    _ = tau1 * tau2 * (tau3 * tau1) * (tau4 * (tau5 * tau2)) * tau3 * tau4 * tau5 * zeta := by
        rw [c45_1]; group
    _ = tau1 * tau2 * tau1 * tau3 * (tau4 * tau2) * (tau5 * tau3) * tau4 * tau5 * zeta := by
        rw [comm_13.symm.eq, comm_25.symm.eq]; group
    _ = tau1 * tau2 * tau1 * tau3 * tau2 * tau4 * tau3 * (tau5 * tau4 * tau5) * zeta := by
        rw [comm_24.symm.eq, comm_35.symm.eq]; group
    _ = tau1 * tau2 * tau1 * tau3 * tau2 * (tau4 * tau3 * tau4) * tau5 * tau4 * zeta := by
        rw [← tau4_tau5_braid]; group
    _ = tau1 * tau2 * tau1 * (tau3 * tau2 * tau3) * tau4 * tau3 * tau5 * tau4 * zeta := by
        rw [← tau3_tau4_braid]; group
    _ = (tau1 * tau2) ^ 2 * tau3 * tau2 * tau4 * tau3 * ((tau5 * tau4) * (tau1 * tau2)) *
          tau3 * tau4 * tau5 := by rw [← tau2_tau3_braid, zeta_def, sq]; group
    _ = (tau1 * tau2) ^ 2 * tau3 * tau2 * tau4 * tau3 * tau1 * tau2 * tau5 *
          (tau4 * tau3 * tau4) * tau5 := by rw [c54_12]; group
    _ = (tau1 * tau2) ^ 2 * tau3 * tau2 * tau4 * tau3 * tau1 * tau2 * (tau5 * tau3) * tau4 *
          tau3 * tau5 := by rw [← tau3_tau4_braid]; group
    _ = (tau1 * tau2) ^ 2 * tau3 * tau2 * tau4 * tau3 * tau1 * tau2 * tau3 * tau5 * tau4 *
          (tau3 * tau5) := by rw [comm_35.symm.eq]; group
    _ = (tau1 * tau2) ^ 2 * tau3 * tau2 * tau4 * (tau3 * tau1) * tau2 * tau3 *
          (tau5 * tau4 * tau5) * tau3 := by rw [comm_35.eq]; group
    _ = (tau1 * tau2) ^ 2 * tau3 * tau2 * (tau4 * tau1) * (tau3 * tau2 * tau3) *
          tau4 * tau5 * tau4 * tau3 := by rw [comm_13.symm.eq, ← tau4_tau5_braid]; group
    _ = (tau1 * tau2) ^ 2 * tau3 * tau2 * tau1 * (tau4 * tau2) * tau3 * tau2 * tau4 *
          tau5 * tau4 * tau3 := by rw [comm_14.symm.eq, ← tau2_tau3_braid]; group
    _ = (tau1 * tau2) ^ 2 * tau3 * (tau2 * tau1 * tau2) * tau4 * tau3 * (tau2 * tau4) *
          tau5 * tau4 * tau3 := by rw [comm_24.symm.eq]; group
    _ = (tau1 * tau2) ^ 2 * (tau3 * tau1) * tau2 * (tau1 * (tau4 * tau3 * tau4)) *
          tau2 * tau5 * tau4 * tau3 := by rw [← tau1_tau2_braid, comm_24.eq]; group
    _ = (tau1 * tau2) ^ 2 * tau1 * tau3 * tau2 * (tau1 * tau3) * tau4 * tau3 * tau2 *
          tau5 * tau4 * tau3 := by rw [comm_13.symm.eq, ← tau3_tau4_braid]; group
    _ = (tau1 * tau2) ^ 2 * tau1 * (tau3 * tau2 * tau3) * tau1 * tau4 * tau3 * tau2 *
          tau5 * tau4 * tau3 := by rw [comm_13.eq]; group
    _ = (tau1 * tau2) ^ 3 * (tau3 * tau2 * tau1 * tau4 * tau3 * tau2 * tau5 * tau4 * tau3) := by
        rw [← tau2_tau3_braid, hcube, sq]; group

private theorem zeta_pow_three_braid_part2 :
    ((tau1 * tau2) ^ 3)⁻¹ * (tau3 * tau2 * tau1 * tau4 * tau3 * tau2 * tau5 * tau4 * tau3) =
      zeta5 := by
  have i1_3 := comm_13.inv_left.eq; have i2_4 := comm_24.inv_left.eq
  have i3_1 := comm_13.symm.inv_left.eq; have i3_5 := comm_35.inv_left.eq
  have i4_2 := comm_24.symm.inv_left.eq; have c3_i5 := comm_35.inv_right.eq
  have inv_b23 : tau3⁻¹ * tau2⁻¹ * tau3⁻¹ = tau2⁻¹ * tau3⁻¹ * tau2⁻¹ := by
    simpa only [mul_inv_rev, mul_assoc] using congrArg Inv.inv tau2_tau3_braid.symm
  have inv_b45 : tau4⁻¹ * tau5⁻¹ * tau4⁻¹ = tau5⁻¹ * tau4⁻¹ * tau5⁻¹ := by
    simpa only [mul_inv_rev, mul_assoc] using congrArg Inv.inv tau4_tau5_braid
  calc ((tau1 * tau2) ^ 3)⁻¹ * (tau3 * tau2 * tau1 * tau4 * tau3 * tau2 * tau5 * tau4 * tau3)
      = tau2⁻¹ * tau1⁻¹ * tau2⁻¹ * tau1⁻¹ * tau2⁻¹ * (tau1⁻¹ * tau3) * tau2 * tau1 *
          tau4 * tau3 * tau2 * tau5 * tau4 * tau3 := by rw [pow_succ, pow_succ, pow_one]; group
    _ = tau2⁻¹ * tau1⁻¹ * tau2⁻¹ * tau1⁻¹ * tau2⁻¹ * tau3 * (tau1⁻¹ * tau2 * tau1) *
          tau4 * tau3 * tau2 * tau5 * tau4 * tau3 := by rw [i1_3]; group
    _ = tau2⁻¹ * tau1⁻¹ * tau2⁻¹ * tau1⁻¹ * tau2⁻¹ * tau3 * tau2 * tau1 *
          (tau2⁻¹ * tau4) * tau3 * tau2 * tau5 * tau4 * tau3 := by rw [inv_braid_12]; group
    _ = tau2⁻¹ * tau1⁻¹ * tau2⁻¹ * tau1⁻¹ * (tau2⁻¹ * tau3 * tau2) * tau1 * tau4 *
          (tau2⁻¹ * tau3 * tau2) * tau5 * tau4 * tau3 := by rw [i2_4]; group
    _ = tau2⁻¹ * tau1⁻¹ * tau2⁻¹ * (tau1⁻¹ * tau3) * tau2 * (tau3⁻¹ * tau1) * tau4 *
          tau3 * tau2 * (tau3⁻¹ * tau5) * tau4 * tau3 := by rw [inv_braid_23]; group
    _ = tau2⁻¹ * tau1⁻¹ * tau2⁻¹ * tau3 * (tau1⁻¹ * tau2 * tau1) * (tau3⁻¹ * tau4 * tau3) *
          tau2 * tau5 * (tau3⁻¹ * tau4 * tau3) := by rw [i1_3, i3_1, i3_5]; group
    _ = tau2⁻¹ * tau1⁻¹ * tau2⁻¹ * tau3 * tau2 * tau1 * (tau2⁻¹ * tau4) * tau3 *
          (tau4⁻¹ * tau2) * tau5 * tau4 * tau3 * tau4⁻¹ := by
        rw [inv_braid_12, inv_braid_34]; group
    _ = tau2⁻¹ * tau1⁻¹ * (tau2⁻¹ * tau3 * tau2) * tau1 * tau4 * (tau2⁻¹ * tau3 * tau2) *
          (tau4⁻¹ * tau5 * tau4) * tau3 * tau4⁻¹ := by rw [i2_4, i4_2]; group
    _ = tau2⁻¹ * (tau1⁻¹ * tau3) * tau2 * (tau3⁻¹ * tau1) * tau4 * tau3 * tau2 *
          (tau3⁻¹ * tau5) * tau4 * tau5⁻¹ * tau3 * tau4⁻¹ := by
        rw [inv_braid_23, inv_braid_45]; group
    _ = tau2⁻¹ * tau3 * (tau1⁻¹ * tau2 * tau1) * tau3⁻¹ * tau4 * tau3 * tau2 * tau5 *
          tau3⁻¹ * tau4 * (tau5⁻¹ * tau3) * tau4⁻¹ := by rw [i1_3, i3_1, i3_5]; group
    _ = (tau2⁻¹ * tau3 * tau2) * tau1 * tau2⁻¹ * tau3⁻¹ * tau4 * tau3 * tau2 * tau5 *
          (tau3⁻¹ * tau4 * tau3) * tau5⁻¹ * tau4⁻¹ := by rw [inv_braid_12, ← c3_i5]; group
    _ = tau3 * tau2 * (tau3⁻¹ * tau1) * tau2⁻¹ * tau3⁻¹ * tau4 * tau3 * tau2 * tau5 *
          tau4 * tau3 * (tau4⁻¹ * tau5⁻¹ * tau4⁻¹) := by rw [inv_braid_23, inv_braid_34]; group
    _ = tau3 * tau2 * tau1 * (tau3⁻¹ * tau2⁻¹ * tau3⁻¹) * tau4 * tau3 * tau2 * tau5 *
          tau4 * (tau3 * tau5⁻¹) * tau4⁻¹ * tau5⁻¹ := by rw [i3_1, inv_b45]; group
    _ = tau3 * tau2 * tau1 * tau2⁻¹ * tau3⁻¹ * tau2⁻¹ * tau4 * tau3 * tau2 *
          (tau5 * tau4 * tau5⁻¹) * tau3 * tau4⁻¹ * tau5⁻¹ := by rw [inv_b23, c3_i5]; group
    _ = twist1_32 * ((tau2⁻¹ * tau4) * tau3 * tau2 * tau4⁻¹) * twist3_54 := by
        rw [← inv_braid_45, twist1_32_def, twist3_54_def]; group
    _ = twist1_32 * (tau4 * (tau2⁻¹ * tau3 * tau2) * tau4⁻¹) * twist3_54 := by rw [i2_4]; group
    _ = zeta5 := by rw [inv_braid_23, zeta5_def, twist2_43_def]; group

/-- Positive factorization `ζ³ = σ · 1_{32} · 2_{43} · 3_{54}` (`(d_x, δ_x) = (5, 4)`). -/
theorem zeta_pow_three_eq : zeta ^ 3 = sepTwist * zeta5 := by
  have hsep : sepTwist = (tau1 * tau2) ^ 3 * (tau1 * tau2) ^ 3 := by rw [sepTwist_def, ← pow_add]
  calc zeta ^ 3
      = (tau1 * tau2) ^ 3 * (tau3 * tau2 * tau1 * tau4 * tau3 * tau2 * tau5 * tau4 * tau3) :=
        zeta_pow_three_braid_part1
    _ = ((tau1 * tau2) ^ 3 * (tau1 * tau2) ^ 3) * (((tau1 * tau2) ^ 3)⁻¹ *
          (tau3 * tau2 * tau1 * tau4 * tau3 * tau2 * tau5 * tau4 * tau3)) := by group
    _ = sepTwist * zeta5 := by rw [← hsep, zeta_pow_three_braid_part2]
/-- Identity `ζ² (τ₅ τ₄ τ₃ τ₂ τ₁)² = 1` derived from `I² = 1` and centrality of `I`. -/
theorem zeta_sq_mul_zetaRev_sq : zeta ^ 2 * zetaRev ^ 2 = 1 := by
  calc zeta ^ 2 * zetaRev ^ 2 = zeta * (hyperellipticInv * zetaRev) := by
        rw [sq, sq, ← mul_assoc, mul_assoc zeta zeta zetaRev, zeta_mul_zetaRev]; group
    _ = (zeta * zetaRev) * hyperellipticInv := by rw [hyperellipticInv_mul_comm zetaRev]; group
    _ = 1 := by rw [zeta_mul_zetaRev, ← sq, hyperellipticInv_sq]
/-- Fourth power factorization `ζ⁴ = φ_A = (τ₅ τ₄ τ₃ τ₂ τ₁)²` of length `10`. -/
theorem zeta_pow_four_eq : zeta ^ 4 = phiA :=
  mul_left_cancel (a := zeta ^ 2)
    (by rw [← pow_add, zeta_pow_six, phiA_def, zeta_sq_mul_zetaRev_sq])
/-- Fifth power factorization `ζ⁵ = φ_A ζ` of length `15`. -/
theorem zeta_pow_five_eq : zeta ^ 5 = phiA * zeta := by rw [pow_succ, zeta_pow_four_eq]

/-- Seventh power relation `η⁷ = (τ₅ τ₄) (τ₃ τ₂ τ₁ ζ³) (τ₅ τ₄)⁻¹`. -/
theorem eta_pow_seven_eq :
    eta ^ 7 = (tau5 * tau4) * (tau3 * tau2 * tau1 * zeta ^ 3) * (tau5 * tau4)⁻¹ := by
  have heta2 : eta ^ 2 = zeta ^ 2 * (tau5 * tau4)⁻¹ := by
    have c5_123 := ((comm_15.mul_left comm_25).mul_left comm_35).symm.inv_left.eq
    calc eta ^ 2
        = (eta * tau5) * (tau5⁻¹ * (tau1 * tau2 * tau3) * tau4 * tau5) * tau5⁻¹ := by
          rw [sq, eta_def]; group
      _ = zeta * (tau1 * tau2 * tau3 * (tau5⁻¹ * tau4 * tau5)) * tau5⁻¹ := by
          rw [← zeta_eq_eta_mul_tau5, c5_123]; group
      _ = zeta ^ 2 * (tau5 * tau4)⁻¹ := by rw [inv_braid_54, zeta_def, sq]; group
  have hI : hyperellipticInvAlt = (tau5 * tau4) * tau3 * tau2 * tau1 * zeta := by
    rw [hyperellipticInvAlt_def, zeta_def, sq]; group
  calc eta ^ 7 = eta ^ 5 * eta ^ 2 := by rw [← pow_add]
    _ = ((tau5 * tau4) * tau3 * tau2 * tau1 * zeta) * (zeta ^ 2 * (tau5 * tau4)⁻¹) := by
        rw [eta_pow_five_eq_hyperellipticInvAlt, hI, heta2]
    _ = (tau5 * tau4) * (tau3 * tau2 * tau1 * zeta ^ 3) * (tau5 * tau4)⁻¹ := by
        rw [pow_succ']; group
/-- `η⁷` is conjugate to `τ₃ τ₂ τ₁ σ ζ₅` (six non-separating twists and one separating twist). -/
theorem isConj_eta_pow_seven : IsConj (tau3 * tau2 * tau1 * sepTwist * zeta5) (eta ^ 7) := by
  rw [isConj_iff]; refine ⟨tau5 * tau4, ?_⟩; rw [eta_pow_seven_eq, zeta_pow_three_eq]; group

/-- Expression `φ₄ = (τ₃ η) ζ² (τ₃ η)⁻¹ I` for `φ₄ = τ₁ τ₂ τ₄⁻¹ τ₅⁻¹`. -/
theorem phi4_eq_conj_zeta_sq_mul_I :
    phi4 = (tau3 * eta) * zeta ^ 2 * (tau3 * eta)⁻¹ * hyperellipticInv := by
  have hinv : tau4⁻¹ * tau5⁻¹ = tau3 * tau2 * tau1 * zeta * hyperellipticInv := by
    have hzI : zetaRev * (zeta * hyperellipticInv) = 1 := by
      rw [← mul_assoc, zetaRev_mul_zeta, hyperellipticInvAlt_eq_hyperellipticInv, ← sq,
        hyperellipticInv_sq]
    calc tau4⁻¹ * tau5⁻¹ = (tau3 * tau2 * tau1) * zetaRev⁻¹ := by rw [zetaRev_def]; group
      _ = tau3 * tau2 * tau1 * zeta * hyperellipticInv := by
          rw [inv_eq_iff_mul_eq_one.mpr hzI]; group
  have h12 : tau1 * tau2 = zeta * tau5⁻¹ * tau4⁻¹ * tau3⁻¹ := by rw [zeta_def]; group
  have hs2 : zeta * tau2 = tau3 * zeta :=
    tau2_def ▸ tau3_def ▸ (tau_mul_zeta_of_gt (i := 2) (by omega) (by omega)).symm
  have hs3 : tau4⁻¹ * zeta = zeta * tau3⁻¹ := by
    have h := tau4_def ▸ tau3_def ▸ tau_mul_zeta_of_gt (i := 3) (by omega) (by omega)
    calc tau4⁻¹ * zeta = tau4⁻¹ * (zeta * tau3) * tau3⁻¹ := by group
      _ = zeta * tau3⁻¹ := by rw [← h]; group
  have ht1z : tau1 * zeta = zeta ^ 2 * eta⁻¹ := by
    simpa only [Fin.val_zero, zero_add, pow_one, ← tau1_def] using tau_mul_zeta_pow_self 0
  have hzeta5 : zeta * tau5⁻¹ = eta := by rw [zeta_eq_eta_mul_tau5]; group
  calc phi4
      = zeta * tau5⁻¹ * (tau4⁻¹ * tau2) * tau1 * zeta * hyperellipticInv := by
        rw [phi4_def, mul_assoc (tau1 * tau2), h12, hinv]; group
    _ = zeta * (tau5⁻¹ * tau2) * (tau4⁻¹ * tau1) * zeta * hyperellipticInv := by
        rw [comm_24.symm.inv_left.eq]; group
    _ = (zeta * tau2) * tau5⁻¹ * tau1 * (tau4⁻¹ * zeta) * hyperellipticInv := by
        rw [comm_25.symm.inv_left.eq, comm_14.symm.inv_left.eq]; group
    _ = tau3 * (zeta * tau5⁻¹) * (tau1 * zeta) * tau3⁻¹ * hyperellipticInv := by
        rw [hs2, hs3]; group
    _ = (tau3 * eta) * zeta ^ 2 * (tau3 * eta)⁻¹ * hyperellipticInv := by
        rw [hzeta5, ht1z]; group
/-- Square relation `φ₄² = (τ₃ η) φ_A (τ₃ η)⁻¹`. -/
theorem phi4_sq_eq_conj_phiA : phi4 ^ 2 = (tau3 * eta) * phiA * (tau3 * eta)⁻¹ := by
  let c := (tau3 * eta) * zeta ^ 2 * (tau3 * eta)⁻¹
  calc phi4 ^ 2 = c * (hyperellipticInv * c) * hyperellipticInv := by
        rw [sq, phi4_eq_conj_zeta_sq_mul_I]; dsimp [c]; group
    _ = c * c * hyperellipticInv ^ 2 := by rw [hyperellipticInv_mul_comm c, sq]; group
    _ = (tau3 * eta) * (zeta ^ 2 * zeta ^ 2) * (tau3 * eta)⁻¹ := by
        rw [hyperellipticInv_sq, mul_one]; dsimp [c]; group
    _ = (tau3 * eta) * phiA * (tau3 * eta)⁻¹ := by rw [← pow_add, zeta_pow_four_eq]
/-- Cube relation `φ₄³ = I`. -/
theorem phi4_pow_three_eq_I : phi4 ^ 3 = hyperellipticInv := by
  calc phi4 ^ 3 = ((tau3 * eta) * zeta ^ 4 * (tau3 * eta)⁻¹) *
        ((tau3 * eta) * zeta ^ 2 * (tau3 * eta)⁻¹ * hyperellipticInv) := by
        rw [pow_succ, phi4_sq_eq_conj_phiA, ← zeta_pow_four_eq, phi4_eq_conj_zeta_sq_mul_I]
    _ = (tau3 * eta) * (zeta ^ 4 * zeta ^ 2) * (tau3 * eta)⁻¹ * hyperellipticInv := by group
    _ = hyperellipticInv := by rw [← pow_add, zeta_pow_six]; group
/-- Order-6 relation `φ₄⁶ = 1`. -/
@[simp] theorem phi4_pow_six_eq_one : phi4 ^ 6 = 1 :=
  (pow_mul phi4 3 2).trans (by rw [phi4_pow_three_eq_I, hyperellipticInv_sq])
/-- Positive factorization conjugate form `φ₄ = (τ₃ η) (ζ³ · ζ_rev) (τ₃ η)⁻¹` (`(10, 9)`). -/
theorem phi4_eq_conj_zeta_cube_zetaRev :
    phi4 = (tau3 * eta) * (zeta ^ 3 * zetaRev) * (tau3 * eta)⁻¹ := by
  calc phi4 = (tau3 * eta) * zeta ^ 2 * ((tau3 * eta)⁻¹ * hyperellipticInv) := by
        rw [phi4_eq_conj_zeta_sq_mul_I]; group
    _ = (tau3 * eta) * (zeta ^ 2 * (zeta * zetaRev)) * (tau3 * eta)⁻¹ := by
        rw [← hyperellipticInv_mul_comm (tau3 * eta)⁻¹, ← zeta_mul_zetaRev]; group
    _ = (tau3 * eta) * (zeta ^ 3 * zetaRev) * (tau3 * eta)⁻¹ := by rw [pow_succ]; group
/-- Conjugation by `halfTwist 0 4` maps `φ₄` to `φ₄⁻¹`. -/
theorem conj_halfTwist_full_phi4 : halfTwist 0 4 * phi4 * (halfTwist 0 4)⁻¹ = phi4⁻¹ := by
  calc halfTwist 0 4 * phi4 * (halfTwist 0 4)⁻¹
      = (halfTwist 0 4 * tau1 * (halfTwist 0 4)⁻¹) * (halfTwist 0 4 * tau2 * (halfTwist 0 4)⁻¹) *
          (halfTwist 0 4 * tau4 * (halfTwist 0 4)⁻¹)⁻¹ *
          (halfTwist 0 4 * tau5 * (halfTwist 0 4)⁻¹)⁻¹ := by rw [phi4_def]; group
    _ = phi4⁻¹ := by rw [ht_tau1, ht_tau2, ht_tau4, ht_tau5, phi4_def]; group
/-- `φ₄⁻¹` is conjugate to `φ₄` via `halfTwist 0 4`. -/
theorem isConj_phi4_inv_phi4 : IsConj phi4⁻¹ phi4 :=
  (isConj_iff.mpr ⟨halfTwist 0 4, conj_halfTwist_full_phi4⟩).symm
/-- Fifth power `φ₄⁵` equals `φ₄⁻¹`. -/
theorem phi4_pow_five_eq_inv : phi4 ^ 5 = phi4⁻¹ := by
  apply mul_left_cancel (a := phi4); rw [← pow_succ', phi4_pow_six_eq_one, mul_inv_cancel]
/-- `φ₄⁵` is conjugate to `φ₄`. -/
theorem isConj_phi4_pow_five_phi4 : IsConj (phi4 ^ 5) phi4 :=
  phi4_pow_five_eq_inv ▸ isConj_phi4_inv_phi4
/-- Fourth power `φ₄⁴` equals `(φ₄⁻¹)²` and is conjugate to `φ₄²`. -/
theorem isConj_phi4_pow_four_sq : IsConj (phi4 ^ 4) (phi4 ^ 2) := by
  have hp4 : phi4 ^ 4 = (phi4⁻¹) ^ 2 :=
    mul_left_cancel (a := phi4 ^ 2)
      ((pow_add phi4 2 4).symm.trans (by rw [phi4_pow_six_eq_one, sq, sq]; group))
  rw [hp4]; refine (isConj_iff.mpr ⟨halfTwist 0 4, ?_⟩).symm
  calc halfTwist 0 4 * phi4 ^ 2 * (halfTwist 0 4)⁻¹
      = (halfTwist 0 4 * phi4 * (halfTwist 0 4)⁻¹) ^ 2 := by rw [sq, sq]; group
    _ = (phi4⁻¹) ^ 2 := by rw [conj_halfTwist_full_phi4]

/-- Positive `(3, 1)` factorization of `ζ³` matching `(d_x, δ_x) = (5, 4)`. -/
theorem hasPositiveFactorization_zeta_cube : HasPositiveFactorization 3 1 (zeta ^ 3) := by
  rw [zeta_pow_three_eq]
  simpa using hasPositiveFactorization_sepTwist.mul hasPositiveFactorization_zeta5
/-- Positive `(6, 1)` factorization of `η⁷` matching `(d_x, δ_x) = (8, 7)`. -/
theorem hasPositiveFactorization_eta_pow_seven : HasPositiveFactorization 6 1 (eta ^ 7) := by
  rw [← hasPositiveFactorization_iff_of_isConj isConj_eta_pow_seven]
  simpa [mul_assoc] using (((pos3.mul pos2).mul pos1).mul hasPositiveFactorization_sepTwist).mul
    hasPositiveFactorization_zeta5
/-- Positive `(8, 1)` factorization of `φ₄` matching `(d_x, δ_x) = (10, 9)`. -/
theorem hasPositiveFactorization_phi4 : HasPositiveFactorization 8 1 phi4 :=
  phi4_eq_conj_zeta_cube_zetaRev ▸
    (hasPositiveFactorization_zeta_cube.mul hasPositiveFactorization_zetaRev).conj (tau3 * eta)
/-- Positive `(8, 1)` factorization of `φ₄⁻¹` matching `(d_x, δ_x) = (10, 9)`. -/
theorem hasPositiveFactorization_phi4_inv : HasPositiveFactorization 8 1 phi4⁻¹ :=
  (hasPositiveFactorization_iff_of_isConj isConj_phi4_inv_phi4).mpr hasPositiveFactorization_phi4

/-- Complete `(n, m)` positive factorization counts for all ten powers in the `η` family. -/
theorem eta_family_positive_factorizations :
    HasPositiveFactorization 4 0 eta ∧ HasPositiveFactorization 8 0 (eta ^ 2) ∧
      HasPositiveFactorization 12 0 (eta ^ 3) ∧ HasPositiveFactorization 6 0 (eta ^ 4) ∧
      HasPositiveFactorization 10 0 (eta ^ 5) ∧ HasPositiveFactorization 14 0 (eta ^ 6) ∧
      HasPositiveFactorization 6 1 (eta ^ 7) ∧ HasPositiveFactorization 12 0 (eta ^ 8) ∧
      HasPositiveFactorization 16 0 (eta ^ 9) ∧ HasPositiveFactorization 0 0 (eta ^ 10) :=
  ⟨hasPositiveFactorization_eta, hasPositiveFactorization_eta.pow 2,
    hasPositiveFactorization_eta.pow 3, eta_pow_four_eq ▸ hasPositiveFactorization_phi4Tilde,
    eta_pow_five_eq_hyperellipticInvAlt ▸ hasPositiveFactorization_hyperellipticInvAlt,
    eta_pow_six_eq ▸ hasPositiveFactorization_eta.mul hasPositiveFactorization_hyperellipticInvAlt,
    hasPositiveFactorization_eta_pow_seven,
    eta_pow_eight_eq ▸ hasPositiveFactorization_phi4Tilde.pow_two,
    eta_pow_nine_eq ▸
      hasPositiveFactorization_hyperellipticInvAlt.mul hasPositiveFactorization_phi4Tilde,
    eta_pow_ten_eq_one ▸ HasPositiveFactorization.one⟩
/-- Complete `(n, m)` positive factorization counts for all eight powers in the `ε` family. -/
theorem eps_family_positive_factorizations :
    HasPositiveFactorization 5 0 eps ∧ HasPositiveFactorization 10 0 (eps ^ 2) ∧
      HasPositiveFactorization 5 0 (eps ^ 3) ∧ HasPositiveFactorization 10 0 (eps ^ 4) ∧
      HasPositiveFactorization 15 0 (eps ^ 5) ∧ HasPositiveFactorization 10 0 (eps ^ 6) ∧
      HasPositiveFactorization 15 0 (eps ^ 7) ∧ HasPositiveFactorization 0 0 (eps ^ 8) :=
  ⟨hasPositiveFactorization_eps, hasPositiveFactorization_eps.pow 2,
    eps_pow_three_eq ▸ hasPositiveFactorization_eps3Word,
    eps_pow_four_eq_hyperellipticInvAlt ▸ hasPositiveFactorization_hyperellipticInvAlt,
    eps_pow_five_eq ▸ hasPositiveFactorization_eps.mul hasPositiveFactorization_hyperellipticInvAlt,
    eps_pow_six_eq ▸ hasPositiveFactorization_eps3Word.pow_two,
    eps_pow_seven_eq ▸
      hasPositiveFactorization_eps3Word.mul hasPositiveFactorization_hyperellipticInvAlt,
    eps_pow_eight_eq_one ▸ HasPositiveFactorization.one⟩
/-- Complete `(n, m)` positive factorization counts for all six powers in the `ζ` family. -/
theorem zeta_family_positive_factorizations :
    HasPositiveFactorization 5 0 zeta ∧ HasPositiveFactorization 10 0 (zeta ^ 2) ∧
      HasPositiveFactorization 3 1 (zeta ^ 3) ∧ HasPositiveFactorization 10 0 (zeta ^ 4) ∧
      HasPositiveFactorization 15 0 (zeta ^ 5) ∧ HasPositiveFactorization 0 0 (zeta ^ 6) :=
  ⟨hasPositiveFactorization_zeta, hasPositiveFactorization_zeta.pow 2,
    hasPositiveFactorization_zeta_cube, zeta_pow_four_eq ▸ hasPositiveFactorization_phiA,
    zeta_pow_five_eq ▸ hasPositiveFactorization_phiA.mul hasPositiveFactorization_zeta,
    zeta_pow_six ▸ HasPositiveFactorization.one⟩
/-- Complete `(n, m)` positive factorization counts for all six powers in the `φ₄` family. -/
theorem phi4_family_positive_factorizations :
    HasPositiveFactorization 8 1 phi4 ∧ HasPositiveFactorization 10 0 (phi4 ^ 2) ∧
      HasPositiveFactorization 10 0 (phi4 ^ 3) ∧ HasPositiveFactorization 10 0 (phi4 ^ 4) ∧
      HasPositiveFactorization 8 1 (phi4 ^ 5) ∧ HasPositiveFactorization 0 0 (phi4 ^ 6) := by
  have hsq : HasPositiveFactorization 10 0 (phi4 ^ 2) :=
    phi4_sq_eq_conj_phiA ▸ hasPositiveFactorization_phiA.conj (tau3 * eta)
  exact ⟨hasPositiveFactorization_phi4, hsq,
    phi4_pow_three_eq_I ▸ hasPositiveFactorization_hyperellipticInv,
    (hasPositiveFactorization_iff_of_isConj isConj_phi4_pow_four_sq).mpr hsq,
    (hasPositiveFactorization_iff_of_isConj isConj_phi4_pow_five_phi4).mpr
      hasPositiveFactorization_phi4,
    phi4_pow_six_eq_one ▸ HasPositiveFactorization.one⟩

/-! ### Singular Configurations and Undeformable `I_4` Degenerations -/

/-- Singular configuration decompositions of `ζ` into `η τ₅` and `(τ₁ τ₂) τ₃ τ₄ τ₅`. -/
theorem zeta_singular_configurations :
    zeta = eta * tau5 ∧ zeta = (tau1 * tau2) * tau3 * tau4 * tau5 :=
  ⟨zeta_eq_eta_mul_tau5, zeta_def⟩
/-- Singular configuration decompositions of `ζ²` into `ζ · ζ` and `η τ₅ η τ₅`. -/
theorem zeta_sq_singular_configurations :
    zeta ^ 2 = zeta * zeta ∧ zeta ^ 2 = eta * tau5 * eta * tau5 :=
  ⟨sq zeta, by rw [sq, zeta_eq_eta_mul_tau5, ← mul_assoc]⟩

/-- Any factorization word containing four occurrences of `g` is Hurwitz equivalent to a word
beginning with four adjacent `g` factors (`I_4` singularity). -/
theorem hurwitzEquiv_collect_four {G : Type*} [Group G] (g : G) (u₀ u₁ u₂ u₃ u₄ : List G) :
    ∃ rest : List G,
      HurwitzEquiv (u₀ ++ g :: (u₁ ++ g :: (u₂ ++ g :: (u₃ ++ g :: u₄))))
        (g :: g :: g :: g :: rest) := by
  have m0 := HurwitzEquiv.move_left_list [] u₀ g (u₁ ++ g :: (u₂ ++ g :: (u₃ ++ g :: u₄)))
  have m1 := HurwitzEquiv.move_left_list [g] (globalConj g⁻¹ u₀ ++ u₁) g
    (u₂ ++ g :: (u₃ ++ g :: u₄))
  have m2 := HurwitzEquiv.move_left_list [g, g]
    (globalConj g⁻¹ (globalConj g⁻¹ u₀ ++ u₁) ++ u₂) g (u₃ ++ g :: u₄)
  have m3 := HurwitzEquiv.move_left_list [g, g, g]
    (globalConj g⁻¹ (globalConj g⁻¹ (globalConj g⁻¹ u₀ ++ u₁) ++ u₂) ++ u₃) g u₄
  simp only [List.nil_append, List.cons_append, List.append_assoc] at m0 m1 m2 m3
  exact ⟨_, ((m0.trans m1).trans m2).trans m3⟩

/-- Undeformable `I_4` configuration `(8, 6)`: `ε Ĩ` contains four `tau1` factors. -/
theorem i4_config_8_6 :
    let idx : List (Fin 5) := [0, 0, 1, 2, 3, 4, 3, 2, 1, 0, 0, 1, 2, 3, 4]
    (idx.map tau).prod = eps * hyperellipticInvAlt ∧ idx.count 0 = 4 ∧
      ∃ rest, HurwitzEquiv (idx.map tau) (tau1 :: tau1 :: tau1 :: tau1 :: rest) := by
  refine ⟨?_, rfl, ?_⟩
  · simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
      eps_def, hyperellipticInvAlt_def, tau1_def, tau2_def, tau3_def, tau4_def, tau5_def, sq]
    group
  · simpa [tau1_def] using
      hurwitzEquiv_collect_four (tau 0) [] [] [tau 1, tau 2, tau 3, tau 4, tau 3, tau 2, tau 1]
        [] [tau 1, tau 2, tau 3, tau 4]
/-- Undeformable `I_4` configuration `(10, 4)`: `η³` rewrites to four `tau3` factors. -/
theorem i4_config_10_4 :
    let idx : List (Fin 5) := [0, 1, 2, 3, 0, 1, 2, 0, 1, 2, 3, 2]
    eta ^ 3 =
        tau1 * tau2 * tau3 * tau4 * tau1 * tau2 * tau3 * tau1 * tau2 * tau3 * tau4 * tau3 ∧
      (idx.map tau).prod = eta ^ 3 ∧ idx.count 2 = 4 ∧
      ∃ rest, HurwitzEquiv (idx.map tau) (tau3 :: tau3 :: tau3 :: tau3 :: rest) := by
  have c4_12 := (comm_14.mul_left comm_24).symm.eq
  have heq : eta ^ 3 =
      tau1 * tau2 * tau3 * tau4 * tau1 * tau2 * tau3 * tau1 * tau2 * tau3 * tau4 * tau3 := by
    calc eta ^ 3
        = tau1 * tau2 * tau3 * tau4 * tau1 * tau2 * tau3 * (tau4 * (tau1 * tau2)) *
            tau3 * tau4 := by rw [eta_def, pow_succ, pow_succ, pow_one]; group
      _ = tau1 * tau2 * tau3 * tau4 * tau1 * tau2 * tau3 * tau1 * tau2 *
            (tau4 * tau3 * tau4) := by rw [c4_12]; group
      _ = tau1 * tau2 * tau3 * tau4 * tau1 * tau2 * tau3 * tau1 * tau2 * tau3 * tau4 * tau3 := by
          rw [← tau3_tau4_braid]; group
  refine ⟨heq, ?_, rfl, ?_⟩
  · rw [heq]; simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
      tau1_def, tau2_def, tau3_def, tau4_def]; group
  · simpa [tau3_def] using
      hurwitzEquiv_collect_four (tau 2) [tau 0, tau 1] [tau 3, tau 0, tau 1] [tau 0, tau 1]
        [tau 3] []
/-- Undeformable `I_4` configuration `(5, 3)`: `φ_{4̃}²` conjugates via `halfTwist 0 4` to
`(τ₁² τ₂ τ₃ τ₄ τ₅)²` with four `tau1` factors. -/
theorem i4_config_5_3 :
    let idx : List (Fin 5) := [0, 0, 1, 2, 3, 4, 0, 0, 1, 2, 3, 4]
    halfTwist 0 4 * phi4Tilde ^ 2 * (halfTwist 0 4)⁻¹ =
        (tau1 ^ 2 * tau2 * tau3 * tau4 * tau5) ^ 2 ∧
      IsConj (phi4Tilde ^ 2) ((tau1 ^ 2 * tau2 * tau3 * tau4 * tau5) ^ 2) ∧
      (idx.map tau).prod = (tau1 ^ 2 * tau2 * tau3 * tau4 * tau5) ^ 2 ∧ idx.count 0 = 4 := by
  have hsingle : halfTwist 0 4 * phi4Tilde * (halfTwist 0 4)⁻¹ =
      tau1 ^ 2 * tau2 * tau3 * tau4 * tau5 := by
    calc halfTwist 0 4 * phi4Tilde * (halfTwist 0 4)⁻¹
        = (halfTwist 0 4 * tau5 * (halfTwist 0 4)⁻¹) ^ 2 *
            (halfTwist 0 4 * tau4 * (halfTwist 0 4)⁻¹) *
            (halfTwist 0 4 * tau3 * (halfTwist 0 4)⁻¹) *
            (halfTwist 0 4 * tau2 * (halfTwist 0 4)⁻¹) *
            (halfTwist 0 4 * tau1 * (halfTwist 0 4)⁻¹) := by rw [phi4Tilde_def, sq, sq]; group
      _ = tau1 ^ 2 * tau2 * tau3 * tau4 * tau5 := by
          rw [ht_tau5, ht_tau4, ht_tau3, ht_tau2, ht_tau1]
  have hsq : halfTwist 0 4 * phi4Tilde ^ 2 * (halfTwist 0 4)⁻¹ =
      (tau1 ^ 2 * tau2 * tau3 * tau4 * tau5) ^ 2 := by
    calc halfTwist 0 4 * phi4Tilde ^ 2 * (halfTwist 0 4)⁻¹
        = (halfTwist 0 4 * phi4Tilde * (halfTwist 0 4)⁻¹) ^ 2 := by rw [sq, sq]; group
      _ = (tau1 ^ 2 * tau2 * tau3 * tau4 * tau5) ^ 2 := by rw [hsingle]
  refine ⟨hsq, isConj_iff.mpr ⟨halfTwist 0 4, hsq⟩, ?_, rfl⟩
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
    tau1_def, tau2_def, tau3_def, tau4_def, tau5_def, sq]; group
/-- Undeformable `I_4` configuration `(4, 2)`: `ε² = (τ₁² τ₂ τ₃ τ₄)²` with four `tau1` factors. -/
theorem i4_config_4_2 :
    let idx : List (Fin 5) := [0, 0, 1, 2, 3, 0, 0, 1, 2, 3]
    eps ^ 2 = (tau1 ^ 2 * tau2 * tau3 * tau4) ^ 2 ∧
      (idx.map tau).prod = eps ^ 2 ∧ idx.count 0 = 4 := by
  refine ⟨by rw [eps_def], ?_, rfl⟩
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, eps_def,
    tau1_def, tau2_def, tau3_def, tau4_def, sq]; group
/-- Undeformable `(2, 2)` configuration: conjugacy of `I` to `τ₂ τ₁² τ₂ τ₃ τ₄ τ₅² τ₄ τ₃` and
chain grouping squares of five positive Dehn twists. -/
theorem i4_config_2_2_chain :
    IsConj hyperellipticInv (tau2 * tau1 ^ 2 * tau2 * tau3 * tau4 * tau5 ^ 2 * tau4 * tau3) ∧
      tau2 * tau1 ^ 2 * tau2 * tau3 * tau4 * tau5 ^ 2 * tau4 * tau3 =
        (tau2 * tau1 * tau2⁻¹) ^ 2 * tau2 ^ 2 * tau3 * tau4 * tau5 ^ 2 * tau4 * tau3 ∧
      (tau2 * tau1 * tau2⁻¹) ^ 2 * tau2 ^ 2 * tau3 * tau4 * tau5 ^ 2 * tau4 * tau3 =
        (tau2 * tau1 * tau2⁻¹) ^ 2 * tau2 ^ 2 * tau3 *
          (tau4 * tau5 * tau4⁻¹) ^ 2 * tau4 ^ 2 * tau3 ∧
      (tau2 * tau1 * tau2⁻¹) ^ 2 * tau2 ^ 2 * tau3 *
          (tau4 * tau5 * tau4⁻¹) ^ 2 * tau4 ^ 2 * tau3 =
        (tau2 * tau1 * tau2⁻¹) ^ 2 * tau2 ^ 2 *
          ((tau3 * tau4) * tau5 * (tau3 * tau4)⁻¹) ^ 2 *
          (tau3 * tau4 * tau3⁻¹) ^ 2 * tau3 ^ 2 := by
  refine ⟨isConj_iff.mpr ⟨tau2 * tau1, ?_⟩, by simp only [sq]; group,
    by simp only [sq]; group, by simp only [sq]; group⟩
  rw [hyperellipticInv_def, sq, sq]; group
/-- Word-level `HurwitzEquiv` for the `(2, 2)` configuration into five adjacent twist squares. -/
theorem i4_config_2_2_hurwitzEquiv :
    HurwitzEquiv [tau2, tau1, tau1, tau2, tau3, tau4, tau5, tau5, tau4, tau3]
      [tau2 * tau1 * tau2⁻¹, tau2 * tau1 * tau2⁻¹, tau2, tau2,
        (tau3 * tau4) * tau5 * (tau3 * tau4)⁻¹, (tau3 * tau4) * tau5 * (tau3 * tau4)⁻¹,
        tau3 * tau4 * tau3⁻¹, tau3 * tau4 * tau3⁻¹, tau3, tau3] := by
  have s1 := HurwitzEquiv.move_right_list [] tau2 [tau1, tau1]
    [tau2, tau3, tau4, tau5, tau5, tau4, tau3]
  have s2 := HurwitzEquiv.move_right_list
    [tau2 * tau1 * tau2⁻¹, tau2 * tau1 * tau2⁻¹, tau2, tau2, tau3] tau4 [tau5, tau5] [tau4, tau3]
  have s3 := HurwitzEquiv.move_right_list
    [tau2 * tau1 * tau2⁻¹, tau2 * tau1 * tau2⁻¹, tau2, tau2]
    tau3 [tau4 * tau5 * tau4⁻¹, tau4 * tau5 * tau4⁻¹, tau4, tau4] [tau3]
  simp only [globalConj_def, List.map_cons, List.map_nil, List.nil_append, List.cons_append]
    at s1 s2 s3
  have hc : tau3 * (tau4 * tau5 * tau4⁻¹) * tau3⁻¹ = (tau3 * tau4) * tau5 * (tau3 * tau4)⁻¹ := by
    group
  rw [hc] at s3; exact (s1.trans s2).trans s3

/-! ### Global Seiberg–Witten Identity Factorizations (`gl1_row_1`–`gl1_row_10`) -/

/-- Type `(20, 0)` global identity factorization `I² = 1`. -/
theorem global_type_20_0 :
    hyperellipticInv * hyperellipticInv = 1 ∧
      HasPositiveFactorization 20 0 (hyperellipticInv * hyperellipticInv) :=
  ⟨by rw [← sq, hyperellipticInv_sq],
    hasPositiveFactorization_hyperellipticInv.mul hasPositiveFactorization_hyperellipticInv⟩
/-- Explicit `(18, 1)` positive factorization word for `η⁷ · η³ = 1`. -/
theorem global_type_18_1 :
    ((tau5 * tau4) * (tau3 * tau2 * tau1 * sepTwist * zeta5) * (tau5 * tau4)⁻¹) * eta ^ 3 = 1 ∧
      eta ^ 7 * eta ^ 3 = 1 ∧
      HasPositiveFactorization 18 1
        (((tau5 * tau4) * (tau3 * tau2 * tau1 * sepTwist * zeta5) * (tau5 * tau4)⁻¹) *
          eta ^ 3) := by
  have heq : (tau5 * tau4) * (tau3 * tau2 * tau1 * sepTwist * zeta5) * (tau5 * tau4)⁻¹ =
      eta ^ 7 := by rw [eta_pow_seven_eq, zeta_pow_three_eq]; group
  have hid : eta ^ 7 * eta ^ 3 = 1 := by rw [← pow_add, eta_pow_ten_eq_one]
  exact ⟨heq.symm ▸ hid, hid,
    heq.symm ▸ hasPositiveFactorization_eta_pow_seven.mul (hasPositiveFactorization_eta.pow 3)⟩
/-- Type `(16, 2)` global identity factorization `φ₄ · φ₄⁻¹ = 1`. -/
theorem global_type_16_2 :
    phi4 * phi4⁻¹ = 1 ∧ HasPositiveFactorization 8 1 phi4 ∧ HasPositiveFactorization 8 1 phi4⁻¹ :=
  ⟨mul_inv_cancel phi4, hasPositiveFactorization_phi4, hasPositiveFactorization_phi4_inv⟩
/-- Move 1 for global identity factorizations: `ζ² · (τ₅ τ₄ τ₃ τ₂ τ₁)² = 1`. -/
theorem global_move_1 : zeta ^ 2 * zetaRev ^ 2 = 1 := zeta_sq_mul_zetaRev_sq
/-- Move 2 for global identity factorizations: `ε² · (τ₅² τ₄ τ₃ τ₂)² = 1`. -/
theorem global_move_2 : eps ^ 2 * eps3Word ^ 2 = 1 := by
  rw [← eps_pow_six_eq, ← pow_add, eps_pow_eight_eq_one]

/-- Global `(20, 0)` identity pairing `ε` (`(5, 0)`) with `ε · (τ₅² τ₄ τ₃ τ₂)²` (`(15, 0)`). -/
theorem gl1_row_1 :
    (tau1 ^ 2 * tau2 * tau3 * tau4) *
        (tau1 ^ 2 * tau2 * tau3 * tau4 * (tau5 ^ 2 * tau4 * tau3 * tau2) ^ 2) = 1 ∧
      HasPositiveFactorization 5 0 (tau1 ^ 2 * tau2 * tau3 * tau4) ∧
      HasPositiveFactorization 15 0
        (tau1 ^ 2 * tau2 * tau3 * tau4 * (tau5 ^ 2 * tau4 * tau3 * tau2) ^ 2) := by
  rw [← eps_def, ← eps3Word_def]
  exact ⟨by rw [← mul_assoc, ← sq, global_move_2], hasPositiveFactorization_eps,
    hasPositiveFactorization_eps.mul hasPositiveFactorization_eps3Word.pow_two⟩
/-- Global `(20, 0)` identity pairing `η` (`(4, 0)`) with `φ_{4̃} · I` (`(16, 0)`). -/
theorem gl1_row_2 :
    (tau1 * tau2 * tau3 * tau4) * (tau5 ^ 2 * tau4 * tau3 * tau2 * tau1 * hyperellipticInv) = 1 ∧
      HasPositiveFactorization 4 0 (tau1 * tau2 * tau3 * tau4) ∧
      HasPositiveFactorization 16 0 (tau5 ^ 2 * tau4 * tau3 * tau2 * tau1 * hyperellipticInv) := by
  rw [← eta_def, ← phi4Tilde_def]
  exact ⟨by rw [← eta_pow_four_eq, ← eta_pow_five_eq_hyperellipticInv, ← mul_assoc, ← pow_succ',
    ← pow_add, eta_pow_ten_eq_one], hasPositiveFactorization_eta,
    hasPositiveFactorization_phi4Tilde.mul hasPositiveFactorization_hyperellipticInv⟩
/-- Global `(20, 0)` identity pairing `ζ` (`(5, 0)`) with `ζ_rev · I` (`(15, 0)`). -/
theorem gl1_row_3 :
    (tau1 * tau2 * tau3 * tau4 * tau5) *
        (tau5 * tau4 * tau3 * tau2 * tau1 * hyperellipticInv) = 1 ∧
      HasPositiveFactorization 5 0 (tau1 * tau2 * tau3 * tau4 * tau5) ∧
      HasPositiveFactorization 15 0 (tau5 * tau4 * tau3 * tau2 * tau1 * hyperellipticInv) := by
  rw [← zeta_def, ← zetaRev_def]
  exact ⟨by rw [← mul_assoc, zeta_mul_zetaRev, ← sq, hyperellipticInv_sq],
    hasPositiveFactorization_zeta,
    hasPositiveFactorization_zetaRev.mul hasPositiveFactorization_hyperellipticInv⟩
/-- Global `(20, 0)` identity pairing `φ_{4̃}` (`(6, 0)`) with `I · η` (`(14, 0)`). -/
theorem gl1_row_4 :
    (tau5 ^ 2 * tau4 * tau3 * tau2 * tau1) *
        (hyperellipticInv * (tau1 * tau2 * tau3 * tau4)) = 1 ∧
      HasPositiveFactorization 6 0 (tau5 ^ 2 * tau4 * tau3 * tau2 * tau1) ∧
      HasPositiveFactorization 14 0 (hyperellipticInv * (tau1 * tau2 * tau3 * tau4)) := by
  rw [← phi4Tilde_def, ← eta_def]
  exact ⟨by rw [← eta_pow_four_eq, ← eta_pow_five_eq_hyperellipticInv, ← pow_succ, ← pow_add,
    eta_pow_ten_eq_one], hasPositiveFactorization_phi4Tilde,
    hasPositiveFactorization_hyperellipticInv.mul hasPositiveFactorization_eta⟩
/-- Global `(20, 0)` identity pairing `I` (`(10, 0)`) with `I` (`(10, 0)`). -/
theorem gl1_row_5 :
    hyperellipticInv * hyperellipticInv = 1 ∧
      HasPositiveFactorization 10 0 hyperellipticInv ∧
      HasPositiveFactorization 10 0 hyperellipticInv :=
  ⟨by rw [← sq, hyperellipticInv_sq],
    hasPositiveFactorization_hyperellipticInv, hasPositiveFactorization_hyperellipticInv⟩
/-- Global `(20, 0)` identity pairing `ζ²` (`(10, 0)`) with `ζ_rev²` (`(10, 0)`). -/
theorem gl1_row_6 :
    zeta ^ 2 * zetaRev ^ 2 = 1 ∧ HasPositiveFactorization 10 0 (zeta ^ 2) ∧
      HasPositiveFactorization 10 0 (zetaRev ^ 2) :=
  ⟨global_move_1, hasPositiveFactorization_zeta.pow_two, hasPositiveFactorization_zetaRev.pow_two⟩
/-- Global `(20, 0)` identity pairing `ε²` (`(10, 0)`) with `(τ₅² τ₄ τ₃ τ₂)²` (`(10, 0)`). -/
theorem gl1_row_7 :
    eps ^ 2 * eps3Word ^ 2 = 1 ∧ HasPositiveFactorization 10 0 (eps ^ 2) ∧
      HasPositiveFactorization 10 0 (eps3Word ^ 2) :=
  ⟨global_move_2, hasPositiveFactorization_eps.pow_two, hasPositiveFactorization_eps3Word.pow_two⟩
/-- Global `(20, 0)` identity pairing `η²` (`(8, 0)`) with `φ_{4̃}²` (`(12, 0)`). -/
theorem gl1_row_8 :
    eta ^ 2 * phi4Tilde ^ 2 = 1 ∧ HasPositiveFactorization 8 0 (eta ^ 2) ∧
      HasPositiveFactorization 12 0 (phi4Tilde ^ 2) :=
  ⟨by rw [← eta_pow_eight_eq, ← pow_add, eta_pow_ten_eq_one],
    hasPositiveFactorization_eta.pow_two, hasPositiveFactorization_phi4Tilde.pow_two⟩
/-- Global `(18, 1)` identity pairing `η⁷` (`(6, 1)`) with `η³` (`(12, 0)`). -/
theorem gl1_row_9 :
    eta ^ 7 * eta ^ 3 = 1 ∧ HasPositiveFactorization 6 1 (eta ^ 7) ∧
      HasPositiveFactorization 12 0 (eta ^ 3) :=
  ⟨by rw [← pow_add, eta_pow_ten_eq_one],
    hasPositiveFactorization_eta_pow_seven, hasPositiveFactorization_eta.pow 3⟩
/-- Global `(16, 2)` identity pairing `φ₄` (`(8, 1)`) with `φ₄⁻¹` (`(8, 1)`). -/
theorem gl1_row_10 :
    phi4 * phi4⁻¹ = 1 ∧ HasPositiveFactorization 8 1 phi4 ∧ HasPositiveFactorization 8 1 phi4⁻¹ :=
  global_type_16_2

/-! ### Global Factorizations for Non-Periodic Infinity Fibers (`gl2_row_1`–`gl2_row_9`) -/

private theorem pos12 : HasPositiveFactorization 2 0 (tau1 * tau2) := pos1.mul pos2
private theorem zeta_cube_sep_zeta5_eq_one : zeta ^ 3 * sepTwist * zeta5 = 1 := by
  rw [mul_assoc, ← zeta_pow_three_eq, ← pow_add, zeta_pow_six]
private theorem gl2_split_sep (k : ℕ) (hk : k ≤ 6) :
    (zeta ^ 3 * (tau1 * tau2) ^ k) * ((tau1 * tau2) ^ (6 - k) * zeta5) = 1 := by
  have hpow : (tau1 * tau2) ^ k * (tau1 * tau2) ^ (6 - k) = sepTwist := by
    rw [← pow_add, Nat.add_sub_of_le hk, sepTwist_def]
  calc (zeta ^ 3 * (tau1 * tau2) ^ k) * ((tau1 * tau2) ^ (6 - k) * zeta5)
      = zeta ^ 3 * ((tau1 * tau2) ^ k * (tau1 * tau2) ^ (6 - k)) * zeta5 := by group
    _ = 1 := by rw [hpow, zeta_cube_sep_zeta5_eq_one]

/-- Non-periodic-infinity global `(20, 0)` factorization for scaling dimension `(4, 3)`. -/
theorem gl2_row_1 :
    (tau1 * tau2 * tau3 * tau4 * tau5 * tau1 * tau2 * tau3) *
        (tau4 * tau5 * zetaRev ^ 2) = 1 ∧
      HasPositiveFactorization 8 0 (tau1 * tau2 * tau3 * tau4 * tau5 * tau1 * tau2 * tau3) ∧
      HasPositiveFactorization 12 0 (tau4 * tau5 * zetaRev ^ 2) := by
  have hL : HasPositiveFactorization 8 0
      (tau1 * tau2 * tau3 * tau4 * tau5 * tau1 * tau2 * tau3) := by
    rw [← zeta_def]; exact ((hasPositiveFactorization_zeta.mul pos1).mul pos2).mul pos3
  have hmul : (tau1 * tau2 * tau3 * tau4 * tau5 * tau1 * tau2 * tau3) *
      (tau4 * tau5 * zetaRev ^ 2) = zeta ^ 2 * zetaRev ^ 2 := by
    rw [zeta_def, sq (tau1 * tau2 * tau3 * tau4 * tau5)]; group
  exact ⟨hmul.trans zeta_sq_mul_zetaRev_sq, hL,
    (pos4.mul pos5).mul hasPositiveFactorization_zetaRev.pow_two⟩
/-- Non-periodic-infinity global `(20, 0)` factorization for scaling dimension `(6, 4)`. -/
theorem gl2_row_2 :
    (tau1 * tau2 * tau3 * tau4 * tau1 * tau2 * tau3) *
        (tau5 * tau4 * tau5 * zetaRev ^ 2) = 1 ∧
      HasPositiveFactorization 7 0 (tau1 * tau2 * tau3 * tau4 * tau1 * tau2 * tau3) ∧
      HasPositiveFactorization 13 0 (tau5 * tau4 * tau5 * zetaRev ^ 2) := by
  have hL : HasPositiveFactorization 7 0 (tau1 * tau2 * tau3 * tau4 * tau1 * tau2 * tau3) := by
    rw [← eta_def]; exact ((hasPositiveFactorization_eta.mul pos1).mul pos2).mul pos3
  have c123_5 := ((comm_15.mul_left comm_25).mul_left comm_35).eq
  refine ⟨?_, hL, ((pos5.mul pos4).mul pos5).mul hasPositiveFactorization_zetaRev.pow_two⟩
  calc (tau1 * tau2 * tau3 * tau4 * tau1 * tau2 * tau3) * (tau5 * tau4 * tau5 * zetaRev ^ 2)
      = tau1 * tau2 * tau3 * tau4 * ((tau1 * tau2 * tau3) * tau5) * tau4 * tau5 * zetaRev ^ 2 := by
        group
    _ = zeta ^ 2 * zetaRev ^ 2 := by
        rw [c123_5, zeta_def, sq (tau1 * tau2 * tau3 * tau4 * tau5)]; group
    _ = 1 := zeta_sq_mul_zetaRev_sq
/-- Non-periodic-infinity global `(18, 1)` factorization for scaling dimension `(12, 6)`. -/
theorem gl2_row_3 :
    (zeta ^ 3 * tau1 * tau2) * ((tau1 * tau2) ^ 5 * zeta5) = 1 ∧
      HasPositiveFactorization 5 1 (zeta ^ 3 * tau1 * tau2) ∧
      HasPositiveFactorization 13 0 ((tau1 * tau2) ^ 5 * zeta5) :=
  ⟨by simpa only [pow_one, mul_assoc] using gl2_split_sep 1 (by decide),
    by rw [mul_assoc]; exact hasPositiveFactorization_zeta_cube.mul pos12,
    (pos12.pow 5).mul hasPositiveFactorization_zeta5⟩
/-- Non-periodic-infinity global `(18, 1)` factorization for scaling dimension `(8, 4)`. -/
theorem gl2_row_4 :
    (zeta ^ 3 * tau1 * tau2 * tau1) * (tau2 * (tau1 * tau2) ^ 4 * zeta5) = 1 ∧
      HasPositiveFactorization 6 1 (zeta ^ 3 * tau1 * tau2 * tau1) ∧
      HasPositiveFactorization 12 0 (tau2 * (tau1 * tau2) ^ 4 * zeta5) := by
  have heq : (zeta ^ 3 * tau1 * tau2 * tau1) * (tau2 * (tau1 * tau2) ^ 4 * zeta5) =
      (zeta ^ 3 * (tau1 * tau2) ^ 2) * ((tau1 * tau2) ^ 4 * zeta5) := by
    rw [sq (tau1 * tau2)]; group
  exact ⟨heq.trans (gl2_split_sep 2 (by decide)),
    by rw [mul_assoc (zeta ^ 3)]; exact (hasPositiveFactorization_zeta_cube.mul pos12).mul pos1,
    (pos2.mul (pos12.pow 4)).mul hasPositiveFactorization_zeta5⟩
/-- Non-periodic-infinity global `(18, 1)` factorization for scaling dimension `(6, 3)`. -/
theorem gl2_row_5 :
    (zeta ^ 3 * (tau1 * tau2) ^ 2) * ((tau1 * tau2) ^ 4 * zeta5) = 1 ∧
      HasPositiveFactorization 7 1 (zeta ^ 3 * (tau1 * tau2) ^ 2) ∧
      HasPositiveFactorization 11 0 ((tau1 * tau2) ^ 4 * zeta5) :=
  ⟨gl2_split_sep 2 (by decide), hasPositiveFactorization_zeta_cube.mul (pos12.pow 2),
    (pos12.pow 4).mul hasPositiveFactorization_zeta5⟩
/-- Non-periodic-infinity global `(18, 1)` factorization for scaling dimension `(4, 2)`. -/
theorem gl2_row_6 :
    (zeta ^ 3 * (tau1 * tau2) ^ 3) * ((tau1 * tau2) ^ 3 * zeta5) = 1 ∧
      HasPositiveFactorization 9 1 (zeta ^ 3 * (tau1 * tau2) ^ 3) ∧
      HasPositiveFactorization 9 0 ((tau1 * tau2) ^ 3 * zeta5) :=
  ⟨gl2_split_sep 3 (by decide), hasPositiveFactorization_zeta_cube.mul (pos12.pow 3),
    (pos12.pow 3).mul hasPositiveFactorization_zeta5⟩
/-- Non-periodic-infinity global `(18, 1)` factorization for scaling dimension `(3, 3/2)`. -/
theorem gl2_row_7 :
    (zeta ^ 3 * (tau1 * tau2) ^ 4) * ((tau1 * tau2) ^ 2 * zeta5) = 1 ∧
      HasPositiveFactorization 11 1 (zeta ^ 3 * (tau1 * tau2) ^ 4) ∧
      HasPositiveFactorization 7 0 ((tau1 * tau2) ^ 2 * zeta5) :=
  ⟨gl2_split_sep 4 (by decide), hasPositiveFactorization_zeta_cube.mul (pos12.pow 4),
    (pos12.pow 2).mul hasPositiveFactorization_zeta5⟩
/-- Non-periodic-infinity global `(18, 1)` factorization for scaling dimension `(8/3, 4/3)`. -/
theorem gl2_row_8 :
    (zeta ^ 3 * (tau1 * tau2 * tau1) ^ 3) * (tau2 * (tau1 * tau2) * zeta5) = 1 ∧
      HasPositiveFactorization 12 1 (zeta ^ 3 * (tau1 * tau2 * tau1) ^ 3) ∧
      HasPositiveFactorization 6 0 (tau2 * (tau1 * tau2) * zeta5) := by
  have hc3 : (tau1 * tau2) * (tau1 * tau2) * (tau1 * tau2) = (tau1 * tau2) ^ 3 := by
    rw [pow_succ, pow_succ, pow_one]
  have hsq : (tau1 * tau2 * tau1) ^ 2 = (tau1 * tau2) ^ 3 := by
    calc (tau1 * tau2 * tau1) ^ 2 = (tau1 * tau2 * tau1) * (tau2 * tau1 * tau2) := by
          rw [sq]; nth_rw 2 [tau1_tau2_braid]
      _ = (tau1 * tau2) ^ 3 := by rw [← hc3]; group
  have hsep : (tau1 * tau2 * tau1) ^ 3 * (tau2 * (tau1 * tau2)) = sepTwist := by
    calc (tau1 * tau2 * tau1) ^ 3 * (tau2 * (tau1 * tau2))
        = (tau1 * tau2 * tau1) ^ 2 * ((tau1 * tau2) * (tau1 * tau2) * (tau1 * tau2)) := by
          rw [pow_succ]; group
      _ = sepTwist := by rw [hsq, hc3, ← pow_add, sepTwist_def]
  refine ⟨?_, hasPositiveFactorization_zeta_cube.mul ((pos12.mul pos1).pow 3),
    (pos2.mul pos12).mul hasPositiveFactorization_zeta5⟩
  calc (zeta ^ 3 * (tau1 * tau2 * tau1) ^ 3) * (tau2 * (tau1 * tau2) * zeta5)
      = zeta ^ 3 * ((tau1 * tau2 * tau1) ^ 3 * (tau2 * (tau1 * tau2))) * zeta5 := by group
    _ = 1 := by rw [hsep, zeta_cube_sep_zeta5_eq_one]
/-- Non-periodic-infinity global `(18, 1)` factorization for scaling dimension `(12/5, 6/5)`. -/
theorem gl2_row_9 :
    (zeta ^ 3 * (tau1 * tau2) ^ 5) * ((tau1 * tau2) * zeta5) = 1 ∧
      HasPositiveFactorization 13 1 (zeta ^ 3 * (tau1 * tau2) ^ 5) ∧
      HasPositiveFactorization 5 0 ((tau1 * tau2) * zeta5) :=
  ⟨by simpa using gl2_split_sep 5 (by decide),
    hasPositiveFactorization_zeta_cube.mul (pos12.pow 5), pos12.mul hasPositiveFactorization_zeta5⟩

/-! ### Gauge Theory and 5d/6d KK Theory Word Factorizations -/

/-- Bulk monodromy word `τ_{5(4)} τ_{3(2)} τ_{35²(4)} τ_{13²(2)}` of pure `SU(3)` gauge theory. -/
def su3Bulk : GenusTwoMCG :=
  (tau5 * tau4 * tau5⁻¹) * (tau3 * tau2 * tau3⁻¹) *
    ((tau3 * tau5 ^ 2) * tau4 * (tau3 * tau5 ^ 2)⁻¹) *
    ((tau1 * tau3 ^ 2) * tau2 * (tau1 * tau3 ^ 2)⁻¹)
/-- Defining formula for `su3Bulk`. -/
theorem su3Bulk_def :
    su3Bulk =
      (tau5 * tau4 * tau5⁻¹) * (tau3 * tau2 * tau3⁻¹) *
        ((tau3 * tau5 ^ 2) * tau4 * (tau3 * tau5 ^ 2)⁻¹) *
        ((tau1 * tau3 ^ 2) * tau2 * (tau1 * tau3 ^ 2)⁻¹) := (rfl)
/-- Infinity monodromy word `τ₃ τ₅ τ₁ τ₃ τ₅ τ₁ ζ²` of pure `SU(3)` gauge theory. -/
def su3Inf : GenusTwoMCG := tau3 * tau5 * tau1 * tau3 * tau5 * tau1 * zeta ^ 2
/-- Defining formula for `su3Inf`. -/
theorem su3Inf_def : su3Inf = tau3 * tau5 * tau1 * tau3 * tau5 * tau1 * zeta ^ 2 := (rfl)
/-- Pairwise commutation of the three odd-indexed Dehn twists `tau1`, `tau3`, `tau5`. -/
theorem tau1_tau3_tau5_comm :
    Commute tau1 tau3 ∧ Commute tau1 tau5 ∧ Commute tau3 tau5 := ⟨comm_13, comm_15, comm_35⟩

/-- Word factorization `(τ₅ τ₄ τ₃ τ₂ τ₁)² = su3Bulk · (τ₃ τ₅ τ₁)²`. -/
theorem zetaRev_sq_eq_su3 : zetaRev ^ 2 = su3Bulk * (tau3 * tau5 * tau1) ^ 2 := by
  have c23_5 := (comm_35.mul_left comm_25).symm.eq
  have hzr : zetaRev = (tau5 * tau4 * tau5⁻¹) * (tau3 * tau2 * tau3⁻¹) * (tau3 * tau5 * tau1) := by
    calc zetaRev = (tau5 * tau4 * tau5⁻¹) * (tau5 * (tau3 * tau2)) * tau1 := by
          rw [zetaRev_def]; group
      _ = (tau5 * tau4 * tau5⁻¹) * (tau3 * tau2 * tau3⁻¹) * (tau3 * tau5 * tau1) := by
          rw [c23_5]; group
  have hcA : (tau3 * tau5 * tau1) * (tau5 * tau4 * tau5⁻¹) * (tau3 * tau5 * tau1)⁻¹ =
      (tau3 * tau5 ^ 2) * tau4 * (tau3 * tau5 ^ 2)⁻¹ := by
    have h1A := ((comm_15.mul_right comm_14).mul_right comm_15.inv_right).eq
    calc (tau3 * tau5 * tau1) * (tau5 * tau4 * tau5⁻¹) * (tau3 * tau5 * tau1)⁻¹
        = (tau3 * tau5) * (tau1 * (tau5 * tau4 * tau5⁻¹)) * tau1⁻¹ * (tau3 * tau5)⁻¹ := by group
      _ = (tau3 * tau5 ^ 2) * tau4 * (tau3 * tau5 ^ 2)⁻¹ := by rw [h1A, sq]; group
  have hcB : (tau3 * tau5 * tau1) * (tau3 * tau2 * tau3⁻¹) * (tau3 * tau5 * tau1)⁻¹ =
      (tau1 * tau3 ^ 2) * tau2 * (tau1 * tau3 ^ 2)⁻¹ := by
    have hp : tau3 * tau5 * tau1 = tau1 * tau3 * tau5 := by
      calc tau3 * tau5 * tau1 = tau3 * (tau5 * tau1) := by group
        _ = tau1 * tau3 * tau5 := by rw [comm_15.symm.eq, ← mul_assoc, comm_13.symm.eq]
    have h5B := ((comm_35.symm.mul_right comm_25.symm).mul_right comm_35.symm.inv_right).eq
    rw [hp]
    calc (tau1 * tau3 * tau5) * (tau3 * tau2 * tau3⁻¹) * (tau1 * tau3 * tau5)⁻¹
        = (tau1 * tau3) * (tau5 * (tau3 * tau2 * tau3⁻¹)) * tau5⁻¹ * (tau1 * tau3)⁻¹ := by group
      _ = (tau1 * tau3 ^ 2) * tau2 * (tau1 * tau3 ^ 2)⁻¹ := by rw [h5B, sq]; group
  calc zetaRev ^ 2
      = ((tau5 * tau4 * tau5⁻¹) * (tau3 * tau2 * tau3⁻¹) * (tau3 * tau5 * tau1)) *
          ((tau5 * tau4 * tau5⁻¹) * (tau3 * tau2 * tau3⁻¹) * (tau3 * tau5 * tau1)) := by
        rw [sq, hzr]
    _ = (tau5 * tau4 * tau5⁻¹) * (tau3 * tau2 * tau3⁻¹) *
          ((tau3 * tau5 * tau1) * (tau5 * tau4 * tau5⁻¹) * (tau3 * tau5 * tau1)⁻¹) *
          ((tau3 * tau5 * tau1) * (tau3 * tau2 * tau3⁻¹) * (tau3 * tau5 * tau1)⁻¹) *
          (tau3 * tau5 * tau1) ^ 2 := by rw [sq (tau3 * tau5 * tau1)]; group
    _ = su3Bulk * (tau3 * tau5 * tau1) ^ 2 := by rw [hcA, hcB, su3Bulk_def]

/-- Reversed Move 1 identity `(τ₅ τ₄ τ₃ τ₂ τ₁)² · ζ² = 1`. -/
theorem zetaRev_sq_mul_zeta_sq : zetaRev ^ 2 * zeta ^ 2 = 1 := by
  rw [eq_inv_of_mul_eq_one_right zeta_sq_mul_zetaRev_sq, inv_mul_cancel]

/-- Global identity `su3Bulk · su3Inf = 1` for pure `SU(3)` gauge theory (`(4, 0)` + `(16, 0)`). -/
theorem su3_global_identity :
    su3Bulk * su3Inf = 1 ∧ HasPositiveFactorization 4 0 su3Bulk ∧
      HasPositiveFactorization 16 0 su3Inf := by
  have hmul : su3Bulk * su3Inf = (su3Bulk * (tau3 * tau5 * tau1) ^ 2) * zeta ^ 2 := by
    rw [su3Inf_def, sq (tau3 * tau5 * tau1)]; group
  exact ⟨by rw [hmul, ← zetaRev_sq_eq_su3, zetaRev_sq_mul_zeta_sq],
    su3Bulk_def ▸ ((((isNonSepDehnTwist_tau4.conj tau5).hasPositiveFactorization.mul
      (isNonSepDehnTwist_tau2.conj tau3).hasPositiveFactorization).mul
      (isNonSepDehnTwist_tau4.conj (tau3 * tau5 ^ 2)).hasPositiveFactorization).mul
      (isNonSepDehnTwist_tau2.conj (tau1 * tau3 ^ 2)).hasPositiveFactorization),
    su3Inf_def ▸ ((((((pos3.mul pos5).mul pos1).mul pos3).mul pos5).mul pos1).mul
      hasPositiveFactorization_zeta.pow_two)⟩

/-- Any permutation split `I_k · I_{6 - k} = (τ₃ τ₅ τ₁)²` gives `(su3Bulk · I_k)(I_{6 - k} ζ²) = 1`.
-/
theorem su3_flavor_split_identity {wBulk wInf : List GenusTwoMCG}
    (hperm : (wBulk ++ wInf).Perm [tau3, tau5, tau1, tau3, tau5, tau1]) :
    wBulk.prod * wInf.prod = (tau3 * tau5 * tau1) ^ 2 ∧
      (su3Bulk * wBulk.prod) * (wInf.prod * zeta ^ 2) = 1 := by
  have hmem : ∀ x ∈ wBulk ++ wInf, x = tau1 ∨ x = tau3 ∨ x = tau5 := by
    intro x hx; have hx' := hperm.mem_iff.mp hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx'
    rcases hx' with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  have hpair : (wBulk ++ wInf).Pairwise Commute := by
    refine List.pairwise_of_forall_mem_list fun x hx y hy ↦ ?_
    rcases hmem x hx with rfl | rfl | rfl <;> rcases hmem y hy with rfl | rfl | rfl <;>
      first | exact Commute.refl _ | exact comm_13 | exact comm_15 | exact comm_35 |
        exact comm_13.symm | exact comm_15.symm | exact comm_35.symm
  have hprod : wBulk.prod * wInf.prod = (tau3 * tau5 * tau1) ^ 2 := by
    rw [← List.prod_append, hperm.prod_eq' hpair]
    simp only [List.prod_cons, List.prod_nil, sq]; group
  exact ⟨hprod, by rw [← mul_assoc, mul_assoc su3Bulk, hprod, ← zetaRev_sq_eq_su3,
    zetaRev_sq_mul_zeta_sq]⟩

/-- All four global factorizations for `SU(2) × SU(2)` gauge theory moving subsets of
`{tau2, tau4}` from the bulk `I` word to `∞`. -/
theorem su2_su2_global_identity :
    tau2 * tau4 = tau4 * tau2 ∧ hyperellipticInv * hyperellipticInv = 1 ∧
      (tau1 * tau2 * tau3 * tau4 * tau5 ^ 2 * tau4 * tau3 * (tau2 * tau1 * tau2⁻¹)) *
          (tau2 * hyperellipticInv) = 1 ∧
      (tau1 * tau2 * tau3 * tau4 * tau5 ^ 2 * (tau4 * tau3 * tau4⁻¹) * tau2 * tau1) *
          (tau4 * hyperellipticInv) = 1 ∧
      (tau1 * tau2 * tau3 * tau4 * tau5 ^ 2 * (tau4 * tau3 * tau4⁻¹) * (tau2 * tau1 * tau2⁻¹)) *
          (tau2 * tau4 * hyperellipticInv) = 1 ∧
      HasPositiveFactorization 8 0
        (tau1 * tau2 * tau3 * tau4 * tau5 ^ 2 * (tau4 * tau3 * tau4⁻¹) *
          (tau2 * tau1 * tau2⁻¹)) ∧
      HasPositiveFactorization 12 0 (tau2 * tau4 * hyperellipticInv) := by
  have c4_21 := (comm_24.mul_left comm_14).eq
  have hc4_21 := ((comm_24.mul_left comm_14).mul_left comm_24.inv_left).eq
  have hb1 : tau1 * tau2 * tau3 * tau4 * tau5 ^ 2 * tau4 * tau3 * (tau2 * tau1 * tau2⁻¹) * tau2 =
      hyperellipticInv := by rw [hyperellipticInv_def]; group
  have hb2 : tau1 * tau2 * tau3 * tau4 * tau5 ^ 2 * (tau4 * tau3 * tau4⁻¹) * tau2 * tau1 * tau4 =
      hyperellipticInv := by
    calc tau1 * tau2 * tau3 * tau4 * tau5 ^ 2 * (tau4 * tau3 * tau4⁻¹) * tau2 * tau1 * tau4
        = tau1 * tau2 * tau3 * tau4 * tau5 ^ 2 * (tau4 * tau3 * tau4⁻¹) *
            ((tau2 * tau1) * tau4) := by group
      _ = hyperellipticInv := by rw [c4_21, hyperellipticInv_def]; group
  have hb3 : tau1 * tau2 * tau3 * tau4 * tau5 ^ 2 * (tau4 * tau3 * tau4⁻¹) *
      (tau2 * tau1 * tau2⁻¹) * (tau2 * tau4) = hyperellipticInv := by
    calc tau1 * tau2 * tau3 * tau4 * tau5 ^ 2 * (tau4 * tau3 * tau4⁻¹) *
            (tau2 * tau1 * tau2⁻¹) * (tau2 * tau4)
        = tau1 * tau2 * tau3 * tau4 * tau5 ^ 2 * (tau4 * tau3 * tau4⁻¹) *
            ((tau2 * tau1 * tau2⁻¹) * tau4) * tau2 := by rw [comm_24.eq]; group
      _ = hyperellipticInv := by rw [hc4_21, hyperellipticInv_def]; group
  have hII : hyperellipticInv * hyperellipticInv = 1 := by rw [← sq, hyperellipticInv_sq]
  exact ⟨comm_24.eq, hII, by rw [← mul_assoc, hb1, hII], by rw [← mul_assoc, hb2, hII],
    by rw [← mul_assoc _ (tau2 * tau4) hyperellipticInv, hb3, hII],
    (((((pos1.mul pos2).mul pos3).mul pos4).mul pos5.pow_two).mul
      (isNonSepDehnTwist_tau3.conj tau4).hasPositiveFactorization).mul
      (isNonSepDehnTwist_tau1.conj tau2).hasPositiveFactorization,
    (pos2.mul pos4).mul hasPositiveFactorization_hyperellipticInv⟩

/-- Global identity for the 5d `SO(20)` KK theory (`(4, 0)` at `∞` and `(16, 0)` in the bulk). -/
theorem kk5d_so20_global_identity :
    (tau1 ^ 2 * tau2 * tau3) * (tau4 * tau1 ^ 2 * tau2 * tau3 * tau4 * eps3Word ^ 2) = 1 ∧
      HasPositiveFactorization 4 0 (tau1 ^ 2 * tau2 * tau3) ∧
      HasPositiveFactorization 16 0 (tau4 * tau1 ^ 2 * tau2 * tau3 * tau4 * eps3Word ^ 2) := by
  have heq : tau4 * tau1 ^ 2 * tau2 * tau3 * tau4 * eps3Word ^ 2 = tau4 * eps * eps3Word ^ 2 := by
    rw [eps_def]; group
  have hmul : (tau1 ^ 2 * tau2 * tau3) * (tau4 * tau1 ^ 2 * tau2 * tau3 * tau4 * eps3Word ^ 2) =
      eps ^ 2 * eps3Word ^ 2 := by rw [eps_def, sq (tau1 ^ 2 * tau2 * tau3 * tau4)]; group
  have hposR :=
    (pos4.mul hasPositiveFactorization_eps).mul hasPositiveFactorization_eps3Word.pow_two
  exact ⟨hmul.trans global_move_2, (pos1.pow_two.mul pos2).mul pos3, heq.symm ▸ hposR⟩

/-- Hurwitz-move chain and cyclic equivalence from `I² = 1` to the 6d `I_{1-1-1}` KK global
factorization `(τ₁ τ₃ τ₅, ζ_rev · I · τ_{1(2)} · τ_{3(4)})` of type `(20, 0)`. -/
theorem kk6d_i111_hurwitz_chain :
    hyperellipticInv ^ 2 =
      (tau1 * tau2 * tau1⁻¹) * tau1 * tau3 * tau4 * tau5 * zetaRev * hyperellipticInv ∧
      (tau1 * tau2 * tau1⁻¹) * tau1 * tau3 * tau4 * tau5 * zetaRev * hyperellipticInv =
        (tau1 * tau2 * tau1⁻¹) * (tau3 * tau4 * tau3⁻¹) * (tau1 * tau3 * tau5) *
          zetaRev * hyperellipticInv ∧
      (tau1 * tau3 * tau5) *
        (zetaRev * hyperellipticInv * (tau1 * tau2 * tau1⁻¹) * (tau3 * tau4 * tau3⁻¹)) = 1 ∧
      HurwitzEquiv [tau1, tau2, tau3, tau4, tau5]
        [tau1 * tau2 * tau1⁻¹, tau3 * tau4 * tau3⁻¹, tau1, tau3, tau5] ∧
      HasPositiveFactorization 3 0 (tau1 * tau3 * tau5) ∧
      HasPositiveFactorization 17 0
        (zetaRev * hyperellipticInv * (tau1 * tau2 * tau1⁻¹) * (tau3 * tau4 * tau3⁻¹)) := by
  have c1_34 := (comm_13.mul_right comm_14).eq
  have hs1 : hyperellipticInv ^ 2 =
      (tau1 * tau2 * tau1⁻¹) * tau1 * tau3 * tau4 * tau5 * zetaRev * hyperellipticInv := by
    rw [sq]; nth_rw 1 [← zeta_mul_zetaRev]; rw [zeta_def]; group
  have hs2 : (tau1 * tau2 * tau1⁻¹) * tau1 * tau3 * tau4 * tau5 * zetaRev * hyperellipticInv =
      (tau1 * tau2 * tau1⁻¹) * (tau3 * tau4 * tau3⁻¹) * (tau1 * tau3 * tau5) *
        zetaRev * hyperellipticInv := by
    calc (tau1 * tau2 * tau1⁻¹) * tau1 * tau3 * tau4 * tau5 * zetaRev * hyperellipticInv
        = (tau1 * tau2 * tau1⁻¹) * (tau1 * (tau3 * tau4)) * tau5 * zetaRev * hyperellipticInv := by
          group
      _ = (tau1 * tau2 * tau1⁻¹) * (tau3 * tau4 * tau3⁻¹) * (tau3 * tau1) * tau5 *
            zetaRev * hyperellipticInv := by rw [c1_34]; group
      _ = (tau1 * tau2 * tau1⁻¹) * (tau3 * tau4 * tau3⁻¹) * (tau1 * tau3 * tau5) *
            zetaRev * hyperellipticInv := by rw [comm_13.symm.eq]; group
  have hs3 : (tau1 * tau3 * tau5) *
      (zetaRev * hyperellipticInv * (tau1 * tau2 * tau1⁻¹) * (tau3 * tau4 * tau3⁻¹)) = 1 := by
    let c := (tau1 * tau2 * tau1⁻¹) * (tau3 * tau4 * tau3⁻¹)
    apply mul_left_cancel (a := c)
    calc c * ((tau1 * tau3 * tau5) * (zetaRev * hyperellipticInv * (tau1 * tau2 * tau1⁻¹) *
            (tau3 * tau4 * tau3⁻¹)))
        = (c * (tau1 * tau3 * tau5) * zetaRev * hyperellipticInv) * c := by dsimp [c]; group
      _ = hyperellipticInv ^ 2 * c := by dsimp [c]; rw [← hs2, ← hs1]
      _ = c * 1 := by rw [hyperellipticInv_sq, one_mul, mul_one]
  have hhur : HurwitzEquiv [tau1, tau2, tau3, tau4, tau5]
      [tau1 * tau2 * tau1⁻¹, tau3 * tau4 * tau3⁻¹, tau1, tau3, tau5] := by
    have m1 := HurwitzEquiv.move_right_list [] tau1 [tau2] [tau3, tau4, tau5]
    have m2 := HurwitzEquiv.move_right_list [tau1 * tau2 * tau1⁻¹] tau1 [tau3, tau4] [tau5]
    have m3 := HurwitzEquiv.move_right_list [tau1 * tau2 * tau1⁻¹] tau3 [tau4] [tau1, tau5]
    have m4 := HurwitzEquiv.of_step
      (HurwitzStep.left [tau1 * tau2 * tau1⁻¹, tau3 * tau4 * tau3⁻¹] [tau5] tau3 tau1)
    simp only [globalConj_def, List.map_cons, List.map_nil, List.nil_append, List.cons_append]
      at m1 m2 m3
    have hc13 : tau1 * tau3 * tau1⁻¹ = tau3 := by rw [comm_13.eq]; group
    have hc14 : tau1 * tau4 * tau1⁻¹ = tau4 := by rw [comm_14.eq]; group
    have hc31 : tau3 * tau1 * tau3⁻¹ = tau1 := by rw [comm_13.symm.eq]; group
    rw [hc13, hc14] at m2; rw [hc31] at m4; exact ((m1.trans m2).trans m3).trans m4
  exact ⟨hs1, hs2, hs3, hhur, (pos1.mul pos3).mul pos5,
    ((hasPositiveFactorization_zetaRev.mul hasPositiveFactorization_hyperellipticInv).mul
      (isNonSepDehnTwist_tau2.conj tau1).hasPositiveFactorization).mul
      (isNonSepDehnTwist_tau4.conj tau3).hasPositiveFactorization⟩

end Papers.arxiv_2311_15986
