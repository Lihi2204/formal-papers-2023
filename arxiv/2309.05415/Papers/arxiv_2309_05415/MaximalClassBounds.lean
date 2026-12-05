module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Z. Araghi Rostami, P. Niroomand, "On the
   Schur multipliers of Lie superalgebras of maximal class", arXiv:2309.05415v2,
   https://arxiv.org/abs/2309.05415v2. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2309_05415/README.md.
-/

public import Papers.arxiv_2309_05415.Bounds
public import Papers.arxiv_2309_05415.Capability
public import Papers.arxiv_2309_05415.FreeLieSuper

import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.RingTheory.TensorProduct.Finite
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Maximal-Class Schur Multiplier Bounds and Theorems `t1.15` & `t1.16`

This module formalizes Nayak's maximal-class bound `[9, Theorem 5.4]`
(`schurDim_le_of_maximalClass_odd_pos`), establishes the true non-vanishing theorem
`schurMultiplier_ne_bot_of_maximalClass` (`M(L) ≠ ⊥` for finite-dimensional maximal-class nilpotent
Lie superalgebras of total dimension `m + n ≥ 3`, bypassing the false cited Theorem `t1.14`), and
proves Theorems `t1.15` (`theorem_1_15`) and `t1.16` (`theorem_1_16`). All declarations are proved
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations
- `schurDim_le_of_maximalClass_odd_pos`: `[9, Theorem 5.4]` (`dim M(L) ≤ m + 2n - 2` for `n ≥ 1`,
  `dim L² = m + n - 2`, `m + n ≥ 3`).
- `schurMultiplier_ne_bot_of_maximalClass`: `SchurMultiplier K ℒ ≠ ⊥` for maximal-class nilpotent
  Lie superalgebras with `m + n ≥ 3` (replacing broken Theorem `t1.14` in `t1.15`).
- `theorem_1_15`, `theorem_1_16`: sharp two-sided bounds on `2 * t(L)` and `2 * s(L)`.

## Source correspondence
- `main.tex` (`arXiv:2309.05415v2`): `[9, Theorem 5.4]`
  (cited L170), Theorem `t1.15` (L165-173), and Theorem `t1.16` (L175-189).

## Formalization notes
- `main.tex:172`: the paper's proof of Theorem `t1.15` invokes Theorem `t1.14` (`main.tex:135`,
  refuted in `Refutations.lean` by `Heis(1 | 1)` of dimension `2`) to get `dim M(L) > 0`; here
  `schurMultiplier_ne_bot_of_maximalClass` proves `M(L) ≠ ⊥` directly for `m + n ≥ 3` via free
  presentations and central-extension transgression without using `t1.14`.
-/

public section

namespace Papers.arxiv_2309_05415

open Superalgebra LieSuperalgebra FreeLieSuperExt
open scoped LieSuperalgebra

/-! ### `[9, Theorem 5.4]`: Maximal-class Schur multiplier upper bound (`n ≥ 1`) -/

section NayakBound

private lemma derivedSubmodule_le_even_of_odd_le_center {K L : Type*} [Field K] [AddCommGroup L]
    [Module K L] (ℒ : ZMod 2 → Submodule K L) [DirectSum.Decomposition ℒ]
    [LieSuperalgebra K ℒ] (hodd : ℒ 1 ≤ centerSubmodule ℒ) :
    derivedSubmodule ℒ ≤ ℒ 0 := by
  rw [derivedSubmodule_le_iff]
  intro x y
  have hx1 : proj ℒ 1 x ∈ centerSubmodule ℒ := hodd (proj_mem ℒ 1 x)
  have hy1 : proj ℒ 1 y ∈ centerSubmodule ℒ := hodd (proj_mem ℒ 1 y)
  have hbr : LieSuperalgebra.bracket ℒ x y =
      LieSuperalgebra.bracket ℒ (proj ℒ 0 x) (proj ℒ 0 y) := by
    conv_lhs => rw [← proj_zero_add_proj_one ℒ x, ← proj_zero_add_proj_one ℒ y]
    simp only [map_add, LinearMap.add_apply, (mem_centerSubmodule_iff ℒ).mp hx1,
      bracket_eq_zero_of_mem_center_right ℒ _ hy1, add_zero]
  rw [hbr]
  simpa using bracket_mem_grading (proj_mem ℒ 0 x) (proj_mem ℒ 0 y)

private lemma two_le_odd_of_homogeneous_center_derived_odd {K L : Type*} [Field K]
    [AddCommGroup L] [Module K L] [FiniteDimensional K L] (ℒ : ZMod 2 → Submodule K L)
    [DirectSum.Decomposition ℒ] [LieSuperalgebra K ℒ]
    (hn : 1 ≤ Module.finrank K ↥(ℒ 1)) {z : L} (hz0 : z ≠ 0) (hz1 : z ∈ ℒ 1)
    (hzC : z ∈ centerSubmodule ℒ) (hzD : z ∈ derivedSubmodule ℒ) :
    2 ≤ Module.finrank K ↥(ℒ 1) := by
  by_contra hlt
  have h1 : Module.finrank K ↥(ℒ 1) = 1 := by omega
  have hspan_eq : Submodule.span K ({⟨z, hz1⟩} : Set ↥(ℒ 1)) = ⊤ := by
    refine Submodule.eq_top_of_finrank_eq ?_
    rw [finrank_span_singleton (fun h ↦ hz0 (congrArg Subtype.val h)), h1]
  have hodd_le : ℒ 1 ≤ centerSubmodule ℒ := by
    intro w hw
    have hmem : (⟨w, hw⟩ : ↥(ℒ 1)) ∈ Submodule.span K ({⟨z, hz1⟩} : Set ↥(ℒ 1)) := by
      rw [hspan_eq]; trivial
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
    have hcw : c • z = w := congrArg Subtype.val hc
    rw [← hcw]
    exact Submodule.smul_mem _ c hzC
  have hz0_even : z ∈ ℒ 0 := derivedSubmodule_le_even_of_odd_le_center ℒ hodd_le hzD
  exact hz0 (eq_zero_of_mem_of_mem_add_one ℒ hz0_even (by simpa using hz1))

private lemma schurDim_le_of_maximalClass_base {K L : Type*} [Field K] [AddCommGroup L]
    [Module K L] [FiniteDimensional K L] (ℒ : ZMod 2 → Submodule K L)
    [DirectSum.Decomposition ℒ] [LieSuperalgebra K ℒ] [Invertible (2 : K)]
    (hnil : IsNilpotent ℒ) (hmax : IsMaximalClass ℒ)
    (hn : 1 ≤ Module.finrank K ↥(ℒ 1))
    (hN3 : Module.finrank K ↥(ℒ 0) + Module.finrank K ↥(ℒ 1) = 3) :
    (schurDim ℒ : ℤ) ≤
      (Module.finrank K ↥(ℒ 0) : ℤ) + 2 * (Module.finrank K ↥(ℒ 1) : ℤ) - 2 := by
  have hd : Module.finrank K ↥(derivedSubmodule ℒ) = 1 := by
    rw [isMaximalClass_iff] at hmax; omega
  have hm_pos : 1 ≤ Module.finrank K ↥(ℒ 0) := by
    by_contra hm0
    have h0 : Module.finrank K ↥(ℒ 0) = 0 := by omega
    have hbot0 : ℒ 0 = ⊥ := Submodule.finrank_eq_zero.mp h0
    have hbot1 : ∀ x ∈ ℒ 1, ∀ y ∈ ℒ 1, LieSuperalgebra.bracket ℒ x y = 0 := fun x hx y hy ↦ by
      have hm : LieSuperalgebra.bracket ℒ x y ∈ ℒ (1 + 1) := bracket_mem_grading hx hy
      rw [show (1 + 1 : ZMod 2) = 0 by decide] at hm
      rwa [hbot0, Submodule.mem_bot] at hm
    have hder0 : derivedSubmodule ℒ = ⊥ := by
      rw [eq_bot_iff, derivedSubmodule_le_iff]
      intro x y
      have hx0 : proj ℒ 0 x = 0 := by
        have hp := proj_mem ℒ 0 x; rwa [hbot0, Submodule.mem_bot] at hp
      have hy0 : proj ℒ 0 y = 0 := by
        have hp := proj_mem ℒ 0 y; rwa [hbot0, Submodule.mem_bot] at hp
      rw [← proj_zero_add_proj_one ℒ x, ← proj_zero_add_proj_one ℒ y, hx0, hy0, zero_add,
        zero_add, Submodule.mem_bot]
      exact hbot1 _ (proj_mem ℒ 1 x) _ (proj_mem ℒ 1 y)
    rw [hder0, finrank_bot] at hd; omega
  have hlt3 : ¬ (3 ≤ Module.finrank K ↥(ℒ 0)) := by omega
  have h12 := theorem_1_12 ℒ hnil (by omega)
  have hne : (schurDim ℒ : ℤ) ≠
      (((Module.finrank K ↥(ℒ 0) : ℤ) + (Module.finrank K ↥(ℒ 1) : ℤ) - 2) *
        ((Module.finrank K ↥(ℒ 0) : ℤ) + (Module.finrank K ↥(ℒ 1) : ℤ) - 1)) / 2 +
        (Module.finrank K ↥(ℒ 1) : ℤ) + 1 := by
    intro heq
    have hiff := (theorem_1_12_eq_iff ℒ hnil hd).mp heq
    exact hlt3 hiff.1
  rw [hd] at h12
  set m : ℤ := (Module.finrank K ↥(ℒ 0) : ℤ)
  set n : ℤ := (Module.finrank K ↥(ℒ 1) : ℤ)
  have hmn3 : m + n = 3 := by simp only [m, n]; exact_mod_cast hN3
  have hnum : (m + n + (1 : ℕ) - 2) * (m + n - (1 : ℕ) - 1) = (2 : ℤ) := by
    push_cast; rw [hmn3]; norm_num
  have hnum2 : (m + n - 2) * (m + n - 1) = (2 : ℤ) := by rw [hmn3]; norm_num
  rw [hnum] at h12
  rw [hnum2] at hne
  change (schurDim ℒ : ℤ) ≤ (2 : ℤ) / 2 + n + 1 at h12
  change (schurDim ℒ : ℤ) ≠ (2 : ℤ) / 2 + n + 1 at hne
  have h2div2 : (2 : ℤ) / 2 = 1 := by norm_num
  omega

private lemma schurDim_le_of_maximalClass_aux (K : Type*) [Field K] [Invertible (2 : K)] :
    ∀ N : ℕ, 3 ≤ N → ∀ {L : Type*} [AddCommGroup L] [Module K L] [FiniteDimensional K L]
      (ℒ : ZMod 2 → Submodule K L) [DirectSum.Decomposition ℒ] [LieSuperalgebra K ℒ],
      IsNilpotent ℒ → IsMaximalClass ℒ → 1 ≤ Module.finrank K ↥(ℒ 1) →
      Module.finrank K ↥(ℒ 0) + Module.finrank K ↥(ℒ 1) = N →
      (schurDim ℒ : ℤ) ≤
        (Module.finrank K ↥(ℒ 0) : ℤ) + 2 * (Module.finrank K ↥(ℒ 1) : ℤ) - 2 := by
  intro N
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    intro hN L _ _ _ ℒ _ _ hnil hmax hn hsumN
    rcases eq_or_lt_of_le hN with rfl | hN4
    · exact schurDim_le_of_maximalClass_base ℒ hnil hmax hn hsumN
    · have hd : Module.finrank K ↥(derivedSubmodule ℒ) = N - 2 := by
        rw [isMaximalClass_iff] at hmax; omega
      have hne_der : derivedSubmodule ℒ ≠ ⊥ := fun h ↦ by rw [h, finrank_bot] at hd; omega
      obtain ⟨i, z, hz0, hzi, hzC, hzD⟩ :=
        exists_homogeneous_center_derived_of_nilpotent ℒ hnil hne_der
      let I : Submodule K L := Submodule.span K {z}
      have hI_ideal := isGradedIdeal_span_homogeneous_center ℒ hzi hzC
      have hI_der : I ≤ derivedSubmodule ℒ :=
        Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hzD)
      have hder_le : derivedSubmodule ℒ ≤ LinearMap.ker (LinearMap.flip (superWedge ℒ) z) := by
        intro w hw
        rw [LinearMap.mem_ker, LinearMap.flip_apply]
        exact superWedge_derived_center_eq_zero ℒ hzC hw
      have hWz_le : Module.finrank K ↥(Submodule.span K {u | ∃ x : L, ∃ w ∈ I,
          u = superWedge ℒ x w}) ≤ 2 := by
        rw [finrank_span_wedge_le_codim_ker_flip ℒ z, finrank_eq_even_add_odd ℒ, hsumN]
        have hmono := Submodule.finrank_mono hder_le
        omega
      let _ := decompositionQuotientGrading ℒ hI_ideal.isGradedSubmodule
      let _ := quotientLieSuperalgebra ℒ hI_ideal
      have hquot : Module.finrank K (SuperExteriorSquare K ℒ) ≤
          Module.finrank K (SuperExteriorSquare K (quotientGrading ℒ I)) +
            Module.finrank K ↥(Submodule.span K
              {u | ∃ x : L, ∃ w ∈ I, u = superWedge ℒ x w}) :=
        finrank_superExteriorSquare_le_quotient_add ℒ hI_ideal
      have hsum : Module.finrank K ↥(derivedSubmodule ℒ) + schurDim ℒ =
          Module.finrank K (SuperExteriorSquare K ℒ) :=
        finrank_derivedSubmodule_add_schurDim ℒ
      have hq_sum : Module.finrank K ↥(derivedSubmodule (quotientGrading ℒ I)) +
          schurDim (quotientGrading ℒ I) =
          Module.finrank K (SuperExteriorSquare K (quotientGrading ℒ I)) :=
        finrank_derivedSubmodule_add_schurDim (quotientGrading ℒ I)
      have hfq : Module.finrank K ↥(derivedSubmodule (quotientGrading ℒ I)) +
          Module.finrank K ↥I = Module.finrank K ↥(derivedSubmodule ℒ) :=
        finrank_derivedSubmodule_quotient ℒ hI_ideal hI_der
      have hI_fin : Module.finrank K ↥I = 1 := finrank_span_singleton hz0
      have hq_der : Module.finrank K ↥(derivedSubmodule (quotientGrading ℒ I)) = N - 3 := by
        omega
      have hdim_q : (Module.finrank K ↥(quotientGrading ℒ I i) + 1 = Module.finrank K ↥(ℒ i)) ∧
          (∀ j : ZMod 2, j ≠ i →
            Module.finrank K ↥(quotientGrading ℒ I j) = Module.finrank K ↥(ℒ j)) :=
        finrank_quotientGrading_of_span_homogeneous ℒ hz0 hzi
      have hq_nil := isNilpotent_quotient ℒ hI_ideal hnil
      have hq_sumN : Module.finrank K ↥(quotientGrading ℒ I 0) +
          Module.finrank K ↥(quotientGrading ℒ I 1) = N - 1 := by
        rcases eq_zero_or_eq_one i with rfl | rfl
        · have h0 := hdim_q.1; have h1 := hdim_q.2 1 (by decide); omega
        · have h0 := hdim_q.2 0 (by decide); have h1 := hdim_q.1; omega
      have hq_max : IsMaximalClass (quotientGrading ℒ I) := by
        rw [isMaximalClass_iff, hq_sumN, hq_der]; omega
      have hq_odd : 1 ≤ Module.finrank K ↥(quotientGrading ℒ I 1) := by
        rcases eq_zero_or_eq_one i with rfl | rfl
        · rw [hdim_q.2 1 (by decide)]; exact hn
        · have h2 := two_le_odd_of_homogeneous_center_derived_odd ℒ hn hz0 hzi hzC hzD
          have h1 := hdim_q.1; omega
      have hih := ih (N - 1) (by omega) (by omega) (quotientGrading ℒ I)
        hq_nil hq_max hq_odd hq_sumN
      have hschur_step : schurDim ℒ ≤ schurDim (quotientGrading ℒ I) + 1 := by omega
      rcases eq_zero_or_eq_one i with rfl | rfl
      · have h0 : (Module.finrank K ↥(quotientGrading ℒ I 0) : ℤ) =
            (Module.finrank K ↥(ℒ 0) : ℤ) - 1 := by
          have := hdim_q.1; omega
        have h1 : (Module.finrank K ↥(quotientGrading ℒ I 1) : ℤ) =
            (Module.finrank K ↥(ℒ 1) : ℤ) := by
          rw [hdim_q.2 1 (by decide)]
        rw [h0, h1] at hih
        omega
      · have h0 : (Module.finrank K ↥(quotientGrading ℒ I 0) : ℤ) =
            (Module.finrank K ↥(ℒ 0) : ℤ) := by
          rw [hdim_q.2 0 (by decide)]
        have h1 : (Module.finrank K ↥(quotientGrading ℒ I 1) : ℤ) =
            (Module.finrank K ↥(ℒ 1) : ℤ) - 1 := by
          have := hdim_q.1; omega
        rw [h0, h1] at hih
        omega

/-- Nayak `[9, Theorem 5.4]` (cited at `main.tex:170`): for a
finite-dimensional nilpotent Lie superalgebra `L` of superdimension `(m | n)` with `m + n ≥ 3`,
`n ≥ 1`, and `dim L² = m + n - 2`, `dim M(L) ≤ m + 2n - 2`. -/
theorem schurDim_le_of_maximalClass_odd_pos {K L : Type*} [Field K] [AddCommGroup L]
    [Module K L] [FiniteDimensional K L] (ℒ : ZMod 2 → Submodule K L)
    [DirectSum.Decomposition ℒ] [LieSuperalgebra K ℒ] [Invertible (2 : K)]
    (hnil : IsNilpotent ℒ) (hmax : IsMaximalClass ℒ)
    (hn : 1 ≤ Module.finrank K ↥(ℒ 1))
    (hN : 3 ≤ Module.finrank K ↥(ℒ 0) + Module.finrank K ↥(ℒ 1)) :
    (schurDim ℒ : ℤ) ≤
      (Module.finrank K ↥(ℒ 0) : ℤ) + 2 * (Module.finrank K ↥(ℒ 1) : ℤ) - 2 :=
  schurDim_le_of_maximalClass_aux K (Module.finrank K ↥(ℒ 0) + Module.finrank K ↥(ℒ 1))
    hN ℒ hnil hmax hn rfl

end NayakBound

/-! ### True non-vanishing `M(L) ≠ ⊥` for maximal-class nilpotent Lie superalgebras (`m + n ≥ 3`) -/

section SchurNonZero

private lemma isGradedIdeal_bracket_ideal_top {R L : Type*} [CommRing R] [AddCommGroup L]
    [Module R L] (ℒ : ZMod 2 → Submodule R L) [DirectSum.Decomposition ℒ]
    [LieSuperalgebra R ℒ] {I : Submodule R L} (hI : IsGradedIdeal ℒ I) :
    IsGradedIdeal ℒ (bracketSubmodule ℒ I ⊤) := by
  rw [isGradedIdeal_iff]
  refine ⟨isGradedSubmodule_bracketSubmodule hI.isGradedSubmodule (fun _ _ _ ↦ trivial), ?_⟩
  intro x hx y
  rw [bracketSubmodule_def] at hx
  induction hx using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨a, ha, b, _, rfl⟩ := h
    have hterm : ∀ {p q : ZMod 2} {u v : L}, u ∈ ℒ p → v ∈ ℒ q → u ∈ I →
        LieSuperalgebra.bracket ℒ (LieSuperalgebra.bracket ℒ u v) y ∈
          bracketSubmodule ℒ I ⊤ := by
      intro p q u v hu hv huI
      rw [bracket_bracket_left ℒ y hu hv]
      refine sub_mem (bracket_mem_bracketSubmodule_of_mem huI trivial) ?_
      have huy : LieSuperalgebra.bracket ℒ u y ∈ I := hI.bracket_mem_left huI y
      have hmem := bracket_mem_bracketSubmodule_symm hI.isGradedSubmodule
        (fun _ _ _ ↦ trivial) huy (Submodule.mem_top (x := v))
      rcases Int.units_eq_one_or (koszulSign p q) with h | h <;> simpa [h] using hmem
    rw [← proj_zero_add_proj_one ℒ a, ← proj_zero_add_proj_one ℒ b]
    simp only [map_add, LinearMap.add_apply]
    refine add_mem (add_mem ?_ ?_) (add_mem ?_ ?_)
    · exact hterm (proj_mem ℒ 0 a) (proj_mem ℒ 0 b) (hI.isGradedSubmodule 0 a ha)
    · exact hterm (proj_mem ℒ 1 a) (proj_mem ℒ 0 b) (hI.isGradedSubmodule 1 a ha)
    · exact hterm (proj_mem ℒ 0 a) (proj_mem ℒ 1 b) (hI.isGradedSubmodule 0 a ha)
    · exact hterm (proj_mem ℒ 1 a) (proj_mem ℒ 1 b) (hI.isGradedSubmodule 1 a ha)
  | zero => simp [zero_mem]
  | add _ _ _ _ hx1 hx2 =>
    rw [map_add, LinearMap.add_apply]; exact add_mem hx1 hx2
  | smul r _ _ hx1 =>
    rw [map_smul, LinearMap.smul_apply]; exact Submodule.smul_mem _ r hx1

private lemma bracketSubmodule_lowerCentralSeries_derived {R L : Type*} [CommRing R]
    [AddCommGroup L] [Module R L] (ℒ : ZMod 2 → Submodule R L)
    [DirectSum.Decomposition ℒ] [LieSuperalgebra R ℒ] (k : ℕ) (hk : 1 ≤ k) :
    bracketSubmodule ℒ (lowerCentralSeries ℒ k) (derivedSubmodule ℒ) ≤
      lowerCentralSeries ℒ (k + 2) := by
  rw [bracketSubmodule_le_iff]
  intro a ha b hb
  have hIk := isGradedIdeal_lowerCentralSeries ℒ k hk
  have hIk1 := isGradedIdeal_lowerCentralSeries ℒ (k + 1) (by omega)
  rw [derivedSubmodule_def] at hb
  induction hb using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨u, v, rfl⟩ := h
    have hterm : ∀ {p q r : ZMod 2} {a' u' v' : L},
        a' ∈ ℒ p → u' ∈ ℒ q → v' ∈ ℒ r → a' ∈ lowerCentralSeries ℒ k →
        LieSuperalgebra.bracket ℒ a' (LieSuperalgebra.bracket ℒ u' v') ∈
          lowerCentralSeries ℒ (k + 2) := by
      intro p q r a' u' v' ha' hu' hv' ha'k
      rw [bracket_jacobi v' ha' hu',
        lowerCentralSeries_add_one ℒ (k + 1) (by omega)]
      refine add_mem ?_ ?_
      · have hau : LieSuperalgebra.bracket ℒ a' u' ∈ lowerCentralSeries ℒ (k + 1) := by
          rw [lowerCentralSeries_add_one ℒ k hk]
          exact bracket_mem_bracketSubmodule_of_mem ha'k (Submodule.mem_top (x := u'))
        exact bracket_mem_bracketSubmodule_of_mem hau (Submodule.mem_top (x := v'))
      · have hav : LieSuperalgebra.bracket ℒ a' v' ∈ lowerCentralSeries ℒ (k + 1) := by
          rw [lowerCentralSeries_add_one ℒ k hk]
          exact bracket_mem_bracketSubmodule_of_mem ha'k (Submodule.mem_top (x := v'))
        have hmem := bracket_mem_bracketSubmodule_symm hIk1.isGradedSubmodule
          (fun _ _ _ ↦ trivial) hav (Submodule.mem_top (x := u'))
        rcases Int.units_eq_one_or (koszulSign p q) with h | h <;> simpa [h] using hmem
    have hsplit : ∀ {p : ZMod 2} {a' : L}, a' ∈ ℒ p → a' ∈ lowerCentralSeries ℒ k →
        LieSuperalgebra.bracket ℒ a' (LieSuperalgebra.bracket ℒ u v) ∈
          lowerCentralSeries ℒ (k + 2) := by
      intro p a' ha' ha'k
      rw [← proj_zero_add_proj_one ℒ u, ← proj_zero_add_proj_one ℒ v]
      simp only [map_add, LinearMap.add_apply]
      refine add_mem (add_mem ?_ ?_) (add_mem ?_ ?_)
      · exact hterm ha' (proj_mem ℒ 0 u) (proj_mem ℒ 0 v) ha'k
      · exact hterm ha' (proj_mem ℒ 1 u) (proj_mem ℒ 0 v) ha'k
      · exact hterm ha' (proj_mem ℒ 0 u) (proj_mem ℒ 1 v) ha'k
      · exact hterm ha' (proj_mem ℒ 1 u) (proj_mem ℒ 1 v) ha'k
    rw [← proj_zero_add_proj_one ℒ a, map_add, LinearMap.add_apply]
    exact add_mem (hsplit (proj_mem ℒ 0 a) (hIk.isGradedSubmodule 0 a ha))
      (hsplit (proj_mem ℒ 1 a) (hIk.isGradedSubmodule 1 a ha))
  | zero => simp [zero_mem]
  | add _ _ _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul r _ _ hx => rw [map_smul]; exact Submodule.smul_mem _ r hx

private lemma range_eq_top_of_sup_derived_eq_top_of_isNilpotent {R L : Type*} [CommRing R]
    [AddCommGroup L] [Module R L] (ℒ : ZMod 2 → Submodule R L) [DirectSum.Decomposition ℒ]
    [LieSuperalgebra R ℒ] (hnil : IsNilpotent ℒ) (M : Submodule R L)
    (hclosed : ∀ a ∈ M, ∀ b ∈ M, LieSuperalgebra.bracket ℒ a b ∈ M)
    (hsup2 : M ⊔ derivedSubmodule ℒ = ⊤) :
    M = ⊤ := by
  have hsup_all : ∀ k : ℕ, 1 ≤ k → M ⊔ lowerCentralSeries ℒ k = ⊤ := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => rw [lowerCentralSeries_one, sup_top_eq]
    | succ m hm ih =>
      rcases eq_or_lt_of_le hm with rfl | hm2
      · rwa [show (1 : ℕ) + 1 = 2 from rfl, lowerCentralSeries_two]
      · have hsplit2 : ∀ x : L, ∃ m2 ∈ M, ∃ d2 ∈ derivedSubmodule ℒ, m2 + d2 = x := by
          intro x
          have hx : x ∈ M ⊔ derivedSubmodule ℒ := hsup2 ▸ Submodule.mem_top
          obtain ⟨m2, hm2, d2, hd2, hsum⟩ := Submodule.mem_sup.mp hx
          exact ⟨m2, hm2, d2, hd2, hsum⟩
        have hsplitm : ∀ x : L, ∃ mk ∈ M, ∃ yk ∈ lowerCentralSeries ℒ m, mk + yk = x := by
          intro x
          have hx : x ∈ M ⊔ lowerCentralSeries ℒ m := ih ▸ Submodule.mem_top
          exact Submodule.mem_sup.mp hx
        have hstep : lowerCentralSeries ℒ m ≤ M ⊔ lowerCentralSeries ℒ (m + 1) := by
          have hm1 : 1 ≤ m - 1 := by omega
          have hm_eq : m = (m - 1) + 1 := by omega
          conv_lhs => rw [hm_eq, lowerCentralSeries_add_one ℒ (m - 1) hm1]
          rw [bracketSubmodule_le_iff]
          intro a ha b _
          obtain ⟨m1, hm1M, a', ha'm, hsum_a⟩ := hsplitm a
          have hm1_lcs : m1 ∈ lowerCentralSeries ℒ (m - 1) := by
            have ha'k : a' ∈ lowerCentralSeries ℒ (m - 1) :=
              lowerCentralSeries_antitone ℒ hm1 hm (by omega) ha'm
            have heq : m1 = a - a' := eq_sub_of_add_eq hsum_a
            rw [heq]; exact sub_mem ha ha'k
          obtain ⟨m2, hm2M, d2, hd2, hsum_b⟩ := hsplit2 b
          rw [← hsum_a, ← hsum_b]
          simp only [map_add, LinearMap.add_apply]
          have h11 : LieSuperalgebra.bracket ℒ m1 m2 ∈ M ⊔ lowerCentralSeries ℒ (m + 1) :=
            Submodule.mem_sup_left (hclosed m1 hm1M m2 hm2M)
          have h12 : LieSuperalgebra.bracket ℒ m1 d2 ∈ M ⊔ lowerCentralSeries ℒ (m + 1) := by
            refine Submodule.mem_sup_right ?_
            have hmem := bracketSubmodule_lowerCentralSeries_derived ℒ (m - 1) hm1
              (bracket_mem_bracketSubmodule_of_mem hm1_lcs hd2)
            rwa [show (m - 1) + 2 = (m - 1) + 1 + 1 from by omega, ← hm_eq] at hmem
          have h212 : LieSuperalgebra.bracket ℒ a' (m2 + d2) ∈
              M ⊔ lowerCentralSeries ℒ (m + 1) := by
            refine Submodule.mem_sup_right ?_
            rw [lowerCentralSeries_add_one ℒ m hm]
            exact bracket_mem_bracketSubmodule_of_mem ha'm (Submodule.mem_top (x := m2 + d2))
          have hsum_add : LieSuperalgebra.bracket ℒ m1 m2 + LieSuperalgebra.bracket ℒ a' m2 +
              (LieSuperalgebra.bracket ℒ m1 d2 + LieSuperalgebra.bracket ℒ a' d2) =
              LieSuperalgebra.bracket ℒ m1 m2 + LieSuperalgebra.bracket ℒ m1 d2 +
                LieSuperalgebra.bracket ℒ a' (m2 + d2) := by
            simp only [map_add]; abel
          rw [hsum_add]
          exact add_mem (add_mem h11 h12) h212
        rw [eq_top_iff]
        calc (⊤ : Submodule R L)
            = M ⊔ lowerCentralSeries ℒ m := ih.symm
          _ ≤ M ⊔ (M ⊔ lowerCentralSeries ℒ (m + 1)) := sup_le_sup_left hstep M
          _ = M ⊔ lowerCentralSeries ℒ (m + 1) := by rw [← sup_assoc, sup_idem]
  obtain ⟨c, hc, hbot⟩ := isNilpotent_iff.mp hnil
  have htop := hsup_all (c + 1) (by omega)
  rwa [hbot, sup_bot_eq] at htop

private lemma map_derivedSubmodule_le {R L₁ L₂ : Type*} [CommRing R] [AddCommGroup L₁]
    [Module R L₁] [AddCommGroup L₂] [Module R L₂] {ℒ₁ : ZMod 2 → Submodule R L₁}
    {ℒ₂ : ZMod 2 → Submodule R L₂} [DirectSum.Decomposition ℒ₁] [DirectSum.Decomposition ℒ₂]
    [LieSuperalgebra R ℒ₁] [LieSuperalgebra R ℒ₂] (f : ℒ₁ →ₗₛ[R] ℒ₂) :
    (derivedSubmodule ℒ₁).map f.toLinearMap ≤ derivedSubmodule ℒ₂ := by
  rw [Submodule.map_le_iff_le_comap, derivedSubmodule_le_iff]
  intro x y
  change f (LieSuperalgebra.bracket ℒ₁ x y) ∈ derivedSubmodule ℒ₂
  rw [f.map_bracket]
  exact bracket_mem_derivedSubmodule ℒ₂ (f x) (f y)

private lemma map_lowerCentralSeries_le {R L₁ L₂ : Type*} [CommRing R] [AddCommGroup L₁]
    [Module R L₁] [AddCommGroup L₂] [Module R L₂] {ℒ₁ : ZMod 2 → Submodule R L₁}
    {ℒ₂ : ZMod 2 → Submodule R L₂} [DirectSum.Decomposition ℒ₁] [DirectSum.Decomposition ℒ₂]
    [LieSuperalgebra R ℒ₁] [LieSuperalgebra R ℒ₂] (f : ℒ₁ →ₗₛ[R] ℒ₂) :
    ∀ k : ℕ, 1 ≤ k → (lowerCentralSeries ℒ₁ k).map f.toLinearMap ≤ lowerCentralSeries ℒ₂ k := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base =>
    rw [lowerCentralSeries_one, lowerCentralSeries_one]
    exact le_top
  | succ m hm ih =>
    rw [Submodule.map_le_iff_le_comap, lowerCentralSeries_add_one ℒ₁ m hm,
      lowerCentralSeries_add_one ℒ₂ m hm, bracketSubmodule_le_iff]
    intro a ha b _
    change f (LieSuperalgebra.bracket ℒ₁ a b) ∈ bracketSubmodule ℒ₂ (lowerCentralSeries ℒ₂ m) ⊤
    rw [f.map_bracket]
    exact bracket_mem_bracketSubmodule_of_mem (ih (Submodule.mem_map_of_mem ha))
      (Submodule.mem_top (x := f b))

/-- True replacement for broken Theorem `t1.14` (`main.tex:135`) in maximal-class arguments:
every finite-dimensional nilpotent Lie superalgebra of maximal class (`dim L² = m + n - 2`) with
total dimension `m + n ≥ 3` over a field `K` (`[Invertible (2 : K)]`) has `M(L) ≠ ⊥`. -/
theorem schurMultiplier_ne_bot_of_maximalClass {K L : Type*} [Field K] [AddCommGroup L]
    [Module K L] [FiniteDimensional K L] (ℒ : ZMod 2 → Submodule K L)
    [DirectSum.Decomposition ℒ] [LieSuperalgebra K ℒ] [Invertible (2 : K)]
    (hnil : IsNilpotent ℒ) (hmax : IsMaximalClass ℒ)
    (hN : 3 ≤ Module.finrank K ↥(ℒ 0) + Module.finrank K ↥(ℒ 1)) :
    SchurMultiplier K ℒ ≠ ⊥ := by
  classical
  let D : Submodule K L := derivedSubmodule ℒ
  have hD : IsGradedIdeal ℒ D := isGradedIdeal_derivedSubmodule ℒ
  let _ := decompositionQuotientGrading ℒ hD.isGradedSubmodule
  let _ := quotientLieSuperalgebra ℒ hD
  let Q := quotientGrading ℒ D
  have hdim_D : Module.finrank K ↥D = Module.finrank K ↥(ℒ 0) + Module.finrank K ↥(ℒ 1) - 2 :=
    (isMaximalClass_iff).mp hmax
  have hdim_Q : Module.finrank K (L ⧸ D) = 2 := by
    have hq := Submodule.finrank_quotient_add_finrank D
    rw [finrank_eq_even_add_odd ℒ, hdim_D] at hq
    omega
  have hdim_Q_split : Module.finrank K ↥(Q 0) + Module.finrank K ↥(Q 1) = 2 := by
    rw [← finrank_eq_even_add_odd Q, hdim_Q]
  let d₀ := Module.finrank K ↥(Q 0)
  let d₁ := Module.finrank K ↥(Q 1)
  let b₀ : Module.Basis (Fin d₀) K ↥(Q 0) := Module.finBasis K ↥(Q 0)
  let b₁ : Module.Basis (Fin d₁) K ↥(Q 1) := Module.finBasis K ↥(Q 1)
  have hcardX : Fintype.card (Fin d₀ ⊕ Fin d₁) = 2 := by
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
    exact hdim_Q_split
  obtain ⟨x₀, x₁, hx_ne⟩ := Fintype.one_lt_card_iff.mp (by rw [hcardX]; decide)
  have hlift₀ : ∀ i : Fin d₀, ∃ g : L, g ∈ ℒ 0 ∧ D.mkQ g = (b₀ i : L ⧸ D) := fun i ↦
    mem_quotientGrading_iff.mp (b₀ i).2
  have hlift₁ : ∀ j : Fin d₁, ∃ g : L, g ∈ ℒ 1 ∧ D.mkQ g = (b₁ j : L ⧸ D) := fun j ↦
    mem_quotientGrading_iff.mp (b₁ j).2
  let g₀ : Fin d₀ → ↥(ℒ 0) := fun i ↦ ⟨(hlift₀ i).choose, (hlift₀ i).choose_spec.1⟩
  let g₁ : Fin d₁ → ↥(ℒ 1) := fun j ↦ ⟨(hlift₁ j).choose, (hlift₁ j).choose_spec.1⟩
  have hgm₀ : ∀ i : Fin d₀, D.mkQ (g₀ i : L) = (b₀ i : L ⧸ D) := fun i ↦
    (hlift₀ i).choose_spec.2
  have hgm₁ : ∀ j : Fin d₁, D.mkQ (g₁ j : L) = (b₁ j : L ⧸ D) := fun j ↦
    (hlift₁ j).choose_spec.2
  let φ : freeLieSuperGrading K (Fin d₀) (Fin d₁) →ₗₛ[K] ℒ :=
    FreeLieSuperalgebra.lift g₀ g₁
  have hφ_of₀ : ∀ i : Fin d₀, φ (FreeLieSuperalgebra.ofEven K i) = (g₀ i : L) :=
    FreeLieSuperalgebra.lift_ofEven_apply g₀ g₁
  have hφ_of₁ : ∀ j : Fin d₁, φ (FreeLieSuperalgebra.ofOdd K j) = (g₁ j : L) :=
    FreeLieSuperalgebra.lift_ofOdd_apply g₀ g₁
  have hsup2 : LinearMap.range φ.toLinearMap ⊔ D = ⊤ := by
    rw [eq_top_iff]
    intro y _
    have hq_decomp : D.mkQ y =
        ((proj Q 0 (D.mkQ y) : L ⧸ D) + (proj Q 1 (D.mkQ y) : L ⧸ D)) :=
      (proj_zero_add_proj_one Q (D.mkQ y)).symm
    let u₀ := b₀.repr ⟨proj Q 0 (D.mkQ y), proj_mem Q 0 (D.mkQ y)⟩
    let u₁ := b₁.repr ⟨proj Q 1 (D.mkQ y), proj_mem Q 1 (D.mkQ y)⟩
    let m : L := (∑ i : Fin d₀, u₀ i • (g₀ i : L)) + (∑ j : Fin d₁, u₁ j • (g₁ j : L))
    have hm_range : m ∈ LinearMap.range φ.toLinearMap := by
      refine ⟨(∑ i : Fin d₀, u₀ i • FreeLieSuperalgebra.ofEven K (X₁ := Fin d₁) i) +
          (∑ j : Fin d₁, u₁ j • FreeLieSuperalgebra.ofOdd K (X₀ := Fin d₀) j), ?_⟩
      simp only [map_add, map_sum, map_smul, Hom.toLinearMap_apply, hφ_of₀, hφ_of₁]
      rfl
    have hm_mkQ : D.mkQ m = D.mkQ y := by
      have hsum₀ : (⟨proj Q 0 (D.mkQ y), proj_mem Q 0 (D.mkQ y)⟩ : ↥(Q 0)) =
          ∑ i : Fin d₀, u₀ i • b₀ i := (b₀.sum_repr _).symm
      have hsum₁ : (⟨proj Q 1 (D.mkQ y), proj_mem Q 1 (D.mkQ y)⟩ : ↥(Q 1)) =
          ∑ j : Fin d₁, u₁ j • b₁ j := (b₁.sum_repr _).symm
      have hp₀ : proj Q 0 (D.mkQ y) = ∑ i : Fin d₀, u₀ i • (b₀ i : L ⧸ D) := by
        simpa only [Submodule.coe_sum, Submodule.coe_smul] using congrArg Subtype.val hsum₀
      have hp₁ : proj Q 1 (D.mkQ y) = ∑ j : Fin d₁, u₁ j • (b₁ j : L ⧸ D) := by
        simpa only [Submodule.coe_sum, Submodule.coe_smul] using congrArg Subtype.val hsum₁
      dsimp only [m]
      simp only [map_add, map_sum, map_smul, hgm₀, hgm₁]
      rw [← hp₀, ← hp₁, proj_zero_add_proj_one Q (D.mkQ y)]
    have hy_sub : y - m ∈ D := by
      rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, map_sub, hm_mkQ, sub_self]
    rw [show y = m + (y - m) by abel]
    exact Submodule.add_mem_sup hm_range hy_sub
  have hrange_top : LinearMap.range φ.toLinearMap = ⊤ :=
    range_eq_top_of_sup_derived_eq_top_of_isNilpotent ℒ hnil (LinearMap.range φ.toLinearMap)
      (fun _ ⟨u, hu⟩ _ ⟨v, hv⟩ ↦ ⟨LieSuperalgebra.bracket _ u v, by
        change φ _ = _
        rw [φ.map_bracket, ← Hom.toLinearMap_apply, ← Hom.toLinearMap_apply, hu, hv]⟩)
      hsup2
  have hφ_surj : Function.Surjective φ := fun y ↦ by
    have hy : y ∈ LinearMap.range φ.toLinearMap := hrange_top ▸ Submodule.mem_top
    exact hy
  let F := FreeLieSuperalgebra K (Fin d₀) (Fin d₁)
  let ℱ := freeLieSuperGrading K (Fin d₀) (Fin d₁)
  let R : Submodule K F := LinearMap.ker φ.toLinearMap
  have hR_ideal : IsGradedIdeal ℱ R := φ.isGradedIdeal_kerSubmodule
  let S : Submodule K F := bracketSubmodule ℱ R ⊤
  have hS_ideal : IsGradedIdeal ℱ S := isGradedIdeal_bracket_ideal_top ℱ hR_ideal
  have hS_le_R : S ≤ R := by
    rw [bracketSubmodule_le_iff]
    intro r hr y _
    exact hR_ideal.bracket_mem_left hr y
  let ψ : (L ⧸ D) →ₗ[K] F :=
    { toFun := fun q ↦
        (∑ i : Fin d₀,
          b₀.repr ⟨proj Q 0 q, proj_mem Q 0 q⟩ i • FreeLieSuperalgebra.ofEven K (X₁ := Fin d₁) i) +
        (∑ j : Fin d₁,
          b₁.repr ⟨proj Q 1 q, proj_mem Q 1 q⟩ j • FreeLieSuperalgebra.ofOdd K (X₀ := Fin d₀) j)
      map_add' := fun q₁ q₂ ↦ by
        have hadd0 : (⟨proj Q 0 (q₁ + q₂), proj_mem Q 0 (q₁ + q₂)⟩ : ↥(Q 0)) =
            ⟨proj Q 0 q₁, proj_mem Q 0 q₁⟩ + ⟨proj Q 0 q₂, proj_mem Q 0 q₂⟩ :=
          Subtype.ext (map_add (proj Q 0) q₁ q₂)
        have hadd1 : (⟨proj Q 1 (q₁ + q₂), proj_mem Q 1 (q₁ + q₂)⟩ : ↥(Q 1)) =
            ⟨proj Q 1 q₁, proj_mem Q 1 q₁⟩ + ⟨proj Q 1 q₂, proj_mem Q 1 q₂⟩ :=
          Subtype.ext (map_add (proj Q 1) q₁ q₂)
        rw [hadd0, hadd1, map_add, map_add]
        simp only [Finsupp.add_apply, add_smul, Finset.sum_add_distrib]
        abel
      map_smul' := fun r q ↦ by
        have hsm0 : (⟨proj Q 0 (r • q), proj_mem Q 0 (r • q)⟩ : ↥(Q 0)) =
            r • ⟨proj Q 0 q, proj_mem Q 0 q⟩ :=
          Subtype.ext (map_smul (proj Q 0) r q)
        have hsm1 : (⟨proj Q 1 (r • q), proj_mem Q 1 (r • q)⟩ : ↥(Q 1)) =
            r • ⟨proj Q 1 q, proj_mem Q 1 q⟩ :=
          Subtype.ext (map_smul (proj Q 1) r q)
        dsimp only [RingHom.id_apply]
        rw [hsm0, hsm1, map_smul, map_smul]
        simp only [Finsupp.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum, smul_add] }
  have hψ_left : ∀ v ∈ Submodule.span K (Set.range (Sum.elim
      (FreeLieSuperalgebra.ofEven K (X₁ := Fin d₁))
      (FreeLieSuperalgebra.ofOdd K (X₀ := Fin d₀)))),
      ψ (D.mkQ (φ v)) = v := by
    intro v hv
    induction hv using Submodule.span_induction with
    | mem _ h =>
      obtain ⟨x, rfl⟩ := h
      rcases x with i | j
      · dsimp only [Sum.elim_inl]
        rw [hφ_of₀, hgm₀]
        have hp0 : (⟨proj Q 0 (b₀ i : L ⧸ D), proj_mem Q 0 (b₀ i : L ⧸ D)⟩ : ↥(Q 0)) = b₀ i :=
          Subtype.ext (proj_of_mem_same Q (b₀ i).2)
        have hp1 : (⟨proj Q 1 (b₀ i : L ⧸ D), proj_mem Q 1 (b₀ i : L ⧸ D)⟩ : ↥(Q 1)) = 0 :=
          Subtype.ext (proj_of_mem_ne Q (b₀ i).2 (by decide))
        dsimp only [ψ, LinearMap.coe_mk, AddHom.coe_mk]
        rw [hp0, hp1, map_zero, b₀.repr_self]
        simp [Finsupp.single_apply]
      · dsimp only [Sum.elim_inr]
        rw [hφ_of₁, hgm₁]
        have hp0 : (⟨proj Q 0 (b₁ j : L ⧸ D), proj_mem Q 0 (b₁ j : L ⧸ D)⟩ : ↥(Q 0)) = 0 :=
          Subtype.ext (proj_of_mem_ne Q (b₁ j).2 (by decide))
        have hp1 : (⟨proj Q 1 (b₁ j : L ⧸ D), proj_mem Q 1 (b₁ j : L ⧸ D)⟩ : ↥(Q 1)) = b₁ j :=
          Subtype.ext (proj_of_mem_same Q (b₁ j).2)
        dsimp only [ψ, LinearMap.coe_mk, AddHom.coe_mk]
        rw [hp0, hp1, map_zero, b₁.repr_self]
        simp [Finsupp.single_apply]
    | zero => simp
    | add _ _ _ _ ha hb => rw [map_add φ, map_add, map_add, ha, hb]
    | smul r _ _ ha => rw [map_smul φ, map_smul, map_smul, ha]
  have hdeg1_idem : ∀ v ∈ Submodule.span K (Set.range (Sum.elim
      (FreeLieSuperalgebra.ofEven K (X₁ := Fin d₁))
      (FreeLieSuperalgebra.ofOdd K (X₀ := Fin d₀)))),
      degProj K 1 v = v := by
    intro v hv
    induction hv using Submodule.span_induction with
    | mem _ h =>
      obtain ⟨x, rfl⟩ := h
      rcases x with i | j
      · simp [degProj_ofEven]
      · simp [degProj_ofOdd]
    | zero => simp
    | add _ _ _ _ ha hb => rw [map_add, ha, hb]
    | smul r _ _ ha => rw [map_smul, ha]
  have hR_le_der : R ≤ derivedSubmodule ℱ := by
    intro r hr
    let v := degProj K 1 r
    have hv_span : v ∈ Submodule.span K (Set.range (Sum.elim
        (FreeLieSuperalgebra.ofEven K (X₁ := Fin d₁))
        (FreeLieSuperalgebra.ofOdd K (X₀ := Fin d₀)))) :=
      degProj_one_mem_span_of K r
    have hsub_deg : degProj K 1 (r - v) = 0 := by
      rw [map_sub, hdeg1_idem v hv_span, sub_self]
    have hsub_der : r - v ∈ derivedSubmodule ℱ :=
      mem_derivedSubmodule_of_degProj_one_eq_zero K hsub_deg
    have hφ_sub : φ (r - v) ∈ D := map_derivedSubmodule_le φ (Submodule.mem_map_of_mem hsub_der)
    have hr0 : φ r = 0 := LinearMap.mem_ker.mp hr
    have hmkQ_v : D.mkQ (φ v) = 0 := by
      have h1 : D.mkQ (φ (r - v)) = 0 := (Submodule.mkQ_apply _ _).trans
        ((Submodule.Quotient.mk_eq_zero _).mpr hφ_sub)
      have hsub : φ (r - v) = φ r - φ v := map_sub φ r v
      rw [hsub, hr0, zero_sub, map_neg, neg_eq_zero] at h1
      exact h1
    have hv0 : v = 0 := by
      rw [← hψ_left v hv_span, hmkQ_v, map_zero]
    exact mem_derivedSubmodule_of_degProj_one_eq_zero K hv0
  have hR_ne : R ≠ ⊥ := by
    obtain ⟨c, hc1, hcbot⟩ := isNilpotent_iff.mp hnil
    have hfree_ne := lowerCentralSeries_freeLieSuperGrading_ne_bot (R := K) hx_ne c
    obtain ⟨r, hr_lcs, hr0⟩ := (Submodule.ne_bot_iff _).mp hfree_ne
    have hr_ker : r ∈ R := by
      rw [LinearMap.mem_ker, Hom.toLinearMap_apply]
      have hmem : φ r ∈ lowerCentralSeries ℒ (c + 1) :=
        map_lowerCentralSeries_le φ (c + 1) (by omega) (Submodule.mem_map_of_mem hr_lcs)
      rwa [hcbot, Submodule.mem_bot] at hmem
    exact (Submodule.ne_bot_iff _).mpr ⟨r, hr_ker, hr0⟩
  have hS_ne_R : ∃ u ∈ R, u ∉ S := by
    by_contra hnone
    push Not at hnone
    have hex_deg : ∃ d : ℕ, ∃ u ∈ R, degProj K d u ≠ 0 := by
      obtain ⟨u₀, hu₀R, hu₀_ne⟩ := (Submodule.ne_bot_iff _).mp hR_ne
      obtain ⟨d, hd⟩ := exists_degProj_ne_zero_of_ne_zero K hu₀_ne
      exact ⟨d, u₀, hu₀R, hd⟩
    let d_min := Nat.find hex_deg
    obtain ⟨u, huR, hu_ne⟩ := Nat.find_spec hex_deg
    have hmin : ∀ a ∈ R, ∀ d' < d_min, degProj K d' a = 0 := by
      intro a ha d' hd'
      by_contra hne0
      exact Nat.find_min hex_deg hd' ⟨a, ha, hne0⟩
    have hS_ker : S ≤ LinearMap.ker (degProj K (X₀ := Fin d₀) (X₁ := Fin d₁) d_min) := by
      rw [bracketSubmodule_le_iff]
      intro a ha b _
      rw [LinearMap.mem_ker]
      exact degProj_bracket_eq_zero_of_lt K (hmin a ha) b d_min (Nat.lt_succ_self d_min)
    exact hu_ne (LinearMap.mem_ker.mp (hS_ker (hnone u huR)))
  obtain ⟨u, huR, huS⟩ := hS_ne_R
  let _ := decompositionQuotientGrading ℱ hS_ideal.isGradedSubmodule
  let _ := quotientLieSuperalgebra ℱ hS_ideal
  let ℋ := quotientGrading ℱ S
  let π : ℋ →ₗₛ[K] ℒ :=
    { toLinearMap := S.liftQ φ.toLinearMap hS_le_R
      map_mem' := fun {k q} hq ↦ by
        obtain ⟨x, hx, rfl⟩ := mem_quotientGrading_iff.mp hq
        change φ x ∈ ℒ k
        exact φ.map_mem hx
      map_bracket' := fun q₁ q₂ ↦ by
        obtain ⟨x₁, rfl⟩ := Submodule.mkQ_surjective S q₁
        obtain ⟨x₂, rfl⟩ := Submodule.mkQ_surjective S q₂
        rw [Submodule.mkQ_apply, Submodule.mkQ_apply, quotientLieSuperalgebra_bracket_mk]
        change φ (LieSuperalgebra.bracket ℱ x₁ x₂) = LieSuperalgebra.bracket ℒ (φ x₁) (φ x₂)
        exact φ.map_bracket x₁ x₂ }
  have hπ_surj : Function.Surjective π := fun y ↦ by
    obtain ⟨x, hx⟩ := hφ_surj y
    exact ⟨S.mkQ x, hx⟩
  have hπ_cent : LinearMap.ker π.toLinearMap ≤ centerSubmodule ℋ := by
    intro q hq
    obtain ⟨a, rfl⟩ := Submodule.mkQ_surjective S q
    have haR : a ∈ R := LinearMap.mem_ker.mp hq
    rw [mem_centerSubmodule_iff]
    intro q'
    obtain ⟨b, rfl⟩ := Submodule.mkQ_surjective S q'
    rw [Submodule.mkQ_apply, Submodule.mkQ_apply, quotientLieSuperalgebra_bracket_mk,
      Submodule.Quotient.mk_eq_zero]
    exact bracket_mem_bracketSubmodule_of_mem haR (Submodule.mem_top (x := b))
  have hqu_ker : S.mkQ u ∈ LinearMap.ker π.toLinearMap := by
    rw [LinearMap.mem_ker]
    exact LinearMap.mem_ker.mp huR
  have hqu_der : S.mkQ u ∈ derivedSubmodule ℋ := by
    rw [derivedSubmodule_quotient ℱ hS_ideal]
    exact Submodule.mem_map_of_mem (hR_le_der huR)
  have hqu_ne : S.mkQ u ≠ 0 := fun h ↦ by
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at h
    exact huS h
  obtain ⟨m, hm⟩ := centralExtensionTransgression_surjective π hπ_surj hπ_cent
    ⟨S.mkQ u, hqu_ker, hqu_der⟩
  intro hM_bot
  have hm0 : m = 0 := by
    apply Subtype.ext
    have hmem : (m : SuperExteriorSquare K ℒ) ∈ (⊥ : Submodule K _) := hM_bot ▸ m.2
    exact (Submodule.mem_bot K).mp hmem
  rw [hm0, map_zero] at hm
  exact hqu_ne (congrArg Subtype.val hm.symm)

end SchurNonZero

/-! ### Theorems `t1.15` (`main.tex:165-173`) and `t1.16` (`main.tex:175-189`) -/

section Theorems115And116

private lemma two_dvd_tInvariant_num (m n : ℤ) : 2 ∣ (n + m) ^ 2 + (n - m) := by
  have hid : (n + m) ^ 2 + (n - m) = (n + m) * (n + m - 1) + 2 * n := by ring
  rw [hid]
  refine dvd_add ?_ (dvd_mul_right 2 n)
  rcases Int.even_or_odd (n + m) with ⟨k, hk⟩ | ⟨k, hk⟩
  · exact ⟨k * (n + m - 1), by rw [hk]; ring⟩
  · exact ⟨(n + m) * k, by rw [hk]; ring⟩

/-- Theorem `t1.15` (`main.tex:165-168`): if `L` is a finite-dimensional nilpotent Lie superalgebra
of superdimension `(m | n)` over a field `K` (`[Invertible (2 : K)]`) with `m + n > 2`, `n ≥ 1`,
and `dim L² = m + n - 2`, then `(n + m)(n + m - 3) + 4 ≤ 2 t(L) < (n + m)^2 + n - m`.
Proved unconditionally from `schurDim_le_of_maximalClass_odd_pos` (`[9, Theorem 5.4]`) and
`schurMultiplier_ne_bot_of_maximalClass` without relying on the false cited Theorem `t1.14`. -/
theorem theorem_1_15 {K L : Type*} [Field K] [AddCommGroup L] [Module K L]
    [FiniteDimensional K L] (ℒ : ZMod 2 → Submodule K L) [DirectSum.Decomposition ℒ]
    [LieSuperalgebra K ℒ] [Invertible (2 : K)] (hnil : IsNilpotent ℒ)
    (hmax : IsMaximalClass ℒ) (hn : 1 ≤ Module.finrank K ↥(ℒ 1))
    (hN : 3 ≤ Module.finrank K ↥(ℒ 0) + Module.finrank K ↥(ℒ 1)) :
    let m : ℤ := (Module.finrank K ↥(ℒ 0) : ℤ)
    let n : ℤ := (Module.finrank K ↥(ℒ 1) : ℤ)
    (n + m) * (n + m - 3) + 4 ≤ 2 * tInvariant ℒ ∧
      2 * tInvariant ℒ < (n + m) ^ 2 + n - m := by
  intro m n
  have hup := schurDim_le_of_maximalClass_odd_pos ℒ hnil hmax hn hN
  have hne := schurMultiplier_ne_bot_of_maximalClass ℒ hnil hmax hN
  have hs_pos : (1 : ℤ) ≤ (schurDim ℒ : ℤ) := by
    have : Module.Finite K (SuperExteriorSquare K ℒ) := Module.Finite.quotient K _
    have : Module.Finite K ↥(SchurMultiplier K ℒ) := inferInstance
    have hpos : 0 < schurDim ℒ := by
      by_contra h0
      have h0' : Module.finrank K ↥(SchurMultiplier K ℒ) = 0 := by
        rw [schurDim_def] at h0; omega
      exact hne (Submodule.finrank_eq_zero.mp h0')
    exact Int.ofNat_le.mpr hpos
  have ht := tInvariant_def ℒ
  have hdvd := two_dvd_tInvariant_num m n
  have h2t : 2 * tInvariant ℒ = (n + m) ^ 2 + (n - m) - 2 * (schurDim ℒ : ℤ) := by
    rw [ht, mul_sub, Int.mul_ediv_cancel' hdvd]
  change (schurDim ℒ : ℤ) ≤ m + 2 * n - 2 at hup
  have hlow : (n + m) * (n + m - 3) + 4 ≤ 2 * tInvariant ℒ := by
    have hid : (n + m) * (n + m - 3) + 4 = (n + m) ^ 2 + (n - m) - 2 * (m + 2 * n - 2) := by
      ring
    linarith
  have hhi : 2 * tInvariant ℒ < (n + m) ^ 2 + n - m := by linarith
  exact ⟨hlow, hhi⟩

/-- Theorem `t1.16` (`main.tex:175-178`): under the same hypotheses as Theorem `t1.15`,
`(n + m)(n + m - 5) + 8 ≤ 2 s(L) < (n + m)(n + m - 1) - 2m + 4`. -/
theorem theorem_1_16 {K L : Type*} [Field K] [AddCommGroup L] [Module K L]
    [FiniteDimensional K L] (ℒ : ZMod 2 → Submodule K L) [DirectSum.Decomposition ℒ]
    [LieSuperalgebra K ℒ] [Invertible (2 : K)] (hnil : IsNilpotent ℒ)
    (hmax : IsMaximalClass ℒ) (hn : 1 ≤ Module.finrank K ↥(ℒ 1))
    (hN : 3 ≤ Module.finrank K ↥(ℒ 0) + Module.finrank K ↥(ℒ 1)) :
    let m : ℤ := (Module.finrank K ↥(ℒ 0) : ℤ)
    let n : ℤ := (Module.finrank K ↥(ℒ 1) : ℤ)
    (n + m) * (n + m - 5) + 8 ≤ 2 * sInvariant ℒ ∧
      2 * sInvariant ℒ < (n + m) * (n + m - 1) - 2 * m + 4 := by
  intro m n
  obtain ⟨hlow, hhi⟩ := theorem_1_15 ℒ hnil hmax hn hN
  have hts := tInvariant_eq_add_sInvariant ℒ
  have h2s : 2 * sInvariant ℒ = 2 * tInvariant ℒ - 2 * (m + n - 2) := by linarith
  have h1 : (n + m) * (n + m - 5) + 8 = (n + m) * (n + m - 3) + 4 - 2 * (m + n - 2) := by ring
  have h2 : (n + m) * (n + m - 1) - 2 * m + 4 = (n + m) ^ 2 + n - m - 2 * (m + n - 2) := by ring
  change (n + m) * (n + m - 3) + 4 ≤ 2 * tInvariant ℒ at hlow
  change 2 * tInvariant ℒ < (n + m) ^ 2 + n - m at hhi
  exact ⟨by linarith, by linarith⟩

end Theorems115And116

end Papers.arxiv_2309_05415
