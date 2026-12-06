module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dimitry Leites, Irina Shchepochkina,
   "Supertraces on queerified algebras", arXiv:2302.11857, https://arxiv.org/abs/2302.11857v1,
   DOI: https://doi.org/10.1007/s40598-023-00232-7. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2302_11857.MontgomeryStep4

import Mathlib.Tactic.Abel
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring

/-!
# Montgomery's Simplicity Theorem: Step 3 (Derived Ideal Dichotomy)

Formalization of Step 3 of Montgomery's simplicity theorem (`[Mon, Th. 3.8]`, cited in
Section 3.1, Theorem 3.1.1 `\label{ThM}` of Dimitry Leites and Irina Shchepochkina,
*"Supertraces on queerified algebras"*, `arXiv:2302.11857v1`), proving that every graded Lie
ideal `U` of `[A, A]_s` in a graded-simple associative superalgebra satisfying `\label{Cond}`
either lies in the supercenter `Z` or equals `[A, A]_s`, under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2302_11857.montgomery_derived_ideal_dichotomy`:
  every graded Lie ideal `U` of `[A, A]_s` satisfies `U ≤ Z ∨ U = [A, A]_s`.

## Source correspondence

- `main.tex` (`arXiv:2302.11857v1`):
  Section 3.1, Theorem 3.1.1 (`\label{ThM}`, lines 261–268; `\label{Cond}`, line 265).

## Formalization Notes

None.
-/

namespace Papers.arxiv_2302_11857

public section

open scoped DirectSum
open Superalgebra LieSuperalgebra

section Step3

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
variable (𝒜 : ZMod 2 → Submodule R A) [GradedAlgebra 𝒜]

attribute [local instance] LieSuperalgebra.ofGradedAlgebra

private lemma supercomm_prod_left {i j k : ZMod 2} {t₁ t₂ r : A}
    (ht₁ : t₁ ∈ 𝒜 i) (ht₂ : t₂ ∈ 𝒜 j) (hr : r ∈ 𝒜 k) :
    LieSuperalgebra.bracket 𝒜 (t₁ * t₂) r =
      LieSuperalgebra.bracket 𝒜 t₁ (t₂ * r) +
        koszulSign i (j + k) • LieSuperalgebra.bracket 𝒜 t₂ (r * t₁) := by
  have ht12 : t₁ * t₂ ∈ 𝒜 (i + j) := SetLike.mul_mem_graded ht₁ ht₂
  have ht2r : t₂ * r ∈ 𝒜 (j + k) := SetLike.mul_mem_graded ht₂ hr
  have hrt1 : r * t₁ ∈ 𝒜 (k + i) := SetLike.mul_mem_graded hr ht₁
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  rw [LieSuperalgebra.ofGradedAlgebra_bracket_apply_of_mem 𝒜 ht12 hr,
    LieSuperalgebra.ofGradedAlgebra_bracket_apply_of_mem 𝒜 ht₁ ht2r,
    LieSuperalgebra.ofGradedAlgebra_bracket_apply_of_mem 𝒜 ht₂ hrt1,
    supercommutator_def, supercommutator_def, supercommutator_def]
  rcases eq_zero_or_eq_one i with rfl | rfl <;>
    rcases eq_zero_or_eq_one j with rfl | rfl <;>
    rcases eq_zero_or_eq_one k with rfl | rfl <;>
    simp only [zero_add, add_zero, h11, koszulSign_zero_left, koszulSign_zero_right,
      koszulSign_one_one, one_smul, Units.neg_smul] <;>
    noncomm_ring

private lemma supercomm_right_mul {i j k : ZMod 2} {s₁ s₂ y : A}
    (hs₁ : s₁ ∈ 𝒜 i) (hs₂ : s₂ ∈ 𝒜 j) (hy : y ∈ 𝒜 k) :
    LieSuperalgebra.bracket 𝒜 s₁ s₂ * y =
      LieSuperalgebra.bracket 𝒜 s₁ (s₂ * y) -
        koszulSign i j • (s₂ * LieSuperalgebra.bracket 𝒜 s₁ y) := by
  have hs2y : s₂ * y ∈ 𝒜 (j + k) := SetLike.mul_mem_graded hs₂ hy
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  rw [LieSuperalgebra.ofGradedAlgebra_bracket_apply_of_mem 𝒜 hs₁ hs₂,
    LieSuperalgebra.ofGradedAlgebra_bracket_apply_of_mem 𝒜 hs₁ hs2y,
    LieSuperalgebra.ofGradedAlgebra_bracket_apply_of_mem 𝒜 hs₁ hy,
    supercommutator_def, supercommutator_def, supercommutator_def]
  rcases eq_zero_or_eq_one i with rfl | rfl <;>
    rcases eq_zero_or_eq_one j with rfl | rfl <;>
    rcases eq_zero_or_eq_one k with rfl | rfl <;>
    simp only [zero_add, add_zero, h11, koszulSign_zero_left, koszulSign_zero_right,
      koszulSign_one_one, one_smul, Units.neg_smul] <;>
    noncomm_ring

private lemma supercomm_left_mul {m i j : ZMod 2} {x s₁ s₂ : A}
    (hx : x ∈ 𝒜 m) (hs₁ : s₁ ∈ 𝒜 i) (hs₂ : s₂ ∈ 𝒜 j) :
    x * LieSuperalgebra.bracket 𝒜 s₁ s₂ =
      LieSuperalgebra.bracket 𝒜 (x * s₁) s₂ +
        koszulSign (m + i) j • (LieSuperalgebra.bracket 𝒜 s₂ x * s₁) := by
  have hxs1 : x * s₁ ∈ 𝒜 (m + i) := SetLike.mul_mem_graded hx hs₁
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  rw [LieSuperalgebra.ofGradedAlgebra_bracket_apply_of_mem 𝒜 hs₁ hs₂,
    LieSuperalgebra.ofGradedAlgebra_bracket_apply_of_mem 𝒜 hxs1 hs₂,
    LieSuperalgebra.ofGradedAlgebra_bracket_apply_of_mem 𝒜 hs₂ hx,
    supercommutator_def, supercommutator_def, supercommutator_def]
  rcases eq_zero_or_eq_one m with rfl | rfl <;>
    rcases eq_zero_or_eq_one i with rfl | rfl <;>
    rcases eq_zero_or_eq_one j with rfl | rfl <;>
    simp only [zero_add, add_zero, h11, koszulSign_zero_left, koszulSign_zero_right,
      koszulSign_one_one, one_smul, Units.neg_smul] <;>
    noncomm_ring

private lemma supercomm_sandwich_right {m d n k : ZMod 2} {x z y r : A}
    (hx : x ∈ 𝒜 m) (hz : z ∈ 𝒜 d) (hy : y ∈ 𝒜 n) (hr : r ∈ 𝒜 k) :
    LieSuperalgebra.bracket 𝒜 (x * z * y) r =
      LieSuperalgebra.bracket 𝒜 (x * z) (y * r) +
        (koszulSign (m + d + n) k * koszulSign (d + n) (k + m)) •
          (LieSuperalgebra.bracket 𝒜 (z * y) (r * x) -
            LieSuperalgebra.bracket 𝒜 z (y * r * x)) := by
  have hxzy : x * z * y ∈ 𝒜 (m + d + n) :=
    SetLike.mul_mem_graded (SetLike.mul_mem_graded hx hz) hy
  have hxz : x * z ∈ 𝒜 (m + d) := SetLike.mul_mem_graded hx hz
  have hyr : y * r ∈ 𝒜 (n + k) := SetLike.mul_mem_graded hy hr
  have hzy : z * y ∈ 𝒜 (d + n) := SetLike.mul_mem_graded hz hy
  have hrx : r * x ∈ 𝒜 (k + m) := SetLike.mul_mem_graded hr hx
  have hyrx : y * r * x ∈ 𝒜 (n + k + m) := SetLike.mul_mem_graded hyr hx
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  rw [LieSuperalgebra.ofGradedAlgebra_bracket_apply_of_mem 𝒜 hxzy hr,
    LieSuperalgebra.ofGradedAlgebra_bracket_apply_of_mem 𝒜 hxz hyr,
    LieSuperalgebra.ofGradedAlgebra_bracket_apply_of_mem 𝒜 hzy hrx,
    LieSuperalgebra.ofGradedAlgebra_bracket_apply_of_mem 𝒜 hz hyrx,
    supercommutator_def, supercommutator_def, supercommutator_def, supercommutator_def]
  rcases eq_zero_or_eq_one m with rfl | rfl <;>
    rcases eq_zero_or_eq_one d with rfl | rfl <;>
    rcases eq_zero_or_eq_one n with rfl | rfl <;>
    rcases eq_zero_or_eq_one k with rfl | rfl <;>
    simp only [zero_add, add_zero, h11, koszulSign_zero_left, koszulSign_zero_right,
      koszulSign_one_one, mul_one, mul_neg, neg_neg, one_smul, Units.neg_smul] <;>
    noncomm_ring

private noncomputable def gradedCentralizerSubalgebra (M : Submodule R A) : Submodule R A where
  carrier := {t : A | ∀ r : A, LieSuperalgebra.bracket 𝒜 t r ∈ M}
  zero_mem' r := by simp
  add_mem' ht₁ ht₂ r := by
    rw [map_add, LinearMap.add_apply]; exact M.add_mem (ht₁ r) (ht₂ r)
  smul_mem' c _ ht r := by
    rw [map_smul, LinearMap.smul_apply]; exact M.smul_mem c (ht r)

private lemma ideal_right_mem {M : Submodule R A} (hM_gr : IsGradedSubmodule 𝒜 M)
    (hM_ideal : ∀ l ∈ LieSuperalgebra.derivedSubmodule 𝒜, ∀ m ∈ M,
      LieSuperalgebra.bracket 𝒜 l m ∈ M)
    {m l : A} (hm : m ∈ M) (hl : l ∈ LieSuperalgebra.derivedSubmodule 𝒜) :
    LieSuperalgebra.bracket 𝒜 m l ∈ M := by
  have hL_gr := LieSuperalgebra.isGradedSubmodule_derivedSubmodule 𝒜
  have hhom : ∀ {i j : ZMod 2} {a b : A}, a ∈ 𝒜 i → a ∈ M → b ∈ 𝒜 j →
      b ∈ LieSuperalgebra.derivedSubmodule 𝒜 → LieSuperalgebra.bracket 𝒜 a b ∈ M :=
    fun {i j a b} ha haM hb hbL ↦ by
      rw [LieSuperalgebra.bracket_skew ha hb]
      refine M.neg_mem ?_
      rcases Int.units_eq_one_or (koszulSign i j) with hs | hs <;>
        simp [hs, hM_ideal b hbL a haM]
  rw [← proj_zero_add_proj_one 𝒜 m, ← proj_zero_add_proj_one 𝒜 l]
  simp only [map_add, LinearMap.add_apply]
  exact M.add_mem
    (M.add_mem (hhom (proj_mem 𝒜 0 m) (hM_gr 0 m hm) (proj_mem 𝒜 0 l) (hL_gr 0 l hl))
      (hhom (proj_mem 𝒜 1 m) (hM_gr 1 m hm) (proj_mem 𝒜 0 l) (hL_gr 0 l hl)))
    (M.add_mem (hhom (proj_mem 𝒜 0 m) (hM_gr 0 m hm) (proj_mem 𝒜 1 l) (hL_gr 1 l hl))
      (hhom (proj_mem 𝒜 1 m) (hM_gr 1 m hm) (proj_mem 𝒜 1 l) (hL_gr 1 l hl)))

private lemma isGradedSubmodule_gradedCentralizer {M : Submodule R A}
    (hM_gr : IsGradedSubmodule 𝒜 M) :
    IsGradedSubmodule 𝒜 (gradedCentralizerSubalgebra 𝒜 M) := by
  intro i t ht r
  have hhom : ∀ {k : ZMod 2} {y : A}, y ∈ 𝒜 k →
      LieSuperalgebra.bracket 𝒜 (proj 𝒜 i t) y ∈ M := fun {k y} hy ↦ by
    have htot := ht y
    rw [← proj_zero_add_proj_one 𝒜 t, map_add, LinearMap.add_apply] at htot
    have hm0 : LieSuperalgebra.bracket 𝒜 (proj 𝒜 0 t) y ∈ 𝒜 (0 + k) :=
      LieSuperalgebra.bracket_mem_grading (proj_mem 𝒜 0 t) hy
    have hm1 : LieSuperalgebra.bracket 𝒜 (proj 𝒜 1 t) y ∈ 𝒜 (1 + k) :=
      LieSuperalgebra.bracket_mem_grading (proj_mem 𝒜 1 t) hy
    have hne1 : (1 : ZMod 2) + k ≠ 0 + k := by
      rcases eq_zero_or_eq_one k with rfl | rfl <;> decide
    have hne0 : (0 : ZMod 2) + k ≠ 1 + k := hne1.symm
    rcases eq_zero_or_eq_one i with rfl | rfl
    · have hp := hM_gr (0 + k) _ htot
      rw [map_add, proj_of_mem_same 𝒜 hm0, proj_of_mem_ne 𝒜 hm1 hne1, add_zero] at hp
      exact hp
    · have hp := hM_gr (1 + k) _ htot
      rw [map_add, proj_of_mem_ne 𝒜 hm0 hne0, proj_of_mem_same 𝒜 hm1, zero_add] at hp
      exact hp
  rw [← proj_zero_add_proj_one 𝒜 r, map_add]
  exact M.add_mem (hhom (proj_mem 𝒜 0 r)) (hhom (proj_mem 𝒜 1 r))

private lemma mul_mem_gradedCentralizer {M : Submodule R A}
    (hM_gr : IsGradedSubmodule 𝒜 M) {t₁ t₂ : A}
    (ht₁ : t₁ ∈ gradedCentralizerSubalgebra 𝒜 M)
    (ht₂ : t₂ ∈ gradedCentralizerSubalgebra 𝒜 M) :
    t₁ * t₂ ∈ gradedCentralizerSubalgebra 𝒜 M := by
  have hc_gr := isGradedSubmodule_gradedCentralizer 𝒜 hM_gr
  have hhom : ∀ {i j k : ZMod 2} {a b r : A},
      a ∈ 𝒜 i → a ∈ gradedCentralizerSubalgebra 𝒜 M →
      b ∈ 𝒜 j → b ∈ gradedCentralizerSubalgebra 𝒜 M →
      r ∈ 𝒜 k → LieSuperalgebra.bracket 𝒜 (a * b) r ∈ M :=
    fun {i j k a b r} ha haC hb hbC hr ↦ by
      rw [supercomm_prod_left 𝒜 ha hb hr]
      refine M.add_mem (haC (b * r)) ?_
      rcases Int.units_eq_one_or (koszulSign i (j + k)) with hs | hs <;>
        simp [hs, hbC (r * a)]
  intro r
  have hsplit : t₁ * t₂ =
      (proj 𝒜 0 t₁ * proj 𝒜 0 t₂ + proj 𝒜 1 t₁ * proj 𝒜 0 t₂) +
      (proj 𝒜 0 t₁ * proj 𝒜 1 t₂ + proj 𝒜 1 t₁ * proj 𝒜 1 t₂) := by
    conv_lhs => rw [← proj_zero_add_proj_one 𝒜 t₁, ← proj_zero_add_proj_one 𝒜 t₂]
    noncomm_ring
  rw [hsplit, ← proj_zero_add_proj_one 𝒜 r]
  simp only [map_add, LinearMap.add_apply]
  refine M.add_mem (M.add_mem (M.add_mem ?_ ?_) (M.add_mem ?_ ?_))
    (M.add_mem (M.add_mem ?_ ?_) (M.add_mem ?_ ?_)) <;>
    exact hhom (proj_mem 𝒜 _ _) (hc_gr _ _ ‹_›) (proj_mem 𝒜 _ _) (hc_gr _ _ ‹_›) (proj_mem 𝒜 _ _)

private lemma bracket_L_mem_gradedCentralizer {M : Submodule R A}
    (hM_gr : IsGradedSubmodule 𝒜 M)
    (hM_ideal : ∀ l ∈ LieSuperalgebra.derivedSubmodule 𝒜, ∀ m ∈ M,
      LieSuperalgebra.bracket 𝒜 l m ∈ M)
    {t l : A} (ht : t ∈ gradedCentralizerSubalgebra 𝒜 M)
    (hl : l ∈ LieSuperalgebra.derivedSubmodule 𝒜) :
    LieSuperalgebra.bracket 𝒜 t l ∈ gradedCentralizerSubalgebra 𝒜 M := by
  have hc_gr := isGradedSubmodule_gradedCentralizer 𝒜 hM_gr
  have hL_gr := LieSuperalgebra.isGradedSubmodule_derivedSubmodule 𝒜
  have hhom : ∀ {i j : ZMod 2} {a b : A},
      a ∈ 𝒜 i → a ∈ gradedCentralizerSubalgebra 𝒜 M →
      b ∈ 𝒜 j → b ∈ LieSuperalgebra.derivedSubmodule 𝒜 →
      LieSuperalgebra.bracket 𝒜 a b ∈ gradedCentralizerSubalgebra 𝒜 M :=
    fun {i j a b} ha haC hb hbL r ↦ by
      rw [LieSuperalgebra.bracket_bracket_left 𝒜 r ha hb]
      refine M.sub_mem (haC _) ?_
      rcases Int.units_eq_one_or (koszulSign i j) with hs | hs <;>
        simp [hs, hM_ideal b hbL _ (haC r)]
  rw [← proj_zero_add_proj_one 𝒜 t, ← proj_zero_add_proj_one 𝒜 l]
  simp only [map_add, LinearMap.add_apply]
  exact Submodule.add_mem _
    (Submodule.add_mem _
      (hhom (proj_mem 𝒜 0 t) (hc_gr 0 t ht) (proj_mem 𝒜 0 l) (hL_gr 0 l hl))
      (hhom (proj_mem 𝒜 1 t) (hc_gr 1 t ht) (proj_mem 𝒜 0 l) (hL_gr 0 l hl)))
    (Submodule.add_mem _
      (hhom (proj_mem 𝒜 0 t) (hc_gr 0 t ht) (proj_mem 𝒜 1 l) (hL_gr 1 l hl))
      (hhom (proj_mem 𝒜 1 t) (hc_gr 1 t ht) (proj_mem 𝒜 1 l) (hL_gr 1 l hl)))

private lemma L_bracket_mem_gradedCentralizer {M : Submodule R A}
    (hM_gr : IsGradedSubmodule 𝒜 M)
    (hM_ideal : ∀ l ∈ LieSuperalgebra.derivedSubmodule 𝒜, ∀ m ∈ M,
      LieSuperalgebra.bracket 𝒜 l m ∈ M)
    {l t : A} (hl : l ∈ LieSuperalgebra.derivedSubmodule 𝒜)
    (ht : t ∈ gradedCentralizerSubalgebra 𝒜 M) :
    LieSuperalgebra.bracket 𝒜 l t ∈ gradedCentralizerSubalgebra 𝒜 M := by
  have hc_gr := isGradedSubmodule_gradedCentralizer 𝒜 hM_gr
  have hL_gr := LieSuperalgebra.isGradedSubmodule_derivedSubmodule 𝒜
  have hhom : ∀ {i j : ZMod 2} {a b : A},
      a ∈ 𝒜 i → a ∈ LieSuperalgebra.derivedSubmodule 𝒜 →
      b ∈ 𝒜 j → b ∈ gradedCentralizerSubalgebra 𝒜 M →
      LieSuperalgebra.bracket 𝒜 a b ∈ gradedCentralizerSubalgebra 𝒜 M :=
    fun {i j a b} ha haL hb hbC ↦ by
      rw [LieSuperalgebra.bracket_skew ha hb]
      refine Submodule.neg_mem _ ?_
      have hba := bracket_L_mem_gradedCentralizer 𝒜 hM_gr hM_ideal hbC haL
      rcases Int.units_eq_one_or (koszulSign i j) with hs | hs <;> simp [hs, hba]
  rw [← proj_zero_add_proj_one 𝒜 l, ← proj_zero_add_proj_one 𝒜 t]
  simp only [map_add, LinearMap.add_apply]
  exact Submodule.add_mem _
    (Submodule.add_mem _
      (hhom (proj_mem 𝒜 0 l) (hL_gr 0 l hl) (proj_mem 𝒜 0 t) (hc_gr 0 t ht))
      (hhom (proj_mem 𝒜 1 l) (hL_gr 1 l hl) (proj_mem 𝒜 0 t) (hc_gr 0 t ht)))
    (Submodule.add_mem _
      (hhom (proj_mem 𝒜 0 l) (hL_gr 0 l hl) (proj_mem 𝒜 1 t) (hc_gr 1 t ht))
      (hhom (proj_mem 𝒜 1 l) (hL_gr 1 l hl) (proj_mem 𝒜 1 t) (hc_gr 1 t ht)))

private lemma bracket_ideal_mem_gradedCentralizer {M : Submodule R A}
    (hM_gr : IsGradedSubmodule 𝒜 M)
    (hM_ideal : ∀ l ∈ LieSuperalgebra.derivedSubmodule 𝒜, ∀ m ∈ M,
      LieSuperalgebra.bracket 𝒜 l m ∈ M)
    {u v : A} (hu : u ∈ M) (hv : v ∈ M) :
    LieSuperalgebra.bracket 𝒜 u v ∈ gradedCentralizerSubalgebra 𝒜 M := by
  have hhom : ∀ {i j : ZMod 2} {a b : A}, a ∈ 𝒜 i → a ∈ M → b ∈ 𝒜 j → b ∈ M →
      LieSuperalgebra.bracket 𝒜 a b ∈ gradedCentralizerSubalgebra 𝒜 M :=
    fun {i j a b} ha haM hb hbM r ↦ by
      rw [LieSuperalgebra.bracket_bracket_left 𝒜 r ha hb]
      refine M.sub_mem (ideal_right_mem 𝒜 hM_gr hM_ideal haM
          (LieSuperalgebra.bracket_mem_derivedSubmodule 𝒜 b r)) ?_
      have h2m := ideal_right_mem 𝒜 hM_gr hM_ideal hbM
        (LieSuperalgebra.bracket_mem_derivedSubmodule 𝒜 a r)
      rcases Int.units_eq_one_or (koszulSign i j) with hs | hs <;> simp [hs, h2m]
  rw [← proj_zero_add_proj_one 𝒜 u, ← proj_zero_add_proj_one 𝒜 v]
  simp only [map_add, LinearMap.add_apply]
  exact Submodule.add_mem _
    (Submodule.add_mem _
      (hhom (proj_mem 𝒜 0 u) (hM_gr 0 u hu) (proj_mem 𝒜 0 v) (hM_gr 0 v hv))
      (hhom (proj_mem 𝒜 1 u) (hM_gr 1 u hu) (proj_mem 𝒜 0 v) (hM_gr 0 v hv)))
    (Submodule.add_mem _
      (hhom (proj_mem 𝒜 0 u) (hM_gr 0 u hu) (proj_mem 𝒜 1 v) (hM_gr 1 v hv))
      (hhom (proj_mem 𝒜 1 u) (hM_gr 1 u hu) (proj_mem 𝒜 1 v) (hM_gr 1 v hv)))

private lemma sandwich_bracket_S_mem_T {U : Submodule R A} (hU_gr : IsGradedSubmodule 𝒜 U)
    {i j : ZMod 2} {s₁ s₂ : A}
    (hs₁T : s₁ ∈ gradedCentralizerSubalgebra 𝒜 U)
    (hs₁C : s₁ ∈ gradedCentralizerSubalgebra 𝒜 (gradedCentralizerSubalgebra 𝒜 U))
    (hs₁i : s₁ ∈ 𝒜 i)
    (hs₂T : s₂ ∈ gradedCentralizerSubalgebra 𝒜 U)
    (hs₂C : s₂ ∈ gradedCentralizerSubalgebra 𝒜 (gradedCentralizerSubalgebra 𝒜 U))
    (hs₂j : s₂ ∈ 𝒜 j) :
    ∀ a b : A, a * LieSuperalgebra.bracket 𝒜 s₁ s₂ * b ∈ gradedCentralizerSubalgebra 𝒜 U := by
  let T := gradedCentralizerSubalgebra 𝒜 U
  have hT_mul : ∀ {x y : A}, x ∈ T → y ∈ T → x * y ∈ T :=
    fun hx hy ↦ mul_mem_gradedCentralizer 𝒜 hU_gr hx hy
  have hS_right : ∀ y : A, LieSuperalgebra.bracket 𝒜 s₁ s₂ * y ∈ T := fun y ↦ by
    have hhom : ∀ {k : ZMod 2} {y' : A}, y' ∈ 𝒜 k → LieSuperalgebra.bracket 𝒜 s₁ s₂ * y' ∈ T :=
      fun {k y'} hy' ↦ by
        rw [supercomm_right_mul 𝒜 hs₁i hs₂j hy']
        refine T.sub_mem (hs₁C (s₂ * y')) ?_
        have hm := hT_mul hs₂T (hs₁C y')
        rcases Int.units_eq_one_or (koszulSign i j) with hs' | hs' <;> simp [hs', hm]
    rw [← proj_zero_add_proj_one 𝒜 y, mul_add]
    exact T.add_mem (hhom (proj_mem 𝒜 0 y)) (hhom (proj_mem 𝒜 1 y))
  have hS_left : ∀ x : A, x * LieSuperalgebra.bracket 𝒜 s₁ s₂ ∈ T := fun x ↦ by
    have hhom : ∀ {m : ZMod 2} {x' : A}, x' ∈ 𝒜 m → x' * LieSuperalgebra.bracket 𝒜 s₁ s₂ ∈ T :=
      fun {m x'} hx' ↦ by
        rw [supercomm_left_mul 𝒜 hx' hs₁i hs₂j]
        have h1 : LieSuperalgebra.bracket 𝒜 (x' * s₁) s₂ ∈ T := by
          have hxs1 : x' * s₁ ∈ 𝒜 (m + i) := SetLike.mul_mem_graded hx' hs₁i
          rw [LieSuperalgebra.bracket_skew hxs1 hs₂j]
          refine T.neg_mem ?_
          rcases Int.units_eq_one_or (koszulSign (m + i) j) with hs' | hs'
          · rw [hs', one_smul]; exact hs₂C (x' * s₁)
          · rw [hs', Units.neg_smul, one_smul]; exact T.neg_mem (hs₂C (x' * s₁))
        have h2m : LieSuperalgebra.bracket 𝒜 s₂ x' * s₁ ∈ T := hT_mul (hs₂C x') hs₁T
        refine T.add_mem h1 ?_
        rcases Int.units_eq_one_or (koszulSign (m + i) j) with hs' | hs'
        · rw [hs', one_smul]; exact h2m
        · rw [hs', Units.neg_smul, one_smul]; exact T.neg_mem h2m
    rw [← proj_zero_add_proj_one 𝒜 x, add_mul]
    exact T.add_mem (hhom (proj_mem 𝒜 0 x)) (hhom (proj_mem 𝒜 1 x))
  have hgz : LieSuperalgebra.bracket 𝒜 s₁ s₂ ∈ T := by
    rw [LieSuperalgebra.ofGradedAlgebra_bracket_apply_of_mem 𝒜 hs₁i hs₂j, supercommutator_def]
    refine T.sub_mem (hT_mul hs₁T hs₂T) ?_
    rcases Int.units_eq_one_or (koszulSign i j) with hs' | hs'
    · rw [hs', one_smul]; exact hT_mul hs₂T hs₁T
    · rw [hs', Units.neg_smul, one_smul]; exact T.neg_mem (hT_mul hs₂T hs₁T)
  have hdg : LieSuperalgebra.bracket 𝒜 s₁ s₂ ∈ 𝒜 (i + j) :=
    LieSuperalgebra.bracket_mem_grading hs₁i hs₂j
  intro a b r
  have hhom : ∀ {m n k : ZMod 2} {x' y' r' : A},
      x' ∈ 𝒜 m → y' ∈ 𝒜 n → r' ∈ 𝒜 k →
      LieSuperalgebra.bracket 𝒜 (x' * LieSuperalgebra.bracket 𝒜 s₁ s₂ * y') r' ∈ U :=
    fun {m n k x' y' r'} hx' hy' hr' ↦ by
      rw [supercomm_sandwich_right 𝒜 hx' hdg hy' hr']
      have ht1 := hS_left x' (y' * r')
      have ht2 := hS_right y' (r' * x')
      have ht3 := hgz (y' * r' * x')
      refine U.add_mem ht1 ?_
      rcases Int.units_eq_one_or (koszulSign (m + (i + j) + n) k *
          koszulSign ((i + j) + n) (k + m)) with hs' | hs'
      · rw [hs', one_smul]; exact U.sub_mem ht2 ht3
      · rw [hs', Units.neg_smul, one_smul]; exact U.neg_mem (U.sub_mem ht2 ht3)
  have hsplit : a * LieSuperalgebra.bracket 𝒜 s₁ s₂ * b =
      ((proj 𝒜 0 a * LieSuperalgebra.bracket 𝒜 s₁ s₂ * proj 𝒜 0 b +
        proj 𝒜 1 a * LieSuperalgebra.bracket 𝒜 s₁ s₂ * proj 𝒜 0 b) +
       (proj 𝒜 0 a * LieSuperalgebra.bracket 𝒜 s₁ s₂ * proj 𝒜 1 b +
        proj 𝒜 1 a * LieSuperalgebra.bracket 𝒜 s₁ s₂ * proj 𝒜 1 b)) := by
    conv_lhs => rw [← proj_zero_add_proj_one 𝒜 a, ← proj_zero_add_proj_one 𝒜 b]
    noncomm_ring
  rw [hsplit, ← proj_zero_add_proj_one 𝒜 r]
  simp only [map_add, LinearMap.add_apply]
  refine U.add_mem (U.add_mem (U.add_mem ?_ ?_) (U.add_mem ?_ ?_))
    (U.add_mem (U.add_mem ?_ ?_) (U.add_mem ?_ ?_)) <;>
    exact hhom (proj_mem 𝒜 _ _) (proj_mem 𝒜 _ _) (proj_mem 𝒜 _ _)

/-- **Step 3 of Montgomery's theorem (`montgomery_derived_ideal_dichotomy`)**: in a graded-simple
associative algebra `(A, 𝒜)` with `(2 : A) ≠ 0` satisfying `\label{Cond}`, every graded Lie
ideal `U` of `[A, A]_s` satisfies `U ≤ centerSubmodule 𝒜 ∨ U = derivedSubmodule 𝒜`. -/
theorem montgomery_derived_ideal_dichotomy (hsimple : IsGradedSimpleAlgebra 𝒜) (h2 : (2 : A) ≠ 0)
    (hcond : ∀ u ∈ 𝒜 1,
      u ^ 2 ∈ LieSuperalgebra.centerSubmodule 𝒜 → u ∈ LieSuperalgebra.centerSubmodule 𝒜)
    {U : Submodule R A} (hU_le : U ≤ LieSuperalgebra.derivedSubmodule 𝒜)
    (hU_gr : IsGradedSubmodule 𝒜 U)
    (hU_ideal : ∀ l ∈ LieSuperalgebra.derivedSubmodule 𝒜, ∀ u ∈ U,
      LieSuperalgebra.bracket 𝒜 l u ∈ U) :
    U ≤ LieSuperalgebra.centerSubmodule 𝒜 ∨ U = LieSuperalgebra.derivedSubmodule 𝒜 := by
  let L₀ := LieSuperalgebra.derivedSubmodule 𝒜
  have hL₀_gr : IsGradedSubmodule 𝒜 L₀ := LieSuperalgebra.isGradedSubmodule_derivedSubmodule 𝒜
  let T : Submodule R A := gradedCentralizerSubalgebra 𝒜 U
  have hT_gr : IsGradedSubmodule 𝒜 T := isGradedSubmodule_gradedCentralizer 𝒜 hU_gr
  have hT_ideal : ∀ l ∈ L₀, ∀ t ∈ T, LieSuperalgebra.bracket 𝒜 l t ∈ T := fun l hl t ht ↦
    L_bracket_mem_gradedCentralizer 𝒜 hU_gr hU_ideal hl ht
  have hT_ideal_right : ∀ {t l : A}, t ∈ T → l ∈ L₀ → LieSuperalgebra.bracket 𝒜 t l ∈ T :=
    fun ht hl ↦ bracket_L_mem_gradedCentralizer 𝒜 hU_gr hU_ideal ht hl
  have hUU_T : ∀ {u₁ u₂ : A}, u₁ ∈ U → u₂ ∈ U → LieSuperalgebra.bracket 𝒜 u₁ u₂ ∈ T :=
    fun hu₁ hu₂ ↦ bracket_ideal_mem_gradedCentralizer 𝒜 hU_gr hU_ideal hu₁ hu₂
  let S : Submodule R A := T ⊓ gradedCentralizerSubalgebra 𝒜 T
  have hS_gr : IsGradedSubmodule 𝒜 S := fun i x hx ↦
    ⟨hT_gr i x hx.1, isGradedSubmodule_gradedCentralizer 𝒜 hT_gr i x hx.2⟩
  have hS_ideal : ∀ l ∈ L₀, ∀ s ∈ S, LieSuperalgebra.bracket 𝒜 l s ∈ S := fun l hl s hs ↦
    ⟨hT_ideal l hl s hs.1, L_bracket_mem_gradedCentralizer 𝒜 hT_gr hT_ideal hl hs.2⟩
  have hTT_S : ∀ {t₁ t₂ : A}, t₁ ∈ T → t₂ ∈ T → LieSuperalgebra.bracket 𝒜 t₁ t₂ ∈ S := by
    intro t₁ t₂ ht₁ ht₂
    have h1 : LieSuperalgebra.bracket 𝒜 t₁ t₂ ∈ T := by
      have hmul : ∀ {x y : A}, x ∈ T → y ∈ T → x * y ∈ T :=
        fun hx hy ↦ mul_mem_gradedCentralizer 𝒜 hU_gr hx hy
      have hhom : ∀ {i j : ZMod 2} {a b : A}, a ∈ 𝒜 i → a ∈ T → b ∈ 𝒜 j → b ∈ T →
          LieSuperalgebra.bracket 𝒜 a b ∈ T := fun {i j a b} ha haT hb hbT ↦ by
        rw [LieSuperalgebra.ofGradedAlgebra_bracket_apply_of_mem 𝒜 ha hb, supercommutator_def]
        refine T.sub_mem (hmul haT hbT) ?_
        rcases Int.units_eq_one_or (koszulSign i j) with hs' | hs' <;>
          simp [hs', hmul hbT haT]
      rw [← proj_zero_add_proj_one 𝒜 t₁, ← proj_zero_add_proj_one 𝒜 t₂]
      simp only [map_add, LinearMap.add_apply]
      exact T.add_mem
        (T.add_mem (hhom (proj_mem 𝒜 0 t₁) (hT_gr 0 t₁ ht₁) (proj_mem 𝒜 0 t₂) (hT_gr 0 t₂ ht₂))
          (hhom (proj_mem 𝒜 1 t₁) (hT_gr 1 t₁ ht₁) (proj_mem 𝒜 0 t₂) (hT_gr 0 t₂ ht₂)))
        (T.add_mem (hhom (proj_mem 𝒜 0 t₁) (hT_gr 0 t₁ ht₁) (proj_mem 𝒜 1 t₂) (hT_gr 1 t₂ ht₂))
          (hhom (proj_mem 𝒜 1 t₁) (hT_gr 1 t₁ ht₁) (proj_mem 𝒜 1 t₂) (hT_gr 1 t₂ ht₂)))
    have h2' : LieSuperalgebra.bracket 𝒜 t₁ t₂ ∈ gradedCentralizerSubalgebra 𝒜 T := fun r ↦ by
      have hhom : ∀ {i j : ZMod 2} {a b : A}, a ∈ 𝒜 i → a ∈ T → b ∈ 𝒜 j → b ∈ T →
          LieSuperalgebra.bracket 𝒜 (LieSuperalgebra.bracket 𝒜 a b) r ∈ T :=
        fun {i j a b} ha haT hb hbT ↦ by
          rw [LieSuperalgebra.bracket_bracket_left 𝒜 r ha hb]
          refine T.sub_mem (hT_ideal_right haT (hU_le (hbT r))) ?_
          have h2m := hT_ideal_right hbT (hU_le (haT r))
          rcases Int.units_eq_one_or (koszulSign i j) with hs' | hs' <;> simp [hs', h2m]
      rw [← proj_zero_add_proj_one 𝒜 t₁, ← proj_zero_add_proj_one 𝒜 t₂]
      simp only [map_add, LinearMap.add_apply]
      exact T.add_mem
        (T.add_mem (hhom (proj_mem 𝒜 0 t₁) (hT_gr 0 t₁ ht₁) (proj_mem 𝒜 0 t₂) (hT_gr 0 t₂ ht₂))
          (hhom (proj_mem 𝒜 1 t₁) (hT_gr 1 t₁ ht₁) (proj_mem 𝒜 0 t₂) (hT_gr 0 t₂ ht₂)))
        (T.add_mem (hhom (proj_mem 𝒜 0 t₁) (hT_gr 0 t₁ ht₁) (proj_mem 𝒜 1 t₂) (hT_gr 1 t₂ ht₂))
          (hhom (proj_mem 𝒜 1 t₁) (hT_gr 1 t₁ ht₁) (proj_mem 𝒜 1 t₂) (hT_gr 1 t₂ ht₂)))
    exact ⟨h1, h2'⟩
  let G_S : Set A :=
    {z : A | ∃ i j : ZMod 2, ∃ s₁ ∈ S, ∃ s₂ ∈ S, s₁ ∈ 𝒜 i ∧ s₂ ∈ 𝒜 j ∧
      z = LieSuperalgebra.bracket 𝒜 s₁ s₂}
  let J_S : TwoSidedIdeal A := TwoSidedIdeal.span G_S
  have hJ_gr : IsGradedTwoSidedIdeal 𝒜 J_S :=
    isGradedTwoSidedIdeal_span_of_homogeneous 𝒜
      fun g ⟨i, j, s₁, _, s₂, _, hs₁i, hs₂j, hgeq⟩ ↦ by
        rw [hgeq]
        have hmem := LieSuperalgebra.bracket_mem_grading (ℒ := 𝒜) hs₁i hs₂j
        rcases eq_zero_or_eq_one (i + j) with hij | hij <;> rw [hij] at hmem
        · exact Or.inl hmem
        · exact Or.inr hmem
  have hJ_le_T : J_S ≤ TwoSidedIdeal.mk' {z : A | ∀ a b : A, a * z * b ∈ T}
      (fun a b ↦ by simp)
      (fun ha hb a b ↦ by simpa [mul_add, add_mul] using T.add_mem (ha a b) (hb a b))
      (fun ha a b ↦ by simpa [mul_neg, neg_mul] using T.neg_mem (ha a b))
      (fun {c x} hx a b ↦ by rw [← mul_assoc a c x]; exact hx (a * c) b)
      (fun {x c} hx a b ↦ by
        rw [show a * (x * c) * b = a * x * (c * b) by noncomm_ring]; exact hx a (c * b)) := by
    refine TwoSidedIdeal.span_le.mpr fun g ⟨i, j, s₁, hs₁, s₂, hs₂, hs₁i, hs₂j, hgeq⟩ ↦ ?_
    rw [SetLike.mem_coe, TwoSidedIdeal.mem_mk', hgeq]
    exact sandwich_bracket_S_mem_T 𝒜 hU_gr hs₁.1 hs₁.2 hs₁i hs₂.1 hs₂.2 hs₂j
  rcases hsimple.2 J_S hJ_gr with hJ_bot | hJ_top
  · left
    have hS_abel : ∀ s₁ ∈ S, ∀ s₂ ∈ S, LieSuperalgebra.bracket 𝒜 s₁ s₂ = 0 := fun s₁ hs₁ s₂ hs₂ ↦ by
      have hhom : ∀ {i j : ZMod 2} {a b : A}, a ∈ S → a ∈ 𝒜 i → b ∈ S → b ∈ 𝒜 j →
          LieSuperalgebra.bracket 𝒜 a b = 0 := fun {i j a b} haS hai hbS hbj ↦ by
        have hmem : LieSuperalgebra.bracket 𝒜 a b ∈ (⊥ : TwoSidedIdeal A) :=
          hJ_bot ▸ TwoSidedIdeal.subset_span ⟨i, j, a, haS, b, hbS, hai, hbj, rfl⟩
        exact (TwoSidedIdeal.mem_bot A).mp hmem
      rw [← proj_zero_add_proj_one 𝒜 s₁, ← proj_zero_add_proj_one 𝒜 s₂]
      simp only [map_add, LinearMap.add_apply]
      rw [hhom (hS_gr 0 s₁ hs₁) (proj_mem 𝒜 0 s₁) (hS_gr 0 s₂ hs₂) (proj_mem 𝒜 0 s₂),
        hhom (hS_gr 1 s₁ hs₁) (proj_mem 𝒜 1 s₁) (hS_gr 0 s₂ hs₂) (proj_mem 𝒜 0 s₂),
        hhom (hS_gr 0 s₁ hs₁) (proj_mem 𝒜 0 s₁) (hS_gr 1 s₂ hs₂) (proj_mem 𝒜 1 s₂),
        hhom (hS_gr 1 s₁ hs₁) (proj_mem 𝒜 1 s₁) (hS_gr 1 s₂ hs₂) (proj_mem 𝒜 1 s₂)]
      simp
    have hSL₀_Z : S ⊓ L₀ ≤ LieSuperalgebra.centerSubmodule 𝒜 :=
      derived_ideal_abelian_imp_le_center 𝒜 hsimple h2 hcond
        (fun i x hx ↦ ⟨hS_gr i x hx.1, hL₀_gr i x hx.2⟩)
        (fun l hl x hx ↦ ⟨hS_ideal l hl x hx.1, LieSuperalgebra.bracket_mem_derivedSubmodule 𝒜 l x⟩)
        fun x₁ hx₁ x₂ hx₂ ↦ by rw [hS_abel x₁ hx₁.1 x₂ hx₂.1]; exact Submodule.zero_mem _
    have hTL₀_Z : T ⊓ L₀ ≤ LieSuperalgebra.centerSubmodule 𝒜 :=
      derived_ideal_abelian_imp_le_center 𝒜 hsimple h2 hcond
        (fun i x hx ↦ ⟨hT_gr i x hx.1, hL₀_gr i x hx.2⟩)
        (fun l hl x hx ↦ ⟨hT_ideal l hl x hx.1, LieSuperalgebra.bracket_mem_derivedSubmodule 𝒜 l x⟩)
        fun x₁ hx₁ x₂ hx₂ ↦
          hSL₀_Z ⟨hTT_S hx₁.1 hx₂.1, LieSuperalgebra.bracket_mem_derivedSubmodule 𝒜 x₁ x₂⟩
    exact derived_ideal_abelian_imp_le_center 𝒜 hsimple h2 hcond hU_gr hU_ideal
      fun u₁ hu₁ u₂ hu₂ ↦
        hTL₀_Z ⟨hUU_T hu₁ hu₂, LieSuperalgebra.bracket_mem_derivedSubmodule 𝒜 u₁ u₂⟩
  · right
    refine le_antisymm hU_le ?_
    have h1J : (1 : A) ∈ J_S := hJ_top ▸ TwoSidedIdeal.mem_top A
    have hT_top : ∀ x : A, x ∈ T := fun x ↦ by
      have hxJ := hJ_le_T h1J
      rw [TwoSidedIdeal.mem_mk'] at hxJ
      simpa only [mul_one] using hxJ x 1
    exact (LieSuperalgebra.derivedSubmodule_le_iff 𝒜).mpr fun x y ↦ hT_top x y

end Step3

end

end Papers.arxiv_2302_11857
