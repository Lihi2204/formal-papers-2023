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

public import Papers.arxiv_2302_11857.MontgomeryGradedStructure

import Mathlib.Tactic.Abel
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring

/-!
# Montgomery's Simplicity Theorem: Step 4 (Abelian-Modulo-Center Ideals Lie in Center)

Formalization of Step 4 of Montgomery's simplicity theorem (`[Mon, Th. 3.8]`, cited in
Section 3.1, Theorem 3.1.1 `\label{ThM}` of Dimitry Leites and Irina Shchepochkina,
*"Supertraces on queerified algebras"*, `arXiv:2302.11857v1`), proved uniformly in every
characteristic `≠ 2` (including characteristic `3`) under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2302_11857.derived_ideal_abelian_imp_le_center`:
  any graded Lie ideal `W` of `[A, A]_s` whose superbrackets `[W, W]_s` lie in the supercenter
  `Z = LieSuperalgebra.centerSubmodule 𝒜` satisfies `W ≤ Z`.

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

section Step4

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
variable (𝒜 : ZMod 2 → Submodule R A) [GradedAlgebra 𝒜]

attribute [local instance] LieSuperalgebra.ofGradedAlgebra

private lemma two_inv_centerSubmodule (hsimple : IsGradedSimpleAlgebra 𝒜) (h2 : (2 : A) ≠ 0) :
    ∃ half : A, half ∈ LieSuperalgebra.centerSubmodule 𝒜 ∧ 2 * half = 1 ∧ half * 2 = 1 :=
  exists_inv_of_mem_centerSubmodule 𝒜 hsimple h2 (two_mem_centerSubmodule_zero 𝒜).1 h2

private lemma bracket_mem_of_ideal_right {W : Submodule R A} (hW_gr : IsGradedSubmodule 𝒜 W)
    (hW_ideal : ∀ l ∈ LieSuperalgebra.derivedSubmodule 𝒜, ∀ w ∈ W,
      LieSuperalgebra.bracket 𝒜 l w ∈ W)
    {w l : A} (hw : w ∈ W) (hl : l ∈ LieSuperalgebra.derivedSubmodule 𝒜) :
    LieSuperalgebra.bracket 𝒜 w l ∈ W := by
  have hhom : ∀ {i j : ZMod 2} {a b : A}, a ∈ 𝒜 i → a ∈ W → b ∈ 𝒜 j →
      b ∈ LieSuperalgebra.derivedSubmodule 𝒜 → LieSuperalgebra.bracket 𝒜 a b ∈ W :=
    fun {i j a b} ha haW hb hbL ↦ by
      rw [LieSuperalgebra.bracket_skew ha hb]
      refine neg_mem ?_
      rcases Int.units_eq_one_or (koszulSign i j) with hs | hs <;>
        simp [hs, hW_ideal b hbL a haW]
  have hL_gr := LieSuperalgebra.isGradedSubmodule_derivedSubmodule 𝒜
  rw [← proj_zero_add_proj_one 𝒜 w, ← proj_zero_add_proj_one 𝒜 l]
  simp only [map_add, LinearMap.add_apply]
  exact add_mem
    (add_mem (hhom (proj_mem 𝒜 0 w) (hW_gr 0 w hw) (proj_mem 𝒜 0 l) (hL_gr 0 l hl))
      (hhom (proj_mem 𝒜 1 w) (hW_gr 1 w hw) (proj_mem 𝒜 0 l) (hL_gr 0 l hl)))
    (add_mem (hhom (proj_mem 𝒜 0 w) (hW_gr 0 w hw) (proj_mem 𝒜 1 l) (hL_gr 1 l hl))
      (hhom (proj_mem 𝒜 1 w) (hW_gr 1 w hw) (proj_mem 𝒜 1 l) (hL_gr 1 l hl)))

private lemma le_zero_of_derived_le_center (hsimple : IsGradedSimpleAlgebra 𝒜) (h2 : (2 : A) ≠ 0)
    (hcond : ∀ u ∈ 𝒜 1,
      u ^ 2 ∈ LieSuperalgebra.centerSubmodule 𝒜 → u ∈ LieSuperalgebra.centerSubmodule 𝒜)
    {W : Submodule R A} (hW_gr : IsGradedSubmodule 𝒜 W)
    (hW_abel : ∀ w₁ ∈ W, ∀ w₂ ∈ W,
      LieSuperalgebra.bracket 𝒜 w₁ w₂ ∈ LieSuperalgebra.centerSubmodule 𝒜) :
    W ≤ 𝒜 0 := by
  obtain ⟨half, hhalf_Z, _, hhalf2⟩ := two_inv_centerSubmodule 𝒜 hsimple h2
  intro w hw
  have hw1 : proj 𝒜 1 w ∈ W := hW_gr 1 w hw
  have hw1_mem : proj 𝒜 1 w ∈ 𝒜 1 := proj_mem 𝒜 1 w
  have hbr1 : LieSuperalgebra.bracket 𝒜 (proj 𝒜 1 w) (proj 𝒜 1 w) = 2 * (proj 𝒜 1 w ^ 2) := by
    rw [LieSuperalgebra.ofGradedAlgebra_bracket_apply_of_mem 𝒜 hw1_mem hw1_mem,
      supercommutator_one_one, two_mul, pow_two]
  have hsq_Z : proj 𝒜 1 w ^ 2 ∈ LieSuperalgebra.centerSubmodule 𝒜 := by
    have hmul : half * LieSuperalgebra.bracket 𝒜 (proj 𝒜 1 w) (proj 𝒜 1 w) = proj 𝒜 1 w ^ 2 := by
      rw [hbr1, ← mul_assoc, hhalf2, one_mul]
    rw [← hmul]
    exact centerSubmodule_mul_mem 𝒜 hsimple h2 hhalf_Z (hW_abel _ hw1 _ hw1)
  have hw1_Z : proj 𝒜 1 w ∈ LieSuperalgebra.centerSubmodule 𝒜 := hcond _ hw1_mem hsq_Z
  have hw1_zero : proj 𝒜 1 w = 0 :=
    (Submodule.mem_bot R).mp
      (Superalgebra.inf_eq_bot 𝒜 ▸ ⟨centerSubmodule_le_zero 𝒜 hsimple h2 hw1_Z, hw1_mem⟩)
  rw [← proj_zero_add_proj_one 𝒜 w, hw1_zero, add_zero]
  exact proj_mem 𝒜 0 w

private lemma bracket_eq_zero_of_derived_le_center (hsimple : IsGradedSimpleAlgebra 𝒜)
    (h2 : (2 : A) ≠ 0)
    (hcond : ∀ u ∈ 𝒜 1,
      u ^ 2 ∈ LieSuperalgebra.centerSubmodule 𝒜 → u ∈ LieSuperalgebra.centerSubmodule 𝒜)
    {W : Submodule R A} (hW_gr : IsGradedSubmodule 𝒜 W)
    (hW_ideal : ∀ l ∈ LieSuperalgebra.derivedSubmodule 𝒜, ∀ w ∈ W,
      LieSuperalgebra.bracket 𝒜 l w ∈ W)
    (hW_abel : ∀ w₁ ∈ W, ∀ w₂ ∈ W,
      LieSuperalgebra.bracket 𝒜 w₁ w₂ ∈ LieSuperalgebra.centerSubmodule 𝒜) :
    ∀ a ∈ W, ∀ b ∈ W, LieSuperalgebra.bracket 𝒜 a b = 0 := by
  have hW_even : W ≤ 𝒜 0 := le_zero_of_derived_le_center 𝒜 hsimple h2 hcond hW_gr hW_abel
  obtain ⟨half, hhalf_Z, _, hhalf2⟩ := two_inv_centerSubmodule 𝒜 hsimple h2
  intro a ha b hb
  have ha0 : a ∈ 𝒜 0 := hW_even ha
  have hb0 : b ∈ 𝒜 0 := hW_even hb
  by_contra hw0
  let w : A := LieSuperalgebra.bracket 𝒜 a b
  have hw_eq : w = a * b - b * a := bracket_ofGradedAlgebra_zero_left 𝒜 ha0 b
  have hw_Z : w ∈ LieSuperalgebra.centerSubmodule 𝒜 := hW_abel a ha b hb
  have hw_c : w ∈ Subring.center A :=
    ((mem_centerSubmodule_iff_mem_center_and_zero 𝒜 hsimple h2).mp hw_Z).1
  obtain ⟨winv, hwinv_Z, _, hwinv_w⟩ :=
    exists_inv_of_mem_centerSubmodule 𝒜 hsimple h2 hw_Z hw0
  let d : A → A := fun x ↦ b * x - x * b
  have hd_eq : ∀ x : A, d x = LieSuperalgebra.bracket 𝒜 b x := fun x ↦
    (bracket_ofGradedAlgebra_zero_left 𝒜 hb0 x).symm
  have hd2_mem_W : ∀ r : A, d (d r) ∈ W := fun r ↦ by
    rw [hd_eq r, hd_eq]
    exact bracket_mem_of_ideal_right 𝒜 hW_gr hW_ideal hb
      (LieSuperalgebra.bracket_mem_derivedSubmodule 𝒜 b r)
  have hd_mul_b : ∀ x : A, d (b * x) = b * d x := fun x ↦ by dsimp [d]; noncomm_ring
  have hbv_mem_W : ∀ r : A, b * d (d r) ∈ W := fun r ↦ by
    rw [← hd_mul_b (d r), ← hd_mul_b r, hd_eq (b * r), hd_eq]
    have hbr_mem : LieSuperalgebra.bracket 𝒜 b (b * r) ∈ LieSuperalgebra.derivedSubmodule 𝒜 :=
      LieSuperalgebra.bracket_mem_derivedSubmodule 𝒜 b (b * r)
    exact bracket_mem_of_ideal_right 𝒜 hW_gr hW_ideal hb hbr_mem
  have hquad : ∀ r : A, ∃ α β : A, α ∈ LieSuperalgebra.centerSubmodule 𝒜 ∧
      β ∈ LieSuperalgebra.centerSubmodule 𝒜 ∧ d (d r) = α * b + β := fun r ↦ by
    let v := d (d r)
    have hvW : v ∈ W := hd2_mem_W r
    have hbvW : b * v ∈ W := hbv_mem_W r
    have hc1_Z : a * v - v * a ∈ LieSuperalgebra.centerSubmodule 𝒜 := by
      rw [← bracket_ofGradedAlgebra_zero_left 𝒜 ha0 v]; exact hW_abel a ha v hvW
    have hc2_Z : a * (b * v) - (b * v) * a ∈ LieSuperalgebra.centerSubmodule 𝒜 := by
      rw [← bracket_ofGradedAlgebra_zero_left 𝒜 ha0 (b * v)]; exact hW_abel a ha (b * v) hbvW
    have hc1_comm : b * (a * v - v * a) = (a * v - v * a) * b :=
      Subring.mem_center_iff.mp
        ((mem_centerSubmodule_iff_mem_center_and_zero 𝒜 hsimple h2).mp hc1_Z).1 b
    have hlin : w * v = (a * (b * v) - (b * v) * a) - (a * v - v * a) * b := by
      rw [← hc1_comm, hw_eq]; noncomm_ring
    refine ⟨-(winv * (a * v - v * a)), winv * (a * (b * v) - (b * v) * a),
      neg_mem (centerSubmodule_mul_mem 𝒜 hsimple h2 hwinv_Z hc1_Z),
      centerSubmodule_mul_mem 𝒜 hsimple h2 hwinv_Z hc2_Z, ?_⟩
    calc v = (winv * w) * v := by rw [hwinv_w, one_mul]
      _ = winv * (w * v) := mul_assoc _ _ _
      _ = winv * ((a * (b * v) - (b * v) * a) - (a * v - v * a) * b) := by rw [hlin]
      _ = -(winv * (a * v - v * a)) * b + winv * (a * (b * v) - (b * v) * a) := by noncomm_ring
  have hnot : ∀ z : A, z ∈ LieSuperalgebra.centerSubmodule 𝒜 → z = b → False := by
    intro z hz hzb
    have hz_c : z ∈ Subring.center A :=
      ((mem_centerSubmodule_iff_mem_center_and_zero 𝒜 hsimple h2).mp hz).1
    have hcomm : a * b = b * a := hzb ▸ Subring.mem_center_iff.mp hz_c a
    exact hw0 (by change w = 0; rw [hw_eq, hcomm, sub_self])
  by_cases hα : ∃ x α β : A, α ∈ LieSuperalgebra.centerSubmodule 𝒜 ∧
      β ∈ LieSuperalgebra.centerSubmodule 𝒜 ∧ α ≠ 0 ∧ d (d x) = α * b + β
  · obtain ⟨x, α, β, hα_Z, hβ_Z, hα0, hdx⟩ := hα
    obtain ⟨α', β', hα'_Z, hβ'_Z, hdbx⟩ := hquad (b * x)
    have hrel : b * (α * b + β) = α' * b + β' := by
      rw [← hdx, ← hdbx, hd_mul_b, hd_mul_b]
    have hα_c : α ∈ Subring.center A :=
      ((mem_centerSubmodule_iff_mem_center_and_zero 𝒜 hsimple h2).mp hα_Z).1
    have hβ_c : β ∈ Subring.center A :=
      ((mem_centerSubmodule_iff_mem_center_and_zero 𝒜 hsimple h2).mp hβ_Z).1
    obtain ⟨αinv, hαinv_Z, _, hαinv_α⟩ :=
      exists_inv_of_mem_centerSubmodule 𝒜 hsimple h2 hα_Z hα0
    let lam := αinv * (α' - β)
    let mu := αinv * β'
    have hlam_Z : lam ∈ LieSuperalgebra.centerSubmodule 𝒜 :=
      centerSubmodule_mul_mem 𝒜 hsimple h2 hαinv_Z (sub_mem hα'_Z hβ_Z)
    have hmu_Z : mu ∈ LieSuperalgebra.centerSubmodule 𝒜 :=
      centerSubmodule_mul_mem 𝒜 hsimple h2 hαinv_Z hβ'_Z
    have hlam_c : lam ∈ Subring.center A :=
      ((mem_centerSubmodule_iff_mem_center_and_zero 𝒜 hsimple h2).mp hlam_Z).1
    have hmu_c : mu ∈ Subring.center A :=
      ((mem_centerSubmodule_iff_mem_center_and_zero 𝒜 hsimple h2).mp hmu_Z).1
    have hb2 : b ^ 2 = lam * b + mu := by
      have hcomm1 : b * (α * b) = α * b ^ 2 := by
        rw [← mul_assoc, Subring.mem_center_iff.mp hα_c b, mul_assoc, pow_two]
      have hcomm2 : b * β = β * b := Subring.mem_center_iff.mp hβ_c b
      have hαb2 : α * b ^ 2 = (α' - β) * b + β' := by
        have h' : α * b ^ 2 + β * b = α' * b + β' := by
          simpa only [mul_add, hcomm1, hcomm2] using hrel
        calc α * b ^ 2 = (α * b ^ 2 + β * b) - β * b := by noncomm_ring
          _ = (α' * b + β') - β * b := by rw [h']
          _ = (α' - β) * b + β' := by noncomm_ring
      calc b ^ 2 = (αinv * α) * b ^ 2 := by rw [hαinv_α, one_mul]
        _ = αinv * (α * b ^ 2) := mul_assoc _ _ _
        _ = αinv * ((α' - β) * b + β') := by rw [hαb2]
        _ = lam * b + mu := by simp only [lam, mu, mul_add, mul_assoc]
    have hbr_b2 : a * b ^ 2 - b ^ 2 * a = 2 * (w * b) := by
      have hbw : b * w = w * b := Subring.mem_center_iff.mp hw_c b
      calc a * b ^ 2 - b ^ 2 * a = (a * b - b * a) * b + b * (a * b - b * a) := by
            rw [pow_two]; noncomm_ring
        _ = w * b + w * b := by rw [← hw_eq, hbw]
        _ = 2 * (w * b) := by rw [← two_mul]
    have hbr_lin : a * (lam * b + mu) - (lam * b + mu) * a = lam * w := by
      have h1 : a * lam = lam * a := Subring.mem_center_iff.mp hlam_c a
      have h2m : a * mu = mu * a := Subring.mem_center_iff.mp hmu_c a
      calc a * (lam * b + mu) - (lam * b + mu) * a
          = (a * lam) * b + a * mu - lam * b * a - mu * a := by noncomm_ring
        _ = (lam * a) * b + mu * a - lam * b * a - mu * a := by rw [h1, h2m]
        _ = lam * (a * b - b * a) := by noncomm_ring
        _ = lam * w := by rw [← hw_eq]
    have h2wb : 2 * (w * b) = lam * w := by rw [← hbr_b2, hb2, hbr_lin]
    have hb_eq : half * lam = b := by
      have hlam_w : lam * w = w * lam := (Subring.mem_center_iff.mp hlam_c w).symm
      have hw2 : 2 * w = w * 2 := Subring.mem_center_iff.mp hw_c 2
      have h2b : 2 * b = lam := by
        calc 2 * b = (winv * w) * (2 * b) := by rw [hwinv_w, one_mul]
          _ = winv * ((w * 2) * b) := by noncomm_ring
          _ = winv * (2 * (w * b)) := by rw [← hw2]; noncomm_ring
          _ = winv * (lam * w) := by rw [h2wb]
          _ = (winv * w) * lam := by rw [hlam_w, mul_assoc]
          _ = lam := by rw [hwinv_w, one_mul]
      calc half * lam = half * (2 * b) := by rw [h2b]
        _ = (half * 2) * b := (mul_assoc _ _ _).symm
        _ = b := by rw [hhalf2, one_mul]
    exact hnot (half * lam) (centerSubmodule_mul_mem 𝒜 hsimple h2 hhalf_Z hlam_Z) hb_eq
  · have hd2_Z : ∀ x : A, d (d x) ∈ LieSuperalgebra.centerSubmodule 𝒜 := fun x ↦ by
      obtain ⟨α, β, hα_Z, hβ_Z, hdx⟩ := hquad x
      by_cases hα0 : α = 0
      · subst hα0
        rw [zero_mul, zero_add] at hdx
        rw [hdx]
        exact hβ_Z
      · exact False.elim (hα ⟨x, α, β, hα_Z, hβ_Z, hα0, hdx⟩)
    by_cases hβ : ∃ x : A, d (d x) ≠ 0
    · obtain ⟨x, hdx0⟩ := hβ
      have hdx_Z : d (d x) ∈ LieSuperalgebra.centerSubmodule 𝒜 := hd2_Z x
      have hdbx_Z : d (d (b * x)) ∈ LieSuperalgebra.centerSubmodule 𝒜 := hd2_Z (b * x)
      obtain ⟨βinv, hβinv_Z, hmulβ, _⟩ :=
        exists_inv_of_mem_centerSubmodule 𝒜 hsimple h2 hdx_Z hdx0
      have hb_eq : d (d (b * x)) * βinv = b := by
        rw [hd_mul_b, hd_mul_b, mul_assoc, hmulβ, mul_one]
      exact hnot (d (d (b * x)) * βinv)
        (centerSubmodule_mul_mem 𝒜 hsimple h2 hdbx_Z hβinv_Z) hb_eq
    · push Not at hβ
      exact hnot b (mem_centerSubmodule_of_mem_zero_of_forall_lie_lie_eq_zero 𝒜 hsimple h2 hb0 hβ)
        rfl

/-- **Step 4 of Montgomery's theorem**: in a graded-simple associative algebra `(A, 𝒜)` with
`(2 : A) ≠ 0` satisfying `\label{Cond}`, any graded Lie ideal `W` of `[A, A]_s` whose
supercommutator `[W, W]_s` lies in `centerSubmodule 𝒜` satisfies `W ≤ centerSubmodule 𝒜`.
The proof works uniformly in every characteristic `≠ 2` (including characteristic `3`). -/
theorem derived_ideal_abelian_imp_le_center (hsimple : IsGradedSimpleAlgebra 𝒜) (h2 : (2 : A) ≠ 0)
    (hcond : ∀ u ∈ 𝒜 1,
      u ^ 2 ∈ LieSuperalgebra.centerSubmodule 𝒜 → u ∈ LieSuperalgebra.centerSubmodule 𝒜)
    {W : Submodule R A} (hW_gr : IsGradedSubmodule 𝒜 W)
    (hW_ideal : ∀ l ∈ LieSuperalgebra.derivedSubmodule 𝒜, ∀ w ∈ W,
      LieSuperalgebra.bracket 𝒜 l w ∈ W)
    (hW_abel : ∀ w₁ ∈ W, ∀ w₂ ∈ W,
      LieSuperalgebra.bracket 𝒜 w₁ w₂ ∈ LieSuperalgebra.centerSubmodule 𝒜) :
    W ≤ LieSuperalgebra.centerSubmodule 𝒜 := by
  have hW_even : W ≤ 𝒜 0 := le_zero_of_derived_le_center 𝒜 hsimple h2 hcond hW_gr hW_abel
  have hW_comm : ∀ a ∈ W, ∀ b ∈ W, LieSuperalgebra.bracket 𝒜 a b = 0 :=
    bracket_eq_zero_of_derived_le_center 𝒜 hsimple h2 hcond hW_gr hW_ideal hW_abel
  intro w hw
  have hw0 : w ∈ 𝒜 0 := hW_even hw
  let d : A → A := fun r ↦ w * r - r * w
  have hd_eq : ∀ r : A, d r = LieSuperalgebra.bracket 𝒜 w r := fun r ↦
    (bracket_ofGradedAlgebra_zero_left 𝒜 hw0 r).symm
  have hd_L₀_W : ∀ l ∈ LieSuperalgebra.derivedSubmodule 𝒜, d l ∈ W := fun l hl ↦ by
    rw [hd_eq l]
    exact bracket_mem_of_ideal_right 𝒜 hW_gr hW_ideal hw hl
  have hd2_L₀ : ∀ l ∈ LieSuperalgebra.derivedSubmodule 𝒜, d (d l) = 0 := fun l hl ↦ by
    rw [hd_eq (d l)]
    exact hW_comm w hw (d l) (hd_L₀_W l hl)
  have hd_mul_w : ∀ z : A, d (w * z) = w * d z := fun z ↦ by dsimp [d]; noncomm_ring
  have hd2_mul_w : ∀ z : A, d (d (w * z)) = w * d (d z) := fun z ↦ by
    rw [hd_mul_w, hd_mul_w]
  have hd_add : ∀ x y : A, d (x + y) = d x + d y := fun x y ↦ by dsimp [d]; noncomm_ring
  have hd2_add : ∀ x y : A, d (d (x + y)) = d (d x) + d (d y) := fun x y ↦ by
    rw [hd_add, hd_add]
  have hd_smul : ∀ (c : ℤˣ) (x : A), d (c • x) = c • d x := fun c x ↦ by
    rcases Int.units_eq_one_or c with rfl | rfl
    · simp only [one_smul]
    · dsimp [d]; simp only [Units.neg_smul, one_smul]; noncomm_ring
  have hd2_smul : ∀ (c : ℤˣ) (x : A), d (d (c • x)) = c • d (d x) := fun c x ↦ by
    rw [hd_smul, hd_smul]
  have hd2_prod_hom : ∀ {j k : ZMod 2} {x y : A}, x ∈ 𝒜 j → y ∈ 𝒜 k → d (d (d y * x)) = 0 :=
    fun {j k x y} hx hy ↦ by
      have hwx_mem : w * x ∈ 𝒜 j := by
        simpa using SetLike.mul_mem_graded hw0 hx
      have hbr_id : LieSuperalgebra.bracket 𝒜 (w * x) y - w * LieSuperalgebra.bracket 𝒜 x y =
          koszulSign j k • (d y * x) := by
        rw [LieSuperalgebra.ofGradedAlgebra_bracket_apply_of_mem 𝒜 hwx_mem hy,
          LieSuperalgebra.ofGradedAlgebra_bracket_apply_of_mem 𝒜 hx hy,
          supercommutator_def, supercommutator_def]
        rcases Int.units_eq_one_or (koszulSign j k) with hs | hs <;>
          simp only [hs, one_smul, Units.neg_smul, d] <;> noncomm_ring
      have h0a : d (d (LieSuperalgebra.bracket 𝒜 (w * x) y)) = 0 :=
        hd2_L₀ _ (LieSuperalgebra.bracket_mem_derivedSubmodule 𝒜 (w * x) y)
      have h0b : d (d (w * LieSuperalgebra.bracket 𝒜 x y)) = 0 := by
        rw [hd2_mul_w, hd2_L₀ _ (LieSuperalgebra.bracket_mem_derivedSubmodule 𝒜 x y), mul_zero]
      have h0c : d (d (koszulSign j k • (d y * x))) = 0 := by
        rw [← hbr_id, sub_eq_add_neg, hd2_add, h0a, zero_add]
        have hneg : d (d (-(w * LieSuperalgebra.bracket 𝒜 x y))) =
            (-1 : ℤˣ) • d (d (w * LieSuperalgebra.bracket 𝒜 x y)) := by
          rw [← hd2_smul (-1)]; simp
        rw [hneg, h0b, smul_zero]
      rw [hd2_smul] at h0c
      rcases Int.units_eq_one_or (koszulSign j k) with hs | hs
      · simpa [hs] using h0c
      · simpa [hs] using h0c
  have hd2_prod : ∀ x y : A, d (d (d y * x)) = 0 := fun x y ↦ by
    have hsplit : d y * x =
        ((d (proj 𝒜 0 y) * proj 𝒜 0 x + d (proj 𝒜 1 y) * proj 𝒜 0 x) +
         (d (proj 𝒜 0 y) * proj 𝒜 1 x + d (proj 𝒜 1 y) * proj 𝒜 1 x)) := by
      conv_lhs => rw [← proj_zero_add_proj_one 𝒜 y, ← proj_zero_add_proj_one 𝒜 x, hd_add]
      noncomm_ring
    rw [hsplit, hd2_add, hd2_add, hd2_add,
      hd2_prod_hom (proj_mem 𝒜 0 x) (proj_mem 𝒜 0 y),
      hd2_prod_hom (proj_mem 𝒜 0 x) (proj_mem 𝒜 1 y),
      hd2_prod_hom (proj_mem 𝒜 1 x) (proj_mem 𝒜 0 y),
      hd2_prod_hom (proj_mem 𝒜 1 x) (proj_mem 𝒜 1 y)]
    simp
  refine mem_centerSubmodule_of_mem_zero_of_forall_lie_lie_eq_zero 𝒜 hsimple h2 hw0 fun y ↦ ?_
  change d (d y) = 0
  let a := d y
  let t := d a
  have ha_L₀ : a ∈ LieSuperalgebra.derivedSubmodule 𝒜 := by
    dsimp [a]; rw [hd_eq y]; exact LieSuperalgebra.bracket_mem_derivedSubmodule 𝒜 w y
  have ht_W : t ∈ W := hd_L₀_W a ha_L₀
  have ht0 : t ∈ 𝒜 0 := hW_even ht_W
  have hdt : d t = 0 := by
    rw [hd_eq t]; exact hW_comm w hw t ht_W
  have ht_sq2 : 2 * (t * t) = 0 := by
    have hda2 : d (a * a) = t * a + a * t := by dsimp [t, d]; noncomm_ring
    have hd2a2 : d (d (a * a)) = d t * a + t * d a + d a * t + a * d t := by
      rw [hda2]; dsimp [d]; noncomm_ring
    have hd2_0 : d (d (a * a)) = 0 := hd2_prod a y
    rw [hd2_0, hdt, zero_mul, mul_zero, zero_add, add_zero] at hd2a2
    change 0 = t * t + t * t at hd2a2
    rw [← two_mul] at hd2a2
    exact hd2a2.symm
  have ht_sq : t * t = 0 := two_mul_eq_zero_imp 𝒜 hsimple h2 _ ht_sq2
  have htz_t : ∀ z ∈ LieSuperalgebra.derivedSubmodule 𝒜, t * z * t = 0 := fun z hz ↦ by
    have hbr_W : LieSuperalgebra.bracket 𝒜 t z ∈ W :=
      bracket_mem_of_ideal_right 𝒜 hW_gr hW_ideal ht_W hz
    have hbr2 : t * (t * z - z * t) - (t * z - z * t) * t = 0 := by
      rw [← bracket_ofGradedAlgebra_zero_left 𝒜 ht0 z,
        ← bracket_ofGradedAlgebra_zero_left 𝒜 ht0 _]
      exact hW_comm t ht_W _ hbr_W
    have h2tzt : 2 * (t * z * t) = 0 := by
      have hexp : t * (t * z - z * t) - (t * z - z * t) * t =
          (t * t) * z + z * (t * t) - 2 * (t * z * t) := by
        rw [two_mul]; noncomm_ring
      rw [hexp, ht_sq, zero_mul, mul_zero, add_zero, zero_sub, neg_eq_zero] at hbr2
      exact hbr2
    exact two_mul_eq_zero_imp 𝒜 hsimple h2 _ h2tzt
  have htxt_hom : ∀ {j : ZMod 2} {x : A}, x ∈ 𝒜 j → t * x * t = 0 := fun {j x} hx ↦ by
    have hhom_r : ∀ {k : ZMod 2} {r : A}, r ∈ 𝒜 k → (t * x * t) * r * t = 0 := fun {k r} hr ↦ by
      have htr : t * r ∈ 𝒜 k := by
        simpa using SetLike.mul_mem_graded ht0 hr
      have hbr_xtr : LieSuperalgebra.bracket 𝒜 x (t * r) ∈ LieSuperalgebra.derivedSubmodule 𝒜 :=
        LieSuperalgebra.bracket_mem_derivedSubmodule 𝒜 x (t * r)
      have hz := htz_t _ hbr_xtr
      rw [LieSuperalgebra.ofGradedAlgebra_bracket_apply_of_mem 𝒜 hx htr, supercommutator_def] at hz
      rcases Int.units_eq_one_or (koszulSign j k) with hs | hs
      · have hcalc : t * (x * (t * r) - t * r * x) * t =
            (t * x * t) * r * t - ((t * t) * r * x * t) := by noncomm_ring
        rw [hs, one_smul] at hz
        rw [hcalc, ht_sq, zero_mul, zero_mul, zero_mul, sub_zero] at hz
        exact hz
      · have hcalc : t * (x * (t * r) - (-1 : ℤˣ) • (t * r * x)) * t =
            (t * x * t) * r * t + ((t * t) * r * x * t) := by
          simp only [Units.neg_smul, one_smul]; noncomm_ring
        rw [hs] at hz
        rw [hcalc, ht_sq, zero_mul, zero_mul, zero_mul, add_zero] at hz
        exact hz
    have hall : ∀ r : A, (t * x * t) * r * t = 0 := fun r ↦ by
      rw [← proj_zero_add_proj_one 𝒜 r, mul_add, add_mul,
        hhom_r (proj_mem 𝒜 0 r), hhom_r (proj_mem 𝒜 1 r), add_zero]
    have htxt_mem : t * x * t ∈ 𝒜 j := by
      have h1 := SetLike.mul_mem_graded ht0 hx
      rw [zero_add] at h1
      have h2m := SetLike.mul_mem_graded h1 ht0
      rw [add_zero] at h2m
      exact h2m
    rcases eq_zero_or_eq_zero_of_forall_mul_mul_eq_zero 𝒜 hsimple htxt_mem hall with h0 | htzero
    · exact h0
    · rw [htzero, mul_zero]
  have htxt : ∀ x : A, t * x * t = 0 := fun x ↦ by
    rw [← proj_zero_add_proj_one 𝒜 x, mul_add, add_mul,
      htxt_hom (proj_mem 𝒜 0 x), htxt_hom (proj_mem 𝒜 1 x), add_zero]
  exact eq_zero_of_forall_mul_mul_self_eq_zero 𝒜 hsimple ht0 htxt

end Step4

end

end Papers.arxiv_2302_11857
