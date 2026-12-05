module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexandr Polujan, Enes Pasalic, Sadmir
   Kudin, Fengrong Zhang, "Bent functions satisfying the dual bent condition and permutations
   with the $(\mathcal{A}_m)$ property", arXiv:2310.10162, https://arxiv.org/abs/2310.10162.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_10162.MSubspace
public import Papers.arxiv_2310_10162.SecondaryConstructions

import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Sufficient Condition for Bent 4-Concatenations Outside $\mathcal{M}^{\#}$

This module formalizes Section 3 of Polujan, Pasalic, Kudin, and Zhang, *Bent functions satisfying
the dual bent condition and permutations with the $(\mathcal{A}_m)$ property*
(`arXiv:2310.10162v1`), inside `namespace Papers.«arxiv-2310.10162»` under standard Lean axioms,
proving the repaired statement of Theorem 3.1 together with its explicit
zero-shift ($s = 0$) specialization (see `README.md` `## Formalization Notes` regarding the omitted
$\pi_1 \ne \pi_3, \pi_2 \ne \pi_3$ conditions in Theorem 3.1 and the $a^8$ coefficient in
Example 2):

- **Repaired sufficient condition for bent 4-concatenation outside $\mathcal{M}^{\#}$**
  (Theorem 3.1):
  `not_mem_mmCompletedClass_concat4_equalMMForm` (vector-space version),
  `not_mem_mmCompletedClass_concat4_maioranaMcFarlandField` (finite-field trace version), and their
  $s = 0$ specializations `not_mem_mmCompletedClass_concat4_equalMMForm_zero_shift` and
  `not_mem_mmCompletedClass_concat4_maioranaMcFarlandField_zero_shift`. When $m \ge 3$,
  $\pi_1, \pi_2, \pi_3$ satisfy $(\mathcal{A}_m)$, $\pi_1 \ne \pi_3$, $\pi_2 \ne \pi_3$,
  $\pi_1 + \pi_2$ satisfies `HasPropertyP1` and `HasNoComponentLinearStructure` (respectively
  `HasNoComponentLinearStructureField`), and the dual bent condition holds for
  $h_1, h_2, h_3, h_4 = h_1 + h_2 + h_3 + s$, the 4-concatenation
  $f = f_1 \mathbin{\|} f_2 \mathbin{\|} f_3 \mathbin{\|} f_4$ is bent and outside
  $\mathcal{M}^{\#}$.

The counterexample showing necessity of $\pi_1 \ne \pi_3 \land \pi_2 \ne \pi_3$
(`Papers.«arxiv-2310.10162».theorem33_counterexample_gf32`) is formalized in
`Papers.«arxiv-2310.10162».InversionAndErrata`, and the $\mathbb{F}_{2^4}$ witness for Example 2
(`Papers.«arxiv-2310.10162».example34_gf16_repaired`) is formalized in
`Papers.«arxiv-2310.10162».FieldExamples`.

## Main declarations

- `Papers.«arxiv-2310.10162».not_mem_mmCompletedClass_concat4_equalMMForm`: repaired Theorem 3.1
  (vector-space version).
- `Papers.«arxiv-2310.10162».not_mem_mmCompletedClass_concat4_maioranaMcFarlandField`: repaired
  Theorem 3.1 (finite-field trace version).
- `Papers.«arxiv-2310.10162».not_mem_mmCompletedClass_concat4_equalMMForm_zero_shift`: repaired
  Theorem 3.1 specialized to $s = 0$ (vector-space version).
- `Papers.«arxiv-2310.10162».not_mem_mmCompletedClass_concat4_maioranaMcFarlandField_zero_shift`:
  repaired Theorem 3.1 specialized to $s = 0$ (finite-field trace version).

## Source correspondence

`final_v3_dual-bent_CCDS-BFA_submission.tex` (`arXiv:2310.10162v1`):

- Section 3, Theorem 3.1:
  `not_mem_mmCompletedClass_concat4_equalMMForm`,
  `not_mem_mmCompletedClass_concat4_maioranaMcFarlandField`,
  `not_mem_mmCompletedClass_concat4_equalMMForm_zero_shift`,
  `not_mem_mmCompletedClass_concat4_maioranaMcFarlandField_zero_shift` (with counterexample
  `theorem33_counterexample_gf32` in `Papers.«arxiv-2310.10162».InversionAndErrata`).
- Section 3, Example 2:
  `example34_gf16_repaired` in `Papers.«arxiv-2310.10162».FieldExamples`.
-/

public section

namespace Papers.arxiv_2310_10162

open BooleanFunction Finset

/-! ### 1. Second-Order Derivative Identities and Repaired Sufficient Condition -/

section OutsideMMTheorem

private def concat4MM {m : ℕ}
    (π₁ π₂ π₃ : (Fin m → ZMod 2) → (Fin m → ZMod 2))
    (h₁ h₂ h₃ s : (Fin m → ZMod 2) → ZMod 2) :
    (Fin (2 * m + 2) → ZMod 2) → ZMod 2 :=
  let f₁ := equalMMForm π₁ h₁
  let f₂ := equalMMForm π₂ h₂
  let f₃ := equalMMForm π₃ h₃
  let f₄ : (Fin (2 * m) → ZMod 2) → ZMod 2 :=
    fun z ↦ f₁ z + f₂ z + f₃ z + s ((equalBlockEquiv m).symm z).2
  concat4 f₁ f₂ f₃ f₄

private lemma concat4_mm_eval {m : ℕ}
    (π₁ π₂ π₃ : (Fin m → ZMod 2) → (Fin m → ZMod 2))
    (h₁ h₂ h₃ s : (Fin m → ZMod 2) → ZMod 2)
    (x y : Fin m → ZMod 2) (y₁ y₂ : ZMod 2) :
    concat4MM π₁ π₂ π₃ h₁ h₂ h₃ s
        ((splitLastTwo (2 * m)).symm (equalBlockEquiv m (x, y), y₁, y₂)) =
      dotProduct x (π₁ y + y₁ • (π₁ y + π₃ y) + y₂ • (π₁ y + π₂ y)) +
        (h₁ y + y₁ * (h₁ y + h₃ y) + y₂ * (h₁ y + h₂ y) + y₁ * y₂ * s y) := by
  dsimp only [concat4MM]
  rw [concat4_def]
  simp only [LinearEquiv.apply_symm_apply, LinearEquiv.symm_apply_apply,
    equalMMForm_equalBlockEquiv, dotProduct_add, dotProduct_smul, smul_eq_mul]
  have hsum4 :
      (dotProduct x (π₁ y) + h₁ y) + (dotProduct x (π₂ y) + h₂ y) +
          (dotProduct x (π₃ y) + h₃ y) +
          (dotProduct x (π₁ y) + h₁ y + (dotProduct x (π₂ y) + h₂ y) +
            (dotProduct x (π₃ y) + h₃ y) + s y) = s y := by
    have h' : ∀ a b c d : ZMod 2, a + b + c + (a + b + c + d) =
        (a + a) + (b + b) + (c + c) + d := fun _ _ _ _ ↦ by ring
    rw [h']
    simp [CharTwo.add_self_eq_zero]
  rw [hsum4]
  ring

private lemma diff_x_eval {m : ℕ}
    (π₁ π₂ π₃ : (Fin m → ZMod 2) → (Fin m → ZMod 2))
    (h₁ h₂ h₃ s : (Fin m → ZMod 2) → ZMod 2)
    (x e y : Fin m → ZMod 2) (y₁ y₂ : ZMod 2) :
    let f := concat4MM π₁ π₂ π₃ h₁ h₂ h₃ s
    f ((splitLastTwo (2 * m)).symm (equalBlockEquiv m (x + e, y), y₁, y₂)) +
      f ((splitLastTwo (2 * m)).symm (equalBlockEquiv m (x, y), y₁, y₂)) =
      dotProduct e (π₁ y + y₁ • (π₁ y + π₃ y) + y₂ • (π₁ y + π₂ y)) := by
  dsimp only
  rw [concat4_mm_eval, concat4_mm_eval, add_dotProduct]
  have h' : ∀ a b c : ZMod 2, (a + b + c) + (a + c) = b + (a + a) + (c + c) :=
    fun _ _ _ ↦ by ring
  rw [h']
  simp [CharTwo.add_self_eq_zero]

private lemma diff_x_y2_eval {m : ℕ}
    (π₁ π₂ π₃ : (Fin m → ZMod 2) → (Fin m → ZMod 2))
    (h₁ h₂ h₃ s : (Fin m → ZMod 2) → ZMod 2)
    (x e y : Fin m → ZMod 2) (y₁ y₂ : ZMod 2) :
    let f := concat4MM π₁ π₂ π₃ h₁ h₂ h₃ s
    (f ((splitLastTwo (2 * m)).symm (equalBlockEquiv m (x + e, y), y₁, y₂ + 1)) +
      f ((splitLastTwo (2 * m)).symm (equalBlockEquiv m (x, y), y₁, y₂ + 1))) +
    (f ((splitLastTwo (2 * m)).symm (equalBlockEquiv m (x + e, y), y₁, y₂)) +
      f ((splitLastTwo (2 * m)).symm (equalBlockEquiv m (x, y), y₁, y₂))) =
      dotProduct e (π₁ y + π₂ y) := by
  dsimp only
  rw [diff_x_eval, diff_x_eval]
  simp only [add_smul, one_smul, dotProduct_add]
  have h' : ∀ a b c : ZMod 2, (a + (b + c)) + (a + b) = c + (a + a) + (b + b) :=
    fun _ _ _ ↦ by ring
  rw [h']
  simp [CharTwo.add_self_eq_zero]

private lemma diff_x_y2_secondDeriv_concat4_mm {m : ℕ}
    (π₁ π₂ π₃ : (Fin m → ZMod 2) → (Fin m → ZMod 2))
    (h₁ h₂ h₃ s : (Fin m → ZMod 2) → ZMod 2)
    (a₁ a₂ b₁ b₂ e y : Fin m → ZMod 2) (a'₁ a'₂ b'₁ b'₂ : ZMod 2) :
    let f := concat4MM π₁ π₂ π₃ h₁ h₂ h₃ s
    let a := (splitLastTwo (2 * m)).symm (equalBlockEquiv m (a₁, a₂), a'₁, a'₂)
    let b := (splitLastTwo (2 * m)).symm (equalBlockEquiv m (b₁, b₂), b'₁, b'₂)
    secondDeriv a b f ((splitLastTwo (2 * m)).symm (equalBlockEquiv m (e, y), 0, 1)) +
      secondDeriv a b f ((splitLastTwo (2 * m)).symm (equalBlockEquiv m (0, y), 0, 1)) +
      secondDeriv a b f ((splitLastTwo (2 * m)).symm (equalBlockEquiv m (e, y), 0, 0)) +
      secondDeriv a b f ((splitLastTwo (2 * m)).symm (equalBlockEquiv m (0, y), 0, 0)) =
      dotProduct e (secondDeriv a₂ b₂ (π₁ + π₂) y) := by
  dsimp only
  simp only [secondDeriv_apply, ← map_add, Prod.mk_add_mk, zero_add]
  have h1 : ∀ (x₁ x₂ x₃ x₄ y₁ y₂ y₃ y₄ z₁ z₂ z₃ z₄ w₁ w₂ w₃ w₄ : ZMod 2),
      (x₁ + x₂ + x₃ + x₄) + (y₁ + y₂ + y₃ + y₄) + (z₁ + z₂ + z₃ + z₄) + (w₁ + w₂ + w₃ + w₄) =
        ((x₁ + y₁) + (z₁ + w₁)) + ((x₂ + y₂) + (z₂ + w₂)) +
        ((x₃ + y₃) + (z₃ + w₃)) + ((x₄ + y₄) + (z₄ + w₄)) := by
    intros; ring
  rw [h1]
  have hp1 : e + b₁ + a₁ = (b₁ + a₁) + e := by abel
  have hp2 : e + a₁ = a₁ + e := add_comm e a₁
  have hp3 : e + b₁ = b₁ + e := add_comm e b₁
  have hp4 : e = 0 + e := (zero_add e).symm
  have hq1 : 1 + b'₂ + a'₂ = (b'₂ + a'₂) + 1 := by ring
  have hq2 : 1 + a'₂ = a'₂ + 1 := add_comm 1 a'₂
  have hq3 : 1 + b'₂ = b'₂ + 1 := add_comm 1 b'₂
  have hq4 : (1 : ZMod 2) = 0 + 1 := (zero_add 1).symm
  rw [hp1, hp2, hp3, hq1, hq2, hq3]
  conv_lhs =>
    arg 2; arg 1; arg 1; rw [hp4, hq4]
  conv_lhs =>
    arg 2; arg 1; arg 2; rw [hq4]
  conv_lhs =>
    arg 2; arg 2; arg 1; rw [hp4]
  rw [diff_x_y2_eval, diff_x_y2_eval, diff_x_y2_eval, diff_x_y2_eval]
  simp only [Pi.add_apply, dotProduct_add]

private lemma diff_y2_secondDeriv_a100_concat4_mm {m : ℕ}
    (π₁ π₂ π₃ : (Fin m → ZMod 2) → (Fin m → ZMod 2))
    (h₁ h₂ h₃ s : (Fin m → ZMod 2) → ZMod 2)
    (a₁ v₁ v₂ y : Fin m → ZMod 2) (c₁ c₂ : ZMod 2) :
    let f := concat4MM π₁ π₂ π₃ h₁ h₂ h₃ s
    let a := (splitLastTwo (2 * m)).symm (equalBlockEquiv m (a₁, 0), 0, 0)
    let v := (splitLastTwo (2 * m)).symm (equalBlockEquiv m (v₁, v₂), c₁, c₂)
    secondDeriv a v f ((splitLastTwo (2 * m)).symm (equalBlockEquiv m (0, y), 0, 1)) +
      secondDeriv a v f ((splitLastTwo (2 * m)).symm (equalBlockEquiv m (0, y), 0, 0)) =
      dotProduct a₁ (firstDeriv v₂ (π₁ + π₂) y) := by
  dsimp only
  simp only [secondDeriv_apply, ← map_add, Prod.mk_add_mk, zero_add, add_zero]
  have hre : ∀ (p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄ : ZMod 2),
      (p₁ + p₂ + p₃ + p₄) + (q₁ + q₂ + q₃ + q₄) =
        ((p₁ + p₃) + (q₁ + q₃)) + ((p₂ + p₄) + (q₂ + q₄)) := by intros; ring
  rw [hre]
  have hp1 : a₁ = 0 + a₁ := (zero_add a₁).symm
  have hq1 : 1 + c₂ = c₂ + 1 := add_comm 1 c₂
  have hq2 : (1 : ZMod 2) = 0 + 1 := (zero_add 1).symm
  rw [hq1]
  conv_lhs =>
    arg 2; arg 1; arg 1; rw [hp1, hq2]
  conv_lhs =>
    arg 2; arg 1; arg 2; rw [hq2]
  conv_lhs =>
    arg 2; arg 2; arg 1; rw [hp1]
  rw [diff_x_y2_eval, diff_x_y2_eval]
  simp only [firstDeriv_apply, Pi.add_apply, dotProduct_add]

private lemma secondDeriv_a100_v10_concat4_mm {m : ℕ}
    (π₁ π₂ π₃ : (Fin m → ZMod 2) → (Fin m → ZMod 2))
    (h₁ h₂ h₃ s : (Fin m → ZMod 2) → ZMod 2)
    (a₁ v₁ y : Fin m → ZMod 2) (c₁ c₂ : ZMod 2) :
    let f := concat4MM π₁ π₂ π₃ h₁ h₂ h₃ s
    let a := (splitLastTwo (2 * m)).symm (equalBlockEquiv m (a₁, 0), 0, 0)
    let v := (splitLastTwo (2 * m)).symm (equalBlockEquiv m (v₁, 0), c₁, c₂)
    secondDeriv a v f ((splitLastTwo (2 * m)).symm (equalBlockEquiv m (0, y), 0, 0)) =
      dotProduct a₁ (c₁ • (π₁ y + π₃ y) + c₂ • (π₁ y + π₂ y)) := by
  dsimp only
  simp only [secondDeriv_apply, ← map_add, Prod.mk_add_mk, zero_add, add_zero]
  have hre : ∀ (p₁ p₂ p₃ p₄ : ZMod 2), p₁ + p₂ + p₃ + p₄ = (p₁ + p₃) + (p₂ + p₄) := by
    intros; ring
  rw [hre]
  have hp1 : a₁ = 0 + a₁ := (zero_add a₁).symm
  conv_lhs => arg 2; arg 1; rw [hp1]
  rw [diff_x_eval, diff_x_eval]
  simp only [zero_smul, add_zero, dotProduct_add]
  have h' : ∀ p q r : ZMod 2, (p + q + r) + p = (p + p) + (q + r) := fun _ _ _ ↦ by ring
  rw [h', CharTwo.add_self_eq_zero, zero_add]

/-- Repaired sufficient condition for the 4-concatenation of four Maiorana–McFarland bent functions
to lie outside $\mathcal{M}^{\#}$ (vector-space version): let $m \ge 3$, let $\pi_1, \pi_2, \pi_3$
be permutations of $\mathbb{F}_2^m$ satisfying $(\mathcal{A}_m)$ with $\pi_1 \ne \pi_3$ and
$\pi_2 \ne \pi_3$, and suppose that $\pi_1 + \pi_2$ satisfies `HasPropertyP1` and
`HasNoComponentLinearStructure`. Let $h_1, h_2, h_3, s \in \mathcal{B}_m$ satisfy the generalized
dual bent condition. Then $f = f_1 \mathbin{\|} f_2 \mathbin{\|} f_3 \mathbin{\|} f_4 \in
\mathcal{B}_{2m+2}$ is bent and outside $\mathcal{M}^{\#}$. -/
theorem not_mem_mmCompletedClass_concat4_equalMMForm {m : ℕ} (hm : 3 ≤ m)
    {π₁ π₂ π₃ : Equiv.Perm (Fin m → ZMod 2)} (hAm : HasAmProperty π₁ π₂ π₃)
    (h13 : (π₁ : (Fin m → ZMod 2) → (Fin m → ZMod 2)) ≠ π₃)
    (h23 : (π₂ : (Fin m → ZMod 2) → (Fin m → ZMod 2)) ≠ π₃)
    (hP1_12 : HasPropertyP1 (fun y ↦ π₁ y + π₂ y))
    (hNoLS_12 : HasNoComponentLinearStructure (fun y ↦ π₁ y + π₂ y))
    (h₁ h₂ h₃ s : (Fin m → ZMod 2) → ZMod 2)
    (hcond : ∀ u : Fin m → ZMod 2,
      h₁ (π₁.symm u) + h₂ (π₂.symm u) + h₃ (π₃.symm u) +
        (h₁ + h₂ + h₃ + s) (hAm.pi4.symm u) = 1) :
    let f₁ := equalMMForm π₁ h₁
    let f₂ := equalMMForm π₂ h₂
    let f₃ := equalMMForm π₃ h₃
    let f₄ : (Fin (2 * m) → ZMod 2) → ZMod 2 :=
      fun z ↦ f₁ z + f₂ z + f₃ z + s ((equalBlockEquiv m).symm z).2
    IsBentZMod2 (n := 2 * (m + 1)) (concat4 f₁ f₂ f₃ f₄) ∧
      concat4 f₁ f₂ f₃ f₄ ∉ mmCompletedClass (m + 1) := by
  dsimp only
  set f := concat4MM π₁ π₂ π₃ h₁ h₂ h₃ s
  have hbent_res := isBentZMod2_concat4_equalMMForm_of_sum_eq_one hAm h₁ h₂ h₃ s hcond
  have hfbent : IsBentZMod2 (n := 2 * (m + 1)) f := hbent_res.2.2
  refine ⟨hfbent, fun hfMM ↦ ?_⟩
  rcases (dillon_criterion_mmCompletedClass hfbent).mp hfMM with ⟨W, hWdim, hWM⟩
  rw [isMSubspace_iff_apply] at hWM
  let splitAll : (Fin (2 * m + 2) → ZMod 2) ≃ₗ[ZMod 2]
      ((Fin m → ZMod 2) × (Fin m → ZMod 2)) × (ZMod 2 × ZMod 2) :=
    (splitLastTwo (2 * m)).trans
      ((equalBlockEquiv m).symm.prodCongr (LinearEquiv.refl (ZMod 2) _))
  let projY : W →ₗ[ZMod 2] (Fin m → ZMod 2) :=
    (LinearMap.snd (ZMod 2) (Fin m → ZMod 2) (Fin m → ZMod 2)).comp
      ((LinearMap.fst (ZMod 2) _ _).comp (splitAll.toLinearMap.comp W.subtype))
  let projLast : W →ₗ[ZMod 2] ZMod 2 × ZMod 2 :=
    (LinearMap.snd (ZMod 2) _ _).comp (splitAll.toLinearMap.comp W.subtype)
  let projYLast : W →ₗ[ZMod 2] (Fin m → ZMod 2) × (ZMod 2 × ZMod 2) :=
    projY.prod projLast
  have hw_repr : ∀ w : W,
      w.1 = (splitLastTwo (2 * m)).symm
        (equalBlockEquiv m ((splitAll w.1).1.1, projY w), (projLast w).1, (projLast w).2) := by
    intro w
    have h1 := splitAll.symm_apply_apply w.1
    change ((splitLastTwo (2 * m)).symm
      (equalBlockEquiv m ((splitAll w.1).1.1, (splitAll w.1).1.2), (splitAll w.1).2)) = w.1 at h1
    exact h1.symm
  -- Step 1: dim(range projY) ≤ 1 by (P1) on π₁ + π₂.
  have hprojY_le : Module.finrank (ZMod 2) (LinearMap.range projY) ≤ 1 := by
    by_contra! hgt
    let k := Module.finrank (ZMod 2) (LinearMap.range projY)
    let B := Module.finBasis (ZMod 2) (LinearMap.range projY)
    obtain ⟨u₀, hu₀⟩ := (B ⟨0, by omega⟩).2
    obtain ⟨u₁, hu₁⟩ := (B ⟨1, by omega⟩).2
    have hne0 : projY u₀ ≠ 0 := by
      rw [hu₀]; intro h0; exact B.ne_zero ⟨0, by omega⟩ (Subtype.ext h0)
    have hne1 : projY u₁ ≠ 0 := by
      rw [hu₁]; intro h0; exact B.ne_zero ⟨1, by omega⟩ (Subtype.ext h0)
    have hne01 : projY u₀ ≠ projY u₁ := by
      rw [hu₀, hu₁]; intro h0
      have hi := congrArg Fin.val (B.injective (Subtype.ext h0))
      dsimp at hi; omega
    obtain ⟨y, hy⟩ := hP1_12 (projY u₀) (projY u₁) hne0 hne1 hne01
    have hex_i : ∃ i : Fin m,
        secondDeriv (projY u₀) (projY u₁) (fun z ↦ π₁ z + π₂ z) y i ≠ 0 := by
      by_contra! h0; exact hy (funext h0)
    rcases hex_i with ⟨i, hi⟩
    let e : Fin m → ZMod 2 := Pi.single i 1
    have hzero :
        secondDeriv u₀.1 u₁.1 f
          ((splitLastTwo (2 * m)).symm (equalBlockEquiv m (e, y), 0, 1)) +
        secondDeriv u₀.1 u₁.1 f
          ((splitLastTwo (2 * m)).symm (equalBlockEquiv m (0, y), 0, 1)) +
        secondDeriv u₀.1 u₁.1 f
          ((splitLastTwo (2 * m)).symm (equalBlockEquiv m (e, y), 0, 0)) +
        secondDeriv u₀.1 u₁.1 f
          ((splitLastTwo (2 * m)).symm (equalBlockEquiv m (0, y), 0, 0)) = 0 := by
      rw [hWM u₀.1 u₀.2 u₁.1 u₁.2, hWM u₀.1 u₀.2 u₁.1 u₁.2,
        hWM u₀.1 u₀.2 u₁.1 u₁.2, hWM u₀.1 u₀.2 u₁.1 u₁.2]
      simp
    rw [hw_repr u₀, hw_repr u₁, diff_x_y2_secondDeriv_concat4_mm] at hzero
    have hdot :
        dotProduct e
          (secondDeriv (projY u₀) (projY u₁) ((π₁ : _ → _) + (π₂ : _ → _)) y) =
          secondDeriv (projY u₀) (projY u₁) (fun z ↦ π₁ z + π₂ z) y i := by
      simp only [e, dotProduct, Pi.single_apply, ite_mul, one_mul, zero_mul,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      rfl
    rw [hdot] at hzero
    exact hi hzero
  -- Step 2: ker(projYLast) has dimension ≥ m - 2 ≥ 1.
  have hker_ge : m - 2 ≤ Module.finrank (ZMod 2) (LinearMap.ker projYLast) := by
    have hrt := LinearMap.finrank_range_add_finrank_ker projYLast
    have hr_le : Module.finrank (ZMod 2) (LinearMap.range projYLast) ≤ 3 := by
      have hsub : LinearMap.range projYLast ≤
          (LinearMap.range projY).prod (⊤ : Submodule (ZMod 2) (ZMod 2 × ZMod 2)) := by
        rintro _ ⟨w, rfl⟩
        exact ⟨⟨w, rfl⟩, trivial⟩
      have heq_prod :
          Module.finrank (ZMod 2)
              ((LinearMap.range projY).prod (⊤ : Submodule (ZMod 2) (ZMod 2 × ZMod 2))) =
            Module.finrank (ZMod 2) (LinearMap.range projY) +
              Module.finrank (ZMod 2) (⊤ : Submodule (ZMod 2) (ZMod 2 × ZMod 2)) := by
        rw [← Module.finrank_prod]
        exact (Submodule.prodEquiv (LinearMap.range projY)
          (⊤ : Submodule (ZMod 2) (ZMod 2 × ZMod 2))).finrank_eq
      calc Module.finrank (ZMod 2) (LinearMap.range projYLast)
          ≤ Module.finrank (ZMod 2)
              ((LinearMap.range projY).prod (⊤ : Submodule (ZMod 2) (ZMod 2 × ZMod 2))) :=
            Submodule.finrank_mono hsub
        _ = Module.finrank (ZMod 2) (LinearMap.range projY) +
              Module.finrank (ZMod 2) (⊤ : Submodule (ZMod 2) (ZMod 2 × ZMod 2)) := heq_prod
        _ = Module.finrank (ZMod 2) (LinearMap.range projY) + 2 := by
            rw [finrank_top, Module.finrank_prod, Module.finrank_self]
        _ ≤ 3 := by omega
    rw [hWdim] at hrt
    omega
  have hker_pos : 0 < Module.finrank (ZMod 2) (LinearMap.ker projYLast) := by omega
  obtain ⟨⟨aW, ha_ker⟩, ha_ne⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hker_pos
  have ha_y : projY aW = 0 := congrArg Prod.fst ha_ker
  have ha_last : projLast aW = 0 := congrArg Prod.snd ha_ker
  have ha1_ne : (splitAll aW.1).1.1 ≠ 0 := by
    intro h0
    apply ha_ne
    ext1; ext1
    apply splitAll.injective
    change splitAll aW.1 = splitAll 0
    rw [map_zero]
    exact Prod.ext (Prod.ext h0 ha_y) ha_last
  have haW_eq : aW.1 =
      (splitLastTwo (2 * m)).symm (equalBlockEquiv m ((splitAll aW.1).1.1, 0), 0, 0) := by
    have h1 := hw_repr aW
    rw [ha_y, ha_last] at h1
    exact h1
  -- Step 3: For every v ∈ W, projY v = 0.
  have hprojY_all_zero : ∀ v : W, projY v = 0 := by
    intro v
    by_contra hv2
    have hderiv_zero : ∀ y : Fin m → ZMod 2,
        firstDeriv (projY v) (fun z ↦ dotProduct (splitAll aW.1).1.1 (π₁ z + π₂ z)) y = 0 := by
      intro y
      have h0 :
          secondDeriv aW.1 v.1 f
            ((splitLastTwo (2 * m)).symm (equalBlockEquiv m (0, y), 0, 1)) +
          secondDeriv aW.1 v.1 f
            ((splitLastTwo (2 * m)).symm (equalBlockEquiv m (0, y), 0, 0)) = 0 := by
        rw [hWM aW.1 aW.2 v.1 v.2, hWM aW.1 aW.2 v.1 v.2, add_zero]
      rw [haW_eq, hw_repr v, diff_y2_secondDeriv_a100_concat4_mm] at h0
      simpa only [firstDeriv_apply, Pi.add_apply, dotProduct_add] using h0
    have hCD : IsConstDerivDir (fun z ↦ dotProduct (splitAll aW.1).1.1 (π₁ z + π₂ z))
        (projY v) :=
      isConstDerivDir_iff.mpr ⟨0, hderiv_zero⟩
    exact hasNoNonzeroLinearStructures_iff.mp (hNoLS_12 (splitAll aW.1).1.1 ha1_ne)
      (projY v) hv2 hCD
  -- Step 4: Analyze range projLast (dimension 1 or 2).
  let projX : W →ₗ[ZMod 2] (Fin m → ZMod 2) :=
    (LinearMap.fst (ZMod 2) (Fin m → ZMod 2) (Fin m → ZMod 2)).comp
      ((LinearMap.fst (ZMod 2) _ _).comp (splitAll.toLinearMap.comp W.subtype))
  have hkerLast_le : Module.finrank (ZMod 2) (LinearMap.ker projLast) ≤ m := by
    have hinj : Function.Injective (projX.domRestrict (LinearMap.ker projLast)) := by
      intro p₁ p₂ hp
      ext1; ext1
      apply splitAll.injective
      exact Prod.ext (Prod.ext hp ((hprojY_all_zero p₁.1).trans (hprojY_all_zero p₂.1).symm))
        (p₁.2.trans p₂.2.symm)
    calc Module.finrank (ZMod 2) (LinearMap.ker projLast)
        ≤ Module.finrank (ZMod 2) (Fin m → ZMod 2) :=
          LinearMap.finrank_le_finrank_of_injective hinj
      _ = m := Module.finrank_fin_fun (ZMod 2)
  have hrangeLast_pos : 1 ≤ Module.finrank (ZMod 2) (LinearMap.range projLast) := by
    have hrt := LinearMap.finrank_range_add_finrank_ker projLast
    omega
  have hrangeLast_le2 : Module.finrank (ZMod 2) (LinearMap.range projLast) ≤ 2 := by
    calc Module.finrank (ZMod 2) (LinearMap.range projLast)
        ≤ Module.finrank (ZMod 2) (ZMod 2 × ZMod 2) := Submodule.finrank_le _
      _ = 2 := by rw [Module.finrank_prod, Module.finrank_self]
  by_cases hdim2 : Module.finrank (ZMod 2) (LinearMap.range projLast) = 2
  · have hsurj : Function.Surjective projLast := by
      rw [← LinearMap.range_eq_top]
      apply Submodule.eq_top_of_finrank_eq
      rw [hdim2, Module.finrank_prod, Module.finrank_self]
    obtain ⟨v, hv⟩ := hsurj (0, 1)
    have hv_eq : v.1 =
        (splitLastTwo (2 * m)).symm (equalBlockEquiv m ((splitAll v.1).1.1, 0), 0, 1) := by
      have h1 := hw_repr v
      rw [hprojY_all_zero v, hv] at h1
      exact h1
    have hcomp_zero : ∀ y : Fin m → ZMod 2, dotProduct (splitAll aW.1).1.1 (π₁ y + π₂ y) = 0 := by
      intro y
      have h0 := hWM aW.1 aW.2 v.1 v.2
        ((splitLastTwo (2 * m)).symm (equalBlockEquiv m (0, y), 0, 0))
      rw [haW_eq, hv_eq, secondDeriv_a100_v10_concat4_mm] at h0
      simpa using h0
    have hCD : IsConstDerivDir (fun z ↦ dotProduct (splitAll aW.1).1.1 (π₁ z + π₂ z))
        (Pi.single ⟨0, by omega⟩ 1) :=
      isConstDerivDir_iff.mpr ⟨0, fun y ↦ by rw [firstDeriv_apply, hcomp_zero, hcomp_zero,
        add_zero]⟩
    have hne : (Pi.single ⟨0, by omega⟩ 1 : Fin m → ZMod 2) ≠ 0 := by
      intro h0
      have := congrFun h0 ⟨0, by omega⟩
      simp at this
    exact hasNoNonzeroLinearStructures_iff.mp (hNoLS_12 (splitAll aW.1).1.1 ha1_ne) _ hne hCD
  · have hdim1 : Module.finrank (ZMod 2) (LinearMap.range projLast) = 1 := by omega
    have hker_eq_m : Module.finrank (ZMod 2) (LinearMap.ker projLast) = m := by
      have hrt := LinearMap.finrank_range_add_finrank_ker projLast
      omega
    have hprojX_surj : ∀ a₁ : Fin m → ZMod 2,
        (splitLastTwo (2 * m)).symm (equalBlockEquiv m (a₁, 0), 0, 0) ∈ W := by
      have hinj : Function.Injective (projX.domRestrict (LinearMap.ker projLast)) := by
        intro p₁ p₂ hp
        ext1; ext1
        apply splitAll.injective
        exact Prod.ext (Prod.ext hp ((hprojY_all_zero p₁.1).trans (hprojY_all_zero p₂.1).symm))
          (p₁.2.trans p₂.2.symm)
      have hfin : Module.finrank (ZMod 2) (LinearMap.ker projLast) =
          Module.finrank (ZMod 2) (Fin m → ZMod 2) := by
        rw [hker_eq_m, Module.finrank_fin_fun]
      have hsurj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mp hinj
      intro a₁
      obtain ⟨⟨w, hwker⟩, hwx⟩ := hsurj a₁
      have hw_eq : w.1 = (splitLastTwo (2 * m)).symm (equalBlockEquiv m (a₁, 0), 0, 0) := by
        have h1 := hw_repr w
        rw [hprojY_all_zero w, hwker] at h1
        have h2 : (splitAll w.1).1.1 = a₁ := hwx
        rw [h2] at h1
        exact h1
      exact hw_eq ▸ w.2
    obtain ⟨⟨c, ⟨v, hv⟩⟩, hc_ne⟩ := Module.finrank_pos_iff_exists_ne_zero.mp (by omega :
      0 < Module.finrank (ZMod 2) (LinearMap.range projLast))
    have hc_ne0 : c ≠ 0 := fun h0 ↦ hc_ne (Subtype.ext h0)
    have hv_eq : v.1 =
        (splitLastTwo (2 * m)).symm
          (equalBlockEquiv m ((splitAll v.1).1.1, 0), c.1, c.2) := by
      have h1 := hw_repr v
      rw [hprojY_all_zero v, hv] at h1
      exact h1
    have hvec_zero : ∀ y : Fin m → ZMod 2, c.1 • (π₁ y + π₃ y) + c.2 • (π₁ y + π₂ y) = 0 := by
      intro y
      ext i
      have hmem := hprojX_surj (Pi.single i 1)
      have h0 :=
        hWM _ hmem v.1 v.2 ((splitLastTwo (2 * m)).symm (equalBlockEquiv m (0, y), 0, 0))
      rw [hv_eq, secondDeriv_a100_v10_concat4_mm] at h0
      simpa [dotProduct, Pi.single_apply] using h0
    have hc1 : c.1 = 0 ∨ c.1 = 1 := (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) c.1
    have hc2 : c.2 = 0 ∨ c.2 = 1 := (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) c.2
    rcases hc1 with hc10 | hc11 <;> rcases hc2 with hc20 | hc21
    · exact hc_ne0 (Prod.ext hc10 hc20)
    · have h12_zero : ∀ y, π₁ y + π₂ y = 0 := fun y ↦ by
        have h := hvec_zero y
        rw [hc10, hc21, zero_smul, zero_add, one_smul] at h
        exact h
      have hne_c : (Pi.single ⟨0, by omega⟩ 1 : Fin m → ZMod 2) ≠ 0 := fun h0 ↦ by
        have := congrFun h0 ⟨0, by omega⟩; simp at this
      have hCD : IsConstDerivDir
          (fun z ↦ dotProduct (Pi.single ⟨0, by omega⟩ 1) (π₁ z + π₂ z))
          (Pi.single ⟨0, by omega⟩ 1) :=
        isConstDerivDir_iff.mpr
          ⟨0, fun y ↦ by rw [firstDeriv_apply, h12_zero, h12_zero, dotProduct_zero, add_zero]⟩
      exact hasNoNonzeroLinearStructures_iff.mp (hNoLS_12 _ hne_c) _ hne_c hCD
    · apply h13
      ext y i
      have h := hvec_zero y
      rw [hc11, hc20, one_smul, zero_smul, add_zero] at h
      exact congrFun (zmod2_add_eq_zero_iff.mp h) i
    · apply h23
      ext y i
      have h := hvec_zero y
      rw [hc11, hc21, one_smul, one_smul] at h
      have h23y : π₂ y + π₃ y = 0 := by
        have h1 : (π₁ y + π₃ y) + (π₁ y + π₂ y) = (π₁ y + π₁ y) + (π₂ y + π₃ y) := by abel
        rw [h1, zmod2_add_self, zero_add] at h
        exact h
      exact congrFun (zmod2_add_eq_zero_iff.mp h23y) i

/-- Finite-field trace version of the repaired sufficient condition for bent 4-concatenations
outside $\mathcal{M}^{\#}$: over a finite field $F$ with $\mathbb{F}_2$-basis $B$ of length
$m \ge 3$, if permutations $\pi_1, \pi_2, \pi_3$ of $F$ satisfy $(\mathcal{A}_m)$,
$\pi_1 \ne \pi_3$, $\pi_2 \ne \pi_3$, and $\pi_1 + \pi_2$ satisfies $(P_1)$ and has no component
linear structures, then for any $h_1, h_2, h_3, s : F \to \mathbb{F}_2$ satisfying the dual bent
condition, $f = f_1 \mathbin{\|} f_2 \mathbin{\|} f_3 \mathbin{\|} f_4 \in \mathcal{B}_{2m+2}$ is
bent and outside $\mathcal{M}^{\#}$. -/
theorem not_mem_mmCompletedClass_concat4_maioranaMcFarlandField {m : ℕ} (hm : 3 ≤ m) {F : Type*}
    [Field F] [Algebra (ZMod 2) F] (B : Module.Basis (Fin m) (ZMod 2) F)
    {π₁ π₂ π₃ : Equiv.Perm F} (hAm : HasAmProperty π₁ π₂ π₃)
    (h13 : (π₁ : F → F) ≠ π₃) (h23 : (π₂ : F → F) ≠ π₃)
    (hP1_12 : HasPropertyP1 (fun y : F ↦ π₁ y + π₂ y))
    (hNoLS_12 : HasNoComponentLinearStructureField (fun y : F ↦ π₁ y + π₂ y))
    (h₁ h₂ h₃ s : F → ZMod 2)
    (hcond : ∀ x : F,
      h₁ (π₁.symm x) + h₂ (π₂.symm x) + h₃ (π₃.symm x) +
        (h₁ + h₂ + h₃ + s) (hAm.pi4.symm x) = 1) :
    let f₁ := maioranaMcFarlandField B π₁ h₁
    let f₂ := maioranaMcFarlandField B π₂ h₂
    let f₃ := maioranaMcFarlandField B π₃ h₃
    let f₄ : (Fin (2 * m) → ZMod 2) → ZMod 2 :=
      fun z ↦ f₁ z + f₂ z + f₃ z + s (B.equivFun.symm ((equalBlockEquiv m).symm z).2)
    IsBentZMod2 (n := 2 * (m + 1)) (concat4 f₁ f₂ f₃ f₄) ∧
      concat4 f₁ f₂ f₃ f₄ ∉ mmCompletedClass (m + 1) := by
  dsimp only
  have : Finite F := B.equivFun.toEquiv.finite_iff.mpr inferInstance
  let _ : Fintype F := Fintype.ofFinite F
  have hAm' := hAm.toVecPerm B
  have h13' : (fieldPermToVecPerm B π₁ : (Fin m → ZMod 2) → (Fin m → ZMod 2)) ≠
      fieldPermToVecPerm B π₃ := by
    intro h; apply h13; ext y
    have hy := congrFun h (B.equivFun y)
    simp only [fieldPermToVecPerm_apply, LinearEquiv.symm_apply_apply] at hy
    exact (traceDualLinearEquiv B).injective hy
  have h23' : (fieldPermToVecPerm B π₂ : (Fin m → ZMod 2) → (Fin m → ZMod 2)) ≠
      fieldPermToVecPerm B π₃ := by
    intro h; apply h23; ext y
    have hy := congrFun h (B.equivFun y)
    simp only [fieldPermToVecPerm_apply, LinearEquiv.symm_apply_apply] at hy
    exact (traceDualLinearEquiv B).injective hy
  have hP1' : HasPropertyP1 (fun y ↦ fieldPermToVecPerm B π₁ y + fieldPermToVecPerm B π₂ y) := by
    intro v w hv hw hvw
    have hv' : B.equivFun.symm v ≠ 0 := fun h0 ↦ hv (by
      have := congrArg B.equivFun h0
      rwa [LinearEquiv.apply_symm_apply, map_zero] at this)
    have hw' : B.equivFun.symm w ≠ 0 := fun h0 ↦ hw (by
      have := congrArg B.equivFun h0
      rwa [LinearEquiv.apply_symm_apply, map_zero] at this)
    have hvw' : B.equivFun.symm v ≠ B.equivFun.symm w :=
      fun h0 ↦ hvw (B.equivFun.symm.injective h0)
    obtain ⟨y, hy⟩ := hP1_12 (B.equivFun.symm v) (B.equivFun.symm w) hv' hw' hvw'
    refine ⟨B.equivFun y, fun h0 ↦ hy ?_⟩
    apply (traceDualLinearEquiv B).injective
    rw [map_zero]
    simp only [secondDeriv_apply, fieldPermToVecPerm_apply, ← map_add,
      LinearEquiv.symm_apply_apply] at h0
    have hadd1 :
        B.equivFun.symm (B.equivFun y + w + v) =
          y + B.equivFun.symm w + B.equivFun.symm v := by
      simp only [map_add, LinearEquiv.symm_apply_apply]
    have hadd2 : B.equivFun.symm (B.equivFun y + v) = y + B.equivFun.symm v := by
      simp only [map_add, LinearEquiv.symm_apply_apply]
    have hadd3 : B.equivFun.symm (B.equivFun y + w) = y + B.equivFun.symm w := by
      simp only [map_add, LinearEquiv.symm_apply_apply]
    rw [hadd1, hadd2, hadd3] at h0
    simpa only [secondDeriv_apply, map_add] using h0
  have hNoLS' : HasNoComponentLinearStructure
      (fun y ↦ fieldPermToVecPerm B π₁ y + fieldPermToVecPerm B π₂ y) := by
    intro c hc
    rw [hasNoNonzeroLinearStructures_iff]
    intro a ha hCD
    have hc' : B.equivFun.symm c ≠ 0 := fun h0 ↦ hc (by
      have := congrArg B.equivFun h0
      rwa [LinearEquiv.apply_symm_apply, map_zero] at this)
    have ha' : B.equivFun.symm a ≠ 0 := fun h0 ↦ ha (by
      have := congrArg B.equivFun h0
      rwa [LinearEquiv.apply_symm_apply, map_zero] at this)
    have hCD' : IsConstDerivDir
        (fun y : F ↦ Algebra.trace (ZMod 2) F (B.equivFun.symm c * (π₁ y + π₂ y)))
        (B.equivFun.symm a) := by
      rw [isConstDerivDir_iff] at hCD ⊢
      rcases hCD with ⟨d, hd⟩
      refine ⟨d, fun y ↦ ?_⟩
      have h1 := hd (B.equivFun y)
      rw [firstDeriv_apply] at h1 ⊢
      have heval : ∀ z : F,
          dotProduct c (fieldPermToVecPerm B π₁ (B.equivFun z) +
            fieldPermToVecPerm B π₂ (B.equivFun z)) =
          Algebra.trace (ZMod 2) F (B.equivFun.symm c * (π₁ z + π₂ z)) := fun z ↦ by
        rw [trace_mul_eq_dotProduct B, LinearEquiv.apply_symm_apply, map_add,
          fieldPermToVecPerm_apply, fieldPermToVecPerm_apply, LinearEquiv.symm_apply_apply]
      have ha_eq : B.equivFun y + a = B.equivFun (y + B.equivFun.symm a) := by
        rw [map_add, LinearEquiv.apply_symm_apply]
      dsimp only at h1
      rw [ha_eq, heval, heval] at h1
      exact h1
    exact hasNoNonzeroLinearStructures_iff.mp
      (hNoLS_12 (B.equivFun.symm c) hc') (B.equivFun.symm a) ha' hCD'
  have hpi4_symm : ∀ u : Fin m → ZMod 2,
      hAm'.pi4.symm u = B.equivFun (hAm.pi4.symm ((traceDualLinearEquiv B).symm u)) := by
    intro u
    have hpi4_eq : hAm'.pi4 = fieldPermToVecPerm B hAm.pi4 := by
      ext y i
      rw [hAm'.pi4_apply]
      simp only [Pi.add_apply, fieldPermToVecPerm_apply, hAm.pi4_apply, map_add]
    rw [hpi4_eq, fieldPermToVecPerm_symm_apply]
  have hres := not_mem_mmCompletedClass_concat4_equalMMForm hm hAm' h13' h23' hP1' hNoLS'
    (fun y ↦ h₁ (B.equivFun.symm y))
    (fun y ↦ h₂ (B.equivFun.symm y))
    (fun y ↦ h₃ (B.equivFun.symm y))
    (fun y ↦ s (B.equivFun.symm y))
    (fun u ↦ by
      rw [hpi4_symm]
      simp only [fieldPermToVecPerm_symm_apply, Pi.add_apply, LinearEquiv.symm_apply_apply]
      exact hcond ((traceDualLinearEquiv B).symm u))
  dsimp only at hres
  have hmField : ∀ (π : Equiv.Perm F) (h : F → ZMod 2),
      maioranaMcFarlandField B π h =
        equalMMForm (fieldPermToVecPerm B π) (fun y ↦ h (B.equivFun.symm y)) := by
    intro π h
    rw [maioranaMcFarlandField_eq_equalMMForm B π h]
    congr 1
    funext y
    exact (fieldPermToVecPerm_apply B π y).symm
  rw [hmField π₁ h₁, hmField π₂ h₂, hmField π₃ h₃]
  exact hres

/-- Zero-shift specialization ($s = 0$, $f_4 = f_1 + f_2 + f_3$) of the repaired sufficient
condition for bent 4-concatenations of Maiorana–McFarland functions outside $\mathcal{M}^{\#}$
(vector-space version). -/
theorem not_mem_mmCompletedClass_concat4_equalMMForm_zero_shift {m : ℕ} (hm : 3 ≤ m)
    {π₁ π₂ π₃ : Equiv.Perm (Fin m → ZMod 2)} (hAm : HasAmProperty π₁ π₂ π₃)
    (h13 : (π₁ : (Fin m → ZMod 2) → (Fin m → ZMod 2)) ≠ π₃)
    (h23 : (π₂ : (Fin m → ZMod 2) → (Fin m → ZMod 2)) ≠ π₃)
    (hP1_12 : HasPropertyP1 (fun y ↦ π₁ y + π₂ y))
    (hNoLS_12 : HasNoComponentLinearStructure (fun y ↦ π₁ y + π₂ y))
    (h₁ h₂ h₃ : (Fin m → ZMod 2) → ZMod 2)
    (hcond : ∀ u : Fin m → ZMod 2,
      h₁ (π₁.symm u) + h₂ (π₂.symm u) + h₃ (π₃.symm u) +
        (h₁ + h₂ + h₃) (hAm.pi4.symm u) = 1) :
    let f₁ := equalMMForm π₁ h₁
    let f₂ := equalMMForm π₂ h₂
    let f₃ := equalMMForm π₃ h₃
    let f₄ := f₁ + f₂ + f₃
    IsBentZMod2 (n := 2 * (m + 1)) (concat4 f₁ f₂ f₃ f₄) ∧
      concat4 f₁ f₂ f₃ f₄ ∉ mmCompletedClass (m + 1) := by
  dsimp only
  have hres := not_mem_mmCompletedClass_concat4_equalMMForm hm hAm h13 h23 hP1_12 hNoLS_12
    h₁ h₂ h₃ 0 (fun u ↦ by simpa using hcond u)
  dsimp only at hres
  have hf4 : (fun z ↦ equalMMForm π₁ h₁ z + equalMMForm π₂ h₂ z +
      equalMMForm π₃ h₃ z + (0 : (Fin m → ZMod 2) → ZMod 2) ((equalBlockEquiv m).symm z).2) =
      equalMMForm π₁ h₁ + equalMMForm π₂ h₂ + equalMMForm π₃ h₃ := by
    ext z; simp
  rwa [hf4] at hres

/-- Zero-shift specialization ($s = 0$, $f_4 = f_1 + f_2 + f_3$) of the repaired sufficient
condition for bent 4-concatenations of Maiorana–McFarland functions outside $\mathcal{M}^{\#}$
over a finite field $F$. -/
theorem not_mem_mmCompletedClass_concat4_maioranaMcFarlandField_zero_shift {m : ℕ} (hm : 3 ≤ m)
    {F : Type*} [Field F] [Algebra (ZMod 2) F] (B : Module.Basis (Fin m) (ZMod 2) F)
    {π₁ π₂ π₃ : Equiv.Perm F} (hAm : HasAmProperty π₁ π₂ π₃)
    (h13 : (π₁ : F → F) ≠ π₃) (h23 : (π₂ : F → F) ≠ π₃)
    (hP1_12 : HasPropertyP1 (fun y : F ↦ π₁ y + π₂ y))
    (hNoLS_12 : HasNoComponentLinearStructureField (fun y : F ↦ π₁ y + π₂ y))
    (h₁ h₂ h₃ : F → ZMod 2)
    (hcond : ∀ x : F,
      h₁ (π₁.symm x) + h₂ (π₂.symm x) + h₃ (π₃.symm x) +
        (h₁ + h₂ + h₃) (hAm.pi4.symm x) = 1) :
    let f₁ := maioranaMcFarlandField B π₁ h₁
    let f₂ := maioranaMcFarlandField B π₂ h₂
    let f₃ := maioranaMcFarlandField B π₃ h₃
    let f₄ := f₁ + f₂ + f₃
    IsBentZMod2 (n := 2 * (m + 1)) (concat4 f₁ f₂ f₃ f₄) ∧
      concat4 f₁ f₂ f₃ f₄ ∉ mmCompletedClass (m + 1) := by
  dsimp only
  have hres := not_mem_mmCompletedClass_concat4_maioranaMcFarlandField hm B hAm h13 h23 hP1_12
    hNoLS_12 h₁ h₂ h₃ 0 (fun x ↦ by simpa using hcond x)
  dsimp only at hres
  have hf4 : (fun z ↦ maioranaMcFarlandField B π₁ h₁ z + maioranaMcFarlandField B π₂ h₂ z +
      maioranaMcFarlandField B π₃ h₃ z +
      (0 : F → ZMod 2) (B.equivFun.symm ((equalBlockEquiv m).symm z).2)) =
      maioranaMcFarlandField B π₁ h₁ + maioranaMcFarlandField B π₂ h₂ +
        maioranaMcFarlandField B π₃ h₃ := by
    ext z; simp
  rwa [hf4] at hres

end OutsideMMTheorem

end Papers.arxiv_2310_10162
