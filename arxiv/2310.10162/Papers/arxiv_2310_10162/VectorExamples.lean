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

import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Vector-Space Examples: Example 1 and Remarks 1 and 2

Explicit binary vector-space constructions and counterexamples from Section 2 of Polujan,
Pasalic, Kudin, and Zhang, *Bent functions satisfying the dual bent condition and permutations
with the $(\mathcal{A}_m)$ property* (`arXiv:2310.10162v1`), inside
`namespace Papers.«arxiv-2310.10162»` under standard Lean axioms:

- **Example 1**: `ex23Pi1`–`ex23Pi4`, `ex23H1`–`ex23H4`, `ex23S`, `ex23S_ne_zero`,
  `example23_hasAm_and_bent`.
- **Remark 1 and $\notin \mathcal{M}^{\#}$**: `remark25_unique_canonical_mSubspace`,
  `remark25Matrix`, `remark25Subspace`, `remark25_matrices_common_isMSubspace`,
  `remark25_theorem14_cond3_counterexample`, `example23_not_mem_mmCompletedClass`.
- **Remark 2**: `ex23IterPi`, `ex23IterH`, `example23_iterPiecewise_family`.

Example 4 (homogeneous cubic bent 4-concatenation in $\mathcal{B}_{10}$) is formalized in
`Papers.«arxiv-2310.10162».HomogeneousCubicExample`.

## Source correspondence

`final_v3_dual-bent_CCDS-BFA_submission.tex` (`arXiv:2310.10162v1`),
Section 2.2 (Example 1, Remarks 1 & 2; see `README.md`
`## Formalization Notes` regarding Remark 1's claim about Theorem 1.2 Condition 3 at
`remark25_theorem14_cond3_counterexample`, while
$f_1 \mathbin{\|} f_2 \mathbin{\|} f_3 \mathbin{\|} f_4 \notin \mathcal{M}^{\#}$ still holds via
`example23_not_mem_mmCompletedClass`).
-/

public section

namespace Papers.arxiv_2310_10162

open BooleanFunction
open scoped BigOperators

/-! ### 1. Example 1: $(\mathcal{A}_4)$ Permutations and Shifted Dual Bent Condition -/

section Example23

/-- Permutation $\pi_1$ of $\mathbb{F}_2^4$ defined by four quadratic coordinate functions. -/
@[expose] def ex23Pi1Fun (y : Fin 4 → ZMod 2) : Fin 4 → ZMod 2 :=
  ![y 0 + y 1 + y 0 * y 3 + y 1 * y 3 + y 2 * y 3,
    y 0 + y 0 * y 1 + y 2 + y 1 * y 2 + y 1 * y 3,
    y 0 * y 1 + y 2 + y 0 * y 2 + y 1 * y 3 + y 2 * y 3,
    y 0 + y 2 + y 0 * y 2 + y 1 * y 2 + y 3 + y 0 * y 3 + y 1 * y 3]

/-- Permutation $\pi_2 = \pi_1 + L_2$ of $\mathbb{F}_2^4$ via an affine shift of `ex23Pi1Fun`. -/
@[expose] def ex23Pi2Fun (y : Fin 4 → ZMod 2) : Fin 4 → ZMod 2 :=
  ex23Pi1Fun y + ![y 1 + y 2 + y 3, 1 + y 1 + y 2 + y 3, y 0 + y 2, y 0 + y 2]

/-- Permutation $\pi_3 = \pi_1 + L_3$ of $\mathbb{F}_2^4$ via an affine shift of `ex23Pi1Fun`. -/
@[expose] def ex23Pi3Fun (y : Fin 4 → ZMod 2) : Fin 4 → ZMod 2 :=
  ex23Pi1Fun y + ![y 0 + y 3, y 0 + y 1, 1 + y 0 + y 1, 1 + y 0 + y 3]

/-- Sum permutation $\pi_4 = \pi_1 + \pi_2 + \pi_3$ on $\mathbb{F}_2^4$. -/
@[expose] def ex23Pi4Fun (y : Fin 4 → ZMod 2) : Fin 4 → ZMod 2 :=
  ex23Pi1Fun y + ex23Pi2Fun y + ex23Pi3Fun y

private def vec4Table
    (v₀ v₁ v₂ v₃ v₄ v₅ v₆ v₇ v₈ v₉ v₁₀ v₁₁ v₁₂ v₁₃ v₁₄ v₁₅ : Fin 4 → ZMod 2)
    (y : Fin 4 → ZMod 2) : Fin 4 → ZMod 2 :=
  if y 0 = 0 then
    if y 1 = 0 then
      if y 2 = 0 then (if y 3 = 0 then v₀ else v₁) else (if y 3 = 0 then v₂ else v₃)
    else
      if y 2 = 0 then (if y 3 = 0 then v₄ else v₅) else (if y 3 = 0 then v₆ else v₇)
  else
    if y 1 = 0 then
      if y 2 = 0 then (if y 3 = 0 then v₈ else v₉) else (if y 3 = 0 then v₁₀ else v₁₁)
    else
      if y 2 = 0 then (if y 3 = 0 then v₁₂ else v₁₃) else (if y 3 = 0 then v₁₄ else v₁₅)

private def ex23Pi1InvFun : (Fin 4 → ZMod 2) → (Fin 4 → ZMod 2) :=
  vec4Table ![0,0,0,0] ![0,0,0,1] ![1,1,1,0] ![1,1,0,0] ![1,1,0,1] ![1,0,0,1]
    ![0,1,0,1] ![0,0,1,0] ![0,1,0,0] ![1,0,1,0] ![0,1,1,0] ![1,0,1,1]
    ![0,0,1,1] ![1,0,0,0] ![0,1,1,1] ![1,1,1,1]

private def ex23Pi2InvFun : (Fin 4 → ZMod 2) → (Fin 4 → ZMod 2) :=
  vec4Table ![0,1,0,0] ![1,0,1,0] ![0,1,0,1] ![1,1,0,1] ![0,0,0,0] ![0,1,1,1]
    ![1,1,1,0] ![1,1,1,1] ![1,1,0,0] ![0,0,0,1] ![1,0,0,0] ![0,0,1,1]
    ![0,0,1,0] ![0,1,1,0] ![1,0,0,1] ![1,0,1,1]

private def ex23Pi3InvFun : (Fin 4 → ZMod 2) → (Fin 4 → ZMod 2) :=
  vec4Table ![1,0,0,1] ![1,0,0,0] ![0,1,1,1] ![0,0,0,0] ![0,0,1,0] ![1,0,1,0]
    ![0,0,1,1] ![1,1,0,1] ![1,1,1,0] ![1,1,0,0] ![0,1,0,1] ![0,0,0,1]
    ![1,1,1,1] ![0,1,0,0] ![1,0,1,1] ![0,1,1,0]

private def ex23Pi4InvFun : (Fin 4 → ZMod 2) → (Fin 4 → ZMod 2) :=
  vec4Table ![1,1,0,1] ![0,0,1,1] ![1,1,0,0] ![0,0,0,1] ![1,1,1,1] ![0,1,0,0]
    ![1,0,0,0] ![0,0,0,0] ![0,1,1,0] ![0,1,1,1] ![1,0,1,1] ![1,0,0,1]
    ![1,1,1,0] ![1,0,1,0] ![0,1,0,1] ![0,0,1,0]

/-- Cubic Boolean function $h_1(y) = y_1 y_3 y_4$ on $\mathbb{F}_2^4$. -/
@[expose] def ex23H1 (y : Fin 4 → ZMod 2) : ZMod 2 := y 0 * y 2 * y 3

/-- Cubic Boolean function $h_2$ on $\mathbb{F}_2^4$. -/
@[expose] def ex23H2 (y : Fin 4 → ZMod 2) : ZMod 2 :=
  y 1 * y 2 + y 0 * y 3 + y 1 * y 3 + y 2 * y 3 + y 0 * y 2 * y 3

/-- Cubic Boolean function $h_3$ on $\mathbb{F}_2^4$. -/
@[expose] def ex23H3 (y : Fin 4 → ZMod 2) : ZMod 2 :=
  y 0 * y 2 + y 1 * y 2 + y 2 * y 3 + y 0 * y 2 * y 3

/-- Nonzero linear shift $s(y) = y_1 + y_2 + y_4$ on $\mathbb{F}_2^4$. -/
@[expose] def ex23S (y : Fin 4 → ZMod 2) : ZMod 2 := y 0 + y 1 + y 3

/-- Shifted Boolean function $h_4 = h_1 + h_2 + h_3 + s$ on $\mathbb{F}_2^4$. -/
@[expose] def ex23H4 (y : Fin 4 → ZMod 2) : ZMod 2 := ex23H1 y + ex23H2 y + ex23H3 y + ex23S y

/-- Permutation $\pi_1$ on $\mathbb{F}_2^4$ packaged as `Equiv.Perm (Fin 4 → ZMod 2)`. -/
def ex23Pi1 : Equiv.Perm (Fin 4 → ZMod 2) where
  toFun := ex23Pi1Fun
  invFun := ex23Pi1InvFun
  left_inv := by decide
  right_inv := by decide

/-- Permutation $\pi_2$ on $\mathbb{F}_2^4$ packaged as `Equiv.Perm (Fin 4 → ZMod 2)`. -/
def ex23Pi2 : Equiv.Perm (Fin 4 → ZMod 2) where
  toFun := ex23Pi2Fun
  invFun := ex23Pi2InvFun
  left_inv := by decide
  right_inv := by decide

/-- Permutation $\pi_3$ on $\mathbb{F}_2^4$ packaged as `Equiv.Perm (Fin 4 → ZMod 2)`. -/
def ex23Pi3 : Equiv.Perm (Fin 4 → ZMod 2) where
  toFun := ex23Pi3Fun
  invFun := ex23Pi3InvFun
  left_inv := by decide
  right_inv := by decide

/-- Permutation $\pi_4$ on $\mathbb{F}_2^4$ packaged as `Equiv.Perm (Fin 4 → ZMod 2)`. -/
def ex23Pi4 : Equiv.Perm (Fin 4 → ZMod 2) where
  toFun := ex23Pi4Fun
  invFun := ex23Pi4InvFun
  left_inv := by decide
  right_inv := by decide

/-- Underlying function of `ex23Pi1`. -/
lemma ex23Pi1_coe : (⇑ex23Pi1 : (Fin 4 → ZMod 2) → (Fin 4 → ZMod 2)) = ex23Pi1Fun := by rfl

/-- Underlying function of `ex23Pi2`. -/
lemma ex23Pi2_coe : (⇑ex23Pi2 : (Fin 4 → ZMod 2) → (Fin 4 → ZMod 2)) = ex23Pi2Fun := by rfl

/-- Underlying function of `ex23Pi3`. -/
lemma ex23Pi3_coe : (⇑ex23Pi3 : (Fin 4 → ZMod 2) → (Fin 4 → ZMod 2)) = ex23Pi3Fun := by rfl

/-- Underlying function of `ex23Pi4`. -/
lemma ex23Pi4_coe : (⇑ex23Pi4 : (Fin 4 → ZMod 2) → (Fin 4 → ZMod 2)) = ex23Pi4Fun := by rfl

/-- Pointwise sum relation $\pi_4 = \pi_1 + \pi_2 + \pi_3$ for `ex23Pi4`. -/
lemma ex23Pi4_apply (y : Fin 4 → ZMod 2) :
    ex23Pi4 y = ex23Pi1 y + ex23Pi2 y + ex23Pi3 y := by rfl

/-- The shift $s(y) = y_1 + y_2 + y_4$ of Example 1 is nonzero. -/
lemma ex23S_ne_zero : ex23S ≠ 0 := fun h ↦ by
  have h1 : ex23S ![1, 0, 0, 0] = 0 := congrFun h ![1, 0, 0, 0]
  revert h1; decide

private lemma ex23_inv_and_dual_dec :
    ∀ y : Fin 4 → ZMod 2,
      ex23Pi4Fun (ex23Pi1InvFun y + ex23Pi2InvFun y + ex23Pi3InvFun y) = y ∧
      ex23H1 (ex23Pi1InvFun y) + ex23H2 (ex23Pi2InvFun y) +
        ex23H3 (ex23Pi3InvFun y) +
        ex23H4 (ex23Pi1InvFun y + ex23Pi2InvFun y + ex23Pi3InvFun y) = 1 := by decide

/-- Example 1: `ex23Pi1`–`ex23Pi4` satisfy $(\mathcal{A}_4)$, `ex23H1`–`ex23H4` satisfy
$\sum_{i=1}^4 h_i(\pi_i^{-1}(y)) = 1$, and $f_1 \mathbin{\|} f_2 \mathbin{\|} f_3 \mathbin{\|} f_4$
is a bent 10-variable function. -/
theorem example23_hasAm_and_bent :
    HasAmProperty ex23Pi1 ex23Pi2 ex23Pi3 ∧
      (∀ y : Fin 4 → ZMod 2,
        ex23H1 (ex23Pi1.symm y) + ex23H2 (ex23Pi2.symm y) +
          ex23H3 (ex23Pi3.symm y) + ex23H4 (ex23Pi4.symm y) = 1) ∧
      IsBentZMod2 (n := 2 * 5)
        (concat4 (equalMMForm ex23Pi1 ex23H1) (equalMMForm ex23Pi2 ex23H2)
          (equalMMForm ex23Pi3 ex23H3) (equalMMForm ex23Pi4 ex23H4)) := by
  have hpt : ∀ y : Fin 4 → ZMod 2,
      ex23Pi4.symm y = ex23Pi1.symm y + ex23Pi2.symm y + ex23Pi3.symm y ∧
      ex23H1 (ex23Pi1.symm y) + ex23H2 (ex23Pi2.symm y) +
        ex23H3 (ex23Pi3.symm y) + ex23H4 (ex23Pi4.symm y) = 1 := fun y ↦ by
    rcases ex23_inv_and_dual_dec y with ⟨h4, hsum⟩
    have h4' : ex23Pi4.symm y = ex23Pi1.symm y + ex23Pi2.symm y + ex23Pi3.symm y :=
      (Equiv.symm_apply_eq ex23Pi4).mpr h4.symm
    refine ⟨h4', ?_⟩
    rw [h4']
    exact hsum
  have hAm : HasAmProperty ex23Pi1 ex23Pi2 ex23Pi3 := ⟨ex23Pi4, fun _ ↦ rfl, fun y ↦ (hpt y).1⟩
  have hdual : ∀ y, ex23H1 (ex23Pi1.symm y) + ex23H2 (ex23Pi2.symm y) +
      ex23H3 (ex23Pi3.symm y) + ex23H4 (ex23Pi4.symm y) = 1 := fun y ↦ (hpt y).2
  refine ⟨hAm, hdual, ?_⟩
  have hpi4_eq : hAm.pi4 = ex23Pi4 := Equiv.ext fun y ↦ hAm.pi4_apply y
  have hres := isBentZMod2_concat4_equalMMForm_of_sum_eq_one hAm ex23H1 ex23H2 ex23H3 ex23S
    (fun y ↦ by rw [hpi4_eq]; exact hdual y)
  dsimp only at hres
  have hf4_eq :
      (fun z ↦ equalMMForm ex23Pi1 ex23H1 z + equalMMForm ex23Pi2 ex23H2 z +
          equalMMForm ex23Pi3 ex23H3 z + ex23S ((equalBlockEquiv 4).symm z).2) =
        equalMMForm ex23Pi4 ex23H4 := by
    ext z
    obtain ⟨⟨x, y⟩, rfl⟩ := (equalBlockEquiv 4).surjective z
    simp only [equalMMForm_equalBlockEquiv, LinearEquiv.symm_apply_apply, ex23H4]
    have hpi : ex23Pi4 y = ex23Pi1 y + ex23Pi2 y + ex23Pi3 y := rfl
    rw [hpi, dotProduct_add, dotProduct_add]; ring
  rw [← hf4_eq]; exact hres.2.2

end Example23

/-! ### 2. Remark 1 and Non-Membership in $\mathcal{M}^{\#}$ for Example 1 -/

section Remark25AndOutsideMM

private def mmFst (U : Submodule (ZMod 2) (Fin 8 → ZMod 2)) :
    U →ₗ[ZMod 2] (Fin 4 → ZMod 2) :=
  (LinearMap.fst (ZMod 2) _ _).comp ((equalBlockEquiv 4).symm.toLinearMap.comp U.subtype)

private def mmSnd (U : Submodule (ZMod 2) (Fin 8 → ZMod 2)) :
    U →ₗ[ZMod 2] (Fin 4 → ZMod 2) :=
  (LinearMap.snd (ZMod 2) _ _).comp ((equalBlockEquiv 4).symm.toLinearMap.comp U.subtype)

private def catFst (W : Submodule (ZMod 2) (Fin 10 → ZMod 2)) :
    W →ₗ[ZMod 2] (Fin 8 → ZMod 2) :=
  (LinearMap.fst (ZMod 2) _ _).comp ((splitLastTwo 8).toLinearMap.comp W.subtype)

private def catSnd (W : Submodule (ZMod 2) (Fin 10 → ZMod 2)) :
    W →ₗ[ZMod 2] ZMod 2 × ZMod 2 :=
  (LinearMap.snd (ZMod 2) _ _).comp ((splitLastTwo 8).toLinearMap.comp W.subtype)

private lemma mem_canonicalEqualMSubspace_iff {m : ℕ} (z : Fin (2 * m) → ZMod 2) :
    z ∈ canonicalEqualMSubspace m ↔ ((equalBlockEquiv m).symm z).2 = 0 := by
  conv_lhs => rw [← (equalBlockEquiv m).apply_symm_apply z]
  exact equalBlockEquiv_mem_canonicalEqualMSubspace_iff m _ _

private lemma secondDeriv_equalMMForm {m : ℕ}
    (π : (Fin m → ZMod 2) → (Fin m → ZMod 2)) (h : (Fin m → ZMod 2) → ZMod 2)
    (a₁ b₁ x a₂ b₂ y : Fin m → ZMod 2) :
    secondDeriv (equalBlockEquiv m (a₁, a₂)) (equalBlockEquiv m (b₁, b₂))
        (equalMMForm π h) (equalBlockEquiv m (x, y)) =
      dotProduct x (secondDeriv a₂ b₂ π y) + dotProduct a₁ (firstDeriv b₂ π (y + a₂)) +
        dotProduct b₁ (firstDeriv a₂ π (y + b₂)) + secondDeriv a₂ b₂ h y :=
  secondDeriv_evenMMForm (Nat.zero_le m) π h a₁ b₁ x a₂ b₂ y

private lemma secondDeriv_snd_eq_zero_of_isMSubspace_mm {m : ℕ}
    {π : (Fin m → ZMod 2) → (Fin m → ZMod 2)} {h : (Fin m → ZMod 2) → ZMod 2}
    {U : Submodule (ZMod 2) (Fin (2 * m) → ZMod 2)}
    (hUM : IsMSubspace (equalMMForm π h) U)
    {a b : Fin (2 * m) → ZMod 2} (ha : a ∈ U) (hb : b ∈ U) (y : Fin m → ZMod 2) :
    secondDeriv ((equalBlockEquiv m).symm a).2 ((equalBlockEquiv m).symm b).2 π y = 0 := by
  rw [isMSubspace_iff_apply] at hUM; ext i
  have hdiff := congrArg₂ (· + ·)
    (hUM a ha b hb (equalBlockEquiv m (Pi.single i 1, y)))
    (hUM a ha b hb (equalBlockEquiv m (0, y)))
  conv_lhs at hdiff =>
    rw [← (equalBlockEquiv m).apply_symm_apply a, ← (equalBlockEquiv m).apply_symm_apply b,
      secondDeriv_equalMMForm, secondDeriv_equalMMForm]
  simp only [zero_dotProduct, zero_add, add_zero] at hdiff
  have hs : ∀ p q r s : ZMod 2,
      (p + q + r + s) + (q + r + s) = p + (q + q) + (r + r) + (s + s) := fun _ _ _ _ ↦ by ring
  rw [hs] at hdiff; simpa [CharTwo.add_self_eq_zero, dotProduct, Pi.single_apply] using hdiff

private lemma mm_secondDeriv_zero_part {m : ℕ}
    {π : (Fin m → ZMod 2) → (Fin m → ZMod 2)} {h : (Fin m → ZMod 2) → ZMod 2}
    {U : Submodule (ZMod 2) (Fin (2 * m) → ZMod 2)}
    (hUM : IsMSubspace (equalMMForm π h) U)
    {a b : Fin (2 * m) → ZMod 2} (ha : a ∈ U) (hb : b ∈ U) (y : Fin m → ZMod 2) :
    dotProduct ((equalBlockEquiv m).symm a).1
        (firstDeriv ((equalBlockEquiv m).symm b).2 π (y + ((equalBlockEquiv m).symm a).2)) +
      dotProduct ((equalBlockEquiv m).symm b).1
        (firstDeriv ((equalBlockEquiv m).symm a).2 π (y + ((equalBlockEquiv m).symm b).2)) +
      secondDeriv ((equalBlockEquiv m).symm a).2 ((equalBlockEquiv m).symm b).2 h y = 0 := by
  rw [isMSubspace_iff_apply] at hUM; have h0 := hUM a ha b hb (equalBlockEquiv m (0, y))
  conv_lhs at h0 =>
    rw [← (equalBlockEquiv m).apply_symm_apply a, ← (equalBlockEquiv m).apply_symm_apply b,
      secondDeriv_equalMMForm]
  simpa only [zero_dotProduct, zero_add] using h0

private def ex23OddParity4 : Finset (Fin 4 → ZMod 2) :=
  {![0,0,0,1], ![0,0,1,0], ![0,1,0,0], ![0,1,1,1],
   ![1,0,0,0], ![1,0,1,1], ![1,1,0,1], ![1,1,1,0]}

private def ex23NzEvenParity4 : Finset (Fin 4 → ZMod 2) :=
  {![0,0,1,1], ![0,1,0,1], ![0,1,1,0], ![1,0,0,1], ![1,0,1,0], ![1,1,0,0], ![1,1,1,1]}

private lemma ex23_parity4_cases :
    ∀ u : Fin 4 → ZMod 2, u = 0 ∨ u ∈ ex23NzEvenParity4 ∨ u ∈ ex23OddParity4 := by decide

private lemma ex23_vsd_odd_ne_zero :
    ∀ a₂ ∈ ex23OddParity4, ∀ b₂ : Fin 4 → ZMod 2,
      b₂ ≠ 0 → a₂ ≠ b₂ → secondDeriv a₂ b₂ ex23Pi1Fun 0 ≠ 0 := by decide

private lemma ex23_vsd_even_obs :
    ∀ a₂ ∈ ex23NzEvenParity4, ∀ b₂ ∈ ex23NzEvenParity4, a₂ ≠ b₂ →
      ∃ d ∈ ({![0, 0, 1, 1], ![0, 1, 0, 1], ![1, 0, 0, 1]} : Finset (Fin 4 → ZMod 2)),
        firstDeriv b₂ ex23Pi1Fun a₂ + firstDeriv b₂ ex23Pi1Fun (d + a₂) = 0 ∧
        firstDeriv a₂ ex23Pi1Fun b₂ + firstDeriv a₂ ex23Pi1Fun (d + b₂) = 0 ∧
        secondDeriv a₂ b₂ ex23H1 0 + secondDeriv a₂ b₂ ex23H1 d ≠ 0 := by decide

private lemma ex23_two_point_obstruction_f1
    (a₂ b₂ : Fin 4 → ZMod 2) (ha : a₂ ≠ 0) (hb : b₂ ≠ 0) (hab : a₂ ≠ b₂)
    (hvsd : ∀ y : Fin 4 → ZMod 2, secondDeriv a₂ b₂ ex23Pi1Fun y = 0) :
    ∃ d : Fin 4 → ZMod 2,
      firstDeriv b₂ ex23Pi1Fun (0 + a₂) + firstDeriv b₂ ex23Pi1Fun (d + a₂) = 0 ∧
      firstDeriv a₂ ex23Pi1Fun (0 + b₂) + firstDeriv a₂ ex23Pi1Fun (d + b₂) = 0 ∧
      secondDeriv a₂ b₂ ex23H1 0 + secondDeriv a₂ b₂ ex23H1 d ≠ 0 := by
  rcases ex23_parity4_cases a₂ with rfl | haEven | haOdd
  · exact absurd rfl ha
  · rcases ex23_parity4_cases b₂ with rfl | hbEven | hbOdd
    · exact absurd rfl hb
    · obtain ⟨d, _, h1, h2, h3⟩ := ex23_vsd_even_obs a₂ haEven b₂ hbEven hab
      exact ⟨d, by simpa only [zero_add] using h1, by simpa only [zero_add] using h2, h3⟩
    · have hcomm := congrFun (secondDeriv_comm a₂ b₂ ex23Pi1Fun) 0
      rw [hvsd 0] at hcomm
      exact absurd hcomm.symm (ex23_vsd_odd_ne_zero b₂ hbOdd a₂ ha hab.symm)
  · exact absurd (hvsd 0) (ex23_vsd_odd_ne_zero a₂ haOdd b₂ hb hab)

private lemma ex23_finrank_range_proj2_le_one
    {U : Submodule (ZMod 2) (Fin 8 → ZMod 2)}
    (hUM : IsMSubspace (equalMMForm ex23Pi1 ex23H1) U) :
    Module.finrank (ZMod 2) (LinearMap.range (mmSnd U)) ≤ 1 := by
  by_contra! hgt
  let B := Module.finBasis (ZMod 2) (LinearMap.range (mmSnd U))
  let i₀ : Fin (Module.finrank (ZMod 2) (LinearMap.range (mmSnd U))) := ⟨0, by omega⟩
  let i₁ : Fin (Module.finrank (ZMod 2) (LinearMap.range (mmSnd U))) := ⟨1, by omega⟩
  obtain ⟨u₀, hu₀⟩ := (B i₀).2; obtain ⟨u₁, hu₁⟩ := (B i₁).2
  have hne0 : mmSnd U u₀ ≠ 0 := fun h0 ↦ B.ne_zero i₀ (Subtype.ext (hu₀.symm.trans h0))
  have hne1 : mmSnd U u₁ ≠ 0 := fun h0 ↦ B.ne_zero i₁ (Subtype.ext (hu₁.symm.trans h0))
  have hne01 : mmSnd U u₀ ≠ mmSnd U u₁ := fun h0 ↦ by
    have hi := congrArg Fin.val (B.injective (Subtype.ext (hu₀.symm.trans (h0.trans hu₁))))
    dsimp [i₀, i₁] at hi; omega
  obtain ⟨d, hd1, hd2, hd3⟩ := ex23_two_point_obstruction_f1 (mmSnd U u₀) (mmSnd U u₁)
    hne0 hne1 hne01 (secondDeriv_snd_eq_zero_of_isMSubspace_mm hUM u₀.2 u₁.2)
  have hsum := congrArg₂ (· + ·)
    (mm_secondDeriv_zero_part hUM u₀.2 u₁.2 0) (mm_secondDeriv_zero_part hUM u₀.2 u₁.2 d)
  rw [add_zero] at hsum
  have hre : ∀ (x₁ x₂ v₁ v₂ w₁ w₂ : Fin 4 → ZMod 2) (h₁ h₂ : ZMod 2),
      (dotProduct x₁ v₁ + dotProduct x₂ w₁ + h₁) + (dotProduct x₁ v₂ + dotProduct x₂ w₂ + h₂) =
        dotProduct x₁ (v₁ + v₂) + dotProduct x₂ (w₁ + w₂) + (h₁ + h₂) := fun _ _ _ _ _ _ _ _ ↦ by
    rw [dotProduct_add, dotProduct_add]; ring
  change (dotProduct ((equalBlockEquiv 4).symm u₀.1).1
        (firstDeriv (mmSnd U u₁) ex23Pi1Fun (0 + mmSnd U u₀)) +
      dotProduct ((equalBlockEquiv 4).symm u₁.1).1
        (firstDeriv (mmSnd U u₀) ex23Pi1Fun (0 + mmSnd U u₁)) +
      secondDeriv (mmSnd U u₀) (mmSnd U u₁) ex23H1 0) +
    (dotProduct ((equalBlockEquiv 4).symm u₀.1).1
        (firstDeriv (mmSnd U u₁) ex23Pi1Fun (d + mmSnd U u₀)) +
      dotProduct ((equalBlockEquiv 4).symm u₁.1).1
        (firstDeriv (mmSnd U u₀) ex23Pi1Fun (d + mmSnd U u₁)) +
      secondDeriv (mmSnd U u₀) (mmSnd U u₁) ex23H1 d) = 0 at hsum
  rw [hre, hd1, hd2, dotProduct_zero, dotProduct_zero, zero_add, zero_add] at hsum
  exact hd3 hsum

private lemma finrank_map_fst_ker_equiv {n : ℕ} {A B : Type*}
    [AddCommGroup A] [Module (ZMod 2) A] [AddCommGroup B] [Module (ZMod 2) B]
    (e : (Fin n → ZMod 2) ≃ₗ[ZMod 2] A × B) (U : Submodule (ZMod 2) (Fin n → ZMod 2)) :
    Module.finrank (ZMod 2) (Submodule.map
      ((LinearMap.fst (ZMod 2) A B).comp (e.toLinearMap.comp U.subtype))
      (LinearMap.ker ((LinearMap.snd (ZMod 2) A B).comp (e.toLinearMap.comp U.subtype)))) =
      Module.finrank (ZMod 2)
        (LinearMap.ker ((LinearMap.snd (ZMod 2) A B).comp (e.toLinearMap.comp U.subtype))) := by
  let proj₂ := (LinearMap.snd (ZMod 2) A B).comp (e.toLinearMap.comp U.subtype)
  let fstU := (LinearMap.fst (ZMod 2) A B).comp (e.toLinearMap.comp U.subtype)
  let K := LinearMap.ker proj₂
  let M := Submodule.map fstU K
  have hbij :
      Function.Bijective (fun p : K ↦ (⟨fstU p.1, Submodule.mem_map_of_mem p.2⟩ : M)) :=
    ⟨fun p₁ p₂ hp ↦ by
      ext1; ext1; exact e.injective (Prod.ext (congrArg Subtype.val hp) (p₁.2.trans p₂.2.symm)),
     by rintro ⟨a, u, hu, rfl⟩; exact ⟨⟨u, hu⟩, rfl⟩⟩
  let eqv := Equiv.ofBijective _ hbij
  have _ : Finite ↥M := Finite.of_equiv _ eqv
  let _ : Fintype ↥K := Fintype.ofFinite ↥K
  let _ : Fintype ↥M := Fintype.ofFinite ↥M
  have hcard : Fintype.card ↥M = Fintype.card ↥K := (Fintype.card_congr eqv).symm
  rw [Module.card_eq_pow_finrank (K := ZMod 2) (V := M),
    Module.card_eq_pow_finrank (K := ZMod 2) (V := K), ZMod.card] at hcard
  exact Nat.pow_right_injective (by decide : 1 < 2) hcard

private lemma card_le_filter_of_sub {V₁ : Submodule (ZMod 2) (Fin 4 → ZMod 2)}
    {S : Finset (Fin 4 → ZMod 2)} (hsub : ∀ x ∈ V₁, x ∈ S) :
    2 ^ Module.finrank (ZMod 2) V₁ ≤ S.card := by
  let _ : Fintype V₁ := Fintype.ofFinite V₁
  have hle := Fintype.card_le_of_injective (fun b : V₁ ↦ (⟨b.1, hsub b.1 b.2⟩ : {x // x ∈ S}))
    fun _ _ h ↦ Subtype.ext (congrArg (fun p : {x // x ∈ S} ↦ p.1) h)
  rwa [Module.card_eq_pow_finrank (K := ZMod 2) (V := V₁), ZMod.card, Fintype.card_coe] at hle

private lemma card_orth_pair_le_four {v₁ v₂ : Fin 4 → ZMod 2}
    (hv₁ : v₁ ≠ 0) (hv₂ : v₂ ≠ 0) (hv₁₂ : v₁ ≠ v₂) :
    (Finset.univ.filter fun b₁ : Fin 4 → ZMod 2 ↦
      dotProduct b₁ v₁ = 0 ∧ dotProduct b₁ v₂ = 0).card ≤ 4 := by
  let L : (Fin 4 → ZMod 2) →ₗ[ZMod 2] (ZMod 2 × ZMod 2) :=
    { toFun := fun b ↦ (dotProduct b v₁, dotProduct b v₂)
      map_add' := fun x y ↦ Prod.ext (add_dotProduct x y v₁) (add_dotProduct x y v₂)
      map_smul' := fun c x ↦ Prod.ext (smul_dotProduct c x v₁) (smul_dotProduct c x v₂) }
  have hsurj : Function.Surjective L := by
    intro p
    let W : Submodule (ZMod 2) (Fin 4 → ZMod 2) := Submodule.span (ZMod 2) (Set.range ![v₁, v₂])
    have hli : LinearIndependent (ZMod 2) ![v₁, v₂] :=
      linearIndependent_pair_zmod2_iff.mpr ⟨hv₁, hv₂, hv₁₂⟩
    let B := Module.Basis.span hli
    let φ : W →ₗ[ZMod 2] ZMod 2 := B.constr (ZMod 2) ![p.1, p.2]
    obtain ⟨W', hcomp⟩ := Submodule.exists_isCompl W
    let e := Submodule.prodEquivOfIsCompl W W' hcomp
    let φ' : (Fin 4 → ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
      φ.comp ((LinearMap.fst (ZMod 2) W W').comp e.symm.toLinearMap)
    have hφ' : ∀ w : W, φ' w.1 = φ w := fun w ↦ by
      simp only [φ', LinearMap.comp_apply, LinearEquiv.coe_coe]
      have he : e.symm w.1 = (w, 0) :=
        e.injective (by rw [LinearEquiv.apply_symm_apply]; change w.1 = w.1 + (0 : W'); simp)
      rw [he, LinearMap.fst_apply]
    let b₁ : Fin 4 → ZMod 2 := fun i ↦ φ' (Pi.single i 1)
    have hdot : ∀ u : Fin 4 → ZMod 2, dotProduct b₁ u = φ' u := fun u ↦ by
      have hu : u = ∑ i : Fin 4, u i • Pi.single i (1 : ZMod 2) := by
        ext j; simp [Finset.sum_apply, Pi.single_apply]
      conv_rhs => rw [hu, map_sum]
      simp [b₁, dotProduct, map_smul, mul_comm]
    have hB0 : v₁ = (B 0 : W).1 :=
      (congrArg Subtype.val (Module.Basis.span_apply hli 0)).symm
    have hB1 : v₂ = (B 1 : W).1 :=
      (congrArg Subtype.val (Module.Basis.span_apply hli 1)).symm
    refine ⟨b₁, Prod.ext ?_ ?_⟩
    · change dotProduct b₁ v₁ = p.1
      rw [hdot, hB0, hφ', Module.Basis.constr_basis]; rfl
    · change dotProduct b₁ v₂ = p.2
      rw [hdot, hB1, hφ', Module.Basis.constr_basis]; rfl
  let K := LinearMap.ker L
  let _ : Fintype K := Fintype.ofFinite K
  have hker_dim : Module.finrank (ZMod 2) K = 2 := by
    have hrt := LinearMap.finrank_range_add_finrank_ker L
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_prod, Module.finrank_self,
      Module.finrank_fin_fun] at hrt
    dsimp only [K]; omega
  have hker_card : Fintype.card K = 4 := by
    rw [Module.card_eq_pow_finrank (K := ZMod 2) (V := K), ZMod.card, hker_dim]; norm_num
  let S := Finset.univ.filter fun b₁ : Fin 4 → ZMod 2 ↦
    dotProduct b₁ v₁ = 0 ∧ dotProduct b₁ v₂ = 0
  have hinj : Function.Injective
      (fun x : {b // b ∈ S} ↦ (⟨x.1, Prod.ext (Finset.mem_filter.mp x.2).2.1
        (Finset.mem_filter.mp x.2).2.2⟩ : K)) :=
    fun _ _ h ↦ Subtype.ext (congrArg (Subtype.val : K → _) h)
  calc S.card = Fintype.card {b // b ∈ S} := (Fintype.card_coe S).symm
    _ ≤ Fintype.card K := Fintype.card_le_of_injective _ hinj
    _ = 4 := hker_card

private lemma ex23_firstDeriv_pi1_two_indep :
    ∀ a₂ : Fin 4 → ZMod 2, a₂ ≠ 0 →
      let v₀ := firstDeriv a₂ ex23Pi1Fun 0
      let v₁ := firstDeriv a₂ ex23Pi1Fun ![0, 0, 1, 0]
      let v₂ := firstDeriv a₂ ex23Pi1Fun ![0, 0, 0, 1]
      (v₀ ≠ 0 ∧ v₁ ≠ 0 ∧ v₀ ≠ v₁) ∨ (v₀ ≠ 0 ∧ v₂ ≠ 0 ∧ v₀ ≠ v₂) := by decide

private lemma ex23_orth_firstDeriv_pi1_card_le_four (a₂ : Fin 4 → ZMod 2) (ha : a₂ ≠ 0) :
    (Finset.univ.filter fun b₁ : Fin 4 → ZMod 2 ↦
      ∀ y : Fin 4 → ZMod 2, dotProduct b₁ (firstDeriv a₂ ex23Pi1Fun y) = 0).card ≤ 4 := by
  have hind := ex23_firstDeriv_pi1_two_indep a₂ ha
  dsimp only at hind
  rcases hind with ⟨h0, h1, h01⟩ | ⟨h0, h2, h02⟩
  · refine (Finset.card_le_card fun b₁ hb₁ ↦ ?_).trans (card_orth_pair_le_four h0 h1 h01)
    have hf := (Finset.mem_filter.mp hb₁).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf 0, hf ![0, 0, 1, 0]⟩
  · refine (Finset.card_le_card fun b₁ hb₁ ↦ ?_).trans (card_orth_pair_le_four h0 h2 h02)
    have hf := (Finset.mem_filter.mp hb₁).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf 0, hf ![0, 0, 0, 1]⟩

/-- For the four Maiorana–McFarland bent functions of Example 1, the canonical subspace
$\mathbb{F}_2^4 \times \{0_4\}$ is their unique 4-dimensional common $\mathcal{M}$-subspace
(Remark 1). -/
theorem remark25_unique_canonical_mSubspace :
    let f₁ := equalMMForm ex23Pi1 ex23H1
    let f₂ := equalMMForm ex23Pi2 ex23H2
    let f₃ := equalMMForm ex23Pi3 ex23H3
    let f₄ := equalMMForm ex23Pi4 ex23H4
    let U₀ := canonicalEqualMSubspace 4
    Module.finrank (ZMod 2) U₀ = 4 ∧
      IsMSubspace f₁ U₀ ∧ IsMSubspace f₂ U₀ ∧ IsMSubspace f₃ U₀ ∧ IsMSubspace f₄ U₀ ∧
      ∀ U : Submodule (ZMod 2) (Fin 8 → ZMod 2),
        Module.finrank (ZMod 2) U = 4 →
        IsMSubspace f₁ U → IsMSubspace f₂ U → IsMSubspace f₃ U → IsMSubspace f₄ U →
        U = U₀ := by
  dsimp only
  have hU₀_dim : Module.finrank (ZMod 2) (canonicalEqualMSubspace 4) = 4 :=
    finrank_canonicalEqualMSubspace 4
  refine ⟨hU₀_dim, isMSubspace_canonicalEqualMSubspace_equalMMForm _ _,
    isMSubspace_canonicalEqualMSubspace_equalMMForm _ _,
    isMSubspace_canonicalEqualMSubspace_equalMMForm _ _,
    isMSubspace_canonicalEqualMSubspace_equalMMForm _ _, fun U hUdim hUM₁ _ _ _ ↦ ?_⟩
  have hle1 := ex23_finrank_range_proj2_le_one hUM₁
  have hproj_zero : ∀ u : U, mmSnd U u = 0 := by
    by_contra! hex; rcases hex with ⟨u, hu2⟩
    have hpos : 0 < Module.finrank (ZMod 2) (LinearMap.range (mmSnd U)) :=
      Module.finrank_pos_iff_exists_ne_zero.mpr
        ⟨⟨mmSnd U u, ⟨u, rfl⟩⟩, fun h0 ↦ hu2 (congrArg Subtype.val h0)⟩
    have hr1 : Module.finrank (ZMod 2) (LinearMap.range (mmSnd U)) = 1 := by omega
    have hker3 : Module.finrank (ZMod 2) (LinearMap.ker (mmSnd U)) = 3 := by
      have hrt := LinearMap.finrank_range_add_finrank_ker (mmSnd U); rw [hr1, hUdim] at hrt; omega
    let V₁ := Submodule.map (mmFst U) (LinearMap.ker (mmSnd U))
    have hV₁_dim : Module.finrank (ZMod 2) V₁ = 3 :=
      (finrank_map_fst_ker_equiv (equalBlockEquiv 4).symm U).trans hker3
    let S := Finset.univ.filter fun b₁ : Fin 4 → ZMod 2 ↦
      ∀ y : Fin 4 → ZMod 2, dotProduct b₁ (firstDeriv (mmSnd U u) ex23Pi1Fun y) = 0
    have hsub : ∀ b₁ ∈ V₁, b₁ ∈ S := by
      rintro _ ⟨w, hwker, rfl⟩; refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun y ↦ ?_⟩
      have hpart := mm_secondDeriv_zero_part hUM₁ w.2 u.2 y
      have hw2 : ((equalBlockEquiv 4).symm w.1).2 = 0 := hwker
      have hcoe : (⇑ex23Pi1 : (Fin 4 → ZMod 2) → (Fin 4 → ZMod 2)) = ex23Pi1Fun := rfl
      rw [hcoe, hw2, add_zero, firstDeriv_zero, Pi.zero_apply, dotProduct_zero,
        secondDeriv_zero_left, Pi.zero_apply, add_zero, add_zero] at hpart
      exact hpart
    have hle_card := card_le_filter_of_sub hsub; rw [hV₁_dim] at hle_card
    have hS_le := ex23_orth_firstDeriv_pi1_card_le_four (mmSnd U u) hu2
    dsimp only [S] at hle_card; omega
  exact Submodule.eq_of_le_of_finrank_eq
    (fun u hu ↦ by rw [mem_canonicalEqualMSubspace_iff]; exact hproj_zero ⟨u, hu⟩)
    (by rw [hUdim, hU₀_dim])

/-- The 8 explicit $3 \times 8$ binary matrices of Remark 1 spanning the non-canonical
3-dimensional common $\mathcal{M}$-subspaces of Example 1. -/
def remark25Matrix : Fin 8 → Matrix (Fin 3) (Fin 8) (ZMod 2)
  | 0 => ![![1,0,0,0,0,1,0,1], ![0,1,1,0,0,0,0,0], ![0,0,0,1,0,1,0,1]]
  | 1 => ![![1,0,0,0,1,1,1,1], ![0,1,0,0,1,1,1,1], ![0,0,1,1,0,0,0,0]]
  | 2 => ![![1,0,0,1,0,0,0,0], ![0,1,0,0,0,1,0,1], ![0,0,1,0,0,1,0,1]]
  | 3 => ![![1,0,0,1,0,0,0,0], ![0,1,0,1,0,1,0,1], ![0,0,1,1,0,1,0,1]]
  | 4 => ![![1,0,0,1,0,0,0,0], ![0,1,1,0,0,0,0,0], ![0,0,0,0,0,1,0,1]]
  | 5 => ![![1,0,0,1,1,1,1,1], ![0,1,0,1,1,1,1,1], ![0,0,1,1,0,0,0,0]]
  | 6 => ![![1,1,0,0,0,0,0,0], ![0,0,1,0,1,1,1,1], ![0,0,0,1,1,1,1,1]]
  | 7 => ![![1,1,0,0,0,0,0,0], ![0,0,1,1,0,0,0,0], ![0,0,0,0,1,1,1,1]]

/-- The 3-dimensional subspace of $\mathbb{F}_2^8$ spanned by the rows of `remark25Matrix k`. -/
def remark25Subspace (k : Fin 8) : Submodule (ZMod 2) (Fin 8 → ZMod 2) :=
  Submodule.span (ZMod 2) (Set.range (fun r ↦ remark25Matrix k r))

private lemma secondDeriv_add_left_zmod2 {V : Type*} [AddCommGroup V]
    (a₁ a₂ b : V) (f : V → ZMod 2) (x : V) :
    secondDeriv (a₁ + a₂) b f x = secondDeriv a₂ b f (x + a₁) + secondDeriv a₁ b f x := by
  simp only [secondDeriv_apply]
  rw [show x + b + (a₁ + a₂) = x + a₁ + b + a₂ by abel, show x + (a₁ + a₂) = x + a₁ + a₂ by abel,
    show x + b + a₁ = x + a₁ + b by abel]
  have hc : ∀ p q r s t u : ZMod 2,
      (p + q + r + s) + (r + s + t + u) = (p + q + t + u) + (r + r) + (s + s) :=
    fun _ _ _ _ _ _ ↦ by ring
  rw [hc, CharTwo.add_self_eq_zero, CharTwo.add_self_eq_zero, add_zero, add_zero]

private lemma isMSubspace_span_fin3 {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    (f : V → ZMod 2) (v : Fin 3 → V)
    (h : ∀ j k : Fin 3, j < k → ∀ x : V, secondDeriv (v j) (v k) f x = 0) :
    IsMSubspace f (Submodule.span (ZMod 2) (Set.range v)) := by
  have hgen : ∀ a ∈ Set.range v, ∀ b ∈ Set.range v, ∀ x : V, secondDeriv a b f x = 0 := by
    rintro _ ⟨j, rfl⟩ _ ⟨k, rfl⟩ x; rcases lt_trichotomy j k with hlt | rfl | hgt
    · exact h j k hlt x
    · simp
    · rw [secondDeriv_comm]; exact h k j hgt x
  have hleft : ∀ b ∈ Set.range v, ∀ a ∈ Submodule.span (ZMod 2) (Set.range v), ∀ x : V,
      secondDeriv a b f x = 0 := fun b hb a ha ↦ by
    induction ha using Submodule.span_induction with
    | mem u hu => exact fun x ↦ hgen u hu b hb x
    | zero => exact fun x ↦ by simp
    | add u₁ u₂ _ _ ih₁ ih₂ =>
      intro x; rw [secondDeriv_add_left_zmod2, ih₂ (x + u₁), ih₁ x, add_zero]
    | smul c u _ ih =>
      intro x; rcases (by decide : ∀ t : ZMod 2, t = 0 ∨ t = 1) c with rfl | rfl <;> simp [ih]
  rw [isMSubspace_iff_apply]; intro a ha b hb
  induction hb using Submodule.span_induction with
  | mem w hw => exact fun x ↦ hleft w hw a ha x
  | zero => exact fun x ↦ by simp
  | add w₁ w₂ _ _ ih₁ ih₂ =>
    intro x; rw [secondDeriv_comm, secondDeriv_add_left_zmod2, secondDeriv_comm, ih₂ (x + w₁),
      secondDeriv_comm, ih₁ x, add_zero]
  | smul c w _ ih =>
    intro x; rcases (by decide : ∀ t : ZMod 2, t = 0 ∨ t = 1) c with rfl | rfl <;> simp [ih]

private def fst4 (v : Fin 8 → ZMod 2) : Fin 4 → ZMod 2 := ![v 0, v 1, v 2, v 3]
private def snd4 (v : Fin 8 → ZMod 2) : Fin 4 → ZMod 2 := ![v 4, v 5, v 6, v 7]

private lemma equalBlockEquiv_symm_4_eq (v : Fin 8 → ZMod 2) :
    (equalBlockEquiv 4).symm v = (fst4 v, snd4 v) :=
  Prod.ext (funext fun i ↦ by fin_cases i <;> rfl) (funext fun i ↦ by fin_cases i <;> rfl)

private lemma secondDeriv_mm_vec_eq_zero_of_parts {π : (Fin 4 → ZMod 2) → (Fin 4 → ZMod 2)}
    {h : (Fin 4 → ZMod 2) → ZMod 2} {a b : Fin 8 → ZMod 2}
    (h1 : ∀ y : Fin 4 → ZMod 2, secondDeriv (snd4 a) (snd4 b) π y = 0)
    (h2 : ∀ y : Fin 4 → ZMod 2,
      dotProduct (fst4 a) (firstDeriv (snd4 b) π (y + snd4 a)) +
        dotProduct (fst4 b) (firstDeriv (snd4 a) π (y + snd4 b)) +
        secondDeriv (snd4 a) (snd4 b) h y = 0)
    (z : Fin 8 → ZMod 2) : secondDeriv a b (equalMMForm π h) z = 0 := by
  have heq : ∀ v : Fin 8 → ZMod 2, v = equalBlockEquiv 4 (fst4 v, snd4 v) := fun v ↦ by
    rw [← equalBlockEquiv_symm_4_eq]; exact ((equalBlockEquiv 4).apply_symm_apply v).symm
  conv_lhs => rw [heq a, heq b, heq z, secondDeriv_equalMMForm]
  rw [h1, dotProduct_zero, zero_add]; exact h2 (snd4 z)

private lemma secondDeriv_ex23Pi_eq (a b y : Fin 4 → ZMod 2) :
    secondDeriv a b ex23Pi2Fun y = secondDeriv a b ex23Pi1Fun y ∧
    secondDeriv a b ex23Pi3Fun y = secondDeriv a b ex23Pi1Fun y ∧
    secondDeriv a b ex23Pi4Fun y = secondDeriv a b ex23Pi1Fun y := by
  have hadd : ∀ f g : (Fin 4 → ZMod 2) → (Fin 4 → ZMod 2),
      secondDeriv a b (f + g) y = secondDeriv a b f y + secondDeriv a b g y :=
    fun f g ↦ congr_fun (secondDeriv_add_right a b f g) y
  have hz2 : (2 : ZMod 2) = 0 := rfl; have hz4 : (4 : ZMod 2) = 0 := rfl
  have h12 : secondDeriv a b ex23Pi2Fun y = secondDeriv a b ex23Pi1Fun y := by
    have hL2 : secondDeriv a b (fun u : Fin 4 → ZMod 2 ↦
        ![u 1 + u 2 + u 3, 1 + u 1 + u 2 + u 3, u 0 + u 2, u 0 + u 2]) y = 0 := by
      ext i; fin_cases i <;> (simp [secondDeriv_apply]; ring_nf; simp [hz2, hz4])
    change secondDeriv a b (ex23Pi1Fun + _) y = _; rw [hadd, hL2, add_zero]
  have h13 : secondDeriv a b ex23Pi3Fun y = secondDeriv a b ex23Pi1Fun y := by
    have hL3 : secondDeriv a b (fun u : Fin 4 → ZMod 2 ↦
        ![u 0 + u 3, u 0 + u 1, 1 + u 0 + u 1, 1 + u 0 + u 3]) y = 0 := by
      ext i; fin_cases i <;> (simp [secondDeriv_apply]; ring_nf; simp [hz2, hz4])
    change secondDeriv a b (ex23Pi1Fun + _) y = _; rw [hadd, hL3, add_zero]
  have h14 : secondDeriv a b ex23Pi4Fun y = secondDeriv a b ex23Pi1Fun y := by
    change secondDeriv a b (ex23Pi1Fun + ex23Pi2Fun + ex23Pi3Fun) y = _
    rw [hadd, hadd, h12, h13, zmod2_add_self, zero_add]
  exact ⟨h12, h13, h14⟩

private lemma remark25_matrices_linIndep :
    ∀ k : Fin 8, LinearIndependent (ZMod 2) (fun r ↦ remark25Matrix k r) := fun k ↦ by
  rw [Fintype.linearIndependent_iff]; revert k; decide

private lemma remark25_matrices_outside_canonical :
    ∀ k : Fin 8, ∃ r : Fin 3, snd4 (remark25Matrix k r) ≠ 0 := by decide

private lemma remark25_matrices_pairwise_not_mem (i j : Fin 8) (hij : i ≠ j) :
    ∃ r : Fin 3, ∀ c : Fin 3 → ZMod 2,
      ∑ s : Fin 3, c s • remark25Matrix j s ≠ remark25Matrix i r := by
  fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | decide

private lemma remark25_matrices_vsd_pi1 (k : Fin 8) (j l : Fin 3) (hjl : j < l) :
    ∀ y : Fin 4 → ZMod 2,
      secondDeriv (snd4 (remark25Matrix k j)) (snd4 (remark25Matrix k l)) ex23Pi1Fun y = 0 := by
  fin_cases k <;> fin_cases j <;> fin_cases l <;>
    first | exact absurd hjl (by decide) | decide

private lemma remark25_matrices_parts (k : Fin 8) (j l : Fin 3) (hjl : j < l) :
    ∀ y : Fin 4 → ZMod 2,
      (dotProduct (fst4 (remark25Matrix k j))
          (firstDeriv (snd4 (remark25Matrix k l)) ex23Pi1Fun (y + snd4 (remark25Matrix k j))) +
        dotProduct (fst4 (remark25Matrix k l))
          (firstDeriv (snd4 (remark25Matrix k j)) ex23Pi1Fun (y + snd4 (remark25Matrix k l))) +
        secondDeriv (snd4 (remark25Matrix k j)) (snd4 (remark25Matrix k l)) ex23H1 y = 0) ∧
      (dotProduct (fst4 (remark25Matrix k j))
          (firstDeriv (snd4 (remark25Matrix k l)) ex23Pi2Fun (y + snd4 (remark25Matrix k j))) +
        dotProduct (fst4 (remark25Matrix k l))
          (firstDeriv (snd4 (remark25Matrix k j)) ex23Pi2Fun (y + snd4 (remark25Matrix k l))) +
        secondDeriv (snd4 (remark25Matrix k j)) (snd4 (remark25Matrix k l)) ex23H2 y = 0) ∧
      (dotProduct (fst4 (remark25Matrix k j))
          (firstDeriv (snd4 (remark25Matrix k l)) ex23Pi3Fun (y + snd4 (remark25Matrix k j))) +
        dotProduct (fst4 (remark25Matrix k l))
          (firstDeriv (snd4 (remark25Matrix k j)) ex23Pi3Fun (y + snd4 (remark25Matrix k l))) +
        secondDeriv (snd4 (remark25Matrix k j)) (snd4 (remark25Matrix k l)) ex23H3 y = 0) ∧
      (dotProduct (fst4 (remark25Matrix k j))
          (firstDeriv (snd4 (remark25Matrix k l)) ex23Pi4Fun (y + snd4 (remark25Matrix k j))) +
        dotProduct (fst4 (remark25Matrix k l))
          (firstDeriv (snd4 (remark25Matrix k j)) ex23Pi4Fun (y + snd4 (remark25Matrix k l))) +
        secondDeriv (snd4 (remark25Matrix k j)) (snd4 (remark25Matrix k l)) ex23H4 y = 0) := by
  fin_cases k <;> fin_cases j <;> fin_cases l <;>
    first | exact absurd hjl (by decide) | decide

/-- Remark 1: the 8 matrices `remark25Matrix 0`–`remark25Matrix 7` span 8 pairwise distinct
3-dimensional common $\mathcal{M}$-subspaces of the Example 1 functions, none contained in
$\mathbb{F}_2^4 \times \{0_4\}$. -/
theorem remark25_matrices_common_isMSubspace :
    let f₁ := equalMMForm ex23Pi1 ex23H1
    let f₂ := equalMMForm ex23Pi2 ex23H2
    let f₃ := equalMMForm ex23Pi3 ex23H3
    let f₄ := equalMMForm ex23Pi4 ex23H4
    let U₀ := canonicalEqualMSubspace 4
    (∀ k : Fin 8,
      Module.finrank (ZMod 2) (remark25Subspace k) = 3 ∧
      ¬ (remark25Subspace k ≤ U₀) ∧
      IsMSubspace f₁ (remark25Subspace k) ∧ IsMSubspace f₂ (remark25Subspace k) ∧
      IsMSubspace f₃ (remark25Subspace k) ∧ IsMSubspace f₄ (remark25Subspace k)) ∧
    Pairwise fun i j : Fin 8 ↦ remark25Subspace i ≠ remark25Subspace j := by
  dsimp only; constructor
  · intro k
    have hmk : ∀ (π : Equiv.Perm (Fin 4 → ZMod 2)) (πf : (Fin 4 → ZMod 2) → (Fin 4 → ZMod 2))
        (h : (Fin 4 → ZMod 2) → ZMod 2), ⇑π = πf →
        (∀ a b y, secondDeriv a b πf y = secondDeriv a b ex23Pi1Fun y) →
        (∀ j l : Fin 3, j < l → ∀ y : Fin 4 → ZMod 2,
          dotProduct (fst4 (remark25Matrix k j))
              (firstDeriv (snd4 (remark25Matrix k l)) πf (y + snd4 (remark25Matrix k j))) +
            dotProduct (fst4 (remark25Matrix k l))
              (firstDeriv (snd4 (remark25Matrix k j)) πf (y + snd4 (remark25Matrix k l))) +
            secondDeriv (snd4 (remark25Matrix k j)) (snd4 (remark25Matrix k l)) h y = 0) →
        IsMSubspace (equalMMForm π h) (remark25Subspace k) := by
      rintro π πf h rfl hvsd hpart
      exact isMSubspace_span_fin3 _ (fun r ↦ remark25Matrix k r) fun j l hjl z ↦
        secondDeriv_mm_vec_eq_zero_of_parts
          (fun y ↦ (hvsd _ _ y).trans (remark25_matrices_vsd_pi1 k j l hjl y)) (hpart j l hjl) z
    refine ⟨?_, ?_,
      hmk ex23Pi1 ex23Pi1Fun ex23H1 rfl (fun _ _ _ ↦ rfl)
        (fun j l hjl y ↦ (remark25_matrices_parts k j l hjl y).1),
      hmk ex23Pi2 ex23Pi2Fun ex23H2 rfl (fun a b y ↦ (secondDeriv_ex23Pi_eq a b y).1)
        (fun j l hjl y ↦ (remark25_matrices_parts k j l hjl y).2.1),
      hmk ex23Pi3 ex23Pi3Fun ex23H3 rfl (fun a b y ↦ (secondDeriv_ex23Pi_eq a b y).2.1)
        (fun j l hjl y ↦ (remark25_matrices_parts k j l hjl y).2.2.1),
      hmk ex23Pi4 ex23Pi4Fun ex23H4 rfl (fun a b y ↦ (secondDeriv_ex23Pi_eq a b y).2.2)
        (fun j l hjl y ↦ (remark25_matrices_parts k j l hjl y).2.2.2)⟩
    · rw [remark25Subspace, finrank_span_eq_card (remark25_matrices_linIndep k), Fintype.card_fin]
    · intro hsub; rcases remark25_matrices_outside_canonical k with ⟨r, hr⟩
      have hmem0 : ((equalBlockEquiv 4).symm (remark25Matrix k r)).2 = 0 :=
        (mem_canonicalEqualMSubspace_iff (remark25Matrix k r)).mp
          (hsub (Submodule.subset_span ⟨r, rfl⟩))
      rw [equalBlockEquiv_symm_4_eq] at hmem0; exact hr hmem0
  · intro i j hij heq
    rcases remark25_matrices_pairwise_not_mem i j hij with ⟨r, hr⟩
    have hmem : remark25Matrix i r ∈ remark25Subspace j := by
      rw [← heq]; exact Submodule.subset_span ⟨r, rfl⟩
    rw [remark25Subspace, Submodule.mem_span_range_iff_exists_fun] at hmem
    rcases hmem with ⟨c, hc⟩; exact hr c hc

private lemma firstDeriv_mm_canonical {m : ℕ}
    (π : (Fin m → ZMod 2) → (Fin m → ZMod 2)) (h : (Fin m → ZMod 2) → ZMod 2)
    (u₁ x₁ y : Fin m → ZMod 2) :
    firstDeriv (equalBlockEquiv m (u₁, 0)) (equalMMForm π h) (equalBlockEquiv m (x₁, y)) =
      dotProduct u₁ (π y) := by
  rw [firstDeriv_apply, ← map_add, Prod.mk_add_mk, add_zero, equalMMForm_equalBlockEquiv,
    equalMMForm_equalBlockEquiv, add_dotProduct]
  have h' : ∀ a b c : ZMod 2, (a + b + c) + (a + c) = b + (a + a) + (c + c) := fun _ _ _ ↦ by ring
  rw [h', CharTwo.add_self_eq_zero, CharTwo.add_self_eq_zero, add_zero, add_zero]

private lemma firstDeriv_mm_pair_canonical {m : ℕ}
    (πa πb : (Fin m → ZMod 2) → (Fin m → ZMod 2)) (ha hb : (Fin m → ZMod 2) → ZMod 2)
    (u₁ v₁ v₂ x₁ y : Fin m → ZMod 2) :
    firstDeriv (equalBlockEquiv m (u₁, 0)) (equalMMForm πa ha) (equalBlockEquiv m (x₁, y)) +
      firstDeriv (equalBlockEquiv m (u₁, 0)) (equalMMForm πb hb)
        (equalBlockEquiv m (x₁, y) + equalBlockEquiv m (v₁, v₂)) =
      dotProduct u₁ (πa y + πb (y + v₂)) := by
  rw [← map_add, Prod.mk_add_mk, firstDeriv_mm_canonical, firstDeriv_mm_canonical, dotProduct_add]

private lemma ex23_cond3_counterexample_gens :
    let e : Fin 4 → (Fin 4 → ZMod 2) := fun i ↦ Pi.single i 1
    let v₂ : Fin 4 → ZMod 2 := ![1, 1, 0, 1]
    ∀ g ∈ ({e 0, e 1, e 2 + e 3} : Finset (Fin 4 → ZMod 2)), ∀ y : Fin 4 → ZMod 2,
      dotProduct g (ex23Pi2Fun y + ex23Pi3Fun (y + v₂)) = 0 ∧
      dotProduct g (ex23Pi1Fun y + ex23Pi4Fun (y + v₂)) = 0 := by
  decide

private lemma ex23_cond3_linIndep :
    let e : Fin 4 → (Fin 4 → ZMod 2) := fun i ↦ Pi.single i 1
    LinearIndependent (ZMod 2)
      ![equalBlockEquiv 4 (e 0, 0), equalBlockEquiv 4 (e 1, 0),
        equalBlockEquiv 4 (e 2 + e 3, 0)] := by
  rw [Fintype.linearIndependent_iff]; decide

/-- Counterexample witness for Remark 1 (see `README.md` `## Formalization Notes`):
$V = \langle (e_0, 0), (e_1, 0), (e_2 + e_3, 0) \rangle$ is a 3-dimensional common
$\mathcal{M}$-subspace of the Example 1 functions $f_1, f_2, f_3, f_4$, yet at shift
$v = (0, (1, 1, 0, 1))$ both $D_u f_2(x) + D_u f_3(x + v) = 0$ and
$D_u f_1(x) + D_u f_4(x + v) = 0$ hold for every $u \in V$ and $x \in \mathbb{F}_2^8$, refuting
Condition 3 of Theorem 1.2. -/
theorem remark25_theorem14_cond3_counterexample :
    let f₁ := equalMMForm ex23Pi1 ex23H1
    let f₂ := equalMMForm ex23Pi2 ex23H2
    let f₃ := equalMMForm ex23Pi3 ex23H3
    let f₄ := equalMMForm ex23Pi4 ex23H4
    let e : Fin 4 → (Fin 4 → ZMod 2) := fun i ↦ Pi.single i 1
    let V : Submodule (ZMod 2) (Fin 8 → ZMod 2) :=
      Submodule.span (ZMod 2)
        {equalBlockEquiv 4 (e 0, 0), equalBlockEquiv 4 (e 1, 0),
          equalBlockEquiv 4 (e 2 + e 3, 0)}
    let v : Fin 8 → ZMod 2 := equalBlockEquiv 4 (0, ![1, 1, 0, 1])
    Module.finrank (ZMod 2) V = 3 ∧
      IsMSubspace f₁ V ∧ IsMSubspace f₂ V ∧ IsMSubspace f₃ V ∧ IsMSubspace f₄ V ∧
      ∀ u ∈ V, ∀ x : Fin 8 → ZMod 2,
        firstDeriv u f₂ x + firstDeriv u f₃ (x + v) = 0 ∧
          firstDeriv u f₁ x + firstDeriv u f₄ (x + v) = 0 := by
  dsimp only
  set e : Fin 4 → (Fin 4 → ZMod 2) := fun i ↦ Pi.single i 1
  let b : Fin 3 → (Fin 8 → ZMod 2) :=
    ![equalBlockEquiv 4 (e 0, 0), equalBlockEquiv 4 (e 1, 0),
      equalBlockEquiv 4 (e 2 + e 3, 0)]
  set V : Submodule (ZMod 2) (Fin 8 → ZMod 2) := Submodule.span (ZMod 2)
    {equalBlockEquiv 4 (e 0, 0), equalBlockEquiv 4 (e 1, 0),
      equalBlockEquiv 4 (e 2 + e 3, 0)}
  let U₀ := canonicalEqualMSubspace 4
  have hV_eq_range : V = Submodule.span (ZMod 2) (Set.range b) := by
    change Submodule.span _ _ = Submodule.span _ _; congr 1; ext z
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range]
    exact ⟨by rintro (rfl | rfl | rfl); exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩],
      fun ⟨i, hi⟩ ↦ by subst hi; fin_cases i <;> simp [b]⟩
  have hV_dim : Module.finrank (ZMod 2) V = 3 := by
    rw [hV_eq_range, finrank_span_eq_card ex23_cond3_linIndep, Fintype.card_fin]
  have hV_le : V ≤ U₀ := Submodule.span_le.mpr fun _ h ↦ by
    rcases h with rfl | rfl | rfl
    · exact (equalBlockEquiv_mem_canonicalEqualMSubspace_iff 4 (e 0) 0).mpr rfl
    · exact (equalBlockEquiv_mem_canonicalEqualMSubspace_iff 4 (e 1) 0).mpr rfl
    · exact (equalBlockEquiv_mem_canonicalEqualMSubspace_iff 4 (e 2 + e 3) 0).mpr rfl
  have hU₀M := remark25_unique_canonical_mSubspace.2
  refine ⟨hV_dim, hU₀M.1.mono hV_le, hU₀M.2.1.mono hV_le, hU₀M.2.2.1.mono hV_le,
    hU₀M.2.2.2.1.mono hV_le, fun u hu x ↦ ?_⟩
  have hu2 : ((equalBlockEquiv 4).symm u).2 = 0 :=
    (mem_canonicalEqualMSubspace_iff u).mp (hV_le hu)
  have hu_eq : u = equalBlockEquiv 4 (((equalBlockEquiv 4).symm u).1, 0) := by
    rw [← hu2]; exact ((equalBlockEquiv 4).apply_symm_apply u).symm
  have hx_eq : x =
    equalBlockEquiv 4 (((equalBlockEquiv 4).symm x).1, ((equalBlockEquiv 4).symm x).2) :=
    ((equalBlockEquiv 4).apply_symm_apply x).symm
  rw [hu_eq, hx_eq, firstDeriv_mm_pair_canonical, firstDeriv_mm_pair_canonical]
  have hfst : ∀ w ∈ V, ∀ y : Fin 4 → ZMod 2,
      dotProduct ((equalBlockEquiv 4).symm w).1
        (ex23Pi2Fun y + ex23Pi3Fun (y + ![1, 1, 0, 1])) = 0 ∧
      dotProduct ((equalBlockEquiv 4).symm w).1
        (ex23Pi1Fun y + ex23Pi4Fun (y + ![1, 1, 0, 1])) = 0 := by
    intro w hw; induction hw using Submodule.span_induction with
    | mem z hz =>
      intro y; rcases hz with rfl | rfl | rfl
      · simpa using ex23_cond3_counterexample_gens (e 0) (by simp [e]) y
      · simpa using ex23_cond3_counterexample_gens (e 1) (by simp [e]) y
      · simpa using ex23_cond3_counterexample_gens (e 2 + e 3) (by simp [e]) y
    | zero => intro y; simp
    | add w₁ w₂ _ _ ih₁ ih₂ =>
      intro y; simp only [map_add, Prod.fst_add, add_dotProduct]
      rw [(ih₁ y).1, (ih₂ y).1, (ih₁ y).2, (ih₂ y).2, add_zero]; exact ⟨rfl, rfl⟩
    | smul c w _ ih =>
      intro y; simp only [map_smul]
      change (c • ((equalBlockEquiv 4).symm w).1) ⬝ᵥ _ = 0 ∧
        (c • ((equalBlockEquiv 4).symm w).1) ⬝ᵥ _ = 0
      rw [smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul, (ih y).1, (ih y).2, mul_zero]
      exact ⟨rfl, rfl⟩
  exact hfst u hu ((equalBlockEquiv 4).symm x).2

private lemma concat4_mm_coset_isMSubspace {W : Submodule (ZMod 2) (Fin 10 → ZMod 2)}
    (f₁ f₂ f₃ f₄ : (Fin 8 → ZMod 2) → ZMod 2) (hWM : IsMSubspace (concat4 f₁ f₂ f₃ f₄) W) :
    let U := Submodule.map (catFst W) (LinearMap.ker (catSnd W))
    Module.finrank (ZMod 2) U = Module.finrank (ZMod 2) (LinearMap.ker (catSnd W)) ∧
      Submodule.map (embedFirstN 8) U ≤ W ∧
      IsMSubspace f₁ U ∧ IsMSubspace f₂ U ∧ IsMSubspace f₃ U ∧ IsMSubspace f₄ U := by
  dsimp only
  let U := Submodule.map (catFst W) (LinearMap.ker (catSnd W))
  have hU_emb : Submodule.map (embedFirstN 8) U ≤ W := by
    rintro z ⟨x, ⟨w, hwker, rfl⟩, rfl⟩
    have hw2 : (splitLastTwo 8 w.1).2 = (0, 0) := hwker
    rw [embedFirstN_apply]
    change (splitLastTwo 8).symm ((splitLastTwo 8 w.1).1, 0, 0) ∈ W
    rw [← hw2, (splitLastTwo 8).symm_apply_apply]; exact w.2
  rw [isMSubspace_iff_apply] at hWM
  have hcoset : ∀ (y₁ y₂ : ZMod 2) (g : (Fin 8 → ZMod 2) → ZMod 2),
      (∀ u, concat4 f₁ f₂ f₃ f₄ ((splitLastTwo 8).symm (u, y₁, y₂)) = g u) →
      IsMSubspace g U := fun y₁ y₂ g hg ↦ by
    rw [isMSubspace_iff_apply]; intro a ha b hb x
    have h0 := hWM (embedFirstN 8 a) (hU_emb ⟨a, ha, rfl⟩) (embedFirstN 8 b)
      (hU_emb ⟨b, hb, rfl⟩) ((splitLastTwo 8).symm (x, y₁, y₂))
    rw [secondDeriv_apply] at h0 ⊢
    simp only [embedFirstN_apply, ← map_add, Prod.mk_add_mk, add_zero, hg] at h0; exact h0
  exact ⟨finrank_map_fst_ker_equiv (splitLastTwo 8) W, hU_emb,
    hcoset 0 0 f₁ (concat4_symm_zero_zero _ _ _ _),
    hcoset 0 1 f₂ (concat4_symm_zero_one _ _ _ _),
    hcoset 1 0 f₃ (concat4_symm_one_zero _ _ _ _),
    hcoset 1 1 f₄ (concat4_symm_one_one _ _ _ _)⟩

private lemma deriv_pair_eq_zero_of_concat4_secondDeriv {f₁ f₂ f₃ f₄ : (Fin 8 → ZMod 2) → ZMod 2}
    {W : Submodule (ZMod 2) (Fin 10 → ZMod 2)} (hWM : IsMSubspace (concat4 f₁ f₂ f₃ f₄) W)
    {u v : Fin 8 → ZMod 2} {c₁ c₂ : ZMod 2}
    (huW : embedFirstN 8 u ∈ W) (hwW : (splitLastTwo 8).symm (v, c₁, c₂) ∈ W) :
    (c₁ = 0 ∧ c₂ = 1 → ∀ x : Fin 8 → ZMod 2,
      firstDeriv u f₁ x + firstDeriv u f₂ (x + v) = 0 ∧
        firstDeriv u f₃ x + firstDeriv u f₄ (x + v) = 0) ∧
    (c₁ = 1 ∧ c₂ = 0 → ∀ x : Fin 8 → ZMod 2, firstDeriv u f₁ x + firstDeriv u f₃ (x + v) = 0) ∧
    (c₁ = 1 ∧ c₂ = 1 → ∀ x : Fin 8 → ZMod 2, firstDeriv u f₁ x + firstDeriv u f₄ (x + v) = 0) := by
  rw [isMSubspace_iff_apply] at hWM
  have hvan : ∀ (x : Fin 8 → ZMod 2) (y₁ y₂ : ZMod 2),
      concat4 f₁ f₂ f₃ f₄ ((splitLastTwo 8).symm (x + v + u, y₁ + c₁, y₂ + c₂)) +
        concat4 f₁ f₂ f₃ f₄ ((splitLastTwo 8).symm (x + u, y₁, y₂)) +
        concat4 f₁ f₂ f₃ f₄ ((splitLastTwo 8).symm (x + v, y₁ + c₁, y₂ + c₂)) +
        concat4 f₁ f₂ f₃ f₄ ((splitLastTwo 8).symm (x, y₁, y₂)) = 0 := fun x y₁ y₂ ↦ by
    have h0 := hWM (embedFirstN 8 u) huW ((splitLastTwo 8).symm (v, c₁, c₂)) hwW
      ((splitLastTwo 8).symm (x, y₁, y₂))
    rw [embedFirstN_apply, secondDeriv_apply] at h0
    simpa only [← map_add, Prod.mk_add_mk, add_zero, zero_add] using h0
  have hre : ∀ a b c d : ZMod 2, (b + a) + (d + c) = d + b + c + a := fun _ _ _ _ ↦ by ring
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨rfl, rfl⟩ x; refine ⟨?_, ?_⟩
    · have h0 := hvan x 0 0
      simp only [add_zero, zero_add, concat4_symm_zero_zero, concat4_symm_zero_one] at h0
      rwa [firstDeriv_apply, firstDeriv_apply, hre]
    · have h0 := hvan x 1 0
      simp only [add_zero, zero_add, concat4_symm_one_zero, concat4_symm_one_one] at h0
      rwa [firstDeriv_apply, firstDeriv_apply, hre]
  · rintro ⟨rfl, rfl⟩ x; have h0 := hvan x 0 0
    simp only [add_zero, zero_add, concat4_symm_zero_zero, concat4_symm_one_zero] at h0
    rwa [firstDeriv_apply, firstDeriv_apply, hre]
  · rintro ⟨rfl, rfl⟩ x; have h0 := hvan x 0 0
    simp only [zero_add, concat4_symm_zero_zero, concat4_symm_one_one] at h0
    rwa [firstDeriv_apply, firstDeriv_apply, hre]

private lemma ex23_no_shift_pi1_eq_pi234 :
    ∀ v₂ : Fin 4 → ZMod 2,
      (ex23Pi1Fun 0 ≠ ex23Pi2Fun (0 + v₂) ∨
        ex23Pi1Fun ![0, 0, 0, 1] ≠ ex23Pi2Fun (![0, 0, 0, 1] + v₂)) ∧
      (ex23Pi1Fun 0 ≠ ex23Pi3Fun (0 + v₂) ∨
        ex23Pi1Fun ![0, 0, 1, 0] ≠ ex23Pi3Fun (![0, 0, 1, 0] + v₂)) ∧
      (ex23Pi1Fun 0 ≠ ex23Pi4Fun (0 + v₂) ∨
        ex23Pi1Fun ![0, 0, 0, 1] ≠ ex23Pi4Fun (![0, 0, 0, 1] + v₂)) := by decide

private lemma ex23_pi1_pi2_shift_two_indep :
    ∀ v₂ : Fin 4 → ZMod 2,
      let u₀ := ex23Pi1Fun 0 + ex23Pi2Fun (0 + v₂)
      let u₁ := ex23Pi1Fun ![0, 0, 0, 1] + ex23Pi2Fun (![0, 0, 0, 1] + v₂)
      let u₂ := ex23Pi1Fun ![0, 0, 1, 0] + ex23Pi2Fun (![0, 0, 1, 0] + v₂)
      (u₀ ≠ 0 ∧ u₁ ≠ 0 ∧ u₀ ≠ u₁) ∨ (u₀ ≠ 0 ∧ u₂ ≠ 0 ∧ u₀ ≠ u₂) ∨
        (u₁ ≠ 0 ∧ u₂ ≠ 0 ∧ u₁ ≠ u₂) := by decide

private lemma ex23_orth_pi1_pi2_shift_card_le_four (v₂ : Fin 4 → ZMod 2) :
    (Finset.univ.filter fun u₁ : Fin 4 → ZMod 2 ↦
      ∀ y : Fin 4 → ZMod 2, dotProduct u₁ (ex23Pi1Fun y + ex23Pi2Fun (y + v₂)) = 0).card ≤ 4 := by
  have hind := ex23_pi1_pi2_shift_two_indep v₂
  dsimp only at hind
  rcases hind with ⟨h0, h1, h01⟩ | ⟨h0, h2, h02⟩ | ⟨h1, h2, h12⟩
  · refine (Finset.card_le_card fun u₁ hu₁ ↦ ?_).trans (card_orth_pair_le_four h0 h1 h01)
    have hf := (Finset.mem_filter.mp hu₁).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf 0, hf ![0, 0, 0, 1]⟩
  · refine (Finset.card_le_card fun u₁ hu₁ ↦ ?_).trans (card_orth_pair_le_four h0 h2 h02)
    have hf := (Finset.mem_filter.mp hu₁).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf 0, hf ![0, 0, 1, 0]⟩
  · refine (Finset.card_le_card fun u₁ hu₁ ↦ ?_).trans (card_orth_pair_le_four h1 h2 h12)
    have hf := (Finset.mem_filter.mp hu₁).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf ![0, 0, 0, 1], hf ![0, 0, 1, 0]⟩

private def ex23CommonKerFilter (a₂ : Fin 4 → ZMod 2) : Finset (Fin 4 → ZMod 2) :=
  Finset.univ.filter fun b₁ : Fin 4 → ZMod 2 ↦
    (∀ y : Fin 4 → ZMod 2, dotProduct b₁ (firstDeriv a₂ ex23Pi1Fun y) = 0) ∧
    (∀ y : Fin 4 → ZMod 2, dotProduct b₁ (firstDeriv a₂ ex23Pi2Fun y) = 0) ∧
    (∀ y : Fin 4 → ZMod 2, dotProduct b₁ (firstDeriv a₂ ex23Pi3Fun y) = 0) ∧
    (∀ y : Fin 4 → ZMod 2, dotProduct b₁ (firstDeriv a₂ ex23Pi4Fun y) = 0)

private def ex23SmallKerFilter (a₂ : Fin 4 → ZMod 2) : Finset (Fin 4 → ZMod 2) :=
  Finset.univ.filter fun b₁ : Fin 4 → ZMod 2 ↦
    dotProduct b₁ (firstDeriv a₂ ex23Pi1Fun 0) = 0 ∧
    dotProduct b₁ (firstDeriv a₂ ex23Pi1Fun ![1, 0, 0, 0]) = 0 ∧
    dotProduct b₁ (firstDeriv a₂ ex23Pi2Fun 0) = 0 ∧
    dotProduct b₁ (firstDeriv a₂ ex23Pi3Fun 0) = 0

private lemma ex23_smallKerFilter_lt_four_zero :
    ∀ x₁ x₂ x₃ : ZMod 2,
      let a₂ : Fin 4 → ZMod 2 := ![0, x₁, x₂, x₃]
      a₂ ≠ 0 → a₂ ≠ ![0, 1, 0, 1] → (ex23SmallKerFilter a₂).card < 4 := by decide

private lemma ex23_smallKerFilter_lt_four_one :
    ∀ x₁ x₂ x₃ : ZMod 2,
      let a₂ : Fin 4 → ZMod 2 := ![1, x₁, x₂, x₃]
      a₂ ≠ ![1, 1, 1, 1] → (ex23SmallKerFilter a₂).card < 4 := by decide

private lemma ex23_commonKerFilter_ge_four_cases (a₂ : Fin 4 → ZMod 2) (ha : a₂ ≠ 0)
    (hcard : 4 ≤ (ex23CommonKerFilter a₂).card) :
    a₂ = ![0, 1, 0, 1] ∨ a₂ = ![1, 1, 1, 1] := by
  by_contra hnot
  push Not at hnot
  have hsub : ex23CommonKerFilter a₂ ⊆ ex23SmallKerFilter a₂ := fun b₁ hb₁ ↦ by
    have ⟨h1, h2, h3, _⟩ := (Finset.mem_filter.mp hb₁).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1 0, h1 ![1, 0, 0, 0], h2 0, h3 0⟩
  have hle : (ex23CommonKerFilter a₂).card ≤ (ex23SmallKerFilter a₂).card :=
    Finset.card_le_card hsub
  rcases (by decide : ∀ t : ZMod 2, t = 0 ∨ t = 1) (a₂ 0) with h0 | h1
  · have ha0 : a₂ = ![0, a₂ 1, a₂ 2, a₂ 3] := by ext i; fin_cases i <;> simp [h0]
    have hlt := ex23_smallKerFilter_lt_four_zero (a₂ 1) (a₂ 2) (a₂ 3)
      (fun heq ↦ ha (ha0.trans heq)) (fun heq ↦ hnot.1 (ha0.trans heq))
    rw [← ha0] at hlt; omega
  · have ha1 : a₂ = ![1, a₂ 1, a₂ 2, a₂ 3] := by ext i; fin_cases i <;> simp [h1]
    have hlt := ex23_smallKerFilter_lt_four_one (a₂ 1) (a₂ 2) (a₂ 3)
      (fun heq ↦ hnot.2 (ha1.trans heq))
    rw [← ha1] at hlt; omega

private lemma ex23_kerFilter_1111_mem :
    ∀ b₁ ∈ ({0, ![1, 1, 0, 0], ![0, 0, 1, 1], ![1, 1, 1, 1]} : Finset (Fin 4 → ZMod 2)),
      ∀ y : Fin 4 → ZMod 2,
        dotProduct b₁ (firstDeriv ![1, 1, 1, 1] ex23Pi1Fun y) = 0 ∧
        dotProduct b₁ (firstDeriv ![1, 1, 1, 1] ex23Pi2Fun y) = 0 ∧
        dotProduct b₁ (firstDeriv ![1, 1, 1, 1] ex23Pi3Fun y) = 0 ∧
        dotProduct b₁ (firstDeriv ![1, 1, 1, 1] ex23Pi4Fun y) = 0 := by decide

private lemma ex23_kerFilter_1111_sub :
    ∀ b₁ : Fin 4 → ZMod 2,
      dotProduct b₁ (firstDeriv ![1, 1, 1, 1] ex23Pi1Fun 0) = 0 →
      dotProduct b₁ (firstDeriv ![1, 1, 1, 1] ex23Pi1Fun ![1, 0, 0, 0]) = 0 →
      b₁ ∈ ({0, ![1, 1, 0, 0], ![0, 0, 1, 1], ![1, 1, 1, 1]} : Finset (Fin 4 → ZMod 2)) := by
  decide

private lemma ex23_kerFilter_1111 :
    ex23CommonKerFilter ![1, 1, 1, 1] = {0, ![1, 1, 0, 0], ![0, 0, 1, 1], ![1, 1, 1, 1]} := by
  ext b₁
  refine ⟨fun hb₁ ↦ ?_, fun hb₁ ↦ ?_⟩
  · have h := (Finset.mem_filter.mp hb₁).2.1
    exact ex23_kerFilter_1111_sub b₁ (h 0) (h ![1, 0, 0, 0])
  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      fun y ↦ (ex23_kerFilter_1111_mem b₁ hb₁ y).1,
      fun y ↦ (ex23_kerFilter_1111_mem b₁ hb₁ y).2.1,
      fun y ↦ (ex23_kerFilter_1111_mem b₁ hb₁ y).2.2.1,
      fun y ↦ (ex23_kerFilter_1111_mem b₁ hb₁ y).2.2.2⟩

private lemma ex23_kerFilter_0101_mem :
    ∀ b₁ ∈ ({0, ![0, 1, 1, 0], ![1, 0, 0, 1], ![1, 1, 1, 1]} : Finset (Fin 4 → ZMod 2)),
      ∀ y : Fin 4 → ZMod 2,
        dotProduct b₁ (firstDeriv ![0, 1, 0, 1] ex23Pi1Fun y) = 0 ∧
        dotProduct b₁ (firstDeriv ![0, 1, 0, 1] ex23Pi2Fun y) = 0 ∧
        dotProduct b₁ (firstDeriv ![0, 1, 0, 1] ex23Pi3Fun y) = 0 ∧
        dotProduct b₁ (firstDeriv ![0, 1, 0, 1] ex23Pi4Fun y) = 0 := by decide

private lemma ex23_kerFilter_0101_sub :
    ∀ b₁ : Fin 4 → ZMod 2,
      dotProduct b₁ (firstDeriv ![0, 1, 0, 1] ex23Pi1Fun 0) = 0 →
      dotProduct b₁ (firstDeriv ![0, 1, 0, 1] ex23Pi1Fun ![1, 0, 0, 0]) = 0 →
      b₁ ∈ ({0, ![0, 1, 1, 0], ![1, 0, 0, 1], ![1, 1, 1, 1]} : Finset (Fin 4 → ZMod 2)) := by
  decide

private lemma ex23_kerFilter_0101 :
    ex23CommonKerFilter ![0, 1, 0, 1] = {0, ![0, 1, 1, 0], ![1, 0, 0, 1], ![1, 1, 1, 1]} := by
  ext b₁
  refine ⟨fun hb₁ ↦ ?_, fun hb₁ ↦ ?_⟩
  · have h := (Finset.mem_filter.mp hb₁).2.1
    exact ex23_kerFilter_0101_sub b₁ (h 0) (h ![1, 0, 0, 0])
  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      fun y ↦ (ex23_kerFilter_0101_mem b₁ hb₁ y).1,
      fun y ↦ (ex23_kerFilter_0101_mem b₁ hb₁ y).2.1,
      fun y ↦ (ex23_kerFilter_0101_mem b₁ hb₁ y).2.2.1,
      fun y ↦ (ex23_kerFilter_0101_mem b₁ hb₁ y).2.2.2⟩

private lemma ex23_no_v2_for_1111 :
    ∀ v₂ : Fin 4 → ZMod 2,
      ∃ b₁ ∈ ({![1, 1, 0, 0], ![0, 0, 1, 1], ![1, 1, 1, 1]} : Finset (Fin 4 → ZMod 2)),
      ∃ y ∈ ({0, ![1, 0, 0, 0], ![0, 1, 0, 0]} : Finset (Fin 4 → ZMod 2)),
        dotProduct b₁ (ex23Pi1Fun y + ex23Pi2Fun (y + v₂)) ≠ 0 := by decide

private lemma ex23_v2_cases_for_0101 :
    ∀ v₂ : Fin 4 → ZMod 2,
      (∀ b₁ ∈ ({![0, 1, 1, 0], ![1, 0, 0, 1], ![1, 1, 1, 1]} : Finset (Fin 4 → ZMod 2)),
        ∀ y ∈ ({0, ![1, 0, 0, 0]} : Finset (Fin 4 → ZMod 2)),
          dotProduct b₁ (ex23Pi1Fun y + ex23Pi2Fun (y + v₂)) = 0) →
      v₂ = ![1, 0, 1, 1] ∨ v₂ = ![1, 1, 1, 0] := by decide

private lemma ex23_firstDeriv_0101_ne_shifts :
    (∃ y : Fin 4 → ZMod 2,
      firstDeriv ![0, 1, 0, 1] ex23Pi1Fun y ≠
        firstDeriv ![0, 1, 0, 1] ex23Pi2Fun (y + ![1, 0, 1, 1])) ∧
    (∃ y : Fin 4 → ZMod 2,
      firstDeriv ![0, 1, 0, 1] ex23Pi1Fun y ≠
        firstDeriv ![0, 1, 0, 1] ex23Pi2Fun (y + ![1, 1, 1, 0])) := by decide

private lemma firstDeriv_mm_apply {m : ℕ} (π : (Fin m → ZMod 2) → (Fin m → ZMod 2))
    (h : (Fin m → ZMod 2) → ZMod 2) (a₁ a₂ x₁ y : Fin m → ZMod 2) :
    firstDeriv (equalBlockEquiv m (a₁, a₂)) (equalMMForm π h) (equalBlockEquiv m (x₁, y)) =
      dotProduct x₁ (firstDeriv a₂ π y) + (dotProduct a₁ (π (y + a₂)) + firstDeriv a₂ h y) := by
  rw [firstDeriv_apply, ← map_add, Prod.mk_add_mk, equalMMForm_equalBlockEquiv,
    equalMMForm_equalBlockEquiv, add_dotProduct, firstDeriv_apply, firstDeriv_apply,
    dotProduct_add]; ring

private lemma firstDeriv_eq_of_mm_deriv_pair_eq_zero
    {πa πb : (Fin 4 → ZMod 2) → (Fin 4 → ZMod 2)} {ha hb : (Fin 4 → ZMod 2) → ZMod 2}
    {a₁ a₂ v₁ v₂ : Fin 4 → ZMod 2}
    (h : ∀ x : Fin 8 → ZMod 2,
      firstDeriv (equalBlockEquiv 4 (a₁, a₂)) (equalMMForm πa ha) x +
        firstDeriv (equalBlockEquiv 4 (a₁, a₂)) (equalMMForm πb hb)
          (x + equalBlockEquiv 4 (v₁, v₂)) = 0)
    (y : Fin 4 → ZMod 2) : firstDeriv a₂ πa y = firstDeriv a₂ πb (y + v₂) := by
  have heval : ∀ x₁ : Fin 4 → ZMod 2,
      dotProduct x₁ (firstDeriv a₂ πa y + firstDeriv a₂ πb (y + v₂)) +
        ((dotProduct a₁ (πa (y + a₂)) + firstDeriv a₂ ha y) +
          (dotProduct v₁ (firstDeriv a₂ πb (y + v₂)) +
            (dotProduct a₁ (πb (y + v₂ + a₂)) + firstDeriv a₂ hb (y + v₂)))) = 0 := fun x₁ ↦ by
    have hx := h (equalBlockEquiv 4 (x₁, y))
    rw [← map_add, Prod.mk_add_mk, firstDeriv_mm_apply, firstDeriv_mm_apply, add_dotProduct] at hx
    rw [dotProduct_add, ← hx]; ring
  have hC : (dotProduct a₁ (πa (y + a₂)) + firstDeriv a₂ ha y) +
      (dotProduct v₁ (firstDeriv a₂ πb (y + v₂)) +
        (dotProduct a₁ (πb (y + v₂ + a₂)) + firstDeriv a₂ hb (y + v₂))) = 0 := by
    have h0 := heval 0; simpa only [zero_dotProduct, zero_add] using h0
  rw [← zmod2_add_eq_zero_iff]; ext i
  have hi := heval (Pi.single i 1); rw [hC, add_zero] at hi
  simpa [dotProduct, Pi.single_apply] using hi

/-- The bent 10-variable 4-concatenation $f_1 \mathbin{\|} f_2 \mathbin{\|} f_3 \mathbin{\|} f_4$
of Example 1 lies outside the completed Maiorana–McFarland class $\mathcal{M}^{\#}$. -/
theorem example23_not_mem_mmCompletedClass :
    concat4 (equalMMForm ex23Pi1 ex23H1) (equalMMForm ex23Pi2 ex23H2)
      (equalMMForm ex23Pi3 ex23H3) (equalMMForm ex23Pi4 ex23H4) ∉ mmCompletedClass 5 := by
  intro hfMM
  let f₁ := equalMMForm ex23Pi1 ex23H1; let f₂ := equalMMForm ex23Pi2 ex23H2
  let f₃ := equalMMForm ex23Pi3 ex23H3; let f₄ := equalMMForm ex23Pi4 ex23H4
  rcases (dillon_criterion_mmCompletedClass example23_hasAm_and_bent.2.2).mp hfMM with
    ⟨W, hWdim, hWM⟩
  have hr_le : Module.finrank (ZMod 2) (LinearMap.range (catSnd W)) ≤ 2 :=
    (Submodule.finrank_le _).trans_eq (by rw [Module.finrank_prod, Module.finrank_self])
  rcases (by omega : Module.finrank (ZMod 2) (LinearMap.range (catSnd W)) = 0 ∨
      Module.finrank (ZMod 2) (LinearMap.range (catSnd W)) = 1 ∨
      Module.finrank (ZMod 2) (LinearMap.range (catSnd W)) = 2) with hr0 | hr1 | hr2
  · have hrange_bot : LinearMap.range (catSnd W) = ⊥ := Submodule.finrank_eq_zero.mp hr0
    have hall0 : ∀ w : W, catSnd W w = 0 := fun w ↦ by
      have : catSnd W w ∈ (⊥ : Submodule (ZMod 2) (ZMod 2 × ZMod 2)) := by
        rw [← hrange_bot]; exact ⟨w, rfl⟩
      simpa using this
    have hinj : Function.Injective (catFst W) := fun p₁ p₂ hp ↦ Subtype.ext <|
      (splitLastTwo 8).injective (Prod.ext hp ((hall0 p₁).trans (hall0 p₂).symm))
    have hUbig_dim : Module.finrank (ZMod 2) (LinearMap.range (catFst W)) = 5 := by
      have hrt := LinearMap.finrank_range_add_finrank_ker (catFst W)
      rwa [LinearMap.ker_eq_bot.mpr hinj, finrank_bot, add_zero, hWdim] at hrt
    have hUbig_M : IsMSubspace f₁ (LinearMap.range (catFst W)) := by
      rw [isMSubspace_iff_apply] at hWM ⊢; rintro a ⟨w₁, rfl⟩ b ⟨w₂, rfl⟩ x
      have hws : ∀ w : W, w.1 = (splitLastTwo 8).symm (catFst W w, 0, 0) := fun w ↦
        (splitLastTwo 8).injective
          (by rw [LinearEquiv.apply_symm_apply]; exact Prod.ext rfl (hall0 w))
      have h0 := hWM w₁.1 w₁.2 w₂.1 w₂.2 ((splitLastTwo 8).symm (x, 0, 0))
      rw [hws w₁, hws w₂, secondDeriv_apply] at h0
      simp only [← map_add, Prod.mk_add_mk, add_zero, concat4_symm_zero_zero] at h0
      rwa [secondDeriv_apply]
    have hle := finrank_le_of_isBentZMod2_of_isMSubspace
      ((isBentZMod2_equalMMForm_iff ex23Pi1 ex23H1).mpr ex23Pi1.bijective) hUbig_M
    change Module.finrank (ZMod 2) (LinearMap.range (catFst W)) ≤ 4 at hle; omega
  · have hker_dim : Module.finrank (ZMod 2) (LinearMap.ker (catSnd W)) = 4 := by
      have hrt := LinearMap.finrank_range_add_finrank_ker (catSnd W); rw [hr1, hWdim] at hrt; omega
    obtain ⟨hU_dim, hU_emb, hUM₁, hUM₂, hUM₃, hUM₄⟩ := concat4_mm_coset_isMSubspace f₁ f₂ f₃ f₄ hWM
    rw [hker_dim] at hU_dim
    let U := Submodule.map (catFst W) (LinearMap.ker (catSnd W))
    have hU_eq : U = canonicalEqualMSubspace 4 :=
      remark25_unique_canonical_mSubspace.2.2.2.2.2 U hU_dim hUM₁ hUM₂ hUM₃ hUM₄
    have hne_bot : LinearMap.range (catSnd W) ≠ ⊥ := fun hbot ↦ by
      rw [hbot, finrank_bot] at hr1; omega
    obtain ⟨_, ⟨w, hw_eq_p⟩, hw_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
    have hw_ne' : catSnd W w ≠ 0 := fun h0 ↦ hw_ne (hw_eq_p.symm.trans h0)
    set v : Fin 8 → ZMod 2 := (splitLastTwo 8 w.1).1
    set c₁ : ZMod 2 := (catSnd W w).1; set c₂ : ZMod 2 := (catSnd W w).2
    have hw_eq : w.1 = (splitLastTwo 8).symm (v, c₁, c₂) :=
      ((splitLastTwo 8).symm_apply_apply w.1).symm
    have hderiv_pair := fun (u : Fin 8 → ZMod 2) (hu : u ∈ U) ↦
      deriv_pair_eq_zero_of_concat4_secondDeriv hWM (hU_emb ⟨u, hu, rfl⟩) (hw_eq ▸ w.2)
    set v₁ := ((equalBlockEquiv 4).symm v).1; set v₂ := ((equalBlockEquiv 4).symm v).2
    have hv_eq : v = equalBlockEquiv 4 (v₁, v₂) := ((equalBlockEquiv 4).apply_symm_apply v).symm
    have hcan : ∀ u₁ : Fin 4 → ZMod 2, equalBlockEquiv 4 (u₁, 0) ∈ U := fun u₁ ↦ by
      rw [hU_eq, equalBlockEquiv_mem_canonicalEqualMSubspace_iff]
    have hkill : ∀ (πb : Equiv.Perm (Fin 4 → ZMod 2)) (πbf : (Fin 4 → ZMod 2) → (Fin 4 → ZMod 2))
        (hb : (Fin 4 → ZMod 2) → ZMod 2), ⇑πb = πbf →
        (∀ u₁ : Fin 4 → ZMod 2, ∀ x : Fin 8 → ZMod 2,
          firstDeriv (equalBlockEquiv 4 (u₁, 0)) f₁ x +
            firstDeriv (equalBlockEquiv 4 (u₁, 0)) (equalMMForm πb hb) (x + v) = 0) →
        ∀ y : Fin 4 → ZMod 2, ex23Pi1Fun y = πbf (y + v₂) := fun πb πbf hb hcoe hpair y ↦ by
      ext i; have h0 := hpair (Pi.single i 1) (equalBlockEquiv 4 (0, y))
      have hcoe1 : (⇑ex23Pi1 : (Fin 4 → ZMod 2) → (Fin 4 → ZMod 2)) = ex23Pi1Fun := rfl
      rw [hv_eq, firstDeriv_mm_pair_canonical, hcoe, hcoe1] at h0
      simp only [dotProduct, Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte, Pi.add_apply] at h0
      exact (zmod2_add_eq_zero_iff (V := ZMod 2)).mp h0
    rcases (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) c₁ with hc1 | hc1 <;>
      rcases (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) c₂ with hc2 | hc2
    · exact hw_ne' (Prod.ext hc1 hc2)
    · rcases ex23_no_shift_pi1_eq_pi234 v₂ with ⟨h2, _, _⟩
      have hEq := hkill ex23Pi2 ex23Pi2Fun ex23H2 rfl
        (fun u₁ x ↦ ((hderiv_pair _ (hcan u₁)).1 ⟨hc1, hc2⟩ x).1)
      rcases h2 with h0 | h1
      · exact h0 (hEq 0)
      · exact h1 (hEq ![0, 0, 0, 1])
    · rcases ex23_no_shift_pi1_eq_pi234 v₂ with ⟨_, h3, _⟩
      have hEq := hkill ex23Pi3 ex23Pi3Fun ex23H3 rfl
        (fun u₁ x ↦ (hderiv_pair _ (hcan u₁)).2.1 ⟨hc1, hc2⟩ x)
      rcases h3 with h0 | h1
      · exact h0 (hEq 0)
      · exact h1 (hEq ![0, 0, 1, 0])
    · rcases ex23_no_shift_pi1_eq_pi234 v₂ with ⟨_, _, h4⟩
      have hEq := hkill ex23Pi4 ex23Pi4Fun ex23H4 rfl
        (fun u₁ x ↦ (hderiv_pair _ (hcan u₁)).2.2 ⟨hc1, hc2⟩ x)
      rcases h4 with h0 | h1
      · exact h0 (hEq 0)
      · exact h1 (hEq ![0, 0, 0, 1])
  · have hrange_top : LinearMap.range (catSnd W) = ⊤ :=
      Submodule.eq_top_of_finrank_eq (by rw [hr2, Module.finrank_prod, Module.finrank_self])
    obtain ⟨w, hw01⟩ : (0, (1 : ZMod 2)) ∈ LinearMap.range (catSnd W) := by rw [hrange_top]; trivial
    set v : Fin 8 → ZMod 2 := (splitLastTwo 8 w.1).1
    have hw_eq : (splitLastTwo 8).symm (v, 0, 1) ∈ W := by
      have hw1 : w.1 = (splitLastTwo 8).symm (v, 0, 1) :=
        (splitLastTwo 8).injective (by rw [LinearEquiv.apply_symm_apply]; exact Prod.ext rfl hw01)
      rw [← hw1]; exact w.2
    obtain ⟨V, hVdim, hVW, hVf₁, hVf₂, hVf₃, hVf₄⟩ :=
      exists_common_isMSubspace_of_concat4 (m := 4) (by decide) hWdim hWM
    have hderiv12 : ∀ u ∈ V, ∀ x : Fin 8 → ZMod 2,
        firstDeriv u f₁ x + firstDeriv u f₂ (x + v) = 0 :=
      fun u hu x ↦ ((deriv_pair_eq_zero_of_concat4_secondDeriv hWM (hVW ⟨u, hu, rfl⟩) hw_eq).1
        ⟨rfl, rfl⟩ x).1
    set v₁ := ((equalBlockEquiv 4).symm v).1; set v₂ := ((equalBlockEquiv 4).symm v).2
    have hv_eq : v = equalBlockEquiv 4 (v₁, v₂) := ((equalBlockEquiv 4).apply_symm_apply v).symm
    have hp2_le := ex23_finrank_range_proj2_le_one hVf₁
    rcases (by omega : Module.finrank (ZMod 2) (LinearMap.range (mmSnd V)) = 0 ∨
        Module.finrank (ZMod 2) (LinearMap.range (mmSnd V)) = 1) with hp20 | hp21
    · have hp2_bot : LinearMap.range (mmSnd V) = ⊥ := Submodule.finrank_eq_zero.mp hp20
      have hp2_zero : ∀ u : V, mmSnd V u = 0 := fun u ↦ by
        have : mmSnd V u ∈ (⊥ : Submodule (ZMod 2) (Fin 4 → ZMod 2)) := by
          rw [← hp2_bot]; exact ⟨u, rfl⟩
        simpa using this
      have hinj : Function.Injective (mmFst V) := fun p₁ p₂ hp ↦ Subtype.ext <|
        (equalBlockEquiv 4).symm.injective (Prod.ext hp ((hp2_zero p₁).trans (hp2_zero p₂).symm))
      have hV₁_dim : Module.finrank (ZMod 2) (LinearMap.range (mmFst V)) = 3 := by
        have hrt := LinearMap.finrank_range_add_finrank_ker (mmFst V)
        rwa [LinearMap.ker_eq_bot.mpr hinj, finrank_bot, add_zero, hVdim] at hrt
      let S := Finset.univ.filter fun u₁ : Fin 4 → ZMod 2 ↦
        ∀ y : Fin 4 → ZMod 2, dotProduct u₁ (ex23Pi1Fun y + ex23Pi2Fun (y + v₂)) = 0
      have hsub : ∀ u₁ ∈ LinearMap.range (mmFst V), u₁ ∈ S := by
        rintro _ ⟨u, rfl⟩; refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun y ↦ ?_⟩
        have hu_eq : u.1 = equalBlockEquiv 4 (mmFst V u, 0) :=
          (equalBlockEquiv 4).symm.injective
            (by rw [LinearEquiv.symm_apply_apply]; exact Prod.ext rfl (hp2_zero u))
        have h0 := hderiv12 u.1 u.2 (equalBlockEquiv 4 (0, y))
        rwa [hu_eq, hv_eq, firstDeriv_mm_pair_canonical] at h0
      have hle_card := card_le_filter_of_sub hsub; rw [hV₁_dim] at hle_card
      have hS_le := ex23_orth_pi1_pi2_shift_card_le_four v₂
      dsimp only [S] at hle_card; omega
    · have hker2 : Module.finrank (ZMod 2) (LinearMap.ker (mmSnd V)) = 2 := by
        have hrt := LinearMap.finrank_range_add_finrank_ker (mmSnd V)
        rw [hp21, hVdim] at hrt; omega
      let V₁ := Submodule.map (mmFst V) (LinearMap.ker (mmSnd V))
      have hV₁_dim : Module.finrank (ZMod 2) V₁ = 2 :=
        (finrank_map_fst_ker_equiv (equalBlockEquiv 4).symm V).trans hker2
      let _ : Fintype V₁ := Fintype.ofFinite V₁
      have hV₁_card : Fintype.card V₁ = 4 := by
        rw [Module.card_eq_pow_finrank (K := ZMod 2) (V := V₁), ZMod.card, hV₁_dim]; norm_num
      have hne_bot : LinearMap.range (mmSnd V) ≠ ⊥ := fun hbot ↦ by
        rw [hbot, finrank_bot] at hp21; omega
      obtain ⟨_, ⟨u₀, hu₀_eq⟩, hu₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
      have ha₂_ne : mmSnd V u₀ ≠ 0 := fun h0 ↦ hu₀_ne (hu₀_eq.symm.trans h0)
      set a₂ := mmSnd V u₀
      have hpart : ∀ (π : Equiv.Perm (Fin 4 → ZMod 2)) (πf : (Fin 4 → ZMod 2) → (Fin 4 → ZMod 2))
          (h : (Fin 4 → ZMod 2) → ZMod 2) (w : LinearMap.ker (mmSnd V)), ⇑π = πf →
          IsMSubspace (equalMMForm π h) V →
          ∀ y : Fin 4 → ZMod 2,
            dotProduct ((equalBlockEquiv 4).symm w.1.1).1 (firstDeriv a₂ πf y) = 0 := by
        rintro π πf h w rfl hVM y
        have hp := mm_secondDeriv_zero_part hVM w.1.2 u₀.2 y
        have hw2 : ((equalBlockEquiv 4).symm w.1.1).2 = 0 := w.2
        have ha2_eq : ((equalBlockEquiv 4).symm u₀.1).2 = a₂ := rfl
        rw [ha2_eq] at hp
        simpa only [hw2, add_zero, firstDeriv_zero, Pi.zero_apply, dotProduct_zero,
          secondDeriv_zero_left] using hp
      let V₁Set : Finset (Fin 4 → ZMod 2) := Finset.univ.image (fun b₁ : V₁ ↦ (b₁ : Fin 4 → ZMod 2))
      have hV₁Set_sub : V₁Set ⊆ ex23CommonKerFilter a₂ := by
        rintro b₁ hb₁; rcases Finset.mem_image.mp hb₁ with ⟨⟨b₁, ⟨w, hwker, rfl⟩⟩, _, rfl⟩
        rw [ex23CommonKerFilter, Finset.mem_filter]
        exact ⟨Finset.mem_univ _, hpart ex23Pi1 ex23Pi1Fun ex23H1 ⟨w, hwker⟩ rfl hVf₁,
          hpart ex23Pi2 ex23Pi2Fun ex23H2 ⟨w, hwker⟩ rfl hVf₂,
          hpart ex23Pi3 ex23Pi3Fun ex23H3 ⟨w, hwker⟩ rfl hVf₃,
          hpart ex23Pi4 ex23Pi4Fun ex23H4 ⟨w, hwker⟩ rfl hVf₄⟩
      have hV₁Set_card : V₁Set.card = 4 := by
        rw [Finset.card_image_of_injective _ Subtype.coe_injective, Finset.card_univ, hV₁_card]
      have hS_ge4 : 4 ≤ (ex23CommonKerFilter a₂).card := by
        have := Finset.card_le_card hV₁Set_sub; omega
      have hV₁_shift : ∀ b₁ ∈ V₁, ∀ y : Fin 4 → ZMod 2,
          dotProduct b₁ (ex23Pi1Fun y + ex23Pi2Fun (y + v₂)) = 0 := by
        rintro b₁ ⟨w, hwker, rfl⟩ y
        have hw_eq : w.1 = equalBlockEquiv 4 (mmFst V w, 0) :=
          (equalBlockEquiv 4).symm.injective
            (by rw [LinearEquiv.symm_apply_apply]; exact Prod.ext rfl hwker)
        have h0 := hderiv12 w.1 w.2 (equalBlockEquiv 4 (0, y))
        rwa [hw_eq, hv_eq, firstDeriv_mm_pair_canonical] at h0
      rcases ex23_commonKerFilter_ge_four_cases a₂ ha₂_ne hS_ge4 with ha₂_0101 | ha₂_1111
      · have hS_eq : V₁Set = {0, ![0, 1, 1, 0], ![1, 0, 0, 1], ![1, 1, 1, 1]} := by
          apply Finset.eq_of_subset_of_card_le
          · rw [← ex23_kerFilter_0101, ← ha₂_0101]; exact hV₁Set_sub
          · rw [hV₁Set_card]; decide
        have hS_shift : ∀ b₁ ∈ ({![0, 1, 1, 0], ![1, 0, 0, 1], ![1, 1, 1, 1]} :
            Finset (Fin 4 → ZMod 2)), ∀ y ∈ ({0, ![1, 0, 0, 0]} : Finset (Fin 4 → ZMod 2)),
            dotProduct b₁ (ex23Pi1Fun y + ex23Pi2Fun (y + v₂)) = 0 := fun b₁ hb₁ y _ ↦ by
          have hb₁' : b₁ ∈ V₁Set := by rw [hS_eq]; simpa using Or.inr hb₁
          rcases Finset.mem_image.mp hb₁' with ⟨x, _, rfl⟩
          exact hV₁_shift x.1 x.2 y
        have hu₀_eq : u₀.1 =
          equalBlockEquiv 4 (((equalBlockEquiv 4).symm u₀.1).1, ![0, 1, 0, 1]) := by
          rw [← ha₂_0101]; exact ((equalBlockEquiv 4).apply_symm_apply u₀.1).symm
        have hvd : ∀ y : Fin 4 → ZMod 2,
            firstDeriv ![0, 1, 0, 1] ex23Pi1Fun y =
              firstDeriv ![0, 1, 0, 1] ex23Pi2Fun (y + v₂) :=
          firstDeriv_eq_of_mm_deriv_pair_eq_zero (fun x ↦ by
            rw [← hu₀_eq, ← hv_eq]; exact hderiv12 u₀.1 u₀.2 x)
        rcases ex23_v2_cases_for_0101 v₂ hS_shift with hv₂_1 | hv₂_2
        · rcases ex23_firstDeriv_0101_ne_shifts.1 with ⟨y, hy⟩; exact hy (hv₂_1 ▸ hvd y)
        · rcases ex23_firstDeriv_0101_ne_shifts.2 with ⟨y, hy⟩; exact hy (hv₂_2 ▸ hvd y)
      · have hS_eq : V₁Set = {0, ![1, 1, 0, 0], ![0, 0, 1, 1], ![1, 1, 1, 1]} := by
          apply Finset.eq_of_subset_of_card_le
          · rw [← ex23_kerFilter_1111, ← ha₂_1111]; exact hV₁Set_sub
          · rw [hV₁Set_card]; decide
        rcases ex23_no_v2_for_1111 v₂ with ⟨b₁, hb₁, y, _, hy⟩
        have hb₁' : b₁ ∈ V₁Set := by rw [hS_eq]; simpa using Or.inr hb₁
        rcases Finset.mem_image.mp hb₁' with ⟨x, _, rfl⟩
        exact hy (hV₁_shift x.1 x.2 y)

end Remark25AndOutsideMM

/-! ### 3. Remark 2: Recursive Infinite Family from Example 1 -/

section Remark27

/-- Recursive $k$-step piecewise permutation on $\mathbb{F}_2^{4+k}$ from `ex23Pi1`–`ex23Pi4`. -/
def ex23IterPi (i : Fin 4) : (k : ℕ) → Equiv.Perm (Fin (4 + k) → ZMod 2)
  | 0 => ![ex23Pi1, ex23Pi2, ex23Pi3, ex23Pi4] i
  | k + 1 => piecewisePerm (ex23IterPi i k) (ex23IterPi i k)

@[simp, grind =]
lemma ex23IterPi_zero (i : Fin 4) :
    ex23IterPi i 0 = ![ex23Pi1, ex23Pi2, ex23Pi3, ex23Pi4] i := by rfl

@[simp, grind =]
lemma ex23IterPi_succ (i : Fin 4) (k : ℕ) :
    ex23IterPi i (k + 1) = piecewisePerm (ex23IterPi i k) (ex23IterPi i k) := by rfl

/-- Recursive $k$-step piecewise Boolean function on $\mathbb{F}_2^{4+k}$ from
`ex23H1`–`ex23H4`. -/
def ex23IterH (i : Fin 4) : (k : ℕ) → (Fin (4 + k) → ZMod 2) → ZMod 2
  | 0 => ![ex23H1, ex23H2, ex23H3, ex23H4] i
  | k + 1 => piecewiseBoolFun (ex23IterH i k) (ex23IterH i k)

@[simp, grind =]
lemma ex23IterH_zero (i : Fin 4) : ex23IterH i 0 = ![ex23H1, ex23H2, ex23H3, ex23H4] i := by rfl

@[simp, grind =]
lemma ex23IterH_succ (i : Fin 4) (k : ℕ) :
    ex23IterH i (k + 1) = piecewiseBoolFun (ex23IterH i k) (ex23IterH i k) := by rfl

private lemma ex23Iter_am_and_sum (k : ℕ) :
    ∃ hAm : HasAmProperty (ex23IterPi 0 k) (ex23IterPi 1 k) (ex23IterPi 2 k),
      hAm.pi4 = ex23IterPi 3 k ∧
      ∀ y : Fin (4 + k) → ZMod 2,
        ex23IterH 0 k ((ex23IterPi 0 k).symm y) +
          ex23IterH 1 k ((ex23IterPi 1 k).symm y) +
          ex23IterH 2 k ((ex23IterPi 2 k).symm y) +
          ex23IterH 3 k ((ex23IterPi 3 k).symm y) = 1 := by
  induction k with
  | zero =>
    have h23 := example23_hasAm_and_bent
    exact ⟨h23.1, Equiv.ext fun y ↦ h23.1.pi4_apply y, h23.2.1⟩
  | succ k ih =>
    rcases ih with ⟨hAm, hpi4, hsum⟩
    let hAm' := hasAmProperty_piecewisePerm hAm hAm
    have hpi4' : hAm'.pi4 = ex23IterPi 3 (k + 1) := by
      apply Equiv.ext; intro z; rw [hAm'.pi4_apply, ex23IterPi_succ, ← Fin.snoc_init_self z]
      generalize z (Fin.last (4 + k)) = t
      rcases (by decide : ∀ t : ZMod 2, t = 0 ∨ t = 1) t with rfl | rfl
      · simp only [piecewisePerm_apply, piecewiseMap_snoc_zero]; ext i
        refine Fin.lastCases (by simp [CharTwo.add_self_eq_zero]) (fun j ↦ ?_) i
        simp only [Pi.add_apply, Fin.snoc_castSucc]; rw [← hpi4, hAm.pi4_apply]; rfl
      · simp only [piecewisePerm_apply, piecewiseMap_snoc_one]; ext i
        refine Fin.lastCases (by simp [show (1 + 1 + 1 : ZMod 2) = 1 from rfl]) (fun j ↦ ?_) i
        simp only [Pi.add_apply, Fin.snoc_castSucc]; rw [← hpi4, hAm.pi4_apply]; rfl
    refine ⟨hAm', hpi4', fun y ↦ ?_⟩
    have hstep := sum_piecewiseBoolFun_piecewisePerm_symm hAm hAm
      (by simpa only [hpi4] using hsum) (by simpa only [hpi4] using hsum) y
    simpa only [ex23IterPi_succ, ex23IterH_succ, hpi4'] using hstep

/-- Applying Proposition 2 recursively to Example 1 produces, for every $k \in \mathbb{N}$,
permutations `ex23IterPi i k` with $(\mathcal{A}_{4+k})$, Maiorana–McFarland bent functions
satisfying the dual bent condition, and bent 4-concatenations in $\mathcal{B}_{2(4+k)+2}$
(Remark 2). -/
theorem example23_iterPiecewise_family (k : ℕ) :
    let π₀ := ex23IterPi 0 k; let π₁ := ex23IterPi 1 k
    let π₂ := ex23IterPi 2 k; let π₃ := ex23IterPi 3 k
    let h₀ := ex23IterH 0 k; let h₁ := ex23IterH 1 k
    let h₂ := ex23IterH 2 k; let h₃ := ex23IterH 3 k
    let f₀ := equalMMForm π₀ h₀; let f₁ := equalMMForm π₁ h₁
    let f₂ := equalMMForm π₂ h₂; let f₃ := equalMMForm π₃ h₃
    HasAmProperty π₀ π₁ π₂ ∧
      (∀ y : Fin (4 + k) → ZMod 2,
        π₃ y = π₀ y + π₁ y + π₂ y ∧ π₃.symm y = π₀.symm y + π₁.symm y + π₂.symm y) ∧
      (∀ y : Fin (4 + k) → ZMod 2,
        h₀ (π₀.symm y) + h₁ (π₁.symm y) + h₂ (π₂.symm y) + h₃ (π₃.symm y) = 1) ∧
      IsBentZMod2 f₀ ∧ IsBentZMod2 f₁ ∧ IsBentZMod2 f₂ ∧ IsBentZMod2 f₃ ∧
      (∀ z : Fin (2 * (4 + k)) → ZMod 2,
        bentDualZMod2 f₀ z + bentDualZMod2 f₁ z + bentDualZMod2 f₂ z + bentDualZMod2 f₃ z = 1) ∧
      IsBentZMod2 (n := 2 * (4 + k + 1)) (concat4 f₀ f₁ f₂ f₃) := by
  dsimp only; rcases ex23Iter_am_and_sum k with ⟨hAm, hpi4, hsum⟩
  have hperm4 : ∀ y : Fin (4 + k) → ZMod 2,
      ex23IterPi 3 k y = ex23IterPi 0 k y + ex23IterPi 1 k y + ex23IterPi 2 k y ∧
      (ex23IterPi 3 k).symm y =
        (ex23IterPi 0 k).symm y + (ex23IterPi 1 k).symm y + (ex23IterPi 2 k).symm y := fun y ↦ by
    rw [← hpi4]; exact ⟨hAm.pi4_apply y, hAm.pi4_symm_apply y⟩
  have hz2 : ∀ a b c d : ZMod 2, a + b + c + (a + b + c + d) = d := by decide
  have hmain := isBentZMod2_concat4_equalMMForm_of_sum_eq_one hAm
    (ex23IterH 0 k) (ex23IterH 1 k) (ex23IterH 2 k)
    (ex23IterH 0 k + ex23IterH 1 k + ex23IterH 2 k + ex23IterH 3 k)
    (fun y ↦ by
      have hs : ex23IterH 0 k + ex23IterH 1 k + ex23IterH 2 k +
          (ex23IterH 0 k + ex23IterH 1 k + ex23IterH 2 k + ex23IterH 3 k) = ex23IterH 3 k := by
        ext w; exact hz2 _ _ _ _
      rw [hs, hpi4]; exact hsum y)
  dsimp only at hmain
  have hf3_eq :
      (fun z ↦ equalMMForm (ex23IterPi 0 k) (ex23IterH 0 k) z +
          equalMMForm (ex23IterPi 1 k) (ex23IterH 1 k) z +
          equalMMForm (ex23IterPi 2 k) (ex23IterH 2 k) z +
          (ex23IterH 0 k + ex23IterH 1 k + ex23IterH 2 k + ex23IterH 3 k)
            ((equalBlockEquiv (4 + k)).symm z).2) =
        equalMMForm (ex23IterPi 3 k) (ex23IterH 3 k) := by
    ext z
    obtain ⟨⟨x, y⟩, rfl⟩ := (equalBlockEquiv (4 + k)).surjective z
    simp only [equalMMForm_equalBlockEquiv, LinearEquiv.symm_apply_apply, Pi.add_apply,
      (hperm4 _).1, dotProduct_add]
    have h1 : ∀ a b c d e f g : ZMod 2, (a + b) + (c + d) + (e + f) + (b + d + f + g) =
        (a + c + e) + g + (b + b) + (d + d) + (f + f) := fun _ _ _ _ _ _ _ ↦ by ring
    rw [h1, CharTwo.add_self_eq_zero, CharTwo.add_self_eq_zero, CharTwo.add_self_eq_zero]; ring
  rw [hf3_eq] at hmain
  exact ⟨hAm, hperm4, hsum,
    (isBentZMod2_equalMMForm_iff _ _).mpr (ex23IterPi 0 k).bijective,
    (isBentZMod2_equalMMForm_iff _ _).mpr (ex23IterPi 1 k).bijective,
    (isBentZMod2_equalMMForm_iff _ _).mpr (ex23IterPi 2 k).bijective,
    hmain.1, hmain.2.1, hmain.2.2⟩

end Remark27

end Papers.arxiv_2310_10162
