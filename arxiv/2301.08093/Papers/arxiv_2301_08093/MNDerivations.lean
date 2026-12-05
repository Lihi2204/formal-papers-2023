module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sk Aziz, Arindam Ghosh, Om Prakash, "Some
   generalized Jordan maps on triangular rings force additivity", arXiv:2301.08093,
   https://arxiv.org/abs/2301.08093. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_08093.Defs

import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Section 4: `(m, n)`-Derivations on Triangular Rings

This module formalizes Section 4 (*$(m, n)$-Derivations on Triangular Rings*, `main.tex`
lines 985–1437) of Sk Aziz, Arindam Ghosh, and Om Prakash, *"Some generalized Jordan maps on
triangular rings force additivity"* (`arXiv:2301.08093`):

- **Multiplicative `(m, n)`-derivation functional equation (`IsMulMNDerivation`)**: a not
  necessarily additive map `D : R → R` satisfying
  `(m + n) • D (a * b) = (2 * m) • (D a * b) + (2 * n) • (a * D b)` for all `a, b : R`, together
  with the observation `D 0 = 0` (`IsMulMNDerivation.map_zero`, `main.tex` line 1007).
- **Lemma 4.2 (`lem4_2_left`, `lem4_2_right`, `lem4_2`)**: additivity of `D`
  across $\mathcal{T}_{11} + \mathcal{T}_{12}$ and $\mathcal{T}_{22} + \mathcal{T}_{12}$.
- **Lemma 4.3 (`lem4_3`)**:
  `D (a * p + q * b) = D (a * p) + D (q * b)` for $a \in \mathcal{T}_{11}$,
  $b \in \mathcal{T}_{22}$, and $p, q \in \mathcal{T}_{12}$.
- **Lemma 4.4 (`lem4_4`)**:
  `D (p * b + q * b) = D (p * b) + D (q * b)` for $b \in \mathcal{T}_{22}$ and
  $p, q \in \mathcal{T}_{12}$.
- **Lemma 4.5 (`lem4_5`)**: additivity of `D` on $\mathcal{T}_{12}$.
- **Lemma 4.6 (`lem4_6_left`, `lem4_6_right`, `lem4_6`)**: additivity of `D` on
  $\mathcal{T}_{11}$ and on $\mathcal{T}_{22}$.
- **Lemma 4.7 (`lem4_7`)**:
  `D (a + p + b) = D a + D p + D b` for $a \in \mathcal{T}_{11}$, $p \in \mathcal{T}_{12}$, and
  $b \in \mathcal{T}_{22}$.
- **Theorem 4.1 (`der3`, `der3_of_pos`)**: every map `D` on a triangular ring
  $\mathcal{T} = \mathrm{Tri}(A, M, B)$ satisfying Conditions (i)–(iv) and the `(m, n)`-derivation
  product identity is additive and hence an `(m, n)`-derivation (`IsMNDerivation m n D`), together
  with a concrete non-unital non-vacuity witness on $\mathrm{Tri}(2\mathbb{Z}, \mathbb{Z},
  3\mathbb{Z})$.
-/

public section

namespace Papers.arxiv_2301_08093

open MulOpposite PaperLib _root_.FormalTriangular PaperLib.FormalTriangular

/-! ### 1. The multiplicative `(m, n)`-derivation functional equation and `D 0 = 0` -/

/-- The multiplicative functional equation of an `(m, n)`-derivation (`main.tex` lines 1000–1004)
without assuming additivity a priori:
`(m + n) • D (a * b) = (2 * m) • (D a * b) + (2 * n) • (a * D b)` for all `a, b : R`. -/
def IsMulMNDerivation {R : Type*} [NonUnitalNonAssocRing R] (m n : ℤ) (D : R → R) : Prop :=
  ∀ a b : R, (m + n) • D (a * b) = (2 * m) • (D a * b) + (2 * n) • (a * D b)

/-- Definitional unfolding of `IsMulMNDerivation`. -/
theorem isMulMNDerivation_def {R : Type*} [NonUnitalNonAssocRing R] (m n : ℤ) (D : R → R) :
    IsMulMNDerivation m n D =
      ∀ a b : R, (m + n) • D (a * b) = (2 * m) • (D a * b) + (2 * n) • (a * D b) := by rfl

/-- Characterization of `IsMulMNDerivation`. -/
@[simp, grind =]
theorem isMulMNDerivation_iff {R : Type*} [NonUnitalNonAssocRing R] {m n : ℤ} {D : R → R} :
    IsMulMNDerivation m n D ↔
      ∀ a b : R, (m + n) • D (a * b) = (2 * m) • (D a * b) + (2 * n) • (a * D b) := by rfl

/-- An `(m, n)`-derivation is an additive map satisfying `IsMulMNDerivation m n D`. -/
theorem isMNDerivation_iff_isAdditiveMap_and_isMulMNDerivation
    {R : Type*} [NonUnitalNonAssocRing R] {m n : ℤ} {D : R → R} :
    IsMNDerivation m n D ↔ IsAdditiveMap D ∧ IsMulMNDerivation m n D := by
  rw [isMNDerivation_iff, isMulMNDerivation_iff]

/-- Observation before Lemma 4.2 (`main.tex` line 1007: *"Note that $D(0)=0$"*): if `R` is
`m * n * (m + n)`-torsion-free and `D : R → R` satisfies `IsMulMNDerivation m n D`, then
`D 0 = 0`. -/
theorem IsMulMNDerivation.map_zero {R : Type*} [NonUnitalNonAssocRing R] {m n : ℤ} {D : R → R}
    (hD : IsMulMNDerivation m n D) (hTF : IsNTorsionFree (m * n * (m + n)) R) :
    D 0 = 0 := by
  apply isNTorsionFree_iff.mp hTF.add_of_mul_mul_add
  have h0 := hD 0 0
  simp only [mul_zero, zero_mul, smul_zero, add_zero] at h0
  exact h0

/-! ### 2. Algebraic comparison helpers for right and left Peirce test multipliers -/

section ComparisonHelpers

variable {R : Type*} [NonUnitalRing R] {m n : ℤ} {D : R → R}

/-- Right-multiplier comparison step (`main.tex` equations (4.2)–(4.4), (4.5)–(4.7),
(4.18)–(4.20), (4.21)–(4.23), (4.25)–(4.27), (4.28)–(4.30)): if
`D ((u + v) * c) = D (u * c) + D (v * c)`, comparing the two expansions of
`(m + n) • D ((u + v) * c)` and canceling `2 * m` yields `(D (u + v) - (D u + D v)) * c = 0`. -/
private theorem sub_add_mul_eq_zero_of_map_add_mul
    (hTF : IsNTorsionFree (m * n * (m + n)) R) (hD : IsMulMNDerivation m n D)
    {u v c : R} (h : D ((u + v) * c) = D (u * c) + D (v * c)) :
    (D (u + v) - (D u + D v)) * c = 0 := by
  have h1 : (m + n) • D ((u + v) * c) =
      (2 * m) • (D (u + v) * c) + (2 * n) • ((u + v) * D c) := hD (u + v) c
  have h2 : (m + n) • D ((u + v) * c) =
      (2 * m) • ((D u + D v) * c) + (2 * n) • ((u + v) * D c) := by
    rw [h, smul_add, hD u c, hD v c, add_mul, add_mul, smul_add, smul_add]
    abel
  have h3 : (2 * m) • (D (u + v) * c) = (2 * m) • ((D u + D v) * c) :=
    add_right_cancel (h1.symm.trans h2)
  have h4 : D (u + v) * c = (D u + D v) * c :=
    hTF.two_mul_left_of_mul_mul_add.eq_of_zsmul_eq h3
  rw [sub_mul, h4, sub_self]

/-- Left-multiplier comparison step (`main.tex` Lemma 4.2(ii), equations (4.11)–(4.13),
(4.14)–(4.16), and Lemma 4.6(ii)): if `D (c * (u + v)) = D (c * u) + D (c * v)`, comparing the
two expansions of `(m + n) • D (c * (u + v))` and canceling `2 * n` yields
`c * (D (u + v) - (D u + D v)) = 0`. -/
private theorem mul_sub_add_eq_zero_of_map_mul_add
    (hTF : IsNTorsionFree (m * n * (m + n)) R) (hD : IsMulMNDerivation m n D)
    {u v c : R} (h : D (c * (u + v)) = D (c * u) + D (c * v)) :
    c * (D (u + v) - (D u + D v)) = 0 := by
  have h1 : (m + n) • D (c * (u + v)) =
      (2 * m) • (D c * (u + v)) + (2 * n) • (c * D (u + v)) := hD c (u + v)
  have h2 : (m + n) • D (c * (u + v)) =
      (2 * m) • (D c * (u + v)) + (2 * n) • (c * (D u + D v)) := by
    rw [h, smul_add, hD c u, hD c v, mul_add, mul_add, smul_add, smul_add]
    abel
  have h3 : (2 * n) • (c * D (u + v)) = (2 * n) • (c * (D u + D v)) :=
    add_left_cancel (h1.symm.trans h2)
  have h4 : c * D (u + v) = c * (D u + D v) :=
    hTF.two_mul_right_of_mul_mul_add.eq_of_zsmul_eq h3
  rw [mul_sub, h4, sub_self]

/-- Three-term right-multiplier comparison step (`main.tex` equations (4.32)–(4.37)): if
`D ((u + v + w) * c) = D (u * c) + D (v * c) + D (w * c)`, comparing the two expansions of
`(m + n) • D ((u + v + w) * c)` and canceling `2 * m` yields
`(D (u + v + w) - (D u + D v + D w)) * c = 0`. -/
private theorem sub_add3_mul_eq_zero_of_map_add3_mul
    (hTF : IsNTorsionFree (m * n * (m + n)) R) (hD : IsMulMNDerivation m n D)
    {u v w c : R} (h : D ((u + v + w) * c) = D (u * c) + D (v * c) + D (w * c)) :
    (D (u + v + w) - (D u + D v + D w)) * c = 0 := by
  have h1 : (m + n) • D ((u + v + w) * c) =
      (2 * m) • (D (u + v + w) * c) + (2 * n) • ((u + v + w) * D c) := hD (u + v + w) c
  have h2 : (m + n) • D ((u + v + w) * c) =
      (2 * m) • ((D u + D v + D w) * c) + (2 * n) • ((u + v + w) * D c) := by
    rw [h, smul_add, smul_add, hD u c, hD v c, hD w c,
      add_mul, add_mul, add_mul, add_mul, smul_add, smul_add, smul_add, smul_add]
    abel
  have h3 : (2 * m) • (D (u + v + w) * c) = (2 * m) • ((D u + D v + D w) * c) :=
    add_right_cancel (h1.symm.trans h2)
  have h4 : D (u + v + w) * c = (D u + D v + D w) * c :=
    hTF.two_mul_left_of_mul_mul_add.eq_of_zsmul_eq h3
  rw [sub_mul, h4, sub_self]

end ComparisonHelpers

/-! ### 3. Lemmas 4.2–4.7 and Theorem 4.1 on `FormalTriangular A B M` -/

section TriangularRingSection4

variable {A B M : Type*} [NonUnitalRing A] [NonUnitalRing B]
  [AddCommGroup M] [SMul A M] [SMul Bᵐᵒᵖ M] [IsNonUnitalModule A M] [IsNonUnitalModule Bᵐᵒᵖ M]

private theorem diagLeft_mul_diagLeft' (a₁ a₂ : A) :
    diagLeft A B M a₁ * diagLeft A B M a₂ = diagLeft A B M (a₁ * a₂) :=
  diagLeft_mul_diagLeft IsNonUnitalModule.smul_zero IsNonUnitalModule.zero_smul a₁ a₂

omit [IsNonUnitalModule A M] in
private theorem diagLeft_mul_offDiagMk' (a : A) (p : M) :
    diagLeft A B M a * offDiagMk A B M p = offDiagMk A B M (a • p) :=
  diagLeft_mul_offDiagMk IsNonUnitalModule.zero_smul a p

private theorem offDiagMk_mul_diagLeft' (p : M) (a : A) :
    offDiagMk A B M p * diagLeft A B M a = 0 :=
  offDiagMk_mul_diagLeft IsNonUnitalModule.zero_smul IsNonUnitalModule.zero_smul p a

private theorem diagLeft_mul_diagRight' (a : A) (b : B) :
    diagLeft A B M a * diagRight A B M b = 0 :=
  diagLeft_mul_diagRight IsNonUnitalModule.smul_zero IsNonUnitalModule.smul_zero a b

private theorem diagRight_mul_diagLeft' (b : B) (a : A) :
    diagRight A B M b * diagLeft A B M a = 0 :=
  diagRight_mul_diagLeft IsNonUnitalModule.smul_zero IsNonUnitalModule.smul_zero b a

omit [IsNonUnitalModule Bᵐᵒᵖ M] in
private theorem offDiagMk_mul_diagRight' (p : M) (b : B) :
    offDiagMk A B M p * diagRight A B M b = offDiagMk A B M (op b • p) :=
  offDiagMk_mul_diagRight IsNonUnitalModule.zero_smul p b

private theorem diagRight_mul_offDiagMk' (b : B) (p : M) :
    diagRight A B M b * offDiagMk A B M p = 0 :=
  diagRight_mul_offDiagMk IsNonUnitalModule.zero_smul IsNonUnitalModule.zero_smul b p

private theorem offDiagMk_mul_offDiagMk' (p q : M) :
    offDiagMk A B M p * offDiagMk A B M q = 0 :=
  offDiagMk_mul_offDiagMk IsNonUnitalModule.zero_smul IsNonUnitalModule.zero_smul p q

private theorem diagRight_mul_diagRight' (b₁ b₂ : B) :
    diagRight A B M b₁ * diagRight A B M b₂ = diagRight A B M (b₁ * b₂) :=
  diagRight_mul_diagRight IsNonUnitalModule.zero_smul IsNonUnitalModule.smul_zero b₁ b₂

variable [SMulCommClass A Bᵐᵒᵖ M] {m n : ℤ} {D : FormalTriangular A B M → FormalTriangular A B M}

/-- **Lemma 4.2(i) (`\label{lem4.2}`, `main.tex` lines 1009–1084)**: for $a \in \mathcal{T}_{11}$
and $p \in \mathcal{T}_{12}$, `D (a + p) = D a + D p`. -/
theorem lem4_2_left [IsTriangularBimodule A B M] [IsRightFaithfulRing A] [IsRightFaithfulRing B]
    (hTF : IsNTorsionFree (m * n * (m + n)) (FormalTriangular A B M))
    (hD : IsMulMNDerivation m n D) (a : A) (p : M) :
    D (diagLeft A B M a + offDiagMk A B M p) =
      D (diagLeft A B M a) + D (offDiagMk A B M p) := by
  have h0 : D 0 = 0 := hD.map_zero hTF
  apply sub_eq_zero.mp
  refine eq_zero_of_mul_diagRight_and_mul_diagLeft (fun c ↦ ?_) (fun a₁ ↦ ?_)
  · refine sub_add_mul_eq_zero_of_map_add_mul hTF hD ?_
    rw [add_mul, diagLeft_mul_diagRight', zero_add, h0, zero_add]
  · refine sub_add_mul_eq_zero_of_map_add_mul hTF hD ?_
    rw [add_mul, offDiagMk_mul_diagLeft', add_zero, h0, add_zero]

/-- **Lemma 4.2(ii) (`\label{lem4.2}`, `main.tex` lines 1009–1084)**: for $b \in \mathcal{T}_{22}$
and $p \in \mathcal{T}_{12}$, `D (b + p) = D b + D p`. -/
theorem lem4_2_right [IsTriangularBimodule A B M] [IsLeftFaithfulRing A]
    (hTF : IsNTorsionFree (m * n * (m + n)) (FormalTriangular A B M))
    (hD : IsMulMNDerivation m n D) (b : B) (p : M) :
    D (diagRight A B M b + offDiagMk A B M p) =
      D (diagRight A B M b) + D (offDiagMk A B M p) := by
  have h0 : D 0 = 0 := hD.map_zero hTF
  apply sub_eq_zero.mp
  refine eq_zero_of_diagLeft_mul_and_offDiagMk_mul (fun a₁ ↦ ?_) (fun q ↦ ?_)
  · refine mul_sub_add_eq_zero_of_map_mul_add hTF hD ?_
    rw [mul_add, diagLeft_mul_diagRight', zero_add, h0, zero_add]
  · refine mul_sub_add_eq_zero_of_map_mul_add hTF hD ?_
    rw [mul_add, offDiagMk_mul_offDiagMk', add_zero, h0, add_zero]

/-- **Lemma 4.2 (`\label{lem4.2}`, `main.tex` lines 1009–1084)**: combined statement of parts (i)
and (ii). -/
theorem lem4_2 [IsTriangularBimodule A B M] [IsLeftFaithfulRing A] [IsRightFaithfulRing A]
    [IsRightFaithfulRing B]
    (hTF : IsNTorsionFree (m * n * (m + n)) (FormalTriangular A B M))
    (hD : IsMulMNDerivation m n D) (a : A) (p : M) (b : B) :
    D (diagLeft A B M a + offDiagMk A B M p) =
        D (diagLeft A B M a) + D (offDiagMk A B M p) ∧
      D (diagRight A B M b + offDiagMk A B M p) =
        D (diagRight A B M b) + D (offDiagMk A B M p) :=
  ⟨lem4_2_left hTF hD a p, lem4_2_right hTF hD b p⟩

/-- **Lemma 4.3 (`\label{lem4.3}`, `main.tex` lines 1086–1112)**: for $a \in \mathcal{T}_{11}$,
$b \in \mathcal{T}_{22}$, and $p, q \in \mathcal{T}_{12}$,
`D (a * p + q * b) = D (a * p) + D (q * b)`. -/
theorem lem4_3 [IsTriangularBimodule A B M] [IsLeftFaithfulRing A] [IsRightFaithfulRing A]
    [IsRightFaithfulRing B]
    (hTF : IsNTorsionFree (m * n * (m + n)) (FormalTriangular A B M))
    (hD : IsMulMNDerivation m n D) (a : A) (b : B) (p q : M) :
    D (diagLeft A B M a * offDiagMk A B M p + offDiagMk A B M q * diagRight A B M b) =
      D (diagLeft A B M a * offDiagMk A B M p) +
        D (offDiagMk A B M q * diagRight A B M b) := by
  let a' := diagLeft A B M a
  let b' := diagRight A B M b
  let p' := offDiagMk A B M p
  let q' := offDiagMk A B M q
  have h0 : D 0 = 0 := hD.map_zero hTF
  have hab : a' * b' = 0 := diagLeft_mul_diagRight' a b
  have hqp : q' * p' = 0 := offDiagMk_mul_offDiagMk' q p
  have hprod : a' * p' + q' * b' = (a' + q') * (p' + b') := by
    rw [add_mul, mul_add, mul_add, hab, hqp, add_zero, zero_add]
  have hDaq : D (a' + q') = D a' + D q' := lem4_2_left hTF hD a q
  have hDpb : D (p' + b') = D p' + D b' := by
    rw [add_comm p' b', lem4_2_right hTF hD b p, add_comm]
  apply hTF.add_of_mul_mul_add.eq_of_zsmul_eq
  calc
    (m + n) • D (a' * p' + q' * b')
        = (m + n) • D ((a' + q') * (p' + b')) := by rw [hprod]
    _ = (2 * m) • (D (a' + q') * (p' + b')) +
          (2 * n) • ((a' + q') * D (p' + b')) := hD (a' + q') (p' + b')
    _ = (2 * m) • ((D a' + D q') * (p' + b')) +
          (2 * n) • ((a' + q') * (D p' + D b')) := by rw [hDaq, hDpb]
    _ = ((2 * m) • (D a' * p') + (2 * n) • (a' * D p')) +
          ((2 * m) • (D q' * b') + (2 * n) • (q' * D b')) +
          ((2 * m) • (D q' * p') + (2 * n) • (q' * D p')) +
          ((2 * m) • (D a' * b') + (2 * n) • (a' * D b')) := by
        simp only [add_mul, mul_add, smul_add]
        abel
    _ = (m + n) • D (a' * p') + (m + n) • D (q' * b') +
          (m + n) • D (q' * p') + (m + n) • D (a' * b') := by
        rw [← hD a' p', ← hD q' b', ← hD q' p', ← hD a' b']
    _ = (m + n) • (D (a' * p') + D (q' * b')) := by
        rw [hqp, hab, h0, smul_zero, add_zero, add_zero, ← smul_add]

/-- **Lemma 4.4 (`\label{lem4.4}`, `main.tex` lines 1115–1188)**: for $b \in \mathcal{T}_{22}$
and $p, q \in \mathcal{T}_{12}$, `D (p * b + q * b) = D (p * b) + D (q * b)`. -/
theorem lem4_4 [IsTriangularBimodule A B M] [IsLeftFaithfulRing A] [IsRightFaithfulRing A]
    [IsRightFaithfulRing B]
    (hTF : IsNTorsionFree (m * n * (m + n)) (FormalTriangular A B M))
    (hD : IsMulMNDerivation m n D) (b : B) (p q : M) :
    D (offDiagMk A B M p * diagRight A B M b + offDiagMk A B M q * diagRight A B M b) =
      D (offDiagMk A B M p * diagRight A B M b) +
        D (offDiagMk A B M q * diagRight A B M b) := by
  have h0 : D 0 = 0 := hD.map_zero hTF
  apply sub_eq_zero.mp
  refine eq_zero_of_diagLeft_mul_and_offDiagMk_mul (fun a ↦ ?_) (fun s ↦ ?_)
  · refine mul_sub_add_eq_zero_of_map_mul_add hTF hD ?_
    have h1 : diagLeft A B M a * (offDiagMk A B M p * diagRight A B M b) =
        diagLeft A B M a * offDiagMk A B M (op b • p) := by
      rw [offDiagMk_mul_diagRight']
    have h2 : diagLeft A B M a * (offDiagMk A B M q * diagRight A B M b) =
        offDiagMk A B M (a • q) * diagRight A B M b := by
      rw [← mul_assoc, diagLeft_mul_offDiagMk']
    rw [mul_add, h1, h2]
    exact lem4_3 hTF hD a b (op b • p) (a • q)
  · refine mul_sub_add_eq_zero_of_map_mul_add hTF hD ?_
    have hs1 : offDiagMk A B M s * (offDiagMk A B M p * diagRight A B M b) = 0 := by
      rw [← mul_assoc, offDiagMk_mul_offDiagMk', zero_mul]
    have hs2 : offDiagMk A B M s * (offDiagMk A B M q * diagRight A B M b) = 0 := by
      rw [← mul_assoc, offDiagMk_mul_offDiagMk', zero_mul]
    rw [mul_add, hs1, hs2, add_zero, h0, add_zero]

/-- **Lemma 4.5 (`\label{lem4.5}`, `main.tex` lines 1190–1260)**: for $p, q \in \mathcal{T}_{12}$,
`D (p + q) = D p + D q`. -/
theorem lem4_5 [IsTriangularBimodule A B M] [IsLeftFaithfulRing A] [IsRightFaithfulRing A]
    [IsRightFaithfulRing B]
    (hTF : IsNTorsionFree (m * n * (m + n)) (FormalTriangular A B M))
    (hD : IsMulMNDerivation m n D) (p q : M) :
    D (offDiagMk A B M p + offDiagMk A B M q) =
      D (offDiagMk A B M p) + D (offDiagMk A B M q) := by
  have h0 : D 0 = 0 := hD.map_zero hTF
  apply sub_eq_zero.mp
  refine eq_zero_of_mul_diagRight_and_mul_offDiagMk (fun b ↦ ?_) (fun s ↦ ?_)
  · refine sub_add_mul_eq_zero_of_map_add_mul hTF hD ?_
    rw [add_mul]
    exact lem4_4 hTF hD b p q
  · refine sub_add_mul_eq_zero_of_map_add_mul hTF hD ?_
    rw [add_mul, offDiagMk_mul_offDiagMk', offDiagMk_mul_offDiagMk', add_zero, h0, add_zero]

/-- **Lemma 4.6(i) (`\label{lem4.6}`, `main.tex` lines 1262–1334)**: for
$a_1, a_2 \in \mathcal{T}_{11}$, `D (a₁ + a₂) = D a₁ + D a₂`. -/
theorem lem4_6_left [IsTriangularBimodule A B M] [IsLeftFaithfulRing A] [IsRightFaithfulRing A]
    [IsRightFaithfulRing B]
    (hTF : IsNTorsionFree (m * n * (m + n)) (FormalTriangular A B M))
    (hD : IsMulMNDerivation m n D) (a₁ a₂ : A) :
    D (diagLeft A B M a₁ + diagLeft A B M a₂) =
      D (diagLeft A B M a₁) + D (diagLeft A B M a₂) := by
  have h0 : D 0 = 0 := hD.map_zero hTF
  apply sub_eq_zero.mp
  refine eq_zero_of_mul_diagRight_and_mul_offDiagMk (fun t₂ ↦ ?_) (fun p ↦ ?_)
  · refine sub_add_mul_eq_zero_of_map_add_mul hTF hD ?_
    rw [add_mul, diagLeft_mul_diagRight', diagLeft_mul_diagRight', add_zero, h0, add_zero]
  · refine sub_add_mul_eq_zero_of_map_add_mul hTF hD ?_
    rw [add_mul, diagLeft_mul_offDiagMk', diagLeft_mul_offDiagMk']
    exact lem4_5 hTF hD (a₁ • p) (a₂ • p)

/-- **Lemma 4.6(ii) (`\label{lem4.6}`, `main.tex` lines 1262–1334)**: for
$b_1, b_2 \in \mathcal{T}_{22}$, `D (b₁ + b₂) = D b₁ + D b₂`. -/
theorem lem4_6_right [IsTriangularBimodule A B M] [IsLeftFaithfulRing A] [IsRightFaithfulRing A]
    [IsRightFaithfulRing B]
    (hTF : IsNTorsionFree (m * n * (m + n)) (FormalTriangular A B M))
    (hD : IsMulMNDerivation m n D) (b₁ b₂ : B) :
    D (diagRight A B M b₁ + diagRight A B M b₂) =
      D (diagRight A B M b₁) + D (diagRight A B M b₂) := by
  have h0 : D 0 = 0 := hD.map_zero hTF
  apply sub_eq_zero.mp
  refine eq_zero_of_diagLeft_mul_and_offDiagMk_mul (fun t₁ ↦ ?_) (fun p ↦ ?_)
  · refine mul_sub_add_eq_zero_of_map_mul_add hTF hD ?_
    rw [mul_add, diagLeft_mul_diagRight', diagLeft_mul_diagRight', add_zero, h0, add_zero]
  · refine mul_sub_add_eq_zero_of_map_mul_add hTF hD ?_
    rw [mul_add, offDiagMk_mul_diagRight', offDiagMk_mul_diagRight']
    exact lem4_5 hTF hD (op b₁ • p) (op b₂ • p)

/-- **Lemma 4.6 (`\label{lem4.6}`, `main.tex` lines 1262–1334)**: combined statement of parts (i)
and (ii). -/
theorem lem4_6 [IsTriangularBimodule A B M] [IsLeftFaithfulRing A] [IsRightFaithfulRing A]
    [IsRightFaithfulRing B]
    (hTF : IsNTorsionFree (m * n * (m + n)) (FormalTriangular A B M))
    (hD : IsMulMNDerivation m n D) (a₁ a₂ : A) (b₁ b₂ : B) :
    D (diagLeft A B M a₁ + diagLeft A B M a₂) =
        D (diagLeft A B M a₁) + D (diagLeft A B M a₂) ∧
      D (diagRight A B M b₁ + diagRight A B M b₂) =
        D (diagRight A B M b₁) + D (diagRight A B M b₂) :=
  ⟨lem4_6_left hTF hD a₁ a₂, lem4_6_right hTF hD b₁ b₂⟩

/-- **Lemma 4.7 (`\label{lem4.7}`, `main.tex` lines 1336–1412)**: for $a \in \mathcal{T}_{11}$,
$p \in \mathcal{T}_{12}$, and $b \in \mathcal{T}_{22}$, `D (a + p + b) = D a + D p + D b`. -/
theorem lem4_7 [IsTriangularBimodule A B M] [IsLeftFaithfulRing A] [IsRightFaithfulRing A]
    [IsRightFaithfulRing B]
    (hTF : IsNTorsionFree (m * n * (m + n)) (FormalTriangular A B M))
    (hD : IsMulMNDerivation m n D) (a : A) (p : M) (b : B) :
    D (diagLeft A B M a + offDiagMk A B M p + diagRight A B M b) =
      D (diagLeft A B M a) + D (offDiagMk A B M p) + D (diagRight A B M b) := by
  have h0 : D 0 = 0 := hD.map_zero hTF
  apply sub_eq_zero.mp
  refine eq_zero_of_mul_diagRight_and_mul_diagLeft (fun t₂ ↦ ?_) (fun a₁ ↦ ?_)
  · refine sub_add3_mul_eq_zero_of_map_add3_mul hTF hD ?_
    rw [add_mul, add_mul, diagLeft_mul_diagRight', zero_add, h0, zero_add,
      offDiagMk_mul_diagRight', diagRight_mul_diagRight', add_comm (offDiagMk A B M (op t₂ • p)),
      lem4_2_right hTF hD (b * t₂) (op t₂ • p), add_comm]
  · refine sub_add3_mul_eq_zero_of_map_add3_mul hTF hD ?_
    rw [add_mul, add_mul, offDiagMk_mul_diagLeft', diagRight_mul_diagLeft', add_zero, add_zero,
      h0, add_zero, add_zero]

/-- **Theorem 4.1 (`\label{der3}`, `main.tex` lines 986–1005 & 1418–1436)**: let
$\mathcal{T} = \mathrm{Tri}(A, M, B)$ be a triangular ring satisfying:
- (i) `a A = 0 → a = 0` (`IsRightFaithfulRing A`);
- (ii) `b B = 0 → b = 0` (`IsRightFaithfulRing B`);
- (iii) `A a = 0 → a = 0` (`IsLeftFaithfulRing A`);
- (iv) $\mathcal{T}$ is `m * n * (m + n)`-torsion-free (`IsNTorsionFree (m * n * (m + n))`).

If `D : FormalTriangular A B M → FormalTriangular A B M` satisfies
`(m + n) • D (a * b) = (2 * m) • (D a * b) + (2 * n) • (a * D b)` for all `a, b ∈ 𝒯`
(`IsMulMNDerivation m n D`), then `D` is additive and is an `(m, n)`-derivation. -/
theorem der3 [IsTriangularBimodule A B M] [IsLeftFaithfulRing A] [IsRightFaithfulRing A]
    [IsRightFaithfulRing B]
    (hTF : IsNTorsionFree (m * n * (m + n)) (FormalTriangular A B M))
    (hD : IsMulMNDerivation m n D) :
    IsAdditiveMap D ∧ IsMNDerivation m n D := by
  have hAdd : IsAdditiveMap D := isAdditiveMap_iff.mpr fun x y ↦ by
    have hxy : x + y =
        diagLeft A B M (x.fst + y.fst) + offDiagMk A B M (x.offDiag + y.offDiag) +
          diagRight A B M (x.snd + y.snd) :=
      eq_diagLeft_add_offDiagMk_add_diagRight (x + y)
    have hx : x =
        diagLeft A B M x.fst + offDiagMk A B M x.offDiag + diagRight A B M x.snd :=
      eq_diagLeft_add_offDiagMk_add_diagRight x
    have hy : y =
        diagLeft A B M y.fst + offDiagMk A B M y.offDiag + diagRight A B M y.snd :=
      eq_diagLeft_add_offDiagMk_add_diagRight y
    calc
      D (x + y)
          = D (diagLeft A B M (x.fst + y.fst) + offDiagMk A B M (x.offDiag + y.offDiag) +
              diagRight A B M (x.snd + y.snd)) := by rw [← hxy]
      _ = D (diagLeft A B M (x.fst + y.fst)) + D (offDiagMk A B M (x.offDiag + y.offDiag)) +
            D (diagRight A B M (x.snd + y.snd)) :=
          lem4_7 hTF hD (x.fst + y.fst) (x.offDiag + y.offDiag) (x.snd + y.snd)
      _ = D (diagLeft A B M x.fst + diagLeft A B M y.fst) +
            D (offDiagMk A B M x.offDiag + offDiagMk A B M y.offDiag) +
            D (diagRight A B M x.snd + diagRight A B M y.snd) := by
          rw [diagLeft_add, offDiagMk_add, diagRight_add]
      _ = (D (diagLeft A B M x.fst) + D (diagLeft A B M y.fst)) +
            (D (offDiagMk A B M x.offDiag) + D (offDiagMk A B M y.offDiag)) +
            (D (diagRight A B M x.snd) + D (diagRight A B M y.snd)) := by
          rw [lem4_6_left hTF hD x.fst y.fst, lem4_5 hTF hD x.offDiag y.offDiag,
            lem4_6_right hTF hD x.snd y.snd]
      _ = (D (diagLeft A B M x.fst) + D (offDiagMk A B M x.offDiag) +
              D (diagRight A B M x.snd)) +
            (D (diagLeft A B M y.fst) + D (offDiagMk A B M y.offDiag) +
              D (diagRight A B M y.snd)) := by abel
      _ = D (diagLeft A B M x.fst + offDiagMk A B M x.offDiag + diagRight A B M x.snd) +
            D (diagLeft A B M y.fst + offDiagMk A B M y.offDiag + diagRight A B M y.snd) := by
          rw [← lem4_7 hTF hD x.fst x.offDiag x.snd, ← lem4_7 hTF hD y.fst y.offDiag y.snd]
      _ = D x + D y := by rw [← hx, ← hy]
  exact ⟨hAdd, isMNDerivation_iff.mpr ⟨hAdd, hD⟩⟩

/-- For positive integers `m > 0` and `n > 0` (`main.tex` line 988), `m * n * (m + n)` is strictly
positive and hence nonzero. -/
theorem mul_mul_add_ne_zero_of_pos {m n : ℤ} (hm : 0 < m) (hn : 0 < n) :
    m * n * (m + n) ≠ 0 :=
  ne_of_gt (mul_pos (mul_pos hm hn) (add_pos hm hn))

/-- **Theorem 4.1 for positive integers `m > 0, n > 0` (`\label{der3}`, `main.tex`
lines 986–1005)**: if $\mathcal{T} = \mathrm{Tri}(A, M, B)$ is `k`-torsion-free for every nonzero
integer `k`, then for any integers `m > 0` and `n > 0`, every map `D` satisfying
`IsMulMNDerivation m n D` is additive and is an `(m, n)`-derivation. -/
theorem der3_of_pos [IsTriangularBimodule A B M] [IsLeftFaithfulRing A] [IsRightFaithfulRing A]
    [IsRightFaithfulRing B]
    (hm : 0 < m) (hn : 0 < n)
    (hTF : ∀ k : ℤ, k ≠ 0 → IsNTorsionFree k (FormalTriangular A B M))
    (hD : IsMulMNDerivation m n D) :
    IsAdditiveMap D ∧ IsMNDerivation m n D :=
  der3 (hTF (m * n * (m + n)) (mul_mul_add_ne_zero_of_pos hm hn)) hD

end TriangularRingSection4

/-! ### 4. Concrete non-unital non-vacuity witness on `Tri(2ℤ, ℤ, 3ℤ)` -/

/-- The off-diagonal projection map `x ↦ ⟨0, x.offDiag, 0⟩` on `FormalTriangular A B M`, which is
a nonzero `(1, 1)`-derivation whenever `M` is nontrivial. -/
def offDiagDerivation (A B M : Type*) [Zero A] [Zero B] :
    FormalTriangular A B M → FormalTriangular A B M :=
  fun x ↦ offDiagMk A B M x.offDiag

/-- Definitional unfolding of `offDiagDerivation`. -/
theorem offDiagDerivation_def (A B M : Type*) [Zero A] [Zero B] :
    offDiagDerivation A B M = fun x ↦ offDiagMk A B M x.offDiag := by rfl

@[simp, grind =]
theorem offDiagDerivation_apply {A B M : Type*} [Zero A] [Zero B]
    (x : FormalTriangular A B M) :
    offDiagDerivation A B M x = offDiagMk A B M x.offDiag := by rfl

/-- On any triangular ring `FormalTriangular A B M`, `offDiagDerivation A B M` satisfies the
multiplicative `(1, 1)`-derivation equation `IsMulMNDerivation 1 1`. -/
theorem isMulMNDerivation_offDiagDerivation {A B M : Type*} [NonUnitalRing A] [NonUnitalRing B]
    [AddCommGroup M] [SMul A M] [SMul Bᵐᵒᵖ M] [IsNonUnitalModule A M] [IsNonUnitalModule Bᵐᵒᵖ M]
    [SMulCommClass A Bᵐᵒᵖ M] :
    IsMulMNDerivation 1 1 (offDiagDerivation A B M) := by
  intro x y
  have hxy : offDiagDerivation A B M (x * y) =
      offDiagDerivation A B M x * y + x * offDiagDerivation A B M y := by
    ext
    · simp
    · simp [IsNonUnitalModule.zero_smul, add_comm]
    · simp
  rw [hxy, mul_one, ← smul_add]
  rfl

/-- Every nonzero integer `k` is torsion-free on $\mathrm{Tri}(2\mathbb{Z}, \mathbb{Z},
3\mathbb{Z})$. -/
theorem isNTorsionFree_evenThreeInt {k : ℤ} (hk : k ≠ 0) :
    IsNTorsionFree k (FormalTriangular EvenInt ThreeInt ℤ) := by
  refine FormalTriangular.isNTorsionFree (MultiplesInt.isNTorsionFree hk)
    (MultiplesInt.isNTorsionFree hk) (isNTorsionFree_iff.mpr fun z hz ↦ ?_)
  simpa [zsmul_eq_mul, hk] using hz

/-- Non-vacuity witness for Theorem 4.1 (`der3` and `der3_of_pos`) on the non-unital triangular
ring $\mathrm{Tri}(2\mathbb{Z}, \mathbb{Z}, 3\mathbb{Z})$: `offDiagDerivation EvenInt ThreeInt ℤ`
is a nonzero map satisfying all hypotheses of Theorem 4.1 for `m = 1 > 0` and `n = 1 > 0`. -/
theorem der3_nonvacuous_evenThreeInt :
    (0 : ℤ) < 1 ∧
      IsNTorsionFree (1 * 1 * (1 + 1)) (FormalTriangular EvenInt ThreeInt ℤ) ∧
      IsMulMNDerivation 1 1 (offDiagDerivation EvenInt ThreeInt ℤ) ∧
      offDiagDerivation EvenInt ThreeInt ℤ (offDiagMk EvenInt ThreeInt ℤ 1) ≠ 0 ∧
      (IsAdditiveMap (offDiagDerivation EvenInt ThreeInt ℤ) ∧
        IsMNDerivation 1 1 (offDiagDerivation EvenInt ThreeInt ℤ)) := by
  have hpos : (0 : ℤ) < 1 := zero_lt_one
  have hTF : IsNTorsionFree (1 * 1 * (1 + 1)) (FormalTriangular EvenInt ThreeInt ℤ) :=
    isNTorsionFree_evenThreeInt (mul_mul_add_ne_zero_of_pos hpos hpos)
  have hMul : IsMulMNDerivation 1 1 (offDiagDerivation EvenInt ThreeInt ℤ) :=
    isMulMNDerivation_offDiagDerivation
  refine ⟨hpos, hTF, hMul, ?_,
    der3_of_pos hpos hpos (fun _ hk ↦ isNTorsionFree_evenThreeInt hk) hMul⟩
  intro h
  have h1 : (1 : ℤ) = 0 := congrArg offDiag h
  exact one_ne_zero h1

end Papers.arxiv_2301_08093
