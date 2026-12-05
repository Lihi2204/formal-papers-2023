module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from: Yuji
Kobayashi and Sin-Ei Takahasi, "Multipliers and weak multipliers of algebras", arXiv:2301.03735
(v1), https://arxiv.org/abs/2301.03735v1. Original paper copyright (c) 2023 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2301_03735/README.md. -/

public import Papers.arxiv_2301_03735.ThreeDimDefs

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Three-Dimensional Associative Algebras: Unital and Curled Families

This module formalizes Section 6, Cases (0) and (i)–(iv) of Yuji Kobayashi and Sin-Ei Takahasi,
*Multipliers and weak multipliers of algebras* (`arXiv:2301.03735v1`), determining $M'(A)$,
$M(A)$, $LM'(A)$, and $LM(A)$ for:

- The five unital 3-dimensional associative algebras $U_0, U_1, U_2, U_3, U_4$ (Case (i));
- The five curled 3-dimensional associative algebras $C_0, C_1, C_2, C_3, C_4$
  (Cases (0), (ii), (iii), (iv)).

## Main declarations

- `Papers.arxiv_2301_03735.u0Table`, `Papers.arxiv_2301_03735.u1Table`,
  `Papers.arxiv_2301_03735.u2Table`, `Papers.arxiv_2301_03735.u3Table`,
  `Papers.arxiv_2301_03735.u4Table`
- `Papers.arxiv_2301_03735.c0Table`, `Papers.arxiv_2301_03735.c1Table`,
  `Papers.arxiv_2301_03735.c2Table`, `Papers.arxiv_2301_03735.c3Table`,
  `Papers.arxiv_2301_03735.c4Table`
- Characterization theorems for `IsWeakMultiplier`, `IsMultiplier`, `LM'(A)`, and `LM(A)` on
  each of $U_0, \dots, U_4$ and $C_0, \dots, C_4$.

## Source correspondence

- `main.tex` (`arXiv:2301.03735v1`):
  - Section 6, Case (0): $C_0$ (`c0_isWeakMultiplier`, `c0_isMultiplier_iff`)
  - Section 6, Case (i): $U_0, U_1, U_2, U_3, U_4$ (`u0_isWeakMultiplier_iff`,
    `u1_isWeakMultiplier_iff`, `u2_isWeakMultiplier_iff`, `u3_isWeakMultiplier_iff`,
    `u4_isWeakMultiplier_iff`, and corresponding `*_isMultiplier_iff` and `*_matOfLinear_*`)
  - Section 6, Case (ii): $C_1$ (`c1_isWeakMultiplier_iff`, `c1_isMultiplier_iff`,
    `c1_linearWeakMultiplier_iff_mat3`, `c1_linearMultiplier_iff_mat3`)
  - Section 6, Case (iii): $C_2$ (`c2_isWeakMultiplier_iff`, `c2_isMultiplier_iff`,
    `c2_linearMultiplier_iff_mat3`)
  - Section 6, Case (iv): $C_3, C_4$ (`c3_isWeakMultiplier_iff`, `c3_isMultiplier_iff`,
    `c4_isWeakMultiplier_iff`, `c4_isMultiplier_iff`)

## Formalization Notes

In Section 6, Case (iv) (`main.tex:1029`), the quotient $\overline{Z_l}(C_3) =
C_3/\mathrm{Ann}_l(C_3)$ is printed as $A/(Ke+Kg)$ instead of $A/(Ke+Kf)$ (line 1028 correctly
states $\mathrm{Ann}_l(A) = Ke+Kf$).
-/

@[expose] public section

namespace Papers.arxiv_2301_03735

open ThreeDimTable

section Definitions

variable (K : Type*) [CommRing K]

/-- Multiplication table of the unital algebra $U_0$:
`[[e, f, g], [f, 0, 0], [g, 0, 0]]`. -/
@[reducible] def u0Table : ThreeDimTable K :=
  ofEntries (vec3 1 0 0) (vec3 0 1 0) (vec3 0 0 1)
            (vec3 0 1 0) (vec3 0 0 0) (vec3 0 0 0)
            (vec3 0 0 1) (vec3 0 0 0) (vec3 0 0 0)

/-- Multiplication table of the unital algebra $U_1$:
`[[e, f, g], [f, 0, f], [g, -f, e]]`. -/
@[reducible] def u1Table : ThreeDimTable K :=
  ofEntries (vec3 1 0 0) (vec3 0 1 0)    (vec3 0 0 1)
            (vec3 0 1 0) (vec3 0 0 0)    (vec3 0 1 0)
            (vec3 0 0 1) (vec3 0 (-1) 0) (vec3 1 0 0)

/-- Multiplication table of the unital algebra $U_2$:
`[[e, 0, 0], [0, f, 0], [0, 0, g]]`. -/
@[reducible] def u2Table : ThreeDimTable K :=
  ofEntries (vec3 1 0 0) (vec3 0 0 0) (vec3 0 0 0)
            (vec3 0 0 0) (vec3 0 1 0) (vec3 0 0 0)
            (vec3 0 0 0) (vec3 0 0 0) (vec3 0 0 1)

/-- Multiplication table of the unital algebra $U_3$:
`[[e, 0, 0], [0, f, g], [0, g, 0]]`. -/
@[reducible] def u3Table : ThreeDimTable K :=
  ofEntries (vec3 1 0 0) (vec3 0 0 0) (vec3 0 0 0)
            (vec3 0 0 0) (vec3 0 1 0) (vec3 0 0 1)
            (vec3 0 0 0) (vec3 0 0 1) (vec3 0 0 0)

/-- Multiplication table of the unital algebra $U_4$:
`[[e, f, g], [f, g, 0], [g, 0, 0]]`. -/
@[reducible] def u4Table : ThreeDimTable K :=
  ofEntries (vec3 1 0 0) (vec3 0 1 0) (vec3 0 0 1)
            (vec3 0 1 0) (vec3 0 0 1) (vec3 0 0 0)
            (vec3 0 0 1) (vec3 0 0 0) (vec3 0 0 0)

/-- Multiplication table of the zero curled algebra $C_0$. -/
@[reducible] def c0Table : ThreeDimTable K :=
  ofEntries (vec3 0 0 0) (vec3 0 0 0) (vec3 0 0 0)
            (vec3 0 0 0) (vec3 0 0 0) (vec3 0 0 0)
            (vec3 0 0 0) (vec3 0 0 0) (vec3 0 0 0)

/-- Multiplication table of the curled algebra $C_1$:
`[[0, 0, 0], [0, 0, e], [0, -e, 0]]`. -/
@[reducible] def c1Table : ThreeDimTable K :=
  ofEntries (vec3 0 0 0) (vec3 0 0 0)    (vec3 0 0 0)
            (vec3 0 0 0) (vec3 0 0 0)    (vec3 1 0 0)
            (vec3 0 0 0) (vec3 (-1) 0 0) (vec3 0 0 0)

/-- First coordinate of a product in `c1Table K`. -/
theorem c1Table_mul_fst (u v : (c1Table K).Alg) :
    (u * v).fst = u.snd * v.thd - u.thd * v.snd := by
  simp [c1Table]; ring

/-- Second coordinate of a product in `c1Table K`. -/
theorem c1Table_mul_snd (u v : (c1Table K).Alg) :
    (u * v).snd = 0 := by
  simp [c1Table]

/-- Third coordinate of a product in `c1Table K`. -/
theorem c1Table_mul_thd (u v : (c1Table K).Alg) :
    (u * v).thd = 0 := by
  simp [c1Table]

/-- Multiplication table of the curled algebra $C_2$:
`[[0, 0, 0], [e, f, 0], [0, g, 0]]`. -/
@[reducible] def c2Table : ThreeDimTable K :=
  ofEntries (vec3 0 0 0) (vec3 0 0 0) (vec3 0 0 0)
            (vec3 1 0 0) (vec3 0 1 0) (vec3 0 0 0)
            (vec3 0 0 0) (vec3 0 0 1) (vec3 0 0 0)

/-- Multiplication table of the curled algebra $C_3$:
`[[0, 0, 0], [0, 0, 0], [e, f, g]]`. -/
@[reducible] def c3Table : ThreeDimTable K :=
  ofEntries (vec3 0 0 0) (vec3 0 0 0) (vec3 0 0 0)
            (vec3 0 0 0) (vec3 0 0 0) (vec3 0 0 0)
            (vec3 1 0 0) (vec3 0 1 0) (vec3 0 0 1)

/-- Multiplication table of the curled algebra $C_4 = C_3^t$:
`[[0, 0, e], [0, 0, f], [0, 0, g]]`. -/
@[reducible] def c4Table : ThreeDimTable K :=
  (c3Table K).transpose

end Definitions

section AssocAndUnits

variable (K : Type*) [CommRing K]

theorem u0Table_isAssociative : (u0Table K).IsAssociative := by
  rw [isAssociative_iff_coeff]; intro i j k m
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases m <;> simp [u0Table]

theorem u1Table_isAssociative : (u1Table K).IsAssociative := by
  rw [isAssociative_iff_coeff]; intro i j k m
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases m <;> simp [u1Table]

theorem u2Table_isAssociative : (u2Table K).IsAssociative := by
  rw [isAssociative_iff_coeff]; intro i j k m
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases m <;> simp [u2Table]

theorem u3Table_isAssociative : (u3Table K).IsAssociative := by
  rw [isAssociative_iff_coeff]; intro i j k m
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases m <;> simp [u3Table]

theorem u4Table_isAssociative : (u4Table K).IsAssociative := by
  rw [isAssociative_iff_coeff]; intro i j k m
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases m <;> simp [u4Table]

theorem c0Table_isAssociative : (c0Table K).IsAssociative := by
  rw [isAssociative_iff_coeff]; intro i j k m
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases m <;> simp [c0Table]

theorem c1Table_isAssociative : (c1Table K).IsAssociative := by
  rw [isAssociative_iff_coeff]; intro i j k m
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases m <;> simp [c1Table]

theorem c2Table_isAssociative : (c2Table K).IsAssociative := by
  rw [isAssociative_iff_coeff]; intro i j k m
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases m <;> simp [c2Table]

theorem c3Table_isAssociative : (c3Table K).IsAssociative := by
  rw [isAssociative_iff_coeff]; intro i j k m
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases m <;> simp [c3Table]

theorem c4Table_isAssociative : (c4Table K).IsAssociative := by
  rw [isAssociative_iff_coeff]; intro i j k m
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases m <;> simp [c4Table, c3Table]

theorem u0_one_mul (x : (u0Table K).Alg) : (u0Table K).e * x = x := by
  ext <;> simp [u0Table]

theorem u0_mul_one (x : (u0Table K).Alg) : x * (u0Table K).e = x := by
  ext <;> simp [u0Table]

theorem u1_one_mul (x : (u1Table K).Alg) : (u1Table K).e * x = x := by
  ext <;> simp [u1Table]

theorem u1_mul_one (x : (u1Table K).Alg) : x * (u1Table K).e = x := by
  ext <;> simp [u1Table]

theorem u2_one_mul (x : (u2Table K).Alg) :
    ((u2Table K).e + (u2Table K).f + (u2Table K).g) * x = x := by
  ext <;> simp [u2Table]

theorem u2_mul_one (x : (u2Table K).Alg) :
    x * ((u2Table K).e + (u2Table K).f + (u2Table K).g) = x := by
  ext <;> simp [u2Table]

theorem u3_one_mul (x : (u3Table K).Alg) : ((u3Table K).e + (u3Table K).f) * x = x := by
  ext <;> simp [u3Table]

theorem u3_mul_one (x : (u3Table K).Alg) : x * ((u3Table K).e + (u3Table K).f) = x := by
  ext <;> simp [u3Table]

theorem u4_one_mul (x : (u4Table K).Alg) : (u4Table K).e * x = x := by
  ext <;> simp [u4Table]

theorem u4_mul_one (x : (u4Table K).Alg) : x * (u4Table K).e = x := by
  ext <;> simp [u4Table]

end AssocAndUnits

/-! ### Case (0): $C_0$ (zero algebra) -/

section CaseC0

variable {K : Type*} [CommRing K]

/-- Section 6, Case (0) ($C_0$): every map $T : C_0 \to C_0$ is a weak multiplier. -/
theorem c0_isWeakMultiplier (T : (c0Table K).Alg → (c0Table K).Alg) : IsWeakMultiplier T :=
  isWeakMultiplier_of_mul_eq_zero (fun x y ↦ by ext <;> simp [c0Table]) T

/-- Section 6, Case (0) ($C_0$): $T : C_0 \to C_0$ is a multiplier iff $T(0) = 0$. -/
theorem c0_isMultiplier_iff (T : (c0Table K).Alg → (c0Table K).Alg) :
    IsMultiplier T ↔ T 0 = 0 :=
  isMultiplier_iff_map_zero_of_mul_eq_zero (fun x y ↦ by ext <;> simp [c0Table]) T

end CaseC0

/-! ### Case (i): Unital algebras $U_0, U_1, U_2, U_3, U_4$ -/

section CaseUnital

variable {K : Type*} [CommRing K]

private theorem u_unital_weakMultiplier_iff {M : ThreeDimTable K}
    (hassoc : M.IsAssociative) (one : M.Alg)
    (hl : ∀ x : M.Alg, one * x = x) (hr : ∀ x : M.Alg, x * one = x)
    (T : M.Alg → M.Alg) :
    IsWeakMultiplier T ↔ (∀ y : M.Alg, T one * y = y * T one) ∧ ∀ x : M.Alg, T x = T one * x := by
  let _ : NonUnitalRing M.Alg := nonUnitalRingOfIsAssociative M hassoc
  constructor
  · intro hT
    have hTe := eq_mulLeft_of_isLeftIdentity (K := K) hl hT
    have hZc := mem_algCenter_of_isRightIdentity (K := K) hr hTe.1
    exact ⟨hZc, hTe.2.1⟩
  · rintro ⟨hZc, hTe⟩ x y
    rw [hTe y, hTe x, ← mul_assoc, hZc x, mul_assoc]

private theorem u_unital_multiplier_iff {M : ThreeDimTable K}
    (hassoc : M.IsAssociative) (one : M.Alg)
    (hl : ∀ x : M.Alg, one * x = x) (hr : ∀ x : M.Alg, x * one = x)
    (T : M.Alg → M.Alg) :
    IsMultiplier T ↔ (∀ y : M.Alg, T one * y = y * T one) ∧ ∀ x : M.Alg, T x = T one * x := by
  let _ : NonUnitalRing M.Alg := nonUnitalRingOfIsAssociative M hassoc
  constructor
  · intro hT
    exact (u_unital_weakMultiplier_iff hassoc one hl hr T).mp hT.isWeakMultiplier
  · rintro ⟨hZc, hTe⟩
    have hw : IsWeakMultiplier T :=
      (u_unital_weakMultiplier_iff hassoc one hl hr T).mpr ⟨hZc, hTe⟩
    have he := eq_mulLeft_of_isLeftIdentity (K := K) hl hw
    exact he.2.2.2

/-- Section 6, Case (i) ($U_0$): $T$ is a weak multiplier iff $T = l_a$ for some $a \in U_0$. -/
theorem u0_isWeakMultiplier_iff (T : (u0Table K).Alg → (u0Table K).Alg) :
    IsWeakMultiplier T ↔ ∃ a : (u0Table K).Alg, ∀ x : (u0Table K).Alg, T x = a * x := by
  rw [u_unital_weakMultiplier_iff (u0Table_isAssociative K) (u0Table K).e
    (u0_one_mul K) (u0_mul_one K)]
  refine ⟨fun ⟨_, h⟩ ↦ ⟨T (u0Table K).e, h⟩, ?_⟩
  rintro ⟨a, ha⟩
  have h1 : T (u0Table K).e = a := by rw [ha, u0_mul_one]
  rw [h1]
  refine ⟨fun y ↦ ?_, ha⟩
  ext <;> simp [u0Table] <;> ring

/-- Section 6, Case (i) ($U_0$): $T$ is a multiplier iff $T = l_a$ for some $a \in U_0$. -/
theorem u0_isMultiplier_iff (T : (u0Table K).Alg → (u0Table K).Alg) :
    IsMultiplier T ↔ ∃ a : (u0Table K).Alg, ∀ x : (u0Table K).Alg, T x = a * x := by
  let _ : NonUnitalRing (u0Table K).Alg := nonUnitalRingOfIsAssociative _ (u0Table_isAssociative K)
  constructor
  · intro hT; exact (u0_isWeakMultiplier_iff T).mp hT.isWeakMultiplier
  · intro h
    have hw := (u0_isWeakMultiplier_iff T).mpr h
    exact (eq_mulLeft_of_isLeftIdentity (K := K) (u0_one_mul K) hw).2.2.2

/-- Section 6, Case (i) ($U_2$): $T$ is a (weak) multiplier iff $T = l_a$ for some $a \in U_2$. -/
theorem u2_isWeakMultiplier_iff (T : (u2Table K).Alg → (u2Table K).Alg) :
    IsWeakMultiplier T ↔ ∃ a : (u2Table K).Alg, ∀ x : (u2Table K).Alg, T x = a * x := by
  rw [u_unital_weakMultiplier_iff (u2Table_isAssociative K)
    ((u2Table K).e + (u2Table K).f + (u2Table K).g) (u2_one_mul K) (u2_mul_one K)]
  refine ⟨fun ⟨_, h⟩ ↦ ⟨T _, h⟩, ?_⟩
  rintro ⟨a, ha⟩
  have h1 : T ((u2Table K).e + (u2Table K).f + (u2Table K).g) = a := by rw [ha, u2_mul_one]
  rw [h1]
  refine ⟨fun y ↦ ?_, ha⟩
  ext <;> simp [u2Table] <;> ring

/-- Section 6, Case (i) ($U_2$): $T$ is a multiplier iff $T = l_a$ for some $a \in U_2$. -/
theorem u2_isMultiplier_iff (T : (u2Table K).Alg → (u2Table K).Alg) :
    IsMultiplier T ↔ ∃ a : (u2Table K).Alg, ∀ x : (u2Table K).Alg, T x = a * x := by
  let _ : NonUnitalRing (u2Table K).Alg := nonUnitalRingOfIsAssociative _ (u2Table_isAssociative K)
  constructor
  · intro hT; exact (u2_isWeakMultiplier_iff T).mp hT.isWeakMultiplier
  · intro h
    have hw := (u2_isWeakMultiplier_iff T).mpr h
    exact (eq_mulLeft_of_isLeftIdentity (K := K) (u2_one_mul K) hw).2.2.2

/-- Section 6, Case (i) ($U_3$): $T$ is a (weak) multiplier iff $T = l_a$ for some $a \in U_3$. -/
theorem u3_isWeakMultiplier_iff (T : (u3Table K).Alg → (u3Table K).Alg) :
    IsWeakMultiplier T ↔ ∃ a : (u3Table K).Alg, ∀ x : (u3Table K).Alg, T x = a * x := by
  rw [u_unital_weakMultiplier_iff (u3Table_isAssociative K)
    ((u3Table K).e + (u3Table K).f) (u3_one_mul K) (u3_mul_one K)]
  refine ⟨fun ⟨_, h⟩ ↦ ⟨T _, h⟩, ?_⟩
  rintro ⟨a, ha⟩
  have h1 : T ((u3Table K).e + (u3Table K).f) = a := by rw [ha, u3_mul_one]
  rw [h1]
  refine ⟨fun y ↦ ?_, ha⟩
  ext <;> simp [u3Table] <;> ring

/-- Section 6, Case (i) ($U_3$): $T$ is a multiplier iff $T = l_a$ for some $a \in U_3$. -/
theorem u3_isMultiplier_iff (T : (u3Table K).Alg → (u3Table K).Alg) :
    IsMultiplier T ↔ ∃ a : (u3Table K).Alg, ∀ x : (u3Table K).Alg, T x = a * x := by
  let _ : NonUnitalRing (u3Table K).Alg := nonUnitalRingOfIsAssociative _ (u3Table_isAssociative K)
  constructor
  · intro hT; exact (u3_isWeakMultiplier_iff T).mp hT.isWeakMultiplier
  · intro h
    have hw := (u3_isWeakMultiplier_iff T).mpr h
    exact (eq_mulLeft_of_isLeftIdentity (K := K) (u3_one_mul K) hw).2.2.2

/-- Section 6, Case (i) ($U_4$): $T$ is a (weak) multiplier iff $T = l_a$ for some $a \in U_4$. -/
theorem u4_isWeakMultiplier_iff (T : (u4Table K).Alg → (u4Table K).Alg) :
    IsWeakMultiplier T ↔ ∃ a : (u4Table K).Alg, ∀ x : (u4Table K).Alg, T x = a * x := by
  rw [u_unital_weakMultiplier_iff (u4Table_isAssociative K) (u4Table K).e
    (u4_one_mul K) (u4_mul_one K)]
  refine ⟨fun ⟨_, h⟩ ↦ ⟨T (u4Table K).e, h⟩, ?_⟩
  rintro ⟨a, ha⟩
  have h1 : T (u4Table K).e = a := by rw [ha, u4_mul_one]
  rw [h1]
  refine ⟨fun y ↦ ?_, ha⟩
  ext <;> simp [u4Table] <;> ring

/-- Section 6, Case (i) ($U_4$): $T$ is a multiplier iff $T = l_a$ for some $a \in U_4$. -/
theorem u4_isMultiplier_iff (T : (u4Table K).Alg → (u4Table K).Alg) :
    IsMultiplier T ↔ ∃ a : (u4Table K).Alg, ∀ x : (u4Table K).Alg, T x = a * x := by
  let _ : NonUnitalRing (u4Table K).Alg := nonUnitalRingOfIsAssociative _ (u4Table_isAssociative K)
  constructor
  · intro hT; exact (u4_isWeakMultiplier_iff T).mp hT.isWeakMultiplier
  · intro h
    have hw := (u4_isWeakMultiplier_iff T).mpr h
    exact (eq_mulLeft_of_isLeftIdentity (K := K) (u4_one_mul K) hw).2.2.2

/-- Section 6, Case (i) ($U_1$, $\mathrm{char}\,K \ne 2$): $Z(U_1) = Ke$, so every (weak)
multiplier of $U_1$ is scalar multiplication $S_a$ for some $a \in K$. -/
theorem u1_isWeakMultiplier_iff (h2 : ∀ x : K, (2 : K) * x = 0 → x = 0)
    (T : (u1Table K).Alg → (u1Table K).Alg) :
    IsWeakMultiplier T ↔ ∃ a : K, ∀ x : (u1Table K).Alg, T x = a • x := by
  rw [u_unital_weakMultiplier_iff (u1Table_isAssociative K) (u1Table K).e
    (u1_one_mul K) (u1_mul_one K)]
  constructor
  · rintro ⟨hZc, hTe⟩
    have hf : -(T (u1Table K).e).thd = (T (u1Table K).e).thd := by
      simpa using congrArg Alg.snd (hZc (u1Table K).f)
    have hg : (T (u1Table K).e).snd = -(T (u1Table K).e).snd := by
      simpa using congrArg Alg.snd (hZc (u1Table K).g)
    have hc : (T (u1Table K).e).thd = 0 :=
      h2 _ (by linear_combination -hf)
    have hb : (T (u1Table K).e).snd = 0 :=
      h2 _ (by linear_combination hg)
    refine ⟨(T (u1Table K).e).fst, fun x ↦ ?_⟩
    rw [hTe x]
    ext <;> simp [u1Table, hb, hc]
  · rintro ⟨a, ha⟩
    have h1 : T (u1Table K).e = a • (u1Table K).e := ha (u1Table K).e
    rw [h1]
    refine ⟨fun y ↦ ?_, fun x ↦ ?_⟩
    · ext <;> simp [u1Table] <;> ring
    · rw [ha x]; ext <;> simp [u1Table]

/-- Section 6, Case (i) ($U_1$, $\mathrm{char}\,K \ne 2$): $T$ is a multiplier iff $T = S_a$ for
some $a \in K$. -/
theorem u1_isMultiplier_iff (h2 : ∀ x : K, (2 : K) * x = 0 → x = 0)
    (T : (u1Table K).Alg → (u1Table K).Alg) :
    IsMultiplier T ↔ ∃ a : K, ∀ x : (u1Table K).Alg, T x = a • x := by
  let _ : NonUnitalRing (u1Table K).Alg := nonUnitalRingOfIsAssociative _ (u1Table_isAssociative K)
  constructor
  · intro hT; exact (u1_isWeakMultiplier_iff h2 T).mp hT.isWeakMultiplier
  · intro h
    have hw := (u1_isWeakMultiplier_iff h2 T).mpr h
    exact (eq_mulLeft_of_isLeftIdentity (K := K) (u1_one_mul K) hw).2.2.2

end CaseUnital

/-! ### Case (ii): Curled algebra $C_1$ -/

section CaseC1

variable {K : Type*} [CommRing K]

/-- Section 6, Case (ii) ($C_1$): $A_0 = Ke$. -/
theorem c1_mem_biAnnihilator_iff (x : (c1Table K).Alg) :
    x ∈ biAnnihilator K (c1Table K).Alg ↔ x.snd = 0 ∧ x.thd = 0 := by
  rw [mem_biAnnihilator_iff_basis]
  constructor
  · rintro ⟨hl, _⟩
    have h1 : x.thd = 0 := by simpa using congrArg Alg.fst (hl 1)
    have h2 : -x.snd = 0 := by simpa using congrArg Alg.fst (hl 2)
    exact ⟨neg_eq_zero.mp h2, h1⟩
  · rintro ⟨hs, ht⟩
    refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩ <;> fin_cases i <;>
      ext <;> simp [c1Table, hs, ht]

/-- Section 6, Case (ii) ($C_1$, $\mathrm{char}\,K \ne 2$): $M'(C_1) = \{T_q \mid q \in K\} \oplus
(Ke)^A$. -/
theorem c1_isWeakMultiplier_iff (h2 : ∀ x : K, (2 : K) * x = 0 → x = 0)
    (T : (c1Table K).Alg → (c1Table K).Alg) :
    IsWeakMultiplier T ↔
      ∃ (q : K) (R : (c1Table K).Alg → K),
        ∀ u : (c1Table K).Alg, T u = (c1Table K).mkVec (R u) (q * u.snd) (q * u.thd) := by
  constructor
  · intro hT
    have hf : (T (c1Table K).f).thd = -(T (c1Table K).f).thd := by
      simpa using congrArg Alg.fst (hT (c1Table K).f (c1Table K).f)
    have hg : -(T (c1Table K).g).snd = (T (c1Table K).g).snd := by
      simpa using congrArg Alg.fst (hT (c1Table K).g (c1Table K).g)
    have hfg : (T (c1Table K).g).thd = (T (c1Table K).f).snd := by
      simpa using congrArg Alg.fst (hT (c1Table K).f (c1Table K).g)
    have ht : (T (c1Table K).f).thd = 0 := h2 _ (by linear_combination hf)
    have hr : (T (c1Table K).g).snd = 0 := h2 _ (by linear_combination -hg)
    have hqu : (T (c1Table K).f).snd = (T (c1Table K).g).thd := by linear_combination -hfg
    let q : K := (T (c1Table K).f).snd
    refine ⟨q, fun u ↦ (T u).fst, fun u ↦ ?_⟩
    have hfu : (T u).thd = (T (c1Table K).f).snd * u.thd - (T (c1Table K).f).thd * u.snd := by
      simpa [sub_eq_add_neg] using congrArg Alg.fst (hT (c1Table K).f u)
    have hgu : -(T u).snd = (T (c1Table K).g).snd * u.thd - (T (c1Table K).g).thd * u.snd := by
      simpa [sub_eq_add_neg] using congrArg Alg.fst (hT (c1Table K).g u)
    ext
    · rfl
    · simp only [mkVec_snd, q, hqu, hr] at *; linear_combination -hgu
    · simp only [mkVec_thd, q, ht] at *; linear_combination hfu
  · rintro ⟨q, R, hT⟩ x y
    rw [hT x, hT y]
    ext <;> simp [c1Table]; ring

/-- Section 6, Case (ii) ($C_1$, $\mathrm{char}\,K \ne 2$): $LM'(C_1) = \{\mathrm{mat3}\ a\ b\ c\
0\ q\ 0\ 0\ 0\ q \mid a,b,c,q \in K\}$. -/
theorem c1_linearWeakMultiplier_iff_mat3 (h2 : ∀ x : K, (2 : K) * x = 0 → x = 0)
    (T : Module.End K (c1Table K).Alg) :
    IsWeakMultiplier T ↔
      ∃ a b c q : K, matOfLinear (c1Table K) T = mat3 a b c 0 q 0 0 0 q := by
  rw [c1_isWeakMultiplier_iff h2]
  constructor
  · rintro ⟨q, R, hT⟩
    refine ⟨(T (c1Table K).e).fst, (T (c1Table K).f).fst, (T (c1Table K).g).fst, q, ?_⟩
    rw [matOfLinear_eq_mat3_iff]
    refine ⟨?_, ?_, ?_⟩
    · rw [hT (c1Table K).e]; ext <;> simp
    · rw [hT (c1Table K).f]; ext <;> simp
    · rw [hT (c1Table K).g]; ext <;> simp
  · rintro ⟨a, b, c, q, hmat⟩
    rw [matOfLinear_eq_mat3_iff] at hmat
    rcases hmat with ⟨he, hf, hg⟩
    refine ⟨q, fun u ↦ a * u.fst + b * u.snd + c * u.thd, fun u ↦ ?_⟩
    rw [linear_apply_eq (c1Table K) T u, he, hf, hg]
    ext <;> simp <;> ring

/-- Section 6, Case (ii) ($C_1$, $\mathrm{char}\,K \ne 2$): $M(C_1) = \{S_q \mid q \in K\} \oplus
\{R \in (Ke)^A \mid R(Ke) = \{0\}\}$. -/
theorem c1_isMultiplier_iff (h2 : ∀ x : K, (2 : K) * x = 0 → x = 0)
    (T : (c1Table K).Alg → (c1Table K).Alg) :
    IsMultiplier T ↔
      ∃ (q : K) (R : (c1Table K).Alg → K),
        (∀ x : K, R ((c1Table K).mkVec x 0 0) = 0) ∧
          ∀ u : (c1Table K).Alg, T u = q • u + (c1Table K).mkVec (R u) 0 0 := by
  rw [isMultiplier_iff_isWeakMultiplier_and_map_mul, c1_isWeakMultiplier_iff h2]
  constructor
  · rintro ⟨⟨q, R, hT⟩, hmul⟩
    refine ⟨q, fun u ↦ R u - q * u.fst, fun x ↦ ?_, fun u ↦ ?_⟩
    · have hm := congrArg Alg.fst (hmul (x • (c1Table K).f) (c1Table K).g)
      have hprod : ((x • (c1Table K).f) * (c1Table K).g) = (c1Table K).mkVec x 0 0 := by
        ext <;> simp [c1Table]
      rw [hprod, hT, hT] at hm
      have hm' : R ((c1Table K).mkVec x 0 0) = x * q := by simpa using hm
      simp only [mkVec_fst]
      linear_combination hm'
    · rw [hT u]; ext <;> simp
  · rintro ⟨q, R, hR0, hT⟩
    refine ⟨⟨q, fun u ↦ q * u.fst + R u, fun u ↦ ?_⟩, fun x y ↦ ?_⟩
    · rw [hT u]; ext <;> simp
    · have hxy : x * y = (c1Table K).mkVec (x.snd * y.thd - x.thd * y.snd) 0 0 := by
        ext <;> simp [c1Table]; ring
      rw [hxy, hT ((c1Table K).mkVec _ 0 0), hR0, hT y]
      ext <;> simp [c1Table]; ring

/-- Section 6, Case (ii) ($C_1$, $\mathrm{char}\,K \ne 2$): $LM(C_1) = \{\mathrm{mat3}\ a\ b\ c\
0\ a\ 0\ 0\ 0\ a \mid a,b,c \in K\}$. -/
theorem c1_linearMultiplier_iff_mat3 (h2 : ∀ x : K, (2 : K) * x = 0 → x = 0)
    (T : Module.End K (c1Table K).Alg) :
    IsMultiplier T ↔
      ∃ a b c : K, matOfLinear (c1Table K) T = mat3 a b c 0 a 0 0 0 a := by
  rw [c1_isMultiplier_iff h2]
  constructor
  · rintro ⟨a, R, hR0, hT⟩
    refine ⟨a, R (c1Table K).f, R (c1Table K).g, ?_⟩
    rw [matOfLinear_eq_mat3_iff]
    have hRe : R (c1Table K).e = 0 := hR0 1
    refine ⟨?_, ?_, ?_⟩
    · rw [hT (c1Table K).e, hRe]; ext <;> simp
    · rw [hT (c1Table K).f]; ext <;> simp
    · rw [hT (c1Table K).g]; ext <;> simp
  · rintro ⟨a, b, c, hmat⟩
    rw [matOfLinear_eq_mat3_iff] at hmat
    rcases hmat with ⟨he, hf, hg⟩
    refine ⟨a, fun u ↦ b * u.snd + c * u.thd, fun x ↦ by simp, fun u ↦ ?_⟩
    rw [linear_apply_eq (c1Table K) T u, he, hf, hg]
    ext <;> simp <;> ring

end CaseC1

/-! ### Cases (iii) and (iv): Curled algebras $C_2, C_3, C_4$ -/

section CaseC2C3C4

variable {K : Type*} [CommRing K]

/-- Section 6, Case (iii) ($C_2$): $A_0 = \{0\}$. -/
theorem c2_biAnnihilator_eq_bot : biAnnihilator K (c2Table K).Alg = ⊥ := by
  rw [eq_bot_iff]
  intro x hx
  rw [mem_biAnnihilator_iff_basis] at hx
  rw [Submodule.mem_bot]
  have h1 : x.fst = 0 := by simpa using congrArg Alg.fst (hx.2 1)
  have h2 : x.snd = 0 := by simpa using congrArg Alg.snd (hx.1 1)
  have h3 : x.thd = 0 := by simpa using congrArg Alg.thd (hx.1 1)
  ext <;> simp [h1, h2, h3]

/-- Section 6, Case (iii) ($C_2$): every weak multiplier of $C_2$ is scalar multiplication
$S_a = a \cdot \mathrm{id}$. -/
theorem c2_isWeakMultiplier_iff (T : (c2Table K).Alg → (c2Table K).Alg) :
    IsWeakMultiplier T ↔ ∃ a : K, ∀ x : (c2Table K).Alg, T x = a • x := by
  constructor
  · intro hT
    have hlin : IsLinearMap K T := by
      let _ : NonUnitalRing (c2Table K).Alg :=
        nonUnitalRingOfIsAssociative _ (c2Table_isAssociative K)
      exact isLinearMap_of_biAnnihilator_eq_bot hT c2_biAnnihilator_eq_bot
    let Tlin : Module.End K (c2Table K).Alg := hlin.mk' T
    have hw : IsWeakMultiplier Tlin := hT
    rw [isWeakMultiplier_linear_iff_basis_eq] at hw
    have hp : (Tlin (c2Table K).e).snd = 0 := by
      simpa using (congrArg Alg.snd (hw 0 1)).symm
    have hs : (Tlin (c2Table K).e).thd = 0 := by
      simpa using (congrArg Alg.thd (hw 0 1)).symm
    have hc : (Tlin (c2Table K).g).fst = 0 := by
      simpa using congrArg Alg.fst (hw 1 2)
    have hr : (Tlin (c2Table K).g).snd = 0 := by
      simpa using congrArg Alg.snd (hw 1 2)
    have hb : (Tlin (c2Table K).f).fst = 0 := by
      simpa using congrArg Alg.fst (hw 1 1)
    have ht : (Tlin (c2Table K).f).thd = 0 := by
      simpa using (congrArg Alg.thd (hw 1 1)).symm
    have hq : (Tlin (c2Table K).f).snd = (Tlin (c2Table K).e).fst := by
      simpa using (congrArg Alg.fst (hw 1 0)).symm
    have hu : (Tlin (c2Table K).g).thd = (Tlin (c2Table K).f).snd := by
      simpa using (congrArg Alg.thd (hw 2 1)).symm
    refine ⟨(Tlin (c2Table K).e).fst, fun x ↦ ?_⟩
    change Tlin x = _
    rw [linear_apply_eq (c2Table K) Tlin x]
    ext <;> simp [hb, hc, hp, hq, hr, hs, ht, hu] <;> ring
  · rintro ⟨a, ha⟩
    have heq : T = fun x ↦ a • x := funext ha
    rw [heq]
    exact (isMultiplier_smul_id a).isWeakMultiplier

/-- Section 6, Case (iii) ($C_2$): $T$ is a multiplier iff $T = S_a$ for some $a \in K$. -/
theorem c2_isMultiplier_iff (T : (c2Table K).Alg → (c2Table K).Alg) :
    IsMultiplier T ↔ ∃ a : K, ∀ x : (c2Table K).Alg, T x = a • x := by
  let _ : NonUnitalRing (c2Table K).Alg := nonUnitalRingOfIsAssociative _ (c2Table_isAssociative K)
  constructor
  · intro hT; exact (c2_isWeakMultiplier_iff T).mp hT.isWeakMultiplier
  · intro h
    have hw := (c2_isWeakMultiplier_iff T).mpr h
    exact isMultiplier_of_isWeakMultiplier_of_biAnnihilator_eq_bot c2_biAnnihilator_eq_bot hw

/-- Section 6, Case (iv) ($C_3$): $g$ is a left identity, $Z_l(C_3) = C_3$, and every (weak)
multiplier of $C_3$ is scalar multiplication $S_a$. -/
theorem c3_isWeakMultiplier_iff (T : (c3Table K).Alg → (c3Table K).Alg) :
    IsWeakMultiplier T ↔ ∃ a : K, ∀ x : (c3Table K).Alg, T x = a • x := by
  have hleft : ∀ x : (c3Table K).Alg, (c3Table K).g * x = x := fun x ↦ by
    ext <;> simp [c3Table]
  constructor
  · intro hT
    have hTe : ∀ x : (c3Table K).Alg, T x = T (c3Table K).g * x := by
      let _ : NonUnitalRing (c3Table K).Alg :=
        nonUnitalRingOfIsAssociative _ (c3Table_isAssociative K)
      exact (eq_mulLeft_of_isLeftIdentity (K := K) hleft hT).2.1
    refine ⟨(T (c3Table K).g).thd, fun x ↦ ?_⟩
    rw [hTe x]
    ext <;> simp [c3Table]
  · rintro ⟨a, ha⟩
    have heq : T = fun x ↦ a • x := funext ha
    rw [heq]
    exact (isMultiplier_smul_id a).isWeakMultiplier

/-- Section 6, Case (iv) ($C_3$): $T$ is a multiplier iff $T = S_a$ for some $a \in K$. -/
theorem c3_isMultiplier_iff (T : (c3Table K).Alg → (c3Table K).Alg) :
    IsMultiplier T ↔ ∃ a : K, ∀ x : (c3Table K).Alg, T x = a • x := by
  have hleft : ∀ x : (c3Table K).Alg, (c3Table K).g * x = x := fun x ↦ by
    ext <;> simp [c3Table]
  let _ : NonUnitalRing (c3Table K).Alg := nonUnitalRingOfIsAssociative _ (c3Table_isAssociative K)
  constructor
  · intro hT; exact (c3_isWeakMultiplier_iff T).mp hT.isWeakMultiplier
  · intro h
    have hw := (c3_isWeakMultiplier_iff T).mpr h
    exact (eq_mulLeft_of_isLeftIdentity (K := K) hleft hw).2.2.2

/-- Section 6, Case (iv) ($C_4 = C_3^t$): $C_4$ is opposite to $C_3$, so every (weak) multiplier
of $C_4$ is scalar multiplication $S_a$. -/
theorem c4_isWeakMultiplier_iff (T : (c4Table K).Alg → (c4Table K).Alg) :
    IsWeakMultiplier T ↔ ∃ a : K, ∀ x : (c4Table K).Alg, T x = a • x := by
  have hright : ∀ x : (c4Table K).Alg, x * (c4Table K).g = x := fun x ↦ by
    ext <;> simp [c4Table, c3Table]
  constructor
  · intro hT
    have hTe : ∀ x : (c4Table K).Alg, T x = x * T (c4Table K).g := by
      let _ : NonUnitalRing (c4Table K).Alg :=
        nonUnitalRingOfIsAssociative _ (c4Table_isAssociative K)
      exact (eq_mulRight_of_isRightIdentity (K := K) hright hT).2.1
    refine ⟨(T (c4Table K).g).thd, fun x ↦ ?_⟩
    rw [hTe x]
    ext <;> simp [c4Table, c3Table] <;> ring
  · rintro ⟨a, ha⟩
    have heq : T = fun x ↦ a • x := funext ha
    rw [heq]
    exact (isMultiplier_smul_id a).isWeakMultiplier

/-- Section 6, Case (iv) ($C_4 = C_3^t$): $T$ is a multiplier iff $T = S_a$ for some $a \in K$. -/
theorem c4_isMultiplier_iff (T : (c4Table K).Alg → (c4Table K).Alg) :
    IsMultiplier T ↔ ∃ a : K, ∀ x : (c4Table K).Alg, T x = a • x := by
  have hright : ∀ x : (c4Table K).Alg, x * (c4Table K).g = x := fun x ↦ by
    ext <;> simp [c4Table, c3Table]
  let _ : NonUnitalRing (c4Table K).Alg := nonUnitalRingOfIsAssociative _ (c4Table_isAssociative K)
  constructor
  · intro hT; exact (c4_isWeakMultiplier_iff T).mp hT.isWeakMultiplier
  · intro h
    have hw := (c4_isWeakMultiplier_iff T).mpr h
    exact (eq_mulRight_of_isRightIdentity (K := K) hright hw).2.2.2

end CaseC2C3C4

end Papers.arxiv_2301_03735
