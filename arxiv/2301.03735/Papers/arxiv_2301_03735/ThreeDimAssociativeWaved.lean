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
# Three-Dimensional Associative Algebras: Waved Families $W_5, \dots, W_{10}$ and $W_3(k)$

This module formalizes Section 6, Cases (xii)–(xv) of Yuji Kobayashi and Sin-Ei Takahasi,
*Multipliers and weak multipliers of algebras* (`arXiv:2301.03735v1`), determining $M'(A)$,
$M(A)$, $LM'(A)$, and $LM(A)$ for the remaining seven waved families:

- $W_5$ and its opposite $W_6 = W_5^t$ (Case (xii));
- $W_7$ and its opposite $W_8 = W_7^t$ (Case (xiii));
- $W_9$ and its opposite $W_{10} = W_9^t$ (Case (xiv));
- The parametric family $W_3(k)$ ($k \in K$), distinguishing $k = 0$ and $k \ne 0$ for weak
  multipliers and treating all $k \in K$ uniformly for multipliers (Case (xv)).

## Main declarations

- `Papers.arxiv_2301_03735.w5Table`, `Papers.arxiv_2301_03735.w6Table`,
  `Papers.arxiv_2301_03735.w7Table`, `Papers.arxiv_2301_03735.w8Table`,
  `Papers.arxiv_2301_03735.w9Table`, `Papers.arxiv_2301_03735.w10Table`,
  `Papers.arxiv_2301_03735.w3Table`
- Characterization theorems for `IsWeakMultiplier`, `IsMultiplier`, `LM'(A)`, and `LM(A)` on
  $W_5, W_6, W_7, W_8, W_9, W_{10}, W_3(k)$.

## Source correspondence

- `main.tex` (`arXiv:2301.03735v1`):
  - Section 6, Case (xii): $W_5, W_6$ (`w5_isWeakMultiplier_iff`, `w5_isMultiplier_iff`,
    `w5_linearWeakMultiplier_iff_mat3`, `w5_linearMultiplier_iff_mat3`,
    `w6_isWeakMultiplier_iff`, `w6_isMultiplier_iff`)
  - Section 6, Case (xiii): $W_7, W_8$ (`w7_isWeakMultiplier_iff`, `w7_isMultiplier_iff`,
    `w8_isWeakMultiplier_iff`, `w8_isMultiplier_iff`)
  - Section 6, Case (xiv): $W_9, W_{10}$ (`w9_isWeakMultiplier_iff`, `w9_isMultiplier_iff`,
    `w10_isWeakMultiplier_iff`, `w10_isMultiplier_iff`)
  - Section 6, Case (xv): $W_3(k)$ (`w3_zero_isWeakMultiplier_iff`,
    `w3_zero_linearWeakMultiplier_iff_mat3`, `w3_ne_zero_isWeakMultiplier_iff`,
    `w3_ne_zero_linearWeakMultiplier_iff_mat3`, `w3_isMultiplier_iff`,
    `w3_linearMultiplier_iff_mat3`)

## Formalization Notes

None for Cases (xii)–(xv).
-/

@[expose] public section

namespace Papers.arxiv_2301_03735

open ThreeDimTable

section Definitions

variable (K : Type*) [CommRing K]

/-- Multiplication table of the waved algebra $W_5$: `[[0, 0, 0], [0, 0, 0], [0, f, g]]`. -/
@[reducible] def w5Table : ThreeDimTable K :=
  ofEntries (vec3 0 0 0) (vec3 0 0 0) (vec3 0 0 0)
            (vec3 0 0 0) (vec3 0 0 0) (vec3 0 0 0)
            (vec3 0 0 0) (vec3 0 1 0) (vec3 0 0 1)

/-- Multiplication table of the waved algebra $W_6 = W_5^t$: `[[0, 0, 0], [0, 0, f], [0, 0, g]]`. -/
@[reducible] def w6Table : ThreeDimTable K :=
  (w5Table K).transpose

/-- Multiplication table of the waved algebra $W_7$: `[[e, 0, 0], [0, 0, 0], [0, f, g]]`. -/
@[reducible] def w7Table : ThreeDimTable K :=
  ofEntries (vec3 1 0 0) (vec3 0 0 0) (vec3 0 0 0)
            (vec3 0 0 0) (vec3 0 0 0) (vec3 0 0 0)
            (vec3 0 0 0) (vec3 0 1 0) (vec3 0 0 1)

/-- Multiplication table of the waved algebra $W_8 = W_7^t$: `[[e, 0, 0], [0, 0, f], [0, 0, g]]`. -/
@[reducible] def w8Table : ThreeDimTable K :=
  (w7Table K).transpose

/-- Multiplication table of the waved algebra $W_9$: `[[0, e, 0], [e, f, 0], [0, g, 0]]`. -/
@[reducible] def w9Table : ThreeDimTable K :=
  ofEntries (vec3 0 0 0) (vec3 1 0 0) (vec3 0 0 0)
            (vec3 1 0 0) (vec3 0 1 0) (vec3 0 0 0)
            (vec3 0 0 0) (vec3 0 0 1) (vec3 0 0 0)

/-- Multiplication table of the waved algebra $W_{10} = W_9^t$:
`[[0, e, 0], [e, f, g], [0, 0, 0]]`. -/
@[reducible] def w10Table : ThreeDimTable K :=
  (w9Table K).transpose

/-- Multiplication table of the parametric waved algebra $W_3(k)$:
`[[0, 0, 0], [0, e, 0], [0, k*e, e]]`. -/
@[reducible] def w3Table (k : K) : ThreeDimTable K :=
  ofEntries (vec3 0 0 0) (vec3 0 0 0) (vec3 0 0 0)
            (vec3 0 0 0) (vec3 1 0 0) (vec3 0 0 0)
            (vec3 0 0 0) (vec3 k 0 0) (vec3 1 0 0)

theorem w5Table_isAssociative : (w5Table K).IsAssociative := by
  rw [isAssociative_iff_coeff]; intro i j k m
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases m <;> simp [w5Table]

theorem w6Table_isAssociative : (w6Table K).IsAssociative := by
  rw [isAssociative_iff_coeff]; intro i j k m
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases m <;> simp [w6Table, w5Table]

theorem w7Table_isAssociative : (w7Table K).IsAssociative := by
  rw [isAssociative_iff_coeff]; intro i j k m
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases m <;> simp [w7Table]

theorem w8Table_isAssociative : (w8Table K).IsAssociative := by
  rw [isAssociative_iff_coeff]; intro i j k m
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases m <;> simp [w8Table, w7Table]

theorem w9Table_isAssociative : (w9Table K).IsAssociative := by
  rw [isAssociative_iff_coeff]; intro i j k m
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases m <;> simp [w9Table]

theorem w10Table_isAssociative : (w10Table K).IsAssociative := by
  rw [isAssociative_iff_coeff]; intro i j k m
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases m <;> simp [w10Table, w9Table]

theorem w3Table_isAssociative (k : K) : (w3Table K k).IsAssociative := by
  rw [isAssociative_iff_coeff]; intro i j l m
  fin_cases i <;> fin_cases j <;> fin_cases l <;> fin_cases m <;> simp [w3Table]

end Definitions

/-! ### Case (xii): Waved algebras $W_5$ and $W_6 = W_5^t$ -/

section CaseW5W6

variable {K : Type*} [CommRing K]

/-- Section 6, Case (xii) ($W_5$): $M'(W_5) = \{S_1^q \mid q \in K\} \oplus (Ke)^A$. -/
theorem w5_isWeakMultiplier_iff (T : (w5Table K).Alg → (w5Table K).Alg) :
    IsWeakMultiplier T ↔
      ∃ (q : K) (R : (w5Table K).Alg → K),
        ∀ u : (w5Table K).Alg, T u = (w5Table K).mkVec (R u) (q * u.snd) (q * u.thd) := by
  constructor
  · intro hT
    let q : K := (T (w5Table K).g).thd
    refine ⟨q, fun u ↦ (T u).fst, fun u ↦ ?_⟩
    have hgu := hT (w5Table K).g u
    have hs : (T u).snd = (T (w5Table K).g).thd * u.snd := by
      simpa using congrArg Alg.snd hgu
    have ht : (T u).thd = (T (w5Table K).g).thd * u.thd := by
      simpa using congrArg Alg.thd hgu
    ext
    · rfl
    · simp only [mkVec_snd]; exact hs
    · simp only [mkVec_thd]; exact ht
  · rintro ⟨q, R, hT⟩ x y
    rw [hT x, hT y]
    ext <;> simp [w5Table] <;> ring

/-- Section 6, Case (xii) ($W_5$): $LM'(W_5) = \{\mathrm{mat3}\ a\ b\ c\ 0\ q\ 0\ 0\ 0\ q\}$. -/
theorem w5_linearWeakMultiplier_iff_mat3 (T : Module.End K (w5Table K).Alg) :
    IsWeakMultiplier T ↔
      ∃ a b c q : K, matOfLinear (w5Table K) T = mat3 a b c 0 q 0 0 0 q := by
  rw [w5_isWeakMultiplier_iff]
  constructor
  · rintro ⟨q, R, hT⟩
    refine ⟨R (w5Table K).e, R (w5Table K).f, R (w5Table K).g, q, ?_⟩
    rw [matOfLinear_eq_mat3_iff]
    refine ⟨?_, ?_, ?_⟩ <;> rw [hT] <;> ext <;> simp
  · rintro ⟨a, b, c, q, hmat⟩
    rw [matOfLinear_eq_mat3_iff] at hmat
    rcases hmat with ⟨he, hf, hg⟩
    refine ⟨q, fun v ↦ a * v.fst + b * v.snd + c * v.thd, fun v ↦ ?_⟩
    rw [linear_apply_eq (w5Table K) T v, he, hf, hg]
    ext <;> simp <;> ring

/-- Section 6, Case (xii) ($W_5$): $M(W_5) = \{S_1^q \mid q \in K\} \oplus
\{R \in (Ke)^A \mid R(Kf+Kg) = \{0\}\}$. -/
theorem w5_isMultiplier_iff (T : (w5Table K).Alg → (w5Table K).Alg) :
    IsMultiplier T ↔
      ∃ (q : K) (R : (w5Table K).Alg → K),
        (∀ y z : K, R ((w5Table K).mkVec 0 y z) = 0) ∧
          ∀ u : (w5Table K).Alg, T u = (w5Table K).mkVec (R u) (q * u.snd) (q * u.thd) := by
  rw [isMultiplier_iff_isWeakMultiplier_and_map_mul, w5_isWeakMultiplier_iff]
  constructor
  · rintro ⟨⟨q, R, hT⟩, hmul⟩
    refine ⟨q, R, fun y z ↦ ?_, hT⟩
    have hm := congrArg Alg.fst
      (hmul (w5Table K).g (y • (w5Table K).f + z • (w5Table K).g))
    have hprod : ((w5Table K).g * (y • (w5Table K).f + z • (w5Table K).g)) =
        (w5Table K).mkVec 0 y z := by
      ext <;> simp [w5Table]
    rw [hprod, hT, hT] at hm
    simpa using hm
  · rintro ⟨q, R, hR0, hT⟩
    refine ⟨⟨q, R, hT⟩, fun x y ↦ ?_⟩
    have hxy : x * y = (w5Table K).mkVec 0 (x.thd * y.snd) (x.thd * y.thd) := by
      ext <;> simp [w5Table]
    rw [hxy, hT ((w5Table K).mkVec 0 _ _), hR0, hT y]
    ext <;> simp [w5Table] <;> ring

/-- Section 6, Case (xii) ($W_5$): $LM(W_5) = \{\mathrm{mat3}\ a\ 0\ 0\ 0\ q\ 0\ 0\ 0\ q\}$. -/
theorem w5_linearMultiplier_iff_mat3 (T : Module.End K (w5Table K).Alg) :
    IsMultiplier T ↔
      ∃ a q : K, matOfLinear (w5Table K) T = mat3 a 0 0 0 q 0 0 0 q := by
  rw [w5_isMultiplier_iff]
  constructor
  · rintro ⟨q, R, hR0, hT⟩
    refine ⟨R (w5Table K).e, q, ?_⟩
    rw [matOfLinear_eq_mat3_iff]
    have hRf : R (w5Table K).f = 0 := hR0 1 0
    have hRg : R (w5Table K).g = 0 := hR0 0 1
    refine ⟨?_, ?_, ?_⟩
    · rw [hT (w5Table K).e]; ext <;> simp
    · rw [hT (w5Table K).f, hRf]; ext <;> simp
    · rw [hT (w5Table K).g, hRg]; ext <;> simp
  · rintro ⟨a, q, hmat⟩
    rw [matOfLinear_eq_mat3_iff] at hmat
    rcases hmat with ⟨he, hf, hg⟩
    refine ⟨q, fun v ↦ a * v.fst, fun y z ↦ by simp, fun v ↦ ?_⟩
    rw [linear_apply_eq (w5Table K) T v, he, hf, hg]
    ext <;> simp <;> ring

private theorem transposeAlg_eq_iff {K : Type*} {M : ThreeDimTable K}
    (T : M.transpose.Alg → M.transpose.Alg) (f : M.Alg → M.Alg)
    (h : ∀ u : M.Alg,
      let w := T ⟨u.fst, u.snd, u.thd⟩
      (⟨w.fst, w.snd, w.thd⟩ : M.Alg) = f u) :
    ∀ u : M.transpose.Alg, T u = ⟨(f ⟨u.fst, u.snd, u.thd⟩).fst,
      (f ⟨u.fst, u.snd, u.thd⟩).snd, (f ⟨u.fst, u.snd, u.thd⟩).thd⟩ := by
  intro u
  rcases u with ⟨u1, u2, u3⟩
  have hu := h ⟨u1, u2, u3⟩
  have h1 := congrArg Alg.fst hu
  have h2 := congrArg Alg.snd hu
  have h3 := congrArg Alg.thd hu
  exact Alg.ext h1 h2 h3

private theorem transposeAlg_eq_iff' {K : Type*} {M : ThreeDimTable K}
    (T : M.transpose.Alg → M.transpose.Alg) (f : M.transpose.Alg → M.transpose.Alg)
    (h : ∀ u : M.transpose.Alg, T u = f u) :
    ∀ u : M.Alg,
      (let w := T ⟨u.fst, u.snd, u.thd⟩; (⟨w.fst, w.snd, w.thd⟩ : M.Alg)) =
        let w' := f ⟨u.fst, u.snd, u.thd⟩; ⟨w'.fst, w'.snd, w'.thd⟩ := by
  intro u
  rcases u with ⟨u1, u2, u3⟩
  have hu := h ⟨u1, u2, u3⟩
  have h1 := congrArg Alg.fst hu
  have h2 := congrArg Alg.snd hu
  have h3 := congrArg Alg.thd hu
  exact Alg.ext h1 h2 h3

/-- Section 6, Case (xii) ($W_6 = W_5^t$): $W_6$ is opposite to $W_5$, so $M'(W_6)$ has the same
description as $M'(W_5)$. -/
theorem w6_isWeakMultiplier_iff (T : (w6Table K).Alg → (w6Table K).Alg) :
    IsWeakMultiplier T ↔
      ∃ (q : K) (R : (w6Table K).Alg → K),
        ∀ u : (w6Table K).Alg, T u = (w6Table K).mkVec (R u) (q * u.snd) (q * u.thd) := by
  dsimp only [w6Table]
  rw [isWeakMultiplier_transpose_iff, w5_isWeakMultiplier_iff]
  constructor
  · rintro ⟨q, R, hT⟩
    exact ⟨q, fun u ↦ R ⟨u.fst, u.snd, u.thd⟩, transposeAlg_eq_iff T _ hT⟩
  · rintro ⟨q, R, hT⟩
    exact ⟨q, fun u ↦ R ⟨u.fst, u.snd, u.thd⟩, transposeAlg_eq_iff' T _ hT⟩

/-- Section 6, Case (xii) ($W_6 = W_5^t$): $M(W_6)$ has the same description as $M(W_5)$. -/
theorem w6_isMultiplier_iff (T : (w6Table K).Alg → (w6Table K).Alg) :
    IsMultiplier T ↔
      ∃ (q : K) (R : (w6Table K).Alg → K),
        (∀ y z : K, R ((w6Table K).mkVec 0 y z) = 0) ∧
          ∀ u : (w6Table K).Alg, T u = (w6Table K).mkVec (R u) (q * u.snd) (q * u.thd) := by
  dsimp only [w6Table]
  rw [isMultiplier_transpose_iff, w5_isMultiplier_iff]
  constructor
  · rintro ⟨q, R, hR0, hT⟩
    exact ⟨q, fun u ↦ R ⟨u.fst, u.snd, u.thd⟩, hR0, transposeAlg_eq_iff T _ hT⟩
  · rintro ⟨q, R, hR0, hT⟩
    exact ⟨q, fun u ↦ R ⟨u.fst, u.snd, u.thd⟩, hR0, transposeAlg_eq_iff' T _ hT⟩

end CaseW5W6

/-! ### Cases (xiii) and (xiv): Waved algebras $W_7, W_8, W_9, W_{10}$ -/

section CaseW7W8W9W10

variable {K : Type*} [CommRing K]

/-- Section 6, Case (xiii) ($W_7$): $A_0 = \{0\}$ and $M(W_7) = M'(W_7) = LM(W_7) = LM'(W_7) =
\{\mathrm{diag}(a, q, q) \mid a, q \in K\}$. -/
theorem w7_isWeakMultiplier_iff (T : (w7Table K).Alg → (w7Table K).Alg) :
    IsWeakMultiplier T ↔
      ∃ a q : K,
        ∀ u : (w7Table K).Alg, T u = (w7Table K).mkVec (a * u.fst) (q * u.snd) (q * u.thd) := by
  constructor
  · intro hT
    let a : K := (T (w7Table K).e).fst
    let q : K := (T (w7Table K).g).thd
    refine ⟨a, q, fun u ↦ ?_⟩
    have h1 : (T u).fst = (T (w7Table K).e).fst * u.fst := by
      simpa using congrArg Alg.fst (hT (w7Table K).e u)
    have h2 : (T u).snd = (T (w7Table K).g).thd * u.snd := by
      simpa using congrArg Alg.snd (hT (w7Table K).g u)
    have h3 : (T u).thd = (T (w7Table K).g).thd * u.thd := by
      simpa using congrArg Alg.thd (hT (w7Table K).g u)
    ext
    · simp only [mkVec_fst]; exact h1
    · simp only [mkVec_snd]; exact h2
    · simp only [mkVec_thd]; exact h3
  · rintro ⟨a, q, hT⟩ x y
    rw [hT x, hT y]
    ext <;> simp [w7Table] <;> ring

/-- Section 6, Case (xiii) ($W_7$): $T \in M(W_7)$ iff $T = \mathrm{diag}(a, q, q)$. -/
theorem w7_isMultiplier_iff (T : (w7Table K).Alg → (w7Table K).Alg) :
    IsMultiplier T ↔
      ∃ a q : K,
        ∀ u : (w7Table K).Alg, T u = (w7Table K).mkVec (a * u.fst) (q * u.snd) (q * u.thd) := by
  rw [isMultiplier_iff_isWeakMultiplier_and_map_mul, w7_isWeakMultiplier_iff]
  refine ⟨fun h ↦ h.1, fun ⟨a, q, hT⟩ ↦ ⟨⟨a, q, hT⟩, fun x y ↦ ?_⟩⟩
  rw [hT (x * y), hT y]
  ext <;> simp [w7Table] <;> ring

/-- Section 6, Case (xiii) ($W_8 = W_7^t$): opposite to $W_7$, with identical multipliers. -/
theorem w8_isWeakMultiplier_iff (T : (w8Table K).Alg → (w8Table K).Alg) :
    IsWeakMultiplier T ↔
      ∃ a q : K,
        ∀ u : (w8Table K).Alg, T u = (w8Table K).mkVec (a * u.fst) (q * u.snd) (q * u.thd) := by
  dsimp only [w8Table]
  rw [isWeakMultiplier_transpose_iff, w7_isWeakMultiplier_iff]
  constructor
  · rintro ⟨a, q, hT⟩; exact ⟨a, q, transposeAlg_eq_iff T _ hT⟩
  · rintro ⟨a, q, hT⟩; exact ⟨a, q, transposeAlg_eq_iff' T _ hT⟩

/-- Section 6, Case (xiii) ($W_8 = W_7^t$): $T \in M(W_8)$ iff $T = \mathrm{diag}(a, q, q)$. -/
theorem w8_isMultiplier_iff (T : (w8Table K).Alg → (w8Table K).Alg) :
    IsMultiplier T ↔
      ∃ a q : K,
        ∀ u : (w8Table K).Alg, T u = (w8Table K).mkVec (a * u.fst) (q * u.snd) (q * u.thd) := by
  dsimp only [w8Table]
  rw [isMultiplier_transpose_iff, w7_isMultiplier_iff]
  constructor
  · rintro ⟨a, q, hT⟩; exact ⟨a, q, transposeAlg_eq_iff T _ hT⟩
  · rintro ⟨a, q, hT⟩; exact ⟨a, q, transposeAlg_eq_iff' T _ hT⟩

/-- Section 6, Case (xiv) ($W_9$): $A_0 = \{0\}$ and $M(W_9) = M'(W_9) = LM(W_9) = LM'(W_9) =
\{\mathrm{mat3}\ a\ b\ 0\ 0\ a\ 0\ 0\ 0\ a \mid a, b \in K\}$. -/
theorem w9_isWeakMultiplier_iff (T : (w9Table K).Alg → (w9Table K).Alg) :
    IsWeakMultiplier T ↔
      ∃ a b : K, ∀ u : (w9Table K).Alg,
        T u = (w9Table K).mkVec (a * u.fst + b * u.snd) (a * u.snd) (a * u.thd) := by
  constructor
  · intro hT
    let a : K := (T (w9Table K).e).fst
    let b : K := (T (w9Table K).f).fst
    have hp : (T (w9Table K).e).snd = 0 := by
      simpa using (congrArg Alg.snd (hT (w9Table K).e (w9Table K).f)).symm
    have hq : (T (w9Table K).f).snd = (T (w9Table K).e).fst := by
      simpa using congrArg Alg.fst (hT (w9Table K).e (w9Table K).f)
    refine ⟨a, b, fun u ↦ ?_⟩
    have heu : (T u).snd = (T (w9Table K).e).fst * u.snd + (T (w9Table K).e).snd * u.fst := by
      simpa using congrArg Alg.fst (hT (w9Table K).e u)
    have hf1 : (T u).fst =
        (T (w9Table K).f).fst * u.snd + (T (w9Table K).f).snd * u.fst := by
      simpa using congrArg Alg.fst (hT (w9Table K).f u)
    have huf : u.thd * (T (w9Table K).f).snd = (T u).thd := by
      simpa using congrArg Alg.thd (hT u (w9Table K).f)
    ext
    · simp only [mkVec_fst, a, b, hq] at *; linear_combination hf1
    · simp only [mkVec_snd, a, hp] at *; linear_combination heu
    · simp only [mkVec_thd, a, hq] at *; linear_combination -huf
  · rintro ⟨a, b, hT⟩ x y
    rw [hT x, hT y]
    ext <;> simp [w9Table] <;> ring

/-- Section 6, Case (xiv) ($W_9$): $T \in M(W_9)$ iff $T$ has matrix `mat3 a b 0 0 a 0 0 0 a`. -/
theorem w9_isMultiplier_iff (T : (w9Table K).Alg → (w9Table K).Alg) :
    IsMultiplier T ↔
      ∃ a b : K, ∀ u : (w9Table K).Alg,
        T u = (w9Table K).mkVec (a * u.fst + b * u.snd) (a * u.snd) (a * u.thd) := by
  rw [isMultiplier_iff_isWeakMultiplier_and_map_mul, w9_isWeakMultiplier_iff]
  refine ⟨fun h ↦ h.1, fun ⟨a, b, hT⟩ ↦ ⟨⟨a, b, hT⟩, fun x y ↦ ?_⟩⟩
  rw [hT (x * y), hT y]
  ext <;> simp [w9Table] <;> ring

/-- Section 6, Case (xiv) ($W_{10} = W_9^t$): opposite to $W_9$, with identical multipliers. -/
theorem w10_isWeakMultiplier_iff (T : (w10Table K).Alg → (w10Table K).Alg) :
    IsWeakMultiplier T ↔
      ∃ a b : K, ∀ u : (w10Table K).Alg,
        T u = (w10Table K).mkVec (a * u.fst + b * u.snd) (a * u.snd) (a * u.thd) := by
  dsimp only [w10Table]
  rw [isWeakMultiplier_transpose_iff, w9_isWeakMultiplier_iff]
  constructor
  · rintro ⟨a, b, hT⟩; exact ⟨a, b, transposeAlg_eq_iff T _ hT⟩
  · rintro ⟨a, b, hT⟩; exact ⟨a, b, transposeAlg_eq_iff' T _ hT⟩

/-- Section 6, Case (xiv) ($W_{10} = W_9^t$): $T \in M(W_{10})$ iff $T$ has matrix
`mat3 a b 0 0 a 0 0 0 a`. -/
theorem w10_isMultiplier_iff (T : (w10Table K).Alg → (w10Table K).Alg) :
    IsMultiplier T ↔
      ∃ a b : K, ∀ u : (w10Table K).Alg,
        T u = (w10Table K).mkVec (a * u.fst + b * u.snd) (a * u.snd) (a * u.thd) := by
  dsimp only [w10Table]
  rw [isMultiplier_transpose_iff, w9_isMultiplier_iff]
  constructor
  · rintro ⟨a, b, hT⟩; exact ⟨a, b, transposeAlg_eq_iff T _ hT⟩
  · rintro ⟨a, b, hT⟩; exact ⟨a, b, transposeAlg_eq_iff' T _ hT⟩

end CaseW7W8W9W10

/-! ### Case (xv): Parametric waved family $W_3(k)$ -/

section CaseW3

variable {K : Type*} [CommRing K]

/-- Section 6, Case (xv) ($W_3(0)$): when $k = 0$, $M'(W_3(0)) =
\{T_1^{q,r,u} \mid q,r,u \in K\} \oplus (Ke)^A$. -/
theorem w3_zero_isWeakMultiplier_iff (T : (w3Table K 0).Alg → (w3Table K 0).Alg) :
    IsWeakMultiplier T ↔
      ∃ (q r u : K) (R : (w3Table K 0).Alg → K),
        ∀ v : (w3Table K 0).Alg,
          T v = (w3Table K 0).mkVec (R v) (q * v.snd + r * v.thd) (r * v.snd + u * v.thd) := by
  constructor
  · intro hT
    let q : K := (T (w3Table K 0).f).snd
    let r : K := (T (w3Table K 0).f).thd
    let u : K := (T (w3Table K 0).g).thd
    have hfg : (T (w3Table K 0).g).snd = (T (w3Table K 0).f).thd := by
      simpa using congrArg Alg.fst (hT (w3Table K 0).f (w3Table K 0).g)
    refine ⟨q, r, u, fun v ↦ (T v).fst, fun v ↦ ?_⟩
    have hfv : (T v).snd = (T (w3Table K 0).f).snd * v.snd + (T (w3Table K 0).f).thd * v.thd := by
      simpa using congrArg Alg.fst (hT (w3Table K 0).f v)
    have hgv : (T v).thd = (T (w3Table K 0).g).snd * v.snd + (T (w3Table K 0).g).thd * v.thd := by
      simpa using congrArg Alg.fst (hT (w3Table K 0).g v)
    ext
    · rfl
    · simp only [mkVec_snd, q, r]; exact hfv
    · simp only [mkVec_thd, r, u, hfg] at *; exact hgv
  · rintro ⟨q, r, u, R, hT⟩ x y
    rw [hT x, hT y]
    ext <;> simp [w3Table]; ring

/-- Section 6, Case (xv) ($W_3(0)$):
$LM'(W_3(0)) = \{\mathrm{mat3}\ a\ b\ c\ 0\ q\ r\ 0\ r\ u\}$. -/
theorem w3_zero_linearWeakMultiplier_iff_mat3 (T : Module.End K (w3Table K 0).Alg) :
    IsWeakMultiplier T ↔
      ∃ a b c q r u : K, matOfLinear (w3Table K 0) T = mat3 a b c 0 q r 0 r u := by
  rw [w3_zero_isWeakMultiplier_iff]
  constructor
  · rintro ⟨q, r, u, R, hT⟩
    refine ⟨R (w3Table K 0).e, R (w3Table K 0).f, R (w3Table K 0).g, q, r, u, ?_⟩
    rw [matOfLinear_eq_mat3_iff]
    refine ⟨?_, ?_, ?_⟩ <;> rw [hT] <;> ext <;> simp
  · rintro ⟨a, b, c, q, r, u, hmat⟩
    rw [matOfLinear_eq_mat3_iff] at hmat
    rcases hmat with ⟨he, hf, hg⟩
    refine ⟨q, r, u, fun v ↦ a * v.fst + b * v.snd + c * v.thd, fun v ↦ ?_⟩
    rw [linear_apply_eq (w3Table K 0) T v, he, hf, hg]
    ext <;> simp <;> ring

/-- Section 6, Case (xv) ($W_3(k)$, $k \ne 0$): when $k$ is non-zero-divisor (e.g. $k \ne 0$ in a
field), $M'(W_3(k)) = \{T_1^q \mid q \in K\} \oplus (Ke)^A$. -/
theorem w3_ne_zero_isWeakMultiplier_iff {k : K} (hk : ∀ x : K, k * x = 0 → x = 0)
    (T : (w3Table K k).Alg → (w3Table K k).Alg) :
    IsWeakMultiplier T ↔
      ∃ (q : K) (R : (w3Table K k).Alg → K),
        ∀ v : (w3Table K k).Alg, T v = (w3Table K k).mkVec (R v) (q * v.snd) (q * v.thd) := by
  constructor
  · intro hT
    have hfg : (T (w3Table K k).g).snd = (T (w3Table K k).f).thd := by
      simpa using congrArg Alg.fst (hT (w3Table K k).f (w3Table K k).g)
    have hgf : (T (w3Table K k).f).snd * k + (T (w3Table K k).f).thd =
        (T (w3Table K k).g).snd + (T (w3Table K k).g).thd * k := by
      simpa using congrArg Alg.fst (hT (w3Table K k).g (w3Table K k).f)
    have hgg : (T (w3Table K k).g).snd * k = 0 := by
      simpa using congrArg Alg.fst (hT (w3Table K k).g (w3Table K k).g)
    have hr : (T (w3Table K k).g).snd = 0 := hk _ (by linear_combination hgg)
    have ht : (T (w3Table K k).f).thd = 0 := by linear_combination -hfg + hr
    have hqu : (T (w3Table K k).f).snd = (T (w3Table K k).g).thd := by
      have hkdiff : k * ((T (w3Table K k).f).snd - (T (w3Table K k).g).thd) = 0 := by
        linear_combination hgf - ht + hr
      exact sub_eq_zero.mp (hk _ hkdiff)
    let q : K := (T (w3Table K k).f).snd
    refine ⟨q, fun v ↦ (T v).fst, fun v ↦ ?_⟩
    have hfv : (T v).snd =
        (T (w3Table K k).f).snd * v.snd + (T (w3Table K k).f).thd * (v.snd * k + v.thd) := by
      simpa using congrArg Alg.fst (hT (w3Table K k).f v)
    have hgv : (T v).snd * k + (T v).thd =
        (T (w3Table K k).g).snd * v.snd + (T (w3Table K k).g).thd * (v.snd * k + v.thd) := by
      simpa using congrArg Alg.fst (hT (w3Table K k).g v)
    ext
    · rfl
    · simp only [mkVec_snd, q, ht] at *; linear_combination hfv
    · simp only [mkVec_thd, q, hqu, hr, ht] at *; linear_combination hgv - k * hfv
  · rintro ⟨q, R, hT⟩ x y
    rw [hT x, hT y]
    ext <;> simp [w3Table]; ring

/-- Section 6, Case (xv) ($W_3(k)$, $k \ne 0$): $LM'(W_3(k)) =
\{\mathrm{mat3}\ a\ b\ c\ 0\ q\ 0\ 0\ 0\ q\}$. -/
theorem w3_ne_zero_linearWeakMultiplier_iff_mat3 {k : K} (hk : ∀ x : K, k * x = 0 → x = 0)
    (T : Module.End K (w3Table K k).Alg) :
    IsWeakMultiplier T ↔
      ∃ a b c q : K, matOfLinear (w3Table K k) T = mat3 a b c 0 q 0 0 0 q := by
  rw [w3_ne_zero_isWeakMultiplier_iff hk]
  constructor
  · rintro ⟨q, R, hT⟩
    refine ⟨R (w3Table K k).e, R (w3Table K k).f, R (w3Table K k).g, q, ?_⟩
    rw [matOfLinear_eq_mat3_iff]
    refine ⟨?_, ?_, ?_⟩ <;> rw [hT] <;> ext <;> simp
  · rintro ⟨a, b, c, q, hmat⟩
    rw [matOfLinear_eq_mat3_iff] at hmat
    rcases hmat with ⟨he, hf, hg⟩
    refine ⟨q, fun v ↦ a * v.fst + b * v.snd + c * v.thd, fun v ↦ ?_⟩
    rw [linear_apply_eq (w3Table K k) T v, he, hf, hg]
    ext <;> simp <;> ring

/-- Section 6, Case (xv) ($W_3(k)$, arbitrary $k \in K$): $M(W_3(k)) =
\{S_a \mid a \in K\} \oplus \{R \in (Ke)^A \mid R(Ke) = \{0\}\}$. -/
theorem w3_isMultiplier_iff (k : K) (T : (w3Table K k).Alg → (w3Table K k).Alg) :
    IsMultiplier T ↔
      ∃ (a : K) (R : (w3Table K k).Alg → K),
        (∀ x : K, R ((w3Table K k).mkVec x 0 0) = 0) ∧
          ∀ v : (w3Table K k).Alg, T v = a • v + (w3Table K k).mkVec (R v) 0 0 := by
  rw [isMultiplier_iff_isWeakMultiplier_and_map_mul]
  constructor
  · rintro ⟨hw, hmul⟩
    have hr_zero : (T (w3Table K k).g).snd = 0 := by
      have hm := congrArg Alg.fst (hmul (w3Table K k).f (w3Table K k).g)
      have hprod : ((w3Table K k).f * (w3Table K k).g) = 0 := by ext <;> simp [w3Table]
      have h0 := hmul 0 0
      have h00 : (0 : (w3Table K k).Alg) * 0 = 0 := zero_mul 0
      rw [h00] at h0
      have hT0 : T 0 = 0 := by simpa using h0
      rw [hprod, hT0] at hm
      simpa using hm.symm
    have ht_zero : (T (w3Table K k).f).thd = 0 := by
      have hfg := congrArg Alg.fst (hmul (w3Table K k).g (w3Table K k).f)
      have hprodfg : ((w3Table K k).g * (w3Table K k).f) = k • (w3Table K k).e := by
        ext <;> simp [w3Table]
      have hm3 := congrArg Alg.fst (hmul (k • (w3Table K k).f) (w3Table K k).f)
      have hprodk : ((k • (w3Table K k).f) * (w3Table K k).f) = k • (w3Table K k).e := by
        ext <;> simp [w3Table]
      rw [hprodfg] at hfg; rw [hprodk] at hm3
      have hfg' : (T (k • (w3Table K k).e)).fst =
          (T (w3Table K k).f).snd * k + (T (w3Table K k).f).thd := by simpa using hfg
      have hm3' : (T (k • (w3Table K k).e)).fst = k * (T (w3Table K k).f).snd := by
        simpa using hm3
      linear_combination -hfg' + hm3'
    have hqu : (T (w3Table K k).f).snd = (T (w3Table K k).g).thd := by
      have hm := congrArg Alg.fst (hmul (w3Table K k).f (w3Table K k).f)
      have hprod : ((w3Table K k).f * (w3Table K k).f) = (w3Table K k).e := by
        ext <;> simp [w3Table]
      have hm2 := congrArg Alg.fst (hmul (w3Table K k).g (w3Table K k).g)
      have hprod2 : ((w3Table K k).g * (w3Table K k).g) = (w3Table K k).e := by
        ext <;> simp [w3Table]
      rw [hprod] at hm; rw [hprod2] at hm2
      have hm' : (T (w3Table K k).e).fst = (T (w3Table K k).f).snd := by simpa using hm
      have hm2' : (T (w3Table K k).e).fst =
          (T (w3Table K k).g).snd * k + (T (w3Table K k).g).thd := by simpa using hm2
      linear_combination -hm' + hm2' + k * hr_zero
    let a : K := (T (w3Table K k).f).snd
    refine ⟨a, fun v ↦ (T v).fst - a * v.fst, fun x ↦ ?_, fun v ↦ ?_⟩
    · have hm := congrArg Alg.fst (hmul (x • (w3Table K k).f) (w3Table K k).f)
      have hprod : ((x • (w3Table K k).f) * (w3Table K k).f) = (w3Table K k).mkVec x 0 0 := by
        ext <;> simp [w3Table]
      rw [hprod] at hm
      have hm' : (T ((w3Table K k).mkVec x 0 0)).fst = x * (T (w3Table K k).f).snd := by
        simpa using hm
      simp only [mkVec_fst]
      linear_combination hm'
    · have hfv2 : (T v).snd =
          (T (w3Table K k).f).snd * v.snd + (T (w3Table K k).f).thd * (v.snd * k + v.thd) := by
        simpa using congrArg Alg.fst (hw (w3Table K k).f v)
      have hgv2 : (T v).snd * k + (T v).thd =
          (T (w3Table K k).g).snd * v.snd + (T (w3Table K k).g).thd * (v.snd * k + v.thd) := by
        simpa using congrArg Alg.fst (hw (w3Table K k).g v)
      have ha2 : (T (w3Table K k).g).thd = a := hqu.symm
      ext
      · simp [a]
      · simp [a, ht_zero] at *; linear_combination hfv2
      · simp [a, hr_zero, ha2, ht_zero] at *; linear_combination hgv2 - k * hfv2
  · rintro ⟨a, R, hR0, hT⟩
    refine ⟨fun x y ↦ ?_, fun x y ↦ ?_⟩
    · rw [hT x, hT y]; ext <;> simp [w3Table]; ring
    · have hxy : x * y =
          (w3Table K k).mkVec (x.snd * y.snd + k * x.thd * y.snd + x.thd * y.thd) 0 0 := by
        ext <;> simp [w3Table]; ring
      rw [hxy, hT ((w3Table K k).mkVec _ 0 0), hR0, hT y]
      ext <;> simp [w3Table]; ring

/-- Section 6, Case (xv) ($W_3(k)$, arbitrary $k \in K$): $LM(W_3(k)) =
\{\mathrm{mat3}\ a\ b\ c\ 0\ a\ 0\ 0\ 0\ a\}$. -/
theorem w3_linearMultiplier_iff_mat3 (k : K) (T : Module.End K (w3Table K k).Alg) :
    IsMultiplier T ↔
      ∃ a b c : K, matOfLinear (w3Table K k) T = mat3 a b c 0 a 0 0 0 a := by
  rw [w3_isMultiplier_iff]
  constructor
  · rintro ⟨a, R, hR0, hT⟩
    refine ⟨a, R (w3Table K k).f, R (w3Table K k).g, ?_⟩
    rw [matOfLinear_eq_mat3_iff]
    have hRe : R (w3Table K k).e = 0 := hR0 1
    refine ⟨?_, ?_, ?_⟩
    · rw [hT (w3Table K k).e, hRe]; ext <;> simp
    · rw [hT (w3Table K k).f]; ext <;> simp
    · rw [hT (w3Table K k).g]; ext <;> simp
  · rintro ⟨a, b, c, hmat⟩
    rw [matOfLinear_eq_mat3_iff] at hmat
    rcases hmat with ⟨he, hf, hg⟩
    refine ⟨a, fun v ↦ b * v.snd + c * v.thd, fun x ↦ by simp, fun v ↦ ?_⟩
    rw [linear_apply_eq (w3Table K k) T v, he, hf, hg]
    ext <;> simp <;> ring

end CaseW3

end Papers.arxiv_2301_03735
