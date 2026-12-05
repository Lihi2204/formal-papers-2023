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
# Three-Dimensional Associative Algebras: Straight Families and Waved Families $W_1, W_2, W_4$

This module formalizes Section 6, Cases (v)–(xi) of Yuji Kobayashi and Sin-Ei Takahasi,
*Multipliers and weak multipliers of algebras* (`arXiv:2301.03735v1`), determining $M'(A)$,
$M(A)$, $LM'(A)$, and $LM(A)$ for:

- The four straight 3-dimensional associative algebras $S_1, S_2, S_3, S_4$ (Cases (v)–(viii));
- The waved 3-dimensional associative algebras $W_1, W_2, W_4$ (Cases (ix)–(xi));
- The explicit counterexample `erratum2_s2_paper_matrix_not_multiplier` for the matrix entry typo
  in $LM(S_2)$ (`main.tex:1124`).

## Main declarations

- `Papers.arxiv_2301_03735.s1Table`, `Papers.arxiv_2301_03735.s2Table`,
  `Papers.arxiv_2301_03735.s3Table`, `Papers.arxiv_2301_03735.s4Table`
- `Papers.arxiv_2301_03735.w1Table`, `Papers.arxiv_2301_03735.w2Table`,
  `Papers.arxiv_2301_03735.w4Table`
- Characterization theorems for `IsWeakMultiplier`, `IsMultiplier`, `LM'(A)`, and `LM(A)` on
  $S_1, S_2, S_3, S_4, W_1, W_2, W_4$, and `erratum2_s2_paper_matrix_not_multiplier`.

## Source correspondence

- `main.tex` (`arXiv:2301.03735v1`):
  - Section 6, Case (v): $S_1$ (`s1_isWeakMultiplier_iff`, `s1_isMultiplier_iff`,
    `s1_linearWeakMultiplier_iff_mat3`, `s1_linearMultiplier_iff_mat3`)
  - Section 6, Case (vi): $S_2$ (`s2_isWeakMultiplier_iff`, `s2_isMultiplier_iff`,
    `s2_linearWeakMultiplier_iff_mat3`, `s2_linearMultiplier_iff_mat3`)
  - Section 6, Case (vii): $S_3$ (`s3_isWeakMultiplier_iff`, `s3_isMultiplier_iff`,
    `s3_linearWeakMultiplier_iff_mat3`, `s3_linearMultiplier_iff_mat3`)
  - Section 6, Case (viii): $S_4$ (`s4_isWeakMultiplier_iff`, `s4_isMultiplier_iff`,
    `s4_linearWeakMultiplier_iff_mat3`, `s4_linearMultiplier_iff_mat3`)
  - Section 6, Case (ix): $W_1$ (`w1_isWeakMultiplier_iff`, `w1_isMultiplier_iff`,
    `w1_linearWeakMultiplier_iff_mat3`, `w1_linearMultiplier_iff_mat3`)
  - Section 6, Case (x): $W_2$ (`w2_isWeakMultiplier_iff`, `w2_isMultiplier_iff`,
    `w2_linearWeakMultiplier_iff_mat3`, `w2_linearMultiplier_iff_mat3`)
  - Section 6, Case (xi): $W_4$ (`w4_isWeakMultiplier_iff`, `w4_isMultiplier_iff`,
    `w4_linearWeakMultiplier_iff_mat3`, `w4_linearMultiplier_iff_mat3`)

## Formalization Notes

In Section 6, Case (vi) (`main.tex:1124`), $LM(S_2)$ is printed as
$\{\mathrm{mat3}\ a\ 0\ 0\ 0\ p\ 0\ 0\ t\ 0\}$ instead of
$\{\mathrm{mat3}\ a\ 0\ 0\ 0\ p\ 0\ 0\ t\ p\}$ (the $(3,3)$ entry is $p$ rather than $0$ because
$T^{a,p}(g) = pg$ and $R \in (Kg)^A$ vanishes on $Ke + Kg$; see
`erratum2_s2_paper_matrix_not_multiplier` and `README.md#formalization-notes`).
-/

@[expose] public section

namespace Papers.arxiv_2301_03735

open ThreeDimTable

section Definitions

variable (K : Type*) [CommRing K]

/-- Multiplication table of the straight algebra $S_1$: `[[f, g, 0], [g, 0, 0], [0, 0, 0]]`. -/
@[reducible] def s1Table : ThreeDimTable K :=
  ofEntries (vec3 0 1 0) (vec3 0 0 1) (vec3 0 0 0)
            (vec3 0 0 1) (vec3 0 0 0) (vec3 0 0 0)
            (vec3 0 0 0) (vec3 0 0 0) (vec3 0 0 0)

/-- Multiplication table of the straight algebra $S_2$: `[[e, 0, 0], [0, g, 0], [0, 0, 0]]`. -/
@[reducible] def s2Table : ThreeDimTable K :=
  ofEntries (vec3 1 0 0) (vec3 0 0 0) (vec3 0 0 0)
            (vec3 0 0 0) (vec3 0 0 1) (vec3 0 0 0)
            (vec3 0 0 0) (vec3 0 0 0) (vec3 0 0 0)

/-- Multiplication table of the straight algebra $S_3$: `[[e, 0, 0], [0, f, 0], [0, 0, 0]]`. -/
@[reducible] def s3Table : ThreeDimTable K :=
  ofEntries (vec3 1 0 0) (vec3 0 0 0) (vec3 0 0 0)
            (vec3 0 0 0) (vec3 0 1 0) (vec3 0 0 0)
            (vec3 0 0 0) (vec3 0 0 0) (vec3 0 0 0)

/-- Multiplication table of the straight algebra $S_4$: `[[e, f, 0], [f, 0, 0], [0, 0, 0]]`. -/
@[reducible] def s4Table : ThreeDimTable K :=
  ofEntries (vec3 1 0 0) (vec3 0 1 0) (vec3 0 0 0)
            (vec3 0 1 0) (vec3 0 0 0) (vec3 0 0 0)
            (vec3 0 0 0) (vec3 0 0 0) (vec3 0 0 0)

/-- Multiplication table of the waved algebra $W_1$: `[[0, 0, 0], [0, 0, 0], [0, 0, e]]`. -/
@[reducible] def w1Table : ThreeDimTable K :=
  ofEntries (vec3 0 0 0) (vec3 0 0 0) (vec3 0 0 0)
            (vec3 0 0 0) (vec3 0 0 0) (vec3 0 0 0)
            (vec3 0 0 0) (vec3 0 0 0) (vec3 1 0 0)

/-- Multiplication table of the waved algebra $W_2$: `[[0, 0, 0], [0, 0, 0], [0, e, 0]]`. -/
@[reducible] def w2Table : ThreeDimTable K :=
  ofEntries (vec3 0 0 0) (vec3 0 0 0) (vec3 0 0 0)
            (vec3 0 0 0) (vec3 0 0 0) (vec3 0 0 0)
            (vec3 0 0 0) (vec3 1 0 0) (vec3 0 0 0)

/-- Multiplication table of the waved algebra $W_4$: `[[e, 0, 0], [0, 0, 0], [0, 0, 0]]`. -/
@[reducible] def w4Table : ThreeDimTable K :=
  ofEntries (vec3 1 0 0) (vec3 0 0 0) (vec3 0 0 0)
            (vec3 0 0 0) (vec3 0 0 0) (vec3 0 0 0)
            (vec3 0 0 0) (vec3 0 0 0) (vec3 0 0 0)

theorem s1Table_isAssociative : (s1Table K).IsAssociative := by
  rw [isAssociative_iff_coeff]; intro i j k m
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases m <;> simp [s1Table]

theorem s2Table_isAssociative : (s2Table K).IsAssociative := by
  rw [isAssociative_iff_coeff]; intro i j k m
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases m <;> simp [s2Table]

theorem s3Table_isAssociative : (s3Table K).IsAssociative := by
  rw [isAssociative_iff_coeff]; intro i j k m
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases m <;> simp [s3Table]

theorem s4Table_isAssociative : (s4Table K).IsAssociative := by
  rw [isAssociative_iff_coeff]; intro i j k m
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases m <;> simp [s4Table]

theorem w1Table_isAssociative : (w1Table K).IsAssociative := by
  rw [isAssociative_iff_coeff]; intro i j k m
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases m <;> simp [w1Table]

theorem w2Table_isAssociative : (w2Table K).IsAssociative := by
  rw [isAssociative_iff_coeff]; intro i j k m
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases m <;> simp [w2Table]

theorem w4Table_isAssociative : (w4Table K).IsAssociative := by
  rw [isAssociative_iff_coeff]; intro i j k m
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases m <;> simp [w4Table]

end Definitions

/-! ### Case (v): Straight algebra $S_1$ -/

section CaseS1

variable {K : Type*} [CommRing K]

/-- Section 6, Case (v) ($S_1$): $M'(S_1) = \{T_1^{a,p} \mid a,p \in K\} \oplus (Kg)^A$. -/
theorem s1_isWeakMultiplier_iff (T : (s1Table K).Alg → (s1Table K).Alg) :
    IsWeakMultiplier T ↔
      ∃ (a p : K) (R : (s1Table K).Alg → K),
        ∀ u : (s1Table K).Alg,
          T u = (s1Table K).mkVec (a * u.fst) (p * u.fst + a * u.snd) (R u) := by
  constructor
  · intro hT
    have heu := fun u ↦ hT (s1Table K).e u
    have hfu := fun u ↦ hT (s1Table K).f u
    let a : K := (T (s1Table K).e).fst
    let p : K := (T (s1Table K).e).snd
    refine ⟨a, p, fun u ↦ (T u).thd, fun u ↦ ?_⟩
    have hf1 : (T u).snd = (T (s1Table K).e).fst * u.snd + (T (s1Table K).e).snd * u.fst := by
      simpa using congrArg Alg.thd (heu u)
    have hf2 : (T u).fst = (T (s1Table K).e).fst * u.fst := by
      simpa using congrArg Alg.snd (heu u)
    ext
    · simp only [mkVec_fst]; exact hf2
    · simp only [mkVec_snd, a, p]; linear_combination hf1
    · rfl
  · rintro ⟨a, p, R, hT⟩ x y
    rw [hT x, hT y]
    ext <;> simp [s1Table] <;> ring

/-- Section 6, Case (v) ($S_1$): $LM'(S_1) = \{\mathrm{mat3}\ a\ 0\ 0\ p\ a\ 0\ s\ t\ u\}$. -/
theorem s1_linearWeakMultiplier_iff_mat3 (T : Module.End K (s1Table K).Alg) :
    IsWeakMultiplier T ↔
      ∃ a p s t u : K, matOfLinear (s1Table K) T = mat3 a 0 0 p a 0 s t u := by
  rw [s1_isWeakMultiplier_iff]
  constructor
  · rintro ⟨a, p, R, hT⟩
    refine ⟨a, p, R (s1Table K).e, R (s1Table K).f, R (s1Table K).g, ?_⟩
    rw [matOfLinear_eq_mat3_iff]
    refine ⟨?_, ?_, ?_⟩ <;> rw [hT] <;> ext <;> simp
  · rintro ⟨a, p, s, t, u, hmat⟩
    rw [matOfLinear_eq_mat3_iff] at hmat
    rcases hmat with ⟨he, hf, hg⟩
    refine ⟨a, p, fun v ↦ s * v.fst + t * v.snd + u * v.thd, fun v ↦ ?_⟩
    rw [linear_apply_eq (s1Table K) T v, he, hf, hg]
    ext <;> simp <;> ring

/-- Section 6, Case (v) ($S_1$): $M(S_1) = \{T^{a,p} \mid a,p \in K\} \oplus
\{R \in (Kg)^A \mid R(Kf+Kg) = \{0\}\}$. -/
theorem s1_isMultiplier_iff (T : (s1Table K).Alg → (s1Table K).Alg) :
    IsMultiplier T ↔
      ∃ (a p : K) (R : (s1Table K).Alg → K),
        (∀ y z : K, R ((s1Table K).mkVec 0 y z) = 0) ∧
          ∀ u : (s1Table K).Alg,
            T u = (s1Table K).mkVec (a * u.fst) (p * u.fst + a * u.snd)
              (p * u.snd + a * u.thd + R u) := by
  rw [isMultiplier_iff_isWeakMultiplier_and_map_mul, s1_isWeakMultiplier_iff]
  constructor
  · rintro ⟨⟨a, p, R, hT⟩, hmul⟩
    refine ⟨a, p, fun u ↦ R u - (p * u.snd + a * u.thd), fun y z ↦ ?_, fun u ↦ ?_⟩
    · have hm := congrArg Alg.thd
        (hmul (s1Table K).e (y • (s1Table K).e + z • (s1Table K).f))
      have hprod : ((s1Table K).e * (y • (s1Table K).e + z • (s1Table K).f)) =
          (s1Table K).mkVec 0 y z := by
        ext <;> simp [s1Table]
      rw [hprod, hT, hT] at hm
      have hm' : R ((s1Table K).mkVec 0 y z) = p * y + a * z := by simpa using hm
      simp only [mkVec_snd, mkVec_thd]
      linear_combination hm'
    · rw [hT u]; ext <;> simp
  · rintro ⟨a, p, R, hR0, hT⟩
    refine ⟨⟨a, p, fun u ↦ p * u.snd + a * u.thd + R u, fun u ↦ ?_⟩, fun x y ↦ ?_⟩
    · exact hT u
    · have hxy : x * y = (s1Table K).mkVec 0 (x.fst * y.fst) (x.fst * y.snd + x.snd * y.fst) := by
        ext <;> simp [s1Table]
      rw [hxy, hT ((s1Table K).mkVec 0 _ _), hR0, hT y]
      ext <;> simp [s1Table] <;> ring

/-- Section 6, Case (v) ($S_1$): $LM(S_1) = \{\mathrm{mat3}\ a\ 0\ 0\ p\ a\ 0\ s\ p\ a\}$. -/
theorem s1_linearMultiplier_iff_mat3 (T : Module.End K (s1Table K).Alg) :
    IsMultiplier T ↔
      ∃ a p s : K, matOfLinear (s1Table K) T = mat3 a 0 0 p a 0 s p a := by
  rw [s1_isMultiplier_iff]
  constructor
  · rintro ⟨a, p, R, hR0, hT⟩
    refine ⟨a, p, R (s1Table K).e, ?_⟩
    rw [matOfLinear_eq_mat3_iff]
    have hRf : R (s1Table K).f = 0 := hR0 1 0
    have hRg : R (s1Table K).g = 0 := hR0 0 1
    refine ⟨?_, ?_, ?_⟩
    · rw [hT (s1Table K).e]; ext <;> simp
    · rw [hT (s1Table K).f, hRf]; ext <;> simp
    · rw [hT (s1Table K).g, hRg]; ext <;> simp
  · rintro ⟨a, p, s, hmat⟩
    rw [matOfLinear_eq_mat3_iff] at hmat
    rcases hmat with ⟨he, hf, hg⟩
    refine ⟨a, p, fun v ↦ s * v.fst, fun y z ↦ by simp, fun v ↦ ?_⟩
    rw [linear_apply_eq (s1Table K) T v, he, hf, hg]
    ext <;> simp <;> ring

end CaseS1

/-! ### Case (vi): Straight algebra $S_2$ (and Erratum 2) -/

section CaseS2

variable {K : Type*} [CommRing K]

/-- Section 6, Case (vi) ($S_2$): $M'(S_2) = \{T_1^{a,q} \mid a,q \in K\} \oplus (Kg)^A$. -/
theorem s2_isWeakMultiplier_iff (T : (s2Table K).Alg → (s2Table K).Alg) :
    IsWeakMultiplier T ↔
      ∃ (a q : K) (R : (s2Table K).Alg → K),
        ∀ u : (s2Table K).Alg, T u = (s2Table K).mkVec (a * u.fst) (q * u.snd) (R u) := by
  constructor
  · intro hT
    have heu := fun u ↦ hT (s2Table K).e u
    have hfu := fun u ↦ hT (s2Table K).f u
    let a : K := (T (s2Table K).e).fst
    let q : K := (T (s2Table K).f).snd
    refine ⟨a, q, fun u ↦ (T u).thd, fun u ↦ ?_⟩
    have h1 : (T u).fst = (T (s2Table K).e).fst * u.fst := by
      simpa using congrArg Alg.fst (heu u)
    have h2 : (T u).snd = (T (s2Table K).f).snd * u.snd := by
      simpa using congrArg Alg.thd (hfu u)
    ext
    · simp only [mkVec_fst]; exact h1
    · simp only [mkVec_snd]; exact h2
    · rfl
  · rintro ⟨a, q, R, hT⟩ x y
    rw [hT x, hT y]
    ext <;> simp [s2Table] <;> ring

/-- Section 6, Case (vi) ($S_2$): $LM'(S_2) = \{\mathrm{mat3}\ a\ 0\ 0\ 0\ q\ 0\ s\ t\ u\}$. -/
theorem s2_linearWeakMultiplier_iff_mat3 (T : Module.End K (s2Table K).Alg) :
    IsWeakMultiplier T ↔
      ∃ a q s t u : K, matOfLinear (s2Table K) T = mat3 a 0 0 0 q 0 s t u := by
  rw [s2_isWeakMultiplier_iff]
  constructor
  · rintro ⟨a, q, R, hT⟩
    refine ⟨a, q, R (s2Table K).e, R (s2Table K).f, R (s2Table K).g, ?_⟩
    rw [matOfLinear_eq_mat3_iff]
    refine ⟨?_, ?_, ?_⟩ <;> rw [hT] <;> ext <;> simp
  · rintro ⟨a, q, s, t, u, hmat⟩
    rw [matOfLinear_eq_mat3_iff] at hmat
    rcases hmat with ⟨he, hf, hg⟩
    refine ⟨a, q, fun v ↦ s * v.fst + t * v.snd + u * v.thd, fun v ↦ ?_⟩
    rw [linear_apply_eq (s2Table K) T v, he, hf, hg]
    ext <;> simp <;> ring

/-- Section 6, Case (vi) ($S_2$): $M(S_2) = \{T^{a,p} \mid a,p \in K\} \oplus
\{R \in (Kg)^A \mid R(Ke+Kg) = \{0\}\}$. -/
theorem s2_isMultiplier_iff (T : (s2Table K).Alg → (s2Table K).Alg) :
    IsMultiplier T ↔
      ∃ (a p : K) (R : (s2Table K).Alg → K),
        (∀ x y : K, R ((s2Table K).mkVec x 0 y) = 0) ∧
          ∀ u : (s2Table K).Alg,
            T u = (s2Table K).mkVec (a * u.fst) (p * u.snd) (p * u.thd + R u) := by
  rw [isMultiplier_iff_isWeakMultiplier_and_map_mul, s2_isWeakMultiplier_iff]
  constructor
  · rintro ⟨⟨a, p, R, hT⟩, hmul⟩
    refine ⟨a, p, fun u ↦ R u - p * u.thd, fun x y ↦ ?_, fun u ↦ ?_⟩
    · have hm := congrArg Alg.thd
        (hmul ((s2Table K).e + (s2Table K).f) (x • (s2Table K).e + y • (s2Table K).f))
      have hprod : (((s2Table K).e + (s2Table K).f) *
          (x • (s2Table K).e + y • (s2Table K).f)) = (s2Table K).mkVec x 0 y := by
        ext <;> simp [s2Table]
      rw [hprod, hT, hT] at hm
      have hm' : R ((s2Table K).mkVec x 0 y) = p * y := by simpa using hm
      simp only [mkVec_thd]
      linear_combination hm'
    · rw [hT u]; ext <;> simp
  · rintro ⟨a, p, R, hR0, hT⟩
    refine ⟨⟨a, p, fun u ↦ p * u.thd + R u, fun u ↦ ?_⟩, fun x y ↦ ?_⟩
    · exact hT u
    · have hxy : x * y = (s2Table K).mkVec (x.fst * y.fst) 0 (x.snd * y.snd) := by
        ext <;> simp [s2Table]
      rw [hxy, hT ((s2Table K).mkVec _ 0 _), hR0, hT y]
      ext <;> simp [s2Table] <;> ring

/-- Section 6, Case (vi) ($S_2$, repaired): $LM(S_2) = \{\mathrm{mat3}\ a\ 0\ 0\ 0\ p\ 0\ 0\ t\
p \mid a,p,t \in K\}$. -/
theorem s2_linearMultiplier_iff_mat3 (T : Module.End K (s2Table K).Alg) :
    IsMultiplier T ↔
      ∃ a p t : K, matOfLinear (s2Table K) T = mat3 a 0 0 0 p 0 0 t p := by
  rw [s2_isMultiplier_iff]
  constructor
  · rintro ⟨a, p, R, hR0, hT⟩
    refine ⟨a, p, R (s2Table K).f, ?_⟩
    rw [matOfLinear_eq_mat3_iff]
    have hRe : R (s2Table K).e = 0 := hR0 1 0
    have hRg : R (s2Table K).g = 0 := hR0 0 1
    refine ⟨?_, ?_, ?_⟩
    · rw [hT (s2Table K).e, hRe]; ext <;> simp
    · rw [hT (s2Table K).f]; ext <;> simp
    · rw [hT (s2Table K).g, hRg]; ext <;> simp
  · rintro ⟨a, p, t, hmat⟩
    rw [matOfLinear_eq_mat3_iff] at hmat
    rcases hmat with ⟨he, hf, hg⟩
    refine ⟨a, p, fun v ↦ t * v.snd, fun x y ↦ by simp, fun v ↦ ?_⟩
    rw [linear_apply_eq (s2Table K) T v, he, hf, hg]
    ext <;> simp <;> ring

/-- Erratum 2 (Section 6, Case (vi), `main.tex:1124`): Over any nontrivial ring $K$, the matrix
$\mathrm{mat3}\ 0\ 0\ 0\ 0\ 1\ 0\ 0\ 0\ 0$ in the paper's formula for $LM(S_2)$ ($a=0, p=1, t=0$)
is not a multiplier of $S_2$, whereas $\mathrm{mat3}\ 0\ 0\ 0\ 0\ 1\ 0\ 0\ 0\ 1$ is. -/
theorem erratum2_s2_paper_matrix_not_multiplier [Nontrivial K] :
    ¬ IsMultiplier (linearOfMat (s2Table K) (mat3 0 0 0 0 1 0 0 0 0)) ∧
      IsMultiplier (linearOfMat (s2Table K) (mat3 0 0 0 0 1 0 0 0 1)) := by
  refine ⟨fun hM ↦ ?_, (s2_linearMultiplier_iff_mat3 _).mpr ⟨0, 1, 0, matOfLinear_linearOfMat _ _⟩⟩
  have h1 := congrArg Alg.thd (hM (s2Table K).f (s2Table K).f).1
  have hff : (s2Table K).f * (s2Table K).f = (s2Table K).g := by ext <;> simp [s2Table]
  rw [hff, linearOfMat_g] at h1
  simp at h1

end CaseS2

/-! ### Cases (vii) and (viii): Straight algebras $S_3$ and $S_4$ -/

section CaseS3S4

variable {K : Type*} [CommRing K]

/-- Section 6, Case (vii) ($S_3$): $M'(S_3) = \{T_1^{a,b} \mid a,b \in K\} \oplus (Kg)^A$. -/
theorem s3_isWeakMultiplier_iff (T : (s3Table K).Alg → (s3Table K).Alg) :
    IsWeakMultiplier T ↔
      ∃ (a b : K) (R : (s3Table K).Alg → K),
        ∀ u : (s3Table K).Alg, T u = (s3Table K).mkVec (a * u.fst) (b * u.snd) (R u) := by
  constructor
  · intro hT
    have heu := fun u ↦ hT (s3Table K).e u
    have hfu := fun u ↦ hT (s3Table K).f u
    let a : K := (T (s3Table K).e).fst
    let b : K := (T (s3Table K).f).snd
    refine ⟨a, b, fun u ↦ (T u).thd, fun u ↦ ?_⟩
    have h1 : (T u).fst = (T (s3Table K).e).fst * u.fst := by
      simpa using congrArg Alg.fst (heu u)
    have h2 : (T u).snd = (T (s3Table K).f).snd * u.snd := by
      simpa using congrArg Alg.snd (hfu u)
    ext
    · simp only [mkVec_fst]; exact h1
    · simp only [mkVec_snd]; exact h2
    · rfl
  · rintro ⟨a, b, R, hT⟩ x y
    rw [hT x, hT y]
    ext <;> simp [s3Table] <;> ring

/-- Section 6, Case (vii) ($S_3$): $LM'(S_3) = \{\mathrm{mat3}\ a\ 0\ 0\ 0\ b\ 0\ s\ t\ u\}$. -/
theorem s3_linearWeakMultiplier_iff_mat3 (T : Module.End K (s3Table K).Alg) :
    IsWeakMultiplier T ↔
      ∃ a b s t u : K, matOfLinear (s3Table K) T = mat3 a 0 0 0 b 0 s t u := by
  rw [s3_isWeakMultiplier_iff]
  constructor
  · rintro ⟨a, b, R, hT⟩
    refine ⟨a, b, R (s3Table K).e, R (s3Table K).f, R (s3Table K).g, ?_⟩
    rw [matOfLinear_eq_mat3_iff]
    refine ⟨?_, ?_, ?_⟩ <;> rw [hT] <;> ext <;> simp
  · rintro ⟨a, b, s, t, u, hmat⟩
    rw [matOfLinear_eq_mat3_iff] at hmat
    rcases hmat with ⟨he, hf, hg⟩
    refine ⟨a, b, fun v ↦ s * v.fst + t * v.snd + u * v.thd, fun v ↦ ?_⟩
    rw [linear_apply_eq (s3Table K) T v, he, hf, hg]
    ext <;> simp <;> ring

/-- Section 6, Case (vii) ($S_3$): $M(S_3) = \{T_1^{a,b} \mid a,b \in K\} \oplus
\{R \in (Kg)^A \mid R(Ke+Kf) = \{0\}\}$. -/
theorem s3_isMultiplier_iff (T : (s3Table K).Alg → (s3Table K).Alg) :
    IsMultiplier T ↔
      ∃ (a b : K) (R : (s3Table K).Alg → K),
        (∀ x y : K, R ((s3Table K).mkVec x y 0) = 0) ∧
          ∀ u : (s3Table K).Alg, T u = (s3Table K).mkVec (a * u.fst) (b * u.snd) (R u) := by
  rw [isMultiplier_iff_isWeakMultiplier_and_map_mul, s3_isWeakMultiplier_iff]
  constructor
  · rintro ⟨⟨a, b, R, hT⟩, hmul⟩
    refine ⟨a, b, R, fun x y ↦ ?_, hT⟩
    have hm := congrArg Alg.thd
      (hmul ((s3Table K).e + (s3Table K).f) (x • (s3Table K).e + y • (s3Table K).f))
    have hprod : (((s3Table K).e + (s3Table K).f) *
        (x • (s3Table K).e + y • (s3Table K).f)) = (s3Table K).mkVec x y 0 := by
      ext <;> simp [s3Table]
    rw [hprod, hT, hT] at hm
    simpa using hm
  · rintro ⟨a, b, R, hR0, hT⟩
    refine ⟨⟨a, b, R, hT⟩, fun x y ↦ ?_⟩
    have hxy : x * y = (s3Table K).mkVec (x.fst * y.fst) (x.snd * y.snd) 0 := by
      ext <;> simp [s3Table]
    rw [hxy, hT ((s3Table K).mkVec _ _ 0), hR0, hT y]
    ext <;> simp [s3Table] <;> ring

/-- Section 6, Case (vii) ($S_3$): $LM(S_3) = \{\mathrm{mat3}\ a\ 0\ 0\ 0\ b\ 0\ 0\ 0\ u\}$. -/
theorem s3_linearMultiplier_iff_mat3 (T : Module.End K (s3Table K).Alg) :
    IsMultiplier T ↔
      ∃ a b u : K, matOfLinear (s3Table K) T = mat3 a 0 0 0 b 0 0 0 u := by
  rw [s3_isMultiplier_iff]
  constructor
  · rintro ⟨a, b, R, hR0, hT⟩
    refine ⟨a, b, R (s3Table K).g, ?_⟩
    rw [matOfLinear_eq_mat3_iff]
    have hRe : R (s3Table K).e = 0 := hR0 1 0
    have hRf : R (s3Table K).f = 0 := hR0 0 1
    refine ⟨?_, ?_, ?_⟩
    · rw [hT (s3Table K).e, hRe]; ext <;> simp
    · rw [hT (s3Table K).f, hRf]; ext <;> simp
    · rw [hT (s3Table K).g]; ext <;> simp
  · rintro ⟨a, b, u, hmat⟩
    rw [matOfLinear_eq_mat3_iff] at hmat
    rcases hmat with ⟨he, hf, hg⟩
    refine ⟨a, b, fun v ↦ u * v.thd, fun x y ↦ by simp, fun v ↦ ?_⟩
    rw [linear_apply_eq (s3Table K) T v, he, hf, hg]
    ext <;> simp <;> ring

/-- Section 6, Case (viii) ($S_4$): $M'(S_4) = \{T_1^{a,b} \mid a,b \in K\} \oplus (Kg)^A$. -/
theorem s4_isWeakMultiplier_iff (T : (s4Table K).Alg → (s4Table K).Alg) :
    IsWeakMultiplier T ↔
      ∃ (a b : K) (R : (s4Table K).Alg → K),
        ∀ u : (s4Table K).Alg,
          T u = (s4Table K).mkVec (a * u.fst) (b * u.fst + a * u.snd) (R u) := by
  constructor
  · intro hT
    have heu := fun u ↦ hT (s4Table K).e u
    let a : K := (T (s4Table K).e).fst
    let b : K := (T (s4Table K).e).snd
    refine ⟨a, b, fun u ↦ (T u).thd, fun u ↦ ?_⟩
    have h1 : (T u).fst = (T (s4Table K).e).fst * u.fst := by
      simpa using congrArg Alg.fst (heu u)
    have h2 : (T u).snd = (T (s4Table K).e).fst * u.snd + (T (s4Table K).e).snd * u.fst := by
      simpa using congrArg Alg.snd (heu u)
    ext
    · simp only [mkVec_fst]; exact h1
    · simp only [mkVec_snd, a, b]; linear_combination h2
    · rfl
  · rintro ⟨a, b, R, hT⟩ x y
    rw [hT x, hT y]
    ext <;> simp [s4Table] <;> ring

/-- Section 6, Case (viii) ($S_4$): $LM'(S_4) = \{\mathrm{mat3}\ a\ 0\ 0\ b\ a\ 0\ s\ t\ u\}$. -/
theorem s4_linearWeakMultiplier_iff_mat3 (T : Module.End K (s4Table K).Alg) :
    IsWeakMultiplier T ↔
      ∃ a b s t u : K, matOfLinear (s4Table K) T = mat3 a 0 0 b a 0 s t u := by
  rw [s4_isWeakMultiplier_iff]
  constructor
  · rintro ⟨a, b, R, hT⟩
    refine ⟨a, b, R (s4Table K).e, R (s4Table K).f, R (s4Table K).g, ?_⟩
    rw [matOfLinear_eq_mat3_iff]
    refine ⟨?_, ?_, ?_⟩ <;> rw [hT] <;> ext <;> simp
  · rintro ⟨a, b, s, t, u, hmat⟩
    rw [matOfLinear_eq_mat3_iff] at hmat
    rcases hmat with ⟨he, hf, hg⟩
    refine ⟨a, b, fun v ↦ s * v.fst + t * v.snd + u * v.thd, fun v ↦ ?_⟩
    rw [linear_apply_eq (s4Table K) T v, he, hf, hg]
    ext <;> simp <;> ring

/-- Section 6, Case (viii) ($S_4$): $M(S_4) = \{T_1^{a,b} \mid a,b \in K\} \oplus
\{R \in (Kg)^A \mid R(Ke+Kf) = \{0\}\}$. -/
theorem s4_isMultiplier_iff (T : (s4Table K).Alg → (s4Table K).Alg) :
    IsMultiplier T ↔
      ∃ (a b : K) (R : (s4Table K).Alg → K),
        (∀ x y : K, R ((s4Table K).mkVec x y 0) = 0) ∧
          ∀ u : (s4Table K).Alg,
            T u = (s4Table K).mkVec (a * u.fst) (b * u.fst + a * u.snd) (R u) := by
  rw [isMultiplier_iff_isWeakMultiplier_and_map_mul, s4_isWeakMultiplier_iff]
  constructor
  · rintro ⟨⟨a, b, R, hT⟩, hmul⟩
    refine ⟨a, b, R, fun x y ↦ ?_, hT⟩
    have hm := congrArg Alg.thd
      (hmul (s4Table K).e (x • (s4Table K).e + y • (s4Table K).f))
    have hprod : ((s4Table K).e * (x • (s4Table K).e + y • (s4Table K).f)) =
        (s4Table K).mkVec x y 0 := by
      ext <;> simp [s4Table]
    rw [hprod, hT, hT] at hm
    simpa using hm
  · rintro ⟨a, b, R, hR0, hT⟩
    refine ⟨⟨a, b, R, hT⟩, fun x y ↦ ?_⟩
    have hxy : x * y = (s4Table K).mkVec (x.fst * y.fst) (x.fst * y.snd + x.snd * y.fst) 0 := by
      ext <;> simp [s4Table]
    rw [hxy, hT ((s4Table K).mkVec _ _ 0), hR0, hT y]
    ext <;> simp [s4Table] <;> ring

/-- Section 6, Case (viii) ($S_4$): $LM(S_4) = \{\mathrm{mat3}\ a\ 0\ 0\ b\ a\ 0\ 0\ 0\ u\}$. -/
theorem s4_linearMultiplier_iff_mat3 (T : Module.End K (s4Table K).Alg) :
    IsMultiplier T ↔
      ∃ a b u : K, matOfLinear (s4Table K) T = mat3 a 0 0 b a 0 0 0 u := by
  rw [s4_isMultiplier_iff]
  constructor
  · rintro ⟨a, b, R, hR0, hT⟩
    refine ⟨a, b, R (s4Table K).g, ?_⟩
    rw [matOfLinear_eq_mat3_iff]
    have hRe : R (s4Table K).e = 0 := hR0 1 0
    have hRf : R (s4Table K).f = 0 := hR0 0 1
    refine ⟨?_, ?_, ?_⟩
    · rw [hT (s4Table K).e, hRe]; ext <;> simp
    · rw [hT (s4Table K).f, hRf]; ext <;> simp
    · rw [hT (s4Table K).g]; ext <;> simp
  · rintro ⟨a, b, u, hmat⟩
    rw [matOfLinear_eq_mat3_iff] at hmat
    rcases hmat with ⟨he, hf, hg⟩
    refine ⟨a, b, fun v ↦ u * v.thd, fun x y ↦ by simp, fun v ↦ ?_⟩
    rw [linear_apply_eq (s4Table K) T v, he, hf, hg]
    ext <;> simp <;> ring

end CaseS3S4

/-! ### Cases (ix), (x), (xi): Waved algebras $W_1, W_2, W_4$ -/

section CaseW1W2W4

variable {K : Type*} [CommRing K]

/-- Section 6, Case (ix) ($W_1$): $M'(W_1) = \{T^a_1 \mid a \in K\} \oplus (Ke+Kf)^A$. -/
theorem w1_isWeakMultiplier_iff (T : (w1Table K).Alg → (w1Table K).Alg) :
    IsWeakMultiplier T ↔
      ∃ (a : K) (R₁ R₂ : (w1Table K).Alg → K),
        ∀ u : (w1Table K).Alg, T u = (w1Table K).mkVec (R₁ u) (R₂ u) (a * u.thd) := by
  constructor
  · intro hT
    let a : K := (T (w1Table K).g).thd
    refine ⟨a, fun u ↦ (T u).fst, fun u ↦ (T u).snd, fun u ↦ ?_⟩
    have hgu : (T u).thd = (T (w1Table K).g).thd * u.thd := by
      simpa using congrArg Alg.fst (hT (w1Table K).g u)
    ext
    · rfl
    · rfl
    · simp only [mkVec_thd]; exact hgu
  · rintro ⟨a, R₁, R₂, hT⟩ x y
    rw [hT x, hT y]
    ext <;> simp [w1Table]; ring

/-- Section 6, Case (ix) ($W_1$): $LM'(W_1) = \{\mathrm{mat3}\ a\ b\ c\ p\ q\ r\ 0\ 0\ u\}$. -/
theorem w1_linearWeakMultiplier_iff_mat3 (T : Module.End K (w1Table K).Alg) :
    IsWeakMultiplier T ↔
      ∃ a b c p q r u : K, matOfLinear (w1Table K) T = mat3 a b c p q r 0 0 u := by
  rw [w1_isWeakMultiplier_iff]
  constructor
  · rintro ⟨u, R₁, R₂, hT⟩
    refine ⟨R₁ (w1Table K).e, R₁ (w1Table K).f, R₁ (w1Table K).g,
      R₂ (w1Table K).e, R₂ (w1Table K).f, R₂ (w1Table K).g, u, ?_⟩
    rw [matOfLinear_eq_mat3_iff]
    refine ⟨?_, ?_, ?_⟩ <;> rw [hT] <;> ext <;> simp
  · rintro ⟨a, b, c, p, q, r, u, hmat⟩
    rw [matOfLinear_eq_mat3_iff] at hmat
    rcases hmat with ⟨he, hf, hg⟩
    refine ⟨u, fun v ↦ a * v.fst + b * v.snd + c * v.thd,
      fun v ↦ p * v.fst + q * v.snd + r * v.thd, fun v ↦ ?_⟩
    rw [linear_apply_eq (w1Table K) T v, he, hf, hg]
    ext <;> simp <;> ring

/-- Section 6, Case (ix) ($W_1$): $M(W_1) = \{T_a \mid a \in K\} \oplus
\{R \in (Ke+Kf)^A \mid R(Ke) = \{0\}\}$. -/
theorem w1_isMultiplier_iff (T : (w1Table K).Alg → (w1Table K).Alg) :
    IsMultiplier T ↔
      ∃ (a : K) (R₁ R₂ : (w1Table K).Alg → K),
        (∀ x : K, R₁ ((w1Table K).mkVec x 0 0) = 0) ∧
          (∀ x : K, R₂ ((w1Table K).mkVec x 0 0) = 0) ∧
          ∀ u : (w1Table K).Alg, T u = (w1Table K).mkVec (a * u.fst + R₁ u) (R₂ u) (a * u.thd) := by
  rw [isMultiplier_iff_isWeakMultiplier_and_map_mul, w1_isWeakMultiplier_iff]
  constructor
  · rintro ⟨⟨a, R₁, R₂, hT⟩, hmul⟩
    refine ⟨a, fun u ↦ R₁ u - a * u.fst, R₂, fun x ↦ ?_, fun x ↦ ?_, fun u ↦ ?_⟩
    · have hm := congrArg Alg.fst (hmul (x • (w1Table K).g) (w1Table K).g)
      have hprod : ((x • (w1Table K).g) * (w1Table K).g) = (w1Table K).mkVec x 0 0 := by
        ext <;> simp [w1Table]
      rw [hprod, hT, hT] at hm
      have hm' : R₁ ((w1Table K).mkVec x 0 0) = x * a := by simpa using hm
      simp only [mkVec_fst]
      linear_combination hm'
    · have hm := congrArg Alg.snd (hmul (x • (w1Table K).g) (w1Table K).g)
      have hprod : ((x • (w1Table K).g) * (w1Table K).g) = (w1Table K).mkVec x 0 0 := by
        ext <;> simp [w1Table]
      rw [hprod, hT, hT] at hm
      simpa using hm
    · rw [hT u]; ext <;> simp
  · rintro ⟨a, R₁, R₂, hR1, hR2, hT⟩
    refine ⟨⟨a, fun u ↦ a * u.fst + R₁ u, R₂, fun u ↦ ?_⟩, fun x y ↦ ?_⟩
    · exact hT u
    · have hxy : x * y = (w1Table K).mkVec (x.thd * y.thd) 0 0 := by
        ext <;> simp [w1Table]
      rw [hxy, hT ((w1Table K).mkVec _ 0 0), hR1, hR2, hT y]
      ext <;> simp [w1Table]; ring

/-- Section 6, Case (ix) ($W_1$): $LM(W_1) = \{\mathrm{mat3}\ a\ b\ c\ 0\ q\ r\ 0\ 0\ a\}$. -/
theorem w1_linearMultiplier_iff_mat3 (T : Module.End K (w1Table K).Alg) :
    IsMultiplier T ↔
      ∃ a b c q r : K, matOfLinear (w1Table K) T = mat3 a b c 0 q r 0 0 a := by
  rw [w1_isMultiplier_iff]
  constructor
  · rintro ⟨a, R₁, R₂, hR1, hR2, hT⟩
    refine ⟨a, R₁ (w1Table K).f, R₁ (w1Table K).g, R₂ (w1Table K).f, R₂ (w1Table K).g, ?_⟩
    rw [matOfLinear_eq_mat3_iff]
    have hR1e : R₁ (w1Table K).e = 0 := hR1 1
    have hR2e : R₂ (w1Table K).e = 0 := hR2 1
    refine ⟨?_, ?_, ?_⟩
    · rw [hT (w1Table K).e, hR1e, hR2e]; ext <;> simp
    · rw [hT (w1Table K).f]; ext <;> simp
    · rw [hT (w1Table K).g]; ext <;> simp
  · rintro ⟨a, b, c, q, r, hmat⟩
    rw [matOfLinear_eq_mat3_iff] at hmat
    rcases hmat with ⟨he, hf, hg⟩
    refine ⟨a, fun v ↦ b * v.snd + c * v.thd, fun v ↦ q * v.snd + r * v.thd,
      fun x ↦ by simp, fun x ↦ by simp, fun v ↦ ?_⟩
    rw [linear_apply_eq (w1Table K) T v, he, hf, hg]
    ext <;> simp <;> ring

/-- Section 6, Case (x) ($W_2$): $M'(W_2) = \{T_q \mid q \in K\} \oplus (Ke)^A$. -/
theorem w2_isWeakMultiplier_iff (T : (w2Table K).Alg → (w2Table K).Alg) :
    IsWeakMultiplier T ↔
      ∃ (q : K) (R : (w2Table K).Alg → K),
        ∀ u : (w2Table K).Alg, T u = (w2Table K).mkVec (R u) (q * u.snd) (q * u.thd) := by
  constructor
  · intro hT
    have hgf : (T (w2Table K).f).snd = (T (w2Table K).g).thd := by
      simpa using congrArg Alg.fst (hT (w2Table K).g (w2Table K).f)
    let q : K := (T (w2Table K).f).snd
    refine ⟨q, fun u ↦ (T u).fst, fun u ↦ ?_⟩
    have hgu : (T u).snd = (T (w2Table K).g).thd * u.snd := by
      simpa using congrArg Alg.fst (hT (w2Table K).g u)
    have huf : u.thd * (T (w2Table K).f).snd = (T u).thd := by
      simpa using congrArg Alg.fst (hT u (w2Table K).f)
    ext
    · rfl
    · simp only [mkVec_snd, q, hgf]; exact hgu
    · simp only [mkVec_thd, q]; linear_combination -huf
  · rintro ⟨q, R, hT⟩ x y
    rw [hT x, hT y]
    ext <;> simp [w2Table]; ring

/-- Section 6, Case (x) ($W_2$): $LM'(W_2) = \{\mathrm{mat3}\ a\ b\ c\ 0\ q\ 0\ 0\ 0\ q\}$. -/
theorem w2_linearWeakMultiplier_iff_mat3 (T : Module.End K (w2Table K).Alg) :
    IsWeakMultiplier T ↔
      ∃ a b c q : K, matOfLinear (w2Table K) T = mat3 a b c 0 q 0 0 0 q := by
  rw [w2_isWeakMultiplier_iff]
  constructor
  · rintro ⟨q, R, hT⟩
    refine ⟨R (w2Table K).e, R (w2Table K).f, R (w2Table K).g, q, ?_⟩
    rw [matOfLinear_eq_mat3_iff]
    refine ⟨?_, ?_, ?_⟩ <;> rw [hT] <;> ext <;> simp
  · rintro ⟨a, b, c, q, hmat⟩
    rw [matOfLinear_eq_mat3_iff] at hmat
    rcases hmat with ⟨he, hf, hg⟩
    refine ⟨q, fun v ↦ a * v.fst + b * v.snd + c * v.thd, fun v ↦ ?_⟩
    rw [linear_apply_eq (w2Table K) T v, he, hf, hg]
    ext <;> simp <;> ring

/-- Section 6, Case (x) ($W_2$): $M(W_2) = \{S_a \mid a \in K\} \oplus
\{R \in (Ke)^A \mid R(Ke) = \{0\}\}$. -/
theorem w2_isMultiplier_iff (T : (w2Table K).Alg → (w2Table K).Alg) :
    IsMultiplier T ↔
      ∃ (a : K) (R : (w2Table K).Alg → K),
        (∀ x : K, R ((w2Table K).mkVec x 0 0) = 0) ∧
          ∀ u : (w2Table K).Alg, T u = a • u + (w2Table K).mkVec (R u) 0 0 := by
  rw [isMultiplier_iff_isWeakMultiplier_and_map_mul, w2_isWeakMultiplier_iff]
  constructor
  · rintro ⟨⟨a, R, hT⟩, hmul⟩
    refine ⟨a, fun u ↦ R u - a * u.fst, fun x ↦ ?_, fun u ↦ ?_⟩
    · have hm := congrArg Alg.fst (hmul (x • (w2Table K).g) (w2Table K).f)
      have hprod : ((x • (w2Table K).g) * (w2Table K).f) = (w2Table K).mkVec x 0 0 := by
        ext <;> simp [w2Table]
      rw [hprod, hT, hT] at hm
      have hm' : R ((w2Table K).mkVec x 0 0) = x * a := by simpa using hm
      simp only [mkVec_fst]
      linear_combination hm'
    · rw [hT u]; ext <;> simp
  · rintro ⟨a, R, hR0, hT⟩
    refine ⟨⟨a, fun u ↦ a * u.fst + R u, fun u ↦ ?_⟩, fun x y ↦ ?_⟩
    · rw [hT u]; ext <;> simp
    · have hxy : x * y = (w2Table K).mkVec (x.thd * y.snd) 0 0 := by
        ext <;> simp [w2Table]
      rw [hxy, hT ((w2Table K).mkVec _ 0 0), hR0, hT y]
      ext <;> simp [w2Table]; ring

/-- Section 6, Case (x) ($W_2$): $LM(W_2) = \{\mathrm{mat3}\ a\ b\ c\ 0\ a\ 0\ 0\ 0\ a\}$. -/
theorem w2_linearMultiplier_iff_mat3 (T : Module.End K (w2Table K).Alg) :
    IsMultiplier T ↔
      ∃ a b c : K, matOfLinear (w2Table K) T = mat3 a b c 0 a 0 0 0 a := by
  rw [w2_isMultiplier_iff]
  constructor
  · rintro ⟨a, R, hR0, hT⟩
    refine ⟨a, R (w2Table K).f, R (w2Table K).g, ?_⟩
    rw [matOfLinear_eq_mat3_iff]
    have hRe : R (w2Table K).e = 0 := hR0 1
    refine ⟨?_, ?_, ?_⟩
    · rw [hT (w2Table K).e, hRe]; ext <;> simp
    · rw [hT (w2Table K).f]; ext <;> simp
    · rw [hT (w2Table K).g]; ext <;> simp
  · rintro ⟨a, b, c, hmat⟩
    rw [matOfLinear_eq_mat3_iff] at hmat
    rcases hmat with ⟨he, hf, hg⟩
    refine ⟨a, fun v ↦ b * v.snd + c * v.thd, fun x ↦ by simp, fun v ↦ ?_⟩
    rw [linear_apply_eq (w2Table K) T v, he, hf, hg]
    ext <;> simp <;> ring

/-- Section 6, Case (xi) ($W_4$): $M'(W_4) = \{T_1^a \mid a \in K\} \oplus (Kf+Kg)^A$. -/
theorem w4_isWeakMultiplier_iff (T : (w4Table K).Alg → (w4Table K).Alg) :
    IsWeakMultiplier T ↔
      ∃ (a : K) (R₂ R₃ : (w4Table K).Alg → K),
        ∀ u : (w4Table K).Alg, T u = (w4Table K).mkVec (a * u.fst) (R₂ u) (R₃ u) := by
  constructor
  · intro hT
    let a : K := (T (w4Table K).e).fst
    refine ⟨a, fun u ↦ (T u).snd, fun u ↦ (T u).thd, fun u ↦ ?_⟩
    have heu : (T u).fst = (T (w4Table K).e).fst * u.fst := by
      simpa using congrArg Alg.fst (hT (w4Table K).e u)
    ext
    · simp only [mkVec_fst]; exact heu
    · rfl
    · rfl
  · rintro ⟨a, R₂, R₃, hT⟩ x y
    rw [hT x, hT y]
    ext <;> simp [w4Table]; ring

/-- Section 6, Case (xi) ($W_4$): $LM'(W_4) = \{\mathrm{mat3}\ a\ 0\ 0\ p\ q\ r\ s\ t\ u\}$. -/
theorem w4_linearWeakMultiplier_iff_mat3 (T : Module.End K (w4Table K).Alg) :
    IsWeakMultiplier T ↔
      ∃ a p q r s t u : K, matOfLinear (w4Table K) T = mat3 a 0 0 p q r s t u := by
  rw [w4_isWeakMultiplier_iff]
  constructor
  · rintro ⟨a, R₂, R₃, hT⟩
    refine ⟨a, R₂ (w4Table K).e, R₂ (w4Table K).f, R₂ (w4Table K).g,
      R₃ (w4Table K).e, R₃ (w4Table K).f, R₃ (w4Table K).g, ?_⟩
    rw [matOfLinear_eq_mat3_iff]
    refine ⟨?_, ?_, ?_⟩ <;> rw [hT] <;> ext <;> simp
  · rintro ⟨a, p, q, r, s, t, u, hmat⟩
    rw [matOfLinear_eq_mat3_iff] at hmat
    rcases hmat with ⟨he, hf, hg⟩
    refine ⟨a, fun v ↦ p * v.fst + q * v.snd + r * v.thd,
      fun v ↦ s * v.fst + t * v.snd + u * v.thd, fun v ↦ ?_⟩
    rw [linear_apply_eq (w4Table K) T v, he, hf, hg]
    ext <;> simp <;> ring

/-- Section 6, Case (xi) ($W_4$): $M(W_4) = \{T_1^a \mid a \in K\} \oplus
\{R \in (Kf+Kg)^A \mid R(Ke) = \{0\}\}$. -/
theorem w4_isMultiplier_iff (T : (w4Table K).Alg → (w4Table K).Alg) :
    IsMultiplier T ↔
      ∃ (a : K) (R₂ R₃ : (w4Table K).Alg → K),
        (∀ x : K, R₂ ((w4Table K).mkVec x 0 0) = 0) ∧
          (∀ x : K, R₃ ((w4Table K).mkVec x 0 0) = 0) ∧
          ∀ u : (w4Table K).Alg, T u = (w4Table K).mkVec (a * u.fst) (R₂ u) (R₃ u) := by
  rw [isMultiplier_iff_isWeakMultiplier_and_map_mul, w4_isWeakMultiplier_iff]
  constructor
  · rintro ⟨⟨a, R₂, R₃, hT⟩, hmul⟩
    refine ⟨a, R₂, R₃, fun x ↦ ?_, fun x ↦ ?_, hT⟩
    · have hm := congrArg Alg.snd (hmul (w4Table K).e (x • (w4Table K).e))
      have hprod : ((w4Table K).e * (x • (w4Table K).e)) = (w4Table K).mkVec x 0 0 := by
        ext <;> simp [w4Table]
      rw [hprod, hT, hT] at hm
      simpa using hm
    · have hm := congrArg Alg.thd (hmul (w4Table K).e (x • (w4Table K).e))
      have hprod : ((w4Table K).e * (x • (w4Table K).e)) = (w4Table K).mkVec x 0 0 := by
        ext <;> simp [w4Table]
      rw [hprod, hT, hT] at hm
      simpa using hm
  · rintro ⟨a, R₂, R₃, hR2, hR3, hT⟩
    refine ⟨⟨a, R₂, R₃, hT⟩, fun x y ↦ ?_⟩
    have hxy : x * y = (w4Table K).mkVec (x.fst * y.fst) 0 0 := by
      ext <;> simp [w4Table]
    rw [hxy, hT ((w4Table K).mkVec _ 0 0), hR2, hR3, hT y]
    ext <;> simp [w4Table]; ring

/-- Section 6, Case (xi) ($W_4$): $LM(W_4) = \{\mathrm{mat3}\ a\ 0\ 0\ 0\ q\ r\ 0\ t\ u\}$. -/
theorem w4_linearMultiplier_iff_mat3 (T : Module.End K (w4Table K).Alg) :
    IsMultiplier T ↔
      ∃ a q r t u : K, matOfLinear (w4Table K) T = mat3 a 0 0 0 q r 0 t u := by
  rw [w4_isMultiplier_iff]
  constructor
  · rintro ⟨a, R₂, R₃, hR2, hR3, hT⟩
    refine ⟨a, R₂ (w4Table K).f, R₂ (w4Table K).g, R₃ (w4Table K).f, R₃ (w4Table K).g, ?_⟩
    rw [matOfLinear_eq_mat3_iff]
    have hR2e : R₂ (w4Table K).e = 0 := hR2 1
    have hR3e : R₃ (w4Table K).e = 0 := hR3 1
    refine ⟨?_, ?_, ?_⟩
    · rw [hT (w4Table K).e, hR2e, hR3e]; ext <;> simp
    · rw [hT (w4Table K).f]; ext <;> simp
    · rw [hT (w4Table K).g]; ext <;> simp
  · rintro ⟨a, q, r, t, u, hmat⟩
    rw [matOfLinear_eq_mat3_iff] at hmat
    rcases hmat with ⟨he, hf, hg⟩
    refine ⟨a, fun v ↦ q * v.snd + r * v.thd, fun v ↦ t * v.snd + u * v.thd,
      fun x ↦ by simp, fun x ↦ by simp, fun v ↦ ?_⟩
    rw [linear_apply_eq (w4Table K) T v, he, hf, hg]
    ext <;> simp <;> ring

end CaseW1W2W4

end Papers.arxiv_2301_03735
