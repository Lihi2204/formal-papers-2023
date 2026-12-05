module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ayaz Ahmed, P. Ramadevi, Shoaib Akhtar,
   "Quantum $3j$-symbols for $U_q(\mathfrak{sl}_3)$", arXiv:2304.01738,
   https://arxiv.org/abs/2304.01738. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.Order.Group.Unbundled.Abs
public import Mathlib.Data.Rat.Lemmas

import Mathlib.Tactic.Ext
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs

/-!
# $\mathfrak{sl}_3$ Weight Diagrams, Subalgebra Quantum Numbers, and Lowering Paths

This module formalizes the weight-lattice geometry of Section 3 and the lowering
operator path constructions of Appendix A in Ayaz Ahmed,
P. Ramadevi, and Shoaib Akhtar, *Quantum $3j$-symbols for $U_q(\mathfrak{sl}_3)$*
(`arXiv:2304.01738`).

## Main declarations

- `Papers.arxiv_2304_01738.Sl3Weight`, `Papers.arxiv_2304_01738.sl3InnerProd`,
  `Papers.arxiv_2304_01738.fundWeight1`, `Papers.arxiv_2304_01738.fundWeight2`,
  `Papers.arxiv_2304_01738.simpleRoot1`, `Papers.arxiv_2304_01738.simpleRoot2`,
  `Papers.arxiv_2304_01738.posRoot3`: $\mathfrak{sl}_3$ weight lattice in fundamental-weight
  coordinates with the normalized Killing inner product $\boldsymbol{\alpha}_i \cdot
  \boldsymbol{\alpha}_j = \delta_{ij} - \frac{1}{2}\delta_{|i-j|=1}$.
- `Papers.arxiv_2304_01738.highestWeight`, `Papers.arxiv_2304_01738.weightVec`,
  `Papers.arxiv_2304_01738.IsValidWeight`: highest weight $\boldsymbol{\lambda} = n
  \boldsymbol{\mu}_1 + m \boldsymbol{\mu}_2$ and weight vectors $\boldsymbol{\omega} =
  \boldsymbol{\lambda} - A \boldsymbol{\alpha}_1 - B \boldsymbol{\alpha}_2$.
- `Papers.arxiv_2304_01738.sl3SubalgebraJ1`, `Papers.arxiv_2304_01738.sl3SubalgebraJ2`,
  `Papers.arxiv_2304_01738.sl3SubalgebraJ3`, `Papers.arxiv_2304_01738.sl3SubalgebraM1`,
  `Papers.arxiv_2304_01738.sl3SubalgebraM2`, `Papers.arxiv_2304_01738.sl3SubalgebraM3`,
  `Papers.arxiv_2304_01738.validWeight_subalgebra_bounds`: effective $U_q(\mathfrak{sl}_2)$
  subalgebra spin and magnetic quantum numbers $\vec{j}(\boldsymbol{\omega}),
  \vec{m}(\boldsymbol{\omega})$.
- `Papers.arxiv_2304_01738.LoweringRoot`, `Papers.arxiv_2304_01738.shellLoweringPath`,
  `Papers.arxiv_2304_01738.weightMultiplicity`,
  `Papers.arxiv_2304_01738.weightMultiplicity_eq_kostant`,
  `Papers.arxiv_2304_01738.weightMultiplicity_eq_sum_shells`,
  `Papers.arxiv_2304_01738.weightMultiplicity_inner_shell`,
  `Papers.arxiv_2304_01738.weightMultiplicity_conjugate`,
  `Papers.arxiv_2304_01738.two_mul_sum_weightMultiplicity`: systematic lowering-operator
  sequences for outer (black) and inner (red, green, ...) shells, exact weight-space
  multiplicity, Kostant/shell-sum formulas, and Weyl dimension sum.
- `Papers.arxiv_2304_01738.conjugateWeight`, `Papers.arxiv_2304_01738.sl3SubalgebraJ_conjugate`:
  conjugation symmetry $(n, m) \leftrightarrow (m, n)$, $\boldsymbol{\mu}_1 \leftrightarrow
  \boldsymbol{\mu}_2$, $\boldsymbol{\alpha}_1 \leftrightarrow \boldsymbol{\alpha}_2$.

## Source correspondence

- `main.tex`:
  - Eqs. (16)–(18): `Sl3Weight`, `sl3InnerProd`, `simpleRoot1`, `simpleRoot2`, `posRoot3`,
    `fundWeight1`, `fundWeight2`
  - Eq. (19), Eqs. (20)–(23):
    `sl3SubalgebraJ1`–`sl3SubalgebraJ3`, `sl3SubalgebraM1`–`sl3SubalgebraM3`,
    `pointF_subalgebra_values`
  - Eq. (35): `conjugateWeight`, `sl3SubalgebraJ_conjugate`, `sl3SubalgebraM_conjugate`,
    `weightMultiplicity_conjugate`
  - Section 3 & Appendix A (`\label{Appendix A:choice of paths}`,
    Eqs. (36)–(38)): `LoweringRoot`, `shellLoweringPath`, `shellLoweringPath_rootShift`,
    `weightMultiplicity`, `weightMultiplicity_of_not_valid`, `weightMultiplicity_pos_iff`,
    `weightMultiplicity_eq_kostant`, `weightMultiplicity_eq_sum_shells`,
    `weightMultiplicity_symm_zero`, `weightMultiplicity_inner_shell`,
    `pointF_multiplicity`, `fig52_weightMultiplicity_checks`, `two_mul_sum_weightMultiplicity`
-/

public section

namespace Papers.arxiv_2304_01738

/-! ### $\mathfrak{sl}_3$ weight lattice, simple roots, and fundamental weights -/

/-- A weight vector in the $\mathfrak{sl}_3$ weight lattice, parameterized by its Dynkin
coordinates $(c_1, c_2) \in \mathbb{Q} \times \mathbb{Q}$ representing
$c_1 \boldsymbol{\mu}_1 + c_2 \boldsymbol{\mu}_2$. -/
abbrev Sl3Weight : Type := ℚ × ℚ

/-- The first fundamental weight $\boldsymbol{\mu}_1 = (1, 0)$. -/
def fundWeight1 : Sl3Weight := (1, 0)

/-- The second fundamental weight $\boldsymbol{\mu}_2 = (0, 1)$. -/
def fundWeight2 : Sl3Weight := (0, 1)

/-- The first simple root $\boldsymbol{\alpha}_1 = 2\boldsymbol{\mu}_1 - \boldsymbol{\mu}_2$. -/
def simpleRoot1 : Sl3Weight := (2, -1)

/-- The second simple root $\boldsymbol{\alpha}_2 = -\boldsymbol{\mu}_1 + 2\boldsymbol{\mu}_2$. -/
def simpleRoot2 : Sl3Weight := (-1, 2)

/-- The third positive root $\boldsymbol{\alpha}_3 = \boldsymbol{\alpha}_1 + \boldsymbol{\alpha}_2
= \boldsymbol{\mu}_1 + \boldsymbol{\mu}_2$. -/
def posRoot3 : Sl3Weight := (1, 1)

/-- Normalized $\mathfrak{sl}_3$ inner product on Dynkin coordinates satisfying
$\boldsymbol{\alpha}_i \cdot \boldsymbol{\alpha}_j = \delta_{ij} - \frac{1}{2}\delta_{|i-j|=1}$
and $\boldsymbol{\mu}_i \cdot \boldsymbol{\alpha}_j = \frac{1}{2}\delta_{ij}$. -/
def sl3InnerProd (u v : Sl3Weight) : ℚ :=
  (2 * u.1 * v.1 + u.1 * v.2 + u.2 * v.1 + 2 * u.2 * v.2) / 6

theorem posRoot3_eq_add :
    posRoot3 = (simpleRoot1.1 + simpleRoot2.1, simpleRoot1.2 + simpleRoot2.2) := by
  simp only [posRoot3, simpleRoot1, simpleRoot2]
  norm_num

@[simp]
theorem innerProd_alpha1_alpha1 : sl3InnerProd simpleRoot1 simpleRoot1 = 1 := by
  simp only [sl3InnerProd, simpleRoot1]; norm_num

@[simp]
theorem innerProd_alpha2_alpha2 : sl3InnerProd simpleRoot2 simpleRoot2 = 1 := by
  simp only [sl3InnerProd, simpleRoot2]; norm_num

@[simp]
theorem innerProd_alpha3_alpha3 : sl3InnerProd posRoot3 posRoot3 = 1 := by
  simp only [sl3InnerProd, posRoot3]; norm_num

@[simp]
theorem innerProd_alpha1_alpha2 : sl3InnerProd simpleRoot1 simpleRoot2 = -1 / 2 := by
  simp only [sl3InnerProd, simpleRoot1, simpleRoot2]; norm_num

@[simp]
theorem innerProd_alpha2_alpha1 : sl3InnerProd simpleRoot2 simpleRoot1 = -1 / 2 := by
  simp only [sl3InnerProd, simpleRoot1, simpleRoot2]; norm_num

@[simp]
theorem innerProd_alpha1_alpha3 : sl3InnerProd simpleRoot1 posRoot3 = 1 / 2 := by
  simp only [sl3InnerProd, simpleRoot1, posRoot3]; norm_num

@[simp]
theorem innerProd_alpha2_alpha3 : sl3InnerProd simpleRoot2 posRoot3 = 1 / 2 := by
  simp only [sl3InnerProd, simpleRoot2, posRoot3]; norm_num

@[simp]
theorem innerProd_mu1_alpha1 : sl3InnerProd fundWeight1 simpleRoot1 = 1 / 2 := by
  simp only [sl3InnerProd, fundWeight1, simpleRoot1]; norm_num

@[simp]
theorem innerProd_mu1_alpha2 : sl3InnerProd fundWeight1 simpleRoot2 = 0 := by
  simp only [sl3InnerProd, fundWeight1, simpleRoot2]; norm_num

@[simp]
theorem innerProd_mu2_alpha1 : sl3InnerProd fundWeight2 simpleRoot1 = 0 := by
  simp only [sl3InnerProd, fundWeight2, simpleRoot1]; norm_num

@[simp]
theorem innerProd_mu2_alpha2 : sl3InnerProd fundWeight2 simpleRoot2 = 1 / 2 := by
  simp only [sl3InnerProd, fundWeight2, simpleRoot2]; norm_num

@[simp]
theorem innerProd_mu1_alpha3 : sl3InnerProd fundWeight1 posRoot3 = 1 / 2 := by
  simp only [sl3InnerProd, fundWeight1, posRoot3]; norm_num

@[simp]
theorem innerProd_mu2_alpha3 : sl3InnerProd fundWeight2 posRoot3 = 1 / 2 := by
  simp only [sl3InnerProd, fundWeight2, posRoot3]; norm_num

/-! ### Highest weights, weight diagrams, and effective $U_q(\mathfrak{sl}_2)$ quantum numbers -/

/-- The highest weight $\boldsymbol{\lambda} = n \boldsymbol{\mu}_1 + m \boldsymbol{\mu}_2$
of the irreducible $\mathfrak{sl}_3$ representation $(n, m)$. -/
def highestWeight (n m : ℕ) : Sl3Weight :=
  ((n : ℚ), (m : ℚ))

/-- The weight vector $\boldsymbol{\omega} = \boldsymbol{\lambda} - A \boldsymbol{\alpha}_1 -
B \boldsymbol{\alpha}_2$ in the weight diagram of $\boldsymbol{\lambda} = n \boldsymbol{\mu}_1 +
m \boldsymbol{\mu}_2$. -/
def weightVec (n m : ℕ) (A B : ℤ) : Sl3Weight :=
  ((n : ℚ) - 2 * (A : ℚ) + (B : ℚ), (m : ℚ) + (A : ℚ) - 2 * (B : ℚ))

theorem weightVec_def (n m : ℕ) (A B : ℤ) :
    weightVec n m A B =
      ((n : ℚ) - 2 * (A : ℚ) + (B : ℚ), (m : ℚ) + (A : ℚ) - 2 * (B : ℚ)) := by
  rfl

/-- Exact decomposition $\boldsymbol{\omega} = n \boldsymbol{\mu}_1 + m \boldsymbol{\mu}_2 -
A \boldsymbol{\alpha}_1 - B \boldsymbol{\alpha}_2$ in Dynkin coordinates. -/
theorem weightVec_eq_comb (n m : ℕ) (A B : ℤ) :
    weightVec n m A B =
      ((n : ℚ) * fundWeight1.1 + (m : ℚ) * fundWeight2.1 -
          (A : ℚ) * simpleRoot1.1 - (B : ℚ) * simpleRoot2.1,
       (n : ℚ) * fundWeight1.2 + (m : ℚ) * fundWeight2.2 -
          (A : ℚ) * simpleRoot1.2 - (B : ℚ) * simpleRoot2.2) := by
  simp only [weightVec, fundWeight1, fundWeight2, simpleRoot1, simpleRoot2]
  ext <;> ring

@[simp]
theorem weightVec_fst (n m : ℕ) (A B : ℤ) :
    (weightVec n m A B).1 = (n : ℚ) - 2 * (A : ℚ) + (B : ℚ) := by
  simp only [weightVec]

@[simp]
theorem weightVec_snd (n m : ℕ) (A B : ℤ) :
    (weightVec n m A B).2 = (m : ℚ) + (A : ℚ) - 2 * (B : ℚ) := by
  simp only [weightVec]

/-- Validity condition for a weight $\boldsymbol{\lambda} - A\boldsymbol{\alpha}_1 -
B\boldsymbol{\alpha}_2$ to lie inside the hexagonal weight diagram of $(n, m)$. -/
@[expose]
def IsValidWeight (n m : ℕ) (A B : ℤ) : Prop :=
  0 ≤ A ∧ 0 ≤ B ∧ A ≤ (n : ℤ) + B ∧ B ≤ (m : ℤ) + A ∧
    A ≤ (n : ℤ) + (m : ℤ) ∧ B ≤ (n : ℤ) + (m : ℤ)

theorem IsValidWeight_iff (n m : ℕ) (A B : ℤ) :
    IsValidWeight n m A B ↔
      0 ≤ A ∧ 0 ≤ B ∧ A ≤ (n : ℤ) + B ∧ B ≤ (m : ℤ) + A ∧
        A ≤ (n : ℤ) + (m : ℤ) ∧ B ≤ (n : ℤ) + (m : ℤ) := Iff.rfl

/-- Decidability of `IsValidWeight`. -/
scoped instance instDecidableIsValidWeight (n m : ℕ) (A B : ℤ) :
    Decidable (IsValidWeight n m A B) :=
  inferInstanceAs (Decidable (0 ≤ A ∧ 0 ≤ B ∧ A ≤ (n : ℤ) + B ∧ B ≤ (m : ℤ) + A ∧
    A ≤ (n : ℤ) + (m : ℤ) ∧ B ≤ (n : ℤ) + (m : ℤ)))

/-- Effective $\boldsymbol{\alpha}_1$-subalgebra spin $j^{(1)}(\boldsymbol{\omega})$. -/
def sl3SubalgebraJ1 (n m : ℕ) (_A B : ℤ) : ℚ :=
  sl3InnerProd (weightVec n m (max (B - (m : ℤ)) 0) B) simpleRoot1

/-- Effective $\boldsymbol{\alpha}_2$-subalgebra spin $j^{(2)}(\boldsymbol{\omega})$. -/
def sl3SubalgebraJ2 (n m : ℕ) (A _B : ℤ) : ℚ :=
  sl3InnerProd (weightVec n m A (max (A - (n : ℤ)) 0)) simpleRoot2

/-- Effective $\boldsymbol{\alpha}_3$-subalgebra spin $j^{(3)}(\boldsymbol{\omega})$. -/
def sl3SubalgebraJ3 (n m : ℕ) (A B : ℤ) : ℚ :=
  if B ≤ A then
    sl3InnerProd (weightVec n m (A - B) 0) posRoot3
  else
    sl3InnerProd (weightVec n m 0 (B - A)) posRoot3

/-- Effective $\boldsymbol{\alpha}_1$-subalgebra projection $m^{(1)}(\boldsymbol{\omega}) =
\boldsymbol{\omega} \cdot \boldsymbol{\alpha}_1$. -/
def sl3SubalgebraM1 (n m : ℕ) (A B : ℤ) : ℚ :=
  sl3InnerProd (weightVec n m A B) simpleRoot1

/-- Effective $\boldsymbol{\alpha}_2$-subalgebra projection $m^{(2)}(\boldsymbol{\omega}) =
\boldsymbol{\omega} \cdot \boldsymbol{\alpha}_2$. -/
def sl3SubalgebraM2 (n m : ℕ) (A B : ℤ) : ℚ :=
  sl3InnerProd (weightVec n m A B) simpleRoot2

/-- Effective $\boldsymbol{\alpha}_3$-subalgebra projection $m^{(3)}(\boldsymbol{\omega}) =
\boldsymbol{\omega} \cdot \boldsymbol{\alpha}_3$. -/
def sl3SubalgebraM3 (n m : ℕ) (A B : ℤ) : ℚ :=
  sl3InnerProd (weightVec n m A B) posRoot3

/-- Closed-form rational expression for $2 j^{(1)}(\boldsymbol{\omega})$. -/
theorem two_mul_sl3SubalgebraJ1 (n m : ℕ) (A B : ℤ) :
    2 * sl3SubalgebraJ1 n m A B = (n : ℚ) + (B : ℚ) - 2 * ((max (B - (m : ℤ)) 0 : ℤ) : ℚ) := by
  simp only [sl3SubalgebraJ1, sl3InnerProd, weightVec, simpleRoot1]
  ring

/-- Closed-form rational expression for $2 j^{(2)}(\boldsymbol{\omega})$. -/
theorem two_mul_sl3SubalgebraJ2 (n m : ℕ) (A B : ℤ) :
    2 * sl3SubalgebraJ2 n m A B = (m : ℚ) + (A : ℚ) - 2 * ((max (A - (n : ℤ)) 0 : ℤ) : ℚ) := by
  simp only [sl3SubalgebraJ2, sl3InnerProd, weightVec, simpleRoot2]
  ring

/-- Closed-form rational expression for $2 j^{(3)}(\boldsymbol{\omega})$. -/
theorem two_mul_sl3SubalgebraJ3 (n m : ℕ) (A B : ℤ) :
    2 * sl3SubalgebraJ3 n m A B = (n : ℚ) + (m : ℚ) - ((|A - B| : ℤ) : ℚ) := by
  simp only [sl3SubalgebraJ3, sl3InnerProd, weightVec, posRoot3]
  split_ifs with h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    push_cast
    ring
  · rw [abs_of_neg (sub_neg.mpr (not_le.mp h))]
    push_cast
    ring

/-- Closed-form rational expression for $2 m^{(1)}(\boldsymbol{\omega})$. -/
theorem two_mul_sl3SubalgebraM1 (n m : ℕ) (A B : ℤ) :
    2 * sl3SubalgebraM1 n m A B = (n : ℚ) - 2 * (A : ℚ) + (B : ℚ) := by
  simp only [sl3SubalgebraM1, sl3InnerProd, weightVec, simpleRoot1]
  ring

/-- Closed-form rational expression for $2 m^{(2)}(\boldsymbol{\omega})$. -/
theorem two_mul_sl3SubalgebraM2 (n m : ℕ) (A B : ℤ) :
    2 * sl3SubalgebraM2 n m A B = (m : ℚ) + (A : ℚ) - 2 * (B : ℚ) := by
  simp only [sl3SubalgebraM2, sl3InnerProd, weightVec, simpleRoot2]
  ring

/-- Closed-form rational expression for $2 m^{(3)}(\boldsymbol{\omega})$. -/
theorem two_mul_sl3SubalgebraM3 (n m : ℕ) (A B : ℤ) :
    2 * sl3SubalgebraM3 n m A B = (n : ℚ) + (m : ℚ) - (A : ℚ) - (B : ℚ) := by
  simp only [sl3SubalgebraM3, sl3InnerProd, weightVec, posRoot3]
  ring

/-- **Subalgebra spin-projection bounds**: for every valid weight $\boldsymbol{\omega}$ of
$(n, m)$ and each $i \in \{1, 2, 3\}$, $j^{(i)}(\boldsymbol{\omega}) \ge 0$,
$-j^{(i)}(\boldsymbol{\omega}) \le m^{(i)}(\boldsymbol{\omega}) \le j^{(i)}(\boldsymbol{\omega})$,
and $j^{(i)}(\boldsymbol{\omega}) \pm m^{(i)}(\boldsymbol{\omega}) \in \mathbb{N}$. -/
theorem validWeight_subalgebra_bounds {n m : ℕ} {A B : ℤ} (h : IsValidWeight n m A B) :
    (0 ≤ sl3SubalgebraJ1 n m A B ∧
      -sl3SubalgebraJ1 n m A B ≤ sl3SubalgebraM1 n m A B ∧
      sl3SubalgebraM1 n m A B ≤ sl3SubalgebraJ1 n m A B ∧
      ∃ p q : ℕ, sl3SubalgebraJ1 n m A B + sl3SubalgebraM1 n m A B = p ∧
        sl3SubalgebraJ1 n m A B - sl3SubalgebraM1 n m A B = q) ∧
    (0 ≤ sl3SubalgebraJ2 n m A B ∧
      -sl3SubalgebraJ2 n m A B ≤ sl3SubalgebraM2 n m A B ∧
      sl3SubalgebraM2 n m A B ≤ sl3SubalgebraJ2 n m A B ∧
      ∃ p q : ℕ, sl3SubalgebraJ2 n m A B + sl3SubalgebraM2 n m A B = p ∧
        sl3SubalgebraJ2 n m A B - sl3SubalgebraM2 n m A B = q) ∧
    (0 ≤ sl3SubalgebraJ3 n m A B ∧
      -sl3SubalgebraJ3 n m A B ≤ sl3SubalgebraM3 n m A B ∧
      sl3SubalgebraM3 n m A B ≤ sl3SubalgebraJ3 n m A B ∧
      ∃ p q : ℕ, sl3SubalgebraJ3 n m A B + sl3SubalgebraM3 n m A B = p ∧
        sl3SubalgebraJ3 n m A B - sl3SubalgebraM3 n m A B = q) := by
  rcases h with ⟨hA, hB, hAB, hBA, hAnm, hBnm⟩
  have h1 : 0 ≤ sl3SubalgebraJ1 n m A B ∧
      -sl3SubalgebraJ1 n m A B ≤ sl3SubalgebraM1 n m A B ∧
      sl3SubalgebraM1 n m A B ≤ sl3SubalgebraJ1 n m A B ∧
      ∃ p q : ℕ, sl3SubalgebraJ1 n m A B + sl3SubalgebraM1 n m A B = p ∧
        sl3SubalgebraJ1 n m A B - sl3SubalgebraM1 n m A B = q := by
    have hj := two_mul_sl3SubalgebraJ1 n m A B
    have hm := two_mul_sl3SubalgebraM1 n m A B
    have hmax : (max (B - (m : ℤ)) 0 = B - (m : ℤ) ∧ 0 ≤ B - (m : ℤ)) ∨
        (max (B - (m : ℤ)) 0 = 0 ∧ B - (m : ℤ) < 0) := by
      rcases le_or_gt 0 (B - (m : ℤ)) with hle | hgt
      · exact Or.inl ⟨max_eq_left hle, hle⟩
      · exact Or.inr ⟨max_eq_right hgt.le, hgt⟩
    have hnonneg1 : 0 ≤ (n : ℤ) + B - A - max (B - (m : ℤ)) 0 := by
      rcases hmax with ⟨h1', _⟩ | ⟨h1', _⟩ <;> rw [h1'] <;> omega
    have hnonneg2 : 0 ≤ A - max (B - (m : ℤ)) 0 := by
      rcases hmax with ⟨h1', _⟩ | ⟨h1', _⟩ <;> rw [h1'] <;> omega
    refine ⟨?_, ?_, ?_,
      ⟨((n : ℤ) + B - A - max (B - (m : ℤ)) 0).toNat, (A - max (B - (m : ℤ)) 0).toNat, ?_, ?_⟩⟩
    · have : (0 : ℚ) ≤ (n : ℚ) + (B : ℚ) - 2 * ((max (B - (m : ℤ)) 0 : ℤ) : ℚ) := by
        exact_mod_cast (show (0 : ℤ) ≤ (n : ℤ) + B - 2 * max (B - (m : ℤ)) 0 by
          rcases hmax with ⟨h1', _⟩ | ⟨h1', _⟩ <;> rw [h1'] <;> omega)
      linarith
    · have : (0 : ℚ) ≤ (n : ℚ) + (B : ℚ) - (A : ℚ) - ((max (B - (m : ℤ)) 0 : ℤ) : ℚ) := by
        exact_mod_cast hnonneg1
      linarith
    · have : (0 : ℚ) ≤ (A : ℚ) - ((max (B - (m : ℤ)) 0 : ℤ) : ℚ) := by
        exact_mod_cast hnonneg2
      linarith
    · have hcast : (((n : ℤ) + B - A - max (B - (m : ℤ)) 0).toNat : ℚ) =
          (n : ℚ) + (B : ℚ) - (A : ℚ) - ((max (B - (m : ℤ)) 0 : ℤ) : ℚ) := by
        exact_mod_cast Int.toNat_of_nonneg hnonneg1
      linarith
    · have hcast : ((A - max (B - (m : ℤ)) 0).toNat : ℚ) =
          (A : ℚ) - ((max (B - (m : ℤ)) 0 : ℤ) : ℚ) := by
        exact_mod_cast Int.toNat_of_nonneg hnonneg2
      linarith
  have h2 : 0 ≤ sl3SubalgebraJ2 n m A B ∧
      -sl3SubalgebraJ2 n m A B ≤ sl3SubalgebraM2 n m A B ∧
      sl3SubalgebraM2 n m A B ≤ sl3SubalgebraJ2 n m A B ∧
      ∃ p q : ℕ, sl3SubalgebraJ2 n m A B + sl3SubalgebraM2 n m A B = p ∧
        sl3SubalgebraJ2 n m A B - sl3SubalgebraM2 n m A B = q := by
    have hj := two_mul_sl3SubalgebraJ2 n m A B
    have hm := two_mul_sl3SubalgebraM2 n m A B
    have hmax : (max (A - (n : ℤ)) 0 = A - (n : ℤ) ∧ 0 ≤ A - (n : ℤ)) ∨
        (max (A - (n : ℤ)) 0 = 0 ∧ A - (n : ℤ) < 0) := by
      rcases le_or_gt 0 (A - (n : ℤ)) with hle | hgt
      · exact Or.inl ⟨max_eq_left hle, hle⟩
      · exact Or.inr ⟨max_eq_right hgt.le, hgt⟩
    have hnonneg1 : 0 ≤ (m : ℤ) + A - B - max (A - (n : ℤ)) 0 := by
      rcases hmax with ⟨h1', _⟩ | ⟨h1', _⟩ <;> rw [h1'] <;> omega
    have hnonneg2 : 0 ≤ B - max (A - (n : ℤ)) 0 := by
      rcases hmax with ⟨h1', _⟩ | ⟨h1', _⟩ <;> rw [h1'] <;> omega
    refine ⟨?_, ?_, ?_,
      ⟨((m : ℤ) + A - B - max (A - (n : ℤ)) 0).toNat, (B - max (A - (n : ℤ)) 0).toNat, ?_, ?_⟩⟩
    · have : (0 : ℚ) ≤ (m : ℚ) + (A : ℚ) - 2 * ((max (A - (n : ℤ)) 0 : ℤ) : ℚ) := by
        exact_mod_cast (show (0 : ℤ) ≤ (m : ℤ) + A - 2 * max (A - (n : ℤ)) 0 by
          rcases hmax with ⟨h1', _⟩ | ⟨h1', _⟩ <;> rw [h1'] <;> omega)
      linarith
    · have : (0 : ℚ) ≤ (m : ℚ) + (A : ℚ) - (B : ℚ) - ((max (A - (n : ℤ)) 0 : ℤ) : ℚ) := by
        exact_mod_cast hnonneg1
      linarith
    · have : (0 : ℚ) ≤ (B : ℚ) - ((max (A - (n : ℤ)) 0 : ℤ) : ℚ) := by
        exact_mod_cast hnonneg2
      linarith
    · have hcast : (((m : ℤ) + A - B - max (A - (n : ℤ)) 0).toNat : ℚ) =
          (m : ℚ) + (A : ℚ) - (B : ℚ) - ((max (A - (n : ℤ)) 0 : ℤ) : ℚ) := by
        exact_mod_cast Int.toNat_of_nonneg hnonneg1
      linarith
    · have hcast : ((B - max (A - (n : ℤ)) 0).toNat : ℚ) =
          (B : ℚ) - ((max (A - (n : ℤ)) 0 : ℤ) : ℚ) := by
        exact_mod_cast Int.toNat_of_nonneg hnonneg2
      linarith
  have h3 : 0 ≤ sl3SubalgebraJ3 n m A B ∧
      -sl3SubalgebraJ3 n m A B ≤ sl3SubalgebraM3 n m A B ∧
      sl3SubalgebraM3 n m A B ≤ sl3SubalgebraJ3 n m A B ∧
      ∃ p q : ℕ, sl3SubalgebraJ3 n m A B + sl3SubalgebraM3 n m A B = p ∧
        sl3SubalgebraJ3 n m A B - sl3SubalgebraM3 n m A B = q := by
    have hj := two_mul_sl3SubalgebraJ3 n m A B
    have hm := two_mul_sl3SubalgebraM3 n m A B
    have habs : (|A - B| = A - B ∧ B ≤ A) ∨ (|A - B| = B - A ∧ A < B) := by
      rcases le_or_gt B A with hle | hgt
      · exact Or.inl ⟨abs_of_nonneg (by omega), hle⟩
      · exact Or.inr ⟨by rw [abs_of_neg (by omega)]; ring, hgt⟩
    have hnonneg1 : 0 ≤ (n : ℤ) + (m : ℤ) - max A B := by
      rcases habs with ⟨_, hle⟩ | ⟨_, hgt⟩
      · rw [max_eq_left hle]; omega
      · rw [max_eq_right hgt.le]; omega
    have hnonneg2 : 0 ≤ min A B := le_min hA hB
    refine ⟨?_, ?_, ?_, ⟨((n : ℤ) + (m : ℤ) - max A B).toNat, (min A B).toNat, ?_, ?_⟩⟩
    · have : (0 : ℚ) ≤ (n : ℚ) + (m : ℚ) - ((|A - B| : ℤ) : ℚ) := by
        exact_mod_cast (show (0 : ℤ) ≤ (n : ℤ) + (m : ℤ) - |A - B| by
          rcases habs with ⟨h1', _⟩ | ⟨h1', _⟩ <;> omega)
      linarith
    · have : (0 : ℚ) ≤ (n : ℚ) + (m : ℚ) - ((max A B : ℤ) : ℚ) := by
        exact_mod_cast hnonneg1
      have hrel : (n : ℚ) + (m : ℚ) - ((|A - B| : ℤ) : ℚ) +
          ((n : ℚ) + (m : ℚ) - (A : ℚ) - (B : ℚ)) =
          2 * ((n : ℚ) + (m : ℚ) - ((max A B : ℤ) : ℚ)) := by
        rcases habs with ⟨h1', hle⟩ | ⟨h1', hgt⟩
        · rw [h1', max_eq_left hle]; push_cast; ring
        · rw [h1', max_eq_right hgt.le]; push_cast; ring
      linarith
    · have : (0 : ℚ) ≤ ((min A B : ℤ) : ℚ) := by exact_mod_cast hnonneg2
      have hrel : (n : ℚ) + (m : ℚ) - ((|A - B| : ℤ) : ℚ) -
          ((n : ℚ) + (m : ℚ) - (A : ℚ) - (B : ℚ)) = 2 * ((min A B : ℤ) : ℚ) := by
        rcases habs with ⟨h1', hle⟩ | ⟨h1', hgt⟩
        · rw [h1', min_eq_right hle]; push_cast; ring
        · rw [h1', min_eq_left hgt.le]; push_cast; ring
      linarith
    · have hcast : (((n : ℤ) + (m : ℤ) - max A B).toNat : ℚ) =
          (n : ℚ) + (m : ℚ) - ((max A B : ℤ) : ℚ) := by
        exact_mod_cast Int.toNat_of_nonneg hnonneg1
      have hrel : (n : ℚ) + (m : ℚ) - ((|A - B| : ℤ) : ℚ) +
          ((n : ℚ) + (m : ℚ) - (A : ℚ) - (B : ℚ)) =
          2 * ((n : ℚ) + (m : ℚ) - ((max A B : ℤ) : ℚ)) := by
        rcases habs with ⟨h1', hle⟩ | ⟨h1', hgt⟩
        · rw [h1', max_eq_left hle]; push_cast; ring
        · rw [h1', max_eq_right hgt.le]; push_cast; ring
      linarith
    · have hcast : ((min A B).toNat : ℚ) = ((min A B : ℤ) : ℚ) := by
        exact_mod_cast Int.toNat_of_nonneg hnonneg2
      have hrel : (n : ℚ) + (m : ℚ) - ((|A - B| : ℤ) : ℚ) -
          ((n : ℚ) + (m : ℚ) - (A : ℚ) - (B : ℚ)) = 2 * ((min A B : ℤ) : ℚ) := by
        rcases habs with ⟨h1', hle⟩ | ⟨h1', hgt⟩
        · rw [h1', min_eq_right hle]; push_cast; ring
        · rw [h1', min_eq_left hgt.le]; push_cast; ring
      linarith
  exact ⟨h1, h2, h3⟩

/-- Benchmark verification for Figure 1, point
$F = (5, 2) - 4\boldsymbol{\alpha}_1 - 3\boldsymbol{\alpha}_2$ (`\label{Qpt}`, Eq. (19)):
$j^{(1)}(F) = 3, m^{(1)}(F) = 0, j^{(2)}(F) = 3, m^{(2)}(F) = 0, j^{(3)}(F) = 3,
m^{(3)}(F) = 0$. -/
theorem pointF_subalgebra_values :
    sl3SubalgebraJ1 5 2 4 3 = 3 ∧ sl3SubalgebraM1 5 2 4 3 = 0 ∧
    sl3SubalgebraJ2 5 2 4 3 = 3 ∧ sl3SubalgebraM2 5 2 4 3 = 0 ∧
    sl3SubalgebraJ3 5 2 4 3 = 3 ∧ sl3SubalgebraM3 5 2 4 3 = 0 := by
  have hj1 := two_mul_sl3SubalgebraJ1 5 2 4 3
  have hm1 := two_mul_sl3SubalgebraM1 5 2 4 3
  have hj2 := two_mul_sl3SubalgebraJ2 5 2 4 3
  have hm2 := two_mul_sl3SubalgebraM2 5 2 4 3
  have hj3 := two_mul_sl3SubalgebraJ3 5 2 4 3
  have hm3 := two_mul_sl3SubalgebraM3 5 2 4 3
  norm_num at hj1 hm1 hj2 hm2 hj3 hm3
  exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩

/-! ### Appendix A: Lowering-operator shell paths and weight-space multiplicities -/

/-- The three lowering root directions $E^-_{\boldsymbol{\alpha}_1}, E^-_{\boldsymbol{\alpha}_2},
E^-_{\boldsymbol{\alpha}_3}$ in $U_q(\mathfrak{sl}_3)$. -/
inductive LoweringRoot
  | alpha1
  | alpha2
  | alpha3
  deriving DecidableEq, Repr

/-- Root shift $(\Delta A, \Delta B)$ produced by a sequence of lowering powers
$(E^-_{\boldsymbol{\alpha}_i})^l$. -/
def pathRootShift : List (LoweringRoot × ℕ) → ℕ × ℕ
  | [] => (0, 0)
  | (.alpha1, l) :: rest =>
      let p := pathRootShift rest
      (p.1 + l, p.2)
  | (.alpha2, l) :: rest =>
      let p := pathRootShift rest
      (p.1, p.2 + l)
  | (.alpha3, l) :: rest =>
      let p := pathRootShift rest
      (p.1 + l, p.2 + l)

@[simp]
theorem pathRootShift_nil : pathRootShift [] = (0, 0) := by
  simp only [pathRootShift]

@[simp]
theorem pathRootShift_cons_alpha1 (l : ℕ) (rest : List (LoweringRoot × ℕ)) :
    pathRootShift ((.alpha1, l) :: rest) =
      ((pathRootShift rest).1 + l, (pathRootShift rest).2) := by
  simp only [pathRootShift]

@[simp]
theorem pathRootShift_cons_alpha2 (l : ℕ) (rest : List (LoweringRoot × ℕ)) :
    pathRootShift ((.alpha2, l) :: rest) =
      ((pathRootShift rest).1, (pathRootShift rest).2 + l) := by
  simp only [pathRootShift]

@[simp]
theorem pathRootShift_cons_alpha3 (l : ℕ) (rest : List (LoweringRoot × ℕ)) :
    pathRootShift ((.alpha3, l) :: rest) =
      ((pathRootShift rest).1 + l, (pathRootShift rest).2 + l) := by
  simp only [pathRootShift]

/-- Systematic sequence of lowering operators from Appendix A
reaching the $r$-th shell state ($r = 0$ black, $r = 1$ red, $r = 2$ green, ...) at weight
$\boldsymbol{\lambda} - A\boldsymbol{\alpha}_1 - B\boldsymbol{\alpha}_2$. -/
def shellLoweringPath (A B r : ℕ) : List (LoweringRoot × ℕ) :=
  let prefixSteps := [(.alpha1, r), (.alpha2, r)]
  let suffixSteps :=
    if A ≤ B then
      [(.alpha2, B - A), (.alpha3, A - r)]
    else
      [(.alpha1, A - B), (.alpha3, B - r)]
  prefixSteps ++ suffixSteps

/-- For every inner shell $r \le \min(A, B)$, `shellLoweringPath A B r` lowers the highest weight
by the exact root vector $A\boldsymbol{\alpha}_1 + B\boldsymbol{\alpha}_2$. -/
theorem shellLoweringPath_rootShift (A B r : ℕ) (hrA : r ≤ A) (hrB : r ≤ B) :
    pathRootShift (shellLoweringPath A B r) = (A, B) := by
  unfold shellLoweringPath
  split_ifs with hAB
  · simp only [List.cons_append, List.nil_append, pathRootShift_cons_alpha1,
      pathRootShift_cons_alpha2, pathRootShift_cons_alpha3, pathRootShift_nil]
    ext <;> dsimp <;> omega
  · simp only [List.cons_append, List.nil_append, pathRootShift_cons_alpha1,
      pathRootShift_cons_alpha2, pathRootShift_cons_alpha3, pathRootShift_nil]
    ext <;> dsimp <;> omega

/-- Exact multiplicity of the weight $\boldsymbol{\lambda} - A\boldsymbol{\alpha}_1 -
B\boldsymbol{\alpha}_2$ in the irreducible representation $(n, m)$:
$1 + \min(n, m, A, B, n + B - A, m + A - B, n + m - A, n + m - B)$ for valid weights, and $0$
outside the hexagonal weight diagram. -/
def weightMultiplicity (n m : ℕ) (A B : ℤ) : ℕ :=
  if IsValidWeight n m A B then
    1 + (min (min (n : ℤ) m)
      (min (min A B) (min (min ((n : ℤ) + B - A) ((m : ℤ) + A - B))
        (min ((n : ℤ) + m - A) ((n : ℤ) + m - B))))).toNat
  else 0

theorem weightMultiplicity_def (n m : ℕ) (A B : ℤ) :
    weightMultiplicity n m A B =
      if IsValidWeight n m A B then
        1 + (min (min (n : ℤ) m)
          (min (min A B) (min (min ((n : ℤ) + B - A) ((m : ℤ) + A - B))
            (min ((n : ℤ) + m - A) ((n : ℤ) + m - B))))).toNat
      else 0 := by
  rfl

/-- Outside the hexagonal weight diagram, the weight multiplicity vanishes. -/
theorem weightMultiplicity_of_not_valid {n m : ℕ} {A B : ℤ} (h : ¬ IsValidWeight n m A B) :
    weightMultiplicity n m A B = 0 := by
  rw [weightMultiplicity_def, ite_eq_right_iff.mpr fun hv ↦ absurd hv h]

/-- Positivity characterization of `weightMultiplicity`: a weight has positive multiplicity if
and only if it satisfies `IsValidWeight`. -/
theorem weightMultiplicity_pos_iff (n m : ℕ) (A B : ℤ) :
    0 < weightMultiplicity n m A B ↔ IsValidWeight n m A B := by
  rw [weightMultiplicity_def]
  split_ifs with h
  · exact ⟨fun _ ↦ h, fun _ ↦ Nat.add_pos_left Nat.one_pos _⟩
  · exact ⟨fun h0 ↦ absurd h0 (Nat.not_lt_zero 0), fun hv ↦ absurd hv h⟩

/-- **Kostant multiplicity formula** for $\mathfrak{sl}_3$: for every valid weight of $(n, m)$,
`weightMultiplicity n m A B = 1 + min A B - max 0 (A - n) - max 0 (B - m)`. -/
theorem weightMultiplicity_eq_kostant {n m : ℕ} {A B : ℤ} (h : IsValidWeight n m A B) :
    (weightMultiplicity n m A B : ℤ) = 1 + min A B - max 0 (A - n) - max 0 (B - m) := by
  rw [weightMultiplicity_def, ite_eq_left_iff.mpr fun hn ↦ absurd h hn]
  rcases h with ⟨hA, hB, hAB, hBA, hAnm, hBnm⟩
  set M : ℤ := min (min (n : ℤ) m)
    (min (min A B) (min (min ((n : ℤ) + B - A) ((m : ℤ) + A - B))
      (min ((n : ℤ) + m - A) ((n : ℤ) + m - B))))
  have hM0 : 0 ≤ M := by
    dsimp only [M]
    simp only [le_min_iff]
    omega
  rw [Nat.cast_add, Nat.cast_one, Int.toNat_of_nonneg hM0]
  have hEq : M = min A B - max 0 (A - n) - max 0 (B - m) := by
    refine le_antisymm ?_ ?_
    · rcases le_or_gt A (n : ℤ) with hAn | hnA <;> rcases le_or_gt B (m : ℤ) with hBm | hmB
      · rw [max_eq_left (by omega), max_eq_left (by omega), sub_zero, sub_zero]
        exact le_trans (min_le_right _ _) (min_le_left _ _)
      · rw [max_eq_left (by omega), max_eq_right (by omega), sub_zero]
        have hm1 : M ≤ (m : ℤ) := le_trans (min_le_left _ _) (min_le_right _ _)
        have hm2 : M ≤ (m : ℤ) + A - B := le_trans (min_le_right _ _)
          (le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (min_le_right _ _)))
        omega
      · rw [max_eq_right (by omega), max_eq_left (by omega), sub_zero]
        have hn1 : M ≤ (n : ℤ) := le_trans (min_le_left _ _) (min_le_left _ _)
        have hn2 : M ≤ (n : ℤ) + B - A := le_trans (min_le_right _ _)
          (le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (min_le_left _ _)))
        omega
      · rw [max_eq_right (by omega), max_eq_right (by omega)]
        have hk1 : M ≤ (n : ℤ) + m - A := le_trans (min_le_right _ _)
          (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _)))
        have hk2 : M ≤ (n : ℤ) + m - B := le_trans (min_le_right _ _)
          (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _)))
        omega
    · dsimp only [M]
      simp only [le_min_iff]
      omega
  omega

private lemma isValidWeight_sub_iff {n m r : ℕ} {A B : ℤ} (hr : r ≤ min n m) :
    IsValidWeight (n - r) (m - r) (A - r) (B - r) ↔
      IsValidWeight n m A B ∧
        (r : ℤ) ≤ min (min (n : ℤ) m)
          (min (min A B) (min (min ((n : ℤ) + B - A) ((m : ℤ) + A - B))
            (min ((n : ℤ) + m - A) ((n : ℤ) + m - B)))) := by
  have hrn : r ≤ n := le_trans hr (min_le_left n m)
  have hrm : r ≤ m := le_trans hr (min_le_right n m)
  simp only [IsValidWeight, Nat.cast_sub hrn, Nat.cast_sub hrm, le_min_iff]
  omega

/-- **Shell-decomposition multiplicity formula**: `weightMultiplicity n m A B` equals the
number of concentric hexagonal shells $r \in \{0, \dots, \min(n, m)\}$ containing the weight
$(A - r, B - r)$ in $(n - r, m - r)$. -/
theorem weightMultiplicity_eq_sum_shells (n m : ℕ) (A B : ℤ) :
    weightMultiplicity n m A B =
      ∑ r ∈ Finset.range (min n m + 1),
        if IsValidWeight (n - r) (m - r) ((A : ℤ) - r) ((B : ℤ) - r) then 1 else 0 := by
  set M : ℤ := min (min (n : ℤ) m)
    (min (min A B) (min (min ((n : ℤ) + B - A) ((m : ℤ) + A - B))
      (min ((n : ℤ) + m - A) ((n : ℤ) + m - B))))
  by_cases h : IsValidWeight n m A B
  · have hM0 : 0 ≤ M := by
      rcases h with ⟨hA, hB, hAB, hBA, hAnm, hBnm⟩
      dsimp only [M]
      simp only [le_min_iff]
      omega
    have hMle : M ≤ min (n : ℤ) m := min_le_left _ _
    set k : ℕ := M.toNat
    have hk_cast : (k : ℤ) = M := Int.toNat_of_nonneg hM0
    have hk_le : k ≤ min n m := by
      have hkn : (k : ℤ) ≤ n := hk_cast ▸ le_trans hMle (min_le_left _ _)
      have hkm : (k : ℤ) ≤ m := hk_cast ▸ le_trans hMle (min_le_right _ _)
      exact le_min (Int.ofNat_le.mp hkn) (Int.ofNat_le.mp hkm)
    have hsum : (∑ r ∈ Finset.range (min n m + 1),
        if IsValidWeight (n - r) (m - r) ((A : ℤ) - r) ((B : ℤ) - r) then 1 else 0) =
        ∑ r ∈ Finset.range (min n m + 1), if r < k + 1 then 1 else 0 := by
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      have hrm : r ≤ min n m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      have hiff := isValidWeight_sub_iff (A := A) (B := B) hrm
      change (if IsValidWeight (n - r) (m - r) (A - r) (B - r) then 1 else 0) =
        if r < k + 1 then 1 else 0
      have hiff_lt : IsValidWeight (n - r) (m - r) (A - r) (B - r) ↔ r < k + 1 := by
        refine hiff.trans ⟨?_, ?_⟩
        · intro ⟨_, hrM⟩
          change (r : ℤ) ≤ M at hrM
          have hrk : r ≤ k := Int.ofNat_le.mp (hk_cast.symm ▸ hrM)
          omega
        · intro hrk
          refine ⟨h, ?_⟩
          change (r : ℤ) ≤ M
          rw [← hk_cast]
          exact Int.ofNat_le.mpr (by omega)
      exact if_congr hiff_lt rfl rfl
    rw [hsum, show min n m + 1 = (k + 1) + (min n m - k) by omega, Finset.sum_range_add]
    have h1 : (∑ r ∈ Finset.range (k + 1), if r < k + 1 then 1 else 0) = k + 1 := by
      have hconst : ∀ r ∈ Finset.range (k + 1), (if r < k + 1 then 1 else 0) = 1 :=
        fun r hr ↦ ite_eq_left_iff.mpr fun hn ↦ absurd (Finset.mem_range.mp hr) hn
      rw [Finset.sum_congr rfl hconst]
      simp
    have h2 : (∑ r ∈ Finset.range (min n m - k), if k + 1 + r < k + 1 then 1 else 0) = 0 := by
      refine Finset.sum_eq_zero fun r _ ↦ ?_
      exact ite_eq_right_iff.mpr fun hlt ↦ by omega
    rw [h1, h2, add_zero, weightMultiplicity_def, ite_eq_left_iff.mpr fun hn ↦ absurd h hn]
    omega
  · rw [weightMultiplicity_of_not_valid h]
    symm
    refine Finset.sum_eq_zero fun r hr ↦ ?_
    have hrm : r ≤ min n m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    have hnot : ¬ IsValidWeight (n - r) (m - r) ((A : ℤ) - r) ((B : ℤ) - r) := by
      intro hv
      exact h ((isValidWeight_sub_iff (A := A) (B := B) hrm).mp hv).1
    exact ite_eq_right_iff.mpr fun hv ↦ absurd hv hnot

/-- Symmetric representations $(n, 0)$ have weight multiplicity $1$ at every valid weight
(triangular weight diagram, Section 3). -/
theorem weightMultiplicity_symm_zero {n : ℕ} {A B : ℤ} (h : IsValidWeight n 0 A B) :
    weightMultiplicity n 0 A B = 1 := by
  rw [weightMultiplicity_def, ite_eq_left_iff.mpr fun hn ↦ absurd h hn]
  have hMle : min (min (n : ℤ) (0 : ℕ))
      (min (min A B) (min (min ((n : ℤ) + B - A) (((0 : ℕ) : ℤ) + A - B))
        (min ((n : ℤ) + (0 : ℕ) - A) ((n : ℤ) + (0 : ℕ) - B)))) ≤ 0 :=
    le_trans (min_le_left _ _) (min_le_right _ _)
  have h0M : 0 ≤ min (min (n : ℤ) (0 : ℕ))
      (min (min A B) (min (min ((n : ℤ) + B - A) (((0 : ℕ) : ℤ) + A - B))
        (min ((n : ℤ) + (0 : ℕ) - A) ((n : ℤ) + (0 : ℕ) - B)))) := by
    rcases h with ⟨hA, hB, hAB, hBA, hAnm, hBnm⟩
    simp only [le_min_iff]
    omega
  have hM0 : min (min (n : ℤ) (0 : ℕ))
      (min (min A B) (min (min ((n : ℤ) + B - A) (((0 : ℕ) : ℤ) + A - B))
        (min ((n : ℤ) + (0 : ℕ) - A) ((n : ℤ) + (0 : ℕ) - B)))) = 0 :=
    le_antisymm hMle h0M
  rw [hM0]
  rfl

/-- **Triangular inner-shell multiplicity theorem** (Section 3, line 263):
from the $\min(m, n)$-th inner shell inward, every weight in $(n, m)$ has constant multiplicity
$\min(m, n) + 1$ (e.g., multiplicity $3$ for $(5, 2)$ from the 2nd shell inward). -/
theorem weightMultiplicity_inner_shell {n m : ℕ} {A B : ℤ}
    (hA : (min n m : ℤ) ≤ A) (hB : (min n m : ℤ) ≤ B)
    (hAB : (min n m : ℤ) ≤ (n : ℤ) + B - A) (hBA : (min n m : ℤ) ≤ (m : ℤ) + A - B)
    (hAnm : (min n m : ℤ) ≤ (n : ℤ) + m - A) (hBnm : (min n m : ℤ) ≤ (n : ℤ) + m - B) :
    weightMultiplicity n m A B = min n m + 1 := by
  have hmin0 : (0 : ℤ) ≤ min (n : ℤ) m := le_min (Int.natCast_nonneg n) (Int.natCast_nonneg m)
  have hv : IsValidWeight n m A B := by
    simp only [IsValidWeight]
    omega
  rw [weightMultiplicity_def, ite_eq_left_iff.mpr fun hn ↦ absurd hv hn]
  set M : ℤ := min (min (n : ℤ) m)
    (min (min A B) (min (min ((n : ℤ) + B - A) ((m : ℤ) + A - B))
      (min ((n : ℤ) + m - A) ((n : ℤ) + m - B))))
  have hMeq : M = min (n : ℤ) m := by
    refine le_antisymm (min_le_left _ _) ?_
    dsimp only [M]
    simp only [le_min_iff]
    omega
  rw [hMeq]
  omega

/-- Weight multiplicities are invariant under conjugation $(n, m, A, B) \leftrightarrow
(m, n, B, A)$. -/
theorem weightMultiplicity_conjugate (n m : ℕ) (A B : ℤ) :
    weightMultiplicity m n B A = weightMultiplicity n m A B := by
  have hiff : IsValidWeight m n B A ↔ IsValidWeight n m A B := by
    simp only [IsValidWeight]
    omega
  by_cases h : IsValidWeight n m A B
  · have h' : IsValidWeight m n B A := hiff.mpr h
    have h1 := weightMultiplicity_eq_kostant h'
    have h2 := weightMultiplicity_eq_kostant h
    have heq : (weightMultiplicity m n B A : ℤ) = (weightMultiplicity n m A B : ℤ) := by
      rw [h1, h2, min_comm B A, sub_right_comm]
    exact Int.ofNat.inj heq
  · have h' : ¬ IsValidWeight m n B A := fun hv ↦ h (hiff.mp hv)
    rw [weightMultiplicity_of_not_valid h', weightMultiplicity_of_not_valid h]

private lemma sum_range_ite_le (L K : ℕ) :
    (∑ a ∈ Finset.range L, if K ≤ a then 1 else 0) = L - K := by
  rcases le_or_gt K L with hKL | hLK
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hKL
    rw [Finset.sum_range_add]
    have h1 : (∑ x ∈ Finset.range K, if K ≤ x then 1 else 0) = 0 := by
      refine Finset.sum_eq_zero fun x hx ↦ ?_
      have hx' : x < K := Finset.mem_range.mp hx
      exact ite_eq_right_iff.mpr fun hle ↦ absurd hle (not_le.mpr hx')
    have h2 : (∑ x ∈ Finset.range d, if K ≤ K + x then 1 else 0) = d := by
      have hconst : ∀ x ∈ Finset.range d, (if K ≤ K + x then 1 else 0) = 1 :=
        fun x _ ↦ ite_eq_left_iff.mpr fun hnot ↦ absurd (Nat.le_add_right K x) hnot
      rw [Finset.sum_congr rfl hconst]
      simp
    rw [h1, h2, zero_add, Nat.add_sub_cancel_left]
  · rw [Nat.sub_eq_zero_of_le hLK.le]
    refine Finset.sum_eq_zero fun x hx ↦ ?_
    have hx' : x < L := Finset.mem_range.mp hx
    exact ite_eq_right_iff.mpr fun hle ↦ by omega

private lemma two_mul_sum_range_sub (M : ℕ) :
    2 * ∑ b ∈ Finset.range (M + 1), (M - b) = M * (M + 1) := by
  induction M with
  | zero => simp
  | succ M ih =>
      rw [Finset.sum_range_succ']
      simp only [Nat.succ_sub_succ_eq_sub, Nat.sub_zero]
      linarith

private lemma sum_range_sub_add (N M : ℕ) :
    ∑ b ∈ Finset.range (N + M + 1), (M - b) = ∑ b ∈ Finset.range (M + 1), (M - b) := by
  rw [show N + M + 1 = (M + 1) + N by omega, Finset.sum_range_add]
  have hzero : ∑ b ∈ Finset.range N, (M - (M + 1 + b)) = 0 :=
    Finset.sum_eq_zero fun b _ ↦ by omega
  rw [hzero, add_zero]

private def hexCard (N M : ℕ) : ℕ :=
  ∑ a ∈ Finset.range (N + M + 1), ∑ b ∈ Finset.range (N + M + 1),
    if IsValidWeight N M (a : ℤ) (b : ℤ) then 1 else 0

private lemma two_mul_hexCard_add (N M : ℕ) :
    2 * hexCard N M + N * (N + 1) + M * (M + 1) = 2 * (N + M + 1) ^ 2 := by
  have hpt : ∀ a ∈ Finset.range (N + M + 1), ∀ b ∈ Finset.range (N + M + 1),
      (if IsValidWeight N M (a : ℤ) (b : ℤ) then 1 else 0) +
        (if N + b + 1 ≤ a then 1 else 0) +
        (if M + a + 1 ≤ b then 1 else 0) = 1 := by
    intro a ha b hb
    have ha' : a < N + M + 1 := Finset.mem_range.mp ha
    have hb' : b < N + M + 1 := Finset.mem_range.mp hb
    by_cases hv : IsValidWeight N M (a : ℤ) (b : ℤ)
    · have hv' : 0 ≤ (a : ℤ) ∧ 0 ≤ (b : ℤ) ∧ (a : ℤ) ≤ (N : ℤ) + b ∧
          (b : ℤ) ≤ (M : ℤ) + a ∧ (a : ℤ) ≤ (N : ℤ) + M ∧ (b : ℤ) ≤ (N : ℤ) + M := hv
      rw [ite_eq_left_iff.mpr fun hn ↦ absurd hv hn]
      rw [ite_eq_right_iff.mpr fun hle ↦ by omega]
      rw [ite_eq_right_iff.mpr fun hle ↦ by omega]
    · have hv' : ¬ (0 ≤ (a : ℤ) ∧ 0 ≤ (b : ℤ) ∧ (a : ℤ) ≤ (N : ℤ) + b ∧
          (b : ℤ) ≤ (M : ℤ) + a ∧ (a : ℤ) ≤ (N : ℤ) + M ∧ (b : ℤ) ≤ (N : ℤ) + M) := hv
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hv]
      split_ifs <;> omega
  have hsum_pt :
      (∑ a ∈ Finset.range (N + M + 1), ∑ b ∈ Finset.range (N + M + 1),
        ((if IsValidWeight N M (a : ℤ) (b : ℤ) then 1 else 0) +
          (if N + b + 1 ≤ a then 1 else 0) +
          (if M + a + 1 ≤ b then 1 else 0))) = (N + M + 1) ^ 2 := by
    have h1 :
        (∑ a ∈ Finset.range (N + M + 1), ∑ b ∈ Finset.range (N + M + 1),
          ((if IsValidWeight N M (a : ℤ) (b : ℤ) then 1 else 0) +
            (if N + b + 1 ≤ a then 1 else 0) +
            (if M + a + 1 ≤ b then 1 else 0))) =
          ∑ _a ∈ Finset.range (N + M + 1), ∑ _b ∈ Finset.range (N + M + 1), 1 :=
      Finset.sum_congr rfl fun a ha ↦ Finset.sum_congr rfl fun b hb ↦ hpt a ha b hb
    rw [h1]
    simp [Finset.sum_const, Finset.card_range, pow_two]
  have hsplit :
      (∑ a ∈ Finset.range (N + M + 1), ∑ b ∈ Finset.range (N + M + 1),
        ((if IsValidWeight N M (a : ℤ) (b : ℤ) then 1 else 0) +
          (if N + b + 1 ≤ a then 1 else 0) +
          (if M + a + 1 ≤ b then 1 else 0))) =
        hexCard N M +
          (∑ a ∈ Finset.range (N + M + 1), ∑ b ∈ Finset.range (N + M + 1),
            if N + b + 1 ≤ a then 1 else 0) +
          (∑ a ∈ Finset.range (N + M + 1), ∑ b ∈ Finset.range (N + M + 1),
            if M + a + 1 ≤ b then 1 else 0) := by
    simp only [hexCard, Finset.sum_add_distrib]
  have hS1 :
      2 * (∑ a ∈ Finset.range (N + M + 1), ∑ b ∈ Finset.range (N + M + 1),
        if N + b + 1 ≤ a then 1 else 0) = M * (M + 1) := by
    rw [Finset.sum_comm]
    have hinner :
        (∑ b ∈ Finset.range (N + M + 1), ∑ a ∈ Finset.range (N + M + 1),
          if N + b + 1 ≤ a then 1 else 0) =
          ∑ b ∈ Finset.range (N + M + 1), (M - b) := by
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [sum_range_ite_le]
      omega
    rw [hinner, sum_range_sub_add N M, two_mul_sum_range_sub M]
  have hS2 :
      2 * (∑ a ∈ Finset.range (N + M + 1), ∑ b ∈ Finset.range (N + M + 1),
        if M + a + 1 ≤ b then 1 else 0) = N * (N + 1) := by
    have hinner :
        (∑ a ∈ Finset.range (N + M + 1), ∑ b ∈ Finset.range (N + M + 1),
          if M + a + 1 ≤ b then 1 else 0) =
          ∑ a ∈ Finset.range (N + M + 1), (N - a) := by
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [sum_range_ite_le]
      omega
    rw [hinner, Nat.add_comm N M, sum_range_sub_add M N, two_mul_sum_range_sub N]
  linarith

private lemma sum_range_shift_eq (r K L : ℕ) (hKL : r + K ≤ L) (g : ℕ → ℕ)
    (hlo : ∀ x < r, g x = 0) (hhi : ∀ x, r + K ≤ x → g x = 0) :
    ∑ x ∈ Finset.range L, g x = ∑ y ∈ Finset.range K, g (r + y) := by
  have hL : L = r + (K + (L - (r + K))) := by omega
  rw [hL, Finset.sum_range_add, Finset.sum_range_add]
  have hz1 : ∑ x ∈ Finset.range r, g x = 0 :=
    Finset.sum_eq_zero fun x hx ↦ hlo x (Finset.mem_range.mp hx)
  have hz2 : ∑ x ∈ Finset.range (L - (r + K)), g (r + (K + x)) = 0 :=
    Finset.sum_eq_zero fun x _ ↦ hhi (r + (K + x)) (by omega)
  rw [hz1, hz2, zero_add, add_zero]

private lemma two_mul_sum_hexCard :
    ∀ k n m : ℕ, min n m = k →
      ∑ r ∈ Finset.range (k + 1), 2 * hexCard (n - r) (m - r) =
        (n + 1) * (m + 1) * (n + m + 2) := by
  intro k
  induction k with
  | zero =>
      intro n m hmin
      rw [zero_add, Finset.range_one, Finset.sum_singleton]
      simp only [Nat.sub_zero]
      have hhex := two_mul_hexCard_add n m
      rcases (show n = 0 ∨ m = 0 by omega) with rfl | rfl
      · have hpoly : (0 + 1) * (m + 1) * (0 + m + 2) + (0 * (0 + 1) + m * (m + 1)) =
            2 * (0 + m + 1) ^ 2 := by ring
        linarith
      · have hpoly : (n + 1) * (0 + 1) * (n + 0 + 2) + (n * (n + 1) + 0 * (0 + 1)) =
            2 * (n + 0 + 1) ^ 2 := by ring
        linarith
  | succ k ih =>
      intro n m hmin
      obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := Nat.exists_eq_succ_of_ne_zero (by omega)
      obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := Nat.exists_eq_succ_of_ne_zero (by omega)
      have hmin' : min n' m' = k := by omega
      rw [Finset.sum_range_succ']
      simp only [Nat.succ_sub_succ_eq_sub, Nat.sub_zero]
      have hih := ih n' m' hmin'
      have hhex := two_mul_hexCard_add (n' + 1) (m' + 1)
      have hpoly : (n' + 1) * (m' + 1) * (n' + m' + 2) +
          2 * (n' + 1 + (m' + 1) + 1) ^ 2 =
          (n' + 1 + 1) * (m' + 1 + 1) * (n' + 1 + (m' + 1) + 2) +
          ((n' + 1) * (n' + 1 + 1) + (m' + 1) * (m' + 1 + 1)) := by ring
      linarith

/-- **Weyl dimension formula via weight multiplicities**: summing `weightMultiplicity n m A B`
over all lattice coordinates $0 \le A, B \le n + m$ yields $\frac{(n+1)(m+1)(n+m+2)}{2}$. -/
theorem two_mul_sum_weightMultiplicity (n m : ℕ) :
    2 * ∑ A ∈ Finset.range (n + m + 1), ∑ B ∈ Finset.range (n + m + 1),
      weightMultiplicity n m (A : ℤ) (B : ℤ) =
    (n + 1) * (m + 1) * (n + m + 2) := by
  have hshells :
      (∑ A ∈ Finset.range (n + m + 1), ∑ B ∈ Finset.range (n + m + 1),
        weightMultiplicity n m (A : ℤ) (B : ℤ)) =
        ∑ r ∈ Finset.range (min n m + 1), hexCard (n - r) (m - r) := by
    have h1 :
        (∑ A ∈ Finset.range (n + m + 1), ∑ B ∈ Finset.range (n + m + 1),
          weightMultiplicity n m (A : ℤ) (B : ℤ)) =
          ∑ A ∈ Finset.range (n + m + 1), ∑ B ∈ Finset.range (n + m + 1),
            ∑ r ∈ Finset.range (min n m + 1),
              if IsValidWeight (n - r) (m - r) ((A : ℤ) - r) ((B : ℤ) - r) then 1 else 0 := by
      refine Finset.sum_congr rfl fun A _ ↦ Finset.sum_congr rfl fun B _ ↦ ?_
      exact weightMultiplicity_eq_sum_shells n m (A : ℤ) (B : ℤ)
    rw [h1]
    have hswap1 :
        (∑ A ∈ Finset.range (n + m + 1), ∑ B ∈ Finset.range (n + m + 1),
          ∑ r ∈ Finset.range (min n m + 1),
            if IsValidWeight (n - r) (m - r) ((A : ℤ) - r) ((B : ℤ) - r) then 1 else 0) =
          ∑ A ∈ Finset.range (n + m + 1), ∑ r ∈ Finset.range (min n m + 1),
            ∑ B ∈ Finset.range (n + m + 1),
              if IsValidWeight (n - r) (m - r) ((A : ℤ) - r) ((B : ℤ) - r) then 1 else 0 :=
      Finset.sum_congr rfl fun A _ ↦ Finset.sum_comm
    rw [hswap1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hrm : r ≤ min n m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    have hKL : r + ((n - r) + (m - r) + 1) ≤ n + m + 1 := by omega
    rw [sum_range_shift_eq r ((n - r) + (m - r) + 1) (n + m + 1) hKL _
      (fun A hAlo ↦ Finset.sum_eq_zero fun B _ ↦
        ite_eq_right_iff.mpr fun hv ↦ by simp only [IsValidWeight] at hv; omega)
      (fun A hAhi ↦ Finset.sum_eq_zero fun B _ ↦
        ite_eq_right_iff.mpr fun hv ↦ by simp only [IsValidWeight] at hv; omega)]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [sum_range_shift_eq r ((n - r) + (m - r) + 1) (n + m + 1) hKL _
      (fun B hBlo ↦ ite_eq_right_iff.mpr fun hv ↦ by simp only [IsValidWeight] at hv; omega)
      (fun B hBhi ↦ ite_eq_right_iff.mpr fun hv ↦ by simp only [IsValidWeight] at hv; omega)]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    have ha_eq : ((r + a : ℕ) : ℤ) - (r : ℤ) = (a : ℤ) := by push_cast; ring
    have hb_eq : ((r + b : ℕ) : ℤ) - (r : ℤ) = (b : ℤ) := by push_cast; ring
    rw [ha_eq, hb_eq]
  rw [hshells, two_mul, ← Finset.sum_add_distrib]
  have hmul :
      (∑ r ∈ Finset.range (min n m + 1),
        (hexCard (n - r) (m - r) + hexCard (n - r) (m - r))) =
        ∑ r ∈ Finset.range (min n m + 1), 2 * hexCard (n - r) (m - r) :=
    Finset.sum_congr rfl fun r _ ↦ (two_mul _).symm
  rw [hmul]
  exact two_mul_sum_hexCard (min n m) n m rfl

/-- Benchmark check on Figure 1 (`(5, 2)`): point $F = (5, 2) - 4\boldsymbol{\alpha}_1 -
3\boldsymbol{\alpha}_2$ is valid and has multiplicity $3$ (black, red, green states). -/
theorem pointF_multiplicity :
    IsValidWeight 5 2 4 3 ∧ weightMultiplicity 5 2 4 3 = 3 := by
  refine ⟨?_, ?_⟩
  · rw [IsValidWeight_iff]; decide
  · rw [weightMultiplicity_def]; decide

/-- Figure 1 (`(5, 2)`) weight-multiplicity and dimension checks: $P = (1, 1)$ has multiplicity
$2$, $Q = (2, 2)$ has multiplicity $3$, $(6, 6)$ has multiplicity $2$, $L = (7, 7)$ has
multiplicity $1$, off-diagram weights $(8, 8)$ in $(5, 2)$ and $(5, 5)$ in $(0, 0)$ have
multiplicity $0$, and the total representation dimension is $81$. -/
theorem fig52_weightMultiplicity_checks :
    weightMultiplicity 5 2 1 1 = 2 ∧
    weightMultiplicity 5 2 2 2 = 3 ∧
    weightMultiplicity 5 2 6 6 = 2 ∧
    weightMultiplicity 5 2 7 7 = 1 ∧
    weightMultiplicity 5 2 8 8 = 0 ∧
    weightMultiplicity 0 0 5 5 = 0 ∧
    (∑ A ∈ Finset.range 8, ∑ B ∈ Finset.range 8,
      weightMultiplicity 5 2 (A : ℤ) (B : ℤ)) = 81 := by
  refine ⟨by rw [weightMultiplicity_def]; decide,
    by rw [weightMultiplicity_def]; decide,
    by rw [weightMultiplicity_def]; decide,
    by rw [weightMultiplicity_def]; decide,
    by rw [weightMultiplicity_def]; decide,
    by rw [weightMultiplicity_def]; decide, ?_⟩
  have hsum := two_mul_sum_weightMultiplicity 5 2
  norm_num at hsum
  omega

/-! ### Conjugation symmetry (`\label{subsec3}`, Eq. (35)) -/

/-- Conjugation involution on $\mathfrak{sl}_3$ weights exchanging $\boldsymbol{\mu}_1
\leftrightarrow \boldsymbol{\mu}_2$ and $\boldsymbol{\alpha}_1 \leftrightarrow
\boldsymbol{\alpha}_2$. -/
def conjugateWeight (w : Sl3Weight) : Sl3Weight :=
  (w.2, w.1)

@[simp]
theorem conjugateWeight_mu1 : conjugateWeight fundWeight1 = fundWeight2 := by
  simp only [conjugateWeight, fundWeight1, fundWeight2]

@[simp]
theorem conjugateWeight_mu2 : conjugateWeight fundWeight2 = fundWeight1 := by
  simp only [conjugateWeight, fundWeight1, fundWeight2]

@[simp]
theorem conjugateWeight_alpha1 : conjugateWeight simpleRoot1 = simpleRoot2 := by
  simp only [conjugateWeight, simpleRoot1, simpleRoot2]

@[simp]
theorem conjugateWeight_alpha2 : conjugateWeight simpleRoot2 = simpleRoot1 := by
  simp only [conjugateWeight, simpleRoot1, simpleRoot2]

@[simp]
theorem conjugateWeight_highestWeight (n m : ℕ) :
    conjugateWeight (highestWeight n m) = highestWeight m n := by
  simp only [conjugateWeight, highestWeight]

@[simp]
theorem conjugateWeight_weightVec (n m : ℕ) (A B : ℤ) :
    conjugateWeight (weightVec n m A B) = weightVec m n B A := by
  simp only [conjugateWeight, weightVec]
  ext <;> dsimp <;> ring

/-- Conjugation exchanges $j^{(1)}$ and $j^{(2)}$ while preserving $j^{(3)}$. -/
theorem sl3SubalgebraJ_conjugate (n m : ℕ) (A B : ℤ) :
    sl3SubalgebraJ1 m n B A = sl3SubalgebraJ2 n m A B ∧
    sl3SubalgebraJ2 m n B A = sl3SubalgebraJ1 n m A B ∧
    sl3SubalgebraJ3 m n B A = sl3SubalgebraJ3 n m A B := by
  refine ⟨?_, ?_, ?_⟩
  · have h1 := two_mul_sl3SubalgebraJ1 m n B A
    have h2 := two_mul_sl3SubalgebraJ2 n m A B
    linarith
  · have h1 := two_mul_sl3SubalgebraJ2 m n B A
    have h2 := two_mul_sl3SubalgebraJ1 n m A B
    linarith
  · have h1 := two_mul_sl3SubalgebraJ3 m n B A
    have h2 := two_mul_sl3SubalgebraJ3 n m A B
    have habs : ((|B - A| : ℤ) : ℚ) = ((|A - B| : ℤ) : ℚ) := by
      exact_mod_cast abs_sub_comm B A
    linarith

/-- Conjugation exchanges $m^{(1)}$ and $m^{(2)}$ while preserving $m^{(3)}$. -/
theorem sl3SubalgebraM_conjugate (n m : ℕ) (A B : ℤ) :
    sl3SubalgebraM1 m n B A = sl3SubalgebraM2 n m A B ∧
    sl3SubalgebraM2 m n B A = sl3SubalgebraM1 n m A B ∧
    sl3SubalgebraM3 m n B A = sl3SubalgebraM3 n m A B := by
  refine ⟨?_, ?_, ?_⟩
  · have h1 := two_mul_sl3SubalgebraM1 m n B A
    have h2 := two_mul_sl3SubalgebraM2 n m A B
    linarith
  · have h1 := two_mul_sl3SubalgebraM2 m n B A
    have h2 := two_mul_sl3SubalgebraM1 n m A B
    linarith
  · have h1 := two_mul_sl3SubalgebraM3 m n B A
    have h2 := two_mul_sl3SubalgebraM3 n m A B
    linarith

end Papers.arxiv_2304_01738
