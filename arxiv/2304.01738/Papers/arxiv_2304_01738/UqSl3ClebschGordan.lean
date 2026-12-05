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

public import Mathlib.Analysis.RCLike.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import PaperLib.RepresentationTheory.ClassicalGroups.WeylCharacter.ExceptionalG2
public import Papers.arxiv_2304_01738.Sl3WeightDiagram
public import Papers.arxiv_2304_01738.UqSl2ClebschGordan

import Mathlib.Tactic.Ext
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify
import TauCeti.QuantumGroups.QuantumInteger.Factorial

/-!
# Algebraic Expressions for $U_q(\mathfrak{sl}_3)$ Quantum Clebsch--Gordan Coefficients

This module formalizes Subsection 3.1 and Eq. of Ayaz Ahmed,
P. Ramadevi, and Shoaib Akhtar, *Quantum $3j$-symbols for $U_q(\mathfrak{sl}_3)$*
(`arXiv:2304.01738`), covering dimension conservation, highest-weight q-CG symbols, subalgebra
and coproduct lowering factors, and closed-form black-dotted and $\boldsymbol{\alpha}_3$-lowered
$U_q(\mathfrak{sl}_3)$ q-CG symbols. (Inner-shell Gram--Schmidt orthonormalization and conjugation
symmetry reside in `UqSl3OrthonormalSymmetry`.)

## Main declarations

- `Papers.arxiv_2304_01738.sl3IrrepDim`,
  `Papers.arxiv_2304_01738.sl3IrrepDim_eq_weylDimension`,
  `Papers.arxiv_2304_01738.sum_weightMultiplicity_eq_sl3IrrepDim`,
  `Papers.arxiv_2304_01738.sl3SymmTensor_dim_sum`: Weyl dimension formula, weight-multiplicity
  dimension sum, and dimension conservation for $(n_1, 0) \otimes (n_2, 0) =
  \bigoplus_{s=0}^{\min(n_1, n_2)} (n_1 + n_2 - 2s, s)$ (`\label{tensor}`, Eq. (1)).
- `Papers.arxiv_2304_01738.uqSl3HighestWeightQCG`,
  `Papers.arxiv_2304_01738.uqSl3HighestWeightQCG_eq_single_term`: highest-weight
  $U_q(\mathfrak{sl}_3)$ q-CG coefficients via $U_q(\mathfrak{sl}_2)$ $3j$-symbols
  (`\label{htstate}`, Eqs. (24)--(25)).
- `Papers.arxiv_2304_01738.sl3CoupledLoweringFactor`,
  `Papers.arxiv_2304_01738.sl3CoproductLoweringFactor`,
  `Papers.arxiv_2304_01738.qBinomial_coproduct_expansion`: coupled ladder lowering factors
  $H_{\boldsymbol{\alpha}_i, l}(\boldsymbol{\Omega})$ (`\label{coup}`, Eqs. (26)--(27)) and
  coproduct lowering factors $F^{(x, y)}_{\boldsymbol{\alpha}_i, l}(\boldsymbol{\omega}_1,
  \boldsymbol{\omega}_2)$ (`\label{uncoup}`, Eqs. (28)--(29)).
- `Papers.arxiv_2304_01738.uqSl3BlackQCG`, `Papers.arxiv_2304_01738.uqSl3Alpha3QCG`,
  `Papers.arxiv_2304_01738.uqSl3BlackQCG_weight_conservation`,
  `Papers.arxiv_2304_01738.uqSl3BlackQCG_l1_zero_l2_zero`,
  `Papers.arxiv_2304_01738.uqSl3BlackQCG_fund_symm_l1_one`: closed-form algebraic
  $U_q(\mathfrak{sl}_3)$ q-CG coefficients for outer-shell (black-dotted) and
  $\boldsymbol{\alpha}_3$-lowered states (`\label{listate}`,
  Eqs. (30)--(33)).

## Source correspondence

- `main.tex`:
  - Eq. (1): `sl3IrrepDim`, `sl3IrrepDim_eq_weylDimension`,
    `Papers.arxiv_2304_01738.sum_weightMultiplicity_eq_sl3IrrepDim`, `sl3SymmTensor_dim_sum`
  - Eqs. (24)--(25): `uqSl3HighestWeightQCG` (with top-right
    spin corrected from $\frac{n_1 + n_2}{2}$ to $\frac{n_1 + n_2}{2} - s$,
    `2j = n1 + n2 - 2 * s`; see `Papers/arxiv_2304_01738/README.md` (`## Formalization Notes`)
    and `Papers/arxiv_2304_01738/ExamplesAndErrata.lean`)
  - Eqs. (26)--(29): `sl3CoupledLoweringFactor`,
    `sl3CoproductLoweringFactor`
  - Eqs. (30)--(33): `uqSl3BlackQCG`,
    `uqSl3Alpha3QCG`
-/

public section

namespace Papers.arxiv_2304_01738

open Finset

/-! ### Symmetric representation tensor-product decomposition -/

/-- Weyl dimension $\dim(n, m) = \frac{(n + 1)(m + 1)(n + m + 2)}{2}$ of the irreducible
$\mathfrak{sl}_3$ representation with highest weight
$n \boldsymbol{\mu}_1 + m \boldsymbol{\mu}_2$. -/
@[expose] def sl3IrrepDim (n m : ℕ) : ℕ :=
  (n + 1) * (m + 1) * (n + m + 2) / 2

private lemma two_mul_sl3IrrepDim (n m : ℕ) :
    2 * sl3IrrepDim n m = (n + 1) * (m + 1) * (n + m + 2) := by
  unfold sl3IrrepDim
  have hev : 2 ∣ (n + 1) * (m + 1) * (n + m + 2) := by
    rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · rcases Nat.even_or_odd m with ⟨j, rfl⟩ | ⟨j, rfl⟩
      · refine ⟨(k + k + 1) * (j + j + 1) * (k + j + 1), ?_⟩
        ring
      · refine ⟨(k + k + 1) * (j + 1) * (k + k + 2 * j + 3), ?_⟩
        ring
    · refine ⟨(k + 1) * (m + 1) * (2 * k + m + 3), ?_⟩
      ring
  exact Nat.mul_div_cancel' hev

/-- Equivalence between `sl3IrrepDim n m` and the canonical Weyl dimension formula
`TauCeti.weylDimension` evaluated on the $\mathfrak{sl}_3$ dominant weight
`TauCeti.sl3Weight (n + m) m _`. -/
theorem sl3IrrepDim_eq_weylDimension (n m : ℕ) :
    sl3IrrepDim n m =
      TauCeti.weylDimension (TauCeti.sl3Weight (n + m) m (Nat.le_add_left m n)) := by
  have h1 := two_mul_sl3IrrepDim n m
  have h2 := TauCeti.two_mul_weylDimension_sl3Weight (n + m) m (Nat.le_add_left m n)
  rw [Nat.add_sub_cancel] at h2
  omega

/-- Sum of `weightMultiplicity n m A B` over all lattice shifts $0 \le A, B \le n + m$
equals `sl3IrrepDim n m` (and hence `TauCeti.weylDimension`). -/
theorem sum_weightMultiplicity_eq_sl3IrrepDim (n m : ℕ) :
    ∑ A ∈ Finset.range (n + m + 1), ∑ B ∈ Finset.range (n + m + 1),
      weightMultiplicity n m (A : ℤ) (B : ℤ) = sl3IrrepDim n m := by
  have h1 := two_mul_sum_weightMultiplicity n m
  have h2 := two_mul_sl3IrrepDim n m
  omega

private lemma four_mul_sum_symm_channels (N m : ℕ) (hm : 2 * m ≤ N) :
    4 * ∑ s ∈ Finset.Icc 0 m, sl3IrrepDim (N - 2 * s) s =
      (m + 1) * (m + 2) * ((N + 1) * (N + 2) - m * (2 * N + 3 - m)) := by
  induction m with
  | zero =>
    rw [Finset.Icc_self, Finset.sum_singleton, Nat.mul_zero, Nat.sub_zero,
      show 4 * sl3IrrepDim N 0 = 2 * (2 * sl3IrrepDim N 0) by ring, two_mul_sl3IrrepDim]
    simp only [Nat.zero_add, one_mul, zero_mul, Nat.sub_zero]
    ring
  | succ m ih =>
    have hIcc : Finset.Icc 0 (m + 1) = insert (m + 1) (Finset.Icc 0 m) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnot : m + 1 ∉ Finset.Icc 0 m := by simp
    rw [hIcc, Finset.sum_insert hnot, Nat.mul_add, ih (by omega),
      show 4 * sl3IrrepDim (N - 2 * (m + 1)) (m + 1) =
        2 * (2 * sl3IrrepDim (N - 2 * (m + 1)) (m + 1)) by ring, two_mul_sl3IrrepDim]
    have h1 : 2 * (m + 1) ≤ N := hm
    have hm_z : 2 * (m : ℤ) + 2 ≤ N := by exact_mod_cast hm
    have h2 : m * (2 * N + 3 - m) ≤ (N + 1) * (N + 2) := by
      zify [show m ≤ 2 * N + 3 by omega]
      nlinarith
    have h3 : (m + 1) * (2 * N + 3 - (m + 1)) ≤ (N + 1) * (N + 2) := by
      zify [show m + 1 ≤ 2 * N + 3 by omega]
      nlinarith
    zify [h1, h2, h3, show m ≤ 2 * N + 3 by omega, show m + 1 ≤ 2 * N + 3 by omega]
    ring

/-- **Symmetric tensor-product dimension conservation** (`\label{tensor}`, Eq. (1)):
$$\sum_{s=0}^{\min(n_1, n_2)} \dim(n_1 + n_2 - 2s, s) = \dim(n_1, 0) \cdot \dim(n_2, 0)$$
for all $n_1, n_2 \in \mathbb{N}$. -/
theorem sl3SymmTensor_dim_sum (n1 n2 : ℕ) :
    ∑ s ∈ Finset.Icc 0 (min n1 n2), sl3IrrepDim (n1 + n2 - 2 * s) s =
      sl3IrrepDim n1 0 * sl3IrrepDim n2 0 := by
  have h4 : 4 * ∑ s ∈ Finset.Icc 0 (min n1 n2), sl3IrrepDim (n1 + n2 - 2 * s) s =
      4 * (sl3IrrepDim n1 0 * sl3IrrepDim n2 0) := by
    have hsum := four_mul_sum_symm_channels (n1 + n2) (min n1 n2) (by omega)
    have hd1 := two_mul_sl3IrrepDim n1 0
    have hd2 := two_mul_sl3IrrepDim n2 0
    have hcalc : 4 * (sl3IrrepDim n1 0 * sl3IrrepDim n2 0) =
        (2 * sl3IrrepDim n1 0) * (2 * sl3IrrepDim n2 0) := by ring
    rw [hcalc, hd1, hd2, hsum]
    rcases le_total n1 n2 with hle | hge
    · rw [min_eq_left hle]
      have hle_z : (n1 : ℤ) ≤ n2 := by exact_mod_cast hle
      have hsub : n1 * (2 * (n1 + n2) + 3 - n1) ≤ (n1 + n2 + 1) * (n1 + n2 + 2) := by
        zify [show n1 ≤ 2 * (n1 + n2) + 3 by omega]
        nlinarith
      zify [hsub, show n1 ≤ 2 * (n1 + n2) + 3 by omega]
      ring
    · rw [min_eq_right hge]
      have hge_z : (n2 : ℤ) ≤ n1 := by exact_mod_cast hge
      have hsub : n2 * (2 * (n1 + n2) + 3 - n2) ≤ (n1 + n2 + 1) * (n1 + n2 + 2) := by
        zify [show n2 ≤ 2 * (n1 + n2) + 3 by omega]
        nlinarith
      zify [hsub, show n2 ≤ 2 * (n1 + n2) + 3 by omega]
      ring
  omega

/-! ### Highest-weight $U_q(\mathfrak{sl}_3)$ q-CG coefficients -/

/-- Highest-weight $U_q(\mathfrak{sl}_3)$ q-CG coefficient
$$C^{n_1\boldsymbol{\mu}_1, n_2\boldsymbol{\mu}_1}_{n_1\boldsymbol{\mu}_1 -
  k_1\boldsymbol{\alpha}_1, n_2\boldsymbol{\mu}_1 - k_2\boldsymbol{\alpha}_1}
  (\boldsymbol{\Lambda}^{(s)}, \boldsymbol{\Lambda}^{(s)}) =
  \begin{bmatrix} n_1/2 & n_2/2 & (n_1+n_2)/2 - s \\
  n_1/2 - k_1 & n_2/2 - k_2 & (n_1+n_2)/2 - s \end{bmatrix}_{U_q(\mathfrak{sl}_2)}$$
(`Eq. (25)`, with the top-right spin corrected to $(n_1 + n_2)/2 - s$). -/
noncomputable def uqSl3HighestWeightQCG (q s : ℂ) (n1 n2 sIdx k1 k2 : ℕ) : ℂ :=
  if k1 + k2 = sIdx then
    uqSl2QCG q s n1 n2 (n1 + n2 - 2 * sIdx) ((n1 : ℤ) - 2 * k1) ((n2 : ℤ) - 2 * k2)
      ((n1 + n2 - 2 * sIdx : ℕ) : ℤ)
  else 0

theorem uqSl3HighestWeightQCG_def (q s : ℂ) (n1 n2 sIdx k1 k2 : ℕ) :
    uqSl3HighestWeightQCG q s n1 n2 sIdx k1 k2 =
      if k1 + k2 = sIdx then
        uqSl2QCG q s n1 n2 (n1 + n2 - 2 * sIdx) ((n1 : ℤ) - 2 * k1) ((n2 : ℤ) - 2 * k2)
          ((n1 + n2 - 2 * sIdx : ℕ) : ℤ)
      else 0 := by rfl

/-- Vanishing of the highest-weight $U_q(\mathfrak{sl}_3)$ q-CG coefficient when
$k_1 + k_2 \neq s$. -/
theorem uqSl3HighestWeightQCG_eq_zero_of_ne (q s : ℂ) (n1 n2 sIdx k1 k2 : ℕ)
    (h : k1 + k2 ≠ sIdx) :
    uqSl3HighestWeightQCG q s n1 n2 sIdx k1 k2 = 0 :=
  ite_eq_right_iff.mpr fun heq ↦ absurd heq h

/-- Single-term reduction of the highest-weight $U_q(\mathfrak{sl}_3)$ q-CG coefficient via
`uqSl2QCG_highest_weight`. -/
theorem uqSl3HighestWeightQCG_eq_single_term (q s : ℂ) (n1 n2 sIdx k1 k2 : ℕ)
    (hs : sIdx ≤ min n1 n2) (hk1 : k1 ≤ n1) (hk2 : k2 ≤ n2) (hsum : k1 + k2 = sIdx) :
    uqSl3HighestWeightQCG q s n1 n2 sIdx k1 k2 =
      uqSl2QCGPrefactor q s n1 n2 (n1 + n2 - 2 * sIdx)
        ((n1 : ℤ) - 2 * k1) ((n2 : ℤ) - 2 * k2) ((n1 + n2 - 2 * sIdx : ℕ) : ℤ) *
        (qFactorial s (n2 - k2) * qFactorial s (n1 - k1) /
          (qFactorial s k2 * qFactorial s k1)) := by
  rw [uqSl3HighestWeightQCG, ite_eq_left_iff.mpr fun h ↦ absurd hsum h]
  exact uqSl2QCG_highest_weight q s n1 n2 sIdx k1 k2 hs hk1 hk2 hsum

/-! ### Coupled and uncoupled subalgebra lowering factors -/

/-- Effective $U_q(\mathfrak{sl}_2)$ subalgebra doubled quantum numbers $(2j^{(i)}, 2m^{(i)})$
along root $\boldsymbol{\alpha}_i$ ($i \in \{0, 1, 2\}$ indexing $\boldsymbol{\alpha}_1,
\boldsymbol{\alpha}_2, \boldsymbol{\alpha}_3$) at weight $\boldsymbol{\omega} =
n\boldsymbol{\mu}_1 + m\boldsymbol{\mu}_2 - A\boldsymbol{\alpha}_1 - B\boldsymbol{\alpha}_2$. -/
def sl3SubalgebraTwoJM (n m : ℕ) (A B : ℤ) (i : Fin 3) : ℤ × ℤ :=
  match i with
  | 0 => ((n : ℤ) + B - 2 * max (B - (m : ℤ)) 0, (n : ℤ) - 2 * A + B)
  | 1 => ((m : ℤ) + A - 2 * max (A - (n : ℤ)) 0, (m : ℤ) + A - 2 * B)
  | 2 => ((n : ℤ) + (m : ℤ) - |A - B|, (n : ℤ) + (m : ℤ) - A - B)

theorem sl3SubalgebraTwoJM_def (n m : ℕ) (A B : ℤ) (i : Fin 3) :
    sl3SubalgebraTwoJM n m A B i =
      match i with
      | 0 => ((n : ℤ) + B - 2 * max (B - (m : ℤ)) 0, (n : ℤ) - 2 * A + B)
      | 1 => ((m : ℤ) + A - 2 * max (A - (n : ℤ)) 0, (m : ℤ) + A - 2 * B)
      | 2 => ((n : ℤ) + (m : ℤ) - |A - B|, (n : ℤ) + (m : ℤ) - A - B) := by rfl

theorem sl3SubalgebraTwoJM_eq_subalgebra (n m : ℕ) (A B : ℤ) (i : Fin 3) :
    ((sl3SubalgebraTwoJM n m A B i).1 : ℚ) =
      2 * (match i with
        | 0 => sl3SubalgebraJ1 n m A B
        | 1 => sl3SubalgebraJ2 n m A B
        | 2 => sl3SubalgebraJ3 n m A B) ∧
    ((sl3SubalgebraTwoJM n m A B i).2 : ℚ) =
      2 * (match i with
        | 0 => sl3SubalgebraM1 n m A B
        | 1 => sl3SubalgebraM2 n m A B
        | 2 => sl3SubalgebraM3 n m A B) := by
  fin_cases i <;> simp only [sl3SubalgebraTwoJM]
  · rw [two_mul_sl3SubalgebraJ1, two_mul_sl3SubalgebraM1]
    push_cast
    exact ⟨rfl, rfl⟩
  · rw [two_mul_sl3SubalgebraJ2, two_mul_sl3SubalgebraM2]
    push_cast
    exact ⟨rfl, rfl⟩
  · rw [two_mul_sl3SubalgebraJ3, two_mul_sl3SubalgebraM3]
    push_cast
    exact ⟨rfl, rfl⟩

/-- **Coupled subalgebra lowering factor** $H_{\boldsymbol{\alpha}_i, l}(\boldsymbol{\Omega})$
(`Eqs. (26)--(27)`):
$$H_{\boldsymbol{\alpha}_i, l}(\boldsymbol{\Omega}) =
  \left(\frac{[j^{(i)}(\boldsymbol{\Omega}) + m^{(i)}(\boldsymbol{\Omega})]!
  [j^{(i)}(\boldsymbol{\Omega}) - m^{(i)}(\boldsymbol{\Omega}) + l]!}
  {[j^{(i)}(\boldsymbol{\Omega}) + m^{(i)}(\boldsymbol{\Omega}) - l]!
  [j^{(i)}(\boldsymbol{\Omega}) - m^{(i)}(\boldsymbol{\Omega})]!}\right)^{1/2}$$
for $l \le j^{(i)}(\boldsymbol{\Omega}) + m^{(i)}(\boldsymbol{\Omega})$, and $0$ otherwise. -/
noncomputable def sl3CoupledLoweringFactor (s : ℂ) (n m : ℕ) (A B : ℤ) (i : Fin 3) (l : ℕ) : ℂ :=
  let jm := sl3SubalgebraTwoJM n m A B i
  let jp := ((jm.1 + jm.2) / 2).toNat
  let jmm := ((jm.1 - jm.2) / 2).toNat
  if l ≤ jp then
    Complex.sqrt (qFactorial s jp * qFactorial s (jmm + l) /
      (qFactorial s (jp - l) * qFactorial s jmm))
  else 0

theorem sl3CoupledLoweringFactor_def (s : ℂ) (n m : ℕ) (A B : ℤ) (i : Fin 3) (l : ℕ) :
    sl3CoupledLoweringFactor s n m A B i l =
      let jm := sl3SubalgebraTwoJM n m A B i
      let jp := ((jm.1 + jm.2) / 2).toNat
      let jmm := ((jm.1 - jm.2) / 2).toNat
      if l ≤ jp then
        Complex.sqrt (qFactorial s jp * qFactorial s (jmm + l) /
          (qFactorial s (jp - l) * qFactorial s jmm))
      else 0 := by rfl

private lemma sl3CoupledLoweringFactor_zero_of_ne_zero {s : ℂ} (n m : ℕ) (A B : ℤ) (i : Fin 3)
    (hne1 : qFactorial s (((sl3SubalgebraTwoJM n m A B i).1 +
      (sl3SubalgebraTwoJM n m A B i).2) / 2).toNat ≠ 0)
    (hne2 : qFactorial s (((sl3SubalgebraTwoJM n m A B i).1 -
      (sl3SubalgebraTwoJM n m A B i).2) / 2).toNat ≠ 0) :
    sl3CoupledLoweringFactor s n m A B i 0 = 1 := by
  unfold sl3CoupledLoweringFactor
  simp only [Nat.zero_le, ↓reduceIte, add_zero, Nat.sub_zero]
  rw [div_self (mul_ne_zero hne1 hne2), Complex.sqrt_one]

theorem sl3CoupledLoweringFactor_zero {s : ℂ} (hs : TauCeti.IsGenericQuantumParameter s)
    (n m : ℕ) (A B : ℤ) (i : Fin 3) :
    sl3CoupledLoweringFactor s n m A B i 0 = 1 :=
  sl3CoupledLoweringFactor_zero_of_ne_zero n m A B i (qFactorial_ne_zero hs _)
    (qFactorial_ne_zero hs _)

/-- **Uncoupled coproduct lowering factor**
$F^{(x, y)}_{\boldsymbol{\alpha}_i, x + y}(\boldsymbol{\omega}_1, \boldsymbol{\omega}_2)$
(`Eqs. (28)--(29)`):
$$F^{(x, y)}_{\boldsymbol{\alpha}_i, l}(\boldsymbol{\omega}_1, \boldsymbol{\omega}_2) =
  q^{\frac{1}{2}(x m^{(i)}(\boldsymbol{\omega}_2) - y m^{(i)}(\boldsymbol{\omega}_1))}
  \frac{[x + y]!}{[x]![y]!}
  \left(\frac{[j^{(i)}_2 + m^{(i)}_2]![j^{(i)}_1 + m^{(i)}_1]!}
  {[j^{(i)}_2 - m^{(i)}_2]![j^{(i)}_1 - m^{(i)}_1]!}\right)^{1/2}
  \left(\frac{[j^{(i)}_2 - m^{(i)}_2 + y]![j^{(i)}_1 - m^{(i)}_1 + x]!}
  {[j^{(i)}_2 + m^{(i)}_2 - y]![j^{(i)}_1 + m^{(i)}_1 - x]!}\right)^{1/2}$$
for $x \le j^{(i)}_1 + m^{(i)}_1$ and $y \le j^{(i)}_2 + m^{(i)}_2$, and $0$ otherwise.
Since `jm_r.2 = 2 * m^{(i)}(\omega_r)`, the exponent equals
$\frac{1}{4}(x \cdot \mathrm{jm}_2.2 - y \cdot \mathrm{jm}_1.2)$. -/
noncomputable def sl3CoproductLoweringFactor (q s : ℂ) (n1 m1 : ℕ) (A1 B1 : ℤ)
    (n2 m2 : ℕ) (A2 B2 : ℤ) (i : Fin 3) (x y : ℕ) : ℂ :=
  let jm1 := sl3SubalgebraTwoJM n1 m1 A1 B1 i
  let jm2 := sl3SubalgebraTwoJM n2 m2 A2 B2 i
  let jp1 := ((jm1.1 + jm1.2) / 2).toNat
  let jmm1 := ((jm1.1 - jm1.2) / 2).toNat
  let jp2 := ((jm2.1 + jm2.2) / 2).toNat
  let jmm2 := ((jm2.1 - jm2.2) / 2).toNat
  if x ≤ jp1 ∧ y ≤ jp2 then
    q ^ ((((x : ℤ) * jm2.2 - (y : ℤ) * jm1.2 : ℤ) : ℂ) / 4) *
      (qFactorial s (x + y) / (qFactorial s x * qFactorial s y)) *
      Complex.sqrt (qFactorial s jp2 * qFactorial s jp1 / (qFactorial s jmm2 * qFactorial s jmm1)) *
      Complex.sqrt (qFactorial s (jmm2 + y) * qFactorial s (jmm1 + x) /
        (qFactorial s (jp2 - y) * qFactorial s (jp1 - x)))
  else 0

theorem sl3CoproductLoweringFactor_def (q s : ℂ) (n1 m1 : ℕ) (A1 B1 : ℤ)
    (n2 m2 : ℕ) (A2 B2 : ℤ) (i : Fin 3) (x y : ℕ) :
    sl3CoproductLoweringFactor q s n1 m1 A1 B1 n2 m2 A2 B2 i x y =
      let jm1 := sl3SubalgebraTwoJM n1 m1 A1 B1 i
      let jm2 := sl3SubalgebraTwoJM n2 m2 A2 B2 i
      let jp1 := ((jm1.1 + jm1.2) / 2).toNat
      let jmm1 := ((jm1.1 - jm1.2) / 2).toNat
      let jp2 := ((jm2.1 + jm2.2) / 2).toNat
      let jmm2 := ((jm2.1 - jm2.2) / 2).toNat
      if x ≤ jp1 ∧ y ≤ jp2 then
        q ^ ((((x : ℤ) * jm2.2 - (y : ℤ) * jm1.2 : ℤ) : ℂ) / 4) *
          (qFactorial s (x + y) / (qFactorial s x * qFactorial s y)) *
          Complex.sqrt
            (qFactorial s jp2 * qFactorial s jp1 / (qFactorial s jmm2 * qFactorial s jmm1)) *
          Complex.sqrt (qFactorial s (jmm2 + y) * qFactorial s (jmm1 + x) /
            (qFactorial s (jp2 - y) * qFactorial s (jp1 - x)))
      else 0 := by rfl

/-- At $x = 0, y = 0$, the coproduct lowering factor equals $1$ at complex deformation parameter
$s$ whenever all four subalgebra quantum factorials lie in the positivity range of `PosQParam`. -/
theorem sl3CoproductLoweringFactor_zero_zero (q : ℂ) {s : ℂ}
    (n1 m1 : ℕ) (A1 B1 : ℤ) (n2 m2 : ℕ) (A2 B2 : ℤ) (i : Fin 3)
    (hs : PosQParam s
      (let jm1 := sl3SubalgebraTwoJM n1 m1 A1 B1 i
       let jm2 := sl3SubalgebraTwoJM n2 m2 A2 B2 i
       max (max ((jm1.1 + jm1.2) / 2).toNat ((jm1.1 - jm1.2) / 2).toNat)
           (max ((jm2.1 + jm2.2) / 2).toNat ((jm2.1 - jm2.2) / 2).toNat))) :
    sl3CoproductLoweringFactor q s n1 m1 A1 B1 n2 m2 A2 B2 i 0 0 = 1 := by
  unfold sl3CoproductLoweringFactor
  simp only [Nat.zero_le, and_self, ↓reduceIte, Nat.cast_zero, zero_mul, sub_zero, Int.cast_zero,
    zero_div, Complex.cpow_zero, add_zero, qFactorial_zero, mul_one, div_one, one_mul,
    Nat.sub_zero]
  set jm1 := sl3SubalgebraTwoJM n1 m1 A1 B1 i
  set jm2 := sl3SubalgebraTwoJM n2 m2 A2 B2 i
  set jp1 := ((jm1.1 + jm1.2) / 2).toNat
  set jmm1 := ((jm1.1 - jm1.2) / 2).toNat
  set jp2 := ((jm2.1 + jm2.2) / 2).toNat
  set jmm2 := ((jm2.1 - jm2.2) / 2).toNat
  have h1p : jp1 ≤ max (max jp1 jmm1) (max jp2 jmm2) :=
    le_trans (le_max_left _ _) (le_max_left _ _)
  have h1m : jmm1 ≤ max (max jp1 jmm1) (max jp2 jmm2) :=
    le_trans (le_max_right _ _) (le_max_left _ _)
  have h2p : jp2 ≤ max (max jp1 jmm1) (max jp2 jmm2) :=
    le_trans (le_max_left _ _) (le_max_right _ _)
  have h2m : jmm2 ≤ max (max jp1 jmm1) (max jp2 jmm2) :=
    le_trans (le_max_right _ _) (le_max_right _ _)
  set a : ℝ := (qFactorial s jp2).re * (qFactorial s jp1).re
  set b : ℝ := (qFactorial s jmm2).re * (qFactorial s jmm1).re
  have ha : 0 < a := mul_pos (hs.qFactorial_re_pos h2p) (hs.qFactorial_re_pos h1p)
  have hb : 0 < b := mul_pos (hs.qFactorial_re_pos h2m) (hs.qFactorial_re_pos h1m)
  have ha_c : qFactorial s jp2 * qFactorial s jp1 = (a : ℂ) := by
    dsimp only [a]
    conv_lhs => rw [hs.qFactorial_eq_re h2p, hs.qFactorial_eq_re h1p, ← Complex.ofReal_mul]
  have hb_c : qFactorial s jmm2 * qFactorial s jmm1 = (b : ℂ) := by
    dsimp only [b]
    conv_lhs => rw [hs.qFactorial_eq_re h2m, hs.qFactorial_eq_re h1m, ← Complex.ofReal_mul]
  have h1 : Complex.sqrt ((a : ℂ) / (b : ℂ)) = ((Real.sqrt (a / b) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_div, Complex.sqrt_of_nonneg (by exact_mod_cast div_nonneg ha.le hb.le)]
    simp
  have h2 : Complex.sqrt ((b : ℂ) / (a : ℂ)) = ((Real.sqrt (b / a) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_div, Complex.sqrt_of_nonneg (by exact_mod_cast div_nonneg hb.le ha.le)]
    simp
  rw [ha_c, hb_c, h1, h2, ← Complex.ofReal_mul, ← Real.sqrt_mul (div_nonneg ha.le hb.le)]
  have hprod : a / b * (b / a) = 1 := by field_simp [ha.ne', hb.ne']
  rw [hprod, Real.sqrt_one, Complex.ofReal_one]

/-- Fundamental coproduct step along $\boldsymbol{\alpha}_1$:
$F^{(1, 0)}_{\boldsymbol{\alpha}_1, 1}(\boldsymbol{\mu}_1, \boldsymbol{\mu}_1) = q^{1/4}$. -/
theorem sl3CoproductLoweringFactor_fund_step (q : ℂ) {s : ℂ} (hs : s - s⁻¹ ≠ 0) :
    sl3CoproductLoweringFactor q s 1 0 0 0 1 0 0 0 0 1 0 = q ^ (1 / 4 : ℂ) := by
  simp only [sl3CoproductLoweringFactor_def, sl3SubalgebraTwoJM_def]
  norm_num
  rw [qFactorial_one hs]
  simp

/-- Connection between the $q$-binomial prefactor $\frac{[x + y]!}{[x]![y]!}$ in
`sl3CoproductLoweringFactor` and `TauCeti.add_pow_of_mul_eq_smul_mul` for $q$-commuting
coproduct summands $B A = s^2 A B$. -/
theorem qBinomial_coproduct_expansion {R : Type*} [Ring R] [Algebra ℂ R] (s : ℂ)
    (hs : TauCeti.IsGenericQuantumParameter s) {A B : R} (hAB : B * A = (s ^ 2) • (A * B))
    (l : ℕ) :
    (A + B) ^ l = ∑ x ∈ Finset.range (l + 1),
      (s ^ (x * (l - x)) * (qFactorial s l / (qFactorial s x * qFactorial s (l - x)))) •
        (A ^ x * B ^ (l - x)) := by
  have hs0 : s ≠ 0 := by
    intro h0
    have h1 := qFactorial_ne_zero hs 1
    rw [qFactorial_eq_tauCeti, TauCeti.quantumFactorial_one, h0, TauCeti.quantumInteger_def] at h1
    simp at h1
  rw [TauCeti.add_pow_of_mul_eq_smul_mul hs0 hAB l]
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  have hxl : x ≤ l := Nat.lt_succ_iff.mp (Finset.mem_range.mp hx)
  simp only [qFactorial_eq_tauCeti,
    TauCeti.quantumBinomial_eq_div (TauCeti.quantumFactorial_ne_zero hs l) hxl]

/-! ### Algebraic $U_q(\mathfrak{sl}_3)$ q-CG coefficients -/

/-- **Algebraic $U_q(\mathfrak{sl}_3)$ q-CG coefficient for black-dotted states**
(`Eqs. (30)--(32)`):
$$C^{n_1\boldsymbol{\mu}_1, n_2\boldsymbol{\mu}_1}_{n_1\boldsymbol{\mu}_1 -
  A_1\boldsymbol{\alpha}_1 - B_1\boldsymbol{\alpha}_2,
  n_2\boldsymbol{\mu}_1 - A_2\boldsymbol{\alpha}_1 - B_2\boldsymbol{\alpha}_2}
  (\boldsymbol{\Lambda}^{(s)}, \boldsymbol{\Lambda}^{(s)} -
  l_1\boldsymbol{\alpha}_1 - l_2\boldsymbol{\alpha}_2)$$
obtained by applying $(E^-_{\boldsymbol{\alpha}_2})^{l_2} (E^-_{\boldsymbol{\alpha}_1})^{l_1}$
to the highest-weight state (`Eq. (24)`) and projecting onto the fixed constituent weight pair
$(n_1\boldsymbol{\mu}_1 - A_1\boldsymbol{\alpha}_1 - B_1\boldsymbol{\alpha}_2,
n_2\boldsymbol{\mu}_1 - A_2\boldsymbol{\alpha}_1 - B_2\boldsymbol{\alpha}_2)$, summing over all
intermediate $(k_1, k_2)$ with $k_1 + k_2 = s$, $k_1 \le A_1$, $k_2 \le A_2$ ($x_1 = A_1 - k_1$,
$y_1 = A_2 - k_2$, $x_2 = B_1$, $y_2 = B_2$). -/
noncomputable def uqSl3BlackQCG (q s : ℂ) (n1 n2 sIdx l1 l2 A1 B1 A2 B2 : ℕ) : ℂ :=
  if sIdx ≤ min n1 n2 ∧ B1 + B2 = l2 ∧ A1 + A2 = sIdx + l1 then
    (-1 : ℂ) ^ sIdx *
      ∑ k1 ∈ Finset.Icc 0 (min n1 sIdx),
        let k2 := sIdx - k1
        if k1 ≤ A1 ∧ k2 ≤ A2 then
          let x1 := A1 - k1
          let y1 := A2 - k2
          uqSl3HighestWeightQCG q s n1 n2 sIdx k1 k2 *
            (sl3CoproductLoweringFactor q s n1 0 k1 0 n2 0 k2 0 0 x1 y1 /
              sl3CoupledLoweringFactor s (n1 + n2 - 2 * sIdx) sIdx 0 0 0 l1) *
            (sl3CoproductLoweringFactor q s n1 0 (A1 : ℤ) 0 n2 0 (A2 : ℤ) 0 1 B1 B2 /
              sl3CoupledLoweringFactor s (n1 + n2 - 2 * sIdx) sIdx (l1 : ℤ) 0 1 l2)
        else 0
  else 0

theorem uqSl3BlackQCG_def (q s : ℂ) (n1 n2 sIdx l1 l2 A1 B1 A2 B2 : ℕ) :
    uqSl3BlackQCG q s n1 n2 sIdx l1 l2 A1 B1 A2 B2 =
      if sIdx ≤ min n1 n2 ∧ B1 + B2 = l2 ∧ A1 + A2 = sIdx + l1 then
        (-1 : ℂ) ^ sIdx *
          ∑ k1 ∈ Finset.Icc 0 (min n1 sIdx),
            let k2 := sIdx - k1
            if k1 ≤ A1 ∧ k2 ≤ A2 then
              let x1 := A1 - k1
              let y1 := A2 - k2
              uqSl3HighestWeightQCG q s n1 n2 sIdx k1 k2 *
                (sl3CoproductLoweringFactor q s n1 0 k1 0 n2 0 k2 0 0 x1 y1 /
                  sl3CoupledLoweringFactor s (n1 + n2 - 2 * sIdx) sIdx 0 0 0 l1) *
                (sl3CoproductLoweringFactor q s n1 0 (A1 : ℤ) 0 n2 0 (A2 : ℤ) 0 1 B1 B2 /
                  sl3CoupledLoweringFactor s (n1 + n2 - 2 * sIdx) sIdx (l1 : ℤ) 0 1 l2)
            else 0
      else 0 := by rfl

/-- **Weight conservation** for `uqSl3BlackQCG`: whenever $2s \le n_1 + n_2$,
$A_1 + A_2 = s + l_1$, and $B_1 + B_2 = l_2$, the sum of the constituent lowered weights
$\boldsymbol{\omega}_1' + \boldsymbol{\omega}_2'$ equals the coupled lowered weight
$\boldsymbol{\Lambda}^{(s)} - l_1 \boldsymbol{\alpha}_1 - l_2 \boldsymbol{\alpha}_2$. -/
theorem uqSl3BlackQCG_weight_conservation (n1 n2 sIdx l1 l2 A1 B1 A2 B2 : ℕ)
    (hs : 2 * sIdx ≤ n1 + n2) (hA : A1 + A2 = sIdx + l1) (hB : B1 + B2 = l2) :
    let w1 := weightVec n1 0 (A1 : ℤ) (B1 : ℤ)
    let w2 := weightVec n2 0 (A2 : ℤ) (B2 : ℤ)
    let W := weightVec (n1 + n2 - 2 * sIdx) sIdx (l1 : ℤ) (l2 : ℤ)
    (w1.1 + w2.1, w1.2 + w2.2) = W := by
  have hsub : ((n1 + n2 - 2 * sIdx : ℕ) : ℚ) = (n1 : ℚ) + (n2 : ℚ) - 2 * (sIdx : ℚ) := by
    rw [Nat.cast_sub hs]
    push_cast
    ring
  ext
  · simp only [weightVec_fst, hsub]
    push_cast
    have hA_q : (A1 : ℚ) + (A2 : ℚ) = (sIdx : ℚ) + (l1 : ℚ) := by exact_mod_cast hA
    have hB_q : (B1 : ℚ) + (B2 : ℚ) = (l2 : ℚ) := by exact_mod_cast hB
    linarith
  · simp only [weightVec_snd]
    push_cast
    have hA_q : (A1 : ℚ) + (A2 : ℚ) = (sIdx : ℚ) + (l1 : ℚ) := by exact_mod_cast hA
    have hB_q : (B1 : ℚ) + (B2 : ℚ) = (l2 : ℚ) := by exact_mod_cast hB
    linarith

/-- At $l_1 = l_2 = 0$ and complex deformation parameter $s$ satisfying `PosQParam s (n1 + n2)`
(covering both real $q = e^\hbar$ and $k$-th roots of unity $s = e^{i\pi/k}$ with $k > n_1 + n_2$),
`uqSl3BlackQCG` at $(k_1, 0, k_2, 0)$ ($k_1 + k_2 = s, k_1 \le n_1, s \le \min(n_1, n_2)$)
reduces to $(-1)^s$ times the highest-weight $U_q(\mathfrak{sl}_3)$ q-CG coefficient. -/
theorem uqSl3BlackQCG_l1_zero_l2_zero (q : ℂ) {s : ℂ} (n1 n2 sIdx k1 k2 : ℕ)
    (hs_param : PosQParam s (n1 + n2))
    (hs : sIdx ≤ min n1 n2) (hk1 : k1 ≤ n1) (hsum : k1 + k2 = sIdx) :
    uqSl3BlackQCG q s n1 n2 sIdx 0 0 k1 0 k2 0 =
      (-1 : ℂ) ^ sIdx * uqSl3HighestWeightQCG q s n1 n2 sIdx k1 k2 := by
  have hk1_mem : k1 ∈ Finset.Icc 0 (min n1 sIdx) := Finset.mem_Icc.mpr ⟨Nat.zero_le _, by omega⟩
  have hk2 : sIdx - k1 = k2 := by clear hs_param; omega
  have hle_sum : sIdx ≤ n1 + n2 := by clear hs_param; omega
  have hk2_n2 : k2 ≤ n2 := by clear hs_param; omega
  have hcop0 : sl3CoproductLoweringFactor q s n1 0 k1 0 n2 0 k2 0 0 0 0 = 1 :=
    sl3CoproductLoweringFactor_zero_zero q n1 0 k1 0 n2 0 k2 0 0
      (hs_param.mono (by simp only [sl3SubalgebraTwoJM_def]; clear hs_param; omega))
  have hcop1 : sl3CoproductLoweringFactor q s n1 0 (k1 : ℤ) 0 n2 0 (k2 : ℤ) 0 1 0 0 = 1 :=
    sl3CoproductLoweringFactor_zero_zero q n1 0 (k1 : ℤ) 0 n2 0 (k2 : ℤ) 0 1
      (hs_param.mono (by simp only [sl3SubalgebraTwoJM_def]; clear hs_param; omega))
  have hcoup0 : sl3CoupledLoweringFactor s (n1 + n2 - 2 * sIdx) sIdx 0 0 0 0 = 1 :=
    sl3CoupledLoweringFactor_zero_of_ne_zero (n1 + n2 - 2 * sIdx) sIdx 0 0 0
      (hs_param.qFactorial_ne_zero
        (by simp only [sl3SubalgebraTwoJM_def]; clear hs_param; omega))
      (hs_param.qFactorial_ne_zero
        (by simp only [sl3SubalgebraTwoJM_def]; clear hs_param; omega))
  have hcoup1 : sl3CoupledLoweringFactor s (n1 + n2 - 2 * sIdx) sIdx (0 : ℤ) 0 1 0 = 1 :=
    sl3CoupledLoweringFactor_zero_of_ne_zero (n1 + n2 - 2 * sIdx) sIdx (0 : ℤ) 0 1
      (hs_param.qFactorial_ne_zero
        (by simp only [sl3SubalgebraTwoJM_def]; clear hs_param; omega))
      (hs_param.qFactorial_ne_zero
        (by simp only [sl3SubalgebraTwoJM_def]; clear hs_param; omega))
  rw [uqSl3BlackQCG_def, ite_eq_left_iff.mpr fun h ↦ absurd ⟨hs, rfl, by omega⟩ h,
    Finset.sum_eq_single k1]
  · simp only [hk2, le_refl, and_self, ↓reduceIte, Nat.sub_self, Nat.cast_zero,
      hcop0, hcop1, hcoup0, hcoup1, div_one, mul_one]
  · intro b hb hbne
    rw [Finset.mem_Icc] at hb
    exact ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)
  · intro hnot
    exact absurd hk1_mem hnot

/-- Non-trivial lowered evaluation ($l_1 = 1, l_2 = 0$) in
$\boldsymbol{\mu}_1 \otimes \boldsymbol{\mu}_1 \to 2\boldsymbol{\mu}_1$ ($n_1 = n_2 = 1, s = 0$)
at $(\boldsymbol{\mu}_1 - \boldsymbol{\alpha}_1, \boldsymbol{\mu}_1)$ (`Appendix B`, line 755):
$$\begin{bmatrix} \boldsymbol{\mu}_1 & \boldsymbol{\mu}_1 & 2\boldsymbol{\mu}_1 \\
  \boldsymbol{\mu}_1 - \boldsymbol{\alpha}_1 & \boldsymbol{\mu}_1 &
  2\boldsymbol{\mu}_1 - \boldsymbol{\alpha}_1 \end{bmatrix}_{U_q(\mathfrak{sl}_3)} =
  \frac{q^{1/4}}{\sqrt{[2]}}.$$ -/
theorem uqSl3BlackQCG_fund_symm_l1_one (q : ℂ) {s : ℂ} (hs : s - s⁻¹ ≠ 0)
    (hq2 : qNumber s 2 ≠ 0) (hq3 : qNumber s 3 ≠ 0) :
    uqSl3BlackQCG q s 1 1 0 1 0 1 0 0 0 = q ^ (1 / 4 : ℂ) / Complex.sqrt (qNumber s 2) := by
  have hv_hw : IsValidSl2QCGArgs 1 1 2 1 1 2 := by rw [IsValidSl2QCGArgs_iff]; decide
  have hfac2 : qFactorial s 2 = qNumber s 2 := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, qFactorial_succ, qFactorial_one hs, one_mul]
    congr 1
  have hfac3 : qFactorial s 3 = qNumber s 2 * qNumber s 3 := by
    rw [show (3 : ℕ) = 2 + 1 from rfl, qFactorial_succ, hfac2]
    congr 1
  have hhw : uqSl3HighestWeightQCG q s 1 1 0 0 0 = 1 := by
    rw [uqSl3HighestWeightQCG_def, uqSl2QCG_def]
    simp only [↓reduceIte]
    rw [uqSl2QCGPrefactor_def, uqSl2QCGSum_def]
    dsimp only
    norm_num
    simp only [hv_hw, ↓reduceIte]
    rw [qFactorial_one hs, hfac2, hfac3]
    have hrad : qNumber s 3 * qNumber s 2 / (qNumber s 2 * qNumber s 3 * 1 * 1 * 1 * 1) = 1 := by
      field_simp [hq2, hq3]
    rw [hrad, Complex.sqrt_one, one_mul, one_mul]
  have hcoup_a1 : sl3CoupledLoweringFactor s 2 0 0 0 0 1 = Complex.sqrt (qNumber s 2) := by
    rw [sl3CoupledLoweringFactor_def, sl3SubalgebraTwoJM_def]
    dsimp only
    norm_num
    rw [qFactorial_one hs, hfac2]
    simp
  have hcoup_a2 : sl3CoupledLoweringFactor s 2 0 1 0 1 0 = 1 := by
    rw [sl3CoupledLoweringFactor_def, sl3SubalgebraTwoJM_def]
    dsimp only
    norm_num
    rw [qFactorial_one hs]
    simp
  have hcop_a2 : sl3CoproductLoweringFactor q s 1 0 1 0 1 0 0 0 1 0 0 = 1 := by
    simp only [sl3CoproductLoweringFactor_def, sl3SubalgebraTwoJM_def]
    norm_num
    rw [qFactorial_one hs]
    simp
  rw [uqSl3BlackQCG_def]
  simp only [Nat.min_self, Nat.min_zero, Nat.zero_le, Nat.add_zero, Nat.zero_add, and_self,
    ↓reduceIte, Finset.Icc_self, Finset.sum_singleton, Nat.sub_self, Nat.sub_zero, Nat.cast_one,
    Nat.cast_zero, hhw, sl3CoproductLoweringFactor_fund_step q hs, hcoup_a1, hcop_a2, hcoup_a2,
    pow_zero, one_mul, div_one, mul_one]

/-- **$\boldsymbol{\alpha}_3$-lowered $U_q(\mathfrak{sl}_3)$ q-CG coefficient**
(`Eq. (33)`):
obtained by applying $(E^-_{\boldsymbol{\alpha}_3})^{l_3}$ to the highest-weight state
$\lvert \boldsymbol{\Lambda}^{(s)}, \boldsymbol{\Lambda}^{(s)}\rangle$ and projecting onto
$(n_1\boldsymbol{\mu}_1 - A_1\boldsymbol{\alpha}_1 - B_1\boldsymbol{\alpha}_2,
n_2\boldsymbol{\mu}_1 - A_2\boldsymbol{\alpha}_1 - B_2\boldsymbol{\alpha}_2)$
($x_3 = B_1, y_3 = B_2, k_1 = A_1 - B_1, k_2 = A_2 - B_2$). When
$l_1 = l_2 = l_3 \neq 0$, this state has the same weight
$\boldsymbol{\Lambda}^{(s)} - l_3\boldsymbol{\alpha}_3$ as the black-dotted state with
$l_1 = l_2 = l_3$, producing a linearly independent inner-shell state. -/
noncomputable def uqSl3Alpha3QCG (q s : ℂ) (n1 n2 sIdx l3 A1 B1 A2 B2 : ℕ) : ℂ :=
  if sIdx ≤ min n1 n2 ∧ B1 + B2 = l3 ∧ B1 ≤ A1 ∧ B2 ≤ A2 ∧ A1 + A2 = sIdx + l3 then
    (-1 : ℂ) ^ sIdx *
      ∑ k1 ∈ Finset.Icc 0 (min n1 sIdx),
        let k2 := sIdx - k1
        if k1 = A1 - B1 ∧ k2 = A2 - B2 then
          uqSl3HighestWeightQCG q s n1 n2 sIdx k1 k2 *
            (sl3CoproductLoweringFactor q s n1 0 k1 0 n2 0 k2 0 2 B1 B2 /
              sl3CoupledLoweringFactor s (n1 + n2 - 2 * sIdx) sIdx 0 0 2 l3)
        else 0
  else 0

theorem uqSl3Alpha3QCG_def (q s : ℂ) (n1 n2 sIdx l3 A1 B1 A2 B2 : ℕ) :
    uqSl3Alpha3QCG q s n1 n2 sIdx l3 A1 B1 A2 B2 =
      if sIdx ≤ min n1 n2 ∧ B1 + B2 = l3 ∧ B1 ≤ A1 ∧ B2 ≤ A2 ∧ A1 + A2 = sIdx + l3 then
        (-1 : ℂ) ^ sIdx *
          ∑ k1 ∈ Finset.Icc 0 (min n1 sIdx),
            let k2 := sIdx - k1
            if k1 = A1 - B1 ∧ k2 = A2 - B2 then
              uqSl3HighestWeightQCG q s n1 n2 sIdx k1 k2 *
                (sl3CoproductLoweringFactor q s n1 0 k1 0 n2 0 k2 0 2 B1 B2 /
                  sl3CoupledLoweringFactor s (n1 + n2 - 2 * sIdx) sIdx 0 0 2 l3)
            else 0
      else 0 := by rfl

end Papers.arxiv_2304_01738
