module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Denis Zelent, "On Traczyk's BCK-sequences",
   arXiv:2306.12426, https://arxiv.org/abs/2306.12426, DOI:
   https://doi.org/10.2478/aupcsm-2022-0004. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2306_12426.Defs

import Mathlib.Tactic.FinCases

/-!
# Linear BCK-Algebras $X_n$ and Extension $X'_n$ (Lemmas 1 and 2)

This module formalizes Lemmas 1 and 2 of Denis Zelent, *On Traczyk's BCK-sequences*
(`arXiv:2306.12426`), together with the formal counterexample to the literal piecewise formula at
`main.tex:268` and the sharp repair matching Tables 3–4 and the Hasse diagram:
1. **Lemma 1**: `LinearBCK n` is a linearly ordered subtractive BCK-algebra of
   order $n$ for every $n \ge 1$ (`[NeZero n]`, in particular $n \ge 5$).
2. **Formalization note (`main.tex:268`)**: `literalExtMul_fails_axiom1` proves that the literal
   branch $n \cdot y = n - y - 1$ for all $y \in X_n \setminus \{0\}$ violates BCK axiom (1) at
   $(n, 1, n - 1)$ for every $n \ge 4$.
3. **Repaired Lemma 2**: `ExtBCK n` with $n \cdot (n - 1) = 1$ is a subtractive
   BCK-algebra of order $n + 1$ for every $n \ge 3$ (in particular $n \ge 5$), matching Table 3
   ($n = 5$), Table 4 ($n = 6$), and the Hasse diagram (`ExtBCK.le_iff`, `ExtBCK.isMax_pred_last`,
   `ExtBCK.isMax_last`, `ExtBCK.incomp_pred_last_last`).
-/

public section

namespace Papers.arxiv_2306_12426

open SubtractiveBCKAlgebra

/-! ### Arithmetic Lemmas for `linearMulNat` and Lemma 1 (`LinearBCK`) -/

theorem linearMulNat_le_left (x y : ℕ) : linearMulNat x y ≤ x := by
  rw [linearMulNat_def]
  split_ifs <;> omega

@[simp] theorem linearMulNat_zero (x : ℕ) : linearMulNat x 0 = x := by
  rw [linearMulNat_def]
  split_ifs <;> omega

@[simp] theorem zero_linearMulNat (x : ℕ) : linearMulNat 0 x = 0 := by
  rw [linearMulNat_def]
  split_ifs <;> omega

theorem linearMulNat_eq_zero_iff (x y : ℕ) : linearMulNat x y = 0 ↔ x ≤ y := by
  rw [linearMulNat_def]
  by_cases h1 : x ≤ y
  · simp [h1]
  · by_cases h2 : y = 0
    · simp [h2]
    · by_cases h3 : x = y + 1
      · simp [h2, h3]
      · simp [h1, h2, h3]
        omega

theorem linearMulNat_of_gt_succ {x y : ℕ} (hy : 0 < y) (hxy : y + 1 < x) :
    linearMulNat x y = x - y - 1 := by
  rw [linearMulNat_def]
  split_ifs <;> omega

theorem linearMulNat_succ_self {y : ℕ} (hy : 0 < y) :
    linearMulNat (y + 1) y = 1 := by
  rw [linearMulNat_def]
  split_ifs <;> omega

private theorem linearMulNat_axiom2 (x y : ℕ) :
    linearMulNat (linearMulNat x (linearMulNat x y)) y = 0 := by
  rw [linearMulNat_eq_zero_iff]
  rcases le_or_gt x y with hxy | hyx
  · rw [(linearMulNat_eq_zero_iff x y).mpr hxy, linearMulNat_zero]
    exact hxy
  · by_cases hy0 : y = 0
    · subst hy0; rw [linearMulNat_zero, (linearMulNat_eq_zero_iff x x).mpr le_rfl]
    · by_cases hsucc : x = y + 1
      · subst hsucc
        have h1 : linearMulNat (y + 1) y = 1 := linearMulNat_succ_self (by omega)
        rw [h1]
        by_cases hy1 : y = 1
        · subst hy1; rw [linearMulNat_succ_self (by omega)]
        · rw [linearMulNat_of_gt_succ (by omega) (by omega)]; omega
      · have h1 : linearMulNat x y = x - y - 1 := linearMulNat_of_gt_succ (by omega) (by omega)
        rw [h1, linearMulNat_of_gt_succ (by omega) (by omega)]
        omega

private theorem linearMulNat_axiom1 (x y z : ℕ) :
    linearMulNat (linearMulNat (linearMulNat x y) (linearMulNat z y)) (linearMulNat x z) = 0 := by
  rw [linearMulNat_eq_zero_iff]
  by_cases hxy : x ≤ y
  · rw [(linearMulNat_eq_zero_iff x y).mpr hxy, zero_linearMulNat]
    exact Nat.zero_le _
  · by_cases hy0 : y = 0
    · subst hy0; rw [linearMulNat_zero, linearMulNat_zero]
    · by_cases hz0 : z = 0
      · subst hz0
        rw [zero_linearMulNat, linearMulNat_zero, linearMulNat_zero]
        exact linearMulNat_le_left x y
      · rcases le_or_gt x z with hxz | hzx
        · have hle : linearMulNat x y ≤ linearMulNat z y := by
            rw [linearMulNat_def, linearMulNat_def]; split_ifs <;> omega
          rw [(linearMulNat_eq_zero_iff _ _).mpr hle]
          exact Nat.zero_le _
        · rcases le_or_gt z y with hzy | hyz
          · rw [(linearMulNat_eq_zero_iff z y).mpr hzy, linearMulNat_zero]
            rw [linearMulNat_def, linearMulNat_def]; split_ifs <;> omega
          · have hxy_val : linearMulNat x y = x - y - 1 :=
              linearMulNat_of_gt_succ (by omega) (by omega)
            rw [hxy_val]
            by_cases hzy1 : z = y + 1
            · subst hzy1
              have hzy_val : linearMulNat (y + 1) y = 1 := linearMulNat_succ_self (by omega)
              rw [hzy_val]
              by_cases hxz1 : x = y + 1 + 1
              · subst hxz1
                have hxz_val : linearMulNat (y + 1 + 1) (y + 1) = 1 :=
                  linearMulNat_succ_self (by omega)
                rw [hxz_val, linearMulNat_def]; split_ifs <;> omega
              · have hxz_val : linearMulNat x (y + 1) = x - (y + 1) - 1 :=
                  linearMulNat_of_gt_succ (by omega) (by omega)
                rw [hxz_val]
                by_cases hx3 : x - y - 1 = 2
                · rw [hx3, linearMulNat_succ_self (by omega)]; omega
                · rw [linearMulNat_of_gt_succ (by omega) (by omega)]; omega
            · have hzy_val : linearMulNat z y = z - y - 1 :=
                linearMulNat_of_gt_succ (by omega) (by omega)
              rw [hzy_val]
              by_cases hxz1 : x = z + 1
              · subst hxz1
                have hxz_val : linearMulNat (z + 1) z = 1 := linearMulNat_succ_self (by omega)
                rw [hxz_val, linearMulNat_def]; split_ifs <;> omega
              · have hxz_val : linearMulNat x z = x - z - 1 :=
                  linearMulNat_of_gt_succ (by omega) (by omega)
                rw [hxz_val, linearMulNat_def]; split_ifs <;> omega

namespace LinearBCK

/-- Equivalence between `LinearBCK n` and `Fin n`. -/
@[expose]
def equivFin (n : ℕ) : LinearBCK n ≃ Fin n where
  toFun := val
  invFun := mk
  left_inv _ := rfl
  right_inv _ := rfl

instance instFintype (n : ℕ) : Fintype (LinearBCK n) :=
  Fintype.ofEquiv (Fin n) (equivFin n).symm

@[simp] theorem card (n : ℕ) : Fintype.card (LinearBCK n) = n := by
  rw [Fintype.card_congr (equivFin n), Fintype.card_fin]

/-- The binary operation $x * y$ on `LinearBCK n`. -/
@[expose]
def mul {n : ℕ} (x y : LinearBCK n) : LinearBCK n :=
  ⟨⟨linearMulNat x.val.1 y.val.1, lt_of_le_of_lt (linearMulNat_le_left _ _) x.val.2⟩⟩

@[simp, grind =] theorem mul_val {n : ℕ} (x y : LinearBCK n) :
    (mul x y).val.1 = linearMulNat x.val.1 y.val.1 := rfl

instance instZero (n : ℕ) [NeZero n] : Zero (LinearBCK n) := ⟨⟨0⟩⟩

instance instLE (n : ℕ) : LE (LinearBCK n) := ⟨fun x y ↦ x.val.1 ≤ y.val.1⟩

/-- For every $n \ge 1$ (`[NeZero n]`), `LinearBCK n` equipped with `mul` and $0$ is a
subtractive BCK-algebra (Lemma 1). -/
instance instSubtractiveBCKAlgebra (n : ℕ) [NeZero n] : SubtractiveBCKAlgebra (LinearBCK n) :=
  ofImaiIseki mul
    (fun x y z ↦ by
      apply LinearBCK.ext; apply Fin.ext
      exact linearMulNat_axiom1 x.val.1 y.val.1 z.val.1)
    (fun x y ↦ by
      apply LinearBCK.ext; apply Fin.ext
      exact linearMulNat_axiom2 x.val.1 y.val.1)
    (fun x ↦ by
      apply LinearBCK.ext; apply Fin.ext
      exact linearMulNat_zero x.val.1)
    (fun x ↦ by
      apply LinearBCK.ext; apply Fin.ext
      exact zero_linearMulNat x.val.1)
    (fun {x y} hxy hyx ↦ by
      apply LinearBCK.ext; apply Fin.ext
      have h1 : x.val.1 ≤ y.val.1 :=
        (linearMulNat_eq_zero_iff x.val.1 y.val.1).mp (congrArg (fun a ↦ a.val.1) hxy)
      have h2 : y.val.1 ≤ x.val.1 :=
        (linearMulNat_eq_zero_iff y.val.1 x.val.1).mp (congrArg (fun a ↦ a.val.1) hyx)
      omega)
    (fun x y ↦ by
      change x.val.1 ≤ y.val.1 ↔ mul x y = ⟨0⟩
      rw [← linearMulNat_eq_zero_iff x.val.1 y.val.1]
      exact ⟨fun h ↦ LinearBCK.ext (Fin.ext h), fun h ↦ congrArg (fun a ↦ a.val.1) h⟩)

/-- The induced BCK order on `LinearBCK n` coincides with the natural order on $\mathbb{N}$. -/
@[simp, grind =] theorem le_iff {n : ℕ} (x y : LinearBCK n) :
    x ≤ y ↔ x.val.1 ≤ y.val.1 := Iff.rfl

/-- `LinearBCK n` is linearly ordered by its induced BCK order. -/
theorem total_le {n : ℕ} (x y : LinearBCK n) : x ≤ y ∨ y ≤ x := by
  simp only [le_iff]
  omega

/-- By Dudek's theorem, coupled BCK-sequences prolong indefinitely in `LinearBCK n`. -/
theorem canProlong {n : ℕ} [NeZero n] (x y : LinearBCK n) : CanProlong x y :=
  canProlong_of_linearOrder total_le x y

end LinearBCK

/-! ### Formalization Note: Literal Piecewise Formula in Lemma 2 (`main.tex:268`) -/

/-- For every $n \ge 4$ (in particular $n \ge 5$ as in Lemma 2 `\label{BCK-Vn}`), the unsplit
piecewise operation `literalExtMul n` printed at `main.tex:268` violates BCK axiom (1) at
$(x, y, z) = (n, 1, n - 1)$:
$((n \cdot 1) \cdot ((n - 1) \cdot 1)) \cdot (n \cdot (n - 1)) = 1 \neq 0$. -/
theorem literalExtMul_fails_axiom1 {n : ℕ} (hn : 4 ≤ n) :
    literalExtMul n
      (literalExtMul n (literalExtMul n n 1) (literalExtMul n (n - 1) 1))
      (literalExtMul n n (n - 1)) ≠ 0 := by
  have h1 : literalExtMul n n 1 = n - 2 := by
    rw [literalExtMul_def]
    rw [ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega),
      ite_eq_left_iff.mpr (by omega)]
    omega
  have h2 : literalExtMul n (n - 1) 1 = n - 3 := by
    rw [literalExtMul_def]
    rw [ite_eq_left_iff.mpr (by omega), linearMulNat_of_gt_succ (by omega) (by omega)]
    omega
  have h3 : literalExtMul n n (n - 1) = 0 := by
    rw [literalExtMul_def]
    rw [ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega),
      ite_eq_left_iff.mpr (by omega)]
    omega
  have h4 : literalExtMul n (n - 2) (n - 3) = 1 := by
    rw [literalExtMul_def]
    rw [ite_eq_left_iff.mpr (by omega), linearMulNat_def]
    split_ifs <;> omega
  have h5 : literalExtMul n 1 0 = 1 := by
    rw [literalExtMul_def]
    rw [ite_eq_left_iff.mpr (by omega)]
    exact linearMulNat_zero 1
  rw [h1, h2, h3, h4, h5]
  decide

/-! ### Repaired Lemma 2: The $(n + 1)$-Element BCK-Algebra $X'_n$ -/

theorem extMulNat_of_lt {n x y : ℕ} (hx : x < n) (hy : y < n) :
    extMulNat n x y = linearMulNat x y := by
  rw [extMulNat_def]
  exact ite_eq_left_iff.mpr fun h ↦ absurd ⟨hx, hy⟩ h

theorem extMulNat_n_left {n y : ℕ} (hn : 3 ≤ n) (hy : y ≤ n) :
    extMulNat n n y =
      if y = 0 then n
      else if y = n - 1 then 1
      else if y = n then 0
      else n - y - 1 := by
  rw [extMulNat_def]; split_ifs <;> omega

theorem extMulNat_n_right {n x : ℕ} (hn : 3 ≤ n) :
    extMulNat n x n = if x = n - 1 then 1 else 0 := by
  rw [extMulNat_def]; split_ifs <;> omega

theorem extMulNat_le {n x y : ℕ} (hn : 1 ≤ n) (hx : x ≤ n) (hy : y ≤ n) :
    extMulNat n x y ≤ n := by
  rw [extMulNat_def]
  split_ifs
  · exact le_trans (linearMulNat_le_left x y) hx
  · omega
  · omega
  · omega
  · omega
  · omega

theorem extMulNat_zero {n x : ℕ} (hn : 2 ≤ n) (hx : x ≤ n) :
    extMulNat n x 0 = x := by
  rw [extMulNat_def]
  split_ifs
  · exact linearMulNat_zero x
  · omega
  · omega
  · omega
  · omega
  · omega

theorem zero_extMulNat {n : ℕ} (hn : 2 ≤ n) (y : ℕ) :
    extMulNat n 0 y = 0 := by
  rw [extMulNat_def]
  split_ifs
  · exact zero_linearMulNat y
  · omega
  · omega
  · omega
  · omega
  · omega

theorem extMulNat_eq_zero_iff {n x y : ℕ} (hn : 3 ≤ n) (hx : x ≤ n) (hy : y ≤ n) :
    extMulNat n x y = 0 ↔ (x < n ∧ y < n ∧ x ≤ y) ∨ (y = n ∧ x ≠ n - 1) := by
  rw [extMulNat_def]
  split_ifs
  · rw [linearMulNat_eq_zero_iff]; omega
  · constructor <;> intro h <;> omega
  · exact ⟨False.elim, fun h ↦ by omega⟩
  · constructor <;> intro h <;> omega
  · exact ⟨False.elim, fun h ↦ by omega⟩
  · constructor <;> intro h <;> omega

private theorem extMulNat_antisymm {n x y : ℕ} (hn : 3 ≤ n) (hx : x ≤ n) (hy : y ≤ n)
    (hxy : extMulNat n x y = 0) (hyx : extMulNat n y x = 0) : x = y := by
  rw [extMulNat_eq_zero_iff hn hx hy] at hxy
  rw [extMulNat_eq_zero_iff hn hy hx] at hyx
  omega

private theorem extMulNat_axiom2 {n x y : ℕ} (hn : 3 ≤ n) (hx : x ≤ n) (hy : y ≤ n) :
    extMulNat n (extMulNat n x (extMulNat n x y)) y = 0 := by
  by_cases hxn : x < n
  · by_cases hyn : y < n
    · have hxy_lt : linearMulNat x y < n := lt_of_le_of_lt (linearMulNat_le_left x y) hxn
      have hxxy_lt : linearMulNat x (linearMulNat x y) < n :=
        lt_of_le_of_lt (linearMulNat_le_left x _) hxn
      rw [extMulNat_of_lt hxn hyn, extMulNat_of_lt hxn hxy_lt, extMulNat_of_lt hxxy_lt hyn]
      exact linearMulNat_axiom2 x y
    · have hy_eq : y = n := by omega
      rw [hy_eq]
      by_cases hx1 : x = n - 1
      · have hxn1 : extMulNat n x n = 1 := by
          rw [extMulNat_n_right hn, ite_eq_left_iff.mpr (fun h ↦ absurd hx1 h)]
        have hinner : extMulNat n (n - 1) 1 = linearMulNat (n - 1) 1 :=
          extMulNat_of_lt (by omega) (by omega)
        rw [hxn1, hx1, hinner]
        have hval : linearMulNat (n - 1) 1 ≤ n - 2 := by
          by_cases hn3 : n = 3
          · subst hn3; rw [linearMulNat_succ_self (by omega)]
          · rw [linearMulNat_of_gt_succ (by omega) (by omega)]; omega
        rw [extMulNat_eq_zero_iff hn (by omega) le_rfl]
        omega
      · have hxn0 : extMulNat n x n = 0 := by
          rw [extMulNat_n_right hn, ite_eq_right_iff.mpr (fun h ↦ absurd h hx1)]
        rw [hxn0, extMulNat_zero (by omega) hx, extMulNat_eq_zero_iff hn hx le_rfl]
        omega
  · have hx_eq : x = n := by omega
    rw [hx_eq]
    by_cases hy0 : y = 0
    · rw [hy0, extMulNat_zero (by omega) le_rfl]
      have hnn : extMulNat n n n = 0 := by rw [extMulNat_n_right hn]; split_ifs <;> omega
      rw [hnn, zero_extMulNat (by omega)]
    · by_cases hy1 : y = n - 1
      · have hny : extMulNat n n y = 1 := by
          rw [extMulNat_n_left hn hy, ite_eq_right_iff.mpr (by omega),
            ite_eq_left_iff.mpr (fun h ↦ absurd hy1 h)]
        have hn1 : extMulNat n n 1 = n - 2 := by
          rw [extMulNat_n_left hn (by omega), ite_eq_right_iff.mpr (by omega),
            ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega)]
          omega
        rw [hny, hn1, extMulNat_eq_zero_iff hn (by omega) hy]
        omega
      · by_cases hyn : y = n
        · have hnn : extMulNat n n n = 0 := by rw [extMulNat_n_right hn]; split_ifs <;> omega
          rw [hyn, hnn, extMulNat_zero (by omega) le_rfl, hnn]
        · have hny : extMulNat n n y = n - y - 1 := by
            rw [extMulNat_n_left hn hy]; simp [hy0, hy1, hyn]
          have hnny : extMulNat n n (n - y - 1) = y := by
            rw [extMulNat_n_left hn (by omega)]; split_ifs <;> omega
          rw [hny, hnny, extMulNat_eq_zero_iff hn (by omega) hy]
          omega

private theorem linearMulNat_le_extMulNat_n_left {n x y : ℕ} (hn : 3 ≤ n) (hx : x < n)
    (hy : y < n) : linearMulNat x y ≤ extMulNat n n y := by
  rw [extMulNat_n_left hn (by omega), linearMulNat_def]
  split_ifs <;> omega

private theorem extMulNat_axiom1_n_pos {n y z : ℕ} (hn : 3 ≤ n) (hy0 : 0 < y) (hyn : y < n)
    (hz0 : 0 < z) (hzn : z < n) :
    linearMulNat (extMulNat n n y) (linearMulNat z y) ≤ extMulNat n n z := by
  by_cases hy1 : y = n - 1
  · have hny : extMulNat n n y = 1 := by rw [extMulNat_n_left hn (by omega)]; split_ifs <;> omega
    rw [hny, (linearMulNat_eq_zero_iff z y).mpr (by omega), linearMulNat_zero,
      extMulNat_n_left hn (by omega)]
    split_ifs <;> omega
  · have hny : extMulNat n n y = n - y - 1 := by
      rw [extMulNat_n_left hn (by omega)]; split_ifs <;> omega
    rw [hny]
    by_cases hz1 : z = n - 1
    · have hnz : extMulNat n n z = 1 := by
        rw [extMulNat_n_left hn (by omega)]; split_ifs <;> omega
      rw [hnz, hz1]
      by_cases hy2 : y = n - 2
      · have hzy_v : linearMulNat (n - 1) y = 1 := by
          rw [show n - 1 = y + 1 by omega, linearMulNat_succ_self hy0]
        rw [hzy_v, linearMulNat_def]; split_ifs <;> omega
      · have hzy_v : linearMulNat (n - 1) y = n - 1 - y - 1 :=
          linearMulNat_of_gt_succ hy0 (by omega)
        rw [hzy_v, linearMulNat_def]; split_ifs <;> omega
    · have hnz : extMulNat n n z = n - z - 1 := by
        rw [extMulNat_n_left hn (by omega)]; split_ifs <;> omega
      rw [hnz]
      rcases le_or_gt z y with hzy | hyz
      · rw [(linearMulNat_eq_zero_iff z y).mpr hzy, linearMulNat_zero]; omega
      · by_cases hzy1 : z = y + 1
        · have hzy_v : linearMulNat z y = 1 := by subst hzy1; exact linearMulNat_succ_self hy0
          rw [hzy_v]
          by_cases hy2 : n - y - 1 = 2
          · rw [hy2, linearMulNat_succ_self (by omega)]; omega
          · rw [linearMulNat_of_gt_succ (by omega) (by omega)]; omega
        · have hzy_v : linearMulNat z y = z - y - 1 :=
            linearMulNat_of_gt_succ hy0 (by omega)
          rw [hzy_v, linearMulNat_of_gt_succ (by omega) (by omega)]
          omega

private theorem extMulNat_axiom1 {n x y z : ℕ} (hn : 3 ≤ n) (hx : x ≤ n) (hy : y ≤ n)
    (hz : z ≤ n) :
    extMulNat n (extMulNat n (extMulNat n x y) (extMulNat n z y)) (extMulNat n x z) = 0 := by
  have hxy_le : extMulNat n x y ≤ n := extMulNat_le (by omega) hx hy
  have hzy_le : extMulNat n z y ≤ n := extMulNat_le (by omega) hz hy
  have hxz_le : extMulNat n x z ≤ n := extMulNat_le (by omega) hx hz
  have h_lhs_le : extMulNat n (extMulNat n x y) (extMulNat n z y) ≤ n :=
    extMulNat_le (by omega) hxy_le hzy_le
  rw [extMulNat_eq_zero_iff hn h_lhs_le hxz_le]
  by_cases hxn : x < n <;> by_cases hyn : y < n <;> by_cases hzn : z < n
  · have h1_lt : linearMulNat x y < n := lt_of_le_of_lt (linearMulNat_le_left x y) hxn
    have h2_lt : linearMulNat z y < n := lt_of_le_of_lt (linearMulNat_le_left z y) hzn
    have h3_lt : linearMulNat x z < n := lt_of_le_of_lt (linearMulNat_le_left x z) hxn
    rw [extMulNat_of_lt hxn hyn, extMulNat_of_lt hzn hyn, extMulNat_of_lt hxn hzn,
      extMulNat_of_lt h1_lt h2_lt]
    left
    exact ⟨lt_of_le_of_lt (linearMulNat_le_left _ _) h1_lt, h3_lt,
      (linearMulNat_eq_zero_iff _ _).mp (linearMulNat_axiom1 x y z)⟩
  · have hzeq : z = n := by omega
    rw [hzeq, extMulNat_of_lt hxn hyn, extMulNat_n_right hn]
    have hle : linearMulNat x y ≤ extMulNat n n y := linearMulNat_le_extMulNat_n_left hn hxn hyn
    have h1_lt : linearMulNat x y < n := lt_of_le_of_lt (linearMulNat_le_left x y) hxn
    by_cases hy0 : y = 0
    · rw [hy0, linearMulNat_zero, extMulNat_zero (by omega) le_rfl, extMulNat_n_right hn]
      split_ifs <;> omega
    · have hny_lt : extMulNat n n y < n := by
        rw [extMulNat_n_left hn (by omega)]; split_ifs <;> omega
      rw [extMulNat_of_lt h1_lt hny_lt, (linearMulNat_eq_zero_iff _ _).mpr hle]
      split_ifs <;> omega
  · have hyeq : y = n := by omega
    rw [hyeq, extMulNat_n_right hn, extMulNat_n_right hn, extMulNat_of_lt hxn hzn]
    split_ifs
    · rw [extMulNat_of_lt (by omega) (by omega), (linearMulNat_eq_zero_iff 1 1).mpr le_rfl]
      left; exact ⟨by omega, lt_of_le_of_lt (linearMulNat_le_left _ _) hxn, Nat.zero_le _⟩
    · rw [extMulNat_zero (by omega) (by omega)]
      left; refine ⟨by omega, lt_of_le_of_lt (linearMulNat_le_left _ _) hxn, ?_⟩
      rw [linearMulNat_def]; split_ifs <;> omega
    · rw [zero_extMulNat (by omega)]
      left; exact ⟨by omega, lt_of_le_of_lt (linearMulNat_le_left _ _) hxn, Nat.zero_le _⟩
    · rw [zero_extMulNat (by omega)]
      left; exact ⟨by omega, lt_of_le_of_lt (linearMulNat_le_left _ _) hxn, Nat.zero_le _⟩
  · have hyeq : y = n := by omega
    have hzeq : z = n := by omega
    rw [hyeq, hzeq, extMulNat_n_right hn, extMulNat_n_right hn]
    split_ifs
    · omega
    · rw [extMulNat_zero (by omega) (by omega)]; omega
    · omega
    · rw [zero_extMulNat (by omega)]; omega
  · have hxeq : x = n := by omega
    rw [hxeq]
    by_cases hy0 : y = 0
    · rw [hy0, extMulNat_zero (by omega) le_rfl, extMulNat_of_lt hzn (by omega), linearMulNat_zero]
      by_cases hz0 : z = 0
      · rw [hz0, extMulNat_zero (by omega) le_rfl]; right; omega
      · have hnz_lt : extMulNat n n z < n := by
          rw [extMulNat_n_left hn (by omega)]; split_ifs <;> omega
        left; exact ⟨hnz_lt, hnz_lt, le_rfl⟩
    · by_cases hz0 : z = 0
      · rw [hz0, zero_extMulNat (by omega), extMulNat_zero (by omega) le_rfl,
          extMulNat_zero (by omega) (extMulNat_le (by omega) le_rfl (by omega))]
        have hny_ne : extMulNat n n y ≠ n - 1 := by
          rw [extMulNat_n_left hn (by omega)]; split_ifs <;> omega
        right; exact ⟨rfl, hny_ne⟩
      · have hny_lt : extMulNat n n y < n := by
          rw [extMulNat_n_left hn (by omega)]; split_ifs <;> omega
        have hnz_lt : extMulNat n n z < n := by
          rw [extMulNat_n_left hn (by omega)]; split_ifs <;> omega
        have hzy_lt : linearMulNat z y < n := lt_of_le_of_lt (linearMulNat_le_left z y) hzn
        rw [extMulNat_of_lt hzn hyn, extMulNat_of_lt hny_lt hzy_lt]
        left
        exact ⟨lt_of_le_of_lt (linearMulNat_le_left _ _) hny_lt, hnz_lt,
          extMulNat_axiom1_n_pos hn (by omega) hyn (by omega) hzn⟩
  · have hxeq : x = n := by omega
    have hzeq : z = n := by omega
    rw [hxeq, hzeq]
    have hself : extMulNat n (extMulNat n n y) (extMulNat n n y) = 0 := by
      have hle := extMulNat_le (by omega) le_rfl (by omega : y ≤ n)
      rw [extMulNat_eq_zero_iff hn hle hle]
      by_cases hy0 : y = 0
      · rw [hy0, extMulNat_zero (by omega) le_rfl]; right; omega
      · have hlt : extMulNat n n y < n := by
          rw [extMulNat_n_left hn (by omega)]; split_ifs <;> omega
        left; exact ⟨hlt, hlt, le_rfl⟩
    have hnn : extMulNat n n n = 0 := by rw [extMulNat_n_right hn]; split_ifs <;> omega
    rw [hself, hnn]; left; omega
  · have hxeq : x = n := by omega
    have hyeq : y = n := by omega
    rw [hxeq, hyeq]
    have hnn : extMulNat n n n = 0 := by rw [extMulNat_n_right hn]; split_ifs <;> omega
    rw [hnn, zero_extMulNat (by omega)]
    by_cases hz0 : z = 0
    · rw [hz0, extMulNat_zero (by omega) le_rfl]; right; omega
    · have hlt : extMulNat n n z < n := by
        rw [extMulNat_n_left hn (by omega)]; split_ifs <;> omega
      left; exact ⟨by omega, hlt, Nat.zero_le _⟩
  · have hxeq : x = n := by omega
    have hyeq : y = n := by omega
    have hzeq : z = n := by omega
    rw [hxeq, hyeq, hzeq]
    have hnn : extMulNat n n n = 0 := by rw [extMulNat_n_right hn]; split_ifs <;> omega
    rw [hnn, zero_extMulNat (by omega)]; left; omega

namespace ExtBCK

/-- Equivalence between `ExtBCK n` and `Fin (n + 1)`. -/
@[expose]
def equivFin (n : ℕ) : ExtBCK n ≃ Fin (n + 1) where
  toFun := val
  invFun := mk
  left_inv _ := rfl
  right_inv _ := rfl

instance instFintype (n : ℕ) : Fintype (ExtBCK n) :=
  Fintype.ofEquiv (Fin (n + 1)) (equivFin n).symm

@[simp] theorem card (n : ℕ) : Fintype.card (ExtBCK n) = n + 1 := by
  rw [Fintype.card_congr (equivFin n), Fintype.card_fin]

/-- The binary operation $x \cdot y$ on `ExtBCK n` for $n \ge 1$. -/
@[expose]
def mul {n : ℕ} (hn : 1 ≤ n) (x y : ExtBCK n) : ExtBCK n :=
  ⟨⟨extMulNat n x.val.1 y.val.1,
    Nat.lt_succ_of_le (extMulNat_le hn (Nat.le_of_lt_succ x.val.2) (Nat.le_of_lt_succ y.val.2))⟩⟩

@[simp, grind =] theorem mul_val {n : ℕ} (hn : 1 ≤ n) (x y : ExtBCK n) :
    (mul hn x y).val.1 = extMulNat n x.val.1 y.val.1 := rfl

instance instZero (n : ℕ) : Zero (ExtBCK n) := ⟨⟨0⟩⟩

instance instLE (n : ℕ) : LE (ExtBCK n) := ⟨fun x y ↦ extMulNat n x.val.1 y.val.1 = 0⟩

/-- For every $n \ge 3$ (in particular $n \ge 5$), `ExtBCK n` equipped with `mul` and $0$ is a
subtractive BCK-algebra of order $n + 1$ (repaired Lemma 2 `\label{BCK-Vn}`). -/
@[expose, instance_reducible]
def instSubtractiveBCKAlgebra (n : ℕ) (hn : 3 ≤ n) : SubtractiveBCKAlgebra (ExtBCK n) :=
  ofImaiIseki (mul (by omega))
    (fun x y z ↦ by
      apply ExtBCK.ext; apply Fin.ext
      exact extMulNat_axiom1 hn (Nat.le_of_lt_succ x.val.2)
        (Nat.le_of_lt_succ y.val.2) (Nat.le_of_lt_succ z.val.2))
    (fun x y ↦ by
      apply ExtBCK.ext; apply Fin.ext
      exact extMulNat_axiom2 hn (Nat.le_of_lt_succ x.val.2) (Nat.le_of_lt_succ y.val.2))
    (fun x ↦ by
      apply ExtBCK.ext; apply Fin.ext
      exact extMulNat_zero (by omega) (Nat.le_of_lt_succ x.val.2))
    (fun x ↦ by
      apply ExtBCK.ext; apply Fin.ext
      exact zero_extMulNat (by omega) x.val.1)
    (fun {x y} hxy hyx ↦ by
      apply ExtBCK.ext; apply Fin.ext
      exact extMulNat_antisymm hn (Nat.le_of_lt_succ x.val.2) (Nat.le_of_lt_succ y.val.2)
        (congrArg (fun a ↦ a.val.1) hxy) (congrArg (fun a ↦ a.val.1) hyx))
    (fun x y ↦ by
      change extMulNat n x.val.1 y.val.1 = 0 ↔ mul (by omega) x y = ⟨0⟩
      exact ⟨fun h ↦ ExtBCK.ext (Fin.ext h), fun h ↦ congrArg (fun a ↦ a.val.1) h⟩)

@[simp] theorem bckSub_inst_val {n : ℕ} (hn : 3 ≤ n) (x y : ExtBCK n) :
    (@bckSub (ExtBCK n) (instSubtractiveBCKAlgebra n hn) x y).val.1 =
      extMulNat n x.val.1 y.val.1 := rfl

theorem le_inst_eq {n : ℕ} (hn : 3 ≤ n) :
    (instSubtractiveBCKAlgebra n hn).toLE = instLE n := rfl

/-- Poset order characterization of `ExtBCK n` matching the Hasse diagram in Lemma 2
(`main.tex:276-293`): $0 < 1 < \dots < n - 2$ is a chain covered by two incomparable maximal
elements $n - 1$ and $n$. -/
theorem le_iff {n : ℕ} (hn : 3 ≤ n) (x y : ExtBCK n) :
    x ≤ y ↔ (x.val.1 < n ∧ y.val.1 < n ∧ x.val.1 ≤ y.val.1) ∨ (y.val.1 = n ∧ x.val.1 ≠ n - 1) :=
  extMulNat_eq_zero_iff hn (Nat.le_of_lt_succ x.val.2) (Nat.le_of_lt_succ y.val.2)

/-- $n - 1$ is maximal in `ExtBCK n` (matching the Hasse diagram in Lemma 2). -/
theorem isMax_pred_last {n : ℕ} (hn : 3 ≤ n) :
    ∀ z : ExtBCK n, (⟨⟨n - 1, by omega⟩⟩ : ExtBCK n) ≤ z → z = ⟨⟨n - 1, by omega⟩⟩ := by
  intro z hz
  rw [le_iff hn] at hz
  apply ExtBCK.ext; apply Fin.ext
  rcases hz with ⟨_, hzn, hle⟩ | ⟨_, hne⟩
  · dsimp only at hle ⊢; omega
  · exact absurd rfl hne

/-- $n$ is maximal in `ExtBCK n` (matching the Hasse diagram in Lemma 2). -/
theorem isMax_last {n : ℕ} (hn : 3 ≤ n) :
    ∀ z : ExtBCK n, (⟨⟨n, by omega⟩⟩ : ExtBCK n) ≤ z → z = ⟨⟨n, by omega⟩⟩ := by
  intro z hz
  rw [le_iff hn] at hz
  apply ExtBCK.ext; apply Fin.ext
  rcases hz with ⟨hnn, _⟩ | ⟨hzn, _⟩
  · dsimp only at hnn; omega
  · exact hzn

/-- $n - 1$ and $n$ are incomparable in `ExtBCK n` (matching the Hasse diagram in Lemma 2). -/
theorem incomp_pred_last_last {n : ℕ} (hn : 3 ≤ n) :
    ¬ ((⟨⟨n - 1, by omega⟩⟩ : ExtBCK n) ≤ ⟨⟨n, by omega⟩⟩) ∧
      ¬ ((⟨⟨n, by omega⟩⟩ : ExtBCK n) ≤ ⟨⟨n - 1, by omega⟩⟩) := by
  rw [le_iff hn, le_iff hn]
  dsimp only
  omega

/-- At $n = 5$, `ExtBCK 5` matches Table 3 (`main.tex:305-315`) and Table 1 entry-by-entry. -/
theorem extBCK_five_eq_table1 (x y : Fin 6) :
    (ExtBCK.mul (n := 5) (by omega) ⟨x⟩ ⟨y⟩).val = table1Mul x y := by
  fin_cases x <;> fin_cases y <;> rfl

/-- At $n = 6$, `ExtBCK 6` matches Table 4 (`main.tex:320-331`), in particular $6 \cdot 5 = 1$
and $5 \cdot 6 = 1$. -/
theorem extBCK_six_table4 :
    (ExtBCK.mul (n := 6) (by omega) ⟨6⟩ ⟨5⟩).val = 1 ∧
      (ExtBCK.mul (n := 6) (by omega) ⟨5⟩ ⟨6⟩).val = 1 ∧
      (ExtBCK.mul (n := 6) (by omega) ⟨6⟩ ⟨1⟩).val = 4 ∧
      (ExtBCK.mul (n := 6) (by omega) ⟨4⟩ ⟨6⟩).val = 0 := by
  decide

end ExtBCK

end Papers.arxiv_2306_12426
