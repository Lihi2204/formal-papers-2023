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

public import Papers.arxiv_2306_12426.ExtAlgebra

/-!
# Variety $\mathbf{V}_m$ Is Not Determined by $x_m = y_m$ (Theorem 2)

This module formalizes Theorem 2 of Denis Zelent, *On Traczyk's BCK-sequences*
(`arXiv:2306.12426`, `main.tex:378-387`):
- `ExtBCK.isNCommutative`: for every $n \ge 5$, `ExtBCK n` belongs to $\mathbf{V}_{n - 2}$.
- `ExtBCK.not_isNCommutative_of_lt` and `ExtBCK.isStrictlyNCommutative`: for every $n \ge 5$,
  `ExtBCK n` does not belong to $\mathbf{V}_m$ for any $m < n - 2$ (witnessed by
  $x_0 = n - 1, x_1 = n - 2$).
- `ExtBCK.bckSeqX_pred_last`, `ExtBCK.bckSeqY_pred_last`, `ExtBCK.bckSeqX_ne_bckSeqY`: for
  $(x, y) = (n - 1, n)$ in `ExtBCK n` ($n \ge 5$), $x_{n - 2} = 1 \neq n - 3 = y_{n - 2}$.
- `variety_not_determined_by_bckSeq_eq`: for every $m \ge 3$, the variety $\mathbf{V}_m$ is not
  determined by the identity $x_m = y_m$.
-/

public section

namespace Papers.arxiv_2306_12426

open SubtractiveBCKAlgebra

namespace ExtBCK

private theorem step_val_of_le {n a b : ℕ} (hn : 5 ≤ n) (ha : a ≤ n) (hb : b ≤ n)
    (hba : (b < n ∧ a < n ∧ b ≤ a) ∨ (a = n ∧ b ≠ n - 1)) :
    extMulNat n a (extMulNat n a b) =
      if b = 0 then 0
      else if a = b then b
      else if a = b + 1 ∧ a < n then max 1 (b - 1)
      else b := by
  rcases hba with ⟨hbn, han, hle⟩ | ⟨rfl, hne⟩
  · have h1 : extMulNat n a b = linearMulNat a b := extMulNat_of_lt han hbn
    have h1_lt : linearMulNat a b < n := lt_of_le_of_lt (linearMulNat_le_left a b) han
    rw [h1, extMulNat_of_lt han h1_lt]
    by_cases hb0 : b = 0
    · subst hb0; rw [linearMulNat_zero, (linearMulNat_eq_zero_iff a a).mpr le_rfl]; simp
    · by_cases hab : a = b
      · subst hab; rw [(linearMulNat_eq_zero_iff a a).mpr le_rfl, linearMulNat_zero]; simp [hb0]
      · by_cases hsucc : a = b + 1
        · subst hsucc
          rw [linearMulNat_succ_self (by omega)]
          have hv2 : linearMulNat (b + 1) 1 = max 1 (b - 1) := by
            by_cases hb1 : b = 1
            · subst hb1; rw [linearMulNat_succ_self (by omega)]; rfl
            · rw [linearMulNat_of_gt_succ (by omega) (by omega)]; omega
          rw [hv2]; split_ifs <;> omega
        · have hv1 : linearMulNat a b = a - b - 1 := linearMulNat_of_gt_succ (by omega) (by omega)
          have hv2 : linearMulNat a (a - b - 1) = b := by
            rw [linearMulNat_of_gt_succ (by omega) (by omega)]; omega
          rw [hv1, hv2]; split_ifs <;> omega
  · by_cases hb0 : b = 0
    · rw [hb0, extMulNat_zero (by omega) le_rfl]
      have hnn : extMulNat a a a = 0 := by rw [extMulNat_n_right (by omega)]; split_ifs <;> omega
      rw [hnn]; simp
    · by_cases hba_eq : b = a
      · rw [hba_eq]
        have hnn : extMulNat a a a = 0 := by rw [extMulNat_n_right (by omega)]; split_ifs <;> omega
        rw [hnn, extMulNat_zero (by omega) le_rfl]
        simp [show a ≠ 0 by omega]
      · have h1 : extMulNat a a b = a - b - 1 := by
          rw [extMulNat_n_left (by omega) hb]; simp [hb0, hne, hba_eq]
        have h2 : extMulNat a a (a - b - 1) = b := by
          rw [extMulNat_n_left (by omega) (by omega)]; split_ifs <;> omega
        rw [h1, h2]
        split_ifs <;> omega

private theorem bckSeq_val_of_succ_eq {n : ℕ} (hn : 5 ≤ n) (b k : ℕ) (hb : b + 1 < n) :
    (@bckSeq (ExtBCK n) (instSubtractiveBCKAlgebra n (by omega))
      ⟨⟨b + 1, by omega⟩⟩ ⟨⟨b, by omega⟩⟩ k).val.1 =
      if b = 0 then (if k = 0 then 1 else 0)
      else if k = 0 then b + 1
      else max 1 (b + 1 - k) := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    match k with
    | 0 => change b + 1 = _; split_ifs <;> omega
    | 1 =>
      change b = _
      by_cases hb0 : b = 0
      · subst hb0; simp
      · simp only [hb0, ↓reduceIte, one_ne_zero]; omega
    | k + 2 =>
      change extMulNat n
        (@bckSeq (ExtBCK n) (instSubtractiveBCKAlgebra n (by omega))
          ⟨⟨b + 1, by omega⟩⟩ ⟨⟨b, by omega⟩⟩ k).val.1
        (extMulNat n
          (@bckSeq (ExtBCK n) (instSubtractiveBCKAlgebra n (by omega))
            ⟨⟨b + 1, by omega⟩⟩ ⟨⟨b, by omega⟩⟩ k).val.1
          (@bckSeq (ExtBCK n) (instSubtractiveBCKAlgebra n (by omega))
            ⟨⟨b + 1, by omega⟩⟩ ⟨⟨b, by omega⟩⟩ (k + 1)).val.1) = _
      rw [ih k (by omega), ih (k + 1) (by omega)]
      by_cases hb0 : b = 0
      · subst hb0
        cases k with
        | zero =>
          simp only [↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false]
          rw [extMulNat_zero (by omega) (by omega), extMulNat_of_lt (by omega) (by omega),
            (linearMulNat_eq_zero_iff 1 1).mpr le_rfl]
          rfl
        | succ k =>
          simp only [↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false, false_and]
          rw [zero_extMulNat (by omega)]
      · simp only [hb0, ↓reduceIte]
        cases k with
        | zero =>
          simp only [↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false]
          have hm1 : max 1 (b + 1 - 1) = b := Nat.max_eq_right (by omega)
          rw [hm1, step_val_of_le hn (a := b + 1) (b := b)
            (by omega) (by omega) (Or.inl ⟨by omega, by omega, by omega⟩)]
          simp [hb0, hb]
        | succ k =>
          simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, false_and]
          rw [show b + 1 - (k + 1) = b - k by omega,
            show b + 1 - (k + 1 + 1) = b - (k + 1) by omega,
            step_val_of_le hn (a := max 1 (b - k)) (b := max 1 (b - (k + 1)))
              (by omega) (by omega) (Or.inl ⟨by omega, by omega, by omega⟩)]
          simp only [Nat.max_def]
          split_ifs <;> omega

/-- For $n \ge 5$, `ExtBCK n` belongs to the variety $\mathbf{V}_{n - 2}$ (`IsNCommutative`). -/
theorem isNCommutative {n : ℕ} (hn : 5 ≤ n) :
    @IsNCommutative (ExtBCK n) (instSubtractiveBCKAlgebra n (by omega)) (n - 2) := by
  intro x₀ x₁ hle
  have hx₀ : x₀.val.1 ≤ n := Nat.le_of_lt_succ x₀.val.2
  have hx₁ : x₁.val.1 ≤ n := Nat.le_of_lt_succ x₁.val.2
  have hle' : (x₁.val.1 < n ∧ x₀.val.1 < n ∧ x₁.val.1 ≤ x₀.val.1) ∨
      (x₀.val.1 = n ∧ x₁.val.1 ≠ n - 1) :=
    (le_iff (by omega) x₁ x₀).mp hle
  by_cases hcase : x₀.val.1 = x₁.val.1 + 1 ∧ x₀.val.1 < n
  · obtain ⟨hsucc, hlt⟩ := hcase
    have hb_lt : x₁.val.1 + 1 < n := by omega
    apply ExtBCK.ext; apply Fin.ext
    rw [show @bckSeq (ExtBCK n) (instSubtractiveBCKAlgebra n (by omega)) x₀ x₁ (n - 2) =
        @bckSeq (ExtBCK n) (instSubtractiveBCKAlgebra n (by omega))
          ⟨⟨x₁.val.1 + 1, by omega⟩⟩ ⟨⟨x₁.val.1, by omega⟩⟩ (n - 2) by
      congr 1; apply ExtBCK.ext; apply Fin.ext; exact hsucc,
      show @bckSeq (ExtBCK n) (instSubtractiveBCKAlgebra n (by omega)) x₀ x₁ (n - 2 + 1) =
        @bckSeq (ExtBCK n) (instSubtractiveBCKAlgebra n (by omega))
          ⟨⟨x₁.val.1 + 1, by omega⟩⟩ ⟨⟨x₁.val.1, by omega⟩⟩ (n - 2 + 1) by
      congr 1; apply ExtBCK.ext; apply Fin.ext; exact hsucc]
    rw [bckSeq_val_of_succ_eq hn x₁.val.1 (n - 2) hb_lt,
      bckSeq_val_of_succ_eq hn x₁.val.1 (n - 2 + 1) hb_lt]
    by_cases hx10 : x₁.val.1 = 0
    · simp [hx10, show n - 2 ≠ 0 by omega]
    · simp only [hx10, ↓reduceIte, show n - 2 ≠ 0 by omega, show n - 2 + 1 ≠ 0 by omega]
      omega
  · have h12 : @bckSeq (ExtBCK n) (instSubtractiveBCKAlgebra n (by omega)) x₀ x₁ 1 =
        @bckSeq (ExtBCK n) (instSubtractiveBCKAlgebra n (by omega)) x₀ x₁ 2 := by
      apply ExtBCK.ext; apply Fin.ext
      change x₁.val.1 = extMulNat n x₀.val.1 (extMulNat n x₀.val.1 x₁.val.1)
      rw [step_val_of_le hn hx₀ hx₁ hle']
      split_ifs <;> omega
    exact @bckSeq_eq_succ_of_le (ExtBCK n) (instSubtractiveBCKAlgebra n (by omega))
      x₀ x₁ 1 (n - 2) (by omega) h12

/-- For $n \ge 5$, `ExtBCK n` does NOT belong to $\mathbf{V}_m$ for any $m < n - 2$
(taking $x_0 = n - 1, x_1 = n - 2$ yields $x_m = n - 1 - m > n - 2 - m = x_{m+1}$). -/
theorem not_isNCommutative_of_lt {n m : ℕ} (hn : 5 ≤ n) (hm : m < n - 2) :
    ¬ @IsNCommutative (ExtBCK n) (instSubtractiveBCKAlgebra n (by omega)) m := by
  intro h
  have hle : (⟨⟨n - 2, by omega⟩⟩ : ExtBCK n) ≤ ⟨⟨n - 1, by omega⟩⟩ := by
    rw [le_iff (by omega)]; dsimp only; omega
  have heq := congrArg (fun a : ExtBCK n ↦ a.val.1)
    (h ⟨⟨n - 1, by omega⟩⟩ ⟨⟨n - 2, by omega⟩⟩ hle)
  have hseq : ∀ k, (@bckSeq (ExtBCK n) (instSubtractiveBCKAlgebra n (by omega))
      ⟨⟨n - 1, by omega⟩⟩ ⟨⟨n - 2, by omega⟩⟩ k).val.1 =
      if k = 0 then n - 1 else max 1 (n - 1 - k) := by
    intro k
    have hsub : (⟨⟨n - 1, by omega⟩⟩ : ExtBCK n) = ⟨⟨(n - 2) + 1, by omega⟩⟩ := by
      apply ExtBCK.ext; apply Fin.ext; dsimp; omega
    rw [hsub, bckSeq_val_of_succ_eq hn (n - 2) k (by omega)]
    split_ifs <;> omega
  rw [hseq m, hseq (m + 1)] at heq
  split_ifs at heq <;> omega

/-- For $n \ge 5$, `ExtBCK n` is strictly $(n - 2)$-commutative. -/
theorem isStrictlyNCommutative {n : ℕ} (hn : 5 ≤ n) :
    @IsStrictlyNCommutative (ExtBCK n) (instSubtractiveBCKAlgebra n (by omega)) (n - 2) :=
  ⟨isNCommutative hn, fun _ hm ↦ not_isNCommutative_of_lt hn hm⟩

/-- Exact formula for $x_{n-2} = 1$ initiated by $(x, y) = (n - 1, n)$ in `ExtBCK n`
($n \ge 5$). -/
theorem bckSeqX_pred_last {n : ℕ} (hn : 5 ≤ n) :
    (@bckSeqX (ExtBCK n) (instSubtractiveBCKAlgebra n (by omega))
      ⟨⟨n - 1, by omega⟩⟩ ⟨⟨n, by omega⟩⟩ (n - 2)).val.1 = 1 := by
  have hx1 : @bckSub (ExtBCK n) (instSubtractiveBCKAlgebra n (by omega)) ⟨⟨n, by omega⟩⟩
      (@bckSub (ExtBCK n) (instSubtractiveBCKAlgebra n (by omega))
        ⟨⟨n, by omega⟩⟩ ⟨⟨n - 1, by omega⟩⟩) = ⟨⟨n - 2, by omega⟩⟩ := by
    apply ExtBCK.ext; apply Fin.ext
    change extMulNat n n (extMulNat n n (n - 1)) = n - 2
    have h1 : extMulNat n n (n - 1) = 1 := by
      rw [extMulNat_n_left (by omega) (by omega), ite_eq_right_iff.mpr (by omega),
        ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
    rw [h1, extMulNat_n_left (by omega) (by omega), ite_eq_right_iff.mpr (by omega),
      ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega)]
    omega
  change (@bckSeq (ExtBCK n) (instSubtractiveBCKAlgebra n (by omega)) ⟨⟨n - 1, by omega⟩⟩
    (@bckSub (ExtBCK n) (instSubtractiveBCKAlgebra n (by omega)) ⟨⟨n, by omega⟩⟩
      (@bckSub (ExtBCK n) (instSubtractiveBCKAlgebra n (by omega))
        ⟨⟨n, by omega⟩⟩ ⟨⟨n - 1, by omega⟩⟩)) (n - 2)).val.1 = 1
  rw [hx1]
  have hsub : (⟨⟨n - 1, by omega⟩⟩ : ExtBCK n) = ⟨⟨(n - 2) + 1, by omega⟩⟩ := by
    apply ExtBCK.ext; apply Fin.ext; dsimp; omega
  rw [hsub, bckSeq_val_of_succ_eq hn (n - 2) (n - 2) (by omega)]
  simp only [show n - 2 ≠ 0 by omega, ↓reduceIte]
  omega

/-- Exact formula for $y_k = n - 3$ ($k \ge 1$) initiated by $(x, y) = (n - 1, n)$ in `ExtBCK n`
($n \ge 5$). -/
theorem bckSeqY_pred_last {n k : ℕ} (hn : 5 ≤ n) (hk : 1 ≤ k) :
    (@bckSeqY (ExtBCK n) (instSubtractiveBCKAlgebra n (by omega))
      ⟨⟨n - 1, by omega⟩⟩ ⟨⟨n, by omega⟩⟩ k).val.1 = n - 3 := by
  have hy1 : @bckSeqY (ExtBCK n) (instSubtractiveBCKAlgebra n (by omega))
      ⟨⟨n - 1, by omega⟩⟩ ⟨⟨n, by omega⟩⟩ 1 = ⟨⟨n - 3, by omega⟩⟩ := by
    apply ExtBCK.ext; apply Fin.ext
    change extMulNat n (n - 1) (extMulNat n (n - 1) n) = n - 3
    have h1 : extMulNat n (n - 1) n = 1 := by
      rw [extMulNat_n_right (by omega)]; split_ifs <;> omega
    rw [h1, extMulNat_of_lt (by omega) (by omega), linearMulNat_of_gt_succ (by omega) (by omega)]
    omega
  have hy12 : @bckSeqY (ExtBCK n) (instSubtractiveBCKAlgebra n (by omega))
      ⟨⟨n - 1, by omega⟩⟩ ⟨⟨n, by omega⟩⟩ 1 =
      @bckSeqY (ExtBCK n) (instSubtractiveBCKAlgebra n (by omega))
        ⟨⟨n - 1, by omega⟩⟩ ⟨⟨n, by omega⟩⟩ 2 := by
    rw [@bckSeqY_add_two (ExtBCK n) (instSubtractiveBCKAlgebra n (by omega)),
      @bckSeqY_zero (ExtBCK n) (instSubtractiveBCKAlgebra n (by omega)), hy1]
    apply ExtBCK.ext; apply Fin.ext
    change n - 3 = extMulNat n n (extMulNat n n (n - 3))
    have hif1 : extMulNat n n (n - 3) = 2 := by
      rw [extMulNat_n_left (by omega) (by omega)]; split_ifs <;> omega
    have hif2 : extMulNat n n 2 = n - 3 := by
      rw [extMulNat_n_left (by omega) (by omega), ite_eq_right_iff.mpr (by omega),
        ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega)]
      omega
    rw [hif1, hif2]
  have hstab := @bckSeq_eq_of_eq_succ (ExtBCK n) (instSubtractiveBCKAlgebra n (by omega))
    ⟨⟨n, by omega⟩⟩
    (@bckSub (ExtBCK n) (instSubtractiveBCKAlgebra n (by omega)) ⟨⟨n - 1, by omega⟩⟩
      (@bckSub (ExtBCK n) (instSubtractiveBCKAlgebra n (by omega))
        ⟨⟨n - 1, by omega⟩⟩ ⟨⟨n, by omega⟩⟩))
    1 hy12 k hk
  change (@bckSeq (ExtBCK n) (instSubtractiveBCKAlgebra n (by omega)) ⟨⟨n, by omega⟩⟩
    (@bckSub (ExtBCK n) (instSubtractiveBCKAlgebra n (by omega)) ⟨⟨n - 1, by omega⟩⟩
      (@bckSub (ExtBCK n) (instSubtractiveBCKAlgebra n (by omega))
        ⟨⟨n - 1, by omega⟩⟩ ⟨⟨n, by omega⟩⟩)) k).val.1 = n - 3
  rw [hstab]
  exact congrArg (fun a : ExtBCK n ↦ a.val.1) hy1

/-- In `ExtBCK n` ($n \ge 5$), $x_{n - 2} \ne y_{n - 2}$ for $(x, y) = (n - 1, n)$. -/
theorem bckSeqX_ne_bckSeqY {n : ℕ} (hn : 5 ≤ n) :
    @bckSeqX (ExtBCK n) (instSubtractiveBCKAlgebra n (by omega))
      ⟨⟨n - 1, by omega⟩⟩ ⟨⟨n, by omega⟩⟩ (n - 2) ≠
    @bckSeqY (ExtBCK n) (instSubtractiveBCKAlgebra n (by omega))
      ⟨⟨n - 1, by omega⟩⟩ ⟨⟨n, by omega⟩⟩ (n - 2) := by
  intro h
  have hval := congrArg (fun a : ExtBCK n ↦ a.val.1) h
  rw [bckSeqX_pred_last hn, bckSeqY_pred_last hn (by omega)] at hval
  omega

end ExtBCK

/-! ### Theorem 2 of `arXiv:2306.12426` -/

/-- For every $m \ge 3$, the variety $\mathbf{V}_m$ of $m$-commutative subtractive BCK-algebras
is not determined by the identity $x_m = y_m$: there exists a finite subtractive BCK-algebra of
order $m + 3$ (`ExtBCK (m + 2)`) that belongs strictly to $\mathbf{V}_m$ yet admits elements
$x, y$ with $x_m \neq y_m$. -/
theorem variety_not_determined_by_bckSeq_eq {m : ℕ} (hm : 3 ≤ m) :
    ∃ (X : Type) (_ : Fintype X) (_ : SubtractiveBCKAlgebra X),
      Fintype.card X = m + 3 ∧
      IsStrictlyNCommutative X m ∧
      ∃ x y : X, bckSeqX x y m ≠ bckSeqY x y m := by
  let n := m + 2
  have hn : 5 ≤ n := by omega
  refine ⟨ExtBCK n, inferInstance, ExtBCK.instSubtractiveBCKAlgebra n (by omega), ?_, ?_, ?_⟩
  · rw [ExtBCK.card]
  · have hstrict := ExtBCK.isStrictlyNCommutative hn
    rwa [show n - 2 = m by omega] at hstrict
  · refine ⟨⟨⟨n - 1, by omega⟩⟩, ⟨⟨n, by omega⟩⟩, ?_⟩
    have hne := ExtBCK.bckSeqX_ne_bckSeqY hn
    rwa [show n - 2 = m by omega] at hne

end Papers.arxiv_2306_12426
