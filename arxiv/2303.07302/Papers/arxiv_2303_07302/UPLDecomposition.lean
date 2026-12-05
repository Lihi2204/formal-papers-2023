module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Timothée Goubault de Brugière, Simon
   Martiel, "Shallower CNOT circuits on realistic quantum hardware", arXiv:2303.07302,
   https://arxiv.org/abs/2303.07302. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_07302.Defs

import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Tuned `UPL` Decomposition and North-West Triangular Closure

This module formalizes the `A = U P L` decomposition (Section 2.2, `main.tex:211-221`, and
Algorithm 2 `PseudoCode_LU`, `main.tex:662-717`) and the stability of north-west triangular
and block north-west triangular matrices under left multiplication by (block) upper triangular
matrices.

## Main definitions

- `permMatrix`: permutation matrix `P` over `ZMod 2` with `P i j = 1 ↔ j = π i`.

## Main results

- `exists_upl_decomposition`: every invertible `A ∈ GL_n(F_2)` factors as `U * permMatrix π * L`
  with `U` unit upper triangular and `L` unit lower triangular (Algorithm 2).
- `exists_upw_decomposition`: every invertible `A ∈ GL_n(F_2)` factors as
  `(U * permMatrix π') * W` with `U` unit upper triangular and `W` unit north-west triangular.
- `isUnitNWTriangular_mul_left` and `isBlockNWTriangular_mul_left`: left multiplication by a
  (block) upper triangular matrix preserves (block) north-west triangularity.
-/

public section

namespace Papers.arxiv_2303_07302

/-! ## Permutation Matrices and Triangularity Closure -/

/-- The permutation matrix `P` over `ZMod 2` with `P i j = 1 ↔ j = π i`
(matching `main.tex:227`: row `i` has label `j` iff `P[i, j] = 1`). -/
def permMatrix {n : ℕ} (π : Equiv.Perm (Fin n)) : Matrix (Fin n) (Fin n) (ZMod 2) :=
  Matrix.of fun i j ↦ if j = π i then 1 else 0

theorem permMatrix_apply {n : ℕ} (π : Equiv.Perm (Fin n)) (i j : Fin n) :
    permMatrix π i j = if j = π i then 1 else 0 := by
  rfl

theorem mul_permMatrix_apply {n : ℕ} {α : Type*} (M : Matrix α (Fin n) (ZMod 2))
    (π : Equiv.Perm (Fin n)) (r : α) (c : Fin n) :
    (M * permMatrix π) r c = M r (π.symm c) := by
  simp only [Matrix.mul_apply, permMatrix_apply]
  rw [Finset.sum_eq_single (π.symm c)]
  · simp
  · intro k _ hk
    have hne : c ≠ π k := fun heq ↦ hk (by simpa using congrArg π.symm heq.symm)
    simp [hne]
  · intro h
    exact absurd (Finset.mem_univ _) h

theorem permMatrix_mul_apply {n : ℕ} {α : Type*} (π : Equiv.Perm (Fin n))
    (M : Matrix (Fin n) α (ZMod 2)) (r : Fin n) (c : α) :
    (permMatrix π * M) r c = M (π r) c := by
  simp only [Matrix.mul_apply, permMatrix_apply]
  rw [Finset.sum_eq_single (π r)]
  · simp
  · intro k _ hk
    simp [hk]
  · intro h
    exact absurd (Finset.mem_univ _) h

theorem permMatrix_mul_symm {n : ℕ} (π : Equiv.Perm (Fin n)) :
    permMatrix π * permMatrix π.symm = 1 := by
  ext i j
  rw [permMatrix_mul_apply, permMatrix_apply, Matrix.one_apply]
  by_cases h : i = j
  · subst h; simp
  · have hne : j ≠ i := Ne.symm h
    simp [h, hne]

theorem permMatrix_mul_exchangeMatrix {n : ℕ} (π : Equiv.Perm (Fin n)) :
    permMatrix π * exchangeMatrix n = permMatrix (π.trans Fin.revPerm) := by
  ext i j
  rw [mul_exchangeMatrix_apply, permMatrix_apply, permMatrix_apply]
  have hiff : j.rev = π i ↔ j = (π i).rev := by
    constructor
    · intro h; simpa using congrArg Fin.rev h
    · intro h; simpa using congrArg Fin.rev h
  simp [Equiv.trans_apply, Fin.revPerm_apply, hiff]

theorem isUnitUpperTriangular_one (n : ℕ) :
    IsUnitUpperTriangular (1 : Matrix (Fin n) (Fin n) (ZMod 2)) := by
  rw [isUnitUpperTriangular_iff]
  refine ⟨fun i j hji ↦ ?_, fun i ↦ by simp⟩
  simp [ne_of_gt hji]

theorem isUnitLowerTriangular_one (n : ℕ) :
    IsUnitLowerTriangular (1 : Matrix (Fin n) (Fin n) (ZMod 2)) := by
  rw [isUnitLowerTriangular_iff]
  refine ⟨fun i j hij ↦ ?_, fun i ↦ by simp⟩
  simp [ne_of_lt hij]

theorem isUnitUpperTriangular_mul {n : ℕ} {U₁ U₂ : Matrix (Fin n) (Fin n) (ZMod 2)}
    (h₁ : IsUnitUpperTriangular U₁) (h₂ : IsUnitUpperTriangular U₂) :
    IsUnitUpperTriangular (U₁ * U₂) := by
  rw [isUnitUpperTriangular_iff] at h₁ h₂ ⊢
  constructor
  · intro i j hji
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    by_cases hki : k < i
    · rw [h₁.1 i k hki, zero_mul]
    · have hjk : j < k := lt_of_lt_of_le hji (not_lt.mp hki)
      rw [h₂.1 k j hjk, mul_zero]
  · intro i
    rw [Matrix.mul_apply, Finset.sum_eq_single i]
    · rw [h₁.2 i, h₂.2 i, mul_one]
    · intro k _ hk
      rcases lt_or_gt_of_ne hk with hki | hik
      · rw [h₁.1 i k hki, zero_mul]
      · rw [h₂.1 k i hik, mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h

theorem isUnitLowerTriangular_mul {n : ℕ} {L₁ L₂ : Matrix (Fin n) (Fin n) (ZMod 2)}
    (h₁ : IsUnitLowerTriangular L₁) (h₂ : IsUnitLowerTriangular L₂) :
    IsUnitLowerTriangular (L₁ * L₂) := by
  rw [isUnitLowerTriangular_iff] at h₁ h₂ ⊢
  constructor
  · intro i j hij
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    by_cases hik : i < k
    · rw [h₁.1 i k hik, zero_mul]
    · have hkj : k < j := lt_of_le_of_lt (not_lt.mp hik) hij
      rw [h₂.1 k j hkj, mul_zero]
  · intro i
    rw [Matrix.mul_apply, Finset.sum_eq_single i]
    · rw [h₁.2 i, h₂.2 i, mul_one]
    · intro k _ hk
      rcases lt_or_gt_of_ne hk with hki | hik
      · rw [h₂.1 k i hki, mul_zero]
      · rw [h₁.1 i k hik, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h

/-- Every unit upper triangular matrix over `ZMod 2` is invertible. -/
theorem isUnit_of_isUnitUpperTriangular {n : ℕ} {U : Matrix (Fin n) (Fin n) (ZMod 2)}
    (hU : IsUnitUpperTriangular U) : IsUnit U := by
  rw [isUnitUpperTriangular_iff] at hU
  rw [Matrix.isUnit_iff_isUnit_det]
  have hbt : U.BlockTriangular id := fun i j hji ↦ hU.1 i j hji
  rw [Matrix.det_of_isUpperTriangular hbt]
  have hprod : ∏ i : Fin n, U i i = 1 := Finset.prod_eq_one fun i _ ↦ hU.2 i
  rw [hprod]
  exact isUnit_one

/-- `exchangeMatrix n * L` is unit north-west triangular whenever `L` is unit lower triangular. -/
theorem isUnitNWTriangular_of_lower {n : ℕ} {L : Matrix (Fin n) (Fin n) (ZMod 2)}
    (hL : IsUnitLowerTriangular L) : IsUnitNWTriangular (exchangeMatrix n * L) := by
  rw [isUnitLowerTriangular_iff] at hL
  rw [isUnitNWTriangular_iff]
  constructor
  · intro i j hij
    rw [exchangeMatrix_mul_apply]
    apply hL.1
    rw [Fin.lt_def, Fin.val_rev]
    omega
  · intro i
    rw [exchangeMatrix_mul_apply]
    exact hL.2 i.rev

/-- Left multiplication by a unit upper triangular matrix preserves unit north-west triangularity
(`main.tex:216`). -/
theorem isUnitNWTriangular_mul_left {n : ℕ} {U W : Matrix (Fin n) (Fin n) (ZMod 2)}
    (hU : IsUnitUpperTriangular U) (hW : IsUnitNWTriangular W) :
    IsUnitNWTriangular (U * W) := by
  rw [isUnitUpperTriangular_iff] at hU
  rw [isUnitNWTriangular_iff] at hW ⊢
  constructor
  · intro i j hij
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    by_cases hki : k < i
    · rw [hU.1 i k hki, zero_mul]
    · have hik : i.val ≤ k.val := not_lt.mp hki
      rw [hW.1 k j (by omega), mul_zero]
  · intro i
    rw [Matrix.mul_apply, Finset.sum_eq_single i]
    · rw [hU.2 i, hW.2 i, one_mul]
    · intro k _ hk
      rcases lt_or_gt_of_ne hk with hki | hik
      · rw [hU.1 i k hki, zero_mul]
      · have hgt : n - 1 < k.val + i.rev.val := by
          rw [Fin.val_rev]
          have := i.isLt
          rw [Fin.lt_def] at hik
          omega
        rw [hW.1 k i.rev hgt, mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h

/-- Every unit north-west triangular matrix over `ZMod 2` is invertible. -/
theorem isUnit_of_isUnitNWTriangular {n : ℕ} {W : Matrix (Fin n) (Fin n) (ZMod 2)}
    (hW : IsUnitNWTriangular W) : IsUnit W := by
  rw [isUnitNWTriangular_iff] at hW
  have hL : IsUnitLowerTriangular (exchangeMatrix n * W) := by
    rw [isUnitLowerTriangular_iff]
    constructor
    · intro i j hij
      rw [exchangeMatrix_mul_apply]
      apply hW.1
      rw [Fin.val_rev]
      rw [Fin.lt_def] at hij
      have := i.isLt
      omega
    · intro i
      rw [exchangeMatrix_mul_apply]
      simpa using hW.2 i.rev
  rw [isUnitLowerTriangular_iff] at hL
  have hU : IsUnitUpperTriangular (exchangeMatrix n * W).transpose := by
    rw [isUnitUpperTriangular_iff]
    exact ⟨fun i j hji ↦ hL.1 j i hji, fun i ↦ hL.2 i⟩
  have hdetU : IsUnit (exchangeMatrix n * W).transpose.det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_of_isUnitUpperTriangular hU)
  rw [Matrix.det_transpose] at hdetU
  have hunit_J : IsUnit (exchangeMatrix n) :=
    ⟨⟨exchangeMatrix n, exchangeMatrix n, exchangeMatrix_mul_self n, exchangeMatrix_mul_self n⟩,
      rfl⟩
  have hunit_JW : IsUnit (exchangeMatrix n * W) := (Matrix.isUnit_iff_isUnit_det _).mpr hdetU
  have heq : W = exchangeMatrix n * (exchangeMatrix n * W) := by
    rw [← Matrix.mul_assoc, exchangeMatrix_mul_self, one_mul]
  rw [heq]
  exact hunit_J.mul hunit_JW

/-- Left multiplication by a block upper triangular matrix preserves block north-west triangularity
(`main.tex:431`). -/
theorem isBlockNWTriangular_mul_left {m p : ℕ}
    {U W : Matrix (Fin m × Fin p) (Fin m × Fin p) (ZMod 2)}
    (hU : IsBlockUpperTriangular U) (hW : IsBlockNWTriangular W) :
    IsBlockNWTriangular (U * W) := by
  rw [isBlockUpperTriangular_iff] at hU
  rw [isBlockNWTriangular_iff] at hW ⊢
  constructor
  · intro i j hij a b
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    refine Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun c _ ↦ ?_
    by_cases hki : k < i
    · rw [hU.1 i k hki a c, zero_mul]
    · have hik : i.val ≤ k.val := not_lt.mp hki
      rw [hW.1 k j (by omega) c b, mul_zero]
  · intro i
    have hblk : (Matrix.of fun a b : Fin p ↦ (U * W) (i, a) (i.rev, b)) =
        (Matrix.of fun a c : Fin p ↦ U (i, a) (i, c)) *
        (Matrix.of fun c b : Fin p ↦ W (i, c) (i.rev, b)) := by
      ext a b
      simp only [Matrix.of_apply, Matrix.mul_apply, Fintype.sum_prod_type]
      apply Finset.sum_eq_single i
      · intro k _ hk
        refine Finset.sum_eq_zero fun c _ ↦ ?_
        rcases lt_or_gt_of_ne hk with hki | hik
        · rw [hU.1 i k hki a c, zero_mul]
        · have hgt : m - 1 < k.val + i.rev.val := by
            rw [Fin.val_rev]
            rw [Fin.lt_def] at hik
            have := i.isLt
            omega
          rw [hW.1 k i.rev hgt c b, mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hblk]
    exact (hU.2 i).mul (hW.2 i)

private theorem val_finProdFinEquiv {m p : ℕ} (i : Fin m) (a : Fin p) :
    (finProdFinEquiv (i, a)).val = i.val * p + a.val := by
  change a.val + p * i.val = i.val * p + a.val
  ac_rfl

/-- Reindexing a unit north-west triangular matrix on `Fin (m * p)` via `finProdFinEquiv` yields
a block north-west triangular matrix on `Fin m × Fin p`. -/
theorem isBlockNWTriangular_of_unitNWTriangular {m p : ℕ}
    {W : Matrix (Fin (m * p)) (Fin (m * p)) (ZMod 2)} (hW : IsUnitNWTriangular W) :
    IsBlockNWTriangular (W.submatrix finProdFinEquiv finProdFinEquiv) := by
  rw [isUnitNWTriangular_iff] at hW
  rw [isBlockNWTriangular_iff]
  constructor
  · intro i j hij a b
    simp only [Matrix.submatrix_apply]
    apply hW.1
    rw [val_finProdFinEquiv, val_finProdFinEquiv]
    have hsum : m * p ≤ i.val * p + j.val * p := by
      have hge : m ≤ i.val + j.val := by omega
      calc m * p ≤ (i.val + j.val) * p := Nat.mul_le_mul_right p hge
        _ = i.val * p + j.val * p := Nat.add_mul ..
    have hp : 0 < p := Nat.pos_of_ne_zero (by intro h0; subst h0; exact Fin.elim0 a)
    have hmp : 0 < m * p :=
      Nat.mul_pos (Nat.pos_of_ne_zero fun h0 ↦ by subst h0; exact Fin.elim0 i) hp
    omega
  · intro i
    have hsub_nw : IsUnitNWTriangular
        (Matrix.of fun a b : Fin p ↦ W (finProdFinEquiv (i, a)) (finProdFinEquiv (i.rev, b))) := by
      have hsum_i : i.val + i.rev.val = m - 1 := by
        rw [Fin.val_rev]; have := i.isLt; omega
      have hbase : i.val * p + i.rev.val * p = m * p - p := by
        calc i.val * p + i.rev.val * p
            = (i.val + i.rev.val) * p := (Nat.add_mul ..).symm
          _ = (m - 1) * p := by rw [hsum_i]
          _ = m * p - 1 * p := Nat.sub_mul m 1 p
          _ = m * p - p := by rw [one_mul]
      rw [isUnitNWTriangular_iff]
      constructor
      · intro a b hab
        simp only [Matrix.of_apply]
        apply hW.1
        rw [val_finProdFinEquiv, val_finProdFinEquiv]
        have hp : 1 ≤ p := Nat.succ_le_of_lt (Nat.pos_of_ne_zero fun h0 ↦ by
          subst h0; exact Fin.elim0 a)
        have hmp : p ≤ m * p := Nat.le_mul_of_pos_left p (Nat.pos_of_ne_zero fun h0 ↦ by
          subst h0; exact Fin.elim0 i)
        omega
      · intro a
        simp only [Matrix.of_apply]
        have hrev : finProdFinEquiv (i.rev, a.rev) = (finProdFinEquiv (i, a)).rev := by
          ext
          rw [val_finProdFinEquiv, Fin.val_rev (finProdFinEquiv (i, a)),
            val_finProdFinEquiv, Fin.val_rev a]
          have hmul : i.rev.val * p = m * p - p - i.val * p := by omega
          have hp : 1 ≤ p := Nat.succ_le_of_lt (Nat.pos_of_ne_zero fun h0 ↦ by
            subst h0; exact Fin.elim0 a)
          have hmp : p ≤ m * p := Nat.le_mul_of_pos_left p (Nat.pos_of_ne_zero fun h0 ↦ by
            subst h0; exact Fin.elim0 i)
          have ha := a.isLt
          have hia := (finProdFinEquiv (i, a)).isLt
          rw [val_finProdFinEquiv] at hia
          omega
        rw [hrev]
        exact hW.2 (finProdFinEquiv (i, a))
    exact isUnit_of_isUnitNWTriangular hsub_nw

/-! ## Algorithm 2 (`PseudoCode_LU`): `A = U P L` Decomposition -/

private theorem zmod2_add_self (x : ZMod 2) : x + x = 0 := by
  fin_cases x <;> decide

private theorem zmod2_eq_one_of_ne_zero {x : ZMod 2} (hx : x ≠ 0) : x = 1 := by
  fin_cases x
  · exact absurd rfl hx
  · rfl

private def succAboveSumEquiv {n : ℕ} (p : Fin (n + 1)) : Fin n ⊕ Unit ≃ Fin (n + 1) where
  toFun := Sum.elim p.succAbove (fun _ ↦ p)
  invFun := fun x ↦ p.succAboveCases (Sum.inr ()) Sum.inl x
  left_inv := by
    rintro (i | ⟨⟩)
    · simp
    · simp
  right_inv := by
    intro x
    induction x using p.succAboveCases with
    | p => simp
    | x => simp

/-- **Algorithm 2 (`PseudoCode_LU`, `main.tex:211-215, 662-717`)**:
every invertible `n × n` matrix `A` over `ZMod 2` decomposes as `A = U * permMatrix π * L`
where `U` is unit upper triangular, `π` is a permutation, and `L` is unit lower triangular. -/
theorem exists_upl_decomposition :
    ∀ {n : ℕ} (A : Matrix (Fin n) (Fin n) (ZMod 2)), IsUnit A →
      ∃ (U L : Matrix (Fin n) (Fin n) (ZMod 2)) (π : Equiv.Perm (Fin n)),
        IsUnitUpperTriangular U ∧ IsUnitLowerTriangular L ∧ A = U * permMatrix π * L
  | 0, A, _ => by
    refine ⟨1, 1, 1, isUnitUpperTriangular_one 0, isUnitLowerTriangular_one 0, ?_⟩
    ext i
    exact Fin.elim0 i
  | n + 1, A, hA => by
    -- Step 1: find the largest pivot row `p` with `A p (Fin.last n) = 1`.
    have hne_col : (Finset.univ.filter fun i : Fin (n + 1) ↦ A i (Fin.last n) = 1).Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      have hzero : ∀ i : Fin (n + 1), A i (Fin.last n) = 0 := by
        intro i
        by_contra hnz
        have h1 : A i (Fin.last n) = 1 := zmod2_eq_one_of_ne_zero hnz
        have hmem : i ∈ Finset.univ.filter fun i : Fin (n + 1) ↦ A i (Fin.last n) = 1 :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ i, h1⟩
        rw [hempty] at hmem
        exact Finset.notMem_empty i hmem
      rcases hA with ⟨u, hu⟩
      have hinv : (u⁻¹ : (Matrix (Fin (n + 1)) (Fin (n + 1)) (ZMod 2))ˣ).val * A = 1 := by
        rw [← hu]; exact u.inv_val
      have h1 : ((u⁻¹ : (Matrix (Fin (n + 1)) (Fin (n + 1)) (ZMod 2))ˣ).val * A)
          (Fin.last n) (Fin.last n) = 1 := by
        rw [hinv]; simp
      rw [Matrix.mul_apply] at h1
      have h0 : ∑ k : Fin (n + 1), (u⁻¹ : _).val (Fin.last n) k * A k (Fin.last n) = 0 :=
        Finset.sum_eq_zero fun k _ ↦ by rw [hzero k, mul_zero]
      rw [h0] at h1
      exact zero_ne_one h1
    let S := Finset.univ.filter fun i : Fin (n + 1) ↦ A i (Fin.last n) = 1
    let p : Fin (n + 1) := S.max' hne_col
    have hp_one : A p (Fin.last n) = 1 := (Finset.mem_filter.mp (Finset.max'_mem S hne_col)).2
    have hp_max : ∀ r : Fin (n + 1), p < r → A r (Fin.last n) = 0 := by
      intro r hr
      by_contra hnz
      have hmem : r ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ r, zmod2_eq_one_of_ne_zero hnz⟩
      exact not_le_of_gt hr (Finset.le_max' S r hmem)
    -- Step 2: unit upper triangular row-clearing involution `EU`.
    let EU : Matrix (Fin (n + 1)) (Fin (n + 1)) (ZMod 2) :=
      Matrix.of fun i j ↦
        if i = j then 1 else if i < p ∧ j = p ∧ A i (Fin.last n) = 1 then 1 else 0
    have hEU_ut : IsUnitUpperTriangular EU := by
      rw [isUnitUpperTriangular_iff]
      refine ⟨fun i j hji ↦ ?_, fun i ↦ by simp [EU]⟩
      simp only [EU, Matrix.of_apply, ne_of_gt hji, ↓reduceIte]
      split_ifs with hc
      · exfalso; exact not_lt_of_gt hji (hc.2.1 ▸ hc.1)
      · rfl
    have hEU_mul_apply : ∀ (M : Matrix (Fin (n + 1)) (Fin (n + 1)) (ZMod 2)) (i j : Fin (n + 1)),
        (EU * M) i j = if i < p ∧ A i (Fin.last n) = 1 then M i j + M p j else M i j := by
      intro M i j
      rw [Matrix.mul_apply]
      by_cases hi : i < p ∧ A i (Fin.last n) = 1
      · simp only [hi, and_self, ↓reduceIte]
        have hip : i ≠ p := ne_of_lt hi.1
        rw [Finset.sum_eq_add i p hip]
        · simp [EU, hi.1, hi.2, hip]
        · intro k _ hk
          simp [EU, Ne.symm hk.1, hk.2]
        · intro h; exact absurd (Finset.mem_univ _) h
        · intro h; exact absurd (Finset.mem_univ _) h
      · simp only [hi, ↓reduceIte]
        rw [Finset.sum_eq_single i]
        · simp [EU]
        · intro k _ hk
          have hfalse : ¬(i < p ∧ k = p ∧ A i (Fin.last n) = 1) := by
            rintro ⟨h1, _, h3⟩; exact hi ⟨h1, h3⟩
          simp [EU, Ne.symm hk, hfalse]
        · intro h; exact absurd (Finset.mem_univ _) h
    have hEU_inv : EU * EU = 1 := by
      ext i j
      rw [hEU_mul_apply]
      by_cases hi : i < p ∧ A i (Fin.last n) = 1
      · simp only [hi, and_self, ↓reduceIte, EU, Matrix.of_apply, Matrix.one_apply]
        have hip : i ≠ p := ne_of_lt hi.1
        by_cases hij : i = j
        · subst hij; simp [Ne.symm hip]
        · by_cases hjp : j = p
          · subst hjp; simp [hij, zmod2_add_self]
          · simp [hij, hjp, Ne.symm hjp]
      · simp only [hi, ↓reduceIte, EU, Matrix.of_apply, Matrix.one_apply]
        have hfalse : ¬(i < p ∧ j = p ∧ A i (Fin.last n) = 1) := by
          rintro ⟨h1, _, h3⟩; exact hi ⟨h1, h3⟩
        simp [hfalse]
    let A₁ := EU * A
    have hA₁_col : ∀ r : Fin (n + 1), A₁ r (Fin.last n) = if r = p then 1 else 0 := by
      intro r
      change (EU * A) r (Fin.last n) = _
      rw [hEU_mul_apply]
      rcases lt_trichotomy r p with hlt | rfl | hgt
      · have hne : r ≠ p := ne_of_lt hlt
        by_cases hr1 : A r (Fin.last n) = 1
        · simp [hlt, hr1, hp_one, hne, zmod2_add_self]
        · have hr0 : A r (Fin.last n) = 0 := by
            by_contra hnz; exact hr1 (zmod2_eq_one_of_ne_zero hnz)
          simp [hlt, hr0, hne]
      · simp [hp_one]
      · have hne : r ≠ p := ne_of_gt hgt
        have hnot : ¬(r < p) := not_lt_of_gt hgt
        simp [hnot, hne, hp_max r hgt]
    -- Step 3: unit lower triangular column-clearing involution `EL`.
    let EL : Matrix (Fin (n + 1)) (Fin (n + 1)) (ZMod 2) :=
      Matrix.of fun i j ↦
        if i = j then 1 else if i = Fin.last n ∧ j < Fin.last n ∧ A₁ p j = 1 then 1 else 0
    have hEL_lt : IsUnitLowerTriangular EL := by
      rw [isUnitLowerTriangular_iff]
      refine ⟨fun i j hij ↦ ?_, fun i ↦ by simp [EL]⟩
      simp only [EL, Matrix.of_apply, ne_of_lt hij, ↓reduceIte]
      split_ifs with hc
      · exfalso; exact not_lt_of_gt hij (hc.1 ▸ hc.2.1)
      · rfl
    have hmul_EL_apply : ∀ (M : Matrix (Fin (n + 1)) (Fin (n + 1)) (ZMod 2)) (i j : Fin (n + 1)),
        (M * EL) i j = if j < Fin.last n ∧ A₁ p j = 1 then M i j + M i (Fin.last n) else M i j := by
      intro M i j
      rw [Matrix.mul_apply]
      by_cases hj : j < Fin.last n ∧ A₁ p j = 1
      · simp only [hj, and_self, ↓reduceIte]
        have hjl : j ≠ Fin.last n := ne_of_lt hj.1
        rw [Finset.sum_eq_add j (Fin.last n) hjl]
        · simp [EL, hj.1, hj.2, Ne.symm hjl]
        · intro k _ hk
          simp [EL, hk.1, hk.2]
        · intro h; exact absurd (Finset.mem_univ _) h
        · intro h; exact absurd (Finset.mem_univ _) h
      · simp only [hj, ↓reduceIte]
        rw [Finset.sum_eq_single j]
        · simp [EL]
        · intro k _ hk
          have hfalse : ¬(k = Fin.last n ∧ j < Fin.last n ∧ A₁ p j = 1) := by
            rintro ⟨_, h2, h3⟩; exact hj ⟨h2, h3⟩
          simp [EL, hk, hfalse]
        · intro h; exact absurd (Finset.mem_univ _) h
    have hEL_inv : EL * EL = 1 := by
      ext i j
      rw [hmul_EL_apply]
      by_cases hj : j < Fin.last n ∧ A₁ p j = 1
      · simp only [hj, and_self, ↓reduceIte, EL, Matrix.of_apply, Matrix.one_apply]
        have hjl : j ≠ Fin.last n := ne_of_lt hj.1
        by_cases hij : i = j
        · subst hij; simp [hjl]
        · by_cases hil : i = Fin.last n
          · subst hil; simp [hij, zmod2_add_self]
          · simp [hij, hil]
      · simp only [hj, ↓reduceIte, EL, Matrix.of_apply, Matrix.one_apply]
        simp
    let A₂ := A₁ * EL
    have hA₂_col : ∀ r : Fin (n + 1), A₂ r (Fin.last n) = if r = p then 1 else 0 := by
      intro r
      change (A₁ * EL) r (Fin.last n) = _
      rw [hmul_EL_apply]
      simp [hA₁_col]
    have hA₂_row : ∀ c : Fin (n + 1), A₂ p c = if c = Fin.last n then 1 else 0 := by
      intro c
      change (A₁ * EL) p c = _
      rw [hmul_EL_apply]
      by_cases hcl : c = Fin.last n
      · subst hcl; simp [hA₁_col]
      · have hlt : c < Fin.last n := lt_of_le_of_ne (Fin.le_last c) hcl
        by_cases hc1 : A₁ p c = 1
        · simp [hlt, hc1, hcl, hA₁_col p, zmod2_add_self]
        · have hc0 : A₁ p c = 0 := by
            by_contra hnz; exact hc1 (zmod2_eq_one_of_ne_zero hnz)
          simp [hlt, hc0, hcl]
    -- Step 4: extract the invertible `n × n` minor `B = A₂[p.succAbove, Fin.castSucc]`.
    have hA₂_unit : IsUnit A₂ := by
      have h1 : IsUnit EU := ⟨⟨EU, EU, hEU_inv, hEU_inv⟩, rfl⟩
      have h2 : IsUnit EL := ⟨⟨EL, EL, hEL_inv, hEL_inv⟩, rfl⟩
      exact (h1.mul hA).mul h2
    let B : Matrix (Fin n) (Fin n) (ZMod 2) := A₂.submatrix p.succAbove Fin.castSucc
    have hB_unit : IsUnit B := by
      rcases hA₂_unit with ⟨u, hu⟩
      let M : Matrix (Fin (n + 1)) (Fin (n + 1)) (ZMod 2) := (u⁻¹ : _).val
      have hMA₂ : M * A₂ = 1 := by rw [← hu]; exact u.inv_val
      have hA₂M : A₂ * M = 1 := by rw [← hu]; exact u.val_inv
      let Binv : Matrix (Fin n) (Fin n) (ZMod 2) := M.submatrix Fin.castSucc p.succAbove
      have hBBinv : B * Binv = 1 := by
        ext i j
        have h := congrFun (congrFun hA₂M (p.succAbove i)) (p.succAbove j)
        rw [Matrix.mul_apply, Fin.sum_univ_castSucc] at h
        have hlast : A₂ (p.succAbove i) (Fin.last n) * M (Fin.last n) (p.succAbove j) = 0 := by
          rw [hA₂_col (p.succAbove i)]
          simp [Fin.succAbove_ne]
        rw [hlast, add_zero] at h
        simpa [B, Binv, Matrix.mul_apply, Matrix.one_apply,
          p.succAbove_right_injective.eq_iff] using h
      have hBinvB : Binv * B = 1 := by
        ext i j
        have h := congrFun (congrFun hMA₂ (Fin.castSucc i)) (Fin.castSucc j)
        rw [Matrix.mul_apply, Fin.sum_univ_succAbove _ p] at h
        have hp_term : M (Fin.castSucc i) p * A₂ p (Fin.castSucc j) = 0 := by
          rw [hA₂_row (Fin.castSucc j)]
          simp [Fin.castSucc_ne_last]
        rw [hp_term, zero_add] at h
        simpa [B, Binv, Matrix.mul_apply, Matrix.one_apply] using h
      exact ⟨⟨B, Binv, hBBinv, hBinvB⟩, rfl⟩
    -- Step 5: recurse on `B` and lift `(U₀, π₀, L₀)` back to `Fin (n + 1)`.
    obtain ⟨U₀, L₀, π₀, hU₀, hL₀, hB_eq⟩ := exists_upl_decomposition B hB_unit
    rw [isUnitUpperTriangular_iff] at hU₀
    rw [isUnitLowerTriangular_iff] at hL₀
    let eP : Fin n ⊕ Unit ≃ Fin (n + 1) := succAboveSumEquiv p
    let U₁ : Matrix (Fin (n + 1)) (Fin (n + 1)) (ZMod 2) :=
      Matrix.of fun i j ↦
        match eP.symm i, eP.symm j with
        | Sum.inl i', Sum.inl j' => U₀ i' j'
        | Sum.inr (), Sum.inr () => 1
        | _, _ => 0
    have hU₁_succ : ∀ i j : Fin n, U₁ (p.succAbove i) (p.succAbove j) = U₀ i j := by
      intro i j
      have h1 : eP.symm (p.succAbove i) = Sum.inl i := by simp [eP, succAboveSumEquiv]
      have h2 : eP.symm (p.succAbove j) = Sum.inl j := by simp [eP, succAboveSumEquiv]
      simp [U₁, h1, h2]
    have hU₁_p_left : ∀ j : Fin (n + 1), U₁ p j = if j = p then 1 else 0 := by
      intro j
      have h1 : eP.symm p = Sum.inr () := by simp [eP, succAboveSumEquiv]
      by_cases hj : j = p
      · subst hj; simp [U₁, h1]
      · rcases hjs : eP.symm j with j' | ⟨⟩
        · simp [U₁, h1, hjs, hj]
        · exfalso
          have := congrArg eP hjs
          rw [eP.apply_symm_apply] at this
          exact hj this
    have hU₁_p_right : ∀ i : Fin (n + 1), U₁ i p = if i = p then 1 else 0 := by
      intro i
      have h2 : eP.symm p = Sum.inr () := by simp [eP, succAboveSumEquiv]
      by_cases hi : i = p
      · subst hi; simp [U₁, h2]
      · rcases his : eP.symm i with i' | ⟨⟩
        · simp [U₁, h2, his, hi]
        · exfalso
          have := congrArg eP his
          rw [eP.apply_symm_apply] at this
          exact hi this
    have hU₁_ut : IsUnitUpperTriangular U₁ := by
      rw [isUnitUpperTriangular_iff]
      constructor
      · intro i j hji
        rcases his : eP.symm i with i' | ⟨⟩ <;> rcases hjs : eP.symm j with j' | ⟨⟩
        · have hi_eq : i = p.succAbove i' := by
            have := congrArg eP his; rw [eP.apply_symm_apply] at this; exact this
          have hj_eq : j = p.succAbove j' := by
            have := congrArg eP hjs; rw [eP.apply_symm_apply] at this; exact this
          rw [hi_eq, hj_eq] at hji ⊢
          rw [hU₁_succ]
          exact hU₀.1 i' j' (Fin.succAbove_lt_succAbove_iff.mp hji)
        · simp [U₁, his, hjs]
        · simp [U₁, his, hjs]
        · have hi_eq : i = p := by
            have := congrArg eP his; rw [eP.apply_symm_apply] at this; exact this
          have hj_eq : j = p := by
            have := congrArg eP hjs; rw [eP.apply_symm_apply] at this; exact this
          rw [hi_eq, hj_eq] at hji
          exact absurd hji (lt_irrefl p)
      · intro i
        rcases his : eP.symm i with i' | ⟨⟩
        · simp [U₁, his, hU₀.2 i']
        · simp [U₁, his]
    let eL : Fin n ⊕ Unit ≃ Fin (n + 1) :=
      { toFun := Sum.elim Fin.castSucc (fun _ ↦ Fin.last n)
        invFun := Fin.lastCases (Sum.inr ()) Sum.inl
        left_inv := by rintro (i | ⟨⟩) <;> simp
        right_inv := by intro x; refine Fin.lastCases ?_ ?_ x <;> simp }
    let L₁ : Matrix (Fin (n + 1)) (Fin (n + 1)) (ZMod 2) :=
      Matrix.of fun i j ↦
        match eL.symm i, eL.symm j with
        | Sum.inl i', Sum.inl j' => L₀ i' j'
        | Sum.inr (), Sum.inr () => 1
        | _, _ => 0
    have hL₁_cast : ∀ i j : Fin n, L₁ (Fin.castSucc i) (Fin.castSucc j) = L₀ i j := by
      intro i j
      have h1 : eL.symm (Fin.castSucc i) = Sum.inl i := by simp [eL]
      have h2 : eL.symm (Fin.castSucc j) = Sum.inl j := by simp [eL]
      simp [L₁, h1, h2]
    have hL₁_last_left :
        ∀ j : Fin (n + 1), L₁ (Fin.last n) j = if j = Fin.last n then 1 else 0 := by
      intro j
      have h1 : eL.symm (Fin.last n) = Sum.inr () := by simp [eL]
      by_cases hj : j = Fin.last n
      · subst hj; simp [L₁, h1]
      · rcases hjs : eL.symm j with j' | ⟨⟩
        · simp [L₁, h1, hjs, hj]
        · exfalso
          have := congrArg eL hjs
          rw [eL.apply_symm_apply] at this
          exact hj this
    have hL₁_last_right :
        ∀ i : Fin (n + 1), L₁ i (Fin.last n) = if i = Fin.last n then 1 else 0 := by
      intro i
      have h2 : eL.symm (Fin.last n) = Sum.inr () := by simp [eL]
      by_cases hi : i = Fin.last n
      · subst hi; simp [L₁, h2]
      · rcases his : eL.symm i with i' | ⟨⟩
        · simp [L₁, h2, his, hi]
        · exfalso
          have := congrArg eL his
          rw [eL.apply_symm_apply] at this
          exact hi this
    have hL₁_lt : IsUnitLowerTriangular L₁ := by
      rw [isUnitLowerTriangular_iff]
      constructor
      · intro i j hij
        rcases his : eL.symm i with i' | ⟨⟩ <;> rcases hjs : eL.symm j with j' | ⟨⟩
        · have hi_eq : i = Fin.castSucc i' := by
            have := congrArg eL his; rw [eL.apply_symm_apply] at this; exact this
          have hj_eq : j = Fin.castSucc j' := by
            have := congrArg eL hjs; rw [eL.apply_symm_apply] at this; exact this
          rw [hi_eq, hj_eq] at hij ⊢
          rw [hL₁_cast]
          exact hL₀.1 i' j' (Fin.castSucc_lt_castSucc_iff.mp hij)
        · simp [L₁, his, hjs]
        · simp [L₁, his, hjs]
        · have hi_eq : i = Fin.last n := by
            have := congrArg eL his; rw [eL.apply_symm_apply] at this; exact this
          have hj_eq : j = Fin.last n := by
            have := congrArg eL hjs; rw [eL.apply_symm_apply] at this; exact this
          rw [hi_eq, hj_eq] at hij
          exact absurd hij (lt_irrefl _)
      · intro i
        rcases his : eL.symm i with i' | ⟨⟩
        · simp [L₁, his, hL₀.2 i']
        · simp [L₁, his]
    let π : Equiv.Perm (Fin (n + 1)) :=
      (eP.symm.trans (Equiv.sumCongr π₀ (Equiv.refl Unit))).trans eL
    have hπ_p : π p = Fin.last n := by
      have h1 : eP.symm p = Sum.inr () := by simp [eP, succAboveSumEquiv]
      simp [π, h1, eL]
    have hπ_succ : ∀ i : Fin n, π (p.succAbove i) = Fin.castSucc (π₀ i) := by
      intro i
      have h1 : eP.symm (p.succAbove i) = Sum.inl i := by simp [eP, succAboveSumEquiv]
      simp [π, h1, eL]
    have hA₂_eq : A₂ = U₁ * permMatrix π * L₁ := by
      ext i j
      rw [Matrix.mul_assoc, Matrix.mul_apply]
      by_cases hi : i = p
      · subst hi
        rw [hA₂_row j, Finset.sum_eq_single p]
        · rw [hU₁_p_left p, permMatrix_mul_apply, hπ_p, hL₁_last_left j]
          simp
        · intro k _ hk
          rw [hU₁_p_left k, ite_eq_right (fun h ↦ absurd h hk), zero_mul]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      · obtain ⟨i', rfl⟩ : ∃ i' : Fin n, p.succAbove i' = i := by
          rcases his : eP.symm i with i' | ⟨⟩
          · exact ⟨i', by
              have := congrArg eP his; rw [eP.apply_symm_apply] at this; exact this.symm⟩
          · exfalso
            have := congrArg eP his
            rw [eP.apply_symm_apply] at this
            exact hi this
        by_cases hj : j = Fin.last n
        · subst hj
          rw [hA₂_col (p.succAbove i')]
          simp only [Fin.succAbove_ne, ↓reduceIte]
          symm
          refine Finset.sum_eq_zero fun k _ ↦ ?_
          by_cases hkp : k = p
          · subst hkp
            rw [hU₁_p_right (p.succAbove i')]
            simp [Fin.succAbove_ne]
          · obtain ⟨k', rfl⟩ : ∃ k' : Fin n, p.succAbove k' = k := by
              rcases hks : eP.symm k with k' | ⟨⟩
              · exact ⟨k', by
                  have := congrArg eP hks; rw [eP.apply_symm_apply] at this; exact this.symm⟩
              · exfalso
                have := congrArg eP hks
                rw [eP.apply_symm_apply] at this
                exact hkp this
            rw [permMatrix_mul_apply, hπ_succ k', hL₁_last_right (Fin.castSucc (π₀ k'))]
            simp [Fin.castSucc_ne_last]
        · obtain ⟨j', rfl⟩ : ∃ j' : Fin n, Fin.castSucc j' = j := by
            rcases hjs : eL.symm j with j' | ⟨⟩
            · exact ⟨j', by
                have := congrArg eL hjs; rw [eL.apply_symm_apply] at this; exact this.symm⟩
            · exfalso
              have := congrArg eL hjs
              rw [eL.apply_symm_apply] at this
              exact hj this
          rw [Fin.sum_univ_succAbove _ p]
          have hp_zero : U₁ (p.succAbove i') p * (permMatrix π * L₁) p (Fin.castSucc j') = 0 := by
            rw [hU₁_p_right (p.succAbove i')]
            simp [Fin.succAbove_ne]
          rw [hp_zero, zero_add]
          have hB_ij := congrFun (congrFun hB_eq i') j'
          rw [Matrix.mul_assoc, Matrix.mul_apply] at hB_ij
          change B i' j' = _
          rw [hB_ij]
          refine Finset.sum_congr rfl fun k' _ ↦ ?_
          rw [hU₁_succ i' k', permMatrix_mul_apply, permMatrix_mul_apply, hπ_succ k', hL₁_cast]
    refine ⟨EU * U₁, L₁ * EL, π, isUnitUpperTriangular_mul hEU_ut hU₁_ut,
      isUnitLowerTriangular_mul hL₁_lt hEL_lt, ?_⟩
    calc A = EU * (EU * A * EL) * EL := by
          rw [Matrix.mul_assoc EU A EL, ← Matrix.mul_assoc EU EU, hEU_inv, one_mul,
              Matrix.mul_assoc, hEL_inv, mul_one]
      _ = EU * A₂ * EL := rfl
      _ = EU * (U₁ * permMatrix π * L₁) * EL := by rw [hA₂_eq]
      _ = (EU * U₁) * permMatrix π * (L₁ * EL) := by simp [Matrix.mul_assoc]

/-- **North-west factored form (`main.tex:215-216`)**:
every invertible `A ∈ GL_n(F_2)` decomposes as `A = (U * permMatrix π') * W` with `U` unit upper
triangular and `W` unit north-west triangular. -/
theorem exists_upw_decomposition {n : ℕ} (A : Matrix (Fin n) (Fin n) (ZMod 2)) (hA : IsUnit A) :
    ∃ (U W : Matrix (Fin n) (Fin n) (ZMod 2)) (π' : Equiv.Perm (Fin n)),
      IsUnitUpperTriangular U ∧ IsUnitNWTriangular W ∧ A = (U * permMatrix π') * W := by
  obtain ⟨U, L, π, hU, hL, rfl⟩ := exists_upl_decomposition A hA
  refine ⟨U, exchangeMatrix n * L, π.trans Fin.revPerm, hU, isUnitNWTriangular_of_lower hL, ?_⟩
  rw [← permMatrix_mul_exchangeMatrix]
  calc U * permMatrix π * L
      = U * permMatrix π * ((exchangeMatrix n * exchangeMatrix n) * L) := by
        rw [exchangeMatrix_mul_self, one_mul]
    _ = U * (permMatrix π * exchangeMatrix n) * (exchangeMatrix n * L) := by
        simp [Matrix.mul_assoc]

end Papers.arxiv_2303_07302

end
