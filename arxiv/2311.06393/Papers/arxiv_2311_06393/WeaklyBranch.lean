module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sagar Saha and K. V. Krishna,
   "A Branch Group in a Class of Non-Contracting Weakly Regular Branch Groups",
   arXiv:2311.06393 (v1), https://arxiv.org/abs/2311.06393v1. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.GroupAction.BranchGroup.Fractal
public import Mathlib.GroupTheory.Commutator.Basic
public import Mathlib.GroupTheory.Torsion
public import Papers.arxiv_2311_06393.RelatorFree

/-!
# Fractality, Spherical Transitivity, and Weakly Regular Branch Structure of $G_d$

This module formalizes Section 4 results on the tree-action structure of
$G_d$ (`sahaGroup d`) from Sagar Saha and K. V. Krishna (`arXiv:2311.06393v1`):

1. **First-level transitivity, fractality, and spherical transitivity**:
   `actsTransitivelyOnLevel_one_sahaGroup`,
   `vertexStabilizerSectionSubgroup_singleton_zero_sahaGroup`, `isFractal_sahaGroup`, and
   `isLevelTransitive_sahaGroup` for odd $d \ge 3$.
2. **Commutators and first-level coordinate switchers**:
   `sahaBeta d i` ($[a_i, a_{i+1}]$), `sahaXi d i` ($\xi_i$), and `sahaG d i` ($g_i$), together with
   their exact first-level wreath recursions.
3. **Weakly regular branch structure over $G_d'$**:
   `rigidLift_sahaBeta_mem_commutator`, `commutator_sahaGroup_eq_normalClosure`,
   `isWeaklyRegularBranchOver_commutator_sahaGroup`,
   `isWeaklyRegularBranchOver_map_commutator_sahaGroup`, `isWeaklyRegularBranch_sahaGroup`, and
   `isWeaklyBranch_sahaGroup` for odd $d \ge 3$.
4. **Element orders and mixed torsion/non-torsion behavior**:
   `orderOf_sahaXi_three`, `orderOf_sahaXi_of_four_le`, `not_isMulTorsion_sahaGroup`,
   `not_isMulTorsionFree_sahaGroup`, and `exists_orderOf_gt_one_and_exists_not_isOfFinOrder`.

## Main declarations

- `actsTransitivelyOnLevel_one_sahaGroup`,
  `vertexStabilizerSectionSubgroup_singleton_zero_sahaGroup`, `isFractal_sahaGroup`,
  `isLevelTransitive_sahaGroup`
- `sahaBeta`, `sahaXi`, `sahaG`, `firstLevelPerm_sahaBeta`, `restrictLetter_sahaBeta`,
  `firstLevelPerm_sahaXi`, `restrictLetter_sahaXi`, `eq_wreathMk_sahaXi`
- `rigidLift_sahaBeta_mem_commutator`, `rigidLift_conj_sahaBeta_mem_commutator`,
  `commutator_sahaGroup_eq_normalClosure`, `branchingProduct_commutator_sahaGroup_le`,
  `isWeaklyRegularBranchOver_commutator_sahaGroup`,
  `isWeaklyRegularBranchOver_map_commutator_sahaGroup`, `isWeaklyRegularBranch_sahaGroup`,
  `isWeaklyBranch_sahaGroup`
- `orderOf_sahaXi_three`, `orderOf_sahaXi_of_four_le`, `not_isMulTorsion_sahaGroup`,
  `not_isMulTorsionFree_sahaGroup`, `exists_orderOf_gt_one_and_exists_not_isOfFinOrder`

## Source correspondence

- `main.tex` (`arXiv:2311.06393v1`), Section 4:
  - Theorem : `actsTransitivelyOnLevel_one_sahaGroup`,
    `vertexStabilizerSectionSubgroup_singleton_zero_sahaGroup`, `isFractal_sahaGroup`,
    `isLevelTransitive_sahaGroup`.
  - Notation and Theorem : `sahaBeta`, `sahaXi`, `sahaG`,
    `isWeaklyRegularBranchOver_commutator_sahaGroup`,
    `isWeaklyRegularBranchOver_map_commutator_sahaGroup`, `isWeaklyRegularBranch_sahaGroup`,
    `isWeaklyBranch_sahaGroup`.
  - Orders of $\xi_i$ and mixed torsion remark: `orderOf_sahaXi_three`,
    `orderOf_sahaXi_of_four_le`, `not_isMulTorsion_sahaGroup`, `not_isMulTorsionFree_sahaGroup`,
    `exists_orderOf_gt_one_and_exists_not_isOfFinOrder`.

## Formalization Notes

- For $d = 3$, the proof of Theorem  in `main.tex` (`arXiv:2311.06393v1`)
  sets $g_i = \xi_i$ and states $g_i(\overline{i+1}) = \overline{i+1}$ and that the second
  nontrivial section of $([a_i^2, a_{\overline{i+1}}]^{a_i})^{\xi_i^{-1}}$ and
  $[a_i^2, a_{\overline{i+1}}]^{g_{\overline{i+1}}}$ lies at $\overline{i+2}$, whereas for $d = 3$
  both sections lie at $\overline{i+1}$; their product still cancels to
  $\ldbr [a_i, a_{\overline{i+1}}] \rdbr$ at coordinate $i$, so Theorem
  holds as stated.
-/

@[expose] public section

namespace Papers.arxiv_2311_06393

open TreeAut
open scoped commutatorElement

section WeaklyBranch

private theorem treeAut_ext_firstLevel {X : Type*} {g h : TreeAut X}
    (hperm : g.firstLevelPerm = h.firstLevelPerm)
    (hsec : ∀ x : X, g.restrictLetter x = h.restrictLetter x) : g = h := by
  rw [← wreathMk_firstLevelPerm_restrictLetter g, ← wreathMk_firstLevelPerm_restrictLetter h,
    hperm]
  congr 1
  exact funext hsec

private theorem fin_ne_of_val_ne {d : ℕ} {a b : Fin d} (h : a.1 ≠ b.1) : a ≠ b :=
  fun hab ↦ h (congrArg Fin.val hab)

private theorem drop_succ_cons_finRange {d k : ℕ} (hk : k < d) :
    (List.finRange d).drop k = ⟨k, hk⟩ :: (List.finRange d).drop (k + 1) := by
  have hlen : k < (List.finRange d).length := by simp [hk]
  rw [List.drop_eq_getElem_cons hlen, List.getElem_finRange]
  rfl

private theorem cycShiftEquiv_pow_self (d : ℕ) : cycShiftEquiv d ^ d = 1 := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp
  · ext i
    simp [val_cycShiftEquiv_pow, Nat.mod_eq_of_lt i.2]

private theorem cycShiftEquiv_pow_pred {d : ℕ} (hd : 1 ≤ d) (i : Fin d) :
    (cycShiftEquiv d ^ (d - 1)) i = cycPred i := by
  apply cycSucc_injective
  have h : d = (d - 1) + 1 := by omega
  rw [cycSucc_cycPred, ← cycShiftEquiv_apply, ← Equiv.Perm.mul_apply, ← pow_succ', ← h,
    cycShiftEquiv_pow_self, Equiv.Perm.one_apply]

private theorem cycShiftEquiv_pow_ne {d a b : ℕ} (hab : a < b) (hbd : b - a < d) (i : Fin d) :
    (cycShiftEquiv d ^ a) i ≠ (cycShiftEquiv d ^ b) i := by
  intro heq
  have hsub : b = (b - a) + a := by omega
  rw [hsub, pow_add, Equiv.Perm.mul_apply] at heq
  have hval := congrArg Fin.val heq.symm
  rw [val_cycShiftEquiv_pow] at hval
  have hmod : ((cycShiftEquiv d ^ a) i).1 + (b - a) ≡ ((cycShiftEquiv d ^ a) i).1 + 0 [MOD d] :=
    hval.trans (by simp [Nat.mod_eq_of_lt ((cycShiftEquiv d ^ a) i).2])
  have hzero := Nat.ModEq.add_left_cancel' ((cycShiftEquiv d ^ a) i).1 hmod
  rw [Nat.ModEq, Nat.mod_eq_of_lt hbd, Nat.zero_mod] at hzero
  omega

private theorem cycShiftEquiv_three_cube (i : Fin 3) :
    cycSucc (cycSucc (cycSucc i)) = i := by
  have h : cycSucc (cycSucc (cycSucc i)) = (cycShiftEquiv 3 ^ 3) i := rfl
  rw [h, cycShiftEquiv_pow_self, Equiv.Perm.one_apply]

private theorem firstLevelPerm_fix_of_mem_stab {X : Type*} {G : Subgroup (TreeAut X)}
    {g : TreeAut X} {x : X} (hg : g ∈ vertexStabilizer G [x]) : g.firstLevelPerm x = x := by
  have h := hg.2
  rwa [apply_singleton, List.singleton_inj] at h

private theorem inv_firstLevelPerm_fix {X : Type*} {g : TreeAut X} {x : X}
    (hg : g.firstLevelPerm x = x) : g.firstLevelPerm⁻¹ x = x := by
  conv_lhs => rhs; rw [← hg]
  exact Equiv.symm_apply_apply _ _

private theorem restrictLetter_conj_of_restrict_one {X : Type*} {A B : TreeAut X}
    (hA : A.firstLevelPerm = 1) (hB : ∀ y : X, B.restrictLetter y = 1) (y : X) :
    (B * A * B⁻¹).restrictLetter y = A.restrictLetter (B⁻¹.firstLevelPerm y) := by
  rw [mul_assoc B, restrictLetter_mul, firstLevelPerm_mul, hA, one_mul, restrictLetter_mul,
    restrictLetter_inv]
  simp only [hB, inv_one, one_mul, mul_one]

private theorem restrictLetter_inv_conj_of_restrict_one {X : Type*} {A B : TreeAut X}
    (hA : A.firstLevelPerm = 1) (hB : ∀ y : X, B.restrictLetter y = 1) (y : X) :
    (B⁻¹ * A * B).restrictLetter y = A.restrictLetter (B.firstLevelPerm y) := by
  rw [mul_assoc B⁻¹, restrictLetter_mul, firstLevelPerm_mul, hA, one_mul, restrictLetter_mul,
    restrictLetter_inv]
  simp only [hB, inv_one, one_mul, mul_one]

/-! ### 1. First-Level Transitivity, Fractality, and Spherical Transitivity -/

private theorem firstLevelPerm_sahaPrefixProd_pred {d : ℕ} (hd : 2 ≤ d) :
    (sahaPrefixProd d (d - 1)).firstLevelPerm = cycShiftEquiv d := by
  obtain ⟨h_lo, h_mp, _, _⟩ := wreath_sahaPrefixProd (d := d) (m := d - 1) (by omega) (by omega)
  ext x
  rcases Nat.lt_or_eq_of_le (Nat.le_sub_one_of_lt x.2) with hlt | heq
  · rw [(h_lo x hlt).1, cycShiftEquiv_apply]
  · have hx : x = ⟨d - 1, by omega⟩ := Fin.ext heq
    rw [hx, h_mp, cycShiftEquiv_apply, cycSucc_pred_self (by omega)]

/-- For $d \ge 3$, Saha and Krishna's group $G_d$ acts transitively on the first level of the
$d$-regular rooted tree. -/
theorem actsTransitivelyOnLevel_one_sahaGroup {d : ℕ} (hd : 3 ≤ d) :
    ActsTransitivelyOnLevel (sahaGroup d) 1 := by
  rw [actsTransitivelyOnLevel_one_iff_map_firstLevelHom]
  refine ⟨fun x y ↦ ?_⟩
  set k := (y.1 + d - x.1) % d
  refine ⟨⟨firstLevelHom ((sahaPrefixProd d (d - 1)) ^ k), (sahaPrefixProd d (d - 1)) ^ k,
    Subgroup.pow_mem _ (sahaPosEval_mem_sahaGroup _) _, rfl⟩, ?_⟩
  change ((sahaPrefixProd d (d - 1)) ^ k).firstLevelPerm x = y
  rw [firstLevelPerm_pow, firstLevelPerm_sahaPrefixProd_pred (by omega)]
  ext
  rw [val_cycShiftEquiv_pow, Nat.add_mod_mod,
    show x.1 + (y.1 + d - x.1) = y.1 + d by omega, Nat.add_mod_right, Nat.mod_eq_of_lt y.2]

private theorem firstLevelPerm_sahaGen_sq (d : ℕ) (i : Fin d) :
    ((sahaGen d i) ^ 2).firstLevelPerm = 1 := by
  rw [firstLevelPerm_pow, firstLevelPerm_sahaGen, sq, Equiv.swap_mul_self]

private theorem restrictLetter_sahaGen_sq {d : ℕ} (hd : 2 ≤ d) (k x : Fin d) :
    ((sahaGen d k) ^ 2).restrictLetter x =
      if x = k then sahaGen d (cycSucc k) * sahaGen d k
      else if x = cycSucc k then sahaGen d k * sahaGen d (cycSucc k) else 1 := by
  have hne : cycSucc k ≠ k := cycSucc_ne_self hd k
  rw [sq, restrictLetter_mul, firstLevelPerm_sahaGen]
  by_cases hxk : x = k
  · subst hxk; simp
  · by_cases hxk1 : x = cycSucc k
    · subst hxk1; simp [hne]
    · simp [hxk, hxk1, Equiv.swap_apply_of_ne_of_ne hxk hxk1, restrictLetter_sahaGen_of_ne]

private theorem restrictLetter_sahaGen_sq_self {d : ℕ} (hd : 2 ≤ d) (k : Fin d) :
    ((sahaGen d k) ^ 2).restrictLetter k = sahaGen d (cycSucc k) * sahaGen d k := by
  rw [restrictLetter_sahaGen_sq hd]; simp

private def sahaConjSq (d m : ℕ) (hm : m < d) : TreeAut (Fin d) :=
  sahaPrefixProd d m * (sahaGen d ⟨m, hm⟩) ^ 2 * (sahaPrefixProd d m)⁻¹

private theorem sahaConjSq_mem_sahaGroup (d m : ℕ) (hm : m < d) :
    sahaConjSq d m hm ∈ sahaGroup d :=
  (sahaGroup d).mul_mem
    ((sahaGroup d).mul_mem (sahaPosEval_mem_sahaGroup _)
      ((sahaGroup d).pow_mem (sahaGen_mem_sahaGroup d _) 2))
    ((sahaGroup d).inv_mem (sahaPosEval_mem_sahaGroup _))

private theorem firstLevelPerm_sahaConjSq (d m : ℕ) (hm : m < d) :
    (sahaConjSq d m hm).firstLevelPerm = 1 := by
  rw [sahaConjSq, firstLevelPerm_mul, firstLevelPerm_mul, firstLevelPerm_sahaGen_sq, mul_one,
    firstLevelPerm_inv, mul_inv_cancel]

private theorem drop_one_take_succ {d m : ℕ} (hm1 : 1 ≤ m) (hmd : m < d) :
    ((List.finRange d).take (m + 1)).drop 1 =
      ((List.finRange d).take m).drop 1 ++ [⟨m, hmd⟩] := by
  have hs := sahaPrefixWord_succ (d := d) (k := m) hmd
  simp only [sahaPrefixWord_def] at hs
  rw [hs, List.drop_append_of_le_length (by simp; omega)]

private theorem restrictLetter_sahaConjSq_zero {d m : ℕ} (hm1 : 1 ≤ m) (hmd : m + 1 < d) :
    (sahaConjSq d m (by omega)).restrictLetter ⟨0, by omega⟩ =
      sahaPosEval (((List.finRange d).take (m + 2)).drop 1) *
        (sahaPosEval (((List.finRange d).take m).drop 1))⁻¹ := by
  set P := sahaPrefixProd d m
  set a := sahaGen d ⟨m, by omega⟩
  set a' := sahaGen d ⟨m + 1, hmd⟩
  set W := sahaPosEval (((List.finRange d).take m).drop 1)
  obtain ⟨_, hp, hs, _⟩ := wreath_sahaPrefixProd (d := d) (m := m) hm1 (by omega)
  have hPinv : P⁻¹.firstLevelPerm ⟨0, by omega⟩ = ⟨m, by omega⟩ := by
    rw [firstLevelPerm_inv]
    conv_lhs => rhs; rw [← hp]
    exact Equiv.symm_apply_apply _ _
  have hPs : P.restrictLetter ⟨m, by omega⟩ = W * a := by
    rw [hs, drop_one_take_succ hm1 (by omega), sahaPosEval_append, sahaPosEval_singleton]
  have ha2 : (a ^ 2).restrictLetter ⟨m, by omega⟩ = a' * a := by
    rw [restrictLetter_sahaGen_sq_self (by omega), cycSucc_of_succ_lt hmd]
  have hW2 : sahaPosEval (((List.finRange d).take (m + 2)).drop 1) = W * (a * a') := by
    rw [drop_one_take_succ (by omega) hmd, drop_one_take_succ hm1 (by omega), List.append_assoc,
      sahaPosEval_append, sahaPosEval_append, sahaPosEval_singleton, sahaPosEval_singleton]
  rw [sahaConjSq, mul_assoc P (a ^ 2) P⁻¹, restrictLetter_mul, firstLevelPerm_mul,
    firstLevelPerm_sahaGen_sq, one_mul, hPinv, restrictLetter_mul, hPinv, restrictLetter_inv,
    hPinv, hPs, ha2, hW2, mul_inv_rev]
  simp only [mul_assoc, mul_inv_cancel_left]

private theorem wreath_drop_one_rev {d : ℕ} (hd : 3 ≤ d) :
    let R := sahaPosEval (((List.finRange d).drop 1).reverse)
    R.firstLevelPerm ⟨0, by omega⟩ = ⟨d - 1, by omega⟩ ∧
      R.restrictLetter ⟨0, by omega⟩ = sahaGen d ⟨0, by omega⟩ ∧
      R.firstLevelPerm ⟨2, by omega⟩ = ⟨1, by omega⟩ ∧
      R.restrictLetter ⟨2, by omega⟩ = sahaGen d ⟨2, by omega⟩ ∧
      (∀ x : Fin d, 3 ≤ x.1 →
        R.firstLevelPerm x = ⟨x.1 - 1, by omega⟩ ∧ R.restrictLetter x = sahaGen d x) := by
  intro R
  have hR_eq : R = treeAutPermCongr (cycShiftEquiv d) (sahaPrefixRevProd d (d - 1)) := by
    have hpow1 := treeAutPermCongr_cycShiftEquiv_pow_sahaPosEval d 1
      ((sahaPrefixWord d (d - 1)).reverse)
    rw [← sahaPrefixRevProd_def, List.map_reverse, sahaPrefixWord_def,
      map_cycShiftEquiv_pow_take_finRange (k := 1) (by omega), show d - 1 + 1 = d by omega,
      List.take_of_length_le (List.length_finRange (n := d)).le, pow_one] at hpow1
    exact hpow1.symm
  obtain ⟨_, _, h_mid, _⟩ := wreath_sahaPrefixRevProd (d := d) (m := d - 1) (by omega) (by omega)
  have hstep : ∀ x : Fin d, x ≠ ⟨1, by omega⟩ →
      R.firstLevelPerm x = cycPred x ∧ R.restrictLetter x = sahaGen d x := by
    intro x hx1
    have hpred1 : 1 ≤ (cycPred x).1 := by
      by_contra h0
      have h0' : (cycPred x).1 = 0 := by omega
      have hz : cycPred x = ⟨0, by omega⟩ := Fin.ext h0'
      exact hx1 (by rw [← cycSucc_cycPred x, hz, cycSucc_of_succ_lt (by omega)])
    obtain ⟨hp, hs⟩ := h_mid (cycPred x) hpred1 (Nat.le_sub_one_of_lt (cycPred x).2)
    rw [hR_eq, firstLevelPerm_treeAutPermCongr, restrictLetter_treeAutPermCongr,
      Equiv.permCongr_apply, cycShiftEquiv_apply, cycShiftEquiv_symm_apply, hp, hs,
      cycSucc_cycPred, treeAutPermCongr_cycShiftEquiv_sahaGen, cycSucc_cycPred]
    exact ⟨rfl, rfl⟩
  obtain ⟨hp0, hs0⟩ := hstep ⟨0, by omega⟩ (fin_ne_of_val_ne (by simp))
  obtain ⟨hp2, hs2⟩ := hstep ⟨2, by omega⟩ (fin_ne_of_val_ne (by simp))
  refine ⟨hp0.trans (cycPred_zero (by omega)), hs0,
    hp2.trans (cycPred_of_pos (by omega) hd), hs2, fun x hx3 ↦ ?_⟩
  obtain ⟨hp, hs⟩ := hstep x (fin_ne_of_val_ne (by dsimp; omega))
  exact ⟨hp.trans (cycPred_of_pos (by omega) x.2), hs⟩

private theorem sahaCycleH_pow_pred {d : ℕ} (hd : 3 ≤ d) :
    let H := sahaGen d ⟨0, by omega⟩ * sahaPosEval (((List.finRange d).drop 1).reverse)
    (H ^ (d - 1)).firstLevelPerm ⟨0, by omega⟩ = ⟨0, by omega⟩ ∧
      (H ^ (d - 1)).restrictLetter ⟨0, by omega⟩ =
        sahaPosEval ((List.finRange d).drop 1) * sahaGen d ⟨0, by omega⟩ := by
  intro H
  obtain ⟨hR0p, hR0s, hR2p, hR2s, hRge3⟩ := wreath_drop_one_rev hd
  have hcs0 : cycSucc (⟨0, by omega⟩ : Fin d) = ⟨1, by omega⟩ := cycSucc_of_succ_lt (by omega)
  have hH0 : H.firstLevelPerm ⟨0, by omega⟩ = ⟨d - 1, by omega⟩ ∧
      H.restrictLetter ⟨0, by omega⟩ = sahaGen d ⟨0, by omega⟩ := by
    have hne1 : (⟨d - 1, by omega⟩ : Fin d) ≠ ⟨0, by omega⟩ := fin_ne_of_val_ne (by simp; omega)
    have hne2 : (⟨d - 1, by omega⟩ : Fin d) ≠ cycSucc ⟨0, by omega⟩ := by
      rw [hcs0]; exact fin_ne_of_val_ne (by simp; omega)
    rw [firstLevelPerm_mul, Equiv.Perm.mul_apply, restrictLetter_mul, hR0p, hR0s,
      firstLevelPerm_sahaGen, Equiv.swap_apply_of_ne_of_ne hne1 hne2,
      restrictLetter_sahaGen_of_ne hne1 hne2, one_mul]
    exact ⟨rfl, rfl⟩
  have hH2 : H.firstLevelPerm ⟨2, by omega⟩ = ⟨0, by omega⟩ ∧
      H.restrictLetter ⟨2, by omega⟩ = sahaGen d ⟨1, by omega⟩ * sahaGen d ⟨2, by omega⟩ := by
    rw [firstLevelPerm_mul, Equiv.Perm.mul_apply, restrictLetter_mul, hR2p, hR2s,
      firstLevelPerm_sahaGen, hcs0, Equiv.swap_apply_right, ← hcs0,
      restrictLetter_sahaGen_cycSucc, hcs0]
    exact ⟨rfl, rfl⟩
  have hHge3 : ∀ x : Fin d, 3 ≤ x.1 →
      H.firstLevelPerm x = ⟨x.1 - 1, by omega⟩ ∧ H.restrictLetter x = sahaGen d x := by
    intro x hx3
    obtain ⟨hp, hs⟩ := hRge3 x hx3
    have hne1 : (⟨x.1 - 1, by omega⟩ : Fin d) ≠ ⟨0, by omega⟩ := fin_ne_of_val_ne (by simp; omega)
    have hne2 : (⟨x.1 - 1, by omega⟩ : Fin d) ≠ cycSucc ⟨0, by omega⟩ := by
      rw [hcs0]; exact fin_ne_of_val_ne (by simp; omega)
    rw [firstLevelPerm_mul, Equiv.Perm.mul_apply, restrictLetter_mul, hp, hs,
      firstLevelPerm_sahaGen, Equiv.swap_apply_of_ne_of_ne hne1 hne2,
      restrictLetter_sahaGen_of_ne hne1 hne2, one_mul]
    exact ⟨rfl, rfl⟩
  have hpow : ∀ r : ℕ, (hr1 : 1 ≤ r) → (hrd : r ≤ d - 2) →
      (H ^ r).firstLevelPerm ⟨0, by omega⟩ = ⟨d - r, by omega⟩ ∧
        (H ^ r).restrictLetter ⟨0, by omega⟩ =
          sahaPosEval ((List.finRange d).drop (d + 1 - r)) * sahaGen d ⟨0, by omega⟩ := by
    intro r hr1 hrd
    induction r with
    | zero => omega
    | succ r ih =>
      rcases Nat.eq_zero_or_pos r with rfl | hr_pos
      · rw [pow_one, show d + 1 - 1 = d by omega, List.drop_eq_nil_of_le (by simp),
          sahaPosEval_nil, one_mul]
        exact hH0
      · obtain ⟨ihp, ihs⟩ := ih hr_pos (by omega)
        obtain ⟨hhp, hhs⟩ := hHge3 ⟨d - r, by omega⟩ (by dsimp; omega)
        rw [pow_succ', firstLevelPerm_mul, Equiv.Perm.mul_apply, restrictLetter_mul, ihp, ihs, hhp,
          hhs, ← mul_assoc]
        refine ⟨Fin.ext (by simp; omega), congrArg (· * _) ?_⟩
        rw [drop_succ_cons_finRange (k := d + 1 - (r + 1)) (by omega),
          show d + 1 - (r + 1) + 1 = d + 1 - r by omega, sahaPosEval_cons]
        congr 1; congr 1; ext; dsimp; omega
  obtain ⟨ihp, ihs⟩ := hpow (d - 2) (by omega) le_rfl
  have hd2 : (⟨d - (d - 2), by omega⟩ : Fin d) = ⟨2, by omega⟩ := Fin.ext (by simp; omega)
  rw [show d - 1 = (d - 2) + 1 by omega, pow_succ', firstLevelPerm_mul, Equiv.Perm.mul_apply,
    restrictLetter_mul, ihp, ihs, hd2, hH2.1, hH2.2, show d + 1 - (d - 2) = 3 by omega,
    ← mul_assoc, mul_assoc (sahaGen d ⟨1, by omega⟩)]
  refine ⟨rfl, congrArg (· * _) ?_⟩
  rw [drop_succ_cons_finRange (k := 1) (by omega), drop_succ_cons_finRange (k := 2) hd,
    sahaPosEval_cons, sahaPosEval_cons]

private def sahaOddLift (d : ℕ) : ℕ → TreeAut (Fin d)
  | 0 => 1
  | k + 1 =>
    if h : 2 * k + 2 < d then sahaConjSq d (2 * k + 1) (by omega) * sahaOddLift d k else 1

private theorem sahaOddLift_spec {d : ℕ} (hd : 3 ≤ d) :
    ∀ k : ℕ, 2 * k + 1 ≤ d →
      sahaOddLift d k ∈ levelStabilizer (sahaGroup d) 1 ∧
        (sahaOddLift d k).restrictLetter ⟨0, by omega⟩ =
          sahaPosEval (((List.finRange d).take (2 * k + 1)).drop 1)
  | 0, _ => by
    refine ⟨Subgroup.one_mem _, ?_⟩
    rw [sahaOddLift, one_restrictLetter, List.drop_eq_nil_of_le (by simp), sahaPosEval_nil]
  | k + 1, hk => by
    have hlt : 2 * k + 2 < d := by omega
    obtain ⟨ih_mem, ih_sec⟩ := sahaOddLift_spec hd k (by omega)
    have hsq_mem : sahaConjSq d (2 * k + 1) (by omega) ∈ levelStabilizer (sahaGroup d) 1 :=
      mem_levelStabilizer_one_iff.mpr
        ⟨sahaConjSq_mem_sahaGroup d _ _, firstLevelPerm_sahaConjSq d _ _⟩
    have hperm_one : (sahaOddLift d k).firstLevelPerm = 1 :=
      (mem_levelStabilizer_one_iff.mp ih_mem).2
    rw [sahaOddLift, dite_eq_left hlt]
    refine ⟨Subgroup.mul_mem _ hsq_mem ih_mem, ?_⟩
    rw [restrictLetter_mul, hperm_one, Equiv.Perm.one_apply,
      restrictLetter_sahaConjSq_zero (by omega) hlt, ih_sec, inv_mul_cancel_right]
    rfl

private def sahaEvenLift (d : ℕ) (s₀ : TreeAut (Fin d)) : ℕ → TreeAut (Fin d)
  | 0 => 1
  | 1 => s₀
  | k + 2 =>
    if h : 2 * (k + 1) + 1 < d then
      sahaConjSq d (2 * (k + 1)) (by omega) * sahaEvenLift d s₀ (k + 1)
    else 1

private theorem sahaEvenLift_spec {d : ℕ} (hd : 3 ≤ d) {s₀ : TreeAut (Fin d)}
    (hs₀_mem : s₀ ∈ vertexStabilizer (sahaGroup d) [⟨0, by omega⟩])
    (hs₀_sec : s₀.restrictLetter ⟨0, by omega⟩ = sahaGen d ⟨1, by omega⟩) :
    ∀ k : ℕ, 1 ≤ k → 2 * k ≤ d →
      sahaEvenLift d s₀ k ∈ vertexStabilizer (sahaGroup d) [⟨0, by omega⟩] ∧
        (sahaEvenLift d s₀ k).restrictLetter ⟨0, by omega⟩ =
          sahaPosEval (((List.finRange d).take (2 * k)).drop 1)
  | 0, hk, _ => by omega
  | 1, _, _ => by
    refine ⟨hs₀_mem, ?_⟩
    rw [sahaEvenLift, hs₀_sec, show 2 * 1 = 2 by rfl, drop_one_take_succ le_rfl (by omega),
      List.drop_eq_nil_of_le (by simp), List.nil_append, sahaPosEval_singleton]
  | k + 2, _, hk => by
    have hlt : 2 * (k + 1) + 1 < d := by omega
    obtain ⟨ih_mem, ih_sec⟩ := sahaEvenLift_spec hd hs₀_mem hs₀_sec (k + 1) (by omega) (by omega)
    have hsq_mem : sahaConjSq d (2 * (k + 1)) (by omega) ∈
        vertexStabilizer (sahaGroup d) [⟨0, by omega⟩] :=
      levelStabilizer_le_vertexStabilizer (sahaGroup d) [⟨0, by omega⟩] <|
        mem_levelStabilizer_one_iff.mpr
          ⟨sahaConjSq_mem_sahaGroup d _ _, firstLevelPerm_sahaConjSq d _ _⟩
    have hfix := firstLevelPerm_fix_of_mem_stab ih_mem
    rw [sahaEvenLift, dite_eq_left hlt]
    refine ⟨Subgroup.mul_mem _ hsq_mem ih_mem, ?_⟩
    rw [restrictLetter_mul, hfix, restrictLetter_sahaConjSq_zero (by omega) hlt, ih_sec,
      inv_mul_cancel_right]
    rfl

/-- For odd $d \ge 3$, every element of $G_d$ occurs as the section at $[0]$ of some element of the
vertex stabilizer $\mathrm{St}_{G_d}([0])$. -/
theorem vertexStabilizerSectionSubgroup_singleton_zero_sahaGroup {d : ℕ} (hd : 3 ≤ d)
    (hodd : Odd d) :
    vertexStabilizerSectionSubgroup (sahaGroup d) [⟨0, by omega⟩] = sahaGroup d := by
  refine le_antisymm ((isSelfSimilar_sahaGroup d).vertexStabilizerSectionSubgroup_le _) ?_
  rw [sahaGroup_def, Subgroup.closure_le]
  rintro _ ⟨j, rfl⟩
  set m := (d - 1) / 2
  have hm_eq : 2 * m + 1 = d := by obtain ⟨t, rfl⟩ := hodd; omega
  obtain ⟨hodd_mem, hodd_sec⟩ := sahaOddLift_spec hd m (by omega)
  have hodd_stab : sahaOddLift d m ∈ vertexStabilizer (sahaGroup d) [⟨0, by omega⟩] :=
    levelStabilizer_le_vertexStabilizer (sahaGroup d) [⟨0, by omega⟩] hodd_mem
  rw [hm_eq, List.take_of_length_le (List.length_finRange (n := d)).le] at hodd_sec
  set H := sahaGen d ⟨0, by omega⟩ * sahaPosEval (((List.finRange d).drop 1).reverse)
  obtain ⟨hHp, hHs⟩ := sahaCycleH_pow_pred hd
  have hH_stab : H ^ (d - 1) ∈ vertexStabilizer (sahaGroup d) [⟨0, by omega⟩] :=
    ⟨(sahaGroup d).pow_mem ((sahaGroup d).mul_mem (sahaGen_mem_sahaGroup d _)
      (sahaPosEval_mem_sahaGroup _)) _, by rw [apply_singleton, hHp]⟩
  set u₀ := (sahaOddLift d m)⁻¹ * H ^ (d - 1)
  have hu₀_stab : u₀ ∈ vertexStabilizer (sahaGroup d) [⟨0, by omega⟩] :=
    (vertexStabilizer (sahaGroup d) [⟨0, by omega⟩]).mul_mem
      ((vertexStabilizer (sahaGroup d) [⟨0, by omega⟩]).inv_mem hodd_stab) hH_stab
  have hu₀_sec : u₀.restrictLetter ⟨0, by omega⟩ = sahaGen d ⟨0, by omega⟩ := by
    rw [restrictLetter_mul, hHp, restrictLetter_inv, firstLevelPerm_inv,
      inv_firstLevelPerm_fix (firstLevelPerm_fix_of_mem_stab hodd_stab), hodd_sec, hHs,
      inv_mul_cancel_left]
  set s₀ := (sahaGen d ⟨0, by omega⟩) ^ 2 * u₀⁻¹
  have ha0sq_stab : (sahaGen d ⟨0, by omega⟩) ^ 2 ∈
      vertexStabilizer (sahaGroup d) [⟨0, by omega⟩] :=
    levelStabilizer_le_vertexStabilizer (sahaGroup d) [⟨0, by omega⟩] <|
      mem_levelStabilizer_one_iff.mpr
        ⟨(sahaGroup d).pow_mem (sahaGen_mem_sahaGroup d _) 2, firstLevelPerm_sahaGen_sq d _⟩
  have hs₀_stab : s₀ ∈ vertexStabilizer (sahaGroup d) [⟨0, by omega⟩] :=
    (vertexStabilizer (sahaGroup d) [⟨0, by omega⟩]).mul_mem ha0sq_stab
      ((vertexStabilizer (sahaGroup d) [⟨0, by omega⟩]).inv_mem hu₀_stab)
  have hu₀_inv : u₀.firstLevelPerm⁻¹ ⟨0, by omega⟩ = ⟨0, by omega⟩ :=
    inv_firstLevelPerm_fix (firstLevelPerm_fix_of_mem_stab hu₀_stab)
  have hs₀_sec : s₀.restrictLetter ⟨0, by omega⟩ = sahaGen d ⟨1, by omega⟩ := by
    rw [restrictLetter_mul, firstLevelPerm_inv, hu₀_inv, restrictLetter_inv, firstLevelPerm_inv,
      hu₀_inv, hu₀_sec, restrictLetter_sahaGen_sq_self (by omega), cycSucc_of_succ_lt (by omega),
      mul_inv_cancel_right]
  rw [← sahaGroup_def, SetLike.mem_coe, mem_vertexStabilizerSectionSubgroup_iff]
  have hj_lt : j.1 < d := j.2
  rcases Nat.lt_or_ge j.1 2 with hj2 | hj2
  · rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hj2) with hj0 | hj1
    · have hj0' : (⟨0, by omega⟩ : Fin d) = j := Fin.ext (by dsimp only; omega)
      exact ⟨u₀, hu₀_stab, by rw [restrict_singleton, hu₀_sec, hj0']⟩
    · have hj1' : (⟨1, by omega⟩ : Fin d) = j := Fin.ext hj1.symm
      exact ⟨s₀, hs₀_stab, by rw [restrict_singleton, hs₀_sec, hj1']⟩
  · rcases Nat.even_or_odd j.1 with ⟨k, hk⟩ | ⟨k, hk⟩
    · have hjk : j = ⟨2 * k, by omega⟩ := Fin.ext (by dsimp only; omega)
      obtain ⟨he_mem, he_sec⟩ := sahaEvenLift_spec hd hs₀_stab hs₀_sec k (by omega) (by omega)
      obtain ⟨ho_mem, ho_sec⟩ := sahaOddLift_spec hd k (by omega)
      have ho_stab : sahaOddLift d k ∈ vertexStabilizer (sahaGroup d) [⟨0, by omega⟩] :=
        levelStabilizer_le_vertexStabilizer (sahaGroup d) [⟨0, by omega⟩] ho_mem
      refine ⟨(sahaEvenLift d s₀ k)⁻¹ * sahaOddLift d k,
        (vertexStabilizer (sahaGroup d) [⟨0, by omega⟩]).mul_mem
          ((vertexStabilizer (sahaGroup d) [⟨0, by omega⟩]).inv_mem he_mem) ho_stab, ?_⟩
      rw [restrict_singleton, restrictLetter_mul, firstLevelPerm_fix_of_mem_stab ho_stab,
        restrictLetter_inv, firstLevelPerm_inv,
        inv_firstLevelPerm_fix (firstLevelPerm_fix_of_mem_stab he_mem), he_sec, ho_sec,
        drop_one_take_succ (by omega) (by omega), sahaPosEval_append, sahaPosEval_singleton,
        inv_mul_cancel_left, ← hjk]
    · have hjk : j = ⟨2 * k + 1, by omega⟩ := Fin.ext hk
      obtain ⟨ho_mem, ho_sec⟩ := sahaOddLift_spec hd k (by omega)
      obtain ⟨he_mem, he_sec⟩ := sahaEvenLift_spec hd hs₀_stab hs₀_sec (k + 1) (by omega)
        (by omega)
      have ho_stab : sahaOddLift d k ∈ vertexStabilizer (sahaGroup d) [⟨0, by omega⟩] :=
        levelStabilizer_le_vertexStabilizer (sahaGroup d) [⟨0, by omega⟩] ho_mem
      refine ⟨(sahaOddLift d k)⁻¹ * sahaEvenLift d s₀ (k + 1),
        (vertexStabilizer (sahaGroup d) [⟨0, by omega⟩]).mul_mem
          ((vertexStabilizer (sahaGroup d) [⟨0, by omega⟩]).inv_mem ho_stab) he_mem, ?_⟩
      have hd1 : List.drop 1 (List.take ((2 * k + 1) + 1) (List.finRange d)) =
          List.drop 1 (List.take (2 * k + 1) (List.finRange d)) ++ [⟨2 * k + 1, by omega⟩] :=
        drop_one_take_succ (by omega) (by omega)
      have hd2 : List.drop 1 (List.take (2 * k + 1) (List.finRange d)) =
          List.drop 1 (List.take (2 * k) (List.finRange d)) ++ [⟨2 * k, by omega⟩] :=
        drop_one_take_succ (by omega) (by omega)
      rw [restrict_singleton, restrictLetter_mul, firstLevelPerm_fix_of_mem_stab he_mem,
        restrictLetter_inv, firstLevelPerm_inv,
        inv_firstLevelPerm_fix (firstLevelPerm_fix_of_mem_stab ho_stab), ho_sec, he_sec,
        show 2 * (k + 1) = (2 * k + 1) + 1 by omega, hd1, hd2,
        sahaPosEval_append, sahaPosEval_append, sahaPosEval_append, sahaPosEval_singleton,
        inv_mul_cancel_left, ← hjk, sahaPosEval_singleton]

/-- For odd $d \ge 3$, Saha and Krishna's group $G_d$ is a fractal subgroup of
$\mathrm{Aut}(\mathrm{Fin}(d)^*)$. -/
theorem isFractal_sahaGroup {d : ℕ} (hd : 3 ≤ d) (hodd : Odd d) : IsFractal (sahaGroup d) :=
  (isFractal_and_isLevelTransitive_of_actsTransitivelyOnLevel_one (isSelfSimilar_sahaGroup d)
    (actsTransitivelyOnLevel_one_sahaGroup hd)
    (vertexStabilizerSectionSubgroup_singleton_zero_sahaGroup hd hodd)).1

/-- For odd $d \ge 3$, Saha and Krishna's group $G_d$ is level-transitive (spherically
transitive). -/
theorem isLevelTransitive_sahaGroup {d : ℕ} (hd : 3 ≤ d) (hodd : Odd d) :
    IsLevelTransitive (sahaGroup d) :=
  (isFractal_and_isLevelTransitive_of_actsTransitivelyOnLevel_one (isSelfSimilar_sahaGroup d)
    (actsTransitivelyOnLevel_one_sahaGroup hd)
    (vertexStabilizerSectionSubgroup_singleton_zero_sahaGroup hd hodd)).2

/-! ### 2. Commutators, Coordinate Switchers $\xi_i$, and Branch Elements -/

/-- Adjacent generator commutator $\beta_i := [a_i, a_{\mathrm{cycSucc}(i)}]$ in $G_d$. -/
def sahaBeta (d : ℕ) (i : Fin d) : TreeAut (Fin d) :=
  ⁅sahaGen d i, sahaGen d (cycSucc i)⁆

/-- Definitional unfolding of `sahaBeta`. -/
theorem sahaBeta_def (d : ℕ) (i : Fin d) :
    sahaBeta d i = ⁅sahaGen d i, sahaGen d (cycSucc i)⁆ := rfl

/-- `sahaBeta d i` lies in the derived subgroup `⁅sahaGroup d, sahaGroup d⁆`. -/
theorem sahaBeta_mem_commutator (d : ℕ) (i : Fin d) :
    sahaBeta d i ∈ ⁅sahaGroup d, sahaGroup d⁆ :=
  Subgroup.commutator_mem_commutator (sahaGen_mem_sahaGroup d i)
    (sahaGen_mem_sahaGroup d (cycSucc i))

/-- `sahaBeta d i` lies in `sahaGroup d`. -/
theorem sahaBeta_mem_sahaGroup (d : ℕ) (i : Fin d) : sahaBeta d i ∈ sahaGroup d :=
  Subgroup.commutator_le_self (sahaGroup d) (sahaBeta_mem_commutator d i)

/-- First-level permutation of `sahaBeta d i` for $d \ge 3$. -/
@[simp, grind =]
theorem firstLevelPerm_sahaBeta {d : ℕ} (hd : 3 ≤ d) (i : Fin d) :
    (sahaBeta d i).firstLevelPerm =
      Equiv.swap i (cycSucc i) * Equiv.swap i (cycSucc (cycSucc i)) := by
  have h1 : cycSucc i ≠ i := cycSucc_ne_self (by omega) i
  have h2 : cycSucc (cycSucc i) ≠ cycSucc i := cycSucc_ne_self (by omega) (cycSucc i)
  have h3 : cycSucc (cycSucc i) ≠ i := cycSucc_cycSucc_ne_self hd i
  rw [sahaBeta_def, commutatorElement_def]
  ext x
  simp only [firstLevelPerm_mul, firstLevelPerm_inv, firstLevelPerm_sahaGen, Equiv.swap_inv,
    Equiv.Perm.mul_apply, Equiv.swap_apply_def]
  by_cases hxi : x = i
  · subst hxi; grind
  · by_cases hx1 : x = cycSucc i
    · subst hx1; grind
    · by_cases hx2 : x = cycSucc (cycSucc i)
      · subst hx2; grind
      · simp [hxi, hx1, hx2]

/-- First-level section of `sahaBeta d i` for $d \ge 3$: `sahaGen d (cycSucc i)` at `cycSucc i`,
`(sahaGen d (cycSucc i))⁻¹` at `cycSucc (cycSucc i)`, and `1` elsewhere. -/
theorem restrictLetter_sahaBeta {d : ℕ} (hd : 3 ≤ d) (i x : Fin d) :
    (sahaBeta d i).restrictLetter x =
      if x = cycSucc i then sahaGen d (cycSucc i)
      else if x = cycSucc (cycSucc i) then (sahaGen d (cycSucc i))⁻¹ else 1 := by
  have h1 : cycSucc i ≠ i := cycSucc_ne_self (by omega) i
  have h2 : cycSucc (cycSucc i) ≠ cycSucc i := cycSucc_ne_self (by omega) (cycSucc i)
  have h3 : cycSucc (cycSucc i) ≠ i := cycSucc_cycSucc_ne_self hd i
  rw [sahaBeta_def, commutatorElement_def, mul_assoc (sahaGen d i * sahaGen d (cycSucc i))]
  simp only [restrictLetter_mul, firstLevelPerm_mul, firstLevelPerm_inv, firstLevelPerm_sahaGen,
    Equiv.swap_inv, restrictLetter_sahaGen, restrictLetter_sahaGen_inv, Equiv.Perm.mul_apply,
    Equiv.swap_apply_def]
  split_ifs
  all_goals first | grind | group

/-- For $d \ge 3$, every `sahaBeta d i` is non-identity. -/
theorem sahaBeta_ne_one {d : ℕ} (hd : 3 ≤ d) (i : Fin d) : sahaBeta d i ≠ 1 := by
  intro h
  have hp := congrArg (fun g : TreeAut (Fin d) ↦ g.firstLevelPerm i) h
  rw [firstLevelPerm_sahaBeta hd, Equiv.Perm.mul_apply, Equiv.swap_apply_left,
    Equiv.swap_apply_of_ne_of_ne (cycSucc_cycSucc_ne_self hd i) (cycSucc_ne_self (by omega) _),
    firstLevelPerm_one, Equiv.Perm.one_apply] at hp
  exact cycSucc_cycSucc_ne_self hd i hp

private theorem firstLevelPerm_commutator_sq (d : ℕ) (k : Fin d) :
    ⁅(sahaGen d k) ^ 2, sahaGen d (cycSucc k)⁆.firstLevelPerm = 1 := by
  rw [commutatorElement_def, firstLevelPerm_mul, firstLevelPerm_mul, firstLevelPerm_mul,
    firstLevelPerm_inv, firstLevelPerm_inv, firstLevelPerm_sahaGen_sq, one_mul, inv_one, mul_one,
    mul_inv_cancel]

private theorem restrictLetter_commutator_sq {d : ℕ} (hd : 3 ≤ d) (k x : Fin d) :
    ⁅(sahaGen d k) ^ 2, sahaGen d (cycSucc k)⁆.restrictLetter x =
      if x = cycSucc k then sahaGen d k * sahaGen d (cycSucc k)
      else if x = cycSucc (cycSucc k) then (sahaGen d k)⁻¹ * (sahaGen d (cycSucc k))⁻¹
      else 1 := by
  have h1 : cycSucc k ≠ k := cycSucc_ne_self (by omega) k
  have h2 : cycSucc (cycSucc k) ≠ cycSucc k := cycSucc_ne_self (by omega) (cycSucc k)
  have h3 : cycSucc (cycSucc k) ≠ k := cycSucc_cycSucc_ne_self hd k
  have hsq_inv : ∀ y : Fin d, (((sahaGen d k) ^ 2)⁻¹).restrictLetter y =
      (((sahaGen d k) ^ 2).restrictLetter y)⁻¹ := fun y ↦ by
    rw [restrictLetter_inv, firstLevelPerm_inv, firstLevelPerm_sahaGen_sq, inv_one,
      Equiv.Perm.one_apply]
  rw [commutatorElement_def, mul_assoc ((sahaGen d k) ^ 2)]
  simp only [restrictLetter_mul, firstLevelPerm_mul, firstLevelPerm_inv, firstLevelPerm_sahaGen_sq,
    firstLevelPerm_sahaGen, Equiv.swap_inv, inv_one, mul_one, Equiv.Perm.one_apply, hsq_inv,
    restrictLetter_sahaGen, restrictLetter_sahaGen_inv]
  by_cases hxk : x = k
  · subst hxk
    rw [Equiv.swap_apply_of_ne_of_ne h1.symm h3.symm, restrictLetter_sahaGen_sq (by omega),
      restrictLetter_sahaGen_sq (by omega)]
    split_ifs
    all_goals first | grind | group
  · by_cases hx1 : x = cycSucc k
    · subst hx1
      rw [Equiv.swap_apply_left, restrictLetter_sahaGen_sq (by omega),
        restrictLetter_sahaGen_sq (by omega)]
      split_ifs
      all_goals first | grind | group
    · by_cases hx2 : x = cycSucc (cycSucc k)
      · subst hx2
        rw [Equiv.swap_apply_right, restrictLetter_sahaGen_sq (by omega),
          restrictLetter_sahaGen_sq (by omega)]
        split_ifs
        all_goals first | grind | group
      · rw [Equiv.swap_apply_of_ne_of_ne hx1 hx2, restrictLetter_sahaGen_sq (by omega),
          restrictLetter_sahaGen_sq (by omega)]
        split_ifs
        all_goals first | grind | group

/-- Pure first-level permutation switcher $\xi_i \in G_d'$ acting on level $1$ by
$(i\ \mathrm{cycSucc}^2(i))(\mathrm{cycSucc}(i)\ \mathrm{cycSucc}^3(i))$ with all sections equal
to $1$. -/
def sahaXi (d : ℕ) (i : Fin d) : TreeAut (Fin d) :=
  (sahaBeta d i * sahaBeta d (cycSucc i)) *
    ⁅(sahaGen d (cycSucc i)) ^ 2, sahaGen d (cycSucc (cycSucc i))⁆⁻¹

/-- Definitional unfolding of `sahaXi`. -/
theorem sahaXi_def (d : ℕ) (i : Fin d) :
    sahaXi d i = (sahaBeta d i * sahaBeta d (cycSucc i)) *
      ⁅(sahaGen d (cycSucc i)) ^ 2, sahaGen d (cycSucc (cycSucc i))⁆⁻¹ := rfl

/-- `sahaXi d i` lies in the derived subgroup `⁅sahaGroup d, sahaGroup d⁆`. -/
theorem sahaXi_mem_commutator (d : ℕ) (i : Fin d) :
    sahaXi d i ∈ ⁅sahaGroup d, sahaGroup d⁆ :=
  (⁅sahaGroup d, sahaGroup d⁆).mul_mem
    ((⁅sahaGroup d, sahaGroup d⁆).mul_mem (sahaBeta_mem_commutator d i)
      (sahaBeta_mem_commutator d (cycSucc i)))
    ((⁅sahaGroup d, sahaGroup d⁆).inv_mem
      (Subgroup.commutator_mem_commutator
        ((sahaGroup d).pow_mem (sahaGen_mem_sahaGroup d _) 2) (sahaGen_mem_sahaGroup d _)))

/-- `sahaXi d i` lies in `sahaGroup d`. -/
theorem sahaXi_mem_sahaGroup (d : ℕ) (i : Fin d) : sahaXi d i ∈ sahaGroup d :=
  Subgroup.commutator_le_self (sahaGroup d) (sahaXi_mem_commutator d i)

/-- First-level permutation of `sahaXi d i` for $d \ge 3$. -/
@[simp, grind =]
theorem firstLevelPerm_sahaXi {d : ℕ} (hd : 3 ≤ d) (i : Fin d) :
    (sahaXi d i).firstLevelPerm =
      Equiv.swap i (cycSucc (cycSucc i)) *
        Equiv.swap (cycSucc i) (cycSucc (cycSucc (cycSucc i))) := by
  have h01 : i ≠ cycSucc i := (cycSucc_ne_self (by omega) i).symm
  have h12 : cycSucc i ≠ cycSucc (cycSucc i) := (cycSucc_ne_self (by omega) _).symm
  have h02 : i ≠ cycSucc (cycSucc i) := (cycSucc_cycSucc_ne_self hd i).symm
  have h23 : cycSucc (cycSucc i) ≠ cycSucc (cycSucc (cycSucc i)) :=
    (cycSucc_ne_self (by omega) _).symm
  have h13 : cycSucc i ≠ cycSucc (cycSucc (cycSucc i)) := (cycSucc_cycSucc_ne_self hd _).symm
  rw [sahaXi_def, firstLevelPerm_mul, firstLevelPerm_mul, firstLevelPerm_inv,
    firstLevelPerm_commutator_sq, inv_one, mul_one, firstLevelPerm_sahaBeta hd,
    firstLevelPerm_sahaBeta hd]
  ext x
  simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_def]
  rcases Nat.eq_or_lt_of_le hd with rfl | hd4
  · rw [cycShiftEquiv_three_cube]
    by_cases hxi : x = i
    · subst hxi; grind
    · by_cases hx1 : x = cycSucc i
      · subst hx1; grind
      · have hx2 : x = cycSucc (cycSucc i) := by
          have := i.2; have := (cycSucc i).2; have := (cycSucc (cycSucc i)).2; have := x.2
          ext; omega
        subst hx2; grind
  · have h03 : i ≠ cycSucc (cycSucc (cycSucc i)) :=
      cycShiftEquiv_pow_ne (a := 0) (b := 3) (by omega) (by omega) i
    by_cases hxi : x = i
    · subst hxi; grind
    · by_cases hx1 : x = cycSucc i
      · subst hx1; grind
      · by_cases hx2 : x = cycSucc (cycSucc i)
        · subst hx2; grind
        · by_cases hx3 : x = cycSucc (cycSucc (cycSucc i))
          · subst hx3; grind
          · simp [hxi, hx1, hx2, hx3]

/-- Every first-level section of `sahaXi d i` is trivial for $d \ge 3$. -/
@[simp, grind =]
theorem restrictLetter_sahaXi {d : ℕ} (hd : 3 ≤ d) (i x : Fin d) :
    (sahaXi d i).restrictLetter x = 1 := by
  have h01 : i ≠ cycSucc i := (cycSucc_ne_self (by omega) i).symm
  have h02 : i ≠ cycSucc (cycSucc i) := (cycSucc_cycSucc_ne_self hd i).symm
  have h12 : cycSucc i ≠ cycSucc (cycSucc i) := (cycSucc_ne_self (by omega) _).symm
  have h23 : cycSucc (cycSucc i) ≠ cycSucc (cycSucc (cycSucc i)) :=
    (cycSucc_ne_self (by omega) _).symm
  have h13 : cycSucc i ≠ cycSucc (cycSucc (cycSucc i)) := (cycSucc_cycSucc_ne_self hd _).symm
  rw [sahaXi_def, restrictLetter_mul, firstLevelPerm_inv, firstLevelPerm_commutator_sq, inv_one,
    Equiv.Perm.one_apply, restrictLetter_inv, firstLevelPerm_inv, firstLevelPerm_commutator_sq,
    inv_one, Equiv.Perm.one_apply, restrictLetter_mul, firstLevelPerm_sahaBeta hd,
    restrictLetter_sahaBeta hd, restrictLetter_sahaBeta hd, restrictLetter_commutator_sq hd,
    Equiv.Perm.mul_apply, Equiv.swap_apply_def, Equiv.swap_apply_def]
  split_ifs
  all_goals first | grind | group

/-- Wreath representation of `sahaXi d i` for $d \ge 3$. -/
theorem eq_wreathMk_sahaXi {d : ℕ} (hd : 3 ≤ d) (i : Fin d) :
    sahaXi d i = wreathMk (Equiv.swap i (cycSucc (cycSucc i)) *
      Equiv.swap (cycSucc i) (cycSucc (cycSucc (cycSucc i)))) 1 :=
  treeAut_ext_firstLevel (firstLevelPerm_sahaXi hd i) fun x ↦ by
    rw [restrictLetter_sahaXi hd, restrictLetter_wreathMk, Pi.one_apply]

/-- For $d \ge 3$, every `sahaXi d i` is non-identity. -/
theorem sahaXi_ne_one {d : ℕ} (hd : 3 ≤ d) (i : Fin d) : sahaXi d i ≠ 1 := by
  intro h
  have hp := congrArg (fun g : TreeAut (Fin d) ↦ g.firstLevelPerm i) h
  rcases Nat.eq_or_lt_of_le hd with rfl | hd4
  · rw [firstLevelPerm_sahaXi (by omega)] at hp
    revert hp
    fin_cases i <;> decide
  · have h03 : i ≠ cycSucc (cycSucc (cycSucc i)) :=
      cycShiftEquiv_pow_ne (a := 0) (b := 3) (by omega) (by omega) i
    rw [firstLevelPerm_sahaXi hd, Equiv.Perm.mul_apply,
      Equiv.swap_apply_of_ne_of_ne (cycSucc_ne_self (by omega) i).symm h03,
      Equiv.swap_apply_left, firstLevelPerm_one, Equiv.Perm.one_apply] at hp
    exact cycSucc_cycSucc_ne_self hd i hp

/-- For $d \ge 4$, `sahaXi d i` is an involution (`sahaXi d i ^ 2 = 1`). -/
theorem sahaXi_sq_eq_one_of_four_le {d : ℕ} (hd : 4 ≤ d) (i : Fin d) : sahaXi d i ^ 2 = 1 := by
  have h01 : i ≠ cycSucc i := (cycSucc_ne_self (by omega) i).symm
  have h02 : i ≠ cycSucc (cycSucc i) := (cycSucc_cycSucc_ne_self (by omega) i).symm
  have h03 : i ≠ cycSucc (cycSucc (cycSucc i)) :=
    cycShiftEquiv_pow_ne (a := 0) (b := 3) (by omega) (by omega) i
  have h12 : cycSucc i ≠ cycSucc (cycSucc i) := (cycSucc_ne_self (by omega) _).symm
  have h23 : cycSucc (cycSucc i) ≠ cycSucc (cycSucc (cycSucc i)) :=
    (cycSucc_ne_self (by omega) _).symm
  have hdisj : Equiv.Perm.Disjoint (Equiv.swap i (cycSucc (cycSucc i)))
      (Equiv.swap (cycSucc i) (cycSucc (cycSucc (cycSucc i)))) := by
    intro x
    by_cases hx0 : x = i
    · subst hx0; right; exact Equiv.swap_apply_of_ne_of_ne h01 h03
    · by_cases hx2 : x = cycSucc (cycSucc i)
      · subst hx2; right; exact Equiv.swap_apply_of_ne_of_ne h12.symm h23
      · left; exact Equiv.swap_apply_of_ne_of_ne hx0 hx2
  rw [eq_wreathMk_sahaXi (by omega) i]
  refine treeAut_ext_firstLevel ?_ fun x ↦ ?_
  · rw [firstLevelPerm_pow, firstLevelPerm_wreathMk, firstLevelPerm_one, hdisj.commute.mul_pow,
      sq, sq, Equiv.swap_mul_self, Equiv.swap_mul_self, one_mul]
  · simp [sq, restrictLetter_wreathMk]

/-- For $d = 3$, `sahaXi 3 i` has cube equal to `1`. -/
theorem sahaXi_cube_eq_one_three (i : Fin 3) : sahaXi 3 i ^ 3 = 1 := by
  rw [eq_wreathMk_sahaXi (by omega) i]
  refine treeAut_ext_firstLevel ?_ fun x ↦ ?_
  · rw [firstLevelPerm_pow, firstLevelPerm_wreathMk, firstLevelPerm_one]
    fin_cases i <;> decide
  · simp [pow_succ, restrictLetter_wreathMk]

/-- Auxiliary switcher elements $g_i \in G_d'$ (`sahaG d i`) mapping $i \mapsto \mathrm{cycPred}(i)$
while fixing $\mathrm{cycSucc}(i)$ for odd $d \ge 5$, and equal to `sahaXi 3 i` for $d = 3$. -/
def sahaG (d : ℕ) (i : Fin d) : TreeAut (Fin d) :=
  if d = 3 then sahaXi d i
  else
    sahaXi d ((cycShiftEquiv d ^ (d - 3)) i) *
      ((List.range ((d - 3) / 2)).reverse.map fun k ↦
        sahaXi d ((cycShiftEquiv d ^ (2 * k)) i) *
          sahaXi d ((cycShiftEquiv d ^ (2 * k + 1)) i)).prod

/-- `sahaG d i` lies in the derived subgroup `⁅sahaGroup d, sahaGroup d⁆`. -/
theorem sahaG_mem_commutator (d : ℕ) (i : Fin d) : sahaG d i ∈ ⁅sahaGroup d, sahaGroup d⁆ := by
  rw [sahaG]
  split_ifs
  · exact sahaXi_mem_commutator d i
  · refine (⁅sahaGroup d, sahaGroup d⁆).mul_mem (sahaXi_mem_commutator d _)
      (Subgroup.list_prod_mem _ fun g hg ↦ ?_)
    rw [List.mem_map] at hg
    obtain ⟨k, _, rfl⟩ := hg
    exact (⁅sahaGroup d, sahaGroup d⁆).mul_mem (sahaXi_mem_commutator d _)
      (sahaXi_mem_commutator d _)

/-- `sahaG d i` lies in `sahaGroup d`. -/
theorem sahaG_mem_sahaGroup (d : ℕ) (i : Fin d) : sahaG d i ∈ sahaGroup d :=
  Subgroup.commutator_le_self (sahaGroup d) (sahaG_mem_commutator d i)

/-- Every first-level section of `sahaG d i` is trivial for $d \ge 3$. -/
@[simp, grind =]
theorem restrictLetter_sahaG {d : ℕ} (hd : 3 ≤ d) (i x : Fin d) :
    (sahaG d i).restrictLetter x = 1 := by
  rw [sahaG]
  split_ifs
  · exact restrictLetter_sahaXi hd i x
  · have hprod : ∀ (L : List ℕ) (y : Fin d),
        ((L.map fun k ↦ sahaXi d ((cycShiftEquiv d ^ (2 * k)) i) *
          sahaXi d ((cycShiftEquiv d ^ (2 * k + 1)) i)).prod).restrictLetter y = 1 := by
      intro L
      induction L with
      | nil => intro y; simp
      | cons k L ih =>
        intro y
        rw [List.map_cons, List.prod_cons, restrictLetter_mul, ih, restrictLetter_mul,
          restrictLetter_sahaXi hd, restrictLetter_sahaXi hd, one_mul, one_mul]
    rw [restrictLetter_mul, restrictLetter_sahaXi hd, hprod, one_mul]

private theorem sahaShiftStep_perm {d : ℕ} (hd : 5 ≤ d) (j : Fin d) :
    (sahaXi d j * sahaXi d (cycSucc j)).firstLevelPerm j = (cycShiftEquiv d ^ 2) j ∧
      ∀ y : Fin d, y ≠ j → y ≠ (cycShiftEquiv d ^ 2) j → y ≠ (cycShiftEquiv d ^ 4) j →
        (sahaXi d j * sahaXi d (cycSucc j)).firstLevelPerm y = y := by
  set j₀ := j
  set j₁ := cycSucc j₀
  set j₂ := cycSucc j₁
  set j₃ := cycSucc j₂
  set j₄ := cycSucc j₃
  have h01 : j₀ ≠ j₁ := cycShiftEquiv_pow_ne (a := 0) (b := 1) (by omega) (by omega) j
  have h02 : j₀ ≠ j₂ := cycShiftEquiv_pow_ne (a := 0) (b := 2) (by omega) (by omega) j
  have h03 : j₀ ≠ j₃ := cycShiftEquiv_pow_ne (a := 0) (b := 3) (by omega) (by omega) j
  have h04 : j₀ ≠ j₄ := cycShiftEquiv_pow_ne (a := 0) (b := 4) (by omega) (by omega) j
  have h12 : j₁ ≠ j₂ := cycShiftEquiv_pow_ne (a := 1) (b := 2) (by omega) (by omega) j
  have h13 : j₁ ≠ j₃ := cycShiftEquiv_pow_ne (a := 1) (b := 3) (by omega) (by omega) j
  have h14 : j₁ ≠ j₄ := cycShiftEquiv_pow_ne (a := 1) (b := 4) (by omega) (by omega) j
  have h23 : j₂ ≠ j₃ := cycShiftEquiv_pow_ne (a := 2) (b := 3) (by omega) (by omega) j
  have h24 : j₂ ≠ j₄ := cycShiftEquiv_pow_ne (a := 2) (b := 4) (by omega) (by omega) j
  have h34 : j₃ ≠ j₄ := cycShiftEquiv_pow_ne (a := 3) (b := 4) (by omega) (by omega) j
  rw [firstLevelPerm_mul, firstLevelPerm_sahaXi (by omega), firstLevelPerm_sahaXi (by omega)]
  refine ⟨?_, fun y hy0 hy2 hy4 ↦ ?_⟩
  · change (Equiv.swap j₀ j₂ * Equiv.swap j₁ j₃)
      ((Equiv.swap j₁ j₃ * Equiv.swap j₂ j₄) j₀) = j₂
    simp [Equiv.swap_apply_def, h01, h02, h03, h04]
  · change (Equiv.swap j₀ j₂ * Equiv.swap j₁ j₃)
      ((Equiv.swap j₁ j₃ * Equiv.swap j₂ j₄) y) = y
    have hy2' : y ≠ j₂ := hy2
    have hy4' : y ≠ j₄ := hy4
    by_cases hy1 : y = j₁
    · subst hy1
      simp [Equiv.swap_apply_def, h01.symm, h12, h14]
    · by_cases hy3 : y = j₃
      · subst hy3
        simp [Equiv.swap_apply_def, h03.symm, h23.symm, h34]
      · simp [Equiv.swap_apply_def, hy0, hy1, hy2', hy3, hy4']

/-- For odd $d \ge 5$, `sahaG d i` acts on level $1$ by sending `i` to `cycPred i` and fixing
`cycSucc i`. -/
theorem firstLevelPerm_sahaG_of_five_le {d : ℕ} (hd : 5 ≤ d) (hodd : Odd d) (i : Fin d) :
    (sahaG d i).firstLevelPerm i = cycPred i ∧
      (sahaG d i).firstLevelPerm (cycSucc i) = cycSucc i := by
  have hd3 : d ≠ 3 := by omega
  simp only [sahaG, hd3, ↓reduceIte]
  set f : ℕ → TreeAut (Fin d) := fun k ↦
    sahaXi d ((cycShiftEquiv d ^ (2 * k)) i) * sahaXi d ((cycShiftEquiv d ^ (2 * k + 1)) i)
  have hchain : ∀ m : ℕ, 2 * m ≤ d - 3 →
      (((List.range m).reverse.map f).prod).firstLevelPerm i = (cycShiftEquiv d ^ (2 * m)) i ∧
        (((List.range m).reverse.map f).prod).firstLevelPerm (cycSucc i) = cycSucc i := by
    intro m hm
    induction m with
    | zero => simp
    | succ m ih =>
      obtain ⟨ih_i, ih_s⟩ := ih (by omega)
      rw [List.range_succ, List.reverse_append, List.reverse_singleton, List.singleton_append,
        List.map_cons, List.prod_cons, firstLevelPerm_mul, Equiv.Perm.mul_apply, ih_i,
        Equiv.Perm.mul_apply, ih_s]
      have hstep := sahaShiftStep_perm hd ((cycShiftEquiv d ^ (2 * m)) i)
      refine ⟨?_, ?_⟩
      · have h2 : (cycShiftEquiv d ^ 2) ((cycShiftEquiv d ^ (2 * m)) i) =
            (cycShiftEquiv d ^ (2 * (m + 1))) i := by
          rw [← Equiv.Perm.mul_apply, ← pow_add, show 2 + 2 * m = 2 * (m + 1) by omega]
        have hstep1 : (f m).firstLevelPerm ((cycShiftEquiv d ^ (2 * m)) i) =
            (cycShiftEquiv d ^ 2) ((cycShiftEquiv d ^ (2 * m)) i) := by
          simpa [f, pow_succ', Equiv.Perm.mul_apply, cycShiftEquiv_apply] using hstep.1
        exact hstep1.trans h2
      · have hne0 : cycSucc i ≠ (cycShiftEquiv d ^ (2 * m)) i := by
          change (cycShiftEquiv d ^ 1) i ≠ (cycShiftEquiv d ^ (2 * m)) i
          rcases Nat.eq_zero_or_pos m with rfl | hm_pos
          · exact (cycShiftEquiv_pow_ne (a := 0) (b := 1) (by omega) (by omega) i).symm
          · exact cycShiftEquiv_pow_ne (a := 1) (b := 2 * m) (by omega) (by omega) i
        have hne2 : cycSucc i ≠ (cycShiftEquiv d ^ 2) ((cycShiftEquiv d ^ (2 * m)) i) := by
          rw [← Equiv.Perm.mul_apply, ← pow_add]
          exact cycShiftEquiv_pow_ne (a := 1) (b := 2 + 2 * m) (by omega) (by omega) i
        have hne4 : cycSucc i ≠ (cycShiftEquiv d ^ 4) ((cycShiftEquiv d ^ (2 * m)) i) := by
          rw [← Equiv.Perm.mul_apply, ← pow_add]
          exact cycShiftEquiv_pow_ne (a := 1) (b := 4 + 2 * m) (by omega) (by omega) i
        simpa [f, pow_succ', Equiv.Perm.mul_apply, cycShiftEquiv_apply] using
          hstep.2 (cycSucc i) hne0 hne2 hne4
  have h2m : 2 * ((d - 3) / 2) = d - 3 := by obtain ⟨t, rfl⟩ := hodd; omega
  obtain ⟨hi_mid, hs_mid⟩ := hchain ((d - 3) / 2) (by omega)
  rw [h2m] at hi_mid
  rw [firstLevelPerm_mul, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hi_mid, hs_mid,
    firstLevelPerm_sahaXi (by omega)]
  set t := (cycShiftEquiv d ^ (d - 3)) i
  have h_t_ne1 : t ≠ cycSucc t := (cycSucc_ne_self (by omega) t).symm
  have h_t_ne3 : t ≠ cycSucc (cycSucc (cycSucc t)) :=
    cycShiftEquiv_pow_ne (a := 0) (b := 3) (by omega) (by omega) t
  have h_s_ne_t : cycSucc i ≠ t :=
    cycShiftEquiv_pow_ne (a := 1) (b := d - 3) (by omega) (by omega) i
  have h_s_ne_t2 : cycSucc i ≠ cycSucc (cycSucc t) := by
    change (cycShiftEquiv d ^ 1) i ≠ (cycShiftEquiv d ^ 2) ((cycShiftEquiv d ^ (d - 3)) i)
    rw [← Equiv.Perm.mul_apply, ← pow_add, show 2 + (d - 3) = d - 1 by omega]
    exact cycShiftEquiv_pow_ne (a := 1) (b := d - 1) (by omega) (by omega) i
  have h_s_ne_t1 : cycSucc i ≠ cycSucc t := by
    change (cycShiftEquiv d ^ 1) i ≠ cycShiftEquiv d ((cycShiftEquiv d ^ (d - 3)) i)
    rw [← Equiv.Perm.mul_apply, ← pow_succ', show d - 3 + 1 = d - 2 by omega]
    exact cycShiftEquiv_pow_ne (a := 1) (b := d - 2) (by omega) (by omega) i
  have h_s_ne_t3 : cycSucc i ≠ cycSucc (cycSucc (cycSucc t)) := by
    have h : cycSucc (cycSucc (cycSucc t)) = i := by
      change (cycShiftEquiv d ^ 3) ((cycShiftEquiv d ^ (d - 3)) i) = _
      rw [← Equiv.Perm.mul_apply, ← pow_add, show 3 + (d - 3) = d by omega,
        cycShiftEquiv_pow_self, Equiv.Perm.one_apply]
    rw [h]
    exact cycSucc_ne_self (by omega) i
  refine ⟨?_, ?_⟩
  · rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne h_t_ne1 h_t_ne3, Equiv.swap_apply_left]
    change (cycShiftEquiv d ^ 2) ((cycShiftEquiv d ^ (d - 3)) i) = cycPred i
    rw [← Equiv.Perm.mul_apply, ← pow_add, show 2 + (d - 3) = d - 1 by omega,
      cycShiftEquiv_pow_pred (by omega)]
  · rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne h_s_ne_t1 h_s_ne_t3,
      Equiv.swap_apply_of_ne_of_ne h_s_ne_t h_s_ne_t2]

/-! ### 3. Weakly Regular Branch Structure over $G_d'$ -/

private theorem firstLevelPerm_rigidLift_singleton {X : Type*} (a : X) (h : TreeAut X) :
    (rigidLift [a] h).firstLevelPerm = 1 := by
  classical
  ext y
  by_cases hy : y = a
  · subst hy
    have h1 := apply_singleton (rigidLift [y] h) y
    rw [rigidLift_apply_self, List.singleton_inj] at h1
    exact h1.symm
  · have hnot : ¬ [a] <+: [y] := fun hp ↦ hy (List.cons_prefix_cons.mp hp).1.symm
    have h1 := apply_singleton (rigidLift [a] h) y
    rw [rigidLift_apply_of_not_prefix hnot, List.singleton_inj] at h1
    exact h1.symm

private theorem restrictLetter_rigidLift_singleton {X : Type*} [DecidableEq X] (a : X)
    (h : TreeAut X) (y : X) :
    (rigidLift [a] h).restrictLetter y = if y = a then h else 1 := by
  by_cases hy : y = a
  · subst hy
    simp only [↓reduceIte, ← restrict_singleton]
    exact restrict_rigidLift_self [y] h
  · simp only [hy, ↓reduceIte, ← restrict_singleton]
    refine ((eq_restrict_iff (rigidLift [a] h) [y]).mpr fun w ↦ ?_).symm
    have hnot_yw : ¬ [a] <+: [y] ++ w := fun hp ↦ hy (List.cons_prefix_cons.mp hp).1.symm
    have hnot_y : ¬ [a] <+: [y] := fun hp ↦ hy (List.cons_prefix_cons.mp hp).1.symm
    rw [rigidLift_apply_of_not_prefix hnot_yw, rigidLift_apply_of_not_prefix hnot_y,
      TreeAut.one_apply]

/-- For odd $d \ge 3$ and any $i \in \mathrm{Fin}\,d$, the single-coordinate rigid lift of
$\beta_i = [a_i, a_{\mathrm{cycSucc}(i)}]$ at $[i]$ lies in the derived subgroup
`⁅sahaGroup d, sahaGroup d⁆`. -/
theorem rigidLift_sahaBeta_mem_commutator {d : ℕ} (hd : 3 ≤ d) (hodd : Odd d) (i : Fin d) :
    rigidLift [i] (sahaBeta d i) ∈ ⁅sahaGroup d, sahaGroup d⁆ := by
  set i₁ := cycSucc i
  set i₂ := cycSucc i₁
  have h01 : i ≠ i₁ := (cycSucc_ne_self (by omega) i).symm
  have h12 : i₁ ≠ i₂ := (cycSucc_ne_self (by omega) i₁).symm
  have h02 : i ≠ i₂ := (cycSucc_cycSucc_ne_self hd i).symm
  let K := ⁅(sahaGen d i) ^ 2, sahaGen d i₁⁆
  have hK_perm : K.firstLevelPerm = 1 := firstLevelPerm_commutator_sq d i
  let C := (sahaGen d i)⁻¹ * K * sahaGen d i
  have hC_mem : C ∈ ⁅sahaGroup d, sahaGroup d⁆ := by
    have hconj : C = ⁅(sahaGen d i)⁻¹ * (sahaGen d i) ^ 2 * sahaGen d i,
        (sahaGen d i)⁻¹ * sahaGen d i₁ * sahaGen d i⁆ := by
      simp [C, K, commutatorElement_def, mul_assoc]
    rw [hconj]
    exact Subgroup.commutator_mem_commutator
      ((sahaGroup d).mul_mem
        ((sahaGroup d).mul_mem ((sahaGroup d).inv_mem (sahaGen_mem_sahaGroup d i))
          ((sahaGroup d).pow_mem (sahaGen_mem_sahaGroup d i) 2))
        (sahaGen_mem_sahaGroup d i))
      ((sahaGroup d).mul_mem
        ((sahaGroup d).mul_mem ((sahaGroup d).inv_mem (sahaGen_mem_sahaGroup d i))
          (sahaGen_mem_sahaGroup d i₁))
        (sahaGen_mem_sahaGroup d i))
  have hC_perm : C.firstLevelPerm = 1 := by
    dsimp only [C]
    rw [firstLevelPerm_mul, firstLevelPerm_mul, hK_perm, mul_one, firstLevelPerm_inv,
      inv_mul_cancel]
  have hC_sec : ∀ x : Fin d, C.restrictLetter x =
      if x = i then sahaGen d i₁ * sahaGen d i
      else if x = i₂ then (sahaGen d i)⁻¹ * (sahaGen d i₁)⁻¹
      else 1 := by
    intro x
    dsimp only [C]
    rw [mul_assoc (sahaGen d i)⁻¹, restrictLetter_mul, firstLevelPerm_mul, hK_perm, one_mul,
      firstLevelPerm_sahaGen, restrictLetter_mul, firstLevelPerm_sahaGen,
      restrictLetter_commutator_sq hd]
    simp only [restrictLetter_sahaGen, restrictLetter_sahaGen_inv]
    dsimp only [i₁, i₂] at *
    by_cases hxi : x = i
    · rw [hxi, Equiv.swap_apply_left]
      split_ifs
      all_goals first | grind | group
    · by_cases hx1 : x = cycSucc i
      · rw [hx1, Equiv.swap_apply_right]
        split_ifs
        all_goals first | grind | group
      · by_cases hx2 : x = cycSucc (cycSucc i)
        · rw [hx2, Equiv.swap_apply_of_ne_of_ne h02.symm h12.symm]
          split_ifs
          all_goals grind
        · rw [Equiv.swap_apply_of_ne_of_ne hxi hx1]
          split_ifs
          grind
  rcases Nat.eq_or_lt_of_le hd with rfl | hd4
  · have hxi_perm : (sahaXi 3 i).firstLevelPerm i = i₁ ∧
        (sahaXi 3 i).firstLevelPerm i₁ = i₂ ∧
        (sahaXi 3 i).firstLevelPerm i₂ = i := by
      rw [firstLevelPerm_sahaXi (by omega)]
      fin_cases i <;> decide
    have hxi_inv_perm : (sahaXi 3 i)⁻¹.firstLevelPerm i = i₂ ∧
        (sahaXi 3 i)⁻¹.firstLevelPerm i₁ = i ∧
        (sahaXi 3 i)⁻¹.firstLevelPerm i₂ = i₁ := by
      rw [firstLevelPerm_inv]
      exact ⟨(sahaXi 3 i).firstLevelPerm.symm_apply_eq.mpr hxi_perm.2.2.symm,
        (sahaXi 3 i).firstLevelPerm.symm_apply_eq.mpr hxi_perm.1.symm,
        (sahaXi 3 i).firstLevelPerm.symm_apply_eq.mpr hxi_perm.2.1.symm⟩
    let L := ((sahaXi 3 i)⁻¹ * K * sahaXi 3 i) * (sahaXi 3 i * C * (sahaXi 3 i)⁻¹)
    have hL_mem : L ∈ ⁅sahaGroup 3, sahaGroup 3⁆ := by
      have h1 : (sahaXi 3 i)⁻¹ * K * sahaXi 3 i ∈ ⁅sahaGroup 3, sahaGroup 3⁆ := by
        have : (sahaXi 3 i)⁻¹ * K * sahaXi 3 i =
            ⁅(sahaXi 3 i)⁻¹ * (sahaGen 3 i) ^ 2 * sahaXi 3 i,
              (sahaXi 3 i)⁻¹ * sahaGen 3 i₁ * sahaXi 3 i⁆ := by
          simp [K, commutatorElement_def, mul_assoc]
        rw [this]
        exact Subgroup.commutator_mem_commutator
          ((sahaGroup 3).mul_mem
            ((sahaGroup 3).mul_mem ((sahaGroup 3).inv_mem (sahaXi_mem_sahaGroup 3 i))
              ((sahaGroup 3).pow_mem (sahaGen_mem_sahaGroup 3 i) 2))
            (sahaXi_mem_sahaGroup 3 i))
          ((sahaGroup 3).mul_mem
            ((sahaGroup 3).mul_mem ((sahaGroup 3).inv_mem (sahaXi_mem_sahaGroup 3 i))
              (sahaGen_mem_sahaGroup 3 i₁))
            (sahaXi_mem_sahaGroup 3 i))
      have h2 : sahaXi 3 i * C * (sahaXi 3 i)⁻¹ ∈ ⁅sahaGroup 3, sahaGroup 3⁆ := by
        have : sahaXi 3 i * C * (sahaXi 3 i)⁻¹ =
            ⁅(sahaXi 3 i * (sahaGen 3 i)⁻¹) * (sahaGen 3 i) ^ 2 *
                (sahaXi 3 i * (sahaGen 3 i)⁻¹)⁻¹,
              (sahaXi 3 i * (sahaGen 3 i)⁻¹) * sahaGen 3 i₁ *
                (sahaXi 3 i * (sahaGen 3 i)⁻¹)⁻¹⁆ := by
          simp [C, K, commutatorElement_def, mul_assoc]
        rw [this]
        have hgi := (sahaGroup 3).mul_mem (sahaXi_mem_sahaGroup 3 i)
          ((sahaGroup 3).inv_mem (sahaGen_mem_sahaGroup 3 i))
        exact Subgroup.commutator_mem_commutator
          ((sahaGroup 3).mul_mem ((sahaGroup 3).mul_mem hgi
            ((sahaGroup 3).pow_mem (sahaGen_mem_sahaGroup 3 i) 2)) ((sahaGroup 3).inv_mem hgi))
          ((sahaGroup 3).mul_mem ((sahaGroup 3).mul_mem hgi (sahaGen_mem_sahaGroup 3 i₁))
            ((sahaGroup 3).inv_mem hgi))
      exact (⁅sahaGroup 3, sahaGroup 3⁆).mul_mem h1 h2
    have hL_eq : rigidLift [i] (sahaBeta 3 i) = L := by
      refine treeAut_ext_firstLevel ?_ fun x ↦ ?_
      · dsimp only [L]
        rw [firstLevelPerm_rigidLift_singleton, firstLevelPerm_mul, firstLevelPerm_mul,
          firstLevelPerm_mul, hK_perm, mul_one, firstLevelPerm_inv, inv_mul_cancel, one_mul,
          firstLevelPerm_mul, firstLevelPerm_mul, hC_perm, mul_one, firstLevelPerm_inv,
          mul_inv_cancel]
      · have hperm2 : (sahaXi 3 i * C * (sahaXi 3 i)⁻¹).firstLevelPerm = 1 := by
          rw [firstLevelPerm_mul, firstLevelPerm_mul, hC_perm, mul_one, firstLevelPerm_inv,
            mul_inv_cancel]
        dsimp only [L]
        rw [restrictLetter_rigidLift_singleton, restrictLetter_mul, hperm2, Equiv.Perm.one_apply,
          restrictLetter_inv_conj_of_restrict_one hK_perm (restrictLetter_sahaXi (by omega) i),
          restrictLetter_conj_of_restrict_one hC_perm (restrictLetter_sahaXi (by omega) i),
          restrictLetter_commutator_sq (by omega), hC_sec]
        by_cases hxi : x = i
        · subst hxi
          rw [hxi_perm.1, hxi_inv_perm.1]
          dsimp only [i₁, i₂] at *
          split_ifs
          all_goals first | grind | (rw [sahaBeta_def, commutatorElement_def]; group)
        · by_cases hx1 : x = i₁
          · subst hx1
            rw [hxi_perm.2.1, hxi_inv_perm.2.1]
            dsimp only [i₁, i₂] at *
            split_ifs
            all_goals first | grind | group
          · have hx2 : x = i₂ := by
              have := i.2; have := i₁.2; have := i₂.2; have := x.2
              ext; omega
            subst hx2
            rw [hxi_perm.2.2, hxi_inv_perm.2.2]
            dsimp only [i₁, i₂] at *
            split_ifs
            all_goals grind
    exact hL_eq ▸ hL_mem
  · have hd5 : 5 ≤ d := by obtain ⟨t, rfl⟩ := hodd; omega
    set g := sahaG d i₁
    have hg_mem := sahaG_mem_sahaGroup d i₁
    obtain ⟨hg1, hg2⟩ := firstLevelPerm_sahaG_of_five_le hd5 hodd i₁
    have hg1' : g⁻¹.firstLevelPerm i = i₁ := by
      rw [firstLevelPerm_inv]
      exact g.firstLevelPerm.symm_apply_eq.mpr (by rw [hg1, cycPred_cycSucc])
    have hg2' : g⁻¹.firstLevelPerm i₂ = i₂ := by
      rw [firstLevelPerm_inv]
      exact g.firstLevelPerm.symm_apply_eq.mpr hg2.symm
    let L := (g * K * g⁻¹) * C⁻¹
    have hL_mem : L ∈ ⁅sahaGroup d, sahaGroup d⁆ := by
      have h1 : g * K * g⁻¹ ∈ ⁅sahaGroup d, sahaGroup d⁆ := by
        have : g * K * g⁻¹ = ⁅g * (sahaGen d i) ^ 2 * g⁻¹, g * sahaGen d i₁ * g⁻¹⁆ := by
          simp [K, commutatorElement_def, mul_assoc]
        rw [this]
        exact Subgroup.commutator_mem_commutator
          ((sahaGroup d).mul_mem ((sahaGroup d).mul_mem hg_mem
            ((sahaGroup d).pow_mem (sahaGen_mem_sahaGroup d i) 2)) ((sahaGroup d).inv_mem hg_mem))
          ((sahaGroup d).mul_mem ((sahaGroup d).mul_mem hg_mem (sahaGen_mem_sahaGroup d i₁))
            ((sahaGroup d).inv_mem hg_mem))
      exact (⁅sahaGroup d, sahaGroup d⁆).mul_mem h1 ((⁅sahaGroup d, sahaGroup d⁆).inv_mem hC_mem)
    have hL_eq : rigidLift [i] (sahaBeta d i) = L := by
      refine treeAut_ext_firstLevel ?_ fun x ↦ ?_
      · dsimp only [L]
        rw [firstLevelPerm_rigidLift_singleton, firstLevelPerm_mul, firstLevelPerm_mul,
          firstLevelPerm_mul, hK_perm, mul_one, firstLevelPerm_inv, mul_inv_cancel,
          firstLevelPerm_inv, hC_perm, inv_one, mul_one]
      · have hCinv_sec : C⁻¹.restrictLetter x = (C.restrictLetter x)⁻¹ := by
          rw [restrictLetter_inv, firstLevelPerm_inv, hC_perm, inv_one, Equiv.Perm.one_apply]
        dsimp only [L]
        rw [restrictLetter_rigidLift_singleton, restrictLetter_mul, firstLevelPerm_inv, hC_perm,
          inv_one, Equiv.Perm.one_apply,
          restrictLetter_conj_of_restrict_one hK_perm (restrictLetter_sahaG (by omega) i₁),
          hCinv_sec, restrictLetter_commutator_sq (by omega), hC_sec]
        by_cases hxi : x = i
        · subst hxi
          rw [hg1']
          dsimp only [i₁, i₂] at *
          split_ifs
          all_goals first | grind | (rw [sahaBeta_def, commutatorElement_def]; group)
        · by_cases hx2 : x = i₂
          · subst hx2
            rw [hg2']
            dsimp only [i₁, i₂] at *
            split_ifs
            all_goals first | grind | group
          · have hne1 : g⁻¹.firstLevelPerm x ≠ cycSucc i := fun heq ↦
              hxi (g⁻¹.firstLevelPerm.injective (heq.trans hg1'.symm))
            have hne2 : g⁻¹.firstLevelPerm x ≠ cycSucc (cycSucc i) := fun heq ↦
              hx2 (g⁻¹.firstLevelPerm.injective (heq.trans hg2'.symm))
            dsimp only [i₁, i₂, g] at hne1 hne2 ⊢
            split_ifs
            first | grind | group
    exact hL_eq ▸ hL_mem

/-- For odd $d \ge 3$ and any $j, i \in \mathrm{Fin}\,d$ and $g \in G_d$, the rigid lift
`rigidLift [j] (g * sahaBeta d i * g⁻¹)` belongs to `⁅sahaGroup d, sahaGroup d⁆`. -/
theorem rigidLift_conj_sahaBeta_mem_commutator {d : ℕ} (hd : 3 ≤ d) (hodd : Odd d)
    (j i : Fin d) {g : TreeAut (Fin d)} (hg : g ∈ sahaGroup d) :
    rigidLift [j] (g * sahaBeta d i * g⁻¹) ∈ ⁅sahaGroup d, sahaGroup d⁆ := by
  obtain ⟨⟨_, t, ht_mem, rfl⟩, ht_eq⟩ :=
    ((actsTransitivelyOnLevel_one_iff_map_firstLevelHom _).mp
      (actsTransitivelyOnLevel_one_sahaGroup hd)).exists_smul_eq i j
  change t.firstLevelPerm i = j at ht_eq
  have ht_list : t [i] = [j] := by rw [apply_singleton, ht_eq]
  have hti_mem : t.restrict [i] ∈ sahaGroup d := isSelfSimilar_sahaGroup d t ht_mem [i]
  have hg'_mem : (t.restrict [i])⁻¹ * g ∈ sahaGroup d :=
    (sahaGroup d).mul_mem ((sahaGroup d).inv_mem hti_mem) hg
  have hfrac : vertexStabilizerSectionSubgroup (sahaGroup d) [i] = sahaGroup d :=
    (isFractal_sahaGroup hd hodd).vertexStabilizerSectionSubgroup_eq [i]
  obtain ⟨f, ⟨hf_mem, hf_fix⟩, hf_sec⟩ := mem_vertexStabilizerSectionSubgroup_iff.mp
    ((SetLike.ext_iff.mp hfrac ((t.restrict [i])⁻¹ * g)).mpr hg'_mem)
  have htf_mem : t * f ∈ sahaGroup d := (sahaGroup d).mul_mem ht_mem hf_mem
  have htf_apply : (t * f) [i] = [j] := by rw [mul_apply, hf_fix, ht_list]
  have htf_sec : (t * f).restrict [i] = g := by
    rw [restrict_mul, hf_fix, hf_sec, mul_inv_cancel_left]
  have hconj := conj_rigidLift (t * f) [i] (sahaBeta d i)
  rw [htf_apply, htf_sec] at hconj
  rw [← hconj]
  have hbase : rigidLift [i] (sahaBeta d i) ∈ ⁅sahaGroup d, sahaGroup d⁆ :=
    rigidLift_sahaBeta_mem_commutator hd hodd i
  exact (Subgroup.mem_normalizer_iff.mp
    (Subgroup.normalizer_commutator_ge_left (sahaGroup d) (sahaGroup d) htf_mem) _).mp hbase

/-- The commutator subgroup `_root_.commutator (sahaGroup d)` equals the normal closure in
`sahaGroup d` of the adjacent generator commutators `sahaBeta d i`. -/
theorem commutator_sahaGroup_eq_normalClosure (d : ℕ) :
    _root_.commutator (sahaGroup d) =
      Subgroup.normalClosure
        (Set.range fun i : Fin d ↦ (⟨sahaBeta d i, sahaBeta_mem_sahaGroup d i⟩ : sahaGroup d)) := by
  set S : Set (sahaGroup d) :=
    Set.range fun i : Fin d ↦ (⟨sahaBeta d i, sahaBeta_mem_sahaGroup d i⟩ : sahaGroup d)
  set N := Subgroup.normalClosure S
  refine le_antisymm ?_ (Subgroup.normalClosure_le_normal ?_)
  · rw [← Subgroup.Normal.quotient_commutative_iff_commutator_le]
    refine ⟨⟨fun x y ↦ ?_⟩⟩
    obtain ⟨a, rfl⟩ := QuotientGroup.mk'_surjective N x
    obtain ⟨b, rfl⟩ := QuotientGroup.mk'_surjective N y
    rw [← map_mul, ← map_mul]
    suffices hcomm : ∀ u v : sahaGroup d,
        Commute (QuotientGroup.mk' N u) (QuotientGroup.mk' N v) from (hcomm a b).eq
    have hgen_top : Subgroup.closure
        (Set.range fun i : Fin d ↦ (⟨sahaGen d i, sahaGen_mem_sahaGroup d i⟩ : sahaGroup d)) =
        ⊤ := by
      rw [eq_top_iff]
      rintro ⟨g, hg⟩ _
      have hsub : g ∈ Subgroup.closure (sahaGenSet d) := by rwa [← sahaGroup_def]
      induction hsub using Subgroup.closure_induction with
      | mem x hx =>
        obtain ⟨i, rfl⟩ := (mem_sahaGenSet_iff).mp hx
        exact Subgroup.subset_closure ⟨i, rfl⟩
      | one => exact Subgroup.one_mem _
      | mul x y hx hy ihx ihy => exact Subgroup.mul_mem _ (ihx hx trivial) (ihy hy trivial)
      | inv x hx ihx => exact Subgroup.inv_mem _ (ihx hx trivial)
    have hpair : ∀ i j : Fin d, Commute
        (QuotientGroup.mk' N ⟨sahaGen d i, sahaGen_mem_sahaGroup d i⟩)
        (QuotientGroup.mk' N ⟨sahaGen d j, sahaGen_mem_sahaGroup d j⟩) := by
      intro i j
      by_cases hij : j = i
      · subst hij; exact Commute.refl _
      · by_cases hi1 : j = cycSucc i
        · subst hi1
          rw [← commutatorElement_eq_one_iff_commute, ← map_commutatorElement,
            QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
          exact Subgroup.subset_normalClosure ⟨i, Subtype.ext rfl⟩
        · by_cases hj1 : cycSucc j = i
          · rw [← hj1, ← commutatorElement_eq_one_iff_commute, ← map_commutatorElement,
              QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff, ← commutatorElement_inv]
            exact N.inv_mem (Subgroup.subset_normalClosure ⟨j, Subtype.ext rfl⟩)
          · exact congrArg (QuotientGroup.mk' N) (Subtype.ext (commute_sahaGen hij hi1 hj1).eq)
    have hgen_comm : ∀ (i : Fin d) (v : sahaGroup d), Commute
        (QuotientGroup.mk' N ⟨sahaGen d i, sahaGen_mem_sahaGroup d i⟩)
        (QuotientGroup.mk' N v) := by
      intro i v
      have hv : v ∈ Subgroup.closure
          (Set.range fun j : Fin d ↦ (⟨sahaGen d j, sahaGen_mem_sahaGroup d j⟩ : sahaGroup d)) := by
        rw [hgen_top]; exact Subgroup.mem_top v
      induction hv using Subgroup.closure_induction with
      | mem _ hj => obtain ⟨j, rfl⟩ := hj; exact hpair i j
      | one => simp
      | mul x y _ _ ihx ihy => rw [map_mul]; exact ihx.mul_right ihy
      | inv x _ ihx => rw [map_inv]; exact ihx.inv_right
    intro u v
    have hu : u ∈ Subgroup.closure
        (Set.range fun i : Fin d ↦ (⟨sahaGen d i, sahaGen_mem_sahaGroup d i⟩ : sahaGroup d)) := by
      rw [hgen_top]; exact Subgroup.mem_top u
    induction hu using Subgroup.closure_induction with
    | mem _ hi => obtain ⟨i, rfl⟩ := hi; exact hgen_comm i v
    | one => simp
    | mul x y _ _ ihx ihy => rw [map_mul]; exact ihx.mul_left ihy
    | inv x _ ihx => rw [map_inv]; exact ihx.inv_left
  · rintro _ ⟨i, rfl⟩
    dsimp only
    let gi : sahaGroup d := ⟨sahaGen d i, sahaGen_mem_sahaGroup d i⟩
    let gsucc : sahaGroup d := ⟨sahaGen d (cycSucc i), sahaGen_mem_sahaGroup d (cycSucc i)⟩
    have h : (⟨sahaBeta d i, sahaBeta_mem_sahaGroup d i⟩ : sahaGroup d) = ⁅gi, gsucc⁆ :=
      Subtype.ext rfl
    rw [h]
    exact Subgroup.commutator_mem_commutator (Subgroup.mem_top gi) (Subgroup.mem_top gsucc)

/-- For odd $d \ge 3$, the first-level branching product of $G_d'$ is contained in $G_d'$. -/
theorem branchingProduct_commutator_sahaGroup_le {d : ℕ} (hd : 3 ≤ d) (hodd : Odd d) :
    branchingProduct ⁅sahaGroup d, sahaGroup d⁆ ≤ ⁅sahaGroup d, sahaGroup d⁆ := by
  have hrigid : ∀ (j : Fin d) (k : TreeAut (Fin d)),
      k ∈ ⁅sahaGroup d, sahaGroup d⁆ → rigidLift [j] k ∈ ⁅sahaGroup d, sahaGroup d⁆ := by
    intro j k hk
    rw [← Subgroup.map_subtype_commutator, Subgroup.mem_map] at hk
    obtain ⟨k', hk', rfl⟩ := hk
    let Q : Subgroup (sahaGroup d) :=
      (⁅sahaGroup d, sahaGroup d⁆.comap (rigidLift [j])).comap (sahaGroup d).subtype
    have hnorm : Subgroup.normalClosure
        (Set.range fun i : Fin d ↦ (⟨sahaBeta d i, sahaBeta_mem_sahaGroup d i⟩ : sahaGroup d)) ≤
        Q := by
      rw [Subgroup.normalClosure, Subgroup.closure_le]
      intro x hx
      rw [Group.mem_conjugatesOfSet_iff] at hx
      obtain ⟨_, ⟨i, rfl⟩, c, hc⟩ := hx
      have hx_eq : x = (c : sahaGroup d) * ⟨sahaBeta d i, sahaBeta_mem_sahaGroup d i⟩ *
          (c : sahaGroup d)⁻¹ :=
        (mul_inv_eq_iff_eq_mul.mpr hc.eq).symm
      rw [hx_eq]
      exact rigidLift_conj_sahaBeta_mem_commutator hd hodd j i (c : sahaGroup d).2
    rw [commutator_sahaGroup_eq_normalClosure] at hk'
    exact hnorm hk'
  intro f hf
  rw [mem_branchingProduct_iff_firstLevelPerm] at hf
  have hprod : ∀ (L : List (Fin d)), L.Nodup →
      let P := (L.map fun x ↦ rigidLift [x] (f.restrictLetter x)).prod
      P.firstLevelPerm = 1 ∧
        ∀ y : Fin d, P.restrictLetter y = if y ∈ L then f.restrictLetter y else 1 := by
    intro L hnodup
    induction L with
    | nil => refine ⟨firstLevelPerm_one, fun y ↦ by simp⟩
    | cons a L ih =>
      rw [List.nodup_cons] at hnodup
      obtain ⟨ihp, ihs⟩ := ih hnodup.2
      refine ⟨?_, fun y ↦ ?_⟩
      · rw [List.map_cons, List.prod_cons, firstLevelPerm_mul, firstLevelPerm_rigidLift_singleton,
          ihp, mul_one]
      · rw [List.map_cons, List.prod_cons, restrictLetter_mul, ihp, Equiv.Perm.one_apply,
          restrictLetter_rigidLift_singleton, ihs y]
        by_cases hya : y = a
        · subst hya
          simp [hnodup.1]
        · simp [hya]
  obtain ⟨hp, hs⟩ := hprod (List.finRange d) (List.nodup_finRange d)
  have hf_eq : f = ((List.finRange d).map fun x ↦ rigidLift [x] (f.restrictLetter x)).prod :=
    treeAut_ext_firstLevel (hf.1.trans hp.symm) fun y ↦ by simp [hs y, List.mem_finRange]
  rw [hf_eq]
  refine Subgroup.list_prod_mem _ fun g hg ↦ ?_
  rw [List.mem_map] at hg
  obtain ⟨x, _, rfl⟩ := hg
  exact hrigid x _ (hf.2 x)

/-- For odd $d \ge 3$, Saha and Krishna's group $G_d$ is weakly regular branch over its
commutator subgroup `⁅sahaGroup d, sahaGroup d⁆`. -/
theorem isWeaklyRegularBranchOver_commutator_sahaGroup {d : ℕ} (hd : 3 ≤ d) (hodd : Odd d) :
    IsWeaklyRegularBranchOver (sahaGroup d) ⁅sahaGroup d, sahaGroup d⁆ := by
  refine ⟨isLevelTransitive_sahaGroup hd hodd, Subgroup.commutator_le_self (sahaGroup d), ?_,
    branchingProduct_commutator_sahaGroup_le hd hodd⟩
  intro hbot
  have hmem : sahaBeta d ⟨0, by omega⟩ ∈ (⊥ : Subgroup (TreeAut (Fin d))) :=
    hbot ▸ sahaBeta_mem_commutator d ⟨0, by omega⟩
  exact sahaBeta_ne_one hd ⟨0, by omega⟩ (Subgroup.mem_bot.mp hmem)

/-- Equivalent form of `isWeaklyRegularBranchOver_commutator_sahaGroup` for
`(_root_.commutator (sahaGroup d)).map (sahaGroup d).subtype`. -/
theorem isWeaklyRegularBranchOver_map_commutator_sahaGroup {d : ℕ} (hd : 3 ≤ d) (hodd : Odd d) :
    IsWeaklyRegularBranchOver (sahaGroup d)
      ((_root_.commutator (sahaGroup d)).map (sahaGroup d).subtype) := by
  rw [Subgroup.map_subtype_commutator]
  exact isWeaklyRegularBranchOver_commutator_sahaGroup hd hodd

/-- For odd $d \ge 3$, Saha and Krishna's group $G_d$ is a weakly regular branch group. -/
theorem isWeaklyRegularBranch_sahaGroup {d : ℕ} (hd : 3 ≤ d) (hodd : Odd d) :
    IsWeaklyRegularBranch (sahaGroup d) :=
  (isWeaklyRegularBranchOver_commutator_sahaGroup hd hodd).isWeaklyRegularBranch

/-- For odd $d \ge 3$, Saha and Krishna's group $G_d$ is a weakly branch group. -/
theorem isWeaklyBranch_sahaGroup {d : ℕ} (hd : 3 ≤ d) (hodd : Odd d) :
    IsWeaklyBranch (sahaGroup d) :=
  (isWeaklyRegularBranchOver_commutator_sahaGroup hd hodd).isWeaklyBranch

/-! ### 4. Element Orders and Non-Torsion / Non-Torsion-Free Property -/

/-- In $G_3$, each element `sahaXi 3 i` has order $3$. -/
theorem orderOf_sahaXi_three (i : Fin 3) : orderOf (sahaXi 3 i) = 3 :=
  orderOf_eq_prime (hp := ⟨Nat.prime_three⟩)
    (sahaXi_cube_eq_one_three i) (sahaXi_ne_one (by omega) i)

/-- For $d \ge 4$, each element `sahaXi d i` has order $2$. -/
theorem orderOf_sahaXi_of_four_le {d : ℕ} (hd : 4 ≤ d) (i : Fin d) :
    orderOf (sahaXi d i) = 2 :=
  orderOf_eq_prime (hp := ⟨Nat.prime_two⟩)
    (sahaXi_sq_eq_one_of_four_le hd i) (sahaXi_ne_one (by omega) i)

/-- For $d \ge 3$, Saha and Krishna's group $G_d$ is not a torsion group. -/
theorem not_isMulTorsion_sahaGroup {d : ℕ} (hd : 3 ≤ d) : ¬ IsMulTorsion (sahaGroup d) := by
  rw [not_isMulTorsion_iff]
  refine ⟨⟨sahaGen d ⟨0, by omega⟩, sahaGen_mem_sahaGroup d _⟩, fun hfin ↦ ?_⟩
  exact not_isOfFinOrder_sahaGen hd ⟨0, by omega⟩
    (Submonoid.isOfFinOrder_coe.mpr hfin)

/-- For $d \ge 3$, Saha and Krishna's group $G_d$ is not torsion-free. -/
theorem not_isMulTorsionFree_sahaGroup {d : ℕ} (hd : 3 ≤ d) : ¬ IsMulTorsionFree (sahaGroup d) := by
  intro htf
  let x : sahaGroup d := ⟨sahaXi d ⟨0, by omega⟩, sahaXi_mem_sahaGroup d _⟩
  have hxne : x ≠ 1 := fun h ↦ sahaXi_ne_one hd ⟨0, by omega⟩ (congrArg Subtype.val h)
  rcases Nat.eq_or_lt_of_le hd with rfl | hd4
  · have h3 : x ^ 3 = 1 := Subtype.ext (sahaXi_cube_eq_one_three ⟨0, by omega⟩)
    exact absurd ((pow_eq_one_iff.mp h3).resolve_right (by decide)) hxne
  · have h2 : x ^ 2 = 1 := Subtype.ext (sahaXi_sq_eq_one_of_four_le hd4 ⟨0, by omega⟩)
    exact absurd ((pow_eq_one_iff.mp h2).resolve_right (by decide)) hxne

/-- For $d \ge 3$, $G_d$ contains both a nontrivial finite-order element (of order $3$ when $d = 3$
and $2$ when $d \ge 4$) and an infinite-order element. -/
theorem exists_orderOf_gt_one_and_exists_not_isOfFinOrder {d : ℕ} (hd : 3 ≤ d) :
    (∃ g ∈ sahaGroup d, 1 < orderOf g) ∧ (∃ h ∈ sahaGroup d, ¬ IsOfFinOrder h) := by
  refine ⟨⟨sahaXi d ⟨0, by omega⟩, sahaXi_mem_sahaGroup d _, ?_⟩,
    ⟨sahaGen d ⟨0, by omega⟩, sahaGen_mem_sahaGroup d _, not_isOfFinOrder_sahaGen hd _⟩⟩
  rcases Nat.eq_or_lt_of_le hd with rfl | hd4
  · rw [orderOf_sahaXi_three]; omega
  · rw [orderOf_sahaXi_of_four_le hd4]; omega

/-- Counterexample to the $d = 3$ case of the intermediate claim
$g_i(\overline{i+1}) = \overline{i+1}$ in the proof of Theorem
(`main.tex`, lines 449–457, `arXiv:2311.06393v1`): in $G_3$,
`sahaG 3 i = sahaXi 3 i` sends `cycSucc i` to `i` rather than fixing `cycSucc i`. -/
theorem firstLevelPerm_sahaG_three_cycSucc_ne (i : Fin 3) :
    (sahaG 3 i).firstLevelPerm (cycSucc i) ≠ cycSucc i := by
  simp only [sahaG, ↓reduceIte, eq_wreathMk_sahaXi (by omega) i, firstLevelPerm_wreathMk]
  fin_cases i <;> decide

end WeaklyBranch

end Papers.arxiv_2311_06393
