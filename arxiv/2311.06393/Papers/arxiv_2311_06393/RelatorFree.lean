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

public import Mathlib.Algebra.FreeMonoid.FreeSemigroup
public import Papers.arxiv_2311_06393.NonContracting

/-!
# Infinite-Order Products and Positive-Word Relator-Freeness in $G_d$

This module formalizes Lemmas  and ,
Corollary , and Theorem  of Sagar Saha and
K. V. Krishna (`arXiv:2311.06393v1`), showing that the palindromic products, prefix products, and
every defining generator $a_i$ have infinite order in $G_d$ ($d \ge 3$) and that no nonempty
positive word over $A$ represents the identity automorphism.

## Main declarations

- `not_isOfFinOrder_sahaPalindromicRevProd`, `not_isOfFinOrder_sahaPalindromicProd`
- `not_isOfFinOrder_sahaPrefixRevProd`, `not_isOfFinOrder_sahaPrefixProd`
- `not_isOfFinOrder_sahaGen`, `sahaPosSectionWord_pair_self`,
  `sahaPosEval_ne_one`, `freeSemigroupLift_sahaGen_ne_one`

## Source correspondence

- `main.tex` (`arXiv:2311.06393v1`), Section 3:
  - Lemma : `not_isOfFinOrder_sahaPalindromicRevProd`,
    `not_isOfFinOrder_sahaPalindromicProd`.
  - Lemma : `not_isOfFinOrder_sahaPrefixRevProd`,
    `not_isOfFinOrder_sahaPrefixProd`.
  - Corollary : `not_isOfFinOrder_sahaGen`.
  - Theorem : `sahaPosEval_ne_one`, `freeSemigroupLift_sahaGen_ne_one`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2311_06393

open TreeAut

section RelatorFree

private theorem fin_ne_of_val_ne {d : ℕ} {a b : Fin d} (h : a.1 ≠ b.1) : a ≠ b :=
  fun hab ↦ h (congrArg Fin.val hab)

private theorem drop_take_cons_finRange {d k m : ℕ} (hkm : k < m) (hmd : m ≤ d) :
    ((List.finRange d).take m).drop k =
      ⟨k, by omega⟩ :: ((List.finRange d).take m).drop (k + 1) := by
  have hlen : k < ((List.finRange d).take m).length := by simp; omega
  rw [List.drop_eq_getElem_cons hlen, List.getElem_take, List.getElem_finRange]
  rfl

private theorem isOfFinOrder_pow_of_isOfFinOrder {G : Type*} [Group G] {g : G} (k : ℕ)
    (hfin : IsOfFinOrder g) : IsOfFinOrder (g ^ k) := by
  rw [isOfFinOrder_iff_pow_eq_one] at hfin ⊢
  obtain ⟨n, hn_pos, hgn⟩ := hfin
  exact ⟨n, hn_pos, by rw [← pow_mul, mul_comm, pow_mul, hgn, one_pow]⟩

private theorem isOfFinOrder_map_mulEquiv_iff {G H : Type*} [Group G] [Group H]
    (e : G ≃* H) (g : G) : IsOfFinOrder (e g) ↔ IsOfFinOrder g := by
  simp only [isOfFinOrder_iff_pow_eq_one, ← map_pow, map_eq_one_iff e e.injective]

private theorem sahaPalindromicRevProd_decomp {d m : ℕ} :
    sahaPalindromicRevProd d m =
      sahaPosEval (((List.finRange d).take (m - 1)).drop 1) * sahaPrefixRevProd d m := by
  rw [sahaPalindromicRevProd_def, sahaPalindromicWord_def, List.reverse_append,
    List.reverse_reverse, sahaPosEval_append, sahaPrefixRevProd_def, sahaPrefixWord_def]

/-- For $d \ge 3$ and $1 \le m \le d$, the product $a_1 a_2 \cdots a_{m-1} a_m a_{m-1} \cdots a_2$
(`sahaPalindromicRevProd d m`) has infinite order in $G_d$. -/
theorem not_isOfFinOrder_sahaPalindromicRevProd {d m : ℕ} (hd : 3 ≤ d) (hm1 : 1 ≤ m)
    (hmd : m ≤ d) :
    ¬ IsOfFinOrder (sahaPalindromicRevProd d m) := by
  have hbase : ¬ IsOfFinOrder (sahaPalindromicRevProd d d) := by
    intro hfin
    have hD : sahaPosEval (((List.finRange d).take (d - 1)).drop 1) =
        treeAutPermCongr (cycShiftEquiv d) (sahaPrefixProd d (d - 2)) := by
      have hpow1 := treeAutPermCongr_cycShiftEquiv_pow_sahaPosEval d 1 (sahaPrefixWord d (d - 2))
      rw [← sahaPrefixProd_def, sahaPrefixWord_def,
        map_cycShiftEquiv_pow_take_finRange (k := 1) (by omega), show d - 2 + 1 = d - 1 by omega,
        pow_one] at hpow1
      exact hpow1.symm
    obtain ⟨_, _, _, ih_hi⟩ := wreath_sahaPrefixProd (d := d) (m := d - 2) (by omega) (by omega)
    obtain ⟨hp_hi, hs_hi⟩ := ih_hi ⟨d - 1, by omega⟩ (by simp; omega)
    have hD0p : (sahaPosEval (((List.finRange d).take (d - 1)).drop 1)).firstLevelPerm
        ⟨0, by omega⟩ = ⟨0, by omega⟩ := by
      rw [hD, firstLevelPerm_treeAutPermCongr, Equiv.permCongr_apply, cycShiftEquiv_apply,
        cycShiftEquiv_symm_apply, cycPred_zero (by omega), hp_hi, cycSucc_pred_self (by omega)]
    have hD0s : (sahaPosEval (((List.finRange d).take (d - 1)).drop 1)).restrictLetter
        ⟨0, by omega⟩ = 1 := by
      rw [hD, restrictLetter_treeAutPermCongr, cycShiftEquiv_symm_apply, cycPred_zero (by omega),
        hs_hi, map_one]
    have hpref_self : sahaPrefixRevProd d d = sahaCyclicRevProd d := by
      rw [sahaPrefixRevProd_def, sahaPrefixWord_def,
        List.take_of_length_le (List.length_finRange (n := d)).le, sahaCyclicRevProd_def]
    have hfix : (sahaPalindromicRevProd d d).firstLevelPerm ⟨0, by omega⟩ = ⟨0, by omega⟩ := by
      rw [sahaPalindromicRevProd_decomp, hpref_self, firstLevelPerm_mul,
        Equiv.Perm.mul_apply, firstLevelPerm_sahaCyclicRevProd_zero hd, hD0p]
    have hsec : (sahaPalindromicRevProd d d).restrictLetter ⟨0, by omega⟩ =
        sahaCyclicRevProd d := by
      rw [sahaPalindromicRevProd_decomp, hpref_self, restrictLetter_mul,
        firstLevelPerm_sahaCyclicRevProd_zero hd, restrictLetter_sahaCyclicRevProd_zero hd, hD0s,
        one_mul]
    exact not_isOfFinOrder_sahaCyclicRevProd hd
      (hsec ▸ isOfFinOrder_restrictLetter_of_fix hfix hfin)
  have hstep : ∀ k : ℕ, 1 ≤ k → k < d →
      IsOfFinOrder (sahaPalindromicRevProd d k) →
        IsOfFinOrder (sahaPalindromicRevProd d (k + 1)) := by
    intro k hk1 hkd hfin
    have hcs0 : cycSucc (⟨0, by omega⟩ : Fin d) = ⟨1, by omega⟩ := cycSucc_of_succ_lt (by omega)
    have hcs1 : cycSucc (⟨1, by omega⟩ : Fin d) = ⟨2, by omega⟩ := cycSucc_of_succ_lt hd
    rcases Nat.eq_or_lt_of_le hk1 with rfl | hk2
    · have hH1 : sahaPalindromicRevProd d 1 = sahaGen d ⟨0, by omega⟩ := by
        rw [sahaPalindromicRevProd_decomp, show 1 - 1 = 0 by rfl, List.take_zero, List.drop_nil,
          sahaPosEval_nil, one_mul, sahaPrefixRevProd_succ (by omega)]
        simp
      have hH2 : sahaPalindromicRevProd d 2 =
          sahaGen d ⟨1, by omega⟩ * sahaGen d ⟨0, by omega⟩ := by
        rw [sahaPalindromicRevProd_decomp, show 2 - 1 = 1 by rfl,
          show ((List.finRange d).take 1).drop 1 = [] by simp, sahaPosEval_nil, one_mul,
          sahaPrefixRevProd_succ (by omega), sahaPrefixRevProd_succ (by omega)]
        simp
      have hsq_fix : ((sahaPalindromicRevProd d 1) ^ 2).firstLevelPerm ⟨0, by omega⟩ =
          ⟨0, by omega⟩ := by
        rw [hH1, sq, firstLevelPerm_mul, Equiv.Perm.mul_apply, firstLevelPerm_sahaGen, hcs0,
          Equiv.swap_apply_left, Equiv.swap_apply_right]
      have hsq_sec : ((sahaPalindromicRevProd d 1) ^ 2).restrictLetter ⟨0, by omega⟩ =
          sahaPalindromicRevProd d 2 := by
        rw [hH1, hH2, sq, restrictLetter_mul, firstLevelPerm_sahaGen, hcs0, Equiv.swap_apply_left,
          ← hcs0, restrictLetter_sahaGen_cycSucc, restrictLetter_sahaGen_self, hcs0]
      exact hsq_sec ▸ isOfFinOrder_restrictLetter_of_fix hsq_fix
        (isOfFinOrder_pow_of_isOfFinOrder 2 hfin)
    · rcases Nat.eq_or_lt_of_le hk2 with rfl | hk3
      · have hH2 : sahaPalindromicRevProd d 2 =
            sahaGen d ⟨1, by omega⟩ * sahaGen d ⟨0, by omega⟩ := by
          rw [sahaPalindromicRevProd_decomp, show 2 - 1 = 1 by rfl,
            show ((List.finRange d).take 1).drop 1 = [] by simp, sahaPosEval_nil, one_mul,
            sahaPrefixRevProd_succ (by omega), sahaPrefixRevProd_succ (by omega)]
          simp
        have hH3 : sahaPalindromicRevProd d 3 =
            sahaGen d ⟨1, by omega⟩ *
              (sahaGen d ⟨2, by omega⟩ * (sahaGen d ⟨1, by omega⟩ * sahaGen d ⟨0, by omega⟩)) := by
          rw [sahaPalindromicRevProd_decomp, show 3 - 1 = 2 by rfl,
            drop_take_cons_finRange (by omega) (by omega),
            show ((List.finRange d).take 2).drop 2 = [] by simp, sahaPosEval_singleton,
            sahaPrefixRevProd_succ (by omega), sahaPrefixRevProd_succ (by omega),
            sahaPrefixRevProd_succ (by omega)]
          simp
        have hne20 : (⟨2, by omega⟩ : Fin d) ≠ ⟨0, by omega⟩ := fin_ne_of_val_ne (by simp)
        have hne21 : (⟨2, by omega⟩ : Fin d) ≠ cycSucc ⟨0, by omega⟩ := by
          rw [hcs0]; exact fin_ne_of_val_ne (by simp)
        have hne01 : (⟨0, by omega⟩ : Fin d) ≠ ⟨1, by omega⟩ := fin_ne_of_val_ne (by simp)
        have hne02 : (⟨0, by omega⟩ : Fin d) ≠ cycSucc ⟨1, by omega⟩ := by
          rw [hcs1]; exact fin_ne_of_val_ne (by simp)
        have hp0 : (sahaPalindromicRevProd d 2).firstLevelPerm ⟨0, by omega⟩ = ⟨2, by omega⟩ ∧
            (sahaPalindromicRevProd d 2).restrictLetter ⟨0, by omega⟩ =
              sahaGen d ⟨1, by omega⟩ * sahaGen d ⟨0, by omega⟩ := by
          rw [hH2]
          simp only [firstLevelPerm_mul, Equiv.Perm.mul_apply, restrictLetter_mul,
            firstLevelPerm_sahaGen, hcs0, Equiv.swap_apply_left, restrictLetter_sahaGen_self,
            hcs1, and_self]
        have hp2 : (sahaPalindromicRevProd d 2).firstLevelPerm ⟨2, by omega⟩ = ⟨1, by omega⟩ ∧
            (sahaPalindromicRevProd d 2).restrictLetter ⟨2, by omega⟩ =
              sahaGen d ⟨2, by omega⟩ := by
          rw [hH2, firstLevelPerm_mul, Equiv.Perm.mul_apply, restrictLetter_mul,
            firstLevelPerm_sahaGen, firstLevelPerm_sahaGen,
            Equiv.swap_apply_of_ne_of_ne hne20 hne21,
            restrictLetter_sahaGen_of_ne hne20 hne21, mul_one, hcs1, Equiv.swap_apply_right,
            ← hcs1, restrictLetter_sahaGen_cycSucc, hcs1]
          exact ⟨rfl, rfl⟩
        have hp1 : (sahaPalindromicRevProd d 2).firstLevelPerm ⟨1, by omega⟩ = ⟨0, by omega⟩ ∧
            (sahaPalindromicRevProd d 2).restrictLetter ⟨1, by omega⟩ =
              sahaGen d ⟨1, by omega⟩ := by
          rw [hH2, firstLevelPerm_mul, Equiv.Perm.mul_apply, restrictLetter_mul,
            firstLevelPerm_sahaGen, firstLevelPerm_sahaGen, hcs0, Equiv.swap_apply_right, ← hcs0,
            restrictLetter_sahaGen_cycSucc, hcs0, Equiv.swap_apply_of_ne_of_ne hne01 hne02,
            restrictLetter_sahaGen_of_ne hne01 hne02, one_mul]
          exact ⟨rfl, rfl⟩
        have hcube_fix : ((sahaPalindromicRevProd d 2) ^ 3).firstLevelPerm ⟨0, by omega⟩ =
            ⟨0, by omega⟩ := by
          rw [pow_succ', pow_succ', pow_one, firstLevelPerm_mul, firstLevelPerm_mul,
            Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hp0.1, hp2.1, hp1.1]
        have hcube_sec : ((sahaPalindromicRevProd d 2) ^ 3).restrictLetter ⟨0, by omega⟩ =
            sahaPalindromicRevProd d 3 := by
          rw [pow_succ', pow_succ', pow_one, restrictLetter_mul, restrictLetter_mul,
            firstLevelPerm_mul, Equiv.Perm.mul_apply, hp0.1, hp0.2, hp2.1, hp2.2, hp1.2, hH3]
        exact hcube_sec ▸ isOfFinOrder_restrictLetter_of_fix hcube_fix
          (isOfFinOrder_pow_of_isOfFinOrder 3 hfin)
      · set Dk := sahaPosEval (((List.finRange d).take (k - 1)).drop 1)
        have hDk : Dk = treeAutPermCongr (cycShiftEquiv d) (sahaPrefixProd d (k - 2)) := by
          have hpow1 := treeAutPermCongr_cycShiftEquiv_pow_sahaPosEval d 1
            (sahaPrefixWord d (k - 2))
          rw [← sahaPrefixProd_def, sahaPrefixWord_def,
            map_cycShiftEquiv_pow_take_finRange (k := 1) (by omega),
            show k - 2 + 1 = k - 1 by omega, pow_one] at hpow1
          exact hpow1.symm
        obtain ⟨_, ih_mp, ih_ms, ih_hi⟩ :=
          wreath_sahaPrefixProd (d := d) (m := k - 2) (by omega) (by omega)
        obtain ⟨qp0, qs0, q_mid, _⟩ := wreath_sahaPrefixRevProd (d := d) (m := k) hk1 hkd
        have hDk0 : Dk.firstLevelPerm ⟨0, by omega⟩ = ⟨0, by omega⟩ ∧
            Dk.restrictLetter ⟨0, by omega⟩ = 1 := by
          obtain ⟨hp, hs⟩ := ih_hi ⟨d - 1, by omega⟩ (by simp; omega)
          rw [hDk, firstLevelPerm_treeAutPermCongr, restrictLetter_treeAutPermCongr,
            Equiv.permCongr_apply, cycShiftEquiv_apply, cycShiftEquiv_symm_apply,
            cycPred_zero (by omega), hp, hs, cycSucc_pred_self (by omega), map_one]
          exact ⟨rfl, rfl⟩
        have hDkk : Dk.firstLevelPerm ⟨k, hkd⟩ = ⟨k, hkd⟩ ∧
            Dk.restrictLetter ⟨k, hkd⟩ = 1 := by
          obtain ⟨hp, hs⟩ := ih_hi ⟨k - 1, by omega⟩ (by simp; omega)
          rw [hDk, firstLevelPerm_treeAutPermCongr, restrictLetter_treeAutPermCongr,
            Equiv.permCongr_apply, cycShiftEquiv_apply, cycShiftEquiv_symm_apply,
            cycPred_of_pos (by omega) hkd, hp, hs, cycSucc_of_succ_lt (by omega), map_one]
          exact ⟨Fin.ext (by simp; omega), rfl⟩
        have hDk_pred : Dk.firstLevelPerm ⟨k - 1, by omega⟩ = ⟨1, by omega⟩ ∧
            Dk.restrictLetter ⟨k - 1, by omega⟩ =
              sahaPosEval (((List.finRange d).take k).drop 2) := by
          have hk2_eq : cycPred (⟨k - 1, by omega⟩ : Fin d) = ⟨k - 2, by omega⟩ :=
            (cycPred_of_pos (by omega) (by omega)).trans (Fin.ext (by simp; omega))
          rw [hDk, firstLevelPerm_treeAutPermCongr, restrictLetter_treeAutPermCongr,
            Equiv.permCongr_apply, cycShiftEquiv_apply, cycShiftEquiv_symm_apply, hk2_eq, ih_mp,
            ih_ms, hcs0]
          refine ⟨rfl, ?_⟩
          have hpow1 := treeAutPermCongr_cycShiftEquiv_pow_sahaPosEval d 1
            (((List.finRange d).take (k - 1)).drop 1)
          have hmap := map_cycShiftEquiv_pow_take_finRange (d := d) (m := k - 1) (k := 1)
            (by omega)
          rw [List.map_drop, hmap, List.drop_drop, show k - 1 + 1 = k by omega, pow_one] at hpow1
          rw [show k - 2 + 1 = k - 1 by omega, hpow1]
        have hp0 : (sahaPalindromicRevProd d k).firstLevelPerm ⟨0, by omega⟩ = ⟨k, hkd⟩ ∧
            (sahaPalindromicRevProd d k).restrictLetter ⟨0, by omega⟩ =
              sahaPrefixRevProd d k := by
          rw [sahaPalindromicRevProd_decomp, firstLevelPerm_mul, Equiv.Perm.mul_apply,
            restrictLetter_mul, qp0, qs0, hDkk.1, hDkk.2, one_mul]
          exact ⟨rfl, rfl⟩
        have hpk : (sahaPalindromicRevProd d k).firstLevelPerm ⟨k, hkd⟩ = ⟨1, by omega⟩ ∧
            (sahaPalindromicRevProd d k).restrictLetter ⟨k, hkd⟩ =
              sahaPosEval (((List.finRange d).take k).drop 2) * sahaGen d ⟨k, hkd⟩ := by
          obtain ⟨qpk, qsk⟩ := q_mid ⟨k, hkd⟩ (by dsimp; omega) le_rfl
          rw [sahaPalindromicRevProd_decomp, firstLevelPerm_mul, Equiv.Perm.mul_apply,
            restrictLetter_mul, qpk, qsk, cycPred_of_pos (by omega) hkd, hDk_pred.1, hDk_pred.2]
          exact ⟨rfl, rfl⟩
        have hp1 : (sahaPalindromicRevProd d k).firstLevelPerm ⟨1, by omega⟩ = ⟨0, by omega⟩ ∧
            (sahaPalindromicRevProd d k).restrictLetter ⟨1, by omega⟩ =
              sahaGen d ⟨1, by omega⟩ := by
          obtain ⟨qp1, qs1⟩ := q_mid ⟨1, by omega⟩ le_rfl (by dsimp; omega)
          have h10 : cycPred (⟨1, by omega⟩ : Fin d) = ⟨0, by omega⟩ :=
            cycPred_of_pos le_rfl (by omega)
          rw [sahaPalindromicRevProd_decomp, firstLevelPerm_mul, Equiv.Perm.mul_apply,
            restrictLetter_mul, qp1, qs1, h10, hDk0.1, hDk0.2, one_mul]
          exact ⟨rfl, rfl⟩
        have hcube_fix : ((sahaPalindromicRevProd d k) ^ 3).firstLevelPerm ⟨0, by omega⟩ =
            ⟨0, by omega⟩ := by
          rw [pow_succ', pow_succ', pow_one, firstLevelPerm_mul, firstLevelPerm_mul,
            Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hp0.1, hpk.1, hp1.1]
        have hcube_sec : ((sahaPalindromicRevProd d k) ^ 3).restrictLetter ⟨0, by omega⟩ =
            sahaPalindromicRevProd d (k + 1) := by
          rw [pow_succ', pow_succ', pow_one, restrictLetter_mul, restrictLetter_mul,
            firstLevelPerm_mul, Equiv.Perm.mul_apply, hp0.1, hp0.2, hpk.1, hpk.2, hp1.2,
            sahaPalindromicRevProd_decomp, show k + 1 - 1 = k by omega,
            sahaPrefixRevProd_succ hkd,
            drop_take_cons_finRange (k := 1) (m := k) (by omega) (by omega),
            sahaPosEval_cons, mul_assoc, mul_assoc]
        exact hcube_sec ▸ isOfFinOrder_restrictLetter_of_fix hcube_fix
          (isOfFinOrder_pow_of_isOfFinOrder 3 hfin)
  obtain ⟨r, rfl⟩ : ∃ r, m = d - r := ⟨d - m, by omega⟩
  induction r with
  | zero => simpa using hbase
  | succ r ih =>
    intro hfin
    exact ih (by omega) (by omega)
      (by simpa [show d - (r + 1) + 1 = d - r by omega] using
        hstep (d - (r + 1)) (by omega) (by omega) hfin)

/-- For $d \ge 3$ and $1 \le m \le d$, the left-action palindromic product
`sahaPalindromicProd d m` has infinite order in `TreeAut (Fin d)`. -/
theorem not_isOfFinOrder_sahaPalindromicProd {d m : ℕ} (hd : 3 ≤ d) (hm1 : 1 ≤ m)
    (hmd : m ≤ d) :
    ¬ IsOfFinOrder (sahaPalindromicProd d m) := by
  set tail := ((List.finRange d).take m).drop 1 ++ (((List.finRange d).take (m - 1)).drop 1).reverse
  have hword : sahaPalindromicWord d m = ⟨0, by omega⟩ :: tail := by
    rw [sahaPalindromicWord_def]
    have h0 : (List.finRange d).take m = ⟨0, by omega⟩ :: ((List.finRange d).take m).drop 1 := by
      simpa using drop_take_cons_finRange (d := d) (k := 0) (m := m) (by omega) hmd
    conv_lhs => rw [h0]
    rfl
  have hpal : tail.reverse = tail := by
    rcases Nat.eq_or_lt_of_le hm1 with rfl | hm2
    · simp [tail]
    · have htake : ((List.finRange d).take m).drop 1 =
          ((List.finRange d).take (m - 1)).drop 1 ++ [⟨m - 1, by omega⟩] := by
        have hs := sahaPrefixWord_succ (d := d) (k := m - 1) (by omega)
        simp only [sahaPrefixWord_def, show m - 1 + 1 = m by omega] at hs
        rw [hs, List.drop_append_of_le_length (by simp; omega)]
      simp [tail, htake, List.append_assoc]
  have hconj : MulAut.conj (sahaGen d ⟨0, by omega⟩)⁻¹ (sahaPalindromicProd d m) =
      sahaPalindromicRevProd d m := by
    rw [MulAut.conj_apply, inv_inv, sahaPalindromicProd_def, sahaPalindromicRevProd_def, hword,
      sahaPosEval_cons, List.reverse_cons, hpal, sahaPosEval_append, ← mul_assoc, inv_mul_cancel,
      one_mul, sahaPosEval_append, sahaPosEval_singleton, sahaPosEval_append]
  rw [← isOfFinOrder_map_mulEquiv_iff (MulAut.conj (sahaGen d ⟨0, by omega⟩)⁻¹), hconj]
  exact not_isOfFinOrder_sahaPalindromicRevProd hd hm1 hmd

/-- For $d \ge 3$ and $1 \le m < d$, the product $a_1 a_2 \cdots a_m$ (`sahaPrefixRevProd d m`)
has infinite order in $G_d$. -/
theorem not_isOfFinOrder_sahaPrefixRevProd {d m : ℕ} (hd : 3 ≤ d) (hm1 : 1 ≤ m) (hmd : m < d) :
    ¬ IsOfFinOrder (sahaPrefixRevProd d m) := by
  obtain ⟨qp0, qs0, q_mid, _⟩ := wreath_sahaPrefixRevProd hm1 hmd
  set Q := sahaPrefixRevProd d m
  have hQ_pow : ∀ r : ℕ, (hr1 : 1 ≤ r) → (hrm : r ≤ m + 1) →
      (Q ^ r).firstLevelPerm ⟨0, by omega⟩ = ⟨m + 1 - r, by omega⟩ ∧
        (Q ^ r).restrictLetter ⟨0, by omega⟩ =
          sahaPosEval (((List.finRange d).take (m + 1)).drop (m + 2 - r)) * Q := by
    intro r hr1 hrm
    induction r with
    | zero => omega
    | succ r ih =>
      rcases Nat.eq_zero_or_pos r with rfl | hr_pos
      · rw [pow_one, show ((List.finRange d).take (m + 1)).drop (m + 2 - 1) = [] by simp,
          sahaPosEval_nil, one_mul]
        exact ⟨Fin.ext (by simp [qp0]), qs0⟩
      · obtain ⟨ihp, ihs⟩ := ih hr_pos (by omega)
        obtain ⟨hp, hs⟩ := q_mid ⟨m + 1 - r, by omega⟩ (by dsimp; omega) (by dsimp; omega)
        rw [pow_succ', firstLevelPerm_mul, Equiv.Perm.mul_apply, restrictLetter_mul, ihp, ihs, hp,
          hs, ← mul_assoc, cycPred_of_pos (by omega) (by omega)]
        refine ⟨Fin.ext (by simp; omega), congrArg (· * Q) ?_⟩
        have hcons := drop_take_cons_finRange (d := d) (k := m + 1 - r) (m := m + 1)
          (by omega) (by omega)
        rw [show m + 2 - (r + 1) = m + 1 - r by omega, hcons,
          show m + 1 - r + 1 = m + 2 - r by omega, sahaPosEval_cons]
  obtain ⟨hfix, hsec⟩ := hQ_pow (m + 1) (by omega) le_rfl
  have hfix' : (Q ^ (m + 1)).firstLevelPerm ⟨0, by omega⟩ = ⟨0, by omega⟩ :=
    hfix.trans (Fin.ext (by simp))
  have hsec' : (Q ^ (m + 1)).restrictLetter ⟨0, by omega⟩ =
      sahaPalindromicRevProd d (m + 1) := by
    rw [hsec, show m + 2 - (m + 1) = 1 by omega, sahaPalindromicRevProd_decomp,
      show m + 1 - 1 = m by omega, sahaPrefixRevProd_succ hmd, ← mul_assoc]
    congr 1
    have hs := sahaPrefixWord_succ (d := d) (k := m) hmd
    simp only [sahaPrefixWord_def] at hs
    rw [hs, List.drop_append_of_le_length (by simp; omega), sahaPosEval_append,
      sahaPosEval_singleton]
  intro hfin
  exact not_isOfFinOrder_sahaPalindromicRevProd hd (by omega) (by omega)
    (hsec' ▸ isOfFinOrder_restrictLetter_of_fix hfix'
      (isOfFinOrder_pow_of_isOfFinOrder (m + 1) hfin))

/-- For $d \ge 3$ and $1 \le m < d$, the left-action prefix product `sahaPrefixProd d m` has
infinite order in `TreeAut (Fin d)`. -/
theorem not_isOfFinOrder_sahaPrefixProd {d m : ℕ} (hd : 3 ≤ d) (hm1 : 1 ≤ m) (hmd : m < d) :
    ¬ IsOfFinOrder (sahaPrefixProd d m) := by
  obtain ⟨p_lo, p_mp, p_ms, _⟩ := wreath_sahaPrefixProd hm1 hmd
  set P := sahaPrefixProd d m
  have hP_pow : ∀ r : ℕ, (hr1 : 1 ≤ r) → (hrm : r ≤ m) →
      (P ^ r).firstLevelPerm ⟨0, by omega⟩ = ⟨r, by omega⟩ ∧
        (P ^ r).restrictLetter ⟨0, by omega⟩ = sahaPrefixRevProd d r := by
    intro r hr1 hrm
    induction r with
    | zero => omega
    | succ r ih =>
      rcases Nat.eq_zero_or_pos r with rfl | hr_pos
      · obtain ⟨hp0, hs0⟩ := p_lo ⟨0, by omega⟩ (by dsimp; omega)
        rw [pow_one, hp0, hs0, cycSucc_of_succ_lt (by omega), sahaPrefixRevProd_succ (by omega)]
        simp
      · obtain ⟨ihp, ihs⟩ := ih hr_pos (by omega)
        obtain ⟨hp, hs⟩ := p_lo ⟨r, by omega⟩ (by dsimp; omega)
        rw [pow_succ', firstLevelPerm_mul, Equiv.Perm.mul_apply, restrictLetter_mul, ihp, ihs, hp,
          hs, cycSucc_of_succ_lt (by omega), sahaPrefixRevProd_succ (by omega)]
        exact ⟨rfl, rfl⟩
  obtain ⟨hpm_p, hpm_s⟩ := hP_pow m hm1 le_rfl
  have hfix : (P ^ (m + 1)).firstLevelPerm ⟨0, by omega⟩ = ⟨0, by omega⟩ := by
    rw [pow_succ', firstLevelPerm_mul, Equiv.Perm.mul_apply, hpm_p, p_mp]
  have hsec : (P ^ (m + 1)).restrictLetter ⟨0, by omega⟩ =
      sahaPalindromicRevProd d (m + 1) := by
    rw [pow_succ', restrictLetter_mul, hpm_p, hpm_s, p_ms, sahaPalindromicRevProd_decomp,
      show m + 1 - 1 = m by omega, sahaPrefixRevProd_succ hmd, ← mul_assoc]
    congr 1
    have hs := sahaPrefixWord_succ (d := d) (k := m) hmd
    simp only [sahaPrefixWord_def] at hs
    rw [hs, List.drop_append_of_le_length (by simp; omega), sahaPosEval_append,
      sahaPosEval_singleton]
  intro hfin
  exact not_isOfFinOrder_sahaPalindromicRevProd hd (by omega) (by omega)
    (hsec ▸ isOfFinOrder_restrictLetter_of_fix hfix
      (isOfFinOrder_pow_of_isOfFinOrder (m + 1) hfin))

/-- For $d \ge 3$, every defining generator $a_i$ (`sahaGen d i`) has infinite order in $G_d$. -/
theorem not_isOfFinOrder_sahaGen {d : ℕ} (hd : 3 ≤ d) (i : Fin d) :
    ¬ IsOfFinOrder (sahaGen d i) := by
  have h0 : ¬ IsOfFinOrder (sahaGen d ⟨0, by omega⟩) := by
    have heq : sahaPrefixProd d 1 = sahaGen d ⟨0, by omega⟩ := by
      rw [sahaPrefixProd_succ (by omega)]
      simp
    exact heq ▸ not_isOfFinOrder_sahaPrefixProd hd le_rfl (by omega)
  have hi : ((treeAutPermCongr (cycShiftEquiv d)) ^ i.1) (sahaGen d ⟨0, by omega⟩) =
      sahaGen d i := by
    rw [treeAutPermCongr_cycShiftEquiv_pow_sahaGen]
    congr 1
    ext
    rw [val_cycShiftEquiv_pow, Nat.zero_add, Nat.mod_eq_of_lt i.2]
  rw [← hi, isOfFinOrder_map_mulEquiv_iff]
  exact h0

/-- For $d \ge 3$ and distinct generators $i \ne j$ in `Fin d`, the positive section of `[i, j]`
at letter `i` is the singleton `[i]`. -/
theorem sahaPosSectionWord_pair_self {d : ℕ} (hd : 3 ≤ d) {i j : Fin d} (hij : i ≠ j) :
    sahaPosSectionWord [i, j] i = [i] := by
  rw [sahaPosSectionWord_cons, sahaPosSectionWord_cons, sahaPosSectionWord_nil,
    sahaPosWordPerm_cons, sahaPosWordPerm_nil, mul_one, Equiv.Perm.one_apply, List.append_nil]
  by_cases h1 : i = cycSucc j
  · subst h1
    have hj_ne_s : j ≠ cycSucc j := (cycSucc_ne_self (by omega) j).symm
    have hj_ne_ss : j ≠ cycSucc (cycSucc j) := (cycSucc_cycSucc_ne_self hd j).symm
    rw [Equiv.swap_apply_right]
    simp [hj_ne_s, hj_ne_s.symm, hj_ne_ss]
  · rw [Equiv.swap_apply_of_ne_of_ne hij h1]
    simp [hij, h1]

private theorem exists_eq_replicate_or_append_ne {α : Type*} :
    ∀ {w : List α}, w ≠ [] →
      (∃ a : α, w = List.replicate w.length a) ∨
        ∃ (u : List α) (a b : α) (v : List α), a ≠ b ∧ w = u ++ [a, b] ++ v
  | [], hw => absurd rfl hw
  | [a], _ => Or.inl ⟨a, rfl⟩
  | a :: b :: rest, _ => by
    classical
    by_cases hab : a = b
    · subst hab
      rcases exists_eq_replicate_or_append_ne (w := a :: rest) (List.cons_ne_nil a rest) with
        ⟨c, hc⟩ | ⟨u, x, y, v, hxy, heq⟩
      · have hac : a = c := by
          have hhead := congrArg List.head? hc
          rw [List.head?_cons, List.length_cons, List.replicate_succ, List.head?_cons] at hhead
          exact Option.some.inj hhead
        subst hac
        exact Or.inl ⟨a, by rw [List.length_cons, List.replicate_succ, ← hc]⟩
      · exact Or.inr ⟨a :: u, x, y, v, hxy, by rw [heq]; simp [List.append_assoc]⟩
    · exact Or.inr ⟨[], a, b, rest, hab, rfl⟩

/-- For $d \ge 3$, no nonempty positive word over $A$ evaluates to the identity in $G_d$. -/
theorem sahaPosEval_ne_one {d : ℕ} (hd : 3 ≤ d) {w : List (Fin d)} (hw : w ≠ []) :
    sahaPosEval w ≠ 1 := by
  suffices ∀ (n : ℕ) (u : List (Fin d)), u.length = n → u ≠ [] → sahaPosEval u ≠ 1 from
    this w.length w rfl hw
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro u hlen hu_ne heval
    rcases exists_eq_replicate_or_append_ne hu_ne with ⟨i, hi_rep⟩ | ⟨u₁, i, j, u₂, hij, rfl⟩
    · rw [hi_rep, sahaPosEval_replicate] at heval
      exact not_isOfFinOrder_sahaGen hd i
        (isOfFinOrder_iff_pow_eq_one.mpr ⟨u.length, List.length_pos_iff.mpr hu_ne, heval⟩)
    · set x := (sahaPosWordPerm u₂).symm i
      have hx : sahaPosWordPerm u₂ x = i := (sahaPosWordPerm u₂).apply_symm_apply i
      have hsec : sahaPosSectionWord (u₁ ++ [i, j] ++ u₂) x =
          sahaPosSectionWord u₁ (sahaPosWordPerm ([i, j] ++ u₂) x) ++ [i] ++
            sahaPosSectionWord u₂ x := by
        rw [List.append_assoc, sahaPosSectionWord_append, sahaPosSectionWord_append, hx,
          sahaPosSectionWord_pair_self hd hij, ← List.append_assoc]
      have hsec_eval : sahaPosEval (sahaPosSectionWord (u₁ ++ [i, j] ++ u₂) x) = 1 := by
        rw [sahaPosEval_sahaPosSectionWord, heval, one_restrictLetter]
      have hsec_ne : sahaPosSectionWord (u₁ ++ [i, j] ++ u₂) x ≠ [] := by
        rw [hsec]; simp
      have hsec_lt : (sahaPosSectionWord (u₁ ++ [i, j] ++ u₂) x).length < n := by
        have h1 := length_sahaPosSectionWord_le u₁ (sahaPosWordPerm ([i, j] ++ u₂) x)
        have h2 := length_sahaPosSectionWord_le u₂ x
        rw [hsec, List.length_append, List.length_append, List.length_singleton]
        simp only [List.length_append, List.length_cons, List.length_nil] at hlen
        omega
      exact ih _ hsec_lt _ rfl hsec_ne hsec_eval

/-- Semigroup formulation of positive-word relator-freeness: for $d \ge 3$, no element of
`FreeSemigroup (Fin d)` maps to $1$ under `FreeSemigroup.lift (sahaGen d)`. -/
theorem freeSemigroupLift_sahaGen_ne_one {d : ℕ} (hd : 3 ≤ d) (w : FreeSemigroup (Fin d)) :
    FreeSemigroup.lift (sahaGen d) w ≠ 1 := by
  have hcomp : (FreeMonoid.lift (sahaGen d)).toMulHom.comp FreeSemigroup.toFreeMonoid =
      FreeSemigroup.lift (sahaGen d) := by
    ext i
    simp
  have hmon : ∀ x : FreeMonoid (Fin d),
      FreeMonoid.lift (sahaGen d) x = sahaPosEval (FreeMonoid.toList x) := by
    intro x
    induction x using FreeMonoid.inductionOn' with
    | one => rfl
    | of_mul i y ih =>
      rw [map_mul, FreeMonoid.lift_eval_of, ih, FreeMonoid.toList_of_mul, sahaPosEval_cons]
  have hne : FreeMonoid.toList (FreeSemigroup.toFreeMonoid w) ≠ [] := by
    intro hnil
    exact FreeSemigroup.toFreeMonoid_ne_one w (FreeMonoid.ext_iff.mpr hnil)
  have heval : FreeSemigroup.lift (sahaGen d) w =
      FreeMonoid.lift (sahaGen d) (FreeSemigroup.toFreeMonoid w) :=
    (DFunLike.congr_fun hcomp w).symm
  rw [heval, hmon]
  exact sahaPosEval_ne_one hd hne

end RelatorFree

end Papers.arxiv_2311_06393
