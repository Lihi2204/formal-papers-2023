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

public import PaperLib.GroupTheory.GroupAction.BranchGroup.Contracting
public import Papers.arxiv_2311_06393.WordProducts

/-!
# Non-Contracting Property of $G_d$

This module formalizes Lemma  and Theorem  of Sagar Saha and
K. V. Krishna (`arXiv:2311.06393v1`), proving that the full cyclic products `sahaCyclicRevProd d`
and `sahaCyclicProd d` have infinite order for $d \ge 3$ and deducing that $G_d$ is not
contracting (`not_isContracting_sahaGroup`).

## Main declarations

- `not_isOfFinOrder_sahaCyclicRevProd`, `not_isOfFinOrder_sahaCyclicProd`,
  `not_isContracting_sahaGroup`

## Source correspondence

- `main.tex` (`arXiv:2311.06393v1`), Section 3:
  - Lemma : `not_isOfFinOrder_sahaCyclicRevProd`,
    `not_isOfFinOrder_sahaCyclicProd`.
  - Theorem : `not_isContracting_sahaGroup`.

## Formalization Notes

- Proposition  (p. 3) omits the hypothesis $u \neq \varepsilon$ (falsified
  by the binary odometer in `PaperLib.GroupTheory.GroupAction.BranchGroup.Contracting`); in the
  proof of Theorem , the witness vertex is the length-$1$ word `[0]`, which is
  nonempty, so `TreeAut.not_isContracting_of_restrictLetter_eq_self` applies cleanly.
-/

@[expose] public section

namespace Papers.arxiv_2311_06393

open TreeAut
open PaperLib.TreeAut (IsContracting not_isContracting_of_restrictLetter_eq_self)

section NonContracting

private theorem fin_ne_of_val_ne {d : ℕ} {a b : Fin d} (h : a.1 ≠ b.1) : a ≠ b :=
  fun hab ↦ h (congrArg Fin.val hab)

private theorem drop_succ_cons_finRange {d k : ℕ} (hk : k < d) :
    (List.finRange d).drop k = ⟨k, hk⟩ :: (List.finRange d).drop (k + 1) := by
  have hlen : k < (List.finRange d).length := by simp [hk]
  rw [List.drop_eq_getElem_cons hlen, List.getElem_finRange]
  rfl

private theorem drop_take_cons_finRange {d k m : ℕ} (hkm : k < m) (hmd : m ≤ d) :
    ((List.finRange d).take m).drop k =
      ⟨k, by omega⟩ :: ((List.finRange d).take m).drop (k + 1) := by
  have hlen : k < ((List.finRange d).take m).length := by simp; omega
  rw [List.drop_eq_getElem_cons hlen, List.getElem_take, List.getElem_finRange]
  rfl

private theorem wreath_drop_two_finRange {d : ℕ} (hd : 3 ≤ d) :
    (sahaPosEval ((List.finRange d).drop 2)).firstLevelPerm ⟨1, by omega⟩ = ⟨1, by omega⟩ ∧
      (sahaPosEval ((List.finRange d).drop 2)).restrictLetter ⟨1, by omega⟩ = 1 ∧
      (∀ y : Fin d, 2 ≤ y.1 →
        (sahaPosEval ((List.finRange d).drop 2)).firstLevelPerm y = cycSucc y ∧
          (sahaPosEval ((List.finRange d).drop 2)).restrictLetter y = sahaGen d y) := by
  have heq : sahaPosEval ((List.finRange d).drop 2) =
      ((treeAutPermCongr (cycShiftEquiv d)) ^ 2) (sahaPrefixProd d (d - 2)) := by
    rw [sahaPrefixProd_def, treeAutPermCongr_cycShiftEquiv_pow_sahaPosEval, sahaPrefixWord_def,
      map_cycShiftEquiv_pow_take_finRange (by omega), show d - 2 + 2 = d by omega,
      List.take_of_length_le (by simp)]
  obtain ⟨ih_lo, _, _, ih_hi⟩ :=
    wreath_sahaPrefixProd (d := d) (m := d - 2) (by omega) (by omega)
  have hphi2 : ∀ (g : TreeAut (Fin d)) (y : Fin d),
      (((treeAutPermCongr (cycShiftEquiv d)) ^ 2) g).firstLevelPerm y =
        cycSucc (cycSucc (g.firstLevelPerm (cycPred (cycPred y)))) ∧
      (((treeAutPermCongr (cycShiftEquiv d)) ^ 2) g).restrictLetter y =
        ((treeAutPermCongr (cycShiftEquiv d)) ^ 2) (g.restrictLetter (cycPred (cycPred y))) := by
    intro g y
    rw [sq, MulAut.mul_apply, firstLevelPerm_treeAutPermCongr, firstLevelPerm_treeAutPermCongr,
      restrictLetter_treeAutPermCongr, restrictLetter_treeAutPermCongr]
    simp
  rw [heq]
  have hpp1 : cycPred (cycPred (⟨1, by omega⟩ : Fin d)) = ⟨d - 1, by omega⟩ := by
    rw [cycPred_of_pos le_rfl (by omega), show (⟨1 - 1, by omega⟩ : Fin d) = ⟨0, by omega⟩ by rfl,
      cycPred_zero (by omega)]
  refine ⟨?_, ?_, ?_⟩
  · rw [(hphi2 _ _).1, hpp1, (ih_hi ⟨d - 1, by omega⟩ (by simp; omega)).1, ← hpp1, cycSucc_cycPred,
      cycSucc_cycPred]
  · rw [(hphi2 _ _).2, hpp1, (ih_hi ⟨d - 1, by omega⟩ (by simp; omega)).2, map_one]
  · intro y hy2
    obtain ⟨hp, hs⟩ := hphi2 _ y
    have hpp_val : (cycPred (cycPred y)).1 = y.1 - 2 := by
      have h1 : cycPred y = ⟨y.1 - 1, by omega⟩ := cycPred_of_pos (by omega) y.2
      rw [h1, cycPred_of_pos (by omega) (by omega)]
      simp; omega
    obtain ⟨h1, h2⟩ := ih_lo (cycPred (cycPred y)) (by omega)
    rw [hp, hs, h1, h2, treeAutPermCongr_cycShiftEquiv_pow_sahaGen, cycSucc_cycPred,
      cycSucc_cycPred]
    have hpow2 : (cycShiftEquiv d ^ 2) (cycPred (cycPred y)) = y := by
      rw [sq, Equiv.Perm.mul_apply, cycShiftEquiv_apply, cycShiftEquiv_apply, cycSucc_cycPred,
        cycSucc_cycPred]
    rw [hpow2]
    exact ⟨rfl, rfl⟩

/-- For $d \ge 3$, the full product $a_1 a_2 \cdots a_d$ (`sahaCyclicRevProd d`) has infinite order
in $G_d \le \mathrm{Aut}(\mathrm{Fin}(d)^*)$. -/
theorem not_isOfFinOrder_sahaCyclicRevProd {d : ℕ} (hd : 3 ≤ d) :
    ¬ IsOfFinOrder (sahaCyclicRevProd d) := by
  obtain ⟨_, _, ih_mid, _⟩ := wreath_sahaPrefixRevProd (d := d) (m := d - 1) (by omega) (by omega)
  set G := sahaCyclicRevProd d
  have hrew : G = sahaGen d ⟨d - 1, by omega⟩ * sahaPrefixRevProd d (d - 1) :=
    sahaCyclicRevProd_eq_step (by omega)
  have hcs := cycSucc_pred_self (d := d) (by omega)
  have hG1 : G.firstLevelPerm ⟨1, by omega⟩ = ⟨d - 1, by omega⟩ ∧
      G.restrictLetter ⟨1, by omega⟩ = sahaGen d ⟨0, by omega⟩ * sahaGen d ⟨1, by omega⟩ := by
    obtain ⟨hp1, hs1⟩ := ih_mid ⟨1, by omega⟩ le_rfl (by omega)
    have hp0 : cycPred (⟨1, by omega⟩ : Fin d) = ⟨0, by omega⟩ := cycPred_of_pos le_rfl (by omega)
    rw [hrew, firstLevelPerm_mul, Equiv.Perm.mul_apply, restrictLetter_mul, hp1, hs1, hp0,
      firstLevelPerm_sahaGen, ← hcs, restrictLetter_sahaGen_cycSucc, hcs, Equiv.swap_apply_right]
    exact ⟨rfl, rfl⟩
  have hGge2 : ∀ x : Fin d, 2 ≤ x.1 →
      G.firstLevelPerm x = cycPred x ∧ G.restrictLetter x = sahaGen d x := by
    intro x hx2
    obtain ⟨hpx, hsx⟩ := ih_mid x (by omega) (by omega)
    have hpx_val : (cycPred x).1 = x.1 - 1 := by
      have := congrArg Fin.val (cycPred_of_pos (by omega) x.2)
      simpa using this
    have hne1 : cycPred x ≠ ⟨d - 1, by omega⟩ := fin_ne_of_val_ne (by rw [hpx_val]; dsimp; omega)
    have hne2 : cycPred x ≠ cycSucc ⟨d - 1, by omega⟩ := by
      rw [hcs]; exact fin_ne_of_val_ne (by rw [hpx_val]; dsimp; omega)
    rw [hrew, firstLevelPerm_mul, Equiv.Perm.mul_apply, restrictLetter_mul, hpx, hsx,
      firstLevelPerm_sahaGen, Equiv.swap_apply_of_ne_of_ne hne1 hne2,
      restrictLetter_sahaGen_of_ne hne1 hne2, one_mul]
    exact ⟨rfl, rfl⟩
  set H := sahaPosEval ((List.finRange d).drop 2) *
    (sahaGen d ⟨0, by omega⟩ * sahaGen d ⟨1, by omega⟩)
  have hG_pow : ∀ r : ℕ, (hr1 : 1 ≤ r) → (hrd : r ≤ d - 1) →
      (G ^ r).firstLevelPerm ⟨1, by omega⟩ = ⟨d - r, by omega⟩ ∧
        (G ^ r).restrictLetter ⟨1, by omega⟩ =
          sahaPosEval ((List.finRange d).drop (d + 1 - r)) *
            (sahaGen d ⟨0, by omega⟩ * sahaGen d ⟨1, by omega⟩) := by
    intro r hr1 hrd
    induction r with
    | zero => omega
    | succ r ih =>
      rcases Nat.eq_zero_or_pos r with rfl | hr_pos
      · rw [pow_one, show d + 1 - 1 = d by omega, show (List.finRange d).drop d = [] by simp,
          sahaPosEval_nil, one_mul]
        exact hG1
      · obtain ⟨ihp, ihs⟩ := ih hr_pos (by omega)
        obtain ⟨hgp, hgs⟩ := hGge2 ⟨d - r, by omega⟩ (by dsimp; omega)
        rw [pow_succ', firstLevelPerm_mul, Equiv.Perm.mul_apply, restrictLetter_mul, ihp, ihs, hgp,
          hgs, ← mul_assoc, cycPred_of_pos (by omega) (by omega)]
        refine ⟨Fin.ext (by simp; omega), congrArg (· * _) ?_⟩
        have hdrop : d + 1 - r = (d + 1 - (r + 1)) + 1 := by omega
        rw [drop_succ_cons_finRange (k := d + 1 - (r + 1)) (by omega), ← hdrop, sahaPosEval_cons]
        congr 1
        congr 1; ext; dsimp; omega
  obtain ⟨hG_fix, hG_sec⟩ := hG_pow (d - 1) (by omega) le_rfl
  have hG_fix' : (G ^ (d - 1)).firstLevelPerm ⟨1, by omega⟩ = ⟨1, by omega⟩ :=
    hG_fix.trans (Fin.ext (by simp; omega))
  have hG_sec' : (G ^ (d - 1)).restrictLetter ⟨1, by omega⟩ = H := by
    rwa [show d + 1 - (d - 1) = 2 by omega] at hG_sec
  have hG_ne : ∀ r : ℕ, 1 ≤ r → r < d - 1 →
      (G ^ r).firstLevelPerm ⟨1, by omega⟩ ≠ ⟨1, by omega⟩ := by
    intro r hr1 hlt h
    have := congrArg Fin.val ((hG_pow r hr1 (by omega)).1.symm.trans h)
    simp at this; omega
  obtain ⟨hV1p, hV1s, hVge2⟩ := wreath_drop_two_finRange hd
  have hcs0 : cycSucc (⟨0, by omega⟩ : Fin d) = ⟨1, by omega⟩ := cycSucc_of_succ_lt (by omega)
  have hcs1 : cycSucc (⟨1, by omega⟩ : Fin d) = ⟨2, by omega⟩ := cycSucc_of_succ_lt hd
  have h01_0 : (sahaGen d ⟨0, by omega⟩ * sahaGen d ⟨1, by omega⟩).firstLevelPerm ⟨0, by omega⟩ =
      ⟨1, by omega⟩ ∧
      (sahaGen d ⟨0, by omega⟩ * sahaGen d ⟨1, by omega⟩).restrictLetter ⟨0, by omega⟩ =
        sahaGen d ⟨0, by omega⟩ := by
    have hne01 : (⟨0, by omega⟩ : Fin d) ≠ ⟨1, by omega⟩ := fin_ne_of_val_ne (by simp)
    have hne02 : (⟨0, by omega⟩ : Fin d) ≠ cycSucc ⟨1, by omega⟩ := by
      rw [hcs1]; exact fin_ne_of_val_ne (by simp)
    simp only [firstLevelPerm_mul, Equiv.Perm.mul_apply, restrictLetter_mul, firstLevelPerm_sahaGen,
      Equiv.swap_apply_of_ne_of_ne hne01 hne02, restrictLetter_sahaGen_of_ne hne01 hne02, mul_one,
      hcs0, Equiv.swap_apply_left, restrictLetter_sahaGen_self, and_self]
  have h01_1 : (sahaGen d ⟨0, by omega⟩ * sahaGen d ⟨1, by omega⟩).firstLevelPerm ⟨1, by omega⟩ =
      ⟨2, by omega⟩ ∧
      (sahaGen d ⟨0, by omega⟩ * sahaGen d ⟨1, by omega⟩).restrictLetter ⟨1, by omega⟩ =
        sahaGen d ⟨1, by omega⟩ := by
    have hne20 : (⟨2, by omega⟩ : Fin d) ≠ ⟨0, by omega⟩ := fin_ne_of_val_ne (by simp)
    have hne21 : (⟨2, by omega⟩ : Fin d) ≠ cycSucc ⟨0, by omega⟩ := by
      rw [hcs0]; exact fin_ne_of_val_ne (by simp)
    simp only [firstLevelPerm_mul, Equiv.Perm.mul_apply, restrictLetter_mul, firstLevelPerm_sahaGen,
      hcs1, Equiv.swap_apply_left, restrictLetter_sahaGen_self,
      Equiv.swap_apply_of_ne_of_ne hne20 hne21, restrictLetter_sahaGen_of_ne hne20 hne21, one_mul,
      and_self]
  have hH0 : H.firstLevelPerm ⟨0, by omega⟩ = ⟨1, by omega⟩ ∧
      H.restrictLetter ⟨0, by omega⟩ = sahaGen d ⟨0, by omega⟩ := by
    rw [firstLevelPerm_mul, Equiv.Perm.mul_apply, restrictLetter_mul, h01_0.1, h01_0.2, hV1p, hV1s,
      one_mul]
    exact ⟨rfl, rfl⟩
  have hH1 : H.firstLevelPerm ⟨1, by omega⟩ = cycSucc ⟨2, by omega⟩ ∧
      H.restrictLetter ⟨1, by omega⟩ = sahaGen d ⟨2, by omega⟩ * sahaGen d ⟨1, by omega⟩ := by
    obtain ⟨hvp, hvs⟩ := hVge2 ⟨2, by omega⟩ le_rfl
    rw [firstLevelPerm_mul, Equiv.Perm.mul_apply, restrictLetter_mul, h01_1.1, h01_1.2, hvp, hvs]
    exact ⟨rfl, rfl⟩
  have hHge3 : ∀ x : Fin d, 3 ≤ x.1 →
      H.firstLevelPerm x = cycSucc x ∧ H.restrictLetter x = sahaGen d x := by
    intro x hx3
    have hne1 : x ≠ ⟨1, by omega⟩ := fin_ne_of_val_ne (by simp; omega)
    have hne2 : x ≠ cycSucc ⟨1, by omega⟩ := by rw [hcs1]; exact fin_ne_of_val_ne (by simp; omega)
    have hne0 : x ≠ ⟨0, by omega⟩ := fin_ne_of_val_ne (by simp; omega)
    have hne01 : x ≠ cycSucc ⟨0, by omega⟩ := by rw [hcs0]; exact fin_ne_of_val_ne (by simp; omega)
    obtain ⟨hvp, hvs⟩ := hVge2 x (by omega)
    have h01x : (sahaGen d ⟨0, by omega⟩ * sahaGen d ⟨1, by omega⟩).firstLevelPerm x = x ∧
        (sahaGen d ⟨0, by omega⟩ * sahaGen d ⟨1, by omega⟩).restrictLetter x = 1 := by
      simp only [firstLevelPerm_mul, Equiv.Perm.mul_apply, restrictLetter_mul,
        firstLevelPerm_sahaGen, Equiv.swap_apply_of_ne_of_ne hne1 hne2,
        restrictLetter_sahaGen_of_ne hne1 hne2, mul_one,
        Equiv.swap_apply_of_ne_of_ne hne0 hne01, restrictLetter_sahaGen_of_ne hne0 hne01, and_self]
    rw [firstLevelPerm_mul, Equiv.Perm.mul_apply, restrictLetter_mul, h01x.1, h01x.2, mul_one,
      hvp, hvs]
    exact ⟨rfl, rfl⟩
  have hH_mid : ∀ r : ℕ, (hr2 : 2 ≤ r) → (hlt : r < d - 1) →
      (H ^ r).firstLevelPerm ⟨0, by omega⟩ = ⟨r + 1, by omega⟩ ∧
        (H ^ r).restrictLetter ⟨0, by omega⟩ = sahaPrefixRevProd d (r + 1) := by
    intro r hr2 hlt
    induction r with
    | zero => omega
    | succ r ih =>
      rcases Nat.eq_or_lt_of_le (show 1 ≤ r by omega) with rfl | hr_gt1
      · rw [pow_succ', pow_one, firstLevelPerm_mul, Equiv.Perm.mul_apply, restrictLetter_mul,
          hH0.1, hH0.2, hH1.1, hH1.2, cycSucc_of_succ_lt (by omega)]
        refine ⟨rfl, ?_⟩
        rw [sahaPrefixRevProd_succ (by omega), sahaPrefixRevProd_succ (by omega),
          sahaPrefixRevProd_succ (by omega)]
        simp [mul_assoc]
      · obtain ⟨ihp, ihs⟩ := ih (by omega) (by omega)
        obtain ⟨hhp, hhs⟩ := hHge3 ⟨r + 1, by omega⟩ (by simp; omega)
        rw [pow_succ', firstLevelPerm_mul, Equiv.Perm.mul_apply, restrictLetter_mul, ihp, ihs,
          hhp, hhs, cycSucc_of_succ_lt (by omega), sahaPrefixRevProd_succ (k := r + 1) (by omega)]
        exact ⟨rfl, rfl⟩
  have hH_ne : ∀ r : ℕ, 1 ≤ r → r < d - 1 →
      (H ^ r).firstLevelPerm ⟨0, by omega⟩ ≠ ⟨0, by omega⟩ := by
    intro r hr1 hlt
    rcases Nat.eq_or_lt_of_le hr1 with rfl | hr2
    · rw [pow_one, hH0.1]; exact fin_ne_of_val_ne (by simp)
    · rw [(hH_mid r hr2 hlt).1]; exact fin_ne_of_val_ne (by simp)
  have hH_end : (H ^ (d - 1)).firstLevelPerm ⟨0, by omega⟩ = ⟨0, by omega⟩ ∧
      (H ^ (d - 1)).restrictLetter ⟨0, by omega⟩ = 1 * G * 1⁻¹ := by
    rw [one_mul, inv_one, mul_one]
    rcases Nat.eq_or_lt_of_le hd with rfl | hd4
    · rw [show (3 - 1 : ℕ) = 2 by rfl, pow_succ', pow_one, firstLevelPerm_mul,
        Equiv.Perm.mul_apply, restrictLetter_mul, hH0.1, hH0.2, hH1.1, hH1.2,
        cycSucc_pred_self (by omega)]
      refine ⟨rfl, ?_⟩
      change sahaGen 3 ⟨2, _⟩ * sahaGen 3 ⟨1, _⟩ * sahaGen 3 ⟨0, _⟩ = sahaCyclicRevProd 3
      rw [sahaCyclicRevProd_eq_step (by omega), sahaPrefixRevProd_succ (by omega),
        sahaPrefixRevProd_succ (by omega)]
      simp [mul_assoc]
    · obtain ⟨ihp, ihs⟩ := hH_mid (d - 2) (by omega) (by omega)
      obtain ⟨hhp, hhs⟩ := hHge3 ⟨d - 1, by omega⟩ (by simp; omega)
      have hd21 : (⟨d - 2 + 1, by omega⟩ : Fin d) = ⟨d - 1, by omega⟩ := Fin.ext (by simp; omega)
      rw [show d - 1 = (d - 2) + 1 by omega, pow_succ', firstLevelPerm_mul, Equiv.Perm.mul_apply,
        restrictLetter_mul, ihp, ihs, hd21, hhp, hhs, cycSucc_pred_self (by omega),
        show d - 2 + 1 = d - 1 by omega, ← sahaCyclicRevProd_eq_step (by omega)]
      exact ⟨rfl, rfl⟩
  exact not_isOfFinOrder_of_mutual_cycle_section (by omega) hG_ne hG_fix' hG_sec'
    hH_ne hH_end.1 hH_end.2

/-- For $d \ge 3$, the left-action full cyclic product `sahaCyclicProd d` also has infinite order
in `TreeAut (Fin d)`. -/
theorem not_isOfFinOrder_sahaCyclicProd {d : ℕ} (hd : 3 ≤ d) :
    ¬ IsOfFinOrder (sahaCyclicProd d) := by
  obtain ⟨ih_lo, _, _, _⟩ := wreath_sahaPrefixProd (d := d) (m := d - 1) (by omega) (by omega)
  set P := sahaCyclicProd d
  have hP_eq : P = sahaPrefixProd d (d - 1) * sahaGen d ⟨d - 1, by omega⟩ :=
    sahaCyclicProd_eq_step (by omega)
  have hcs := cycSucc_pred_self (d := d) (by omega)
  have hcs0 : cycSucc (⟨0, by omega⟩ : Fin d) = ⟨1, by omega⟩ := cycSucc_of_succ_lt (by omega)
  have hP_lo : ∀ x : Fin d, 1 ≤ x.1 → x.1 < d - 1 →
      P.firstLevelPerm x = cycSucc x ∧ P.restrictLetter x = sahaGen d x := by
    intro x hx1 hlt
    obtain ⟨hp, hs⟩ := ih_lo x hlt
    have hne1 : x ≠ ⟨d - 1, by omega⟩ := fin_ne_of_val_ne (by simp; omega)
    have hne2 : x ≠ cycSucc ⟨d - 1, by omega⟩ := by
      rw [hcs]; exact fin_ne_of_val_ne (by simp; omega)
    rw [hP_eq, firstLevelPerm_mul, Equiv.Perm.mul_apply, restrictLetter_mul,
      firstLevelPerm_sahaGen, Equiv.swap_apply_of_ne_of_ne hne1 hne2,
      restrictLetter_sahaGen_of_ne hne1 hne2, mul_one, hp, hs]
    exact ⟨rfl, rfl⟩
  have hP_hi : P.firstLevelPerm ⟨d - 1, by omega⟩ = ⟨1, by omega⟩ ∧
      P.restrictLetter ⟨d - 1, by omega⟩ =
        sahaGen d ⟨0, by omega⟩ * sahaGen d ⟨d - 1, by omega⟩ := by
    obtain ⟨hp0, hs0⟩ := ih_lo ⟨0, by omega⟩ (by dsimp; omega)
    rw [hP_eq, firstLevelPerm_mul, Equiv.Perm.mul_apply, restrictLetter_mul,
      firstLevelPerm_sahaGen, hcs, Equiv.swap_apply_left, restrictLetter_sahaGen_self, hp0, hs0,
      hcs0]
    exact ⟨rfl, rfl⟩
  set R := sahaGen d ⟨0, by omega⟩ * sahaPosEval (((List.finRange d).drop 1).reverse)
  have hP_pow : ∀ r : ℕ, (hr1 : 1 ≤ r) → (hlt : r < d - 1) →
      (P ^ r).firstLevelPerm ⟨1, by omega⟩ = ⟨r + 1, by omega⟩ ∧
        (P ^ r).restrictLetter ⟨1, by omega⟩ =
          sahaPosEval ((((List.finRange d).take (r + 1)).drop 1).reverse) := by
    intro r hr1 hlt
    induction r with
    | zero => omega
    | succ r ih =>
      rcases Nat.eq_zero_or_pos r with rfl | hr_pos
      · obtain ⟨hp, hs⟩ := hP_lo ⟨1, by omega⟩ le_rfl hlt
        rw [pow_one, hp, hs, cycSucc_of_succ_lt (by omega),
          drop_take_cons_finRange (by omega) (by omega),
          show ((List.finRange d).take 2).drop 2 = [] by simp, List.reverse_singleton,
          sahaPosEval_singleton]
        exact ⟨rfl, rfl⟩
      · obtain ⟨ihp, ihs⟩ := ih hr_pos (by omega)
        obtain ⟨hp, hs⟩ := hP_lo ⟨r + 1, by omega⟩ (by dsimp; omega) (by dsimp; omega)
        rw [pow_succ', firstLevelPerm_mul, Equiv.Perm.mul_apply, restrictLetter_mul, ihp, ihs, hp,
          hs, cycSucc_of_succ_lt (by omega)]
        refine ⟨rfl, ?_⟩
        have htake := sahaPrefixWord_succ (d := d) (k := r + 1) (by omega)
        simp only [sahaPrefixWord_def] at htake
        rw [htake, List.drop_append_of_le_length (by simp; omega), List.reverse_append,
          List.reverse_singleton, List.singleton_append, sahaPosEval_cons]
  have hP_ne : ∀ r : ℕ, 1 ≤ r → r < d - 1 →
      (P ^ r).firstLevelPerm ⟨1, by omega⟩ ≠ ⟨1, by omega⟩ := by
    intro r hr1 hlt h
    have := congrArg Fin.val ((hP_pow r hr1 hlt).1.symm.trans h)
    simp at this; omega
  have hP_end : (P ^ (d - 1)).firstLevelPerm ⟨1, by omega⟩ = ⟨1, by omega⟩ ∧
      (P ^ (d - 1)).restrictLetter ⟨1, by omega⟩ = R := by
    rcases Nat.eq_or_lt_of_le hd with rfl | hd4
    · obtain ⟨hp1, hs1⟩ := hP_lo ⟨1, by omega⟩ le_rfl (by dsimp; omega)
      have hcs1 : cycSucc (⟨1, by omega⟩ : Fin 3) = ⟨2, by omega⟩ := cycSucc_of_succ_lt (by omega)
      rw [show (3 - 1 : ℕ) = 2 by rfl, pow_succ', pow_one, firstLevelPerm_mul,
        Equiv.Perm.mul_apply, restrictLetter_mul, hp1, hs1, hcs1, hP_hi.1, hP_hi.2]
      refine ⟨rfl, ?_⟩
      change sahaGen 3 ⟨0, _⟩ * sahaGen 3 ⟨2, _⟩ * sahaGen 3 ⟨1, _⟩ =
        sahaGen 3 ⟨0, _⟩ * sahaPosEval (((List.finRange 3).drop 1).reverse)
      have hdrop : (List.finRange 3).drop 1 = [⟨1, by omega⟩, ⟨2, by omega⟩] := by
        rw [drop_succ_cons_finRange (by omega), drop_succ_cons_finRange (by omega),
          show (List.finRange 3).drop (2 + 1) = [] by simp]
      rw [hdrop, List.reverse_cons, List.reverse_singleton, List.singleton_append,
        sahaPosEval_cons, sahaPosEval_singleton, mul_assoc]
    · obtain ⟨ihp, ihs⟩ := hP_pow (d - 2) (by omega) (by omega)
      have hd21 : (⟨d - 2 + 1, by omega⟩ : Fin d) = ⟨d - 1, by omega⟩ := Fin.ext (by simp; omega)
      rw [show d - 1 = (d - 2) + 1 by omega, pow_succ', firstLevelPerm_mul, Equiv.Perm.mul_apply,
        restrictLetter_mul, ihp, ihs, hd21, hP_hi.1, hP_hi.2, show d - 2 + 1 = d - 1 by omega,
        mul_assoc]
      refine ⟨rfl, congrArg (sahaGen d ⟨0, by omega⟩ * ·) ?_⟩
      have hfull : List.finRange d = (List.finRange d).take (d - 1) ++ [⟨d - 1, by omega⟩] := by
        have hs := sahaPrefixWord_succ (d := d) (k := d - 1) (by omega)
        simp only [sahaPrefixWord_def, show d - 1 + 1 = d by omega,
          List.take_of_length_le (List.length_finRange (n := d)).le] at hs
        exact hs
      conv_rhs => rw [hfull]
      rw [List.drop_append_of_le_length (by simp; omega), List.reverse_append,
        List.reverse_singleton, List.singleton_append, sahaPosEval_cons]
  obtain ⟨_, _, q_mid, _⟩ := wreath_sahaPrefixRevProd (d := d) (m := d - 1) (by omega) (by omega)
  have hW_eq : sahaPosEval (((List.finRange d).drop 1).reverse) =
      treeAutPermCongr (cycShiftEquiv d) (sahaPrefixRevProd d (d - 1)) := by
    have hpow1 := treeAutPermCongr_cycShiftEquiv_pow_sahaPosEval d 1
      ((sahaPrefixWord d (d - 1)).reverse)
    rw [← sahaPrefixRevProd_def, List.map_reverse, sahaPrefixWord_def,
      map_cycShiftEquiv_pow_take_finRange (k := 1) (by omega), show d - 1 + 1 = d by omega,
      List.take_of_length_le (List.length_finRange (n := d)).le, pow_one] at hpow1
    exact hpow1.symm
  have hW_pos : ∀ x : Fin d, x ≠ ⟨1, by omega⟩ →
      (treeAutPermCongr (cycShiftEquiv d) (sahaPrefixRevProd d (d - 1))).firstLevelPerm x =
        cycPred x ∧
      (treeAutPermCongr (cycShiftEquiv d) (sahaPrefixRevProd d (d - 1))).restrictLetter x =
        sahaGen d x := by
    intro x hx1
    have hz1 : 1 ≤ (cycPred x).1 := by
      by_contra h0
      have hz0 : cycPred x = ⟨0, by omega⟩ :=
        Fin.ext (by
          have := Nat.le_of_not_lt (mt Nat.succ_le_of_lt h0)
          exact Nat.le_zero.mp (by omega))
      exact hx1 (by rw [← cycSucc_cycPred x, hz0, hcs0])
    obtain ⟨qp, qs⟩ := q_mid (cycPred x) hz1 (by
      have hlt : (cycPred x).1 < d := (cycPred x).2
      rw [Nat.le_sub_one_iff_lt (by omega)]
      exact hlt)
    rw [firstLevelPerm_treeAutPermCongr, restrictLetter_treeAutPermCongr, Equiv.permCongr_apply,
      cycShiftEquiv_apply, cycShiftEquiv_symm_apply, qp, qs, treeAutPermCongr_cycShiftEquiv_sahaGen,
      cycSucc_cycPred, cycSucc_cycPred]
    exact ⟨rfl, rfl⟩
  have hR0 : R.firstLevelPerm ⟨0, by omega⟩ = ⟨d - 1, by omega⟩ ∧
      R.restrictLetter ⟨0, by omega⟩ = sahaGen d ⟨0, by omega⟩ := by
    obtain ⟨wp, ws⟩ := hW_pos ⟨0, by omega⟩ (fin_ne_of_val_ne (by simp))
    have hne1 : (⟨d - 1, by omega⟩ : Fin d) ≠ ⟨0, by omega⟩ := fin_ne_of_val_ne (by simp; omega)
    have hne2 : (⟨d - 1, by omega⟩ : Fin d) ≠ cycSucc ⟨0, by omega⟩ := by
      rw [hcs0]; exact fin_ne_of_val_ne (by simp; omega)
    rw [firstLevelPerm_mul, Equiv.Perm.mul_apply, restrictLetter_mul, hW_eq, wp, ws,
      cycPred_zero (by omega), firstLevelPerm_sahaGen, Equiv.swap_apply_of_ne_of_ne hne1 hne2,
      restrictLetter_sahaGen_of_ne hne1 hne2, one_mul]
    exact ⟨rfl, rfl⟩
  have hR2 : R.firstLevelPerm ⟨2, by omega⟩ = ⟨0, by omega⟩ ∧
      R.restrictLetter ⟨2, by omega⟩ = sahaGen d ⟨1, by omega⟩ * sahaGen d ⟨2, by omega⟩ := by
    obtain ⟨wp, ws⟩ := hW_pos ⟨2, by omega⟩ (fin_ne_of_val_ne (by simp))
    have hp2 : cycPred (⟨2, by omega⟩ : Fin d) = ⟨1, by omega⟩ := cycPred_of_pos (by omega) hd
    rw [firstLevelPerm_mul, Equiv.Perm.mul_apply, restrictLetter_mul, hW_eq, wp, ws, hp2,
      firstLevelPerm_sahaGen, hcs0, Equiv.swap_apply_right, ← hcs0,
      restrictLetter_sahaGen_cycSucc, hcs0]
    exact ⟨rfl, rfl⟩
  have hRge3 : ∀ x : Fin d, 3 ≤ x.1 →
      R.firstLevelPerm x = cycPred x ∧ R.restrictLetter x = sahaGen d x := by
    intro x hx3
    obtain ⟨wp, ws⟩ := hW_pos x (fin_ne_of_val_ne (by simp; omega))
    have hpx_val : (cycPred x).1 = x.1 - 1 := by
      have := congrArg Fin.val (cycPred_of_pos (by omega) x.2)
      simpa using this
    have hne1 : cycPred x ≠ ⟨0, by omega⟩ := fin_ne_of_val_ne (by rw [hpx_val]; dsimp; omega)
    have hne2 : cycPred x ≠ cycSucc ⟨0, by omega⟩ := by
      rw [hcs0]; exact fin_ne_of_val_ne (by rw [hpx_val]; dsimp; omega)
    rw [firstLevelPerm_mul, Equiv.Perm.mul_apply, restrictLetter_mul, hW_eq, wp, ws,
      firstLevelPerm_sahaGen, Equiv.swap_apply_of_ne_of_ne hne1 hne2,
      restrictLetter_sahaGen_of_ne hne1 hne2, one_mul]
    exact ⟨rfl, rfl⟩
  have hR_pow : ∀ r : ℕ, (hr1 : 1 ≤ r) → (hlt : r < d - 1) →
      (R ^ r).firstLevelPerm ⟨0, by omega⟩ = ⟨d - r, by omega⟩ ∧
        (R ^ r).restrictLetter ⟨0, by omega⟩ =
          sahaPosEval ((List.finRange d).drop (d + 1 - r)) * sahaGen d ⟨0, by omega⟩ := by
    intro r hr1 hlt
    induction r with
    | zero => omega
    | succ r ih =>
      rcases Nat.eq_zero_or_pos r with rfl | hr_pos
      · rw [pow_one, show d + 1 - 1 = d by omega, show (List.finRange d).drop d = [] by simp,
          sahaPosEval_nil, one_mul]
        exact hR0
      · obtain ⟨ihp, ihs⟩ := ih hr_pos (by omega)
        obtain ⟨hrp, hrs⟩ := hRge3 ⟨d - r, by omega⟩ (by dsimp; omega)
        rw [pow_succ', firstLevelPerm_mul, Equiv.Perm.mul_apply, restrictLetter_mul, ihp, ihs, hrp,
          hrs, ← mul_assoc, cycPred_of_pos (by omega) (by omega)]
        refine ⟨Fin.ext (by simp; omega), congrArg (· * _) ?_⟩
        have hdrop : d + 1 - r = (d + 1 - (r + 1)) + 1 := by omega
        rw [drop_succ_cons_finRange (k := d + 1 - (r + 1)) (by omega), ← hdrop, sahaPosEval_cons]
        congr 1
        congr 1; ext; dsimp; omega
  have hR_ne : ∀ r : ℕ, 1 ≤ r → r < d - 1 →
      (R ^ r).firstLevelPerm ⟨0, by omega⟩ ≠ ⟨0, by omega⟩ := by
    intro r hr1 hlt h
    have := congrArg Fin.val ((hR_pow r hr1 hlt).1.symm.trans h)
    simp at this; omega
  have hR_end : (R ^ (d - 1)).firstLevelPerm ⟨0, by omega⟩ = ⟨0, by omega⟩ ∧
      (R ^ (d - 1)).restrictLetter ⟨0, by omega⟩ =
        (sahaGen d ⟨0, by omega⟩)⁻¹ * P * ((sahaGen d ⟨0, by omega⟩)⁻¹)⁻¹ := by
    rw [inv_inv]
    obtain ⟨ihp, ihs⟩ := hR_pow (d - 2) (by omega) (by omega)
    have hd2 : (⟨d - (d - 2), by omega⟩ : Fin d) = ⟨2, by omega⟩ := Fin.ext (by simp; omega)
    rw [show d - 1 = (d - 2) + 1 by omega, pow_succ', firstLevelPerm_mul, Equiv.Perm.mul_apply,
      restrictLetter_mul, ihp, ihs, hd2, hR2.1, hR2.2, show d + 1 - (d - 2) = 3 by omega]
    refine ⟨rfl, ?_⟩
    have hP_unfold : P = sahaGen d ⟨0, by omega⟩ *
        (sahaGen d ⟨1, by omega⟩ * (sahaGen d ⟨2, by omega⟩ *
          sahaPosEval ((List.finRange d).drop 3))) := by
      change sahaPosEval ((List.finRange d).drop 0) = _
      rw [drop_succ_cons_finRange (by omega), drop_succ_cons_finRange (by omega),
        drop_succ_cons_finRange (by omega), sahaPosEval_cons, sahaPosEval_cons, sahaPosEval_cons]
    rw [hP_unfold]
    simp [mul_assoc]
  exact not_isOfFinOrder_of_mutual_cycle_section (by omega) hP_ne hP_end.1 hP_end.2
    hR_ne hR_end.1 hR_end.2


/-- For $d \ge 3$, Saha and Krishna's group $G_d$ (`sahaGroup d`) is not contracting, witnessed by
the infinite-order full cyclic product $g = a_{d-1} \cdots a_1 a_0 \in G_d$ satisfying $g(0) = 0$
and $g|_0 = g$. -/
theorem not_isContracting_sahaGroup {d : ℕ} (hd : 3 ≤ d) :
    ¬ IsContracting (sahaGroup d) :=
  not_isContracting_of_restrictLetter_eq_self
    (sahaCyclicRevProd_mem_sahaGroup d)
    ⟨0, by omega⟩
    (firstLevelPerm_sahaCyclicRevProd_zero hd)
    (restrictLetter_sahaCyclicRevProd_zero hd)
    (not_isOfFinOrder_sahaCyclicRevProd hd)

end NonContracting

end Papers.arxiv_2311_06393
