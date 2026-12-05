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

public import Papers.arxiv_2311_06393.WordCalculus

import Mathlib.Tactic.Linarith

/-!
# Prefix, Cyclic, and Palindromic Products and Mutual-Cycle Order Criterion

This module defines the prefix, full cyclic, and palindromic products (`sahaPrefixProd`,
`sahaPrefixRevProd`, `sahaCyclicProd`, `sahaCyclicRevProd`, `sahaPalindromicProd`,
`sahaPalindromicRevProd`), computes their first-level wreath recursions, and establishes the mutual
cyclic-section infinite-order criterion `not_isOfFinOrder_of_mutual_cycle_section`.

## Main declarations

- `isOfFinOrder_restrictLetter_of_fix`, `not_isOfFinOrder_of_mutual_cycle_section`
- `sahaPrefixWord`, `sahaPrefixProd`, `sahaPrefixRevProd`, `sahaCyclicProd`,
  `sahaCyclicRevProd`, `sahaPalindromicWord`, `sahaPalindromicProd`, `sahaPalindromicRevProd`
- `wreath_sahaPrefixRevProd`, `wreath_sahaPrefixProd`,
  `firstLevelPerm_sahaCyclicRevProd_zero`, `sahaCyclicRevProd_apply_zero`,
  `restrictLetter_sahaCyclicRevProd_zero`

## Source correspondence

- `main.tex` (`arXiv:2311.06393v1`), Section 3:
  preliminary wreath-recursion formulas for the cyclic product $a_1 \cdots a_d$ and prefix
  products $a_1 \cdots a_m$ in Lemmas , , and
  .

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2311_06393

open TreeAut

section InfiniteOrderAndRelatorFree

private theorem firstLevelPerm_pow_of_fix {X : Type*} {f : TreeAut X} {x : X}
    (hf : f.firstLevelPerm x = x) (n : ℕ) : (f ^ n).firstLevelPerm x = x := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', firstLevelPerm_mul, Equiv.Perm.mul_apply, ih, hf]

private theorem restrictLetter_pow_of_fix {X : Type*} {f : TreeAut X} {x : X}
    (hf : f.firstLevelPerm x = x) (n : ℕ) :
    (f ^ n).restrictLetter x = (f.restrictLetter x) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', restrictLetter_mul, firstLevelPerm_pow_of_fix hf, ih, pow_succ']

/-- If `f : TreeAut X` fixes `x` at level $1$ and has finite order, then `f.restrictLetter x`
also has finite order. -/
theorem isOfFinOrder_restrictLetter_of_fix {X : Type*} {f : TreeAut X} {x : X}
    (hf : f.firstLevelPerm x = x) (hfin : IsOfFinOrder f) :
    IsOfFinOrder (f.restrictLetter x) := by
  rw [isOfFinOrder_iff_pow_eq_one] at hfin ⊢
  obtain ⟨n, hn_pos, hfn⟩ := hfin
  exact ⟨n, hn_pos, by rw [← restrictLetter_pow_of_fix hf, hfn, one_restrictLetter]⟩

private theorem isOfFinOrder_pow_of_isOfFinOrder {G : Type*} [Group G] {g : G} (k : ℕ)
    (hfin : IsOfFinOrder g) : IsOfFinOrder (g ^ k) := by
  rw [isOfFinOrder_iff_pow_eq_one] at hfin ⊢
  obtain ⟨n, hn_pos, hgn⟩ := hfin
  exact ⟨n, hn_pos, by rw [← pow_mul, mul_comm, pow_mul, hgn, one_pow]⟩

private theorem isOfFinOrder_map_mulEquiv_iff {G H : Type*} [Group G] [Group H]
    (e : G ≃* H) (g : G) : IsOfFinOrder (e g) ↔ IsOfFinOrder g := by
  simp only [isOfFinOrder_iff_pow_eq_one, ← map_pow, map_eq_one_iff e e.injective]

/-- Mutual cyclic-section infinite-order criterion: if powers of $g$ and $h$ return to $x$ and
$y$ only at step $k \ge 2$ with $(g^k)|_x = h$ and $(h^k)|_y = c g c^{-1}$, then $g$ has infinite
order. -/
theorem not_isOfFinOrder_of_mutual_cycle_section {X : Type*} {g h c : TreeAut X}
    {x y : X} {k : ℕ} (hk : 2 ≤ k)
    (hg_ne : ∀ r : ℕ, 1 ≤ r → r < k → (g ^ r).firstLevelPerm x ≠ x)
    (hg_fix : (g ^ k).firstLevelPerm x = x)
    (hg_sec : (g ^ k).restrictLetter x = h)
    (hh_ne : ∀ r : ℕ, 1 ≤ r → r < k → (h ^ r).firstLevelPerm y ≠ y)
    (hh_fix : (h ^ k).firstLevelPerm y = y)
    (hh_sec : (h ^ k).restrictLetter y = c * g * c⁻¹) :
    ¬ IsOfFinOrder g := by
  rw [isOfFinOrder_iff_pow_eq_one]
  rintro ⟨r, hr_pos, hgr⟩
  suffices ∀ n : ℕ, 0 < n → g ^ n ≠ 1 ∧ h ^ n ≠ 1 from (this r hr_pos).1 hgr
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn_pos
    constructor
    · intro hgn
      have hmod : n % k = 0 := by
        by_contra hrem
        have hlt : n % k < k := Nat.mod_lt n (by omega)
        have hdiv : n = n % k + k * (n / k) := (Nat.mod_add_div n k).symm
        have hperm := congrArg (fun f : TreeAut X ↦ f.firstLevelPerm x) hgn
        rw [hdiv, pow_add, pow_mul, firstLevelPerm_mul, Equiv.Perm.mul_apply,
          firstLevelPerm_pow_of_fix hg_fix, firstLevelPerm_one, Equiv.Perm.one_apply] at hperm
        exact hg_ne (n % k) (by omega) hlt hperm
      set q := n / k
      have hq_pos : 0 < q := Nat.div_pos (Nat.le_of_dvd hn_pos (Nat.dvd_of_mod_eq_zero hmod))
        (by omega)
      have hn_eq : n = k * q := (Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hmod)).symm
      have hq_lt : q < n := by nlinarith
      have hhq : h ^ q = 1 := by
        have hsec := congrArg (fun f : TreeAut X ↦ f.restrictLetter x) hgn
        rwa [hn_eq, pow_mul, restrictLetter_pow_of_fix hg_fix, hg_sec, one_restrictLetter] at hsec
      exact (ih q hq_lt hq_pos).2 hhq
    · intro hhn
      have hmod : n % k = 0 := by
        by_contra hrem
        have hlt : n % k < k := Nat.mod_lt n (by omega)
        have hdiv : n = n % k + k * (n / k) := (Nat.mod_add_div n k).symm
        have hperm := congrArg (fun f : TreeAut X ↦ f.firstLevelPerm y) hhn
        rw [hdiv, pow_add, pow_mul, firstLevelPerm_mul, Equiv.Perm.mul_apply,
          firstLevelPerm_pow_of_fix hh_fix, firstLevelPerm_one, Equiv.Perm.one_apply] at hperm
        exact hh_ne (n % k) (by omega) hlt hperm
      set q := n / k
      have hq_pos : 0 < q := Nat.div_pos (Nat.le_of_dvd hn_pos (Nat.dvd_of_mod_eq_zero hmod))
        (by omega)
      have hn_eq : n = k * q := (Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hmod)).symm
      have hq_lt : q < n := by nlinarith
      have hgq : g ^ q = 1 := by
        have hsec := congrArg (fun f : TreeAut X ↦ f.restrictLetter y) hhn
        rw [hn_eq, pow_mul, restrictLetter_pow_of_fix hh_fix, hh_sec, one_restrictLetter,
          ← MulAut.conj_apply, ← map_pow] at hsec
        exact (MulAut.conj c).injective (hsec.trans (map_one _).symm)
      exact (ih q hq_lt hq_pos).1 hgq

private theorem fin_ne_of_val_ne {d : ℕ} {a b : Fin d} (h : a.1 ≠ b.1) : a ≠ b :=
  fun hab ↦ h (congrArg Fin.val hab)

/-- Evaluates `cycSucc` on `⟨k, _⟩` when `k + 1 < d`. -/
theorem cycSucc_of_succ_lt {d k : ℕ} (hk : k + 1 < d) :
    cycSucc (⟨k, by omega⟩ : Fin d) = ⟨k + 1, hk⟩ := by
  ext; simp [Nat.mod_eq_of_lt hk]

/-- Evaluates `cycSucc` on the last element `⟨d - 1, _⟩` of `Fin d` to `⟨0, _⟩`. -/
theorem cycSucc_pred_self {d : ℕ} (hd : 1 ≤ d) :
    cycSucc (⟨d - 1, by omega⟩ : Fin d) = ⟨0, by omega⟩ := by
  ext; simp [show d - 1 + 1 = d by omega]

/-- Evaluates `cycPred` on `⟨0, _⟩` to `⟨d - 1, _⟩`. -/
theorem cycPred_zero {d : ℕ} (hd : 1 ≤ d) :
    cycPred (⟨0, by omega⟩ : Fin d) = ⟨d - 1, by omega⟩ := by
  apply cycSucc_injective
  rw [cycSucc_cycPred, cycSucc_pred_self hd]

/-- Evaluates `cycPred` on `⟨k, _⟩` when `1 ≤ k`. -/
theorem cycPred_of_pos {d k : ℕ} (hk1 : 1 ≤ k) (hkd : k < d) :
    cycPred (⟨k, hkd⟩ : Fin d) = ⟨k - 1, by omega⟩ := by
  apply cycSucc_injective
  rw [cycSucc_cycPred, cycSucc_of_succ_lt (by omega)]
  ext; simp; omega

/-- Iterating the cyclic alphabet shift $k$ times transforms `sahaPosEval w` letterwise. -/
theorem treeAutPermCongr_cycShiftEquiv_pow_sahaPosEval (d k : ℕ) (w : List (Fin d)) :
    ((treeAutPermCongr (cycShiftEquiv d)) ^ k) (sahaPosEval w) =
      sahaPosEval (w.map (cycShiftEquiv d ^ k)) := by
  induction w with
  | nil => simp
  | cons i w ih =>
    rw [sahaPosEval_cons, map_mul, treeAutPermCongr_cycShiftEquiv_pow_sahaGen, ih, List.map_cons,
      sahaPosEval_cons]

/-- Shifting `(List.finRange d).take m` by `cycShiftEquiv d ^ k` yields
`((List.finRange d).take (m + k)).drop k`. -/
theorem map_cycShiftEquiv_pow_take_finRange {d m k : ℕ} (hmk : m + k ≤ d) :
    ((List.finRange d).take m).map (cycShiftEquiv d ^ k) =
      ((List.finRange d).take (m + k)).drop k := by
  apply List.ext_getElem
  · simp; omega
  · intro j hj1 hj2
    simp only [List.length_map, List.length_take, List.length_finRange] at hj1
    have hjm : j < m := by omega
    simp only [List.getElem_map, List.getElem_take, List.getElem_drop, List.getElem_finRange]
    ext
    simp only [val_cycShiftEquiv_pow, Fin.val_cast]
    rw [Nat.mod_eq_of_lt (by omega), Nat.add_comm k j]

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

/-- Ascending prefix word `[0, 1, ..., m - 1]` of length $\min(m, d)$ in `Fin d`. -/
def sahaPrefixWord (d m : ℕ) : List (Fin d) :=
  (List.finRange d).take m

/-- Definitional unfolding of `sahaPrefixWord`. -/
theorem sahaPrefixWord_def (d m : ℕ) : sahaPrefixWord d m = (List.finRange d).take m := rfl

/-- Left-action prefix product $a_0 a_1 \cdots a_{m-1}$ in `TreeAut (Fin d)`. -/
def sahaPrefixProd (d m : ℕ) : TreeAut (Fin d) :=
  sahaPosEval (sahaPrefixWord d m)

/-- Definitional unfolding of `sahaPrefixProd`. -/
theorem sahaPrefixProd_def (d m : ℕ) : sahaPrefixProd d m = sahaPosEval (sahaPrefixWord d m) := rfl

/-- Paper-order prefix product $a_{m-1} \cdots a_1 a_0$ in `TreeAut (Fin d)`, applying $a_0$ first,
then $a_1$, up to $a_{m-1}$. -/
def sahaPrefixRevProd (d m : ℕ) : TreeAut (Fin d) :=
  sahaPosEval (sahaPrefixWord d m).reverse

/-- Definitional unfolding of `sahaPrefixRevProd`. -/
theorem sahaPrefixRevProd_def (d m : ℕ) :
    sahaPrefixRevProd d m = sahaPosEval (sahaPrefixWord d m).reverse := rfl

@[simp, grind =]
theorem sahaPrefixWord_zero (d : ℕ) : sahaPrefixWord d 0 = [] := rfl

@[simp, grind =]
theorem sahaPrefixProd_zero (d : ℕ) : sahaPrefixProd d 0 = 1 := rfl

@[simp, grind =]
theorem sahaPrefixRevProd_zero (d : ℕ) : sahaPrefixRevProd d 0 = 1 := rfl

/-- Left-action full cyclic product $a_0 a_1 \cdots a_{d-1}$ in `TreeAut (Fin d)`. -/
def sahaCyclicProd (d : ℕ) : TreeAut (Fin d) :=
  sahaPosEval (List.finRange d)

/-- Definitional unfolding of `sahaCyclicProd`. -/
theorem sahaCyclicProd_def (d : ℕ) : sahaCyclicProd d = sahaPosEval (List.finRange d) := rfl

/-- Paper-order full cyclic product $a_{d-1} \cdots a_1 a_0$ in `TreeAut (Fin d)`, applying $a_0$
first, then $a_1$, up to $a_{d-1}$. -/
def sahaCyclicRevProd (d : ℕ) : TreeAut (Fin d) :=
  sahaPosEval (List.finRange d).reverse

/-- Definitional unfolding of `sahaCyclicRevProd`. -/
theorem sahaCyclicRevProd_def (d : ℕ) :
    sahaCyclicRevProd d = sahaPosEval (List.finRange d).reverse := rfl

/-- Palindromic-tail word `[0, 1, ..., m - 1, m - 2, ..., 1]` over `Fin d`. -/
def sahaPalindromicWord (d m : ℕ) : List (Fin d) :=
  (List.finRange d).take m ++ (((List.finRange d).take (m - 1)).drop 1).reverse

/-- Definitional unfolding of `sahaPalindromicWord`. -/
theorem sahaPalindromicWord_def (d m : ℕ) :
    sahaPalindromicWord d m =
      (List.finRange d).take m ++ (((List.finRange d).take (m - 1)).drop 1).reverse := rfl

/-- Left-action palindromic product $a_0 a_1 \cdots a_{m-1} a_{m-2} \cdots a_1$ in
`TreeAut (Fin d)`. -/
def sahaPalindromicProd (d m : ℕ) : TreeAut (Fin d) :=
  sahaPosEval (sahaPalindromicWord d m)

/-- Definitional unfolding of `sahaPalindromicProd`. -/
theorem sahaPalindromicProd_def (d m : ℕ) :
    sahaPalindromicProd d m = sahaPosEval (sahaPalindromicWord d m) := rfl

/-- Paper-order palindromic product $a_1 \cdots a_{m-2} a_{m-1} a_{m-2} \cdots a_1 a_0$ in
`TreeAut (Fin d)`. -/
def sahaPalindromicRevProd (d m : ℕ) : TreeAut (Fin d) :=
  sahaPosEval (sahaPalindromicWord d m).reverse

/-- Definitional unfolding of `sahaPalindromicRevProd`. -/
theorem sahaPalindromicRevProd_def (d m : ℕ) :
    sahaPalindromicRevProd d m = sahaPosEval (sahaPalindromicWord d m).reverse := rfl

/-- `sahaCyclicProd d` belongs to `sahaGroup d`. -/
theorem sahaCyclicProd_mem_sahaGroup (d : ℕ) : sahaCyclicProd d ∈ sahaGroup d :=
  sahaPosEval_mem_sahaGroup _

/-- `sahaCyclicRevProd d` belongs to `sahaGroup d`. -/
theorem sahaCyclicRevProd_mem_sahaGroup (d : ℕ) : sahaCyclicRevProd d ∈ sahaGroup d :=
  sahaPosEval_mem_sahaGroup _

/-- Recursive step for `sahaPrefixWord d (k + 1)`. -/
theorem sahaPrefixWord_succ {d k : ℕ} (hk : k < d) :
    sahaPrefixWord d (k + 1) = sahaPrefixWord d k ++ [⟨k, hk⟩] := by
  have hlen : k < (List.finRange d).length := by simp [hk]
  rw [sahaPrefixWord, sahaPrefixWord, List.take_succ_eq_append_getElem hlen, List.getElem_finRange]
  rfl

/-- Recursive step for `sahaPrefixProd d (k + 1)`. -/
theorem sahaPrefixProd_succ {d k : ℕ} (hk : k < d) :
    sahaPrefixProd d (k + 1) = sahaPrefixProd d k * sahaGen d ⟨k, hk⟩ := by
  rw [sahaPrefixProd, sahaPrefixWord_succ hk, sahaPosEval_append, sahaPosEval_singleton,
    ← sahaPrefixProd]

/-- Recursive step for `sahaPrefixRevProd d (k + 1)`. -/
theorem sahaPrefixRevProd_succ {d k : ℕ} (hk : k < d) :
    sahaPrefixRevProd d (k + 1) = sahaGen d ⟨k, hk⟩ * sahaPrefixRevProd d k := by
  rw [sahaPrefixRevProd, sahaPrefixWord_succ hk, List.reverse_append, List.reverse_singleton,
    List.singleton_append, sahaPosEval_cons, ← sahaPrefixRevProd]

/-- Factors `sahaCyclicProd d` into `sahaPrefixProd d (d - 1)` and `sahaGen d ⟨d - 1, _⟩`. -/
theorem sahaCyclicProd_eq_step {d : ℕ} (hd : 1 ≤ d) :
    sahaCyclicProd d = sahaPrefixProd d (d - 1) * sahaGen d ⟨d - 1, by omega⟩ := by
  rw [← sahaPrefixProd_succ (k := d - 1) (by omega), show d - 1 + 1 = d by omega,
    sahaPrefixProd_def, sahaPrefixWord_def, List.take_of_length_le (by simp), sahaCyclicProd_def]

/-- Factors `sahaCyclicRevProd d` into `sahaGen d ⟨d - 1, _⟩` and
`sahaPrefixRevProd d (d - 1)`. -/
theorem sahaCyclicRevProd_eq_step {d : ℕ} (hd : 1 ≤ d) :
    sahaCyclicRevProd d = sahaGen d ⟨d - 1, by omega⟩ * sahaPrefixRevProd d (d - 1) := by
  rw [← sahaPrefixRevProd_succ (k := d - 1) (by omega), show d - 1 + 1 = d by omega,
    sahaPrefixRevProd_def, sahaPrefixWord_def, List.take_of_length_le (by simp),
    sahaCyclicRevProd_def]

/-- Wreath decomposition (first-level permutation and sections) of `sahaPrefixRevProd d m`. -/
theorem wreath_sahaPrefixRevProd {d m : ℕ} (hm1 : 1 ≤ m) (hmd : m < d) :
    (sahaPrefixRevProd d m).firstLevelPerm ⟨0, by omega⟩ = ⟨m, hmd⟩ ∧
      (sahaPrefixRevProd d m).restrictLetter ⟨0, by omega⟩ = sahaPrefixRevProd d m ∧
      (∀ x : Fin d, 1 ≤ x.1 → x.1 ≤ m →
        (sahaPrefixRevProd d m).firstLevelPerm x = cycPred x ∧
          (sahaPrefixRevProd d m).restrictLetter x = sahaGen d x) ∧
      (∀ x : Fin d, m < x.1 →
        (sahaPrefixRevProd d m).firstLevelPerm x = x ∧
          (sahaPrefixRevProd d m).restrictLetter x = 1) := by
  induction m with
  | zero => omega
  | succ k ih =>
    have hcs : cycSucc (⟨k, by omega⟩ : Fin d) = ⟨k + 1, hmd⟩ := cycSucc_of_succ_lt hmd
    rcases Nat.eq_zero_or_pos k with rfl | hk_pos
    · have h01 : sahaPrefixRevProd d 1 = sahaGen d ⟨0, by omega⟩ := by
        rw [sahaPrefixRevProd_succ (by omega)]; simp [sahaPrefixRevProd, sahaPrefixWord]
      rw [h01]
      refine ⟨by rw [firstLevelPerm_sahaGen, hcs, Equiv.swap_apply_left],
        restrictLetter_sahaGen_self d _, fun x hx1 hxk ↦ ?_, fun x hxk ↦ ?_⟩
      · have hx_eq : x = ⟨1, hmd⟩ := Fin.ext (by dsimp; omega)
        subst hx_eq
        rw [firstLevelPerm_sahaGen, hcs, Equiv.swap_apply_right, ← hcs,
          restrictLetter_sahaGen_cycSucc, cycPred_cycSucc]
        exact ⟨rfl, rfl⟩
      · have hx0 : x ≠ ⟨0, by omega⟩ := fin_ne_of_val_ne (by dsimp; omega)
        have hx1 : x ≠ cycSucc ⟨0, by omega⟩ := by
          rw [hcs]; exact fin_ne_of_val_ne (by dsimp; omega)
        rw [firstLevelPerm_sahaGen, Equiv.swap_apply_of_ne_of_ne hx0 hx1,
          restrictLetter_sahaGen_of_ne hx0 hx1]
        exact ⟨rfl, rfl⟩
    · obtain ⟨ih0p, ih0s, ih_mid, ih_hi⟩ := ih hk_pos (by omega)
      rw [sahaPrefixRevProd_succ (by omega)]
      refine ⟨by rw [firstLevelPerm_mul, Equiv.Perm.mul_apply, ih0p, firstLevelPerm_sahaGen, hcs,
          Equiv.swap_apply_left],
        by rw [restrictLetter_mul, ih0p, ih0s, restrictLetter_sahaGen_self],
        fun x hx1 hxk ↦ ?_, fun x hxk ↦ ?_⟩
      · rcases Nat.lt_or_eq_of_le hxk with hxlt | hxeq
        · obtain ⟨hp, hs⟩ := ih_mid x hx1 (by omega)
          have hpx : (cycPred x).1 = x.1 - 1 := by
            have := congrArg Fin.val (cycPred_of_pos hx1 x.2)
            simpa using this
          have hne1 : cycPred x ≠ ⟨k, by omega⟩ := fin_ne_of_val_ne (by rw [hpx]; dsimp; omega)
          have hne2 : cycPred x ≠ cycSucc ⟨k, by omega⟩ := by
            rw [hcs]; exact fin_ne_of_val_ne (by rw [hpx]; dsimp; omega)
          rw [firstLevelPerm_mul, Equiv.Perm.mul_apply, restrictLetter_mul, hp, hs,
            firstLevelPerm_sahaGen, Equiv.swap_apply_of_ne_of_ne hne1 hne2,
            restrictLetter_sahaGen_of_ne hne1 hne2, one_mul]
          exact ⟨rfl, rfl⟩
        · have hx_eq : x = ⟨k + 1, hmd⟩ := Fin.ext hxeq
          subst hx_eq
          obtain ⟨hp, hs⟩ := ih_hi ⟨k + 1, hmd⟩ (by simp)
          rw [firstLevelPerm_mul, Equiv.Perm.mul_apply, restrictLetter_mul, hp, hs, mul_one,
            firstLevelPerm_sahaGen, hcs, Equiv.swap_apply_right, ← hcs,
            restrictLetter_sahaGen_cycSucc, cycPred_cycSucc]
          exact ⟨rfl, rfl⟩
      · obtain ⟨hp, hs⟩ := ih_hi x (by omega)
        have hne1 : x ≠ ⟨k, by omega⟩ := fin_ne_of_val_ne (by dsimp; omega)
        have hne2 : x ≠ cycSucc ⟨k, by omega⟩ := by
          rw [hcs]; exact fin_ne_of_val_ne (by dsimp; omega)
        rw [firstLevelPerm_mul, Equiv.Perm.mul_apply, restrictLetter_mul, hp, hs, mul_one,
          firstLevelPerm_sahaGen, Equiv.swap_apply_of_ne_of_ne hne1 hne2,
          restrictLetter_sahaGen_of_ne hne1 hne2]
        exact ⟨rfl, rfl⟩

/-- Wreath decomposition (first-level permutation and sections) of `sahaPrefixProd d m`. -/
theorem wreath_sahaPrefixProd {d m : ℕ} (hm1 : 1 ≤ m) (hmd : m < d) :
    (∀ x : Fin d, x.1 < m →
      (sahaPrefixProd d m).firstLevelPerm x = cycSucc x ∧
        (sahaPrefixProd d m).restrictLetter x = sahaGen d x) ∧
    (sahaPrefixProd d m).firstLevelPerm ⟨m, hmd⟩ = ⟨0, by omega⟩ ∧
    (sahaPrefixProd d m).restrictLetter ⟨m, hmd⟩ =
      sahaPosEval (((List.finRange d).take (m + 1)).drop 1) ∧
    (∀ x : Fin d, m < x.1 →
      (sahaPrefixProd d m).firstLevelPerm x = x ∧
        (sahaPrefixProd d m).restrictLetter x = 1) := by
  induction m with
  | zero => omega
  | succ k ih =>
    have hcs : cycSucc (⟨k, by omega⟩ : Fin d) = ⟨k + 1, hmd⟩ := cycSucc_of_succ_lt hmd
    rcases Nat.eq_zero_or_pos k with rfl | hk_pos
    · have h01 : sahaPrefixProd d 1 = sahaGen d ⟨0, by omega⟩ := by
        rw [sahaPrefixProd_succ (by omega)]; simp [sahaPrefixProd, sahaPrefixWord]
      rw [h01]
      refine ⟨fun x hx ↦ ?_, by rw [firstLevelPerm_sahaGen, hcs, Equiv.swap_apply_right], ?_,
        fun x hxk ↦ ?_⟩
      · have hx0 : x = ⟨0, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [hx0, firstLevelPerm_sahaGen, Equiv.swap_apply_left, restrictLetter_sahaGen_self]
        exact ⟨rfl, rfl⟩
      · rw [← hcs, restrictLetter_sahaGen_cycSucc, hcs,
          drop_take_cons_finRange (by omega) (by omega),
          show ((List.finRange d).take 2).drop 2 = [] by simp, sahaPosEval_singleton]
      · have hx0 : x ≠ ⟨0, by omega⟩ := fin_ne_of_val_ne (by dsimp; omega)
        have hx1 : x ≠ cycSucc ⟨0, by omega⟩ := by
          rw [hcs]; exact fin_ne_of_val_ne (by dsimp; omega)
        rw [firstLevelPerm_sahaGen, Equiv.swap_apply_of_ne_of_ne hx0 hx1,
          restrictLetter_sahaGen_of_ne hx0 hx1]
        exact ⟨rfl, rfl⟩
    · obtain ⟨ih_lo, ih_mp, ih_ms, ih_hi⟩ := ih hk_pos (by omega)
      rw [sahaPrefixProd_succ (by omega)]
      refine ⟨fun x hx ↦ ?_,
        by rw [firstLevelPerm_mul, Equiv.Perm.mul_apply, firstLevelPerm_sahaGen, hcs,
          Equiv.swap_apply_right, ih_mp],
        ?_, fun x hxk ↦ ?_⟩
      · rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hx) with hxlt | hxeq
        · obtain ⟨hp, hs⟩ := ih_lo x hxlt
          have hne1 : x ≠ ⟨k, by omega⟩ := fin_ne_of_val_ne (by dsimp; omega)
          have hne2 : x ≠ cycSucc ⟨k, by omega⟩ := by
            rw [hcs]; exact fin_ne_of_val_ne (by dsimp; omega)
          rw [firstLevelPerm_mul, Equiv.Perm.mul_apply, restrictLetter_mul, firstLevelPerm_sahaGen,
            Equiv.swap_apply_of_ne_of_ne hne1 hne2, restrictLetter_sahaGen_of_ne hne1 hne2,
            mul_one, hp, hs]
          exact ⟨rfl, rfl⟩
        · have hx' : x = ⟨k, by omega⟩ := Fin.ext hxeq
          obtain ⟨hp, hs⟩ := ih_hi ⟨k + 1, hmd⟩ (by simp)
          rw [hx', firstLevelPerm_mul, Equiv.Perm.mul_apply, restrictLetter_mul,
            firstLevelPerm_sahaGen, hcs, Equiv.swap_apply_left, restrictLetter_sahaGen_self, hp,
            hs, one_mul]
          exact ⟨rfl, rfl⟩
      · rw [restrictLetter_mul, firstLevelPerm_sahaGen, hcs, Equiv.swap_apply_right, ← hcs,
          restrictLetter_sahaGen_cycSucc, hcs, ih_ms, ← sahaPosEval_singleton,
          ← sahaPosEval_append]
        congr 1
        have htake := sahaPrefixWord_succ (d := d) (k := k + 1) hmd
        simp only [sahaPrefixWord] at htake
        rw [htake, List.drop_append_of_le_length (by simp; omega)]
      · obtain ⟨hp, hs⟩ := ih_hi x (by omega)
        have hne1 : x ≠ ⟨k, by omega⟩ := fin_ne_of_val_ne (by dsimp; omega)
        have hne2 : x ≠ cycSucc ⟨k, by omega⟩ := by
          rw [hcs]; exact fin_ne_of_val_ne (by dsimp; omega)
        rw [firstLevelPerm_mul, Equiv.Perm.mul_apply, restrictLetter_mul, firstLevelPerm_sahaGen,
          Equiv.swap_apply_of_ne_of_ne hne1 hne2, restrictLetter_sahaGen_of_ne hne1 hne2, mul_one,
          hp, hs]
        exact ⟨rfl, rfl⟩

/-- For $d \ge 3$, the full paper-order product `sahaCyclicRevProd d` fixes `0` on the first level.
-/
theorem firstLevelPerm_sahaCyclicRevProd_zero {d : ℕ} (hd : 3 ≤ d) :
    (sahaCyclicRevProd d).firstLevelPerm ⟨0, by omega⟩ = ⟨0, by omega⟩ := by
  obtain ⟨ih0p, _, _, _⟩ := wreath_sahaPrefixRevProd (d := d) (m := d - 1) (by omega) (by omega)
  rw [sahaCyclicRevProd_eq_step (by omega), firstLevelPerm_mul, Equiv.Perm.mul_apply, ih0p,
    firstLevelPerm_sahaGen, cycSucc_pred_self (by omega), Equiv.swap_apply_left]

/-- For $d \ge 3$, `sahaCyclicRevProd d` fixes the singleton vertex `[0]`. -/
theorem sahaCyclicRevProd_apply_zero {d : ℕ} (hd : 3 ≤ d) :
    sahaCyclicRevProd d [⟨0, by omega⟩] = [⟨0, by omega⟩] := by
  rw [apply_singleton, firstLevelPerm_sahaCyclicRevProd_zero hd]

/-- For $d \ge 3$, the section of `sahaCyclicRevProd d` at `0` equals `sahaCyclicRevProd d` itself.
-/
theorem restrictLetter_sahaCyclicRevProd_zero {d : ℕ} (hd : 3 ≤ d) :
    (sahaCyclicRevProd d).restrictLetter ⟨0, by omega⟩ = sahaCyclicRevProd d := by
  obtain ⟨ih0p, ih0s, _, _⟩ := wreath_sahaPrefixRevProd (d := d) (m := d - 1) (by omega) (by omega)
  conv_lhs => rw [sahaCyclicRevProd_eq_step (by omega)]
  rw [restrictLetter_mul, ih0p, ih0s, restrictLetter_sahaGen_self,
    ← sahaCyclicRevProd_eq_step (by omega)]


end InfiniteOrderAndRelatorFree

end Papers.arxiv_2311_06393
