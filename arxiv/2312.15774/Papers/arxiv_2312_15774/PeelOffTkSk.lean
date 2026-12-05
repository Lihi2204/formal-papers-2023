module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yueqi Sheng, Qiang Wu, "Central limit
   theorem of overlap for the mean field Ghatak–Sherrington model", arXiv:2312.15774 (v1),
   https://arxiv.org/abs/2312.15774, DOI: https://doi.org/10.1063/5.0213436. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_15774.PeelOffTkSkDeriv

import Mathlib.Tactic

/-!
# Cavity Induction and Peeling Off `T_k` and `S_k` Factors

This module formalizes Section 4.2 (`\label{thm:peel off T_kS_k}`, `\label{def: g_1}`,
`\label{lem: relation T1S1}`, lines 1538–1755) of Sheng–Wu (`arXiv:2312.15774v1`), proving
`lem_relation_T1S1`, `peel_one_tk_sk_replica`, `thm_peel_off_TkSk`, and `thm_peel_off_TkSk_list`.

## Source correspondence & errata

- Section 4.2 (`lines 1538–1755`) and Appendix A.2 (`lines 2293–2486`).
- In `\label{derivative T_k}` and `\label{derivative S_k}` (`main.tex:1679, 1721`), the LHS
  writes $\nu(\epsilon(1) \prod_{v>1} U_v)$ whereas the proved derivative identity (used at
  `1668, 2358, 2444`) is for $\nu'_0(\epsilon(1) \prod_{v>1} U^-_v)$, and `2376, 2427–2428` omit
  the outer $\beta^2 / 2$ factor. `lem_derivative_Tk` and `lem_derivative_Sk` prove the exact
  `nu0Deriv` identities.
- In `\label{lem: relation T1S1}` (`main.tex:1563, 1570`), the hypotheses read $h(1) > 1$ and
  $h'(1) > 1$; the recursions hold on the full sound domains $x \ge 1, y \ge 0$ and
  $x \ge 0, y \ge 1$.
-/

public section

open Finset Filter MeasureTheory
open scoped BigOperators

namespace Papers.arxiv_2312_15774

open ProbabilityTheory

/-- Multiplicity update replacing the counts of `T_{k₀}` and `S_{k₀}` by `x` and `y`. -/
def tkSkUpdate {n : ℕ} (mRest : BasisIdx n → ℕ) (k₀ : Fin n) (x y : ℕ) : BasisIdx n → ℕ :=
  Function.update (Function.update mRest (.tk k₀) x) (.sk k₀) y

theorem tkSkUpdate_def {n : ℕ} (mRest : BasisIdx n → ℕ) (k₀ : Fin n) (x y : ℕ) :
    tkSkUpdate mRest k₀ x y =
      Function.update (Function.update mRest (.tk k₀) x) (.sk k₀) y := by rfl

@[simp]
theorem tkSkUpdate_tk_self {n : ℕ} (mRest : BasisIdx n → ℕ) (k₀ : Fin n) (x y : ℕ) :
    tkSkUpdate mRest k₀ x y (.tk k₀) = x := by simp [tkSkUpdate]

@[simp]
theorem tkSkUpdate_sk_self {n : ℕ} (mRest : BasisIdx n → ℕ) (k₀ : Fin n) (x y : ℕ) :
    tkSkUpdate mRest k₀ x y (.sk k₀) = y := by simp [tkSkUpdate]

theorem tkSkUpdate_of_ne {n : ℕ} (mRest : BasisIdx n → ℕ) (k₀ : Fin n) (x y : ℕ)
    {idx : BasisIdx n} (h1 : idx ≠ .tk k₀) (h2 : idx ≠ .sk k₀) :
    tkSkUpdate mRest k₀ x y idx = mRest idx := by simp [tkSkUpdate, h1, h2]

/-- Joint moment tracker $g_1(x, y)$ (`\label{def: g_1}`) for exponents $(x, y) \in \mathbb{Z}^2$
of $(T_{k_0}, S_{k_0})$ over residual multiplicity `mRest`, extended by `0` for `x < 0 ∨ y < 0`. -/
noncomputable def tkSkG1 {S n : ℕ} (β D h : ℝ) (mRest : BasisIdx n → ℕ) (k₀ : Fin n)
    (N : ℕ) (xy : ℤ × ℤ) : ℝ :=
  if xy.1 < 0 ∨ xy.2 < 0 then 0
  else nuDisorderReplica (N := N) (S := S) β D h
    (basisProdEval β D h (fixedPointP S β D h) (fixedPointQ S β D h)
      (tkSkUpdate mRest k₀ xy.1.toNat xy.2.toNat))

theorem tkSkG1_def {S n : ℕ} (β D h : ℝ) (mRest : BasisIdx n → ℕ) (k₀ : Fin n)
    (N : ℕ) (xy : ℤ × ℤ) :
    tkSkG1 (S := S) β D h mRest k₀ N xy =
      if xy.1 < 0 ∨ xy.2 < 0 then 0
      else nuDisorderReplica (N := N) (S := S) β D h
        (basisProdEval β D h (fixedPointP S β D h) (fixedPointQ S β D h)
          (tkSkUpdate mRest k₀ xy.1.toNat xy.2.toNat)) := by rfl

@[simp]
theorem tkSkG1_of_neg {S n : ℕ} (β D h : ℝ) (mRest : BasisIdx n → ℕ) (k₀ : Fin n)
    (N : ℕ) {x y : ℤ} (hneg : x < 0 ∨ y < 0) :
    tkSkG1 (S := S) β D h mRest k₀ N (x, y) = 0 := by simp [tkSkG1_def, hneg]

private lemma card_filter_list_get' {α : Type*} [DecidableEq α] (l : List α) (x : α) :
    (Finset.univ.filter (fun v : Fin l.length ↦ l.get v = x)).card = l.count x := by
  induction l with
  | nil => simp
  | cons y ys ih =>
    rw [Finset.card_filter, List.count_cons]
    change (∑ v : Fin (ys.length + 1), if (y :: ys).get v = x then 1 else 0) = _
    rw [Fin.sum_univ_succ]
    have htail : (∑ i : Fin ys.length, if (y :: ys).get i.succ = x then 1 else 0) =
        (Finset.univ.filter (fun v : Fin ys.length ↦ ys.get v = x)).card := by
      rw [Finset.card_filter]; rfl
    rw [htail, ih]; change (if y = x then 1 else 0) + ys.count x = _
    by_cases hyx : y = x <;> simp [hyx, add_comm]

private lemma card_filter_erase {α β : Type*} [DecidableEq α] [DecidableEq β]
    (t : Finset α) (f : α → β) {w : α} (hw : w ∈ t) (idx : β) :
    ((t.erase w).filter fun v ↦ f v = idx).card =
      if idx = f w then (t.filter fun v ↦ f v = idx).card - 1
      else (t.filter fun v ↦ f v = idx).card := by
  by_cases h : idx = f w
  · subst h; simp only [↓reduceIte]
    rw [show (t.erase w).filter (fun v ↦ f v = f w) = (t.filter fun v ↦ f v = f w).erase w from by
      ext v; simp [and_comm, and_left_comm]]
    exact Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hw, rfl⟩)
  · simp only [h, ↓reduceIte]
    rw [show (t.erase w).filter (fun v ↦ f v = idx) = t.filter (fun v ↦ f v = idx) from by
      ext v; simp only [Finset.mem_filter, Finset.mem_erase]
      exact ⟨fun ⟨⟨_, hv⟩, h2⟩ ↦ ⟨hv, h2⟩, fun ⟨hv, h2⟩ ↦ ⟨⟨fun hvw ↦ h (hvw ▸ h2).symm, hv⟩, h2⟩⟩]

private lemma length_tkSkUpdate {n : ℕ} (mRest : BasisIdx n → ℕ) (k₀ : Fin n)
    (hm_tk : mRest (.tk k₀) = 0) (hm_sk : mRest (.sk k₀) = 0) (a b : ℕ) :
    (basisFactorList (tkSkUpdate mRest k₀ a b)).length = a + b + ∑ idx : BasisIdx n, mRest idx := by
  rw [length_basisFactorList]
  have h1 := Finset.add_sum_erase Finset.univ (tkSkUpdate mRest k₀ a b) (Finset.mem_univ (.tk k₀))
  have h2 := Finset.add_sum_erase Finset.univ mRest (Finset.mem_univ (.tk k₀))
  have hsk_mem : (.sk k₀ : BasisIdx n) ∈ Finset.univ.erase (.tk k₀) :=
    Finset.mem_erase.mpr ⟨by simp, Finset.mem_univ _⟩
  have h3 := Finset.add_sum_erase (Finset.univ.erase (.tk k₀)) (tkSkUpdate mRest k₀ a b) hsk_mem
  have h4 := Finset.add_sum_erase (Finset.univ.erase (.tk k₀)) mRest hsk_mem
  have hrest : (∑ idx ∈ (Finset.univ.erase (.tk k₀)).erase (.sk k₀),
      tkSkUpdate mRest k₀ a b idx) =
      ∑ idx ∈ (Finset.univ.erase (.tk k₀)).erase (.sk k₀), mRest idx :=
    Finset.sum_congr rfl fun idx hidx ↦
      tkSkUpdate_of_ne mRest k₀ a b (Finset.mem_erase.mp (Finset.mem_erase.mp hidx).2).1
        (Finset.mem_erase.mp hidx).1
  rw [tkSkUpdate_tk_self] at h1; rw [tkSkUpdate_sk_self] at h3
  rw [hm_tk, zero_add] at h2; rw [hm_sk, zero_add] at h4; omega

private lemma evalProd_univ_tkSkUpdate {N S n : ℕ} (β D h : ℝ) (m : BasisIdx n → ℕ) :
    evalProd (N := N) (S := S) β D h (basisFactorList m) Finset.univ =
      basisProdEval β D h (fixedPointP S β D h) (fixedPointQ S β D h) m := by
  ext g σ; rw [evalProd_def]
  rw [prod_list_get_eq_prod_count (basisFactorList m)
      (fun idx ↦ basisEvalGen β D h (fixedPointP S β D h) (fixedPointQ S β D h) idx g σ),
    basisProdEval_def]
  exact Finset.prod_congr rfl fun idx _ ↦ by rw [count_basisFactorList]

private lemma evalProd_erase_mul_tkSkUpdate {N S n : ℕ} (β D h : ℝ) (m : BasisIdx n → ℕ)
    {v₀ : Fin (basisFactorList m).length} {idx₀ : BasisIdx n}
    (hv₀_eq : (basisFactorList m).get v₀ = idx₀) (idx₁ : BasisIdx n) :
    (fun g (σ : Fin n → Config N S) ↦
        basisEvalGen β D h (fixedPointP S β D h) (fixedPointQ S β D h) idx₁ g σ *
          evalProd β D h (basisFactorList m) (Finset.univ.erase v₀) g σ) =
      basisProdEval β D h (fixedPointP S β D h) (fixedPointQ S β D h)
        (Function.update (Function.update m idx₀ (m idx₀ - 1)) idx₁
          (Function.update m idx₀ (m idx₀ - 1) idx₁ + 1)) := by
  ext g σ; rw [evalProd_def]
  let p := fixedPointP S β D h; let q := fixedPointQ S β D h; let factors := basisFactorList m
  let m' := Function.update m idx₀ (m idx₀ - 1)
  have hprod : (∏ v ∈ Finset.univ.erase v₀, basisEvalGen β D h p q (factors.get v) g σ) =
      basisProdEval β D h p q m' g σ := by
    rw [prod_fiber_eq _ _ (fun idx ↦ basisEvalGen β D h p q idx g σ), basisProdEval_def]
    refine Finset.prod_congr rfl fun idx _ ↦ ?_
    rw [card_filter_erase Finset.univ factors.get (Finset.mem_univ v₀) idx, hv₀_eq,
      card_filter_list_get', count_basisFactorList]
    by_cases hidx : idx = idx₀ <;> simp [m', hidx]
  rw [hprod, basisProdEval_def, basisProdEval_def]
  change basisEvalGen β D h p q idx₁ g σ * ∏ idx : BasisIdx n, basisEvalGen β D h p q idx g σ ^
      m' idx =
    ∏ idx : BasisIdx n, basisEvalGen β D h p q idx g σ ^ Function.update m' idx₁ (m' idx₁ + 1) idx
  rw [← Finset.mul_prod_erase Finset.univ (fun idx ↦ basisEvalGen β D h p q idx g σ ^ m' idx)
      (Finset.mem_univ idx₁),
    ← Finset.mul_prod_erase Finset.univ (fun idx ↦
      basisEvalGen β D h p q idx g σ ^ Function.update m' idx₁ (m' idx₁ + 1) idx)
      (Finset.mem_univ idx₁),
    Function.update_self, pow_succ']
  have htail : (∏ x ∈ Finset.univ.erase idx₁, basisEvalGen β D h p q x g σ ^ m' x) =
      ∏ x ∈ Finset.univ.erase idx₁,
        basisEvalGen β D h p q x g σ ^ Function.update m' idx₁ (m' idx₁ + 1) x :=
    Finset.prod_congr rfl fun idx hidx ↦ by rw [Function.update_of_ne (Finset.mem_erase.mp hidx).1]
  rw [htail]; ring

private lemma evalProd_erase_two_tkSkUpdate {N S n : ℕ} (β D h : ℝ) (m : BasisIdx n → ℕ)
    {v₀ u : Fin (basisFactorList m).length} (huv : u ≠ v₀) {idx₀ idx₁ : BasisIdx n}
    (hv₀_eq : (basisFactorList m).get v₀ = idx₀) (hu_eq : (basisFactorList m).get u = idx₁) :
    evalProd (N := N) (S := S) β D h (basisFactorList m) ((Finset.univ.erase v₀).erase u) =
      basisProdEval β D h (fixedPointP S β D h) (fixedPointQ S β D h)
        (Function.update (Function.update m idx₀ (m idx₀ - 1)) idx₁
          (Function.update m idx₀ (m idx₀ - 1) idx₁ - 1)) := by
  ext g σ; rw [evalProd_def]
  let p := fixedPointP S β D h; let q := fixedPointQ S β D h; let factors := basisFactorList m
  rw [prod_fiber_eq _ _ (fun idx ↦ basisEvalGen β D h p q idx g σ), basisProdEval_def]
  refine Finset.prod_congr rfl fun idx _ ↦ ?_
  rw [card_filter_erase (Finset.univ.erase v₀) factors.get (Finset.mem_erase.mpr ⟨huv,
      Finset.mem_univ _⟩) idx,
    card_filter_erase Finset.univ factors.get (Finset.mem_univ v₀) idx,
    hv₀_eq, hu_eq, card_filter_list_get', count_basisFactorList]
  by_cases h1 : idx = idx₁ <;> by_cases h0 : idx = idx₀
  · subst h1 h0; simp [p, q]
  · subst h1; simp [h0, p, q]
  · subst h0; simp [h1, p, q]
  · simp [h1, h0, p, q]

private lemma card_filter_erase_list_get {n : ℕ} (m : BasisIdx n → ℕ)
    {v₀ : Fin (basisFactorList m).length} {idx₀ : BasisIdx n}
    (hv₀_eq : (basisFactorList m).get v₀ = idx₀) (idx₁ : BasisIdx n) :
    ((Finset.univ.erase v₀).filter fun u ↦ (basisFactorList m).get u = idx₁).card =
      if idx₁ = idx₀ then m idx₁ - 1 else m idx₁ := by
  rw [card_filter_erase Finset.univ (basisFactorList m).get (Finset.mem_univ v₀) idx₁,
    hv₀_eq, card_filter_list_get', count_basisFactorList]

private lemma g1_no_tkl {n : ℕ} (mRest : BasisIdx n → ℕ) (k₀ : Fin n)
    (hm_tkl : ∀ pair, mRest (.tkl pair) = 0) (a b : ℕ)
    {v₀ : Fin (basisFactorList (tkSkUpdate mRest k₀ a b)).length} :
    ∀ v ∈ Finset.univ.erase v₀, ∀ pair,
      (basisFactorList (tkSkUpdate mRest k₀ a b)).get v ≠ .tkl pair := fun v _ pair h0 ↦ by
  have hc : 0 < (basisFactorList (tkSkUpdate mRest k₀ a b)).count (.tkl pair) :=
    List.count_pos_iff.mpr (h0 ▸ List.get_mem _ _)
  rw [count_basisFactorList, tkSkUpdate_of_ne _ _ _ _ (by simp) (by simp), hm_tkl pair] at hc
  omega

private lemma g1_card_eq {n : ℕ} (mRest : BasisIdx n → ℕ) (k₀ : Fin n)
    (hm_tk : mRest (.tk k₀) = 0) (hm_sk : mRest (.sk k₀) = 0)
    {x y : ℤ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    ((Finset.univ : Finset (Fin (basisFactorList (tkSkUpdate mRest k₀
        x.toNat y.toNat)).length)).card : ℝ) + 1 =
      (x + y : ℝ) + (∑ idx : BasisIdx n, mRest idx : ℕ) + 1 := by
  rw [Finset.card_univ, Fintype.card_fin, length_tkSkUpdate mRest k₀ hm_tk hm_sk, Nat.cast_add,
    Nat.cast_add, show (x.toNat : ℝ) = (x : ℝ) from by exact_mod_cast Int.toNat_of_nonneg hx,
    show (y.toNat : ℝ) = (y : ℝ) from by exact_mod_cast Int.toNat_of_nonneg hy]

private lemma g1_nu_erase_mul {N S n : ℕ} (β D h : ℝ) (mRest : BasisIdx n → ℕ) (k₀ : Fin n)
    {x y dx dy : ℤ} (hdx : 0 ≤ x + dx) (hdy : 0 ≤ y + dy)
    {v₀ : Fin (basisFactorList (tkSkUpdate mRest k₀ x.toNat y.toNat)).length}
    {idx₀ idx₁ : BasisIdx n}
    (hv₀ : (basisFactorList (tkSkUpdate mRest k₀ x.toNat y.toNat)).get v₀ = idx₀)
    (hupd : Function.update (Function.update (tkSkUpdate mRest k₀ x.toNat y.toNat) idx₀
        (tkSkUpdate mRest k₀ x.toNat y.toNat idx₀ - 1)) idx₁
        (Function.update (tkSkUpdate mRest k₀ x.toNat y.toNat) idx₀
          (tkSkUpdate mRest k₀ x.toNat y.toNat idx₀ - 1) idx₁ + 1) =
      tkSkUpdate mRest k₀ (x + dx).toNat (y + dy).toNat) :
    let m := tkSkUpdate mRest k₀ x.toNat y.toNat
    let factors := basisFactorList m
    nuDisorderReplica (N := N) (S := S) β D h (fun g (σ : Fin n → Config N S) ↦
        basisEvalGen β D h (fixedPointP S β D h) (fixedPointQ S β D h) idx₁ g σ *
          ∏ v ∈ Finset.univ.erase v₀, basisEvalGen β D h (fixedPointP S β D h)
            (fixedPointQ S β D h) (factors.get v) g σ) =
      tkSkG1 (S := S) β D h mRest k₀ N (x + dx, y + dy) := by
  have hneg : ¬(x + dx < 0 ∨ y + dy < 0) := by omega
  simp only [tkSkG1_def, hneg, ↓reduceIte]
  have he := evalProd_erase_mul_tkSkUpdate (N := N) (S := S) β D h
    (tkSkUpdate mRest k₀ x.toNat y.toNat) hv₀ idx₁
  simp_rw [evalProd_def] at he; rw [he, hupd]

private lemma g1_sum_erase_tk {N S n : ℕ} (β D h : ℝ) (mRest : BasisIdx n → ℕ) (k₀ : Fin n)
    {x y : ℤ} (hx : 0 ≤ x)
    {v₀ : Fin (basisFactorList (tkSkUpdate mRest k₀ x.toNat y.toNat)).length}
    {idx₀ : BasisIdx n}
    (hv₀ : (basisFactorList (tkSkUpdate mRest k₀ x.toNat y.toNat)).get v₀ = idx₀)
    (dx dy : ℤ)
    (hx' : ¬(if idx₀ = .tk k₀ then x = 1 else x = 0) → 0 ≤ x + dx ∧ 0 ≤ y + dy)
    (hupd : ¬(if idx₀ = .tk k₀ then x = 1 else x = 0) →
      Function.update (Function.update (tkSkUpdate mRest k₀ x.toNat y.toNat) idx₀
          (tkSkUpdate mRest k₀ x.toNat y.toNat idx₀ - 1)) (.tk k₀)
          (Function.update (tkSkUpdate mRest k₀ x.toNat y.toNat) idx₀
            (tkSkUpdate mRest k₀ x.toNat y.toNat idx₀ - 1) (.tk k₀) - 1) =
        tkSkUpdate mRest k₀ (x + dx).toNat (y + dy).toNat) :
    let m := tkSkUpdate mRest k₀ x.toNat y.toNat
    let factors := basisFactorList m
    (∑ u ∈ (Finset.univ.erase v₀).filter (fun u ↦ factors.get u = .tk k₀),
        nuDisorderReplica (N := N) (S := S) β D h (fun g (σ : Fin n → Config N S) ↦
          ∏ v ∈ (Finset.univ.erase v₀).erase u, basisEvalGen β D h (fixedPointP S β D h)
            (fixedPointQ S β D h) (factors.get v) g σ)) =
      ((if idx₀ = .tk k₀ then x - 1 else x : ℤ) : ℝ) *
        tkSkG1 (S := S) β D h mRest k₀ N (x + dx, y + dy) := by
  let m := tkSkUpdate mRest k₀ x.toNat y.toNat
  by_cases hc0 : if idx₀ = .tk k₀ then x = 1 else x = 0
  · have hcard0 : ((Finset.univ.erase v₀).filter
        (fun u ↦ (basisFactorList m).get u = .tk k₀)).card = 0 := by
      rw [card_filter_erase_list_get m hv₀ (.tk k₀)]
      by_cases h : idx₀ = .tk k₀
      · subst h; simp only [↓reduceIte] at hc0 ⊢; simp [m, hc0]
      · simp only [h, ↓reduceIte] at hc0; simp [m, Ne.symm h, hc0]
    change (∑ u ∈ (Finset.univ.erase v₀).filter (fun u ↦ (basisFactorList m).get u = .tk k₀),
      _) = _
    rw [Finset.card_eq_zero.mp hcard0, Finset.sum_empty]
    by_cases h : idx₀ = .tk k₀
    · simp only [h, ↓reduceIte] at hc0 ⊢; simp [hc0]
    · simp only [h, ↓reduceIte] at hc0 ⊢; simp [hc0]
  · obtain ⟨hxd, hyd⟩ := hx' hc0
    have hneg : ¬(x + dx < 0 ∨ y + dy < 0) := by omega
    simp only [tkSkG1_def, hneg, ↓reduceIte]
    have hterm : ∀ u ∈ (Finset.univ.erase v₀).filter (fun u ↦ (basisFactorList m).get u = .tk k₀),
        nuDisorderReplica (N := N) (S := S) β D h (fun g (σ : Fin n → Config N S) ↦
          ∏ v ∈ (Finset.univ.erase v₀).erase u, basisEvalGen β D h (fixedPointP S β D h)
            (fixedPointQ S β D h) ((basisFactorList m).get v) g σ) =
        nuDisorderReplica (N := N) (S := S) β D h
          (basisProdEval β D h (fixedPointP S β D h) (fixedPointQ S β D h)
            (tkSkUpdate mRest k₀ (x + dx).toNat (y + dy).toNat)) := fun u hu ↦ by
      have hm := Finset.mem_filter.mp hu
      have he := evalProd_erase_two_tkSkUpdate (N := N) (S := S) β D h m
        (Finset.ne_of_mem_erase hm.1) hv₀ hm.2
      have hfun : (fun g (σ : Fin n → Config N S) ↦ ∏ v ∈ (Finset.univ.erase v₀).erase u,
          basisEvalGen β D h (fixedPointP S β D h) (fixedPointQ S β D h)
            ((basisFactorList m).get v) g σ) =
          evalProd β D h (basisFactorList m) ((Finset.univ.erase v₀).erase u) :=
        funext fun _ ↦ funext fun _ ↦ (evalProd_def β D h (basisFactorList m) _ _ _).symm
      rw [hfun, he, hupd hc0]
    change (∑ u ∈ (Finset.univ.erase v₀).filter (fun u ↦ (basisFactorList m).get u = .tk k₀),
      _) = _
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul,
      card_filter_erase_list_get m hv₀ (.tk k₀)]
    by_cases h : idx₀ = .tk k₀
    · have hne1 : x ≠ 1 := by simpa [h] using hc0
      have hx_ge : 1 ≤ x := by
        by_contra hlt
        have hxn : x = 0 := by omega
        have hpos : 0 < m idx₀ := by
          rw [← count_basisFactorList m idx₀]; exact List.count_pos_iff.mpr (hv₀ ▸ List.get_mem _ _)
        simp [m, h, hxn] at hpos
      simp only [h, ↓reduceIte]
      have htk : m (.tk k₀) = x.toNat := tkSkUpdate_tk_self mRest k₀ x.toNat y.toNat
      rw [htk]
      have hxz : ((x.toNat - 1 : ℕ) : ℤ) = x - 1 := by omega
      rw [show ((x.toNat - 1 : ℕ) : ℝ) = ((x - 1 : ℤ) : ℝ) from by exact_mod_cast hxz]
    · simp only [h, Ne.symm h, ↓reduceIte]
      have htk : m (.tk k₀) = x.toNat := tkSkUpdate_tk_self mRest k₀ x.toNat y.toNat
      rw [htk, show (x.toNat : ℝ) = (x : ℝ) from by exact_mod_cast Int.toNat_of_nonneg hx]

private lemma nuDisorderReplica_evalProd_eq_tkSkG1 {N S n : ℕ} (β D h : ℝ)
    (mRest : BasisIdx n → ℕ) (k₀ : Fin n) {x y : ℤ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    let m := tkSkUpdate mRest k₀ x.toNat y.toNat
    let factors := basisFactorList m
    nuDisorderReplica (N := N) (S := S) β D h (fun g (σ : Fin n → Config N S) ↦
        ∏ v ∈ Finset.univ, basisEvalGen β D h (fixedPointP S β D h) (fixedPointQ S β D h)
          (factors.get v) g σ) = tkSkG1 (S := S) β D h mRest k₀ N (x, y) := by
  simp only [tkSkG1_def, show ¬(x < 0 ∨ y < 0) from by omega, ↓reduceIte]
  exact congrArg (nuDisorderReplica (N := N) (S := S) β D h)
    ((funext fun _ ↦ funext fun _ ↦ (evalProd_def β D h _ Finset.univ _ _).symm).trans
      (evalProd_univ_tkSkUpdate β D h (tkSkUpdate mRest k₀ x.toNat y.toNat)))

private lemma nu0_sum_erase_fold {N S n : ℕ} (hN : 1 ≤ N) (β D h : ℝ)
    (factors : List (BasisIdx n)) (v₀ : Fin factors.length) :
    (∑ x_1 ∈ Finset.univ.erase v₀,
      nu0 (N := N) (S := S) hN β D h (fun σ : Fin (n + 2 * factors.length) → Config N S ↦
          basisLastSpinFactor hN (fixedPointP S β D h) (fixedPointQ S β D h)
              (Fin.castAddEmb (2 * factors.length)) (factors.get v₀)
              ⟨n + 2 * v₀.1, by omega⟩ ⟨n + 2 * v₀.1 + 1, by omega⟩ σ *
            basisLastSpinFactor hN (fixedPointP S β D h) (fixedPointQ S β D h)
              (Fin.castAddEmb (2 * factors.length)) (factors.get x_1)
              ⟨n + 2 * x_1.1, by omega⟩ ⟨n + 2 * x_1.1 + 1, by omega⟩ σ) *
        nuDisorderReplica (N := N) (S := S) β D h (fun g (σ : Fin n → Config N S) ↦
          ∏ v ∈ (Finset.univ.erase v₀).erase x_1, basisEvalGen β D h
            (fixedPointP S β D h) (fixedPointQ S β D h) (factors.get v) g σ)) =
      ∑ u ∈ Finset.univ.erase v₀,
        nu0 (N := N) (S := S) hN β D h (fun σ : Fin (n + 2 * factors.length) → Config N S ↦
            basisLastSpinFactor hN (fixedPointP S β D h) (fixedPointQ S β D h)
                (freshEmb n factors.length) (factors.get v₀)
                (freshR1 n factors.length v₀) (freshR2 n factors.length v₀) σ *
              basisLastSpinFactor hN (fixedPointP S β D h) (fixedPointQ S β D h)
                (freshEmb n factors.length) (factors.get u)
                (freshR1 n factors.length u) (freshR2 n factors.length u) σ) *
          nuDisorderReplica (N := N) (S := S) β D h (fun g (σ : Fin n → Config N S) ↦
            ∏ v ∈ (Finset.univ.erase v₀).erase u, basisEvalGen β D h
              (fixedPointP S β D h) (fixedPointQ S β D h) (factors.get v) g σ) := rfl

private lemma nu0Deriv_fresh_fold {N S n : ℕ} (hN : 1 ≤ N) (β D h : ℝ)
    (factors : List (BasisIdx n)) (v₀ : Fin factors.length) :
    nu0Deriv hN β D h (fun σ : Fin (n + 2 * factors.length) → Config N S ↦
        basisLastSpinFactor hN (fixedPointP S β D h) (fixedPointQ S β D h)
            (Fin.castAddEmb (2 * factors.length)) (factors.get v₀)
            ⟨n + 2 * v₀.1, by omega⟩ ⟨n + 2 * v₀.1 + 1, by omega⟩ σ *
          ∏ x_1 ∈ Finset.univ.erase v₀,
            basisOverlapFactorMinus hN (fixedPointP S β D h) (fixedPointQ S β D h)
              (Fin.castAddEmb (2 * factors.length)) (factors.get x_1)
              ⟨n + 2 * x_1.1, by omega⟩ ⟨n + 2 * x_1.1 + 1, by omega⟩ σ) =
      nu0Deriv hN β D h (fun σ : Fin (n + 2 * factors.length) → Config N S ↦
        basisLastSpinFactor hN (fixedPointP S β D h) (fixedPointQ S β D h)
            (freshEmb n factors.length) (factors.get v₀)
            (freshR1 n factors.length v₀) (freshR2 n factors.length v₀) σ *
          ∏ v ∈ Finset.univ.erase v₀,
            basisOverlapFactorMinus hN (fixedPointP S β D h) (fixedPointQ S β D h)
              (freshEmb n factors.length) (factors.get v)
              (freshR1 n factors.length v) (freshR2 n factors.length v) σ) := rfl

/-- Multiplicity-indexed form of `lem_derivative_Tk` in terms of `tkSkG1` (`\label{def: g_1}`). -/
theorem lem_derivative_Tk_g1 {S n : ℕ} {β : ℝ} (D h : ℝ)
    (hβ0 : 0 ≤ β) (hβ : β < betaTilde S)
    (mRest : BasisIdx n → ℕ) (k₀ : Fin n)
    (hm_tkl : ∀ pair, mRest (.tkl pair) = 0)
    (hm_tk : mRest (.tk k₀) = 0) (hm_sk : mRest (.sk k₀) = 0)
    {x y : ℤ} (hx : 1 ≤ x) (hy : 0 ≤ y)
    {v₀ : Fin (basisFactorList (tkSkUpdate mRest k₀ x.toNat y.toNat)).length}
    (hv₀_eq : (basisFactorList (tkSkUpdate mRest k₀ x.toNat y.toNat)).get v₀ = .tk k₀) :
    let m := tkSkUpdate mRest k₀ x.toNat y.toNat
    let factors := basisFactorList m
    let p := fixedPointP S β D h; let q := fixedPointQ S β D h
    isOrderNO ((x + y : ℝ) + (∑ idx : BasisIdx n, mRest idx : ℕ) + 1) (fun N ↦
      if hN : 1 ≤ N then
        nu0Deriv hN β D h (fun σ : Fin (n + 2 * factors.length) → Config N S ↦
            basisLastSpinFactor hN p q (freshEmb n factors.length) (factors.get v₀)
                (freshR1 n factors.length v₀) (freshR2 n factors.length v₀) σ *
              ∏ v ∈ Finset.univ.erase v₀,
                basisOverlapFactorMinus hN p q (freshEmb n factors.length) (factors.get v)
                  (freshR1 n factors.length v) (freshR2 n factors.length v) σ) -
          (β ^ 2 * (constF S β D h - 3 * constG S β D h) *
              tkSkG1 (S := S) β D h mRest k₀ N (x, y) +
            (β ^ 2 / 2) * constH S β D h * tkSkG1 (S := S) β D h mRest k₀ N (x - 1, y + 1) +
            β ^ 2 * ((x - 1 : ℤ) : ℝ) * constG S β D h * scaledVarA2 N S β D h *
              tkSkG1 (S := S) β D h mRest k₀ N (x - 2, y))
      else 0) := by
  let m := tkSkUpdate mRest k₀ x.toNat y.toNat; let factors := basisFactorList m
  have hd := lem_derivative_Tk D h hβ0 hβ factors Finset.univ (Finset.mem_univ v₀) hv₀_eq
    (g1_no_tkl mRest k₀ hm_tkl x.toNat y.toNat)
  rw [g1_card_eq mRest k₀ hm_tk hm_sk (by omega) hy] at hd
  refine (isOrderNO_congr fun N hN ↦ ?_).mp hd
  simp only [hN, ↓reduceDIte]
  have h1 := nuDisorderReplica_evalProd_eq_tkSkG1 (N := N) (S := S) β D h mRest k₀
      (x := x) (y := y) (by omega) hy
  have h2 := g1_nu_erase_mul (N := N) (S := S) β D h mRest k₀ (x := x) (y := y)
    (dx := -1) (dy := 1) (by omega) (by omega) (idx₁ := .sk k₀) hv₀_eq (by
      funext idx; rw [show (x + (-1 : ℤ)).toNat = x.toNat - 1 from by omega,
        show (y + 1).toNat = y.toNat + 1 from by omega]
      by_cases hs : idx = .sk k₀; · subst hs; simp
      · by_cases ht : idx = .tk k₀ <;> simp [tkSkUpdate, hs, ht])
  simp only [basisEvalGen_sk, ← sub_eq_add_neg] at h2
  have h3 := g1_sum_erase_tk (N := N) (S := S) β D h mRest k₀ (by omega) hv₀_eq (-2) 0
    (fun hne ↦ by simp only [↓reduceIte] at hne; omega)
    (fun hne ↦ by
      simp only [↓reduceIte] at hne
      funext idx; rw [show (x + (-2 : ℤ)).toNat = x.toNat - 2 from by omega, add_zero]
      by_cases ht : idx = .tk k₀; · subst ht; simp; omega
      · by_cases hs : idx = .sk k₀ <;> simp [tkSkUpdate, ht, hs])
  simp only [↓reduceIte, ← sub_eq_add_neg, add_zero] at h3
  dsimp only [factors, m] at h1 h2 h3 ⊢; rw [h1, h2, h3]; ring

/-- Multiplicity-indexed form of `lem_derivative_Sk` in terms of `tkSkG1` (`\label{def: g_1}`). -/
theorem lem_derivative_Sk_g1 {S n : ℕ} {β : ℝ} (D h : ℝ)
    (hβ0 : 0 ≤ β) (hβ : β < betaTilde S)
    (mRest : BasisIdx n → ℕ) (k₀ : Fin n)
    (hm_tkl : ∀ pair, mRest (.tkl pair) = 0)
    (hm_tk : mRest (.tk k₀) = 0) (hm_sk : mRest (.sk k₀) = 0)
    {x y : ℤ} (hx : 0 ≤ x) (hy : 1 ≤ y)
    {v₀ : Fin (basisFactorList (tkSkUpdate mRest k₀ x.toNat y.toNat)).length}
    (hv₀_eq : (basisFactorList (tkSkUpdate mRest k₀ x.toNat y.toNat)).get v₀ = .sk k₀) :
    let m := tkSkUpdate mRest k₀ x.toNat y.toNat
    let factors := basisFactorList m
    let p := fixedPointP S β D h; let q := fixedPointQ S β D h
    isOrderNO ((x + y : ℝ) + (∑ idx : BasisIdx n, mRest idx : ℕ) + 1) (fun N ↦
      if hN : 1 ≤ N then
        nu0Deriv hN β D h (fun σ : Fin (n + 2 * factors.length) → Config N S ↦
            basisLastSpinFactor hN p q (freshEmb n factors.length) (factors.get v₀)
                (freshR1 n factors.length v₀) (freshR2 n factors.length v₀) σ *
              ∏ v ∈ Finset.univ.erase v₀,
                basisOverlapFactorMinus hN p q (freshEmb n factors.length) (factors.get v)
                  (freshR1 n factors.length v) (freshR2 n factors.length v) σ) -
          ((β ^ 2 / 2) * constD S β D h * tkSkG1 (S := S) β D h mRest k₀ N (x, y) -
            2 * β ^ 2 * constE S β D h * tkSkG1 (S := S) β D h mRest k₀ N (x + 1, y - 1) +
            β ^ 2 * (x : ℝ) * constE S β D h * scaledVarA2 N S β D h *
              tkSkG1 (S := S) β D h mRest k₀ N (x - 1, y - 1))
      else 0) := by
  let m := tkSkUpdate mRest k₀ x.toNat y.toNat; let factors := basisFactorList m
  have hd := lem_derivative_Sk D h hβ0 hβ factors Finset.univ (Finset.mem_univ v₀) hv₀_eq
    (g1_no_tkl mRest k₀ hm_tkl x.toNat y.toNat)
  rw [g1_card_eq mRest k₀ hm_tk hm_sk hx (by omega)] at hd
  refine (isOrderNO_congr fun N hN ↦ ?_).mp hd
  simp only [hN, ↓reduceDIte]
  have h1 := nuDisorderReplica_evalProd_eq_tkSkG1 (N := N) (S := S) β D h mRest k₀
      (x := x) (y := y) hx (by omega)
  have h2 := g1_nu_erase_mul (N := N) (S := S) β D h mRest k₀ (x := x) (y := y)
    (dx := 1) (dy := -1) (by omega) (by omega) (idx₁ := .tk k₀) hv₀_eq (by
      funext idx; rw [show (x + 1).toNat = x.toNat + 1 from by omega,
        show (y + (-1 : ℤ)).toNat = y.toNat - 1 from by omega]
      by_cases hs : idx = .sk k₀; · subst hs; simp
      · by_cases ht : idx = .tk k₀ <;> simp [tkSkUpdate, hs, ht])
  simp only [basisEvalGen_tk, ← sub_eq_add_neg] at h2
  have h3 := g1_sum_erase_tk (N := N) (S := S) β D h mRest k₀ hx hv₀_eq (-1) (-1)
    (fun hne ↦ by simp only [show (BasisIdx.sk k₀ : BasisIdx n) ≠ .tk k₀ from by simp,
      ↓reduceIte] at hne; omega)
    (fun hne ↦ by
      simp only [show (BasisIdx.sk k₀ : BasisIdx n) ≠ .tk k₀ from by simp, ↓reduceIte] at hne
      funext idx; rw [show (x + (-1 : ℤ)).toNat = x.toNat - 1 from by omega,
        show (y + (-1 : ℤ)).toNat = y.toNat - 1 from by omega]
      by_cases hs : idx = .sk k₀; · subst hs; simp
      · by_cases ht : idx = .tk k₀ <;> simp [tkSkUpdate, ht, hs])
  simp only [show (BasisIdx.sk k₀ : BasisIdx n) ≠ .tk k₀ from by simp, ↓reduceIte,
    ← sub_eq_add_neg] at h3
  dsimp only [factors, m] at h1 h2 h3 ⊢; rw [h1, h2, h3]; ring

/-! ### 4. Coupled Recursions for `T_{k₀}, S_{k₀}` (`\label{lem: relation T1S1}`) -/

private lemma g1_sum_erase_filter {N S n : ℕ} (hN : 1 ≤ N) (β D h : ℝ)
    (mRest : BasisIdx n → ℕ) (k₀ : Fin n) {x y : ℤ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    {v₀ : Fin (basisFactorList (tkSkUpdate mRest k₀ x.toNat y.toNat)).length}
    {idx₀ : BasisIdx n}
    (hv₀ : (basisFactorList (tkSkUpdate mRest k₀ x.toNat y.toNat)).get v₀ = idx₀)
    (idx₁ : BasisIdx n) (c : ℝ) (dx dy : ℤ)
    (hmul_eq : ∀ u ≠ v₀, (basisFactorList (tkSkUpdate mRest k₀ x.toNat y.toNat)).get u = idx₁ →
      nu0 (N := N) (S := S) hN β D h (fun σ ↦
        basisLastSpinFactor hN (fixedPointP S β D h) (fixedPointQ S β D h)
            (freshEmb n (basisFactorList (tkSkUpdate mRest k₀ x.toNat y.toNat)).length)
            ((basisFactorList (tkSkUpdate mRest k₀ x.toNat y.toNat)).get v₀)
            (freshR1 n (basisFactorList (tkSkUpdate mRest k₀ x.toNat y.toNat)).length v₀)
            (freshR2 n (basisFactorList (tkSkUpdate mRest k₀ x.toNat y.toNat)).length v₀) σ *
          basisLastSpinFactor hN (fixedPointP S β D h) (fixedPointQ S β D h)
            (freshEmb n (basisFactorList (tkSkUpdate mRest k₀ x.toNat y.toNat)).length)
            ((basisFactorList (tkSkUpdate mRest k₀ x.toNat y.toNat)).get u)
            (freshR1 n (basisFactorList (tkSkUpdate mRest k₀ x.toNat y.toNat)).length u)
            (freshR2 n (basisFactorList (tkSkUpdate mRest k₀ x.toNat y.toNat)).length u) σ) = c)
    (hc0 : ((Finset.univ.erase v₀).filter
        (fun u ↦ (basisFactorList (tkSkUpdate mRest k₀ x.toNat y.toNat)).get u = idx₁)).card = 0 →
      ((if idx₁ = .tk k₀ then if idx₀ = .tk k₀ then x - 1 else x
        else if idx₀ = .sk k₀ then y - 1 else y : ℤ) : ℝ) = 0)
    (hnonneg : ((Finset.univ.erase v₀).filter
        (fun u ↦ (basisFactorList (tkSkUpdate mRest k₀ x.toNat y.toNat)).get u = idx₁)).card ≠ 0 →
      0 ≤ x + dx ∧ 0 ≤ y + dy)
    (hupd : ((Finset.univ.erase v₀).filter
        (fun u ↦ (basisFactorList (tkSkUpdate mRest k₀ x.toNat y.toNat)).get u = idx₁)).card ≠ 0 →
      Function.update (Function.update (tkSkUpdate mRest k₀ x.toNat y.toNat) idx₀
          (tkSkUpdate mRest k₀ x.toNat y.toNat idx₀ - 1)) idx₁
          (Function.update (tkSkUpdate mRest k₀ x.toNat y.toNat) idx₀
            (tkSkUpdate mRest k₀ x.toNat y.toNat idx₀ - 1) idx₁ - 1) =
        tkSkUpdate mRest k₀ (x + dx).toNat (y + dy).toNat)
    (hidx_tk_sk : idx₁ = .tk k₀ ∨ idx₁ = .sk k₀) :
    let m := tkSkUpdate mRest k₀ x.toNat y.toNat; let factors := basisFactorList m
    (∑ u ∈ (Finset.univ.erase v₀).filter (fun u ↦ factors.get u = idx₁),
        nu0 (N := N) (S := S) hN β D h (fun σ ↦
          basisLastSpinFactor hN (fixedPointP S β D h) (fixedPointQ S β D h)
              (freshEmb n factors.length) (factors.get v₀)
              (freshR1 n factors.length v₀) (freshR2 n factors.length v₀) σ *
            basisLastSpinFactor hN (fixedPointP S β D h) (fixedPointQ S β D h)
              (freshEmb n factors.length) (factors.get u)
              (freshR1 n factors.length u) (freshR2 n factors.length u) σ) *
          nuDisorderReplica (N := N) (S := S) β D h (fun g (σ : Fin n → Config N S) ↦
            ∏ v ∈ (Finset.univ.erase v₀).erase u, basisEvalGen β D h
              (fixedPointP S β D h) (fixedPointQ S β D h) (factors.get v) g σ)) =
      ((if idx₁ = .tk k₀ then if idx₀ = .tk k₀ then x - 1 else x
          else if idx₀ = .sk k₀ then y - 1 else y : ℤ) : ℝ) *
        c * tkSkG1 (S := S) β D h mRest k₀ N (x + dx, y + dy) := by
  let m := tkSkUpdate mRest k₀ x.toNat y.toNat; let factors := basisFactorList m
  by_cases hcard0 : ((Finset.univ.erase v₀).filter (fun u ↦ factors.get u = idx₁)).card = 0
  · change (∑ u ∈ (Finset.univ.erase v₀).filter (fun u ↦ factors.get u = idx₁), _) = _
    rw [Finset.card_eq_zero.mp hcard0, Finset.sum_empty, hc0 hcard0, zero_mul, zero_mul]
  · obtain ⟨hxd, hyd⟩ := hnonneg hcard0
    have hneg : ¬(x + dx < 0 ∨ y + dy < 0) := by omega
    have hterm : ∀ u ∈ (Finset.univ.erase v₀).filter (fun u ↦ factors.get u = idx₁),
        nu0 (N := N) (S := S) hN β D h (fun σ ↦
            basisLastSpinFactor hN (fixedPointP S β D h) (fixedPointQ S β D h)
                (freshEmb n factors.length) (factors.get v₀)
                (freshR1 n factors.length v₀) (freshR2 n factors.length v₀) σ *
              basisLastSpinFactor hN (fixedPointP S β D h) (fixedPointQ S β D h)
                (freshEmb n factors.length) (factors.get u)
                (freshR1 n factors.length u) (freshR2 n factors.length u) σ) *
          nuDisorderReplica (N := N) (S := S) β D h (fun g (σ : Fin n → Config N S) ↦
            ∏ v ∈ (Finset.univ.erase v₀).erase u, basisEvalGen β D h
              (fixedPointP S β D h) (fixedPointQ S β D h) (factors.get v) g σ) =
        c * tkSkG1 (S := S) β D h mRest k₀ N (x + dx, y + dy) := fun u hu ↦ by
      have hm := Finset.mem_filter.mp hu
      have he := evalProd_erase_two_tkSkUpdate (N := N) (S := S) β D h m
        (Finset.ne_of_mem_erase hm.1) hv₀ hm.2
      have hfun : (fun g (σ : Fin n → Config N S) ↦ ∏ v ∈ (Finset.univ.erase v₀).erase u,
          basisEvalGen β D h (fixedPointP S β D h) (fixedPointQ S β D h)
            (factors.get v) g σ) =
          evalProd β D h (basisFactorList m) ((Finset.univ.erase v₀).erase u) :=
        funext fun _ ↦ funext fun _ ↦ (evalProd_def β D h (basisFactorList m) _ _ _).symm
      rw [hmul_eq u (Finset.ne_of_mem_erase hm.1) hm.2, tkSkG1_def, ite_eq_right hneg, hfun]
      exact congrArg (c * ·) (congrArg (nuDisorderReplica (N := N) (S := S) β D h)
        (he.trans (by rw [hupd hcard0])))
    change (∑ u ∈ (Finset.univ.erase v₀).filter (fun u ↦ factors.get u = idx₁), _) = _
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul,
      card_filter_erase_list_get m hv₀ idx₁]
    rcases hidx_tk_sk with rfl | rfl
    · simp only [↓reduceIte, m, tkSkUpdate_tk_self]
      by_cases h0 : idx₀ = .tk k₀
      · simp only [h0.symm, ↓reduceIte]
        have hx1 : 1 ≤ x := by
          by_contra hlt
          have hxn : x.toNat = 0 := by omega
          apply hcard0; rw [card_filter_erase_list_get m hv₀ (.tk k₀)]
          simp [h0, m, hxn]
        have hxz : ((x.toNat - 1 : ℕ) : ℤ) = x - 1 := by omega
        rw [show ((x.toNat - 1 : ℕ) : ℝ) = ((x - 1 : ℤ) : ℝ) from by exact_mod_cast hxz,
          mul_assoc]
      · simp only [Ne.symm h0, h0, ↓reduceIte,
          show (x.toNat : ℝ) = (x : ℝ) from by exact_mod_cast Int.toNat_of_nonneg hx, mul_assoc]
    · simp only [show (BasisIdx.sk k₀ : BasisIdx n) ≠ .tk k₀ from by simp, ↓reduceIte,
        m, tkSkUpdate_sk_self]
      by_cases h0 : idx₀ = .sk k₀
      · simp only [h0, ↓reduceIte]
        have hy1 : 1 ≤ y := by
          by_contra hlt
          have hyn : y.toNat = 0 := by omega
          apply hcard0; rw [card_filter_erase_list_get m hv₀ (.sk k₀)]
          simp [h0, m, hyn]
        have hyz : ((y.toNat - 1 : ℕ) : ℤ) = y - 1 := by omega
        rw [show ((y.toNat - 1 : ℕ) : ℝ) = ((y - 1 : ℤ) : ℝ) from by exact_mod_cast hyz,
          mul_assoc]
      · simp only [Ne.symm h0, h0, ↓reduceIte,
          show (y.toNat : ℝ) = (y : ℝ) from by exact_mod_cast Int.toNat_of_nonneg hy, mul_assoc]

/-- Coupled cavity recursions for `(T_{k₀}, S_{k₀})` (`\label{lem: relation T1S1}`) on the full
sound domains `1 ≤ x, 0 ≤ y` and `0 ≤ x, 1 ≤ y` for `0 ≤ β < betaTilde S`. -/
theorem lem_relation_T1S1 {S n : ℕ} {β : ℝ} (D h : ℝ)
    (hβ0 : 0 ≤ β) (hβ : β < betaTilde S)
    (mRest : BasisIdx n → ℕ) (k₀ : Fin n)
    (hm_tkl : ∀ pair, mRest (.tkl pair) = 0)
    (hm_tk : mRest (.tk k₀) = 0) (hm_sk : mRest (.sk k₀) = 0) :
    (∀ x y : ℤ, 1 ≤ x → 0 ≤ y →
      isOrderNO ((x + y : ℝ) + (∑ idx : BasisIdx n, mRest idx : ℕ) + 1) (fun N ↦
        if 1 ≤ N then
          constM1 S β D h * tkSkG1 (S := S) β D h mRest k₀ N (x, y) -
            ((β ^ 2 / 2) * constH S β D h * tkSkG1 (S := S) β D h mRest k₀ N (x - 1, y + 1) +
              ((x - 1 : ℤ) : ℝ) * constG S β D h * (β ^ 2 * scaledVarA2 N S β D h + 1 / (N : ℝ)) *
                tkSkG1 (S := S) β D h mRest k₀ N (x - 2, y) +
              (y : ℝ) * (constH S β D h / (N : ℝ)) *
                tkSkG1 (S := S) β D h mRest k₀ N (x - 1, y - 1))
        else 0)) ∧
    (∀ x y : ℤ, 0 ≤ x → 1 ≤ y →
      isOrderNO ((x + y : ℝ) + (∑ idx : BasisIdx n, mRest idx : ℕ) + 1) (fun N ↦
        if 1 ≤ N then
          constM2 S β D h * tkSkG1 (S := S) β D h mRest k₀ N (x, y) -
            (-(2 * β ^ 2 * constE S β D h) * tkSkG1 (S := S) β D h mRest k₀ N (x + 1, y - 1) +
              (x : ℝ) * constE S β D h * (β ^ 2 * scaledVarA2 N S β D h + 1 / (N : ℝ)) *
                tkSkG1 (S := S) β D h mRest k₀ N (x - 1, y - 1) +
              ((y - 1 : ℤ) : ℝ) * (constD S β D h / (N : ℝ)) *
                tkSkG1 (S := S) β D h mRest k₀ N (x, y - 2))
        else 0)) := by
  have hsum_split : ∀ (factors : List (BasisIdx n)) (v₀ : Fin factors.length)
      (f : Fin factors.length → ℝ),
      (∑ u ∈ Finset.univ.erase v₀, f u) =
        (∑ u ∈ (Finset.univ.erase v₀).filter (fun u ↦ factors.get u = .tk k₀), f u) +
        (∑ u ∈ (Finset.univ.erase v₀).filter (fun u ↦ factors.get u = .sk k₀), f u) +
        (∑ u ∈ ((Finset.univ.erase v₀).filter (fun u ↦ factors.get u ≠ .tk k₀)).filter
          (fun u ↦ factors.get u ≠ .sk k₀), f u) := fun factors v₀ f ↦ by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ.erase v₀)
        (fun u ↦ factors.get u = .tk k₀),
      ← Finset.sum_filter_add_sum_filter_not ((Finset.univ.erase v₀).filter
        (fun u ↦ factors.get u ≠ .tk k₀)) (fun u ↦ factors.get u = .sk k₀)]
    have hflt : ((Finset.univ.erase v₀).filter (fun u ↦ factors.get u ≠ .tk k₀)).filter
        (fun u ↦ factors.get u = .sk k₀) =
        (Finset.univ.erase v₀).filter (fun u ↦ factors.get u = .sk k₀) := by
      ext u; simp only [Finset.mem_filter]; constructor
      · rintro ⟨⟨hu, _⟩, h2⟩; exact ⟨hu, h2⟩
      · rintro ⟨hu, h2⟩; exact ⟨⟨hu, fun h0 ↦ by rw [h2] at h0; cases h0⟩, h2⟩
    rw [hflt]; ring
  refine ⟨fun x y hx hy ↦ ?_, fun x y hx hy ↦ ?_⟩
  · let m := tkSkUpdate mRest k₀ x.toNat y.toNat; let factors := basisFactorList m
    have hmem : .tk k₀ ∈ factors := List.count_pos_iff.mp (by
      dsimp only [factors, m]; rw [count_basisFactorList, tkSkUpdate_tk_self]; omega)
    obtain ⟨v₀, hv₀_eq⟩ := List.mem_iff_get.mp hmem
    have hdec := general_cavity_decomp_decoupled_fresh D h hβ0 hβ factors Finset.univ
      (Finset.mem_univ v₀)
    rw [g1_card_eq mRest k₀ hm_tk hm_sk (by omega) hy] at hdec
    refine (isOrderNO_congr fun N hN ↦ ?_).mp (isOrderNO_add hdec
      (lem_derivative_Tk_g1 D h hβ0 hβ mRest k₀ hm_tkl hm_tk hm_sk hx hy hv₀_eq))
    simp only [hN, ↓reduceDIte, ↓reduceIte]
    have h0 := nuDisorderReplica_evalProd_eq_tkSkG1 (N := N) (S := S) β D h mRest k₀
      (x := x) (y := y) (by omega) hy
    have h_tk := g1_sum_erase_filter hN β D h mRest k₀ (by omega) hy hv₀_eq (.tk k₀)
      (constG S β D h) (-2) 0 (fun u hu hgu ↦ by
        rw [nu0_basisLastSpinFactor_tk_mul (S := S) hN β D h factors hu hv₀_eq, hgu,
          ite_eq_left rfl])
      (fun hc0 ↦ by
        rw [card_filter_erase_list_get m hv₀_eq (.tk k₀)] at hc0
        simp only [↓reduceIte, m, tkSkUpdate_tk_self] at hc0 ⊢
        have hxz : ((x.toNat - 1 : ℕ) : ℤ) = x - 1 := by omega
        exact_mod_cast hxz.symm.trans (by exact_mod_cast hc0))
      (fun hc0 ↦ by
        rw [card_filter_erase_list_get m hv₀_eq (.tk k₀)] at hc0
        simp only [↓reduceIte, m, tkSkUpdate_tk_self] at hc0; omega)
      (fun hc0 ↦ by
        rw [card_filter_erase_list_get m hv₀_eq (.tk k₀)] at hc0
        simp only [↓reduceIte, m, tkSkUpdate_tk_self] at hc0
        funext idx; rw [show (x + (-2 : ℤ)).toNat = x.toNat - 2 from by omega, add_zero]
        by_cases h1 : idx = .tk k₀; · subst h1; simp; omega
        · by_cases h2 : idx = .sk k₀ <;> simp [tkSkUpdate, h1, h2]) (Or.inl rfl)
    have h_sk := g1_sum_erase_filter hN β D h mRest k₀ (by omega) hy hv₀_eq (.sk k₀)
      (constH S β D h) (-1) (-1) (fun u hu hgu ↦ by
        rw [nu0_basisLastSpinFactor_tk_mul (S := S) hN β D h factors hu hv₀_eq, hgu]
        simp [show (BasisIdx.sk k₀ : BasisIdx n) ≠ .tk k₀ from by simp])
      (fun hc0 ↦ by
        rw [card_filter_erase_list_get m hv₀_eq (.sk k₀)] at hc0
        simp only [show (BasisIdx.sk k₀ : BasisIdx n) ≠ .tk k₀ from by simp, ↓reduceIte, m,
          tkSkUpdate_sk_self] at hc0 ⊢
        have hyz : y = 0 := by omega
        simp [hyz])
      (fun hc0 ↦ by
        rw [card_filter_erase_list_get m hv₀_eq (.sk k₀)] at hc0
        simp only [show (BasisIdx.sk k₀ : BasisIdx n) ≠ .tk k₀ from by simp, ↓reduceIte, m,
          tkSkUpdate_sk_self] at hc0; omega)
      (fun hc0 ↦ by
        rw [card_filter_erase_list_get m hv₀_eq (.sk k₀)] at hc0
        simp only [show (BasisIdx.sk k₀ : BasisIdx n) ≠ .tk k₀ from by simp, ↓reduceIte, m,
          tkSkUpdate_sk_self] at hc0
        funext idx; rw [show (x + (-1 : ℤ)).toNat = x.toNat - 1 from by omega,
          show (y + (-1 : ℤ)).toNat = y.toNat - 1 from by omega]
        by_cases h1 : idx = .sk k₀; · subst h1; simp
        · by_cases h2 : idx = .tk k₀ <;> simp [tkSkUpdate, h1, h2]) (Or.inr rfl)
    have h_zero : (∑ u ∈ ((Finset.univ.erase v₀).filter (fun u ↦ factors.get u ≠ .tk k₀)).filter
          (fun u ↦ factors.get u ≠ .sk k₀),
          nu0 (N := N) (S := S) hN β D h (fun σ : Fin (n + 2 * factors.length) → Config N S ↦
              basisLastSpinFactor hN (fixedPointP S β D h) (fixedPointQ S β D h)
                  (freshEmb n factors.length) (factors.get v₀)
                  (freshR1 n factors.length v₀) (freshR2 n factors.length v₀) σ *
                basisLastSpinFactor hN (fixedPointP S β D h) (fixedPointQ S β D h)
                  (freshEmb n factors.length) (factors.get u)
                  (freshR1 n factors.length u) (freshR2 n factors.length u) σ) *
            nuDisorderReplica (N := N) (S := S) β D h (fun g (σ : Fin n → Config N S) ↦
              ∏ v ∈ (Finset.univ.erase v₀).erase u, basisEvalGen β D h
                (fixedPointP S β D h) (fixedPointQ S β D h) (factors.get v) g σ)) = 0 :=
      Finset.sum_eq_zero fun u hu ↦ by
        have hm1 := Finset.mem_filter.mp hu; have hm2 := Finset.mem_filter.mp hm1.1
        rw [nu0_basisLastSpinFactor_tk_mul (S := S) hN β D h factors
            (Finset.ne_of_mem_erase hm2.1) hv₀_eq,
          ite_eq_right hm2.2, ite_eq_right hm1.2, zero_mul]
    simp only [↓reduceIte, show (BasisIdx.sk k₀ : BasisIdx n) ≠ .tk k₀ from by simp,
      ← sub_eq_add_neg, add_zero] at h_tk h_sk
    have h1 : (∑ u ∈ Finset.univ.erase v₀,
        nu0 (N := N) (S := S) hN β D h (fun σ : Fin (n + 2 * factors.length) → Config N S ↦
            basisLastSpinFactor hN (fixedPointP S β D h) (fixedPointQ S β D h)
                (freshEmb n factors.length) (factors.get v₀)
                (freshR1 n factors.length v₀) (freshR2 n factors.length v₀) σ *
              basisLastSpinFactor hN (fixedPointP S β D h) (fixedPointQ S β D h)
                (freshEmb n factors.length) (factors.get u)
                (freshR1 n factors.length u) (freshR2 n factors.length u) σ) *
          nuDisorderReplica (N := N) (S := S) β D h (fun g (σ : Fin n → Config N S) ↦
            ∏ v ∈ (Finset.univ.erase v₀).erase u, basisEvalGen β D h
              (fixedPointP S β D h) (fixedPointQ S β D h) (factors.get v) g σ)) =
        ((x - 1 : ℤ) : ℝ) * constG S β D h * tkSkG1 (S := S) β D h mRest k₀ N (x - 2, y) +
          (y : ℝ) * constH S β D h * tkSkG1 (S := S) β D h mRest k₀ N (x - 1, y - 1) := by
      rw [hsum_split factors v₀, h_tk, h_sk, h_zero, add_zero]
      simp [show (BasisIdx.tk k₀ : BasisIdx n) ≠ .sk k₀ from by simp]
    have hsum_fold := nu0_sum_erase_fold (N := N) (S := S) hN β D h factors v₀
    have hdrv_fold := nu0Deriv_fresh_fold (N := N) (S := S) hN β D h factors v₀
    dsimp only [factors, m] at h0 h1 hsum_fold hdrv_fold ⊢
    rw [hsum_fold, hdrv_fold, h0, h1, constM1_def]; ring
  · let m := tkSkUpdate mRest k₀ x.toNat y.toNat; let factors := basisFactorList m
    have hmem : .sk k₀ ∈ factors := List.count_pos_iff.mp (by
      dsimp only [factors, m]; rw [count_basisFactorList, tkSkUpdate_sk_self]; omega)
    obtain ⟨v₀, hv₀_eq⟩ := List.mem_iff_get.mp hmem
    have hdec := general_cavity_decomp_decoupled_fresh D h hβ0 hβ factors Finset.univ
      (Finset.mem_univ v₀)
    rw [g1_card_eq mRest k₀ hm_tk hm_sk hx (by omega)] at hdec
    refine (isOrderNO_congr fun N hN ↦ ?_).mp (isOrderNO_add hdec
      (lem_derivative_Sk_g1 D h hβ0 hβ mRest k₀ hm_tkl hm_tk hm_sk hx hy hv₀_eq))
    simp only [hN, ↓reduceDIte, ↓reduceIte]
    have h0 := nuDisorderReplica_evalProd_eq_tkSkG1 (N := N) (S := S) β D h mRest k₀
      (x := x) (y := y) hx (by omega)
    have h_tk := g1_sum_erase_filter hN β D h mRest k₀ hx (by omega) hv₀_eq (.tk k₀)
      (constE S β D h) (-1) (-1) (fun u hu hgu ↦ by
        rw [nu0_basisLastSpinFactor_sk_mul (S := S) hN β D h factors hu hv₀_eq, hgu]
        simp [show (BasisIdx.tk k₀ : BasisIdx n) ≠ .sk k₀ from by simp])
      (fun hc0 ↦ by
        rw [card_filter_erase_list_get m hv₀_eq (.tk k₀)] at hc0
        simp only [show (BasisIdx.tk k₀ : BasisIdx n) ≠ .sk k₀ from by simp, ↓reduceIte, m,
          tkSkUpdate_tk_self] at hc0 ⊢
        have hxz : x = 0 := by omega
        simp [hxz])
      (fun hc0 ↦ by
        rw [card_filter_erase_list_get m hv₀_eq (.tk k₀)] at hc0
        simp only [show (BasisIdx.tk k₀ : BasisIdx n) ≠ .sk k₀ from by simp, ↓reduceIte, m,
          tkSkUpdate_tk_self] at hc0; omega)
      (fun hc0 ↦ by
        rw [card_filter_erase_list_get m hv₀_eq (.tk k₀)] at hc0
        simp only [show (BasisIdx.tk k₀ : BasisIdx n) ≠ .sk k₀ from by simp, ↓reduceIte, m,
          tkSkUpdate_tk_self] at hc0
        funext idx; rw [show (x + (-1 : ℤ)).toNat = x.toNat - 1 from by omega,
          show (y + (-1 : ℤ)).toNat = y.toNat - 1 from by omega]
        by_cases h1 : idx = .sk k₀; · subst h1; simp
        · by_cases h2 : idx = .tk k₀ <;> simp [tkSkUpdate, h1, h2]) (Or.inl rfl)
    have h_sk := g1_sum_erase_filter hN β D h mRest k₀ hx (by omega) hv₀_eq (.sk k₀)
      (constD S β D h) 0 (-2) (fun u hu hgu ↦ by
        rw [nu0_basisLastSpinFactor_sk_mul (S := S) hN β D h factors hu hv₀_eq, hgu,
          ite_eq_left rfl])
      (fun hc0 ↦ by
        rw [card_filter_erase_list_get m hv₀_eq (.sk k₀)] at hc0
        simp only [↓reduceIte, m, tkSkUpdate_sk_self] at hc0 ⊢
        have hyz : ((y.toNat - 1 : ℕ) : ℤ) = y - 1 := by omega
        exact_mod_cast hyz.symm.trans (by exact_mod_cast hc0))
      (fun hc0 ↦ by
        rw [card_filter_erase_list_get m hv₀_eq (.sk k₀)] at hc0
        simp only [↓reduceIte, m, tkSkUpdate_sk_self] at hc0; omega)
      (fun hc0 ↦ by
        rw [card_filter_erase_list_get m hv₀_eq (.sk k₀)] at hc0
        simp only [↓reduceIte, m, tkSkUpdate_sk_self] at hc0
        funext idx; rw [add_zero, show (y + (-2 : ℤ)).toNat = y.toNat - 2 from by omega]
        by_cases h1 : idx = .sk k₀; · subst h1; simp; omega
        · by_cases h2 : idx = .tk k₀ <;> simp [tkSkUpdate, h1, h2]) (Or.inr rfl)
    have h_zero : (∑ u ∈ ((Finset.univ.erase v₀).filter (fun u ↦ factors.get u ≠ .tk k₀)).filter
          (fun u ↦ factors.get u ≠ .sk k₀),
          nu0 (N := N) (S := S) hN β D h (fun σ : Fin (n + 2 * factors.length) → Config N S ↦
              basisLastSpinFactor hN (fixedPointP S β D h) (fixedPointQ S β D h)
                  (freshEmb n factors.length) (factors.get v₀)
                  (freshR1 n factors.length v₀) (freshR2 n factors.length v₀) σ *
                basisLastSpinFactor hN (fixedPointP S β D h) (fixedPointQ S β D h)
                  (freshEmb n factors.length) (factors.get u)
                  (freshR1 n factors.length u) (freshR2 n factors.length u) σ) *
            nuDisorderReplica (N := N) (S := S) β D h (fun g (σ : Fin n → Config N S) ↦
              ∏ v ∈ (Finset.univ.erase v₀).erase u, basisEvalGen β D h
                (fixedPointP S β D h) (fixedPointQ S β D h) (factors.get v) g σ)) = 0 :=
      Finset.sum_eq_zero fun u hu ↦ by
        have hm1 := Finset.mem_filter.mp hu; have hm2 := Finset.mem_filter.mp hm1.1
        rw [nu0_basisLastSpinFactor_sk_mul (S := S) hN β D h factors
            (Finset.ne_of_mem_erase hm2.1) hv₀_eq,
          ite_eq_right hm1.2, ite_eq_right hm2.2, zero_mul]
    simp only [↓reduceIte, show (BasisIdx.sk k₀ : BasisIdx n) ≠ .tk k₀ from by simp,
      ← sub_eq_add_neg] at h_tk h_sk
    have h1 : (∑ u ∈ Finset.univ.erase v₀,
        nu0 (N := N) (S := S) hN β D h (fun σ : Fin (n + 2 * factors.length) → Config N S ↦
            basisLastSpinFactor hN (fixedPointP S β D h) (fixedPointQ S β D h)
                (freshEmb n factors.length) (factors.get v₀)
                (freshR1 n factors.length v₀) (freshR2 n factors.length v₀) σ *
              basisLastSpinFactor hN (fixedPointP S β D h) (fixedPointQ S β D h)
                (freshEmb n factors.length) (factors.get u)
                (freshR1 n factors.length u) (freshR2 n factors.length u) σ) *
          nuDisorderReplica (N := N) (S := S) β D h (fun g (σ : Fin n → Config N S) ↦
            ∏ v ∈ (Finset.univ.erase v₀).erase u, basisEvalGen β D h
              (fixedPointP S β D h) (fixedPointQ S β D h) (factors.get v) g σ)) =
        (x : ℝ) * constE S β D h * tkSkG1 (S := S) β D h mRest k₀ N (x - 1, y - 1) +
          ((y - 1 : ℤ) : ℝ) * constD S β D h * tkSkG1 (S := S) β D h mRest k₀ N (x, y - 2) := by
      rw [hsum_split factors v₀, h_tk, h_sk, h_zero, add_zero, add_zero]
    have hsum_fold := nu0_sum_erase_fold (N := N) (S := S) hN β D h factors v₀
    have hdrv_fold := nu0Deriv_fresh_fold (N := N) (S := S) hN β D h factors v₀
    dsimp only [factors, m] at h0 h1 hsum_fold hdrv_fold ⊢
    rw [hsum_fold, hdrv_fold, h0, h1, constM2_def]; ring

/-! ### 5. Peeling Off All `T_k` and `S_k` Factors (`\label{thm:peel off T_kS_k}`) -/

private lemma sum_tkSk_split {n : ℕ} (f : BasisIdx n → ℕ) (k₀ : Fin n) :
    (∑ idx : BasisIdx n, f idx) = f (.tk k₀) + f (.sk k₀) +
      ∑ idx ∈ (Finset.univ.erase (.tk k₀)).erase (.sk k₀), f idx := by
  have h1 := Finset.add_sum_erase Finset.univ f (Finset.mem_univ (.tk k₀))
  have h2 := Finset.add_sum_erase (Finset.univ.erase (.tk k₀)) f
    (Finset.mem_erase.mpr ⟨show (.sk k₀ : BasisIdx n) ≠ .tk k₀ from by simp, Finset.mem_univ _⟩)
  omega

/-- Peel off a single replica `k₀`'s pair `(T_{k₀}, S_{k₀})` from a `.tkl`-free basis monomial. -/
theorem peel_one_tk_sk_replica {S n : ℕ} {β : ℝ} (D h : ℝ)
    (hβ0 : 0 ≤ β) (hβ : β < betaTilde S) (m : BasisIdx n → ℕ)
    (hm : ∀ pair, m (.tkl pair) = 0) (k₀ : Fin n) :
    isOrderNO ((∑ idx : BasisIdx n, m idx : ℕ) + 1 : ℝ) (fun N ↦
      if 1 ≤ N then
        let p := fixedPointP S β D h
        let q := fixedPointQ S β D h
        nuDisorderReplica (N := N) (S := S) β D h (basisProdEval β D h p q m) -
          bivarGaussianMoment ((1 / (N : ℝ)) • sigma1Matrix S β D h) (m (.tk k₀), m (.sk k₀)) *
            nuDisorderReplica (N := N) (S := S) β D h (basisProdEval β D h p q
              (Function.update (Function.update m (.tk k₀) 0) (.sk k₀) 0))
      else 0) := by
  let p := fixedPointP S β D h; let q := fixedPointQ S β D h
  let m₀ := Function.update (Function.update m (.tk k₀) 0) (.sk k₀) 0
  have hm₀_tkl : ∀ pair, m₀ (.tkl pair) = 0 := fun pair ↦ by simp [m₀, hm pair]
  have hm₀_tk : m₀ (.tk k₀) = 0 := by simp [m₀]
  have hm₀_sk : m₀ (.sk k₀) = 0 := by simp [m₀]
  let H : ℝ := ((∑ idx : BasisIdx n, m₀ idx : ℕ) : ℝ)
  let f : ℕ → ℤ × ℤ → ℝ := fun N xy ↦ if 1 ≤ N then tkSkG1 (S := S) β D h m₀ k₀ N xy else 0
  let M : ℕ → ℝ := fun N ↦ if 1 ≤ N then nuDisorderReplica (N := N) (S := S) β D h
    (basisProdEval β D h p q m₀) else 0
  have hM : isOrderNO H M := isOrderNO_nuDisorderReplica_abs_prod D h hβ0 hβ m₀
  have hf0 : isOrderNO (H + 1) (fun N ↦ f N (0, 0) - M N) := by
    refine (isOrderNO_congr fun N hN ↦ ?_).mpr (isOrderNO_zero (H + 1))
    simp only [f, M, hN, ↓reduceIte, tkSkG1_def, lt_self_iff_false, or_self, Int.toNat_zero]
    rw [show tkSkUpdate m₀ k₀ 0 0 = m₀ from funext fun idx ↦ by
      by_cases h1 : idx = .sk k₀
      · subst h1; simp [m₀]
      · by_cases h2 : idx = .tk k₀
        · subst h2; simp [m₀]
        · simp [tkSkUpdate, h1, h2], sub_self]
  let M1 := constM1 S β D h; let M2 := constM2 S β D h
  have hM1_pos := constM1_pos S D h hβ0 hβ; have hM2_pos := constM2_pos S D h hβ0 hβ
  have hM_pos := constM_pos S D h hβ0 hβ
  let α₀ : ℕ → ℝ := fun _ ↦ β ^ 2 / (2 * M1) * constH S β D h
  let α₁ : ℕ → ℝ := fun N ↦ constH S β D h / ((N : ℝ) * M1)
  let α₂ : ℕ → ℝ := fun N ↦ constG S β D h / M1 * (β ^ 2 * scaledVarA2 N S β D h + 1 / (N : ℝ))
  let β₀ : ℕ → ℝ := fun _ ↦ -(2 * β ^ 2 * constE S β D h / M2)
  let β₁ : ℕ → ℝ := fun N ↦ constE S β D h / M2 * (β ^ 2 * scaledVarA2 N S β D h + 1 / (N : ℝ))
  let β₂ : ℕ → ℝ := fun N ↦ constD S β D h / (M2 * (N : ℝ))
  have hbdd : ∃ B ≥ 0, ∀ N, 1 ≤ N → |α₀ N| ≤ B ∧ |β₀ N| ≤ B :=
    ⟨max |α₀ 0| |β₀ 0|, by positivity, fun _ _ ↦ ⟨le_max_left _ _, le_max_right _ _⟩⟩
  have hden : ∃ c₀ > 0, ∀ N, 1 ≤ N → c₀ ≤ |1 - α₀ N * β₀ N| :=
    ⟨constM S β D h / (M1 * M2), div_pos hM_pos (mul_pos hM1_pos hM2_pos), fun _ _ ↦ by
      have heq : 1 - α₀ 0 * β₀ 0 = constM S β D h / (M1 * M2) := by
        dsimp only [α₀, β₀, M1, M2]; rw [constM_def, constE_eq_constH]
        field_simp [hM1_pos.ne', hM2_pos.ne']; ring
      dsimp only [α₀, β₀]; rw [heq, abs_of_pos (div_pos hM_pos (mul_pos hM1_pos hM2_pos))]⟩
  have hrel := lem_relation_T1S1 D h hβ0 hβ m₀ k₀ hm₀_tkl hm₀_tk hm₀_sk
  have hrec1 : ∀ x y : ℤ, 1 ≤ x → 0 ≤ y → isOrderNO ((x + y : ℝ) + H + 1) (fun N ↦ f N (x, y) -
      (α₂ N * ((x - 1 : ℤ) : ℝ) * f N (x - 2, y) +
        α₁ N * (y : ℝ) * f N (x - 1, y - 1) + α₀ N * f N (x - 1, y + 1))) := fun x y hx hy ↦ by
    refine (isOrderNO_congr fun N hN ↦ ?_).mp (isOrderNO_const_mul M1⁻¹ (hrel.1 x y hx hy))
    simp only [f, hN, ↓reduceIte]; dsimp only [α₂, α₁, α₀]
    linear_combination tkSkG1 (S := S) β D h m₀ k₀ N (x, y) * inv_mul_cancel₀ hM1_pos.ne'
  have hrec2 : ∀ x y : ℤ, 0 ≤ x → 1 ≤ y → isOrderNO ((x + y : ℝ) + H + 1) (fun N ↦ f N (x, y) -
      (β₂ N * ((y - 1 : ℤ) : ℝ) * f N (x, y - 2) +
        β₁ N * (x : ℝ) * f N (x - 1, y - 1) + β₀ N * f N (x + 1, y - 1))) := fun x y hx hy ↦ by
    refine (isOrderNO_congr fun N hN ↦ ?_).mp (isOrderNO_const_mul M2⁻¹ (hrel.2 x y hx hy))
    simp only [f, hN, ↓reduceIte]; dsimp only [β₂, β₁, β₀]
    linear_combination tkSkG1 (S := S) β D h m₀ k₀ N (x, y) * inv_mul_cancel₀ hM2_pos.ne'
  have hrc := lem_recurse_condition hbdd hden
    (fun N hN ↦ (tkSk_consistency N S D h hN hβ0 hβ).1) hrec1 hrec2
  let S1 := sigma1Matrix S β D h
  have hC20 : isOrderNO 3 (fun N ↦ recurseC20 α₀ α₂ β₀ β₁ N - S1 0 0 / (N : ℝ)) :=
    (isOrderNO_congr fun N hN ↦ by
      rw [recurseC20_def, (tkSk_consistency N S D h hN hβ0 hβ).2.1, scaledVarA1_def]
      simp [S1, sigma1Matrix_def]).mpr (isOrderNO_zero 3)
  have hC02 : isOrderNO 3 (fun N ↦ recurseC02 α₀ α₁ β₀ β₂ N - S1 1 1 / (N : ℝ)) :=
    (isOrderNO_congr fun N hN ↦ by
      rw [recurseC02_def, (tkSk_consistency N S D h hN hβ0 hβ).2.2.1, scaledVarB1_def]
      simp [S1, sigma1Matrix_def]).mpr (isOrderNO_zero 3)
  have hC11 : isOrderNO 3 (fun N ↦ recurseC11 α₀ α₁ β₀ β₂ N - S1 0 1 / (N : ℝ)) :=
    (isOrderNO_congr fun N hN ↦ by
      rw [recurseC11_def, (tkSk_consistency N S D h hN hβ0 hβ).2.2.2, scaledCovC1_def]
      simp [S1, sigma1Matrix_def]).mpr (isOrderNO_zero 3)
  have hbm := (bivar_moment_approx_of_recurse hM hf0 (posSemidef_sigma1Matrix S D h hβ0 hβ)
    hC20 hC02 hC11 hrc.1 hrc.2 (m (.tk k₀)) (m (.sk k₀))).2
  have hdeg : ((m (.tk k₀) : ℝ) + (m (.sk k₀) : ℝ) + H + 1) =
      ((∑ idx : BasisIdx n, m idx : ℕ) + 1 : ℝ) := by
    have hnat : m (.tk k₀) + m (.sk k₀) + ∑ idx : BasisIdx n, m₀ idx =
        ∑ idx : BasisIdx n, m idx := by
      rw [sum_tkSk_split m k₀, sum_tkSk_split m₀ k₀, hm₀_tk, hm₀_sk]
      have hrest : (∑ idx ∈ (Finset.univ.erase (.tk k₀)).erase (.sk k₀), m₀ idx) =
          ∑ idx ∈ (Finset.univ.erase (.tk k₀)).erase (.sk k₀), m idx :=
        Finset.sum_congr rfl fun idx hi ↦ by
          simp [m₀, (Finset.mem_erase.mp hi).1, (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1]
      omega
    dsimp only [H]; exact_mod_cast congrArg (· + 1) hnat
  rw [hdeg] at hbm
  refine (isOrderNO_congr fun N hN ↦ ?_).mp hbm
  simp only [f, M, hN, ↓reduceIte, tkSkG1_def, Nat.cast_nonneg, not_lt_of_ge, or_self,
    Int.toNat_natCast]
  rw [show tkSkUpdate m₀ k₀ (m (.tk k₀)) (m (.sk k₀)) = m from funext fun idx ↦ by
    by_cases h1 : idx = .sk k₀
    · subst h1; simp
    · by_cases h2 : idx = .tk k₀
      · subst h2; simp
      · simp [tkSkUpdate, m₀, h1, h2]]

private def zeroTkSkSet {n : ℕ} (T : Finset (Fin n)) (m : BasisIdx n → ℕ) : BasisIdx n → ℕ
  | .tk k => if k ∈ T then 0 else m (.tk k)
  | .sk k => if k ∈ T then 0 else m (.sk k)
  | idx => m idx

private lemma zeroTkSkSet_insert {n : ℕ} (T : Finset (Fin n)) (k₀ : Fin n) (m : BasisIdx n → ℕ) :
    zeroTkSkSet (insert k₀ T) m =
      Function.update (Function.update (zeroTkSkSet T m) (.tk k₀) 0) (.sk k₀) 0 := funext fun idx ↦
  by cases idx with
  | tk k => by_cases h : k = k₀ <;> simp [zeroTkSkSet, h]
  | sk k => by_cases h : k = k₀ <;> simp [zeroTkSkSet, h]
  | tkl _ | t | s => simp [zeroTkSkSet]

private lemma sum_zeroTkSkSet_add_sum_mem {n : ℕ} (T : Finset (Fin n)) (m : BasisIdx n → ℕ) :
    (∑ k ∈ T, (m (.tk k) + m (.sk k))) + (∑ idx : BasisIdx n, zeroTkSkSet T m idx) =
      ∑ idx : BasisIdx n, m idx := by
  induction T using Finset.induction_on with
  | empty =>
    simp [show zeroTkSkSet ∅ m = m from funext fun idx ↦ by cases idx <;> simp [zeroTkSkSet]]
  | @insert k₀ T hk₀ ih =>
    rw [Finset.sum_insert hk₀, zeroTkSkSet_insert]
    have hdiff : (∑ idx : BasisIdx n, zeroTkSkSet T m idx) = m (.tk k₀) + m (.sk k₀) +
        ∑ idx : BasisIdx n, Function.update (Function.update (zeroTkSkSet T m) (.tk k₀) 0)
          (.sk k₀) 0 idx := by
      rw [sum_tkSk_split (zeroTkSkSet T m) k₀, sum_tkSk_split _ k₀]
      have hrest : (∑ idx ∈ (Finset.univ.erase (.tk k₀)).erase (.sk k₀),
          Function.update (Function.update (zeroTkSkSet T m) (.tk k₀) 0) (.sk k₀) 0 idx) =
          ∑ idx ∈ (Finset.univ.erase (.tk k₀)).erase (.sk k₀), zeroTkSkSet T m idx :=
        Finset.sum_congr rfl fun idx hi ↦ by
          simp [(Finset.mem_erase.mp hi).1, (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1]
      simp [zeroTkSkSet, hk₀, hrest]
    omega

private lemma peel_tk_sk_finset {S n : ℕ} {β : ℝ} (D h : ℝ)
    (hβ0 : 0 ≤ β) (hβ : β < betaTilde S) (m : BasisIdx n → ℕ)
    (hm : ∀ pair, m (.tkl pair) = 0) (T : Finset (Fin n)) :
    isOrderNO ((∑ idx : BasisIdx n, m idx : ℕ) + 1 : ℝ) (fun N ↦
      if 1 ≤ N then
        let p := fixedPointP S β D h; let q := fixedPointQ S β D h
        nuDisorderReplica (N := N) (S := S) β D h (basisProdEval β D h p q m) -
          (∏ k ∈ T, bivarGaussianMoment ((1 / (N : ℝ)) • sigma1Matrix S β D h)
              (m (.tk k), m (.sk k))) *
            nuDisorderReplica (N := N) (S := S) β D h (basisProdEval β D h p q (zeroTkSkSet T m))
      else 0) := by
  induction T using Finset.induction_on with
  | empty =>
    refine (isOrderNO_congr fun N hN ↦ ?_).mpr
      (isOrderNO_zero ((∑ idx : BasisIdx n, m idx : ℕ) + 1 : ℝ))
    simp [hN, show zeroTkSkSet ∅ m = m from funext fun idx ↦ by cases idx <;> simp [zeroTkSkSet]]
  | @insert k₀ T hk₀ ih =>
    have hcoeff : ∀ U : Finset (Fin n),
        isOrderNO ((∑ k ∈ U, (m (.tk k) + m (.sk k)) : ℕ) : ℝ) (fun N ↦ if 1 ≤ N then
          ∏ k ∈ U, bivarGaussianMoment ((1 / (N : ℝ)) • sigma1Matrix S β D h)
            (m (.tk k), m (.sk k)) else 0) := fun U ↦ by
      induction U using Finset.induction_on with
      | empty =>
        rw [Finset.sum_empty, Nat.cast_zero]
        exact (isOrderNO_congr fun N hN ↦ by simp [hN]).mpr (isOrderNO_const 1)
      | @insert x U hx ihU =>
        have hmul := isOrderNO_mul
          (isOrderNO_bivarGaussianMoment_one_div_smul (posSemidef_sigma1Matrix S D h hβ0 hβ)
            (m (.tk x)) (m (.sk x))) ihU
        rw [show ((m (.tk x) : ℝ) + (m (.sk x) : ℝ) +
            ((∑ k ∈ U, (m (.tk k) + m (.sk k)) : ℕ) : ℝ)) =
            ((∑ k ∈ insert x U, (m (.tk k) + m (.sk k)) : ℕ) : ℝ) from by
          rw [Finset.sum_insert hx]; push_cast; ring] at hmul
        exact (isOrderNO_congr fun N hN ↦ by simp [hN, Finset.prod_insert hx]).mp hmul
    have hpeel := peel_one_tk_sk_replica D h hβ0 hβ (zeroTkSkSet T m)
      (fun pair ↦ by simp [zeroTkSkSet, hm]) k₀
    have hprod := isOrderNO_mul (hcoeff T) hpeel
    have hs : ((∑ k ∈ T, (m (.tk k) + m (.sk k)) : ℕ) : ℝ) +
        ((∑ idx : BasisIdx n, zeroTkSkSet T m idx : ℕ) + 1 : ℝ) =
        ((∑ idx : BasisIdx n, m idx : ℕ) + 1 : ℝ) := by
      have := sum_zeroTkSkSet_add_sum_mem T m; exact_mod_cast congrArg (· + 1) this
    rw [hs] at hprod
    refine (isOrderNO_congr fun N hN ↦ ?_).mp (isOrderNO_add ih hprod)
    simp only [hN, ↓reduceIte, Finset.prod_insert hk₀, zeroTkSkSet_insert,
      show zeroTkSkSet T m (.tk k₀) = m (.tk k₀) from by simp [zeroTkSkSet, hk₀],
      show zeroTkSkSet T m (.sk k₀) = m (.sk k₀) from by simp [zeroTkSkSet, hk₀]]
    ring

/-- General `(T_k, S_k)` peel-off theorem (`\label{thm:peel off T_kS_k}`): for
`0 ≤ β < betaTilde S` and any `.tkl`-free basis monomial `m`, the pairs `(T_k, S_k)` decouple
asymptotically as i.i.d. centered bivariate Gaussians with covariance `(1 / N) • sigma1Matrix`. -/
theorem thm_peel_off_TkSk {S n : ℕ} {β : ℝ} (D h : ℝ)
    (hβ0 : 0 ≤ β) (hβ : β < betaTilde S) (m : BasisIdx n → ℕ)
    (hm : ∀ pair, m (.tkl pair) = 0) :
    isOrderNO ((∑ idx : BasisIdx n, m idx : ℕ) + 1 : ℝ) (fun N ↦
      if 1 ≤ N then
        let p := fixedPointP S β D h; let q := fixedPointQ S β D h
        nuDisorderReplica (N := N) (S := S) β D h (fun g (σ : Fin n → Config N S) ↦
            ∏ idx : BasisIdx n, basisEvalGen β D h p q idx g σ ^ m idx) -
          (∏ k : Fin n, bivarGaussianMoment ((1 / (N : ℝ)) • sigma1Matrix S β D h)
              (m (.tk k), m (.sk k))) *
            nuDisorderReplica (N := N) (S := S) β D h (fun g (σ : Fin n → Config N S) ↦
              basisEvalGen β D h p q .t g σ ^ m .t * basisEvalGen β D h p q .s g σ ^ m .s)
      else 0) := by
  refine (isOrderNO_congr fun N hN ↦ ?_).mp (peel_tk_sk_finset D h hβ0 hβ m hm Finset.univ)
  simp only [hN, ↓reduceIte]
  rw [show basisProdEval (N := N) (S := S) β D h (fixedPointP S β D h) (fixedPointQ S β D h) m =
      fun g (σ : Fin n → Config N S) ↦ ∏ idx : BasisIdx n, basisEvalGen β D h (fixedPointP S β D h)
        (fixedPointQ S β D h) idx g σ ^ m idx from funext fun g ↦ funext fun σ ↦
      basisProdEval_def β D h _ _ m g σ,
    show basisProdEval (N := N) (S := S) β D h (fixedPointP S β D h) (fixedPointQ S β D h)
        (zeroTkSkSet Finset.univ m) = fun g (σ : Fin n → Config N S) ↦
      basisEvalGen β D h (fixedPointP S β D h) (fixedPointQ S β D h) .t g σ ^ m .t *
        basisEvalGen β D h (fixedPointP S β D h) (fixedPointQ S β D h) .s g σ ^ m .s from
      funext fun g ↦ funext fun σ ↦ by
        rw [basisProdEval_nonTkl β D h (fixedPointP S β D h) (fixedPointQ S β D h)
          (m := zeroTkSkSet Finset.univ m) (fun pair ↦ by simp [zeroTkSkSet, hm])]
        simp [zeroTkSkSet]]

/-- List-indexed form of `thm_peel_off_TkSk` peeling off all `(T_k, S_k)` pairs from a
`.tkl`-free list of basis factors. -/
theorem thm_peel_off_TkSk_list {S n : ℕ} {β : ℝ} (D h : ℝ)
    (hβ0 : 0 ≤ β) (hβ : β < betaTilde S) (factors : List (BasisIdx n))
    (hno_tkl : ∀ pair, factors.count (.tkl pair) = 0) :
    isOrderNO ((factors.length : ℝ) + 1) (fun N ↦
      if 1 ≤ N then
        let p := fixedPointP S β D h; let q := fixedPointQ S β D h
        nuDisorderReplica (N := N) (S := S) β D h (fun g (σ : Fin n → Config N S) ↦
            ∏ v : Fin factors.length, basisEvalGen β D h p q (factors.get v) g σ) -
          (∏ k : Fin n, bivarGaussianMoment ((1 / (N : ℝ)) • sigma1Matrix S β D h)
              (factors.count (.tk k), factors.count (.sk k))) *
            nuDisorderReplica (N := N) (S := S) β D h (fun g (σ : Fin n → Config N S) ↦
              basisEvalGen β D h p q .t g σ ^ factors.count .t *
                basisEvalGen β D h p q .s g σ ^ factors.count .s)
      else 0) := by
  let m : BasisIdx n → ℕ := fun idx ↦ factors.count idx
  have hlen : (∑ idx : BasisIdx n, m idx) = factors.length := by
    have hc := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (Fin factors.length)))
      (t := (Finset.univ : Finset (BasisIdx n))) (f := fun v ↦ factors.get v)
      (fun _ _ ↦ Finset.mem_univ _)
    simp only [Finset.card_univ, Fintype.card_fin] at hc
    rw [hc]; exact Finset.sum_congr rfl fun idx _ ↦ (card_filter_list_get' factors idx).symm
  have hpeel := thm_peel_off_TkSk D h hβ0 hβ m hno_tkl
  rw [hlen] at hpeel
  refine (isOrderNO_congr fun N hN ↦ ?_).mp hpeel
  simp only [hN, ↓reduceIte]
  congr 2; ext g σ; exact (prod_list_get_eq_prod_count factors _).symm


end Papers.arxiv_2312_15774
