module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yueqi Sheng, Qiang Wu, "Central limit
   theorem of overlap for the mean field Ghatak–Sherrington model", arXiv:2312.15774 (v2),
   https://arxiv.org/abs/2312.15774, DOI: https://doi.org/10.1063/5.0213436. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_15774.PeelOffTkSk

import Mathlib.Tactic

/-!
# Base Decoupling Machinery for `(T, S)` Cavity Intersections

This module supplies the `(T, S)` monomial trackers (`stUpdate`, `nuST`, `gSTSeq`),
factor-counting helpers (`countT`, `countS`), 1- and 2-replica Gaussian peel-off lemmas,
quenched intersection splitting (`factorHits`, `quenchedExpect_prod_st_split`), and the
target correction `stInterCorrection` used in `IntersectionST.lean` (`arXiv:2312.15774v2`,
Appendix A.3 and Section 4.3).
-/

public section

open Finset Filter MeasureTheory
open scoped BigOperators

namespace Papers.arxiv_2312_15774

open ProbabilityTheory

/-! ### 1. `(T, S)` Monomial Expectations and `gSTSeq` -/

/-- Multiplicity map on `BasisIdx 0` with `a` copies of `.t` and `b` copies of `.s`. -/
def stUpdate (a b : ℕ) : BasisIdx 0 → ℕ
  | .t => a
  | .s => b
  | .tkl pair => Fin.elim0 pair.1.1
  | .tk k | .sk k => Fin.elim0 k

theorem stUpdate_def (a b : ℕ) (idx : BasisIdx 0) :
    stUpdate a b idx = match idx with
      | .t => a
      | .s => b
      | .tkl pair => Fin.elim0 pair.1.1
      | .tk k | .sk k => Fin.elim0 k := by rfl

@[simp]
theorem stUpdate_t (a b : ℕ) : stUpdate a b .t = a := by rfl

@[simp]
theorem stUpdate_s (a b : ℕ) : stUpdate a b .s = b := by rfl

theorem sum_stUpdate (a b : ℕ) : (∑ idx : BasisIdx 0, stUpdate a b idx) = a + b := by
  classical
  have hu : (Finset.univ : Finset (BasisIdx 0)) = {.t, .s} := by
    ext idx; cases idx with
    | tkl pair => exact Fin.elim0 pair.1.1
    | tk k | sk k => exact Fin.elim0 k
    | t | s => simp
  rw [hu, Finset.sum_pair (by simp), stUpdate_t, stUpdate_s]

/-- Disorder expectation $\nu(T^a S^b)$ of the pure disorder-only basis monomial. -/
noncomputable def nuST (N S : ℕ) (β D h : ℝ) (a b : ℕ) : ℝ :=
  nuDisorderReplica (N := N) (S := S) β D h
    (fun g (_ : Fin 0 → Config N S) ↦
      basisTGen (S := S) β D h (fixedPointQ S β D h) g ^ a *
        basisSGen (S := S) β D h (fixedPointP S β D h) g ^ b)

theorem nuST_def (N S : ℕ) (β D h : ℝ) (a b : ℕ) :
    nuST N S β D h a b =
      nuDisorderReplica (N := N) (S := S) β D h
        (fun g (_ : Fin 0 → Config N S) ↦
          basisTGen (S := S) β D h (fixedPointQ S β D h) g ^ a *
            basisSGen (S := S) β D h (fixedPointP S β D h) g ^ b) := by rfl

theorem nuST_eq_nuDisorderReplica_const {N S n : ℕ} (β D h : ℝ) (a b : ℕ) :
    nuST N S β D h a b =
      nuDisorderReplica (N := N) (S := S) β D h
        (fun g (_ : Fin n → Config N S) ↦
          basisTGen (S := S) β D h (fixedPointQ S β D h) g ^ a *
            basisSGen (S := S) β D h (fixedPointP S β D h) g ^ b) := by
  rw [nuST_def, nuDisorderReplica_def, nuDisorderReplica_def]
  simp only [quenchedExpect_const]

theorem nuST_eq_basisProdEval (N S : ℕ) (β D h : ℝ) (a b : ℕ) :
    nuST N S β D h a b =
      nuDisorderReplica (N := N) (S := S) β D h
        (basisProdEval β D h (fixedPointP S β D h) (fixedPointQ S β D h) (stUpdate a b)) := by
  rw [nuST_def]; congr 1; ext g σ
  rw [basisProdEval_nonTkl β D h _ _ (fun pair ↦ Fin.elim0 pair.1.1)]
  simp [basisEvalGen_t, basisEvalGen_s]

theorem isOrderNO_nuST {S : ℕ} {β : ℝ} (D h : ℝ) (hβ0 : 0 ≤ β) (hβ : β < betaTilde S)
    (a b : ℕ) :
    isOrderNO (a + b : ℝ) (fun N ↦ if 1 ≤ N then nuST N S β D h a b else 0) := by
  have hord := isOrderNO_nuDisorderReplica_abs_prod (S := S) (n := 0) D h hβ0 hβ (stUpdate a b)
  rw [sum_stUpdate, Nat.cast_add] at hord
  refine (isOrderNO_congr fun N hN ↦ ?_).mp hord
  simp only [hN, ↓reduceIte, nuST_eq_basisProdEval]

/-- Integer-indexed joint moment tracker $g(x, y) = \nu(T^x S^y)$ extended by `0` on
`x < 0 ∨ y < 0` (`\label{thm: ST moments}`). -/
noncomputable def gSTSeq (S : ℕ) (β D h : ℝ) (N : ℕ) (xy : ℤ × ℤ) : ℝ :=
  if xy.1 < 0 ∨ xy.2 < 0 then 0 else nuST N S β D h xy.1.toNat xy.2.toNat

theorem gSTSeq_def (S : ℕ) (β D h : ℝ) (N : ℕ) (xy : ℤ × ℤ) :
    gSTSeq S β D h N xy =
      if xy.1 < 0 ∨ xy.2 < 0 then 0 else nuST N S β D h xy.1.toNat xy.2.toNat := by rfl

@[simp]
theorem gSTSeq_of_neg (S : ℕ) (β D h : ℝ) (N : ℕ) {x y : ℤ} (hneg : x < 0 ∨ y < 0) :
    gSTSeq S β D h N (x, y) = 0 := by simp [gSTSeq_def, hneg]

theorem gSTSeq_natCast (S : ℕ) (β D h : ℝ) (N a b : ℕ) :
    gSTSeq S β D h N (a, b) = nuST N S β D h a b := by
  simp [gSTSeq_def]

/-- Count of `.t` factors inside a subset `t` of a `BasisIdx 0` factor list. -/
def countT (factors : List (BasisIdx 0)) (t : Finset (Fin factors.length)) : ℕ :=
  (t.filter fun v ↦ factors.get v = .t).card

/-- Count of `.s` factors inside a subset `t` of a `BasisIdx 0` factor list. -/
def countS (factors : List (BasisIdx 0)) (t : Finset (Fin factors.length)) : ℕ :=
  (t.filter fun v ↦ factors.get v = .s).card

theorem countT_def (factors : List (BasisIdx 0)) (t : Finset (Fin factors.length)) :
    countT factors t = (t.filter fun v ↦ factors.get v = .t).card := by rfl

theorem countS_def (factors : List (BasisIdx 0)) (t : Finset (Fin factors.length)) :
    countS factors t = (t.filter fun v ↦ factors.get v = .s).card := by rfl

theorem basisIdx0_eq_t_or_s (idx : BasisIdx 0) : idx = .t ∨ idx = .s := by
  cases idx with
  | tkl pair => exact Fin.elim0 pair.1.1
  | tk k | sk k => exact Fin.elim0 k
  | t => exact Or.inl rfl
  | s => exact Or.inr rfl

theorem countT_add_countS (factors : List (BasisIdx 0)) (t : Finset (Fin factors.length)) :
    countT factors t + countS factors t = t.card := by
  rw [countT_def, countS_def, ← Finset.card_union_of_disjoint]
  · congr 1; ext v; simp only [Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨hv, _⟩ | ⟨hv, _⟩) <;> exact hv
    · intro hv
      rcases basisIdx0_eq_t_or_s (factors.get v) with h0 | h0
      · exact Or.inl ⟨hv, h0⟩
      · exact Or.inr ⟨hv, h0⟩
  · exact Finset.disjoint_left.mpr fun v hv1 hv2 ↦ by
      have h1 := (Finset.mem_filter.mp hv1).2; have h2 := (Finset.mem_filter.mp hv2).2
      rw [h1] at h2; cases h2

theorem evalProd_st_eq {N S : ℕ} (β D h : ℝ) (factors : List (BasisIdx 0))
    (t : Finset (Fin factors.length)) (g : Disorder N) (σ : Fin 0 → Config N S) :
    evalProd β D h factors t g σ =
      basisTGen (S := S) β D h (fixedPointQ S β D h) g ^ countT factors t *
        basisSGen (S := S) β D h (fixedPointP S β D h) g ^ countS factors t := by
  rw [evalProd_def, countT_def, countS_def]
  rw [← Finset.prod_filter_mul_prod_filter_not t (fun v ↦ factors.get v = .t)]
  have h1 : (∏ v ∈ t.filter (fun v ↦ factors.get v = .t),
      basisEvalGen β D h (fixedPointP S β D h) (fixedPointQ S β D h) (factors.get v) g σ) =
      basisTGen (S := S) β D h (fixedPointQ S β D h) g ^
        (t.filter fun v ↦ factors.get v = .t).card := by
    rw [Finset.prod_congr rfl fun v hv ↦ by rw [(Finset.mem_filter.mp hv).2, basisEvalGen_t],
      Finset.prod_const]
  have hf : t.filter (fun v ↦ ¬factors.get v = .t) = t.filter (fun v ↦ factors.get v = .s) := by
    ext v; simp only [Finset.mem_filter]
    exact ⟨fun ⟨hv, hnt⟩ ↦ ⟨hv, (basisIdx0_eq_t_or_s (factors.get v)).resolve_left hnt⟩,
      fun ⟨hv, hs⟩ ↦ ⟨hv, by rw [hs]; simp⟩⟩
  have h2 : (∏ v ∈ t.filter (fun v ↦ ¬factors.get v = .t),
      basisEvalGen β D h (fixedPointP S β D h) (fixedPointQ S β D h) (factors.get v) g σ) =
      basisSGen (S := S) β D h (fixedPointP S β D h) g ^
        (t.filter fun v ↦ factors.get v = .s).card := by
    rw [hf, Finset.prod_congr rfl fun v hv ↦ by rw [(Finset.mem_filter.mp hv).2, basisEvalGen_s],
      Finset.prod_const]
  rw [h1, h2]

theorem nuDisorderReplica_evalProd_st_eq {N S : ℕ} (β D h : ℝ) (factors : List (BasisIdx 0))
    (t : Finset (Fin factors.length)) :
    nuDisorderReplica (N := N) (S := S) β D h (evalProd β D h factors t) =
      nuST N S β D h (countT factors t) (countS factors t) := by
  rw [nuST_def, nuDisorderReplica_def, nuDisorderReplica_def]
  refine integral_congr_ae (Eventually.of_forall fun g ↦ ?_)
  exact congrArg (quenchedExpect β D h g) (funext fun σ ↦ evalProd_st_eq β D h factors t g σ)

/-! ### 2. Peeled Gaussian Moments on `(T, S)` Monomials -/

private lemma tkl_fin2_eq (pair : {p : Fin 2 × Fin 2 // p.1 < p.2}) :
    pair = ⟨(0, 1), by decide⟩ := by
  rcases pair with ⟨⟨a, b⟩, hab⟩
  have ha : a = 0 := by fin_cases a <;> fin_cases b <;> simp_all
  have hb : b = 1 := by fin_cases a <;> fin_cases b <;> simp_all
  subst ha hb; rfl

private lemma basisIdx2_sum (m : BasisIdx 2 → ℕ) :
    (∑ idx : BasisIdx 2, m idx) =
      m (.tkl ⟨(0, 1), by decide⟩) + m (.tk 0) + m (.tk 1) +
        m .t + m (.sk 0) + m (.sk 1) + m .s := by
  classical
  let pair₀ : {p : Fin 2 × Fin 2 // p.1 < p.2} := ⟨(0, 1), by decide⟩
  let e : BasisIdx 2 ≃ {p : Fin 2 × Fin 2 // p.1 < p.2} ⊕ Fin 2 ⊕ Unit ⊕ Fin 2 ⊕ Unit :=
    { toFun := fun
        | .tkl p => Sum.inl p
        | .tk k => Sum.inr (Sum.inl k)
        | .t => Sum.inr (Sum.inr (Sum.inl ()))
        | .sk k => Sum.inr (Sum.inr (Sum.inr (Sum.inl k)))
        | .s => Sum.inr (Sum.inr (Sum.inr (Sum.inr ())))
      invFun := fun
        | Sum.inl p => .tkl p
        | Sum.inr (Sum.inl k) => .tk k
        | Sum.inr (Sum.inr (Sum.inl ())) => .t
        | Sum.inr (Sum.inr (Sum.inr (Sum.inl k))) => .sk k
        | Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))) => .s
      left_inv x := by cases x <;> rfl
      right_inv x := by rcases x with p | k | ⟨⟩ | k | ⟨⟩ <;> rfl }
  rw [← Equiv.sum_comp e.symm m]
  simp only [Fintype.sum_sum_type, Fintype.sum_unique, e, Equiv.coe_fn_symm_mk]
  have htkl : (∑ pair : {p : Fin 2 × Fin 2 // p.1 < p.2}, m (.tkl pair)) = m (.tkl pair₀) :=
    Finset.sum_eq_single pair₀ (fun q _ hq ↦ absurd (tkl_fin2_eq q) hq)
      (fun hmem ↦ False.elim (hmem (Finset.mem_univ _)))
  rw [htkl, Fin.sum_univ_two, Fin.sum_univ_two]; ring

lemma peel_tkl_single_st {S : ℕ} {β : ℝ} (D h : ℝ) (hβ0 : 0 ≤ β) (hβ : β < betaTilde S)
    (cT0 cS0 cT1 cS1 a b : ℕ) :
    isOrderNO ((cT0 + cS0 + cT1 + cS1 + a + b : ℕ) + 2 : ℝ) (fun N ↦
      if 1 ≤ N then
        nuDisorderReplica (N := N) (S := S) β D h (fun g (σ : Fin 2 → Config N S) ↦
          basisTkl β D h 0 1 g σ *
            basisTk β D h 0 g σ ^ cT0 * basisSl β D h 0 g σ ^ cS0 *
            basisTk β D h 1 g σ ^ cT1 * basisSl β D h 1 g σ ^ cS1 *
            basisTGen (S := S) β D h (fixedPointQ S β D h) g ^ a *
            basisSGen (S := S) β D h (fixedPointP S β D h) g ^ b)
      else 0) := by
  let pair₀ : {p : Fin 2 × Fin 2 // p.1 < p.2} := ⟨(0, 1), by decide⟩
  let m : BasisIdx 2 → ℕ := fun
    | .tkl _ => 1
    | .tk k => if k = 0 then cT0 else cT1
    | .sk k => if k = 0 then cS0 else cS1
    | .t => a
    | .s => b
  have hm_sum : (∑ idx : BasisIdx 2, m idx) = cT0 + cS0 + cT1 + cS1 + a + b + 1 := by
    rw [basisIdx2_sum m]; simp [m]; ring
  have hp := peel_one_tkl_pair (S := S) (n := 2) D h hβ0 hβ m pair₀
  rw [hm_sum, show ((cT0 + cS0 + cT1 + cS1 + a + b + 1 : ℕ) : ℝ) + 1 =
    ((cT0 + cS0 + cT1 + cS1 + a + b : ℕ) : ℝ) + 2 from by push_cast; ring] at hp
  refine (isOrderNO_congr fun N hN ↦ ?_).mp hp
  simp only [hN, ↓reduceIte, m, Nat.cast_one, stdGaussianMoment_one, zero_mul, sub_zero]
  congr 1; ext g σ
  rw [basisProdEval_def, prod_basisIdx_split]
  have htkl : (∏ pair : {p : Fin 2 × Fin 2 // p.1 < p.2},
      basisEvalGen β D h (fixedPointP S β D h) (fixedPointQ S β D h) (.tkl pair) g σ ^ 1) =
      basisTkl β D h 0 1 g σ := by
    rw [Finset.prod_eq_single pair₀ (fun q _ hq ↦ absurd (tkl_fin2_eq q) hq)
      (fun hmem ↦ False.elim (hmem (Finset.mem_univ _)))]
    simp [pair₀, basisEvalGen_tkl]
  rw [htkl, Fin.prod_univ_two, Fin.prod_univ_two]
  simp only [Fin.isValue, ↓reduceIte, one_ne_zero, basisEvalGen_tk, basisEvalGen_sk,
    basisEvalGen_t, basisEvalGen_s]
  ring

lemma peel_tkl_sq_st {S : ℕ} {β : ℝ} (D h : ℝ) (hβ0 : 0 ≤ β) (hβ : β < betaTilde S)
    (a b : ℕ) :
    isOrderNO ((a + b : ℕ) + 3 : ℝ) (fun N ↦
      if 1 ≤ N then
        nuDisorderReplica (N := N) (S := S) β D h (fun g (σ : Fin 2 → Config N S) ↦
          basisTkl β D h 0 1 g σ ^ 2 *
            basisTGen (S := S) β D h (fixedPointQ S β D h) g ^ a *
            basisSGen (S := S) β D h (fixedPointP S β D h) g ^ b) -
          scaledVarA2 N S β D h * nuST N S β D h a b
      else 0) := by
  let pair₀ : {p : Fin 2 × Fin 2 // p.1 < p.2} := ⟨(0, 1), by decide⟩
  let m : BasisIdx 2 → ℕ := fun
    | .tkl _ => 2 | .t => a | .s => b | _ => 0
  have hm_sum : (∑ idx : BasisIdx 2, m idx) = a + b + 2 := by
    rw [basisIdx2_sum m]; simp [m]; ring
  have hp := peel_one_tkl_pair (S := S) (n := 2) D h hβ0 hβ m pair₀
  rw [hm_sum, show ((a + b + 2 : ℕ) : ℝ) + 1 = ((a + b : ℕ) : ℝ) + 3 from by push_cast; ring] at hp
  have hva2 : ∀ N, 0 ≤ scaledVarA2 N S β D h := fun N ↦ by
    rw [scaledVarA2_def, varA2_def]
    have hm3 : 1 - β ^ 2 * constA S β D h = constM3 S β D h := by
      rw [constM3_def, ← constA_eq_constF_sub_constG]
    rw [hm3]
    exact div_nonneg (div_nonneg (constA_nonneg S β D h) (constM3_pos S D h hβ0 hβ).le)
      (Nat.cast_nonneg N)
  refine (isOrderNO_congr fun N hN ↦ ?_).mp hp
  simp only [hN, ↓reduceIte, m]
  rw [show ((2 : ℕ) : ℤ) = 2 from rfl, stdGaussianMoment_two, one_mul, Real.sq_sqrt (hva2 N)]
  have hL : nuDisorderReplica (N := N) (S := S) β D h
      (basisProdEval β D h (fixedPointP S β D h) (fixedPointQ S β D h) m) =
      nuDisorderReplica (N := N) (S := S) β D h (fun g (σ : Fin 2 → Config N S) ↦
        basisTkl β D h 0 1 g σ ^ 2 * basisTGen (S := S) β D h (fixedPointQ S β D h) g ^ a *
          basisSGen (S := S) β D h (fixedPointP S β D h) g ^ b) := by
    congr 1; ext g σ; rw [basisProdEval_def, prod_basisIdx_split]
    have htkl : (∏ pair : {p : Fin 2 × Fin 2 // p.1 < p.2},
        basisEvalGen β D h (fixedPointP S β D h) (fixedPointQ S β D h) (.tkl pair) g σ ^ 2) =
        basisTkl β D h 0 1 g σ ^ 2 := by
      rw [Finset.prod_eq_single pair₀ (fun q _ hq ↦ absurd (tkl_fin2_eq q) hq)
        (fun hmem ↦ False.elim (hmem (Finset.mem_univ _)))]
      simp [pair₀, basisEvalGen_tkl]
    rw [htkl, Fin.prod_univ_two, Fin.prod_univ_two]
    simp [m, basisEvalGen_t, basisEvalGen_s]
  have hR : nuDisorderReplica (N := N) (S := S) β D h
      (basisProdEval β D h (fixedPointP S β D h) (fixedPointQ S β D h)
        (Function.update m (.tkl pair₀) 0)) = nuST N S β D h a b := by
    rw [nuST_eq_nuDisorderReplica_const (n := 2)]
    congr 1; ext g σ
    rw [basisProdEval_nonTkl β D h _ _ fun pair ↦ by rw [tkl_fin2_eq pair, Function.update_self]]
    simp [m, basisEvalGen_t, basisEvalGen_s]
  rw [hL, hR]

lemma peel_tkSk_fin1_st {S : ℕ} {β : ℝ} (D h : ℝ) (hβ0 : 0 ≤ β) (hβ : β < betaTilde S)
    (cT cS a b : ℕ) :
    isOrderNO ((cT + cS + a + b : ℕ) + 1 : ℝ) (fun N ↦
      if 1 ≤ N then
        nuDisorderReplica (N := N) (S := S) β D h (fun g (σ : Fin 1 → Config N S) ↦
          basisTk β D h 0 g σ ^ cT * basisSl β D h 0 g σ ^ cS *
            basisTGen (S := S) β D h (fixedPointQ S β D h) g ^ a *
            basisSGen (S := S) β D h (fixedPointP S β D h) g ^ b) -
          bivarGaussianMoment ((1 / (N : ℝ)) • sigma1Matrix S β D h) (cT, cS) *
            nuST N S β D h a b
      else 0) := by
  let m : BasisIdx 1 → ℕ := fun
    | .tk _ => cT | .sk _ => cS | .t => a | .s => b | .tkl _ => 0
  have hm_sum : (∑ idx : BasisIdx 1, m idx) = cT + cS + a + b := by
    classical
    let e : BasisIdx 1 ≃ {p : Fin 1 × Fin 1 // p.1 < p.2} ⊕ Fin 1 ⊕ Unit ⊕ Fin 1 ⊕ Unit :=
      { toFun := fun
          | .tkl p => Sum.inl p
          | .tk k => Sum.inr (Sum.inl k)
          | .t => Sum.inr (Sum.inr (Sum.inl ()))
          | .sk k => Sum.inr (Sum.inr (Sum.inr (Sum.inl k)))
          | .s => Sum.inr (Sum.inr (Sum.inr (Sum.inr ())))
        invFun := fun
          | Sum.inl p => .tkl p
          | Sum.inr (Sum.inl k) => .tk k
          | Sum.inr (Sum.inr (Sum.inl ())) => .t
          | Sum.inr (Sum.inr (Sum.inr (Sum.inl k))) => .sk k
          | Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))) => .s
        left_inv x := by cases x <;> rfl
        right_inv x := by rcases x with p | k | ⟨⟩ | k | ⟨⟩ <;> rfl }
    rw [← Equiv.sum_comp e.symm m]
    simp [Fintype.sum_sum_type, e, m, show (∑ _ : {p : Fin 1 × Fin 1 // p.1 < p.2}, (0 : ℕ)) = 0
      from Finset.sum_const_zero]
    ring
  have hp := thm_peel_off_TkSk (S := S) (n := 1) D h hβ0 hβ m (fun _ ↦ rfl)
  rw [hm_sum] at hp
  refine (isOrderNO_congr fun N hN ↦ ?_).mp hp
  simp only [hN, ↓reduceIte, Fin.prod_univ_one]
  have hL : nuDisorderReplica (N := N) (S := S) β D h (fun g (σ : Fin 1 → Config N S) ↦
        ∏ idx : BasisIdx 1, basisEvalGen β D h (fixedPointP S β D h) (fixedPointQ S β D h)
          idx g σ ^ m idx) =
      nuDisorderReplica (N := N) (S := S) β D h (fun g (σ : Fin 1 → Config N S) ↦
        basisTk β D h 0 g σ ^ cT * basisSl β D h 0 g σ ^ cS *
          basisTGen (S := S) β D h (fixedPointQ S β D h) g ^ a *
          basisSGen (S := S) β D h (fixedPointP S β D h) g ^ b) := by
    congr 1; ext g σ; rw [← basisProdEval_def, basisProdEval_nonTkl β D h _ _ (fun _ ↦ rfl)]
    simp [m, basisEvalGen_tk, basisEvalGen_sk, basisEvalGen_t, basisEvalGen_s]
  have hR : nuDisorderReplica (N := N) (S := S) β D h (fun g (σ : Fin 1 → Config N S) ↦
        basisEvalGen β D h (fixedPointP S β D h) (fixedPointQ S β D h) .t g σ ^ m .t *
          basisEvalGen β D h (fixedPointP S β D h) (fixedPointQ S β D h) .s g σ ^ m .s) =
      nuST N S β D h a b := by
    rw [nuST_eq_nuDisorderReplica_const (n := 1)]
    simp [m, basisEvalGen_t, basisEvalGen_s]
  rw [hL, hR]

lemma peel_tkSk_fin2_st {S : ℕ} {β : ℝ} (D h : ℝ) (hβ0 : 0 ≤ β) (hβ : β < betaTilde S)
    (cT0 cS0 cT1 cS1 a b : ℕ) :
    isOrderNO ((cT0 + cS0 + cT1 + cS1 + a + b : ℕ) + 1 : ℝ) (fun N ↦
      if 1 ≤ N then
        nuDisorderReplica (N := N) (S := S) β D h (fun g (σ : Fin 2 → Config N S) ↦
          basisTk β D h 0 g σ ^ cT0 * basisSl β D h 0 g σ ^ cS0 *
            basisTk β D h 1 g σ ^ cT1 * basisSl β D h 1 g σ ^ cS1 *
            basisTGen (S := S) β D h (fixedPointQ S β D h) g ^ a *
            basisSGen (S := S) β D h (fixedPointP S β D h) g ^ b) -
          bivarGaussianMoment ((1 / (N : ℝ)) • sigma1Matrix S β D h) (cT0, cS0) *
            bivarGaussianMoment ((1 / (N : ℝ)) • sigma1Matrix S β D h) (cT1, cS1) *
            nuST N S β D h a b
      else 0) := by
  let m : BasisIdx 2 → ℕ := fun
    | .tk k => if k = 0 then cT0 else cT1
    | .sk k => if k = 0 then cS0 else cS1
    | .t => a
    | .s => b
    | .tkl _ => 0
  have hm_sum : (∑ idx : BasisIdx 2, m idx) = cT0 + cS0 + cT1 + cS1 + a + b := by
    rw [basisIdx2_sum m]; simp [m]; ring
  have hp := thm_peel_off_TkSk (S := S) (n := 2) D h hβ0 hβ m (fun _ ↦ rfl)
  rw [hm_sum] at hp
  refine (isOrderNO_congr fun N hN ↦ ?_).mp hp
  simp only [hN, ↓reduceIte, Fin.prod_univ_two, Fin.isValue]
  have hL : nuDisorderReplica (N := N) (S := S) β D h (fun g (σ : Fin 2 → Config N S) ↦
        ∏ idx : BasisIdx 2, basisEvalGen β D h (fixedPointP S β D h) (fixedPointQ S β D h)
          idx g σ ^ m idx) =
      nuDisorderReplica (N := N) (S := S) β D h (fun g (σ : Fin 2 → Config N S) ↦
        basisTk β D h 0 g σ ^ cT0 * basisSl β D h 0 g σ ^ cS0 *
          basisTk β D h 1 g σ ^ cT1 * basisSl β D h 1 g σ ^ cS1 *
          basisTGen (S := S) β D h (fixedPointQ S β D h) g ^ a *
          basisSGen (S := S) β D h (fixedPointP S β D h) g ^ b) := by
    congr 1; ext g σ; rw [← basisProdEval_def, basisProdEval_nonTkl β D h _ _ (fun _ ↦ rfl)]
    simp only [m, Fin.prod_univ_two, Fin.isValue, ↓reduceIte, one_ne_zero, basisEvalGen_tk,
      basisEvalGen_sk, basisEvalGen_t, basisEvalGen_s]
    ring
  have hR : nuDisorderReplica (N := N) (S := S) β D h (fun g (σ : Fin 2 → Config N S) ↦
        basisEvalGen β D h (fixedPointP S β D h) (fixedPointQ S β D h) .t g σ ^ m .t *
          basisEvalGen β D h (fixedPointP S β D h) (fixedPointQ S β D h) .s g σ ^ m .s) =
      nuST N S β D h a b := by
    rw [nuST_eq_nuDisorderReplica_const (n := 2)]
    simp [m, basisEvalGen_t, basisEvalGen_s]
  rw [hL, hR]; simp [m]

lemma bivarGaussianMoment_one_div_sigma1 {S : ℕ} {β : ℝ} (D h : ℝ)
    (hβ0 : 0 ≤ β) (hβ : β < betaTilde S) (N : ℕ) (hN : 1 ≤ N) :
    bivarGaussianMoment ((1 / (N : ℝ)) • sigma1Matrix S β D h) (2, 0) = scaledVarA1 N S β D h ∧
    bivarGaussianMoment ((1 / (N : ℝ)) • sigma1Matrix S β D h) (0, 2) = scaledVarB1 N S β D h ∧
    bivarGaussianMoment ((1 / (N : ℝ)) • sigma1Matrix S β D h) (1, 1) = scaledCovC1 N S β D h := by
  have hS : ((1 / (N : ℝ)) • sigma1Matrix S β D h).PosSemidef :=
    (posSemidef_sigma1Matrix S D h hβ0 hβ).smul (by positivity)
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  refine ⟨?_, ?_, ?_⟩
  · rw [bivarGaussianMoment_two_zero hS, Matrix.smul_apply, smul_eq_mul,
      show sigma1Matrix S β D h 0 0 = varA1 S β D h from by rw [sigma1Matrix_def]; rfl,
      scaledVarA1_def]; ring
  · rw [bivarGaussianMoment_zero_two hS, Matrix.smul_apply, smul_eq_mul,
      show sigma1Matrix S β D h 1 1 = varB1 S β D h from by rw [sigma1Matrix_def]; rfl,
      scaledVarB1_def]; ring
  · rw [bivarGaussianMoment_one_one hS, Matrix.smul_apply, smul_eq_mul,
      show sigma1Matrix S β D h 0 1 = covC1 S β D h from by rw [sigma1Matrix_def]; rfl,
      scaledCovC1_def]; ring

/-! ### 3. Quenched Replica Splitting and Target Intersection Correction -/

/-- For `x ≠ y` and any observable `Ψ` independent of replica `y`, replacing `overlap x y - q` by
`basisTk x + basisTGen q` preserves `quenchedExpect`. -/
lemma quenchedExpect_overlap_sub_q_mul_of_indep_right {N S n : ℕ} (β D h q : ℝ)
    (g : Disorder N) {x y : Fin n} (hxy : x ≠ y) (Ψ : (Fin n → Config N S) → ℝ)
    (hΨ : ∀ σ τ : Fin n → Config N S, (∀ r ≠ y, σ r = τ r) → Ψ σ = Ψ τ) :
    quenchedExpect β D h g (fun σ ↦ (overlap x y σ - q) * Ψ σ) =
      quenchedExpect β D h g (fun σ ↦ (basisTk β D h x g σ + basisTGen (S := S) β D h q g) *
        Ψ σ) := by
  have hdiff : (fun σ : Fin n → Config N S ↦ (overlap x y σ - q) * Ψ σ -
      (basisTk β D h x g σ + basisTGen (S := S) β D h q g) * Ψ σ) =
      fun σ ↦ (∑ i : Fin N, (Spin.toReal (σ y i) - quenchedSiteMean (S := S) β D h g i) *
        (Spin.toReal (σ x i) * Ψ σ)) / (N : ℝ) := by
    ext σ; rw [overlap_def, basisTk_def, basisTGen_def]
    have hsum : (∑ i : Fin N, (Spin.toReal (σ y i) - quenchedSiteMean (S := S) β D h g i) *
        (Spin.toReal (σ x i) * Ψ σ)) =
        (∑ i : Fin N, Spin.toReal (σ x i) * Spin.toReal (σ y i)) * Ψ σ -
          (∑ i : Fin N, (Spin.toReal (σ x i) - quenchedSiteMean (S := S) β D h g i) *
            quenchedSiteMean (S := S) β D h g i) * Ψ σ -
          (∑ i : Fin N, (quenchedSiteMean (S := S) β D h g i) ^ 2) * Ψ σ := by
      simp_rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hsum]; ring
  have h0 : quenchedExpect β D h g (fun σ : Fin n → Config N S ↦ (overlap x y σ - q) * Ψ σ -
      (basisTk β D h x g σ + basisTGen (S := S) β D h q g) * Ψ σ) = 0 := by
    rw [hdiff, quenchedExpect_div_const, quenchedExpect_finset_sum, Finset.sum_eq_zero, zero_div]
    exact fun i _ ↦ quenchedExpect_single_site_sub_mean_mul β D h g y i _ fun σ τ hst ↦ by
      rw [hst x hxy, hΨ σ τ hst]
  rw [quenchedExpect_sub] at h0; linarith

/-- Whether replica `z : Fin K` actively appears in the `U_w` factor `w : Fin factors.length`
under embedding `emb : Fin (0 + 2 * factors.length) ↪ Fin K`. Note `.s` factors only use
`emb (freshR1 0 _ w)`. -/
def factorHits (factors : List (BasisIdx 0)) {K : ℕ}
    (emb : Fin (0 + 2 * factors.length) ↪ Fin K) (w : Fin factors.length) (z : Fin K) : Prop :=
  match factors.get w with
  | .t => z = emb (freshR1 0 factors.length w) ∨ z = emb (freshR2 0 factors.length w)
  | .s => z = emb (freshR1 0 factors.length w)
  | .tkl pair => Fin.elim0 pair.1.1
  | .tk k | .sk k => Fin.elim0 k

theorem factorHits_def (factors : List (BasisIdx 0)) {K : ℕ}
    (emb : Fin (0 + 2 * factors.length) ↪ Fin K) (w : Fin factors.length) (z : Fin K) :
    factorHits factors emb w z = match factors.get w with
      | .t => z = emb (freshR1 0 factors.length w) ∨ z = emb (freshR2 0 factors.length w)
      | .s => z = emb (freshR1 0 factors.length w)
      | .tkl pair => Fin.elim0 pair.1.1
      | .tk k | .sk k => Fin.elim0 k := by rfl

instance instDecidableFactorHits (factors : List (BasisIdx 0)) {K : ℕ}
    (emb : Fin (0 + 2 * factors.length) ↪ Fin K) (w : Fin factors.length) (z : Fin K) :
    Decidable (factorHits factors emb w z) := by
  rw [factorHits_def]
  cases hfw : factors.get w with
  | t => exact inferInstance
  | s => exact inferInstance
  | tkl pair => exact Fin.elim0 pair.1.1
  | tk k | sk k => exact Fin.elim0 k

lemma factorHits_eq_of_eq {factors : List (BasisIdx 0)} {K : ℕ}
    {emb : Fin (0 + 2 * factors.length) ↪ Fin K} {w₁ w₂ : Fin factors.length} {z : Fin K}
    (h1 : factorHits factors emb w₁ z) (h2 : factorHits factors emb w₂ z) : w₁ = w₂ := by
  rcases h1w : factors.get w₁ with pair | k | _ | k | _
  · exact Fin.elim0 pair.1.1
  · exact Fin.elim0 k
  · simp only [factorHits_def, h1w] at h1
    rcases h2w : factors.get w₂ with pair | k | _ | k | _
    · exact Fin.elim0 pair.1.1
    · exact Fin.elim0 k
    · simp only [factorHits_def, h2w] at h2
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
      exacts [freshR1_inj (emb.injective (h1.symm.trans h2)),
        False.elim (freshR1_ne_freshR2 _ _ (emb.injective (h1.symm.trans h2))),
        False.elim (freshR1_ne_freshR2 _ _ (emb.injective (h2.symm.trans h1))),
        freshR2_inj (emb.injective (h1.symm.trans h2))]
    · exact Fin.elim0 k
    · simp only [factorHits_def, h2w] at h2
      rcases h1 with h1 | h1
      exacts [freshR1_inj (emb.injective (h1.symm.trans h2)),
        False.elim (freshR1_ne_freshR2 _ _ (emb.injective (h2.symm.trans h1)))]
  · exact Fin.elim0 k
  · simp only [factorHits_def, h1w] at h1
    rcases h2w : factors.get w₂ with pair | k | _ | k | _
    · exact Fin.elim0 pair.1.1
    · exact Fin.elim0 k
    · simp only [factorHits_def, h2w] at h2
      rcases h2 with h2 | h2
      exacts [freshR1_inj (emb.injective (h1.symm.trans h2)),
        False.elim (freshR1_ne_freshR2 _ _ (emb.injective (h1.symm.trans h2)))]
    · exact Fin.elim0 k
    · simp only [factorHits_def, h2w] at h2
      exact freshR1_inj (emb.injective (h1.symm.trans h2))

lemma factorHits_mem_pair {factors : List (BasisIdx 0)} {K : ℕ}
    {emb : Fin (0 + 2 * factors.length) ↪ Fin K} {w : Fin factors.length} {z : Fin K}
    (h : factorHits factors emb w z) :
    z = emb (freshR1 0 factors.length w) ∨ z = emb (freshR2 0 factors.length w) := by
  rw [factorHits_def] at h
  rcases hfw : factors.get w with pair | k | _ | k | _
  · exact Fin.elim0 pair.1.1
  · exact Fin.elim0 k
  · simp only [hfw] at h; exact h
  · exact Fin.elim0 k
  · simp only [hfw] at h; exact Or.inl h

lemma basisOverlapFactor_st_indep {N S : ℕ} (p q : ℝ) (factors : List (BasisIdx 0))
    {K : ℕ} (emb : Fin (0 + 2 * factors.length) ↪ Fin K) (v w : Fin factors.length)
    (hvw : v ≠ w) {r : Fin K}
    (hr : r = emb (freshR1 0 factors.length v) ∨ r = emb (freshR2 0 factors.length v))
    (σ τ : Fin K → Config N S) (hst : ∀ j ≠ r, σ j = τ j) :
    basisOverlapFactor p q (freshEmb 0 factors.length) (factors.get w)
        (freshR1 0 factors.length w) (freshR2 0 factors.length w) (σ ∘ emb) =
      basisOverlapFactor p q (freshEmb 0 factors.length) (factors.get w)
        (freshR1 0 factors.length w) (freshR2 0 factors.length w) (τ ∘ emb) := by
  have hr1 : emb (freshR1 0 factors.length w) ≠ r := by
    rcases hr with rfl | rfl
    · exact emb.injective.ne fun h0 ↦ hvw (freshR1_inj h0).symm
    · exact emb.injective.ne (freshR1_ne_freshR2 w v)
  have hr2 : emb (freshR2 0 factors.length w) ≠ r := by
    rcases hr with rfl | rfl
    · exact emb.injective.ne (freshR1_ne_freshR2 v w).symm
    · exact emb.injective.ne fun h0 ↦ hvw (freshR2_inj h0).symm
  exact basisOverlapFactor_eq_of_comp p q _ (factors.get w) (σ ∘ emb) (τ ∘ emb)
    (hst _ hr1) (hst _ hr2) fun k ↦ Fin.elim0 k

lemma quenchedExpect_prod_st_split {N S : ℕ} (β D h : ℝ) (g : Disorder N)
    (factors : List (BasisIdx 0)) {K : ℕ} (emb : Fin (0 + 2 * factors.length) ↪ Fin K)
    (t hit : Finset (Fin factors.length)) (hsub : hit ⊆ t)
    (Φ : (Fin K → Config N S) → ℝ)
    (hΦ : ∀ v ∈ t \ hit, ∀ r : Fin K, factorHits factors emb v r →
      ∀ σ τ : Fin K → Config N S, (∀ j ≠ r, σ j = τ j) → Φ σ = Φ τ) :
    let p := fixedPointP S β D h; let q := fixedPointQ S β D h
    let e := freshEmb 0 factors.length
    let r₁ := freshR1 0 factors.length; let r₂ := freshR2 0 factors.length
    quenchedExpect β D h g (fun σ : Fin K → Config N S ↦
        Φ σ * ∏ v ∈ t, basisOverlapFactor p q e (factors.get v) (r₁ v) (r₂ v) (σ ∘ emb)) =
      basisTGen (S := S) β D h q g ^ countT factors (t \ hit) *
        basisSGen (S := S) β D h p g ^ countS factors (t \ hit) *
        quenchedExpect β D h g (fun σ : Fin K → Config N S ↦
          Φ σ * ∏ v ∈ hit, basisOverlapFactor p q e (factors.get v) (r₁ v) (r₂ v) (σ ∘ emb)) := by
  classical
  dsimp only
  let p := fixedPointP S β D h; let q := fixedPointQ S β D h
  let L := factors.length; let e := freshEmb 0 L; let r₁ := freshR1 0 L; let r₂ := freshR2 0 L
  have hind : ∀ u : Finset (Fin L), u ⊆ t \ hit →
      quenchedExpect β D h g (fun σ : Fin K → Config N S ↦
          Φ σ * ∏ v ∈ t, basisOverlapFactor p q e (factors.get v) (r₁ v) (r₂ v) (σ ∘ emb)) =
        basisTGen (S := S) β D h q g ^ countT factors u *
          basisSGen (S := S) β D h p g ^ countS factors u *
          quenchedExpect β D h g (fun σ : Fin K → Config N S ↦ Φ σ *
            ∏ v ∈ t \ u, basisOverlapFactor p q e (factors.get v) (r₁ v) (r₂ v) (σ ∘ emb)) := by
    intro u
    induction u using Finset.induction_on with
    | empty =>
      intro _; simp [countT, countS]
    | @insert v₀ u hv₀ ih =>
      intro hu
      have hv₀_mem : v₀ ∈ t \ hit := hu (Finset.mem_insert_self _ _)
      have hu_sub : u ⊆ t \ hit := Finset.Subset.trans (Finset.subset_insert _ _) hu
      have htu : t \ u = insert v₀ (t \ insert v₀ u) := by
        ext v; simp only [Finset.mem_sdiff, Finset.mem_insert]
        constructor
        · rintro ⟨hvt, hvu⟩; by_cases hv0 : v = v₀
          · exact Or.inl hv0
          · exact Or.inr ⟨hvt, not_or.mpr ⟨hv0, hvu⟩⟩
        · rintro (rfl | ⟨hvt, hvu⟩)
          · exact ⟨(Finset.mem_sdiff.mp hv₀_mem).1, hv₀⟩
          · exact ⟨hvt, fun h ↦ hvu (Or.inr h)⟩
      have hv₀_nmem : v₀ ∉ t \ insert v₀ u := by simp
      let Ψ : (Fin K → Config N S) → ℝ := fun σ ↦
        Φ σ * ∏ v ∈ t \ insert v₀ u, basisOverlapFactor p q e (factors.get v) (r₁ v) (r₂ v)
          (σ ∘ emb)
      have hΨ : ∀ r : Fin K, factorHits factors emb v₀ r →
          ∀ σ τ : Fin K → Config N S, (∀ j ≠ r, σ j = τ j) → Ψ σ = Ψ τ :=
        fun r hr σ τ hst ↦ by
          dsimp only [Ψ]; rw [hΦ v₀ hv₀_mem r hr σ τ hst]
          congr 1; refine Finset.prod_congr rfl fun v hv ↦ ?_
          have hne : v₀ ≠ v := fun h0 ↦ hv₀_nmem (h0 ▸ hv)
          exact basisOverlapFactor_st_indep p q factors emb v₀ v hne
            (factorHits_mem_pair hr) σ τ hst
      have hcT : countT factors (insert v₀ u) =
          (if factors.get v₀ = .t then 1 else 0) + countT factors u := by
        rw [countT_def, countT_def, Finset.filter_insert]; split_ifs with ht
        · rw [Finset.card_insert_of_notMem (by simp [hv₀])]; ring
        · rw [zero_add]
      have hcS : countS factors (insert v₀ u) =
          (if factors.get v₀ = .s then 1 else 0) + countS factors u := by
        rw [countS_def, countS_def, Finset.filter_insert]; split_ifs with hs
        · rw [Finset.card_insert_of_notMem (by simp [hv₀])]; ring
        · rw [zero_add]
      rw [ih hu_sub, hcT, hcS]
      rcases hfv0 : factors.get v₀ with pair | k | _ | k | _
      · exact Fin.elim0 pair.1.1
      · exact Fin.elim0 k
      · have hL : (fun σ : Fin K → Config N S ↦
              Φ σ * ∏ v ∈ t \ u, basisOverlapFactor p q e (factors.get v) (r₁ v) (r₂ v)
                (σ ∘ emb)) = fun σ ↦ (overlap (emb (r₁ v₀)) (emb (r₂ v₀)) σ - q) * Ψ σ :=
            funext fun σ ↦ by
              rw [htu, Finset.prod_insert hv₀_nmem, hfv0]
              dsimp only [Ψ]; simp [basisOverlapFactor_t, overlap_def]; ring
        rw [hL, quenchedExpect_overlap_TGen_mul β D h q g
          (emb.injective.ne (freshR1_ne_freshR2 v₀ v₀)) Ψ
          (hΨ _ (by rw [factorHits_def, hfv0]; exact Or.inl rfl))
          (hΨ _ (by rw [factorHits_def, hfv0]; exact Or.inr rfl)),
          quenchedExpect_const_mul]
        simp only [↓reduceIte, show (BasisIdx.t : BasisIdx 0) ≠ .s from by simp, pow_add, pow_one]
        ring
      · exact Fin.elim0 k
      · have hL : (fun σ : Fin K → Config N S ↦
              Φ σ * ∏ v ∈ t \ u, basisOverlapFactor p q e (factors.get v) (r₁ v) (r₂ v)
                (σ ∘ emb)) = fun σ ↦ (overlap (emb (r₁ v₀)) (emb (r₁ v₀)) σ - p) * Ψ σ :=
            funext fun σ ↦ by
              rw [htu, Finset.prod_insert hv₀_nmem, hfv0]
              dsimp only [Ψ]; simp [basisOverlapFactor_s, overlap_def]; ring
        rw [hL, quenchedExpect_overlap_SGen_mul β D h p g (emb (r₁ v₀)) Ψ
          (hΨ _ (by rw [factorHits_def, hfv0])), quenchedExpect_const_mul]
        simp only [↓reduceIte, show (BasisIdx.s : BasisIdx 0) ≠ .t from by simp, pow_add, pow_one]
        ring
  have hfin := hind (t \ hit) (Finset.Subset.refl _)
  rw [Finset.sdiff_sdiff_eq_self hsub] at hfin
  exact hfin

/-- Target asymptotic expression for `nu0 ((R^-_{x, y} - targetOverlap x y) * ovMinusProd t)`
in Appendix A.3 (`\label{lem: T terms intersections}`, `\label{lem: S term intersections}`). -/
noncomputable def stInterCorrection (S : ℕ) (β D h : ℝ) (N : ℕ)
    (factors : List (BasisIdx 0)) {K : ℕ} (emb : Fin (0 + 2 * factors.length) ↪ Fin K)
    (x y : Fin K) (t : Finset (Fin factors.length)) : ℝ :=
  let cT := countT factors t; let cS := countS factors t
  let singleTerm : Fin factors.length → ℝ := fun u ↦
    if factors.get u = .t then scaledVarA1 N S β D h * nuST N S β D h (cT - 1) cS
    else scaledCovC1 N S β D h * nuST N S β D h cT (cS - 1)
  if x = y then
    nuST N S β D h cT (cS + 1) +
      ∑ u ∈ t.filter (fun w ↦ factorHits factors emb w x),
        if factors.get u = .t then scaledCovC1 N S β D h * nuST N S β D h (cT - 1) cS
        else scaledVarB1 N S β D h * nuST N S β D h cT (cS - 1)
  else if ∃ u ∈ t, factorHits factors emb u x ∧ factorHits factors emb u y then
    nuST N S β D h (cT + 1) cS +
      (scaledVarA2 N S β D h + 2 * scaledVarA1 N S β D h) * nuST N S β D h (cT - 1) cS
  else
    nuST N S β D h (cT + 1) cS +
      (∑ u ∈ t.filter (fun w ↦ factorHits factors emb w x), singleTerm u) +
      ∑ u ∈ t.filter (fun w ↦ factorHits factors emb w y), singleTerm u

theorem stInterCorrection_def (S : ℕ) (β D h : ℝ) (N : ℕ)
    (factors : List (BasisIdx 0)) {K : ℕ} (emb : Fin (0 + 2 * factors.length) ↪ Fin K)
    (x y : Fin K) (t : Finset (Fin factors.length)) :
    stInterCorrection S β D h N factors emb x y t =
      let cT := countT factors t; let cS := countS factors t
      let singleTerm : Fin factors.length → ℝ := fun u ↦
        if factors.get u = .t then scaledVarA1 N S β D h * nuST N S β D h (cT - 1) cS
        else scaledCovC1 N S β D h * nuST N S β D h cT (cS - 1)
      if x = y then
        nuST N S β D h cT (cS + 1) +
          ∑ u ∈ t.filter (fun w ↦ factorHits factors emb w x),
            if factors.get u = .t then scaledCovC1 N S β D h * nuST N S β D h (cT - 1) cS
            else scaledVarB1 N S β D h * nuST N S β D h cT (cS - 1)
      else if ∃ u ∈ t, factorHits factors emb u x ∧ factorHits factors emb u y then
        nuST N S β D h (cT + 1) cS +
          (scaledVarA2 N S β D h + 2 * scaledVarA1 N S β D h) * nuST N S β D h (cT - 1) cS
      else
        nuST N S β D h (cT + 1) cS +
          (∑ u ∈ t.filter (fun w ↦ factorHits factors emb w x), singleTerm u) +
          ∑ u ∈ t.filter (fun w ↦ factorHits factors emb w y), singleTerm u := by
  rfl

lemma countT_erase_of_t {factors : List (BasisIdx 0)} {t : Finset (Fin factors.length)}
    {u : Fin factors.length} (hu : u ∈ t) (hft : factors.get u = .t) :
    countT factors (t.erase u) = countT factors t - 1 ∧
      countS factors (t.erase u) = countS factors t := by
  rw [countT_def, countT_def, countS_def, countS_def]
  rw [show (t.erase u).filter (fun v ↦ factors.get v = .t) =
      (t.filter fun v ↦ factors.get v = .t).erase u from by
    ext v; simp only [Finset.mem_filter, Finset.mem_erase]; tauto,
    Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hu, hft⟩)]
  refine ⟨rfl, congrArg Finset.card (by
    ext v; simp only [Finset.mem_filter, Finset.mem_erase]
    exact ⟨fun ⟨⟨_, hv⟩, hs⟩ ↦ ⟨hv, hs⟩,
      fun ⟨hv, hs⟩ ↦ ⟨⟨fun huv ↦ False.elim (by rw [huv, hft] at hs; cases hs), hv⟩, hs⟩⟩)⟩

lemma countS_erase_of_s {factors : List (BasisIdx 0)} {t : Finset (Fin factors.length)}
    {u : Fin factors.length} (hu : u ∈ t) (hfs : factors.get u = .s) :
    countT factors (t.erase u) = countT factors t ∧
      countS factors (t.erase u) = countS factors t - 1 := by
  rw [countT_def, countT_def, countS_def, countS_def]
  rw [show (t.erase u).filter (fun v ↦ factors.get v = .s) =
      (t.filter fun v ↦ factors.get v = .s).erase u from by
    ext v; simp only [Finset.mem_filter, Finset.mem_erase]; tauto,
    Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hu, hfs⟩)]
  refine ⟨congrArg Finset.card (by
    ext v; simp only [Finset.mem_filter, Finset.mem_erase]
    exact ⟨fun ⟨⟨_, hv⟩, ht⟩ ↦ ⟨hv, ht⟩,
      fun ⟨hv, ht⟩ ↦ ⟨⟨fun huv ↦ False.elim (by rw [huv, hfs] at ht; cases ht), hv⟩, ht⟩⟩), rfl⟩

/-! ### 4. Fin-1 / Fin-2 Monomial Integrability and Peel-Off Wrappers -/

lemma emb2_inj {K : ℕ} {z₁ z₂ : Fin K} (hz : z₁ ≠ z₂) :
    Function.Injective ![z₁, z₂] := fun a b hab ↦ by
  fin_cases a <;> fin_cases b <;> simp_all

/-- Two-point replica embedding `Fin 2 ↪ Fin K` sending `0 ↦ z₁` and `1 ↦ z₂`. -/
def emb2 {K : ℕ} {z₁ z₂ : Fin K} (hz : z₁ ≠ z₂) : Fin 2 ↪ Fin K :=
  ⟨![z₁, z₂], emb2_inj hz⟩

@[simp]
theorem emb2_zero {K : ℕ} {z₁ z₂ : Fin K} (hz : z₁ ≠ z₂) : emb2 hz 0 = z₁ := by rfl

@[simp]
theorem emb2_one {K : ℕ} {z₁ z₂ : Fin K} (hz : z₁ ≠ z₂) : emb2 hz 1 = z₂ := by rfl

/-- Two-replica Talagrand basis monomial `T_{0,1}^{c01} T_0^{cT0} S_0^{cS0} T_1^{cT1} S_1^{cS1}
T^a S^b` used in `(T, S)` intersection peel-off reductions. -/
noncomputable def fin2Monom {N S : ℕ} (β D h : ℝ)
    (c01 cT0 cS0 cT1 cS1 a b : ℕ) (g : Disorder N) (σ : Fin 2 → Config N S) : ℝ :=
  basisTkl β D h 0 1 g σ ^ c01 *
    basisTk β D h 0 g σ ^ cT0 * basisSl β D h 0 g σ ^ cS0 *
    basisTk β D h 1 g σ ^ cT1 * basisSl β D h 1 g σ ^ cS1 *
    basisTGen (S := S) β D h (fixedPointQ S β D h) g ^ a *
    basisSGen (S := S) β D h (fixedPointP S β D h) g ^ b

theorem fin2Monom_def {N S : ℕ} (β D h : ℝ)
    (c01 cT0 cS0 cT1 cS1 a b : ℕ) (g : Disorder N) (σ : Fin 2 → Config N S) :
    fin2Monom (S := S) β D h c01 cT0 cS0 cT1 cS1 a b g σ =
      basisTkl β D h 0 1 g σ ^ c01 *
        basisTk β D h 0 g σ ^ cT0 * basisSl β D h 0 g σ ^ cS0 *
        basisTk β D h 1 g σ ^ cT1 * basisSl β D h 1 g σ ^ cS1 *
        basisTGen (S := S) β D h (fixedPointQ S β D h) g ^ a *
        basisSGen (S := S) β D h (fixedPointP S β D h) g ^ b := by rfl

lemma integrable_fin2Monom (N S : ℕ) (β D h : ℝ)
    (c01 cT0 cS0 cT1 cS1 a b : ℕ) :
    Integrable (fun g ↦ quenchedExpect β D h g
      (fin2Monom (S := S) β D h c01 cT0 cS0 cT1 cS1 a b g)) (disorderMeasure N) := by
  let p := fixedPointP S β D h; let q := fixedPointQ S β D h
  let pair₀ : {r : Fin 2 × Fin 2 // r.1 < r.2} := ⟨(0, 1), by decide⟩
  let C : ℝ := 4 * (S : ℝ) ^ 2 + |p| + |q|
  have hC0 : 0 ≤ C := by positivity
  refine integrable_quenchedExpect_of_bdd β D h ?_
    ⟨C ^ (c01 + cT0 + cS0 + cT1 + cS1 + a + b), fun g σ ↦ ?_⟩
  · intro σ
    have hc : ∀ idx : BasisIdx 2, Continuous (fun g ↦ basisEvalGen β D h p q idx g σ) :=
      fun idx ↦ continuous_basisEvalGen β D h p q idx σ
    have hc01 : Continuous (fun g ↦ basisTkl (N := N) (S := S) β D h 0 1 g σ) := by
      simpa [basisEvalGen_tkl, pair₀] using hc (.tkl pair₀)
    have hct0 : Continuous (fun g ↦ basisTk (N := N) (S := S) β D h 0 g σ) := by
      simpa [basisEvalGen_tk] using hc (.tk 0)
    have hcs0 : Continuous (fun g ↦ basisSl (N := N) (S := S) β D h 0 g σ) := by
      simpa [basisEvalGen_sk] using hc (.sk 0)
    have hct1 : Continuous (fun g ↦ basisTk (N := N) (S := S) β D h 1 g σ) := by
      simpa [basisEvalGen_tk] using hc (.tk 1)
    have hcs1 : Continuous (fun g ↦ basisSl (N := N) (S := S) β D h 1 g σ) := by
      simpa [basisEvalGen_sk] using hc (.sk 1)
    have hct : Continuous (fun g ↦ basisTGen (N := N) (S := S) β D h q g) := by
      simpa [basisEvalGen_t] using hc .t
    have hcs : Continuous (fun g ↦ basisSGen (N := N) (S := S) β D h p g) := by
      simpa [basisEvalGen_s] using hc .s
    simp only [fin2Monom_def]
    exact ((((((hc01.pow c01).mul (hct0.pow cT0)).mul (hcs0.pow cS0)).mul
      (hct1.pow cT1)).mul (hcs1.pow cS1)).mul (hct.pow a)).mul (hcs.pow b)
  · have hb : ∀ idx : BasisIdx 2, |basisEvalGen β D h p q idx g σ| ≤ C :=
      fun idx ↦ abs_basisEvalGen_le β D h p q idx g σ
    have h01 : |basisTkl β D h 0 1 g σ| ^ c01 ≤ C ^ c01 := pow_le_pow_left₀ (abs_nonneg _)
      (by simpa [basisEvalGen_tkl, pair₀] using hb (.tkl pair₀)) c01
    have ht0 : |basisTk β D h 0 g σ| ^ cT0 ≤ C ^ cT0 :=
      pow_le_pow_left₀ (abs_nonneg _) (by simpa [basisEvalGen_tk] using hb (.tk 0)) cT0
    have hs0 : |basisSl β D h 0 g σ| ^ cS0 ≤ C ^ cS0 :=
      pow_le_pow_left₀ (abs_nonneg _) (by simpa [basisEvalGen_sk] using hb (.sk 0)) cS0
    have ht1 : |basisTk β D h 1 g σ| ^ cT1 ≤ C ^ cT1 :=
      pow_le_pow_left₀ (abs_nonneg _) (by simpa [basisEvalGen_tk] using hb (.tk 1)) cT1
    have hs1 : |basisSl β D h 1 g σ| ^ cS1 ≤ C ^ cS1 :=
      pow_le_pow_left₀ (abs_nonneg _) (by simpa [basisEvalGen_sk] using hb (.sk 1)) cS1
    have hta : |basisTGen (S := S) β D h q g| ^ a ≤ C ^ a :=
      pow_le_pow_left₀ (abs_nonneg _) (by simpa [basisEvalGen_t] using hb .t) a
    have hsb : |basisSGen (S := S) β D h p g| ^ b ≤ C ^ b :=
      pow_le_pow_left₀ (abs_nonneg _) (by simpa [basisEvalGen_s] using hb .s) b
    rw [fin2Monom_def, abs_mul, abs_mul, abs_mul, abs_mul, abs_mul, abs_mul, abs_pow, abs_pow,
      abs_pow, abs_pow, abs_pow, abs_pow, abs_pow]
    calc _ ≤ C ^ c01 * C ^ cT0 * C ^ cS0 * C ^ cT1 * C ^ cS1 * C ^ a * C ^ b := by
            gcongr
      _ = C ^ (c01 + cT0 + cS0 + cT1 + cS1 + a + b) := by
            simp only [← pow_add, add_assoc]

lemma integrable_fin1Monom (N S : ℕ) (β D h : ℝ)
    (cT cS a b : ℕ) :
    Integrable (fun g ↦ quenchedExpect β D h g (fun σ : Fin 1 → Config N S ↦
      basisTk β D h 0 g σ ^ cT * basisSl β D h 0 g σ ^ cS *
        basisTGen (S := S) β D h (fixedPointQ S β D h) g ^ a *
        basisSGen (S := S) β D h (fixedPointP S β D h) g ^ b)) (disorderMeasure N) := by
  let p := fixedPointP S β D h; let q := fixedPointQ S β D h
  let C : ℝ := 4 * (S : ℝ) ^ 2 + |p| + |q|
  have hC0 : 0 ≤ C := by positivity
  refine integrable_quenchedExpect_of_bdd β D h ?_ ⟨C ^ (cT + cS + a + b), fun g σ ↦ ?_⟩
  · intro σ
    have hc : ∀ idx : BasisIdx 1, Continuous (fun g ↦ basisEvalGen β D h p q idx g σ) :=
      fun idx ↦ continuous_basisEvalGen β D h p q idx σ
    have hct : Continuous (fun g ↦ basisTk (N := N) (S := S) β D h 0 g σ) := by
      simpa [basisEvalGen_tk] using hc (.tk 0)
    have hcs : Continuous (fun g ↦ basisSl (N := N) (S := S) β D h 0 g σ) := by
      simpa [basisEvalGen_sk] using hc (.sk 0)
    have hctt : Continuous (fun g ↦ basisTGen (N := N) (S := S) β D h q g) := by
      simpa [basisEvalGen_t] using hc .t
    have hcss : Continuous (fun g ↦ basisSGen (N := N) (S := S) β D h p g) := by
      simpa [basisEvalGen_s] using hc .s
    exact (((hct.pow cT).mul (hcs.pow cS)).mul (hctt.pow a)).mul (hcss.pow b)
  · have hb : ∀ idx : BasisIdx 1, |basisEvalGen β D h p q idx g σ| ≤ C :=
      fun idx ↦ abs_basisEvalGen_le β D h p q idx g σ
    have ht0 : |basisTk β D h 0 g σ| ^ cT ≤ C ^ cT :=
      pow_le_pow_left₀ (abs_nonneg _) (by simpa [basisEvalGen_tk] using hb (.tk 0)) cT
    have hs0 : |basisSl β D h 0 g σ| ^ cS ≤ C ^ cS :=
      pow_le_pow_left₀ (abs_nonneg _) (by simpa [basisEvalGen_sk] using hb (.sk 0)) cS
    have hta : |basisTGen (S := S) β D h q g| ^ a ≤ C ^ a :=
      pow_le_pow_left₀ (abs_nonneg _) (by simpa [basisEvalGen_t] using hb .t) a
    have hsb : |basisSGen (S := S) β D h p g| ^ b ≤ C ^ b :=
      pow_le_pow_left₀ (abs_nonneg _) (by simpa [basisEvalGen_s] using hb .s) b
    rw [abs_mul, abs_mul, abs_mul, abs_pow, abs_pow, abs_pow, abs_pow]
    calc _ ≤ C ^ cT * C ^ cS * C ^ a * C ^ b := by gcongr
      _ = C ^ (cT + cS + a + b) := by simp only [← pow_add, add_assoc]

lemma integrable_finset_sum_st {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => exact integrable_zero α ℝ μ
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

lemma integral_finset_sum_st {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    (∫ x, ∑ i ∈ s, f i x ∂μ) = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_finset_sum_st s f fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

lemma nuDisorderReplica_fin2_sum {N S m : ℕ} (β D h : ℝ)
    (coeff : Fin m → ℝ) (c01 cT0 cS0 cT1 cS1 a b : Fin m → ℕ) :
    nuDisorderReplica (N := N) (S := S) β D h (fun g (σ : Fin 2 → Config N S) ↦
        ∑ i : Fin m, coeff i *
          fin2Monom (S := S) β D h (c01 i) (cT0 i) (cS0 i) (cT1 i) (cS1 i) (a i) (b i) g σ) =
      ∑ i : Fin m, coeff i *
        nuDisorderReplica (N := N) (S := S) β D h
          (fin2Monom (S := S) β D h (c01 i) (cT0 i) (cS0 i) (cT1 i) (cS1 i) (a i) (b i)) := by
  rw [nuDisorderReplica_def]
  simp_rw [quenchedExpect_finset_sum, quenchedExpect_const_mul]
  rw [integral_finset_sum_st _ _ fun i _ ↦
    (integrable_fin2Monom N S β D h _ _ _ _ _ _ _).const_mul _]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_const_mul, nuDisorderReplica_def]

private lemma fin2Monom_eq_fun {N S : ℕ} (β D h : ℝ)
    (c01 cT0 cS0 cT1 cS1 a b : ℕ) :
    fin2Monom (S := S) β D h c01 cT0 cS0 cT1 cS1 a b = fun (g : Disorder N)
      (σ : Fin 2 → Config N S) ↦
        basisTkl β D h 0 1 g σ ^ c01 *
          basisTk β D h 0 g σ ^ cT0 * basisSl β D h 0 g σ ^ cS0 *
          basisTk β D h 1 g σ ^ cT1 * basisSl β D h 1 g σ ^ cS1 *
          basisTGen (S := S) β D h (fixedPointQ S β D h) g ^ a *
          basisSGen (S := S) β D h (fixedPointP S β D h) g ^ b :=
  funext fun g ↦ funext fun σ ↦ fin2Monom_def β D h c01 cT0 cS0 cT1 cS1 a b g σ

lemma isOrderNO_fin2_tkl1 {S : ℕ} {β : ℝ} (D h : ℝ) (hβ0 : 0 ≤ β) (hβ : β < betaTilde S)
    (cT0 cS0 cT1 cS1 a b : ℕ) {H : ℝ} (hH : H ≤ (cT0 : ℝ) + cS0 + cT1 + cS1 + a + b + 2) :
    isOrderNO H (fun N ↦ if 1 ≤ N then
      nuDisorderReplica (N := N) (S := S) β D h
        (fin2Monom (S := S) β D h 1 cT0 cS0 cT1 cS1 a b) else 0) := by
  have hp := peel_tkl_single_st (S := S) D h hβ0 hβ cT0 cS0 cT1 cS1 a b
  have hcast : H ≤ ((cT0 + cS0 + cT1 + cS1 + a + b : ℕ) + 2 : ℝ) := by
    push_cast at hH ⊢; exact hH
  refine isOrderNO_mono hcast ?_
  refine (isOrderNO_congr fun N hN ↦ ?_).mp hp
  simp only [hN, ↓reduceIte, fin2Monom_eq_fun, pow_one]

lemma isOrderNO_fin2_odd {S : ℕ} {β : ℝ} (D h : ℝ) (hβ0 : 0 ≤ β) (hβ : β < betaTilde S)
    (cT0 cS0 cT1 cS1 a b : ℕ) (hodd : Odd (cT0 + cS0) ∨ Odd (cT1 + cS1)) {H : ℝ}
    (hH : H ≤ (cT0 : ℝ) + cS0 + cT1 + cS1 + a + b + 1) :
    isOrderNO H (fun N ↦ if 1 ≤ N then
      nuDisorderReplica (N := N) (S := S) β D h
        (fin2Monom (S := S) β D h 0 cT0 cS0 cT1 cS1 a b) else 0) := by
  have hp := peel_tkSk_fin2_st (S := S) D h hβ0 hβ cT0 cS0 cT1 cS1 a b
  have hcast : H ≤ ((cT0 + cS0 + cT1 + cS1 + a + b : ℕ) + 1 : ℝ) := by
    push_cast at hH ⊢; exact hH
  refine isOrderNO_mono hcast ?_
  refine (isOrderNO_congr fun N hN ↦ ?_).mp hp
  simp only [hN, ↓reduceIte, fin2Monom_eq_fun, pow_zero, one_mul]
  have hS : ((1 / (N : ℝ)) • sigma1Matrix S β D h).PosSemidef :=
    (posSemidef_sigma1Matrix S D h hβ0 hβ).smul (by positivity)
  rcases hodd with h0 | h1
  · rw [bivarGaussianMoment_of_odd hS h0, zero_mul, zero_mul, sub_zero]
  · rw [bivarGaussianMoment_of_odd hS h1, mul_zero, zero_mul, sub_zero]

lemma isOrderNO_fin2_tkl2 {S : ℕ} {β : ℝ} (D h : ℝ) (hβ0 : 0 ≤ β) (hβ : β < betaTilde S)
    (a b : ℕ) {H : ℝ} (hH : H ≤ (a : ℝ) + b + 3) :
    isOrderNO H (fun N ↦ if 1 ≤ N then
      nuDisorderReplica (N := N) (S := S) β D h (fin2Monom (S := S) β D h 2 0 0 0 0 a b) -
        scaledVarA2 N S β D h * nuST N S β D h a b else 0) := by
  have hp := peel_tkl_sq_st (S := S) D h hβ0 hβ a b
  have hcast : H ≤ ((a + b : ℕ) + 3 : ℝ) := by push_cast at hH ⊢; exact hH
  refine isOrderNO_mono hcast ?_
  refine (isOrderNO_congr fun N hN ↦ ?_).mp hp
  simp only [hN, ↓reduceIte, fin2Monom_eq_fun, pow_zero, mul_one]

lemma isOrderNO_fin2_deg2_t0sq {S : ℕ} {β : ℝ} (D h : ℝ)
    (hβ0 : 0 ≤ β) (hβ : β < betaTilde S) (a b : ℕ) {H : ℝ} (hH : H ≤ (a : ℝ) + b + 3) :
    isOrderNO H (fun N ↦ if 1 ≤ N then
      nuDisorderReplica (N := N) (S := S) β D h (fin2Monom (S := S) β D h 0 2 0 0 0 a b) -
        scaledVarA1 N S β D h * nuST N S β D h a b else 0) := by
  have hp := peel_tkSk_fin2_st (S := S) D h hβ0 hβ 2 0 0 0 a b
  have hcast : H ≤ ((2 + 0 + 0 + 0 + a + b : ℕ) + 1 : ℝ) := by push_cast at hH ⊢; linarith
  refine isOrderNO_mono hcast ?_
  refine (isOrderNO_congr fun N hN ↦ ?_).mp hp
  simp only [hN, ↓reduceIte, fin2Monom_eq_fun, pow_zero, one_mul, mul_one]
  rw [show ((2 : ℕ) : ℤ) = 2 from rfl, show ((0 : ℕ) : ℤ) = 0 from rfl,
    bivarGaussianMoment_zero_zero, mul_one, (bivarGaussianMoment_one_div_sigma1 D h hβ0 hβ N hN).1]

lemma isOrderNO_fin2_deg2_t1sq {S : ℕ} {β : ℝ} (D h : ℝ)
    (hβ0 : 0 ≤ β) (hβ : β < betaTilde S) (a b : ℕ) {H : ℝ} (hH : H ≤ (a : ℝ) + b + 3) :
    isOrderNO H (fun N ↦ if 1 ≤ N then
      nuDisorderReplica (N := N) (S := S) β D h (fin2Monom (S := S) β D h 0 0 0 2 0 a b) -
        scaledVarA1 N S β D h * nuST N S β D h a b else 0) := by
  have hp := peel_tkSk_fin2_st (S := S) D h hβ0 hβ 0 0 2 0 a b
  have hcast : H ≤ ((0 + 0 + 2 + 0 + a + b : ℕ) + 1 : ℝ) := by push_cast at hH ⊢; linarith
  refine isOrderNO_mono hcast ?_
  refine (isOrderNO_congr fun N hN ↦ ?_).mp hp
  simp only [hN, ↓reduceIte, fin2Monom_eq_fun, pow_zero, one_mul, mul_one]
  rw [show ((2 : ℕ) : ℤ) = 2 from rfl, show ((0 : ℕ) : ℤ) = 0 from rfl,
    bivarGaussianMoment_zero_zero, one_mul, (bivarGaussianMoment_one_div_sigma1 D h hβ0 hβ N hN).1]

lemma isOrderNO_fin2_deg2_t0s0 {S : ℕ} {β : ℝ} (D h : ℝ)
    (hβ0 : 0 ≤ β) (hβ : β < betaTilde S) (a b : ℕ) {H : ℝ} (hH : H ≤ (a : ℝ) + b + 3) :
    isOrderNO H (fun N ↦ if 1 ≤ N then
      nuDisorderReplica (N := N) (S := S) β D h (fin2Monom (S := S) β D h 0 1 1 0 0 a b) -
        scaledCovC1 N S β D h * nuST N S β D h a b else 0) := by
  have hp := peel_tkSk_fin2_st (S := S) D h hβ0 hβ 1 1 0 0 a b
  have hcast : H ≤ ((1 + 1 + 0 + 0 + a + b : ℕ) + 1 : ℝ) := by push_cast at hH ⊢; linarith
  refine isOrderNO_mono hcast ?_
  refine (isOrderNO_congr fun N hN ↦ ?_).mp hp
  simp only [hN, ↓reduceIte, fin2Monom_eq_fun, pow_zero, pow_one, one_mul, mul_one]
  rw [show ((1 : ℕ) : ℤ) = 1 from rfl, show ((0 : ℕ) : ℤ) = 0 from rfl,
    bivarGaussianMoment_zero_zero, mul_one,
    (bivarGaussianMoment_one_div_sigma1 D h hβ0 hβ N hN).2.2]

lemma isOrderNO_fin2_deg2_t1s1 {S : ℕ} {β : ℝ} (D h : ℝ)
    (hβ0 : 0 ≤ β) (hβ : β < betaTilde S) (a b : ℕ) {H : ℝ} (hH : H ≤ (a : ℝ) + b + 3) :
    isOrderNO H (fun N ↦ if 1 ≤ N then
      nuDisorderReplica (N := N) (S := S) β D h (fin2Monom (S := S) β D h 0 0 0 1 1 a b) -
        scaledCovC1 N S β D h * nuST N S β D h a b else 0) := by
  have hp := peel_tkSk_fin2_st (S := S) D h hβ0 hβ 0 0 1 1 a b
  have hcast : H ≤ ((0 + 0 + 1 + 1 + a + b : ℕ) + 1 : ℝ) := by push_cast at hH ⊢; linarith
  refine isOrderNO_mono hcast ?_
  refine (isOrderNO_congr fun N hN ↦ ?_).mp hp
  simp only [hN, ↓reduceIte, fin2Monom_eq_fun, pow_zero, pow_one, one_mul, mul_one]
  rw [show ((1 : ℕ) : ℤ) = 1 from rfl, show ((0 : ℕ) : ℤ) = 0 from rfl,
    bivarGaussianMoment_zero_zero, one_mul,
    (bivarGaussianMoment_one_div_sigma1 D h hβ0 hβ N hN).2.2]

lemma isOrderNO_fin2_err_sum {S m : ℕ} {β : ℝ} (D h : ℝ)
    (hβ0 : 0 ≤ β) (hβ : β < betaTilde S) (H : ℝ)
    (coeff : Fin m → ℝ) (c01 cT0 cS0 cT1 cS1 a b : Fin m → ℕ)
    (hstep : ∀ i : Fin m,
      (c01 i = 1 ∧ H ≤ (cT0 i : ℝ) + cS0 i + cT1 i + cS1 i + a i + b i + 2) ∨
      (c01 i = 0 ∧ (Odd (cT0 i + cS0 i) ∨ Odd (cT1 i + cS1 i)) ∧
        H ≤ (cT0 i : ℝ) + cS0 i + cT1 i + cS1 i + a i + b i + 1)) :
    isOrderNO H (fun N ↦ if 1 ≤ N then
      nuDisorderReplica (N := N) (S := S) β D h (fun g (σ : Fin 2 → Config N S) ↦
        ∑ i : Fin m, coeff i *
          fin2Monom (S := S) β D h (c01 i) (cT0 i) (cS0 i) (cT1 i) (cS1 i) (a i) (b i) g σ)
      else 0) := by
  let F : Fin m → ℕ → ℝ := fun i N ↦ if 1 ≤ N then coeff i *
    nuDisorderReplica (N := N) (S := S) β D h
      (fin2Monom (S := S) β D h (c01 i) (cT0 i) (cS0 i) (cT1 i) (cS1 i) (a i) (b i)) else 0
  have hsum := isOrderNO_sum (Finset.univ : Finset (Fin m)) (F := F) fun i _ ↦ by
    rcases hstep i with ⟨h1, hdeg⟩ | ⟨h0, hodd, hdeg⟩
    · refine (isOrderNO_congr fun N hN ↦ ?_).mp
        (isOrderNO_const_mul (coeff i) (isOrderNO_fin2_tkl1 D h hβ0 hβ _ _ _ _ _ _ hdeg))
      simp only [F, hN, ↓reduceIte, h1]
    · refine (isOrderNO_congr fun N hN ↦ ?_).mp
        (isOrderNO_const_mul (coeff i) (isOrderNO_fin2_odd D h hβ0 hβ _ _ _ _ _ _ hodd hdeg))
      simp only [F, hN, ↓reduceIte, h0]
  refine (isOrderNO_congr fun N hN ↦ ?_).mp hsum
  simp only [F, hN, ↓reduceIte, nuDisorderReplica_fin2_sum]

end Papers.arxiv_2312_15774
