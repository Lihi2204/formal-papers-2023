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

public import Papers.arxiv_2312_15774.DerivSTBase

import Mathlib.Tactic

/-!
# Cavity Derivative Sum Evaluations for `T` and `S`

This module evaluates the replica-sum intersection contributions `lem_T_deriv_sum` and
`lem_S_deriv_sum` used in Section 4.3 (`\label{derivative T}`, `\label{derivative S}`)
of Sheng–Wu (`arXiv:2312.15774v1`).

## Main declarations

- `lem_T_deriv_sum`: closed-form sum evaluation of the `T`-peeled `stInterCorrection` terms.
- `lem_S_deriv_sum`: closed-form sum evaluation of the `S`-peeled `stInterCorrection` terms.

## Source correspondence

- `main.tex` (`arXiv:2312.15774v1`): Section 4.3
  (`\label{derivative T}`, `\label{derivative S}`).
-/

public section

open Finset Filter
open scoped BigOperators

namespace Papers.arxiv_2312_15774

private lemma ite_zero_of_not {P : Prop} [Decidable P] {a : ℝ} (h : ¬ P) :
    (if P then a else 0) = 0 := by simp [h]

/-- Closed-form evaluation of the double replica sum of `coeffT * stInterCorrection`. -/
theorem lem_T_deriv_sum (S : ℕ) (β D h : ℝ) (N : ℕ)
    (factors : List (BasisIdx 0)) (t : Finset (Fin factors.length)) {v₀ : Fin factors.length}
    (hv₀ : v₀ ∉ t) (_hft0 : factors.get v₀ = .t) :
    let M := 0 + 2 * factors.length
    let emb : Fin (0 + 2 * factors.length) ↪ Fin (4 * M) := Fin.castLEEmb (by omega)
    let j₁ := emb (freshR1 0 factors.length v₀)
    let j₂ := emb (freshR2 0 factors.length v₀)
    let cT := countT factors t; let cS := countS factors t
    β ^ 2 / 2 * ∑ a : Fin (2 * M), ∑ b : Fin (2 * M), replicaSign M a b *
        (coeffT S β D h j₁ j₂ (derivCaFun M a) (derivCaFun M b) *
          stInterCorrection S β D h N factors emb (derivCaFun M a) (derivCaFun M b) t -
         coeffT S β D h j₁ j₂ (derivNaFun M a) (derivNaFun M b) *
          stInterCorrection S β D h N factors emb (derivNaFun M a) (derivNaFun M b) t) =
      β ^ 2 * (constF S β D h - 3 * constG S β D h) * nuST N S β D h (cT + 1) cS +
        β ^ 2 * constE S β D h * nuST N S β D h cT (cS + 1) +
        (cT : ℝ) * (β ^ 2 * (constI5 S β D h * scaledCovC1 N S β D h +
          2 * (2 * constG S β D h - constI3 S β D h) * scaledVarA1 N S β D h +
          constI3 S β D h * scaledVarA2 N S β D h)) * nuST N S β D h (cT - 1) cS +
        (cS : ℝ) * (β ^ 2 * (1 / 2 * constI5 S β D h * scaledVarB1 N S β D h +
          (2 * constG S β D h - constI3 S β D h) * scaledCovC1 N S β D h)) *
          nuST N S β D h cT (cS - 1) := by
  classical
  dsimp only
  let M := 0 + 2 * factors.length
  let emb : Fin (0 + 2 * factors.length) ↪ Fin (4 * M) := Fin.castLEEmb (by omega)
  have hemb : ∀ x, (emb x).1 = x.1 := fun _ ↦ rfl
  let a₁ := derivLiftM M (Fin.cast rfl (freshR1 0 factors.length v₀))
  let a₂ := derivLiftM M (Fin.cast rfl (freshR2 0 factors.length v₀))
  have ha12 : a₁ ≠ a₂ := fun h0 ↦ by
    have hv := congrArg (Fin.val : Fin (2 * M) → ℕ) h0
    simp only [a₁, a₂, derivLiftM_val, Fin.val_cast] at hv
    exact freshR1_ne_freshR2 (n := 0) (L := factors.length) v₀ v₀ (Fin.ext hv)
  have ha1_lt : a₁.1 < M := derivLiftM_lt M _
  have ha2_lt : a₂.1 < M := derivLiftM_lt M _
  have hca_na_eq : ∀ x y : Fin (2 * M),
      (derivCaFun M x = derivCaFun M y ↔ x = y) ∧
        (derivNaFun M x = derivNaFun M y ↔ x = y) := fun x y ↦
    ⟨(derivCa_inj M).eq_iff, (derivNa_inj M).eq_iff⟩
  have hj1 : emb (freshR1 0 factors.length v₀) = derivCaFun M a₁ :=
    (derivCa_liftM emb hemb _).symm
  have hj2 : emb (freshR2 0 factors.length v₀) = derivCaFun M a₂ :=
    (derivCa_liftM emb hemb _).symm
  have hnot_hit : ∀ u ∈ t, ¬ factorHits factors emb u (derivCaFun M a₁) ∧
      ¬ factorHits factors emb u (derivCaFun M a₂) := fun u hu ↦ by
    rw [← hj1, ← hj2]
    exact not_factorHits_of_ne_r12 factors M rfl emb hemb (v₀ := v₀) (u := u)
      fun h0 ↦ hv₀ (h0 ▸ hu)
  let cT := countT factors t; let cS := countS factors t
  let singleTerm : Fin factors.length → ℝ := fun u ↦
    if factors.get u = .t then scaledVarA1 N S β D h * nuST N S β D h (cT - 1) cS
    else scaledCovC1 N S β D h * nuST N S β D h cT (cS - 1)
  let diagTerm : Fin factors.length → ℝ := fun u ↦
    if factors.get u = .t then scaledCovC1 N S β D h * nuST N S β D h (cT - 1) cS
    else scaledVarB1 N S β D h * nuST N S β D h cT (cS - 1)
  let singleSum : Fin (2 * M) → ℝ := fun x ↦
    ∑ u ∈ t, if factorHits factors emb u (derivCaFun M x) then singleTerm u else 0
  let diagSum : Fin (2 * M) → ℝ := fun x ↦
    ∑ u ∈ t, if factorHits factors emb u (derivCaFun M x) then diagTerm u else 0
  have hs1 : singleSum a₁ = 0 :=
    Finset.sum_eq_zero fun u hu ↦ ite_zero_of_not (hnot_hit u hu).1
  have hs2 : singleSum a₂ = 0 :=
    Finset.sum_eq_zero fun u hu ↦ ite_zero_of_not (hnot_hit u hu).2
  let pairHit : Fin (2 * M) → Fin (2 * M) → ℝ := fun x y ↦
    if ∃ u ∈ t, factorHits factors emb u (derivCaFun M x) ∧
        factorHits factors emb u (derivCaFun M y) then
      scaledVarA2 N S β D h * nuST N S β D h (cT - 1) cS else 0
  have hp1 : ∀ y, pairHit a₁ y = 0 := fun y ↦
    ite_zero_of_not fun ⟨u, hu, h1, _⟩ ↦ (hnot_hit u hu).1 h1
  have hp2 : ∀ y, pairHit a₂ y = 0 := fun y ↦
    ite_zero_of_not fun ⟨u, hu, h2, _⟩ ↦ (hnot_hit u hu).2 h2
  have hp1r : ∀ x, pairHit x a₁ = 0 := fun x ↦
    ite_zero_of_not fun ⟨u, hu, _, h1⟩ ↦ (hnot_hit u hu).1 h1
  have hp2r : ∀ x, pairHit x a₂ = 0 := fun x ↦
    ite_zero_of_not fun ⟨u, hu, _, h2⟩ ↦ (hnot_hit u hu).2 h2
  let cEx : Fin (2 * M) → Fin (2 * M) → ℝ := fun x y ↦
    if (x = a₁ ∧ y = a₂) ∨ (x = a₂ ∧ y = a₁) then constF S β D h + constG S β D h
    else if x = a₁ ∨ x = a₂ ∨ y = a₁ ∨ y = a₂ then constG S β D h else 0
  have hsplit_ab : ∀ x y : Fin (2 * M), replicaSign M x y *
      (coeffT S β D h (emb (freshR1 0 factors.length v₀)) (emb (freshR2 0 factors.length v₀))
          (derivCaFun M x) (derivCaFun M y) *
          stInterCorrection S β D h N factors emb (derivCaFun M x) (derivCaFun M y) t -
        coeffT S β D h (emb (freshR1 0 factors.length v₀)) (emb (freshR2 0 factors.length v₀))
          (derivNaFun M x) (derivNaFun M y) *
          stInterCorrection S β D h N factors emb (derivNaFun M x) (derivNaFun M y) t) =
      (if x = y then
        (if x = a₁ ∨ x = a₂ then constE S β D h * nuST N S β D h cT (cS + 1) else 0) +
          constI5 S β D h * diagSum x else 0) +
      (if x = y then 0 else replicaSign M x y *
        (constI3 S β D h * (singleSum x + singleSum y + pairHit x y) +
          cEx x y * nuST N S β D h (cT + 1) cS +
          cEx x y * (singleSum x + singleSum y + pairHit x y))) := by
    intro x y
    have hna_ne1 : ∀ z, derivNaFun M z ≠ emb (freshR1 0 factors.length v₀) := fun z ↦
      derivNa_ne_emb_r₁ factors M rfl emb hemb z v₀
    have hna_ne2 : ∀ z, derivNaFun M z ≠ emb (freshR2 0 factors.length v₀) := fun z ↦
      derivNa_ne_emb_r₂ factors M rfl emb hemb z v₀
    have hna_nh : ∀ u ∈ t, ¬ factorHits factors emb u (derivNaFun M x) ∧
        ¬ factorHits factors emb u (derivNaFun M y) := fun u _ ↦
      ⟨not_factorHits_derivNa factors M rfl emb hemb u x,
        not_factorHits_derivNa factors M rfl emb hemb u y⟩
    by_cases hxy : x = y
    · subst hxy
      have hna_st : stInterCorrection S β D h N factors emb (derivNaFun M x) (derivNaFun M x) t =
          nuST N S β D h cT (cS + 1) := by
        rw [stInterCorrection_eq_sum]
        simp only [↓reduceIte]
        rw [Finset.sum_eq_zero fun u _ ↦
            ite_zero_of_not (not_factorHits_derivNa factors M rfl emb hemb u x),
          add_zero]
      have hna_coeff : coeffT S β D h (emb (freshR1 0 factors.length v₀))
          (emb (freshR2 0 factors.length v₀)) (derivNaFun M x) (derivNaFun M x) =
          constI5 S β D h := by
        rw [coeffT_def]; simp only [↓reduceIte, hna_ne1, hna_ne2, or_self, add_zero]
      rw [hna_st, hna_coeff, stInterCorrection_eq_sum, coeffT_def]
      simp only [↓reduceIte, hj1, hj2, (derivCa_inj M).eq_iff, replicaSign_def, one_mul]
      by_cases hx12 : x = a₁ ∨ x = a₂
      · have hdx : diagSum x = 0 := Finset.sum_eq_zero fun u hu ↦ by
          rcases hx12 with rfl | rfl
          · exact ite_zero_of_not (hnot_hit u hu).1
          · exact ite_zero_of_not (hnot_hit u hu).2
        simp only [hx12, ↓reduceIte]
        dsimp only [diagSum, diagTerm, cT, cS] at hdx ⊢
        rw [hdx]; ring
      · simp only [hx12, ↓reduceIte, add_zero]
        dsimp only [diagSum, diagTerm, cT, cS]; ring
    · have hca_ne : derivCaFun M x ≠ derivCaFun M y := fun h0 ↦ hxy ((derivCa_inj M) h0)
      have hna_ne : derivNaFun M x ≠ derivNaFun M y := fun h0 ↦ hxy ((derivNa_inj M) h0)
      have hna_p : ¬ ∃ u ∈ t, factorHits factors emb u (derivNaFun M x) ∧
          factorHits factors emb u (derivNaFun M y) := fun ⟨u, hu, hx, _⟩ ↦ (hna_nh u hu).1 hx
      have hna_st : stInterCorrection S β D h N factors emb (derivNaFun M x) (derivNaFun M y) t =
          nuST N S β D h (cT + 1) cS := by
        rw [stInterCorrection_eq_sum]
        simp only [hna_ne, ↓reduceIte, hna_p]
        rw [Finset.sum_eq_zero fun u hu ↦ ite_zero_of_not (hna_nh u hu).1,
          Finset.sum_eq_zero fun u hu ↦ ite_zero_of_not (hna_nh u hu).2]
        ring
      have hna_coeff : coeffT S β D h (emb (freshR1 0 factors.length v₀))
          (emb (freshR2 0 factors.length v₀)) (derivNaFun M x) (derivNaFun M y) =
          constI3 S β D h := by
        rw [coeffT_def]
        simp only [hna_ne, ↓reduceIte, hna_ne1, hna_ne2, and_false, or_self, add_zero]
      rw [hna_st, hna_coeff, stInterCorrection_eq_sum, coeffT_def]
      simp only [hxy, hca_ne, ↓reduceIte, hj1, hj2, (derivCa_inj M).eq_iff]
      dsimp only [cEx, singleSum, pairHit, singleTerm, cT, cS]; ring
  rw [Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ hsplit_ab a b]
  simp only [Finset.sum_add_distrib]
  have hst : (BasisIdx.s : BasisIdx 0) ≠ .t := fun h0 ↦ by cases h0
  have hdiag : (∑ a : Fin (2 * M), ∑ b : Fin (2 * M), if a = b then
      (if a = a₁ ∨ a = a₂ then constE S β D h * nuST N S β D h cT (cS + 1) else 0) +
        constI5 S β D h * diagSum a else 0) =
      2 * constE S β D h * nuST N S β D h cT (cS + 1) +
        constI5 S β D h * (2 * (cT : ℝ) * (scaledCovC1 N S β D h * nuST N S β D h (cT - 1) cS) +
          (cS : ℝ) * (scaledVarB1 N S β D h * nuST N S β D h cT (cS - 1))) := by
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.sum_add_distrib,
      ← Finset.mul_sum]
    have ha12_sum : (∑ a : Fin (2 * M),
        if a = a₁ ∨ a = a₂ then constE S β D h * nuST N S β D h cT (cS + 1) else 0) =
        2 * (constE S β D h * nuST N S β D h cT (cS + 1)) := by
      have hite : ∀ a : Fin (2 * M),
          (if a = a₁ ∨ a = a₂ then constE S β D h * nuST N S β D h cT (cS + 1) else 0) =
          (if a = a₁ then constE S β D h * nuST N S β D h cT (cS + 1) else 0) +
          (if a = a₂ then constE S β D h * nuST N S β D h cT (cS + 1) else 0) := fun a ↦ by
        by_cases h1 : a = a₁ <;> by_cases h2 : a = a₂
        · exact False.elim (ha12 (h1.symm.trans h2))
        · subst h1; simp [ha12]
        · subst h2; simp [ha12.symm]
        · simp [h1, h2]
      simp_rw [hite, Finset.sum_add_distrib, Finset.sum_ite_eq']
      simp; ring
    have hd_sum := sum_factorHits_single factors t M rfl emb hemb diagTerm
    have hd_t : (∑ u ∈ t with factors.get u = .t, 2 * diagTerm u) =
        2 * (cT : ℝ) * (scaledCovC1 N S β D h * nuST N S β D h (cT - 1) cS) := by
      have hin : ∀ u ∈ t.filter (fun u ↦ factors.get u = .t),
          2 * diagTerm u = 2 * (scaledCovC1 N S β D h * nuST N S β D h (cT - 1) cS) :=
        fun u hu ↦ by dsimp only [diagTerm]; rw [(Finset.mem_filter.mp hu).2]; simp [cT, cS]
      rw [Finset.sum_congr rfl hin, Finset.sum_const, ← countT_def, nsmul_eq_mul]; ring
    have hd_s : (∑ u ∈ t with factors.get u = .s, diagTerm u) =
        (cS : ℝ) * (scaledVarB1 N S β D h * nuST N S β D h cT (cS - 1)) := by
      have hin : ∀ u ∈ t.filter (fun u ↦ factors.get u = .s),
          diagTerm u = scaledVarB1 N S β D h * nuST N S β D h cT (cS - 1) :=
        fun u hu ↦ by dsimp only [diagTerm]; rw [(Finset.mem_filter.mp hu).2]; simp [hst, cT, cS]
      rw [Finset.sum_congr rfl hin, Finset.sum_const, ← countS_def, nsmul_eq_mul]
    rw [ha12_sum, show (∑ x : Fin (2 * M), diagSum x) = _ from hd_sum, hd_t, hd_s]; ring
  have hs_sum : (∑ x : Fin (2 * M), singleSum x) =
      2 * (cT : ℝ) * (scaledVarA1 N S β D h * nuST N S β D h (cT - 1) cS) +
        (cS : ℝ) * (scaledCovC1 N S β D h * nuST N S β D h cT (cS - 1)) := by
    have h0 := sum_factorHits_single factors t M rfl emb hemb singleTerm
    have ht : (∑ u ∈ t with factors.get u = .t, 2 * singleTerm u) =
        2 * (cT : ℝ) * (scaledVarA1 N S β D h * nuST N S β D h (cT - 1) cS) := by
      have hin : ∀ u ∈ t.filter (fun u ↦ factors.get u = .t),
          2 * singleTerm u = 2 * (scaledVarA1 N S β D h * nuST N S β D h (cT - 1) cS) :=
        fun u hu ↦ by dsimp only [singleTerm]; rw [(Finset.mem_filter.mp hu).2]; simp [cT, cS]
      rw [Finset.sum_congr rfl hin, Finset.sum_const, ← countT_def, nsmul_eq_mul]; ring
    have hs : (∑ u ∈ t with factors.get u = .s, singleTerm u) =
        (cS : ℝ) * (scaledCovC1 N S β D h * nuST N S β D h cT (cS - 1)) := by
      have hin : ∀ u ∈ t.filter (fun u ↦ factors.get u = .s),
          singleTerm u = scaledCovC1 N S β D h * nuST N S β D h cT (cS - 1) :=
        fun u hu ↦ by dsimp only [singleTerm]; rw [(Finset.mem_filter.mp hu).2]; simp [hst, cT, cS]
      rw [Finset.sum_congr rfl hin, Finset.sum_const, ← countS_def, nsmul_eq_mul]
    change _ = _; rw [h0, ht, hs]
  have hoff_parts : ∀ x y : Fin (2 * M), (if x = y then 0 else replicaSign M x y *
      (constI3 S β D h * (singleSum x + singleSum y + pairHit x y) +
        cEx x y * nuST N S β D h (cT + 1) cS +
        cEx x y * (singleSum x + singleSum y + pairHit x y))) =
      constI3 S β D h * (if x = y then 0 else replicaSign M x y * singleSum x) +
      constI3 S β D h * (if x = y then 0 else replicaSign M x y * singleSum y) +
      constI3 S β D h * (if x = y then 0 else replicaSign M x y * pairHit x y) +
      nuST N S β D h (cT + 1) cS * (if x = y then 0 else replicaSign M x y * cEx x y) +
      (if x = y then 0 else
        replicaSign M x y * (cEx x y * (singleSum x + singleSum y + pairHit x y))) :=
    fun x y ↦ by split_ifs <;> ring
  simp_rw [hoff_parts, Finset.sum_add_distrib, ← Finset.mul_sum]
  have h_sx : (∑ x : Fin (2 * M), ∑ y : Fin (2 * M),
      if x = y then 0 else replicaSign M x y * singleSum x) = - ∑ x, singleSum x := by
    simp_rw [show ∀ x y, (if x = y then (0 : ℝ) else replicaSign M x y * singleSum x) =
      (if x = y then 0 else replicaSign M x y) * singleSum x from fun x y ↦ by split_ifs <;> ring,
      ← Finset.sum_mul, sum_replicaSign_fix_ne]
    simp [Finset.sum_neg_distrib]
  have h_sy : (∑ x : Fin (2 * M), ∑ y : Fin (2 * M),
      if x = y then 0 else replicaSign M x y * singleSum y) = - ∑ y, singleSum y := by
    rw [Finset.sum_comm]
    simp_rw [show ∀ y x, (if x = y then (0 : ℝ) else replicaSign M x y * singleSum y) =
      (if y = x then 0 else replicaSign M y x) * singleSum y from fun y x ↦ by
        by_cases h0 : x = y
        · simp [h0]
        · simp [h0, Ne.symm h0, replicaSign_def, iff_comm],
      ← Finset.sum_mul, sum_replicaSign_fix_ne]
    simp [Finset.sum_neg_distrib]
  have h_pair : (∑ x : Fin (2 * M), ∑ y : Fin (2 * M),
      if x = y then 0 else replicaSign M x y * pairHit x y) =
      2 * (cT : ℝ) * (scaledVarA2 N S β D h * nuST N S β D h (cT - 1) cS) :=
    sum_pairHit_offdiag S β D h N factors t M rfl emb hemb
  have h_cEx : (∑ x : Fin (2 * M), ∑ y : Fin (2 * M),
      if x = y then 0 else replicaSign M x y * cEx x y) =
      2 * (constF S β D h - 3 * constG S β D h) := by
    let p₁₂ : Fin (2 * M) → Fin (2 * M) → ℝ := fun x y ↦
      if (x = a₁ ∧ y = a₂) ∨ (x = a₂ ∧ y = a₁) then constF S β D h + constG S β D h else 0
    let p_a : Fin (2 * M) → Fin (2 * M) → ℝ := fun x y ↦
      if (x = a₁ ∨ x = a₂) ∧ (y ≠ a₁ ∧ y ≠ a₂) then constG S β D h else 0
    let p_b : Fin (2 * M) → Fin (2 * M) → ℝ := fun x y ↦
      if (y = a₁ ∨ y = a₂) ∧ (x ≠ a₁ ∧ x ≠ a₂) then constG S β D h else 0
    have hcEx_split : ∀ x y, (if x = y then 0 else replicaSign M x y * cEx x y) =
        (if x = y then 0 else replicaSign M x y * p₁₂ x y) +
        (if x = y then 0 else replicaSign M x y * p_a x y) +
        (if x = y then 0 else replicaSign M x y * p_b x y) := by
      intro x y
      by_cases hxy : x = y
      · simp [hxy]
      · simp only [hxy, ↓reduceIte, cEx, p₁₂, p_a, p_b]
        by_cases hp : (x = a₁ ∧ y = a₂) ∨ (x = a₂ ∧ y = a₁)
        · have hx12 : ¬ ((x = a₁ ∨ x = a₂) ∧ (y ≠ a₁ ∧ y ≠ a₂)) := by
            rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
          have hy12 : ¬ ((y = a₁ ∨ y = a₂) ∧ (x ≠ a₁ ∧ x ≠ a₂)) := by
            rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
          simp [hp, hx12, hy12]
        · by_cases hx12 : x = a₁ ∨ x = a₂
          · have hy12 : y ≠ a₁ ∧ y ≠ a₂ := by
              rcases hx12 with rfl | rfl <;> refine ⟨fun h0 ↦ ?_, fun h0 ↦ ?_⟩ <;>
                subst h0 <;> first | exact hxy rfl | exact hp (by simp)
            simp [hx12, hy12]
          · rcases not_or.mp hx12 with ⟨hx1, hx2⟩
            simp [hx1, hx2]
    simp_rw [hcEx_split, Finset.sum_add_distrib]
    have hp12_sum : (∑ x : Fin (2 * M), ∑ y : Fin (2 * M),
        if x = y then 0 else replicaSign M x y * p₁₂ x y) =
        2 * (constF S β D h + constG S β D h) := by
      have h0 : ∀ x y, (if x = y then (0 : ℝ) else replicaSign M x y * p₁₂ x y) =
          (if x = a₁ ∧ y = a₂ then constF S β D h + constG S β D h else 0) +
          (if x = a₂ ∧ y = a₁ then constF S β D h + constG S β D h else 0) := fun x y ↦ by
        by_cases hxy : x = y
        · subst hxy
          simp only [↓reduceIte]
          by_cases h1 : x = a₁ ∧ x = a₂
          · exact False.elim (ha12 (h1.1.symm.trans h1.2))
          · by_cases h2 : x = a₂ ∧ x = a₁
            · exact False.elim (ha12 (h2.2.symm.trans h2.1))
            · simp [h1, h2]
        · simp only [hxy, ↓reduceIte, p₁₂]
          by_cases h1 : x = a₁ ∧ y = a₂ <;> by_cases h2 : x = a₂ ∧ y = a₁
          · exact False.elim (ha12 (h1.1.symm.trans h2.1))
          · rcases h1 with ⟨rfl, rfl⟩; simp [h2, replicaSign_def, ha1_lt, ha2_lt]
          · rcases h2 with ⟨rfl, rfl⟩; simp [h1, replicaSign_def, ha1_lt, ha2_lt]
          · simp [h1, h2]
      simp_rw [h0, Finset.sum_add_distrib]
      have ha1 : (∑ x : Fin (2 * M), ∑ y : Fin (2 * M),
          if x = a₁ ∧ y = a₂ then constF S β D h + constG S β D h else 0) =
          constF S β D h + constG S β D h := by simp [ite_and]
      have ha2 : (∑ x : Fin (2 * M), ∑ y : Fin (2 * M),
          if x = a₂ ∧ y = a₁ then constF S β D h + constG S β D h else 0) =
          constF S β D h + constG S β D h := by simp [ite_and]
      rw [ha1, ha2]; ring
    have hpa_sum : (∑ x : Fin (2 * M), ∑ y : Fin (2 * M),
        if x = y then 0 else replicaSign M x y * p_a x y) = -4 * constG S β D h := by
      have h0 : ∀ x : Fin (2 * M), (∑ y : Fin (2 * M),
          if x = y then 0 else replicaSign M x y * p_a x y) =
          (if x = a₁ then -2 * constG S β D h else 0) +
          (if x = a₂ then -2 * constG S β D h else 0) := fun x ↦ by
        by_cases hx1 : x = a₁
        · subst hx1; simp only [↓reduceIte, ha12]
          have hin : ∀ y : Fin (2 * M), (if a₁ = y then 0 else replicaSign M a₁ y * p_a a₁ y) =
              constG S β D h * (if a₁ = y ∨ y = a₂ then 0 else replicaSign M a₁ y) := fun y ↦ by
            by_cases hy1 : a₁ = y
            · simp [← hy1]
            · by_cases hy2 : y = a₂
              · simp [hy2, p_a]
              · simp [hy1, Ne.symm hy1, hy2, p_a]; ring
          simp_rw [hin, ← Finset.mul_sum, sum_replicaSign_fix_ne2 ha1_lt ha2_lt ha12]; ring
        · by_cases hx2 : x = a₂
          · subst hx2; simp only [↓reduceIte, hx1]
            have hin : ∀ y : Fin (2 * M), (if a₂ = y then 0 else replicaSign M a₂ y * p_a a₂ y) =
                constG S β D h * (if a₂ = y ∨ y = a₁ then 0 else replicaSign M a₂ y) := fun y ↦ by
              by_cases hy1 : a₂ = y
              · simp [← hy1]
              · by_cases hy2 : y = a₁
                · simp [hy2, p_a]
                · simp [hy1, Ne.symm hy1, hy2, p_a]; ring
            simp_rw [hin, ← Finset.mul_sum, sum_replicaSign_fix_ne2 ha2_lt ha1_lt ha12.symm]; ring
          · simp [hx1, hx2, p_a]
      simp_rw [h0, Finset.sum_add_distrib, Finset.sum_ite_eq']; simp; ring
    have hpb_sum : (∑ x : Fin (2 * M), ∑ y : Fin (2 * M),
        if x = y then 0 else replicaSign M x y * p_b x y) = -4 * constG S β D h := by
      rw [Finset.sum_comm]
      have heq : ∀ y x : Fin (2 * M), (if x = y then 0 else replicaSign M x y * p_b x y) =
          if y = x then 0 else replicaSign M y x * p_a y x := fun y x ↦ by
        by_cases hxy : x = y
        · simp [hxy]
        · simp [hxy, Ne.symm hxy, replicaSign_def, iff_comm, p_a, p_b]
      simp_rw [heq]; exact hpa_sum
    rw [hp12_sum, hpa_sum, hpb_sum]; ring
  have h_cEx_ss : (∑ x : Fin (2 * M), ∑ y : Fin (2 * M),
      if x = y then 0 else
        replicaSign M x y * (cEx x y * (singleSum x + singleSum y + pairHit x y))) =
      4 * constG S β D h * ∑ x, singleSum x := by
    have hterm : ∀ x y : Fin (2 * M),
        (if x = y then 0 else replicaSign M x y *
          (cEx x y * (singleSum x + singleSum y + pairHit x y))) =
        (if x = a₁ then constG S β D h * singleSum y else 0) +
        (if x = a₂ then constG S β D h * singleSum y else 0) +
        (if y = a₁ then constG S β D h * singleSum x else 0) +
        (if y = a₂ then constG S β D h * singleSum x else 0) := by
      intro x y
      by_cases hxy : x = y
      · subst hxy
        by_cases h1 : x = a₁
        · subst h1; simp [hs1]
        · by_cases h2 : x = a₂
          · subst h2; simp [hs2]
          · simp [h1, h2]
      · simp only [hxy, ↓reduceIte]
        have hs_lt : ∀ z : Fin (2 * M), M ≤ z.1 → singleSum z = 0 := fun z hz ↦
          Finset.sum_eq_zero fun u _ ↦ ite_zero_of_not fun hit ↦
            absurd (factorHits_derivCa_lt factors M rfl emb hemb hit) (not_lt.mpr hz)
        by_cases h12 : (x = a₁ ∧ y = a₂) ∨ (x = a₂ ∧ y = a₁)
        · rcases h12 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · simp [cEx, hs1, hs2, hp1, ha12, ha12.symm]
          · simp [cEx, hs1, hs2, hp2, ha12, ha12.symm]
        · by_cases hx1 : x = a₁
          · subst hx1
            have hy2 : y ≠ a₂ := fun h0 ↦ h12 (Or.inl ⟨rfl, h0⟩)
            simp only [cEx, ↓reduceIte, true_or, hs1, hp1, zero_add, add_zero, ha12, hy2]
            by_cases hylt : y.1 < M
            · simp [replicaSign_def, ha1_lt, hylt]
            · simp [hs_lt y (not_lt.mp hylt)]
          · by_cases hx2 : x = a₂
            · subst hx2
              have hy1 : y ≠ a₁ := fun h0 ↦ h12 (Or.inr ⟨rfl, h0⟩)
              simp only [cEx, ↓reduceIte, true_or, or_true, hs2, hp2, zero_add, add_zero,
                hx1, hy1]
              by_cases hylt : y.1 < M
              · simp [replicaSign_def, ha2_lt, hylt]
              · simp [hs_lt y (not_lt.mp hylt)]
            · by_cases hy1 : y = a₁
              · subst hy1
                simp only [cEx, ↓reduceIte, hx1, hx2, true_or, or_true, hs1, hp1r, add_zero, ha12]
                by_cases hxlt : x.1 < M
                · simp [replicaSign_def, hxlt, ha1_lt]
                · simp [hs_lt x (not_lt.mp hxlt)]
              · by_cases hy2 : y = a₂
                · subst hy2
                  simp only [cEx, ↓reduceIte, hx1, hx2, or_true, hs2, hp2r, add_zero, hy1]
                  by_cases hxlt : x.1 < M
                  · simp [replicaSign_def, hxlt, ha2_lt]
                  · simp [hs_lt x (not_lt.mp hxlt)]
                · simp [cEx, hx1, hx2, hy1, hy2]
    simp_rw [hterm, Finset.sum_add_distrib]
    have h1 : (∑ x : Fin (2 * M), ∑ y : Fin (2 * M),
        if x = a₁ then constG S β D h * singleSum y else 0) =
        constG S β D h * ∑ y, singleSum y := by simp [← Finset.mul_sum]
    have h2 : (∑ x : Fin (2 * M), ∑ y : Fin (2 * M),
        if x = a₂ then constG S β D h * singleSum y else 0) =
        constG S β D h * ∑ y, singleSum y := by simp [← Finset.mul_sum]
    have h3 : (∑ x : Fin (2 * M), ∑ y : Fin (2 * M),
        if y = a₁ then constG S β D h * singleSum x else 0) =
        constG S β D h * ∑ x, singleSum x := by simp [Finset.sum_ite_eq', ← Finset.mul_sum]
    have h4 : (∑ x : Fin (2 * M), ∑ y : Fin (2 * M),
        if y = a₂ then constG S β D h * singleSum x else 0) =
        constG S β D h * ∑ x, singleSum x := by simp [Finset.sum_ite_eq', ← Finset.mul_sum]
    rw [h1, h2, h3, h4]; ring
  rw [hdiag, h_sx, h_sy, h_pair, h_cEx, h_cEx_ss, hs_sum]
  ring

/-- Closed-form evaluation of the double replica sum of `coeffS * stInterCorrection`. -/
theorem lem_S_deriv_sum (S : ℕ) (β D h : ℝ) (N : ℕ)
    (factors : List (BasisIdx 0)) (t : Finset (Fin factors.length)) {v₀ : Fin factors.length}
    (hv₀ : v₀ ∉ t) (_hfs0 : factors.get v₀ = .s) :
    let M := 0 + 2 * factors.length
    let emb : Fin (0 + 2 * factors.length) ↪ Fin (4 * M) := Fin.castLEEmb (by omega)
    let j₁ := emb (freshR1 0 factors.length v₀)
    let cT := countT factors t; let cS := countS factors t
    β ^ 2 / 2 * ∑ a : Fin (2 * M), ∑ b : Fin (2 * M), replicaSign M a b *
        (coeffS S β D h j₁ (derivCaFun M a) (derivCaFun M b) *
          stInterCorrection S β D h N factors emb (derivCaFun M a) (derivCaFun M b) t -
         coeffS S β D h j₁ (derivNaFun M a) (derivNaFun M b) *
          stInterCorrection S β D h N factors emb (derivNaFun M a) (derivNaFun M b) t) =
      β ^ 2 / 2 * constD S β D h * nuST N S β D h cT (cS + 1) -
        β ^ 2 * constE S β D h * nuST N S β D h (cT + 1) cS +
        (cT : ℝ) * (β ^ 2 * (constK4 S β D h * scaledCovC1 N S β D h +
          2 * (constE S β D h - constK3 S β D h) * scaledVarA1 N S β D h +
          constK3 S β D h * scaledVarA2 N S β D h)) * nuST N S β D h (cT - 1) cS +
        (cS : ℝ) * (β ^ 2 * (1 / 2 * constK4 S β D h * scaledVarB1 N S β D h +
          (constE S β D h - constK3 S β D h) * scaledCovC1 N S β D h)) *
          nuST N S β D h cT (cS - 1) := by
  classical
  dsimp only
  let M := 0 + 2 * factors.length
  let emb : Fin (0 + 2 * factors.length) ↪ Fin (4 * M) := Fin.castLEEmb (by omega)
  have hemb : ∀ x, (emb x).1 = x.1 := fun _ ↦ rfl
  let a₁ := derivLiftM M (Fin.cast rfl (freshR1 0 factors.length v₀))
  have ha1_lt : a₁.1 < M := derivLiftM_lt M _
  have hca_na_eq : ∀ x y : Fin (2 * M),
      (derivCaFun M x = derivCaFun M y ↔ x = y) ∧
        (derivNaFun M x = derivNaFun M y ↔ x = y) := fun x y ↦
    ⟨(derivCa_inj M).eq_iff, (derivNa_inj M).eq_iff⟩
  have hj1 : emb (freshR1 0 factors.length v₀) = derivCaFun M a₁ :=
    (derivCa_liftM emb hemb _).symm
  have hnot_hit : ∀ u ∈ t, ¬ factorHits factors emb u (derivCaFun M a₁) := fun u hu ↦ by
    rw [← hj1]
    exact (not_factorHits_of_ne_r12 factors M rfl emb hemb (v₀ := v₀) (u := u)
      fun h0 ↦ hv₀ (h0 ▸ hu)).1
  let cT := countT factors t; let cS := countS factors t
  let singleTerm : Fin factors.length → ℝ := fun u ↦
    if factors.get u = .t then scaledVarA1 N S β D h * nuST N S β D h (cT - 1) cS
    else scaledCovC1 N S β D h * nuST N S β D h cT (cS - 1)
  let diagTerm : Fin factors.length → ℝ := fun u ↦
    if factors.get u = .t then scaledCovC1 N S β D h * nuST N S β D h (cT - 1) cS
    else scaledVarB1 N S β D h * nuST N S β D h cT (cS - 1)
  let singleSum : Fin (2 * M) → ℝ := fun x ↦
    ∑ u ∈ t, if factorHits factors emb u (derivCaFun M x) then singleTerm u else 0
  let diagSum : Fin (2 * M) → ℝ := fun x ↦
    ∑ u ∈ t, if factorHits factors emb u (derivCaFun M x) then diagTerm u else 0
  have hs1 : singleSum a₁ = 0 := Finset.sum_eq_zero fun u hu ↦ ite_zero_of_not (hnot_hit u hu)
  let pairHit : Fin (2 * M) → Fin (2 * M) → ℝ := fun x y ↦
    if ∃ u ∈ t, factorHits factors emb u (derivCaFun M x) ∧
        factorHits factors emb u (derivCaFun M y) then
      scaledVarA2 N S β D h * nuST N S β D h (cT - 1) cS else 0
  have hp1 : ∀ y, pairHit a₁ y = 0 := fun y ↦
    ite_zero_of_not fun ⟨u, hu, h1, _⟩ ↦ hnot_hit u hu h1
  have hp1r : ∀ x, pairHit x a₁ = 0 := fun x ↦
    ite_zero_of_not fun ⟨u, hu, _, h1⟩ ↦ hnot_hit u hu h1
  let cEx : Fin (2 * M) → Fin (2 * M) → ℝ := fun x y ↦
    if x = a₁ ∨ y = a₁ then constE S β D h else 0
  have hsplit_ab : ∀ x y : Fin (2 * M), replicaSign M x y *
      (coeffS S β D h (emb (freshR1 0 factors.length v₀)) (derivCaFun M x) (derivCaFun M y) *
          stInterCorrection S β D h N factors emb (derivCaFun M x) (derivCaFun M y) t -
        coeffS S β D h (emb (freshR1 0 factors.length v₀)) (derivNaFun M x) (derivNaFun M y) *
          stInterCorrection S β D h N factors emb (derivNaFun M x) (derivNaFun M y) t) =
      (if x = y then
        (if x = a₁ then constD S β D h * nuST N S β D h cT (cS + 1) else 0) +
          constK4 S β D h * diagSum x else 0) +
      (if x = y then 0 else replicaSign M x y *
        (constK3 S β D h * (singleSum x + singleSum y + pairHit x y) +
          cEx x y * nuST N S β D h (cT + 1) cS +
          cEx x y * (singleSum x + singleSum y + pairHit x y))) := by
    intro x y
    have hna_ne1 : ∀ z, derivNaFun M z ≠ emb (freshR1 0 factors.length v₀) := fun z ↦
      derivNa_ne_emb_r₁ factors M rfl emb hemb z v₀
    have hna_nh : ∀ u ∈ t, ¬ factorHits factors emb u (derivNaFun M x) ∧
        ¬ factorHits factors emb u (derivNaFun M y) := fun u _ ↦
      ⟨not_factorHits_derivNa factors M rfl emb hemb u x,
        not_factorHits_derivNa factors M rfl emb hemb u y⟩
    by_cases hxy : x = y
    · subst hxy
      have hna_st : stInterCorrection S β D h N factors emb (derivNaFun M x) (derivNaFun M x) t =
          nuST N S β D h cT (cS + 1) := by
        rw [stInterCorrection_eq_sum]
        simp only [↓reduceIte]
        rw [Finset.sum_eq_zero fun u _ ↦
            ite_zero_of_not (not_factorHits_derivNa factors M rfl emb hemb u x),
          add_zero]
      have hna_coeff : coeffS S β D h (emb (freshR1 0 factors.length v₀))
          (derivNaFun M x) (derivNaFun M x) = constK4 S β D h := by
        rw [coeffS_def]; simp only [↓reduceIte, hna_ne1, add_zero]
      rw [hna_st, hna_coeff, stInterCorrection_eq_sum, coeffS_def]
      simp only [↓reduceIte, hj1, (derivCa_inj M).eq_iff, replicaSign_def, one_mul]
      by_cases hx1 : x = a₁
      · subst hx1
        have hdx : diagSum a₁ = 0 := Finset.sum_eq_zero fun u hu ↦ ite_zero_of_not (hnot_hit u hu)
        simp only [↓reduceIte]
        dsimp only [diagSum, diagTerm, cT, cS] at hdx ⊢
        rw [hdx]; ring
      · simp only [hx1, ↓reduceIte, add_zero]
        dsimp only [diagSum, diagTerm, cT, cS]; ring
    · have hca_ne : derivCaFun M x ≠ derivCaFun M y := fun h0 ↦ hxy ((derivCa_inj M) h0)
      have hna_ne : derivNaFun M x ≠ derivNaFun M y := fun h0 ↦ hxy ((derivNa_inj M) h0)
      have hna_p : ¬ ∃ u ∈ t, factorHits factors emb u (derivNaFun M x) ∧
          factorHits factors emb u (derivNaFun M y) := fun ⟨u, hu, hx, _⟩ ↦ (hna_nh u hu).1 hx
      have hna_st : stInterCorrection S β D h N factors emb (derivNaFun M x) (derivNaFun M y) t =
          nuST N S β D h (cT + 1) cS := by
        rw [stInterCorrection_eq_sum]
        simp only [hna_ne, ↓reduceIte, hna_p]
        rw [Finset.sum_eq_zero fun u hu ↦ ite_zero_of_not (hna_nh u hu).1,
          Finset.sum_eq_zero fun u hu ↦ ite_zero_of_not (hna_nh u hu).2]
        ring
      have hna_coeff : coeffS S β D h (emb (freshR1 0 factors.length v₀))
          (derivNaFun M x) (derivNaFun M y) = constK3 S β D h := by
        rw [coeffS_def]; simp only [hna_ne, ↓reduceIte, hna_ne1, or_self, add_zero]
      rw [hna_st, hna_coeff, stInterCorrection_eq_sum, coeffS_def]
      simp only [hxy, hca_ne, ↓reduceIte, hj1, (derivCa_inj M).eq_iff]
      dsimp only [cEx, singleSum, pairHit, singleTerm, cT, cS]; ring
  rw [Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ hsplit_ab a b]
  simp only [Finset.sum_add_distrib]
  have hst : (BasisIdx.s : BasisIdx 0) ≠ .t := fun h0 ↦ by cases h0
  have hdiag : (∑ a : Fin (2 * M), ∑ b : Fin (2 * M), if a = b then
      (if a = a₁ then constD S β D h * nuST N S β D h cT (cS + 1) else 0) +
        constK4 S β D h * diagSum a else 0) =
      constD S β D h * nuST N S β D h cT (cS + 1) +
        constK4 S β D h * (2 * (cT : ℝ) * (scaledCovC1 N S β D h * nuST N S β D h (cT - 1) cS) +
          (cS : ℝ) * (scaledVarB1 N S β D h * nuST N S β D h cT (cS - 1))) := by
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.sum_add_distrib,
      ← Finset.mul_sum, Finset.sum_ite_eq']
    have hd_sum := sum_factorHits_single factors t M rfl emb hemb diagTerm
    have hd_t : (∑ u ∈ t with factors.get u = .t, 2 * diagTerm u) =
        2 * (cT : ℝ) * (scaledCovC1 N S β D h * nuST N S β D h (cT - 1) cS) := by
      have hin : ∀ u ∈ t.filter (fun u ↦ factors.get u = .t),
          2 * diagTerm u = 2 * (scaledCovC1 N S β D h * nuST N S β D h (cT - 1) cS) :=
        fun u hu ↦ by dsimp only [diagTerm]; rw [(Finset.mem_filter.mp hu).2]; simp [cT, cS]
      rw [Finset.sum_congr rfl hin, Finset.sum_const, ← countT_def, nsmul_eq_mul]; ring
    have hd_s : (∑ u ∈ t with factors.get u = .s, diagTerm u) =
        (cS : ℝ) * (scaledVarB1 N S β D h * nuST N S β D h cT (cS - 1)) := by
      have hin : ∀ u ∈ t.filter (fun u ↦ factors.get u = .s),
          diagTerm u = scaledVarB1 N S β D h * nuST N S β D h cT (cS - 1) :=
        fun u hu ↦ by dsimp only [diagTerm]; rw [(Finset.mem_filter.mp hu).2]; simp [hst, cT, cS]
      rw [Finset.sum_congr rfl hin, Finset.sum_const, ← countS_def, nsmul_eq_mul]
    rw [show (∑ x : Fin (2 * M), diagSum x) = _ from hd_sum, hd_t, hd_s]
  have hs_sum : (∑ x : Fin (2 * M), singleSum x) =
      2 * (cT : ℝ) * (scaledVarA1 N S β D h * nuST N S β D h (cT - 1) cS) +
        (cS : ℝ) * (scaledCovC1 N S β D h * nuST N S β D h cT (cS - 1)) := by
    have h0 := sum_factorHits_single factors t M rfl emb hemb singleTerm
    have ht : (∑ u ∈ t with factors.get u = .t, 2 * singleTerm u) =
        2 * (cT : ℝ) * (scaledVarA1 N S β D h * nuST N S β D h (cT - 1) cS) := by
      have hin : ∀ u ∈ t.filter (fun u ↦ factors.get u = .t),
          2 * singleTerm u = 2 * (scaledVarA1 N S β D h * nuST N S β D h (cT - 1) cS) :=
        fun u hu ↦ by dsimp only [singleTerm]; rw [(Finset.mem_filter.mp hu).2]; simp [cT, cS]
      rw [Finset.sum_congr rfl hin, Finset.sum_const, ← countT_def, nsmul_eq_mul]; ring
    have hs : (∑ u ∈ t with factors.get u = .s, singleTerm u) =
        (cS : ℝ) * (scaledCovC1 N S β D h * nuST N S β D h cT (cS - 1)) := by
      have hin : ∀ u ∈ t.filter (fun u ↦ factors.get u = .s),
          singleTerm u = scaledCovC1 N S β D h * nuST N S β D h cT (cS - 1) :=
        fun u hu ↦ by
          dsimp only [singleTerm]; rw [(Finset.mem_filter.mp hu).2]; simp [hst, cT, cS]
      rw [Finset.sum_congr rfl hin, Finset.sum_const, ← countS_def, nsmul_eq_mul]
    change _ = _; rw [h0, ht, hs]
  have hoff_parts : ∀ x y : Fin (2 * M), (if x = y then 0 else replicaSign M x y *
      (constK3 S β D h * (singleSum x + singleSum y + pairHit x y) +
        cEx x y * nuST N S β D h (cT + 1) cS +
        cEx x y * (singleSum x + singleSum y + pairHit x y))) =
      constK3 S β D h * (if x = y then 0 else replicaSign M x y * singleSum x) +
      constK3 S β D h * (if x = y then 0 else replicaSign M x y * singleSum y) +
      constK3 S β D h * (if x = y then 0 else replicaSign M x y * pairHit x y) +
      nuST N S β D h (cT + 1) cS * (if x = y then 0 else replicaSign M x y * cEx x y) +
      (if x = y then 0 else
        replicaSign M x y * (cEx x y * (singleSum x + singleSum y + pairHit x y))) :=
    fun x y ↦ by split_ifs <;> ring
  simp_rw [hoff_parts, Finset.sum_add_distrib, ← Finset.mul_sum]
  have h_sx : (∑ x : Fin (2 * M), ∑ y : Fin (2 * M),
      if x = y then 0 else replicaSign M x y * singleSum x) = - ∑ x, singleSum x := by
    simp_rw [show ∀ x y, (if x = y then (0 : ℝ) else replicaSign M x y * singleSum x) =
      (if x = y then 0 else replicaSign M x y) * singleSum x from fun x y ↦ by split_ifs <;> ring,
      ← Finset.sum_mul, sum_replicaSign_fix_ne]
    simp [Finset.sum_neg_distrib]
  have h_sy : (∑ x : Fin (2 * M), ∑ y : Fin (2 * M),
      if x = y then 0 else replicaSign M x y * singleSum y) = - ∑ y, singleSum y := by
    rw [Finset.sum_comm]
    simp_rw [show ∀ y x, (if x = y then (0 : ℝ) else replicaSign M x y * singleSum y) =
      (if y = x then 0 else replicaSign M y x) * singleSum y from fun y x ↦ by
        by_cases h0 : x = y
        · simp [h0]
        · simp [h0, Ne.symm h0, replicaSign_def, iff_comm],
      ← Finset.sum_mul, sum_replicaSign_fix_ne]
    simp [Finset.sum_neg_distrib]
  have h_pair : (∑ x : Fin (2 * M), ∑ y : Fin (2 * M),
      if x = y then 0 else replicaSign M x y * pairHit x y) =
      2 * (cT : ℝ) * (scaledVarA2 N S β D h * nuST N S β D h (cT - 1) cS) :=
    sum_pairHit_offdiag S β D h N factors t M rfl emb hemb
  have h_cEx : (∑ x : Fin (2 * M), ∑ y : Fin (2 * M),
      if x = y then 0 else replicaSign M x y * cEx x y) = -2 * constE S β D h := by
    have hsplit : ∀ x y : Fin (2 * M), (if x = y then 0 else replicaSign M x y * cEx x y) =
        (if x = a₁ then if x = y then 0 else replicaSign M x y * constE S β D h else 0) +
        (if y = a₁ then if x = y then 0 else replicaSign M x y * constE S β D h else 0) :=
      fun x y ↦ by
        by_cases hxy : x = y
        · simp [hxy]
        · by_cases hx : x = a₁ <;> by_cases hy : y = a₁ <;> simp [hxy, hx, hy, cEx]
    simp_rw [hsplit, Finset.sum_add_distrib]
    have h1 : (∑ x : Fin (2 * M), ∑ y : Fin (2 * M),
        if x = a₁ then if x = y then 0 else replicaSign M x y * constE S β D h else 0) =
        -constE S β D h := by
      have hin : ∀ x : Fin (2 * M), (∑ y : Fin (2 * M),
          if x = a₁ then if x = y then 0 else replicaSign M x y * constE S β D h else 0) =
          if x = a₁ then -constE S β D h else 0 := fun x ↦ by
        by_cases hx : x = a₁
        · subst hx
          simp only [↓reduceIte]
          simp_rw [show ∀ y, (if a₁ = y then (0 : ℝ) else
              replicaSign M a₁ y * constE S β D h) =
              (if a₁ = y then 0 else replicaSign M a₁ y) * constE S β D h from
            fun y ↦ by split_ifs <;> ring, ← Finset.sum_mul, sum_replicaSign_fix_ne]
          ring
        · simp [hx]
      simp_rw [hin, Finset.sum_ite_eq']; simp
    have h2 : (∑ x : Fin (2 * M), ∑ y : Fin (2 * M),
        if y = a₁ then if x = y then 0 else replicaSign M x y * constE S β D h else 0) =
        -constE S β D h := by
      rw [Finset.sum_comm]
      have hin : ∀ y : Fin (2 * M), (∑ x : Fin (2 * M),
          if y = a₁ then if x = y then 0 else replicaSign M x y * constE S β D h else 0) =
          if y = a₁ then -constE S β D h else 0 := fun y ↦ by
        by_cases hy : y = a₁
        · subst hy
          simp only [↓reduceIte]
          simp_rw [show ∀ x, (if x = a₁ then (0 : ℝ) else
              replicaSign M x a₁ * constE S β D h) =
              (if a₁ = x then 0 else replicaSign M a₁ x) * constE S β D h from
            fun x ↦ by by_cases h0 : x = a₁ <;> simp [h0, eq_comm, replicaSign_def, iff_comm],
            ← Finset.sum_mul, sum_replicaSign_fix_ne]
          ring
        · simp [hy]
      simp_rw [hin, Finset.sum_ite_eq']; simp
    rw [h1, h2]; ring
  have h_cEx_ss : (∑ x : Fin (2 * M), ∑ y : Fin (2 * M),
      if x = y then 0 else
        replicaSign M x y * (cEx x y * (singleSum x + singleSum y + pairHit x y))) =
      2 * constE S β D h * ∑ x, singleSum x := by
    have hterm : ∀ x y : Fin (2 * M),
        (if x = y then 0 else replicaSign M x y *
          (cEx x y * (singleSum x + singleSum y + pairHit x y))) =
        (if x = a₁ then constE S β D h * singleSum y else 0) +
        (if y = a₁ then constE S β D h * singleSum x else 0) := by
      intro x y
      by_cases hxy : x = y
      · subst hxy
        by_cases hx : x = a₁
        · subst hx; simp [hs1]
        · simp [hx]
      · simp only [hxy, ↓reduceIte]
        have hs_lt : ∀ z : Fin (2 * M), M ≤ z.1 → singleSum z = 0 := fun z hz ↦
          Finset.sum_eq_zero fun u _ ↦ ite_zero_of_not fun hit ↦
            absurd (factorHits_derivCa_lt factors M rfl emb hemb hit) (not_lt.mpr hz)
        by_cases hx : x = a₁
        · subst hx
          have hy : y ≠ a₁ := fun h0 ↦ hxy h0.symm
          simp only [cEx, true_or, ↓reduceIte, hs1, hp1, zero_add, add_zero, hy]
          by_cases hylt : y.1 < M
          · simp [replicaSign_def, ha1_lt, hylt]
          · simp [hs_lt y (not_lt.mp hylt)]
        · by_cases hy : y = a₁
          · subst hy
            simp only [cEx, hx, or_true, ↓reduceIte, hs1, hp1r, add_zero]
            by_cases hxlt : x.1 < M
            · simp [replicaSign_def, hxlt, ha1_lt]
            · simp [hs_lt x (not_lt.mp hxlt)]
          · simp [cEx, hx, hy]
    simp_rw [hterm, Finset.sum_add_distrib]
    have h1 : (∑ x : Fin (2 * M), ∑ y : Fin (2 * M),
        if x = a₁ then constE S β D h * singleSum y else 0) =
        constE S β D h * ∑ y, singleSum y := by simp [← Finset.mul_sum]
    have h2 : (∑ x : Fin (2 * M), ∑ y : Fin (2 * M),
        if y = a₁ then constE S β D h * singleSum x else 0) =
        constE S β D h * ∑ x, singleSum x := by simp [Finset.sum_ite_eq', ← Finset.mul_sum]
    rw [h1, h2]; ring
  rw [hdiag, h_sx, h_sy, h_pair, h_cEx, h_cEx_ss, hs_sum]
  ring

end Papers.arxiv_2312_15774
