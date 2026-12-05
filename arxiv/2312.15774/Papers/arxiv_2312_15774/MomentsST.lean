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

public import Papers.arxiv_2312_15774.DerivST
public import Papers.arxiv_2312_15774.CovMatrices

import Mathlib.Tactic

/-!
# Moments and Asymptotic Covariance of `(T, S)`

This module establishes the coupled cavity recursions for the disorder-only basis variables
`(T, S)`, derives their asymptotic variances and covariance (`A_0^2`, `B_0^2`, repaired `C_0`),
proves positive semidefiniteness of the limiting `2 × 2` covariance matrix `sigma0Matrix`, and
establishes Gaussian moment matching for all joint monomials `T^a S^b` in Section 4.3 of
Sheng–Wu (`arXiv:2312.15774v1`).

## Main declarations

- `lem_relation_ST`: coupled cavity recursions for `gSTSeq` (`\label{lem: relation ST}`).
- `thm_var_ST`: asymptotic variances `scaledVarA0`, `scaledVarB0` and repaired covariance
  `scaledCovC0` for `(T, S)` (`\label{thm: var ST}`).
- `posSemidef_sigma0Matrix`: positive semidefiniteness of `sigma0Matrix` via empirical Gram
  matrices (`\label{thm: ST moments}` proof).
- `thm_ST_moments`: Gaussian moment matching for `nuST N S β D h a b` (`\label{thm: ST moments}`).

## Source correspondence

- `main.tex` (`arXiv:2312.15774v1`): Section 4.3
  (`\label{lem: relation ST}`, `\label{thm: var ST}`, `\label{thm: ST moments}`).
-/

public section

open Finset Filter MeasureTheory
open scoped BigOperators Topology

namespace Papers.arxiv_2312_15774

open ProbabilityTheory

/-! ### 1. Disjoint Last-Spin Pair Sums for `stFactors` -/

private lemma freshEmb_eq_st (n L : ℕ) : freshEmb n L = Fin.castAddEmb (2 * L) := rfl

private lemma freshR1_eq_st (n L : ℕ) :
    freshR1 n L = fun v : Fin L ↦ ⟨n + 2 * v.1, by omega⟩ := rfl

private lemma freshR2_eq_st (n L : ℕ) :
    freshR2 n L = fun v : Fin L ↦ ⟨n + 2 * v.1 + 1, by omega⟩ := rfl

private lemma freshR1_val_st (n L : ℕ) (v : Fin L) : (freshR1 n L v).1 = n + 2 * v.1 := rfl

private lemma freshR2_val_st (n L : ℕ) (v : Fin L) : (freshR2 n L v).1 = n + 2 * v.1 + 1 := rfl

private lemma freshR1_ne_freshR2_st (L : ℕ) (v : Fin L) :
    freshR1 0 L v ≠ freshR2 0 L v := by
  intro h; have := congrArg Fin.val h; rw [freshR1_val_st, freshR2_val_st] at this; omega

private lemma freshR1_ne_freshR1_st {L : ℕ} {v u : Fin L} (hvu : v ≠ u) :
    freshR1 0 L v ≠ freshR1 0 L u := by
  intro h; apply hvu; apply Fin.ext
  have := congrArg Fin.val h; rw [freshR1_val_st, freshR1_val_st] at this; omega

private lemma freshR1_ne_freshR2_of_ne_st {L : ℕ} {v u : Fin L} (_hvu : v ≠ u) :
    freshR1 0 L v ≠ freshR2 0 L u := by
  intro h; have := congrArg Fin.val h; rw [freshR1_val_st, freshR2_val_st] at this; omega

private lemma freshR2_ne_freshR1_of_ne_st {L : ℕ} {v u : Fin L} (_hvu : v ≠ u) :
    freshR2 0 L v ≠ freshR1 0 L u := by
  intro h; have := congrArg Fin.val h; rw [freshR2_val_st, freshR1_val_st] at this; omega

private lemma freshR2_ne_freshR2_st {L : ℕ} {v u : Fin L} (hvu : v ≠ u) :
    freshR2 0 L v ≠ freshR2 0 L u := by
  intro h; apply hvu; apply Fin.ext
  have := congrArg Fin.val h; rw [freshR2_val_st, freshR2_val_st] at this; omega

private lemma countT_erase_of_s {factors : List (BasisIdx 0)} {t : Finset (Fin factors.length)}
    {v : Fin factors.length} (hv : v ∈ t) (hfs : factors.get v = .s) :
    countT factors (t.erase v) = countT factors t ∧
      countS factors (t.erase v) = countS factors t - 1 := by
  have ht : (t.erase v).filter (fun w ↦ factors.get w = .t) =
      t.filter (fun w ↦ factors.get w = .t) := by
    ext w; simp only [Finset.mem_filter, Finset.mem_erase]
    constructor
    · rintro ⟨⟨_, hw⟩, hwt⟩; exact ⟨hw, hwt⟩
    · rintro ⟨hw, hwt⟩; refine ⟨⟨?_, hw⟩, hwt⟩
      intro hEq; rw [hEq, hfs] at hwt; cases hwt
  have hs : (t.erase v).filter (fun w ↦ factors.get w = .s) =
      (t.filter (fun w ↦ factors.get w = .s)).erase v := by
    ext w; simp only [Finset.mem_filter, Finset.mem_erase]; tauto
  rw [countT_def, countT_def, ht, countS_def, countS_def, hs,
    Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hv, hfs⟩)]
  exact ⟨rfl, rfl⟩

private lemma nu0_sum_st_t {N S : ℕ} (hN : 1 ≤ N) {β : ℝ} (D h : ℝ)
    (hβ0 : 0 ≤ β) (hβ : β < betaTilde S) {a b : ℕ} (ha : 1 ≤ a) :
    let factors := stFactors a b
    let v₀ : Fin factors.length := ⟨0, by rw [stFactors_length]; omega⟩
    let t := (Finset.univ : Finset (Fin factors.length)).erase v₀
    let e := freshEmb 0 factors.length
    let r₁ := freshR1 0 factors.length
    let r₂ := freshR2 0 factors.length
    let p := fixedPointP S β D h
    let q := fixedPointQ S β D h
    (∑ u ∈ t,
      nu0 (N := N) (S := S) hN β D h (fun σ : Fin (0 + 2 * factors.length) → Config N S ↦
        basisLastSpinFactor hN p q e (factors.get v₀) (r₁ v₀) (r₂ v₀) σ *
          basisLastSpinFactor hN p q e (factors.get u) (r₁ u) (r₂ u) σ) *
      nuDisorderReplica (N := N) (S := S) β D h
        (fun g (σ : Fin 0 → Config N S) ↦
          ∏ v ∈ t.erase u, basisEvalGen β D h p q (factors.get v) g σ)) =
      ((a - 1 : ℕ) : ℝ) * constI3 S β D h * nuST N S β D h (a - 2) b +
        (b : ℝ) * constI5 S β D h * nuST N S β D h (a - 1) (b - 1) := by
  intro factors v₀ t e r₁ r₂ p q
  have hft0 : factors.get v₀ = .t := stFactors_get_lt ha
  have hc0 := countT_erase_of_t (Finset.mem_univ v₀) hft0
  rw [countT_stFactors, countS_stFactors] at hc0
  rw [← Finset.sum_filter_add_sum_filter_not t (fun u ↦ factors.get u = .t)]
  have hT : (∑ u ∈ t.filter (fun u ↦ factors.get u = .t),
      nu0 (N := N) (S := S) hN β D h (fun σ ↦
        basisLastSpinFactor hN p q e (factors.get v₀) (r₁ v₀) (r₂ v₀) σ *
          basisLastSpinFactor hN p q e (factors.get u) (r₁ u) (r₂ u) σ) *
      nuDisorderReplica (N := N) (S := S) β D h
        (fun g (σ : Fin 0 → Config N S) ↦
          ∏ v ∈ t.erase u, basisEvalGen β D h p q (factors.get v) g σ)) =
      ((a - 1 : ℕ) : ℝ) * constI3 S β D h * nuST N S β D h (a - 2) b := by
    have hcongr : ∀ u ∈ t.filter (fun u ↦ factors.get u = .t),
        nu0 (N := N) (S := S) hN β D h (fun σ ↦
          basisLastSpinFactor hN p q e (factors.get v₀) (r₁ v₀) (r₂ v₀) σ *
            basisLastSpinFactor hN p q e (factors.get u) (r₁ u) (r₂ u) σ) *
        nuDisorderReplica (N := N) (S := S) β D h
          (fun g (σ : Fin 0 → Config N S) ↦
            ∏ v ∈ t.erase u, basisEvalGen β D h p q (factors.get v) g σ) =
        constI3 S β D h * nuST N S β D h (a - 2) b := fun u hu ↦ by
      rcases Finset.mem_filter.mp hu with ⟨hut, hfu⟩
      have hvu : v₀ ≠ u := (Finset.ne_of_mem_erase hut).symm
      have hnu0 : nu0 (N := N) (S := S) hN β D h (fun σ ↦
          basisLastSpinFactor hN p q e (factors.get v₀) (r₁ v₀) (r₂ v₀) σ *
            basisLastSpinFactor hN p q e (factors.get u) (r₁ u) (r₂ u) σ) =
          constI3 S β D h := by
        rw [hft0, hfu]
        exact nu0_basisLastSpinFactor_t_t hN D h hβ0 hβ e
          (freshR1_ne_freshR2_st _ v₀) (freshR1_ne_freshR2_st _ u)
          (freshR1_ne_freshR1_st hvu) (freshR1_ne_freshR2_of_ne_st hvu)
          (freshR2_ne_freshR1_of_ne_st hvu) (freshR2_ne_freshR2_st hvu)
      have hcu := countT_erase_of_t hut hfu
      have hrest : nuDisorderReplica (N := N) (S := S) β D h
          (fun g (σ : Fin 0 → Config N S) ↦
            ∏ v ∈ t.erase u, basisEvalGen β D h p q (factors.get v) g σ) =
          nuST N S β D h (a - 2) b := by
        rw [show (fun g (σ : Fin 0 → Config N S) ↦
              ∏ v ∈ t.erase u, basisEvalGen β D h p q (factors.get v) g σ) =
            evalProd β D h factors (t.erase u) from
            funext fun g ↦ funext fun σ ↦ (evalProd_def β D h factors (t.erase u) g σ).symm,
          nuDisorderReplica_evalProd_st_eq, hcu.1, hcu.2, hc0.1, hc0.2, Nat.sub_sub]
      rw [hnu0, hrest]
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul, ← countT_def, hc0.1,
      mul_assoc]
  have hflt : t.filter (fun u ↦ ¬factors.get u = .t) =
      t.filter (fun u ↦ factors.get u = .s) := by
    ext u; simp only [Finset.mem_filter]
    exact ⟨fun ⟨hu, hnt⟩ ↦ ⟨hu, (basisIdx0_eq_t_or_s (factors.get u)).resolve_left hnt⟩,
      fun ⟨hu, hs⟩ ↦ ⟨hu, by rw [hs]; simp⟩⟩
  have hS : (∑ u ∈ t.filter (fun u ↦ ¬factors.get u = .t),
      nu0 (N := N) (S := S) hN β D h (fun σ ↦
        basisLastSpinFactor hN p q e (factors.get v₀) (r₁ v₀) (r₂ v₀) σ *
          basisLastSpinFactor hN p q e (factors.get u) (r₁ u) (r₂ u) σ) *
      nuDisorderReplica (N := N) (S := S) β D h
        (fun g (σ : Fin 0 → Config N S) ↦
          ∏ v ∈ t.erase u, basisEvalGen β D h p q (factors.get v) g σ)) =
      (b : ℝ) * constI5 S β D h * nuST N S β D h (a - 1) (b - 1) := by
    rw [hflt]
    have hcongr : ∀ u ∈ t.filter (fun u ↦ factors.get u = .s),
        nu0 (N := N) (S := S) hN β D h (fun σ ↦
          basisLastSpinFactor hN p q e (factors.get v₀) (r₁ v₀) (r₂ v₀) σ *
            basisLastSpinFactor hN p q e (factors.get u) (r₁ u) (r₂ u) σ) *
        nuDisorderReplica (N := N) (S := S) β D h
          (fun g (σ : Fin 0 → Config N S) ↦
            ∏ v ∈ t.erase u, basisEvalGen β D h p q (factors.get v) g σ) =
        constI5 S β D h * nuST N S β D h (a - 1) (b - 1) := fun u hu ↦ by
      rcases Finset.mem_filter.mp hu with ⟨hut, hfu⟩
      have hvu : v₀ ≠ u := (Finset.ne_of_mem_erase hut).symm
      have hnu0 : nu0 (N := N) (S := S) hN β D h (fun σ ↦
          basisLastSpinFactor hN p q e (factors.get v₀) (r₁ v₀) (r₂ v₀) σ *
            basisLastSpinFactor hN p q e (factors.get u) (r₁ u) (r₂ u) σ) =
          constI5 S β D h := by
        rw [hft0, hfu]
        exact nu0_basisLastSpinFactor_t_s hN D h hβ0 hβ e
          (freshR1_ne_freshR2_st _ v₀) (freshR1_ne_freshR1_st hvu)
          (freshR2_ne_freshR1_of_ne_st hvu)
      have hcu := countT_erase_of_s hut hfu
      have hrest : nuDisorderReplica (N := N) (S := S) β D h
          (fun g (σ : Fin 0 → Config N S) ↦
            ∏ v ∈ t.erase u, basisEvalGen β D h p q (factors.get v) g σ) =
          nuST N S β D h (a - 1) (b - 1) := by
        rw [show (fun g (σ : Fin 0 → Config N S) ↦
              ∏ v ∈ t.erase u, basisEvalGen β D h p q (factors.get v) g σ) =
            evalProd β D h factors (t.erase u) from
            funext fun g ↦ funext fun σ ↦ (evalProd_def β D h factors (t.erase u) g σ).symm,
          nuDisorderReplica_evalProd_st_eq, hcu.1, hcu.2, hc0.1, hc0.2]
      rw [hnu0, hrest]
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul, ← countS_def, hc0.2,
      mul_assoc]
  rw [hT, hS]

private lemma nu0_sum_st_s {N S : ℕ} (hN : 1 ≤ N) {β : ℝ} (D h : ℝ)
    (hβ0 : 0 ≤ β) (hβ : β < betaTilde S) {a b : ℕ} (hb : 1 ≤ b) :
    let factors := stFactors a b
    let v₀ : Fin factors.length := ⟨a, by rw [stFactors_length]; omega⟩
    let t := (Finset.univ : Finset (Fin factors.length)).erase v₀
    let e := freshEmb 0 factors.length
    let r₁ := freshR1 0 factors.length
    let r₂ := freshR2 0 factors.length
    let p := fixedPointP S β D h
    let q := fixedPointQ S β D h
    (∑ u ∈ t,
      nu0 (N := N) (S := S) hN β D h (fun σ : Fin (0 + 2 * factors.length) → Config N S ↦
        basisLastSpinFactor hN p q e (factors.get v₀) (r₁ v₀) (r₂ v₀) σ *
          basisLastSpinFactor hN p q e (factors.get u) (r₁ u) (r₂ u) σ) *
      nuDisorderReplica (N := N) (S := S) β D h
        (fun g (σ : Fin 0 → Config N S) ↦
          ∏ v ∈ t.erase u, basisEvalGen β D h p q (factors.get v) g σ)) =
      (a : ℝ) * constK3 S β D h * nuST N S β D h (a - 1) (b - 1) +
        ((b - 1 : ℕ) : ℝ) * constK4 S β D h * nuST N S β D h a (b - 2) := by
  intro factors v₀ t e r₁ r₂ p q
  have hfs0 : factors.get v₀ = .s := stFactors_get_ge le_rfl
  have hc0 := countT_erase_of_s (Finset.mem_univ v₀) hfs0
  rw [countT_stFactors, countS_stFactors] at hc0
  rw [← Finset.sum_filter_add_sum_filter_not t (fun u ↦ factors.get u = .t)]
  have hT : (∑ u ∈ t.filter (fun u ↦ factors.get u = .t),
      nu0 (N := N) (S := S) hN β D h (fun σ ↦
        basisLastSpinFactor hN p q e (factors.get v₀) (r₁ v₀) (r₂ v₀) σ *
          basisLastSpinFactor hN p q e (factors.get u) (r₁ u) (r₂ u) σ) *
      nuDisorderReplica (N := N) (S := S) β D h
        (fun g (σ : Fin 0 → Config N S) ↦
          ∏ v ∈ t.erase u, basisEvalGen β D h p q (factors.get v) g σ)) =
      (a : ℝ) * constK3 S β D h * nuST N S β D h (a - 1) (b - 1) := by
    have hcongr : ∀ u ∈ t.filter (fun u ↦ factors.get u = .t),
        nu0 (N := N) (S := S) hN β D h (fun σ ↦
          basisLastSpinFactor hN p q e (factors.get v₀) (r₁ v₀) (r₂ v₀) σ *
            basisLastSpinFactor hN p q e (factors.get u) (r₁ u) (r₂ u) σ) *
        nuDisorderReplica (N := N) (S := S) β D h
          (fun g (σ : Fin 0 → Config N S) ↦
            ∏ v ∈ t.erase u, basisEvalGen β D h p q (factors.get v) g σ) =
        constK3 S β D h * nuST N S β D h (a - 1) (b - 1) := fun u hu ↦ by
      rcases Finset.mem_filter.mp hu with ⟨hut, hfu⟩
      have hvu : v₀ ≠ u := (Finset.ne_of_mem_erase hut).symm
      have hnu0 : nu0 (N := N) (S := S) hN β D h (fun σ ↦
          basisLastSpinFactor hN p q e (factors.get v₀) (r₁ v₀) (r₂ v₀) σ *
            basisLastSpinFactor hN p q e (factors.get u) (r₁ u) (r₂ u) σ) =
          constK3 S β D h := by
        rw [hfs0, hfu]
        exact nu0_basisLastSpinFactor_s_t hN D h hβ0 hβ e
          (freshR1_ne_freshR2_st _ u) (freshR1_ne_freshR1_st hvu)
          (freshR1_ne_freshR2_of_ne_st hvu)
      have hcu := countT_erase_of_t hut hfu
      have hrest : nuDisorderReplica (N := N) (S := S) β D h
          (fun g (σ : Fin 0 → Config N S) ↦
            ∏ v ∈ t.erase u, basisEvalGen β D h p q (factors.get v) g σ) =
          nuST N S β D h (a - 1) (b - 1) := by
        rw [show (fun g (σ : Fin 0 → Config N S) ↦
              ∏ v ∈ t.erase u, basisEvalGen β D h p q (factors.get v) g σ) =
            evalProd β D h factors (t.erase u) from
            funext fun g ↦ funext fun σ ↦ (evalProd_def β D h factors (t.erase u) g σ).symm,
          nuDisorderReplica_evalProd_st_eq, hcu.1, hcu.2, hc0.1, hc0.2]
      rw [hnu0, hrest]
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul, ← countT_def, hc0.1,
      mul_assoc]
  have hflt : t.filter (fun u ↦ ¬factors.get u = .t) =
      t.filter (fun u ↦ factors.get u = .s) := by
    ext u; simp only [Finset.mem_filter]
    exact ⟨fun ⟨hu, hnt⟩ ↦ ⟨hu, (basisIdx0_eq_t_or_s (factors.get u)).resolve_left hnt⟩,
      fun ⟨hu, hs⟩ ↦ ⟨hu, by rw [hs]; simp⟩⟩
  have hS : (∑ u ∈ t.filter (fun u ↦ ¬factors.get u = .t),
      nu0 (N := N) (S := S) hN β D h (fun σ ↦
        basisLastSpinFactor hN p q e (factors.get v₀) (r₁ v₀) (r₂ v₀) σ *
          basisLastSpinFactor hN p q e (factors.get u) (r₁ u) (r₂ u) σ) *
      nuDisorderReplica (N := N) (S := S) β D h
        (fun g (σ : Fin 0 → Config N S) ↦
          ∏ v ∈ t.erase u, basisEvalGen β D h p q (factors.get v) g σ)) =
      ((b - 1 : ℕ) : ℝ) * constK4 S β D h * nuST N S β D h a (b - 2) := by
    rw [hflt]
    have hcongr : ∀ u ∈ t.filter (fun u ↦ factors.get u = .s),
        nu0 (N := N) (S := S) hN β D h (fun σ ↦
          basisLastSpinFactor hN p q e (factors.get v₀) (r₁ v₀) (r₂ v₀) σ *
            basisLastSpinFactor hN p q e (factors.get u) (r₁ u) (r₂ u) σ) *
        nuDisorderReplica (N := N) (S := S) β D h
          (fun g (σ : Fin 0 → Config N S) ↦
            ∏ v ∈ t.erase u, basisEvalGen β D h p q (factors.get v) g σ) =
        constK4 S β D h * nuST N S β D h a (b - 2) := fun u hu ↦ by
      rcases Finset.mem_filter.mp hu with ⟨hut, hfu⟩
      have hvu : v₀ ≠ u := (Finset.ne_of_mem_erase hut).symm
      have hnu0 : nu0 (N := N) (S := S) hN β D h (fun σ ↦
          basisLastSpinFactor hN p q e (factors.get v₀) (r₁ v₀) (r₂ v₀) σ *
            basisLastSpinFactor hN p q e (factors.get u) (r₁ u) (r₂ u) σ) =
          constK4 S β D h := by
        rw [hfs0, hfu]
        exact nu0_basisLastSpinFactor_s_s hN D h hβ0 hβ e (freshR1_ne_freshR1_st hvu)
      have hcu := countT_erase_of_s hut hfu
      have hrest : nuDisorderReplica (N := N) (S := S) β D h
          (fun g (σ : Fin 0 → Config N S) ↦
            ∏ v ∈ t.erase u, basisEvalGen β D h p q (factors.get v) g σ) =
          nuST N S β D h a (b - 2) := by
        rw [show (fun g (σ : Fin 0 → Config N S) ↦
              ∏ v ∈ t.erase u, basisEvalGen β D h p q (factors.get v) g σ) =
            evalProd β D h factors (t.erase u) from
            funext fun g ↦ funext fun σ ↦ (evalProd_def β D h factors (t.erase u) g σ).symm,
          nuDisorderReplica_evalProd_st_eq, hcu.1, hcu.2, hc0.1, hc0.2, Nat.sub_sub]
      rw [hnu0, hrest]
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul, ← countS_def, hc0.2,
      mul_assoc]
  rw [hT, hS]

/-! ### 2. Coupled Cavity Recursions for `(T, S)` (`\label{lem: relation ST}`) -/

private lemma gSTSeq_sub_two_left_mul (S : ℕ) (β D h : ℝ) (N : ℕ) {x y : ℤ}
    (hx : 1 ≤ x) (hy : 0 ≤ y) (c : ℝ) :
    ((x - 1 : ℤ) : ℝ) * c * gSTSeq S β D h N (x - 2, y) =
      ((x.toNat - 1 : ℕ) : ℝ) * c * nuST N S β D h (x.toNat - 2) y.toNat := by
  by_cases hx1 : x = 1
  · subst hx1; simp
  · have hx2 : 2 ≤ x := by omega
    have hx_sub : ((x.toNat - 1 : ℕ) : ℝ) = ((x - 1 : ℤ) : ℝ) := by exact_mod_cast (by omega :
      ((x.toNat - 1 : ℕ) : ℤ) = x - 1)
    have hgt : gSTSeq S β D h N (x - 2, y) = nuST N S β D h (x.toNat - 2) y.toNat := by
      rw [gSTSeq_def]
      simp only [show ¬(x - 2 < 0 ∨ y < 0) by omega, ↓reduceIte,
        show (x - 2).toNat = x.toNat - 2 from by omega]
    rw [hx_sub, hgt]

private lemma gSTSeq_sub_one_both_mul_right (S : ℕ) (β D h : ℝ) (N : ℕ) {x y : ℤ}
    (hx : 1 ≤ x) (hy : 0 ≤ y) (c : ℝ) :
    (y : ℝ) * c * gSTSeq S β D h N (x - 1, y - 1) =
      (y.toNat : ℝ) * c * nuST N S β D h (x.toNat - 1) (y.toNat - 1) := by
  by_cases hy0 : y = 0
  · subst hy0; simp
  · have hy1 : 1 ≤ y := by omega
    have hy_eq : (y.toNat : ℝ) = (y : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hy
    have hgt : gSTSeq S β D h N (x - 1, y - 1) = nuST N S β D h (x.toNat - 1) (y.toNat - 1) := by
      rw [gSTSeq_def]
      simp only [show ¬(x - 1 < 0 ∨ y - 1 < 0) by omega, ↓reduceIte,
        show (x - 1).toNat = x.toNat - 1 from by omega,
        show (y - 1).toNat = y.toNat - 1 from by omega]
    rw [hy_eq, hgt]

private lemma gSTSeq_sub_one_both_mul_left (S : ℕ) (β D h : ℝ) (N : ℕ) {x y : ℤ}
    (hx : 0 ≤ x) (hy : 1 ≤ y) (c : ℝ) :
    (x : ℝ) * c * gSTSeq S β D h N (x - 1, y - 1) =
      (x.toNat : ℝ) * c * nuST N S β D h (x.toNat - 1) (y.toNat - 1) := by
  by_cases hx0 : x = 0
  · subst hx0; simp
  · have hx1 : 1 ≤ x := by omega
    have hx_eq : (x.toNat : ℝ) = (x : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hx
    have hgt : gSTSeq S β D h N (x - 1, y - 1) = nuST N S β D h (x.toNat - 1) (y.toNat - 1) := by
      rw [gSTSeq_def]
      simp only [show ¬(x - 1 < 0 ∨ y - 1 < 0) by omega, ↓reduceIte,
        show (x - 1).toNat = x.toNat - 1 from by omega,
        show (y - 1).toNat = y.toNat - 1 from by omega]
    rw [hx_eq, hgt]

private lemma gSTSeq_sub_two_right_mul (S : ℕ) (β D h : ℝ) (N : ℕ) {x y : ℤ}
    (hx : 0 ≤ x) (hy : 1 ≤ y) (c : ℝ) :
    ((y - 1 : ℤ) : ℝ) * c * gSTSeq S β D h N (x, y - 2) =
      ((y.toNat - 1 : ℕ) : ℝ) * c * nuST N S β D h x.toNat (y.toNat - 2) := by
  by_cases hy1 : y = 1
  · subst hy1; simp
  · have hy2 : 2 ≤ y := by omega
    have hy_sub : ((y.toNat - 1 : ℕ) : ℝ) = ((y - 1 : ℤ) : ℝ) := by exact_mod_cast (by omega :
      ((y.toNat - 1 : ℕ) : ℤ) = y - 1)
    have hgt : gSTSeq S β D h N (x, y - 2) = nuST N S β D h x.toNat (y.toNat - 2) := by
      rw [gSTSeq_def]
      simp only [show ¬(x < 0 ∨ y - 2 < 0) by omega, ↓reduceIte,
        show (y - 2).toNat = y.toNat - 2 from by omega]
    rw [hy_sub, hgt]

/-- Coupled cavity recursions for `(T, S)` (`\label{lem: relation ST}`, lines 1860–1877):
valid uniformly for all `0 ≤ β < betaTilde S` (without dividing by `β ^ 2`). -/
theorem lem_relation_ST {S : ℕ} {β : ℝ} (D h : ℝ)
    (hβ0 : 0 ≤ β) (hβ : β < betaTilde S) :
    (∀ x y : ℤ, 1 ≤ x → 0 ≤ y →
      isOrderNO ((x + y : ℝ) + 1) (fun N ↦
        if 1 ≤ N then
          constM1 S β D h * gSTSeq S β D h N (x, y) -
            (β ^ 2 * constE S β D h * gSTSeq S β D h N (x - 1, y + 1) +
              ((x - 1 : ℤ) : ℝ) * (β ^ 2 * (constI5 S β D h * scaledCovC1 N S β D h +
                2 * (2 * constG S β D h - constI3 S β D h) * scaledVarA1 N S β D h +
                constI3 S β D h * scaledVarA2 N S β D h) +
                (1 / (N : ℝ)) * constI3 S β D h) * gSTSeq S β D h N (x - 2, y) +
              (y : ℝ) * (β ^ 2 * (1 / 2 * constI5 S β D h * scaledVarB1 N S β D h +
                (2 * constG S β D h - constI3 S β D h) * scaledCovC1 N S β D h) +
                (1 / (N : ℝ)) * constI5 S β D h) * gSTSeq S β D h N (x - 1, y - 1))
        else 0)) ∧
    (∀ x y : ℤ, 0 ≤ x → 1 ≤ y →
      isOrderNO ((x + y : ℝ) + 1) (fun N ↦
        if 1 ≤ N then
          constM2 S β D h * gSTSeq S β D h N (x, y) -
            (-(β ^ 2 * constE S β D h) * gSTSeq S β D h N (x + 1, y - 1) +
              (x : ℝ) * (β ^ 2 * (constK4 S β D h * scaledCovC1 N S β D h +
                2 * (constE S β D h - constK3 S β D h) * scaledVarA1 N S β D h +
                constK3 S β D h * scaledVarA2 N S β D h) +
                (1 / (N : ℝ)) * constK3 S β D h) * gSTSeq S β D h N (x - 1, y - 1) +
              ((y - 1 : ℤ) : ℝ) * (β ^ 2 * (1 / 2 * constK4 S β D h * scaledVarB1 N S β D h +
                (constE S β D h - constK3 S β D h) * scaledCovC1 N S β D h) +
                (1 / (N : ℝ)) * constK4 S β D h) * gSTSeq S β D h N (x, y - 2))
        else 0)) := by
  refine ⟨fun x y hx hy ↦ ?_, fun x y hx hy ↦ ?_⟩
  · let a := x.toNat; let b := y.toNat
    have ha : 1 ≤ a := by omega
    let factors := stFactors a b
    let v₀ : Fin factors.length := ⟨0, by rw [stFactors_length]; omega⟩
    have hcard : ((Finset.univ : Finset (Fin factors.length)).card : ℝ) + 1 = (x + y : ℝ) + 1 := by
      rw [Finset.card_univ, Fintype.card_fin, stFactors_length]
      have hxa : (a : ℝ) = (x : ℝ) := by exact_mod_cast Int.toNat_of_nonneg (by omega : 0 ≤ x)
      have hyb : (b : ℝ) = (y : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hy
      push_cast; linarith
    have hdec := general_cavity_decomp_decoupled_fresh D h hβ0 hβ factors Finset.univ
      (Finset.mem_univ v₀)
    rw [hcard] at hdec
    have hdrv := lem_derivative_T D h hβ0 hβ (a := a) (b := b) ha
    have hdeg : (a : ℝ) + (b : ℝ) + 1 = (x + y : ℝ) + 1 := by
      have hxa : (a : ℝ) = (x : ℝ) := by exact_mod_cast Int.toNat_of_nonneg (by omega : 0 ≤ x)
      have hyb : (b : ℝ) = (y : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hy
      linarith
    rw [hdeg] at hdrv
    refine (isOrderNO_congr fun N hN ↦ ?_).mp (isOrderNO_add hdec hdrv)
    simp only [hN, ↓reduceDIte, ↓reduceIte]
    have hprod : nuDisorderReplica (N := N) (S := S) β D h
        (fun g (σ : Fin 0 → Config N S) ↦
          ∏ v ∈ (Finset.univ : Finset (Fin factors.length)),
            basisEvalGen β D h (fixedPointP S β D h) (fixedPointQ S β D h)
              (factors.get v) g σ) = nuST N S β D h a b := by
      rw [show (fun g (σ : Fin 0 → Config N S) ↦
            ∏ v ∈ (Finset.univ : Finset (Fin factors.length)),
              basisEvalGen β D h (fixedPointP S β D h) (fixedPointQ S β D h)
                (factors.get v) g σ) = evalProd β D h factors Finset.univ from
            funext fun g ↦ funext fun σ ↦ (evalProd_def β D h factors Finset.univ g σ).symm,
        nuDisorderReplica_evalProd_st_eq, countT_stFactors, countS_stFactors]
    have hsum := nu0_sum_st_t hN D h hβ0 hβ (a := a) (b := b) ha
    have hg0 : gSTSeq S β D h N (x, y) = nuST N S β D h a b := by
      rw [gSTSeq_def]; simp only [show ¬(x < 0 ∨ y < 0) by omega, ↓reduceIte]; rfl
    have hg1 : gSTSeq S β D h N (x - 1, y + 1) = nuST N S β D h (a - 1) (b + 1) := by
      rw [gSTSeq_def]
      simp only [show ¬(x - 1 < 0 ∨ y + 1 < 0) by omega, ↓reduceIte,
        show (x - 1).toNat = a - 1 from by omega, show (y + 1).toNat = b + 1 from by omega]
    have hg2 := gSTSeq_sub_two_left_mul S β D h N hx hy
      (β ^ 2 * (constI5 S β D h * scaledCovC1 N S β D h +
        2 * (2 * constG S β D h - constI3 S β D h) * scaledVarA1 N S β D h +
        constI3 S β D h * scaledVarA2 N S β D h) + (1 / (N : ℝ)) * constI3 S β D h)
    have hg3 := gSTSeq_sub_one_both_mul_right S β D h N hx hy
      (β ^ 2 * (1 / 2 * constI5 S β D h * scaledVarB1 N S β D h +
        (2 * constG S β D h - constI3 S β D h) * scaledCovC1 N S β D h) +
        (1 / (N : ℝ)) * constI5 S β D h)
    have ha1 : ((a - 1 : ℕ) : ℝ) = (a : ℝ) - 1 := by rw [Nat.cast_sub ha, Nat.cast_one]
    dsimp only [factors, v₀] at hprod hsum ⊢
    simp only [freshEmb_eq_st, freshR1_eq_st, freshR2_eq_st] at hsum ⊢
    rw [hprod, hsum, hg0, hg1, hg2, hg3, constM1_def, ha1]
    ring
  · let a := x.toNat; let b := y.toNat
    have hb : 1 ≤ b := by omega
    let factors := stFactors a b
    let v₀ : Fin factors.length := ⟨a, by rw [stFactors_length]; omega⟩
    have hcard : ((Finset.univ : Finset (Fin factors.length)).card : ℝ) + 1 = (x + y : ℝ) + 1 := by
      rw [Finset.card_univ, Fintype.card_fin, stFactors_length]
      have hxa : (a : ℝ) = (x : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hx
      have hyb : (b : ℝ) = (y : ℝ) := by exact_mod_cast Int.toNat_of_nonneg (by omega : 0 ≤ y)
      push_cast; linarith
    have hdec := general_cavity_decomp_decoupled_fresh D h hβ0 hβ factors Finset.univ
      (Finset.mem_univ v₀)
    rw [hcard] at hdec
    have hdrv := lem_derivative_S D h hβ0 hβ (a := a) (b := b) hb
    have hdeg : (a : ℝ) + (b : ℝ) + 1 = (x + y : ℝ) + 1 := by
      have hxa : (a : ℝ) = (x : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hx
      have hyb : (b : ℝ) = (y : ℝ) := by exact_mod_cast Int.toNat_of_nonneg (by omega : 0 ≤ y)
      linarith
    rw [hdeg] at hdrv
    refine (isOrderNO_congr fun N hN ↦ ?_).mp (isOrderNO_add hdec hdrv)
    simp only [hN, ↓reduceDIte, ↓reduceIte]
    have hprod : nuDisorderReplica (N := N) (S := S) β D h
        (fun g (σ : Fin 0 → Config N S) ↦
          ∏ v ∈ (Finset.univ : Finset (Fin factors.length)),
            basisEvalGen β D h (fixedPointP S β D h) (fixedPointQ S β D h)
              (factors.get v) g σ) = nuST N S β D h a b := by
      rw [show (fun g (σ : Fin 0 → Config N S) ↦
            ∏ v ∈ (Finset.univ : Finset (Fin factors.length)),
              basisEvalGen β D h (fixedPointP S β D h) (fixedPointQ S β D h)
                (factors.get v) g σ) = evalProd β D h factors Finset.univ from
            funext fun g ↦ funext fun σ ↦ (evalProd_def β D h factors Finset.univ g σ).symm,
        nuDisorderReplica_evalProd_st_eq, countT_stFactors, countS_stFactors]
    have hsum := nu0_sum_st_s hN D h hβ0 hβ (a := a) (b := b) hb
    have hg0 : gSTSeq S β D h N (x, y) = nuST N S β D h a b := by
      rw [gSTSeq_def]; simp only [show ¬(x < 0 ∨ y < 0) by omega, ↓reduceIte]; rfl
    have hg1 : gSTSeq S β D h N (x + 1, y - 1) = nuST N S β D h (a + 1) (b - 1) := by
      rw [gSTSeq_def]
      simp only [show ¬(x + 1 < 0 ∨ y - 1 < 0) by omega, ↓reduceIte,
        show (x + 1).toNat = a + 1 from by omega, show (y - 1).toNat = b - 1 from by omega]
    have hg2 := gSTSeq_sub_one_both_mul_left S β D h N hx hy
      (β ^ 2 * (constK4 S β D h * scaledCovC1 N S β D h +
        2 * (constE S β D h - constK3 S β D h) * scaledVarA1 N S β D h +
        constK3 S β D h * scaledVarA2 N S β D h) + (1 / (N : ℝ)) * constK3 S β D h)
    have hg3 := gSTSeq_sub_two_right_mul S β D h N hx hy
      (β ^ 2 * (1 / 2 * constK4 S β D h * scaledVarB1 N S β D h +
        (constE S β D h - constK3 S β D h) * scaledCovC1 N S β D h) +
        (1 / (N : ℝ)) * constK4 S β D h)
    have hb1 : ((b - 1 : ℕ) : ℝ) = (b : ℝ) - 1 := by rw [Nat.cast_sub hb, Nat.cast_one]
    dsimp only [factors, v₀] at hprod hsum ⊢
    simp only [freshEmb_eq_st, freshR1_eq_st, freshR2_eq_st] at hsum ⊢
    rw [hprod, hsum, hg0, hg1, hg2, hg3, constM2_def, hb1]
    ring

/-! ### 3. Algebraic Consistency, Variances, and Covariance (`\label{thm: var ST}`) -/

private lemma st_consistency_nonneg (N S : ℕ) {β : ℝ} (D h : ℝ) (hN : 1 ≤ N)
    (hβ0 : 0 ≤ β) (hβ : β < betaTilde S) :
    let M1 := constM1 S β D h
    let M2 := constM2 S β D h
    let A2sq := scaledVarA2 N S β D h
    let A1sq := scaledVarA1 N S β D h
    let B1sq := scaledVarB1 N S β D h
    let C1sq := scaledCovC1 N S β D h
    let α2 := (1 / M1) * (β ^ 2 * (constI5 S β D h * C1sq +
      2 * (2 * constG S β D h - constI3 S β D h) * A1sq +
      constI3 S β D h * A2sq) + (1 / (N : ℝ)) * constI3 S β D h)
    let α1 := (1 / M1) * (β ^ 2 * (1 / 2 * constI5 S β D h * B1sq +
      (2 * constG S β D h - constI3 S β D h) * C1sq) + (1 / (N : ℝ)) * constI5 S β D h)
    let α0 := β ^ 2 * constE S β D h / M1
    let β2 := (1 / M2) * (β ^ 2 * (1 / 2 * constK4 S β D h * B1sq +
      (constE S β D h - constK3 S β D h) * C1sq) + (1 / (N : ℝ)) * constK4 S β D h)
    let β1 := (1 / M2) * (β ^ 2 * (constK4 S β D h * C1sq +
      2 * (constE S β D h - constK3 S β D h) * A1sq +
      constK3 S β D h * A2sq) + (1 / (N : ℝ)) * constK3 S β D h)
    let β0 := -(β ^ 2 * constE S β D h / M2)
    α1 + α0 * β2 = β1 + β0 * α2 ∧
      (α2 + α0 * β1) / (1 - α0 * β0) = scaledVarA0 N S β D h ∧
      (β2 + β0 * α1) / (1 - α0 * β0) = scaledVarB0 N S β D h ∧
      (α1 + α0 * β2) / (1 - α0 * β0) = scaledCovC0 N S β D h := by
  intro M1 M2 A2sq A1sq B1sq C1sq α2 α1 α0 β2 β1 β0
  rcases eq_or_lt_of_le hβ0 with rfl | hβpos
  · have hM1 : M1 = 1 := by simp [M1, constM1_def]
    have hM2 : M2 = 1 := by simp [M2, constM2_def]
    have hM : constM S 0 D h = 1 := by simp [constM_def, constM1_def, constM2_def]
    have hI5K3 : constI5 S 0 D h = constK3 S 0 D h := constI5_eq_constK3 S D h le_rfl hβ
    have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    dsimp only [α2, α1, α0, β2, β1, β0]
    rw [hM1, hM2, scaledVarA0_def, varA0_def, scaledVarB0_def, varB0_def,
      scaledCovC0_def, covC0_def, hM,
      show constM1 S 0 D h = 1 from hM1, show constM2 S 0 D h = 1 from hM2, hI5K3]
    refine ⟨by ring, by ring, by ring, by ring⟩
  · have hst := st_consistency N S D h hN hβpos hβ
    have hβne : β ≠ 0 := hβpos.ne'
    have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hM1ne : M1 ≠ 0 := (constM1_pos S D h hβ0 hβ).ne'
    have hM2ne : M2 ≠ 0 := (constM2_pos S D h hβ0 hβ).ne'
    have hα2 : α2 = (β ^ 2 / M1) * (constI5 S β D h * C1sq +
        2 * (2 * constG S β D h - constI3 S β D h) * A1sq +
        constI3 S β D h * A2sq + 1 / (β ^ 2 * (N : ℝ)) * constI3 S β D h) := by
      dsimp only [α2]; field_simp [hβne, hN0, hM1ne]
    have hα1 : α1 = (β ^ 2 / M1) * (1 / 2 * constI5 S β D h * B1sq +
        (2 * constG S β D h - constI3 S β D h) * C1sq +
        1 / (β ^ 2 * (N : ℝ)) * constI5 S β D h) := by
      dsimp only [α1]; field_simp [hβne, hN0, hM1ne]
    have hβ2 : β2 = (β ^ 2 / M2) * (1 / 2 * constK4 S β D h * B1sq +
        (constE S β D h - constK3 S β D h) * C1sq +
        1 / (β ^ 2 * (N : ℝ)) * constK4 S β D h) := by
      dsimp only [β2]; field_simp [hβne, hN0, hM2ne]
    have hβ1 : β1 = (β ^ 2 / M2) * (constK4 S β D h * C1sq +
        2 * (constE S β D h - constK3 S β D h) * A1sq +
        constK3 S β D h * A2sq + 1 / (β ^ 2 * (N : ℝ)) * constK3 S β D h) := by
      dsimp only [β1]; field_simp [hβne, hN0, hM2ne]
    rw [hα2, hα1, hβ2, hβ1]
    exact hst

private lemma st_decoupled_recursions {S : ℕ} {β : ℝ} (D h : ℝ)
    (hβ0 : 0 ≤ β) (hβ : β < betaTilde S) :
    let f : ℕ → ℤ × ℤ → ℝ := fun N xy ↦ if 1 ≤ N then gSTSeq S β D h N xy else 0
    (∀ x y : ℤ, 1 ≤ x → 0 ≤ y →
      isOrderNO ((x + y : ℝ) + 1) (fun N ↦ f N (x, y) -
        (((x - 1 : ℤ) : ℝ) * scaledVarA0 N S β D h * f N (x - 2, y) +
          (y : ℝ) * scaledCovC0 N S β D h * f N (x - 1, y - 1)))) ∧
    (∀ x y : ℤ, 0 ≤ x → 1 ≤ y →
      isOrderNO ((x + y : ℝ) + 1) (fun N ↦ f N (x, y) -
        (((y - 1 : ℤ) : ℝ) * scaledVarB0 N S β D h * f N (x, y - 2) +
          (x : ℝ) * scaledCovC0 N S β D h * f N (x - 1, y - 1)))) := by
  intro f
  let M1 := constM1 S β D h; let M2 := constM2 S β D h
  have hM1_pos := constM1_pos S D h hβ0 hβ
  have hM2_pos := constM2_pos S D h hβ0 hβ
  have hM_pos := constM_pos S D h hβ0 hβ
  let α₀ : ℕ → ℝ := fun _ ↦ β ^ 2 * constE S β D h / M1
  let α₁ : ℕ → ℝ := fun N ↦ (1 / M1) * (β ^ 2 * (1 / 2 * constI5 S β D h * scaledVarB1 N S β D h +
      (2 * constG S β D h - constI3 S β D h) * scaledCovC1 N S β D h) +
      (1 / (N : ℝ)) * constI5 S β D h)
  let α₂ : ℕ → ℝ := fun N ↦ (1 / M1) * (β ^ 2 * (constI5 S β D h * scaledCovC1 N S β D h +
      2 * (2 * constG S β D h - constI3 S β D h) * scaledVarA1 N S β D h +
      constI3 S β D h * scaledVarA2 N S β D h) + (1 / (N : ℝ)) * constI3 S β D h)
  let β₀ : ℕ → ℝ := fun _ ↦ -(β ^ 2 * constE S β D h / M2)
  let β₁ : ℕ → ℝ := fun N ↦ (1 / M2) * (β ^ 2 * (constK4 S β D h * scaledCovC1 N S β D h +
      2 * (constE S β D h - constK3 S β D h) * scaledVarA1 N S β D h +
      constK3 S β D h * scaledVarA2 N S β D h) + (1 / (N : ℝ)) * constK3 S β D h)
  let β₂ : ℕ → ℝ := fun N ↦ (1 / M2) * (β ^ 2 * (1 / 2 * constK4 S β D h * scaledVarB1 N S β D h +
      (constE S β D h - constK3 S β D h) * scaledCovC1 N S β D h) +
      (1 / (N : ℝ)) * constK4 S β D h)
  have hbdd : ∃ B ≥ 0, ∀ N, 1 ≤ N → |α₀ N| ≤ B ∧ |β₀ N| ≤ B :=
    ⟨max |α₀ 0| |β₀ 0|, by positivity, fun _ _ ↦ ⟨le_max_left _ _, le_max_right _ _⟩⟩
  have hden : ∃ c₀ > 0, ∀ N, 1 ≤ N → c₀ ≤ |1 - α₀ N * β₀ N| :=
    ⟨constM S β D h / (M1 * M2), div_pos hM_pos (mul_pos hM1_pos hM2_pos), fun _ _ ↦ by
      have heq : 1 - α₀ 0 * β₀ 0 = constM S β D h / (M1 * M2) := by
        dsimp only [α₀, β₀, M1, M2]; rw [constM_def]
        field_simp [hM1_pos.ne', hM2_pos.ne']; ring
      dsimp only [α₀, β₀]; rw [heq, abs_of_pos (div_pos hM_pos (mul_pos hM1_pos hM2_pos))]⟩
  have hrel := lem_relation_ST D h hβ0 hβ
  have hrec1 : ∀ x y : ℤ, 1 ≤ x → 0 ≤ y → isOrderNO ((x + y : ℝ) + 0 + 1) (fun N ↦ f N (x, y) -
      (α₂ N * ((x - 1 : ℤ) : ℝ) * f N (x - 2, y) +
        α₁ N * (y : ℝ) * f N (x - 1, y - 1) + α₀ N * f N (x - 1, y + 1))) := fun x y hx hy ↦ by
    rw [add_zero]
    refine (isOrderNO_congr fun N hN ↦ ?_).mp (isOrderNO_const_mul M1⁻¹ (hrel.1 x y hx hy))
    simp only [f, hN, ↓reduceIte]; dsimp only [α₂, α₁, α₀]
    linear_combination gSTSeq S β D h N (x, y) * inv_mul_cancel₀ hM1_pos.ne'
  have hrec2 : ∀ x y : ℤ, 0 ≤ x → 1 ≤ y → isOrderNO ((x + y : ℝ) + 0 + 1) (fun N ↦ f N (x, y) -
      (β₂ N * ((y - 1 : ℤ) : ℝ) * f N (x, y - 2) +
        β₁ N * (x : ℝ) * f N (x - 1, y - 1) + β₀ N * f N (x + 1, y - 1))) := fun x y hx hy ↦ by
    rw [add_zero]
    refine (isOrderNO_congr fun N hN ↦ ?_).mp (isOrderNO_const_mul M2⁻¹ (hrel.2 x y hx hy))
    simp only [f, hN, ↓reduceIte]; dsimp only [β₂, β₁, β₀]
    linear_combination gSTSeq S β D h N (x, y) * inv_mul_cancel₀ hM2_pos.ne'
  have hrc := lem_recurse_condition hbdd hden
    (fun N hN ↦ (st_consistency_nonneg N S D h hN hβ0 hβ).1) hrec1 hrec2
  refine ⟨fun x y hx hy ↦ ?_, fun x y hx hy ↦ ?_⟩
  · have h1 := hrc.1 x y hx hy
    rw [add_zero] at h1
    refine (isOrderNO_congr fun N hN ↦ ?_).mp h1
    have hcons := st_consistency_nonneg N S D h hN hβ0 hβ
    rw [recurseC20_def, recurseC11_def, hcons.2.1, hcons.2.2.2]
  · have h2 := hrc.2 x y hx hy
    rw [add_zero] at h2
    refine (isOrderNO_congr fun N hN ↦ ?_).mp h2
    have hcons := st_consistency_nonneg N S D h hN hβ0 hβ
    rw [recurseC02_def, recurseC11_def, hcons.2.2.1, hcons.2.2.2]

private lemma nuST_zero_zero (N S : ℕ) (β D h : ℝ) : nuST N S β D h 0 0 = 1 := by
  rw [nuST_def]; simp

/-- Second-moment asymptotic formulas for `(T, S)` (`\label{thm: var ST}`, lines 1944–1960, with
the repaired factor `1 / 2` in `scaledCovC0` — see `ErrataMoments.lean`). -/
theorem thm_var_ST {S : ℕ} {β : ℝ} (D h : ℝ) (hβ0 : 0 ≤ β) (hβ : β < betaTilde S) :
    isOrderNO 3 (fun N ↦ if 1 ≤ N then nuST N S β D h 2 0 - scaledVarA0 N S β D h else 0) ∧
    isOrderNO 3 (fun N ↦ if 1 ≤ N then nuST N S β D h 0 2 - scaledVarB0 N S β D h else 0) ∧
    isOrderNO 3 (fun N ↦ if 1 ≤ N then nuST N S β D h 1 1 - scaledCovC0 N S β D h else 0) := by
  obtain ⟨hr1, hr2⟩ := st_decoupled_recursions D h hβ0 hβ
  refine ⟨?_, ?_, ?_⟩
  · have h20 := hr1 2 0 (by norm_num) (by norm_num)
    rw [show ((2 : ℤ) + (0 : ℤ) : ℝ) + 1 = 3 from by norm_num] at h20
    refine (isOrderNO_congr fun N hN ↦ ?_).mp h20
    simp only [hN, ↓reduceIte, show (2 : ℤ) - 1 = 1 from rfl, show (2 : ℤ) - 2 = 0 from rfl,
      Int.cast_one, Int.cast_zero, one_mul, mul_one, zero_mul, add_zero, gSTSeq_def,
      show ¬((2 : ℤ) < 0 ∨ (0 : ℤ) < 0) from by decide,
      show ¬((0 : ℤ) < 0 ∨ (0 : ℤ) < 0) from by decide,
      show (2 : ℤ).toNat = 2 from rfl, Int.toNat_zero, nuST_zero_zero]
  · have h02 := hr2 0 2 (by norm_num) (by norm_num)
    rw [show ((0 : ℤ) + (2 : ℤ) : ℝ) + 1 = 3 from by norm_num] at h02
    refine (isOrderNO_congr fun N hN ↦ ?_).mp h02
    simp only [hN, ↓reduceIte, show (2 : ℤ) - 1 = 1 from rfl, show (2 : ℤ) - 2 = 0 from rfl,
      Int.cast_one, Int.cast_zero, one_mul, mul_one, zero_mul, add_zero, gSTSeq_def,
      show ¬((0 : ℤ) < 0 ∨ (2 : ℤ) < 0) from by decide,
      show ¬((0 : ℤ) < 0 ∨ (0 : ℤ) < 0) from by decide,
      show (2 : ℤ).toNat = 2 from rfl, Int.toNat_zero, nuST_zero_zero]
  · have h11 := hr1 1 1 (by norm_num) (by norm_num)
    rw [show ((1 : ℤ) + (1 : ℤ) : ℝ) + 1 = 3 from by norm_num] at h11
    refine (isOrderNO_congr fun N hN ↦ ?_).mp h11
    simp only [hN, ↓reduceIte, show (1 : ℤ) - 1 = 0 from rfl,
      Int.cast_one, Int.cast_zero, one_mul, mul_one, zero_mul, zero_add, gSTSeq_def,
      show ¬((1 : ℤ) < 0 ∨ (1 : ℤ) < 0) from by decide,
      show ¬((0 : ℤ) < 0 ∨ (0 : ℤ) < 0) from by decide,
      show (1 : ℤ).toNat = 1 from rfl, Int.toNat_zero, nuST_zero_zero]

/-! ### 4. PSD of `sigma0Matrix` and Gaussian Moments (`\label{thm: ST moments}`) -/

private lemma nuST_quadForm_nonneg (N S : ℕ) (β D h : ℝ) (v : Fin 2 → ℝ) :
    0 ≤ (v 0) ^ 2 * nuST N S β D h 2 0 + 2 * v 0 * v 1 * nuST N S β D h 1 1 +
      (v 1) ^ 2 * nuST N S β D h 0 2 := by
  let q := fixedPointQ S β D h
  let p := fixedPointP S β D h
  let fT : Disorder N → ℝ := fun g ↦ basisTGen (S := S) β D h q g
  let fS : Disorder N → ℝ := fun g ↦ basisSGen (S := S) β D h p g
  have hT_cont : Continuous fT := by
    have h0 := continuous_basisEvalGen (N := N) (S := S) (n := 0) β D h p q .t Fin.elim0
    simpa [fT, basisEvalGen_t] using h0
  have hS_cont : Continuous fS := by
    have h0 := continuous_basisEvalGen (N := N) (S := S) (n := 0) β D h p q .s Fin.elim0
    simpa [fS, basisEvalGen_s] using h0
  have hT_bdd : ∀ g, |fT g| ≤ (S : ℝ) ^ 2 + |q| := fun g ↦ abs_basisTGen_le β D h q g
  have hS_bdd : ∀ g, |fS g| ≤ (S : ℝ) ^ 2 + |p| := fun g ↦ abs_basisSGen_le β D h p g
  let CT : ℝ := (S : ℝ) ^ 2 + |q|
  let CS : ℝ := (S : ℝ) ^ 2 + |p|
  have hCT : 0 ≤ CT := by positivity
  have hCS : 0 ≤ CS := by positivity
  have hint_TT : Integrable (fun g ↦ fT g ^ 2) (disorderMeasure N) :=
    Integrable.of_bound (hT_cont.pow 2).aestronglyMeasurable (CT ^ 2)
      (Eventually.of_forall fun g ↦ by
        rw [Real.norm_eq_abs, abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) (hT_bdd g) 2)
  have hint_TS : Integrable (fun g ↦ fT g * fS g) (disorderMeasure N) :=
    Integrable.of_bound (hT_cont.mul hS_cont).aestronglyMeasurable (CT * CS)
      (Eventually.of_forall fun g ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (hT_bdd g) (hS_bdd g) (abs_nonneg _) hCT)
  have hint_SS : Integrable (fun g ↦ fS g ^ 2) (disorderMeasure N) :=
    Integrable.of_bound (hS_cont.pow 2).aestronglyMeasurable (CS ^ 2)
      (Eventually.of_forall fun g ↦ by
        rw [Real.norm_eq_abs, abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) (hS_bdd g) 2)
  have hnu_TT : nuST N S β D h 2 0 = ∫ g, fT g ^ 2 ∂(disorderMeasure N) := by
    rw [nuST_def, nuDisorderReplica_def]
    simp only [pow_zero, mul_one, quenchedExpect_const]; rfl
  have hnu_TS : nuST N S β D h 1 1 = ∫ g, fT g * fS g ∂(disorderMeasure N) := by
    rw [nuST_def, nuDisorderReplica_def]
    simp only [pow_one, quenchedExpect_const]; rfl
  have hnu_SS : nuST N S β D h 0 2 = ∫ g, fS g ^ 2 ∂(disorderMeasure N) := by
    rw [nuST_def, nuDisorderReplica_def]
    simp only [pow_zero, one_mul, quenchedExpect_const]; rfl
  have hint12 : Integrable (fun g ↦ (v 0) ^ 2 * fT g ^ 2 + 2 * v 0 * v 1 * (fT g * fS g))
      (disorderMeasure N) :=
    (hint_TT.const_mul ((v 0) ^ 2)).add (hint_TS.const_mul (2 * v 0 * v 1))
  have hcomb : (v 0) ^ 2 * nuST N S β D h 2 0 + 2 * v 0 * v 1 * nuST N S β D h 1 1 +
      (v 1) ^ 2 * nuST N S β D h 0 2 =
      ∫ g, (v 0 * fT g + v 1 * fS g) ^ 2 ∂(disorderMeasure N) := by
    rw [hnu_TT, hnu_TS, hnu_SS, ← integral_const_mul, ← integral_const_mul, ← integral_const_mul,
      ← integral_add (hint_TT.const_mul _) (hint_TS.const_mul _),
      ← integral_add hint12 (hint_SS.const_mul _)]
    exact integral_congr_ae (Eventually.of_forall fun g ↦ by ring)
  rw [hcomb]
  exact integral_nonneg fun g ↦ sq_nonneg _

/-- Positive semidefiniteness of the asymptotic `(T, S)` covariance matrix `sigma0Matrix`
(Section 4.3, lines 2021–2025): obtained as the $N \to \infty$ limit of the nonnegative empirical
Gram matrices $N \begin{bmatrix} \nu(T^2) & \nu(TS) \\ \nu(TS) & \nu(S^2) \end{bmatrix}$. -/
theorem posSemidef_sigma0Matrix {S : ℕ} {β : ℝ} (D h : ℝ)
    (hβ0 : 0 ≤ β) (hβ : β < betaTilde S) :
    (sigma0Matrix S β D h).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (isSymm_sigma0Matrix S β D h) fun v ↦ ?_
  obtain ⟨hA0, hB0, hC0⟩ := thm_var_ST D h hβ0 hβ
  have htA := tendsto_rpow_mul_zero_of_isOrderNO (H := 3) (α := 1) (by norm_num) hA0
  have htB := tendsto_rpow_mul_zero_of_isOrderNO (H := 3) (α := 1) (by norm_num) hB0
  have htC := tendsto_rpow_mul_zero_of_isOrderNO (H := 3) (α := 1) (by norm_num) hC0
  have hlimA : Tendsto (fun N : ℕ ↦ (N : ℝ) * nuST N S β D h 2 0) atTop (𝓝 (varA0 S β D h)) := by
    have h0 : Tendsto (fun N : ℕ ↦ (N : ℝ) * nuST N S β D h 2 0) atTop
        (𝓝 (0 + varA0 S β D h)) := by
      refine (htA.add_const (varA0 S β D h)).congr' ?_
      filter_upwards [eventually_ge_atTop 1] with N hN
      have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      simp only [hN, ↓reduceIte, Real.rpow_one, scaledVarA0_def]
      field_simp [hN0]; ring
    simpa using h0
  have hlimB : Tendsto (fun N : ℕ ↦ (N : ℝ) * nuST N S β D h 0 2) atTop (𝓝 (varB0 S β D h)) := by
    have h0 : Tendsto (fun N : ℕ ↦ (N : ℝ) * nuST N S β D h 0 2) atTop
        (𝓝 (0 + varB0 S β D h)) := by
      refine (htB.add_const (varB0 S β D h)).congr' ?_
      filter_upwards [eventually_ge_atTop 1] with N hN
      have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      simp only [hN, ↓reduceIte, Real.rpow_one, scaledVarB0_def]
      field_simp [hN0]; ring
    simpa using h0
  have hlimC : Tendsto (fun N : ℕ ↦ (N : ℝ) * nuST N S β D h 1 1) atTop (𝓝 (covC0 S β D h)) := by
    have h0 : Tendsto (fun N : ℕ ↦ (N : ℝ) * nuST N S β D h 1 1) atTop
        (𝓝 (0 + covC0 S β D h)) := by
      refine (htC.add_const (covC0 S β D h)).congr' ?_
      filter_upwards [eventually_ge_atTop 1] with N hN
      have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      simp only [hN, ↓reduceIte, Real.rpow_one, scaledCovC0_def]
      field_simp [hN0]; ring
    simpa using h0
  have hlim : Tendsto (fun N : ℕ ↦
      (v 0) ^ 2 * ((N : ℝ) * nuST N S β D h 2 0) +
        2 * v 0 * v 1 * ((N : ℝ) * nuST N S β D h 1 1) +
        (v 1) ^ 2 * ((N : ℝ) * nuST N S β D h 0 2)) atTop
      (𝓝 ((v 0) ^ 2 * varA0 S β D h + 2 * v 0 * v 1 * covC0 S β D h +
        (v 1) ^ 2 * varB0 S β D h)) :=
    ((hlimA.const_mul _).add (hlimC.const_mul _)).add (hlimB.const_mul _)
  have hquad : v ⬝ᵥ (sigma0Matrix S β D h).mulVec v =
      (v 0) ^ 2 * varA0 S β D h + 2 * v 0 * v 1 * covC0 S β D h +
        (v 1) ^ 2 * varB0 S β D h := by
    simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two, sigma0Matrix_zero_zero,
      sigma0Matrix_zero_one, sigma0Matrix_one_zero, sigma0Matrix_one_one]
    ring
  rw [star_trivial, hquad]
  exact ge_of_tendsto hlim (Eventually.of_forall fun N ↦ by
    have hnn := nuST_quadForm_nonneg N S β D h v
    have hNnn : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    nlinarith)

/-- Gaussian moment matching for the disorder-only basis pair `(T, S)` (`\label{thm: ST moments}`,
lines 1762–1770): for `0 ≤ β < betaTilde S` and all `a, b : ℕ`,
`nu(T^a S^b) = E[g_T^a g_S^b] + O_N(a + b + 1)` where
`(g_T, g_S) ~ N(0, (1 / N) • sigma0Matrix)`. -/
theorem thm_ST_moments {S : ℕ} {β : ℝ} (D h : ℝ)
    (hβ0 : 0 ≤ β) (hβ : β < betaTilde S) (a b : ℕ) :
    isOrderNO ((a : ℝ) + b + 1) (fun N ↦
      if 1 ≤ N then
        nuST N S β D h a b -
          bivarGaussianMoment ((1 / (N : ℝ)) • sigma0Matrix S β D h) (a, b)
      else 0) := by
  let f : ℕ → ℤ × ℤ → ℝ := fun N xy ↦ if 1 ≤ N then gSTSeq S β D h N xy else 0
  let M : ℕ → ℝ := fun N ↦ if 1 ≤ N then 1 else 0
  have hM : isOrderNO 0 M :=
    (isOrderNO_congr fun N hN ↦ by simp [M, hN]).mpr (isOrderNO_const 1)
  have hf0 : isOrderNO (0 + 1) (fun N ↦ f N (0, 0) - M N) := by
    refine (isOrderNO_congr fun N hN ↦ ?_).mpr (isOrderNO_zero (0 + 1))
    simp [f, M, hN, gSTSeq_def, nuST_zero_zero]
  have hS0 := posSemidef_sigma0Matrix D h hβ0 hβ
  have hC20 : isOrderNO 3 (fun N ↦ scaledVarA0 N S β D h - sigma0Matrix S β D h 0 0 / (N : ℝ)) :=
    (isOrderNO_congr fun N _ ↦ by
      rw [scaledVarA0_def, sigma0Matrix_zero_zero, sub_self]).mpr (isOrderNO_zero 3)
  have hC02 : isOrderNO 3 (fun N ↦ scaledVarB0 N S β D h - sigma0Matrix S β D h 1 1 / (N : ℝ)) :=
    (isOrderNO_congr fun N _ ↦ by
      rw [scaledVarB0_def, sigma0Matrix_one_one, sub_self]).mpr (isOrderNO_zero 3)
  have hC11 : isOrderNO 3 (fun N ↦ scaledCovC0 N S β D h - sigma0Matrix S β D h 0 1 / (N : ℝ)) :=
    (isOrderNO_congr fun N _ ↦ by
      rw [scaledCovC0_def, sigma0Matrix_zero_one, sub_self]).mpr (isOrderNO_zero 3)
  obtain ⟨hr1, hr2⟩ := st_decoupled_recursions D h hβ0 hβ
  have hbm := (bivar_moment_approx_of_recurse hM hf0 hS0 hC20 hC02 hC11
    (fun x y hx hy ↦ by simpa only [add_zero] using hr1 x y hx hy)
    (fun x y hx hy ↦ by simpa only [add_zero] using hr2 x y hx hy) a b).2
  rw [add_zero] at hbm
  refine (isOrderNO_congr fun N hN ↦ ?_).mp hbm
  simp only [f, M, hN, ↓reduceIte, gSTSeq_natCast, mul_one]

end Papers.arxiv_2312_15774
