/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Murray Child, Martin Widmer, "On Mahler's
   inequality and small integral generators of totally complex number fields", arXiv:2308.05188,
   https://arxiv.org/abs/2308.05188, DOI: https://doi.org/10.4064/aa230601-18-9. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2308_05188.PointConfigurationBasic

import Mathlib.Algebra.Order.BigOperators.Group.LocallyFinite
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Set.Card
import Mathlib.GroupTheory.Perm.Fin

/-!
# Discrete Logarithmic Energy Inequality for Point Configurations

This module formalizes the main discrete logarithmic energy inequality of Section 2 of Murray Child
and Martin Widmer, *On Mahler's inequality and small integral generators of totally complex number
fields* (`arXiv:2308.05188`, `main.tex`).

Using `EuclideanConfig.mahlerMeasure` and `EuclideanConfig.discrAbs` from
`Papers.arxiv_2308_05188.PointConfigurationBasic`, we prove that if a $d$-point configuration in
$\mathbb{R}^k$ ($d \ge 2$) has all points of norm $> r \ge 1$ occurring in equal-norm pairs, then
$\mathfrak{M}(\boldsymbol{\alpha})^{2d - 3} \ge (2r)^{d(1 - d)} |\Delta_{\boldsymbol{\alpha}}|$.
Sharpness of the exponent $2d - 3$ is formalized in
`Papers.arxiv_2308_05188.PointConfigurationSharpness`.

## Main declarations

* `Papers.arxiv_2308_05188.EuclideanConfig.discrAbs_le_mul_mahlerMeasure_pow`,
  `Papers.arxiv_2308_05188.EuclideanConfig.rpow_mul_discrAbs_le_mahlerMeasure_pow`: the improved
  energy inequality
  $\mathfrak{M}(\boldsymbol{\alpha})^{2d - 3} \ge (2r)^{d(1 - d)} |\Delta_{\boldsymbol{\alpha}}|$
  when points of norm $> r \ge 1$ occur in equal-norm pairs.
* `Papers.arxiv_2308_05188.EuclideanConfig.discrAbs_le_mul_mahlerMeasure_pow_of_partition`,
  `Papers.arxiv_2308_05188.EuclideanConfig.discrAbs_le_mul_mahlerMeasure_pow_of_involution`:
  partition and fixed-point-free involution formulations of the energy inequality.

## Source correspondence

* `main.tex`, Section 2:
  * Theorem (`\label{thm:mainresultforvecs}`, Equation `\label{eqn:vecresult}`):
    `Papers.arxiv_2308_05188.EuclideanConfig.discrAbs_le_mul_mahlerMeasure_pow`,
    `Papers.arxiv_2308_05188.EuclideanConfig.rpow_mul_discrAbs_le_mahlerMeasure_pow`,
    `Papers.arxiv_2308_05188.EuclideanConfig.discrAbs_le_mul_mahlerMeasure_pow_of_involution`,
    `Papers.arxiv_2308_05188.EuclideanConfig.discrAbs_le_mul_mahlerMeasure_pow_of_partition`.

## Formalization Notes

None in this module (see `Papers.arxiv_2308_05188.PointConfigurationSharpness` for the
$k = 1$, $d \ge 5$ sharpness note on `main.tex` line 628).
-/

public section

namespace Papers.arxiv_2308_05188

namespace EuclideanConfig

section MainInequality

private lemma discrAbs_paired_sorted_le {k : ℕ} :
    ∀ (p q : ℕ) {r : ℝ}, 1 ≤ r →
      ∀ (v v' : Fin p → EuclideanSpace ℝ (Fin k)) (w : Fin q → EuclideanSpace ℝ (Fin k)),
        (∀ i, ‖v i‖ = ‖v' i‖) → Antitone (fun i ↦ ‖v i‖) →
        (∀ i, r < ‖v i‖) → (∀ j, ‖w j‖ ≤ r) →
        ∀ (u : Fin (2 * p + q) → EuclideanSpace ℝ (Fin k))
          (e : (Fin p × Fin 2) ⊕ Fin q ≃ Fin (2 * p + q)),
          (∀ i, u (e (Sum.inl (i, 0))) = v i) →
          (∀ i, u (e (Sum.inl (i, 1))) = v' i) →
          (∀ j, u (e (Sum.inr j)) = w j) →
          discrAbs u ≤ (2 * r) ^ (q * (q - 1)) * 2 ^ (2 * p * (2 * (2 * p + q) - 2 * p - 1)) *
            ∏ i : Fin p, (‖v i‖ ^ 2) ^ (2 * (2 * p + q) - 4 * (i : ℕ) - 3) := by
  intro p
  induction p with
  | zero =>
    intro q r _ v v' w _ _ _ hw u e _ _ hew
    let ew : Fin q ≃ Fin (2 * 0 + q) :=
      { toFun := fun j ↦ e (Sum.inr j)
        invFun := fun x ↦ match e.symm x with
          | Sum.inl (i, _) => i.elim0
          | Sum.inr j => j
        left_inv := fun j ↦ by simp
        right_inv := fun x ↦ by
          rcases h : e.symm x with ⟨i, _⟩ | j
          · exact i.elim0
          · dsimp; rw [h]; exact (e.symm_apply_eq.mp h).symm }
    have hu_eq : w = u ∘ ew := funext fun j ↦ (hew j).symm
    have hdiscr_eq : discrAbs w = discrAbs u := by
      rw [hu_eq]
      exact discrAbs_comp_finEquiv u ew
    rw [← hdiscr_eq]
    simpa only [Finset.univ_eq_empty, Finset.prod_empty, mul_zero, zero_mul, pow_zero, mul_one]
      using discrAbs_closedBall_le w hw
  | succ p ih =>
    intro q r hr v v' w hpair hanti hgt hw u e he0 he1 hew
    let d := 2 * (p + 1) + q
    let d' := 2 * p + q
    let v_t : Fin p → EuclideanSpace ℝ (Fin k) := Fin.tail v
    let v'_t : Fin p → EuclideanSpace ℝ (Fin k) := Fin.tail v'
    let e_t : (Fin p × Fin 2) ⊕ Fin q ≃ Fin d' :=
      ((finProdFinEquiv : Fin p × Fin 2 ≃ Fin (p * 2)).sumCongr
        (Equiv.refl (Fin q))).trans (finSumFinEquiv.trans (finCongr (by omega)))
    let u_t0 : (Fin p × Fin 2) ⊕ Fin q → EuclideanSpace ℝ (Fin k) := fun x ↦ match x with
      | Sum.inl (i, 0) => v_t i
      | Sum.inl (i, 1) => v'_t i
      | Sum.inr j => w j
    let u_t : Fin d' → EuclideanSpace ℝ (Fin k) := u_t0 ∘ e_t.symm
    have he0_t : ∀ i, u_t (e_t (Sum.inl (i, 0))) = v_t i := fun i ↦ by simp [u_t, u_t0]
    have he1_t : ∀ i, u_t (e_t (Sum.inl (i, 1))) = v'_t i := fun i ↦ by simp [u_t, u_t0]
    have hew_t : ∀ j, u_t (e_t (Sum.inr j)) = w j := fun j ↦ by simp [u_t, u_t0]
    have hpair_t : ∀ i, ‖v_t i‖ = ‖v'_t i‖ := fun i ↦ hpair i.succ
    have hanti_t : Antitone (fun i ↦ ‖v_t i‖) := fun i j hij ↦
      hanti (Fin.succ_le_succ_iff.mpr hij)
    have hgt_t : ∀ i, r < ‖v_t i‖ := fun i ↦ hgt i.succ
    have h_ih := ih q hr v_t v'_t w hpair_t hanti_t hgt_t hw u_t e_t he0_t he1_t hew_t
    let eFront : Fin (d' + 1 + 1) ≃ Fin (2 + d') := finCongr (by omega)
    let eBody : Fin 2 ⊕ Fin d' ≃ (Fin (p + 1) × Fin 2) ⊕ Fin q :=
      { toFun := fun x ↦ match x with
          | Sum.inl b => Sum.inl (0, b)
          | Sum.inr idx => match e_t.symm idx with
            | Sum.inl (i, b) => Sum.inl (i.succ, b)
            | Sum.inr j => Sum.inr j
        invFun := fun x ↦ match x with
          | Sum.inl (i, b) => Fin.cases (Sum.inl b)
              (fun i' ↦ Sum.inr (e_t (Sum.inl (i', b)))) i
          | Sum.inr j => Sum.inr (e_t (Sum.inr j))
        left_inv := fun x ↦ by
          rcases x with b | idx
          · simp
          · rcases hidx : e_t.symm idx with ⟨i, b⟩ | j
            · simp [e_t.symm_apply_eq.mp hidx]
            · simp [e_t.symm_apply_eq.mp hidx]
        right_inv := fun x ↦ by
          rcases x with ⟨i, b⟩ | j
          · refine Fin.cases ?_ (fun i' ↦ ?_) i
            · simp
            · simp
          · simp }
    let eAll : Fin (d' + 1 + 1) ≃ Fin d :=
      (eFront.trans finSumFinEquiv.symm).trans (eBody.trans e)
    have hfront0 : u (eAll 0) = v 0 := by
      have h2 : finSumFinEquiv.symm (eFront 0) = Sum.inl 0 := by
        rw [show eFront 0 = Fin.castAdd d' 0 from Fin.ext rfl, finSumFinEquiv_symm_apply_castAdd]
      simp [eAll, h2, eBody, he0]
    have hfront1 : u (eAll (Fin.succ 0)) = v' 0 := by
      have h2 : finSumFinEquiv.symm (eFront 1) = Sum.inl 1 := by
        rw [show eFront 1 = Fin.castAdd d' 1 from Fin.ext rfl, finSumFinEquiv_symm_apply_castAdd]
      simp [eAll, h2, eBody, he1]
    have hfront_tail : ∀ idx : Fin d', u (eAll idx.succ.succ) = u_t idx := fun idx ↦ by
      have h2 : finSumFinEquiv.symm (eFront idx.succ.succ) = Sum.inr idx := by
        have hnat : (eFront idx.succ.succ : ℕ) = 2 + (idx : ℕ) := by
          simp [eFront]; omega
        rw [show eFront idx.succ.succ = Fin.natAdd 2 idx from Fin.ext hnat]
        exact finSumFinEquiv_symm_apply_natAdd idx
      simp only [eAll, Equiv.trans_apply, h2, eBody, Equiv.coe_fn_mk]
      rcases hidx : e_t.symm idx with ⟨i, b⟩ | j
      · fin_cases b
        · simp [u_t, u_t0, hidx, he0]; rfl
        · simp [u_t, u_t0, hidx, he1]; rfl
      · simp [u_t, u_t0, hidx, hew]
    have hu_cons : u ∘ eAll =
        (Fin.cons (α := fun _ ↦ EuclideanSpace ℝ (Fin k)) (v 0)
          (Fin.cons (α := fun _ ↦ EuclideanSpace ℝ (Fin k)) (v' 0) u_t)) := by
      funext x
      refine Fin.cases ?_ (fun x1 ↦ Fin.cases ?_ (fun idx ↦ ?_) x1) x
      · exact hfront0
      · exact hfront1
      · exact hfront_tail idx
    have hdiscr_step : discrAbs u =
        ‖v 0 - v' 0‖ ^ 2 * (∏ idx : Fin d', ‖v 0 - u_t idx‖ ^ 2 * ‖v' 0 - u_t idx‖ ^ 2) *
          discrAbs u_t := by
      rw [← discrAbs_comp_finEquiv u eAll, hu_cons, discrAbs_cons, discrAbs_cons]
      have hprod : (∏ j : Fin (d' + 1),
          ‖v 0 - (Fin.cons (α := fun _ ↦ EuclideanSpace ℝ (Fin k)) (v' 0) u_t) j‖ ^ 2) =
          ‖v 0 - v' 0‖ ^ 2 * ∏ idx : Fin d', ‖v 0 - u_t idx‖ ^ 2 := by
        rw [Fin.prod_univ_succ]
        simp
      have hpm : (∏ idx : Fin d', ‖v 0 - u_t idx‖ ^ 2) *
          (∏ j : Fin d', ‖v' 0 - u_t j‖ ^ 2) =
          ∏ idx : Fin d', ‖v 0 - u_t idx‖ ^ 2 * ‖v' 0 - u_t idx‖ ^ 2 :=
        Finset.prod_mul_distrib.symm
      rw [hprod]
      calc (‖v 0 - v' 0‖ ^ 2 * ∏ idx : Fin d', ‖v 0 - u_t idx‖ ^ 2) *
            ((∏ j : Fin d', ‖v' 0 - u_t j‖ ^ 2) * discrAbs u_t)
          = ‖v 0 - v' 0‖ ^ 2 *
              ((∏ idx : Fin d', ‖v 0 - u_t idx‖ ^ 2) *
                (∏ j : Fin d', ‖v' 0 - u_t j‖ ^ 2)) * discrAbs u_t := by ring
        _ = ‖v 0 - v' 0‖ ^ 2 *
              (∏ idx : Fin d', ‖v 0 - u_t idx‖ ^ 2 * ‖v' 0 - u_t idx‖ ^ 2) * discrAbs u_t := by
            rw [hpm]
    have hv'0_norm : ‖v' 0‖ = ‖v 0‖ := (hpair 0).symm
    have hpair_dist : ‖v 0 - v' 0‖ ^ 2 ≤ 4 * ‖v 0‖ ^ 2 := by
      have hle : ‖v 0 - v' 0‖ ≤ 2 * ‖v 0‖ :=
        (norm_sub_le (v 0) (v' 0)).trans (by linarith [hv'0_norm])
      calc ‖v 0 - v' 0‖ ^ 2 ≤ (2 * ‖v 0‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hle 2
        _ = 4 * ‖v 0‖ ^ 2 := by ring
    have hut_norm : ∀ idx : Fin d', ‖u_t idx‖ ≤ ‖v 0‖ := fun idx ↦ by
      dsimp only [u_t, Function.comp_apply]
      rcases hidx : e_t.symm idx with ⟨i, b⟩ | j
      · fin_cases b
        · simp only [u_t0]
          exact hanti (Fin.zero_le i.succ)
        · simp only [u_t0]
          change ‖v' i.succ‖ ≤ ‖v 0‖
          rw [← hpair i.succ]
          exact hanti (Fin.zero_le i.succ)
      · exact (hw j).trans (hgt 0).le
    have hcross_dist : ∀ idx : Fin d',
        ‖v 0 - u_t idx‖ ^ 2 * ‖v' 0 - u_t idx‖ ^ 2 ≤ (4 * ‖v 0‖ ^ 2) ^ 2 := fun idx ↦ by
      have h1 : ‖v 0 - u_t idx‖ ^ 2 ≤ 4 * ‖v 0‖ ^ 2 := by
        have hle : ‖v 0 - u_t idx‖ ≤ 2 * ‖v 0‖ :=
          (norm_sub_le (v 0) (u_t idx)).trans (by linarith [hut_norm idx])
        calc ‖v 0 - u_t idx‖ ^ 2 ≤ (2 * ‖v 0‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hle 2
          _ = 4 * ‖v 0‖ ^ 2 := by ring
      have h2 : ‖v' 0 - u_t idx‖ ^ 2 ≤ 4 * ‖v 0‖ ^ 2 := by
        have hle : ‖v' 0 - u_t idx‖ ≤ 2 * ‖v 0‖ :=
          (norm_sub_le (v' 0) (u_t idx)).trans (by linarith [hv'0_norm, hut_norm idx])
        calc ‖v' 0 - u_t idx‖ ^ 2 ≤ (2 * ‖v 0‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hle 2
          _ = 4 * ‖v 0‖ ^ 2 := by ring
      calc ‖v 0 - u_t idx‖ ^ 2 * ‖v' 0 - u_t idx‖ ^ 2
          ≤ (4 * ‖v 0‖ ^ 2) * (4 * ‖v 0‖ ^ 2) :=
            mul_le_mul h1 h2 (sq_nonneg _) (by positivity)
        _ = (4 * ‖v 0‖ ^ 2) ^ 2 := (sq _).symm
    have hprod_cross : (∏ idx : Fin d', ‖v 0 - u_t idx‖ ^ 2 * ‖v' 0 - u_t idx‖ ^ 2) ≤
        (4 * ‖v 0‖ ^ 2) ^ (2 * d') := by
      calc ∏ idx : Fin d', ‖v 0 - u_t idx‖ ^ 2 * ‖v' 0 - u_t idx‖ ^ 2
          ≤ ∏ _idx : Fin d', (4 * ‖v 0‖ ^ 2) ^ 2 :=
            Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun idx _ ↦ hcross_dist idx
        _ = ((4 * ‖v 0‖ ^ 2) ^ 2) ^ d' := by simp
        _ = (4 * ‖v 0‖ ^ 2) ^ (2 * d') := by rw [← pow_mul]
    have hfront_bound : ‖v 0 - v' 0‖ ^ 2 *
        (∏ idx : Fin d', ‖v 0 - u_t idx‖ ^ 2 * ‖v' 0 - u_t idx‖ ^ 2) ≤
        2 ^ (2 * (2 * d - 3)) * (‖v 0‖ ^ 2) ^ (2 * d - 3) := by
      have hexp1 : 2 * d' + 1 = 2 * d - 3 := by dsimp [d, d']; omega
      calc ‖v 0 - v' 0‖ ^ 2 * ∏ idx : Fin d', ‖v 0 - u_t idx‖ ^ 2 * ‖v' 0 - u_t idx‖ ^ 2
          ≤ (4 * ‖v 0‖ ^ 2) * (4 * ‖v 0‖ ^ 2) ^ (2 * d') :=
            mul_le_mul hpair_dist hprod_cross (Finset.prod_nonneg fun _ _ ↦ by positivity)
              (by positivity)
        _ = (4 * ‖v 0‖ ^ 2) ^ (2 * d - 3) := by rw [← pow_succ', hexp1]
        _ = ((2 : ℝ) ^ 2 * ‖v 0‖ ^ 2) ^ (2 * d - 3) := by norm_num
        _ = 2 ^ (2 * (2 * d - 3)) * (‖v 0‖ ^ 2) ^ (2 * d - 3) := by
            rw [mul_pow, ← pow_mul]
    have hpow2_eq : 2 * (2 * d - 3) + 2 * p * (2 * d' - 2 * p - 1) =
        2 * (p + 1) * (2 * d - 2 * (p + 1) - 1) := by
      rw [show 2 * (2 * d - 3) + 2 * p * (2 * d' - 2 * p - 1) =
          2 * ((2 * d - 3) + p * (2 * d' - 2 * p - 1)) by ring]
      rw [show 2 * (p + 1) * (2 * d - 2 * (p + 1) - 1) =
          2 * ((p + 1) * (2 * d - 2 * (p + 1) - 1)) by ring]
      congr 1
      dsimp [d, d']
      have hp1 : 2 * (2 * (p + 1) + q) - 3 = 4 * p + 2 * q + 1 := by omega
      have hp2 : 2 * (2 * p + q) - 2 * p - 1 = 2 * p + 2 * q - 1 := by omega
      have hp3 : 2 * (2 * (p + 1) + q) - 2 * (p + 1) - 1 = 2 * p + 2 * q + 1 := by omega
      rw [hp1, hp2, hp3]
      rcases eq_or_ne (p + q) 0 with h0 | hpos
      · have hp0 : p = 0 := by omega
        have hq0 : q = 0 := by omega
        subst hp0; subst hq0; norm_num
      · zify [show 1 ≤ 2 * p + 2 * q by omega]
        ring
    have hprod_v_eq : (‖v 0‖ ^ 2) ^ (2 * d - 3) *
        (∏ i : Fin p, (‖v_t i‖ ^ 2) ^ (2 * d' - 4 * (i : ℕ) - 3)) =
        ∏ i : Fin (p + 1), (‖v i‖ ^ 2) ^ (2 * d - 4 * (i : ℕ) - 3) := by
      rw [Fin.prod_univ_succ]
      congr 1
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      have hexp : 2 * d' - 4 * (i : ℕ) - 3 = 2 * d - 4 * ((i : ℕ) + 1) - 3 := by
        dsimp [d, d']; omega
      simp only [Fin.val_succ, hexp]
      rfl
    calc discrAbs u
        = ‖v 0 - v' 0‖ ^ 2 * (∏ idx : Fin d', ‖v 0 - u_t idx‖ ^ 2 * ‖v' 0 - u_t idx‖ ^ 2) *
            discrAbs u_t := hdiscr_step
      _ ≤ (2 ^ (2 * (2 * d - 3)) * (‖v 0‖ ^ 2) ^ (2 * d - 3)) *
            ((2 * r) ^ (q * (q - 1)) * 2 ^ (2 * p * (2 * d' - 2 * p - 1)) *
              ∏ i : Fin p, (‖v_t i‖ ^ 2) ^ (2 * d' - 4 * (i : ℕ) - 3)) :=
          mul_le_mul hfront_bound h_ih (discrAbs_nonneg u_t) (by positivity)
      _ = (2 * r) ^ (q * (q - 1)) *
            (2 ^ (2 * (2 * d - 3)) * 2 ^ (2 * p * (2 * d' - 2 * p - 1))) *
            ((‖v 0‖ ^ 2) ^ (2 * d - 3) *
              ∏ i : Fin p, (‖v_t i‖ ^ 2) ^ (2 * d' - 4 * (i : ℕ) - 3)) := by ring
      _ = (2 * r) ^ (q * (q - 1)) * 2 ^ (2 * (p + 1) * (2 * d - 2 * (p + 1) - 1)) *
            ∏ i : Fin (p + 1), (‖v i‖ ^ 2) ^ (2 * d - 4 * (i : ℕ) - 3) := by
          rw [← pow_add, hpow2_eq, hprod_v_eq]

private lemma discrAbs_le_mul_mahlerMeasure_pow_of_partition_gt {k p q d : ℕ}
    (u : Fin d → EuclideanSpace ℝ (Fin k)) {r : ℝ} (hr : 1 ≤ r) (hsum : 2 * p + q = d)
    {v v' : Fin p → EuclideanSpace ℝ (Fin k)} {w : Fin q → EuclideanSpace ℝ (Fin k)}
    (e : (Fin p × Fin 2) ⊕ Fin q ≃ Fin d)
    (hv : ∀ i, u (e (Sum.inl (i, 0))) = v i)
    (hv' : ∀ i, u (e (Sum.inl (i, 1))) = v' i)
    (hw : ∀ j, u (e (Sum.inr j)) = w j)
    (hpair : ∀ i, ‖v i‖ = ‖v' i‖)
    (hgt : ∀ i, r < ‖v i‖)
    (hbd : ∀ j, ‖w j‖ ≤ r) :
    discrAbs u ≤ (2 * r) ^ (d * (d - 1)) * mahlerMeasure u ^ (2 * d - 3) := by
  let σ := Tuple.sortDesc (fun i : Fin p ↦ ‖v i‖)
  let vs : Fin p → EuclideanSpace ℝ (Fin k) := v ∘ σ
  let v's : Fin p → EuclideanSpace ℝ (Fin k) := v' ∘ σ
  let ePerm : (Fin p × Fin 2) ⊕ Fin q ≃ Fin (2 * p + q) :=
    (Equiv.sumCongr (Equiv.prodCongr σ (Equiv.refl (Fin 2))) (Equiv.refl (Fin q))).trans
      (e.trans (finCongr hsum.symm))
  let u0 : Fin (2 * p + q) → EuclideanSpace ℝ (Fin k) := u ∘ finCongr hsum
  have hv_anti : Antitone (fun i ↦ ‖vs i‖) := Tuple.antitone_sortDesc (fun i ↦ ‖v i‖)
  have he0 : ∀ i, u0 (ePerm (Sum.inl (i, 0))) = vs i := fun i ↦ by
    simp [u0, ePerm, vs, hv]
  have he1 : ∀ i, u0 (ePerm (Sum.inl (i, 1))) = v's i := fun i ↦ by
    simp [u0, ePerm, v's, hv']
  have hew : ∀ j, u0 (ePerm (Sum.inr j)) = w j := fun j ↦ by
    simp [u0, ePerm, hw]
  have hsorted := discrAbs_paired_sorted_le p q hr vs v's w
    (fun i ↦ hpair (σ i)) hv_anti (fun i ↦ hgt (σ i)) hbd u0 ePerm he0 he1 hew
  have hdiscr_u : discrAbs u0 = discrAbs u := discrAbs_comp_finEquiv u (finCongr hsum)
  have hmahl_u : mahlerMeasure u0 = mahlerMeasure u := mahlerMeasure_comp_equiv u (finCongr hsum)
  rw [hdiscr_u, hsum] at hsorted
  have hmahl_prod : mahlerMeasure u =
      (∏ i : Fin p, max 1 ‖vs i‖ * max 1 ‖v's i‖) * ∏ j : Fin q, max 1 ‖w j‖ := by
    rw [← hmahl_u, mahlerMeasure_def, ← Equiv.prod_comp ePerm (fun x ↦ max 1 ‖u0 x‖),
      Fintype.prod_sum_type, Fintype.prod_prod_type]
    congr 1
    · refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [Fin.prod_univ_two, he0, he1]
    · refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [hew]
  have hge_w : 1 ≤ ∏ j : Fin q, max 1 ‖w j‖ :=
    Finset.one_le_prod₀ fun j _ ↦ le_max_left 1 ‖w j‖
  have hprod_v_le : (∏ i : Fin p, (‖vs i‖ ^ 2) ^ (2 * d - 4 * (i : ℕ) - 3)) ≤
      mahlerMeasure u ^ (2 * d - 3) := by
    calc ∏ i : Fin p, (‖vs i‖ ^ 2) ^ (2 * d - 4 * (i : ℕ) - 3)
        ≤ ∏ i : Fin p, (‖vs i‖ ^ 2) ^ (2 * d - 3) := by
          refine Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun i _ ↦ ?_
          have h1 : 1 ≤ ‖vs i‖ ^ 2 := by
            have h1' : 1 ≤ ‖vs i‖ := hr.trans (hgt (σ i)).le
            nlinarith
          exact pow_le_pow_right₀ h1 (by omega)
      _ = (∏ i : Fin p, ‖vs i‖ ^ 2) ^ (2 * d - 3) := Finset.prod_pow _ _ _
      _ = (∏ i : Fin p, max 1 ‖vs i‖ * max 1 ‖v's i‖) ^ (2 * d - 3) := by
          congr 1
          refine Finset.prod_congr rfl fun i _ ↦ ?_
          have hi : 1 ≤ ‖vs i‖ := hr.trans (hgt (σ i)).le
          have hi' : 1 ≤ ‖v's i‖ := by simpa [vs, v's, hpair (σ i)] using hi
          rw [max_eq_right hi, max_eq_right hi', show ‖v's i‖ = ‖vs i‖ from (hpair (σ i)).symm,
            sq]
      _ ≤ ((∏ i : Fin p, max 1 ‖vs i‖ * max 1 ‖v's i‖) * ∏ j : Fin q, max 1 ‖w j‖) ^
            (2 * d - 3) := by
          gcongr
          exact le_mul_of_one_le_right (Finset.prod_nonneg fun _ _ ↦ by positivity) hge_w
      _ = mahlerMeasure u ^ (2 * d - 3) := by rw [← hmahl_prod]
  have htwo_le : (2 : ℝ) ≤ 2 * r := by linarith
  have hexp_sum : q * (q - 1) + 2 * p * (2 * d - 2 * p - 1) = d * (d - 1) := by
    rw [← hsum]
    have h1 : 2 * (2 * p + q) - 2 * p - 1 = 2 * p + 2 * q - 1 := by omega
    rw [h1]
    cases q with
    | zero =>
      simp only [mul_zero, zero_mul, zero_add, add_zero]
    | succ q' =>
      rw [Nat.succ_sub_one, show 2 * p + 2 * (q' + 1) - 1 = 2 * p + 2 * q' + 1 by omega,
        show 2 * p + (q' + 1) - 1 = 2 * p + q' by omega]
      ring
  have hconst_le : (2 * r) ^ (q * (q - 1)) * 2 ^ (2 * p * (2 * d - 2 * p - 1)) ≤
      (2 * r) ^ (d * (d - 1)) := by
    calc (2 * r) ^ (q * (q - 1)) * 2 ^ (2 * p * (2 * d - 2 * p - 1))
        ≤ (2 * r) ^ (q * (q - 1)) * (2 * r) ^ (2 * p * (2 * d - 2 * p - 1)) := by
          gcongr
      _ = (2 * r) ^ (q * (q - 1) + 2 * p * (2 * d - 2 * p - 1)) := (pow_add _ _ _).symm
      _ = (2 * r) ^ (d * (d - 1)) := by rw [hexp_sum]
  calc discrAbs u
      ≤ (2 * r) ^ (q * (q - 1)) * 2 ^ (2 * p * (2 * d - 2 * p - 1)) *
          ∏ i : Fin p, (‖vs i‖ ^ 2) ^ (2 * d - 4 * (i : ℕ) - 3) := hsorted
    _ ≤ (2 * r) ^ (d * (d - 1)) * mahlerMeasure u ^ (2 * d - 3) :=
        mul_le_mul hconst_le hprod_v_le (Finset.prod_nonneg fun _ _ ↦ by positivity)
          (by positivity)

private lemma discrAbs_le_mul_mahlerMeasure_pow_of_partition_aux {k p q d : ℕ}
    (u : Fin d → EuclideanSpace ℝ (Fin k)) {r : ℝ} (hr : 1 ≤ r) (hsum : 2 * p + q = d)
    {v v' : Fin p → EuclideanSpace ℝ (Fin k)} {w : Fin q → EuclideanSpace ℝ (Fin k)}
    (e : (Fin p × Fin 2) ⊕ Fin q ≃ Fin d)
    (hv : ∀ i, u (e (Sum.inl (i, 0))) = v i)
    (hv' : ∀ i, u (e (Sum.inl (i, 1))) = v' i)
    (hw : ∀ j, u (e (Sum.inr j)) = w j)
    (hpair : ∀ i, ‖v i‖ = ‖v' i‖)
    (hbd : ∀ j, ‖w j‖ ≤ r) :
    discrAbs u ≤ (2 * r) ^ (d * (d - 1)) * mahlerMeasure u ^ (2 * d - 3) := by
  classical
  let eP : {i : Fin p // r < ‖v i‖} ⊕ {i : Fin p // ‖v i‖ ≤ r} ≃ Fin p :=
    { toFun := fun x ↦ match x with
        | Sum.inl i => i.1
        | Sum.inr i => i.1
      invFun := fun i ↦ if h : r < ‖v i‖ then Sum.inl ⟨i, h⟩ else Sum.inr ⟨i, not_lt.mp h⟩
      left_inv := fun x ↦ by
        rcases x with i | i
        · simp [i.2]
        · simp [not_lt.mpr i.2]
      right_inv := fun i ↦ by dsimp only; split_ifs <;> rfl }
  let p₁ := Fintype.card {i : Fin p // r < ‖v i‖}
  let p₂ := Fintype.card {i : Fin p // ‖v i‖ ≤ r}
  have hp_card : p₁ + p₂ = p := by
    simpa [p₁, p₂, Fintype.card_sum] using Fintype.card_congr eP
  let e1 : Fin p₁ ≃ {i : Fin p // r < ‖v i‖} := (Fintype.equivFin _).symm
  let e2 : Fin p₂ ≃ {i : Fin p // ‖v i‖ ≤ r} := (Fintype.equivFin _).symm
  let q₁ := 2 * p₂ + q
  have hsum₁ : 2 * p₁ + q₁ = d := by omega
  let eW : (Fin p₂ × Fin 2) ⊕ Fin q ≃ Fin q₁ :=
    ((finProdFinEquiv (m := p₂) (n := 2)).sumCongr (Equiv.refl (Fin q))).trans
      (finSumFinEquiv.trans (finCongr (by omega)))
  let eTotal : (Fin p₁ × Fin 2) ⊕ Fin q₁ ≃ (Fin p × Fin 2) ⊕ Fin q :=
    { toFun := fun x ↦ match x with
        | Sum.inl (i, b) => Sum.inl ((e1 i).1, b)
        | Sum.inr j => match eW.symm j with
          | Sum.inl (i, b) => Sum.inl ((e2 i).1, b)
          | Sum.inr j₀ => Sum.inr j₀
      invFun := fun x ↦ match x with
        | Sum.inl (i, b) => match eP.symm i with
          | Sum.inl i₁ => Sum.inl (e1.symm i₁, b)
          | Sum.inr i₂ => Sum.inr (eW (Sum.inl (e2.symm i₂, b)))
        | Sum.inr j₀ => Sum.inr (eW (Sum.inr j₀))
      left_inv := fun x ↦ by
        rcases x with ⟨i, b⟩ | j
        · have he : eP.symm (e1 i).1 = Sum.inl (e1 i) :=
            (eP.symm_apply_eq.mpr rfl)
          simp [he]
        · rcases hj : eW.symm j with ⟨i, b⟩ | j₀
          · have he : eP.symm (e2 i).1 = Sum.inr (e2 i) :=
              (eP.symm_apply_eq.mpr rfl)
            simp [he, eW.symm_apply_eq.mp hj]
          · simp [eW.symm_apply_eq.mp hj]
      right_inv := fun x ↦ by
        rcases x with ⟨i, b⟩ | j₀
        · rcases hi : eP.symm i with i₁ | i₂
          · have he : i₁.1 = i := by
              have h' := (congrArg eP hi).symm
              rw [eP.apply_symm_apply] at h'
              exact h'
            simp [hi, he]
          · have he : i₂.1 = i := by
              have h' := (congrArg eP hi).symm
              rw [eP.apply_symm_apply] at h'
              exact h'
            simp [hi, he]
        · simp }
  let v₁ : Fin p₁ → EuclideanSpace ℝ (Fin k) := fun i ↦ v (e1 i).1
  let v'₁ : Fin p₁ → EuclideanSpace ℝ (Fin k) := fun i ↦ v' (e1 i).1
  let w₁ : Fin q₁ → EuclideanSpace ℝ (Fin k) := fun j ↦ match eW.symm j with
    | Sum.inl (i, 0) => v (e2 i).1
    | Sum.inl (i, 1) => v' (e2 i).1
    | Sum.inr j₀ => w j₀
  refine discrAbs_le_mul_mahlerMeasure_pow_of_partition_gt u hr hsum₁
    (v := v₁) (v' := v'₁) (w := w₁) (eTotal.trans e)
    (fun i ↦ by simp [eTotal, v₁, hv])
    (fun i ↦ by simp [eTotal, v'₁, hv'])
    (fun j ↦ ?_)
    (fun i ↦ hpair (e1 i).1)
    (fun i ↦ (e1 i).2)
    (fun j ↦ ?_)
  · simp only [Equiv.trans_apply, eTotal, Equiv.coe_fn_mk, w₁]
    rcases eW.symm j with ⟨i, b⟩ | j₀
    · fin_cases b
      · exact hv (e2 i).1
      · exact hv' (e2 i).1
    · exact hw j₀
  · dsimp only [w₁]
    rcases eW.symm j with ⟨i, b⟩ | j₀
    · fin_cases b
      · exact (e2 i).2
      · rw [← hpair (e2 i).1]; exact (e2 i).2
    · exact hbd j₀

/-- **Partition form of the discrete energy inequality (`thm:mainresultforvecs`, real-power
form)**: if a $d$-point configuration `u` (`d ≥ 2`) is partitioned into $p$ equal-norm pairs
`(v i, v' i)` and $q$ points `w j` with `‖w j‖ ≤ r` ($r \ge 1$), then
$(2r)^{d(1 - d)} |\Delta_u| \le \mathfrak{M}(u)^{2d - 3}$. -/
theorem rpow_mul_discrAbs_le_mahlerMeasure_pow_of_partition {k p q d : ℕ} (hd : 2 ≤ d)
    (u : Fin d → EuclideanSpace ℝ (Fin k)) {r : ℝ} (hr : 1 ≤ r) (hsum : 2 * p + q = d)
    {v v' : Fin p → EuclideanSpace ℝ (Fin k)} {w : Fin q → EuclideanSpace ℝ (Fin k)}
    (e : (Fin p × Fin 2) ⊕ Fin q ≃ Fin d)
    (hv : ∀ i, u (e (Sum.inl (i, 0))) = v i)
    (hv' : ∀ i, u (e (Sum.inl (i, 1))) = v' i)
    (hw : ∀ j, u (e (Sum.inr j)) = w j)
    (hpair : ∀ i, ‖v i‖ = ‖v' i‖)
    (hbd : ∀ j, ‖w j‖ ≤ r) :
    (2 * r) ^ ((d : ℝ) * (1 - (d : ℝ))) * discrAbs u ≤ mahlerMeasure u ^ (2 * d - 3) := by
  have hrpos : 0 < 2 * r := by linarith
  have hexp : (d : ℝ) * (1 - (d : ℝ)) = -((d * (d - 1) : ℕ) : ℝ) := by
    rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
    ring
  rw [hexp, Real.rpow_neg hrpos.le, Real.rpow_natCast, inv_mul_le_iff₀ (pow_pos hrpos _)]
  exact discrAbs_le_mul_mahlerMeasure_pow_of_partition_aux u hr hsum e hv hv' hw hpair hbd

/-- **Partition form of the discrete energy inequality (`thm:mainresultforvecs`)**:
if a $d$-point configuration `u` (`d ≥ 2`) is partitioned into $p$ equal-norm pairs `(v i, v' i)`
and $q$ points `w j` with `‖w j‖ ≤ r` ($r \ge 1$), then
$|\Delta_u| \le (2r)^{d(d - 1)} \mathfrak{M}(u)^{2d - 3}$. -/
theorem discrAbs_le_mul_mahlerMeasure_pow_of_partition {k p q d : ℕ} (hd : 2 ≤ d)
    (u : Fin d → EuclideanSpace ℝ (Fin k)) {r : ℝ} (hr : 1 ≤ r) (hsum : 2 * p + q = d)
    {v v' : Fin p → EuclideanSpace ℝ (Fin k)} {w : Fin q → EuclideanSpace ℝ (Fin k)}
    (e : (Fin p × Fin 2) ⊕ Fin q ≃ Fin d)
    (hv : ∀ i, u (e (Sum.inl (i, 0))) = v i)
    (hv' : ∀ i, u (e (Sum.inl (i, 1))) = v' i)
    (hw : ∀ j, u (e (Sum.inr j)) = w j)
    (hpair : ∀ i, ‖v i‖ = ‖v' i‖)
    (hbd : ∀ j, ‖w j‖ ≤ r) :
    discrAbs u ≤ (2 * r) ^ (d * (d - 1)) * mahlerMeasure u ^ (2 * d - 3) := by
  have h := rpow_mul_discrAbs_le_mahlerMeasure_pow_of_partition hd u hr hsum e hv hv' hw hpair hbd
  have hrpos : 0 < 2 * r := by linarith
  have hexp : (d : ℝ) * (1 - (d : ℝ)) = -((d * (d - 1) : ℕ) : ℝ) := by
    rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
    ring
  rwa [hexp, Real.rpow_neg hrpos.le, Real.rpow_natCast, inv_mul_le_iff₀ (pow_pos hrpos _)] at h

/-- **Involution form of the discrete energy inequality (`thm:mainresultforvecs`)**:
if `d ≥ 2` and the points of `u` with norm strictly greater than `r ≥ 1` admit a fixed-point-free
norm-preserving involution `τ`, then
$|\Delta_u| \le (2r)^{d(d - 1)} \mathfrak{M}(u)^{2d - 3}$. -/
theorem discrAbs_le_mul_mahlerMeasure_pow_of_involution {k d : ℕ} (hd : 2 ≤ d)
    (u : Fin d → EuclideanSpace ℝ (Fin k)) {r : ℝ} (hr : 1 ≤ r)
    (τ : {i : Fin d // r < ‖u i‖} → {i : Fin d // r < ‖u i‖})
    (hinv : Function.Involutive τ) (hne : ∀ x, τ x ≠ x)
    (hnorm : ∀ x, ‖u (τ x).1‖ = ‖u x.1‖) :
    discrAbs u ≤ (2 * r) ^ (d * (d - 1)) * mahlerMeasure u ^ (2 * d - 3) := by
  classical
  let S := {i : Fin d // r < ‖u i‖}
  let S₁ := {x : S // (x.1 : ℕ) < ((τ x).1 : ℕ)}
  let S₀ := {i : Fin d // ‖u i‖ ≤ r}
  have hlt_or_gt : ∀ x : S, (x.1 : ℕ) < ((τ x).1 : ℕ) ∨ ((τ x).1 : ℕ) < (x.1 : ℕ) := fun x ↦ by
    have hne' : (x.1 : ℕ) ≠ ((τ x).1 : ℕ) := fun h ↦
      hne x (Subtype.ext (Fin.ext h.symm))
    omega
  let eS : S₁ × Fin 2 ≃ S :=
    { toFun := fun x ↦ if x.2 = 0 then x.1.1 else τ x.1.1
      invFun := fun y ↦ if hy : (y.1 : ℕ) < ((τ y).1 : ℕ) then (⟨y, hy⟩, 0)
        else (⟨τ y, by rw [hinv y]; exact (hlt_or_gt y).resolve_left hy⟩, 1)
      left_inv := fun ⟨x, b⟩ ↦ by
        rcases b with ⟨k₀, hk₀⟩
        obtain rfl | rfl : k₀ = 0 ∨ k₀ = 1 := by omega
        · simp [x.2]
        · have hnot : ¬(((τ x.1).1 : ℕ) < ((τ (τ x.1)).1 : ℕ)) := by
            rw [hinv]; exact not_lt.mpr x.2.le
          dsimp only
          rw [ite_eq_right (fun h ↦ False.elim (by simp at h))]
          rw [dite_eq_right_of_eq_false (eq_false hnot)]
          exact Prod.ext (Subtype.ext (hinv x.1)) rfl
      right_inv := fun y ↦ by
        by_cases hy : (y.1 : ℕ) < ((τ y).1 : ℕ)
        · simp [hy]
        · simp [hy, hinv y] }
  let p := Fintype.card S₁
  let q := Fintype.card S₀
  let e1 : Fin p ≃ S₁ := (Fintype.equivFin S₁).symm
  let e0 : Fin q ≃ S₀ := (Fintype.equivFin S₀).symm
  let eAll : (Fin p × Fin 2) ⊕ Fin q ≃ S ⊕ S₀ :=
    Equiv.sumCongr ((Equiv.prodCongr e1 (Equiv.refl (Fin 2))).trans eS) e0
  let eSplit : S ⊕ S₀ ≃ Fin d :=
    { toFun := fun x ↦ match x with
        | Sum.inl i => i.1
        | Sum.inr i => i.1
      invFun := fun i ↦ if h : r < ‖u i‖ then Sum.inl ⟨i, h⟩ else Sum.inr ⟨i, not_lt.mp h⟩
      left_inv := fun x ↦ by
        rcases x with i | i
        · simp [i.2]
        · simp [not_lt.mpr i.2]
      right_inv := fun i ↦ by dsimp only; split_ifs <;> rfl }
  let e : (Fin p × Fin 2) ⊕ Fin q ≃ Fin d := eAll.trans eSplit
  have hsum : 2 * p + q = d := by
    have hcard := Fintype.card_congr e
    simpa [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, p, q, mul_comm] using hcard
  refine discrAbs_le_mul_mahlerMeasure_pow_of_partition hd u hr hsum e
    (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun i ↦ ?_) (fun j ↦ (e0 j).2)
  have hv_eq : e (Sum.inl (i, 0)) = (e1 i).1.1 := by simp [e, eAll, eS, eSplit]
  have hv'_eq : e (Sum.inl (i, 1)) = (τ (e1 i).1).1 := by simp [e, eAll, eS, eSplit]
  change ‖u (e (Sum.inl (i, 0)))‖ = ‖u (e (Sum.inl (i, 1)))‖
  rw [hv_eq, hv'_eq, hnorm]

/-- **Main theorem for Euclidean point configurations (`thm:mainresultforvecs`)**:
if `d ≥ 2` and the `m = 2 * p` (even) points of `α` with norm strictly greater than `r ≥ 1`
occur in `p` equal-norm pairs indexed by `ePair : Fin p × Fin 2 ≃ {i // r < ‖α i‖}`, then
$|\Delta_{\boldsymbol{\alpha}}| \le (2r)^{d(d - 1)} \mathfrak{M}(\boldsymbol{\alpha})^{2d - 3}$.
-/
theorem discrAbs_le_mul_mahlerMeasure_pow {k d p : ℕ} (hd : 2 ≤ d)
    (α : Fin d → EuclideanSpace ℝ (Fin k)) {r : ℝ} (hr : 1 ≤ r)
    (ePair : Fin p × Fin 2 ≃ {i : Fin d // r < ‖α i‖})
    (hpair : ∀ i, ‖α (ePair (i, 0)).1‖ = ‖α (ePair (i, 1)).1‖) :
    discrAbs α ≤ (2 * r) ^ (d * (d - 1)) * mahlerMeasure α ^ (2 * d - 3) := by
  let S := {i : Fin d // r < ‖α i‖}
  let τPair : Fin p × Fin 2 → Fin p × Fin 2 := fun ⟨i, b⟩ ↦ (i, 1 - b)
  let τ : S → S := fun x ↦ ePair (τPair (ePair.symm x))
  have hτ_inv : Function.Involutive τ := fun x ↦ by
    rcases h : ePair.symm x with ⟨i, b⟩
    have hx : x = ePair (i, b) := ePair.symm_apply_eq.mp h
    dsimp [τ, τPair]
    rw [h, Equiv.symm_apply_apply]
    fin_cases b
    · exact hx.symm
    · exact hx.symm
  have hτ_ne : ∀ x, τ x ≠ x := fun x hx ↦ by
    have hx' := congrArg ePair.symm hx
    rw [Equiv.symm_apply_apply] at hx'
    rcases h : ePair.symm x with ⟨i, b⟩
    rw [h] at hx'
    fin_cases b <;> simp [τPair] at hx'
  have hτ_norm : ∀ x, ‖α (τ x).1‖ = ‖α x.1‖ := fun x ↦ by
    rcases h : ePair.symm x with ⟨i, b⟩
    have hx : x = ePair (i, b) := ePair.symm_apply_eq.mp h
    dsimp [τ, τPair]
    rw [h]
    fin_cases b
    · rw [hx]; exact (hpair i).symm
    · rw [hx]; exact hpair i
  exact discrAbs_le_mul_mahlerMeasure_pow_of_involution hd α hr τ hτ_inv hτ_ne hτ_norm

/-- Real-power version of Theorem `thm:mainresultforvecs` (Equation `eqn:vecresult`) for
`d ≥ 2`:
$(2r)^{d(1 - d)} |\Delta_{\boldsymbol{\alpha}}| \le \mathfrak{M}(\boldsymbol{\alpha})^{2d - 3}$.
-/
theorem rpow_mul_discrAbs_le_mahlerMeasure_pow {k d p : ℕ} (hd : 2 ≤ d)
    (α : Fin d → EuclideanSpace ℝ (Fin k)) {r : ℝ} (hr : 1 ≤ r)
    (ePair : Fin p × Fin 2 ≃ {i : Fin d // r < ‖α i‖})
    (hpair : ∀ i, ‖α (ePair (i, 0)).1‖ = ‖α (ePair (i, 1)).1‖) :
    (2 * r) ^ ((d : ℝ) * (1 - (d : ℝ))) * discrAbs α ≤ mahlerMeasure α ^ (2 * d - 3) := by
  have hrpos : 0 < 2 * r := by linarith
  have hexp : (d : ℝ) * (1 - (d : ℝ)) = -((d * (d - 1) : ℕ) : ℝ) := by
    rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
    ring
  rw [hexp, Real.rpow_neg hrpos.le, Real.rpow_natCast, inv_mul_le_iff₀ (pow_pos hrpos _)]
  exact discrAbs_le_mul_mahlerMeasure_pow hd α hr ePair hpair

end MainInequality

end EuclideanConfig

end Papers.arxiv_2308_05188
