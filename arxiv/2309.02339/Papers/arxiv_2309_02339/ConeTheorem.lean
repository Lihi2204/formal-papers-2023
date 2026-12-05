module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ulrike Bücking, Christian Haase, Karin Schaller, Jan-Hendrik de Wiljes,
"LDP Polygons and the Number 12 Revisited", arXiv:2309.02339,
https://arxiv.org/abs/2309.02339 (DOI: https://doi.org/10.37236/12783). Original paper copyright
(c) 2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2309_02339.ConeSail

import PaperLib.Geometry.Toric.LatticeConeChain
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# Inductive Proof of the Cone-Wise Identity (Theorem `theoCones`)

This module completes Section 4 of Bücking--Haase--Schaller--de Wiljes (`arXiv:2309.02339`) on top
of `Papers.arxiv_2309_02339.ConeSail` and `Papers.arxiv_2309_02339.DedekindLHS`:

1. **Case I and Case II sail reductions (`ConeSail.reduceCaseI`, `ConeSail.reduceCaseII`)**:
   explicit reductions of a non-unimodular cone sail `S : ConeSail u₁ u₂` with strictly smaller
   cone volume `V̂ < V`.
2. **Exact RHS differences (`ConeSail.rhs_sub_caseI`, `ConeSail.rhs_sub_caseII`)**:
   combinatorial and dual-basis evaluation of `(v(∇_σ \ sail_σ) + ∑ v(conv[m_σ, i]))` under Case I
   and Case II, matching `coneLHS_sub_caseI` and `coneLHS_sub_caseII` identically.
3. **Existence of canonical minimal sails (`ConeSail.exists_coneSail`)**:
   every positively oriented primitive 2-dimensional cone admits a `ConeSail u₁ u₂`.
4. **Theorem `theoCones` (`ConeSail.coneLHS_eq_rhs_of_sail`, `ConeSail.cone_identity`)**:
   `12 ∑_{n ∈ ∇_σ^∘ ∩ ℤ²} (κ(n) + 1)² = v(∇_σ \ sail_σ) + ∑_{i=1}^{k_σ - 1} v(conv[m_σ, i])`,
   together with concrete verification of Example `ex2` (`ConeSail.example2_values`).

## Main declarations

- `Papers.arxiv_2309_02339.ConeSail.reduceCaseI`,
  `Papers.arxiv_2309_02339.ConeSail.reduceCaseII`.
- `Papers.arxiv_2309_02339.ConeSail.rhs_sub_caseI`,
  `Papers.arxiv_2309_02339.ConeSail.rhs_sub_caseII`.
- `Papers.arxiv_2309_02339.ConeSail.coneLHS_eq_rhs_of_sail`,
  `Papers.arxiv_2309_02339.ConeSail.exists_coneSail`,
  `Papers.arxiv_2309_02339.ConeSail.cone_identity` (Theorem `theoCones`, Equation `eq:sail`).
- `Papers.arxiv_2309_02339.ConeSail.example2Sail`,
  `Papers.arxiv_2309_02339.ConeSail.example2_values` (Example `ex2`).

## Source correspondence

`main.tex`:
- , :
  `Papers.arxiv_2309_02339.ConeSail.reduceCaseI`,
  `Papers.arxiv_2309_02339.ConeSail.reduceCaseII`.
- : `Papers.arxiv_2309_02339.ConeSail.rhs_sub_caseI`,
  `Papers.arxiv_2309_02339.ConeSail.rhs_sub_caseII`.
- , :
  `Papers.arxiv_2309_02339.ConeSail.cone_identity`.
- : `Papers.arxiv_2309_02339.ConeSail.example2Sail`,
  `Papers.arxiv_2309_02339.ConeSail.example2_values`.

## Formalization Notes

None.
-/

@[expose] public section

open Finset TauCeti.Toric PaperLib.Toric

namespace Papers.arxiv_2309_02339

namespace ConeSail

variable {u₁ u₂ : Fin 2 → ℤ}

/-! ### 1. Inductive Case I and Case II sail reductions -/

/-- **Case I reduction** (`λ > 2`): given a non-unimodular `ConeSail u₁ u₂` whose last convexity
coefficient `λ = det(u₁, pts (k - 2)) ≥ 3`, replacing `u₁` by `û₁ = u₁ - w` (where
`w = pts (k - 1)`) produces a `ConeSail (u₁ - w) u₂` with the same length `k` and strictly smaller
volume `V̂ = V - a` (where `a = det(w, u₂)`). -/
def reduceCaseI (S : ConeSail u₁ u₂) (hk2 : 2 ≤ S.k)
    (hlam : 3 ≤ finTwoDet u₁ (S.pts ⟨S.k - 2, by omega⟩)) :
    ConeSail (u₁ - S.pts ⟨S.k - 1, by omega⟩) u₂ where
  k := S.k
  hk := S.hk
  pts := fun i ↦ if i.1 = S.k then u₁ - S.pts ⟨S.k - 1, by omega⟩ else S.pts i
  pts_zero := by simp only [show (0 : ℕ) ≠ S.k by omega, ↓reduceIte]; exact S.pts_zero
  pts_last := by simp
  unimodular := fun i ↦ by
    by_cases hi : i.1 + 1 = S.k
    · have his : i.succ.1 = S.k := hi
      have hic : i.castSucc.1 ≠ S.k := by simp only [Fin.val_castSucc]; omega
      have hic_eq : i.castSucc = ⟨S.k - 1, by omega⟩ := by ext; simp; omega
      simp only [his, ↓reduceIte, hic_eq, show S.k - 1 ≠ S.k by omega]
      rw [show u₁ - S.pts ⟨S.k - 1, by omega⟩ = u₁ + (-1 : ℤ) • S.pts ⟨S.k - 1, by omega⟩ by
          ext t; simp; ring,
        finTwoDet_add_left, finTwoDet_smul_left, finTwoDet_self, mul_zero, add_zero]
      exact S.det_last_pred hk2
    · have his : i.succ.1 ≠ S.k := hi
      have hic : i.castSucc.1 ≠ S.k := by simp only [Fin.val_castSucc]; omega
      simp only [his, hic, ↓reduceIte]
      exact S.unimodular i
  convex := fun i hi ↦ by
    by_cases heq : i + 2 = S.k
    · have h0 : i ≠ S.k := by omega
      simp only [heq, h0, ↓reduceIte]
      have hi_eq : (⟨i, by omega⟩ : Fin (S.k + 1)) = ⟨S.k - 2, by omega⟩ := by ext; simp; omega
      rw [hi_eq, show u₁ - S.pts ⟨S.k - 1, by omega⟩ = u₁ + (-1 : ℤ) • S.pts ⟨S.k - 1, by omega⟩ by
          ext t; simp; ring,
        finTwoDet_add_left, finTwoDet_smul_left]
      have hdet1 : finTwoDet (S.pts ⟨S.k - 1, by omega⟩) (S.pts ⟨S.k - 2, by omega⟩) = 1 := by
        have hu := S.unimodular ⟨S.k - 2, by omega⟩
        have hs : (⟨S.k - 2, by omega⟩ : Fin S.k).succ = ⟨S.k - 1, by omega⟩ := by ext; simp; omega
        have hc : (⟨S.k - 2, by omega⟩ : Fin S.k).castSucc = ⟨S.k - 2, by omega⟩ := rfl
        rwa [hs, hc] at hu
      rw [hdet1]; omega
    · have h0 : i ≠ S.k := by omega
      simp only [heq, h0, ↓reduceIte]
      exact S.convex i hi

/-- **Case II reduction** (`λ = 2`): given a non-unimodular `ConeSail u₁ u₂` whose last convexity
coefficient `λ = det(u₁, pts (k - 2)) = 2` (so `u₁ + pts (k - 2) = 2 w`), dropping `u₁` produces
a `ConeSail w u₂` with length `k - 1` and strictly smaller volume `V̂ = a < V`. -/
def reduceCaseII (S : ConeSail u₁ u₂) (hk2 : 2 ≤ S.k) :
    ConeSail (S.pts ⟨S.k - 1, by omega⟩) u₂ where
  k := S.k - 1
  hk := by omega
  pts := fun i ↦ S.pts ⟨i.1, by omega⟩
  pts_zero := S.pts_zero
  pts_last := rfl
  unimodular := fun i ↦ S.unimodular ⟨i.1, by omega⟩
  convex := fun i hi ↦ S.convex i (by omega)

/-! ### 2. Exact RHS differences for Case I and Case II -/

/-- Exact RHS difference in Case I (Section 4.2, Case I):
if `S` has `2 ≤ S.k`, `w = pts (k - 1)`, `V̂ = finTwoDet (u₁ - w) u₂`, `â = finTwoDet w u₂`,
`3 ≤ det(u₁, pts (k - 2))`, and `Ŝ = S.reduceCaseI hk2 hlam`, then
`(S.complementNvol + S.dualTrianglesNvol) - (Ŝ.complementNvol + Ŝ.dualTrianglesNvol) =
(â + 1) * (1 - (â + 1) / (V̂ * (V̂ + â)))`. -/
theorem rhs_sub_caseI (S : ConeSail u₁ u₂) (hk2 : 2 ≤ S.k)
    (hlam : 3 ≤ finTwoDet u₁ (S.pts ⟨S.k - 2, by omega⟩)) :
    let w := S.pts ⟨S.k - 1, by omega⟩
    let S' := S.reduceCaseI hk2 hlam
    let a := finTwoDet w u₂
    let Vhat := finTwoDet (u₁ - w) u₂
    (S.complementNvol + S.dualTrianglesNvol) - (S'.complementNvol + S'.dualTrianglesNvol) =
      ((a : ℚ) + 1) * (1 - ((a : ℚ) + 1) / ((Vhat : ℚ) * ((Vhat : ℚ) + (a : ℚ)))) := by
  intro w S' a Vhat
  have hgen := S.penultimate_gen_eq hk2
  have ha_pos : 0 < a := hgen.1
  have hV_eq : finTwoDet u₁ u₂ = Vhat + a := by
    dsimp only [Vhat, a]
    rw [show u₁ - w = u₁ + (-1 : ℤ) • w by ext t; simp; ring,
      finTwoDet_add_left, finTwoDet_smul_left]
    ring
  have hVhat_pos : 0 < Vhat := by linarith [hgen.2.1, hV_eq]
  have hV_pos : 0 < finTwoDet u₁ u₂ := S.det_pos
  have hVhat_Q : (Vhat : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hVhat_pos.ne'
  have hV_Q : ((finTwoDet u₁ u₂ : ℤ) : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hV_pos.ne'
  have hV_Q_eq : ((finTwoDet u₁ u₂ : ℤ) : ℚ) = (Vhat : ℚ) + (a : ℚ) := by exact_mod_cast hV_eq
  have hS'_k : S'.k = S.k := rfl
  have hcomp_diff : S.complementNvol - S'.complementNvol = (a : ℚ) := by
    rw [complementNvol_def, complementNvol_def, hS'_k, hV_Q_eq]; ring
  rw [S.dualTrianglesNvol_eq_signed, S'.dualTrianglesNvol_eq_signed]
  have hdual_eq : ∀ i : ℕ, (hi : i + 1 < S.k) →
      S.dualVec ⟨i, by omega⟩ = S'.dualVec ⟨i, by omega⟩ := by
    intro i hi
    rw [dualVec_def, dualVec_def]
    simp only [S', reduceCaseI, Fin.val_succ, Fin.val_castSucc,
      ite_eq_right (show i + 1 ≠ S.k by omega), ite_eq_right (show i ≠ S.k by omega)]
  let u1h := u₁ - w
  have hdet_h_ne : finTwoDet u1h u₂ ≠ 0 := hVhat_pos.ne'
  have hw_h : Vhat • w = a • u1h + u₂ := by
    have h1 := hgen.2.2
    rw [hV_eq] at h1
    ext t
    have ht := congrFun h1 t
    simp only [u1h, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at ht ⊢
    linarith
  have hms_hat : coneDual u1h u₂ = -dualBasisFst u1h u₂ - dualBasisSnd u1h u₂ :=
    coneDual_eq_neg_dualBasis_sum u1h u₂
  have hVa_ne : (Vhat : ℚ) + (a : ℚ) ≠ 0 := hV_Q_eq ▸ hV_Q
  have hms : coneDual u₁ u₂ = coneDual u1h u₂ +
      (((a : ℚ) + 1) / ((Vhat : ℚ) + (a : ℚ))) • dualBasisFst u1h u₂ := by
    set rhs := coneDual u1h u₂ + (((a : ℚ) + 1) / ((Vhat : ℚ) + (a : ℚ))) • dualBasisFst u1h u₂
    have hr_u2 : ratDot rhs (intToRatVec u₂) = -1 := by
      have h1 := ratDot_coneDual_right hdet_h_ne
      have h2 := ratDot_dualBasisFst_right u1h u₂
      rw [ratDot_apply] at h1 h2 ⊢
      simp only [rhs, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      linear_combination h1 + ((a : ℚ) + 1) / ((Vhat : ℚ) + (a : ℚ)) * h2
    have hr_u1 : ratDot rhs (intToRatVec u₁) = -1 := by
      have hu1_eq : intToRatVec u₁ = intToRatVec u1h + intToRatVec w := by
        rw [← intToRatVec_add]; congr 1; ext t; simp [u1h]
      have hw_Q : (Vhat : ℚ) • intToRatVec w = (a : ℚ) • intToRatVec u1h + intToRatVec u₂ := by
        have := congrArg intToRatVec hw_h
        rwa [intToRatVec_zsmul, intToRatVec_add, intToRatVec_zsmul] at this
      have h_u1_in_h : (Vhat : ℚ) • intToRatVec u₁ =
          ((Vhat : ℚ) + (a : ℚ)) • intToRatVec u1h + intToRatVec u₂ := by
        ext t
        have h1 := congrFun hu1_eq t
        have h2 := congrFun hw_Q t
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h1 h2 ⊢
        linear_combination (Vhat : ℚ) * h1 + h2
      have hd_u1h : ratDot rhs (intToRatVec u1h) = -((Vhat : ℚ) - 1) / ((Vhat : ℚ) + (a : ℚ)) := by
        have h1 := ratDot_coneDual_left hdet_h_ne
        have h2 := ratDot_dualBasisFst_left hdet_h_ne
        have hcomb : ratDot rhs (intToRatVec u1h) =
            -1 + ((a : ℚ) + 1) / ((Vhat : ℚ) + (a : ℚ)) := by
          rw [ratDot_apply] at h1 h2 ⊢
          simp only [rhs, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          linear_combination h1 + ((a : ℚ) + 1) / ((Vhat : ℚ) + (a : ℚ)) * h2
        rw [hcomb]; field_simp; ring
      have hmul : (Vhat : ℚ) * ratDot rhs (intToRatVec u₁) =
          ((Vhat : ℚ) + (a : ℚ)) * ratDot rhs (intToRatVec u1h) + ratDot rhs (intToRatVec u₂) := by
        rw [ratDot_apply, ratDot_apply, ratDot_apply]
        have h0 := congrFun h_u1_in_h 0
        have h1 := congrFun h_u1_in_h 1
        simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul] at h0 h1
        linear_combination rhs 0 * h0 + rhs 1 * h1
      rw [hd_u1h, hr_u2] at hmul
      apply mul_left_cancel₀ hVhat_Q
      rw [hmul]; field_simp; ring
    exact (coneDual_eq_of_ratDot_neg_one hV_pos.ne' hr_u1 hr_u2).symm
  have hlast_hat : intToRatVec (S'.dualVec ⟨S.k - 1, by omega⟩) =
      -dualBasisFst u1h u₂ + (((a - Vhat : ℤ) : ℚ)) • dualBasisSnd u1h u₂ := by
    have h1 := S'.dualVec_last_eq hk2
    have hpts_eq : S'.pts ⟨S'.k - 1, by omega⟩ = w := by
      change (if S.k - 1 = S.k then u₁ - w else S.pts ⟨S.k - 1, by omega⟩) = w
      rw [ite_eq_right (show S.k - 1 ≠ S.k by omega)]
    rw [hpts_eq] at h1
    exact h1
  have hlast_S : intToRatVec (S.dualVec ⟨S.k - 1, by omega⟩) =
      (-(Vhat : ℚ)) • dualBasisSnd u1h u₂ := by
    set rhs := (-(Vhat : ℚ)) • dualBasisSnd u1h u₂
    have hw_Q : (Vhat : ℚ) • intToRatVec w = (a : ℚ) • intToRatVec u1h + intToRatVec u₂ := by
      have := congrArg intToRatVec hw_h
      rwa [intToRatVec_zsmul, intToRatVec_add, intToRatVec_zsmul] at this
    have hd1 : ratDot rhs (intToRatVec u1h) = 0 := by
      have := ratDot_dualBasisSnd_left u1h u₂
      rw [ratDot_apply] at this ⊢
      simp only [rhs, Pi.smul_apply, smul_eq_mul]; linear_combination -(Vhat : ℚ) * this
    have hd2 : ratDot rhs (intToRatVec u₂) = -(Vhat : ℚ) := by
      have := ratDot_dualBasisSnd_right hdet_h_ne
      rw [ratDot_apply] at this ⊢
      simp only [rhs, Pi.smul_apply, smul_eq_mul]; linear_combination -(Vhat : ℚ) * this
    have h1 : ratDot rhs (intToRatVec u₁) = -1 := by
      have hu1_eq : intToRatVec u₁ = intToRatVec u1h + intToRatVec w := by
        rw [← intToRatVec_add]; congr 1; ext t; simp [u1h]
      have h_u1_in_h : (Vhat : ℚ) • intToRatVec u₁ =
          ((Vhat : ℚ) + (a : ℚ)) • intToRatVec u1h + intToRatVec u₂ := by
        ext t
        have h1 := congrFun hu1_eq t
        have h2 := congrFun hw_Q t
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h1 h2 ⊢
        linear_combination (Vhat : ℚ) * h1 + h2
      have hmul : (Vhat : ℚ) * ratDot rhs (intToRatVec u₁) =
          ((Vhat : ℚ) + (a : ℚ)) * ratDot rhs (intToRatVec u1h) + ratDot rhs (intToRatVec u₂) := by
        rw [ratDot_apply, ratDot_apply, ratDot_apply]
        have h0 := congrFun h_u1_in_h 0
        have h1 := congrFun h_u1_in_h 1
        simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul] at h0 h1
        linear_combination rhs 0 * h0 + rhs 1 * h1
      rw [hd1, hd2] at hmul
      apply mul_left_cancel₀ hVhat_Q; linarith
    have h2 : ratDot rhs (intToRatVec w) = -1 := by
      have hmul : (Vhat : ℚ) * ratDot rhs (intToRatVec w) =
          (a : ℚ) * ratDot rhs (intToRatVec u1h) + ratDot rhs (intToRatVec u₂) := by
        rw [ratDot_apply, ratDot_apply, ratDot_apply]
        have h0 := congrFun hw_Q 0
        have h1 := congrFun hw_Q 1
        simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul] at h0 h1
        linear_combination rhs 0 * h0 + rhs 1 * h1
      rw [hd1, hd2] at hmul
      apply mul_left_cancel₀ hVhat_Q; linarith
    have hdet_u1w : finTwoDet u₁ w = 1 := S.det_last_pred hk2
    have hdm := coneDual_eq_of_ratDot_neg_one (by rw [hdet_u1w]; decide) h1 h2
    rw [coneDual_eq_smoothPairDual hdet_u1w] at hdm
    rw [dualVec_def]
    have hs : (⟨S.k - 1, by omega⟩ : Fin S.k).succ = ⟨S.k, by omega⟩ := by ext; simp; omega
    have hc : (⟨S.k - 1, by omega⟩ : Fin S.k).castSucc = ⟨S.k - 1, by omega⟩ := rfl
    rw [hs, hc, S.pts_last]
    exact hdm.symm
  have hcollin_w :
      finTwoDet
        (intToRatVec (S'.dualVec ⟨S.k - 2, by omega⟩) -
          intToRatVec (S'.dualVec ⟨S.k - 1, by omega⟩))
        (intToRatVec (S.dualVec ⟨S.k - 1, by omega⟩) -
          intToRatVec (S'.dualVec ⟨S.k - 1, by omega⟩)) = 0 := by
    have h1 : ratDot (intToRatVec (S'.dualVec ⟨S.k - 2, by omega⟩)) (intToRatVec w) = -1 := by
      have ha := S'.ratDot_dualVec_succ ⟨S.k - 2, by omega⟩
      have hs : S'.pts (⟨S.k - 2, by omega⟩ : Fin S'.k).succ = w := by
        simp only [S', reduceCaseI, Fin.val_succ, ite_eq_right (show S.k - 2 + 1 ≠ S.k by omega)]
        congr 1; ext; simp; omega
      rwa [hs] at ha
    have h2 : ratDot (intToRatVec (S'.dualVec ⟨S.k - 1, by omega⟩)) (intToRatVec w) = -1 := by
      have ha := S'.ratDot_dualVec_castSucc ⟨S.k - 1, by omega⟩
      have hc : S'.pts (⟨S.k - 1, by omega⟩ : Fin S'.k).castSucc = w := by
        simp only [S', reduceCaseI, Fin.val_castSucc, ite_eq_right (show S.k - 1 ≠ S.k by omega)]
        rfl
      rwa [hc] at ha
    have h3 : ratDot (intToRatVec (S.dualVec ⟨S.k - 1, by omega⟩)) (intToRatVec w) = -1 :=
      S.ratDot_dualVec_castSucc ⟨S.k - 1, by omega⟩
    have hw_ne : w 0 ≠ 0 ∨ w 1 ≠ 0 := by
      by_contra h0; push Not at h0
      have : finTwoDet w u₂ = 0 := by rw [finTwoDet_apply, h0.1, h0.2]; ring
      omega
    rw [ratDot_apply] at h1 h2 h3
    simp only [intToRatVec_apply] at h1 h2 h3
    rw [finTwoDet_apply]
    simp only [Pi.sub_apply, intToRatVec_apply]
    rcases hw_ne with h0 | h0
    · have h0Q : (w 0 : ℚ) ≠ 0 := Int.cast_ne_zero.mpr h0
      apply mul_left_cancel₀ h0Q
      linear_combination
        ((S.dualVec ⟨S.k - 1, by omega⟩ 1 : ℚ) -
          (S'.dualVec ⟨S.k - 1, by omega⟩ 1 : ℚ)) * (h1 - h2) -
        ((S'.dualVec ⟨S.k - 2, by omega⟩ 1 : ℚ) -
          (S'.dualVec ⟨S.k - 1, by omega⟩ 1 : ℚ)) * (h3 - h2)
    · have h0Q : (w 1 : ℚ) ≠ 0 := Int.cast_ne_zero.mpr h0
      apply mul_left_cancel₀ h0Q
      linear_combination
        -((S.dualVec ⟨S.k - 1, by omega⟩ 0 : ℚ) -
          (S'.dualVec ⟨S.k - 1, by omega⟩ 0 : ℚ)) * (h1 - h2) +
        ((S'.dualVec ⟨S.k - 2, by omega⟩ 0 : ℚ) -
          (S'.dualVec ⟨S.k - 1, by omega⟩ 0 : ℚ)) * (h3 - h2)
  have hshift := signedDualTriangles_shift_basepoint S'.hk
    (fun i ↦ intToRatVec (S'.dualVec i)) (coneDual u1h u₂) (coneDual u₁ u₂)
  have hcol0 : finTwoDet (intToRatVec (S'.dualVec ⟨0, by omega⟩) - coneDual u1h u₂)
      (coneDual u₁ u₂ - coneDual u1h u₂) = 0 :=
    S'.dualVec_zero_sub_coneDual_collinear hdet_h_ne (ratDot_coneDual_right hV_pos.ne')
  have hsplit_S : S.signedDualTrianglesNvol =
      (∑ i ∈ Finset.range (S'.k - 1),
        if hi : i + 1 < S'.k then
          finTwoDet (intToRatVec (S'.dualVec ⟨i, by omega⟩) - coneDual u₁ u₂)
            (intToRatVec (S'.dualVec ⟨i + 1, hi⟩) - coneDual u₁ u₂)
        else 0) +
      finTwoDet (intToRatVec (S'.dualVec ⟨S.k - 1, by omega⟩) - coneDual u₁ u₂)
        (intToRatVec (S.dualVec ⟨S.k - 1, by omega⟩) - coneDual u₁ u₂) := by
    rw [signedDualTrianglesNvol_def]
    have hsplit_lhs : (∑ i ∈ Finset.range (S.k - 1),
        if hi : i + 1 < S.k then
          finTwoDet (intToRatVec (S.dualVec ⟨i, by omega⟩) - coneDual u₁ u₂)
            (intToRatVec (S.dualVec ⟨i + 1, hi⟩) - coneDual u₁ u₂)
        else 0) =
      (∑ i ∈ Finset.range (S.k - 2),
        if hi : i + 1 < S.k then
          finTwoDet (intToRatVec (S.dualVec ⟨i, by omega⟩) - coneDual u₁ u₂)
            (intToRatVec (S.dualVec ⟨i + 1, hi⟩) - coneDual u₁ u₂)
        else 0) +
      (if hi : (S.k - 2) + 1 < S.k then
        finTwoDet (intToRatVec (S.dualVec ⟨S.k - 2, by omega⟩) - coneDual u₁ u₂)
          (intToRatVec (S.dualVec ⟨(S.k - 2) + 1, hi⟩) - coneDual u₁ u₂)
      else 0) := by
      have hk_sub : S.k - 1 = (S.k - 2) + 1 := by omega
      rw [← Finset.sum_range_succ, ← hk_sub]
    rw [hsplit_lhs]
    have hsplit_rhs : (∑ i ∈ Finset.range (S'.k - 1),
        if hi : i + 1 < S'.k then
          finTwoDet (intToRatVec (S'.dualVec ⟨i, by omega⟩) - coneDual u₁ u₂)
            (intToRatVec (S'.dualVec ⟨i + 1, hi⟩) - coneDual u₁ u₂)
        else 0) =
      (∑ i ∈ Finset.range (S.k - 2),
        if hi : i + 1 < S'.k then
          finTwoDet (intToRatVec (S'.dualVec ⟨i, by omega⟩) - coneDual u₁ u₂)
            (intToRatVec (S'.dualVec ⟨i + 1, hi⟩) - coneDual u₁ u₂)
        else 0) +
      (if hi : (S.k - 2) + 1 < S'.k then
        finTwoDet (intToRatVec (S'.dualVec ⟨S.k - 2, by omega⟩) - coneDual u₁ u₂)
          (intToRatVec (S'.dualVec ⟨(S.k - 2) + 1, hi⟩) - coneDual u₁ u₂)
      else 0) := by
      have hk_sub : S'.k - 1 = (S.k - 2) + 1 := by omega
      rw [← Finset.sum_range_succ, ← hk_sub]
    rw [hsplit_rhs]
    have hpre : ∑ i ∈ Finset.range (S.k - 2),
        (if hi : i + 1 < S.k then
          finTwoDet (intToRatVec (S.dualVec ⟨i, by omega⟩) - coneDual u₁ u₂)
            (intToRatVec (S.dualVec ⟨i + 1, hi⟩) - coneDual u₁ u₂)
        else 0) =
      ∑ i ∈ Finset.range (S.k - 2),
        (if hi : i + 1 < S'.k then
          finTwoDet (intToRatVec (S'.dualVec ⟨i, by omega⟩) - coneDual u₁ u₂)
            (intToRatVec (S'.dualVec ⟨i + 1, hi⟩) - coneDual u₁ u₂)
        else 0) := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi_lt : i < S.k - 2 := Finset.mem_range.mp hi
      rw [dite_eq_left (by omega), dite_eq_left (by omega), hdual_eq i (by omega),
        hdual_eq (i + 1) (by omega)]
    rw [hpre, dite_eq_left (by omega), dite_eq_left (by omega), hdual_eq (S.k - 2) (by omega)]
    have hidx : (⟨S.k - 2 + 1, by omega⟩ : Fin S.k) = ⟨S.k - 1, by omega⟩ := by ext; simp; omega
    have hidx' : (⟨S.k - 2 + 1, by omega⟩ : Fin S'.k) = ⟨S.k - 1, by omega⟩ := by ext; simp; omega
    rw [hidx, hidx']
    have htri : finTwoDet (intToRatVec (S'.dualVec ⟨S.k - 2, by omega⟩) - coneDual u₁ u₂)
          (intToRatVec (S.dualVec ⟨S.k - 1, by omega⟩) - coneDual u₁ u₂) =
        finTwoDet (intToRatVec (S'.dualVec ⟨S.k - 2, by omega⟩) - coneDual u₁ u₂)
          (intToRatVec (S'.dualVec ⟨S.k - 1, by omega⟩) - coneDual u₁ u₂) +
        finTwoDet (intToRatVec (S'.dualVec ⟨S.k - 1, by omega⟩) - coneDual u₁ u₂)
          (intToRatVec (S.dualVec ⟨S.k - 1, by omega⟩) - coneDual u₁ u₂) := by
      rw [finTwoDet_apply] at hcollin_w
      rw [finTwoDet_apply, finTwoDet_apply, finTwoDet_apply]
      simp only [Pi.sub_apply] at hcollin_w ⊢
      linarith
    rw [htri]; ring
  have hdual_diff : S.signedDualTrianglesNvol - S'.signedDualTrianglesNvol =
      finTwoDet (intToRatVec (S'.dualVec ⟨S.k - 1, by omega⟩) - coneDual u1h u₂)
        (coneDual u₁ u₂ - coneDual u1h u₂) +
      finTwoDet (intToRatVec (S'.dualVec ⟨S.k - 1, by omega⟩) - coneDual u₁ u₂)
        (intToRatVec (S.dualVec ⟨S.k - 1, by omega⟩) - coneDual u₁ u₂) := by
    have hS'_eq : S'.signedDualTrianglesNvol =
        ∑ i ∈ Finset.range (S'.k - 1),
          if hi : i + 1 < S'.k then
            finTwoDet (intToRatVec (S'.dualVec ⟨i, by omega⟩) - coneDual u1h u₂)
              (intToRatVec (S'.dualVec ⟨i + 1, hi⟩) - coneDual u1h u₂)
          else 0 := rfl
    have hidx_last : (⟨S'.k - 1, by omega⟩ : Fin S'.k) = ⟨S.k - 1, by omega⟩ := by
      ext; simp [hS'_k]
    rw [hidx_last] at hshift
    rw [hsplit_S]
    linarith [hshift, hcol0, hS'_eq]
  have hdet_db : finTwoDet (dualBasisFst u1h u₂) (dualBasisSnd u1h u₂) = (Vhat : ℚ)⁻¹ :=
    finTwoDet_dualBasis hdet_h_ne
  have hterm1 : finTwoDet (intToRatVec (S'.dualVec ⟨S.k - 1, by omega⟩) - coneDual u1h u₂)
      (coneDual u₁ u₂ - coneDual u1h u₂) =
      ((Vhat : ℚ) - (a : ℚ) - 1) * ((a : ℚ) + 1) / ((Vhat : ℚ) * ((Vhat : ℚ) + (a : ℚ))) := by
    have hv1 : intToRatVec (S'.dualVec ⟨S.k - 1, by omega⟩) - coneDual u1h u₂ =
        (((a : ℚ) + 1 - (Vhat : ℚ))) • dualBasisSnd u1h u₂ := by
      rw [hlast_hat, hms_hat]; ext t; simp; ring
    have hv2 : coneDual u₁ u₂ - coneDual u1h u₂ =
        (((a : ℚ) + 1) / ((Vhat : ℚ) + (a : ℚ))) • dualBasisFst u1h u₂ := by
      rw [hms]; ext t; simp
    rw [hv1, hv2, finTwoDet_smul_left, finTwoDet_smul_right,
      finTwoDet_swap (dualBasisFst u1h u₂), hdet_db]
    field_simp; ring
  have hterm2 : finTwoDet (intToRatVec (S'.dualVec ⟨S.k - 1, by omega⟩) - coneDual u₁ u₂)
      (intToRatVec (S.dualVec ⟨S.k - 1, by omega⟩) - coneDual u₁ u₂) =
      ((Vhat : ℚ) - 1) / ((Vhat : ℚ) + (a : ℚ)) := by
    have hv1 : intToRatVec (S'.dualVec ⟨S.k - 1, by omega⟩) - coneDual u₁ u₂ =
        (-(((a : ℚ) + 1) / ((Vhat : ℚ) + (a : ℚ)))) • dualBasisFst u1h u₂ +
        (((a : ℚ) + 1 - (Vhat : ℚ))) • dualBasisSnd u1h u₂ := by
      rw [hlast_hat, hms, hms_hat]; ext t; simp; ring
    have hv2 : intToRatVec (S.dualVec ⟨S.k - 1, by omega⟩) - coneDual u₁ u₂ =
        (((Vhat : ℚ) - 1) / ((Vhat : ℚ) + (a : ℚ))) • dualBasisFst u1h u₂ +
        (1 - (Vhat : ℚ)) • dualBasisSnd u1h u₂ := by
      rw [hlast_S, hms, hms_hat]; ext t; simp; field_simp; ring
    rw [hv1, hv2, finTwoDet_add_left, finTwoDet_add_right, finTwoDet_add_right,
      finTwoDet_smul_left, finTwoDet_smul_right, finTwoDet_self,
      finTwoDet_smul_left, finTwoDet_smul_right,
      finTwoDet_smul_left, finTwoDet_smul_right, finTwoDet_swap (dualBasisFst u1h u₂),
      finTwoDet_smul_left, finTwoDet_smul_right, finTwoDet_self, hdet_db]
    field_simp; ring
  have htotal : (S.complementNvol + S.signedDualTrianglesNvol) -
      (S'.complementNvol + S'.signedDualTrianglesNvol) =
      (S.complementNvol - S'.complementNvol) +
        (S.signedDualTrianglesNvol - S'.signedDualTrianglesNvol) := by ring
  rw [htotal, hcomp_diff, hdual_diff, hterm1, hterm2]
  field_simp; ring

/-- Exact RHS difference in Case II (Section 4.2, Case II):
if `S` has `2 ≤ S.k` and `finTwoDet u₁ (S.pts ⟨S.k - 2, _⟩) = 2` (so `u₁ = 2 w - v`, where
`w = pts (k - 1)` and `v = pts (k - 2)`), letting `Ŝ = S.reduceCaseII hk2`, `V̂ = det(w, u₂)`,
and `â = det(v, u₂)` (so `V = 2 V̂ - â`), then
`(S.complementNvol + S.dualTrianglesNvol) - (Ŝ.complementNvol + Ŝ.dualTrianglesNvol) =
(V̂ - â - 1) * (1 + (V̂ - â - 1) / (V̂ * (2 V̂ - â)))`. -/
theorem rhs_sub_caseII (S : ConeSail u₁ u₂) (hk2 : 2 ≤ S.k)
    (hlam : finTwoDet u₁ (S.pts ⟨S.k - 2, by omega⟩) = 2) :
    let w := S.pts ⟨S.k - 1, by omega⟩
    let v := S.pts ⟨S.k - 2, by omega⟩
    let S' := S.reduceCaseII hk2
    let Vhat := finTwoDet w u₂
    let ahat := finTwoDet v u₂
    (S.complementNvol + S.dualTrianglesNvol) - (S'.complementNvol + S'.dualTrianglesNvol) =
      ((Vhat : ℚ) - (ahat : ℚ) - 1) *
        (1 + ((Vhat : ℚ) - (ahat : ℚ) - 1) / ((Vhat : ℚ) * (2 * (Vhat : ℚ) - (ahat : ℚ)))) := by
  intro w v S' Vhat ahat
  have hrel : v + u₁ = 2 • w := by
    have h1 := S.interior_relation (i := S.k - 2) (by omega)
    have hidx1 : (⟨S.k - 2 + 1, by omega⟩ : Fin (S.k + 1)) = ⟨S.k - 1, by omega⟩ := by
      ext; simp; omega
    have hidx2 : (⟨S.k - 2 + 2, by omega⟩ : Fin (S.k + 1)) = ⟨S.k, by omega⟩ := by
      ext; simp; omega
    rw [hidx1, hidx2, S.pts_last, hlam] at h1
    exact h1
  have hu1_eq : u₁ = 2 • w - v := by
    ext t; have ht := congrFun hrel t; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply] at ht ⊢
    omega
  have hV_eq : finTwoDet u₁ u₂ = 2 * Vhat - ahat := by
    rw [hu1_eq, show 2 • w - v = (2 : ℤ) • w + (-1 : ℤ) • v by ext t; simp; ring,
      finTwoDet_add_left, finTwoDet_smul_left, finTwoDet_smul_left]
    dsimp only [Vhat, ahat]; ring
  have hgen := S.penultimate_gen_eq hk2
  have hVhat_pos : 0 < Vhat := hgen.1
  have hV_pos : 0 < finTwoDet u₁ u₂ := S.det_pos
  have hVhat_Q : (Vhat : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hVhat_pos.ne'
  have hV_Q : ((finTwoDet u₁ u₂ : ℤ) : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hV_pos.ne'
  have hV_Q_eq : ((finTwoDet u₁ u₂ : ℤ) : ℚ) = 2 * (Vhat : ℚ) - (ahat : ℚ) := by
    exact_mod_cast hV_eq
  have h2Va_ne : 2 * (Vhat : ℚ) - (ahat : ℚ) ≠ 0 := hV_Q_eq ▸ hV_Q
  have hS'_k : S'.k = S.k - 1 := rfl
  have hcomp_diff : S.complementNvol - S'.complementNvol = (Vhat : ℚ) - (ahat : ℚ) - 1 := by
    rw [complementNvol_def, complementNvol_def]
    have hk_eq : (S'.k : ℚ) = (S.k : ℚ) - 1 := by
      rw [hS'_k, Nat.cast_sub (by omega : 1 ≤ S.k), Nat.cast_one]
    rw [hk_eq, hV_Q_eq]; ring
  rw [S.dualTrianglesNvol_eq_signed, S'.dualTrianglesNvol_eq_signed]
  have hdual_last_eq : S.dualVec ⟨S.k - 1, by omega⟩ = S.dualVec ⟨S.k - 2, by omega⟩ := by
    rw [dualVec_def, dualVec_def]
    have hs1 : (⟨S.k - 1, by omega⟩ : Fin S.k).succ = ⟨S.k, by omega⟩ := by ext; simp; omega
    have hc1 : (⟨S.k - 1, by omega⟩ : Fin S.k).castSucc = ⟨S.k - 1, by omega⟩ := rfl
    have hs2 : (⟨S.k - 2, by omega⟩ : Fin S.k).succ = ⟨S.k - 1, by omega⟩ := by ext; simp; omega
    have hc2 : (⟨S.k - 2, by omega⟩ : Fin S.k).castSucc = ⟨S.k - 2, by omega⟩ := rfl
    rw [hs1, hc1, hs2, hc2, S.pts_last]
    ext t
    have h0 := congrFun hrel 0
    have h1 := congrFun hrel 1
    simp only [Pi.add_apply, Pi.smul_apply, two_nsmul] at h0 h1
    fin_cases t
    · simp only [smoothPairDual_def]; change u₁ 1 - w 1 = w 1 - v 1; linarith
    · simp only [smoothPairDual_def]; change w 0 - u₁ 0 = v 0 - w 0; linarith
  have hdual_eq : ∀ i : ℕ, (hi : i < S.k - 1) →
      S.dualVec ⟨i, by omega⟩ = S'.dualVec ⟨i, hi⟩ := fun _ _ ↦ rfl
  have hS_eq_S'_shifted : S.signedDualTrianglesNvol =
      ∑ i ∈ Finset.range (S'.k - 1),
        if hi : i + 1 < S'.k then
          finTwoDet (intToRatVec (S'.dualVec ⟨i, by omega⟩) - coneDual u₁ u₂)
            (intToRatVec (S'.dualVec ⟨i + 1, hi⟩) - coneDual u₁ u₂)
        else 0 := by
    rw [signedDualTrianglesNvol_def]
    have hsplit : ∑ i ∈ Finset.range (S.k - 1),
        (if hi : i + 1 < S.k then
          finTwoDet (intToRatVec (S.dualVec ⟨i, by omega⟩) - coneDual u₁ u₂)
            (intToRatVec (S.dualVec ⟨i + 1, hi⟩) - coneDual u₁ u₂)
        else 0) =
      (∑ i ∈ Finset.range (S'.k - 1),
        if hi : i + 1 < S.k then
          finTwoDet (intToRatVec (S.dualVec ⟨i, by omega⟩) - coneDual u₁ u₂)
            (intToRatVec (S.dualVec ⟨i + 1, hi⟩) - coneDual u₁ u₂)
        else 0) +
      (if hi : (S'.k - 1) + 1 < S.k then
        finTwoDet (intToRatVec (S.dualVec ⟨S'.k - 1, by omega⟩) - coneDual u₁ u₂)
          (intToRatVec (S.dualVec ⟨(S'.k - 1) + 1, hi⟩) - coneDual u₁ u₂)
      else 0) := by
      have hk_sub : S.k - 1 = (S'.k - 1) + 1 := by omega
      rw [← Finset.sum_range_succ, ← hk_sub]
    rw [hsplit, dite_eq_left (by omega)]
    have hlast_zero : finTwoDet
        (intToRatVec (S.dualVec ⟨S'.k - 1, by omega⟩) - coneDual u₁ u₂)
        (intToRatVec (S.dualVec ⟨(S'.k - 1) + 1, by omega⟩) - coneDual u₁ u₂) = 0 := by
      have hi1 : (⟨S'.k - 1, by omega⟩ : Fin S.k) = ⟨S.k - 2, by omega⟩ := by
        ext; simp [hS'_k]; omega
      have hi2 : (⟨(S'.k - 1) + 1, by omega⟩ : Fin S.k) = ⟨S.k - 1, by omega⟩ := by
        ext; simp [hS'_k]; omega
      rw [hi1, hi2, hdual_last_eq, finTwoDet_self]
    rw [hlast_zero, add_zero]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi_lt : i < S'.k - 1 := Finset.mem_range.mp hi
    rw [dite_eq_left (by omega), dite_eq_left (by omega), hdual_eq i (by omega),
      hdual_eq (i + 1) (by omega)]
  have hshift := signedDualTriangles_shift_basepoint S'.hk
    (fun i ↦ intToRatVec (S'.dualVec i)) (coneDual w u₂) (coneDual u₁ u₂)
  have hcol0 : finTwoDet (intToRatVec (S'.dualVec ⟨0, by omega⟩) - coneDual w u₂)
      (coneDual u₁ u₂ - coneDual w u₂) = 0 :=
    S'.dualVec_zero_sub_coneDual_collinear hVhat_pos.ne' (ratDot_coneDual_right hV_pos.ne')
  have hdual_diff : S.signedDualTrianglesNvol - S'.signedDualTrianglesNvol =
      finTwoDet (intToRatVec (S'.dualVec ⟨S'.k - 1, by omega⟩) - coneDual w u₂)
        (coneDual u₁ u₂ - coneDual w u₂) := by
    have hS'_eq : S'.signedDualTrianglesNvol =
        ∑ i ∈ Finset.range (S'.k - 1),
          if hi : i + 1 < S'.k then
            finTwoDet (intToRatVec (S'.dualVec ⟨i, by omega⟩) - coneDual w u₂)
              (intToRatVec (S'.dualVec ⟨i + 1, hi⟩) - coneDual w u₂)
          else 0 := rfl
    rw [hS_eq_S'_shifted]
    linarith [hshift, hcol0, hS'_eq]
  have hdet_wv : finTwoDet w v = 1 := by
    have h1 := S.unimodular ⟨S.k - 2, by omega⟩
    have hs : (⟨S.k - 2, by omega⟩ : Fin S.k).succ = ⟨S.k - 1, by omega⟩ := by ext; simp; omega
    have hc : (⟨S.k - 2, by omega⟩ : Fin S.k).castSucc = ⟨S.k - 2, by omega⟩ := rfl
    rwa [hs, hc] at h1
  have hv_gen : Vhat • v = ahat • w + u₂ := by
    have hcr := finTwoDet_smul_eq w u₂ v
    rwa [hdet_wv, one_smul] at hcr
  have hms_hat : coneDual w u₂ = -dualBasisFst w u₂ - dualBasisSnd w u₂ :=
    coneDual_eq_neg_dualBasis_sum w u₂
  have hms : coneDual u₁ u₂ = coneDual w u₂ +
      (((Vhat : ℚ) - (ahat : ℚ) - 1) / (2 * (Vhat : ℚ) - (ahat : ℚ))) • dualBasisFst w u₂ := by
    set rhs := coneDual w u₂ +
      (((Vhat : ℚ) - (ahat : ℚ) - 1) / (2 * (Vhat : ℚ) - (ahat : ℚ))) • dualBasisFst w u₂
    have hr_u2 : ratDot rhs (intToRatVec u₂) = -1 := by
      have h1 := ratDot_coneDual_right hVhat_pos.ne'
      have h2 := ratDot_dualBasisFst_right w u₂
      rw [ratDot_apply] at h1 h2 ⊢
      simp only [rhs, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      linear_combination h1 + ((Vhat : ℚ) - (ahat : ℚ) - 1) / (2 * (Vhat : ℚ) - (ahat : ℚ)) * h2
    have hr_w : ratDot rhs (intToRatVec w) =
        (-((Vhat : ℚ) + 1)) / (2 * (Vhat : ℚ) - (ahat : ℚ)) := by
      have h1 := ratDot_coneDual_left hVhat_pos.ne'
      have h2 := ratDot_dualBasisFst_left hVhat_pos.ne'
      have hcomb : ratDot rhs (intToRatVec w) =
          -1 + ((Vhat : ℚ) - (ahat : ℚ) - 1) / (2 * (Vhat : ℚ) - (ahat : ℚ)) := by
        rw [ratDot_apply] at h1 h2 ⊢
        simp only [rhs, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        linear_combination h1 + ((Vhat : ℚ) - (ahat : ℚ) - 1) / (2 * (Vhat : ℚ) - (ahat : ℚ)) * h2
      rw [hcomb, eq_div_iff h2Va_ne]
      rw [add_mul, div_mul_cancel₀ _ h2Va_ne]; ring
    have hr_u1 : ratDot rhs (intToRatVec u₁) = -1 := by
      have hv_Q : (Vhat : ℚ) • intToRatVec v = (ahat : ℚ) • intToRatVec w + intToRatVec u₂ := by
        have := congrArg intToRatVec hv_gen
        rwa [intToRatVec_zsmul, intToRatVec_add, intToRatVec_zsmul] at this
      have hu1_Q : (Vhat : ℚ) • intToRatVec u₁ =
          (2 * (Vhat : ℚ) - (ahat : ℚ)) • intToRatVec w - intToRatVec u₂ := by
        ext t
        have h1 := congrFun hv_Q t
        have h2 := congrFun hu1_eq t
        simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          intToRatVec_apply] at h1 h2 ⊢
        have h2Q : (u₁ t : ℚ) = 2 * (w t : ℚ) - (v t : ℚ) := by exact_mod_cast h2
        linear_combination (Vhat : ℚ) * h2Q - h1
      have hmul : (Vhat : ℚ) * ratDot rhs (intToRatVec u₁) =
          (2 * (Vhat : ℚ) - (ahat : ℚ)) * ratDot rhs (intToRatVec w) -
            ratDot rhs (intToRatVec u₂) := by
        rw [ratDot_apply, ratDot_apply, ratDot_apply]
        have h0 := congrFun hu1_Q 0
        have h1 := congrFun hu1_Q 1
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at h0 h1
        linear_combination rhs 0 * h0 + rhs 1 * h1
      rw [hr_w, hr_u2] at hmul
      apply mul_left_cancel₀ hVhat_Q
      rw [hmul]; field_simp; ring
    exact (coneDual_eq_of_ratDot_neg_one hV_pos.ne' hr_u1 hr_u2).symm
  have hlast_hat : intToRatVec (S'.dualVec ⟨S'.k - 1, by omega⟩) =
      -dualBasisFst w u₂ + (((ahat - Vhat : ℤ) : ℚ)) • dualBasisSnd w u₂ := by
    by_cases hk3 : 2 ≤ S'.k
    · have h1 := S'.dualVec_last_eq hk3
      have hpts_eq : S'.pts ⟨S'.k - 1, by omega⟩ = v := by
        change S.pts ⟨S.k - 1 - 1, by omega⟩ = S.pts ⟨S.k - 2, by omega⟩
        congr 1
      rw [hpts_eq] at h1
      exact h1
    · have hk2' : S.k = 2 := by omega
      have hv_u2 : v = u₂ := by
        have hv0 : (⟨S.k - 2, by omega⟩ : Fin (S.k + 1)) = ⟨0, by omega⟩ := by ext; simp [hk2']
        dsimp only [v]; rw [hv0, S.pts_zero]
      have hahat0 : ahat = 0 := by dsimp only [ahat]; rw [hv_u2, finTwoDet_self]
      have hVhat1 : Vhat = 1 := by dsimp only [Vhat]; rw [← hv_u2]; exact hdet_wv
      have hdm : intToRatVec (S'.dualVec ⟨S'.k - 1, by omega⟩) = coneDual w u₂ := by
        rw [coneDual_eq_smoothPairDual hVhat1, dualVec_def]
        have hs : (⟨S'.k - 1, by omega⟩ : Fin S'.k).succ = ⟨S'.k, by omega⟩ := by
          ext; simp [hS'_k]; omega
        have hc : (⟨S'.k - 1, by omega⟩ : Fin S'.k).castSucc = ⟨0, by omega⟩ := by
          ext; simp [hS'_k]; omega
        rw [hs, hc, S'.pts_last, S'.pts_zero]
      rw [hdm, hms_hat, hahat0, hVhat1]; ext t; simp; ring
  have hdet_db : finTwoDet (dualBasisFst w u₂) (dualBasisSnd w u₂) = (Vhat : ℚ)⁻¹ :=
    finTwoDet_dualBasis hVhat_pos.ne'
  have hdual_val : finTwoDet (intToRatVec (S'.dualVec ⟨S'.k - 1, by omega⟩) - coneDual w u₂)
      (coneDual u₁ u₂ - coneDual w u₂) =
      ((Vhat : ℚ) - (ahat : ℚ) - 1) ^ 2 / ((Vhat : ℚ) * (2 * (Vhat : ℚ) - (ahat : ℚ))) := by
    have hv1 : intToRatVec (S'.dualVec ⟨S'.k - 1, by omega⟩) - coneDual w u₂ =
        (((ahat : ℚ) - (Vhat : ℚ) + 1)) • dualBasisSnd w u₂ := by
      rw [hlast_hat, hms_hat]; ext t; simp; ring
    have hv2 : coneDual u₁ u₂ - coneDual w u₂ =
        (((Vhat : ℚ) - (ahat : ℚ) - 1) / (2 * (Vhat : ℚ) - (ahat : ℚ))) • dualBasisFst w u₂ := by
      rw [hms]; ext t; simp
    rw [hv1, hv2, finTwoDet_smul_left, finTwoDet_smul_right,
      finTwoDet_swap (dualBasisFst w u₂), hdet_db]
    field_simp; ring
  have htotal : (S.complementNvol + S.signedDualTrianglesNvol) -
      (S'.complementNvol + S'.signedDualTrianglesNvol) =
      (S.complementNvol - S'.complementNvol) +
        (S.signedDualTrianglesNvol - S'.signedDualTrianglesNvol) := by ring
  rw [htotal, hcomp_diff, hdual_diff, hdual_val]
  field_simp

/-! ### 3. Main cone-wise identity (Theorem `theoCones`, Equation `eq:sail`) -/

/-- **Algebraic cone-wise identity for any `ConeSail u₁ u₂`**:
if `u₁, u₂` are primitive and `S : ConeSail u₁ u₂` has volume `V = finTwoDet u₁ u₂`, then
`coneLHS a V = S.complementNvol + S.dualTrianglesNvol` where `a` is the cone generator parameter.
Proved by strong induction on `V` via `reduceCaseI` and `reduceCaseII`. -/
theorem coneLHS_eq_rhs_of_sail :
    ∀ V : ℕ, ∀ {u₁ u₂ : Fin 2 → ℤ},
      (hu₁ : TauCeti.IsPrimitive u₁) → TauCeti.IsPrimitive u₂ →
      (S : ConeSail u₁ u₂) →
      (hV : finTwoDet u₁ u₂ = (V : ℤ)) →
      coneLHS (coneGenParam hu₁ S.det_pos) V = S.complementNvol + S.dualTrianglesNvol := by
  intro V
  induction V using Nat.strong_induction_on with
  | ind V ih =>
    intro u₁ u₂ hu₁ hu₂ S hV
    have hV_pos : 0 < V := by have := S.det_pos; omega
    by_cases hV1 : V = 1
    · subst hV1
      have hdet1 : finTwoDet u₁ u₂ = 1 := by simpa using hV
      have hk1 : S.k = 1 := by have := S.k_le_det; have := S.hk; omega
      have hcomp0 : S.complementNvol = 0 := by
        rw [complementNvol_def, hdet1, hk1]; norm_num
      have hdual0 : S.dualTrianglesNvol = 0 := by
        rw [dualTrianglesNvol_def, show S.k - 1 = 0 by omega, Finset.range_zero, Finset.sum_empty]
      rw [coneLHS_one, hcomp0, hdual0, add_zero]
    · have hVgt1 : 1 < V := by omega
      have hk2 : 2 ≤ S.k := S.two_le_k_of_one_lt_det (by omega)
      set w := S.pts ⟨S.k - 1, by omega⟩
      set v := S.pts ⟨S.k - 2, by omega⟩
      have hgen := S.penultimate_gen_eq hk2
      set aZ : ℤ := finTwoDet w u₂
      have ha_pos : 0 < aZ := hgen.1
      have ha_lt_V : aZ < (V : ℤ) := by have := hgen.2.1; change aZ < finTwoDet u₁ u₂ at this; omega
      set a : ℕ := aZ.toNat
      have ha_cast : (a : ℤ) = aZ := Int.toNat_of_nonneg ha_pos.le
      have ha_nat_pos : 0 < a := by omega
      have ha_nat_lt : a < V := by omega
      have hw_gen : finTwoDet u₁ u₂ • w = (a : ℤ) • u₁ + u₂ := by rw [ha_cast]; exact hgen.2.2
      have hparam_eq : coneGenParam hu₁ S.det_pos = a := by
        symm
        exact (existsUnique_coneGenParam hu₁ S.det_pos).unique
          ⟨by rw [hV]; exact_mod_cast ha_nat_lt, w, hw_gen⟩
          (existsUnique_coneGenParam hu₁ S.det_pos).choose_spec.1
      have hcop_aV : Nat.Coprime a V := by
        have hc := coprime_of_coneGen hu₂ S.det_pos hw_gen
        simpa [hV] using hc
      have hlam_ge : 2 ≤ finTwoDet u₁ v := by
        have hc := S.convex (S.k - 2) (by omega)
        have hidx : (⟨S.k - 2 + 2, by omega⟩ : Fin (S.k + 1)) = ⟨S.k, by omega⟩ := by
          ext; simp; omega
        rw [hidx, S.pts_last] at hc
        exact hc
      rw [hparam_eq]
      rcases eq_or_lt_of_le hlam_ge with hlam2 | hlam3
      · let S' := S.reduceCaseII hk2
        have hdet_wu2 : finTwoDet w u₂ = (a : ℤ) := ha_cast.symm
        have hw_prim : TauCeti.IsPrimitive w := by
          have h1 : finTwoDet u₁ w = 1 := S.det_last_pred hk2
          exact isPrimitiveLatticeVector_iff_isPrimitive.mp ⟨fun h0 ↦ by
              rw [h0, finTwoDet_zero_right] at h1; omega,
            fun d hd ↦ by
              have hd1 : (d : ℤ) ∣ finTwoDet u₁ w := by
                rw [finTwoDet_apply]
                exact dvd_sub (dvd_mul_of_dvd_right (hd 1) _) (dvd_mul_of_dvd_right (hd 0) _)
              rw [h1] at hd1
              exact Nat.eq_one_of_dvd_one (Int.ofNat_dvd.mp hd1)⟩
        have hih := ih a ha_nat_lt hw_prim hu₂ S' hdet_wu2
        have hrhs := S.rhs_sub_caseII hk2 hlam2.symm
        set ahatZ : ℤ := finTwoDet v u₂
        have hrel_case2 : v + u₁ = 2 • w := by
          have h1 := S.interior_relation (i := S.k - 2) (by omega)
          have hidx1 : (⟨S.k - 2 + 1, by omega⟩ : Fin (S.k + 1)) = ⟨S.k - 1, by omega⟩ := by
            ext; simp; omega
          have hidx2 : (⟨S.k - 2 + 2, by omega⟩ : Fin (S.k + 1)) = ⟨S.k, by omega⟩ := by
            ext; simp; omega
          rw [hidx1, hidx2, S.pts_last, ← hlam2] at h1
          exact h1
        have hV_eq_2a : (V : ℤ) = 2 * (a : ℤ) - ahatZ := by
          have hu1_eq : u₁ = 2 • w - v := by
            ext t; have ht := congrFun hrel_case2 t
            simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply] at ht ⊢; omega
          have hd := congrArg (fun z ↦ finTwoDet z u₂) hu1_eq
          rw [hV, show 2 • w - v = (2 : ℤ) • w + (-1 : ℤ) • v by ext t; simp; ring,
            finTwoDet_add_left, finTwoDet_smul_left, finTwoDet_smul_left, hdet_wu2] at hd
          dsimp only [ahatZ]; linarith
        by_cases ha1 : a = 1
        · have hV2 : V = 2 := by
            have hhat_nn : 0 ≤ ahatZ := by
              by_cases hk2' : S.k = 2
              · have hv0 : v = u₂ := by
                  have h0 : (⟨S.k - 2, by omega⟩ : Fin (S.k + 1)) = ⟨0, by omega⟩ := by
                    ext; simp [hk2']
                  dsimp only [v]; rw [h0, S.pts_zero]
                dsimp only [ahatZ]; rw [hv0, finTwoDet_self]
              · have hp := S.det_pts_pos (i := 0) (j := S.k - 2) (by omega) (by omega)
                rw [S.pts_zero] at hp; change 1 ≤ ahatZ at hp; omega
            omega
          have hahat0 : ahatZ = 0 := by omega
          have hlhs2 : coneLHS a V = 0 := by
            rw [ha1, hV2, coneLHS_def, dedekindSum_eq_gaussSum]
            norm_num [GaussSum.dedekindSum_one_two]
          have hlhs1 : coneLHS (coneGenParam hw_prim S'.det_pos) a = 0 := by
            rw [ha1]; exact coneLHS_one _
          rw [hlhs1] at hih
          rw [hlhs2]
          dsimp only [w, v] at hrhs hdet_wu2
          rw [hdet_wu2, ha1, show finTwoDet (S.pts ⟨S.k - 2, by omega⟩) u₂ = 0 from hahat0] at hrhs
          norm_num at hrhs
          linarith
        · have ha_ge2 : 2 ≤ a := by omega
          have hk3 : 2 ≤ S'.k := S'.two_le_k_of_one_lt_det (by change 1 < finTwoDet w u₂; omega)
          have hgen' := S'.penultimate_gen_eq hk3
          have hpts'_eq : S'.pts ⟨S'.k - 1, by omega⟩ = v := by
            change S.pts ⟨S.k - 1 - 1, by omega⟩ = S.pts ⟨S.k - 2, by omega⟩
            congr 1
          rw [hpts'_eq] at hgen'
          have hahat_pos : 0 < ahatZ := hgen'.1
          have hahat_lt : ahatZ < (a : ℤ) := by
            have := hgen'.2.1; change ahatZ < finTwoDet w u₂ at this; omega
          set ahat : ℕ := ahatZ.toNat
          have hahat_cast : (ahat : ℤ) = ahatZ := Int.toNat_of_nonneg hahat_pos.le
          have hahat_nat_pos : 0 < ahat := by omega
          have hahat_nat_lt : ahat < a := by omega
          have hV_nat_eq : V = 2 * a - ahat := by omega
          have hv_gen : finTwoDet w u₂ • v = (ahat : ℤ) • w + u₂ := by
            rw [hahat_cast]; exact hgen'.2.2
          have hparam'_eq : coneGenParam hw_prim S'.det_pos = ahat := by
            symm
            exact (existsUnique_coneGenParam hw_prim S'.det_pos).unique
              ⟨by rw [hdet_wu2]; exact_mod_cast hahat_nat_lt, v, hv_gen⟩
              (existsUnique_coneGenParam hw_prim S'.det_pos).choose_spec.1
          have hcop' : Nat.Coprime ahat a := by
            have hc := coprime_of_coneGen hu₂ S'.det_pos hv_gen
            have hdet_nat : (finTwoDet w u₂).natAbs = a := by
              rw [hdet_wu2]; exact Int.natAbs_natCast a
            rwa [hdet_nat] at hc
          have hlhs_diff := coneLHS_sub_caseII hahat_nat_pos hahat_nat_lt hcop'
          rw [← hV_nat_eq] at hlhs_diff
          rw [hparam'_eq] at hih
          dsimp only [w, v] at hrhs
          rw [hdet_wu2, show finTwoDet v u₂ = (ahat : ℤ) from hahat_cast.symm] at hrhs
          push_cast at hrhs
          linarith
      · let S' := S.reduceCaseI hk2 hlam3
        let u1h := u₁ - w
        set Vhat : ℕ := V - a
        have hVhat_pos : 0 < Vhat := by omega
        have hVhat_lt : Vhat < V := by omega
        have hV_add : V = Vhat + a := by omega
        have hdet_h : finTwoDet u1h u₂ = (Vhat : ℤ) := by
          dsimp only [u1h]
          rw [show u₁ - w = u₁ + (-1 : ℤ) • w by ext t; simp; ring,
            finTwoDet_add_left, finTwoDet_smul_left, hV,
            show finTwoDet w u₂ = (a : ℤ) from ha_cast.symm]
          omega
        have hu1h_prim : TauCeti.IsPrimitive u1h := by
          have h1 : finTwoDet u1h w = 1 := by
            dsimp only [u1h]
            rw [show u₁ - w = u₁ + (-1 : ℤ) • w by ext t; simp; ring,
              finTwoDet_add_left, finTwoDet_smul_left, finTwoDet_self, mul_zero, add_zero]
            exact S.det_last_pred hk2
          exact isPrimitiveLatticeVector_iff_isPrimitive.mp ⟨fun h0 ↦ by
              rw [h0, finTwoDet_zero_left] at h1; omega,
            fun d hd ↦ by
              have hd1 : (d : ℤ) ∣ finTwoDet u1h w := by
                rw [finTwoDet_apply]
                exact dvd_sub (dvd_mul_of_dvd_left (hd 0) _) (dvd_mul_of_dvd_left (hd 1) _)
              rw [h1] at hd1
              exact Nat.eq_one_of_dvd_one (Int.ofNat_dvd.mp hd1)⟩
        have hih := ih Vhat hVhat_lt hu1h_prim hu₂ S' hdet_h
        have hrhs := S.rhs_sub_caseI hk2 hlam3
        have hw_h : (Vhat : ℤ) • w = (a : ℤ) • u1h + u₂ := by
          have h1 := hw_gen
          rw [hV] at h1
          ext t
          have ht := congrFun h1 t
          simp only [u1h, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at ht ⊢
          have hVz : (V : ℤ) = (Vhat : ℤ) + (a : ℤ) := by omega
          linear_combination ht - w t * hVz
        have hparam'_eq : coneGenParam hu1h_prim S'.det_pos = a % Vhat := by
          symm
          have hdiv_nat : a % Vhat + Vhat * (a / Vhat) = a := Nat.mod_add_div a Vhat
          have hdivZ : ((a % Vhat : ℕ) : ℤ) + (Vhat : ℤ) * ((a / Vhat : ℕ) : ℤ) = (a : ℤ) := by
            exact_mod_cast hdiv_nat
          refine (existsUnique_coneGenParam hu1h_prim S'.det_pos).unique
            ⟨by rw [hdet_h]; exact_mod_cast Nat.mod_lt a hVhat_pos,
              w - ((a / Vhat : ℕ) : ℤ) • u1h, ?_⟩
            (existsUnique_coneGenParam hu1h_prim S'.det_pos).choose_spec.1
          rw [hdet_h]
          ext t
          have ht := congrFun hw_h t
          simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at ht ⊢
          linear_combination ht - u1h t * hdivZ
        have hper_a : coneLHS (a % Vhat) Vhat = coneLHS a Vhat := by
          rw [coneLHS_def, coneLHS_def]
          have hdiv_nat : a % Vhat + Vhat * (a / Vhat) = a := Nat.mod_add_div a Vhat
          have hper := dedekindSum_sub_mul (a : ℤ) ((a / Vhat : ℕ) : ℤ) Vhat
          have hsub : (a : ℤ) - ((a / Vhat : ℕ) : ℤ) * (Vhat : ℤ) = ((a % Vhat : ℕ) : ℤ) := by
            have hdivZ : ((a % Vhat : ℕ) : ℤ) + (Vhat : ℤ) * ((a / Vhat : ℕ) : ℤ) = (a : ℤ) := by
              exact_mod_cast hdiv_nat
            linarith
          rw [hsub] at hper
          rw [hper]
        have hcop_aVhat : Nat.Coprime a Vhat := by
          have h1 : Nat.Coprime a (Vhat + a) := hV_add ▸ hcop_aV
          rwa [Nat.coprime_add_self_right] at h1
        have hlhs_diff := coneLHS_sub_caseI ha_nat_pos hVhat_pos hcop_aVhat
        rw [← hV_add] at hlhs_diff
        rw [hparam'_eq, hper_a] at hih
        dsimp only [w] at hrhs
        rw [show finTwoDet (u₁ - w) u₂ = (Vhat : ℤ) from hdet_h,
          show finTwoDet w u₂ = (a : ℤ) from ha_cast.symm] at hrhs
        push_cast at hrhs
        linarith

/-- **Existence of the minimal Hirzebruch--Jung sail `ConeSail u₁ u₂`** for every positively
oriented primitive 2D cone (`finTwoDet u₁ u₂ > 0`). Constructed directly by strong induction on
`V = finTwoDet u₁ u₂`. -/
theorem exists_coneSail :
    ∀ V : ℕ, ∀ {u₁ u₂ : Fin 2 → ℤ},
      TauCeti.IsPrimitive u₁ → TauCeti.IsPrimitive u₂ →
      finTwoDet u₁ u₂ = (V : ℤ) → 0 < V →
      Nonempty (ConeSail u₁ u₂) := by
  intro V
  induction V using Nat.strong_induction_on with
  | ind V ih =>
    intro u₁ u₂ hu₁ hu₂ hV hVpos
    by_cases hV1 : V = 1
    · subst hV1
      exact ⟨ConeSail.ofUnimodular (by simpa using hV)⟩
    · have hVgt1 : 1 < V := by omega
      have hVdet_pos : 0 < finTwoDet u₁ u₂ := by omega
      set a := coneGenParam hu₁ hVdet_pos
      have ha_lt : a < V := by simpa [hV] using coneGenParam_lt hu₁ hVdet_pos
      have hcop : Nat.Coprime a V := by simpa [hV] using coneGenParam_coprime hu₁ hu₂ hVdet_pos
      have ha_pos : 0 < a := by
        by_contra h0
        have ha0 : a = 0 := by omega
        rw [ha0, Nat.coprime_zero_left] at hcop; omega
      obtain ⟨w, hw⟩ := exists_coneGenVec hu₁ hVdet_pos
      have hdet_wu2 : finTwoDet w u₂ = (a : ℤ) := by
        have h := congrArg (fun z ↦ finTwoDet z u₂) hw
        rw [finTwoDet_smul_left, finTwoDet_add_left, finTwoDet_smul_left, finTwoDet_self,
          add_zero, hV] at h
        exact mul_left_cancel₀ (Int.natCast_ne_zero.mpr hVpos.ne') (by linarith)
      have hdet_u1w : finTwoDet u₁ w = 1 := by
        have h := congrArg (finTwoDet u₁) hw
        rw [finTwoDet_smul_right, finTwoDet_add_right, finTwoDet_smul_right, finTwoDet_self,
          mul_zero, zero_add, hV] at h
        exact mul_left_cancel₀ (Int.natCast_ne_zero.mpr hVpos.ne') (by linarith)
      have hw_prim : TauCeti.IsPrimitive w :=
        isPrimitiveLatticeVector_iff_isPrimitive.mp ⟨fun h0 ↦ by
            rw [h0, finTwoDet_zero_right] at hdet_u1w; omega,
          fun d hd ↦ by
            have hd1 : (d : ℤ) ∣ finTwoDet u₁ w := by
              rw [finTwoDet_apply]
              exact dvd_sub (dvd_mul_of_dvd_right (hd 1) _) (dvd_mul_of_dvd_right (hd 0) _)
            rw [hdet_u1w] at hd1
            exact Nat.eq_one_of_dvd_one (Int.ofNat_dvd.mp hd1)⟩
      obtain ⟨Sw⟩ := ih a ha_lt hw_prim hu₂ hdet_wu2 ha_pos
      set v := Sw.pts ⟨Sw.k - 1, by have := Sw.hk; omega⟩
      have hdet_wv : finTwoDet w v = 1 := by
        have hu := Sw.unimodular ⟨Sw.k - 1, by have := Sw.hk; omega⟩
        have hs : (⟨Sw.k - 1, by have := Sw.hk; omega⟩ : Fin Sw.k).succ = ⟨Sw.k, by omega⟩ := by
          ext; simp; have := Sw.hk; omega
        have hc : (⟨Sw.k - 1, by have := Sw.hk; omega⟩ : Fin Sw.k).castSucc =
            ⟨Sw.k - 1, by have := Sw.hk; omega⟩ := rfl
        rwa [hs, hc, Sw.pts_last] at hu
      have hdet_u1v_ge2 : 2 ≤ finTwoDet u₁ v := by
        have hv_nonneg : 0 ≤ finTwoDet v u₂ := by
          by_cases hk1 : Sw.k = 1
          · have hv0 : v = u₂ := by
              have h0 : (⟨Sw.k - 1, by have := Sw.hk; omega⟩ : Fin (Sw.k + 1)) =
                  ⟨0, by omega⟩ := by ext; simp [hk1]
              dsimp only [v]; rw [h0, Sw.pts_zero]
            rw [hv0, finTwoDet_self]
          · have hp := Sw.det_pts_pos (i := 0) (j := Sw.k - 1) (by have := Sw.hk; omega)
              (by have := Sw.hk; omega)
            rw [Sw.pts_zero] at hp; change 1 ≤ finTwoDet v u₂ at hp; omega
        have hv_cr := finTwoDet_smul_eq w u₂ v
        rw [hdet_wu2, hdet_wv, one_smul] at hv_cr
        have hcomb : (a : ℤ) • u₁ = ((V : ℤ) + finTwoDet v u₂) • w - (a : ℤ) • v := by
          rw [hV] at hw
          ext t
          have h1 := congrFun hw t
          have h2 := congrFun hv_cr t
          simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h1 h2 ⊢
          linarith
        have hdet_comb := congrArg (fun z ↦ finTwoDet z v) hcomb
        rw [finTwoDet_smul_left,
          show ((V : ℤ) + finTwoDet v u₂) • w - (a : ℤ) • v =
            ((V : ℤ) + finTwoDet v u₂) • w + (-(a : ℤ)) • v by ext t; simp; ring,
          finTwoDet_add_left, finTwoDet_smul_left, finTwoDet_smul_left, finTwoDet_self,
          mul_zero, add_zero, hdet_wv, mul_one] at hdet_comb
        nlinarith
      refine ⟨{
        k := Sw.k + 1
        hk := by omega
        pts := fun i ↦ if hi : i.1 ≤ Sw.k then Sw.pts ⟨i.1, by omega⟩ else u₁
        pts_zero := by simp only [zero_le, ↓reduceDIte]; exact Sw.pts_zero
        pts_last := by simp
        unimodular := fun i ↦ by
          by_cases hi : i.1 + 1 ≤ Sw.k
          · simp only [Fin.val_succ, Fin.val_castSucc, hi, show i.1 ≤ Sw.k by omega, ↓reduceDIte]
            exact Sw.unimodular ⟨i.1, by omega⟩
          · have hieq : i.1 = Sw.k := by omega
            simp only [Fin.val_succ, Fin.val_castSucc, hi, show i.1 ≤ Sw.k by omega, ↓reduceDIte]
            have hidx : (⟨i.1, by omega⟩ : Fin (Sw.k + 1)) = ⟨Sw.k, by omega⟩ := Fin.ext hieq
            rw [hidx, Sw.pts_last]
            exact hdet_u1w
        convex := fun i hi ↦ by
          by_cases hi2 : i + 2 ≤ Sw.k
          · simp only [hi2, show i ≤ Sw.k by omega, ↓reduceDIte]
            exact Sw.convex i hi2
          · have hieq : i = Sw.k - 1 := by have := Sw.hk; omega
            simp only [hi2, show i ≤ Sw.k by omega, ↓reduceDIte]
            have hidx : (⟨i, by omega⟩ : Fin (Sw.k + 1)) = ⟨Sw.k - 1, by have := Sw.hk; omega⟩ :=
              Fin.ext hieq
            rw [hidx]
            exact hdet_u1v_ge2
      }⟩

/-- **Theorem `theoCones` (Equation `eq:sail`)**:
for every positively oriented primitive 2-dimensional cone `σ = cone(u₁, u₂)` with minimal sail
`S : ConeSail u₁ u₂`, volume `V = finTwoDet u₁ u₂`, and generating vector `w = (1/V)(a u₁ + u₂)`
(`a < V`),
`12 ∑_{n ∈ ∇_σ^∘ ∩ ℤ²} (κ(n) + 1)² = v(∇_σ \ sail_σ) + ∑_{i=1}^{k_σ - 1} v(conv[m_σ, i])`. -/
theorem cone_identity {u₁ u₂ w : Fin 2 → ℤ} {a V : ℕ}
    (hu₁ : TauCeti.IsPrimitive u₁) (hu₂ : TauCeti.IsPrimitive u₂)
    (S : ConeSail u₁ u₂) (hV : finTwoDet u₁ u₂ = (V : ℤ))
    (ha_lt : a < V) (hw : (V : ℤ) • w = (a : ℤ) • u₁ + u₂) :
    12 * ∑ n ∈ coneTriangleInteriorFinset u₁ u₂ w a V, (coneKappa u₁ u₂ n + 1) ^ 2 =
      S.complementNvol + S.dualTrianglesNvol := by
  have hVpos : 0 < V := by have := S.det_pos; omega
  have hcop : Nat.Coprime a V := by
    have hc := coprime_of_coneGen hu₂ S.det_pos (hV.symm ▸ hw)
    simpa [hV] using hc
  have hparam : coneGenParam hu₁ S.det_pos = a := by
    symm
    exact (existsUnique_coneGenParam hu₁ S.det_pos).unique
      ⟨by rw [hV]; exact_mod_cast ha_lt, w, hV.symm ▸ hw⟩
      (existsUnique_coneGenParam hu₁ S.det_pos).choose_spec.1
  rw [twelve_mul_sum_coneTriangleInterior_eq hu₁ hV hVpos hcop hw, ← coneLHS_def, ← hparam]
  exact coneLHS_eq_rhs_of_sail V hu₁ hu₂ S hV

/-! ### 4. Concrete verification of Example `ex2` -/

/-- The minimal sail of the cone `σ = cone((3, 2), (-1, 2))` from Example `ex2` (`k_σ = 3`,
vertices `(-1, 2), (0, 1), (1, 1), (3, 2)`). -/
def example2Sail : ConeSail ![3, 2] ![-1, 2] where
  k := 3
  hk := by decide
  pts := ![![-1, 2], ![0, 1], ![1, 1], ![3, 2]]
  pts_zero := rfl
  pts_last := rfl
  unimodular := fun i ↦ by fin_cases i <;> decide
  convex := fun i hi ↦ by
    match i with
    | 0 => decide +revert
    | 1 => decide +revert
    | n + 2 => omega

/-- Example `ex2`: `m_σ = (0, -1/2)`, `m_{σ, 1} = (-1, -1)`, `m_{σ, 2} = (0, -1)`,
`m_{σ, 3} = (1, -2)`, `v(∇_σ \ sail_σ) = 5`, `∑ v(conv(m_σ, m_{σ, i}, m_{σ, i+1})) = 1`, and
`12 ∑_{n ∈ ∇_σ^∘ ∩ ℤ²} (κ(n) + 1)² = 6 = 5 + 1`. -/
theorem example2_values :
    coneDual ![3, 2] ![-1, 2] = ![0, (-1 : ℚ) / 2] ∧
    example2Sail.dualVec ⟨0, by decide⟩ = ![-1, -1] ∧
    example2Sail.dualVec ⟨1, by decide⟩ = ![0, -1] ∧
    example2Sail.dualVec ⟨2, by decide⟩ = ![1, -2] ∧
    example2Sail.complementNvol = 5 ∧
    example2Sail.dualTrianglesNvol = 1 := by
  have hm : coneDual ![3, 2] ![-1, 2] = ![0, (-1 : ℚ) / 2] := by
    ext k; fin_cases k <;> norm_num [coneDual_def, smoothPairDual_def, finTwoDet_apply]
  have hd0 : example2Sail.dualVec ⟨0, by decide⟩ = ![-1, -1] := by
    ext k; fin_cases k <;> decide
  have hd1 : example2Sail.dualVec ⟨1, by decide⟩ = ![0, -1] := by
    ext k; fin_cases k <;> decide
  have hd2 : example2Sail.dualVec ⟨2, by decide⟩ = ![1, -2] := by
    ext k; fin_cases k <;> decide
  refine ⟨hm, hd0, hd1, hd2, ?_, ?_⟩
  · rw [complementNvol_def]; norm_num [example2Sail, finTwoDet_apply]
  · rw [dualTrianglesNvol_eq_signed, signedDualTrianglesNvol_def]
    change (∑ i ∈ Finset.range 2,
      if hi : i + 1 < example2Sail.k then
        finTwoDet (intToRatVec (example2Sail.dualVec ⟨i, by omega⟩) - coneDual ![3, 2] ![-1, 2])
          (intToRatVec (example2Sail.dualVec ⟨i + 1, hi⟩) - coneDual ![3, 2] ![-1, 2])
      else 0) = 1
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    have h01 : (1 : ℕ) < example2Sail.k := by decide
    have h12 : (2 : ℕ) < example2Sail.k := by decide
    rw [dite_eq_left h01, dite_eq_left h12, hd0, hd1, hd2, hm]
    rw [finTwoDet_apply, finTwoDet_apply]
    simp only [Pi.sub_apply, intToRatVec_apply]
    norm_num

end ConeSail

end Papers.arxiv_2309_02339
