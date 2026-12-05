module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maksim V. Kukushkin, "Schatten-von Neumann
   classes with more subtle asymptotics than one of the power type", arXiv:2303.11627v1,
   https://arxiv.org/abs/2303.11627. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_11627.AbelLidskii
public import Papers.arxiv_2303_11627.ExamplesAndErrata

import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.Analysis.Normed.Lp.Diagonal.Basic
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Adjoint
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Diagonal

/-!
# Joint Non-Vacuity Witnesses for Theorems 1, 2, and 3

Formalizes non-degenerate, non-selfadjoint / non-normal joint non-vacuity witnesses for
Theorems 1 (`theorem1_branches`), 2 (`theorem2_abelLidskii`), and 3
(`theorem3_abelLidskii_with_gaps` for $\alpha > 1$ and `theorem3_abelLidskii_with_gaps_of_lt_one`
for $0 < \alpha < 1$) of M. V. Kukushkin, *Schatten-von Neumann classes with more subtle asymptotics
than one of the power type* (`arXiv:2303.11627v1`).

## Main declarations

- `theorem1_joint_witness`: joint `(H1)`/`(H2)` and two-sided $R_H$ asymptotics inhabitation on
  non-selfadjoint sectorial form inverses for both $\mu = 1/2 \le 1$ and $\mu = 2 > 1$.
- `theorem2_joint_witness`: joint inhabitation of `theorem2_abelLidskii` on the non-normal
  Example 2 operator at $\alpha = 3/2$, $\theta = \pi/4$.
- `theorem3_joint_witness`: joint inhabitation of `theorem3_abelLidskii_with_gaps` ($\alpha = 3/2$)
  and `theorem3_abelLidskii_with_gaps_of_lt_one` ($\alpha = 2/3$) on non-normal subtle-asymptotic
  sectorial operators.

## Source correspondence

`main.tex` (`arXiv:2303.11627v1`, compiled lines 1--1487):
- Section 3.1 (lines 420--425, Theorem 1): `theorem1_joint_witness`.
- Section 3.5 (lines 839--845): `theorem2_joint_witness`.
- Section 3.5 (lines 865--879, 1033): `theorem3_joint_witness`.

## Formalization Notes

None.
-/

open scoped InnerProductSpace NNReal ENNReal BigOperators ComplexStarModule
open Filter MeasureTheory Set Topology

namespace Papers.arxiv_2303_11627

public section

/-! ### 1. Non-selfadjoint joint non-vacuity witness for Theorem 1 -/

section TheoremOneWitness

private noncomputable def thm1Phi (μ : ℝ) (n : ℕ) : ℂ :=
  (1 + Complex.I) * (((n + 1 : ℝ) ^ μ : ℝ) : ℂ)

private lemma thm1Phi_norm {μ : ℝ} (n : ℕ) :
    ‖thm1Phi μ n‖ = Real.sqrt 2 * (n + 1 : ℝ) ^ μ := by
  have h1i : ‖(1 : ℂ) + Complex.I‖ = Real.sqrt 2 := by
    rw [Complex.norm_def, Complex.normSq_apply]; norm_num
  rw [thm1Phi, norm_mul, h1i, Complex.norm_real,
    Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _)]

private lemma thm1Phi_pos (μ : ℝ) (n : ℕ) : 0 < ‖thm1Phi μ n‖ := by
  rw [thm1Phi_norm]; positivity

private lemma thm1Phi_tendsto {μ : ℝ} (hμ : 0 < μ) :
    Tendsto (fun n : ℕ ↦ ‖thm1Phi μ n‖) atTop atTop := by
  simp_rw [thm1Phi_norm]
  exact ((tendsto_rpow_atTop hμ).comp
    (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)).const_mul_atTop
    (Real.sqrt_pos.mpr zero_lt_two)

private lemma thm1Phi_sec (μ : ℝ) (n : ℕ) : thm1Phi μ n ∈ Complex.closedSector (Real.pi / 4) := by
  rw [mem_closedSector_iff_tan (by positivity) (by linarith [Real.pi_pos]), thm1Phi]
  have hr : (0 : ℝ) ≤ (n + 1 : ℝ) ^ μ := Real.rpow_nonneg (by positivity) _
  simp only [Complex.mul_re, Complex.add_re, Complex.one_re, Complex.I_re, add_zero,
    Complex.ofReal_re, Complex.add_im, Complex.one_im, Complex.I_im, zero_add, Complex.ofReal_im,
    mul_zero, sub_zero, Complex.mul_im, one_mul, Real.tan_pi_div_four, abs_of_nonneg hr]
  exact ⟨hr, le_rfl⟩

private lemma theorem1_joint_witness_of_pos {μ : ℝ} (hμ : 0 < μ) :
    ∃ (ι : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2)
      (L : finSuppSubmodule →ₗ[ℂ] lp (fun _ : ℕ ↦ ℂ) 2) (C₁ C₂ : ℝ),
      IsCompactEmbedding ι ∧ ∃ hL : SatisfiesH2 ι L C₁ C₂,
      (∃ c₁ > 0, ∃ c₂ > 0, ∀ n : ℕ,
        c₁ * (n + 1 : ℝ) ^ (-μ) ≤
          ((realFormInv ι dense_finSuppSubmodule L hL).singularValue n : ℝ) ∧
        ((realFormInv ι dense_finSuppSubmodule L hL).singularValue n : ℝ) ≤
          c₂ * (n + 1 : ℝ) ^ (-μ)) ∧
      sectorialFormInv ι dense_finSuppSubmodule L hL ≠
        (sectorialFormInv ι dense_finSuppSubmodule L hL).adjoint ∧
      MemSchattenStar (1 / μ) (sectorialFormInv ι dense_finSuppSubmodule L hL) ∧
      (1 < μ → ∃ s : ℝ, 0 < s ∧ s ≤ 1 / μ ∧
        ((sectorialFormInv ι dense_finSuppSubmodule L hL).MemSchatten s ∨
          MemSchattenStar s (sectorialFormInv ι dense_finSuppSubmodule L hL))) := by
  have hφ_pos := thm1Phi_pos μ
  have hφ_tend := thm1Phi_tendsto hμ
  let ι := diagWeightOp (thm1Phi μ) hφ_tend
  let L := diagWeightedOp (thm1Phi μ)
  have hι : IsCompactEmbedding ι := isCompactEmbedding_diagWeightOp hφ_pos hφ_tend
  have hL : SatisfiesH2 ι L 1 (Real.cos (Real.pi / 4)) :=
    satisfiesH2_diagWeightedOp (by positivity) (by linarith [Real.pi_pos]) (thm1Phi_sec μ)
      hφ_pos hφ_tend
  let w : ℕ → ℝ≥0 := fun n ↦ Real.toNNReal (‖thm1Phi μ n‖ ^ (-(1 / 2 : ℝ)))
  have hw_anti : Antitone w := fun m n hmn ↦ by
    rw [← NNReal.coe_le_coe]
    dsimp only [w]
    rw [Real.coe_toNNReal _ (Real.rpow_nonneg (norm_nonneg _) _),
      Real.coe_toNNReal _ (Real.rpow_nonneg (norm_nonneg _) _), thm1Phi_norm, thm1Phi_norm]
    refine Real.rpow_le_rpow_of_nonpos (z := -(1 / 2 : ℝ)) (by positivity) ?_ (by norm_num)
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by positivity) (by exact_mod_cast Nat.add_le_add_right hmn 1) hμ.le)
      (Real.sqrt_nonneg _)
  have hι_eq : ι = lp.diagonalCLM (p := 2) (lp.ofAntitone ℂ hw_anti) := by
    ext x n
    change ι x n = (lp.diagonalCLM (p := 2) (lp.ofAntitone ℂ hw_anti) x) n
    rw [diagWeightOp_apply, lp.diagonalCLM_apply, lp.ofAntitone_apply]
    dsimp only [w]
    rw [Real.coe_toNNReal _ (Real.rpow_nonneg (norm_nonneg _) _)]; rfl
  have hι_sv : ∀ n : ℕ, (ι.singularValue n : ℝ) ^ 2 = (Real.sqrt 2)⁻¹ * (n + 1 : ℝ) ^ (-μ) := by
    intro n
    have hsv : ι.singularValue n = w n := by
      rw [hι_eq, lp.singularValue_diagonalCLM_ofAntitone hw_anti n]
    rw [hsv]
    dsimp only [w]
    rw [Real.coe_toNNReal _ (Real.rpow_nonneg (norm_nonneg _) _),
      ← Real.rpow_natCast (‖thm1Phi μ n‖ ^ (-(1 / 2 : ℝ))) 2,
      ← Real.rpow_mul (norm_nonneg _), show (-(1 / 2 : ℝ)) * (2 : ℕ) = -1 by norm_num,
      Real.rpow_neg_one, thm1Phi_norm, mul_inv, Real.rpow_neg (by positivity)]
  have hc2_pos : 0 < (Real.cos (Real.pi / 4))⁻¹ := inv_pos.mpr
    (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩)
  have h_asymp : ∃ c₁ > 0, ∃ c₂ > 0, ∀ n : ℕ,
      c₁ * (n + 1 : ℝ) ^ (-μ) ≤
        ((realFormInv ι dense_finSuppSubmodule L hL).singularValue n : ℝ) ∧
      ((realFormInv ι dense_finSuppSubmodule L hL).singularValue n : ℝ) ≤
        c₂ * (n + 1 : ℝ) ^ (-μ) := by
    refine ⟨(Real.sqrt 2)⁻¹, by positivity, (Real.cos (Real.pi / 4))⁻¹ * (Real.sqrt 2)⁻¹,
      by positivity, fun n ↦ ?_⟩
    have heq := singularValue_realFormInv_equiv hι dense_finSuppSubmodule hL n
    rw [hι_sv n, inv_one, one_mul, ← mul_assoc] at heq
    exact heq
  have hbr := theorem1_branches hι dense_finSuppSubmodule hL hμ h_asymp
  have hnonsa : sectorialFormInv ι dense_finSuppSubmodule L hL ≠
      (sectorialFormInv ι dense_finSuppSubmodule L hL).adjoint := by
    intro hadj
    let F : lp (fun _ : ℕ ↦ ℂ) 2 := lp.single (2 : ℝ≥0∞) 0 (1 : ℂ)
    obtain ⟨u, hu_eq, hu_form⟩ :=
      exists_sectorialFormInv_preimage ι dense_finSuppSubmodule hL F
    have hu_ne : u ≠ 0 := by
      intro hu0
      have h0 := hu_form (lp.single (2 : ℝ≥0∞) 0 (1 : ℂ))
      rw [hu0, map_zero, lp.inner_eq_tsum, tsum_eq_single 0] at h0
      · change (0 : ℂ) = ⟪ι (lp.single 2 0 1) 0, F 0⟫_ℂ at h0
        rw [diagWeightOp_apply] at h0
        simp only [F, lp.single_apply, Pi.single_eq_same, mul_one, RCLike.inner_apply',
          Complex.conj_ofReal] at h0
        exact (Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos (hφ_pos 0) _).ne') h0.symm
      · intro k hk; simp [F, lp.single_apply, Pi.single_eq_of_ne hk]
    have him_eq_re : ∀ v : lp (fun _ : ℕ ↦ ℂ) 2,
        (extendedForm ι dense_finSuppSubmodule L hL v v).im =
          (extendedForm ι dense_finSuppSubmodule L hL v v).re := by
      intro v
      refine dense_finSuppSubmodule.induction (P := fun x ↦
          (extendedForm ι dense_finSuppSubmodule L hL x x).im =
            (extendedForm ι dense_finSuppSubmodule L hL x x).re) ?_
        (isClosed_eq
          (Complex.continuous_im.comp
            ((extendedForm ι dense_finSuppSubmodule L hL).continuous.clm_apply continuous_id))
          (Complex.continuous_re.comp
            ((extendedForm ι dense_finSuppSubmodule L hL).continuous.clm_apply continuous_id))) v
      intro x hx
      let xm : finSuppSubmodule := ⟨x, hx⟩
      change (extendedForm ι dense_finSuppSubmodule L hL xm.1 xm.1).im =
        (extendedForm ι dense_finSuppSubmodule L hL xm.1 xm.1).re
      rw [extendedForm_apply_coe]
      have hx_fin : (Function.support (xm.1 : ℕ → ℂ)).Finite := mem_finSuppSubmodule_iff.mp xm.2
      let s : Finset ℕ := hx_fin.toFinset
      have hxs : Function.support (xm.1 : ℕ → ℂ) ⊆ (s : Set ℕ) :=
        fun n hn ↦ Finset.mem_coe.mpr (hx_fin.mem_toFinset.mpr hn)
      rw [lp.inner_eq_tsum, tsum_eq_sum (s := s)]
      · rw [Complex.im_sum, Complex.re_sum]
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        rw [diagWeightOp_apply, diagWeightedOp_apply (thm1Phi μ) hφ_tend, diagWeightOp_apply,
          RCLike.inner_apply', map_mul, Complex.conj_ofReal]
        have h1 : starRingEnd ℂ (xm.1 n) * xm.1 n = ((‖xm.1 n‖ ^ 2 : ℝ) : ℂ) := by
          rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        have h2 : (((‖thm1Phi μ n‖ ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * starRingEnd ℂ (xm.1 n)) *
              (thm1Phi μ n * (((‖thm1Phi μ n‖ ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * xm.1 n)) =
            thm1Phi μ n *
              (((‖thm1Phi μ n‖ ^ (-(1 / 2 : ℝ)) : ℝ) ^ 2 * ‖xm.1 n‖ ^ 2 : ℝ) : ℂ) := by
          have h2' :
              (((‖thm1Phi μ n‖ ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * starRingEnd ℂ (xm.1 n)) *
                (thm1Phi μ n * (((‖thm1Phi μ n‖ ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * xm.1 n)) =
              thm1Phi μ n *
                ((((‖thm1Phi μ n‖ ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) ^ 2) *
                  (starRingEnd ℂ (xm.1 n) * xm.1 n)) := by ring
          rw [h2', h1, ← Complex.ofReal_pow, ← Complex.ofReal_mul]
        rw [h2, thm1Phi, mul_assoc, ← Complex.ofReal_mul, add_mul, one_mul]
        simp only [Complex.add_im, Complex.add_re, Complex.mul_im, Complex.mul_re,
          Complex.ofReal_im, Complex.ofReal_re, Complex.I_im, Complex.I_re]
        ring
      · intro n hn
        have hx0 : xm.1 n = 0 := by by_contra h; exact hn (hxs h)
        rw [diagWeightOp_apply, hx0, mul_zero, inner_zero_left]
    have hcoer : 0 < (extendedForm ι dense_finSuppSubmodule L hL u u).re := by
      have hc := coercive_extendedForm ι dense_finSuppSubmodule hL u
      have hcos_pos : 0 < Real.cos (Real.pi / 4) :=
        Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      have hnu : 0 < Real.cos (Real.pi / 4) * ‖u‖ ^ 2 :=
        mul_pos hcos_pos (sq_pos_of_pos (norm_pos_iff.mpr hu_ne))
      linarith
    have hin_self : ⟪sectorialFormInv ι dense_finSuppSubmodule L hL F, F⟫_ℂ =
        extendedForm ι dense_finSuppSubmodule L hL u u := by
      rw [← hu_eq, ← hu_form u]
    have hin_eq : ⟪sectorialFormInv ι dense_finSuppSubmodule L hL F, F⟫_ℂ =
        ⟪F, sectorialFormInv ι dense_finSuppSubmodule L hL F⟫_ℂ := by
      have h1 : ⟪sectorialFormInv ι dense_finSuppSubmodule L hL F, F⟫_ℂ =
          ⟪F, (sectorialFormInv ι dense_finSuppSubmodule L hL).adjoint F⟫_ℂ :=
        (ContinuousLinearMap.adjoint_inner_right _ F F).symm
      rw [h1, ← hadj]
    have him0 : (⟪sectorialFormInv ι dense_finSuppSubmodule L hL F, F⟫_ℂ).im = 0 := by
      have hconj := congrArg Complex.im (inner_conj_symm
        (sectorialFormInv ι dense_finSuppSubmodule L hL F) F)
      rw [Complex.conj_im, ← hin_eq] at hconj; linarith
    rw [hin_self, him_eq_re] at him0; linarith
  exact ⟨ι, L, 1, Real.cos (Real.pi / 4), hι, hL, h_asymp, hnonsa, hbr.2.2, hbr.2.1⟩

/-- Joint non-vacuity witness for Theorem 1 (`main.tex` lines 420–425) in both the `μ ≤ 1` branch
(`μ = 1/2`) and the `1 < μ` branch (`μ = 2`), realized by non-selfadjoint sectorial form
inverses `sectorialFormInv` satisfying `(H1)`, `(H2)`, and two-sided $R_H$ singular-value
asymptotics. -/
theorem theorem1_joint_witness :
    (∃ (ι : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2)
        (L : finSuppSubmodule →ₗ[ℂ] lp (fun _ : ℕ ↦ ℂ) 2) (C₁ C₂ : ℝ),
        IsCompactEmbedding ι ∧ ∃ hL : SatisfiesH2 ι L C₁ C₂,
        (1 / 2 : ℝ) ≤ 1 ∧
        (∃ c₁ > 0, ∃ c₂ > 0, ∀ n : ℕ,
          c₁ * (n + 1 : ℝ) ^ (-(1 / 2 : ℝ)) ≤
            ((realFormInv ι dense_finSuppSubmodule L hL).singularValue n : ℝ) ∧
          ((realFormInv ι dense_finSuppSubmodule L hL).singularValue n : ℝ) ≤
            c₂ * (n + 1 : ℝ) ^ (-(1 / 2 : ℝ))) ∧
        sectorialFormInv ι dense_finSuppSubmodule L hL ≠
          (sectorialFormInv ι dense_finSuppSubmodule L hL).adjoint ∧
        MemSchattenStar (1 / (1 / 2 : ℝ)) (sectorialFormInv ι dense_finSuppSubmodule L hL)) ∧
      (∃ (ι : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2)
        (L : finSuppSubmodule →ₗ[ℂ] lp (fun _ : ℕ ↦ ℂ) 2) (C₁ C₂ : ℝ),
        IsCompactEmbedding ι ∧ ∃ hL : SatisfiesH2 ι L C₁ C₂,
        (1 : ℝ) < 2 ∧
        (∃ c₁ > 0, ∃ c₂ > 0, ∀ n : ℕ,
          c₁ * (n + 1 : ℝ) ^ (-(2 : ℝ)) ≤
            ((realFormInv ι dense_finSuppSubmodule L hL).singularValue n : ℝ) ∧
          ((realFormInv ι dense_finSuppSubmodule L hL).singularValue n : ℝ) ≤
            c₂ * (n + 1 : ℝ) ^ (-(2 : ℝ))) ∧
        sectorialFormInv ι dense_finSuppSubmodule L hL ≠
          (sectorialFormInv ι dense_finSuppSubmodule L hL).adjoint ∧
        MemSchattenStar (1 / (2 : ℝ)) (sectorialFormInv ι dense_finSuppSubmodule L hL) ∧
        ∃ s : ℝ, 0 < s ∧ s ≤ 1 / (2 : ℝ) ∧
          ((sectorialFormInv ι dense_finSuppSubmodule L hL).MemSchatten s ∨
            MemSchattenStar s (sectorialFormInv ι dense_finSuppSubmodule L hL))) := by
  obtain ⟨ι₁, L₁, C₁₁, C₂₁, hι₁, hL₁, ha₁, hn₁, hs₁, -⟩ :=
    theorem1_joint_witness_of_pos (μ := 1 / 2) (by norm_num)
  obtain ⟨ι₂, L₂, C₁₂, C₂₂, hι₂, hL₂, ha₂, hn₂, hs₂, hbr₂⟩ :=
    theorem1_joint_witness_of_pos (μ := 2) (by norm_num)
  exact ⟨⟨ι₁, L₁, C₁₁, C₂₁, hι₁, hL₁, by norm_num, ha₁, hn₁, hs₁⟩,
    ⟨ι₂, L₂, C₁₂, C₂₂, hι₂, hL₂, by norm_num, ha₂, hn₂, hs₂, hbr₂ (by norm_num)⟩⟩

end TheoremOneWitness

/-! ### 2. Non-normal joint non-vacuity witnesses for Theorems 2 and 3 -/

section TheoremsTwoThreeWitnesses

/-- Joint non-vacuity witness for Theorem 2 (`\label{T2}`, `main.tex` lines 839–845) on the
non-normal Example 2 operator `B = example2NonNormalOp (3/2) (π/4)`. -/
theorem theorem2_joint_witness :
    let B := example2NonNormalOp (3 / 2) (Real.pi / 4)
    IsCompactOperator B ∧ IsSectorialCLM B (Real.pi / 4) ∧
      B * B.adjoint ≠ B.adjoint * B ∧ MemSchattenStar (3 / 2) B ∧
      ((fun n : ℕ ↦ (B.singularValue n : ℝ)) =o[atTop]
        (fun n : ℕ ↦ (n + 1 : ℝ) ^ (-1 / (3 / 2 : ℝ)))) ∧
      ∃ ev : ℕ → ℂ, ∃ N : ℕ → ℕ,
        IsEigenvalueEnum B ev ∧ SatisfiesS1 B (Real.pi / 4) (3 / 2) ev N := by
  intro B
  obtain ⟨hcomp, hsec, hnonnorm, hstar, ho⟩ :=
    example2NonNormalOp_properties (ρ := 3 / 2) (θ₀ := Real.pi / 4)
      (by norm_num) (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  have hnonint : ∀ k : ℕ, (3 / 2 : ℝ) ≠ (k : ℝ) := fun k heq ↦ by
    have h2 : (3 : ℝ) = ((2 * k : ℕ) : ℝ) := by push_cast; linarith
    have h2' : 3 = 2 * k := by exact_mod_cast h2
    omega
  have hθα : Real.pi / 4 < Real.pi / (2 * (3 / 2 : ℝ)) := by
    rw [show 2 * (3 / 2 : ℝ) = 3 by norm_num]
    exact div_lt_div_of_pos_left Real.pi_pos (by norm_num) (by norm_num)
  exact ⟨hcomp, hsec, hnonnorm, hstar, ho,
    theorem2_abelLidskii hcomp hsec (by norm_num) hnonint hθα hstar ho⟩

private lemma lp2_norm_sq_eq_tsum' (x : lp (fun _ : ℕ ↦ ℂ) 2) :
    ‖x‖ ^ 2 = ∑' n : ℕ, ‖x n‖ ^ 2 := by
  have hinner : (⟪x, x⟫_ℂ).re = ‖x‖ ^ 2 := by
    simpa only [RCLike.re_to_complex] using
      (InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) x).symm
  have hhas : HasSum (fun n : ℕ ↦ ‖x n‖ ^ 2) (⟪x, x⟫_ℂ).re :=
    (Complex.reCLM.hasSum (lp.hasSum_inner x x)).congr_fun fun n ↦ by
      rw [Complex.reCLM_apply]
      simpa only [RCLike.re_to_complex] using InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) (x n)
  rw [← hinner, hhas.tsum_eq]

private noncomputable def lpSwap01' : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ ⟨fun n ↦ x (Equiv.swap 0 1 n), memℓp_gen <|
        (Equiv.swap (0 : ℕ) 1).summable_iff.mpr
          ((memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)).mp x.2)⟩
      map_add' := fun _ _ ↦ by ext n; rfl
      map_smul' := fun _ _ ↦ by ext n; rfl }
    1 fun x ↦ by
      rw [one_mul]; refine le_of_sq_le_sq ?_ (norm_nonneg _)
      rw [lp2_norm_sq_eq_tsum', lp2_norm_sq_eq_tsum']
      exact ((Equiv.swap (0 : ℕ) 1).tsum_eq (fun n ↦ ‖x n‖ ^ 2)).le

private lemma lpSwap01'_apply (x : lp (fun _ : ℕ ↦ ℂ) 2) (n : ℕ) :
    lpSwap01' x n = x (Equiv.swap 0 1 n) := rfl

private lemma lpSwap01'_norm (x : lp (fun _ : ℕ ↦ ℂ) 2) : ‖lpSwap01' x‖ = ‖x‖ :=
  (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
    rw [lp2_norm_sq_eq_tsum', lp2_norm_sq_eq_tsum']
    exact (Equiv.swap (0 : ℕ) 1).tsum_eq (fun n ↦ ‖x n‖ ^ 2)

private lemma lpSwap01'_isSelfAdjoint : IsSelfAdjoint lpSwap01' :=
  ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr fun x y ↦
    HasSum.unique (lp.hasSum_inner (lpSwap01' x) y) <| by
      rw [← (Equiv.swap (0 : ℕ) 1).hasSum_iff]
      exact (lp.hasSum_inner x (lpSwap01' y)).congr_fun fun n ↦ by
        change ⟪x (Equiv.swap 0 1 (Equiv.swap 0 1 n)), y (Equiv.swap 0 1 n)⟫_ℂ =
          ⟪x n, y (Equiv.swap 0 1 n)⟫_ℂ
        rw [Equiv.swap_apply_self]

private lemma nonNormalDiag_properties {c : ℕ → ℝ≥0} (hc : Antitone c)
    (hc_pos : ∀ n, 0 < c n) (hc_01 : c 1 < c 0) :
    ∃ B : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2,
      (ℜ B : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2) =
          lp.diagonalCLM (p := 2) (lp.ofAntitone ℂ hc) ∧
      IsSectorialCLM B (Real.pi / 4) ∧ B * B.adjoint ≠ B.adjoint * B := by
  let sc : ℕ → ℝ≥0 := fun n ↦ Real.toNNReal (Real.sqrt (c n))
  have hsc_coe (n : ℕ) : (sc n : ℝ) = Real.sqrt (c n) := Real.coe_toNNReal _ (Real.sqrt_nonneg _)
  have hsc_anti : Antitone sc := fun _ _ hmn ↦
    NNReal.coe_le_coe.mp (by rw [hsc_coe, hsc_coe]; exact Real.sqrt_le_sqrt (hc hmn))
  let S := lp.diagonalCLM (p := 2) (lp.ofAntitone ℂ hsc_anti)
  let U : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 := 1 + Complex.I • lpSwap01'
  let B := S ∘L U ∘L S
  have hS_apply (x : lp (fun _ : ℕ ↦ ℂ) 2) (n : ℕ) : S x n = ((sc n : ℝ) : ℂ) * x n :=
    (lp.diagonalCLM_apply _ x n).trans (by rw [lp.ofAntitone_apply]; rfl)
  have hS_sa : S.adjoint = S := (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr fun x y ↦
    HasSum.unique (lp.hasSum_inner (S x) y) ((lp.hasSum_inner x (S y)).congr_fun fun n ↦ by
      change ⟪S x n, y n⟫_ℂ = ⟪x n, S y n⟫_ℂ
      rw [hS_apply, hS_apply, RCLike.inner_apply', RCLike.inner_apply', map_mul,
        Complex.conj_ofReal]; ring)).adjoint_eq
  have hS_sq : S * S = lp.diagonalCLM (p := 2) (lp.ofAntitone ℂ hc) := by
    refine ContinuousLinearMap.ext fun x ↦ lp.ext <| funext fun n ↦ ?_
    change S (S x) n = (lp.diagonalCLM (p := 2) (lp.ofAntitone ℂ hc) x) n
    rw [hS_apply, hS_apply, lp.diagonalCLM_apply, lp.ofAntitone_apply, ← mul_assoc, hsc_coe,
      ← Complex.ofReal_mul, Real.mul_self_sqrt (NNReal.coe_nonneg _)]; rfl
  have hU_adj : U.adjoint = 1 - Complex.I • lpSwap01' := by
    simp only [U, map_add, ContinuousLinearMap.adjoint_one, map_smulₛₗ, Complex.conj_I,
      lpSwap01'_isSelfAdjoint.adjoint_eq, neg_smul, ← sub_eq_add_neg]
  have hReB : (ℜ B : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2) =
      lp.diagonalCLM (p := 2) (lp.ofAntitone ℂ hc) := by
    have hr : (ℜ B : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2) =
        ((2 : ℂ)⁻¹) • (B + B.adjoint) :=
      ContinuousLinearMap.ext fun x ↦ lp.ext <| funext fun n ↦ by
        rw [realPart_apply_coe, ContinuousLinearMap.star_eq_adjoint]
        change (2⁻¹ : ℝ) • ((B + B.adjoint) x n) = ((2 : ℂ)⁻¹) • ((B + B.adjoint) x n)
        rw [Complex.real_smul]; push_cast; rfl
    rw [hr]
    refine ContinuousLinearMap.ext fun x ↦ lp.ext <| funext fun n ↦ ?_
    have h2 : U + U.adjoint = (2 : ℂ) • (1 : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] _) := by
      rw [hU_adj]; ext y k; simp [U]; ring
    have h1 : B x + B.adjoint x = S ((U + U.adjoint) (S x)) := by
      rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp, hS_sa,
        ContinuousLinearMap.comp_assoc]
      simp only [B, ContinuousLinearMap.comp_apply, add_apply, map_add]
    rw [smul_apply, add_apply, h1, h2, smul_apply, map_smul, one_apply_eq_self,
      ← mul_apply_eq_comp, hS_sq, smul_smul]; norm_num
  have hsec : IsSectorialCLM B (Real.pi / 4) := by
    refine isSectorialCLM_iff.mpr ⟨by positivity, by linarith [Real.pi_pos], fun z hz ↦ ?_⟩
    obtain ⟨x, _, rfl⟩ := ContinuousLinearMap.mem_numericalRange_iff.mp hz
    have hS_in : ⟪x, B x⟫_ℂ = ⟪S x, U (S x)⟫_ℂ := by
      change ⟪x, S (U (S x))⟫_ℂ = _; rw [← ContinuousLinearMap.adjoint_inner_left, hS_sa]
    have him0 : (⟪S x, lpSwap01' (S x)⟫_ℂ).im = 0 := Complex.conj_eq_iff_im.mp <| by
      rw [inner_conj_symm]
      exact ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp lpSwap01'_isSelfAdjoint _ _
    have hreal : ⟪S x, lpSwap01' (S x)⟫_ℂ = ((⟪S x, lpSwap01' (S x)⟫_ℂ).re : ℂ) :=
      Complex.ext rfl (by simp [him0])
    have hS_self : ⟪S x, S x⟫_ℂ = ((‖S x‖ ^ 2 : ℝ) : ℂ) := Complex.ext
      (by simpa only [RCLike.re_to_complex, Complex.ofReal_re] using
        (InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) (S x)).symm)
      (Complex.conj_eq_iff_im.mp (inner_conj_symm (S x) (S x)))
    have hUx : U (S x) = S x + Complex.I • lpSwap01' (S x) := rfl
    rw [mem_closedSector_iff_tan (by positivity : 0 ≤ Real.pi / 4) (by linarith [Real.pi_pos]),
      hS_in, hUx, inner_add_right, inner_smul_right, hS_self, hreal, Real.tan_pi_div_four,
      one_mul]
    have hcs : |(⟪S x, lpSwap01' (S x)⟫_ℂ).re| ≤ ‖S x‖ ^ 2 :=
      (Complex.abs_re_le_norm _).trans <|
        (norm_inner_le_norm _ _).trans_eq (by rw [lpSwap01'_norm, ← pow_two])
    simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul, sub_zero, add_zero,
      one_mul]
    exact ⟨sq_nonneg _, by simpa only [zero_add] using hcs⟩
  have hB_apply (s : ℂ) (x : lp (fun _ : ℕ ↦ ℂ) 2) (n : ℕ) :
      (S ∘L (1 + (s * Complex.I) • lpSwap01') ∘L S) x n =
        ((c n : ℝ) : ℂ) * x n + s * Complex.I * (Real.sqrt (c n) : ℂ) *
          (Real.sqrt (c (Equiv.swap 0 1 n)) : ℂ) * x (Equiv.swap 0 1 n) := by
    simp only [ContinuousLinearMap.comp_apply, hS_apply, add_apply, one_apply_eq_self, smul_apply,
      lp.coeFn_add, Pi.add_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, lpSwap01'_apply]
    rw [mul_add, ← mul_assoc ((sc n : ℝ) : ℂ), hsc_coe, hsc_coe, ← Complex.ofReal_mul,
      Real.mul_self_sqrt (NNReal.coe_nonneg _)]; ring
  have hB_eq : B = S ∘L (1 + ((1 : ℂ) * Complex.I) • lpSwap01') ∘L S := by
    simp [B, U]
  have hBa_eq : B.adjoint = S ∘L (1 + ((-1 : ℂ) * Complex.I) • lpSwap01') ∘L S := by
    rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp, hS_sa, hU_adj,
      ContinuousLinearMap.comp_assoc, neg_one_mul, neg_smul, sub_eq_add_neg]
  have hnonnorm : B * B.adjoint ≠ B.adjoint * B := by
    intro heq
    let e₀ : lp (fun _ : ℕ ↦ ℂ) 2 := lp.single (2 : ℝ≥0∞) 0 (1 : ℂ)
    have hval := congrArg (fun T : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 ↦ T e₀ 1) heq
    change B (B.adjoint e₀) 1 = B.adjoint (B e₀) 1 at hval
    have hB0 : B e₀ 0 = ((c 0 : ℝ) : ℂ) := by
      rw [hB_eq, hB_apply]; simp [e₀, lp.single_apply]
    have hB1 : B e₀ 1 = Complex.I * (Real.sqrt (c 1) : ℂ) * (Real.sqrt (c 0) : ℂ) := by
      rw [hB_eq, hB_apply]; simp [e₀, lp.single_apply]
    have hBa0 : B.adjoint e₀ 0 = ((c 0 : ℝ) : ℂ) := by
      rw [hBa_eq, hB_apply]; simp [e₀, lp.single_apply]
    have hBa1 : B.adjoint e₀ 1 = -Complex.I * (Real.sqrt (c 1) : ℂ) * (Real.sqrt (c 0) : ℂ) := by
      rw [hBa_eq, hB_apply, Equiv.swap_apply_right]
      simp [e₀, lp.single_apply]
    have hval1 : B (B.adjoint e₀) 1 = Complex.I * (Real.sqrt (c 1) : ℂ) * (Real.sqrt (c 0) : ℂ) *
        (((c 0 : ℝ) : ℂ) - ((c 1 : ℝ) : ℂ)) := by
      rw [show B (B.adjoint e₀) 1 = (S ∘L (1 + ((1 : ℂ) * Complex.I) • lpSwap01') ∘L S)
          (B.adjoint e₀) 1 from congrArg (fun T ↦ T (B.adjoint e₀) 1) hB_eq,
        hB_apply, Equiv.swap_apply_right, hBa0, hBa1]
      ring
    have hval2 : B.adjoint (B e₀) 1 = Complex.I * (Real.sqrt (c 1) : ℂ) * (Real.sqrt (c 0) : ℂ) *
        (((c 1 : ℝ) : ℂ) - ((c 0 : ℝ) : ℂ)) := by
      rw [show B.adjoint (B e₀) 1 = (S ∘L (1 + ((-1 : ℂ) * Complex.I) • lpSwap01') ∘L S)
          (B e₀) 1 from congrArg (fun T ↦ T (B e₀) 1) hBa_eq,
        hB_apply, Equiv.swap_apply_right, hB0, hB1]
      ring
    rw [hval1, hval2] at hval
    have hdiff : Complex.I * (Real.sqrt (c 1) : ℂ) * (Real.sqrt (c 0) : ℂ) *
        (2 * (((c 0 : ℝ) : ℂ) - ((c 1 : ℝ) : ℂ))) = 0 := by linear_combination hval
    have hne : ∀ {r : ℝ}, 0 < r → (r : ℂ) ≠ 0 := fun h ↦ Complex.ofReal_ne_zero.mpr h.ne'
    have hsub : ((c 0 : ℝ) : ℂ) - ((c 1 : ℝ) : ℂ) ≠ 0 := by
      rw [← Complex.ofReal_sub, Complex.ofReal_ne_zero]
      exact sub_ne_zero.mpr (NNReal.coe_lt_coe.mpr hc_01).ne'
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero Complex.I_ne_zero
      (hne (Real.sqrt_pos.mpr (NNReal.coe_pos.mpr (hc_pos 1)))))
      (hne (Real.sqrt_pos.mpr (NNReal.coe_pos.mpr (hc_pos 0)))))
      (mul_ne_zero two_ne_zero hsub) hdiff
  exact ⟨B, hReB, hsec, hnonnorm⟩

private lemma exp_exp_one_sub_one_lt_thirty : Real.exp (Real.exp 1) - 1 < 30 := by
  have he1 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have he3 : Real.exp (Real.exp 1) < Real.exp 3 := Real.exp_lt_exp.mpr he1
  have h3 : Real.exp 3 = Real.exp 1 * Real.exp 1 * Real.exp 1 := by
    rw [← Real.exp_add, ← Real.exp_add]; norm_num
  nlinarith [Real.exp_pos 1]

private lemma example1Seq_strictMono' {κ q : ℝ} (hκ : 0 < κ)
    (hq : Real.exp (Real.exp 1) - 1 < q) : StrictMono (example1Seq κ q) := by
  intro m n hmn
  have hm1 : (1 : ℝ) ≤ (m + 1 : ℝ) := by exact_mod_cast Nat.succ_pos m
  have hq0 : 0 < q := by
    have h1 : (1 : ℝ) < Real.exp 1 := Real.one_lt_exp_iff.mpr zero_lt_one
    linarith [Real.one_lt_exp_iff.mpr (zero_lt_one.trans h1)]
  have hlt : (m + 1 : ℝ) < (n + 1 : ℝ) := by exact_mod_cast Nat.add_lt_add_right hmn 1
  have hl1 : Real.exp 1 < Real.log ((m + 1 : ℝ) + q) := by
    rw [← Real.log_exp (Real.exp 1)]; exact Real.log_lt_log (Real.exp_pos _) (by linarith)
  have hl1_pos : 0 < Real.log ((m + 1 : ℝ) + q) := (Real.exp_pos 1).trans hl1
  have hl2 : 1 < Real.log (Real.log ((m + 1 : ℝ) + q)) := by
    nth_rw 1 [← Real.log_exp 1]; exact Real.log_lt_log (Real.exp_pos 1) hl1
  have hlog1 : Real.log ((m + 1 : ℝ) + q) < Real.log ((n + 1 : ℝ) + q) :=
    Real.log_lt_log (by linarith) (by linarith)
  have hlog2 : Real.log (Real.log ((m + 1 : ℝ) + q)) <
      Real.log (Real.log ((n + 1 : ℝ) + q)) := Real.log_lt_log hl1_pos hlog1
  rw [example1Seq_def, example1Seq_def]
  refine Real.rpow_lt_rpow (by positivity) ?_ hκ
  have h12 : (m + 1 : ℝ) * Real.log ((m + 1 : ℝ) + q) <
      (n + 1 : ℝ) * Real.log ((n + 1 : ℝ) + q) :=
    mul_lt_mul hlt hlog1.le hl1_pos (by positivity)
  exact mul_lt_mul h12 hlog2.le (zero_lt_one.trans hl2)
    (mul_nonneg (by positivity) (hl1_pos.trans hlog1).le)

private lemma theorem3_witness_of_kappa {α κ : ℝ} (hα : 0 < α) (hκ : 0 < κ)
    (hκα : 1 / κ = α) :
    ∃ B : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2,
      IsCompactOperator B ∧ IsSectorialCLM B (Real.pi / 4) ∧
      B * B.adjoint ≠ B.adjoint * B ∧ MemSchattenStar α B ∧
      ((fun m : ℕ ↦ logPowDeriv (1 / α) (B.singularValue m : ℝ)⁻¹) =o[atTop]
        (fun m : ℕ ↦ (m + 1 : ℝ) ^ (-1 / α))) := by
  have hq : Real.exp (Real.exp 1) - 1 < 30 := exp_exp_one_sub_one_lt_thirty
  let c : ℕ → ℝ≥0 := fun n ↦ ⟨(example1Seq κ 30 n)⁻¹,
    inv_nonneg.mpr (example1Seq_pos hκ hq n).le⟩
  have hc_pos (n : ℕ) : 0 < c n := NNReal.coe_pos.mp (inv_pos.mpr (example1Seq_pos hκ hq n))
  have hc_anti : Antitone c := fun m n hmn ↦
    inv_anti₀ (example1Seq_pos hκ hq m) ((example1Seq_strictMono' hκ hq).monotone hmn)
  have hc_01 : c 1 < c 0 :=
    inv_strictAnti₀ (example1Seq_pos hκ hq 0) (example1Seq_strictMono' hκ hq zero_lt_one)
  obtain ⟨B, hReB, hsec, hnonnorm⟩ := nonNormalDiag_properties hc_anti hc_pos hc_01
  let T := lp.diagonalCLM (p := 2) (lp.ofAntitone ℂ hc_anti)
  have hT_sv (n : ℕ) : (T.singularValue n : ℝ) = (example1Seq κ 30 n)⁻¹ := by
    change ((lp.diagonalCLM (p := 2) (lp.ofAntitone ℂ hc_anti)).singularValue n : ℝ) = _
    rw [lp.singularValue_diagonalCLM_ofAntitone hc_anti n]; rfl
  have hpow (p : ℝ) : (fun n : ℕ ↦ (c n : ℝ) ^ p) = fun n : ℕ ↦ (example1Seq κ 30 n) ^ (-p) :=
    funext fun n ↦ by
      change ((example1Seq κ 30 n)⁻¹) ^ p = _
      rw [Real.inv_rpow (example1Seq_pos hκ hq n).le, Real.rpow_neg (example1Seq_pos hκ hq n).le]
  have hT_star : MemSchattenStar α T := by
    rw [← hκα, memSchattenStar_iff]
    refine ⟨by positivity, fun ε hε ↦ ?_, fun hmem ↦ ?_⟩
    · rw [lp.memSchatten_diagonalCLM_ofAntitone_iff hc_anti, hpow]
      exact ⟨by positivity, summable_example1Seq_rpow_neg_add hκ hq hε⟩
    · rw [lp.memSchatten_diagonalCLM_ofAntitone_iff hc_anti, hpow] at hmem
      exact not_summable_example1Seq_rpow_neg hκ hq hmem.2
  have hB_star : MemSchattenStar α B :=
    (memSchattenStar_iff_realPart_of_isSectorialCLM hsec).mpr (by rwa [hReB])
  have hB_comp : IsCompactOperator B := hB_star.isCompactOperator
  have h1 : 1 / α = κ := by rw [← hκα, one_div_one_div]
  let ReB : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 := ℜ B
  have ho_re : (fun m : ℕ ↦
      logPowDeriv (1 / α) (ReB.singularValue m : ℝ)⁻¹) =o[atTop]
      (fun m : ℕ ↦ (m + 1 : ℝ) ^ (-1 / α)) := by
    have hfun : (fun m : ℕ ↦
        logPowDeriv (1 / α) (ReB.singularValue m : ℝ)⁻¹) =
        fun m : ℕ ↦ logPowDeriv κ (example1Seq κ 30 m) := funext fun m ↦ by
      rw [show ReB = (ℜ B : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2) from rfl, hReB,
        show lp.diagonalCLM (p := 2) (lp.ofAntitone ℂ hc_anti) = T from rfl, hT_sv, inv_inv, h1]
    rw [hfun, show (-1 : ℝ) / α = -κ by rw [← h1]; ring]
    exact example1Seq_logPowDeriv_isLittleO hκ hq
  exact ⟨B, hB_comp, hsec, hnonnorm, hB_star,
    sectorial_logPowDeriv_isLittleO_of_realPart hB_comp hsec hα ho_re⟩

/-- Joint non-vacuity witness for Theorem 3 (`\label{T3}`, `main.tex` lines 865–879 and 1033) on
non-normal subtle-asymptotic operators in both the `α = 3/2 > 1` regime
(`theorem3_abelLidskii_with_gaps`) and the `0 < α = 2/3 < 1` regime
(`theorem3_abelLidskii_with_gaps_of_lt_one`). -/
theorem theorem3_joint_witness :
    (∃ B : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2,
      IsCompactOperator B ∧ IsSectorialCLM B (Real.pi / 4) ∧
      B * B.adjoint ≠ B.adjoint * B ∧ MemSchattenStar (3 / 2) B ∧
      ((fun m : ℕ ↦ logPowDeriv (1 / (3 / 2 : ℝ)) (B.singularValue m : ℝ)⁻¹) =o[atTop]
        (fun m : ℕ ↦ (m + 1 : ℝ) ^ (-1 / (3 / 2 : ℝ)))) ∧
      ∃ ev : ℕ → ℂ, ∃ N : ℕ → ℕ, ∃ K : ℝ, 0 < K ∧
        IsEigenvalueEnum B ev ∧ SatisfiesS1 B (Real.pi / 4) (3 / 2) ev N ∧
        (∀ ν : ℕ, K * ‖ev (N (ν + 1) - 1)‖ ^ ((3 / 2 : ℝ) - 1) ≤
          ‖ev (N (ν + 1))‖⁻¹ - ‖ev (N (ν + 1) - 1)‖⁻¹) ∧
        (∀ ν q : ℕ, N ν < q → q < N (ν + 1) →
          ‖ev q‖⁻¹ - ‖ev (q - 1)‖⁻¹ ≤ K * ‖ev (q - 1)‖ ^ ((3 / 2 : ℝ) - 1))) ∧
    (∃ B : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2,
      IsCompactOperator B ∧ IsSectorialCLM B (Real.pi / 4) ∧
      B * B.adjoint ≠ B.adjoint * B ∧ MemSchattenStar (2 / 3) B ∧
      ((fun m : ℕ ↦ logPowDeriv (1 / (2 / 3 : ℝ)) (B.singularValue m : ℝ)⁻¹) =o[atTop]
        (fun m : ℕ ↦ (m + 1 : ℝ) ^ (-1 / (2 / 3 : ℝ)))) ∧
      ∃ ev : ℕ → ℂ, ∃ N : ℕ → ℕ, ∃ K : ℝ, 0 < K ∧
        IsEigenvalueEnum B ev ∧ SatisfiesS1 B (Real.pi / 4) (2 / 3) ev N ∧
        (∀ ν : ℕ, K * ‖ev (N (ν + 1) - 1)‖ ^ ((2 / 3 : ℝ) - 1) ≤
          ‖ev (N (ν + 1))‖⁻¹ - ‖ev (N (ν + 1) - 1)‖⁻¹) ∧
        (∀ ν q : ℕ, N ν < q → q < N (ν + 1) →
          ‖ev q‖⁻¹ - ‖ev (q - 1)‖⁻¹ ≤ K * ‖ev q‖ ^ ((2 / 3 : ℝ) - 1))) := by
  have hni₁ : ∀ k : ℕ, (3 / 2 : ℝ) ≠ (k : ℝ) := fun k heq ↦ by
    have h2 : (3 : ℝ) = ((2 * k : ℕ) : ℝ) := by push_cast; linarith
    have h2' : 3 = 2 * k := by exact_mod_cast h2
    omega
  have hni₂ : ∀ k : ℕ, (2 / 3 : ℝ) ≠ (k : ℝ) := fun k heq ↦ by
    have h3 : (2 : ℝ) = ((3 * k : ℕ) : ℝ) := by push_cast; linarith
    have h3' : 2 = 3 * k := by exact_mod_cast h3
    omega
  have hθ₁ : Real.pi / 4 < Real.pi / (2 * (3 / 2 : ℝ)) := by
    rw [show 2 * (3 / 2 : ℝ) = 3 by norm_num]
    exact div_lt_div_of_pos_left Real.pi_pos (by norm_num) (by norm_num)
  have hθ₂ : Real.pi / 4 < Real.pi / (2 * (2 / 3 : ℝ)) := by
    rw [show 2 * (2 / 3 : ℝ) = 4 / 3 by norm_num]
    exact div_lt_div_of_pos_left Real.pi_pos (by norm_num) (by norm_num)
  obtain ⟨B₁, hBc₁, hB₁, hnn₁, hBm₁, ho₁⟩ :=
    theorem3_witness_of_kappa (α := 3 / 2) (κ := 2 / 3) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨B₂, hBc₂, hB₂, hnn₂, hBm₂, ho₂⟩ :=
    theorem3_witness_of_kappa (α := 2 / 3) (κ := 3 / 2) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨⟨B₁, hBc₁, hB₁, hnn₁, hBm₁, ho₁,
      theorem3_abelLidskii_with_gaps hBc₁ hB₁ (by norm_num) hni₁ hθ₁ hBm₁ ho₁⟩,
    ⟨B₂, hBc₂, hB₂, hnn₂, hBm₂, ho₂,
      theorem3_abelLidskii_with_gaps_of_lt_one hBc₂ hB₂ (by norm_num) (by norm_num) hθ₂ hBm₂ ho₂⟩⟩

end TheoremsTwoThreeWitnesses

end

end Papers.arxiv_2303_11627
