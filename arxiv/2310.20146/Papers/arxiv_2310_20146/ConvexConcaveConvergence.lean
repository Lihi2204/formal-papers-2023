module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hui Ouyang, "A Note on the Convergence of
   the OGAProx", arXiv:2310.20146 (v1), https://arxiv.org/abs/2310.20146v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2310_20146.AdaptiveSchedule

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Real.Sqrt

/-!
# Section 3.1 Convergence of OGAProx in Convex–Concave and Convex–Strongly Concave Settings

Formalizes Section 3.1 of Hui Ouyang, "A Note on the Convergence of the OGAProx"
(`arXiv:2310.20146v1`): the telescoping saddle-gap inequalities of Proposition 3.3, the
$\mathcal{O}(1/k)$ ergodic convergence of OGAProx in the
convex–concave setting (`ν = 0`, Theorem 3.4), the
$\mathcal{O}(1/k^2)$ ergodic convergence and boundedness of iterates in the convex–strongly
concave setting (`ν > 0`, Theorem 3.5), and
counterexamples documenting three typographical discrepancies in Section 3.1, all proved in Lean
with standard Lean axioms.

## Main declarations

* `Papers.arxiv_2310_20146.proposition_finequalities_fxy_toReal`,
  `Papers.arxiv_2310_20146.proposition_finequalities_fxy_ereal`,
  `Papers.arxiv_2310_20146.proposition_finequalities_fhatxy`: Proposition 3.3(i)–(ii).
* `Papers.arxiv_2310_20146.theorem_convexconcave_bound`,
  `Papers.arxiv_2310_20146.theorem_convexconcave`: Theorem 3.4.
* `Papers.arxiv_2310_20146.IsOGAProxConvexStronglyConcaveParams`,
  `Papers.arxiv_2310_20146.isOGAProxConvexStronglyConcaveParams_def`,
  `Papers.arxiv_2310_20146.theorem_convexstronglyconcave_bounded`,
  `Papers.arxiv_2310_20146.theorem_convexstronglyconcave_bound`,
  `Papers.arxiv_2310_20146.theorem_convexstronglyconcave`: Theorem 3.5.
* `Papers.arxiv_2310_20146.errata_assumption_convex_y_not_saddle`,
  `Papers.arxiv_2310_20146.errata_fact_preliminaries_bc_sigma_ne_delta`,
  `Papers.arxiv_2310_20146.errata_fact_preliminaries_bc_printed_ineq_false`,
  `Papers.arxiv_2310_20146.errata_theorem_convexstronglyconcave_minus_sign`: explicit
  counterexamples for Section 3.1 statement discrepancies.

## Source correspondence

Read against `fconvergence.tex`:

* Section 3.1, Proposition 3.3 (`\label{prop:finequalities}`, lines 821–959):
  `proposition_finequalities_fxy_toReal`, `proposition_finequalities_fxy_ereal`,
  `proposition_finequalities_fhatxy`.
* Section 3.1, Theorem 3.4 (`\label{theorem:convexconcave}`, lines 969–1031):
  `theorem_convexconcave_bound`, `theorem_convexconcave`.
* Section 3.1, Theorem 3.5 (`\label{theorem:convexstronglyconcave}`, lines 1042–1181):
  `IsOGAProxConvexStronglyConcaveParams`, `theorem_convexstronglyconcave_bounded`,
  `theorem_convexstronglyconcave_bound`, `theorem_convexstronglyconcave`.

## Formalization notes

* In Assumption 1(iii) (line 652), `arXiv:2310.20146v1` writes that `Φ(x, ·)` is "convex" rather
  than concave; `errata_assumption_convex_y_not_saddle` shows that `Φ(x, y) = (1/2) y^2`,
  `g(y) = 0` on `ℝ × ℝ` is convex in `y` and admits no global saddle point.
* In Fact 3.2(vi) (`\label{fact:preliminaries:bc}`, line 814), the paper prints `\sigma` instead of
  the margin constant `\delta` (line 757); `errata_fact_preliminaries_bc_sigma_ne_delta`
  exhibits admissible parameters where `ogaProxSigma ≠ ogaProxDelta`, and
  `errata_fact_preliminaries_bc_printed_ineq_false` exhibits a concrete bilinear instance where
  all standing hypotheses hold, `c_0 = 37/64`, and the printed RHS with `σ_0` equals `147/64`.
* In Theorem 3.5(ii) (`\label{theorem:convexstronglyconcave:convergence}`, lines 1067–1069 and
  1170–1172), the paper prints `-(6 / (ν σ_0 k^2)) ((1 / τ_0) ‖x̂_k - x^0‖^2 - (1 / σ_0)
  ‖y^* - y^0‖^2)` with a minus sign before `(1 / σ_0) ‖y^* - y^0‖^2` instead of `+` (line 1163);
  `errata_theorem_convexstronglyconcave_minus_sign` exhibits a concrete instance where the printed
  lower bound equals `6` while `f(x̂_1, ŷ_1) - f(x^*, y^*) = -1/8 < 6`.
-/

@[expose] public section

noncomputable section

open Filter Set Topology
open scoped ENNReal NNReal InnerProductSpace BigOperators

namespace Papers.arxiv_2310_20146

/-! ### 1. Proposition 3.3: Telescoping saddle-gap inequalities -/

private lemma one_div_sigma_sub_nonneg {ν L_yx L_yy cAlpha τ0 σ0 : ℝ}
    (hp : IsOGAProxScheduleParams ν L_yx L_yy cAlpha τ0 σ0) (k : ℕ) :
    0 ≤ 1 / ogaProxSigma ν τ0 σ0 k -
      ogaProxTheta ν τ0 σ0 k * (L_yx * ogaProxAlpha ν cAlpha τ0 σ0 k + L_yy) := by
  have hsch := ogaProx_schedule_pos_and_inv hp.1 hp.2.2.2.2.1 hp.2.2.2.2.2.1
  have hδ := (ogaProx_alpha_delta_pos hp).2
  have hσk := hsch.2.2.1 k
  have hθk := (hsch.1 k).1
  have hsig := (ogaProx_preliminaries_sigma hp k).2.2.2
  have h1 : ogaProxTheta ν τ0 σ0 k * (L_yx * ogaProxAlpha ν cAlpha τ0 σ0 k + L_yy) ≤
      (1 - ogaProxDelta L_yx L_yy cAlpha τ0 σ0) / ogaProxSigma ν τ0 σ0 k := by
    have hLyy : 0 ≤ L_yy := hp.2.2.2.1
    nlinarith
  have h2 : (1 - ogaProxDelta L_yx L_yy cAlpha τ0 σ0) / ogaProxSigma ν τ0 σ0 k ≤
      1 / ogaProxSigma ν τ0 σ0 k :=
    div_le_div_of_nonneg_right (by linarith) hσk.le
  linarith

/-- **Proposition 3.3(i)** (`\label{prop:finequalities:fxy}`, `.toReal` form): telescoping
weighted saddle-gap upper bound on `domPhiProj Φ × {y | g y ≠ ⊤}` for every `k : ℕ`. -/
theorem proposition_finequalities_fxy_toReal {H₁ H₂ : Type*} [NormedAddCommGroup H₁]
    [InnerProductSpace ℝ H₁] [CompleteSpace H₁] [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]
    [CompleteSpace H₂] {Φ : H₁ → H₂ → EReal} {g : H₂ → EReal} {ν L_yx L_yy cAlpha τ0 σ0 : ℝ}
    (hc : IsOGAProxCoupling Φ g ν L_yx L_yy)
    (hp : IsOGAProxScheduleParams ν L_yx L_yy cAlpha τ0 σ0)
    {x0 : H₁} {y0 : H₂} (hx0 : x0 ∈ domPhiProj Φ) (hy0 : g y0 ≠ ⊤)
    {x : H₁} (hx : x ∈ domPhiProj Φ) {y : H₂} (hy : g y ≠ ⊤) (k : ℕ) :
    ∑ i ∈ Finset.range k,
        ogaProxWeight (ogaProxTheta ν τ0 σ0) i *
          ((saddleObj Φ g
              (ogaProxX Φ g (ogaProxSigma ν τ0 σ0) (ogaProxTau ν τ0 σ0)
                (ogaProxTheta ν τ0 σ0) x0 y0 (i + 1)) y).toReal -
            (saddleObj Φ g x
              (ogaProxY Φ g (ogaProxSigma ν τ0 σ0) (ogaProxTau ν τ0 σ0)
                (ogaProxTheta ν τ0 σ0) x0 y0 (i + 1))).toReal) ≤
      (ogaProxWeight (ogaProxTheta ν τ0 σ0) 0 / (2 * ogaProxTau ν τ0 σ0 0)) * ‖x - x0‖ ^ 2 +
        (ogaProxWeight (ogaProxTheta ν τ0 σ0) 0 / (2 * ogaProxSigma ν τ0 σ0 0)) *
          ‖y - y0‖ ^ 2 := by
  have hsch := ogaProx_schedule_pos_and_inv hp.1 hp.2.2.2.2.1 hp.2.2.2.2.2.1
  have hsum := ogaProx_sum_t_sub_toReal_le hc hp hx0 hy0 hx hy k
  have htk_nn : 0 ≤ ogaProxWeight (ogaProxTheta ν τ0 σ0) k :=
    (ogaProxWeight_pos (fun j ↦ (hsch.1 j).1) k).le
  have hτk_pos : 0 < ogaProxTau ν τ0 σ0 k := hsch.2.1 k
  have hcoeff1 : 0 ≤ ogaProxWeight (ogaProxTheta ν τ0 σ0) k / (2 * ogaProxTau ν τ0 σ0 k) :=
    div_nonneg htk_nn (by positivity)
  have hterm1 : 0 ≤ (ogaProxWeight (ogaProxTheta ν τ0 σ0) k / (2 * ogaProxTau ν τ0 σ0 k)) *
      ‖x - ogaProxX Φ g (ogaProxSigma ν τ0 σ0) (ogaProxTau ν τ0 σ0)
        (ogaProxTheta ν τ0 σ0) x0 y0 k‖ ^ 2 :=
    mul_nonneg hcoeff1 (sq_nonneg _)
  have hcoeff2 : 0 ≤ (ogaProxWeight (ogaProxTheta ν τ0 σ0) k / 2) *
      (1 / ogaProxSigma ν τ0 σ0 k -
        ogaProxTheta ν τ0 σ0 k * (L_yx * ogaProxAlpha ν cAlpha τ0 σ0 k + L_yy)) :=
    mul_nonneg (div_nonneg htk_nn zero_le_two) (one_div_sigma_sub_nonneg hp k)
  have hterm2 : 0 ≤ (ogaProxWeight (ogaProxTheta ν τ0 σ0) k / 2) *
      (1 / ogaProxSigma ν τ0 σ0 k -
        ogaProxTheta ν τ0 σ0 k * (L_yx * ogaProxAlpha ν cAlpha τ0 σ0 k + L_yy)) *
      ‖y - ogaProxY Φ g (ogaProxSigma ν τ0 σ0) (ogaProxTau ν τ0 σ0)
        (ogaProxTheta ν τ0 σ0) x0 y0 k‖ ^ 2 :=
    mul_nonneg hcoeff2 (sq_nonneg _)
  linarith

/-- **Proposition 3.3(i)** (`\label{prop:finequalities:fxy}`, `EReal` form) for ALL
`(x, y) ∈ H₁ × H₂` and every `k : ℕ`. -/
theorem proposition_finequalities_fxy_ereal {H₁ H₂ : Type*} [NormedAddCommGroup H₁]
    [InnerProductSpace ℝ H₁] [CompleteSpace H₁] [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]
    [CompleteSpace H₂] {Φ : H₁ → H₂ → EReal} {g : H₂ → EReal} {ν L_yx L_yy cAlpha τ0 σ0 : ℝ}
    (hc : IsOGAProxCoupling Φ g ν L_yx L_yy)
    (hp : IsOGAProxScheduleParams ν L_yx L_yy cAlpha τ0 σ0)
    {x0 : H₁} {y0 : H₂} (hx0 : x0 ∈ domPhiProj Φ) (hy0 : g y0 ≠ ⊤)
    (x : H₁) (y : H₂) (k : ℕ) :
    (∑ i ∈ Finset.range k,
        (ogaProxWeight (ogaProxTheta ν τ0 σ0) i : EReal) *
          (saddleObj Φ g
              (ogaProxX Φ g (ogaProxSigma ν τ0 σ0) (ogaProxTau ν τ0 σ0)
                (ogaProxTheta ν τ0 σ0) x0 y0 (i + 1)) y -
            saddleObj Φ g x
              (ogaProxY Φ g (ogaProxSigma ν τ0 σ0) (ogaProxTau ν τ0 σ0)
                (ogaProxTheta ν τ0 σ0) x0 y0 (i + 1)))) ≤
      (((ogaProxWeight (ogaProxTheta ν τ0 σ0) 0 / (2 * ogaProxTau ν τ0 σ0 0)) * ‖x - x0‖ ^ 2 +
        (ogaProxWeight (ogaProxTheta ν τ0 σ0) 0 / (2 * ogaProxSigma ν τ0 σ0 0)) *
          ‖y - y0‖ ^ 2 : ℝ) : EReal) := by
  rcases eq_or_ne k 0 with rfl | hk0
  · simp only [Finset.range_zero, Finset.sum_empty, ← EReal.coe_zero, EReal.coe_le_coe_iff,
      ogaProxTau_zero, ogaProxSigma_zero]
    have hsch := ogaProx_schedule_pos_and_inv hp.1 hp.2.2.2.2.1 hp.2.2.2.2.2.1
    have ht0 : 0 ≤ ogaProxWeight (ogaProxTheta ν τ0 σ0) 0 :=
      (ogaProxWeight_pos (fun j ↦ (hsch.1 j).1) 0).le
    have hτ0 := hp.2.2.2.2.1
    have hσ0 := hp.2.2.2.2.2.1
    exact add_nonneg (mul_nonneg (div_nonneg ht0 (by positivity)) (sq_nonneg _))
      (mul_nonneg (div_nonneg ht0 (by positivity)) (sq_nonneg _))
  · have hsch := ogaProx_schedule_pos_and_inv hp.1 hp.2.2.2.2.1 hp.2.2.2.2.2.1
    have hxy : ∀ j, ogaProxX Φ g (ogaProxSigma ν τ0 σ0) (ogaProxTau ν τ0 σ0)
        (ogaProxTheta ν τ0 σ0) x0 y0 (j + 1) ∈ domPhiProj Φ ∧
        g (ogaProxY Φ g (ogaProxSigma ν τ0 σ0) (ogaProxTau ν τ0 σ0)
          (ogaProxTheta ν τ0 σ0) x0 y0 (j + 1)) ≠ ⊤ := fun j ↦
      ogaProx_mem_domains hc (ogaProxTheta ν τ0 σ0) hsch.2.2.1 hsch.2.1 hx0 hy0 (j + 1)
    by_cases hx : x ∈ domPhiProj Φ
    · by_cases hy : g y ≠ ⊤
      · have hreal := proposition_finequalities_fxy_toReal hc hp hx0 hy0 hx hy k
        have hsum_eq : ∀ n : ℕ, (∑ i ∈ Finset.range n,
            (ogaProxWeight (ogaProxTheta ν τ0 σ0) i : EReal) *
              (saddleObj Φ g (ogaProxX Φ g (ogaProxSigma ν τ0 σ0) (ogaProxTau ν τ0 σ0)
                  (ogaProxTheta ν τ0 σ0) x0 y0 (i + 1)) y -
                saddleObj Φ g x (ogaProxY Φ g (ogaProxSigma ν τ0 σ0) (ogaProxTau ν τ0 σ0)
                  (ogaProxTheta ν τ0 σ0) x0 y0 (i + 1)))) =
            ((∑ i ∈ Finset.range n, ogaProxWeight (ogaProxTheta ν τ0 σ0) i *
              ((saddleObj Φ g (ogaProxX Φ g (ogaProxSigma ν τ0 σ0) (ogaProxTau ν τ0 σ0)
                  (ogaProxTheta ν τ0 σ0) x0 y0 (i + 1)) y).toReal -
                (saddleObj Φ g x (ogaProxY Φ g (ogaProxSigma ν τ0 σ0) (ogaProxTau ν τ0 σ0)
                  (ogaProxTheta ν τ0 σ0) x0 y0 (i + 1))).toReal) : ℝ) : EReal) := by
          intro n
          induction n with
          | zero => simp
          | succ m ih =>
            rw [Finset.sum_range_succ, Finset.sum_range_succ, ih]
            have hs1 := EReal.coe_toReal (hc.saddleObj_ne_top (hxy m).1 hy)
              (hc.saddleObj_ne_bot (hxy m).1 hy)
            have hs2 := EReal.coe_toReal (hc.saddleObj_ne_top hx (hxy m).2)
              (hc.saddleObj_ne_bot hx (hxy m).2)
            conv_lhs => rw [← hs1, ← hs2, ← EReal.coe_sub, ← EReal.coe_mul, ← EReal.coe_add]
        rw [hsum_eq k, EReal.coe_le_coe_iff]
        exact hreal
      · push Not at hy
        have hbot_term : ∀ i,
            (ogaProxWeight (ogaProxTheta ν τ0 σ0) i : EReal) *
              (saddleObj Φ g (ogaProxX Φ g (ogaProxSigma ν τ0 σ0) (ogaProxTau ν τ0 σ0)
                  (ogaProxTheta ν τ0 σ0) x0 y0 (i + 1)) y -
                saddleObj Φ g x (ogaProxY Φ g (ogaProxSigma ν τ0 σ0) (ogaProxTau ν τ0 σ0)
                  (ogaProxTheta ν τ0 σ0) x0 y0 (i + 1))) = ⊥ := fun i ↦ by
          have h1 : saddleObj Φ g (ogaProxX Φ g (ogaProxSigma ν τ0 σ0) (ogaProxTau ν τ0 σ0)
              (ogaProxTheta ν τ0 σ0) x0 y0 (i + 1)) y = ⊥ := by
            rw [saddleObj_def, hy,
              ← EReal.coe_toReal (hc.phi_y_ne_top (hxy i).1 y) (hc.phi_ne_bot _ y)]
            rfl
          have h2 : saddleObj Φ g x (ogaProxY Φ g (ogaProxSigma ν τ0 σ0) (ogaProxTau ν τ0 σ0)
              (ogaProxTheta ν τ0 σ0) x0 y0 (i + 1)) ≠ ⊤ := by
            rw [saddleObj_def,
              ← EReal.coe_toReal (hxy i).2 (hc.g_proper.ne_bot _)]
            induction hφ : Φ x (ogaProxY Φ g (ogaProxSigma ν τ0 σ0) (ogaProxTau ν τ0 σ0)
                (ogaProxTheta ν τ0 σ0) x0 y0 (i + 1)) with
            | bot => exact absurd hφ (hc.phi_ne_bot _ _)
            | top => exact absurd hφ (hc.phi_y_ne_top hx _)
            | coe r => rw [← EReal.coe_sub]; exact EReal.coe_ne_top _
          have hti : 0 < ogaProxWeight (ogaProxTheta ν τ0 σ0) i :=
            ogaProxWeight_pos (fun j ↦ (hsch.1 j).1) i
          rw [h1]
          induction hs2 : saddleObj Φ g x (ogaProxY Φ g (ogaProxSigma ν τ0 σ0)
              (ogaProxTau ν τ0 σ0) (ogaProxTheta ν τ0 σ0) x0 y0 (i + 1)) with
          | bot => simp [EReal.coe_mul_bot_of_pos hti]
          | top => exact absurd hs2 h2
          | coe r => simp [EReal.coe_mul_bot_of_pos hti]
        have hsum_bot : (∑ i ∈ Finset.range k,
            (ogaProxWeight (ogaProxTheta ν τ0 σ0) i : EReal) *
              (saddleObj Φ g (ogaProxX Φ g (ogaProxSigma ν τ0 σ0) (ogaProxTau ν τ0 σ0)
                  (ogaProxTheta ν τ0 σ0) x0 y0 (i + 1)) y -
                saddleObj Φ g x (ogaProxY Φ g (ogaProxSigma ν τ0 σ0) (ogaProxTau ν τ0 σ0)
                  (ogaProxTheta ν τ0 σ0) x0 y0 (i + 1)))) = ⊥ := by
          obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk0
          induction m with
          | zero => rw [Finset.sum_range_one, hbot_term 0]
          | succ n ih =>
            rw [Finset.sum_range_succ, ih (Nat.succ_ne_zero n), hbot_term (n + 1)]
            exact EReal.bot_add _
        rw [hsum_bot]
        exact bot_le
    · have hbot_term : ∀ i,
          (ogaProxWeight (ogaProxTheta ν τ0 σ0) i : EReal) *
            (saddleObj Φ g (ogaProxX Φ g (ogaProxSigma ν τ0 σ0) (ogaProxTau ν τ0 σ0)
                (ogaProxTheta ν τ0 σ0) x0 y0 (i + 1)) y -
              saddleObj Φ g x (ogaProxY Φ g (ogaProxSigma ν τ0 σ0) (ogaProxTau ν τ0 σ0)
                (ogaProxTheta ν τ0 σ0) x0 y0 (i + 1))) = ⊥ := fun i ↦ by
        have h2 : saddleObj Φ g x (ogaProxY Φ g (ogaProxSigma ν τ0 σ0) (ogaProxTau ν τ0 σ0)
            (ogaProxTheta ν τ0 σ0) x0 y0 (i + 1)) = ⊤ := by
          rw [saddleObj_def, IsOGAProxCoupling.phi_eq_top_of_not_mem x hx,
            ← EReal.coe_toReal (hxy i).2 (hc.g_proper.ne_bot _), EReal.top_sub_coe]
        have h1 : saddleObj Φ g (ogaProxX Φ g (ogaProxSigma ν τ0 σ0) (ogaProxTau ν τ0 σ0)
            (ogaProxTheta ν τ0 σ0) x0 y0 (i + 1)) y ≠ ⊤ := by
          rw [saddleObj_def,
            ← EReal.coe_toReal (hc.phi_y_ne_top (hxy i).1 y) (hc.phi_ne_bot _ y)]
          induction hgy : g y with
          | bot => exact absurd hgy (hc.g_proper.ne_bot y)
          | top => simp
          | coe r => rw [← EReal.coe_sub]; exact EReal.coe_ne_top _
        have hti : 0 < ogaProxWeight (ogaProxTheta ν τ0 σ0) i :=
          ogaProxWeight_pos (fun j ↦ (hsch.1 j).1) i
        rw [h2, sub_eq_add_neg, EReal.neg_top]
        induction hs1 : saddleObj Φ g (ogaProxX Φ g (ogaProxSigma ν τ0 σ0)
            (ogaProxTau ν τ0 σ0) (ogaProxTheta ν τ0 σ0) x0 y0 (i + 1)) y with
        | bot => simp [EReal.coe_mul_bot_of_pos hti]
        | top => exact absurd hs1 h1
        | coe r => simp [EReal.coe_mul_bot_of_pos hti]
      have hsum_bot : (∑ i ∈ Finset.range k,
          (ogaProxWeight (ogaProxTheta ν τ0 σ0) i : EReal) *
            (saddleObj Φ g (ogaProxX Φ g (ogaProxSigma ν τ0 σ0) (ogaProxTau ν τ0 σ0)
                (ogaProxTheta ν τ0 σ0) x0 y0 (i + 1)) y -
              saddleObj Φ g x (ogaProxY Φ g (ogaProxSigma ν τ0 σ0) (ogaProxTau ν τ0 σ0)
                (ogaProxTheta ν τ0 σ0) x0 y0 (i + 1)))) = ⊥ := by
        obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk0
        induction m with
        | zero => rw [Finset.sum_range_one, hbot_term 0]
        | succ n ih =>
          rw [Finset.sum_range_succ, ih (Nat.succ_ne_zero n), hbot_term (n + 1)]
          exact EReal.bot_add _
      rw [hsum_bot]
      exact bot_le

/-- **Proposition 3.3(ii)**: two-sided weighted ergodic
saddle-point gap inequality for every `0 < k`. -/
theorem proposition_finequalities_fhatxy {H₁ H₂ : Type*} [NormedAddCommGroup H₁]
    [InnerProductSpace ℝ H₁] [CompleteSpace H₁] [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]
    [CompleteSpace H₂] {Φ : H₁ → H₂ → EReal} {g : H₂ → EReal} {ν L_yx L_yy cAlpha τ0 σ0 : ℝ}
    (hc : IsOGAProxCoupling Φ g ν L_yx L_yy)
    (hp : IsOGAProxScheduleParams ν L_yx L_yy cAlpha τ0 σ0)
    {xStar : H₁} {yStar : H₂}
    (hsad : IsSaddlePointOn Set.univ Set.univ (saddleObj Φ g) xStar yStar)
    {x0 : H₁} {y0 : H₂} (hx0 : x0 ∈ domPhiProj Φ) (hy0 : g y0 ≠ ⊤)
    {k : ℕ} (hk : 0 < k) :
    let xHat := ergodicAvg (ogaProxWeight (ogaProxTheta ν τ0 σ0))
      (ogaProxX Φ g (ogaProxSigma ν τ0 σ0) (ogaProxTau ν τ0 σ0)
        (ogaProxTheta ν τ0 σ0) x0 y0) k;
    let yHat := ergodicAvg (ogaProxWeight (ogaProxTheta ν τ0 σ0))
      (ogaProxY Φ g (ogaProxSigma ν τ0 σ0) (ogaProxTau ν τ0 σ0)
        (ogaProxTheta ν τ0 σ0) x0 y0) k;
    -((ogaProxWeight (ogaProxTheta ν τ0 σ0) 0 / (2 * ogaProxTau ν τ0 σ0 0)) * ‖xHat - x0‖ ^ 2 +
        (ogaProxWeight (ogaProxTheta ν τ0 σ0) 0 / (2 * ogaProxSigma ν τ0 σ0 0)) *
          ‖yStar - y0‖ ^ 2) ≤
      (∑ i ∈ Finset.range k, ogaProxWeight (ogaProxTheta ν τ0 σ0) i) *
        ((saddleObj Φ g xHat yHat).toReal - (saddleObj Φ g xStar yStar).toReal) ∧
    (∑ i ∈ Finset.range k, ogaProxWeight (ogaProxTheta ν τ0 σ0) i) *
        ((saddleObj Φ g xHat yHat).toReal - (saddleObj Φ g xStar yStar).toReal) ≤
      (ogaProxWeight (ogaProxTheta ν τ0 σ0) 0 / (2 * ogaProxTau ν τ0 σ0 0)) * ‖xStar - x0‖ ^ 2 +
        (ogaProxWeight (ogaProxTheta ν τ0 σ0) 0 / (2 * ogaProxSigma ν τ0 σ0 0)) *
          ‖yHat - y0‖ ^ 2 := by
  have hsch := ogaProx_schedule_pos_and_inv hp.1 hp.2.2.2.2.1 hp.2.2.2.2.2.1
  set θ := ogaProxTheta ν τ0 σ0
  set τ := ogaProxTau ν τ0 σ0
  set σ := ogaProxSigma ν τ0 σ0
  set t := ogaProxWeight θ
  have ht_nn : ∀ i, 0 ≤ t i := fun i ↦ (ogaProxWeight_pos (fun j ↦ (hsch.1 j).1) i).le
  have ht0 : 0 < t 0 := ogaProxWeight_pos (fun j ↦ (hsch.1 j).1) 0
  have hSpos := sum_weights_pos ht_nn ht0 hk
  obtain ⟨hxStar, hyStar, -, -⟩ := hc.saddlePoint_mem_domains hsad
  obtain ⟨hxHat, hyHat⟩ :=
    ogaProx_ergodicAvg_mem_domains hc θ hsch.2.2.1 hsch.2.1 hx0 hy0 ht_nn ht0 hk
  obtain ⟨hub_raw, hlb_raw⟩ := ogaProx_ergodic_sub_saddle_bounds hc hsad θ hsch.2.2.1 hsch.2.1
    hx0 hy0 ht_nn ht0 hk
  have hub_mul : (∑ i ∈ Finset.range k, t i) *
      ((saddleObj Φ g (ergodicAvg t (ogaProxX Φ g σ τ θ x0 y0) k)
          (ergodicAvg t (ogaProxY Φ g σ τ θ x0 y0) k)).toReal -
        (saddleObj Φ g xStar yStar).toReal) ≤
      ∑ j ∈ Finset.range k,
        t j * ((saddleObj Φ g (ogaProxX Φ g σ τ θ x0 y0 (j + 1))
            (ergodicAvg t (ogaProxY Φ g σ τ θ x0 y0) k)).toReal -
          (saddleObj Φ g xStar (ogaProxY Φ g σ τ θ x0 y0 (j + 1))).toReal) := by
    have h := mul_le_mul_of_nonneg_left hub_raw hSpos.le
    rwa [← mul_assoc, mul_inv_cancel₀ hSpos.ne', one_mul] at h
  have hlb_mul : (∑ i ∈ Finset.range k, t i) *
      ((saddleObj Φ g xStar yStar).toReal -
        (saddleObj Φ g (ergodicAvg t (ogaProxX Φ g σ τ θ x0 y0) k)
          (ergodicAvg t (ogaProxY Φ g σ τ θ x0 y0) k)).toReal) ≤
      ∑ j ∈ Finset.range k,
        t j * ((saddleObj Φ g (ogaProxX Φ g σ τ θ x0 y0 (j + 1)) yStar).toReal -
          (saddleObj Φ g (ergodicAvg t (ogaProxX Φ g σ τ θ x0 y0) k)
            (ogaProxY Φ g σ τ θ x0 y0 (j + 1))).toReal) := by
    have h := mul_le_mul_of_nonneg_left hlb_raw hSpos.le
    rwa [← mul_assoc, mul_inv_cancel₀ hSpos.ne', one_mul] at h
  have hprop1 := proposition_finequalities_fxy_toReal hc hp hx0 hy0 hxStar hyHat k
  have hprop2 := proposition_finequalities_fxy_toReal hc hp hx0 hy0 hxHat hyStar k
  dsimp only
  refine ⟨?_, hub_mul.trans hprop1⟩
  have hneg : -((∑ i ∈ Finset.range k, t i) *
      ((saddleObj Φ g (ergodicAvg t (ogaProxX Φ g σ τ θ x0 y0) k)
          (ergodicAvg t (ogaProxY Φ g σ τ θ x0 y0) k)).toReal -
        (saddleObj Φ g xStar yStar).toReal)) ≤
      (t 0 / (2 * τ 0)) * ‖ergodicAvg t (ogaProxX Φ g σ τ θ x0 y0) k - x0‖ ^ 2 +
        (t 0 / (2 * σ 0)) * ‖yStar - y0‖ ^ 2 := by
    have heq : -((∑ i ∈ Finset.range k, t i) *
        ((saddleObj Φ g (ergodicAvg t (ogaProxX Φ g σ τ θ x0 y0) k)
            (ergodicAvg t (ogaProxY Φ g σ τ θ x0 y0) k)).toReal -
          (saddleObj Φ g xStar yStar).toReal)) =
        (∑ i ∈ Finset.range k, t i) *
          ((saddleObj Φ g xStar yStar).toReal -
            (saddleObj Φ g (ergodicAvg t (ogaProxX Φ g σ τ θ x0 y0) k)
              (ergodicAvg t (ogaProxY Φ g σ τ θ x0 y0) k)).toReal) := by ring
    rw [heq]
    exact hlb_mul.trans hprop2
  linarith

/-! ### 2. Shared helpers for boundedness, `=O`, and saddle-value convergence -/

private lemma isBounded_range_iter_and_ergodic {H₁ H₂ : Type*} [NormedAddCommGroup H₁]
    [NormedSpace ℝ H₁] [NormedAddCommGroup H₂] [NormedSpace ℝ H₂]
    {xSeq : ℕ → H₁} {ySeq : ℕ → H₂} {t : ℕ → ℝ} (ht : ∀ i, 0 ≤ t i) (ht0 : 0 < t 0)
    (xStar : H₁) (yStar : H₂) {Rx Ry : ℝ}
    (hx : ∀ k, ‖xStar - xSeq k‖ ≤ Rx) (hy : ∀ k, ‖yStar - ySeq k‖ ≤ Ry) :
    Bornology.IsBounded (Set.range (fun k ↦ (xSeq k, ySeq k))) ∧
    Bornology.IsBounded (Set.range (fun k ↦ (ergodicAvg t xSeq (k + 1),
      ergodicAvg t ySeq (k + 1)))) := by
  have hbx : Bornology.IsBounded (Set.range xSeq) := by
    rw [isBounded_iff_forall_norm_le]
    refine ⟨‖xStar‖ + Rx, ?_⟩
    rintro _ ⟨k, rfl⟩
    have htri : ‖xSeq k‖ ≤ ‖xStar‖ + ‖xStar - xSeq k‖ := by
      calc ‖xSeq k‖ = ‖xStar - (xStar - xSeq k)‖ := by congr 1; abel
        _ ≤ ‖xStar‖ + ‖xStar - xSeq k‖ := norm_sub_le _ _
    linarith [hx k]
  have hby : Bornology.IsBounded (Set.range ySeq) := by
    rw [isBounded_iff_forall_norm_le]
    refine ⟨‖yStar‖ + Ry, ?_⟩
    rintro _ ⟨k, rfl⟩
    have htri : ‖ySeq k‖ ≤ ‖yStar‖ + ‖yStar - ySeq k‖ := by
      calc ‖ySeq k‖ = ‖yStar - (yStar - ySeq k)‖ := by congr 1; abel
        _ ≤ ‖yStar‖ + ‖yStar - ySeq k‖ := norm_sub_le _ _
    linarith [hy k]
  have hb_iter : Bornology.IsBounded (Set.range (fun k ↦ (xSeq k, ySeq k))) :=
    (hbx.prod hby).subset (by rintro _ ⟨k, rfl⟩; exact ⟨⟨k, rfl⟩, ⟨k, rfl⟩⟩)
  have hbx_hat := isBounded_range_ergodicAvg ht ht0 hbx
  have hby_hat := isBounded_range_ergodicAvg ht ht0 hby
  have hb_hat : Bornology.IsBounded (Set.range (fun k ↦ (ergodicAvg t xSeq (k + 1),
      ergodicAvg t ySeq (k + 1)))) :=
    (hbx_hat.prod hby_hat).subset (by rintro _ ⟨k, rfl⟩; exact ⟨⟨k, rfl⟩, ⟨k, rfl⟩⟩)
  exact ⟨hb_iter, hb_hat⟩

private lemma saddle_ergodic_gap_nonneg {H₁ H₂ : Type*} [NormedAddCommGroup H₁]
    [InnerProductSpace ℝ H₁] [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]
    [CompleteSpace H₂] {Φ : H₁ → H₂ → EReal} {g : H₂ → EReal} {ν L_yx L_yy : ℝ}
    (hc : IsOGAProxCoupling Φ g ν L_yx L_yy)
    {xStar : H₁} {yStar : H₂}
    (hsad : IsSaddlePointOn Set.univ Set.univ (saddleObj Φ g) xStar yStar)
    {xHat : H₁} (hxHat : xHat ∈ domPhiProj Φ) {yHat : H₂} (hyHat : g yHat ≠ ⊤) :
    0 ≤ (saddleObj Φ g xHat yStar).toReal - (saddleObj Φ g xStar yHat).toReal := by
  obtain ⟨hxStar, hyStar, hbotStar, htopStar⟩ := hc.saddlePoint_mem_domains hsad
  have hsad' := isSaddlePointOn_univ_iff_forall_le.1 hsad
  have h1 : (saddleObj Φ g xStar yHat).toReal ≤ (saddleObj Φ g xStar yStar).toReal := by
    rw [← EReal.coe_le_coe_iff,
      EReal.coe_toReal (hc.saddleObj_ne_top hxStar hyHat) (hc.saddleObj_ne_bot hxStar hyHat),
      EReal.coe_toReal htopStar hbotStar]
    exact (hsad' xStar yHat).1
  have h2 : (saddleObj Φ g xStar yStar).toReal ≤ (saddleObj Φ g xHat yStar).toReal := by
    rw [← EReal.coe_le_coe_iff, EReal.coe_toReal htopStar hbotStar,
      EReal.coe_toReal (hc.saddleObj_ne_top hxHat hyStar) (hc.saddleObj_ne_bot hxHat hyStar)]
    exact (hsad' xHat yStar).2
  linarith

private lemma isBigO_and_tendsto_of_two_sided {H₁ H₂ : Type*} [NormedAddCommGroup H₁]
    [InnerProductSpace ℝ H₁] [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]
    [CompleteSpace H₂] {Φ : H₁ → H₂ → EReal} {g : H₂ → EReal} {ν L_yx L_yy : ℝ}
    (hc : IsOGAProxCoupling Φ g ν L_yx L_yy)
    {xStar : H₁} {yStar : H₂}
    (hsad : IsSaddlePointOn Set.univ Set.univ (saddleObj Φ g) xStar yStar)
    {xHatSeq : ℕ → H₁} {yHatSeq : ℕ → H₂}
    (hmem : ∀ k : ℕ, xHatSeq (k + 1) ∈ domPhiProj Φ ∧ g (yHatSeq (k + 1)) ≠ ⊤)
    (hbdd : Bornology.IsBounded (Set.range (fun k : ℕ ↦ (xHatSeq (k + 1), yHatSeq (k + 1)))))
    {x0 : H₁} {y0 : H₂} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    {r : ℕ → ℝ} (hr_nn : ∀ k : ℕ, 0 ≤ r (k + 1))
    (hr_lim : Tendsto (fun k : ℕ ↦ r (k + 1)) atTop (𝓝 0))
    (hbound : ∀ k : ℕ,
      -r (k + 1) * (a * ‖xHatSeq (k + 1) - x0‖ ^ 2 + b * ‖yStar - y0‖ ^ 2) ≤
        (saddleObj Φ g (xHatSeq (k + 1)) (yHatSeq (k + 1))).toReal -
          (saddleObj Φ g xStar yStar).toReal ∧
      (saddleObj Φ g (xHatSeq (k + 1)) (yHatSeq (k + 1))).toReal -
          (saddleObj Φ g xStar yStar).toReal ≤
        r (k + 1) * (a * ‖xStar - x0‖ ^ 2 + b * ‖yHatSeq (k + 1) - y0‖ ^ 2)) :
    (fun k : ℕ ↦ (saddleObj Φ g (xHatSeq (k + 1)) (yHatSeq (k + 1))).toReal -
      (saddleObj Φ g xStar yStar).toReal) =O[atTop] (fun k : ℕ ↦ r (k + 1)) ∧
    Tendsto (fun k : ℕ ↦ (saddleObj Φ g (xHatSeq (k + 1)) (yHatSeq (k + 1))).toReal)
      atTop (𝓝 (saddleObj Φ g xStar yStar).toReal) ∧
    Tendsto (fun k : ℕ ↦ saddleObj Φ g (xHatSeq (k + 1)) (yHatSeq (k + 1)))
      atTop (𝓝 (saddleObj Φ g xStar yStar)) := by
  rw [isBounded_iff_forall_norm_le] at hbdd
  obtain ⟨B, hB⟩ := hbdd
  set C : ℝ := max (a * (B + ‖x0‖) ^ 2 + b * ‖yStar - y0‖ ^ 2)
    (a * ‖xStar - x0‖ ^ 2 + b * (B + ‖y0‖) ^ 2)
  have hC_nn : 0 ≤ C :=
    (add_nonneg (mul_nonneg ha (sq_nonneg _)) (mul_nonneg hb (sq_nonneg _))).trans (le_max_left _ _)
  have habs : ∀ k : ℕ,
      |(saddleObj Φ g (xHatSeq (k + 1)) (yHatSeq (k + 1))).toReal -
        (saddleObj Φ g xStar yStar).toReal| ≤ C * r (k + 1) := by
    intro k
    have hBk : ‖(xHatSeq (k + 1), yHatSeq (k + 1))‖ ≤ B := hB _ ⟨k, rfl⟩
    have hx_le : ‖xHatSeq (k + 1) - x0‖ ≤ B + ‖x0‖ := by
      linarith [norm_sub_le (xHatSeq (k + 1)) x0,
        norm_fst_le (xHatSeq (k + 1), yHatSeq (k + 1))]
    have hy_le : ‖yHatSeq (k + 1) - y0‖ ≤ B + ‖y0‖ := by
      linarith [norm_sub_le (yHatSeq (k + 1)) y0,
        norm_snd_le (xHatSeq (k + 1), yHatSeq (k + 1))]
    have hsqx : ‖xHatSeq (k + 1) - x0‖ ^ 2 ≤ (B + ‖x0‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hx_le 2
    have hsqy : ‖yHatSeq (k + 1) - y0‖ ^ 2 ≤ (B + ‖y0‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hy_le 2
    have h1 : a * ‖xHatSeq (k + 1) - x0‖ ^ 2 + b * ‖yStar - y0‖ ^ 2 ≤ C :=
      (by nlinarith : a * ‖xHatSeq (k + 1) - x0‖ ^ 2 + b * ‖yStar - y0‖ ^ 2 ≤
        a * (B + ‖x0‖) ^ 2 + b * ‖yStar - y0‖ ^ 2).trans (le_max_left _ _)
    have h2 : a * ‖xStar - x0‖ ^ 2 + b * ‖yHatSeq (k + 1) - y0‖ ^ 2 ≤ C :=
      (by nlinarith : a * ‖xStar - x0‖ ^ 2 + b * ‖yHatSeq (k + 1) - y0‖ ^ 2 ≤
        a * ‖xStar - x0‖ ^ 2 + b * (B + ‖y0‖) ^ 2).trans (le_max_right _ _)
    obtain ⟨hlb, hub⟩ := hbound k
    rw [abs_le]
    refine ⟨?_, ?_⟩
    · have hmul := mul_le_mul_of_nonneg_left h1 (hr_nn k)
      linarith
    · have hmul := mul_le_mul_of_nonneg_left h2 (hr_nn k)
      linarith
  have hbigO : (fun k : ℕ ↦ (saddleObj Φ g (xHatSeq (k + 1)) (yHatSeq (k + 1))).toReal -
      (saddleObj Φ g xStar yStar).toReal) =O[atTop] (fun k : ℕ ↦ r (k + 1)) := by
    rw [Asymptotics.isBigO_iff]
    refine ⟨C, Filter.Eventually.of_forall fun k ↦ ?_⟩
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (hr_nn k)]
    exact habs k
  have htend_real : Tendsto
      (fun k : ℕ ↦ (saddleObj Φ g (xHatSeq (k + 1)) (yHatSeq (k + 1))).toReal)
      atTop (𝓝 (saddleObj Φ g xStar yStar).toReal) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ habs k) ?_
    simpa [mul_zero] using hr_lim.const_mul C
  obtain ⟨-, -, hbotStar, htopStar⟩ := hc.saddlePoint_mem_domains hsad
  have htend_ereal : Tendsto
      (fun k : ℕ ↦ saddleObj Φ g (xHatSeq (k + 1)) (yHatSeq (k + 1)))
      atTop (𝓝 (saddleObj Φ g xStar yStar)) := by
    have hfun : (fun k : ℕ ↦ saddleObj Φ g (xHatSeq (k + 1)) (yHatSeq (k + 1))) =
        fun k : ℕ ↦ (((saddleObj Φ g (xHatSeq (k + 1)) (yHatSeq (k + 1))).toReal : ℝ) : EReal) := by
      ext k
      exact (EReal.coe_toReal (hc.saddleObj_ne_top (hmem k).1 (hmem k).2)
        (hc.saddleObj_ne_bot (hmem k).1 (hmem k).2)).symm
    rw [hfun, ← EReal.coe_toReal htopStar hbotStar]
    exact continuous_coe_real_ereal.continuousAt.tendsto.comp htend_real
  exact ⟨hbigO, htend_real, htend_ereal⟩

/-! ### 3. Theorem 3.4: Convergence in the convex–concave setting (`ν = 0`) -/

private lemma ogaProxTheta_nu_zero (τ σ : ℝ) (k : ℕ) : ogaProxTheta 0 τ σ k = 1 := by
  induction k with
  | zero => rfl
  | succ k _ => simp [ogaProxTheta_succ]

private lemma ogaProxTau_nu_zero (τ σ : ℝ) (k : ℕ) : ogaProxTau 0 τ σ k = τ := by
  induction k with
  | zero => rfl
  | succ k ih => simp [ogaProxTau_succ, ih]

private lemma ogaProxSigma_nu_zero (τ σ : ℝ) (k : ℕ) : ogaProxSigma 0 τ σ k = σ := by
  induction k with
  | zero => rfl
  | succ k ih => simp [ogaProxSigma_succ, ih]

private lemma ogaProxWeight_nu_zero (τ σ : ℝ) (k : ℕ) :
    ogaProxWeight (ogaProxTheta 0 τ σ) k = 1 := by
  induction k with
  | zero => exact ogaProxWeight_zero (by simp)
  | succ k ih => rw [ogaProxWeight_succ, ih, ogaProxTheta_nu_zero, div_one]

private lemma sum_ogaProxWeight_nu_zero (τ σ : ℝ) (k : ℕ) :
    ∑ i ∈ Finset.range k, ogaProxWeight (ogaProxTheta 0 τ σ) i = k := by
  simp [ogaProxWeight_nu_zero]

private lemma isBounded_range_ogaProx_nu_zero {H₁ H₂ : Type*} [NormedAddCommGroup H₁]
    [InnerProductSpace ℝ H₁] [CompleteSpace H₁] [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]
    [CompleteSpace H₂] {Φ : H₁ → H₂ → EReal} {g : H₂ → EReal} {L_yx L_yy cAlpha τ σ : ℝ}
    (hc : IsOGAProxCoupling Φ g 0 L_yx L_yy)
    (hp : IsOGAProxScheduleParams 0 L_yx L_yy cAlpha τ σ)
    {xStar : H₁} {yStar : H₂}
    (hsad : IsSaddlePointOn Set.univ Set.univ (saddleObj Φ g) xStar yStar)
    {x0 : H₁} {y0 : H₂} (hx0 : x0 ∈ domPhiProj Φ) (hy0 : g y0 ≠ ⊤) :
    Bornology.IsBounded
        (Set.range (ogaProxIter Φ g (fun _ ↦ σ) (fun _ ↦ τ) (fun _ ↦ 1) x0 y0)) ∧
      Bornology.IsBounded (Set.range (fun k : ℕ ↦
        (ergodicAvg (fun _ : ℕ ↦ (1 : ℝ))
            (ogaProxX Φ g (fun _ ↦ σ) (fun _ ↦ τ) (fun _ ↦ 1) x0 y0) (k + 1),
          ergodicAvg (fun _ : ℕ ↦ (1 : ℝ))
            (ogaProxY Φ g (fun _ ↦ σ) (fun _ ↦ τ) (fun _ ↦ 1) x0 y0) (k + 1)))) := by
  have hθ_eq : ogaProxTheta 0 τ σ = fun _ ↦ 1 := funext (ogaProxTheta_nu_zero τ σ)
  have hτ_eq : ogaProxTau 0 τ σ = fun _ ↦ τ := funext (ogaProxTau_nu_zero τ σ)
  have hσ_eq : ogaProxSigma 0 τ σ = fun _ ↦ σ := funext (ogaProxSigma_nu_zero τ σ)
  have ht_eq : ogaProxWeight (ogaProxTheta 0 τ σ) = fun _ ↦ 1 :=
    funext (ogaProxWeight_nu_zero τ σ)
  have hτ_pos := hp.2.2.2.2.1
  have hσ_pos := hp.2.2.2.2.2.1
  have hδ_pos := (ogaProx_alpha_delta_pos hp).2
  obtain ⟨hxStar, hyStar, -, -⟩ := hc.saddlePoint_mem_domains hsad
  set xSeq := ogaProxX Φ g (fun _ ↦ σ) (fun _ ↦ τ) (fun _ ↦ 1) x0 y0
  set ySeq := ogaProxY Φ g (fun _ ↦ σ) (fun _ ↦ τ) (fun _ ↦ 1) x0 y0
  set C0 : ℝ := (1 / (2 * τ)) * ‖xStar - x0‖ ^ 2 + (1 / (2 * σ)) * ‖yStar - y0‖ ^ 2
  have hC0_nn : 0 ≤ C0 := by positivity
  have hbound_k : ∀ k : ℕ,
      (1 / (2 * τ)) * ‖xStar - xSeq k‖ ^ 2 +
        (ogaProxDelta L_yx L_yy cAlpha τ σ / (2 * σ)) * ‖yStar - ySeq k‖ ^ 2 ≤ C0 := by
    intro k
    rcases eq_or_ne k 0 with rfl | hk0
    · simp only [xSeq, ySeq, ogaProxX_zero, ogaProxY_zero, C0]
      have hLyx0 : 0 ≤ L_yx := hp.2.1
      have hcAlpha : 0 < cAlpha := lt_of_le_of_lt hLyx0 hp.2.2.1
      have hdiv_nn : 0 ≤ L_yx / cAlpha := div_nonneg hLyx0 hcAlpha.le
      have hδ_le : ogaProxDelta L_yx L_yy cAlpha τ σ ≤ 1 :=
        (min_le_left _ _).trans (by linarith)
      have hcoeff_le : ogaProxDelta L_yx L_yy cAlpha τ σ / (2 * σ) ≤ 1 / (2 * σ) :=
        div_le_div_of_nonneg_right hδ_le (by positivity)
      nlinarith [sq_nonneg ‖yStar - y0‖]
    · have hk : 0 < k := Nat.pos_of_ne_zero hk0
      obtain ⟨hxHat, hyHat⟩ := ogaProx_ergodicAvg_mem_domains hc (fun _ ↦ (1 : ℝ))
        (fun _ ↦ hσ_pos) (fun _ ↦ hτ_pos) hx0 hy0 (fun _ ↦ zero_le_one) zero_lt_one hk
      have hgap := saddle_ergodic_gap_nonneg hc hsad hxHat hyHat
      have hfhat := ogaProx_preliminaries_fhatxy_toReal hc hp hx0 hy0 hxStar hyStar hk
      dsimp only at hfhat
      rw [ht_eq, hθ_eq, hτ_eq, hσ_eq] at hfhat
      have hLHS_nn : 0 ≤ (∑ _i ∈ Finset.range k, (1 : ℝ)) *
          ((saddleObj Φ g (ergodicAvg (fun _ ↦ (1 : ℝ)) xSeq k) yStar).toReal -
            (saddleObj Φ g xStar (ergodicAvg (fun _ ↦ (1 : ℝ)) ySeq k)).toReal) :=
        mul_nonneg (Finset.sum_nonneg fun _ _ ↦ zero_le_one) hgap
      have hsig := (ogaProx_preliminaries_sigma hp k).2.2.2
      rw [hθ_eq, hσ_eq] at hsig
      have hsig' : ogaProxDelta L_yx L_yy cAlpha τ σ / σ ≤
          1 / σ - 1 * (L_yx * ogaProxAlpha 0 cAlpha τ σ k + L_yy) := by
        have : 0 ≤ L_yy := hp.2.2.2.1
        have : (1 - ogaProxDelta L_yx L_yy cAlpha τ σ) / σ =
            1 / σ - ogaProxDelta L_yx L_yy cAlpha τ σ / σ := sub_div _ _ _
        linarith
      have hterm_y : (ogaProxDelta L_yx L_yy cAlpha τ σ / (2 * σ)) * ‖yStar - ySeq k‖ ^ 2 ≤
          (1 / 2) * (1 / σ - 1 * (L_yx * ogaProxAlpha 0 cAlpha τ σ k + L_yy)) *
            ‖yStar - ySeq k‖ ^ 2 := by
        have heq : ogaProxDelta L_yx L_yy cAlpha τ σ / (2 * σ) =
            (1 / 2) * (ogaProxDelta L_yx L_yy cAlpha τ σ / σ) := by ring
        rw [heq]
        nlinarith [sq_nonneg ‖yStar - ySeq k‖]
      have h1 : (1 / (2 * τ)) * ‖xStar - xSeq k‖ ^ 2 +
          (1 / 2) * (1 / σ - 1 * (L_yx * ogaProxAlpha 0 cAlpha τ σ k + L_yy)) *
            ‖yStar - ySeq k‖ ^ 2 ≤ C0 := by
        dsimp only [C0]
        linarith
      linarith
  have hx_bdd : ∀ k : ℕ, ‖xStar - xSeq k‖ ≤ Real.sqrt (2 * τ * C0) := fun k ↦ by
    have hk := hbound_k k
    have h1 : 0 ≤ (ogaProxDelta L_yx L_yy cAlpha τ σ / (2 * σ)) * ‖yStar - ySeq k‖ ^ 2 :=
      mul_nonneg (div_nonneg hδ_pos.le (by positivity)) (sq_nonneg _)
    have h2 : ‖xStar - xSeq k‖ ^ 2 ≤ 2 * τ * C0 := by
      have hdiv : ‖xStar - xSeq k‖ ^ 2 / (2 * τ) ≤ C0 := by
        linarith [show 1 / (2 * τ) * ‖xStar - xSeq k‖ ^ 2 = ‖xStar - xSeq k‖ ^ 2 / (2 * τ) by ring]
      linarith [(div_le_iff₀ (by positivity : (0 : ℝ) < 2 * τ)).1 hdiv]
    exact Real.le_sqrt_of_sq_le h2
  have hy_bdd : ∀ k : ℕ, ‖yStar - ySeq k‖ ≤
      Real.sqrt ((2 * σ / ogaProxDelta L_yx L_yy cAlpha τ σ) * C0) := fun k ↦ by
    have hk := hbound_k k
    have h1 : 0 ≤ (1 / (2 * τ)) * ‖xStar - xSeq k‖ ^ 2 :=
      mul_nonneg (by positivity) (sq_nonneg _)
    have h2 : ‖yStar - ySeq k‖ ^ 2 ≤ (2 * σ / ogaProxDelta L_yx L_yy cAlpha τ σ) * C0 := by
      have hdiv : (ogaProxDelta L_yx L_yy cAlpha τ σ / (2 * σ)) * ‖yStar - ySeq k‖ ^ 2 ≤ C0 := by
        linarith
      have hc_pos : 0 < ogaProxDelta L_yx L_yy cAlpha τ σ / (2 * σ) := by positivity
      have hle := (le_div_iff₀' hc_pos).2 hdiv
      convert hle using 1
      field_simp [hδ_pos.ne', hσ_pos.ne']
    exact Real.le_sqrt_of_sq_le h2
  exact isBounded_range_iter_and_ergodic (fun _ ↦ zero_le_one) zero_lt_one xStar yStar hx_bdd hy_bdd

/-- **Theorem 3.4 (two-sided `1 / k` bound)**: when `ν = 0` and
`(τ_k, σ_k, θ_k) ≡ (τ, σ, 1)`, the ergodic saddle-point gap satisfies the explicit `1 / k`
two-sided inequality for every `0 < k`. -/
theorem theorem_convexconcave_bound {H₁ H₂ : Type*} [NormedAddCommGroup H₁]
    [InnerProductSpace ℝ H₁] [CompleteSpace H₁] [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]
    [CompleteSpace H₂] {Φ : H₁ → H₂ → EReal} {g : H₂ → EReal} {L_yx L_yy cAlpha τ σ : ℝ}
    (hc : IsOGAProxCoupling Φ g 0 L_yx L_yy)
    (hp : IsOGAProxScheduleParams 0 L_yx L_yy cAlpha τ σ)
    {xStar : H₁} {yStar : H₂}
    (hsad : IsSaddlePointOn Set.univ Set.univ (saddleObj Φ g) xStar yStar)
    {x0 : H₁} {y0 : H₂} (hx0 : x0 ∈ domPhiProj Φ) (hy0 : g y0 ≠ ⊤)
    {k : ℕ} (hk : 0 < k) :
    let xHat := ergodicAvg (fun _ : ℕ ↦ (1 : ℝ))
      (ogaProxX Φ g (fun _ ↦ σ) (fun _ ↦ τ) (fun _ ↦ 1) x0 y0) k;
    let yHat := ergodicAvg (fun _ : ℕ ↦ (1 : ℝ))
      (ogaProxY Φ g (fun _ ↦ σ) (fun _ ↦ τ) (fun _ ↦ 1) x0 y0) k;
    -(1 / (k : ℝ)) * ((1 / (2 * τ)) * ‖xHat - x0‖ ^ 2 + (1 / (2 * σ)) * ‖yStar - y0‖ ^ 2) ≤
      (saddleObj Φ g xHat yHat).toReal - (saddleObj Φ g xStar yStar).toReal ∧
    (saddleObj Φ g xHat yHat).toReal - (saddleObj Φ g xStar yStar).toReal ≤
      (1 / (k : ℝ)) * ((1 / (2 * τ)) * ‖xStar - x0‖ ^ 2 + (1 / (2 * σ)) * ‖yHat - y0‖ ^ 2) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.2 hk
  have hθ_eq : ogaProxTheta 0 τ σ = fun _ ↦ 1 := funext (ogaProxTheta_nu_zero τ σ)
  have hτ_eq : ogaProxTau 0 τ σ = fun _ ↦ τ := funext (ogaProxTau_nu_zero τ σ)
  have hσ_eq : ogaProxSigma 0 τ σ = fun _ ↦ σ := funext (ogaProxSigma_nu_zero τ σ)
  have ht_eq : ogaProxWeight (ogaProxTheta 0 τ σ) = fun _ ↦ 1 :=
    funext (ogaProxWeight_nu_zero τ σ)
  have hprop := proposition_finequalities_fhatxy hc hp hsad hx0 hy0 hk
  dsimp only at hprop ⊢
  rw [sum_ogaProxWeight_nu_zero, ht_eq, hθ_eq, hτ_eq, hσ_eq] at hprop
  obtain ⟨hlb, hub⟩ := hprop
  refine ⟨?_, ?_⟩
  · have hdiv := div_le_div_of_nonneg_right hlb hk_pos.le
    rw [mul_comm (k : ℝ), mul_div_cancel_right₀ _ hk_pos.ne'] at hdiv
    convert hdiv using 1
    ring
  · have hdiv := div_le_div_of_nonneg_right hub hk_pos.le
    rw [mul_comm (k : ℝ), mul_div_cancel_right₀ _ hk_pos.ne'] at hdiv
    convert hdiv using 1
    ring

/-- **Theorem 3.4**: in the convex–concave setting (`ν = 0`)
with constant step sizes `(τ, σ, 1)`, the OGAProx iterates and ergodic averages are bounded,
the ergodic saddle gap satisfies the `1 / k` two-sided bound, has asymptotic rate
`O(1 / (k + 1))`, and converges to `(saddleObj Φ g xStar yStar).toReal` (and in `EReal` to
`saddleObj Φ g xStar yStar`). -/
theorem theorem_convexconcave {H₁ H₂ : Type*} [NormedAddCommGroup H₁]
    [InnerProductSpace ℝ H₁] [CompleteSpace H₁] [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]
    [CompleteSpace H₂] {Φ : H₁ → H₂ → EReal} {g : H₂ → EReal} {L_yx L_yy cAlpha τ σ : ℝ}
    (hc : IsOGAProxCoupling Φ g 0 L_yx L_yy)
    (hp : IsOGAProxScheduleParams 0 L_yx L_yy cAlpha τ σ)
    {xStar : H₁} {yStar : H₂}
    (hsad : IsSaddlePointOn Set.univ Set.univ (saddleObj Φ g) xStar yStar)
    {x0 : H₁} {y0 : H₂} (hx0 : x0 ∈ domPhiProj Φ) (hy0 : g y0 ≠ ⊤) :
    let xHat := ergodicAvg (fun _ : ℕ ↦ (1 : ℝ))
      (ogaProxX Φ g (fun _ ↦ σ) (fun _ ↦ τ) (fun _ ↦ 1) x0 y0);
    let yHat := ergodicAvg (fun _ : ℕ ↦ (1 : ℝ))
      (ogaProxY Φ g (fun _ ↦ σ) (fun _ ↦ τ) (fun _ ↦ 1) x0 y0);
    Bornology.IsBounded
        (Set.range (ogaProxIter Φ g (fun _ ↦ σ) (fun _ ↦ τ) (fun _ ↦ 1) x0 y0)) ∧
    Bornology.IsBounded (Set.range (fun k : ℕ ↦ (xHat (k + 1), yHat (k + 1)))) ∧
    (∀ {k : ℕ}, 0 < k →
      -(1 / (k : ℝ)) * ((1 / (2 * τ)) * ‖xHat k - x0‖ ^ 2 + (1 / (2 * σ)) * ‖yStar - y0‖ ^ 2) ≤
        (saddleObj Φ g (xHat k) (yHat k)).toReal - (saddleObj Φ g xStar yStar).toReal ∧
      (saddleObj Φ g (xHat k) (yHat k)).toReal - (saddleObj Φ g xStar yStar).toReal ≤
        (1 / (k : ℝ)) * ((1 / (2 * τ)) * ‖xStar - x0‖ ^ 2 + (1 / (2 * σ)) * ‖yHat k - y0‖ ^ 2)) ∧
    ((fun k : ℕ ↦ (saddleObj Φ g (xHat (k + 1)) (yHat (k + 1))).toReal -
      (saddleObj Φ g xStar yStar).toReal) =O[atTop] (fun k : ℕ ↦ 1 / ((k + 1 : ℕ) : ℝ))) ∧
    Tendsto (fun k : ℕ ↦ (saddleObj Φ g (xHat (k + 1)) (yHat (k + 1))).toReal)
      atTop (𝓝 (saddleObj Φ g xStar yStar).toReal) ∧
    Tendsto (fun k : ℕ ↦ saddleObj Φ g (xHat (k + 1)) (yHat (k + 1)))
      atTop (𝓝 (saddleObj Φ g xStar yStar)) := by
  dsimp only
  obtain ⟨hb_iter, hb_hat⟩ := isBounded_range_ogaProx_nu_zero hc hp hsad hx0 hy0
  have hτ_pos := hp.2.2.2.2.1
  have hσ_pos := hp.2.2.2.2.2.1
  have hmem : ∀ k : ℕ,
      ergodicAvg (fun _ : ℕ ↦ (1 : ℝ))
        (ogaProxX Φ g (fun _ ↦ σ) (fun _ ↦ τ) (fun _ ↦ 1) x0 y0) (k + 1) ∈ domPhiProj Φ ∧
      g (ergodicAvg (fun _ : ℕ ↦ (1 : ℝ))
        (ogaProxY Φ g (fun _ ↦ σ) (fun _ ↦ τ) (fun _ ↦ 1) x0 y0) (k + 1)) ≠ ⊤ := fun k ↦
    ogaProx_ergodicAvg_mem_domains hc (fun _ ↦ (1 : ℝ)) (fun _ ↦ hσ_pos) (fun _ ↦ hτ_pos)
      hx0 hy0 (fun _ ↦ zero_le_one) zero_lt_one (Nat.succ_pos k)
  have hr_lim : Tendsto (fun k : ℕ ↦ 1 / ((k + 1 : ℕ) : ℝ)) atTop (𝓝 0) := by
    simpa only [Nat.cast_add, Nat.cast_one] using tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨hbigO, htend_real, htend_ereal⟩ := isBigO_and_tendsto_of_two_sided hc hsad hmem hb_hat
    (a := 1 / (2 * τ)) (b := 1 / (2 * σ)) (by positivity) (by positivity)
    (r := fun n : ℕ ↦ 1 / (n : ℝ)) (fun k ↦ by positivity) hr_lim
    (fun k ↦ theorem_convexconcave_bound hc hp hsad hx0 hy0 (Nat.succ_pos k))
  exact ⟨hb_iter, hb_hat, fun hk ↦ theorem_convexconcave_bound hc hp hsad hx0 hy0 hk,
    hbigO, htend_real, htend_ereal⟩

/-! ### 4. Theorem 3.5: Convergence in the convex–strongly concave setting (`ν > 0`) -/

/-- Parameter admissibility predicate for Theorem 3.5:
`0 < ν`, `IsOGAProxScheduleParams ν L_yx L_yy cAlpha τ0 σ0`, and
`σ0 ≤ (9 + 3 * √13) / (2 * ν)`. -/
def IsOGAProxConvexStronglyConcaveParams (ν L_yx L_yy cAlpha τ0 σ0 : ℝ) : Prop :=
  0 < ν ∧ IsOGAProxScheduleParams ν L_yx L_yy cAlpha τ0 σ0 ∧
    σ0 ≤ (9 + 3 * Real.sqrt 13) / (2 * ν)

/-- Definitional unfolding of `IsOGAProxConvexStronglyConcaveParams`. -/
theorem isOGAProxConvexStronglyConcaveParams_def (ν L_yx L_yy cAlpha τ0 σ0 : ℝ) :
    IsOGAProxConvexStronglyConcaveParams ν L_yx L_yy cAlpha τ0 σ0 ↔
      0 < ν ∧ IsOGAProxScheduleParams ν L_yx L_yy cAlpha τ0 σ0 ∧
        σ0 ≤ (9 + 3 * Real.sqrt 13) / (2 * ν) := Iff.rfl

private lemma ogaProxTau_sq_succ {ν τ0 σ0 : ℝ} (hν : 0 ≤ ν) (hτ0 : 0 < τ0) (hσ0 : 0 < σ0) (k : ℕ) :
    ogaProxTau ν τ0 σ0 (k + 1) ^ 2 =
      ogaProxTau ν τ0 σ0 k ^ 2 + (ν * τ0 * σ0) * ogaProxTau ν τ0 σ0 k := by
  have hsch := ogaProx_schedule_pos_and_inv hν hτ0 hσ0
  have hσk := hsch.2.2.1 k
  have hprod := hsch.2.2.2 k
  have h1 : 0 ≤ 1 + ν * ogaProxSigma ν τ0 σ0 k := by positivity
  rw [ogaProxTau_succ, ogaProxTheta_succ, div_inv_eq_mul, mul_pow, Real.sq_sqrt h1]
  calc ogaProxTau ν τ0 σ0 k ^ 2 * (1 + ν * ogaProxSigma ν τ0 σ0 k)
      = ogaProxTau ν τ0 σ0 k ^ 2 +
          ν * ogaProxTau ν τ0 σ0 k * (ogaProxTau ν τ0 σ0 k * ogaProxSigma ν τ0 σ0 k) := by ring
    _ = ogaProxTau ν τ0 σ0 k ^ 2 + ν * ogaProxTau ν τ0 σ0 k * (τ0 * σ0) := by rw [hprod]
    _ = ogaProxTau ν τ0 σ0 k ^ 2 + (ν * τ0 * σ0) * ogaProxTau ν τ0 σ0 k := by ring

private lemma ogaProxTau_lower_bound {ν L_yx L_yy cAlpha τ0 σ0 : ℝ}
    (hp : IsOGAProxConvexStronglyConcaveParams ν L_yx L_yy cAlpha τ0 σ0) (k : ℕ) :
    ((ν * τ0 * σ0) / 3) * (k : ℝ) ≤ ogaProxTau ν τ0 σ0 k := by
  obtain ⟨hν, hschp, hσ0_ub⟩ := hp
  have hτ0 := hschp.2.2.2.2.1
  have hσ0 := hschp.2.2.2.2.2.1
  have hsch := ogaProx_schedule_pos_and_inv hν.le hτ0 hσ0
  set c : ℝ := (ν * τ0 * σ0) / 3
  have hc_pos : 0 < c := by positivity
  induction k with
  | zero => simp [hτ0.le]
  | succ k ih =>
    rcases eq_or_ne k 0 with rfl | hk0
    · simp only [zero_add, Nat.cast_one, mul_one]
      have hs_ub : ν * σ0 ≤ (9 + 3 * Real.sqrt 13) / 2 := by
        have hmul := mul_le_mul_of_nonneg_left hσ0_ub hν.le
        have heq : ν * ((9 + 3 * Real.sqrt 13) / (2 * ν)) = (9 + 3 * Real.sqrt 13) / 2 := by
          field_simp [hν.ne']
        linarith
      have hsq13 : Real.sqrt 13 ^ 2 = 13 := Real.sq_sqrt (by norm_num)
      have hquad : (ν * σ0) ^ 2 ≤ 9 * (1 + ν * σ0) := by
        have hroot_lt : (9 - 3 * Real.sqrt 13) / 2 < 0 := by
          have : 3 < Real.sqrt 13 := (Real.lt_sqrt (by norm_num)).2 (by norm_num)
          linarith
        have hfac : (ν * σ0 - (9 + 3 * Real.sqrt 13) / 2) *
            (ν * σ0 - (9 - 3 * Real.sqrt 13) / 2) ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg (by linarith) (by nlinarith [mul_pos hν hσ0])
        nlinarith
      have hsqrt_le : (ν * σ0) / 3 ≤ Real.sqrt (1 + ν * σ0) := by
        refine Real.le_sqrt_of_sq_le ?_
        linarith [show ((ν * σ0) / 3) ^ 2 = (ν * σ0) ^ 2 / 9 by ring]
      rw [ogaProxTau_succ, ogaProxTheta_succ, div_inv_eq_mul, ogaProxTau_zero, ogaProxSigma_zero]
      have hmul := mul_le_mul_of_nonneg_left hsqrt_le hτ0.le
      convert hmul using 1
      dsimp only [c]
      ring
    · have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hk0
      have hsq_eq := ogaProxTau_sq_succ hν.le hτ0 hσ0 k
      have hstep : (c * ((k + 1 : ℕ) : ℝ)) ^ 2 ≤ ogaProxTau ν τ0 σ0 (k + 1) ^ 2 := by
        rw [hsq_eq]
        have hih_sq : (c * (k : ℝ)) ^ 2 ≤ ogaProxTau ν τ0 σ0 k ^ 2 :=
          pow_le_pow_left₀ (mul_nonneg hc_pos.le (Nat.cast_nonneg k)) ih 2
        have h3c : ν * τ0 * σ0 = 3 * c := by dsimp only [c]; ring
        rw [h3c, Nat.cast_add, Nat.cast_one]
        nlinarith [sq_nonneg c]
      have hτ1_pos := hsch.2.1 (k + 1)
      have hrhs_nn : 0 ≤ c * ((k + 1 : ℕ) : ℝ) := mul_nonneg hc_pos.le (Nat.cast_nonneg _)
      nlinarith

private lemma ogaProxWeight_div_sigma_lower_bound {ν L_yx L_yy cAlpha τ0 σ0 : ℝ}
    (hp : IsOGAProxConvexStronglyConcaveParams ν L_yx L_yy cAlpha τ0 σ0) (k : ℕ) :
    ((ν ^ 2 * σ0) / 9) * (k : ℝ) ^ 2 ≤
      ogaProxWeight (ogaProxTheta ν τ0 σ0) k / ogaProxSigma ν τ0 σ0 k := by
  have hν := hp.1
  have hτ0 := hp.2.1.2.2.2.2.1
  have hσ0 := hp.2.1.2.2.2.2.2.1
  have hsch := ogaProx_schedule_pos_and_inv hν.le hτ0 hσ0
  have hτk_pos := hsch.2.1 k
  have hprod := hsch.2.2.2 k
  have htk := ogaProx_preliminaries_tk ν τ0 σ0 hτ0 k
  have hτ_lb := ogaProxTau_lower_bound hp k
  have hτ_sq : (((ν * τ0 * σ0) / 3) * (k : ℝ)) ^ 2 ≤ ogaProxTau ν τ0 σ0 k ^ 2 :=
    pow_le_pow_left₀ (by positivity) hτ_lb 2
  have hdiv_eq : ogaProxWeight (ogaProxTheta ν τ0 σ0) k / ogaProxSigma ν τ0 σ0 k =
      ogaProxTau ν τ0 σ0 k ^ 2 / (τ0 ^ 2 * σ0) := by
    rw [htk]
    have hprod' : ogaProxSigma ν τ0 σ0 k * ogaProxTau ν τ0 σ0 k = τ0 * σ0 := by linarith
    have hσ_eq : ogaProxSigma ν τ0 σ0 k = (τ0 * σ0) / ogaProxTau ν τ0 σ0 k :=
      (eq_div_iff hτk_pos.ne').2 hprod'
    rw [hσ_eq]
    field_simp [hτ0.ne', hσ0.ne', hτk_pos.ne']
  rw [hdiv_eq]
  have hdiv_le := div_le_div_of_nonneg_right hτ_sq (by positivity : 0 ≤ τ0 ^ 2 * σ0)
  convert hdiv_le using 1
  field_simp [hτ0.ne', hσ0.ne']
  ring

private lemma sum_nat_cast_range (k : ℕ) :
    2 * (∑ i ∈ Finset.range k, (i : ℝ)) = (k : ℝ) * ((k : ℝ) - 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add, ih, Nat.cast_add, Nat.cast_one]
    ring

private lemma sum_ogaProxWeight_lower_bound {ν L_yx L_yy cAlpha τ0 σ0 : ℝ}
    (hp : IsOGAProxConvexStronglyConcaveParams ν L_yx L_yy cAlpha τ0 σ0) {k : ℕ} (hk : 0 < k) :
    ((ν * σ0) / 12) * (k : ℝ) ^ 2 ≤
      ∑ i ∈ Finset.range k, ogaProxWeight (ogaProxTheta ν τ0 σ0) i := by
  obtain ⟨hν, hschp, hσ0_ub⟩ := hp
  have hτ0 := hschp.2.2.2.2.1
  have hσ0 := hschp.2.2.2.2.2.1
  rcases eq_or_ne k 1 with rfl | hk1
  · have ht0 : ogaProxWeight (ogaProxTheta ν τ0 σ0) 0 = 1 :=
      ogaProxWeight_zero (by simp)
    simp only [Finset.range_one, Finset.sum_singleton, ht0, Nat.cast_one, one_pow, mul_one]
    have hsqrt13 : Real.sqrt 13 < 4 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
    have hs_ub : ν * σ0 ≤ (9 + 3 * Real.sqrt 13) / 2 := by
      have hmul := mul_le_mul_of_nonneg_left hσ0_ub hν.le
      have heq : ν * ((9 + 3 * Real.sqrt 13) / (2 * ν)) = (9 + 3 * Real.sqrt 13) / 2 := by
        field_simp [hν.ne']
      linarith
    linarith
  · have hk2 : 2 ≤ k := by omega
    have hk2_real : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
    have hsum_t : ∑ i ∈ Finset.range k, ogaProxWeight (ogaProxTheta ν τ0 σ0) i =
        (1 / τ0) * ∑ i ∈ Finset.range k, ogaProxTau ν τ0 σ0 i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [ogaProx_preliminaries_tk ν τ0 σ0 hτ0 i]
      ring
    have hsum_τ : ∑ i ∈ Finset.range k, ((ν * τ0 * σ0) / 3) * (i : ℝ) ≤
        ∑ i ∈ Finset.range k, ogaProxTau ν τ0 σ0 i :=
      Finset.sum_le_sum fun i _ ↦ ogaProxTau_lower_bound ⟨hν, hschp, hσ0_ub⟩ i
    have hsum_lin : ∑ i ∈ Finset.range k, ((ν * τ0 * σ0) / 3) * (i : ℝ) =
        ((ν * τ0 * σ0) / 6) * (k : ℝ) * ((k : ℝ) - 1) := by
      rw [← Finset.mul_sum]
      have hid := sum_nat_cast_range k
      calc ((ν * τ0 * σ0) / 3) * ∑ i ∈ Finset.range k, (i : ℝ)
          = ((ν * τ0 * σ0) / 6) * (2 * ∑ i ∈ Finset.range k, (i : ℝ)) := by ring
        _ = ((ν * τ0 * σ0) / 6) * ((k : ℝ) * ((k : ℝ) - 1)) := by rw [hid]
        _ = ((ν * τ0 * σ0) / 6) * (k : ℝ) * ((k : ℝ) - 1) := by ring
    have hquad : ((ν * σ0) / 12) * (k : ℝ) ^ 2 ≤
        ((ν * σ0) / 6) * (k : ℝ) * ((k : ℝ) - 1) := by
      have hprod_pos : 0 < ν * σ0 := mul_pos hν hσ0
      have hk_quad : (k : ℝ) ^ 2 ≤ 2 * ((k : ℝ) * ((k : ℝ) - 1)) := by nlinarith
      nlinarith
    rw [hsum_t]
    have h1 : ((ν * σ0) / 6) * (k : ℝ) * ((k : ℝ) - 1) ≤
        (1 / τ0) * ∑ i ∈ Finset.range k, ogaProxTau ν τ0 σ0 i := by
      have hmul := mul_le_mul_of_nonneg_left (hsum_lin.symm.trans_le hsum_τ)
        (by positivity : 0 ≤ 1 / τ0)
      convert hmul using 1
      field_simp [hτ0.ne']
    exact hquad.trans h1

/-- **Theorem 3.5(i)**: in the convex–strongly
concave setting (`0 < ν`, `σ_0 ≤ (9 + 3 √13) / (2 ν)`), the OGAProx iterates `(x^k, y^k)` and
ergodic averages `(x̂_{k+1}, ŷ_{k+1})` are bounded. -/
theorem theorem_convexstronglyconcave_bounded {H₁ H₂ : Type*} [NormedAddCommGroup H₁]
    [InnerProductSpace ℝ H₁] [CompleteSpace H₁] [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]
    [CompleteSpace H₂] {Φ : H₁ → H₂ → EReal} {g : H₂ → EReal} {ν L_yx L_yy cAlpha τ0 σ0 : ℝ}
    (hc : IsOGAProxCoupling Φ g ν L_yx L_yy)
    (hp : IsOGAProxConvexStronglyConcaveParams ν L_yx L_yy cAlpha τ0 σ0)
    {xStar : H₁} {yStar : H₂}
    (hsad : IsSaddlePointOn Set.univ Set.univ (saddleObj Φ g) xStar yStar)
    {x0 : H₁} {y0 : H₂} (hx0 : x0 ∈ domPhiProj Φ) (hy0 : g y0 ≠ ⊤) :
    Bornology.IsBounded (Set.range (ogaProxIter Φ g (ogaProxSigma ν τ0 σ0)
        (ogaProxTau ν τ0 σ0) (ogaProxTheta ν τ0 σ0) x0 y0)) ∧
    Bornology.IsBounded (Set.range (fun k : ℕ ↦
      (ergodicAvg (ogaProxWeight (ogaProxTheta ν τ0 σ0))
          (ogaProxX Φ g (ogaProxSigma ν τ0 σ0) (ogaProxTau ν τ0 σ0)
            (ogaProxTheta ν τ0 σ0) x0 y0) (k + 1),
        ergodicAvg (ogaProxWeight (ogaProxTheta ν τ0 σ0))
          (ogaProxY Φ g (ogaProxSigma ν τ0 σ0) (ogaProxTau ν τ0 σ0)
            (ogaProxTheta ν τ0 σ0) x0 y0) (k + 1)))) := by
  obtain ⟨hν, hschp, hσ0_ub⟩ := hp
  have hτ0 := hschp.2.2.2.2.1
  have hσ0 := hschp.2.2.2.2.2.1
  have hsch := ogaProx_schedule_pos_and_inv hν.le hτ0 hσ0
  have hδ_pos := (ogaProx_alpha_delta_pos hschp).2
  set θ := ogaProxTheta ν τ0 σ0
  set τ := ogaProxTau ν τ0 σ0
  set σ := ogaProxSigma ν τ0 σ0
  set α := ogaProxAlpha ν cAlpha τ0 σ0
  set t := ogaProxWeight θ
  set xSeq := ogaProxX Φ g σ τ θ x0 y0
  set ySeq := ogaProxY Φ g σ τ θ x0 y0
  have ht_nn : ∀ i, 0 ≤ t i := fun i ↦ (ogaProxWeight_pos (fun j ↦ (hsch.1 j).1) i).le
  have ht0 : 0 < t 0 := ogaProxWeight_pos (fun j ↦ (hsch.1 j).1) 0
  have ht0_eq : t 0 = 1 := ogaProxWeight_zero (by simp [θ])
  obtain ⟨hxStar, hyStar, -, -⟩ := hc.saddlePoint_mem_domains hsad
  set C0 : ℝ := (1 / (2 * τ0)) * ‖xStar - x0‖ ^ 2 + (1 / (2 * σ0)) * ‖yStar - y0‖ ^ 2
  have hC0_nn : 0 ≤ C0 := by positivity
  set cY : ℝ := (ogaProxDelta L_yx L_yy cAlpha τ0 σ0 / 2) * ((ν ^ 2 * σ0) / 9)
  have hcY_pos : 0 < cY := by positivity
  have hbound_k : ∀ k : ℕ, 0 < k →
      (1 / (2 * τ0)) * ‖xStar - xSeq k‖ ^ 2 + cY * (k : ℝ) ^ 2 * ‖yStar - ySeq k‖ ^ 2 ≤ C0 := by
    intro k hk
    obtain ⟨hxHat, hyHat⟩ := ogaProx_ergodicAvg_mem_domains hc θ hsch.2.2.1 hsch.2.1
      hx0 hy0 ht_nn ht0 hk
    have hgap := saddle_ergodic_gap_nonneg hc hsad hxHat hyHat
    have hfhat := ogaProx_preliminaries_fhatxy_toReal hc hschp hx0 hy0 hxStar hyStar hk
    dsimp only at hfhat
    have hLHS_nn : 0 ≤ (∑ i ∈ Finset.range k, t i) *
        ((saddleObj Φ g (ergodicAvg t xSeq k) yStar).toReal -
          (saddleObj Φ g xStar (ergodicAvg t ySeq k)).toReal) :=
      mul_nonneg (Finset.sum_nonneg fun i _ ↦ ht_nn i) hgap
    have htk_τk : t k / (2 * τ k) = 1 / (2 * τ0) := by
      have htk := ogaProx_preliminaries_tk ν τ0 σ0 hτ0 k
      have hτk_pos := hsch.2.1 k
      change ogaProxWeight (ogaProxTheta ν τ0 σ0) k / (2 * ogaProxTau ν τ0 σ0 k) = 1 / (2 * τ0)
      rw [htk, div_div]
      field_simp [hτ0.ne', hτk_pos.ne']
      rw [div_self hτk_pos.ne']
    have hsig := (ogaProx_preliminaries_sigma hschp k).2.2.2
    have hσk_pos := hsch.2.2.1 k
    have hsig' : ogaProxDelta L_yx L_yy cAlpha τ0 σ0 / σ k ≤
        1 / σ k - θ k * (L_yx * α k + L_yy) := by
      have : 0 ≤ L_yy := hschp.2.2.2.1
      have : (1 - ogaProxDelta L_yx L_yy cAlpha τ0 σ0) / σ k =
          1 / σ k - ogaProxDelta L_yx L_yy cAlpha τ0 σ0 / σ k := sub_div _ _ _
      linarith
    have ht_div_σ := ogaProxWeight_div_sigma_lower_bound ⟨hν, hschp, hσ0_ub⟩ k
    have hterm_y : cY * (k : ℝ) ^ 2 * ‖yStar - ySeq k‖ ^ 2 ≤
        (t k / 2) * (1 / σ k - θ k * (L_yx * α k + L_yy)) * ‖yStar - ySeq k‖ ^ 2 := by
      have h1 : cY * (k : ℝ) ^ 2 ≤ (t k / 2) * (ogaProxDelta L_yx L_yy cAlpha τ0 σ0 / σ k) := by
        have heq : (t k / 2) * (ogaProxDelta L_yx L_yy cAlpha τ0 σ0 / σ k) =
            (ogaProxDelta L_yx L_yy cAlpha τ0 σ0 / 2) * (t k / σ k) := by ring
        rw [heq]
        dsimp only [cY]
        nlinarith [mul_pos (div_pos hδ_pos zero_lt_two) (by positivity : 0 < (ν ^ 2 * σ0) / 9)]
      have h2 : (t k / 2) * (ogaProxDelta L_yx L_yy cAlpha τ0 σ0 / σ k) ≤
          (t k / 2) * (1 / σ k - θ k * (L_yx * α k + L_yy)) :=
        mul_le_mul_of_nonneg_left hsig' (div_nonneg (ht_nn k) zero_le_two)
      nlinarith [sq_nonneg ‖yStar - ySeq k‖]
    have hRHS0 :
        (t 0 / (2 * τ 0)) * ‖xStar - x0‖ ^ 2 + (t 0 / (2 * σ 0)) * ‖yStar - y0‖ ^ 2 = C0 := by
      rw [ht0_eq]; simp [C0, τ, σ]
    rw [hRHS0, htk_τk] at hfhat
    linarith
  have hx_bdd : ∀ k : ℕ, ‖xStar - xSeq k‖ ≤ max ‖xStar - x0‖ (Real.sqrt (2 * τ0 * C0)) := by
    intro k
    rcases eq_or_ne k 0 with rfl | hk0
    · exact le_max_left _ _
    · refine (Real.le_sqrt_of_sq_le ?_).trans (le_max_right _ _)
      have hk := hbound_k k (Nat.pos_of_ne_zero hk0)
      have h1 : 0 ≤ cY * (k : ℝ) ^ 2 * ‖yStar - ySeq k‖ ^ 2 := by positivity
      have hdiv : ‖xStar - xSeq k‖ ^ 2 / (2 * τ0) ≤ C0 := by
        linarith
          [show 1 / (2 * τ0) * ‖xStar - xSeq k‖ ^ 2 = ‖xStar - xSeq k‖ ^ 2 / (2 * τ0) by ring]
      linarith [(div_le_iff₀ (by positivity : (0 : ℝ) < 2 * τ0)).1 hdiv]
  have hy_bdd : ∀ k : ℕ, ‖yStar - ySeq k‖ ≤ max ‖yStar - y0‖ (Real.sqrt (C0 / cY)) := by
    intro k
    rcases eq_or_ne k 0 with rfl | hk0
    · exact le_max_left _ _
    · refine (Real.le_sqrt_of_sq_le ?_).trans (le_max_right _ _)
      have hk := hbound_k k (Nat.pos_of_ne_zero hk0)
      have h1 : 0 ≤ (1 / (2 * τ0)) * ‖xStar - xSeq k‖ ^ 2 := by positivity
      have hk1 : (1 : ℝ) ≤ (k : ℝ) ^ 2 := by
        have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hk0
        nlinarith
      have h2 : cY * ‖yStar - ySeq k‖ ^ 2 ≤ cY * (k : ℝ) ^ 2 * ‖yStar - ySeq k‖ ^ 2 := by
        have hmul := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hk1 hcY_pos.le)
          (sq_nonneg ‖yStar - ySeq k‖)
        linarith
      exact (le_div_iff₀' hcY_pos).2 (by linarith)
  exact isBounded_range_iter_and_ergodic ht_nn ht0 xStar yStar hx_bdd hy_bdd

/-- **Theorem 3.5(ii) (two-sided `6 / (ν σ_0 k^2)` bound)**: for every `0 < k`, the ergodic
saddle gap
satisfies the repaired two-sided `6 / (ν σ_0 k^2)` bound (with `+` inside the left-hand
parenthesis). -/
theorem theorem_convexstronglyconcave_bound {H₁ H₂ : Type*} [NormedAddCommGroup H₁]
    [InnerProductSpace ℝ H₁] [CompleteSpace H₁] [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]
    [CompleteSpace H₂] {Φ : H₁ → H₂ → EReal} {g : H₂ → EReal} {ν L_yx L_yy cAlpha τ0 σ0 : ℝ}
    (hc : IsOGAProxCoupling Φ g ν L_yx L_yy)
    (hp : IsOGAProxConvexStronglyConcaveParams ν L_yx L_yy cAlpha τ0 σ0)
    {xStar : H₁} {yStar : H₂}
    (hsad : IsSaddlePointOn Set.univ Set.univ (saddleObj Φ g) xStar yStar)
    {x0 : H₁} {y0 : H₂} (hx0 : x0 ∈ domPhiProj Φ) (hy0 : g y0 ≠ ⊤)
    {k : ℕ} (hk : 0 < k) :
    let xHat := ergodicAvg (ogaProxWeight (ogaProxTheta ν τ0 σ0))
      (ogaProxX Φ g (ogaProxSigma ν τ0 σ0) (ogaProxTau ν τ0 σ0)
        (ogaProxTheta ν τ0 σ0) x0 y0) k;
    let yHat := ergodicAvg (ogaProxWeight (ogaProxTheta ν τ0 σ0))
      (ogaProxY Φ g (ogaProxSigma ν τ0 σ0) (ogaProxTau ν τ0 σ0)
        (ogaProxTheta ν τ0 σ0) x0 y0) k;
    -(6 / (ν * σ0 * (k : ℝ) ^ 2)) *
        ((1 / τ0) * ‖xHat - x0‖ ^ 2 + (1 / σ0) * ‖yStar - y0‖ ^ 2) ≤
      (saddleObj Φ g xHat yHat).toReal - (saddleObj Φ g xStar yStar).toReal ∧
    (saddleObj Φ g xHat yHat).toReal - (saddleObj Φ g xStar yStar).toReal ≤
      (6 / (ν * σ0 * (k : ℝ) ^ 2)) *
        ((1 / τ0) * ‖xStar - x0‖ ^ 2 + (1 / σ0) * ‖yHat - y0‖ ^ 2) := by
  have hν := hp.1
  have hschp := hp.2.1
  have hτ0 := hschp.2.2.2.2.1
  have hσ0 := hschp.2.2.2.2.2.1
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.2 hk
  have hS_lb := sum_ogaProxWeight_lower_bound hp hk
  have hS_pos : 0 < ∑ i ∈ Finset.range k, ogaProxWeight (ogaProxTheta ν τ0 σ0) i :=
    lt_of_lt_of_le (by positivity) hS_lb
  have hprop := proposition_finequalities_fhatxy hc hschp hsad hx0 hy0 hk
  dsimp only at hprop ⊢
  rw [ogaProxWeight_zero (by simp), ogaProxTau_zero, ogaProxSigma_zero] at hprop
  obtain ⟨hlb, hub⟩ := hprop
  have hinv_le : (∑ i ∈ Finset.range k, ogaProxWeight (ogaProxTheta ν τ0 σ0) i)⁻¹ ≤
      12 / (ν * σ0 * (k : ℝ) ^ 2) := by
    have h1 := inv_anti₀ (by positivity) hS_lb
    convert h1 using 1
    field_simp [hν.ne', hσ0.ne', hk_pos.ne']
  set gap := (saddleObj Φ g
    (ergodicAvg (ogaProxWeight (ogaProxTheta ν τ0 σ0))
      (ogaProxX Φ g (ogaProxSigma ν τ0 σ0) (ogaProxTau ν τ0 σ0)
        (ogaProxTheta ν τ0 σ0) x0 y0) k)
    (ergodicAvg (ogaProxWeight (ogaProxTheta ν τ0 σ0))
      (ogaProxY Φ g (ogaProxSigma ν τ0 σ0) (ogaProxTau ν τ0 σ0)
        (ogaProxTheta ν τ0 σ0) x0 y0) k)).toReal - (saddleObj Φ g xStar yStar).toReal
  set A := (1 / (2 * τ0)) * ‖ergodicAvg (ogaProxWeight (ogaProxTheta ν τ0 σ0))
      (ogaProxX Φ g (ogaProxSigma ν τ0 σ0) (ogaProxTau ν τ0 σ0)
        (ogaProxTheta ν τ0 σ0) x0 y0) k - x0‖ ^ 2 +
    (1 / (2 * σ0)) * ‖yStar - y0‖ ^ 2
  set B := (1 / (2 * τ0)) * ‖xStar - x0‖ ^ 2 +
    (1 / (2 * σ0)) * ‖ergodicAvg (ogaProxWeight (ogaProxTheta ν τ0 σ0))
      (ogaProxY Φ g (ogaProxSigma ν τ0 σ0) (ogaProxTau ν τ0 σ0)
        (ogaProxTheta ν τ0 σ0) x0 y0) k - y0‖ ^ 2
  have hA_nn : 0 ≤ A := by positivity
  have hB_nn : 0 ≤ B := by positivity
  refine ⟨?_, ?_⟩
  · have h1 := mul_le_mul_of_nonneg_left hlb (inv_nonneg.2 hS_pos.le)
    rw [← mul_assoc, inv_mul_cancel₀ hS_pos.ne', one_mul] at h1
    have h2 : -(12 / (ν * σ0 * (k : ℝ) ^ 2) * A) ≤
        (∑ i ∈ Finset.range k, ogaProxWeight (ogaProxTheta ν τ0 σ0) i)⁻¹ * -A := by
      have hmul := mul_le_mul_of_nonneg_right hinv_le hA_nn
      linarith
    have hA_eq : 12 / (ν * σ0 * (k : ℝ) ^ 2) * A =
        (6 / (ν * σ0 * (k : ℝ) ^ 2)) *
          ((1 / τ0) * ‖ergodicAvg (ogaProxWeight (ogaProxTheta ν τ0 σ0))
            (ogaProxX Φ g (ogaProxSigma ν τ0 σ0) (ogaProxTau ν τ0 σ0)
              (ogaProxTheta ν τ0 σ0) x0 y0) k - x0‖ ^ 2 +
          (1 / σ0) * ‖yStar - y0‖ ^ 2) := by
      dsimp only [A]; ring
    linarith
  · have h1 := mul_le_mul_of_nonneg_left hub (inv_nonneg.2 hS_pos.le)
    rw [← mul_assoc, inv_mul_cancel₀ hS_pos.ne', one_mul] at h1
    have h2 : (∑ i ∈ Finset.range k, ogaProxWeight (ogaProxTheta ν τ0 σ0) i)⁻¹ * B ≤
        12 / (ν * σ0 * (k : ℝ) ^ 2) * B :=
      mul_le_mul_of_nonneg_right hinv_le hB_nn
    have hB_eq : 12 / (ν * σ0 * (k : ℝ) ^ 2) * B =
        (6 / (ν * σ0 * (k : ℝ) ^ 2)) *
          ((1 / τ0) * ‖xStar - x0‖ ^ 2 +
          (1 / σ0) * ‖ergodicAvg (ogaProxWeight (ogaProxTheta ν τ0 σ0))
            (ogaProxY Φ g (ogaProxSigma ν τ0 σ0) (ogaProxTau ν τ0 σ0)
              (ogaProxTheta ν τ0 σ0) x0 y0) k - y0‖ ^ 2) := by
      dsimp only [B]; ring
    linarith

/-- **Theorem 3.5**: in the convex–strongly concave
setting (`0 < ν`, `σ_0 ≤ (9 + 3 √13) / (2 ν)`), the iterates and ergodic averages are bounded,
the ergodic saddle gap satisfies the repaired `6 / (ν σ_0 k^2)` two-sided bound, has asymptotic
rate `O(1 / (k + 1)^2)`, and converges to `(saddleObj Φ g xStar yStar).toReal` (and in `EReal` to
`saddleObj Φ g xStar yStar`). -/
theorem theorem_convexstronglyconcave {H₁ H₂ : Type*} [NormedAddCommGroup H₁]
    [InnerProductSpace ℝ H₁] [CompleteSpace H₁] [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]
    [CompleteSpace H₂] {Φ : H₁ → H₂ → EReal} {g : H₂ → EReal} {ν L_yx L_yy cAlpha τ0 σ0 : ℝ}
    (hc : IsOGAProxCoupling Φ g ν L_yx L_yy)
    (hp : IsOGAProxConvexStronglyConcaveParams ν L_yx L_yy cAlpha τ0 σ0)
    {xStar : H₁} {yStar : H₂}
    (hsad : IsSaddlePointOn Set.univ Set.univ (saddleObj Φ g) xStar yStar)
    {x0 : H₁} {y0 : H₂} (hx0 : x0 ∈ domPhiProj Φ) (hy0 : g y0 ≠ ⊤) :
    let xHat := ergodicAvg (ogaProxWeight (ogaProxTheta ν τ0 σ0))
      (ogaProxX Φ g (ogaProxSigma ν τ0 σ0) (ogaProxTau ν τ0 σ0)
        (ogaProxTheta ν τ0 σ0) x0 y0);
    let yHat := ergodicAvg (ogaProxWeight (ogaProxTheta ν τ0 σ0))
      (ogaProxY Φ g (ogaProxSigma ν τ0 σ0) (ogaProxTau ν τ0 σ0)
        (ogaProxTheta ν τ0 σ0) x0 y0);
    Bornology.IsBounded (Set.range (ogaProxIter Φ g (ogaProxSigma ν τ0 σ0)
        (ogaProxTau ν τ0 σ0) (ogaProxTheta ν τ0 σ0) x0 y0)) ∧
    Bornology.IsBounded (Set.range (fun k : ℕ ↦ (xHat (k + 1), yHat (k + 1)))) ∧
    (∀ {k : ℕ}, 0 < k →
      -(6 / (ν * σ0 * (k : ℝ) ^ 2)) *
          ((1 / τ0) * ‖xHat k - x0‖ ^ 2 + (1 / σ0) * ‖yStar - y0‖ ^ 2) ≤
        (saddleObj Φ g (xHat k) (yHat k)).toReal - (saddleObj Φ g xStar yStar).toReal ∧
      (saddleObj Φ g (xHat k) (yHat k)).toReal - (saddleObj Φ g xStar yStar).toReal ≤
        (6 / (ν * σ0 * (k : ℝ) ^ 2)) *
          ((1 / τ0) * ‖xStar - x0‖ ^ 2 + (1 / σ0) * ‖yHat k - y0‖ ^ 2)) ∧
    ((fun k : ℕ ↦ (saddleObj Φ g (xHat (k + 1)) (yHat (k + 1))).toReal -
      (saddleObj Φ g xStar yStar).toReal) =O[atTop] (fun k : ℕ ↦ 1 / ((k + 1 : ℕ) : ℝ) ^ 2)) ∧
    Tendsto (fun k : ℕ ↦ (saddleObj Φ g (xHat (k + 1)) (yHat (k + 1))).toReal)
      atTop (𝓝 (saddleObj Φ g xStar yStar).toReal) ∧
    Tendsto (fun k : ℕ ↦ saddleObj Φ g (xHat (k + 1)) (yHat (k + 1)))
      atTop (𝓝 (saddleObj Φ g xStar yStar)) := by
  dsimp only
  have hν := hp.1
  have hschp := hp.2.1
  have hτ0 := hschp.2.2.2.2.1
  have hσ0 := hschp.2.2.2.2.2.1
  have hsch := ogaProx_schedule_pos_and_inv hν.le hτ0 hσ0
  have ht_nn : ∀ i, 0 ≤ ogaProxWeight (ogaProxTheta ν τ0 σ0) i := fun i ↦
    (ogaProxWeight_pos (fun j ↦ (hsch.1 j).1) i).le
  have ht0 : 0 < ogaProxWeight (ogaProxTheta ν τ0 σ0) 0 :=
    ogaProxWeight_pos (fun j ↦ (hsch.1 j).1) 0
  obtain ⟨hb_iter, hb_hat⟩ := theorem_convexstronglyconcave_bounded hc hp hsad hx0 hy0
  have hmem : ∀ k : ℕ,
      ergodicAvg (ogaProxWeight (ogaProxTheta ν τ0 σ0))
        (ogaProxX Φ g (ogaProxSigma ν τ0 σ0) (ogaProxTau ν τ0 σ0)
          (ogaProxTheta ν τ0 σ0) x0 y0) (k + 1) ∈ domPhiProj Φ ∧
      g (ergodicAvg (ogaProxWeight (ogaProxTheta ν τ0 σ0))
        (ogaProxY Φ g (ogaProxSigma ν τ0 σ0) (ogaProxTau ν τ0 σ0)
          (ogaProxTheta ν τ0 σ0) x0 y0) (k + 1)) ≠ ⊤ := fun k ↦
    ogaProx_ergodicAvg_mem_domains hc (ogaProxTheta ν τ0 σ0) hsch.2.2.1 hsch.2.1
      hx0 hy0 ht_nn ht0 (Nat.succ_pos k)
  have hr_lim : Tendsto (fun k : ℕ ↦ 6 / (ν * σ0 * ((k + 1 : ℕ) : ℝ) ^ 2)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun k : ℕ ↦ (1 / ((k : ℝ) + 1)) ^ 2) atTop (𝓝 ((0 : ℝ) ^ 2)) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.pow 2
    have h2 : (fun k : ℕ ↦ 6 / (ν * σ0 * ((k + 1 : ℕ) : ℝ) ^ 2)) =
        fun k : ℕ ↦ (6 / (ν * σ0)) * (1 / ((k : ℝ) + 1)) ^ 2 := by
      ext k
      have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
      push_cast
      field_simp [hν.ne', hσ0.ne', hk1]
    rw [h2]
    simpa [zero_pow two_ne_zero] using h1.const_mul (6 / (ν * σ0))
  obtain ⟨hbigO_r, htend_real, htend_ereal⟩ := isBigO_and_tendsto_of_two_sided hc hsad hmem hb_hat
    (a := 1 / τ0) (b := 1 / σ0) (by positivity) (by positivity)
    (r := fun n : ℕ ↦ 6 / (ν * σ0 * (n : ℝ) ^ 2)) (fun k ↦ by positivity) hr_lim
    (fun k ↦ theorem_convexstronglyconcave_bound hc hp hsad hx0 hy0 (Nat.succ_pos k))
  have hbigO : (fun k : ℕ ↦ (saddleObj Φ g
      (ergodicAvg (ogaProxWeight (ogaProxTheta ν τ0 σ0))
        (ogaProxX Φ g (ogaProxSigma ν τ0 σ0) (ogaProxTau ν τ0 σ0)
          (ogaProxTheta ν τ0 σ0) x0 y0) (k + 1))
      (ergodicAvg (ogaProxWeight (ogaProxTheta ν τ0 σ0))
        (ogaProxY Φ g (ogaProxSigma ν τ0 σ0) (ogaProxTau ν τ0 σ0)
          (ogaProxTheta ν τ0 σ0) x0 y0) (k + 1))).toReal -
      (saddleObj Φ g xStar yStar).toReal) =O[atTop] (fun k : ℕ ↦ 1 / ((k + 1 : ℕ) : ℝ) ^ 2) := by
    refine hbigO_r.trans ?_
    rw [Asymptotics.isBigO_iff]
    refine ⟨6 / (ν * σ0), Filter.Eventually.of_forall fun k ↦ ?_⟩
    have hnn1 : 0 ≤ 6 / (ν * σ0 * ((k + 1 : ℕ) : ℝ) ^ 2) := by positivity
    have hnn2 : 0 ≤ 1 / ((k + 1 : ℕ) : ℝ) ^ 2 := by positivity
    rw [Real.norm_of_nonneg hnn1, Real.norm_of_nonneg hnn2]
    calc 6 / (ν * σ0 * ((k + 1 : ℕ) : ℝ) ^ 2)
        = (6 / (ν * σ0)) * (1 / ((k + 1 : ℕ) : ℝ) ^ 2) := by ring
      _ ≤ (6 / (ν * σ0)) * (1 / ((k + 1 : ℕ) : ℝ) ^ 2) := le_rfl
  exact ⟨hb_iter, hb_hat, fun hk ↦ theorem_convexstronglyconcave_bound hc hp hsad hx0 hy0 hk,
    hbigO, htend_real, htend_ereal⟩

/-! ### 5. Section 3.1 errata counterexamples -/

/-- **Erratum 1 (Assumption 1(iii), line 652)**: on `ℝ × ℝ`, `Φ(x, y) := (1 / 2) y^2` with
`g(y) := 0` is convex in `y` (as printed) rather than concave, and admits no global saddle
point on `ℝ × ℝ`. -/
theorem errata_assumption_convex_y_not_saddle :
    let Φ : ℝ → ℝ → EReal := fun _ y ↦ (((1 / 2 : ℝ) * y ^ 2 : ℝ) : EReal);
    let g : ℝ → EReal := fun _ ↦ (0 : EReal);
    (∀ x : ℝ, ConvexOn ℝ Set.univ (fun y ↦ (Φ x y).toReal)) ∧
    (∀ xStar yStar : ℝ, ¬ IsSaddlePointOn Set.univ Set.univ (saddleObj Φ g) xStar yStar) := by
  dsimp only
  refine ⟨fun _ ↦ ⟨convex_univ, fun y _ z _ a b ha hb hab ↦ ?_⟩, fun xStar yStar hsad ↦ ?_⟩
  · simp only [EReal.toReal_coe, smul_eq_mul]
    have hdiff : a * y ^ 2 + b * z ^ 2 - (a * y + b * z) ^ 2 = a * b * (y - z) ^ 2 := by
      conv_lhs => rw [← mul_one (a * y ^ 2), ← mul_one (b * z ^ 2), ← hab]
      ring
    nlinarith [sq_nonneg (y - z), mul_nonneg ha hb]
  · rw [isSaddlePointOn_univ_iff_forall_le] at hsad
    have hle := (hsad xStar (|yStar| + 1)).1
    rw [saddleObj_def, saddleObj_def] at hle
    simp only [sub_zero, EReal.coe_le_coe_iff] at hle
    have hsq : yStar ^ 2 ≤ |yStar| ^ 2 := by rw [sq_abs]
    have hpos : 0 ≤ |yStar| := abs_nonneg yStar
    nlinarith

/-- **Erratum 2 (Fact 3.2(vi), line 814)**: the admissible
parameter tuple `(ν = 0, L_yx = 0, L_yy = 0, c_α = 1, τ_0 = 1, σ_0 = 1/2)` satisfies
`ogaProxDelta = 1` whereas `ogaProxSigma = 1/2`, confirming that Fact 3.2(vi) requires the
margin constant `δ` rather than `σ`. -/
theorem errata_fact_preliminaries_bc_sigma_ne_delta :
    IsOGAProxScheduleParams 0 0 0 1 1 (1 / 2) ∧
    ogaProxDelta 0 0 1 1 (1 / 2) = 1 ∧
    ogaProxSigma 0 1 (1 / 2) 0 = 1 / 2 ∧
    ogaProxSigma 0 1 (1 / 2) 0 ≠ ogaProxDelta 0 0 1 1 (1 / 2) := by
  rw [isOGAProxScheduleParams_def, ogaProxDelta_def]
  norm_num

/-- **Erratum 2b (Fact 3.2(vi), line 814)**: on `ℝ × ℝ` with
`Φ(x, y) := x * y`, `g(y) := 0`, `(ν, L_yx, L_yy, c_α, τ_0, σ_0) = (0, 1, 0, 2, 1/4, 3/2)`,
`(x^0, y^0) = (1, 1)`, and `k = 0`, all standing hypotheses of Fact 3.2 and Assumption 1 hold,
`(y^1, x^1) = (5/2, 3/8)`, `c_0 = 37/64`, and the printed RHS with `σ_0` equals `147/64`,
refuting the printed inequality `c_k ≥ σ ((1/(2 τ_k)) ‖x^{k+1} - x^k‖^2 +
(1/(2 σ_k)) ‖y^{k+1} - y^k‖^2)`. -/
theorem errata_fact_preliminaries_bc_printed_ineq_false :
    let Φ : ℝ → ℝ → EReal := fun x y ↦ ((x * y : ℝ) : EReal);
    let g : ℝ → EReal := fun _ ↦ (0 : EReal);
    let θ := ogaProxTheta 0 (1 / 4) (3 / 2);
    let τ := ogaProxTau 0 (1 / 4) (3 / 2);
    let σ := ogaProxSigma 0 (1 / 4) (3 / 2);
    let α := ogaProxAlpha 0 2 (1 / 4) (3 / 2);
    let xSeq := ogaProxX Φ g σ τ θ 1 1;
    let ySeq := ogaProxY Φ g σ τ θ 1 1;
    let printedRHS :=
      σ 0 * ((1 / (2 * τ 0)) * ‖xSeq 1 - xSeq 0‖ ^ 2 +
        (1 / (2 * σ 0)) * ‖ySeq 1 - ySeq 0‖ ^ 2);
    IsOGAProxCoupling Φ g 0 1 0 ∧
    IsOGAProxScheduleParams 0 1 0 2 (1 / 4) (3 / 2) ∧
    (1 : ℝ) ∈ domPhiProj Φ ∧
    g 1 ≠ ⊤ ∧
    ySeq 1 = 5 / 2 ∧
    xSeq 1 = 3 / 8 ∧
    ogaProxC Φ g 1 0 σ τ θ α 1 1 0 = 37 / 64 ∧
    printedRHS = 147 / 64 ∧
    ¬ (printedRHS ≤ ogaProxC Φ g 1 0 σ τ θ α 1 1 0) := by
  dsimp only
  set Φ : ℝ → ℝ → EReal := fun x y ↦ ((x * y : ℝ) : EReal)
  set g : ℝ → EReal := fun _ ↦ (0 : EReal)
  set θ := ogaProxTheta 0 (1 / 4) (3 / 2)
  set τ := ogaProxTau 0 (1 / 4) (3 / 2)
  set σ := ogaProxSigma 0 (1 / 4) (3 / 2)
  set α := ogaProxAlpha 0 2 (1 / 4) (3 / 2)
  have hd : ∀ x y : ℝ, HasGradientAt (fun z : ℝ ↦ (Φ x z).toReal) x y := by
    intro x y
    have hfun : (fun z : ℝ ↦ (Φ x z).toReal) = fun z : ℝ ↦ x * z := by
      ext z; dsimp only [Φ]; exact EReal.toReal_coe (x * z)
    rw [hfun, hasGradientAt_iff_hasFDerivAt]
    refine ((hasFDerivAt_id y).const_mul x).congr_fderiv ?_
    ext; simp [mul_comm]
  have hgrad : ∀ x y : ℝ, gradYPhi Φ x y = x := fun x y ↦ (hd x y).gradient
  have hdom : domPhiProj Φ = Set.univ := by
    ext x; exact ⟨fun _ ↦ Set.mem_univ x, fun _ ↦ ⟨0, EReal.coe_ne_top _⟩⟩
  have hc : IsOGAProxCoupling Φ g 0 1 0 := by
    refine ⟨fun _ _ ↦ EReal.coe_ne_bot _, ⟨(0, 0), EReal.coe_ne_top _⟩,
      le_rfl, zero_le_one, le_rfl,
      TauCeti.isProper_iff.2 ⟨fun _ ↦ EReal.coe_ne_bot 0, 0, EReal.coe_ne_top 0⟩,
      lowerSemicontinuous_const, ?_,
      fun _ _ ↦ TauCeti.isProper_iff.2 ⟨fun _ ↦ EReal.coe_ne_bot _, 0, EReal.coe_ne_top _⟩,
      ?_, fun y _ ↦ (EReal.continuous_coe_iff.2 (by fun_prop)).lowerSemicontinuous,
      hdom ▸ isClosed_univ, fun _ _ _ ↦ EReal.coe_ne_top _, ?_,
      fun x _ y ↦ (hd x y).differentiableAt, fun x x' _ _ y y' _ _ ↦ by simp [hgrad]⟩
    · rw [VariationalAnalysis.isStronglyConvexWith_zero_iff]
      intro p hp q hq a b ha hb hab
      simp only [Set.mem_ofPred_eq, g, ← EReal.coe_zero, EReal.coe_le_coe_iff,
        Prod.snd_add, Prod.smul_snd, smul_eq_mul] at hp hq ⊢
      nlinarith
    · intro y _ p hp q hq a b ha hb hab
      simp only [Set.mem_ofPred_eq, Φ, EReal.coe_le_coe_iff,
        Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at hp hq ⊢
      nlinarith [show (a * p.1 + b * q.1) * y = a * (p.1 * y) + b * (q.1 * y) by ring]
    · refine fun x _ ↦ ⟨convex_univ, fun y _ z _ a b ha hb hab ↦ ?_⟩
      simp only [Φ, EReal.toReal_coe, smul_eq_mul]
      linarith [show a * (x * y) + b * (x * z) = x * (a * y + b * z) by ring]
  have hp : IsOGAProxScheduleParams 0 1 0 2 (1 / 4) (3 / 2) := by
    rw [isOGAProxScheduleParams_def]; norm_num
  have hsch := ogaProx_schedule_pos_and_inv hp.1 hp.2.2.2.2.1 hp.2.2.2.2.2.1
  have hy1_eq : ogaProxY Φ g σ τ θ 1 1 1 = 5 / 2 := by
    rw [ogaProxY_succ_of_nonneg Φ g _ _ 1 1 (hsch.2.2.1 0).le]
    have hsig0 : (0 : ℝ≥0) < ⟨σ 0, (hsch.2.2.1 0).le⟩ := hsch.2.2.1 0
    rw [(TauCeti.proximalMap_eq_self_iff_forall_le hc.g_proper hc.g_convex_epigraph
      hc.g_lsc hsig0 _).2 (fun _ ↦ le_rfl)]
    simp only [ogaProxY_zero, ogaProxX_zero, prevIdx_zero, hgrad, θ,
      ogaProxSigma_zero, ogaProxTheta_zero, smul_eq_mul]
    norm_num
  have hx1_eq : ogaProxX Φ g σ τ θ 1 1 1 = 3 / 8 := by
    rw [ogaProxX_succ_of_nonneg Φ g _ _ 1 1 (hsch.2.1 0).le]
    let τ0_nn : ℝ≥0 := ⟨τ 0, (hsch.2.1 0).le⟩
    rw [hc.proximalMap_saddleObj_eq (EReal.coe_ne_top _) τ0_nn, hy1_eq, ogaProxX_zero]
    have htau0 : (0 : ℝ≥0) < τ0_nn := hsch.2.1 0
    have htau0_val : (τ0_nn : ℝ) = 1 / 4 := ogaProxTau_zero 0 (1 / 4) (3 / 2)
    have hy52 : g (5 / 2) ≠ ⊤ := EReal.coe_ne_top _
    have hmem := TauCeti.proximalMap_mem_moreauYosidaResolvent
      (hc.phi_x_proper (y := (5 / 2 : ℝ)) hy52) (hc.phi_x_convex (y := (5 / 2 : ℝ)) hy52)
      (hc.phi_x_lsc (y := (5 / 2 : ℝ)) hy52) htau0 1
    set x1 := TauCeti.proximalMap (fun x : ℝ ↦ Φ x (5 / 2)) τ0_nn 1
    have hle := (TauCeti.mem_moreauYosidaResolvent_iff.1 hmem).2 (3 / 8)
      (edist_ne_top 1 (3 / 8))
    simp only [Φ, TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div htau0, ← EReal.coe_add,
      EReal.coe_le_coe_iff, Real.dist_eq, sq_abs, htau0_val] at hle
    have hid : x1 * (5 / 2) + (1 - x1) ^ 2 / (2 * (1 / 4)) -
        ((3 / 8) * (5 / 2) + (1 - 3 / 8) ^ 2 / (2 * (1 / 4))) =
        2 * (x1 - 3 / 8) ^ 2 := by ring
    have hsq : (x1 - 3 / 8) ^ 2 ≤ 0 := by linarith
    nlinarith
  have hc_val : ogaProxC Φ g 1 0 σ τ θ α 1 1 0 = 37 / 64 := by
    rw [ogaProxC_def]
    simp only [hx1_eq, hy1_eq, ogaProxX_zero, ogaProxY_zero, α, τ, σ, θ, ogaProxAlpha_succ,
      ogaProxAlpha_zero, ogaProxTau_zero, ogaProxSigma_zero, ogaProxTheta_zero,
      Real.norm_eq_abs, sq_abs]
    norm_num
  have hrhs_val : σ 0 * ((1 / (2 * τ 0)) * ‖ogaProxX Φ g σ τ θ 1 1 1 -
      ogaProxX Φ g σ τ θ 1 1 0‖ ^ 2 + (1 / (2 * σ 0)) *
      ‖ogaProxY Φ g σ τ θ 1 1 1 - ogaProxY Φ g σ τ θ 1 1 0‖ ^ 2) = 147 / 64 := by
    simp only [hx1_eq, hy1_eq, ogaProxX_zero, ogaProxY_zero, τ, σ, ogaProxTau_zero,
      ogaProxSigma_zero, Real.norm_eq_abs, sq_abs]
    norm_num
  refine ⟨hc, hp, hdom ▸ Set.mem_univ _, EReal.coe_ne_top _, hy1_eq, hx1_eq, hc_val, hrhs_val, ?_⟩
  rw [hc_val, hrhs_val]
  norm_num

/-- **Erratum 3 (Theorem 3.5(ii),
lines 1067–1069 and 1170–1172)**: on `ℝ × ℝ` with `Φ(x, y) := 0`, `g(y) := (1 / 2) y^2`,
`(ν, L_yx, L_yy, c_α, τ_0, σ_0) = (1, 0, 0, 1, 1, 1)`, `(x^0, y^0) = (0, 1)`,
`(x^*, y^*) = (0, 0)`, and `k = 1`, all hypotheses of Theorem 3.5 hold, the ergodic iterate
is `(x̂_1, ŷ_1) = (0, 1 / 2)` with `f(x̂_1, ŷ_1) - f(x^*, y^*) = -1 / 8`, whereas the paper's
printed LHS `-(6 / (ν σ_0 1^2)) ((1 / τ_0) ‖x̂_1 - x^0‖^2 - (1 / σ_0) ‖y^* - y^0‖^2)` equals
`6 > -1 / 8`. -/
theorem errata_theorem_convexstronglyconcave_minus_sign :
    let Φ : ℝ → ℝ → EReal := fun _ _ ↦ (0 : EReal);
    let g : ℝ → EReal := fun y ↦ (((1 / 2 : ℝ) * y ^ 2 : ℝ) : EReal);
    let θ := ogaProxTheta 1 1 1;
    let τ := ogaProxTau 1 1 1;
    let σ := ogaProxSigma 1 1 1;
    let t := ogaProxWeight θ;
    let xHat := ergodicAvg t (ogaProxX Φ g σ τ θ 0 1);
    let yHat := ergodicAvg t (ogaProxY Φ g σ τ θ 0 1);
    IsOGAProxCoupling Φ g 1 0 0 ∧
    IsOGAProxConvexStronglyConcaveParams 1 0 0 1 1 1 ∧
    IsSaddlePointOn Set.univ Set.univ (saddleObj Φ g) 0 0 ∧
    (0 : ℝ) ∈ domPhiProj Φ ∧
    g 1 ≠ ⊤ ∧
    xHat 1 = 0 ∧
    yHat 1 = 1 / 2 ∧
    (saddleObj Φ g (xHat 1) (yHat 1)).toReal - (saddleObj Φ g 0 0).toReal = -(1 / 8) ∧
    -(6 / ((1 : ℝ) * 1 * (1 : ℝ) ^ 2)) *
        ((1 / (1 : ℝ)) * ‖xHat 1 - 0‖ ^ 2 - (1 / (1 : ℝ)) * ‖(0 : ℝ) - 1‖ ^ 2) = 6 ∧
    (saddleObj Φ g (xHat 1) (yHat 1)).toReal - (saddleObj Φ g 0 0).toReal <
      -(6 / ((1 : ℝ) * 1 * (1 : ℝ) ^ 2)) *
        ((1 / (1 : ℝ)) * ‖xHat 1 - 0‖ ^ 2 - (1 / (1 : ℝ)) * ‖(0 : ℝ) - 1‖ ^ 2) := by
  dsimp only
  set Φ : ℝ → ℝ → EReal := fun _ _ ↦ (0 : EReal)
  set g : ℝ → EReal := fun y ↦ (((1 / 2 : ℝ) * y ^ 2 : ℝ) : EReal)
  have hg_eq : g = fun y : ℝ ↦ ((‖y‖ ^ 2 / 2 : ℝ) : EReal) := by
    ext y; dsimp only [g]; rw [Real.norm_eq_abs, sq_abs]; congr 1; ring
  have hgrad0 : ∀ x y : ℝ, gradYPhi Φ x y = 0 := by
    intro x y
    have hfun : (fun z : ℝ ↦ (Φ x z).toReal) = Function.const ℝ (0 : ℝ) := rfl
    rw [gradYPhi_def, hfun, gradient_const]
  have hphi_prop : ∀ x : ℝ, TauCeti.IsProper (fun u : ℝ ↦ Φ u x) := fun _ ↦
    TauCeti.isProper_iff.2 ⟨fun _ ↦ EReal.coe_ne_bot 0, 0, EReal.coe_ne_top 0⟩
  have hphi_conv : ∀ x : ℝ, Convex ℝ {p : ℝ × ℝ | Φ p.1 x ≤ (p.2 : EReal)} := by
    intro _ p hp q hq a b ha hb hab
    simp only [Set.mem_ofPred_eq, Prod.snd_add, Prod.smul_snd, smul_eq_mul, Φ, ← EReal.coe_zero,
      EReal.coe_le_coe_iff] at hp hq ⊢
    nlinarith
  have hc : IsOGAProxCoupling Φ g 1 0 0 := by
    refine ⟨fun _ _ ↦ EReal.coe_ne_bot 0, ⟨(0, 0), EReal.coe_ne_top 0⟩,
      zero_le_one, le_rfl, le_rfl, ?_, ?_, ?_, fun _ _ ↦ hphi_prop 0,
      fun _ _ ↦ hphi_conv 0, fun _ _ ↦ lowerSemicontinuous_const, ?_,
      fun _ _ _ ↦ EReal.coe_ne_top 0, fun _ _ ↦ concaveOn_const (0 : ℝ) convex_univ,
      fun _ _ ↦ differentiable_const (0 : ℝ), fun x x' _ _ y y' _ _ ↦ by simp [hgrad0]⟩
    · rw [hg_eq]; exact TauCeti.isProper_half_norm_sq
    · rw [hg_eq]; exact TauCeti.lowerSemicontinuous_half_norm_sq
    · intro p hp q hq a b ha hb hab
      simp only [Set.mem_ofPred_eq, Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd,
        smul_eq_mul, g, Real.norm_eq_abs, sq_abs] at hp hq ⊢
      have hp0 : (0 : ℝ) ≤ p.2 := by
        rw [← EReal.coe_le_coe_iff]; convert hp using 1; rw [← EReal.coe_sub]; congr 1; ring
      have hq0 : (0 : ℝ) ≤ q.2 := by
        rw [← EReal.coe_le_coe_iff]; convert hq using 1; rw [← EReal.coe_sub]; congr 1; ring
      have hsum0 : (0 : EReal) ≤ ((a * p.2 + b * q.2 : ℝ) : EReal) :=
        EReal.coe_le_coe_iff.2 (by nlinarith)
      convert hsum0 using 1
      rw [← EReal.coe_sub]; congr 1; ring
    · have : domPhiProj Φ = Set.univ := by
        ext x; rw [domPhiProj_def]; simp [Φ]
      rw [this]; exact isClosed_univ
  have hp : IsOGAProxConvexStronglyConcaveParams 1 0 0 1 1 1 := by
    rw [isOGAProxConvexStronglyConcaveParams_def, isOGAProxScheduleParams_def]
    refine ⟨zero_lt_one, by norm_num, ?_⟩
    have : 0 ≤ Real.sqrt 13 := Real.sqrt_nonneg 13
    linarith
  have hsad : IsSaddlePointOn Set.univ Set.univ (saddleObj Φ g) 0 0 := by
    rw [isSaddlePointOn_univ_iff_forall_le]
    intro x y
    rw [saddleObj_def, saddleObj_def, saddleObj_def]
    simp only [Φ, g, zero_pow two_ne_zero, mul_zero, EReal.coe_zero, zero_sub, ← EReal.coe_neg]
    exact ⟨EReal.coe_le_coe_iff.2 (by nlinarith [sq_nonneg y]), le_rfl⟩
  have hy1_eq : ogaProxY Φ g (ogaProxSigma 1 1 1) (ogaProxTau 1 1 1)
      (ogaProxTheta 1 1 1) 0 1 1 = 1 / 2 := by
    rw [ogaProxY_succ_of_nonneg Φ g _ _ 0 1 (by simp)]
    simp only [ogaProxY_zero, ogaProxX_zero, prevIdx_zero, hgrad0,
      smul_zero, sub_self, add_zero, hg_eq]
    have hnn : (⟨ogaProxSigma 1 1 1 0, (by simp : (0 : ℝ) ≤ ogaProxSigma 1 1 1 0)⟩ : ℝ≥0) = 1 :=
      Subtype.ext (ogaProxSigma_zero 1 1 1)
    have hcongr : TauCeti.proximalMap (fun y : ℝ ↦ ((‖y‖ ^ 2 / 2 : ℝ) : EReal))
        ⟨ogaProxSigma 1 1 1 0, (by simp : (0 : ℝ) ≤ ogaProxSigma 1 1 1 0)⟩ (1 : ℝ) =
        TauCeti.proximalMap (fun y : ℝ ↦ ((‖y‖ ^ 2 / 2 : ℝ) : EReal)) (1 : ℝ≥0) (1 : ℝ) :=
      congrArg (fun t : ℝ≥0 ↦
        TauCeti.proximalMap (fun y : ℝ ↦ ((‖y‖ ^ 2 / 2 : ℝ) : EReal)) t (1 : ℝ)) hnn
    rw [hcongr, TauCeti.proximalMap_half_norm_sq]
    norm_num
  have hx1_eq : ogaProxX Φ g (ogaProxSigma 1 1 1) (ogaProxTau 1 1 1)
      (ogaProxTheta 1 1 1) 0 1 1 = 0 := by
    rw [ogaProxX_succ_of_nonneg Φ g _ _ 0 1 (by simp)]
    have hg1 : g (ogaProxY Φ g (ogaProxSigma 1 1 1) (ogaProxTau 1 1 1)
        (ogaProxTheta 1 1 1) 0 1 1) ≠ ⊤ := by
      rw [hy1_eq]; exact EReal.coe_ne_top _
    rw [hc.proximalMap_saddleObj_eq hg1
      ⟨ogaProxTau 1 1 1 0, (by simp : (0 : ℝ) ≤ ogaProxTau 1 1 1 0)⟩]
    simp only [ogaProxX_zero]
    have htau0_pos : (0 : ℝ≥0) <
        ⟨ogaProxTau 1 1 1 0, (by simp : (0 : ℝ) ≤ ogaProxTau 1 1 1 0)⟩ := by
      change (0 : ℝ) < ogaProxTau 1 1 1 0; simp
    exact (TauCeti.proximalMap_eq_self_iff_forall_le (hphi_prop 0) (hphi_conv 0)
      lowerSemicontinuous_const htau0_pos 0).2 (fun _ ↦ le_rfl)
  have ht0_ne : ogaProxWeight (ogaProxTheta 1 1 1) 0 ≠ 0 := by
    rw [ogaProxWeight_zero (by simp)]; exact one_ne_zero
  have hxHat1 : ergodicAvg (ogaProxWeight (ogaProxTheta 1 1 1))
      (ogaProxX Φ g (ogaProxSigma 1 1 1) (ogaProxTau 1 1 1) (ogaProxTheta 1 1 1) 0 1) 1 = 0 := by
    rw [ergodicAvg_one ht0_ne, hx1_eq]
  have hyHat1 : ergodicAvg (ogaProxWeight (ogaProxTheta 1 1 1))
      (ogaProxY Φ g (ogaProxSigma 1 1 1) (ogaProxTau 1 1 1)
        (ogaProxTheta 1 1 1) 0 1) 1 = 1 / 2 := by
    rw [ergodicAvg_one ht0_ne, hy1_eq]
  have hgap_val : (saddleObj Φ g
      (ergodicAvg (ogaProxWeight (ogaProxTheta 1 1 1))
        (ogaProxX Φ g (ogaProxSigma 1 1 1) (ogaProxTau 1 1 1) (ogaProxTheta 1 1 1) 0 1) 1)
      (ergodicAvg (ogaProxWeight (ogaProxTheta 1 1 1))
        (ogaProxY Φ g (ogaProxSigma 1 1 1) (ogaProxTau 1 1 1) (ogaProxTheta 1 1 1) 0 1) 1)).toReal -
      (saddleObj Φ g 0 0).toReal = -(1 / 8) := by
    rw [hxHat1, hyHat1, saddleObj_def, saddleObj_def]
    dsimp only [Φ, g]
    rw [← EReal.coe_zero, ← EReal.coe_sub, EReal.toReal_coe, ← EReal.coe_sub, EReal.toReal_coe]
    norm_num
  have hlhs_val : -(6 / ((1 : ℝ) * 1 * (1 : ℝ) ^ 2)) *
      ((1 / (1 : ℝ)) *
        ‖ergodicAvg (ogaProxWeight (ogaProxTheta 1 1 1))
          (ogaProxX Φ g (ogaProxSigma 1 1 1) (ogaProxTau 1 1 1)
            (ogaProxTheta 1 1 1) 0 1) 1 - 0‖ ^ 2 -
        (1 / (1 : ℝ)) * ‖(0 : ℝ) - 1‖ ^ 2) = 6 := by
    rw [hxHat1]
    norm_num
  have hx0_mem : (0 : ℝ) ∈ domPhiProj Φ := by
    rw [domPhiProj_def]; exact ⟨0, EReal.coe_ne_top 0⟩
  have hy0_ne : g 1 ≠ ⊤ := EReal.coe_ne_top _
  refine ⟨hc, hp, hsad, hx0_mem, hy0_ne, hxHat1, hyHat1, hgap_val, hlhs_val, ?_⟩
  linarith

end Papers.arxiv_2310_20146
