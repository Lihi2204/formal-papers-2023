module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefano Cipolla, Jacek Gondzio, Filippo
   Zanetti, "A regularized Interior Point Method for sparse Optimal Transport on Graphs",
   arXiv:2307.05186, https://arxiv.org/abs/2307.05186v1. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2307_05186.Convergence
public import Papers.arxiv_2307_05186.NewtonBounds

/-!
# Polynomial Stepsize and Iteration Complexity of the Proximal-Stabilized Interior Point Method

Second half of Section 3.1 (`Polynomial Complexity`, lines 709–711 and 875–929) of
`arXiv:2307.05186v1`:

1. **Polynomial quadratic cross-term bounds (Corollary,
   eq. )**: dimension-independent constant
   `polyQuadConst` ($C_7 = (1 + \bar\gamma) C_{\Delta x} C_{\Delta s}$, depending solely on
   `‖A‖`, `‖Aᵀ‖` and algorithm parameters, never on `Fintype.card n`), proving
   `poly_quad_deltas_bound` (uniform coordinatewise and inner-product quadratic bounds of order
   `C₇ * n² * μ`).
2. **Polynomial stepsize lower bound (Theorem 4)**: explicit stepsize threshold `polyMinStepsize`
   ($\tilde\alpha$) and `n`-independent constant `polyStepsizeConst` ($C_8$), proving
   `polyStepsizeConst_pos`, `polyStepsizeConst_div_sq_le_polyMinStepsize`
   ($C_8 n^{-2} \le \tilde\alpha$), `poly_stepsize_preserves_nbhd` (for every
   `α ∈ [0, polyMinStepsize]`, the stepped iterate stays strictly positive in `InInfeasibleNbhd`
   and achieves the Armijo complementarity reduction `(1 - (1 - σBar) * α) * (x ⬝ᵥ s)`),
   `IsIPMIterateSeq.poly_newton_direction_bound`, and `IsIPMIterateSeq.polyMinStepsize_le`
   (`α j ≥ polyMinStepsize ... ≥ C₈ n⁻²` for all `j`).
3. **Polynomial iteration complexity `O(n² ln(1/ε))` (Theorem 5)**: geometric decay
   `poly_complexity_geometric_decay`, explicit iteration complexity bound
   `poly_iteration_complexity`, and end-to-end complexity for any PS-IPM iterate sequence
   `psipm_poly_iteration_complexity`, including simultaneous primal and dual residual bounds.

## Main declarations

- Quadratic cross-term bounds:
  `Papers.arxiv_2307_05186.polyQuadConst`,
  `Papers.arxiv_2307_05186.polyQuadConst_pos`,
  `Papers.arxiv_2307_05186.poly_quad_deltas_bound`.
- Polynomial stepsize bounds:
  `Papers.arxiv_2307_05186.polyMinStepsize`,
  `Papers.arxiv_2307_05186.polyStepsizeConst`,
  `Papers.arxiv_2307_05186.polyStepsizeConst_pos`,
  `Papers.arxiv_2307_05186.polyStepsizeConst_div_sq_le_polyMinStepsize`,
  `Papers.arxiv_2307_05186.polyMinStepsize_pos`,
  `Papers.arxiv_2307_05186.poly_stepsize_preserves_nbhd`,
  `Papers.arxiv_2307_05186.IsIPMIterateSeq.poly_newton_direction_bound`,
  `Papers.arxiv_2307_05186.IsIPMIterateSeq.polyMinStepsize_le`.
- Polynomial iteration complexity:
  `Papers.arxiv_2307_05186.poly_complexity_geometric_decay`,
  `Papers.arxiv_2307_05186.poly_iteration_complexity`,
  `Papers.arxiv_2307_05186.psipm_poly_iteration_complexity`.

## Source correspondence

Corresponds to `arXiv:2307.05186v1`, Section 3.1 (`Polynomial Complexity`, lines 709–711,
875–929):
- Theorem 3 along sequences:
  `IsIPMIterateSeq.poly_newton_direction_bound`.
- Corollary (lines 877–886, ): `polyQuadConst`,
  `polyQuadConst_pos`, `poly_quad_deltas_bound`.
- Theorem 4 (lines 890–915): `polyMinStepsize`, `polyStepsizeConst`, `polyStepsizeConst_pos`,
  `polyStepsizeConst_div_sq_le_polyMinStepsize`, `polyMinStepsize_pos`,
  `poly_stepsize_preserves_nbhd`, `IsIPMIterateSeq.polyMinStepsize_le`.
- Theorem 5 (lines 920–928) and Section 3.1 opening remark (line 710):
  `poly_complexity_geometric_decay`, `poly_iteration_complexity`,
  `psipm_poly_iteration_complexity`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2307_05186

open Optimization.InteriorPoint

/-! ### 1. Polynomial Quadratic Cross-Term Bounds (Corollary) -/

section PolynomialQuadBounds

variable {m n : Type*}

/-- Dimension-independent quadratic cross-term constant `C_7 = (1 + γBar) * C_{Δx} * C_{Δs}` for
eq.  (`arXiv:2307.05186v1`, lines 877–886). -/
noncomputable def polyQuadConst (nA nAT ρ δ γBar γUnder γP γD σ cInexact μ₀ : ℝ) : ℝ :=
  (1 + γBar) *
    polyDxConst nA nAT ρ δ γBar γUnder γP γD σ cInexact μ₀ *
    polyDsConst nA nAT ρ δ γBar γUnder γP γD σ cInexact μ₀

/-- Definitional unfolding of `polyQuadConst`. -/
theorem polyQuadConst_def (nA nAT ρ δ γBar γUnder γP γD σ cInexact μ₀ : ℝ) :
    polyQuadConst nA nAT ρ δ γBar γUnder γP γD σ cInexact μ₀ =
      (1 + γBar) *
        polyDxConst nA nAT ρ δ γBar γUnder γP γD σ cInexact μ₀ *
        polyDsConst nA nAT ρ δ γBar γUnder γP γD σ cInexact μ₀ := rfl

/-- `polyQuadConst` is strictly positive under standard PS-IPM parameter hypotheses. -/
theorem polyQuadConst_pos {nA nAT ρ δ γBar γUnder γP γD σ cInexact μ₀ : ℝ}
    (hnA : 0 ≤ nA) (hnAT : 0 ≤ nAT) (hρ : 0 < ρ) (hδ : 0 < δ)
    (hγBar : 1 < γBar) (hγUnder : 0 < γUnder) (hγP : 0 < γP) (hγD : 0 < γD)
    (hσ : 0 < σ) (hc : 0 ≤ cInexact) (hμ₀ : 0 < μ₀) :
    0 < polyQuadConst nA nAT ρ δ γBar γUnder γP γD σ cInexact μ₀ := by
  rw [polyQuadConst_def]
  exact mul_pos (mul_pos (by linarith)
    (polyDxConst_pos hnA hnAT hρ hδ hγBar hγUnder hγP hγD hσ hc hμ₀))
    (polyDsConst_pos hnA hnAT hρ hδ hγBar hγUnder hγP hγD hσ hc hμ₀)

private theorem abs_dotProduct_le_vecNorm_mul_quad [Fintype n] (u v : n → ℝ) :
    |u ⬝ᵥ v| ≤ vecNorm u * vecNorm v := by
  have hcs : ∀ a b : n → ℝ, a ⬝ᵥ b ≤ vecNorm a * vecNorm b := fun a b ↦ by
    simpa only [dotProduct, vecNorm_def, sq] using Real.sum_mul_le_sqrt_mul_sqrt Finset.univ a b
  rw [abs_le]
  refine ⟨?_, hcs u v⟩
  have h := hcs (-u) v
  rw [neg_dotProduct, vecNorm_neg] at h
  linarith

private theorem abs_apply_le_vecNorm [Fintype n] (v : n → ℝ) (i : n) :
    |v i| ≤ vecNorm v := by
  have hsq : |v i| ^ 2 ≤ vecNorm v ^ 2 := by
    rw [sq_abs, vecNorm_sq, dotProduct, sq (v i)]
    exact Finset.single_le_sum (fun j _ ↦ mul_self_nonneg (v j)) (Finset.mem_univ i)
  exact le_of_sq_le_sq hsq (vecNorm_nonneg v)

/-- **Corollary** (`arXiv:2307.05186v1`,
lines 877–886): uniform quadratic cross-term bounds of order `C₇ * n² * μ` with `n`-independent
`C₇ = polyQuadConst`. -/
theorem poly_quad_deltas_bound [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    [Nonempty n]
    {A : Matrix m n ℝ} {b : m → ℝ} {c : n → ℝ} {ρ δ : ℝ} {xk : n → ℝ} {yk : m → ℝ}
    {γBar γUnder γP γD σ cInexact μ₀ : ℝ} {x : n → ℝ} {y : m → ℝ} {s : n → ℝ}
    {ζ : m → ℝ} {dx : n → ℝ} {dy : m → ℝ} {ds : n → ℝ}
    (hρ : 0 < ρ) (hδ : 0 < δ) (hγBar : 1 < γBar) (hγUnder : 0 < γUnder) (hγUnder1 : γUnder < 1)
    (hγP : 0 < γP) (hγD : 0 < γD) (hσ : 0 < σ) (hc : 0 ≤ cInexact) (hμ₀ : 0 < μ₀)
    (hnbhd : InInfeasibleNbhd A b c ρ δ xk yk γBar γUnder γP γD x y s)
    (hμle : compMeasure x s ≤ μ₀)
    (hstep : IsInexactNewtonStep A b c ρ δ xk yk x y s σ ζ dx dy ds)
    (hζ : vecNorm ζ ≤ cInexact * (x ⬝ᵥ s)) :
    let C7 := polyQuadConst ‖A.toEuclideanLin.toContinuousLinearMap‖
      ‖Aᵀ.toEuclideanLin.toContinuousLinearMap‖ ρ δ γBar γUnder γP γD σ cInexact μ₀
    let nR := (Fintype.card n : ℝ)
    (∀ i, |dx i * ds i - γUnder * (dx ⬝ᵥ ds) / nR| ≤ C7 * nR ^ 2 * compMeasure x s) ∧
      (∀ i, |γBar * (dx ⬝ᵥ ds) / nR - dx i * ds i| ≤ C7 * nR ^ 2 * compMeasure x s) ∧
      |dx ⬝ᵥ ds| ≤ C7 * nR ^ 2 * compMeasure x s := by
  dsimp only
  set nA := ‖A.toEuclideanLin.toContinuousLinearMap‖
  set nAT := ‖Aᵀ.toEuclideanLin.toContinuousLinearMap‖
  set nR := (Fintype.card n : ℝ)
  set μ := compMeasure x s
  set Cdx := polyDxConst nA nAT ρ δ γBar γUnder γP γD σ cInexact μ₀
  set Cds := polyDsConst nA nAT ρ δ γBar γUnder γP γD σ cInexact μ₀
  set C7 := polyQuadConst nA nAT ρ δ γBar γUnder γP γD σ cInexact μ₀
  obtain ⟨hdx, _, hds, _⟩ := poly_newton_direction_bound hρ hδ hγBar hγUnder hγP hγD hσ hc hμ₀
    hnbhd hμle hstep hζ
  have hn_ge1 : (1 : ℝ) ≤ nR := Nat.one_le_cast.mpr Fintype.card_pos
  have hμ_pos : 0 < μ := hnbhd.compMeasure_pos
  have hCdx_pos : 0 < Cdx := polyDxConst_pos (norm_nonneg _) (norm_nonneg _) hρ hδ hγBar hγUnder
    hγP hγD hσ hc hμ₀
  have hCds_pos : 0 < Cds := polyDsConst_pos (norm_nonneg _) (norm_nonneg _) hρ hδ hγBar hγUnder
    hγP hγD hσ hc hμ₀
  have hprod : vecNorm dx * vecNorm ds ≤ Cdx * Cds * nR ^ 2 * μ := by
    calc
      vecNorm dx * vecNorm ds
          ≤ (Cdx * nR * Real.sqrt μ) * (Cds * nR * Real.sqrt μ) :=
          mul_le_mul hdx hds (vecNorm_nonneg ds) (by positivity)
      _ = Cdx * Cds * nR ^ 2 * (Real.sqrt μ * Real.sqrt μ) := by ring
      _ = Cdx * Cds * nR ^ 2 * μ := by rw [Real.mul_self_sqrt hμ_pos.le]
  have hdot : |dx ⬝ᵥ ds| ≤ Cdx * Cds * nR ^ 2 * μ :=
    (abs_dotProduct_le_vecNorm_mul_quad dx ds).trans hprod
  have hdot_div : |(dx ⬝ᵥ ds) / nR| ≤ Cdx * Cds * nR ^ 2 * μ := by
    rw [abs_div, abs_of_pos (by linarith : 0 < nR)]
    exact (div_le_self (abs_nonneg _) hn_ge1).trans hdot
  have hcoord : ∀ i, |dx i * ds i| ≤ Cdx * Cds * nR ^ 2 * μ := fun i ↦ by
    rw [abs_mul]
    exact (mul_le_mul (abs_apply_le_vecNorm dx i) (abs_apply_le_vecNorm ds i)
      (abs_nonneg _) (vecNorm_nonneg dx)).trans hprod
  have hbase_nn : 0 ≤ Cdx * Cds * nR ^ 2 * μ := by positivity
  refine ⟨fun i ↦ ?_, fun i ↦ ?_, ?_⟩
  · calc
      |dx i * ds i - γUnder * (dx ⬝ᵥ ds) / nR|
          ≤ |dx i * ds i| + |γUnder * (dx ⬝ᵥ ds) / nR| := abs_sub _ _
      _ = |dx i * ds i| + γUnder * |(dx ⬝ᵥ ds) / nR| := by
          rw [mul_div_assoc, abs_mul γUnder, abs_of_pos hγUnder]
      _ ≤ Cdx * Cds * nR ^ 2 * μ + γUnder * (Cdx * Cds * nR ^ 2 * μ) :=
          add_le_add (hcoord i) (mul_le_mul_of_nonneg_left hdot_div hγUnder.le)
      _ = (1 + γUnder) * (Cdx * Cds * nR ^ 2 * μ) := by ring
      _ ≤ (1 + γBar) * (Cdx * Cds * nR ^ 2 * μ) :=
          mul_le_mul_of_nonneg_right (by linarith) hbase_nn
      _ = C7 * nR ^ 2 * μ := by rw [show C7 = (1 + γBar) * Cdx * Cds from rfl]; ring
  · calc
      |γBar * (dx ⬝ᵥ ds) / nR - dx i * ds i|
          ≤ |γBar * (dx ⬝ᵥ ds) / nR| + |dx i * ds i| := abs_sub _ _
      _ = γBar * |(dx ⬝ᵥ ds) / nR| + |dx i * ds i| := by
          rw [mul_div_assoc, abs_mul γBar, abs_of_pos (by linarith)]
      _ ≤ γBar * (Cdx * Cds * nR ^ 2 * μ) + Cdx * Cds * nR ^ 2 * μ :=
          add_le_add (mul_le_mul_of_nonneg_left hdot_div (by linarith)) (hcoord i)
      _ = C7 * nR ^ 2 * μ := by rw [show C7 = (1 + γBar) * Cdx * Cds from rfl]; ring
  · calc
      |dx ⬝ᵥ ds| ≤ 1 * (Cdx * Cds * nR ^ 2 * μ) := by rw [one_mul]; exact hdot
      _ ≤ (1 + γBar) * (Cdx * Cds * nR ^ 2 * μ) :=
          mul_le_mul_of_nonneg_right (by linarith) hbase_nn
      _ = C7 * nR ^ 2 * μ := by rw [show C7 = (1 + γBar) * Cdx * Cds from rfl]; ring

end PolynomialQuadBounds

/-! ### 2. Polynomial Lower Bound on Stepsize (Theorem 4) -/

section PolynomialStepsize

variable {m n : Type*}

/-- Polynomial stepsize threshold `α̃` from Theorem 4 (`arXiv:2307.05186v1`, line 911). -/
noncomputable def polyMinStepsize (C7 γBar γUnder γP σ σBar cInexact nReal : ℝ) : ℝ :=
  min 1
    (min (σ * (1 - γUnder) / (C7 * nReal ^ 2))
      (min (σ * (γBar - 1) / (C7 * nReal ^ 2))
        (min ((σBar - σ) / (C7 * nReal))
          (min (σ / (C7 * nReal))
            ((σ - γP * cInexact) / (C7 * nReal))))))

/-- Definitional unfolding of `polyMinStepsize`. -/
theorem polyMinStepsize_def (C7 γBar γUnder γP σ σBar cInexact nReal : ℝ) :
    polyMinStepsize C7 γBar γUnder γP σ σBar cInexact nReal =
      min 1
        (min (σ * (1 - γUnder) / (C7 * nReal ^ 2))
          (min (σ * (γBar - 1) / (C7 * nReal ^ 2))
            (min ((σBar - σ) / (C7 * nReal))
              (min (σ / (C7 * nReal))
                ((σ - γP * cInexact) / (C7 * nReal)))))) := rfl

/-- Dimension-independent stepsize constant `C_8` in Theorem 4 (`arXiv:2307.05186v1`, line 893)
satisfying `C_8 / n² ≤ polyMinStepsize ...`. -/
noncomputable def polyStepsizeConst (C7 γBar γUnder γP σ σBar cInexact : ℝ) : ℝ :=
  min 1
    (min (σ * (1 - γUnder) / C7)
      (min (σ * (γBar - 1) / C7)
        (min ((σBar - σ) / C7)
          (min (σ / C7)
            ((σ - γP * cInexact) / C7)))))

/-- Definitional unfolding of `polyStepsizeConst`. -/
theorem polyStepsizeConst_def (C7 γBar γUnder γP σ σBar cInexact : ℝ) :
    polyStepsizeConst C7 γBar γUnder γP σ σBar cInexact =
      min 1
        (min (σ * (1 - γUnder) / C7)
          (min (σ * (γBar - 1) / C7)
            (min ((σBar - σ) / C7)
              (min (σ / C7)
                ((σ - γP * cInexact) / C7))))) := rfl

/-- `polyStepsizeConst` is strictly positive whenever `0 < C7`, `1 < γBar`, `γUnder < 1`,
`0 < σ < σBar`, and `γP * cInexact < σ`. -/
theorem polyStepsizeConst_pos {C7 γBar γUnder γP σ σBar cInexact : ℝ}
    (hC7 : 0 < C7) (hγBar : 1 < γBar) (hγUnder1 : γUnder < 1)
    (hσ : 0 < σ) (hσσBar : σ < σBar) (hinex : γP * cInexact < σ) :
    0 < polyStepsizeConst C7 γBar γUnder γP σ σBar cInexact := by
  rw [polyStepsizeConst_def]
  refine lt_min zero_lt_one (lt_min ?_ (lt_min ?_ (lt_min ?_ (lt_min ?_ ?_))))
  · exact div_pos (mul_pos hσ (by linarith)) hC7
  · exact div_pos (mul_pos hσ (by linarith)) hC7
  · exact div_pos (by linarith) hC7
  · exact div_pos hσ hC7
  · exact div_pos (by linarith) hC7

/-- `polyStepsizeConst` is at most `1`. -/
theorem polyStepsizeConst_le_one (C7 γBar γUnder γP σ σBar cInexact : ℝ) :
    polyStepsizeConst C7 γBar γUnder γP σ σBar cInexact ≤ 1 :=
  min_le_left _ _

/-- `polyMinStepsize` is at most `1`. -/
theorem polyMinStepsize_le_one (C7 γBar γUnder γP σ σBar cInexact nReal : ℝ) :
    polyMinStepsize C7 γBar γUnder γP σ σBar cInexact nReal ≤ 1 :=
  min_le_left _ _

/-- **Polynomial lower bound `C_8 / n² ≤ α̃`** (`arXiv:2307.05186v1`, Theorem 4): for any
`1 ≤ nReal`, `polyStepsizeConst / nReal² ≤ polyMinStepsize`. -/
theorem polyStepsizeConst_div_sq_le_polyMinStepsize
    {C7 γBar γUnder γP σ σBar cInexact nReal : ℝ}
    (hC7 : 0 < C7) (hσ : 0 < σ) (hσσBar : σ < σBar) (hinex : γP * cInexact < σ) (hn : 1 ≤ nReal) :
    polyStepsizeConst C7 γBar γUnder γP σ σBar cInexact / nReal ^ 2 ≤
      polyMinStepsize C7 γBar γUnder γP σ σBar cInexact nReal := by
  have hn_pos : 0 < nReal := by linarith
  have hnsq_ge1 : 1 ≤ nReal ^ 2 := by nlinarith
  have hnsq_ge_n : nReal ≤ nReal ^ 2 := by nlinarith
  have hnsq_pos : 0 < nReal ^ 2 := sq_pos_of_pos hn_pos
  have hdiv_le_n : ∀ {a : ℝ}, 0 < a → a / C7 / nReal ^ 2 ≤ a / (C7 * nReal) := by
    intro a ha; rw [div_div]
    exact div_le_div_of_nonneg_left ha.le (mul_pos hC7 hn_pos)
      (mul_le_mul_of_nonneg_left hnsq_ge_n hC7.le)
  rw [polyMinStepsize_def]
  refine le_min ?_ (le_min ?_ (le_min ?_ (le_min ?_ (le_min ?_ ?_))))
  · exact (div_le_div_of_nonneg_right (polyStepsizeConst_le_one _ _ _ _ _ _ _) hnsq_pos.le).trans
      (div_le_self zero_le_one hnsq_ge1)
  · calc
      polyStepsizeConst C7 γBar γUnder γP σ σBar cInexact / nReal ^ 2
          ≤ (σ * (1 - γUnder) / C7) / nReal ^ 2 := by
            gcongr; exact min_le_of_right_le (min_le_left _ _)
      _ = σ * (1 - γUnder) / (C7 * nReal ^ 2) := by rw [div_div]
  · calc
      polyStepsizeConst C7 γBar γUnder γP σ σBar cInexact / nReal ^ 2
          ≤ (σ * (γBar - 1) / C7) / nReal ^ 2 := by
            gcongr; exact min_le_of_right_le (min_le_of_right_le (min_le_left _ _))
      _ = σ * (γBar - 1) / (C7 * nReal ^ 2) := by rw [div_div]
  · calc
      polyStepsizeConst C7 γBar γUnder γP σ σBar cInexact / nReal ^ 2
          ≤ ((σBar - σ) / C7) / nReal ^ 2 := by
            gcongr
            exact min_le_of_right_le (min_le_of_right_le (min_le_of_right_le (min_le_left _ _)))
      _ ≤ (σBar - σ) / (C7 * nReal) := hdiv_le_n (by linarith)
  · calc
      polyStepsizeConst C7 γBar γUnder γP σ σBar cInexact / nReal ^ 2
          ≤ (σ / C7) / nReal ^ 2 := by
            gcongr
            exact min_le_of_right_le (min_le_of_right_le (min_le_of_right_le
              (min_le_of_right_le (min_le_left _ _))))
      _ ≤ σ / (C7 * nReal) := hdiv_le_n hσ
  · calc
      polyStepsizeConst C7 γBar γUnder γP σ σBar cInexact / nReal ^ 2
          ≤ ((σ - γP * cInexact) / C7) / nReal ^ 2 := by
            gcongr
            exact min_le_of_right_le (min_le_of_right_le (min_le_of_right_le
              (min_le_of_right_le (min_le_right _ _))))
      _ ≤ (σ - γP * cInexact) / (C7 * nReal) := hdiv_le_n (by linarith)

/-- `polyMinStepsize` is strictly positive under standard PS-IPM parameter hypotheses. -/
theorem polyMinStepsize_pos {C7 γBar γUnder γP σ σBar cInexact nReal : ℝ}
    (hC7 : 0 < C7) (hγBar : 1 < γBar) (hγUnder1 : γUnder < 1)
    (hσ : 0 < σ) (hσσBar : σ < σBar) (hinex : γP * cInexact < σ) (hn : 1 ≤ nReal) :
    0 < polyMinStepsize C7 γBar γUnder γP σ σBar cInexact nReal :=
  lt_of_lt_of_le
    (div_pos (polyStepsizeConst_pos hC7 hγBar hγUnder1 hσ hσσBar hinex)
      (sq_pos_of_pos (by linarith)))
    (polyStepsizeConst_div_sq_le_polyMinStepsize hC7 hσ hσσBar hinex hn)

/-- **Theorem 4 (polynomial stepsize feasibility & neighbourhood preservation)**
(`arXiv:2307.05186v1`, lines 890–915): for every `α ∈ [0, polyMinStepsize ...]`, the stepped
triple `(x + α • dx, y + α • dy, s + α • ds)` remains strictly positive in `InInfeasibleNbhd`
and satisfies the sufficient complementarity decrease
`(x + α • dx) ⬝ᵥ (s + α • ds) ≤ (1 - (1 - σBar) * α) * (x ⬝ᵥ s)`. -/
theorem poly_stepsize_preserves_nbhd [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    [Nonempty n]
    {A : Matrix m n ℝ} {b : m → ℝ} {c : n → ℝ} {ρ δ : ℝ} {xk : n → ℝ} {yk : m → ℝ}
    {γBar γUnder γP γD σ σBar cInexact μ₀ : ℝ} {x : n → ℝ} {y : m → ℝ} {s : n → ℝ}
    {ζ : m → ℝ} {dx : n → ℝ} {dy : m → ℝ} {ds : n → ℝ}
    (hρ : 0 < ρ) (hδ : 0 < δ) (hγBar : 1 < γBar) (hγUnder : 0 < γUnder) (hγUnder1 : γUnder < 1)
    (hγP : 0 < γP) (hγD : 0 < γD) (hσ : 0 < σ) (hσσBar : σ < σBar)
    (hc : 0 ≤ cInexact) (hinex : γP * cInexact < σ) (hμ₀ : 0 < μ₀)
    (hnbhd : InInfeasibleNbhd A b c ρ δ xk yk γBar γUnder γP γD x y s)
    (hμle : compMeasure x s ≤ μ₀)
    (hstep : IsInexactNewtonStep A b c ρ δ xk yk x y s σ ζ dx dy ds)
    (hζ : vecNorm ζ ≤ cInexact * (x ⬝ᵥ s)) :
    let C7 := polyQuadConst ‖A.toEuclideanLin.toContinuousLinearMap‖
      ‖Aᵀ.toEuclideanLin.toContinuousLinearMap‖ ρ δ γBar γUnder γP γD σ cInexact μ₀
    let αTilde := polyMinStepsize C7 γBar γUnder γP σ σBar cInexact (Fintype.card n : ℝ)
    ∀ α : ℝ, 0 ≤ α → α ≤ αTilde →
      InInfeasibleNbhd A b c ρ δ xk yk γBar γUnder γP γD
        (x + α • dx) (y + α • dy) (s + α • ds) ∧
      (x + α • dx) ⬝ᵥ (s + α • ds) ≤ (1 - (1 - σBar) * α) * (x ⬝ᵥ s) := by
  dsimp only
  set nA := ‖A.toEuclideanLin.toContinuousLinearMap‖
  set nAT := ‖Aᵀ.toEuclideanLin.toContinuousLinearMap‖
  set nR := (Fintype.card n : ℝ)
  set μ := compMeasure x s
  set C7 := polyQuadConst nA nAT ρ δ γBar γUnder γP γD σ cInexact μ₀
  set αTilde := polyMinStepsize C7 γBar γUnder γP σ σBar cInexact nR
  have hC7_pos : 0 < C7 := polyQuadConst_pos (norm_nonneg _) (norm_nonneg _) hρ hδ hγBar hγUnder
    hγP hγD hσ hc hμ₀
  have hσBar_gt : 0 < σBar - σ := sub_pos.mpr hσσBar
  have hγPc_gt : 0 < σ - γP * cInexact := sub_pos.mpr hinex
  have hn_ge1 : (1 : ℝ) ≤ nR := Nat.one_le_cast.mpr Fintype.card_pos
  have hn_pos : 0 < nR := by linarith
  have hμ_pos : 0 < μ := hnbhd.compMeasure_pos
  have hxs_dot : x ⬝ᵥ s = nR * μ := by
    rw [show μ = compMeasure x s from rfl, compMeasure_eq_div,
      show (Fintype.card n : ℝ) = nR from rfl]
    field_simp [hn_pos.ne']
  obtain ⟨hquad1, hquad2, hquad3⟩ :=
    poly_quad_deltas_bound hρ hδ hγBar hγUnder hγUnder1 hγP hγD hσ hc hμ₀ hnbhd hμle hstep hζ
  have hα_le_1 : ∀ α, α ≤ αTilde → α ≤ 1 := fun α hα ↦
    hα.trans (polyMinStepsize_le_one _ _ _ _ _ _ _ _)
  have hα_le_f : ∀ α, α ≤ αTilde → α ≤ σ * (1 - γUnder) / (C7 * nR ^ 2) := fun α hα ↦
    hα.trans (min_le_of_right_le (min_le_left _ _))
  have hα_le_fBar : ∀ α, α ≤ αTilde → α ≤ σ * (γBar - 1) / (C7 * nR ^ 2) := fun α hα ↦
    hα.trans (min_le_of_right_le (min_le_of_right_le (min_le_left _ _)))
  have hα_le_h : ∀ α, α ≤ αTilde → α ≤ (σBar - σ) / (C7 * nR) := fun α hα ↦
    hα.trans (min_le_of_right_le (min_le_of_right_le (min_le_of_right_le (min_le_left _ _))))
  have hα_le_gd : ∀ α, α ≤ αTilde → α ≤ σ / (C7 * nR) := fun α hα ↦
    hα.trans (min_le_of_right_le (min_le_of_right_le (min_le_of_right_le
      (min_le_of_right_le (min_le_left _ _)))))
  have hα_le_gp : ∀ α, α ≤ αTilde → α ≤ (σ - γP * cInexact) / (C7 * nR) := fun α hα ↦
    hα.trans (min_le_of_right_le (min_le_of_right_le (min_le_of_right_le
      (min_le_of_right_le (min_le_right _ _)))))
  have hf_ge : ∀ α, 0 ≤ α → α ≤ αTilde → ∀ i,
      γUnder * compMeasure (x + α • dx) (s + α • ds) ≤ (x i + α * dx i) * (s i + α * ds i) := by
    intro α hα0 hα i
    have h1mα : 0 ≤ 1 - α := by linarith [hα_le_1 α hα]
    have hcomp_step : compMeasure (x + α • dx) (s + α • ds) =
        (1 + α * (σ - 1)) * μ + α ^ 2 * ((dx ⬝ᵥ ds) / nR) := by
      rw [compMeasure_eq_div, dotProduct_step_quad hstep α, hxs_dot,
        show (Fintype.card n : ℝ) = nR from rfl]
      field_simp [hn_pos.ne']
    have hdiff : (x i + α * dx i) * (s i + α * ds i) -
        γUnder * compMeasure (x + α • dx) (s + α • ds) =
        (1 - α) * (x i * s i - γUnder * μ) +
        α ^ 2 * (dx i * ds i - γUnder * (dx ⬝ᵥ ds) / nR) +
        α * σ * (1 - γUnder) * μ := by
      rw [coord_step_quad hstep α i, hcomp_step]; ring
    have hq_lo : -(C7 * nR ^ 2 * μ) ≤ dx i * ds i - γUnder * (dx ⬝ᵥ ds) / nR :=
      (abs_le.mp (hquad1 i)).1
    have hα_mul : α * (C7 * nR ^ 2) ≤ σ * (1 - γUnder) :=
      (le_div_iff₀ (mul_pos hC7_pos (sq_pos_of_pos hn_pos))).mp (hα_le_f α hα)
    have ht1 : 0 ≤ (1 - α) * (x i * s i - γUnder * μ) :=
      mul_nonneg h1mα (sub_nonneg.mpr (hnbhd.comp_lower i))
    have hsub : α ^ 2 * -(C7 * nR ^ 2 * μ) + α * σ * (1 - γUnder) * μ =
        α * μ * (σ * (1 - γUnder) - α * (C7 * nR ^ 2)) := by ring
    have hge := mul_le_mul_of_nonneg_left hq_lo (sq_nonneg α)
    have hpos_prod : 0 ≤ α * μ * (σ * (1 - γUnder) - α * (C7 * nR ^ 2)) :=
      mul_nonneg (mul_nonneg hα0 hμ_pos.le) (by linarith)
    linarith
  have hfBar_ge : ∀ α, 0 ≤ α → α ≤ αTilde → ∀ i,
      (x i + α * dx i) * (s i + α * ds i) ≤ γBar * compMeasure (x + α • dx) (s + α • ds) := by
    intro α hα0 hα i
    have h1mα : 0 ≤ 1 - α := by linarith [hα_le_1 α hα]
    have hcomp_step : compMeasure (x + α • dx) (s + α • ds) =
        (1 + α * (σ - 1)) * μ + α ^ 2 * ((dx ⬝ᵥ ds) / nR) := by
      rw [compMeasure_eq_div, dotProduct_step_quad hstep α, hxs_dot,
        show (Fintype.card n : ℝ) = nR from rfl]
      field_simp [hn_pos.ne']
    have hdiff : γBar * compMeasure (x + α • dx) (s + α • ds) -
        (x i + α * dx i) * (s i + α * ds i) =
        (1 - α) * (γBar * μ - x i * s i) +
        α ^ 2 * (γBar * (dx ⬝ᵥ ds) / nR - dx i * ds i) +
        α * σ * (γBar - 1) * μ := by
      rw [coord_step_quad hstep α i, hcomp_step]; ring
    have hq_lo : -(C7 * nR ^ 2 * μ) ≤ γBar * (dx ⬝ᵥ ds) / nR - dx i * ds i :=
      (abs_le.mp (hquad2 i)).1
    have hα_mul : α * (C7 * nR ^ 2) ≤ σ * (γBar - 1) :=
      (le_div_iff₀ (mul_pos hC7_pos (sq_pos_of_pos hn_pos))).mp (hα_le_fBar α hα)
    have ht1 : 0 ≤ (1 - α) * (γBar * μ - x i * s i) :=
      mul_nonneg h1mα (sub_nonneg.mpr (hnbhd.comp_upper i))
    have hsub : α ^ 2 * -(C7 * nR ^ 2 * μ) + α * σ * (γBar - 1) * μ =
        α * μ * (σ * (γBar - 1) - α * (C7 * nR ^ 2)) := by ring
    have hge := mul_le_mul_of_nonneg_left hq_lo (sq_nonneg α)
    have hpos_prod : 0 ≤ α * μ * (σ * (γBar - 1) - α * (C7 * nR ^ 2)) :=
      mul_nonneg (mul_nonneg hα0 hμ_pos.le) (by linarith)
    linarith
  have hh_ge : ∀ α, 0 ≤ α → α ≤ αTilde →
      (x + α • dx) ⬝ᵥ (s + α • ds) ≤ (1 - (1 - σBar) * α) * (x ⬝ᵥ s) := by
    intro α hα0 hα
    have hdiff : (1 - (1 - σBar) * α) * (x ⬝ᵥ s) - (x + α • dx) ⬝ᵥ (s + α • ds) =
        α * (σBar - σ) * (nR * μ) - α ^ 2 * (dx ⬝ᵥ ds) := by
      rw [dotProduct_step_quad hstep α, hxs_dot]; ring
    have hq_hi : dx ⬝ᵥ ds ≤ C7 * nR ^ 2 * μ := (abs_le.mp hquad3).2
    have hα_mul : α * (C7 * nR) ≤ σBar - σ :=
      (le_div_iff₀ (mul_pos hC7_pos hn_pos)).mp (hα_le_h α hα)
    have hsub : α * (σBar - σ) * (nR * μ) - α ^ 2 * (C7 * nR ^ 2 * μ) =
        α * nR * μ * ((σBar - σ) - α * (C7 * nR)) := by ring
    have hge := mul_le_mul_of_nonneg_left hq_hi (sq_nonneg α)
    have hpos_prod : 0 ≤ α * nR * μ * ((σBar - σ) - α * (C7 * nR)) :=
      mul_nonneg (mul_nonneg (mul_nonneg hα0 hn_pos.le) hμ_pos.le) (by linarith)
    linarith
  have hgd_ge : ∀ α, 0 ≤ α → α ≤ αTilde →
      γD * vecNorm (ppmDualResidual A c ρ xk (x + α • dx) (y + α • dy) (s + α • ds)) ≤
        (x + α • dx) ⬝ᵥ (s + α • ds) := by
    intro α hα0 hα
    have h1mα : 0 ≤ 1 - α := by linarith [hα_le_1 α hα]
    rw [ppmDualResidual_step hstep α, vecNorm_smul, abs_of_nonneg h1mα]
    have hdiff : (x + α • dx) ⬝ᵥ (s + α • ds) -
        γD * ((1 - α) * vecNorm (ppmDualResidual A c ρ xk x y s)) =
        (1 - α) * (x ⬝ᵥ s - γD * vecNorm (ppmDualResidual A c ρ xk x y s)) +
        α * σ * (nR * μ) + α ^ 2 * (dx ⬝ᵥ ds) := by
      rw [dotProduct_step_quad hstep α, hxs_dot]; ring
    have hq_lo : -(C7 * nR ^ 2 * μ) ≤ dx ⬝ᵥ ds := (abs_le.mp hquad3).1
    have hα_mul : α * (C7 * nR) ≤ σ :=
      (le_div_iff₀ (mul_pos hC7_pos hn_pos)).mp (hα_le_gd α hα)
    have ht1 : 0 ≤ (1 - α) * (x ⬝ᵥ s - γD * vecNorm (ppmDualResidual A c ρ xk x y s)) :=
      mul_nonneg h1mα (sub_nonneg.mpr hnbhd.dual_bound)
    have hsub : α * σ * (nR * μ) + α ^ 2 * -(C7 * nR ^ 2 * μ) =
        α * nR * μ * (σ - α * (C7 * nR)) := by ring
    have hge := mul_le_mul_of_nonneg_left hq_lo (sq_nonneg α)
    have hpos_prod : 0 ≤ α * nR * μ * (σ - α * (C7 * nR)) :=
      mul_nonneg (mul_nonneg (mul_nonneg hα0 hn_pos.le) hμ_pos.le) (by linarith)
    linarith
  have hgp_ge : ∀ α, 0 ≤ α → α ≤ αTilde →
      γP * vecNorm (ppmPrimalResidual A b δ yk (x + α • dx) (y + α • dy)) ≤
        (x + α • dx) ⬝ᵥ (s + α • ds) := by
    intro α hα0 hα
    have h1mα : 0 ≤ 1 - α := by linarith [hα_le_1 α hα]
    have hres_le : vecNorm (ppmPrimalResidual A b δ yk (x + α • dx) (y + α • dy)) ≤
        (1 - α) * vecNorm (ppmPrimalResidual A b δ yk x y) + α * vecNorm ζ := by
      rw [ppmPrimalResidual_step hstep α]
      simpa only [vecNorm_smul, abs_of_nonneg h1mα, abs_of_nonneg hα0] using
        vecNorm_add_le ((1 - α) • ppmPrimalResidual A b δ yk x y) (α • ζ)
    have hdiff : (x + α • dx) ⬝ᵥ (s + α • ds) -
        γP * ((1 - α) * vecNorm (ppmPrimalResidual A b δ yk x y) + α * (cInexact * (x ⬝ᵥ s))) =
        (1 - α) * (x ⬝ᵥ s - γP * vecNorm (ppmPrimalResidual A b δ yk x y)) +
        α * (σ - γP * cInexact) * (nR * μ) + α ^ 2 * (dx ⬝ᵥ ds) := by
      rw [dotProduct_step_quad hstep α, hxs_dot]; ring
    have hq_lo : -(C7 * nR ^ 2 * μ) ≤ dx ⬝ᵥ ds := (abs_le.mp hquad3).1
    have hα_mul : α * (C7 * nR) ≤ σ - γP * cInexact :=
      (le_div_iff₀ (mul_pos hC7_pos hn_pos)).mp (hα_le_gp α hα)
    have ht1 : 0 ≤ (1 - α) * (x ⬝ᵥ s - γP * vecNorm (ppmPrimalResidual A b δ yk x y)) :=
      mul_nonneg h1mα (sub_nonneg.mpr hnbhd.primal_bound)
    have hsub : α * (σ - γP * cInexact) * (nR * μ) + α ^ 2 * -(C7 * nR ^ 2 * μ) =
        α * nR * μ * ((σ - γP * cInexact) - α * (C7 * nR)) := by ring
    have hge := mul_le_mul_of_nonneg_left hq_lo (sq_nonneg α)
    have hpos_prod : 0 ≤ α * nR * μ * ((σ - γP * cInexact) - α * (C7 * nR)) :=
      mul_nonneg (mul_nonneg (mul_nonneg hα0 hn_pos.le) hμ_pos.le) (by linarith)
    have hγP_le : γP * vecNorm (ppmPrimalResidual A b δ yk (x + α • dx) (y + α • dy)) ≤
        γP * ((1 - α) * vecNorm (ppmPrimalResidual A b δ yk x y) +
          α * (cInexact * (x ⬝ᵥ s))) :=
      mul_le_mul_of_nonneg_left
        (hres_le.trans (add_le_add_right (mul_le_mul_of_nonneg_left hζ hα0) _)) hγP.le
    linarith
  have hdot_pos_step : ∀ α, 0 < α → α ≤ αTilde → 0 < (x + α • dx) ⬝ᵥ (s + α • ds) := by
    intro α hαpos hα
    have h1mα : 0 ≤ 1 - α := by linarith [hα_le_1 α hα]
    have hα_strict : α * (C7 * nR) < σ := by
      have h1 := hα_le_f α hα
      have h2 : σ * (1 - γUnder) / (C7 * nR ^ 2) < σ / (C7 * nR) := by
        have hnum : σ * (1 - γUnder) < σ := by nlinarith
        have hden : C7 * nR ≤ C7 * nR ^ 2 :=
          mul_le_mul_of_nonneg_left (by nlinarith) hC7_pos.le
        exact (div_lt_div_of_pos_right hnum (mul_pos hC7_pos (sq_pos_of_pos hn_pos))).trans_le
          (div_le_div_of_nonneg_left hσ.le (mul_pos hC7_pos hn_pos) hden)
      exact (lt_div_iff₀ (mul_pos hC7_pos hn_pos)).mp (lt_of_le_of_lt h1 h2)
    have hq_lo : -(C7 * nR ^ 2 * μ) ≤ dx ⬝ᵥ ds := (abs_le.mp hquad3).1
    have hquad_eq : (x + α • dx) ⬝ᵥ (s + α • ds) =
        (1 - α) * (nR * μ) + α * σ * (nR * μ) + α ^ 2 * (dx ⬝ᵥ ds) := by
      rw [dotProduct_step_quad hstep α, hxs_dot]; ring
    have hge := mul_le_mul_of_nonneg_left hq_lo (sq_nonneg α)
    have hsub : α * σ * (nR * μ) + α ^ 2 * -(C7 * nR ^ 2 * μ) =
        α * nR * μ * (σ - α * (C7 * nR)) := by ring
    have hstrict : 0 < α * nR * μ * (σ - α * (C7 * nR)) :=
      mul_pos (mul_pos (mul_pos hαpos hn_pos) hμ_pos) (by linarith)
    have ht1 : 0 ≤ (1 - α) * (nR * μ) := mul_nonneg h1mα (mul_pos hn_pos hμ_pos).le
    linarith
  have hpos_step : ∀ α, 0 ≤ α → α ≤ αTilde →
      (∀ i, 0 < (x + α • dx) i) ∧ (∀ i, 0 < (s + α • ds) i) := by
    intro α hα0 hα
    by_contra hnot
    rw [not_and_or] at hnot
    have hex : ∃ i, x i + α * dx i ≤ 0 ∨ s i + α * ds i ≤ 0 := by
      rcases hnot with hxnot | hsnot
      · push Not at hxnot; obtain ⟨i, hi⟩ := hxnot
        exact ⟨i, Or.inl (by simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using hi)⟩
      · push Not at hsnot; obtain ⟨i, hi⟩ := hsnot
        exact ⟨i, Or.inr (by simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using hi)⟩
    let Sx : Finset ℝ := (Finset.univ.filter (fun j : n ↦ dx j < 0)).image (fun j ↦ -x j / dx j)
    let Ss : Finset ℝ := (Finset.univ.filter (fun j : n ↦ ds j < 0)).image (fun j ↦ -s j / ds j)
    let S : Finset ℝ := Sx ∪ Ss
    have hS_ne : S.Nonempty := by
      obtain ⟨i, hi | hi⟩ := hex
      · have hdxi : dx i < 0 := by nlinarith [hnbhd.x_pos i]
        exact ⟨-x i / dx i, Finset.mem_union_left _
          (Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hdxi⟩, rfl⟩)⟩
      · have hdsi : ds i < 0 := by nlinarith [hnbhd.s_pos i]
        exact ⟨-s i / ds i, Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hdsi⟩, rfl⟩)⟩
    set αStar := S.min' hS_ne
    have hαStar_mem : αStar ∈ S := Finset.min'_mem S hS_ne
    have hαStar_pos : 0 < αStar := by
      rcases Finset.mem_union.mp hαStar_mem with hx_mem | hs_mem
      · obtain ⟨j, hj, hjeq⟩ := Finset.mem_image.mp hx_mem
        rw [← hjeq]
        exact div_pos_of_neg_of_neg (neg_lt_zero.mpr (hnbhd.x_pos j)) (Finset.mem_filter.mp hj).2
      · obtain ⟨j, hj, hjeq⟩ := Finset.mem_image.mp hs_mem
        rw [← hjeq]
        exact div_pos_of_neg_of_neg (neg_lt_zero.mpr (hnbhd.s_pos j)) (Finset.mem_filter.mp hj).2
    have hαStar_le_α : αStar ≤ α := by
      obtain ⟨i, hi | hi⟩ := hex
      · have hdxi : dx i < 0 := by nlinarith [hnbhd.x_pos i]
        have hmem : -x i / dx i ∈ S := Finset.mem_union_left _
          (Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hdxi⟩, rfl⟩)
        exact (Finset.min'_le S _ hmem).trans (by rw [div_le_iff_of_neg hdxi]; linarith)
      · have hdsi : ds i < 0 := by nlinarith [hnbhd.s_pos i]
        have hmem : -s i / ds i ∈ S := Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hdsi⟩, rfl⟩)
        exact (Finset.min'_le S _ hmem).trans (by rw [div_le_iff_of_neg hdsi]; linarith)
    have hαStar_le : αStar ≤ αTilde := hαStar_le_α.trans hα
    have hzero_coord : ∃ l : n, (x l + αStar * dx l) * (s l + αStar * ds l) = 0 := by
      rcases Finset.mem_union.mp hαStar_mem with hx_mem | hs_mem
      · obtain ⟨l, hl, hleq⟩ := Finset.mem_image.mp hx_mem
        have hdxl : dx l ≠ 0 := (Finset.mem_filter.mp hl).2.ne
        refine ⟨l, ?_⟩
        have hxl : x l + αStar * dx l = 0 := by rw [← hleq]; field_simp [hdxl]; ring
        rw [hxl, zero_mul]
      · obtain ⟨l, hl, hleq⟩ := Finset.mem_image.mp hs_mem
        have hdsl : ds l ≠ 0 := (Finset.mem_filter.mp hl).2.ne
        refine ⟨l, ?_⟩
        have hsl : s l + αStar * ds l = 0 := by rw [← hleq]; field_simp [hdsl]; ring
        rw [hsl, mul_zero]
    obtain ⟨l, hl0⟩ := hzero_coord
    have hfl := hf_ge αStar hαStar_pos.le hαStar_le l
    rw [hl0] at hfl
    have hcomp_pos : 0 < compMeasure (x + αStar • dx) (s + αStar • ds) := by
      rw [compMeasure_eq_div]
      exact div_pos (hdot_pos_step αStar hαStar_pos hαStar_le) hn_pos
    linarith [mul_pos hγUnder hcomp_pos]
  intro α hα0 hα
  obtain ⟨hx_pos, hs_pos⟩ := hpos_step α hα0 hα
  refine ⟨?_, hh_ge α hα0 hα⟩
  rw [inInfeasibleNbhd_iff]
  exact ⟨hx_pos, hs_pos,
    fun i ↦ ⟨hf_ge α hα0 hα i, hfBar_ge α hα0 hα i⟩,
    hgp_ge α hα0 hα, hgd_ge α hα0 hα⟩

/-- **Theorem 3 (polynomial Newton-direction bound along an iterate sequence)**
(`arXiv:2307.05186v1`, , lines 801–806): along any `IsIPMIterateSeq` with
`compMeasure (x 0) (s 0) ≤ μ₀`, every iterate `j : ℕ` satisfies
`stackedNorm3 (dx j) (dy j) (ds j) ≤ polyNewtonConst ... * n * √(compMeasure (x j) (s j))`. -/
theorem IsIPMIterateSeq.poly_newton_direction_bound [Fintype m] [Fintype n] [DecidableEq m]
    [DecidableEq n] [Nonempty n]
    {A : Matrix m n ℝ} {b : m → ℝ} {c : n → ℝ} {ρ δ : ℝ} {xk : n → ℝ} {yk : m → ℝ}
    {γBar γUnder γP γD σ σBar cInexact μ₀ : ℝ} {x s dx ds : ℕ → n → ℝ}
    {y dy ζ : ℕ → m → ℝ} {α : ℕ → ℝ}
    (hρ : 0 < ρ) (hδ : 0 < δ) (hγBar : 1 < γBar) (hγUnder : 0 < γUnder)
    (hγP : 0 < γP) (hγD : 0 < γD) (hσ : 0 < σ) (hσBar1 : σBar ≤ 1)
    (hc : 0 ≤ cInexact) (hμ₀ : 0 < μ₀)
    (hinit : compMeasure (x 0) (s 0) ≤ μ₀)
    (hseq : IsIPMIterateSeq A b c ρ δ xk yk γBar γUnder γP γD σ σBar cInexact
      x s dx ds y dy ζ α) :
    let nA := ‖A.toEuclideanLin.toContinuousLinearMap‖
    let nAT := ‖Aᵀ.toEuclideanLin.toContinuousLinearMap‖
    let nR := (Fintype.card n : ℝ)
    ∀ j : ℕ,
      let rμ := Real.sqrt (compMeasure (x j) (s j))
      vecNorm (dx j) ≤ polyDxConst nA nAT ρ δ γBar γUnder γP γD σ cInexact μ₀ * nR * rμ ∧
        vecNorm (dy j) ≤ polyDyConst nA nAT ρ δ γBar γUnder γP γD σ cInexact μ₀ * nR * rμ ∧
        vecNorm (ds j) ≤ polyDsConst nA nAT ρ δ γBar γUnder γP γD σ cInexact μ₀ * nR * rμ ∧
        stackedNorm3 (dx j) (dy j) (ds j) ≤
          polyNewtonConst nA nAT ρ δ γBar γUnder γP γD σ cInexact μ₀ * nR * rμ := by
  dsimp only
  have hn_pos : (0 : ℝ) < (Fintype.card n : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  intro j
  obtain ⟨hstep_j, hζ_j, _⟩ := hseq.2 j
  have hμle_j : compMeasure (x j) (s j) ≤ μ₀ := by
    rw [compMeasure_eq_div]
    have hinit_dot : x j ⬝ᵥ s j ≤ x 0 ⬝ᵥ s 0 := hseq.dotProduct_le_init hσBar1 j
    have hinit' : x 0 ⬝ᵥ s 0 ≤ μ₀ * (Fintype.card n : ℝ) := by
      rw [compMeasure_eq_div] at hinit
      exact (div_le_iff₀ hn_pos).mp hinit
    exact (div_le_iff₀ hn_pos).mpr (hinit_dot.trans hinit')
  exact Papers.arxiv_2307_05186.poly_newton_direction_bound hρ hδ hγBar hγUnder hγP hγD hσ
    hc hμ₀ (hseq.mem_nbhd j) hμle_j hstep_j hζ_j

/-- **Theorem 4 (polynomial stepsize lower bound along an iterate sequence)** (`arXiv:2307.05186v1`,
lines 890–915): along any `IsIPMIterateSeq`, every maximal admissible stepsize `α j` satisfies
`polyMinStepsize ... ≤ α j` and `C₈ / n² ≤ α j`. -/
theorem IsIPMIterateSeq.polyMinStepsize_le [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    [Nonempty n]
    {A : Matrix m n ℝ} {b : m → ℝ} {c : n → ℝ} {ρ δ : ℝ} {xk : n → ℝ} {yk : m → ℝ}
    {γBar γUnder γP γD σ σBar cInexact μ₀ : ℝ} {x s dx ds : ℕ → n → ℝ}
    {y dy ζ : ℕ → m → ℝ} {α : ℕ → ℝ}
    (hρ : 0 < ρ) (hδ : 0 < δ) (hγBar : 1 < γBar) (hγUnder : 0 < γUnder) (hγUnder1 : γUnder < 1)
    (hγP : 0 < γP) (hγD : 0 < γD) (hσ : 0 < σ) (hσσBar : σ < σBar) (hσBar1 : σBar ≤ 1)
    (hc : 0 ≤ cInexact) (hinex : γP * cInexact < σ) (hμ₀ : 0 < μ₀)
    (hinit : compMeasure (x 0) (s 0) ≤ μ₀)
    (hseq : IsIPMIterateSeq A b c ρ δ xk yk γBar γUnder γP γD σ σBar cInexact
      x s dx ds y dy ζ α) :
    let C7 := polyQuadConst ‖A.toEuclideanLin.toContinuousLinearMap‖
      ‖Aᵀ.toEuclideanLin.toContinuousLinearMap‖ ρ δ γBar γUnder γP γD σ cInexact μ₀
    let C8 := polyStepsizeConst C7 γBar γUnder γP σ σBar cInexact
    let αTilde := polyMinStepsize C7 γBar γUnder γP σ σBar cInexact (Fintype.card n : ℝ)
    ∀ j, αTilde ≤ α j ∧ C8 / (Fintype.card n : ℝ) ^ 2 ≤ αTilde := by
  dsimp only
  set nA := ‖A.toEuclideanLin.toContinuousLinearMap‖
  set nAT := ‖Aᵀ.toEuclideanLin.toContinuousLinearMap‖
  set nR := (Fintype.card n : ℝ)
  set C7 := polyQuadConst nA nAT ρ δ γBar γUnder γP γD σ cInexact μ₀
  set αTilde := polyMinStepsize C7 γBar γUnder γP σ σBar cInexact nR
  have hC7_pos : 0 < C7 := polyQuadConst_pos (norm_nonneg _) (norm_nonneg _) hρ hδ hγBar hγUnder
    hγP hγD hσ hc hμ₀
  have hn_ge1 : (1 : ℝ) ≤ nR := Nat.one_le_cast.mpr Fintype.card_pos
  have hn_pos : 0 < nR := by linarith
  have hαTilde_pos : 0 < αTilde :=
    polyMinStepsize_pos hC7_pos hγBar hγUnder1 hσ hσσBar hinex hn_ge1
  have hαTilde_le1 : αTilde ≤ 1 := polyMinStepsize_le_one _ _ _ _ _ _ _ _
  have hC8_le : polyStepsizeConst C7 γBar γUnder γP σ σBar cInexact / nR ^ 2 ≤ αTilde :=
    polyStepsizeConst_div_sq_le_polyMinStepsize hC7_pos hσ hσσBar hinex hn_ge1
  intro j
  obtain ⟨hstep_j, hζ_j, _, _, _, _, hmax_j, _, _, _⟩ := hseq.2 j
  have hμle_j : compMeasure (x j) (s j) ≤ μ₀ := by
    rw [compMeasure_eq_div, show (Fintype.card n : ℝ) = nR from rfl]
    have hinit_dot : x j ⬝ᵥ s j ≤ x 0 ⬝ᵥ s 0 := hseq.dotProduct_le_init hσBar1 j
    have hinit' : x 0 ⬝ᵥ s 0 ≤ μ₀ * nR := by
      rw [compMeasure_eq_div, show (Fintype.card n : ℝ) = nR from rfl] at hinit
      exact (div_le_iff₀ hn_pos).mp hinit
    exact (div_le_iff₀ hn_pos).mpr (hinit_dot.trans hinit')
  have hpres := poly_stepsize_preserves_nbhd hρ hδ hγBar hγUnder hγUnder1 hγP hγD hσ hσσBar
    hc hinex hμ₀ (hseq.mem_nbhd j) hμle_j hstep_j hζ_j
  have hadm : ∀ t : ℝ, 0 ≤ t → t ≤ αTilde →
      IsStepAdmissible A b c ρ δ xk yk γBar γUnder γP γD σBar (x j) (y j) (s j)
        (dx j) (dy j) (ds j) t := fun t ht0 ht ↦
    isStepAdmissible_iff.mpr (hpres t ht0 ht)
  exact ⟨hmax_j αTilde hαTilde_pos.le hαTilde_le1 hadm, hC8_le⟩

end PolynomialStepsize

/-! ### 3. Polynomial Iteration Complexity `O(n² ln(1/ε))` (Theorem 5) -/

section PolynomialComplexity

variable {m n : Type*}

/-- **Geometric decay of complementarity** (`arXiv:2307.05186v1`, Theorem 5 proof): if
`compMeasure (x (j + 1)) (s (j + 1)) ≤ (1 - r) * compMeasure (x j) (s j)` for all `j` with
`r ≤ 1`, then `compMeasure (x j) (s j) ≤ (1 - r) ^ j * compMeasure (x 0) (s 0)`. -/
theorem poly_complexity_geometric_decay [Fintype n]
    {x s : ℕ → n → ℝ} {r : ℝ} (hr1 : r ≤ 1)
    (hstep : ∀ j, compMeasure (x (j + 1)) (s (j + 1)) ≤ (1 - r) * compMeasure (x j) (s j)) :
    ∀ j, compMeasure (x j) (s j) ≤ (1 - r) ^ j * compMeasure (x 0) (s 0) := by
  intro j
  induction j with
  | zero => simp
  | succ k ih =>
    calc
      compMeasure (x (k + 1)) (s (k + 1))
          ≤ (1 - r) * compMeasure (x k) (s k) := hstep k
      _ ≤ (1 - r) * ((1 - r) ^ k * compMeasure (x 0) (s 0)) :=
          mul_le_mul_of_nonneg_left ih (by linarith)
      _ = (1 - r) ^ (k + 1) * compMeasure (x 0) (s 0) := by rw [pow_succ']; ring

/-- **Theorem 5 (polynomial iteration complexity `O(n² ln(1/ε))`)** (`arXiv:2307.05186v1`,
lines 920–928): if `compMeasure (x j) (s j) ≤ (1 - (1 - σBar) * (C₈ / n²)) ^ j * μ₀` for all `j`,
then for `K = ⌈n² / ((1 - σBar) * C₈) * max 0 (ln(μ₀ / ε))⌉`, every `j ≥ K` satisfies
`compMeasure (x j) (s j) ≤ ε`. -/
theorem poly_iteration_complexity [Fintype n] [Nonempty n]
    {x s : ℕ → n → ℝ} {σBar C8 μ₀ ε : ℝ}
    (hσBar0 : 0 ≤ σBar) (hσBar1 : σBar < 1) (hC8_pos : 0 < C8) (hC8_le1 : C8 ≤ 1)
    (hμ₀ : 0 < μ₀) (hε : 0 < ε)
    (hdecay : ∀ j, compMeasure (x j) (s j) ≤
      (1 - (1 - σBar) * (C8 / (Fintype.card n : ℝ) ^ 2)) ^ j * μ₀) :
    let K : ℕ :=
      Nat.ceil ((Fintype.card n : ℝ) ^ 2 / ((1 - σBar) * C8) * max 0 (Real.log (μ₀ / ε)))
    ∀ j, K ≤ j → compMeasure (x j) (s j) ≤ ε := by
  dsimp only
  set nR := (Fintype.card n : ℝ)
  set r := (1 - σBar) * (C8 / nR ^ 2)
  have hn_ge1 : (1 : ℝ) ≤ nR := Nat.one_le_cast.mpr Fintype.card_pos
  have hnsq_ge1 : (1 : ℝ) ≤ nR ^ 2 := by nlinarith
  have h1mσ : 0 < 1 - σBar := by linarith
  have hr_pos : 0 < r := mul_pos h1mσ (div_pos hC8_pos (by linarith))
  have hr_le1 : r ≤ 1 := by
    have hfrac : C8 / nR ^ 2 ≤ 1 := (div_le_one (by linarith)).mpr (hC8_le1.trans hnsq_ge1)
    nlinarith
  intro j hj
  rcases le_or_gt μ₀ ε with hμ_le | hε_lt
  · have hpow : (1 - r) ^ j ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
    calc
      compMeasure (x j) (s j) ≤ (1 - r) ^ j * μ₀ := hdecay j
      _ ≤ 1 * μ₀ := mul_le_mul_of_nonneg_right hpow hμ₀.le
      _ ≤ ε := by linarith
  · have hlog_pos : 0 < Real.log (μ₀ / ε) := Real.log_pos ((one_lt_div hε).mpr hε_lt)
    have hmax : max 0 (Real.log (μ₀ / ε)) = Real.log (μ₀ / ε) := max_eq_right hlog_pos.le
    have hinv : nR ^ 2 / ((1 - σBar) * C8) = r⁻¹ := by
      rw [show r = (1 - σBar) * (C8 / nR ^ 2) from rfl]
      field_simp [h1mσ.ne', hC8_pos.ne']
    have hj_ge : r⁻¹ * Real.log (μ₀ / ε) ≤ (j : ℝ) := by
      calc
        r⁻¹ * Real.log (μ₀ / ε)
            = nR ^ 2 / ((1 - σBar) * C8) * max 0 (Real.log (μ₀ / ε)) := by rw [hinv, hmax]
        _ ≤ (Nat.ceil (nR ^ 2 / ((1 - σBar) * C8) * max 0 (Real.log (μ₀ / ε))) : ℝ) :=
            Nat.le_ceil _
        _ ≤ (j : ℝ) := by exact_mod_cast hj
    have hlog_le : Real.log (μ₀ / ε) ≤ r * (j : ℝ) := by
      have := mul_le_mul_of_nonneg_left hj_ge hr_pos.le
      rwa [← mul_assoc, mul_inv_cancel₀ hr_pos.ne', one_mul] at this
    have hexp_step : 1 - r ≤ Real.exp (-r) := by linarith [Real.add_one_le_exp (-r)]
    have hpow_le : (1 - r) ^ j ≤ Real.exp (-(r * (j : ℝ))) := by
      calc
        (1 - r) ^ j ≤ (Real.exp (-r)) ^ j := pow_le_pow_left₀ (by linarith) hexp_step j
        _ = Real.exp ((j : ℝ) * (-r)) := (Real.exp_nat_mul (-r) j).symm
        _ = Real.exp (-(r * (j : ℝ))) := by ring_nf
    have hexp_le : Real.exp (-(r * (j : ℝ))) ≤ ε / μ₀ := by
      calc
        Real.exp (-(r * (j : ℝ))) ≤ Real.exp (-Real.log (μ₀ / ε)) :=
          Real.exp_le_exp.mpr (by linarith)
        _ = (Real.exp (Real.log (μ₀ / ε)))⁻¹ := Real.exp_neg _
        _ = (μ₀ / ε)⁻¹ := by rw [Real.exp_log (div_pos hμ₀ hε)]
        _ = ε / μ₀ := inv_div μ₀ ε
    calc
      compMeasure (x j) (s j) ≤ (1 - r) ^ j * μ₀ := hdecay j
      _ ≤ (ε / μ₀) * μ₀ := mul_le_mul_of_nonneg_right (hpow_le.trans hexp_le) hμ₀.le
      _ = ε := div_mul_cancel₀ ε hμ₀.ne'

/-- **End-to-end PS-IPM polynomial complexity** (`arXiv:2307.05186v1`, Theorem 5 & Section 3.1
remark, line 710): along any `IsIPMIterateSeq` with `compMeasure (x 0) (s 0) ≤ μ₀`,
`compMeasure (x j) (s j) ≤ ε` for all `j ≥ K = ⌈n² / ((1 - σBar) * C₈) * max 0 (ln(μ₀ / ε))⌉`,
and simultaneously the primal and dual residuals satisfy `‖r_p‖ ≤ n * ε / γP` and
`‖r_d‖ ≤ n * ε / γD`. -/
theorem psipm_poly_iteration_complexity [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    [Nonempty n]
    {A : Matrix m n ℝ} {b : m → ℝ} {c : n → ℝ} {ρ δ : ℝ} {xk : n → ℝ} {yk : m → ℝ}
    {γBar γUnder γP γD σ σBar cInexact μ₀ ε : ℝ}
    {x s dx ds : ℕ → n → ℝ} {y dy ζ : ℕ → m → ℝ} {α : ℕ → ℝ}
    (hρ : 0 < ρ) (hδ : 0 < δ) (hγBar : 1 < γBar) (hγUnder : 0 < γUnder) (hγUnder1 : γUnder < 1)
    (hγP : 0 < γP) (hγD : 0 < γD) (hσ : 0 < σ) (hσσBar : σ < σBar) (hσBar1 : σBar < 1)
    (hc : 0 ≤ cInexact) (hinex : γP * cInexact < σ) (hμ₀ : 0 < μ₀) (hε : 0 < ε)
    (hinit : compMeasure (x 0) (s 0) ≤ μ₀)
    (hseq : IsIPMIterateSeq A b c ρ δ xk yk γBar γUnder γP γD σ σBar cInexact
      x s dx ds y dy ζ α) :
    let C7 := polyQuadConst ‖A.toEuclideanLin.toContinuousLinearMap‖
      ‖Aᵀ.toEuclideanLin.toContinuousLinearMap‖ ρ δ γBar γUnder γP γD σ cInexact μ₀
    let C8 := polyStepsizeConst C7 γBar γUnder γP σ σBar cInexact
    let K : ℕ :=
      Nat.ceil ((Fintype.card n : ℝ) ^ 2 / ((1 - σBar) * C8) * max 0 (Real.log (μ₀ / ε)))
    ∀ j, K ≤ j →
      compMeasure (x j) (s j) ≤ ε ∧
      vecNorm (ppmPrimalResidual A b δ yk (x j) (y j)) ≤ (Fintype.card n : ℝ) * ε / γP ∧
      vecNorm (ppmDualResidual A c ρ xk (x j) (y j) (s j)) ≤ (Fintype.card n : ℝ) * ε / γD := by
  dsimp only
  set nA := ‖A.toEuclideanLin.toContinuousLinearMap‖
  set nAT := ‖Aᵀ.toEuclideanLin.toContinuousLinearMap‖
  set nR := (Fintype.card n : ℝ)
  set C7 := polyQuadConst nA nAT ρ δ γBar γUnder γP γD σ cInexact μ₀
  set C8 := polyStepsizeConst C7 γBar γUnder γP σ σBar cInexact
  set r := (1 - σBar) * (C8 / nR ^ 2)
  have hC7_pos : 0 < C7 := polyQuadConst_pos (norm_nonneg _) (norm_nonneg _) hρ hδ hγBar hγUnder
    hγP hγD hσ hc hμ₀
  have hC8_pos : 0 < C8 := polyStepsizeConst_pos hC7_pos hγBar hγUnder1 hσ hσσBar hinex
  have hC8_le1 : C8 ≤ 1 := polyStepsizeConst_le_one _ _ _ _ _ _ _
  have hn_ge1 : (1 : ℝ) ≤ nR := Nat.one_le_cast.mpr Fintype.card_pos
  have hn_pos : 0 < nR := by linarith
  have h1mσ : 0 < 1 - σBar := by linarith
  have hr_le1 : r ≤ 1 := by
    have hfrac : C8 / nR ^ 2 ≤ 1 := (div_le_one (by nlinarith)).mpr (hC8_le1.trans (by nlinarith))
    nlinarith
  have hstep_lb := hseq.polyMinStepsize_le hρ hδ hγBar hγUnder hγUnder1 hγP hγD hσ hσσBar
    hσBar1.le hc hinex hμ₀ hinit
  have hstep_comp :
      ∀ j, compMeasure (x (j + 1)) (s (j + 1)) ≤ (1 - r) * compMeasure (x j) (s j) := by
    intro j
    have hα_lb : C8 / nR ^ 2 ≤ α j := (hstep_lb j).2.trans (hstep_lb j).1
    have hcoef : 1 - (1 - σBar) * α j ≤ 1 - r := by
      have := mul_le_mul_of_nonneg_left hα_lb h1mσ.le
      linarith
    have hdot_pos : 0 < x j ⬝ᵥ s j := (hseq.mem_nbhd j).dotProduct_pos
    rw [compMeasure_eq_div, compMeasure_eq_div, show (Fintype.card n : ℝ) = nR from rfl]
    calc
      (x (j + 1) ⬝ᵥ s (j + 1)) / nR
          ≤ ((1 - (1 - σBar) * α j) * (x j ⬝ᵥ s j)) / nR :=
          div_le_div_of_nonneg_right (hseq.dotProduct_step_le j) hn_pos.le
      _ ≤ ((1 - r) * (x j ⬝ᵥ s j)) / nR :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hcoef hdot_pos.le) hn_pos.le
      _ = (1 - r) * ((x j ⬝ᵥ s j) / nR) := by ring
  have hgeom := poly_complexity_geometric_decay hr_le1 hstep_comp
  have hdecay : ∀ j, compMeasure (x j) (s j) ≤ (1 - r) ^ j * μ₀ := fun j ↦
    (hgeom j).trans (mul_le_mul_of_nonneg_left hinit (pow_nonneg (by linarith) j))
  have hmain := poly_iteration_complexity (by linarith) hσBar1 hC8_pos hC8_le1 hμ₀ hε hdecay
  intro j hj
  have hμj : compMeasure (x j) (s j) ≤ ε := hmain j hj
  have hdotj : x j ⬝ᵥ s j ≤ nR * ε := by
    rw [compMeasure_eq_div, show (Fintype.card n : ℝ) = nR from rfl, div_le_iff₀ hn_pos] at hμj
    linarith
  refine ⟨hμj, ?_, ?_⟩
  · rw [le_div_iff₀ hγP, mul_comm]
    exact (hseq.mem_nbhd j).primal_bound.trans hdotj
  · rw [le_div_iff₀ hγD, mul_comm]
    exact (hseq.mem_nbhd j).dual_bound.trans hdotj

end PolynomialComplexity


end Papers.arxiv_2307_05186
