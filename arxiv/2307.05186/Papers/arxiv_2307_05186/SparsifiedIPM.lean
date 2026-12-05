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

public import Papers.arxiv_2307_05186.Sparsification

/-!
# Sparsified PS-IPM: Convergence, Polynomial Complexity, and `K₃` Witness

Formalization of Corollary 2 (, Section 5, lines 1176–1198) of
`arXiv:2307.05186v1`, together with a concrete non-vacuity witness on the complete triangle graph
`K₃`:

1. **Sparsified search directions and inexact Newton step bridge**: definitions `sparsifiedDy`,
   `sparsifiedDx`, `sparsifiedDs`, residual `sparsifiedResidual`, and exact equivalence
   `isInexactNewtonStep_sparsified`.
2. **Inexactness constants and residual bounds**: `sparsifiedInexactConst` (`C₁₁`),
   `sparsifiedThresholdBound`, existence `exists_pos_sparsifiedThresholdBound` of a positive
   threshold `C_t > 0`, and residual bounds `vecNorm_sparsifiedResidual_le` and
   `vecNorm_sparsifiedResidual_le_inexact` (`‖S_{ρ,δ} *ᵥ sparsifiedDy - ξ̄_p‖ ≤ cInexact * x ⬝ᵥ s`).
3. **Convergence and polynomial iteration complexity (Corollary 2, )**:
   `sparsified_ipm_well_defined`, non-circular sequence induction `isIPMIterateSeq_of_sparsified`,
   `sparsified_ipm_convergence_dotProduct`, `sparsified_ipm_convergence_solution`, and
   `sparsified_ipm_poly_iteration_complexity`.
4. **Concrete `K₃` non-vacuity witness**: `exists_k3_sparsification_witness` on `K₃` jointly
   realizing `ProbabilityTheory.IsProbDist`, `IsBeckmannFeasible`, `InInfeasibleNbhd`,
   `IsPPMSolution`, `IsAsymptoticSplitting`, `sparsifiedSupport = optimalBasicSet xStar sStar`,
   `Ct ≤ sparsifiedThresholdBound ...`, `IsInexactNewtonStep`, and `sparsified_ipm_well_defined`.

## Main declarations

- Sparsified search directions and residual:
  `Papers.arxiv_2307_05186.sparsifiedDy`,
  `Papers.arxiv_2307_05186.sparsifiedDx`,
  `Papers.arxiv_2307_05186.sparsifiedDs`,
  `Papers.arxiv_2307_05186.sparsifiedResidual`,
  `Papers.arxiv_2307_05186.isInexactNewtonStep_sparsified`.
- Constants, threshold existence, and residual estimates:
  `Papers.arxiv_2307_05186.sparsifiedInexactConst`,
  `Papers.arxiv_2307_05186.sparsifiedInexactConst_pos`,
  `Papers.arxiv_2307_05186.sparsifiedThresholdBound`,
  `Papers.arxiv_2307_05186.exists_pos_sparsifiedThresholdBound`,
  `Papers.arxiv_2307_05186.vecNorm_sparsifiedResidual_le`,
  `Papers.arxiv_2307_05186.vecNorm_sparsifiedResidual_le_inexact`.
- Corollary 2 and `K₃` witness:
  `Papers.arxiv_2307_05186.sparsified_ipm_well_defined`,
  `Papers.arxiv_2307_05186.isIPMIterateSeq_of_sparsified`,
  `Papers.arxiv_2307_05186.sparsified_ipm_convergence_dotProduct`,
  `Papers.arxiv_2307_05186.sparsified_ipm_convergence_solution`,
  `Papers.arxiv_2307_05186.sparsified_ipm_poly_iteration_complexity`,
  `Papers.arxiv_2307_05186.exists_k3_sparsification_witness`.

## Source correspondence

Corresponds to `arXiv:2307.05186v1`, Section 5, Corollary 2 (, lines
1176–1198):
- Search directions and residual: `sparsifiedDy`, `sparsifiedDx`, `sparsifiedDs`,
  `sparsifiedResidual`, `isInexactNewtonStep_sparsified`.
- Constants and residual inexactness: `sparsifiedInexactConst`, `sparsifiedThresholdBound`,
  `exists_pos_sparsifiedThresholdBound`, `vecNorm_sparsifiedResidual_le`,
  `vecNorm_sparsifiedResidual_le_inexact`.
- Sparsified IPM well-definedness, convergence, and polynomial complexity:
  `sparsified_ipm_well_defined`, `isIPMIterateSeq_of_sparsified`,
  `sparsified_ipm_convergence_dotProduct`, `sparsified_ipm_convergence_solution`,
  `sparsified_ipm_poly_iteration_complexity`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2307_05186

open Optimization.InteriorPoint ProbabilityTheory SimpleGraph

/-! ### 1. Sparsified Search Directions and Inexact Newton Residual -/

section SparsifiedDirections

variable {V E : Type*}

/-- Sparsified dual Newton direction
`Δy = (S^{C_tμ}_{ρ,δ})⁻¹ *ᵥ reducedRhsPrimal A b c ρ δ xk yk x y s σ` with `A = graphIncMatrix`.
-/
noncomputable def sparsifiedDy [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (src dst : E → V) (b : V → ℝ) (c : E → ℝ) (Ct μ ρ δ : ℝ)
    (xk : E → ℝ) (yk : V → ℝ) (x : E → ℝ) (y : V → ℝ) (s : E → ℝ) (σ : ℝ) : V → ℝ :=
  let A := graphIncMatrix src dst
  (sparsifiedNormalMatrix A Ct μ ρ δ x s)⁻¹ *ᵥ reducedRhsPrimal A b c ρ δ xk yk x y s σ

/-- Definitional unfolding of `sparsifiedDy`. -/
theorem sparsifiedDy_def [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (src dst : E → V) (b : V → ℝ) (c : E → ℝ) (Ct μ ρ δ : ℝ)
    (xk : E → ℝ) (yk : V → ℝ) (x : E → ℝ) (y : V → ℝ) (s : E → ℝ) (σ : ℝ) :
    sparsifiedDy src dst b c Ct μ ρ δ xk yk x y s σ =
      (sparsifiedNormalMatrix (graphIncMatrix src dst) Ct μ ρ δ x s)⁻¹ *ᵥ
        reducedRhsPrimal (graphIncMatrix src dst) b c ρ δ xk yk x y s σ := rfl

/-- Sparsified primal Newton direction `Δx` recovered from `sparsifiedDy` via
`\eqref{eq:normal_sol_2_bis}`. -/
noncomputable def sparsifiedDx [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (src dst : E → V) (b : V → ℝ) (c : E → ℝ) (Ct μ ρ δ : ℝ)
    (xk : E → ℝ) (yk : V → ℝ) (x : E → ℝ) (y : V → ℝ) (s : E → ℝ) (σ : ℝ) : E → ℝ :=
  let A := graphIncMatrix src dst
  let dy := sparsifiedDy src dst b c Ct μ ρ δ xk yk x y s σ
  (ipmScalingInvDiag x s + ρ • 1)⁻¹ *ᵥ
    (Aᵀ *ᵥ dy + rhsDual A c ρ xk x y s + fun e ↦ rhsComp x s σ e / x e)

/-- Definitional unfolding of `sparsifiedDx`. -/
theorem sparsifiedDx_def [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (src dst : E → V) (b : V → ℝ) (c : E → ℝ) (Ct μ ρ δ : ℝ)
    (xk : E → ℝ) (yk : V → ℝ) (x : E → ℝ) (y : V → ℝ) (s : E → ℝ) (σ : ℝ) :
    sparsifiedDx src dst b c Ct μ ρ δ xk yk x y s σ =
      (ipmScalingInvDiag x s + ρ • 1)⁻¹ *ᵥ
        ((graphIncMatrix src dst)ᵀ *ᵥ sparsifiedDy src dst b c Ct μ ρ δ xk yk x y s σ +
          rhsDual (graphIncMatrix src dst) c ρ xk x y s + fun e ↦ rhsComp x s σ e / x e) := rfl

/-- Sparsified dual-slack Newton direction `Δs` recovered from `sparsifiedDx` via
`\eqref{eq:normal_sol_3_bis}`. -/
noncomputable def sparsifiedDs [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (src dst : E → V) (b : V → ℝ) (c : E → ℝ) (Ct μ ρ δ : ℝ)
    (xk : E → ℝ) (yk : V → ℝ) (x : E → ℝ) (y : V → ℝ) (s : E → ℝ) (σ : ℝ) : E → ℝ :=
  let dx := sparsifiedDx src dst b c Ct μ ρ δ xk yk x y s σ
  fun e ↦ (rhsComp x s σ e - s e * dx e) / x e

/-- Definitional unfolding of `sparsifiedDs`. -/
theorem sparsifiedDs_def [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (src dst : E → V) (b : V → ℝ) (c : E → ℝ) (Ct μ ρ δ : ℝ)
    (xk : E → ℝ) (yk : V → ℝ) (x : E → ℝ) (y : V → ℝ) (s : E → ℝ) (σ : ℝ) :
    sparsifiedDs src dst b c Ct μ ρ δ xk yk x y s σ =
      fun e ↦ (rhsComp x s σ e - s e * sparsifiedDx src dst b c Ct μ ρ δ xk yk x y s σ e) / x e :=
  rfl

/-- Exact-normal-equations discrepancy vector
`ζ := S_{ρ,δ} *ᵥ sparsifiedDy - reducedRhsPrimal` (`main.tex:1191`). -/
noncomputable def sparsifiedResidual [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (src dst : E → V) (b : V → ℝ) (c : E → ℝ) (Ct μ ρ δ : ℝ)
    (xk : E → ℝ) (yk : V → ℝ) (x : E → ℝ) (y : V → ℝ) (s : E → ℝ) (σ : ℝ) : V → ℝ :=
  let A := graphIncMatrix src dst
  regNormalMatrix A ρ δ x s *ᵥ sparsifiedDy src dst b c Ct μ ρ δ xk yk x y s σ -
    reducedRhsPrimal A b c ρ δ xk yk x y s σ

/-- Definitional unfolding of `sparsifiedResidual`. -/
theorem sparsifiedResidual_def [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (src dst : E → V) (b : V → ℝ) (c : E → ℝ) (Ct μ ρ δ : ℝ)
    (xk : E → ℝ) (yk : V → ℝ) (x : E → ℝ) (y : V → ℝ) (s : E → ℝ) (σ : ℝ) :
    sparsifiedResidual src dst b c Ct μ ρ δ xk yk x y s σ =
      regNormalMatrix (graphIncMatrix src dst) ρ δ x s *ᵥ
          sparsifiedDy src dst b c Ct μ ρ δ xk yk x y s σ -
        reducedRhsPrimal (graphIncMatrix src dst) b c ρ δ xk yk x y s σ := rfl

/-- The triple `(sparsifiedDx, sparsifiedDy, sparsifiedDs)` is an exact solution of the inexact
Newton system with primal perturbation `ζ = sparsifiedResidual ...` whenever `0 < ρ` and `x, s > 0`.
-/
theorem isInexactNewtonStep_sparsified [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (src dst : E → V) (b : V → ℝ) (c : E → ℝ) (Ct μ : ℝ) {ρ : ℝ} (δ : ℝ)
    (xk : E → ℝ) (yk : V → ℝ) {x : E → ℝ} (y : V → ℝ) {s : E → ℝ} (σ : ℝ)
    (hρ : 0 < ρ) (hxs : ∀ e, 0 < x e ∧ 0 < s e) :
    IsInexactNewtonStep (graphIncMatrix src dst) b c ρ δ xk yk x y s σ
      (sparsifiedResidual src dst b c Ct μ ρ δ xk yk x y s σ)
      (sparsifiedDx src dst b c Ct μ ρ δ xk yk x y s σ)
      (sparsifiedDy src dst b c Ct μ ρ δ xk yk x y s σ)
      (sparsifiedDs src dst b c Ct μ ρ δ xk yk x y s σ) := by
  rw [isInexactNewtonStep_iff_normal hρ hxs]
  refine ⟨?_, ?_, ?_⟩
  · rw [sparsifiedResidual_def]
    ext v
    simp only [Pi.add_apply, Pi.sub_apply]
    ring
  · rw [sparsifiedDx_def]
  · rw [sparsifiedDs_def]

end SparsifiedDirections

/-! ### 2. Inexactness Constant, Threshold Bound, and Residual Estimates -/

section ResidualBounds

variable {V E : Type*}

/-- Dimension-independent residual constant `C₁₁` from Corollary 2 (`main.tex:1195`):
`(δ + (2 / ρ) * dMax) * (2 * dMax) * reducedRhsPrimalBoundConst √(2 * dMax) ...`. -/
noncomputable def sparsifiedInexactConst
    (dMax ρ δ γBar γUnder γP γD σ μ₀ nReal : ℝ) : ℝ :=
  (δ + (2 / ρ) * dMax) * (2 * dMax) *
    reducedRhsPrimalBoundConst (Real.sqrt (2 * dMax)) ρ γBar γUnder γP γD σ μ₀ nReal

/-- Definitional unfolding of `sparsifiedInexactConst`. -/
theorem sparsifiedInexactConst_def (dMax ρ δ γBar γUnder γP γD σ μ₀ nReal : ℝ) :
    sparsifiedInexactConst dMax ρ δ γBar γUnder γP γD σ μ₀ nReal =
      (δ + (2 / ρ) * dMax) * (2 * dMax) *
        reducedRhsPrimalBoundConst (Real.sqrt (2 * dMax)) ρ γBar γUnder γP γD σ μ₀ nReal :=
  rfl

/-- `sparsifiedInexactConst` is strictly positive whenever `0 < dMax` and standard PS-IPM
parameter hypotheses hold. -/
theorem sparsifiedInexactConst_pos
    {dMax ρ δ γBar γUnder γP γD σ μ₀ nReal : ℝ}
    (hd : 0 < dMax) (hρ : 0 < ρ) (hδ : 0 < δ) (hγBar : 1 < γBar) (hγUnder : 0 < γUnder)
    (hγP : 0 < γP) (hγD : 0 < γD) (hσ : 0 ≤ σ) (hμ₀ : 0 < μ₀) (hn : 0 < nReal) :
    0 < sparsifiedInexactConst dMax ρ δ γBar γUnder γP γD σ μ₀ nReal := by
  rw [sparsifiedInexactConst_def]
  have hc9 := @reducedRhsPrimalBoundConst_pos (Real.sqrt (2 * dMax)) ρ γBar γUnder γP γD σ μ₀ nReal
    (Real.sqrt_nonneg _) hρ hγBar hγUnder hγP hγD hσ hμ₀ hn
  positivity

/-- Uniform sparsification threshold upper bound
`δ² * nReal * cInexact / sparsifiedInexactConst ...` corresponding to `main.tex:1197`. -/
noncomputable def sparsifiedThresholdBound
    (dMax ρ δ γBar γUnder γP γD σ μ₀ nReal cInexact : ℝ) : ℝ :=
  δ ^ 2 * nReal * cInexact / sparsifiedInexactConst dMax ρ δ γBar γUnder γP γD σ μ₀ nReal

/-- Definitional unfolding of `sparsifiedThresholdBound`. -/
theorem sparsifiedThresholdBound_def (dMax ρ δ γBar γUnder γP γD σ μ₀ nReal cInexact : ℝ) :
    sparsifiedThresholdBound dMax ρ δ γBar γUnder γP γD σ μ₀ nReal cInexact =
      δ ^ 2 * nReal * cInexact /
        sparsifiedInexactConst dMax ρ δ γBar γUnder γP γD σ μ₀ nReal := rfl

/-- On any nonempty oriented edge set `E` of a simple graph `G`, `0 < sparsifiedThresholdBound ...`,
so there exists `0 < Ct < sparsifiedThresholdBound ...` as required in Corollary 2. -/
theorem exists_pos_sparsifiedThresholdBound [Fintype V] [Fintype E] [Nonempty E]
    {G : SimpleGraph V} [DecidableRel G.Adj] {src dst : E → V}
    (hG : IsGraphOrientation G src dst) {ρ δ γBar γUnder γP γD σ μ₀ cInexact : ℝ}
    (hρ : 0 < ρ) (hδ : 0 < δ) (hγBar : 1 < γBar) (hγUnder : 0 < γUnder)
    (hγP : 0 < γP) (hγD : 0 < γD) (hσ : 0 ≤ σ) (hc : 0 < cInexact) (hμ₀ : 0 < μ₀) :
    0 < sparsifiedThresholdBound (maxDegree G : ℝ) ρ δ γBar γUnder γP γD σ μ₀
        (Fintype.card E : ℝ) cInexact ∧
      ∃ Ct : ℝ, 0 < Ct ∧
        Ct < sparsifiedThresholdBound (maxDegree G : ℝ) ρ δ γBar γUnder γP γD σ μ₀
          (Fintype.card E : ℝ) cInexact := by
  obtain ⟨e₀⟩ := ‹Nonempty E›
  have hdeg_pos : 0 < maxDegree G := (maxDegree_pos_iff G).mpr ⟨src e₀, dst e₀, hG.adj e₀⟩
  have hd_pos : (0 : ℝ) < (maxDegree G : ℝ) := Nat.cast_pos.mpr hdeg_pos
  have hn_pos : (0 : ℝ) < (Fintype.card E : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hC11 := sparsifiedInexactConst_pos hd_pos hρ hδ hγBar hγUnder hγP hγD hσ hμ₀ hn_pos
  have hpos :
      0 < sparsifiedThresholdBound (maxDegree G : ℝ) ρ δ γBar γUnder γP γD σ μ₀
        (Fintype.card E : ℝ) cInexact := by
    rw [sparsifiedThresholdBound_def]
    exact div_pos (by positivity) hC11
  exact ⟨hpos, _ / 2, half_pos hpos, half_lt_self hpos⟩

private lemma vecNorm_mulVec_le_opNorm_local [Fintype V] [DecidableEq V]
    (M : Matrix V V ℝ) (v : V → ℝ) :
    vecNorm (M *ᵥ v) ≤ ‖M.toEuclideanLin.toContinuousLinearMap‖ * vecNorm v := by
  have hsq : ∀ u : V → ℝ, vecNorm u ^ 2 = ‖(WithLp.equiv 2 (V → ℝ)).symm u‖ ^ 2 := fun u ↦ by
    rw [vecNorm_sq, EuclideanSpace.norm_sq_eq]; simp [dotProduct, sq]
  have hnorm : ∀ u : V → ℝ, vecNorm u = ‖(WithLp.equiv 2 (V → ℝ)).symm u‖ := fun u ↦
    le_antisymm (le_of_sq_le_sq (hsq u).le (norm_nonneg _))
      (le_of_sq_le_sq (hsq u).ge (vecNorm_nonneg u))
  rw [hnorm (M *ᵥ v), hnorm v]
  simpa only [LinearMap.coe_toContinuousLinearMap', Matrix.toLpLin_apply,
    WithLp.equiv_symm_apply, WithLp.ofLp_toLp] using
    M.toEuclideanLin.toContinuousLinearMap.le_opNorm ((WithLp.equiv 2 (V → ℝ)).symm v)

private lemma reducedRhsPrimalBoundConst_mono_nA {nA₁ nA₂ ρ γBar γUnder γP γD σ μ₀ nReal : ℝ}
    (hnA : nA₁ ≤ nA₂) (hρ : 0 < ρ) (hγBar : 1 < γBar) (hγUnder : 0 < γUnder)
    (hγD : 0 < γD) (hσ : 0 ≤ σ) (hμ₀ : 0 ≤ μ₀) (hn : 0 ≤ nReal) :
    reducedRhsPrimalBoundConst nA₁ ρ γBar γUnder γP γD σ μ₀ nReal ≤
      reducedRhsPrimalBoundConst nA₂ ρ γBar γUnder γP γD σ μ₀ nReal := by
  rw [reducedRhsPrimalBoundConst_def, reducedRhsPrimalBoundConst_def]
  have hfac_nn : 0 ≤ (μ₀ * nReal) / (ρ * γD) +
      (1 / (2 * Real.sqrt ρ)) * (Real.sqrt γBar + σ / Real.sqrt γUnder) *
        Real.sqrt (μ₀ * nReal) := by
    have hγBar_pos : 0 < γBar := by linarith
    positivity
  linarith [mul_le_mul_of_nonneg_right hnA hfac_nn]

/-- Residual norm bound at any iterate `(x, y, s) ∈ InInfeasibleNbhd` with `compMeasure x s ≤ μ₀`:
`vecNorm (sparsifiedResidual ...) ≤ sparsifiedInexactConst ... * (truncThreshold Ct μ ρ / δ²)`,
where `μ = compMeasure x s`. -/
theorem vecNorm_sparsifiedResidual_le [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    [Nonempty E] {G : SimpleGraph V} [DecidableRel G.Adj] {src dst : E → V}
    (hG : IsGraphOrientation G src dst) {b : V → ℝ} {c : E → ℝ} {Ct ρ δ : ℝ}
    {xk : E → ℝ} {yk : V → ℝ} {γBar γUnder γP γD σ μ₀ : ℝ}
    {x : E → ℝ} {y : V → ℝ} {s : E → ℝ}
    (hCt : 0 ≤ Ct) (hρ : 0 < ρ) (hδ : 0 < δ) (hγBar : 1 < γBar) (hγUnder : 0 < γUnder)
    (hγP : 0 < γP) (hγD : 0 < γD) (hσ : 0 ≤ σ) (hμ₀ : 0 < μ₀)
    (hnbhd : InInfeasibleNbhd (graphIncMatrix src dst) b c ρ δ xk yk γBar γUnder γP γD x y s)
    (hμle : compMeasure x s ≤ μ₀) :
    vecNorm (sparsifiedResidual src dst b c Ct (compMeasure x s) ρ δ xk yk x y s σ) ≤
      sparsifiedInexactConst (maxDegree G : ℝ) ρ δ γBar γUnder γP γD σ μ₀
          (Fintype.card E : ℝ) *
        (truncThreshold Ct (compMeasure x s) ρ / δ ^ 2) := by
  set A := graphIncMatrix src dst
  set S := regNormalMatrix A ρ δ x s
  set SHat := sparsifiedNormalMatrix A Ct (compMeasure x s) ρ δ x s
  set ξBar := reducedRhsPrimal A b c ρ δ xk yk x y s σ
  set ψ := SHat⁻¹ *ᵥ ξBar - S⁻¹ *ᵥ ξBar
  have hxs := hnbhd.xs_pos
  have hμ_pos : 0 < compMeasure x s := hnbhd.compMeasure_pos
  have hS_det : IsUnit S.det :=
    (Matrix.isUnit_iff_isUnit_det S).mp (isUnit_regNormalMatrix A hρ hδ hxs)
  have hres_eq : sparsifiedResidual src dst b c Ct (compMeasure x s) ρ δ xk yk x y s σ =
      S *ᵥ ψ := by
    rw [sparsifiedResidual_def,
      show sparsifiedDy src dst b c Ct (compMeasure x s) ρ δ xk yk x y s σ =
        SHat⁻¹ *ᵥ ξBar from rfl,
      show ψ = SHat⁻¹ *ᵥ ξBar - S⁻¹ *ᵥ ξBar from rfl,
      Matrix.mulVec_sub]
    have hSinv : S *ᵥ (S⁻¹ *ᵥ ξBar) = ξBar := by
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv S hS_det, Matrix.one_mulVec]
    rw [hSinv]
  rw [hres_eq]
  have hSψ := vecNorm_mulVec_le_opNorm_local S ψ
  have hS_op := l2_opNorm_regNormalMatrix_le hG hρ hδ.le hxs
  have hψ_le := vecNorm_sparsified_inv_sub_regNormal_inv_le hG Ct (compMeasure x s)
    hCt hμ_pos.le hρ hδ hxs ξBar
  have hξ_le := vecNorm_reducedRhsPrimal_le hρ hγBar hγUnder hγP hγD hσ hμ₀ hnbhd hμle
  have hA_op := l2_opNorm_graphIncMatrix_le hG
  have hC9_mono := reducedRhsPrimalBoundConst_mono_nA (γP := γP) (nReal := (Fintype.card E : ℝ))
    hA_op hρ hγBar hγUnder hγD hσ hμ₀.le (Nat.cast_nonneg _)
  set dMax := (maxDegree G : ℝ)
  set C9 := reducedRhsPrimalBoundConst (Real.sqrt (2 * dMax)) ρ γBar γUnder γP γD σ μ₀
    (Fintype.card E : ℝ)
  have hξ_bound : vecNorm ξBar ≤ C9 := hξ_le.trans hC9_mono
  have hC9_nn : 0 ≤ C9 := (vecNorm_nonneg ξBar).trans hξ_bound
  have hT_nn : 0 ≤ truncThreshold Ct (compMeasure x s) ρ :=
    truncThreshold_nonneg hCt hμ_pos.le hρ.le
  have hψ_bound : vecNorm ψ ≤ (2 * dMax / δ ^ 2) * truncThreshold Ct (compMeasure x s) ρ * C9 := by
    calc vecNorm ψ ≤ (2 * dMax / δ ^ 2) * truncThreshold Ct (compMeasure x s) ρ * vecNorm ξBar :=
          hψ_le
      _ ≤ (2 * dMax / δ ^ 2) * truncThreshold Ct (compMeasure x s) ρ * C9 :=
          mul_le_mul_of_nonneg_left hξ_bound (by positivity)
  have hfin :
      ‖S.toEuclideanLin.toContinuousLinearMap‖ * vecNorm ψ ≤
        (δ + (2 / ρ) * dMax) * ((2 * dMax / δ ^ 2) * truncThreshold Ct (compMeasure x s) ρ * C9) :=
    mul_le_mul hS_op hψ_bound (vecNorm_nonneg ψ) (by positivity)
  refine (hSψ.trans hfin).trans_eq ?_
  rw [sparsifiedInexactConst_def]
  ring

/-- Inexactness verification (`main.tex:1195–1197`): whenever `0 ≤ Ct` and
`Ct ≤ (1 + ρ * compMeasure x s) * sparsifiedThresholdBound ...` (in particular, whenever
`Ct ≤ sparsifiedThresholdBound ...`), the sparsified residual satisfies the inexactness condition
`vecNorm (sparsifiedResidual ...) ≤ cInexact * (x ⬝ᵥ s)`. -/
theorem vecNorm_sparsifiedResidual_le_inexact [Fintype V] [Fintype E] [DecidableEq V]
    [DecidableEq E] [Nonempty E] {G : SimpleGraph V} [DecidableRel G.Adj] {src dst : E → V}
    (hG : IsGraphOrientation G src dst) {b : V → ℝ} {c : E → ℝ} {Ct ρ δ : ℝ}
    {xk : E → ℝ} {yk : V → ℝ} {γBar γUnder γP γD σ cInexact μ₀ : ℝ}
    {x : E → ℝ} {y : V → ℝ} {s : E → ℝ}
    (hCt : 0 ≤ Ct) (hρ : 0 < ρ) (hδ : 0 < δ) (hγBar : 1 < γBar) (hγUnder : 0 < γUnder)
    (hγP : 0 < γP) (hγD : 0 < γD) (hσ : 0 ≤ σ) (hμ₀ : 0 < μ₀)
    (hnbhd : InInfeasibleNbhd (graphIncMatrix src dst) b c ρ δ xk yk γBar γUnder γP γD x y s)
    (hμle : compMeasure x s ≤ μ₀)
    (hCt_ub : Ct ≤ (1 + ρ * compMeasure x s) *
      sparsifiedThresholdBound (maxDegree G : ℝ) ρ δ γBar γUnder γP γD σ μ₀
        (Fintype.card E : ℝ) cInexact) :
    vecNorm (sparsifiedResidual src dst b c Ct (compMeasure x s) ρ δ xk yk x y s σ) ≤
      cInexact * (x ⬝ᵥ s) := by
  obtain ⟨e₀⟩ := ‹Nonempty E›
  have hd_pos : (0 : ℝ) < (maxDegree G : ℝ) :=
    Nat.cast_pos.mpr ((maxDegree_pos_iff G).mpr ⟨src e₀, dst e₀, hG.adj e₀⟩)
  have hn_pos : (0 : ℝ) < (Fintype.card E : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hC11_pos :
      0 < sparsifiedInexactConst (maxDegree G : ℝ) ρ δ γBar γUnder γP γD σ μ₀
        (Fintype.card E : ℝ) :=
    sparsifiedInexactConst_pos hd_pos hρ hδ hγBar hγUnder hγP hγD hσ hμ₀ hn_pos
  have hμ_pos : 0 < compMeasure x s := hnbhd.compMeasure_pos
  have h1ρμ_pos : 0 < 1 + ρ * compMeasure x s := by positivity
  have hbase := vecNorm_sparsifiedResidual_le hG hCt hρ hδ hγBar hγUnder hγP hγD hσ hμ₀ hnbhd hμle
  have hT_ub :
      truncThreshold Ct (compMeasure x s) ρ ≤
        sparsifiedThresholdBound (maxDegree G : ℝ) ρ δ γBar γUnder γP γD σ μ₀
          (Fintype.card E : ℝ) cInexact * compMeasure x s := by
    rw [truncThreshold_def, div_le_iff₀ h1ρμ_pos]
    calc Ct * compMeasure x s
        ≤ ((1 + ρ * compMeasure x s) *
            sparsifiedThresholdBound (maxDegree G : ℝ) ρ δ γBar γUnder γP γD σ μ₀
              (Fintype.card E : ℝ) cInexact) * compMeasure x s :=
          mul_le_mul_of_nonneg_right hCt_ub hμ_pos.le
      _ = sparsifiedThresholdBound (maxDegree G : ℝ) ρ δ γBar γUnder γP γD σ μ₀
            (Fintype.card E : ℝ) cInexact * compMeasure x s * (1 + ρ * compMeasure x s) := by ring
  have hprod :
      sparsifiedInexactConst (maxDegree G : ℝ) ρ δ γBar γUnder γP γD σ μ₀
          (Fintype.card E : ℝ) *
        (truncThreshold Ct (compMeasure x s) ρ / δ ^ 2) ≤
      cInexact * (x ⬝ᵥ s) := by
    have hstep1 :
        sparsifiedInexactConst (maxDegree G : ℝ) ρ δ γBar γUnder γP γD σ μ₀
            (Fintype.card E : ℝ) *
          (truncThreshold Ct (compMeasure x s) ρ / δ ^ 2) ≤
        sparsifiedInexactConst (maxDegree G : ℝ) ρ δ γBar γUnder γP γD σ μ₀
            (Fintype.card E : ℝ) *
          ((sparsifiedThresholdBound (maxDegree G : ℝ) ρ δ γBar γUnder γP γD σ μ₀
              (Fintype.card E : ℝ) cInexact * compMeasure x s) / δ ^ 2) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hT_ub (sq_nonneg δ)) hC11_pos.le
    refine hstep1.trans_eq ?_
    rw [sparsifiedThresholdBound_def, compMeasure_eq_div]
    field_simp [hC11_pos.ne', hδ.ne', hn_pos.ne']
  exact hbase.trans hprod

end ResidualBounds

/-! ### 3. Convergence and Polynomial Complexity of the Sparsified PS-IPM (Corollary 2) -/

section Corollary2

variable {V E : Type*}

/-- Single-step well-definedness of the sparsified PS-IPM (Corollary 2, ):
whenever `0 ≤ Ct ≤ sparsifiedThresholdBound ...` (or
`Ct ≤ (1 + ρ * μ) * sparsifiedThresholdBound ...`), the sparsified Newton step
`(sparsifiedDx, sparsifiedDy, sparsifiedDs)` admits a strictly positive admissible stepsize interval
`[0, αHat]` preserving `InInfeasibleNbhd` and Armijo decrease. -/
theorem sparsified_ipm_well_defined [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    [Nonempty E] {G : SimpleGraph V} [DecidableRel G.Adj] {src dst : E → V}
    (hG : IsGraphOrientation G src dst) {b : V → ℝ} {c : E → ℝ} {Ct ρ δ : ℝ}
    {xk : E → ℝ} {yk : V → ℝ} {γBar γUnder γP γD σ σBar cInexact μ₀ : ℝ}
    {x : E → ℝ} {y : V → ℝ} {s : E → ℝ}
    (hCt : 0 ≤ Ct) (hρ : 0 < ρ) (hδ : 0 < δ)
    (hγBar : 1 < γBar) (hγUnder : 0 < γUnder) (hγUnder1 : γUnder < 1)
    (hγP : 0 < γP) (hγD : 0 < γD) (hσ : 0 < σ) (hσσBar : σ < σBar)
    (hc : 0 ≤ cInexact) (hinex : γP * cInexact < σ) (hμ₀ : 0 < μ₀)
    (hnbhd : InInfeasibleNbhd (graphIncMatrix src dst) b c ρ δ xk yk γBar γUnder γP γD x y s)
    (hμle : compMeasure x s ≤ μ₀)
    (hCt_ub : Ct ≤ sparsifiedThresholdBound (maxDegree G : ℝ) ρ δ γBar γUnder γP γD σ μ₀
      (Fintype.card E : ℝ) cInexact)
    (hnot : NotBoundaryPPMSolution (graphIncMatrix src dst) b c ρ δ xk yk x y s
      (sparsifiedDx src dst b c Ct (compMeasure x s) ρ δ xk yk x y s σ)
      (sparsifiedDy src dst b c Ct (compMeasure x s) ρ δ xk yk x y s σ)
      (sparsifiedDs src dst b c Ct (compMeasure x s) ρ δ xk yk x y s σ)) :
    let dx := sparsifiedDx src dst b c Ct (compMeasure x s) ρ δ xk yk x y s σ
    let dy := sparsifiedDy src dst b c Ct (compMeasure x s) ρ δ xk yk x y s σ
    let ds := sparsifiedDs src dst b c Ct (compMeasure x s) ρ δ xk yk x y s σ
    ∃ αHat : ℝ, 0 < αHat ∧ αHat ≤ 1 ∧
      (∀ i, dx i < 0 → αHat < -x i / dx i) ∧ (∀ i, ds i < 0 → αHat < -s i / ds i) ∧
      ∀ α : ℝ, 0 ≤ α → α ≤ αHat →
        IsStepAdmissible (graphIncMatrix src dst) b c ρ δ xk yk γBar γUnder γP γD σBar
          x y s dx dy ds α := by
  dsimp only
  have hstep := isInexactNewtonStep_sparsified src dst b c Ct (compMeasure x s) δ xk yk y σ
    hρ hnbhd.xs_pos
  have hCt_scaled :
      Ct ≤ (1 + ρ * compMeasure x s) *
        sparsifiedThresholdBound (maxDegree G : ℝ) ρ δ γBar γUnder γP γD σ μ₀
          (Fintype.card E : ℝ) cInexact := by
    have hμ_nn : 0 ≤ compMeasure x s := hnbhd.compMeasure_pos.le
    have hsb_nn :
        0 ≤ sparsifiedThresholdBound (maxDegree G : ℝ) ρ δ γBar γUnder γP γD σ μ₀
          (Fintype.card E : ℝ) cInexact := by
      have hC11 : 0 < sparsifiedInexactConst (maxDegree G : ℝ) ρ δ γBar γUnder γP γD σ μ₀
          (Fintype.card E : ℝ) :=
        sparsifiedInexactConst_pos (Nat.cast_pos.mpr ((maxDegree_pos_iff G).mpr
          ⟨src (Classical.arbitrary E), dst (Classical.arbitrary E),
            hG.adj (Classical.arbitrary E)⟩))
          hρ hδ hγBar hγUnder hγP hγD hσ.le hμ₀ (Nat.cast_pos.mpr Fintype.card_pos)
      rw [sparsifiedThresholdBound_def]
      exact div_nonneg (by positivity) hC11.le
    exact hCt_ub.trans (le_mul_of_one_le_left hsb_nn (by linarith [mul_nonneg hρ.le hμ_nn]))
  have hζ := vecNorm_sparsifiedResidual_le_inexact hG hCt hρ hδ hγBar hγUnder hγP hγD hσ.le hμ₀
    hnbhd hμle hCt_scaled
  exact ipm_well_defined hγBar hγUnder hγUnder1 hγP hγD hσ hσσBar hinex hnbhd hstep hζ hnot

/-- Non-circular construction of an `IsIPMIterateSeq` from any sparsified PS-IPM trajectory
satisfying `Ct ≤ sparsifiedThresholdBound ...` (`main.tex:1197`): inductively establishes
`InInfeasibleNbhd` and `compMeasure (x j) (s j) ≤ μ₀` at every iteration `j`, yielding
`IsInexactNewtonStep` and the `cInexact * (x j ⬝ᵥ s j)` residual bound without assuming
`IsIPMIterateSeq`. -/
theorem isIPMIterateSeq_of_sparsified [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    [Nonempty E] {G : SimpleGraph V} [DecidableRel G.Adj] {src dst : E → V}
    (hG : IsGraphOrientation G src dst) {b : V → ℝ} {c : E → ℝ} {Ct ρ δ : ℝ}
    {xk : E → ℝ} {yk : V → ℝ} {γBar γUnder γP γD σ σBar cInexact μ₀ : ℝ}
    {x s : ℕ → E → ℝ} {y : ℕ → V → ℝ} {α : ℕ → ℝ}
    (hCt : 0 ≤ Ct) (hρ : 0 < ρ) (hδ : 0 < δ) (hγBar : 1 < γBar) (hγUnder : 0 < γUnder)
    (hγP : 0 < γP) (hγD : 0 < γD) (hσ : 0 ≤ σ) (hσBar1 : σBar ≤ 1) (hc : 0 ≤ cInexact)
    (hμ₀ : 0 < μ₀)
    (hCt_ub : Ct ≤ sparsifiedThresholdBound (maxDegree G : ℝ) ρ δ γBar γUnder γP γD σ μ₀
      (Fintype.card E : ℝ) cInexact)
    (hinit_nbhd :
      InInfeasibleNbhd (graphIncMatrix src dst) b c ρ δ xk yk γBar γUnder γP γD (x 0) (y 0) (s 0))
    (hinit_μ : compMeasure (x 0) (s 0) ≤ μ₀)
    (hnot : ∀ j : ℕ,
      NotBoundaryPPMSolution (graphIncMatrix src dst) b c ρ δ xk yk (x j) (y j) (s j)
        (sparsifiedDx src dst b c Ct (compMeasure (x j) (s j)) ρ δ xk yk (x j) (y j) (s j) σ)
        (sparsifiedDy src dst b c Ct (compMeasure (x j) (s j)) ρ δ xk yk (x j) (y j) (s j) σ)
        (sparsifiedDs src dst b c Ct (compMeasure (x j) (s j)) ρ δ xk yk (x j) (y j) (s j) σ))
    (hα_bounds : ∀ j : ℕ, 0 ≤ α j ∧ α j ≤ 1)
    (hadm : ∀ j : ℕ, ∀ t : ℝ, 0 ≤ t → t ≤ α j →
      IsStepAdmissible (graphIncMatrix src dst) b c ρ δ xk yk γBar γUnder γP γD σBar
        (x j) (y j) (s j)
        (sparsifiedDx src dst b c Ct (compMeasure (x j) (s j)) ρ δ xk yk (x j) (y j) (s j) σ)
        (sparsifiedDy src dst b c Ct (compMeasure (x j) (s j)) ρ δ xk yk (x j) (y j) (s j) σ)
        (sparsifiedDs src dst b c Ct (compMeasure (x j) (s j)) ρ δ xk yk (x j) (y j) (s j) σ) t)
    (hmax : ∀ j : ℕ, ∀ a : ℝ, 0 ≤ a → a ≤ 1 →
      (∀ t : ℝ, 0 ≤ t → t ≤ a →
        IsStepAdmissible (graphIncMatrix src dst) b c ρ δ xk yk γBar γUnder γP γD σBar
          (x j) (y j) (s j)
          (sparsifiedDx src dst b c Ct (compMeasure (x j) (s j)) ρ δ xk yk (x j) (y j) (s j) σ)
          (sparsifiedDy src dst b c Ct (compMeasure (x j) (s j)) ρ δ xk yk (x j) (y j) (s j) σ)
          (sparsifiedDs src dst b c Ct (compMeasure (x j) (s j)) ρ δ xk yk (x j) (y j) (s j) σ)
          t) → a ≤ α j)
    (hx_next : ∀ j : ℕ, x (j + 1) = x j + α j •
      sparsifiedDx src dst b c Ct (compMeasure (x j) (s j)) ρ δ xk yk (x j) (y j) (s j) σ)
    (hy_next : ∀ j : ℕ, y (j + 1) = y j + α j •
      sparsifiedDy src dst b c Ct (compMeasure (x j) (s j)) ρ δ xk yk (x j) (y j) (s j) σ)
    (hs_next : ∀ j : ℕ, s (j + 1) = s j + α j •
      sparsifiedDs src dst b c Ct (compMeasure (x j) (s j)) ρ δ xk yk (x j) (y j) (s j) σ) :
    IsIPMIterateSeq (graphIncMatrix src dst) b c ρ δ xk yk γBar γUnder γP γD σ σBar cInexact
      x s
      (fun j ↦
        sparsifiedDx src dst b c Ct (compMeasure (x j) (s j)) ρ δ xk yk (x j) (y j) (s j) σ)
      (fun j ↦
        sparsifiedDs src dst b c Ct (compMeasure (x j) (s j)) ρ δ xk yk (x j) (y j) (s j) σ)
      y
      (fun j ↦
        sparsifiedDy src dst b c Ct (compMeasure (x j) (s j)) ρ δ xk yk (x j) (y j) (s j) σ)
      (fun j ↦
        sparsifiedResidual src dst b c Ct (compMeasure (x j) (s j)) ρ δ xk yk (x j) (y j) (s j) σ)
      α := by
  have hn_pos : (0 : ℝ) < (Fintype.card E : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hinv : ∀ j : ℕ,
      InInfeasibleNbhd (graphIncMatrix src dst) b c ρ δ xk yk γBar γUnder γP γD
        (x j) (y j) (s j) ∧
      compMeasure (x j) (s j) ≤ μ₀ := by
    intro j
    induction j with
    | zero => exact ⟨hinit_nbhd, hinit_μ⟩
    | succ k ih =>
      obtain ⟨hnb_k, hμ_k⟩ := ih
      have hadm_k := hadm k (α k) (hα_bounds k).1 le_rfl
      have hnb_succ :
          InInfeasibleNbhd (graphIncMatrix src dst) b c ρ δ xk yk γBar γUnder γP γD
            (x (k + 1)) (y (k + 1)) (s (k + 1)) := by
        rw [hx_next k, hy_next k, hs_next k]
        exact hadm_k.nbhd
      have hdot_nn : 0 ≤ x k ⬝ᵥ s k := hnb_k.dotProduct_pos.le
      have hcoef : 1 - (1 - σBar) * α k ≤ 1 := by
        linarith [mul_nonneg (sub_nonneg.mpr hσBar1) (hα_bounds k).1]
      have hdot_le : x (k + 1) ⬝ᵥ s (k + 1) ≤ x k ⬝ᵥ s k := by
        rw [hx_next k, hs_next k]
        exact hadm_k.dotProduct_le.trans (by simpa using mul_le_mul_of_nonneg_right hcoef hdot_nn)
      have hμ_succ : compMeasure (x (k + 1)) (s (k + 1)) ≤ μ₀ := by
        rw [compMeasure_eq_div, div_le_iff₀ hn_pos]
        rw [compMeasure_eq_div, div_le_iff₀ hn_pos] at hμ_k
        exact hdot_le.trans hμ_k
      exact ⟨hnb_succ, hμ_succ⟩
  have hsb_nn :
      0 ≤ sparsifiedThresholdBound (maxDegree G : ℝ) ρ δ γBar γUnder γP γD σ μ₀
        (Fintype.card E : ℝ) cInexact := by
    obtain ⟨e₀⟩ := ‹Nonempty E›
    have hC11 : 0 < sparsifiedInexactConst (maxDegree G : ℝ) ρ δ γBar γUnder γP γD σ μ₀
        (Fintype.card E : ℝ) :=
      sparsifiedInexactConst_pos (Nat.cast_pos.mpr ((maxDegree_pos_iff G).mpr
        ⟨src e₀, dst e₀, hG.adj e₀⟩)) hρ hδ hγBar hγUnder hγP hγD hσ hμ₀ hn_pos
    rw [sparsifiedThresholdBound_def]
    exact div_nonneg (mul_nonneg (mul_nonneg (sq_nonneg δ) hn_pos.le) hc) hC11.le
  rw [isIPMIterateSeq_iff]
  refine ⟨hinit_nbhd, fun j ↦ ?_⟩
  obtain ⟨hnb_j, hμ_j⟩ := hinv j
  have hstep_j := isInexactNewtonStep_sparsified src dst b c Ct (compMeasure (x j) (s j)) δ
    xk yk (y j) σ hρ hnb_j.xs_pos
  have hCt_scaled :
      Ct ≤ (1 + ρ * compMeasure (x j) (s j)) *
        sparsifiedThresholdBound (maxDegree G : ℝ) ρ δ γBar γUnder γP γD σ μ₀
          (Fintype.card E : ℝ) cInexact :=
    hCt_ub.trans (le_mul_of_one_le_left hsb_nn
      (by linarith [mul_nonneg hρ.le hnb_j.compMeasure_pos.le]))
  have hζ_j := vecNorm_sparsifiedResidual_le_inexact hG hCt hρ hδ hγBar hγUnder hγP hγD hσ hμ₀
    hnb_j hμ_j hCt_scaled
  exact ⟨hstep_j, hζ_j, hnot j, (hα_bounds j).1, (hα_bounds j).2, hadm j, hmax j,
    hx_next j, hy_next j, hs_next j⟩

/-- **Corollary 2 (, complementarity convergence)**: under the threshold
bound `Ct ≤ sparsifiedThresholdBound ...`, the sparsified PS-IPM satisfies
`x j ⬝ᵥ s j → 0`. -/
theorem sparsified_ipm_convergence_dotProduct [Fintype V] [Fintype E] [DecidableEq V]
    [DecidableEq E] [Nonempty E] {G : SimpleGraph V} [DecidableRel G.Adj] {src dst : E → V}
    (hG : IsGraphOrientation G src dst) {b : V → ℝ} {c : E → ℝ} {Ct ρ δ : ℝ}
    {xk : E → ℝ} {yk : V → ℝ} {γBar γUnder γP γD σ σBar cInexact μ₀ : ℝ}
    {x s : ℕ → E → ℝ} {y : ℕ → V → ℝ} {α : ℕ → ℝ}
    (hCt : 0 ≤ Ct) (hρ : 0 < ρ) (hδ : 0 < δ)
    (hγBar : 1 < γBar) (hγUnder : 0 < γUnder) (hγUnder1 : γUnder < 1)
    (hγP : 0 < γP) (hγD : 0 < γD) (hσ : 0 < σ) (hσσBar : σ < σBar) (hσBar1 : σBar < 1)
    (hc : 0 ≤ cInexact) (hinex : γP * cInexact < σ) (hμ₀ : 0 < μ₀)
    (hCt_ub : Ct ≤ sparsifiedThresholdBound (maxDegree G : ℝ) ρ δ γBar γUnder γP γD σ μ₀
      (Fintype.card E : ℝ) cInexact)
    (hinit_nbhd :
      InInfeasibleNbhd (graphIncMatrix src dst) b c ρ δ xk yk γBar γUnder γP γD (x 0) (y 0) (s 0))
    (hinit_μ : compMeasure (x 0) (s 0) ≤ μ₀)
    (hnot : ∀ j : ℕ,
      NotBoundaryPPMSolution (graphIncMatrix src dst) b c ρ δ xk yk (x j) (y j) (s j)
        (sparsifiedDx src dst b c Ct (compMeasure (x j) (s j)) ρ δ xk yk (x j) (y j) (s j) σ)
        (sparsifiedDy src dst b c Ct (compMeasure (x j) (s j)) ρ δ xk yk (x j) (y j) (s j) σ)
        (sparsifiedDs src dst b c Ct (compMeasure (x j) (s j)) ρ δ xk yk (x j) (y j) (s j) σ))
    (hα_bounds : ∀ j : ℕ, 0 ≤ α j ∧ α j ≤ 1)
    (hadm : ∀ j : ℕ, ∀ t : ℝ, 0 ≤ t → t ≤ α j →
      IsStepAdmissible (graphIncMatrix src dst) b c ρ δ xk yk γBar γUnder γP γD σBar
        (x j) (y j) (s j)
        (sparsifiedDx src dst b c Ct (compMeasure (x j) (s j)) ρ δ xk yk (x j) (y j) (s j) σ)
        (sparsifiedDy src dst b c Ct (compMeasure (x j) (s j)) ρ δ xk yk (x j) (y j) (s j) σ)
        (sparsifiedDs src dst b c Ct (compMeasure (x j) (s j)) ρ δ xk yk (x j) (y j) (s j) σ) t)
    (hmax : ∀ j : ℕ, ∀ a : ℝ, 0 ≤ a → a ≤ 1 →
      (∀ t : ℝ, 0 ≤ t → t ≤ a →
        IsStepAdmissible (graphIncMatrix src dst) b c ρ δ xk yk γBar γUnder γP γD σBar
          (x j) (y j) (s j)
          (sparsifiedDx src dst b c Ct (compMeasure (x j) (s j)) ρ δ xk yk (x j) (y j) (s j) σ)
          (sparsifiedDy src dst b c Ct (compMeasure (x j) (s j)) ρ δ xk yk (x j) (y j) (s j) σ)
          (sparsifiedDs src dst b c Ct (compMeasure (x j) (s j)) ρ δ xk yk (x j) (y j) (s j) σ)
          t) → a ≤ α j)
    (hx_next : ∀ j : ℕ, x (j + 1) = x j + α j •
      sparsifiedDx src dst b c Ct (compMeasure (x j) (s j)) ρ δ xk yk (x j) (y j) (s j) σ)
    (hy_next : ∀ j : ℕ, y (j + 1) = y j + α j •
      sparsifiedDy src dst b c Ct (compMeasure (x j) (s j)) ρ δ xk yk (x j) (y j) (s j) σ)
    (hs_next : ∀ j : ℕ, s (j + 1) = s j + α j •
      sparsifiedDs src dst b c Ct (compMeasure (x j) (s j)) ρ δ xk yk (x j) (y j) (s j) σ) :
    Filter.Tendsto (fun j ↦ x j ⬝ᵥ s j) Filter.atTop (nhds 0) :=
  ipm_convergence_dotProduct hρ hδ hγBar hγUnder hγUnder1 hγP hγD hσ hσσBar hσBar1 hinex
    (isIPMIterateSeq_of_sparsified hG hCt hρ hδ hγBar hγUnder hγP hγD hσ.le hσBar1.le hc hμ₀
      hCt_ub hinit_nbhd hinit_μ hnot hα_bounds hadm hmax hx_next hy_next hs_next)

/-- **Corollary 2 (, iterate convergence)**: under the threshold bound
`Ct ≤ sparsifiedThresholdBound ...`, the sparsified PS-IPM iterates `(x j, y j, s j)` converge to
the unique KKT solution of the regularized PPM subproblem. -/
theorem sparsified_ipm_convergence_solution [Fintype V] [Fintype E] [DecidableEq V]
    [DecidableEq E] [Nonempty E] {G : SimpleGraph V} [DecidableRel G.Adj] {src dst : E → V}
    (hG : IsGraphOrientation G src dst) {b : V → ℝ} {c : E → ℝ} {Ct ρ δ : ℝ}
    {xk : E → ℝ} {yk : V → ℝ} {γBar γUnder γP γD σ σBar cInexact μ₀ : ℝ}
    {x s : ℕ → E → ℝ} {y : ℕ → V → ℝ} {α : ℕ → ℝ}
    (hCt : 0 ≤ Ct) (hρ : 0 < ρ) (hδ : 0 < δ)
    (hγBar : 1 < γBar) (hγUnder : 0 < γUnder) (hγUnder1 : γUnder < 1)
    (hγP : 0 < γP) (hγD : 0 < γD) (hσ : 0 < σ) (hσσBar : σ < σBar) (hσBar1 : σBar < 1)
    (hc : 0 ≤ cInexact) (hinex : γP * cInexact < σ) (hμ₀ : 0 < μ₀)
    (hCt_ub : Ct ≤ sparsifiedThresholdBound (maxDegree G : ℝ) ρ δ γBar γUnder γP γD σ μ₀
      (Fintype.card E : ℝ) cInexact)
    (hinit_nbhd :
      InInfeasibleNbhd (graphIncMatrix src dst) b c ρ δ xk yk γBar γUnder γP γD (x 0) (y 0) (s 0))
    (hinit_μ : compMeasure (x 0) (s 0) ≤ μ₀)
    (hnot : ∀ j : ℕ,
      NotBoundaryPPMSolution (graphIncMatrix src dst) b c ρ δ xk yk (x j) (y j) (s j)
        (sparsifiedDx src dst b c Ct (compMeasure (x j) (s j)) ρ δ xk yk (x j) (y j) (s j) σ)
        (sparsifiedDy src dst b c Ct (compMeasure (x j) (s j)) ρ δ xk yk (x j) (y j) (s j) σ)
        (sparsifiedDs src dst b c Ct (compMeasure (x j) (s j)) ρ δ xk yk (x j) (y j) (s j) σ))
    (hα_bounds : ∀ j : ℕ, 0 ≤ α j ∧ α j ≤ 1)
    (hadm : ∀ j : ℕ, ∀ t : ℝ, 0 ≤ t → t ≤ α j →
      IsStepAdmissible (graphIncMatrix src dst) b c ρ δ xk yk γBar γUnder γP γD σBar
        (x j) (y j) (s j)
        (sparsifiedDx src dst b c Ct (compMeasure (x j) (s j)) ρ δ xk yk (x j) (y j) (s j) σ)
        (sparsifiedDy src dst b c Ct (compMeasure (x j) (s j)) ρ δ xk yk (x j) (y j) (s j) σ)
        (sparsifiedDs src dst b c Ct (compMeasure (x j) (s j)) ρ δ xk yk (x j) (y j) (s j) σ) t)
    (hmax : ∀ j : ℕ, ∀ a : ℝ, 0 ≤ a → a ≤ 1 →
      (∀ t : ℝ, 0 ≤ t → t ≤ a →
        IsStepAdmissible (graphIncMatrix src dst) b c ρ δ xk yk γBar γUnder γP γD σBar
          (x j) (y j) (s j)
          (sparsifiedDx src dst b c Ct (compMeasure (x j) (s j)) ρ δ xk yk (x j) (y j) (s j) σ)
          (sparsifiedDy src dst b c Ct (compMeasure (x j) (s j)) ρ δ xk yk (x j) (y j) (s j) σ)
          (sparsifiedDs src dst b c Ct (compMeasure (x j) (s j)) ρ δ xk yk (x j) (y j) (s j) σ)
          t) → a ≤ α j)
    (hx_next : ∀ j : ℕ, x (j + 1) = x j + α j •
      sparsifiedDx src dst b c Ct (compMeasure (x j) (s j)) ρ δ xk yk (x j) (y j) (s j) σ)
    (hy_next : ∀ j : ℕ, y (j + 1) = y j + α j •
      sparsifiedDy src dst b c Ct (compMeasure (x j) (s j)) ρ δ xk yk (x j) (y j) (s j) σ)
    (hs_next : ∀ j : ℕ, s (j + 1) = s j + α j •
      sparsifiedDs src dst b c Ct (compMeasure (x j) (s j)) ρ δ xk yk (x j) (y j) (s j) σ) :
    ∃! sol : (E → ℝ) × (V → ℝ) × (E → ℝ),
      IsPPMSolution (graphIncMatrix src dst) b c ρ δ xk yk sol.1 sol.2.1 sol.2.2 ∧
      Filter.Tendsto x Filter.atTop (nhds sol.1) ∧
      Filter.Tendsto y Filter.atTop (nhds sol.2.1) ∧
      Filter.Tendsto s Filter.atTop (nhds sol.2.2) :=
  ipm_convergence_solution hρ hδ hγBar hγUnder hγUnder1 hγP hγD hσ hσσBar hσBar1 hinex
    (isIPMIterateSeq_of_sparsified hG hCt hρ hδ hγBar hγUnder hγP hγD hσ.le hσBar1.le hc hμ₀
      hCt_ub hinit_nbhd hinit_μ hnot hα_bounds hadm hmax hx_next hy_next hs_next)

/-- **Corollary 2 (, polynomial complexity)**: under the threshold bound
`Ct ≤ sparsifiedThresholdBound ...`, the sparsified PS-IPM achieves `compMeasure (x j) (s j) ≤ ε`,
`‖r_p‖ ≤ |E| * ε / γP`, and `‖r_d‖ ≤ |E| * ε / γD` within `O(|E|² ln(μ₀ / ε))` iterations. -/
theorem sparsified_ipm_poly_iteration_complexity [Fintype V] [Fintype E] [DecidableEq V]
    [DecidableEq E] [Nonempty E] {G : SimpleGraph V} [DecidableRel G.Adj] {src dst : E → V}
    (hG : IsGraphOrientation G src dst) {b : V → ℝ} {c : E → ℝ} {Ct ρ δ : ℝ}
    {xk : E → ℝ} {yk : V → ℝ} {γBar γUnder γP γD σ σBar cInexact μ₀ ε : ℝ}
    {x s : ℕ → E → ℝ} {y : ℕ → V → ℝ} {α : ℕ → ℝ}
    (hCt : 0 ≤ Ct) (hρ : 0 < ρ) (hδ : 0 < δ)
    (hγBar : 1 < γBar) (hγUnder : 0 < γUnder) (hγUnder1 : γUnder < 1)
    (hγP : 0 < γP) (hγD : 0 < γD) (hσ : 0 < σ) (hσσBar : σ < σBar) (hσBar1 : σBar < 1)
    (hc : 0 ≤ cInexact) (hinex : γP * cInexact < σ) (hμ₀ : 0 < μ₀) (hε : 0 < ε)
    (hCt_ub : Ct ≤ sparsifiedThresholdBound (maxDegree G : ℝ) ρ δ γBar γUnder γP γD σ μ₀
      (Fintype.card E : ℝ) cInexact)
    (hinit_nbhd :
      InInfeasibleNbhd (graphIncMatrix src dst) b c ρ δ xk yk γBar γUnder γP γD (x 0) (y 0) (s 0))
    (hinit_μ : compMeasure (x 0) (s 0) ≤ μ₀)
    (hnot : ∀ j : ℕ,
      NotBoundaryPPMSolution (graphIncMatrix src dst) b c ρ δ xk yk (x j) (y j) (s j)
        (sparsifiedDx src dst b c Ct (compMeasure (x j) (s j)) ρ δ xk yk (x j) (y j) (s j) σ)
        (sparsifiedDy src dst b c Ct (compMeasure (x j) (s j)) ρ δ xk yk (x j) (y j) (s j) σ)
        (sparsifiedDs src dst b c Ct (compMeasure (x j) (s j)) ρ δ xk yk (x j) (y j) (s j) σ))
    (hα_bounds : ∀ j : ℕ, 0 ≤ α j ∧ α j ≤ 1)
    (hadm : ∀ j : ℕ, ∀ t : ℝ, 0 ≤ t → t ≤ α j →
      IsStepAdmissible (graphIncMatrix src dst) b c ρ δ xk yk γBar γUnder γP γD σBar
        (x j) (y j) (s j)
        (sparsifiedDx src dst b c Ct (compMeasure (x j) (s j)) ρ δ xk yk (x j) (y j) (s j) σ)
        (sparsifiedDy src dst b c Ct (compMeasure (x j) (s j)) ρ δ xk yk (x j) (y j) (s j) σ)
        (sparsifiedDs src dst b c Ct (compMeasure (x j) (s j)) ρ δ xk yk (x j) (y j) (s j) σ) t)
    (hmax : ∀ j : ℕ, ∀ a : ℝ, 0 ≤ a → a ≤ 1 →
      (∀ t : ℝ, 0 ≤ t → t ≤ a →
        IsStepAdmissible (graphIncMatrix src dst) b c ρ δ xk yk γBar γUnder γP γD σBar
          (x j) (y j) (s j)
          (sparsifiedDx src dst b c Ct (compMeasure (x j) (s j)) ρ δ xk yk (x j) (y j) (s j) σ)
          (sparsifiedDy src dst b c Ct (compMeasure (x j) (s j)) ρ δ xk yk (x j) (y j) (s j) σ)
          (sparsifiedDs src dst b c Ct (compMeasure (x j) (s j)) ρ δ xk yk (x j) (y j) (s j) σ)
          t) → a ≤ α j)
    (hx_next : ∀ j : ℕ, x (j + 1) = x j + α j •
      sparsifiedDx src dst b c Ct (compMeasure (x j) (s j)) ρ δ xk yk (x j) (y j) (s j) σ)
    (hy_next : ∀ j : ℕ, y (j + 1) = y j + α j •
      sparsifiedDy src dst b c Ct (compMeasure (x j) (s j)) ρ δ xk yk (x j) (y j) (s j) σ)
    (hs_next : ∀ j : ℕ, s (j + 1) = s j + α j •
      sparsifiedDs src dst b c Ct (compMeasure (x j) (s j)) ρ δ xk yk (x j) (y j) (s j) σ) :
    let A := graphIncMatrix src dst
    let C7 := polyQuadConst ‖A.toEuclideanLin.toContinuousLinearMap‖
      ‖Aᵀ.toEuclideanLin.toContinuousLinearMap‖ ρ δ γBar γUnder γP γD σ cInexact μ₀
    let C8 := polyStepsizeConst C7 γBar γUnder γP σ σBar cInexact
    let K : ℕ :=
      Nat.ceil ((Fintype.card E : ℝ) ^ 2 / ((1 - σBar) * C8) * max 0 (Real.log (μ₀ / ε)))
    ∀ j, K ≤ j →
      compMeasure (x j) (s j) ≤ ε ∧
      vecNorm (ppmPrimalResidual A b δ yk (x j) (y j)) ≤ (Fintype.card E : ℝ) * ε / γP ∧
      vecNorm (ppmDualResidual A c ρ xk (x j) (y j) (s j)) ≤ (Fintype.card E : ℝ) * ε / γD :=
  psipm_poly_iteration_complexity hρ hδ hγBar hγUnder hγUnder1 hγP hγD hσ hσσBar hσBar1 hc hinex
    hμ₀ hε hinit_μ
    (isIPMIterateSeq_of_sparsified hG hCt hρ hδ hγBar hγUnder hγP hγD hσ.le hσBar1.le hc hμ₀
      hCt_ub hinit_nbhd hinit_μ hnot hα_bounds hadm hmax hx_next hy_next hs_next)

end Corollary2

/-! ### 4. Concrete `K₃` Non-Vacuity Witness -/

section Witness

private lemma k3_witness_graph_props :
    let G : SimpleGraph (Fin 3) := ⊤
    let src : Fin 3 → Fin 3 := ![0, 1, 0]
    let dst : Fin 3 → Fin 3 := ![1, 2, 2]
    IsGraphOrientation G src dst ∧ G.Connected ∧ G.maxDegree = 2 := by
  dsimp only
  let G : SimpleGraph (Fin 3) := ⊤
  let src : Fin 3 → Fin 3 := ![0, 1, 0]
  let dst : Fin 3 → Fin 3 := ![1, 2, 2]
  have hG : IsGraphOrientation G src dst := by
    refine ⟨fun e ↦ by fin_cases e <;> decide,
      fun e₁ e₂ he ↦ by fin_cases e₁ <;> fin_cases e₂ <;> simp [src, dst] at he ⊢,
      fun a b hab ↦ ?_⟩
    fin_cases a <;> fin_cases b
    · exact False.elim (hab rfl)
    · exact ⟨0, by decide⟩
    · exact ⟨2, by decide⟩
    · exact ⟨0, by decide⟩
    · exact False.elim (hab rfl)
    · exact ⟨1, by decide⟩
    · exact ⟨2, by decide⟩
    · exact ⟨1, by decide⟩
    · exact False.elim (hab rfl)
  have hconn : G.Connected := by
    refine ⟨fun a b ↦ ?_⟩
    by_cases hab : a = b
    · subst hab; exact SimpleGraph.Reachable.refl a
    · exact SimpleGraph.Adj.reachable hab
  have hdeg : G.maxDegree = 2 := by decide
  exact ⟨hG, hconn, hdeg⟩

/-- Concrete non-vacuity witness on the complete triangle graph `K₃` (`Fin 3` vertices, `Fin 3`
directed edges `0 → 1`, `1 → 2`, `0 → 2`, `ρ = δ = 1`, `μ = 1/1000`, `C_t = 1/32`) jointly
realizing `ProbabilityTheory.IsProbDist`, `IsBeckmannFeasible`, `InInfeasibleNbhd`,
`IsPPMSolution`, `IsAsymptoticSplitting`, `sparsifiedSupport = optimalBasicSet xStar sStar`,
positive definiteness and spectral conditioning of `S` and `S_hat`,
`Ct ≤ sparsifiedThresholdBound ...`, `IsInexactNewtonStep` with
`vecNorm sparsifiedResidual ≤ cInexact * (x ⬝ᵥ s)`, and a strictly positive admissible stepsize
interval via `sparsified_ipm_well_defined`. -/
theorem exists_k3_sparsification_witness :
    let G : SimpleGraph (Fin 3) := ⊤
    let src : Fin 3 → Fin 3 := ![0, 1, 0]
    let dst : Fin 3 → Fin 3 := ![1, 2, 2]
    let A : Matrix (Fin 3) (Fin 3) ℝ := graphIncMatrix src dst
    ∃ (ρ₀ ρ₁ c xk x s xStar sStar : Fin 3 → ℝ) (yk y yStar : Fin 3 → ℝ)
      (ρ δ γBar γUnder γP γD σ σBar cInexact Ct μ₀ CB CN C1 αHat : ℝ),
      IsGraphOrientation G src dst ∧
      G.Connected ∧
      G.maxDegree = 2 ∧
      IsProbDist ρ₀ ∧ IsProbDist ρ₁ ∧ (∀ e, 0 ≤ c e) ∧
      IsBeckmannFeasible A ρ₀ ρ₁ x ∧
      0 < ρ ∧ 0 < δ ∧ 1 < γBar ∧ 0 < γUnder ∧ γUnder < 1 ∧ 0 < γP ∧ 0 < γD ∧
      0 < σ ∧ σ < σBar ∧ σBar < 1 ∧ 0 < cInexact ∧ γP * cInexact < σ ∧
      0 < Ct ∧ 0 < μ₀ ∧ 0 ≤ CB ∧ 0 ≤ CN ∧
      InInfeasibleNbhd A (ρ₁ - ρ₀) c ρ δ xk yk γBar γUnder γP γD x y s ∧
      compMeasure x s ≤ μ₀ ∧
      IsPPMSolution A (ρ₁ - ρ₀) c ρ δ xk yk xStar yStar sStar ∧
      IsAsymptoticSplitting xStar sStar x s (compMeasure x s) CB CN C1 ∧
      (∀ e, e ∈ optimalBasicSet xStar sStar ∨ e ∈ optimalNonbasicSet xStar sStar) ∧
      (sparsifiedSupport Ct (compMeasure x s) ρ x s : Set (Fin 3)) =
        optimalBasicSet xStar sStar ∧
      (∃ (hS : (regNormalMatrix A ρ δ x s).PosDef)
          (hSHat : (sparsifiedNormalMatrix A Ct (compMeasure x s) ρ δ x s).PosDef),
        (regNormalMatrix A ρ δ x s).IsStrictlyRowDiagDominant ∧
        (sparsifiedNormalMatrix A Ct (compMeasure x s) ρ δ x s).IsStrictlyRowDiagDominant ∧
        hS.spectralCond ≤
          spectralCondConst (G.maxDegree : ℝ) μ₀ ρ * (1 + 1 / (δ * (ρ + compMeasure x s))) ∧
        hSHat.spectralCond ≤
          spectralCondConst (G.maxDegree : ℝ) μ₀ ρ * (1 + 1 / (δ * (ρ + compMeasure x s)))) ∧
      Ct ≤ sparsifiedThresholdBound (G.maxDegree : ℝ) ρ δ γBar γUnder γP γD σ μ₀
        (Fintype.card (Fin 3) : ℝ) cInexact ∧
      IsInexactNewtonStep A (ρ₁ - ρ₀) c ρ δ xk yk x y s σ
        (sparsifiedResidual src dst (ρ₁ - ρ₀) c Ct (compMeasure x s) ρ δ xk yk x y s σ)
        (sparsifiedDx src dst (ρ₁ - ρ₀) c Ct (compMeasure x s) ρ δ xk yk x y s σ)
        (sparsifiedDy src dst (ρ₁ - ρ₀) c Ct (compMeasure x s) ρ δ xk yk x y s σ)
        (sparsifiedDs src dst (ρ₁ - ρ₀) c Ct (compMeasure x s) ρ δ xk yk x y s σ) ∧
      vecNorm (sparsifiedResidual src dst (ρ₁ - ρ₀) c Ct (compMeasure x s) ρ δ xk yk x y s σ) ≤
        cInexact * (x ⬝ᵥ s) ∧
      0 < αHat ∧ αHat ≤ 1 ∧
      ∀ α : ℝ, 0 ≤ α → α ≤ αHat →
        IsStepAdmissible A (ρ₁ - ρ₀) c ρ δ xk yk γBar γUnder γP γD σBar x y s
          (sparsifiedDx src dst (ρ₁ - ρ₀) c Ct (compMeasure x s) ρ δ xk yk x y s σ)
          (sparsifiedDy src dst (ρ₁ - ρ₀) c Ct (compMeasure x s) ρ δ xk yk x y s σ)
          (sparsifiedDs src dst (ρ₁ - ρ₀) c Ct (compMeasure x s) ρ δ xk yk x y s σ) α := by
  dsimp only
  let G : SimpleGraph (Fin 3) := ⊤
  let src : Fin 3 → Fin 3 := ![0, 1, 0]
  let dst : Fin 3 → Fin 3 := ![1, 2, 2]
  let A : Matrix (Fin 3) (Fin 3) ℝ := graphIncMatrix src dst
  let ρ₀ : Fin 3 → ℝ := ![10001 / 30000, 9999 / 30000, 10000 / 30000]
  let ρ₁ : Fin 3 → ℝ := ![0, 0, 1]
  let x : Fin 3 → ℝ := ![1 / 30000, 1 / 3, 1 / 3]
  let s : Fin 3 → ℝ := ![30, 3 / 1000, 3 / 1000]
  let c : Fin 3 → ℝ := s
  let xk : Fin 3 → ℝ := x
  let yk : Fin 3 → ℝ := 0
  let y : Fin 3 → ℝ := 0
  let xStar : Fin 3 → ℝ := ![0, 9977 / 30000, 9978 / 30000]
  let yStar : Fin 3 → ℝ := ![-23 / 30000, -22 / 30000, 45 / 30000]
  let sStar : Fin 3 → ℝ := ![449999 / 15000, 0, 0]
  obtain ⟨hG, hconn, hdeg⟩ := k3_witness_graph_props
  have hc_nn : ∀ e : Fin 3, 0 ≤ c e := fun e ↦ by fin_cases e <;> norm_num [c, s]
  have hxs : ∀ e : Fin 3, 0 < x e ∧ 0 < s e := fun e ↦ by
    fin_cases e <;> norm_num [x, s]
  have hρ₀ : IsProbDist ρ₀ :=
    isProbDist_iff.mpr ⟨fun i ↦ by fin_cases i <;> norm_num [ρ₀],
      by simp [ρ₀, Fin.sum_univ_three]; norm_num⟩
  have hρ₁ : IsProbDist ρ₁ :=
    isProbDist_iff.mpr ⟨fun i ↦ by fin_cases i <;> norm_num [ρ₁],
      by simp [ρ₁, Fin.sum_univ_three]⟩
  have hAx : A *ᵥ x = ρ₁ - ρ₀ := by
    ext i
    fin_cases i <;>
      simp [A, src, dst, x, ρ₀, ρ₁, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;>
      norm_num
  have hfeas : IsBeckmannFeasible A ρ₀ ρ₁ x := ⟨hAx, fun e ↦ (hxs e).1.le⟩
  have hprimal : ppmPrimalResidual A (ρ₁ - ρ₀) 1 yk x y = 0 := by
    ext i
    have hi := congrFun hAx i
    simp only [ppmPrimalResidual_apply, y, yk, Pi.zero_apply, mul_zero, add_zero, hi, sub_self]
  have hdual : ppmDualResidual A c 1 xk x y s = 0 := by
    ext e
    simp [ppmDualResidual_apply, xk, y, c]
  have hdot : x ⬝ᵥ s = 3 / 1000 := by
    simp [dotProduct, Fin.sum_univ_three, x, s]; norm_num
  have hμ : compMeasure x s = 1 / 1000 := by
    rw [compMeasure_eq_div, hdot]; norm_num
  have hnbhd : InInfeasibleNbhd A (ρ₁ - ρ₀) c 1 1 xk yk 2 (1 / 2) 1 1 x y s := by
    rw [inInfeasibleNbhd_iff, hprimal, hdual, vecNorm_zero, hμ, hdot]
    refine ⟨fun e ↦ (hxs e).1, fun e ↦ (hxs e).2, fun e ↦ ?_, by norm_num, by norm_num⟩
    fin_cases e <;> simp [x, s] <;> norm_num
  have hμle : compMeasure x s ≤ 1 / 1000 := by rw [hμ]
  have hppm : IsPPMSolution A (ρ₁ - ρ₀) c 1 1 xk yk xStar yStar sStar := by
    rw [isPPMSolution_iff]
    refine ⟨?_, ?_, ?_, fun e ↦ ?_, fun e ↦ ?_⟩
    · ext i
      fin_cases i <;>
        simp [ppmPrimalResidual_apply, A, src, dst, xStar, yStar, yk, ρ₀, ρ₁,
          Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;>
        norm_num
    · ext e
      fin_cases e <;>
        simp [ppmDualResidual_apply, A, src, dst, xStar, xk, x, yStar, sStar, c, s,
          Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;>
        norm_num
    · simp [dotProduct, Fin.sum_univ_three, xStar, sStar]
    · fin_cases e <;> norm_num [xStar]
    · fin_cases e <;> norm_num [sStar]
  have hsplit : IsAsymptoticSplitting xStar sStar x s (compMeasure x s) 9 (1 / 900) 30 := by
    rw [isAsymptoticSplitting_iff, hμ]
    refine ⟨fun e he ↦ ?_, fun e he ↦ ?_⟩
    · rw [mem_optimalBasicSet_iff] at he
      fin_cases e
      · norm_num [xStar] at he
      · simp [x, s]; norm_num
      · simp [x, s]; norm_num
    · rw [mem_optimalNonbasicSet_iff] at he
      fin_cases e
      · simp [x, s]; norm_num
      · norm_num [xStar] at he
      · norm_num [xStar] at he
  have hpart : ∀ e : Fin 3,
      e ∈ optimalBasicSet xStar sStar ∨ e ∈ optimalNonbasicSet xStar sStar := fun e ↦ by
    fin_cases e
    · exact Or.inr (by simp [optimalNonbasicSet_def, xStar, sStar])
    · exact Or.inl (by simp [optimalBasicSet_def, xStar, sStar])
    · exact Or.inl (by simp [optimalBasicSet_def, xStar, sStar])
  have hsupp :
      (sparsifiedSupport (1 / 32) (compMeasure x s) 1 x s : Set (Fin 3)) =
        optimalBasicSet xStar sStar :=
    sparsifiedSupport_eq_optimalBasicSet zero_lt_one hxs (by rw [hμ]; norm_num)
      (by norm_num) (by norm_num) hsplit hpart (by rw [hμ]; norm_num) (by rw [hμ]; norm_num)
  have hS_pd := posDef_regNormalMatrix A zero_lt_one zero_lt_one hxs
  have hSHat_pd := posDef_sparsifiedNormalMatrix A (1 / 32) (compMeasure x s)
    zero_le_one zero_lt_one hxs
  have hS_dd := isStrictlyRowDiagDominant_regNormalMatrix src dst zero_lt_one zero_lt_one hxs
  have hSHat_dd := isStrictlyRowDiagDominant_sparsifiedNormalMatrix src dst (1 / 32)
    (compMeasure x s) zero_le_one zero_lt_one hxs
  have hS_cond := spectralCond_regNormal_le hG (by rw [hμ]; norm_num) hμle zero_lt_one
    zero_lt_one hxs
  have hSHat_cond := spectralCond_sparsified_le hG (1 / 32) (by rw [hμ]; norm_num) hμle
    zero_lt_one zero_lt_one hxs
  have hCt_ub :
      (1 / 32 : ℝ) ≤
        sparsifiedThresholdBound (maxDegree G : ℝ) 1 1 2 (1 / 2) 1 1 (1 / 4) (1 / 1000)
          (Fintype.card (Fin 3) : ℝ) (1 / 8) := by
    have hsqrt2_le : Real.sqrt 2 ≤ 3 / 2 :=
      Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    have hsqrt2_inv : (1 : ℝ) / Real.sqrt (1 / 2) ≤ 3 / 2 := by
      rw [one_div, show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num, Real.sqrt_inv, inv_inv]
      exact hsqrt2_le
    have hsqrt4_le : Real.sqrt (2 * (maxDegree G : ℝ)) ≤ 2 := by
      rw [hdeg]
      exact Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    have hsqrt_mu : Real.sqrt ((1 / 1000 : ℝ) * 3) ≤ 1 / 16 :=
      Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    have hC9_le :
        reducedRhsPrimalBoundConst (Real.sqrt (2 * (maxDegree G : ℝ)))
            1 2 (1 / 2) 1 1 (1 / 4) (1 / 1000) 3 ≤ 1 / 4 := by
      rw [reducedRhsPrimalBoundConst_def]
      have hterm1 : Real.sqrt 2 + (1 / 4 : ℝ) / Real.sqrt (1 / 2) ≤ 15 / 8 := by
        have hmul : (1 / 4 : ℝ) / Real.sqrt (1 / 2) ≤ (1 / 4 : ℝ) * (3 / 2) := by
          rw [div_eq_mul_one_div]
          exact mul_le_mul_of_nonneg_left hsqrt2_inv (by norm_num)
        linarith
      have hterm2 :
          (1 / (2 * Real.sqrt 1)) * (Real.sqrt 2 + (1 / 4 : ℝ) / Real.sqrt (1 / 2)) *
              Real.sqrt ((1 / 1000 : ℝ) * 3) ≤
            (1 / 2) * (15 / 8) * (1 / 16) := by
        rw [Real.sqrt_one, mul_one]
        have hp1 : 0 ≤ (1 / 2 : ℝ) * (Real.sqrt 2 + (1 / 4 : ℝ) / Real.sqrt (1 / 2)) := by
          positivity
        have h1 : (1 / 2 : ℝ) * (Real.sqrt 2 + (1 / 4 : ℝ) / Real.sqrt (1 / 2)) *
              Real.sqrt ((1 / 1000 : ℝ) * 3) ≤
            (1 / 2 : ℝ) * (Real.sqrt 2 + (1 / 4 : ℝ) / Real.sqrt (1 / 2)) * (1 / 16) :=
          mul_le_mul_of_nonneg_left hsqrt_mu hp1
        have h2 : (1 / 2 : ℝ) * (Real.sqrt 2 + (1 / 4 : ℝ) / Real.sqrt (1 / 2)) * (1 / 16) ≤
            (1 / 2 : ℝ) * (15 / 8) * (1 / 16) := by
          linarith
        exact h1.trans h2
      have hmid :
          (1 / 1000 : ℝ) * 3 / (1 * 1) +
              (1 / (2 * Real.sqrt 1)) * (Real.sqrt 2 + (1 / 4 : ℝ) / Real.sqrt (1 / 2)) *
                Real.sqrt ((1 / 1000 : ℝ) * 3) ≤
            3 / 1000 + (1 / 2) * (15 / 8) * (1 / 16) := by
        linarith
      have hmid_nn :
          0 ≤ (1 / 1000 : ℝ) * 3 / (1 * 1) +
              (1 / (2 * Real.sqrt 1)) * (Real.sqrt 2 + (1 / 4 : ℝ) / Real.sqrt (1 / 2)) *
                Real.sqrt ((1 / 1000 : ℝ) * 3) := by positivity
      have hprod :
          Real.sqrt (2 * (maxDegree G : ℝ)) *
              ((1 / 1000 : ℝ) * 3 / (1 * 1) +
                (1 / (2 * Real.sqrt 1)) * (Real.sqrt 2 + (1 / 4 : ℝ) / Real.sqrt (1 / 2)) *
                  Real.sqrt ((1 / 1000 : ℝ) * 3)) ≤
            2 * (3 / 1000 + (1 / 2) * (15 / 8) * (1 / 16)) :=
        mul_le_mul hsqrt4_le hmid hmid_nn (by norm_num)
      linarith
    have hC11_pos :
        0 < sparsifiedInexactConst (maxDegree G : ℝ) 1 1 2 (1 / 2) 1 1 (1 / 4) (1 / 1000)
          (Fintype.card (Fin 3) : ℝ) :=
      sparsifiedInexactConst_pos (by rw [hdeg]; norm_num) zero_lt_one zero_lt_one (by norm_num)
        (by norm_num) zero_lt_one zero_lt_one (by norm_num) (by norm_num) (by norm_num)
    have hC11_le :
        sparsifiedInexactConst (maxDegree G : ℝ) 1 1 2 (1 / 2) 1 1 (1 / 4) (1 / 1000)
          (Fintype.card (Fin 3) : ℝ) ≤ 5 := by
      rw [sparsifiedInexactConst_def]
      have hC9_le' :
          reducedRhsPrimalBoundConst (Real.sqrt (2 * (maxDegree G : ℝ)))
              1 2 (1 / 2) 1 1 (1 / 4) (1 / 1000) (Fintype.card (Fin 3) : ℝ) ≤ 1 / 4 := by
        simpa only [Fintype.card_fin, Nat.cast_ofNat] using hC9_le
      have hfac_eq :
          (1 + (2 / 1) * (maxDegree G : ℝ)) * (2 * (maxDegree G : ℝ)) = (20 : ℝ) := by
        rw [hdeg]; norm_num
      rw [hfac_eq]
      linarith
    rw [sparsifiedThresholdBound_def]
    rw [le_div_iff₀ hC11_pos]
    simp only [Fintype.card_fin] at hC11_le ⊢
    norm_num
    linarith
  have hstep := isInexactNewtonStep_sparsified src dst (ρ₁ - ρ₀) c (1 / 32) (compMeasure x s) 1
    xk yk y (1 / 4) zero_lt_one hxs
  have hCt_scaled :
      (1 / 32 : ℝ) ≤
        (1 + 1 * compMeasure x s) *
          sparsifiedThresholdBound (maxDegree G : ℝ) 1 1 2 (1 / 2) 1 1 (1 / 4) (1 / 1000)
            (Fintype.card (Fin 3) : ℝ) (1 / 8) := by
    have hsb_nn :
        0 ≤ sparsifiedThresholdBound (maxDegree G : ℝ) 1 1 2 (1 / 2) 1 1 (1 / 4) (1 / 1000)
          (Fintype.card (Fin 3) : ℝ) (1 / 8) := le_trans (by norm_num) hCt_ub
    exact hCt_ub.trans (le_mul_of_one_le_left hsb_nn (by rw [hμ]; norm_num))
  have hζ := vecNorm_sparsifiedResidual_le_inexact hG (by norm_num : (0 : ℝ) ≤ 1 / 32)
    zero_lt_one zero_lt_one (by norm_num) (by norm_num) zero_lt_one zero_lt_one (by norm_num)
    (by norm_num) hnbhd hμle hCt_scaled
  set dx := sparsifiedDx src dst (ρ₁ - ρ₀) c (1 / 32) (compMeasure x s) 1 1 xk yk x y s (1 / 4)
  set dy := sparsifiedDy src dst (ρ₁ - ρ₀) c (1 / 32) (compMeasure x s) 1 1 xk yk x y s (1 / 4)
  set ds := sparsifiedDs src dst (ρ₁ - ρ₀) c (1 / 32) (compMeasure x s) 1 1 xk yk x y s (1 / 4)
  have hnot : NotBoundaryPPMSolution A (ρ₁ - ρ₀) c 1 1 xk yk x y s dx dy ds := by
    rw [notBoundaryPPMSolution_iff]
    intro αStar hαStar_pos _ _ _ hsol
    have hp_star := hsol.primalResidual_eq_zero
    have hp_step := congrFun (ppmPrimalResidual_step hstep αStar)
    have hζ_zero : sparsifiedResidual src dst (ρ₁ - ρ₀) c (1 / 32) (compMeasure x s)
        1 1 xk yk x y s (1 / 4) = 0 := by
      ext i
      have hi := congrFun hp_star i
      have his := hp_step i
      have hpi := congrFun hprimal i
      simp only [Pi.zero_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hi his hpi
      have hmul : αStar * sparsifiedResidual src dst (ρ₁ - ρ₀) c (1 / 32) (compMeasure x s)
          1 1 xk yk x y s (1 / 4) i = 0 := by
        rw [show graphIncMatrix src dst = A from rfl] at his
        rw [hi, hpi, mul_zero, zero_add] at his
        exact his.symm
      exact (mul_eq_zero.mp hmul).resolve_left hαStar_pos.ne'
    set S := regNormalMatrix A 1 1 x s
    set SHat := sparsifiedNormalMatrix A (1 / 32) (compMeasure x s) 1 1 x s
    set ξBar := reducedRhsPrimal A (ρ₁ - ρ₀) c 1 1 xk yk x y s (1 / 4)
    have hSdy : S *ᵥ dy = ξBar := by
      have h0 : S *ᵥ dy - ξBar = 0 := by
        simpa only [sparsifiedResidual_def, dy, S, ξBar] using hζ_zero
      exact sub_eq_zero.mp h0
    have hSHat_det : IsUnit SHat.det :=
      (Matrix.isUnit_iff_isUnit_det SHat).mp
        (isUnit_sparsifiedNormalMatrix A (1 / 32) (compMeasure x s) zero_le_one zero_lt_one hxs)
    have hSHatdy : SHat *ᵥ dy = ξBar := by
      rw [show dy = SHat⁻¹ *ᵥ ξBar from rfl, Matrix.mulVec_mulVec,
        Matrix.mul_nonsing_inv SHat hSHat_det, Matrix.one_mulVec]
    have hquad : dy ⬝ᵥ ((S - SHat) *ᵥ dy) = 0 := by
      rw [Matrix.sub_mulVec, hSdy, hSHatdy, sub_self, dotProduct_zero]
    have hthr : truncThreshold (1 / 32) (compMeasure x s) 1 = 1 / 32032 := by
      rw [truncThreshold_def, hμ]; norm_num
    have htrunc0 : truncErrorWeights (1 / 32) (compMeasure x s) 1 x s 0 = 1 / 900001 := by
      rw [truncErrorWeights_def, hthr]; simp [x, s]; norm_num
    have htrunc1 : truncErrorWeights (1 / 32) (compMeasure x s) 1 x s 1 = 0 := by
      rw [truncErrorWeights_def, hthr]; simp [x, s]; norm_num
    have htrunc2 : truncErrorWeights (1 / 32) (compMeasure x s) 1 x s 2 = 0 := by
      rw [truncErrorWeights_def, hthr]; simp [x, s]; norm_num
    rw [regNormalMatrix_sub_sparsifiedNormalMatrix src dst (1 / 32) (compMeasure x s) 1
      zero_lt_one hxs, dotProduct_weightedLapMatrix_mulVec, Fin.sum_univ_three,
      htrunc0, htrunc1, htrunc2] at hquad
    have hdy01 : dy 1 = dy 0 := by
      simp [src, dst] at hquad
      nlinarith
    have hsp0 : sparsifiedRegWeights (1 / 32) (compMeasure x s) 1 x s 0 = 0 := by
      rw [sparsifiedRegWeights_def, hthr]; simp [x, s]; norm_num
    have hsp1 : sparsifiedRegWeights (1 / 32) (compMeasure x s) 1 x s 1 = 1000 / 1009 := by
      rw [sparsifiedRegWeights_def, hthr]; simp [x, s]; norm_num
    have hsp2 : sparsifiedRegWeights (1 / 32) (compMeasure x s) 1 x s 2 = 1000 / 1009 := by
      rw [sparsifiedRegWeights_def, hthr]; simp [x, s]; norm_num
    have hξBar_vals : ξBar 0 = -(8190819 / 3632404036) ∧
        ξBar 1 = -(8009199 / 3632404036) := by
      have hinv := inv_ipmScalingInvDiag_add_smul_one zero_lt_one hxs
      have hξ_eq : ξBar =
          -(A *ᵥ (regDiag 1 x s *ᵥ (fun e ↦ rhsComp x s (1 / 4) e / x e))) := by
        rw [show ξBar = reducedRhsPrimal A (ρ₁ - ρ₀) c 1 1 xk yk x y s (1 / 4) from rfl,
          reducedRhsPrimal_def, rhsPrimal_def, rhsDual_def, hprimal, hdual, neg_zero, zero_sub,
          add_zero, hinv]
      let u : Fin 3 → ℝ := regDiag 1 x s *ᵥ (fun e ↦ rhsComp x s (1 / 4) e / x e)
      have hu_eq : ∀ e, u e = (x e / (s e + 1 * x e)) * (rhsComp x s (1 / 4) e / x e) := fun e ↦ by
        simp only [u, regDiag_def, Matrix.mulVec_diagonal]
      have hu0 : u 0 = -45 / 1800002 := by
        rw [hu_eq 0, rhsComp_apply, hμ]
        norm_num [x, s]
      have hu1 : u 1 = -9 / 4036 := by
        rw [hu_eq 1, rhsComp_apply, hμ]
        norm_num [x, s]
      have hu2 : u 2 = -9 / 4036 := by
        rw [hu_eq 2, rhsComp_apply, hμ]
        norm_num [x, s]
      have h0 : ξBar 0 = -(A 0 0 * u 0 + A 0 1 * u 1 + A 0 2 * u 2) := by
        have hc := congrFun hξ_eq 0
        dsimp only [Pi.neg_apply] at hc
        change ξBar 0 = -(A *ᵥ u) 0 at hc
        simpa only [Matrix.mulVec, dotProduct, Fin.sum_univ_three] using hc
      have h1 : ξBar 1 = -(A 1 0 * u 0 + A 1 1 * u 1 + A 1 2 * u 2) := by
        have hc := congrFun hξ_eq 1
        dsimp only [Pi.neg_apply] at hc
        change ξBar 1 = -(A *ᵥ u) 1 at hc
        simpa only [Matrix.mulVec, dotProduct, Fin.sum_univ_three] using hc
      rw [hu0, hu1, hu2] at h0 h1
      simp only [A, src, dst, graphIncMatrix_apply] at h0 h1
      norm_num at h0 h1
      exact ⟨h0, h1⟩
    let w : Fin 3 → ℝ :=
      Matrix.diagonal (sparsifiedRegWeights (1 / 32) (compMeasure x s) 1 x s) *ᵥ (Aᵀ *ᵥ dy)
    have hw0 : w 0 = 0 := by
      rw [show w 0 = sparsifiedRegWeights (1 / 32) (compMeasure x s) 1 x s 0 * (Aᵀ *ᵥ dy) 0 from
        Matrix.mulVec_diagonal _ _ 0, hsp0, zero_mul]
    have hw1 : w 1 = (1000 / 1009 : ℝ) * (dy 2 - dy 1) := by
      rw [show w 1 = sparsifiedRegWeights (1 / 32) (compMeasure x s) 1 x s 1 * (Aᵀ *ᵥ dy) 1 from
        Matrix.mulVec_diagonal _ _ 1, hsp1, graphIncMatrix_transpose_mulVec_apply]
      rfl
    have hw2 : w 2 = (1000 / 1009 : ℝ) * (dy 2 - dy 0) := by
      rw [show w 2 = sparsifiedRegWeights (1 / 32) (compMeasure x s) 1 x s 2 * (Aᵀ *ᵥ dy) 2 from
        Matrix.mulVec_diagonal _ _ 2, hsp2, graphIncMatrix_transpose_mulVec_apply]
      rfl
    have hSHat_vec : SHat *ᵥ dy = A *ᵥ w + dy := by
      simp only [SHat, sparsifiedNormalMatrix_def, sparsifiedRegDiag_def, Matrix.add_mulVec,
        one_smul, Matrix.one_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc, w]
    have hr0 := congrFun (hSHat_vec.symm.trans hSHatdy) 0
    have hr1 := congrFun (hSHat_vec.symm.trans hSHatdy) 1
    simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three, A, src, dst,
      graphIncMatrix_apply] at hr0 hr1
    rw [hw0, hw1, hw2, hξBar_vals.1] at hr0
    rw [hw0, hw1, hw2, hξBar_vals.2] at hr1
    norm_num at hr0 hr1
    linarith
  obtain ⟨αHat, hαHat_pos, hαHat_le1, _, _, hadm⟩ :=
    sparsified_ipm_well_defined hG (by norm_num : (0 : ℝ) ≤ 1 / 32) zero_lt_one zero_lt_one
      (by norm_num : (1 : ℝ) < 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
      zero_lt_one zero_lt_one (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num : (1 / 4 : ℝ) < 3 / 4)
      (by norm_num : (0 : ℝ) ≤ 1 / 8) (by norm_num : (1 : ℝ) * (1 / 8) < 1 / 4)
      (by norm_num : (0 : ℝ) < 1 / 1000) hnbhd hμle hCt_ub hnot
  exact ⟨ρ₀, ρ₁, c, xk, x, s, xStar, sStar, yk, y, yStar,
    1, 1, 2, 1 / 2, 1, 1, 1 / 4, 3 / 4, 1 / 8, 1 / 32, 1 / 1000, 9, 1 / 900, 30, αHat,
    hG, hconn, hdeg, hρ₀, hρ₁, hc_nn, hfeas, zero_lt_one, zero_lt_one, by norm_num, by norm_num,
    by norm_num, zero_lt_one, zero_lt_one, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, hnbhd, hμle, hppm, hsplit,
    hpart, hsupp, ⟨hS_pd, hSHat_pd, hS_dd, hSHat_dd, hS_cond, hSHat_cond⟩, hCt_ub, hstep, hζ,
    hαHat_pos, hαHat_le1, hadm⟩

end Witness

end Papers.arxiv_2307_05186
