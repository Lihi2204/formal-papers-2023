module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Reyk Börner, Ryan Deeley, Raphael Römer,
   Tobias Grafke, Valerio Lucarini, Ulrike Feudel, "Saddle avoidance of noise-induced
   transitions in multiscale systems", arXiv:2311.10231, https://arxiv.org/abs/2311.10231v2, DOI:
   https://doi.org/10.1103/PhysRevResearch.6.L042053. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.LargeDeviations.ActionFunctional.OnsagerMachlup
public import Papers.arxiv_2311_10231.TransitionTheory

/-!
# Finite-Noise Onsager–Machlup Variational Formulation for FHN and COMP

Application of the finite-noise Onsager–Machlup action functional and finite-time quasipotential
to the FitzHugh–Nagumo (`FHN`) and competing-species (`COMP`) models from Reyk Börner, Ryan
Deeley, Raphael Römer, Tobias Grafke, Valerio Lucarini, and Ulrike Feudel, *"Saddle avoidance of
noise-induced transitions in multiscale systems"* (`arXiv:2311.10231`).

## Main declarations

- **FHN Onsager–Machlup action and positive saddle-divergence criterion**: `fhnOMActionC1`,
  `fhnOMActionC1_zero_sigma`, `fhnOMActionC1_eq_fwActionC1_add`,
  `vecFieldDiv_fhnPaperDrift_saddle`, `vecFieldDiv_fhnPaperDrift_saddle_pos_iff`,
  `saddle_avoidance_div_iff_fhnMu_lt_one`, `fhnOMActionC1_const_saddle_pos`.
- **Unboundedness below over unconstrained time horizons vs. fixed-horizon OM quasipotential**:
  `vecFieldDiv_fhnPaperDrift_rightEq`, `vecFieldDiv_fhnPaperDrift_rightEq_neg`,
  `vecFieldDiv_fhnPaperDrift_leftEq`, `vecFieldDiv_fhnPaperDrift_leftEq_neg`,
  `iInf_ereal_fhnOMActionWithDeriv_eq_bot`, `fhnFiniteTimeOMQuasipotential`,
  `ofReal_fhnFiniteTimeOMQuasipotential_zero_sigma`,
  `iInf_fhnFiniteTimeOMQuasipotential_zero_sigma`.
- **COMP Lamperti-coordinate Onsager–Machlup action**: `compTransformedOMActionC1`,
  `compTransformedOMActionC1_zero_sigma_comp_eq_fwActionC1`,
  `compTransformedOMActionC1_comp_eq_add`.

## Source correspondence

Source: `saddle-avoidance_main_prr.tex` (`arXiv:2311.10231`):
- Onsager–Machlup action `\eqref{eq:om}` and positive divergence at the saddle (`\nabla \cdot
  \bm b(\bm x_M) = \varepsilon^{-1} - \beta > 0 \iff 0 < \varepsilon < 1/\beta \iff \mu < 1`,
  lines 172–176, 221–222): `fhnOMActionC1`, `fhnOMActionC1_eq_fwActionC1_add`,
  `vecFieldDiv_fhnPaperDrift_saddle`, `vecFieldDiv_fhnPaperDrift_saddle_pos_iff`,
  `saddle_avoidance_div_iff_fhnMu_lt_one`, `fhnOMActionC1_const_saddle_pos`.
- Ill-posedness of unconstrained minimization over `T ∈ [0, ∞)` and fixed-horizon finite-noise
  quasipotential `\tilde{V}_{R,T}^\sigma` at `T = \langle t_\sigma^{RL} \rangle` (lines 184, 192):
  `vecFieldDiv_fhnPaperDrift_rightEq_neg`, `iInf_ereal_fhnOMActionWithDeriv_eq_bot`,
  `fhnFiniteTimeOMQuasipotential`, `iInf_fhnFiniteTimeOMQuasipotential_zero_sigma`.
- Onsager–Machlup action for the multiplicative-noise COMP system in additive-noise Lamperti
  coordinates `(x, y) ↦ (2√x, 2√y)` (line 213): `compTransformedOMActionC1`,
  `compTransformedOMActionC1_zero_sigma_comp_eq_fwActionC1`,
  `compTransformedOMActionC1_comp_eq_add`.

## Formalization Notes

None.
-/

public section

open Filter Matrix MeasureTheory PaperLib.ProbabilityTheory ProbabilityTheory Set Topology
open scoped ComplexOrder InnerProductSpace

namespace Papers.arxiv_2311_10231

/-! ### 1. FHN Onsager–Machlup Action and Positive Divergence at the Saddle -/

section FHNOnsagerMachlup

/-- The finite-noise Onsager–Machlup action functional `\tilde{S}_T^\sigma[\varphi]` on `C¹` paths
for the paper's FitzHugh–Nagumo system (`β = 3`, unit covariance `Q = I₂`). -/
noncomputable def fhnOMActionC1 (T σ ε : ℝ) (φ : ℝ → EuclideanSpace ℝ (Fin 2)) : ℝ :=
  omActionC1 T σ (fhnPaperDrift ε) (fun _ ↦ 1) φ

theorem fhnOMActionC1_def (T σ ε : ℝ) :
    fhnOMActionC1 T σ ε = omActionC1 T σ (fhnPaperDrift ε) (fun _ ↦ 1) := by rfl

@[grind =] theorem fhnOMActionC1_apply (T σ ε : ℝ) (φ : ℝ → EuclideanSpace ℝ (Fin 2)) :
    fhnOMActionC1 T σ ε φ = omActionC1 T σ (fhnPaperDrift ε) (fun _ ↦ 1) φ := by rfl

/-- At vanishing noise `σ = 0`, `fhnOMActionC1` reduces to the Freidlin–Wentzell action. -/
@[simp, grind =] theorem fhnOMActionC1_zero_sigma (T ε : ℝ) (φ : ℝ → EuclideanSpace ℝ (Fin 2)) :
    fhnOMActionC1 T 0 ε φ = fwActionC1 T (fhnPaperDrift ε) (fun _ ↦ 1) φ := by
  simp [fhnOMActionC1]

/-- Explicit decomposition of `fhnOMActionC1` into the Freidlin–Wentzell action plus the
divergence integral `(σ² / 2) ∫_0^T (ε⁻¹ (1 - 3 u(t)²) - 3) dt`. -/
theorem fhnOMActionC1_eq_fwActionC1_add (T σ ε : ℝ) (φ : ℝ → EuclideanSpace ℝ (Fin 2)) :
    fhnOMActionC1 T σ ε φ =
      fwActionC1 T (fhnPaperDrift ε) (fun _ ↦ 1) φ +
        (σ ^ 2 / 2) * ∫ t in (0 : ℝ)..T, (ε⁻¹ * (1 - 3 * (φ t 0) ^ 2) - 3) := by
  rw [fhnOMActionC1_apply, omActionC1_apply, omDivPenalty_apply]
  simp only [vecFieldDiv_fhnPaperDrift]

/-- At the hyperbolic saddle `x_M = (0, 0)`, the FHN vector field has divergence
`∇ · b_FHN(x_M) = ε⁻¹ - 3`. -/
@[grind =] theorem vecFieldDiv_fhnPaperDrift_saddle (ε : ℝ) :
    vecFieldDiv (fhnPaperDrift ε) fhnSaddleEq = ε⁻¹ - 3 := by
  rw [vecFieldDiv_fhnPaperDrift, fhnSaddleEq_def]
  simp

/-- For `0 < ε`, the FHN divergence at the saddle `x_M` is strictly positive if and only if
`ε < 1 / 3` (`β = 3`). -/
theorem vecFieldDiv_fhnPaperDrift_saddle_pos_iff {ε : ℝ} (hε : 0 < ε) :
    0 < vecFieldDiv (fhnPaperDrift ε) fhnSaddleEq ↔ ε < 1 / 3 := by
  rw [vecFieldDiv_fhnPaperDrift_saddle, sub_pos, lt_inv_comm₀ (by norm_num) hε, one_div]

/-- **Saddle-avoidance divergence equivalence**: for `0 < ε`, positive divergence at the FHN
saddle `x_M` holds if and only if the saddle eigenvalue ratio satisfies `μ(ε, 3) < 1`. -/
theorem saddle_avoidance_div_iff_fhnMu_lt_one {ε : ℝ} (hε : 0 < ε) :
    0 < vecFieldDiv (fhnPaperDrift ε) fhnSaddleEq ↔ fhnMu ε 3 < 1 := by
  rw [vecFieldDiv_fhnPaperDrift_saddle_pos_iff hε, fhnMu_lt_one_iff hε (by norm_num)]

/-- In the saddle-avoidance regime `0 < ε < 1 / 3` with `σ ≠ 0` and `0 < T`, lingering at the
saddle `x_M` incurs a strictly positive Onsager–Machlup divergence penalty
`(σ² / 2) * T * (ε⁻¹ - 3) > 0`. -/
theorem fhnOMActionC1_const_saddle_pos {T σ ε : ℝ} (hT : 0 < T) (hσ : σ ≠ 0)
    (hε0 : 0 < ε) (hε1 : ε < 1 / 3) :
    0 < fhnOMActionC1 T σ ε (fun _ ↦ fhnSaddleEq) := by
  have hb0 : fhnPaperDrift ε fhnSaddleEq = 0 :=
    (fhnPaperDrift_eq_zero_iff hε0).mpr (Or.inr (Or.inr rfl))
  have hdiv : 0 < vecFieldDiv (fhnPaperDrift ε) fhnSaddleEq :=
    (vecFieldDiv_fhnPaperDrift_saddle_pos_iff hε0).mpr hε1
  rw [fhnOMActionC1_apply, omActionC1_const_of_eq_zero σ (fun _ ↦ 1) hT hb0]
  have hσ2 : 0 < σ ^ 2 / 2 := by positivity
  exact mul_pos (mul_pos hσ2 hT) hdiv

end FHNOnsagerMachlup

/-! ### 2. Unbounded-Horizon Collapse vs. Fixed-Horizon OM Quasipotential on FHN -/

section FHNHorizonContrast

/-- Divergence of `fhnPaperDrift ε` at the right stable equilibrium `x_R` for `0 < ε`. -/
theorem vecFieldDiv_fhnPaperDrift_rightEq {ε : ℝ} (hε : 0 < ε) :
    vecFieldDiv (fhnPaperDrift ε) fhnRightEq = -ε⁻¹ - 3 := by
  rw [vecFieldDiv_fhnPaperDrift, fhnRightEq_fst,
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2 / 3)]
  have hε_ne : ε ≠ 0 := hε.ne'
  field_simp [hε_ne]; ring

/-- At `x_R`, the FHN divergence is strictly negative for all `0 < ε`. -/
theorem vecFieldDiv_fhnPaperDrift_rightEq_neg {ε : ℝ} (hε : 0 < ε) :
    vecFieldDiv (fhnPaperDrift ε) fhnRightEq < 0 := by
  rw [vecFieldDiv_fhnPaperDrift_rightEq hε]
  have : 0 < ε⁻¹ := inv_pos.mpr hε
  linarith

/-- Divergence of `fhnPaperDrift ε` at the left stable equilibrium `x_L` for `0 < ε`. -/
theorem vecFieldDiv_fhnPaperDrift_leftEq {ε : ℝ} (hε : 0 < ε) :
    vecFieldDiv (fhnPaperDrift ε) fhnLeftEq = -ε⁻¹ - 3 := by
  rw [vecFieldDiv_fhnPaperDrift, fhnLeftEq_fst, neg_sq,
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2 / 3)]
  have hε_ne : ε ≠ 0 := hε.ne'
  field_simp [hε_ne]; ring

/-- At `x_L`, the FHN divergence is strictly negative for all `0 < ε`. -/
theorem vecFieldDiv_fhnPaperDrift_leftEq_neg {ε : ℝ} (hε : 0 < ε) :
    vecFieldDiv (fhnPaperDrift ε) fhnLeftEq < 0 := by
  rw [vecFieldDiv_fhnPaperDrift_leftEq hε]
  have : 0 < ε⁻¹ := inv_pos.mpr hε
  linarith

/-- **Ill-posedness of unconstrained time-horizon minimization for FHN**: for every `σ ≠ 0`,
`0 < ε`, and any endpoints `xR, xF ∈ ℝ²` (in particular `xR = fhnRightEq`, `xF = fhnLeftEq`),
minimizing the Onsager–Machlup action over all horizons `T > 0` yields `⊥` (`-∞`). -/
theorem iInf_ereal_fhnOMActionWithDeriv_eq_bot {σ ε : ℝ} (hσ : σ ≠ 0) (hε : 0 < ε)
    (xR xF : EuclideanSpace ℝ (Fin 2)) :
    (⨅ (T : ℝ) (_ : 0 < T) (φ : ℝ → EuclideanSpace ℝ (Fin 2))
      (u : ℝ → EuclideanSpace ℝ (Fin 2))
      (_ : IsACPathOn T φ u ∧ φ 0 = xR ∧ φ T = xF),
      (omActionWithDeriv T σ (fhnPaperDrift ε) (fun _ ↦ 1) φ u : EReal)) = ⊥ :=
  iInf_ereal_omActionWithDeriv_eq_bot
    ((contDiff_fhnPaperDrift ε).of_le le_top) continuous_const
    (fun _ ↦ Matrix.PosDef.one) hσ
    ((fhnPaperDrift_eq_zero_iff hε).mpr (Or.inl rfl))
    (vecFieldDiv_fhnPaperDrift_rightEq_neg hε) xR xF

/-- The fixed-horizon finite-noise Onsager–Machlup quasipotential `\tilde{V}_{R, T}^\sigma(x_F)`
for the FitzHugh–Nagumo model (`T > 0`, e.g. `T = \langle t_\sigma^{RL} \rangle`). -/
noncomputable def fhnFiniteTimeOMQuasipotential (T σ ε : ℝ)
    (xR xF : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  omQuasipotential T σ (fhnPaperDrift ε) (fun _ ↦ 1) xR xF

theorem fhnFiniteTimeOMQuasipotential_def (T σ ε : ℝ) :
    fhnFiniteTimeOMQuasipotential T σ ε =
      omQuasipotential T σ (fhnPaperDrift ε) (fun _ ↦ 1) := by rfl

@[grind =] theorem fhnFiniteTimeOMQuasipotential_apply (T σ ε : ℝ)
    (xR xF : EuclideanSpace ℝ (Fin 2)) :
    fhnFiniteTimeOMQuasipotential T σ ε xR xF =
      omQuasipotential T σ (fhnPaperDrift ε) (fun _ ↦ 1) xR xF := by rfl

/-- At `σ = 0`, `fhnFiniteTimeOMQuasipotential T 0 ε xR xF` equals the fixed-horizon
Freidlin–Wentzell infimum action on `[0, T]`. -/
theorem ofReal_fhnFiniteTimeOMQuasipotential_zero_sigma {T : ℝ} (hT : 0 < T) (ε : ℝ)
    (xR xF : EuclideanSpace ℝ (Fin 2)) :
    ENNReal.ofReal (fhnFiniteTimeOMQuasipotential T 0 ε xR xF) =
      ⨅ (φ : ℝ → EuclideanSpace ℝ (Fin 2)) (_ : φ 0 = xR ∧ φ T = xF),
        fwAction T (fhnPaperDrift ε) (fun _ ↦ 1) φ :=
  ofReal_omQuasipotential_zero_sigma hT (fhnPaperDrift ε)
    ((contDiff_fhnPaperDrift ε).of_le le_top) continuous_const (fun _ ↦ Matrix.PosDef.one) xR xF

/-- Taking the infimum over `T > 0` at `σ = 0` from the reference equilibrium `fhnRightEq`
recovers the infinite-horizon FHN Freidlin–Wentzell quasipotential `fhnQuasipotential ε xF`. -/
theorem iInf_fhnFiniteTimeOMQuasipotential_zero_sigma (ε : ℝ)
    (xF : EuclideanSpace ℝ (Fin 2)) :
    (⨅ T : {T : ℝ // 0 < T}, fhnFiniteTimeOMQuasipotential T.1 0 ε fhnRightEq xF) =
      fhnQuasipotential ε xF := by
  rw [fhnQuasipotential_apply]
  exact iInf_omQuasipotential_zero_sigma (fhnPaperDrift ε)
    ((contDiff_fhnPaperDrift ε).of_le le_top) continuous_const
    (fun _ ↦ Matrix.PosDef.one) fhnRightEq xF

end FHNHorizonContrast

/-! ### 3. COMP Onsager–Machlup Action in Lamperti Coordinates $(2\sqrt{x}, 2\sqrt{y})$ -/

section CompOnsagerMachlup

/-- The unit-covariance Onsager–Machlup action along an interior `C¹` trajectory `ψ` in Lamperti
coordinates `w = (2 √x, 2 √y)` for the COMP system with transformed Itô drift
`compTransformedItoDrift ε σ`. -/
noncomputable def compTransformedOMActionC1 (T σ ε : ℝ)
    (ψ : ℝ → EuclideanSpace ℝ (Fin 2)) : ℝ :=
  omActionC1 T σ (compTransformedItoDrift ε σ) (fun _ ↦ 1) ψ

theorem compTransformedOMActionC1_def (T σ ε : ℝ) :
    compTransformedOMActionC1 T σ ε =
      omActionC1 T σ (compTransformedItoDrift ε σ) (fun _ ↦ 1) := by rfl

@[grind =] theorem compTransformedOMActionC1_apply (T σ ε : ℝ)
    (ψ : ℝ → EuclideanSpace ℝ (Fin 2)) :
    compTransformedOMActionC1 T σ ε ψ =
      omActionC1 T σ (compTransformedItoDrift ε σ) (fun _ ↦ 1) ψ := by rfl

/-- At vanishing noise `σ = 0`, `compTransformedOMActionC1` pulled back along `compSqrtMap`
equals the multiplicative-noise COMP Freidlin–Wentzell action `fwActionC1`. -/
theorem compTransformedOMActionC1_zero_sigma_comp_eq_fwActionC1 {T : ℝ} (hT : 0 < T) (ε : ℝ)
    {φ : ℝ → EuclideanSpace ℝ (Fin 2)} (hφ : ContDiffOn ℝ 1 φ (Set.Icc 0 T))
    (hφPos : φ '' Set.Icc 0 T ⊆ compPosQuadrant) :
    compTransformedOMActionC1 T 0 ε (compSqrtMap ∘ φ) =
      fwActionC1 T (compPaperDrift ε) compCovariance φ := by
  rw [compTransformedOMActionC1_apply, omActionC1_zero_sigma,
    ← fwActionC1_compPaperDrift_eq_transformed hT ε hφ hφPos]

/-- Exact decomposition of the Lamperti-transformed COMP Onsager–Machlup action along
`compSqrtMap ∘ φ` into the unit-covariance Freidlin–Wentzell action of
`compTransformedItoDrift ε σ` plus the finite-noise divergence penalty. -/
theorem compTransformedOMActionC1_comp_eq_add (T σ ε : ℝ)
    (φ : ℝ → EuclideanSpace ℝ (Fin 2)) :
    compTransformedOMActionC1 T σ ε (compSqrtMap ∘ φ) =
      fwActionC1 T (compTransformedItoDrift ε σ) (fun _ ↦ 1) (compSqrtMap ∘ φ) +
        (σ ^ 2 / 2) * ∫ t in (0 : ℝ)..T,
          vecFieldDiv (compTransformedItoDrift ε σ) (compSqrtMap (φ t)) := by
  rw [compTransformedOMActionC1_apply, omActionC1_apply, omDivPenalty_apply]
  rfl

end CompOnsagerMachlup

end Papers.arxiv_2311_10231
