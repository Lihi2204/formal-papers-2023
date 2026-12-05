module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Christian Helanow and Josefin Ahlkrona,
"Theoretical results on a block preconditioner used in ice-sheet modeling: eigenvalue bounds for
singular power-law fluids", arXiv:2307.14688 (v1), https://arxiv.org/abs/2307.14688. Original
paper copyright (c) 2023 Christian Helanow and Josefin Ahlkrona, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors or
copyright holders is implied. See README.md. -/

public import Papers.arxiv_2307_14688.GalerkinInfSup

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Algebra.Order.Field

/-!
# Schur-Complement Eigenvalue Bounds for Regularized Power-Law Stokes Preconditioners

Formalizes in Lean with standard axioms the main two-sided eigenvalue bounds of Proposition 1
(`\label{prop:mainprop}`), Remarks 2--3 parameter dependence and linearization comparisons, and
Figure 3--4 specializations from `arXiv:2307.14688v1` (`HelanowAhlkrona2023.tex`, Sections 4--5):

1. **Main Theorem: Proposition 1 (`prop1_M_schur_quadForm_bounds`, `prop1_M_eigenvalue_bounds`,
   `prop1_Mnu_schur_quadForm_bounds`, `prop1_Mnu_eigenvalue_bounds`)**:
   * For `S̃ = M` (`\label{prop:M_bounds}`, repaired with the missing `1 / ν₀` factor in the
     lower bound):
     `(c₀² / ν₀) ε^{2 - p} ≤ λ ≤ (ε² + ‖Du_h^k‖_{L^∞}²)^{(2 - p) / 2} / (ν₀ (1 + γ(p - 2)))`.
   * For `S̃ = M_ν` (`\label{prop:Mnu_bounds}`):
     `c_ν² ≤ λ ≤ d / (1 + γ(p - 2))`.
2. **Figures 3--4 and Remark 3 (`prop1_M_newton_glen_eigenvalue_bounds`,
   `prop1_Mnu_newton_glen_2d_eigenvalue_bounds`, `prop1_M_lowerBound_strictMonoOn`,
   `prop1_M_lowerBound_tendsto_zero`, `prop1_M_condBound_strictAntiOn`,
   `prop1_M_condBound_tendsto_atTop`, `prop1_Mnu_eigenvalue_bounds_indep_eps`,
   `prop1_M_picard_upperBound_lt_newton_upperBound`,
   `prop1_Mnu_picard_upperBound_lt_newton_upperBound`)**:
   Newton Glen specializations (`3 / ν₀` and `6` for `γ = 1, p = 4/3, d = 2`), exact `ε`-scaling
   monotonicity and `ε → 0⁺` degeneracy of `M⁻¹ S` vs. `ε`-independence of the `M_ν⁻¹ S` upper
   bound, and strict Picard-vs.-Newton upper-bound ordering for `1 < p < 2`.

## Main declarations

* Proposition 1 and zero-strain identity:
  `Papers.«arxiv-2307.14688».linearizedViscousForm_zero_self`,
  `Papers.«arxiv-2307.14688».prop1_M_schur_quadForm_bounds`,
  `Papers.«arxiv-2307.14688».prop1_M_eigenvalue_bounds`,
  `Papers.«arxiv-2307.14688».prop1_Mnu_schur_quadForm_bounds`,
  `Papers.«arxiv-2307.14688».prop1_Mnu_eigenvalue_bounds`.
* Figure 3--4 specializations and Remark 3 parameter analysis:
  `Papers.«arxiv-2307.14688».prop1_M_newton_glen_eigenvalue_bounds`,
  `Papers.«arxiv-2307.14688».prop1_Mnu_newton_glen_2d_eigenvalue_bounds`,
  `Papers.«arxiv-2307.14688».prop1_M_lowerBound_strictMonoOn`,
  `Papers.«arxiv-2307.14688».prop1_M_lowerBound_tendsto_zero`,
  `Papers.«arxiv-2307.14688».prop1_M_condBound_strictAntiOn`,
  `Papers.«arxiv-2307.14688».prop1_M_condBound_tendsto_atTop`,
  `Papers.«arxiv-2307.14688».prop1_Mnu_eigenvalue_bounds_indep_eps`,
  `Papers.«arxiv-2307.14688».prop1_M_picard_upperBound_lt_newton_upperBound`,
  `Papers.«arxiv-2307.14688».prop1_Mnu_picard_upperBound_lt_newton_upperBound`.

## Source correspondence

Formalizes `arXiv:2307.14688v1` (`HelanowAhlkrona2023.tex`):
* Section 4, Proposition 1 (`\label{prop:mainprop}`, `\label{prop:M_bounds}`,
  `\label{prop:Mnu_bounds}`, lines 405--476) and Remark 3 (lines 482--484).
* Section 5, Figures 3--4 captions (lines 631--635, 686).

## Formalization notes

* Section 4, Proposition 1(i) (`arXiv:2307.14688v1`, `\label{prop:M_bounds}`, line 410; proof
  line 453; Figure 3 caption, line 631): the paper states the lower eigenvalue bound for `M⁻¹ S`
  as `c₀² ε^{2 - p} ≤ λ`, omitting the factor `1 / ν₀` coming from `ν_max = ν(0) = ν₀ ε^{p - 2}`
  (Lemma 2(ii), `\label{lem:B2}`, line 374) via `c₀² / ν_max = (c₀² / ν₀) ε^{2 - p}`. Theorem
  `prop1_M_eigenvalue_bounds` proves the sharp lower bound `(c₀² / ν₀) ε^{2 - p} ≤ λ`.
-/

public section

noncomputable section

namespace Papers.arxiv_2307_14688

open Filter MeasureTheory Metric Set TopologicalSpace TauCeti TauCeti.PDE
open scoped ENNReal InnerProductSpace Matrix NNReal Topology

attribute [local instance] TauCeti.W1p0.instNormedAddCommGroup TauCeti.W1p0.instInnerProductSpace

/-! ### Section 3: Main Theorem — Proposition 1 (`\label{prop:mainprop}`) and Section 3 Bounds -/

section MainEigenvalueBounds

variable {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]

private theorem dotProduct_stokesSchurMatrix_le_of_bilin [Nonempty ι]
    {V Q : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup Q] [Module ℝ Q]
    {ν₀ ε p : ℝ} (hν : 0 ≤ ν₀) (hε : 0 < ε) (hp : p ≤ 2) (γ : ℝ)
    {u_k : SobolevH1Vec Ω}
    {φ : ι → SobolevH10Vec Ω}
    {ψ : κ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    (bφ : Module.Basis ι ℝ V) (bψ : Module.Basis κ ℝ Q)
    (ιV : V →ₗ[ℝ] SobolevH10Vec Ω) (hιV : ∀ i : ι, ιV (bφ i) = φ i)
    (ιQ : Q →ₗ[ℝ] Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hιQ : ∀ j : κ, ιQ (bψ j) = ψ j)
    {m : Q →ₗ[ℝ] Q →ₗ[ℝ] ℝ}
    (hA : (stokesViscousMatrix ν₀ ε p γ u_k φ).PosDef) {β : ℝ}
    (hbilin : ∀ (v_h : V) (q_h : Q),
      (divPressureForm (sobolevH10VecInclL (ιV v_h)) (ιQ q_h)) ^ 2 ≤
        β * linearizedViscousForm ν₀ ε p γ u_k
              (sobolevH10VecInclL (ιV v_h)) (sobolevH10VecInclL (ιV v_h)) *
          m q_h q_h)
    (q : κ → ℝ) :
    q ⬝ᵥ (stokesSchurMatrix ν₀ ε p γ u_k φ ψ *ᵥ q) ≤
      β * (q ⬝ᵥ (Matrix.galerkinStiffness m bψ *ᵥ q)) := by
  let aV : V →ₗ[ℝ] V →ₗ[ℝ] ℝ :=
    (linearizedViscousBilin hν hε hp γ u_k).compl₁₂ ιV ιV
  let bVQ : V →ₗ[ℝ] Q →ₗ[ℝ] ℝ :=
    (divPressureBilin Ω).compl₁₂ ιV ιQ
  have hA_gal : Matrix.galerkinStiffness aV bφ = stokesViscousMatrix ν₀ ε p γ u_k φ := by
    ext i j
    simp only [Matrix.galerkinStiffness_apply, aV, LinearMap.compl₁₂_apply,
      linearizedViscousBilin_apply, stokesViscousMatrix_apply, hιV]
    exact linearizedViscousForm_symm ν₀ ε p γ u_k _ _
  have hdiv_gal : (Matrix.of fun i j ↦ bVQ (bφ j) (bψ i)) = stokesDivMatrix φ ψ := by
    ext i j
    simp only [Matrix.of_apply, bVQ, LinearMap.compl₁₂_apply, divPressureBilin_apply,
      divPressureForm_def, sobolevDivH10L_apply, stokesDivMatrix_apply, hιV, hιQ]
  have hA_pos : (Matrix.galerkinStiffness aV bφ).PosDef := by
    rwa [hA_gal]
  have hbilin' : ∀ (v_h : V) (q_h : Q), (bVQ v_h q_h) ^ 2 ≤ β * aV v_h v_h * m q_h q_h := by
    intro v_h q_h
    simpa only [bVQ, aV, LinearMap.compl₁₂_apply, divPressureBilin_apply,
      linearizedViscousBilin_apply] using hbilin v_h q_h
  have hup := dotProduct_schurMatrix_galerkin_le_mul_of_bilin bφ bψ hA_pos hbilin' q
  dsimp only at hup
  rw [hA_gal, hdiv_gal, ← stokesSchurMatrix_def] at hup
  exact hup

private theorem dotProduct_stokesSchurMatrix_le_of_span_bilin [Nonempty ι]
    {ν₀ ε p : ℝ} (hν : 0 ≤ ν₀) (hε : 0 < ε) (hp : p ≤ 2) (γ : ℝ)
    {u_k : SobolevH1Vec Ω}
    {φ : ι → SobolevH10Vec Ω} (hφ : LinearIndependent ℝ φ)
    {ψ : κ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    (hψ : LinearIndependent ℝ ψ)
    (m : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) →ₗ[ℝ]
      Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) →ₗ[ℝ] ℝ)
    (M : Matrix κ κ ℝ)
    (hM_eq : ∀ i j : κ, m (ψ j) (ψ i) = M i j)
    (hA : (stokesViscousMatrix ν₀ ε p γ u_k φ).PosDef) {β : ℝ}
    (hbilin : ∀ (v : SobolevH10Vec Ω)
      (q : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))),
      (divPressureForm (sobolevH10VecInclL v) q) ^ 2 ≤
        β * linearizedViscousForm ν₀ ε p γ u_k
              (sobolevH10VecInclL v) (sobolevH10VecInclL v) *
          m q q)
    (q : κ → ℝ) :
    q ⬝ᵥ (stokesSchurMatrix ν₀ ε p γ u_k φ ψ *ᵥ q) ≤ β * (q ⬝ᵥ (M *ᵥ q)) := by
  let V_h := Submodule.span ℝ (Set.range φ)
  let Q_h := Submodule.span ℝ (Set.range ψ)
  have hbφ (i : ι) : ((Module.Basis.span hφ) i : SobolevH10Vec Ω) = φ i :=
    congrArg Subtype.val (Module.Basis.span_apply hφ i)
  have hbψ (i : κ) :
      ((Module.Basis.span hψ) i : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) =
        ψ i :=
    congrArg Subtype.val (Module.Basis.span_apply hψ i)
  have hM_gal : Matrix.galerkinStiffness
      (m.compl₁₂ Q_h.subtype Q_h.subtype) (Module.Basis.span hψ) = M := by
    ext i j
    simp only [Matrix.galerkinStiffness_apply, LinearMap.compl₁₂_apply,
      Submodule.coe_subtype, hbψ, hM_eq]
  have hup := dotProduct_stokesSchurMatrix_le_of_bilin hν hε hp γ
    (Module.Basis.span hφ) (Module.Basis.span hψ) V_h.subtype hbφ Q_h.subtype hbψ
    (m := m.compl₁₂ Q_h.subtype Q_h.subtype) hA
    (fun v_h q_h ↦ hbilin v_h.1 q_h.1) q
  rwa [hM_gal] at hup

private lemma sq_inner_sobolevDivH10L_le
    (v : SobolevH10Vec Ω) (q : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    ⟪sobolevDivH10L v, q⟫_ℝ ^ 2 ≤ ‖sobolevDivH10L v‖ ^ 2 * ‖q‖ ^ 2 := by
  have habs : |⟪sobolevDivH10L v, q⟫_ℝ| ≤ ‖sobolevDivH10L v‖ * ‖q‖ :=
    abs_real_inner_le_norm (sobolevDivH10L v) q
  calc ⟪sobolevDivH10L v, q⟫_ℝ ^ 2
      = |⟪sobolevDivH10L v, q⟫_ℝ| ^ 2 := (sq_abs _).symm
    _ ≤ (‖sobolevDivH10L v‖ * ‖q‖) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) habs 2
    _ = ‖sobolevDivH10L v‖ ^ 2 * ‖q‖ ^ 2 := mul_pow _ _ 2

private lemma sq_le_mul_div_of_le {α ip nd_sq ns_sq L W : ℝ} (hα : 0 < α) (hW : 0 ≤ W)
    (h1 : ip ^ 2 ≤ nd_sq * W) (h2 : nd_sq ≤ ns_sq) (h3 : α * ns_sq ≤ L) :
    ip ^ 2 ≤ (1 / α) * L * W := by
  have hmul : α * ip ^ 2 ≤ L * W :=
    calc α * ip ^ 2 ≤ α * (nd_sq * W) := mul_le_mul_of_nonneg_left h1 hα.le
      _ ≤ α * (ns_sq * W) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2 hW) hα.le
      _ = (α * ns_sq) * W := by ring
      _ ≤ L * W := mul_le_mul_of_nonneg_right h3 hW
  calc ip ^ 2 ≤ (L * W) / α := (le_div_iff₀' hα).mpr hmul
    _ = (1 / α) * L * W := by ring

private lemma sq_le_div_mul_of_dim_le {γp d ip wd ws L W : ℝ} (hγp : 0 < γp) (hd : 0 ≤ d)
    (hW : 0 ≤ W) (h1 : ip ^ 2 ≤ wd * W) (h2 : wd ≤ d * ws) (h3 : γp * ws ≤ L) :
    ip ^ 2 ≤ (d / γp) * L * W := by
  have hmul : γp * ip ^ 2 ≤ (d * L) * W :=
    calc γp * ip ^ 2 ≤ γp * (wd * W) := mul_le_mul_of_nonneg_left h1 hγp.le
      _ ≤ γp * ((d * ws) * W) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2 hW) hγp.le
      _ = (d * (γp * ws)) * W := by ring
      _ ≤ (d * L) * W := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h3 hd) hW
  calc ip ^ 2 ≤ ((d * L) * W) / γp := (le_div_iff₀' hγp).mpr hmul
    _ = (d / γp) * L * W := by ring

private lemma sq_divPressureForm_eq_sq_inner_div
    (v : SobolevH10Vec Ω) (q : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    divPressureForm (sobolevH10VecInclL v) q ^ 2 =
      ⟪sobolevDivL (sobolevH10VecInclL v), q⟫_ℝ ^ 2 :=
  (congrArg (· ^ 2) (divPressureForm_def _ _)).trans (neg_sq _)

private lemma sq_divPressureForm_eq_sq_inner_divH10
    (v : SobolevH10Vec Ω) (q : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    divPressureForm (sobolevH10VecInclL v) q ^ 2 = ⟪sobolevDivH10L v, q⟫_ℝ ^ 2 :=
  (sq_divPressureForm_eq_sq_inner_div v q).trans
    (congrArg (fun x ↦ ⟪x, q⟫_ℝ ^ 2) (sobolevDivH10L_apply v).symm)

private lemma sq_norm_sobolevDivH10L_le (v : SobolevH10Vec Ω) :
    ‖sobolevDivH10L v‖ ^ 2 ≤ ‖sobolevSymmStrainL (sobolevH10VecInclL v)‖ ^ 2 :=
  pow_le_pow_left₀ (norm_nonneg _) (norm_div_le_norm_symmStrain v) 2

private lemma bilin_divPressure_sq_le_viscous_mul_l2
    {ν₀ ε p γ α_lo : ℝ} (hν : 0 ≤ ν₀) (hε : 0 < ε) (hp : p ≤ 2) (hγ : 0 ≤ γ)
    (hγp : 0 ≤ 1 + γ * (p - 2)) (hα_pos : 0 < α_lo)
    {u_k : SobolevH1Vec Ω} (hu_k : HasBoundedStrain u_k)
    (hα_def : α_lo = (1 + γ * (p - 2)) * powerLawViscosityScalar ν₀ ε p (strainLInftyNorm u_k ^ 2))
    (v : SobolevH10Vec Ω) (q : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    divPressureForm (sobolevH10VecInclL v) q ^ 2 ≤
      (1 / α_lo) * linearizedViscousForm ν₀ ε p γ u_k
        (sobolevH10VecInclL v) (sobolevH10VecInclL v) *
        ‖q‖ ^ 2 := by
  subst hα_def
  exact le_of_eq_of_le (sq_divPressureForm_eq_sq_inner_divH10 v q)
    (sq_le_mul_div_of_le hα_pos (sq_nonneg ‖q‖) (sq_inner_sobolevDivH10L_le v q)
      (sq_norm_sobolevDivH10L_le v)
      (hu_k.le_linearizedViscousForm_self hν hε hp hγ hγp (sobolevH10VecInclL v)))

private lemma bilin_divPressure_sq_le_viscous_mul_invWeighted
    {ν₀ ε p γ : ℝ} (hν : 0 < ν₀) (hε : 0 < ε) (hp : p ≤ 2) (hγ : 0 ≤ γ)
    (hγp : 0 < 1 + γ * (p - 2))
    {u_k : SobolevH1Vec Ω} (hu_k : HasBoundedStrain u_k)
    (v : SobolevH10Vec Ω) (q : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    divPressureForm (sobolevH10VecInclL v) q ^ 2 ≤
      ((d : ℝ) / (1 + γ * (p - 2))) *
        linearizedViscousForm ν₀ ε p γ u_k (sobolevH10VecInclL v) (sobolevH10VecInclL v) *
        invWeightedL2NormSq (powerLawViscosity ν₀ ε p u_k) q := by
  have hneg := sq_divPressureForm_eq_sq_inner_div v q
  have hw_meas : AEStronglyMeasurable (powerLawViscosity ν₀ ε p u_k)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    aestronglyMeasurable_powerLawViscosity ν₀ ε p u_k
  have hw_nn : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      0 ≤ powerLawViscosity ν₀ ε p u_k x :=
    Filter.Eventually.of_forall (powerLawViscosity_nonneg hν.le hε p u_k)
  have hw_hi_ae : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      powerLawViscosity ν₀ ε p u_k x ≤ nuMax ν₀ ε p :=
    Filter.Eventually.of_forall (powerLawViscosity_le_nuMax hν.le hε hp u_k)
  have hw_bd : ∃ M : ℝ, ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      powerLawViscosity ν₀ ε p u_k x ≤ M :=
    ⟨nuMax ν₀ ε p, hw_hi_ae⟩
  have hcs := sq_inner_sobolevDivL_le_weightedDivNormSq_mul_invWeightedL2NormSq
    hw_meas (powerLawViscosityScalar_pos hν hε (sq_nonneg (strainLInftyNorm u_k)) p)
    (hu_k.ae_le_powerLawViscosity hν.le hε hp) hw_hi_ae (sobolevH10VecInclL v) q
  have hdiv := weightedDivNormSq_le_dim_mul_weightedStrainNormSq
    hw_meas hw_nn hw_bd (sobolevH10VecInclL v)
  have hcoerc := le_linearizedViscousForm_self hν.le hε hp hγ u_k (sobolevH10VecInclL v)
  have hinv_nn : 0 ≤ invWeightedL2NormSq (powerLawViscosity ν₀ ε p u_k) q :=
    invWeightedL2NormSq_nonneg hw_nn q
  exact le_of_eq_of_le hneg
    (sq_le_div_mul_of_dim_le hγp (Nat.cast_nonneg d) hinv_nn hcs hdiv hcoerc)

private lemma ae_linearizedViscousIntegrand_zero
    {ν₀ ε p : ℝ} (hε : 0 < ε) (γ : ℝ) (u : SobolevH1Vec Ω) :
    ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      linearizedViscousIntegrand ν₀ ε p γ (0 : SobolevH1Vec Ω) u u x =
        nuMax ν₀ ε p * strainNormSq u x := by
  have h0 : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      strainNormSq (0 : SobolevH1Vec Ω) x = 0 := ae_strainNormSq_zero
  have hcol : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      strainColon (0 : SobolevH1Vec Ω) u x = 0 :=
    ae_strainColon_zero_left u
  have hpow : (ε ^ 2) ^ ((p - 2) / 2) = ε ^ (p - 2) := by
    rw [← Real.rpow_natCast ε 2, ← Real.rpow_mul hε.le]
    congr 1
    ring
  filter_upwards [h0, hcol] with x hx0 hcol0
  rw [linearizedViscousIntegrand_apply, powerLawViscosity_apply,
    powerLawViscosityScalar_apply, hx0, ← strainNormSq_eq_strainColon_self, hcol0,
    add_zero, zero_mul, mul_zero, add_zero, hpow, ← nuMax_def]

/-- Exact evaluation of the linearized viscous quadratic form at `u_k = 0`:
`a'(0)(v, v) = ν_max ‖Dv‖_{L²}²` for both Picard (`γ = 0`) and Newton (`γ = 1`) linearizations. -/
theorem linearizedViscousForm_zero_self
    {ν₀ ε p : ℝ} (hε : 0 < ε) (γ : ℝ)
    (v : SobolevH10Vec Ω) :
    linearizedViscousForm ν₀ ε p γ (0 : SobolevH1Vec Ω)
      (sobolevH10VecInclL v) (sobolevH10VecInclL v) =
      nuMax ν₀ ε p * ‖sobolevSymmStrainL (sobolevH10VecInclL v)‖ ^ 2 :=
  (linearizedViscousForm_def ν₀ ε p γ 0
    (sobolevH10VecInclL v) (sobolevH10VecInclL v)).trans
    ((integral_congr_ae (ae_linearizedViscousIntegrand_zero hε γ (sobolevH10VecInclL v))).trans
      ((integral_const_mul _ _).trans
        (congrArg (nuMax ν₀ ε p * ·) (integral_strainNormSq_eq_norm_sq _))))

/-- **Proposition 1(i), quadratic-form Schur enclosure (`\label{prop:M_bounds}`, lines 440--454)**:
on conforming finite elements `(V_h, Q_h) = (span φ, span ψ)` over a bounded open domain `Ω ⊆ ℝ^d`
with `HasBoundedStrain u_k` and full-row-rank `B`, for all `q : κ → ℝ`:
`((c₀² / ν₀) ε^{2 - p}) (q ⬝ᵥ M q) ≤ q ⬝ᵥ S q ≤
((ε² + ‖Du_k‖_{L^∞}²)^{(2 - p) / 2} / (ν₀ (1 + γ(p - 2)))) (q ⬝ᵥ M q)`. -/
theorem prop1_M_schur_quadForm_bounds [Nonempty ι] [Nonempty κ]
    (hb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {ν₀ ε p γ : ℝ} (hν : 0 < ν₀) (hε : 0 < ε) (hp : p ≤ 2) (hγ : 0 ≤ γ)
    (hγp : 0 < 1 + γ * (p - 2)) {u_k : SobolevH1Vec Ω} (hu_k : HasBoundedStrain u_k)
    {φ : ι → SobolevH10Vec Ω} (hφ : LinearIndependent ℝ φ)
    {ψ : κ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    (hψ : LinearIndependent ℝ ψ)
    (hB : (stokesDivMatrix φ ψ).HasFullRowRank) (q : κ → ℝ) :
    let c₀ := discreteLbbConst (Submodule.span ℝ (Set.range φ)) (Submodule.span ℝ (Set.range ψ))
    let M := pressureMassMatrix ψ
    let S := stokesSchurMatrix ν₀ ε p γ u_k φ ψ
    ((c₀ ^ 2 / ν₀) * ε ^ (2 - p)) * (q ⬝ᵥ (M *ᵥ q)) ≤ q ⬝ᵥ (S *ᵥ q) ∧
      q ⬝ᵥ (S *ᵥ q) ≤
        ((ε ^ 2 + strainLInftyNorm u_k ^ 2) ^ ((2 - p) / 2) / (ν₀ * (1 + γ * (p - 2)))) *
          (q ⬝ᵥ (M *ᵥ q)) := by
  intro c₀ M S
  have hA := posDef_stokesViscousMatrix hb hν hε hp hγ hγp hu_k hφ
  have hGrad := posDef_stokesGradInnerMatrix hb hφ
  have hM := posDef_pressureMassMatrix hψ
  have hnumax_pos : 0 < nuMax ν₀ ε p := nuMax_pos hν hε p
  refine ⟨?_, ?_⟩
  · have hAT : ∀ v : ι → ℝ,
        v ⬝ᵥ (stokesViscousMatrix ν₀ ε p γ u_k φ *ᵥ v) ≤
          nuMax ν₀ ε p * (v ⬝ᵥ (stokesGradInnerMatrix φ *ᵥ v)) := fun v ↦ by
      rw [dotProduct_stokesViscousMatrix_mulVec hν.le hε hp γ u_k φ v,
        dotProduct_stokesGradInnerMatrix_mulVec]
      have h1 := linearizedViscousForm_self_le_nuMax_mul_norm_sq hν.le hε hp hγ u_k
        (sobolevH10VecInclL (∑ i, v i • φ i))
      have h2 : ‖sobolevSymmStrainL (sobolevH10VecInclL (∑ i, v i • φ i))‖ ^ 2 ≤
          ‖sobolevGradL (sobolevH10VecInclL (∑ i, v i • φ i))‖ ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (norm_symmStrain_le_norm_grad _) 2
      exact h1.trans (mul_le_mul_of_nonneg_left h2 hnumax_pos.le)
    have hlow := algInfSup_sq_div_mul_dotProduct_le_schurMatrix
      hB hA hGrad hM hnumax_pos hAT q
    have hcoeff : (c₀ ^ 2 / ν₀) * ε ^ (2 - p) =
        (Matrix.algInfSup (stokesDivMatrix φ ψ) (stokesGradInnerMatrix φ) M) ^ 2 /
          nuMax ν₀ ε p := by
      have hc₀ : c₀ = Matrix.algInfSup (stokesDivMatrix φ ψ) (stokesGradInnerMatrix φ) M :=
        discreteLbbConst_eq_algInfSup hφ hψ
      have hpow_ne : ε ^ (p - 2) ≠ 0 := (Real.rpow_pos_of_pos hε _).ne'
      have hprod : ε ^ (2 - p) * ε ^ (p - 2) = 1 := by
        rw [← Real.rpow_add hε]
        norm_num
      rw [hc₀, nuMax_def]
      field_simp [hν.ne', hpow_ne]
      rw [mul_assoc, hprod, mul_one]
    rw [hcoeff]
    rw [← stokesSchurMatrix_def] at hlow
    exact hlow
  · obtain ⟨α_lo, hα_def⟩ : ∃ α_lo,
        α_lo = (1 + γ * (p - 2)) * powerLawViscosityScalar ν₀ ε p (strainLInftyNorm u_k ^ 2) :=
      ⟨_, rfl⟩
    have hα_pos : 0 < α_lo := by
      rw [hα_def]
      exact mul_pos hγp (powerLawViscosityScalar_pos hν hε (sq_nonneg _) p)
    have hup := dotProduct_stokesSchurMatrix_le_of_span_bilin hν.le hε hp γ hφ hψ
      (l2PressureBilin Ω) (pressureMassMatrix ψ)
      (fun i j ↦ by
        rw [l2PressureBilin_apply, pressureMassMatrix_apply]
        exact real_inner_comm _ _)
      hA (β := 1 / α_lo)
      (fun v q₀ ↦ le_of_le_of_eq
        (bilin_divPressure_sq_le_viscous_mul_l2 hν.le hε hp hγ hγp.le hα_pos hu_k hα_def v q₀)
        (congrArg (fun x ↦
          (1 / α_lo) * linearizedViscousForm ν₀ ε p γ u_k
            (sobolevH10VecInclL v) (sobolevH10VecInclL v) * x)
          (l2PressureBilin_self q₀).symm))
      q
    have hcoeff_up : 1 / α_lo =
        (ε ^ 2 + strainLInftyNorm u_k ^ 2) ^ ((2 - p) / 2) / (ν₀ * (1 + γ * (p - 2))) := by
      have hbase : 0 < ε ^ 2 + strainLInftyNorm u_k ^ 2 := by positivity
      have hpow_ne : (ε ^ 2 + strainLInftyNorm u_k ^ 2) ^ ((p - 2) / 2) ≠ 0 :=
        (Real.rpow_pos_of_pos hbase _).ne'
      have hprod : (ε ^ 2 + strainLInftyNorm u_k ^ 2) ^ ((2 - p) / 2) *
          (ε ^ 2 + strainLInftyNorm u_k ^ 2) ^ ((p - 2) / 2) = 1 := by
        rw [← Real.rpow_add hbase]
        have hexp : (2 - p) / 2 + (p - 2) / 2 = 0 := by ring
        rw [hexp, Real.rpow_zero]
      rw [hα_def, powerLawViscosityScalar_apply]
      field_simp [hν.ne', hγp.ne', hpow_ne]
      rw [mul_comm ((ε ^ 2 + strainLInftyNorm u_k ^ 2) ^ ((p - 2) / 2)), hprod]
    rwa [hcoeff_up] at hup

/-- **Proposition 1(i), eigenvalue and condition-number bounds for `M⁻¹ S`**
(`\label{prop:M_bounds}`, line 410, repaired with `1 / ν₀`): under the hypotheses of
`prop1_M_schur_quadForm_bounds`, every real eigenvalue `lam` of `M⁻¹ S` (and `precondSchurMinEig`,
`precondSchurMaxEig`) satisfies
`(c₀² / ν₀) ε^{2 - p} ≤ lam ≤ (ε² + ‖Du_k‖_{L^∞}²)^{(2 - p) / 2} / (ν₀ (1 + γ(p - 2)))`,
with spectral condition number bounded by
`(ε² + ‖Du_k‖_{L^∞}²)^{(2 - p) / 2} / (c₀² (1 + γ(p - 2)) ε^{2 - p})`. -/
theorem prop1_M_eigenvalue_bounds [DecidableEq κ] [Nonempty ι] [Nonempty κ]
    (hb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {ν₀ ε p γ : ℝ} (hν : 0 < ν₀) (hε : 0 < ε) (hp : p ≤ 2) (hγ : 0 ≤ γ)
    (hγp : 0 < 1 + γ * (p - 2)) {u_k : SobolevH1Vec Ω} (hu_k : HasBoundedStrain u_k)
    {φ : ι → SobolevH10Vec Ω} (hφ : LinearIndependent ℝ φ)
    {ψ : κ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    (hψ : LinearIndependent ℝ ψ)
    (hB : (stokesDivMatrix φ ψ).HasFullRowRank) :
    let c₀ := discreteLbbConst (Submodule.span ℝ (Set.range φ)) (Submodule.span ℝ (Set.range ψ))
    let hM := posDef_pressureMassMatrix hψ
    let S := stokesSchurMatrix ν₀ ε p γ u_k φ ψ
    let hS := isSymm_stokesSchurMatrix ν₀ ε p γ u_k φ ψ
    let lo := (c₀ ^ 2 / ν₀) * ε ^ (2 - p)
    let hi := (ε ^ 2 + strainLInftyNorm u_k ^ 2) ^ ((2 - p) / 2) / (ν₀ * (1 + γ * (p - 2)))
    (∀ lam : ℝ, IsPrecondSchurEigenvalue (pressureMassMatrix ψ) S lam → lo ≤ lam ∧ lam ≤ hi) ∧
      lo ≤ precondSchurMinEig hM hS ∧
      precondSchurMaxEig hM hS ≤ hi ∧
      0 < precondSchurMinEig hM hS ∧
      precondSchurMaxEig hM hS / precondSchurMinEig hM hS ≤
        (ε ^ 2 + strainLInftyNorm u_k ^ 2) ^ ((2 - p) / 2) /
          (c₀ ^ 2 * (1 + γ * (p - 2)) * ε ^ (2 - p)) := by
  intro c₀ hM S hS lo hi
  have hc₀_pos : 0 < c₀ := discreteLbbConst_pos hb hφ hψ hB
  have hlo_pos : 0 < lo :=
    mul_pos (div_pos (sq_pos_of_ne_zero hc₀_pos.ne') hν) (Real.rpow_pos_of_pos hε _)
  have hquad := prop1_M_schur_quadForm_bounds hb hν hε hp hγ hγp hu_k hφ hψ hB
  have henc := precondSchur_eigenvalue_bounds_of_quadForm hM hS hlo_pos
    (fun q ↦ (hquad q).1) (fun q ↦ (hquad q).2)
  have hratio : hi / lo =
      (ε ^ 2 + strainLInftyNorm u_k ^ 2) ^ ((2 - p) / 2) /
        (c₀ ^ 2 * (1 + γ * (p - 2)) * ε ^ (2 - p)) := by
    dsimp only [lo, hi]
    have heps_ne : ε ^ (2 - p) ≠ 0 := (Real.rpow_pos_of_pos hε _).ne'
    field_simp [hν.ne', hγp.ne', hc₀_pos.ne', heps_ne]
  exact ⟨henc.1, henc.2.1, henc.2.2.1, henc.2.2.2.1, hratio ▸ henc.2.2.2.2⟩

/-- **Proposition 1(ii), quadratic-form Schur enclosure (`\label{prop:Mnu_bounds}`,
lines 456--475)**: on conforming finite elements `(V_h, Q_h) = (span φ, span ψ)` over a bounded
open domain `Ω ⊆ ℝ^d` with `HasBoundedStrain u_k` and full-row-rank `B`, for all `q : κ → ℝ`:
`c_ν² (q ⬝ᵥ M_ν q) ≤ q ⬝ᵥ S q ≤ (d / (1 + γ(p - 2))) (q ⬝ᵥ M_ν q)`. -/
theorem prop1_Mnu_schur_quadForm_bounds [Nonempty ι] [Nonempty κ]
    (hb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {ν₀ ε p γ : ℝ} (hν : 0 < ν₀) (hε : 0 < ε) (hp : p ≤ 2) (hγ : 0 ≤ γ)
    (hγp : 0 < 1 + γ * (p - 2)) {u_k : SobolevH1Vec Ω} (hu_k : HasBoundedStrain u_k)
    {φ : ι → SobolevH10Vec Ω} (hφ : LinearIndependent ℝ φ)
    {ψ : κ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    (hψ : LinearIndependent ℝ ψ)
    (hB : (stokesDivMatrix φ ψ).HasFullRowRank) (q : κ → ℝ) :
    let c_nu := discreteWeightedInfSupConst ν₀ ε p u_k
      (Submodule.span ℝ (Set.range φ)) (Submodule.span ℝ (Set.range ψ))
    let M_nu := weightedPressureMassMatrix ν₀ ε p u_k ψ
    let S := stokesSchurMatrix ν₀ ε p γ u_k φ ψ
    c_nu ^ 2 * (q ⬝ᵥ (M_nu *ᵥ q)) ≤ q ⬝ᵥ (S *ᵥ q) ∧
      q ⬝ᵥ (S *ᵥ q) ≤ ((d : ℝ) / (1 + γ * (p - 2))) * (q ⬝ᵥ (M_nu *ᵥ q)) := by
  intro c_nu M_nu S
  have hA := posDef_stokesViscousMatrix hb hν hε hp hγ hγp hu_k hφ
  have hWStr := posDef_stokesWeightedStrainInnerMatrix hb hν hε hp hu_k hφ
  have hMnu := posDef_weightedPressureMassMatrix hν hε hp hu_k hψ
  refine ⟨?_, ?_⟩
  · have hAT : ∀ v : ι → ℝ,
        v ⬝ᵥ (stokesViscousMatrix ν₀ ε p γ u_k φ *ᵥ v) ≤
          1 * (v ⬝ᵥ (stokesWeightedStrainInnerMatrix ν₀ ε p u_k φ *ᵥ v)) := fun v ↦ by
      rw [one_mul, dotProduct_stokesViscousMatrix_mulVec hν.le hε hp γ u_k φ v,
        dotProduct_stokesWeightedStrainInnerMatrix_mulVec hν.le hε hp u_k φ v]
      exact linearizedViscousForm_self_le_weightedStrainNormSq hν.le hε hp hγ u_k
        (sobolevH10VecInclL (∑ i, v i • φ i))
    have hlow := algInfSup_sq_div_mul_dotProduct_le_schurMatrix
      hB hA hWStr hMnu zero_lt_one hAT q
    rw [div_one, ← discreteWeightedInfSupConst_eq_algInfSup hν hε hp hu_k hφ hψ,
      ← stokesSchurMatrix_def] at hlow
    exact hlow
  · have hm_ae := aestronglyMeasurable_powerLawViscosity ν₀ ε p u_k
    have hlow_pos := powerLawViscosityScalar_pos hν hε (sq_nonneg (strainLInftyNorm u_k)) p
    have hlow_ae := hu_k.ae_le_powerLawViscosity hν.le hε hp
    exact dotProduct_stokesSchurMatrix_le_of_span_bilin hν.le hε hp γ hφ hψ
      (invWeightedPressureBilin hm_ae hlow_pos hlow_ae)
      (weightedPressureMassMatrix ν₀ ε p u_k ψ)
      (fun i j ↦ by
        rw [invWeightedPressureBilin_apply, weightedPressureMassMatrix_apply]
        refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
        ring)
      hA (β := (d : ℝ) / (1 + γ * (p - 2)))
      (fun v q₀ ↦ le_of_le_of_eq
        (bilin_divPressure_sq_le_viscous_mul_invWeighted hν hε hp hγ hγp hu_k v q₀)
        (congrArg (fun x ↦
          ((d : ℝ) / (1 + γ * (p - 2))) * linearizedViscousForm ν₀ ε p γ u_k
            (sobolevH10VecInclL v) (sobolevH10VecInclL v) * x)
          (invWeightedPressureBilin_self hm_ae hlow_pos hlow_ae q₀).symm))
      q

/-- **Proposition 1(ii), eigenvalue and condition-number bounds for `M_ν⁻¹ S`**
(`\label{prop:Mnu_bounds}`, line 414): under the hypotheses of `prop1_Mnu_schur_quadForm_bounds`,
every real eigenvalue `lam` of `M_ν⁻¹ S` (and `precondSchurMinEig`, `precondSchurMaxEig`)
satisfies
`c_ν² ≤ lam ≤ d / (1 + γ(p - 2))`,
with spectral condition number bounded by `d / (c_ν² (1 + γ(p - 2)))`. -/
theorem prop1_Mnu_eigenvalue_bounds [DecidableEq κ] [Nonempty ι] [Nonempty κ]
    (hb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {ν₀ ε p γ : ℝ} (hν : 0 < ν₀) (hε : 0 < ε) (hp : p ≤ 2) (hγ : 0 ≤ γ)
    (hγp : 0 < 1 + γ * (p - 2)) {u_k : SobolevH1Vec Ω} (hu_k : HasBoundedStrain u_k)
    {φ : ι → SobolevH10Vec Ω} (hφ : LinearIndependent ℝ φ)
    {ψ : κ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    (hψ : LinearIndependent ℝ ψ)
    (hB : (stokesDivMatrix φ ψ).HasFullRowRank) :
    let c_nu := discreteWeightedInfSupConst ν₀ ε p u_k
      (Submodule.span ℝ (Set.range φ)) (Submodule.span ℝ (Set.range ψ))
    let hMnu := posDef_weightedPressureMassMatrix hν hε hp hu_k hψ
    let S := stokesSchurMatrix ν₀ ε p γ u_k φ ψ
    let hS := isSymm_stokesSchurMatrix ν₀ ε p γ u_k φ ψ
    let hi := (d : ℝ) / (1 + γ * (p - 2))
    (∀ lam : ℝ, IsPrecondSchurEigenvalue (weightedPressureMassMatrix ν₀ ε p u_k ψ) S lam →
        c_nu ^ 2 ≤ lam ∧ lam ≤ hi) ∧
      c_nu ^ 2 ≤ precondSchurMinEig hMnu hS ∧
      precondSchurMaxEig hMnu hS ≤ hi ∧
      0 < precondSchurMinEig hMnu hS ∧
      precondSchurMaxEig hMnu hS / precondSchurMinEig hMnu hS ≤
        (d : ℝ) / (c_nu ^ 2 * (1 + γ * (p - 2))) := by
  intro c_nu hMnu S hS hi
  have hc_pos : 0 < c_nu := discreteWeightedInfSupConst_pos hb hν hε hp hu_k hφ hψ hB
  have hlo_pos : 0 < c_nu ^ 2 := sq_pos_of_ne_zero hc_pos.ne'
  have hquad := prop1_Mnu_schur_quadForm_bounds hb hν hε hp hγ hγp hu_k hφ hψ hB
  have henc := precondSchur_eigenvalue_bounds_of_quadForm hMnu hS hlo_pos
    (fun q ↦ (hquad q).1) (fun q ↦ (hquad q).2)
  have hratio : hi / c_nu ^ 2 = (d : ℝ) / (c_nu ^ 2 * (1 + γ * (p - 2))) := by
    dsimp only [hi]
    field_simp [hγp.ne', hc_pos.ne']
  exact ⟨henc.1, henc.2.1, henc.2.2.1, henc.2.2.2.1, hratio ▸ henc.2.2.2.2⟩

/-- **Figure 3 caption specialization (`\label{fig:Mgraphs}`, lines 631--635)**: specializing
`prop1_M_eigenvalue_bounds` to Newton linearization (`γ = 1`) and Glen's flow exponent
`p = 4 / 3` yields
`(c₀² / ν₀) ε^{2 - 4/3} ≤ lam ≤ (3 / ν₀) (ε² + ‖Du_k‖_{L^∞}²)^{(2 - 4/3) / 2}`. -/
theorem prop1_M_newton_glen_eigenvalue_bounds [DecidableEq κ] [Nonempty ι] [Nonempty κ]
    (hb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {ν₀ ε : ℝ} (hν : 0 < ν₀) (hε : 0 < ε)
    {u_k : SobolevH1Vec Ω} (hu_k : HasBoundedStrain u_k)
    {φ : ι → SobolevH10Vec Ω} (hφ : LinearIndependent ℝ φ)
    {ψ : κ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    (hψ : LinearIndependent ℝ ψ)
    (hB : (stokesDivMatrix φ ψ).HasFullRowRank) :
    let c₀ := discreteLbbConst (Submodule.span ℝ (Set.range φ)) (Submodule.span ℝ (Set.range ψ))
    let hM := posDef_pressureMassMatrix hψ
    let S := stokesSchurMatrix ν₀ ε (4 / 3) 1 u_k φ ψ
    let hS := isSymm_stokesSchurMatrix ν₀ ε (4 / 3) 1 u_k φ ψ
    let lo := (c₀ ^ 2 / ν₀) * ε ^ (2 - (4 / 3 : ℝ))
    let hi := (3 / ν₀) * (ε ^ 2 + strainLInftyNorm u_k ^ 2) ^ ((2 - (4 / 3 : ℝ)) / 2)
    (∀ lam : ℝ, IsPrecondSchurEigenvalue (pressureMassMatrix ψ) S lam → lo ≤ lam ∧ lam ≤ hi) ∧
      lo ≤ precondSchurMinEig hM hS ∧
      precondSchurMaxEig hM hS ≤ hi ∧
      0 < precondSchurMinEig hM hS ∧
      precondSchurMaxEig hM hS / precondSchurMinEig hM hS ≤
        3 * (ε ^ 2 + strainLInftyNorm u_k ^ 2) ^ ((2 - (4 / 3 : ℝ)) / 2) /
          (c₀ ^ 2 * ε ^ (2 - (4 / 3 : ℝ))) := by
  have hp1 := prop1_M_eigenvalue_bounds hb hν hε (by norm_num : (4 / 3 : ℝ) ≤ 2)
    zero_le_one (by norm_num : (0 : ℝ) < 1 + (1 : ℝ) * ((4 / 3 : ℝ) - 2)) hu_k hφ hψ hB
  have hden : 1 + (1 : ℝ) * ((4 / 3 : ℝ) - 2) = 1 / 3 := by norm_num
  have hhi :
      (ε ^ 2 + strainLInftyNorm u_k ^ 2) ^ ((2 - (4 / 3 : ℝ)) / 2) /
          (ν₀ * (1 + (1 : ℝ) * ((4 / 3 : ℝ) - 2))) =
        (3 / ν₀) * (ε ^ 2 + strainLInftyNorm u_k ^ 2) ^ ((2 - (4 / 3 : ℝ)) / 2) := by
    rw [hden]
    ring
  have hcond :
      (ε ^ 2 + strainLInftyNorm u_k ^ 2) ^ ((2 - (4 / 3 : ℝ)) / 2) /
          (discreteLbbConst (Submodule.span ℝ (Set.range φ))
              (Submodule.span ℝ (Set.range ψ)) ^ 2 *
            (1 + (1 : ℝ) * ((4 / 3 : ℝ) - 2)) * ε ^ (2 - (4 / 3 : ℝ))) =
        3 * (ε ^ 2 + strainLInftyNorm u_k ^ 2) ^ ((2 - (4 / 3 : ℝ)) / 2) /
          (discreteLbbConst (Submodule.span ℝ (Set.range φ))
              (Submodule.span ℝ (Set.range ψ)) ^ 2 * ε ^ (2 - (4 / 3 : ℝ))) := by
    rw [hden]
    ring
  simpa only [hhi, hcond] using hp1

end MainEigenvalueBounds

/-! ### Section 4: Figure 4 Specialization and Remark 3 Parameter Analysis -/

section FigureFour

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]

/-- **Figure 4 caption specialization (`\label{fig:Mnugraphs}`, line 686)**: specializing
`prop1_Mnu_eigenvalue_bounds` to `d = 2`, Newton linearization (`γ = 1`), and Glen's flow
exponent `p = 4 / 3` gives `c_ν² ≤ lam ≤ 6` and condition ratio `≤ 6 / c_ν²`. -/
theorem prop1_Mnu_newton_glen_2d_eigenvalue_bounds
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))} [DecidableEq κ] [Nonempty ι] [Nonempty κ]
    (hb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 2))))
    {ν₀ ε : ℝ} (hν : 0 < ν₀) (hε : 0 < ε)
    {u_k : SobolevH1Vec Ω} (hu_k : HasBoundedStrain u_k)
    {φ : ι → SobolevH10Vec Ω} (hφ : LinearIndependent ℝ φ)
    {ψ : κ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2))))}
    (hψ : LinearIndependent ℝ ψ)
    (hB : (stokesDivMatrix φ ψ).HasFullRowRank) :
    let c_nu := discreteWeightedInfSupConst ν₀ ε (4 / 3) u_k
      (Submodule.span ℝ (Set.range φ)) (Submodule.span ℝ (Set.range ψ))
    let hMnu := posDef_weightedPressureMassMatrix hν hε (by norm_num : (4 / 3 : ℝ) ≤ 2) hu_k hψ
    let S := stokesSchurMatrix ν₀ ε (4 / 3) 1 u_k φ ψ
    let hS := isSymm_stokesSchurMatrix ν₀ ε (4 / 3) 1 u_k φ ψ
    (∀ lam : ℝ, IsPrecondSchurEigenvalue (weightedPressureMassMatrix ν₀ ε (4 / 3) u_k ψ) S lam →
        c_nu ^ 2 ≤ lam ∧ lam ≤ 6) ∧
      c_nu ^ 2 ≤ precondSchurMinEig hMnu hS ∧
      precondSchurMaxEig hMnu hS ≤ 6 ∧
      0 < precondSchurMinEig hMnu hS ∧
      precondSchurMaxEig hMnu hS / precondSchurMinEig hMnu hS ≤ 6 / c_nu ^ 2 := by
  have hp2 := prop1_Mnu_eigenvalue_bounds hb hν hε (by norm_num : (4 / 3 : ℝ) ≤ 2)
    zero_le_one (by norm_num : (0 : ℝ) < 1 + (1 : ℝ) * ((4 / 3 : ℝ) - 2)) hu_k hφ hψ hB
  have hden : 1 + (1 : ℝ) * ((4 / 3 : ℝ) - 2) = 1 / 3 := by norm_num
  have hhi : ((2 : ℕ) : ℝ) / (1 + (1 : ℝ) * ((4 / 3 : ℝ) - 2)) = 6 := by norm_num
  have hcond :
      ((2 : ℕ) : ℝ) / (discreteWeightedInfSupConst ν₀ ε (4 / 3) u_k
          (Submodule.span ℝ (Set.range φ)) (Submodule.span ℝ (Set.range ψ)) ^ 2 *
          (1 + (1 : ℝ) * ((4 / 3 : ℝ) - 2))) =
        6 / discreteWeightedInfSupConst ν₀ ε (4 / 3) u_k
          (Submodule.span ℝ (Set.range φ)) (Submodule.span ℝ (Set.range ψ)) ^ 2 := by
    rw [hden]
    ring
  simpa only [hhi, hcond] using hp2

end FigureFour

section RemarkThree

variable {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}

/-- **Remark 3 (`M⁻¹ S` lower-bound monotonicity in `ε`, line 483)**: in the shear-thinning
regime `p < 2`, the Proposition 1(i) lower eigenvalue bound `(c₀² / ν₀) ε^{2 - p}` is strictly
increasing in `ε > 0` (hence decreases strictly toward `0` as `ε` shrinks). -/
theorem prop1_M_lowerBound_strictMonoOn {ι κ : Type*} [Fintype ι] [Finite κ] [Nonempty κ]
    (hb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {ν₀ p : ℝ} (hν : 0 < ν₀) (hp : p < 2)
    {φ : ι → SobolevH10Vec Ω} (hφ : LinearIndependent ℝ φ)
    {ψ : κ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    (hψ : LinearIndependent ℝ ψ)
    (hB : (stokesDivMatrix φ ψ).HasFullRowRank) :
    let c₀ := discreteLbbConst (Submodule.span ℝ (Set.range φ)) (Submodule.span ℝ (Set.range ψ))
    StrictMonoOn (fun ε : ℝ ↦ (c₀ ^ 2 / ν₀) * ε ^ (2 - p)) (Set.Ioi 0) := by
  intro c₀
  have hc₀_pos : 0 < c₀ := discreteLbbConst_pos hb hφ hψ hB
  have hcoeff : 0 < c₀ ^ 2 / ν₀ := div_pos (sq_pos_of_ne_zero hc₀_pos.ne') hν
  have hrpow : StrictMonoOn (fun ε : ℝ ↦ ε ^ (2 - p)) (Set.Ioi 0) :=
    (Real.strictMonoOn_rpow_Ici_of_exponent_pos (sub_pos.mpr hp)).mono Set.Ioi_subset_Ici_self
  intro ε₁ hε₁ ε₂ hε₂ hlt
  exact mul_lt_mul_of_pos_left (hrpow hε₁ hε₂ hlt) hcoeff

/-- **Remark 3 (`M⁻¹ S` lower-bound collapse as `ε → 0⁺`, line 483)**: for `p < 2`, the
Proposition 1(i) lower eigenvalue bound `(c₀² / ν₀) ε^{2 - p}` tends to `0` as `ε → 0⁺`. -/
theorem prop1_M_lowerBound_tendsto_zero {ν₀ p : ℝ} (hp : p < 2)
    (V_h : Submodule ℝ (SobolevH10Vec Ω))
    (Q_h : Submodule ℝ (Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))) :
    Filter.Tendsto (fun ε : ℝ ↦ (discreteLbbConst V_h Q_h ^ 2 / ν₀) * ε ^ (2 - p))
      (𝓝[>] 0) (𝓝 0) := by
  have hrpow : Filter.Tendsto (fun ε : ℝ ↦ ε ^ (2 - p)) (𝓝[>] 0) (𝓝 0) := by
    have hcont : Filter.Tendsto (fun ε : ℝ ↦ ε ^ (2 - p)) (𝓝 0) (𝓝 ((0 : ℝ) ^ (2 - p))) :=
      (Real.continuous_rpow_const (sub_pos.mpr hp).le).continuousAt.tendsto
    rw [Real.zero_rpow (sub_pos.mpr hp).ne'] at hcont
    exact hcont.mono_left nhdsWithin_le_nhds
  simpa only [mul_zero] using hrpow.const_mul (discreteLbbConst V_h Q_h ^ 2 / ν₀)

private lemma prop1_M_condBound_eq {c₀ γ p s ε : ℝ} (hε : 0 < ε) :
    (ε ^ 2 + s ^ 2) ^ ((2 - p) / 2) / (c₀ ^ 2 * (1 + γ * (p - 2)) * ε ^ (2 - p)) =
      (1 + s ^ 2 / ε ^ 2) ^ ((2 - p) / 2) / (c₀ ^ 2 * (1 + γ * (p - 2))) := by
  have hε2 : 0 < ε ^ 2 := sq_pos_of_pos hε
  have hrpow_eps : ε ^ (2 - p) = (ε ^ 2) ^ ((2 - p) / 2) := by
    rw [← Real.rpow_natCast ε 2, ← Real.rpow_mul hε.le]
    congr 1
    norm_num
    ring
  have hnum_nn : 0 ≤ ε ^ 2 + s ^ 2 := by positivity
  rw [hrpow_eps, div_mul_eq_div_div_swap, ← Real.div_rpow hnum_nn hε2.le, add_div,
    div_self hε2.ne']

/-- **Remark 3 (`M⁻¹ S` condition-number monotonicity in `ε`, line 483)**: for `p < 2`,
`0 < 1 + γ(p - 2)`, and `0 < ‖Du_k‖_{L^∞}`, the Proposition 1(i) condition-number upper bound
`(ε² + ‖Du_k‖_{L^∞}²)^{(2 - p) / 2} / (c₀² (1 + γ(p - 2)) ε^{2 - p})` is strictly decreasing in
`ε > 0` (so it strictly increases as `ε` becomes smaller). -/
theorem prop1_M_condBound_strictAntiOn {ι κ : Type*} [Fintype ι] [Finite κ] [Nonempty κ]
    (hb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {p γ : ℝ} (hp : p < 2) (hγp : 0 < 1 + γ * (p - 2))
    {u_k : SobolevH1Vec Ω} (huk_pos : 0 < strainLInftyNorm u_k)
    {φ : ι → SobolevH10Vec Ω} (hφ : LinearIndependent ℝ φ)
    {ψ : κ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    (hψ : LinearIndependent ℝ ψ)
    (hB : (stokesDivMatrix φ ψ).HasFullRowRank) :
    let c₀ := discreteLbbConst (Submodule.span ℝ (Set.range φ)) (Submodule.span ℝ (Set.range ψ))
    StrictAntiOn
      (fun ε : ℝ ↦ (ε ^ 2 + strainLInftyNorm u_k ^ 2) ^ ((2 - p) / 2) /
        (c₀ ^ 2 * (1 + γ * (p - 2)) * ε ^ (2 - p)))
      (Set.Ioi 0) := by
  intro c₀ ε₁ hε₁ ε₂ hε₂ hlt
  dsimp only
  have hε₁_pos : 0 < ε₁ := hε₁
  have hε₂_pos : 0 < ε₂ := hε₂
  have hc₀_pos : 0 < c₀ := discreteLbbConst_pos hb hφ hψ hB
  have hden_pos : 0 < c₀ ^ 2 * (1 + γ * (p - 2)) :=
    mul_pos (sq_pos_of_ne_zero hc₀_pos.ne') hγp
  rw [prop1_M_condBound_eq hε₁_pos, prop1_M_condBound_eq hε₂_pos]
  have hsq_lt : ε₁ ^ 2 < ε₂ ^ 2 := pow_lt_pow_left₀ hlt hε₁_pos.le two_ne_zero
  have hdiv_lt : strainLInftyNorm u_k ^ 2 / ε₂ ^ 2 < strainLInftyNorm u_k ^ 2 / ε₁ ^ 2 :=
    div_lt_div_of_pos_left (sq_pos_of_ne_zero huk_pos.ne') (sq_pos_of_pos hε₁_pos) hsq_lt
  have hbase_nn : 0 ≤ 1 + strainLInftyNorm u_k ^ 2 / ε₂ ^ 2 := by positivity
  have hexp_pos : 0 < (2 - p) / 2 := div_pos (sub_pos.mpr hp) zero_lt_two
  have hrpow_lt :
      (1 + strainLInftyNorm u_k ^ 2 / ε₂ ^ 2) ^ ((2 - p) / 2) <
        (1 + strainLInftyNorm u_k ^ 2 / ε₁ ^ 2) ^ ((2 - p) / 2) :=
    Real.rpow_lt_rpow hbase_nn (by linarith) hexp_pos
  exact div_lt_div_of_pos_right hrpow_lt hden_pos

/-- **Remark 3 (`M⁻¹ S` condition-number divergence as `ε → 0⁺`, line 483)**: for `p < 2`,
`0 < 1 + γ(p - 2)`, and `0 < ‖Du_k‖_{L^∞}`, the Proposition 1(i) condition-number upper bound
tends to `+∞` (`Filter.atTop`) as `ε → 0⁺`. -/
theorem prop1_M_condBound_tendsto_atTop {ι κ : Type*} [Fintype ι] [Finite κ] [Nonempty κ]
    (hb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {p γ : ℝ} (hp : p < 2) (hγp : 0 < 1 + γ * (p - 2))
    {u_k : SobolevH1Vec Ω} (huk_pos : 0 < strainLInftyNorm u_k)
    {φ : ι → SobolevH10Vec Ω} (hφ : LinearIndependent ℝ φ)
    {ψ : κ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    (hψ : LinearIndependent ℝ ψ)
    (hB : (stokesDivMatrix φ ψ).HasFullRowRank) :
    let c₀ := discreteLbbConst (Submodule.span ℝ (Set.range φ)) (Submodule.span ℝ (Set.range ψ))
    Filter.Tendsto
      (fun ε : ℝ ↦ (ε ^ 2 + strainLInftyNorm u_k ^ 2) ^ ((2 - p) / 2) /
        (c₀ ^ 2 * (1 + γ * (p - 2)) * ε ^ (2 - p)))
      (𝓝[>] 0) Filter.atTop := by
  intro c₀
  have hc₀_pos : 0 < c₀ := discreteLbbConst_pos hb hφ hψ hB
  have hden_pos : 0 < c₀ ^ 2 * (1 + γ * (p - 2)) :=
    mul_pos (sq_pos_of_ne_zero hc₀_pos.ne') hγp
  let s := strainLInftyNorm u_k
  let C : ℝ := (s ^ 2) ^ ((2 - p) / 2) / (c₀ ^ 2 * (1 + γ * (p - 2)))
  have hC_pos : 0 < C :=
    div_pos (Real.rpow_pos_of_pos (sq_pos_of_ne_zero huk_pos.ne') _) hden_pos
  have hleft : Filter.Tendsto
      (fun ε : ℝ ↦ (ε ^ 2 + s ^ 2) ^ ((2 - p) / 2) / (c₀ ^ 2 * (1 + γ * (p - 2))))
      (𝓝[>] 0) (𝓝 C) := by
    have hcont : Continuous (fun ε : ℝ ↦
        (ε ^ 2 + s ^ 2) ^ ((2 - p) / 2) / (c₀ ^ 2 * (1 + γ * (p - 2)))) :=
      (((Real.continuous_rpow_const (div_nonneg (sub_pos.mpr hp).le zero_lt_two.le)).comp
        ((continuous_pow 2).add continuous_const))).div_const _
    simpa only [C, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add] using
      (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  have hrpow_gt : Filter.Tendsto (fun ε : ℝ ↦ ε ^ (2 - p)) (𝓝[>] 0) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, eventually_nhdsWithin_of_forall fun ε hε ↦ Real.rpow_pos_of_pos hε _⟩
    have hcont : Filter.Tendsto (fun ε : ℝ ↦ ε ^ (2 - p)) (𝓝 0) (𝓝 ((0 : ℝ) ^ (2 - p))) :=
      (Real.continuous_rpow_const (sub_pos.mpr hp).le).continuousAt.tendsto
    rw [Real.zero_rpow (sub_pos.mpr hp).ne'] at hcont
    exact hcont.mono_left nhdsWithin_le_nhds
  have hinv : Filter.Tendsto (fun ε : ℝ ↦ (ε ^ (2 - p))⁻¹) (𝓝[>] 0) Filter.atTop :=
    tendsto_inv_nhdsGT_zero.comp hrpow_gt
  have hprod := hleft.pos_mul_atTop hC_pos hinv
  refine hprod.congr fun ε ↦ ?_
  dsimp only [s]
  rw [← div_eq_mul_inv, div_div]

/-- **Remark 3 (`M_ν⁻¹ S` `ε`-independent upper bound, line 483)**: the Proposition 1(ii) upper
eigenvalue bound `d / (1 + γ(p - 2))` for `M_ν⁻¹ S` holds uniformly across every regularization
parameter `ε > 0`, independent of `ε` and `‖Du_k‖_{L^∞}`. -/
theorem prop1_Mnu_eigenvalue_bounds_indep_eps {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] [Nonempty ι] [Nonempty κ]
    (hb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {ν₀ p γ : ℝ} (hν : 0 < ν₀) (hp : p ≤ 2) (hγ : 0 ≤ γ) (hγp : 0 < 1 + γ * (p - 2))
    {u_k : SobolevH1Vec Ω} (hu_k : HasBoundedStrain u_k)
    {φ : ι → SobolevH10Vec Ω} (hφ : LinearIndependent ℝ φ)
    {ψ : κ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    (hψ : LinearIndependent ℝ ψ)
    (hB : (stokesDivMatrix φ ψ).HasFullRowRank) :
    ∀ ε : ℝ, ∀ hε : 0 < ε,
      let hMnu := posDef_weightedPressureMassMatrix hν hε hp hu_k hψ
      let S := stokesSchurMatrix ν₀ ε p γ u_k φ ψ
      let hS := isSymm_stokesSchurMatrix ν₀ ε p γ u_k φ ψ
      (∀ lam : ℝ, IsPrecondSchurEigenvalue (weightedPressureMassMatrix ν₀ ε p u_k ψ) S lam →
          lam ≤ (d : ℝ) / (1 + γ * (p - 2))) ∧
        precondSchurMaxEig hMnu hS ≤ (d : ℝ) / (1 + γ * (p - 2)) := by
  intro ε hε
  have hp2 := prop1_Mnu_eigenvalue_bounds hb hν hε hp hγ hγp hu_k hφ hψ hB
  exact ⟨fun lam hlam ↦ (hp2.1 lam hlam).2, hp2.2.2.1⟩

/-- **Remark 3 (`M⁻¹ S` Picard vs. Newton upper bound, line 483)**: in the shear-thinning regime
`1 < p < 2`, Proposition 1(i) holds for both Picard (`γ = 0`) and Newton (`γ = 1`), and the
Picard upper eigenvalue bound is strictly smaller than the Newton upper eigenvalue bound. -/
theorem prop1_M_picard_upperBound_lt_newton_upperBound {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] [Nonempty ι] [Nonempty κ]
    (hb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {ν₀ ε p : ℝ} (hν : 0 < ν₀) (hε : 0 < ε) (hp1 : 1 < p) (hp2 : p < 2)
    {u_k : SobolevH1Vec Ω} (hu_k : HasBoundedStrain u_k)
    {φ : ι → SobolevH10Vec Ω} (hφ : LinearIndependent ℝ φ)
    {ψ : κ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    (hψ : LinearIndependent ℝ ψ)
    (hB : (stokesDivMatrix φ ψ).HasFullRowRank) :
    let M := pressureMassMatrix ψ
    let hM := posDef_pressureMassMatrix hψ
    let S_pic := stokesSchurMatrix ν₀ ε p 0 u_k φ ψ
    let S_newt := stokesSchurMatrix ν₀ ε p 1 u_k φ ψ
    let hi_pic :=
      (ε ^ 2 + strainLInftyNorm u_k ^ 2) ^ ((2 - p) / 2) / (ν₀ * (1 + (0 : ℝ) * (p - 2)))
    let hi_newt :=
      (ε ^ 2 + strainLInftyNorm u_k ^ 2) ^ ((2 - p) / 2) / (ν₀ * (1 + (1 : ℝ) * (p - 2)))
    (∀ lam : ℝ, IsPrecondSchurEigenvalue M S_pic lam → lam ≤ hi_pic) ∧
      precondSchurMaxEig hM (isSymm_stokesSchurMatrix ν₀ ε p 0 u_k φ ψ) ≤ hi_pic ∧
      (∀ lam : ℝ, IsPrecondSchurEigenvalue M S_newt lam → lam ≤ hi_newt) ∧
      precondSchurMaxEig hM (isSymm_stokesSchurMatrix ν₀ ε p 1 u_k φ ψ) ≤ hi_newt ∧
      hi_pic < hi_newt := by
  have hpic := prop1_M_eigenvalue_bounds hb hν hε hp2.le le_rfl (by norm_num) hu_k hφ hψ hB
  have hnewt := prop1_M_eigenvalue_bounds hb hν hε hp2.le zero_le_one (by linarith) hu_k hφ hψ hB
  have hnum_pos : 0 < (ε ^ 2 + strainLInftyNorm u_k ^ 2) ^ ((2 - p) / 2) :=
    Real.rpow_pos_of_pos (by positivity) _
  have hden_pos : 0 < ν₀ * (1 + (1 : ℝ) * (p - 2)) := mul_pos hν (by linarith)
  have hden_lt : ν₀ * (1 + (1 : ℝ) * (p - 2)) < ν₀ * (1 + (0 : ℝ) * (p - 2)) :=
    mul_lt_mul_of_pos_left (by linarith) hν
  exact ⟨fun lam hlam ↦ (hpic.1 lam hlam).2, hpic.2.2.1,
    fun lam hlam ↦ (hnewt.1 lam hlam).2, hnewt.2.2.1,
    div_lt_div_of_pos_left hnum_pos hden_pos hden_lt⟩

private lemma dim_pos_of_hasFullRowRank_stokesDivMatrix {ι κ : Type*} [Fintype ι] [Nonempty κ]
    {φ : ι → SobolevH10Vec Ω}
    {ψ : κ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    (hB : (stokesDivMatrix φ ψ).HasFullRowRank) :
    0 < d := by
  classical
  by_contra hd
  have hd0 : d = 0 := Nat.eq_zero_of_not_pos hd
  subst hd0
  let k₀ : κ := Classical.arbitrary κ
  obtain ⟨v, hv⟩ := (Matrix.hasFullRowRank_iff_surjective_mulVec.mp hB) (Pi.single k₀ (1 : ℝ))
  have hk := congrFun hv k₀
  rw [Pi.single_eq_same, Matrix.mulVec, dotProduct] at hk
  have hzero : ∀ j : ι, stokesDivMatrix φ ψ k₀ j = 0 := fun j ↦ by
    rw [stokesDivMatrix_apply, sobolevDivH10L_apply, sobolevDivL_apply, Fin.sum_univ_zero,
      inner_zero_left, neg_zero]
  simp only [hzero, zero_mul, Finset.sum_const_zero] at hk
  exact zero_ne_one hk

/-- **Remark 3 (`M_ν⁻¹ S` Picard vs. Newton upper bound, line 483)**: in the shear-thinning regime
`1 < p < 2`, Proposition 1(ii) holds for both Picard (`γ = 0`) and Newton (`γ = 1`), and the
Picard upper eigenvalue bound `d` is strictly smaller than the Newton upper eigenvalue bound
`d / (1 + (p - 2))`. -/
theorem prop1_Mnu_picard_upperBound_lt_newton_upperBound {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] [Nonempty ι] [Nonempty κ]
    (hb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {ν₀ ε p : ℝ} (hν : 0 < ν₀) (hε : 0 < ε) (hp1 : 1 < p) (hp2 : p < 2)
    {u_k : SobolevH1Vec Ω} (hu_k : HasBoundedStrain u_k)
    {φ : ι → SobolevH10Vec Ω} (hφ : LinearIndependent ℝ φ)
    {ψ : κ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    (hψ : LinearIndependent ℝ ψ)
    (hB : (stokesDivMatrix φ ψ).HasFullRowRank) :
    let M_nu := weightedPressureMassMatrix ν₀ ε p u_k ψ
    let hMnu := posDef_weightedPressureMassMatrix hν hε hp2.le hu_k hψ
    let S_pic := stokesSchurMatrix ν₀ ε p 0 u_k φ ψ
    let S_newt := stokesSchurMatrix ν₀ ε p 1 u_k φ ψ
    let hi_pic := (d : ℝ) / (1 + (0 : ℝ) * (p - 2))
    let hi_newt := (d : ℝ) / (1 + (1 : ℝ) * (p - 2))
    (∀ lam : ℝ, IsPrecondSchurEigenvalue M_nu S_pic lam → lam ≤ hi_pic) ∧
      precondSchurMaxEig hMnu (isSymm_stokesSchurMatrix ν₀ ε p 0 u_k φ ψ) ≤ hi_pic ∧
      (∀ lam : ℝ, IsPrecondSchurEigenvalue M_nu S_newt lam → lam ≤ hi_newt) ∧
      precondSchurMaxEig hMnu (isSymm_stokesSchurMatrix ν₀ ε p 1 u_k φ ψ) ≤ hi_newt ∧
      hi_pic < hi_newt := by
  have hd_pos : 0 < (d : ℝ) := Nat.cast_pos.mpr (dim_pos_of_hasFullRowRank_stokesDivMatrix hB)
  have hpic := prop1_Mnu_eigenvalue_bounds hb hν hε hp2.le le_rfl (by norm_num) hu_k hφ hψ hB
  have hnewt := prop1_Mnu_eigenvalue_bounds hb hν hε hp2.le zero_le_one (by linarith) hu_k hφ hψ hB
  have hden_pos : 0 < 1 + (1 : ℝ) * (p - 2) := by linarith
  have hden_lt : 1 + (1 : ℝ) * (p - 2) < 1 + (0 : ℝ) * (p - 2) := by linarith
  exact ⟨fun lam hlam ↦ (hpic.1 lam hlam).2, hpic.2.2.1,
    fun lam hlam ↦ (hnewt.1 lam hlam).2, hnewt.2.2.1,
    div_lt_div_of_pos_left hd_pos hden_pos hden_lt⟩

end RemarkThree

end Papers.arxiv_2307_14688
