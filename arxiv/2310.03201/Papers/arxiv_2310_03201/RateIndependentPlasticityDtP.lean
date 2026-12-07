module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amit Acharya, "A Hidden Convexity in
   Continuum Mechanics, with application to classical, continuous-time, rate-(in)dependent
   plasticity", arXiv:2310.03201 (v3), https://arxiv.org/abs/2310.03201v3. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_03201.RateIndependentPlasticity
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Pointwise Dual-to-Primal Stationarity for Rate-Independent Quasi-Static Plasticity

This module establishes the exact 7-equation pointwise dual-to-primal (DtP) stationarity
characterization, closed-form quadratic variable formulas, and unique base-state recovery at the
zero dual jet $\mathcal{D} = 0$ from Section 5 of Amit Acharya, *A Hidden Convexity in Continuum
Mechanics, with application to classical, continuous-time, rate-(in)dependent plasticity*
(`arXiv:2310.03201v3`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2310_03201.IsRateIndependentDtPStationary`: exact 7-equation pointwise DtP
  stationarity system.
- `Papers.arxiv_2310_03201.rateIndependentLagrangian_stationary_iff`: equivalence between
  vanishing directional derivatives of $\mathcal{L}_H(\cdot, \mathcal{D}, x, t)$ along all 7 primal
  fields and `IsRateIndependentDtPStationary`.
- `Papers.arxiv_2310_03201.dtp_y_eq_iff`, `Papers.arxiv_2310_03201.dtp_s_eq_iff`,
  `Papers.arxiv_2310_03201.dtp_p_eq_iff`, `Papers.arxiv_2310_03201.dtp_r_eq_iff`: closed-form
  solutions for $(y, s, p, r)$.
- `Papers.arxiv_2310_03201.isRateIndependentDtPStationary_zero_jet_iff`: unique base-state
  recovery $U = \bar{U}(x, t)$ at $\mathcal{D} = 0$.

## Source correspondence

- `dual_cont_mech_plasticity.tex`, Sec. 5 (,
  lines 430–444).

## Source note

In `arXiv:2310.03201v3`, line 434 prints $-\Phi_{ij}$ instead of $-\Phi_{rs}$ in the
$\partial \mathcal{L}_H / \partial F_{rs}$ stationarity equation; `IsRateIndependentDtPStationary`
uses the exact derivative $-\Phi_{rs}$ (matching $-\Phi_{ij} F_{ij}$ in line 420).
-/

public section

noncomputable section

namespace Papers.arxiv_2310_03201

open Filter Function MeasureTheory Metric Set
open scoped ContDiff InnerProductSpace Matrix Matrix.Norms.Frobenius Topology

/-! ### 5. Pointwise 7-equation DtP stationarity and closed-form solvability -/

section DtPStationarity

/-- Exact 7-equation pointwise DtP stationarity predicate (`lines 433–440`). -/
def IsRateIndependentDtPStationary {M : ℕ} (law : RateIndependentConstitutiveLaw M)
    (W : RateIndependentWeights) (UBar : RateIndependentPrimalField M)
    (U : RateIndependentPrimalPoint M) (𝒟 : RateIndependentDualJet M)
    (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) : Prop :=
  (∀ i : Fin 3, -𝒟.divPhi i + W.ay * (U.y i - UBar.y x t i) = 0) ∧
    (∀ r s : Fin 3,
      -(∑ i : Fin 3, ∑ j : Fin 3, 𝒟.gradGamma i j *
          fderiv ℝ (fun F' ↦ law.stressN F' U.P i j) U.F (Matrix.single r s 1)) -
        𝒟.Phi r s +
        (∑ α : Fin M, (𝒟.rho α + U.r α * 𝒟.mu α) *
          fderiv ℝ (fun F' ↦ law.yieldFunc α F' U.P U.g) U.F (Matrix.single r s 1)) +
        shiftedPowerScale W.aF W.bF W.p (UBar.F x t) U.F * (U.F r s - UBar.F x t r s) = 0) ∧
    (∀ r s : Fin 3,
      -(∑ k : Fin 3, ∑ l : Fin 3, 𝒟.gradGamma k l *
          fderiv ℝ (fun P' ↦ law.stressN U.F P' k l) U.P (Matrix.single r s 1)) -
        𝒟.dtPi r s -
        (∑ i : Fin 3, 𝒟.Pi i s * ∑ α : Fin M,
          U.r α * law.slipDir α i * law.slipNormal α r) +
        (∑ α : Fin M, (𝒟.rho α + U.r α * 𝒟.mu α) *
          fderiv ℝ (fun P' ↦ law.yieldFunc α U.F P' U.g) U.P (Matrix.single r s 1)) +
        shiftedPowerScale W.aP W.bP W.p (UBar.P x t) U.P * (U.P r s - UBar.P x t r s) = 0) ∧
    (∀ μ : Fin M,
      (∑ α : Fin M, (𝒟.rho α + U.r α * 𝒟.mu α) *
          fderiv ℝ (fun g' ↦ law.yieldFunc α U.F U.P g') U.g (EuclideanSpace.single μ 1)) -
        𝒟.dtCapGamma μ -
        (∑ α : Fin M, ∑ β : Fin M, 𝒟.CapGamma α *
          fderiv ℝ (fun g' ↦ law.hardening α β g') U.g (EuclideanSpace.single μ 1) * U.r β) +
        shiftedPowerScale W.ag W.bg W.p (UBar.g x t) U.g * (U.g μ - UBar.g x t μ) = 0) ∧
    (∀ α : Fin M,
      -(∑ i : Fin 3, ∑ j : Fin 3, 𝒟.Pi i j * law.slipDir α i *
          ∑ k : Fin 3, law.slipNormal α k * U.P k j) +
        law.yieldFunc α U.F U.P U.g * 𝒟.mu α + 𝒟.nu α -
        (∑ κ : Fin M, 𝒟.CapGamma κ * law.hardening κ α U.g) +
        W.ar * (U.r α - UBar.r x t α) = 0) ∧
    (∀ α : Fin M, 2 * U.s α * 𝒟.rho α + W.as_ * (U.s α - UBar.s x t α) = 0) ∧
    (∀ α : Fin M, -2 * U.p α * 𝒟.nu α + W.ap * (U.p α - UBar.p x t α) = 0)

theorem isRateIndependentDtPStationary_def {M : ℕ} (law : RateIndependentConstitutiveLaw M)
    (W : RateIndependentWeights) (UBar : RateIndependentPrimalField M) :
    IsRateIndependentDtPStationary law W UBar = fun U 𝒟 x t ↦
      (∀ i : Fin 3, -𝒟.divPhi i + W.ay * (U.y i - UBar.y x t i) = 0) ∧
        (∀ r s : Fin 3,
          -(∑ i : Fin 3, ∑ j : Fin 3, 𝒟.gradGamma i j *
              fderiv ℝ (fun F' ↦ law.stressN F' U.P i j) U.F (Matrix.single r s 1)) -
            𝒟.Phi r s +
            (∑ α : Fin M, (𝒟.rho α + U.r α * 𝒟.mu α) *
              fderiv ℝ (fun F' ↦ law.yieldFunc α F' U.P U.g) U.F (Matrix.single r s 1)) +
            shiftedPowerScale W.aF W.bF W.p (UBar.F x t) U.F *
              (U.F r s - UBar.F x t r s) = 0) ∧
        (∀ r s : Fin 3,
          -(∑ k : Fin 3, ∑ l : Fin 3, 𝒟.gradGamma k l *
              fderiv ℝ (fun P' ↦ law.stressN U.F P' k l) U.P (Matrix.single r s 1)) -
            𝒟.dtPi r s -
            (∑ i : Fin 3, 𝒟.Pi i s * ∑ α : Fin M,
              U.r α * law.slipDir α i * law.slipNormal α r) +
            (∑ α : Fin M, (𝒟.rho α + U.r α * 𝒟.mu α) *
              fderiv ℝ (fun P' ↦ law.yieldFunc α U.F P' U.g) U.P (Matrix.single r s 1)) +
            shiftedPowerScale W.aP W.bP W.p (UBar.P x t) U.P *
              (U.P r s - UBar.P x t r s) = 0) ∧
        (∀ μ : Fin M,
          (∑ α : Fin M, (𝒟.rho α + U.r α * 𝒟.mu α) *
              fderiv ℝ (fun g' ↦ law.yieldFunc α U.F U.P g') U.g (EuclideanSpace.single μ 1)) -
            𝒟.dtCapGamma μ -
            (∑ α : Fin M, ∑ β : Fin M, 𝒟.CapGamma α *
              fderiv ℝ (fun g' ↦ law.hardening α β g') U.g (EuclideanSpace.single μ 1) * U.r β) +
            shiftedPowerScale W.ag W.bg W.p (UBar.g x t) U.g * (U.g μ - UBar.g x t μ) = 0) ∧
        (∀ α : Fin M,
          -(∑ i : Fin 3, ∑ j : Fin 3, 𝒟.Pi i j * law.slipDir α i *
              ∑ k : Fin 3, law.slipNormal α k * U.P k j) +
            law.yieldFunc α U.F U.P U.g * 𝒟.mu α + 𝒟.nu α -
            (∑ κ : Fin M, 𝒟.CapGamma κ * law.hardening κ α U.g) +
            W.ar * (U.r α - UBar.r x t α) = 0) ∧
        (∀ α : Fin M, 2 * U.s α * 𝒟.rho α + W.as_ * (U.s α - UBar.s x t α) = 0) ∧
        (∀ α : Fin M, -2 * U.p α * 𝒟.nu α + W.ap * (U.p α - UBar.p x t α) = 0) := by rfl

@[grind =] theorem isRateIndependentDtPStationary_iff {M : ℕ}
    (law : RateIndependentConstitutiveLaw M) (W : RateIndependentWeights)
    (UBar : RateIndependentPrimalField M) (U : RateIndependentPrimalPoint M)
    (𝒟 : RateIndependentDualJet M) (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    IsRateIndependentDtPStationary law W UBar U 𝒟 x t ↔
      (∀ i : Fin 3, -𝒟.divPhi i + W.ay * (U.y i - UBar.y x t i) = 0) ∧
        (∀ r s : Fin 3,
          -(∑ i : Fin 3, ∑ j : Fin 3, 𝒟.gradGamma i j *
              fderiv ℝ (fun F' ↦ law.stressN F' U.P i j) U.F (Matrix.single r s 1)) -
            𝒟.Phi r s +
            (∑ α : Fin M, (𝒟.rho α + U.r α * 𝒟.mu α) *
              fderiv ℝ (fun F' ↦ law.yieldFunc α F' U.P U.g) U.F (Matrix.single r s 1)) +
            shiftedPowerScale W.aF W.bF W.p (UBar.F x t) U.F *
              (U.F r s - UBar.F x t r s) = 0) ∧
        (∀ r s : Fin 3,
          -(∑ k : Fin 3, ∑ l : Fin 3, 𝒟.gradGamma k l *
              fderiv ℝ (fun P' ↦ law.stressN U.F P' k l) U.P (Matrix.single r s 1)) -
            𝒟.dtPi r s -
            (∑ i : Fin 3, 𝒟.Pi i s * ∑ α : Fin M,
              U.r α * law.slipDir α i * law.slipNormal α r) +
            (∑ α : Fin M, (𝒟.rho α + U.r α * 𝒟.mu α) *
              fderiv ℝ (fun P' ↦ law.yieldFunc α U.F P' U.g) U.P (Matrix.single r s 1)) +
            shiftedPowerScale W.aP W.bP W.p (UBar.P x t) U.P *
              (U.P r s - UBar.P x t r s) = 0) ∧
        (∀ μ : Fin M,
          (∑ α : Fin M, (𝒟.rho α + U.r α * 𝒟.mu α) *
              fderiv ℝ (fun g' ↦ law.yieldFunc α U.F U.P g') U.g (EuclideanSpace.single μ 1)) -
            𝒟.dtCapGamma μ -
            (∑ α : Fin M, ∑ β : Fin M, 𝒟.CapGamma α *
              fderiv ℝ (fun g' ↦ law.hardening α β g') U.g (EuclideanSpace.single μ 1) * U.r β) +
            shiftedPowerScale W.ag W.bg W.p (UBar.g x t) U.g * (U.g μ - UBar.g x t μ) = 0) ∧
        (∀ α : Fin M,
          -(∑ i : Fin 3, ∑ j : Fin 3, 𝒟.Pi i j * law.slipDir α i *
              ∑ k : Fin 3, law.slipNormal α k * U.P k j) +
            law.yieldFunc α U.F U.P U.g * 𝒟.mu α + 𝒟.nu α -
            (∑ κ : Fin M, 𝒟.CapGamma κ * law.hardening κ α U.g) +
            W.ar * (U.r α - UBar.r x t α) = 0) ∧
        (∀ α : Fin M, 2 * U.s α * 𝒟.rho α + W.as_ * (U.s α - UBar.s x t α) = 0) ∧
        (∀ α : Fin M, -2 * U.p α * 𝒟.nu α + W.ap * (U.p α - UBar.p x t α) = 0) := by rfl

private lemma hasDerivAt_comp_line {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {f' : E →L[ℝ] ℝ} {u Δ : E} (hf : HasFDerivAt f f' u) :
    HasDerivAt (fun ε : ℝ ↦ f (u + ε • Δ)) (f' Δ) 0 := by
  have h1 : HasDerivAt (fun ε : ℝ ↦ u + ε • Δ) Δ 0 := by
    simpa only [id_eq, one_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const Δ).const_add u
  have hf0 : HasFDerivAt f f' ((fun ε : ℝ ↦ u + ε • Δ) 0) := by
    simpa only [zero_smul, add_zero] using hf
  exact hf0.comp_hasDerivAt 0 h1

private lemma hasDerivAt_quad_euclid {m : ℕ} (a : ℝ) (uBar u Δ : EuclideanSpace ℝ (Fin m)) :
    HasDerivAt (fun ε : ℝ ↦ (1 / 2 : ℝ) * a * ‖(u + ε • Δ) - uBar‖ ^ 2)
      (∑ i : Fin m, a * (u i - uBar i) * Δ i) 0 := by
  have hfn : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin m) ↦ (1 / 2 : ℝ) * a * ‖z - uBar‖ ^ 2)
      (((1 / 2 : ℝ) * a) • (2 • innerSL ℝ (u - uBar))) u := by
    simpa using ((hasFDerivAt_id u).sub_const uBar).norm_sq.const_mul ((1 / 2 : ℝ) * a)
  refine (hasDerivAt_comp_line hfn).congr_deriv ?_
  simp only [smul_apply, nsmul_eq_mul, Nat.cast_ofNat, smul_eq_mul, innerSL_apply_apply]
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [star_trivial]; ring

private lemma fderiv_matrix_expand (f : Matrix (Fin 3) (Fin 3) ℝ → ℝ)
    (A Δ : Matrix (Fin 3) (Fin 3) ℝ) :
    fderiv ℝ f A Δ = ∑ r : Fin 3, ∑ s : Fin 3, fderiv ℝ f A (Matrix.single r s 1) * Δ r s := by
  have hΔ : Δ = ∑ i : Fin 3, ∑ j : Fin 3, Δ i j • Matrix.single i j (1 : ℝ) := by
    ext r s; simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.single_apply,
      mul_ite, mul_one, mul_zero]
    rw [Finset.sum_eq_single r (fun a _ ha ↦ Finset.sum_eq_zero fun _ _ ↦ by
      split_ifs with h0
      · exact absurd h0.1 ha
      · rfl) (fun hr ↦ absurd (Finset.mem_univ r) hr)]
    rw [Finset.sum_eq_single s (fun b _ hb ↦ by
      split_ifs with h0
      · exact absurd h0.2 hb
      · rfl) (fun hs ↦ absurd (Finset.mem_univ s) hs)]
    simp
  conv_lhs => rw [hΔ]
  simp only [map_sum, map_smul, smul_eq_mul]
  exact Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ mul_comm _ _

private lemma fderiv_euclid_expand {m : ℕ} (f : EuclideanSpace ℝ (Fin m) → ℝ)
    (u Δ : EuclideanSpace ℝ (Fin m)) :
    fderiv ℝ f u Δ = ∑ α : Fin m, fderiv ℝ f u (EuclideanSpace.single α 1) * Δ α := by
  have hΔ : Δ = ∑ α : Fin m, Δ α • EuclideanSpace.single α (1 : ℝ) := by
    ext β; rw [WithLp.ofLp_sum, Finset.sum_apply]
    have hs : ∀ α : Fin m, (Δ α • EuclideanSpace.single α (1 : ℝ)).ofLp β =
        if α = β then Δ β else 0 := fun α ↦ by
      rw [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
      have h1 : (EuclideanSpace.single α (1 : ℝ)).ofLp β = if α = β then (1 : ℝ) else 0 := by
        change Pi.single (M := fun _ : Fin m ↦ ℝ) α (1 : ℝ) β = _
        rw [Pi.single_apply]; simp [eq_comm]
      rw [h1]; split_ifs with h <;> simp [h]
    simp_rw [hs]; simp
  conv_lhs => rw [hΔ]
  simp only [map_sum, map_smul, smul_eq_mul]
  exact Finset.sum_congr rfl fun α _ ↦ mul_comm _ _

private lemma sum_swap_3 {ι₁ ι₂ ι₃ : Type*} [Fintype ι₁] [Fintype ι₂] [Fintype ι₃]
    (f : ι₁ → ι₂ → ι₃ → ℝ) :
    (∑ a : ι₁, ∑ b : ι₂, ∑ c : ι₃, f a b c) = ∑ b : ι₂, ∑ c : ι₃, ∑ a : ι₁, f a b c := by
  rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm

private lemma hasDerivAt_riLagrangian_y {M : ℕ} (law : RateIndependentConstitutiveLaw M)
    (W : RateIndependentWeights) (UBar : RateIndependentPrimalField M)
    (U : RateIndependentPrimalPoint M) (𝒟 : RateIndependentDualJet M)
    (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) (Δy : EuclideanSpace ℝ (Fin 3)) :
    HasDerivAt (fun ε : ℝ ↦ rateIndependentLagrangian law W UBar
        ⟨U.y + ε • Δy, U.F, U.P, U.g, U.r, U.s, U.p⟩ 𝒟 x t)
      (∑ i : Fin 3, (-𝒟.divPhi i + W.ay * (U.y i - UBar.y x t i)) * Δy i) 0 := by
  have hphi : HasDerivAt (fun ε : ℝ ↦ ∑ i : Fin 3, (U.y i + ε * Δy i) * 𝒟.divPhi i)
      (∑ i : Fin 3, Δy i * 𝒟.divPhi i) 0 := HasDerivAt.fun_sum fun i _ ↦ by
    simpa using (((hasDerivAt_id (0 : ℝ)).mul_const (Δy i)).const_add (U.y i)).mul_const
      (𝒟.divPhi i)
  have hconst := hasDerivAt_const (0 : ℝ) (rateIndependentLagrangian law W UBar U 𝒟 x t -
    (-(∑ i : Fin 3, U.y i * 𝒟.divPhi i) + (1 / 2 : ℝ) * W.ay * ‖U.y - UBar.y x t‖ ^ 2))
  refine (hconst.add (hphi.neg.add (hasDerivAt_quad_euclid W.ay (UBar.y x t) U.y Δy)))
    |>.congr_of_eventuallyEq (Filter.Eventually.of_forall fun ε ↦ ?_) |>.congr_deriv ?_
  · simp only [rateIndependentLagrangian_apply, rateIndependentJetPairing_apply,
      rateIndependentPotential_apply, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply,
      Pi.neg_apply, Pi.smul_apply, smul_eq_mul, add_mul,
      Finset.sum_sub_distrib, Finset.sum_add_distrib]
    ring
  · rw [zero_add]; simp only [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring

private lemma hasDerivAt_riLagrangian_F {M : ℕ} (law : RateIndependentConstitutiveLaw M)
    (W : RateIndependentWeights) (UBar : RateIndependentPrimalField M)
    (U : RateIndependentPrimalPoint M) (𝒟 : RateIndependentDualJet M)
    (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) (hp : 2 < W.p)
    (hNF : ∀ i j, DifferentiableAt ℝ (fun F' ↦ law.stressN F' U.P i j) U.F)
    (hYF : ∀ α : Fin M, DifferentiableAt ℝ (fun F' ↦ law.yieldFunc α F' U.P U.g) U.F)
    (ΔF : Matrix (Fin 3) (Fin 3) ℝ) :
    HasDerivAt (fun ε : ℝ ↦ rateIndependentLagrangian law W UBar
        ⟨U.y, U.F + ε • ΔF, U.P, U.g, U.r, U.s, U.p⟩ 𝒟 x t)
      (∑ r : Fin 3, ∑ s : Fin 3,
        (-(∑ i : Fin 3, ∑ j : Fin 3, 𝒟.gradGamma i j *
            fderiv ℝ (fun F' ↦ law.stressN F' U.P i j) U.F (Matrix.single r s 1)) -
          𝒟.Phi r s +
          (∑ α : Fin M, (𝒟.rho α + U.r α * 𝒟.mu α) *
            fderiv ℝ (fun F' ↦ law.yieldFunc α F' U.P U.g) U.F (Matrix.single r s 1)) +
          shiftedPowerScale W.aF W.bF W.p (UBar.F x t) U.F * (U.F r s - UBar.F x t r s)) *
        ΔF r s) 0 := by
  have hpot := hasDerivAt_comp_line (Δ := ΔF)
    (hasFDerivAt_shiftedPowerPotential_matrix W.aF W.bF hp (UBar.F x t) U.F)
  have hN_comp : HasDerivAt (fun ε : ℝ ↦ ∑ i : Fin 3, ∑ j : Fin 3,
        law.stressN (U.F + ε • ΔF) U.P i j * 𝒟.gradGamma i j)
      (∑ i : Fin 3, ∑ j : Fin 3,
        fderiv ℝ (fun F' ↦ law.stressN F' U.P i j) U.F ΔF * 𝒟.gradGamma i j) 0 :=
    HasDerivAt.fun_sum fun i _ ↦ HasDerivAt.fun_sum fun j _ ↦
      (hasDerivAt_comp_line (hNF i j).hasFDerivAt).mul_const (𝒟.gradGamma i j)
  have hPhi_comp : HasDerivAt (fun ε : ℝ ↦ ∑ r : Fin 3, ∑ s : Fin 3,
        𝒟.Phi r s * (U.F + ε • ΔF) r s) (∑ r : Fin 3, ∑ s : Fin 3, 𝒟.Phi r s * ΔF r s) 0 :=
    HasDerivAt.fun_sum fun r _ ↦ HasDerivAt.fun_sum fun s _ ↦ by
      simpa using (((hasDerivAt_id (0 : ℝ)).mul_const (ΔF r s)).const_add (U.F r s)).const_mul
        (𝒟.Phi r s)
  have hY_comp : HasDerivAt (fun ε : ℝ ↦ ∑ α : Fin M,
        (𝒟.rho α * law.yieldFunc α (U.F + ε • ΔF) U.P U.g +
          U.r α * law.yieldFunc α (U.F + ε • ΔF) U.P U.g * 𝒟.mu α))
      (∑ α : Fin M, (𝒟.rho α * fderiv ℝ (fun F' ↦ law.yieldFunc α F' U.P U.g) U.F ΔF +
        U.r α * fderiv ℝ (fun F' ↦ law.yieldFunc α F' U.P U.g) U.F ΔF * 𝒟.mu α)) 0 :=
    HasDerivAt.fun_sum fun α _ ↦
      ((hasDerivAt_comp_line (hYF α).hasFDerivAt).const_mul (𝒟.rho α)).add
        (((hasDerivAt_comp_line (hYF α).hasFDerivAt).const_mul (U.r α)).mul_const (𝒟.mu α))
  have hconst := hasDerivAt_const (0 : ℝ) (rateIndependentLagrangian law W UBar U 𝒟 x t -
    (-(∑ i : Fin 3, ∑ j : Fin 3, law.stressN U.F U.P i j * 𝒟.gradGamma i j) -
      (∑ r : Fin 3, ∑ s : Fin 3, 𝒟.Phi r s * U.F r s) +
      (∑ α : Fin M, (𝒟.rho α * law.yieldFunc α U.F U.P U.g +
        U.r α * law.yieldFunc α U.F U.P U.g * 𝒟.mu α)) +
      shiftedPowerPotential W.aF W.bF W.p (UBar.F x t) U.F))
  refine (hconst.add (((hN_comp.neg.sub hPhi_comp).add hY_comp).add hpot)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun ε ↦ ?_) |>.congr_deriv ?_
  · simp only [rateIndependentLagrangian_apply, rateIndependentJetPairing_apply,
      rateIndependentPotential_apply, Matrix.add_apply, Matrix.smul_apply, Pi.add_apply,
      Pi.sub_apply, Pi.neg_apply, smul_eq_mul, mul_add,
      Finset.sum_sub_distrib, Finset.sum_add_distrib]
    ring
  · have hpot_eq : frobInnerCLM (shiftedPowerScale W.aF W.bF W.p (UBar.F x t) U.F •
        (U.F - UBar.F x t)) ΔF =
        ∑ r : Fin 3, ∑ s : Fin 3, shiftedPowerScale W.aF W.bF W.p (UBar.F x t) U.F *
          (U.F r s - UBar.F x t r s) * ΔF r s := by
      rw [frobInnerCLM_apply, Matrix.frobInner_eq_sum]
      exact Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ by
        simp [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
    have hN_ex : -(∑ i : Fin 3, ∑ j : Fin 3,
          fderiv ℝ (fun F' ↦ law.stressN F' U.P i j) U.F ΔF * 𝒟.gradGamma i j) =
        ∑ r : Fin 3, ∑ s : Fin 3, (-(∑ i : Fin 3, ∑ j : Fin 3, 𝒟.gradGamma i j *
          fderiv ℝ (fun F' ↦ law.stressN F' U.P i j) U.F (Matrix.single r s 1))) * ΔF r s := by
      simp_rw [fun i j ↦ fderiv_matrix_expand (fun F' ↦ law.stressN F' U.P i j) U.F ΔF]
      simp only [Finset.sum_mul]
      have ha : ∀ i j : Fin 3, (∑ r : Fin 3, ∑ s : Fin 3,
          fderiv ℝ (fun F' ↦ law.stressN F' U.P i j) U.F (Matrix.single r s 1) * ΔF r s *
            𝒟.gradGamma i j) =
          ∑ r : Fin 3, ∑ s : Fin 3, 𝒟.gradGamma i j *
            fderiv ℝ (fun F' ↦ law.stressN F' U.P i j) U.F (Matrix.single r s 1) * ΔF r s :=
        fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
      have hb : ∀ i : Fin 3, (∑ j : Fin 3, ∑ r : Fin 3, ∑ s : Fin 3,
          fderiv ℝ (fun F' ↦ law.stressN F' U.P i j) U.F (Matrix.single r s 1) * ΔF r s *
            𝒟.gradGamma i j) =
          ∑ r : Fin 3, ∑ s : Fin 3, ∑ j : Fin 3, 𝒟.gradGamma i j *
            fderiv ℝ (fun F' ↦ law.stressN F' U.P i j) U.F (Matrix.single r s 1) * ΔF r s :=
        fun i ↦ by simp_rw [ha i]; exact sum_swap_3 _
      simp_rw [hb]; rw [sum_swap_3, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun r _ ↦ by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        simp only [neg_mul, Finset.sum_mul]
    have hY_ex : (∑ α : Fin M, (𝒟.rho α *
          fderiv ℝ (fun F' ↦ law.yieldFunc α F' U.P U.g) U.F ΔF +
          U.r α * fderiv ℝ (fun F' ↦ law.yieldFunc α F' U.P U.g) U.F ΔF * 𝒟.mu α)) =
        ∑ r : Fin 3, ∑ s : Fin 3, (∑ α : Fin M, (𝒟.rho α + U.r α * 𝒟.mu α) *
          fderiv ℝ (fun F' ↦ law.yieldFunc α F' U.P U.g) U.F (Matrix.single r s 1)) *
            ΔF r s := by
      simp_rw [fun α ↦ fderiv_matrix_expand (fun F' ↦ law.yieldFunc α F' U.P U.g) U.F ΔF]
      simp only [Finset.mul_sum, Finset.sum_mul]
      have ha : ∀ α : Fin M,
          (∑ r : Fin 3, ∑ s : Fin 3, 𝒟.rho α * (fderiv ℝ (fun F' ↦ law.yieldFunc α F' U.P U.g)
              U.F (Matrix.single r s 1) * ΔF r s)) +
          (∑ r : Fin 3, ∑ s : Fin 3, U.r α * (fderiv ℝ (fun F' ↦ law.yieldFunc α F' U.P U.g)
              U.F (Matrix.single r s 1) * ΔF r s) * 𝒟.mu α) =
          ∑ r : Fin 3, ∑ s : Fin 3, (𝒟.rho α + U.r α * 𝒟.mu α) *
            fderiv ℝ (fun F' ↦ law.yieldFunc α F' U.P U.g) U.F (Matrix.single r s 1) *
            ΔF r s := fun α ↦ by
        rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun s _ ↦ by ring
      simp_rw [ha]; rw [sum_swap_3]
    conv_lhs =>
      rw [zero_add]; erw [hpot_eq, hN_ex, hY_ex]
      simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ by ring

private lemma hasDerivAt_riLagrangian_P {M : ℕ} (law : RateIndependentConstitutiveLaw M)
    (W : RateIndependentWeights) (UBar : RateIndependentPrimalField M)
    (U : RateIndependentPrimalPoint M) (𝒟 : RateIndependentDualJet M)
    (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) (hp : 2 < W.p)
    (hNP : ∀ k l, DifferentiableAt ℝ (fun P' ↦ law.stressN U.F P' k l) U.P)
    (hYP : ∀ α : Fin M, DifferentiableAt ℝ (fun P' ↦ law.yieldFunc α U.F P' U.g) U.P)
    (ΔP : Matrix (Fin 3) (Fin 3) ℝ) :
    HasDerivAt (fun ε : ℝ ↦ rateIndependentLagrangian law W UBar
        ⟨U.y, U.F, U.P + ε • ΔP, U.g, U.r, U.s, U.p⟩ 𝒟 x t)
      (∑ r : Fin 3, ∑ s : Fin 3,
        (-(∑ k : Fin 3, ∑ l : Fin 3, 𝒟.gradGamma k l *
            fderiv ℝ (fun P' ↦ law.stressN U.F P' k l) U.P (Matrix.single r s 1)) -
          𝒟.dtPi r s -
          (∑ i : Fin 3, 𝒟.Pi i s * ∑ α : Fin M,
            U.r α * law.slipDir α i * law.slipNormal α r) +
          (∑ α : Fin M, (𝒟.rho α + U.r α * 𝒟.mu α) *
            fderiv ℝ (fun P' ↦ law.yieldFunc α U.F P' U.g) U.P (Matrix.single r s 1)) +
          shiftedPowerScale W.aP W.bP W.p (UBar.P x t) U.P * (U.P r s - UBar.P x t r s)) *
        ΔP r s) 0 := by
  have hpot := hasDerivAt_comp_line (Δ := ΔP)
    (hasFDerivAt_shiftedPowerPotential_matrix W.aP W.bP hp (UBar.P x t) U.P)
  have hN_comp : HasDerivAt (fun ε : ℝ ↦ ∑ k : Fin 3, ∑ l : Fin 3,
        law.stressN U.F (U.P + ε • ΔP) k l * 𝒟.gradGamma k l)
      (∑ k : Fin 3, ∑ l : Fin 3,
        fderiv ℝ (fun P' ↦ law.stressN U.F P' k l) U.P ΔP * 𝒟.gradGamma k l) 0 :=
    HasDerivAt.fun_sum fun k _ ↦ HasDerivAt.fun_sum fun l _ ↦
      (hasDerivAt_comp_line (hNP k l).hasFDerivAt).mul_const (𝒟.gradGamma k l)
  have hdtPi : HasDerivAt (fun ε : ℝ ↦ ∑ r : Fin 3, ∑ s : Fin 3, (U.P + ε • ΔP) r s * 𝒟.dtPi r s)
      (∑ r : Fin 3, ∑ s : Fin 3, ΔP r s * 𝒟.dtPi r s) 0 :=
    HasDerivAt.fun_sum fun r _ ↦ HasDerivAt.fun_sum fun s _ ↦ by
      simpa using (((hasDerivAt_id (0 : ℝ)).mul_const (ΔP r s)).const_add (U.P r s)).mul_const
        (𝒟.dtPi r s)
  have hPi_comp : HasDerivAt (fun ε : ℝ ↦ ∑ i : Fin 3, ∑ s : Fin 3, 𝒟.Pi i s *
        ∑ α : Fin M, U.r α * law.slipDir α i * ∑ k : Fin 3,
          law.slipNormal α k * (U.P + ε • ΔP) k s)
      (∑ i : Fin 3, ∑ s : Fin 3, 𝒟.Pi i s * ∑ α : Fin M,
        U.r α * law.slipDir α i * ∑ k : Fin 3, law.slipNormal α k * ΔP k s) 0 :=
    HasDerivAt.fun_sum fun i _ ↦ HasDerivAt.fun_sum fun s _ ↦
      (HasDerivAt.fun_sum fun α _ ↦
        (HasDerivAt.fun_sum fun k _ ↦ by
          simpa using (((hasDerivAt_id (0 : ℝ)).mul_const (ΔP k s)).const_add
            (U.P k s)).const_mul (law.slipNormal α k)).const_mul
          (U.r α * law.slipDir α i)).const_mul (𝒟.Pi i s)
  have hY_comp : HasDerivAt (fun ε : ℝ ↦ ∑ α : Fin M,
        (𝒟.rho α * law.yieldFunc α U.F (U.P + ε • ΔP) U.g +
          U.r α * law.yieldFunc α U.F (U.P + ε • ΔP) U.g * 𝒟.mu α))
      (∑ α : Fin M, (𝒟.rho α * fderiv ℝ (fun P' ↦ law.yieldFunc α U.F P' U.g) U.P ΔP +
        U.r α * fderiv ℝ (fun P' ↦ law.yieldFunc α U.F P' U.g) U.P ΔP * 𝒟.mu α)) 0 :=
    HasDerivAt.fun_sum fun α _ ↦
      ((hasDerivAt_comp_line (hYP α).hasFDerivAt).const_mul (𝒟.rho α)).add
        (((hasDerivAt_comp_line (hYP α).hasFDerivAt).const_mul (U.r α)).mul_const (𝒟.mu α))
  have hconst := hasDerivAt_const (0 : ℝ) (rateIndependentLagrangian law W UBar U 𝒟 x t -
    (-(∑ k : Fin 3, ∑ l : Fin 3, law.stressN U.F U.P k l * 𝒟.gradGamma k l) -
      (∑ r : Fin 3, ∑ s : Fin 3, U.P r s * 𝒟.dtPi r s) -
      (∑ i : Fin 3, ∑ s : Fin 3, 𝒟.Pi i s * ∑ α : Fin M,
        U.r α * law.slipDir α i * ∑ k : Fin 3, law.slipNormal α k * U.P k s) +
      (∑ α : Fin M, (𝒟.rho α * law.yieldFunc α U.F U.P U.g +
        U.r α * law.yieldFunc α U.F U.P U.g * 𝒟.mu α)) +
      shiftedPowerPotential W.aP W.bP W.p (UBar.P x t) U.P))
  refine (hconst.add ((((hN_comp.neg.sub hdtPi).sub hPi_comp).add hY_comp).add
    hpot)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun ε ↦ ?_) |>.congr_deriv ?_
  · simp only [rateIndependentLagrangian_apply, rateIndependentJetPairing_apply,
      rateIndependentPotential_apply, Matrix.add_apply, Matrix.smul_apply, Pi.add_apply,
      Pi.sub_apply, Pi.neg_apply, smul_eq_mul]
    have ha : ∀ i s : Fin 3, 𝒟.Pi i s * ∑ α : Fin M,
          U.r α * law.slipDir α i * ∑ k : Fin 3,
            law.slipNormal α k * (U.P k s + ε * ΔP k s) =
        𝒟.Pi i s * (∑ α : Fin M, U.r α * law.slipDir α i *
          ∑ k : Fin 3, law.slipNormal α k * U.P k s) +
        𝒟.Pi i s * ∑ α : Fin M, U.r α * law.slipDir α i *
          ∑ k : Fin 3, law.slipNormal α k * (ε * ΔP k s) := fun i s ↦ by
      have hk : ∀ α : Fin M, (∑ k : Fin 3, law.slipNormal α k * (U.P k s + ε * ΔP k s)) =
          (∑ k : Fin 3, law.slipNormal α k * U.P k s) +
            ∑ k : Fin 3, law.slipNormal α k * (ε * ΔP k s) := fun _ ↦ by
        rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      simp_rw [hk, mul_add, Finset.sum_add_distrib]; rw [mul_add]
    simp only [add_mul, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]; ring
  · have hpot_eq : frobInnerCLM (shiftedPowerScale W.aP W.bP W.p (UBar.P x t) U.P •
        (U.P - UBar.P x t)) ΔP =
        ∑ r : Fin 3, ∑ s : Fin 3, shiftedPowerScale W.aP W.bP W.p (UBar.P x t) U.P *
          (U.P r s - UBar.P x t r s) * ΔP r s := by
      rw [frobInnerCLM_apply, Matrix.frobInner_eq_sum]
      exact Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ by
        simp [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
    have hN_ex : -(∑ k : Fin 3, ∑ l : Fin 3,
          fderiv ℝ (fun P' ↦ law.stressN U.F P' k l) U.P ΔP * 𝒟.gradGamma k l) =
        ∑ r : Fin 3, ∑ s : Fin 3, (-(∑ k : Fin 3, ∑ l : Fin 3, 𝒟.gradGamma k l *
          fderiv ℝ (fun P' ↦ law.stressN U.F P' k l) U.P (Matrix.single r s 1))) * ΔP r s := by
      simp_rw [fun k l ↦ fderiv_matrix_expand (fun P' ↦ law.stressN U.F P' k l) U.P ΔP]
      simp only [Finset.sum_mul]
      have ha : ∀ k l : Fin 3, (∑ r : Fin 3, ∑ s : Fin 3, fderiv ℝ (fun P' ↦ law.stressN U.F P' k l)
          U.P (Matrix.single r s 1) * ΔP r s * 𝒟.gradGamma k l) =
          ∑ r : Fin 3, ∑ s : Fin 3, 𝒟.gradGamma k l *
            fderiv ℝ (fun P' ↦ law.stressN U.F P' k l) U.P (Matrix.single r s 1) * ΔP r s :=
        fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
      have hb : ∀ k : Fin 3, (∑ l : Fin 3, ∑ r : Fin 3, ∑ s : Fin 3,
          fderiv ℝ (fun P' ↦ law.stressN U.F P' k l) U.P (Matrix.single r s 1) * ΔP r s *
            𝒟.gradGamma k l) =
          ∑ r : Fin 3, ∑ s : Fin 3, ∑ l : Fin 3, 𝒟.gradGamma k l *
            fderiv ℝ (fun P' ↦ law.stressN U.F P' k l) U.P (Matrix.single r s 1) * ΔP r s :=
        fun k ↦ by simp_rw [ha k]; exact sum_swap_3 _
      simp_rw [hb]; rw [sum_swap_3, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun r _ ↦ by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        simp only [neg_mul, Finset.sum_mul]
    have hPi_ex : (∑ i : Fin 3, ∑ s : Fin 3, 𝒟.Pi i s * ∑ α : Fin M,
          U.r α * law.slipDir α i * ∑ k : Fin 3, law.slipNormal α k * ΔP k s) =
        ∑ r : Fin 3, ∑ s : Fin 3, (∑ i : Fin 3, 𝒟.Pi i s * ∑ α : Fin M,
          U.r α * law.slipDir α i * law.slipNormal α r) * ΔP r s := by
      simp only [Finset.sum_mul, Finset.mul_sum]
      have ha : ∀ s : Fin 3, (∑ i : Fin 3, ∑ α : Fin M, ∑ r : Fin 3, 𝒟.Pi i s *
          (U.r α * law.slipDir α i * (law.slipNormal α r * ΔP r s))) =
          ∑ r : Fin 3, ∑ i : Fin 3, ∑ α : Fin M, 𝒟.Pi i s *
            (U.r α * law.slipDir α i * law.slipNormal α r) * ΔP r s := fun s ↦ by
        rw [sum_swap_3, sum_swap_3]
        exact Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun i _ ↦
          Finset.sum_congr rfl fun α _ ↦ by ring
      rw [Finset.sum_comm]; simp_rw [ha]; rw [Finset.sum_comm]
    have hY_ex : (∑ α : Fin M, (𝒟.rho α *
          fderiv ℝ (fun P' ↦ law.yieldFunc α U.F P' U.g) U.P ΔP +
          U.r α * fderiv ℝ (fun P' ↦ law.yieldFunc α U.F P' U.g) U.P ΔP * 𝒟.mu α)) =
        ∑ r : Fin 3, ∑ s : Fin 3, (∑ α : Fin M, (𝒟.rho α + U.r α * 𝒟.mu α) *
          fderiv ℝ (fun P' ↦ law.yieldFunc α U.F P' U.g) U.P (Matrix.single r s 1)) *
            ΔP r s := by
      simp_rw [fun α ↦ fderiv_matrix_expand (fun P' ↦ law.yieldFunc α U.F P' U.g) U.P ΔP]
      simp only [Finset.mul_sum, Finset.sum_mul]
      have ha : ∀ α : Fin M,
          (∑ r : Fin 3, ∑ s : Fin 3, 𝒟.rho α * (fderiv ℝ (fun P' ↦ law.yieldFunc α U.F P' U.g)
              U.P (Matrix.single r s 1) * ΔP r s)) +
          (∑ r : Fin 3, ∑ s : Fin 3, U.r α * (fderiv ℝ (fun P' ↦ law.yieldFunc α U.F P' U.g)
              U.P (Matrix.single r s 1) * ΔP r s) * 𝒟.mu α) =
          ∑ r : Fin 3, ∑ s : Fin 3, (𝒟.rho α + U.r α * 𝒟.mu α) *
            fderiv ℝ (fun P' ↦ law.yieldFunc α U.F P' U.g) U.P (Matrix.single r s 1) *
            ΔP r s := fun α ↦ by
        rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun s _ ↦ by ring
      simp_rw [ha]; rw [sum_swap_3]
    have hdt_ex : (∑ r : Fin 3, ∑ s : Fin 3, ΔP r s * 𝒟.dtPi r s) =
        ∑ r : Fin 3, ∑ s : Fin 3, 𝒟.dtPi r s * ΔP r s :=
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    conv_lhs =>
      rw [zero_add]; erw [hpot_eq, hN_ex, hdt_ex, hPi_ex, hY_ex]
      simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ by ring

private lemma hasDerivAt_riLagrangian_g {M : ℕ} (law : RateIndependentConstitutiveLaw M)
    (W : RateIndependentWeights) (UBar : RateIndependentPrimalField M)
    (U : RateIndependentPrimalPoint M) (𝒟 : RateIndependentDualJet M)
    (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) (hp : 2 < W.p)
    (hYg : ∀ α : Fin M, DifferentiableAt ℝ (fun g' ↦ law.yieldFunc α U.F U.P g') U.g)
    (hh : ∀ α β : Fin M, DifferentiableAt ℝ (fun g' ↦ law.hardening α β g') U.g)
    (Δg : EuclideanSpace ℝ (Fin M)) :
    HasDerivAt (fun ε : ℝ ↦ rateIndependentLagrangian law W UBar
        ⟨U.y, U.F, U.P, U.g + ε • Δg, U.r, U.s, U.p⟩ 𝒟 x t)
      (∑ μ : Fin M,
        ((∑ α : Fin M, (𝒟.rho α + U.r α * 𝒟.mu α) *
            fderiv ℝ (fun g' ↦ law.yieldFunc α U.F U.P g') U.g (EuclideanSpace.single μ 1)) -
          𝒟.dtCapGamma μ -
          (∑ α : Fin M, ∑ β : Fin M, 𝒟.CapGamma α *
            fderiv ℝ (fun g' ↦ law.hardening α β g') U.g (EuclideanSpace.single μ 1) * U.r β) +
          shiftedPowerScale W.ag W.bg W.p (UBar.g x t) U.g * (U.g μ - UBar.g x t μ)) *
        Δg μ) 0 := by
  have hpot := hasDerivAt_comp_line (Δ := Δg)
    (hasFDerivAt_shiftedPowerPotential W.ag W.bg hp (UBar.g x t) U.g)
  have hdtG : HasDerivAt (fun ε : ℝ ↦ ∑ μ : Fin M, (U.g μ + ε * Δg μ) * 𝒟.dtCapGamma μ)
      (∑ μ : Fin M, Δg μ * 𝒟.dtCapGamma μ) 0 := HasDerivAt.fun_sum fun μ _ ↦ by
    simpa using (((hasDerivAt_id (0 : ℝ)).mul_const (Δg μ)).const_add (U.g μ)).mul_const
      (𝒟.dtCapGamma μ)
  have hGam_comp : HasDerivAt (fun ε : ℝ ↦ ∑ α : Fin M, ∑ β : Fin M,
        𝒟.CapGamma α * law.hardening α β (U.g + ε • Δg) * U.r β)
      (∑ α : Fin M, ∑ β : Fin M, 𝒟.CapGamma α *
        fderiv ℝ (fun g' ↦ law.hardening α β g') U.g Δg * U.r β) 0 :=
    HasDerivAt.fun_sum fun α _ ↦ HasDerivAt.fun_sum fun β _ ↦
      ((hasDerivAt_comp_line (hh α β).hasFDerivAt).const_mul (𝒟.CapGamma α)).mul_const (U.r β)
  have hY_comp : HasDerivAt (fun ε : ℝ ↦ ∑ α : Fin M,
        (𝒟.rho α * law.yieldFunc α U.F U.P (U.g + ε • Δg) +
          U.r α * law.yieldFunc α U.F U.P (U.g + ε • Δg) * 𝒟.mu α))
      (∑ α : Fin M, (𝒟.rho α * fderiv ℝ (fun g' ↦ law.yieldFunc α U.F U.P g') U.g Δg +
        U.r α * fderiv ℝ (fun g' ↦ law.yieldFunc α U.F U.P g') U.g Δg * 𝒟.mu α)) 0 :=
    HasDerivAt.fun_sum fun α _ ↦
      ((hasDerivAt_comp_line (hYg α).hasFDerivAt).const_mul (𝒟.rho α)).add
        (((hasDerivAt_comp_line (hYg α).hasFDerivAt).const_mul (U.r α)).mul_const (𝒟.mu α))
  have hconst := hasDerivAt_const (0 : ℝ) (rateIndependentLagrangian law W UBar U 𝒟 x t -
    (-(∑ μ : Fin M, U.g μ * 𝒟.dtCapGamma μ) -
      (∑ α : Fin M, ∑ β : Fin M, 𝒟.CapGamma α * law.hardening α β U.g * U.r β) +
      (∑ α : Fin M, (𝒟.rho α * law.yieldFunc α U.F U.P U.g +
        U.r α * law.yieldFunc α U.F U.P U.g * 𝒟.mu α)) +
      shiftedPowerPotential W.ag W.bg W.p (UBar.g x t) U.g))
  refine (hconst.add (((hdtG.neg.sub hGam_comp).add hY_comp).add hpot)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun ε ↦ ?_) |>.congr_deriv ?_
  · simp only [rateIndependentLagrangian_apply, rateIndependentJetPairing_apply,
      rateIndependentPotential_apply, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply,
      Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, add_mul,
      Finset.sum_sub_distrib, Finset.sum_add_distrib]
    ring
  · have hpot_eq : (innerSL ℝ (shiftedPowerScale W.ag W.bg W.p (UBar.g x t) U.g •
        (U.g - UBar.g x t))) Δg =
        ∑ μ : Fin M, shiftedPowerScale W.ag W.bg W.p (UBar.g x t) U.g *
          (U.g μ - UBar.g x t μ) * Δg μ := by
      rw [innerSL_apply_apply, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
      exact Finset.sum_congr rfl fun μ _ ↦ by simp [star_trivial]; ring
    have hY_ex : (∑ α : Fin M, (𝒟.rho α *
          fderiv ℝ (fun g' ↦ law.yieldFunc α U.F U.P g') U.g Δg +
          U.r α * fderiv ℝ (fun g' ↦ law.yieldFunc α U.F U.P g') U.g Δg * 𝒟.mu α)) =
        ∑ μ : Fin M, (∑ α : Fin M, (𝒟.rho α + U.r α * 𝒟.mu α) *
          fderiv ℝ (fun g' ↦ law.yieldFunc α U.F U.P g') U.g (EuclideanSpace.single μ 1)) *
            Δg μ := by
      simp_rw [fun α ↦ fderiv_euclid_expand (fun g' ↦ law.yieldFunc α U.F U.P g') U.g Δg,
        Finset.mul_sum, Finset.sum_mul]
      have ha : ∀ α : Fin M,
          (∑ μ : Fin M, 𝒟.rho α * (fderiv ℝ (fun g' ↦ law.yieldFunc α U.F U.P g') U.g
              (EuclideanSpace.single μ 1) * Δg μ)) +
          (∑ μ : Fin M, U.r α * (fderiv ℝ (fun g' ↦ law.yieldFunc α U.F U.P g') U.g
              (EuclideanSpace.single μ 1) * Δg μ) * 𝒟.mu α) =
          ∑ μ : Fin M, (𝒟.rho α + U.r α * 𝒟.mu α) *
            fderiv ℝ (fun g' ↦ law.yieldFunc α U.F U.P g') U.g (EuclideanSpace.single μ 1) *
            Δg μ := fun α ↦ by
        rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun μ _ ↦ by ring
      simp_rw [ha]; rw [Finset.sum_comm]
    have hGam_ex : (∑ α : Fin M, ∑ β : Fin M, 𝒟.CapGamma α *
          fderiv ℝ (fun g' ↦ law.hardening α β g') U.g Δg * U.r β) =
        ∑ μ : Fin M, (∑ α : Fin M, ∑ β : Fin M, 𝒟.CapGamma α *
          fderiv ℝ (fun g' ↦ law.hardening α β g') U.g (EuclideanSpace.single μ 1) * U.r β) *
            Δg μ := by
      simp_rw [fun α β ↦ fderiv_euclid_expand (fun g' ↦ law.hardening α β g') U.g Δg,
        Finset.mul_sum, Finset.sum_mul]
      have ha : ∀ α : Fin M, (∑ β : Fin M, ∑ μ : Fin M, 𝒟.CapGamma α *
          (fderiv ℝ (fun g' ↦ law.hardening α β g') U.g (EuclideanSpace.single μ 1) * Δg μ) *
            U.r β) =
          ∑ μ : Fin M, ∑ β : Fin M, 𝒟.CapGamma α *
            fderiv ℝ (fun g' ↦ law.hardening α β g') U.g (EuclideanSpace.single μ 1) * U.r β *
            Δg μ := fun α ↦ by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
      simp_rw [ha]; rw [Finset.sum_comm]
    have hdt_ex : (∑ μ : Fin M, Δg μ * 𝒟.dtCapGamma μ) =
        ∑ μ : Fin M, 𝒟.dtCapGamma μ * Δg μ := Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    rw [zero_add, hpot_eq, hY_ex, hGam_ex, hdt_ex]
    simp only [← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun μ _ ↦ by ring

private lemma hasDerivAt_riLagrangian_r {M : ℕ} (law : RateIndependentConstitutiveLaw M)
    (W : RateIndependentWeights) (UBar : RateIndependentPrimalField M)
    (U : RateIndependentPrimalPoint M) (𝒟 : RateIndependentDualJet M)
    (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) (Δr : EuclideanSpace ℝ (Fin M)) :
    HasDerivAt (fun ε : ℝ ↦ rateIndependentLagrangian law W UBar
        ⟨U.y, U.F, U.P, U.g, U.r + ε • Δr, U.s, U.p⟩ 𝒟 x t)
      (∑ α : Fin M,
        (-(∑ i : Fin 3, ∑ j : Fin 3, 𝒟.Pi i j * law.slipDir α i *
            ∑ k : Fin 3, law.slipNormal α k * U.P k j) +
          law.yieldFunc α U.F U.P U.g * 𝒟.mu α + 𝒟.nu α -
          (∑ κ : Fin M, 𝒟.CapGamma κ * law.hardening κ α U.g) +
          W.ar * (U.r α - UBar.r x t α)) * Δr α) 0 := by
  have hPi_lin : HasDerivAt (fun ε : ℝ ↦ ∑ i : Fin 3, ∑ j : Fin 3, 𝒟.Pi i j *
        ∑ α : Fin M, (U.r α + ε * Δr α) * law.slipDir α i *
          ∑ k : Fin 3, law.slipNormal α k * U.P k j)
      (∑ i : Fin 3, ∑ j : Fin 3, 𝒟.Pi i j * ∑ α : Fin M,
        Δr α * law.slipDir α i * ∑ k : Fin 3, law.slipNormal α k * U.P k j) 0 :=
    HasDerivAt.fun_sum fun i _ ↦ HasDerivAt.fun_sum fun j _ ↦ (HasDerivAt.fun_sum fun α _ ↦ by
      have hd : HasDerivAt (fun ε : ℝ ↦ U.r α + ε * Δr α) (Δr α) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (Δr α)).const_add (U.r α)
      exact (hd.mul_const (law.slipDir α i)).mul_const
        (∑ k : Fin 3, law.slipNormal α k * U.P k j)).const_mul (𝒟.Pi i j)
  have hGam_lin : HasDerivAt (fun ε : ℝ ↦ ∑ κ : Fin M, ∑ α : Fin M,
        𝒟.CapGamma κ * law.hardening κ α U.g * (U.r α + ε * Δr α))
      (∑ κ : Fin M, ∑ α : Fin M, 𝒟.CapGamma κ * law.hardening κ α U.g * Δr α) 0 :=
    HasDerivAt.fun_sum fun κ _ ↦ HasDerivAt.fun_sum fun α _ ↦ by
      simpa using (((hasDerivAt_id (0 : ℝ)).mul_const (Δr α)).const_add (U.r α)).const_mul
        (𝒟.CapGamma κ * law.hardening κ α U.g)
  have hY_lin : HasDerivAt (fun ε : ℝ ↦ ∑ α : Fin M,
        ((U.r α + ε * Δr α) * law.yieldFunc α U.F U.P U.g * 𝒟.mu α +
          (U.r α + ε * Δr α) * 𝒟.nu α))
      (∑ α : Fin M, (Δr α * law.yieldFunc α U.F U.P U.g * 𝒟.mu α + Δr α * 𝒟.nu α)) 0 :=
    HasDerivAt.fun_sum fun α _ ↦ by
      have hd : HasDerivAt (fun ε : ℝ ↦ U.r α + ε * Δr α) (Δr α) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (Δr α)).const_add (U.r α)
      exact ((hd.mul_const (law.yieldFunc α U.F U.P U.g)).mul_const (𝒟.mu α)).add
        (hd.mul_const (𝒟.nu α))
  have hconst := hasDerivAt_const (0 : ℝ) (rateIndependentLagrangian law W UBar U 𝒟 x t -
    (-(∑ i : Fin 3, ∑ j : Fin 3, 𝒟.Pi i j * ∑ α : Fin M,
        U.r α * law.slipDir α i * ∑ k : Fin 3, law.slipNormal α k * U.P k j) -
      (∑ κ : Fin M, ∑ α : Fin M, 𝒟.CapGamma κ * law.hardening κ α U.g * U.r α) +
      (∑ α : Fin M, (U.r α * law.yieldFunc α U.F U.P U.g * 𝒟.mu α + U.r α * 𝒟.nu α)) +
      (1 / 2 : ℝ) * W.ar * ‖U.r - UBar.r x t‖ ^ 2))
  refine (hconst.add (((hPi_lin.neg.sub hGam_lin).add hY_lin).add
    (hasDerivAt_quad_euclid W.ar (UBar.r x t) U.r Δr))).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun ε ↦ ?_) |>.congr_deriv ?_
  · simp only [rateIndependentLagrangian_apply, rateIndependentJetPairing_apply,
      rateIndependentPotential_apply, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply,
      Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
    have ha : ∀ i j : Fin 3, 𝒟.Pi i j * ∑ α : Fin M,
          (U.r α + ε * Δr α) * law.slipDir α i * ∑ k : Fin 3, law.slipNormal α k * U.P k j =
        𝒟.Pi i j * (∑ α : Fin M, U.r α * law.slipDir α i *
          ∑ k : Fin 3, law.slipNormal α k * U.P k j) +
        𝒟.Pi i j * ∑ α : Fin M, ε * Δr α * law.slipDir α i *
          ∑ k : Fin 3, law.slipNormal α k * U.P k j := fun i j ↦ by
      have hα : ∀ α : Fin M, (U.r α + ε * Δr α) * law.slipDir α i *
            ∑ k : Fin 3, law.slipNormal α k * U.P k j =
          U.r α * law.slipDir α i * ∑ k : Fin 3, law.slipNormal α k * U.P k j +
            ε * Δr α * law.slipDir α i * ∑ k : Fin 3, law.slipNormal α k * U.P k j :=
        fun _ ↦ by ring
      simp_rw [hα, Finset.sum_add_distrib, mul_add]
    simp_rw [ha, add_mul, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]; ring
  · have h1 : -(∑ i : Fin 3, ∑ j : Fin 3, 𝒟.Pi i j * ∑ α : Fin M,
          Δr α * law.slipDir α i * ∑ k : Fin 3, law.slipNormal α k * U.P k j) =
        ∑ α : Fin M, (-(∑ i : Fin 3, ∑ j : Fin 3, 𝒟.Pi i j * law.slipDir α i *
          ∑ k : Fin 3, law.slipNormal α k * U.P k j)) * Δr α := by
      have ha : ∀ i j : Fin 3, 𝒟.Pi i j * ∑ α : Fin M,
            Δr α * law.slipDir α i * ∑ k : Fin 3, law.slipNormal α k * U.P k j =
          ∑ α : Fin M, 𝒟.Pi i j * law.slipDir α i *
            (∑ k : Fin 3, law.slipNormal α k * U.P k j) * Δr α := fun _ _ ↦ by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      simp_rw [ha]; rw [sum_swap_3, Finset.sum_comm]
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by
        rw [Finset.sum_comm]; simp only [Finset.sum_mul, neg_mul]
    have h2 : (∑ κ : Fin M, ∑ α : Fin M, 𝒟.CapGamma κ * law.hardening κ α U.g * Δr α) =
        ∑ α : Fin M, (∑ κ : Fin M, 𝒟.CapGamma κ * law.hardening κ α U.g) * Δr α := by
      rw [Finset.sum_comm]; simp_rw [Finset.sum_mul]
    conv_lhs =>
      rw [zero_add, h1, h2]
      simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun α _ ↦ by ring

private lemma hasDerivAt_riLagrangian_s {M : ℕ} (law : RateIndependentConstitutiveLaw M)
    (W : RateIndependentWeights) (UBar : RateIndependentPrimalField M)
    (U : RateIndependentPrimalPoint M) (𝒟 : RateIndependentDualJet M)
    (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) (Δs : EuclideanSpace ℝ (Fin M)) :
    HasDerivAt (fun ε : ℝ ↦ rateIndependentLagrangian law W UBar
        ⟨U.y, U.F, U.P, U.g, U.r, U.s + ε • Δs, U.p⟩ 𝒟 x t)
      (∑ α : Fin M, (2 * U.s α * 𝒟.rho α + W.as_ * (U.s α - UBar.s x t α)) * Δs α) 0 := by
  have hsq : HasDerivAt (fun ε : ℝ ↦ ∑ α : Fin M, 𝒟.rho α * (U.s α + ε * Δs α) ^ 2)
      (∑ α : Fin M, 𝒟.rho α * (2 * U.s α * Δs α)) 0 := HasDerivAt.fun_sum fun α _ ↦ by
    have hd : HasDerivAt (fun ε : ℝ ↦ U.s α + ε * Δs α) (Δs α) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (Δs α)).const_add (U.s α)
    simpa [mul_assoc] using (hd.pow 2).const_mul (𝒟.rho α)
  have hconst := hasDerivAt_const (0 : ℝ) (rateIndependentLagrangian law W UBar U 𝒟 x t -
    ((∑ α : Fin M, 𝒟.rho α * U.s α ^ 2) + (1 / 2 : ℝ) * W.as_ * ‖U.s - UBar.s x t‖ ^ 2))
  refine (hconst.add (hsq.add (hasDerivAt_quad_euclid W.as_ (UBar.s x t) U.s Δs)))
    |>.congr_of_eventuallyEq (Filter.Eventually.of_forall fun ε ↦ ?_) |>.congr_deriv ?_
  · simp only [rateIndependentLagrangian_apply, rateIndependentJetPairing_apply,
      rateIndependentPotential_apply, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    ring
  · rw [zero_add, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun α _ ↦ by ring

private lemma hasDerivAt_riLagrangian_p {M : ℕ} (law : RateIndependentConstitutiveLaw M)
    (W : RateIndependentWeights) (UBar : RateIndependentPrimalField M)
    (U : RateIndependentPrimalPoint M) (𝒟 : RateIndependentDualJet M)
    (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) (Δp : EuclideanSpace ℝ (Fin M)) :
    HasDerivAt (fun ε : ℝ ↦ rateIndependentLagrangian law W UBar
        ⟨U.y, U.F, U.P, U.g, U.r, U.s, U.p + ε • Δp⟩ 𝒟 x t)
      (∑ α : Fin M, (-2 * U.p α * 𝒟.nu α + W.ap * (U.p α - UBar.p x t α)) * Δp α) 0 := by
  have hsq : HasDerivAt (fun ε : ℝ ↦ ∑ α : Fin M, 𝒟.nu α * (U.p α + ε * Δp α) ^ 2)
      (∑ α : Fin M, 𝒟.nu α * (2 * U.p α * Δp α)) 0 := HasDerivAt.fun_sum fun α _ ↦ by
    have hd : HasDerivAt (fun ε : ℝ ↦ U.p α + ε * Δp α) (Δp α) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (Δp α)).const_add (U.p α)
    simpa [mul_assoc] using (hd.pow 2).const_mul (𝒟.nu α)
  have hconst := hasDerivAt_const (0 : ℝ) (rateIndependentLagrangian law W UBar U 𝒟 x t -
    (-(∑ α : Fin M, 𝒟.nu α * U.p α ^ 2) + (1 / 2 : ℝ) * W.ap * ‖U.p - UBar.p x t‖ ^ 2))
  refine (hconst.add (hsq.neg.add (hasDerivAt_quad_euclid W.ap (UBar.p x t) U.p Δp)))
    |>.congr_of_eventuallyEq (Filter.Eventually.of_forall fun ε ↦ ?_) |>.congr_deriv ?_
  · simp only [rateIndependentLagrangian_apply, rateIndependentJetPairing_apply,
      rateIndependentPotential_apply, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply,
      Pi.neg_apply, Pi.smul_apply, smul_eq_mul,
      Finset.sum_sub_distrib, Finset.sum_add_distrib]
    ring
  · rw [zero_add, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun α _ ↦ by ring

/-- Exact 7-equation pointwise DtP stationarity equivalence: for differentiable constitutive
functions and $p > 2$, the directional derivatives of $\mathcal{L}_H(\cdot, \mathcal{D}, x, t)$
vanish along all 7 primal variations $(\Delta y, \Delta F, \Delta P, \Delta g, \Delta r, \Delta s,
\Delta p)$ if and only if `IsRateIndependentDtPStationary law W UBar U 𝒟 x t` holds. -/
theorem rateIndependentLagrangian_stationary_iff {M : ℕ}
    (law : RateIndependentConstitutiveLaw M) (W : RateIndependentWeights)
    (UBar : RateIndependentPrimalField M) (U : RateIndependentPrimalPoint M)
    (𝒟 : RateIndependentDualJet M) (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) (hp : 2 < W.p)
    (hNF : ∀ i j, DifferentiableAt ℝ (fun F' ↦ law.stressN F' U.P i j) U.F)
    (hNP : ∀ k l, DifferentiableAt ℝ (fun P' ↦ law.stressN U.F P' k l) U.P)
    (hYF : ∀ α : Fin M, DifferentiableAt ℝ (fun F' ↦ law.yieldFunc α F' U.P U.g) U.F)
    (hYP : ∀ α : Fin M, DifferentiableAt ℝ (fun P' ↦ law.yieldFunc α U.F P' U.g) U.P)
    (hYg : ∀ α : Fin M, DifferentiableAt ℝ (fun g' ↦ law.yieldFunc α U.F U.P g') U.g)
    (hh : ∀ α β : Fin M, DifferentiableAt ℝ (fun g' ↦ law.hardening α β g') U.g) :
    ((∀ Δy : EuclideanSpace ℝ (Fin 3),
        deriv (fun ε : ℝ ↦ rateIndependentLagrangian law W UBar
          ⟨U.y + ε • Δy, U.F, U.P, U.g, U.r, U.s, U.p⟩ 𝒟 x t) 0 = 0) ∧
      (∀ ΔF : Matrix (Fin 3) (Fin 3) ℝ,
        deriv (fun ε : ℝ ↦ rateIndependentLagrangian law W UBar
          ⟨U.y, U.F + ε • ΔF, U.P, U.g, U.r, U.s, U.p⟩ 𝒟 x t) 0 = 0) ∧
      (∀ ΔP : Matrix (Fin 3) (Fin 3) ℝ,
        deriv (fun ε : ℝ ↦ rateIndependentLagrangian law W UBar
          ⟨U.y, U.F, U.P + ε • ΔP, U.g, U.r, U.s, U.p⟩ 𝒟 x t) 0 = 0) ∧
      (∀ Δg : EuclideanSpace ℝ (Fin M),
        deriv (fun ε : ℝ ↦ rateIndependentLagrangian law W UBar
          ⟨U.y, U.F, U.P, U.g + ε • Δg, U.r, U.s, U.p⟩ 𝒟 x t) 0 = 0) ∧
      (∀ Δr : EuclideanSpace ℝ (Fin M),
        deriv (fun ε : ℝ ↦ rateIndependentLagrangian law W UBar
          ⟨U.y, U.F, U.P, U.g, U.r + ε • Δr, U.s, U.p⟩ 𝒟 x t) 0 = 0) ∧
      (∀ Δs : EuclideanSpace ℝ (Fin M),
        deriv (fun ε : ℝ ↦ rateIndependentLagrangian law W UBar
          ⟨U.y, U.F, U.P, U.g, U.r, U.s + ε • Δs, U.p⟩ 𝒟 x t) 0 = 0) ∧
      (∀ Δp : EuclideanSpace ℝ (Fin M),
        deriv (fun ε : ℝ ↦ rateIndependentLagrangian law W UBar
          ⟨U.y, U.F, U.P, U.g, U.r, U.s, U.p + ε • Δp⟩ 𝒟 x t) 0 = 0)) ↔
      IsRateIndependentDtPStationary law W UBar U 𝒟 x t := by
  have hy_eq : ∀ Δy, deriv (fun ε : ℝ ↦ rateIndependentLagrangian law W UBar
      ⟨U.y + ε • Δy, U.F, U.P, U.g, U.r, U.s, U.p⟩ 𝒟 x t) 0 = _ := fun Δy ↦
    (hasDerivAt_riLagrangian_y law W UBar U 𝒟 x t Δy).deriv
  have hF_eq : ∀ ΔF, deriv (fun ε : ℝ ↦ rateIndependentLagrangian law W UBar
      ⟨U.y, U.F + ε • ΔF, U.P, U.g, U.r, U.s, U.p⟩ 𝒟 x t) 0 = _ := fun ΔF ↦
    (hasDerivAt_riLagrangian_F law W UBar U 𝒟 x t hp hNF hYF ΔF).deriv
  have hP_eq : ∀ ΔP, deriv (fun ε : ℝ ↦ rateIndependentLagrangian law W UBar
      ⟨U.y, U.F, U.P + ε • ΔP, U.g, U.r, U.s, U.p⟩ 𝒟 x t) 0 = _ := fun ΔP ↦
    (hasDerivAt_riLagrangian_P law W UBar U 𝒟 x t hp hNP hYP ΔP).deriv
  have hg_eq : ∀ Δg, deriv (fun ε : ℝ ↦ rateIndependentLagrangian law W UBar
      ⟨U.y, U.F, U.P, U.g + ε • Δg, U.r, U.s, U.p⟩ 𝒟 x t) 0 = _ := fun Δg ↦
    (hasDerivAt_riLagrangian_g law W UBar U 𝒟 x t hp hYg hh Δg).deriv
  have hr_eq : ∀ Δr, deriv (fun ε : ℝ ↦ rateIndependentLagrangian law W UBar
      ⟨U.y, U.F, U.P, U.g, U.r + ε • Δr, U.s, U.p⟩ 𝒟 x t) 0 = _ := fun Δr ↦
    (hasDerivAt_riLagrangian_r law W UBar U 𝒟 x t Δr).deriv
  have hs_eq : ∀ Δs, deriv (fun ε : ℝ ↦ rateIndependentLagrangian law W UBar
      ⟨U.y, U.F, U.P, U.g, U.r, U.s + ε • Δs, U.p⟩ 𝒟 x t) 0 = _ := fun Δs ↦
    (hasDerivAt_riLagrangian_s law W UBar U 𝒟 x t Δs).deriv
  have hp_eq : ∀ Δp, deriv (fun ε : ℝ ↦ rateIndependentLagrangian law W UBar
      ⟨U.y, U.F, U.P, U.g, U.r, U.s, U.p + ε • Δp⟩ 𝒟 x t) 0 = _ := fun Δp ↦
    (hasDerivAt_riLagrangian_p law W UBar U 𝒟 x t Δp).deriv
  have heuclid : ∀ {m : ℕ} (c : Fin m → ℝ),
      (∀ Δ : EuclideanSpace ℝ (Fin m), (∑ α : Fin m, c α * Δ α) = 0) ↔ ∀ α, c α = 0 := by
    intro m c; refine ⟨fun h α ↦ ?_, fun h Δ ↦ Finset.sum_eq_zero fun α _ ↦ by rw [h α, zero_mul]⟩
    have hα := h (EuclideanSpace.single α (1 : ℝ))
    simpa only [show ∀ β : Fin m, (EuclideanSpace.single α (1 : ℝ)).ofLp β =
      if β = α then 1 else 0 from fun β ↦ Pi.single_apply α (1 : ℝ) β, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true] using hα
  have hmat : ∀ (c : Fin 3 → Fin 3 → ℝ),
      (∀ Δ : Matrix (Fin 3) (Fin 3) ℝ, (∑ i : Fin 3, ∑ j : Fin 3, c i j * Δ i j) = 0) ↔
        ∀ i j, c i j = 0 := by
    intro c
    refine ⟨fun h i j ↦ ?_, fun h Δ ↦
      Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ by rw [h i j, zero_mul]⟩
    have hij := h (Matrix.single i j (1 : ℝ))
    simp only [Matrix.single_apply, mul_ite, mul_one, mul_zero] at hij
    rw [Finset.sum_eq_single i (fun a _ ha ↦ Finset.sum_eq_zero fun _ _ ↦ by
      split_ifs with h0
      · exact absurd h0.1.symm ha
      · rfl) (fun hi ↦ absurd (Finset.mem_univ i) hi),
      Finset.sum_eq_single j (fun b _ hb ↦ by
        split_ifs with h0
        · exact absurd h0.2.symm hb
        · rfl) (fun hj ↦ absurd (Finset.mem_univ j) hj)] at hij
    simpa using hij
  simp_rw [hy_eq, hF_eq, hP_eq, hg_eq, hr_eq, hs_eq, hp_eq, heuclid, hmat]; rfl

/-- Explicit closed-form solution of the first DtP equation (`line 433`) for `y`. -/
theorem dtp_y_eq_iff {M : ℕ} {W : RateIndependentWeights} (hay : 0 < W.ay)
    (UBar : RateIndependentPrimalField M) (U : RateIndependentPrimalPoint M)
    (𝒟 : RateIndependentDualJet M) (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) (i : Fin 3) :
    (-𝒟.divPhi i + W.ay * (U.y i - UBar.y x t i) = 0) ↔
      U.y i = UBar.y x t i + (W.ay)⁻¹ * 𝒟.divPhi i := by
  have hay0 : W.ay ≠ 0 := hay.ne'
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]; field_simp [hay0]; ring⟩
  have h1 : W.ay * (U.y i - UBar.y x t i) = 𝒟.divPhi i := by linarith
  calc U.y i = UBar.y x t i + (W.ay)⁻¹ * (W.ay * (U.y i - UBar.y x t i)) := by
        field_simp [hay0]; ring
    _ = UBar.y x t i + (W.ay)⁻¹ * 𝒟.divPhi i := by rw [h1]

/-- Explicit closed-form solution of the sixth DtP equation (`line 439`) for `s`. -/
theorem dtp_s_eq_iff {M : ℕ} {W : RateIndependentWeights} (UBar : RateIndependentPrimalField M)
    (U : RateIndependentPrimalPoint M) (𝒟 : RateIndependentDualJet M)
    (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) (α : Fin M) (hden : W.as_ + 2 * 𝒟.rho α ≠ 0) :
    (2 * U.s α * 𝒟.rho α + W.as_ * (U.s α - UBar.s x t α) = 0) ↔
      U.s α = (W.as_ * UBar.s x t α) / (W.as_ + 2 * 𝒟.rho α) := by
  have hfac : 2 * U.s α * 𝒟.rho α + W.as_ * (U.s α - UBar.s x t α) =
      (W.as_ + 2 * 𝒟.rho α) * U.s α - W.as_ * UBar.s x t α := by ring
  rw [hfac, sub_eq_zero]
  exact ⟨fun h ↦ by rw [← h]; field_simp [hden], fun h ↦ by rw [h]; field_simp [hden]⟩

/-- Explicit closed-form solution of the seventh DtP equation (`line 440`) for `p`. -/
theorem dtp_p_eq_iff {M : ℕ} {W : RateIndependentWeights} (UBar : RateIndependentPrimalField M)
    (U : RateIndependentPrimalPoint M) (𝒟 : RateIndependentDualJet M)
    (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) (α : Fin M) (hden : W.ap - 2 * 𝒟.nu α ≠ 0) :
    (-2 * U.p α * 𝒟.nu α + W.ap * (U.p α - UBar.p x t α) = 0) ↔
      U.p α = (W.ap * UBar.p x t α) / (W.ap - 2 * 𝒟.nu α) := by
  have hfac : -2 * U.p α * 𝒟.nu α + W.ap * (U.p α - UBar.p x t α) =
      (W.ap - 2 * 𝒟.nu α) * U.p α - W.ap * UBar.p x t α := by ring
  rw [hfac, sub_eq_zero]
  exact ⟨fun h ↦ by rw [← h]; field_simp [hden], fun h ↦ by rw [h]; field_simp [hden]⟩

/-- Explicit closed-form solution of the fifth DtP equation (`line 438`) for `r`. -/
theorem dtp_r_eq_iff {M : ℕ} (law : RateIndependentConstitutiveLaw M)
    {W : RateIndependentWeights} (har : 0 < W.ar) (UBar : RateIndependentPrimalField M)
    (U : RateIndependentPrimalPoint M) (𝒟 : RateIndependentDualJet M)
    (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) (α : Fin M) :
    (-(∑ i : Fin 3, ∑ j : Fin 3, 𝒟.Pi i j * law.slipDir α i *
        ∑ k : Fin 3, law.slipNormal α k * U.P k j) +
      law.yieldFunc α U.F U.P U.g * 𝒟.mu α + 𝒟.nu α -
      (∑ κ : Fin M, 𝒟.CapGamma κ * law.hardening κ α U.g) +
      W.ar * (U.r α - UBar.r x t α) = 0) ↔
      U.r α = UBar.r x t α + (W.ar)⁻¹ * (
        (∑ i : Fin 3, ∑ j : Fin 3, 𝒟.Pi i j * law.slipDir α i *
          ∑ k : Fin 3, law.slipNormal α k * U.P k j) -
        law.yieldFunc α U.F U.P U.g * 𝒟.mu α - 𝒟.nu α +
        ∑ κ : Fin M, 𝒟.CapGamma κ * law.hardening κ α U.g) := by
  have har0 : W.ar ≠ 0 := har.ne'
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]; field_simp [har0]; ring⟩
  have hw : W.ar * (U.r α - UBar.r x t α) =
      (∑ i : Fin 3, ∑ j : Fin 3, 𝒟.Pi i j * law.slipDir α i *
        ∑ k : Fin 3, law.slipNormal α k * U.P k j) -
      law.yieldFunc α U.F U.P U.g * 𝒟.mu α - 𝒟.nu α +
      ∑ κ : Fin M, 𝒟.CapGamma κ * law.hardening κ α U.g := by linarith
  calc U.r α = UBar.r x t α + (W.ar)⁻¹ * (W.ar * (U.r α - UBar.r x t α)) := by
        field_simp [har0]; ring
    _ = _ := by rw [hw]

/-- At the zero dual jet $\mathcal{D} = 0$, for strictly positive quadratic weights, nonnegative
power-law weights, and $p > 2$, `IsRateIndependentDtPStationary` holds if and only if
$U = \bar{U}(x, t)$. -/
theorem isRateIndependentDtPStationary_zero_jet_iff {M : ℕ}
    (law : RateIndependentConstitutiveLaw M) {W : RateIndependentWeights}
    (hay : 0 < W.ay) (haF : 0 < W.aF) (haP : 0 < W.aP) (hag : 0 < W.ag)
    (har : 0 < W.ar) (has : 0 < W.as_) (hap : 0 < W.ap)
    (hbF : 0 ≤ W.bF) (hbP : 0 ≤ W.bP) (hbg : 0 ≤ W.bg) (hp : 2 < W.p)
    (UBar : RateIndependentPrimalField M) (U : RateIndependentPrimalPoint M)
    (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    IsRateIndependentDtPStationary law W UBar U 0 x t ↔ U = UBar.atPoint x t := by
  have hg0 : ∀ i j, (0 : RateIndependentDualJet M).gradGamma i j = 0 := fun _ _ ↦ rfl
  have hdPi0 : ∀ i j, (0 : RateIndependentDualJet M).dtPi i j = 0 := fun _ _ ↦ rfl
  have hpi0 : ∀ i j, (0 : RateIndependentDualJet M).Pi i j = 0 := fun _ _ ↦ rfl
  have hdiv0 : ∀ i, (0 : RateIndependentDualJet M).divPhi i = 0 := fun _ ↦ rfl
  have hp0 : ∀ i j, (0 : RateIndependentDualJet M).Phi i j = 0 := fun _ _ ↦ rfl
  have hr0 : ∀ α, (0 : RateIndependentDualJet M).rho α = 0 := fun _ ↦ rfl
  have hm0 : ∀ α, (0 : RateIndependentDualJet M).mu α = 0 := fun _ ↦ rfl
  have hn0 : ∀ α, (0 : RateIndependentDualJet M).nu α = 0 := fun _ ↦ rfl
  have hdG0 : ∀ α, (0 : RateIndependentDualJet M).dtCapGamma α = 0 := fun _ ↦ rfl
  have hG0 : ∀ α, (0 : RateIndependentDualJet M).CapGamma α = 0 := fun _ ↦ rfl
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [isRateIndependentDtPStationary_iff] at h
    obtain ⟨hy, hF, hP, hg, hr, hs, hp'⟩ := h
    have hy_eq : U.y = UBar.y x t := by
      ext i; have hi := hy i
      rw [hdiv0, neg_zero, zero_add, mul_eq_zero] at hi
      exact sub_eq_zero.mp (hi.resolve_left hay.ne')
    have hF_eq : U.F = UBar.F x t := by
      ext r s
      have hrs := hF r s
      simp only [hg0, hp0, hr0, hm0, zero_mul, mul_zero, Finset.sum_const_zero, neg_zero, sub_zero,
        add_zero, zero_add] at hrs
      have hpos := (shiftedPowerScale_pos haF hbF hp (UBar.F x t) U.F).ne'
      exact sub_eq_zero.mp ((mul_eq_zero.mp hrs).resolve_left hpos)
    have hP_eq : U.P = UBar.P x t := by
      ext r s
      have hrs := hP r s
      simp only [hg0, hdPi0, hpi0, hr0, hm0, zero_mul, mul_zero, Finset.sum_const_zero, neg_zero,
        sub_zero, add_zero, zero_add] at hrs
      have hpos := (shiftedPowerScale_pos haP hbP hp (UBar.P x t) U.P).ne'
      exact sub_eq_zero.mp ((mul_eq_zero.mp hrs).resolve_left hpos)
    have hg_eq : U.g = UBar.g x t := by
      ext μ
      have hμ := hg μ
      simp only [hr0, hm0, hdG0, hG0, zero_mul, mul_zero, add_zero, Finset.sum_const_zero,
        sub_zero, zero_add] at hμ
      have hpos := (shiftedPowerScale_pos hag hbg hp (UBar.g x t) U.g).ne'
      exact sub_eq_zero.mp ((mul_eq_zero.mp hμ).resolve_left hpos)
    have hr_eq : U.r = UBar.r x t := by
      ext α
      have hα := hr α
      simp only [hpi0, hm0, hn0, hG0, zero_mul, mul_zero, Finset.sum_const_zero, neg_zero,
        add_zero, sub_zero, zero_add] at hα
      exact sub_eq_zero.mp ((mul_eq_zero.mp hα).resolve_left har.ne')
    have hs_eq : U.s = UBar.s x t := by
      ext α
      have hα := hs α
      rw [hr0, mul_zero, zero_add, mul_eq_zero] at hα
      exact sub_eq_zero.mp (hα.resolve_left has.ne')
    have hp_eq : U.p = UBar.p x t := by
      ext α
      have hα := hp' α
      rw [hn0, mul_zero, zero_add, mul_eq_zero] at hα
      exact sub_eq_zero.mp (hα.resolve_left hap.ne')
    ext i j <;> simp [hy_eq, hF_eq, hP_eq, hg_eq, hr_eq, hs_eq, hp_eq]
  · subst h
    rw [isRateIndependentDtPStationary_iff]
    refine ⟨fun i ↦ ?_, fun r s ↦ ?_, fun r s ↦ ?_, fun μ ↦ ?_, fun α ↦ ?_, fun α ↦ ?_,
      fun α ↦ ?_⟩ <;>
      simp [RateIndependentPrimalField.atPoint_apply, hg0, hdPi0, hpi0, hdiv0, hp0, hr0, hm0,
        hn0, hdG0, hG0]

end DtPStationarity

end Papers.arxiv_2310_03201
