module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rossen Nenov, Dang-Khoa Nguyen, Peter
   Balazs, Radu Ioan Bot, "Accelerated Griffin-Lim algorithm: A fast and provably converging
   numerical method for phase retrieval", arXiv:2306.12504, https://arxiv.org/abs/2306.12504.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_12504.ObjectiveDescent
public import Papers.arxiv_2306_12504.SubdifferentialKL

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.MetricSpace.Sequences

/-!
# Iterate Convergence of AGLA and FGLA via the Kurdyka–Łojasiewicz Property

This module formalizes the regularized Lyapunov descent and subgradient estimates, finite-length
iterate convergence under the Kurdyka–Łojasiewicz property, the FGLA convergence specialization,
and projected iterate convergence of Nenov, Nguyen, Balazs, and Bot (`arXiv:2306.12504`, Section 5
and Appendix), together with an explicit non-stationary intended-domain non-vacuity witness.

## Main declarations

- **Regularized Lyapunov descent**: `regObjFun_agla_eq`, `regObjFun_agla_eq_of_eq`,
  `propFreg_descent_explicit`, `propFreg_descent`, `propFreg_descent_of_eq`,
  `propFreg_descent_norm_sq`.
- **Regularized subgradient estimates**: `propFreg_subgrad_witness`,
  `propFreg_subdiff_le_of_notMem`, `propFreg_subdiff_bound`.
- **Iterate convergence**: `agla_summable_delta`, `agla_zero_mem_limitingSubdiff_of_clusterPt`,
  `agla_thmConvIT`.
- **FGLA convergence**: `fgla_zero_mem_limitingSubdiff_of_clusterPt`, `fgla_summable_delta`,
  `fgla_thmConvIT`.
- **Projected iterate convergence**: `agla_proj_converges`.
- **Intended-domain non-vacuity witness**: `agla_intended_domain_nonvacuity`.

## Source correspondence

- Section 5 (`\ref{prop:Freg}`) and Appendix proof of Proposition `\ref{prop:Freg}`:
  `regObjFun_agla_eq`, `propFreg_descent_explicit`, `propFreg_descent`, `propFreg_descent_of_eq`,
  `propFreg_descent_norm_sq`, `propFreg_subgrad_witness`, `propFreg_subdiff_le_of_notMem`,
  `propFreg_subdiff_bound`.
- Section 5 (`\ref{thm:convIT}`): `agla_summable_delta`, `agla_thmConvIT`.
- Section 5 (FGLA Corollary, part (ii) critical-point claim and part (iii)):
  `fgla_zero_mem_limitingSubdiff_of_clusterPt`, `fgla_summable_delta`, `fgla_thmConvIT`.
- Section 5 (Corollary `\ref{thm:plot}`, part (ii)): `agla_proj_converges`.

## Formalization Notes

- Proposition `\ref{prop:Freg}` part (i) inherits the index shift from Theorem `\ref{thm:Main}`
  part (i): the step inequality between `n = 1` and `n = 0` can fail unless `c_0 = t_0 = d_0`
  and `c_0 ∈ C_1`; it holds unconditionally for all `n ≥ 1` (relating `n + 1` and `n`) and from
  `n = 0` under `c_0 = t_0`, `d_0 = t_0`, `c_0 ∈ coeffSubspace T`.
- In the Appendix proof of Proposition `\ref{prop:Freg}` part (ii), the identity
  `c_n - d_n = (α / (α - β)) (c_n - t_n)` divides by `α - β`; our proof avoids division by
  `α - β` via `agla_projC1_identity` and `norm_aglaC_sub_aglaD_succ`, so the estimate holds
  unconditionally including when `α = β`.
-/

@[expose] public section

open Filter Bornology
open scoped Topology InnerProductSpace

namespace Papers.arxiv_2306_12504

/-! ### Regularized Lyapunov descent (`prop:Freg` part (i)) -/

section RegularizedDescent

variable {L M : ℕ} (T : EuclideanSpace ℂ (Fin L) →ₗ[ℂ] EuclideanSpace ℂ (Fin M))
  (s : Fin M → ℝ) (α β γ : ℝ) (c₀ t₀ d₀ : EuclideanSpace ℂ (Fin M))

private noncomputable def aglaRegPt (n : ℕ) :
    WithLp 2 (EuclideanSpace ℝ (Fin M ⊕ Fin M) × EuclideanSpace ℝ (Fin M ⊕ Fin M)) :=
  WithLp.toLp 2 (complexToRealIso M (aglaC T s α β γ c₀ t₀ d₀ n),
    complexToRealIso M (aglaT T s α β γ c₀ t₀ d₀ n))

private noncomputable def aglaRegEnergy (K : ℝ) (n : ℕ) : ℝ :=
  (1 / 2 : ℝ) * (Metric.infDist (aglaC T s α β γ c₀ t₀ d₀ n) (magSet s) ^ 2 +
    K * aglaDelta T s α β γ c₀ t₀ d₀ n ^ 2)

private theorem regObjFun_agla_eq_of_mem (hα : α ≠ 0) (hs : ∀ i, 0 ≤ s i) (K : ℝ) {n : ℕ}
    (hcₙ : aglaC T s α β γ c₀ t₀ d₀ n ∈ coeffSubspace T)
    (hnorm : ‖aglaC T s α β γ c₀ t₀ d₀ n - aglaT T s α β γ c₀ t₀ d₀ n‖ =
      |α| * aglaDelta T s α β γ c₀ t₀ d₀ n) :
    regObjFun T s K α (aglaRegPt T s α β γ c₀ t₀ d₀ n) =
      (aglaRegEnergy T s α β γ c₀ t₀ d₀ K n : EReal) := by
  rw [regObjFun_def, aglaRegPt, WithLp.toLp_fst, WithLp.toLp_snd, realObjFun_complexToRealIso,
    objFun_apply_mem_coeffSubspace T hs hcₙ, ← infDist_magSet_eq_norm_abs_sub hs, ← map_sub,
    norm_complexToRealIso, hnorm, mul_pow, sq_abs, ← EReal.coe_add]
  congr 1
  simp only [aglaRegEnergy]
  field_simp

/-- Evaluation of `regObjFun T s K α` along `(c_n, t_n)` for all `n ≥ 1` when `α ≠ 0`. -/
theorem regObjFun_agla_eq (hα : α ≠ 0) (hs : ∀ i, 0 ≤ s i) (ht₀ : t₀ ∈ coeffSubspace T)
    (hd₀ : d₀ ∈ coeffSubspace T) (K : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    regObjFun T s K α
        (WithLp.toLp 2 (complexToRealIso M (aglaC T s α β γ c₀ t₀ d₀ n),
          complexToRealIso M (aglaT T s α β γ c₀ t₀ d₀ n))) =
      (((1 / 2 : ℝ) * (Metric.infDist (aglaC T s α β γ c₀ t₀ d₀ n) (magSet s) ^ 2 +
        K * aglaDelta T s α β γ c₀ t₀ d₀ n ^ 2) : ℝ) : EReal) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  exact regObjFun_agla_eq_of_mem T s α β γ c₀ t₀ d₀ hα hs K
    (aglaC_mem_coeffSubspace_succ T s α β γ ht₀ hd₀ m)
    (norm_aglaC_sub_aglaT_succ T s α β γ c₀ t₀ d₀ m)

/-- Evaluation of `regObjFun T s K α` along `(c_n, t_n)` for all `n : ℕ` when `c₀ = t₀`, `d₀ = t₀`,
and `c₀ ∈ coeffSubspace T`. -/
theorem regObjFun_agla_eq_of_eq (hα : α ≠ 0) (hs : ∀ i, 0 ≤ s i) (hc₀t₀ : c₀ = t₀)
    (hd₀t₀ : d₀ = t₀) (hc₀ : c₀ ∈ coeffSubspace T) (K : ℝ) (n : ℕ) :
    regObjFun T s K α
        (WithLp.toLp 2 (complexToRealIso M (aglaC T s α β γ c₀ t₀ d₀ n),
          complexToRealIso M (aglaT T s α β γ c₀ t₀ d₀ n))) =
      (((1 / 2 : ℝ) * (Metric.infDist (aglaC T s α β γ c₀ t₀ d₀ n) (magSet s) ^ 2 +
        K * aglaDelta T s α β γ c₀ t₀ d₀ n ^ 2) : ℝ) : EReal) := by
  cases n with
  | zero =>
    exact regObjFun_agla_eq_of_mem T s α β γ c₀ t₀ d₀ hα hs K hc₀ (by simp [hc₀t₀])
  | succ m =>
    exact regObjFun_agla_eq T s α β γ c₀ t₀ d₀ hα hs (hc₀t₀ ▸ hc₀) (hd₀t₀ ▸ hc₀t₀ ▸ hc₀) K
      (Nat.succ_le_succ (Nat.zero_le m))

/-- Explicit descent inequality for `regObjFun` with `κ₁ = (aglaK1 α β γ - aglaK2 α β γ) / 2`
for all `n ≥ 1`. -/
theorem propFreg_descent_explicit (hβγ : BetaGammaCond β γ) (hα : AlphaPosCond α β γ)
    (hs : ∀ i, 0 ≤ s i) (ht₀ : t₀ ∈ coeffSubspace T) (hd₀ : d₀ ∈ coeffSubspace T)
    {n : ℕ} (hn : 1 ≤ n) :
    regObjFun T s (aglaK2 α β γ) α
        (WithLp.toLp 2 (complexToRealIso M (aglaC T s α β γ c₀ t₀ d₀ (n + 1)),
          complexToRealIso M (aglaT T s α β γ c₀ t₀ d₀ (n + 1)))) +
      ((((aglaK1 α β γ - aglaK2 α β γ) / 2) *
        aglaDelta T s α β γ c₀ t₀ d₀ (n + 1) ^ 2 : ℝ) : EReal) ≤
    regObjFun T s (aglaK2 α β γ) α
      (WithLp.toLp 2 (complexToRealIso M (aglaC T s α β γ c₀ t₀ d₀ n),
        complexToRealIso M (aglaT T s α β γ c₀ t₀ d₀ n))) := by
  rw [regObjFun_agla_eq T s α β γ c₀ t₀ d₀ hα.1.ne' hs ht₀ hd₀ (aglaK2 α β γ)
      (hn.trans (Nat.le_succ n)),
    regObjFun_agla_eq T s α β γ c₀ t₀ d₀ hα.1.ne' hs ht₀ hd₀ (aglaK2 α β γ) hn,
    ← EReal.coe_add, EReal.coe_le_coe_iff]
  have hstep := agla_descent_step_explicit T s α β γ c₀ t₀ d₀ hβγ hα.alphaCond hs ht₀ hd₀ hn
  linarith

/-- Existential regularized Lyapunov descent for all `n ≥ 1`. -/
theorem propFreg_descent (hβγ : BetaGammaCond β γ) (hα : AlphaPosCond α β γ)
    (hs : ∀ i, 0 ≤ s i) (ht₀ : t₀ ∈ coeffSubspace T) (hd₀ : d₀ ∈ coeffSubspace T) :
    ∃ κ₁ : ℝ, 0 < κ₁ ∧ ∀ n : ℕ, 1 ≤ n →
      regObjFun T s (aglaK2 α β γ) α
          (WithLp.toLp 2 (complexToRealIso M (aglaC T s α β γ c₀ t₀ d₀ (n + 1)),
            complexToRealIso M (aglaT T s α β γ c₀ t₀ d₀ (n + 1)))) +
        ((κ₁ * aglaDelta T s α β γ c₀ t₀ d₀ (n + 1) ^ 2 : ℝ) : EReal) ≤
      regObjFun T s (aglaK2 α β γ) α
        (WithLp.toLp 2 (complexToRealIso M (aglaC T s α β γ c₀ t₀ d₀ n),
          complexToRealIso M (aglaT T s α β γ c₀ t₀ d₀ n))) := by
  have h12 : aglaK1 α β γ > aglaK2 α β γ := (aglaK1_gt_aglaK2_of_alphaPosCond hβγ hα).1
  refine ⟨(aglaK1 α β γ - aglaK2 α β γ) / 2, by linarith, fun n hn ↦ ?_⟩
  exact propFreg_descent_explicit T s α β γ c₀ t₀ d₀ hβγ hα hs ht₀ hd₀ hn

/-- Regularized Lyapunov descent for all `n : ℕ` when `c₀ = t₀`, `d₀ = t₀`, and
`c₀ ∈ coeffSubspace T`. -/
theorem propFreg_descent_of_eq (hβγ : BetaGammaCond β γ) (hα : AlphaPosCond α β γ)
    (hs : ∀ i, 0 ≤ s i) (hc₀t₀ : c₀ = t₀) (hd₀t₀ : d₀ = t₀) (hc₀ : c₀ ∈ coeffSubspace T) :
    ∃ κ₁ : ℝ, 0 < κ₁ ∧ ∀ n : ℕ,
      regObjFun T s (aglaK2 α β γ) α
          (WithLp.toLp 2 (complexToRealIso M (aglaC T s α β γ c₀ t₀ d₀ (n + 1)),
            complexToRealIso M (aglaT T s α β γ c₀ t₀ d₀ (n + 1)))) +
        ((κ₁ * aglaDelta T s α β γ c₀ t₀ d₀ (n + 1) ^ 2 : ℝ) : EReal) ≤
      regObjFun T s (aglaK2 α β γ) α
        (WithLp.toLp 2 (complexToRealIso M (aglaC T s α β γ c₀ t₀ d₀ n),
          complexToRealIso M (aglaT T s α β γ c₀ t₀ d₀ n))) := by
  have h12 : aglaK1 α β γ > aglaK2 α β γ := (aglaK1_gt_aglaK2_of_alphaPosCond hβγ hα).1
  refine ⟨(aglaK1 α β γ - aglaK2 α β γ) / 2, by linarith, fun n ↦ ?_⟩
  rw [regObjFun_agla_eq_of_eq T s α β γ c₀ t₀ d₀ hα.1.ne' hs hc₀t₀ hd₀t₀ hc₀
      (aglaK2 α β γ) (n + 1),
    regObjFun_agla_eq_of_eq T s α β γ c₀ t₀ d₀ hα.1.ne' hs hc₀t₀ hd₀t₀ hc₀
      (aglaK2 α β γ) n,
    ← EReal.coe_add, EReal.coe_le_coe_iff]
  have hstep :=
    agla_descent_step_explicit_of_eq T s α β γ c₀ t₀ d₀ hβγ hα.alphaCond hs hc₀t₀ hd₀t₀ hc₀ n
  linarith

/-- Regularized Lyapunov descent written in terms of `‖c_{n+1} - t_{n+1}‖²` with constant
`(aglaK1 α β γ - aglaK2 α β γ) / (2 * α ^ 2)`. -/
theorem propFreg_descent_norm_sq (hβγ : BetaGammaCond β γ) (hα : AlphaPosCond α β γ)
    (hs : ∀ i, 0 ≤ s i) (ht₀ : t₀ ∈ coeffSubspace T) (hd₀ : d₀ ∈ coeffSubspace T)
    {n : ℕ} (hn : 1 ≤ n) :
    regObjFun T s (aglaK2 α β γ) α
        (WithLp.toLp 2 (complexToRealIso M (aglaC T s α β γ c₀ t₀ d₀ (n + 1)),
          complexToRealIso M (aglaT T s α β γ c₀ t₀ d₀ (n + 1)))) +
      ((((aglaK1 α β γ - aglaK2 α β γ) / (2 * α ^ 2)) *
        ‖aglaC T s α β γ c₀ t₀ d₀ (n + 1) -
          aglaT T s α β γ c₀ t₀ d₀ (n + 1)‖ ^ 2 : ℝ) : EReal) ≤
    regObjFun T s (aglaK2 α β γ) α
      (WithLp.toLp 2 (complexToRealIso M (aglaC T s α β γ c₀ t₀ d₀ n),
        complexToRealIso M (aglaT T s α β γ c₀ t₀ d₀ n))) := by
  have hα_ne : α ≠ 0 := hα.1.ne'
  have hid :
      ((aglaK1 α β γ - aglaK2 α β γ) / (2 * α ^ 2)) *
          ‖aglaC T s α β γ c₀ t₀ d₀ (n + 1) - aglaT T s α β γ c₀ t₀ d₀ (n + 1)‖ ^ 2 =
        ((aglaK1 α β γ - aglaK2 α β γ) / 2) *
          aglaDelta T s α β γ c₀ t₀ d₀ (n + 1) ^ 2 := by
    rw [norm_aglaC_sub_aglaT_succ, mul_pow, sq_abs]
    field_simp
  rw [hid]
  exact propFreg_descent_explicit T s α β γ c₀ t₀ d₀ hβγ hα hs ht₀ hd₀ hn

end RegularizedDescent

/-! ### Regularized subgradient bounds (`prop:Freg` part (ii)) -/

section RegularizedSubdiff

variable {L M : ℕ} (T : EuclideanSpace ℂ (Fin L) →ₗ[ℂ] EuclideanSpace ℂ (Fin M))
  (s : Fin M → ℝ) (α β γ : ℝ) (c₀ t₀ d₀ : EuclideanSpace ℂ (Fin M))

private theorem reg_subgrad_complex_norm_le (hβγ : BetaGammaCond β γ) (hα : AlphaPosCond α β γ)
    {m : ℕ} :
    let n := m + 1
    let cₙ := aglaC T s α β γ c₀ t₀ d₀ n
    let tₙ := aglaT T s α β γ c₀ t₀ d₀ n
    let K₂ := aglaK2 α β γ
    ‖(cₙ - projC1 T (projC2 s cₙ)) + ((K₂ / α ^ 2 : ℝ) : ℂ) • (cₙ - tₙ)‖ +
        |K₂ / α ^ 2| * ‖tₙ - cₙ‖ ≤
      max (1 / γ) ((1 / γ) * α + |(γ - 1) / γ| * |α - β| + 2 * (K₂ / α)) *
        (aglaDelta T s α β γ c₀ t₀ d₀ (n + 1) + aglaDelta T s α β γ c₀ t₀ d₀ n) := by
  intro n cₙ tₙ K₂
  set tₙ₁ := aglaT T s α β γ c₀ t₀ d₀ (n + 1)
  set dₙ := aglaD T s α β γ c₀ t₀ d₀ n
  have hγ0 : 0 < γ := hβγ.1
  have hγ : γ ≠ 0 := hγ0.ne'
  have hα0 : 0 < α := hα.1
  have hK2 : 0 < K₂ := (aglaK1_gt_aglaK2_of_alphaPosCond hβγ hα).2
  have hcoeff : 1 / γ + (γ - 1) / γ = 1 := by
    field_simp
    ring
  have hdecomp :
      cₙ - projC1 T (projC2 s cₙ) =
        ((1 / γ : ℝ) : ℂ) • (tₙ - tₙ₁) + ((1 / γ : ℝ) : ℂ) • (cₙ - tₙ) +
          (((γ - 1) / γ : ℝ) : ℂ) • (cₙ - dₙ) := by
    rw [← agla_projC1_identity T s α β γ c₀ t₀ d₀ hγ n]
    have hc_id : ((1 / γ + (γ - 1) / γ : ℝ) : ℂ) • cₙ = cₙ := by
      rw [hcoeff, Complex.ofReal_one, one_smul]
    calc
      cₙ - (((1 / γ : ℝ) : ℂ) • tₙ₁ + (((γ - 1) / γ : ℝ) : ℂ) • dₙ)
        = ((1 / γ + (γ - 1) / γ : ℝ) : ℂ) • cₙ -
            (((1 / γ : ℝ) : ℂ) • tₙ₁ + (((γ - 1) / γ : ℝ) : ℂ) • dₙ) := by rw [hc_id]
      _ = ((1 / γ : ℝ) : ℂ) • (cₙ - tₙ₁) + (((γ - 1) / γ : ℝ) : ℂ) • (cₙ - dₙ) := by
          rw [Complex.ofReal_add, add_smul, smul_sub, smul_sub]
          abel
      _ = ((1 / γ : ℝ) : ℂ) • (tₙ - tₙ₁) + ((1 / γ : ℝ) : ℂ) • (cₙ - tₙ) +
            (((γ - 1) / γ : ℝ) : ℂ) • (cₙ - dₙ) := by
          rw [← smul_add]
          have hadd : tₙ - tₙ₁ + (cₙ - tₙ) = cₙ - tₙ₁ := by abel
          rw [hadd]
  have hΔ_next : ‖tₙ - tₙ₁‖ = aglaDelta T s α β γ c₀ t₀ d₀ (n + 1) := by
    rw [norm_sub_rev, ← aglaDelta_succ]
  have hct : ‖cₙ - tₙ‖ = α * aglaDelta T s α β γ c₀ t₀ d₀ n := by
    change ‖aglaC T s α β γ c₀ t₀ d₀ (m + 1) - aglaT T s α β γ c₀ t₀ d₀ (m + 1)‖ =
      α * aglaDelta T s α β γ c₀ t₀ d₀ (m + 1)
    rw [norm_aglaC_sub_aglaT_succ, abs_of_pos hα0]
  have hcd : ‖cₙ - dₙ‖ = |α - β| * aglaDelta T s α β γ c₀ t₀ d₀ n := by
    change ‖aglaC T s α β γ c₀ t₀ d₀ (m + 1) - aglaD T s α β γ c₀ t₀ d₀ (m + 1)‖ =
      |α - β| * aglaDelta T s α β γ c₀ t₀ d₀ (m + 1)
    exact norm_aglaC_sub_aglaD_succ T s α β γ c₀ t₀ d₀ m
  have h1 : ‖((1 / γ : ℝ) : ℂ) • (tₙ - tₙ₁)‖ =
      (1 / γ) * aglaDelta T s α β γ c₀ t₀ d₀ (n + 1) := by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (one_div_pos.2 hγ0), hΔ_next]
  have h2 : ‖((1 / γ : ℝ) : ℂ) • (cₙ - tₙ)‖ =
      (1 / γ) * α * aglaDelta T s α β γ c₀ t₀ d₀ n := by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (one_div_pos.2 hγ0), hct]
    ring
  have h3 : ‖(((γ - 1) / γ : ℝ) : ℂ) • (cₙ - dₙ)‖ =
      |(γ - 1) / γ| * |α - β| * aglaDelta T s α β γ c₀ t₀ d₀ n := by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, hcd]
    ring
  have h4 : ‖((K₂ / α ^ 2 : ℝ) : ℂ) • (cₙ - tₙ)‖ =
      (K₂ / α) * aglaDelta T s α β γ c₀ t₀ d₀ n := by
    have hK2α : 0 < K₂ / α ^ 2 := div_pos hK2 (sq_pos_of_pos hα0)
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hK2α, hct]
    field_simp
  have h5 : |K₂ / α ^ 2| * ‖tₙ - cₙ‖ = (K₂ / α) * aglaDelta T s α β γ c₀ t₀ d₀ n := by
    have hK2α : 0 < K₂ / α ^ 2 := div_pos hK2 (sq_pos_of_pos hα0)
    rw [abs_of_pos hK2α, norm_sub_rev, hct]
    field_simp
  have hnorm_sum :
      ‖(cₙ - projC1 T (projC2 s cₙ)) + ((K₂ / α ^ 2 : ℝ) : ℂ) • (cₙ - tₙ)‖ +
          |K₂ / α ^ 2| * ‖tₙ - cₙ‖ ≤
        (1 / γ) * aglaDelta T s α β γ c₀ t₀ d₀ (n + 1) +
          ((1 / γ) * α + |(γ - 1) / γ| * |α - β| + 2 * (K₂ / α)) *
            aglaDelta T s α β γ c₀ t₀ d₀ n := by
    rw [hdecomp]
    have htri1 :
        ‖((1 / γ : ℝ) : ℂ) • (tₙ - tₙ₁) + ((1 / γ : ℝ) : ℂ) • (cₙ - tₙ) +
            (((γ - 1) / γ : ℝ) : ℂ) • (cₙ - dₙ) + ((K₂ / α ^ 2 : ℝ) : ℂ) • (cₙ - tₙ)‖ ≤
          ‖((1 / γ : ℝ) : ℂ) • (tₙ - tₙ₁)‖ + ‖((1 / γ : ℝ) : ℂ) • (cₙ - tₙ)‖ +
            ‖(((γ - 1) / γ : ℝ) : ℂ) • (cₙ - dₙ)‖ + ‖((K₂ / α ^ 2 : ℝ) : ℂ) • (cₙ - tₙ)‖ := by
      have ha := norm_add_le
        (((1 / γ : ℝ) : ℂ) • (tₙ - tₙ₁) + ((1 / γ : ℝ) : ℂ) • (cₙ - tₙ) +
          (((γ - 1) / γ : ℝ) : ℂ) • (cₙ - dₙ))
        (((K₂ / α ^ 2 : ℝ) : ℂ) • (cₙ - tₙ))
      have hb := norm_add_le
        (((1 / γ : ℝ) : ℂ) • (tₙ - tₙ₁) + ((1 / γ : ℝ) : ℂ) • (cₙ - tₙ))
        ((((γ - 1) / γ : ℝ) : ℂ) • (cₙ - dₙ))
      have hc := norm_add_le
        (((1 / γ : ℝ) : ℂ) • (tₙ - tₙ₁))
        (((1 / γ : ℝ) : ℂ) • (cₙ - tₙ))
      linarith
    rw [h1, h2, h3, h4] at htri1
    linarith [h5]
  set κ₂ : ℝ := max (1 / γ) ((1 / γ) * α + |(γ - 1) / γ| * |α - β| + 2 * (K₂ / α))
  have hle1 : (1 / γ) * aglaDelta T s α β γ c₀ t₀ d₀ (n + 1) ≤
      κ₂ * aglaDelta T s α β γ c₀ t₀ d₀ (n + 1) :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) (aglaDelta_nonneg _ _ _ _ _ _ _ _ _)
  have hle2 : ((1 / γ) * α + |(γ - 1) / γ| * |α - β| + 2 * (K₂ / α)) *
      aglaDelta T s α β γ c₀ t₀ d₀ n ≤ κ₂ * aglaDelta T s α β γ c₀ t₀ d₀ n :=
    mul_le_mul_of_nonneg_right (le_max_right _ _) (aglaDelta_nonneg _ _ _ _ _ _ _ _ _)
  linarith

/-- Explicit limiting subgradient witness for `regObjFun T s (aglaK2 α β γ) α` at `(c_n, t_n)`
for any `n ≥ 1` with `c_n ∉ nonregSet s`, avoiding division by `α - β`. -/
theorem propFreg_subgrad_witness (hβγ : BetaGammaCond β γ) (hα : AlphaPosCond α β γ)
    (hs : ∀ i, 0 ≤ s i) (ht₀ : t₀ ∈ coeffSubspace T) (hd₀ : d₀ ∈ coeffSubspace T)
    {n : ℕ} (hn : 1 ≤ n) (hcₙ_reg : aglaC T s α β γ c₀ t₀ d₀ n ∉ nonregSet s) :
    let cₙ := aglaC T s α β γ c₀ t₀ d₀ n
    let tₙ := aglaT T s α β γ c₀ t₀ d₀ n
    let K₂ := aglaK2 α β γ
    let ξ := innerSL ℝ (WithLp.toLp 2
      (complexToRealIso M ((cₙ - projC1 T (projC2 s cₙ)) + ((K₂ / α ^ 2 : ℝ) : ℂ) • (cₙ - tₙ)),
        complexToRealIso M (((K₂ / α ^ 2 : ℝ) : ℂ) • (tₙ - cₙ))))
    ξ ∈ VariationalAnalysis.limitingSubdiff (regObjFun T s K₂ α)
        (WithLp.toLp 2 (complexToRealIso M cₙ, complexToRealIso M tₙ)) ∧
      ‖ξ‖ ≤ max (1 / γ) ((1 / γ) * α + |(γ - 1) / γ| * |α - β| + 2 * (K₂ / α)) *
        (aglaDelta T s α β γ c₀ t₀ d₀ (n + 1) + aglaDelta T s α β γ c₀ t₀ d₀ n) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  intro cₙ tₙ K₂ ξ
  have hcₙ_sub : cₙ ∈ coeffSubspace T := aglaC_mem_coeffSubspace_succ T s α β γ ht₀ hd₀ m
  have hy_sub : complexToRealIso M cₙ ∈ realCoeffSubspace T :=
    complexToRealIso_mem_realCoeffSubspace_iff.2 hcₙ_sub
  have hy_reg : complexToRealIso M cₙ ∉ realNonregSet s := by
    rw [complexToRealIso_mem_realNonregSet_iff]
    exact hcₙ_reg
  have hproj :
      realProjC1 T (realProjC2 s (complexToRealIso M cₙ)) =
        complexToRealIso M (projC1 T (projC2 s cₙ)) := by
    rw [realProjC2_apply, (complexToRealIso M).symm_apply_apply, complexToRealIso_projC1]
  have hfst :
      complexToRealIso M ((cₙ - projC1 T (projC2 s cₙ)) +
          ((K₂ / α ^ 2 : ℝ) : ℂ) • (cₙ - tₙ)) =
        (complexToRealIso M cₙ - realProjC1 T (realProjC2 s (complexToRealIso M cₙ))) +
          (K₂ / α ^ 2) • (complexToRealIso M cₙ - complexToRealIso M tₙ) := by
    rw [map_add, map_sub, hproj, complexToRealIso_real_smul, map_sub]
  have hsnd :
      complexToRealIso M (((K₂ / α ^ 2 : ℝ) : ℂ) • (tₙ - cₙ)) =
        (K₂ / α ^ 2) • (complexToRealIso M tₙ - complexToRealIso M cₙ) := by
    rw [complexToRealIso_real_smul, map_sub]
  refine ⟨?_, ?_⟩
  · dsimp only [ξ]
    rw [hfst, hsnd]
    exact regSubgrad_mem_limitingSubdiff hs K₂ α hy_sub hy_reg (complexToRealIso M tₙ)
  · have hnorm_le := norm_innerSL_toLp_prod_le
      (complexToRealIso M ((cₙ - projC1 T (projC2 s cₙ)) + ((K₂ / α ^ 2 : ℝ) : ℂ) • (cₙ - tₙ)))
      (complexToRealIso M (((K₂ / α ^ 2 : ℝ) : ℂ) • (tₙ - cₙ)))
    rw [norm_complexToRealIso, norm_complexToRealIso, norm_smul, Complex.norm_real,
      Real.norm_eq_abs] at hnorm_le
    exact hnorm_le.trans (reg_subgrad_complex_norm_le T s α β γ c₀ t₀ d₀ hβγ hα)

/-- Subgradient distance-to-zero estimate for `regObjFun` at `(c_n, t_n)` for any `n ≥ 1` with
`c_n ∉ nonregSet s`. -/
theorem propFreg_subdiff_le_of_notMem (hβγ : BetaGammaCond β γ) (hα : AlphaPosCond α β γ)
    (hs : ∀ i, 0 ≤ s i) (ht₀ : t₀ ∈ coeffSubspace T) (hd₀ : d₀ ∈ coeffSubspace T)
    {n : ℕ} (hn : 1 ≤ n) (hcₙ_reg : aglaC T s α β γ c₀ t₀ d₀ n ∉ nonregSet s) :
    Metric.infDist (0 : WithLp 2 (EuclideanSpace ℝ (Fin M ⊕ Fin M) ×
        EuclideanSpace ℝ (Fin M ⊕ Fin M)) →L[ℝ] ℝ)
        (VariationalAnalysis.limitingSubdiff (regObjFun T s (aglaK2 α β γ) α)
          (WithLp.toLp 2 (complexToRealIso M (aglaC T s α β γ c₀ t₀ d₀ n),
            complexToRealIso M (aglaT T s α β γ c₀ t₀ d₀ n)))) ≤
      max (1 / γ) ((1 / γ) * α + |(γ - 1) / γ| * |α - β| + 2 * (aglaK2 α β γ / α)) *
        (aglaDelta T s α β γ c₀ t₀ d₀ (n + 1) + aglaDelta T s α β γ c₀ t₀ d₀ n) := by
  obtain ⟨hmem, hnorm⟩ := propFreg_subgrad_witness T s α β γ c₀ t₀ d₀ hβγ hα hs ht₀ hd₀ hn hcₙ_reg
  exact (Metric.infDist_le_dist_of_mem hmem).trans (by rwa [dist_zero_left])

/-- Eventual regularized subgradient distance bound assuming `c_n ∈ nonregSet s` for at most
finitely many `n`. -/
theorem propFreg_subdiff_bound (hβγ : BetaGammaCond β γ) (hα : AlphaPosCond α β γ)
    (hs : ∀ i, 0 ≤ s i) (ht₀ : t₀ ∈ coeffSubspace T) (hd₀ : d₀ ∈ coeffSubspace T)
    (hD : {n : ℕ | aglaC T s α β γ c₀ t₀ d₀ n ∈ nonregSet s}.Finite) :
    ∃ m : ℕ, 1 ≤ m ∧ ∃ κ₂ : ℝ, 0 < κ₂ ∧ ∀ n : ℕ, m ≤ n →
      Metric.infDist (0 : WithLp 2 (EuclideanSpace ℝ (Fin M ⊕ Fin M) ×
          EuclideanSpace ℝ (Fin M ⊕ Fin M)) →L[ℝ] ℝ)
          (VariationalAnalysis.limitingSubdiff (regObjFun T s (aglaK2 α β γ) α)
            (WithLp.toLp 2 (complexToRealIso M (aglaC T s α β γ c₀ t₀ d₀ n),
              complexToRealIso M (aglaT T s α β γ c₀ t₀ d₀ n)))) ≤
        κ₂ * (aglaDelta T s α β γ c₀ t₀ d₀ (n + 1) + aglaDelta T s α β γ c₀ t₀ d₀ n) := by
  obtain ⟨N, hN⟩ := hD.bddAbove
  let κ₂ : ℝ := max (1 / γ) ((1 / γ) * α + |(γ - 1) / γ| * |α - β| + 2 * (aglaK2 α β γ / α))
  have hκ₂ : 0 < κ₂ := lt_of_lt_of_le (one_div_pos.2 hβγ.1) (le_max_left _ _)
  refine ⟨N + 1, Nat.le_add_left 1 N, κ₂, hκ₂, fun n hn ↦ ?_⟩
  have hnot : aglaC T s α β γ c₀ t₀ d₀ n ∉ nonregSet s := fun hmem ↦ by
    have hle : n ≤ N := hN hmem
    omega
  exact propFreg_subdiff_le_of_notMem T s α β γ c₀ t₀ d₀ hβγ hα hs ht₀ hd₀
    ((Nat.le_add_left 1 N).trans hn) hnot

end RegularizedSubdiff

/-! ### Finite-length iterate convergence (`thm:convIT`) -/

section IterateConvergence

variable {L M : ℕ} (T : EuclideanSpace ℂ (Fin L) →ₗ[ℂ] EuclideanSpace ℂ (Fin M))
  (s : Fin M → ℝ) (α β γ : ℝ) (c₀ t₀ d₀ : EuclideanSpace ℂ (Fin M))

private theorem isClosed_setOf_mapClusterPt {α' β' : Type*} [TopologicalSpace β']
    (f : Filter α') (u : α' → β') :
    IsClosed {x : β' | MapClusterPt x f u} := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro x hx
  rw [Set.mem_compl_iff, Set.mem_ofPred_eq, mapClusterPt_iff_frequently] at hx
  push Not at hx
  obtain ⟨U, hU, hfreq⟩ := hx
  obtain ⟨V, hVU, hVopen, hxV⟩ := mem_nhds_iff.1 hU
  refine mem_nhds_iff.2 ⟨V, fun y hyV ↦ ?_, hVopen, hxV⟩
  rw [Set.mem_compl_iff, Set.mem_ofPred_eq, mapClusterPt_iff_frequently]
  intro hcl
  exact (hcl V (hVopen.mem_nhds hyV)).mono (fun _ ha ↦ hVU ha) |>.and_eventually hfreq |>.exists
    |> fun ⟨_, ha, hna⟩ ↦ hna ha

private theorem tendsto_infDist_clusterPt_zero {X : Type*} [MetricSpace X] [ProperSpace X]
    {w : ℕ → X} (hbdd : IsBounded (Set.range w)) :
    Tendsto (fun n : ℕ ↦ Metric.infDist (w n) {x : X | MapClusterPt x atTop w}) atTop (𝓝 0) := by
  let Ω : Set X := {x : X | MapClusterPt x atTop w}
  by_contra hnot
  rw [Metric.tendsto_atTop] at hnot
  push Not at hnot
  obtain ⟨ε, hε, hfreq⟩ := hnot
  have hfreq' : ∃ᶠ n in atTop, ε ≤ Metric.infDist (w n) Ω :=
    frequently_atTop.2 fun N ↦ by
      obtain ⟨n, hn, hdist⟩ := hfreq N
      rw [Real.dist_eq, sub_zero, abs_of_nonneg Metric.infDist_nonneg] at hdist
      exact ⟨n, hn, hdist⟩
  obtain ⟨σ, hσ, hσ_ge⟩ := extraction_of_frequently_atTop hfreq'
  have hbdd_sub : IsBounded (Set.range (w ∘ σ)) :=
    hbdd.subset (Set.range_comp_subset_range _ _)
  obtain ⟨u, -, τ, hτ, hu⟩ := tendsto_subseq_of_bounded hbdd_sub Set.mem_range_self
  have huΩ : u ∈ Ω :=
    ClusterPt.mono hu.mapClusterPt (Filter.map_mono (hσ.comp hτ).tendsto_atTop)
  have hdist_tend : Tendsto (fun j ↦ dist (w (σ (τ j))) u) atTop (𝓝 0) :=
    tendsto_iff_dist_tendsto_zero.1 hu
  obtain ⟨J, hJ⟩ := Metric.tendsto_atTop.1 hdist_tend ε hε
  have hlt : Metric.infDist (w (σ (τ J))) Ω < ε := by
    calc Metric.infDist (w (σ (τ J))) Ω
        ≤ dist (w (σ (τ J))) u := Metric.infDist_le_dist_of_mem huΩ
      _ < ε := by simpa [Real.dist_eq, abs_of_nonneg dist_nonneg] using hJ J le_rfl
  linarith [hσ_ge (τ J)]

private theorem isBounded_range_aglaRegPt (hβγ : BetaGammaCond β γ) (hα : AlphaCond α β γ)
    (hs : ∀ i, 0 ≤ s i) (ht₀ : t₀ ∈ coeffSubspace T) (hd₀ : d₀ ∈ coeffSubspace T) :
    IsBounded (Set.range (aglaRegPt T s α β γ c₀ t₀ d₀)) := by
  obtain ⟨Rc, hRc⟩ :=
    (isBounded_range_aglaC T s α β γ c₀ t₀ d₀ hβγ hα hs ht₀ hd₀).exists_norm_le
  obtain ⟨Rt, hRt⟩ :=
    (isBounded_range_aglaT T s α β γ c₀ t₀ d₀ hβγ hα hs ht₀ hd₀).exists_norm_le
  refine (Metric.isBounded_iff_subset_closedBall 0).2 ⟨Rc + Rt, ?_⟩
  rintro _ ⟨n, rfl⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  have hsplit :
      aglaRegPt T s α β γ c₀ t₀ d₀ n =
        WithLp.toLp 2 (complexToRealIso M (aglaC T s α β γ c₀ t₀ d₀ n), 0) +
          WithLp.toLp 2 (0, complexToRealIso M (aglaT T s α β γ c₀ t₀ d₀ n)) := by
    apply (WithLp.equiv 2
      (EuclideanSpace ℝ (Fin M ⊕ Fin M) × EuclideanSpace ℝ (Fin M ⊕ Fin M))).injective
    apply Prod.ext <;> simp [aglaRegPt]
  calc ‖aglaRegPt T s α β γ c₀ t₀ d₀ n‖
      = ‖WithLp.toLp 2 (complexToRealIso M (aglaC T s α β γ c₀ t₀ d₀ n), 0) +
          WithLp.toLp 2 (0, complexToRealIso M (aglaT T s α β γ c₀ t₀ d₀ n))‖ := by rw [hsplit]
    _ ≤ ‖WithLp.toLp 2 (complexToRealIso M (aglaC T s α β γ c₀ t₀ d₀ n),
          (0 : EuclideanSpace ℝ (Fin M ⊕ Fin M)))‖ +
          ‖WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin M ⊕ Fin M)),
            complexToRealIso M (aglaT T s α β γ c₀ t₀ d₀ n))‖ := norm_add_le _ _
    _ = ‖aglaC T s α β γ c₀ t₀ d₀ n‖ + ‖aglaT T s α β γ c₀ t₀ d₀ n‖ := by
        rw [WithLp.norm_toLp_fst, WithLp.norm_toLp_snd, norm_complexToRealIso,
          norm_complexToRealIso]
    _ ≤ Rc + Rt := add_le_add (hRc _ ⟨n, rfl⟩) (hRt _ ⟨n, rfl⟩)

private theorem agla_clusterPt_reg_eq_and_kl (hβγ : BetaGammaCond β γ) (hα : AlphaPosCond α β γ)
    (hs : ∀ i, 0 ≤ s i) (ht₀ : t₀ ∈ coeffSubspace T) (hd₀ : d₀ ∈ coeffSubspace T)
    {F_star : ℝ}
    (hE_tend : Tendsto (aglaRegEnergy T s α β γ c₀ t₀ d₀ (aglaK2 α β γ)) atTop (𝓝 F_star))
    {u : WithLp 2 (EuclideanSpace ℝ (Fin M ⊕ Fin M) × EuclideanSpace ℝ (Fin M ⊕ Fin M))}
    (hu : MapClusterPt u atTop (aglaRegPt T s α β γ c₀ t₀ d₀)) :
    regObjFun T s (aglaK2 α β γ) α u = (F_star : EReal) ∧
      VariationalAnalysis.HasLocalSubdiffKLAt (regObjFun T s (aglaK2 α β γ) α) u := by
  obtain ⟨σ, hσ, hlim⟩ := hu.tendsto_subseq
  let E := EuclideanSpace ℝ (Fin M ⊕ Fin M)
  have hfst : Tendsto (fun k ↦ complexToRealIso M (aglaC T s α β γ c₀ t₀ d₀ (σ k)))
      atTop (𝓝 u.fst) :=
    ((WithLp.fstL 2 ℝ E E).continuous.tendsto u).comp hlim
  have hsnd : Tendsto (fun k ↦ complexToRealIso M (aglaT T s α β γ c₀ t₀ d₀ (σ k)))
      atTop (𝓝 u.snd) :=
    ((WithLp.sndL 2 ℝ E E).continuous.tendsto u).comp hlim
  have hdiff_c : Tendsto (fun k ↦ aglaC T s α β γ c₀ t₀ d₀ (σ k) - aglaT T s α β γ c₀ t₀ d₀ (σ k))
      atTop (𝓝 0) :=
    (tendsto_aglaC_sub_aglaT_zero T s α β γ c₀ t₀ d₀ hβγ hα.alphaCond hs ht₀ hd₀).comp
      hσ.tendsto_atTop
  have hdiff_r :
      Tendsto (fun k ↦ complexToRealIso M (aglaC T s α β γ c₀ t₀ d₀ (σ k)) -
          complexToRealIso M (aglaT T s α β γ c₀ t₀ d₀ (σ k))) atTop (𝓝 0) := by
    have h0 := ((complexToRealIso M).continuous.tendsto 0).comp hdiff_c
    rw [map_zero] at h0
    exact h0.congr fun k ↦ map_sub (complexToRealIso M) _ _
  have hu_eq : u.fst = u.snd :=
    sub_eq_zero.1 (tendsto_nhds_unique (hfst.sub hsnd) hdiff_r)
  let cstar : EuclideanSpace ℂ (Fin M) := (complexToRealIso M).symm u.fst
  have hc_sub : Tendsto (fun k ↦ aglaC T s α β γ c₀ t₀ d₀ (σ k)) atTop (𝓝 cstar) := by
    have h0 := ((complexToRealIso M).symm.continuous.tendsto u.fst).comp hfst
    exact h0.congr fun k ↦ (complexToRealIso M).symm_apply_apply _
  have hcstar_sub : cstar ∈ coeffSubspace T :=
    agla_clusterPt_mem_coeffSubspace_of_subseq T s α β γ c₀ t₀ d₀ ht₀ hd₀ hσ hc_sub
  have hufst_sub : u.fst ∈ realCoeffSubspace T := by
    simpa [cstar] using complexToRealIso_mem_realCoeffSubspace_iff.2 hcstar_sub
  have hkl : VariationalAnalysis.HasLocalSubdiffKLAt (regObjFun T s (aglaK2 α β γ) α) u :=
    hasLocalSubdiffKLAt_regObjFun_of_mem T s (aglaK2 α β γ) α hufst_sub
  have hval_u : regObjFun T s (aglaK2 α β γ) α u =
      (((1 / 2 : ℝ) * Metric.infDist cstar (magSet s) ^ 2 : ℝ) : EReal) := by
    have hsub0 : u.fst - u.snd = 0 := sub_eq_zero.2 hu_eq
    have hufst_eq : u.fst = complexToRealIso M cstar :=
      ((complexToRealIso M).apply_symm_apply u.fst).symm
    rw [regObjFun_def, hsub0, norm_zero, zero_pow two_ne_zero, mul_zero,
      EReal.coe_zero, add_zero, hufst_eq, realObjFun_complexToRealIso,
      objFun_apply_mem_coeffSubspace T hs hcstar_sub, infDist_magSet_eq_norm_abs_sub hs cstar]
  have hE_sub : Tendsto (fun k ↦ aglaRegEnergy T s α β γ c₀ t₀ d₀ (aglaK2 α β γ) (σ k))
      atTop (𝓝 ((1 / 2 : ℝ) * Metric.infDist cstar (magSet s) ^ 2)) := by
    have hdist : Tendsto (fun k ↦ Metric.infDist (aglaC T s α β γ c₀ t₀ d₀ (σ k)) (magSet s) ^ 2)
        atTop (𝓝 (Metric.infDist cstar (magSet s) ^ 2)) :=
      (((Metric.continuous_infDist_pt (magSet s)).pow 2).tendsto cstar).comp hc_sub
    have hdelta : Tendsto (fun k ↦ aglaDelta T s α β γ c₀ t₀ d₀ (σ k) ^ 2) atTop (𝓝 0) := by
      have hsq := ((tendsto_aglaDelta_zero T s α β γ c₀ t₀ d₀ hβγ hα.alphaCond hs ht₀ hd₀).comp
        hσ.tendsto_atTop).pow 2
      rw [zero_pow two_ne_zero] at hsq
      exact hsq
    have hlim' := (hdist.add (hdelta.const_mul (aglaK2 α β γ))).const_mul (1 / 2 : ℝ)
    simpa only [aglaRegEnergy, mul_zero, add_zero] using hlim'
  have hF_eq : (1 / 2 : ℝ) * Metric.infDist cstar (magSet s) ^ 2 = F_star :=
    tendsto_nhds_unique hE_sub (hE_tend.comp hσ.tendsto_atTop)
  rw [hval_u, hF_eq]
  exact ⟨rfl, hkl⟩

private theorem summable_aglaDelta_case2 (hβγ : BetaGammaCond β γ) (hα : AlphaPosCond α β γ)
    (hs : ∀ i, 0 ≤ s i) (ht₀ : t₀ ∈ coeffSubspace T) (hd₀ : d₀ ∈ coeffSubspace T)
    (hD : {n : ℕ | aglaC T s α β γ c₀ t₀ d₀ n ∈ nonregSet s}.Finite)
    {F_star : ℝ}
    (hE_tend : Tendsto (aglaRegEnergy T s α β γ c₀ t₀ d₀ (aglaK2 α β γ)) atTop (𝓝 F_star))
    (hE_gt : ∀ n : ℕ, 1 ≤ n →
      F_star < aglaRegEnergy T s α β γ c₀ t₀ d₀ (aglaK2 α β γ) n) :
    Summable (aglaDelta T s α β γ c₀ t₀ d₀) := by
  let E := EuclideanSpace ℝ (Fin M ⊕ Fin M)
  let W := WithLp 2 (E × E)
  let w : ℕ → W := aglaRegPt T s α β γ c₀ t₀ d₀
  let Ω : Set W := {u : W | MapClusterPt u atTop w}
  have hbdd : IsBounded (Set.range w) :=
    isBounded_range_aglaRegPt T s α β γ c₀ t₀ d₀ hβγ hα.alphaCond hs ht₀ hd₀
  have hΩ_ne : Ω.Nonempty := by
    obtain ⟨u, -, σ, hσ, hlim⟩ := tendsto_subseq_of_bounded hbdd Set.mem_range_self
    exact ⟨u, ClusterPt.mono hlim.mapClusterPt (Filter.map_mono hσ.tendsto_atTop)⟩
  have hΩ_comp : IsCompact Ω := by
    refine Metric.isCompact_of_isClosed_isBounded (isClosed_setOf_mapClusterPt atTop w) ?_
    obtain ⟨R, hR⟩ := hbdd.exists_norm_le
    refine (Metric.isBounded_iff_subset_closedBall 0).2 ⟨R, fun u hu ↦ ?_⟩
    obtain ⟨σ, hσ, hlim⟩ := hu.tendsto_subseq
    rw [Metric.mem_closedBall, dist_zero_right]
    exact le_of_tendsto (hlim.norm) (Eventually.of_forall fun k ↦ hR _ ⟨σ k, rfl⟩)
  have hΩ_prop : ∀ u ∈ Ω, regObjFun T s (aglaK2 α β γ) α u = (F_star : EReal) := fun u hu ↦
    (agla_clusterPt_reg_eq_and_kl T s α β γ c₀ t₀ d₀ hβγ hα hs ht₀ hd₀ hE_tend hu).1
  have hΩ_kl : ∀ u ∈ Ω,
      VariationalAnalysis.HasLocalSubdiffKLAt (regObjFun T s (aglaK2 α β γ) α) u :=
    fun u hu ↦ (agla_clusterPt_reg_eq_and_kl T s α β γ c₀ t₀ d₀ hβγ hα hs ht₀ hd₀ hE_tend hu).2
  obtain ⟨ε, hε, η, ψ, hdes, hKL⟩ :=
    VariationalAnalysis.exists_uniform_subdiffKL_of_isCompact hΩ_comp hΩ_ne hΩ_prop hΩ_kl
  obtain ⟨N₀, hN₀⟩ := hD.bddAbove
  have hdist_tend : Tendsto (fun n : ℕ ↦ Metric.infDist (w n) Ω) atTop (𝓝 0) :=
    tendsto_infDist_clusterPt_zero hbdd
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.1 hdist_tend ε hε
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.1
    (hE_tend.eventually (Iio_mem_nhds (lt_add_of_pos_right F_star hdes.eta_pos)))
  let n₁ : ℕ := max (N₀ + 1) (max N₁ N₂)
  have hn₁_pos : 1 ≤ n₁ := (Nat.le_add_left 1 N₀).trans (le_max_left _ _)
  let K₂ : ℝ := aglaK2 α β γ
  let κ₁ : ℝ := (aglaK1 α β γ - K₂) / 2
  let κ₂ : ℝ := max (1 / γ) ((1 / γ) * α + |(γ - 1) / γ| * |α - β| + 2 * (K₂ / α))
  have h12 : aglaK1 α β γ > K₂ := (aglaK1_gt_aglaK2_of_alphaPosCond hβγ hα).1
  have hκ₁_pos : 0 < κ₁ := by
    dsimp [κ₁]
    linarith
  have hκ₂_pos : 0 < κ₂ := lt_of_lt_of_le (one_div_pos.2 hβγ.1) (le_max_left _ _)
  have hstep_ineq : ∀ n ≥ n₁,
      2 * aglaDelta T s α β γ c₀ t₀ d₀ (n + 1) - aglaDelta T s α β γ c₀ t₀ d₀ n ≤
        (9 * κ₂ / (4 * κ₁)) *
          (ψ (aglaRegEnergy T s α β γ c₀ t₀ d₀ K₂ n - F_star) -
            ψ (aglaRegEnergy T s α β γ c₀ t₀ d₀ K₂ (n + 1) - F_star)) := by
    intro n hn
    have hn_pos : 1 ≤ n := hn₁_pos.trans hn
    have hn_N₀ : N₀ + 1 ≤ n := (le_max_left _ _).trans hn
    have hn_N₁ : N₁ ≤ n := ((le_max_left _ _).trans (le_max_right _ _)).trans hn
    have hn_N₂ : N₂ ≤ n := ((le_max_right _ _).trans (le_max_right _ _)).trans hn
    have hcₙ_reg : aglaC T s α β γ c₀ t₀ d₀ n ∉ nonregSet s := fun hmem ↦ by
      have hle := hN₀ hmem
      omega
    have hw_dist : Metric.infDist (w n) Ω < ε := by
      simpa [Real.dist_eq, abs_of_nonneg Metric.infDist_nonneg] using hN₁ n hn_N₁
    have hval_n : regObjFun T s K₂ α (w n) =
        (aglaRegEnergy T s α β γ c₀ t₀ d₀ K₂ n : EReal) :=
      regObjFun_agla_eq T s α β γ c₀ t₀ d₀ hα.1.ne' hs ht₀ hd₀ K₂ hn_pos
    have ha_pos : 0 < aglaRegEnergy T s α β γ c₀ t₀ d₀ K₂ (n + 1) - F_star :=
      sub_pos.2 (hE_gt (n + 1) (hn_pos.trans (Nat.le_succ n)))
    have hb_pos : 0 < aglaRegEnergy T s α β γ c₀ t₀ d₀ K₂ n - F_star :=
      sub_pos.2 (hE_gt n hn_pos)
    have hb_lt : aglaRegEnergy T s α β γ c₀ t₀ d₀ K₂ n - F_star < η := by
      have hlt : aglaRegEnergy T s α β γ c₀ t₀ d₀ K₂ n < F_star + η := hN₂ n hn_N₂
      linarith
    have hdiff_ge :
        κ₁ * aglaDelta T s α β γ c₀ t₀ d₀ (n + 1) ^ 2 ≤
          (aglaRegEnergy T s α β γ c₀ t₀ d₀ K₂ n - F_star) -
            (aglaRegEnergy T s α β γ c₀ t₀ d₀ K₂ (n + 1) - F_star) := by
      have hdesc := agla_descent_step_explicit T s α β γ c₀ t₀ d₀ hβγ hα.alphaCond hs ht₀ hd₀ hn_pos
      simp only [aglaRegEnergy, κ₁, K₂]
      linarith
    have hab : aglaRegEnergy T s α β γ c₀ t₀ d₀ K₂ (n + 1) - F_star ≤
        aglaRegEnergy T s α β γ c₀ t₀ d₀ K₂ n - F_star := by
      have hΔ : 0 ≤ κ₁ * aglaDelta T s α β γ c₀ t₀ d₀ (n + 1) ^ 2 :=
        mul_nonneg hκ₁_pos.le (sq_nonneg _)
      linarith [hdiff_ge, hΔ]
    have hkl_n : 1 ≤ deriv ψ (aglaRegEnergy T s α β γ c₀ t₀ d₀ K₂ n - F_star) *
        (κ₂ * (aglaDelta T s α β γ c₀ t₀ d₀ (n + 1) + aglaDelta T s α β γ c₀ t₀ d₀ n)) := by
      obtain ⟨hξ_mem, hξ_norm⟩ :=
        propFreg_subgrad_witness T s α β γ c₀ t₀ d₀ hβγ hα hs ht₀ hd₀ hn_pos hcₙ_reg
      have hmem_Ioo : (regObjFun T s K₂ α (w n)).toReal ∈ Set.Ioo F_star (F_star + η) := by
        rw [hval_n, EReal.toReal_coe]
        exact ⟨hE_gt n hn_pos, hN₂ n hn_N₂⟩
      have h1 := hKL (w n) hw_dist (hval_n ▸ EReal.coe_ne_bot _)
        (hval_n ▸ EReal.coe_ne_top _) hmem_Ioo _ hξ_mem
      rw [hval_n, EReal.toReal_coe] at h1
      have hd_pos : 0 < deriv ψ (aglaRegEnergy T s α β γ c₀ t₀ d₀ K₂ n - F_star) :=
        hdes.deriv_pos ⟨hb_pos, hb_lt⟩
      exact h1.trans (mul_le_mul_of_nonneg_left hξ_norm hd_pos.le)
    have hconc :
        deriv ψ (aglaRegEnergy T s α β γ c₀ t₀ d₀ K₂ n - F_star) *
            ((aglaRegEnergy T s α β γ c₀ t₀ d₀ K₂ n - F_star) -
              (aglaRegEnergy T s α β γ c₀ t₀ d₀ K₂ (n + 1) - F_star)) ≤
          ψ (aglaRegEnergy T s α β γ c₀ t₀ d₀ K₂ n - F_star) -
            ψ (aglaRegEnergy T s α β γ c₀ t₀ d₀ K₂ (n + 1) - F_star) :=
      hdes.mul_sub_le_sub ha_pos.le hab hb_lt hb_pos
    have hd_pos : 0 < deriv ψ (aglaRegEnergy T s α β γ c₀ t₀ d₀ K₂ n - F_star) :=
      hdes.deriv_pos ⟨hb_pos, hb_lt⟩
    have hconc2 :
        deriv ψ (aglaRegEnergy T s α β γ c₀ t₀ d₀ K₂ n - F_star) *
            (κ₁ * aglaDelta T s α β γ c₀ t₀ d₀ (n + 1) ^ 2) ≤
          ψ (aglaRegEnergy T s α β γ c₀ t₀ d₀ K₂ n - F_star) -
            ψ (aglaRegEnergy T s α β γ c₀ t₀ d₀ K₂ (n + 1) - F_star) :=
      (mul_le_mul_of_nonneg_left hdiff_ge hd_pos.le).trans hconc
    have hprod_ge :
        κ₁ * aglaDelta T s α β γ c₀ t₀ d₀ (n + 1) ^ 2 ≤
          κ₂ * (aglaDelta T s α β γ c₀ t₀ d₀ (n + 1) + aglaDelta T s α β γ c₀ t₀ d₀ n) *
            (ψ (aglaRegEnergy T s α β γ c₀ t₀ d₀ K₂ n - F_star) -
              ψ (aglaRegEnergy T s α β γ c₀ t₀ d₀ K₂ (n + 1) - F_star)) := by
      calc κ₁ * aglaDelta T s α β γ c₀ t₀ d₀ (n + 1) ^ 2
          = 1 * (κ₁ * aglaDelta T s α β γ c₀ t₀ d₀ (n + 1) ^ 2) := (one_mul _).symm
        _ ≤ deriv ψ (aglaRegEnergy T s α β γ c₀ t₀ d₀ K₂ n - F_star) *
              (κ₂ * (aglaDelta T s α β γ c₀ t₀ d₀ (n + 1) + aglaDelta T s α β γ c₀ t₀ d₀ n)) *
              (κ₁ * aglaDelta T s α β γ c₀ t₀ d₀ (n + 1) ^ 2) :=
            mul_le_mul_of_nonneg_right hkl_n (mul_nonneg hκ₁_pos.le (sq_nonneg _))
        _ = κ₂ * (aglaDelta T s α β γ c₀ t₀ d₀ (n + 1) + aglaDelta T s α β γ c₀ t₀ d₀ n) *
              (deriv ψ (aglaRegEnergy T s α β γ c₀ t₀ d₀ K₂ n - F_star) *
                (κ₁ * aglaDelta T s α β γ c₀ t₀ d₀ (n + 1) ^ 2)) := by ring
        _ ≤ κ₂ * (aglaDelta T s α β γ c₀ t₀ d₀ (n + 1) + aglaDelta T s α β γ c₀ t₀ d₀ n) *
              (ψ (aglaRegEnergy T s α β γ c₀ t₀ d₀ K₂ n - F_star) -
                ψ (aglaRegEnergy T s α β γ c₀ t₀ d₀ K₂ (n + 1) - F_star)) :=
            mul_le_mul_of_nonneg_left hconc2
              (mul_nonneg hκ₂_pos.le (add_nonneg (aglaDelta_nonneg _ _ _ _ _ _ _ _ _)
                (aglaDelta_nonneg _ _ _ _ _ _ _ _ _)))
    let A : ℝ := (κ₂ / κ₁) *
      (ψ (aglaRegEnergy T s α β γ c₀ t₀ d₀ K₂ n - F_star) -
        ψ (aglaRegEnergy T s α β γ c₀ t₀ d₀ K₂ (n + 1) - F_star))
    let B : ℝ := aglaDelta T s α β γ c₀ t₀ d₀ n
    let C : ℝ := aglaDelta T s α β γ c₀ t₀ d₀ (n + 1)
    have hψ_diff_nonneg :
        0 ≤ ψ (aglaRegEnergy T s α β γ c₀ t₀ d₀ K₂ n - F_star) -
          ψ (aglaRegEnergy T s α β γ c₀ t₀ d₀ K₂ (n + 1) - F_star) :=
      (mul_nonneg hd_pos.le (sub_nonneg.2 hab)).trans hconc
    have hA_nonneg : 0 ≤ A := mul_nonneg (div_nonneg hκ₂_pos.le hκ₁_pos.le) hψ_diff_nonneg
    have hB_nonneg : 0 ≤ B := aglaDelta_nonneg _ _ _ _ _ _ _ _ _
    have hC_nonneg : 0 ≤ C := aglaDelta_nonneg _ _ _ _ _ _ _ _ _
    have hABC_ge : A ≥ C ^ 2 / (B + C) := by
      by_cases hBC : B + C = 0
      · have hC0 : C = 0 := by linarith
        simpa [hBC, hC0] using hA_nonneg
      · have hBC_pos : 0 < B + C := lt_of_le_of_ne (add_nonneg hB_nonneg hC_nonneg) (Ne.symm hBC)
        rw [ge_iff_le, div_le_iff₀ hBC_pos]
        have hmul : C ^ 2 ≤ (B + C) * A := by
          have hdiv := (le_div_iff₀ hκ₁_pos).2 (by linarith [hprod_ge] : C ^ 2 * κ₁ ≤
            κ₂ * (C + B) * (ψ (aglaRegEnergy T s α β γ c₀ t₀ d₀ K₂ n - F_star) -
              ψ (aglaRegEnergy T s α β γ c₀ t₀ d₀ K₂ (n + 1) - F_star)))
          dsimp [A, B, C]
          have heq : (B + C) * ((κ₂ / κ₁) *
              (ψ (aglaRegEnergy T s α β γ c₀ t₀ d₀ K₂ n - F_star) -
                ψ (aglaRegEnergy T s α β γ c₀ t₀ d₀ K₂ (n + 1) - F_star))) =
            κ₂ * (C + B) * (ψ (aglaRegEnergy T s α β γ c₀ t₀ d₀ K₂ n - F_star) -
              ψ (aglaRegEnergy T s α β γ c₀ t₀ d₀ K₂ (n + 1) - F_star)) / κ₁ := by
            field_simp
            ring
          linarith [hdiv, heq]
        simpa [mul_comm] using hmul
    have hlem := lem_ABC_of_nonneg hA_nonneg hB_nonneg hC_nonneg hABC_ge
    have heq9 : (9 : ℝ) / 4 * A = (9 * κ₂ / (4 * κ₁)) *
        (ψ (aglaRegEnergy T s α β γ c₀ t₀ d₀ K₂ n - F_star) -
          ψ (aglaRegEnergy T s α β γ c₀ t₀ d₀ K₂ (n + 1) - F_star)) := by
      dsimp [A]
      field_simp
    linarith [hlem, heq9]
  let c : ℝ := 9 * κ₂ / (4 * κ₁)
  let Φ : ℕ → ℝ := fun k ↦ ψ (aglaRegEnergy T s α β γ c₀ t₀ d₀ K₂ (k + n₁) - F_star)
  have hsum_shift : Summable (fun k : ℕ ↦ aglaDelta T s α β γ c₀ t₀ d₀ (k + (n₁ + 1))) := by
    refine summable_of_sum_range_le (c := c * Φ 0 + aglaDelta T s α β γ c₀ t₀ d₀ n₁)
      (fun _ ↦ aglaDelta_nonneg _ _ _ _ _ _ _ _ _) fun N ↦ ?_
    have hterm : ∀ k : ℕ,
        aglaDelta T s α β γ c₀ t₀ d₀ (k + (n₁ + 1)) ≤
          c * (Φ k - Φ (k + 1)) +
            (aglaDelta T s α β γ c₀ t₀ d₀ (k + n₁) -
              aglaDelta T s α β γ c₀ t₀ d₀ (k + 1 + n₁)) := fun k ↦ by
      have hi := hstep_ineq (k + n₁) (Nat.le_add_left n₁ k)
      have hk1 : k + n₁ + 1 = k + (n₁ + 1) := by omega
      have hk2 : k + 1 + n₁ = k + (n₁ + 1) := by omega
      dsimp [c, Φ]
      rw [hk1] at hi
      rw [hk2]
      linarith
    have hΦ_nonneg : 0 ≤ Φ N := by
      have hN_pos : 1 ≤ N + n₁ := hn₁_pos.trans (Nat.le_add_left n₁ N)
      have hN_N₂ : N₂ ≤ N + n₁ :=
        ((le_max_right _ _).trans (le_max_right _ _)).trans (Nat.le_add_left n₁ N)
      exact hdes.nonneg ⟨(sub_pos.2 (hE_gt (N + n₁) hN_pos)).le, by linarith [hN₂ (N + n₁) hN_N₂]⟩
    have hΔ_nonneg : 0 ≤ aglaDelta T s α β γ c₀ t₀ d₀ (N + n₁) :=
      aglaDelta_nonneg _ _ _ _ _ _ _ _ _
    have hc_nonneg : 0 ≤ c := div_nonneg (mul_nonneg (by norm_num) hκ₂_pos.le)
      (mul_nonneg (by norm_num) hκ₁_pos.le)
    calc ∑ k ∈ Finset.range N, aglaDelta T s α β γ c₀ t₀ d₀ (k + (n₁ + 1))
        ≤ ∑ k ∈ Finset.range N,
            (c * (Φ k - Φ (k + 1)) +
              (aglaDelta T s α β γ c₀ t₀ d₀ (k + n₁) -
                aglaDelta T s α β γ c₀ t₀ d₀ (k + 1 + n₁))) :=
          Finset.sum_le_sum fun k _ ↦ hterm k
      _ = c * (Φ 0 - Φ N) +
            (aglaDelta T s α β γ c₀ t₀ d₀ n₁ - aglaDelta T s α β γ c₀ t₀ d₀ (N + n₁)) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_range_sub' Φ N,
            Finset.sum_range_sub' (fun k ↦ aglaDelta T s α β γ c₀ t₀ d₀ (k + n₁)) N]
          simp
      _ ≤ c * Φ 0 + aglaDelta T s α β γ c₀ t₀ d₀ n₁ := by
          nlinarith [mul_nonneg hc_nonneg hΦ_nonneg]
  exact (summable_nat_add_iff (n₁ + 1)).1 hsum_shift

/-- Summability of the AGLA step lengths `Δ_{t_n} = ‖t_n - t_{n-1}‖` when `c_n ∈ nonregSet s`
for at most finitely many `n`. -/
theorem agla_summable_delta (hβγ : BetaGammaCond β γ) (hα : AlphaPosCond α β γ)
    (hs : ∀ i, 0 ≤ s i) (ht₀ : t₀ ∈ coeffSubspace T) (hd₀ : d₀ ∈ coeffSubspace T)
    (hD : {n : ℕ | aglaC T s α β γ c₀ t₀ d₀ n ∈ nonregSet s}.Finite) :
    Summable (aglaDelta T s α β γ c₀ t₀ d₀) := by
  let K₁ : ℝ := aglaK1 α β γ
  let K₂ : ℝ := aglaK2 α β γ
  obtain ⟨h12, hK2⟩ := aglaK1_gt_aglaK2_of_alphaPosCond hβγ hα
  let Eₙ : ℕ → ℝ := aglaRegEnergy T s α β γ c₀ t₀ d₀ K₂
  let E_shift : ℕ → ℝ := fun k ↦ Eₙ (k + 1)
  have hanti : Antitone E_shift := by
    refine antitone_nat_of_succ_le fun k ↦ ?_
    have hstep := agla_descent_step_explicit T s α β γ c₀ t₀ d₀ hβγ hα.alphaCond hs ht₀ hd₀
      (Nat.succ_le_succ (Nat.zero_le k))
    have hmul : K₂ * aglaDelta T s α β γ c₀ t₀ d₀ (k + 2) ^ 2 ≤
        K₁ * aglaDelta T s α β γ c₀ t₀ d₀ (k + 2) ^ 2 :=
      mul_le_mul_of_nonneg_right h12.le (sq_nonneg _)
    simp only [E_shift, Eₙ, aglaRegEnergy]
    linarith
  have hnonneg : ∀ k, 0 ≤ E_shift k := fun k ↦
    mul_nonneg (by norm_num) (add_nonneg (sq_nonneg _) (mul_nonneg hK2.le (sq_nonneg _)))
  have hbdd : BddBelow (Set.range E_shift) := ⟨0, by rintro _ ⟨k, rfl⟩; exact hnonneg k⟩
  let F_star : ℝ := ⨅ k, E_shift k
  have hE_tend : Tendsto Eₙ atTop (𝓝 F_star) :=
    (tendsto_add_atTop_iff_nat 1).1 (tendsto_atTop_ciInf hanti hbdd)
  have hF_le : ∀ n : ℕ, 1 ≤ n → F_star ≤ Eₙ n := fun n hn ↦ by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
    exact ciInf_le hbdd k
  by_cases hreach : ∃ n₀ : ℕ, 1 ≤ n₀ ∧ Eₙ n₀ = F_star
  · obtain ⟨n₀, hn₀, hEn₀⟩ := hreach
    have hzero_succ : ∀ k : ℕ, n₀ ≤ k → aglaDelta T s α β γ c₀ t₀ d₀ (k + 1) = 0 := by
      intro k hk_ge
      have hEk_le : Eₙ k ≤ Eₙ n₀ := by
        obtain ⟨a, ha⟩ := Nat.exists_eq_add_of_le' hn₀
        obtain ⟨b, hb⟩ := Nat.exists_eq_add_of_le' hk_ge
        have : E_shift (b + a) ≤ E_shift a := hanti (Nat.le_add_left a b)
        simpa only [E_shift, show b + a + 1 = k by omega, show a + 1 = n₀ by omega] using this
      have hEk_eq : Eₙ k = F_star := le_antisymm (hEk_le.trans_eq hEn₀) (hF_le k (hn₀.trans hk_ge))
      have hstep := agla_descent_step_explicit T s α β γ c₀ t₀ d₀ hβγ hα.alphaCond hs ht₀ hd₀
        (hn₀.trans hk_ge)
      have hF_next : F_star ≤ Eₙ (k + 1) := hF_le (k + 1) ((hn₀.trans hk_ge).trans (Nat.le_succ k))
      have hsq : (K₁ - K₂) * aglaDelta T s α β γ c₀ t₀ d₀ (k + 1) ^ 2 ≤ 0 := by
        simp only [Eₙ, aglaRegEnergy] at hEk_eq hF_next
        linarith
      have hsq0 : aglaDelta T s α β γ c₀ t₀ d₀ (k + 1) ^ 2 = 0 :=
        le_antisymm (nonpos_of_mul_nonpos_right hsq (sub_pos.2 h12)) (sq_nonneg _)
      exact sq_eq_zero_iff.1 hsq0
    refine summable_of_ne_finset_zero (s := Finset.range (n₀ + 1)) fun m hm ↦ ?_
    rw [Finset.mem_range, not_lt] at hm
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ m)
    exact hzero_succ k (by omega)
  · have hE_gt : ∀ n : ℕ, 1 ≤ n → F_star < Eₙ n := fun n hn ↦
      lt_of_le_of_ne (hF_le n hn) fun heq ↦ hreach ⟨n, hn, heq.symm⟩
    exact summable_aglaDelta_case2 T s α β γ c₀ t₀ d₀ hβγ hα hs ht₀ hd₀ hD hE_tend hE_gt

/-- Any cluster point `c* ∉ nonregSet s` of AGLA iterates is a limiting critical point of
`realObjFun T s`. -/
theorem agla_zero_mem_limitingSubdiff_of_clusterPt (hβγ : BetaGammaCond β γ)
    (hα : AlphaCond α β γ) (hs : ∀ i, 0 ≤ s i) (ht₀ : t₀ ∈ coeffSubspace T)
    (hd₀ : d₀ ∈ coeffSubspace T) {cstar : EuclideanSpace ℂ (Fin M)}
    (hc : MapClusterPt cstar atTop (aglaC T s α β γ c₀ t₀ d₀))
    (hreg : cstar ∉ nonregSet s) :
    (0 : EuclideanSpace ℝ (Fin M ⊕ Fin M) →L[ℝ] ℝ) ∈
      VariationalAnalysis.limitingSubdiff (realObjFun T s) (complexToRealIso M cstar) := by
  have hc_sub : cstar ∈ coeffSubspace T :=
    agla_clusterPt_mem_coeffSubspace T s α β γ c₀ t₀ d₀ ht₀ hd₀ hc
  have hy_sub : complexToRealIso M cstar ∈ realCoeffSubspace T :=
    complexToRealIso_mem_realCoeffSubspace_iff.2 hc_sub
  have hy_reg : complexToRealIso M cstar ∉ realNonregSet s := by
    simpa [complexToRealIso_mem_realNonregSet_iff] using hreg
  have hfix : projC1 T (projC2 s cstar) = cstar :=
    agla_clusterPt_fixed_of_notMem_nonregSet T s α β γ c₀ t₀ d₀ hβγ hα hs ht₀ hd₀ hc hreg
  have hproj :
      realProjC1 T (realProjC2 s (complexToRealIso M cstar)) = complexToRealIso M cstar := by
    rw [realProjC2_apply, (complexToRealIso M).symm_apply_apply, ← complexToRealIso_projC1, hfix]
  have hmem := realProjC2_sub_realProjC1_realProjC2_mem_limitingSubdiff hs hy_sub hy_reg
  rwa [hproj, sub_self, map_zero] at hmem

/-- Global iterate convergence of AGLA: under `BetaGammaCond β γ`, `AlphaPosCond α β γ`, and
`{n | c_n ∈ D}.Finite`, the sequences `(c_n)`, `(t_n)`, and `(d_n)` converge to a common point
`c* ∈ C₁`, which is a critical point of `realObjFun` whenever `c* ∉ D`. -/
theorem agla_thmConvIT (hβγ : BetaGammaCond β γ) (hα : AlphaPosCond α β γ)
    (hs : ∀ i, 0 ≤ s i) (ht₀ : t₀ ∈ coeffSubspace T) (hd₀ : d₀ ∈ coeffSubspace T)
    (hD : {n : ℕ | aglaC T s α β γ c₀ t₀ d₀ n ∈ nonregSet s}.Finite) :
    ∃ cstar : EuclideanSpace ℂ (Fin M),
      cstar ∈ coeffSubspace T ∧
      Tendsto (aglaC T s α β γ c₀ t₀ d₀) atTop (𝓝 cstar) ∧
      Tendsto (aglaT T s α β γ c₀ t₀ d₀) atTop (𝓝 cstar) ∧
      Tendsto (aglaD T s α β γ c₀ t₀ d₀) atTop (𝓝 cstar) ∧
      (cstar ∉ nonregSet s →
        (0 : EuclideanSpace ℝ (Fin M ⊕ Fin M) →L[ℝ] ℝ) ∈
          VariationalAnalysis.limitingSubdiff (realObjFun T s) (complexToRealIso M cstar)) := by
  have hsum : Summable (aglaDelta T s α β γ c₀ t₀ d₀) :=
    agla_summable_delta T s α β γ c₀ t₀ d₀ hβγ hα hs ht₀ hd₀ hD
  have hdist : Summable (fun n : ℕ ↦ dist (aglaT T s α β γ c₀ t₀ d₀ n)
      (aglaT T s α β γ c₀ t₀ d₀ (n + 1))) := by
    have hshift : Summable (fun n : ℕ ↦ aglaDelta T s α β γ c₀ t₀ d₀ (n + 1)) :=
      (summable_nat_add_iff 1).2 hsum
    refine hshift.congr fun n ↦ ?_
    rw [aglaDelta_succ, dist_comm, dist_eq_norm]
  obtain ⟨cstar, ht_lim⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_summable_dist hdist)
  have hc_lim : Tendsto (aglaC T s α β γ c₀ t₀ d₀) atTop (𝓝 cstar) := by
    have hadd := (tendsto_aglaC_sub_aglaT_zero T s α β γ c₀ t₀ d₀ hβγ hα.alphaCond hs ht₀ hd₀).add
      ht_lim
    simpa only [sub_add_cancel, zero_add] using hadd
  have hd_lim : Tendsto (aglaD T s α β γ c₀ t₀ d₀) atTop (𝓝 cstar) := by
    have hsub := hc_lim.sub
      (tendsto_aglaC_sub_aglaD_zero T s α β γ c₀ t₀ d₀ hβγ hα.alphaCond hs ht₀ hd₀)
    simpa only [sub_sub_cancel, sub_zero] using hsub
  have hcstar_sub : cstar ∈ coeffSubspace T :=
    agla_clusterPt_mem_coeffSubspace T s α β γ c₀ t₀ d₀ ht₀ hd₀ hc_lim.mapClusterPt
  refine ⟨cstar, hcstar_sub, hc_lim, ht_lim, hd_lim, fun hreg ↦ ?_⟩
  exact agla_zero_mem_limitingSubdiff_of_clusterPt T s α β γ c₀ t₀ d₀
    hβγ hα.alphaCond hs ht₀ hd₀ hc_lim.mapClusterPt hreg

end IterateConvergence

/-! ### FGLA convergence specialization (Corollary parts (ii)--(iii)) -/

section FGLAConvergence

variable {L M : ℕ} (T : EuclideanSpace ℂ (Fin L) →ₗ[ℂ] EuclideanSpace ℂ (Fin M))
  (s : Fin M → ℝ) (α : ℝ) (c₀ t₀ : EuclideanSpace ℂ (Fin M))

/-- Any cluster point `c* ∉ nonregSet s` of FGLA with `0 ≤ α < 1 / 2` is a limiting critical
point of `realObjFun T s`. -/
theorem fgla_zero_mem_limitingSubdiff_of_clusterPt (hα0 : 0 ≤ α) (hα1 : α < 1 / 2)
    (hs : ∀ i, 0 ≤ s i) (ht₀ : t₀ ∈ coeffSubspace T) {cstar : EuclideanSpace ℂ (Fin M)}
    (hc : MapClusterPt cstar atTop (fglaC T s α c₀ t₀)) (hreg : cstar ∉ nonregSet s) :
    (0 : EuclideanSpace ℝ (Fin M ⊕ Fin M) →L[ℝ] ℝ) ∈
      VariationalAnalysis.limitingSubdiff (realObjFun T s) (complexToRealIso M cstar) := by
  have hC : aglaC T s α 0 1 c₀ t₀ t₀ = fglaC T s α c₀ t₀ :=
    funext (aglaC_eq_fglaC_of_gamma_eq_one T s α 0 c₀ t₀ t₀)
  rw [← hC] at hc
  exact agla_zero_mem_limitingSubdiff_of_clusterPt T s α 0 1 c₀ t₀ t₀ (betaGammaCond_one 0)
    ((alphaCond_one_iff α 0).2 ⟨hα0, hα1⟩) hs ht₀ ht₀ hc hreg

/-- Summability of the FGLA step lengths `fglaDelta` for `0 < α < 1 / 2` when
`{n | fglaC ... n ∈ nonregSet s}.Finite`. -/
theorem fgla_summable_delta (hα0 : 0 < α) (hα1 : α < 1 / 2) (hs : ∀ i, 0 ≤ s i)
    (ht₀ : t₀ ∈ coeffSubspace T)
    (hD : {n : ℕ | fglaC T s α c₀ t₀ n ∈ nonregSet s}.Finite) :
    Summable (fglaDelta T s α c₀ t₀) := by
  have hC : aglaC T s α 0 1 c₀ t₀ t₀ = fglaC T s α c₀ t₀ :=
    funext (aglaC_eq_fglaC_of_gamma_eq_one T s α 0 c₀ t₀ t₀)
  have hDelta : aglaDelta T s α 0 1 c₀ t₀ t₀ = fglaDelta T s α c₀ t₀ :=
    funext (aglaDelta_eq_fglaDelta_of_gamma_eq_one T s α 0 c₀ t₀ t₀)
  rw [← hC] at hD
  rw [← hDelta]
  exact agla_summable_delta T s α 0 1 c₀ t₀ t₀ (betaGammaCond_one 0)
    ((alphaPosCond_one_iff α 0).2 ⟨hα0, hα1⟩) hs ht₀ ht₀ hD

/-- Global iterate convergence for FGLA when `0 < α < 1 / 2` and `c_n ∈ nonregSet s` for at most
finitely many `n`. -/
theorem fgla_thmConvIT (hα0 : 0 < α) (hα1 : α < 1 / 2) (hs : ∀ i, 0 ≤ s i)
    (ht₀ : t₀ ∈ coeffSubspace T)
    (hD : {n : ℕ | fglaC T s α c₀ t₀ n ∈ nonregSet s}.Finite) :
    ∃ cstar : EuclideanSpace ℂ (Fin M),
      cstar ∈ coeffSubspace T ∧
      Tendsto (fglaC T s α c₀ t₀) atTop (𝓝 cstar) ∧
      Tendsto (fglaT T s α c₀ t₀) atTop (𝓝 cstar) ∧
      (cstar ∉ nonregSet s →
        (0 : EuclideanSpace ℝ (Fin M ⊕ Fin M) →L[ℝ] ℝ) ∈
          VariationalAnalysis.limitingSubdiff (realObjFun T s) (complexToRealIso M cstar)) := by
  have hC : aglaC T s α 0 1 c₀ t₀ t₀ = fglaC T s α c₀ t₀ :=
    funext (aglaC_eq_fglaC_of_gamma_eq_one T s α 0 c₀ t₀ t₀)
  have hT : aglaT T s α 0 1 c₀ t₀ t₀ = fglaT T s α c₀ t₀ :=
    funext (aglaT_eq_fglaT_of_gamma_eq_one T s α 0 c₀ t₀ t₀)
  rw [← hC] at hD
  obtain ⟨cstar, hcstar_sub, hc_lim, ht_lim, _, hcrit⟩ :=
    agla_thmConvIT T s α 0 1 c₀ t₀ t₀ (betaGammaCond_one 0)
      ((alphaPosCond_one_iff α 0).2 ⟨hα0, hα1⟩) hs ht₀ ht₀ hD
  rw [hC] at hc_lim
  rw [hT] at ht_lim
  exact ⟨cstar, hcstar_sub, hc_lim, ht_lim, hcrit⟩

end FGLAConvergence

/-! ### Projected iterate convergence (`thm:plot` part (ii)) -/

section ProjectedConvergence

/-- Under the global convergence hypotheses, the projected sequence `y_n = P_{C₁}(P_{C₂}(c_n))`
converges to the same limit `c*` as `(c_n)`, independently of whether `c* ∈ nonregSet s`. -/
theorem agla_proj_converges {L M : ℕ}
    (T : EuclideanSpace ℂ (Fin L) →ₗ[ℂ] EuclideanSpace ℂ (Fin M))
    (s : Fin M → ℝ) (α β γ : ℝ) (c₀ t₀ d₀ : EuclideanSpace ℂ (Fin M))
    (hβγ : BetaGammaCond β γ) (hα : AlphaPosCond α β γ) (hs : ∀ i, 0 ≤ s i)
    (ht₀ : t₀ ∈ coeffSubspace T) (hd₀ : d₀ ∈ coeffSubspace T)
    (hD : {n : ℕ | aglaC T s α β γ c₀ t₀ d₀ n ∈ nonregSet s}.Finite) :
    ∃ cstar : EuclideanSpace ℂ (Fin M),
      Tendsto (aglaC T s α β γ c₀ t₀ d₀) atTop (𝓝 cstar) ∧
      Tendsto (fun n : ℕ ↦ projC1 T (projC2 s (aglaC T s α β γ c₀ t₀ d₀ n)))
        atTop (𝓝 cstar) := by
  obtain ⟨cstar, _, hc_lim, ht_lim, hd_lim, _⟩ :=
    agla_thmConvIT T s α β γ c₀ t₀ d₀ hβγ hα hs ht₀ hd₀ hD
  have hγ : γ ≠ 0 := hβγ.1.ne'
  have hcoeff : 1 / γ + (γ - 1) / γ = 1 := by
    field_simp
    ring
  have hcomb :
      Tendsto (fun n : ℕ ↦
          ((1 / γ : ℝ) : ℂ) • aglaT T s α β γ c₀ t₀ d₀ (n + 1) +
            (((γ - 1) / γ : ℝ) : ℂ) • aglaD T s α β γ c₀ t₀ d₀ n)
        atTop (𝓝 (((1 / γ : ℝ) : ℂ) • cstar + (((γ - 1) / γ : ℝ) : ℂ) • cstar)) :=
    ((ht_lim.comp (tendsto_add_atTop_nat 1)).const_smul ((1 / γ : ℝ) : ℂ)).add
      (hd_lim.const_smul (((γ - 1) / γ : ℝ) : ℂ))
  have hcstar_comb :
      ((1 / γ : ℝ) : ℂ) • cstar + (((γ - 1) / γ : ℝ) : ℂ) • cstar = cstar := by
    rw [← add_smul, ← Complex.ofReal_add, hcoeff, Complex.ofReal_one, one_smul]
  rw [hcstar_comb] at hcomb
  refine ⟨cstar, hc_lim, hcomb.congr fun n ↦ ?_⟩
  exact agla_projC1_identity T s α β γ c₀ t₀ d₀ hγ n

end ProjectedConvergence

/-! ### Concrete intended-domain non-vacuity witness -/

section NonVacuityWitness

private noncomputable def witnessUnitVec : EuclideanSpace ℂ (Fin 2) :=
  WithLp.toLp 2 ![1, 1]

private noncomputable def witnessInitVec : EuclideanSpace ℂ (Fin 2) :=
  WithLp.toLp 2 ![2, 2]

private theorem witnessUnitVec_mem_coeffSubspace :
    witnessUnitVec ∈ coeffSubspace witnessMap := by
  refine ⟨WithLp.toLp 2 (fun _ ↦ (1 : ℂ)), ?_⟩
  ext i
  fin_cases i <;> rfl

private theorem witnessInitVec_eq_two_smul :
    witnessInitVec = (2 : ℝ) • witnessUnitVec := by
  ext i
  fin_cases i <;> simp [witnessInitVec, witnessUnitVec, Complex.real_smul]

private theorem witness_projC1_projC2_smul {r : ℝ} (hr : 0 < r) :
    projC1 witnessMap (projC2 ![1, 1] (r • witnessUnitVec)) = witnessUnitVec := by
  have hproj2 : projC2 ![1, 1] (r • witnessUnitVec) = witnessUnitVec := by
    ext i
    have hcoord : (r • witnessUnitVec) i = (r : ℂ) := by
      fin_cases i <;> simp [witnessUnitVec, Complex.real_smul]
    have hne : (r • witnessUnitVec) i ≠ 0 := by
      rw [hcoord]
      exact Complex.ofReal_ne_zero.2 hr.ne'
    rw [projC2_apply_of_ne_zero hne, hcoord, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
    have h1 : (![1, 1] : Fin 2 → ℝ) i = 1 := by fin_cases i <;> rfl
    rw [h1, Complex.ofReal_one, one_mul, div_self (Complex.ofReal_ne_zero.2 hr.ne')]
    fin_cases i <;> rfl
  rw [hproj2]
  exact projC1_eq_self_of_mem witnessUnitVec_mem_coeffSubspace

private theorem witness_agla_closed_form (n : ℕ) :
    aglaT witnessMap ![1, 1] (1 / 8) (1 / 4) (1 / 3)
        witnessInitVec witnessInitVec witnessInitVec n =
      (1 + 2 * (1 / 2 : ℝ) ^ n - (1 / 3 : ℝ) ^ n : ℝ) • witnessUnitVec ∧
    aglaD witnessMap ![1, 1] (1 / 8) (1 / 4) (1 / 3)
        witnessInitVec witnessInitVec witnessInitVec n =
      (1 + (3 / 2 : ℝ) * (1 / 2 : ℝ) ^ n - (1 / 2 : ℝ) * (1 / 3 : ℝ) ^ n : ℝ) •
        witnessUnitVec ∧
    ∃ r : ℝ, 0 < r ∧
      aglaC witnessMap ![1, 1] (1 / 8) (1 / 4) (1 / 3)
        witnessInitVec witnessInitVec witnessInitVec n = r • witnessUnitVec := by
  induction n with
  | zero =>
    refine ⟨?_, ?_, 2, by norm_num, witnessInitVec_eq_two_smul⟩
    · simp [witnessInitVec_eq_two_smul]
    · simp only [aglaD_zero, pow_zero, mul_one]
      rw [show (1 + (3 / 2 : ℝ) - (1 / 2 : ℝ) : ℝ) = 2 by norm_num, witnessInitVec_eq_two_smul]
  | succ k ih =>
    rcases ih with ⟨htk, hdk, rc, hrc_pos, hck⟩
    have ht_succ :
        aglaT witnessMap ![1, 1] (1 / 8) (1 / 4) (1 / 3)
            witnessInitVec witnessInitVec witnessInitVec (k + 1) =
          (1 + 2 * (1 / 2 : ℝ) ^ (k + 1) - (1 / 3 : ℝ) ^ (k + 1) : ℝ) • witnessUnitVec := by
      rw [aglaT_succ, hdk, hck, witness_projC1_projC2_smul hrc_pos]
      have hreal1 :
          (((1 - (1 / 3 : ℝ) : ℝ) : ℂ) •
              ((1 + (3 / 2 : ℝ) * (1 / 2 : ℝ) ^ k - (1 / 2 : ℝ) * (1 / 3 : ℝ) ^ k : ℝ) •
                witnessUnitVec)) =
            ((2 / 3 : ℝ) * (1 + (3 / 2 : ℝ) * (1 / 2 : ℝ) ^ k - (1 / 2 : ℝ) * (1 / 3 : ℝ) ^ k) :
              ℝ) • witnessUnitVec := by
        rw [Complex.coe_smul, ← smul_assoc, smul_eq_mul]
        congr 1
        norm_num
      have hreal2 : (((1 / 3 : ℝ) : ℂ) • witnessUnitVec) = (1 / 3 : ℝ) • witnessUnitVec := by
        rw [Complex.coe_smul]
      rw [hreal1, hreal2, ← add_smul]
      congr 1
      ring
    have hdiff :
        aglaT witnessMap ![1, 1] (1 / 8) (1 / 4) (1 / 3)
            witnessInitVec witnessInitVec witnessInitVec (k + 1) -
          aglaT witnessMap ![1, 1] (1 / 8) (1 / 4) (1 / 3)
            witnessInitVec witnessInitVec witnessInitVec k =
          (-(1 / 2 : ℝ) ^ k + (2 / 3 : ℝ) * (1 / 3 : ℝ) ^ k : ℝ) • witnessUnitVec := by
      rw [ht_succ, htk, ← sub_smul]
      congr 1
      ring
    have hd_succ :
        aglaD witnessMap ![1, 1] (1 / 8) (1 / 4) (1 / 3)
            witnessInitVec witnessInitVec witnessInitVec (k + 1) =
          (1 + (3 / 2 : ℝ) * (1 / 2 : ℝ) ^ (k + 1) - (1 / 2 : ℝ) * (1 / 3 : ℝ) ^ (k + 1) : ℝ) •
            witnessUnitVec := by
      rw [aglaD_succ, hdiff, ht_succ, Complex.coe_smul, ← smul_assoc, smul_eq_mul, ← add_smul]
      congr 1
      ring
    have hc_succ :
        aglaC witnessMap ![1, 1] (1 / 8) (1 / 4) (1 / 3)
            witnessInitVec witnessInitVec witnessInitVec (k + 1) =
          (1 + (7 / 8 : ℝ) * (1 / 2 : ℝ) ^ k - (1 / 4 : ℝ) * (1 / 3 : ℝ) ^ k : ℝ) •
            witnessUnitVec := by
      rw [aglaC_succ, hdiff, ht_succ, Complex.coe_smul, ← smul_assoc, smul_eq_mul, ← add_smul]
      congr 1
      ring
    have hrc_succ_pos : 0 < 1 + (7 / 8 : ℝ) * (1 / 2 : ℝ) ^ k - (1 / 4 : ℝ) * (1 / 3 : ℝ) ^ k := by
      have h1 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ k := pow_nonneg (by norm_num) k
      have h2 : (1 / 3 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      linarith
    exact ⟨ht_succ, hd_succ, _, hrc_succ_pos, hc_succ⟩

/-- Non-stationary intended-domain non-vacuity witness (`L = 1, M = 2`, injective `witnessMap`,
`s = ![1, 1]`, `α = 1/8`, `β = 1/4`, `γ = 1/3`, `c₀ = t₀ = d₀ = ![2, 2]`): every hypothesis of the
main descent, regularized Lyapunov, global KL convergence, and projected convergence theorems holds
simultaneously on a non-stationary trajectory converging to the global minimizer `![1, 1] ∉ D`. -/
theorem agla_intended_domain_nonvacuity :
    let T := witnessMap
    let s : Fin 2 → ℝ := ![1, 1]
    let α : ℝ := 1 / 8
    let β : ℝ := 1 / 4
    let γ : ℝ := 1 / 3
    let c₀ : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![2, 2]
    let cstar : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![1, 1]
    Function.Injective T ∧
    (∀ i, 0 < s i) ∧
    BetaGammaCond β γ ∧
    AlphaPosCond α β γ ∧
    c₀ ∈ coeffSubspace T ∧
    c₀ ≠ cstar ∧
    (∀ n : ℕ, aglaT T s α β γ c₀ c₀ c₀ n =
      (1 + 2 * (1 / 2 : ℝ) ^ n - (1 / 3 : ℝ) ^ n : ℝ) • cstar) ∧
    (∀ n : ℕ, aglaD T s α β γ c₀ c₀ c₀ n =
      (1 + (3 / 2 : ℝ) * (1 / 2 : ℝ) ^ n - (1 / 2 : ℝ) * (1 / 3 : ℝ) ^ n : ℝ) • cstar) ∧
    {n : ℕ | aglaC T s α β γ c₀ c₀ c₀ n ∈ nonregSet s} = ∅ ∧
    {n : ℕ | aglaC T s α β γ c₀ c₀ c₀ n ∈ nonregSet s}.Finite ∧
    Tendsto (aglaC T s α β γ c₀ c₀ c₀) atTop (𝓝 cstar) ∧
    cstar ∉ nonregSet s ∧
    (0 : EuclideanSpace ℝ (Fin 2 ⊕ Fin 2) →L[ℝ] ℝ) ∈
      VariationalAnalysis.limitingSubdiff (realObjFun T s) (complexToRealIso 2 cstar) ∧
    IsMinOn (objFun T s) Set.univ cstar := by
  intro T s α β γ c₀ cstar
  have hs_pos : ∀ i, 0 < s i := fun i ↦ by fin_cases i <;> norm_num [s]
  have hs : ∀ i, 0 ≤ s i := fun i ↦ (hs_pos i).le
  have hβγ : BetaGammaCond β γ := by
    rw [betaGammaCond_lt_one_iff β (by norm_num : (1 / 3 : ℝ) < 1)]
    norm_num [β, γ]
  have hα : AlphaPosCond α β γ := by
    rw [alphaPosCond_lt_one_iff α β (by norm_num : (1 / 3 : ℝ) < 1)]
    norm_num [α, β, γ]
  have hc₀_mem : c₀ ∈ coeffSubspace T := by
    rw [show c₀ = witnessInitVec from rfl, witnessInitVec_eq_two_smul]
    exact (coeffSubspace T).smul_mem (2 : ℂ) witnessUnitVec_mem_coeffSubspace
  have hne : c₀ ≠ cstar := by
    intro heq
    have h0 := congrArg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v 0) heq
    simp [c₀, cstar] at h0
  have hT_form : ∀ n : ℕ, aglaT T s α β γ c₀ c₀ c₀ n =
      (1 + 2 * (1 / 2 : ℝ) ^ n - (1 / 3 : ℝ) ^ n : ℝ) • cstar := fun n ↦
    (witness_agla_closed_form n).1
  have hD_form : ∀ n : ℕ, aglaD T s α β γ c₀ c₀ c₀ n =
      (1 + (3 / 2 : ℝ) * (1 / 2 : ℝ) ^ n - (1 / 2 : ℝ) * (1 / 3 : ℝ) ^ n : ℝ) • cstar :=
    fun n ↦ (witness_agla_closed_form n).2.1
  have hnot_D : ∀ n : ℕ, aglaC T s α β γ c₀ c₀ c₀ n ∉ nonregSet s := by
    intro n
    obtain ⟨r, hr, hcn⟩ := (witness_agla_closed_form n).2.2
    rw [mem_nonregSet_iff, not_exists]
    intro i ⟨h0, _⟩
    have hci : aglaC T s α β γ c₀ c₀ c₀ n i = (r : ℂ) := by
      rw [show aglaC T s α β γ c₀ c₀ c₀ n = r • witnessUnitVec from hcn]
      fin_cases i <;> simp [witnessUnitVec, Complex.real_smul]
    rw [hci] at h0
    exact (Complex.ofReal_ne_zero.2 hr.ne') h0
  have hD_empty : {n : ℕ | aglaC T s α β γ c₀ c₀ c₀ n ∈ nonregSet s} = ∅ :=
    Set.eq_empty_of_forall_notMem hnot_D
  have hD_fin : {n : ℕ | aglaC T s α β γ c₀ c₀ c₀ n ∈ nonregSet s}.Finite := by
    rw [hD_empty]
    exact Set.finite_empty
  have hcstar_not_D : cstar ∉ nonregSet s := by
    rw [mem_nonregSet_iff, not_exists]
    intro i ⟨h0, _⟩
    fin_cases i <;> simp [cstar] at h0
  have hT_tend : Tendsto (aglaT T s α β γ c₀ c₀ c₀) atTop (𝓝 cstar) := by
    have h2 : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have h3 : Tendsto (fun n : ℕ ↦ (1 / 3 : ℝ) ^ n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have hcoeff : Tendsto (fun n : ℕ ↦ (1 + 2 * (1 / 2 : ℝ) ^ n - (1 / 3 : ℝ) ^ n : ℝ))
        atTop (𝓝 1) := by
      simpa using ((tendsto_const_nhds.add (h2.const_mul 2)).sub h3)
    have hsmul : Tendsto (fun n : ℕ ↦
        (1 + 2 * (1 / 2 : ℝ) ^ n - (1 / 3 : ℝ) ^ n : ℝ) • cstar) atTop (𝓝 ((1 : ℝ) • cstar)) :=
      hcoeff.smul_const cstar
    rw [one_smul] at hsmul
    exact hsmul.congr fun n ↦ (hT_form n).symm
  have hc_tend : Tendsto (aglaC T s α β γ c₀ c₀ c₀) atTop (𝓝 cstar) := by
    have hdiff := tendsto_aglaC_sub_aglaT_zero T s α β γ c₀ c₀ c₀ hβγ hα.alphaCond hs
      hc₀_mem hc₀_mem
    have hsum := hdiff.add hT_tend
    simpa only [sub_add_cancel, zero_add] using hsum
  have h0_sub :
      (0 : EuclideanSpace ℝ (Fin 2 ⊕ Fin 2) →L[ℝ] ℝ) ∈
        VariationalAnalysis.limitingSubdiff (realObjFun T s) (complexToRealIso 2 cstar) :=
    agla_zero_mem_limitingSubdiff_of_clusterPt T s α β γ c₀ c₀ c₀
      hβγ hα.alphaCond hs hc₀_mem hc₀_mem hc_tend.mapClusterPt hcstar_not_D
  have hmin : IsMinOn (objFun T s) Set.univ cstar := by
    have hcstar_mem : cstar ∈ coeffSubspace T := witnessUnitVec_mem_coeffSubspace
    have hcstar_mag : cstar ∈ magSet s := fun i ↦ by fin_cases i <;> simp [cstar, s]
    have hdist0 : Metric.infDist cstar (magSet s) = 0 :=
      Metric.infDist_zero_of_mem hcstar_mag
    have hval0 : objFun T s cstar = 0 := by
      rw [objFun_def, VariationalAnalysis.charIndicator_of_mem hcstar_mem, hdist0]
      simp
    refine isMinOn_univ_iff.2 fun w ↦ ?_
    rw [hval0]
    exact objFun_nonneg T s w
  exact ⟨witnessMap_injective, hs_pos, hβγ, hα, hc₀_mem, hne, hT_form, hD_form,
    hD_empty, hD_fin, hc_tend, hcstar_not_D, h0_sub, hmin⟩

end NonVacuityWitness

end Papers.arxiv_2306_12504
