module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ala' Alalabi, Kirsten Morris, "Boundary
   Control and Observer Design Via Backstepping for a Coupled Parabolic-Elliptic System",
   arXiv:2309.00093, https://arxiv.org/abs/2309.00093. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2309_00093.OutputFeedback.Domain
public import Papers.arxiv_2309_00093.OutputFeedback.Semigroup

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.Real.Pi.Bounds
import TauCeti.Analysis.Semigroups.Generator.Similarity

/-!
# Closed-Loop Output Feedback Exponential Stability, Counterexamples, and Simulation Witness

This module formalizes the exponential stability theorem, explicit parameter criteria,
counterexamples to the unguarded observer/control criteria, and the Subsection 4.1 simulation
witness for Section 4 (*Output feedback*) of Alalabi and Morris (2023, `arXiv:2309.00093v1`) under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2309_00093.outputFeedbackSemigroup_isUniformlyExponentiallyStable_of_cond`,
  `outputFeedbackSemigroup_isUniformlyExponentiallyStable_of_erfi_and_pos`
* In `Papers.arxiv_2309_00093`:
  `not_isUniformlyExponentiallyStable_outputFeedbackSemigroup_of_eigenvalue_nonneg`,
  `outputFeedback_counterexample_neg_shifted_gamma`, `outputFeedback_sim_witness`

## Source correspondence

* `autosam.tex` (`arXiv:2309.00093v1`):
  Section 4 (`\label{section4}`, closed-loop exponential stability under `\eqref{bound on c1}` and
  `\eqref{critera for c1}`, and Subsection 4.1 numerical simulation parameters).

## Formalization Notes

* Section 4 (`arXiv:2309.00093v1`, lines 1162--1167): `\eqref{bound on c1}` and
  `\eqref{critera for c1}` require the inherited hypothesis `0 < γ` (alongside `0 < c₂` and
  `0 < o₂`) to imply closed-loop exponential stability
  (`outputFeedback_counterexample_neg_shifted_gamma`).
-/

public section

noncomputable section

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal InnerProductSpace Interval NNReal Topology

namespace Papers.arxiv_2309_00093

private lemma linearPMap_congr_apply_stab {X : Type*} [AddCommGroup X] [Module ℝ X]
    {A B : X →ₗ.[ℝ] X} (h : A = B) {x : X} (hxA : x ∈ A.domain) (hxB : x ∈ B.domain) :
    A ⟨x, hxA⟩ = B ⟨x, hxB⟩ := by
  subst h; rfl

/-! ### 1. Spectral gap and coercivity for the observer-error subsystem -/

private lemma exists_spectral_gap_coupledEigenvalue {ρ' α β γ' : ℝ}
    (hneg : ∀ n : ℕ, coupledEigenvalue ρ' α β γ' n < 0) :
    ∃ (ε θ : ℝ), 0 < ε ∧ 0 < θ ∧ θ < 1 ∧
      ∀ n : ℕ, coupledEigenvalue ρ' α β γ' n ≤ -ε - θ * ((n : ℝ) * Real.pi) ^ 2 := by
  obtain ⟨n₀, hn₀⟩ := exists_coupledEigenvalue_eq_max ρ' α β γ'
  let lamMax : ℝ := maxCoupledEigenvalue ρ' α β γ'
  have hlamMax_neg : lamMax < 0 := by
    dsimp only [lamMax]
    rw [← hn₀]
    exact hneg n₀
  let ε : ℝ := (-lamMax) / 2
  have hε_pos : 0 < ε := by dsimp only [ε]; linarith
  obtain ⟨M, hM0, hM⟩ := exists_upper_bound_coupledEigenvalue ρ' α β γ'
  obtain ⟨N, hN⟩ := exists_nat_gt (Real.sqrt (2 * (M + ε)) / Real.pi)
  have htail : ∀ n : ℕ, N ≤ n →
      coupledEigenvalue ρ' α β γ' n ≤ -ε - (1 / 2 : ℝ) * ((n : ℝ) * Real.pi) ^ 2 := fun n hn => by
    have h1 : Real.sqrt (2 * (M + ε)) < (N : ℝ) * Real.pi := (div_lt_iff₀ Real.pi_pos).mp hN
    have h2 : Real.sqrt (2 * (M + ε)) ≤ (n : ℝ) * Real.pi :=
      h1.le.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn) Real.pi_pos.le)
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) h2 2
    rw [Real.sq_sqrt (by positivity)] at hsq
    linarith [hM n]
  let θ : ℝ := min (1 / 2) (ε / (((N : ℝ) * Real.pi) ^ 2 + 1))
  have hθ_pos : 0 < θ := lt_min (by norm_num) (by positivity)
  have hθ_lt : θ < 1 := (min_le_left _ _).trans_lt (by norm_num)
  refine ⟨ε, θ, hε_pos, hθ_pos, hθ_lt, fun n => ?_⟩
  by_cases hn : N ≤ n
  · have hθ_half : θ ≤ 1 / 2 := min_le_left _ _
    have hmul : θ * ((n : ℝ) * Real.pi) ^ 2 ≤ (1 / 2 : ℝ) * ((n : ℝ) * Real.pi) ^ 2 :=
      mul_le_mul_of_nonneg_right hθ_half (sq_nonneg _)
    linarith [htail n hn]
  · have hn_lt : n < N := Nat.lt_of_not_ge hn
    have hn_le : (n : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hn_lt.le
    have hsq_le : ((n : ℝ) * Real.pi) ^ 2 ≤ ((N : ℝ) * Real.pi) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right hn_le Real.pi_pos.le) 2
    have hθ_bd : θ ≤ ε / (((N : ℝ) * Real.pi) ^ 2 + 1) := min_le_right _ _
    have hden_pos : 0 < ((N : ℝ) * Real.pi) ^ 2 + 1 := by positivity
    have hprod : θ * ((n : ℝ) * Real.pi) ^ 2 ≤ ε := by
      calc θ * ((n : ℝ) * Real.pi) ^ 2
          ≤ (ε / (((N : ℝ) * Real.pi) ^ 2 + 1)) * (((N : ℝ) * Real.pi) ^ 2 + 1) :=
            mul_le_mul hθ_bd (by linarith) (sq_nonneg _) (by positivity)
        _ = ε := div_mul_cancel₀ ε hden_pos.ne'
    have hlam_le : coupledEigenvalue ρ' α β γ' n ≤ -2 * ε := by
      have h := coupledEigenvalue_le_max ρ' α β γ' n
      dsimp only [lamMax, ε] at h ⊢
      linarith
    linarith

private lemma inner_coupledOp_le_coercive {ρ' α β γ' ε θ : ℝ}
    (hγ' : ∀ n : ℕ, γ' ≠ -((n : ℝ) * Real.pi) ^ 2)
    (hgap : ∀ n : ℕ, coupledEigenvalue ρ' α β γ' n ≤ -ε - θ * ((n : ℝ) * Real.pi) ^ 2)
    {e : L2Unit} (he : e ∈ neumannDomain) :
    let eH2 : H2Unit := (neumannH2Equiv.symm ⟨e, he⟩ : H2Unit)
    ⟪coupledOp ρ' α β γ' hγ' ⟨e, he⟩, e⟫_ℝ ≤
      -ε * ‖e‖ ^ 2 - θ * ‖derivH1 (toH1 eH2)‖ ^ 2 := by
  intro eH2
  have he_val : TauCeti.Wkp.value 2 eH2 = e := value_coe_neumannH2Equiv_symm ⟨e, he⟩
  have he_tr : neumannTraceL eH2 = (0, 0) :=
    (mem_neumannH2Submodule_iff eH2).mp (neumannH2Equiv.symm ⟨e, he⟩).property
  have hlap_inner : ⟪laplacianNeumann ⟨e, he⟩, e⟫_ℝ = -‖derivH1 (toH1 eH2)‖ ^ 2 := by
    have hlap_eq : laplacianNeumann ⟨e, he⟩ = secondDerivL eH2 := by
      rw [laplacianNeumann_apply]
    have hv : valH1 (toH1 eH2) = e := (valH1_toH1 eH2).trans he_val
    rw [hlap_eq, ← hv, inner_secondDerivL_valH1 eH2 (toH1 eH2)]
    have h0 : evalDerivH2 eH2 0 (left_mem_Icc.2 zero_le_one) = 0 := by
      have h := congrArg Prod.fst he_tr; rwa [neumannTraceL_eq_evalDerivH2] at h
    have h1 : evalDerivH2 eH2 1 (right_mem_Icc.2 zero_le_one) = 0 := by
      have h := congrArg Prod.snd he_tr; rwa [neumannTraceL_eq_evalDerivH2] at h
    rw [h0, h1, zero_mul, zero_mul, sub_zero, zero_sub, real_inner_self_eq_norm_sq]
  let rem : L2Unit :=
    (1 - θ) • laplacianNeumann ⟨e, he⟩ - ρ' • e + (α * β) • ellipticOpInv γ' hγ' e
  have hsplit : coupledOp ρ' α β γ' hγ' ⟨e, he⟩ = θ • laplacianNeumann ⟨e, he⟩ + rem := by
    rw [coupledOp_apply]
    dsimp only [rem]
    rw [sub_smul, one_smul]
    abel
  have hrem_coeff : ∀ n : ℕ, cosineCoeff rem n =
      (coupledEigenvalue ρ' α β γ' n + θ * ((n : ℝ) * Real.pi) ^ 2) * cosineCoeff e n := by
    intro n
    dsimp only [rem]
    have hcomm := real_inner_comm (cosineBasisFun n) (laplacianNeumann ⟨e, he⟩)
    rw [cosineCoeff_add, cosineCoeff_sub, cosineCoeff_smul, cosineCoeff_smul, cosineCoeff_smul,
      cosineCoeff_def (laplacianNeumann _), ← hcomm,
      inner_laplacianNeumann_cosineBasisFun ⟨e, he⟩ n, ellipticOpInv_cosineCoeff,
      coupledEigenvalue_def, div_eq_mul_inv]
    ring
  have hrem_inner : ⟪rem, e⟫_ℝ ≤ -ε * ‖e‖ ^ 2 := by
    have hpar := (cosineBasis.hasSum_inner_mul_inner rem e).tsum_eq
    have hsum_rem : Summable fun n : ℕ =>
        (coupledEigenvalue ρ' α β γ' n + θ * ((n : ℝ) * Real.pi) ^ 2) *
          (cosineCoeff e n) ^ 2 := by
      refine (cosineBasis.summable_inner_mul_inner rem e).congr fun n => ?_
      rw [cosineBasis_apply, real_inner_comm (cosineBasisFun n) rem, ← cosineCoeff_def,
        ← cosineCoeff_def, hrem_coeff n]
      ring
    have hsum_rhs : Summable fun n : ℕ => (-ε) * (cosineCoeff e n) ^ 2 :=
      (memℓp_two_summable (cosineCoeff_memℓp e)).mul_left (-ε)
    have heq_rem : ⟪rem, e⟫_ℝ = ∑' n : ℕ,
        (coupledEigenvalue ρ' α β γ' n + θ * ((n : ℝ) * Real.pi) ^ 2) *
          (cosineCoeff e n) ^ 2 := by
      rw [← hpar]
      refine tsum_congr fun n => ?_
      rw [cosineBasis_apply, real_inner_comm (cosineBasisFun n) rem, ← cosineCoeff_def,
        ← cosineCoeff_def, hrem_coeff n]
      ring
    rw [heq_rem, norm_sq_eq_tsum_cosineCoeff, ← tsum_mul_left]
    refine Summable.tsum_le_tsum (fun n => ?_) hsum_rem hsum_rhs
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    linarith [hgap n]
  rw [hsplit, inner_add_left, inner_smul_left, RCLike.conj_to_real, hlap_inner]
  linarith

private lemma inner_targetCtrlPart_le {ρ α β γ c₂ : ℝ} (hγ_pos : 0 < γ)
    (hγ : ∀ n : ℕ, γ ≠ -((n : ℝ) * Real.pi) ^ 2) (wTilde : L2Unit) :
    ⟪targetCtrlPerturb ρ α β γ c₂ hγ wTilde, wTilde⟫_ℝ ≤
      -(((c₂ + ρ) - (|α * β| / γ) * (1 + ‖volterraLaCLM c₂‖) *
        (1 + ‖volterraKaCLM c₂‖)) * ‖wTilde‖ ^ 2) := by
  let v : L2Unit := β • ellipticOpInv γ hγ ((backsteppingEquivL2 c₂).symm wTilde)
  have hv_norm : ‖v‖ ≤ (|β| / γ) * (1 + ‖volterraLaCLM c₂‖) * ‖wTilde‖ :=
    norm_ellipticTarget_le_of_pos hγ_pos hγ β c₂ wTilde
  have hTv_norm : ‖backsteppingEquivL2 c₂ v‖ ≤ (1 + ‖volterraKaCLM c₂‖) * ‖v‖ := by
    rw [backsteppingEquivL2_apply]
    calc ‖v - volterraKaCLM c₂ v‖
        ≤ ‖v‖ + ‖volterraKaCLM c₂ v‖ := norm_sub_le _ _
      _ ≤ 1 * ‖v‖ + ‖volterraKaCLM c₂‖ * ‖v‖ :=
          add_le_add (by rw [one_mul]) ((volterraKaCLM c₂).le_opNorm v)
      _ = (1 + ‖volterraKaCLM c₂‖) * ‖v‖ := by ring
  have hα_inner : α * ⟪backsteppingEquivL2 c₂ v, wTilde⟫_ℝ ≤
      (|α * β| / γ) * (1 + ‖volterraLaCLM c₂‖) * (1 + ‖volterraKaCLM c₂‖) * ‖wTilde‖ ^ 2 := by
    calc α * ⟪backsteppingEquivL2 c₂ v, wTilde⟫_ℝ
        ≤ |α| * |⟪backsteppingEquivL2 c₂ v, wTilde⟫_ℝ| := by
          rw [← abs_mul]; exact le_abs_self _
      _ ≤ |α| * (‖backsteppingEquivL2 c₂ v‖ * ‖wTilde‖) :=
          mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (abs_nonneg α)
      _ ≤ |α| * (((1 + ‖volterraKaCLM c₂‖) * ‖v‖) * ‖wTilde‖) := by gcongr
      _ ≤ |α| * (((1 + ‖volterraKaCLM c₂‖) *
            ((|β| / γ) * (1 + ‖volterraLaCLM c₂‖) * ‖wTilde‖)) * ‖wTilde‖) := by gcongr
      _ = (|α * β| / γ) * (1 + ‖volterraLaCLM c₂‖) * (1 + ‖volterraKaCLM c₂‖) * ‖wTilde‖ ^ 2 := by
          rw [abs_mul]; ring
  rw [targetCtrlPerturb_apply, inner_add_left, inner_smul_left, inner_smul_left,
    RCLike.conj_to_real, RCLike.conj_to_real, real_inner_self_eq_norm_sq]
  have hsmul_v : (α * β) • backsteppingEquivL2 c₂
      (ellipticOpInv γ hγ ((backsteppingEquivL2 c₂).symm wTilde)) =
      α • backsteppingEquivL2 c₂ v := by
    dsimp only [v]; rw [(backsteppingEquivL2 c₂).map_smul, smul_smul]
  have hα_eq : (α * β) * ⟪backsteppingEquivL2 c₂
      (ellipticOpInv γ hγ ((backsteppingEquivL2 c₂).symm wTilde)), wTilde⟫_ℝ =
      α * ⟪backsteppingEquivL2 c₂ v, wTilde⟫_ℝ := by
    have h := congrArg (fun z : L2Unit => ⟪z, wTilde⟫_ℝ) hsmul_v
    simpa only [inner_smul_left, RCLike.conj_to_real] using h
  rw [hα_eq]
  linarith

/-! ### 2. Weighted Lyapunov exponential stability of the closed-loop system -/

/-- If $\gamma > 0$, the state-feedback contraction bound
$(|\alpha \beta| / \gamma)(1 + \|L^a\|)(1 + \|K^a\|) < c_2 + \rho$ holds, and all eigenvalues of
the two-measurement observer target operator are strictly negative, then both
`outputFeedbackTargetSemigroup` and `outputFeedbackSemigroup` are uniformly exponentially stable,
with exponential $L^2$ decay of $(w(t), \hat{w}(t))$ and both elliptic states $v(t)$ and
$\hat{v}(t)$. -/
theorem outputFeedbackSemigroup_isUniformlyExponentiallyStable_of_cond
    {ρ α β γ c₂ o₂ : ℝ} (hγ_pos : 0 < γ)
    (hγ : ∀ n : ℕ, γ ≠ -((n : ℝ) * Real.pi) ^ 2)
    (ho₂γ : ∀ n : ℕ, o₂ + γ ≠ -((n : ℝ) * Real.pi) ^ 2)
    (hctrl : (|α * β| / γ) * (1 + ‖volterraLaCLM c₂‖) * (1 + ‖volterraKaCLM c₂‖) < c₂ + ρ)
    (hobs : ∀ n : ℕ, coupledEigenvalue (o₂ + ρ) α β (o₂ + γ) n < 0) :
    (outputFeedbackTargetSemigroup ρ α β γ c₂ o₂ hγ ho₂γ).IsUniformlyExponentiallyStable ∧
      (outputFeedbackSemigroup ρ α β γ c₂ o₂ hγ ho₂γ).IsUniformlyExponentiallyStable ∧
      (∃ (ω_of M_of M_ell : ℝ), 0 < ω_of ∧ 1 ≤ M_of ∧ 0 ≤ M_ell ∧
        (outputFeedbackSemigroup ρ α β γ c₂ o₂ hγ ho₂γ).HasGrowthBound (-ω_of) M_of ∧
        ∀ (z₀ : OutputFeedbackState) {t : ℝ}, 0 ≤ t →
          let z := (outputFeedbackSemigroup ρ α β γ c₂ o₂ hγ ho₂γ).realOperator t z₀
          ‖z‖ ≤ M_of * Real.exp (-ω_of * t) * ‖z₀‖ ∧
          ‖outputFeedbackPlantEllipticL2 β γ hγ z.fst‖ ≤ M_ell * Real.exp (-ω_of * t) * ‖z₀‖ ∧
          ‖outputFeedbackEstEllipticL2 β γ o₂ hγ ho₂γ z‖ ≤
            M_ell * Real.exp (-ω_of * t) * ‖z₀‖) := by
  let c₃ : ℝ := (c₂ + ρ) - (|α * β| / γ) * (1 + ‖volterraLaCLM c₂‖) * (1 + ‖volterraKaCLM c₂‖)
  have hc₃_pos : 0 < c₃ := sub_pos.mpr hctrl
  obtain ⟨εe, θ, hεe_pos, hθ_pos, -, hgap⟩ := exists_spectral_gap_coupledEigenvalue hobs
  let η : ℝ := min (1 / 2) (c₃ / 4)
  have hη_pos : 0 < η := lt_min (by norm_num) (by positivity)
  have hη_le_half : η ≤ 1 / 2 := min_le_left _ _
  have hη_le_c₃ : η ≤ c₃ / 4 := min_le_right _ _
  have hη_quad : η * (1 + η) ≤ c₃ / 2 := by
    have h1 : 1 + η ≤ 3 / 2 := by linarith
    have h2 : η * (1 + η) ≤ η * (3 / 2) := mul_le_mul_of_nonneg_left h1 hη_pos.le
    linarith
  let C1 : ℝ := ‖outputFeedbackTargetBdryL2Part c₂ o₂‖
  let K : ℝ := |kernelKa c₂ 1 1|
  let D1 : ℝ := (1 / (4 * η)) * (2 * C1 ^ 2 + 4 * K ^ 2)
  let D2 : ℝ := (1 / (4 * η)) * (4 * K ^ 2)
  let M : ℝ := max 1 (max (D2 / θ) (2 * D1 / εe))
  have hM_ge_one : 1 ≤ M := le_max_left _ _
  have hM_pos : 0 < M := zero_lt_one.trans_le hM_ge_one
  have hM_D2 : D2 ≤ M * θ := by
    have h1 : D2 / θ ≤ M := (le_max_left _ _).trans (le_max_right _ _)
    exact (div_le_iff₀ hθ_pos).mp h1
  have hM_D1 : D1 ≤ M * (εe / 2) := by
    have h1 : 2 * D1 / εe ≤ M := (le_max_right _ _).trans (le_max_right _ _)
    have h2 : 2 * D1 ≤ M * εe := (div_le_iff₀ hεe_pos).mp h1
    linarith
  let ω_of : ℝ := min (c₃ / 2) (εe / 2)
  have hω_pos : 0 < ω_of := lt_min (by positivity) (by positivity)
  have hω_c₃ : ω_of ≤ c₃ / 2 := min_le_left _ _
  have hω_εe : ω_of ≤ εe / 2 := min_le_right _ _
  let T := outputFeedbackTargetSemigroup ρ α β γ c₂ o₂ hγ ho₂γ
  have hlyap : ∀ z : (outputFeedbackTargetOp ρ α β γ c₂ o₂ hγ ho₂γ).domain,
      let Az := outputFeedbackTargetOp ρ α β γ c₂ o₂ hγ ho₂γ z
      ⟪Az.fst, (z : OutputFeedbackState).fst⟫_ℝ + M * ⟪Az.snd, (z : OutputFeedbackState).snd⟫_ℝ ≤
        -ω_of *
          (‖(z : OutputFeedbackState).fst‖ ^ 2 + M * ‖(z : OutputFeedbackState).snd‖ ^ 2) := by
    intro z Az
    have hz_mem : (z : OutputFeedbackState) ∈ outputFeedbackTargetDomain c₂ o₂ := by
      rw [← outputFeedbackTargetOp_domain ρ α β γ c₂ o₂ hγ ho₂γ]; exact z.property
    let p : H2Unit × H2Unit :=
      ((outputFeedbackTargetH2Equiv c₂ o₂).symm ⟨(z : OutputFeedbackState), hz_mem⟩ :
        H2Unit × H2Unit)
    have hp_tr := (mem_outputFeedbackTargetH2Submodule_iff c₂ o₂ p).mp
      ((outputFeedbackTargetH2Equiv c₂ o₂).symm ⟨(z : OutputFeedbackState), hz_mem⟩).property
    have hp_val := valH2ProdCLM_coe_outputFeedbackTargetH2Equiv_symm c₂ o₂
      ⟨(z : OutputFeedbackState), hz_mem⟩
    have hp1_val : TauCeti.Wkp.value 2 p.1 = (z : OutputFeedbackState).fst := by
      rw [← hp_val, valH2ProdCLM_apply_fst]
    have hp2_val : TauCeti.Wkp.value 2 p.2 = (z : OutputFeedbackState).snd := by
      rw [← hp_val, valH2ProdCLM_apply_snd]
    have hv1 : valH1 (toH1 p.1) = (z : OutputFeedbackState).fst := (valH1_toH1 p.1).trans hp1_val
    have hv2 : valH1 (toH1 p.2) = (z : OutputFeedbackState).snd := (valH1_toH1 p.2).trans hp2_val
    have hAz_eq : Az = WithLp.toLp 2
        (secondDerivL p.1 + targetCtrlPerturb ρ α β γ c₂ hγ (z : OutputFeedbackState).fst,
          secondDerivL p.2 - (o₂ + ρ) • (z : OutputFeedbackState).snd +
            (α * β) • ellipticOpInv (o₂ + γ) ho₂γ (z : OutputFeedbackState).snd) :=
      outputFeedbackTargetOp_apply ρ α β γ c₂ o₂ hγ ho₂γ z
    have hAz_fst : Az.fst =
        secondDerivL p.1 + targetCtrlPerturb ρ α β γ c₂ hγ (z : OutputFeedbackState).fst := by
      rw [hAz_eq, WithLp.toLp_fst]
    have hAz_snd : Az.snd =
        secondDerivL p.2 - (o₂ + ρ) • (z : OutputFeedbackState).snd +
          (α * β) • ellipticOpInv (o₂ + γ) ho₂γ (z : OutputFeedbackState).snd := by
      rw [hAz_eq, WithLp.toLp_snd]
    have hibp1 : ⟪secondDerivL p.1, (z : OutputFeedbackState).fst⟫_ℝ =
        outputFeedbackTargetBdryH2 c₂ o₂ p.2 *
            evalH1 (toH1 p.1) 1 (right_mem_Icc.2 zero_le_one) -
          ‖derivH1 (toH1 p.1)‖ ^ 2 := by
      rw [← hv1, inner_secondDerivL_valH1 p.1 (toH1 p.1)]
      have h0 : evalDerivH2 p.1 0 (left_mem_Icc.2 zero_le_one) = 0 := by
        have h := hp_tr.1; rwa [neumannTraceL_eq_evalDerivH2] at h
      have h1 : evalDerivH2 p.1 1 (right_mem_Icc.2 zero_le_one) =
          outputFeedbackTargetBdryH2 c₂ o₂ p.2 := by
        have h := hp_tr.2.1; rwa [neumannTraceL_eq_evalDerivH2] at h
      rw [h0, h1, zero_mul, sub_zero, real_inner_self_eq_norm_sq]
    have hpert1 := inner_targetCtrlPart_le (ρ := ρ) (α := α) (β := β) (c₂ := c₂) hγ_pos hγ
      (z : OutputFeedbackState).fst
    have h1_le : ⟪Az.fst, (z : OutputFeedbackState).fst⟫_ℝ ≤
        outputFeedbackTargetBdryH2 c₂ o₂ p.2 *
            evalH1 (toH1 p.1) 1 (right_mem_Icc.2 zero_le_one) -
          ‖derivH1 (toH1 p.1)‖ ^ 2 - c₃ * ‖(z : OutputFeedbackState).fst‖ ^ 2 := by
      rw [hAz_fst, inner_add_left, hibp1]
      dsimp only [c₃]
      linarith
    have he_mem_N : (z : OutputFeedbackState).snd ∈ neumannDomain :=
      (mem_neumannDomain_iff_exists _).mpr ⟨p.2, hp_tr.2.2, hp2_val⟩
    have he_H2_eq : (neumannH2Equiv.symm ⟨(z : OutputFeedbackState).snd, he_mem_N⟩ : H2Unit) =
        p.2 := by
      apply TauCeti.Wkp.ext 2
      exact (value_coe_neumannH2Equiv_symm _).trans hp2_val.symm
    have hAz_snd_coup : Az.snd =
        coupledOp (o₂ + ρ) α β (o₂ + γ) ho₂γ ⟨(z : OutputFeedbackState).snd, he_mem_N⟩ := by
      rw [hAz_snd, coupledOp_apply, laplacianNeumann_apply, he_H2_eq]
    have h2_le : ⟪Az.snd, (z : OutputFeedbackState).snd⟫_ℝ ≤
        -εe * ‖(z : OutputFeedbackState).snd‖ ^ 2 - θ * ‖derivH1 (toH1 p.2)‖ ^ 2 := by
      rw [hAz_snd_coup]
      have h := inner_coupledOp_le_coercive ho₂γ hgap he_mem_N
      dsimp only at h
      rwa [he_H2_eq] at h
    set w1 : ℝ := evalH1 (toH1 p.1) 1 (right_mem_Icc.2 zero_le_one)
    set e1 : ℝ := evalH1 (toH1 p.2) 1 (right_mem_Icc.2 zero_le_one)
    have hbdry_abs : |outputFeedbackTargetBdryH2 c₂ o₂ p.2| ≤
        C1 * ‖(z : OutputFeedbackState).snd‖ + K * |e1| := by
      rw [outputFeedbackTargetBdryH2_eq, hp2_val]
      refine (abs_sub _ _).trans (add_le_add ?_ ?_)
      · exact (outputFeedbackTargetBdryL2Part c₂ o₂).le_opNorm _
      · rw [abs_mul]
    have hbdry_sq : outputFeedbackTargetBdryH2 c₂ o₂ p.2 ^ 2 ≤
        2 * C1 ^ 2 * ‖(z : OutputFeedbackState).snd‖ ^ 2 + 2 * K ^ 2 * e1 ^ 2 := by
      have h1 : outputFeedbackTargetBdryH2 c₂ o₂ p.2 ^ 2 ≤
          (C1 * ‖(z : OutputFeedbackState).snd‖ + K * |e1|) ^ 2 := by
        rw [← sq_abs (outputFeedbackTargetBdryH2 c₂ o₂ p.2)]
        exact pow_le_pow_left₀ (abs_nonneg _) hbdry_abs 2
      have h2 : 0 ≤ (C1 * ‖(z : OutputFeedbackState).snd‖ - K * |e1|) ^ 2 := sq_nonneg _
      have h3 : |e1| ^ 2 = e1 ^ 2 := sq_abs e1
      have h4 : (C1 * ‖(z : OutputFeedbackState).snd‖ + K * |e1|) ^ 2 +
          (C1 * ‖(z : OutputFeedbackState).snd‖ - K * |e1|) ^ 2 =
          2 * C1 ^ 2 * ‖(z : OutputFeedbackState).snd‖ ^ 2 + 2 * K ^ 2 * |e1| ^ 2 := by ring
      rw [h3] at h4
      linarith
    have hprod_le : outputFeedbackTargetBdryH2 c₂ o₂ p.2 * w1 ≤
        (1 / (4 * η)) * outputFeedbackTargetBdryH2 c₂ o₂ p.2 ^ 2 + η * w1 ^ 2 := by
      have hsq : 0 ≤ (outputFeedbackTargetBdryH2 c₂ o₂ p.2 - 2 * η * w1) ^ 2 := sq_nonneg _
      have hmul : 4 * η * (outputFeedbackTargetBdryH2 c₂ o₂ p.2 * w1) ≤
          outputFeedbackTargetBdryH2 c₂ o₂ p.2 ^ 2 + 4 * η ^ 2 * w1 ^ 2 := by linarith
      have hne : (4 * η : ℝ) ≠ 0 := by positivity
      calc outputFeedbackTargetBdryH2 c₂ o₂ p.2 * w1
          = (4 * η * (outputFeedbackTargetBdryH2 c₂ o₂ p.2 * w1)) / (4 * η) := by field_simp [hne]
        _ ≤ (outputFeedbackTargetBdryH2 c₂ o₂ p.2 ^ 2 + 4 * η ^ 2 * w1 ^ 2) / (4 * η) :=
            div_le_div_of_nonneg_right hmul (by positivity)
        _ = (1 / (4 * η)) * outputFeedbackTargetBdryH2 c₂ o₂ p.2 ^ 2 + η * w1 ^ 2 := by
            field_simp [hne]
    have hag_w :=
      evalH1_sq_le_weighted (toH1 p.1) (right_mem_Icc.2 zero_le_one) (inv_pos.mpr hη_pos)
    rw [hv1, inv_inv] at hag_w
    have hη_w1 : η * w1 ^ 2 ≤
        (c₃ / 2) * ‖(z : OutputFeedbackState).fst‖ ^ 2 + ‖derivH1 (toH1 p.1)‖ ^ 2 := by
      have hm := mul_le_mul_of_nonneg_left hag_w hη_pos.le
      have hinv : η * η⁻¹ = 1 := mul_inv_cancel₀ hη_pos.ne'
      have hlin : η * ((1 + η) * ‖(z : OutputFeedbackState).fst‖ ^ 2 +
            η⁻¹ * ‖derivH1 (toH1 p.1)‖ ^ 2) =
          η * (1 + η) * ‖(z : OutputFeedbackState).fst‖ ^ 2 + ‖derivH1 (toH1 p.1)‖ ^ 2 := by
        calc η * ((1 + η) * ‖(z : OutputFeedbackState).fst‖ ^ 2 +
              η⁻¹ * ‖derivH1 (toH1 p.1)‖ ^ 2)
            = η * (1 + η) * ‖(z : OutputFeedbackState).fst‖ ^ 2 +
                (η * η⁻¹) * ‖derivH1 (toH1 p.1)‖ ^ 2 := by ring
          _ = η * (1 + η) * ‖(z : OutputFeedbackState).fst‖ ^ 2 + ‖derivH1 (toH1 p.1)‖ ^ 2 := by
                rw [hinv, one_mul]
      have hcoeff : η * (1 + η) * ‖(z : OutputFeedbackState).fst‖ ^ 2 ≤
          (c₃ / 2) * ‖(z : OutputFeedbackState).fst‖ ^ 2 :=
        mul_le_mul_of_nonneg_right hη_quad (sq_nonneg _)
      linarith
    have hag_e := evalH1_sq_le_two_mul (toH1 p.2) (right_mem_Icc.2 zero_le_one)
    rw [hv2] at hag_e
    have hterm_b : (1 / (4 * η)) * outputFeedbackTargetBdryH2 c₂ o₂ p.2 ^ 2 ≤
        D1 * ‖(z : OutputFeedbackState).snd‖ ^ 2 + D2 * ‖derivH1 (toH1 p.2)‖ ^ 2 := by
      have h1 := mul_le_mul_of_nonneg_left hbdry_sq (show (0 : ℝ) ≤ 1 / (4 * η) by positivity)
      have h2 : 2 * K ^ 2 * e1 ^ 2 ≤
          4 * K ^ 2 * ‖(z : OutputFeedbackState).snd‖ ^ 2 +
            4 * K ^ 2 * ‖derivH1 (toH1 p.2)‖ ^ 2 := by
        have hm := mul_le_mul_of_nonneg_left hag_e (show (0 : ℝ) ≤ 2 * K ^ 2 by positivity)
        linarith
      have h3 := mul_le_mul_of_nonneg_left h2 (show (0 : ℝ) ≤ 1 / (4 * η) by positivity)
      dsimp only [D1, D2]
      linarith
    have hM_inner := mul_le_mul_of_nonneg_left h2_le hM_pos.le
    have h1_c : -(c₃ / 2) * ‖(z : OutputFeedbackState).fst‖ ^ 2 ≤
        -ω_of * ‖(z : OutputFeedbackState).fst‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
    have h2_d : D2 * ‖derivH1 (toH1 p.2)‖ ^ 2 ≤
        M * θ * ‖derivH1 (toH1 p.2)‖ ^ 2 :=
      mul_le_mul_of_nonneg_right hM_D2 (sq_nonneg _)
    have h2_c1 : D1 * ‖(z : OutputFeedbackState).snd‖ ^ 2 ≤
        M * (εe / 2) * ‖(z : OutputFeedbackState).snd‖ ^ 2 :=
      mul_le_mul_of_nonneg_right hM_D1 (sq_nonneg _)
    have hωM_le : ω_of * M ≤ M * (εe / 2) := by
      rw [mul_comm ω_of M]
      exact mul_le_mul_of_nonneg_left hω_εe hM_pos.le
    have h2_c2 : -(M * (εe / 2)) * ‖(z : OutputFeedbackState).snd‖ ^ 2 ≤
        -(ω_of * M) * ‖(z : OutputFeedbackState).snd‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (neg_le_neg hωM_le) (sq_nonneg _)
    linarith [h1_le, hprod_le, hη_w1, hterm_b, hM_inner, h1_c, h2_d, h2_c1, h2_c2]
  let Mt : ℝ := Real.sqrt M
  have hMt_ge_one : 1 ≤ Mt := Real.one_le_sqrt.mpr hM_ge_one
  have hT_gb : T.HasGrowthBound (-ω_of) Mt := by
    refine TauCeti.Semigroups.StronglyContinuousSemigroup.hasGrowthBound_of_bound hMt_ge_one
      fun t ht => ?_
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun z₀ => ?_
    let f : OutputFeedbackState → ℝ := fun z =>
      ‖T.realOperator t z‖ - Mt * Real.exp (-ω_of * t) * ‖z‖
    have hf_cont : Continuous f :=
      ((T.realOperator t).continuous.norm).sub (continuous_const.mul continuous_norm)
    have hf_le : ∀ z ∈ T.domain, f z ≤ 0 := by
      intro z hz
      dsimp only [f]
      let V : ℝ → ℝ := fun s =>
        ‖(T.realOperator s z).fst‖ ^ 2 + M * ‖(T.realOperator s z).snd‖ ^ 2
      let g : ℝ → ℝ := fun s => Real.exp (2 * ω_of * s) * V s
      have hg_deriv : ∀ s ∈ Set.Ici (0 : ℝ),
          HasDerivWithinAt g
            (Real.exp (2 * ω_of * s) *
              (2 * ω_of * V s +
                2 * (⟪(T.generator ⟨T.realOperator s z, (by
                      rw [T.generator_domain]; exact T.realOperator_mem_domain hz)⟩).fst,
                    (T.realOperator s z).fst⟫_ℝ +
                  M * ⟪(T.generator ⟨T.realOperator s z, (by
                      rw [T.generator_domain]; exact T.realOperator_mem_domain hz)⟩).snd,
                    (T.realOperator s z).snd⟫_ℝ))) (Set.Ici 0) s := by
        intro s hs
        have h_orb := T.realOperator_hasDerivWithinAt_Ici ⟨z, hz⟩ hs
        have h_fst := (WithLp.fstL 2 ℝ L2Unit L2Unit).hasFDerivAt.comp_hasDerivWithinAt s h_orb
        have h_snd := (WithLp.sndL 2 ℝ L2Unit L2Unit).hasFDerivAt.comp_hasDerivWithinAt s h_orb
        have h_n1 := HasDerivWithinAt.norm_sq h_fst
        have h_n2 := (HasDerivWithinAt.norm_sq h_snd).const_mul M
        have hV := h_n1.add h_n2
        have h_exp : HasDerivWithinAt (fun r : ℝ => Real.exp (2 * ω_of * r))
            (Real.exp (2 * ω_of * s) * (2 * ω_of)) (Set.Ici 0) s := by
          have hd := ((hasDerivAt_id s).const_mul (2 * ω_of)).exp
          refine (hd.congr_deriv ?_).hasDerivWithinAt
          simp only [id_eq]; ring
        have hprod := h_exp.mul hV
        refine hprod.congr_deriv ?_
        simp only [Function.comp_apply, Pi.add_apply, WithLp.fstL_apply, WithLp.sndL_apply]
        rw [real_inner_comm (T.realOperator s z).fst, real_inner_comm (T.realOperator s z).snd]
        dsimp only [V]
        ring
      have hg_nonpos : ∀ s ∈ Set.Ici (0 : ℝ),
          Real.exp (2 * ω_of * s) *
            (2 * ω_of * V s +
              2 * (⟪(T.generator ⟨T.realOperator s z, (by
                    rw [T.generator_domain]; exact T.realOperator_mem_domain hz)⟩).fst,
                  (T.realOperator s z).fst⟫_ℝ +
                M * ⟪(T.generator ⟨T.realOperator s z, (by
                    rw [T.generator_domain]; exact T.realOperator_mem_domain hz)⟩).snd,
                  (T.realOperator s z).snd⟫_ℝ)) ≤ 0 := by
        intro s _
        refine mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le ?_
        have hmem : T.realOperator s z ∈
            (outputFeedbackTargetOp ρ α β γ c₂ o₂ hγ ho₂γ).domain := by
          rw [← outputFeedbackTargetSemigroup_generator ρ α β γ c₂ o₂ hγ ho₂γ, T.generator_domain]
          exact T.realOperator_mem_domain hz
        have hgen_eq : T.generator ⟨T.realOperator s z, (by
            rw [T.generator_domain]; exact T.realOperator_mem_domain hz)⟩ =
            outputFeedbackTargetOp ρ α β γ c₂ o₂ hγ ho₂γ ⟨T.realOperator s z, hmem⟩ :=
          linearPMap_congr_apply_stab
            (outputFeedbackTargetSemigroup_generator ρ α β γ c₂ o₂ hγ ho₂γ) _ hmem
        rw [hgen_eq]
        have hin := hlyap ⟨T.realOperator s z, hmem⟩
        dsimp only [V] at hin ⊢
        linarith
      have hg_cont : ContinuousOn g (Set.Ici (0 : ℝ)) := by
        have hc_orb := T.realOperator_continuousOn_Ici z
        have hc_fst :=
          ((WithLp.fstL 2 ℝ L2Unit L2Unit).continuous.comp_continuousOn hc_orb).norm.pow 2
        have hc_snd :=
          ((WithLp.sndL 2 ℝ L2Unit L2Unit).continuous.comp_continuousOn hc_orb).norm.pow 2
        refine ContinuousOn.mul
          (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn ?_
        exact hc_fst.add (continuousOn_const.mul hc_snd)
      have hg_anti : AntitoneOn g (Set.Ici (0 : ℝ)) :=
        antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0) hg_cont
          (fun s hs => (hg_deriv s (interior_subset hs)).mono interior_subset)
          (fun s hs => hg_nonpos s (interior_subset hs))
      have hg_le := hg_anti self_mem_Ici ht ht
      simp only [g, V, mul_zero, Real.exp_zero, one_mul, T.realOperator_zero_apply] at hg_le
      have hVt_le : V t ≤ Real.exp (-2 * ω_of * t) * V 0 := by
        have hexp_pos : 0 < Real.exp (2 * ω_of * t) := Real.exp_pos _
        rw [show -2 * ω_of * t = -(2 * ω_of * t) by ring, Real.exp_neg, inv_mul_eq_div,
          le_div_iff₀ hexp_pos, mul_comm]
        simpa only [V, T.realOperator_zero_apply] using hg_le
      have hnorm_t : ‖T.realOperator t z‖ ^ 2 ≤ V t := by
        rw [WithLp.prod_norm_sq_eq_of_L2]
        dsimp only [V]
        have hm := le_mul_of_one_le_left (sq_nonneg ‖(T.realOperator t z).snd‖) hM_ge_one
        linarith
      have hV0_le : V 0 ≤ M * ‖z‖ ^ 2 := by
        rw [WithLp.prod_norm_sq_eq_of_L2]
        dsimp only [V]
        rw [T.realOperator_zero_apply]
        have hm := le_mul_of_one_le_left (sq_nonneg ‖z.fst‖) hM_ge_one
        linarith
      have hsq : ‖T.realOperator t z‖ ^ 2 ≤ (Mt * Real.exp (-ω_of * t) * ‖z‖) ^ 2 := by
        have hMt_sq : Mt ^ 2 = M := Real.sq_sqrt hM_pos.le
        have h1 : ‖T.realOperator t z‖ ^ 2 ≤ Real.exp (-2 * ω_of * t) * (M * ‖z‖ ^ 2) :=
          hnorm_t.trans (hVt_le.trans (mul_le_mul_of_nonneg_left hV0_le (Real.exp_pos _).le))
        calc ‖T.realOperator t z‖ ^ 2
            ≤ Real.exp (-2 * ω_of * t) * (M * ‖z‖ ^ 2) := h1
          _ = Mt ^ 2 * Real.exp ((2 : ℕ) * (-ω_of * t)) * ‖z‖ ^ 2 := by
              rw [hMt_sq, Nat.cast_ofNat, show (2 : ℝ) * (-ω_of * t) = -2 * ω_of * t by ring]; ring
          _ = (Mt * Real.exp (-ω_of * t) * ‖z‖) ^ 2 := by rw [Real.exp_nat_mul]; ring
      have hrt : ‖T.realOperator t z‖ ≤ Mt * Real.exp (-ω_of * t) * ‖z‖ :=
        (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq
      linarith
    have hdense : Dense (T.domain : Set OutputFeedbackState) := T.dense_domain
    have hclosed : IsClosed {z : OutputFeedbackState | f z ≤ 0} :=
      isClosed_le hf_cont continuous_const
    have hall : f z₀ ≤ 0 :=
      (hdense.closure_eq ▸ hclosed.closure_subset_iff.mpr hf_le) (Set.mem_univ z₀)
    dsimp only [f] at hall
    linarith
  have hT_stab : T.IsUniformlyExponentiallyStable :=
    (TauCeti.Semigroups.StronglyContinuousSemigroup.isUniformlyExponentiallyStable_iff T).mpr
      ⟨ω_of, hω_pos, Mt, hT_gb⟩
  have hS_stab :
      (outputFeedbackSemigroup ρ α β γ c₂ o₂ hγ ho₂γ).IsUniformlyExponentiallyStable := by
    rw [outputFeedbackSemigroup_def,
      TauCeti.Semigroups.StronglyContinuousSemigroup.isUniformlyExponentiallyStable_similar]
    exact hT_stab
  let e := (outputFeedbackCoordEquiv c₂ o₂).symm
  let M_of : ℝ := max 1 (‖(e : OutputFeedbackState →L[ℝ] OutputFeedbackState)‖ *
    Mt * ‖(e.symm : OutputFeedbackState →L[ℝ] OutputFeedbackState)‖)
  have hM_of1 : 1 ≤ M_of := le_max_left _ _
  have hS_gb : (outputFeedbackSemigroup ρ α β γ c₂ o₂ hγ ho₂γ).HasGrowthBound (-ω_of) M_of := by
    refine TauCeti.Semigroups.StronglyContinuousSemigroup.hasGrowthBound_of_bound hM_of1
      fun t ht => ?_
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun z => ?_
    rw [outputFeedbackSemigroup_def,
      TauCeti.Semigroups.StronglyContinuousSemigroup.similar_realOperator_apply]
    have h1 : ‖T.realOperator t (e.symm z)‖ ≤
        Mt * Real.exp (-ω_of * t) *
          (‖(e.symm : OutputFeedbackState →L[ℝ] OutputFeedbackState)‖ * ‖z‖) :=
      ((T.realOperator t).le_opNorm _).trans
        (mul_le_mul (hT_gb.bound t ht)
          ((e.symm : OutputFeedbackState →L[ℝ] OutputFeedbackState).le_opNorm z)
          (norm_nonneg _) (by positivity))
    calc ‖e (T.realOperator t (e.symm z))‖
        ≤ ‖(e : OutputFeedbackState →L[ℝ] OutputFeedbackState)‖ *
            ‖T.realOperator t (e.symm z)‖ :=
          (e : OutputFeedbackState →L[ℝ] OutputFeedbackState).le_opNorm _
      _ ≤ ‖(e : OutputFeedbackState →L[ℝ] OutputFeedbackState)‖ *
            (Mt * Real.exp (-ω_of * t) *
              (‖(e.symm : OutputFeedbackState →L[ℝ] OutputFeedbackState)‖ * ‖z‖)) :=
          mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
      _ = (‖(e : OutputFeedbackState →L[ℝ] OutputFeedbackState)‖ * Mt *
            ‖(e.symm : OutputFeedbackState →L[ℝ] OutputFeedbackState)‖) *
            Real.exp (-ω_of * t) * ‖z‖ := by ring
      _ ≤ M_of * Real.exp (-ω_of * t) * ‖z‖ := by
          gcongr; exact le_max_right _ _
  let C_ell : ℝ := max ‖outputFeedbackPlantEllipticL2 β γ hγ‖
    ‖outputFeedbackEstEllipticL2 β γ o₂ hγ ho₂γ‖
  let M_ell : ℝ := C_ell * M_of
  refine ⟨hT_stab, hS_stab, ω_of, M_of, M_ell, hω_pos, hM_of1, by positivity, hS_gb,
    fun z₀ t ht => ?_⟩
  dsimp only
  set z : OutputFeedbackState :=
    (outputFeedbackSemigroup ρ α β γ c₂ o₂ hγ ho₂γ).realOperator t z₀
  have hz_bd : ‖z‖ ≤ M_of * Real.exp (-ω_of * t) * ‖z₀‖ :=
    ((outputFeedbackSemigroup ρ α β γ c₂ o₂ hγ ho₂γ).realOperator t).le_opNorm z₀ |>.trans
      (mul_le_mul_of_nonneg_right (hS_gb.bound t ht) (norm_nonneg z₀))
  have hfst_le : ‖z.fst‖ ≤ ‖z‖ := by
    have hsq : ‖z.fst‖ ^ 2 ≤ ‖z‖ ^ 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2]; linarith [sq_nonneg ‖z.snd‖]
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  have hv_bd : ‖outputFeedbackPlantEllipticL2 β γ hγ z.fst‖ ≤
      M_ell * Real.exp (-ω_of * t) * ‖z₀‖ := by
    calc ‖outputFeedbackPlantEllipticL2 β γ hγ z.fst‖
        ≤ ‖outputFeedbackPlantEllipticL2 β γ hγ‖ * ‖z.fst‖ :=
          (outputFeedbackPlantEllipticL2 β γ hγ).le_opNorm _
      _ ≤ C_ell * ‖z‖ := mul_le_mul (le_max_left _ _) hfst_le (norm_nonneg _) (by positivity)
      _ ≤ C_ell * (M_of * Real.exp (-ω_of * t) * ‖z₀‖) :=
          mul_le_mul_of_nonneg_left hz_bd (by positivity)
      _ = M_ell * Real.exp (-ω_of * t) * ‖z₀‖ := by dsimp only [M_ell]; ring
  have hvHat_bd : ‖outputFeedbackEstEllipticL2 β γ o₂ hγ ho₂γ z‖ ≤
      M_ell * Real.exp (-ω_of * t) * ‖z₀‖ := by
    calc ‖outputFeedbackEstEllipticL2 β γ o₂ hγ ho₂γ z‖
        ≤ ‖outputFeedbackEstEllipticL2 β γ o₂ hγ ho₂γ‖ * ‖z‖ :=
          (outputFeedbackEstEllipticL2 β γ o₂ hγ ho₂γ).le_opNorm _
      _ ≤ C_ell * ‖z‖ := mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)
      _ ≤ C_ell * (M_of * Real.exp (-ω_of * t) * ‖z₀‖) :=
          mul_le_mul_of_nonneg_left hz_bd (by positivity)
      _ = M_ell * Real.exp (-ω_of * t) * ‖z₀‖ := by dsimp only [M_ell]; ring
  exact ⟨hz_bd, hv_bd, hvHat_bd⟩

private lemma coupledEigenvalue_obs_neg_of_erfi_cond
    {ρ α β γ c₂ o₂ : ℝ} (hγ_pos : 0 < γ) (hc₂_pos : 0 < c₂) (ho₂_pos : 0 < o₂)
    (hαβ_neg : α * β < 0)
    (herfi : (|α * β| / γ) *
      (1 + √(c₂ * Real.pi / 8) *
        (Real.erfi √(c₂ / 2) * TauCeti.Real.erf √(c₂ / 2)) ^ ((1 : ℝ) / 2)) ^ 2 < c₂ + ρ)
    (hobs_crit : α * β < (o₂ + ρ) * (o₂ + γ)) :
    ∀ n : ℕ, coupledEigenvalue (o₂ + ρ) α β (o₂ + γ) n < 0 := by
  have ho₂γ_pos : 0 < o₂ + γ := add_pos ho₂_pos hγ_pos
  let B : ℝ := √(c₂ * Real.pi / 8) *
    (Real.erfi √(c₂ / 2) * TauCeti.Real.erf √(c₂ / 2)) ^ ((1 : ℝ) / 2)
  have hB0 : 0 ≤ B := by
    have he1 : 0 ≤ Real.erfi √(c₂ / 2) := Real.erfi_nonneg (Real.sqrt_nonneg _)
    have he2 : 0 ≤ TauCeti.Real.erf √(c₂ / 2) := TauCeti.Real.erf_nonneg (Real.sqrt_nonneg _)
    positivity
  intro n
  by_contra! hnonneg
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [coupledEigenvalue_def, Nat.cast_zero, zero_mul, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, add_zero, sub_zero] at hnonneg
    have hlt : α * β / (o₂ + γ) < o₂ + ρ := (div_lt_iff₀ ho₂γ_pos).mpr hobs_crit
    linarith
  · have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
    have hnpi : (3 : ℝ) < (n : ℝ) * Real.pi := by nlinarith only [hpi3, hn1]
    have hnsq : (9 : ℝ) < ((n : ℝ) * Real.pi) ^ 2 := by nlinarith only [hnpi]
    have hden : 0 < o₂ + γ + ((n : ℝ) * Real.pi) ^ 2 := by positivity
    have hfrac_neg : α * β / (o₂ + γ + ((n : ℝ) * Real.pi) ^ 2) < 0 :=
      div_neg_of_neg_of_pos hαβ_neg hden
    rw [coupledEigenvalue_def] at hnonneg
    have ho₂ρ_lt : o₂ + ρ < -9 := by linarith only [hnonneg, hfrac_neg, hnsq]
    have hρ_lt : ρ < -9 := by linarith only [ho₂ρ_lt, ho₂_pos]
    have hprod_lt : (o₂ + ρ) * (o₂ + γ) < -9 * (o₂ + γ) :=
      mul_lt_mul_of_pos_right ho₂ρ_lt ho₂γ_pos
    have hαβ_lt : α * β < -9 * (o₂ + γ) := hobs_crit.trans hprod_lt
    have habs_gt : 9 * γ < |α * β| := by
      rw [abs_of_neg hαβ_neg]; linarith only [hαβ_lt, ho₂_pos]
    have hdiv_gt : 9 < |α * β| / γ := (lt_div_iff₀ hγ_pos).mpr habs_gt
    have hone_le_sq : 1 ≤ (1 + B) ^ 2 := by nlinarith only [hB0]
    have hc₂_gt : 18 < c₂ := by
      have h9_lt : 9 < (|α * β| / γ) * (1 + B) ^ 2 := by
        calc (9 : ℝ) = 9 * 1 := by ring
          _ ≤ 9 * (1 + B) ^ 2 := by linarith only [hone_le_sq]
          _ < (|α * β| / γ) * (1 + B) ^ 2 :=
              mul_lt_mul_of_pos_right hdiv_gt (by positivity)
      have herfiB : (|α * β| / γ) * (1 + B) ^ 2 < c₂ + ρ := herfi
      linarith only [h9_lt, herfiB, hρ_lt]
    let x : ℝ := √(c₂ / 2)
    have hx3 : 3 < x := (Real.lt_sqrt (by norm_num)).mpr (by linarith only [hc₂_gt])
    have hx0 : 0 ≤ x := by linarith only [hx3]
    have herf_ge : 4 / (3 * √Real.pi) ≤ TauCeti.Real.erf x := by
      have hint1 : (2 / 3 : ℝ) ≤ ∫ t in (0 : ℝ)..1, Real.exp (-t ^ 2) := by
        have hpoly : ∫ t in (0 : ℝ)..1, (1 - t ^ 2 : ℝ) = 2 / 3 := by
          rw [intervalIntegral.integral_sub (continuous_const.intervalIntegrable 0 1)
              ((by fun_prop : Continuous fun t : ℝ => t ^ 2).intervalIntegrable 0 1),
            intervalIntegral.integral_const, integral_pow]
          norm_num
        rw [← hpoly]
        refine intervalIntegral.integral_mono_on zero_le_one
          ((by fun_prop : Continuous fun t : ℝ => 1 - t ^ 2).intervalIntegrable 0 1)
          ((by fun_prop : Continuous fun t : ℝ => Real.exp (-t ^ 2)).intervalIntegrable 0 1)
          fun t _ => by linarith [Real.add_one_le_exp (-t ^ 2)]
      have hintx : ∫ t in (0 : ℝ)..1, Real.exp (-t ^ 2) ≤
          ∫ t in (0 : ℝ)..x, Real.exp (-t ^ 2) := by
        have hcont : Continuous (fun t : ℝ => Real.exp (-t ^ 2)) := by fun_prop
        have hadj := intervalIntegral.integral_add_adjacent_intervals
          (hcont.intervalIntegrable (μ := volume) 0 1)
          (hcont.intervalIntegrable (μ := volume) 1 x)
        have htail : 0 ≤ ∫ t in (1 : ℝ)..x, Real.exp (-t ^ 2) :=
          intervalIntegral.integral_nonneg (by linarith only [hx3]) fun t _ => (Real.exp_pos _).le
        linarith only [hadj, htail]
      rw [TauCeti.Real.erf_def]
      calc 4 / (3 * √Real.pi)
          = 2 / √Real.pi * (2 / 3) := by ring
        _ ≤ 2 / √Real.pi * ∫ t in (0 : ℝ)..x, Real.exp (-t ^ 2) :=
            mul_le_mul_of_nonneg_left (hint1.trans hintx) (by positivity)
    have herfi_ge : 2 * x ^ 3 / (3 * √Real.pi) ≤ Real.erfi x := by
      have hint : x ^ 3 / 3 ≤ ∫ t in (0 : ℝ)..x, Real.exp (t ^ 2) := by
        have hpoly : ∫ t in (0 : ℝ)..x, (t ^ 2 : ℝ) = x ^ 3 / 3 := by
          rw [integral_pow]; norm_num
        rw [← hpoly]
        refine intervalIntegral.integral_mono_on hx0
          ((by fun_prop : Continuous fun t : ℝ => t ^ 2).intervalIntegrable 0 x)
          ((by fun_prop : Continuous fun t : ℝ => Real.exp (t ^ 2)).intervalIntegrable 0 x)
          fun t _ => by linarith [Real.add_one_le_exp (t ^ 2)]
      rw [Real.erfi_def]
      calc 2 * x ^ 3 / (3 * √Real.pi)
          = 2 / √Real.pi * (x ^ 3 / 3) := by ring
        _ ≤ 2 / √Real.pi * ∫ t in (0 : ℝ)..x, Real.exp (t ^ 2) :=
            mul_le_mul_of_nonneg_left hint (by positivity)
    have hprod_ge : 8 * x ^ 3 / (9 * Real.pi) ≤ Real.erfi x * TauCeti.Real.erf x := by
      have hmul := mul_le_mul herfi_ge herf_ge (by positivity) (Real.erfi_nonneg hx0)
      have hpi_ne : √Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
      calc 8 * x ^ 3 / (9 * Real.pi)
          = (2 * x ^ 3 / (3 * √Real.pi)) * (4 / (3 * √Real.pi)) := by
              field_simp [hpi_ne]; rw [Real.sq_sqrt Real.pi_pos.le]; ring
        _ ≤ Real.erfi x * TauCeti.Real.erf x := hmul
    have hBsq_eq : B ^ 2 = (c₂ * Real.pi / 8) * (Real.erfi x * TauCeti.Real.erf x) := by
      dsimp only [B, x]
      rw [mul_pow, Real.sq_sqrt (by positivity), ← Real.sqrt_eq_rpow, Real.sq_sqrt]
      exact mul_nonneg (Real.erfi_nonneg (Real.sqrt_nonneg _))
        (TauCeti.Real.erf_nonneg (Real.sqrt_nonneg _))
    have hBsq_ge : 3 * c₂ ≤ B ^ 2 := by
      have hx3_pow : (27 : ℝ) < x ^ 3 := by
        have hx2 : (9 : ℝ) < x ^ 2 := by nlinarith only [hx3]
        have hx3_eq : x ^ 3 = x * x ^ 2 := by ring
        nlinarith only [hx3, hx2, hx3_eq]
      have hc1 : 3 * c₂ ≤ c₂ * x ^ 3 / 9 := by
        have hlt : c₂ * 27 < c₂ * x ^ 3 := mul_lt_mul_of_pos_left hx3_pow hc₂_pos
        linarith only [hlt]
      have hc2 : c₂ * x ^ 3 / 9 = (c₂ * Real.pi / 8) * (8 * x ^ 3 / (9 * Real.pi)) := by
        field_simp [Real.pi_ne_zero]
      have hc3 : (c₂ * Real.pi / 8) * (8 * x ^ 3 / (9 * Real.pi)) ≤ B ^ 2 := by
        rw [hBsq_eq]
        exact mul_le_mul_of_nonneg_left hprod_ge (by positivity)
      linarith only [hc1, hc2, hc3]
    have hBsq_le : B ^ 2 ≤ (1 + B) ^ 2 := pow_le_pow_left₀ hB0 (by linarith only) 2
    have h27 : 27 * c₂ ≤ (|α * β| / γ) * (1 + B) ^ 2 := by
      calc 27 * c₂ = 9 * (3 * c₂) := by ring
        _ ≤ 9 * B ^ 2 := by linarith only [hBsq_ge]
        _ ≤ 9 * (1 + B) ^ 2 := by linarith only [hBsq_le]
        _ ≤ (|α * β| / γ) * (1 + B) ^ 2 := mul_le_mul_of_nonneg_right hdiv_gt.le (sq_nonneg _)
    have herfiB : (|α * β| / γ) * (1 + B) ^ 2 < c₂ + ρ := herfi
    linarith only [h27, herfiB, hc₂_pos, hρ_lt]

/-- Under $\gamma > 0$, $c_2 > 0$, $o_2 > 0$, the explicit `erfi`-`erf` state-feedback criterion
`\eqref{bound on c1}`, and $(o_2 + \rho)(o_2 + \gamma) > \alpha \beta$ (`\eqref{critera for c1}`),
the closed-loop output-feedback semigroup `outputFeedbackSemigroup` is uniformly exponentially
stable and both parabolic and elliptic states decay exponentially in $L^2(0, 1)$. -/
theorem outputFeedbackSemigroup_isUniformlyExponentiallyStable_of_erfi_and_pos
    {ρ α β γ c₂ o₂ : ℝ} (hγ_pos : 0 < γ) (hc₂_pos : 0 < c₂) (ho₂_pos : 0 < o₂)
    (herfi : (|α * β| / γ) *
      (1 + √(c₂ * Real.pi / 8) *
        (Real.erfi √(c₂ / 2) * TauCeti.Real.erf √(c₂ / 2)) ^ ((1 : ℝ) / 2)) ^ 2 < c₂ + ρ)
    (hobs_crit : α * β < (o₂ + ρ) * (o₂ + γ)) :
    let hγ : ∀ n : ℕ, γ ≠ -((n : ℝ) * Real.pi) ^ 2 := fun n h => by
      linarith [sq_nonneg ((n : ℝ) * Real.pi)]
    let ho₂γ : ∀ n : ℕ, o₂ + γ ≠ -((n : ℝ) * Real.pi) ^ 2 := fun n h => by
      linarith [sq_nonneg ((n : ℝ) * Real.pi)]
    (outputFeedbackTargetSemigroup ρ α β γ c₂ o₂ hγ ho₂γ).IsUniformlyExponentiallyStable ∧
      (outputFeedbackSemigroup ρ α β γ c₂ o₂ hγ ho₂γ).IsUniformlyExponentiallyStable ∧
      (∃ (ω_of M_of M_ell : ℝ), 0 < ω_of ∧ 1 ≤ M_of ∧ 0 ≤ M_ell ∧
        (outputFeedbackSemigroup ρ α β γ c₂ o₂ hγ ho₂γ).HasGrowthBound (-ω_of) M_of ∧
        ∀ (z₀ : OutputFeedbackState) {t : ℝ}, 0 ≤ t →
          let z := (outputFeedbackSemigroup ρ α β γ c₂ o₂ hγ ho₂γ).realOperator t z₀
          ‖z‖ ≤ M_of * Real.exp (-ω_of * t) * ‖z₀‖ ∧
          ‖outputFeedbackPlantEllipticL2 β γ hγ z.fst‖ ≤ M_ell * Real.exp (-ω_of * t) * ‖z₀‖ ∧
          ‖outputFeedbackEstEllipticL2 β γ o₂ hγ ho₂γ z‖ ≤
            M_ell * Real.exp (-ω_of * t) * ‖z₀‖) := by
  intro hγ ho₂γ
  have ho₂γ_pos : 0 < o₂ + γ := add_pos ho₂_pos hγ_pos
  let B : ℝ := √(c₂ * Real.pi / 8) *
    (Real.erfi √(c₂ / 2) * TauCeti.Real.erf √(c₂ / 2)) ^ ((1 : ℝ) / 2)
  have hB0 : 0 ≤ B := by
    have he1 : 0 ≤ Real.erfi √(c₂ / 2) := Real.erfi_nonneg (Real.sqrt_nonneg _)
    have he2 : 0 ≤ TauCeti.Real.erf √(c₂ / 2) := TauCeti.Real.erf_nonneg (Real.sqrt_nonneg _)
    positivity
  have hk_le : 1 + ‖volterraKaCLM c₂‖ ≤ 1 + B := by
    gcongr; exact norm_volterraKaCLM_le hc₂_pos
  have hl_le : 1 + ‖volterraLaCLM c₂‖ ≤ 1 + B := by
    gcongr; exact norm_volterraLaCLM_le hc₂_pos
  have hprod_le : (1 + ‖volterraLaCLM c₂‖) * (1 + ‖volterraKaCLM c₂‖) ≤ (1 + B) ^ 2 := by
    rw [sq]; exact mul_le_mul hl_le hk_le (by positivity) (by linarith)
  have hctrl :
      (|α * β| / γ) * (1 + ‖volterraLaCLM c₂‖) * (1 + ‖volterraKaCLM c₂‖) < c₂ + ρ := by
    have hmul := mul_le_mul_of_nonneg_left hprod_le (show 0 ≤ |α * β| / γ by positivity)
    rw [← mul_assoc] at hmul
    exact hmul.trans_lt herfi
  have hobs : ∀ n : ℕ, coupledEigenvalue (o₂ + ρ) α β (o₂ + γ) n < 0 := by
    by_cases hαβ : 0 ≤ α * β
    · have hobs_stab := (obs2ErrSemigroup_isUniformlyExponentiallyStable_iff_of_pos
        ρ α β γ o₂ ho₂γ_pos hαβ).mpr hobs_crit
      exact (obs2ErrSemigroup_isUniformlyExponentiallyStable_iff ρ α β γ o₂ ho₂γ).mp hobs_stab
    · exact coupledEigenvalue_obs_neg_of_erfi_cond
        hγ_pos hc₂_pos ho₂_pos (lt_of_not_ge hαβ) herfi hobs_crit
  exact outputFeedbackSemigroup_isUniformlyExponentiallyStable_of_cond hγ_pos hγ ho₂γ hctrl hobs

/-! ### 3. Instability when an observer-error eigenvalue is nonnegative, counterexample,
and §4.1 numerical witness -/

/-- Because the observer estimation error $\tilde{e}$ evolves autonomously under
`coupledOp (o₂ + ρ) α β (o₂ + γ)`, any nonnegative eigenvalue
`coupledEigenvalue (o₂ + ρ) α β (o₂ + γ) n ≥ 0` prevents uniform exponential stability of both
`outputFeedbackTargetSemigroup` and `outputFeedbackSemigroup`. -/
theorem not_isUniformlyExponentiallyStable_outputFeedbackSemigroup_of_eigenvalue_nonneg
    {ρ α β γ c₂ o₂ : ℝ} (hγ : ∀ n : ℕ, γ ≠ -((n : ℝ) * Real.pi) ^ 2)
    (ho₂γ : ∀ n : ℕ, o₂ + γ ≠ -((n : ℝ) * Real.pi) ^ 2) {n : ℕ}
    (hlam : 0 ≤ coupledEigenvalue (o₂ + ρ) α β (o₂ + γ) n) :
    ¬ (outputFeedbackTargetSemigroup ρ α β γ c₂ o₂ hγ ho₂γ).IsUniformlyExponentiallyStable ∧
      ¬ (outputFeedbackSemigroup ρ α β γ c₂ o₂ hγ ho₂γ).IsUniformlyExponentiallyStable := by
  let T := outputFeedbackTargetSemigroup ρ α β γ c₂ o₂ hγ ho₂γ
  have hnot_T : ¬ T.IsUniformlyExponentiallyStable := by
    intro hstab
    let eH2 : H2Unit := (neumannH2Equiv.symm
      ⟨cosineBasisFun n, cosineBasisFun_mem_neumannDomain n⟩ : H2Unit)
    have he_tr : neumannTraceL eH2 = (0, 0) :=
      (mem_neumannH2Submodule_iff eH2).mp
        (neumannH2Equiv.symm ⟨cosineBasisFun n, cosineBasisFun_mem_neumannDomain n⟩).property
    have he_val : TauCeti.Wkp.value 2 eH2 = cosineBasisFun n :=
      value_coe_neumannH2Equiv_symm ⟨cosineBasisFun n, cosineBasisFun_mem_neumannDomain n⟩
    let β₁ : ℝ := outputFeedbackTargetBdryH2 c₂ o₂ eH2
    obtain ⟨b, -, hb_tr, -⟩ := exists_robinBoundaryBump (ε := 1) zero_lt_one
    let wH2 : H2Unit := β₁ • b
    have hw_tr : neumannTraceL wH2 = (0, β₁) := by
      dsimp only [wH2]
      rw [map_smul, hb_tr]
      refine Prod.ext ?_ ?_
      · change β₁ * 0 = 0; ring
      · change β₁ * 1 = β₁; ring
    let z₀ : OutputFeedbackState := valH2ProdCLM (wH2, eH2)
    have hz₀_mem : z₀ ∈ outputFeedbackTargetDomain c₂ o₂ :=
      (mem_outputFeedbackTargetDomain_iff_exists c₂ o₂ z₀).mpr
        ⟨wH2, eH2, congrArg Prod.fst hw_tr, congrArg Prod.snd hw_tr, he_tr,
          (valH2ProdCLM_apply_fst (wH2, eH2)).symm, (valH2ProdCLM_apply_snd (wH2, eH2)).symm⟩
    have hz₀_dom : z₀ ∈ T.domain := by
      rw [← T.generator_domain, outputFeedbackTargetSemigroup_generator,
        outputFeedbackTargetOp_domain]
      exact hz₀_mem
    have hz₀_snd : z₀.snd = cosineBasisFun n := by
      dsimp only [z₀]; rw [valH2ProdCLM_apply_snd, he_val]
    let lam : ℝ := coupledEigenvalue (o₂ + ρ) α β (o₂ + γ) n
    let φ : ℝ → ℝ := fun s => ⟪(T.realOperator s z₀).snd, cosineBasisFun n⟫_ℝ
    let ψ : ℝ → ℝ := fun s => Real.exp (-lam * s) * φ s
    have hψ_deriv : ∀ s ∈ Set.Ici (0 : ℝ), HasDerivWithinAt ψ 0 (Set.Ici 0) s := by
      intro s hs
      have h_orb := T.realOperator_hasDerivWithinAt_Ici ⟨z₀, hz₀_dom⟩ hs
      have h_snd := (WithLp.sndL 2 ℝ L2Unit L2Unit).hasFDerivAt.comp_hasDerivWithinAt s h_orb
      have h_φ : HasDerivWithinAt φ
          ⟪(T.generator ⟨T.realOperator s z₀, by
            rw [T.generator_domain]; exact T.realOperator_mem_domain hz₀_dom⟩).snd,
            cosineBasisFun n⟫_ℝ (Set.Ici 0) s := by
        have hd := HasDerivWithinAt.inner ℝ h_snd (hasDerivWithinAt_const s _ (cosineBasisFun n))
        refine hd.congr_deriv ?_
        simp only [Function.comp_apply, WithLp.sndL_apply, inner_zero_right, zero_add]
      have h_gen_inner :
          ⟪(T.generator ⟨T.realOperator s z₀, by
            rw [T.generator_domain]; exact T.realOperator_mem_domain hz₀_dom⟩).snd,
            cosineBasisFun n⟫_ℝ = lam * φ s := by
        have hmem : T.realOperator s z₀ ∈
            (outputFeedbackTargetOp ρ α β γ c₂ o₂ hγ ho₂γ).domain := by
          rw [← outputFeedbackTargetSemigroup_generator ρ α β γ c₂ o₂ hγ ho₂γ, T.generator_domain]
          exact T.realOperator_mem_domain hz₀_dom
        have hgen_eq : T.generator ⟨T.realOperator s z₀, by
            rw [T.generator_domain]; exact T.realOperator_mem_domain hz₀_dom⟩ =
            outputFeedbackTargetOp ρ α β γ c₂ o₂ hγ ho₂γ ⟨T.realOperator s z₀, hmem⟩ :=
          linearPMap_congr_apply_stab
            (outputFeedbackTargetSemigroup_generator ρ α β γ c₂ o₂ hγ ho₂γ) _ hmem
        rw [hgen_eq, outputFeedbackTargetOp_apply, WithLp.toLp_snd]
        have hz_mem_t : T.realOperator s z₀ ∈ outputFeedbackTargetDomain c₂ o₂ := by
          rwa [← outputFeedbackTargetOp_domain ρ α β γ c₂ o₂ hγ ho₂γ]
        set p : H2Unit × H2Unit :=
          ((outputFeedbackTargetH2Equiv c₂ o₂).symm ⟨T.realOperator s z₀, hz_mem_t⟩ :
            H2Unit × H2Unit)
        have hp_tr := (mem_outputFeedbackTargetH2Submodule_iff c₂ o₂ p).mp
          ((outputFeedbackTargetH2Equiv c₂ o₂).symm ⟨T.realOperator s z₀, hz_mem_t⟩).property
        have hp2_val : TauCeti.Wkp.value 2 p.2 = (T.realOperator s z₀).snd := by
          rw [← valH2ProdCLM_apply_snd p,
            valH2ProdCLM_coe_outputFeedbackTargetH2Equiv_symm c₂ o₂ ⟨T.realOperator s z₀, hz_mem_t⟩]
        have he_mem_N : (T.realOperator s z₀).snd ∈ neumannDomain :=
          (mem_neumannDomain_iff_exists _).mpr ⟨p.2, hp_tr.2.2, hp2_val⟩
        have he_H2_eq : (neumannH2Equiv.symm ⟨(T.realOperator s z₀).snd, he_mem_N⟩ : H2Unit) =
            p.2 := by
          apply TauCeti.Wkp.ext 2
          exact (value_coe_neumannH2Equiv_symm _).trans hp2_val.symm
        have hcoup : secondDerivL p.2 - (o₂ + ρ) • (T.realOperator s z₀).snd +
            (α * β) • ellipticOpInv (o₂ + γ) ho₂γ (T.realOperator s z₀).snd =
            coupledOp (o₂ + ρ) α β (o₂ + γ) ho₂γ ⟨(T.realOperator s z₀).snd, he_mem_N⟩ := by
          rw [coupledOp_apply, laplacianNeumann_apply, he_H2_eq]
        rw [hcoup, inner_coupledOp_cosineBasisFun, cosineCoeff_def, real_inner_comm]
      rw [h_gen_inner] at h_φ
      have h_exp : HasDerivWithinAt (fun r : ℝ => Real.exp (-lam * r))
          (Real.exp (-lam * s) * (-lam)) (Set.Ici 0) s := by
        have hd := ((hasDerivAt_id s).const_mul (-lam)).exp
        refine (hd.congr_deriv ?_).hasDerivWithinAt
        simp only [id_eq]; ring
      have hprod := h_exp.mul h_φ
      refine hprod.congr_deriv ?_
      ring
    have hψ_cont : ContinuousOn ψ (Set.Ici (0 : ℝ)) := by
      have hc_orb := T.realOperator_continuousOn_Ici z₀
      have hc_snd := (WithLp.sndL 2 ℝ L2Unit L2Unit).continuous.comp_continuousOn hc_orb
      exact (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
        (hc_snd.inner continuousOn_const)
    have hψ_const : ∀ t : ℝ, 0 ≤ t → ψ t = ψ 0 := fun t ht => by
      have hmono : MonotoneOn ψ (Set.Ici (0 : ℝ)) :=
        monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0) hψ_cont
          (fun s hs => (hψ_deriv s (interior_subset hs)).mono interior_subset)
          (fun _ _ => le_rfl)
      have hanti : AntitoneOn ψ (Set.Ici (0 : ℝ)) :=
        antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0) hψ_cont
          (fun s hs => (hψ_deriv s (interior_subset hs)).mono interior_subset)
          (fun _ _ => le_rfl)
      exact le_antisymm (hanti self_mem_Ici ht ht) (hmono self_mem_Ici ht ht)
    have hψ0 : ψ 0 = 1 := by
      dsimp only [ψ, φ]
      rw [mul_zero, Real.exp_zero, one_mul, T.realOperator_zero_apply, hz₀_snd,
        real_inner_self_eq_norm_sq, orthonormal_cosineBasisFun.norm_eq_one n, one_pow]
    have hφ_ge : ∀ t : ℝ, 0 ≤ t → 1 ≤ φ t := fun t ht => by
      have h1 : Real.exp (-lam * t) * φ t = 1 := (hψ_const t ht).trans hψ0
      have h2 : φ t = Real.exp (lam * t) := by
        have hexp_ne : Real.exp (-lam * t) ≠ 0 := (Real.exp_pos _).ne'
        calc φ t = Real.exp (lam * t) * (Real.exp (-lam * t) * φ t) := by
              rw [← mul_assoc, ← Real.exp_add, show lam * t + -lam * t = 0 by ring,
                Real.exp_zero, one_mul]
          _ = Real.exp (lam * t) := by rw [h1, mul_one]
      rw [h2]
      exact Real.one_le_exp (mul_nonneg hlam ht)
    have hz₀_pos : 0 < ‖z₀‖ := by
      have h1 : 1 ^ 2 ≤ ‖z₀‖ ^ 2 := by
        rw [one_pow, WithLp.prod_norm_sq_eq_of_L2, hz₀_snd,
          orthonormal_cosineBasisFun.norm_eq_one n, one_pow]
        linarith [sq_nonneg ‖z₀.fst‖]
      exact zero_lt_one.trans_le ((sq_le_sq₀ zero_le_one (norm_nonneg z₀)).mp h1)
    have hnorm_ge : ∀ t : ℝ, 0 ≤ t → 1 / ‖z₀‖ ≤ ‖T.realOperator t‖ := fun t ht => by
      have h1 : 1 ≤ ‖(T.realOperator t z₀).snd‖ := by
        have hcs := le_abs_self (φ t) |>.trans (abs_real_inner_le_norm _ _)
        rw [orthonormal_cosineBasisFun.norm_eq_one n, mul_one] at hcs
        exact (hφ_ge t ht).trans hcs
      have h2 : ‖(T.realOperator t z₀).snd‖ ≤ ‖T.realOperator t z₀‖ := by
        have hsq : ‖(T.realOperator t z₀).snd‖ ^ 2 ≤ ‖T.realOperator t z₀‖ ^ 2 := by
          rw [WithLp.prod_norm_sq_eq_of_L2]; linarith [sq_nonneg ‖(T.realOperator t z₀).fst‖]
        exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
      have h3 : 1 ≤ ‖T.realOperator t‖ * ‖z₀‖ :=
        h1.trans (h2.trans ((T.realOperator t).le_opNorm z₀))
      exact (div_le_iff₀ hz₀_pos).mpr h3
    have htend := hstab.tendsto_norm_atTop_zero
    rw [Metric.tendsto_nhds] at htend
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (htend (1 / (2 * ‖z₀‖)) (by positivity))
    have hlt := hN N le_rfl
    have hg := hnorm_ge (N : ℝ) N.coe_nonneg
    rw [T.realOperator_coe] at hg
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hlt
    have hhalf : 1 / (2 * ‖z₀‖) < 1 / ‖z₀‖ := by
      rw [div_lt_div_iff₀ (by positivity) hz₀_pos]
      linarith
    linarith
  have hnot_S :
      ¬ (outputFeedbackSemigroup ρ α β γ c₂ o₂ hγ ho₂γ).IsUniformlyExponentiallyStable := by
    rw [outputFeedbackSemigroup_def,
      TauCeti.Semigroups.StronglyContinuousSemigroup.isUniformlyExponentiallyStable_similar]
    exact hnot_T
  exact ⟨hnot_T, hnot_S⟩

/-- Counterexample (`γ < 0`, `o₂ + γ < 0`) showing that the unguarded explicit control and
two-measurement observer inequalities alone do not imply exponential stability of
`outputFeedbackSemigroup` when `0 < γ` is omitted: for `ρ = -3, α = 1, β = 1, γ = -2, o₂ = 1,
c₂ = 4`, both inequalities hold strictly (with `0 < o₂` and `0 < c₂`), yet
`coupledEigenvalue (o₂ + ρ) α β (o₂ + γ) 0 = 1 > 0` makes `outputFeedbackSemigroup` unstable. -/
theorem outputFeedback_counterexample_neg_shifted_gamma :
    ∃ (ρ α β γ c₂ o₂ : ℝ) (hγ : ∀ n : ℕ, γ ≠ -((n : ℝ) * Real.pi) ^ 2)
      (ho₂γ : ∀ n : ℕ, o₂ + γ ≠ -((n : ℝ) * Real.pi) ^ 2),
      0 < c₂ ∧ 0 < o₂ ∧ α ≠ 0 ∧ β ≠ 0 ∧
        (|α * β| / γ) *
          (1 + √(c₂ * Real.pi / 8) *
            (Real.erfi √(c₂ / 2) * TauCeti.Real.erf √(c₂ / 2)) ^ ((1 : ℝ) / 2)) ^ 2 < c₂ + ρ ∧
        α * β < (o₂ + ρ) * (o₂ + γ) ∧
        0 < coupledEigenvalue (o₂ + ρ) α β (o₂ + γ) 0 ∧
        ¬ (outputFeedbackSemigroup ρ α β γ c₂ o₂ hγ ho₂γ).IsUniformlyExponentiallyStable := by
  have hγ : ∀ n : ℕ, (-2 : ℝ) ≠ -((n : ℝ) * Real.pi) ^ 2 := fun n h => by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · norm_num at h
    · have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
      have h1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
      have h3 : (3 : ℝ) < (n : ℝ) * Real.pi := by nlinarith
      have hsq : (9 : ℝ) < ((n : ℝ) * Real.pi) ^ 2 := by nlinarith
      linarith
  have ho₂γ : ∀ n : ℕ, (1 : ℝ) + (-2 : ℝ) ≠ -((n : ℝ) * Real.pi) ^ 2 := fun n h => by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · norm_num at h
    · have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
      have h1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
      have h3 : (3 : ℝ) < (n : ℝ) * Real.pi := by nlinarith
      have hsq : (9 : ℝ) < ((n : ℝ) * Real.pi) ^ 2 := by nlinarith
      linarith
  have herfi : (|(1 : ℝ) * 1| / (-2 : ℝ)) *
      (1 + √((4 : ℝ) * Real.pi / 8) *
        (Real.erfi √((4 : ℝ) / 2) * TauCeti.Real.erf √((4 : ℝ) / 2)) ^ ((1 : ℝ) / 2)) ^ 2 <
      (4 : ℝ) + (-3 : ℝ) := by
    have hneg : |(1 : ℝ) * 1| / (-2 : ℝ) ≤ 0 := by norm_num
    have hnonpos : (|(1 : ℝ) * 1| / (-2 : ℝ)) *
        (1 + √((4 : ℝ) * Real.pi / 8) *
          (Real.erfi √((4 : ℝ) / 2) * TauCeti.Real.erf √((4 : ℝ) / 2)) ^
            ((1 : ℝ) / 2)) ^ 2 ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hneg (sq_nonneg _)
    linarith
  have hlam0 : 0 < coupledEigenvalue ((1 : ℝ) + (-3 : ℝ)) 1 1 ((1 : ℝ) + (-2 : ℝ)) 0 := by
    simp only [coupledEigenvalue_def, Nat.cast_zero, zero_mul, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, add_zero, sub_zero]
    norm_num
  have hnot := (not_isUniformlyExponentiallyStable_outputFeedbackSemigroup_of_eigenvalue_nonneg
    (c₂ := 4) hγ ho₂γ hlam0.le).2
  exact ⟨-3, 1, 1, -2, 4, 1, hγ, ho₂γ, by norm_num, by norm_num, by norm_num, by norm_num,
    herfi, by norm_num, hlam0, hnot⟩

/-- Concrete parameter witness (`γ = 1/4, ρ = 1/3, α = 1/4, β = 1/2`, `c₂ = 13/15`, `o₂ = 3`):
the open-loop system `coupledSemigroup` is unstable, whereas `c₂ = 13/15` satisfies the explicit
`erfi`-`erf` control bound and `o₂ = 3` satisfies `(o₂ + ρ)(o₂ + γ) > α * β`, yielding uniform
exponential stability of `outputFeedbackSemigroup`. -/
theorem outputFeedback_sim_witness :
    let hγ : ∀ n : ℕ, (1 / 4 : ℝ) ≠ -((n : ℝ) * Real.pi) ^ 2 := fun n h => by
      linarith [sq_nonneg ((n : ℝ) * Real.pi)]
    let ho₂γ : ∀ n : ℕ, (3 : ℝ) + 1 / 4 ≠ -((n : ℝ) * Real.pi) ^ 2 := fun n h => by
      linarith [sq_nonneg ((n : ℝ) * Real.pi)]
    ¬ (coupledSemigroup (1 / 3) (1 / 4) (1 / 2) (1 / 4) hγ).IsUniformlyExponentiallyStable ∧
      (|(1 / 4 : ℝ) * (1 / 2 : ℝ)| / (1 / 4 : ℝ)) *
        (1 + √((13 / 15 : ℝ) * Real.pi / 8) *
          (Real.erfi √((13 / 15 : ℝ) / 2) *
            TauCeti.Real.erf √((13 / 15 : ℝ) / 2)) ^ ((1 : ℝ) / 2)) ^ 2 <
        (13 / 15 : ℝ) + 1 / 3 ∧
      (1 / 4 : ℝ) * (1 / 2 : ℝ) < (3 + 1 / 3) * (3 + 1 / 4) ∧
      (outputFeedbackSemigroup (1 / 3) (1 / 4) (1 / 2) (1 / 4)
        (13 / 15) 3 hγ ho₂γ).IsUniformlyExponentiallyStable := by
  intro hγ ho₂γ
  obtain ⟨hopen, herfi, -⟩ := stabilization_sim_witness
  have hobs_crit : (1 / 4 : ℝ) * (1 / 2 : ℝ) < (3 + 1 / 3) * (3 + 1 / 4) := by norm_num
  have hstab := (outputFeedbackSemigroup_isUniformlyExponentiallyStable_of_erfi_and_pos
    (ρ := 1 / 3) (α := 1 / 4) (β := 1 / 2) (γ := 1 / 4) (c₂ := 13 / 15) (o₂ := 3)
    (by norm_num) (by norm_num) (by norm_num) herfi hobs_crit).2.1
  exact ⟨hopen, herfi, hobs_crit, hstab⟩

end Papers.arxiv_2309_00093

end
