module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fredy M. Sobrado Suárez, Lesly D. Barbosa
   Sobrado, Gabriel L. Lacerda de Araujo, Filomena B. Rodrigues Mendes, "Stability and
   Regularity for Double Wall Carbon Nanotubes Modeled as Timoshenko Beams with Thermoelastic
   Effects and Intermediate Damping", arXiv:2309.04906 (v1), https://arxiv.org/abs/2309.04906.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_04906.System1WellPosed

/-!
# Exponential Decay of DWCNT System 01 for All $(\tau_1, \tau_2, \tau_3) \in [0, 1]^3$

This module formalizes Section 3.1 (`DWCNTsFredy.tex:431–617`) of `arXiv:2309.04906v1`, proving
the Gearhart–Prüss–Huang spectral criterion (`i ℝ ⊆ ρ(B₁)` and uniform imaginary-axis resolvent
boundedness) and hence uniform exponential stability of the contraction semigroup `semigroup1 P`
for every `P : NanotubeSystem1Coeffs` (all intermediate damping orders `(τ₁, τ₂, τ₃) ∈ [0, 1]^3`)
under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2309.04906».system1_resolvent_eq`, `Papers.«arxiv-2309.04906».dis1_estimate`
* `Papers.«arxiv-2309.04906».lemma3_sys1`, `Papers.«arxiv-2309.04906».lemma2_sys1`
* `Papers.«arxiv-2309.04906».apriori_sys1`, `Papers.«arxiv-2309.04906».eImaginary_sys1`,
  `Papers.«arxiv-2309.04906».resolvent_imag_bounded_sys1`,
  `Papers.«arxiv-2309.04906».tdExponential_sys1`

## Source correspondence

* `DWCNTsFredy.tex` (`arXiv:2309.04906v1`), Section 3.1, lines 431–617: Gearhart–Prüss–Huang
  theorem (`Theorem \ref{LiuZExponential}`), Remark `\ref{EqvExponential}`, resolvent system
  `\eqref{Pesp-10}`–`\eqref{Pesp-90}`, dissipation bound `\eqref{dis-10}`, Lemma `\ref{Lemma3}`,
  Lemma `\ref{Lemma2}`, high-frequency estimate `\eqref{Eq012Exponential}`, imaginary-axis
  resolvent inclusion Lemma `\ref{EImaginary}`, and exponential decay Theorem `\ref{TDExponential}`.

## Formalization notes

None. (In `DWCNTsFredy.tex:528`, the proof of Lemma `\ref{Lemma2}` `(i)` remarks `|λ| > δ > 1`;
our formalization proves the estimate for every `δ > 0` without assuming `δ > 1`.)
-/

public section

noncomputable section

open Filter InnerProductSpace MeasureTheory Metric Set Topology
open scoped ComplexConjugate ENNReal InnerProductSpace LinearPMap NNReal Real

namespace Papers.arxiv_2309_04906

open TauCeti.Semigroups

/-! ### 1. Component Resolvent System and First Dissipation Estimate -/

section ResolventAndDissipation

/-- Componentwise expansion of the imaginary-axis resolvent equation
`(i λ I - \mathbb{B}_1) U = F` (`\eqref{Pesp-10}`–`\eqref{Pesp-90}`). -/
theorem system1_resolvent_eq (P : NanotubeSystem1Coeffs) (lam : ℝ) (U : opB1Domain P)
    (F : PhaseSpace1 P)
    (hFU : ((lam : ℂ) * Complex.I) • (U : PhaseSpace1 P) - opB1 P U = F) :
    (((lam : ℂ) * Complex.I) • (U : PhaseSpace1 P).φ -
        ⟨(U : PhaseSpace1 P).u, opB1Domain_u_mem U.2⟩ = F.φ) ∧
      (((lam : ℂ) * Complex.I) • (U : PhaseSpace1 P).u +
          (P.ρ₁⁻¹ : ℂ) • dirichletLaplacian P.l P.hl
            ⟨(P.κ₁ : ℂ) • ((U : PhaseSpace1 P).φ : L2Interval P.l) + (P.γ₁ : ℂ) •
              fracNegPowCLM P.l P.hl (sub_nonpos.mpr P.hτ₁.2) (U : PhaseSpace1 P).u,
              opB1Domain_w1_mem U.2⟩ +
          (P.κ₁ / P.ρ₁ : ℂ) • weakDeriv P.l P.hl (U : PhaseSpace1 P).ψ -
          (P.jmath / P.ρ₁ : ℂ) • (((U : PhaseSpace1 P).y : L2Interval P.l) -
            ((U : PhaseSpace1 P).φ : L2Interval P.l)) = F.u) ∧
      (((lam : ℂ) * Complex.I) • (U : PhaseSpace1 P).ψ -
          ⟨(U : PhaseSpace1 P).v, opB1Domain_v_mem U.2⟩ = F.ψ) ∧
      (((lam : ℂ) * Complex.I) • (U : PhaseSpace1 P).v +
          (P.b₁ / P.ρ₂ : ℂ) • dirichletLaplacian P.l P.hl
            ⟨((U : PhaseSpace1 P).ψ : L2Interval P.l), opB1Domain_psi_mem U.2⟩ -
          (P.κ₁ / P.ρ₂ : ℂ) • (weakDeriv P.l P.hl (U : PhaseSpace1 P).φ -
            ((U : PhaseSpace1 P).ψ : L2Interval P.l)) -
          (P.δ / P.ρ₂ : ℂ) • dirichletLaplacian P.l P.hl
            ⟨((U : PhaseSpace1 P).θ : L2Interval P.l), opB1Domain_theta_mem_h2 U.2⟩ = F.v) ∧
      (((lam : ℂ) * Complex.I) • (U : PhaseSpace1 P).y -
          ⟨(U : PhaseSpace1 P).s, opB1Domain_s_mem U.2⟩ = F.y) ∧
      (((lam : ℂ) * Complex.I) • (U : PhaseSpace1 P).s +
          (P.ρ₃⁻¹ : ℂ) • dirichletLaplacian P.l P.hl
            ⟨(P.κ₂ : ℂ) • ((U : PhaseSpace1 P).y : L2Interval P.l) + (P.γ₂ : ℂ) •
              fracNegPowCLM P.l P.hl (sub_nonpos.mpr P.hτ₂.2) (U : PhaseSpace1 P).s,
              opB1Domain_w3_mem U.2⟩ +
          (P.κ₂ / P.ρ₃ : ℂ) • weakDeriv P.l P.hl (U : PhaseSpace1 P).z +
          (P.jmath / P.ρ₃ : ℂ) • (((U : PhaseSpace1 P).y : L2Interval P.l) -
            ((U : PhaseSpace1 P).φ : L2Interval P.l)) = F.s) ∧
      (((lam : ℂ) * Complex.I) • (U : PhaseSpace1 P).z -
          ⟨(U : PhaseSpace1 P).w, opB1Domain_w_mem U.2⟩ = F.z) ∧
      (((lam : ℂ) * Complex.I) • (U : PhaseSpace1 P).w +
          (P.ρ₄⁻¹ : ℂ) • dirichletLaplacian P.l P.hl
            ⟨(P.b₂ : ℂ) • ((U : PhaseSpace1 P).z : L2Interval P.l) + (P.γ₃ : ℂ) •
              fracNegPowCLM P.l P.hl (sub_nonpos.mpr P.hτ₃.2) (U : PhaseSpace1 P).w,
              opB1Domain_w4_mem U.2⟩ -
          (P.κ₂ / P.ρ₄ : ℂ) • (weakDeriv P.l P.hl (U : PhaseSpace1 P).y -
            ((U : PhaseSpace1 P).z : L2Interval P.l)) = F.w) ∧
      (((lam : ℂ) * Complex.I) • (U : PhaseSpace1 P).θ +
          (P.K / P.ρ₅ : ℂ) •
            ⟨dirichletLaplacian P.l P.hl
              ⟨((U : PhaseSpace1 P).θ : L2Interval P.l), opB1Domain_theta_mem_h2 U.2⟩,
              sys1_dirichletLaplacian_mem_h1Zero_of_three_halves P.hl
                (opB1Domain_theta_mem_three_halves U.2)⟩ +
          (P.β / P.ρ₅ : ℂ) • ⟨(U : PhaseSpace1 P).v, opB1Domain_v_mem U.2⟩ = F.θ) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h := congrArg (·.φ) hFU
    simpa only [PhaseSpace1.sub_φ, PhaseSpace1.smul_φ, opB1_apply_φ] using h
  · have h := congrArg (·.u) hFU
    rw [PhaseSpace1.sub_u, PhaseSpace1.smul_u, opB1_apply_u] at h; rw [← h]; module
  · have h := congrArg (·.ψ) hFU
    simpa only [PhaseSpace1.sub_ψ, PhaseSpace1.smul_ψ, opB1_apply_ψ] using h
  · have h := congrArg (·.v) hFU
    rw [PhaseSpace1.sub_v, PhaseSpace1.smul_v, opB1_apply_v] at h; rw [← h]; module
  · have h := congrArg (·.y) hFU
    simpa only [PhaseSpace1.sub_y, PhaseSpace1.smul_y, opB1_apply_y] using h
  · have h := congrArg (·.s) hFU
    rw [PhaseSpace1.sub_s, PhaseSpace1.smul_s, opB1_apply_s] at h; rw [← h]; module
  · have h := congrArg (·.z) hFU
    simpa only [PhaseSpace1.sub_z, PhaseSpace1.smul_z, opB1_apply_z] using h
  · have h := congrArg (·.w) hFU
    rw [PhaseSpace1.sub_w, PhaseSpace1.smul_w, opB1_apply_w] at h; rw [← h]; module
  · have h := congrArg (·.θ) hFU
    rw [PhaseSpace1.sub_θ, PhaseSpace1.smul_θ, opB1_apply_θ] at h
    ext1; have h' := congrArg Subtype.val h
    simp only [Submodule.coe_add, Submodule.coe_sub, Submodule.coe_smul] at h' ⊢
    rw [← h']; module

private lemma sys1_inner_self_complex {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (x : E) : ⟪x, x⟫_ℂ = ((‖x‖ ^ 2 : ℝ) : ℂ) := by
  rw [@inner_self_eq_norm_sq_to_K ℂ _ _ _ _ x]; push_cast; rfl

/-- First dissipation estimate `\eqref{dis-10}` along solutions of
`(i λ I - \mathbb{B}_1) U = F`. -/
theorem dis1_estimate (P : NanotubeSystem1Coeffs) (lam : ℝ) (U : opB1Domain P)
    (F : PhaseSpace1 P)
    (hFU : ((lam : ℂ) * Complex.I) • (U : PhaseSpace1 P) - opB1 P U = F) :
    P.γ₁ * ‖fracPowLinear P.l P.hl (P.τ₁ / 2)
          ⟨(U : PhaseSpace1 P).u, fracSubmodule_mono P.hl (by linarith [P.hτ₁.2])
            ((fracSubmodule_half_eq_h1Zero P.l P.hl).ge (opB1Domain_u_mem U.2))⟩‖ ^ 2 +
      P.γ₂ * ‖fracPowLinear P.l P.hl (P.τ₂ / 2)
          ⟨(U : PhaseSpace1 P).s, fracSubmodule_mono P.hl (by linarith [P.hτ₂.2])
            ((fracSubmodule_half_eq_h1Zero P.l P.hl).ge (opB1Domain_s_mem U.2))⟩‖ ^ 2 +
      P.γ₃ * ‖fracPowLinear P.l P.hl (P.τ₃ / 2)
          ⟨(U : PhaseSpace1 P).w, fracSubmodule_mono P.hl (by linarith [P.hτ₃.2])
            ((fracSubmodule_half_eq_h1Zero P.l P.hl).ge (opB1Domain_w_mem U.2))⟩‖ ^ 2 +
      (P.δ * P.K / P.β) * ‖dirichletLaplacian P.l P.hl
        ⟨((U : PhaseSpace1 P).θ : L2Interval P.l), opB1Domain_theta_mem_h2 U.2⟩‖ ^ 2 ≤
      ‖F‖ * ‖(U : PhaseSpace1 P)‖ := by
  have hre : RCLike.re ⟪F, (U : PhaseSpace1 P)⟫_ℂ =
      -RCLike.re ⟪opB1 P U, (U : PhaseSpace1 P)⟫_ℂ := by
    rw [← hFU, inner_sub_left, inner_smul_left, map_sub,
      sys1_inner_self_complex (U : PhaseSpace1 P)]
    simp only [RCLike.re_to_complex, map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg,
      Complex.neg_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im, mul_zero, zero_mul, sub_zero, neg_zero, zero_sub]
  rw [re_inner_opB1_eq P U, neg_neg] at hre
  rw [← hre]
  exact (RCLike.re_le_norm ⟪F, (U : PhaseSpace1 P)⟫_ℂ).trans
    (norm_inner_le_norm F (U : PhaseSpace1 P))

end ResolventAndDissipation

/-! ### 2. Auxiliary Algebraic, Fractional-Power, and Dissipation Bounds -/

section AuxBounds

private lemma sys1_imag_inner_swap {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (lam ρ : ℝ) (x y : E) :
    (starRingEnd ℂ) ((lam : ℂ) * Complex.I * (ρ : ℂ)) * ⟪x, y⟫_ℂ =
      -(ρ : ℂ) * ⟪x, ((lam : ℂ) * Complex.I) • y⟫_ℂ := by
  simp only [inner_smul_right, map_mul, Complex.conj_ofReal, Complex.conj_I]; ring

private lemma sys1_imag_inner_swap₁ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (lam : ℝ) (x y : E) :
    (starRingEnd ℂ) ((lam : ℂ) * Complex.I) * ⟪x, y⟫_ℂ =
      -⟪x, ((lam : ℂ) * Complex.I) • y⟫_ℂ := by
  simp only [inner_smul_right, map_mul, Complex.conj_ofReal, Complex.conj_I]; ring

private lemma sys1_disp_vel_L2 {l lam : ℝ} {x f : h1ZeroSubmodule l} {v : L2Interval l}
    (hv : v ∈ h1ZeroSubmodule l) (h : ((lam : ℂ) * Complex.I) • x - ⟨v, hv⟩ = f) :
    ((lam : ℂ) * Complex.I) • (x : L2Interval l) = v + (f : L2Interval l) := by
  have := congrArg Subtype.val h; rw [← this]
  simp only [Submodule.coe_sub, Submodule.coe_smul]; module

private lemma sys1_disp_vel_h1 {l lam : ℝ} {x f : h1ZeroSubmodule l} {v : L2Interval l}
    (hv : v ∈ h1ZeroSubmodule l) (h : ((lam : ℂ) * Complex.I) • x - ⟨v, hv⟩ = f) :
    (⟨v, hv⟩ : h1ZeroSubmodule l) = ((lam : ℂ) * Complex.I) • x - f := by
  rw [← h]; ext1; simp only [Submodule.coe_sub, Submodule.coe_smul]; module

private lemma sys1_young {a b η : ℝ} (hη : 0 < η) : a * b ≤ a ^ 2 / (4 * η) + η * b ^ 2 := by
  have hsq : 0 ≤ (a - 2 * η * b) ^ 2 := sq_nonneg _
  have h4 : 0 < 4 * η := by positivity
  rw [← mul_le_mul_iff_right₀ h4]
  have heq : (a ^ 2 / (4 * η) + η * b ^ 2) * (4 * η) = a ^ 2 + 4 * η ^ 2 * b ^ 2 := by
    field_simp [hη.ne']
  nlinarith only [hsq, heq]

private lemma sys1_eta_mul_sq_le {e c : ℝ} (he : 0 ≤ e) : (e / (c ^ 2 + 1)) * c ^ 2 ≤ e := by
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) he

private lemma sys1_mul_le_mean_sq (a b : ℝ) : a * b ≤ (a ^ 2 + b ^ 2) / 2 := by
  linarith only [two_mul_le_add_sq a b]

private lemma sys1_young_prod {a cx cy ε η R nU : ℝ} (hη : 0 < η) {nx ny : ℝ}
    (hx : nx ^ 2 ≤ cx * R) (hy : ny ^ 2 ≤ cy * nU ^ 2) (hη_bd : η * cy ≤ ε) :
    a * (nx * ny) ≤ (a ^ 2 / (4 * η) * cx) * R + ε * nU ^ 2 := by
  have h1 : a * (nx * ny) = (a * nx) * ny := by ring
  have h2 := sys1_young (a := a * nx) (b := ny) hη
  have h3 : (a * nx) ^ 2 / (4 * η) ≤ (a ^ 2 / (4 * η) * cx) * R := by
    rw [mul_pow]; calc a ^ 2 * nx ^ 2 / (4 * η)
        = (a ^ 2 / (4 * η)) * nx ^ 2 := by ring
      _ ≤ (a ^ 2 / (4 * η)) * (cx * R) := mul_le_mul_of_nonneg_left hx (by positivity)
      _ = _ := by ring
  have h4 : η * ny ^ 2 ≤ ε * nU ^ 2 :=
    (mul_le_mul_of_nonneg_left hy hη.le).trans
      ((mul_le_mul_of_nonneg_right hη_bd (sq_nonneg _)).trans_eq' (by ring))
  linarith only [h1, h2, h3, h4]

private lemma sys1_re_le_norm_inner {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (x y : E) : (⟪x, y⟫_ℂ).re ≤ ‖x‖ * ‖y‖ :=
  (Complex.re_le_norm _).trans (norm_inner_le_norm x y)

private lemma sys1_neg_re_le_norm (z : ℂ) : -z.re ≤ ‖z‖ := by
  rw [← Complex.neg_re]; exact (Complex.re_le_norm _).trans_eq (norm_neg z)

private lemma sys1_neg_re_le_norm_inner {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (x y : E) : -(⟪x, y⟫_ℂ).re ≤ ‖x‖ * ‖y‖ :=
  (sys1_neg_re_le_norm _).trans (norm_inner_le_norm x y)

private lemma sys1_re_inner_le {a c₁ c₂ n₁ n₂ l : ℝ} {x y : L2Interval l}
    (ha : 0 ≤ a) (hc₁ : 0 ≤ c₁) (hn₁ : 0 ≤ n₁) (hx : ‖x‖ ≤ c₁ * n₁) (hy : ‖y‖ ≤ c₂ * n₂) :
    a * (⟪x, y⟫_ℂ).re ≤ (a * c₁ * c₂) * (n₁ * n₂) :=
  (mul_le_mul_of_nonneg_left ((sys1_re_le_norm_inner x y).trans
    (mul_le_mul hx hy (norm_nonneg _) (mul_nonneg hc₁ hn₁))) ha).trans_eq (by ring)

private lemma sys1_re_inner_pair_le {a c₁ c₂ nF nU l : ℝ} {x₁ y₂ x₂ y₁ : L2Interval l}
    (ha : 0 ≤ a) (hc₁ : 0 ≤ c₁) (hnF : 0 ≤ nF) (hnU : 0 ≤ nU)
    (hx₁ : ‖x₁‖ ≤ c₁ * nU) (hy₂ : ‖y₂‖ ≤ c₂ * nF)
    (hx₂ : ‖x₂‖ ≤ c₁ * nF) (hy₁ : ‖y₁‖ ≤ c₂ * nU) :
    a * (⟪x₁, y₂⟫_ℂ).re + a * (⟪x₂, y₁⟫_ℂ).re ≤ (2 * a * c₁ * c₂) * (nF * nU) := by
  have h1 := sys1_re_inner_le ha hc₁ hnU hx₁ hy₂
  have h2 := sys1_re_inner_le ha hc₁ hnF hx₂ hy₁
  linarith only [h1, h2]

private lemma sys1_norm_sub_sq_re {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (a b : E) : ‖a - b‖ ^ 2 = ‖a‖ ^ 2 - (⟪b, a⟫_ℂ).re - (⟪a, b⟫_ℂ).re + ‖b‖ ^ 2 := by
  rw [norm_sub_sq (𝕜 := ℂ), ← inner_conj_symm b a, Complex.conj_re]
  simp only [RCLike.re_to_complex]; ring

private def sys1_fracPowHalfOfH1 {l : ℝ} (hl : 0 < l) {τ : ℝ} (hτ : τ ∈ Set.Icc 0 1) :
    h1ZeroSubmodule l →ₗ[ℂ] L2Interval l where
  toFun u := fracPowLinear l hl (τ / 2)
    ⟨(u : L2Interval l), fracSubmodule_mono hl (by linarith [hτ.2])
      ((fracSubmodule_half_eq_h1Zero l hl).ge u.2)⟩
  map_add' u v := by rw [← (fracPowLinear l hl (τ / 2)).map_add]; rfl
  map_smul' c u := by
    simp only [RingHom.id_apply]; rw [← (fracPowLinear l hl (τ / 2)).map_smul]; rfl

private lemma sys1_re_fracPowHalf_inner_le {l : ℝ} (hl : 0 < l) {τ γ c nF nU : ℝ}
    (hτ : τ ∈ Set.Icc 0 1) (hγ : 0 ≤ γ) (hc : 0 ≤ c) (hnF : 0 ≤ nF) {x y : h1ZeroSubmodule l}
    (hx : ‖weakDeriv l hl x‖ ≤ c * nF) (hy : ‖weakDeriv l hl y‖ ≤ c * nU) :
    γ * (⟪sys1_fracPowHalfOfH1 hl hτ x, sys1_fracPowHalfOfH1 hl hτ y⟫_ℂ).re ≤
      (γ * (((Real.pi / l) ^ 2) ^ (τ / 2 - 1 / 2) * c) ^ 2) * (nF * nU) := by
  have hpi : 0 ≤ ((Real.pi / l) ^ 2) ^ (τ / 2 - 1 / 2) := Real.rpow_nonneg (sq_nonneg _) _
  have hx' : ‖sys1_fracPowHalfOfH1 hl hτ x‖ ≤ (((Real.pi / l) ^ 2) ^ (τ / 2 - 1 / 2) * c) * nF :=
    (sys1_norm_fracPow_half_tau_le hl hτ x).trans
      ((mul_le_mul_of_nonneg_left hx hpi).trans_eq (mul_assoc _ _ _).symm)
  have hy' : ‖sys1_fracPowHalfOfH1 hl hτ y‖ ≤ (((Real.pi / l) ^ 2) ^ (τ / 2 - 1 / 2) * c) * nU :=
    (sys1_norm_fracPow_half_tau_le hl hτ y).trans
      ((mul_le_mul_of_nonneg_left hy hpi).trans_eq (mul_assoc _ _ _).symm)
  exact (sys1_re_inner_le hγ (mul_nonneg hpi hc) hnF hx' hy').trans_eq (by ring)

private lemma sys1_coupled_lap_inner {l : ℝ} (hl : 0 < l) {c d τ lam : ℝ}
    (hτ : τ ∈ Set.Icc 0 1) (W : h2DirichletSubmodule l) (u x f : h1ZeroSubmodule l)
    (hW : (⟨(W : L2Interval l), h2DirichletSubmodule_le_h1ZeroSubmodule l W.2⟩ :
        h1ZeroSubmodule l) =
      (c : ℂ) • x + (d : ℂ) • ⟨fracNegPowCLM l hl (sub_nonpos.mpr hτ.2) (u : L2Interval l),
        sys1_fracNegPowCLM_mem_h1Zero_of_h1Zero hl hτ u.2⟩)
    (hu : u = ((lam : ℂ) * Complex.I) • x - f) :
    ⟪dirichletLaplacian l hl W, (x : L2Interval l)⟫_ℂ =
      (c : ℂ) * ((‖weakDeriv l hl x‖ ^ 2 : ℝ) : ℂ) -
        (d : ℂ) * ((lam : ℂ) * Complex.I) * ((‖sys1_fracPowHalfOfH1 hl hτ x‖ ^ 2 : ℝ) : ℂ) -
        (d : ℂ) * ⟪sys1_fracPowHalfOfH1 hl hτ f, sys1_fracPowHalfOfH1 hl hτ x⟫_ℂ := by
  rw [inner_dirichletLaplacian_left hl W x, hW, map_add, map_smul, map_smul, inner_add_left,
    inner_smul_left, inner_smul_left, Complex.conj_ofReal, Complex.conj_ofReal,
    sys1_inner_self_complex (weakDeriv l hl x), sys1_inner_weakDeriv_fracNegPow_sub_one hl hτ u x]
  change (c : ℂ) * ((‖weakDeriv l hl x‖ ^ 2 : ℝ) : ℂ) +
      (d : ℂ) * ⟪sys1_fracPowHalfOfH1 hl hτ u, sys1_fracPowHalfOfH1 hl hτ x⟫_ℂ = _
  rw [hu, map_sub, map_smul, inner_sub_left, inner_smul_left, map_mul, Complex.conj_ofReal,
    Complex.conj_I, sys1_inner_self_complex (sys1_fracPowHalfOfH1 hl hτ x)]
  ring

private lemma sys1_norm_tau_sq_le {l : ℝ} (hl : 0 < l) {τ γ : ℝ} (hτ : τ ∈ Set.Icc 0 1)
    (hγ : 0 < γ) {u : L2Interval l} (hu : u ∈ h1ZeroSubmodule l) {R : ℝ}
    (hbound : γ * ‖fracPowLinear l hl (τ / 2) ⟨u, fracSubmodule_mono hl (by linarith [hτ.2])
      ((fracSubmodule_half_eq_h1Zero l hl).ge hu)⟩‖ ^ 2 ≤ R) :
    ‖u‖ ^ 2 ≤ (((Real.pi / l) ^ 2) ^ (-τ) / γ) * R := by
  have htau := sys1_norm_le_fracPow_half_tau hl hτ ⟨u, fracSubmodule_mono hl (by linarith [hτ.2])
    ((fracSubmodule_half_eq_h1Zero l hl).ge hu)⟩
  have hpi : 0 < (Real.pi / l) ^ 2 := by positivity [Real.pi_pos]
  have hsq : ‖u‖ ^ 2 ≤ ((Real.pi / l) ^ 2) ^ (-τ) * ‖fracPowLinear l hl (τ / 2)
      ⟨u, fracSubmodule_mono hl (by linarith [hτ.2])
        ((fracSubmodule_half_eq_h1Zero l hl).ge hu)⟩‖ ^ 2 := by
    have hle := (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.rpow_nonneg hpi.le _)
      (norm_nonneg _))).mpr htau
    rw [mul_pow, ← Real.rpow_two (((Real.pi / l) ^ 2) ^ (-(τ / 2))),
      ← Real.rpow_mul hpi.le, show -(τ / 2) * 2 = -τ by ring] at hle
    exact hle
  calc ‖u‖ ^ 2 ≤ ((Real.pi / l) ^ 2) ^ (-τ) * ‖fracPowLinear l hl (τ / 2)
        ⟨u, fracSubmodule_mono hl (by linarith [hτ.2])
          ((fracSubmodule_half_eq_h1Zero l hl).ge hu)⟩‖ ^ 2 := hsq
    _ ≤ ((Real.pi / l) ^ 2) ^ (-τ) * (R / γ) :=
        mul_le_mul_of_nonneg_left ((le_div_iff₀' hγ).mpr hbound) (Real.rpow_nonneg hpi.le (-τ))
    _ = (((Real.pi / l) ^ 2) ^ (-τ) / γ) * R := by ring

private lemma sys1_dis1_pieces (P : NanotubeSystem1Coeffs) (lam : ℝ) (U : opB1Domain P)
    (F : PhaseSpace1 P) (hFU : ((lam : ℂ) * Complex.I) • (U : PhaseSpace1 P) - opB1 P U = F) :
    ‖(U : PhaseSpace1 P).u‖ ^ 2 ≤
        (((Real.pi / P.l) ^ 2) ^ (-P.τ₁) / P.γ₁) * (‖F‖ * ‖(U : PhaseSpace1 P)‖) ∧
      ‖(U : PhaseSpace1 P).s‖ ^ 2 ≤
        (((Real.pi / P.l) ^ 2) ^ (-P.τ₂) / P.γ₂) * (‖F‖ * ‖(U : PhaseSpace1 P)‖) ∧
      ‖(U : PhaseSpace1 P).w‖ ^ 2 ≤
        (((Real.pi / P.l) ^ 2) ^ (-P.τ₃) / P.γ₃) * (‖F‖ * ‖(U : PhaseSpace1 P)‖) ∧
      ‖dirichletLaplacian P.l P.hl
          ⟨((U : PhaseSpace1 P).θ : L2Interval P.l), opB1Domain_theta_mem_h2 U.2⟩‖ ^ 2 ≤
        (P.β / (P.δ * P.K)) * (‖F‖ * ‖(U : PhaseSpace1 P)‖) ∧
      ‖weakDeriv P.l P.hl (U : PhaseSpace1 P).θ‖ ^ 2 ≤
        ((P.l / Real.pi) ^ 2 * (P.β / (P.δ * P.K))) * (‖F‖ * ‖(U : PhaseSpace1 P)‖) ∧
      ‖((U : PhaseSpace1 P).θ : L2Interval P.l)‖ ^ 2 ≤
        ((P.l / Real.pi) ^ 4 * (P.β / (P.δ * P.K))) * (‖F‖ * ‖(U : PhaseSpace1 P)‖) := by
  set t1 := P.γ₁ * ‖fracPowLinear P.l P.hl (P.τ₁ / 2) ⟨U.1.u, fracSubmodule_mono P.hl
    (by linarith [P.hτ₁.2]) ((fracSubmodule_half_eq_h1Zero P.l P.hl).ge
    (opB1Domain_u_mem U.2))⟩‖ ^ 2
  set t2 := P.γ₂ * ‖fracPowLinear P.l P.hl (P.τ₂ / 2) ⟨U.1.s, fracSubmodule_mono P.hl
    (by linarith [P.hτ₂.2]) ((fracSubmodule_half_eq_h1Zero P.l P.hl).ge
    (opB1Domain_s_mem U.2))⟩‖ ^ 2
  set t3 := P.γ₃ * ‖fracPowLinear P.l P.hl (P.τ₃ / 2) ⟨U.1.w, fracSubmodule_mono P.hl
    (by linarith [P.hτ₃.2]) ((fracSubmodule_half_eq_h1Zero P.l P.hl).ge
    (opB1Domain_w_mem U.2))⟩‖ ^ 2
  set t4 := (P.δ * P.K / P.β) * ‖dirichletLaplacian P.l P.hl
    ⟨(U.1.θ : L2Interval P.l), opB1Domain_theta_mem_h2 U.2⟩‖ ^ 2
  have hdis : t1 + t2 + t3 + t4 ≤ ‖F‖ * ‖(U : PhaseSpace1 P)‖ := dis1_estimate P lam U F hFU
  have h1nn : 0 ≤ t1 := mul_nonneg P.hγ₁.le (sq_nonneg _)
  have h2nn : 0 ≤ t2 := mul_nonneg P.hγ₂.le (sq_nonneg _)
  have h3nn : 0 ≤ t3 := mul_nonneg P.hγ₃.le (sq_nonneg _)
  have h4nn : 0 ≤ t4 := mul_nonneg (div_pos (mul_pos P.hδ P.hK) P.hβ).le (sq_nonneg _)
  have hAθ : ‖dirichletLaplacian P.l P.hl
      ⟨(U.1.θ : L2Interval P.l), opB1Domain_theta_mem_h2 U.2⟩‖ ^ 2 ≤
      (P.β / (P.δ * P.K)) * (‖F‖ * ‖(U : PhaseSpace1 P)‖) := by
    have hpos : 0 < P.δ * P.K / P.β := div_pos (mul_pos P.hδ P.hK) P.hβ
    calc _ ≤ (‖F‖ * ‖(U : PhaseSpace1 P)‖) / (P.δ * P.K / P.β) :=
          (le_div_iff₀' hpos).mpr (by linarith)
      _ = _ := by field_simp [P.hδ.ne', P.hK.ne', P.hβ.ne']
  have hwdθ : ‖weakDeriv P.l P.hl U.1.θ‖ ^ 2 ≤
      ((P.l / Real.pi) ^ 2 * (P.β / (P.δ * P.K))) * (‖F‖ * ‖(U : PhaseSpace1 P)‖) := by
    have hθ_one := (fracSubmodule_one_eq_h2Dirichlet P.l P.hl).ge (opB1Domain_theta_mem_h2 U.2)
    have hle := norm_fracPow_le_of_le P.hl (by norm_num : (1 / 2 : ℝ) ≤ 1) ⟨_, hθ_one⟩
    rw [norm_fracPow_half_eq_norm_weakDeriv P.hl ((fracSubmodule_half_eq_h1Zero P.l P.hl).ge
        U.1.θ.2) U.1.θ.2, fracPow_one_eq_dirichletLaplacian P.hl hθ_one
        (opB1Domain_theta_mem_h2 U.2), show ((Real.pi / P.l) ^ 2) ^ (1 / 2 - 1 : ℝ) =
        P.l / Real.pi by rw [show (1 / 2 - 1 : ℝ) = (1 / 2 : ℝ) * (-1) by norm_num,
          Real.rpow_mul (sq_nonneg _), ← Real.sqrt_eq_rpow,
          Real.sqrt_sq (by positivity [P.hl, Real.pi_pos]), Real.rpow_neg_one, inv_div]] at hle
    have hsq := (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (div_pos P.hl Real.pi_pos).le
      (norm_nonneg _))).mpr hle
    rw [mul_pow] at hsq
    exact hsq.trans ((mul_le_mul_of_nonneg_left hAθ (sq_nonneg _)).trans_eq (by ring))
  have hθ : ‖(U.1.θ : L2Interval P.l)‖ ^ 2 ≤
      ((P.l / Real.pi) ^ 4 * (P.β / (P.δ * P.K))) * (‖F‖ * ‖(U : PhaseSpace1 P)‖) := by
    have hsq := (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (div_pos P.hl Real.pi_pos).le
      (norm_nonneg _))).mpr (norm_le_poincare P.hl U.1.θ)
    rw [mul_pow] at hsq
    exact hsq.trans ((mul_le_mul_of_nonneg_left hwdθ (sq_nonneg _)).trans_eq (by ring))
  exact ⟨sys1_norm_tau_sq_le P.hl P.hτ₁ P.hγ₁ (opB1Domain_u_mem U.2) (by linarith),
    sys1_norm_tau_sq_le P.hl P.hτ₂ P.hγ₂ (opB1Domain_s_mem U.2) (by linarith),
    sys1_norm_tau_sq_le P.hl P.hτ₃ P.hγ₃ (opB1Domain_w_mem U.2) (by linarith),
    hAθ, hwdθ, hθ⟩

private lemma sys1_sq_le_of_le_mul {x c r : ℝ} (hc : 0 ≤ c) (hr : 0 ≤ r) (h : x ≤ c * r)
    (hx : 0 ≤ x) : x ^ 2 ≤ c ^ 2 * r ^ 2 :=
  ((sq_le_sq₀ hx (mul_nonneg hc hr)).mpr h).trans_eq (mul_pow c r 2)

private lemma sys1_norm_v_sq_le_energy (P : NanotubeSystem1Coeffs) (U : PhaseSpace1 P) :
    ‖U.v‖ ^ 2 ≤ P.ρ₂⁻¹ * ‖U‖ ^ 2 := by
  have h := sys1_sq_le_of_le_mul (inv_nonneg.mpr (Real.sqrt_nonneg _)) (norm_nonneg _)
    (PhaseSpace1.norm_v_le U) (norm_nonneg _)
  rwa [inv_pow, Real.sq_sqrt P.hρ₂.le] at h

private lemma sys1_norm_wd_psi_sq_le_energy (P : NanotubeSystem1Coeffs) (U : PhaseSpace1 P) :
    ‖weakDeriv P.l P.hl U.ψ‖ ^ 2 ≤ P.b₁⁻¹ * ‖U‖ ^ 2 := by
  have h := sys1_sq_le_of_le_mul (inv_nonneg.mpr (Real.sqrt_nonneg _)) (norm_nonneg _)
    (PhaseSpace1.norm_weakDeriv_psi_le U) (norm_nonneg _)
  rwa [inv_pow, Real.sq_sqrt P.hb₁.le] at h

private lemma sys1_norm_wd_phi_sub_psi_sq_le_energy (P : NanotubeSystem1Coeffs)
    (U : PhaseSpace1 P) :
    ‖weakDeriv P.l P.hl U.φ - (U.ψ : L2Interval P.l)‖ ^ 2 ≤ P.κ₁⁻¹ * ‖U‖ ^ 2 := by
  have h := sys1_sq_le_of_le_mul (inv_nonneg.mpr (Real.sqrt_nonneg _)) (norm_nonneg _)
    (PhaseSpace1.norm_weakDeriv_phi_sub_psi_le U) (norm_nonneg _)
  rwa [inv_pow, Real.sq_sqrt P.hκ₁.le] at h

private lemma sys1_norm_psi_sq_le_energy (P : NanotubeSystem1Coeffs) (U : PhaseSpace1 P) :
    ‖(U.ψ : L2Interval P.l)‖ ^ 2 ≤ ((P.l / Real.pi) ^ 2 * P.b₁⁻¹) * ‖U‖ ^ 2 := by
  have h := sys1_sq_le_of_le_mul (mul_nonneg (div_pos P.hl Real.pi_pos).le
    (inv_nonneg.mpr (Real.sqrt_nonneg _))) (norm_nonneg _) (PhaseSpace1.norm_psi_le U)
    (norm_nonneg _)
  rwa [mul_pow, inv_pow, Real.sq_sqrt P.hb₁.le] at h

private lemma sys1_norm_phi_sq_le_energy (P : NanotubeSystem1Coeffs) (U : PhaseSpace1 P) :
    ‖(U.φ : L2Interval P.l)‖ ^ 2 ≤
      ((P.l / Real.pi) * ((Real.sqrt P.κ₁)⁻¹ + (P.l / Real.pi) * (Real.sqrt P.b₁)⁻¹)) ^ 2 *
        ‖U‖ ^ 2 :=
  sys1_sq_le_of_le_mul (by positivity [P.hl, Real.pi_pos]) (norm_nonneg _)
    (PhaseSpace1.norm_phi_le U) (norm_nonneg _)

end AuxBounds

/-! ### 3. Key A Priori Estimates (`Lemma \ref{Lemma3}` and `Lemma \ref{Lemma2}`) -/

section KeyEstimates

private lemma sys1_div_abs_lam_le {lam δ C₁ nF nU x : ℝ} (hδ : 0 < δ) (hlam : δ < |lam|)
    (hC₁ : 0 ≤ C₁) (hnF : 0 ≤ nF) (hnU : 0 ≤ nU) (h : |lam| * x ≤ C₁ * nF * nU) :
    x ≤ (C₁ / δ) * (nF * nU) := by
  have hlam_pos : 0 < |lam| := hδ.trans hlam
  calc x ≤ (C₁ * nF * nU) / |lam| := (le_div_iff₀' hlam_pos).mpr h
    _ ≤ (C₁ * nF * nU) / δ := div_le_div_of_nonneg_left (by positivity) hδ hlam.le
    _ = (C₁ / δ) * (nF * nU) := by ring

/-- Velocity estimate (`Lemma \ref{Lemma3}`, `\eqref{Item01Lemma3}`): for every `ε > 0`, there
exists `C > 0` independent of `λ ∈ ℝ` such that solutions of `(i λ I - \mathbb{B}_1) U = F`
satisfy `‖v‖² ≤ C ‖F‖ ‖U‖ + ε ‖U‖²`. -/
theorem lemma3_sys1 (P : NanotubeSystem1Coeffs) :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
      ∀ (lam : ℝ) (U : opB1Domain P) (F : PhaseSpace1 P),
        ((lam : ℂ) * Complex.I) • (U : PhaseSpace1 P) - opB1 P U = F →
        ‖(U : PhaseSpace1 P).v‖ ^ 2 ≤
          C * ‖F‖ * ‖(U : PhaseSpace1 P)‖ + ε * ‖(U : PhaseSpace1 P)‖ ^ 2 := by
  intro ε hε
  let α₁ : ℝ := (P.ρ₅ / P.β) * (P.b₁ / P.ρ₂)
  let α₂ : ℝ := (P.ρ₅ / P.β) * (P.κ₁ / P.ρ₂)
  let α₃ : ℝ := (P.ρ₅ / P.β) * (P.δ / P.ρ₂)
  let α₄ : ℝ := P.ρ₅ / P.β
  let α₅ : ℝ := P.K / P.β
  let η₁ : ℝ := ε * P.b₁ / 3
  let η₂ : ℝ := ε * P.κ₁ / 3
  let η₃ : ℝ := ε * P.ρ₂ / 3
  have hη₁ : 0 < η₁ := by positivity [P.hb₁]
  have hη₂ : 0 < η₂ := by positivity [P.hκ₁]
  have hη₃ : 0 < η₃ := by positivity [P.hρ₂]
  let cθ0 : ℝ := (P.l / Real.pi) * (Real.sqrt P.thermalWeight)⁻¹
  let cv0 : ℝ := (Real.sqrt P.ρ₂)⁻¹
  let Cθ : ℝ := (P.l / Real.pi) ^ 2 * (P.β / (P.δ * P.K))
  let Cθ0 : ℝ := (P.l / Real.pi) ^ 4 * (P.β / (P.δ * P.K))
  let CAθ : ℝ := P.β / (P.δ * P.K)
  let C : ℝ := ((α₁ ^ 2 / (4 * η₁) + α₃) * Cθ + (α₂ ^ 2 / (4 * η₂)) * Cθ0 +
    (α₅ ^ 2 / (4 * η₃)) * CAθ + 2 * α₄ * cθ0 * cv0) + 1
  have hC : 0 < C := by
    dsimp only [C, α₁, α₂, α₃, α₄, α₅, Cθ, Cθ0, CAθ, cθ0, cv0]
    positivity [P.hl, Real.pi_pos, P.hρ₂, P.hρ₅, P.hb₁, P.hκ₁, P.hδ, P.hK, P.hβ,
      P.thermalWeight_pos, hη₁, hη₂, hη₃]
  refine ⟨C, hC, fun lam U F hFU ↦ ?_⟩
  obtain ⟨_, _, _, h4, _, _, _, _, h9⟩ := system1_resolvent_eq P lam U F hFU
  let θ₁ : h1ZeroSubmodule P.l := U.1.θ
  let θ₂ : h2DirichletSubmodule P.l := ⟨(U.1.θ : L2Interval P.l), opB1Domain_theta_mem_h2 U.2⟩
  let ψ₂ : h2DirichletSubmodule P.l := ⟨(U.1.ψ : L2Interval P.l), opB1Domain_psi_mem U.2⟩
  have h9_L2 : ((lam : ℂ) * Complex.I) • (U.1.θ : L2Interval P.l) +
      (P.K / P.ρ₅ : ℂ) • dirichletLaplacian P.l P.hl θ₂ + (P.β / P.ρ₅ : ℂ) • U.1.v =
      (F.θ : L2Interval P.l) := congrArg Subtype.val h9
  have hpair := congrArg (fun g : L2Interval P.l ↦ ⟪g, U.1.v⟫_ℂ) h9_L2
  simp only [inner_add_left, inner_smul_left, ← Complex.ofReal_div, Complex.conj_ofReal] at hpair
  have h4' : ((lam : ℂ) * Complex.I) • U.1.v =
      -(P.b₁ / P.ρ₂ : ℂ) • dirichletLaplacian P.l P.hl ψ₂ +
      (P.κ₁ / P.ρ₂ : ℂ) • (weakDeriv P.l P.hl U.1.φ - (U.1.ψ : L2Interval P.l)) +
      (P.δ / P.ρ₂ : ℂ) • dirichletLaplacian P.l P.hl θ₂ + F.v := by
    have hψ : dirichletLaplacian P.l P.hl ψ₂ = dirichletLaplacian P.l P.hl
        ⟨((U : PhaseSpace1 P).ψ : L2Interval P.l), opB1Domain_psi_mem U.2⟩ := rfl
    have hθ : dirichletLaplacian P.l P.hl θ₂ = dirichletLaplacian P.l P.hl
        ⟨((U : PhaseSpace1 P).θ : L2Interval P.l), opB1Domain_theta_mem_h2 U.2⟩ := rfl
    rw [hψ, hθ, ← h4]; simp only [neg_smul]; abel
  have hψ_eq : (⟨(ψ₂ : L2Interval P.l),
      h2DirichletSubmodule_le_h1ZeroSubmodule P.l ψ₂.2⟩ : h1ZeroSubmodule P.l) = U.1.ψ :=
    Subtype.ext rfl
  rw [sys1_imag_inner_swap₁, h4', inner_add_right, inner_add_right, inner_add_right,
    inner_smul_right, inner_smul_right, inner_smul_right, inner_dirichletLaplacian_right P.hl ψ₂ θ₁,
    hψ_eq, inner_dirichletLaplacian_right P.hl θ₂ θ₁, sys1_inner_self_complex U.1.v,
    sys1_inner_self_complex (weakDeriv P.l P.hl θ₁)] at hpair
  have hid : ((P.β / P.ρ₅ : ℝ) : ℂ) * ((‖U.1.v‖ ^ 2 : ℝ) : ℂ) =
      -((P.b₁ / P.ρ₂ : ℝ) : ℂ) * ⟪weakDeriv P.l P.hl θ₁, weakDeriv P.l P.hl U.1.ψ⟫_ℂ +
        ((P.κ₁ / P.ρ₂ : ℝ) : ℂ) *
          ⟪(U.1.θ : L2Interval P.l), weakDeriv P.l P.hl U.1.φ - (U.1.ψ : L2Interval P.l)⟫_ℂ +
        ((P.δ / P.ρ₂ : ℝ) : ℂ) * ((‖weakDeriv P.l P.hl θ₁‖ ^ 2 : ℝ) : ℂ) +
        ⟪(U.1.θ : L2Interval P.l), F.v⟫_ℂ -
        ((P.K / P.ρ₅ : ℝ) : ℂ) * ⟪dirichletLaplacian P.l P.hl θ₂, U.1.v⟫_ℂ +
        ⟪(F.θ : L2Interval P.l), U.1.v⟫_ℂ := by
    simp only [Complex.ofReal_div] at hpair ⊢; linear_combination hpair
  have hre := congrArg Complex.re hid
  simp only [Complex.add_re, Complex.sub_re, Complex.neg_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, Complex.neg_im, zero_mul, neg_zero, sub_zero] at hre
  have hbound0 : (P.β / P.ρ₅) * ‖U.1.v‖ ^ 2 ≤
      (P.b₁ / P.ρ₂) * (‖weakDeriv P.l P.hl U.1.θ‖ * ‖weakDeriv P.l P.hl U.1.ψ‖) +
      (P.κ₁ / P.ρ₂) * (‖(U.1.θ : L2Interval P.l)‖ *
        ‖weakDeriv P.l P.hl U.1.φ - (U.1.ψ : L2Interval P.l)‖) +
      (P.δ / P.ρ₂) * ‖weakDeriv P.l P.hl U.1.θ‖ ^ 2 + ‖(U.1.θ : L2Interval P.l)‖ * ‖F.v‖ +
      (P.K / P.ρ₅) * (‖dirichletLaplacian P.l P.hl θ₂‖ * ‖U.1.v‖) +
      ‖(F.θ : L2Interval P.l)‖ * ‖U.1.v‖ := by
    have h1 := mul_le_mul_of_nonneg_left
      (sys1_neg_re_le_norm_inner (weakDeriv P.l P.hl θ₁) (weakDeriv P.l P.hl U.1.ψ))
      (div_pos P.hb₁ P.hρ₂).le
    have h2 := mul_le_mul_of_nonneg_left (sys1_re_le_norm_inner (U.1.θ : L2Interval P.l)
      (weakDeriv P.l P.hl U.1.φ - (U.1.ψ : L2Interval P.l))) (div_pos P.hκ₁ P.hρ₂).le
    have h3 := sys1_re_le_norm_inner (U.1.θ : L2Interval P.l) F.v
    have h4' := mul_le_mul_of_nonneg_left
      (sys1_neg_re_le_norm_inner (dirichletLaplacian P.l P.hl θ₂) U.1.v) (div_pos P.hK P.hρ₅).le
    have h5 := sys1_re_le_norm_inner (F.θ : L2Interval P.l) U.1.v
    change (P.β / P.ρ₅) * ‖U.1.v‖ ^ 2 = _ at hre
    linarith only [hre, h1, h2, h3, h4', h5]
  have hmul : ‖U.1.v‖ ^ 2 ≤
      α₁ * (‖weakDeriv P.l P.hl U.1.θ‖ * ‖weakDeriv P.l P.hl U.1.ψ‖) +
      α₂ * (‖(U.1.θ : L2Interval P.l)‖ *
        ‖weakDeriv P.l P.hl U.1.φ - (U.1.ψ : L2Interval P.l)‖) +
      α₃ * ‖weakDeriv P.l P.hl U.1.θ‖ ^ 2 + α₄ * (‖(U.1.θ : L2Interval P.l)‖ * ‖F.v‖) +
      α₅ * (‖dirichletLaplacian P.l P.hl θ₂‖ * ‖U.1.v‖) +
      α₄ * (‖(F.θ : L2Interval P.l)‖ * ‖U.1.v‖) := by
    have h := mul_le_mul_of_nonneg_left hbound0 (div_pos P.hρ₅ P.hβ).le
    rw [← mul_assoc, show (P.ρ₅ / P.β) * (P.β / P.ρ₅) = 1 by field_simp [P.hρ₅.ne', P.hβ.ne'],
      one_mul] at h
    have hK : (P.ρ₅ / P.β) * (P.K / P.ρ₅) = P.K / P.β := by field_simp [P.hρ₅.ne']
    refine h.trans_eq ?_; dsimp only [α₁, α₂, α₃, α₄, α₅]
    rw [mul_add, mul_add, mul_add, mul_add, mul_add,
      ← mul_assoc (P.ρ₅ / P.β) (P.K / P.ρ₅), hK]; ring
  obtain ⟨_, _, _, hd_Aθ, hd_wdθ, hd_θ⟩ := sys1_dis1_pieces P lam U F hFU
  have ha₃ : 0 ≤ α₃ := by positivity [P.hρ₅, P.hβ, P.hδ, P.hρ₂]
  have ha₄ : 0 ≤ α₄ := by positivity [P.hρ₅, P.hβ]
  have ht1 : α₁ * (‖weakDeriv P.l P.hl U.1.θ‖ * ‖weakDeriv P.l P.hl U.1.ψ‖) ≤
      (α₁ ^ 2 / (4 * η₁) * Cθ) * (‖F‖ * ‖(U : PhaseSpace1 P)‖) +
        (ε / 3) * ‖(U : PhaseSpace1 P)‖ ^ 2 :=
    sys1_young_prod hη₁ hd_wdθ (sys1_norm_wd_psi_sq_le_energy P U.1)
      (le_of_eq (by dsimp only [η₁]; field_simp [P.hb₁.ne']))
  have ht2 : α₂ * (‖(U.1.θ : L2Interval P.l)‖ *
        ‖weakDeriv P.l P.hl U.1.φ - (U.1.ψ : L2Interval P.l)‖) ≤
      (α₂ ^ 2 / (4 * η₂) * Cθ0) * (‖F‖ * ‖(U : PhaseSpace1 P)‖) +
        (ε / 3) * ‖(U : PhaseSpace1 P)‖ ^ 2 :=
    sys1_young_prod hη₂ hd_θ (sys1_norm_wd_phi_sub_psi_sq_le_energy P U.1)
      (le_of_eq (by dsimp only [η₂]; field_simp [P.hκ₁.ne']))
  have ht3 : α₅ * (‖dirichletLaplacian P.l P.hl θ₂‖ * ‖U.1.v‖) ≤
      (α₅ ^ 2 / (4 * η₃) * CAθ) * (‖F‖ * ‖(U : PhaseSpace1 P)‖) +
        (ε / 3) * ‖(U : PhaseSpace1 P)‖ ^ 2 :=
    sys1_young_prod hη₃ hd_Aθ (sys1_norm_v_sq_le_energy P U.1)
      (le_of_eq (by dsimp only [η₃]; field_simp [P.hρ₂.ne']))
  have htα₃ : α₃ * ‖weakDeriv P.l P.hl U.1.θ‖ ^ 2 ≤
      (α₃ * Cθ) * (‖F‖ * ‖(U : PhaseSpace1 P)‖) :=
    (mul_le_mul_of_nonneg_left hd_wdθ ha₃).trans_eq (by dsimp only [Cθ]; ring)
  have hcθ0 : 0 ≤ cθ0 := by dsimp only [cθ0]; positivity [P.hl, Real.pi_pos, P.thermalWeight_pos]
  have hfu1 : α₄ * (‖(U.1.θ : L2Interval P.l)‖ * ‖F.v‖) ≤
      (α₄ * cθ0 * cv0) * (‖F‖ * ‖(U : PhaseSpace1 P)‖) :=
    (mul_le_mul_of_nonneg_left (mul_le_mul (PhaseSpace1.norm_theta_le U.1)
      (PhaseSpace1.norm_v_le F) (norm_nonneg _) (mul_nonneg hcθ0 (norm_nonneg _))) ha₄).trans_eq
      (by dsimp only [cθ0, cv0]; ring)
  have hfu2 : α₄ * (‖(F.θ : L2Interval P.l)‖ * ‖U.1.v‖) ≤
      (α₄ * cθ0 * cv0) * (‖F‖ * ‖(U : PhaseSpace1 P)‖) :=
    (mul_le_mul_of_nonneg_left (mul_le_mul (PhaseSpace1.norm_theta_le F)
      (PhaseSpace1.norm_v_le U.1) (norm_nonneg _) (mul_nonneg hcθ0 (norm_nonneg _))) ha₄).trans_eq
      (by dsimp only [cθ0, cv0]; ring)
  have hnn : 0 ≤ ‖F‖ * ‖(U : PhaseSpace1 P)‖ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have htot : ‖U.1.v‖ ^ 2 ≤
      ((α₁ ^ 2 / (4 * η₁) + α₃) * Cθ + (α₂ ^ 2 / (4 * η₂)) * Cθ0 +
        (α₅ ^ 2 / (4 * η₃)) * CAθ + 2 * α₄ * cθ0 * cv0) * (‖F‖ * ‖(U : PhaseSpace1 P)‖) +
        ε * ‖(U : PhaseSpace1 P)‖ ^ 2 := by
    have hsum : ‖U.1.v‖ ^ 2 ≤
        (α₁ ^ 2 / (4 * η₁) * Cθ) * (‖F‖ * ‖(U : PhaseSpace1 P)‖) +
          (ε / 3) * ‖(U : PhaseSpace1 P)‖ ^ 2 +
        ((α₂ ^ 2 / (4 * η₂) * Cθ0) * (‖F‖ * ‖(U : PhaseSpace1 P)‖) +
          (ε / 3) * ‖(U : PhaseSpace1 P)‖ ^ 2) +
        ((α₅ ^ 2 / (4 * η₃) * CAθ) * (‖F‖ * ‖(U : PhaseSpace1 P)‖) +
          (ε / 3) * ‖(U : PhaseSpace1 P)‖ ^ 2) +
        (α₃ * Cθ) * (‖F‖ * ‖(U : PhaseSpace1 P)‖) +
        (α₄ * cθ0 * cv0) * (‖F‖ * ‖(U : PhaseSpace1 P)‖) +
        (α₄ * cθ0 * cv0) * (‖F‖ * ‖(U : PhaseSpace1 P)‖) := by
      linarith only [hmul, ht1, ht2, ht3, htα₃, hfu1, hfu2]
    refine hsum.trans_eq ?_; ring
  rw [mul_assoc C]
  exact htot.trans (add_le_add (mul_le_mul_of_nonneg_right (by dsimp only [C]; linarith only [])
    hnn) le_rfl)

private lemma lemma2_sys1_i (P : NanotubeSystem1Coeffs) (δ : ℝ) (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (lam : ℝ), δ < |lam| → ∀ (U : opB1Domain P) (F : PhaseSpace1 P),
      ((lam : ℂ) * Complex.I) • (U : PhaseSpace1 P) - opB1 P U = F →
      |lam| * ‖((U : PhaseSpace1 P).y : L2Interval P.l) -
          ((U : PhaseSpace1 P).φ : L2Interval P.l)‖ ^ 2 ≤
        C * ‖F‖ * ‖(U : PhaseSpace1 P)‖ := by
  let cs : ℝ := ((Real.pi / P.l) ^ 2) ^ (-P.τ₂) / P.γ₂
  let cu : ℝ := ((Real.pi / P.l) ^ 2) ^ (-P.τ₁) / P.γ₁
  let cy : ℝ := (P.l / Real.pi) * ((Real.sqrt P.κ₂)⁻¹ + (P.l / Real.pi) * (Real.sqrt P.b₂)⁻¹)
  let cφ : ℝ := (P.l / Real.pi) * ((Real.sqrt P.κ₁)⁻¹ + (P.l / Real.pi) * (Real.sqrt P.b₁)⁻¹)
  let cyφ : ℝ := (Real.sqrt P.jmath)⁻¹
  let C : ℝ := (2 / δ) * (cs + cu) + 2 * (cy + cφ) * cyφ + 1
  have hC : 0 < C := by
    dsimp only [C, cs, cu, cy, cφ, cyφ]
    positivity [hδ, P.hl, Real.pi_pos, P.hγ₁, P.hγ₂, P.hκ₁, P.hκ₂, P.hb₁, P.hb₂, P.hjmath]
  refine ⟨C, hC, fun lam hlam U F hFU ↦ ?_⟩
  obtain ⟨h1, _, _, _, h5, _, _, _, _⟩ := system1_resolvent_eq P lam U F hFU
  let d : L2Interval P.l := (U.1.y : L2Interval P.l) - (U.1.φ : L2Interval P.l)
  have hdiff : ((lam : ℂ) * Complex.I) • d - (U.1.s - U.1.u) =
      (F.y : L2Interval P.l) - (F.φ : L2Interval P.l) := by
    have h1' := congrArg Subtype.val h1; have h5' := congrArg Subtype.val h5
    simp only [Submodule.coe_sub, Submodule.coe_smul] at h1' h5'
    dsimp only [d]; rw [← h5', ← h1']; module
  have hpair := congrArg (fun g : L2Interval P.l ↦ ⟪g, d⟫_ℂ) hdiff
  rw [inner_sub_left, inner_smul_left, sys1_inner_self_complex d] at hpair
  have hid : -((lam : ℂ) * Complex.I) * ((‖d‖ ^ 2 : ℝ) : ℂ) =
      ⟪U.1.s, d⟫_ℂ - ⟪U.1.u, d⟫_ℂ + ⟪(F.y : L2Interval P.l), d⟫_ℂ -
        ⟪(F.φ : L2Interval P.l), d⟫_ℂ := by
    simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg, inner_sub_left] at hpair
    linear_combination hpair
  have hnorm_lhs : ‖-((lam : ℂ) * Complex.I) * ((‖d‖ ^ 2 : ℝ) : ℂ)‖ = |lam| * ‖d‖ ^ 2 := by
    rw [norm_mul, norm_neg, norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
      Real.norm_eq_abs, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
  have hnorm_rhs : ‖⟪U.1.s, d⟫_ℂ - ⟪U.1.u, d⟫_ℂ + ⟪(F.y : L2Interval P.l), d⟫_ℂ -
        ⟪(F.φ : L2Interval P.l), d⟫_ℂ‖ ≤
      (‖U.1.s‖ + ‖U.1.u‖) * ‖d‖ + (‖(F.y : L2Interval P.l)‖ + ‖(F.φ : L2Interval P.l)‖) * ‖d‖ := by
    have h1 := norm_sub_le (⟪U.1.s, d⟫_ℂ - ⟪U.1.u, d⟫_ℂ + ⟪(F.y : L2Interval P.l), d⟫_ℂ)
      ⟪(F.φ : L2Interval P.l), d⟫_ℂ
    have h2 := norm_add_le (⟪U.1.s, d⟫_ℂ - ⟪U.1.u, d⟫_ℂ) ⟪(F.y : L2Interval P.l), d⟫_ℂ
    have h3 := norm_sub_le ⟪U.1.s, d⟫_ℂ ⟪U.1.u, d⟫_ℂ
    have h4 := norm_inner_le_norm (𝕜 := ℂ) U.1.s d
    have h5 := norm_inner_le_norm (𝕜 := ℂ) U.1.u d
    have h6 := norm_inner_le_norm (𝕜 := ℂ) (F.y : L2Interval P.l) d
    have h7 := norm_inner_le_norm (𝕜 := ℂ) (F.φ : L2Interval P.l) d
    rw [add_mul, add_mul]; linarith only [h1, h2, h3, h4, h5, h6, h7]
  have hmain : |lam| * ‖d‖ ^ 2 ≤
      (‖U.1.s‖ + ‖U.1.u‖) * ‖d‖ +
        (‖(F.y : L2Interval P.l)‖ + ‖(F.φ : L2Interval P.l)‖) * ‖d‖ := by
    simpa only [← hid, hnorm_lhs] using hnorm_rhs
  have hy_s := sys1_young (a := ‖U.1.s‖) (b := ‖d‖) (show 0 < δ / 4 by positivity)
  have hy_u := sys1_young (a := ‖U.1.u‖) (b := ‖d‖) (show 0 < δ / 4 by positivity)
  rw [show 4 * (δ / 4) = δ by ring] at hy_s hy_u
  have hhalf : (|lam| / 2) * ‖d‖ ^ 2 ≤ (|lam| - δ / 2) * ‖d‖ ^ 2 :=
    mul_le_mul_of_nonneg_right (by linarith only [hlam]) (sq_nonneg _)
  have htwo : |lam| * ‖d‖ ^ 2 ≤
      (2 / δ) * (‖U.1.s‖ ^ 2 + ‖U.1.u‖ ^ 2) +
        2 * ((‖(F.y : L2Interval P.l)‖ + ‖(F.φ : L2Interval P.l)‖) * ‖d‖) := by
    rw [add_mul] at hmain
    have hlin : (|lam| - δ / 2) * ‖d‖ ^ 2 ≤ (‖U.1.s‖ ^ 2 + ‖U.1.u‖ ^ 2) / δ +
        (‖(F.y : L2Interval P.l)‖ + ‖(F.φ : L2Interval P.l)‖) * ‖d‖ := by
      rw [sub_mul, add_div]; linarith only [hmain, hy_s, hy_u]
    exact ((mul_le_mul_of_nonneg_left (hhalf.trans hlin) (by norm_num : (0 : ℝ) ≤ 2)).trans_eq'
      (by ring)).trans_eq (by ring)
  obtain ⟨hd_u, hd_s, _, _, _, _⟩ := sys1_dis1_pieces P lam U F hFU
  have hsu : (2 / δ) * (‖U.1.s‖ ^ 2 + ‖U.1.u‖ ^ 2) ≤
      ((2 / δ) * (cs + cu)) * (‖F‖ * ‖(U : PhaseSpace1 P)‖) :=
    (mul_le_mul_of_nonneg_left (add_le_add hd_s hd_u) (by positivity)).trans_eq
      (by dsimp only [cs, cu]; ring)
  have hF_bd : (‖(F.y : L2Interval P.l)‖ + ‖(F.φ : L2Interval P.l)‖) * ‖d‖ ≤
      ((cy + cφ) * cyφ) * (‖F‖ * ‖(U : PhaseSpace1 P)‖) := by
    have hFadd : ‖(F.y : L2Interval P.l)‖ + ‖(F.φ : L2Interval P.l)‖ ≤ (cy + cφ) * ‖F‖ := by
      simpa only [cy, cφ, add_mul] using add_le_add (PhaseSpace1.norm_y_le F)
        (PhaseSpace1.norm_phi_le F)
    have hcyφ_nn : 0 ≤ cy + cφ := by
      dsimp only [cy, cφ]; positivity [P.hl, Real.pi_pos, P.hκ₁, P.hκ₂, P.hb₁, P.hb₂]
    exact (mul_le_mul hFadd (PhaseSpace1.norm_y_sub_phi_le U.1) (norm_nonneg _)
      (mul_nonneg hcyφ_nn (norm_nonneg _))).trans_eq (by ring)
  have hFUnn : 0 ≤ ‖F‖ * ‖(U : PhaseSpace1 P)‖ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have htot := htwo.trans (add_le_add hsu (mul_le_mul_of_nonneg_left hF_bd (by norm_num)))
  rw [mul_assoc C]
  calc |lam| * ‖d‖ ^ 2 ≤ ((2 / δ) * (cs + cu) + 2 * (cy + cφ) * cyφ) *
        (‖F‖ * ‖(U : PhaseSpace1 P)‖) := htot.trans_eq (by ring)
    _ ≤ C * (‖F‖ * ‖(U : PhaseSpace1 P)‖) :=
        mul_le_mul_of_nonneg_right (by dsimp only [C]; linarith only []) hFUnn

private lemma lemma2_sys1_ii (P : NanotubeSystem1Coeffs) (δ : ℝ) (hδ : 0 < δ) :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ (lam : ℝ), δ < |lam| →
      ∀ (U : opB1Domain P) (F : PhaseSpace1 P),
      ((lam : ℂ) * Complex.I) • (U : PhaseSpace1 P) - opB1 P U = F →
      P.κ₁ * ‖weakDeriv P.l P.hl (U : PhaseSpace1 P).φ -
            ((U : PhaseSpace1 P).ψ : L2Interval P.l)‖ ^ 2 +
          P.b₁ * ‖weakDeriv P.l P.hl (U : PhaseSpace1 P).ψ‖ ^ 2 ≤
        ε * ‖(U : PhaseSpace1 P)‖ ^ 2 + C * ‖F‖ * ‖(U : PhaseSpace1 P)‖ := by
  intro ε hε
  obtain ⟨C₁, hC₁, hL1⟩ := lemma2_sys1_i P δ hδ
  obtain ⟨C₃, hC₃, hL3⟩ := lemma3_sys1 P (ε / (3 * P.ρ₂)) (by positivity [P.hρ₂])
  let cψ : ℝ := (P.l / Real.pi) * (Real.sqrt P.b₁)⁻¹
  let cDφ : ℝ := (Real.sqrt P.κ₁)⁻¹ + cψ
  let cφ : ℝ := (P.l / Real.pi) * cDφ
  let cu0 : ℝ := (Real.sqrt P.ρ₁)⁻¹
  let cv0 : ℝ := (Real.sqrt P.ρ₂)⁻¹
  let cu_dis : ℝ := ((Real.pi / P.l) ^ 2) ^ (-P.τ₁) / P.γ₁
  let CAθ : ℝ := P.β / (P.δ * P.K)
  let aτ₁ : ℝ := ((Real.pi / P.l) ^ 2) ^ (P.τ₁ / 2 - 1 / 2)
  let ηj : ℝ := (ε / 3) / (cφ ^ 2 + 1)
  let ηδ : ℝ := (ε / 3) / (cψ ^ 2 + 1)
  have hηj : 0 < ηj := by positivity
  have hηδ : 0 < ηδ := by positivity
  let C₀ : ℝ := P.ρ₁ * cu_dis + P.ρ₂ * C₃ + 2 * P.ρ₁ * cu0 * cφ + 2 * P.ρ₂ * cv0 * cψ +
    P.γ₁ * (aτ₁ * cDφ) ^ 2 + (P.jmath ^ 2 / (4 * ηj)) * (C₁ / δ) +
    (P.δ ^ 2 / (4 * ηδ)) * CAθ
  let C : ℝ := C₀ + 1
  have hC : 0 < C := by
    dsimp only [C, C₀, cu_dis, cu0, cv0, cφ, cψ, cDφ, CAθ, aτ₁]
    positivity [hδ, P.hl, Real.pi_pos, P.hρ₁, P.hρ₂, P.hb₁, P.hκ₁, P.hγ₁, P.hδ, P.hK, P.hβ,
      P.hjmath, hC₁, hC₃, hηj, hηδ]
  refine ⟨C, hC, fun lam hlam U F hFU ↦ ?_⟩
  obtain ⟨h1, h2, h3, h4, _, _, _, _, _⟩ := system1_resolvent_eq P lam U F hFU
  let W₁ : h2DirichletSubmodule P.l := ⟨(P.κ₁ : ℂ) • (U.1.φ : L2Interval P.l) +
    (P.γ₁ : ℂ) • fracNegPowCLM P.l P.hl (sub_nonpos.mpr P.hτ₁.2) U.1.u, opB1Domain_w1_mem U.2⟩
  let ψ₂ : h2DirichletSubmodule P.l := ⟨(U.1.ψ : L2Interval P.l), opB1Domain_psi_mem U.2⟩
  let θ₂ : h2DirichletSubmodule P.l := ⟨(U.1.θ : L2Interval P.l), opB1Domain_theta_mem_h2 U.2⟩
  let u₁ : h1ZeroSubmodule P.l := ⟨U.1.u, opB1Domain_u_mem U.2⟩
  have h2s : ((lam : ℂ) * Complex.I * (P.ρ₁ : ℂ)) • U.1.u + dirichletLaplacian P.l P.hl W₁ +
      (P.κ₁ : ℂ) • weakDeriv P.l P.hl U.1.ψ -
      (P.jmath : ℂ) • ((U.1.y : L2Interval P.l) - (U.1.φ : L2Interval P.l)) =
      (P.ρ₁ : ℂ) • F.u := by
    have hm := congrArg ((P.ρ₁ : ℂ) • ·) h2
    have hne : (P.ρ₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr P.hρ₁.ne'
    simp only [smul_add, smul_sub, smul_smul, mul_inv_cancel₀ hne, mul_div_cancel₀ _ hne,
      one_smul] at hm
    rw [mul_comm (P.ρ₁ : ℂ), ← smul_sub] at hm; exact hm
  have h4s : ((lam : ℂ) * Complex.I * (P.ρ₂ : ℂ)) • U.1.v +
      (P.b₁ : ℂ) • dirichletLaplacian P.l P.hl ψ₂ -
      (P.κ₁ : ℂ) • (weakDeriv P.l P.hl U.1.φ - (U.1.ψ : L2Interval P.l)) -
      (P.δ : ℂ) • dirichletLaplacian P.l P.hl θ₂ = (P.ρ₂ : ℂ) • F.v := by
    have hm := congrArg ((P.ρ₂ : ℂ) • ·) h4
    have hne : (P.ρ₂ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr P.hρ₂.ne'
    simp only [smul_add, smul_sub, smul_smul, mul_div_cancel₀ _ hne] at hm
    rw [mul_comm (P.ρ₂ : ℂ), ← smul_sub] at hm; exact hm
  have hp2 := congrArg (fun g : L2Interval P.l ↦ ⟪g, (U.1.φ : L2Interval P.l)⟫_ℂ) h2s
  have hp4 := congrArg (fun g : L2Interval P.l ↦ ⟪g, (U.1.ψ : L2Interval P.l)⟫_ℂ) h4s
  have hW₁_in := sys1_coupled_lap_inner P.hl P.hτ₁ W₁ u₁ U.1.φ F.φ (by ext1; rfl)
    (sys1_disp_vel_h1 (opB1Domain_u_mem U.2) h1)
  simp only [inner_add_left, inner_sub_left, inner_smul_left, Complex.conj_ofReal] at hp2 hp4
  rw [sys1_imag_inner_swap, sys1_disp_vel_L2 (opB1Domain_u_mem U.2) h1, inner_add_right,
    sys1_inner_self_complex U.1.u, hW₁_in, inner_weakDeriv_left P.hl U.1.ψ U.1.φ] at hp2
  rw [sys1_imag_inner_swap, sys1_disp_vel_L2 (opB1Domain_v_mem U.2) h3, inner_add_right,
    sys1_inner_self_complex U.1.v, inner_dirichletLaplacian_left P.hl ψ₂ U.1.ψ,
    sys1_inner_self_complex (weakDeriv P.l P.hl U.1.ψ),
    sys1_inner_self_complex (U.1.ψ : L2Interval P.l)] at hp4
  have hre := congrArg Complex.re (congrArg₂ (· + ·) hp2 hp4)
  simp only [Complex.add_re, Complex.sub_re, Complex.neg_re, Complex.neg_im, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, zero_mul, sub_zero,
    mul_zero] at hre
  have hid_real : P.κ₁ * ‖weakDeriv P.l P.hl U.1.φ - (U.1.ψ : L2Interval P.l)‖ ^ 2 +
        P.b₁ * ‖weakDeriv P.l P.hl U.1.ψ‖ ^ 2 =
      P.ρ₁ * ‖U.1.u‖ ^ 2 + P.ρ₂ * ‖U.1.v‖ ^ 2 +
        P.ρ₁ * (⟪U.1.u, (F.φ : L2Interval P.l)⟫_ℂ).re +
        P.ρ₂ * (⟪U.1.v, (F.ψ : L2Interval P.l)⟫_ℂ).re +
        P.γ₁ * (⟪sys1_fracPowHalfOfH1 P.hl P.hτ₁ F.φ,
          sys1_fracPowHalfOfH1 P.hl P.hτ₁ U.1.φ⟫_ℂ).re +
        P.jmath * (⟪(U.1.y : L2Interval P.l) - (U.1.φ : L2Interval P.l),
          (U.1.φ : L2Interval P.l)⟫_ℂ).re +
        P.δ * (⟪dirichletLaplacian P.l P.hl θ₂, (U.1.ψ : L2Interval P.l)⟫_ℂ).re +
        P.ρ₁ * (⟪F.u, (U.1.φ : L2Interval P.l)⟫_ℂ).re +
        P.ρ₂ * (⟪F.v, (U.1.ψ : L2Interval P.l)⟫_ℂ).re := by
    rw [sys1_norm_sub_sq_re, inner_sub_left, Complex.sub_re]; linear_combination hre
  obtain ⟨hd_u, _, _, hd_Aθ, _, _⟩ := sys1_dis1_pieces P lam U F hFU
  have hcu0 : 0 ≤ cu0 := by dsimp only [cu0]; positivity
  have hcv0 : 0 ≤ cv0 := by dsimp only [cv0]; positivity
  have hcDφ : 0 ≤ cDφ := by dsimp only [cDφ, cψ]; positivity [P.hl, Real.pi_pos]
  have hb_u : P.ρ₁ * ‖U.1.u‖ ^ 2 ≤ (P.ρ₁ * cu_dis) * (‖F‖ * ‖(U : PhaseSpace1 P)‖) :=
    (mul_le_mul_of_nonneg_left hd_u P.hρ₁.le).trans_eq (by dsimp only [cu_dis]; ring)
  have hb_v : P.ρ₂ * ‖U.1.v‖ ^ 2 ≤
      (ε / 3) * ‖(U : PhaseSpace1 P)‖ ^ 2 + (P.ρ₂ * C₃) * (‖F‖ * ‖(U : PhaseSpace1 P)‖) := by
    refine (mul_le_mul_of_nonneg_left (hL3 lam U F hFU) P.hρ₂.le).trans_eq ?_
    field_simp [P.hρ₂.ne']; ring
  have hb_u_pair : P.ρ₁ * (⟪U.1.u, (F.φ : L2Interval P.l)⟫_ℂ).re +
        P.ρ₁ * (⟪F.u, (U.1.φ : L2Interval P.l)⟫_ℂ).re ≤
      (2 * P.ρ₁ * cu0 * cφ) * (‖F‖ * ‖(U : PhaseSpace1 P)‖) :=
    sys1_re_inner_pair_le P.hρ₁.le hcu0 (norm_nonneg F) (norm_nonneg U.1)
      (PhaseSpace1.norm_u_le U.1) (PhaseSpace1.norm_phi_le F)
      (PhaseSpace1.norm_u_le F) (PhaseSpace1.norm_phi_le U.1)
  have hb_v_pair : P.ρ₂ * (⟪U.1.v, (F.ψ : L2Interval P.l)⟫_ℂ).re +
        P.ρ₂ * (⟪F.v, (U.1.ψ : L2Interval P.l)⟫_ℂ).re ≤
      (2 * P.ρ₂ * cv0 * cψ) * (‖F‖ * ‖(U : PhaseSpace1 P)‖) :=
    sys1_re_inner_pair_le P.hρ₂.le hcv0 (norm_nonneg F) (norm_nonneg U.1)
      (PhaseSpace1.norm_v_le U.1) (PhaseSpace1.norm_psi_le F)
      (PhaseSpace1.norm_v_le F) (PhaseSpace1.norm_psi_le U.1)
  have hb_γ₁ : P.γ₁ * (⟪sys1_fracPowHalfOfH1 P.hl P.hτ₁ F.φ,
        sys1_fracPowHalfOfH1 P.hl P.hτ₁ U.1.φ⟫_ℂ).re ≤
      (P.γ₁ * (aτ₁ * cDφ) ^ 2) * (‖F‖ * ‖(U : PhaseSpace1 P)‖) :=
    sys1_re_fracPowHalf_inner_le P.hl P.hτ₁ P.hγ₁.le hcDφ (norm_nonneg F)
      (PhaseSpace1.norm_weakDeriv_phi_le F) (PhaseSpace1.norm_weakDeriv_phi_le U.1)
  have hyφ_sq := sys1_div_abs_lam_le hδ hlam hC₁.le (norm_nonneg F) (norm_nonneg U.1)
    (hL1 lam hlam U F hFU)
  have hηj_bd : ηj * cφ ^ 2 ≤ ε / 3 := sys1_eta_mul_sq_le (by positivity)
  have hb_j : P.jmath * (⟪(U.1.y : L2Interval P.l) - (U.1.φ : L2Interval P.l),
        (U.1.φ : L2Interval P.l)⟫_ℂ).re ≤
      (P.jmath ^ 2 / (4 * ηj) * (C₁ / δ)) * (‖F‖ * ‖(U : PhaseSpace1 P)‖) +
        (ε / 3) * ‖(U : PhaseSpace1 P)‖ ^ 2 :=
    (mul_le_mul_of_nonneg_left (sys1_re_le_norm_inner _ _) P.hjmath.le).trans
      (sys1_young_prod hηj hyφ_sq (sys1_norm_phi_sq_le_energy P U.1) hηj_bd)
  have hηδ_bd : ηδ * ((P.l / Real.pi) ^ 2 * P.b₁⁻¹) ≤ ε / 3 := by
    rw [show (P.l / Real.pi) ^ 2 * P.b₁⁻¹ = cψ ^ 2 by
      dsimp only [cψ]; rw [mul_pow, inv_pow, Real.sq_sqrt P.hb₁.le]]
    exact sys1_eta_mul_sq_le (by positivity)
  have hb_δ : P.δ * (⟪dirichletLaplacian P.l P.hl θ₂, (U.1.ψ : L2Interval P.l)⟫_ℂ).re ≤
      (P.δ ^ 2 / (4 * ηδ) * CAθ) * (‖F‖ * ‖(U : PhaseSpace1 P)‖) +
        (ε / 3) * ‖(U : PhaseSpace1 P)‖ ^ 2 :=
    (mul_le_mul_of_nonneg_left (sys1_re_le_norm_inner _ _) P.hδ.le).trans
      (sys1_young_prod hηδ hd_Aθ (sys1_norm_psi_sq_le_energy P U.1) hηδ_bd)
  have htot : P.κ₁ * ‖weakDeriv P.l P.hl U.1.φ - (U.1.ψ : L2Interval P.l)‖ ^ 2 +
        P.b₁ * ‖weakDeriv P.l P.hl U.1.ψ‖ ^ 2 ≤
      C₀ * (‖F‖ * ‖(U : PhaseSpace1 P)‖) + ε * ‖(U : PhaseSpace1 P)‖ ^ 2 := by
    have hsum : P.κ₁ * ‖weakDeriv P.l P.hl U.1.φ - (U.1.ψ : L2Interval P.l)‖ ^ 2 +
          P.b₁ * ‖weakDeriv P.l P.hl U.1.ψ‖ ^ 2 ≤
        (P.ρ₁ * cu_dis) * (‖F‖ * ‖(U : PhaseSpace1 P)‖) +
          ((ε / 3) * ‖(U : PhaseSpace1 P)‖ ^ 2 + (P.ρ₂ * C₃) * (‖F‖ * ‖(U : PhaseSpace1 P)‖)) +
          (2 * P.ρ₁ * cu0 * cφ) * (‖F‖ * ‖(U : PhaseSpace1 P)‖) +
          (2 * P.ρ₂ * cv0 * cψ) * (‖F‖ * ‖(U : PhaseSpace1 P)‖) +
          (P.γ₁ * (aτ₁ * cDφ) ^ 2) * (‖F‖ * ‖(U : PhaseSpace1 P)‖) +
          ((P.jmath ^ 2 / (4 * ηj) * (C₁ / δ)) * (‖F‖ * ‖(U : PhaseSpace1 P)‖) +
            (ε / 3) * ‖(U : PhaseSpace1 P)‖ ^ 2) +
          ((P.δ ^ 2 / (4 * ηδ) * CAθ) * (‖F‖ * ‖(U : PhaseSpace1 P)‖) +
            (ε / 3) * ‖(U : PhaseSpace1 P)‖ ^ 2) := by
      linarith only [hid_real, hb_u, hb_v, hb_u_pair, hb_v_pair, hb_γ₁, hb_j, hb_δ]
    refine hsum.trans_eq ?_; dsimp only [C₀]; ring
  have hC_mul : C₀ * (‖F‖ * ‖(U : PhaseSpace1 P)‖) ≤ C * (‖F‖ * ‖(U : PhaseSpace1 P)‖) :=
    mul_le_mul_of_nonneg_right (by dsimp only [C]; linarith only [])
      (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  rw [mul_assoc C]; linarith only [htot, hC_mul]

private lemma lemma2_sys1_iii (P : NanotubeSystem1Coeffs) (δ : ℝ) (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (lam : ℝ), δ < |lam| → ∀ (U : opB1Domain P) (F : PhaseSpace1 P),
      ((lam : ℂ) * Complex.I) • (U : PhaseSpace1 P) - opB1 P U = F →
      P.κ₂ * ‖weakDeriv P.l P.hl (U : PhaseSpace1 P).y -
            ((U : PhaseSpace1 P).z : L2Interval P.l)‖ ^ 2 +
          P.b₂ * ‖weakDeriv P.l P.hl (U : PhaseSpace1 P).z‖ ^ 2 ≤
        C * ‖F‖ * ‖(U : PhaseSpace1 P)‖ := by
  obtain ⟨C₁, hC₁, hL1⟩ := lemma2_sys1_i P δ hδ
  let cz : ℝ := (P.l / Real.pi) * (Real.sqrt P.b₂)⁻¹
  let cDy : ℝ := (Real.sqrt P.κ₂)⁻¹ + cz
  let cy : ℝ := (P.l / Real.pi) * cDy
  let cDz : ℝ := (Real.sqrt P.b₂)⁻¹
  let cs0 : ℝ := (Real.sqrt P.ρ₃)⁻¹
  let cw0 : ℝ := (Real.sqrt P.ρ₄)⁻¹
  let cs_dis : ℝ := ((Real.pi / P.l) ^ 2) ^ (-P.τ₂) / P.γ₂
  let cw_dis : ℝ := ((Real.pi / P.l) ^ 2) ^ (-P.τ₃) / P.γ₃
  let cyφ : ℝ := (Real.sqrt P.jmath)⁻¹
  let aτ₂ : ℝ := ((Real.pi / P.l) ^ 2) ^ (P.τ₂ / 2 - 1 / 2)
  let aτ₃ : ℝ := ((Real.pi / P.l) ^ 2) ^ (P.τ₃ / 2 - 1 / 2)
  let C₀ : ℝ := P.ρ₃ * cs_dis + P.ρ₄ * cw_dis + 2 * P.ρ₃ * cs0 * cy + 2 * P.ρ₄ * cw0 * cz +
    P.γ₂ * (aτ₂ * cDy) ^ 2 + P.γ₃ * (aτ₃ * cDz) ^ 2 +
    (P.jmath / δ) * (((C₁ / δ) + cs_dis) / 2 + cyφ * cy)
  let C : ℝ := C₀ + 1
  have hC : 0 < C := by
    dsimp only [C, C₀, cs_dis, cw_dis, cs0, cw0, cy, cz, cDy, cDz, cyφ, aτ₂, aτ₃]
    positivity [hδ, P.hl, Real.pi_pos, P.hρ₃, P.hρ₄, P.hb₂, P.hκ₂, P.hγ₂, P.hγ₃, P.hjmath, hC₁]
  refine ⟨C, hC, fun lam hlam U F hFU ↦ ?_⟩
  obtain ⟨_, _, _, _, h5, h6, h7, h8, _⟩ := system1_resolvent_eq P lam U F hFU
  let W₃ : h2DirichletSubmodule P.l := ⟨(P.κ₂ : ℂ) • (U.1.y : L2Interval P.l) +
    (P.γ₂ : ℂ) • fracNegPowCLM P.l P.hl (sub_nonpos.mpr P.hτ₂.2) U.1.s, opB1Domain_w3_mem U.2⟩
  let W₄ : h2DirichletSubmodule P.l := ⟨(P.b₂ : ℂ) • (U.1.z : L2Interval P.l) +
    (P.γ₃ : ℂ) • fracNegPowCLM P.l P.hl (sub_nonpos.mpr P.hτ₃.2) U.1.w, opB1Domain_w4_mem U.2⟩
  let s₁ : h1ZeroSubmodule P.l := ⟨U.1.s, opB1Domain_s_mem U.2⟩
  let w₁ : h1ZeroSubmodule P.l := ⟨U.1.w, opB1Domain_w_mem U.2⟩
  have h6s : ((lam : ℂ) * Complex.I * (P.ρ₃ : ℂ)) • U.1.s + dirichletLaplacian P.l P.hl W₃ +
      (P.κ₂ : ℂ) • weakDeriv P.l P.hl U.1.z +
      (P.jmath : ℂ) • ((U.1.y : L2Interval P.l) - (U.1.φ : L2Interval P.l)) =
      (P.ρ₃ : ℂ) • F.s := by
    have hm := congrArg ((P.ρ₃ : ℂ) • ·) h6
    have hne : (P.ρ₃ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr P.hρ₃.ne'
    simp only [smul_add, smul_sub, smul_smul, mul_inv_cancel₀ hne, mul_div_cancel₀ _ hne,
      one_smul] at hm
    rw [mul_comm (P.ρ₃ : ℂ), ← smul_sub] at hm; exact hm
  have h8s : ((lam : ℂ) * Complex.I * (P.ρ₄ : ℂ)) • U.1.w + dirichletLaplacian P.l P.hl W₄ -
      (P.κ₂ : ℂ) • (weakDeriv P.l P.hl U.1.y - (U.1.z : L2Interval P.l)) = (P.ρ₄ : ℂ) • F.w := by
    have hm := congrArg ((P.ρ₄ : ℂ) • ·) h8
    have hne : (P.ρ₄ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr P.hρ₄.ne'
    simp only [smul_add, smul_sub, smul_smul, mul_inv_cancel₀ hne, mul_div_cancel₀ _ hne,
      one_smul] at hm
    rw [mul_comm (P.ρ₄ : ℂ), ← smul_sub] at hm; exact hm
  have hp6 := congrArg (fun g : L2Interval P.l ↦ ⟪g, (U.1.y : L2Interval P.l)⟫_ℂ) h6s
  have hp8 := congrArg (fun g : L2Interval P.l ↦ ⟪g, (U.1.z : L2Interval P.l)⟫_ℂ) h8s
  have h5_L2 := sys1_disp_vel_L2 (opB1Domain_s_mem U.2) h5
  have hW₃_in := sys1_coupled_lap_inner P.hl P.hτ₂ W₃ s₁ U.1.y F.y (by ext1; rfl)
    (sys1_disp_vel_h1 (opB1Domain_s_mem U.2) h5)
  have hW₄_in := sys1_coupled_lap_inner P.hl P.hτ₃ W₄ w₁ U.1.z F.z (by ext1; rfl)
    (sys1_disp_vel_h1 (opB1Domain_w_mem U.2) h7)
  simp only [inner_add_left, inner_sub_left, inner_smul_left, Complex.conj_ofReal] at hp6 hp8
  rw [sys1_imag_inner_swap, h5_L2, inner_add_right, sys1_inner_self_complex U.1.s, hW₃_in,
    inner_weakDeriv_left P.hl U.1.z U.1.y] at hp6
  rw [sys1_imag_inner_swap, sys1_disp_vel_L2 (opB1Domain_w_mem U.2) h7, inner_add_right,
    sys1_inner_self_complex U.1.w, hW₄_in, sys1_inner_self_complex (U.1.z : L2Interval P.l)] at hp8
  have hre := congrArg Complex.re (congrArg₂ (· + ·) hp6 hp8)
  simp only [Complex.add_re, Complex.sub_re, Complex.neg_re, Complex.neg_im, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, zero_mul, sub_zero,
    mul_zero] at hre
  have hid_real : P.κ₂ * ‖weakDeriv P.l P.hl U.1.y - (U.1.z : L2Interval P.l)‖ ^ 2 +
        P.b₂ * ‖weakDeriv P.l P.hl U.1.z‖ ^ 2 =
      P.ρ₃ * ‖U.1.s‖ ^ 2 + P.ρ₄ * ‖U.1.w‖ ^ 2 +
        P.ρ₃ * (⟪U.1.s, (F.y : L2Interval P.l)⟫_ℂ).re +
        P.ρ₄ * (⟪U.1.w, (F.z : L2Interval P.l)⟫_ℂ).re +
        P.γ₂ * (⟪sys1_fracPowHalfOfH1 P.hl P.hτ₂ F.y,
          sys1_fracPowHalfOfH1 P.hl P.hτ₂ U.1.y⟫_ℂ).re +
        P.γ₃ * (⟪sys1_fracPowHalfOfH1 P.hl P.hτ₃ F.z,
          sys1_fracPowHalfOfH1 P.hl P.hτ₃ U.1.z⟫_ℂ).re +
        (-(P.jmath * (⟪(U.1.y : L2Interval P.l) - (U.1.φ : L2Interval P.l),
          (U.1.y : L2Interval P.l)⟫_ℂ).re)) +
        P.ρ₃ * (⟪F.s, (U.1.y : L2Interval P.l)⟫_ℂ).re +
        P.ρ₄ * (⟪F.w, (U.1.z : L2Interval P.l)⟫_ℂ).re := by
    rw [sys1_norm_sub_sq_re, inner_sub_left, Complex.sub_re]; linear_combination hre
  obtain ⟨_, hd_s, hd_w, _, _, _⟩ := sys1_dis1_pieces P lam U F hFU
  have hcs0 : 0 ≤ cs0 := by dsimp only [cs0]; positivity
  have hcw0 : 0 ≤ cw0 := by dsimp only [cw0]; positivity
  have hcDy : 0 ≤ cDy := by dsimp only [cDy, cz]; positivity [P.hl, Real.pi_pos]
  have hcDz : 0 ≤ cDz := by dsimp only [cDz]; positivity
  have hb_s : P.ρ₃ * ‖U.1.s‖ ^ 2 ≤ (P.ρ₃ * cs_dis) * (‖F‖ * ‖(U : PhaseSpace1 P)‖) :=
    (mul_le_mul_of_nonneg_left hd_s P.hρ₃.le).trans_eq (by dsimp only [cs_dis]; ring)
  have hb_w : P.ρ₄ * ‖U.1.w‖ ^ 2 ≤ (P.ρ₄ * cw_dis) * (‖F‖ * ‖(U : PhaseSpace1 P)‖) :=
    (mul_le_mul_of_nonneg_left hd_w P.hρ₄.le).trans_eq (by dsimp only [cw_dis]; ring)
  have hb_s_pair : P.ρ₃ * (⟪U.1.s, (F.y : L2Interval P.l)⟫_ℂ).re +
        P.ρ₃ * (⟪F.s, (U.1.y : L2Interval P.l)⟫_ℂ).re ≤
      (2 * P.ρ₃ * cs0 * cy) * (‖F‖ * ‖(U : PhaseSpace1 P)‖) :=
    sys1_re_inner_pair_le P.hρ₃.le hcs0 (norm_nonneg F) (norm_nonneg U.1)
      (PhaseSpace1.norm_s_le U.1) (PhaseSpace1.norm_y_le F)
      (PhaseSpace1.norm_s_le F) (PhaseSpace1.norm_y_le U.1)
  have hb_w_pair : P.ρ₄ * (⟪U.1.w, (F.z : L2Interval P.l)⟫_ℂ).re +
        P.ρ₄ * (⟪F.w, (U.1.z : L2Interval P.l)⟫_ℂ).re ≤
      (2 * P.ρ₄ * cw0 * cz) * (‖F‖ * ‖(U : PhaseSpace1 P)‖) :=
    sys1_re_inner_pair_le P.hρ₄.le hcw0 (norm_nonneg F) (norm_nonneg U.1)
      (PhaseSpace1.norm_w_le U.1) (PhaseSpace1.norm_z_le F)
      (PhaseSpace1.norm_w_le F) (PhaseSpace1.norm_z_le U.1)
  have hb_γ₂ : P.γ₂ * (⟪sys1_fracPowHalfOfH1 P.hl P.hτ₂ F.y,
        sys1_fracPowHalfOfH1 P.hl P.hτ₂ U.1.y⟫_ℂ).re ≤
      (P.γ₂ * (aτ₂ * cDy) ^ 2) * (‖F‖ * ‖(U : PhaseSpace1 P)‖) :=
    sys1_re_fracPowHalf_inner_le P.hl P.hτ₂ P.hγ₂.le hcDy (norm_nonneg F)
      (PhaseSpace1.norm_weakDeriv_y_le F) (PhaseSpace1.norm_weakDeriv_y_le U.1)
  have hb_γ₃ : P.γ₃ * (⟪sys1_fracPowHalfOfH1 P.hl P.hτ₃ F.z,
        sys1_fracPowHalfOfH1 P.hl P.hτ₃ U.1.z⟫_ℂ).re ≤
      (P.γ₃ * (aτ₃ * cDz) ^ 2) * (‖F‖ * ‖(U : PhaseSpace1 P)‖) :=
    sys1_re_fracPowHalf_inner_le P.hl P.hτ₃ P.hγ₃.le hcDz (norm_nonneg F)
      (PhaseSpace1.norm_weakDeriv_z_le F) (PhaseSpace1.norm_weakDeriv_z_le U.1)
  have hb_j : -(P.jmath * (⟪(U.1.y : L2Interval P.l) - (U.1.φ : L2Interval P.l),
        (U.1.y : L2Interval P.l)⟫_ℂ).re) ≤
      ((P.jmath / δ) * (((C₁ / δ) + cs_dis) / 2 + cyφ * cy)) * (‖F‖ * ‖(U : PhaseSpace1 P)‖) := by
    have hlam_pos : 0 < |lam| := hδ.trans hlam
    have hlam_ne : (lam : ℂ) * Complex.I ≠ 0 :=
      mul_ne_zero (Complex.ofReal_ne_zero.mpr (abs_pos.mp hlam_pos)) Complex.I_ne_zero
    have hy_eq : (U.1.y : L2Interval P.l) =
        ((lam : ℂ) * Complex.I)⁻¹ • (U.1.s + (F.y : L2Interval P.l)) := by
      rw [← h5_L2, smul_smul, inv_mul_cancel₀ hlam_ne, one_smul]
    let d : L2Interval P.l := (U.1.y : L2Interval P.l) - (U.1.φ : L2Interval P.l)
    have hnorm_eq : ‖⟪d, (U.1.y : L2Interval P.l)⟫_ℂ‖ ≤
        |lam|⁻¹ * (‖d‖ * ‖U.1.s‖ + ‖d‖ * ‖(F.y : L2Interval P.l)‖) := by
      rw [hy_eq, inner_smul_right, norm_mul, norm_inv, norm_mul, Complex.norm_real, Complex.norm_I,
        mul_one, Real.norm_eq_abs, inner_add_right]
      exact mul_le_mul_of_nonneg_left
        ((norm_add_le _ _).trans (add_le_add (norm_inner_le_norm _ _) (norm_inner_le_norm _ _)))
        (inv_nonneg.mpr (abs_nonneg _))
    have hd_sq := sys1_div_abs_lam_le hδ hlam hC₁.le (norm_nonneg F) (norm_nonneg U.1)
      (hL1 lam hlam U F hFU)
    have hds : ‖d‖ * ‖U.1.s‖ ≤ (((C₁ / δ) + cs_dis) / 2) * (‖F‖ * ‖(U : PhaseSpace1 P)‖) :=
      (sys1_mul_le_mean_sq _ _).trans
        ((div_le_div_of_nonneg_right (add_le_add hd_sq hd_s) (by norm_num)).trans_eq
          (by dsimp only [cs_dis]; ring))
    have hdFy : ‖d‖ * ‖(F.y : L2Interval P.l)‖ ≤ (cyφ * cy) * (‖F‖ * ‖(U : PhaseSpace1 P)‖) :=
      (mul_le_mul (PhaseSpace1.norm_y_sub_phi_le U.1) (PhaseSpace1.norm_y_le F) (norm_nonneg _)
        (by positivity [cyφ])).trans_eq (by dsimp only [cyφ, cy, cDy, cz]; ring)
    have hprod := mul_le_mul ((inv_le_inv₀ hlam_pos hδ).mpr hlam.le) (add_le_add hds hdFy)
      (by positivity) (inv_nonneg.mpr hδ.le)
    have h1 := mul_le_mul_of_nonneg_left
      ((sys1_neg_re_le_norm _).trans (hnorm_eq.trans hprod)) P.hjmath.le
    exact (h1.trans_eq' (mul_neg _ _)).trans_eq (by ring)
  have htot : P.κ₂ * ‖weakDeriv P.l P.hl U.1.y - (U.1.z : L2Interval P.l)‖ ^ 2 +
        P.b₂ * ‖weakDeriv P.l P.hl U.1.z‖ ^ 2 ≤ C₀ * (‖F‖ * ‖(U : PhaseSpace1 P)‖) := by
    have hsum : P.κ₂ * ‖weakDeriv P.l P.hl U.1.y - (U.1.z : L2Interval P.l)‖ ^ 2 +
          P.b₂ * ‖weakDeriv P.l P.hl U.1.z‖ ^ 2 ≤
        (P.ρ₃ * cs_dis) * (‖F‖ * ‖(U : PhaseSpace1 P)‖) +
          (P.ρ₄ * cw_dis) * (‖F‖ * ‖(U : PhaseSpace1 P)‖) +
          (2 * P.ρ₃ * cs0 * cy) * (‖F‖ * ‖(U : PhaseSpace1 P)‖) +
          (2 * P.ρ₄ * cw0 * cz) * (‖F‖ * ‖(U : PhaseSpace1 P)‖) +
          (P.γ₂ * (aτ₂ * cDy) ^ 2) * (‖F‖ * ‖(U : PhaseSpace1 P)‖) +
          (P.γ₃ * (aτ₃ * cDz) ^ 2) * (‖F‖ * ‖(U : PhaseSpace1 P)‖) +
          ((P.jmath / δ) * (((C₁ / δ) + cs_dis) / 2 + cyφ * cy)) *
            (‖F‖ * ‖(U : PhaseSpace1 P)‖) := by
      linarith only [hid_real, hb_s, hb_w, hb_s_pair, hb_w_pair, hb_γ₂, hb_γ₃, hb_j]
    refine hsum.trans_eq ?_; dsimp only [C₀]; ring
  have hC_mul : C₀ * (‖F‖ * ‖(U : PhaseSpace1 P)‖) ≤ C * (‖F‖ * ‖(U : PhaseSpace1 P)‖) :=
    mul_le_mul_of_nonneg_right (by dsimp only [C]; linarith only [])
      (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  rw [mul_assoc C]; exact htot.trans hC_mul

/-- Joint statement of `Lemma \ref{Lemma2}` (`\eqref{Item01Lemma2}`, `\eqref{Item02Lemma2}`,
`\eqref{Item03Lemma2}`) for high frequencies `|λ| > δ > 0`. -/
theorem lemma2_sys1 (P : NanotubeSystem1Coeffs) (δ : ℝ) (hδ : 0 < δ) :
    (∃ C₁ : ℝ, 0 < C₁ ∧ ∀ (lam : ℝ), δ < |lam| → ∀ (U : opB1Domain P) (F : PhaseSpace1 P),
      ((lam : ℂ) * Complex.I) • (U : PhaseSpace1 P) - opB1 P U = F →
      |lam| * ‖((U : PhaseSpace1 P).y : L2Interval P.l) -
          ((U : PhaseSpace1 P).φ : L2Interval P.l)‖ ^ 2 ≤
        C₁ * ‖F‖ * ‖(U : PhaseSpace1 P)‖) ∧
    (∀ ε : ℝ, 0 < ε → ∃ C₂ : ℝ, 0 < C₂ ∧ ∀ (lam : ℝ), δ < |lam| →
      ∀ (U : opB1Domain P) (F : PhaseSpace1 P),
      ((lam : ℂ) * Complex.I) • (U : PhaseSpace1 P) - opB1 P U = F →
      P.κ₁ * ‖weakDeriv P.l P.hl (U : PhaseSpace1 P).φ -
            ((U : PhaseSpace1 P).ψ : L2Interval P.l)‖ ^ 2 +
          P.b₁ * ‖weakDeriv P.l P.hl (U : PhaseSpace1 P).ψ‖ ^ 2 ≤
        ε * ‖(U : PhaseSpace1 P)‖ ^ 2 + C₂ * ‖F‖ * ‖(U : PhaseSpace1 P)‖) ∧
    (∃ C₃ : ℝ, 0 < C₃ ∧ ∀ (lam : ℝ), δ < |lam| → ∀ (U : opB1Domain P) (F : PhaseSpace1 P),
      ((lam : ℂ) * Complex.I) • (U : PhaseSpace1 P) - opB1 P U = F →
      P.κ₂ * ‖weakDeriv P.l P.hl (U : PhaseSpace1 P).y -
            ((U : PhaseSpace1 P).z : L2Interval P.l)‖ ^ 2 +
          P.b₂ * ‖weakDeriv P.l P.hl (U : PhaseSpace1 P).z‖ ^ 2 ≤
        C₃ * ‖F‖ * ‖(U : PhaseSpace1 P)‖) :=
  ⟨lemma2_sys1_i P δ hδ, lemma2_sys1_ii P δ hδ, lemma2_sys1_iii P δ hδ⟩

end KeyEstimates

/-! ### 4. High-Frequency Resolvent Estimate, `i ℝ ⊆ ρ(B₁)`, and Exponential Decay -/

section ExponentialDecay

/-- High-frequency a priori estimates `\eqref{Eq012Exponential}` and `\eqref{EqvExponencial}`
for System 01 across all `(τ₁, τ₂, τ₃) ∈ [0, 1]^3`. -/
theorem apriori_sys1 (P : NanotubeSystem1Coeffs) (δ : ℝ) (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (lam : ℝ), δ < |lam| → ∀ (U : opB1Domain P) (F : PhaseSpace1 P),
      ((lam : ℂ) * Complex.I) • (U : PhaseSpace1 P) - opB1 P U = F →
      ‖(U : PhaseSpace1 P)‖ ^ 2 ≤ C * ‖F‖ * ‖(U : PhaseSpace1 P)‖ ∧
        ‖(U : PhaseSpace1 P)‖ ≤ C * ‖F‖ := by
  obtain ⟨⟨C₁, hC₁, hL2i⟩, hL2ii, ⟨C₃, hC₃, hL2iii⟩⟩ := lemma2_sys1 P δ hδ
  obtain ⟨C₂, hC₂, hL2ii'⟩ := hL2ii (1 / 4) (by norm_num)
  obtain ⟨Cv, hCv, hL3⟩ := lemma3_sys1 P (1 / (4 * P.ρ₂)) (by positivity [P.hρ₂])
  let cu : ℝ := ((Real.pi / P.l) ^ 2) ^ (-P.τ₁) / P.γ₁
  let cs : ℝ := ((Real.pi / P.l) ^ 2) ^ (-P.τ₂) / P.γ₂
  let cw : ℝ := ((Real.pi / P.l) ^ 2) ^ (-P.τ₃) / P.γ₃
  let Cθ : ℝ := (P.l / Real.pi) ^ 2 * (P.β / (P.δ * P.K))
  let C₀ : ℝ := P.ρ₁ * cu + P.ρ₂ * Cv + P.ρ₃ * cs + P.ρ₄ * cw + C₂ + C₃ +
    P.jmath * (C₁ / δ) + P.thermalWeight * Cθ
  let C : ℝ := 2 * C₀
  have hC : 0 < C := by
    dsimp only [C, C₀, cu, cs, cw, Cθ]
    positivity [hδ, P.hl, Real.pi_pos, P.hρ₁, P.hρ₂, P.hρ₃, P.hρ₄, P.hγ₁, P.hγ₂, P.hγ₃, P.hδ,
      P.hK, P.hβ, P.hjmath, P.thermalWeight_pos, hC₁, hC₂, hC₃, hCv]
  refine ⟨C, hC, fun lam hlam U F hFU ↦ ?_⟩
  obtain ⟨hd_u, hd_s, hd_w, _, hd_wdθ, _⟩ := sys1_dis1_pieces P lam U F hFU
  have hu : P.ρ₁ * ‖U.1.u‖ ^ 2 ≤ (P.ρ₁ * cu) * (‖F‖ * ‖(U : PhaseSpace1 P)‖) :=
    (mul_le_mul_of_nonneg_left hd_u P.hρ₁.le).trans_eq (by dsimp only [cu]; ring)
  have hv : P.ρ₂ * ‖U.1.v‖ ^ 2 ≤
      (P.ρ₂ * Cv) * (‖F‖ * ‖(U : PhaseSpace1 P)‖) + (1 / 4 : ℝ) * ‖(U : PhaseSpace1 P)‖ ^ 2 := by
    refine (mul_le_mul_of_nonneg_left (hL3 lam U F hFU) P.hρ₂.le).trans_eq ?_
    field_simp [P.hρ₂.ne']
  have hs : P.ρ₃ * ‖U.1.s‖ ^ 2 ≤ (P.ρ₃ * cs) * (‖F‖ * ‖(U : PhaseSpace1 P)‖) :=
    (mul_le_mul_of_nonneg_left hd_s P.hρ₃.le).trans_eq (by dsimp only [cs]; ring)
  have hw : P.ρ₄ * ‖U.1.w‖ ^ 2 ≤ (P.ρ₄ * cw) * (‖F‖ * ‖(U : PhaseSpace1 P)‖) :=
    (mul_le_mul_of_nonneg_left hd_w P.hρ₄.le).trans_eq (by dsimp only [cw]; ring)
  have h12 := hL2ii' lam hlam U F hFU
  have h34 := hL2iii lam hlam U F hFU
  have hj : P.jmath * ‖(U.1.y : L2Interval P.l) - (U.1.φ : L2Interval P.l)‖ ^ 2 ≤
      (P.jmath * (C₁ / δ)) * (‖F‖ * ‖(U : PhaseSpace1 P)‖) :=
    (mul_le_mul_of_nonneg_left (sys1_div_abs_lam_le hδ hlam hC₁.le (norm_nonneg F)
      (norm_nonneg U.1) (hL2i lam hlam U F hFU)) P.hjmath.le).trans_eq (by ring)
  have hθ : P.thermalWeight * ‖weakDeriv P.l P.hl U.1.θ‖ ^ 2 ≤
      (P.thermalWeight * Cθ) * (‖F‖ * ‖(U : PhaseSpace1 P)‖) :=
    (mul_le_mul_of_nonneg_left hd_wdθ P.thermalWeight_pos.le).trans_eq (by dsimp only [Cθ]; ring)
  have hsum_bd := add_le_add (add_le_add (add_le_add (add_le_add hu hv) (add_le_add hs hw))
    (add_le_add h12 h34)) (add_le_add hj hθ)
  rw [mul_assoc C₂, mul_assoc C₃] at hsum_bd
  have hnorm_sum : P.ρ₁ * ‖U.1.u‖ ^ 2 + P.ρ₂ * ‖U.1.v‖ ^ 2 +
      (P.ρ₃ * ‖U.1.s‖ ^ 2 + P.ρ₄ * ‖U.1.w‖ ^ 2) +
      (P.κ₁ * ‖weakDeriv P.l P.hl U.1.φ - (U.1.ψ : L2Interval P.l)‖ ^ 2 +
        P.b₁ * ‖weakDeriv P.l P.hl U.1.ψ‖ ^ 2 +
        (P.κ₂ * ‖weakDeriv P.l P.hl U.1.y - (U.1.z : L2Interval P.l)‖ ^ 2 +
          P.b₂ * ‖weakDeriv P.l P.hl U.1.z‖ ^ 2)) +
      (P.jmath * ‖(U.1.y : L2Interval P.l) - (U.1.φ : L2Interval P.l)‖ ^ 2 +
        P.thermalWeight * ‖weakDeriv P.l P.hl U.1.θ‖ ^ 2) = ‖(U : PhaseSpace1 P)‖ ^ 2 := by
    rw [PhaseSpace1.norm_sq_eq]; ring
  have hhalf : (1 / 2 : ℝ) * ‖(U : PhaseSpace1 P)‖ ^ 2 ≤ C₀ * (‖F‖ * ‖(U : PhaseSpace1 P)‖) := by
    rw [hnorm_sum] at hsum_bd
    have hrhs : (P.ρ₁ * cu) * (‖F‖ * ‖(U : PhaseSpace1 P)‖) +
          ((P.ρ₂ * Cv) * (‖F‖ * ‖(U : PhaseSpace1 P)‖) + (1 / 4 : ℝ) * ‖(U : PhaseSpace1 P)‖ ^ 2) +
          ((P.ρ₃ * cs) * (‖F‖ * ‖(U : PhaseSpace1 P)‖) +
            (P.ρ₄ * cw) * (‖F‖ * ‖(U : PhaseSpace1 P)‖)) +
          ((1 / 4 : ℝ) * ‖(U : PhaseSpace1 P)‖ ^ 2 + C₂ * (‖F‖ * ‖(U : PhaseSpace1 P)‖) +
            C₃ * (‖F‖ * ‖(U : PhaseSpace1 P)‖)) +
          ((P.jmath * (C₁ / δ)) * (‖F‖ * ‖(U : PhaseSpace1 P)‖) +
            (P.thermalWeight * Cθ) * (‖F‖ * ‖(U : PhaseSpace1 P)‖)) =
        C₀ * (‖F‖ * ‖(U : PhaseSpace1 P)‖) + (1 / 2 : ℝ) * ‖(U : PhaseSpace1 P)‖ ^ 2 := by
      dsimp only [C₀]; ring
    rw [hrhs] at hsum_bd; linarith only [hsum_bd]
  have hsq : ‖(U : PhaseSpace1 P)‖ ^ 2 ≤ C * ‖F‖ * ‖(U : PhaseSpace1 P)‖ := by
    rw [mul_assoc C]; dsimp only [C]; linarith only [hhalf]
  refine ⟨hsq, ?_⟩
  rcases eq_or_lt_of_le (norm_nonneg (U : PhaseSpace1 P)) with hU0 | hUpos
  · rw [← hU0]; exact mul_nonneg hC.le (norm_nonneg _)
  · exact le_of_mul_le_mul_right (by simpa only [sq] using hsq) hUpos

/-- Imaginary axis inclusion `i ℝ ⊆ ρ(\mathbb{B}_1)` (`Lemma \ref{EImaginary}`). -/
theorem eImaginary_sys1 (P : NanotubeSystem1Coeffs) (ω : ℝ) :
    ((ω : ℂ) * Complex.I) ∈ (opB1 P).resolventSet :=
  (imag_subset_resolventSet_of_zero_mem_of_apriori (opB1 P) (zero_mem_resolventSet_opB1 P)
    fun δ hδ ↦ let ⟨C, hC, h⟩ := apriori_sys1 P δ hδ
      ⟨C, hC, fun lam hlam U ↦ (h lam hlam U _ rfl).2⟩).1 ω

/-- Uniform bound for `(i ω I - \mathbb{B}_1)^{-1}` along the imaginary axis `ω ∈ ℝ`. -/
theorem resolvent_imag_bounded_sys1 (P : NanotubeSystem1Coeffs) :
    ∃ K : ℝ, 0 < K ∧ ∀ ω : ℝ, ‖(opB1 P).resolvent ((ω : ℂ) * Complex.I)‖ ≤ K :=
  (imag_subset_resolventSet_of_zero_mem_of_apriori (opB1 P) (zero_mem_resolventSet_opB1 P)
    fun δ hδ ↦ let ⟨C, hC, h⟩ := apriori_sys1 P δ hδ
      ⟨C, hC, fun lam hlam U ↦ (h lam hlam U _ rfl).2⟩).2

/-- Exponential stability (`Theorem \ref{TDExponential}`): the contraction `C_0`-semigroup
`S_1(t) = e^{t \mathbb{B}_1}` is uniformly exponentially stable for every
`(τ₁, τ₂, τ₃) ∈ [0, 1]^3`. -/
theorem tdExponential_sys1 (P : NanotubeSystem1Coeffs) :
    (semigroup1 P).toStronglyContinuousSemigroup.IsUniformlyExponentiallyStable := by
  have hgen := semigroup1_complexGenerator P
  refine eqvExponential (semigroup1 P) (semigroup1_isComplexLinear P) ?_ ?_
  · rw [hgen]; exact zero_mem_resolventSet_opB1 P
  · intro δ hδ
    obtain ⟨C, hC, h⟩ := apriori_sys1 P δ hδ
    refine ⟨C, hC, fun lam hlam U ↦ ?_⟩
    have heq : ∀ (B : PhaseSpace1 P →ₗ.[ℂ] PhaseSpace1 P) (_ : B = opB1 P) (U : B.domain),
        ‖(U : PhaseSpace1 P)‖ ≤ C * ‖((lam : ℂ) * Complex.I) • (U : PhaseSpace1 P) - B U‖ := by
      rintro B rfl U; exact (h lam hlam U _ rfl).2
    exact heq _ hgen U

end ExponentialDecay

end Papers.arxiv_2309_04906
