module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Burgarth, Paolo Facchi, Robin
   Hillier, Marilena Ligabò, "Taming the Rotating Wave Approximation", arXiv:2301.02269 (v1),
   https://arxiv.org/abs/2301.02269v1, DOI: https://doi.org/10.22331/q-2024-02-21-1262. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_02269.JaynesCummings
public import Papers.arxiv_2301_02269.RabiHamiltonian

/-!
# Interaction-Picture Propagators, `H₂` Powers, and Schwartz-Core Invariance of `U₂(t)`

Defines the interaction-picture unitary propagators `U1` and `U2` and the interaction-picture
Rabi Hamiltonian `H1Op`, proves strong differentiability of `U1` and `U2` (the Schrödinger equations
`i dUⱼ/dt = Hⱼ(t) Uⱼ`), establishes the closed-form even and odd powers of `H2Core`, computes the
explicit Fock matrix elements of `U2(t)` (with the repaired `n + 1` index in `b_n(t)`, plus a
formalized counterexample to the preprint's `n + 2` formula), and proves `U₂(t)(ℂ² ⊗ 𝓢(ℝ, ℂ)) ⊆
ℂ² ⊗ 𝓢(ℝ, ℂ)` via the `N`-representation theorem, under standard Lean axioms.

## Main declarations

- **Interaction-picture propagators & Schrödinger equations**:
  - `Papers.arxiv_2301_02269.U1`, `Papers.arxiv_2301_02269.U2`,
    `Papers.arxiv_2301_02269.H1Op`,
    `Papers.arxiv_2301_02269.U2_eq_evolH0_neg_comp_evolHRWA`,
    `Papers.arxiv_2301_02269.norm_evolHRWA_sub_evolH`,
    `Papers.arxiv_2301_02269.hasDerivAt_U1`,
    `Papers.arxiv_2301_02269.hasDerivAt_U2`,
    `Papers.arxiv_2301_02269.core_le_H1Op`
- **Powers of `H₂` & explicit `U₂(t)` matrix elements**:
  - `Papers.arxiv_2301_02269.H2Core_pow_two_mul_e1`,
    `Papers.arxiv_2301_02269.H2Core_pow_two_mul_e2`,
    `Papers.arxiv_2301_02269.H2Core_pow_two_mul_add_one_e1`,
    `Papers.arxiv_2301_02269.H2Core_pow_two_mul_add_one_e2`
  - `Papers.arxiv_2301_02269.u2CoeffA`, `Papers.arxiv_2301_02269.u2CoeffB`,
    `Papers.arxiv_2301_02269.u2CoeffC`, `Papers.arxiv_2301_02269.u2CoeffD`,
    `Papers.arxiv_2301_02269.U2_fockState_zero`,
    `Papers.arxiv_2301_02269.U2_fockState_one`,
    `Papers.arxiv_2301_02269.errata_u2CoeffB_paper_counterexample`
- **Schwartz-core invariance & time derivative of `U₂`**:
  - `Papers.arxiv_2301_02269.coreU2Flow`,
    `Papers.arxiv_2301_02269.coreToHilbert_coreU2Flow`,
    `Papers.arxiv_2301_02269.U2_coreToHilbert_mem_schwartzCore`,
    `Papers.arxiv_2301_02269.U2_mapsTo_schwartzCore`,
    `Papers.arxiv_2301_02269.hasDerivAt_coreToHilbert_coreU2Flow`

## Source correspondence

Formalizes `RWA_22_12_31_arXiv7.tex` (`arXiv:2301.02269v1`):
- Appendix, Section 1.1 (`lines 366–403`): `U₁(t)`, `U₂(t)`, `i dUⱼ/dt = Hⱼ(t) Uⱼ`, and `H₁(t)`.
- Appendix, Section 1.2 (`lines 407–482`): even/odd powers `H₂^{2j}`, `H₂^{2j+1}`, explicit
  `U₂(t)(e_j ⊗ φ_n)` coefficients `a_n(t), b_n(t), c_n(t), d_n(t)`, and Lemma `lemma:U2`.

## Formalization Notes

- Appendix, Section 1.2 (`line 455`): the source preprint writes `√(λ² (n + 2) + (Δ / 2)²)` in
  `b_n(t)` instead of `√(λ² (n + 1) + (Δ / 2)²)`. `u2CoeffB` formalizes the corrected `n + 1`
  formula, and `errata_u2CoeffB_paper_counterexample` provides a counterexample showing failure of
  unitarity and mismatch with `U₂(t)(e₁ ⊗ φ₀)` for the preprint's `n + 2` expression.
-/

public section

namespace Papers.arxiv_2301_02269

open Filter MeasureTheory SchwartzMap ContinuousLinearMap
open scoped InnerProductSpace TensorProduct Topology NNReal

/-! ### 1. Interaction-Picture Propagators `U₁(t)`, `U₂(t)` and Schrödinger Equations -/

/-- Interaction-picture quantum Rabi propagator `U₁(t) = e^{i t H₀} e^{-i t H}` on `SpinBosonH`.
-/
noncomputable def U1 (lam ω Ω t : ℝ) : SpinBosonH →L[ℂ] SpinBosonH :=
  (evolH0 ω (-t)).comp (evolH lam ω Ω t)

/-- Interaction-picture Jaynes–Cummings propagator `U₂(t) = e^{-i t H₂(λ, Δ)}` on `SpinBosonH`. -/
noncomputable def U2 (lam Δ t : ℝ) : SpinBosonH →L[ℂ] SpinBosonH :=
  evolH2 lam Δ t

theorem U1_def (lam ω Ω t : ℝ) : U1 lam ω Ω t = (evolH0 ω (-t)).comp (evolH lam ω Ω t) := by rfl

theorem U2_def (lam Δ t : ℝ) : U2 lam Δ t = evolH2 lam Δ t := by rfl

@[simp] theorem U1_zero (lam ω Ω : ℝ) :
    U1 lam ω Ω 0 = ContinuousLinearMap.id ℂ SpinBosonH := by
  rw [U1_def, neg_zero, evolH0_zero, evolH_zero, ContinuousLinearMap.id_comp]

@[simp] theorem U2_zero (lam Δ : ℝ) :
    U2 lam Δ 0 = ContinuousLinearMap.id ℂ SpinBosonH := by
  rw [U2_def, evolH2_zero]

@[simp] theorem U1_adjoint (lam ω Ω t : ℝ) :
    ContinuousLinearMap.adjoint (U1 lam ω Ω t) = (evolH lam ω Ω (-t)).comp (evolH0 ω t) := by
  rw [U1_def, ContinuousLinearMap.adjoint_comp, evolH_adjoint, evolH0_adjoint, neg_neg]

@[simp] theorem U2_adjoint (lam Δ t : ℝ) :
    ContinuousLinearMap.adjoint (U2 lam Δ t) = U2 lam Δ (-t) := by
  rw [U2_def, U2_def, evolH2_adjoint]

@[simp] theorem norm_U1 (lam ω Ω t : ℝ) (Ψ : SpinBosonH) : ‖U1 lam ω Ω t Ψ‖ = ‖Ψ‖ := by
  rw [U1_def, ContinuousLinearMap.comp_apply, norm_evolH0, norm_evolH]

@[simp] theorem norm_U2 (lam Δ t : ℝ) (Ψ : SpinBosonH) : ‖U2 lam Δ t Ψ‖ = ‖Ψ‖ := by
  rw [U2_def, norm_evolH2]

@[simp] theorem inner_U1 (lam ω Ω t : ℝ) (Ψ Ξ : SpinBosonH) :
    ⟪U1 lam ω Ω t Ψ, U1 lam ω Ω t Ξ⟫_ℂ = ⟪Ψ, Ξ⟫_ℂ := by
  rw [U1_def, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, inner_evolH0,
    inner_evolH]

@[simp] theorem inner_U2 (lam Δ t : ℝ) (Ψ Ξ : SpinBosonH) :
    ⟪U2 lam Δ t Ψ, U2 lam Δ t Ξ⟫_ℂ = ⟪Ψ, Ξ⟫_ℂ := by
  rw [U2_def, inner_evolH2]

theorem U2_eq_evolH0_neg_comp_evolHRWA (lam ω Ω t : ℝ) :
    U2 lam (Ω - ω) t = (evolH0 ω (-t)).comp (evolHRWA lam ω Ω t) := by
  ext Ψ
  rw [U2_def, ContinuousLinearMap.comp_apply, evolH0_neg_comp_evolHRWA]

theorem norm_evolHRWA_sub_evolH (lam ω Ω t : ℝ) (Ψ : SpinBosonH) :
    ‖evolHRWA lam ω Ω t Ψ - evolH lam ω Ω t Ψ‖ = ‖U2 lam (Ω - ω) t Ψ - U1 lam ω Ω t Ψ‖ := by
  have hcancel : evolH0 ω t (evolH0 ω (-t) (evolH lam ω Ω t Ψ)) = evolH lam ω Ω t Ψ := by
    have h := DFunLike.congr_fun (evolH0_add ω t (-t)).symm (evolH lam ω Ω t Ψ)
    simpa only [ContinuousLinearMap.comp_apply, add_neg_cancel, evolH0_zero,
      ContinuousLinearMap.id_apply] using h
  have h1 : evolHRWA lam ω Ω t Ψ - evolH lam ω Ω t Ψ =
      evolH0 ω t (U2 lam (Ω - ω) t Ψ - U1 lam ω Ω t Ψ) := by
    rw [map_sub, U2_def, ← evolHRWA_eq_evolH0_comp_evolH2, U1_def, ContinuousLinearMap.comp_apply,
      hcancel]
  rw [h1, norm_evolH0]

theorem norm_evolH_sub_evolHRWA (lam ω Ω t : ℝ) (Ψ : SpinBosonH) :
    ‖evolH lam ω Ω t Ψ - evolHRWA lam ω Ω t Ψ‖ = ‖U2 lam (Ω - ω) t Ψ - U1 lam ω Ω t Ψ‖ := by
  rw [norm_sub_rev, norm_evolHRWA_sub_evolH]

private noncomputable def evolH0Iso (ω t : ℝ) : SpinBosonH ≃ₗᵢ[ℂ] SpinBosonH where
  toFun := evolH0 ω t
  invFun := evolH0 ω (-t)
  left_inv x := by
    rw [← ContinuousLinearMap.comp_apply, ← evolH0_add, neg_add_cancel, evolH0_zero,
      ContinuousLinearMap.id_apply]
  right_inv x := by
    rw [← ContinuousLinearMap.comp_apply, ← evolH0_add, add_neg_cancel, evolH0_zero,
      ContinuousLinearMap.id_apply]
  map_add' x y := (evolH0 ω t).map_add x y
  map_smul' c x := (evolH0 ω t).map_smul c x
  norm_map' := norm_evolH0 ω t

/-- Time-dependent interaction-picture Rabi Hamiltonian `H₁(t) = e^{i t H₀} (H - H₀) e^{-i t H₀}`
on `SpinBosonH`. -/
noncomputable def H1Op (lam ω Ω t : ℝ) : SpinBosonH →ₗ.[ℂ] SpinBosonH :=
  LinearPMap.unitaryConj (evolH0Iso ω (-t)) (HOp lam ω Ω - H0Op ω)

private theorem H1Op_def (lam ω Ω t : ℝ) :
    H1Op lam ω Ω t = LinearPMap.unitaryConj (evolH0Iso ω (-t)) (HOp lam ω Ω - H0Op ω) := by rfl

theorem HOp_domain_le_H0Op_domain (lam ω Ω : ℝ) : (HOp lam ω Ω).domain ≤ (H0Op ω).domain := by
  by_cases hω : ω = 0
  · subst hω
    intro x _
    rw [H0Op_def, mem_diagSpinBosonOp_domain_iff]
    simpa only [h0Eig_apply, zero_mul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      zero_mul] using summable_zero
  · rw [HOp_domain_of_ne_zero hω, H0Op_domain_of_ne_zero hω]

theorem H1Op_domain_eq (lam ω Ω t : ℝ) :
    (H1Op lam ω Ω t).domain = ((HOp lam ω Ω).domain).map (evolH0 ω (-t)).toLinearMap := by
  ext x
  rw [H1Op_def, LinearPMap.mem_unitaryConj_domain_iff, LinearPMap.sub_domain,
    inf_eq_left.mpr (HOp_domain_le_H0Op_domain lam ω Ω), Submodule.mem_map]
  constructor
  · intro hx
    refine ⟨(evolH0Iso ω (-t)).symm x, hx, ?_⟩
    exact (evolH0Iso ω (-t)).apply_symm_apply x
  · rintro ⟨y, hy, rfl⟩
    change (evolH0Iso ω (-t)).symm (evolH0Iso ω (-t) y) ∈ _
    rwa [(evolH0Iso ω (-t)).symm_apply_apply]

theorem core_le_H1Op (lam ω Ω t : ℝ) : liftCorePMap (H1Core lam ω Ω t) ≤ H1Op lam ω Ω t := by
  have hsym_eval : ∀ x : SpinBosonH, (evolH0Iso ω (-t)).symm x = evolH0 ω t x := fun x ↦ by
    change evolH0 ω (-(-t)) x = _; rw [neg_neg]
  have hmem : ∀ Φ : SpinBosonCore, coreToHilbert Φ ∈ (H1Op lam ω Ω t).domain := fun Φ ↦ by
    rw [H1Op_def, LinearPMap.mem_unitaryConj_domain_iff, LinearPMap.sub_domain,
      inf_eq_left.mpr (HOp_domain_le_H0Op_domain lam ω Ω), hsym_eval, evolH0_coreToHilbert]
    exact (core_le_HOp lam ω Ω).1 (coreToHilbert_mem_schwartzCore _)
  have hdom : (liftCorePMap (H1Core lam ω Ω t)).domain ≤ (H1Op lam ω Ω t).domain := by
    rintro _ ⟨Φ, rfl⟩; exact hmem Φ
  refine ⟨hdom, fun x y hxy ↦ ?_⟩
  obtain ⟨Φ, hΦ⟩ := (mem_schwartzCore_iff (x : SpinBosonH)).mp x.2
  have hx : x = ⟨coreToHilbert Φ, coreToHilbert_mem_schwartzCore Φ⟩ := Subtype.ext hΦ.symm
  have hy : y = ⟨coreToHilbert Φ, hmem Φ⟩ := Subtype.ext (hxy.symm.trans hΦ.symm)
  rw [hx, hy, liftCorePMap_coreToHilbert]
  change _ = (LinearPMap.unitaryConj (evolH0Iso ω (-t)) (HOp lam ω Ω - H0Op ω)) ⟨coreToHilbert Φ, _⟩
  rw [LinearPMap.unitaryConj_apply]
  have hs : (evolH0Iso ω (-t)).symm (coreToHilbert Φ) = coreToHilbert (coreH0Flow ω t Φ) := by
    rw [hsym_eval, evolH0_coreToHilbert]
  have hsH : coreToHilbert (coreH0Flow ω t Φ) ∈ (HOp lam ω Ω).domain :=
    (core_le_HOp lam ω Ω).1 (coreToHilbert_mem_schwartzCore _)
  have hsH0 : coreToHilbert (coreH0Flow ω t Φ) ∈ (H0Op ω).domain :=
    (core_le_H0Op ω).1 (coreToHilbert_mem_schwartzCore _)
  have hsSub : (evolH0Iso ω (-t)).symm (coreToHilbert Φ) ∈ (HOp lam ω Ω - H0Op ω).domain := by
    rw [hs, LinearPMap.sub_domain]; exact ⟨hsH, hsH0⟩
  have hsub : (HOp lam ω Ω - H0Op ω) ⟨(evolH0Iso ω (-t)).symm (coreToHilbert Φ), hsSub⟩ =
      coreToHilbert ((HCore lam ω Ω - H0Core ω) (coreH0Flow ω t Φ)) := by
    have hcongr : (⟨(evolH0Iso ω (-t)).symm (coreToHilbert Φ), hsSub⟩ :
          (HOp lam ω Ω - H0Op ω).domain) =
        ⟨coreToHilbert (coreH0Flow ω t Φ),
          (LinearPMap.sub_domain (HOp lam ω Ω) (H0Op ω)).symm ▸ ⟨hsH, hsH0⟩⟩ :=
      Subtype.ext hs
    rw [hcongr, LinearPMap.sub_apply]
    have hH : HOp lam ω Ω ⟨coreToHilbert (coreH0Flow ω t Φ), hsH⟩ =
        coreToHilbert (HCore lam ω Ω (coreH0Flow ω t Φ)) := by
      have h1 := (core_le_HOp lam ω Ω).2
        (x := ⟨coreToHilbert (coreH0Flow ω t Φ), coreToHilbert_mem_schwartzCore _⟩)
        (y := ⟨coreToHilbert (coreH0Flow ω t Φ), hsH⟩) rfl
      rw [← h1, liftCorePMap_coreToHilbert]
    have hH0 : H0Op ω ⟨coreToHilbert (coreH0Flow ω t Φ), hsH0⟩ =
        coreToHilbert (H0Core ω (coreH0Flow ω t Φ)) := by
      have h1 := (core_le_H0Op ω).2
        (x := ⟨coreToHilbert (coreH0Flow ω t Φ), coreToHilbert_mem_schwartzCore _⟩)
        (y := ⟨coreToHilbert (coreH0Flow ω t Φ), hsH0⟩) rfl
      rw [← h1, liftCorePMap_coreToHilbert]
    change HOp lam ω Ω ⟨coreToHilbert (coreH0Flow ω t Φ), hsH⟩ -
        H0Op ω ⟨coreToHilbert (coreH0Flow ω t Φ), hsH0⟩ = _
    rw [hH, hH0, ← map_sub]; rfl
  change _ = evolH0 ω (-t) ((HOp lam ω Ω - H0Op ω) ⟨_, _⟩)
  rw [hsub, evolH0_coreToHilbert, coreH0Flow_conj_H_sub_H0]

theorem U1_mem_H1Op_domain (lam ω Ω t : ℝ) {Ψ : SpinBosonH} (hΨ : Ψ ∈ (HOp lam ω Ω).domain) :
    U1 lam ω Ω t Ψ ∈ (H1Op lam ω Ω t).domain := by
  rw [H1Op_domain_eq, Submodule.mem_map]
  exact ⟨evolH lam ω Ω t Ψ, evolH_mem_domain lam ω Ω t hΨ, rfl⟩

/-- Strong interaction-picture Schrödinger equation for `U₁(t)`:
`d/dt (U₁(t) Ψ) = -i H₁(t) U₁(t) Ψ` on `D(H)`. -/
theorem hasDerivAt_U1 (lam ω Ω : ℝ) {Ψ : SpinBosonH} (hΨ : Ψ ∈ (HOp lam ω Ω).domain) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ U1 lam ω Ω s Ψ)
      (-(Complex.I) • H1Op lam ω Ω t
        ⟨U1 lam ω Ω t Ψ, U1_mem_H1Op_domain lam ω Ω t hΨ⟩) t := by
  let U := unitaryGroupH0 ω
  have hU := isUnitary_unitaryGroupH0 ω
  have hgen : U.complexGenerator hU = Complex.I • H0Op ω := by
    simpa only [U, unitaryGroupH0_def] using
      LinearPMap.complexGenerator_pvmUnitaryGroup_realSpectralPVM (isSelfAdjoint_H0Op ω)
  have hf1 : evolH lam ω Ω t Ψ ∈ (HOp lam ω Ω).domain := evolH_mem_domain lam ω Ω t hΨ
  have hf0 : evolH lam ω Ω t Ψ ∈ (H0Op ω).domain := HOp_domain_le_H0Op_domain lam ω Ω hf1
  have hfU : evolH lam ω Ω t Ψ ∈ U.domain := by
    rw [← U.mem_complexDomain_iff hU, ← U.complexGenerator_domain hU, hgen,
      LinearPMap.smul_domain]
    exact hf0
  have hd := toUnitaryCLM_hasDerivAt_apply_fun U hU (hasDerivAt_evolH lam ω Ω hΨ t) hfU
  have hgen_eval : U.generator ⟨evolH lam ω Ω t Ψ, U.generator_domain ▸ hfU⟩ =
      Complex.I • H0Op ω ⟨evolH lam ω Ω t Ψ, hf0⟩ := by
    have hcx : evolH lam ω Ω t Ψ ∈ (U.complexGenerator hU).domain := by
      rw [U.complexGenerator_domain hU, U.mem_complexDomain_iff hU]; exact hfU
    rw [← U.complexGenerator_apply hU ⟨evolH lam ω Ω t Ψ, hcx⟩]
    have hEq : U.complexGenerator hU ⟨evolH lam ω Ω t Ψ, hcx⟩ =
        (Complex.I • H0Op ω) ⟨evolH lam ω Ω t Ψ, by rw [LinearPMap.smul_domain]; exact hf0⟩ :=
      (le_of_eq hgen).2 rfl
    rw [hEq, LinearPMap.smul_apply]
  have hderiv_eq : toUnitaryCLM U hU t
        (U.generator ⟨evolH lam ω Ω t Ψ, U.generator_domain ▸ hfU⟩ +
          -(Complex.I) • HOp lam ω Ω ⟨evolH lam ω Ω t Ψ, hf1⟩) =
      -(Complex.I) • H1Op lam ω Ω t
        ⟨U1 lam ω Ω t Ψ, U1_mem_H1Op_domain lam ω Ω t hΨ⟩ := by
    have hin : U.generator ⟨evolH lam ω Ω t Ψ, U.generator_domain ▸ hfU⟩ +
          -(Complex.I) • HOp lam ω Ω ⟨evolH lam ω Ω t Ψ, hf1⟩ =
        -(Complex.I) •
          (HOp lam ω Ω ⟨evolH lam ω Ω t Ψ, hf1⟩ - H0Op ω ⟨evolH lam ω Ω t Ψ, hf0⟩) := by
      rw [hgen_eval]; module
    have hsub : H1Op lam ω Ω t ⟨U1 lam ω Ω t Ψ, U1_mem_H1Op_domain lam ω Ω t hΨ⟩ =
        toUnitaryCLM U hU t
          (HOp lam ω Ω ⟨evolH lam ω Ω t Ψ, hf1⟩ - H0Op ω ⟨evolH lam ω Ω t Ψ, hf0⟩) := by
      change (LinearPMap.unitaryConj (evolH0Iso ω (-t)) (HOp lam ω Ω - H0Op ω))
        ⟨U1 lam ω Ω t Ψ, _⟩ = _
      rw [LinearPMap.unitaryConj_apply]
      have hsym : (evolH0Iso ω (-t)).symm (U1 lam ω Ω t Ψ) = evolH lam ω Ω t Ψ := by
        have h := DFunLike.congr_fun (evolH0_add ω t (-t)).symm (evolH lam ω Ω t Ψ)
        have h0 : (evolH0Iso ω (-t)).symm (U1 lam ω Ω t Ψ) =
            evolH0 ω t (evolH0 ω (-t) (evolH lam ω Ω t Ψ)) := by
          rw [U1_def, ContinuousLinearMap.comp_apply]
          change evolH0 ω (-(-t)) _ = _; rw [neg_neg]
        rw [h0]
        simpa only [ContinuousLinearMap.comp_apply, add_neg_cancel, evolH0_zero,
          ContinuousLinearMap.id_apply] using h
      have hsub_dom : (evolH0Iso ω (-t)).symm (U1 lam ω Ω t Ψ) ∈ (HOp lam ω Ω - H0Op ω).domain := by
        rw [LinearPMap.sub_domain, hsym]; exact ⟨hf1, hf0⟩
      have hpt : (⟨(evolH0Iso ω (-t)).symm (U1 lam ω Ω t Ψ), hsub_dom⟩ :
            (HOp lam ω Ω - H0Op ω).domain) =
          ⟨evolH lam ω Ω t Ψ,
            (LinearPMap.sub_domain (HOp lam ω Ω) (H0Op ω)).symm ▸ ⟨hf1, hf0⟩⟩ := Subtype.ext hsym
      rw [hpt, LinearPMap.sub_apply]
      change evolH0 ω (-t) _ = _
      rw [evolH0_def, neg_neg]
    rw [hin, hsub, map_smul]
  rw [hderiv_eq] at hd
  refine hd.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ ?_)
  dsimp only
  rw [U1_def, ContinuousLinearMap.comp_apply, evolH0_def, neg_neg]

theorem U2_mem_H2Op_domain (lam Δ t : ℝ) {Ψ : SpinBosonH} (hΨ : Ψ ∈ (H2Op lam Δ).domain) :
    U2 lam Δ t Ψ ∈ (H2Op lam Δ).domain := by
  rw [U2_def]; exact evolH2_mem_domain lam Δ t hΨ

/-- Strong interaction-picture Schrödinger equation for `U₂(t)`:
`d/dt (U₂(t) Ψ) = -i H₂ U₂(t) Ψ` on `D(H₂)`. -/
theorem hasDerivAt_U2 (lam Δ : ℝ) {Ψ : SpinBosonH} (hΨ : Ψ ∈ (H2Op lam Δ).domain) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ U2 lam Δ s Ψ)
      (-(Complex.I) • H2Op lam Δ ⟨U2 lam Δ t Ψ, U2_mem_H2Op_domain lam Δ t hΨ⟩) t := by
  have hd := hasDerivAt_evolH2 lam Δ t ⟨Ψ, hΨ⟩
  rw [← apply_evolH2 lam Δ t ⟨Ψ, hΨ⟩] at hd
  have hpt : (⟨evolH2 lam Δ t Ψ, evolH2_mem_domain lam Δ t hΨ⟩ : (H2Op lam Δ).domain) =
      ⟨U2 lam Δ t Ψ, U2_mem_H2Op_domain lam Δ t hΨ⟩ :=
    Subtype.ext (by change evolH2 lam Δ t Ψ = U2 lam Δ t Ψ; rw [U2_def])
  rw [hpt] at hd
  exact hd.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ by dsimp only; rw [U2_def])

/-! ### 2. Closed-Form Even and Odd Powers of `H₂` on `ℂ² ⊗ 𝓢(ℝ, ℂ)` -/

theorem H2Core_sq_e1 (lam Δ : ℝ) (ψ : 𝓢(ℝ, ℂ)) :
    ((H2Core lam Δ) ^ 2) (e₁ ⊗ₜ[ℂ] ψ) =
      (((Δ / 2 : ℝ) : ℂ) ^ 2) • (e₁ ⊗ₜ[ℂ] ψ) +
        ((lam : ℂ) ^ 2) • (e₁ ⊗ₜ[ℂ] annihilCLM (createCLM ψ)) := by
  rw [sq, mul_apply_eq_comp, H2Core_tmul, sigmaZ_e₁, sigmaPlus_e₁, sigmaMinus_e₁,
    TensorProduct.zero_tmul, zero_add, map_add, map_smul, map_smul, H2Core_tmul, H2Core_tmul,
    sigmaZ_e₁, sigmaPlus_e₁, sigmaMinus_e₁, sigmaZ_e₂, sigmaPlus_e₂, sigmaMinus_e₂]
  simp only [TensorProduct.zero_tmul, zero_add, add_zero, TensorProduct.neg_tmul]
  module

theorem H2Core_sq_e2 (lam Δ : ℝ) (ψ : 𝓢(ℝ, ℂ)) :
    ((H2Core lam Δ) ^ 2) (e₂ ⊗ₜ[ℂ] ψ) =
      (((Δ / 2 : ℝ) : ℂ) ^ 2) • (e₂ ⊗ₜ[ℂ] ψ) +
        ((lam : ℂ) ^ 2) • (e₂ ⊗ₜ[ℂ] createCLM (annihilCLM ψ)) := by
  rw [sq, mul_apply_eq_comp, H2Core_tmul, sigmaZ_e₂, sigmaPlus_e₂, sigmaMinus_e₂,
    TensorProduct.zero_tmul, add_zero, TensorProduct.neg_tmul, map_add, map_smul, map_smul,
    map_neg, H2Core_tmul, H2Core_tmul, sigmaZ_e₂, sigmaPlus_e₂, sigmaMinus_e₂, sigmaZ_e₁,
    sigmaPlus_e₁, sigmaMinus_e₁]
  simp only [TensorProduct.zero_tmul, add_zero, zero_add, TensorProduct.neg_tmul]
  module

private theorem H2Core_pow_even_aux (lam Δ : ℝ) (v : EuclideanSpace ℂ (Fin 2))
    (T : 𝓢(ℝ, ℂ) →L[ℂ] 𝓢(ℝ, ℂ))
    (hsq : ∀ φ : 𝓢(ℝ, ℂ), ((H2Core lam Δ) ^ 2) (v ⊗ₜ[ℂ] φ) =
      (((Δ / 2 : ℝ) : ℂ) ^ 2) • (v ⊗ₜ[ℂ] φ) + ((lam : ℂ) ^ 2) • (v ⊗ₜ[ℂ] T φ))
    (j : ℕ) (ψ : 𝓢(ℝ, ℂ)) :
    ((H2Core lam Δ) ^ (2 * j)) (v ⊗ₜ[ℂ] ψ) =
      ∑ l ∈ Finset.range (j + 1),
        ((Nat.choose j l : ℂ) * (lam : ℂ) ^ (2 * l) * ((Δ / 2 : ℝ) : ℂ) ^ (2 * (j - l))) •
          (v ⊗ₜ[ℂ] ((T ^ l) ψ)) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [show 2 * (j + 1) = 2 + 2 * j by ring, pow_add, mul_apply_eq_comp, ih, map_sum]
    simp_rw [map_smul, hsq, smul_add, smul_smul, Finset.sum_add_distrib]
    set a : ℂ := ((Δ / 2 : ℝ) : ℂ)
    set b : ℂ := (lam : ℂ)
    have hS1 : (∑ x ∈ Finset.range (j + 1),
          ((Nat.choose j x : ℂ) * b ^ (2 * x) * a ^ (2 * (j - x)) * a ^ 2) • (v ⊗ₜ[ℂ] (T ^ x) ψ)) =
        ((a ^ 2 * a ^ (2 * j)) • (v ⊗ₜ[ℂ] ψ)) + ∑ l ∈ Finset.range j,
          ((Nat.choose j (l + 1) : ℂ) * b ^ (2 * (l + 1)) * a ^ (2 * (j - l))) •
            (v ⊗ₜ[ℂ] (T ^ (l + 1)) ψ) := by
      rw [Finset.sum_range_succ']
      simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, one_mul, Nat.sub_zero,
        one_apply_eq_self]
      rw [add_comm]
      congr 1
      · congr 1; ring
      · refine Finset.sum_congr rfl fun l hl ↦ ?_
        have hlj : l + 1 ≤ j := Finset.mem_range.mp hl
        have hexp : a ^ (2 * (j - (l + 1))) * a ^ 2 = a ^ (2 * (j - l)) := by
          rw [← pow_add]; congr 1; omega
        rw [mul_assoc _ _ (a ^ 2), hexp]
    have hS2 : (∑ x ∈ Finset.range (j + 1),
          ((Nat.choose j x : ℂ) * b ^ (2 * x) * a ^ (2 * (j - x)) * b ^ 2) •
            (v ⊗ₜ[ℂ] T ((T ^ x) ψ))) =
        (∑ l ∈ Finset.range j,
          ((Nat.choose j l : ℂ) * b ^ (2 * (l + 1)) * a ^ (2 * (j - l))) •
            (v ⊗ₜ[ℂ] (T ^ (l + 1)) ψ)) +
          ((b ^ (2 * (j + 1))) • (v ⊗ₜ[ℂ] (T ^ (j + 1)) ψ)) := by
      rw [Finset.sum_range_succ]
      simp only [Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self, ← mul_apply_eq_comp,
        ← pow_succ']
      congr 1
      · refine Finset.sum_congr rfl fun l _ ↦ ?_
        congr 1; ring
      · congr 1; ring
    have hR : (∑ l ∈ Finset.range (j + 1 + 1),
          ((Nat.choose (j + 1) l : ℂ) * b ^ (2 * l) * a ^ (2 * (j + 1 - l))) •
            (v ⊗ₜ[ℂ] (T ^ l) ψ)) =
        ((a ^ 2 * a ^ (2 * j)) • (v ⊗ₜ[ℂ] ψ)) +
          (∑ l ∈ Finset.range j,
            (((Nat.choose j (l + 1) : ℂ) + (Nat.choose j l : ℂ)) * b ^ (2 * (l + 1)) *
              a ^ (2 * (j - l))) • (v ⊗ₜ[ℂ] (T ^ (l + 1)) ψ)) +
          ((b ^ (2 * (j + 1))) • (v ⊗ₜ[ℂ] (T ^ (j + 1)) ψ)) := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ']
      simp only [Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self, pow_zero,
        Nat.choose_zero_right, Nat.sub_zero, one_apply_eq_self]
      have h0 : a ^ (2 * (j + 1)) = a ^ 2 * a ^ (2 * j) := by rw [← pow_add]; congr 1; ring
      have h1 : b ^ (2 * 0) * a ^ (2 * (j + 1)) = a ^ 2 * a ^ (2 * j) := by
        rw [mul_zero, pow_zero, one_mul, h0]
      have h2 : b ^ (2 * (j + 1)) * (1 : ℂ) = b ^ (2 * (j + 1)) := mul_one _
      have h3 : (b ^ (2 * (j + 1)) * a ^ (2 * 0)) = b ^ (2 * (j + 1)) := by
        rw [mul_zero, pow_zero, mul_one]
      rw [h1, h3]
      have hsum : ∑ k ∈ Finset.range j,
            ((Nat.choose (j + 1) (k + 1) : ℂ) * b ^ (2 * (k + 1)) *
              a ^ (2 * (j + 1 - (k + 1)))) • (v ⊗ₜ[ℂ] (T ^ (k + 1)) ψ) =
          ∑ l ∈ Finset.range j,
            (((Nat.choose j (l + 1) : ℂ) + (Nat.choose j l : ℂ)) * b ^ (2 * (l + 1)) *
              a ^ (2 * (j - l))) • (v ⊗ₜ[ℂ] (T ^ (l + 1)) ψ) := by
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [Nat.choose_succ_succ, Nat.cast_add, add_comm (Nat.choose j l : ℂ),
          show j + 1 - (l + 1) = j - l by omega]
      rw [hsum]; abel
    rw [hS1, hS2, hR]
    have hsplit : (∑ l ∈ Finset.range j,
          (((Nat.choose j (l + 1) : ℂ) + (Nat.choose j l : ℂ)) * b ^ (2 * (l + 1)) *
            a ^ (2 * (j - l))) • (v ⊗ₜ[ℂ] (T ^ (l + 1)) ψ)) =
        (∑ l ∈ Finset.range j,
          ((Nat.choose j (l + 1) : ℂ) * b ^ (2 * (l + 1)) * a ^ (2 * (j - l))) •
            (v ⊗ₜ[ℂ] (T ^ (l + 1)) ψ)) +
        (∑ l ∈ Finset.range j,
          ((Nat.choose j l : ℂ) * b ^ (2 * (l + 1)) * a ^ (2 * (j - l))) •
            (v ⊗ₜ[ℂ] (T ^ (l + 1)) ψ)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [← add_smul]; congr 1; ring
    rw [hsplit]; abel

theorem H2Core_pow_two_mul_e1 (lam Δ : ℝ) (j : ℕ) (ψ : 𝓢(ℝ, ℂ)) :
    ((H2Core lam Δ) ^ (2 * j)) (e₁ ⊗ₜ[ℂ] ψ) =
      ∑ l ∈ Finset.range (j + 1),
        ((Nat.choose j l : ℂ) * (lam : ℂ) ^ (2 * l) * ((Δ / 2 : ℝ) : ℂ) ^ (2 * (j - l))) •
          (e₁ ⊗ₜ[ℂ] (((annihilCLM.comp createCLM) ^ l) ψ)) :=
  H2Core_pow_even_aux lam Δ e₁ (annihilCLM.comp createCLM) (H2Core_sq_e1 lam Δ) j ψ

theorem H2Core_pow_two_mul_e2 (lam Δ : ℝ) (j : ℕ) (ψ : 𝓢(ℝ, ℂ)) :
    ((H2Core lam Δ) ^ (2 * j)) (e₂ ⊗ₜ[ℂ] ψ) =
      ∑ l ∈ Finset.range (j + 1),
        ((Nat.choose j l : ℂ) * (lam : ℂ) ^ (2 * l) * ((Δ / 2 : ℝ) : ℂ) ^ (2 * (j - l))) •
          (e₂ ⊗ₜ[ℂ] (((createCLM.comp annihilCLM) ^ l) ψ)) :=
  H2Core_pow_even_aux lam Δ e₂ (createCLM.comp annihilCLM) (H2Core_sq_e2 lam Δ) j ψ

theorem H2Core_pow_two_mul_add_one_e1 (lam Δ : ℝ) (j : ℕ) (ψ : 𝓢(ℝ, ℂ)) :
    ((H2Core lam Δ) ^ (2 * j + 1)) (e₁ ⊗ₜ[ℂ] ψ) =
      ∑ l ∈ Finset.range (j + 1),
        (Nat.choose j l : ℂ) •
          (((lam : ℂ) ^ (2 * l) * ((Δ / 2 : ℝ) : ℂ) ^ (2 * (j - l) + 1)) •
              (e₁ ⊗ₜ[ℂ] (((annihilCLM.comp createCLM) ^ l) ψ)) +
            ((lam : ℂ) ^ (2 * l + 1) * ((Δ / 2 : ℝ) : ℂ) ^ (2 * (j - l))) •
              (e₂ ⊗ₜ[ℂ] createCLM (((annihilCLM.comp createCLM) ^ l) ψ))) := by
  rw [pow_succ', mul_apply_eq_comp, H2Core_pow_two_mul_e1, map_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [map_smul, H2Core_tmul, sigmaZ_e₁, sigmaPlus_e₁, sigmaMinus_e₁, TensorProduct.zero_tmul,
    zero_add, smul_add, smul_smul, smul_smul, smul_add, smul_smul, smul_smul]
  congr 1 <;> congr 1 <;> ring

theorem H2Core_pow_two_mul_add_one_e2 (lam Δ : ℝ) (j : ℕ) (ψ : 𝓢(ℝ, ℂ)) :
    ((H2Core lam Δ) ^ (2 * j + 1)) (e₂ ⊗ₜ[ℂ] ψ) =
      ∑ l ∈ Finset.range (j + 1),
        (Nat.choose j l : ℂ) •
          (-((lam : ℂ) ^ (2 * l) * ((Δ / 2 : ℝ) : ℂ) ^ (2 * (j - l) + 1)) •
              (e₂ ⊗ₜ[ℂ] (((createCLM.comp annihilCLM) ^ l) ψ)) +
            ((lam : ℂ) ^ (2 * l + 1) * ((Δ / 2 : ℝ) : ℂ) ^ (2 * (j - l))) •
              (e₁ ⊗ₜ[ℂ] annihilCLM (((createCLM.comp annihilCLM) ^ l) ψ))) := by
  rw [pow_succ', mul_apply_eq_comp, H2Core_pow_two_mul_e2, map_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [map_smul, H2Core_tmul, sigmaZ_e₂, sigmaPlus_e₂, sigmaMinus_e₂, TensorProduct.zero_tmul,
    add_zero, TensorProduct.neg_tmul, smul_neg, smul_add, smul_smul, smul_neg, smul_smul,
    smul_add, smul_smul, smul_smul, ← neg_smul]
  congr 1
  · congr 1; ring
  · congr 1; ring

/-! ### 3. Explicit `U₂(t)` Fock Matrix Elements, Erratum Counterexample, and Lemma `lemma:U2` -/

/-- Matrix element `a_n(t)` of `U₂(t) (e₁ ⊗ φ_n)` on `e₁ ⊗ φ_n`. -/
noncomputable def u2CoeffA (lam Δ t : ℝ) (n : ℕ) : ℂ :=
  (Real.cos (t * jcEigRad lam Δ n) : ℂ) -
    Complex.I * ((Δ / 2 : ℝ) : ℂ) *
      ((Real.sin (t * jcEigRad lam Δ n) / jcEigRad lam Δ n : ℝ) : ℂ)

/-- Repaired matrix element `b_n(t)` of `U₂(t) (e₁ ⊗ φ_n)` on `e₂ ⊗ φ_{n+1}` (using `n + 1` in
`jcEigRad lam Δ n`, correcting `n + 2` in `arXiv:2301.02269v1`, line 455). -/
noncomputable def u2CoeffB (lam Δ t : ℝ) (n : ℕ) : ℂ :=
  -(Complex.I * (lam : ℂ) * (Real.sqrt ((n : ℝ) + 1) : ℂ)) *
    ((Real.sin (t * jcEigRad lam Δ n) / jcEigRad lam Δ n : ℝ) : ℂ)

/-- Matrix element `c_n(t)` of `U₂(t) (e₂ ⊗ φ_n)` on `e₁ ⊗ φ_{n-1}`. -/
noncomputable def u2CoeffC (lam Δ t : ℝ) (n : ℕ) : ℂ :=
  -(Complex.I * (lam : ℂ) * (Real.sqrt (n : ℝ) : ℂ)) *
    ((Real.sin (t * Real.sqrt (lam ^ 2 * (n : ℝ) + (Δ / 2) ^ 2)) /
      Real.sqrt (lam ^ 2 * (n : ℝ) + (Δ / 2) ^ 2) : ℝ) : ℂ)

/-- Matrix element `d_n(t)` of `U₂(t) (e₂ ⊗ φ_n)` on `e₂ ⊗ φ_n`. -/
noncomputable def u2CoeffD (lam Δ t : ℝ) (n : ℕ) : ℂ :=
  (Real.cos (t * Real.sqrt (lam ^ 2 * (n : ℝ) + (Δ / 2) ^ 2)) : ℂ) +
    Complex.I * ((Δ / 2 : ℝ) : ℂ) *
      ((Real.sin (t * Real.sqrt (lam ^ 2 * (n : ℝ) + (Δ / 2) ^ 2)) /
        Real.sqrt (lam ^ 2 * (n : ℝ) + (Δ / 2) ^ 2) : ℝ) : ℂ)

theorem u2CoeffC_zero (lam Δ t : ℝ) : u2CoeffC lam Δ t 0 = 0 := by
  simp [u2CoeffC]

theorem u2CoeffC_succ_eq_u2CoeffB (lam Δ t : ℝ) (n : ℕ) :
    u2CoeffC lam Δ t (n + 1) = u2CoeffB lam Δ t n := by
  simp only [u2CoeffC, u2CoeffB, jcEigRad_def, Nat.cast_add, Nat.cast_one]

theorem u2CoeffD_zero_eq_exp (Δ t : ℝ) (lam : ℝ) :
    u2CoeffD lam Δ t 0 = Complex.exp (Complex.I * (t : ℂ) * ((Δ / 2 : ℝ) : ℂ)) := by
  rw [u2CoeffD, Nat.cast_zero, mul_zero, zero_add, Real.sqrt_sq_eq_abs,
    show Complex.I * (t : ℂ) * ((Δ / 2 : ℝ) : ℂ) = (((t * (Δ / 2) : ℝ) : ℂ) * Complex.I) by
      push_cast; ring,
    Complex.exp_mul_I]
  rcases lt_trichotomy (Δ / 2) 0 with hlt | heq | hgt
  · rw [abs_of_neg hlt, mul_neg, Real.cos_neg, Real.sin_neg, ← Complex.ofReal_cos,
      ← Complex.ofReal_sin, neg_div_neg_eq]
    have hmul : (Δ / 2 : ℝ) * (Real.sin (t * (Δ / 2)) / (Δ / 2)) = Real.sin (t * (Δ / 2)) :=
      mul_div_cancel₀ _ hlt.ne
    have hmulC : ((Δ / 2 : ℝ) : ℂ) * ((Real.sin (t * (Δ / 2)) / (Δ / 2) : ℝ) : ℂ) =
        (Real.sin (t * (Δ / 2)) : ℂ) := by exact_mod_cast hmul
    rw [mul_assoc Complex.I, hmulC]; ring
  · rw [heq, abs_zero, mul_zero, Real.cos_zero, Real.sin_zero, ← Complex.ofReal_cos,
      ← Complex.ofReal_sin, Real.cos_zero, Real.sin_zero]
    simp
  · rw [abs_of_pos hgt, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    have hmul : (Δ / 2 : ℝ) * (Real.sin (t * (Δ / 2)) / (Δ / 2)) = Real.sin (t * (Δ / 2)) :=
      mul_div_cancel₀ _ hgt.ne'
    have hmulC : ((Δ / 2 : ℝ) : ℂ) * ((Real.sin (t * (Δ / 2)) / (Δ / 2) : ℝ) : ℂ) =
        (Real.sin (t * (Δ / 2)) : ℂ) := by exact_mod_cast hmul
    rw [mul_assoc Complex.I, hmulC]; ring

theorem jcBlockCoeff_sq_sub (lam Δ : ℝ) (n : ℕ) :
    jcEigRad lam Δ n * ((jcBlockCoeff lam Δ n).1 ^ 2 - (jcBlockCoeff lam Δ n).2 ^ 2) = Δ / 2 := by
  have h1 := jcBlockCoeff_eig_pos_fst lam Δ n
  have h2 := jcBlockCoeff_eig_pos_snd lam Δ n
  have hnorm := jcBlockCoeff_norm_sq lam Δ n
  linear_combination (jcBlockCoeff lam Δ n).2 * h2 - (jcBlockCoeff lam Δ n).1 * h1 +
    (Δ / 2) * hnorm

theorem jcBlockCoeff_two_mul (lam Δ : ℝ) (n : ℕ) :
    jcEigRad lam Δ n * (2 * (jcBlockCoeff lam Δ n).1 * (jcBlockCoeff lam Δ n).2) =
      lam * Real.sqrt ((n : ℝ) + 1) := by
  have h1 := jcBlockCoeff_eig_pos_fst lam Δ n
  have h2 := jcBlockCoeff_eig_pos_snd lam Δ n
  have hnorm := jcBlockCoeff_norm_sq lam Δ n
  linear_combination -((jcBlockCoeff lam Δ n).2 * h1) - (jcBlockCoeff lam Δ n).1 * h2 +
    (lam * Real.sqrt ((n : ℝ) + 1)) * hnorm

private theorem exp_neg_I_mul_jcEigRad (lam Δ t : ℝ) (n : ℕ) :
    Complex.exp (-(Complex.I * (t : ℂ) * (jcEigRad lam Δ n : ℂ))) =
      (Real.cos (t * jcEigRad lam Δ n) : ℂ) -
        Complex.I * (Real.sin (t * jcEigRad lam Δ n) : ℂ) := by
  rw [show -(Complex.I * (t : ℂ) * (jcEigRad lam Δ n : ℂ)) =
      ((-(t * jcEigRad lam Δ n) : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
  push_cast; ring

private theorem exp_pos_I_mul_jcEigRad (lam Δ t : ℝ) (n : ℕ) :
    Complex.exp (Complex.I * (t : ℂ) * (jcEigRad lam Δ n : ℂ)) =
      (Real.cos (t * jcEigRad lam Δ n) : ℂ) +
        Complex.I * (Real.sin (t * jcEigRad lam Δ n) : ℂ) := by
  rw [show Complex.I * (t : ℂ) * (jcEigRad lam Δ n : ℂ) =
      ((t * jcEigRad lam Δ n : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  ring

theorem u2CoeffA_eq_jcBlock (lam Δ t : ℝ) (n : ℕ) :
    u2CoeffA lam Δ t n =
      ((jcBlockCoeff lam Δ n).1 : ℂ) ^ 2 *
          Complex.exp (-(Complex.I * (t : ℂ) * (jcEigRad lam Δ n : ℂ))) +
        ((jcBlockCoeff lam Δ n).2 : ℂ) ^ 2 *
          Complex.exp (Complex.I * (t : ℂ) * (jcEigRad lam Δ n : ℂ)) := by
  have hnorm : ((jcBlockCoeff lam Δ n).1 : ℂ) ^ 2 + ((jcBlockCoeff lam Δ n).2 : ℂ) ^ 2 = 1 := by
    exact_mod_cast jcBlockCoeff_norm_sq lam Δ n
  rw [exp_neg_I_mul_jcEigRad, exp_pos_I_mul_jcEigRad, u2CoeffA]
  by_cases hr : jcEigRad lam Δ n = 0
  · have hΔ : Δ = 0 := by
      have hsq := jcEigRad_sq lam Δ n; rw [hr, zero_pow (by norm_num)] at hsq
      nlinarith [sq_nonneg lam, sq_nonneg (Δ / 2)]
    rw [hr]
    simp only [mul_zero, zero_div, Real.cos_zero, Real.sin_zero, hΔ, Complex.ofReal_zero,
      Complex.ofReal_one, sub_zero, add_zero, mul_one]
    simpa only [hΔ] using hnorm.symm
  · have hsub : ((jcBlockCoeff lam Δ n).1 ^ 2 - (jcBlockCoeff lam Δ n).2 ^ 2) =
        (Δ / 2) / jcEigRad lam Δ n :=
      eq_div_of_mul_eq hr (by rw [mul_comm]; exact jcBlockCoeff_sq_sub lam Δ n)
    have hsubC : ((jcBlockCoeff lam Δ n).1 : ℂ) ^ 2 - ((jcBlockCoeff lam Δ n).2 : ℂ) ^ 2 =
        ((Δ / 2 : ℝ) : ℂ) / (jcEigRad lam Δ n : ℂ) := by exact_mod_cast hsub
    calc (Real.cos (t * jcEigRad lam Δ n) : ℂ) - Complex.I * ((Δ / 2 : ℝ) : ℂ) *
            ((Real.sin (t * jcEigRad lam Δ n) / jcEigRad lam Δ n : ℝ) : ℂ)
        = (((jcBlockCoeff lam Δ n).1 : ℂ) ^ 2 + ((jcBlockCoeff lam Δ n).2 : ℂ) ^ 2) *
              (Real.cos (t * jcEigRad lam Δ n) : ℂ) -
            Complex.I * (((jcBlockCoeff lam Δ n).1 : ℂ) ^ 2 - ((jcBlockCoeff lam Δ n).2 : ℂ) ^ 2) *
              (Real.sin (t * jcEigRad lam Δ n) : ℂ) := by
          rw [hnorm, hsubC, one_mul]; push_cast; ring
      _ = _ := by ring

theorem u2CoeffB_eq_jcBlock (lam Δ t : ℝ) (n : ℕ) :
    u2CoeffB lam Δ t n =
      ((jcBlockCoeff lam Δ n).1 : ℂ) * ((jcBlockCoeff lam Δ n).2 : ℂ) *
        (Complex.exp (-(Complex.I * (t : ℂ) * (jcEigRad lam Δ n : ℂ))) -
          Complex.exp (Complex.I * (t : ℂ) * (jcEigRad lam Δ n : ℂ))) := by
  rw [exp_neg_I_mul_jcEigRad, exp_pos_I_mul_jcEigRad, u2CoeffB]
  by_cases hr : jcEigRad lam Δ n = 0
  · have hlam : lam = 0 := by
      have hsq := jcEigRad_sq lam Δ n; rw [hr, zero_pow (by norm_num)] at hsq
      nlinarith [sq_nonneg lam, sq_nonneg (Δ / 2)]
    rw [hr]
    simp [hlam]
  · have hprod : 2 * (jcBlockCoeff lam Δ n).1 * (jcBlockCoeff lam Δ n).2 =
        (lam * Real.sqrt ((n : ℝ) + 1)) / jcEigRad lam Δ n :=
      eq_div_of_mul_eq hr (by rw [mul_comm]; exact jcBlockCoeff_two_mul lam Δ n)
    have hprodC : 2 * ((jcBlockCoeff lam Δ n).1 : ℂ) * ((jcBlockCoeff lam Δ n).2 : ℂ) =
        ((lam : ℂ) * (Real.sqrt ((n : ℝ) + 1) : ℂ)) / (jcEigRad lam Δ n : ℂ) := by
      exact_mod_cast hprod
    calc -(Complex.I * (lam : ℂ) * (Real.sqrt ((n : ℝ) + 1) : ℂ)) *
            ((Real.sin (t * jcEigRad lam Δ n) / jcEigRad lam Δ n : ℝ) : ℂ)
        = -(Complex.I * (2 * ((jcBlockCoeff lam Δ n).1 : ℂ) * ((jcBlockCoeff lam Δ n).2 : ℂ))) *
            (Real.sin (t * jcEigRad lam Δ n) : ℂ) := by
          rw [hprodC]; push_cast; ring
      _ = _ := by ring

theorem u2CoeffD_succ_eq_jcBlock (lam Δ t : ℝ) (n : ℕ) :
    u2CoeffD lam Δ t (n + 1) =
      ((jcBlockCoeff lam Δ n).2 : ℂ) ^ 2 *
          Complex.exp (-(Complex.I * (t : ℂ) * (jcEigRad lam Δ n : ℂ))) +
        ((jcBlockCoeff lam Δ n).1 : ℂ) ^ 2 *
          Complex.exp (Complex.I * (t : ℂ) * (jcEigRad lam Δ n : ℂ)) := by
  have hnorm : ((jcBlockCoeff lam Δ n).1 : ℂ) ^ 2 + ((jcBlockCoeff lam Δ n).2 : ℂ) ^ 2 = 1 := by
    exact_mod_cast jcBlockCoeff_norm_sq lam Δ n
  have hadd : u2CoeffA lam Δ t n + u2CoeffD lam Δ t (n + 1) =
      Complex.exp (-(Complex.I * (t : ℂ) * (jcEigRad lam Δ n : ℂ))) +
        Complex.exp (Complex.I * (t : ℂ) * (jcEigRad lam Δ n : ℂ)) := by
    rw [exp_neg_I_mul_jcEigRad, exp_pos_I_mul_jcEigRad, u2CoeffA, u2CoeffD, Nat.cast_add,
      Nat.cast_one, ← jcEigRad_def]
    ring
  rw [u2CoeffA_eq_jcBlock] at hadd
  calc u2CoeffD lam Δ t (n + 1)
      = (Complex.exp (-(Complex.I * (t : ℂ) * (jcEigRad lam Δ n : ℂ))) +
            Complex.exp (Complex.I * (t : ℂ) * (jcEigRad lam Δ n : ℂ))) -
          (((jcBlockCoeff lam Δ n).1 : ℂ) ^ 2 *
              Complex.exp (-(Complex.I * (t : ℂ) * (jcEigRad lam Δ n : ℂ))) +
            ((jcBlockCoeff lam Δ n).2 : ℂ) ^ 2 *
              Complex.exp (Complex.I * (t : ℂ) * (jcEigRad lam Δ n : ℂ))) := eq_sub_of_add_eq' hadd
    _ = (1 - ((jcBlockCoeff lam Δ n).1 : ℂ) ^ 2) *
            Complex.exp (-(Complex.I * (t : ℂ) * (jcEigRad lam Δ n : ℂ))) +
          (1 - ((jcBlockCoeff lam Δ n).2 : ℂ) ^ 2) *
            Complex.exp (Complex.I * (t : ℂ) * (jcEigRad lam Δ n : ℂ)) := by ring
    _ = _ := by
        rw [(eq_sub_of_add_eq' hnorm).symm, (eq_sub_of_add_eq hnorm).symm]

theorem U2_fockState_zero (lam Δ t : ℝ) (n : ℕ) :
    U2 lam Δ t (fockState 0 n) =
      u2CoeffA lam Δ t n • fockState 0 n + u2CoeffB lam Δ t n • fockState 1 (n + 1) := by
  conv_lhs => rw [U2_def, fockState_zero_eq_jcState lam Δ n]
  rw [map_add, map_smul, map_smul, evolH2_jcState, evolH2_jcState, h2Eig_zero, h2Eig_one_succ,
    jcState_zero, jcState_one_succ, u2CoeffA_eq_jcBlock, u2CoeffB_eq_jcBlock]
  have hneg : -(Complex.I * (t : ℂ) * (-(jcEigRad lam Δ n : ℂ))) =
      Complex.I * (t : ℂ) * (jcEigRad lam Δ n : ℂ) := by ring
  push_cast
  rw [hneg]
  module

theorem U2_fockState_one (lam Δ t : ℝ) (n : ℕ) :
    U2 lam Δ t (fockState 1 n) =
      u2CoeffC lam Δ t n • fockState 0 (n - 1) + u2CoeffD lam Δ t n • fockState 1 n := by
  rcases n with _ | m
  · rw [u2CoeffC_zero, zero_smul, zero_add, U2_def]
    conv_lhs => rw [fockState_one_zero_eq_jcState lam Δ]
    rw [evolH2_jcState, h2Eig_one_zero, ← fockState_one_zero_eq_jcState, u2CoeffD_zero_eq_exp]
    congr 1; push_cast; ring_nf
  · rw [Nat.add_sub_cancel, u2CoeffC_succ_eq_u2CoeffB, U2_def]
    conv_lhs => rw [fockState_one_succ_eq_jcState lam Δ m]
    rw [map_add, map_smul, map_smul, evolH2_jcState, evolH2_jcState, h2Eig_zero, h2Eig_one_succ,
      jcState_zero, jcState_one_succ, u2CoeffB_eq_jcBlock, u2CoeffD_succ_eq_jcBlock]
    have hneg : -(Complex.I * (t : ℂ) * (-(jcEigRad lam Δ m : ℂ))) =
        Complex.I * (t : ℂ) * (jcEigRad lam Δ m : ℂ) := by ring
    push_cast
    rw [hneg]
    module

/-- Formal counterexample demonstrating that the preprint's `b_n(t)` formula at
`RWA_22_12_31_arXiv7.tex:455` (which writes `n + 2` inside the square root instead of `n + 1`)
violates unitarity (`|a_n|² + |b_n^{paper}|² < 1`) and differs from the actual matrix element
of `U₂(t)(e₁ ⊗ φ_n)`. -/
theorem errata_u2CoeffB_paper_counterexample :
    let lam : ℝ := 1
    let Δ : ℝ := 0
    let t : ℝ := Real.pi / 2
    let n : ℕ := 0
    let bPaper : ℂ := -(Complex.I * (lam : ℂ) * (Real.sqrt ((n : ℝ) + 1) : ℂ)) *
      ((Real.sin (t * Real.sqrt (lam ^ 2 * ((n : ℝ) + 2) + (Δ / 2) ^ 2)) /
        Real.sqrt (lam ^ 2 * ((n : ℝ) + 2) + (Δ / 2) ^ 2) : ℝ) : ℂ)
    ‖u2CoeffA lam Δ t n‖ ^ 2 + ‖bPaper‖ ^ 2 < 1 ∧
      bPaper ≠ ⟪fockState 1 (n + 1), U2 lam Δ t (fockState 0 n)⟫_ℂ := by
  dsimp only
  set bPaper : ℂ := -(Complex.I * ((1 : ℝ) : ℂ) * (Real.sqrt (((0 : ℕ) : ℝ) + 1) : ℂ)) *
    ((Real.sin (Real.pi / 2 * Real.sqrt ((1 : ℝ) ^ 2 * (((0 : ℕ) : ℝ) + 2) + ((0 : ℝ) / 2) ^ 2)) /
      Real.sqrt ((1 : ℝ) ^ 2 * (((0 : ℕ) : ℝ) + 2) + ((0 : ℝ) / 2) ^ 2) : ℝ) : ℂ)
  have hA : ‖u2CoeffA 1 0 (Real.pi / 2) 0‖ = 0 := by
    simp [u2CoeffA, jcEigRad_def, Real.cos_pi_div_two]
  have hb_norm : ‖bPaper‖ ^ 2 ≤ 1 / 2 := by
    have hnorm : ‖bPaper‖ =
        |Real.sin (Real.pi / 2 * Real.sqrt 2)| / Real.sqrt 2 := by
      dsimp only [bPaper]
      rw [norm_mul, norm_neg, norm_mul, norm_mul, Complex.norm_I, Complex.norm_real,
        Complex.norm_real, Complex.norm_real]
      norm_num [Real.norm_eq_abs, abs_div, abs_of_nonneg (Real.sqrt_nonneg _)]
    rw [hnorm, div_pow, sq_abs, Real.sq_sqrt (by norm_num)]
    exact div_le_div_of_nonneg_right (Real.sin_sq_le_one _) (by norm_num)
  have hU2 : ⟪fockState 1 1, U2 1 0 (Real.pi / 2) (fockState 0 0)⟫_ℂ =
      u2CoeffB 1 0 (Real.pi / 2) 0 := by
    rw [U2_fockState_zero, inner_add_right, spinBoson_inner_smul_right,
      spinBoson_inner_smul_right, (orthonormal_iff_ite.mp orthonormal_fockState) (1, 1) (0, 0),
      (orthonormal_iff_ite.mp orthonormal_fockState) (1, 1) (1, 1)]
    simp
  have hnorm_b : ‖u2CoeffB 1 0 (Real.pi / 2) 0‖ ^ 2 = 1 := by
    simp [u2CoeffB, jcEigRad_def, Real.sin_pi_div_two]
  refine ⟨by rw [hA]; linarith, fun hEq ↦ ?_⟩
  have hnorm_eq := congrArg (fun z : ℂ ↦ ‖z‖ ^ 2) hEq
  rw [hU2, hnorm_b] at hnorm_eq
  linarith

private theorem norm_u2Coeff_sq_zero (lam Δ t : ℝ) (n : ℕ) :
    ‖u2CoeffA lam Δ t n‖ ^ 2 + ‖u2CoeffB lam Δ t n‖ ^ 2 = 1 := by
  have hU := norm_U2 lam Δ t (fockState 0 n)
  rw [norm_fockState] at hU
  have hsq : ‖U2 lam Δ t (fockState 0 n)‖ ^ 2 = 1 := by rw [hU, one_pow]
  rw [U2_fockState_zero] at hsq
  have horth :
      ⟪u2CoeffA lam Δ t n • fockState 0 n, u2CoeffB lam Δ t n • fockState 1 (n + 1)⟫_ℂ = 0 := by
    rw [spinBoson_inner_smul_left, spinBoson_inner_smul_right,
      (orthonormal_iff_ite.mp orthonormal_fockState) (0, n) (1, n + 1)]
    simp
  rw [norm_add_sq (𝕜 := ℂ), horth, map_zero, mul_zero, add_zero, norm_smul, norm_smul,
    norm_fockState, norm_fockState, mul_one, mul_one] at hsq
  exact hsq

private theorem norm_u2Coeff_sq_one (lam Δ t : ℝ) (n : ℕ) :
    ‖u2CoeffC lam Δ t n‖ ^ 2 + ‖u2CoeffD lam Δ t n‖ ^ 2 = 1 := by
  rcases n with _ | m
  · rw [u2CoeffC_zero, u2CoeffD_zero_eq_exp, norm_zero, zero_pow (by norm_num), zero_add,
      show Complex.I * (t : ℂ) * ((Δ / 2 : ℝ) : ℂ) =
        Complex.I * (((t * (Δ / 2) : ℝ) : ℂ)) by push_cast; ring,
      Complex.norm_exp_I_mul_ofReal, one_pow]
  · rw [u2CoeffC_succ_eq_u2CoeffB]
    have h1 := norm_u2Coeff_sq_zero lam Δ t m
    have hnorm : ‖u2CoeffD lam Δ t (m + 1)‖ = ‖u2CoeffA lam Δ t m‖ := by
      have heq : u2CoeffD lam Δ t (m + 1) = starRingEnd ℂ (u2CoeffA lam Δ t m) := by
        simp only [u2CoeffD, u2CoeffA, ← jcEigRad_def, Nat.cast_add, Nat.cast_one, map_sub,
          map_mul, Complex.conj_ofReal, Complex.conj_I, neg_mul, sub_neg_eq_add]
      rw [heq, Complex.norm_conj]
    rw [← hnorm, add_comm] at h1
    exact h1

theorem norm_u2CoeffA_le_one (lam Δ t : ℝ) (n : ℕ) : ‖u2CoeffA lam Δ t n‖ ≤ 1 := by
  refine (sq_le_one_iff₀ (norm_nonneg _)).mp ?_
  linarith [norm_u2Coeff_sq_zero lam Δ t n, sq_nonneg (‖u2CoeffB lam Δ t n‖)]

theorem norm_u2CoeffB_le_one (lam Δ t : ℝ) (n : ℕ) : ‖u2CoeffB lam Δ t n‖ ≤ 1 := by
  refine (sq_le_one_iff₀ (norm_nonneg _)).mp ?_
  linarith [norm_u2Coeff_sq_zero lam Δ t n, sq_nonneg (‖u2CoeffA lam Δ t n‖)]

theorem norm_u2CoeffC_le_one (lam Δ t : ℝ) (n : ℕ) : ‖u2CoeffC lam Δ t n‖ ≤ 1 := by
  refine (sq_le_one_iff₀ (norm_nonneg _)).mp ?_
  linarith [norm_u2Coeff_sq_one lam Δ t n, sq_nonneg (‖u2CoeffD lam Δ t n‖)]

theorem norm_u2CoeffD_le_one (lam Δ t : ℝ) (n : ℕ) : ‖u2CoeffD lam Δ t n‖ ≤ 1 := by
  refine (sq_le_one_iff₀ (norm_nonneg _)).mp ?_
  linarith [norm_u2Coeff_sq_one lam Δ t n, sq_nonneg (‖u2CoeffC lam Δ t n‖)]

theorem rapidDecay_u2Coeff_same (w : ℕ → ℂ) (hw : ∀ n, ‖w n‖ ≤ 1) (ψ : 𝓢(ℝ, ℂ))
    (m : ℕ) : ∃ C : ℝ, ∀ n : ℕ,
      ((n : ℝ) + 1) ^ m * ‖w n * ⟪TauCeti.hermiteFunctionLp ℂ n, toL2CLM ψ⟫_ℂ‖ ≤ C := by
  have hsum := summable_nat_pow_mul_norm_inner_toL2CLM ψ m
  refine ⟨∑' n : ℕ, ((n : ℝ) + 1) ^ m * ‖⟪TauCeti.hermiteFunctionLp ℂ n, toL2CLM ψ⟫_ℂ‖, fun n ↦ ?_⟩
  rw [norm_mul]
  calc ((n : ℝ) + 1) ^ m * (‖w n‖ * ‖⟪TauCeti.hermiteFunctionLp ℂ n, toL2CLM ψ⟫_ℂ‖)
      ≤ ((n : ℝ) + 1) ^ m * (1 * ‖⟪TauCeti.hermiteFunctionLp ℂ n, toL2CLM ψ⟫_ℂ‖) := by
          gcongr; exact hw n
    _ = ((n : ℝ) + 1) ^ m * ‖⟪TauCeti.hermiteFunctionLp ℂ n, toL2CLM ψ⟫_ℂ‖ := by rw [one_mul]
    _ ≤ _ := hsum.le_tsum n (fun _ _ ↦ by positivity)

theorem rapidDecay_u2Coeff_shiftUp (w : ℕ → ℂ) (hw : ∀ n, ‖w n‖ ≤ 1) (ψ : 𝓢(ℝ, ℂ))
    (m : ℕ) : ∃ C : ℝ, ∀ n : ℕ, ((n : ℝ) + 1) ^ m *
      ‖if n = 0 then (0 : ℂ) else w (n - 1) * ⟪TauCeti.hermiteFunctionLp ℂ (n - 1), toL2CLM ψ⟫_ℂ‖ ≤
      C := by
  have hsum := summable_nat_pow_mul_norm_inner_toL2CLM ψ m
  let S : ℝ := ∑' k : ℕ, ((k : ℝ) + 1) ^ m * ‖⟪TauCeti.hermiteFunctionLp ℂ k, toL2CLM ψ⟫_ℂ‖
  refine ⟨(2 : ℝ) ^ m * S, fun n ↦ ?_⟩
  rcases n with _ | k
  · simp only [↓reduceIte, norm_zero, mul_zero]; positivity
  · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel,
      norm_mul]
    have hk : ((k + 1 : ℕ) : ℝ) + 1 ≤ 2 * ((k : ℝ) + 1) := by push_cast; linarith
    have hpow : (((k + 1 : ℕ) : ℝ) + 1) ^ m ≤ (2 : ℝ) ^ m * ((k : ℝ) + 1) ^ m := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) hk m
    have hk_le : ((k : ℝ) + 1) ^ m * ‖⟪TauCeti.hermiteFunctionLp ℂ k, toL2CLM ψ⟫_ℂ‖ ≤ S :=
      hsum.le_tsum k (fun _ _ ↦ by positivity)
    calc (((k + 1 : ℕ) : ℝ) + 1) ^ m *
          (‖w k‖ * ‖⟪TauCeti.hermiteFunctionLp ℂ k, toL2CLM ψ⟫_ℂ‖)
        ≤ ((2 : ℝ) ^ m * ((k : ℝ) + 1) ^ m) *
            (1 * ‖⟪TauCeti.hermiteFunctionLp ℂ k, toL2CLM ψ⟫_ℂ‖) := by
          gcongr; exact hw k
      _ = (2 : ℝ) ^ m * (((k : ℝ) + 1) ^ m * ‖⟪TauCeti.hermiteFunctionLp ℂ k, toL2CLM ψ⟫_ℂ‖) := by
          ring
      _ ≤ (2 : ℝ) ^ m * S := by gcongr

theorem rapidDecay_u2Coeff_shiftDown (w : ℕ → ℂ) (hw : ∀ n, ‖w n‖ ≤ 1) (ψ : 𝓢(ℝ, ℂ))
    (m : ℕ) : ∃ C : ℝ, ∀ n : ℕ,
      ((n : ℝ) + 1) ^ m * ‖w (n + 1) * ⟪TauCeti.hermiteFunctionLp ℂ (n + 1), toL2CLM ψ⟫_ℂ‖ ≤
      C := by
  have hsum := summable_nat_pow_mul_norm_inner_toL2CLM ψ m
  let S : ℝ := ∑' k : ℕ, ((k : ℝ) + 1) ^ m * ‖⟪TauCeti.hermiteFunctionLp ℂ k, toL2CLM ψ⟫_ℂ‖
  refine ⟨S, fun n ↦ ?_⟩
  rw [norm_mul]
  have hk : ((n : ℝ) + 1) ^ m ≤ (((n + 1 : ℕ) : ℝ) + 1) ^ m :=
    pow_le_pow_left₀ (by positivity) (by push_cast; linarith) m
  have hk_le : (((n + 1 : ℕ) : ℝ) + 1) ^ m *
      ‖⟪TauCeti.hermiteFunctionLp ℂ (n + 1), toL2CLM ψ⟫_ℂ‖ ≤ S :=
    hsum.le_tsum (n + 1) (fun _ _ ↦ by positivity)
  calc ((n : ℝ) + 1) ^ m *
        (‖w (n + 1)‖ * ‖⟪TauCeti.hermiteFunctionLp ℂ (n + 1), toL2CLM ψ⟫_ℂ‖)
      ≤ (((n + 1 : ℕ) : ℝ) + 1) ^ m *
          (1 * ‖⟪TauCeti.hermiteFunctionLp ℂ (n + 1), toL2CLM ψ⟫_ℂ‖) := by
        gcongr; exact hw (n + 1)
    _ ≤ S := by simpa only [one_mul] using hk_le

/-- Diagonal multiplier on `𝓢(ℝ, ℂ)` in the Hermite basis for a bounded sequence `w`. -/
noncomputable def schwartzSeqMap (w : ℕ → ℂ) (hw : ∀ n, ‖w n‖ ≤ 1) :
    𝓢(ℝ, ℂ) →ₗ[ℂ] 𝓢(ℝ, ℂ) where
  toFun ψ := schwartzOfSeq fun n ↦ w n * ⟪TauCeti.hermiteFunctionLp ℂ n, toL2CLM ψ⟫_ℂ
  map_add' ψ φ := by
    have hψ := summable_smul_hermiteSchwartzC_of_rapidDecay (rapidDecay_u2Coeff_same w hw ψ)
    have hφ := summable_smul_hermiteSchwartzC_of_rapidDecay (rapidDecay_u2Coeff_same w hw φ)
    simp only [schwartzOfSeq_def, map_add, inner_add_right]
    rw [← hψ.tsum_add hφ]
    exact tsum_congr fun n ↦ by rw [mul_add, add_smul]
  map_smul' c ψ := by
    simp only [RingHom.id_apply]
    have hψ := (hasSum_schwartzOfSeq (rapidDecay_u2Coeff_same w hw ψ)).const_smul c
    rw [← hψ.tsum_eq, schwartzOfSeq_def]
    refine tsum_congr fun n ↦ ?_
    simp only [map_smul, inner_smul_right, smul_smul]; congr 1; ring

/-- Right-shift weighted multiplier on `𝓢(ℝ, ℂ)` in the Hermite basis (`n ↦ n + 1`). -/
noncomputable def schwartzShiftUpMap (w : ℕ → ℂ) (hw : ∀ n, ‖w n‖ ≤ 1) :
    𝓢(ℝ, ℂ) →ₗ[ℂ] 𝓢(ℝ, ℂ) where
  toFun ψ := schwartzOfSeq fun n ↦
    if n = 0 then 0 else w (n - 1) * ⟪TauCeti.hermiteFunctionLp ℂ (n - 1), toL2CLM ψ⟫_ℂ
  map_add' ψ φ := by
    have hψ := summable_smul_hermiteSchwartzC_of_rapidDecay (rapidDecay_u2Coeff_shiftUp w hw ψ)
    have hφ := summable_smul_hermiteSchwartzC_of_rapidDecay (rapidDecay_u2Coeff_shiftUp w hw φ)
    simp only [schwartzOfSeq_def, map_add, inner_add_right]
    rw [← hψ.tsum_add hφ]
    exact tsum_congr fun n ↦ by split_ifs <;> simp [mul_add, add_smul]
  map_smul' c ψ := by
    simp only [RingHom.id_apply]
    have hψ := (hasSum_schwartzOfSeq (rapidDecay_u2Coeff_shiftUp w hw ψ)).const_smul c
    rw [← hψ.tsum_eq, schwartzOfSeq_def]
    refine tsum_congr fun n ↦ ?_
    split_ifs
    · simp
    · simp only [map_smul, inner_smul_right, smul_smul]; congr 1; ring

/-- Left-shift weighted multiplier on `𝓢(ℝ, ℂ)` in the Hermite basis (`n + 1 ↦ n`). -/
noncomputable def schwartzShiftDownMap (w : ℕ → ℂ) (hw : ∀ n, ‖w n‖ ≤ 1) :
    𝓢(ℝ, ℂ) →ₗ[ℂ] 𝓢(ℝ, ℂ) where
  toFun ψ := schwartzOfSeq fun n ↦ w (n + 1) * ⟪TauCeti.hermiteFunctionLp ℂ (n + 1), toL2CLM ψ⟫_ℂ
  map_add' ψ φ := by
    have hψ := summable_smul_hermiteSchwartzC_of_rapidDecay (rapidDecay_u2Coeff_shiftDown w hw ψ)
    have hφ := summable_smul_hermiteSchwartzC_of_rapidDecay (rapidDecay_u2Coeff_shiftDown w hw φ)
    simp only [schwartzOfSeq_def, map_add, inner_add_right]
    rw [← hψ.tsum_add hφ]
    exact tsum_congr fun n ↦ by rw [mul_add, add_smul]
  map_smul' c ψ := by
    simp only [RingHom.id_apply]
    have hψ := (hasSum_schwartzOfSeq (rapidDecay_u2Coeff_shiftDown w hw ψ)).const_smul c
    rw [← hψ.tsum_eq, schwartzOfSeq_def]
    refine tsum_congr fun n ↦ ?_
    simp only [map_smul, inner_smul_right, smul_smul]; congr 1; ring

theorem schwartzSeqMap_apply (w : ℕ → ℂ) (hw : ∀ n, ‖w n‖ ≤ 1) (ψ : 𝓢(ℝ, ℂ)) :
    schwartzSeqMap w hw ψ =
      schwartzOfSeq fun n ↦ w n * ⟪TauCeti.hermiteFunctionLp ℂ n, toL2CLM ψ⟫_ℂ := by
  rfl

theorem schwartzShiftUpMap_apply (w : ℕ → ℂ) (hw : ∀ n, ‖w n‖ ≤ 1) (ψ : 𝓢(ℝ, ℂ)) :
    schwartzShiftUpMap w hw ψ = schwartzOfSeq fun n ↦
      if n = 0 then 0 else w (n - 1) * ⟪TauCeti.hermiteFunctionLp ℂ (n - 1), toL2CLM ψ⟫_ℂ := by
  rfl

theorem schwartzShiftDownMap_apply (w : ℕ → ℂ) (hw : ∀ n, ‖w n‖ ≤ 1) (ψ : 𝓢(ℝ, ℂ)) :
    schwartzShiftDownMap w hw ψ =
      schwartzOfSeq fun n ↦ w (n + 1) * ⟪TauCeti.hermiteFunctionLp ℂ (n + 1), toL2CLM ψ⟫_ℂ := by
  rfl

/-- `U₂(t)` lifted as a `ℂ`-linear endomorphism of `SpinBosonCore = ℂ² ⊗ 𝓢(ℝ, ℂ)`. -/
noncomputable def coreU2Flow (lam Δ t : ℝ) : SpinBosonCore →ₗ[ℂ] SpinBosonCore :=
  let m11 := schwartzSeqMap (u2CoeffA lam Δ t) (norm_u2CoeffA_le_one lam Δ t)
  let m21 := schwartzShiftUpMap (u2CoeffB lam Δ t) (norm_u2CoeffB_le_one lam Δ t)
  let m12 := schwartzShiftDownMap (u2CoeffC lam Δ t) (norm_u2CoeffC_le_one lam Δ t)
  let m22 := schwartzSeqMap (u2CoeffD lam Δ t) (norm_u2CoeffD_le_one lam Δ t)
  let pairMap : (𝓢(ℝ, ℂ) × 𝓢(ℝ, ℂ)) →ₗ[ℂ] (𝓢(ℝ, ℂ) × 𝓢(ℝ, ℂ)) :=
    { toFun := fun p ↦ (m11 p.1 + m12 p.2, m21 p.1 + m22 p.2)
      map_add' := fun p q ↦ Prod.ext
        (by simp only [Prod.fst_add, Prod.snd_add, map_add]; abel)
        (by simp only [Prod.fst_add, Prod.snd_add, map_add]; abel)
      map_smul' := fun c p ↦ Prod.ext
        (by simp only [Prod.smul_fst, Prod.smul_snd, map_smul, smul_add, RingHom.id_apply])
        (by simp only [Prod.smul_fst, Prod.smul_snd, map_smul, smul_add, RingHom.id_apply]) }
  (coreProdEquiv.symm.toLinearMap.comp pairMap).comp coreProdEquiv.toLinearMap

theorem coreU2Flow_e1_tmul (lam Δ t : ℝ) (ψ : 𝓢(ℝ, ℂ)) :
    coreU2Flow lam Δ t (e₁ ⊗ₜ[ℂ] ψ) =
      e₁ ⊗ₜ[ℂ] schwartzSeqMap (u2CoeffA lam Δ t) (norm_u2CoeffA_le_one lam Δ t) ψ +
        e₂ ⊗ₜ[ℂ] schwartzShiftUpMap (u2CoeffB lam Δ t) (norm_u2CoeffB_le_one lam Δ t) ψ := by
  have h1 : coreProdEquiv (e₁ ⊗ₜ[ℂ] ψ) = (ψ, 0) := by ext <;> simp
  simp [coreU2Flow, h1]

theorem coreU2Flow_e2_tmul (lam Δ t : ℝ) (ψ : 𝓢(ℝ, ℂ)) :
    coreU2Flow lam Δ t (e₂ ⊗ₜ[ℂ] ψ) =
      e₁ ⊗ₜ[ℂ] schwartzShiftDownMap (u2CoeffC lam Δ t) (norm_u2CoeffC_le_one lam Δ t) ψ +
        e₂ ⊗ₜ[ℂ] schwartzSeqMap (u2CoeffD lam Δ t) (norm_u2CoeffD_le_one lam Δ t) ψ := by
  have h2 : coreProdEquiv (e₂ ⊗ₜ[ℂ] ψ) = (0, ψ) := by ext <;> simp
  simp [coreU2Flow, h2]

private theorem inner_fockState_coreU2Flow_aux (lam Δ t : ℝ) (Φ : SpinBosonCore)
    (j : Fin 2) (k : ℕ) :
    ⟪fockState j k, coreToHilbert (coreU2Flow lam Δ t Φ)⟫_ℂ =
      ⟪fockState j k, U2 lam Δ t (coreToHilbert Φ)⟫_ℂ := by
  have himg (ψ : 𝓢(ℝ, ℂ)) (w : ℕ → ℂ) (hw : ∀ n, ‖w n‖ ≤ 1) (m : ℕ) :
      ⟪TauCeti.hermiteFunctionLp ℂ m, toL2CLM (schwartzSeqMap w hw ψ)⟫_ℂ =
        w m * ⟪TauCeti.hermiteFunctionLp ℂ m, toL2CLM ψ⟫_ℂ :=
    inner_hermiteFunctionLp_toL2CLM_schwartzOfSeq (rapidDecay_u2Coeff_same w hw ψ) m
  have himgUp (ψ : 𝓢(ℝ, ℂ)) (w : ℕ → ℂ) (hw : ∀ n, ‖w n‖ ≤ 1) (m : ℕ) :
      ⟪TauCeti.hermiteFunctionLp ℂ m, toL2CLM (schwartzShiftUpMap w hw ψ)⟫_ℂ =
        if m = 0 then 0 else w (m - 1) * ⟪TauCeti.hermiteFunctionLp ℂ (m - 1), toL2CLM ψ⟫_ℂ :=
    inner_hermiteFunctionLp_toL2CLM_schwartzOfSeq (rapidDecay_u2Coeff_shiftUp w hw ψ) m
  have himgDn (ψ : 𝓢(ℝ, ℂ)) (w : ℕ → ℂ) (hw : ∀ n, ‖w n‖ ≤ 1) (m : ℕ) :
      ⟪TauCeti.hermiteFunctionLp ℂ m, toL2CLM (schwartzShiftDownMap w hw ψ)⟫_ℂ =
        w (m + 1) * ⟪TauCeti.hermiteFunctionLp ℂ (m + 1), toL2CLM ψ⟫_ℂ :=
    inner_hermiteFunctionLp_toL2CLM_schwartzOfSeq (rapidDecay_u2Coeff_shiftDown w hw ψ) m
  have hadj : ⟪fockState j k, U2 lam Δ t (coreToHilbert Φ)⟫_ℂ =
      ⟪U2 lam Δ (-t) (fockState j k), coreToHilbert Φ⟫_ℂ := by
    rw [← ContinuousLinearMap.adjoint_inner_left, U2_adjoint]
  rw [hadj, spinBosonCore_decomp Φ]
  set ψ₁ := (coreProdEquiv Φ).1; set ψ₂ := (coreProdEquiv Φ).2
  have hL : coreU2Flow lam Δ t (e₁ ⊗ₜ[ℂ] ψ₁ + e₂ ⊗ₜ[ℂ] ψ₂) =
      e₁ ⊗ₜ[ℂ] (schwartzSeqMap (u2CoeffA lam Δ t) (norm_u2CoeffA_le_one lam Δ t) ψ₁ +
        schwartzShiftDownMap (u2CoeffC lam Δ t) (norm_u2CoeffC_le_one lam Δ t) ψ₂) +
      e₂ ⊗ₜ[ℂ] (schwartzShiftUpMap (u2CoeffB lam Δ t) (norm_u2CoeffB_le_one lam Δ t) ψ₁ +
        schwartzSeqMap (u2CoeffD lam Δ t) (norm_u2CoeffD_le_one lam Δ t) ψ₂) := by
    simp [coreU2Flow]
  have he11 : ⟪e₁, e₁⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ) e₁, norm_e₁]; norm_num
  have he22 : ⟪e₂, e₂⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ) e₂, norm_e₂]; norm_num
  have hf0 (m : ℕ) : fockState 0 m = e₁ ⊗ₜ[ℂ] TauCeti.hermiteFunctionLp ℂ m := by
    rw [fockState_def]; congr 1; ext i; fin_cases i <;> simp
  have hf1 (m : ℕ) : fockState 1 m = e₂ ⊗ₜ[ℂ] TauCeti.hermiteFunctionLp ℂ m := by
    rw [fockState_def]; congr 1; ext i; fin_cases i <;> simp
  have hconjB (m : ℕ) : starRingEnd ℂ (u2CoeffB lam Δ (-t) m) = u2CoeffB lam Δ t m := by
    simp only [u2CoeffB, neg_mul, Real.sin_neg, neg_div, Complex.ofReal_neg, map_mul, map_neg,
      Complex.conj_I, Complex.conj_ofReal]
    ring
  rw [hL, map_add, map_add, coreToHilbert_tmul, coreToHilbert_tmul, coreToHilbert_tmul,
    coreToHilbert_tmul, inner_add_right]
  rcases (by fin_cases j <;> simp : j = 0 ∨ j = 1) with rfl | rfl
  · have hcoeffA : starRingEnd ℂ (u2CoeffA lam Δ (-t) k) = u2CoeffA lam Δ t k := by
      simp only [u2CoeffA, neg_mul, Real.cos_neg, Real.sin_neg, neg_div, Complex.ofReal_neg,
        map_sub, map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal]
      ring
    have hcoeffB : starRingEnd ℂ (u2CoeffB lam Δ (-t) k) = u2CoeffC lam Δ t (k + 1) := by
      rw [u2CoeffC_succ_eq_u2CoeffB]; exact hconjB k
    rw [U2_fockState_zero, inner_add_left, spinBoson_inner_smul_left, spinBoson_inner_smul_left,
      hcoeffA, hcoeffB, inner_add_right, inner_add_right, hf0, hf1,
      TensorProduct.inner_tmul, TensorProduct.inner_tmul, TensorProduct.inner_tmul,
      TensorProduct.inner_tmul, TensorProduct.inner_tmul, TensorProduct.inner_tmul,
      he11, he22, inner_e₁_e₂, inner_e₂_e₁]
    simp only [one_mul, zero_mul, add_zero, zero_add, map_add, inner_add_right, himg, himgDn]
  · have hcoeffD : starRingEnd ℂ (u2CoeffD lam Δ (-t) k) = u2CoeffD lam Δ t k := by
      simp only [u2CoeffD, neg_mul, Real.cos_neg, Real.sin_neg, neg_div, Complex.ofReal_neg,
        map_add, map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal]
      ring
    rw [U2_fockState_one, inner_add_left, spinBoson_inner_smul_left, spinBoson_inner_smul_left,
      hcoeffD, inner_add_right, inner_add_right, hf0, hf1,
      TensorProduct.inner_tmul, TensorProduct.inner_tmul, TensorProduct.inner_tmul,
      TensorProduct.inner_tmul, TensorProduct.inner_tmul, TensorProduct.inner_tmul,
      he11, he22, inner_e₁_e₂, inner_e₂_e₁]
    simp only [one_mul, zero_mul, add_zero, zero_add, map_add, inner_add_right, himgUp, himg]
    rcases k with _ | m
    · simp [u2CoeffC_zero]
    · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel,
        u2CoeffC_succ_eq_u2CoeffB, hconjB]

theorem coreToHilbert_coreU2Flow (lam Δ t : ℝ) (Φ : SpinBosonCore) :
    coreToHilbert (coreU2Flow lam Δ t Φ) = U2 lam Δ t (coreToHilbert Φ) := by
  apply fockHilbertBasis.repr.injective
  ext ⟨j, k⟩
  rw [fockHilbertBasis_repr_apply, fockHilbertBasis_repr_apply, inner_fockState_coreU2Flow_aux]

/-- Lemma `lemma:U2`: `U₂(t)(ℂ² ⊗ 𝓢(ℝ, ℂ)) ⊆ ℂ² ⊗ 𝓢(ℝ, ℂ)` for all `λ, Δ, t ∈ ℝ`. -/
theorem U2_coreToHilbert_mem_schwartzCore (lam Δ t : ℝ) (Φ : SpinBosonCore) :
    U2 lam Δ t (coreToHilbert Φ) ∈ schwartzCore :=
  ⟨coreU2Flow lam Δ t Φ, coreToHilbert_coreU2Flow lam Δ t Φ⟩

theorem U2_mapsTo_schwartzCore (lam Δ t : ℝ) :
    Set.MapsTo (U2 lam Δ t) (schwartzCore : Set SpinBosonH) (schwartzCore : Set SpinBosonH) := by
  rintro _ ⟨Φ, rfl⟩
  exact U2_coreToHilbert_mem_schwartzCore lam Δ t Φ

theorem hasDerivAt_coreToHilbert_coreU2Flow (lam Δ : ℝ) (Φ : SpinBosonCore) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ coreToHilbert (coreU2Flow lam Δ s Φ))
      (-(Complex.I) • coreToHilbert (H2Core lam Δ (coreU2Flow lam Δ t Φ))) t := by
  have heq : (fun s : ℝ ↦ coreToHilbert (coreU2Flow lam Δ s Φ)) =
      fun s : ℝ ↦ evolH2 lam Δ s (coreToHilbert Φ) :=
    funext fun s ↦ (coreToHilbert_coreU2Flow lam Δ s Φ).trans rfl
  have hd := evolH2_coreToHilbert_hasDerivAt lam Δ t Φ
  have hcomm : evolH2 lam Δ t (coreToHilbert (H2Core lam Δ Φ)) =
      coreToHilbert (H2Core lam Δ (coreU2Flow lam Δ t Φ)) := by
    have hm : coreToHilbert Φ ∈ (H2Op lam Δ).domain :=
      (core_le_H2Op lam Δ).1 (coreToHilbert_mem_schwartzCore Φ)
    have hm2 : evolH2 lam Δ t (coreToHilbert Φ) ∈ (H2Op lam Δ).domain :=
      evolH2_mem_domain lam Δ t hm
    have h1 : H2Op lam Δ ⟨coreToHilbert Φ, hm⟩ = coreToHilbert (H2Core lam Δ Φ) := by
      rw [← (core_le_H2Op lam Δ).2 (x := ⟨coreToHilbert Φ, coreToHilbert_mem_schwartzCore Φ⟩)
        (y := ⟨coreToHilbert Φ, hm⟩) rfl, liftCorePMap_coreToHilbert]
    have h2 : H2Op lam Δ ⟨evolH2 lam Δ t (coreToHilbert Φ), hm2⟩ =
        coreToHilbert (H2Core lam Δ (coreU2Flow lam Δ t Φ)) := by
      have hsub : (⟨evolH2 lam Δ t (coreToHilbert Φ), hm2⟩ : (H2Op lam Δ).domain) =
          ⟨coreToHilbert (coreU2Flow lam Δ t Φ),
            (core_le_H2Op lam Δ).1 (coreToHilbert_mem_schwartzCore _)⟩ :=
        Subtype.ext (coreToHilbert_coreU2Flow lam Δ t Φ).symm
      rw [hsub, ← (core_le_H2Op lam Δ).2
        (x := ⟨coreToHilbert (coreU2Flow lam Δ t Φ), coreToHilbert_mem_schwartzCore _⟩)
        (y := ⟨coreToHilbert (coreU2Flow lam Δ t Φ),
          (core_le_H2Op lam Δ).1 (coreToHilbert_mem_schwartzCore _)⟩) rfl,
        liftCorePMap_coreToHilbert]
    rw [← h1, ← apply_evolH2 lam Δ t ⟨coreToHilbert Φ, hm⟩, h2]
  rw [← heq, hcomm] at hd
  exact hd

end Papers.arxiv_2301_02269
