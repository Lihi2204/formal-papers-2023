module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Deepak Bhoriya, Biswarup Biswas, Harish
   Kumar, Praveen Chandrashekhar, "Entropy Stable Discontinuous Galerkin Schemes for Two-Fluid
   Relativistic Plasma Flow Equations", arXiv:2310.09566, https://arxiv.org/abs/2310.09566v1, DOI:
   https://doi.org/10.1007/s10915-023-02387-z. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_09566.EntropyPair.Calculus

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Convex.Deriv
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Entropy Pairs, Convexity, and Source Orthogonality (`arXiv:2310.09566`)

Formalizes Subsection 2.2 (`subsec:entropy`), Proposition 1 (`prop:entropy`), Remark 1
(`\eqref{ent_inq}`), Remark 2 (`remark:ent_dot_source`, repaired per Erratum E2), and Section 3.1.1
entropy convexity and potentials of Bhoriya, Biswas, Kumar, and Chandrashekhar, *Entropy stable
discontinuous Galerkin schemes for two-fluid relativistic plasma flow equations*
(`main.tex`).

## Main declarations
- **Re-exports** (from `Papers.arxiv_2310_09566.EntropyPair.Calculus`): all fluid/Maxwell/plasma
  entropy definitions, `hasFDerivAt_*`/`fderiv_*`/`contDiffOn_*`, `isSystemEntropyPairOn_*`, and
  Tadmor potential identities `*_eq_fluxPotential`.
- **Convexity & `\gamma \in (1, 2]` sharpness**: `mem_admissibleFluidConsSet_iff_causal`,
  `convex_admissibleFluidConsSet`, `convex_admissiblePlasmaConsSet`,
  `fluidEntropyVarPrimCLM_dotProduct_fluidPrimToConsCLM`,
  `fluidEntropyVarPrimCLM_dotProduct_fluidPrimToConsCLM_pos`,
  `fluidEntropyVarPrimCLM_dotProduct_neg_gamma_three`, `fluidEntropyVar_dot_sub_pos`,
  `strictConvexOn_fluidEntropy`, `strictConvexOn_maxwellEntropy`, `strictConvexOn_plasmaEntropy`,
  `plasmaEntropyVar_dot_sub_pos`, `plasmaFluidEntropyVar_dot_sub_nonneg`,
  `isLaxConvexEntropyPairOn_fluidFluxX`, `isLaxConvexEntropyPairOn_fluidFluxY`,
  `isLaxConvexEntropyPairOn_plasmaFluxX`, `isLaxConvexEntropyPairOn_plasmaFluxY`.
- **Proposition 1, Remark 1, Remark 2 / E2, and witnesses**: `plasmaIon*` / `plasmaElectron*`
  (`SpecificEntropy_advection`, `EntropyWeighted_conservation`, `Entropy_conservation` in 1D/2D,
  `Entropy_satisfiesLaxEntropyIneqOn_of_smooth`), `dotProduct_fluidEntropyVar_fluidSource_eq_zero`,
  `dotProduct_maxwellEntropyVar_maxwellSource_eq`, `dotProduct_plasmaEntropyVar_plasmaSource_eq`,
  `dotProduct_plasmaFluidEntropyVar_plasmaSource_eq_zero`, `fluidEntropyPrim_sampleFluidPrim`,
  `fluidEntropyVarPrim_sampleFluidPrim`, `plasmaEntropy_samplePlasmaCons`,
  `sampleFluidCons_strict_monotonicity`, `exists_plasmaEntropyVar_dot_plasmaSource_ne_zero`,
  `propEntropy_nonvacuous_witness`, `samplePlasmaCons_satisfiesLaxEntropyIneqOn`.

## Source correspondence & errata
`main.tex`: Subsection 2.2 (434–486), Proposition 1 (451–469),
Remark 1 (472–480), Remark 2 (482–484), Section 3.1.1 (763–773, 922–938). Erratum E2:
`\mathcal{V}^\top\mathcal{S}=0` holds for fluid blocks `plasmaFluidEntropyVar`, while Maxwell and
total plasma equal `-\mathbf{E} \cdot \mathbf{j} + \chi \phi \rho_c`.
-/

@[expose] public section

namespace Papers.arxiv_2310_09566

open MeasureTheory NumericalAnalysis.SummationByParts
open scoped ContDiff Topology

/-! ### Domain convexity, strict convexity, and Lax convexity -/
section ConvexityAndStrictness

/-- Causal light-cone characterization of admissible fluid conservative states
for `\gamma \in (1, 2]`: `D > 0` and `\sqrt{D^2 + |\mathbf{M}|^2} < \mathcal{E}`. -/
theorem mem_admissibleFluidConsSet_iff_causal {γ : ℝ} (hγ : γ ∈ Set.Ioc 1 2) (U : Fin 5 → ℝ) :
    U ∈ admissibleFluidConsSet γ ↔
      0 < U 0 ∧ Real.sqrt (U 0 ^ 2 + U 1 ^ 2 + U 2 ^ 2 + U 3 ^ 2) < U 4 := by
  constructor
  · rintro ⟨W, hW, rfl⟩; rw [mem_admissibleFluidPrimSet] at hW
    refine ⟨fluidConsOfPrim_zero_pos γ hW, ?_⟩
    rw [← Real.sqrt_sq (fluidConsOfPrim_four_pos hγ.1 hW).le]
    exact Real.sqrt_lt_sqrt (by positivity) (fluidConsOfPrim_causal hγ hW)
  · rintro ⟨hD, hC⟩
    set D := U 0; set Msq := U 1 ^ 2 + U 2 ^ 2 + U 3 ^ 2; set E := U 4
    set k := fluidAdiabaticRatio γ; have hE_pos : 0 < E := (Real.sqrt_nonneg _).trans_lt hC
    have hsq := Real.sq_sqrt (show 0 ≤ U 0 ^ 2 + U 1 ^ 2 + U 2 ^ 2 + U 3 ^ 2 by positivity)
    have hcausal : D ^ 2 + Msq < E ^ 2 := by
      rw [show D ^ 2 + Msq = U 0 ^ 2 + U 1 ^ 2 + U 2 ^ 2 + U 3 ^ 2 from by dsimp [D, Msq]; ring]
      nlinarith [Real.sqrt_nonneg (U 0 ^ 2 + U 1 ^ 2 + U 2 ^ 2 + U 3 ^ 2)]
    have hk2 : 2 ≤ k := two_le_fluidAdiabaticRatio hγ
    let g : ℝ → ℝ := fun p ↦ (E + p) ^ 2 - Msq - D * Real.sqrt ((E + p) ^ 2 - Msq) - k * p * (E + p)
    have hg0 : 0 < g 0 := by
      have hEM : D ^ 2 < E ^ 2 - Msq := by linarith
      have hRsq := Real.sq_sqrt (show 0 ≤ E ^ 2 - Msq by nlinarith [sq_pos_of_pos hD])
      have hDR : D < Real.sqrt (E ^ 2 - Msq) := by nlinarith [Real.sqrt_nonneg (E ^ 2 - Msq)]
      simp only [g, add_zero, mul_zero, zero_mul, sub_zero]
      nlinarith [Real.sqrt_nonneg (E ^ 2 - Msq)]
    have hg1 : g (E + 1) < 0 := by
      have hpoly : (E + (E + 1)) ^ 2 - k * (E + 1) * (E + (E + 1)) < 0 := by nlinarith
      have hDR : 0 ≤ D * Real.sqrt ((E + (E + 1)) ^ 2 - Msq) :=
        mul_nonneg hD.le (Real.sqrt_nonneg _)
      have hM : 0 ≤ Msq := by positivity
      dsimp [g]; linarith
    have hg_cont : ContinuousOn g (Set.Icc 0 (E + 1)) :=
      Continuous.continuousOn (by dsimp [g]; fun_prop)
    have hzero : (0 : ℝ) ∈ Set.Icc ((-g) 0) ((-g) (E + 1)) := ⟨by simp; linarith, by simp; linarith⟩
    obtain ⟨p, hp_mem, hgp_neg⟩ :=
      intermediate_value_Icc (by linarith : (0 : ℝ) ≤ E + 1) hg_cont.neg hzero
    have hgp : g p = 0 := by simp only [Pi.neg_apply, neg_eq_zero] at hgp_neg; exact hgp_neg
    have hp_pos : 0 < p := lt_of_le_of_ne hp_mem.1 fun hp0 ↦ by subst hp0; linarith
    set q := E + p; have hq_pos : 0 < q := by linarith
    have hqM : D ^ 2 < q ^ 2 - Msq := by nlinarith [show E < q by linarith]
    have hqM_pos : 0 < q ^ 2 - Msq := lt_trans (sq_pos_of_pos hD) hqM
    set R := Real.sqrt (q ^ 2 - Msq); have hR_pos : 0 < R := Real.sqrt_pos.mpr hqM_pos
    have hRsq : R ^ 2 = q ^ 2 - Msq := Real.sq_sqrt hqM_pos.le
    let W : Fin 5 → ℝ := ![D * R / q, U 1 / q, U 2 / q, U 3 / q, p]
    have hvsq : fluidVelSq W = Msq / q ^ 2 := by
      rw [fluidVelSq_apply]; change (U 1 / q) ^ 2 + (U 2 / q) ^ 2 + (U 3 / q) ^ 2 = Msq / q ^ 2
      rw [show Msq = U 1 ^ 2 + U 2 ^ 2 + U 3 ^ 2 from rfl]; field_simp [hq_pos.ne']
    have hW_adm : AdmissibleFluidPrim W := by
      rw [admissibleFluidPrim_iff]; refine ⟨div_pos (mul_pos hD hR_pos) hq_pos, ?_, hp_pos⟩
      rw [hvsq, div_lt_one (sq_pos_of_pos hq_pos)]; linarith [sq_pos_of_pos hD]
    have h1v : 1 - fluidVelSq W = R ^ 2 / q ^ 2 := by rw [hvsq, hRsq]; field_simp [hq_pos.ne']
    have hΓ : lorentzFactor W = q / R := by
      rw [lorentzFactor_apply, h1v, Real.sqrt_div (sq_nonneg R), Real.sqrt_sq hR_pos.le,
        Real.sqrt_sq hq_pos.le, inv_div]
    have hq_eq : W 0 * fluidEnthalpy γ W * lorentzFactor W ^ 2 = q := by
      rw [rho_mul_fluidEnthalpy hW_adm.rho_pos.ne', hΓ, fluidAdiabaticRatio_apply]
      have hDR : D * R + γ / (γ - 1) * p * q = R ^ 2 := by
        have hDR0 : D * R + k * p * q = R ^ 2 := by dsimp [g] at hgp; linarith
        simpa only [k, fluidAdiabaticRatio_apply] using hDR0
      have hγ1 : γ - 1 ≠ 0 := (sub_pos.mpr hγ.1).ne'
      have hDR' : (D * R + γ / (γ - 1) * p * q) * (γ - 1) = R ^ 2 * (γ - 1) :=
        congrArg (· * (γ - 1)) hDR
      field_simp [hγ1] at hDR'; have hW0 : W 0 = D * R / q := rfl; have hW4 : W 4 = p := rfl
      rw [hW0, hW4]; field_simp [hq_pos.ne', hR_pos.ne', hγ1]; linear_combination hDR'
    refine ⟨W, (mem_admissibleFluidPrimSet W).mpr hW_adm, ?_⟩; ext i; fin_cases i
    · change fluidConsOfPrim γ W 0 = U 0; rw [fluidConsOfPrim_zero, hΓ]
      change (D * R / q) * (q / R) = D; field_simp [hq_pos.ne', hR_pos.ne']
    · change fluidConsOfPrim γ W 1 = U 1; rw [fluidConsOfPrim_one, hq_eq]
      change q * (U 1 / q) = U 1; field_simp [hq_pos.ne']
    · change fluidConsOfPrim γ W 2 = U 2; rw [fluidConsOfPrim_two, hq_eq]
      change q * (U 2 / q) = U 2; field_simp [hq_pos.ne']
    · change fluidConsOfPrim γ W 3 = U 3; rw [fluidConsOfPrim_three, hq_eq]
      change q * (U 3 / q) = U 3; field_simp [hq_pos.ne']
    · change fluidConsOfPrim γ W 4 = U 4; rw [fluidConsOfPrim_four, hq_eq]; change q - p = E; ring

/-- Convexity of the admissible fluid conservative domain `admissibleFluidConsSet γ`
for `\gamma \in (1, 2]`. -/
theorem convex_admissibleFluidConsSet {γ : ℝ} (hγ : γ ∈ Set.Ioc 1 2) :
    Convex ℝ (admissibleFluidConsSet γ) := by
  rw [convex_iff_add_mem]; intro U₁ hU₁ U₂ hU₂ a b ha hb hab
  rw [mem_admissibleFluidConsSet_iff_causal hγ] at hU₁ hU₂ ⊢
  have hpos : 0 < a * U₁ 0 + b * U₂ 0 := by
    rcases eq_or_lt_of_le ha with rfl | ha'
    · simp only [zero_add] at hab; subst hab; simp [hU₂.1]
    · exact add_pos_of_pos_of_nonneg (mul_pos ha' hU₁.1) (mul_nonneg hb hU₂.1.le)
  refine ⟨hpos, ?_⟩
  set n₁ := Real.sqrt (U₁ 0 ^ 2 + U₁ 1 ^ 2 + U₁ 2 ^ 2 + U₁ 3 ^ 2)
  set n₂ := Real.sqrt (U₂ 0 ^ 2 + U₂ 1 ^ 2 + U₂ 2 ^ 2 + U₂ 3 ^ 2)
  set dot := U₁ 0 * U₂ 0 + U₁ 1 * U₂ 1 + U₁ 2 * U₂ 2 + U₁ 3 * U₂ 3
  have hn1 : n₁ ^ 2 = U₁ 0 ^ 2 + U₁ 1 ^ 2 + U₁ 2 ^ 2 + U₁ 3 ^ 2 := Real.sq_sqrt (by positivity)
  have hn2 : n₂ ^ 2 = U₂ 0 ^ 2 + U₂ 1 ^ 2 + U₂ 2 ^ 2 + U₂ 3 ^ 2 := Real.sq_sqrt (by positivity)
  have hlag : 0 ≤ n₁ ^ 2 * n₂ ^ 2 - dot ^ 2 := by
    rw [hn1, hn2]; dsimp [dot]; nlinarith [
      sq_nonneg (U₁ 0 * U₂ 1 - U₁ 1 * U₂ 0), sq_nonneg (U₁ 0 * U₂ 2 - U₁ 2 * U₂ 0),
      sq_nonneg (U₁ 0 * U₂ 3 - U₁ 3 * U₂ 0), sq_nonneg (U₁ 1 * U₂ 2 - U₁ 2 * U₂ 1),
      sq_nonneg (U₁ 1 * U₂ 3 - U₁ 3 * U₂ 1), sq_nonneg (U₁ 2 * U₂ 3 - U₁ 3 * U₂ 2)]
  have hnn : 0 ≤ n₁ * n₂ := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hcs : dot ≤ n₁ * n₂ := by nlinarith
  have hexp : (a • U₁ + b • U₂) 0 ^ 2 + (a • U₁ + b • U₂) 1 ^ 2 +
      (a • U₁ + b • U₂) 2 ^ 2 + (a • U₁ + b • U₂) 3 ^ 2 =
      a ^ 2 * n₁ ^ 2 + 2 * a * b * dot + b ^ 2 * n₂ ^ 2 := by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; rw [hn1, hn2]; dsimp [dot]; ring
  have hnorm_le : Real.sqrt ((a • U₁ + b • U₂) 0 ^ 2 + (a • U₁ + b • U₂) 1 ^ 2 +
      (a • U₁ + b • U₂) 2 ^ 2 + (a • U₁ + b • U₂) 3 ^ 2) ≤ a * n₁ + b * n₂ := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ a * n₁ + b * n₂)]
    refine Real.sqrt_le_sqrt ?_; rw [hexp]; nlinarith [mul_nonneg ha hb, hcs]
  have hlt : a * n₁ + b * n₂ < (a • U₁ + b • U₂) 4 := by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rcases eq_or_lt_of_le ha with rfl | ha'
    · simp only [zero_add] at hab; subst hab; linarith [hU₂.2]
    · nlinarith [hU₁.2, hU₂.2]
  exact hnorm_le.trans_lt hlt

/-- Convexity of the 18-component admissible plasma domain `admissiblePlasmaConsSet γi γe`
for `\gamma_i, \gamma_e \in (1, 2]`. -/
theorem convex_admissiblePlasmaConsSet {γi γe : ℝ} (hγi : γi ∈ Set.Ioc 1 2)
    (hγe : γe ∈ Set.Ioc 1 2) : Convex ℝ (admissiblePlasmaConsSet γi γe) :=
  ((convex_admissibleFluidConsSet hγi).linear_preimage
    (fluidIonBlockCLM : (Fin 18 → ℝ) →ₗ[ℝ] (Fin 5 → ℝ))).inter
    ((convex_admissibleFluidConsSet hγe).linear_preimage
      (fluidElectronBlockCLM : (Fin 18 → ℝ) →ₗ[ℝ] (Fin 5 → ℝ)))

/-- Exact primitive-variable quadratic form identity `(∂\mathcal{V}_\alpha / ∂W)(dW) \cdot
(∂\mathbf{U}_\alpha / ∂W)(dW)` for `1 < \gamma`. -/
theorem fluidEntropyVarPrimCLM_dotProduct_fluidPrimToConsCLM {γ : ℝ} (hγ : 1 < γ)
    {W : Fin 5 → ℝ} (hW : AdmissibleFluidPrim W) (dW : Fin 5 → ℝ) :
    (fluidEntropyVarPrimCLM γ W dW) ⬝ᵥ (fluidPrimToConsCLM γ W dW) =
      lorentzFactor W * (dW 0 ^ 2 / W 0 + (W 0 / (γ - 1)) * (dW 0 / W 0 - dW 4 / W 4) ^ 2) +
        lorentzFactor W ^ 3 * (W 0 ^ 2 * fluidEnthalpy γ W / W 4) *
          (dW 1 ^ 2 + dW 2 ^ 2 + dW 3 ^ 2 +
            lorentzFactor W ^ 2 * (W 1 * dW 1 + W 2 * dW 2 + W 3 * dW 3) ^ 2) +
        2 * lorentzFactor W ^ 3 * (W 0 / W 4) * dW 4 * (W 1 * dW 1 + W 2 * dW 2 + W 3 * dW 3) := by
  rw [dotProduct, Fin.sum_univ_five]
  simp only [fluidEntropyVarPrimCLM_zero, fluidEntropyVarPrimCLM_one, fluidEntropyVarPrimCLM_two,
    fluidEntropyVarPrimCLM_three, fluidEntropyVarPrimCLM_four, fluidPrimToConsCLM_zero,
    fluidPrimToConsCLM_one, fluidPrimToConsCLM_two, fluidPrimToConsCLM_three,
    fluidPrimToConsCLM_four]
  have hρ := hW.rho_pos.ne'; have hp := hW.p_pos.ne'; have hγ1 := (sub_pos.mpr hγ).ne'
  have hΓ2 := one_sub_velSq_mul_lorentzFactor_sq hW; rw [fluidVelSq_apply] at hΓ2
  rw [show W 0 ^ 2 * fluidEnthalpy γ W / W 4 = W 0 * (W 0 * fluidEnthalpy γ W) / W 4 by ring,
    rho_mul_fluidEnthalpy hρ, fluidAdiabaticRatio_apply]
  set Γ := lorentzFactor W; set β := W 0 / W 4; set k := γ / (γ - 1)
  set vdv := W 1 * dW 1 + W 2 * dW 2 + W 3 * dW 3; set q := W 0 + k * W 4
  set dq := (dW 0 + k * dW 4) * Γ ^ 2 + 2 * q * Γ ^ 4 * vdv
  set ds := dW 4 / W 4 - γ * dW 0 / W 0; set dβ := dW 0 / W 4 - W 0 * dW 4 / W 4 ^ 2
  set dΓβ := Γ * dβ + β * Γ ^ 3 * vdv
  have htail : (dW 1 * Γ * β + W 1 * dΓβ) * (dq * W 1 + q * Γ ^ 2 * dW 1) +
      (dW 2 * Γ * β + W 2 * dΓβ) * (dq * W 2 + q * Γ ^ 2 * dW 2) +
      (dW 3 * Γ * β + W 3 * dΓβ) * (dq * W 3 + q * Γ ^ 2 * dW 3) + (-dΓβ) * (dq - dW 4) =
      dΓβ * (-(dW 0 + k * dW 4) - q * Γ ^ 2 * vdv + dW 4) +
        Γ * β * (dq * vdv + q * Γ ^ 2 * (dW 1 ^ 2 + dW 2 ^ 2 + dW 3 ^ 2)) := by
    linear_combination -(dΓβ * ((dW 0 + k * dW 4) + 2 * q * Γ ^ 2 * vdv)) * hΓ2
  have hhead : (-ds / (γ - 1) + dβ) * (dW 0 * Γ + W 0 * Γ ^ 3 * vdv) +
      dΓβ * (-(dW 0 + k * dW 4) - q * Γ ^ 2 * vdv + dW 4) +
      Γ * β * (dq * vdv + q * Γ ^ 2 * (dW 1 ^ 2 + dW 2 ^ 2 + dW 3 ^ 2)) =
      Γ * (dW 0 ^ 2 / W 0 + (W 0 / (γ - 1)) * (dW 0 / W 0 - dW 4 / W 4) ^ 2) +
        Γ ^ 3 * (W 0 * (W 0 + k * W 4) / W 4) *
          (dW 1 ^ 2 + dW 2 ^ 2 + dW 3 ^ 2 + Γ ^ 2 * vdv ^ 2) +
        2 * Γ ^ 3 * (W 0 / W 4) * dW 4 * vdv := by
    dsimp [ds, dβ, dΓβ, dq, q, β, k]; field_simp [hρ, hp, hγ1]; ring
  linarith

private lemma sum6_nonneg_eq_zero {a b c d e f : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hd : 0 ≤ d) (he : 0 ≤ e) (hf : 0 ≤ f) (h : ¬ 0 < a + b + c + d + e + f) :
    a = 0 ∧ b = 0 ∧ d = 0 := ⟨by linarith, by linarith, by linarith⟩

/-- Strict positive definiteness of `(∂\mathcal{V}_\alpha / ∂W)(dW) \cdot (∂\mathbf{U}_\alpha / ∂W)`
for `\gamma \in (1, 2]` and `dW ≠ 0`. -/
theorem fluidEntropyVarPrimCLM_dotProduct_fluidPrimToConsCLM_pos {γ : ℝ} (hγ : γ ∈ Set.Ioc 1 2)
    {W : Fin 5 → ℝ} (hW : AdmissibleFluidPrim W) {dW : Fin 5 → ℝ} (hdW : dW ≠ 0) :
    0 < (fluidEntropyVarPrimCLM γ W dW) ⬝ᵥ (fluidPrimToConsCLM γ W dW) := by
  rw [fluidEntropyVarPrimCLM_dotProduct_fluidPrimToConsCLM hγ.1 hW dW,
    show W 0 ^ 2 * fluidEnthalpy γ W / W 4 = W 0 * (W 0 * fluidEnthalpy γ W) / W 4 by ring,
    rho_mul_fluidEnthalpy hW.rho_pos.ne', fluidAdiabaticRatio_apply]
  set Γ := lorentzFactor W; set ρ := W 0; set p := W 4
  set x := dW 0 / ρ; set y := dW 4 / p; set u := W 1 * dW 1 + W 2 * dW 2 + W 3 * dW 3
  set v2 := dW 1 ^ 2 + dW 2 ^ 2 + dW 3 ^ 2
  have hΓ := lorentzFactor_pos hW; have hρ : ρ ≠ 0 := hW.rho_pos.ne'
  have hp : p ≠ 0 := hW.p_pos.ne'; have hγ1 := sub_pos.mpr hγ.1
  have hk2 : 0 ≤ γ / (γ - 1) - 2 := by rw [sub_nonneg, le_div_iff₀ hγ1]; linarith [hγ.2]
  have hγ_inv : 0 ≤ (γ - 1)⁻¹ - 1 := by
    rw [sub_nonneg, le_inv_comm₀ zero_lt_one hγ1]; linarith [hγ.2]
  have hid : Γ * (dW 0 ^ 2 / ρ + (ρ / (γ - 1)) * (x - y) ^ 2) +
        Γ ^ 3 * (ρ * (ρ + γ / (γ - 1) * p) / p) * (v2 + Γ ^ 2 * u ^ 2) +
        2 * Γ ^ 3 * (ρ / p) * dW 4 * u =
      (1 / 2) * Γ * ρ * (2 * x - y) ^ 2 + (1 / 2) * Γ * ρ * (y + 2 * Γ ^ 2 * u) ^ 2 +
        Γ ^ 3 * (ρ ^ 2 / p) * (v2 + Γ ^ 2 * u ^ 2) + 2 * Γ ^ 3 * ρ * v2 +
        Γ * ρ * ((γ - 1)⁻¹ - 1) * (x - y) ^ 2 +
        Γ ^ 3 * (γ / (γ - 1) - 2) * ρ * (v2 + Γ ^ 2 * u ^ 2) := by
    dsimp [x, y]; field_simp [hρ, hp, hγ1.ne']; ring
  rw [hid]
  have hρ_pos : 0 < ρ := hW.rho_pos; have hp_pos : 0 < p := hW.p_pos; by_contra hle
  obtain ⟨ht1, ht2, ht4⟩ := sum6_nonneg_eq_zero (by positivity) (by positivity)
    (by positivity) (by positivity) (by positivity) (by positivity) hle
  have hv2 : v2 = 0 := (mul_eq_zero.mp ht4).resolve_left (by positivity)
  have hdv : dW 1 = 0 ∧ dW 2 = 0 ∧ dW 3 = 0 := by
    have hsq0 : ∀ a : ℝ, a ^ 2 ≤ v2 → a = 0 := fun a ha ↦
      sq_eq_zero_iff.mp (le_antisymm (ha.trans_eq hv2) (sq_nonneg _))
    refine ⟨hsq0 _ ?_, hsq0 _ ?_, hsq0 _ ?_⟩ <;> dsimp [v2] <;>
      linarith only [sq_nonneg (dW 1), sq_nonneg (dW 2), sq_nonneg (dW 3)]
  rcases hdv with ⟨hd1, hd2, hd3⟩
  have hu : u = 0 := by simp [u, hd1, hd2, hd3]
  have hy_eq : y + 2 * Γ ^ 2 * u = 0 :=
    sq_eq_zero_iff.mp ((mul_eq_zero.mp ht2).resolve_left (by positivity))
  have hy0 : y = 0 := by rw [hu, mul_zero, add_zero] at hy_eq; exact hy_eq
  have hd4 : dW 4 = 0 := (div_eq_zero_iff.mp hy0).resolve_right hp
  have hx_eq : 2 * x - y = 0 :=
    sq_eq_zero_iff.mp ((mul_eq_zero.mp ht1).resolve_left (by positivity))
  have hx0 : x = 0 := by rw [hy0, sub_zero] at hx_eq; linarith only [hx_eq]
  have hd0 : dW 0 = 0 := (div_eq_zero_iff.mp hx0).resolve_right hρ
  exact hdW (by ext i; fin_cases i <;> assumption)

/-- Upper-boundary sharpness of `\gamma \in (1, 2]`: while `\gamma = 2` still lies in
`Set.Ioc 1 2` (so positive definiteness and strict convexity hold at `\gamma = 2`), for
`\gamma = 3 > 2` the primitive-variable quadratic form
`(∂\mathcal{V} / ∂W)(dW) \cdot (∂\mathbf{U} / ∂W)(dW)` takes negative value `-15 / 256` at
an admissible state `W` and perturbation `dW ≠ 0`. -/
theorem fluidEntropyVarPrimCLM_dotProduct_neg_gamma_three :
    let W : Fin 5 → ℝ := ![1, 4 / 5, 0, 0, 100]
    let dW : Fin 5 → ℝ := ![1 / 2, -9 / 40, 0, 0, 100]
    AdmissibleFluidPrim W ∧ dW ≠ 0 ∧
      (fluidEntropyVarPrimCLM 3 W dW) ⬝ᵥ (fluidPrimToConsCLM 3 W dW) < 0 := by
  intro W dW
  have hW : AdmissibleFluidPrim W := by rw [admissibleFluidPrim_iff, fluidVelSq_apply]; norm_num [W]
  have hdW : dW ≠ 0 := fun h ↦ by
    have h0 := congrFun h 0; norm_num [dW] at h0
  have hΓ : lorentzFactor W = 5 / 3 := by
    rw [lorentzFactor_apply, fluidVelSq_apply]
    have hsq : (1 : ℝ) - (W 1 ^ 2 + W 2 ^ 2 + W 3 ^ 2) = (3 / 5 : ℝ) ^ 2 := by norm_num [W]
    rw [hsq, Real.sqrt_sq (by norm_num)]; norm_num
  refine ⟨hW, hdW, ?_⟩
  rw [fluidEntropyVarPrimCLM_dotProduct_fluidPrimToConsCLM (by norm_num : (1 : ℝ) < 3) hW dW,
    fluidEnthalpy_apply, fluidAdiabaticRatio_apply, hΓ]
  norm_num [W, dW]

private lemma hasDerivAt_seg {m : ℕ} (x y : Fin m → ℝ) (t : ℝ) :
    HasDerivAt (fun τ : ℝ ↦ (1 - τ) • x + τ • y) (y - x) t := by
  have hseg : (fun τ : ℝ ↦ (1 - τ) • x + τ • y) = fun τ ↦ x + τ • (y - x) := by
    ext τ i; simp; ring
  rw [hseg]; exact (((hasDerivAt_id t).smul_const (y - x)).const_add x).congr_deriv (by simp)

/-- Strict monotonicity `(V₂ - V₁) \cdot (U₂ - U₁) > 0` of `fluidEntropyVar γ` on
`admissibleFluidConsSet γ` for `\gamma \in (1, 2]`. -/
theorem fluidEntropyVar_dot_sub_pos {γ : ℝ} (hγ : γ ∈ Set.Ioc 1 2) {U₁ U₂ : Fin 5 → ℝ}
    (hU₁ : U₁ ∈ admissibleFluidConsSet γ) (hU₂ : U₂ ∈ admissibleFluidConsSet γ) (hne : U₁ ≠ U₂) :
    0 < (fluidEntropyVar γ U₂ - fluidEntropyVar γ U₁) ⬝ᵥ (U₂ - U₁) := by
  let σ : ℝ → Fin 5 → ℝ := fun t ↦ (1 - t) • U₁ + t • U₂
  have hconv := convex_admissibleFluidConsSet hγ
  have hσ_mem : ∀ t ∈ Set.Icc (0 : ℝ) 1, σ t ∈ admissibleFluidConsSet γ := fun t ht ↦
    convex_iff_add_mem.mp hconv hU₁ hU₂ (by linarith [ht.2]) ht.1 (by ring)
  let g : ℝ → ℝ := fun t ↦ fluidEntropyVar γ (σ t) ⬝ᵥ (U₂ - U₁)
  let g' : ℝ → ℝ := fun t ↦ fderiv ℝ (fluidEntropyVar γ) (σ t) (U₂ - U₁) ⬝ᵥ (U₂ - U₁)
  have hf : (⇑(dotProductCLM (U₂ - U₁)) ∘ fluidEntropyVar γ) ∘ σ = g := by
    ext τ; simp [g, dotProduct_comm]
  have hg_cont : ContinuousOn g (Set.Icc 0 1) := fun t ht ↦ by
    have h1 := ((dotProductCLM (U₂ - U₁)).hasFDerivAt.comp (σ t)
      (hasStrictFDerivAt_fluidEntropyVar hγ (hσ_mem t ht)).hasFDerivAt |>.comp_hasDerivAt t
      (hasDerivAt_seg U₁ U₂ t)).continuousAt.continuousWithinAt (s := Set.Icc 0 1)
    rw [hf] at h1; exact h1
  have hg_deriv : ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt g (g' t) t := fun t ht ↦ by
    have hV := hasStrictFDerivAt_fluidEntropyVar hγ (hσ_mem t (Set.Ioo_subset_Icc_self ht))
    have h1 := ((dotProductCLM (U₂ - U₁)).hasFDerivAt.comp (σ t) hV.hasFDerivAt).comp_hasDerivAt t
      (hasDerivAt_seg U₁ U₂ t)
    rw [hf] at h1; refine h1.congr_deriv ?_
    simp only [g', ContinuousLinearMap.comp_apply, dotProductCLM_apply, hV.hasFDerivAt.fderiv]
    rw [dotProduct_comm]
  obtain ⟨c, hc, hc_eq⟩ := exists_hasDerivAt_eq_slope g g' zero_lt_one hg_cont hg_deriv
  set U := σ c; set W := fluidPrimOfCons γ U
  have hU_mem : U ∈ admissibleFluidConsSet γ := hσ_mem c (Set.Ioo_subset_Icc_self hc)
  have hW : AdmissibleFluidPrim W := admissibleFluidPrim_fluidPrimOfCons hU_mem
  set dW := (fluidPrimToConsCLE γ hγ W hW).symm (U₂ - U₁)
  have hdW_ne : dW ≠ 0 := fun h0 ↦ hne (sub_eq_zero.mp (by
    have := congrArg (fluidPrimToConsCLE γ hγ W hW) h0; simpa [dW] using this)).symm
  have hdU : fluidPrimToConsCLM γ W dW = U₂ - U₁ :=
    (fluidPrimToConsCLE γ hγ W hW).apply_symm_apply (U₂ - U₁)
  have hg'c : g' c = (fluidEntropyVarPrimCLM γ W dW) ⬝ᵥ (fluidPrimToConsCLM γ W dW) := by
    dsimp [g']; rw [(hasStrictFDerivAt_fluidEntropyVar hγ hU_mem).hasFDerivAt.fderiv]
    simp only [ContinuousLinearMap.comp_apply, hdU]; rfl
  have hsub1 : g 1 - g 0 = (fluidEntropyVar γ U₂ - fluidEntropyVar γ U₁) ⬝ᵥ (U₂ - U₁) := by
    simp [g, σ, sub_dotProduct]; ring
  rw [sub_zero, div_one, hsub1, hg'c] at hc_eq
  linarith [fluidEntropyVarPrimCLM_dotProduct_fluidPrimToConsCLM_pos hγ hW hdW_ne]

private lemma strictConvexOn_of_dotProduct_grad_pos {m : ℕ} {Ω : Set (Fin m → ℝ)}
    (hΩ : Convex ℝ Ω) {f : (Fin m → ℝ) → ℝ} {V : (Fin m → ℝ) → (Fin m → ℝ)}
    (hf : ∀ U ∈ Ω, HasFDerivAt f (dotProductCLM (V U)) U)
    (hmono : ∀ U₁ ∈ Ω, ∀ U₂ ∈ Ω, U₁ ≠ U₂ → 0 < (V U₂ - V U₁) ⬝ᵥ (U₂ - U₁)) :
    StrictConvexOn ℝ Ω f := by
  refine ⟨hΩ, fun x hx y hy hxy a b ha hb hab ↦ ?_⟩
  let σ : ℝ → Fin m → ℝ := fun t ↦ (1 - t) • x + t • y
  have hσ_mem : ∀ t ∈ Set.Icc (0 : ℝ) 1, σ t ∈ Ω := fun t ht ↦
    convex_iff_add_mem.mp hΩ hx hy (by linarith [ht.2]) ht.1 (by ring)
  let φ : ℝ → ℝ := fun t ↦ f (σ t)
  have hφ : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt φ (V (σ t) ⬝ᵥ (y - x)) t := fun t ht ↦
    (hf (σ t) (hσ_mem t ht)).comp_hasDerivAt t (hasDerivAt_seg x y t)
  have hφ_cont : ContinuousOn φ (Set.Icc 0 1) := fun t ht ↦
    (hφ t ht).continuousAt.continuousWithinAt
  have hφ'_mono : StrictMonoOn (deriv φ) (interior (Set.Icc (0 : ℝ) 1)) := by
    rw [interior_Icc]; intro t₁ ht₁ t₂ ht₂ ht
    rw [(hφ t₁ (Set.Ioo_subset_Icc_self ht₁)).deriv, (hφ t₂ (Set.Ioo_subset_Icc_self ht₂)).deriv]
    have hdiff : σ t₂ - σ t₁ = (t₂ - t₁) • (y - x) := by ext i; simp [σ]; ring
    have hne : σ t₁ ≠ σ t₂ := fun heq ↦ hxy <| sub_eq_zero.mp ((smul_eq_zero.mp
      (by rw [← hdiff, heq, sub_self])).resolve_left (sub_ne_zero.mpr ht.ne')) |>.symm
    have hpos := hmono _ (hσ_mem t₁ (Set.Ioo_subset_Icc_self ht₁)) _
      (hσ_mem t₂ (Set.Ioo_subset_Icc_self ht₂)) hne
    rw [hdiff, dotProduct_smul, smul_eq_mul, sub_dotProduct] at hpos; nlinarith [sub_pos.mpr ht]
  have hlt := (StrictMonoOn.strictConvexOn_of_deriv (convex_Icc (0 : ℝ) 1) hφ_cont hφ'_mono).2
    (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one) zero_ne_one ha hb hab
  convert hlt using 1
  · simp only [φ, σ, smul_eq_mul, mul_one, mul_zero, zero_add]
    rw [show (1 : ℝ) - b = a by linarith]
  · simp [φ, σ]

/-- Strict convexity of `fluidEntropy γ` on `admissibleFluidConsSet γ` for `\gamma \in (1, 2]`. -/
theorem strictConvexOn_fluidEntropy {γ : ℝ} (hγ : γ ∈ Set.Ioc 1 2) :
    StrictConvexOn ℝ (admissibleFluidConsSet γ) (fluidEntropy γ) :=
  strictConvexOn_of_dotProduct_grad_pos (convex_admissibleFluidConsSet hγ)
    (fun _ hU ↦ hasFDerivAt_fluidEntropy hγ hU)
    (fun _ h₁ _ h₂ hne ↦ fluidEntropyVar_dot_sub_pos hγ h₁ h₂ hne)

/-- Global strict convexity of `maxwellEntropy` on `Fin 8 → ℝ`. -/
theorem strictConvexOn_maxwellEntropy : StrictConvexOn ℝ Set.univ maxwellEntropy :=
  strictConvexOn_of_dotProduct_grad_pos convex_univ
    (fun Um _ ↦ hasFDerivAt_maxwellEntropy Um) fun U₁ _ U₂ _ hne ↦ by
      rw [maxwellEntropyVar_def]; dsimp only; rw [dotProduct]
      obtain ⟨i, hi⟩ := Function.ne_iff.mp (sub_ne_zero.mpr hne.symm)
      exact Finset.sum_pos' (fun j _ ↦ mul_self_nonneg (U₂ j - U₁ j))
        ⟨i, Finset.mem_univ i, mul_self_pos.mpr hi⟩

private lemma fluidEntropyVar_dot_sub_nonneg {γ : ℝ} (hγ : γ ∈ Set.Ioc 1 2) {U₁ U₂ : Fin 5 → ℝ}
    (hU₁ : U₁ ∈ admissibleFluidConsSet γ) (hU₂ : U₂ ∈ admissibleFluidConsSet γ) :
    0 ≤ (fluidEntropyVar γ U₂ - fluidEntropyVar γ U₁) ⬝ᵥ (U₂ - U₁) :=
  if h : U₁ = U₂ then by simp [h] else (fluidEntropyVar_dot_sub_pos hγ hU₁ hU₂ h).le

/-- Strict monotonicity `(\mathcal{V}(U₂) - \mathcal{V}(U₁)) \cdot (U₂ - U₁) > 0`
of `plasmaEntropyVar γi γe` on `admissiblePlasmaConsSet γi γe`. -/
theorem plasmaEntropyVar_dot_sub_pos {γi γe : ℝ} (hγi : γi ∈ Set.Ioc 1 2)
    (hγe : γe ∈ Set.Ioc 1 2) {U₁ U₂ : Fin 18 → ℝ}
    (hU₁ : U₁ ∈ admissiblePlasmaConsSet γi γe) (hU₂ : U₂ ∈ admissiblePlasmaConsSet γi γe)
    (hne : U₁ ≠ U₂) :
    0 < (plasmaEntropyVar γi γe U₂ - plasmaEntropyVar γi γe U₁) ⬝ᵥ (U₂ - U₁) := by
  have hsub : U₂ - U₁ = fin18OfBlocks (fluidIonBlock (U₂ - U₁))
      (fluidElectronBlock (U₂ - U₁)) (maxwellBlock (U₂ - U₁)) := (fin18OfBlocks_blocks _).symm
  rw [plasmaEntropyVar_def]; dsimp only; rw [fin18OfBlocks_sub]; conv_rhs => rhs; rw [hsub]
  rw [fin18OfBlocks_dotProduct]
  change 0 < (fluidEntropyVar γi (fluidIonBlock U₂) - fluidEntropyVar γi (fluidIonBlock U₁)) ⬝ᵥ
        (fluidIonBlock U₂ - fluidIonBlock U₁) +
      (fluidEntropyVar γe (fluidElectronBlock U₂) - fluidEntropyVar γe (fluidElectronBlock U₁)) ⬝ᵥ
        (fluidElectronBlock U₂ - fluidElectronBlock U₁) +
      (maxwellEntropyVar (maxwellBlock U₂) - maxwellEntropyVar (maxwellBlock U₁)) ⬝ᵥ
        (maxwellBlock U₂ - maxwellBlock U₁)
  have hi_nn := fluidEntropyVar_dot_sub_nonneg hγi hU₁.1 hU₂.1
  have he_nn := fluidEntropyVar_dot_sub_nonneg hγe hU₁.2 hU₂.2
  have hm_nn : 0 ≤ (maxwellEntropyVar (maxwellBlock U₂) - maxwellEntropyVar (maxwellBlock U₁)) ⬝ᵥ
      (maxwellBlock U₂ - maxwellBlock U₁) := by
    rw [maxwellEntropyVar_def]; exact Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _
  by_cases hi : fluidIonBlock U₁ = fluidIonBlock U₂
  · by_cases he : fluidElectronBlock U₁ = fluidElectronBlock U₂
    · have hm : maxwellBlock U₁ ≠ maxwellBlock U₂ := fun hm ↦ hne (by
        rw [← fin18OfBlocks_blocks U₁, ← fin18OfBlocks_blocks U₂, hi, he, hm])
      have hm_pos : 0 < (maxwellEntropyVar (maxwellBlock U₂) -
          maxwellEntropyVar (maxwellBlock U₁)) ⬝ᵥ (maxwellBlock U₂ - maxwellBlock U₁) := by
        rw [maxwellEntropyVar_def]; obtain ⟨k, hk⟩ := Function.ne_iff.mp (sub_ne_zero.mpr hm.symm)
        exact Finset.sum_pos' (fun i _ ↦ mul_self_nonneg _)
          ⟨k, Finset.mem_univ k, mul_self_pos.mpr hk⟩
      linarith
    · linarith [fluidEntropyVar_dot_sub_pos hγe hU₁.2 hU₂.2 he]
  · linarith [fluidEntropyVar_dot_sub_pos hγi hU₁.1 hU₂.1 hi]

/-- Strict convexity of `plasmaEntropy γi γe` on `admissiblePlasmaConsSet γi γe`
for `\gamma_i, \gamma_e \in (1, 2]`. -/
theorem strictConvexOn_plasmaEntropy {γi γe : ℝ} (hγi : γi ∈ Set.Ioc 1 2)
    (hγe : γe ∈ Set.Ioc 1 2) :
    StrictConvexOn ℝ (admissiblePlasmaConsSet γi γe) (plasmaEntropy γi γe) :=
  strictConvexOn_of_dotProduct_grad_pos (convex_admissiblePlasmaConsSet hγi hγe)
    (fun _ hU ↦ hasFDerivAt_plasmaEntropy hγi hγe hU)
    (fun _ h₁ _ h₂ hne ↦ plasmaEntropyVar_dot_sub_pos hγi hγe h₁ h₂ hne)

/-- Monotonicity `(\mathcal{V}_f(U₂) - \mathcal{V}_f(U₁)) \cdot (U₂ - U₁) ≥ 0`
of `plasmaFluidEntropyVar γi γe` on `admissiblePlasmaConsSet γi γe`. -/
theorem plasmaFluidEntropyVar_dot_sub_nonneg {γi γe : ℝ} (hγi : γi ∈ Set.Ioc 1 2)
    (hγe : γe ∈ Set.Ioc 1 2) {U₁ U₂ : Fin 18 → ℝ}
    (hU₁ : U₁ ∈ admissiblePlasmaConsSet γi γe) (hU₂ : U₂ ∈ admissiblePlasmaConsSet γi γe) :
    0 ≤ (plasmaFluidEntropyVar γi γe U₂ - plasmaFluidEntropyVar γi γe U₁) ⬝ᵥ (U₂ - U₁) := by
  have hsub : U₂ - U₁ = fin18OfBlocks (fluidIonBlock (U₂ - U₁))
      (fluidElectronBlock (U₂ - U₁)) (maxwellBlock (U₂ - U₁)) := (fin18OfBlocks_blocks _).symm
  rw [plasmaFluidEntropyVar_def]; dsimp only; rw [fin18OfBlocks_sub]; conv_rhs => rhs; rw [hsub]
  rw [fin18OfBlocks_dotProduct, sub_zero, zero_dotProduct, add_zero]
  exact add_nonneg (fluidEntropyVar_dot_sub_nonneg hγi hU₁.1 hU₂.1)
    (fluidEntropyVar_dot_sub_nonneg hγe hU₁.2 hU₂.2)

private lemma fluidEntropy_hessian_nonneg {γ : ℝ} (hγ : γ ∈ Set.Ioc 1 2) {U : Fin 5 → ℝ}
    (hU : U ∈ admissibleFluidConsSet γ) (v : Fin 5 → ℝ) :
    0 ≤ fderiv ℝ (fderiv ℝ (fluidEntropy γ)) U v v := by
  rw [fderiv_fderiv_fluidEntropy_eq hγ hU v]
  set W := fluidPrimOfCons γ U; have hW := admissibleFluidPrim_fluidPrimOfCons hU
  set dW := (fluidPrimToConsCLE γ hγ W hW).symm v
  have hv : v = fluidPrimToConsCLM γ W dW :=
    ((fluidPrimToConsCLE γ hγ W hW).apply_symm_apply v).symm
  conv_rhs => rhs; rw [hv]
  by_cases hdW0 : dW = 0
  · simp [hdW0]
  · exact (fluidEntropyVarPrimCLM_dotProduct_fluidPrimToConsCLM_pos hγ hW hdW0).le

/-- Convex `C^2` Lax entropy pair property for fluid `x`-flux on `admissibleFluidConsSet γ`. -/
theorem isLaxConvexEntropyPairOn_fluidFluxX {γ : ℝ} (hγ : γ ∈ Set.Ioc 1 2) :
    IsLaxConvexEntropyPairOn (admissibleFluidConsSet γ) (fluidFluxX γ)
      (fluidEntropy γ) (fluidEntropyFluxX γ) :=
  ⟨isOpen_admissibleFluidConsSet hγ, (contDiffOn_fluidEntropy hγ).of_le (by simp),
    (contDiffOn_fluidEntropyFluxX hγ).of_le (by simp),
    isSystemEntropyPairOn_fluidFluxX hγ, fun _ hU v ↦ fluidEntropy_hessian_nonneg hγ hU v⟩

/-- Convex `C^2` Lax entropy pair property for fluid `y`-flux on `admissibleFluidConsSet γ`. -/
theorem isLaxConvexEntropyPairOn_fluidFluxY {γ : ℝ} (hγ : γ ∈ Set.Ioc 1 2) :
    IsLaxConvexEntropyPairOn (admissibleFluidConsSet γ) (fluidFluxY γ)
      (fluidEntropy γ) (fluidEntropyFluxY γ) :=
  ⟨isOpen_admissibleFluidConsSet hγ, (contDiffOn_fluidEntropy hγ).of_le (by simp),
    (contDiffOn_fluidEntropyFluxY hγ).of_le (by simp),
    isSystemEntropyPairOn_fluidFluxY hγ, fun _ hU v ↦ fluidEntropy_hessian_nonneg hγ hU v⟩

private lemma plasmaEntropy_hessian_nonneg {γi γe : ℝ} (hγi : γi ∈ Set.Ioc 1 2)
    (hγe : γe ∈ Set.Ioc 1 2) {U : Fin 18 → ℝ} (hU : U ∈ admissiblePlasmaConsSet γi γe)
    (v : Fin 18 → ℝ) : 0 ≤ fderiv ℝ (fderiv ℝ (plasmaEntropy γi γe)) U v v := by
  have hev : fderiv ℝ (plasmaEntropy γi γe) =ᶠ[𝓝 U]
      fun y ↦ dotProductCLM (plasmaEntropyVar γi γe y) := by
    filter_upwards [(isOpen_admissiblePlasmaConsSet hγi hγe).mem_nhds hU] with y hy
    exact (hasFDerivAt_plasmaEntropy hγi hγe hy).fderiv
  have hdV := hasFDerivAt_fin18OfBlocks
    ((hasStrictFDerivAt_fluidEntropyVar hγi hU.1).hasFDerivAt.comp U fluidIonBlockCLM.hasFDerivAt)
    ((hasStrictFDerivAt_fluidEntropyVar hγe hU.2).hasFDerivAt.comp U
      fluidElectronBlockCLM.hasFDerivAt)
    (maxwellBlockCLM.hasFDerivAt (x := U))
  have hd2 := ((dotProductCLMCLM.hasFDerivAt (x := plasmaEntropyVar γi γe U)).comp U
    hdV).congr_of_eventuallyEq hev
  rw [hd2.fderiv]
  simp only [ContinuousLinearMap.comp_apply, dotProductCLMCLM_apply,
    LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk]
  have hv : v = fin18OfBlocks (fluidIonBlock v) (fluidElectronBlock v) (maxwellBlock v) :=
    (fin18OfBlocks_blocks v).symm
  conv_rhs => rhs; rw [hv]
  rw [fin18OfBlocks_dotProduct]
  have hi_nn := fluidEntropy_hessian_nonneg hγi hU.1 (fluidIonBlock v)
  have he_nn := fluidEntropy_hessian_nonneg hγe hU.2 (fluidElectronBlock v)
  rw [fderiv_fderiv_fluidEntropy_eq hγi hU.1] at hi_nn
  rw [fderiv_fderiv_fluidEntropy_eq hγe hU.2] at he_nn
  exact add_nonneg (add_nonneg hi_nn he_nn) (Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _)

/-- Convex `C^2` Lax entropy pair property for `plasmaFluxX` on `admissiblePlasmaConsSet`. -/
theorem isLaxConvexEntropyPairOn_plasmaFluxX {γi γe : ℝ} (hγi : γi ∈ Set.Ioc 1 2)
    (hγe : γe ∈ Set.Ioc 1 2) (χ κ : ℝ) :
    IsLaxConvexEntropyPairOn (admissiblePlasmaConsSet γi γe) (plasmaFluxX γi γe χ κ)
      (plasmaEntropy γi γe) (plasmaEntropyFluxX γi γe χ κ) :=
  ⟨isOpen_admissiblePlasmaConsSet hγi hγe, (contDiffOn_plasmaEntropy hγi hγe).of_le (by simp),
    (contDiffOn_plasmaEntropyFluxX hγi hγe χ κ).of_le (by simp),
    isSystemEntropyPairOn_plasmaFluxX hγi hγe χ κ,
    fun _ hU v ↦ plasmaEntropy_hessian_nonneg hγi hγe hU v⟩

/-- Convex `C^2` Lax entropy pair property for `plasmaFluxY` on `admissiblePlasmaConsSet`. -/
theorem isLaxConvexEntropyPairOn_plasmaFluxY {γi γe : ℝ} (hγi : γi ∈ Set.Ioc 1 2)
    (hγe : γe ∈ Set.Ioc 1 2) (χ κ : ℝ) :
    IsLaxConvexEntropyPairOn (admissiblePlasmaConsSet γi γe) (plasmaFluxY γi γe χ κ)
      (plasmaEntropy γi γe) (plasmaEntropyFluxY γi γe χ κ) :=
  ⟨isOpen_admissiblePlasmaConsSet hγi hγe, (contDiffOn_plasmaEntropy hγi hγe).of_le (by simp),
    (contDiffOn_plasmaEntropyFluxY hγi hγe χ κ).of_le (by simp),
    isSystemEntropyPairOn_plasmaFluxY hγi hγe χ κ,
    fun _ hU v ↦ plasmaEntropy_hessian_nonneg hγi hγe hU v⟩

end ConvexityAndStrictness

/-! ### Source orthogonality (`Remark 2`, repaired per Erratum E2) -/
section SourceOrthogonality

private lemma dotProduct_fluidEntropyVarPrim_fluidSourcePrim_eq_zero (γ r : ℝ)
    (W : Fin 5 → ℝ) (Um : Fin 8 → ℝ) :
    fluidEntropyVarPrim γ W ⬝ᵥ fluidSourcePrim r W Um = 0 := by
  rw [dotProduct, Fin.sum_univ_five]
  simp only [fluidEntropyVarPrim_zero, fluidEntropyVarPrim_one, fluidEntropyVarPrim_two,
    fluidEntropyVarPrim_three, fluidEntropyVarPrim_four, fluidSourcePrim_zero, fluidSourcePrim_one,
    fluidSourcePrim_two, fluidSourcePrim_three, fluidSourcePrim_four]; ring

/-- Every fluid entropy variable vector annihilates the fluid Lorentz-force source term:
`\mathcal{V}_\alpha \cdot \mathcal{S}_\alpha = 0`. -/
theorem dotProduct_fluidEntropyVar_fluidSource_eq_zero (γ r : ℝ) (U : Fin 5 → ℝ) (Um : Fin 8 → ℝ) :
    fluidEntropyVar γ U ⬝ᵥ fluidSource γ r U Um = 0 := by
  rw [fluidEntropyVar_def, fluidSource_def]
  exact dotProduct_fluidEntropyVarPrim_fluidSourcePrim_eq_zero γ r _ Um

/-- Exact Maxwell entropy-source pairing:
`\mathcal{V}_m \cdot \mathcal{S}_m = -\mathbf{E} \cdot \mathbf{j} + \chi \phi \rho_c`,
identifying the nonzero Joule-heating and GLM-cleaning contribution (Erratum E2). -/
theorem dotProduct_maxwellEntropyVar_maxwellSource_eq (γi γe ri re χ : ℝ)
    (Ui Ue : Fin 5 → ℝ) (Um : Fin 8 → ℝ) :
    maxwellEntropyVar Um ⬝ᵥ maxwellSource γi γe ri re χ Ui Ue =
      -(Um 3 * currentDensity ri re (fluidPrimOfCons γi Ui) (fluidPrimOfCons γe Ue) 0 +
        Um 4 * currentDensity ri re (fluidPrimOfCons γi Ui) (fluidPrimOfCons γe Ue) 1 +
        Um 5 * currentDensity ri re (fluidPrimOfCons γi Ui) (fluidPrimOfCons γe Ue) 2) +
        χ * Um 6 * chargeDensity ri re (fluidPrimOfCons γi Ui) (fluidPrimOfCons γe Ue) := by
  rw [maxwellEntropyVar_def, maxwellSource_def, dotProduct, Fin.sum_univ_eight]
  simp only [maxwellSourcePrim_zero, maxwellSourcePrim_one, maxwellSourcePrim_two,
    maxwellSourcePrim_three, maxwellSourcePrim_four, maxwellSourcePrim_five,
    maxwellSourcePrim_six, maxwellSourcePrim_seven]; ring

/-- Complete 18-component plasma entropy-source pairing equals the Maxwell contribution
`-\mathbf{E} \cdot \mathbf{j} + \chi \phi \rho_c` (Erratum E2). -/
theorem dotProduct_plasmaEntropyVar_plasmaSource_eq (γi γe ri re χ : ℝ) (U : Fin 18 → ℝ) :
    plasmaEntropyVar γi γe U ⬝ᵥ plasmaSource γi γe ri re χ U =
      -(maxwellBlock U 3 * currentDensity ri re (fluidPrimOfCons γi (fluidIonBlock U))
            (fluidPrimOfCons γe (fluidElectronBlock U)) 0 +
        maxwellBlock U 4 * currentDensity ri re (fluidPrimOfCons γi (fluidIonBlock U))
            (fluidPrimOfCons γe (fluidElectronBlock U)) 1 +
        maxwellBlock U 5 * currentDensity ri re (fluidPrimOfCons γi (fluidIonBlock U))
            (fluidPrimOfCons γe (fluidElectronBlock U)) 2) +
        χ * maxwellBlock U 6 * chargeDensity ri re (fluidPrimOfCons γi (fluidIonBlock U))
            (fluidPrimOfCons γe (fluidElectronBlock U)) := by
  rw [plasmaEntropyVar_def, plasmaSource_def, fin18OfBlocks_dotProduct,
    dotProduct_fluidEntropyVar_fluidSource_eq_zero,
    dotProduct_fluidEntropyVar_fluidSource_eq_zero,
    dotProduct_maxwellEntropyVar_maxwellSource_eq]; ring

/-- The fluid-only 18-component entropy variable vector `(\mathcal{V}_i, \mathcal{V}_e, 0)`
is strictly orthogonal to the complete plasma source `\mathcal{S}`:
`\mathcal{V}_f \cdot \mathcal{S} = 0`. -/
theorem dotProduct_plasmaFluidEntropyVar_plasmaSource_eq_zero (γi γe ri re χ : ℝ)
    (U : Fin 18 → ℝ) :
    plasmaFluidEntropyVar γi γe U ⬝ᵥ plasmaSource γi γe ri re χ U = 0 := by
  rw [plasmaFluidEntropyVar_def, plasmaSource_def, fin18OfBlocks_dotProduct,
    dotProduct_fluidEntropyVar_fluidSource_eq_zero,
    dotProduct_fluidEntropyVar_fluidSource_eq_zero, zero_dotProduct]; ring

end SourceOrthogonality

/-! ### Smooth entropy conservation (`Proposition 1`) and weak inequality (`Remark 1`) -/
section SmoothEntropyConservation

private lemma deriv_neg_mul {f g : ℝ → ℝ} {x : ℝ} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) :
    deriv (fun τ ↦ -f τ * g τ) x = -deriv f x * g x + (-f x) * deriv g x :=
  (hf.hasDerivAt.neg.mul hg.hasDerivAt).deriv

private lemma deriv_mul_comp {f g H : ℝ → ℝ} {x : ℝ} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) (hH : DifferentiableAt ℝ H (g x)) :
    deriv (fun τ ↦ f τ * H (g τ)) x = deriv f x * H (g x) + f x * (deriv H (g x) * deriv g x) := by
  have h := (hf.hasDerivAt.mul (hH.hasDerivAt.comp x hg.hasDerivAt)).deriv
  change deriv (fun τ ↦ f τ * H (g τ)) x = _ at h
  simpa only [smul_eq_mul, Function.comp_apply] using h

private lemma fluidEntropy_conservation_2d_aux {γ r : ℝ} (hγ : γ ∈ Set.Ioc 1 2)
    {U : ℝ → ℝ → ℝ → Fin 5 → ℝ} {Um : ℝ → ℝ → ℝ → Fin 8 → ℝ} {t x y : ℝ}
    (hU : U t x y ∈ admissibleFluidConsSet γ) (ht : DifferentiableAt ℝ (fun τ ↦ U τ x y) t)
    (hx : DifferentiableAt ℝ (fun ξ ↦ U t ξ y) x) (hy : DifferentiableAt ℝ (fun η ↦ U t x η) y)
    (hpde : deriv (fun τ ↦ U τ x y) t + deriv (fun ξ ↦ fluidFluxX γ (U t ξ y)) x +
      deriv (fun η ↦ fluidFluxY γ (U t x η)) y = fluidSource γ r (U t x y) (Um t x y)) :
    deriv (fun τ ↦ fluidEntropy γ (U τ x y)) t +
      deriv (fun ξ ↦ fluidEntropyFluxX γ (U t ξ y)) x +
      deriv (fun η ↦ fluidEntropyFluxY γ (U t x η)) y = 0 := by
  have px := isSystemEntropyPairOn_fluidFluxX hγ (U t x y) hU
  have py := isSystemEntropyPairOn_fluidFluxY hγ (U t x y) hU
  have hent := hasFDerivAt_fluidEntropy hγ hU
  have hdt : deriv (fun τ ↦ fluidEntropy γ (U τ x y)) t =
      dotProductCLM (fluidEntropyVar γ (U t x y)) (deriv (fun τ ↦ U τ x y) t) := by
    simpa only [Function.comp_def] using (hent.comp_hasDerivAt t ht.hasDerivAt).deriv
  have hdx_f : deriv (fun ξ ↦ fluidFluxX γ (U t ξ y)) x =
      fderiv ℝ (fluidFluxX γ) (U t x y) (deriv (fun ξ ↦ U t ξ y) x) := by
    simpa only [Function.comp_def] using (px.1.hasFDerivAt.comp_hasDerivAt x hx.hasDerivAt).deriv
  have hdx_q : deriv (fun ξ ↦ fluidEntropyFluxX γ (U t ξ y)) x =
      fderiv ℝ (fluidEntropyFluxX γ) (U t x y) (deriv (fun ξ ↦ U t ξ y) x) := by
    simpa only [Function.comp_def] using
      (px.2.2.1.hasFDerivAt.comp_hasDerivAt x hx.hasDerivAt).deriv
  have hdy_f : deriv (fun η ↦ fluidFluxY γ (U t x η)) y =
      fderiv ℝ (fluidFluxY γ) (U t x y) (deriv (fun η ↦ U t x η) y) := by
    simpa only [Function.comp_def] using (py.1.hasFDerivAt.comp_hasDerivAt y hy.hasDerivAt).deriv
  have hdy_q : deriv (fun η ↦ fluidEntropyFluxY γ (U t x η)) y =
      fderiv ℝ (fluidEntropyFluxY γ) (U t x y) (deriv (fun η ↦ U t x η) y) := by
    simpa only [Function.comp_def] using
      (py.2.2.1.hasFDerivAt.comp_hasDerivAt y hy.hasDerivAt).deriv
  rw [hdt, hdx_q, hdy_q, px.2.2.2, py.2.2.2, hent.fderiv]; simp only [dotProductCLM_apply]
  rw [← hdx_f, ← hdy_f, ← dotProduct_add, ← dotProduct_add, hpde,
    dotProduct_fluidEntropyVar_fluidSource_eq_zero]

private lemma fluidMass_and_s_setup_2d {γ r : ℝ} (hγ : γ ∈ Set.Ioc 1 2)
    {U : ℝ → ℝ → ℝ → Fin 5 → ℝ} {Um : ℝ → ℝ → ℝ → Fin 8 → ℝ} {t x y : ℝ}
    (hU : U t x y ∈ admissibleFluidConsSet γ) (ht : DifferentiableAt ℝ (fun τ ↦ U τ x y) t)
    (hx : DifferentiableAt ℝ (fun ξ ↦ U t ξ y) x) (hy : DifferentiableAt ℝ (fun η ↦ U t x η) y)
    (hpde : deriv (fun τ ↦ U τ x y) t + deriv (fun ξ ↦ fluidFluxX γ (U t ξ y)) x +
      deriv (fun η ↦ fluidFluxY γ (U t x η)) y = fluidSource γ r (U t x y) (Um t x y)) :
    let W := fun τ ξ η ↦ fluidPrimOfCons γ (U τ ξ η)
    DifferentiableAt ℝ (fun τ ↦ fluidSpecificEntropy γ (W τ x y)) t ∧
      DifferentiableAt ℝ (fun ξ ↦ fluidSpecificEntropy γ (W t ξ y)) x ∧
      DifferentiableAt ℝ (fun η ↦ fluidSpecificEntropy γ (W t x η)) y ∧
      DifferentiableAt ℝ (fun τ ↦ U τ x y 0) t ∧
      DifferentiableAt ℝ (fun ξ ↦ fluidFluxX γ (U t ξ y) 0) x ∧
      DifferentiableAt ℝ (fun η ↦ fluidFluxY γ (U t x η) 0) y ∧
      (deriv (fun τ ↦ U τ x y 0) t + deriv (fun ξ ↦ fluidFluxX γ (U t ξ y) 0) x +
        deriv (fun η ↦ fluidFluxY γ (U t x η) 0) y = 0) ∧
      fluidFluxX γ (U t x y) 0 = U t x y 0 * W t x y 1 ∧
      fluidFluxY γ (U t x y) 0 = U t x y 0 * W t x y 2 := by
  have hS : DifferentiableAt ℝ (fun u ↦ fluidSpecificEntropy γ (fluidPrimOfCons γ u))
      (U t x y) :=
    ((hasStrictFDerivAt_fluidSpecificEntropy γ (admissibleFluidPrim_fluidPrimOfCons hU)).comp
      (U t x y) (hasStrictFDerivAt_fluidPrimOfCons hγ hU)).hasFDerivAt.differentiableAt
  have hfx := (isSystemEntropyPairOn_fluidFluxX hγ (U t x y) hU).1
  have hfy := (isSystemEntropyPairOn_fluidFluxY hγ (U t x y) hU).1
  let pj0 := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 ↦ ℝ) 0
  have hmass : deriv (fun τ ↦ U τ x y 0) t + deriv (fun ξ ↦ fluidFluxX γ (U t ξ y) 0) x +
      deriv (fun η ↦ fluidFluxY γ (U t x η) 0) y = 0 := by
    have hp0 := congrFun hpde 0
    rw [Pi.add_apply, Pi.add_apply, fluidSource_apply, fluidSourcePrim_zero] at hp0
    have e1 : deriv (fun τ ↦ U τ x y) t 0 = deriv (fun τ ↦ U τ x y 0) t :=
      (pj0.hasFDerivAt.comp_hasDerivAt t ht.hasDerivAt).deriv.symm
    have e2 : deriv (fun ξ ↦ fluidFluxX γ (U t ξ y)) x 0 =
        deriv (fun ξ ↦ fluidFluxX γ (U t ξ y) 0) x :=
      (pj0.hasFDerivAt.comp_hasDerivAt x (hfx.fun_comp' x hx).hasDerivAt).deriv.symm
    have e3 : deriv (fun η ↦ fluidFluxY γ (U t x η)) y 0 =
        deriv (fun η ↦ fluidFluxY γ (U t x η) 0) y :=
      (pj0.hasFDerivAt.comp_hasDerivAt y (hfy.fun_comp' y hy).hasDerivAt).deriv.symm
    linarith
  have h0 := congrFun (fluidConsOfPrim_fluidPrimOfCons hU) 0; rw [fluidConsOfPrim_zero] at h0
  refine ⟨hS.fun_comp' (g := fun u ↦ fluidSpecificEntropy γ (fluidPrimOfCons γ u)) t ht,
    hS.fun_comp' (g := fun u ↦ fluidSpecificEntropy γ (fluidPrimOfCons γ u)) x hx,
    hS.fun_comp' (g := fun u ↦ fluidSpecificEntropy γ (fluidPrimOfCons γ u)) y hy,
    pj0.differentiableAt.fun_comp' t ht, pj0.differentiableAt.fun_comp' x (hfx.fun_comp' x hx),
    pj0.differentiableAt.fun_comp' y (hfy.fun_comp' y hy), hmass, ?_, ?_⟩
  · rw [fluidFluxX_def]; dsimp only; rw [fluidFluxPrimX_zero, fluidConsOfPrim_zero, h0]
  · rw [fluidFluxY_def]; dsimp only; rw [fluidFluxPrimY_zero, fluidConsOfPrim_zero, h0]

private lemma fluidSpecificEntropy_advection_2d_aux {γ r : ℝ} (hγ : γ ∈ Set.Ioc 1 2)
    {U : ℝ → ℝ → ℝ → Fin 5 → ℝ} {Um : ℝ → ℝ → ℝ → Fin 8 → ℝ} {t x y : ℝ}
    (hU : U t x y ∈ admissibleFluidConsSet γ) (ht : DifferentiableAt ℝ (fun τ ↦ U τ x y) t)
    (hx : DifferentiableAt ℝ (fun ξ ↦ U t ξ y) x) (hy : DifferentiableAt ℝ (fun η ↦ U t x η) y)
    (hpde : deriv (fun τ ↦ U τ x y) t + deriv (fun ξ ↦ fluidFluxX γ (U t ξ y)) x +
      deriv (fun η ↦ fluidFluxY γ (U t x η)) y = fluidSource γ r (U t x y) (Um t x y)) :
    let W := fun τ ξ η ↦ fluidPrimOfCons γ (U τ ξ η)
    deriv (fun τ ↦ fluidSpecificEntropy γ (W τ x y)) t +
      W t x y 1 * deriv (fun ξ ↦ fluidSpecificEntropy γ (W t ξ y)) x +
      W t x y 2 * deriv (fun η ↦ fluidSpecificEntropy γ (W t x η)) y = 0 := by
  intro W
  obtain ⟨hts, hxs, hys, ht0, hx0, hy0, hmass, hfx0, hfy0⟩ :=
    fluidMass_and_s_setup_2d hγ hU ht hx hy hpde
  have hopen := (isOpen_admissibleFluidConsSet hγ).mem_nhds hU
  have hev_t : (fun τ ↦ fluidEntropy γ (U τ x y)) =ᶠ[𝓝 t]
      fun τ ↦ -U τ x y 0 * fluidSpecificEntropy γ (W τ x y) / (γ - 1) := by
    filter_upwards [ht.continuousAt.preimage_mem_nhds hopen] with τ hτ
    have h0 := congrFun (fluidConsOfPrim_fluidPrimOfCons hτ) 0; dsimp only at h0
    rw [fluidConsOfPrim_zero] at h0; rw [fluidEntropy_apply, fluidEntropyPrim_apply]
    dsimp only [W]; rw [← h0]; ring
  have hev_x : (fun ξ ↦ fluidEntropyFluxX γ (U t ξ y)) =ᶠ[𝓝 x]
      fun ξ ↦ -fluidFluxX γ (U t ξ y) 0 * fluidSpecificEntropy γ (W t ξ y) / (γ - 1) := by
    filter_upwards [hx.continuousAt.preimage_mem_nhds hopen] with ξ _
    rw [fluidEntropyFluxX_apply, fluidEntropyFluxPrimX_apply, fluidEntropyPrim_apply,
      fluidFluxX_def]; dsimp only [W]; rw [fluidFluxPrimX_zero, fluidConsOfPrim_zero]; ring
  have hev_y : (fun η ↦ fluidEntropyFluxY γ (U t x η)) =ᶠ[𝓝 y]
      fun η ↦ -fluidFluxY γ (U t x η) 0 * fluidSpecificEntropy γ (W t x η) / (γ - 1) := by
    filter_upwards [hy.continuousAt.preimage_mem_nhds hopen] with η _
    rw [fluidEntropyFluxY_apply, fluidEntropyFluxPrimY_apply, fluidEntropyPrim_apply,
      fluidFluxY_def]; dsimp only [W]; rw [fluidFluxPrimY_zero, fluidConsOfPrim_zero]; ring
  have hcons := fluidEntropy_conservation_2d_aux hγ hU ht hx hy hpde
  rw [hev_t.deriv_eq, hev_x.deriv_eq, hev_y.deriv_eq, deriv_div_const, deriv_div_const,
    deriv_div_const, deriv_neg_mul ht0 hts, deriv_neg_mul hx0 hxs, deriv_neg_mul hy0 hys,
    hfx0, hfy0] at hcons
  have hD0 : U t x y 0 ≠ 0 := ((mem_admissibleFluidConsSet_iff_causal hγ _).mp hU).1.ne'
  have hγ1 : γ - 1 ≠ 0 := (sub_pos.mpr hγ.1).ne'
  have hmul : -U t x y 0 * (deriv (fun τ ↦ fluidSpecificEntropy γ (W τ x y)) t +
      W t x y 1 * deriv (fun ξ ↦ fluidSpecificEntropy γ (W t ξ y)) x +
      W t x y 2 * deriv (fun η ↦ fluidSpecificEntropy γ (W t x η)) y) / (γ - 1) = 0 := by
    linear_combination hcons + (fluidSpecificEntropy γ (W t x y) / (γ - 1)) * hmass
  exact (mul_eq_zero.mp ((div_eq_zero_iff.mp hmul).resolve_right hγ1)).resolve_left
    (neg_ne_zero.mpr hD0)

private lemma fluidEntropyWeighted_conservation_2d_aux {γ r : ℝ} (hγ : γ ∈ Set.Ioc 1 2)
    {U : ℝ → ℝ → ℝ → Fin 5 → ℝ} {Um : ℝ → ℝ → ℝ → Fin 8 → ℝ} {t x y : ℝ}
    (hU : U t x y ∈ admissibleFluidConsSet γ) (ht : DifferentiableAt ℝ (fun τ ↦ U τ x y) t)
    (hx : DifferentiableAt ℝ (fun ξ ↦ U t ξ y) x) (hy : DifferentiableAt ℝ (fun η ↦ U t x η) y)
    (hpde : deriv (fun τ ↦ U τ x y) t + deriv (fun ξ ↦ fluidFluxX γ (U t ξ y)) x +
      deriv (fun η ↦ fluidFluxY γ (U t x η)) y = fluidSource γ r (U t x y) (Um t x y))
    {H : ℝ → ℝ}
    (hH : DifferentiableAt ℝ H (fluidSpecificEntropy γ (fluidPrimOfCons γ (U t x y)))) :
    let W := fun τ ξ η ↦ fluidPrimOfCons γ (U τ ξ η)
    deriv (fun τ ↦ W τ x y 0 * lorentzFactor (W τ x y) * H (fluidSpecificEntropy γ (W τ x y))) t +
      deriv (fun ξ ↦ W t ξ y 0 * lorentzFactor (W t ξ y) * W t ξ y 1 *
        H (fluidSpecificEntropy γ (W t ξ y))) x +
      deriv (fun η ↦ W t x η 0 * lorentzFactor (W t x η) * W t x η 2 *
        H (fluidSpecificEntropy γ (W t x η))) y = 0 := by
  intro W
  obtain ⟨hts, hxs, hys, ht0, hx0, hy0, hmass, hfx0, hfy0⟩ :=
    fluidMass_and_s_setup_2d hγ hU ht hx hy hpde
  have hopen := (isOpen_admissibleFluidConsSet hγ).mem_nhds hU
  have hev_t : (fun τ ↦ W τ x y 0 * lorentzFactor (W τ x y) *
      H (fluidSpecificEntropy γ (W τ x y))) =ᶠ[𝓝 t]
      fun τ ↦ U τ x y 0 * H (fluidSpecificEntropy γ (W τ x y)) := by
    filter_upwards [ht.continuousAt.preimage_mem_nhds hopen] with τ hτ
    have h0 := congrFun (fluidConsOfPrim_fluidPrimOfCons hτ) 0; dsimp only at h0
    rw [fluidConsOfPrim_zero] at h0; dsimp only [W]; rw [← h0]
  have hev_x : (fun ξ ↦ W t ξ y 0 * lorentzFactor (W t ξ y) * W t ξ y 1 *
      H (fluidSpecificEntropy γ (W t ξ y))) =ᶠ[𝓝 x]
      fun ξ ↦ fluidFluxX γ (U t ξ y) 0 * H (fluidSpecificEntropy γ (W t ξ y)) := by
    filter_upwards [hx.continuousAt.preimage_mem_nhds hopen] with ξ _
    rw [fluidFluxX_def]; dsimp only [W]; rw [fluidFluxPrimX_zero, fluidConsOfPrim_zero]
  have hev_y : (fun η ↦ W t x η 0 * lorentzFactor (W t x η) * W t x η 2 *
      H (fluidSpecificEntropy γ (W t x η))) =ᶠ[𝓝 y]
      fun η ↦ fluidFluxY γ (U t x η) 0 * H (fluidSpecificEntropy γ (W t x η)) := by
    filter_upwards [hy.continuousAt.preimage_mem_nhds hopen] with η _
    rw [fluidFluxY_def]; dsimp only [W]; rw [fluidFluxPrimY_zero, fluidConsOfPrim_zero]
  rw [hev_t.deriv_eq, hev_x.deriv_eq, hev_y.deriv_eq, deriv_mul_comp ht0 hts hH,
    deriv_mul_comp hx0 hxs hH, deriv_mul_comp hy0 hys hH, hfx0, hfy0]
  linear_combination H (fluidSpecificEntropy γ (W t x y)) * hmass +
    (U t x y 0 * deriv H (fluidSpecificEntropy γ (W t x y))) *
      fluidSpecificEntropy_advection_2d_aux hγ hU ht hx hy hpde

private lemma plasmaBlock_pde_2d {γi γe ri re χ κ γ r : ℝ} (hγi : γi ∈ Set.Ioc 1 2)
    (hγe : γe ∈ Set.Ioc 1 2) (blk : (Fin 18 → ℝ) →L[ℝ] (Fin 5 → ℝ))
    (hbx : ∀ u, blk (plasmaFluxX γi γe χ κ u) = fluidFluxX γ (blk u))
    (hby : ∀ u, blk (plasmaFluxY γi γe χ κ u) = fluidFluxY γ (blk u))
    (hbs : ∀ u, blk (plasmaSource γi γe ri re χ u) = fluidSource γ r (blk u) (maxwellBlock u))
    {U : ℝ → ℝ → ℝ → Fin 18 → ℝ} {t x y : ℝ} (hU : U t x y ∈ admissiblePlasmaConsSet γi γe)
    (ht : DifferentiableAt ℝ (fun τ ↦ U τ x y) t) (hx : DifferentiableAt ℝ (fun ξ ↦ U t ξ y) x)
    (hy : DifferentiableAt ℝ (fun η ↦ U t x η) y)
    (hpde : deriv (fun τ ↦ U τ x y) t + deriv (fun ξ ↦ plasmaFluxX γi γe χ κ (U t ξ y)) x +
      deriv (fun η ↦ plasmaFluxY γi γe χ κ (U t x η)) y = plasmaSource γi γe ri re χ (U t x y)) :
    deriv (fun τ ↦ blk (U τ x y)) t + deriv (fun ξ ↦ fluidFluxX γ (blk (U t ξ y))) x +
      deriv (fun η ↦ fluidFluxY γ (blk (U t x η))) y =
      fluidSource γ r (blk (U t x y)) (maxwellBlock (U t x y)) := by
  have hpx := (isSystemEntropyPairOn_plasmaFluxX hγi hγe χ κ (U t x y) hU).1
  have hpy := (isSystemEntropyPairOn_plasmaFluxY hγi hγe χ κ (U t x y) hU).1
  have h1 : deriv (fun τ ↦ blk (U τ x y)) t = blk (deriv (fun τ ↦ U τ x y) t) := by
    simpa only [Function.comp_def] using (blk.hasFDerivAt.comp_hasDerivAt t ht.hasDerivAt).deriv
  have h2 : deriv (fun ξ ↦ fluidFluxX γ (blk (U t ξ y))) x =
      blk (deriv (fun ξ ↦ plasmaFluxX γi γe χ κ (U t ξ y)) x) := by
    rw [show (fun ξ ↦ fluidFluxX γ (blk (U t ξ y))) =
      fun ξ ↦ blk (plasmaFluxX γi γe χ κ (U t ξ y)) from funext fun ξ ↦ (hbx _).symm]
    exact (blk.hasFDerivAt.comp_hasDerivAt x (hpx.fun_comp' x hx).hasDerivAt).deriv
  have h3 : deriv (fun η ↦ fluidFluxY γ (blk (U t x η))) y =
      blk (deriv (fun η ↦ plasmaFluxY γi γe χ κ (U t x η)) y) := by
    rw [show (fun η ↦ fluidFluxY γ (blk (U t x η))) =
      fun η ↦ blk (plasmaFluxY γi γe χ κ (U t x η)) from funext fun η ↦ (hby _).symm]
    exact (blk.hasFDerivAt.comp_hasDerivAt y (hpy.fun_comp' y hy).hasDerivAt).deriv
  rw [h1, h2, h3, ← map_add, ← map_add, hpde]; exact hbs (U t x y)

private lemma pde_1d_to_2d {γi γe ri re χ κ : ℝ} {U : ℝ → ℝ → Fin 18 → ℝ} {t x : ℝ}
    (hpde : deriv (fun τ ↦ U τ x) t + deriv (fun ξ ↦ plasmaFluxX γi γe χ κ (U t ξ)) x =
      plasmaSource γi γe ri re χ (U t x)) :
    deriv (fun τ ↦ U τ x) t + deriv (fun ξ ↦ plasmaFluxX γi γe χ κ (U t ξ)) x +
      deriv (fun _ : ℝ ↦ plasmaFluxY γi γe χ κ (U t x)) 0 = plasmaSource γi γe ri re χ (U t x) := by
  rw [deriv_const, add_zero]; exact hpde

private lemma plasmaIon_pde_2d {γi γe ri re χ κ : ℝ} (hγi : γi ∈ Set.Ioc 1 2)
    (hγe : γe ∈ Set.Ioc 1 2) {U : ℝ → ℝ → ℝ → Fin 18 → ℝ} {t x y : ℝ}
    (hU : U t x y ∈ admissiblePlasmaConsSet γi γe) (ht : DifferentiableAt ℝ (fun τ ↦ U τ x y) t)
    (hx : DifferentiableAt ℝ (fun ξ ↦ U t ξ y) x) (hy : DifferentiableAt ℝ (fun η ↦ U t x η) y)
    (hpde : deriv (fun τ ↦ U τ x y) t + deriv (fun ξ ↦ plasmaFluxX γi γe χ κ (U t ξ y)) x +
      deriv (fun η ↦ plasmaFluxY γi γe χ κ (U t x η)) y = plasmaSource γi γe ri re χ (U t x y)) :
    deriv (fun τ ↦ fluidIonBlock (U τ x y)) t +
      deriv (fun ξ ↦ fluidFluxX γi (fluidIonBlock (U t ξ y))) x +
      deriv (fun η ↦ fluidFluxY γi (fluidIonBlock (U t x η))) y =
      fluidSource γi ri (fluidIonBlock (U t x y)) (maxwellBlock (U t x y)) :=
  plasmaBlock_pde_2d hγi hγe fluidIonBlockCLM (fluidIonBlock_plasmaFluxX γi γe χ κ)
    (fluidIonBlock_plasmaFluxY γi γe χ κ) (fluidIonBlock_plasmaSource γi γe ri re χ)
    hU ht hx hy hpde

private lemma plasmaElectron_pde_2d {γi γe ri re χ κ : ℝ} (hγi : γi ∈ Set.Ioc 1 2)
    (hγe : γe ∈ Set.Ioc 1 2) {U : ℝ → ℝ → ℝ → Fin 18 → ℝ} {t x y : ℝ}
    (hU : U t x y ∈ admissiblePlasmaConsSet γi γe) (ht : DifferentiableAt ℝ (fun τ ↦ U τ x y) t)
    (hx : DifferentiableAt ℝ (fun ξ ↦ U t ξ y) x) (hy : DifferentiableAt ℝ (fun η ↦ U t x η) y)
    (hpde : deriv (fun τ ↦ U τ x y) t + deriv (fun ξ ↦ plasmaFluxX γi γe χ κ (U t ξ y)) x +
      deriv (fun η ↦ plasmaFluxY γi γe χ κ (U t x η)) y = plasmaSource γi γe ri re χ (U t x y)) :
    deriv (fun τ ↦ fluidElectronBlock (U τ x y)) t +
      deriv (fun ξ ↦ fluidFluxX γe (fluidElectronBlock (U t ξ y))) x +
      deriv (fun η ↦ fluidFluxY γe (fluidElectronBlock (U t x η))) y =
      fluidSource γe re (fluidElectronBlock (U t x y)) (maxwellBlock (U t x y)) :=
  plasmaBlock_pde_2d hγi hγe fluidElectronBlockCLM (fluidElectronBlock_plasmaFluxX γi γe χ κ)
    (fluidElectronBlock_plasmaFluxY γi γe χ κ) (fluidElectronBlock_plasmaSource γi γe ri re χ)
    hU ht hx hy hpde

/-- 2D ion specific-entropy advection `\partial_t s_i + v_{x_i}\partial_x s_i +
v_{y_i}\partial_y s_i = 0`. -/
theorem plasmaIonSpecificEntropy_advection_2d {γi γe ri re χ κ : ℝ} (hγi : γi ∈ Set.Ioc 1 2)
    (hγe : γe ∈ Set.Ioc 1 2) {U : ℝ → ℝ → ℝ → Fin 18 → ℝ} {t x y : ℝ}
    (hU : U t x y ∈ admissiblePlasmaConsSet γi γe) (ht : DifferentiableAt ℝ (fun τ ↦ U τ x y) t)
    (hx : DifferentiableAt ℝ (fun ξ ↦ U t ξ y) x) (hy : DifferentiableAt ℝ (fun η ↦ U t x η) y)
    (hpde : deriv (fun τ ↦ U τ x y) t + deriv (fun ξ ↦ plasmaFluxX γi γe χ κ (U t ξ y)) x +
      deriv (fun η ↦ plasmaFluxY γi γe χ κ (U t x η)) y = plasmaSource γi γe ri re χ (U t x y)) :
    let Wi := fun τ ξ η ↦ fluidPrimOfCons γi (fluidIonBlock (U τ ξ η))
    deriv (fun τ ↦ fluidSpecificEntropy γi (Wi τ x y)) t + Wi t x y 1 *
      deriv (fun ξ ↦ fluidSpecificEntropy γi (Wi t ξ y)) x + Wi t x y 2 *
      deriv (fun η ↦ fluidSpecificEntropy γi (Wi t x η)) y = 0 :=
  fluidSpecificEntropy_advection_2d_aux hγi (U := fun τ ξ η ↦ fluidIonBlock (U τ ξ η))
    (Um := fun τ ξ η ↦ maxwellBlock (U τ ξ η)) hU.1 (fluidIonBlockCLM.differentiableAt.comp t ht)
    (fluidIonBlockCLM.differentiableAt.comp x hx) (fluidIonBlockCLM.differentiableAt.comp y hy)
    (plasmaIon_pde_2d hγi hγe hU ht hx hy hpde)

/-- 2D electron specific-entropy advection `\partial_t s_e + v_{x_e}\partial_x s_e +
v_{y_e}\partial_y s_e = 0`. -/
theorem plasmaElectronSpecificEntropy_advection_2d {γi γe ri re χ κ : ℝ} (hγi : γi ∈ Set.Ioc 1 2)
    (hγe : γe ∈ Set.Ioc 1 2) {U : ℝ → ℝ → ℝ → Fin 18 → ℝ} {t x y : ℝ}
    (hU : U t x y ∈ admissiblePlasmaConsSet γi γe) (ht : DifferentiableAt ℝ (fun τ ↦ U τ x y) t)
    (hx : DifferentiableAt ℝ (fun ξ ↦ U t ξ y) x) (hy : DifferentiableAt ℝ (fun η ↦ U t x η) y)
    (hpde : deriv (fun τ ↦ U τ x y) t + deriv (fun ξ ↦ plasmaFluxX γi γe χ κ (U t ξ y)) x +
      deriv (fun η ↦ plasmaFluxY γi γe χ κ (U t x η)) y = plasmaSource γi γe ri re χ (U t x y)) :
    let We := fun τ ξ η ↦ fluidPrimOfCons γe (fluidElectronBlock (U τ ξ η))
    deriv (fun τ ↦ fluidSpecificEntropy γe (We τ x y)) t + We t x y 1 *
      deriv (fun ξ ↦ fluidSpecificEntropy γe (We t ξ y)) x + We t x y 2 *
      deriv (fun η ↦ fluidSpecificEntropy γe (We t x η)) y = 0 :=
  fluidSpecificEntropy_advection_2d_aux hγe (U := fun τ ξ η ↦ fluidElectronBlock (U τ ξ η))
    (Um := fun τ ξ η ↦ maxwellBlock (U τ ξ η)) hU.2
    (fluidElectronBlockCLM.differentiableAt.comp t ht)
    (fluidElectronBlockCLM.differentiableAt.comp x hx)
    (fluidElectronBlockCLM.differentiableAt.comp y hy)
    (plasmaElectron_pde_2d hγi hγe hU ht hx hy hpde)

/-- 2D ion weighted entropy conservation `\partial_t (\rho_i \Gamma_i H(s_i)) +
\partial_x (\rho_i \Gamma_i v_{x_i} H(s_i)) + \partial_y (\rho_i \Gamma_i v_{y_i} H(s_i)) = 0`. -/
theorem plasmaIonEntropyWeighted_conservation_2d {γi γe ri re χ κ : ℝ} (hγi : γi ∈ Set.Ioc 1 2)
    (hγe : γe ∈ Set.Ioc 1 2) {U : ℝ → ℝ → ℝ → Fin 18 → ℝ} {t x y : ℝ}
    (hU : U t x y ∈ admissiblePlasmaConsSet γi γe) (ht : DifferentiableAt ℝ (fun τ ↦ U τ x y) t)
    (hx : DifferentiableAt ℝ (fun ξ ↦ U t ξ y) x) (hy : DifferentiableAt ℝ (fun η ↦ U t x η) y)
    (hpde : deriv (fun τ ↦ U τ x y) t + deriv (fun ξ ↦ plasmaFluxX γi γe χ κ (U t ξ y)) x +
      deriv (fun η ↦ plasmaFluxY γi γe χ κ (U t x η)) y = plasmaSource γi γe ri re χ (U t x y))
    {H : ℝ → ℝ} (hH : DifferentiableAt ℝ H
      (fluidSpecificEntropy γi (fluidPrimOfCons γi (fluidIonBlock (U t x y))))) :
    let Wi := fun τ ξ η ↦ fluidPrimOfCons γi (fluidIonBlock (U τ ξ η))
    deriv (fun τ ↦ Wi τ x y 0 * lorentzFactor (Wi τ x y) *
        H (fluidSpecificEntropy γi (Wi τ x y))) t +
      deriv (fun ξ ↦ Wi t ξ y 0 * lorentzFactor (Wi t ξ y) * Wi t ξ y 1 *
        H (fluidSpecificEntropy γi (Wi t ξ y))) x +
      deriv (fun η ↦ Wi t x η 0 * lorentzFactor (Wi t x η) * Wi t x η 2 *
        H (fluidSpecificEntropy γi (Wi t x η))) y = 0 :=
  fluidEntropyWeighted_conservation_2d_aux hγi (U := fun τ ξ η ↦ fluidIonBlock (U τ ξ η))
    (Um := fun τ ξ η ↦ maxwellBlock (U τ ξ η)) hU.1 (fluidIonBlockCLM.differentiableAt.comp t ht)
    (fluidIonBlockCLM.differentiableAt.comp x hx) (fluidIonBlockCLM.differentiableAt.comp y hy)
    (plasmaIon_pde_2d hγi hγe hU ht hx hy hpde) hH

/-- 2D electron weighted entropy conservation `\partial_t (\rho_e \Gamma_e H(s_e)) +
\partial_x (\rho_e \Gamma_e v_{x_e} H(s_e)) + \partial_y (\rho_e \Gamma_e v_{y_e} H(s_e)) = 0`. -/
theorem plasmaElectronEntropyWeighted_conservation_2d {γi γe ri re χ κ : ℝ}
    (hγi : γi ∈ Set.Ioc 1 2) (hγe : γe ∈ Set.Ioc 1 2) {U : ℝ → ℝ → ℝ → Fin 18 → ℝ} {t x y : ℝ}
    (hU : U t x y ∈ admissiblePlasmaConsSet γi γe) (ht : DifferentiableAt ℝ (fun τ ↦ U τ x y) t)
    (hx : DifferentiableAt ℝ (fun ξ ↦ U t ξ y) x) (hy : DifferentiableAt ℝ (fun η ↦ U t x η) y)
    (hpde : deriv (fun τ ↦ U τ x y) t + deriv (fun ξ ↦ plasmaFluxX γi γe χ κ (U t ξ y)) x +
      deriv (fun η ↦ plasmaFluxY γi γe χ κ (U t x η)) y = plasmaSource γi γe ri re χ (U t x y))
    {H : ℝ → ℝ} (hH : DifferentiableAt ℝ H
      (fluidSpecificEntropy γe (fluidPrimOfCons γe (fluidElectronBlock (U t x y))))) :
    let We := fun τ ξ η ↦ fluidPrimOfCons γe (fluidElectronBlock (U τ ξ η))
    deriv (fun τ ↦ We τ x y 0 * lorentzFactor (We τ x y) *
        H (fluidSpecificEntropy γe (We τ x y))) t +
      deriv (fun ξ ↦ We t ξ y 0 * lorentzFactor (We t ξ y) * We t ξ y 1 *
        H (fluidSpecificEntropy γe (We t ξ y))) x +
      deriv (fun η ↦ We t x η 0 * lorentzFactor (We t x η) * We t x η 2 *
        H (fluidSpecificEntropy γe (We t x η))) y = 0 :=
  fluidEntropyWeighted_conservation_2d_aux hγe (U := fun τ ξ η ↦ fluidElectronBlock (U τ ξ η))
    (Um := fun τ ξ η ↦ maxwellBlock (U τ ξ η)) hU.2
    (fluidElectronBlockCLM.differentiableAt.comp t ht)
    (fluidElectronBlockCLM.differentiableAt.comp x hx)
    (fluidElectronBlockCLM.differentiableAt.comp y hy)
    (plasmaElectron_pde_2d hγi hγe hU ht hx hy hpde) hH

/-- 2D ion entropy conservation `\partial_t \mathcal{U}_i + \partial_x \mathcal{F}_i^x +
\partial_y \mathcal{F}_i^y = 0`. -/
theorem plasmaIonEntropy_conservation_2d {γi γe ri re χ κ : ℝ} (hγi : γi ∈ Set.Ioc 1 2)
    (hγe : γe ∈ Set.Ioc 1 2) {U : ℝ → ℝ → ℝ → Fin 18 → ℝ} {t x y : ℝ}
    (hU : U t x y ∈ admissiblePlasmaConsSet γi γe) (ht : DifferentiableAt ℝ (fun τ ↦ U τ x y) t)
    (hx : DifferentiableAt ℝ (fun ξ ↦ U t ξ y) x) (hy : DifferentiableAt ℝ (fun η ↦ U t x η) y)
    (hpde : deriv (fun τ ↦ U τ x y) t + deriv (fun ξ ↦ plasmaFluxX γi γe χ κ (U t ξ y)) x +
      deriv (fun η ↦ plasmaFluxY γi γe χ κ (U t x η)) y = plasmaSource γi γe ri re χ (U t x y)) :
    deriv (fun τ ↦ fluidEntropy γi (fluidIonBlock (U τ x y))) t +
      deriv (fun ξ ↦ fluidEntropyFluxX γi (fluidIonBlock (U t ξ y))) x +
      deriv (fun η ↦ fluidEntropyFluxY γi (fluidIonBlock (U t x η))) y = 0 :=
  fluidEntropy_conservation_2d_aux hγi (U := fun τ ξ η ↦ fluidIonBlock (U τ ξ η))
    (Um := fun τ ξ η ↦ maxwellBlock (U τ ξ η)) hU.1 (fluidIonBlockCLM.differentiableAt.comp t ht)
    (fluidIonBlockCLM.differentiableAt.comp x hx) (fluidIonBlockCLM.differentiableAt.comp y hy)
    (plasmaIon_pde_2d hγi hγe hU ht hx hy hpde)

/-- 2D electron entropy conservation `\partial_t \mathcal{U}_e + \partial_x \mathcal{F}_e^x +
\partial_y \mathcal{F}_e^y = 0`. -/
theorem plasmaElectronEntropy_conservation_2d {γi γe ri re χ κ : ℝ} (hγi : γi ∈ Set.Ioc 1 2)
    (hγe : γe ∈ Set.Ioc 1 2) {U : ℝ → ℝ → ℝ → Fin 18 → ℝ} {t x y : ℝ}
    (hU : U t x y ∈ admissiblePlasmaConsSet γi γe) (ht : DifferentiableAt ℝ (fun τ ↦ U τ x y) t)
    (hx : DifferentiableAt ℝ (fun ξ ↦ U t ξ y) x) (hy : DifferentiableAt ℝ (fun η ↦ U t x η) y)
    (hpde : deriv (fun τ ↦ U τ x y) t + deriv (fun ξ ↦ plasmaFluxX γi γe χ κ (U t ξ y)) x +
      deriv (fun η ↦ plasmaFluxY γi γe χ κ (U t x η)) y = plasmaSource γi γe ri re χ (U t x y)) :
    deriv (fun τ ↦ fluidEntropy γe (fluidElectronBlock (U τ x y))) t +
      deriv (fun ξ ↦ fluidEntropyFluxX γe (fluidElectronBlock (U t ξ y))) x +
      deriv (fun η ↦ fluidEntropyFluxY γe (fluidElectronBlock (U t x η))) y = 0 :=
  fluidEntropy_conservation_2d_aux hγe (U := fun τ ξ η ↦ fluidElectronBlock (U τ ξ η))
    (Um := fun τ ξ η ↦ maxwellBlock (U τ ξ η)) hU.2
    (fluidElectronBlockCLM.differentiableAt.comp t ht)
    (fluidElectronBlockCLM.differentiableAt.comp x hx)
    (fluidElectronBlockCLM.differentiableAt.comp y hy)
    (plasmaElectron_pde_2d hγi hγe hU ht hx hy hpde)

/-- 1D ion specific-entropy advection `\partial_t s_i + v_{x_i} \partial_x s_i = 0`. -/
theorem plasmaIonSpecificEntropy_advection_1d {γi γe ri re χ κ : ℝ} (hγi : γi ∈ Set.Ioc 1 2)
    (hγe : γe ∈ Set.Ioc 1 2) {U : ℝ → ℝ → Fin 18 → ℝ} {t x : ℝ}
    (hU : U t x ∈ admissiblePlasmaConsSet γi γe) (ht : DifferentiableAt ℝ (fun τ ↦ U τ x) t)
    (hx : DifferentiableAt ℝ (fun ξ ↦ U t ξ) x)
    (hpde : deriv (fun τ ↦ U τ x) t + deriv (fun ξ ↦ plasmaFluxX γi γe χ κ (U t ξ)) x =
      plasmaSource γi γe ri re χ (U t x)) :
    let Wi := fun τ ξ ↦ fluidPrimOfCons γi (fluidIonBlock (U τ ξ))
    deriv (fun τ ↦ fluidSpecificEntropy γi (Wi τ x)) t +
      Wi t x 1 * deriv (fun ξ ↦ fluidSpecificEntropy γi (Wi t ξ)) x = 0 := by
  simpa only [deriv_const, mul_zero, add_zero] using plasmaIonSpecificEntropy_advection_2d hγi hγe
    (U := fun τ ξ _ ↦ U τ ξ) hU ht hx (differentiableAt_const _) (pde_1d_to_2d hpde)

/-- 1D electron specific-entropy advection `\partial_t s_e + v_{x_e} \partial_x s_e = 0`. -/
theorem plasmaElectronSpecificEntropy_advection_1d {γi γe ri re χ κ : ℝ} (hγi : γi ∈ Set.Ioc 1 2)
    (hγe : γe ∈ Set.Ioc 1 2) {U : ℝ → ℝ → Fin 18 → ℝ} {t x : ℝ}
    (hU : U t x ∈ admissiblePlasmaConsSet γi γe) (ht : DifferentiableAt ℝ (fun τ ↦ U τ x) t)
    (hx : DifferentiableAt ℝ (fun ξ ↦ U t ξ) x)
    (hpde : deriv (fun τ ↦ U τ x) t + deriv (fun ξ ↦ plasmaFluxX γi γe χ κ (U t ξ)) x =
      plasmaSource γi γe ri re χ (U t x)) :
    let We := fun τ ξ ↦ fluidPrimOfCons γe (fluidElectronBlock (U τ ξ))
    deriv (fun τ ↦ fluidSpecificEntropy γe (We τ x)) t +
      We t x 1 * deriv (fun ξ ↦ fluidSpecificEntropy γe (We t ξ)) x = 0 := by
  simpa only [deriv_const, mul_zero, add_zero] using plasmaElectronSpecificEntropy_advection_2d hγi
    hγe (U := fun τ ξ _ ↦ U τ ξ) hU ht hx (differentiableAt_const _) (pde_1d_to_2d hpde)

/-- 1D ion weighted entropy conservation `\partial_t (\rho_i \Gamma_i H(s_i)) +
\partial_x (\rho_i \Gamma_i v_{x_i} H(s_i)) = 0`. -/
theorem plasmaIonEntropyWeighted_conservation_1d {γi γe ri re χ κ : ℝ} (hγi : γi ∈ Set.Ioc 1 2)
    (hγe : γe ∈ Set.Ioc 1 2) {U : ℝ → ℝ → Fin 18 → ℝ} {t x : ℝ}
    (hU : U t x ∈ admissiblePlasmaConsSet γi γe) (ht : DifferentiableAt ℝ (fun τ ↦ U τ x) t)
    (hx : DifferentiableAt ℝ (fun ξ ↦ U t ξ) x)
    (hpde : deriv (fun τ ↦ U τ x) t + deriv (fun ξ ↦ plasmaFluxX γi γe χ κ (U t ξ)) x =
      plasmaSource γi γe ri re χ (U t x))
    {H : ℝ → ℝ} (hH : DifferentiableAt ℝ H
      (fluidSpecificEntropy γi (fluidPrimOfCons γi (fluidIonBlock (U t x))))) :
    let Wi := fun τ ξ ↦ fluidPrimOfCons γi (fluidIonBlock (U τ ξ))
    deriv (fun τ ↦ Wi τ x 0 * lorentzFactor (Wi τ x) * H (fluidSpecificEntropy γi (Wi τ x))) t +
      deriv (fun ξ ↦ Wi t ξ 0 * lorentzFactor (Wi t ξ) * Wi t ξ 1 *
        H (fluidSpecificEntropy γi (Wi t ξ))) x = 0 := by
  simpa only [deriv_const, add_zero] using plasmaIonEntropyWeighted_conservation_2d hγi hγe
    (U := fun τ ξ _ ↦ U τ ξ) (H := H) hU ht hx (differentiableAt_const _) (pde_1d_to_2d hpde) hH

/-- 1D electron weighted entropy conservation `\partial_t (\rho_e \Gamma_e H(s_e)) +
\partial_x (\rho_e \Gamma_e v_{x_e} H(s_e)) = 0`. -/
theorem plasmaElectronEntropyWeighted_conservation_1d {γi γe ri re χ κ : ℝ}
    (hγi : γi ∈ Set.Ioc 1 2) (hγe : γe ∈ Set.Ioc 1 2) {U : ℝ → ℝ → Fin 18 → ℝ} {t x : ℝ}
    (hU : U t x ∈ admissiblePlasmaConsSet γi γe) (ht : DifferentiableAt ℝ (fun τ ↦ U τ x) t)
    (hx : DifferentiableAt ℝ (fun ξ ↦ U t ξ) x)
    (hpde : deriv (fun τ ↦ U τ x) t + deriv (fun ξ ↦ plasmaFluxX γi γe χ κ (U t ξ)) x =
      plasmaSource γi γe ri re χ (U t x))
    {H : ℝ → ℝ} (hH : DifferentiableAt ℝ H
      (fluidSpecificEntropy γe (fluidPrimOfCons γe (fluidElectronBlock (U t x))))) :
    let We := fun τ ξ ↦ fluidPrimOfCons γe (fluidElectronBlock (U τ ξ))
    deriv (fun τ ↦ We τ x 0 * lorentzFactor (We τ x) * H (fluidSpecificEntropy γe (We τ x))) t +
      deriv (fun ξ ↦ We t ξ 0 * lorentzFactor (We t ξ) * We t ξ 1 *
        H (fluidSpecificEntropy γe (We t ξ))) x = 0 := by
  simpa only [deriv_const, add_zero] using plasmaElectronEntropyWeighted_conservation_2d hγi hγe
    (U := fun τ ξ _ ↦ U τ ξ) (H := H) hU ht hx (differentiableAt_const _) (pde_1d_to_2d hpde) hH

/-- 1D ion entropy conservation `\partial_t \mathcal{U}_i + \partial_x \mathcal{F}_i^x = 0`. -/
theorem plasmaIonEntropy_conservation_1d {γi γe ri re χ κ : ℝ} (hγi : γi ∈ Set.Ioc 1 2)
    (hγe : γe ∈ Set.Ioc 1 2) {U : ℝ → ℝ → Fin 18 → ℝ} {t x : ℝ}
    (hU : U t x ∈ admissiblePlasmaConsSet γi γe) (ht : DifferentiableAt ℝ (fun τ ↦ U τ x) t)
    (hx : DifferentiableAt ℝ (fun ξ ↦ U t ξ) x)
    (hpde : deriv (fun τ ↦ U τ x) t + deriv (fun ξ ↦ plasmaFluxX γi γe χ κ (U t ξ)) x =
      plasmaSource γi γe ri re χ (U t x)) :
    deriv (fun τ ↦ fluidEntropy γi (fluidIonBlock (U τ x))) t +
      deriv (fun ξ ↦ fluidEntropyFluxX γi (fluidIonBlock (U t ξ))) x = 0 := by
  simpa only [deriv_const, add_zero] using plasmaIonEntropy_conservation_2d hγi hγe
    (U := fun τ ξ _ ↦ U τ ξ) hU ht hx (differentiableAt_const _) (pde_1d_to_2d hpde)

/-- 1D electron entropy conservation `\partial_t \mathcal{U}_e + \partial_x \mathcal{F}_e^x = 0`. -/
theorem plasmaElectronEntropy_conservation_1d {γi γe ri re χ κ : ℝ} (hγi : γi ∈ Set.Ioc 1 2)
    (hγe : γe ∈ Set.Ioc 1 2) {U : ℝ → ℝ → Fin 18 → ℝ} {t x : ℝ}
    (hU : U t x ∈ admissiblePlasmaConsSet γi γe) (ht : DifferentiableAt ℝ (fun τ ↦ U τ x) t)
    (hx : DifferentiableAt ℝ (fun ξ ↦ U t ξ) x)
    (hpde : deriv (fun τ ↦ U τ x) t + deriv (fun ξ ↦ plasmaFluxX γi γe χ κ (U t ξ)) x =
      plasmaSource γi γe ri re χ (U t x)) :
    deriv (fun τ ↦ fluidEntropy γe (fluidElectronBlock (U τ x))) t +
      deriv (fun ξ ↦ fluidEntropyFluxX γe (fluidElectronBlock (U t ξ))) x = 0 := by
  simpa only [deriv_const, add_zero] using plasmaElectronEntropy_conservation_2d hγi hγe
    (U := fun τ ξ _ ↦ U τ ξ) hU ht hx (differentiableAt_const _) (pde_1d_to_2d hpde)

private lemma contDiff_mul_test {γi γe : ℝ} (hγi : γi ∈ Set.Ioc 1 2) (hγe : γe ∈ Set.Ioc 1 2)
    {D : Set (ℝ × ℝ)} (hD : IsOpen D) {U : ℝ → ℝ → Fin 18 → ℝ}
    (hU_adm : ∀ t x, (t, x) ∈ D → U t x ∈ admissiblePlasmaConsSet γi γe)
    (hU_cd : ContDiffOn ℝ 1 (Function.uncurry U) D) {F : (Fin 18 → ℝ) → ℝ}
    (hF_cd : ContDiffOn ℝ ⊤ F (admissiblePlasmaConsSet γi γe)) {φ : ℝ × ℝ → ℝ}
    (hφ : IsNonnegSmoothCompactTestOn D φ) :
    ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ F (U p.1 p.2) * φ p) ∧
      HasCompactSupport (fun p : ℝ × ℝ ↦ F (U p.1 p.2) * φ p) := by
  refine ⟨contDiff_iff_contDiffAt.mpr fun p ↦ ?_,
    hφ.isSmoothCompactTestOn.hasCompactSupport.mul_left⟩
  by_cases hp : p ∈ tsupport φ
  · have hpD := hφ.isSmoothCompactTestOn.tsupport_subset hp
    have hF_at : ContDiffAt ℝ 1 F (Function.uncurry U p) := (hF_cd.of_le (by simp)).contDiffAt
      ((isOpen_admissiblePlasmaConsSet hγi hγe).mem_nhds (hU_adm p.1 p.2 hpD))
    exact (hF_at.comp p (hU_cd.contDiffAt (hD.mem_nhds hpD))).mul
      (hφ.isSmoothCompactTestOn.contDiff.of_le (by simp)).contDiffAt
  · exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq <| by
      filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds hp] with q hq
      simp [eq_zero_of_notMem_tsupport hq]

private lemma integrable_fderiv_cs {g : ℝ × ℝ → ℝ} (hg : ContDiff ℝ 1 g)
    (hcs : HasCompactSupport g) (v : ℝ × ℝ) :
    Integrable (fun p : ℝ × ℝ ↦ fderiv ℝ g p v) volume := by
  refine Continuous.integrable_of_hasCompactSupport ((hg.continuous_fderiv one_ne_zero).clm_apply
      continuous_const) (HasCompactSupport.of_support_subset_isCompact hcs.isCompact fun p hp ↦ ?_)
  by_contra hnp; exact hp (by simp [fderiv_eq_zero_of_notMem_tsupport hnp])

private lemma plasmaFluidBlock_satisfiesLaxEntropyIneqOn {γi γe γ : ℝ} (hγi : γi ∈ Set.Ioc 1 2)
    (hγe : γe ∈ Set.Ioc 1 2) (hγ : γ ∈ Set.Ioc 1 2) (blk : (Fin 18 → ℝ) →L[ℝ] (Fin 5 → ℝ))
    (hblk : ∀ U ∈ admissiblePlasmaConsSet γi γe, blk U ∈ admissibleFluidConsSet γ)
    {D : Set (ℝ × ℝ)} (hD : IsOpen D) {U : ℝ → ℝ → Fin 18 → ℝ}
    (hU_adm : ∀ t x, (t, x) ∈ D → U t x ∈ admissiblePlasmaConsSet γi γe)
    (hU_cd : ContDiffOn ℝ 1 (Function.uncurry U) D)
    (hcons : ∀ t x, (t, x) ∈ D → DifferentiableAt ℝ (fun τ ↦ U τ x) t →
      DifferentiableAt ℝ (fun ξ ↦ U t ξ) x → deriv (fun τ ↦ fluidEntropy γ (blk (U τ x))) t +
        deriv (fun ξ ↦ fluidEntropyFluxX γ (blk (U t ξ))) x = 0) :
    SatisfiesLaxEntropyIneqOn D (fun u ↦ fluidEntropy γ (blk u))
      (fun u ↦ fluidEntropyFluxX γ (blk u)) (Function.uncurry U) := by
  let η : (Fin 18 → ℝ) → ℝ := fun u ↦ fluidEntropy γ (blk u)
  let q : (Fin 18 → ℝ) → ℝ := fun u ↦ fluidEntropyFluxX γ (blk u)
  have hη_cd : ContDiffOn ℝ ⊤ η (admissiblePlasmaConsSet γi γe) :=
    (contDiffOn_fluidEntropy hγ).comp blk.contDiff.contDiffOn hblk
  have hq_cd : ContDiffOn ℝ ⊤ q (admissiblePlasmaConsSet γi γe) :=
    (contDiffOn_fluidEntropyFluxX hγ).comp blk.contDiff.contDiffOn hblk
  refine ⟨(hη_cd.continuousOn.comp hU_cd.continuousOn
      fun p hp ↦ hU_adm p.1 p.2 hp).locallyIntegrableOn hD.measurableSet,
    (hq_cd.continuousOn.comp hU_cd.continuousOn
      fun p hp ↦ hU_adm p.1 p.2 hp).locallyIntegrableOn hD.measurableSet, fun φ hφ ↦ ?_⟩
  let g₁ : ℝ × ℝ → ℝ := fun p ↦ η (U p.1 p.2) * φ p
  let g₂ : ℝ × ℝ → ℝ := fun p ↦ q (U p.1 p.2) * φ p
  obtain ⟨h1_cd, h1_cs⟩ := contDiff_mul_test hγi hγe hD hU_adm hU_cd hη_cd hφ
  obtain ⟨h2_cd, h2_cs⟩ := contDiff_mul_test hγi hγe hD hU_adm hU_cd hq_cd hφ
  have h1_zero : ∫ p : ℝ × ℝ, fderiv ℝ g₁ p (1, 0) = 0 := by
    rw [Measure.volume_eq_prod, integral_prod_symm _
      (by rw [← Measure.volume_eq_prod]; exact integrable_fderiv_cs h1_cd h1_cs (1, 0))]
    have hde : ∀ t x : ℝ, fderiv ℝ g₁ (t, x) (1, 0) = deriv (fun τ ↦ g₁ (τ, x)) t :=
      fun t x ↦ (deriv_fst_eq_fderiv h1_cd (t, x)).symm
    have hs : ∀ x : ℝ, ∫ t : ℝ, deriv (fun τ ↦ g₁ (τ, x)) t = 0 := fun x ↦
      integral_deriv_eq_zero_of_hasCompactSupport (h1_cd.comp (contDiff_id.prodMk contDiff_const))
        (HasCompactSupport.of_support_subset_isCompact (h1_cs.isCompact.image continuous_fst)
          fun t ht ↦ ⟨(t, x), subset_tsupport g₁ ht, rfl⟩)
    simp_rw [hde, hs]; simp
  have h2_zero : ∫ p : ℝ × ℝ, fderiv ℝ g₂ p (0, 1) = 0 := by
    rw [Measure.volume_eq_prod, integral_prod _
      (by rw [← Measure.volume_eq_prod]; exact integrable_fderiv_cs h2_cd h2_cs (0, 1))]
    have hde : ∀ t x : ℝ, fderiv ℝ g₂ (t, x) (0, 1) = deriv (fun ξ ↦ g₂ (t, ξ)) x := fun t x ↦
      ((h2_cd.differentiable one_ne_zero (t, x)).hasFDerivAt.comp_hasDerivAt x
        ((hasDerivAt_const x t).prodMk (hasDerivAt_id x))).deriv.symm
    have hs : ∀ t : ℝ, ∫ x : ℝ, deriv (fun ξ ↦ g₂ (t, ξ)) x = 0 := fun t ↦
      integral_deriv_eq_zero_of_hasCompactSupport (h2_cd.comp (contDiff_const.prodMk contDiff_id))
        (HasCompactSupport.of_support_subset_isCompact (h2_cs.isCompact.image continuous_snd)
          fun x hx ↦ ⟨(t, x), subset_tsupport g₂ hx, rfl⟩)
    simp_rw [hde, hs]; simp
  have heq : ∀ p : ℝ × ℝ, Set.indicator D (fun p : ℝ × ℝ ↦ η (Function.uncurry U p) *
      deriv (fun τ ↦ φ (τ, p.2)) p.1 +
      q (Function.uncurry U p) * deriv (fun ξ ↦ φ (p.1, ξ)) p.2) p =
      fderiv ℝ g₁ p (1, 0) + fderiv ℝ g₂ p (0, 1) := fun p ↦ by
    by_cases hp : p ∈ D
    · rw [Set.indicator_of_mem hp]
      have hU_at := hU_cd.contDiffAt (hD.mem_nhds hp)
      have hU_df := (hU_cd.differentiableOn one_ne_zero p hp).differentiableAt (hD.mem_nhds hp)
      have hη_at : ContDiffAt ℝ 1 η (Function.uncurry U p) := (hη_cd.of_le (by simp)).contDiffAt
        ((isOpen_admissiblePlasmaConsSet hγi hγe).mem_nhds (hU_adm p.1 p.2 hp))
      have hq_at : ContDiffAt ℝ 1 q (Function.uncurry U p) := (hq_cd.of_le (by simp)).contDiffAt
        ((isOpen_admissiblePlasmaConsSet hγi hγe).mem_nhds (hU_adm p.1 p.2 hp))
      have hφ1 := (hφ.isSmoothCompactTestOn.contDiff.of_le (by simp)).differentiable one_ne_zero
      have hpt : HasDerivAt (fun τ : ℝ ↦ (τ, p.2)) (1, 0) p.1 :=
        (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)
      have hpx : HasDerivAt (fun ξ : ℝ ↦ (p.1, ξ)) (0, 1) p.2 :=
        (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)
      have ht := hU_df.comp p.1 hpt.differentiableAt
      change DifferentiableAt ℝ (fun τ ↦ U τ p.2) p.1 at ht
      have hx := hU_df.comp p.2 hpx.differentiableAt
      change DifferentiableAt ℝ (fun ξ ↦ U p.1 ξ) p.2 at hx
      have h1t := ((hη_at.comp p hU_at).differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt
        p.1 hpt
      have hφt := (hφ1 p).hasFDerivAt.comp_hasDerivAt p.1 hpt
      have h2x := ((hq_at.comp p hU_at).differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt
        p.2 hpx
      have hφx := (hφ1 p).hasFDerivAt.comp_hasDerivAt p.2 hpx
      have hd1g := (h1t.mul hφt).deriv; have hd2g := (h2x.mul hφx).deriv
      change deriv (fun τ ↦ g₁ (τ, p.2)) p.1 = _ at hd1g
      change deriv (fun ξ ↦ g₂ (p.1, ξ)) p.2 = _ at hd2g
      have h1td := h1t.deriv; change deriv (fun τ ↦ η (U τ p.2)) p.1 = _ at h1td
      have hφtd := hφt.deriv; change deriv (fun τ ↦ φ (τ, p.2)) p.1 = _ at hφtd
      have h2xd := h2x.deriv; change deriv (fun ξ ↦ q (U p.1 ξ)) p.2 = _ at h2xd
      have hφxd := hφx.deriv; change deriv (fun ξ ↦ φ (p.1, ξ)) p.2 = _ at hφxd
      rw [(deriv_fst_eq_fderiv h1_cd p).symm,
        ((h2_cd.differentiable one_ne_zero p).hasFDerivAt.comp_hasDerivAt p.2 hpx).deriv.symm]
      dsimp only [Function.comp_def]; rw [hd1g, hd2g, ← h1td, ← hφtd, ← h2xd, ← hφxd]
      dsimp only [Function.comp_def]
      rw [show Function.uncurry U p = U p.1 p.2 from rfl, show φ (p.1, p.2) = φ p from rfl]
      linear_combination -φ p * hcons p.1 p.2 hp ht hx
    · rw [Set.indicator_of_notMem hp]
      have hnt : p ∉ tsupport φ := fun hm ↦ hp (hφ.isSmoothCompactTestOn.tsupport_subset hm)
      have h0 : ∀ F : (Fin 18 → ℝ) → ℝ,
          (fun q : ℝ × ℝ ↦ F (U q.1 q.2) * φ q) =ᶠ[𝓝 p] fun _ ↦ 0 := fun F ↦ by
        filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds hnt] with q hq
        simp [eq_zero_of_notMem_tsupport hq]
      rw [(h0 η).fderiv_eq, (h0 q).fderiv_eq]; simp
  rw [← integral_indicator hD.measurableSet, integral_congr_ae (Filter.Eventually.of_forall heq),
    integral_add (integrable_fderiv_cs h1_cd h1_cs (1, 0))
      (integrable_fderiv_cs h2_cd h2_cs (0, 1)), h1_zero, h2_zero, add_zero]

/-- Smooth 1D solutions of the two-fluid plasma balance law satisfy the weak ion entropy
inequality `\partial_t \mathcal{U}_i + \partial_x \mathcal{F}_i^x \le 0` on open domains `D`. -/
theorem plasmaIonEntropy_satisfiesLaxEntropyIneqOn_of_smooth {γi γe ri re χ κ : ℝ}
    (hγi : γi ∈ Set.Ioc 1 2) (hγe : γe ∈ Set.Ioc 1 2) {D : Set (ℝ × ℝ)} (hD : IsOpen D)
    {U : ℝ → ℝ → Fin 18 → ℝ}
    (hU_adm : ∀ t x, (t, x) ∈ D → U t x ∈ admissiblePlasmaConsSet γi γe)
    (hU_cd : ContDiffOn ℝ 1 (Function.uncurry U) D)
    (hpde : ∀ t x, (t, x) ∈ D →
      deriv (fun τ ↦ U τ x) t + deriv (fun ξ ↦ plasmaFluxX γi γe χ κ (U t ξ)) x =
        plasmaSource γi γe ri re χ (U t x)) :
    SatisfiesLaxEntropyIneqOn D (fun u ↦ fluidEntropy γi (fluidIonBlock u))
      (fun u ↦ fluidEntropyFluxX γi (fluidIonBlock u)) (Function.uncurry U) :=
  plasmaFluidBlock_satisfiesLaxEntropyIneqOn hγi hγe hγi fluidIonBlockCLM
    (fun _ h ↦ h.1) hD hU_adm hU_cd fun t x htx ht hx ↦
      plasmaIonEntropy_conservation_1d hγi hγe (hU_adm t x htx) ht hx (hpde t x htx)

/-- Smooth 1D solutions of the two-fluid plasma balance law satisfy the weak electron entropy
inequality `\partial_t \mathcal{U}_e + \partial_x \mathcal{F}_e^x \le 0` on open domains `D`. -/
theorem plasmaElectronEntropy_satisfiesLaxEntropyIneqOn_of_smooth {γi γe ri re χ κ : ℝ}
    (hγi : γi ∈ Set.Ioc 1 2) (hγe : γe ∈ Set.Ioc 1 2) {D : Set (ℝ × ℝ)} (hD : IsOpen D)
    {U : ℝ → ℝ → Fin 18 → ℝ}
    (hU_adm : ∀ t x, (t, x) ∈ D → U t x ∈ admissiblePlasmaConsSet γi γe)
    (hU_cd : ContDiffOn ℝ 1 (Function.uncurry U) D)
    (hpde : ∀ t x, (t, x) ∈ D →
      deriv (fun τ ↦ U τ x) t + deriv (fun ξ ↦ plasmaFluxX γi γe χ κ (U t ξ)) x =
        plasmaSource γi γe ri re χ (U t x)) :
    SatisfiesLaxEntropyIneqOn D (fun u ↦ fluidEntropy γe (fluidElectronBlock u))
      (fun u ↦ fluidEntropyFluxX γe (fluidElectronBlock u)) (Function.uncurry U) :=
  plasmaFluidBlock_satisfiesLaxEntropyIneqOn hγi hγe hγe fluidElectronBlockCLM
    (fun _ h ↦ h.2) hD hU_adm hU_cd fun t x htx ht hx ↦
      plasmaElectronEntropy_conservation_1d hγi hγe (hU_adm t x htx) ht hx (hpde t x htx)

end SmoothEntropyConservation

/-! ### Non-vacuity and Erratum E2 witnesses -/
section NonVacuity

private lemma fluidSpecificEntropy_sampleFluidPrim :
    fluidSpecificEntropy (4 / 3) sampleFluidPrim = 0 := by
  rw [fluidSpecificEntropy_eq admissibleFluidPrim_sampleFluidPrim, sampleFluidPrim_zero,
    sampleFluidPrim_four, Real.log_one]; ring

/-- Concrete fluid entropy evaluation `\mathcal{U}(W_{\text{sample}}) = 0` at `sampleFluidPrim`. -/
theorem fluidEntropyPrim_sampleFluidPrim : fluidEntropyPrim (4 / 3) sampleFluidPrim = 0 := by
  rw [fluidEntropyPrim_apply, fluidSpecificEntropy_sampleFluidPrim]; ring

/-- Concrete fluid entropy-variable evaluation at `\gamma = 4/3` and `sampleFluidPrim`. -/
theorem fluidEntropyVarPrim_sampleFluidPrim :
    fluidEntropyVarPrim (4 / 3) sampleFluidPrim = ![5, 3 / 4, 0, 0, -5 / 4] := by
  rw [fluidEntropyVarPrim_def]; dsimp only
  rw [fluidSpecificEntropy_sampleFluidPrim, lorentzFactor_sampleFluidPrim]
  ext i; fin_cases i <;> norm_num

/-- Concrete plasma entropy evaluation `\mathcal{U}(U_{\text{sample}}) = 5/8` at
`samplePlasmaCons`. -/
theorem plasmaEntropy_samplePlasmaCons :
    plasmaEntropy (4 / 3) (4 / 3) samplePlasmaCons = 5 / 8 := by
  rw [plasmaEntropy_apply, samplePlasmaCons_def, fluidIonBlock_fin18OfBlocks,
    fluidElectronBlock_fin18OfBlocks, maxwellBlock_fin18OfBlocks,
    fluidEntropy_fluidConsOfPrim ⟨by norm_num, by norm_num⟩ admissibleFluidPrim_sampleFluidPrim,
    fluidEntropyPrim_sampleFluidPrim, maxwellEntropy_apply, maxwellMagSq_apply,
    maxwellElecSq_apply]; norm_num

/-- Concrete strict-monotonicity witness on two distinct admissible states for
`fluidEntropyVar (4 / 3)`. -/
theorem sampleFluidCons_strict_monotonicity :
    let W₂ : Fin 5 → ℝ := ![2, 0, 0, 0, 2]
    let U₁ := fluidConsOfPrim (4 / 3) sampleFluidPrim
    let U₂ := fluidConsOfPrim (4 / 3) W₂
    0 < (fluidEntropyVar (4 / 3) U₂ - fluidEntropyVar (4 / 3) U₁) ⬝ᵥ (U₂ - U₁) := by
  intro W₂ U₁ U₂
  have hW₂ : AdmissibleFluidPrim W₂ := by
    rw [admissibleFluidPrim_iff, fluidVelSq_apply]; norm_num [W₂]
  have hne : U₁ ≠ U₂ := fun heq ↦ by
    have h1 : U₁ 1 = U₂ 1 := congrFun heq 1
    have h0 : U₂ 1 = 0 := by simp [U₂, fluidConsOfPrim_one, W₂]
    rw [h0] at h1; simp only [U₁, fluidConsOfPrim_one, sampleFluidPrim_one] at h1
    have hh : 0 < fluidEnthalpy (4 / 3) sampleFluidPrim := by
      rw [fluidEnthalpy_sampleFluidPrim]; norm_num
    nlinarith [mul_pos (mul_pos admissibleFluidPrim_sampleFluidPrim.rho_pos hh)
      (pow_pos (lorentzFactor_pos admissibleFluidPrim_sampleFluidPrim) 2)]
  exact fluidEntropyVar_dot_sub_pos ⟨by norm_num, by norm_num⟩
    ⟨sampleFluidPrim, admissibleFluidPrim_sampleFluidPrim, rfl⟩ ⟨W₂, hW₂, rfl⟩ hne

/-- Concrete Erratum E2 witness: the total plasma entropy-source pairing is generically nonzero on
`admissiblePlasmaConsSet` (equals `-3 / 2 ≠ 0` for `E_x = 1`, `r_i = r_e = 1`). -/
theorem exists_plasmaEntropyVar_dot_plasmaSource_ne_zero :
    ∃ U ∈ admissiblePlasmaConsSet (4 / 3) (4 / 3),
      plasmaEntropyVar (4 / 3) (4 / 3) U ⬝ᵥ plasmaSource (4 / 3) (4 / 3) 1 1 1 U ≠ 0 := by
  let U := fin18OfBlocks (fluidConsOfPrim (4 / 3) sampleFluidPrim)
    (fluidConsOfPrim (4 / 3) sampleFluidPrim) ![1, 0, 0, 1, 0, 0, 0, 0]
  refine ⟨U, ?_, ?_⟩
  · rw [mem_admissiblePlasmaConsSet, fluidIonBlock_fin18OfBlocks, fluidElectronBlock_fin18OfBlocks]
    exact ⟨⟨sampleFluidPrim, admissibleFluidPrim_sampleFluidPrim, rfl⟩,
      ⟨sampleFluidPrim, admissibleFluidPrim_sampleFluidPrim, rfl⟩⟩
  · rw [dotProduct_plasmaEntropyVar_plasmaSource_eq]
    simp only [U, fluidIonBlock_fin18OfBlocks, fluidElectronBlock_fin18OfBlocks,
      maxwellBlock_fin18OfBlocks, fluidPrimOfCons_fluidConsOfPrim (γ := 4 / 3)
        ⟨by norm_num, by norm_num⟩ admissibleFluidPrim_sampleFluidPrim,
      currentDensity_zero, currentDensity_one, currentDensity_two,
      lorentzFactor_sampleFluidPrim, sampleFluidPrim_zero, sampleFluidPrim_one,
      sampleFluidPrim_two, sampleFluidPrim_three]; norm_num

private lemma plasmaSource_zero_samplePlasmaCons :
    plasmaSource (4 / 3) (4 / 3) 0 0 1 samplePlasmaCons = 0 := by
  have hfi : fluidSource (4 / 3) 0 (fluidIonBlock samplePlasmaCons)
      (maxwellBlock samplePlasmaCons) = 0 := by
    rw [fluidSource_def, fluidSourcePrim_def]; dsimp only; ext k; fin_cases k <;> simp [zero_mul]
  have hfe : fluidSource (4 / 3) 0 (fluidElectronBlock samplePlasmaCons)
      (maxwellBlock samplePlasmaCons) = 0 := by
    simpa only [samplePlasmaCons_def, fluidIonBlock_fin18OfBlocks,
      fluidElectronBlock_fin18OfBlocks] using hfi
  have hfm : maxwellSource (4 / 3) (4 / 3) 0 0 1 (fluidIonBlock samplePlasmaCons)
      (fluidElectronBlock samplePlasmaCons) = 0 := by
    rw [maxwellSource_def, maxwellSourcePrim_def, currentDensity_def, chargeDensity_def]
    dsimp only; ext k; fin_cases k <;> simp [zero_mul]
  rw [plasmaSource_def]; dsimp only; rw [hfi, hfe, hfm]
  ext k; simp only [fin18OfBlocks_def]; split_ifs <;> rfl

/-- Non-vacuity witness showing the hypotheses of `plasmaIonEntropy_conservation_1d` and
`plasmaIonSpecificEntropy_advection_1d` are jointly satisfiable on `samplePlasmaCons`. -/
theorem propEntropy_nonvacuous_witness :
    let U : ℝ → ℝ → Fin 18 → ℝ := fun _ _ ↦ samplePlasmaCons
    deriv (fun τ ↦ fluidEntropy (4 / 3) (fluidIonBlock (U τ 0))) 0 +
      deriv (fun ξ ↦ fluidEntropyFluxX (4 / 3) (fluidIonBlock (U 0 ξ))) 0 = 0 :=
  plasmaIonEntropy_conservation_1d (ri := 0) (re := 0) (χ := 1) (κ := 1)
    (U := fun _ _ ↦ samplePlasmaCons) ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
    samplePlasmaCons_mem_admissiblePlasmaConsSet (differentiableAt_const _)
    (differentiableAt_const _)
    (by simp only [deriv_const, add_zero, plasmaSource_zero_samplePlasmaCons])

/-- Witness showing the weak ion entropy inequality `SatisfiesLaxEntropyIneqOn` holds on
`(0, ∞) × ℝ` for the constant state `samplePlasmaCons`. -/
theorem samplePlasmaCons_satisfiesLaxEntropyIneqOn :
    SatisfiesLaxEntropyIneqOn (Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set ℝ))
      (fun u ↦ fluidEntropy (4 / 3) (fluidIonBlock u))
      (fun u ↦ fluidEntropyFluxX (4 / 3) (fluidIonBlock u)) (fun _ ↦ samplePlasmaCons) :=
  plasmaIonEntropy_satisfiesLaxEntropyIneqOn_of_smooth (ri := 0) (re := 0) (χ := 1) (κ := 1)
    ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ (isOpen_Ioi.prod isOpen_univ)
    (U := fun _ _ ↦ samplePlasmaCons) (fun _ _ _ ↦ samplePlasmaCons_mem_admissiblePlasmaConsSet)
    contDiffOn_const
    (fun _ _ _ ↦ by simp only [deriv_const, add_zero, plasmaSource_zero_samplePlasmaCons])

end NonVacuity

end Papers.arxiv_2310_09566
