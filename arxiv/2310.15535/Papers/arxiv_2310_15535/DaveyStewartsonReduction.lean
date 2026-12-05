module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonio J. Pan-Collantes, "Integrable
   (3+1)-dimensional generalization for dispersionless Davey--Stewartson system",
   arXiv:2310.15535 (v1), https://arxiv.org/abs/2310.15535, DOI:
   https://doi.org/10.1007/s12346-024-01009-9. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2310_15535.Defs
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Dispersionless Davey--Stewartson Reduction, Potential Lifting, and Witnesses

Equivalence of the $(2+1)$D dispersionless Davey--Stewartson systems, Remark 1's Hamiltonian Lax
reduction, Theorem 1 Part 2 ($z$-independent reduction `nuevo4D` to `nuevo3D`, `SUW` bridge, and
elimination to `dDS`), converse Poincaré lifting on boxes to `nuevo4D` with compatible Lax pairs,
and a global smooth non-constant `dDS` witness, under standard Lean axioms.

## Main results
* `isDDSOn_of_isDDSSystemOn`, `isDDSSystemOn_of_isDDSOn`: equivalence of $(2+1)$D dDS systems.
* `remark_one_hamiltonian_lax_reduction`,
  `isNuevo4DSolutionOn_zIndep_one_iff_isNuevo3DSolutionOn`,
  `isNuevo3DSolutionOn_implies_hamiltonian_lax`,
  `isNuevo3DSolutionOn_implies_contact_zeroCurvature`, `isNuevo3DSolutionOn_implies_contact_lax`.
* `isNuevo3DSolutionOn_sub_iff_isSUWSolutionOn`, `suw_eq_rearranged_eq19`, `suw_diff_x_eq20`,
  `isDDSOn_of_isSUWSolutionOn`: substitution equivalence at $c = -1$ and reduction to `dDS`.
* `box3`, `boxPotential`, `exists_isSUWSolutionOn_of_isDDSOn`, `isDDSOn_lifts_to_nuevo4D`,
  `exists_nonconstant_dDS_witness`: box lifting and global non-constant witness on $\mathbb{R}^3$.

## Source correspondence
`arXiv:2310.15535v1`: Sec. 2 eqs. (8)--(10) and Sec. 4 Thm. 1 Part 2 eqs. (16)--(21).

## Formalization Notes
None.
-/

public section
noncomputable section
namespace Papers.arxiv_2310_15535

open PaperLib MeasureTheory Topology
open scoped ContDiff Interval

local notation "cS" => TauCeti.CoordinateSpace
local notation "cD" => TauCeti.coordinateDeriv

private def coordCLM (d : ℕ) (j : Fin d) : cS d →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj j).comp
    (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin d ↦ ℝ).toContinuousLinearMap

private def liftZ0 : cS 3 →L[ℝ] cS 4 :=
  (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 4 ↦ ℝ).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi ![coordCLM 3 0, coordCLM 3 1, 0, coordCLM 3 2])

private lemma dropZ3_liftZ0 (η : cS 3) : dropZ3 (liftZ0 η) = η := by
  ext i; fin_cases i <;> simp [dropZ3_apply, liftZ0, coordCLM]

private lemma diffAt_c2 {d : ℕ} {Ω : Set (cS d)} (hΩ : IsOpen Ω) {f : cS d → ℝ}
    (hf : ContDiffOn ℝ 2 f Ω) {q : cS d} (hq : q ∈ Ω) : DifferentiableAt ℝ f q :=
  (hf.contDiffAt (hΩ.mem_nhds hq)).differentiableAt two_ne_zero

private lemma contDiffOn_cd {d : ℕ} {Ω : Set (cS d)} (hΩ : IsOpen Ω) {m : WithTop ℕ∞}
    {f : cS d → ℝ} (hf : ContDiffOn ℝ m f Ω) (n : ℕ∞) (i : Fin d)
    (hmn : (n : WithTop ℕ∞) + 1 = m := by norm_num) :
    ContDiffOn ℝ (n : WithTop ℕ∞) (cD [i] f) Ω :=
  ContactLaxPair.contDiffOn_coordinateDeriv_singleton hΩ (hmn ▸ hf) i

private lemma diffAt_cd_c2 {d : ℕ} {Ω : Set (cS d)} (hΩ : IsOpen Ω) {f : cS d → ℝ}
    (hf : ContDiffOn ℝ 2 f Ω) (i : Fin d) {q : cS d} (hq : q ∈ Ω) :
    DifferentiableAt ℝ (cD [i] f) q :=
  ((contDiffOn_cd hΩ hf 1 i).contDiffAt (hΩ.mem_nhds hq)).differentiableAt one_ne_zero

private lemma diffAt_div {d : ℕ} {f g : cS d → ℝ} {q : cS d}
    (hf : DifferentiableAt ℝ f q) (hg : DifferentiableAt ℝ g q) (hq : g q ≠ 0) :
    DifferentiableAt ℝ (fun r ↦ f r / g r) q := by
  simp only [div_eq_mul_inv]; exact hf.fun_mul (hg.fun_inv hq)

private lemma contDiff_vec3 {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {n : WithTop ℕ∞} {f₀ f₁ f₂ : H → ℝ} (h0 : ContDiff ℝ n f₀) (h1 : ContDiff ℝ n f₁)
    (h2 : ContDiff ℝ n f₂) :
    ContDiff ℝ n (fun p ↦ (WithLp.toLp 2 ![f₀ p, f₁ p, f₂ p] : cS 3)) :=
  (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 ↦ ℝ).symm.contDiff.comp
    (contDiff_pi.mpr fun i ↦ by fin_cases i <;> assumption)

private lemma hasDerivAt_line {f : cS 3 → ℝ} {η : cS 3} {i : Fin 3}
    (hf : DifferentiableAt ℝ f η) :
    HasDerivAt (fun t : ℝ ↦ f (η + t • (EuclideanSpace.single i (1 : ℝ) : cS 3)))
      (cD [i] f η) 0 := by
  have hl : HasDerivAt (fun t : ℝ ↦ η + t • (EuclideanSpace.single i (1 : ℝ) : cS 3))
      (EuclideanSpace.single i 1) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const _).const_add η
  rw [TauCeti.coordinateDeriv_cons, TauCeti.coordinateDeriv_nil]
  exact (by simpa using hf.hasFDerivAt : HasFDerivAt f (fderiv ℝ f η)
    (η + (0 : ℝ) • (EuclideanSpace.single i (1 : ℝ) : cS 3))).comp_hasDerivAt 0 hl

private lemma cd_eq_of_hasDerivAt_line {f : cS 3 → ℝ} {η : cS 3} {i : Fin 3} {d : ℝ}
    (hf : DifferentiableAt ℝ f η)
    (hd : HasDerivAt (fun t : ℝ ↦ f (η + t • (EuclideanSpace.single i (1 : ℝ) : cS 3))) d 0) :
    cD [i] f η = d :=
  (hasDerivAt_line hf).unique hd

private lemma hasDerivAt_coord1 {f : cS 3 → ℝ} {x₀ y₀ t₀ : ℝ}
    (hf : DifferentiableAt ℝ f (WithLp.toLp 2 ![x₀, y₀, t₀])) :
    HasDerivAt (fun y ↦ f (WithLp.toLp 2 ![x₀, y, t₀]))
      (cD [1] f (WithLp.toLp 2 ![x₀, y₀, t₀])) y₀ := by
  have heq : (fun y : ℝ ↦ (WithLp.toLp 2 ![x₀, y, t₀] : cS 3)) =
      fun y : ℝ ↦ WithLp.toLp 2 ![x₀, 0, t₀] + y • EuclideanSpace.single 1 1 := by
    funext y; ext j; fin_cases j <;> simp
  rw [TauCeti.coordinateDeriv_cons, TauCeti.coordinateDeriv_nil]
  refine hf.hasFDerivAt.comp_hasDerivAt y₀ ?_
  rw [heq]; simpa using ((hasDerivAt_id y₀).smul_const
    (EuclideanSpace.single 1 (1 : ℝ) : cS 3)).const_add (WithLp.toLp 2 ![x₀, 0, t₀])

/-! ### Equivalence of `(2+1)`D dispersionless Davey--Stewartson systems -/

/-- Equivalence (9) $\implies$ (10): eliminating $\phi$ from the three-field $(2+1)$D dDS system
yields the two-field $(2+1)$D dDS system when $S$ is $C^3$ on an open set $\Omega_3$. -/
theorem isDDSOn_of_isDDSSystemOn {δ : ℝ} {U S φ : cS 3 → ℝ} {Ω₃ : Set (cS 3)}
    (hΩ₃ : IsOpen Ω₃) (hS3 : ContDiffOn ℝ 3 S Ω₃) (hsys : IsDDSSystemOn δ U S φ Ω₃) :
    IsDDSOn δ U S Ω₃ := by
  rw [isDDSSystemOn_iff] at hsys; rcases hsys with ⟨hδ, hU, _, _, heq⟩
  rw [isDDSOn_iff]; refine ⟨hδ, hU, hS3, fun η hη ↦ ⟨(heq η hη).1, ?_⟩⟩
  have hev : φ =ᶠ[nhds η]
      ((1 / δ) • fun r ↦ cD [2] S r + cD [0] S r ^ 2 + cD [1] S r ^ 2) := by
    filter_upwards [hΩ₃.mem_nhds hη] with r hr
    have h2 := (heq r hr).2.1; change φ r = (1 / δ) * _; field_simp [hδ]; linarith
  have h01 : cD [0] (cD [1] φ) η =
      (1 / δ) * cD [0] (cD [1] (fun r ↦ cD [2] S r + cD [0] S r ^ 2 + cD [1] S r ^ 2)) η := by
    simpa [TauCeti.coordinateDeriv_const_smul] using
      ((hev.coordinateDeriv [1]).coordinateDeriv [0]).eq_of_nhds
  have h3 := (heq η hη).2.2; rwa [h01] at h3

/-- Equivalence (10) $\implies$ (9): any solution $(U, S)$ of the reduced $(2+1)$D dDS system
satisfies the three-field system with $\phi = \delta^{-1}(S_t + S_x^2 + S_y^2)$. -/
theorem isDDSSystemOn_of_isDDSOn {δ : ℝ} {U S : cS 3 → ℝ} {Ω₃ : Set (cS 3)}
    (hΩ₃ : IsOpen Ω₃) (hdds : IsDDSOn δ U S Ω₃) :
    IsDDSSystemOn δ U S
      (fun r ↦ (1 / δ) * (cD [2] S r + cD [0] S r ^ 2 + cD [1] S r ^ 2)) Ω₃ := by
  rw [isDDSOn_iff] at hdds; rcases hdds with ⟨hδ, hU, hS3, heq⟩
  have hφ : ContDiffOn ℝ 2
      (fun r ↦ (1 / δ) * (cD [2] S r + cD [0] S r ^ 2 + cD [1] S r ^ 2)) Ω₃ :=
    contDiffOn_const.mul
      (((contDiffOn_cd hΩ₃ hS3 2 2).add ((contDiffOn_cd hΩ₃ hS3 2 0).pow 2)).add
        ((contDiffOn_cd hΩ₃ hS3 2 1).pow 2))
  rw [isDDSSystemOn_iff]; refine ⟨hδ, hU, hS3.of_le (by norm_num), hφ, fun η hη ↦ ?_⟩
  refine ⟨(heq η hη).1, by field_simp [hδ]; ring, ?_⟩
  have hpull : cD [0] (cD [1] (fun r ↦ (1 / δ) * (cD [2] S r + cD [0] S r ^ 2 + cD [1] S r ^ 2)))
      η = (1 / δ) * cD [0] (cD [1] (fun r ↦ cD [2] S r + cD [0] S r ^ 2 + cD [1] S r ^ 2)) η := by
    change cD [0] (cD [1] ((1 / δ) • fun r ↦ cD [2] S r + cD [0] S r ^ 2 + cD [1] S r ^ 2)) η = _
    simp [TauCeti.coordinateDeriv_const_smul]
  rw [hpull]; exact (heq η hη).2

/-! ### Remark 1 and $z$-independent reduction to `(2+1)`D -/

/-- **Remark 1** (`arXiv:2310.15535v1`, Section 2, eq. (8)): a $z$-independent contact Lax pair
reduces to a $(2+1)$D symplectic Hamiltonian Lax pair. -/
theorem remark_one_hamiltonian_lax_reduction {f₀ g₀ : cS 4 → ℝ} {Ω₄ : Set (cS 4)}
    (hΩ₄ : IsOpen Ω₄) (hf₀ : ContDiffOn ℝ 2 f₀ Ω₄) (hg₀ : ContDiffOn ℝ 2 g₀ Ω₄)
    (hcompat : ContactLaxPair.IsCompatibleContactLaxPairOn
      (f₀ ∘ ContactLaxPair.dropZSpectralProj) (g₀ ∘ ContactLaxPair.dropZSpectralProj)
      (ContactLaxPair.dropZSpectralProj ⁻¹' Ω₄)) :
    ContactLaxPair.IsCompatibleHamiltonianLaxPairOn f₀ g₀ Ω₄ :=
  (ContactLaxPair.isCompatibleHamiltonianLaxPairOn_of_contact_pullback hΩ₄ hf₀ hg₀ hcompat).2

private lemma cd_comp_dropZ3_zero {f : cS 3 → ℝ} (ξ : cS 4) :
    cD [2] (fun r ↦ f (dropZ3 r)) ξ = 0 :=
  ContactLaxPair.coordinateDeriv_singleton_comp_clm_of_map_single_eq_zero dropZ3 f ξ 2
    dropZ3_single_two

private lemma cd_comp_dropZ3_eq {f : cS 3 → ℝ} {Ω₃ : Set (cS 3)} (hΩ₃ : IsOpen Ω₃)
    (hf : ContDiffOn ℝ 2 f Ω₃) {ξ : cS 4} (hξ : dropZ3 ξ ∈ Ω₃) :
    cD [0] (fun r ↦ f (dropZ3 r)) ξ = cD [0] f (dropZ3 ξ) ∧
      cD [1] (fun r ↦ f (dropZ3 r)) ξ = cD [1] f (dropZ3 ξ) ∧
      cD [3] (fun r ↦ f (dropZ3 r)) ξ = cD [2] f (dropZ3 ξ) := by
  have df := diffAt_c2 hΩ₃ hf hξ
  have h (a : Fin 4) (b : Fin 3)
      (hab : dropZ3 (EuclideanSpace.single a 1) = EuclideanSpace.single b 1) :=
    ContactLaxPair.coordinateDeriv_singleton_comp_clm_of_map_single_eq_single dropZ3 a b hab df
  exact ⟨h 0 0 dropZ3_single_zero, h 1 1 dropZ3_single_one, h 3 2 dropZ3_single_three⟩

/-- Imposing $z$-independence and $r = 1$ reduces the $(3+1)$D system `IsNuevo4DSolutionOn`
equivalently to the $(2+1)$D five-field system `IsNuevo3DSolutionOn`. -/
theorem isNuevo4DSolutionOn_zIndep_one_iff_isNuevo3DSolutionOn {c : ℝ} {u v w q s : cS 3 → ℝ}
    {Ω₃ : Set (cS 3)} (hΩ₃ : IsOpen Ω₃) :
    IsNuevo4DSolutionOn c (fun ξ ↦ u (dropZ3 ξ)) (fun ξ ↦ v (dropZ3 ξ))
        (fun ξ ↦ w (dropZ3 ξ)) (fun _ ↦ 1) (fun ξ ↦ q (dropZ3 ξ)) (fun ξ ↦ s (dropZ3 ξ))
        (zLift4 Ω₃) ↔
      IsNuevo3DSolutionOn c u v w q s Ω₃ := by
  have hmaps : Set.MapsTo dropZ3 (zLift4 Ω₃) Ω₃ := fun _ h ↦ (mem_zLift4 _ _).mp h
  have hmapsL : Set.MapsTo liftZ0 Ω₃ (zLift4 Ω₃) := fun η hη ↦ by
    rw [mem_zLift4, dropZ3_liftZ0]; exact hη
  constructor
  · intro h4; rw [isNuevo4DSolutionOn_iff] at h4
    rcases h4 with ⟨hu4, hv4, hw4, _, hq4, hs4, hv0, heq4⟩
    have pull {f : cS 3 → ℝ} (hf : ContDiffOn ℝ 2 (fun ξ ↦ f (dropZ3 ξ)) (zLift4 Ω₃)) :
        ContDiffOn ℝ 2 f Ω₃ := by
      simpa [Function.comp_def, dropZ3_liftZ0] using hf.comp liftZ0.contDiff.contDiffOn hmapsL
    have hu := pull hu4; have hv := pull hv4; have hw := pull hw4
    have hq := pull hq4; have hs := pull hs4
    rw [isNuevo3DSolutionOn_iff]; refine ⟨hu, hv, hw, hq, hs, fun η hη ↦ ?_, fun η hη ↦ ?_⟩
    · simpa [dropZ3_liftZ0] using hv0 (liftZ0 η) (hmapsL hη)
    · have h4η := heq4 (liftZ0 η) (hmapsL hη)
      have hη' : dropZ3 (liftZ0 η) ∈ Ω₃ := by rw [dropZ3_liftZ0]; exact hη
      have c {f} (hf : ContDiffOn ℝ 2 f Ω₃) := cd_comp_dropZ3_eq hΩ₃ hf hη'
      simp only [cd_comp_dropZ3_zero, ContactLaxPair.coordinateDeriv_singleton_const,
        dropZ3_liftZ0, (c hu).1, (c hu).2.2, (c hv).1, (c hv).2.1, (c hv).2.2, (c hw).1,
        (c hw).2.1, (c hq).1, (c hq).2.1, (c hs).1, (c hs).2.1, mul_zero, sub_zero, add_zero,
        mul_one] at h4η
      exact ⟨by linarith [h4η.1], by linarith [h4η.2.1], by linarith [h4η.2.2.1],
        by linarith [h4η.2.2.2.2.1], by linarith [h4η.2.2.2.2.2]⟩
  · intro h3; rw [isNuevo3DSolutionOn_iff] at h3; rcases h3 with ⟨hu, hv, hw, hq, hs, hv0, heq3⟩
    rw [isNuevo4DSolutionOn_iff]
    refine ⟨hu.comp contDiff_dropZ3.contDiffOn hmaps, hv.comp contDiff_dropZ3.contDiffOn hmaps,
      hw.comp contDiff_dropZ3.contDiffOn hmaps, contDiffOn_const,
      hq.comp contDiff_dropZ3.contDiffOn hmaps, hs.comp contDiff_dropZ3.contDiffOn hmaps,
      fun ξ hξ ↦ hv0 _ (hmaps hξ), fun ξ hξ ↦ ?_⟩
    have hξ' := hmaps hξ; have h3ξ := heq3 (dropZ3 ξ) hξ'
    have c {f} (hf : ContDiffOn ℝ 2 f Ω₃) := cd_comp_dropZ3_eq hΩ₃ hf hξ'
    simp only [cd_comp_dropZ3_zero, ContactLaxPair.coordinateDeriv_singleton_const,
      (c hu).1, (c hu).2.2, (c hv).1, (c hv).2.1, (c hv).2.2, (c hw).1, (c hw).2.1, (c hq).1,
      (c hq).2.1, (c hs).1, (c hs).2.1, mul_zero, sub_zero, add_zero, mul_one]
    exact ⟨by linarith [h3ξ.1], by linarith [h3ξ.2.1], by linarith [h3ξ.2.2.1], trivial,
      by linarith [h3ξ.2.2.2.1], by linarith [h3ξ.2.2.2.2]⟩

private lemma dropP3_single_castSucc (μ : Fin 3) :
    dropP3 (EuclideanSpace.single μ.castSucc 1) = EuclideanSpace.single μ 1 := by
  fin_cases μ <;> simp [dropP3_single_zero, dropP3_single_one, dropP3_single_two]

private lemma cd_dropP3_castSucc {f : cS 3 → ℝ} {Ω₃ : Set (cS 3)} (hΩ₃ : IsOpen Ω₃)
    (hf : ContDiffOn ℝ 2 f Ω₃) {η : cS 4} (hy : dropP3 η ∈ Ω₃) (μ : Fin 3) :
    cD [μ.castSucc] (fun r ↦ f (dropP3 r)) η = cD [μ] f (dropP3 η) :=
  ContactLaxPair.coordinateDeriv_singleton_comp_clm_of_map_single_eq_single dropP3
    μ.castSucc μ (dropP3_single_castSucc μ) (diffAt_c2 hΩ₃ hf hy)

private lemma cd_dropP3_three (f : cS 3 → ℝ) (η : cS 4) :
    cD [3] (fun r ↦ f (dropP3 r)) η = 0 :=
  ContactLaxPair.coordinateDeriv_singleton_comp_clm_of_map_single_eq_zero dropP3 f η 3
    dropP3_single_three

private lemma cd_nuevo3DF {u v : cS 3 → ℝ} {Ω₃ : Set (cS 3)} (hΩ₃ : IsOpen Ω₃)
    (hu : ContDiffOn ℝ 2 u Ω₃) (hv : ContDiffOn ℝ 2 v Ω₃) {η : cS 4} (hη : η ∈ spectralLift3 Ω₃) :
    (∀ μ : Fin 3, cD [μ.castSucc] (nuevo3DF u v) η =
        cD [μ] u (dropP3 η) + cD [μ] v (dropP3 η) / η 3) ∧
      cD [3] (nuevo3DF u v) η = -v (dropP3 η) / η 3 ^ 2 := by
  have hy := (mem_spectralLift3 _ _).mp hη |>.1; have hp := (mem_spectralLift3 _ _).mp hη |>.2
  have du' : DifferentiableAt ℝ (fun r ↦ u (dropP3 r)) η :=
    (diffAt_c2 hΩ₃ hu hy).comp η dropP3.differentiableAt
  have dv' : DifferentiableAt ℝ (fun r ↦ v (dropP3 r)) η :=
    (diffAt_c2 hΩ₃ hv hy).comp η dropP3.differentiableAt
  have dp : DifferentiableAt ℝ (fun r : cS 4 ↦ r 3) η := (coordCLM 4 3).differentiableAt
  have hstep (a : Fin 4) : cD [a] (nuevo3DF u v) η =
      cD [a] (fun r ↦ u (dropP3 r)) η + cD [a] (fun r ↦ v (dropP3 r)) η / η 3 -
        v (dropP3 η) * (if (3 : Fin 4) = a then 1 else 0) / η 3 ^ 2 := by
    rw [nuevo3DF_def, ContactLaxPair.coordinateDeriv_singleton_add a du' (diffAt_div dv' dp hp),
      ContactLaxPair.coordinateDeriv_singleton_div a dv' dp hp,
      ContactLaxPair.coordinateDeriv_singleton_coord]; field_simp [hp]; ring
  constructor
  · intro μ; have hne : (3 : Fin 4) ≠ μ.castSucc := (Fin.castSucc_lt_last μ).ne'
    rw [hstep μ.castSucc, cd_dropP3_castSucc hΩ₃ hu hy μ, cd_dropP3_castSucc hΩ₃ hv hy μ]
    simp [hne]
  · rw [hstep 3, cd_dropP3_three u η, cd_dropP3_three v η]; simp [neg_div]

private lemma cd_nuevo3DG {c : ℝ} {v w q s : cS 3 → ℝ} {Ω₃ : Set (cS 3)} (hΩ₃ : IsOpen Ω₃)
    (hv : ContDiffOn ℝ 2 v Ω₃) (hw : ContDiffOn ℝ 2 w Ω₃) (hq : ContDiffOn ℝ 2 q Ω₃)
    (hs : ContDiffOn ℝ 2 s Ω₃) {η : cS 4} (hη : η ∈ spectralLift3 Ω₃) :
    (∀ μ : Fin 3, cD [μ.castSucc] (nuevo3DG c v w q s) η =
        cD [μ] w (dropP3 η) * η 3 + cD [μ] s (dropP3 η) + cD [μ] q (dropP3 η) / η 3 +
          2 * c * v (dropP3 η) * cD [μ] v (dropP3 η) / η 3 ^ 2) ∧
      cD [3] (nuevo3DG c v w q s) η = 2 * η 3 + w (dropP3 η) - q (dropP3 η) / η 3 ^ 2 -
        2 * c * v (dropP3 η) ^ 2 / η 3 ^ 3 := by
  have hy := (mem_spectralLift3 _ _).mp hη |>.1; have hp := (mem_spectralLift3 _ _).mp hη |>.2
  have hp2 : η 3 ^ 2 ≠ 0 := pow_ne_zero 2 hp
  have dcomp {f : cS 3 → ℝ} (hf : ContDiffOn ℝ 2 f Ω₃) :
      DifferentiableAt ℝ (fun r ↦ f (dropP3 r)) η :=
    (diffAt_c2 hΩ₃ hf hy).comp η dropP3.differentiableAt
  have dv' := dcomp hv; have dw' := dcomp hw; have dq' := dcomp hq; have ds' := dcomp hs
  have dp : DifferentiableAt ℝ (fun r : cS 4 ↦ r 3) η := (coordCLM 4 3).differentiableAt
  have dp2 := dp.fun_pow 2
  have dcv2 := (differentiableAt_const c).fun_mul (dv'.fun_pow 2)
  have cA := @ContactLaxPair.coordinateDeriv_singleton_add 4 ℝ _ _
  have cD' := @ContactLaxPair.coordinateDeriv_singleton_div 4; have cP :=
    @ContactLaxPair.coordinateDeriv_singleton_pow 4
  have hstep (a : Fin 4) : cD [a] (nuevo3DG c v w q s) η =
      (2 * η 3 + w (dropP3 η) - q (dropP3 η) / η 3 ^ 2 -
          2 * c * v (dropP3 η) ^ 2 / η 3 ^ 3) * (if (3 : Fin 4) = a then 1 else 0) +
        cD [a] (fun r ↦ w (dropP3 r)) η * η 3 + cD [a] (fun r ↦ s (dropP3 r)) η +
        cD [a] (fun r ↦ q (dropP3 r)) η / η 3 +
        2 * c * v (dropP3 η) * cD [a] (fun r ↦ v (dropP3 r)) η / η 3 ^ 2 := by
    rw [nuevo3DG_def, cA a (((dp2.fun_add (dw'.fun_mul dp)).fun_add ds').fun_add
          (diffAt_div dq' dp hp)) (diffAt_div dcv2 dp2 hp2),
      cA a ((dp2.fun_add (dw'.fun_mul dp)).fun_add ds') (diffAt_div dq' dp hp),
      cA a (dp2.fun_add (dw'.fun_mul dp)) ds', cA a dp2 (dw'.fun_mul dp), cP a dp 2,
      ContactLaxPair.coordinateDeriv_singleton_mul a dw' dp, cD' a dq' dp hp, cD' a dcv2 dp2 hp2,
      show (fun r ↦ c * v (dropP3 r) ^ 2) = fun r ↦ c • (v (dropP3 r) ^ 2) from rfl,
      ContactLaxPair.coordinateDeriv_singleton_const_smul, cP a dv' 2, cP a dp 2,
      ContactLaxPair.coordinateDeriv_singleton_coord]
    simp only [smul_eq_mul]; field_simp [hp]; ring
  constructor
  · intro μ; have hne : (3 : Fin 4) ≠ μ.castSucc := (Fin.castSucc_lt_last μ).ne'
    rw [hstep μ.castSucc, cd_dropP3_castSucc hΩ₃ hw hy μ, cd_dropP3_castSucc hΩ₃ hs hy μ,
      cd_dropP3_castSucc hΩ₃ hq hy μ, cd_dropP3_castSucc hΩ₃ hv hy μ]; simp [hne]
  · rw [hstep 3, cd_dropP3_three w η, cd_dropP3_three s η, cd_dropP3_three q η,
      cd_dropP3_three v η]; simp

private lemma hamiltonianZeroCurvature_nuevo3D_eq_zero {c : ℝ} {u v w q s : cS 3 → ℝ}
    {Ω₃ : Set (cS 3)} (hΩ₃ : IsOpen Ω₃) (hsol : IsNuevo3DSolutionOn c u v w q s Ω₃)
    {η : cS 4} (hη : η ∈ spectralLift3 Ω₃) :
    ContactLaxPair.hamiltonianZeroCurvature (nuevo3DF u v) (nuevo3DG c v w q s) η = 0 := by
  rw [isNuevo3DSolutionOn_iff] at hsol; rcases hsol with ⟨hu, hv, hw, hq, hs, hv0, heq⟩
  have hy := (mem_spectralLift3 _ _).mp hη |>.1; have hp := (mem_spectralLift3 _ _).mp hη |>.2
  have hvη := hv0 _ hy
  obtain ⟨hf_sp, hf_p⟩ := cd_nuevo3DF hΩ₃ hu hv hη
  obtain ⟨hg_sp, hg_p⟩ := cd_nuevo3DG hΩ₃ hv hw hq hs hη
  have hf2 : cD [2] (nuevo3DF u v) η = _ := hf_sp 2
  have hf0 : cD [0] (nuevo3DF u v) η = _ := hf_sp 0
  have hg1 : cD [1] (nuevo3DG c v w q s) η = _ := hg_sp 1
  have hg0 : cD [0] (nuevo3DG c v w q s) η = _ := hg_sp 0
  obtain ⟨e1, e2, e3, e4, e5⟩ := heq (dropP3 η) hy
  rw [ContactLaxPair.hamiltonianZeroCurvature_apply, ContactLaxPair.poissonBracketXP_apply,
    hf2, hg1, hf_p, hg0, hg_p, hf0, e1, e2, e3, e4, e5]; field_simp [hp, hvη]; ring

/-- Any solution of `IsNuevo3DSolutionOn` yields a compatible Hamiltonian Lax pair. -/
theorem isNuevo3DSolutionOn_implies_hamiltonian_lax {c : ℝ} {u v w q s : cS 3 → ℝ}
    {Ω₃ : Set (cS 3)} (hΩ₃ : IsOpen Ω₃) (hsol : IsNuevo3DSolutionOn c u v w q s Ω₃) :
    ContactLaxPair.IsCompatibleHamiltonianLaxPairOn (nuevo3DF u v) (nuevo3DG c v w q s)
      (spectralLift3 Ω₃) := by
  have hsol' := hsol; rw [isNuevo3DSolutionOn_iff] at hsol'
  rcases hsol' with ⟨hu, hv, hw, hq, hs, _, _⟩
  exact ContactLaxPair.isCompatibleHamiltonianLaxPairOn_of_hamiltonianZeroCurvature_eq_zero
    (isOpen_spectralLift3 hΩ₃) (contDiffOn_nuevo3DF hu hv) (contDiffOn_nuevo3DG hv hw hq hs)
    fun _ hη ↦ hamiltonianZeroCurvature_nuevo3D_eq_zero hΩ₃ hsol hη

private lemma contactZeroCurvature_comp_dropZSpectralProj {f₀ g₀ : cS 4 → ℝ} {Ω₄ : Set (cS 4)}
    (hΩ₄ : IsOpen Ω₄) (hf₀ : ContDiffOn ℝ 2 f₀ Ω₄) (hg₀ : ContDiffOn ℝ 2 g₀ Ω₄) {ξ : cS 5}
    (hξ : ContactLaxPair.dropZSpectralProj ξ ∈ Ω₄) :
    ContactLaxPair.contactZeroCurvature (f₀ ∘ ContactLaxPair.dropZSpectralProj)
        (g₀ ∘ ContactLaxPair.dropZSpectralProj) ξ =
      ContactLaxPair.hamiltonianZeroCurvature f₀ g₀ (ContactLaxPair.dropZSpectralProj ξ) := by
  let π := ContactLaxPair.dropZSpectralProj
  have df := diffAt_c2 hΩ₄ hf₀ hξ; have dg := diffAt_c2 hΩ₄ hg₀ hξ
  have hs (a : Fin 5) (b : Fin 4) {h : cS 4 → ℝ} (dh : DifferentiableAt ℝ h (π ξ))
      (hab : π (EuclideanSpace.single a 1) = EuclideanSpace.single b 1 := by
        ext i; fin_cases i <;> simp [π, ContactLaxPair.dropZSpectralProj_def]) :
      cD [a] (h ∘ π) ξ = cD [b] h (π ξ) :=
    ContactLaxPair.coordinateDeriv_singleton_comp_clm_of_map_single_eq_single π a b hab dh
  have hs2 : π (EuclideanSpace.single 2 1) = 0 := by
    ext i; fin_cases i <;> simp [π, ContactLaxPair.dropZSpectralProj_def]
  have hz2 (h : cS 4 → ℝ) : cD [2] (h ∘ π) ξ = 0 :=
    ContactLaxPair.coordinateDeriv_singleton_comp_clm_of_map_single_eq_zero π h ξ 2 hs2
  rw [ContactLaxPair.contactZeroCurvature_apply, ContactLaxPair.contactBracket_apply,
    hs 3 2 df, hs 1 1 dg, hs 4 3 df, hs 0 0 df, hs 4 3 dg, hs 0 0 dg, hz2 f₀, hz2 g₀,
    ContactLaxPair.hamiltonianZeroCurvature_apply, ContactLaxPair.poissonBracketXP_apply]; ring

/-- Any solution of `IsNuevo3DSolutionOn` lifts to a $z$-independent contact Lax pair with
vanishing contact zero-curvature on `spectralLift (zLift4 Ω₃)`. -/
theorem isNuevo3DSolutionOn_implies_contact_zeroCurvature {c : ℝ} {u v w q s : cS 3 → ℝ}
    {Ω₃ : Set (cS 3)} (hΩ₃ : IsOpen Ω₃) (hsol : IsNuevo3DSolutionOn c u v w q s Ω₃) :
    ∀ ξ ∈ spectralLift (zLift4 Ω₃),
      ContactLaxPair.contactZeroCurvature
        (nuevo4DF (fun x ↦ u (dropZ3 x)) (fun x ↦ v (dropZ3 x)))
        (nuevo4DG c (fun x ↦ v (dropZ3 x)) (fun x ↦ w (dropZ3 x)) (fun _ ↦ 1)
          (fun x ↦ q (dropZ3 x)) (fun x ↦ s (dropZ3 x))) ξ = 0 := by
  have hsol' := hsol; rw [isNuevo3DSolutionOn_iff] at hsol'
  rcases hsol' with ⟨hu, hv, hw, hq, hs, _, _⟩
  have hf : nuevo4DF (fun x ↦ u (dropZ3 x)) (fun x ↦ v (dropZ3 x)) =
      nuevo3DF u v ∘ ContactLaxPair.dropZSpectralProj :=
    funext fun ξ ↦ (nuevo3DF_comp_dropZSpectralProj u v ξ).symm
  have hg : nuevo4DG c (fun x ↦ v (dropZ3 x)) (fun x ↦ w (dropZ3 x)) (fun _ ↦ 1)
        (fun x ↦ q (dropZ3 x)) (fun x ↦ s (dropZ3 x)) =
      nuevo3DG c v w q s ∘ ContactLaxPair.dropZSpectralProj :=
    funext fun ξ ↦ (nuevo3DG_comp_dropZSpectralProj c v w q s ξ).symm
  rw [hf, hg]; intro ξ hξ
  have hξ3 : ContactLaxPair.dropZSpectralProj ξ ∈ spectralLift3 Ω₃ := by
    rwa [← dropZSpectralProj_preimage_spectralLift3] at hξ
  rw [contactZeroCurvature_comp_dropZSpectralProj (isOpen_spectralLift3 hΩ₃)
    (contDiffOn_nuevo3DF hu hv) (contDiffOn_nuevo3DG hv hw hq hs) hξ3]
  exact hamiltonianZeroCurvature_nuevo3D_eq_zero hΩ₃ hsol hξ3

/-- Any solution of `IsNuevo3DSolutionOn` lifts to a compatible contact Lax pair on
`spectralLift (zLift4 Ω₃)`. -/
theorem isNuevo3DSolutionOn_implies_contact_lax {c : ℝ} {u v w q s : cS 3 → ℝ}
    {Ω₃ : Set (cS 3)} (hΩ₃ : IsOpen Ω₃) (hsol : IsNuevo3DSolutionOn c u v w q s Ω₃) :
    ContactLaxPair.IsCompatibleContactLaxPairOn
      (nuevo4DF (fun x ↦ u (dropZ3 x)) (fun x ↦ v (dropZ3 x)))
      (nuevo4DG c (fun x ↦ v (dropZ3 x)) (fun x ↦ w (dropZ3 x)) (fun _ ↦ 1)
        (fun x ↦ q (dropZ3 x)) (fun x ↦ s (dropZ3 x)))
      (spectralLift (zLift4 Ω₃)) := by
  have h4 := (isNuevo4DSolutionOn_zIndep_one_iff_isNuevo3DSolutionOn hΩ₃).mpr hsol
  rw [isNuevo4DSolutionOn_iff] at h4; rcases h4 with ⟨hu, hv, hw, hr, hq, hs, _, _⟩
  exact (ContactLaxPair.isCompatibleContactLaxPairOn_iff (isOpen_spectralLift (isOpen_zLift4 hΩ₃))
    (contDiffOn_nuevo4DF hu hv) (contDiffOn_nuevo4DG hv hw hr hq hs)).mpr
    (isNuevo3DSolutionOn_implies_contact_zeroCurvature hΩ₃ hsol)

/-! ### Step 2: substitution equivalence between `nuevo3D` and `SUW` -/

/-- **Theorem 1, Part 2 (substitution step)**: for $\delta \neq 0$ and $U \neq 0$, the
substitution $(u, v, w, q, s) = (S_y, \frac{1}{4}\delta U, -2S_x, -\frac{1}{2}\delta U S_y,
\frac{1}{2}\delta W - S_y^2)$ maps `IsNuevo3DSolutionOn (-1)` onto `IsSUWSolutionOn δ U S W`. -/
theorem isNuevo3DSolutionOn_sub_iff_isSUWSolutionOn {δ : ℝ} (hδ : δ ≠ 0)
    {U S W : cS 3 → ℝ} {Ω₃ : Set (cS 3)} (hΩ₃ : IsOpen Ω₃) (hU : ContDiffOn ℝ 2 U Ω₃)
    (hS : ContDiffOn ℝ 3 S Ω₃) (hW : ContDiffOn ℝ 2 W Ω₃) (hU0 : ∀ η ∈ Ω₃, U η ≠ 0) :
    IsNuevo3DSolutionOn (-1) (subU S) (subV δ U) (subW S) (subQ δ U S) (subS δ S W) Ω₃ ↔
      IsSUWSolutionOn δ U S W Ω₃ := by
  have hu := contDiffOn_subU hΩ₃ hS; have hv := contDiffOn_subV (δ := δ) hU
  have hw := contDiffOn_subW hΩ₃ hS; have hq := contDiffOn_subQ (δ := δ) hΩ₃ hU hS
  have hs := contDiffOn_subS (δ := δ) hΩ₃ hS hW
  have hv0 : ∀ η ∈ Ω₃, subV δ U η ≠ 0 := fun η hη ↦ by
    rw [subV_apply]; exact mul_ne_zero (mul_ne_zero (by norm_num) hδ) (hU0 η hη)
  rw [isNuevo3DSolutionOn_iff, isSUWSolutionOn_iff]
  simp only [hu, hv, hw, hq, hs, hU, hS, hW, true_and]; rw [and_iff_right hv0]
  refine forall₂_congr fun η hη ↦ ?_
  have dU := diffAt_c2 hΩ₃ hU hη; have dW := diffAt_c2 hΩ₃ hW hη
  have dS0 := diffAt_cd_c2 hΩ₃ (hS.of_le (by norm_num)) 0 hη
  have dS1 := diffAt_cd_c2 hΩ₃ (hS.of_le (by norm_num)) 1 hη
  have hcomm12 := ContactLaxPair.coordinateDeriv_pair_comm_of_contDiffOn hΩ₃
    (hS.of_le (by norm_num)) hη 2 1
  have hcomm01 := ContactLaxPair.coordinateDeriv_pair_comm_of_contDiffOn hΩ₃
    (hS.of_le (by norm_num)) hη 0 1
  have hsub_u (i : Fin 3) : cD [i] (subU S) η = cD [i] (cD [1] S) η := by rw [subU_def]
  have hsub_v (i : Fin 3) : cD [i] (subV δ U) η = (1 / 4 : ℝ) * δ * cD [i] U η := by
    rw [subV_def, show (fun r ↦ (1 / 4 : ℝ) * δ * U r) = ((1 / 4 : ℝ) * δ) • U from rfl,
      TauCeti.coordinateDeriv_const_smul, Pi.smul_apply, smul_eq_mul]
  have hsub_w (i : Fin 3) : cD [i] (subW S) η = -2 * cD [i] (cD [0] S) η := by
    rw [subW_def, show (fun r ↦ -2 * cD [0] S r) = (-2 : ℝ) • cD [0] S from rfl,
      TauCeti.coordinateDeriv_const_smul, Pi.smul_apply, smul_eq_mul]
  have hsub_q (i : Fin 3) : cD [i] (subQ δ U S) η =
      -(1 / 2 : ℝ) * δ * (cD [i] U η * cD [1] S η + U η * cD [i] (cD [1] S) η) := by
    rw [subQ_def, show (fun r ↦ -(1 / 2 : ℝ) * δ * U r * cD [1] S r) =
        fun r ↦ (-(1 / 2 : ℝ) * δ) • (U r * cD [1] S r) by ext r; simp [smul_eq_mul, mul_assoc],
      ContactLaxPair.coordinateDeriv_singleton_const_smul,
      ContactLaxPair.coordinateDeriv_singleton_mul i dU dS1, smul_eq_mul]
  have hsub_s (i : Fin 3) : cD [i] (subS δ S W) η =
      (1 / 2 : ℝ) * δ * cD [i] W η - 2 * cD [1] S η * cD [i] (cD [1] S) η := by
    rw [subS_def, ContactLaxPair.coordinateDeriv_singleton_sub i
        ((differentiableAt_const _).fun_mul dW) (dS1.fun_pow 2),
      show (fun r ↦ (1 / 2 : ℝ) * δ * W r) = ((1 / 2 : ℝ) * δ) • W from rfl,
      TauCeti.coordinateDeriv_const_smul, Pi.smul_apply,
      ContactLaxPair.coordinateDeriv_singleton_pow i dS1 2, smul_eq_mul]; norm_num
  have hqv : subQ δ U S η / subV δ U η = -2 * cD [1] S η := by
    rw [subQ_apply, subV_apply]; field_simp [hδ, hU0 η hη]; ring
  rw [hqv, ContactLaxPair.coordinateDeriv_singleton_mul 0 dU dS0,
    ContactLaxPair.coordinateDeriv_singleton_mul 1 dU dS1]
  simp only [hsub_u, hsub_v, hsub_w, hsub_q, hsub_s, subW_apply, subV_apply, hcomm12, hcomm01]
  constructor
  · rintro ⟨e1, e2, _, _, e5⟩
    have hc4 : (1 / 4 : ℝ) * δ ≠ 0 := mul_ne_zero (by norm_num) hδ
    have hc2 : (1 / 2 : ℝ) * δ ≠ 0 := mul_ne_zero (by norm_num) hδ
    exact ⟨mul_left_cancel₀ hc4 (by linarith [e2]), mul_left_cancel₀ hc2 (by linarith [e5]),
      by linarith [e1]⟩
  · rintro ⟨e1, e2, _⟩; refine ⟨by linarith, by rw [e1]; ring, trivial, by ring, by rw [e2]; ring⟩

/-! ### Step 3: `SUW` rearrangements and elimination to `dDS` -/

/-- Rearrangement of the third `SUW` equation (18c) into eq. (19) `\eqref{nuev2c}`. -/
theorem suw_eq_rearranged_eq19 {δ : ℝ} {U S W : cS 3 → ℝ} {Ω₃ : Set (cS 3)} (hΩ₃ : IsOpen Ω₃)
    (hS : ContDiffOn ℝ 3 S Ω₃) {η : cS 3} (hη : η ∈ Ω₃) :
    (cD [1] (cD [2] S) η = -2 * cD [0] S η * cD [1] (cD [0] S) η + (1 / 2 : ℝ) * δ * cD [1] W η -
        2 * cD [1] S η * cD [1] (cD [1] S) η + (1 / 2 : ℝ) * δ * cD [0] U η) ↔
      (cD [1] (cD [2] S) η = -(cD [1] (fun r ↦ cD [0] S r ^ 2) η) -
        (cD [1] (fun r ↦ cD [1] S r ^ 2) η) + (δ / 2) * (cD [1] W η + cD [0] U η)) := by
  have dS0 := diffAt_cd_c2 hΩ₃ (hS.of_le (by norm_num)) 0 hη
  have dS1 := diffAt_cd_c2 hΩ₃ (hS.of_le (by norm_num)) 1 hη
  rw [ContactLaxPair.coordinateDeriv_singleton_pow 1 dS0 2,
    ContactLaxPair.coordinateDeriv_singleton_pow 1 dS1 2]
  norm_num; constructor <;> intro h <;> linarith

/-- Differentiating eq. (19) with respect to $x$ yields eq. (20) `\eqref{nuev3c}`. -/
theorem suw_diff_x_eq20 {δ : ℝ} {U S W : cS 3 → ℝ} {Ω₃ : Set (cS 3)} (hΩ₃ : IsOpen Ω₃)
    (hsuw : IsSUWSolutionOn δ U S W Ω₃) {η : cS 3} (hη : η ∈ Ω₃) :
    cD [0] (cD [1] (fun r ↦ cD [2] S r + cD [0] S r ^ 2 + cD [1] S r ^ 2)) η =
      (δ / 2) * (cD [0] (cD [1] W) η + cD [0] (cD [0] U) η) := by
  rw [isSUWSolutionOn_iff] at hsuw; rcases hsuw with ⟨hU, hS3, hW, heq⟩
  have hev : cD [1] (fun r ↦ cD [2] S r + cD [0] S r ^ 2 + cD [1] S r ^ 2) =ᶠ[nhds η]
      (δ / 2) • (fun r ↦ cD [1] W r + cD [0] U r) := by
    filter_upwards [hΩ₃.mem_nhds hη] with r hr
    have dS2 := diffAt_cd_c2 hΩ₃ (hS3.of_le (by norm_num)) 2 hr
    have dS0 := diffAt_cd_c2 hΩ₃ (hS3.of_le (by norm_num)) 0 hr
    have dS1 := diffAt_cd_c2 hΩ₃ (hS3.of_le (by norm_num)) 1 hr
    rw [ContactLaxPair.coordinateDeriv_singleton_add 1 (dS2.fun_add (dS0.fun_pow 2))
        (dS1.fun_pow 2), ContactLaxPair.coordinateDeriv_singleton_add 1 dS2 (dS0.fun_pow 2)]
    have h19 := (suw_eq_rearranged_eq19 hΩ₃ hS3 hr).mp (heq r hr).2.2
    simp only [Pi.smul_apply, smul_eq_mul]; linarith
  have h0 := (hev.coordinateDeriv [0]).eq_of_nhds
  rw [TauCeti.coordinateDeriv_const_smul, Pi.smul_apply, smul_eq_mul,
    ContactLaxPair.coordinateDeriv_singleton_add 0 (diffAt_cd_c2 hΩ₃ hW 1 hη)
      (diffAt_cd_c2 hΩ₃ hU 0 hη)] at h0
  exact h0

/-- **Theorem 1, Part 2 (elimination step)**: any smooth solution $(U, S, W)$ of `SUW` yields a
solution $(U, S)$ of the $(2+1)$D dDS system (10) whenever $\delta \neq 0$. -/
theorem isDDSOn_of_isSUWSolutionOn {δ : ℝ} (hδ : δ ≠ 0) {U S W : cS 3 → ℝ} {Ω₃ : Set (cS 3)}
    (hΩ₃ : IsOpen Ω₃) (hsuw : IsSUWSolutionOn δ U S W Ω₃) : IsDDSOn δ U S Ω₃ := by
  have hsuw' := hsuw; rw [isSUWSolutionOn_iff] at hsuw; rcases hsuw with ⟨hU, hS3, hW, heq⟩
  rw [isDDSOn_iff]; refine ⟨hδ, hU, hS3, fun η hη ↦ ⟨by linarith [(heq η hη).1], ?_⟩⟩
  have h20 := suw_diff_x_eq20 hΩ₃ hsuw' hη
  have hcomm := ContactLaxPair.coordinateDeriv_pair_comm_of_contDiffOn hΩ₃ hW hη 0 1
  have hev : cD [0] W =ᶠ[nhds η] cD [1] U :=
    Filter.eventuallyEq_of_mem (hΩ₃.mem_nhds hη) fun r hr ↦ (heq r hr).2.1
  rw [hcomm, (hev.coordinateDeriv [1]).eq_of_nhds] at h20
  rw [h20]; field_simp [hδ]; ring

/-! ### Converse box lifting from `dDS` to `SUW`, `nuevo3D`, and `nuevo4D` -/

/-- Rectangular coordinate box $I_x \times I_y \times I_t \subseteq \mathbb{R}^3$. -/
def box3 (Ix Iy It : Set ℝ) : Set (cS 3) := {η | η 0 ∈ Ix ∧ η 1 ∈ Iy ∧ η 2 ∈ It}
theorem box3_def (Ix Iy It : Set ℝ) :
    box3 Ix Iy It = {η : cS 3 | η 0 ∈ Ix ∧ η 1 ∈ Iy ∧ η 2 ∈ It} := (rfl)
@[simp] theorem mem_box3 (Ix Iy It : Set ℝ) (η : cS 3) :
    η ∈ box3 Ix Iy It ↔ η 0 ∈ Ix ∧ η 1 ∈ Iy ∧ η 2 ∈ It := Iff.rfl
theorem isOpen_box3 {Ix Iy It : Set ℝ} (hIx : IsOpen Ix) (hIy : IsOpen Iy) (hIt : IsOpen It) :
    IsOpen (box3 Ix Iy It) :=
  (hIx.preimage (coordCLM 3 0).continuous).inter
    ((hIy.preimage (coordCLM 3 1).continuous).inter (hIt.preimage (coordCLM 3 2).continuous))

/-- Explicit Poincaré rectangle potential
$\int_{x_0}^x P(\sigma, y_0, t)\,d\sigma + \int_{y_0}^y Q(x, \tau, t)\,d\tau$ on a box. -/
def boxPotential (P Q : cS 3 → ℝ) (x₀ y₀ : ℝ) (η : cS 3) : ℝ :=
  (∫ σ in x₀..η 0, P (WithLp.toLp 2 ![σ, y₀, η 2])) +
    (∫ τ in y₀..η 1, Q (WithLp.toLp 2 ![η 0, τ, η 2]))
theorem boxPotential_def (P Q : cS 3 → ℝ) (x₀ y₀ : ℝ) : boxPotential P Q x₀ y₀ = fun η ↦
    (∫ σ in x₀..η 0, P (WithLp.toLp 2 ![σ, y₀, η 2])) +
      (∫ τ in y₀..η 1, Q (WithLp.toLp 2 ![η 0, τ, η 2])) := (rfl)
@[simp] theorem boxPotential_apply (P Q : cS 3 → ℝ) (x₀ y₀ : ℝ) (η : cS 3) :
    boxPotential P Q x₀ y₀ η = (∫ σ in x₀..η 0, P (WithLp.toLp 2 ![σ, y₀, η 2])) +
      (∫ τ in y₀..η 1, Q (WithLp.toLp 2 ![η 0, τ, η 2])) := (rfl)

private lemma convex_uIcc_subset {I : Set ℝ} (hI : Convex ℝ I) {a b : ℝ}
    (ha : a ∈ I) (hb : b ∈ I) : [[a, b]] ⊆ I := by
  rw [← segment_eq_uIcc]; exact hI.segment_subset ha hb

private lemma hasDerivAt_integral_shift {g : ℝ → ℝ} {I : Set ℝ} (hI : IsOpen I)
    (hcI : Convex ℝ I) {a b : ℝ} (ha : a ∈ I) (hb : b ∈ I) (hg : ContinuousOn g I) :
    HasDerivAt (fun s : ℝ ↦ ∫ τ in a..(b + s), g τ) (g b) 0 := by
  have hid : HasDerivAt (fun u : ℝ ↦ ∫ τ in a..u, g τ) (g b) (b + 0) := by
    simpa using intervalIntegral.integral_hasDerivAt_right
      ((hg.mono (convex_uIcc_subset hcI ha hb)).intervalIntegrable)
      (hg.stronglyMeasurableAtFilter (μ := volume) hI b hb) (hg.continuousAt (hI.mem_nhds hb))
  exact (hid.comp 0 (by simpa using (hasDerivAt_id (0 : ℝ)).const_add b)).congr_deriv (by simp)

/-- `boxPotential P Q x₀ y₀` is $C^2$ on an open convex box when $P, Q$ are $C^2$. -/
theorem contDiffOn_boxPotential {Ix Iy It : Set ℝ} (hIx : IsOpen Ix) (hIy : IsOpen Iy)
    (hIt : IsOpen It) (hcIx : Convex ℝ Ix) (hcIy : Convex ℝ Iy) {x₀ y₀ : ℝ}
    (hx₀ : x₀ ∈ Ix) (hy₀ : y₀ ∈ Iy) {P Q : cS 3 → ℝ}
    (hP : ContDiffOn ℝ 2 P (box3 Ix Iy It)) (hQ : ContDiffOn ℝ 2 Q (box3 Ix Iy It)) :
    ContDiffOn ℝ 2 (boxPotential P Q x₀ y₀) (box3 Ix Iy It) := by
  have hΩ := isOpen_box3 hIx hIy hIt
  let γ₁ : cS 3 × ℝ → cS 3 := fun q ↦ WithLp.toLp 2 ![x₀ + (q.1 0 - x₀) * q.2, y₀, q.1 2]
  let γ₂ : cS 3 × ℝ → cS 3 := fun q ↦ WithLp.toLp 2 ![q.1 0, y₀ + (q.1 1 - y₀) * q.2, q.1 2]
  have hc0 : ContDiff ℝ (2 : ℕ∞) (fun η : cS 3 ↦ η 0) := (coordCLM 3 0).contDiff
  have hc1 : ContDiff ℝ (2 : ℕ∞) (fun η : cS 3 ↦ η 1) := (coordCLM 3 1).contDiff
  have hc2 : ContDiff ℝ (2 : ℕ∞) (fun q : cS 3 × ℝ ↦ q.1 2) :=
    (coordCLM 3 2).contDiff.comp contDiff_fst
  have hγ₁_cd : ContDiff ℝ (2 : ℕ∞) γ₁ := contDiff_vec3
    (contDiff_const.add (((hc0.comp contDiff_fst).sub contDiff_const).mul contDiff_snd))
    contDiff_const hc2
  have hγ₂_cd : ContDiff ℝ (2 : ℕ∞) γ₂ := contDiff_vec3 (hc0.comp contDiff_fst)
    (contDiff_const.add (((hc1.comp contDiff_fst).sub contDiff_const).mul contDiff_snd)) hc2
  have hF₁ : ContDiffOn ℝ (2 : ℕ∞) (Function.uncurry fun η u ↦ P (γ₁ (η, u)))
      (box3 Ix Iy It ×ˢ [[(0 : ℝ), 1]]) :=
    (hP.of_le (by norm_num)).comp hγ₁_cd.contDiffOn fun ⟨η, u⟩ ⟨hη, hu⟩ ↦ by
      rw [Set.uIcc_of_le zero_le_one] at hu; refine ⟨?_, hy₀, hη.2.2⟩
      simpa [γ₁, smul_eq_mul, mul_comm u] using hcIx.add_smul_sub_mem hx₀ hη.1 hu
  have hF₂ : ContDiffOn ℝ (2 : ℕ∞) (Function.uncurry fun η u ↦ Q (γ₂ (η, u)))
      (box3 Ix Iy It ×ˢ [[(0 : ℝ), 1]]) :=
    (hQ.of_le (by norm_num)).comp hγ₂_cd.contDiffOn fun ⟨η, u⟩ ⟨hη, hu⟩ ↦ by
      rw [Set.uIcc_of_le zero_le_one] at hu; refine ⟨hη.1, ?_, hη.2.2⟩
      simpa [γ₂, smul_eq_mul, mul_comm u] using hcIy.add_smul_sub_mem hy₀ hη.2.1 hu
  have hI₁ := ((hc0.sub (contDiff_const (c := x₀))).contDiffOn).mul
    (hF₁.parametric_intervalIntegral (μ := volume) hΩ)
  have hI₂ := ((hc1.sub (contDiff_const (c := y₀))).contDiffOn).mul
    (hF₂.parametric_intervalIntegral (μ := volume) hΩ)
  refine (hI₁.add hI₂).congr fun η _ ↦ ?_; rw [boxPotential_apply]; congr 1
  · simpa [γ₁, smul_eq_mul] using (intervalIntegral.smul_integral_comp_add_mul
      (fun σ ↦ P (WithLp.toLp 2 ![σ, y₀, η 2])) (η 0 - x₀) x₀ (a := 0) (b := 1)).symm
  · simpa [γ₂, smul_eq_mul] using (intervalIntegral.smul_integral_comp_add_mul
      (fun τ ↦ Q (WithLp.toLp 2 ![η 0, τ, η 2])) (η 1 - y₀) y₀ (a := 0) (b := 1)).symm

/-- The $y$-derivative of `boxPotential P Q x₀ y₀` on an open convex box equals $Q$. -/
theorem coordinateDeriv_snd_boxPotential {Ix Iy It : Set ℝ} (hIx : IsOpen Ix)
    (hIy : IsOpen Iy) (hIt : IsOpen It) (hcIx : Convex ℝ Ix) (hcIy : Convex ℝ Iy) {x₀ y₀ : ℝ}
    (hx₀ : x₀ ∈ Ix) (hy₀ : y₀ ∈ Iy) {P Q : cS 3 → ℝ} (hP : ContDiffOn ℝ 2 P (box3 Ix Iy It))
    (hQ : ContDiffOn ℝ 2 Q (box3 Ix Iy It)) {η : cS 3} (hη : η ∈ box3 Ix Iy It) :
    cD [1] (boxPotential P Q x₀ y₀) η = Q η := by
  have hΩ := isOpen_box3 hIx hIy hIt
  have hW2 := contDiffOn_boxPotential hIx hIy hIt hcIx hcIy hx₀ hy₀ hP hQ
  let g : ℝ → ℝ := fun τ ↦ Q (WithLp.toLp 2 ![η 0, τ, η 2])
  have hg_cont : ContinuousOn g Iy := hQ.continuousOn.comp
    (contDiff_vec3 contDiff_const contDiff_id contDiff_const (n := 2)).continuous.continuousOn
    fun τ hτ ↦ ⟨hη.1, hτ, hη.2.2⟩
  have hline : HasDerivAt (fun s : ℝ ↦ boxPotential P Q x₀ y₀
      (η + s • (EuclideanSpace.single 1 (1 : ℝ) : cS 3))) (g (η 1)) 0 := by
    have hfun : (fun s : ℝ ↦ boxPotential P Q x₀ y₀
        (η + s • (EuclideanSpace.single 1 (1 : ℝ) : cS 3))) =
        fun s : ℝ ↦ (∫ σ in x₀..η 0, P (WithLp.toLp 2 ![σ, y₀, η 2])) +
          ∫ τ in y₀..(η 1 + s), g τ := by funext s; rw [boxPotential_apply]; simp [g]
    rw [hfun]; exact (hasDerivAt_integral_shift hIy hcIy hy₀ hη.2.1 hg_cont).const_add _
  have hηeq : WithLp.toLp 2 ![η 0, η 1, η 2] = η := by ext i; fin_cases i <;> rfl
  simpa [g, hηeq] using cd_eq_of_hasDerivAt_line (diffAt_c2 hΩ hW2 hη) hline

/-- The $x$-derivative of `boxPotential P Q x₀ y₀` on an open convex box equals $P$ under
$P_y = Q_x$. -/
theorem coordinateDeriv_fst_boxPotential {Ix Iy It : Set ℝ} (hIx : IsOpen Ix)
    (hIy : IsOpen Iy) (hIt : IsOpen It) (hcIx : Convex ℝ Ix) (hcIy : Convex ℝ Iy) {x₀ y₀ : ℝ}
    (hx₀ : x₀ ∈ Ix) (hy₀ : y₀ ∈ Iy) {P Q : cS 3 → ℝ} (hP : ContDiffOn ℝ 2 P (box3 Ix Iy It))
    (hQ : ContDiffOn ℝ 2 Q (box3 Ix Iy It))
    (hcompat : ∀ r ∈ box3 Ix Iy It, cD [1] P r = cD [0] Q r) {η : cS 3}
    (hη : η ∈ box3 Ix Iy It) :
    cD [0] (boxPotential P Q x₀ y₀) η = P η := by
  have hΩ := isOpen_box3 hIx hIy hIt
  have hW2 := contDiffOn_boxPotential hIx hIy hIt hcIx hcIy hx₀ hy₀ hP hQ
  let g₁ : ℝ → ℝ := fun σ ↦ P (WithLp.toLp 2 ![σ, y₀, η 2])
  have hg₁_cont : ContinuousOn g₁ Ix := hP.continuousOn.comp
    (contDiff_vec3 contDiff_id contDiff_const contDiff_const (n := 2)).continuous.continuousOn
    fun σ hσ ↦ ⟨hσ, hy₀, hη.2.2⟩
  have hd₁ := hasDerivAt_integral_shift hIx hcIx hx₀ hη.1 hg₁_cont
  let F₂ : ℝ → ℝ → ℝ := fun s τ ↦ Q (WithLp.toLp 2 ![η 0 + s, τ, η 2])
  have hu_nhd : (fun s : ℝ ↦ η 0 + s) ⁻¹' Ix ∈ 𝓝 (0 : ℝ) :=
    (hIx.preimage (continuous_const.add continuous_id)).mem_nhds
      (by change η 0 + 0 ∈ Ix; rw [add_zero]; exact hη.1)
  have hF₂_c1 : ContDiffOn ℝ 1 F₂.uncurry (((fun s : ℝ ↦ η 0 + s) ⁻¹' Ix) ×ˢ [[y₀, η 1]]) := by
    have hmap : ContDiff ℝ 1 (fun q : ℝ × ℝ ↦ (WithLp.toLp 2 ![η 0 + q.1, q.2, η 2] : cS 3)) :=
      contDiff_vec3 (contDiff_const.add contDiff_fst) contDiff_snd contDiff_const
    exact (hQ.of_le (by norm_num)).comp hmap.contDiffOn fun q hq ↦
      ⟨hq.1, convex_uIcc_subset hcIy hy₀ hη.2.1 hq.2, hη.2.2⟩
  have hfderiv₂ := intervalIntegral.hasFDerivAt_integral_of_contDiffOn (μ := volume) hu_nhd hF₂_c1
  have hτ_pt : ∀ τ ∈ [[y₀, η 1]], WithLp.toLp 2 ![η 0, τ, η 2] ∈ box3 Ix Iy It := fun τ hτ ↦
    ⟨hη.1, convex_uIcc_subset hcIy hy₀ hη.2.1 hτ, hη.2.2⟩
  let smulL := ContinuousLinearMap.smulRightL ℝ ℝ ℝ (ContinuousLinearMap.id ℝ ℝ)
  have hfd_eq : ∀ τ ∈ [[y₀, η 1]], fderiv ℝ (fun s ↦ F₂ s τ) 0 =
      smulL (cD [0] Q (WithLp.toLp 2 ![η 0, τ, η 2])) := fun τ hτ ↦ by
    have hFeq : (fun s ↦ F₂ s τ) = fun s ↦ Q (WithLp.toLp 2 ![η 0, τ, η 2] +
        s • (EuclideanSpace.single 0 (1 : ℝ) : cS 3)) := by
      funext s; simp only [F₂]; congr 1; ext j; fin_cases j <;> simp
    have hda : HasDerivAt (fun s ↦ F₂ s τ) (cD [0] Q (WithLp.toLp 2 ![η 0, τ, η 2])) 0 :=
      by rw [hFeq]; exact hasDerivAt_line (diffAt_c2 hΩ hQ (hτ_pt τ hτ))
    ext; simp [smulL, hda.hasFDerivAt.fderiv]
  have hlineτ : ContDiff ℝ 1 (fun τ : ℝ ↦ (WithLp.toLp 2 ![η 0, τ, η 2] : cS 3)) :=
    contDiff_vec3 contDiff_const contDiff_id contDiff_const
  have hfd_int : IntervalIntegrable (fun τ ↦ fderiv ℝ (fun s ↦ F₂ s τ) 0) volume y₀ (η 1) :=
    ((smulL.continuous.comp_continuousOn ((contDiffOn_cd hΩ hQ 1 0).continuousOn.comp
      hlineτ.continuous.continuousOn hτ_pt)).congr fun τ hτ ↦ hfd_eq τ hτ).intervalIntegrable
  have hd₂' : HasDerivAt (fun s : ℝ ↦ ∫ τ in y₀..η 1, F₂ s τ)
      (∫ τ in y₀..η 1, cD [0] Q (WithLp.toLp 2 ![η 0, τ, η 2])) 0 := by
    have hda := hfderiv₂.hasDerivAt
    rwa [ContinuousLinearMap.intervalIntegral_apply hfd_int 1,
      intervalIntegral.integral_congr (g := fun τ ↦ cD [0] Q (WithLp.toLp 2 ![η 0, τ, η 2]))
        (fun τ hτ ↦ by rw [hfd_eq τ hτ]; simp [smulL])] at hda
  have hP_ftc : ∫ τ in y₀..η 1, cD [0] Q (WithLp.toLp 2 ![η 0, τ, η 2]) =
      P (WithLp.toLp 2 ![η 0, η 1, η 2]) - P (WithLp.toLp 2 ![η 0, y₀, η 2]) := by
    rw [intervalIntegral.integral_congr fun τ hτ ↦ (hcompat _ (hτ_pt τ hτ)).symm]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun τ ↦ P (WithLp.toLp 2 ![η 0, τ, η 2]))
      (fun τ hτ ↦ hasDerivAt_coord1 (diffAt_c2 hΩ hP (hτ_pt τ hτ)))
      (((contDiffOn_cd hΩ hP 1 1).continuousOn.comp
        hlineτ.continuous.continuousOn hτ_pt).intervalIntegrable)
  have hηeq : WithLp.toLp 2 ![η 0, η 1, η 2] = η := by ext i; fin_cases i <;> rfl
  have hline : HasDerivAt (fun s : ℝ ↦ boxPotential P Q x₀ y₀
      (η + s • (EuclideanSpace.single 0 (1 : ℝ) : cS 3))) (P η) 0 := by
    have hfun : (fun s : ℝ ↦ boxPotential P Q x₀ y₀
        (η + s • (EuclideanSpace.single 0 (1 : ℝ) : cS 3))) =
        fun s : ℝ ↦ (∫ σ in x₀..(η 0 + s), g₁ σ) + ∫ τ in y₀..η 1, F₂ s τ := by
      funext s; rw [boxPotential_apply]; simp [g₁, F₂]
    have hval : g₁ (η 0) + ∫ τ in y₀..η 1, cD [0] Q (WithLp.toLp 2 ![η 0, τ, η 2]) = P η := by
      rw [hP_ftc]; dsimp only [g₁]; rw [hηeq]; ring
    rw [hfun, ← hval]; exact hd₁.add hd₂'
  exact cd_eq_of_hasDerivAt_line (diffAt_c2 hΩ hW2 hη) hline

/-- **Converse Poincaré lifting (`dDS` $\implies$ `SUW`)**: on any open convex rectangular box
$I_x \times I_y \times I_t$, any $(U, S)$ solving `dDS` with $U \in C^3$ and $S \in C^4$ admits a
$C^2$ potential $W$ such that $(U, S, W)$ solves `SUW`. -/
theorem exists_isSUWSolutionOn_of_isDDSOn {Ix Iy It : Set ℝ} (hIx : IsOpen Ix) (hIy : IsOpen Iy)
    (hIt : IsOpen It) (hcIx : Convex ℝ Ix) (hcIy : Convex ℝ Iy) {x₀ y₀ : ℝ}
    (hx₀ : x₀ ∈ Ix) (hy₀ : y₀ ∈ Iy) {δ : ℝ} (hδ : δ ≠ 0) {U S : cS 3 → ℝ}
    (hdds : IsDDSOn δ U S (box3 Ix Iy It)) (hU3 : ContDiffOn ℝ 3 U (box3 Ix Iy It))
    (hS4 : ContDiffOn ℝ 4 S (box3 Ix Iy It)) :
    ∃ W : cS 3 → ℝ, IsSUWSolutionOn δ U S W (box3 Ix Iy It) := by
  let Ω := box3 Ix Iy It; have hΩ := isOpen_box3 hIx hIy hIt
  have hdds' := hdds; rw [isDDSOn_iff] at hdds'; rcases hdds' with ⟨_, hU2, hS3, heq⟩
  let P : cS 3 → ℝ := cD [1] U
  let G : cS 3 → ℝ := fun r ↦ cD [2] S r + cD [0] S r ^ 2 + cD [1] S r ^ 2
  let Q : cS 3 → ℝ := fun r ↦ (2 / δ) * cD [1] G r - cD [0] U r
  have hP2 : ContDiffOn ℝ 2 P Ω := contDiffOn_cd hΩ hU3 2 1
  have hG3 : ContDiffOn ℝ 3 G Ω := ((contDiffOn_cd hΩ hS4 3 2).add
    ((contDiffOn_cd hΩ hS4 3 0).pow 2)).add ((contDiffOn_cd hΩ hS4 3 1).pow 2)
  have hQ2 : ContDiffOn ℝ 2 Q Ω :=
    (contDiffOn_const.mul (contDiffOn_cd hΩ hG3 2 1)).sub (contDiffOn_cd hΩ hU3 2 0)
  have hcompat : ∀ η ∈ Ω, cD [1] P η = cD [0] Q η := by
    intro η hη
    have dG1 := diffAt_cd_c2 hΩ (hG3.of_le (by norm_num)) 1 hη
    have dU0 := diffAt_cd_c2 hΩ hU2 0 hη
    have hQ0 : cD [0] Q η = (2 / δ) * cD [0] (cD [1] G) η - cD [0] (cD [0] U) η := by
      change cD [0] (fun r ↦ (2 / δ) * cD [1] G r - cD [0] U r) η = _
      rw [ContactLaxPair.coordinateDeriv_singleton_sub 0 ((differentiableAt_const _).fun_mul dG1)
          dU0, show (fun r ↦ (2 / δ) * cD [1] G r) = fun r ↦ (2 / δ) • cD [1] G r from rfl,
        ContactLaxPair.coordinateDeriv_singleton_const_smul, smul_eq_mul]
    have h10 := (heq η hη).2
    change (1 / δ) * cD [0] (cD [1] G) η - (1 / 2 : ℝ) * (cD [0] (cD [0] U) η + cD [1] P η) = 0
      at h10
    rw [hQ0]; linear_combination -2 * h10
  let W := boxPotential P Q x₀ y₀
  have hW2 : ContDiffOn ℝ 2 W Ω := contDiffOn_boxPotential hIx hIy hIt hcIx hcIy hx₀ hy₀ hP2 hQ2
  refine ⟨W, ?_⟩; rw [isSUWSolutionOn_iff]
  refine ⟨hU2, hS3, hW2, fun η hη ↦ ⟨by linarith [(heq η hη).1], ?_, ?_⟩⟩
  · exact coordinateDeriv_fst_boxPotential hIx hIy hIt hcIx hcIy hx₀ hy₀ hP2 hQ2 hcompat hη
  · have hWy := coordinateDeriv_snd_boxPotential hIx hIy hIt hcIx hcIy hx₀ hy₀ hP2 hQ2 hη
    have dS (k : Fin 3) := diffAt_cd_c2 hΩ (hS3.of_le (by norm_num)) k hη
    have hG1 : cD [1] G η = cD [1] (cD [2] S) η + cD [1] (fun r ↦ cD [0] S r ^ 2) η +
        cD [1] (fun r ↦ cD [1] S r ^ 2) η := by
      change cD [1] (fun r ↦ cD [2] S r + cD [0] S r ^ 2 + cD [1] S r ^ 2) η = _
      rw [ContactLaxPair.coordinateDeriv_singleton_add 1 ((dS 2).fun_add ((dS 0).fun_pow 2))
          ((dS 1).fun_pow 2), ContactLaxPair.coordinateDeriv_singleton_add 1 (dS 2)
          ((dS 0).fun_pow 2)]
    change cD [1] W η = (2 / δ) * cD [1] G η - cD [0] U η at hWy
    have hmul : (δ / 2) * (cD [1] W η + cD [0] U η) = cD [1] G η := by
      rw [hWy, show (δ / 2) * ((2 / δ) * cD [1] G η - cD [0] U η + cD [0] U η) =
        (δ * δ⁻¹) * cD [1] G η by ring, mul_inv_cancel₀ hδ, one_mul]
    rw [hG1] at hmul; exact (suw_eq_rearranged_eq19 hΩ hS3 hη).mpr (by linarith)

/-- **Converse lifting (`dDS` $\implies$ `nuevo4D` with compatible Lax pairs)**: on an open convex
box where $U \neq 0$, any $(U, S)$ solving `dDS` with $U \in C^3$, $S \in C^4$ lifts to a
$z$-independent solution of `IsNuevo4DSolutionOn (-1)` admitting both compatible contact and
Hamiltonian Lax pairs. -/
theorem isDDSOn_lifts_to_nuevo4D {Ix Iy It : Set ℝ} (hIx : IsOpen Ix) (hIy : IsOpen Iy)
    (hIt : IsOpen It) (hcIx : Convex ℝ Ix) (hcIy : Convex ℝ Iy) {x₀ y₀ : ℝ}
    (hx₀ : x₀ ∈ Ix) (hy₀ : y₀ ∈ Iy) {δ : ℝ} (hδ : δ ≠ 0) {U S : cS 3 → ℝ}
    (hdds : IsDDSOn δ U S (box3 Ix Iy It)) (hU3 : ContDiffOn ℝ 3 U (box3 Ix Iy It))
    (hS4 : ContDiffOn ℝ 4 S (box3 Ix Iy It)) (hU0 : ∀ η ∈ box3 Ix Iy It, U η ≠ 0) :
    ∃ u v w q s : cS 3 → ℝ,
      IsNuevo3DSolutionOn (-1) u v w q s (box3 Ix Iy It) ∧
      IsNuevo4DSolutionOn (-1) (fun ξ ↦ u (dropZ3 ξ)) (fun ξ ↦ v (dropZ3 ξ))
        (fun ξ ↦ w (dropZ3 ξ)) (fun _ ↦ 1) (fun ξ ↦ q (dropZ3 ξ)) (fun ξ ↦ s (dropZ3 ξ))
        (zLift4 (box3 Ix Iy It)) ∧
      ContactLaxPair.IsCompatibleContactLaxPairOn
        (nuevo4DF (fun x ↦ u (dropZ3 x)) (fun x ↦ v (dropZ3 x)))
        (nuevo4DG (-1) (fun x ↦ v (dropZ3 x)) (fun x ↦ w (dropZ3 x)) (fun _ ↦ 1)
          (fun x ↦ q (dropZ3 x)) (fun x ↦ s (dropZ3 x)))
        (spectralLift (zLift4 (box3 Ix Iy It))) ∧
      ContactLaxPair.IsCompatibleHamiltonianLaxPairOn (nuevo3DF u v) (nuevo3DG (-1) v w q s)
        (spectralLift3 (box3 Ix Iy It)) := by
  have hΩ := isOpen_box3 hIx hIy hIt
  obtain ⟨W, hsuw⟩ :=
    exists_isSUWSolutionOn_of_isDDSOn hIx hIy hIt hcIx hcIy hx₀ hy₀ hδ hdds hU3 hS4
  have hsuw' := hsuw; rw [isSUWSolutionOn_iff] at hsuw'; rcases hsuw' with ⟨hU2, hS3, hW2, _⟩
  have h3 := (isNuevo3DSolutionOn_sub_iff_isSUWSolutionOn hδ hΩ hU2 hS3 hW2 hU0).mpr hsuw
  exact ⟨subU S, subV δ U, subW S, subQ δ U S, subS δ S W, h3,
    (isNuevo4DSolutionOn_zIndep_one_iff_isNuevo3DSolutionOn hΩ).mpr h3,
    isNuevo3DSolutionOn_implies_contact_lax hΩ h3,
    isNuevo3DSolutionOn_implies_hamiltonian_lax hΩ h3⟩

/-! ### Global non-constant smooth `dDS` witness -/

private def witnessU (η : cS 3) : ℝ := Real.exp (-8 * η 2) + (η 0 - η 1) ^ 2
private def witnessS (η : cS 3) : ℝ := η 0 ^ 2 + 4 * η 0 * η 1 + η 1 ^ 2
private def witnessW (η : cS 3) : ℝ := -(η 0 ^ 2) + 2 * η 0 * η 1 + (7 / 2 : ℝ) * η 1 ^ 2

private lemma witness_contDiff :
    ContDiff ℝ 4 witnessU ∧ ContDiff ℝ 4 witnessS ∧ ContDiff ℝ 4 witnessW := by
  let c (j : Fin 3) : ContDiff ℝ 4 (fun η : cS 3 ↦ η j) := (coordCLM 3 j).contDiff
  refine ⟨((contDiff_const.mul (c 2)).exp).add (((c 0).sub (c 1)).pow 2),
    (((c 0).pow 2).add ((contDiff_const.mul (c 0)).mul (c 1))).add ((c 1).pow 2),
    ((((c 0).pow 2).neg).add ((contDiff_const.mul (c 0)).mul (c 1))).add
      (contDiff_const.mul ((c 1).pow 2))⟩

private lemma dc3 (k : Fin 3) (η : cS 3) : DifferentiableAt ℝ (fun r : cS 3 ↦ r k) η :=
  (coordCLM 3 k).differentiableAt

private lemma cd_witnessU (i : Fin 3) (η : cS 3) :
    cD [i] witnessU η = (2 * (η 0 - η 1)) * (if (0 : Fin 3) = i then 1 else 0) +
      (-2 * (η 0 - η 1)) * (if (1 : Fin 3) = i then 1 else 0) +
      (-8 * Real.exp (-8 * η 2)) * (if (2 : Fin 3) = i then 1 else 0) := by
  have dc (k : Fin 3) := dc3 k η
  refine cd_eq_of_hasDerivAt_line
    ((Real.differentiableAt_exp.comp η ((differentiableAt_const (-8 : ℝ)).fun_mul (dc 2))).fun_add
      (((dc 0).fun_sub (dc 1)).fun_pow 2)) ?_
  have hline : (fun t : ℝ ↦ witnessU (η + t • (EuclideanSpace.single i (1 : ℝ) : cS 3))) =
      fun t : ℝ ↦ Real.exp (-8 * (η 2 + t * (if (2 : Fin 3) = i then 1 else 0))) +
        ((η 0 - η 1) + t * ((if (0 : Fin 3) = i then 1 else 0) -
          (if (1 : Fin 3) = i then 1 else 0))) ^ 2 := by
    funext t; fin_cases i <;> simp [witnessU] <;> ring
  rw [hline]
  have h1 := ((((hasDerivAt_id (0 : ℝ)).mul_const
    (if (2 : Fin 3) = i then (1 : ℝ) else 0)).const_add (η 2)).const_mul (-8 : ℝ)).exp
  have h2 := (((hasDerivAt_id (0 : ℝ)).mul_const
    ((if (0 : Fin 3) = i then (1 : ℝ) else 0) - (if (1 : Fin 3) = i then 1 else 0))).const_add
    (η 0 - η 1)).pow 2
  exact (h1.add h2).congr_deriv (by fin_cases i <;> simp; ring)

private lemma cd_quad (a b c : ℝ) (i : Fin 3) (η : cS 3) :
    cD [i] (fun r : cS 3 ↦ a * r 0 ^ 2 + b * r 0 * r 1 + c * r 1 ^ 2) η =
      (2 * a * η 0 + b * η 1) * (if (0 : Fin 3) = i then 1 else 0) +
        (b * η 0 + 2 * c * η 1) * (if (1 : Fin 3) = i then 1 else 0) := by
  have dc (k : Fin 3) := dc3 k η
  have cA := @ContactLaxPair.coordinateDeriv_singleton_add 3 ℝ _ _
  have cSml := @ContactLaxPair.coordinateDeriv_singleton_const_smul 3 ℝ _ _
  have cP := @ContactLaxPair.coordinateDeriv_singleton_pow 3; have cC :=
    @ContactLaxPair.coordinateDeriv_singleton_coord 3
  rw [cA i (((differentiableAt_const a).fun_mul ((dc 0).fun_pow 2)).fun_add
        (((differentiableAt_const b).fun_mul (dc 0)).fun_mul (dc 1)))
      ((differentiableAt_const c).fun_mul ((dc 1).fun_pow 2)),
    cA i ((differentiableAt_const a).fun_mul ((dc 0).fun_pow 2))
      (((differentiableAt_const b).fun_mul (dc 0)).fun_mul (dc 1)),
    show (fun r : cS 3 ↦ a * r 0 ^ 2) = fun r ↦ a • (r 0 ^ 2) from rfl,
    show (fun r : cS 3 ↦ b * r 0 * r 1) = fun r ↦ b • (r 0 * r 1) by
      funext r; simp [smul_eq_mul, mul_assoc],
    show (fun r : cS 3 ↦ c * r 1 ^ 2) = fun r ↦ c • (r 1 ^ 2) from rfl, cSml, cSml, cSml,
    cP i (dc 0) 2, ContactLaxPair.coordinateDeriv_singleton_mul i (dc 0) (dc 1),
    cP i (dc 1) 2, cC, cC]
  fin_cases i <;> simp [smul_eq_mul] <;> ring

private lemma cd_lin2 (a b : ℝ) (i : Fin 3) (η : cS 3) :
    cD [i] (fun r : cS 3 ↦ a * r 0 + b * r 1) η =
      a * (if (0 : Fin 3) = i then 1 else 0) + b * (if (1 : Fin 3) = i then 1 else 0) := by
  have dc (k : Fin 3) := dc3 k η
  rw [ContactLaxPair.coordinateDeriv_singleton_add i ((differentiableAt_const a).fun_mul (dc 0))
      ((differentiableAt_const b).fun_mul (dc 1)),
    show (fun r : cS 3 ↦ a * r 0) = fun r ↦ a • r 0 from rfl,
    show (fun r : cS 3 ↦ b * r 1) = fun r ↦ b • r 1 from rfl,
    ContactLaxPair.coordinateDeriv_singleton_const_smul,
    ContactLaxPair.coordinateDeriv_singleton_const_smul,
    ContactLaxPair.coordinateDeriv_singleton_coord,
    ContactLaxPair.coordinateDeriv_singleton_coord]
  fin_cases i <;> simp [smul_eq_mul]

/-- **Global non-constant smooth witness**: there exist globally smooth, non-constant functions
$(U, S, W)$ on $\mathbb{R}^3$ (with $\delta = 16$, $U > 0$) satisfying `dDS`, `SUW`, `nuevo3D` at
$c = -1$, the $z$-independent `nuevo4D` system, and having nonvanishing evolutionary determinant
`nuevo4DEvolDet ≠ 0` (equal to $4096$ at $0$). -/
theorem exists_nonconstant_dDS_witness :
    ∃ U S W : cS 3 → ℝ,
      U (EuclideanSpace.single 0 1) ≠ U 0 ∧ IsDDSOn 16 U S Set.univ ∧
      IsSUWSolutionOn 16 U S W Set.univ ∧
      IsNuevo3DSolutionOn (-1) (subU S) (subV 16 U) (subW S) (subQ 16 U S)
        (subS 16 S W) Set.univ ∧
      IsNuevo4DSolutionOn (-1) (fun ξ ↦ subU S (dropZ3 ξ)) (fun ξ ↦ subV 16 U (dropZ3 ξ))
        (fun ξ ↦ subW S (dropZ3 ξ)) (fun _ ↦ 1) (fun ξ ↦ subQ 16 U S (dropZ3 ξ))
        (fun ξ ↦ subS 16 S W (dropZ3 ξ)) Set.univ ∧
      nuevo4DEvolDet (-1) (subU S 0) (subV 16 U 0) 1 (subQ 16 U S 0) (subS 16 S W 0) ≠ 0 := by
  obtain ⟨hU4, hS4, hW4⟩ := witness_contDiff
  have hU2 : ContDiffOn ℝ 2 witnessU Set.univ := (hU4.of_le (by norm_num)).contDiffOn
  have hS3 : ContDiffOn ℝ 3 witnessS Set.univ := (hS4.of_le (by norm_num)).contDiffOn
  have hW2 : ContDiffOn ℝ 2 witnessW Set.univ := (hW4.of_le (by norm_num)).contDiffOn
  have hU0 : ∀ η ∈ (Set.univ : Set (cS 3)), witnessU η ≠ 0 := fun η _ ↦
    (add_pos_of_pos_of_nonneg (Real.exp_pos _) (sq_nonneg _)).ne'
  have hS_eq : witnessS = fun r : cS 3 ↦ 1 * r 0 ^ 2 + 4 * r 0 * r 1 + 1 * r 1 ^ 2 := by
    funext r; simp [witnessS]
  have hW_eq :
      witnessW = fun r : cS 3 ↦ -1 * r 0 ^ 2 + 2 * r 0 * r 1 + (7 / 2 : ℝ) * r 1 ^ 2 := by
    funext r; simp [witnessW]
  have h0S : cD [0] witnessS = fun r ↦ 2 * r 0 + 4 * r 1 :=
    funext fun r ↦ by rw [hS_eq, cd_quad]; simp
  have h1S : cD [1] witnessS = fun r ↦ 4 * r 0 + 2 * r 1 :=
    funext fun r ↦ by rw [hS_eq, cd_quad]; simp
  have h2S : cD [2] witnessS = 0 := funext fun r ↦ by rw [hS_eq, cd_quad]; simp
  have h0W : cD [0] witnessW = fun r ↦ -2 * r 0 + 2 * r 1 :=
    funext fun r ↦ by rw [hW_eq, cd_quad]; simp
  have h1W : cD [1] witnessW = fun r ↦ 2 * r 0 + 7 * r 1 :=
    funext fun r ↦ by rw [hW_eq, cd_quad]; norm_num
  have hsuw : IsSUWSolutionOn 16 witnessU witnessS witnessW Set.univ := by
    rw [isSUWSolutionOn_iff]; refine ⟨hU2, hS3, hW2, fun η _ ↦ ?_⟩
    have dU := diffAt_c2 isOpen_univ hU2 (Set.mem_univ η)
    have dS (k : Fin 3) := diffAt_cd_c2 isOpen_univ (hS3.of_le (by norm_num)) k (Set.mem_univ η)
    have hS00 : cD [0] (cD [0] witnessS) η = 2 := by rw [h0S, cd_lin2]; norm_num
    have hS10 : cD [1] (cD [0] witnessS) η = 4 := by rw [h0S, cd_lin2]; norm_num
    have hS11 : cD [1] (cD [1] witnessS) η = 2 := by rw [h1S, cd_lin2]; norm_num
    have hU0' : cD [0] witnessU η = 2 * (η 0 - η 1) := by rw [cd_witnessU]; simp
    have hU1' : cD [1] witnessU η = -2 * (η 0 - η 1) := by rw [cd_witnessU]; simp
    have hU2' : cD [2] witnessU η = -8 * Real.exp (-8 * η 2) := by rw [cd_witnessU]; simp
    rw [ContactLaxPair.coordinateDeriv_singleton_mul 0 dU (dS 0),
      ContactLaxPair.coordinateDeriv_singleton_mul 1 dU (dS 1), hS00, hS10, hS11, hU0', hU1',
      hU2', h0S, h1S, h2S, h0W, h1W, TauCeti.coordinateDeriv_zero, Pi.zero_apply]
    dsimp only [witnessU]; refine ⟨by ring, by ring, by ring⟩
  have hdds := isDDSOn_of_isSUWSolutionOn (by norm_num) isOpen_univ hsuw
  have h3 := (isNuevo3DSolutionOn_sub_iff_isSUWSolutionOn (by norm_num) isOpen_univ hU2 hS3 hW2
    hU0).mpr hsuw
  have h4 := (by ext ξ; simp : zLift4 (Set.univ : Set (cS 3)) = Set.univ) ▸
    (isNuevo4DSolutionOn_zIndep_one_iff_isNuevo3DSolutionOn isOpen_univ).mpr h3
  have hdet : nuevo4DEvolDet (-1) (subU witnessS 0) (subV 16 witnessU 0) 1
      (subQ 16 witnessU witnessS 0) (subS 16 witnessS witnessW 0) ≠ 0 := by
    rw [nuevo4DEvolDet_apply, subU_apply, subV_apply, subQ_apply, subS_apply, h1S]
    simp [witnessU, witnessW]
  exact ⟨witnessU, witnessS, witnessW, by simp [witnessU], hdds, hsuw, h3, h4, hdet⟩

end Papers.arxiv_2310_15535
