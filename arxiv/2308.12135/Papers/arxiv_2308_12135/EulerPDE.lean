module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Heinrich Freistühler,
   "On Phase Boundaries in Relativistic Korteweg Fluids", arXiv:2308.12135 (v1),
   https://arxiv.org/abs/2308.12135. Original paper copyright (c) 2023 Heinrich Freistühler,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original author is implied. See README.md.
-/

public import Papers.arxiv_2308_12135.Minkowski
public import Papers.arxiv_2308_12135.Thermodynamics

/-!
# Relativistic Ideal Barotropic Euler Equations

Formalization of Section 2.2 (the ideal barotropic Euler equations, the $(f, \nu)$
formulation, and its thermobarotropic $(S, \theta)$ and isentropic $(n, h)$ interpretations)
of Heinrich Freistühler, *On Phase Boundaries in Relativistic Korteweg Fluids*
(`arXiv:2308.12135v1`, `main.tex`). All results are proved under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2308_12135.idealStressTensor`: ideal fluid stress-energy tensor
  $T^{\alpha\beta} = \rho U^\alpha U^\beta + p \Pi^{\alpha\beta}$.
* `Papers.arxiv_2308_12135.eulerEOM`: relativistic Euler equation-of-motion operator
  $U^\beta (f U^\alpha)_{,\beta} + f^{,\alpha}$.
* `Papers.arxiv_2308_12135.minkowskiInner_eulerEOM_eq_zero`: Minkowski orthogonality of
  `eulerEOM f U x` to unit timelike `U x`.
* `Papers.arxiv_2308_12135.tensorDiv_idealStressTensor_eq`,
  `Papers.arxiv_2308_12135.minkowskiInner_tensorDiv_idealStressTensor_eq`: divergence and
  velocity-projection identities for `idealStressTensor`.
* `Papers.arxiv_2308_12135.barotropicEuler_iff`,
  `Papers.arxiv_2308_12135.barotropicEuler_iff_of_stableEOS`,
  `Papers.arxiv_2308_12135.barotropicEuler_iff_of_lichnerowicz`,
  `Papers.arxiv_2308_12135.thermobarotropicEuler_iff`,
  `Papers.arxiv_2308_12135.thermobarotropicEuler_iff_of_temperature`,
  `Papers.arxiv_2308_12135.isentropicEuler_iff`,
  `Papers.arxiv_2308_12135.isentropicEuler_iff_of_stableEOS`: Section 2.2 equivalences.

## Source correspondence

* `\label{idealstress}` (`lines 247–250`): `idealStressTensor`.
* `\label{eomf}` (`lines 266–268`): `eulerEOM`.
* `\label{poff}`–`\label{rhoofnu}` and Section 2.2 proposition (`lines 252–271`):
  `barotropicEuler_iff`, `barotropicEuler_iff_of_stableEOS`, `barotropicEuler_iff_of_lichnerowicz`.
* `\label{poftheta}`–`\label{eomtheta}` (`lines 274–290`): `thermobarotropicEuler_iff`,
  `thermobarotropicEuler_iff_of_temperature`.
* `\label{pofh}`–`\label{eomh}` (`lines 292–308`): `isentropicEuler_iff`,
  `isentropicEuler_iff_of_stableEOS`.
-/

@[expose] public section

noncomputable section

open Filter PseudoEuclidean Set Topology
open scoped BigOperators ContDiff

namespace Papers.arxiv_2308_12135

section StressAndEOM

/-- Ideal relativistic fluid stress-energy tensor
$T^{\alpha\beta} = \rho U^\alpha U^\beta + p \Pi^{\alpha\beta}$. -/
def idealStressTensor (ρ p : (Fin 4 → ℝ) → ℝ) (U : (Fin 4 → ℝ) → Fin 4 → ℝ)
    (x : Fin 4 → ℝ) (α β : Fin 4) : ℝ :=
  ρ x * U x α * U x β + p x * minkowskiOrthoProj (U x) α β

/-- Definitional unfolding lemma for `idealStressTensor`. -/
theorem idealStressTensor_def (ρ p : (Fin 4 → ℝ) → ℝ) (U : (Fin 4 → ℝ) → Fin 4 → ℝ)
    (x : Fin 4 → ℝ) (α β : Fin 4) :
    idealStressTensor ρ p U x α β =
      ρ x * U x α * U x β + p x * minkowskiOrthoProj (U x) α β := rfl

/-- Symmetry of `idealStressTensor` in its tensor indices. -/
theorem idealStressTensor_symm (ρ p : (Fin 4 → ℝ) → ℝ) (U : (Fin 4 → ℝ) → Fin 4 → ℝ)
    (x : Fin 4 → ℝ) (α β : Fin 4) :
    idealStressTensor ρ p U x α β = idealStressTensor ρ p U x β α := by
  simp only [idealStressTensor_def, minkowskiOrthoProj_symm]; ring

@[simp, grind =]
theorem idealStressTensor_zero (U : (Fin 4 → ℝ) → Fin 4 → ℝ)
    (x : Fin 4 → ℝ) (α β : Fin 4) :
    idealStressTensor 0 0 U x α β = 0 := by simp [idealStressTensor_def]

/-- Ideal stress-energy tensor expressed via the enthalpy-like multiplier $\rho + p$ and the
Minkowski metric. -/
theorem idealStressTensor_eq_add_metric (ρ p : (Fin 4 → ℝ) → ℝ) (U : (Fin 4 → ℝ) → Fin 4 → ℝ)
    (x : Fin 4 → ℝ) (α β : Fin 4) :
    idealStressTensor ρ p U x α β =
      (ρ x + p x) * U x α * U x β + p x * minkowskiMetric α β := by
  simp only [idealStressTensor_def, minkowskiOrthoProj_def]; ring

/-- Relativistic Euler equation-of-motion operator
$U^\beta (f U^\alpha)_{,\beta} + f^{,\alpha}$. -/
def eulerEOM (f : (Fin 4 → ℝ) → ℝ) (U : (Fin 4 → ℝ) → Fin 4 → ℝ)
    (x : Fin 4 → ℝ) (α : Fin 4) : ℝ :=
  (∑ β : Fin 4, U x β * partialDeriv β (fun y ↦ f y * U y α) x) + gradContravariant f x α

/-- Definitional unfolding lemma for `eulerEOM`. -/
theorem eulerEOM_def (f : (Fin 4 → ℝ) → ℝ) (U : (Fin 4 → ℝ) → Fin 4 → ℝ)
    (x : Fin 4 → ℝ) (α : Fin 4) :
    eulerEOM f U x α =
      (∑ β : Fin 4, U x β * partialDeriv β (fun y ↦ f y * U y α) x) +
        gradContravariant f x α := rfl

@[simp, grind =]
theorem eulerEOM_zero (U : (Fin 4 → ℝ) → Fin 4 → ℝ) (x : Fin 4 → ℝ) (α : Fin 4) :
    eulerEOM 0 U x α = 0 := by simp [eulerEOM_def]

/-- Local equality of scalar multipliers implies equality of `eulerEOM`. -/
theorem eulerEOM_congr_of_eventuallyEq {f g : (Fin 4 → ℝ) → ℝ}
    (U : (Fin 4 → ℝ) → Fin 4 → ℝ) {x : Fin 4 → ℝ} (h : f =ᶠ[𝓝 x] g) (α : Fin 4) :
    eulerEOM f U x α = eulerEOM g U x α := by
  simp only [eulerEOM_def, gradContravariant_def]
  congr 1
  · refine Finset.sum_congr rfl fun β _ ↦ ?_
    congr 1
    exact partialDeriv_congr_of_eventuallyEq (h.mono fun y hy ↦ by simp only [hy])
  · congr 1
    exact partialDeriv_congr_of_eventuallyEq h

end StressAndEOM

section SharedDivergenceHelpers

/-- Divergence identity for the convective momentum flux $(\nu f) U^\gamma U^\beta$. -/
theorem tensorDiv_mul_vec_eulerEOM {ν f : (Fin 4 → ℝ) → ℝ}
    {U : (Fin 4 → ℝ) → Fin 4 → ℝ} {x : Fin 4 → ℝ}
    (hν : DifferentiableAt ℝ ν x) (hf : DifferentiableAt ℝ f x)
    (hU : ∀ α : Fin 4, DifferentiableAt ℝ (fun y ↦ U y α) x) (α : Fin 4) :
    tensorDiv (fun y γ β ↦ (ν y * f y) * U y γ * U y β) x α =
      vecDiv (fun y ↦ ν y • U y) x * f x * U x α +
        ν x * (∑ β : Fin 4, U x β * partialDeriv β (fun y ↦ f y * U y α) x) := by
  have hrew : (fun y γ β ↦ (ν y * f y) * U y γ * U y β) =
      fun y γ β ↦ (f y * U y γ) * (ν y * U y β) := by ext y γ β; ring
  have hfU : DifferentiableAt ℝ (fun y ↦ f y * U y α) x := hf.mul (hU α)
  have hνU : ∀ β : Fin 4, DifferentiableAt ℝ (fun y ↦ ν y * U y β) x := fun β ↦ hν.mul (hU β)
  rw [hrew, tensorDiv_mul_vec hfU hνU]
  have hsum :
      ∑ β : Fin 4, (ν x * U x β) * partialDeriv β (fun y ↦ f y * U y α) x =
        ν x * ∑ β : Fin 4, U x β * partialDeriv β (fun y ↦ f y * U y α) x := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun β _ ↦ by ring
  have hvec : vecDiv (fun y β ↦ ν y * U y β) x = vecDiv (fun y ↦ ν y • U y) x := rfl
  rw [hsum, hvec]; ring

/-- Along any smooth unit timelike velocity field on an open set, the Euler equation-of-motion
vector `eulerEOM f U x` is Minkowski-orthogonal to `U x`. -/
theorem minkowskiInner_eulerEOM_eq_zero {Ω : Set (Fin 4 → ℝ)} (hΩ : IsOpen Ω)
    {f : (Fin 4 → ℝ) → ℝ} {U : (Fin 4 → ℝ) → Fin 4 → ℝ}
    (hU : ∀ y ∈ Ω, IsUnitTimelike (U y)) {x : Fin 4 → ℝ} (hx : x ∈ Ω)
    (hf : DifferentiableAt ℝ f x)
    (hU_diff : ∀ α : Fin 4, DifferentiableAt ℝ (fun y ↦ U y α) x) :
    minkowskiInner (U x) (eulerEOM f U x) = 0 := by
  rw [minkowskiInner_eq_sum]
  have hsum :
      ∑ α : Fin 4, minkowskiMetric α α * U x α * eulerEOM f U x α =
        ∑ α : Fin 4, (minkowskiMetric α α * U x α *
          (∑ β : Fin 4, U x β * partialDeriv β (fun y ↦ f y * U y α) x) +
          minkowskiMetric α α * U x α * gradContravariant f x α) :=
    Finset.sum_congr rfl fun α _ ↦ by rw [eulerEOM_def]; ring
  rw [hsum, Finset.sum_add_distrib]
  have h1 :
      ∑ α : Fin 4, minkowskiMetric α α * U x α *
          (∑ β : Fin 4, U x β * partialDeriv β (fun y ↦ f y * U y α) x) =
        -(∑ β : Fin 4, U x β * partialDeriv β f x) := by
    have hmul :
        ∑ α : Fin 4, minkowskiMetric α α * U x α *
            (∑ β : Fin 4, U x β * partialDeriv β (fun y ↦ f y * U y α) x) =
          ∑ α : Fin 4, ∑ β : Fin 4,
            ((U x β * partialDeriv β f x) * (minkowskiMetric α α * U x α * U x α) +
              f x * U x β *
                (minkowskiMetric α α * U x α * partialDeriv β (fun y ↦ U y α) x)) := by
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun β _ ↦ by rw [partialDeriv_mul hf (hU_diff α)]; ring
    rw [hmul, Finset.sum_comm, Finset.sum_congr rfl fun β _ ↦ Finset.sum_add_distrib,
      Finset.sum_add_distrib]
    have ha :
        ∑ β : Fin 4, ∑ α : Fin 4,
            (U x β * partialDeriv β f x) * (minkowskiMetric α α * U x α * U x α) =
          -(∑ β : Fin 4, U x β * partialDeriv β f x) := by
      have hU_sq := (isUnitTimelike_def (U x)).mp (hU x hx)
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun β _ ↦ ?_
      rw [← Finset.mul_sum, ← minkowskiInner_eq_sum, hU_sq]; ring
    have hb :
        ∑ β : Fin 4, ∑ α : Fin 4,
            f x * U x β * (minkowskiMetric α α * U x α * partialDeriv β (fun y ↦ U y α) x) =
          0 := by
      refine Finset.sum_eq_zero fun β _ ↦ ?_
      rw [← Finset.mul_sum, minkowskiInner_partialDeriv_self_eq_zero hΩ hU hx hU_diff β, mul_zero]
    rw [ha, hb, add_zero]
  have h2 :
      ∑ α : Fin 4, minkowskiMetric α α * U x α * gradContravariant f x α =
        ∑ β : Fin 4, U x β * partialDeriv β f x := by
    rw [← minkowskiInner_eq_sum, minkowskiInner_gradContravariant]
  rw [h1, h2, neg_add_cancel]

end SharedDivergenceHelpers

section BarotropicEuler

private lemma differentiableAt_deriv_of_contDiffOn_Ioi {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 f (Ioi 0)) {t : ℝ} (ht : 0 < t) :
    DifferentiableAt ℝ (deriv f) t :=
  ((hf.deriv_of_isOpen isOpen_Ioi (by norm_num)).differentiableOn one_ne_zero).differentiableAt
    (isOpen_Ioi.mem_nhds ht)

private lemma differentiableAt_pi_of_contDiffOn {Ω : Set (Fin 4 → ℝ)} (hΩ : IsOpen Ω)
    {U : (Fin 4 → ℝ) → Fin 4 → ℝ} (hU : ContDiffOn ℝ 1 U Ω) {x : Fin 4 → ℝ} (hx : x ∈ Ω)
    (α : Fin 4) :
    DifferentiableAt ℝ (fun y ↦ U y α) x :=
  ((contDiffOn_pi.mp hU α).differentiableOn one_ne_zero).differentiableAt (hΩ.mem_nhds hx)

private lemma tensorDiv_add_fun {T S : (Fin 4 → ℝ) → Fin 4 → Fin 4 → ℝ} {x : Fin 4 → ℝ}
    (hT : ∀ α β : Fin 4, DifferentiableAt ℝ (fun y ↦ T y α β) x)
    (hS : ∀ α β : Fin 4, DifferentiableAt ℝ (fun y ↦ S y α β) x) (α : Fin 4) :
    tensorDiv (fun y γ β ↦ T y γ β + S y γ β) x α = tensorDiv T x α + tensorDiv S x α :=
  tensorDiv_add hT hS α

private theorem idealStressTensor_barotropic_eq (r : ℝ → ℝ) (ν : (Fin 4 → ℝ) → ℝ)
    (U : (Fin 4 → ℝ) → Fin 4 → ℝ) (x : Fin 4 → ℝ) (α β : Fin 4) :
    idealStressTensor (r ∘ ν) (barotropicPressure r ∘ ν) U x α β =
      (ν x * deriv r (ν x)) * U x α * U x β +
        barotropicPressure r (ν x) * minkowskiMetric α β := by
  rw [idealStressTensor_eq_add_metric]
  simp only [Function.comp_apply, add_barotropicPressure_self]

/-- Divergence identity for the ideal barotropic stress-energy tensor under general pointwise
differentiability of `ν`, `r`, `deriv r`, and `U`. -/
theorem tensorDiv_idealStressTensor_eq {r : ℝ → ℝ} {ν : (Fin 4 → ℝ) → ℝ}
    {U : (Fin 4 → ℝ) → Fin 4 → ℝ} {x : Fin 4 → ℝ} (hν : DifferentiableAt ℝ ν x)
    (hr : DifferentiableAt ℝ r (ν x)) (hdr : DifferentiableAt ℝ (deriv r) (ν x))
    (hU : ∀ α : Fin 4, DifferentiableAt ℝ (fun y ↦ U y α) x) (α : Fin 4) :
    tensorDiv (idealStressTensor (r ∘ ν) (barotropicPressure r ∘ ν) U) x α =
      vecDiv (fun y ↦ ν y • U y) x * deriv r (ν x) * U x α +
        ν x * eulerEOM (fun y ↦ deriv r (ν y)) U x α := by
  have hdf : DifferentiableAt ℝ (fun y ↦ deriv r (ν y)) x := hdr.comp x hν
  have hrν : DifferentiableAt ℝ (fun y ↦ r (ν y)) x := hr.comp x hν
  have hp_diff : DifferentiableAt ℝ (fun y ↦ barotropicPressure r (ν y)) x := by
    rw [show (fun y ↦ barotropicPressure r (ν y)) = fun y ↦ ν y * deriv r (ν y) - r (ν y) from
      funext fun y ↦ barotropicPressure_def r (ν y)]
    exact (hν.mul hdf).sub hrν
  have hT1 : ∀ γ β : Fin 4, DifferentiableAt ℝ
      (fun y ↦ (ν y * deriv r (ν y)) * U y γ * U y β) x :=
    fun γ β ↦ ((hν.mul hdf).mul (hU γ)).mul (hU β)
  have hT2 : ∀ γ β : Fin 4, DifferentiableAt ℝ
      (fun y ↦ barotropicPressure r (ν y) * minkowskiMetric γ β) x :=
    fun γ β ↦ hp_diff.mul_const (minkowskiMetric γ β)
  have hsplit : idealStressTensor (r ∘ ν) (barotropicPressure r ∘ ν) U =
      fun y γ β ↦ (ν y * deriv r (ν y)) * U y γ * U y β +
        barotropicPressure r (ν y) * minkowskiMetric γ β := by
    ext y γ β; exact idealStressTensor_barotropic_eq r ν U y γ β
  rw [hsplit, tensorDiv_add_fun hT1 hT2 α]
  have hdiv2 :
      tensorDiv (fun y γ β ↦ barotropicPressure r (ν y) * minkowskiMetric γ β) x α =
        ν x * gradContravariant (fun y ↦ deriv r (ν y)) x α := by
    rw [tensorDiv_mul_minkowskiMetric hp_diff α]
    have hνdf : DifferentiableAt ℝ (fun y ↦ ν y * deriv r (ν y)) x := hν.mul hdf
    have hp_fun : (fun y ↦ barotropicPressure r (ν y)) =
        fun y ↦ ν y * deriv r (ν y) - r (ν y) :=
      funext fun y ↦ barotropicPressure_def r (ν y)
    rw [hp_fun, gradContravariant_sub hνdf hrν α,
      gradContravariant_mul hν hdf α, gradContravariant_comp hr hν α]
    ring
  rw [tensorDiv_mul_vec_eulerEOM hν hdf hU α, hdiv2, eulerEOM_def]
  ring

/-- Contraction of `tensorDiv (idealStressTensor (r ∘ ν) (barotropicPressure r ∘ ν) U) x` with a
unit timelike velocity `U x`. -/
theorem minkowskiInner_tensorDiv_idealStressTensor_eq {Ω : Set (Fin 4 → ℝ)} (hΩ : IsOpen Ω)
    {r : ℝ → ℝ} {ν : (Fin 4 → ℝ) → ℝ} {U : (Fin 4 → ℝ) → Fin 4 → ℝ}
    (hU : ∀ y ∈ Ω, IsUnitTimelike (U y)) {x : Fin 4 → ℝ} (hx : x ∈ Ω)
    (hν : DifferentiableAt ℝ ν x) (hr : DifferentiableAt ℝ r (ν x))
    (hdr : DifferentiableAt ℝ (deriv r) (ν x))
    (hU_diff : ∀ α : Fin 4, DifferentiableAt ℝ (fun y ↦ U y α) x) :
    minkowskiInner (U x) (tensorDiv (idealStressTensor (r ∘ ν) (barotropicPressure r ∘ ν) U) x) =
      -vecDiv (fun y ↦ ν y • U y) x * deriv r (ν x) := by
  have hdiv :
      tensorDiv (idealStressTensor (r ∘ ν) (barotropicPressure r ∘ ν) U) x =
        (vecDiv (fun y ↦ ν y • U y) x * deriv r (ν x)) • U x +
          ν x • eulerEOM (fun y ↦ deriv r (ν y)) U x := by
    ext α
    simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_assoc] using
      tensorDiv_idealStressTensor_eq hν hr hdr hU_diff α
  have hdf : DifferentiableAt ℝ (fun y ↦ deriv r (ν y)) x := hdr.comp x hν
  rw [hdiv, minkowskiInner_add_right, minkowskiInner_smul_right, minkowskiInner_smul_right,
    (isUnitTimelike_def (U x)).mp (hU x hx),
    minkowskiInner_eulerEOM_eq_zero hΩ hU hx hdf hU_diff]
  ring

private lemma barotropicEuler_iff_pointwise {Ω : Set (Fin 4 → ℝ)} (hΩ : IsOpen Ω)
    {r : ℝ → ℝ} {ν : (Fin 4 → ℝ) → ℝ} {U : (Fin 4 → ℝ) → Fin 4 → ℝ}
    (hdom : ∀ y ∈ Ω, 0 < ν y ∧ IsUnitTimelike (U y))
    (hν : ∀ x ∈ Ω, DifferentiableAt ℝ ν x) (hr : ∀ x ∈ Ω, DifferentiableAt ℝ r (ν x))
    (hdr : ∀ x ∈ Ω, DifferentiableAt ℝ (deriv r) (ν x))
    (hdr_ne : ∀ x ∈ Ω, deriv r (ν x) ≠ 0)
    (hU_diff : ∀ x ∈ Ω, ∀ α : Fin 4, DifferentiableAt ℝ (fun y ↦ U y α) x) :
    (∀ x ∈ Ω, ∀ α : Fin 4,
        tensorDiv (idealStressTensor (r ∘ ν) (barotropicPressure r ∘ ν) U) x α = 0) ↔
      (∀ x ∈ Ω, vecDiv (fun y ↦ ν y • U y) x = 0 ∧
        ∀ α : Fin 4, eulerEOM (fun y ↦ deriv r (ν y)) U x α = 0) := by
  constructor
  · intro hT x hx
    have hinner := minkowskiInner_tensorDiv_idealStressTensor_eq hΩ
      (fun y hy ↦ (hdom y hy).2) hx (hν x hx) (hr x hx) (hdr x hx) (hU_diff x hx)
    have hT0 : tensorDiv (idealStressTensor (r ∘ ν) (barotropicPressure r ∘ ν) U) x = 0 :=
      funext (hT x hx)
    rw [hT0, minkowskiInner_zero_right] at hinner
    have hcons : vecDiv (fun y ↦ ν y • U y) x = 0 :=
      (mul_eq_zero.mp (by linarith)).resolve_right (hdr_ne x hx)
    refine ⟨hcons, fun α ↦ ?_⟩
    have hdiv := tensorDiv_idealStressTensor_eq (hν x hx) (hr x hx) (hdr x hx) (hU_diff x hx) α
    rw [hT x hx α, hcons] at hdiv
    exact (mul_eq_zero.mp (by linarith)).resolve_left (hdom x hx).1.ne'
  · intro h x hx α
    rw [tensorDiv_idealStressTensor_eq (hν x hx) (hr x hx) (hdr x hx) (hU_diff x hx) α,
      (h x hx).1, (h x hx).2 α]
    ring

/-- Equivalence of the ideal barotropic Euler equations
with the $(f, \nu)$ companion law $(\nu U^\beta)_{,\beta} = 0$ and
equations of motion $U^\beta(f U^\alpha)_{,\beta} + f^{,\alpha} = 0$ for general
barotropic fluids (`lines 259–271`). -/
theorem barotropicEuler_iff {Ω : Set (Fin 4 → ℝ)} (hΩ : IsOpen Ω)
    {r : ℝ → ℝ} [IsBarotropicFluidEOS r] (hr : ContDiffOn ℝ 2 r (Ioi 0))
    {ν : (Fin 4 → ℝ) → ℝ} {U : (Fin 4 → ℝ) → Fin 4 → ℝ}
    (hν : ContDiffOn ℝ 2 ν Ω) (hU : ContDiffOn ℝ 1 U Ω)
    (hdom : ∀ y ∈ Ω, 0 < ν y ∧ IsUnitTimelike (U y)) :
    (∀ x ∈ Ω, ∀ α : Fin 4,
        tensorDiv (idealStressTensor (r ∘ ν) (barotropicPressure r ∘ ν) U) x α = 0) ↔
      (∀ x ∈ Ω, vecDiv (fun y ↦ ν y • U y) x = 0 ∧
        ∀ α : Fin 4, eulerEOM (fun y ↦ deriv r (ν y)) U x α = 0) :=
  barotropicEuler_iff_pointwise hΩ hdom
    (fun x hx ↦ ((hν.of_le (by norm_num)).differentiableOn one_ne_zero).differentiableAt
      (hΩ.mem_nhds hx))
    (fun x hx ↦ IsBarotropicFluidEOS.differentiableAt (ν x) (hdom x hx).1)
    (fun x hx ↦ differentiableAt_deriv_of_contDiffOn_Ioi hr (hdom x hx).1)
    (fun x hx ↦ (IsBarotropicFluidEOS.deriv_pos (r := r) (hdom x hx).1).ne')
    (fun x hx ↦ differentiableAt_pi_of_contDiffOn hΩ hU hx)

private lemma differentiableAt_deriv_energyOfConjIndex {pHat rhoHat : ℝ → ℝ}
    [IsStableBarotropicEOS pHat rhoHat] {μ : ℝ} (hμ : μ ∈ conjIndex pHat '' Ioi 0) :
    DifferentiableAt ℝ (deriv (energyOfConjIndex pHat)) μ := by
  have hμ_pos : 0 < μ := pos_of_mem_image_conjIndex hμ
  have hr_pos : 0 < energyOfConjIndex pHat μ := energyOfConjIndex_pos hμ
  have hr : HasDerivAt (energyOfConjIndex pHat) (deriv (energyOfConjIndex pHat) μ) μ := by
    rw [deriv_energyOfConjIndex (rhoHat := rhoHat) hμ]
    exact hasDerivAt_energyOfConjIndex (rhoHat := rhoHat) hμ
  have hp : HasDerivAt (fun x ↦ pHat (energyOfConjIndex pHat x))
      (deriv pHat (energyOfConjIndex pHat μ) * deriv (energyOfConjIndex pHat) μ) μ :=
    (IsStableBarotropicEOS.hasDerivAt_pHat hr_pos).comp μ hr
  have hdiv := (hr.add hp).fun_div (hasDerivAt_id μ) hμ_pos.ne'
  have hev : (fun x ↦ (energyOfConjIndex pHat x + pHat (energyOfConjIndex pHat x)) / x) =ᶠ[𝓝 μ]
      deriv (energyOfConjIndex pHat) :=
    Filter.eventually_of_mem ((isOpen_image_conjIndex (rhoHat := rhoHat)).mem_nhds hμ)
      fun _ hy ↦ (deriv_energyOfConjIndex (rhoHat := rhoHat) hy).symm
  exact (hdiv.congr_of_eventuallyEq hev.symm).differentiableAt

private lemma differentiableAt_deriv_pressureOfLichnerowicz {pHat rhoHat : ℝ → ℝ}
    [IsStableBarotropicEOS pHat rhoHat] {f : ℝ} (hf : f ∈ lichnerowiczIndex pHat rhoHat '' Ioi 0) :
    DifferentiableAt ℝ (deriv (pressureOfLichnerowicz pHat rhoHat)) f := by
  have hf_pos : 0 < f := pos_of_mem_image_lichnerowiczIndex hf
  have hpi_pos : 0 < pressureOfLichnerowicz pHat rhoHat f := pressureOfLichnerowicz_pos hf
  have hpi : HasDerivAt (pressureOfLichnerowicz pHat rhoHat)
      (deriv (pressureOfLichnerowicz pHat rhoHat) f) f := by
    rw [deriv_pressureOfLichnerowicz hf]
    exact hasDerivAt_pressureOfLichnerowicz hf
  have hrho : HasDerivAt (fun g ↦ rhoHat (pressureOfLichnerowicz pHat rhoHat g))
      (deriv rhoHat (pressureOfLichnerowicz pHat rhoHat f) *
        deriv (pressureOfLichnerowicz pHat rhoHat) f) f :=
    (IsStableBarotropicEOS.hasDerivAt_rhoHat pHat hpi_pos).comp f hpi
  have hdiv := (hrho.add hpi).fun_div (hasDerivAt_id f) hf_pos.ne'
  have hev : (fun g ↦ (rhoHat (pressureOfLichnerowicz pHat rhoHat g) +
        pressureOfLichnerowicz pHat rhoHat g) / g) =ᶠ[𝓝 f]
      deriv (pressureOfLichnerowicz pHat rhoHat) :=
    Filter.eventually_of_mem (isOpen_image_lichnerowiczIndex.mem_nhds hf)
      fun _ hg ↦ (deriv_pressureOfLichnerowicz hg).symm
  exact (hdiv.congr_of_eventuallyEq hev.symm).differentiableAt

/-- Stable barotropic EOS formulation (`lines 240–271`): for a stable barotropic equation of state
`IsStableBarotropicEOS pHat rhoHat` with $r = \hat\nu^{-1}$, $\pi = \hat f^{-1}$, and
$f = r'(\nu)$, the ideal Euler equations for $\rho = r(\nu)$ and $p = \pi(f)$ are equivalent to
$(\nu U^\beta)_{,\beta} = 0$ and $U^\beta(f U^\alpha)_{,\beta} + f^{,\alpha} = 0$. -/
theorem barotropicEuler_iff_of_stableEOS {Ω : Set (Fin 4 → ℝ)} (hΩ : IsOpen Ω)
    {pHat rhoHat : ℝ → ℝ} [IsStableBarotropicEOS pHat rhoHat]
    {ν : (Fin 4 → ℝ) → ℝ} {U : (Fin 4 → ℝ) → Fin 4 → ℝ}
    (hν : ContDiffOn ℝ 2 ν Ω) (hU : ContDiffOn ℝ 1 U Ω)
    (hν_img : ν '' Ω ⊆ conjIndex pHat '' Ioi 0)
    (hU_tl : ∀ y ∈ Ω, IsUnitTimelike (U y)) :
    let r : ℝ → ℝ := energyOfConjIndex pHat
    let π : ℝ → ℝ := pressureOfLichnerowicz pHat rhoHat
    (∀ x ∈ Ω, ∀ α : Fin 4,
        tensorDiv (idealStressTensor (r ∘ ν) (π ∘ (deriv r ∘ ν)) U) x α = 0) ↔
      (∀ x ∈ Ω, vecDiv (fun y ↦ ν y • U y) x = 0 ∧
        ∀ α : Fin 4, eulerEOM (deriv r ∘ ν) U x α = 0) := by
  intro r π
  have hmem : ∀ y ∈ Ω, ν y ∈ conjIndex pHat '' Ioi 0 := fun y hy ↦ hν_img ⟨y, hy, rfl⟩
  have hdom : ∀ y ∈ Ω, 0 < ν y ∧ IsUnitTimelike (U y) :=
    fun y hy ↦ ⟨pos_of_mem_image_conjIndex (hmem y hy), hU_tl y hy⟩
  have hTeq : ∀ x ∈ Ω, ∀ α : Fin 4,
      tensorDiv (idealStressTensor (r ∘ ν) (π ∘ (deriv r ∘ ν)) U) x α =
        tensorDiv (idealStressTensor (r ∘ ν) (barotropicPressure r ∘ ν) U) x α := by
    intro x hx α
    refine tensorDiv_congr_of_eventuallyEq (Eventually.mono (hΩ.mem_nhds hx) fun y hy ↦ ?_) α
    ext γ β
    simp only [idealStressTensor_def, Function.comp_apply]
    dsimp only [r, π]
    rw [pressure_eq_legendre (rhoHat := rhoHat) (hmem y hy), barotropicPressure_def]
  have hiff := barotropicEuler_iff_pointwise (r := r) hΩ hdom
    (fun x hx ↦ ((hν.of_le (by norm_num)).differentiableOn one_ne_zero).differentiableAt
      (hΩ.mem_nhds hx))
    (fun x hx ↦ (hasDerivAt_energyOfConjIndex (rhoHat := rhoHat) (hmem x hx)).differentiableAt)
    (fun x hx ↦ differentiableAt_deriv_energyOfConjIndex (rhoHat := rhoHat) (hmem x hx))
    (fun x hx ↦ (deriv_energyOfConjIndex_pos (rhoHat := rhoHat) (hmem x hx)).ne')
    (fun x hx ↦ differentiableAt_pi_of_contDiffOn hΩ hU hx)
  refine ⟨fun hT ↦ hiff.mp fun x hx α ↦ (hTeq x hx α).symm.trans (hT x hx α),
    fun h x hx α ↦ (hTeq x hx α).trans (hiff.mpr h x hx α)⟩

/-- Dual Lichnerowicz-indexed Euler equivalence: when $f$ takes values in
$\hat f((0,\infty))$ with conjugate density $\nu = \pi'(f)$, pressure $p = \pi(f)$, and energy
$\rho = f\pi'(f) - \pi(f)$, the ideal Euler equations $T^{\alpha\beta}_{,\beta} = 0$ are equivalent
to $(\nu U^\beta)_{,\beta} = 0$ and $U^\beta(f U^\alpha)_{,\beta} + f^{,\alpha} = 0$. -/
theorem barotropicEuler_iff_of_lichnerowicz {Ω : Set (Fin 4 → ℝ)} (hΩ : IsOpen Ω)
    {pHat rhoHat : ℝ → ℝ} [IsStableBarotropicEOS pHat rhoHat]
    {f : (Fin 4 → ℝ) → ℝ} {U : (Fin 4 → ℝ) → Fin 4 → ℝ}
    (hf : ContDiffOn ℝ 2 f Ω) (hU : ContDiffOn ℝ 1 U Ω)
    (hf_img : f '' Ω ⊆ lichnerowiczIndex pHat rhoHat '' Ioi 0)
    (hU_tl : ∀ y ∈ Ω, IsUnitTimelike (U y)) :
    let π : ℝ → ℝ := pressureOfLichnerowicz pHat rhoHat
    let ν : (Fin 4 → ℝ) → ℝ := deriv π ∘ f
    let ρ : (Fin 4 → ℝ) → ℝ := fun y ↦ f y * ν y - π (f y)
    (∀ x ∈ Ω, ∀ α : Fin 4,
        tensorDiv (idealStressTensor ρ (π ∘ f) U) x α = 0) ↔
      (∀ x ∈ Ω, vecDiv (fun y ↦ ν y • U y) x = 0 ∧
        ∀ α : Fin 4, eulerEOM f U x α = 0) := by
  intro π ν ρ
  have hf_mem : ∀ y ∈ Ω, f y ∈ lichnerowiczIndex pHat rhoHat '' Ioi 0 :=
    fun y hy ↦ hf_img ⟨y, hy, rfl⟩
  have hν_pos : ∀ y ∈ Ω, 0 < ν y :=
    fun y hy ↦ deriv_pressureOfLichnerowicz_pos (hf_mem y hy)
  have hf_diff : ∀ x ∈ Ω, DifferentiableAt ℝ f x :=
    fun x hx ↦ ((hf.of_le (by norm_num)).differentiableOn one_ne_zero).differentiableAt
      (hΩ.mem_nhds hx)
  have hπ_diff : ∀ x ∈ Ω, DifferentiableAt ℝ π (f x) :=
    fun x hx ↦ (hasDerivAt_pressureOfLichnerowicz (hf_mem x hx)).differentiableAt
  have hν_diff : ∀ x ∈ Ω, DifferentiableAt ℝ ν x :=
    fun x hx ↦ (differentiableAt_deriv_pressureOfLichnerowicz (hf_mem x hx)).comp x (hf_diff x hx)
  have hU_diff : ∀ x ∈ Ω, ∀ α : Fin 4, DifferentiableAt ℝ (fun y ↦ U y α) x :=
    fun x hx ↦ differentiableAt_pi_of_contDiffOn hΩ hU hx
  have hdiv_eq : ∀ x ∈ Ω, ∀ α : Fin 4,
      tensorDiv (idealStressTensor ρ (π ∘ f) U) x α =
        vecDiv (fun y ↦ ν y • U y) x * f x * U x α + ν x * eulerEOM f U x α := by
    intro x hx α
    have hπf : DifferentiableAt ℝ (fun y ↦ π (f y)) x := (hπ_diff x hx).comp x (hf_diff x hx)
    have hT1 : ∀ γ β : Fin 4, DifferentiableAt ℝ (fun y ↦ (ν y * f y) * U y γ * U y β) x :=
      fun γ β ↦ (((hν_diff x hx).mul (hf_diff x hx)).mul (hU_diff x hx γ)).mul
        (hU_diff x hx β)
    have hT2 : ∀ γ β : Fin 4, DifferentiableAt ℝ (fun y ↦ π (f y) * minkowskiMetric γ β) x :=
      fun γ β ↦ hπf.mul_const (minkowskiMetric γ β)
    have hsplit : idealStressTensor ρ (π ∘ f) U =
        fun y γ β ↦ (ν y * f y) * U y γ * U y β + π (f y) * minkowskiMetric γ β := by
      ext y γ β; rw [idealStressTensor_eq_add_metric]; simp only [ρ, Function.comp_apply]; ring
    rw [hsplit, tensorDiv_add_fun hT1 hT2 α]
    have hdiv2 : tensorDiv (fun y γ β ↦ π (f y) * minkowskiMetric γ β) x α =
        ν x * gradContravariant f x α := by
      rw [tensorDiv_mul_minkowskiMetric hπf α, gradContravariant_comp (hπ_diff x hx) (hf_diff x hx)]
      rfl
    rw [tensorDiv_mul_vec_eulerEOM (hν_diff x hx) (hf_diff x hx) (hU_diff x hx) α, hdiv2,
      eulerEOM_def]
    ring
  constructor
  · intro hT x hx
    have hvec : tensorDiv (idealStressTensor ρ (π ∘ f) U) x =
        (vecDiv (fun y ↦ ν y • U y) x * f x) • U x + ν x • eulerEOM f U x := by
      ext α
      simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_assoc] using hdiv_eq x hx α
    have hinner := congrArg (minkowskiInner (U x)) hvec
    have hT0 : tensorDiv (idealStressTensor ρ (π ∘ f) U) x = 0 := funext (hT x hx)
    rw [hT0, minkowskiInner_zero_right, minkowskiInner_add_right, minkowskiInner_smul_right,
      minkowskiInner_smul_right, (isUnitTimelike_def (U x)).mp (hU_tl x hx),
      minkowskiInner_eulerEOM_eq_zero hΩ hU_tl hx (hf_diff x hx) (hU_diff x hx)] at hinner
    have hf_pos : 0 < f x := pos_of_mem_image_lichnerowiczIndex (hf_mem x hx)
    have hcons : vecDiv (fun y ↦ ν y • U y) x = 0 :=
      (mul_eq_zero.mp (by linarith)).resolve_right hf_pos.ne'
    refine ⟨hcons, fun α ↦ ?_⟩
    have hdiv := hdiv_eq x hx α
    rw [hT x hx α, hcons] at hdiv
    exact (mul_eq_zero.mp (by linarith)).resolve_left (hν_pos x hx).ne'
  · intro h x hx α
    rw [hdiv_eq x hx α, (h x hx).1, (h x hx).2 α]
    ring

/-- Thermobarotropic $(S, \theta)$ Euler equivalence (`\label{rhoofS}`–`\label{eomtheta}`): when
entropy $S$ takes values in $\hat\nu((0,\infty))$ and temperature satisfies $\theta = r'(S)$ on
$\Omega$, the ideal Euler equations for energy $\rho = r(S)$ and pressure $p = \pi(\theta)$ are
equivalent to entropy conservation $(S U^\beta)_{,\beta} = 0$ and the temperature equations of
motion $U^\beta(\theta U^\alpha)_{,\beta} + \theta^{,\alpha} = 0$. -/
theorem thermobarotropicEuler_iff {Ω : Set (Fin 4 → ℝ)} (hΩ : IsOpen Ω)
    {pHat rhoHat : ℝ → ℝ} [IsStableBarotropicEOS pHat rhoHat]
    {S θ : (Fin 4 → ℝ) → ℝ} {U : (Fin 4 → ℝ) → Fin 4 → ℝ}
    (hS : ContDiffOn ℝ 2 S Ω) (hU : ContDiffOn ℝ 1 U Ω)
    (hS_img : S '' Ω ⊆ conjIndex pHat '' Ioi 0)
    (hU_tl : ∀ y ∈ Ω, IsUnitTimelike (U y))
    (hθ : ∀ y ∈ Ω, θ y = deriv (energyOfConjIndex pHat) (S y)) :
    let r : ℝ → ℝ := energyOfConjIndex pHat
    let π : ℝ → ℝ := pressureOfLichnerowicz pHat rhoHat
    (∀ x ∈ Ω, ∀ α : Fin 4,
        tensorDiv (idealStressTensor (r ∘ S) (π ∘ θ) U) x α = 0) ↔
      (∀ x ∈ Ω, vecDiv (fun y ↦ S y • U y) x = 0 ∧
        ∀ α : Fin 4, eulerEOM θ U x α = 0) := by
  intro r π
  have hev_θ : ∀ x ∈ Ω, θ =ᶠ[𝓝 x] (deriv r ∘ S) :=
    fun x hx ↦ Eventually.mono (hΩ.mem_nhds hx) fun y hy ↦ hθ y hy
  have hTeq : ∀ x ∈ Ω, ∀ α : Fin 4,
      tensorDiv (idealStressTensor (r ∘ S) (π ∘ θ) U) x α =
        tensorDiv (idealStressTensor (r ∘ S) (π ∘ (deriv r ∘ S)) U) x α := by
    intro x hx α
    refine tensorDiv_congr_of_eventuallyEq ((hev_θ x hx).mono fun y hy ↦ ?_) α
    ext γ β; simp only [idealStressTensor_def, Function.comp_apply] at *; rw [hy]
  have hEeq : ∀ x ∈ Ω, ∀ α : Fin 4, eulerEOM θ U x α = eulerEOM (deriv r ∘ S) U x α :=
    fun x hx α ↦ eulerEOM_congr_of_eventuallyEq U (hev_θ x hx) α
  have hbase := barotropicEuler_iff_of_stableEOS hΩ hS hU hS_img hU_tl
  constructor
  · intro hT x hx
    have h1 := (hbase.mp fun y hy α ↦ (hTeq y hy α).symm.trans (hT y hy α)) x hx
    exact ⟨h1.1, fun α ↦ (hEeq x hx α).trans (h1.2 α)⟩
  · intro h x hx α
    have h1 := (hbase.mpr fun y hy ↦
      ⟨(h y hy).1, fun β ↦ (hEeq y hy β).symm.trans ((h y hy).2 β)⟩) x hx α
    exact (hTeq x hx α).trans h1

/-- Temperature-parameterized thermobarotropic $(S, \theta)$ Euler equivalence: when temperature
$\theta$ takes
values in $\hat f((0,\infty))$ with $S = \pi'(\theta)$, $\rho = \theta\pi'(\theta) - \pi(\theta)$,
and $p = \pi(\theta)$, the ideal Euler equations are equivalent to $(S U^\beta)_{,\beta} = 0$ and
$U^\beta(\theta U^\alpha)_{,\beta} + \theta^{,\alpha} = 0$. -/
theorem thermobarotropicEuler_iff_of_temperature {Ω : Set (Fin 4 → ℝ)} (hΩ : IsOpen Ω)
    {pHat rhoHat : ℝ → ℝ} [IsStableBarotropicEOS pHat rhoHat]
    {θ : (Fin 4 → ℝ) → ℝ} {U : (Fin 4 → ℝ) → Fin 4 → ℝ}
    (hθ : ContDiffOn ℝ 2 θ Ω) (hU : ContDiffOn ℝ 1 U Ω)
    (hθ_img : θ '' Ω ⊆ lichnerowiczIndex pHat rhoHat '' Ioi 0)
    (hU_tl : ∀ y ∈ Ω, IsUnitTimelike (U y)) :
    let π : ℝ → ℝ := pressureOfLichnerowicz pHat rhoHat
    let S : (Fin 4 → ℝ) → ℝ := deriv π ∘ θ
    let ρ : (Fin 4 → ℝ) → ℝ := fun y ↦ θ y * deriv π (θ y) - π (θ y)
    (∀ x ∈ Ω, ∀ α : Fin 4,
        tensorDiv (idealStressTensor ρ (π ∘ θ) U) x α = 0) ↔
      (∀ x ∈ Ω, vecDiv (fun y ↦ S y • U y) x = 0 ∧
        ∀ α : Fin 4, eulerEOM θ U x α = 0) :=
  barotropicEuler_iff_of_lichnerowicz hΩ hθ hU hθ_img hU_tl

/-- Isentropic $(n, h)$ Euler equivalence (`\label{rhoofn}`–`\label{eomh}`): for a general
barotropic EOS $r$ with particle number density $n > 0$ and enthalpy
$h = (\rho + p) / n = (r(n) + \check p(n)) / n$, the ideal Euler equations for $\rho = r(n)$ and
$p = \check p(n)$ are equivalent to particle conservation $(n U^\beta)_{,\beta} = 0$ and the
enthalpy equations of motion $U^\beta(h U^\alpha)_{,\beta} + h^{,\alpha} = 0$. -/
theorem isentropicEuler_iff {Ω : Set (Fin 4 → ℝ)} (hΩ : IsOpen Ω)
    {r : ℝ → ℝ} [IsBarotropicFluidEOS r] (hr : ContDiffOn ℝ 2 r (Ioi 0))
    {n h : (Fin 4 → ℝ) → ℝ} {U : (Fin 4 → ℝ) → Fin 4 → ℝ}
    (hn : ContDiffOn ℝ 2 n Ω) (hU : ContDiffOn ℝ 1 U Ω)
    (hdom : ∀ y ∈ Ω, 0 < n y ∧ IsUnitTimelike (U y))
    (hh : ∀ y ∈ Ω, h y = (r (n y) + barotropicPressure r (n y)) / n y) :
    (∀ x ∈ Ω, ∀ α : Fin 4,
        tensorDiv (idealStressTensor (r ∘ n) (barotropicPressure r ∘ n) U) x α = 0) ↔
      (∀ x ∈ Ω, vecDiv (fun y ↦ n y • U y) x = 0 ∧
        ∀ α : Fin 4, eulerEOM h U x α = 0) := by
  have hev_h : ∀ x ∈ Ω, h =ᶠ[𝓝 x] (fun y ↦ deriv r (n y)) := fun x hx ↦
    Eventually.mono (hΩ.mem_nhds hx) fun y hy ↦ by
      rw [hh y hy, add_barotropicPressure_self, mul_div_cancel_left₀ _ (hdom y hy).1.ne']
  have hEeq : ∀ x ∈ Ω, ∀ α : Fin 4, eulerEOM h U x α = eulerEOM (fun y ↦ deriv r (n y)) U x α :=
    fun x hx α ↦ eulerEOM_congr_of_eventuallyEq U (hev_h x hx) α
  have hbase := barotropicEuler_iff hΩ hr hn hU hdom
  constructor
  · intro hT x hx
    have h1 := (hbase.mp hT) x hx
    exact ⟨h1.1, fun α ↦ (hEeq x hx α).trans (h1.2 α)⟩
  · intro he x hx α
    exact hbase.mpr (fun y hy ↦ ⟨(he y hy).1, fun β ↦ (hEeq y hy β).symm.trans ((he y hy).2 β)⟩)
      x hx α

/-- Stable-EOS isentropic $(n, h)$ Euler equivalence (`\label{pofh}`–`\label{eomh}`): when
`IsStableBarotropicEOS pHat rhoHat` holds with $r = \hat\nu^{-1}$, $\pi = \hat f^{-1}$,
$n(\Omega) \subseteq \hat\nu((0,\infty))$, and enthalpy $h = (\rho + p)/n$, the ideal Euler
equations for $\rho = r(n)$ and $p = \pi(h)$ are equivalent to $(n U^\beta)_{,\beta} = 0$ and
$U^\beta(h U^\alpha)_{,\beta} + h^{,\alpha} = 0$. -/
theorem isentropicEuler_iff_of_stableEOS {Ω : Set (Fin 4 → ℝ)} (hΩ : IsOpen Ω)
    {pHat rhoHat : ℝ → ℝ} [IsStableBarotropicEOS pHat rhoHat]
    {n h : (Fin 4 → ℝ) → ℝ} {U : (Fin 4 → ℝ) → Fin 4 → ℝ}
    (hn : ContDiffOn ℝ 2 n Ω) (hU : ContDiffOn ℝ 1 U Ω)
    (hn_img : n '' Ω ⊆ conjIndex pHat '' Ioi 0)
    (hU_tl : ∀ y ∈ Ω, IsUnitTimelike (U y))
    (hh : ∀ y ∈ Ω, h y = (energyOfConjIndex pHat (n y) +
      barotropicPressure (energyOfConjIndex pHat) (n y)) / n y) :
    let r : ℝ → ℝ := energyOfConjIndex pHat
    let π : ℝ → ℝ := pressureOfLichnerowicz pHat rhoHat
    (∀ x ∈ Ω, ∀ α : Fin 4,
        tensorDiv (idealStressTensor (r ∘ n) (π ∘ h) U) x α = 0) ↔
      (∀ x ∈ Ω, vecDiv (fun y ↦ n y • U y) x = 0 ∧
        ∀ α : Fin 4, eulerEOM h U x α = 0) := by
  intro r π
  have hmem : ∀ y ∈ Ω, n y ∈ conjIndex pHat '' Ioi 0 := fun y hy ↦ hn_img ⟨y, hy, rfl⟩
  have hev_h : ∀ x ∈ Ω, h =ᶠ[𝓝 x] (deriv r ∘ n) := fun x hx ↦
    Eventually.mono (hΩ.mem_nhds hx) fun y hy ↦ by
      have hn_pos : 0 < n y := pos_of_mem_image_conjIndex (hmem y hy)
      rw [hh y hy, add_barotropicPressure_self, mul_div_cancel_left₀ _ hn_pos.ne']; rfl
  have hTeq : ∀ x ∈ Ω, ∀ α : Fin 4,
      tensorDiv (idealStressTensor (r ∘ n) (π ∘ h) U) x α =
        tensorDiv (idealStressTensor (r ∘ n) (π ∘ (deriv r ∘ n)) U) x α := by
    intro x hx α
    refine tensorDiv_congr_of_eventuallyEq ((hev_h x hx).mono fun y hy ↦ ?_) α
    ext γ β; simp only [idealStressTensor_def, Function.comp_apply] at *; rw [hy]
  have hEeq : ∀ x ∈ Ω, ∀ α : Fin 4, eulerEOM h U x α = eulerEOM (deriv r ∘ n) U x α :=
    fun x hx α ↦ eulerEOM_congr_of_eventuallyEq U (hev_h x hx) α
  have hbase := barotropicEuler_iff_of_stableEOS hΩ hn hU hn_img hU_tl
  constructor
  · intro hT x hx
    have h1 := (hbase.mp fun y hy α ↦ (hTeq y hy α).symm.trans (hT y hy α)) x hx
    exact ⟨h1.1, fun α ↦ (hEeq x hx α).trans (h1.2 α)⟩
  · intro he x hx α
    have h1 := (hbase.mpr fun y hy ↦
      ⟨(he y hy).1, fun β ↦ (hEeq y hy β).symm.trans ((he y hy).2 β)⟩) x hx α
    exact (hTeq x hx α).trans h1

end BarotropicEuler

end Papers.arxiv_2308_12135

end
