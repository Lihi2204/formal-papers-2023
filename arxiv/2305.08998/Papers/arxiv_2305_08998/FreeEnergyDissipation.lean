module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elvis do A. Soares, Amaro G. Barreto,
   Frederico W. Tavares, "Exponential Integrators for Phase-Field Equations using
   Pseudo-spectral Methods: A Python Implementation", arXiv:2305.08998,
   https://arxiv.org/abs/2305.08998. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_08998.VariationalPhaseField

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Phase-Field Crystal Variational Structure, Mass Conservation, and Free-Energy Dissipation

Continuation of Section 2.1 ("Phase-Field Models with Conserved Order Parameters") of
Elvis do A. Soares, Amaro G. Barreto Jr., and Frederico W. Tavares (`arXiv:2305.08998`):

1. **Phase-Field Crystal (PFC) model**:
   Swift–Hohenberg-type free energy `pfcFreeEnergy`, chemical potential `pfcChemPot`, Gateaux
   first-variation identity `hasDerivAt_pfcFreeEnergy_variation`, and sixth-order PDE reduction
   `pfcDynamics_eq_conserved`.
2. **Mass conservation, free-energy dissipation, and sign erratum witness**:
   conservation of total order parameter (`conserved_mass_deriv_zero`, `conserved_mass_const`),
   non-positivity of free-energy time derivative (`freeEnergy_dissipation_identity`,
   `freeEnergy_dissipation_nonpos`, `chFreeEnergy_dissipation_nonpos`,
   `pfcFreeEnergy_dissipation_nonpos`), and the 1D periodic counterexample
   `erratum1_free_energy_evolution_counterexample` showing `-∫ M(η) [∇(δF/δη)]² < 0`.

## Main declarations

* `Papers.arxiv_2305_08998.pfcFreeEnergy`, `pfcChemPot`, `hasDerivAt_pfcFreeEnergy_variation`,
  `pfcDynamics_eq_conserved`.
* `Papers.arxiv_2305_08998.conserved_mass_deriv_zero`, `conserved_mass_const`,
  `freeEnergy_dissipation_identity`, `freeEnergy_dissipation_nonpos`,
  `chFreeEnergy_dissipation_identity`, `chFreeEnergy_dissipation_nonpos`,
  `pfcFreeEnergy_dissipation_identity`, `pfcFreeEnergy_dissipation_nonpos`,
  `erratum1_free_energy_evolution_counterexample`.

## Source correspondence

* `main.tex` (Section 2.1, lines 110–131):
  * `\label{eq:pfc_equation}`, lines 110–123:
    `pfcFreeEnergy`, `pfcChemPot`, `hasDerivAt_pfcFreeEnergy_variation`,
    `pfcDynamics_eq_conserved`.
  * `\label{eq:free-energy-evolution}`, lines 125–130:
    `conserved_mass_deriv_zero`, `freeEnergy_dissipation_identity`,
    `freeEnergy_dissipation_nonpos`, `chFreeEnergy_dissipation_nonpos`,
    `pfcFreeEnergy_dissipation_nonpos`, `erratum1_free_energy_evolution_counterexample`.

## Formalization Notes

In `main.tex` (line 127),
the free-energy evolution rate is printed as
`\dv{F}{t} = - \int_V \dd{\vb*{r}} M(\eta) \qty[\grad(\fdv{F[\eta]}{\eta})]^2 \geq 0`,
with `\geq 0` instead of `\leq 0` despite the leading minus sign and positive mobility `M(\eta)`
(`erratum1_free_energy_evolution_counterexample`).
-/

public section

open Filter MeasureTheory Topology
open scoped ContDiff NNReal

namespace Papers.arxiv_2305_08998

/-! ### 1. Phase-Field Crystal Free Energy, Chemical Potential, and Dynamics -/

section PhaseFieldCrystal

variable {d : ℕ}

/-- Phase-Field Crystal (PFC) free-energy functional on `(0, L)^d`:
`F[η] = ∫_{(0, L)^d} ((1/2) η (1 + Δ)² η + (1/4) η² (2 r + η²)) dx`. -/
@[expose] noncomputable def pfcFreeEnergy (L r : ℝ) (η : (Fin d → ℝ) → ℝ) : ℝ :=
  ∫ x in PeriodicBox.boxDomain (fun _ ↦ 0) (fun _ ↦ L),
    ((1 / 2) * η x * (η x + 2 * boxLaplacian η x + boxLaplacian (boxLaplacian η) x) +
      (1 / 4) * η x ^ 2 * (2 * r + η x ^ 2))

/-- Definitional formula for `pfcFreeEnergy`. -/
theorem pfcFreeEnergy_def (L r : ℝ) :
    pfcFreeEnergy L r = fun η : (Fin d → ℝ) → ℝ ↦
      ∫ x in PeriodicBox.boxDomain (fun _ ↦ 0) (fun _ ↦ L),
        ((1 / 2) * η x * (η x + 2 * boxLaplacian η x + boxLaplacian (boxLaplacian η) x) +
          (1 / 4) * η x ^ 2 * (2 * r + η x ^ 2)) := rfl

/-- Evaluation formula for `pfcFreeEnergy`. -/
@[simp, grind =]
theorem pfcFreeEnergy_apply (L r : ℝ) (η : (Fin d → ℝ) → ℝ) :
    pfcFreeEnergy L r η =
      ∫ x in PeriodicBox.boxDomain (fun _ ↦ 0) (fun _ ↦ L),
        ((1 / 2) * η x * (η x + 2 * boxLaplacian η x + boxLaplacian (boxLaplacian η) x) +
          (1 / 4) * η x ^ 2 * (2 * r + η x ^ 2)) := rfl

/-- Phase-Field Crystal chemical potential
`δF/δη = Δ² η + 2 Δ η + (1 + r) η + η³`. -/
@[expose] noncomputable def pfcChemPot (r : ℝ) (η : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) : ℝ :=
  boxLaplacian (boxLaplacian η) x + 2 * boxLaplacian η x + (1 + r) * η x + η x ^ 3

/-- Definitional formula for `pfcChemPot`. -/
theorem pfcChemPot_def (r : ℝ) (η : (Fin d → ℝ) → ℝ) :
    pfcChemPot r η = fun x ↦
      boxLaplacian (boxLaplacian η) x + 2 * boxLaplacian η x + (1 + r) * η x + η x ^ 3 := rfl

/-- Evaluation formula for `pfcChemPot`. -/
@[simp, grind =]
theorem pfcChemPot_apply (r : ℝ) (η : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) :
    pfcChemPot r η x =
      boxLaplacian (boxLaplacian η) x + 2 * boxLaplacian η x + (1 + r) * η x + η x ^ 3 := rfl

private theorem boxLaplacian_add_smul {f g : (Fin d → ℝ) → ℝ} (hf : ContDiff ℝ 2 f)
    (hg : ContDiff ℝ 2 g) (ε : ℝ) (x : Fin d → ℝ) :
    boxLaplacian (f + ε • g) x = boxLaplacian f x + ε * boxLaplacian g x := by
  change (∑ j : Fin d, partialDeriv j (partialDeriv j (f + ε • g)) x) =
    (∑ j : Fin d, partialDeriv j (partialDeriv j f) x) +
      ε * ∑ j : Fin d, partialDeriv j (partialDeriv j g) x
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have h1 : partialDeriv j (f + ε • g) = partialDeriv j f + ε • partialDeriv j g :=
    funext fun y ↦ partialDeriv_add_smul (hf.of_le (by norm_num)) (hg.of_le (by norm_num)) ε j y
  rw [h1, partialDeriv_add_smul (contDiff_partialDeriv (k := 1) hf j)
    (contDiff_partialDeriv (k := 1) hg j) ε j x]

private theorem pfcFreeEnergy_pairing_eq {L : ℝ} (hL : 0 < L) (r : ℝ)
    {η ψ : (Fin d → ℝ) → ℝ} (hη : ContDiff ℝ 4 η) (hψ : ContDiff ℝ 4 ψ)
    (hη_per : ∀ x (n : Fin d → ℤ), η (fun i ↦ x i + (n i : ℝ) * L) = η x)
    (hψ_per : ∀ x (n : Fin d → ℤ), ψ (fun i ↦ x i + (n i : ℝ) * L) = ψ x) :
    (∫ x in PeriodicBox.boxDomain (fun _ ↦ 0) (fun _ ↦ L),
      ((1 / 2) * (ψ x * (η x + 2 * boxLaplacian η x + boxBiharmonic η x) +
        η x * (ψ x + 2 * boxLaplacian ψ x + boxBiharmonic ψ x)) +
        (r * η x + η x ^ 3) * ψ x)) =
      ∫ x in PeriodicBox.boxDomain (fun _ ↦ 0) (fun _ ↦ L), pfcChemPot r η x * ψ x := by
  let D : Set (Fin d → ℝ) := PeriodicBox.boxDomain (fun _ ↦ 0) (fun _ ↦ L)
  have hη2 : ContDiff ℝ 2 η := hη.of_le (by norm_num)
  have hψ2 : ContDiff ℝ 2 ψ := hψ.of_le (by norm_num)
  let L_op : ((Fin d → ℝ) → ℝ) → (Fin d → ℝ) → ℝ := fun u x ↦
    u x + 2 * boxLaplacian u x + boxBiharmonic u x
  have hlap_c (u : (Fin d → ℝ) → ℝ) (hu : ContDiff ℝ 2 u) : Continuous (boxLaplacian u) :=
    (contDiff_boxLaplacian_of_succ (k := 0) (show ContDiff ℝ (0 + 2 : ℕ) u from hu)).continuous
  have hbih_c (u : (Fin d → ℝ) → ℝ) (hu : ContDiff ℝ 4 u) : Continuous (boxBiharmonic u) :=
    hlap_c _ (contDiff_boxLaplacian_of_succ (k := 2) (show ContDiff ℝ (2 + 2 : ℕ) u from hu))
  have hL_cont (u : (Fin d → ℝ) → ℝ) (hu : ContDiff ℝ 4 u) : Continuous (L_op u) :=
    (hu.continuous.add (continuous_const.mul (hlap_c u (hu.of_le (by norm_num))))).add
      (hbih_c u hu)
  have hint_a : IntegrableOn (fun x ↦ (1 / 2) * (ψ x * L_op η x)) D volume :=
    integrableOn_boxDomain_of_continuous L
      (continuous_const.mul (hψ.continuous.mul (hL_cont η hη)))
  have hint_b : IntegrableOn (fun x ↦ (1 / 2) * (η x * L_op ψ x)) D volume :=
    integrableOn_boxDomain_of_continuous L
      (continuous_const.mul (hη.continuous.mul (hL_cont ψ hψ)))
  have hint_c : IntegrableOn (fun x ↦ (r * η x + η x ^ 3) * ψ x) D volume :=
    integrableOn_boxDomain_of_continuous L
      ((((continuous_const (y := r)).mul hη.continuous).add (hη.continuous.pow 3)).mul
        hψ.continuous)
  have hsym_L : (∫ x in D, η x * L_op ψ x) = ∫ x in D, ψ x * L_op η x := by
    have hi1 : IntegrableOn (fun x ↦ η x * ψ x) D volume :=
      integrableOn_boxDomain_of_continuous L (hη.continuous.mul hψ.continuous)
    have hi2 : IntegrableOn (fun x ↦ 2 * (η x * boxLaplacian ψ x)) D volume :=
      integrableOn_boxDomain_of_continuous L
        (continuous_const.mul (hη.continuous.mul (hlap_c ψ hψ2)))
    have hi3 : IntegrableOn (fun x ↦ η x * boxBiharmonic ψ x) D volume :=
      integrableOn_boxDomain_of_continuous L (hη.continuous.mul (hbih_c ψ hψ))
    have hj1 : IntegrableOn (fun x ↦ ψ x * η x) D volume :=
      integrableOn_boxDomain_of_continuous L (hψ.continuous.mul hη.continuous)
    have hj2 : IntegrableOn (fun x ↦ 2 * (ψ x * boxLaplacian η x)) D volume :=
      integrableOn_boxDomain_of_continuous L
        (continuous_const.mul (hψ.continuous.mul (hlap_c η hη2)))
    have hj3 : IntegrableOn (fun x ↦ ψ x * boxBiharmonic η x) D volume :=
      integrableOn_boxDomain_of_continuous L (hψ.continuous.mul (hbih_c η hη))
    have hint_lhs : (∫ x in D, η x * L_op ψ x) =
        ∫ x in D, ((η x * ψ x + 2 * (η x * boxLaplacian ψ x)) + η x * boxBiharmonic ψ x) :=
      setIntegral_congr_fun (PeriodicBox.measurableSet_boxDomain _ _) fun x _ ↦ by
        simp only [L_op]; ring
    have hint_rhs : (∫ x in D, ψ x * L_op η x) =
        ∫ x in D, ((ψ x * η x + 2 * (ψ x * boxLaplacian η x)) + ψ x * boxBiharmonic η x) :=
      setIntegral_congr_fun (PeriodicBox.measurableSet_boxDomain _ _) fun x _ ↦ by
        simp only [L_op]; ring
    rw [hint_lhs, hint_rhs,
      integral_add (f := fun x ↦ η x * ψ x + 2 * (η x * boxLaplacian ψ x))
        (g := fun x ↦ η x * boxBiharmonic ψ x) (hi1.add hi2) hi3,
      integral_add (f := fun x ↦ η x * ψ x)
        (g := fun x ↦ 2 * (η x * boxLaplacian ψ x)) hi1 hi2,
      integral_add (f := fun x ↦ ψ x * η x + 2 * (ψ x * boxLaplacian η x))
        (g := fun x ↦ ψ x * boxBiharmonic η x) (hj1.add hj2) hj3,
      integral_add (f := fun x ↦ ψ x * η x)
        (g := fun x ↦ 2 * (ψ x * boxLaplacian η x)) hj1 hj2,
      integral_const_mul, integral_const_mul]
    have ht1 : (∫ x in D, η x * ψ x) = ∫ x in D, ψ x * η x :=
      setIntegral_congr_fun (PeriodicBox.measurableSet_boxDomain _ _) fun x _ ↦ mul_comm _ _
    have ht2 : (∫ x in D, η x * boxLaplacian ψ x) = ∫ x in D, ψ x * boxLaplacian η x := by
      rw [← integral_boxLaplacian_mul_eq_mul_boxLaplacian hL hη2 hψ2 hη_per hψ_per]
      exact setIntegral_congr_fun (PeriodicBox.measurableSet_boxDomain _ _) fun x _ ↦ mul_comm _ _
    have ht3 : (∫ x in D, η x * boxBiharmonic ψ x) = ∫ x in D, ψ x * boxBiharmonic η x := by
      rw [← integral_boxBiharmonic_mul_eq_mul_boxBiharmonic hL hη hψ hη_per hψ_per]
      exact setIntegral_congr_fun (PeriodicBox.measurableSet_boxDomain _ _) fun x _ ↦ mul_comm _ _
    rw [ht1, ht2, ht3]
  have hsplit_all : (fun x ↦ (1 / 2) * (ψ x * L_op η x + η x * L_op ψ x) +
      (r * η x + η x ^ 3) * ψ x) =
      fun x ↦ ((1 / 2) * (ψ x * L_op η x) + (1 / 2) * (η x * L_op ψ x)) +
        (r * η x + η x ^ 3) * ψ x := by ext x; ring
  have hint_ab : IntegrableOn
      (fun x ↦ (1 / 2) * (ψ x * L_op η x) + (1 / 2) * (η x * L_op ψ x)) D volume :=
    hint_a.add hint_b
  have hint_psiL : IntegrableOn (fun x ↦ ψ x * L_op η x) D volume :=
    integrableOn_boxDomain_of_continuous L (hψ.continuous.mul (hL_cont η hη))
  change (∫ x in D,
    (1 / 2) * (ψ x * L_op η x + η x * L_op ψ x) + (r * η x + η x ^ 3) * ψ x) = _
  rw [hsplit_all, integral_add hint_ab hint_c, integral_add hint_a hint_b,
    integral_const_mul, integral_const_mul, hsym_L, ← two_mul, ← mul_assoc,
    show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_mul, ← integral_add hint_psiL hint_c]
  refine setIntegral_congr_fun (PeriodicBox.measurableSet_boxDomain _ _) fun x _ ↦ ?_
  simp only [pfcChemPot_apply, boxBiharmonic_apply, L_op]
  ring

private theorem contDiff_uncurry_boxLaplacian {k : ℕ} {η : ℝ → (Fin d → ℝ) → ℝ}
    (hη : ContDiff ℝ (k + 2 : ℕ) (Function.uncurry η)) :
    ContDiff ℝ k (Function.uncurry fun t x ↦ boxLaplacian (η t) x) := by
  have heq : (Function.uncurry fun t x ↦ boxLaplacian (η t) x) =
      fun p : ℝ × (Fin d → ℝ) ↦ ∑ j : Fin d, partialDeriv j (partialDeriv j (η p.1)) p.2 := rfl
  rw [heq]
  refine ContDiff.sum fun j _ ↦ ?_
  exact contDiff_uncurry_partialDeriv (k := k)
    (contDiff_uncurry_partialDeriv (k := k + 1) (by simpa [Nat.add_assoc] using hη) j) j

private theorem deriv_boxLaplacian_eq {η : ℝ → (Fin d → ℝ) → ℝ}
    (hη : ContDiff ℝ 3 (Function.uncurry η)) (t₀ : ℝ) (x : Fin d → ℝ) :
    deriv (fun τ ↦ boxLaplacian (η τ) x) t₀ =
      boxLaplacian (fun y ↦ deriv (fun τ ↦ η τ y) t₀) x := by
  have hcd (j : Fin d) : ContDiff ℝ 1 (fun τ ↦ partialDeriv j (partialDeriv j (η τ)) x) :=
    (contDiff_uncurry_partialDeriv (k := 1)
      (contDiff_uncurry_partialDeriv (k := 2) (show ContDiff ℝ (2 + 1 : ℕ) _ from hη) j) j).comp
      (contDiff_id.prodMk contDiff_const)
  have hsum : deriv (fun τ ↦ ∑ j : Fin d, partialDeriv j (partialDeriv j (η τ)) x) t₀ =
      ∑ j : Fin d, deriv (fun τ ↦ partialDeriv j (partialDeriv j (η τ)) x) t₀ := by
    convert (HasDerivAt.sum fun j (_ : j ∈ Finset.univ) ↦
      ((hcd j).differentiable one_ne_zero t₀).hasDerivAt).deriv using 1
    congr 1; ext τ; simp
  have hlap_fn : (fun τ ↦ boxLaplacian (η τ) x) =
      fun τ ↦ ∑ j : Fin d, partialDeriv j (partialDeriv j (η τ)) x := rfl
  rw [hlap_fn, hsum, boxLaplacian_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [deriv_partialDeriv_eq
    (contDiff_uncurry_partialDeriv (k := 2) (show ContDiff ℝ (2 + 1 : ℕ) _ from hη) j) j t₀ x]
  congr 1
  exact funext fun y ↦ deriv_partialDeriv_eq (hη.of_le (by norm_num)) j t₀ y

private theorem hasDerivAt_pfcFreeEnergy_curve {L : ℝ} (hL : 0 < L) (r : ℝ)
    {γ : ℝ → (Fin d → ℝ) → ℝ} (hγ1 : ContDiff ℝ 1 (Function.uncurry γ)) (t₀ : ℝ)
    (hγ_x0 : ContDiff ℝ 4 (γ t₀))
    (hγ_per0 : ∀ x (n : Fin d → ℤ), γ t₀ (fun i ↦ x i + (n i : ℝ) * L) = γ t₀ x)
    (hlap_cont : Continuous (Function.uncurry fun t x ↦ boxLaplacian (γ t) x))
    (hbih_cont : Continuous (Function.uncurry fun t x ↦ boxBiharmonic (γ t) x))
    (hdt_lap : ∀ t x, HasDerivAt (fun τ ↦ boxLaplacian (γ τ) x)
      (boxLaplacian (fun y ↦ deriv (fun τ ↦ γ τ y) t) x) t)
    (hdt_bih : ∀ t x, HasDerivAt (fun τ ↦ boxBiharmonic (γ τ) x)
      (boxBiharmonic (fun y ↦ deriv (fun τ ↦ γ τ y) t) x) t)
    (hψ_lap_cont : Continuous (Function.uncurry fun t x ↦
      boxLaplacian (fun y ↦ deriv (fun τ ↦ γ τ y) t) x))
    (hψ_bih_cont : Continuous (Function.uncurry fun t x ↦
      boxBiharmonic (fun y ↦ deriv (fun τ ↦ γ τ y) t) x))
    (hψ_cd0 : ContDiff ℝ 4 (fun y ↦ deriv (fun τ ↦ γ τ y) t₀))
    (hψ_per0 : ∀ x (n : Fin d → ℤ),
      deriv (fun τ ↦ γ τ (fun i ↦ x i + (n i : ℝ) * L)) t₀ = deriv (fun τ ↦ γ τ x) t₀) :
    HasDerivAt (fun t ↦ pfcFreeEnergy L r (γ t))
      (∫ x in PeriodicBox.boxDomain (fun _ ↦ 0) (fun _ ↦ L),
        pfcChemPot r (γ t₀) x * deriv (fun τ ↦ γ τ x) t₀) t₀ := by
  let L_op : ((Fin d → ℝ) → ℝ) → (Fin d → ℝ) → ℝ := fun u x ↦
    u x + 2 * boxLaplacian u x + boxBiharmonic u x
  let g : ℝ → (Fin d → ℝ) → ℝ := fun t x ↦
    (1 / 2) * γ t x * L_op (γ t) x + (1 / 4) * (γ t x) ^ 2 * (2 * r + (γ t x) ^ 2)
  let g' : ℝ → (Fin d → ℝ) → ℝ := fun t x ↦
    (1 / 2) * (deriv (fun τ ↦ γ τ x) t * L_op (γ t) x +
      γ t x * L_op (fun y ↦ deriv (fun τ ↦ γ τ y) t) x) +
      (r * γ t x + (γ t x) ^ 3) * deriv (fun τ ↦ γ τ x) t
  have hdt_γ (t : ℝ) (x : Fin d → ℝ) :
      HasDerivAt (fun τ ↦ γ τ x) (deriv (fun τ ↦ γ τ x) t) t :=
    ((hγ1.comp (contDiff_id.prodMk (contDiff_const (c := x)))).differentiable
      one_ne_zero t).hasDerivAt
  have hdt_cont := continuous_uncurry_timeDeriv hγ1
  have hL_cont : Continuous (Function.uncurry fun t x ↦ L_op (γ t) x) :=
    (hγ1.continuous.add (continuous_const.mul hlap_cont)).add hbih_cont
  have hLψ_cont : Continuous (Function.uncurry fun t x ↦
      L_op (fun y ↦ deriv (fun τ ↦ γ τ y) t) x) :=
    (hdt_cont.add (continuous_const.mul hψ_lap_cont)).add hψ_bih_cont
  have hg_cont : Continuous (Function.uncurry g) := by
    change Continuous fun p : ℝ × (Fin d → ℝ) ↦
      (1 / 2) * γ p.1 p.2 * L_op (γ p.1) p.2 +
        (1 / 4) * (γ p.1 p.2) ^ 2 * (2 * r + (γ p.1 p.2) ^ 2)
    exact ((continuous_const.mul hγ1.continuous).mul hL_cont).add
      ((continuous_const.mul (hγ1.continuous.pow 2)).mul
        (continuous_const.add (hγ1.continuous.pow 2)))
  have hg'_cont : Continuous (Function.uncurry g') := by
    change Continuous fun p : ℝ × (Fin d → ℝ) ↦
      (1 / 2) * (deriv (fun τ ↦ γ τ p.2) p.1 * L_op (γ p.1) p.2 +
        γ p.1 p.2 * L_op (fun y ↦ deriv (fun τ ↦ γ τ y) p.1) p.2) +
        (r * γ p.1 p.2 + (γ p.1 p.2) ^ 3) * deriv (fun τ ↦ γ τ p.2) p.1
    exact (continuous_const.mul ((hdt_cont.mul hL_cont).add (hγ1.continuous.mul hLψ_cont))).add
      (((continuous_const.mul hγ1.continuous).add (hγ1.continuous.pow 3)).mul hdt_cont)
  have hdiff (t : ℝ) (x : Fin d → ℝ) : HasDerivAt (fun τ ↦ g τ x) (g' t x) t := by
    have hdt_L : HasDerivAt (fun τ ↦ L_op (γ τ) x)
        (L_op (fun y ↦ deriv (fun τ ↦ γ τ y) t) x) t :=
      ((hdt_γ t x).add ((hdt_lap t x).const_mul 2)).add (hdt_bih t x)
    have hquad := ((hdt_γ t x).const_mul (1 / 2)).mul hdt_L
    have hsq : HasDerivAt (fun τ ↦ (γ τ x) ^ 2)
        (2 * γ t x * deriv (fun τ ↦ γ τ x) t) t := by
      refine ((hasDerivAt_pow 2 (γ t x)).comp t (hdt_γ t x)).congr_deriv ?_
      simp only [Nat.cast_ofNat]; ring
    have hquart := (hsq.const_mul (1 / 4)).mul (hsq.const_add (2 * r))
    convert hquad.add hquart using 1
    dsimp [g']; ring
  exact (hasDerivAt_boxIntegral_of_continuous_deriv hL hg_cont hg'_cont hdiff t₀).congr_deriv
    (pfcFreeEnergy_pairing_eq hL r hγ_x0 hψ_cd0 hγ_per0 hψ_per0)

/-- Gateaux first-variation identity for the Phase-Field Crystal free energy on `(0, L)^d`:
`d/dε|_{ε=0} pfcFreeEnergy L r (η + ε • ψ) = ∫_{(0, L)^d} pfcChemPot r η x * ψ x dx`. -/
theorem hasDerivAt_pfcFreeEnergy_variation {L : ℝ} (hL : 0 < L) (r : ℝ)
    {η ψ : (Fin d → ℝ) → ℝ} (hη : ContDiff ℝ 4 η) (hψ : ContDiff ℝ 4 ψ)
    (hη_per : ∀ x (n : Fin d → ℤ), η (fun i ↦ x i + (n i : ℝ) * L) = η x)
    (hψ_per : ∀ x (n : Fin d → ℤ), ψ (fun i ↦ x i + (n i : ℝ) * L) = ψ x) :
    HasDerivAt (fun ε : ℝ ↦ pfcFreeEnergy L r (η + ε • ψ))
      (∫ x in PeriodicBox.boxDomain (fun _ ↦ 0) (fun _ ↦ L), pfcChemPot r η x * ψ x) 0 := by
  let γ : ℝ → (Fin d → ℝ) → ℝ := fun ε ↦ η + ε • ψ
  have hdt (t : ℝ) : (fun y ↦ deriv (fun τ ↦ γ τ y) t) = ψ := funext fun y ↦
    (by simpa using ((hasDerivAt_id t).mul_const (ψ y)).const_add (η y) :
      HasDerivAt (fun τ ↦ η y + τ * ψ y) (ψ y) t).deriv
  have hlap_lin (ε : ℝ) (x : Fin d → ℝ) :
      boxLaplacian (γ ε) x = boxLaplacian η x + ε * boxLaplacian ψ x :=
    boxLaplacian_add_smul (hη.of_le (by norm_num)) (hψ.of_le (by norm_num)) ε x
  have hbih_lin (ε : ℝ) (x : Fin d → ℝ) :
      boxBiharmonic (γ ε) x = boxBiharmonic η x + ε * boxBiharmonic ψ x := by
    have hfn : boxLaplacian (γ ε) = boxLaplacian η + ε • boxLaplacian ψ :=
      funext fun y ↦ hlap_lin ε y
    rw [boxBiharmonic_apply, hfn]
    exact boxLaplacian_add_smul
      (contDiff_boxLaplacian_of_succ (k := 2) (show ContDiff ℝ (2 + 2 : ℕ) η from hη))
      (contDiff_boxLaplacian_of_succ (k := 2) (show ContDiff ℝ (2 + 2 : ℕ) ψ from hψ)) ε x
  have hLη_c : Continuous (boxLaplacian η) :=
    (contDiff_boxLaplacian_of_succ (k := 0) (hη.of_le (by norm_num))).continuous
  have hLψ_c : Continuous (boxLaplacian ψ) :=
    (contDiff_boxLaplacian_of_succ (k := 0) (hψ.of_le (by norm_num))).continuous
  have hBη_c : Continuous (boxBiharmonic η) :=
    (contDiff_boxLaplacian_of_succ (k := 0)
      (contDiff_boxLaplacian_of_succ (k := 2) (show ContDiff ℝ (2 + 2 : ℕ) η from hη))).continuous
  have hBψ_c : Continuous (boxBiharmonic ψ) :=
    (contDiff_boxLaplacian_of_succ (k := 0)
      (contDiff_boxLaplacian_of_succ (k := 2) (show ContDiff ℝ (2 + 2 : ℕ) ψ from hψ))).continuous
  have hlap_cont : Continuous (Function.uncurry fun ε x ↦ boxLaplacian (γ ε) x) := by
    have heq : (Function.uncurry fun ε x ↦ boxLaplacian (γ ε) x) =
        fun p : ℝ × (Fin d → ℝ) ↦ boxLaplacian η p.2 + p.1 * boxLaplacian ψ p.2 :=
      funext fun ⟨ε, x⟩ ↦ hlap_lin ε x
    rw [heq]
    exact (hLη_c.comp continuous_snd).add (continuous_fst.mul (hLψ_c.comp continuous_snd))
  have hbih_cont : Continuous (Function.uncurry fun ε x ↦ boxBiharmonic (γ ε) x) := by
    have heq : (Function.uncurry fun ε x ↦ boxBiharmonic (γ ε) x) =
        fun p : ℝ × (Fin d → ℝ) ↦ boxBiharmonic η p.2 + p.1 * boxBiharmonic ψ p.2 :=
      funext fun ⟨ε, x⟩ ↦ hbih_lin ε x
    rw [heq]
    exact (hBη_c.comp continuous_snd).add (continuous_fst.mul (hBψ_c.comp continuous_snd))
  have hdt_lap (t : ℝ) (x : Fin d → ℝ) :
      HasDerivAt (fun τ ↦ boxLaplacian (γ τ) x)
        (boxLaplacian (fun y ↦ deriv (fun τ ↦ γ τ y) t) x) t := by
    rw [hdt t, funext (fun τ ↦ hlap_lin τ x)]
    simpa using ((hasDerivAt_id t).mul_const (boxLaplacian ψ x)).const_add (boxLaplacian η x)
  have hdt_bih (t : ℝ) (x : Fin d → ℝ) :
      HasDerivAt (fun τ ↦ boxBiharmonic (γ τ) x)
        (boxBiharmonic (fun y ↦ deriv (fun τ ↦ γ τ y) t) x) t := by
    rw [hdt t, funext (fun τ ↦ hbih_lin τ x)]
    simpa using ((hasDerivAt_id t).mul_const (boxBiharmonic ψ x)).const_add (boxBiharmonic η x)
  have hcurve := hasDerivAt_pfcFreeEnergy_curve hL r
    (contDiff_linearCurve (hη.of_le (by norm_num)) (hψ.of_le (by norm_num))) 0
    (by simpa [γ] using hη)
    (fun x n ↦ by
      dsimp [γ]
      rw [hη_per x n, hψ_per x n])
    hlap_cont hbih_cont hdt_lap hdt_bih
    (by
      have heq : (Function.uncurry fun t x ↦
          boxLaplacian (fun y ↦ deriv (fun τ ↦ γ τ y) t) x) =
          fun p : ℝ × (Fin d → ℝ) ↦ boxLaplacian ψ p.2 :=
        funext fun ⟨t, x⟩ ↦ congrFun (congrArg boxLaplacian (hdt t)) x
      rw [heq]; exact hLψ_c.comp continuous_snd)
    (by
      have heq : (Function.uncurry fun t x ↦
          boxBiharmonic (fun y ↦ deriv (fun τ ↦ γ τ y) t) x) =
          fun p : ℝ × (Fin d → ℝ) ↦ boxBiharmonic ψ p.2 :=
        funext fun ⟨t, x⟩ ↦ congrFun (congrArg boxBiharmonic (hdt t)) x
      rw [heq]; exact hBψ_c.comp continuous_snd)
    (by rw [hdt 0]; exact hψ)
    (fun x n ↦ by rw [congrFun (hdt 0), congrFun (hdt 0), hψ_per x n])
  have h0 : η + (0 : ℝ) • ψ = η := by simp
  rw [h0] at hcurve
  exact hcurve.congr_deriv <|
    setIntegral_congr_fun (PeriodicBox.measurableSet_boxDomain _ _) fun x _ ↦ by
      rw [congrFun (hdt 0) x]

/-- For constant mobility `M₀`, the conserved gradient flow `∇ · (M₀ ∇ (pfcChemPot r η))`
equals the sixth-order Phase-Field Crystal right-hand side
`M₀ Δ [Δ² η + 2 Δ η + (1 + r) η + η³]`. -/
theorem pfcDynamics_eq_conserved (M₀ r : ℝ) {η : (Fin d → ℝ) → ℝ} (hη : ContDiff ℝ 6 η)
    (x : Fin d → ℝ) :
    boxDiv (fun y ↦ M₀ • boxGrad (pfcChemPot r η) y) x =
      M₀ * boxLaplacian (pfcChemPot r η) x := by
  have hη2 : ContDiff ℝ 2 η := hη.of_le (by norm_num)
  have hμ : ContDiff ℝ 2 (pfcChemPot r η) := by
    simp only [pfcChemPot_def]
    have hbih : ContDiff ℝ 2 (boxLaplacian (boxLaplacian η)) :=
      contDiff_boxLaplacian_of_succ (k := 2)
        (contDiff_boxLaplacian_of_succ (k := 4) (show ContDiff ℝ (4 + 2 : ℕ) η from hη))
    have hlap : ContDiff ℝ 2 (boxLaplacian η) :=
      contDiff_boxLaplacian_of_succ (k := 2)
        (show ContDiff ℝ (2 + 2 : ℕ) η from hη.of_le (by norm_num))
    exact ((hbih.add ((contDiff_const (c := (2 : ℝ))).mul hlap)).add
      ((contDiff_const (c := 1 + r)).mul hη2)).add (hη2.pow 3)
  exact boxDiv_const_smul_boxGrad M₀ hμ x

end PhaseFieldCrystal

/-! ### 2. Mass Conservation, Free-Energy Dissipation, and Sign Erratum Witness -/

section MassAndDissipation

variable {d : ℕ}

/-- Conservation of total mass rate: along any smooth `L`-periodic solution of the conserved
order parameter equation, `d/dt ∫_{(0, L)^d} η(x, t) dx = 0`. -/
theorem conserved_mass_deriv_zero {L : ℝ} (hL : 0 < L) {M : ℝ → ℝ} (hM : ContDiff ℝ 1 M)
    {δF : ((Fin d → ℝ) → ℝ) → (Fin d → ℝ) → ℝ} {η : ℝ → (Fin d → ℝ) → ℝ}
    (hη_t : ContDiff ℝ 1 (Function.uncurry η))
    (hη_x : ∀ t, ContDiff ℝ 1 (η t))
    (hδF_x : ∀ t, ContDiff ℝ 2 (δF (η t)))
    (hη_per : ∀ t x (n : Fin d → ℤ), η t (fun i ↦ x i + (n i : ℝ) * L) = η t x)
    (hδF_per : ∀ t x (n : Fin d → ℤ), δF (η t) (fun i ↦ x i + (n i : ℝ) * L) = δF (η t) x)
    (hsol : IsConservedOrderParameterSol L M δF η) (t₀ : ℝ) :
    HasDerivAt (fun t ↦ ∫ x in PeriodicBox.boxDomain (fun _ ↦ 0) (fun _ ↦ L), η t x) 0 t₀ := by
  have hmain := hasDerivAt_boxIntegral_of_contDiff_one hL hη_t t₀
  refine hmain.congr_deriv ?_
  have hcongr : (∫ x in PeriodicBox.boxDomain (fun _ ↦ 0) (fun _ ↦ L),
      deriv (fun τ ↦ η τ x) t₀) =
      ∫ x in PeriodicBox.boxDomain (fun _ ↦ 0) (fun _ ↦ L),
        boxDiv (fun y ↦ M (η t₀ y) • boxGrad (δF (η t₀)) y) x :=
    setIntegral_congr_fun (PeriodicBox.measurableSet_boxDomain _ _) fun x hx ↦
      (hsol t₀ x hx).deriv
  rw [hcongr]
  refine integral_boxDiv_eq_zero hL (fun j ↦ ?_) (fun x n ↦ ?_)
  · exact (hM.comp (hη_x t₀)).mul (contDiff_partialDeriv (k := 1) (hδF_x t₀) j |>.of_le le_rfl)
  · ext j
    simp only [Pi.smul_apply, boxGrad_apply, smul_eq_mul, hη_per t₀ x n,
      periodic_partialDeriv L ((hδF_x t₀).of_le (by norm_num)) (hδF_per t₀) j x n]

/-- Global mass conservation: for any `t₁ t₂ : ℝ`,
`∫_{(0, L)^d} η(x, t₁) dx = ∫_{(0, L)^d} η(x, t₂) dx`. -/
theorem conserved_mass_const {L : ℝ} (hL : 0 < L) {M : ℝ → ℝ} (hM : ContDiff ℝ 1 M)
    {δF : ((Fin d → ℝ) → ℝ) → (Fin d → ℝ) → ℝ} {η : ℝ → (Fin d → ℝ) → ℝ}
    (hη_t : ContDiff ℝ 1 (Function.uncurry η))
    (hη_x : ∀ t, ContDiff ℝ 1 (η t))
    (hδF_x : ∀ t, ContDiff ℝ 2 (δF (η t)))
    (hη_per : ∀ t x (n : Fin d → ℤ), η t (fun i ↦ x i + (n i : ℝ) * L) = η t x)
    (hδF_per : ∀ t x (n : Fin d → ℤ), δF (η t) (fun i ↦ x i + (n i : ℝ) * L) = δF (η t) x)
    (hsol : IsConservedOrderParameterSol L M δF η) (t₁ t₂ : ℝ) :
    (∫ x in PeriodicBox.boxDomain (fun _ ↦ 0) (fun _ ↦ L), η t₁ x) =
      ∫ x in PeriodicBox.boxDomain (fun _ ↦ 0) (fun _ ↦ L), η t₂ x := by
  have hderiv : ∀ t : ℝ,
      HasDerivAt (fun τ ↦ ∫ x in PeriodicBox.boxDomain (fun _ ↦ 0) (fun _ ↦ L), η τ x) 0 t :=
    conserved_mass_deriv_zero hL hM hη_t hη_x hδF_x hη_per hδF_per hsol
  exact is_const_of_deriv_eq_zero
    (fun t ↦ (hderiv t).differentiableAt) (fun t ↦ (hderiv t).deriv) t₁ t₂

/-- Free-energy dissipation identity for conserved gradient flows:
`d/dt F[η(·, t)] = - ∫_{(0, L)^d} M(η(x, t)) * ∑ j, (∂_j (δF/δη)(x, t))² dx`. -/
theorem freeEnergy_dissipation_identity {L : ℝ} (hL : 0 < L) {M : ℝ → ℝ} (hM : ContDiff ℝ 1 M)
    {F : ((Fin d → ℝ) → ℝ) → ℝ} {δF : ((Fin d → ℝ) → ℝ) → (Fin d → ℝ) → ℝ}
    {η : ℝ → (Fin d → ℝ) → ℝ}
    (hη_x : ∀ t, ContDiff ℝ 1 (η t))
    (hδF_x : ∀ t, ContDiff ℝ 2 (δF (η t)))
    (hη_per : ∀ t x (n : Fin d → ℤ), η t (fun i ↦ x i + (n i : ℝ) * L) = η t x)
    (hδF_per : ∀ t x (n : Fin d → ℤ), δF (η t) (fun i ↦ x i + (n i : ℝ) * L) = δF (η t) x)
    (hsol : IsConservedOrderParameterSol L M δF η) (t₀ : ℝ)
    (hchain : HasDerivAt (fun t ↦ F (η t))
      (∫ x in PeriodicBox.boxDomain (fun _ ↦ 0) (fun _ ↦ L),
        δF (η t₀) x * deriv (fun τ ↦ η τ x) t₀) t₀) :
    HasDerivAt (fun t ↦ F (η t))
      (- ∫ x in PeriodicBox.boxDomain (fun _ ↦ 0) (fun _ ↦ L),
        M (η t₀ x) * ∑ j : Fin d, (partialDeriv j (δF (η t₀)) x) ^ 2) t₀ := by
  refine hchain.congr_deriv ?_
  have hcongr : (∫ x in PeriodicBox.boxDomain (fun _ ↦ 0) (fun _ ↦ L),
      δF (η t₀) x * deriv (fun τ ↦ η τ x) t₀) =
      ∫ x in PeriodicBox.boxDomain (fun _ ↦ 0) (fun _ ↦ L),
        δF (η t₀) x * boxDiv (fun y ↦ M (η t₀ y) • boxGrad (δF (η t₀)) y) x :=
    setIntegral_congr_fun (PeriodicBox.measurableSet_boxDomain _ _) fun x hx ↦ by
      rw [(hsol t₀ x hx).deriv]
  have hF_cd (j : Fin d) :
      ContDiff ℝ 1 (fun x ↦ (M (η t₀ x) • boxGrad (δF (η t₀)) x) j) := by
    change ContDiff ℝ 1 fun x ↦ M (η t₀ x) * partialDeriv j (δF (η t₀)) x
    exact (hM.comp (hη_x t₀)).mul
      ((contDiff_partialDeriv (k := 1) (hδF_x t₀) j).of_le le_rfl)
  have hF_per : ∀ x (n : Fin d → ℤ),
      M (η t₀ (fun i ↦ x i + (n i : ℝ) * L)) •
        boxGrad (δF (η t₀)) (fun i ↦ x i + (n i : ℝ) * L) =
      M (η t₀ x) • boxGrad (δF (η t₀)) x := by
    intro x n; ext j
    simp only [Pi.smul_apply, boxGrad_apply, smul_eq_mul, hη_per t₀ x n,
      periodic_partialDeriv L ((hδF_x t₀).of_le (by norm_num)) (hδF_per t₀) j x n]
  rw [hcongr, integral_mul_boxDiv_eq_neg hL ((hδF_x t₀).of_le (by norm_num)) hF_cd
    (hδF_per t₀) hF_per]
  congr 1
  refine setIntegral_congr_fun (PeriodicBox.measurableSet_boxDomain _ _) fun x _ ↦ ?_
  simp only [Pi.smul_apply, boxGrad_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ by ring

/-- Non-positivity of the free-energy time derivative when `M(η) ≥ 0`:
`d/dt F[η(·, t)] ≤ 0`. -/
theorem freeEnergy_dissipation_nonpos {L : ℝ} (hL : 0 < L) {M : ℝ → ℝ} (hM : ContDiff ℝ 1 M)
    (hM_nonneg : ∀ u, 0 ≤ M u)
    {F : ((Fin d → ℝ) → ℝ) → ℝ} {δF : ((Fin d → ℝ) → ℝ) → (Fin d → ℝ) → ℝ}
    {η : ℝ → (Fin d → ℝ) → ℝ}
    (hη_x : ∀ t, ContDiff ℝ 1 (η t))
    (hδF_x : ∀ t, ContDiff ℝ 2 (δF (η t)))
    (hη_per : ∀ t x (n : Fin d → ℤ), η t (fun i ↦ x i + (n i : ℝ) * L) = η t x)
    (hδF_per : ∀ t x (n : Fin d → ℤ), δF (η t) (fun i ↦ x i + (n i : ℝ) * L) = δF (η t) x)
    (hsol : IsConservedOrderParameterSol L M δF η) (t₀ : ℝ)
    (hchain : HasDerivAt (fun t ↦ F (η t))
      (∫ x in PeriodicBox.boxDomain (fun _ ↦ 0) (fun _ ↦ L),
        δF (η t₀) x * deriv (fun τ ↦ η τ x) t₀) t₀) :
    deriv (fun t ↦ F (η t)) t₀ ≤ 0 := by
  rw [(freeEnergy_dissipation_identity hL hM hη_x hδF_x hη_per hδF_per hsol t₀ hchain).deriv]
  have hnonneg : 0 ≤ ∫ x in PeriodicBox.boxDomain (fun _ ↦ 0) (fun _ ↦ L),
      M (η t₀ x) * ∑ j : Fin d, (partialDeriv j (δF (η t₀)) x) ^ 2 :=
    setIntegral_nonneg (PeriodicBox.measurableSet_boxDomain _ _) fun x _ ↦
      mul_nonneg (hM_nonneg _) (Finset.sum_nonneg fun j _ ↦ sq_nonneg _)
  linarith

/-- Cahn–Hilliard free-energy dissipation identity along conserved gradient flows. -/
theorem chFreeEnergy_dissipation_identity {L : ℝ} (hL : 0 < L) (κ W : ℝ)
    {M : ℝ → ℝ} (hM : ContDiff ℝ 1 M) {η : ℝ → (Fin d → ℝ) → ℝ}
    (hη_t : ContDiff ℝ 2 (Function.uncurry η))
    (hη_x : ∀ t, ContDiff ℝ 4 (η t))
    (hη_per : ∀ t x (n : Fin d → ℤ), η t (fun i ↦ x i + (n i : ℝ) * L) = η t x)
    (hsol : IsConservedOrderParameterSol L M (chChemPot κ W) η) (t₀ : ℝ) :
    HasDerivAt (fun t ↦ chFreeEnergy L κ W (η t))
      (- ∫ x in PeriodicBox.boxDomain (fun _ ↦ 0) (fun _ ↦ L),
        M (η t₀ x) * ∑ j : Fin d, (partialDeriv j (chChemPot κ W (η t₀)) x) ^ 2) t₀ := by
  have hδF_x (t : ℝ) : ContDiff ℝ 2 (chChemPot κ W (η t)) := by
    have hη2 : ContDiff ℝ 2 (η t) := (hη_x t).of_le (by norm_num)
    simp only [chChemPot_def, chDoubleWellDeriv_def]
    exact (contDiff_const.mul
      (contDiff_boxLaplacian_of_succ (k := 2) (show ContDiff ℝ (2 + 2 : ℕ) _ from hη_x t))).add
      (contDiff_const.mul ((hη2.sub (contDiff_const.mul (hη2.pow 2))).add
        (contDiff_const.mul (hη2.pow 3))))
  have hδF_per (t : ℝ) (x : Fin d → ℝ) (n : Fin d → ℤ) :
      chChemPot κ W (η t) (fun i ↦ x i + (n i : ℝ) * L) = chChemPot κ W (η t) x := by
    simp only [chChemPot_apply,
      periodic_boxLaplacian_of_contDiff L ((hη_x t).of_le (by norm_num)) (hη_per t) x n,
      hη_per t x n]
  have hψ_per0 (x : Fin d → ℝ) (n : Fin d → ℤ) :
      deriv (fun τ ↦ η τ (fun i ↦ x i + (n i : ℝ) * L)) t₀ = deriv (fun τ ↦ η τ x) t₀ := by
    have hfun : (fun τ ↦ η τ (fun i ↦ x i + (n i : ℝ) * L)) = fun τ ↦ η τ x :=
      funext fun τ ↦ hη_per τ x n
    rw [hfun]
  have hψ_cont (j : Fin d) :
      Continuous (Function.uncurry fun t x ↦
        partialDeriv j (fun y ↦ deriv (fun τ ↦ η τ y) t) x) := by
    have hcd1 := contDiff_uncurry_partialDeriv (k := 1) hη_t j
    have heq : (Function.uncurry fun t x ↦
        partialDeriv j (fun y ↦ deriv (fun τ ↦ η τ y) t) x) =
        (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : Fin d → ℝ))) ∘
          fderiv ℝ (Function.uncurry fun t x ↦ partialDeriv j (η t) x) := by
      ext ⟨t, x⟩
      have hfd := ((hcd1.differentiable one_ne_zero (t, x)).hasFDerivAt).comp_hasDerivAt t
        ((hasDerivAt_id t).prodMk (hasDerivAt_const t x))
      change HasDerivAt (fun τ ↦ partialDeriv j (η τ) x) _ t at hfd
      have h_eq := hfd.deriv
      rw [deriv_partialDeriv_eq hη_t j t x] at h_eq
      exact h_eq
    rw [heq]
    exact (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : Fin d → ℝ))).continuous.comp
      (hcd1.continuous_fderiv one_ne_zero)
  exact freeEnergy_dissipation_identity hL hM
    (fun t ↦ (hη_x t).of_le (by norm_num)) hδF_x hη_per hδF_per hsol t₀
    (hasDerivAt_chFreeEnergy_curve hL κ W (hη_t.of_le (by norm_num)) t₀
      ((hη_x t₀).of_le (by norm_num)) (hη_per t₀)
      (fun j ↦ (contDiff_uncurry_partialDeriv (k := 1) hη_t j).continuous)
      (fun t j x ↦ hasDerivAt_partialDeriv_of_contDiff_two hη_t j t x)
      hψ_cont
      (contDiff_timeDeriv_at (m := 1) (show ContDiff ℝ (1 + 1 : ℕ) _ from hη_t) t₀)
      hψ_per0)

/-- Non-positivity of the Cahn–Hilliard free-energy rate `d/dt chFreeEnergy ≤ 0` when `M ≥ 0`. -/
theorem chFreeEnergy_dissipation_nonpos {L : ℝ} (hL : 0 < L) (κ W : ℝ)
    {M : ℝ → ℝ} (hM : ContDiff ℝ 1 M) (hM_nonneg : ∀ u, 0 ≤ M u)
    {η : ℝ → (Fin d → ℝ) → ℝ}
    (hη_t : ContDiff ℝ 2 (Function.uncurry η))
    (hη_x : ∀ t, ContDiff ℝ 4 (η t))
    (hη_per : ∀ t x (n : Fin d → ℤ), η t (fun i ↦ x i + (n i : ℝ) * L) = η t x)
    (hsol : IsConservedOrderParameterSol L M (chChemPot κ W) η) (t₀ : ℝ) :
    deriv (fun t ↦ chFreeEnergy L κ W (η t)) t₀ ≤ 0 := by
  rw [(chFreeEnergy_dissipation_identity hL κ W hM hη_t hη_x hη_per hsol t₀).deriv]
  have hnonneg : 0 ≤ ∫ x in PeriodicBox.boxDomain (fun _ ↦ 0) (fun _ ↦ L),
      M (η t₀ x) * ∑ j : Fin d, (partialDeriv j (chChemPot κ W (η t₀)) x) ^ 2 :=
    setIntegral_nonneg (PeriodicBox.measurableSet_boxDomain _ _) fun x _ ↦
      mul_nonneg (hM_nonneg _) (Finset.sum_nonneg fun j _ ↦ sq_nonneg _)
  linarith

/-- Phase-Field Crystal free-energy dissipation identity along conserved gradient flows. -/
theorem pfcFreeEnergy_dissipation_identity {L : ℝ} (hL : 0 < L) (r : ℝ)
    {M : ℝ → ℝ} (hM : ContDiff ℝ 1 M) {η : ℝ → (Fin d → ℝ) → ℝ}
    (hη_t : ContDiff ℝ 5 (Function.uncurry η))
    (hη_x : ∀ t, ContDiff ℝ 6 (η t))
    (hη_per : ∀ t x (n : Fin d → ℤ), η t (fun i ↦ x i + (n i : ℝ) * L) = η t x)
    (hsol : IsConservedOrderParameterSol L M (pfcChemPot r) η) (t₀ : ℝ) :
    HasDerivAt (fun t ↦ pfcFreeEnergy L r (η t))
      (- ∫ x in PeriodicBox.boxDomain (fun _ ↦ 0) (fun _ ↦ L),
        M (η t₀ x) * ∑ j : Fin d, (partialDeriv j (pfcChemPot r (η t₀)) x) ^ 2) t₀ := by
  have hδF_x (t : ℝ) : ContDiff ℝ 2 (pfcChemPot r (η t)) := by
    have hη2 : ContDiff ℝ 2 (η t) := (hη_x t).of_le (by norm_num)
    have hbih : ContDiff ℝ 2 (boxLaplacian (boxLaplacian (η t))) :=
      contDiff_boxLaplacian_of_succ (k := 2)
        (contDiff_boxLaplacian_of_succ (k := 4)
          (show ContDiff ℝ (4 + 2 : ℕ) _ from hη_x t))
    have hlap : ContDiff ℝ 2 (boxLaplacian (η t)) :=
      contDiff_boxLaplacian_of_succ (k := 2)
        (show ContDiff ℝ (2 + 2 : ℕ) _ from (hη_x t).of_le (by norm_num))
    change ContDiff ℝ 2 fun x ↦
      boxLaplacian (boxLaplacian (η t)) x + 2 * boxLaplacian (η t) x + (1 + r) * η t x + η t x ^ 3
    exact ((hbih.add ((contDiff_const (c := (2 : ℝ))).mul hlap)).add
      ((contDiff_const (c := 1 + r)).mul hη2)).add (hη2.pow 3)
  have hδF_per (t : ℝ) (x : Fin d → ℝ) (n : Fin d → ℤ) :
      pfcChemPot r (η t) (fun i ↦ x i + (n i : ℝ) * L) = pfcChemPot r (η t) x := by
    have hη4 : ContDiff ℝ 4 (η t) := (hη_x t).of_le (by norm_num)
    have hη2 : ContDiff ℝ 2 (η t) := (hη_x t).of_le (by norm_num)
    have hlp := periodic_boxLaplacian_of_contDiff L hη2 (hη_per t)
    have hbp := periodic_boxLaplacian_of_contDiff L
      (contDiff_boxLaplacian_of_succ (k := 2) (show ContDiff ℝ (2 + 2 : ℕ) _ from hη4)) hlp x n
    simp only [pfcChemPot_apply, hbp, hlp x n, hη_per t x n]
  have hlap3 : ContDiff ℝ 3 (Function.uncurry fun t x ↦ boxLaplacian (η t) x) :=
    contDiff_uncurry_boxLaplacian (k := 3) (show ContDiff ℝ (3 + 2 : ℕ) _ from hη_t)
  have hbih1 : ContDiff ℝ 1 (Function.uncurry fun t x ↦ boxBiharmonic (η t) x) :=
    contDiff_uncurry_boxLaplacian (k := 1) (show ContDiff ℝ (1 + 2 : ℕ) _ from hlap3)
  have hdt_lap (t : ℝ) (x : Fin d → ℝ) :
      HasDerivAt (fun τ ↦ boxLaplacian (η τ) x)
        (boxLaplacian (fun y ↦ deriv (fun τ ↦ η τ y) t) x) t := by
    have hd := (((hlap3.of_le (by norm_num)).comp
      (contDiff_id.prodMk (contDiff_const (c := x)))).differentiable one_ne_zero t).hasDerivAt
    change HasDerivAt (fun τ ↦ boxLaplacian (η τ) x)
      (deriv (fun τ ↦ boxLaplacian (η τ) x) t) t at hd
    rwa [deriv_boxLaplacian_eq (hη_t.of_le (by norm_num)) t x] at hd
  have hdt_bih (t : ℝ) (x : Fin d → ℝ) :
      HasDerivAt (fun τ ↦ boxBiharmonic (η τ) x)
        (boxBiharmonic (fun y ↦ deriv (fun τ ↦ η τ y) t) x) t := by
    have hd := ((hbih1.comp
      (contDiff_id.prodMk (contDiff_const (c := x)))).differentiable one_ne_zero t).hasDerivAt
    change HasDerivAt (fun τ ↦ boxBiharmonic (η τ) x)
      (deriv (fun τ ↦ boxBiharmonic (η τ) x) t) t at hd
    have heq_b : deriv (fun τ ↦ boxBiharmonic (η τ) x) t =
        boxBiharmonic (fun y ↦ deriv (fun τ ↦ η τ y) t) x := by
      have hbfn : (fun τ ↦ boxBiharmonic (η τ) x) =
          fun τ ↦ boxLaplacian (fun y ↦ boxLaplacian (η τ) y) x := rfl
      rw [hbfn, deriv_boxLaplacian_eq hlap3 t x, boxBiharmonic_apply]
      congr 1
      exact funext fun y ↦ deriv_boxLaplacian_eq (hη_t.of_le (by norm_num)) t y
    rwa [heq_b] at hd
  have hψ_lap_cont : Continuous (Function.uncurry fun t x ↦
      boxLaplacian (fun y ↦ deriv (fun τ ↦ η τ y) t) x) := by
    have hlap1 : ContDiff ℝ 1 (Function.uncurry fun t x ↦ boxLaplacian (η t) x) :=
      hlap3.of_le (by norm_num)
    have heq : (Function.uncurry fun t x ↦
        boxLaplacian (fun y ↦ deriv (fun τ ↦ η τ y) t) x) =
        (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : Fin d → ℝ))) ∘
          fderiv ℝ (Function.uncurry fun t x ↦ boxLaplacian (η t) x) := by
      ext ⟨t, x⟩
      have hfd := ((hlap1.differentiable one_ne_zero (t, x)).hasFDerivAt).comp_hasDerivAt t
        ((hasDerivAt_id t).prodMk (hasDerivAt_const t x))
      change HasDerivAt (fun τ ↦ boxLaplacian (η τ) x) _ t at hfd
      have h_eq := hfd.deriv
      rw [deriv_boxLaplacian_eq (hη_t.of_le (by norm_num)) t x] at h_eq
      exact h_eq
    rw [heq]
    exact (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : Fin d → ℝ))).continuous.comp
      (hlap1.continuous_fderiv one_ne_zero)
  have hψ_bih_cont : Continuous (Function.uncurry fun t x ↦
      boxBiharmonic (fun y ↦ deriv (fun τ ↦ η τ y) t) x) := by
    have heq : (Function.uncurry fun t x ↦
        boxBiharmonic (fun y ↦ deriv (fun τ ↦ η τ y) t) x) =
        (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : Fin d → ℝ))) ∘
          fderiv ℝ (Function.uncurry fun t x ↦ boxBiharmonic (η t) x) := by
      ext ⟨t, x⟩
      have hfd := ((hbih1.differentiable one_ne_zero (t, x)).hasFDerivAt).comp_hasDerivAt t
        ((hasDerivAt_id t).prodMk (hasDerivAt_const t x))
      change HasDerivAt (fun τ ↦ boxBiharmonic (η τ) x) _ t at hfd
      have heq_b : deriv (fun τ ↦ boxBiharmonic (η τ) x) t =
          boxBiharmonic (fun y ↦ deriv (fun τ ↦ η τ y) t) x := by
        have hbfn : (fun τ ↦ boxBiharmonic (η τ) x) =
            fun τ ↦ boxLaplacian (fun y ↦ boxLaplacian (η τ) y) x := rfl
        rw [hbfn, deriv_boxLaplacian_eq hlap3 t x, boxBiharmonic_apply]
        congr 1; exact funext fun y ↦ deriv_boxLaplacian_eq (hη_t.of_le (by norm_num)) t y
      have h_eq := hfd.deriv
      rw [heq_b] at h_eq
      exact h_eq
    rw [heq]
    exact (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : Fin d → ℝ))).continuous.comp
      (hbih1.continuous_fderiv one_ne_zero)
  have hψ_per0 (x : Fin d → ℝ) (n : Fin d → ℤ) :
      deriv (fun τ ↦ η τ (fun i ↦ x i + (n i : ℝ) * L)) t₀ = deriv (fun τ ↦ η τ x) t₀ := by
    have hfun : (fun τ ↦ η τ (fun i ↦ x i + (n i : ℝ) * L)) = fun τ ↦ η τ x :=
      funext fun τ ↦ hη_per τ x n
    rw [hfun]
  exact freeEnergy_dissipation_identity hL hM
    (fun t ↦ (hη_x t).of_le (by norm_num)) hδF_x hη_per hδF_per hsol t₀
    (hasDerivAt_pfcFreeEnergy_curve hL r (hη_t.of_le (by norm_num)) t₀
      ((hη_x t₀).of_le (by norm_num)) (hη_per t₀)
      hlap3.continuous hbih1.continuous hdt_lap hdt_bih hψ_lap_cont hψ_bih_cont
      (contDiff_timeDeriv_at (m := 4) (show ContDiff ℝ (4 + 1 : ℕ) _ from hη_t) t₀)
      hψ_per0)

/-- Non-positivity of the Phase-Field Crystal free-energy rate `d/dt pfcFreeEnergy ≤ 0` when
`M ≥ 0`. -/
theorem pfcFreeEnergy_dissipation_nonpos {L : ℝ} (hL : 0 < L) (r : ℝ)
    {M : ℝ → ℝ} (hM : ContDiff ℝ 1 M) (hM_nonneg : ∀ u, 0 ≤ M u)
    {η : ℝ → (Fin d → ℝ) → ℝ}
    (hη_t : ContDiff ℝ 5 (Function.uncurry η))
    (hη_x : ∀ t, ContDiff ℝ 6 (η t))
    (hη_per : ∀ t x (n : Fin d → ℤ), η t (fun i ↦ x i + (n i : ℝ) * L) = η t x)
    (hsol : IsConservedOrderParameterSol L M (pfcChemPot r) η) (t₀ : ℝ) :
    deriv (fun t ↦ pfcFreeEnergy L r (η t)) t₀ ≤ 0 := by
  rw [(pfcFreeEnergy_dissipation_identity hL r hM hη_t hη_x hη_per hsol t₀).deriv]
  have hnonneg : 0 ≤ ∫ x in PeriodicBox.boxDomain (fun _ ↦ 0) (fun _ ↦ L),
      M (η t₀ x) * ∑ j : Fin d, (partialDeriv j (pfcChemPot r (η t₀)) x) ^ 2 :=
    setIntegral_nonneg (PeriodicBox.measurableSet_boxDomain _ _) fun x _ ↦
      mul_nonneg (hM_nonneg _) (Finset.sum_nonneg fun j _ ↦ sq_nonneg _)
  linarith

/-- Concrete 1D periodic counterexample on `(0, 2π)` with `M = 1`, `κ = 1`, `W = 1`, and
`η(t, x) = exp(-2 t) sin(x)`: both the linearized dissipation integral `-∫_0^{2π} cos²(x) dx = -π`
and the full Cahn–Hilliard dissipation integral `-∫_0^{2π} |∇ (chChemPot 1 1 (η 0))|² dx` are
strictly negative, refuting the `≥ 0` sign in the printed free-energy evolution inequality. -/
theorem erratum1_free_energy_evolution_counterexample :
    let L : ℝ := 2 * Real.pi
    let M : ℝ → ℝ := fun _ ↦ 1
    let η : ℝ → (Fin 1 → ℝ) → ℝ := fun t x ↦ Real.exp (-2 * t) * Real.sin (x 0)
    (- ∫ x in PeriodicBox.boxDomain (fun _ : Fin 1 ↦ 0) (fun _ ↦ L),
      M (η 0 x) * ∑ j : Fin 1, (partialDeriv j (fun y : Fin 1 → ℝ ↦ Real.sin (y 0)) x) ^ 2) =
      -Real.pi ∧ -Real.pi < 0 ∧
    (- ∫ x in PeriodicBox.boxDomain (fun _ : Fin 1 ↦ 0) (fun _ ↦ L),
      M (η 0 x) * ∑ j : Fin 1, (partialDeriv j (chChemPot 1 1 (η 0)) x) ^ 2) < 0 := by
  intro L M η
  have hL_pos : 0 < L := mul_pos two_pos Real.pi_pos
  have hpd_sin (x : Fin 1 → ℝ) :
      partialDeriv 0 (fun y : Fin 1 → ℝ ↦ Real.sin (y 0)) x = Real.cos (x 0) := by
    have hp := (ContinuousLinearMap.proj (R := ℝ) (ι := Fin 1) (φ := fun _ ↦ ℝ) 0).hasFDerivAt
      (x := x)
    have hsin := (Real.hasDerivAt_sin (x 0)).hasFDerivAt.comp x hp
    change HasFDerivAt (fun y : Fin 1 → ℝ ↦ Real.sin (y 0)) _ x at hsin
    simpa [partialDeriv_apply] using DFunLike.congr_fun hsin.fderiv (Pi.single (0 : Fin 1) 1)
  have h1d_eq :
      (∫ x in PeriodicBox.boxDomain (fun _ : Fin 1 ↦ 0) (fun _ ↦ L),
        M (η 0 x) * ∑ j : Fin 1, (partialDeriv j (fun y : Fin 1 → ℝ ↦ Real.sin (y 0)) x) ^ 2) =
        ∫ t in (0 : ℝ)..L, (Real.cos t) ^ 2 := by
    let e : (Fin 1 → ℝ) ≃ᵐ ℝ := MeasurableEquiv.funUnique (Fin 1) ℝ
    have hem : MeasurePreserving e volume volume :=
      MeasureTheory.volume_preserving_funUnique (Fin 1) ℝ
    have he_pre : e ⁻¹' Set.Ioo 0 L =
        PeriodicBox.boxDomain (fun _ : Fin 1 ↦ 0) (fun _ ↦ L) := by
      ext x; simp [e, PeriodicBox.mem_boxDomain]
    have h1d_lhs :
        (∫ x in PeriodicBox.boxDomain (fun _ : Fin 1 ↦ 0) (fun _ ↦ L),
          M (η 0 x) * ∑ j : Fin 1, (partialDeriv j (fun y : Fin 1 → ℝ ↦ Real.sin (y 0)) x) ^ 2) =
          ∫ x in e ⁻¹' Set.Ioo 0 L, (Real.cos (e x)) ^ 2 := by
      rw [he_pre]
      refine setIntegral_congr_fun (PeriodicBox.measurableSet_boxDomain _ _) fun x _ ↦ ?_
      simp only [M, e, MeasurableEquiv.funUnique_apply, Finset.univ_unique, Finset.sum_singleton,
        Fin.default_eq_zero, hpd_sin, one_mul]
    rw [h1d_lhs, hem.setIntegral_preimage_emb e.measurableEmbedding
      (fun t : ℝ ↦ (Real.cos t) ^ 2) (Set.Ioo 0 L),
      Measure.restrict_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le hL_pos.le]
  have hcos_int : ∫ t in (0 : ℝ)..L, (Real.cos t) ^ 2 = Real.pi := by
    let F : ℝ → ℝ := fun t ↦ t / 2 + Real.sin (2 * t) / 4
    have hF : ∀ t ∈ Set.uIcc 0 L, HasDerivAt F ((Real.cos t) ^ 2) t := fun t _ ↦ by
      have h1 : HasDerivAt (fun s : ℝ ↦ s / 2) (1 / 2) t := (hasDerivAt_id t).div_const 2
      have h2 : HasDerivAt (fun s : ℝ ↦ Real.sin (2 * s) / 4)
          ((Real.cos (2 * t) * 2) / 4) t := by
        have hlin : HasDerivAt (fun s : ℝ ↦ 2 * s) 2 t := by
          simpa using (hasDerivAt_id t).const_mul (2 : ℝ)
        exact ((Real.hasDerivAt_sin (2 * t)).comp t hlin).div_const 4
      refine (h1.add h2).congr_deriv ?_
      rw [Real.cos_two_mul]
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF
      ((Real.continuous_cos.pow 2).intervalIntegrable 0 L)]
    have hsin4 : Real.sin (2 * L) = 0 := by
      dsimp [L]
      rw [Real.sin_two_mul, Real.sin_two_pi]
      ring
    norm_num [F, hsin4]
    dsimp [L]
    ring
  have hlin_val :
      (- ∫ x in PeriodicBox.boxDomain (fun _ : Fin 1 ↦ 0) (fun _ ↦ L),
        M (η 0 x) * ∑ j : Fin 1, (partialDeriv j (fun y : Fin 1 → ℝ ↦ Real.sin (y 0)) x) ^ 2) =
        -Real.pi := by
    rw [h1d_eq, hcos_int]
  have hch_pos : 0 < ∫ x in PeriodicBox.boxDomain (fun _ : Fin 1 ↦ 0) (fun _ ↦ L),
      M (η 0 x) * ∑ j : Fin 1, (partialDeriv j (chChemPot 1 1 (η 0)) x) ^ 2 := by
    let g : (Fin 1 → ℝ) → ℝ := fun x ↦
      M (η 0 x) * ∑ j : Fin 1, (partialDeriv j (chChemPot 1 1 (η 0)) x) ^ 2
    have hη0_eq : η 0 = fun y : Fin 1 → ℝ ↦ Real.sin (y 0) := by
      ext y; simp [η]
    have hη0_cd : ContDiff ℝ 4 (η 0) := by
      rw [hη0_eq]
      exact Real.contDiff_sin.comp
        (ContinuousLinearMap.proj (R := ℝ) (ι := Fin 1) (φ := fun _ ↦ ℝ) 0).contDiff
    have hμ_cd : ContDiff ℝ 2 (chChemPot 1 1 (η 0)) := by
      have hη2 : ContDiff ℝ 2 (η 0) := hη0_cd.of_le (by norm_num)
      simp only [chChemPot_def, chDoubleWellDeriv_def]
      exact (contDiff_const.mul
        (contDiff_boxLaplacian_of_succ (k := 2) (show ContDiff ℝ (2 + 2 : ℕ) _ from hη0_cd))).add
        (contDiff_const.mul ((hη2.sub (contDiff_const.mul (hη2.pow 2))).add
          (contDiff_const.mul (hη2.pow 3))))
    have hg_cont : Continuous g := by
      have hg_eq : g = fun x : Fin 1 → ℝ ↦
          M (η 0 x) * (partialDeriv 0 (chChemPot 1 1 (η 0)) x) ^ 2 := by
        ext x; simp [g]
      rw [hg_eq]
      exact continuous_const.mul
        ((contDiff_partialDeriv (k := 0) (hμ_cd.of_le (by norm_num)) 0).continuous.pow 2)
    have hlap0 : boxLaplacian (η 0) = fun y : Fin 1 → ℝ ↦ -Real.sin (y 0) := by
      ext y
      have hd1 : (fun z : Fin 1 → ℝ ↦ partialDeriv 0 (η 0) z) =
          fun z : Fin 1 → ℝ ↦ Real.cos (z 0) := funext fun z ↦ by rw [hη0_eq]; exact hpd_sin z
      rw [boxLaplacian_apply, Finset.univ_unique, Finset.sum_singleton]
      change partialDeriv 0 (fun z : Fin 1 → ℝ ↦ partialDeriv 0 (η 0) z) y = -Real.sin (y 0)
      rw [hd1]
      have hp := (ContinuousLinearMap.proj (R := ℝ) (ι := Fin 1) (φ := fun _ ↦ ℝ) 0).hasFDerivAt
        (x := y)
      have hcos := (Real.hasDerivAt_cos (y 0)).hasFDerivAt.comp y hp
      change HasFDerivAt (fun z : Fin 1 → ℝ ↦ Real.cos (z 0)) _ y at hcos
      simpa [partialDeriv_apply] using DFunLike.congr_fun hcos.fderiv (Pi.single (0 : Fin 1) 1)
    have hμ_eq : chChemPot 1 1 (η 0) = fun y : Fin 1 → ℝ ↦
        3 * Real.sin (y 0) - 6 * (Real.sin (y 0)) ^ 2 + 4 * (Real.sin (y 0)) ^ 3 := by
      ext y
      have hlap_y : boxLaplacian (η 0) y = -Real.sin (y 0) := congrFun hlap0 y
      rw [chChemPot_apply, chDoubleWellDeriv_apply, hlap_y, hη0_eq]
      ring
    have hx₀_mem : (fun _ : Fin 1 ↦ Real.pi) ∈
        PeriodicBox.boxDomain (fun _ : Fin 1 ↦ 0) (fun _ ↦ L) := by
      rw [PeriodicBox.mem_boxDomain]
      intro i
      refine ⟨Real.pi_pos, ?_⟩
      dsimp [L]
      linarith [Real.pi_pos]
    have hg_x₀ : g (fun _ : Fin 1 ↦ Real.pi) = 9 := by
      have hpd_μ : partialDeriv 0 (chChemPot 1 1 (η 0)) (fun _ : Fin 1 ↦ Real.pi) = -3 := by
        rw [hμ_eq]
        have hp := (ContinuousLinearMap.proj (R := ℝ) (ι := Fin 1) (φ := fun _ ↦ ℝ) 0).hasFDerivAt
          (x := fun _ : Fin 1 ↦ Real.pi)
        have hsin := (Real.hasDerivAt_sin Real.pi).hasFDerivAt.comp (fun _ : Fin 1 ↦ Real.pi) hp
        have hd_poly : HasDerivAt
            (fun s : ℝ ↦ 3 * s - 6 * s ^ 2 + 4 * s ^ 3)
            (3 - 12 * Real.sin Real.pi + 12 * (Real.sin Real.pi) ^ 2) (Real.sin Real.pi) := by
          have h1 := (hasDerivAt_id (Real.sin Real.pi)).const_mul (3 : ℝ)
          have h2 := ((hasDerivAt_pow 2 (Real.sin Real.pi)).const_mul (6 : ℝ))
          have h3 := ((hasDerivAt_pow 3 (Real.sin Real.pi)).const_mul (4 : ℝ))
          refine ((h1.sub h2).add h3).congr_deriv ?_
          simp only [Nat.cast_ofNat]
          ring
        have hcomp := hd_poly.comp_hasFDerivAt (fun _ : Fin 1 ↦ Real.pi) hsin
        change HasFDerivAt
          (fun y : Fin 1 → ℝ ↦
            3 * Real.sin (y 0) - 6 * (Real.sin (y 0)) ^ 2 + 4 * (Real.sin (y 0)) ^ 3)
          _ (fun _ : Fin 1 ↦ Real.pi) at hcomp
        have hval := DFunLike.congr_fun hcomp.fderiv (Pi.single (0 : Fin 1) 1)
        simpa [partialDeriv_apply, Real.sin_pi, Real.cos_pi] using hval
      simp only [g, M, Finset.univ_unique, Finset.sum_singleton, Fin.default_eq_zero]
      rw [hpd_μ]
      norm_num
    rw [setIntegral_pos_iff_support_of_nonneg_ae
      (Eventually.of_forall fun x ↦
        mul_nonneg zero_le_one (Finset.sum_nonneg fun j _ ↦ sq_nonneg _))
      (integrableOn_boxDomain_of_continuous L hg_cont)]
    have hsub : {x | g x ≠ 0} ∩ PeriodicBox.boxDomain (fun _ : Fin 1 ↦ 0) (fun _ ↦ L) =
        {x ∈ PeriodicBox.boxDomain (fun _ : Fin 1 ↦ 0) (fun _ ↦ L) | g x ≠ 0} := by
      ext x; simp [and_comm]
    rw [Function.support, hsub]
    refine ((PeriodicBox.isOpen_boxDomain _ _).inter
      (isOpen_ne_fun hg_cont continuous_const)).measure_pos
      volume ⟨fun _ ↦ Real.pi, hx₀_mem, ?_⟩
    rw [Set.mem_ofPred_eq, hg_x₀]
    norm_num
  exact ⟨hlin_val, neg_lt_zero.2 Real.pi_pos, neg_lt_zero.2 hch_pos⟩

end MassAndDissipation

end Papers.arxiv_2305_08998
