module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emilian Bulgariu, Ionel-Dumitrel Ghiba,
   Hassam Khan, Patrizio Neff, "Rayleigh waves in isotropic elastic materials with micro-voids",
   arXiv:2309.16147 (v1), https://arxiv.org/abs/2309.16147. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2309_16147.Defs

import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Real Plane Waves, Strong Ellipticity, and Progressive Wave Polarizations

This module formalizes plane harmonic wave propagation in isotropic elastic materials with
micro-voids under standard Lean axioms: the complex space-time plane-wave ansatz and its
equivalence with the algebraic eigenproblem, orthogonal rotational invariance in `ℝ³` and
decoupling into shear and `2 × 2` coupled longitudinal-void systems, sufficiency of strict wave
admissibility and the sharp necessary-and-sufficient boundary characterization of real plane-wave
propagation (with an explicit boundary counterexample arising from a relaxed micromorphic medium),
the relaxed-micromorphic bulk-modulus reformulation (and independence of `μ_micro > 0` and
`μ_e + μ_micro > 0`), equivalence with Chiriţă–Ghiba strong ellipticity on rank-one strains, and
the four progressive wave speeds and polarizations.

## Main declarations

- Plane-wave PDE & eigenproblem: `planeWavePhase`, `planeWaveDisp`, `planeWaveVoid`,
  `MicroVoidsMedium.IsComplexVoidPDESolution`, `MicroVoidsMedium.IsPlaneWaveEigenpair`,
  `MicroVoidsMedium.isComplexVoidPDESolution_planeWave_iff`.
- Orthogonal invariance & splitting: `exists_orthogonal_mulVec_eq_e1`,
  `MicroVoidsMedium.isPlaneWaveEigenpair_orthogonal_iff`,
  `MicroVoidsMedium.isPlaneWaveEigenpair_e1_iff_split`,
  `MicroVoidsMedium.planeWave_syst1_iff_q1Tilde`.
- Real plane-wave characterization & boundary counterexample:
  `MicroVoidsMedium.AdmitsRealPlaneWaves`, `MicroVoidsMedium.admitsRealPlaneWaves_iff`,
  `MicroVoidsMedium.admitsRealPlaneWaves_of_isWaveAdmissible`, `boundaryPlaneWaveRelaxed`,
  `boundaryPlaneWaveMedium`, `not_isWaveAdmissible_of_admitsRealPlaneWaves_counterexample`.
- Relaxed-micromorphic form & strong ellipticity:
  `RelaxedMicromorphicMedium.toMicroVoids_isWaveAdmissible_iff`,
  `RelaxedMicromorphicMedium.elasticBulkModulus_add_microBulkModulus_pos`,
  `exists_relaxed_waveAdmissible_neg_microShear`,
  `MicroVoidsMedium.voidQuadraticForm`, `MicroVoidsMedium.IsStronglyElliptic`,
  `MicroVoidsMedium.isStronglyElliptic_iff_isWaveAdmissible`.
- Progressive wave speeds & polarizations:
  `MicroVoidsMedium.progressiveSpeed1Sq`–`progressiveSpeed4Sq`,
  `MicroVoidsMedium.coupledFastSpeedSq`, `MicroVoidsMedium.coupledSpeedSq_one_eq_progressive`,
  `MicroVoidsMedium.det_planeWaveQ1Tilde_sub_sq`, `MicroVoidsMedium.progressiveSpeed_pos_and_le`,
  `transversePolarization1`, `transversePolarization2`,
  `MicroVoidsMedium.longitudinalPolarization3`, `MicroVoidsMedium.longitudinalPolarization4`,
  `MicroVoidsMedium.isPlaneWaveEigenpair_transverse`,
  `MicroVoidsMedium.isPlaneWaveEigenpair_longitudinal3`,
  `MicroVoidsMedium.isPlaneWaveEigenpair_longitudinal4`.

## Source correspondence and errata (`arXiv:2309.16147v1`, Section 3, `waves-voids.tex:464–612`)

- Proposition 3.1 (`\label{rwc1}`, `waves-voids.tex:539–541`) states strict `α > 0` and
  `(λ_e + 2 μ_e) ξ > β²` as necessary and sufficient for `Q̃(k)` to be positive definite for every
  `k > 0` (meaning `ω² > 0`, i.e., `ω ∈ ℝ \ {0}` per lines 526–527 and 952; permitting static
  `ω = 0` modes would further weaken positive definiteness to positive semidefiniteness). Because
  `det Q̃(k) = k² / (ρ₀² ϰ) · ((λ_e + 2 μ_e) α k² + (λ_e + 2 μ_e) ξ - β²)`, positivity for all
  `k > 0` holds iff `α ≥ 0`, `(λ_e + 2 μ_e) ξ ≥ β²`, and `0 < α ∨ β² < (λ_e + 2 μ_e) ξ`
  (`admitsRealPlaneWaves_iff`); `boundaryPlaneWaveMedium` satisfies `a₂ > 0` (`α = 1 > 0`) and
  `(λ_e + 2 μ_e) ξ = β²`, admitting real plane waves while failing strict `IsWaveAdmissible`.
- In `\eqref{3.1}` (`waves-voids.tex:555–561`), the quantifier `m, η, ϑ ∈ ℝ³ \ {0}, θ ∈ ℝ` must
  read `m ≠ 0` and `(η, θ, ϑ) ≠ (0, 0, 0)` (requiring `η ≠ 0` and `ϑ ≠ 0` simultaneously would
  allow `α = 0`), and `b tr(X) c` is a typographical slip for scalar `β tr(X) c`.
-/

public section

noncomputable section

namespace Papers.arxiv_2309_16147

open Elasticity Matrix PaperLib.Analysis.PDE
open scoped ComplexConjugate InnerProductSpace Matrix Matrix.Norms.Frobenius

private lemma map_ofReal_mul {n : Type*} [Fintype n] (A B : Matrix n n ℝ) :
    (A * B).map Complex.ofReal = A.map Complex.ofReal * B.map Complex.ofReal := by
  ext i j; simp [Matrix.mul_apply]

private lemma map_ofReal_transpose {n : Type*} (A : Matrix n n ℝ) :
    Aᵀ.map Complex.ofReal = (A.map Complex.ofReal)ᵀ := by
  ext i j; rfl

private lemma map_ofReal_one {n : Type*} [DecidableEq n] :
    (1 : Matrix n n ℝ).map Complex.ofReal = 1 := by
  ext i j; by_cases h : i = j <;> simp [Matrix.one_apply, h]

private lemma vec3_sq_sum_pos {v : Fin 3 → ℝ} (hv : v ≠ 0) : 0 < ∑ i : Fin 3, (v i) ^ 2 := by
  rw [Fin.sum_univ_three]
  by_contra hle; push Not at hle
  apply hv; ext i
  have h0 : v 0 = 0 :=
    sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)])
  have h1 : v 1 = 0 :=
    sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)])
  have h2 : v 2 = 0 :=
    sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)])
  fin_cases i <;> simp [h0, h1, h2]

/-! ### Section 3.1: Plane-Wave Ansatz and Algebraic Eigenproblem -/

/-- Complex exponential plane-wave phase `exp(i (k ⟨m, x⟩ - ω t))`. -/
def planeWavePhase (m : Fin 3 → ℝ) (k : ℝ) (ω : ℂ)
    (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) : ℂ :=
  Complex.exp (Complex.I * ((k : ℂ) * (∑ l : Fin 3, (m l : ℂ) * (x l : ℂ)) - ω * (t : ℂ)))

theorem planeWavePhase_def (m : Fin 3 → ℝ) (k : ℝ) (ω : ℂ) :
    planeWavePhase m k ω = fun (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) ↦
      Complex.exp (Complex.I *
        ((k : ℂ) * (∑ l : Fin 3, (m l : ℂ) * (x l : ℂ)) - ω * (t : ℂ))) := by rfl

/-- Complex plane-wave displacement field `u(x, t)_r = û_r exp(i (k ⟨m, x⟩ - ω t))`. -/
def planeWaveDisp (m : Fin 3 → ℝ) (k : ℝ) (ω : ℂ) (uHat : Fin 3 → ℂ)
    (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) (r : Fin 3) : ℂ :=
  uHat r * planeWavePhase m k ω x t

theorem planeWaveDisp_def (m : Fin 3 → ℝ) (k : ℝ) (ω : ℂ) (uHat : Fin 3 → ℂ) :
    planeWaveDisp m k ω uHat = fun x t r ↦ uHat r * planeWavePhase m k ω x t := by rfl

@[simp] theorem planeWaveDisp_apply (m : Fin 3 → ℝ) (k : ℝ) (ω : ℂ) (uHat : Fin 3 → ℂ)
    (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) (r : Fin 3) :
    planeWaveDisp m k ω uHat x t r = uHat r * planeWavePhase m k ω x t := by rfl

/-- Complex plane-wave void field `ζ(x, t) = i ζ̂ exp(i (k ⟨m, x⟩ - ω t))`. -/
def planeWaveVoid (m : Fin 3 → ℝ) (k : ℝ) (ω : ℂ) (ζHat : ℂ)
    (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) : ℂ :=
  Complex.I * ζHat * planeWavePhase m k ω x t

theorem planeWaveVoid_def (m : Fin 3 → ℝ) (k : ℝ) (ω : ℂ) (ζHat : ℂ) :
    planeWaveVoid m k ω ζHat = fun x t ↦ Complex.I * ζHat * planeWavePhase m k ω x t := by rfl

@[simp] theorem planeWaveVoid_apply (m : Fin 3 → ℝ) (k : ℝ) (ω : ℂ) (ζHat : ℂ)
    (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    planeWaveVoid m k ω ζHat x t = Complex.I * ζHat * planeWavePhase m k ω x t := by rfl

/-- Complex-valued homogeneous 3D Cowin–Nunziato PDE system on `ℝ³ × ℝ`. -/
def MicroVoidsMedium.IsComplexVoidPDESolution (M : MicroVoidsMedium)
    (u : EuclideanSpace ℝ (Fin 3) → ℝ → Fin 3 → ℂ)
    (ζ : EuclideanSpace ℝ (Fin 3) → ℝ → ℂ) : Prop :=
  (∀ (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) (r : Fin 3),
    (M.μe : ℂ) * (∑ l : Fin 3, partialDeriv l (partialDeriv l (fun y ↦ u y t r)) x) +
      ((M.lamE + M.μe : ℝ) : ℂ) *
        (∑ l : Fin 3, partialDeriv l (partialDeriv r (fun y ↦ u y t l)) x) +
      (M.β : ℂ) * partialDeriv r (fun y ↦ ζ y t) x =
      (M.ρ₀ : ℂ) * deriv (deriv (fun s ↦ u x s r)) t) ∧
  (∀ (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ),
    (M.α : ℂ) * (∑ l : Fin 3, partialDeriv l (partialDeriv l (fun y ↦ ζ y t)) x) -
      (M.ξ : ℂ) * ζ x t - (M.β : ℂ) * (∑ l : Fin 3, partialDeriv l (fun y ↦ u y t l) x) =
      ((M.ρ₀ * M.ϰ : ℝ) : ℂ) * deriv (deriv (fun s ↦ ζ x s)) t)

@[simp] theorem MicroVoidsMedium.isComplexVoidPDESolution_iff (M : MicroVoidsMedium)
    (u : EuclideanSpace ℝ (Fin 3) → ℝ → Fin 3 → ℂ) (ζ : EuclideanSpace ℝ (Fin 3) → ℝ → ℂ) :
    M.IsComplexVoidPDESolution u ζ ↔
      (∀ (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) (r : Fin 3),
        (M.μe : ℂ) * (∑ l : Fin 3, partialDeriv l (partialDeriv l (fun y ↦ u y t r)) x) +
          ((M.lamE + M.μe : ℝ) : ℂ) *
            (∑ l : Fin 3, partialDeriv l (partialDeriv r (fun y ↦ u y t l)) x) +
          (M.β : ℂ) * partialDeriv r (fun y ↦ ζ y t) x =
          (M.ρ₀ : ℂ) * deriv (deriv (fun s ↦ u x s r)) t) ∧
      (∀ (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ),
        (M.α : ℂ) * (∑ l : Fin 3, partialDeriv l (partialDeriv l (fun y ↦ ζ y t)) x) -
          (M.ξ : ℂ) * ζ x t - (M.β : ℂ) * (∑ l : Fin 3, partialDeriv l (fun y ↦ u y t l) x) =
          ((M.ρ₀ * M.ϰ : ℝ) : ℂ) * deriv (deriv (fun s ↦ ζ x s)) t) := by rfl

/-- Complex plane-wave algebraic eigenproblem for direction `m`, wave number `k`, frequency `ω`,
and amplitude `(uHat, ζHat)`. -/
def MicroVoidsMedium.IsPlaneWaveEigenpair (M : MicroVoidsMedium) (m : Fin 3 → ℝ) (k : ℝ) (ω : ℂ)
    (uHat : Fin 3 → ℂ) (ζHat : ℂ) : Prop :=
  (∀ r : Fin 3, -ω ^ 2 * (M.ρ₀ : ℂ) * uHat r =
    -(k : ℂ) ^ 2 * (M.μe : ℂ) * uHat r -
      (k : ℂ) ^ 2 * ((M.μe + M.lamE : ℝ) : ℂ) * (∑ l : Fin 3, uHat l * (m l : ℂ) * (m r : ℂ)) -
      (M.β : ℂ) * (k : ℂ) * ζHat * (m r : ℂ)) ∧
  (-Complex.I * ω ^ 2 * (M.ρ₀ : ℂ) * (M.ϰ : ℂ) * ζHat =
    -Complex.I * (M.α : ℂ) * (k : ℂ) ^ 2 * ζHat - Complex.I * (M.ξ : ℂ) * ζHat -
      Complex.I * (M.β : ℂ) * (k : ℂ) * (∑ l : Fin 3, uHat l * (m l : ℂ)))

@[simp] theorem MicroVoidsMedium.isPlaneWaveEigenpair_iff (M : MicroVoidsMedium) (m : Fin 3 → ℝ)
    (k : ℝ) (ω : ℂ) (uHat : Fin 3 → ℂ) (ζHat : ℂ) :
    M.IsPlaneWaveEigenpair m k ω uHat ζHat ↔
      (∀ r : Fin 3, -ω ^ 2 * (M.ρ₀ : ℂ) * uHat r =
        -(k : ℂ) ^ 2 * (M.μe : ℂ) * uHat r -
          (k : ℂ) ^ 2 * ((M.μe + M.lamE : ℝ) : ℂ) * (∑ l : Fin 3, uHat l * (m l : ℂ) * (m r : ℂ)) -
          (M.β : ℂ) * (k : ℂ) * ζHat * (m r : ℂ)) ∧
      (-Complex.I * ω ^ 2 * (M.ρ₀ : ℂ) * (M.ϰ : ℂ) * ζHat =
        -Complex.I * (M.α : ℂ) * (k : ℂ) ^ 2 * ζHat - Complex.I * (M.ξ : ℂ) * ζHat -
          Complex.I * (M.β : ℂ) * (k : ℂ) * (∑ l : Fin 3, uHat l * (m l : ℂ))) := by rfl

/-- Reduced real-coefficient form of `IsPlaneWaveEigenpair` after cancelling `-1` and `-i`. -/
theorem MicroVoidsMedium.isPlaneWaveEigenpair_iff_reduced (M : MicroVoidsMedium) (m : Fin 3 → ℝ)
    (k : ℝ) (ω : ℂ) (uHat : Fin 3 → ℂ) (ζHat : ℂ) :
    M.IsPlaneWaveEigenpair m k ω uHat ζHat ↔
      (∀ r : Fin 3, (k : ℂ) ^ 2 * (M.μe : ℂ) * uHat r +
        (k : ℂ) ^ 2 * ((M.μe + M.lamE : ℝ) : ℂ) * ((∑ l : Fin 3, uHat l * (m l : ℂ)) * (m r : ℂ)) +
        (M.β : ℂ) * (k : ℂ) * ζHat * (m r : ℂ) = ω ^ 2 * (M.ρ₀ : ℂ) * uHat r) ∧
      (((M.α * k ^ 2 + M.ξ : ℝ) : ℂ) * ζHat +
        (M.β : ℂ) * (k : ℂ) * (∑ l : Fin 3, uHat l * (m l : ℂ)) =
        ω ^ 2 * ((M.ρ₀ * M.ϰ : ℝ) : ℂ) * ζHat) := by
  rw [isPlaneWaveEigenpair_iff]
  refine and_congr ⟨fun h r ↦ ?_, fun h r ↦ ?_⟩ ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hr := h r; rw [Finset.sum_mul]; push_cast at hr ⊢; linear_combination hr
  · have hr := h r; rw [Finset.sum_mul] at hr; push_cast at hr ⊢; linear_combination hr
  · have hI : (-Complex.I) * (((M.α * k ^ 2 + M.ξ : ℝ) : ℂ) * ζHat +
        (M.β : ℂ) * (k : ℂ) * (∑ l : Fin 3, uHat l * (m l : ℂ)) -
        ω ^ 2 * ((M.ρ₀ * M.ϰ : ℝ) : ℂ) * ζHat) = 0 := by
      push_cast at h ⊢; linear_combination -h
    exact sub_eq_zero.mp ((mul_eq_zero.mp hI).resolve_left (neg_ne_zero.mpr Complex.I_ne_zero))
  · push_cast at h ⊢; linear_combination Complex.I * h

private lemma partialDeriv_const_mul_phase (c : ℂ) (m : Fin 3 → ℝ) (k : ℝ) (ω : ℂ) (j : Fin 3)
    (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    partialDeriv j (fun y ↦ c * planeWavePhase m k ω y t) x =
      (c * (Complex.I * (k : ℂ) * (m j : ℂ))) * planeWavePhase m k ω x t := by
  let L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℂ :=
    ∑ l : Fin 3, (Complex.I * (k : ℂ) * (m l : ℂ)) •
      (Complex.ofRealCLM.comp (EuclideanSpace.proj (𝕜 := ℝ) l))
  have harg : ∀ y : EuclideanSpace ℝ (Fin 3),
      Complex.I * ((k : ℂ) * (∑ l : Fin 3, (m l : ℂ) * (y l : ℂ)) - ω * (t : ℂ)) =
        L y - Complex.I * ω * (t : ℂ) := fun y ↦ by
    have hLy : L y = ∑ l : Fin 3, (Complex.I * (k : ℂ) * (m l : ℂ)) * (y l : ℂ) := by
      simp only [L, sum_apply, smul_apply, ContinuousLinearMap.comp_apply,
        Complex.ofRealCLM_apply, smul_eq_mul]
      rfl
    rw [hLy, Finset.mul_sum, mul_sub, Finset.mul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun l _ ↦ by ring
    · ring
  have hf : HasFDerivAt (fun y ↦ planeWavePhase m k ω y t)
      (planeWavePhase m k ω x t • L) x := by
    have h1 := (L.hasFDerivAt (x := x)).sub_const (Complex.I * ω * (t : ℂ))
    have h2 := h1.cexp
    simpa only [planeWavePhase_def, harg] using h2
  have hmul : HasFDerivAt (fun y ↦ c * planeWavePhase m k ω y t)
      (c • (planeWavePhase m k ω x t • L)) x :=
    hf.const_mul c
  rw [partialDeriv_apply, hmul.fderiv]
  have hLe : L (EuclideanSpace.single j 1) = Complex.I * (k : ℂ) * (m j : ℂ) := by
    have h1 : L (EuclideanSpace.single j 1) =
        ∑ l : Fin 3, (Complex.I * (k : ℂ) * (m l : ℂ)) *
          ((EuclideanSpace.single j (1 : ℝ) l : ℝ) : ℂ) := by
      simp only [L, sum_apply, smul_apply, ContinuousLinearMap.comp_apply,
        Complex.ofRealCLM_apply, smul_eq_mul]
      rfl
    rw [h1, Finset.sum_eq_single j]
    · simp
    · intro l _ hlj; simp [hlj]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  simp only [smul_apply, hLe, smul_eq_mul]; ring

private lemma deriv_const_mul_phase (c : ℂ) (m : Fin 3 → ℝ) (k : ℝ) (ω : ℂ)
    (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    deriv (fun s ↦ c * planeWavePhase m k ω x s) t =
      (c * (-Complex.I * ω)) * planeWavePhase m k ω x t := by
  have h1 : HasDerivAt (fun s : ℝ ↦
      Complex.I * ((k : ℂ) * (∑ l : Fin 3, (m l : ℂ) * (x l : ℂ)) - ω * (s : ℂ)))
      (-Complex.I * ω) t := by
    have hs : HasDerivAt (fun s : ℝ ↦ (s : ℂ)) 1 t := Complex.ofRealCLM.hasDerivAt
    have hsub := (hs.const_mul ω).const_sub ((k : ℂ) * (∑ l : Fin 3, (m l : ℂ) * (x l : ℂ)))
    convert hsub.const_mul Complex.I using 1; ring
  have hexp : HasDerivAt (fun s ↦ planeWavePhase m k ω x s)
      (planeWavePhase m k ω x t * (-Complex.I * ω)) t := by
    simpa only [planeWavePhase_def] using h1.cexp
  rw [(hexp.const_mul c).deriv]; ring

/-- For a unit direction `m` (`∑ l, (m l)² = 1`), the plane-wave ansatz `(planeWaveDisp,
planeWaveVoid)` solves the complex 3D Cowin–Nunziato PDE iff `(uHat, ζHat)` solves
`IsPlaneWaveEigenpair`. -/
theorem MicroVoidsMedium.isComplexVoidPDESolution_planeWave_iff (M : MicroVoidsMedium)
    {m : Fin 3 → ℝ} (hm : ∑ l : Fin 3, (m l) ^ 2 = 1) (k : ℝ) (ω : ℂ)
    (uHat : Fin 3 → ℂ) (ζHat : ℂ) :
    M.IsComplexVoidPDESolution (planeWaveDisp m k ω uHat) (planeWaveVoid m k ω ζHat) ↔
      M.IsPlaneWaveEigenpair m k ω uHat ζHat := by
  have hmC : ∑ l : Fin 3, (m l : ℂ) ^ 2 = 1 := by exact_mod_cast hm
  have hu2 : ∀ (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) (l j r : Fin 3),
      partialDeriv l (partialDeriv j (fun y ↦ planeWaveDisp m k ω uHat y t r)) x =
        (-(k : ℂ) ^ 2 * uHat r * (m j : ℂ) * (m l : ℂ)) * planeWavePhase m k ω x t := by
    intro x t l j r
    have h1 : partialDeriv j (fun y ↦ planeWaveDisp m k ω uHat y t r) =
        fun y ↦ (uHat r * (Complex.I * (k : ℂ) * (m j : ℂ))) * planeWavePhase m k ω y t := by
      ext y; exact partialDeriv_const_mul_phase (uHat r) m k ω j y t
    rw [h1, partialDeriv_const_mul_phase]; ring_nf; rw [Complex.I_sq]; ring
  have hζ1 : ∀ (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) (r : Fin 3),
      partialDeriv r (fun y ↦ planeWaveVoid m k ω ζHat y t) x =
        (-(k : ℂ) * ζHat * (m r : ℂ)) * planeWavePhase m k ω x t := by
    intro x t r
    change partialDeriv r (fun y ↦ (Complex.I * ζHat) * planeWavePhase m k ω y t) x = _
    rw [partialDeriv_const_mul_phase]; ring_nf; rw [Complex.I_sq]; ring
  have hζ2 : ∀ (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) (l : Fin 3),
      partialDeriv l (partialDeriv l (fun y ↦ planeWaveVoid m k ω ζHat y t)) x =
        (-Complex.I * (k : ℂ) ^ 2 * ζHat * (m l : ℂ) ^ 2) * planeWavePhase m k ω x t := by
    intro x t l
    have h1 : partialDeriv l (fun y ↦ planeWaveVoid m k ω ζHat y t) =
        fun y ↦ (-(k : ℂ) * ζHat * (m l : ℂ)) * planeWavePhase m k ω y t := by
      ext y; exact hζ1 y t l
    rw [h1, partialDeriv_const_mul_phase]; ring
  have hut : ∀ (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) (r : Fin 3),
      deriv (deriv (fun s ↦ planeWaveDisp m k ω uHat x s r)) t =
        (-ω ^ 2 * uHat r) * planeWavePhase m k ω x t := by
    intro x t r
    have h1 : deriv (fun s ↦ planeWaveDisp m k ω uHat x s r) =
        fun s ↦ (uHat r * (-Complex.I * ω)) * planeWavePhase m k ω x s := by
      ext s; exact deriv_const_mul_phase (uHat r) m k ω x s
    rw [h1, deriv_const_mul_phase]; ring_nf; rw [Complex.I_sq]; ring
  have hζt : ∀ (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ),
      deriv (deriv (fun s ↦ planeWaveVoid m k ω ζHat x s)) t =
        (-Complex.I * ω ^ 2 * ζHat) * planeWavePhase m k ω x t := by
    intro x t
    have h1 : deriv (fun s ↦ planeWaveVoid m k ω ζHat x s) =
        fun s ↦ (ζHat * ω) * planeWavePhase m k ω x s := by
      ext s
      have hs := deriv_const_mul_phase (Complex.I * ζHat) m k ω x s
      simp only [planeWaveVoid_apply]
      rw [hs]; ring_nf; rw [Complex.I_sq]; ring
    rw [h1, deriv_const_mul_phase]; ring
  have heq1_eval : ∀ (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) (r : Fin 3),
      (M.μe : ℂ) * (∑ l : Fin 3, partialDeriv l (partialDeriv l (fun y ↦
        planeWaveDisp m k ω uHat y t r)) x) +
      ((M.lamE + M.μe : ℝ) : ℂ) * (∑ l : Fin 3, partialDeriv l (partialDeriv r (fun y ↦
        planeWaveDisp m k ω uHat y t l)) x) +
      (M.β : ℂ) * partialDeriv r (fun y ↦ planeWaveVoid m k ω ζHat y t) x -
      (M.ρ₀ : ℂ) * deriv (deriv (fun s ↦ planeWaveDisp m k ω uHat x s r)) t =
      (-(k : ℂ) ^ 2 * (M.μe : ℂ) * uHat r -
        (k : ℂ) ^ 2 * ((M.μe + M.lamE : ℝ) : ℂ) * (∑ l : Fin 3, uHat l * (m l : ℂ) * (m r : ℂ)) -
        (M.β : ℂ) * (k : ℂ) * ζHat * (m r : ℂ) - (-ω ^ 2 * (M.ρ₀ : ℂ) * uHat r)) *
      planeWavePhase m k ω x t := by
    intro x t r; simp_rw [hu2, hζ1, hut, ← Finset.sum_mul]
    have hs1 : ∑ l : Fin 3, -(k : ℂ) ^ 2 * uHat r * (m l : ℂ) * (m l : ℂ) =
        -(k : ℂ) ^ 2 * uHat r * ∑ l : Fin 3, (m l : ℂ) ^ 2 := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ ↦ by ring
    have hs2 : ∑ l : Fin 3, -(k : ℂ) ^ 2 * uHat l * (m r : ℂ) * (m l : ℂ) =
        -(k : ℂ) ^ 2 * ∑ l : Fin 3, uHat l * (m l : ℂ) * (m r : ℂ) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ ↦ by ring
    rw [hs1, hmC, mul_one, hs2, ← Finset.sum_mul]; push_cast; ring
  have heq2_eval : ∀ (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ),
      (M.α : ℂ) * (∑ l : Fin 3, partialDeriv l (partialDeriv l (fun y ↦
        planeWaveVoid m k ω ζHat y t)) x) -
      (M.ξ : ℂ) * planeWaveVoid m k ω ζHat x t -
      (M.β : ℂ) * (∑ l : Fin 3, partialDeriv l (fun y ↦ planeWaveDisp m k ω uHat y t l) x) -
      ((M.ρ₀ * M.ϰ : ℝ) : ℂ) * deriv (deriv (fun s ↦ planeWaveVoid m k ω ζHat x s)) t =
      (-Complex.I * (M.α : ℂ) * (k : ℂ) ^ 2 * ζHat - Complex.I * (M.ξ : ℂ) * ζHat -
        Complex.I * (M.β : ℂ) * (k : ℂ) * (∑ l : Fin 3, uHat l * (m l : ℂ)) -
        (-Complex.I * ω ^ 2 * (M.ρ₀ : ℂ) * (M.ϰ : ℂ) * ζHat)) *
      planeWavePhase m k ω x t := by
    intro x t
    simp_rw [hζ2, planeWaveDisp_apply, partialDeriv_const_mul_phase, hζt, planeWaveVoid_apply,
      ← Finset.sum_mul]
    have hs1 : ∑ l : Fin 3, -Complex.I * (k : ℂ) ^ 2 * ζHat * (m l : ℂ) ^ 2 =
        -Complex.I * (k : ℂ) ^ 2 * ζHat * ∑ l : Fin 3, (m l : ℂ) ^ 2 := by rw [Finset.mul_sum]
    have hs2 : ∑ l : Fin 3, uHat l * (Complex.I * (k : ℂ) * (m l : ℂ)) =
        Complex.I * (k : ℂ) * ∑ l : Fin 3, uHat l * (m l : ℂ) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ ↦ by ring
    rw [hs1, hmC, mul_one, hs2]; push_cast; ring
  rw [isComplexVoidPDESolution_iff, isPlaneWaveEigenpair_iff]
  constructor
  · rintro ⟨h1, h2⟩
    have hφ : planeWavePhase m k ω 0 0 ≠ 0 := by
      rw [planeWavePhase_def]; exact Complex.exp_ne_zero _
    refine ⟨fun r ↦ ?_, ?_⟩
    · have hr := sub_eq_zero.mpr (h1 0 0 r); rw [heq1_eval] at hr
      exact (sub_eq_zero.mp ((mul_eq_zero.mp hr).resolve_right hφ)).symm
    · have h0 := sub_eq_zero.mpr (h2 0 0); rw [heq2_eval] at h0
      exact (sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_right hφ)).symm
  · rintro ⟨h1, h2⟩
    refine ⟨fun x t r ↦ sub_eq_zero.mp ?_, fun x t ↦ sub_eq_zero.mp ?_⟩
    · rw [heq1_eval, sub_eq_zero.mpr (h1 r).symm, zero_mul]
    · rw [heq2_eval, sub_eq_zero.mpr h2.symm, zero_mul]

/-! ### Section 3.2: Orthogonal Invariance in `ℝ³` and Decoupling into Shear & Coupled Systems -/

/-- Every unit vector `m ∈ ℝ³` (`∑ i, (m i)² = 1`) is sent to `e₁ = ![1, 0, 0]` by an explicit
orthogonal `3 × 3` matrix. -/
theorem exists_orthogonal_mulVec_eq_e1 {m : Fin 3 → ℝ} (hm : ∑ i : Fin 3, (m i) ^ 2 = 1) :
    ∃ Q : Matrix (Fin 3) (Fin 3) ℝ, Q * Qᵀ = 1 ∧ Qᵀ * Q = 1 ∧ Q *ᵥ m = ![1, 0, 0] := by
  have hm3 : m 0 ^ 2 + m 1 ^ 2 + m 2 ^ 2 = 1 := by
    simpa [Fin.sum_univ_three, add_assoc] using hm
  by_cases h12 : m 1 = 0 ∧ m 2 = 0
  · have hm0_sq : m 0 ^ 2 = 1 := by rw [h12.1, h12.2] at hm3; linarith
    have hm0_mul : m 0 * m 0 = 1 := by linarith [hm0_sq]
    have hQQT : Matrix.diagonal ![m 0, 1, 1] * (Matrix.diagonal ![m 0, 1, 1])ᵀ = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [Fin.sum_univ_three, Matrix.mul_apply, hm0_mul]
    exact ⟨Matrix.diagonal ![m 0, 1, 1], hQQT, mul_eq_one_comm.mp hQQT, by
      ext i; fin_cases i <;>
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, h12.1, h12.2, hm0_mul]⟩
  · have hs2_pos : 0 < m 1 ^ 2 + m 2 ^ 2 := by
      by_contra hle; push Not at hle
      exact h12 ⟨sq_eq_zero_iff.mp (by linarith [sq_nonneg (m 1), sq_nonneg (m 2)]),
        sq_eq_zero_iff.mp (by linarith [sq_nonneg (m 1), sq_nonneg (m 2)])⟩
    set s := √(m 1 ^ 2 + m 2 ^ 2)
    have hs_pos : 0 < s := Real.sqrt_pos.mpr hs2_pos
    have hs_sq : s ^ 2 = m 1 ^ 2 + m 2 ^ 2 := Real.sq_sqrt hs2_pos.le
    let Q : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of
      ![![m 0, m 1, m 2], ![0, -m 2 / s, m 1 / s], ![-s, m 0 * m 1 / s, m 0 * m 2 / s]]
    have hQQT : Q * Qᵀ = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [Q, Fin.sum_univ_three, Matrix.mul_apply]
      · linear_combination hm3
      · ring
      · field_simp [hs_pos.ne']; linear_combination -m 0 * hs_sq
      · ring
      · field_simp [hs_pos.ne']; linear_combination -hs_sq
      · ring
      · field_simp [hs_pos.ne']; linear_combination -m 0 * hs_sq
      · ring
      · field_simp [hs_pos.ne']
        linear_combination (s ^ 2 - m 0 ^ 2) * hs_sq + s ^ 2 * hm3
    exact ⟨Q, hQQT, mul_eq_one_comm.mp hQQT, by
      ext i; fin_cases i
      · simp [Q, Matrix.mulVec, dotProduct, Fin.sum_univ_three]; linear_combination hm3
      · simp [Q, Matrix.mulVec, dotProduct, Fin.sum_univ_three]; ring
      · simp [Q, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
        field_simp [hs_pos.ne']; linear_combination -m 0 * hs_sq⟩

/-- Orthogonal invariance of `IsPlaneWaveEigenpair` under any `3 × 3` orthogonal matrix `Q`. -/
theorem MicroVoidsMedium.isPlaneWaveEigenpair_orthogonal_iff (M : MicroVoidsMedium)
    {Q : Matrix (Fin 3) (Fin 3) ℝ} (hQ1 : Q * Qᵀ = 1) (hQ2 : Qᵀ * Q = 1)
    (m : Fin 3 → ℝ) (k : ℝ) (ω : ℂ) (uHat : Fin 3 → ℂ) (ζHat : ℂ) :
    M.IsPlaneWaveEigenpair (Q *ᵥ m) k ω (Q.map Complex.ofReal *ᵥ uHat) ζHat ↔
      M.IsPlaneWaveEigenpair m k ω uHat ζHat := by
  have fwd : ∀ {P : Matrix (Fin 3) (Fin 3) ℝ}, Pᵀ * P = 1 →
      ∀ (n : Fin 3 → ℝ) (v : Fin 3 → ℂ), M.IsPlaneWaveEigenpair n k ω v ζHat →
        M.IsPlaneWaveEigenpair (P *ᵥ n) k ω (P.map Complex.ofReal *ᵥ v) ζHat := by
    intro P hP n v hv
    set PC : Matrix (Fin 3) (Fin 3) ℂ := P.map Complex.ofReal
    have hPC : PCᵀ * PC = 1 := by
      rw [← map_ofReal_transpose, ← map_ofReal_mul, hP, map_ofReal_one]
    have hpdot : (∑ l : Fin 3, (PC *ᵥ v) l * ((P *ᵥ n) l : ℂ)) = ∑ l : Fin 3, v l * (n l : ℂ) := by
      have h1 : (∑ l : Fin 3, (PC *ᵥ v) l * ((P *ᵥ n) l : ℂ)) =
          (PC *ᵥ v) ⬝ᵥ (PC *ᵥ fun i ↦ (n i : ℂ)) := by simp [dotProduct, PC, Matrix.mulVec]
      rw [h1, Matrix.dotProduct_mulVec, Matrix.vecMul_mulVec, hPC, Matrix.vecMul_one]; rfl
    rw [isPlaneWaveEigenpair_iff_reduced] at hv ⊢
    refine ⟨fun r ↦ ?_, by rw [hpdot]; exact hv.2⟩
    rw [hpdot]
    have hPr : ((P *ᵥ n) r : ℂ) = ∑ j : Fin 3, (P r j : ℂ) * (n j : ℂ) := by
      simp [Matrix.mulVec, dotProduct]
    have hPCr : (PC *ᵥ v) r = ∑ j : Fin 3, (P r j : ℂ) * v j := by
      simp [PC, Matrix.mulVec, dotProduct]
    have hLHS : (k : ℂ) ^ 2 * (M.μe : ℂ) * (PC *ᵥ v) r +
        (k : ℂ) ^ 2 * ((M.μe + M.lamE : ℝ) : ℂ) *
          ((∑ l : Fin 3, v l * (n l : ℂ)) * ((P *ᵥ n) r : ℂ)) +
        (M.β : ℂ) * (k : ℂ) * ζHat * ((P *ᵥ n) r : ℂ) =
        ∑ j : Fin 3, (P r j : ℂ) * ((k : ℂ) ^ 2 * (M.μe : ℂ) * v j +
          (k : ℂ) ^ 2 * ((M.μe + M.lamE : ℝ) : ℂ) *
            ((∑ l : Fin 3, v l * (n l : ℂ)) * (n j : ℂ)) +
          (M.β : ℂ) * (k : ℂ) * ζHat * (n j : ℂ)) := by
      rw [hPr, hPCr, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      simp only [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_; ring
    have hRHS : ω ^ 2 * (M.ρ₀ : ℂ) * (PC *ᵥ v) r =
        ∑ j : Fin 3, (P r j : ℂ) * (ω ^ 2 * (M.ρ₀ : ℂ) * v j) := by
      rw [hPCr, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_; ring
    rw [hLHS, hRHS]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [hv.1 j]
  constructor
  · intro h
    have h' := fwd (P := Qᵀ) (by simpa using hQ1) (Q *ᵥ m) (Q.map Complex.ofReal *ᵥ uHat) h
    have hm_inv : Qᵀ *ᵥ (Q *ᵥ m) = m := by rw [Matrix.mulVec_mulVec, hQ2, Matrix.one_mulVec]
    have hu_inv : Qᵀ.map Complex.ofReal *ᵥ (Q.map Complex.ofReal *ᵥ uHat) = uHat := by
      rw [Matrix.mulVec_mulVec, ← map_ofReal_mul, hQ2, map_ofReal_one, Matrix.one_mulVec]
    simpa [hm_inv, hu_inv] using h'
  · exact fwd hQ2 m uHat

/-- For `m = ![1, 0, 0]`, `IsPlaneWaveEigenpair` decouples into the `2 × 2` system for `(û₀, ζ̂)`
and two uncoupled shear equations for `û₁` and `û₂`. -/
theorem MicroVoidsMedium.isPlaneWaveEigenpair_e1_iff_split (M : MicroVoidsMedium)
    (k : ℝ) (ω : ℂ) (vHat : Fin 3 → ℂ) (ζHat : ℂ) :
    M.IsPlaneWaveEigenpair ![1, 0, 0] k ω vHat ζHat ↔
      (((M.planeWaveQ1 k).map Complex.ofReal -
          ω ^ 2 • M.planeWaveInertia2.map Complex.ofReal) *ᵥ ![vHat 0, ζHat] = 0) ∧
      ((((M.μe * k ^ 2 / M.ρ₀ : ℝ) : ℂ) - ω ^ 2) * vHat 1 = 0 ∧
        (((M.μe * k ^ 2 / M.ρ₀ : ℝ) : ℂ) - ω ^ 2) * vHat 2 = 0) := by
  have hρ : (M.ρ₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr M.hρ₀.ne'
  have hshear : ∀ z : ℂ, (((M.μe * k ^ 2 / M.ρ₀ : ℝ) : ℂ) - ω ^ 2) * z =
      (M.ρ₀ : ℂ)⁻¹ * ((k : ℂ) ^ 2 * (M.μe : ℂ) * z - ω ^ 2 * (M.ρ₀ : ℂ) * z) := by
    intro z; push_cast; field_simp [hρ]
  rw [isPlaneWaveEigenpair_iff_reduced]
  constructor
  · rintro ⟨hu, hζ⟩
    have hu0 := hu 0; have hu1 := hu 1; have hu2 := hu 2
    simp only [Fin.sum_univ_three, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Complex.ofReal_zero, Complex.ofReal_one, mul_zero, mul_one,
      add_zero] at hu0 hu1 hu2 hζ
    refine ⟨?_, ?_, ?_⟩
    · ext i; fin_cases i
      · change (((M.planeWaveQ1 k).map Complex.ofReal -
            ω ^ 2 • M.planeWaveInertia2.map Complex.ofReal) *ᵥ ![vHat 0, ζHat]) 0 = 0
        simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.sub_apply, Matrix.map_apply,
          Matrix.smul_apply, smul_eq_mul, Fin.isValue, planeWaveQ1_apply, planeWaveInertia2_apply,
          Matrix.diagonal_apply, Matrix.cons_val_zero, Matrix.cons_val_one, ↓reduceIte,
          (by decide : (0 : Fin 2) ≠ 1), Complex.ofReal_zero, mul_zero, sub_zero]
        push_cast at hu0 ⊢; linear_combination hu0
      · change (((M.planeWaveQ1 k).map Complex.ofReal -
            ω ^ 2 • M.planeWaveInertia2.map Complex.ofReal) *ᵥ ![vHat 0, ζHat]) 1 = 0
        simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.sub_apply, Matrix.map_apply,
          Matrix.smul_apply, smul_eq_mul, Fin.isValue, planeWaveQ1_apply, planeWaveInertia2_apply,
          Matrix.diagonal_apply, Matrix.cons_val_zero, Matrix.cons_val_one, ↓reduceIte,
          (by decide : (1 : Fin 2) ≠ 0), Complex.ofReal_zero, mul_zero, sub_zero]
        push_cast at hζ ⊢; linear_combination hζ
    · rw [hshear, sub_eq_zero.mpr hu1, mul_zero]
    · rw [hshear, sub_eq_zero.mpr hu2, mul_zero]
  · rintro ⟨hq1, hs1, hs2⟩
    have hq1_0 := congrFun hq1 0; have hq1_1 := congrFun hq1 1
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.sub_apply, Matrix.map_apply,
      Matrix.smul_apply, smul_eq_mul, Fin.isValue, planeWaveQ1_apply, planeWaveInertia2_apply,
      Matrix.diagonal_apply, Matrix.cons_val_zero, Matrix.cons_val_one, ↓reduceIte,
      (by decide : (0 : Fin 2) ≠ 1), (by decide : (1 : Fin 2) ≠ 0), Complex.ofReal_zero,
      mul_zero, sub_zero, Pi.zero_apply] at hq1_0 hq1_1
    rw [hshear] at hs1 hs2
    have h1 : (k : ℂ) ^ 2 * (M.μe : ℂ) * vHat 1 - ω ^ 2 * (M.ρ₀ : ℂ) * vHat 1 = 0 :=
      (mul_eq_zero.mp hs1).resolve_left (inv_ne_zero hρ)
    have h2 : (k : ℂ) ^ 2 * (M.μe : ℂ) * vHat 2 - ω ^ 2 * (M.ρ₀ : ℂ) * vHat 2 = 0 :=
      (mul_eq_zero.mp hs2).resolve_left (inv_ne_zero hρ)
    refine ⟨fun r ↦ ?_, ?_⟩
    · fin_cases r
      · change (k : ℂ) ^ 2 * (M.μe : ℂ) * vHat 0 + (k : ℂ) ^ 2 * ((M.μe + M.lamE : ℝ) : ℂ) *
            ((∑ l : Fin 3, vHat l * (![1, 0, 0] l : ℂ)) * (![1, 0, 0] 0 : ℂ)) +
            (M.β : ℂ) * (k : ℂ) * ζHat * (![1, 0, 0] 0 : ℂ) = ω ^ 2 * (M.ρ₀ : ℂ) * vHat 0
        simp only [Fin.sum_univ_three, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val, mul_zero, mul_one, add_zero]
        push_cast at hq1_0 ⊢; linear_combination hq1_0
      · change (k : ℂ) ^ 2 * (M.μe : ℂ) * vHat 1 + (k : ℂ) ^ 2 * ((M.μe + M.lamE : ℝ) : ℂ) *
            ((∑ l : Fin 3, vHat l * (![1, 0, 0] l : ℂ)) * (![1, 0, 0] 1 : ℂ)) +
            (M.β : ℂ) * (k : ℂ) * ζHat * (![1, 0, 0] 1 : ℂ) = ω ^ 2 * (M.ρ₀ : ℂ) * vHat 1
        simp only [Fin.sum_univ_three, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val, mul_zero, mul_one, add_zero]
        linear_combination h1
      · change (k : ℂ) ^ 2 * (M.μe : ℂ) * vHat 2 + (k : ℂ) ^ 2 * ((M.μe + M.lamE : ℝ) : ℂ) *
            ((∑ l : Fin 3, vHat l * (![1, 0, 0] l : ℂ)) * (![1, 0, 0] 2 : ℂ)) +
            (M.β : ℂ) * (k : ℂ) * ζHat * (![1, 0, 0] 2 : ℂ) = ω ^ 2 * (M.ρ₀ : ℂ) * vHat 2
        simp only [Fin.sum_univ_three, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val, mul_zero, mul_one, add_zero]
        linear_combination h2
    · simp only [Fin.sum_univ_three, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Complex.ofReal_zero, Complex.ofReal_one, mul_zero, mul_one, add_zero]
      push_cast at hq1_1 ⊢; linear_combination hq1_1

/-- Equivalence of `[Q₁(k) - ω² Î₂] (v₀, ζ̂) = 0` with the symmetric eigenvalue problem
`[Q̃(k) - ω² I₂] (Î₂^{1/2} (v₀, ζ̂)) = 0`. -/
theorem MicroVoidsMedium.planeWave_syst1_iff_q1Tilde (M : MicroVoidsMedium)
    (k : ℝ) (ω : ℂ) (v₀ ζHat : ℂ) :
    (((M.planeWaveQ1 k).map Complex.ofReal -
        ω ^ 2 • M.planeWaveInertia2.map Complex.ofReal) *ᵥ ![v₀, ζHat] = 0) ↔
      (((M.planeWaveQ1Tilde k).map Complex.ofReal - ω ^ 2 • 1) *ᵥ
        (M.planeWaveInertia2Sqrt.map Complex.ofReal *ᵥ ![v₀, ζHat]) = 0) := by
  have hρ : 0 < √M.ρ₀ := Real.sqrt_pos.mpr M.hρ₀
  have hϰ : 0 < √M.ϰ := Real.sqrt_pos.mpr M.hϰ
  have hρC : (√M.ρ₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hρ.ne'
  have hϰC : (√M.ϰ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hϰ.ne'
  have hρsq : (√M.ρ₀ : ℂ) ^ 2 = (M.ρ₀ : ℂ) := by exact_mod_cast Real.sq_sqrt M.hρ₀.le
  have hϰsq : (√M.ϰ : ℂ) ^ 2 = (M.ϰ : ℂ) := by exact_mod_cast Real.sq_sqrt M.hϰ.le
  have hmul_sqrt : √(M.ρ₀ * M.ϰ) = √M.ρ₀ * √M.ϰ := Real.sqrt_mul M.hρ₀.le M.ϰ
  have hcomp0 : (((M.planeWaveQ1Tilde k).map Complex.ofReal - ω ^ 2 • 1) *ᵥ
      (M.planeWaveInertia2Sqrt.map Complex.ofReal *ᵥ ![v₀, ζHat])) 0 =
      (√M.ρ₀ : ℂ)⁻¹ * ((((M.planeWaveQ1 k).map Complex.ofReal -
        ω ^ 2 • M.planeWaveInertia2.map Complex.ofReal) *ᵥ ![v₀, ζHat]) 0) := by
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hmul_sqrt]
    field_simp [hρC, hϰC, Complex.ofReal_ne_zero.mpr M.hρ₀.ne']
    linear_combination ((M.lamE + 2 * M.μe : ℂ) * k ^ 2 * v₀ + M.β * k * ζHat -
      M.ρ₀ * ω ^ 2 * v₀) * hρsq
  have hcomp1 : (((M.planeWaveQ1Tilde k).map Complex.ofReal - ω ^ 2 • 1) *ᵥ
      (M.planeWaveInertia2Sqrt.map Complex.ofReal *ᵥ ![v₀, ζHat])) 1 =
      ((√M.ρ₀ : ℂ) * (√M.ϰ : ℂ))⁻¹ * ((((M.planeWaveQ1 k).map Complex.ofReal -
        ω ^ 2 • M.planeWaveInertia2.map Complex.ofReal) *ᵥ ![v₀, ζHat]) 1) := by
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hmul_sqrt]
    field_simp [hρC, hϰC, Complex.ofReal_ne_zero.mpr M.hρ₀.ne',
      Complex.ofReal_ne_zero.mpr M.hϰ.ne']
    linear_combination (M.β * k * v₀ * M.ϰ) * hρsq +
      ((M.α * k ^ 2 + M.ξ - M.ρ₀ * M.ϰ * ω ^ 2) * ζHat) *
        (by linear_combination (√M.ρ₀ : ℂ) ^ 2 * hϰsq + (M.ϰ : ℂ) * hρsq :
          (√M.ρ₀ : ℂ) ^ 2 * (√M.ϰ : ℂ) ^ 2 = M.ρ₀ * M.ϰ)
  constructor
  · intro h; ext i; fin_cases i
    · simpa [congrFun h 0] using hcomp0
    · simpa [congrFun h 1] using hcomp1
  · intro h; ext i; fin_cases i
    · have h0 := congrFun h 0; rw [hcomp0] at h0
      exact (mul_eq_zero.mp h0).resolve_left (inv_ne_zero hρC)
    · have h1 := congrFun h 1; rw [hcomp1] at h1
      exact (mul_eq_zero.mp h1).resolve_left (inv_ne_zero (mul_ne_zero hρC hϰC))

/-! ### Section 3.3: Proposition 3.1 — Sufficiency, Sharp Iff, and Boundary Counterexample -/

/-- A micro-voids medium admits real plane waves if for every unit direction `m ∈ ℝ³`, every
`k > 0`, and every nonzero amplitude `(uHat, ζHat) ≠ 0` solving `IsPlaneWaveEigenpair`, the
frequency `ω` is nonzero and real (`ω.im = 0 ∧ ω ≠ 0`). -/
def MicroVoidsMedium.AdmitsRealPlaneWaves (M : MicroVoidsMedium) : Prop :=
  ∀ (m : Fin 3 → ℝ), (∑ i : Fin 3, (m i) ^ 2 = 1) →
    ∀ {k : ℝ}, 0 < k → ∀ {ω : ℂ} {uHat : Fin 3 → ℂ} {ζHat : ℂ},
      (uHat, ζHat) ≠ 0 → M.IsPlaneWaveEigenpair m k ω uHat ζHat → ω.im = 0 ∧ ω ≠ 0

theorem MicroVoidsMedium.admitsRealPlaneWaves_def (M : MicroVoidsMedium) :
    M.AdmitsRealPlaneWaves ↔
      ∀ (m : Fin 3 → ℝ), (∑ i : Fin 3, (m i) ^ 2 = 1) →
        ∀ {k : ℝ}, 0 < k → ∀ {ω : ℂ} {uHat : Fin 3 → ℂ} {ζHat : ℂ},
          (uHat, ζHat) ≠ 0 → M.IsPlaneWaveEigenpair m k ω uHat ζHat → ω.im = 0 ∧ ω ≠ 0 := by rfl

private lemma im_eq_zero_and_ne_zero_of_sq_eq_pos {ω : ℂ} {r : ℝ} (hr : 0 < r)
    (hω : ω ^ 2 = (r : ℂ)) : ω.im = 0 ∧ ω ≠ 0 := by
  have hre : ω.re ^ 2 - ω.im ^ 2 = r := by simpa [sq, Complex.mul_re] using congrArg Complex.re hω
  have him : 2 * ω.re * ω.im = 0 := by
    have h' : ω.re * ω.im + ω.im * ω.re = 0 := by
      simpa [sq, Complex.mul_im] using congrArg Complex.im hω
    linarith
  have him0 : ω.im = 0 := by
    rcases mul_eq_zero.mp him with h2re | hi
    · have hre0 : ω.re = 0 := by linarith
      nlinarith [sq_nonneg ω.im]
    · exact hi
  refine ⟨him0, fun h0 ↦ ?_⟩
  rw [h0] at hω; norm_num at hω
  have : (0 : ℝ) = r := by exact_mod_cast hω
  linarith

private lemma sym2_pos_eigenvalue {a b c : ℝ} (ha : 0 < a) (hdet : 0 < a * c - b ^ 2)
    {ω : ℂ} {d : Fin 2 → ℂ} (hd : d ≠ 0)
    (heig : ((Matrix.of ![![a, b], ![b, c]]).map Complex.ofReal - ω ^ 2 • 1) *ᵥ d = 0) :
    ω.im = 0 ∧ ω ≠ 0 := by
  have h0 := congrFun heig 0; have h1 := congrFun heig 1
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.sub_apply, Matrix.map_apply,
    Matrix.of_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one, mul_zero,
    sub_zero, Pi.zero_apply, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
    Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0)] at h0 h1
  set nSq := (d 0).re ^ 2 + (d 0).im ^ 2 + (d 1).re ^ 2 + (d 1).im ^ 2
  set qVal := a * ((d 0).re ^ 2 + (d 0).im ^ 2) +
    2 * b * ((d 0).re * (d 1).re + (d 0).im * (d 1).im) + c * ((d 1).re ^ 2 + (d 1).im ^ 2)
  have hd_pos : 0 < nSq := by
    by_contra hle; push Not at hle; apply hd; ext i
    have hr0 : (d 0).re = 0 := sq_eq_zero_iff.mp (by
      linarith [sq_nonneg (d 0).re, sq_nonneg (d 0).im, sq_nonneg (d 1).re, sq_nonneg (d 1).im])
    have hi0 : (d 0).im = 0 := sq_eq_zero_iff.mp (by
      linarith [sq_nonneg (d 0).re, sq_nonneg (d 0).im, sq_nonneg (d 1).re, sq_nonneg (d 1).im])
    have hr1 : (d 1).re = 0 := sq_eq_zero_iff.mp (by
      linarith [sq_nonneg (d 0).re, sq_nonneg (d 0).im, sq_nonneg (d 1).re, sq_nonneg (d 1).im])
    have hi1 : (d 1).im = 0 := sq_eq_zero_iff.mp (by
      linarith [sq_nonneg (d 0).re, sq_nonneg (d 0).im, sq_nonneg (d 1).re, sq_nonneg (d 1).im])
    fin_cases i <;> exact Complex.ext (by simp [hr0, hr1]) (by simp [hi0, hi1])
  have hquad_pos : 0 < qVal := by
    have hId : a * qVal = (a * (d 0).re + b * (d 1).re) ^ 2 + (a * (d 0).im + b * (d 1).im) ^ 2 +
        (a * c - b ^ 2) * ((d 1).re ^ 2 + (d 1).im ^ 2) := by simp only [qVal]; ring
    by_contra hle; push Not at hle
    have hp : a * qVal ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ha.le hle
    rw [hId] at hp
    have hd1_nn : 0 ≤ (d 1).re ^ 2 + (d 1).im ^ 2 := by positivity
    have hd1_le : (a * c - b ^ 2) * ((d 1).re ^ 2 + (d 1).im ^ 2) ≤ 0 := by
      linarith [sq_nonneg (a * (d 0).re + b * (d 1).re), sq_nonneg (a * (d 0).im + b * (d 1).im)]
    have hd1_zero : (d 1).re ^ 2 + (d 1).im ^ 2 = 0 :=
      le_antisymm (nonpos_of_mul_nonpos_right hd1_le hdet) hd1_nn
    have hr1 : (d 1).re = 0 :=
      sq_eq_zero_iff.mp (by linarith [sq_nonneg (d 1).re, sq_nonneg (d 1).im])
    have hi1 : (d 1).im = 0 :=
      sq_eq_zero_iff.mp (by linarith [sq_nonneg (d 1).re, sq_nonneg (d 1).im])
    rw [hr1, hi1] at hp
    have har0 : a * (d 0).re = 0 := sq_eq_zero_iff.mp (by
      linarith [sq_nonneg (a * (d 0).re + b * 0), sq_nonneg (a * (d 0).im + b * 0)])
    have hai0 : a * (d 0).im = 0 := sq_eq_zero_iff.mp (by
      linarith [sq_nonneg (a * (d 0).re + b * 0), sq_nonneg (a * (d 0).im + b * 0)])
    have hr0 := (mul_eq_zero.mp har0).resolve_left ha.ne'
    have hi0 := (mul_eq_zero.mp hai0).resolve_left ha.ne'
    have hn0 : nSq = 0 := by simp [nSq, hr0, hi0, hr1, hi1]
    linarith
  have hconj_self : ∀ z : ℂ, conj z * z = ((z.re ^ 2 + z.im ^ 2 : ℝ) : ℂ) := fun z ↦
    Complex.ext
      (by simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.ofReal_re]; ring)
      (by simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.ofReal_im]; ring)
  have hconj_sym : conj (d 0) * d 1 + conj (d 1) * d 0 =
      ((2 * ((d 0).re * (d 1).re + (d 0).im * (d 1).im) : ℝ) : ℂ) :=
    Complex.ext (by simp; ring) (by simp; ring)
  have hcomb : (qVal : ℂ) - ω ^ 2 * (nSq : ℂ) = 0 := by
    have hc : ((a : ℂ) - ω ^ 2) * (conj (d 0) * d 0) +
        (b : ℂ) * (conj (d 0) * d 1 + conj (d 1) * d 0) +
        ((c : ℂ) - ω ^ 2) * (conj (d 1) * d 1) = 0 := by
      linear_combination conj (d 0) * h0 + conj (d 1) * h1
    rw [hconj_self, hconj_self, hconj_sym] at hc
    simp only [qVal, nSq]; push_cast at hc ⊢; linear_combination hc
  have hnC : (nSq : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hd_pos.ne'
  have hω2 : ω ^ 2 = ((qVal / nSq : ℝ) : ℂ) := by
    apply mul_right_cancel₀ hnC; push_cast; rw [div_mul_cancel₀ _ hnC]
    exact (sub_eq_zero.mp hcomb).symm
  exact im_eq_zero_and_ne_zero_of_sq_eq_pos (div_pos hquad_pos hd_pos) hω2

private lemma sym2_pos_def_of_pos_eigenvalues {a b c : ℝ}
    (heig : ∀ {lam : ℝ} {d : Fin 2 → ℝ}, d ≠ 0 →
      Matrix.of ![![a, b], ![b, c]] *ᵥ d = lam • d → 0 < lam) :
    0 < a ∧ 0 < a * c - b ^ 2 := by
  by_cases hb : b = 0
  · have ha : 0 < a := heig (d := ![1, 0]) (fun h0 ↦ by simpa using congrFun h0 0)
      (by ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hb])
    have hc : 0 < c := heig (d := ![0, 1]) (fun h0 ↦ by simpa using congrFun h0 1)
      (by ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hb])
    exact ⟨ha, by rw [hb]; nlinarith⟩
  · set disc := (a - c) ^ 2 + 4 * b ^ 2
    have hsq : √disc ^ 2 = disc := Real.sq_sqrt (by positivity)
    set lam1 := (a + c - √disc) / 2
    set lam2 := (a + c + √disc) / 2
    have hchar : ∀ lam : ℝ, (lam - a) * (lam - c) = b ^ 2 →
        Matrix.of ![![a, b], ![b, c]] *ᵥ ![b, lam - a] = lam • ![b, lam - a] := by
      intro lam hr; ext i; fin_cases i
      · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
      · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; linear_combination -hr
    have hd_ne : ∀ x : ℝ, (![b, x] : Fin 2 → ℝ) ≠ 0 := fun x h0 ↦ hb (by simpa using congrFun h0 0)
    have h1 : 0 < lam1 := heig (hd_ne _) (hchar lam1 (by
      have hId : (lam1 - a) * (lam1 - c) - b ^ 2 = (√disc ^ 2 - disc) / 4 := by
        simp only [lam1, disc]; ring
      linarith [hsq, hId]))
    have h2 : 0 < lam2 := heig (hd_ne _) (hchar lam2 (by
      have hId : (lam2 - a) * (lam2 - c) - b ^ 2 = (√disc ^ 2 - disc) / 4 := by
        simp only [lam2, disc]; ring
      linarith [hsq, hId]))
    have hdet : a * c - b ^ 2 = lam1 * lam2 := by
      have hId : lam1 * lam2 - (a * c - b ^ 2) = -(√disc ^ 2 - disc) / 4 := by
        simp only [lam1, lam2, disc]; ring
      linarith [hsq, hId]
    have hdet_pos : 0 < a * c - b ^ 2 := hdet ▸ mul_pos h1 h2
    have hsum : a + c = lam1 + lam2 := by simp only [lam1, lam2]; ring
    have hac : 0 < a * c := by linarith [sq_nonneg b]
    have ha : 0 < a := by
      by_contra hle; push Not at hle
      have hc : 0 < c := by linarith
      nlinarith
    exact ⟨ha, hdet_pos⟩

/-- Sharp necessary and sufficient characterization of real plane-wave propagation in the linear
isotropic micro-voids model. -/
theorem MicroVoidsMedium.admitsRealPlaneWaves_iff (M : MicroVoidsMedium) :
    M.AdmitsRealPlaneWaves ↔
      0 < M.μe ∧ 0 < M.lamE + 2 * M.μe ∧ 0 ≤ M.α ∧
        M.β ^ 2 ≤ (M.lamE + 2 * M.μe) * M.ξ ∧
        (0 < M.α ∨ M.β ^ 2 < (M.lamE + 2 * M.μe) * M.ξ) := by
  rw [admitsRealPlaneWaves_def]
  have hdet_id : ∀ k : ℝ, ((M.lamE + 2 * M.μe) * k ^ 2 / M.ρ₀) *
      ((M.α * k ^ 2 + M.ξ) / (M.ρ₀ * M.ϰ)) - (M.β * k / (M.ρ₀ * √M.ϰ)) ^ 2 =
      k ^ 2 * ((M.lamE + 2 * M.μe) * M.α * k ^ 2 +
        ((M.lamE + 2 * M.μe) * M.ξ - M.β ^ 2)) / (M.ρ₀ ^ 2 * M.ϰ) := by
    intro k
    have hϰsq : √M.ϰ ^ 2 = M.ϰ := Real.sq_sqrt M.hϰ.le
    rw [div_pow, mul_pow, mul_pow, hϰsq]
    field_simp [M.hρ₀.ne', M.hϰ.ne']; ring
  constructor
  · intro h
    have he1 : ∑ i : Fin 3, ((![1, 0, 0] : Fin 3 → ℝ) i) ^ 2 = 1 := by simp [Fin.sum_univ_three]
    have hμ : 0 < M.μe := by
      by_contra hle; push Not at hle
      have hc_nn : 0 ≤ -(M.μe / M.ρ₀) :=
        neg_nonneg.mpr (div_nonpos_of_nonpos_of_nonneg hle M.hρ₀.le)
      set ω : ℂ := Complex.I * (√(-(M.μe / M.ρ₀)) : ℂ)
      have hω2 : ω ^ 2 = ((M.μe * 1 ^ 2 / M.ρ₀ : ℝ) : ℂ) := by
        simp only [ω, mul_pow, Complex.I_sq, ← Complex.ofReal_pow, Real.sq_sqrt hc_nn]
        push_cast; ring
      have heig : M.IsPlaneWaveEigenpair ![1, 0, 0] 1 ω ![0, 1, 0] 0 := by
        rw [isPlaneWaveEigenpair_e1_iff_split]
        refine ⟨?_, by rw [hω2]; ring, by simp⟩
        rw [show (![(![0, 1, 0] : Fin 3 → ℂ) 0, 0] : Fin 2 → ℂ) = 0 from by
          ext i; fin_cases i <;> simp, Matrix.mulVec_zero]
      have hne : ((![0, 1, 0] : Fin 3 → ℂ), (0 : ℂ)) ≠ 0 := fun h0 ↦ by
        simpa using congrFun (congrArg Prod.fst h0) 1
      obtain ⟨him, hne0⟩ := h ![1, 0, 0] he1 one_pos hne heig
      have hs0 : √(-(M.μe / M.ρ₀)) = 0 := by simpa [ω] using him
      exact hne0 (by simp [ω, hs0])
    have hQpos : ∀ {k : ℝ}, 0 < k → 0 < (M.lamE + 2 * M.μe) * k ^ 2 / M.ρ₀ ∧
        0 < ((M.lamE + 2 * M.μe) * k ^ 2 / M.ρ₀) * ((M.α * k ^ 2 + M.ξ) / (M.ρ₀ * M.ϰ)) -
          (M.β * k / (M.ρ₀ * √M.ϰ)) ^ 2 := by
      intro k hk
      apply sym2_pos_def_of_pos_eigenvalues
      intro lam d hd hAd
      by_contra hle; push Not at hle
      set ω : ℂ := Complex.I * (√(-lam) : ℂ)
      have hω2 : ω ^ 2 = (lam : ℂ) := by
        simp only [ω, mul_pow, Complex.I_sq, ← Complex.ofReal_pow,
          Real.sq_sqrt (neg_nonneg.mpr hle)]
        push_cast; ring
      set w : Fin 2 → ℝ := M.planeWaveInertia2InvSqrt *ᵥ d
      have hρpos : 0 < √M.ρ₀ := Real.sqrt_pos.mpr M.hρ₀
      have hρϰpos : 0 < √(M.ρ₀ * M.ϰ) := Real.sqrt_pos.mpr (mul_pos M.hρ₀ M.hϰ)
      have hSw_real : M.planeWaveInertia2Sqrt *ᵥ w = d := by
        ext i; fin_cases i <;>
          simp [w, Matrix.mulVec, dotProduct, Fin.sum_univ_two, mul_inv_cancel_left₀ hρpos.ne',
            mul_inv_cancel_left₀ hρϰpos.ne']
      have hw_ne : w ≠ 0 := fun hw0 ↦ hd (by rw [← hSw_real, hw0, Matrix.mulVec_zero])
      have hSw : M.planeWaveInertia2Sqrt.map Complex.ofReal *ᵥ ![(w 0 : ℂ), (w 1 : ℂ)] =
          fun i ↦ (d i : ℂ) := by
        ext i; fin_cases i
        · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using
            congrArg Complex.ofReal (congrFun hSw_real 0)
        · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using
            congrArg Complex.ofReal (congrFun hSw_real 1)
      have hqtilde : ((M.planeWaveQ1Tilde k).map Complex.ofReal - ω ^ 2 • 1) *ᵥ
          (M.planeWaveInertia2Sqrt.map Complex.ofReal *ᵥ ![(w 0 : ℂ), (w 1 : ℂ)]) = 0 := by
        rw [hSw, hω2]
        have hAd0 := congrFun hAd 0; have hAd1 := congrFun hAd 1
        simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply, Fin.isValue,
          Matrix.cons_val_zero, Matrix.cons_val_one] at hAd0 hAd1
        ext i; fin_cases i
        · change (((M.planeWaveQ1Tilde k).map Complex.ofReal - (lam : ℂ) • 1) *ᵥ
              fun j ↦ (d j : ℂ)) 0 = 0
          simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.sub_apply,
            Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one,
            mul_zero, sub_zero, Fin.isValue, planeWaveQ1Tilde_apply,
            Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1)]
          have hC : (((M.lamE + 2 * M.μe) * k ^ 2 / M.ρ₀ : ℝ) : ℂ) * d 0 +
              ((M.β * k / (M.ρ₀ * √M.ϰ) : ℝ) : ℂ) * d 1 = (lam : ℂ) * d 0 := by exact_mod_cast hAd0
          push_cast at hC ⊢; linear_combination hC
        · change (((M.planeWaveQ1Tilde k).map Complex.ofReal - (lam : ℂ) • 1) *ᵥ
              fun j ↦ (d j : ℂ)) 1 = 0
          simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.sub_apply,
            Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one,
            mul_zero, sub_zero, Fin.isValue, planeWaveQ1Tilde_apply,
            Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0)]
          have hC : ((M.β * k / (M.ρ₀ * √M.ϰ) : ℝ) : ℂ) * d 0 +
              (((M.α * k ^ 2 + M.ξ) / (M.ρ₀ * M.ϰ) : ℝ) : ℂ) * d 1 = (lam : ℂ) * d 1 := by
            exact_mod_cast hAd1
          push_cast at hC ⊢; linear_combination hC
      have heig_sys : M.IsPlaneWaveEigenpair ![1, 0, 0] k ω ![(w 0 : ℂ), 0, 0] (w 1 : ℂ) := by
        rw [isPlaneWaveEigenpair_e1_iff_split]
        exact ⟨(M.planeWave_syst1_iff_q1Tilde k ω (w 0 : ℂ) (w 1 : ℂ)).mpr hqtilde,
          by simp, by simp⟩
      have hamp_ne : ((![(w 0 : ℂ), 0, 0] : Fin 3 → ℂ), (w 1 : ℂ)) ≠ 0 := by
        intro h0; apply hw_ne; ext i; fin_cases i
        · exact Complex.ofReal_eq_zero.mp (congrFun (congrArg Prod.fst h0) 0)
        · exact Complex.ofReal_eq_zero.mp (congrArg Prod.snd h0)
      obtain ⟨him, hne0⟩ := h ![1, 0, 0] he1 hk hamp_ne heig_sys
      have hs0 : √(-lam) = 0 := by simpa [ω] using him
      exact hne0 (by simp [ω, hs0])
    have hlam2μ : 0 < M.lamE + 2 * M.μe := by
      have h1 := mul_pos (hQpos one_pos).1 M.hρ₀
      rw [div_mul_cancel₀ _ M.hρ₀.ne'] at h1; linarith
    have hpoly : ∀ {k : ℝ}, 0 < k →
        0 < (M.lamE + 2 * M.μe) * M.α * k ^ 2 + ((M.lamE + 2 * M.μe) * M.ξ - M.β ^ 2) := by
      intro k hk
      have hdet := (hQpos hk).2; rw [hdet_id k] at hdet
      have hfac : 0 < M.ρ₀ ^ 2 * M.ϰ := by have := M.hρ₀; have := M.hϰ; positivity
      have hnum := mul_pos hdet hfac
      rw [div_mul_cancel₀ _ hfac.ne'] at hnum
      exact pos_of_mul_pos_right hnum (sq_nonneg k)
    have hα : 0 ≤ M.α := by
      by_contra hneg; push Not at hneg
      set P := (M.lamE + 2 * M.μe) * (-M.α)
      have hP : 0 < P := mul_pos hlam2μ (neg_pos.mpr hneg)
      set Q := |(M.lamE + 2 * M.μe) * M.ξ - M.β ^ 2| + 1
      have hQ_pos : 0 < Q := by positivity
      have hk : 0 < √(Q / P) := Real.sqrt_pos.mpr (div_pos hQ_pos hP)
      have hp := hpoly hk
      rw [Real.sq_sqrt (div_pos hQ_pos hP).le] at hp
      have heval : (M.lamE + 2 * M.μe) * M.α * (Q / P) = -Q := by
        simp only [P]; field_simp [hlam2μ.ne', hneg.ne]
      linarith [heval, le_abs_self ((M.lamE + 2 * M.μe) * M.ξ - M.β ^ 2)]
    have hdet_le : M.β ^ 2 ≤ (M.lamE + 2 * M.μe) * M.ξ := by
      by_contra hgt; push Not at hgt
      by_cases hα0 : M.α = 0
      · have hp := hpoly one_pos; rw [hα0] at hp; linarith
      · have hα_pos : 0 < M.α := lt_of_le_of_ne hα (Ne.symm hα0)
        set P := (M.lamE + 2 * M.μe) * M.α
        have hP : 0 < P := mul_pos hlam2μ hα_pos
        set D := M.β ^ 2 - (M.lamE + 2 * M.μe) * M.ξ
        have hD : 0 < D := sub_pos.mpr hgt
        have hk : 0 < √(D / (2 * P)) := Real.sqrt_pos.mpr (div_pos hD (by positivity))
        have hp := hpoly hk
        rw [Real.sq_sqrt (div_pos hD (by positivity)).le] at hp
        have heval : (M.lamE + 2 * M.μe) * M.α * (D / (2 * P)) = D / 2 := by
          simp only [P]; field_simp [hP.ne']
        simp only [D] at hp heval; linarith
    have hor : 0 < M.α ∨ M.β ^ 2 < (M.lamE + 2 * M.μe) * M.ξ := by
      by_contra hnor; push Not at hnor
      have hα0 : M.α = 0 := le_antisymm hnor.1 hα
      have hdet0 : (M.lamE + 2 * M.μe) * M.ξ = M.β ^ 2 := le_antisymm hnor.2 hdet_le
      have hp := hpoly one_pos; rw [hα0, hdet0] at hp; norm_num at hp
    exact ⟨hμ, hlam2μ, hα, hdet_le, hor⟩
  · rintro ⟨hμ, hlam2μ, hα, hdet_le, hor⟩ m hm k hk ω uHat ζHat hne heig
    obtain ⟨Q, hQ1, hQ2, hQm⟩ := exists_orthogonal_mulVec_eq_e1 hm
    set vHat := Q.map Complex.ofReal *ᵥ uHat
    have hv_eig : M.IsPlaneWaveEigenpair ![1, 0, 0] k ω vHat ζHat := by
      rw [← hQm]; exact (M.isPlaneWaveEigenpair_orthogonal_iff hQ1 hQ2 m k ω uHat ζHat).mpr heig
    obtain ⟨hq1, hs1, hs2⟩ := (M.isPlaneWaveEigenpair_e1_iff_split k ω vHat ζHat).mp hv_eig
    by_cases hs : vHat 1 ≠ 0 ∨ vHat 2 ≠ 0
    · have hω2 : ω ^ 2 = ((M.μe * k ^ 2 / M.ρ₀ : ℝ) : ℂ) := by
        rcases hs with h1 | h2
        · exact (sub_eq_zero.mp ((mul_eq_zero.mp hs1).resolve_right h1)).symm
        · exact (sub_eq_zero.mp ((mul_eq_zero.mp hs2).resolve_right h2)).symm
      exact im_eq_zero_and_ne_zero_of_sq_eq_pos (by have := M.hρ₀; positivity) hω2
    · push Not at hs
      have hv0_ne : (![vHat 0, ζHat] : Fin 2 → ℂ) ≠ 0 := by
        intro h0; apply hne
        have hv0 : vHat 0 = 0 := by simpa using congrFun h0 0
        have hζ0 : ζHat = 0 := by simpa using congrFun h0 1
        have hvHat0 : vHat = 0 := by ext i; fin_cases i <;> simp [hv0, hs.1, hs.2]
        have huHat0 : uHat = 0 := by
          have hQC2 : (Q.map Complex.ofReal)ᵀ * Q.map Complex.ofReal = 1 := by
            rw [← map_ofReal_transpose, ← map_ofReal_mul, hQ2, map_ofReal_one]
          calc uHat = ((Q.map Complex.ofReal)ᵀ * Q.map Complex.ofReal) *ᵥ uHat := by
                rw [hQC2, Matrix.one_mulVec]
            _ = (Q.map Complex.ofReal)ᵀ *ᵥ vHat := (Matrix.mulVec_mulVec _ _ _).symm
            _ = 0 := by rw [hvHat0, Matrix.mulVec_zero]
        exact Prod.ext huHat0 hζ0
      set d := M.planeWaveInertia2Sqrt.map Complex.ofReal *ᵥ ![vHat 0, ζHat]
      have hd_ne : d ≠ 0 := by
        intro hd0; apply hv0_ne
        have hρpos : 0 < √M.ρ₀ := Real.sqrt_pos.mpr M.hρ₀
        have hρϰpos : 0 < √(M.ρ₀ * M.ϰ) := Real.sqrt_pos.mpr (mul_pos M.hρ₀ M.hϰ)
        have hinv : M.planeWaveInertia2InvSqrt.map Complex.ofReal *ᵥ d = ![vHat 0, ζHat] := by
          ext i; fin_cases i <;>
            simp [d, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
              inv_mul_cancel_left₀ (Complex.ofReal_ne_zero.mpr hρpos.ne'),
              inv_mul_cancel_left₀ (Complex.ofReal_ne_zero.mpr hρϰpos.ne')]
        rw [← hinv, hd0, Matrix.mulVec_zero]
      have hqtilde := (M.planeWave_syst1_iff_q1Tilde k ω (vHat 0) ζHat).mp hq1
      rw [planeWaveQ1Tilde_def] at hqtilde
      have ha : 0 < (M.lamE + 2 * M.μe) * k ^ 2 / M.ρ₀ := by have := M.hρ₀; positivity
      have hdet : 0 < ((M.lamE + 2 * M.μe) * k ^ 2 / M.ρ₀) *
          ((M.α * k ^ 2 + M.ξ) / (M.ρ₀ * M.ϰ)) - (M.β * k / (M.ρ₀ * √M.ϰ)) ^ 2 := by
        rw [hdet_id k]
        have hnum_pos : 0 < (M.lamE + 2 * M.μe) * M.α * k ^ 2 +
            ((M.lamE + 2 * M.μe) * M.ξ - M.β ^ 2) := by
          rcases hor with hα_pos | hdet_lt
          · linarith [show 0 < (M.lamE + 2 * M.μe) * M.α * k ^ 2 by positivity]
          · linarith [show 0 ≤ (M.lamE + 2 * M.μe) * M.α * k ^ 2 by positivity]
        have := M.hρ₀; have := M.hϰ; positivity
      exact sym2_pos_eigenvalue ha hdet hd_ne hqtilde

/-- Sufficiency of strict wave admissibility (`IsWaveAdmissible`) for real plane-wave
propagation. -/
theorem MicroVoidsMedium.admitsRealPlaneWaves_of_isWaveAdmissible {M : MicroVoidsMedium}
    (h : M.IsWaveAdmissible) : M.AdmitsRealPlaneWaves := by
  rw [isWaveAdmissible_iff] at h
  exact M.admitsRealPlaneWaves_iff.mpr ⟨h.1, h.2.1, h.2.2.1.le, h.2.2.2.le, Or.inl h.2.2.1⟩

/-- Relaxed micromorphic medium witnessing the boundary `(λ_e + 2 μ_e) ξ = β²` with `a₂ > 0`. -/
def boundaryPlaneWaveRelaxed : RelaxedMicromorphicMedium :=
  { ρ₀ := 1, η := 1 / 3, τc := 1, Lc := 1, μe := 1, lamE := 0, μmicro := 0, lamMicro := -4 / 9,
    a₁ := 1, a₂ := 1 / 2, a₃ := 1, hρ₀ := by norm_num, hη := by norm_num, hτc := by norm_num,
    hLc := by norm_num }

/-- Boundary micro-voids medium (`ρ₀ = 1, ϰ = 1, μ_e = 1, λ_e = 0, α = 1, ξ = 2, β = -2`) obtained
from `boundaryPlaneWaveRelaxed.toMicroVoids`. -/
def boundaryPlaneWaveMedium : MicroVoidsMedium := boundaryPlaneWaveRelaxed.toMicroVoids
theorem boundaryPlaneWaveMedium_def :
    boundaryPlaneWaveMedium = boundaryPlaneWaveRelaxed.toMicroVoids := by rfl

/-- Boundary counterexample: `boundaryPlaneWaveMedium` arises from a relaxed micromorphic medium
with `a₂ > 0` (`α = 1 > 0`) and admits real plane waves in every direction for all `k > 0`, yet
violates strict `IsWaveAdmissible` because `(λ_e + 2 μ_e) ξ = 4 = β²`. -/
theorem not_isWaveAdmissible_of_admitsRealPlaneWaves_counterexample :
    0 < boundaryPlaneWaveRelaxed.a₂ ∧
      boundaryPlaneWaveMedium.AdmitsRealPlaneWaves ∧
      ¬ boundaryPlaneWaveMedium.IsWaveAdmissible := by
  refine ⟨by norm_num [boundaryPlaneWaveRelaxed], ?_, ?_⟩
  · rw [MicroVoidsMedium.admitsRealPlaneWaves_iff]
    norm_num [boundaryPlaneWaveMedium_def, boundaryPlaneWaveRelaxed]
  · rw [MicroVoidsMedium.isWaveAdmissible_iff]
    norm_num [boundaryPlaneWaveMedium_def, boundaryPlaneWaveRelaxed]

/-! ### Section 3.4: Relaxed-Micromorphic Reformulation and Strong Ellipticity Equivalence -/

/-- Reformulation of `IsWaveAdmissible` in terms of relaxed micromorphic constitutive parameters
and bulk moduli `κ_e` and `κ_micro`. -/
theorem RelaxedMicromorphicMedium.toMicroVoids_isWaveAdmissible_iff
    (R : RelaxedMicromorphicMedium) :
    R.toMicroVoids.IsWaveAdmissible ↔
      0 < R.μe ∧ 0 < R.lamE + 2 * R.μe ∧ 0 < R.a₂ ∧
        R.elasticBulkModulus ^ 2 <
          (R.lamE + 2 * R.μe) * (R.elasticBulkModulus + R.microBulkModulus) := by
  rw [MicroVoidsMedium.isWaveAdmissible_iff]
  obtain ⟨hβ, hξ⟩ := R.toMicroVoids_β_ξ_bulk
  rw [hβ, hξ]; simp only [toMicroVoids_μe, toMicroVoids_lamE]
  exact ⟨fun ⟨hμ, hlam, hα, hdet⟩ ↦ ⟨hμ, hlam, (R.toMicroVoids_α_pos_iff hμ).mp hα, by nlinarith⟩,
    fun ⟨hμ, hlam, ha₂, hdet⟩ ↦ ⟨hμ, hlam, (R.toMicroVoids_α_pos_iff hμ).mpr ha₂, by nlinarith⟩⟩

/-- Strict wave admissibility of `R.toMicroVoids` implies `κ_e + κ_micro > 0`. -/
theorem RelaxedMicromorphicMedium.elasticBulkModulus_add_microBulkModulus_pos
    {R : RelaxedMicromorphicMedium} (h : R.toMicroVoids.IsWaveAdmissible) :
    0 < R.elasticBulkModulus + R.microBulkModulus := by
  obtain ⟨_, hlam, _, hdet⟩ := R.toMicroVoids_isWaveAdmissible_iff.mp h
  exact (mul_pos_iff_of_pos_left hlam).mp (lt_of_le_of_lt (sq_nonneg _) hdet)

/-- Real plane-wave admissibility in the micro-voids reduction does not require `μ_micro > 0` or
`μ_e + μ_micro > 0`. -/
theorem exists_relaxed_waveAdmissible_neg_microShear :
    ∃ R : RelaxedMicromorphicMedium,
      R.toMicroVoids.IsWaveAdmissible ∧ R.μmicro < 0 ∧ R.μe + R.μmicro < 0 := by
  let R : RelaxedMicromorphicMedium :=
    { ρ₀ := 1, η := 1, τc := 1, Lc := 1, μe := 1, lamE := 0, μmicro := -2, lamMicro := 3,
      a₁ := 1, a₂ := 1, a₃ := 1, hρ₀ := by norm_num, hη := by norm_num, hτc := by norm_num,
      hLc := by norm_num }
  refine ⟨R, ?_, by norm_num [R], by norm_num [R]⟩
  rw [MicroVoidsMedium.isWaveAdmissible_iff]; norm_num [R]

/-- Quadratic strain-void energy form `W(X, c, b)` of an isotropic material with micro-voids. -/
def MicroVoidsMedium.voidQuadraticForm (M : MicroVoidsMedium) (X : Matrix (Fin 3) (Fin 3) ℝ)
    (c : ℝ) (b : Fin 3 → ℝ) : ℝ :=
  M.μe * ‖infinitesimalStrain X‖ ^ 2 + (M.lamE / 2) * X.trace ^ 2 + (M.ξ / 2) * c ^ 2 +
    (M.α / 2) * (∑ i : Fin 3, (b i) ^ 2) + M.β * X.trace * c

theorem MicroVoidsMedium.voidQuadraticForm_def (M : MicroVoidsMedium)
    (X : Matrix (Fin 3) (Fin 3) ℝ) (c : ℝ) (b : Fin 3 → ℝ) :
    M.voidQuadraticForm X c b =
      M.μe * ‖infinitesimalStrain X‖ ^ 2 + (M.lamE / 2) * X.trace ^ 2 + (M.ξ / 2) * c ^ 2 +
        (M.α / 2) * (∑ i : Fin 3, (b i) ^ 2) + M.β * X.trace * c := by rfl

/-- Chiriţă–Ghiba strong ellipticity of the coupled micro-voids PDE system on rank-one strains. -/
def MicroVoidsMedium.IsStronglyElliptic (M : MicroVoidsMedium) : Prop :=
  ∀ (m η b : Fin 3 → ℝ) (c : ℝ),
    m ≠ 0 → (η ≠ 0 ∨ c ≠ 0 ∨ b ≠ 0) → 0 < M.voidQuadraticForm (Matrix.vecMulVec m η) c b

@[simp] theorem MicroVoidsMedium.isStronglyElliptic_iff (M : MicroVoidsMedium) :
    M.IsStronglyElliptic ↔
      ∀ (m η b : Fin 3 → ℝ) (c : ℝ),
        m ≠ 0 → (η ≠ 0 ∨ c ≠ 0 ∨ b ≠ 0) → 0 < M.voidQuadraticForm (Matrix.vecMulVec m η) c b :=
  by rfl

/-- Equivalence between Chiriţă–Ghiba strong ellipticity and `IsWaveAdmissible`. -/
theorem MicroVoidsMedium.isStronglyElliptic_iff_isWaveAdmissible (M : MicroVoidsMedium) :
    M.IsStronglyElliptic ↔ M.IsWaveAdmissible := by
  rw [isStronglyElliptic_iff, isWaveAdmissible_iff]
  have hEval : ∀ (m η b : Fin 3 → ℝ) (c : ℝ),
      M.voidQuadraticForm (Matrix.vecMulVec m η) c b =
        (M.μe / 2) * ((∑ i : Fin 3, (m i) ^ 2) * (∑ i : Fin 3, (η i) ^ 2) -
          (∑ i : Fin 3, m i * η i) ^ 2) +
        (1 / 2 : ℝ) * ((M.lamE + 2 * M.μe) * (∑ i : Fin 3, m i * η i) ^ 2 +
          2 * M.β * (∑ i : Fin 3, m i * η i) * c + M.ξ * c ^ 2) +
        (M.α / 2) * (∑ i : Fin 3, (b i) ^ 2) := by
    intro m η b c
    rw [voidQuadraticForm_def, ← real_inner_self_eq_norm_sq, frobenius_real_inner_eq_sum_mul]
    simp [Fin.sum_univ_three, Matrix.vecMulVec_apply, dotProduct]; ring
  constructor
  · intro hSE
    have hm0 : (![1, 0, 0] : Fin 3 → ℝ) ≠ 0 := fun h ↦ by simpa using congrFun h 0
    have hμ : 0 < M.μe := by
      have h1 := hSE ![1, 0, 0] ![0, 1, 0] 0 0 hm0 (Or.inl fun h ↦ by simpa using congrFun h 1)
      rw [hEval] at h1; simp [Fin.sum_univ_three] at h1; linarith
    have hlam : 0 < M.lamE + 2 * M.μe := by
      have h1 := hSE ![1, 0, 0] ![1, 0, 0] 0 0 hm0 (Or.inl hm0)
      rw [hEval] at h1; simp [Fin.sum_univ_three] at h1; linarith
    have hα : 0 < M.α := by
      have h1 := hSE ![1, 0, 0] 0 ![1, 0, 0] 0 hm0 (Or.inr (Or.inr hm0))
      rw [hEval] at h1; simp [Fin.sum_univ_three] at h1; linarith
    have hdet : M.β ^ 2 < (M.lamE + 2 * M.μe) * M.ξ := by
      have h1 := hSE ![1, 0, 0] ![-M.β, 0, 0] 0 (M.lamE + 2 * M.μe) hm0 (Or.inr (Or.inl hlam.ne'))
      rw [hEval] at h1
      simp only [Fin.sum_univ_three, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, mul_zero, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, Pi.zero_apply, one_pow, one_mul, mul_neg, neg_sq] at h1
      have h2 : 0 < (M.lamE + 2 * M.μe) * ((M.lamE + 2 * M.μe) * M.ξ - M.β ^ 2) := by linarith
      linarith [(mul_pos_iff_of_pos_left hlam).mp h2]
    exact ⟨hμ, hlam, hα, hdet⟩
  · rintro ⟨hμ, hlam, hα, hdet⟩ m η b c hm hnz
    rw [hEval]
    set mSq := ∑ i : Fin 3, (m i) ^ 2
    set ηSq := ∑ i : Fin 3, (η i) ^ 2
    set bSq := ∑ i : Fin 3, (b i) ^ 2
    set s := ∑ i : Fin 3, m i * η i
    have hm_pos : 0 < mSq := vec3_sq_sum_pos hm
    have hlagrange : mSq * ηSq - s ^ 2 = (m 0 * η 1 - m 1 * η 0) ^ 2 +
        (m 0 * η 2 - m 2 * η 0) ^ 2 + (m 1 * η 2 - m 2 * η 1) ^ 2 := by
      simp only [mSq, ηSq, s, Fin.sum_univ_three]; ring
    have hp1 : 0 ≤ (M.μe / 2) * (mSq * ηSq - s ^ 2) := by rw [hlagrange]; positivity
    have hdiff : 0 < (M.lamE + 2 * M.μe) * M.ξ - M.β ^ 2 := sub_pos.mpr hdet
    have hcomp : (M.lamE + 2 * M.μe) * ((M.lamE + 2 * M.μe) * s ^ 2 + 2 * M.β * s * c +
        M.ξ * c ^ 2) = ((M.lamE + 2 * M.μe) * s + M.β * c) ^ 2 +
        ((M.lamE + 2 * M.μe) * M.ξ - M.β ^ 2) * c ^ 2 := by ring
    have hp2 : 0 ≤ (1 / 2 : ℝ) * ((M.lamE + 2 * M.μe) * s ^ 2 + 2 * M.β * s * c + M.ξ * c ^ 2) := by
      have hnn : 0 ≤ (M.lamE + 2 * M.μe) * ((M.lamE + 2 * M.μe) * s ^ 2 + 2 * M.β * s * c +
          M.ξ * c ^ 2) := by rw [hcomp]; positivity
      linarith [nonneg_of_mul_nonneg_right hnn hlam]
    have hp3 : 0 ≤ (M.α / 2) * bSq := by simp only [bSq]; positivity
    rcases hnz with hη | hc | hb
    · have hη_pos : 0 < ηSq := vec3_sq_sum_pos hη
      by_cases hs : s = 0
      · have hprod : 0 < (M.μe / 2) * (mSq * ηSq - s ^ 2) := by
          rw [hs]; norm_num; positivity
        linarith
      · have hq_pos : 0 < (M.lamE + 2 * M.μe) * ((M.lamE + 2 * M.μe) * s ^ 2 + 2 * M.β * s * c +
            M.ξ * c ^ 2) := by
          rw [hcomp]
          by_cases hc0 : c = 0
          · rw [hc0]; simp only [mul_zero, add_zero]; positivity
          · have : 0 < ((M.lamE + 2 * M.μe) * M.ξ - M.β ^ 2) * c ^ 2 := by positivity
            linarith [sq_nonneg ((M.lamE + 2 * M.μe) * s + M.β * c)]
        linarith [(mul_pos_iff_of_pos_left hlam).mp hq_pos]
    · have hq_pos : 0 < (M.lamE + 2 * M.μe) * ((M.lamE + 2 * M.μe) * s ^ 2 + 2 * M.β * s * c +
          M.ξ * c ^ 2) := by
        rw [hcomp]
        have : 0 < ((M.lamE + 2 * M.μe) * M.ξ - M.β ^ 2) * c ^ 2 := by positivity
        linarith [sq_nonneg ((M.lamE + 2 * M.μe) * s + M.β * c)]
      linarith [(mul_pos_iff_of_pos_left hlam).mp hq_pos]
    · have hb_pos : 0 < (M.α / 2) * bSq := mul_pos (by positivity) (vec3_sq_sum_pos hb)
      linarith

/-! ### Section 3.5: Progressive Plane Wave Speeds and Polarizations -/

namespace MicroVoidsMedium

variable (M : MicroVoidsMedium)

/-- Squared transverse progressive wave speed `v₁² = v₂² = v_t² = μ_e / ρ₀`. -/
def progressiveSpeed1Sq : ℝ := M.shearSpeedSq
theorem progressiveSpeed1Sq_def : M.progressiveSpeed1Sq = M.shearSpeedSq := by rfl

/-- Squared fast coupled longitudinal-void progressive speed `v₃²` (at unit wave number `k = 1`). -/
def progressiveSpeed3Sq : ℝ :=
  (M.ξ + M.α + M.ϰ * (M.lamE + 2 * M.μe) +
      √((M.ξ + M.α - M.ϰ * (M.lamE + 2 * M.μe)) ^ 2 + 4 * M.ϰ * M.β ^ 2)) / (2 * M.ρ₀ * M.ϰ)

theorem progressiveSpeed3Sq_def : M.progressiveSpeed3Sq =
    (M.ξ + M.α + M.ϰ * (M.lamE + 2 * M.μe) +
        √((M.ξ + M.α - M.ϰ * (M.lamE + 2 * M.μe)) ^ 2 + 4 * M.ϰ * M.β ^ 2)) /
      (2 * M.ρ₀ * M.ϰ) := by rfl

/-- Squared slow coupled longitudinal-void progressive speed `v₄²` (at unit wave number `k = 1`). -/
def progressiveSpeed4Sq : ℝ :=
  (M.ξ + M.α + M.ϰ * (M.lamE + 2 * M.μe) -
      √((M.ξ + M.α - M.ϰ * (M.lamE + 2 * M.μe)) ^ 2 + 4 * M.ϰ * M.β ^ 2)) / (2 * M.ρ₀ * M.ϰ)

theorem progressiveSpeed4Sq_def : M.progressiveSpeed4Sq =
    (M.ξ + M.α + M.ϰ * (M.lamE + 2 * M.μe) -
        √((M.ξ + M.α - M.ϰ * (M.lamE + 2 * M.μe)) ^ 2 + 4 * M.ϰ * M.β ^ 2)) /
      (2 * M.ρ₀ * M.ϰ) := by rfl

/-- Squared fast coupled longitudinal-void phase speed at arbitrary wave number `k`. -/
def coupledFastSpeedSq (k : ℝ) : ℝ :=
  ((M.ξ + k ^ 2 * (M.lamE + 2 * M.μe) * M.ϰ + k ^ 2 * M.α) +
      √((M.ξ + k ^ 2 * (M.lamE + 2 * M.μe) * M.ϰ + k ^ 2 * M.α) ^ 2 - 4 * k ^ 2 * M.ϰ *
        (M.ξ * (M.lamE + 2 * M.μe) - M.β ^ 2 + k ^ 2 * M.α * (M.lamE + 2 * M.μe)))) /
    (2 * k ^ 2 * M.ρ₀ * M.ϰ)

theorem coupledFastSpeedSq_def (k : ℝ) : M.coupledFastSpeedSq k =
    ((M.ξ + k ^ 2 * (M.lamE + 2 * M.μe) * M.ϰ + k ^ 2 * M.α) +
        √((M.ξ + k ^ 2 * (M.lamE + 2 * M.μe) * M.ϰ + k ^ 2 * M.α) ^ 2 - 4 * k ^ 2 * M.ϰ *
          (M.ξ * (M.lamE + 2 * M.μe) - M.β ^ 2 + k ^ 2 * M.α * (M.lamE + 2 * M.μe)))) /
      (2 * k ^ 2 * M.ρ₀ * M.ϰ) := by rfl

/-- At `k = 1`, `coupledVoidSpeedSq 1 = progressiveSpeed4Sq` and `coupledFastSpeedSq 1 =
progressiveSpeed3Sq`. -/
theorem coupledSpeedSq_one_eq_progressive :
    M.coupledVoidSpeedSq 1 = M.progressiveSpeed4Sq ∧
      M.coupledFastSpeedSq 1 = M.progressiveSpeed3Sq := by
  have hrad : (M.ξ + 1 ^ 2 * (M.lamE + 2 * M.μe) * M.ϰ + 1 ^ 2 * M.α) ^ 2 - 4 * 1 ^ 2 * M.ϰ *
      (M.ξ * (M.lamE + 2 * M.μe) - M.β ^ 2 + 1 ^ 2 * M.α * (M.lamE + 2 * M.μe)) =
      (M.ξ + M.α - M.ϰ * (M.lamE + 2 * M.μe)) ^ 2 + 4 * M.ϰ * M.β ^ 2 := by ring
  rw [coupledVoidSpeedSq_def, coupledFastSpeedSq_def, progressiveSpeed4Sq_def,
    progressiveSpeed3Sq_def, hrad]
  exact ⟨by ring, by ring⟩

/-- Characteristic polynomial factorization of `planeWaveQ1Tilde k` into the fast and slow coupled
phase speeds for every `k ≠ 0`. -/
theorem det_planeWaveQ1Tilde_sub_sq {k : ℝ} (hk : k ≠ 0) (μ : ℝ) :
    (M.planeWaveQ1Tilde k - μ • 1).det =
      (μ - k ^ 2 * M.coupledFastSpeedSq k) * (μ - k ^ 2 * M.coupledVoidSpeedSq k) := by
  set S := M.ξ + k ^ 2 * (M.lamE + 2 * M.μe) * M.ϰ + k ^ 2 * M.α
  set P := M.ξ * (M.lamE + 2 * M.μe) - M.β ^ 2 + k ^ 2 * M.α * (M.lamE + 2 * M.μe)
  have hdisc_id : S ^ 2 - 4 * k ^ 2 * M.ϰ * P =
      (M.ξ + k ^ 2 * M.α - k ^ 2 * M.ϰ * (M.lamE + 2 * M.μe)) ^ 2 +
        4 * k ^ 2 * M.ϰ * M.β ^ 2 := by simp only [S, P]; ring
  have hdisc_nn : 0 ≤ S ^ 2 - 4 * k ^ 2 * M.ϰ * P := by
    rw [hdisc_id]; have := M.hϰ; positivity
  have hsq : √(S ^ 2 - 4 * k ^ 2 * M.ϰ * P) ^ 2 = S ^ 2 - 4 * k ^ 2 * M.ϰ * P :=
    Real.sq_sqrt hdisc_nn
  have hfast : k ^ 2 * M.coupledFastSpeedSq k =
      (S + √(S ^ 2 - 4 * k ^ 2 * M.ϰ * P)) / (2 * M.ρ₀ * M.ϰ) := by
    rw [coupledFastSpeedSq_def]; simp only [S, P]
    field_simp [hk, M.hρ₀.ne', M.hϰ.ne']
  have hslow : k ^ 2 * M.coupledVoidSpeedSq k =
      (S - √(S ^ 2 - 4 * k ^ 2 * M.ϰ * P)) / (2 * M.ρ₀ * M.ϰ) := by
    rw [coupledVoidSpeedSq_def]; simp only [S, P]
    field_simp [hk, M.hρ₀.ne', M.hϰ.ne']
  rw [hfast, hslow, Matrix.det_fin_two]
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one,
    planeWaveQ1Tilde_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
    Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0), mul_zero, sub_zero]
  have hϰsq : √M.ϰ ^ 2 = M.ϰ := Real.sq_sqrt M.hϰ.le
  rw [show (M.β * k / (M.ρ₀ * √M.ϰ)) * (M.β * k / (M.ρ₀ * √M.ϰ)) =
      (M.β * k) ^ 2 / (M.ρ₀ ^ 2 * M.ϰ) by
    rw [← sq, div_pow]; simp_rw [mul_pow]; rw [hϰsq]]
  have hrad : √(S ^ 2 - k ^ 2 * M.ϰ * 4 * P) = √(S ^ 2 - 4 * k ^ 2 * M.ϰ * P) :=
    congrArg Real.sqrt (by ring)
  field_simp [M.hρ₀.ne', M.hϰ.ne']
  rw [hrad]
  linear_combination hsq + (by simp only [S]; ring :
      2 * M.ρ₀ * M.ϰ * S * μ - 2 * M.ρ₀ * M.ϰ * (M.ξ + k ^ 2 * (M.lamE + 2 * M.μe) * M.ϰ +
        k ^ 2 * M.α) * μ = 0) -
    4 * k ^ 2 * M.ϰ * (by simp only [P]; ring :
      P - (M.ξ * (M.lamE + 2 * M.μe) - M.β ^ 2 + k ^ 2 * M.α * (M.lamE + 2 * M.μe)) = 0)

/-- Under `IsWaveAdmissible`, the progressive speeds satisfy `0 < v₁²` and `0 < v₄² ≤ v₃²`. -/
theorem progressiveSpeed_pos_and_le {M : MicroVoidsMedium} (h : M.IsWaveAdmissible) :
    0 < M.progressiveSpeed1Sq ∧ 0 < M.progressiveSpeed4Sq ∧
      M.progressiveSpeed4Sq ≤ M.progressiveSpeed3Sq := by
  obtain ⟨hμ, hlam, hα, hdet⟩ := M.isWaveAdmissible_iff.mp h
  have hξ : 0 < M.ξ := (mul_pos_iff_of_pos_left hlam).mp (lt_of_le_of_lt (sq_nonneg _) hdet)
  rw [progressiveSpeed1Sq_def, shearSpeedSq_def, progressiveSpeed3Sq_def, progressiveSpeed4Sq_def]
  have hden : 0 < 2 * M.ρ₀ * M.ϰ := by have := M.hρ₀; have := M.hϰ; positivity
  set S := M.ξ + M.α + M.ϰ * (M.lamE + 2 * M.μe)
  set D := (M.ξ + M.α - M.ϰ * (M.lamE + 2 * M.μe)) ^ 2 + 4 * M.ϰ * M.β ^ 2
  have hS_pos : 0 < S := by have := M.hϰ; positivity
  have hD_lt_S2 : D < S ^ 2 := by
    have hId : S ^ 2 - D = 4 * M.ϰ * ((M.lamE + 2 * M.μe) * M.α +
        ((M.lamE + 2 * M.μe) * M.ξ - M.β ^ 2)) := by simp only [S, D]; ring
    have hdiff : 0 < (M.lamE + 2 * M.μe) * M.ξ - M.β ^ 2 := sub_pos.mpr hdet
    have hpos : 0 < S ^ 2 - D := by rw [hId]; have := M.hϰ; positivity
    linarith
  have hsqrt_lt : √D < S := (Real.sqrt_lt' hS_pos).mpr hD_lt_S2
  have hsqrt_nn : 0 ≤ √D := Real.sqrt_nonneg D
  exact ⟨div_pos hμ M.hρ₀, div_pos (sub_pos.mpr hsqrt_lt) hden,
    div_le_div_of_nonneg_right (by linarith) hden.le⟩

/-- Longitudinal amplitude factor `𝔠 = ρ₀ ϰ v₃² - ξ - α` for the fast coupled progressive wave. -/
def longitudinalFactor3 : ℝ := M.ρ₀ * M.ϰ * M.progressiveSpeed3Sq - M.ξ - M.α
theorem longitudinalFactor3_def :
    M.longitudinalFactor3 = M.ρ₀ * M.ϰ * M.progressiveSpeed3Sq - M.ξ - M.α := by rfl

/-- Longitudinal amplitude factor `𝔞 = ρ₀ ϰ v₄² - ξ - α` for the slow coupled progressive wave. -/
def longitudinalFactor4 : ℝ := M.ρ₀ * M.ϰ * M.progressiveSpeed4Sq - M.ξ - M.α
theorem longitudinalFactor4_def :
    M.longitudinalFactor4 = M.ρ₀ * M.ϰ * M.progressiveSpeed4Sq - M.ξ - M.α := by rfl

/-- Fast longitudinal progressive wave polarization `(𝔠 m, β)`. -/
def longitudinalPolarization3 (m : Fin 3 → ℝ) : (Fin 3 → ℂ) × ℂ :=
  (fun r ↦ ((m r * M.longitudinalFactor3 : ℝ) : ℂ), (M.β : ℂ))
theorem longitudinalPolarization3_def (m : Fin 3 → ℝ) :
    M.longitudinalPolarization3 m =
      (fun r ↦ ((m r * M.longitudinalFactor3 : ℝ) : ℂ), (M.β : ℂ)) := by rfl

/-- Slow longitudinal progressive wave polarization `(𝔞 m, β)`. -/
def longitudinalPolarization4 (m : Fin 3 → ℝ) : (Fin 3 → ℂ) × ℂ :=
  (fun r ↦ ((m r * M.longitudinalFactor4 : ℝ) : ℂ), (M.β : ℂ))
theorem longitudinalPolarization4_def (m : Fin 3 → ℝ) :
    M.longitudinalPolarization4 m =
      (fun r ↦ ((m r * M.longitudinalFactor4 : ℝ) : ℂ), (M.β : ℂ)) := by rfl

end MicroVoidsMedium

/-- First transverse plane-wave polarization `û^{(1)} = (-m₃, 0, m₁)`. -/
def transversePolarization1 (m : Fin 3 → ℝ) : Fin 3 → ℂ := ![-(m 2 : ℂ), 0, (m 0 : ℂ)]
theorem transversePolarization1_def (m : Fin 3 → ℝ) :
    transversePolarization1 m = ![-(m 2 : ℂ), 0, (m 0 : ℂ)] := by rfl

/-- Second transverse plane-wave polarization `û^{(2)} = (-m₂, m₁, 0)`. -/
def transversePolarization2 (m : Fin 3 → ℝ) : Fin 3 → ℂ := ![-(m 1 : ℂ), (m 0 : ℂ), 0]
theorem transversePolarization2_def (m : Fin 3 → ℝ) :
    transversePolarization2 m = ![-(m 1 : ℂ), (m 0 : ℂ), 0] := by rfl

/-- Both transverse polarizations `(-m₃, 0, m₁)` and `(-m₂, m₁, 0)` with zero void amplitude solve
`IsPlaneWaveEigenpair` at `ω² = k² v₁²`, and are linearly independent whenever `m 0 ≠ 0`. -/
theorem MicroVoidsMedium.isPlaneWaveEigenpair_transverse (M : MicroVoidsMedium)
    (m : Fin 3 → ℝ) (k : ℝ) {ω : ℂ} (hω : ω ^ 2 = ((k ^ 2 * M.progressiveSpeed1Sq : ℝ) : ℂ)) :
    M.IsPlaneWaveEigenpair m k ω (transversePolarization1 m) 0 ∧
      M.IsPlaneWaveEigenpair m k ω (transversePolarization2 m) 0 ∧
      (m 0 ≠ 0 → LinearIndependent ℂ ![transversePolarization1 m, transversePolarization2 m]) := by
  have hρ : (M.ρ₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr M.hρ₀.ne'
  rw [progressiveSpeed1Sq_def, shearSpeedSq_def] at hω
  refine ⟨?_, ?_, fun hm0 ↦ ?_⟩
  · rw [isPlaneWaveEigenpair_iff_reduced, transversePolarization1_def, hω]
    have hdot : ∑ l : Fin 3, (![-(m 2 : ℂ), 0, (m 0 : ℂ)] : Fin 3 → ℂ) l * (m l : ℂ) = 0 := by
      simp [Fin.sum_univ_three]; ring
    refine ⟨fun r ↦ ?_, by rw [hdot]; simp⟩
    rw [hdot]; push_cast; field_simp [hρ]; ring
  · rw [isPlaneWaveEigenpair_iff_reduced, transversePolarization2_def, hω]
    have hdot : ∑ l : Fin 3, (![-(m 1 : ℂ), (m 0 : ℂ), 0] : Fin 3 → ℂ) l * (m l : ℂ) = 0 := by
      simp [Fin.sum_univ_three]; ring
    refine ⟨fun r ↦ ?_, by rw [hdot]; simp⟩
    rw [hdot]; push_cast; field_simp [hρ]; ring
  · rw [Fintype.linearIndependent_iff]
    intro g hg i
    have h1 := congrFun hg 1; have h2 := congrFun hg 2
    simp [Fin.sum_univ_two, transversePolarization1_def, transversePolarization2_def] at h1 h2
    fin_cases i
    · exact h2.resolve_right hm0
    · exact h1.resolve_right hm0

private lemma isPlaneWaveEigenpair_longitudinal_aux (M : MicroVoidsMedium)
    {m : Fin 3 → ℝ} (hm : ∑ i : Fin 3, (m i) ^ 2 = 1) {vSq a : ℝ} {ω : ℂ}
    (hv : vSq = (M.ξ + M.α + M.ϰ * (M.lamE + 2 * M.μe) +
      (2 * a + M.ξ + M.α - M.ϰ * (M.lamE + 2 * M.μe))) / (2 * M.ρ₀ * M.ϰ))
    (hsq : (2 * a + M.ξ + M.α - M.ϰ * (M.lamE + 2 * M.μe)) ^ 2 =
      (M.ξ + M.α - M.ϰ * (M.lamE + 2 * M.μe)) ^ 2 + 4 * M.ϰ * M.β ^ 2)
    (hω : ω ^ 2 = (vSq : ℂ)) :
    M.IsPlaneWaveEigenpair m 1 ω (fun r ↦ ((m r * a : ℝ) : ℂ)) (M.β : ℂ) := by
  have hmC : ∑ l : Fin 3, (m l : ℂ) ^ 2 = 1 := by exact_mod_cast hm
  have hv_simp : vSq = (M.ξ + M.α + a) / (M.ρ₀ * M.ϰ) := by
    rw [hv]; field_simp [M.hρ₀.ne', M.hϰ.ne']; ring
  have ha_eq : M.ρ₀ * M.ϰ * vSq - M.ξ - M.α = a := by
    rw [hv_simp]; field_simp [M.hρ₀.ne', M.hϰ.ne']; ring
  have hquad : (M.ρ₀ * vSq - (M.lamE + 2 * M.μe)) * a = M.β ^ 2 := by
    rw [hv_simp]; field_simp [M.hρ₀.ne', M.hϰ.ne']
    linear_combination (1 / 4 : ℝ) * hsq
  have hdot : (∑ l : Fin 3, ((m l * a : ℝ) : ℂ) * (m l : ℂ)) = (a : ℂ) := by
    have hs : (∑ l : Fin 3, ((m l * a : ℝ) : ℂ) * (m l : ℂ)) =
        (a : ℂ) * ∑ l : Fin 3, (m l : ℂ) ^ 2 := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ ↦ by push_cast; ring
    rw [hs, hmC, mul_one]
  rw [MicroVoidsMedium.isPlaneWaveEigenpair_iff_reduced, hω]
  refine ⟨fun r ↦ ?_, ?_⟩
  · rw [hdot]
    have hqC : ((M.ρ₀ * vSq - (M.lamE + 2 * M.μe)) * a : ℂ) = (M.β ^ 2 : ℂ) := by
      exact_mod_cast hquad
    push_cast at hqC ⊢; linear_combination -(m r : ℂ) * hqC
  · rw [hdot]
    have haC : (M.ρ₀ * M.ϰ * vSq - M.ξ - M.α : ℂ) = (a : ℂ) := by exact_mod_cast ha_eq
    push_cast at haC ⊢; linear_combination -(M.β : ℂ) * haC

/-- The fast longitudinal polarization `(𝔠 m, β)` solves `IsPlaneWaveEigenpair` at `k = 1` and
`ω² = v₃²` for every unit propagation direction `m`. -/
theorem MicroVoidsMedium.isPlaneWaveEigenpair_longitudinal3 (M : MicroVoidsMedium)
    {m : Fin 3 → ℝ} (hm : ∑ i : Fin 3, (m i) ^ 2 = 1) {ω : ℂ}
    (hω : ω ^ 2 = (M.progressiveSpeed3Sq : ℂ)) :
    M.IsPlaneWaveEigenpair m 1 ω (M.longitudinalPolarization3 m).1
      (M.longitudinalPolarization3 m).2 := by
  set D := (M.ξ + M.α - M.ϰ * (M.lamE + 2 * M.μe)) ^ 2 + 4 * M.ϰ * M.β ^ 2
  have hD_nn : 0 ≤ D := by have := M.hϰ; positivity
  have hs : 2 * M.longitudinalFactor3 + M.ξ + M.α - M.ϰ * (M.lamE + 2 * M.μe) = √D := by
    rw [longitudinalFactor3_def, progressiveSpeed3Sq_def]
    field_simp [M.hρ₀.ne', M.hϰ.ne']
    have hrad : √((M.ξ + M.α - M.ϰ * (M.lamE + 2 * M.μe)) ^ 2 + M.ϰ * 4 * M.β ^ 2) = √D :=
      congrArg Real.sqrt (by dsimp [D]; ring)
    linarith [hrad]
  exact isPlaneWaveEigenpair_longitudinal_aux M hm
    (by rw [hs, progressiveSpeed3Sq_def]) (by rw [hs]; exact Real.sq_sqrt hD_nn) hω

/-- The slow longitudinal polarization `(𝔞 m, β)` solves `IsPlaneWaveEigenpair` at `k = 1` and
`ω² = v₄²` for every unit propagation direction `m`. -/
theorem MicroVoidsMedium.isPlaneWaveEigenpair_longitudinal4 (M : MicroVoidsMedium)
    {m : Fin 3 → ℝ} (hm : ∑ i : Fin 3, (m i) ^ 2 = 1) {ω : ℂ}
    (hω : ω ^ 2 = (M.progressiveSpeed4Sq : ℂ)) :
    M.IsPlaneWaveEigenpair m 1 ω (M.longitudinalPolarization4 m).1
      (M.longitudinalPolarization4 m).2 := by
  set D := (M.ξ + M.α - M.ϰ * (M.lamE + 2 * M.μe)) ^ 2 + 4 * M.ϰ * M.β ^ 2
  have hD_nn : 0 ≤ D := by have := M.hϰ; positivity
  have hs : 2 * M.longitudinalFactor4 + M.ξ + M.α - M.ϰ * (M.lamE + 2 * M.μe) = -√D := by
    rw [longitudinalFactor4_def, progressiveSpeed4Sq_def]
    field_simp [M.hρ₀.ne', M.hϰ.ne']
    have hrad : √((M.ξ + M.α - M.ϰ * (M.lamE + 2 * M.μe)) ^ 2 + M.ϰ * 4 * M.β ^ 2) = √D :=
      congrArg Real.sqrt (by dsimp [D]; ring)
    linarith [hrad]
  exact isPlaneWaveEigenpair_longitudinal_aux M hm
    (by rw [hs, progressiveSpeed4Sq_def]; ring)
    (by rw [hs, neg_sq]; exact Real.sq_sqrt hD_nn) hω

end Papers.arxiv_2309_16147

end
