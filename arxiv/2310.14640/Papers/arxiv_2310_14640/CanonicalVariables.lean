module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sebastien Galtier, "A multiple time scale
   approach for anisotropic inertial wave turbulence", arXiv:2310.14640 (v1),
   https://arxiv.org/abs/2310.14640v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.CrossProduct

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Canonical Variables and Resonance Conditions for Inertial Waves

This module formalizes Section 2.1 and Section 2.2 of Sébastien Galtier,
"A multiple time scale approach for anisotropic inertial wave turbulence" (`arXiv:2310.14640v1`):

- Parallel and perpendicular wavevector decompositions with respect to the rotation axis
  `ePar`, together with the poloidal-toroidal Fourier basis `k ⨯₃ ePar` and
  `k² • ePar - k_∥ • k`.
- Solenoidal Fourier velocity and vorticity fields in terms of toroidal (`ψHat`) and
  poloidal (`φHat`) potentials, and verification that `wHat = i (k × uHat)`.
- Projection of the linearized rotating Navier–Stokes / Euler equations onto the toroidal
  and poloidal potentials, deriving the inertial wave dispersion relation
  `ω_k = 2 Ω₀ k_∥ / k` and second-order wave oscillator equation.
- Directional polarity `s ∈ {+1, -1}`, canonical variables `A_k^s = k² φHat - s k ψHat`,
  exact energy relation `k_⊥² (|A_k^+|² + |A_k^-|²) = 2 k² |uHat|²` (and counterexample for
  `k_∥ ≠ 0` to the unapproximated identity `|A_k^+|² + |A_k^-|² = 2 |uHat|²`), and linear
  diagonalization `∂_t A_k^s + i s ω_k A_k^s = 0`.
- Three-wave resonance conditions, equivalent wavenumber-frequency ratio identities, and
  necessity of perpendicular cascade anisotropy under local interactions.

## Main declarations

- `Papers.arxiv_2310_14640.Polarity`: directional polarity `s ∈ {+1, -1}`.
- `Papers.arxiv_2310_14640.fourierVelocity`, `Papers.arxiv_2310_14640.fourierVorticity`:
  Fourier-space toroidal-poloidal velocity and vorticity fields.
- `Papers.arxiv_2310_14640.inertialFreq`: signed inertial wave angular frequency
  `ω_k = 2 Ω₀ k_∥ / k`.
- `Papers.arxiv_2310_14640.canonicalVar`: canonical wave amplitude `A_k^s = k² φHat - s k ψHat`.
- `Papers.arxiv_2310_14640.IsResonantTriad`, `Papers.arxiv_2310_14640.resonantTriad_ratio_eq`,
  `Papers.arxiv_2310_14640.local_interaction_anisotropy`: three-wave resonance geometry.

## Source correspondence

- `arxiv-v1.tex` lines 78–118: equations (1)–(9) (toroidal-poloidal decomposition, linear
  Coriolis system, dispersion relation, canonical variables).
- `arxiv-v1.tex` lines 121–143: equations (10)–(12) (three-wave resonance condition, ratio
  identities, and local-interaction cascade anisotropy).

## Formalization Notes

- Equation (8) (`arxiv-v1.tex:112`) states `|A_k^+|² + |A_k^-|² = 2 |uHat_k|²` prior to taking
  the anisotropic limit; the exact identity is
  `k_⊥² (|A_k^+|² + |A_k^-|²) = 2 k² |uHat_k|²`, which holds with `k_⊥² = k²` only when
  `k_∥ = 0` (or asymptotically as `k_⊥ / |k_∥| → ∞`).
-/

@[expose] public section

namespace Papers.arxiv_2310_14640

open scoped Matrix

/-- Directional polarity `s = ±1` of an inertial wave mode (`arxiv-v1.tex:110`). -/
inductive Polarity : Type
  | pos : Polarity
  | neg : Polarity
  deriving DecidableEq, Repr

namespace Polarity

/-- Real sign `±1` associated with a directional polarity. -/
def toReal : Polarity → ℝ
  | pos => 1
  | neg => -1

@[simp]
theorem toReal_pos : toReal pos = 1 := rfl

@[simp]
theorem toReal_neg : toReal neg = -1 := rfl

/-- Negation of directional polarity (`s ↦ -s`). -/
def negPol : Polarity → Polarity
  | pos => neg
  | neg => pos

instance : Neg Polarity := ⟨negPol⟩

@[simp]
theorem neg_pos : -(pos : Polarity) = neg := rfl

@[simp]
theorem neg_neg : -(neg : Polarity) = pos := rfl

@[simp]
theorem neg_involutive (s : Polarity) : -(-s) = s := by
  cases s <;> rfl

@[simp]
theorem toReal_neg_pol (s : Polarity) : (-s).toReal = -s.toReal := by
  cases s <;> norm_num

@[simp]
theorem toReal_sq (s : Polarity) : s.toReal ^ 2 = 1 := by
  cases s <;> norm_num

@[simp]
theorem toReal_mul_self (s : Polarity) : s.toReal * s.toReal = 1 := by
  cases s <;> norm_num

theorem toReal_ne_zero (s : Polarity) : s.toReal ≠ 0 := by
  cases s <;> norm_num

/-- Summation over the two polarities `s ∈ {+1, -1}`. -/
def sum (f : Polarity → ℂ) : ℂ :=
  f pos + f neg

@[simp]
theorem sum_def (f : Polarity → ℂ) : sum f = f pos + f neg := rfl

end Polarity

/-! ### Wavevector geometry relative to the rotation axis -/

/-- Parallel component `k_∥ = k · e_∥` of a wavevector `k ∈ ℝ³`. -/
def kPar (ePar k : Fin 3 → ℝ) : ℝ :=
  k ⬝ᵥ ePar

theorem kPar_def (ePar k : Fin 3 → ℝ) : kPar ePar k = k ⬝ᵥ ePar := rfl

@[simp]
theorem kPar_zero (ePar : Fin 3 → ℝ) : kPar ePar 0 = 0 := by
  simp [kPar]

@[simp]
theorem kPar_neg (ePar k : Fin 3 → ℝ) : kPar ePar (-k) = -kPar ePar k := by
  simp [kPar]

@[simp]
theorem kPar_add (ePar p q : Fin 3 → ℝ) : kPar ePar (p + q) = kPar ePar p + kPar ePar q := by
  simp [kPar, add_dotProduct]

/-- Perpendicular wavevector projection `k_⊥ = k - k_∥ e_∥` in `ℝ³`. -/
def kPerpVec (ePar k : Fin 3 → ℝ) : Fin 3 → ℝ :=
  k - kPar ePar k • ePar

theorem kPerpVec_def (ePar k : Fin 3 → ℝ) : kPerpVec ePar k = k - kPar ePar k • ePar := rfl

@[simp]
theorem kPerpVec_zero (ePar : Fin 3 → ℝ) : kPerpVec ePar 0 = 0 := by
  simp [kPerpVec]

@[simp]
theorem kPerpVec_neg (ePar k : Fin 3 → ℝ) : kPerpVec ePar (-k) = -kPerpVec ePar k := by
  simp only [kPerpVec, kPar_neg, neg_smul]
  abel

@[simp]
theorem kPerpVec_add (ePar p q : Fin 3 → ℝ) :
    kPerpVec ePar (p + q) = kPerpVec ePar p + kPerpVec ePar q := by
  simp only [kPerpVec, kPar_add, add_smul]
  abel

/-- Squared Euclidean wavenumber `k² = k · k`. -/
def waveNumberSq (k : Fin 3 → ℝ) : ℝ :=
  k ⬝ᵥ k

theorem waveNumberSq_def (k : Fin 3 → ℝ) : waveNumberSq k = k ⬝ᵥ k := rfl

theorem waveNumberSq_nonneg (k : Fin 3 → ℝ) : 0 ≤ waveNumberSq k := by
  simp only [waveNumberSq, dotProduct, Fin.sum_univ_three]
  exact add_nonneg (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)) (mul_self_nonneg _)

/-- Euclidean wavenumber `k = √(k · k)`. -/
noncomputable def waveNumber (k : Fin 3 → ℝ) : ℝ :=
  Real.sqrt (waveNumberSq k)

theorem waveNumber_def (k : Fin 3 → ℝ) : waveNumber k = Real.sqrt (waveNumberSq k) := rfl

theorem waveNumber_nonneg (k : Fin 3 → ℝ) : 0 ≤ waveNumber k :=
  Real.sqrt_nonneg _

@[simp]
theorem waveNumber_sq (k : Fin 3 → ℝ) : waveNumber k ^ 2 = waveNumberSq k :=
  Real.sq_sqrt (waveNumberSq_nonneg k)

@[simp]
theorem waveNumberSq_zero : waveNumberSq 0 = 0 := by
  simp [waveNumberSq]

@[simp]
theorem waveNumber_zero : waveNumber 0 = 0 := by
  simp [waveNumber]

@[simp]
theorem waveNumberSq_neg (k : Fin 3 → ℝ) : waveNumberSq (-k) = waveNumberSq k := by
  simp [waveNumberSq]

@[simp]
theorem waveNumber_neg (k : Fin 3 → ℝ) : waveNumber (-k) = waveNumber k := by
  simp [waveNumber]

/-- Perpendicular wavenumber `k_⊥ = √(k_⊥ · k_⊥)`. -/
noncomputable def kPerp (ePar k : Fin 3 → ℝ) : ℝ :=
  Real.sqrt (waveNumberSq (kPerpVec ePar k))

theorem kPerp_def (ePar k : Fin 3 → ℝ) :
    kPerp ePar k = Real.sqrt (waveNumberSq (kPerpVec ePar k)) := rfl

theorem kPerp_nonneg (ePar k : Fin 3 → ℝ) : 0 ≤ kPerp ePar k :=
  Real.sqrt_nonneg _

@[simp]
theorem kPerp_sq (ePar k : Fin 3 → ℝ) : kPerp ePar k ^ 2 = waveNumberSq (kPerpVec ePar k) :=
  Real.sq_sqrt (waveNumberSq_nonneg _)

@[simp]
theorem kPerp_zero (ePar : Fin 3 → ℝ) : kPerp ePar 0 = 0 := by
  simp [kPerp]

@[simp]
theorem kPerp_neg (ePar k : Fin 3 → ℝ) : kPerp ePar (-k) = kPerp ePar k := by
  simp [kPerp]

/-- Orthogonality of the perpendicular wavevector projection to the unit rotation axis. -/
theorem kPerpVec_dot_ePar {ePar : Fin 3 → ℝ} (he : ePar ⬝ᵥ ePar = 1) (k : Fin 3 → ℝ) :
    kPerpVec ePar k ⬝ᵥ ePar = 0 := by
  simp only [kPerpVec, kPar, sub_dotProduct, smul_dotProduct, smul_eq_mul, he, mul_one, sub_self]

/-- Pythagorean decomposition `k_⊥² + k_∥² = k²` for a unit axis `ePar`. -/
theorem kPerp_sq_add_kPar_sq {ePar : Fin 3 → ℝ} (he : ePar ⬝ᵥ ePar = 1) (k : Fin 3 → ℝ) :
    kPerp ePar k ^ 2 + kPar ePar k ^ 2 = waveNumber k ^ 2 := by
  rw [kPerp_sq, waveNumber_sq]
  simp only [waveNumberSq, kPerpVec, kPar, sub_dotProduct, dotProduct_sub, smul_dotProduct,
    dotProduct_smul, smul_eq_mul, he, mul_one]
  rw [dotProduct_comm ePar k]
  ring

theorem kPerp_le_waveNumber {ePar : Fin 3 → ℝ} (he : ePar ⬝ᵥ ePar = 1) (k : Fin 3 → ℝ) :
    kPerp ePar k ≤ waveNumber k := by
  have h1 : kPerp ePar k ^ 2 ≤ waveNumber k ^ 2 := by
    have hpyth := kPerp_sq_add_kPar_sq he k
    have hsq : 0 ≤ kPar ePar k ^ 2 := sq_nonneg _
    linarith
  nlinarith [kPerp_nonneg ePar k, waveNumber_nonneg k]

theorem waveNumber_pos_of_kPerp_pos {ePar : Fin 3 → ℝ} (he : ePar ⬝ᵥ ePar = 1) {k : Fin 3 → ℝ}
    (hk : 0 < kPerp ePar k) : 0 < waveNumber k :=
  lt_of_lt_of_le hk (kPerp_le_waveNumber he k)

/-- Cross product invariance under subtracting the parallel component: `k_⊥ ⨯₃ e_∥ = k ⨯₃ e_∥`. -/
theorem kPerpVec_cross_ePar (ePar k : Fin 3 → ℝ) :
    kPerpVec ePar k ⨯₃ ePar = k ⨯₃ ePar := by
  simp [kPerpVec, map_sub, map_smul, cross_self]

/-- Poloidal basis vector `k² e_∥ - k_∥ k` in Fourier space (`arxiv-v1.tex:89`). -/
def poloidalBasis (ePar k : Fin 3 → ℝ) : Fin 3 → ℝ :=
  waveNumberSq k • ePar - kPar ePar k • k

theorem poloidalBasis_def (ePar k : Fin 3 → ℝ) :
    poloidalBasis ePar k = waveNumberSq k • ePar - kPar ePar k • k := rfl

theorem poloidalBasis_dot_k (ePar k : Fin 3 → ℝ) :
    poloidalBasis ePar k ⬝ᵥ k = 0 := by
  simp only [poloidalBasis, waveNumberSq, kPar, sub_dotProduct, smul_dotProduct, smul_eq_mul]
  rw [dotProduct_comm ePar k]
  ring

theorem poloidalBasis_dot_kCrossEPar (ePar k : Fin 3 → ℝ) :
    poloidalBasis ePar k ⬝ᵥ (k ⨯₃ ePar) = 0 := by
  simp only [poloidalBasis, sub_dotProduct, smul_dotProduct, smul_eq_mul,
    dot_cross_self, dot_self_cross, mul_zero, sub_zero]

theorem norm_sq_kCrossEPar {ePar : Fin 3 → ℝ} (he : ePar ⬝ᵥ ePar = 1) (k : Fin 3 → ℝ) :
    (k ⨯₃ ePar) ⬝ᵥ (k ⨯₃ ePar) = kPerp ePar k ^ 2 := by
  rw [cross_dot_cross, he, kPerp_sq, waveNumberSq, kPerpVec, kPar]
  simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul, he,
    mul_one]
  rw [dotProduct_comm ePar k]
  ring

theorem norm_sq_poloidalBasis {ePar : Fin 3 → ℝ} (he : ePar ⬝ᵥ ePar = 1) (k : Fin 3 → ℝ) :
    poloidalBasis ePar k ⬝ᵥ poloidalBasis ePar k = waveNumber k ^ 2 * kPerp ePar k ^ 2 := by
  have hpyth := kPerp_sq_add_kPar_sq he k
  rw [waveNumber_sq] at hpyth ⊢
  simp only [poloidalBasis, sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul,
    smul_eq_mul, he, mul_one]
  rw [dotProduct_comm ePar k]
  have hkp : k ⬝ᵥ ePar = kPar ePar k := rfl
  have hkk : k ⬝ᵥ k = waveNumberSq k := rfl
  rw [hkp, hkk]
  linear_combination -waveNumberSq k * hpyth

/-- Linear independence of `k² e_∥ - k_∥ k` and `k ⨯₃ e_∥` when `k_⊥ > 0`. -/
theorem linear_comb_poloidal_toroidal_eq_zero {ePar : Fin 3 → ℝ} (he : ePar ⬝ᵥ ePar = 1)
    {k : Fin 3 → ℝ} (hk : 0 < kPerp ePar k) {α β : ℂ}
    (h : α • (fun i ↦ (poloidalBasis ePar k i : ℂ)) + β • (fun i ↦ ((k ⨯₃ ePar) i : ℂ)) = 0) :
    α = 0 ∧ β = 0 := by
  have hk_pos : 0 < waveNumber k := waveNumber_pos_of_kPerp_pos he hk
  have h1 : ∑ i : Fin 3, (α * (poloidalBasis ePar k i : ℂ) + β * ((k ⨯₃ ePar) i : ℂ)) *
      (poloidalBasis ePar k i : ℂ) = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hi := congr_fun h i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi
    rw [hi, zero_mul]
  have h2 : ∑ i : Fin 3, (α * (poloidalBasis ePar k i : ℂ) + β * ((k ⨯₃ ePar) i : ℂ)) *
      ((k ⨯₃ ePar) i : ℂ) = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hi := congr_fun h i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi
    rw [hi, zero_mul]
  have horth1 : (∑ i : Fin 3, ((k ⨯₃ ePar) i : ℂ) * (poloidalBasis ePar k i : ℂ)) = 0 := by
    have hdot : poloidalBasis ePar k ⬝ᵥ (k ⨯₃ ePar) = 0 := poloidalBasis_dot_kCrossEPar ePar k
    rw [dotProduct_comm] at hdot
    simp only [dotProduct, Fin.sum_univ_three] at hdot ⊢
    exact_mod_cast hdot
  have hnorm1 : (∑ i : Fin 3, (poloidalBasis ePar k i : ℂ) * (poloidalBasis ePar k i : ℂ)) =
      ((waveNumber k ^ 2 * kPerp ePar k ^ 2 : ℝ) : ℂ) := by
    have hdot := norm_sq_poloidalBasis he k
    simp only [dotProduct, Fin.sum_univ_three] at hdot ⊢
    exact_mod_cast hdot
  have hnorm2 : (∑ i : Fin 3, ((k ⨯₃ ePar) i : ℂ) * ((k ⨯₃ ePar) i : ℂ)) =
      ((kPerp ePar k ^ 2 : ℝ) : ℂ) := by
    have hdot := norm_sq_kCrossEPar he k
    simp only [dotProduct, Fin.sum_univ_three] at hdot ⊢
    exact_mod_cast hdot
  have eq1 : α * ((waveNumber k ^ 2 * kPerp ePar k ^ 2 : ℝ) : ℂ) = 0 := by
    calc
      α * ((waveNumber k ^ 2 * kPerp ePar k ^ 2 : ℝ) : ℂ)
        = α * (∑ i : Fin 3, (poloidalBasis ePar k i : ℂ) * (poloidalBasis ePar k i : ℂ)) +
            β * (∑ i : Fin 3, ((k ⨯₃ ePar) i : ℂ) * (poloidalBasis ePar k i : ℂ)) := by
          rw [hnorm1, horth1, mul_zero, add_zero]
      _ = ∑ i : Fin 3, (α * (poloidalBasis ePar k i : ℂ) + β * ((k ⨯₃ ePar) i : ℂ)) *
            (poloidalBasis ePar k i : ℂ) := by
          simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ by ring
      _ = 0 := h1
  have eq2 : β * ((kPerp ePar k ^ 2 : ℝ) : ℂ) = 0 := by
    calc
      β * ((kPerp ePar k ^ 2 : ℝ) : ℂ)
        = α * (∑ i : Fin 3, ((k ⨯₃ ePar) i : ℂ) * (poloidalBasis ePar k i : ℂ)) +
            β * (∑ i : Fin 3, ((k ⨯₃ ePar) i : ℂ) * ((k ⨯₃ ePar) i : ℂ)) := by
          rw [horth1, hnorm2, mul_zero, zero_add]
      _ = ∑ i : Fin 3, (α * (poloidalBasis ePar k i : ℂ) + β * ((k ⨯₃ ePar) i : ℂ)) *
            ((k ⨯₃ ePar) i : ℂ) := by
          simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ by ring
      _ = 0 := h2
  have hc1 : ((waveNumber k ^ 2 * kPerp ePar k ^ 2 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (mul_ne_zero (pow_ne_zero 2 hk_pos.ne') (pow_ne_zero 2 hk.ne'))
  have hc2 : ((kPerp ePar k ^ 2 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (pow_ne_zero 2 hk.ne')
  exact ⟨(mul_eq_zero.mp eq1).resolve_right hc1, (mul_eq_zero.mp eq2).resolve_right hc2⟩

/-! ### Toroidal-poloidal velocity and vorticity fields (Eqs. 2–4) -/

/-- Complex cross product on `ℂ³` extending `Mathlib.LinearAlgebra.CrossProduct`. -/
def complexCross (u v : Fin 3 → ℂ) : Fin 3 → ℂ :=
  u ⨯₃ v

theorem complexCross_apply (u v : Fin 3 → ℂ) :
    complexCross u v =
      ![u 1 * v 2 - u 2 * v 1, u 2 * v 0 - u 0 * v 2, u 0 * v 1 - u 1 * v 0] :=
  cross_apply u v

/-- Fourier-space velocity field `uHat_k` in the toroidal (`ψHat`) and poloidal (`φHat`)
decomposition (`arxiv-v1.tex:88-89`, equation (3)):
`uHat_k = i ψHat (k × e_∥) + φHat (k² e_∥ - k_∥ k)`. -/
def fourierVelocity (ePar k : Fin 3 → ℝ) (ψHat φHat : ℂ) : Fin 3 → ℂ :=
  fun i ↦ Complex.I * ψHat * ((k ⨯₃ ePar) i : ℂ) + φHat * (poloidalBasis ePar k i : ℂ)

/-- Fourier-space vorticity field `wHat_k` in the toroidal (`ψHat`) and poloidal (`φHat`)
decomposition (`arxiv-v1.tex:93`, equation (4)):
`wHat_k = ψHat (k² e_∥ - k_∥ k) + i k² φHat (k × e_∥)`. -/
def fourierVorticity (ePar k : Fin 3 → ℝ) (ψHat φHat : ℂ) : Fin 3 → ℂ :=
  fun i ↦ ψHat * (poloidalBasis ePar k i : ℂ) +
    Complex.I * (waveNumberSq k : ℂ) * φHat * ((k ⨯₃ ePar) i : ℂ)

/-- Solenoidality `k · uHat_k = 0` of the toroidal-poloidal velocity field (`arxiv-v1.tex:82`). -/
theorem fourierVelocity_solenoidal (ePar k : Fin 3 → ℝ) (ψHat φHat : ℂ) :
    (∑ i : Fin 3, (k i : ℂ) * fourierVelocity ePar k ψHat φHat i) = 0 := by
  have h1 : (∑ i : Fin 3, (k i : ℂ) * ((k ⨯₃ ePar) i : ℂ)) = 0 := by
    have hdot : k ⬝ᵥ (k ⨯₃ ePar) = 0 := dot_self_cross k ePar
    simp only [dotProduct, Fin.sum_univ_three] at hdot ⊢
    exact_mod_cast hdot
  have h2 : (∑ i : Fin 3, (k i : ℂ) * (poloidalBasis ePar k i : ℂ)) = 0 := by
    have hdot : poloidalBasis ePar k ⬝ᵥ k = 0 := poloidalBasis_dot_k ePar k
    rw [dotProduct_comm] at hdot
    simp only [dotProduct, Fin.sum_univ_three] at hdot ⊢
    exact_mod_cast hdot
  calc
    ∑ i : Fin 3, (k i : ℂ) * fourierVelocity ePar k ψHat φHat i
      = Complex.I * ψHat * (∑ i : Fin 3, (k i : ℂ) * ((k ⨯₃ ePar) i : ℂ)) +
          φHat * (∑ i : Fin 3, (k i : ℂ) * (poloidalBasis ePar k i : ℂ)) := by
        simp only [fourierVelocity, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ by ring
    _ = 0 := by rw [h1, h2, mul_zero, mul_zero, add_zero]

/-- Solenoidality `k · wHat_k = 0` of the Fourier vorticity field (`arxiv-v1.tex:93`). -/
theorem fourierVorticity_solenoidal (ePar k : Fin 3 → ℝ) (ψHat φHat : ℂ) :
    (∑ i : Fin 3, (k i : ℂ) * fourierVorticity ePar k ψHat φHat i) = 0 := by
  have h1 : (∑ i : Fin 3, (k i : ℂ) * ((k ⨯₃ ePar) i : ℂ)) = 0 := by
    have hdot : k ⬝ᵥ (k ⨯₃ ePar) = 0 := dot_self_cross k ePar
    simp only [dotProduct, Fin.sum_univ_three] at hdot ⊢
    exact_mod_cast hdot
  have h2 : (∑ i : Fin 3, (k i : ℂ) * (poloidalBasis ePar k i : ℂ)) = 0 := by
    have hdot : poloidalBasis ePar k ⬝ᵥ k = 0 := poloidalBasis_dot_k ePar k
    rw [dotProduct_comm] at hdot
    simp only [dotProduct, Fin.sum_univ_three] at hdot ⊢
    exact_mod_cast hdot
  calc
    ∑ i : Fin 3, (k i : ℂ) * fourierVorticity ePar k ψHat φHat i
      = ψHat * (∑ i : Fin 3, (k i : ℂ) * (poloidalBasis ePar k i : ℂ)) +
          Complex.I * (waveNumberSq k : ℂ) * φHat *
            (∑ i : Fin 3, (k i : ℂ) * ((k ⨯₃ ePar) i : ℂ)) := by
        simp only [fourierVorticity, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ by ring
    _ = 0 := by rw [h1, h2, mul_zero, mul_zero, add_zero]

/-- Fourier vorticity relation `wHat_k = i (k × uHat_k)` (`arxiv-v1.tex:82,93`), proved via
the BAC-CAB vector triple product identity `k × (k × e_∥) = k_∥ k - k² e_∥`. -/
theorem fourierVorticity_eq_I_mul_cross (ePar k : Fin 3 → ℝ) (ψHat φHat : ℂ) :
    fourierVorticity ePar k ψHat φHat =
      fun i ↦ Complex.I *
        complexCross (fun j ↦ (k j : ℂ)) (fourierVelocity ePar k ψHat φHat) i := by
  ext i
  fin_cases i <;>
  · simp [fourierVorticity, fourierVelocity, complexCross, cross_apply, poloidalBasis,
      waveNumberSq, kPar, dotProduct, Fin.sum_univ_three]
    ring_nf
    simp only [Complex.I_sq]
    ring

/-- Squared Euclidean norm `|uHat_k|² = ∑ᵢ ‖uHat_k i‖² = k_⊥² (|ψHat|² + k² |φHat|²)`. -/
theorem norm_sq_fourierVelocity {ePar : Fin 3 → ℝ} (he : ePar ⬝ᵥ ePar = 1) (k : Fin 3 → ℝ)
    (ψHat φHat : ℂ) :
    (∑ i : Fin 3, Complex.normSq (fourierVelocity ePar k ψHat φHat i)) =
      kPerp ePar k ^ 2 * (Complex.normSq ψHat + waveNumber k ^ 2 * Complex.normSq φHat) := by
  have horth : (∑ i : Fin 3, (poloidalBasis ePar k i : ℝ) * (k ⨯₃ ePar) i) = 0 := by
    simpa only [dotProduct, Fin.sum_univ_three] using poloidalBasis_dot_kCrossEPar ePar k
  have hnorm1 : (∑ i : Fin 3, (poloidalBasis ePar k i : ℝ) ^ 2) =
      waveNumber k ^ 2 * kPerp ePar k ^ 2 := by
    simpa only [sq, dotProduct, Fin.sum_univ_three] using norm_sq_poloidalBasis he k
  have hnorm2 : (∑ i : Fin 3, ((k ⨯₃ ePar) i : ℝ) ^ 2) = kPerp ePar k ^ 2 := by
    simpa only [sq, dotProduct, Fin.sum_univ_three] using norm_sq_kCrossEPar he k
  have hexpand : ∀ i : Fin 3,
      Complex.normSq (fourierVelocity ePar k ψHat φHat i) =
        Complex.normSq ψHat * ((k ⨯₃ ePar) i) ^ 2 +
          Complex.normSq φHat * (poloidalBasis ePar k i) ^ 2 +
          2 * (Complex.I * ψHat * (starRingEnd ℂ) φHat).re *
            ((poloidalBasis ePar k i) * ((k ⨯₃ ePar) i)) := by
    intro i
    simp only [fourierVelocity, Complex.normSq_add, Complex.normSq_I, one_mul,
      Complex.normSq_ofReal, sq, map_mul, Complex.conj_ofReal]
    have hre : (Complex.I * ψHat * ↑((k ⨯₃ ePar) i) *
        ((starRingEnd ℂ) φHat * ↑(poloidalBasis ePar k i))).re =
        (Complex.I * ψHat * (starRingEnd ℂ) φHat).re *
          (poloidalBasis ePar k i * (k ⨯₃ ePar) i) := by
      have hmul : (Complex.I * ψHat * ↑((k ⨯₃ ePar) i) *
          ((starRingEnd ℂ) φHat * ↑(poloidalBasis ePar k i))) =
          ↑(poloidalBasis ePar k i * (k ⨯₃ ePar) i) *
            (Complex.I * ψHat * (starRingEnd ℂ) φHat) := by
        push_cast; ring
      rw [hmul, Complex.re_ofReal_mul, mul_comm]
    linarith
  simp_rw [hexpand]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    ← Finset.mul_sum, hnorm1, hnorm2, horth]
  ring

/-! ### Linear Coriolis projection, dispersion relation & canonical variables (Eqs. 5–9) -/

/-- Equivalence between the linearized rotating Euler vorticity equation
`∂_t wHat_k = 2 i Ω₀ k_∥ uHat_k` and the coupled toroidal-poloidal system
(`arxiv-v1.tex:98-100`, equations (5a)–(5b)) for `k_⊥ > 0`:
`∂_t φHat = 2 i Ω₀ (k_∥ / k²) ψHat` and `∂_t ψHat = 2 i Ω₀ k_∥ φHat`. -/
theorem coriolisLinearProjection {ePar : Fin 3 → ℝ} (he : ePar ⬝ᵥ ePar = 1) {k : Fin 3 → ℝ}
    (hk : 0 < kPerp ePar k) (Ω₀ : ℝ) (ψHat φHat dψHat dφHat : ℂ) :
    fourierVorticity ePar k dψHat dφHat =
        (fun i ↦ (2 : ℂ) * Complex.I * (Ω₀ : ℂ) * (kPar ePar k : ℂ) *
          fourierVelocity ePar k ψHat φHat i) ↔
      dφHat = (2 : ℂ) * Complex.I * (Ω₀ : ℂ) *
          ((kPar ePar k : ℂ) / (waveNumberSq k : ℂ)) * ψHat ∧
        dψHat = (2 : ℂ) * Complex.I * (Ω₀ : ℂ) * (kPar ePar k : ℂ) * φHat := by
  have hk_pos : 0 < waveNumber k := waveNumber_pos_of_kPerp_pos he hk
  have hksq_ne : (waveNumberSq k : ℂ) ≠ 0 := by
    rw [← waveNumber_sq]
    exact_mod_cast pow_ne_zero 2 hk_pos.ne'
  constructor
  · intro hvec
    have hcomb : (dψHat - (2 : ℂ) * Complex.I * (Ω₀ : ℂ) * (kPar ePar k : ℂ) * φHat) •
        (fun i ↦ (poloidalBasis ePar k i : ℂ)) +
        (Complex.I * (waveNumberSq k : ℂ) * dφHat +
          (2 : ℂ) * (Ω₀ : ℂ) * (kPar ePar k : ℂ) * ψHat) •
        (fun i ↦ ((k ⨯₃ ePar) i : ℂ)) = 0 := by
      ext i
      have hi := congr_fun hvec i
      simp only [fourierVorticity, fourierVelocity, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Pi.zero_apply] at hi ⊢
      have hi' : dψHat * ↑(poloidalBasis ePar k i) +
          Complex.I * ↑(waveNumberSq k) * dφHat * ↑((k ⨯₃ ePar) i) =
          -(2 * ↑Ω₀ * ↑(kPar ePar k) * ψHat * ↑((k ⨯₃ ePar) i)) +
          2 * Complex.I * ↑Ω₀ * ↑(kPar ePar k) * φHat * ↑(poloidalBasis ePar k i) := by
        calc
          dψHat * ↑(poloidalBasis ePar k i) +
              Complex.I * ↑(waveNumberSq k) * dφHat * ↑((k ⨯₃ ePar) i)
            = 2 * Complex.I * ↑Ω₀ * ↑(kPar ePar k) *
                (Complex.I * ψHat * ↑((k ⨯₃ ePar) i) + φHat * ↑(poloidalBasis ePar k i)) := hi
          _ = 2 * Complex.I ^ 2 * ↑Ω₀ * ↑(kPar ePar k) * ψHat * ↑((k ⨯₃ ePar) i) +
                2 * Complex.I * ↑Ω₀ * ↑(kPar ePar k) * φHat * ↑(poloidalBasis ePar k i) := by ring
          _ = -(2 * ↑Ω₀ * ↑(kPar ePar k) * ψHat * ↑((k ⨯₃ ePar) i)) +
                2 * Complex.I * ↑Ω₀ * ↑(kPar ePar k) * φHat * ↑(poloidalBasis ePar k i) := by
              rw [Complex.I_sq]; ring
      linear_combination hi'
    obtain ⟨hα, hβ⟩ := linear_comb_poloidal_toroidal_eq_zero he hk hcomb
    refine ⟨?_, sub_eq_zero.mp hα⟩
    field_simp [Complex.I_ne_zero, hksq_ne]
    calc
      dφHat * ↑(waveNumberSq k)
        = -(Complex.I ^ 2 * dφHat * ↑(waveNumberSq k)) := by rw [Complex.I_sq]; ring
      _ = -(Complex.I * (Complex.I * ↑(waveNumberSq k) * dφHat +
            2 * ↑Ω₀ * ↑(kPar ePar k) * ψHat)) +
            2 * Complex.I * ↑Ω₀ * ↑(kPar ePar k) * ψHat := by ring
      _ = 2 * Complex.I * ↑Ω₀ * ↑(kPar ePar k) * ψHat := by rw [hβ]; ring
  · rintro ⟨hdφ, hdψ⟩
    ext i
    simp only [fourierVorticity, fourierVelocity]
    rw [hdφ, hdψ]
    field_simp [hksq_ne]
    ring_nf

/-- Signed inertial wave angular frequency `ω_k = 2 Ω₀ k_∥ / k` (`arxiv-v1.tex:104`,
equation (6)). -/
noncomputable def inertialFreq (Ω₀ : ℝ) (ePar k : Fin 3 → ℝ) : ℝ :=
  2 * Ω₀ * kPar ePar k / waveNumber k

theorem inertialFreq_def (Ω₀ : ℝ) (ePar k : Fin 3 → ℝ) :
    inertialFreq Ω₀ ePar k = 2 * Ω₀ * kPar ePar k / waveNumber k := rfl

@[simp]
theorem inertialFreq_neg (Ω₀ : ℝ) (ePar k : Fin 3 → ℝ) :
    inertialFreq Ω₀ ePar (-k) = -inertialFreq Ω₀ ePar k := by
  simp only [inertialFreq, kPar_neg, waveNumber_neg]
  ring

/-- Squared inertial wave dispersion relation `ω_k² = 4 Ω₀² k_∥² / k²` (`arxiv-v1.tex:104`,
equation (6)). -/
theorem inertialFreq_sq (Ω₀ : ℝ) (ePar k : Fin 3 → ℝ) :
    inertialFreq Ω₀ ePar k ^ 2 = 4 * Ω₀ ^ 2 * kPar ePar k ^ 2 / waveNumberSq k := by
  rw [inertialFreq, ← waveNumber_sq]
  ring

/-- Second-order harmonic oscillator relation `∂_t² φHat = -ω_k² φHat` and
`∂_t² ψHat = -ω_k² ψHat` for linear inertial waves (`arxiv-v1.tex:102-104`). -/
theorem inertialWave_secondOrder_rel (Ω₀ : ℝ) (ePar k : Fin 3 → ℝ)
    (ψHat φHat dψHat dφHat d2ψHat d2φHat : ℂ)
    (hdφ : dφHat = (2 : ℂ) * Complex.I * (Ω₀ : ℂ) *
      ((kPar ePar k : ℂ) / (waveNumberSq k : ℂ)) * ψHat)
    (hdψ : dψHat = (2 : ℂ) * Complex.I * (Ω₀ : ℂ) * (kPar ePar k : ℂ) * φHat)
    (hd2φ : d2φHat = (2 : ℂ) * Complex.I * (Ω₀ : ℂ) *
      ((kPar ePar k : ℂ) / (waveNumberSq k : ℂ)) * dψHat)
    (hd2ψ : d2ψHat = (2 : ℂ) * Complex.I * (Ω₀ : ℂ) * (kPar ePar k : ℂ) * dφHat) :
    d2φHat = -((inertialFreq Ω₀ ePar k ^ 2 : ℝ) : ℂ) * φHat ∧
      d2ψHat = -((inertialFreq Ω₀ ePar k ^ 2 : ℝ) : ℂ) * ψHat := by
  rw [inertialFreq_sq]
  push_cast
  have hIsq : Complex.I ^ 2 = -1 := Complex.I_sq
  constructor
  · rw [hd2φ, hdψ]
    calc
      (2 : ℂ) * Complex.I * (Ω₀ : ℂ) * ((kPar ePar k : ℂ) / (waveNumberSq k : ℂ)) *
          ((2 : ℂ) * Complex.I * (Ω₀ : ℂ) * (kPar ePar k : ℂ) * φHat)
        = (4 : ℂ) * Complex.I ^ 2 * (Ω₀ : ℂ) ^ 2 * (kPar ePar k : ℂ) ^ 2 /
            (waveNumberSq k : ℂ) * φHat := by ring
      _ = -(4 * (Ω₀ : ℂ) ^ 2 * (kPar ePar k : ℂ) ^ 2 / (waveNumberSq k : ℂ)) * φHat := by
          rw [hIsq]; ring
  · rw [hd2ψ, hdφ]
    calc
      (2 : ℂ) * Complex.I * (Ω₀ : ℂ) * (kPar ePar k : ℂ) *
          ((2 : ℂ) * Complex.I * (Ω₀ : ℂ) * ((kPar ePar k : ℂ) / (waveNumberSq k : ℂ)) * ψHat)
        = (4 : ℂ) * Complex.I ^ 2 * (Ω₀ : ℂ) ^ 2 * (kPar ePar k : ℂ) ^ 2 /
            (waveNumberSq k : ℂ) * ψHat := by ring
      _ = -(4 * (Ω₀ : ℂ) ^ 2 * (kPar ePar k : ℂ) ^ 2 / (waveNumberSq k : ℂ)) * ψHat := by
          rw [hIsq]; ring

/-- Canonical wave amplitude variables `A_k^s = k² φHat_k - s k ψHat_k` (`arxiv-v1.tex:108`,
equation (7)). -/
noncomputable def canonicalVar (k : Fin 3 → ℝ) (ψHat φHat : ℂ) (s : Polarity) : ℂ :=
  (waveNumberSq k : ℂ) * φHat - (s.toReal : ℂ) * (waveNumber k : ℂ) * ψHat

theorem canonicalVar_def (k : Fin 3 → ℝ) (ψHat φHat : ℂ) (s : Polarity) :
    canonicalVar k ψHat φHat s =
      (waveNumberSq k : ℂ) * φHat - (s.toReal : ℂ) * (waveNumber k : ℂ) * ψHat := rfl

/-- Exact inversion of `ψHat_k` from the canonical variables `A_k^±` when `k > 0`. -/
theorem psiHat_eq_sum_canonicalVar {k : Fin 3 → ℝ} (hk : 0 < waveNumber k) (ψHat φHat : ℂ) :
    ψHat = -(1 / (2 * (waveNumber k : ℂ))) *
      Polarity.sum (fun s ↦ (s.toReal : ℂ) * canonicalVar k ψHat φHat s) := by
  have hkne : (waveNumber k : ℂ) ≠ 0 := by exact_mod_cast hk.ne'
  simp only [Polarity.sum, canonicalVar, Polarity.toReal_pos, Polarity.toReal_neg,
    Complex.ofReal_one, Complex.ofReal_neg]
  field_simp [hkne]
  ring

/-- Exact inversion of `φHat_k` from the canonical variables `A_k^±` when `k > 0`. -/
theorem phiHat_eq_sum_canonicalVar {k : Fin 3 → ℝ} (hk : 0 < waveNumber k) (ψHat φHat : ℂ) :
    φHat = (1 / (2 * (waveNumberSq k : ℂ))) *
      Polarity.sum (fun s ↦ canonicalVar k ψHat φHat s) := by
  have hksq_ne : (waveNumberSq k : ℂ) ≠ 0 := by
    rw [← waveNumber_sq]
    exact_mod_cast pow_ne_zero 2 hk.ne'
  simp only [Polarity.sum, canonicalVar, Polarity.toReal_pos, Polarity.toReal_neg,
    Complex.ofReal_one, Complex.ofReal_neg]
  field_simp [hksq_ne]
  ring

/-- Exact squared-norm identity relating canonical variables and Fourier velocity:
`k_⊥² (|A_k^+|² + |A_k^-|²) = 2 k² |uHat_k|²` (`arxiv-v1.tex:112`). -/
theorem norm_sq_canonicalVar_sum {ePar : Fin 3 → ℝ} (he : ePar ⬝ᵥ ePar = 1) (k : Fin 3 → ℝ)
    (ψHat φHat : ℂ) :
    kPerp ePar k ^ 2 *
        (Complex.normSq (canonicalVar k ψHat φHat .pos) +
          Complex.normSq (canonicalVar k ψHat φHat .neg)) =
      2 * waveNumber k ^ 2 *
        (∑ i : Fin 3, Complex.normSq (fourierVelocity ePar k ψHat φHat i)) := by
  rw [norm_sq_fourierVelocity he k ψHat φHat]
  have hpos : Complex.normSq (canonicalVar k ψHat φHat .pos) =
      Complex.normSq ((waveNumberSq k : ℂ) * φHat) +
        Complex.normSq ((waveNumber k : ℂ) * ψHat) -
        2 * ((waveNumberSq k : ℂ) * φHat * (starRingEnd ℂ) ((waveNumber k : ℂ) * ψHat)).re := by
    rw [← Complex.star_def]
    simpa [canonicalVar, Polarity.toReal_pos, sub_eq_add_neg] using
      Complex.normSq_sub ((waveNumberSq k : ℂ) * φHat) ((waveNumber k : ℂ) * ψHat)
  have hneg : Complex.normSq (canonicalVar k ψHat φHat .neg) =
      Complex.normSq ((waveNumberSq k : ℂ) * φHat) +
        Complex.normSq ((waveNumber k : ℂ) * ψHat) +
        2 * ((waveNumberSq k : ℂ) * φHat * (starRingEnd ℂ) ((waveNumber k : ℂ) * ψHat)).re := by
    have hEq : canonicalVar k ψHat φHat .neg =
        (waveNumberSq k : ℂ) * φHat + (waveNumber k : ℂ) * ψHat := by
      simp [canonicalVar, Polarity.toReal_neg]
    rw [hEq, Complex.normSq_add]
  rw [hpos, hneg]
  simp only [Complex.normSq_mul, Complex.normSq_ofReal, ← waveNumber_sq]
  ring

/-- Exact equality `|A_k^+|² + |A_k^-|² = 2 |uHat_k|²` holds when `k_∥ = 0` and `k_⊥ > 0`
(`arxiv-v1.tex:112`, equation (8)). -/
theorem norm_sq_canonicalVar_sum_of_kPar_zero {ePar : Fin 3 → ℝ} (he : ePar ⬝ᵥ ePar = 1)
    {k : Fin 3 → ℝ} (hk : 0 < kPerp ePar k) (hkPar : kPar ePar k = 0) (ψHat φHat : ℂ) :
    Complex.normSq (canonicalVar k ψHat φHat .pos) +
        Complex.normSq (canonicalVar k ψHat φHat .neg) =
      2 * (∑ i : Fin 3, Complex.normSq (fourierVelocity ePar k ψHat φHat i)) := by
  have hpyth := kPerp_sq_add_kPar_sq he k
  rw [hkPar] at hpyth
  have hksq : waveNumber k ^ 2 = kPerp ePar k ^ 2 := by linarith
  have hmain := norm_sq_canonicalVar_sum he k ψHat φHat
  rw [hksq] at hmain
  have hne : kPerp ePar k ^ 2 ≠ 0 := pow_ne_zero 2 hk.ne'
  exact mul_left_cancel₀ hne (by linarith)

/-- Counterexample to equation (8) (`|A_k^+|² + |A_k^-|² = 2 |uHat_k|²`) when `k_∥ ≠ 0`:
for `e_∥ = (0, 0, 1)`, `k = (1, 0, 1)`, `ψHat = 1`, `φHat = 0`, we have
`|A_k^+|² + |A_k^-|² = 4` whereas `2 |uHat_k|² = 2`. -/
theorem counterexample_eq8_when_kPar_ne_zero :
    let ePar : Fin 3 → ℝ := ![0, 0, 1]
    let k : Fin 3 → ℝ := ![1, 0, 1]
    Complex.normSq (canonicalVar k 1 0 .pos) + Complex.normSq (canonicalVar k 1 0 .neg) ≠
      2 * (∑ i : Fin 3, Complex.normSq (fourierVelocity ePar k 1 0 i)) := by
  intro ePar k
  have he : ePar ⬝ᵥ ePar = 1 := by
    simp [ePar, dotProduct, Fin.sum_univ_three]
  have hkPar : kPar ePar k = 1 := by
    simp [ePar, k, kPar, dotProduct, Fin.sum_univ_three]
  have hkSq : waveNumberSq k = 2 := by
    simp [k, waveNumberSq, dotProduct, Fin.sum_univ_three]
    norm_num
  have hpyth := kPerp_sq_add_kPar_sq he k
  rw [waveNumber_sq, hkSq, hkPar] at hpyth
  have hkPerpSq : kPerp ePar k ^ 2 = 1 := by linarith
  have hmain := norm_sq_canonicalVar_sum he k 1 0
  rw [hkPerpSq, one_mul, waveNumber_sq, hkSq] at hmain
  have hu : (∑ i : Fin 3, Complex.normSq (fourierVelocity ePar k 1 0 i)) = 1 := by
    rw [norm_sq_fourierVelocity he k 1 0, hkPerpSq]
    simp
  rw [hmain, hu]
  norm_num

/-- Linear diagonalization of the canonical variables (`arxiv-v1.tex:116`, equation (9)):
`∂_t A_k^s + i s ω_k A_k^s = 0`. -/
theorem canonicalVar_linear_ode (Ω₀ : ℝ) (ePar : Fin 3 → ℝ) {k : Fin 3 → ℝ}
    (hk : 0 < waveNumber k) (ψHat φHat dψHat dφHat : ℂ) (s : Polarity)
    (hdφ : dφHat = (2 : ℂ) * Complex.I * (Ω₀ : ℂ) *
      ((kPar ePar k : ℂ) / (waveNumberSq k : ℂ)) * ψHat)
    (hdψ : dψHat = (2 : ℂ) * Complex.I * (Ω₀ : ℂ) * (kPar ePar k : ℂ) * φHat) :
    canonicalVar k dψHat dφHat s +
        Complex.I * (s.toReal : ℂ) * (inertialFreq Ω₀ ePar k : ℂ) *
          canonicalVar k ψHat φHat s = 0 := by
  have hkne : (waveNumber k : ℂ) ≠ 0 := by exact_mod_cast hk.ne'
  have hksq_ne : (waveNumberSq k : ℂ) ≠ 0 := by
    rw [← waveNumber_sq]
    exact_mod_cast pow_ne_zero 2 hk.ne'
  simp only [canonicalVar, inertialFreq]
  rw [hdφ, hdψ]
  push_cast
  have hs : (s.toReal : ℂ) ^ 2 = 1 := by exact_mod_cast s.toReal_sq
  have hwsq : (waveNumberSq k : ℂ) = (waveNumber k : ℂ) ^ 2 := by
    exact_mod_cast (waveNumber_sq k).symm
  field_simp [hkne, hksq_ne]
  rw [hwsq]
  ring_nf
  rw [hs]
  ring

/-! ### Three-wave resonance condition and cascade anisotropy (Eqs. 10–12) -/

/-- Three-wave resonance condition (`arxiv-v1.tex:125-126`, equation (10)):
`s ω_k + s_p ω_p + s_q ω_q = 0` and `k + p + q = 0`. -/
def IsResonantTriad (Ω₀ : ℝ) (ePar k p q : Fin 3 → ℝ) (s sp sq : Polarity) : Prop :=
  s.toReal * inertialFreq Ω₀ ePar k + sp.toReal * inertialFreq Ω₀ ePar p +
      sq.toReal * inertialFreq Ω₀ ePar q = 0 ∧
    k + p + q = 0

/-- Equivalent wavenumber-frequency ratio condition for resonant inertial wave triads
(`arxiv-v1.tex:131`, equation (11)):
`(s_q q - s_p p) / (s ω_k) = (s k - s_q q) / (s_p ω_p) = (s_p p - s k) / (s_q ω_q)`. -/
theorem resonantTriad_ratio_eq {Ω₀ : ℝ} (hΩ : Ω₀ ≠ 0) (ePar k p q : Fin 3 → ℝ)
    (s sp sq : Polarity) (hres : IsResonantTriad Ω₀ ePar k p q s sp sq)
    (hkPar : kPar ePar k ≠ 0) (hpPar : kPar ePar p ≠ 0) (hqPar : kPar ePar q ≠ 0)
    (hk : 0 < waveNumber k) (hp : 0 < waveNumber p) (hq : 0 < waveNumber q) :
    (sq.toReal * waveNumber q - sp.toReal * waveNumber p) /
        (s.toReal * inertialFreq Ω₀ ePar k) =
      (s.toReal * waveNumber k - sq.toReal * waveNumber q) /
        (sp.toReal * inertialFreq Ω₀ ePar p) ∧
    (s.toReal * waveNumber k - sq.toReal * waveNumber q) /
        (sp.toReal * inertialFreq Ω₀ ePar p) =
      (sp.toReal * waveNumber p - s.toReal * waveNumber k) /
        (sq.toReal * inertialFreq Ω₀ ePar q) := by
  obtain ⟨hω, hvec⟩ := hres
  have hωk_ne : s.toReal * inertialFreq Ω₀ ePar k ≠ 0 := by
    simp only [inertialFreq]
    exact mul_ne_zero s.toReal_ne_zero (div_ne_zero
      (mul_ne_zero (mul_ne_zero two_ne_zero hΩ) hkPar) hk.ne')
  have hωp_ne : sp.toReal * inertialFreq Ω₀ ePar p ≠ 0 := by
    simp only [inertialFreq]
    exact mul_ne_zero sp.toReal_ne_zero (div_ne_zero
      (mul_ne_zero (mul_ne_zero two_ne_zero hΩ) hpPar) hp.ne')
  have hωq_ne : sq.toReal * inertialFreq Ω₀ ePar q ≠ 0 := by
    simp only [inertialFreq]
    exact mul_ne_zero sq.toReal_ne_zero (div_ne_zero
      (mul_ne_zero (mul_ne_zero two_ne_zero hΩ) hqPar) hq.ne')
  have hpar_sum : kPar ePar k + kPar ePar p + kPar ePar q = 0 := by
    have := congr_arg (kPar ePar) hvec
    simpa [kPar_add] using this
  have hkw : waveNumber k * inertialFreq Ω₀ ePar k +
      waveNumber p * inertialFreq Ω₀ ePar p +
      waveNumber q * inertialFreq Ω₀ ePar q = 0 := by
    simp only [inertialFreq]
    field_simp [hk.ne', hp.ne', hq.ne']
    linear_combination 2 * Ω₀ * hpar_sum
  have hs : s.toReal ^ 2 = 1 := s.toReal_sq
  have hsp : sp.toReal ^ 2 = 1 := sp.toReal_sq
  have hsq : sq.toReal ^ 2 = 1 := sq.toReal_sq
  have hωq_eq : sq.toReal * inertialFreq Ω₀ ePar q =
      -s.toReal * inertialFreq Ω₀ ePar k - sp.toReal * inertialFreq Ω₀ ePar p := by linarith
  have hqωq_eq : waveNumber q * inertialFreq Ω₀ ePar q =
      -waveNumber k * inertialFreq Ω₀ ePar k - waveNumber p * inertialFreq Ω₀ ePar p := by
    linarith
  constructor
  · rw [div_eq_div_iff hωk_ne hωp_ne]
    calc
      (sq.toReal * waveNumber q - sp.toReal * waveNumber p) * (sp.toReal * inertialFreq Ω₀ ePar p)
        = sq.toReal * waveNumber q * (sp.toReal * inertialFreq Ω₀ ePar p) -
            sp.toReal ^ 2 * waveNumber p * inertialFreq Ω₀ ePar p := by ring
      _ = sq.toReal * waveNumber q *
            (-s.toReal * inertialFreq Ω₀ ePar k - sq.toReal * inertialFreq Ω₀ ePar q) -
            1 * waveNumber p * inertialFreq Ω₀ ePar p := by rw [hωq_eq, hsp]; ring
      _ = -sq.toReal * s.toReal * waveNumber q * inertialFreq Ω₀ ePar k -
            sq.toReal ^ 2 * (waveNumber q * inertialFreq Ω₀ ePar q) -
            waveNumber p * inertialFreq Ω₀ ePar p := by ring
      _ = -sq.toReal * s.toReal * waveNumber q * inertialFreq Ω₀ ePar k -
            1 * (-waveNumber k * inertialFreq Ω₀ ePar k - waveNumber p * inertialFreq Ω₀ ePar p) -
            waveNumber p * inertialFreq Ω₀ ePar p := by rw [hsq, hqωq_eq]
      _ = s.toReal ^ 2 * waveNumber k * inertialFreq Ω₀ ePar k -
            sq.toReal * s.toReal * waveNumber q * inertialFreq Ω₀ ePar k := by rw [hs]; ring
      _ = (s.toReal * waveNumber k - sq.toReal * waveNumber q) *
            (s.toReal * inertialFreq Ω₀ ePar k) := by ring
  · rw [div_eq_div_iff hωp_ne hωq_ne]
    calc
      (s.toReal * waveNumber k - sq.toReal * waveNumber q) * (sq.toReal * inertialFreq Ω₀ ePar q)
        = s.toReal * waveNumber k * (sq.toReal * inertialFreq Ω₀ ePar q) -
            sq.toReal ^ 2 * (waveNumber q * inertialFreq Ω₀ ePar q) := by ring
      _ = s.toReal * waveNumber k *
            (-s.toReal * inertialFreq Ω₀ ePar k - sp.toReal * inertialFreq Ω₀ ePar p) -
            1 * (-waveNumber k * inertialFreq Ω₀ ePar k -
              waveNumber p * inertialFreq Ω₀ ePar p) := by
          rw [hωq_eq, hsq, hqωq_eq]
      _ = -s.toReal ^ 2 * waveNumber k * inertialFreq Ω₀ ePar k +
            waveNumber k * inertialFreq Ω₀ ePar k +
            sp.toReal ^ 2 * waveNumber p * inertialFreq Ω₀ ePar p -
            s.toReal * sp.toReal * waveNumber k * inertialFreq Ω₀ ePar p := by
          rw [hsp]; ring
      _ = (sp.toReal * waveNumber p - s.toReal * waveNumber k) *
            (sp.toReal * inertialFreq Ω₀ ePar p) := by rw [hs]; ring

/-- Local-interaction cascade anisotropy (`arxiv-v1.tex:134-139`, equation (12)):
when `k = p = q > 0` with `Ω₀ ≠ 0`, three-wave resonance either has identical polarities
`s = s_p = s_q`, forces `s_p = -s_q` with suppressed parallel transfer (`q_∥ = 0` when
`s = s_p`, or `p_∥ = 0` when `s = s_q`), or has `s_p = s_q = -s` with `k_∥ = 0`. -/
theorem local_interaction_anisotropy {Ω₀ : ℝ} (hΩ : Ω₀ ≠ 0) (ePar k p q : Fin 3 → ℝ)
    (s sp sq : Polarity) (hres : IsResonantTriad Ω₀ ePar k p q s sp sq)
    (hk_pos : 0 < waveNumber k) (hkp : waveNumber k = waveNumber p)
    (hkq : waveNumber k = waveNumber q) :
    (s = sp ∧ sp = sq) ∨
      (sp = -sq ∧ ((s = sp ∧ kPar ePar q = 0) ∨ (s = sq ∧ kPar ePar p = 0))) ∨
      (sp = sq ∧ s = -sp ∧ kPar ePar k = 0) := by
  obtain ⟨hω, hvec⟩ := hres
  have hpar_sum : kPar ePar k + kPar ePar p + kPar ePar q = 0 := by
    have := congr_arg (kPar ePar) hvec
    simpa [kPar_add] using this
  have hω' : s.toReal * kPar ePar k + sp.toReal * kPar ePar p + sq.toReal * kPar ePar q = 0 := by
    simp only [inertialFreq, ← hkp, ← hkq] at hω
    have hmul : (2 * Ω₀ / waveNumber k) *
        (s.toReal * kPar ePar k + sp.toReal * kPar ePar p + sq.toReal * kPar ePar q) = 0 := by
      linear_combination hω
    have hfac : 2 * Ω₀ / waveNumber k ≠ 0 :=
      div_ne_zero (mul_ne_zero two_ne_zero hΩ) hk_pos.ne'
    exact (mul_eq_zero.mp hmul).resolve_left hfac
  cases s <;> cases sp <;> cases sq <;>
    simp only [Polarity.toReal_pos, Polarity.toReal_neg, Polarity.neg_pos,
      Polarity.neg_neg] at hω' ⊢
  · exact Or.inl ⟨trivial, trivial⟩
  · exact Or.inr (Or.inl ⟨trivial, Or.inl ⟨trivial, by linarith⟩⟩)
  · exact Or.inr (Or.inl ⟨trivial, Or.inr ⟨trivial, by linarith⟩⟩)
  · exact Or.inr (Or.inr ⟨trivial, trivial, by linarith⟩)
  · exact Or.inr (Or.inr ⟨trivial, trivial, by linarith⟩)
  · exact Or.inr (Or.inl ⟨trivial, Or.inr ⟨trivial, by linarith⟩⟩)
  · exact Or.inr (Or.inl ⟨trivial, Or.inl ⟨trivial, by linarith⟩⟩)
  · exact Or.inl ⟨trivial, trivial⟩

end Papers.arxiv_2310_14640
