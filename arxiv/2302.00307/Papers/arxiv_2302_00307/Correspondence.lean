module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xi Wu, "Topological invariant of multilayer
   Haldane models with irregular stackings", arXiv:2302.00307 (v1),
   https://arxiv.org/abs/2302.00307v1, DOI: https://doi.org/10.1088/1361-648X/acdbf6. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_00307.Models
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Basic.Real.Sign

import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Spectral Correspondence and Multilayer Graphene Gap Closing

Formalizes the one-to-one energy-spectrum and eigenstate correspondence between anticommuting
Hamiltonians `H_G` and `H_H = H_G + H_3` with `H_3^2 = h₃^2 • 1` (`arXiv:2302.00307v1`,
Section 3.2), the zero-energy kernel splitting when `E_G = 0` and `h₃ ≠ 0`, and the exact
determinant and half-filling gap-closing condition of multilayer graphene with arbitrary chiral
nearest-layer hoppings (`arXiv:2302.00307v1`, Section 3.3) under standard Lean axioms.

## Main declarations

* `sq_add_anticomm_eq`, `eigenvector_sq_sub_of_anticomm`, `forward_eigenvector_pm`: quadratic
  Hamiltonian and eigenvector identities for anticommuting `H_G` and `H_3`.
* `signedEnergy`, `forwardEigenvec`, `signedEnergy_sq`, `tendsto_signedEnergy_zero`,
  `forward_correspondence_ne_zero`: nonzero-energy spectral correspondence `E_H = sgn(E_G)
  √(h₃^2 + E_G^2)` and nonvanishing transformed eigenstates.
* `zero_energy_ker_splitting_repair`: splitting of `ker H_G` into `H_3`-eigenspaces producing
  nonzero `H_H`-eigenvectors at eigenvalues `± h₃` when `h₃ ≠ 0`.
* `reverse_correspondence`, `signedEnergy_mem_spectrum_real_iff`,
  `spectrum_real_correspondence_iff`, `anticomm_sq_comm_and_eigen_general`: inverse eigenstate
  correspondence, real-spectrum equivalence with lower bound `h₃^2 ≤ E_H^2`, and general
  anticommuting squared-eigenvalue relation.
* `det_multilayerGrapheneGen`, `det_multilayerGrapheneGen_stacking`, `det_multilayerGraphene`,
  `det_multilayerGraphene_stacking`: exact determinant `∏ i, -(h₁ i ^ 2 + h₂ i ^ 2)` of
  `n`-layer graphene for arbitrary chiral interlayer hoppings.
* `isUnit_multilayerGrapheneGen_iff`, `zero_mem_spectrum_real_multilayerGrapheneGen_iff`,
  `zero_mem_spectrum_real_multilayerGraphene_iff`, `zero_notMem_spectrum_real_multilayerHaldaneGen`:
  invertibility, half-filling gap-closing condition `∃ i, h₁ i = 0 ∧ h₂ i = 0`, and absence of
  gap closing for gapped multilayer Haldane models.

## Source correspondence

* , , , , , ,
  , , , , ,
  : `sq_add_anticomm_eq`, `eigenvector_sq_sub_of_anticomm`,
  `forward_eigenvector_pm`, `signedEnergy`, `forwardEigenvec`, `forward_correspondence_ne_zero`,
  `zero_energy_ker_splitting_repair`, `reverse_correspondence`, `spectrum_real_correspondence_iff`,
  `anticomm_sq_comm_and_eigen_general`.
* , , , :
  `det_multilayerGrapheneGen`, `det_multilayerGrapheneGen_stacking`, `det_multilayerGraphene`,
  `isUnit_multilayerGrapheneGen_iff`, `zero_mem_spectrum_real_multilayerGrapheneGen_iff`,
  `zero_notMem_spectrum_real_multilayerHaldaneGen`.

## Formalization Notes

* In  and , setting `E_i^H := \mathrm{sgn}(E_i^G) \sqrt{h_3^2 +
  (E_i^G)^2}` and `\psi_i^H := (H_H + E_i^H)\psi_i^G` fails when `E_i^G = 0` and `h_3 ≠ 0`:
  `\mathrm{sgn}(0) = 0` violates `(E_i^H)^2 = h_3^2 + (E_i^G)^2`, and even choosing a sign `± 1`
  yields `\psi_i^H = (H_3 ± h_3)\psi_i^G = 0` whenever `\psi_i^G` lies in the `∓ h_3` eigenspace
  of `H_3`. `zero_energy_ker_splitting_repair` proves that `(H_3 + h_3)\psi_G` and
  `(H_3 - h_3)\psi_G` cannot both vanish when `h_3 ≠ 0` and `\psi_G ≠ 0`, yielding a nonzero
  eigenvector of `H_H` with eigenvalue `+h_3` or `-h_3`.
-/

public section

namespace Papers.arxiv_2302_00307

open Complex Matrix Filter

/-! ### 1. One-to-One Spectral Correspondence for Anticommuting Hamiltonians -/

section SpectralCorrespondence

private lemma sub_mul_add_smul_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (c : ℂ) :
    (A - c • (1 : Matrix ι ι ℂ)) * (A + c • (1 : Matrix ι ι ℂ)) =
      A * A - (c ^ 2) • (1 : Matrix ι ι ℂ) := by
  rw [← Algebra.algebraMap_eq_smul_one, ← Algebra.algebraMap_eq_smul_one, map_pow]
  have hc : Commute (algebraMap ℂ (Matrix ι ι ℂ) c) A := Algebra.commutes c A
  rw [Matrix.sub_mul, Matrix.mul_add, Matrix.mul_add, hc.eq, sq]
  abel

private lemma add_mul_sub_smul_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (c : ℂ) :
    (A + c • (1 : Matrix ι ι ℂ)) * (A - c • (1 : Matrix ι ι ℂ)) =
      A * A - (c ^ 2) • (1 : Matrix ι ι ℂ) := by
  rw [← Algebra.algebraMap_eq_smul_one, ← Algebra.algebraMap_eq_smul_one, map_pow]
  have hc : Commute (algebraMap ℂ (Matrix ι ι ℂ) c) A := Algebra.commutes c A
  rw [Matrix.add_mul, Matrix.mul_sub, Matrix.mul_sub, hc.eq, sq]
  abel

private lemma ofReal_sq_smul_one {ι : Type*} [DecidableEq ι] (r : ℝ) :
    ((r : ℂ) ^ 2) • (1 : Matrix ι ι ℂ) = ((r ^ 2 : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) := by
  rw [Complex.ofReal_pow]

/-- Quadratic identity `(H_G + H_3) * (H_G + H_3) = H_G * H_G + h₃^2 • 1` when `H_G` and `H_3`
anticommute and `H_3^2 = h₃^2 • 1`. -/
theorem sq_add_anticomm_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H_G H_3 : Matrix ι ι ℂ} {h₃ : ℝ}
    (hAnti : H_G * H_3 + H_3 * H_G = 0)
    (hSq : H_3 * H_3 = ((h₃ ^ 2 : ℝ) : ℂ) • (1 : Matrix ι ι ℂ)) :
    (H_G + H_3) * (H_G + H_3) = H_G * H_G + ((h₃ ^ 2 : ℝ) : ℂ) • 1 := by
  calc
    (H_G + H_3) * (H_G + H_3) =
        H_G * H_G + (H_G * H_3 + H_3 * H_G) + H_3 * H_3 := by
      rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add]; abel
    _ = H_G * H_G + ((h₃ ^ 2 : ℝ) : ℂ) • 1 := by rw [hAnti, add_zero, hSq]

/-- Any eigenvector `ψ_G` of `H_G` with real eigenvalue `E_G` satisfies both
`(H_G^2 - E_G^2 • 1) *ᵥ ψ_G = 0` and `((H_G + H_3)^2 - (h₃^2 + E_G^2) • 1) *ᵥ ψ_G = 0`. -/
theorem eigenvector_sq_sub_of_anticomm {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H_G H_3 : Matrix ι ι ℂ} {h₃ E_G : ℝ} {ψ_G : ι → ℂ}
    (hAnti : H_G * H_3 + H_3 * H_G = 0)
    (hSq : H_3 * H_3 = ((h₃ ^ 2 : ℝ) : ℂ) • (1 : Matrix ι ι ℂ))
    (hEig : (H_G - (E_G : ℂ) • 1) *ᵥ ψ_G = 0) :
    (H_G * H_G - ((E_G ^ 2 : ℝ) : ℂ) • 1) *ᵥ ψ_G = 0 ∧
      ((H_G + H_3) * (H_G + H_3) - ((h₃ ^ 2 + E_G ^ 2 : ℝ) : ℂ) • 1) *ᵥ ψ_G = 0 := by
  have h1 : (H_G * H_G - ((E_G ^ 2 : ℝ) : ℂ) • 1) *ᵥ ψ_G = 0 := by
    rw [← ofReal_sq_smul_one, ← add_mul_sub_smul_one, ← Matrix.mulVec_mulVec, hEig,
      Matrix.mulVec_zero]
  refine ⟨h1, ?_⟩
  have hmat :
      (H_G + H_3) * (H_G + H_3) - ((h₃ ^ 2 + E_G ^ 2 : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) =
        H_G * H_G - ((E_G ^ 2 : ℝ) : ℂ) • 1 := by
    rw [sq_add_anticomm_eq hAnti hSq, Complex.ofReal_add, add_smul]
    abel
  rwa [hmat]

/-- For either sign choice `s^2 = h₃^2 + E_G^2`, if `(H_G - E_G • 1) *ᵥ ψ_G = 0` then
`ψ_H := (H_G + H_3 + s • 1) *ᵥ ψ_G` satisfies `((H_G + H_3) - s • 1) *ᵥ ψ_H = 0`. -/
theorem forward_eigenvector_pm {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H_G H_3 : Matrix ι ι ℂ} {h₃ E_G s : ℝ} {ψ_G : ι → ℂ}
    (hAnti : H_G * H_3 + H_3 * H_G = 0)
    (hSq : H_3 * H_3 = ((h₃ ^ 2 : ℝ) : ℂ) • (1 : Matrix ι ι ℂ))
    (hs : s ^ 2 = h₃ ^ 2 + E_G ^ 2)
    (hEig : (H_G - (E_G : ℂ) • 1) *ᵥ ψ_G = 0) :
    ((H_G + H_3) - (s : ℂ) • 1) *ᵥ (((H_G + H_3) + (s : ℂ) • 1) *ᵥ ψ_G) = 0 := by
  rw [Matrix.mulVec_mulVec, sub_mul_add_smul_one, ofReal_sq_smul_one, hs]
  exact (eigenvector_sq_sub_of_anticomm hAnti hSq hEig).2

/-- Sign-preserving energy map `E_H = \mathrm{sgn}(E_G) \sqrt{h_3^2 + E_G^2}`. -/
noncomputable def signedEnergy (h₃ E_G : ℝ) : ℝ :=
  Real.sign E_G * Real.sqrt (h₃ ^ 2 + E_G ^ 2)

/-- Definitional expansion of `signedEnergy`. -/
theorem signedEnergy_def (h₃ E_G : ℝ) :
    signedEnergy h₃ E_G = Real.sign E_G * Real.sqrt (h₃ ^ 2 + E_G ^ 2) := by rfl

/-- Evaluation formula for `signedEnergy`. -/
@[simp, grind =]
theorem signedEnergy_apply (h₃ E_G : ℝ) :
    signedEnergy h₃ E_G = Real.sign E_G * Real.sqrt (h₃ ^ 2 + E_G ^ 2) := by rfl

private lemma sign_mul_abs_eq (x : ℝ) : Real.sign x * |x| = x := by
  rcases lt_trichotomy x 0 with hlt | rfl | hgt
  · rw [Real.sign_of_neg hlt, abs_of_neg hlt]; ring
  · simp
  · rw [Real.sign_of_pos hgt, abs_of_pos hgt]; ring

/-- For `E_G ≠ 0`, `(signedEnergy h₃ E_G)^2 = h₃^2 + E_G^2`. -/
theorem signedEnergy_sq (h₃ : ℝ) {E_G : ℝ} (hE : E_G ≠ 0) :
    (signedEnergy h₃ E_G) ^ 2 = h₃ ^ 2 + E_G ^ 2 := by
  rw [signedEnergy_def, mul_pow, Real.sq_sqrt (by positivity)]
  have hsign : (Real.sign E_G) ^ 2 = 1 := by
    rcases lt_or_gt_of_ne hE with hlt | hgt
    · rw [Real.sign_of_neg hlt]; norm_num
    · rw [Real.sign_of_pos hgt]; norm_num
  rw [hsign, one_mul]

/-- Continuity at `h₃ = 0`: `signedEnergy h₃ E_G → E_G` as `h₃ → 0` for every `E_G : ℝ`. -/
theorem tendsto_signedEnergy_zero (E_G : ℝ) :
    Tendsto (fun h₃ ↦ signedEnergy h₃ E_G) (nhds 0) (nhds E_G) := by
  have hcont : Continuous fun h₃ : ℝ ↦ Real.sign E_G * Real.sqrt (h₃ ^ 2 + E_G ^ 2) :=
    continuous_const.mul ((continuous_pow 2).add continuous_const).sqrt
  have ht := hcont.tendsto 0
  have hval : Real.sign E_G * Real.sqrt ((0 : ℝ) ^ 2 + E_G ^ 2) = E_G := by
    rw [zero_pow (by norm_num), zero_add, Real.sqrt_sq_eq_abs, sign_mul_abs_eq]
  simpa only [signedEnergy_def, hval] using ht

private lemma mul_signedEnergy_pos (h₃ : ℝ) {E_G : ℝ} (hE : E_G ≠ 0) :
    0 < E_G * signedEnergy h₃ E_G := by
  have hsign : 0 < E_G * Real.sign E_G := by
    rcases lt_or_gt_of_ne hE with hlt | hgt
    · rw [Real.sign_of_neg hlt]; nlinarith
    · rw [Real.sign_of_pos hgt]; nlinarith
  rw [signedEnergy_def, ← mul_assoc]
  exact mul_pos hsign (Real.sqrt_pos.mpr (by positivity))

private lemma add_signedEnergy_ne_zero (h₃ : ℝ) {E_G : ℝ} (hE : E_G ≠ 0) :
    E_G + signedEnergy h₃ E_G ≠ 0 := by
  intro hsum
  have heq : signedEnergy h₃ E_G = -E_G := eq_neg_of_add_eq_zero_right hsum
  have hpos := mul_signedEnergy_pos h₃ hE
  rw [heq] at hpos
  nlinarith [sq_pos_of_ne_zero hE]

/-- Equivalence between `E_H = signedEnergy h₃ E_G` (for `E_G ≠ 0`) and the inverse formula
`|h₃| < |E_H| ∧ E_G = \mathrm{sgn}(E_H) \sqrt{E_H^2 - h_3^2}`. -/
theorem eq_signedEnergy_iff (h₃ E_G E_H : ℝ) :
    (E_G ≠ 0 ∧ E_H = signedEnergy h₃ E_G) ↔
      (|h₃| < |E_H| ∧ E_G = Real.sign E_H * Real.sqrt (E_H ^ 2 - h₃ ^ 2)) := by
  constructor
  · rintro ⟨hE, rfl⟩
    have hsq : (signedEnergy h₃ E_G) ^ 2 = h₃ ^ 2 + E_G ^ 2 := signedEnergy_sq h₃ hE
    have habs : |h₃| < |signedEnergy h₃ E_G| := by
      rw [← sq_lt_sq, hsq]
      nlinarith [sq_pos_of_ne_zero hE]
    have hsign : Real.sign (signedEnergy h₃ E_G) = Real.sign E_G := by
      have hpos : 0 < Real.sqrt (h₃ ^ 2 + E_G ^ 2) := Real.sqrt_pos.mpr (by positivity)
      rcases lt_or_gt_of_ne hE with hlt | hgt
      · have hneg : signedEnergy h₃ E_G < 0 := by
          rw [signedEnergy_def, Real.sign_of_neg hlt]; linarith
        rw [Real.sign_of_neg hneg, Real.sign_of_neg hlt]
      · have hpos' : 0 < signedEnergy h₃ E_G := by
          rw [signedEnergy_def, Real.sign_of_pos hgt]; positivity
        rw [Real.sign_of_pos hpos', Real.sign_of_pos hgt]
    refine ⟨habs, ?_⟩
    rw [hsign, hsq, add_sub_cancel_left, Real.sqrt_sq_eq_abs, sign_mul_abs_eq]
  · rintro ⟨habs, rfl⟩
    have hsq_lt : h₃ ^ 2 < E_H ^ 2 := sq_lt_sq.mpr habs
    have hEH : E_H ≠ 0 := by intro h0; rw [h0, abs_zero] at habs; linarith [abs_nonneg h₃]
    have hE : Real.sign E_H * Real.sqrt (E_H ^ 2 - h₃ ^ 2) ≠ 0 := by
      refine mul_ne_zero ?_ (ne_of_gt (Real.sqrt_pos.mpr (sub_pos.mpr hsq_lt)))
      rcases lt_or_gt_of_ne hEH with hlt | hgt
      · rw [Real.sign_of_neg hlt]; norm_num
      · rw [Real.sign_of_pos hgt]; norm_num
    refine ⟨hE, ?_⟩
    have hsign : Real.sign (Real.sign E_H * Real.sqrt (E_H ^ 2 - h₃ ^ 2)) = Real.sign E_H := by
      have hpos : 0 < Real.sqrt (E_H ^ 2 - h₃ ^ 2) := Real.sqrt_pos.mpr (sub_pos.mpr hsq_lt)
      rcases lt_or_gt_of_ne hEH with hlt | hgt
      · have hneg : Real.sign E_H * Real.sqrt (E_H ^ 2 - h₃ ^ 2) < 0 := by
          rw [Real.sign_of_neg hlt]; linarith
        rw [Real.sign_of_neg hneg, Real.sign_of_neg hlt]
      · have hpos' : 0 < Real.sign E_H * Real.sqrt (E_H ^ 2 - h₃ ^ 2) := by
          rw [Real.sign_of_pos hgt]; positivity
        rw [Real.sign_of_pos hpos', Real.sign_of_pos hgt]
    have hEsq : (Real.sign E_H * Real.sqrt (E_H ^ 2 - h₃ ^ 2)) ^ 2 = E_H ^ 2 - h₃ ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (le_of_lt (sub_pos.mpr hsq_lt))]
      rcases lt_or_gt_of_ne hEH with hlt | hgt
      · rw [Real.sign_of_neg hlt]; norm_num
      · rw [Real.sign_of_pos hgt]; norm_num
    rw [signedEnergy_def, hsign, hEsq, add_sub_cancel, Real.sqrt_sq_eq_abs, sign_mul_abs_eq]

/-- Transformed eigenstate `\psi_H = (H_H + E_H \cdot 1) \psi_G` with `E_H = signedEnergy h₃ E_G`.
-/
noncomputable def forwardEigenvec {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H_H : Matrix ι ι ℂ) (h₃ E_G : ℝ) (ψ_G : ι → ℂ) : ι → ℂ :=
  (H_H + (signedEnergy h₃ E_G : ℂ) • 1) *ᵥ ψ_G

/-- Definitional expansion of `forwardEigenvec`. -/
theorem forwardEigenvec_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H_H : Matrix ι ι ℂ) (h₃ E_G : ℝ) (ψ_G : ι → ℂ) :
    forwardEigenvec H_H h₃ E_G ψ_G = (H_H + (signedEnergy h₃ E_G : ℂ) • 1) *ᵥ ψ_G := by rfl

/-- Entrywise evaluation of `forwardEigenvec`. -/
@[simp, grind =]
theorem forwardEigenvec_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H_H : Matrix ι ι ℂ) (h₃ E_G : ℝ) (ψ_G : ι → ℂ) (i : ι) :
    forwardEigenvec H_H h₃ E_G ψ_G i =
      ((H_H + (signedEnergy h₃ E_G : ℂ) • 1) *ᵥ ψ_G) i := by rfl

/-- Forward eigenstate correspondence for nonzero `E_G`: if `ψ_G ≠ 0` is an `E_G`-eigenvector of
`H_G` with `E_G ≠ 0`, then `forwardEigenvec (H_G + H_3) h₃ E_G ψ_G` is a nonzero eigenvector of
`H_G + H_3` with eigenvalue `signedEnergy h₃ E_G`. -/
theorem forward_correspondence_ne_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H_G H_3 : Matrix ι ι ℂ} {h₃ E_G : ℝ} {ψ_G : ι → ℂ}
    (hAnti : H_G * H_3 + H_3 * H_G = 0)
    (hSq : H_3 * H_3 = ((h₃ ^ 2 : ℝ) : ℂ) • (1 : Matrix ι ι ℂ))
    (hEig : (H_G - (E_G : ℂ) • 1) *ᵥ ψ_G = 0)
    (hE : E_G ≠ 0) (hψ : ψ_G ≠ 0) :
    ((H_G + H_3) - (signedEnergy h₃ E_G : ℂ) • 1) *ᵥ
      forwardEigenvec (H_G + H_3) h₃ E_G ψ_G = 0 ∧
      forwardEigenvec (H_G + H_3) h₃ E_G ψ_G ≠ 0 := by
  refine ⟨forward_eigenvector_pm hAnti hSq (signedEnergy_sq h₃ hE) hEig, ?_⟩
  intro hzero
  have hHG : H_G *ᵥ ψ_G = (E_G : ℂ) • ψ_G := by
    have hsub := congrArg (· + (E_G : ℂ) • ψ_G) hEig
    simpa [Matrix.sub_mulVec, Matrix.smul_mulVec] using hsub
  have hH3 : H_3 *ᵥ ψ_G = -(((E_G + signedEnergy h₃ E_G : ℝ) : ℂ) • ψ_G) := by
    have hexp :
        ((E_G + signedEnergy h₃ E_G : ℝ) : ℂ) • ψ_G + H_3 *ᵥ ψ_G = 0 := by
      calc
        ((E_G + signedEnergy h₃ E_G : ℝ) : ℂ) • ψ_G + H_3 *ᵥ ψ_G
            = (H_G *ᵥ ψ_G + H_3 *ᵥ ψ_G) + (signedEnergy h₃ E_G : ℂ) • ψ_G := by
          rw [hHG, Complex.ofReal_add, add_smul]; abel
        _ = forwardEigenvec (H_G + H_3) h₃ E_G ψ_G := by
          rw [forwardEigenvec_def, Matrix.add_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec,
            Matrix.one_mulVec]
        _ = 0 := hzero
    exact eq_neg_of_add_eq_zero_right hexp
  have hH3_iter :
      H_3 *ᵥ (H_3 *ᵥ ψ_G) = (((E_G + signedEnergy h₃ E_G) ^ 2 : ℝ) : ℂ) • ψ_G := by
    rw [hH3, Matrix.mulVec_neg, Matrix.mulVec_smul, hH3, smul_neg, neg_neg, smul_smul, ← sq,
      Complex.ofReal_pow]
  have hH3sq :
      ((h₃ ^ 2 : ℝ) : ℂ) • ψ_G = (((E_G + signedEnergy h₃ E_G) ^ 2 : ℝ) : ℂ) • ψ_G := by
    rw [← hH3_iter, Matrix.mulVec_mulVec, hSq, Matrix.smul_mulVec, Matrix.one_mulVec]
  have hscalar : ((h₃ ^ 2 : ℝ) : ℂ) = (((E_G + signedEnergy h₃ E_G) ^ 2 : ℝ) : ℂ) := by
    by_contra hne
    have hdiff :
        (((h₃ ^ 2 : ℝ) : ℂ) - (((E_G + signedEnergy h₃ E_G) ^ 2 : ℝ) : ℂ)) • ψ_G = 0 := by
      rw [sub_smul, hH3sq, sub_self]
    rcases smul_eq_zero.mp hdiff with h0 | hψ0
    · exact hne (sub_eq_zero.mp h0)
    · exact hψ hψ0
  have hreal : h₃ ^ 2 = (E_G + signedEnergy h₃ E_G) ^ 2 := Complex.ofReal_injective hscalar
  have hsqE := signedEnergy_sq h₃ hE
  have hprod0 : 2 * E_G * (E_G + signedEnergy h₃ E_G) = 0 := by nlinarith
  rcases mul_eq_zero.mp hprod0 with h2E | hsum
  · exact hE (by linarith)
  · exact add_signedEnergy_ne_zero h₃ hE hsum

/-- Zero-energy kernel splitting when `E_G = 0`: if `H_G *ᵥ ψ_G = 0`, then
`ψ_plus := (H_3 + h₃ • 1) *ᵥ ψ_G` and `ψ_minus := (H_3 - h₃ • 1) *ᵥ ψ_G` satisfy
`((H_G + H_3) - h₃ • 1) *ᵥ ψ_plus = 0`, `((H_G + H_3) - (-h₃) • 1) *ᵥ ψ_minus = 0`, and
`2 • ((h₃ : ℂ) • ψ_G) = ψ_plus - ψ_minus`. In particular, whenever `h₃ ≠ 0` and `ψ_G ≠ 0`, at
least one of `ψ_plus` or `ψ_minus` is nonzero, providing an eigenvector of `H_G + H_3` with
eigenvalue `E_H ∈ {h₃, -h₃}` satisfying `E_H^2 = h₃^2 + 0^2`. -/
theorem zero_energy_ker_splitting_repair {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H_G H_3 : Matrix ι ι ℂ} {h₃ : ℝ} {ψ_G : ι → ℂ}
    (hAnti : H_G * H_3 + H_3 * H_G = 0)
    (hSq : H_3 * H_3 = ((h₃ ^ 2 : ℝ) : ℂ) • (1 : Matrix ι ι ℂ))
    (hKer : H_G *ᵥ ψ_G = 0) :
    let ψ_plus := (H_3 + (h₃ : ℂ) • 1) *ᵥ ψ_G
    let ψ_minus := (H_3 - (h₃ : ℂ) • 1) *ᵥ ψ_G
    ((H_G + H_3) - (h₃ : ℂ) • 1) *ᵥ ψ_plus = 0 ∧
      ((H_G + H_3) - ((-h₃ : ℝ) : ℂ) • 1) *ᵥ ψ_minus = 0 ∧
      (2 : ℂ) • ((h₃ : ℂ) • ψ_G) = ψ_plus - ψ_minus ∧
      (h₃ ≠ 0 → ψ_G ≠ 0 →
        ∃ (E_H : ℝ) (ψ_H : ι → ℂ),
          E_H ^ 2 = h₃ ^ 2 + 0 ^ 2 ∧ ψ_H ≠ 0 ∧ ((H_G + H_3) - (E_H : ℂ) • 1) *ᵥ ψ_H = 0) := by
  dsimp only
  have hHG_H3 : H_G *ᵥ (H_3 *ᵥ ψ_G) = 0 := by
    have hmul : H_G * H_3 = -(H_3 * H_G) := eq_neg_of_add_eq_zero_left hAnti
    rw [Matrix.mulVec_mulVec, hmul, Matrix.neg_mulVec, ← Matrix.mulVec_mulVec, hKer,
      Matrix.mulVec_zero, neg_zero]
  have hplus_eig :
      ((H_G + H_3) - (h₃ : ℂ) • 1) *ᵥ ((H_3 + (h₃ : ℂ) • 1) *ᵥ ψ_G) = 0 := by
    have hsplit : (H_G + H_3) - (h₃ : ℂ) • (1 : Matrix ι ι ℂ) = H_G + (H_3 - (h₃ : ℂ) • 1) := by
      abel
    rw [hsplit, Matrix.add_mulVec]
    have hleft : H_G *ᵥ ((H_3 + (h₃ : ℂ) • 1) *ᵥ ψ_G) = 0 := by
      rw [Matrix.add_mulVec, Matrix.mulVec_add, hHG_H3, Matrix.smul_mulVec, Matrix.one_mulVec,
        Matrix.mulVec_smul, hKer, smul_zero, add_zero]
    rw [hleft, zero_add, Matrix.mulVec_mulVec, sub_mul_add_smul_one, ofReal_sq_smul_one, hSq,
      sub_self, Matrix.zero_mulVec]
  have hminus_eig :
      ((H_G + H_3) - ((-h₃ : ℝ) : ℂ) • 1) *ᵥ ((H_3 - (h₃ : ℂ) • 1) *ᵥ ψ_G) = 0 := by
    have hsplit :
        (H_G + H_3) - ((-h₃ : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) = H_G + (H_3 + (h₃ : ℂ) • 1) := by
      rw [Complex.ofReal_neg, neg_smul, sub_neg_eq_add]; abel
    rw [hsplit, Matrix.add_mulVec]
    have hleft : H_G *ᵥ ((H_3 - (h₃ : ℂ) • 1) *ᵥ ψ_G) = 0 := by
      rw [Matrix.sub_mulVec, Matrix.mulVec_sub, hHG_H3, Matrix.smul_mulVec, Matrix.one_mulVec,
        Matrix.mulVec_smul, hKer, smul_zero, sub_zero]
    rw [hleft, zero_add, Matrix.mulVec_mulVec, add_mul_sub_smul_one, ofReal_sq_smul_one, hSq,
      sub_self, Matrix.zero_mulVec]
  have hdiff :
      (2 : ℂ) • ((h₃ : ℂ) • ψ_G) =
        (H_3 + (h₃ : ℂ) • 1) *ᵥ ψ_G - (H_3 - (h₃ : ℂ) • 1) *ᵥ ψ_G := by
    rw [Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, two_smul]
    abel
  refine ⟨hplus_eig, hminus_eig, hdiff, fun hh₃ hψ ↦ ?_⟩
  have hne : (H_3 + (h₃ : ℂ) • 1) *ᵥ ψ_G - (H_3 - (h₃ : ℂ) • 1) *ᵥ ψ_G ≠ 0 := by
    rw [← hdiff]
    refine smul_ne_zero (by norm_num) (smul_ne_zero ?_ hψ)
    exact Complex.ofReal_ne_zero.mpr hh₃
  by_cases hp : (H_3 + (h₃ : ℂ) • 1) *ᵥ ψ_G = 0
  · refine ⟨-h₃, (H_3 - (h₃ : ℂ) • 1) *ᵥ ψ_G, by ring, ?_, hminus_eig⟩
    intro hm
    apply hne
    rw [hp, hm, sub_zero]
  · exact ⟨h₃, (H_3 + (h₃ : ℂ) • 1) *ᵥ ψ_G, by ring, hp, hplus_eig⟩

/-- Inverse eigenstate correspondence: if `ψ_H ≠ 0` satisfies `((H_G + H_3) - E_H • 1) *ᵥ ψ_H = 0`
and `h₃^2 + E_G^2 = E_H^2`, then `ψ_G := (H_G + E_G • 1) *ᵥ ψ_H` satisfies
`(H_G - E_G • 1) *ᵥ ψ_G = 0`, and whenever `E_G ≠ 0` and `E_H = signedEnergy h₃ E_G` we also have
`ψ_G ≠ 0`. -/
theorem reverse_correspondence {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H_G H_3 : Matrix ι ι ℂ} {h₃ E_G E_H : ℝ} {ψ_H : ι → ℂ}
    (hAnti : H_G * H_3 + H_3 * H_G = 0)
    (hSq : H_3 * H_3 = ((h₃ ^ 2 : ℝ) : ℂ) • (1 : Matrix ι ι ℂ))
    (hEig : ((H_G + H_3) - (E_H : ℂ) • 1) *ᵥ ψ_H = 0)
    (hψ : ψ_H ≠ 0)
    (hEnergy : h₃ ^ 2 + E_G ^ 2 = E_H ^ 2) :
    (H_G - (E_G : ℂ) • 1) *ᵥ ((H_G + (E_G : ℂ) • 1) *ᵥ ψ_H) = 0 ∧
      (E_G ≠ 0 → E_H = signedEnergy h₃ E_G → (H_G + (E_G : ℂ) • 1) *ᵥ ψ_H ≠ 0) := by
  have hsq_eq :
      H_G * H_G - ((E_G ^ 2 : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) =
        (H_G + H_3) * (H_G + H_3) - ((E_H ^ 2 : ℝ) : ℂ) • 1 := by
    rw [sq_add_anticomm_eq hAnti hSq, ← hEnergy, Complex.ofReal_add, add_smul]
    abel
  have h1 : (H_G - (E_G : ℂ) • 1) *ᵥ ((H_G + (E_G : ℂ) • 1) *ᵥ ψ_H) = 0 := by
    rw [Matrix.mulVec_mulVec, sub_mul_add_smul_one, ofReal_sq_smul_one, hsq_eq,
      ← ofReal_sq_smul_one, ← add_mul_sub_smul_one, ← Matrix.mulVec_mulVec, hEig,
      Matrix.mulVec_zero]
  refine ⟨h1, fun hE hEH hzero ↦ ?_⟩
  have hHH : (H_G + H_3) *ᵥ ψ_H = (E_H : ℂ) • ψ_H := by
    have hsub := congrArg (· + (E_H : ℂ) • ψ_H) hEig
    simpa [Matrix.sub_mulVec, Matrix.smul_mulVec] using hsub
  have hHG : H_G *ᵥ ψ_H = -((E_G : ℂ) • ψ_H) := by
    have hsub := congrArg (· - (E_G : ℂ) • ψ_H) hzero
    simpa [Matrix.add_mulVec, Matrix.smul_mulVec] using hsub
  have hH3 : H_3 *ᵥ ψ_H = ((E_H + E_G : ℝ) : ℂ) • ψ_H := by
    have hsum : H_G *ᵥ ψ_H + H_3 *ᵥ ψ_H = (E_H : ℂ) • ψ_H := by
      rwa [Matrix.add_mulVec] at hHH
    rw [hHG] at hsum
    have hadd := congrArg ((E_G : ℂ) • ψ_H + ·) hsum
    simp only [add_neg_cancel_left] at hadd
    rw [hadd, Complex.ofReal_add, add_smul, add_comm]
  have hH3_iter : H_3 *ᵥ (H_3 *ᵥ ψ_H) = (((E_H + E_G) ^ 2 : ℝ) : ℂ) • ψ_H := by
    rw [hH3, Matrix.mulVec_smul, hH3, smul_smul, ← sq, Complex.ofReal_pow]
  have hH3sq : ((h₃ ^ 2 : ℝ) : ℂ) • ψ_H = (((E_H + E_G) ^ 2 : ℝ) : ℂ) • ψ_H := by
    rw [← hH3_iter, Matrix.mulVec_mulVec, hSq, Matrix.smul_mulVec, Matrix.one_mulVec]
  have hscalar : ((h₃ ^ 2 : ℝ) : ℂ) = (((E_H + E_G) ^ 2 : ℝ) : ℂ) := by
    by_contra hne
    have hdiff : (((h₃ ^ 2 : ℝ) : ℂ) - (((E_H + E_G) ^ 2 : ℝ) : ℂ)) • ψ_H = 0 := by
      rw [sub_smul, hH3sq, sub_self]
    rcases smul_eq_zero.mp hdiff with h0 | hψ0
    · exact hne (sub_eq_zero.mp h0)
    · exact hψ hψ0
  have hreal : h₃ ^ 2 = (E_H + E_G) ^ 2 := Complex.ofReal_injective hscalar
  have hprod0 : 2 * E_G * (E_H + E_G) = 0 := by nlinarith
  rcases mul_eq_zero.mp hprod0 with h2E | hsum
  · exact hE (by linarith)
  · apply add_signedEnergy_ne_zero h₃ hE
    rw [← hEH]; linarith

/-- Real-spectrum membership equivalence for nonzero `E_G`: `signedEnergy h₃ E_G ∈ spectrum ℝ
(H_G + H_3) ↔ E_G ∈ spectrum ℝ H_G`. -/
theorem signedEnergy_mem_spectrum_real_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H_G H_3 : Matrix ι ι ℂ} {h₃ : ℝ}
    (hAnti : H_G * H_3 + H_3 * H_G = 0)
    (hSq : H_3 * H_3 = ((h₃ ^ 2 : ℝ) : ℂ) • (1 : Matrix ι ι ℂ))
    {E_G : ℝ} (hE : E_G ≠ 0) :
    signedEnergy h₃ E_G ∈ spectrum ℝ (H_G + H_3) ↔ E_G ∈ spectrum ℝ H_G := by
  rw [mem_spectrum_real_iff_det_sub_eq_zero, mem_spectrum_real_iff_det_sub_eq_zero,
    ← Matrix.exists_mulVec_eq_zero_iff, ← Matrix.exists_mulVec_eq_zero_iff]
  constructor
  · rintro ⟨ψ_H, hψ_H, hEig⟩
    rcases reverse_correspondence hAnti hSq hEig hψ_H (signedEnergy_sq h₃ hE).symm with
      ⟨hEig_G, hne_G⟩
    exact ⟨(H_G + (E_G : ℂ) • 1) *ᵥ ψ_H, hne_G hE rfl, hEig_G⟩
  · rintro ⟨ψ_G, hψ_G, hEig⟩
    rcases forward_correspondence_ne_zero hAnti hSq hEig hE hψ_G with ⟨hEig_H, hne_H⟩
    exact ⟨forwardEigenvec (H_G + H_3) h₃ E_G ψ_G, hne_H, hEig_H⟩

/-- Full real-spectrum correspondence when `H_G` is Hermitian: every `E_H ∈ spectrum ℝ (H_G + H_3)`
satisfies `h₃^2 ≤ E_H^2`, and for every `E_G ≠ 0`, `signedEnergy h₃ E_G ∈ spectrum ℝ (H_G + H_3) ↔
E_G ∈ spectrum ℝ H_G`. -/
theorem spectrum_real_correspondence_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H_G H_3 : Matrix ι ι ℂ} {h₃ : ℝ}
    (hAnti : H_G * H_3 + H_3 * H_G = 0)
    (hSq : H_3 * H_3 = ((h₃ ^ 2 : ℝ) : ℂ) • (1 : Matrix ι ι ℂ))
    (hHerm : H_G.IsHermitian) :
    (∀ E_H ∈ spectrum ℝ (H_G + H_3), h₃ ^ 2 ≤ E_H ^ 2) ∧
      (∀ {E_G : ℝ}, E_G ≠ 0 →
        (signedEnergy h₃ E_G ∈ spectrum ℝ (H_G + H_3) ↔ E_G ∈ spectrum ℝ H_G)) := by
  refine ⟨fun E_H hMem ↦ ?_, fun hE ↦ signedEnergy_mem_spectrum_real_iff hAnti hSq hE⟩
  rw [mem_spectrum_real_iff_det_sub_eq_zero, ← Matrix.exists_mulVec_eq_zero_iff] at hMem
  rcases hMem with ⟨ψ, hψ, hEig⟩
  have hHHsq : ((H_G + H_3) * (H_G + H_3) - ((E_H ^ 2 : ℝ) : ℂ) • 1) *ᵥ ψ = 0 := by
    rw [← ofReal_sq_smul_one, ← add_mul_sub_smul_one, ← Matrix.mulVec_mulVec, hEig,
      Matrix.mulVec_zero]
  have hHGsq : (H_G * H_G) *ᵥ ψ = ((E_H ^ 2 - h₃ ^ 2 : ℝ) : ℂ) • ψ := by
    have h1 : (H_G * H_G - ((E_H ^ 2 - h₃ ^ 2 : ℝ) : ℂ) • (1 : Matrix ι ι ℂ)) *ᵥ ψ = 0 := by
      have hmat :
          H_G * H_G - ((E_H ^ 2 - h₃ ^ 2 : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) =
            (H_G + H_3) * (H_G + H_3) - ((E_H ^ 2 : ℝ) : ℂ) • 1 := by
        rw [sq_add_anticomm_eq hAnti hSq, Complex.ofReal_sub, sub_smul]
        abel
      rwa [hmat]
    have hadd := congrArg (· + ((E_H ^ 2 - h₃ ^ 2 : ℝ) : ℂ) • ψ) h1
    simpa [Matrix.sub_mulVec, Matrix.smul_mulVec] using hadd
  have hinner :
      star (H_G *ᵥ ψ) ⬝ᵥ (H_G *ᵥ ψ) =
        ((E_H ^ 2 - h₃ ^ 2 : ℝ) : ℂ) * (star ψ ⬝ᵥ ψ) := by
    calc
      star (H_G *ᵥ ψ) ⬝ᵥ (H_G *ᵥ ψ)
          = (star ψ ᵥ* H_Gᴴ) ⬝ᵥ (H_G *ᵥ ψ) := by rw [Matrix.star_mulVec]
      _ = star ψ ⬝ᵥ (H_Gᴴ *ᵥ (H_G *ᵥ ψ)) := (Matrix.dotProduct_mulVec (star ψ) H_Gᴴ (H_G *ᵥ ψ)).symm
      _ = star ψ ⬝ᵥ ((H_Gᴴ * H_G) *ᵥ ψ) := by rw [Matrix.mulVec_mulVec]
      _ = star ψ ⬝ᵥ ((H_G * H_G) *ᵥ ψ) := by rw [hHerm.eq]
      _ = star ψ ⬝ᵥ (((E_H ^ 2 - h₃ ^ 2 : ℝ) : ℂ) • ψ) := by rw [hHGsq]
      _ = ((E_H ^ 2 - h₃ ^ 2 : ℝ) : ℂ) * (star ψ ⬝ᵥ ψ) := by rw [dotProduct_smul, smul_eq_mul]
  have hre :
      (∑ i : ι, Complex.normSq ((H_G *ᵥ ψ) i)) =
        (E_H ^ 2 - h₃ ^ 2) * ∑ i : ι, Complex.normSq (ψ i) := by
    have hre' := congrArg Complex.re hinner
    have hdot_norm : ∀ v : ι → ℂ, (star v ⬝ᵥ v).re = ∑ i : ι, Complex.normSq (v i) := by
      intro v
      simp only [dotProduct, Pi.star_apply, Complex.re_sum, Complex.star_def,
        Complex.normSq_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [sub_eq_add_neg]
    rw [hdot_norm, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      hdot_norm] at hre'
    exact hre'
  have hsum_pos : 0 < ∑ i : ι, Complex.normSq (ψ i) := by
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hψ
    exact Finset.sum_pos' (fun i _ ↦ Complex.normSq_nonneg (ψ i))
      ⟨i₀, Finset.mem_univ i₀, Complex.normSq_pos.mpr hi₀⟩
  have hnonneg : 0 ≤ (E_H ^ 2 - h₃ ^ 2) * ∑ i : ι, Complex.normSq (ψ i) := by
    rw [← hre]
    exact Finset.sum_nonneg fun i _ ↦ Complex.normSq_nonneg ((H_G *ᵥ ψ) i)
  have hsub_nonneg : 0 ≤ E_H ^ 2 - h₃ ^ 2 := nonneg_of_mul_nonneg_left hnonneg hsum_pos
  linarith

/-- General anticommuting remark without `H_3^2 = h₃^2 • 1`: if `H_G * H_3 + H_3 * H_G = 0`, then
`H_G` commutes with `H_3 * H_3` and every `E_H`-eigenvector `ψ_H` of `H_G + H_3` satisfies
`(H_G * H_G + H_3 * H_3 - E_H^2 • 1) *ᵥ ψ_H = 0`. -/
theorem anticomm_sq_comm_and_eigen_general {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H_G H_3 : Matrix ι ι ℂ} {E_H : ℝ} {ψ_H : ι → ℂ}
    (hAnti : H_G * H_3 + H_3 * H_G = 0) :
    Commute H_G (H_3 * H_3) ∧
      (((H_G + H_3) - (E_H : ℂ) • 1) *ᵥ ψ_H = 0 →
        (H_G * H_G + H_3 * H_3 - ((E_H ^ 2 : ℝ) : ℂ) • 1) *ᵥ ψ_H = 0) := by
  have hcomm : Commute H_G (H_3 * H_3) := by
    rw [Commute, SemiconjBy]
    have h1 : H_G * H_3 = -(H_3 * H_G) := eq_neg_of_add_eq_zero_left hAnti
    calc
      H_G * (H_3 * H_3) = (H_G * H_3) * H_3 := (Matrix.mul_assoc H_G H_3 H_3).symm
      _ = (-(H_3 * H_G)) * H_3 := by rw [h1]
      _ = -(H_3 * (H_G * H_3)) := by rw [Matrix.neg_mul, Matrix.mul_assoc]
      _ = -(H_3 * (-(H_3 * H_G))) := by rw [h1]
      _ = (H_3 * H_3) * H_G := by rw [Matrix.mul_neg, neg_neg, Matrix.mul_assoc]
  refine ⟨hcomm, fun hEig ↦ ?_⟩
  have hsq :
      H_G * H_G + H_3 * H_3 - ((E_H ^ 2 : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) =
        (H_G + H_3) * (H_G + H_3) - ((E_H : ℂ) ^ 2) • 1 := by
    rw [ofReal_sq_smul_one, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add]
    have hsum :
        H_G * H_G + H_G * H_3 + (H_3 * H_G + H_3 * H_3) =
          H_G * H_G + (H_G * H_3 + H_3 * H_G) + H_3 * H_3 := by abel
    rw [hsum, hAnti, add_zero]
  rw [hsq, ← add_mul_sub_smul_one, ← Matrix.mulVec_mulVec, hEig, Matrix.mulVec_zero]

end SpectralCorrespondence

/-! ### 2. Gap Closing Condition of Multilayer Graphene -/

section MultilayerGrapheneGap

private def layerSplitEquiv (m : ℕ) : Fin 2 ⊕ (Fin m × Fin 2) ≃ Fin (m + 1) × Fin 2 where
  toFun
    | Sum.inl a => (0, a)
    | Sum.inr (i, a) => (i.succ, a)
  invFun p := Fin.cases (Sum.inl p.2) (fun i ↦ Sum.inr (i, p.2)) p.1
  left_inv x := by
    rcases x with a | ⟨i, a⟩ <;> simp
  right_inv p := by
    rcases p with ⟨k, a⟩
    refine Fin.cases ?_ ?_ k <;> simp

private lemma det_monolayerHaldane_zero (h₁ h₂ : ℝ) :
    (monolayerHaldane h₁ h₂ 0).det = -(((h₁ : ℂ) ^ 2 + (h₂ : ℂ) ^ 2)) := by
  rw [monolayerHaldane_eq, Matrix.det_fin_two]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    Complex.ofReal_zero, zero_mul, neg_zero, zero_sub]
  linear_combination ((h₂ : ℂ) ^ 2) * Complex.I_sq

private lemma multilayerGrapheneGen_submatrix_layerSplitEquiv (m : ℕ) (h₁ h₂ : Fin (m + 1) → ℝ)
    (t : Fin ((m + 1) - 1) → Matrix (Fin 2) (Fin 2) ℂ) :
    (multilayerGrapheneGen (m + 1) h₁ h₂ t).submatrix (layerSplitEquiv m) (layerSplitEquiv m) =
      Matrix.fromBlocks
        (monolayerHaldane (h₁ 0) (h₂ 0) 0)
        (Matrix.of fun a (j, b) ↦
          if hj : (j : ℕ) = 0 then (t ⟨0, by rw [Nat.add_sub_cancel]; omega⟩)ᵀ a b else 0)
        (Matrix.of fun (i, a) b ↦
          if hi : (i : ℕ) = 0 then (t ⟨0, by rw [Nat.add_sub_cancel]; omega⟩) a b else 0)
        (multilayerGrapheneGen m (fun i ↦ h₁ i.succ) (fun i ↦ h₂ i.succ)
          (fun i ↦ t ⟨(i : ℕ) + 1, by rw [Nat.add_sub_cancel]; omega⟩)) := by
  ext (a | ⟨i, a⟩) (b | ⟨j, b⟩)
  · simp [layerSplitEquiv, multilayerGrapheneGen_def, multilayerBlockHam_apply,
      blockDiagLayers_apply, tridiagHoppingMatrix_apply]
  · simp only [Matrix.submatrix_apply, layerSplitEquiv, Equiv.coe_fn_mk,
      Matrix.fromBlocks_apply₁₂, Matrix.of_apply, multilayerGrapheneGen_def,
      multilayerBlockHam_apply, blockDiagLayers_apply, tridiagHoppingMatrix_apply,
      Fin.val_zero, Fin.val_succ]
    have hdiag : ¬ ((0 : Fin (m + 1)) = j.succ) := by simp [Fin.ext_iff]
    have h1 : ¬ ((j : ℕ) + 1 + 1 = 0) := Nat.succ_ne_zero _
    simp only [hdiag, ↓reduceIte, zero_add, h1, ↓reduceDIte]
    by_cases hj : (j : ℕ) = 0
    · have h2 : 0 + 1 = (j : ℕ) + 1 := by omega
      simp only [h2, ↓reduceDIte, hj]
    · simp [hj]
  · simp only [Matrix.submatrix_apply, layerSplitEquiv, Equiv.coe_fn_mk,
      Matrix.fromBlocks_apply₂₁, Matrix.of_apply, multilayerGrapheneGen_def,
      multilayerBlockHam_apply, blockDiagLayers_apply, tridiagHoppingMatrix_apply,
      Fin.val_zero, Fin.val_succ]
    have hdiag : ¬ (i.succ = (0 : Fin (m + 1))) := by simp [Fin.ext_iff]
    simp only [hdiag, ↓reduceIte, zero_add]
    by_cases hi : (i : ℕ) = 0
    · have h1 : 0 + 1 = (i : ℕ) + 1 := by omega
      simp only [h1, ↓reduceDIte, hi]
    · simp [hi]
  · simp only [Matrix.submatrix_apply, layerSplitEquiv, Equiv.coe_fn_mk,
      Matrix.fromBlocks_apply₂₂, multilayerGrapheneGen_def, multilayerBlockHam_apply,
      blockDiagLayers_apply, tridiagHoppingMatrix_apply, Fin.succ_inj, Fin.val_succ]
    congr 1
    split_ifs <;> first | rfl | omega

/-- Exact determinant of `n`-layer graphene `multilayerGrapheneGen n h₁ h₂ t` for arbitrary
layer-dependent `(h₁, h₂)` and chiral nearest-layer hoppings `t i = interlayerHopping u v` with
`u = 0 ∨ v = 0`: the interlayer hoppings do not affect the determinant at zero energy. -/
theorem det_multilayerGrapheneGen (n : ℕ) (h₁ h₂ : Fin n → ℝ)
    {t : Fin (n - 1) → Matrix (Fin 2) (Fin 2) ℂ}
    (ht : ∀ i, ∃ u v : ℂ, (u = 0 ∨ v = 0) ∧ t i = interlayerHopping u v) :
    (multilayerGrapheneGen n h₁ h₂ t).det =
      ∏ i : Fin n, -(((h₁ i : ℂ) ^ 2 + (h₂ i : ℂ) ^ 2)) := by
  induction n with
  | zero =>
    rw [Matrix.det_isEmpty]
    simp
  | succ m ih =>
    rcases m with _ | k
    · let e : Fin 2 ≃ Fin 1 × Fin 2 :=
        { toFun := fun a ↦ (0, a)
          invFun := fun p ↦ p.2
          left_inv := fun _ ↦ rfl
          right_inv := fun ⟨i, a⟩ ↦ by rw [Fin.eq_zero i] }
      have hsub :
          (multilayerGrapheneGen 1 h₁ h₂ t).submatrix e e = monolayerHaldane (h₁ 0) (h₂ 0) 0 := by
        ext a b
        simp [e, multilayerGrapheneGen_def, multilayerBlockHam_apply, blockDiagLayers_apply,
          tridiagHoppingMatrix_apply]
      rw [← Matrix.det_submatrix_equiv_self e, hsub, det_monolayerHaldane_zero, Fin.prod_univ_one]
    · let t₀ : Matrix (Fin 2) (Fin 2) ℂ := t ⟨0, by omega⟩
      let A : Matrix (Fin 2) (Fin 2) ℂ := monolayerHaldane (h₁ 0) (h₂ 0) 0
      let B : Matrix (Fin 2) (Fin (k + 1) × Fin 2) ℂ :=
        Matrix.of fun a (j, b) ↦ if (j : ℕ) = 0 then t₀ᵀ a b else 0
      let C : Matrix (Fin (k + 1) × Fin 2) (Fin 2) ℂ :=
        Matrix.of fun (i, a) b ↦ if (i : ℕ) = 0 then t₀ a b else 0
      let D : Matrix (Fin (k + 1) × Fin 2) (Fin (k + 1) × Fin 2) ℂ :=
        multilayerGrapheneGen (k + 1) (fun i ↦ h₁ i.succ) (fun i ↦ h₂ i.succ)
          (fun i ↦ t ⟨(i : ℕ) + 1, by omega⟩)
      have hblocks :
          (multilayerGrapheneGen (k + 1 + 1) h₁ h₂ t).submatrix
              (layerSplitEquiv (k + 1)) (layerSplitEquiv (k + 1)) = Matrix.fromBlocks A B C D :=
        multilayerGrapheneGen_submatrix_layerSplitEquiv (k + 1) h₁ h₂ t
      rw [← Matrix.det_submatrix_equiv_self (layerSplitEquiv (k + 1)), hblocks,
        Fin.prod_univ_succ]
      obtain ⟨u, v, huv, ht0⟩ := ht ⟨0, by omega⟩
      have ht0' : t₀ = interlayerHopping u v := ht0
      by_cases h0 : h₁ 0 = 0 ∧ h₂ 0 = 0
      · rcases h0 with ⟨hh1, hh2⟩
        have hA0 : A = 0 := by
          ext a b
          fin_cases a <;> fin_cases b <;> simp [A, hh1, hh2, monolayerHaldane_eq]
        have hrhs0 : -(((h₁ 0 : ℂ) ^ 2 + (h₂ 0 : ℂ) ^ 2)) = 0 := by simp [hh1, hh2]
        rw [hrhs0, zero_mul, hA0]
        rcases huv with rfl | rfl
        · refine Matrix.det_eq_zero_of_row_eq_zero (Sum.inl 1) fun col ↦ ?_
          rcases col with b | ⟨j, b⟩
          · simp
          · simp only [Matrix.fromBlocks_apply₁₂, B, Matrix.of_apply, ht0',
              transpose_interlayerHopping, interlayerHopping_apply]
            split_ifs
            · fin_cases b <;> simp
            · rfl
        · refine Matrix.det_eq_zero_of_row_eq_zero (Sum.inl 0) fun col ↦ ?_
          rcases col with b | ⟨j, b⟩
          · simp
          · simp only [Matrix.fromBlocks_apply₁₂, B, Matrix.of_apply, ht0',
              transpose_interlayerHopping, interlayerHopping_apply]
            split_ifs
            · fin_cases b <;> simp
            · rfl
      · have hdetA : A.det = -(((h₁ 0 : ℂ) ^ 2 + (h₂ 0 : ℂ) ^ 2)) :=
          det_monolayerHaldane_zero (h₁ 0) (h₂ 0)
        have hpos_real : 0 < h₁ 0 ^ 2 + h₂ 0 ^ 2 := by
          by_contra hle
          push Not at hle
          apply h0
          exact ⟨by nlinarith [sq_nonneg (h₁ 0), sq_nonneg (h₂ 0)],
            by nlinarith [sq_nonneg (h₁ 0), sq_nonneg (h₂ 0)]⟩
        have hdetA_ne : A.det ≠ 0 := by
          rw [hdetA, neg_ne_zero]
          have hcast : ((h₁ 0 ^ 2 + h₂ 0 ^ 2 : ℝ) : ℂ) ≠ 0 :=
            Complex.ofReal_ne_zero.mpr (ne_of_gt hpos_real)
          simpa using hcast
        have hunitA : IsUnit A := (Matrix.isUnit_iff_isUnit_det A).mpr (Ne.isUnit hdetA_ne)
        let _ : Invertible A := hunitA.invertible
        have hinvA : ⅟A = (-A.det)⁻¹ • A := by
          refine invOf_eq_right_inv ?_
          have hAsq : A * A = (-A.det) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
            rw [hdetA, neg_neg]
            ext a b
            simp only [A, monolayerHaldane_eq]
            fin_cases a <;> fin_cases b <;>
              simp [Matrix.mul_apply, Fin.sum_univ_two] <;>
              linear_combination -((h₂ 0 : ℂ) ^ 2) * Complex.I_sq
          rw [Matrix.mul_smul, hAsq, smul_smul, inv_mul_cancel₀ (neg_ne_zero.mpr hdetA_ne),
            one_smul]
        have hschur0 : C * ⅟A * B = 0 := by
          rw [hinvA, Matrix.mul_smul, Matrix.smul_mul]
          suffices hCAB : C * A * B = 0 by rw [hCAB, smul_zero]
          ext ⟨i, a⟩ ⟨j, b⟩
          simp only [Matrix.mul_apply, Matrix.zero_apply]
          by_cases hi : i = 0
          · by_cases hj : j = 0
            · have hA_off : A = !![(0 : ℂ), (h₁ 0 : ℂ) - (h₂ 0 : ℂ) * I;
                  (h₁ 0 : ℂ) + (h₂ 0 : ℂ) * I, 0] := by
                simp [A, monolayerHaldane_eq]
              rcases huv with rfl | rfl <;> fin_cases a <;> fin_cases b <;>
                simp [B, C, hi, hj, ht0', hA_off, Fin.sum_univ_two]
            · simp [B, hj]
          · simp [C, hi]
        rw [Matrix.det_fromBlocks₁₁ A B C D, hschur0, sub_zero, hdetA, ih]
        exact fun i ↦ ht ⟨(i : ℕ) + 1, by omega⟩

/-- Exact determinant of `n`-layer graphene with arbitrary binary stacking choices `isAB i` and
complex hopping amplitudes `c i`. -/
theorem det_multilayerGrapheneGen_stacking (n : ℕ) (h₁ h₂ : Fin n → ℝ)
    (isAB : Fin (n - 1) → Bool) (c : Fin (n - 1) → ℂ) :
    (multilayerGrapheneGen n h₁ h₂ (fun i ↦ stackingHopping (isAB i) (c i))).det =
      ∏ i : Fin n, -(((h₁ i : ℂ) ^ 2 + (h₂ i : ℂ) ^ 2)) := by
  refine det_multilayerGrapheneGen n h₁ h₂ fun i ↦ ?_
  cases isAB i
  · exact ⟨0, c i, Or.inl rfl, by simp [stackingHopping_def]⟩
  · exact ⟨c i, 0, Or.inr rfl, by simp [stackingHopping_def]⟩

/-- Exact determinant `(-(h₁^2 + h₂^2))^n` of uniform `n`-layer graphene for arbitrary chiral
nearest-layer hoppings. -/
theorem det_multilayerGraphene (n : ℕ) (h₁ h₂ : ℝ)
    {t : Fin (n - 1) → Matrix (Fin 2) (Fin 2) ℂ}
    (ht : ∀ i, ∃ u v : ℂ, (u = 0 ∨ v = 0) ∧ t i = interlayerHopping u v) :
    (multilayerGraphene n h₁ h₂ t).det = (-(((h₁ : ℂ) ^ 2 + (h₂ : ℂ) ^ 2))) ^ n := by
  rw [multilayerGraphene_def, det_multilayerGrapheneGen n (fun _ ↦ h₁) (fun _ ↦ h₂) ht,
    Finset.prod_const, Finset.card_fin]

/-- Exact determinant `(-(h₁^2 + h₂^2))^n` of uniform `n`-layer graphene with binary stacking
sequence `isAB` and hopping amplitudes `c`. -/
theorem det_multilayerGraphene_stacking (n : ℕ) (h₁ h₂ : ℝ)
    (isAB : Fin (n - 1) → Bool) (c : Fin (n - 1) → ℂ) :
    (multilayerGraphene n h₁ h₂ (fun i ↦ stackingHopping (isAB i) (c i))).det =
      (-(((h₁ : ℂ) ^ 2 + (h₂ : ℂ) ^ 2))) ^ n := by
  rw [multilayerGraphene_def, det_multilayerGrapheneGen_stacking, Finset.prod_const,
    Finset.card_fin]

/-- Invertibility criterion for `n`-layer graphene with chiral interlayer hoppings:
`multilayerGrapheneGen n h₁ h₂ t` is invertible iff `(h₁ i, h₂ i) ≠ (0, 0)` in every layer `i`.
-/
theorem isUnit_multilayerGrapheneGen_iff (n : ℕ) (h₁ h₂ : Fin n → ℝ)
    {t : Fin (n - 1) → Matrix (Fin 2) (Fin 2) ℂ}
    (ht : ∀ i, ∃ u v : ℂ, (u = 0 ∨ v = 0) ∧ t i = interlayerHopping u v) :
    IsUnit (multilayerGrapheneGen n h₁ h₂ t) ↔ ∀ i : Fin n, h₁ i ≠ 0 ∨ h₂ i ≠ 0 := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, det_multilayerGrapheneGen n h₁ h₂ ht,
    Finset.prod_ne_zero_iff]
  refine forall_congr' fun i ↦ ?_
  simp only [Finset.mem_univ, true_implies, neg_ne_zero]
  have hcast : ((h₁ i : ℂ) ^ 2 + (h₂ i : ℂ) ^ 2) = ((h₁ i ^ 2 + h₂ i ^ 2 : ℝ) : ℂ) := by
    push_cast; rfl
  rw [hcast, Complex.ofReal_ne_zero]
  constructor
  · intro hne
    by_contra hboth
    push Not at hboth
    apply hne
    simp [hboth.1, hboth.2]
  · intro hor hzero
    rcases hor with h1 | h2
    · exact h1 (by nlinarith [sq_pos_of_ne_zero h1, sq_nonneg (h₂ i)])
    · exact h2 (by nlinarith [sq_pos_of_ne_zero h2, sq_nonneg (h₁ i)])

/-- Gap-closing characterization at half-filling for `n`-layer graphene with chiral interlayer
hoppings: `0 ∈ spectrum ℝ (multilayerGrapheneGen n h₁ h₂ t)` iff `h₁ i = 0 ∧ h₂ i = 0` for some
layer `i`. -/
theorem zero_mem_spectrum_real_multilayerGrapheneGen_iff (n : ℕ) (h₁ h₂ : Fin n → ℝ)
    {t : Fin (n - 1) → Matrix (Fin 2) (Fin 2) ℂ}
    (ht : ∀ i, ∃ u v : ℂ, (u = 0 ∨ v = 0) ∧ t i = interlayerHopping u v) :
    (0 : ℝ) ∈ spectrum ℝ (multilayerGrapheneGen n h₁ h₂ t) ↔
      ∃ i : Fin n, h₁ i = 0 ∧ h₂ i = 0 := by
  rw [spectrum.mem_iff, map_zero, zero_sub]
  have hneg : IsUnit (-multilayerGrapheneGen n h₁ h₂ t) ↔
      IsUnit (multilayerGrapheneGen n h₁ h₂ t) :=
    ⟨fun h ↦ neg_neg (multilayerGrapheneGen n h₁ h₂ t) ▸ h.neg, fun h ↦ h.neg⟩
  rw [hneg, isUnit_multilayerGrapheneGen_iff n h₁ h₂ ht]
  push Not
  rfl

/-- Gap-closing characterization at half-filling for uniform `n`-layer graphene (`1 ≤ n`):
`0 ∈ spectrum ℝ (multilayerGraphene n h₁ h₂ t)` iff `h₁ = 0 ∧ h₂ = 0`. -/
theorem zero_mem_spectrum_real_multilayerGraphene_iff {n : ℕ} (hn : 1 ≤ n) (h₁ h₂ : ℝ)
    {t : Fin (n - 1) → Matrix (Fin 2) (Fin 2) ℂ}
    (ht : ∀ i, ∃ u v : ℂ, (u = 0 ∨ v = 0) ∧ t i = interlayerHopping u v) :
    (0 : ℝ) ∈ spectrum ℝ (multilayerGraphene n h₁ h₂ t) ↔ h₁ = 0 ∧ h₂ = 0 := by
  rw [multilayerGraphene_def,
    zero_mem_spectrum_real_multilayerGrapheneGen_iff n (fun _ ↦ h₁) (fun _ ↦ h₂) ht]
  exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨⟨0, hn⟩, h⟩⟩

/-- Absence of half-filling gap closing for gapped `n`-layer Haldane models with chiral
nearest-layer hoppings: if `{t i, σ₃} = 0`, `(t i)ᴴ = (t i)ᵀ`, `t i = interlayerHopping u v`
with `u = 0 ∨ v = 0`, and `h₁ i ^ 2 + h₂ i ^ 2 + h₃ ^ 2 > 0` in every layer `i`, then
`0 ∉ spectrum ℝ (multilayerHaldaneGen n h₁ h₂ h₃ t)`. -/
theorem zero_notMem_spectrum_real_multilayerHaldaneGen (n : ℕ) (h₁ h₂ : Fin n → ℝ) (h₃ : ℝ)
    {t : Fin (n - 1) → Matrix (Fin 2) (Fin 2) ℂ}
    (htAnti : ∀ i, t i * sigma3 + sigma3 * t i = 0)
    (htHerm : ∀ i, (t i)ᴴ = (t i)ᵀ)
    (htChiral : ∀ i, ∃ u v : ℂ, (u = 0 ∨ v = 0) ∧ t i = interlayerHopping u v)
    (hGap : ∀ i : Fin n, 0 < h₁ i ^ 2 + h₂ i ^ 2 + h₃ ^ 2) :
    (0 : ℝ) ∉ spectrum ℝ (multilayerHaldaneGen n h₁ h₂ h₃ t) := by
  rw [multilayerHaldaneGen_eq_h3_add_graphene, add_comm]
  by_cases hh3 : h₃ = 0
  · subst hh3
    simp only [Complex.ofReal_zero, zero_smul, add_zero]
    rw [zero_mem_spectrum_real_multilayerGrapheneGen_iff n h₁ h₂ htChiral]
    rintro ⟨i, hh1, hh2⟩
    have hi := hGap i
    simp [hh1, hh2] at hi
  · intro hmem
    have hbound :=
      (spectrum_real_correspondence_iff
        (hAnti := by
          rw [add_comm]
          exact h3_anticomm_multilayerGrapheneGen h₁ h₂ h₃ htAnti)
        (hSq := smul_one_kronecker_sigma3_sq n h₃)
        (hHerm := isHermitian_multilayerGrapheneGen h₁ h₂ htHerm)).1 0 hmem
    have hpos : 0 < h₃ ^ 2 := sq_pos_of_ne_zero hh3
    linarith

end MultilayerGrapheneGap

end Papers.arxiv_2302_00307
