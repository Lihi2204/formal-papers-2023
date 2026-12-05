module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4
formalization) from: Michael J. Carley, "A Fast Multipole Method for axisymmetric
domains", arXiv:2301.01179 (2023), https://arxiv.org/abs/2301.01179v1. Original
paper copyright (c) 2023 Michael J. Carley, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import PaperLib.Analysis.SpecialFunctions.CompleteElliptic.Toroidal
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Papers.arxiv_2301_01179.Potential
public import TauCeti.Analysis.Calculus.CoordinateDeriv

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Elliptic Base Values, Legendre Recurrences, and Derivative Recursions for Modal Green's Functions

This module formalizes Appendix A (, lines 980–1160) of Michael J. Carley,
"A Fast Multipole Method for axisymmetric domains" (`arXiv:2301.01179`). Specifically, it proves:

1. **Elliptic base values, three-term Legendre recurrence, and backward-recursion rescaling**:
   expressions for `modalGreens 0` and `modalGreens 1` in terms of `Real.completeEllipticK` and
   `Real.completeEllipticE` at modulus `μ = √(2 / (1 + χ))`, the exact three-term Legendre
   recurrence across all `n ∈ ℤ`, and rescaling of backward-recursion sequences initialized
   proportionally to `Real.legendreQHalf`.
2. **Smooth domain, regularity, and multi-index Taylor coefficients**:
   the open off-collision domain `greensDomain ⊆ EuclideanSpace ℝ (Fin 3)`, `C^m`-smoothness of
   `modalGreensVec` and all partial derivatives `gijkVec` / `gnbarVec`, slice-derivative formulas
   for `gijk`, and azimuthal, radial-swap, and axial-reflection symmetries.
3. **Exact `(0,0,k)`, `(1,0,k)`, `(0,1,k)`, and `(1,1,k)` derivative recursions**:
   closed-form first derivatives and arbitrary-axial-order Leibniz recursions for `gnbar n 0 0 1`,
   `gnbar n 0 0 (k + 1)`, `gnbar n 1 0 0`, `gnbar n 1 0 k`, `gnbar n 0 1 k`, and `gnbar n 1 1 k`
   in terms of `rhoPlusSq` (`(r + r₁)² + x²`) and `rhoMinusSq` (`(r - r₁)² + x²`).

## Main declarations

* `Papers.arxiv_2301_01179.modalGreens_zero_eq_completeEllipticK`,
  `Papers.arxiv_2301_01179.modalGreens_one_eq_completeElliptic`,
  `Papers.arxiv_2301_01179.modalGreens_three_term_recurrence`: elliptic initial values and
  three-term
  recurrence for `modalGreens`.
* `Papers.arxiv_2301_01179.backwardRecursionStep`,
  `Papers.arxiv_2301_01179.backwardRecursion_eq_of_two_eq`,
  `Papers.arxiv_2301_01179.backwardRecursion_eq_of_proportional`,
  `Papers.arxiv_2301_01179.backwardRecursion_rescale_eq_legendreQHalf`,
  `Papers.arxiv_2301_01179.backwardRecursion_rescale_eq_modalGreens`,
  `Papers.arxiv_2301_01179.concrete_backwardRecursion_rescale_witness`: backward three-term
  recursion step,
  uniqueness from two consecutive entries, rescaling identities, and joint-hypothesis witness.
* `Papers.arxiv_2301_01179.greensDomain`, `Papers.arxiv_2301_01179.isOpen_greensDomain`,
  `Papers.arxiv_2301_01179.modalGreensVec`, `Papers.arxiv_2301_01179.contDiffOn_modalGreensVec`,
  `Papers.arxiv_2301_01179.gijk`, `Papers.arxiv_2301_01179.gnbar`,
  `Papers.arxiv_2301_01179.gijkVec`,
  `Papers.arxiv_2301_01179.gnbarVec`, `Papers.arxiv_2301_01179.contDiffOn_gijkVec`,
  `Papers.arxiv_2301_01179.contDiffOn_gnbarVec`: open domain, partial and factorial-normalized
  Taylor
  derivatives, and `C^m`-smoothness.
* `Papers.arxiv_2301_01179.gijk_succ_r`, `Papers.arxiv_2301_01179.gijk_succ_r1`,
  `Papers.arxiv_2301_01179.gijk_succ_x`,
  `Papers.arxiv_2301_01179.gijk_zero_zero_k_eq_iteratedDeriv`,
  `Papers.arxiv_2301_01179.gnbar_neg_mode`,
  `Papers.arxiv_2301_01179.gnbar_neg_one`, `Papers.arxiv_2301_01179.gnbar_swap_r`,
  `Papers.arxiv_2301_01179.gnbar_neg_x`:
  slice-derivative formulas and coordinate/mode symmetries.
* `Papers.arxiv_2301_01179.rhoPlusSq`, `Papers.arxiv_2301_01179.rhoMinusSq`,
  `Papers.arxiv_2301_01179.gnbar_zero_zero_one`,
  `Papers.arxiv_2301_01179.gnbar_zero_zero_succ`, `Papers.arxiv_2301_01179.gnbar_one_zero_zero`,
  `Papers.arxiv_2301_01179.gnbar_one_zero_k`, `Papers.arxiv_2301_01179.gnbar_zero_one_k`,
  `Papers.arxiv_2301_01179.gnbar_one_one_k`: squared shifted distances and exact derivative
  recursions.

## Source correspondence

* `carley2023.tex` (`arXiv:2301.01179`, Appendix A,
  , lines 980–1160):
  -  (line 985):
    `Papers.arxiv_2301_01179.modalGreens_three_term_recurrence`.
  -  (lines 994–998):
    `Papers.arxiv_2301_01179.modalGreens_zero_eq_completeEllipticK`,
    `Papers.arxiv_2301_01179.modalGreens_one_eq_completeElliptic`.
  - Lines 1003–1010: `Papers.arxiv_2301_01179.backwardRecursionStep`,
    `Papers.arxiv_2301_01179.backwardRecursion_eq_of_proportional`,
    `Papers.arxiv_2301_01179.backwardRecursion_rescale_eq_legendreQHalf`,
    `Papers.arxiv_2301_01179.backwardRecursion_rescale_eq_modalGreens`.
  - ,  (lines 1016–1027):
    `Papers.arxiv_2301_01179.gijk`, `Papers.arxiv_2301_01179.gnbar`.
  -  (lines 1049–1086): `Papers.arxiv_2301_01179.rhoPlusSq`,
    `Papers.arxiv_2301_01179.rhoMinusSq`, `Papers.arxiv_2301_01179.gnbar_zero_zero_one`,
    `Papers.arxiv_2301_01179.gnbar_zero_zero_succ`.
  - Line 1088: `Papers.arxiv_2301_01179.gijk_neg_one`, `Papers.arxiv_2301_01179.gnbar_neg_one`.
  - Lines 1091–1126: `Papers.arxiv_2301_01179.gnbar_one_zero_zero`,
    `Papers.arxiv_2301_01179.gnbar_one_zero_k`,
    `Papers.arxiv_2301_01179.gnbar_swap_r`, `Papers.arxiv_2301_01179.gnbar_zero_one_k`.
  - Lines 1130–1159: `Papers.arxiv_2301_01179.gnbar_one_one_k`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2301_01179

open PaperLib.Analysis.SpecialFunctions
open scoped ContDiff Topology

/-! ### Elliptic initial values, three-term Legendre recurrence, and backward recursion -/

/-- Elliptic integral evaluation of `G^{(0)}` away from collision (`0 < r`, `0 < r₁`,
`0 < (r - r₁)² + x²`): `G^{(0)}(r, r₁, x) = μ K(μ) / (2π √(r r₁))` with `μ = √(2 / (1 + χ))`. -/
theorem modalGreens_zero_eq_completeEllipticK {r r₁ x : ℝ} (hr : 0 < r) (hr₁ : 0 < r₁)
    (hsep : 0 < (r - r₁) ^ 2 + x ^ 2) :
    modalGreens 0 r r₁ x =
      Real.sqrt (2 / (1 + toroidalChi r r₁ x)) *
        Real.completeEllipticK (Real.sqrt (2 / (1 + toroidalChi r r₁ x))) /
        (2 * Real.pi * Real.sqrt (r * r₁)) := by
  have hχ : 1 < toroidalChi r r₁ x := (one_lt_toroidalChi_iff hr hr₁ x).mpr hsep
  rw [modalGreens_eq_legendreQHalf 0 hr hr₁ hsep,
    legendreQHalf_zero_eq_mul_completeEllipticK hχ]

/-- Elliptic integral evaluation of `G^{(1)}` away from collision (`0 < r`, `0 < r₁`,
`0 < (r - r₁)² + x²`): `G^{(1)}(r, r₁, x) = (χ μ K(μ) - (1 + χ) μ E(μ)) / (2π √(r r₁))`. -/
theorem modalGreens_one_eq_completeElliptic {r r₁ x : ℝ} (hr : 0 < r) (hr₁ : 0 < r₁)
    (hsep : 0 < (r - r₁) ^ 2 + x ^ 2) :
    modalGreens 1 r r₁ x =
      (toroidalChi r r₁ x * Real.sqrt (2 / (1 + toroidalChi r r₁ x)) *
          Real.completeEllipticK (Real.sqrt (2 / (1 + toroidalChi r r₁ x))) -
        (1 + toroidalChi r r₁ x) * Real.sqrt (2 / (1 + toroidalChi r r₁ x)) *
          Real.completeEllipticE (Real.sqrt (2 / (1 + toroidalChi r r₁ x)))) /
        (2 * Real.pi * Real.sqrt (r * r₁)) := by
  have hχ : 1 < toroidalChi r r₁ x := (one_lt_toroidalChi_iff hr hr₁ x).mpr hsep
  rw [modalGreens_eq_legendreQHalf 1 hr hr₁ hsep,
    legendreQHalf_one_eq_mul_completeElliptic hχ]

/-- Exact three-term Legendre recurrence relation for `modalGreens`:
`(2n - 3) G^{(n - 2)} = 4(n - 1) χ G^{(n - 1)} - (2n - 1) G^{(n)}` away from collision. -/
theorem modalGreens_three_term_recurrence (n : ℤ) {r r₁ x : ℝ} (hr : 0 < r) (hr₁ : 0 < r₁)
    (hsep : 0 < (r - r₁) ^ 2 + x ^ 2) :
    (2 * (n : ℝ) - 3) * modalGreens (n - 2) r r₁ x =
      4 * ((n : ℝ) - 1) * toroidalChi r r₁ x * modalGreens (n - 1) r r₁ x -
        (2 * (n : ℝ) - 1) * modalGreens n r r₁ x := by
  have hχ : 1 < toroidalChi r r₁ x := (one_lt_toroidalChi_iff hr hr₁ x).mpr hsep
  have hrec := legendreQHalf_three_term_recurrence n hχ
  rw [modalGreens_eq_legendreQHalf (n - 2) hr hr₁ hsep,
    modalGreens_eq_legendreQHalf (n - 1) hr hr₁ hsep, modalGreens_eq_legendreQHalf n hr hr₁ hsep]
  have hden : 2 * Real.pi * Real.sqrt (r * r₁) ≠ 0 := by positivity
  field_simp [hden]; linarith

/-- Predicate stating that `v : ℕ → ℝ` satisfies the three-term toroidal Legendre recurrence
`(2n - 3) v_{n - 2} = 4(n - 1) χ v_{n - 1} - (2n - 1) v_n` for all `n ≥ 2`. -/
def backwardRecursionStep (χ : ℝ) (v : ℕ → ℝ) : Prop :=
  ∀ n : ℕ, 2 ≤ n →
    (2 * (n : ℝ) - 3) * v (n - 2) =
      4 * ((n : ℝ) - 1) * χ * v (n - 1) - (2 * (n : ℝ) - 1) * v n

/-- Unfolding equivalence for `Papers.arxiv_2301_01179.backwardRecursionStep`. -/
theorem backwardRecursionStep_def (χ : ℝ) (v : ℕ → ℝ) :
    backwardRecursionStep χ v ↔ ∀ n : ℕ, 2 ≤ n →
      (2 * (n : ℝ) - 3) * v (n - 2) =
        4 * ((n : ℝ) - 1) * χ * v (n - 1) - (2 * (n : ℝ) - 1) * v n := Iff.rfl

@[grind =]
theorem backwardRecursionStep_iff (χ : ℝ) (v : ℕ → ℝ) :
    backwardRecursionStep χ v ↔ ∀ n : ℕ, 2 ≤ n →
      (2 * (n : ℝ) - 3) * v (n - 2) =
        4 * ((n : ℝ) - 1) * χ * v (n - 1) - (2 * (n : ℝ) - 1) * v n := Iff.rfl

/-- The identically zero sequence satisfies `Papers.arxiv_2301_01179.backwardRecursionStep`. -/
@[simp]
theorem backwardRecursionStep_zero (χ : ℝ) : backwardRecursionStep χ 0 := fun _ _ ↦ by simp

/-- Scalar multiples preserve `Papers.arxiv_2301_01179.backwardRecursionStep`. -/
theorem backwardRecursionStep_const_mul {χ : ℝ} {v : ℕ → ℝ} (hv : backwardRecursionStep χ v)
    (c : ℝ) : backwardRecursionStep χ (fun n ↦ c * v n) := fun n hn ↦ by
  linear_combination c * hv n hn

/-- For `χ > 1`, `fun n : ℕ ↦ legendreQHalf (n : ℤ) χ` satisfies
`Papers.arxiv_2301_01179.backwardRecursionStep χ`. -/
theorem backwardRecursionStep_legendreQHalf {χ : ℝ} (hχ : 1 < χ) :
    backwardRecursionStep χ (fun n ↦ legendreQHalf (n : ℤ) χ) := by
  intro n hn; dsimp only
  rw [show (((n - 1 : ℕ) : ℤ)) = (n : ℤ) - 1 by omega,
    show (((n - 2 : ℕ) : ℤ)) = (n : ℤ) - 2 by omega]
  simpa using legendreQHalf_three_term_recurrence (n : ℤ) hχ

/-- Away from collision, `fun n : ℕ ↦ modalGreens (n : ℤ) r r₁ x` satisfies
`Papers.arxiv_2301_01179.backwardRecursionStep (toroidalChi r r₁ x)`. -/
theorem backwardRecursionStep_modalGreens {r r₁ x : ℝ} (hr : 0 < r) (hr₁ : 0 < r₁)
    (hsep : 0 < (r - r₁) ^ 2 + x ^ 2) :
    backwardRecursionStep (toroidalChi r r₁ x) (fun n ↦ modalGreens (n : ℤ) r r₁ x) := by
  intro n hn; dsimp only
  rw [show (((n - 1 : ℕ) : ℤ)) = (n : ℤ) - 1 by omega,
    show (((n - 2 : ℕ) : ℤ)) = (n : ℤ) - 2 by omega]
  exact modalGreens_three_term_recurrence (n : ℤ) hr hr₁ hsep

/-- Any two solutions `u, v : ℕ → ℝ` of `Papers.arxiv_2301_01179.backwardRecursionStep χ` that
agree at two
consecutive indices `M` and `M + 1` agree at every `n : ℕ` (both downward to `0` and upward). -/
theorem backwardRecursion_eq_of_two_eq {χ : ℝ} {u v : ℕ → ℝ}
    (hu : backwardRecursionStep χ u) (hv : backwardRecursionStep χ v)
    {M : ℕ} (hM : u M = v M) (hM1 : u (M + 1) = v (M + 1)) (n : ℕ) :
    u n = v n := by
  have hdown : ∀ d : ℕ, d ≤ M → u (M - d) = v (M - d) ∧ u (M - d + 1) = v (M - d + 1) := by
    intro d; induction d with
    | zero => intro _; simp [hM, hM1]
    | succ d ih =>
      intro hd
      obtain ⟨ih0, ih1⟩ := ih (Nat.le_of_succ_le hd)
      refine ⟨?_, by rwa [show M - (d + 1) + 1 = M - d by omega]⟩
      let m := M - (d + 1)
      have hu_step := hu (m + 2) (by omega)
      have hv_step := hv (m + 2) (by omega)
      have hu1 : u (m + 2 - 1) = v (m + 2 - 1) := by
        rwa [show m + 2 - 1 = M - d by dsimp [m]; omega]
      have hu2 : u (m + 2) = v (m + 2) := by
        rwa [show m + 2 = M - d + 1 by dsimp [m]; omega]
      rw [hu1, hu2] at hu_step
      have hcoef : (2 * ((m + 2 : ℕ) : ℝ) - 3) ≠ 0 := by push_cast; linarith
      simpa [m] using mul_left_cancel₀ hcoef (hu_step.trans hv_step.symm)
  have hup : ∀ d : ℕ, u (M + d) = v (M + d) ∧ u (M + d + 1) = v (M + d + 1) := by
    intro d; induction d with
    | zero => simp [hM, hM1]
    | succ d ih =>
      obtain ⟨ih0, ih1⟩ := ih
      refine ⟨ih1, ?_⟩
      let m := M + d
      have hu_step := hu (m + 2) (by omega)
      have hv_step := hv (m + 2) (by omega)
      have hu0 : u (m + 2 - 2) = v (m + 2 - 2) := by simpa [m] using ih0
      have hu1 : u (m + 2 - 1) = v (m + 2 - 1) := by simpa [m] using ih1
      rw [hu0, hu1] at hu_step
      have hdiff : (2 * ((m + 2 : ℕ) : ℝ) - 1) * u (m + 2) =
          (2 * ((m + 2 : ℕ) : ℝ) - 1) * v (m + 2) := by linarith
      have hcoef : (2 * ((m + 2 : ℕ) : ℝ) - 1) ≠ 0 := by push_cast; linarith
      have hidx : M + (d + 1) + 1 = m + 2 := by dsimp [m]; omega
      rw [hidx]
      exact mul_left_cancel₀ hcoef hdiff
  by_cases hn : n ≤ M
  · simpa [Nat.sub_sub_self hn] using (hdown (M - n) (Nat.sub_le M n)).1
  · simpa [Nat.add_sub_of_le (Nat.le_of_not_ge hn)] using (hup (n - M)).1

/-- If `v : ℕ → ℝ` satisfies `Papers.arxiv_2301_01179.backwardRecursionStep χ` (`χ > 1`) and is
initialized
proportionally to `legendreQHalf` at `M` and `M + 1`, then `v n = c * legendreQHalf n χ`
for all `n : ℕ`. -/
theorem backwardRecursion_eq_of_proportional {χ : ℝ} (hχ : 1 < χ) {v : ℕ → ℝ}
    (hv : backwardRecursionStep χ v) {M : ℕ} {c : ℝ}
    (hM : v M = c * legendreQHalf (M : ℤ) χ)
    (hM1 : v (M + 1) = c * legendreQHalf ((M + 1 : ℕ) : ℤ) χ) (n : ℕ) :
    v n = c * legendreQHalf (n : ℤ) χ :=
  backwardRecursion_eq_of_two_eq hv
    (backwardRecursionStep_const_mul (backwardRecursionStep_legendreQHalf hχ) c) hM hM1 n

/-- Backward-recursion rescaling identity for `legendreQHalf`: if `v` satisfies
`Papers.arxiv_2301_01179.backwardRecursionStep χ` (`χ > 1`), is initialized proportionally to
`legendreQHalf` at `M` and `M + 1`, and has `v 0 ≠ 0`, then rescaling by
`legendreQHalf 0 χ / v 0` recovers `legendreQHalf n χ` for every `n : ℕ`. -/
theorem backwardRecursion_rescale_eq_legendreQHalf {χ : ℝ} (hχ : 1 < χ) {v : ℕ → ℝ}
    (hv : backwardRecursionStep χ v) (hv0 : v 0 ≠ 0) {M : ℕ} {c : ℝ}
    (hM : v M = c * legendreQHalf (M : ℤ) χ)
    (hM1 : v (M + 1) = c * legendreQHalf ((M + 1 : ℕ) : ℤ) χ) (n : ℕ) :
    (legendreQHalf 0 χ / v 0) * v n = legendreQHalf (n : ℤ) χ := by
  have hv_all := backwardRecursion_eq_of_proportional hχ hv hM hM1
  have hv0_eq : v 0 = c * legendreQHalf 0 χ := by simpa using hv_all 0
  have hc_ne : c ≠ 0 := fun hc ↦ hv0 (by simp [hv0_eq, hc])
  have hQ0_ne : legendreQHalf 0 χ ≠ 0 := (legendreQHalf_pos 0 hχ).ne'
  rw [hv0_eq, hv_all n]; field_simp [hc_ne, hQ0_ne]

/-- Backward-recursion rescaling identity for `Papers.arxiv_2301_01179.modalGreens`: away from
collision,
if `v` satisfies `Papers.arxiv_2301_01179.backwardRecursionStep (toroidalChi r r₁ x)` with
`v 0 ≠ 0` and is
initialized proportionally to `legendreQHalf` at `M` and `M + 1`, then
`(v n / v 0) * modalGreens 0 r r₁ x = modalGreens n r r₁ x` for every `n : ℕ`. -/
theorem backwardRecursion_rescale_eq_modalGreens {r r₁ x : ℝ} (hr : 0 < r) (hr₁ : 0 < r₁)
    (hsep : 0 < (r - r₁) ^ 2 + x ^ 2) {v : ℕ → ℝ}
    (hv : backwardRecursionStep (toroidalChi r r₁ x) v) (hv0 : v 0 ≠ 0) {M : ℕ} {c : ℝ}
    (hM : v M = c * legendreQHalf (M : ℤ) (toroidalChi r r₁ x))
    (hM1 : v (M + 1) = c * legendreQHalf ((M + 1 : ℕ) : ℤ) (toroidalChi r r₁ x)) (n : ℕ) :
    (v n / v 0) * modalGreens 0 r r₁ x = modalGreens (n : ℤ) r r₁ x := by
  have hχ : 1 < toroidalChi r r₁ x := (one_lt_toroidalChi_iff hr hr₁ x).mpr hsep
  rw [modalGreens_eq_legendreQHalf 0 hr hr₁ hsep, modalGreens_eq_legendreQHalf (n : ℤ) hr hr₁ hsep,
    ← backwardRecursion_rescale_eq_legendreQHalf hχ hv hv0 hM hM1 n]
  ring

/-! ### Smooth domain, regularity, and multi-index Taylor derivatives -/

/-- The open off-collision domain in `(r, r₁, x)`-space:
`greensDomain = {p ∈ ℝ³ | 0 < p₀ ∧ 0 < p₁ ∧ 0 < (p₀ - p₁)² + p₂²}`. -/
def greensDomain : Set (EuclideanSpace ℝ (Fin 3)) :=
  {p | 0 < p 0 ∧ 0 < p 1 ∧ 0 < (p 0 - p 1) ^ 2 + p 2 ^ 2}

/-- Unfolding identity for `Papers.arxiv_2301_01179.greensDomain`. -/
theorem greensDomain_def :
    greensDomain = {p | 0 < p 0 ∧ 0 < p 1 ∧ 0 < (p 0 - p 1) ^ 2 + p 2 ^ 2} := rfl

/-- Membership characterization for `Papers.arxiv_2301_01179.greensDomain`. -/
@[simp, grind =]
theorem mem_greensDomain_iff (p : EuclideanSpace ℝ (Fin 3)) :
    p ∈ greensDomain ↔ 0 < p 0 ∧ 0 < p 1 ∧ 0 < (p 0 - p 1) ^ 2 + p 2 ^ 2 := Iff.rfl

/-- Coordinate-tuple membership characterization for `Papers.arxiv_2301_01179.greensDomain`. -/
@[simp, grind =]
theorem toLp_mem_greensDomain_iff (r r₁ x : ℝ) :
    WithLp.toLp 2 ![r, r₁, x] ∈ greensDomain ↔ 0 < r ∧ 0 < r₁ ∧ 0 < (r - r₁) ^ 2 + x ^ 2 :=
  Iff.rfl

/-- `Papers.arxiv_2301_01179.greensDomain` is an open subset of `EuclideanSpace ℝ (Fin 3)`. -/
theorem isOpen_greensDomain : IsOpen greensDomain := by
  have hc0 : Continuous fun p : EuclideanSpace ℝ (Fin 3) ↦ p 0 :=
    (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous
  have hc1 : Continuous fun p : EuclideanSpace ℝ (Fin 3) ↦ p 1 :=
    (EuclideanSpace.proj (𝕜 := ℝ) 1).continuous
  have hc2 : Continuous fun p : EuclideanSpace ℝ (Fin 3) ↦ p 2 :=
    (EuclideanSpace.proj (𝕜 := ℝ) 2).continuous
  exact (isOpen_lt continuous_const hc0).inter ((isOpen_lt continuous_const hc1).inter
    (isOpen_lt continuous_const (((hc0.sub hc1).pow 2).add (hc2.pow 2))))

/-- Euclidean-vector packaging of `Papers.arxiv_2301_01179.modalGreens` on
`EuclideanSpace ℝ (Fin 3)`. -/
noncomputable def modalGreensVec (n : ℤ) (p : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  modalGreens n (p 0) (p 1) (p 2)

/-- Unfolding identity for `Papers.arxiv_2301_01179.modalGreensVec`. -/
theorem modalGreensVec_def (n : ℤ) (p : EuclideanSpace ℝ (Fin 3)) :
    modalGreensVec n p = modalGreens n (p 0) (p 1) (p 2) := rfl

@[simp, grind =]
theorem modalGreensVec_apply (n : ℤ) (p : EuclideanSpace ℝ (Fin 3)) :
    modalGreensVec n p = modalGreens n (p 0) (p 1) (p 2) := rfl

private lemma toLp_coords_eq (p : EuclideanSpace ℝ (Fin 3)) :
    WithLp.toLp 2 ![p 0, p 1, p 2] = p := by ext idx; fin_cases idx <;> rfl

/-- `Papers.arxiv_2301_01179.modalGreensVec n` is `C^m`-smooth on
`Papers.arxiv_2301_01179.greensDomain` for every
azimuthal mode `n : ℤ` and smoothness order `m : ℕ∞`. -/
theorem contDiffOn_modalGreensVec (n : ℤ) (m : ℕ∞) :
    ContDiffOn ℝ m (modalGreensVec n) greensDomain := by
  have hp (c : Fin 3) : ContDiffOn ℝ m (fun p : EuclideanSpace ℝ (Fin 3) ↦ p c) greensDomain :=
    (EuclideanSpace.proj (𝕜 := ℝ) c).contDiff.contDiffOn
  let χMap : EuclideanSpace ℝ (Fin 3) → ℝ := fun p ↦ toroidalChi (p 0) (p 1) (p 2)
  have hχ_smooth : ContDiffOn ℝ m χMap greensDomain := by
    rw [show χMap = fun p ↦ (p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2) / (2 * p 0 * p 1) from
      funext fun p ↦ toroidalChi_def (p 0) (p 1) (p 2)]
    refine ((((hp 0).pow 2).add ((hp 1).pow 2)).add ((hp 2).pow 2)).div
      ((contDiffOn_const.mul (hp 0)).mul (hp 1)) fun p hp_mem ↦ ?_
    have := hp_mem.1; have := hp_mem.2.1; positivity
  have hχ_maps : Set.MapsTo χMap greensDomain (Set.Ioi 1) := fun p hp_mem ↦
    (one_lt_toroidalChi_iff hp_mem.1 hp_mem.2.1 (p 2)).mpr hp_mem.2.2
  have hQ_smooth : ContDiffOn ℝ m (fun p ↦ legendreQHalf n (χMap p)) greensDomain :=
    (contDiffOn_legendreQHalf n m).comp hχ_smooth hχ_maps
  have hsqrt_smooth :
      ContDiffOn ℝ m (fun p : EuclideanSpace ℝ (Fin 3) ↦ Real.sqrt (p 0 * p 1)) greensDomain :=
    fun p hp_mem ↦ (ContDiffAt.sqrt (((hp 0).mul (hp 1)).contDiffAt
      (isOpen_greensDomain.mem_nhds hp_mem)) (mul_pos hp_mem.1 hp_mem.2.1).ne').contDiffWithinAt
  refine (hQ_smooth.div (contDiffOn_const.mul hsqrt_smooth) fun p hp_mem ↦ ?_).congr
    fun p hp_mem ↦ modalGreens_eq_legendreQHalf n hp_mem.1 hp_mem.2.1 hp_mem.2.2
  have := hp_mem.1; have := hp_mem.2.1; positivity

/-- Raw multi-index partial derivative `g^{(n)}_{i,j,k}(r, r₁, x) = ∂_r^i ∂_{r₁}^j ∂_x^k G^{(n)}`
defined via `TauCeti.coordinateDeriv` on `EuclideanSpace ℝ (Fin 3)`. -/
noncomputable def gijk (n : ℤ) (i j k : ℕ) (r r₁ x : ℝ) : ℝ :=
  TauCeti.coordinateDeriv
    (List.replicate i 0 ++ List.replicate j 1 ++ List.replicate k 2)
    (modalGreensVec n) (WithLp.toLp 2 ![r, r₁, x])

/-- Unfolding identity for `Papers.arxiv_2301_01179.gijk`. -/
theorem gijk_def (n : ℤ) (i j k : ℕ) (r r₁ x : ℝ) :
    gijk n i j k r r₁ x =
      TauCeti.coordinateDeriv
        (List.replicate i 0 ++ List.replicate j 1 ++ List.replicate k 2)
        (modalGreensVec n) (WithLp.toLp 2 ![r, r₁, x]) := rfl

/-- Euclidean-vector form of `Papers.arxiv_2301_01179.gijk` on `EuclideanSpace ℝ (Fin 3)`. -/
noncomputable def gijkVec (n : ℤ) (i j k : ℕ) (p : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  TauCeti.coordinateDeriv
    (List.replicate i 0 ++ List.replicate j 1 ++ List.replicate k 2)
    (modalGreensVec n) p

/-- Unfolding identity for `Papers.arxiv_2301_01179.gijkVec`. -/
theorem gijkVec_def (n : ℤ) (i j k : ℕ) (p : EuclideanSpace ℝ (Fin 3)) :
    gijkVec n i j k p =
      TauCeti.coordinateDeriv
        (List.replicate i 0 ++ List.replicate j 1 ++ List.replicate k 2)
        (modalGreensVec n) p := rfl

@[simp, grind =]
theorem gijkVec_toLp (n : ℤ) (i j k : ℕ) (r r₁ x : ℝ) :
    gijkVec n i j k (WithLp.toLp 2 ![r, r₁, x]) = gijk n i j k r r₁ x := rfl

/-- Coordinate projection bridge relating `Papers.arxiv_2301_01179.gijkVec` to
`Papers.arxiv_2301_01179.gijk`. -/
theorem gijkVec_eq_gijk (n : ℤ) (i j k : ℕ) (p : EuclideanSpace ℝ (Fin 3)) :
    gijkVec n i j k p = gijk n i j k (p 0) (p 1) (p 2) := by
  rw [gijk_def, gijkVec_def, toLp_coords_eq]

/-- Factorial-normalized Taylor coefficient
`\bar{g}^{(n)}_{i,j,k}(r, r₁, x) = (i! j! k!)⁻¹ g^{(n)}_{i,j,k}(r, r₁, x)`. -/
noncomputable def gnbar (n : ℤ) (i j k : ℕ) (r r₁ x : ℝ) : ℝ :=
  ((i.factorial * j.factorial * k.factorial : ℕ) : ℝ)⁻¹ * gijk n i j k r r₁ x

/-- Unfolding identity for `Papers.arxiv_2301_01179.gnbar`. -/
theorem gnbar_def (n : ℤ) (i j k : ℕ) (r r₁ x : ℝ) :
    gnbar n i j k r r₁ x =
      ((i.factorial * j.factorial * k.factorial : ℕ) : ℝ)⁻¹ * gijk n i j k r r₁ x := rfl

/-- Euclidean-vector form of `Papers.arxiv_2301_01179.gnbar` on `EuclideanSpace ℝ (Fin 3)`. -/
noncomputable def gnbarVec (n : ℤ) (i j k : ℕ) (p : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ((i.factorial * j.factorial * k.factorial : ℕ) : ℝ)⁻¹ * gijkVec n i j k p

/-- Unfolding identity for `Papers.arxiv_2301_01179.gnbarVec`. -/
theorem gnbarVec_def (n : ℤ) (i j k : ℕ) (p : EuclideanSpace ℝ (Fin 3)) :
    gnbarVec n i j k p =
      ((i.factorial * j.factorial * k.factorial : ℕ) : ℝ)⁻¹ * gijkVec n i j k p := rfl

@[simp, grind =]
theorem gnbarVec_toLp (n : ℤ) (i j k : ℕ) (r r₁ x : ℝ) :
    gnbarVec n i j k (WithLp.toLp 2 ![r, r₁, x]) = gnbar n i j k r r₁ x := rfl

/-- Coordinate projection bridge relating `Papers.arxiv_2301_01179.gnbarVec` to
`Papers.arxiv_2301_01179.gnbar`. -/
theorem gnbarVec_eq_gnbar (n : ℤ) (i j k : ℕ) (p : EuclideanSpace ℝ (Fin 3)) :
    gnbarVec n i j k p = gnbar n i j k (p 0) (p 1) (p 2) := by
  rw [gnbar_def, gnbarVec_def, gijkVec_eq_gijk]

/-- Every partial derivative `Papers.arxiv_2301_01179.gijkVec n i j k` is `C^m`-smooth on
`Papers.arxiv_2301_01179.greensDomain`. -/
theorem contDiffOn_gijkVec (n : ℤ) (i j k : ℕ) (m : ℕ∞) :
    ContDiffOn ℝ m (gijkVec n i j k) greensDomain := by
  let α : List (Fin 3) := List.replicate i 0 ++ List.replicate j 1 ++ List.replicate k 2
  have hfun : gijkVec n i j k =
      TauCeti.iteratedFDerivAlong ℝ (α.map fun c ↦ EuclideanSpace.single c 1)
        (modalGreensVec n) := funext fun p ↦ by
    rw [gijkVec_def, TauCeti.coordinateDeriv_eq_iteratedFDerivAlong]
  rw [hfun]
  refine (contDiffOn_modalGreensVec n (m + (α.length : ℕ∞))).iteratedFDerivAlong
    isOpen_greensDomain _ ?_
  rw [List.length_map]; exact_mod_cast le_rfl

/-- Every normalized Taylor derivative `Papers.arxiv_2301_01179.gnbarVec n i j k` is `C^m`-smooth
on
`Papers.arxiv_2301_01179.greensDomain`. -/
theorem contDiffOn_gnbarVec (n : ℤ) (i j k : ℕ) (m : ℕ∞) :
    ContDiffOn ℝ m (gnbarVec n i j k) greensDomain :=
  contDiffOn_const.mul (contDiffOn_gijkVec n i j k m)

/-! ### Local permutation and linear-equivalence calculus lemmas -/

private lemma iteratedFDerivAlong_swap_on_isOpen {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {s : Set (EuclideanSpace ℝ (Fin d))} (hs : IsOpen s) (hf : ContDiffOn ℝ (⊤ : ℕ∞) f s)
    (v w : EuclideanSpace ℝ (Fin d)) (vs : List (EuclideanSpace ℝ (Fin d)))
    {p : EuclideanSpace ℝ (Fin d)} (hp : p ∈ s) :
    TauCeti.iteratedFDerivAlong ℝ (v :: w :: vs) f p =
      TauCeti.iteratedFDerivAlong ℝ (w :: v :: vs) f p := by
  let g := TauCeti.iteratedFDerivAlong ℝ vs f
  have hg : ContDiffOn ℝ (⊤ : ℕ∞) g s := hf.iteratedFDerivAlong hs vs (by simp)
  have hgx : ContDiffAt ℝ (2 : ℕ∞) g p := (hg.contDiffAt (hs.mem_nhds hp)).of_le (by simp)
  have hdf : DifferentiableAt ℝ (fderiv ℝ g) p :=
    ((hg.fderiv_of_isOpen hs (m := (1 : ℕ∞)) (by simp)).differentiableOn
      one_ne_zero).differentiableAt (hs.mem_nhds hp)
  have hstep (u₁ u₂ : EuclideanSpace ℝ (Fin d)) :
      TauCeti.iteratedFDerivAlong ℝ (u₁ :: u₂ :: vs) f p = fderiv ℝ (fderiv ℝ g) p u₁ u₂ := by
    rw [TauCeti.iteratedFDerivAlong_cons_apply, TauCeti.iteratedFDerivAlong_cons,
      fderiv_clm_apply hdf (differentiableAt_const u₂)]
    simp [g]
  rw [hstep v w, hstep w v]
  exact (hgx.isSymmSndFDerivAt (by simp)) v w

private lemma perm_iteratedFDerivAlong_eq_on_isOpen {d : ℕ}
    {vs ws : List (EuclideanSpace ℝ (Fin d))} (hperm : vs.Perm ws)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {s : Set (EuclideanSpace ℝ (Fin d))}
    (hs : IsOpen s) (hf : ContDiffOn ℝ (⊤ : ℕ∞) f s) :
    Set.EqOn (TauCeti.iteratedFDerivAlong ℝ vs f) (TauCeti.iteratedFDerivAlong ℝ ws f) s := by
  induction hperm with
  | nil => intro _ _; rfl
  | cons v _ ih =>
    intro p hp
    have hev : TauCeti.iteratedFDerivAlong ℝ _ f =ᶠ[𝓝 p] TauCeti.iteratedFDerivAlong ℝ _ f :=
      Filter.Eventually.mono (hs.mem_nhds hp) fun _ hq ↦ ih hq
    rw [TauCeti.iteratedFDerivAlong_cons_apply, TauCeti.iteratedFDerivAlong_cons_apply,
      hev.fderiv_eq]
  | swap v w l => intro _ hp; exact iteratedFDerivAlong_swap_on_isOpen hs hf w v l hp
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

private lemma perm_coordinateDeriv_eq_on_isOpen {d : ℕ} {α β : List (Fin d)} (hperm : α.Perm β)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {s : Set (EuclideanSpace ℝ (Fin d))}
    (hs : IsOpen s) (hf : ContDiffOn ℝ (⊤ : ℕ∞) f s)
    {p : EuclideanSpace ℝ (Fin d)} (hp : p ∈ s) :
    TauCeti.coordinateDeriv α f p = TauCeti.coordinateDeriv β f p := by
  rw [TauCeti.coordinateDeriv_eq_iteratedFDerivAlong,
    TauCeti.coordinateDeriv_eq_iteratedFDerivAlong]
  exact perm_iteratedFDerivAlong_eq_on_isOpen (hperm.map _) hs hf hp

private lemma coordinateDeriv_comp_cle {d : ℕ}
    (iso : TauCeti.CoordinateSpace d ≃L[ℝ] TauCeti.CoordinateSpace d)
    (α : List (Fin d)) (f : TauCeti.CoordinateSpace d → ℝ) (p : TauCeti.CoordinateSpace d) :
    TauCeti.coordinateDeriv α (f ∘ iso) p =
      TauCeti.iteratedFDerivAlong ℝ
        (α.map fun j ↦ iso (EuclideanSpace.single j 1)) f (iso p) := by
  have hcle : ∀ (vs : List (TauCeti.CoordinateSpace d)) (q : TauCeti.CoordinateSpace d),
      TauCeti.iteratedFDerivAlong ℝ vs (f ∘ iso) q =
        TauCeti.iteratedFDerivAlong ℝ (vs.map iso) f (iso q) := by
    intro vs
    induction vs with
    | nil => intro _; simp
    | cons v vs ih =>
      intro q
      rw [TauCeti.iteratedFDerivAlong_cons_apply, List.map_cons,
        TauCeti.iteratedFDerivAlong_cons_apply,
        show TauCeti.iteratedFDerivAlong ℝ vs (f ∘ iso) =
          (TauCeti.iteratedFDerivAlong ℝ (vs.map iso) f) ∘ iso from funext ih,
        iso.comp_right_fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe]
  rw [TauCeti.coordinateDeriv_eq_iteratedFDerivAlong, hcle, List.map_map]
  rfl

private lemma toLp3_eq_sum_single (r r₁ x : ℝ) :
    (WithLp.toLp 2 ![r, r₁, x] : EuclideanSpace ℝ (Fin 3)) =
      r • EuclideanSpace.single 0 1 + r₁ • EuclideanSpace.single 1 1 +
        x • EuclideanSpace.single 2 1 := by
  ext idx; fin_cases idx <;> simp

private lemma hasDerivAt_toLp3_r (r r₁ x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ (WithLp.toLp 2 ![t, r₁, x] : EuclideanSpace ℝ (Fin 3)))
      (EuclideanSpace.single 0 1) r := by
  have hfun : (fun t : ℝ ↦ (WithLp.toLp 2 ![t, r₁, x] : EuclideanSpace ℝ (Fin 3))) =
      fun t ↦ t • EuclideanSpace.single 0 1 +
        (r₁ • EuclideanSpace.single 1 1 + x • EuclideanSpace.single 2 1) := by
    ext t idx; rw [toLp3_eq_sum_single, add_assoc]
  rw [hfun]
  have hd := (hasDerivAt_id r).smul_const (EuclideanSpace.single (𝕜 := ℝ) (0 : Fin 3) 1)
  simpa using hd.add_const (r₁ • EuclideanSpace.single 1 1 + x • EuclideanSpace.single 2 1)

private lemma hasDerivAt_toLp3_r1 (r r₁ x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ (WithLp.toLp 2 ![r, t, x] : EuclideanSpace ℝ (Fin 3)))
      (EuclideanSpace.single 1 1) r₁ := by
  have hfun : (fun t : ℝ ↦ (WithLp.toLp 2 ![r, t, x] : EuclideanSpace ℝ (Fin 3))) =
      fun t : ℝ ↦ t • EuclideanSpace.single 1 1 +
        (r • EuclideanSpace.single 0 1 + x • EuclideanSpace.single 2 1) := by
    ext t idx; rw [toLp3_eq_sum_single]; abel_nf
  rw [hfun]
  have hd := (hasDerivAt_id r₁).smul_const (EuclideanSpace.single (𝕜 := ℝ) (1 : Fin 3) 1)
  simpa using hd.add_const (r • EuclideanSpace.single 0 1 + x • EuclideanSpace.single 2 1)

private lemma hasDerivAt_toLp3_x (r r₁ x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ (WithLp.toLp 2 ![r, r₁, t] : EuclideanSpace ℝ (Fin 3)))
      (EuclideanSpace.single 2 1) x := by
  have hfun : (fun t : ℝ ↦ (WithLp.toLp 2 ![r, r₁, t] : EuclideanSpace ℝ (Fin 3))) =
      fun t : ℝ ↦ (r • EuclideanSpace.single 0 1 + r₁ • EuclideanSpace.single 1 1) +
        t • EuclideanSpace.single 2 1 := by
    ext t idx; rw [toLp3_eq_sum_single]
  rw [hfun]
  have hd := (hasDerivAt_id x).smul_const (EuclideanSpace.single (𝕜 := ℝ) (2 : Fin 3) 1)
  simpa using hd.const_add (r • EuclideanSpace.single 0 1 + r₁ • EuclideanSpace.single 1 1)

private lemma hasDerivAt_gijkVec_comp (n : ℤ) (i j k : ℕ) (c : Fin 3)
    {γ : ℝ → EuclideanSpace ℝ (Fin 3)} {t₀ : ℝ}
    (hγ : HasDerivAt γ (EuclideanSpace.single c 1) t₀) (hmem : γ t₀ ∈ greensDomain) :
    HasDerivAt (fun t ↦ gijkVec n i j k (γ t))
      (TauCeti.coordinateDeriv
        (c :: (List.replicate i 0 ++ List.replicate j 1 ++ List.replicate k 2))
        (modalGreensVec n) (γ t₀)) t₀ := by
  have hdiff : DifferentiableAt ℝ (gijkVec n i j k) (γ t₀) :=
    ((contDiffOn_gijkVec n i j k 1).differentiableOn one_ne_zero).differentiableAt
      (isOpen_greensDomain.mem_nhds hmem)
  have hcomp := hdiff.hasFDerivAt.comp_hasDerivAt t₀ hγ
  have hg : gijkVec n i j k = TauCeti.coordinateDeriv
      (List.replicate i 0 ++ List.replicate j 1 ++ List.replicate k 2) (modalGreensVec n) :=
    funext (gijkVec_def n i j k)
  rw [hg, ← TauCeti.coordinateDeriv_cons] at hcomp
  exact hcomp

/-! ### Base values, slice derivatives, and symmetries of `gijk` and `gnbar` -/

/-- Zero-order partial derivative `g^{(n)}_{0,0,0}` coincides with `modalGreens n`. -/
@[simp, grind =]
theorem gijk_zero_zero_zero (n : ℤ) (r r₁ x : ℝ) :
    gijk n 0 0 0 r r₁ x = modalGreens n r r₁ x := by simp [gijk_def]

/-- Zero-order normalized Taylor coefficient `\bar{g}^{(n)}_{0,0,0}` coincides with
`modalGreens n`. -/
@[simp, grind =]
theorem gnbar_zero_zero_zero (n : ℤ) (r r₁ x : ℝ) :
    gnbar n 0 0 0 r r₁ x = modalGreens n r r₁ x := by simp [gnbar_def]

/-- Exact `HasDerivAt` slice formula in `r` for `Papers.arxiv_2301_01179.gijk` on `greensDomain`.
-/
theorem hasDerivAt_gijk_r (n : ℤ) (i j k : ℕ) {r r₁ x : ℝ} (hr : 0 < r) (hr₁ : 0 < r₁)
    (hsep : 0 < (r - r₁) ^ 2 + x ^ 2) :
    HasDerivAt (fun t ↦ gijk n i j k t r₁ x) (gijk n (i + 1) j k r r₁ x) r := by
  have h := hasDerivAt_gijkVec_comp n i j k 0 (hasDerivAt_toLp3_r r r₁ x) ⟨hr, hr₁, hsep⟩
  simpa [gijk_def, List.replicate_succ, List.cons_append] using h

/-- Slice-derivative formula in `r`: `g^{(n)}_{i+1,j,k}(r, r₁, x) = ∂_r g^{(n)}_{i,j,k}(r, r₁, x)`
away from collision. -/
theorem gijk_succ_r (n : ℤ) (i j k : ℕ) {r r₁ x : ℝ} (hr : 0 < r) (hr₁ : 0 < r₁)
    (hsep : 0 < (r - r₁) ^ 2 + x ^ 2) :
    gijk n (i + 1) j k r r₁ x = deriv (fun t ↦ gijk n i j k t r₁ x) r :=
  (hasDerivAt_gijk_r n i j k hr hr₁ hsep).deriv.symm

/-- Exact `HasDerivAt` slice formula in `r₁` for `Papers.arxiv_2301_01179.gijk` on `greensDomain`.
-/
theorem hasDerivAt_gijk_r1 (n : ℤ) (i j k : ℕ) {r r₁ x : ℝ} (hr : 0 < r) (hr₁ : 0 < r₁)
    (hsep : 0 < (r - r₁) ^ 2 + x ^ 2) :
    HasDerivAt (fun t ↦ gijk n i j k r t x) (gijk n i (j + 1) k r r₁ x) r₁ := by
  have hp : WithLp.toLp 2 ![r, r₁, x] ∈ greensDomain := ⟨hr, hr₁, hsep⟩
  have h := hasDerivAt_gijkVec_comp n i j k 1 (hasDerivAt_toLp3_r1 r r₁ x) hp
  have hperm :
      (1 :: (List.replicate i (0 : Fin 3) ++ List.replicate j 1 ++ List.replicate k 2)).Perm
        (List.replicate i 0 ++ List.replicate (j + 1) 1 ++ List.replicate k 2) := by
    rw [List.replicate_succ, List.append_assoc, List.append_assoc, List.cons_append]
    exact List.perm_middle.symm
  rw [perm_coordinateDeriv_eq_on_isOpen hperm isOpen_greensDomain
    (contDiffOn_modalGreensVec n ⊤) hp, ← gijk_def] at h
  exact h

/-- Slice-derivative formula in `r₁`:
`g^{(n)}_{i,j+1,k}(r, r₁, x) = ∂_{r₁} g^{(n)}_{i,j,k}(r, r₁, x)` away from collision. -/
theorem gijk_succ_r1 (n : ℤ) (i j k : ℕ) {r r₁ x : ℝ} (hr : 0 < r) (hr₁ : 0 < r₁)
    (hsep : 0 < (r - r₁) ^ 2 + x ^ 2) :
    gijk n i (j + 1) k r r₁ x = deriv (fun t ↦ gijk n i j k r t x) r₁ :=
  (hasDerivAt_gijk_r1 n i j k hr hr₁ hsep).deriv.symm

/-- Exact `HasDerivAt` slice formula in `x` for `Papers.arxiv_2301_01179.gijk` on `greensDomain`.
-/
theorem hasDerivAt_gijk_x (n : ℤ) (i j k : ℕ) {r r₁ x : ℝ} (hr : 0 < r) (hr₁ : 0 < r₁)
    (hsep : 0 < (r - r₁) ^ 2 + x ^ 2) :
    HasDerivAt (fun t ↦ gijk n i j k r r₁ t) (gijk n i j (k + 1) r r₁ x) x := by
  have hp : WithLp.toLp 2 ![r, r₁, x] ∈ greensDomain := ⟨hr, hr₁, hsep⟩
  have h := hasDerivAt_gijkVec_comp n i j k 2 (hasDerivAt_toLp3_x r r₁ x) hp
  have hperm :
      (2 :: (List.replicate i (0 : Fin 3) ++ List.replicate j 1 ++ List.replicate k 2)).Perm
        (List.replicate i 0 ++ List.replicate j 1 ++ List.replicate (k + 1) 2) := by
    rw [List.replicate_succ]; exact List.perm_middle.symm
  rw [perm_coordinateDeriv_eq_on_isOpen hperm isOpen_greensDomain
    (contDiffOn_modalGreensVec n ⊤) hp, ← gijk_def] at h
  exact h

/-- Slice-derivative formula in `x`:
`g^{(n)}_{i,j,k+1}(r, r₁, x) = ∂_x g^{(n)}_{i,j,k}(r, r₁, x)` away from collision. -/
theorem gijk_succ_x (n : ℤ) (i j k : ℕ) {r r₁ x : ℝ} (hr : 0 < r) (hr₁ : 0 < r₁)
    (hsep : 0 < (r - r₁) ^ 2 + x ^ 2) :
    gijk n i j (k + 1) r r₁ x = deriv (fun t ↦ gijk n i j k r r₁ t) x :=
  (hasDerivAt_gijk_x n i j k hr hr₁ hsep).deriv.symm

/-- Away from collision, `g^{(n)}_{i,j,k}(r, r₁, x)` equals the `k`-th one-dimensional derivative
`iteratedDeriv k` in `x` of `t ↦ g^{(n)}_{i,j,0}(r, r₁, t)`. -/
theorem gijk_eq_iteratedDeriv_x (n : ℤ) (i j k : ℕ) {r r₁ x : ℝ} (hr : 0 < r) (hr₁ : 0 < r₁)
    (hsep : 0 < (r - r₁) ^ 2 + x ^ 2) :
    gijk n i j k r r₁ x = iteratedDeriv k (fun t ↦ gijk n i j 0 r r₁ t) x := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    have hopen : IsOpen {t : ℝ | 0 < (r - r₁) ^ 2 + t ^ 2} :=
      isOpen_lt continuous_const (continuous_const.add (continuous_id.pow 2))
    have hev : (fun t ↦ gijk n i j k r r₁ t) =ᶠ[𝓝 x]
        iteratedDeriv k (fun s ↦ gijk n i j 0 r r₁ s) :=
      Filter.Eventually.mono (hopen.mem_nhds hsep) fun _ ht ↦ ih ht
    rw [gijk_succ_x n i j k hr hr₁ hsep, hev.deriv_eq, ← iteratedDeriv_succ]

/-- Pure axial derivative representation: away from collision,
`g^{(n)}_{0,0,k}(r, r₁, x) = iteratedDeriv k (fun t ↦ modalGreens n r r₁ t) x`. -/
theorem gijk_zero_zero_k_eq_iteratedDeriv (n : ℤ) (k : ℕ) {r r₁ x : ℝ} (hr : 0 < r)
    (hr₁ : 0 < r₁) (hsep : 0 < (r - r₁) ^ 2 + x ^ 2) :
    gijk n 0 0 k r r₁ x = iteratedDeriv k (fun t ↦ modalGreens n r r₁ t) x := by
  simpa using gijk_eq_iteratedDeriv_x n 0 0 k hr hr₁ hsep

/-- Azimuthal mode parity of `Papers.arxiv_2301_01179.gijk`: `g^{(-n)}_{i,j,k} = g^{(n)}_{i,j,k}`.
-/
@[simp, grind =]
theorem gijk_neg_mode (n : ℤ) (i j k : ℕ) (r r₁ x : ℝ) :
    gijk (-n) i j k r r₁ x = gijk n i j k r r₁ x := by
  rw [gijk_def, gijk_def, show modalGreensVec (-n) = modalGreensVec n from
    funext fun p ↦ modalGreens_neg n (p 0) (p 1) (p 2)]

/-- Azimuthal mode parity of `Papers.arxiv_2301_01179.gnbar`:
`\bar{g}^{(-n)}_{i,j,k} = \bar{g}^{(n)}_{i,j,k}`. -/
@[simp, grind =]
theorem gnbar_neg_mode (n : ℤ) (i j k : ℕ) (r r₁ x : ℝ) :
    gnbar (-n) i j k r r₁ x = gnbar n i j k r r₁ x := by
  rw [gnbar_def, gnbar_def, gijk_neg_mode]

/-- Mode `n = -1` symmetry `g^{(-1)}_{i,j,k} = g^{(1)}_{i,j,k}` used when initializing `n = 0`. -/
theorem gijk_neg_one (i j k : ℕ) (r r₁ x : ℝ) :
    gijk (-1) i j k r r₁ x = gijk 1 i j k r r₁ x := gijk_neg_mode 1 i j k r r₁ x

/-- Mode `n = -1` symmetry `\bar{g}^{(-1)}_{i,j,k} = \bar{g}^{(1)}_{i,j,k}` used when initializing
`n = 0` derivative recursions. -/
theorem gnbar_neg_one (i j k : ℕ) (r r₁ x : ℝ) :
    gnbar (-1) i j k r r₁ x = gnbar 1 i j k r r₁ x := gnbar_neg_mode 1 i j k r r₁ x

private noncomputable def swapRadialCLM :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  ContinuousLinearMap.smulRight (EuclideanSpace.proj 1) (EuclideanSpace.single 0 1) +
    ContinuousLinearMap.smulRight (EuclideanSpace.proj 0) (EuclideanSpace.single 1 1) +
    ContinuousLinearMap.smulRight (EuclideanSpace.proj 2) (EuclideanSpace.single 2 1)

private lemma swapRadialCLM_comp_self :
    swapRadialCLM.comp swapRadialCLM = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3)) := by
  ext p idx; fin_cases idx <;> simp [swapRadialCLM]

private noncomputable def swapRadialCLE :
    EuclideanSpace ℝ (Fin 3) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  ContinuousLinearEquiv.equivOfInverse' swapRadialCLM swapRadialCLM
    swapRadialCLM_comp_self swapRadialCLM_comp_self

/-- Radial-swap symmetry of `Papers.arxiv_2301_01179.gijk` on `greensDomain`:
`g^{(n)}_{j,i,k}(r₁, r, x) = g^{(n)}_{i,j,k}(r, r₁, x)`. -/
theorem gijk_swap_r (n : ℤ) (i j k : ℕ) {r r₁ x : ℝ} (hr : 0 < r) (hr₁ : 0 < r₁)
    (hsep : 0 < (r - r₁) ^ 2 + x ^ 2) :
    gijk n j i k r₁ r x = gijk n i j k r r₁ x := by
  have hp : WithLp.toLp 2 ![r, r₁, x] ∈ greensDomain := ⟨hr, hr₁, hsep⟩
  have hfn : modalGreensVec n ∘ swapRadialCLE = modalGreensVec n := by
    ext p
    have h0 : swapRadialCLE p 0 = p 1 := by simp [swapRadialCLE, swapRadialCLM]
    have h1 : swapRadialCLE p 1 = p 0 := by simp [swapRadialCLE, swapRadialCLM]
    have h2 : swapRadialCLE p 2 = p 2 := by simp [swapRadialCLE, swapRadialCLM]
    simp [h0, h1, h2, modalGreens_comm]
  have htoLp : swapRadialCLE (WithLp.toLp 2 ![r₁, r, x]) = WithLp.toLp 2 ![r, r₁, x] := by
    ext idx; fin_cases idx <;> simp [swapRadialCLE, swapRadialCLM]
  have hs0 : swapRadialCLE (EuclideanSpace.single 0 1) = EuclideanSpace.single 1 1 := by
    ext idx; fin_cases idx <;> simp [swapRadialCLE, swapRadialCLM]
  have hs1 : swapRadialCLE (EuclideanSpace.single 1 1) = EuclideanSpace.single 0 1 := by
    ext idx; fin_cases idx <;> simp [swapRadialCLE, swapRadialCLM]
  have hs2 : swapRadialCLE (EuclideanSpace.single 2 1) = EuclideanSpace.single 2 1 := by
    ext idx; fin_cases idx <;> simp [swapRadialCLE, swapRadialCLM]
  let α : List (Fin 3) := List.replicate j 0 ++ List.replicate i 1 ++ List.replicate k 2
  let β : List (Fin 3) := List.replicate j 1 ++ List.replicate i 0 ++ List.replicate k 2
  have hcle := coordinateDeriv_comp_cle swapRadialCLE α (modalGreensVec n)
    (WithLp.toLp 2 ![r₁, r, x])
  have hmap : (α.map fun c ↦ swapRadialCLE (EuclideanSpace.single c 1)) =
      β.map fun c ↦ EuclideanSpace.single c 1 := by simp [α, β, hs0, hs1, hs2]
  rw [hfn, htoLp, hmap, ← TauCeti.coordinateDeriv_eq_iteratedFDerivAlong] at hcle
  have hperm : β.Perm (List.replicate i 0 ++ List.replicate j 1 ++ List.replicate k 2) :=
    (List.perm_append_comm (l₁ := List.replicate j (1 : Fin 3))
      (l₂ := List.replicate i 0)).append_right (List.replicate k 2)
  rw [gijk_def, hcle, gijk_def]
  exact perm_coordinateDeriv_eq_on_isOpen hperm isOpen_greensDomain
    (contDiffOn_modalGreensVec n ⊤) hp

/-- Radial-swap symmetry of `Papers.arxiv_2301_01179.gnbar` on `greensDomain`:
`\bar{g}^{(n)}_{j,i,k}(r₁, r, x) = \bar{g}^{(n)}_{i,j,k}(r, r₁, x)`. -/
theorem gnbar_swap_r (n : ℤ) (i j k : ℕ) {r r₁ x : ℝ} (hr : 0 < r) (hr₁ : 0 < r₁)
    (hsep : 0 < (r - r₁) ^ 2 + x ^ 2) :
    gnbar n j i k r₁ r x = gnbar n i j k r r₁ x := by
  rw [gnbar_def, gnbar_def, gijk_swap_r n i j k hr hr₁ hsep,
    show j.factorial * i.factorial * k.factorial = i.factorial * j.factorial * k.factorial by ring]

private noncomputable def negAxialCLM :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3)) -
    (2 : ℝ) • ContinuousLinearMap.smulRight (EuclideanSpace.proj 2) (EuclideanSpace.single 2 1)

private lemma negAxialCLM_comp_self :
    negAxialCLM.comp negAxialCLM = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3)) := by
  ext p idx; fin_cases idx <;> simp [negAxialCLM]; ring

private noncomputable def negAxialCLE :
    EuclideanSpace ℝ (Fin 3) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  ContinuousLinearEquiv.equivOfInverse' negAxialCLM negAxialCLM
    negAxialCLM_comp_self negAxialCLM_comp_self

private lemma iteratedFDerivAlong_replicate_neg {d : ℕ} (k : ℕ) (v : EuclideanSpace ℝ (Fin d))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    TauCeti.iteratedFDerivAlong ℝ (List.replicate k (-v)) f =
      ((-1 : ℝ) ^ k) • TauCeti.iteratedFDerivAlong ℝ (List.replicate k v) f := by
  induction k with
  | zero => ext p; simp
  | succ k ih =>
    ext p
    rw [List.replicate_succ, List.replicate_succ, TauCeti.iteratedFDerivAlong_cons_apply,
      Pi.smul_apply, TauCeti.iteratedFDerivAlong_cons_apply, ih, map_neg,
      fderiv_const_smul_field, Pi.smul_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
      smul_eq_mul, pow_succ]
    ring

/-- Axial-reflection parity of `Papers.arxiv_2301_01179.gijk`:
`g^{(n)}_{i,j,k}(r, r₁, -x) = (-1)^k g^{(n)}_{i,j,k}(r, r₁, x)`. -/
@[simp, grind =]
theorem gijk_neg_x (n : ℤ) (i j k : ℕ) (r r₁ x : ℝ) :
    gijk n i j k r r₁ (-x) = (-1 : ℝ) ^ k * gijk n i j k r r₁ x := by
  have hfn : modalGreensVec n ∘ negAxialCLE = modalGreensVec n := by
    ext p
    have h0 : negAxialCLE p 0 = p 0 := by simp [negAxialCLE, negAxialCLM]
    have h1 : negAxialCLE p 1 = p 1 := by simp [negAxialCLE, negAxialCLM]
    have h2 : negAxialCLE p 2 = -p 2 := by simp [negAxialCLE, negAxialCLM]; ring
    simp [h0, h1, h2]
  have htoLp : negAxialCLE (WithLp.toLp 2 ![r, r₁, -x]) = WithLp.toLp 2 ![r, r₁, x] := by
    ext idx; fin_cases idx <;> simp [negAxialCLE, negAxialCLM]; ring
  have hs0 : negAxialCLE (EuclideanSpace.single 0 1) = EuclideanSpace.single 0 1 := by
    ext idx; fin_cases idx <;> simp [negAxialCLE, negAxialCLM]
  have hs1 : negAxialCLE (EuclideanSpace.single 1 1) = EuclideanSpace.single 1 1 := by
    ext idx; fin_cases idx <;> simp [negAxialCLE, negAxialCLM]
  have hs2 : negAxialCLE (EuclideanSpace.single 2 1) = -EuclideanSpace.single 2 1 := by
    ext idx; fin_cases idx <;> simp [negAxialCLE, negAxialCLM]; norm_num
  let α : List (Fin 3) := List.replicate i 0 ++ List.replicate j 1 ++ List.replicate k 2
  have hcle := coordinateDeriv_comp_cle negAxialCLE α (modalGreensVec n)
    (WithLp.toLp 2 ![r, r₁, -x])
  have hmap : (α.map fun c ↦ negAxialCLE (EuclideanSpace.single c 1)) =
      (List.replicate i (0 : Fin 3) ++ List.replicate j 1).map
          (fun c ↦ EuclideanSpace.single c 1) ++
        List.replicate k (-EuclideanSpace.single 2 1) := by
    simp [α, hs0, hs1, hs2]
  rw [hfn, htoLp, hmap, TauCeti.iteratedFDerivAlong_append, iteratedFDerivAlong_replicate_neg,
    ← List.map_replicate (f := fun c : Fin 3 ↦ EuclideanSpace.single c 1),
    ← TauCeti.coordinateDeriv_eq_iteratedFDerivAlong,
    ← TauCeti.coordinateDeriv_eq_iteratedFDerivAlong,
    TauCeti.coordinateDeriv_const_smul, ← TauCeti.coordinateDeriv_append, Pi.smul_apply,
    smul_eq_mul] at hcle
  rw [gijk_def, gijk_def]; exact hcle

/-- Axial-reflection parity of `Papers.arxiv_2301_01179.gnbar`:
`\bar{g}^{(n)}_{i,j,k}(r, r₁, -x) = (-1)^k \bar{g}^{(n)}_{i,j,k}(r, r₁, x)`. -/
@[simp, grind =]
theorem gnbar_neg_x (n : ℤ) (i j k : ℕ) (r r₁ x : ℝ) :
    gnbar n i j k r r₁ (-x) = (-1 : ℝ) ^ k * gnbar n i j k r r₁ x := by
  rw [gnbar_def, gnbar_def, gijk_neg_x]; ring

/-! ### Exact `(0,0,k)`, `(1,0,k)`, `(0,1,k)`, and `(1,1,k)` derivative recursions -/

/-- Squared sum-of-radii shifted distance `ρ₊² = (r + r₁)² + x²`. -/
def rhoPlusSq (r r₁ x : ℝ) : ℝ := (r + r₁) ^ 2 + x ^ 2

/-- Unfolding identity for `Papers.arxiv_2301_01179.rhoPlusSq`. -/
theorem rhoPlusSq_def (r r₁ x : ℝ) : rhoPlusSq r r₁ x = (r + r₁) ^ 2 + x ^ 2 := rfl

/-- Radial symmetry of `Papers.arxiv_2301_01179.rhoPlusSq`. -/
theorem rhoPlusSq_comm (r r₁ x : ℝ) : rhoPlusSq r r₁ x = rhoPlusSq r₁ r x := by
  rw [rhoPlusSq_def, rhoPlusSq_def]; ring

/-- Axial-reflection symmetry of `Papers.arxiv_2301_01179.rhoPlusSq`. -/
@[simp, grind =]
theorem rhoPlusSq_neg_x (r r₁ x : ℝ) : rhoPlusSq r r₁ (-x) = rhoPlusSq r r₁ x := by
  rw [rhoPlusSq_def, rhoPlusSq_def, neg_sq]

/-- Strict positivity of `Papers.arxiv_2301_01179.rhoPlusSq` for `0 < r` and `0 < r₁`. -/
theorem rhoPlusSq_pos {r r₁ : ℝ} (hr : 0 < r) (hr₁ : 0 < r₁) (x : ℝ) :
    0 < rhoPlusSq r r₁ x := by rw [rhoPlusSq_def]; positivity

/-- Squared difference-of-radii distance `ρ₋² = (r - r₁)² + x²`. -/
def rhoMinusSq (r r₁ x : ℝ) : ℝ := (r - r₁) ^ 2 + x ^ 2

/-- Unfolding identity for `Papers.arxiv_2301_01179.rhoMinusSq`. -/
theorem rhoMinusSq_def (r r₁ x : ℝ) : rhoMinusSq r r₁ x = (r - r₁) ^ 2 + x ^ 2 := rfl

/-- Radial symmetry of `Papers.arxiv_2301_01179.rhoMinusSq`. -/
theorem rhoMinusSq_comm (r r₁ x : ℝ) : rhoMinusSq r r₁ x = rhoMinusSq r₁ r x := by
  rw [rhoMinusSq_def, rhoMinusSq_def]; ring

/-- Axial-reflection symmetry of `Papers.arxiv_2301_01179.rhoMinusSq`. -/
@[simp, grind =]
theorem rhoMinusSq_neg_x (r r₁ x : ℝ) : rhoMinusSq r r₁ (-x) = rhoMinusSq r r₁ x := by
  rw [rhoMinusSq_def, rhoMinusSq_def, neg_sq]

private lemma deriv_legendreQHalf_div_eq (n : ℤ) {r r₁ x : ℝ} (hr : 0 < r) (hr₁ : 0 < r₁)
    (hsep : 0 < rhoMinusSq r r₁ x) :
    deriv (legendreQHalf n) (toroidalChi r r₁ x) /
        (2 * Real.pi * Real.sqrt (r * r₁)) =
      ((n : ℝ) - 1 / 2) * (r * r₁) *
        ((modalGreens n r r₁ x + modalGreens (n - 1) r r₁ x) / rhoPlusSq r r₁ x +
          (modalGreens n r r₁ x - modalGreens (n - 1) r r₁ x) / rhoMinusSq r r₁ x) := by
  have hχ : 1 < toroidalChi r r₁ x := (one_lt_toroidalChi_iff hr hr₁ x).mpr hsep
  have hr_ne : r ≠ 0 := hr.ne'
  have hr1_ne : r₁ ≠ 0 := hr₁.ne'
  have hplus_ne : rhoPlusSq r r₁ x ≠ 0 := (rhoPlusSq_pos hr hr₁ x).ne'
  have hminus_ne : rhoMinusSq r r₁ x ≠ 0 := hsep.ne'
  have hden_ne : 2 * Real.pi * Real.sqrt (r * r₁) ≠ 0 := by positivity
  have hχ_plus : toroidalChi r r₁ x + 1 = rhoPlusSq r r₁ x / (2 * r * r₁) := by
    rw [toroidalChi_def, rhoPlusSq_def]; field_simp; ring
  have hχ_minus : toroidalChi r r₁ x - 1 = rhoMinusSq r r₁ x / (2 * r * r₁) := by
    rw [toroidalChi_def, rhoMinusSq_def]; field_simp; ring
  have hχ_sq : toroidalChi r r₁ x ^ 2 - 1 =
      (toroidalChi r r₁ x + 1) * (toroidalChi r r₁ x - 1) := by ring
  have hnum : toroidalChi r r₁ x * legendreQHalf n (toroidalChi r r₁ x) -
        legendreQHalf (n - 1) (toroidalChi r r₁ x) =
      ((legendreQHalf n (toroidalChi r r₁ x) +
          legendreQHalf (n - 1) (toroidalChi r r₁ x)) * (toroidalChi r r₁ x - 1) +
        (legendreQHalf n (toroidalChi r r₁ x) -
          legendreQHalf (n - 1) (toroidalChi r r₁ x)) * (toroidalChi r r₁ x + 1)) / 2 := by
    ring
  rw [deriv_legendreQHalf n hχ, modalGreens_eq_legendreQHalf n hr hr₁ hsep,
    modalGreens_eq_legendreQHalf (n - 1) hr hr₁ hsep, hnum, hχ_sq, hχ_plus, hχ_minus]
  field_simp

/-- Exact first axial derivative formula away from collision:
`\bar{g}^{(n)}_{0,0,1} = (n - 1/2) [(\bar{g}^{(n)}_{0,0,0} + \bar{g}^{(n-1)}_{0,0,0}) (x / ρ₊²) +
(\bar{g}^{(n)}_{0,0,0} - \bar{g}^{(n-1)}_{0,0,0}) (x / ρ₋²)]`. -/
theorem gnbar_zero_zero_one (n : ℤ) {r r₁ x : ℝ} (hr : 0 < r) (hr₁ : 0 < r₁)
    (hsep : 0 < rhoMinusSq r r₁ x) :
    gnbar n 0 0 1 r r₁ x =
      ((n : ℝ) - 1 / 2) *
        ((gnbar n 0 0 0 r r₁ x + gnbar (n - 1) 0 0 0 r r₁ x) * (x / rhoPlusSq r r₁ x) +
          (gnbar n 0 0 0 r r₁ x - gnbar (n - 1) 0 0 0 r r₁ x) * (x / rhoMinusSq r r₁ x)) := by
  have hχ : 1 < toroidalChi r r₁ x := (one_lt_toroidalChi_iff hr hr₁ x).mpr hsep
  have hopen : IsOpen {t : ℝ | 0 < rhoMinusSq r r₁ t} :=
    isOpen_lt continuous_const (continuous_const.add (continuous_id.pow 2))
  have hev : (fun t ↦ modalGreens n r r₁ t) =ᶠ[𝓝 x]
      fun t ↦ legendreQHalf n (toroidalChi r r₁ t) / (2 * Real.pi * Real.sqrt (r * r₁)) :=
    Filter.Eventually.mono (hopen.mem_nhds hsep) fun _ ht ↦
      modalGreens_eq_legendreQHalf n hr hr₁ ht
  have hr_ne : r ≠ 0 := hr.ne'
  have hr1_ne : r₁ ≠ 0 := hr₁.ne'
  have hχ_deriv : HasDerivAt (fun t ↦ toroidalChi r r₁ t) (x / (r * r₁)) x := by
    rw [show (fun t ↦ toroidalChi r r₁ t) = fun t ↦ (r ^ 2 + r₁ ^ 2 + t ^ 2) / (2 * r * r₁) from
      funext (toroidalChi_def r r₁)]
    refine (((hasDerivAt_pow 2 x).const_add (r ^ 2 + r₁ ^ 2)).div_const
      (2 * r * r₁)).congr_deriv ?_
    field_simp; ring
  have hQ_deriv : HasDerivAt
      (fun t ↦ legendreQHalf n (toroidalChi r r₁ t) / (2 * Real.pi * Real.sqrt (r * r₁)))
      ((deriv (legendreQHalf n) (toroidalChi r r₁ x) * (x / (r * r₁))) /
        (2 * Real.pi * Real.sqrt (r * r₁))) x := by
    have h1 := (hasDerivAt_legendreQHalf n hχ).comp x hχ_deriv
    rw [← deriv_legendreQHalf n hχ] at h1
    exact h1.div_const (2 * Real.pi * Real.sqrt (r * r₁))
  have h1 : gnbar n 0 0 1 r r₁ x = deriv (fun t ↦ modalGreens n r r₁ t) x := by
    rw [gnbar_def, gijk_succ_x n 0 0 0 hr hr₁ hsep]; simp
  rw [h1, hev.deriv_eq, hQ_deriv.deriv,
    show deriv (legendreQHalf n) (toroidalChi r r₁ x) * (x / (r * r₁)) /
        (2 * Real.pi * Real.sqrt (r * r₁)) =
      (deriv (legendreQHalf n) (toroidalChi r r₁ x) /
        (2 * Real.pi * Real.sqrt (r * r₁))) * (x / (r * r₁)) by ring,
    deriv_legendreQHalf_div_eq n hr hr₁ hsep, gnbar_zero_zero_zero, gnbar_zero_zero_zero]
  field_simp

private lemma contDiffAt_modalGreens_x (m : ℤ) (N : ℕ∞) {r r₁ x : ℝ} (hr : 0 < r) (hr₁ : 0 < r₁)
    (hsep : 0 < rhoMinusSq r r₁ x) :
    ContDiffAt ℝ N (fun t ↦ modalGreens m r r₁ t) x := by
  have hp : WithLp.toLp 2 ![r, r₁, x] ∈ greensDomain := ⟨hr, hr₁, hsep⟩
  have hslice :
      ContDiff ℝ N (fun t : ℝ ↦ (WithLp.toLp 2 ![r, r₁, t] : EuclideanSpace ℝ (Fin 3))) := by
    rw [show (fun t : ℝ ↦ (WithLp.toLp 2 ![r, r₁, t] : EuclideanSpace ℝ (Fin 3))) =
      fun t ↦ (r • EuclideanSpace.single 0 1 + r₁ • EuclideanSpace.single 1 1) +
        t • EuclideanSpace.single 2 1 by ext t idx; rw [toLp3_eq_sum_single]]
    exact contDiff_const.add (contDiff_id.smul contDiff_const)
  exact ((contDiffOn_modalGreensVec m N).contDiffAt (isOpen_greensDomain.mem_nhds hp)).comp x
    hslice.contDiffAt

private lemma iteratedDeriv_modalGreens_eq_gnbar (m : ℤ) (p : ℕ) {r r₁ x : ℝ} (hr : 0 < r)
    (hr₁ : 0 < r₁) (hsep : 0 < rhoMinusSq r r₁ x) :
    iteratedDeriv p (fun t ↦ modalGreens m r r₁ t) x =
      (p.factorial : ℝ) * gnbar m 0 0 p r r₁ x := by
  rw [← gijk_zero_zero_k_eq_iteratedDeriv m p hr hr₁ hsep, gnbar_def]
  simp only [Nat.factorial_zero, one_mul]
  have hfac : (p.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero p)
  field_simp [hfac]

/-- Higher-order axial derivative recursion away from collision: expresses
`\bar{g}^{(n)}_{0,0,k+1}` via Leibniz convolution of `\bar{g}^{(n)}_{0,0,k-q} ±
\bar{g}^{(n-1)}_{0,0,k-q}` with `∂_x^q (x / ρ₊²)` and `∂_x^q (x / ρ₋²)`. -/
theorem gnbar_zero_zero_succ (n : ℤ) (k : ℕ) {r r₁ x : ℝ} (hr : 0 < r) (hr₁ : 0 < r₁)
    (hsep : 0 < rhoMinusSq r r₁ x) :
    gnbar n 0 0 (k + 1) r r₁ x =
      ((n : ℝ) - 1 / 2) *
        ∑ q ∈ Finset.range (k + 1),
          (1 / ((q.factorial : ℝ) * ((k : ℝ) + 1))) *
            ((gnbar n 0 0 (k - q) r r₁ x + gnbar (n - 1) 0 0 (k - q) r r₁ x) *
                iteratedDeriv q (fun t ↦ t / rhoPlusSq r r₁ t) x +
              (gnbar n 0 0 (k - q) r r₁ x - gnbar (n - 1) 0 0 (k - q) r r₁ x) *
                iteratedDeriv q (fun t ↦ t / rhoMinusSq r r₁ t) x) := by
  have hopen : IsOpen {t : ℝ | 0 < rhoMinusSq r r₁ t} :=
    isOpen_lt continuous_const (continuous_const.add (continuous_id.pow 2))
  have hev : deriv (fun t ↦ modalGreens n r r₁ t) =ᶠ[𝓝 x]
      fun t ↦ ((n : ℝ) - 1 / 2) *
        ((t / rhoPlusSq r r₁ t) * (modalGreens n r r₁ t + modalGreens (n - 1) r r₁ t) +
          (t / rhoMinusSq r r₁ t) * (modalGreens n r r₁ t - modalGreens (n - 1) r r₁ t)) := by
    filter_upwards [hopen.mem_nhds hsep] with t ht
    have h1 := gnbar_zero_zero_one n hr hr₁ ht
    have hderiv : gnbar n 0 0 1 r r₁ t = deriv (fun s ↦ modalGreens n r r₁ s) t := by
      rw [gnbar_def, gijk_succ_x n 0 0 0 hr hr₁ ht]; simp
    rw [hderiv, gnbar_zero_zero_zero, gnbar_zero_zero_zero] at h1; linarith
  have hGn := contDiffAt_modalGreens_x n k hr hr₁ hsep
  have hGm := contDiffAt_modalGreens_x (n - 1) k hr hr₁ hsep
  have hf_plus : ContDiffAt ℝ (k : ℕ∞) (fun t ↦ t / rhoPlusSq r r₁ t) x :=
    contDiffAt_id.div (contDiffAt_const.add (contDiffAt_id.pow 2)) (rhoPlusSq_pos hr hr₁ x).ne'
  have hf_minus : ContDiffAt ℝ (k : ℕ∞) (fun t ↦ t / rhoMinusSq r r₁ t) x :=
    contDiffAt_id.div (contDiffAt_const.add (contDiffAt_id.pow 2)) hsep.ne'
  have hsum_add := hGn.add hGm
  have hsum_sub := hGn.sub hGm
  rw [gnbar_def, gijk_zero_zero_k_eq_iteratedDeriv n (k + 1) hr hr₁ hsep, iteratedDeriv_succ',
    hev.iteratedDeriv_eq k, iteratedDeriv_const_mul_field,
    iteratedDeriv_fun_add (hf_plus.mul hsum_add) (hf_minus.mul hsum_sub),
    iteratedDeriv_fun_mul hf_plus hsum_add, iteratedDeriv_fun_mul hf_minus hsum_sub,
    ← Finset.sum_add_distrib]
  simp only [Nat.factorial_zero, one_mul, Nat.factorial_succ]
  rw [mul_comm (((k + 1) * k.factorial : ℕ) : ℝ)⁻¹, mul_assoc, Finset.sum_mul]
  refine congrArg (((n : ℝ) - 1 / 2) * ·) (Finset.sum_congr rfl fun q hq ↦ ?_)
  have hqk : q ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp hq)
  have hGn_sub := contDiffAt_modalGreens_x n (k - q) hr hr₁ hsep
  have hGm_sub := contDiffAt_modalGreens_x (n - 1) (k - q) hr hr₁ hsep
  rw [iteratedDeriv_fun_add hGn_sub hGm_sub, iteratedDeriv_fun_sub hGn_sub hGm_sub,
    iteratedDeriv_modalGreens_eq_gnbar n (k - q) hr hr₁ hsep,
    iteratedDeriv_modalGreens_eq_gnbar (n - 1) (k - q) hr hr₁ hsep]
  have hchoose : (k.choose q : ℝ) * (q.factorial : ℝ) * ((k - q).factorial : ℝ) =
      (k.factorial : ℝ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hqk
  have hqf : (q.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero q)
  have hkf : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hk1 : ((k : ℝ) + 1) ≠ 0 := by positivity
  push_cast; field_simp [hqf, hkf, hk1]
  linear_combination
    (iteratedDeriv q (fun t ↦ t / rhoPlusSq r r₁ t) x *
        (gnbar n 0 0 (k - q) r r₁ x + gnbar (n - 1) 0 0 (k - q) r r₁ x) +
      iteratedDeriv q (fun t ↦ t / rhoMinusSq r r₁ t) x *
        (gnbar n 0 0 (k - q) r r₁ x - gnbar (n - 1) 0 0 (k - q) r r₁ x)) * hchoose

/-- Exact first radial derivative formula away from collision:
`\bar{g}^{(n)}_{1,0,0} = -\bar{g}^{(n)}_{0,0,0} / (2r) +
(n - 1/2) ((r² - r₁² - x²) / (2r)) [(\bar{g}^{(n)}_{0,0,0} + \bar{g}^{(n-1)}_{0,0,0}) / ρ₊² +
(\bar{g}^{(n)}_{0,0,0} - \bar{g}^{(n-1)}_{0,0,0}) / ρ₋²]`. -/
theorem gnbar_one_zero_zero (n : ℤ) {r r₁ x : ℝ} (hr : 0 < r) (hr₁ : 0 < r₁)
    (hsep : 0 < rhoMinusSq r r₁ x) :
    gnbar n 1 0 0 r r₁ x =
      -gnbar n 0 0 0 r r₁ x / (2 * r) +
        ((n : ℝ) - 1 / 2) * (r ^ 2 - r₁ ^ 2 - x ^ 2) / (2 * r) *
          ((gnbar n 0 0 0 r r₁ x + gnbar (n - 1) 0 0 0 r r₁ x) / rhoPlusSq r r₁ x +
            (gnbar n 0 0 0 r r₁ x - gnbar (n - 1) 0 0 0 r r₁ x) / rhoMinusSq r r₁ x) := by
  have hχ : 1 < toroidalChi r r₁ x := (one_lt_toroidalChi_iff hr hr₁ x).mpr hsep
  have hopen : IsOpen {t : ℝ | 0 < t ∧ 0 < rhoMinusSq t r₁ x} :=
    (isOpen_lt continuous_const continuous_id).inter
      (isOpen_lt continuous_const (((continuous_id.sub continuous_const).pow 2).add
        continuous_const))
  have hev : (fun t ↦ modalGreens n t r₁ x) =ᶠ[𝓝 r]
      fun t ↦ legendreQHalf n (toroidalChi t r₁ x) *
        (2 * Real.pi * Real.sqrt (t * r₁))⁻¹ := by
    filter_upwards [hopen.mem_nhds ⟨hr, hsep⟩] with t ht
    rw [modalGreens_eq_legendreQHalf n ht.1 hr₁ ht.2, div_eq_mul_inv]
  have hr_ne : r ≠ 0 := hr.ne'
  have hr1_ne : r₁ ≠ 0 := hr₁.ne'
  have hχ_deriv : HasDerivAt (fun t ↦ toroidalChi t r₁ x)
      ((r ^ 2 - r₁ ^ 2 - x ^ 2) / (2 * r ^ 2 * r₁)) r := by
    have hfun : (fun t ↦ toroidalChi t r₁ x) =
        fun t ↦ t / (2 * r₁) + ((r₁ ^ 2 + x ^ 2) / (2 * r₁)) * t⁻¹ := by
      ext t; rw [toroidalChi_def]
      by_cases ht : t = 0
      · subst ht; simp
      · field_simp [ht, hr1_ne]; ring
    rw [hfun]
    have hd1 := (hasDerivAt_id r).div_const (2 * r₁)
    have hd2 := (hasDerivAt_inv hr_ne).const_mul ((r₁ ^ 2 + x ^ 2) / (2 * r₁))
    refine (hd1.add hd2).congr_deriv ?_
    field_simp; ring
  have hden_deriv : HasDerivAt (fun t ↦ (2 * Real.pi * Real.sqrt (t * r₁))⁻¹)
      (-(2 * Real.pi * Real.sqrt (r * r₁))⁻¹ / (2 * r)) r := by
    have hmul_pos : 0 < r * r₁ := mul_pos hr hr₁
    have hsqrt_d : HasDerivAt (fun t ↦ 2 * Real.pi * Real.sqrt (t * r₁))
        (2 * Real.pi * (r₁ / (2 * Real.sqrt (r * r₁)))) r := by
      have hs := (Real.hasDerivAt_sqrt hmul_pos.ne').comp r ((hasDerivAt_id r).mul_const r₁)
      exact (hs.const_mul (2 * Real.pi)).congr_deriv (by ring)
    have hden_pos : 0 < 2 * Real.pi * Real.sqrt (r * r₁) := by positivity
    refine (hsqrt_d.inv hden_pos.ne').congr_deriv ?_
    have hsq : Real.sqrt (r * r₁) ^ 2 = r * r₁ := Real.sq_sqrt hmul_pos.le
    have hs_ne : Real.sqrt (r * r₁) ≠ 0 := (Real.sqrt_pos.mpr hmul_pos).ne'
    have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp
    rw [mul_comm r₁ r, hsq]
  have hQ_comp : HasDerivAt (fun t ↦ legendreQHalf n (toroidalChi t r₁ x))
      (deriv (legendreQHalf n) (toroidalChi r r₁ x) *
        ((r ^ 2 - r₁ ^ 2 - x ^ 2) / (2 * r ^ 2 * r₁))) r := by
    have h1 := (hasDerivAt_legendreQHalf n hχ).comp r hχ_deriv
    rwa [← deriv_legendreQHalf n hχ] at h1
  have hprod : HasDerivAt
      (fun t ↦ legendreQHalf n (toroidalChi t r₁ x) * (2 * Real.pi * Real.sqrt (t * r₁))⁻¹)
      (deriv (legendreQHalf n) (toroidalChi r r₁ x) *
          ((r ^ 2 - r₁ ^ 2 - x ^ 2) / (2 * r ^ 2 * r₁)) *
          (2 * Real.pi * Real.sqrt (r * r₁))⁻¹ +
        legendreQHalf n (toroidalChi r r₁ x) *
          (-(2 * Real.pi * Real.sqrt (r * r₁))⁻¹ / (2 * r))) r := hQ_comp.mul hden_deriv
  have h1 : gnbar n 1 0 0 r r₁ x = deriv (fun t ↦ modalGreens n t r₁ x) r := by
    rw [gnbar_def, gijk_succ_r n 0 0 0 hr hr₁ hsep]; simp
  rw [h1, hev.deriv_eq, hprod.deriv,
    show deriv (legendreQHalf n) (toroidalChi r r₁ x) *
        ((r ^ 2 - r₁ ^ 2 - x ^ 2) / (2 * r ^ 2 * r₁)) *
        (2 * Real.pi * Real.sqrt (r * r₁))⁻¹ =
      (deriv (legendreQHalf n) (toroidalChi r r₁ x) /
        (2 * Real.pi * Real.sqrt (r * r₁))) *
        ((r ^ 2 - r₁ ^ 2 - x ^ 2) / (2 * r ^ 2 * r₁)) by ring,
    show legendreQHalf n (toroidalChi r r₁ x) *
        (-(2 * Real.pi * Real.sqrt (r * r₁))⁻¹ / (2 * r)) =
      -modalGreens n r r₁ x / (2 * r) by
      rw [modalGreens_eq_legendreQHalf n hr hr₁ hsep]; ring,
    deriv_legendreQHalf_div_eq n hr hr₁ hsep, gnbar_zero_zero_zero, gnbar_zero_zero_zero]
  field_simp; ring

/-- Mixed radial-axial derivative recursion `(1, 0, k)` away from collision: expresses
`\bar{g}^{(n)}_{1,0,k}` via `\bar{g}^{(n)}_{0,0,k}` and the Leibniz convolution of
`\bar{g}^{(n)}_{0,0,k-q} ± \bar{g}^{(n-1)}_{0,0,k-q}` with `∂_x^q ((r² - r₁² - x²) / ρ_±²)`. -/
theorem gnbar_one_zero_k (n : ℤ) (k : ℕ) {r r₁ x : ℝ} (hr : 0 < r) (hr₁ : 0 < r₁)
    (hsep : 0 < rhoMinusSq r r₁ x) :
    gnbar n 1 0 k r r₁ x =
      -gnbar n 0 0 k r r₁ x / (2 * r) +
        (((n : ℝ) - 1 / 2) / (2 * r)) *
          ∑ q ∈ Finset.range (k + 1),
            (1 / (q.factorial : ℝ)) *
              ((gnbar n 0 0 (k - q) r r₁ x + gnbar (n - 1) 0 0 (k - q) r r₁ x) *
                  iteratedDeriv q (fun t ↦ (r ^ 2 - r₁ ^ 2 - t ^ 2) / rhoPlusSq r r₁ t) x +
                (gnbar n 0 0 (k - q) r r₁ x - gnbar (n - 1) 0 0 (k - q) r r₁ x) *
                  iteratedDeriv q (fun t ↦ (r ^ 2 - r₁ ^ 2 - t ^ 2) / rhoMinusSq r r₁ t) x) := by
  have hopen : IsOpen {t : ℝ | 0 < rhoMinusSq r r₁ t} :=
    isOpen_lt continuous_const (continuous_const.add (continuous_id.pow 2))
  have hev : (fun t ↦ gijk n 1 0 0 r r₁ t) =ᶠ[𝓝 x]
      fun t ↦ -modalGreens n r r₁ t / (2 * r) +
        (((n : ℝ) - 1 / 2) / (2 * r)) *
          (((r ^ 2 - r₁ ^ 2 - t ^ 2) / rhoPlusSq r r₁ t) *
              (modalGreens n r r₁ t + modalGreens (n - 1) r r₁ t) +
            ((r ^ 2 - r₁ ^ 2 - t ^ 2) / rhoMinusSq r r₁ t) *
              (modalGreens n r r₁ t - modalGreens (n - 1) r r₁ t)) := by
    filter_upwards [hopen.mem_nhds hsep] with t ht
    have h0 := gnbar_one_zero_zero n hr hr₁ ht
    have hg1 : gnbar n 1 0 0 r r₁ t = gijk n 1 0 0 r r₁ t := by simp [gnbar_def]
    rw [hg1, gnbar_zero_zero_zero, gnbar_zero_zero_zero] at h0; rw [h0]; ring
  have hGn := contDiffAt_modalGreens_x n k hr hr₁ hsep
  have hGm := contDiffAt_modalGreens_x (n - 1) k hr hr₁ hsep
  have hnum : ContDiffAt ℝ (k : ℕ∞) (fun t ↦ r ^ 2 - r₁ ^ 2 - t ^ 2) x :=
    contDiffAt_const.sub (contDiffAt_id.pow 2)
  have hf_plus : ContDiffAt ℝ (k : ℕ∞)
      (fun t ↦ (r ^ 2 - r₁ ^ 2 - t ^ 2) / rhoPlusSq r r₁ t) x :=
    hnum.div (contDiffAt_const.add (contDiffAt_id.pow 2)) (rhoPlusSq_pos hr hr₁ x).ne'
  have hf_minus : ContDiffAt ℝ (k : ℕ∞)
      (fun t ↦ (r ^ 2 - r₁ ^ 2 - t ^ 2) / rhoMinusSq r r₁ t) x :=
    hnum.div (contDiffAt_const.add (contDiffAt_id.pow 2)) hsep.ne'
  have hterm1 : ContDiffAt ℝ (k : ℕ∞) (fun t ↦ -modalGreens n r r₁ t / (2 * r)) x :=
    hGn.neg.div_const (2 * r)
  have hsum_add := hGn.add hGm
  have hsum_sub := hGn.sub hGm
  have hterm2 : ContDiffAt ℝ (k : ℕ∞)
      (fun t ↦ (((n : ℝ) - 1 / 2) / (2 * r)) *
        (((r ^ 2 - r₁ ^ 2 - t ^ 2) / rhoPlusSq r r₁ t) *
            (modalGreens n r r₁ t + modalGreens (n - 1) r r₁ t) +
          ((r ^ 2 - r₁ ^ 2 - t ^ 2) / rhoMinusSq r r₁ t) *
            (modalGreens n r r₁ t - modalGreens (n - 1) r r₁ t))) x :=
    contDiffAt_const.mul ((hf_plus.mul hsum_add).add (hf_minus.mul hsum_sub))
  have hkf : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  rw [gnbar_def, gijk_eq_iteratedDeriv_x n 1 0 k hr hr₁ hsep, hev.iteratedDeriv_eq k,
    iteratedDeriv_fun_add hterm1 hterm2, iteratedDeriv_div_const, iteratedDeriv_fun_neg,
    iteratedDeriv_modalGreens_eq_gnbar n k hr hr₁ hsep, iteratedDeriv_const_mul_field,
    iteratedDeriv_fun_add (hf_plus.mul hsum_add) (hf_minus.mul hsum_sub),
    iteratedDeriv_fun_mul hf_plus hsum_add, iteratedDeriv_fun_mul hf_minus hsum_sub,
    ← Finset.sum_add_distrib]
  simp only [Nat.factorial_one, Nat.factorial_zero, mul_one, one_mul]
  rw [mul_add]
  congr 1
  · field_simp [hkf]
  · rw [← mul_assoc, mul_comm ((k.factorial : ℝ)⁻¹), mul_assoc,
      Finset.mul_sum _ _ ((k.factorial : ℝ)⁻¹)]
    refine congrArg ((((n : ℝ) - 1 / 2) / (2 * r)) * ·) (Finset.sum_congr rfl fun q hq ↦ ?_)
    have hqk : q ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp hq)
    have hGn_sub := contDiffAt_modalGreens_x n (k - q) hr hr₁ hsep
    have hGm_sub := contDiffAt_modalGreens_x (n - 1) (k - q) hr hr₁ hsep
    rw [iteratedDeriv_fun_add hGn_sub hGm_sub, iteratedDeriv_fun_sub hGn_sub hGm_sub,
      iteratedDeriv_modalGreens_eq_gnbar n (k - q) hr hr₁ hsep,
      iteratedDeriv_modalGreens_eq_gnbar (n - 1) (k - q) hr hr₁ hsep]
    have hchoose : (k.choose q : ℝ) * (q.factorial : ℝ) * ((k - q).factorial : ℝ) =
        (k.factorial : ℝ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hqk
    have hqf : (q.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero q)
    field_simp [hqf, hkf]
    linear_combination
      (iteratedDeriv q (fun t ↦ (r ^ 2 - r₁ ^ 2 - t ^ 2) / rhoPlusSq r r₁ t) x *
          (gnbar n 0 0 (k - q) r r₁ x + gnbar (n - 1) 0 0 (k - q) r r₁ x) +
        iteratedDeriv q (fun t ↦ (r ^ 2 - r₁ ^ 2 - t ^ 2) / rhoMinusSq r r₁ t) x *
          (gnbar n 0 0 (k - q) r r₁ x - gnbar (n - 1) 0 0 (k - q) r r₁ x)) * hchoose

/-- Source-radial and axial derivative recursion `(0, 1, k)` away from collision, obtained from
`Papers.arxiv_2301_01179.gnbar_one_zero_k` by radial-swap symmetry `r ↔ r₁`. -/
theorem gnbar_zero_one_k (n : ℤ) (k : ℕ) {r r₁ x : ℝ} (hr : 0 < r) (hr₁ : 0 < r₁)
    (hsep : 0 < rhoMinusSq r r₁ x) :
    gnbar n 0 1 k r r₁ x =
      -gnbar n 0 0 k r r₁ x / (2 * r₁) +
        (((n : ℝ) - 1 / 2) / (2 * r₁)) *
          ∑ q ∈ Finset.range (k + 1),
            (1 / (q.factorial : ℝ)) *
              ((gnbar n 0 0 (k - q) r r₁ x + gnbar (n - 1) 0 0 (k - q) r r₁ x) *
                  iteratedDeriv q (fun t ↦ (r₁ ^ 2 - r ^ 2 - t ^ 2) / rhoPlusSq r r₁ t) x +
                (gnbar n 0 0 (k - q) r r₁ x - gnbar (n - 1) 0 0 (k - q) r r₁ x) *
                  iteratedDeriv q (fun t ↦ (r₁ ^ 2 - r ^ 2 - t ^ 2) / rhoMinusSq r r₁ t) x) := by
  have hsep_swap : 0 < rhoMinusSq r₁ r x := by rwa [rhoMinusSq_comm]
  rw [← gnbar_swap_r n 0 1 k hr hr₁ hsep, gnbar_one_zero_k n k hr₁ hr hsep_swap,
    gnbar_swap_r n 0 0 k hr hr₁ hsep]
  refine congrArg (-gnbar n 0 0 k r r₁ x / (2 * r₁) + ·)
    (congrArg ((((n : ℝ) - 1 / 2) / (2 * r₁)) * ·) (Finset.sum_congr rfl fun q _ ↦ ?_))
  rw [gnbar_swap_r n 0 0 (k - q) hr hr₁ hsep, gnbar_swap_r (n - 1) 0 0 (k - q) hr hr₁ hsep]
  simp_rw [rhoPlusSq_comm r₁ r, rhoMinusSq_comm r₁ r]

private lemma toLp2_eq_sum_single (s t : ℝ) :
    (WithLp.toLp 2 ![s, t] : EuclideanSpace ℝ (Fin 2)) =
      s • EuclideanSpace.single 0 1 + t • EuclideanSpace.single 1 1 := by
  ext idx; fin_cases idx <;> simp

private lemma hasDerivAt_toLp2_fst (s t : ℝ) :
    HasDerivAt (fun u : ℝ ↦ (WithLp.toLp 2 ![u, t] : EuclideanSpace ℝ (Fin 2)))
      (EuclideanSpace.single 0 1) s := by
  rw [show (fun u : ℝ ↦ (WithLp.toLp 2 ![u, t] : EuclideanSpace ℝ (Fin 2))) =
    fun u ↦ u • EuclideanSpace.single 0 1 + t • EuclideanSpace.single 1 1 by
    ext u idx; rw [toLp2_eq_sum_single]]
  have hd := (hasDerivAt_id s).smul_const (EuclideanSpace.single (𝕜 := ℝ) (0 : Fin 2) 1)
  simpa using hd.add_const (t • EuclideanSpace.single 1 1)

private lemma hasDerivAt_toLp2_snd (s t : ℝ) :
    HasDerivAt (fun u : ℝ ↦ (WithLp.toLp 2 ![s, u] : EuclideanSpace ℝ (Fin 2)))
      (EuclideanSpace.single 1 1) t := by
  rw [show (fun u : ℝ ↦ (WithLp.toLp 2 ![s, u] : EuclideanSpace ℝ (Fin 2))) =
    fun u ↦ s • EuclideanSpace.single 0 1 + u • EuclideanSpace.single 1 1 by
    ext u idx; rw [toLp2_eq_sum_single]]
  have hd := (hasDerivAt_id t).smul_const (EuclideanSpace.single (𝕜 := ℝ) (1 : Fin 2) 1)
  simpa using hd.const_add (s • EuclideanSpace.single 0 1)

private lemma iteratedDeriv_snd_eq_coordinateDeriv {F : ℝ → ℝ → ℝ}
    {W : Set (EuclideanSpace ℝ (Fin 2))} (hW : IsOpen W)
    (hF : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : EuclideanSpace ℝ (Fin 2) ↦ F (p 0) (p 1)) W)
    (q : ℕ) :
    ∀ p ∈ W, iteratedDeriv q (fun t ↦ F (p 0) t) (p 1) =
      TauCeti.coordinateDeriv (List.replicate q 1)
        (fun z : EuclideanSpace ℝ (Fin 2) ↦ F (z 0) (z 1)) p := by
  induction q with
  | zero => intro _ _; simp
  | succ q ih =>
    intro p hp
    have hcont_snd : Continuous fun t : ℝ ↦
        (WithLp.toLp 2 ![p 0, t] : EuclideanSpace ℝ (Fin 2)) := by
      rw [show (fun t : ℝ ↦ (WithLp.toLp 2 ![p 0, t] : EuclideanSpace ℝ (Fin 2))) =
        fun t ↦ p 0 • EuclideanSpace.single 0 1 + t • EuclideanSpace.single 1 1 by
        ext t idx; rw [toLp2_eq_sum_single]]
      exact continuous_const.add (continuous_id.smul continuous_const)
    have hp_toLp : (WithLp.toLp 2 ![p 0, p 1] : EuclideanSpace ℝ (Fin 2)) = p := by
      ext idx; fin_cases idx <;> rfl
    have hmem : {t : ℝ | (WithLp.toLp 2 ![p 0, t] : EuclideanSpace ℝ (Fin 2)) ∈ W} ∈ 𝓝 (p 1) :=
      (hW.preimage hcont_snd).mem_nhds (by simpa [hp_toLp] using hp)
    let Gq := TauCeti.coordinateDeriv (List.replicate q 1)
      (fun z : EuclideanSpace ℝ (Fin 2) ↦ F (z 0) (z 1))
    have hev : iteratedDeriv q (fun t ↦ F (p 0) t) =ᶠ[𝓝 (p 1)]
        fun t ↦ Gq (WithLp.toLp 2 ![p 0, t]) :=
      Filter.Eventually.mono hmem fun t ht ↦ ih (WithLp.toLp 2 ![p 0, t]) ht
    have hGq_smooth : ContDiffOn ℝ (1 : ℕ∞) Gq W := by
      rw [show Gq = TauCeti.iteratedFDerivAlong ℝ
          ((List.replicate q (1 : Fin 2)).map fun c ↦ EuclideanSpace.single c 1)
          (fun z : EuclideanSpace ℝ (Fin 2) ↦ F (z 0) (z 1)) from
        TauCeti.coordinateDeriv_eq_iteratedFDerivAlong _ _]
      exact hF.iteratedFDerivAlong hW _ (by simp)
    have hGq_diff : DifferentiableAt ℝ Gq p :=
      (hGq_smooth.differentiableOn one_ne_zero).differentiableAt (hW.mem_nhds hp)
    have hslice : HasDerivAt (fun u ↦ Gq (WithLp.toLp 2 ![p 0, u]))
        (fderiv ℝ Gq (WithLp.toLp 2 ![p 0, p 1]) (EuclideanSpace.single 1 1)) (p 1) :=
      (hp_toLp.symm ▸ hGq_diff).hasFDerivAt.comp_hasDerivAt (p 1)
        (hasDerivAt_toLp2_snd (p 0) (p 1))
    rw [iteratedDeriv_succ, hev.deriv_eq, hslice.deriv, hp_toLp]
    simp only [Gq, List.replicate_succ, TauCeti.coordinateDeriv_cons]

private lemma differentiableAt_iteratedDeriv_param {F : ℝ → ℝ → ℝ}
    {W : Set (EuclideanSpace ℝ (Fin 2))} (hW : IsOpen W)
    (hF : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : EuclideanSpace ℝ (Fin 2) ↦ F (p 0) (p 1)) W)
    (q : ℕ) {s₀ x₀ : ℝ} (hp₀ : WithLp.toLp 2 ![s₀, x₀] ∈ W) :
    DifferentiableAt ℝ (fun s ↦ iteratedDeriv q (fun t ↦ F s t) x₀) s₀ := by
  have hcont_fst : Continuous fun s : ℝ ↦
      (WithLp.toLp 2 ![s, x₀] : EuclideanSpace ℝ (Fin 2)) := by
    rw [show (fun s : ℝ ↦ (WithLp.toLp 2 ![s, x₀] : EuclideanSpace ℝ (Fin 2))) =
      fun s ↦ s • EuclideanSpace.single 0 1 + x₀ • EuclideanSpace.single 1 1 by
      ext s idx; rw [toLp2_eq_sum_single]]
    exact (continuous_id.smul continuous_const).add continuous_const
  let Gq := TauCeti.coordinateDeriv (List.replicate q 1)
    (fun z : EuclideanSpace ℝ (Fin 2) ↦ F (z 0) (z 1))
  have hev : (fun s ↦ iteratedDeriv q (fun t ↦ F s t) x₀) =ᶠ[𝓝 s₀]
      fun s ↦ Gq (WithLp.toLp 2 ![s, x₀]) :=
    Filter.Eventually.mono ((hW.preimage hcont_fst).mem_nhds hp₀) fun s hs ↦
      iteratedDeriv_snd_eq_coordinateDeriv hW hF q (WithLp.toLp 2 ![s, x₀]) hs
  have hGq_smooth : ContDiffOn ℝ (1 : ℕ∞) Gq W := by
    rw [show Gq = TauCeti.iteratedFDerivAlong ℝ
        ((List.replicate q (1 : Fin 2)).map fun c ↦ EuclideanSpace.single c 1)
        (fun z : EuclideanSpace ℝ (Fin 2) ↦ F (z 0) (z 1)) from
      TauCeti.coordinateDeriv_eq_iteratedFDerivAlong _ _]
    exact hF.iteratedFDerivAlong hW _ (by simp)
  have hGq_diff : DifferentiableAt ℝ Gq (WithLp.toLp 2 ![s₀, x₀]) :=
    (hGq_smooth.differentiableOn one_ne_zero).differentiableAt (hW.mem_nhds hp₀)
  exact (hGq_diff.hasFDerivAt.comp_hasDerivAt s₀
    (hasDerivAt_toLp2_fst s₀ x₀)).differentiableAt.congr_of_eventuallyEq hev

private lemma hasDerivAt_gnbar_r1 (m : ℤ) (i k : ℕ)
    {r r₁ x : ℝ} (hr : 0 < r) (hr₁ : 0 < r₁) (hsep : 0 < rhoMinusSq r r₁ x) :
    HasDerivAt (fun s ↦ gnbar m i 0 k r s x) (gnbar m i 1 k r r₁ x) r₁ := by
  have hd := (hasDerivAt_gijk_r1 m i 0 k hr hr₁ hsep).const_mul
    (((i.factorial * k.factorial : ℕ) : ℝ)⁻¹)
  convert hd using 1
  · ext s; simp [gnbar_def]
  · simp [gnbar_def]

/-- Mixed radial-source-axial derivative recursion `(1, 1, k)` away from collision, obtained by
differentiating `Papers.arxiv_2301_01179.gnbar_one_zero_k` with respect to `r₁`. -/
theorem gnbar_one_one_k (n : ℤ) (k : ℕ) {r r₁ x : ℝ} (hr : 0 < r) (hr₁ : 0 < r₁)
    (hsep : 0 < rhoMinusSq r r₁ x) :
    gnbar n 1 1 k r r₁ x =
      -gnbar n 0 1 k r r₁ x / (2 * r) +
        (((n : ℝ) - 1 / 2) / (2 * r)) *
          ∑ q ∈ Finset.range (k + 1),
            (1 / (q.factorial : ℝ)) *
              ((gnbar n 0 0 (k - q) r r₁ x + gnbar (n - 1) 0 0 (k - q) r r₁ x) *
                  deriv (fun s ↦
                    iteratedDeriv q (fun t ↦ (r ^ 2 - s ^ 2 - t ^ 2) / rhoPlusSq r s t) x) r₁ +
                (gnbar n 0 1 (k - q) r r₁ x + gnbar (n - 1) 0 1 (k - q) r r₁ x) *
                  iteratedDeriv q (fun t ↦ (r ^ 2 - r₁ ^ 2 - t ^ 2) / rhoPlusSq r r₁ t) x +
                (gnbar n 0 0 (k - q) r r₁ x - gnbar (n - 1) 0 0 (k - q) r r₁ x) *
                  deriv (fun s ↦
                    iteratedDeriv q (fun t ↦ (r ^ 2 - s ^ 2 - t ^ 2) / rhoMinusSq r s t) x) r₁ +
                (gnbar n 0 1 (k - q) r r₁ x - gnbar (n - 1) 0 1 (k - q) r r₁ x) *
                  iteratedDeriv q (fun t ↦ (r ^ 2 - r₁ ^ 2 - t ^ 2) / rhoMinusSq r r₁ t) x) := by
  have hopenS : IsOpen {s : ℝ | 0 < s ∧ 0 < rhoMinusSq r s x} :=
    (isOpen_lt continuous_const continuous_id).inter
      (isOpen_lt continuous_const (((continuous_const.sub continuous_id).pow 2).add
        continuous_const))
  have hev : (fun s ↦ gnbar n 1 0 k r s x) =ᶠ[𝓝 r₁]
      fun s ↦ -gnbar n 0 0 k r s x / (2 * r) +
        (((n : ℝ) - 1 / 2) / (2 * r)) *
          ∑ q ∈ Finset.range (k + 1),
            (1 / (q.factorial : ℝ)) *
              ((gnbar n 0 0 (k - q) r s x + gnbar (n - 1) 0 0 (k - q) r s x) *
                  iteratedDeriv q (fun t ↦ (r ^ 2 - s ^ 2 - t ^ 2) / rhoPlusSq r s t) x +
                (gnbar n 0 0 (k - q) r s x - gnbar (n - 1) 0 0 (k - q) r s x) *
                  iteratedDeriv q (fun t ↦ (r ^ 2 - s ^ 2 - t ^ 2) / rhoMinusSq r s t) x) :=
    Filter.Eventually.mono (hopenS.mem_nhds ⟨hr₁, hsep⟩) fun _ hs ↦
      gnbar_one_zero_k n k hr hs.1 hs.2
  have hp0_smooth : ∀ {W : Set (EuclideanSpace ℝ (Fin 2))},
      ContDiffOn ℝ (⊤ : ℕ∞) (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) W :=
    fun {_} ↦ (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.contDiffOn
  have hp1_smooth : ∀ {W : Set (EuclideanSpace ℝ (Fin 2))},
      ContDiffOn ℝ (⊤ : ℕ∞) (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 1) W :=
    fun {_} ↦ (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.contDiffOn
  let Wplus : Set (EuclideanSpace ℝ (Fin 2)) := {p | 0 < p 0}
  have hWplus : IsOpen Wplus :=
    isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous
  have hFplus : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : EuclideanSpace ℝ (Fin 2) ↦ (r ^ 2 - p 0 ^ 2 - p 1 ^ 2) / rhoPlusSq r (p 0) (p 1))
      Wplus :=
    ((contDiffOn_const.sub (hp0_smooth.pow 2)).sub (hp1_smooth.pow 2)).div
      (((contDiffOn_const.add hp0_smooth).pow 2).add (hp1_smooth.pow 2))
      fun p hp ↦ (rhoPlusSq_pos hr hp (p 1)).ne'
  let Wminus : Set (EuclideanSpace ℝ (Fin 2)) := {p | 0 < rhoMinusSq r (p 0) (p 1)}
  have hWminus : IsOpen Wminus :=
    isOpen_lt continuous_const
      (((continuous_const.sub (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous).pow 2).add
        ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.pow 2))
  have hFminus : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : EuclideanSpace ℝ (Fin 2) ↦ (r ^ 2 - p 0 ^ 2 - p 1 ^ 2) / rhoMinusSq r (p 0) (p 1))
      Wminus :=
    ((contDiffOn_const.sub (hp0_smooth.pow 2)).sub (hp1_smooth.pow 2)).div
      (((contDiffOn_const.sub hp0_smooth).pow 2).add (hp1_smooth.pow 2))
      fun _ hp ↦ hp.ne'
  have hd_lhs := hasDerivAt_gnbar_r1 n 1 k hr hr₁ hsep
  have hd_term1 := (hasDerivAt_gnbar_r1 n 0 k hr hr₁ hsep).neg.div_const (2 * r)
  have hd_sum : HasDerivAt
      (fun s ↦ ∑ q ∈ Finset.range (k + 1),
        (1 / (q.factorial : ℝ)) *
          ((gnbar n 0 0 (k - q) r s x + gnbar (n - 1) 0 0 (k - q) r s x) *
              iteratedDeriv q (fun t ↦ (r ^ 2 - s ^ 2 - t ^ 2) / rhoPlusSq r s t) x +
            (gnbar n 0 0 (k - q) r s x - gnbar (n - 1) 0 0 (k - q) r s x) *
              iteratedDeriv q (fun t ↦ (r ^ 2 - s ^ 2 - t ^ 2) / rhoMinusSq r s t) x))
      (∑ q ∈ Finset.range (k + 1),
        (1 / (q.factorial : ℝ)) *
          ((gnbar n 0 0 (k - q) r r₁ x + gnbar (n - 1) 0 0 (k - q) r r₁ x) *
              deriv (fun s ↦
                iteratedDeriv q (fun t ↦ (r ^ 2 - s ^ 2 - t ^ 2) / rhoPlusSq r s t) x) r₁ +
            (gnbar n 0 1 (k - q) r r₁ x + gnbar (n - 1) 0 1 (k - q) r r₁ x) *
              iteratedDeriv q (fun t ↦ (r ^ 2 - r₁ ^ 2 - t ^ 2) / rhoPlusSq r r₁ t) x +
            (gnbar n 0 0 (k - q) r r₁ x - gnbar (n - 1) 0 0 (k - q) r r₁ x) *
              deriv (fun s ↦
                iteratedDeriv q (fun t ↦ (r ^ 2 - s ^ 2 - t ^ 2) / rhoMinusSq r s t) x) r₁ +
            (gnbar n 0 1 (k - q) r r₁ x - gnbar (n - 1) 0 1 (k - q) r r₁ x) *
              iteratedDeriv q (fun t ↦ (r ^ 2 - r₁ ^ 2 - t ^ 2) / rhoMinusSq r r₁ t) x)) r₁ := by
    refine HasDerivAt.fun_sum fun q _ ↦ ?_
    have hd_gn := hasDerivAt_gnbar_r1 n 0 (k - q) hr hr₁ hsep
    have hd_gm := hasDerivAt_gnbar_r1 (n - 1) 0 (k - q) hr hr₁ hsep
    have hd_Hp := (differentiableAt_iteratedDeriv_param
      (F := fun s t ↦ (r ^ 2 - s ^ 2 - t ^ 2) / rhoPlusSq r s t) (x₀ := x)
      hWplus hFplus q hr₁).hasDerivAt
    have hd_Hm := (differentiableAt_iteratedDeriv_param
      (F := fun s t ↦ (r ^ 2 - s ^ 2 - t ^ 2) / rhoMinusSq r s t)
      hWminus hFminus q hsep).hasDerivAt
    exact (((hd_gn.add hd_gm).mul hd_Hp).add ((hd_gn.sub hd_gm).mul hd_Hm)).const_mul
      (1 / (q.factorial : ℝ)) |>.congr_deriv (by simp only [Pi.add_apply, Pi.sub_apply]; ring)
  exact hd_lhs.unique ((hd_term1.add
    (hd_sum.const_mul (((n : ℝ) - 1 / 2) / (2 * r)))).congr_of_eventuallyEq hev)

/-- Unconditional non-degenerate joint-hypothesis witness for
`Papers.arxiv_2301_01179.backwardRecursion_rescale_eq_modalGreens` and
`Papers.arxiv_2301_01179.greensDomain` at `(r, r₁, x) = (2, 1, 0)` with rescaling factor
`c = 3` and starting index `M = 4`. -/
theorem concrete_backwardRecursion_rescale_witness :
    let r : ℝ := 2
    let r₁ : ℝ := 1
    let x : ℝ := 0
    let c : ℝ := 3
    let M : ℕ := 4
    let v : ℕ → ℝ := fun n ↦ c * legendreQHalf (n : ℤ) (toroidalChi r r₁ x)
    (0 < r ∧ 0 < r₁ ∧ 0 < (r - r₁) ^ 2 + x ^ 2) ∧
      WithLp.toLp 2 ![r, r₁, x] ∈ greensDomain ∧
      backwardRecursionStep (toroidalChi r r₁ x) v ∧
      v 0 ≠ 0 ∧
      v M = c * legendreQHalf (M : ℤ) (toroidalChi r r₁ x) ∧
      v (M + 1) = c * legendreQHalf ((M + 1 : ℕ) : ℤ) (toroidalChi r r₁ x) ∧
      ∀ n : ℕ, (v n / v 0) * modalGreens 0 r r₁ x = modalGreens (n : ℤ) r r₁ x := by
  intro r r₁ x c M v
  have hr : 0 < r := by norm_num [r]
  have hr₁ : 0 < r₁ := by norm_num [r₁]
  have hsep : 0 < (r - r₁) ^ 2 + x ^ 2 := by norm_num [r, r₁, x]
  have hmem : WithLp.toLp 2 ![r, r₁, x] ∈ greensDomain :=
    (toLp_mem_greensDomain_iff r r₁ x).mpr ⟨hr, hr₁, hsep⟩
  have hχ : 1 < toroidalChi r r₁ x := (one_lt_toroidalChi_iff hr hr₁ x).mpr hsep
  have hv : backwardRecursionStep (toroidalChi r r₁ x) v :=
    backwardRecursionStep_const_mul (backwardRecursionStep_legendreQHalf hχ) c
  have hv0 : v 0 ≠ 0 := by
    simp only [v, Nat.cast_zero]
    exact mul_ne_zero (by norm_num [c]) (legendreQHalf_pos 0 hχ).ne'
  refine ⟨⟨hr, hr₁, hsep⟩, hmem, hv, hv0, rfl, rfl, fun n ↦ ?_⟩
  exact backwardRecursion_rescale_eq_modalGreens hr hr₁ hsep hv hv0 (M := M) rfl rfl n

end Papers.arxiv_2301_01179

end
