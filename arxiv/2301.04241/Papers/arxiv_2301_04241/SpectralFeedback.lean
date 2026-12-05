module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohan Zhao, Kirill Serkh, "A Continuation
   Method for Fitting a Bandlimited Curve to Points in the Plane", arXiv:2301.04241v1,
   https://arxiv.org/abs/2301.04241v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_04241.ContinuationLoop

import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# Spectral Derivative Feedback, Curve-Derived Winding, and Termination (§3.2, §3.7, §3.8)

Formalization of the curve-to-spectral derivative feedback loop (§3.2.1, §3.2.2), discrete `2π`
angle unwrapping, curve-derived winding jump `c`, curve- and quadrature-wired §3.7 termination
thresholds, truncated `(x, y)` output return (Step 4), and callback-free bounded open/closed
continuation runners (`§3.8`) for *A Continuation Method for Fitting a Bandlimited Curve to Points
in the Plane* (`arXiv:2301.04241v1`) in Lean with standard Lean axioms:

1. **Discrete `2π`-Angle Unwrapping (`§3.2.1`)**: `unwrapAngles`, proving congruence modulo
   `2πℤ` (`exists_int_unwrapAngles_eq`), `unitVec` invariance, consecutive step bound `≤ π`
   (`abs_unwrapAngles_succ_sub_le_pi`), and exact recovery on small-step lifts
   (`unwrapAngles_eq_of_small_steps`).
2. **Open-Curve Spectral Differentiation & Feedback (`§3.2.1`, `§3.8`)**: `openSpectralXCoeffs`,
   `openSpectralYCoeffs`, `openSpectralDerivSamples`, `openSpectralSpeedSamples`,
   `openSpectralAngleSamples`, `openSpectralTangent`, exact polynomial derivative reproduction
   (`openSpectralDerivSamples_eq_of_polynomial`), curve-to-curve step
   `openSpectralContinuationStep`, and invariants (`openSpectralContinuationStep_spec`,
   `openSpectralContinuationIterate_spec`).
3. **Closed-Curve Spectral Differentiation & Curve-Derived Winding (`§3.2.2`, `§3.8`)**:
   `closedSpectralXCoeffs`, `closedSpectralYCoeffs`, `closedSpectralDerivSamples`, `(N + 1)`-node
   angle unwrapping `closedSpectralUnwrappedAngles`, automatic winding jump `closedSpectralJump`
   (unconditionally an integer multiple of `2π`, zero free `w : ℤ`), exact trigonometric
   reproduction (`closedSpectralDerivSamples_eq_of_trigInterp`), benchmark verification on
   `unitCircle` and `ellipseCurve` (`closedSpectralJump = 2π`), and callback-free
   `closedSpectralContinuationStep`.
4. **Curve-Wired §3.7 Termination & Truncated `(x, y)` Return (`§3.7`, `§3.8`)**: curve-wired
   thresholds (`curveOpenAngleThresh`, `curveOpenSpeedThresh`, `curveClosedAngleThresh`,
   `curveClosedSpeedThresh`) with geometric scale invariance, discrete quadrature thresholds
   (`discOpenAngleThresh`, `discClosedAngleThresh`), concrete termination predicates
   (`openCurveSatisfiesTermination`, `closedCurveSatisfiesTermination`), `nCoefs`-truncated
   `(x, y)` coefficient outputs (`truncateOpenCurveCoeffs`, `truncateClosedCurveCoeffs`) with
   uniform `(N - nCoefs) * ε` approximation bounds, and callback-free bounded runners
   `runOpenAlgorithmBounded`, `runClosedAlgorithmBounded`, `runOpenContinuationBounded`, and
   `runClosedContinuationBounded`.

## Main declarations

* `unwrapAngles`, `exists_int_unwrapAngles_eq`, `abs_unwrapAngles_succ_sub_le_pi`,
  `unwrapAngles_eq_of_small_steps`.
* `openSpectralTangent`, `openSpectralDerivSamples_eq_of_polynomial`,
  `openSpectralContinuationStep`, `openSpectralContinuationStep_spec`.
* `closedSpectralJump`, `exists_int_closedSpectralJump_eq_two_pi_mul`,
  `closedSpectralTangent`, `closedSpectralDerivSamples_eq_of_trigInterp`,
  `closedSpectral_unitCircle_witness`, `closedSpectral_ellipseCurve_witness`,
  `closedSpectralContinuationStep`, `closedSpectralContinuationStep_spec`.
* `curveOpenAngleThresh`, `curveOpenAngleThresh_scale_invariant`, `discOpenAngleThresh`,
  `discClosedAngleThresh`, `openCurveSatisfiesTermination`, `closedCurveSatisfiesTermination`,
  `truncateOpenCurveCoeffs`, `truncateOpenCurveCoeffs_uniform_bound`,
  `truncateClosedCurveCoeffs`, `truncateClosedCurveCoeffs_uniform_bound`,
  `runOpenAlgorithmBounded`, `runOpenAlgorithmBounded_spec`, `runClosedAlgorithmBounded`,
  `runClosedAlgorithmBounded_spec`, `runOpenContinuationBounded`, `runClosedContinuationBounded`.

## Source correspondence

* `test131.tex` (`arXiv:2301.04241v1`), §3.2.1 (lines 1086–1106):
  `unwrapAngles`, `openSpectralTangent`, `openSpectralDerivSamples_eq_of_polynomial`.
* `test131.tex` (`arXiv:2301.04241v1`), §3.2.2 (lines 1111–1150):
  `closedSpectralJump`, `closedSpectralTangent`, `closedSpectralDerivSamples_eq_of_trigInterp`.
* `test131.tex` (`arXiv:2301.04241v1`), §3.7
  (`eq:delta0`–`eq:delta2`, lines 1407–1522): `curveOpenAngleThresh`, `discOpenAngleThresh`,
  `discClosedAngleThresh`, `openCurveSatisfiesTermination`, `closedCurveSatisfiesTermination`.
* `test131.tex` (`arXiv:2301.04241v1`), §3.8 (Steps 3–9,
  lines 1523–1582): `openSpectralContinuationStep`, `closedSpectralContinuationStep`,
  `truncateOpenCurveCoeffs`, `truncateClosedCurveCoeffs`, `runOpenAlgorithmBounded`,
  `runClosedAlgorithmBounded`.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory Filter Function Set
open scoped ContDiff Real Topology Matrix Polynomial

namespace Papers.arxiv_2301_04241

/-! ### Section 1: Discrete 2π-Angle Unwrapping (§3.2.1) -/

section AngleUnwrapping

/-- Recursive auxiliary sequence unwrapping consecutive `2π` branch jumps along `θ : Fin N → ℝ`.
-/
def unwrapAnglesAux {N : ℕ} (θ : Fin N → ℝ) : ℕ → ℝ
  | 0 => if h : 0 < N then θ ⟨0, h⟩ else 0
  | k + 1 =>
      if h : k + 1 < N then
        let prev := unwrapAnglesAux θ k
        let cur := θ ⟨k + 1, h⟩
        cur + 2 * Real.pi * (⌊(prev - cur) / (2 * Real.pi) + 1 / 2⌋ : ℝ)
      else 0

/-- Discrete `2π` angle unwrapping along `j : Fin N` (`§3.2.1`, lines 1101–1105), shifting each
successive angle by `2π * ⌊(prev - cur) / (2π) + 1/2⌋` so consecutive jumps lie in `(-π, π]`. -/
def unwrapAngles {N : ℕ} (θ : Fin N → ℝ) (j : Fin N) : ℝ :=
  unwrapAnglesAux θ j.val

@[simp]
theorem unwrapAngles_zero {N : ℕ} (hN : 0 < N) (θ : Fin N → ℝ) :
    unwrapAngles θ ⟨0, hN⟩ = θ ⟨0, hN⟩ := by
  simp [unwrapAngles, unwrapAnglesAux, hN]

theorem unwrapAngles_succ {N : ℕ} (θ : Fin N → ℝ) {k : ℕ} (hk : k + 1 < N) :
    unwrapAngles θ ⟨k + 1, hk⟩ =
      θ ⟨k + 1, hk⟩ +
        2 * Real.pi *
          (⌊(unwrapAngles θ ⟨k, by omega⟩ - θ ⟨k + 1, hk⟩) / (2 * Real.pi) + 1 / 2⌋ : ℝ) := by
  simp [unwrapAngles, unwrapAnglesAux, hk]

theorem exists_int_unwrapAngles_eq {N : ℕ} (θ : Fin N → ℝ) (j : Fin N) :
    ∃ m : ℤ, unwrapAngles θ j = θ j + 2 * Real.pi * (m : ℝ) := by
  rcases j with ⟨val, hlt⟩
  cases val with
  | zero => exact ⟨0, by simp [unwrapAngles_zero hlt]⟩
  | succ k =>
    refine ⟨⌊(unwrapAngles θ ⟨k, by omega⟩ - θ ⟨k + 1, hlt⟩) / (2 * Real.pi) + 1 / 2⌋, ?_⟩
    exact unwrapAngles_succ θ hlt

theorem unitVec_unwrapAngles {N : ℕ} (θ : Fin N → ℝ) (j : Fin N) :
    unitVec (unwrapAngles θ j) = unitVec (θ j) := by
  obtain ⟨m, hm⟩ := exists_int_unwrapAngles_eq θ j
  rw [hm, unitVec_add_int_mul_two_pi]

theorem abs_unwrapAngles_succ_sub_le_pi {N : ℕ} (θ : Fin N → ℝ) {k : ℕ} (hk : k + 1 < N) :
    |unwrapAngles θ ⟨k + 1, hk⟩ - unwrapAngles θ ⟨k, by omega⟩| ≤ Real.pi := by
  rw [unwrapAngles_succ θ hk]
  set prev := unwrapAngles θ ⟨k, by omega⟩
  set cur := θ ⟨k + 1, hk⟩
  set x := (prev - cur) / (2 * Real.pi) + 1 / 2
  set q : ℤ := ⌊x⌋
  have h1 : (q : ℝ) ≤ x := Int.floor_le x
  have h2 : x < (q : ℝ) + 1 := Int.lt_floor_add_one x
  have h2pi : 0 < 2 * Real.pi := Real.two_pi_pos
  have hm1 : 2 * Real.pi * (q : ℝ) ≤ (prev - cur) + Real.pi := by
    have := mul_le_mul_of_nonneg_left h1 h2pi.le
    dsimp [x] at this
    nlinarith [mul_div_cancel₀ (prev - cur) h2pi.ne']
  have hm2 : (prev - cur) + Real.pi < 2 * Real.pi * (q : ℝ) + 2 * Real.pi := by
    have := mul_lt_mul_of_pos_left h2 h2pi
    dsimp [x] at this
    nlinarith [mul_div_cancel₀ (prev - cur) h2pi.ne']
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem unwrapAngles_eq_of_small_steps {N : ℕ} (hN : 0 < N) {θ θLift : Fin N → ℝ}
    (h0 : θLift ⟨0, hN⟩ = θ ⟨0, hN⟩)
    (hmod : ∀ j : Fin N, ∃ k : ℤ, θLift j = θ j + 2 * Real.pi * (k : ℝ))
    (hstep : ∀ (m : ℕ) (hm : m + 1 < N),
      |θLift ⟨m + 1, hm⟩ - θLift ⟨m, by omega⟩| < Real.pi) :
    unwrapAngles θ = θLift := by
  have hnat : ∀ m (hm : m < N), unwrapAngles θ ⟨m, hm⟩ = θLift ⟨m, hm⟩ := by
    intro m
    induction m with
    | zero => intro hm; rw [unwrapAngles_zero hm]; exact h0.symm
    | succ k ih =>
      intro hk
      rw [unwrapAngles_succ θ hk, ih (by omega)]
      obtain ⟨m, hm⟩ := hmod ⟨k + 1, hk⟩
      have hdiff : (θLift ⟨k, by omega⟩ - θ ⟨k + 1, hk⟩) / (2 * Real.pi) + 1 / 2 =
          (θLift ⟨k, by omega⟩ - θLift ⟨k + 1, hk⟩) / (2 * Real.pi) + (m : ℝ) + 1 / 2 := by
        rw [hm]; field_simp [Real.two_pi_pos.ne']; ring
      have habs : |θLift ⟨k, by omega⟩ - θLift ⟨k + 1, hk⟩| < Real.pi := by
        simpa [abs_sub_comm] using hstep k hk
      have hq1 : (m : ℝ) < (θLift ⟨k, by omega⟩ - θ ⟨k + 1, hk⟩) / (2 * Real.pi) + 1 / 2 := by
        rw [hdiff]
        have hlt : -(1 / 2 : ℝ) < (θLift ⟨k, by omega⟩ - θLift ⟨k + 1, hk⟩) / (2 * Real.pi) := by
          rw [lt_div_iff₀ Real.two_pi_pos]
          linarith [(abs_lt.mp habs).1]
        linarith
      have hq2 : (θLift ⟨k, by omega⟩ - θ ⟨k + 1, hk⟩) / (2 * Real.pi) + 1 / 2 < (m : ℝ) + 1 := by
        rw [hdiff]
        have hlt : (θLift ⟨k, by omega⟩ - θLift ⟨k + 1, hk⟩) / (2 * Real.pi) < 1 / 2 := by
          rw [div_lt_iff₀ Real.two_pi_pos]
          linarith [(abs_lt.mp habs).2]
        linarith
      rw [Int.floor_eq_iff.mpr ⟨hq1.le, hq2⟩, ← hm]
  ext j
  exact hnat j.val j.isLt

end AngleUnwrapping

/-! ### Section 2: Open-Curve Spectral Differentiation & Feedback (§3.2.1, §3.8) -/

section OpenSpectralFeedback

/-- Discrete Chebyshev coefficients of the `x`-coordinate sampled at CGL nodes on `[0, L]`. -/
def openSpectralXCoeffs (L : ℝ) {N : ℕ} (hN : 2 ≤ N)
    (γ : ℝ → EuclideanSpace ℝ (Fin 2)) : Fin N → ℝ :=
  discreteChebyshevCoeff hN (fun j : Fin N ↦ coordX (γ (cglNodeInterval L N j)))

theorem openSpectralXCoeffs_def (L : ℝ) {N : ℕ} (hN : 2 ≤ N)
    (γ : ℝ → EuclideanSpace ℝ (Fin 2)) :
    openSpectralXCoeffs L hN γ =
      discreteChebyshevCoeff hN (fun j : Fin N ↦ coordX (γ (cglNodeInterval L N j))) := by rfl

/-- Discrete Chebyshev coefficients of the `y`-coordinate sampled at CGL nodes on `[0, L]`. -/
def openSpectralYCoeffs (L : ℝ) {N : ℕ} (hN : 2 ≤ N)
    (γ : ℝ → EuclideanSpace ℝ (Fin 2)) : Fin N → ℝ :=
  discreteChebyshevCoeff hN (fun j : Fin N ↦ coordY (γ (cglNodeInterval L N j)))

theorem openSpectralYCoeffs_def (L : ℝ) {N : ℕ} (hN : 2 ≤ N)
    (γ : ℝ → EuclideanSpace ℝ (Fin 2)) :
    openSpectralYCoeffs L hN γ =
      discreteChebyshevCoeff hN (fun j : Fin N ↦ coordY (γ (cglNodeInterval L N j))) := by rfl

/-- Spectrally differentiated `(x'(t_j), y'(t_j))` samples at CGL nodes on `[0, L]` (`§3.2.1`). -/
def openSpectralDerivSamples (L : ℝ) {N : ℕ} (hN : 2 ≤ N)
    (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (j : Fin N) : ℝ × ℝ :=
  let dxHat := (2 / L) • chebyshevDiffCoeffs (openSpectralXCoeffs L hN γ)
  let dyHat := (2 / L) • chebyshevDiffCoeffs (openSpectralYCoeffs L hN γ)
  (chebyshevExpansion dxHat (Polynomial.Chebyshev.cglNode N j),
   chebyshevExpansion dyHat (Polynomial.Chebyshev.cglNode N j))

theorem openSpectralDerivSamples_def (L : ℝ) {N : ℕ} (hN : 2 ≤ N)
    (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (j : Fin N) :
    openSpectralDerivSamples L hN γ j =
      (chebyshevExpansion ((2 / L) • chebyshevDiffCoeffs (openSpectralXCoeffs L hN γ))
          (Polynomial.Chebyshev.cglNode N j),
       chebyshevExpansion ((2 / L) • chebyshevDiffCoeffs (openSpectralYCoeffs L hN γ))
          (Polynomial.Chebyshev.cglNode N j)) := by rfl

/-- Spectrally computed arc-length speed samples `s'_j = √(x'_j^2 + y'_j^2)` (`§3.2.1`). -/
def openSpectralSpeedSamples (L : ℝ) {N : ℕ} (hN : 2 ≤ N)
    (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (j : Fin N) : ℝ :=
  let d := openSpectralDerivSamples L hN γ j
  √(d.1 ^ 2 + d.2 ^ 2)

theorem openSpectralSpeedSamples_def (L : ℝ) {N : ℕ} (hN : 2 ≤ N)
    (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (j : Fin N) :
    openSpectralSpeedSamples L hN γ j =
      √((openSpectralDerivSamples L hN γ j).1 ^ 2 +
        (openSpectralDerivSamples L hN γ j).2 ^ 2) := by rfl

/-- Spectrally computed unwrapped tangential angle samples `θ_j` (`§3.2.1`). -/
def openSpectralAngleSamples (L : ℝ) {N : ℕ} (hN : 2 ≤ N)
    (γ : ℝ → EuclideanSpace ℝ (Fin 2)) : Fin N → ℝ :=
  unwrapAngles (fun j : Fin N ↦
    let d := openSpectralDerivSamples L hN γ j
    atan2Real d.2 d.1)

theorem openSpectralAngleSamples_def (L : ℝ) {N : ℕ} (hN : 2 ≤ N)
    (γ : ℝ → EuclideanSpace ℝ (Fin 2)) :
    openSpectralAngleSamples L hN γ =
      unwrapAngles (fun j : Fin N ↦
        atan2Real (openSpectralDerivSamples L hN γ j).2
          (openSpectralDerivSamples L hN γ j).1) := by rfl

/-- Chebyshev coefficients `(θHat, sHat)` extracted from a planar curve `γ` on `[0, L]` via
spectral differentiation of its coordinate expansions (`§3.2.1`). -/
def openSpectralTangent (L : ℝ) {N : ℕ} (hN : 2 ≤ N)
    (γ : ℝ → EuclideanSpace ℝ (Fin 2)) : (Fin N → ℝ) × (Fin N → ℝ) :=
  (discreteChebyshevCoeff hN (openSpectralAngleSamples L hN γ),
   discreteChebyshevCoeff hN (openSpectralSpeedSamples L hN γ))

theorem openSpectralTangent_def (L : ℝ) {N : ℕ} (hN : 2 ≤ N)
    (γ : ℝ → EuclideanSpace ℝ (Fin 2)) :
    openSpectralTangent L hN γ =
      (discreteChebyshevCoeff hN (openSpectralAngleSamples L hN γ),
       discreteChebyshevCoeff hN (openSpectralSpeedSamples L hN γ)) := by rfl

theorem exists_chebyshevCoeffs_eq_eval_polynomial {L : ℝ} (hL : L ≠ 0) {N : ℕ} (hN : 2 ≤ N)
    (P : ℝ[X]) (hdeg : P.natDegree < N) :
    ∃ c : Fin N → ℝ, ∀ t : ℝ, P.eval t = chebyshevExpansionInterval L c t := by
  let q : ℝ[X] := Polynomial.C (L / 2) * (Polynomial.X + 1)
  let Q : ℝ[X] := P.comp q
  have hq_deg : q.natDegree ≤ 1 := by
    refine (Polynomial.natDegree_C_mul_le (L / 2) (Polynomial.X + 1)).trans ?_
    exact (Polynomial.natDegree_add_le _ _).trans (by simp)
  have hQ_nat : Q.natDegree ≤ N - 1 := by
    have hmul : Q.natDegree ≤ P.natDegree * q.natDegree := Polynomial.natDegree_comp_le
    nlinarith [Nat.sub_add_cancel (by omega : 1 ≤ N)]
  have hQ_mem : Q ∈ Polynomial.degreeLE ℝ ((N - 1 : ℕ) : WithBot ℕ) :=
    Polynomial.mem_degreeLE.mpr (Polynomial.degree_le_of_natDegree_le hQ_nat)
  let c : Fin N → ℝ := fun i ↦
    Polynomial.Chebyshev.chebyshevReprCoeff (N - 1) Q hQ_mem ⟨i.val, by omega⟩
  refine ⟨c, fun t ↦ ?_⟩
  have hev : Q.eval (toUnitInterval L t) = chebyshevExpansion c (toUnitInterval L t) := by
    rw [Polynomial.Chebyshev.eval_eq_sum_chebyshevReprCoeff_mul_eval_T hQ_mem,
      chebyshevExpansion_eq_sum]
    exact Finset.sum_bij (fun (i : Fin ((N - 1) + 1)) _ ↦ (⟨i.val, by omega⟩ : Fin N))
      (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
      (fun j _ ↦ ⟨⟨j.val, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      (fun i _ ↦ rfl)
  rw [chebyshevExpansionInterval_def, ← hev]
  simp only [Q, q, Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
  congr 1
  rw [← fromUnitInterval_def]
  exact (fromUnitInterval_toUnitInterval hL t).symm

theorem openSpectralDerivSamples_eq_of_chebyshev {L : ℝ} (hL : L ≠ 0) {N : ℕ} (hN : 2 ≤ N)
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {cx cy : Fin N → ℝ}
    (hx : ∀ t : ℝ, coordX (γ t) = chebyshevExpansionInterval L cx t)
    (hy : ∀ t : ℝ, coordY (γ t) = chebyshevExpansionInterval L cy t) (j : Fin N) :
    openSpectralXCoeffs L hN γ = cx ∧
      openSpectralYCoeffs L hN γ = cy ∧
      openSpectralDerivSamples L hN γ j =
        (coordX (tangentVec γ (cglNodeInterval L N j)),
         coordY (tangentVec γ (cglNodeInterval L N j))) ∧
      openSpectralSpeedSamples L hN γ j = ‖tangentVec γ (cglNodeInterval L N j)‖ := by
  have hx_eq : openSpectralXCoeffs L hN γ = cx := by
    symm; apply discreteChebyshevCoeff_eq_of_collocation hN
    intro i; rw [← chebyshevExpansionInterval_cglNodeInterval hL, hx]
  have hy_eq : openSpectralYCoeffs L hN γ = cy := by
    symm; apply discreteChebyshevCoeff_eq_of_collocation hN
    intro i; rw [← chebyshevExpansionInterval_cglNodeInterval hL, hy]
  have hγ_eq : γ = fun t ↦ planarPoint (chebyshevExpansionInterval L cx t)
      (chebyshevExpansionInterval L cy t) :=
    funext fun t ↦ planarPoint_ext_iff.mpr ⟨by simp [hx t], by simp [hy t]⟩
  have htan : tangentVec γ (cglNodeInterval L N j) =
      planarPoint
        (chebyshevExpansionInterval L ((2 / L) • chebyshevDiffCoeffs cx) (cglNodeInterval L N j))
        (chebyshevExpansionInterval L ((2 / L) • chebyshevDiffCoeffs cy)
          (cglNodeInterval L N j)) := by
    rw [hγ_eq, tangentVec_def]
    have hdx := hasDerivAt_chebyshevExpansionInterval L cx (cglNodeInterval L N j)
    have hdy := hasDerivAt_chebyshevExpansionInterval L cy (cglNodeInterval L N j)
    exact (hasDerivAt_planarPoint hdx hdy).deriv
  have hder : openSpectralDerivSamples L hN γ j =
      (coordX (tangentVec γ (cglNodeInterval L N j)),
       coordY (tangentVec γ (cglNodeInterval L N j))) := by
    rw [openSpectralDerivSamples, hx_eq, hy_eq, htan, coordX_planarPoint, coordY_planarPoint,
      chebyshevExpansionInterval_cglNodeInterval hL,
      chebyshevExpansionInterval_cglNodeInterval hL]
  refine ⟨hx_eq, hy_eq, hder, ?_⟩
  rw [openSpectralSpeedSamples, hder, norm_eq_coord]

/-- Exact spectral derivative and speed reproduction for any polynomial planar curve of coordinate
degree `< N` on `[0, L]`. -/
theorem openSpectralDerivSamples_eq_of_polynomial {L : ℝ} (hL : L ≠ 0) {N : ℕ} (hN : 2 ≤ N)
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)} (Px Py : ℝ[X])
    (hPx : Px.natDegree < N) (hPy : Py.natDegree < N)
    (hx : ∀ t : ℝ, coordX (γ t) = Px.eval t)
    (hy : ∀ t : ℝ, coordY (γ t) = Py.eval t) (j : Fin N) :
    openSpectralDerivSamples L hN γ j =
      (coordX (tangentVec γ (cglNodeInterval L N j)),
       coordY (tangentVec γ (cglNodeInterval L N j))) ∧
      openSpectralSpeedSamples L hN γ j = ‖tangentVec γ (cglNodeInterval L N j)‖ := by
  obtain ⟨cx, hcx⟩ := exists_chebyshevCoeffs_eq_eval_polynomial hL hN Px hPx
  obtain ⟨cy, hcy⟩ := exists_chebyshevCoeffs_eq_eval_polynomial hL hN Py hPy
  have h := openSpectralDerivSamples_eq_of_chebyshev hL hN
    (fun t ↦ (hx t).trans (hcx t)) (fun t ↦ (hy t).trans (hcy t)) j
  exact ⟨h.2.2.1, h.2.2.2⟩

/-- One open-curve spectral-differentiation continuation step (`§3.2.1`, `§3.3.1`, `§3.5`–`§3.6`,
`§3.8`): maps a planar curve `γ` through `openSpectralTangent` (via `chebyshevDiffCoeffs` on
`(x, y)`), `filteredOpenCurve` (Chebyshev Gaussian filtering and `reconstructCurve`), rigid
repositioning, and open Gaussian collocation perturbation to `γ_next`. -/
def openSpectralContinuationStep {n : ℕ} (L σ a : ℝ) (N : ℕ) (hN : 2 ≤ N)
    (t0 : Fin (n + 1) → ℝ) (C : Fin (n + 1) → EuclideanSpace ℝ (Fin 2))
    (γ : ℝ → EuclideanSpace ℝ (Fin 2)) : ℝ → EuclideanSpace ℝ (Fin 2) :=
  let rep := openSpectralTangent L hN γ
  let γRaw := filteredOpenCurve (C 0) L a rep.2 rep.1
  gaussianRepositionStep (fun j ↦ openGaussianBasis L σ (t0 j)) t0 C γRaw

theorem openSpectralContinuationStep_def {n : ℕ} (L σ a : ℝ) (N : ℕ) (hN : 2 ≤ N)
    (t0 : Fin (n + 1) → ℝ) (C : Fin (n + 1) → EuclideanSpace ℝ (Fin 2))
    (γ : ℝ → EuclideanSpace ℝ (Fin 2)) :
    openSpectralContinuationStep L σ a N hN t0 C γ =
      gaussianRepositionStep (fun j ↦ openGaussianBasis L σ (t0 j)) t0 C
        (filteredOpenCurve (C 0) L a (openSpectralTangent L hN γ).2
          (openSpectralTangent L hN γ).1) := by rfl

/-- `k`-fold iteration of `openSpectralContinuationStep` along bandwidth schedule `aSched`. -/
def openSpectralContinuationIterate {n : ℕ} (L σ : ℝ) (aSched : ℕ → ℝ) (N : ℕ) (hN : 2 ≤ N)
    (t0 : Fin (n + 1) → ℝ) (C : Fin (n + 1) → EuclideanSpace ℝ (Fin 2)) :
    ℕ → (ℝ → EuclideanSpace ℝ (Fin 2)) → (ℝ → EuclideanSpace ℝ (Fin 2))
  | 0, γ => γ
  | k + 1, γ =>
      openSpectralContinuationStep L σ (aSched k) N hN t0 C
        (openSpectralContinuationIterate L σ aSched N hN t0 C k γ)

@[simp] theorem openSpectralContinuationIterate_zero {n : ℕ} (L σ : ℝ) (aSched : ℕ → ℝ)
    (N : ℕ) (hN : 2 ≤ N) (t0 : Fin (n + 1) → ℝ) (C : Fin (n + 1) → EuclideanSpace ℝ (Fin 2))
    (γ : ℝ → EuclideanSpace ℝ (Fin 2)) :
    openSpectralContinuationIterate L σ aSched N hN t0 C 0 γ = γ := by rfl

theorem openSpectralContinuationIterate_succ {n : ℕ} (L σ : ℝ) (aSched : ℕ → ℝ) (N : ℕ)
    (hN : 2 ≤ N) (t0 : Fin (n + 1) → ℝ) (C : Fin (n + 1) → EuclideanSpace ℝ (Fin 2)) (k : ℕ)
    (γ : ℝ → EuclideanSpace ℝ (Fin 2)) :
    openSpectralContinuationIterate L σ aSched N hN t0 C (k + 1) γ =
      openSpectralContinuationStep L σ (aSched k) N hN t0 C
        (openSpectralContinuationIterate L σ aSched N hN t0 C k γ) := by rfl

theorem openSpectralContinuationStep_spec {n : ℕ} {L σ : ℝ} (hL : L ≠ 0) (hσ : 0 < σ) (a : ℝ)
    (N : ℕ) (hN : 2 ≤ N) {t0 : Fin (n + 1) → ℝ} (ht : Function.Injective t0)
    (C : Fin (n + 1) → EuclideanSpace ℝ (Fin 2)) (γ : ℝ → EuclideanSpace ℝ (Fin 2)) :
    let γNext := openSpectralContinuationStep L σ a N hN t0 C γ
    ContDiff ℝ ∞ γNext ∧ ∀ i : Fin (n + 1), γNext (t0 i) = C i := by
  dsimp only [openSpectralContinuationStep]
  have hu : IsUnit (gaussianCollocationMatrix (fun j ↦ openGaussianBasis L σ (t0 j)) t0) := by
    rw [← openGaussianMatrix_def]; exact isUnit_openGaussianMatrix hL hσ ht
  exact ⟨contDiff_gaussianRepositionStep (contDiff_filteredOpenCurve (C 0) L a _ _)
      fun j ↦ contDiff_openGaussianBasis L σ (t0 j),
    fun i ↦ gaussianRepositionStep_interpolates C _ hu i⟩

theorem openSpectralContinuationIterate_spec {n : ℕ} {L σ : ℝ} (hL : L ≠ 0) (hσ : 0 < σ)
    (aSched : ℕ → ℝ) (N : ℕ) (hN : 2 ≤ N) {t0 : Fin (n + 1) → ℝ} (ht : Function.Injective t0)
    (C : Fin (n + 1) → EuclideanSpace ℝ (Fin 2)) (γ₀ : ℝ → EuclideanSpace ℝ (Fin 2)) :
    ∀ {k : ℕ}, 1 ≤ k →
      let γk := openSpectralContinuationIterate L σ aSched N hN t0 C k γ₀
      ContDiff ℝ ∞ γk ∧ ∀ i : Fin (n + 1), γk (t0 i) = C i := by
  intro k hk
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0) with ⟨m, rfl⟩
  exact openSpectralContinuationStep_spec hL hσ (aSched m) N hN ht C _

end OpenSpectralFeedback

/-! ### Section 3: Closed-Curve Spectral Differentiation & Winding Jump (§3.2.2, §3.8) -/

section ClosedSpectralFeedback

/-- Centered DFT coefficients of the `x`-coordinate sampled at equispaced nodes on `[0, L]`. -/
def closedSpectralXCoeffs (L : ℝ) (N : ℕ) (γ : ℝ → EuclideanSpace ℝ (Fin 2)) : ℤ → ℂ :=
  centeredDFT (fun j : Fin N ↦ (coordX (γ (fourierNode L N j)) : ℂ))

/-- Centered DFT coefficients of the `y`-coordinate sampled at equispaced nodes on `[0, L]`. -/
def closedSpectralYCoeffs (L : ℝ) (N : ℕ) (γ : ℝ → EuclideanSpace ℝ (Fin 2)) : ℤ → ℂ :=
  centeredDFT (fun j : Fin N ↦ (coordY (γ (fourierNode L N j)) : ℂ))

/-- Spectrally differentiated `(x'(t_j), y'(t_j))` samples at equispaced nodes (`§3.2.2`). -/
def closedSpectralDerivSamples (L : ℝ) (N : ℕ) (γ : ℝ → EuclideanSpace ℝ (Fin 2))
    (j : Fin N) : ℝ × ℝ :=
  let dxHat := fourierDiffCoeffs L (closedSpectralXCoeffs L N γ)
  let dyHat := fourierDiffCoeffs L (closedSpectralYCoeffs L N γ)
  ((centeredIDFT N dxHat j).re, (centeredIDFT N dyHat j).re)

/-- Raw wrapped angles `atan2(y'_m, x'_m)` on `m : Fin (N + 1)` where node `N` (`t_N = L`) wraps
periodically back to node `0` (`§3.2.2`, lines 1130–1136). -/
def closedSpectralRawAngles (L : ℝ) (N : ℕ) (hN : 2 ≤ N)
    (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (m : Fin (N + 1)) : ℝ :=
  let d := closedSpectralDerivSamples L N γ ⟨m.val % N, Nat.mod_lt _ (by omega)⟩
  atan2Real d.2 d.1

/-- Unwrapped tangential angles across all `N + 1` nodes `0, ..., N` (`§3.2.2`). -/
def closedSpectralUnwrappedAngles (L : ℝ) (N : ℕ) (hN : 2 ≤ N)
    (γ : ℝ → EuclideanSpace ℝ (Fin 2)) : Fin (N + 1) → ℝ :=
  unwrapAngles (closedSpectralRawAngles L N hN γ)

/-- Winding angle jump `c = θ_N - θ_0` computed directly from the unwrapped `(N + 1)`-node
spectral tangent angles (`§3.2.2`, line 1143). -/
def closedSpectralJump (L : ℝ) (N : ℕ) (hN : 2 ≤ N)
    (γ : ℝ → EuclideanSpace ℝ (Fin 2)) : ℝ :=
  closedSpectralUnwrappedAngles L N hN γ ⟨N, Nat.lt_succ_self N⟩ -
    closedSpectralUnwrappedAngles L N hN γ ⟨0, Nat.zero_lt_succ N⟩

/-- Unconditionally, `closedSpectralJump L N hN γ` is an integer multiple of `2π`. -/
theorem exists_int_closedSpectralJump_eq_two_pi_mul (L : ℝ) (N : ℕ) (hN : 2 ≤ N)
    (γ : ℝ → EuclideanSpace ℝ (Fin 2)) :
    ∃ w : ℤ, closedSpectralJump L N hN γ = 2 * Real.pi * (w : ℝ) := by
  obtain ⟨mN, hmN⟩ := exists_int_unwrapAngles_eq (closedSpectralRawAngles L N hN γ)
    ⟨N, Nat.lt_succ_self N⟩
  have hm0 : closedSpectralUnwrappedAngles L N hN γ ⟨0, Nat.zero_lt_succ N⟩ =
      closedSpectralRawAngles L N hN γ ⟨0, Nat.zero_lt_succ N⟩ :=
    unwrapAngles_zero (Nat.zero_lt_succ N) _
  have hraw : closedSpectralRawAngles L N hN γ ⟨N, Nat.lt_succ_self N⟩ =
      closedSpectralRawAngles L N hN γ ⟨0, Nat.zero_lt_succ N⟩ := by
    simp [closedSpectralRawAngles, Nat.mod_self, Nat.zero_mod]
  refine ⟨mN, ?_⟩
  rw [closedSpectralJump]
  dsimp only [closedSpectralUnwrappedAngles]
  rw [hmN]
  change closedSpectralRawAngles L N hN γ ⟨N, Nat.lt_succ_self N⟩ + 2 * Real.pi * (mN : ℝ) -
      closedSpectralUnwrappedAngles L N hN γ ⟨0, Nat.zero_lt_succ N⟩ = _
  rw [hm0, hraw]
  ring

/-- Nodal unwrapped tangential angle samples `θ_j` on `Fin N`. -/
def closedSpectralAngleSamples (L : ℝ) (N : ℕ) (hN : 2 ≤ N)
    (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (j : Fin N) : ℝ :=
  closedSpectralUnwrappedAngles L N hN γ j.castSucc

/-- Detrended periodic angle samples `θ̃_j = θ_j - (c / L) * t_j` with curve-derived jump `c`. -/
def closedSpectralDetrendedAngleSamples (L : ℝ) (N : ℕ) (hN : 2 ≤ N)
    (γ : ℝ → EuclideanSpace ℝ (Fin 2)) : Fin N → ℝ :=
  detrendSamples L (closedSpectralJump L N hN γ) (closedSpectralAngleSamples L N hN γ)

/-- Spectrally computed arc-length speed samples `s'_j = √(x'_j^2 + y'_j^2)` on `Fin N`. -/
def closedSpectralSpeedSamples (L : ℝ) (N : ℕ) (γ : ℝ → EuclideanSpace ℝ (Fin 2))
    (j : Fin N) : ℝ :=
  let d := closedSpectralDerivSamples L N γ j
  √(d.1 ^ 2 + d.2 ^ 2)

/-- Centered Fourier coefficients `(θ̃Hat, sHat)` extracted from a closed curve `γ` on `[0, L]`
via spectral differentiation, `2π` unwrapping, and automatic detrending (`§3.2.2`). -/
def closedSpectralTangent (L : ℝ) (N : ℕ) (hN : 2 ≤ N)
    (γ : ℝ → EuclideanSpace ℝ (Fin 2)) : (ℤ → ℂ) × (ℤ → ℂ) :=
  (centeredDFT (fun j : Fin N ↦ (closedSpectralDetrendedAngleSamples L N hN γ j : ℂ)),
   centeredDFT (fun j : Fin N ↦ (closedSpectralSpeedSamples L N γ j : ℂ)))

private lemma fourierDiffCoeffs_hermitian {L : ℝ} {N : ℕ} {c : ℤ → ℂ}
    (hsymm : ∀ k ∈ centeredFreqs N, -k ∈ centeredFreqs N → c (-k) = starRingEnd ℂ (c k))
    (hnyq : Even N → c (-((N / 2 : ℕ) : ℤ)) = 0) :
    (∀ k ∈ centeredFreqs N, -k ∈ centeredFreqs N →
        fourierDiffCoeffs L c (-k) = starRingEnd ℂ (fourierDiffCoeffs L c k)) ∧
      (Even N → fourierDiffCoeffs L c (-((N / 2 : ℕ) : ℤ)) = 0) := by
  refine ⟨fun k hk hnk ↦ ?_, fun hev ↦ by rw [fourierDiffCoeffs_def, hnyq hev, mul_zero]⟩
  rw [fourierDiffCoeffs_def, fourierDiffCoeffs_def, map_mul, map_div₀, map_mul, map_mul,
    map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, map_intCast, Complex.conj_ofReal,
    ← hsymm k hk hnk]
  push_cast
  ring

theorem closedSpectralDerivSamples_eq_of_trigInterp {L : ℝ} (hL : L ≠ 0) {N : ℕ} (hN : 2 ≤ N)
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {cx cy : ℤ → ℂ}
    (hsymX : ∀ k ∈ centeredFreqs N, -k ∈ centeredFreqs N → cx (-k) = starRingEnd ℂ (cx k))
    (hnyqX : Even N → cx (-((N / 2 : ℕ) : ℤ)) = 0)
    (hsymY : ∀ k ∈ centeredFreqs N, -k ∈ centeredFreqs N → cy (-k) = starRingEnd ℂ (cy k))
    (hnyqY : Even N → cy (-((N / 2 : ℕ) : ℤ)) = 0)
    (hx : ∀ t : ℝ, coordX (γ t) = (trigInterp N L cx t).re)
    (hy : ∀ t : ℝ, coordY (γ t) = (trigInterp N L cy t).re) (j : Fin N) :
    (∀ k ∈ centeredFreqs N, closedSpectralXCoeffs L N γ k = cx k) ∧
      (∀ k ∈ centeredFreqs N, closedSpectralYCoeffs L N γ k = cy k) ∧
      closedSpectralDerivSamples L N γ j =
        (coordX (tangentVec γ (fourierNode L N j)),
         coordY (tangentVec γ (fourierNode L N j))) ∧
      closedSpectralSpeedSamples L N γ j = ‖tangentVec γ (fourierNode L N j)‖ := by
  have hfn_eq : ∀ m : Fin N, fourierNode L N m = equispacedNode L N m := fun m ↦ by
    rw [fourierNode_def, equispacedNode_def, div_mul_eq_mul_div]
  have hx_samp : (fun m : Fin N ↦ (coordX (γ (fourierNode L N m)) : ℂ)) = centeredIDFT N cx := by
    ext m
    have him := im_trigInterp_eq_zero_of_nyquist_zero L hsymX hnyqX (fourierNode L N m)
    rw [hfn_eq m] at him
    rw [hx, ← trigInterp_equispacedNode hL cx m, hfn_eq m]
    exact Complex.ext rfl him.symm
  have hy_samp : (fun m : Fin N ↦ (coordY (γ (fourierNode L N m)) : ℂ)) = centeredIDFT N cy := by
    ext m
    have him := im_trigInterp_eq_zero_of_nyquist_zero L hsymY hnyqY (fourierNode L N m)
    rw [hfn_eq m] at him
    rw [hy, ← trigInterp_equispacedNode hL cy m, hfn_eq m]
    exact Complex.ext rfl him.symm
  have hx_eq : ∀ k ∈ centeredFreqs N, closedSpectralXCoeffs L N γ k = cx k := fun k hk ↦ by
    rw [closedSpectralXCoeffs, hx_samp, centeredDFT_centeredIDFT (by omega) cx hk]
  have hy_eq : ∀ k ∈ centeredFreqs N, closedSpectralYCoeffs L N γ k = cy k := fun k hk ↦ by
    rw [closedSpectralYCoeffs, hy_samp, centeredDFT_centeredIDFT (by omega) cy hk]
  have hdx_idft : centeredIDFT N (fourierDiffCoeffs L (closedSpectralXCoeffs L N γ)) j =
      trigInterp N L (fourierDiffCoeffs L cx) (fourierNode L N j) := by
    rw [hfn_eq j, trigInterp_equispacedNode hL, centeredIDFT_def, centeredIDFT_def]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [fourierDiffCoeffs_def, fourierDiffCoeffs_def, hx_eq k hk]
  have hdy_idft : centeredIDFT N (fourierDiffCoeffs L (closedSpectralYCoeffs L N γ)) j =
      trigInterp N L (fourierDiffCoeffs L cy) (fourierNode L N j) := by
    rw [hfn_eq j, trigInterp_equispacedNode hL, centeredIDFT_def, centeredIDFT_def]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [fourierDiffCoeffs_def, fourierDiffCoeffs_def, hy_eq k hk]
  have hγ_eq : γ = fun t ↦ planarPoint (trigInterp N L cx t).re (trigInterp N L cy t).re :=
    funext fun t ↦ planarPoint_ext_iff.mpr ⟨by simp [hx t], by simp [hy t]⟩
  have hdx : HasDerivAt (fun t ↦ (trigInterp N L cx t).re)
      (trigInterp N L (fourierDiffCoeffs L cx) (fourierNode L N j)).re (fourierNode L N j) :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt (fourierNode L N j) (hasDerivAt_trigInterp L cx _)
  have hdy : HasDerivAt (fun t ↦ (trigInterp N L cy t).re)
      (trigInterp N L (fourierDiffCoeffs L cy) (fourierNode L N j)).re (fourierNode L N j) :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt (fourierNode L N j) (hasDerivAt_trigInterp L cy _)
  have htan : tangentVec γ (fourierNode L N j) =
      planarPoint (trigInterp N L (fourierDiffCoeffs L cx) (fourierNode L N j)).re
        (trigInterp N L (fourierDiffCoeffs L cy) (fourierNode L N j)).re := by
    rw [hγ_eq, tangentVec_def]
    exact (hasDerivAt_planarPoint hdx hdy).deriv
  have hder : closedSpectralDerivSamples L N γ j =
      (coordX (tangentVec γ (fourierNode L N j)),
       coordY (tangentVec γ (fourierNode L N j))) := by
    rw [closedSpectralDerivSamples, hdx_idft, hdy_idft, htan, coordX_planarPoint,
      coordY_planarPoint]
  refine ⟨hx_eq, hy_eq, hder, ?_⟩
  rw [closedSpectralSpeedSamples, hder, norm_eq_coord]

private lemma atan2Real_ellipse_bound (φ : ℝ) :
    |atan2Real (Real.sin φ * Real.cos φ) (1 + Real.sin φ ^ 2)| ≤ Real.pi / 6 := by
  let X := 1 + Real.sin φ ^ 2
  let Y := Real.sin φ * Real.cos φ
  let θ := atan2Real Y X
  have hX_ge : 1 ≤ X := le_add_of_nonneg_right (sq_nonneg (Real.sin φ))
  have hY_abs : |Y| ≤ 1 / 2 := by
    have h1 : 2 * |Real.sin φ| * |Real.cos φ| ≤ Real.sin φ ^ 2 + Real.cos φ ^ 2 := by
      nlinarith [sq_nonneg (|Real.sin φ| - |Real.cos φ|),
        sq_abs (Real.sin φ), sq_abs (Real.cos φ)]
    rw [Real.sin_sq_add_cos_sq] at h1
    change |Real.sin φ * Real.cos φ| ≤ 1 / 2
    rw [abs_mul]; linarith
  have hR_ge : 1 ≤ √(X ^ 2 + Y ^ 2) := by
    have : 1 ≤ X ^ 2 + Y ^ 2 := by nlinarith [sq_nonneg Y]
    simpa using Real.sqrt_le_sqrt this
  have hR_pos : 0 < √(X ^ 2 + Y ^ 2) := by linarith
  have hcos_pos : 0 < Real.cos θ := by
    rw [show θ = atan2Real Y X from rfl, cos_atan2Real (Or.inl (by linarith))]; positivity
  have hbd := atan2Real_mem_Ioc Y X
  have hθ_lo : -(Real.pi / 2) < θ := by
    by_contra hle; push Not at hle
    have h1 : Real.pi / 2 ≤ -θ := by linarith
    have h2 : -θ ≤ Real.pi + Real.pi / 2 := by linarith [hbd.1, Real.pi_pos]
    have hc := Real.cos_nonpos_of_pi_div_two_le_of_le h1 h2
    rw [Real.cos_neg] at hc; linarith
  have hθ_hi : θ < Real.pi / 2 := by
    by_contra hle; push Not at hle
    have h2 : θ ≤ Real.pi + Real.pi / 2 := by linarith [hbd.2, Real.pi_pos]
    exact absurd (Real.cos_nonpos_of_pi_div_two_le_of_le hle h2) (not_le.mpr hcos_pos)
  have hsin_abs : |Real.sin θ| ≤ 1 / 2 := by
    rw [show θ = atan2Real Y X from rfl, sin_atan2Real, abs_div,
      abs_of_pos hR_pos, div_le_iff₀ hR_pos]
    nlinarith
  have hmemθ : θ ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) := ⟨hθ_lo.le, hθ_hi.le⟩
  have hmem6 : Real.pi / 6 ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hmemn6 : -(Real.pi / 6) ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hle1 : θ ≤ Real.pi / 6 :=
    (Real.strictMonoOn_sin.le_iff_le hmemθ hmem6).mp
      (by rw [Real.sin_pi_div_six]; exact (abs_le.mp hsin_abs).2)
  have hle2 : -(Real.pi / 6) ≤ θ :=
    (Real.strictMonoOn_sin.le_iff_le hmemn6 hmemθ).mp
      (by rw [Real.sin_neg, Real.sin_pi_div_six]; exact (abs_le.mp hsin_abs).1)
  exact abs_le.mpr ⟨hle2, hle1⟩

private def fourierCosCoeffs (a : ℝ) (k : ℤ) : ℂ :=
  if k = 1 ∨ k = -1 then ((a / 2 : ℝ) : ℂ) else 0

private def fourierSinCoeffs (k : ℤ) : ℂ :=
  if k = 1 then -Complex.I / 2 else if k = -1 then Complex.I / 2 else 0

private lemma fourier_cos_trigInterp {N : ℕ} (hN : 4 ≤ N) (a : ℝ) :
    (∀ k ∈ centeredFreqs N, -k ∈ centeredFreqs N →
        fourierCosCoeffs a (-k) = starRingEnd ℂ (fourierCosCoeffs a k)) ∧
      (Even N → fourierCosCoeffs a (-((N / 2 : ℕ) : ℤ)) = 0) ∧
      (∀ t : ℝ, a * Real.cos (2 * Real.pi * t) = (trigInterp N 1 (fourierCosCoeffs a) t).re) := by
  have h1 : (1 : ℤ) ∈ centeredFreqs N := by rw [mem_centeredFreqs_iff]; omega
  have hm1 : (-1 : ℤ) ∈ centeredFreqs N := by rw [mem_centeredFreqs_iff]; omega
  refine ⟨fun k _ _ ↦ ?_, fun _ ↦ ?_, fun t ↦ ?_⟩
  · dsimp [fourierCosCoeffs]; split_ifs with ha hb
    · exact (Complex.conj_ofReal _).symm
    · omega
    · omega
    · simp
  · dsimp [fourierCosCoeffs]; split_ifs with h <;> [exfalso; rfl]; omega
  · rw [trigInterp_def, ← Finset.add_sum_erase (centeredFreqs N) _ h1,
      ← Finset.add_sum_erase ((centeredFreqs N).erase 1) _
        (Finset.mem_erase.mpr ⟨by omega, hm1⟩)]
    have hrest : ∑ k ∈ ((centeredFreqs N).erase 1).erase (-1),
        fourierCosCoeffs a k *
          Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (t : ℂ) / ((1 : ℝ) : ℂ)) = 0 :=
      Finset.sum_eq_zero fun k hk ↦ by
        simp only [Finset.mem_erase] at hk
        simp [fourierCosCoeffs, hk.1, hk.2.1]
    rw [hrest, add_zero]
    have hc1 : fourierCosCoeffs a 1 = ((a / 2 : ℝ) : ℂ) := by simp [fourierCosCoeffs]
    have hcm1 : fourierCosCoeffs a (-1) = ((a / 2 : ℝ) : ℂ) := by simp [fourierCosCoeffs]
    rw [hc1, hcm1]
    have hexp : Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((1 : ℤ) : ℂ) * (t : ℂ) /
          ((1 : ℝ) : ℂ)) +
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((-1 : ℤ) : ℂ) * (t : ℂ) /
          ((1 : ℝ) : ℂ)) = 2 * (Real.cos (2 * Real.pi * t) : ℂ) := by
      rw [Complex.ofReal_cos, Complex.cos,
        show 2 * (Real.pi : ℂ) * Complex.I * ((1 : ℤ) : ℂ) * (t : ℂ) / ((1 : ℝ) : ℂ) =
          ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I by push_cast; ring,
        show 2 * (Real.pi : ℂ) * Complex.I * ((-1 : ℤ) : ℂ) * (t : ℂ) / ((1 : ℝ) : ℂ) =
          -((2 * Real.pi * t : ℝ) : ℂ) * Complex.I by push_cast; ring]
      simp only [neg_mul]; ring
    rw [← mul_add, hexp]
    have hre : ((a / 2 : ℝ) : ℂ) * (2 * (Real.cos (2 * Real.pi * t) : ℂ)) =
        ((a * Real.cos (2 * Real.pi * t) : ℝ) : ℂ) := by push_cast; ring
    rw [hre, Complex.ofReal_re]

private lemma fourier_sin_trigInterp {N : ℕ} (hN : 4 ≤ N) :
    (∀ k ∈ centeredFreqs N, -k ∈ centeredFreqs N →
        fourierSinCoeffs (-k) = starRingEnd ℂ (fourierSinCoeffs k)) ∧
      (Even N → fourierSinCoeffs (-((N / 2 : ℕ) : ℤ)) = 0) ∧
      (∀ t : ℝ, Real.sin (2 * Real.pi * t) = (trigInterp N 1 fourierSinCoeffs t).re) := by
  have h1 : (1 : ℤ) ∈ centeredFreqs N := by rw [mem_centeredFreqs_iff]; omega
  have hm1 : (-1 : ℤ) ∈ centeredFreqs N := by rw [mem_centeredFreqs_iff]; omega
  refine ⟨fun k _ _ ↦ ?_, fun _ ↦ ?_, fun t ↦ ?_⟩
  · dsimp [fourierSinCoeffs]
    split_ifs <;> try omega
    all_goals simp [Complex.conj_I, map_div₀, map_ofNat]
  · dsimp [fourierSinCoeffs]; split_ifs with ha hb <;> [omega; omega; rfl]
  · rw [trigInterp_def, ← Finset.add_sum_erase (centeredFreqs N) _ h1,
      ← Finset.add_sum_erase ((centeredFreqs N).erase 1) _
        (Finset.mem_erase.mpr ⟨by omega, hm1⟩)]
    have hrest : ∑ k ∈ ((centeredFreqs N).erase 1).erase (-1),
        fourierSinCoeffs k *
          Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (t : ℂ) / ((1 : ℝ) : ℂ)) = 0 :=
      Finset.sum_eq_zero fun k hk ↦ by
        simp only [Finset.mem_erase] at hk
        simp [fourierSinCoeffs, hk.1, hk.2.1]
    rw [hrest, add_zero]
    have hc1 : fourierSinCoeffs 1 = -Complex.I / 2 := by simp [fourierSinCoeffs]
    have hcm1 : fourierSinCoeffs (-1) = Complex.I / 2 := by simp [fourierSinCoeffs]
    rw [hc1, hcm1]
    have hsin : (-Complex.I / 2) *
          Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((1 : ℤ) : ℂ) * (t : ℂ) / ((1 : ℝ) : ℂ)) +
        (Complex.I / 2) *
          Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((-1 : ℤ) : ℂ) * (t : ℂ) / ((1 : ℝ) : ℂ)) =
        (Real.sin (2 * Real.pi * t) : ℂ) := by
      rw [Complex.ofReal_sin, Complex.sin,
        show 2 * (Real.pi : ℂ) * Complex.I * ((1 : ℤ) : ℂ) * (t : ℂ) / ((1 : ℝ) : ℂ) =
          ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I by push_cast; ring,
        show 2 * (Real.pi : ℂ) * Complex.I * ((-1 : ℤ) : ℂ) * (t : ℂ) / ((1 : ℝ) : ℂ) =
          -((2 * Real.pi * t : ℝ) : ℂ) * Complex.I by push_cast; ring]
      field_simp [Complex.I_ne_zero]
      ring
    rw [hsin, Complex.ofReal_re]

/-- Closed-curve spectral differentiation and automatic winding benchmark on `unitCircle`:
for all `N ≥ 4`, `closedSpectralDerivSamples` reproduces `tangentVec unitCircle` and
`closedSpectralJump 1 N hN unitCircle = 2 * Real.pi` (`w = 1`). -/
theorem closedSpectral_unitCircle_witness {N : ℕ} (hN : 4 ≤ N) :
    (∀ j : Fin N, closedSpectralDerivSamples 1 N unitCircle j =
        (coordX (tangentVec unitCircle (fourierNode 1 N j)),
         coordY (tangentVec unitCircle (fourierNode 1 N j)))) ∧
      closedSpectralJump 1 N (by omega) unitCircle = 2 * Real.pi := by
  have hx := fourier_cos_trigInterp hN 1
  have hy := fourier_sin_trigInterp hN
  have hder : ∀ j : Fin N, closedSpectralDerivSamples 1 N unitCircle j =
      (coordX (tangentVec unitCircle (fourierNode 1 N j)),
       coordY (tangentVec unitCircle (fourierNode 1 N j))) := fun j ↦
    (@closedSpectralDerivSamples_eq_of_trigInterp 1 one_ne_zero N (by omega) unitCircle
      (fourierCosCoeffs 1) fourierSinCoeffs hx.1 hx.2.1 hy.1 hy.2.1
      (fun t ↦ by simpa [unitCircle_def] using hx.2.2 t)
      (fun t ↦ by simpa [unitCircle_def] using hy.2.2 t) j).2.2.1
  refine ⟨hder, ?_⟩
  let θLift : Fin (N + 1) → ℝ := fun m ↦ unitCircleAngle ((m.val : ℝ) / (N : ℝ))
  have hraw : ∀ m : Fin (N + 1),
      closedSpectralRawAngles 1 N (by omega) unitCircle m =
        tangentialAngle unitCircle ((m.val : ℝ) / (N : ℝ)) := fun m ↦ by
    dsimp only [closedSpectralRawAngles]
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ m.isLt) with hm | hm
    · have hmod : (⟨m.val % N, Nat.mod_lt _ (by omega)⟩ : Fin N) = ⟨m.val, hm⟩ :=
        Fin.ext (Nat.mod_eq_of_lt hm)
      rw [hmod, hder ⟨m.val, hm⟩, fourierNode_def, mul_one, tangentialAngle_def]
    · have hmod : (⟨m.val % N, Nat.mod_lt _ (by omega)⟩ : Fin N) = ⟨0, by omega⟩ :=
        Fin.ext (by simp [hm])
      have hN0 : ((N : ℝ) / (N : ℝ)) = 1 := div_self (Nat.cast_ne_zero.mpr (by omega))
      have hper := tangentVec_periodic_of_periodic
        ((contDiff_unitCircle).differentiable (by simp)) periodic_unitCircle 0
      rw [zero_add] at hper
      rw [hmod, hder ⟨0, by omega⟩, fourierNode_def, mul_one, tangentialAngle_def, hm,
        Nat.cast_zero, zero_div, hN0, ← hper]
  have h0 : θLift ⟨0, Nat.zero_lt_succ N⟩ =
      closedSpectralRawAngles 1 N (by omega) unitCircle ⟨0, Nat.zero_lt_succ N⟩ := by
    rw [hraw, tangentialAngle_def, show ((0 : ℕ) : ℝ) / (N : ℝ) = 0 by simp,
      tangentVec_unitCircle 0, coordY_smul, coordX_smul, coordY_unitVec, coordX_unitVec]
    have ha0 : unitCircleAngle 0 = Real.pi / 2 := by simp [unitCircleAngle_def]
    dsimp only [θLift]; rw [show ((0 : ℕ) : ℝ) / (N : ℝ) = 0 by simp, ha0]
    exact (atan2Real_smul_sin_cos (θ := Real.pi / 2) Real.two_pi_pos
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩).symm
  have hmod : ∀ m : Fin (N + 1), ∃ k : ℤ,
      θLift m = closedSpectralRawAngles 1 N (by omega) unitCircle m + 2 * Real.pi * (k : ℝ) :=
    fun m ↦ by
      have htan := tangentVec_unitCircle ((m.val : ℝ) / (N : ℝ))
      have hnorm := tangentVec_eq_norm_smul_unitVec unitCircle ((m.val : ℝ) / (N : ℝ))
      have hnorm_val : ‖tangentVec unitCircle ((m.val : ℝ) / (N : ℝ))‖ = 2 * Real.pi := by
        rw [htan, norm_smul, norm_unitVec, Real.norm_of_nonneg Real.two_pi_pos.le, mul_one]
      rw [hnorm_val] at hnorm
      have hu : unitVec (unitCircleAngle ((m.val : ℝ) / (N : ℝ))) =
          unitVec (tangentialAngle unitCircle ((m.val : ℝ) / (N : ℝ))) :=
        smul_right_injective (EuclideanSpace ℝ (Fin 2)) Real.two_pi_pos.ne'
          (htan.symm.trans hnorm.symm)
      obtain ⟨k, hk⟩ := unitVec_eq_iff.mp hu
      exact ⟨k, by rw [hraw]; linarith⟩
  have hstep : ∀ (m : ℕ) (hm : m + 1 < N + 1),
      |θLift ⟨m + 1, hm⟩ - θLift ⟨m, by omega⟩| < Real.pi := fun m hm ↦ by
    dsimp [θLift]
    rw [unitCircleAngle_def, unitCircleAngle_def,
      show 2 * Real.pi * (((m + 1 : ℕ) : ℝ) / (N : ℝ)) + Real.pi / 2 -
        (2 * Real.pi * ((m : ℝ) / (N : ℝ)) + Real.pi / 2) = 2 * Real.pi / (N : ℝ) by
      push_cast; ring, abs_of_pos (div_pos Real.two_pi_pos (by positivity))]
    exact (div_lt_iff₀ (by positivity)).mpr (by
      have : (4 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      nlinarith [Real.pi_pos])
  have hunw := unwrapAngles_eq_of_small_steps (Nat.zero_lt_succ N) h0 hmod hstep
  rw [closedSpectralJump, closedSpectralUnwrappedAngles, hunw]
  simp only [θLift, unitCircleAngle_def]
  have hNN : ((N : ℝ) / (N : ℝ)) = 1 := div_self (Nat.cast_ne_zero.mpr (by omega))
  rw [hNN]; simp

/-- Closed-curve spectral differentiation and automatic winding benchmark on `ellipseCurve`:
for all `N ≥ 4`, `closedSpectralDerivSamples` reproduces `tangentVec ellipseCurve` and
`closedSpectralJump 1 N hN ellipseCurve = 2 * Real.pi` (`w = 1`). -/
theorem closedSpectral_ellipseCurve_witness {N : ℕ} (hN : 4 ≤ N) :
    (∀ j : Fin N, closedSpectralDerivSamples 1 N ellipseCurve j =
        (coordX (tangentVec ellipseCurve (fourierNode 1 N j)),
         coordY (tangentVec ellipseCurve (fourierNode 1 N j)))) ∧
      closedSpectralJump 1 N (by omega) ellipseCurve = 2 * Real.pi := by
  have hx := fourier_cos_trigInterp hN 2
  have hy := fourier_sin_trigInterp hN
  have hder : ∀ j : Fin N, closedSpectralDerivSamples 1 N ellipseCurve j =
      (coordX (tangentVec ellipseCurve (fourierNode 1 N j)),
       coordY (tangentVec ellipseCurve (fourierNode 1 N j))) := fun j ↦
    (@closedSpectralDerivSamples_eq_of_trigInterp 1 one_ne_zero N (by omega) ellipseCurve
      (fourierCosCoeffs 2) fourierSinCoeffs hx.1 hx.2.1 hy.1 hy.2.1
      (fun t ↦ by simpa [ellipseCurve_def] using hx.2.2 t)
      (fun t ↦ by simpa [ellipseCurve_def] using hy.2.2 t) j).2.2.1
  refine ⟨hder, ?_⟩
  let θLift : Fin (N + 1) → ℝ := fun m ↦ ellipseAngle ((m.val : ℝ) / (N : ℝ))
  have hell : ∀ t : ℝ, ellipseAngle t = 2 * Real.pi * t + Real.pi / 2 +
      atan2Real (Real.sin (2 * Real.pi * t) * Real.cos (2 * Real.pi * t))
        (1 + Real.sin (2 * Real.pi * t) ^ 2) := ellipseAngle_def
  have hraw : ∀ m : Fin (N + 1),
      closedSpectralRawAngles 1 N (by omega) ellipseCurve m =
        tangentialAngle ellipseCurve ((m.val : ℝ) / (N : ℝ)) := fun m ↦ by
    dsimp only [closedSpectralRawAngles]
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ m.isLt) with hm | hm
    · have hmod : (⟨m.val % N, Nat.mod_lt _ (by omega)⟩ : Fin N) = ⟨m.val, hm⟩ :=
        Fin.ext (Nat.mod_eq_of_lt hm)
      rw [hmod, hder ⟨m.val, hm⟩, fourierNode_def, mul_one, tangentialAngle_def]
    · have hmod : (⟨m.val % N, Nat.mod_lt _ (by omega)⟩ : Fin N) = ⟨0, by omega⟩ :=
        Fin.ext (by simp [hm])
      have hN0 : ((N : ℝ) / (N : ℝ)) = 1 := div_self (Nat.cast_ne_zero.mpr (by omega))
      have hper := tangentVec_periodic_of_periodic
        ((@contDiff_ellipseCurve 1).differentiable one_ne_zero) periodic_ellipseCurve 0
      rw [zero_add] at hper
      rw [hmod, hder ⟨0, by omega⟩, fourierNode_def, mul_one, tangentialAngle_def, hm,
        Nat.cast_zero, zero_div, hN0, ← hper]
  have h0 : θLift ⟨0, Nat.zero_lt_succ N⟩ =
      closedSpectralRawAngles 1 N (by omega) ellipseCurve ⟨0, Nat.zero_lt_succ N⟩ := by
    have htan0 := (((isContinuousAngleLift_def _ _ _ _).mp isContinuousAngleLift_ellipseCurve).2
      0 ⟨le_rfl, zero_le_one⟩).symm
    rw [hraw, tangentialAngle_def, show ((0 : ℕ) : ℝ) / (N : ℝ) = 0 by simp, htan0,
      coordY_smul, coordX_smul, coordY_unitVec, coordX_unitVec]
    have hat0 : atan2Real 0 1 = 0 := by
      simpa using atan2Real_sin_cos ⟨by linarith [Real.pi_pos], Real.pi_pos.le⟩
    have ha0 : ellipseAngle 0 = Real.pi / 2 := by rw [hell]; simp [hat0]
    dsimp only [θLift]; rw [show ((0 : ℕ) : ℝ) / (N : ℝ) = 0 by simp, ha0]
    exact (atan2Real_smul_sin_cos (θ := Real.pi / 2)
      (norm_pos_iff.mpr (tangentVec_ellipseCurve_ne_zero 0))
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩).symm
  have hmod : ∀ m : Fin (N + 1), ∃ k : ℤ,
      θLift m = closedSpectralRawAngles 1 N (by omega) ellipseCurve m + 2 * Real.pi * (k : ℝ) :=
    fun m ↦ by
      have ht : (m.val : ℝ) / (N : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨by positivity, div_le_one_of_le₀ (by exact_mod_cast Nat.le_of_lt_succ m.isLt)
          (by positivity)⟩
      obtain ⟨k, hk⟩ := exists_int_angleLift_eq_tangentialAngle isContinuousAngleLift_ellipseCurve
        ht (tangentVec_ellipseCurve_ne_zero _)
      exact ⟨k, by rw [hraw]; exact hk⟩
  have hstep : ∀ (m : ℕ) (hm : m + 1 < N + 1),
      |θLift ⟨m + 1, hm⟩ - θLift ⟨m, by omega⟩| < Real.pi := fun m hm ↦ by
    dsimp [θLift]; rw [hell, hell]
    set d1 := atan2Real _ _
    set d2 := atan2Real _ _
    have hd1 : |d1| ≤ Real.pi / 6 := atan2Real_ellipse_bound _
    have hd2 : |d2| ≤ Real.pi / 6 := atan2Real_ellipse_bound _
    have hlin : |2 * Real.pi * (((m + 1 : ℕ) : ℝ) / (N : ℝ)) -
        2 * Real.pi * ((m : ℝ) / (N : ℝ))| ≤ Real.pi / 2 := by
      rw [show 2 * Real.pi * (((m + 1 : ℕ) : ℝ) / (N : ℝ)) -
          2 * Real.pi * ((m : ℝ) / (N : ℝ)) = 2 * Real.pi / (N : ℝ) by push_cast; ring,
        abs_of_pos (div_pos Real.two_pi_pos (by positivity))]
      exact (div_le_iff₀ (by positivity)).mpr (by
        have : (4 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
        nlinarith [Real.pi_pos])
    have habs : |(2 * Real.pi * (((m + 1 : ℕ) : ℝ) / (N : ℝ)) -
        2 * Real.pi * ((m : ℝ) / (N : ℝ))) + (d1 - d2)| ≤
        |2 * Real.pi * (((m + 1 : ℕ) : ℝ) / (N : ℝ)) -
        2 * Real.pi * ((m : ℝ) / (N : ℝ))| + |d1| + |d2| := by
      calc |_ + (d1 - d2)| ≤ |_| + |d1 - d2| := abs_add_le _ _
        _ ≤ |_| + (|d1| + |d2|) := add_le_add le_rfl (abs_sub d1 d2)
        _ = _ := by ring
    have heq : 2 * Real.pi * (((m + 1 : ℕ) : ℝ) / (N : ℝ)) + Real.pi / 2 + d1 -
        (2 * Real.pi * ((m : ℝ) / (N : ℝ)) + Real.pi / 2 + d2) =
        (2 * Real.pi * (((m + 1 : ℕ) : ℝ) / (N : ℝ)) -
          2 * Real.pi * ((m : ℝ) / (N : ℝ))) + (d1 - d2) := by ring
    rw [heq]
    calc |(2 * Real.pi * (((m + 1 : ℕ) : ℝ) / (N : ℝ)) -
          2 * Real.pi * ((m : ℝ) / (N : ℝ))) + (d1 - d2)|
        ≤ |2 * Real.pi * (((m + 1 : ℕ) : ℝ) / (N : ℝ)) -
            2 * Real.pi * ((m : ℝ) / (N : ℝ))| + |d1| + |d2| := habs
      _ ≤ Real.pi / 2 + Real.pi / 6 + Real.pi / 6 := add_le_add (add_le_add hlin hd1) hd2
      _ < Real.pi := by linarith [Real.pi_pos]
  have hunw := unwrapAngles_eq_of_small_steps (Nat.zero_lt_succ N) h0 hmod hstep
  rw [closedSpectralJump, closedSpectralUnwrappedAngles, hunw]
  dsimp only [θLift]; rw [hell, hell]
  have hNN : ((N : ℝ) / (N : ℝ)) = 1 := div_self (Nat.cast_ne_zero.mpr (by omega))
  rw [hNN]
  simp only [Nat.cast_zero, zero_div, mul_zero, Real.sin_zero, Real.cos_zero, mul_one,
    ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, Real.cos_two_pi,
    Real.sin_two_pi]
  ring

/-- One closed-curve spectral-differentiation continuation step (`§3.2.2`, `§3.3.2`, `§3.4`–`§3.6`,
`§3.8`): computes spectral `(x', y')`, unwraps `θ` over `N + 1` nodes to derive `c` directly from
`γ` (zero free `w : ℤ`), applies periodic Gaussian filtering, closes speed, reconstructs, rigidly
repositions, and adds periodic Gaussian perturbations to produce `γ_next`. -/
def closedSpectralContinuationStep {n : ℕ} (L σ a : ℝ) (N : ℕ) (hN : 2 ≤ N)
    (t0 : Fin (n + 1) → ℝ) (C : Fin (n + 1) → EuclideanSpace ℝ (Fin 2))
    (γ : ℝ → EuclideanSpace ℝ (Fin 2)) : ℝ → EuclideanSpace ℝ (Fin 2) :=
  let c := closedSpectralJump L N hN γ
  let θ₁ := filteredClosedAngle L c a (closedSpectralAngleSamples L N hN γ)
  let s₁ := filteredClosedSpeed L a (closedSpectralSpeedSamples L N γ)
  let γRaw := reconstructCurve (C 0) 0 (closeContinuousSpeed L θ₁ s₁) θ₁
  gaussianRepositionStep (fun j ↦ periodicGaussianBasis L σ (t0 j)) t0 C γRaw

theorem closedSpectralContinuationStep_def {n : ℕ} (L σ a : ℝ) (N : ℕ) (hN : 2 ≤ N)
    (t0 : Fin (n + 1) → ℝ) (C : Fin (n + 1) → EuclideanSpace ℝ (Fin 2))
    (γ : ℝ → EuclideanSpace ℝ (Fin 2)) :
    closedSpectralContinuationStep L σ a N hN t0 C γ =
      let c := closedSpectralJump L N hN γ
      let θ₁ := filteredClosedAngle L c a (closedSpectralAngleSamples L N hN γ)
      let s₁ := filteredClosedSpeed L a (closedSpectralSpeedSamples L N γ)
      gaussianRepositionStep (fun j ↦ periodicGaussianBasis L σ (t0 j)) t0 C
        (reconstructCurve (C 0) 0 (closeContinuousSpeed L θ₁ s₁) θ₁) := by rfl

/-- `k`-fold iteration of `closedSpectralContinuationStep` along bandwidth schedule `aSched`. -/
def closedSpectralContinuationIterate {n : ℕ} (L σ : ℝ) (aSched : ℕ → ℝ) (N : ℕ) (hN : 2 ≤ N)
    (t0 : Fin (n + 1) → ℝ) (C : Fin (n + 1) → EuclideanSpace ℝ (Fin 2)) :
    ℕ → (ℝ → EuclideanSpace ℝ (Fin 2)) → (ℝ → EuclideanSpace ℝ (Fin 2))
  | 0, γ => γ
  | k + 1, γ =>
      closedSpectralContinuationStep L σ (aSched k) N hN t0 C
        (closedSpectralContinuationIterate L σ aSched N hN t0 C k γ)

@[simp] theorem closedSpectralContinuationIterate_zero {n : ℕ} (L σ : ℝ) (aSched : ℕ → ℝ)
    (N : ℕ) (hN : 2 ≤ N) (t0 : Fin (n + 1) → ℝ) (C : Fin (n + 1) → EuclideanSpace ℝ (Fin 2))
    (γ : ℝ → EuclideanSpace ℝ (Fin 2)) :
    closedSpectralContinuationIterate L σ aSched N hN t0 C 0 γ = γ := by rfl

theorem closedSpectralContinuationIterate_succ {n : ℕ} (L σ : ℝ) (aSched : ℕ → ℝ) (N : ℕ)
    (hN : 2 ≤ N) (t0 : Fin (n + 1) → ℝ) (C : Fin (n + 1) → EuclideanSpace ℝ (Fin 2)) (k : ℕ)
    (γ : ℝ → EuclideanSpace ℝ (Fin 2)) :
    closedSpectralContinuationIterate L σ aSched N hN t0 C (k + 1) γ =
      closedSpectralContinuationStep L σ (aSched k) N hN t0 C
        (closedSpectralContinuationIterate L σ aSched N hN t0 C k γ) := by rfl

theorem closedSpectralContinuationStep_spec {n : ℕ} {L σ : ℝ} (hL : 0 < L) (hσ : 0 < σ)
    (a : ℝ) (N : ℕ) (hN : 2 ≤ N) {t0 : Fin (n + 1) → ℝ}
    (ht_mod : ∀ i j : Fin (n + 1), i ≠ j → ∀ k : ℤ, (t0 i - t0 j) / L ≠ (k : ℝ))
    (C : Fin (n + 1) → EuclideanSpace ℝ (Fin 2)) (γ : ℝ → EuclideanSpace ℝ (Fin 2)) :
    let γNext := closedSpectralContinuationStep L σ a N hN t0 C γ
    ContDiff ℝ ∞ γNext ∧
      Function.Periodic γNext L ∧
      γNext 0 = γNext L ∧
      ∀ i : Fin (n + 1), γNext (t0 i) = C i := by
  dsimp only [closedSpectralContinuationStep]
  obtain ⟨w, hw⟩ := exists_int_closedSpectralJump_eq_two_pi_mul L N hN γ
  set c := closedSpectralJump L N hN γ
  set θ₁ := filteredClosedAngle L c a (closedSpectralAngleSamples L N hN γ)
  set s₁ := filteredClosedSpeed L a (closedSpectralSpeedSamples L N γ)
  set γRaw := reconstructCurve (C 0) 0 (closeContinuousSpeed L θ₁ s₁) θ₁
  have hθ₁_cd : ContDiff ℝ ∞ θ₁ := contDiff_filteredClosedAngle L c a _ ∞
  have hs₁_cd : ContDiff ℝ ∞ s₁ := contDiff_filteredClosedSpeed L a _ ∞
  have hθ₁_per : Function.Periodic (fun t ↦ unitVec (θ₁ t)) L := fun t ↦ by
    have hqp := (isQuasiPeriodic_def _ _ _).mp
      (quasiPeriodic_filteredClosedAngle hL.ne' c a (closedSpectralAngleSamples L N hN γ)) t
    dsimp only [θ₁]
    rw [hqp, hw]
    exact unitVec_add_int_mul_two_pi _ w
  have hγRaw_cd : ContDiff ℝ ∞ γRaw :=
    contDiff_reconstructCurve_closeContinuousSpeed_infty (C 0) L hθ₁_cd hs₁_cd
  have hγRaw_per : Function.Periodic γRaw L :=
    periodic_reconstructCurve_closeContinuousSpeed hL hθ₁_cd.continuous hs₁_cd.continuous
      (periodic_filteredClosedSpeed hL.ne' a _) hθ₁_per
  have hcd : ContDiff ℝ ∞
      (gaussianRepositionStep (fun j ↦ periodicGaussianBasis L σ (t0 j)) t0 C γRaw) :=
    contDiff_gaussianRepositionStep hγRaw_cd fun j ↦ contDiff_periodicGaussianBasis hσ (t0 j)
  have hper : Function.Periodic
      (gaussianRepositionStep (fun j ↦ periodicGaussianBasis L σ (t0 j)) t0 C γRaw) L :=
    periodic_gaussianRepositionStep hγRaw_per fun j ↦ periodicGaussianBasis_periodic hL.ne'
  have hu : IsUnit (gaussianCollocationMatrix (fun j ↦ periodicGaussianBasis L σ (t0 j)) t0) := by
    rw [← periodicGaussianMatrix_def]; exact isUnit_periodicGaussianMatrix hσ ht_mod
  refine ⟨hcd, hper, by simpa [zero_add] using (hper 0).symm, fun i ↦ ?_⟩
  exact gaussianRepositionStep_interpolates C γRaw hu i

theorem closedSpectralContinuationIterate_spec {n : ℕ} {L σ : ℝ} (hL : 0 < L) (hσ : 0 < σ)
    (aSched : ℕ → ℝ) (N : ℕ) (hN : 2 ≤ N) {t0 : Fin (n + 1) → ℝ}
    (ht_mod : ∀ i j : Fin (n + 1), i ≠ j → ∀ k : ℤ, (t0 i - t0 j) / L ≠ (k : ℝ))
    (C : Fin (n + 1) → EuclideanSpace ℝ (Fin 2)) (γ₀ : ℝ → EuclideanSpace ℝ (Fin 2)) :
    ∀ {k : ℕ}, 1 ≤ k →
      let γk := closedSpectralContinuationIterate L σ aSched N hN t0 C k γ₀
      ContDiff ℝ ∞ γk ∧
        Function.Periodic γk L ∧
        γk 0 = γk L ∧
        ∀ i : Fin (n + 1), γk (t0 i) = C i := by
  intro k hk
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0) with ⟨m, rfl⟩
  exact closedSpectralContinuationStep_spec hL hσ (aSched m) N hN ht_mod C _

end ClosedSpectralFeedback

/-! ### Section 4: Curve-Wired §3.7 Termination, Truncated Output & Bounded Runners -/

section CurveTerminationAndRunners

/-- Continuous inverse-speed supremum `‖1 / ‖γ'(t)‖‖_{L^∞([0, L])}` (`§3.7`, `eq:delta1`). -/
def curveInvSpeedSup (L : ℝ) (γ : ℝ → EuclideanSpace ℝ (Fin 2)) : ℝ :=
  sSup ((fun t ↦ (‖tangentVec γ t‖)⁻¹) '' Set.Icc 0 L)

theorem inv_norm_tangentVec_le_curveInvSpeedSup {L : ℝ}
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hcont : ContinuousOn (tangentVec γ) (Set.Icc 0 L))
    (hreg : ∀ t ∈ Set.Icc 0 L, tangentVec γ t ≠ 0)
    {t : ℝ} (ht : t ∈ Set.Icc 0 L) :
    (‖tangentVec γ t‖)⁻¹ ≤ curveInvSpeedSup L γ := by
  have hcont_inv : ContinuousOn (fun τ ↦ (‖tangentVec γ τ‖)⁻¹) (Set.Icc 0 L) :=
    ContinuousOn.inv₀ hcont.norm fun τ hτ ↦ norm_ne_zero_iff.mpr (hreg τ hτ)
  have hbdd : BddAbove ((fun τ ↦ (‖tangentVec γ τ‖)⁻¹) '' Set.Icc 0 L) :=
    (isCompact_Icc.image_of_continuousOn hcont_inv).bddAbove
  exact le_csSup hbdd ⟨t, ht, rfl⟩

/-- Curve-wired open-curve angle threshold `δ_θ` (`§3.7`, `eq:delta1`). -/
def curveOpenAngleThresh (eps : ℝ) (N : ℕ) (L : ℝ) (γ : ℝ → EuclideanSpace ℝ (Fin 2)) : ℝ :=
  openAngleThresh eps N (curveL2SqNorm L γ) (curveInvSpeedSup L γ)

/-- Curve-wired open-curve speed threshold `δ_{s'}` (`§3.7`, `eq:delta2`). -/
def curveOpenSpeedThresh (eps : ℝ) (N : ℕ) (L : ℝ) (γ : ℝ → EuclideanSpace ℝ (Fin 2)) : ℝ :=
  openSpeedThresh eps N (curveL2SqNorm L γ)

/-- Curve-wired closed-curve angle threshold `δ_θ` (`§3.7`, lines 1475–1477). -/
def curveClosedAngleThresh (eps : ℝ) (N : ℕ) (L : ℝ) (γ : ℝ → EuclideanSpace ℝ (Fin 2)) : ℝ :=
  closedAngleThresh eps N (curveL2SqNorm L γ) (curveInvSpeedSup L γ)

/-- Curve-wired closed-curve speed threshold `δ_{s'}` (`§3.7`, lines 1475–1477). -/
def curveClosedSpeedThresh (eps : ℝ) (N : ℕ) (L : ℝ) (γ : ℝ → EuclideanSpace ℝ (Fin 2)) : ℝ :=
  closedSpeedThresh eps N (curveL2SqNorm L γ)

theorem curveOpenAngleThresh_scale_invariant {eps lam : ℝ} (hlam : lam ≠ 0) (N : ℕ)
    {L : ℝ} (γ : ℝ → EuclideanSpace ℝ (Fin 2))
    (hdiff : ∀ t ∈ Set.Icc 0 L, DifferentiableAt ℝ γ t) :
    curveOpenAngleThresh eps N L (fun t ↦ lam • γ t) = curveOpenAngleThresh eps N L γ := by
  have hl2 : curveL2SqNorm L (fun t ↦ lam • γ t) = lam ^ 2 * curveL2SqNorm L γ := by
    rw [curveL2SqNorm_def, curveL2SqNorm_def]
    calc ∫ t in (0 : ℝ)..L, ‖lam • γ t‖ ^ 2
        = ∫ t in (0 : ℝ)..L, lam ^ 2 * ‖γ t‖ ^ 2 := by
          refine intervalIntegral.integral_congr fun t _ ↦ ?_
          rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      _ = lam ^ 2 * ∫ t in (0 : ℝ)..L, ‖γ t‖ ^ 2 := intervalIntegral.integral_const_mul _ _
  have hinv : curveInvSpeedSup L (fun t ↦ lam • γ t) = |lam|⁻¹ * curveInvSpeedSup L γ := by
    rw [curveInvSpeedSup, curveInvSpeedSup]
    have himg : (fun t ↦ (‖tangentVec (fun τ ↦ lam • γ τ) t‖)⁻¹) '' Set.Icc 0 L =
        (|lam|⁻¹ • ·) '' ((fun t ↦ (‖tangentVec γ t‖)⁻¹) '' Set.Icc 0 L) := by
      ext y; simp only [Set.mem_image]
      constructor
      · rintro ⟨t, ht, rfl⟩
        refine ⟨(‖tangentVec γ t‖)⁻¹, ⟨t, ht, rfl⟩, ?_⟩
        have hder : deriv (fun τ ↦ lam • γ τ) t = lam • deriv γ t :=
          ((hdiff t ht).hasDerivAt.const_smul lam).deriv
        rw [tangentVec_def, tangentVec_def, hder, norm_smul, Real.norm_eq_abs, mul_inv,
          smul_eq_mul]
      · rintro ⟨z, ⟨t, ht, rfl⟩, rfl⟩
        refine ⟨t, ht, ?_⟩
        have hder : deriv (fun τ ↦ lam • γ τ) t = lam • deriv γ t :=
          ((hdiff t ht).hasDerivAt.const_smul lam).deriv
        rw [tangentVec_def, tangentVec_def, hder, norm_smul, Real.norm_eq_abs, mul_inv,
          smul_eq_mul]
    rw [himg, Set.image_smul]
    exact Real.sSup_smul_of_nonneg (inv_nonneg.mpr (abs_nonneg lam))
      ((fun t ↦ (‖tangentVec γ t‖)⁻¹) '' Set.Icc 0 L)
  rw [curveOpenAngleThresh, curveOpenAngleThresh, hl2, hinv]
  exact openAngleThresh_scale_invariant hlam N

/-- Discrete quadrature `L^2` squared sum `∑ x_j^2 w_j + ∑ y_j^2 w_j` (`eq:delta1`–`eq:delta2`). -/
def discL2SqSum {N : ℕ} (wQuad x y : Fin N → ℝ) : ℝ :=
  ∑ j : Fin N, x j ^ 2 * wQuad j + ∑ j : Fin N, y j ^ 2 * wQuad j

/-- Discrete quadrature speed threshold (`eq:delta2`, line 1468). -/
def discOpenSpeedThresh (eps : ℝ) {N : ℕ} (wQuad x y : Fin N → ℝ) : ℝ :=
  openDiffErr eps N (discL2SqSum wQuad x y)

/-- Discrete quadrature open-curve angle threshold matching the literal printed formula in
`eq:delta1` (line 1456, retaining the quadrature weight `wQuad j` inside the denominator root). -/
def discOpenAngleThresh (eps : ℝ) {N : ℕ} (wQuad x y dx dy : Fin N → ℝ) : ℝ :=
  if h : 0 < N then
    discOpenSpeedThresh eps wQuad x y /
      (Finset.univ.inf' ⟨⟨0, h⟩, Finset.mem_univ _⟩
        fun j ↦ √(dx j ^ 2 * wQuad j + dy j ^ 2 * wQuad j))
  else 0

/-- Discrete uniform-weight (`w_j = L / N`) closed-curve speed threshold (`§3.7`, lines 1475–1477).
-/
def discClosedSpeedThresh (eps L : ℝ) {N : ℕ} (x y : Fin N → ℝ) : ℝ :=
  closedDiffErr eps N (discL2SqSum (fun _ ↦ L / (N : ℝ)) x y)

/-- Discrete uniform-weight (`w_j = L / N`) closed-curve angle threshold matching `eq:delta1` and
`§3.7` (lines 1475–1477, retaining `w_j = L / N` inside the denominator square root). -/
def discClosedAngleThresh (eps L : ℝ) {N : ℕ} (x y dx dy : Fin N → ℝ) : ℝ :=
  if h : 0 < N then
    let wQuad : Fin N → ℝ := fun _ ↦ L / (N : ℝ)
    discClosedSpeedThresh eps L x y /
      (Finset.univ.inf' ⟨⟨0, h⟩, Finset.mem_univ _⟩
        fun j ↦ √(dx j ^ 2 * wQuad j + dy j ^ 2 * wQuad j))
  else 0

/-- Count of centered Fourier modes `k ∈ centeredFreqs N` with `delta < ‖ĉ k‖`. -/
def countCenteredModesAbove (N : ℕ) (delta : ℝ) (ĉ : ℤ → ℂ) : ℕ :=
  ((centeredFreqs N).filter fun k : ℤ ↦ delta < ‖ĉ k‖).card

/-- Closed-curve §3.7 termination criterion on centered Fourier coefficients `(θ̃Hat, sHat)`. -/
def SatisfiesClosedTermination (N : ℕ) (deltaTheta deltaSpeed nThreshTheta nThreshSpeed : ℝ)
    (ĉTheta ĉSpeed : ℤ → ℂ) : Prop :=
  (countCenteredModesAbove N deltaTheta ĉTheta : ℝ) ≤ nThreshTheta ∧
    (countCenteredModesAbove N deltaSpeed ĉSpeed : ℝ) ≤ nThreshSpeed

theorem satisfiesClosedTermination_of_tail_le {N : ℕ}
    {deltaTheta deltaSpeed : ℝ} {K₁ K₂ : ℕ} (ĉTheta ĉSpeed : ℤ → ℂ)
    (h1 : ∀ k ∈ centeredFreqs N, K₁ ≤ k.natAbs → ‖ĉTheta k‖ ≤ deltaTheta)
    (h2 : ∀ k ∈ centeredFreqs N, K₂ ≤ k.natAbs → ‖ĉSpeed k‖ ≤ deltaSpeed) :
    SatisfiesClosedTermination N deltaTheta deltaSpeed ((2 * K₁ : ℕ) : ℝ) ((2 * K₂ : ℕ) : ℝ)
      ĉTheta ĉSpeed := by
  have hcount : ∀ {K : ℕ} (ĉ : ℤ → ℂ) {delta : ℝ},
      (∀ k ∈ centeredFreqs N, K ≤ k.natAbs → ‖ĉ k‖ ≤ delta) →
      (countCenteredModesAbove N delta ĉ : ℝ) ≤ ((2 * K : ℕ) : ℝ) := by
    intro K ĉ delta htail
    have hsub : ((centeredFreqs N).filter fun k : ℤ ↦ delta < ‖ĉ k‖) ⊆
        Finset.Ico (-(K : ℤ)) (K : ℤ) := by
      intro k hk
      simp only [Finset.mem_filter, Finset.mem_Ico] at hk ⊢
      by_contra hnot
      have hge : K ≤ k.natAbs := by omega
      exact absurd (htail k hk.1 hge) (not_le.mpr hk.2)
    have hcard : (Finset.Ico (-(K : ℤ)) (K : ℤ)).card = 2 * K := by rw [Int.card_Ico]; omega
    exact_mod_cast (Finset.card_le_card hsub).trans hcard.le
  exact ⟨hcount ĉTheta h1, hcount ĉSpeed h2⟩

/-- Concrete open-curve §3.7 termination predicate wired to `openSpectralTangent` and
`modeCountThreshold`. -/
def openCurveSatisfiesTermination (eps : ℝ) (nCoefs : ℕ) (L : ℝ) {N : ℕ} (hN : 2 ≤ N)
    (γ : ℝ → EuclideanSpace ℝ (Fin 2)) : Prop :=
  let δθ := curveOpenAngleThresh eps N L γ
  let δs := curveOpenSpeedThresh eps N L γ
  let rep := openSpectralTangent L hN γ
  SatisfiesTermination δθ δs (modeCountThreshold eps δθ (nCoefs : ℝ))
    (modeCountThreshold eps δs (nCoefs : ℝ)) rep.1 rep.2

/-- Concrete closed-curve §3.7 termination predicate wired to `closedSpectralTangent` and
`modeCountThreshold`. -/
def closedCurveSatisfiesTermination (eps : ℝ) (nCoefs : ℕ) (L : ℝ) {N : ℕ} (hN : 2 ≤ N)
    (γ : ℝ → EuclideanSpace ℝ (Fin 2)) : Prop :=
  let δθ := curveClosedAngleThresh eps N L γ
  let δs := curveClosedSpeedThresh eps N L γ
  let rep := closedSpectralTangent L N hN γ
  SatisfiesClosedTermination N δθ δs (modeCountThreshold eps δθ (nCoefs : ℝ))
    (modeCountThreshold eps δs (nCoefs : ℝ)) rep.1 rep.2

/-- Step 4 `nCoefs`-truncated `(x, y)` Chebyshev coefficients of `γ` (`§3.8`, lines 1544–1547). -/
def truncateOpenCurveCoeffs (nCoefs : ℕ) (L : ℝ) {N : ℕ} (hN : 2 ≤ N)
    (γ : ℝ → EuclideanSpace ℝ (Fin 2)) : (Fin nCoefs → ℝ) × (Fin nCoefs → ℝ) :=
  let xHat := openSpectralXCoeffs L hN γ
  let yHat := openSpectralYCoeffs L hN γ
  (fun k ↦ if hk : k.val < N then xHat ⟨k.val, hk⟩ else 0,
   fun k ↦ if hk : k.val < N then yHat ⟨k.val, hk⟩ else 0)

/-- Uniform `(N - nCoefs) * eps` approximation bound on `[0, L]` between the full `N`-term and
`nCoefs`-truncated Chebyshev expansions of `x(t)` and `y(t)`. -/
theorem truncateOpenCurveCoeffs_uniform_bound {nCoefs N : ℕ} (hN : 2 ≤ N) (hn : nCoefs ≤ N)
    {L eps : ℝ} (hL : 0 < L) (γ : ℝ → EuclideanSpace ℝ (Fin 2))
    (htailX : ∀ k : Fin N, nCoefs ≤ k.val → |openSpectralXCoeffs L hN γ k| ≤ eps)
    (htailY : ∀ k : Fin N, nCoefs ≤ k.val → |openSpectralYCoeffs L hN γ k| ≤ eps)
    {t : ℝ} (ht : t ∈ Set.Icc 0 L) :
    let trunc := truncateOpenCurveCoeffs nCoefs L hN γ
    |chebyshevExpansionInterval L (openSpectralXCoeffs L hN γ) t -
        chebyshevExpansionInterval L trunc.1 t| ≤ ((N - nCoefs : ℕ) : ℝ) * eps ∧
      |chebyshevExpansionInterval L (openSpectralYCoeffs L hN γ) t -
        chebyshevExpansionInterval L trunc.2 t| ≤ ((N - nCoefs : ℕ) : ℝ) * eps := by
  have hbound : ∀ (c : Fin N → ℝ), (∀ k : Fin N, nCoefs ≤ k.val → |c k| ≤ eps) →
      |chebyshevExpansionInterval L c t -
        chebyshevExpansionInterval L (fun k : Fin nCoefs ↦
          if hk : k.val < N then c ⟨k.val, hk⟩ else 0) t| ≤ ((N - nCoefs : ℕ) : ℝ) * eps := by
    intro c htail
    set u := toUnitInterval L t
    have hu : u ∈ Set.Icc (-1 : ℝ) 1 := (toUnitInterval_mem_Icc_iff hL).mpr ht
    have hT : ∀ m : ℕ, |(Polynomial.Chebyshev.T ℝ (m : ℤ)).eval u| ≤ 1 := fun m ↦ by
      rw [eval_T_eq_cos_arccos_Icc m hu]; exact Real.abs_cos_le_one _
    rw [chebyshevExpansionInterval_def, chebyshevExpansionInterval_def,
      chebyshevExpansion_eq_sum, chebyshevExpansion_eq_sum]
    have htr : (∑ k : Fin nCoefs, (if hk : k.val < N then c ⟨k.val, hk⟩ else 0) *
          (Polynomial.Chebyshev.T ℝ (k.val : ℤ)).eval u) =
        ∑ k ∈ (Finset.univ : Finset (Fin N)).filter (fun k ↦ k.val < nCoefs),
          c k * (Polynomial.Chebyshev.T ℝ (k.val : ℤ)).eval u :=
      Finset.sum_bij (fun (k : Fin nCoefs) _ ↦ ⟨k.val, lt_of_lt_of_le k.isLt hn⟩)
        (fun k _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.isLt⟩)
        (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
        (fun k hk ↦ ⟨⟨k.val, (Finset.mem_filter.mp hk).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
        (fun k _ ↦ by simp [lt_of_lt_of_le k.isLt hn])
    rw [htr, ← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin N))
      (fun k ↦ k.val < nCoefs), add_sub_cancel_left]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hterm : ∀ k ∈ (Finset.univ : Finset (Fin N)).filter (fun k ↦ ¬k.val < nCoefs),
        |c k * (Polynomial.Chebyshev.T ℝ (k.val : ℤ)).eval u| ≤ eps := fun k hk ↦ by
      have hge : nCoefs ≤ k.val := Nat.not_lt.mp (Finset.mem_filter.mp hk).2
      rw [abs_mul]
      have hT1 := hT k.val
      calc |c k| * |(Polynomial.Chebyshev.T ℝ (k.val : ℤ)).eval u|
          ≤ |c k| * 1 := mul_le_mul_of_nonneg_left hT1 (abs_nonneg _)
        _ = |c k| := mul_one _
        _ ≤ eps := htail k hge
    have hcard : ((Finset.univ : Finset (Fin N)).filter (fun k ↦ ¬k.val < nCoefs)).card =
        N - nCoefs := by
      have hbij : ((Finset.univ : Finset (Fin N)).filter (fun k ↦ ¬k.val < nCoefs)).card =
          (Finset.Ico nCoefs N).card :=
        Finset.card_bij (fun k _ ↦ k.val)
          (fun k hk ↦ Finset.mem_Ico.mpr ⟨Nat.not_lt.mp (Finset.mem_filter.mp hk).2, k.isLt⟩)
          (fun _ _ _ _ h ↦ Fin.ext h)
          (fun m hm ↦ ⟨⟨m, (Finset.mem_Ico.mp hm).2⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.not_lt.mpr (Finset.mem_Ico.mp hm).1⟩,
            rfl⟩)
      rw [hbij, Nat.card_Ico]
    calc ∑ k ∈ (Finset.univ : Finset (Fin N)).filter (fun k ↦ ¬k.val < nCoefs),
          |c k * (Polynomial.Chebyshev.T ℝ (k.val : ℤ)).eval u|
        ≤ ∑ _k ∈ (Finset.univ : Finset (Fin N)).filter (fun k ↦ ¬k.val < nCoefs), eps :=
          Finset.sum_le_sum hterm
      _ = ((N - nCoefs : ℕ) : ℝ) * eps := by rw [Finset.sum_const, hcard, nsmul_eq_mul]
  exact ⟨hbound _ htailX, hbound _ htailY⟩

/-- Step 4 `nCoefs`-truncated lowest-frequency `(x, y)` centered Fourier coefficients of `γ`
(`§3.8`, lines 1544–1547). -/
def truncateClosedCurveCoeffs (nCoefs : ℕ) (L : ℝ) (N : ℕ)
    (γ : ℝ → EuclideanSpace ℝ (Fin 2)) : (ℤ → ℂ) × (ℤ → ℂ) :=
  let xHat := closedSpectralXCoeffs L N γ
  let yHat := closedSpectralYCoeffs L N γ
  (fun k ↦ if k ∈ centeredFreqs nCoefs ∧ k ∈ centeredFreqs N then xHat k else 0,
   fun k ↦ if k ∈ centeredFreqs nCoefs ∧ k ∈ centeredFreqs N then yHat k else 0)

/-- Uniform `(N - nCoefs) * eps` approximation bound on `ℝ` between the full `N`-term and
`nCoefs`-truncated centered Fourier expansions of `x(t)` and `y(t)`. -/
theorem truncateClosedCurveCoeffs_uniform_bound {nCoefs N : ℕ} (hn : nCoefs ≤ N)
    (L : ℝ) {eps : ℝ} (γ : ℝ → EuclideanSpace ℝ (Fin 2))
    (htailX : ∀ k ∈ centeredFreqs N \ centeredFreqs nCoefs, ‖closedSpectralXCoeffs L N γ k‖ ≤ eps)
    (htailY : ∀ k ∈ centeredFreqs N \ centeredFreqs nCoefs, ‖closedSpectralYCoeffs L N γ k‖ ≤ eps)
    (t : ℝ) :
    let trunc := truncateClosedCurveCoeffs nCoefs L N γ
    |(trigInterp N L (closedSpectralXCoeffs L N γ) t).re -
        (trigInterp nCoefs L trunc.1 t).re| ≤ ((N - nCoefs : ℕ) : ℝ) * eps ∧
      |(trigInterp N L (closedSpectralYCoeffs L N γ) t).re -
        (trigInterp nCoefs L trunc.2 t).re| ≤ ((N - nCoefs : ℕ) : ℝ) * eps := by
  have hsub : centeredFreqs nCoefs ⊆ centeredFreqs N := fun k hk ↦ by
    rw [mem_centeredFreqs_iff] at hk ⊢; omega
  have hbound : ∀ (c : ℤ → ℂ), (∀ k ∈ centeredFreqs N \ centeredFreqs nCoefs, ‖c k‖ ≤ eps) →
      |(trigInterp N L c t).re -
        (trigInterp nCoefs L (fun k ↦ if k ∈ centeredFreqs nCoefs ∧ k ∈ centeredFreqs N
          then c k else 0) t).re| ≤ ((N - nCoefs : ℕ) : ℝ) * eps := by
    intro c htail
    have htr : trigInterp nCoefs L (fun k ↦ if k ∈ centeredFreqs nCoefs ∧ k ∈ centeredFreqs N
          then c k else 0) t =
        ∑ k ∈ centeredFreqs nCoefs,
          c k * Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (t : ℂ) / (L : ℂ)) := by
      rw [trigInterp_def]; refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [ite_eq_left_iff.mpr fun nh ↦ absurd ⟨hk, hsub hk⟩ nh]
    rw [← Complex.sub_re, trigInterp_def, htr, ← Finset.sum_sdiff hsub, add_sub_cancel_right]
    refine (Complex.abs_re_le_norm _).trans ((norm_sum_le _ _).trans ?_)
    have hterm : ∀ k ∈ centeredFreqs N \ centeredFreqs nCoefs,
        ‖c k * Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (t : ℂ) / (L : ℂ))‖ ≤ eps :=
      fun k hk ↦ by
        have hexp : ‖Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (t : ℂ) / (L : ℂ))‖ = 1 := by
          rw [show 2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (t : ℂ) / (L : ℂ) =
              ((2 * Real.pi * (k : ℝ) * t / L : ℝ) : ℂ) * Complex.I by push_cast; ring]
          exact Complex.norm_exp_ofReal_mul_I _
        rw [norm_mul, hexp, mul_one]; exact htail k hk
    have hcard : (centeredFreqs N \ centeredFreqs nCoefs).card = N - nCoefs := by
      rw [Finset.card_sdiff_of_subset hsub, card_centeredFreqs, card_centeredFreqs]
    calc ∑ k ∈ centeredFreqs N \ centeredFreqs nCoefs,
          ‖c k * Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (t : ℂ) / (L : ℂ))‖
        ≤ ∑ _k ∈ centeredFreqs N \ centeredFreqs nCoefs, eps := Finset.sum_le_sum hterm
      _ = ((N - nCoefs : ℕ) : ℝ) * eps := by rw [Finset.sum_const, hcard, nsmul_eq_mul]
  exact ⟨hbound _ htailX, hbound _ htailY⟩

/-- Auxiliary step tracker for `runOpenAlgorithmBounded` returning `(nStop, finalCurve)`. -/
def runOpenAlgAux {n : ℕ} (L σ : ℝ) (aSched : ℕ → ℝ) (eps : ℝ) (nCoefs N : ℕ)
    (hN : 2 ≤ N) (t0 : Fin (n + 1) → ℝ) (C : Fin (n + 1) → EuclideanSpace ℝ (Fin 2))
    (γ₀ : ℝ → EuclideanSpace ℝ (Fin 2)) : ℕ → ℕ × (ℝ → EuclideanSpace ℝ (Fin 2))
  | 0 => (0, γ₀)
  | m + 1 =>
      let _ := Classical.propDecidable
      let prev := runOpenAlgAux L σ aSched eps nCoefs N hN t0 C γ₀ m
      if openCurveSatisfiesTermination eps nCoefs L hN prev.2 then prev
      else (prev.1 + 1, openSpectralContinuationStep L σ (aSched prev.1) N hN t0 C prev.2)

/-- Callback-free bounded open-curve algorithm runner (`§3.7`, `§3.8`): iterates
`openSpectralContinuationStep` up to `nIters` steps, halting at the earliest iterate satisfying
`openCurveSatisfiesTermination` and returning `(nStop, finalCurve, truncatedXYCoeffs)`. -/
def runOpenAlgorithmBounded {n : ℕ} (L σ : ℝ) (aSched : ℕ → ℝ) (eps : ℝ) (nCoefs N : ℕ)
    (hN : 2 ≤ N) (t0 : Fin (n + 1) → ℝ) (C : Fin (n + 1) → EuclideanSpace ℝ (Fin 2))
    (nIters : ℕ) (γ₀ : ℝ → EuclideanSpace ℝ (Fin 2)) :
    ℕ × (ℝ → EuclideanSpace ℝ (Fin 2)) × ((Fin nCoefs → ℝ) × (Fin nCoefs → ℝ)) :=
  let r := runOpenAlgAux L σ aSched eps nCoefs N hN t0 C γ₀ nIters
  (r.1, r.2, truncateOpenCurveCoeffs nCoefs L hN r.2)

theorem runOpenAlgorithmBounded_spec {n : ℕ} {L σ : ℝ} (hL : L ≠ 0) (hσ : 0 < σ)
    (aSched : ℕ → ℝ) (eps : ℝ) (nCoefs N : ℕ) (hN : 2 ≤ N) {t0 : Fin (n + 1) → ℝ}
    (ht : Function.Injective t0) (C : Fin (n + 1) → EuclideanSpace ℝ (Fin 2))
    (nIters : ℕ) (γ₀ : ℝ → EuclideanSpace ℝ (Fin 2)) :
    let res := runOpenAlgorithmBounded L σ aSched eps nCoefs N hN t0 C nIters γ₀
    res.1 ≤ nIters ∧
      res.2.1 = openSpectralContinuationIterate L σ aSched N hN t0 C res.1 γ₀ ∧
      res.2.2 = truncateOpenCurveCoeffs nCoefs L hN res.2.1 ∧
      (openCurveSatisfiesTermination eps nCoefs L hN res.2.1 ∨ res.1 = nIters) ∧
      (1 ≤ res.1 → ContDiff ℝ ∞ res.2.1 ∧ ∀ i : Fin (n + 1), res.2.1 (t0 i) = C i) := by
  have haux : ∀ m,
      let r := runOpenAlgAux L σ aSched eps nCoefs N hN t0 C γ₀ m
      r.1 ≤ m ∧ r.2 = openSpectralContinuationIterate L σ aSched N hN t0 C r.1 γ₀ ∧
        (openCurveSatisfiesTermination eps nCoefs L hN r.2 ∨ r.1 = m) := by
    intro m; induction m with
    | zero => simp [runOpenAlgAux]
    | succ m ih =>
      classical
      dsimp only [runOpenAlgAux]
      rcases ih with ⟨hle, heq, hterm⟩
      split_ifs with hstop
      · exact ⟨Nat.le_succ_of_le hle, heq, Or.inl hstop⟩
      · have hm : (runOpenAlgAux L σ aSched eps nCoefs N hN t0 C γ₀ m).1 = m :=
          hterm.resolve_left hstop
        refine ⟨Nat.succ_le_succ hle, ?_, Or.inr (by omega)⟩
        rw [hm, heq, hm, openSpectralContinuationIterate_succ]
  dsimp only [runOpenAlgorithmBounded]
  rcases haux nIters with ⟨hle, heq, hterm⟩
  refine ⟨hle, heq, rfl, hterm, fun h1 ↦ ?_⟩
  rw [heq]
  exact openSpectralContinuationIterate_spec hL hσ aSched N hN ht C γ₀ h1

/-- Auxiliary step tracker for `runClosedAlgorithmBounded` returning `(nStop, finalCurve)`. -/
def runClosedAlgAux {n : ℕ} (L σ : ℝ) (aSched : ℕ → ℝ) (eps : ℝ) (nCoefs N : ℕ)
    (hN : 2 ≤ N) (t0 : Fin (n + 1) → ℝ) (C : Fin (n + 1) → EuclideanSpace ℝ (Fin 2))
    (γ₀ : ℝ → EuclideanSpace ℝ (Fin 2)) : ℕ → ℕ × (ℝ → EuclideanSpace ℝ (Fin 2))
  | 0 => (0, γ₀)
  | m + 1 =>
      let _ := Classical.propDecidable
      let prev := runClosedAlgAux L σ aSched eps nCoefs N hN t0 C γ₀ m
      if closedCurveSatisfiesTermination eps nCoefs L hN prev.2 then prev
      else (prev.1 + 1, closedSpectralContinuationStep L σ (aSched prev.1) N hN t0 C prev.2)

/-- Callback-free bounded closed-curve algorithm runner (`§3.7`, `§3.8`): iterates
`closedSpectralContinuationStep` up to `nIters` steps, halting at the earliest iterate satisfying
`closedCurveSatisfiesTermination` and returning `(nStop, finalCurve, truncatedXYCoeffs)`. -/
def runClosedAlgorithmBounded {n : ℕ} (L σ : ℝ) (aSched : ℕ → ℝ) (eps : ℝ) (nCoefs N : ℕ)
    (hN : 2 ≤ N) (t0 : Fin (n + 1) → ℝ) (C : Fin (n + 1) → EuclideanSpace ℝ (Fin 2))
    (nIters : ℕ) (γ₀ : ℝ → EuclideanSpace ℝ (Fin 2)) :
    ℕ × (ℝ → EuclideanSpace ℝ (Fin 2)) × ((ℤ → ℂ) × (ℤ → ℂ)) :=
  let r := runClosedAlgAux L σ aSched eps nCoefs N hN t0 C γ₀ nIters
  (r.1, r.2, truncateClosedCurveCoeffs nCoefs L N r.2)

theorem runClosedAlgorithmBounded_spec {n : ℕ} {L σ : ℝ} (hL : 0 < L) (hσ : 0 < σ)
    (aSched : ℕ → ℝ) (eps : ℝ) (nCoefs N : ℕ) (hN : 2 ≤ N) {t0 : Fin (n + 1) → ℝ}
    (ht_mod : ∀ i j : Fin (n + 1), i ≠ j → ∀ k : ℤ, (t0 i - t0 j) / L ≠ (k : ℝ))
    (C : Fin (n + 1) → EuclideanSpace ℝ (Fin 2)) (nIters : ℕ)
    (γ₀ : ℝ → EuclideanSpace ℝ (Fin 2)) :
    let res := runClosedAlgorithmBounded L σ aSched eps nCoefs N hN t0 C nIters γ₀
    res.1 ≤ nIters ∧
      res.2.1 = closedSpectralContinuationIterate L σ aSched N hN t0 C res.1 γ₀ ∧
      res.2.2 = truncateClosedCurveCoeffs nCoefs L N res.2.1 ∧
      (closedCurveSatisfiesTermination eps nCoefs L hN res.2.1 ∨ res.1 = nIters) ∧
      (1 ≤ res.1 → ContDiff ℝ ∞ res.2.1 ∧ Function.Periodic res.2.1 L ∧
        res.2.1 0 = res.2.1 L ∧ ∀ i : Fin (n + 1), res.2.1 (t0 i) = C i) := by
  have haux : ∀ m,
      let r := runClosedAlgAux L σ aSched eps nCoefs N hN t0 C γ₀ m
      r.1 ≤ m ∧ r.2 = closedSpectralContinuationIterate L σ aSched N hN t0 C r.1 γ₀ ∧
        (closedCurveSatisfiesTermination eps nCoefs L hN r.2 ∨ r.1 = m) := by
    intro m; induction m with
    | zero => simp [runClosedAlgAux]
    | succ m ih =>
      classical
      dsimp only [runClosedAlgAux]
      rcases ih with ⟨hle, heq, hterm⟩
      split_ifs with hstop
      · exact ⟨Nat.le_succ_of_le hle, heq, Or.inl hstop⟩
      · have hm : (runClosedAlgAux L σ aSched eps nCoefs N hN t0 C γ₀ m).1 = m :=
          hterm.resolve_left hstop
        refine ⟨Nat.succ_le_succ hle, ?_, Or.inr (by omega)⟩
        rw [hm, heq, hm, closedSpectralContinuationIterate_succ]
  dsimp only [runClosedAlgorithmBounded]
  rcases haux nIters with ⟨hle, heq, hterm⟩
  refine ⟨hle, heq, rfl, hterm, fun h1 ↦ ?_⟩
  rw [heq]
  exact closedSpectralContinuationIterate_spec hL hσ aSched N hN ht_mod C γ₀ h1

/-- Callback-free bounded runner for the curve-feedback open continuation state
(`openContinuationStep`) halting via `openCurveSatisfiesTermination`. -/
def runOpenContinuationBounded {n : ℕ} (L σ : ℝ) (aSched : ℕ → ℝ) (eps : ℝ) (nCoefs N : ℕ)
    (hN : 2 ≤ N) (t0 : Fin (n + 1) → ℝ) (C : Fin (n + 1) → EuclideanSpace ℝ (Fin 2))
    (maxIters : ℕ) (st₀ : ContinuationState) : ℕ × ContinuationState :=
  match maxIters with
  | 0 => (0, st₀)
  | m + 1 =>
      let _ := Classical.propDecidable
      let prev := runOpenContinuationBounded L σ aSched eps nCoefs N hN t0 C m st₀
      if openCurveSatisfiesTermination eps nCoefs L hN prev.2.curve then prev
      else (prev.1 + 1, openContinuationStep L σ (aSched prev.1) N hN t0 C prev.2)

theorem runOpenContinuationBounded_spec {n : ℕ} {L σ : ℝ} (hL : 0 ≤ L) (hL_ne : L ≠ 0)
    (hσ : 0 < σ) (aSched : ℕ → ℝ) (eps : ℝ) (nCoefs N : ℕ) (hN : 2 ≤ N)
    {t0 : Fin (n + 1) → ℝ} (ht : Function.Injective t0)
    (C : Fin (n + 1) → EuclideanSpace ℝ (Fin 2)) (maxIters : ℕ) (st₀ : ContinuationState) :
    let res := runOpenContinuationBounded L σ aSched eps nCoefs N hN t0 C maxIters st₀
    res.1 ≤ maxIters ∧
      res.2 = openContinuationIterate L σ aSched N hN t0 C res.1 st₀ ∧
      (openCurveSatisfiesTermination eps nCoefs L hN res.2.curve ∨ res.1 = maxIters) ∧
      (1 ≤ res.1 → ContDiff ℝ ∞ res.2.curve ∧ ∀ i : Fin (n + 1), res.2.curve (t0 i) = C i) := by
  have haux : ∀ m,
      let res := runOpenContinuationBounded L σ aSched eps nCoefs N hN t0 C m st₀
      res.1 ≤ m ∧ res.2 = openContinuationIterate L σ aSched N hN t0 C res.1 st₀ ∧
        (openCurveSatisfiesTermination eps nCoefs L hN res.2.curve ∨ res.1 = m) := by
    intro m; induction m with
    | zero =>
        change (0 : ℕ) ≤ 0 ∧ st₀ = openContinuationIterate L σ aSched N hN t0 C 0 st₀ ∧ _
        exact ⟨le_rfl, (openContinuationIterate_zero L σ aSched N hN t0 C st₀).symm, Or.inr rfl⟩
    | succ m ih =>
      classical
      dsimp only [runOpenContinuationBounded]
      rcases ih with ⟨hle, heq, hterm⟩
      split_ifs with hstop
      · exact ⟨Nat.le_succ_of_le hle, heq, Or.inl hstop⟩
      · have hm : (runOpenContinuationBounded L σ aSched eps nCoefs N hN t0 C m st₀).1 = m :=
          hterm.resolve_left hstop
        refine ⟨Nat.succ_le_succ hle, ?_, Or.inr (by omega)⟩
        rw [hm, heq, hm, openContinuationIterate_succ]
  rcases haux maxIters with ⟨hle, heq, hterm⟩
  refine ⟨hle, heq, hterm, fun h1 ↦ ?_⟩
  rw [heq]
  have hsp := openContinuationIterate_spec hL hL_ne hσ aSched N hN ht C st₀ h1
  exact ⟨hsp.1, hsp.2.2.2⟩

/-- Callback-free bounded runner for the curve-feedback closed continuation state
(`closedContinuationStep`) halting via `closedCurveSatisfiesTermination`. -/
def runClosedContinuationBounded {n : ℕ} (L σ : ℝ) (aSched : ℕ → ℝ) (eps : ℝ) (nCoefs N : ℕ)
    (hN : 2 ≤ N) (t0 : Fin (n + 1) → ℝ) (C : Fin (n + 1) → EuclideanSpace ℝ (Fin 2))
    (maxIters : ℕ) (st₀ : ContinuationState) : ℕ × ContinuationState :=
  match maxIters with
  | 0 => (0, st₀)
  | m + 1 =>
      let _ := Classical.propDecidable
      let prev := runClosedContinuationBounded L σ aSched eps nCoefs N hN t0 C m st₀
      if closedCurveSatisfiesTermination eps nCoefs L hN prev.2.curve then prev
      else (prev.1 + 1, closedContinuationStep L σ (aSched prev.1) N t0 C prev.2)

theorem runClosedContinuationBounded_spec {n : ℕ} {L σ : ℝ} (hL : 0 < L) (hσ : 0 < σ)
    (aSched : ℕ → ℝ) (eps : ℝ) (nCoefs N : ℕ) (hN : 2 ≤ N) {t0 : Fin (n + 1) → ℝ}
    (ht_mod : ∀ i j : Fin (n + 1), i ≠ j → ∀ k : ℤ, (t0 i - t0 j) / L ≠ (k : ℝ))
    (C : Fin (n + 1) → EuclideanSpace ℝ (Fin 2)) (maxIters : ℕ) (st₀ : ContinuationState) :
    let res := runClosedContinuationBounded L σ aSched eps nCoefs N hN t0 C maxIters st₀
    res.1 ≤ maxIters ∧
      res.2 = closedContinuationIterate L σ aSched N t0 C res.1 st₀ ∧
      (closedCurveSatisfiesTermination eps nCoefs L hN res.2.curve ∨ res.1 = maxIters) ∧
      (1 ≤ res.1 → ContDiff ℝ ∞ res.2.curve ∧ Function.Periodic res.2.curve L ∧
        res.2.curve 0 = res.2.curve L ∧ ∀ i : Fin (n + 1), res.2.curve (t0 i) = C i) := by
  have haux : ∀ m,
      let res := runClosedContinuationBounded L σ aSched eps nCoefs N hN t0 C m st₀
      res.1 ≤ m ∧ res.2 = closedContinuationIterate L σ aSched N t0 C res.1 st₀ ∧
        (closedCurveSatisfiesTermination eps nCoefs L hN res.2.curve ∨ res.1 = m) := by
    intro m; induction m with
    | zero =>
        change (0 : ℕ) ≤ 0 ∧ st₀ = closedContinuationIterate L σ aSched N t0 C 0 st₀ ∧ _
        exact ⟨le_rfl, (closedContinuationIterate_zero L σ aSched N t0 C st₀).symm, Or.inr rfl⟩
    | succ m ih =>
      classical
      dsimp only [runClosedContinuationBounded]
      rcases ih with ⟨hle, heq, hterm⟩
      split_ifs with hstop
      · exact ⟨Nat.le_succ_of_le hle, heq, Or.inl hstop⟩
      · have hm : (runClosedContinuationBounded L σ aSched eps nCoefs N hN t0 C m st₀).1 = m :=
          hterm.resolve_left hstop
        refine ⟨Nat.succ_le_succ hle, ?_, Or.inr (by omega)⟩
        rw [hm, heq, hm, closedContinuationIterate_succ]
  rcases haux maxIters with ⟨hle, heq, hterm⟩
  refine ⟨hle, heq, hterm, fun h1 ↦ ?_⟩
  rw [heq]
  have hsp := closedContinuationIterate_spec hL hσ aSched N ht_mod C st₀ h1
  exact ⟨hsp.1, hsp.2.1, hsp.2.2.1, hsp.2.2.2.2.2.2⟩

end CurveTerminationAndRunners

end Papers.arxiv_2301_04241

