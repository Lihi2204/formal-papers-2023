module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leokadia Bialas-Ciez, Dimitri Jordan Kenne,
   Alvise Sommariva, Marco Vianello, "Chebyshev admissible meshes and Lebesgue constants of
   complex polynomial projections", arXiv:2311.06511 (arXiv:2311.06511v1),
   https://arxiv.org/abs/2311.06511v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.Approximation.OuterBoundary
public import PaperLib.NumericalAnalysis.Approximation.SubperiodicTrig

/-!
# Core Definitions for Chebyshev Admissible Meshes and Complex Polynomial Projections

This module defines the core mathematical objects of `arXiv:2311.06511v1` under standard Lean
axioms, built on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers:

* Polynomially determining planar sets `IsPolynomiallyDetermining`, degree-`n` norming subsets
  `IsDegreeLENorming`, admissible polynomial meshes `IsAdmissibleMesh`, and optimal (`α = 1`)
  admissible polynomial meshes `IsOptimalAdmissibleMesh`.
* Univariate Chebyshev zero and extrema node families `ChebyshevNodeKind` and `chebyshevNodes`,
  together with the algebraic (`algIntervalMesh`, `algChebyshevMesh`) and subperiodic
  trigonometric (`trigIntervalMesh`, `trigChebyshevMesh`) interval meshes $X_\nu^m$.
* Parametric algebraic and trigonometric complex curves (`algCurveImage`, `algCurveMesh`,
  `trigCurveImage`, `trigCurveMesh`, `ParametricArc`, `IsParametricArc`,
  `IsNonconstantOnInterval`) and finite piecewise-arc unions (`piecewiseCurveImage`,
  `piecewiseChebyshevMesh`).
* Discrete mesh barycenters `meshBarycenter`, mesh radii `meshRadius`, shifted and scaled
  monomial bases `meshShiftedScaledBasis`, and the explicit parametric curves from the numerical
  benchmark domains (`cardioidCurve`, `torpedoCurve`).

## Main declarations

* `Papers.arxiv_2311_06511.IsPolynomiallyDetermining`,
  `Papers.arxiv_2311_06511.IsDegreeLENorming`,
  `Papers.arxiv_2311_06511.IsAdmissibleMesh`,
  `Papers.arxiv_2311_06511.IsOptimalAdmissibleMesh`
* `Papers.arxiv_2311_06511.ChebyshevNodeKind`,
  `Papers.arxiv_2311_06511.chebyshevNodes`,
  `Papers.arxiv_2311_06511.algIntervalMesh`,
  `Papers.arxiv_2311_06511.trigIntervalMesh`,
  `Papers.arxiv_2311_06511.algChebyshevMesh`,
  `Papers.arxiv_2311_06511.trigChebyshevMesh`
* `Papers.arxiv_2311_06511.algCurveImage`,
  `Papers.arxiv_2311_06511.algCurveMesh`,
  `Papers.arxiv_2311_06511.trigCurveImage`,
  `Papers.arxiv_2311_06511.trigCurveMesh`,
  `Papers.arxiv_2311_06511.ParametricArc`,
  `Papers.arxiv_2311_06511.piecewiseCurveImage`,
  `Papers.arxiv_2311_06511.piecewiseChebyshevMesh`
* `Papers.arxiv_2311_06511.meshBarycenter`,
  `Papers.arxiv_2311_06511.meshRadius`,
  `Papers.arxiv_2311_06511.meshShiftedScaledBasis`,
  `Papers.arxiv_2311_06511.cardioidCurve`,
  `Papers.arxiv_2311_06511.torpedoCurve`

## Source correspondence

`main.tex` (`arXiv:2311.06511v1`):
* `\label{am}` (`main.tex:114-120`): `IsPolynomiallyDetermining`, `IsDegreeLENorming`,
  `IsAdmissibleMesh`, `IsOptimalAdmissibleMesh`.
* `\label{mesh}`, `\label{trig}` (`main.tex:128-146`): `ChebyshevNodeKind`,
  `chebyshevNodes`, `algIntervalMesh`, `trigIntervalMesh`, `algChebyshevMesh`,
  `trigChebyshevMesh`.
* `\label{pmesh1}`, `\label{union}` (`main.tex:171-196`): `algCurveImage`, `algCurveMesh`,
  `trigCurveImage`, `trigCurveMesh`, `ParametricArc`, `piecewiseCurveImage`,
  `piecewiseChebyshevMesh`.
* Section 2 (`main.tex:327-399`): `meshBarycenter`, `meshRadius`, `meshShiftedScaledBasis`,
  `cardioidCurve`, `torpedoCurve`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2311_06511

open Bornology Metric Set Filter Topology Polynomial.Chebyshev
open scoped Polynomial

/-! ### 1. Polynomially Determining Sets and Admissible Polynomial Meshes -/

/-- A planar subset `K ⊆ ℂ` is **polynomially determining** if every complex polynomial `p : ℂ[X]`
vanishing identically on `K` is the zero polynomial. -/
def IsPolynomiallyDetermining (K : Set ℂ) : Prop :=
  ∀ p : ℂ[X], (∀ z ∈ K, p.eval z = 0) → p = 0

/-- Definitional unfolding of `IsPolynomiallyDetermining`. -/
theorem isPolynomiallyDetermining_def (K : Set ℂ) :
    IsPolynomiallyDetermining K ↔ ∀ p : ℂ[X], (∀ z ∈ K, p.eval z = 0) → p = 0 :=
  Iff.rfl

@[simp, grind =]
theorem isPolynomiallyDetermining_iff {K : Set ℂ} :
    IsPolynomiallyDetermining K ↔ ∀ p : ℂ[X], (∀ z ∈ K, p.eval z = 0) → p = 0 :=
  Iff.rfl

/-- Every polynomially determining subset of `ℂ` is infinite. -/
theorem IsPolynomiallyDetermining.infinite {K : Set ℂ}
    (hK : IsPolynomiallyDetermining K) : K.Infinite := by
  by_contra hfin
  rw [Set.not_infinite] at hfin
  let q : ℂ[X] := ∏ w ∈ hfin.toFinset, (Polynomial.X - Polynomial.C w)
  have hq_monic : q.Monic :=
    Polynomial.monic_prod_of_monic _ _ fun w _ ↦ Polynomial.monic_X_sub_C w
  refine hq_monic.ne_zero (hK q fun z hz ↦ ?_)
  rw [Polynomial.eval_prod]
  exact Finset.prod_eq_zero (hfin.mem_toFinset.mpr hz) (by simp)

/-- Every infinite subset of `ℂ` is polynomially determining. -/
theorem isPolynomiallyDetermining_of_infinite {K : Set ℂ} (hK : K.Infinite) :
    IsPolynomiallyDetermining K := fun p hp ↦
  p.eq_of_infinite_eval_eq 0 (hK.mono fun z hz ↦ by simpa using hp z hz)

/-- A subset `K ⊆ ℂ` is polynomially determining if and only if `K` is infinite. -/
theorem isPolynomiallyDetermining_iff_infinite {K : Set ℂ} :
    IsPolynomiallyDetermining K ↔ K.Infinite :=
  ⟨IsPolynomiallyDetermining.infinite, isPolynomiallyDetermining_of_infinite⟩

/-- Every polynomially determining subset of `ℂ` is nonempty. -/
theorem IsPolynomiallyDetermining.nonempty {K : Set ℂ}
    (hK : IsPolynomiallyDetermining K) : K.Nonempty :=
  hK.infinite.nonempty

/-- Monotonicity of `IsPolynomiallyDetermining` under set inclusion. -/
theorem IsPolynomiallyDetermining.mono {K₁ K₂ : Set ℂ}
    (h₁ : IsPolynomiallyDetermining K₁) (hsub : K₁ ⊆ K₂) :
    IsPolynomiallyDetermining K₂ :=
  fun p hp ↦ h₁ p fun z hz ↦ hp z (hsub hz)

/-- A finite subset `Z ⊆ K` is **degree-`n` norming** on `K` with constant `c` if `(Z : Set ℂ) ⊆ K`
and `‖p‖_K ≤ c ‖p‖_Z` for every `p ∈ ℙ_n(ℂ)` (`Polynomial.degreeLE ℂ n`). -/
def IsDegreeLENorming (K : Set ℂ) (n : ℕ) (Z : Finset ℂ) (c : ℝ) : Prop :=
  (Z : Set ℂ) ⊆ K ∧
    ∀ p ∈ Polynomial.degreeLE ℂ n,
      Set.supNormOn K p.eval ≤ c * Set.supNormOn (Z : Set ℂ) p.eval

/-- Definitional unfolding of `IsDegreeLENorming`. -/
theorem isDegreeLENorming_def (K : Set ℂ) (n : ℕ) (Z : Finset ℂ) (c : ℝ) :
    IsDegreeLENorming K n Z c ↔
      (Z : Set ℂ) ⊆ K ∧
        ∀ p ∈ Polynomial.degreeLE ℂ n,
          Set.supNormOn K p.eval ≤ c * Set.supNormOn (Z : Set ℂ) p.eval :=
  Iff.rfl

@[simp, grind =]
theorem isDegreeLENorming_iff {K : Set ℂ} {n : ℕ} {Z : Finset ℂ} {c : ℝ} :
    IsDegreeLENorming K n Z c ↔
      (Z : Set ℂ) ⊆ K ∧
        ∀ p ∈ Polynomial.degreeLE ℂ n,
          Set.supNormOn K p.eval ≤ c * Set.supNormOn (Z : Set ℂ) p.eval :=
  Iff.rfl

/-- An **admissible polynomial mesh** of growth exponent `α ≥ 1` and norming constant `c > 0` on a
polynomially determining compact set `K ⊆ ℂ` is a sequence of finite subsets `Z n ⊆ K` (`n ≥ 1`)
satisfying `‖p‖_K ≤ c ‖p‖_{Z n}` for all `p ∈ ℙ_n(ℂ)` and `card(Z n) ≤ C n^α` for some `C > 0`. -/
def IsAdmissibleMesh (K : Set ℂ) (Z : ℕ → Finset ℂ) (c α : ℝ) : Prop :=
  IsCompact K ∧ IsPolynomiallyDetermining K ∧ 0 < c ∧ 1 ≤ α ∧
    (∀ n : ℕ, 1 ≤ n → IsDegreeLENorming K n (Z n) c) ∧
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → ((Z n).card : ℝ) ≤ C * (n : ℝ) ^ α

/-- Definitional unfolding of `IsAdmissibleMesh`. -/
theorem isAdmissibleMesh_def (K : Set ℂ) (Z : ℕ → Finset ℂ) (c α : ℝ) :
    IsAdmissibleMesh K Z c α ↔
      IsCompact K ∧ IsPolynomiallyDetermining K ∧ 0 < c ∧ 1 ≤ α ∧
        (∀ n : ℕ, 1 ≤ n → IsDegreeLENorming K n (Z n) c) ∧
        ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → ((Z n).card : ℝ) ≤ C * (n : ℝ) ^ α :=
  Iff.rfl

@[simp, grind =]
theorem isAdmissibleMesh_iff {K : Set ℂ} {Z : ℕ → Finset ℂ} {c α : ℝ} :
    IsAdmissibleMesh K Z c α ↔
      IsCompact K ∧ IsPolynomiallyDetermining K ∧ 0 < c ∧ 1 ≤ α ∧
        (∀ n : ℕ, 1 ≤ n → IsDegreeLENorming K n (Z n) c) ∧
        ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → ((Z n).card : ℝ) ≤ C * (n : ℝ) ^ α :=
  Iff.rfl

/-- An **optimal admissible polynomial mesh** on `K ⊆ ℂ` is an admissible polynomial mesh of linear
cardinality growth (`α = 1`, i.e. `card(Z n) = O(n)`). -/
def IsOptimalAdmissibleMesh (K : Set ℂ) (Z : ℕ → Finset ℂ) (c : ℝ) : Prop :=
  IsAdmissibleMesh K Z c 1

/-- Definitional unfolding of `IsOptimalAdmissibleMesh`. -/
theorem isOptimalAdmissibleMesh_def (K : Set ℂ) (Z : ℕ → Finset ℂ) (c : ℝ) :
    IsOptimalAdmissibleMesh K Z c ↔ IsAdmissibleMesh K Z c 1 :=
  Iff.rfl

@[simp, grind =]
theorem isOptimalAdmissibleMesh_iff {K : Set ℂ} {Z : ℕ → Finset ℂ} {c : ℝ} :
    IsOptimalAdmissibleMesh K Z c ↔ IsAdmissibleMesh K Z c 1 :=
  Iff.rfl

/-! ### 2. Univariate Chebyshev Node Families and Interval Meshes -/

/-- Choice between the `N` Chebyshev zeros in `(-1, 1)` and the `N + 1` Chebyshev--Lobatto extrema
in `[-1, 1]`. -/
inductive ChebyshevNodeKind : Type
  | zeros
  | extrema
  deriving DecidableEq, Repr

/-- The reference Chebyshev node set `𝒯_N ⊆ [-1, 1]` on `[-1, 1]`: either the `N` Chebyshev zeros
`cos((2j - 1)π/(2N))` (`1 ≤ j ≤ N`) or the `N + 1` Chebyshev extrema `cos(jπ/N)` (`0 ≤ j ≤ N`). -/
noncomputable def chebyshevNodes (kind : ChebyshevNodeKind) (N : ℕ) : Finset ℝ :=
  match kind with
  | .zeros => chebyshevZeroPoints N
  | .extrema => chebyshevExtremaPoints N

/-- Definitional unfolding of `chebyshevNodes`. -/
theorem chebyshevNodes_def (kind : ChebyshevNodeKind) (N : ℕ) :
    chebyshevNodes kind N =
      match kind with
      | .zeros => chebyshevZeroPoints N
      | .extrema => chebyshevExtremaPoints N := by
  rfl

@[simp, grind =]
theorem chebyshevNodes_zeros (N : ℕ) :
    chebyshevNodes .zeros N = chebyshevZeroPoints N := by
  rfl

@[simp, grind =]
theorem chebyshevNodes_extrema (N : ℕ) :
    chebyshevNodes .extrema N = chebyshevExtremaPoints N := by
  rfl

/-- Every point of `chebyshevNodes kind N` lies in `[-1, 1]`. -/
theorem chebyshevNodes_subset_Icc (kind : ChebyshevNodeKind) (N : ℕ) :
    (chebyshevNodes kind N : Set ℝ) ⊆ Set.Icc (-1 : ℝ) 1 := by
  cases kind
  · exact chebyshevZeroPoints_subset_Icc N
  · exact chebyshevExtremaPoints_subset_Icc N

/-- For `N ≥ 1`, `chebyshevNodes kind N` is nonempty. -/
theorem chebyshevNodes_nonempty (kind : ChebyshevNodeKind) {N : ℕ} (hN : 1 ≤ N) :
    (chebyshevNodes kind N).Nonempty := by
  cases kind
  · exact chebyshevZeroPoints_nonempty hN
  · exact chebyshevExtremaPoints_nonempty N

/-- Cardinality bound `card(chebyshevNodes kind N) ≤ N + 1`. -/
theorem card_chebyshevNodes_le (kind : ChebyshevNodeKind) (N : ℕ) :
    (chebyshevNodes kind N).card ≤ N + 1 := by
  cases kind
  · exact (card_chebyshevZeroPoints_le N).trans (Nat.le_succ N)
  · exact card_chebyshevExtremaPoints_le N

/-- Algebraic interval Chebyshev grid `σ_alg(𝒯_N) ⊆ [a, b]` with base parameter `N`. -/
noncomputable def algIntervalMesh (kind : ChebyshevNodeKind) (a b : ℝ) (N : ℕ) : Finset ℝ :=
  (chebyshevNodes kind N).image (affineChebyshevMap a b)

/-- Definitional unfolding of `algIntervalMesh`. -/
theorem algIntervalMesh_def (kind : ChebyshevNodeKind) (a b : ℝ) (N : ℕ) :
    algIntervalMesh kind a b N = (chebyshevNodes kind N).image (affineChebyshevMap a b) := by
  rfl

@[simp, grind =]
theorem mem_algIntervalMesh_iff {kind : ChebyshevNodeKind} {a b : ℝ} {N : ℕ} {t : ℝ} :
    t ∈ algIntervalMesh kind a b N ↔
      ∃ u ∈ chebyshevNodes kind N, affineChebyshevMap a b u = t := by
  rw [algIntervalMesh_def, Finset.mem_image]

/-- Subperiodic trigonometric interval Chebyshev grid `σ_trig(𝒯_N) ⊆ [a, b]` with base parameter
`N`. -/
noncomputable def trigIntervalMesh (kind : ChebyshevNodeKind) (a b : ℝ) (N : ℕ) : Finset ℝ :=
  (chebyshevNodes kind N).image (trigChebyshevMap a b)

/-- Definitional unfolding of `trigIntervalMesh`. -/
theorem trigIntervalMesh_def (kind : ChebyshevNodeKind) (a b : ℝ) (N : ℕ) :
    trigIntervalMesh kind a b N = (chebyshevNodes kind N).image (trigChebyshevMap a b) := by
  rfl

@[simp, grind =]
theorem mem_trigIntervalMesh_iff {kind : ChebyshevNodeKind} {a b : ℝ} {N : ℕ} {t : ℝ} :
    t ∈ trigIntervalMesh kind a b N ↔
      ∃ u ∈ chebyshevNodes kind N, trigChebyshevMap a b u = t := by
  rw [trigIntervalMesh_def, Finset.mem_image]

/-- The algebraic Chebyshev mesh `X_ν^m = σ_alg(𝒯_{⌈mν⌉_+}) ⊆ [a, b]` for degree `ν` and
oversampling parameter `m > 1` (coinciding with `N = mν` when `m ∈ ℕ`). -/
noncomputable def algChebyshevMesh (kind : ChebyshevNodeKind) (a b m : ℝ) (ν : ℕ) : Finset ℝ :=
  algIntervalMesh kind a b ⌈m * (ν : ℝ)⌉₊

/-- Definitional unfolding of `algChebyshevMesh`. -/
theorem algChebyshevMesh_def (kind : ChebyshevNodeKind) (a b m : ℝ) (ν : ℕ) :
    algChebyshevMesh kind a b m ν = algIntervalMesh kind a b ⌈m * (ν : ℝ)⌉₊ := by
  rfl

/-- For integer oversampling factor `m : ℕ`, `algChebyshevMesh` uses exact order `N = m * ν`. -/
@[simp, grind =]
theorem algChebyshevMesh_natCast (kind : ChebyshevNodeKind) (a b : ℝ) (m ν : ℕ) :
    algChebyshevMesh kind a b (m : ℝ) ν = algIntervalMesh kind a b (m * ν) := by
  rw [algChebyshevMesh_def, show (m : ℝ) * (ν : ℝ) = ((m * ν : ℕ) : ℝ) by push_cast; rfl,
    Nat.ceil_natCast]

/-- The subperiodic trigonometric Chebyshev mesh `X_ν^m = σ_trig(𝒯_{⌈2mν⌉_+}) ⊆ [a, b]` for
degree `ν` and oversampling parameter `m > 1` (coinciding with `N = 2mν` when `m ∈ ℕ`). -/
noncomputable def trigChebyshevMesh (kind : ChebyshevNodeKind) (a b m : ℝ) (ν : ℕ) : Finset ℝ :=
  trigIntervalMesh kind a b ⌈2 * m * (ν : ℝ)⌉₊

/-- Definitional unfolding of `trigChebyshevMesh`. -/
theorem trigChebyshevMesh_def (kind : ChebyshevNodeKind) (a b m : ℝ) (ν : ℕ) :
    trigChebyshevMesh kind a b m ν = trigIntervalMesh kind a b ⌈2 * m * (ν : ℝ)⌉₊ := by
  rfl

/-- For integer oversampling factor `m : ℕ`, `trigChebyshevMesh` uses exact order
`N = 2 * m * ν`. -/
@[simp, grind =]
theorem trigChebyshevMesh_natCast (kind : ChebyshevNodeKind) (a b : ℝ) (m ν : ℕ) :
    trigChebyshevMesh kind a b (m : ℝ) ν = trigIntervalMesh kind a b (2 * m * ν) := by
  rw [trigChebyshevMesh_def,
    show 2 * (m : ℝ) * (ν : ℝ) = ((2 * m * ν : ℕ) : ℝ) by push_cast; rfl, Nat.ceil_natCast]

/-! ### 3. Parametric Algebraic and Trigonometric Curves and Piecewise Unions -/

/-- The trace `Γ = {q(t) : t ∈ [a, b]} ⊆ ℂ` of a complex algebraic polynomial curve `q : ℂ[X]` on
`[a, b]`. -/
def algCurveImage (a b : ℝ) (q : ℂ[X]) : Set ℂ :=
  (fun t : ℝ ↦ q.eval (t : ℂ)) '' Set.Icc a b

/-- Definitional unfolding of `algCurveImage`. -/
theorem algCurveImage_def (a b : ℝ) (q : ℂ[X]) :
    algCurveImage a b q = (fun t : ℝ ↦ q.eval (t : ℂ)) '' Set.Icc a b := by
  rfl

@[simp, grind =]
theorem mem_algCurveImage_iff {a b : ℝ} {q : ℂ[X]} {w : ℂ} :
    w ∈ algCurveImage a b q ↔ ∃ t ∈ Set.Icc a b, q.eval (t : ℂ) = w := by
  rfl

/-- The mapped Chebyshev polynomial mesh `Z_n^m(k) = q(X_{nk}^m)` on an algebraic polynomial curve
`q : ℂ[X]` of degree bound `k` on `[a, b]`. -/
noncomputable def algCurveMesh (kind : ChebyshevNodeKind) (a b m : ℝ) (k : ℕ) (q : ℂ[X])
    (n : ℕ) : Finset ℂ :=
  (algChebyshevMesh kind a b m (n * k)).image (fun t : ℝ ↦ q.eval (t : ℂ))

/-- Definitional unfolding of `algCurveMesh`. -/
theorem algCurveMesh_def (kind : ChebyshevNodeKind) (a b m : ℝ) (k : ℕ) (q : ℂ[X]) (n : ℕ) :
    algCurveMesh kind a b m k q n =
      (algChebyshevMesh kind a b m (n * k)).image (fun t : ℝ ↦ q.eval (t : ℂ)) := by
  rfl

/-- The trace `Γ = {z(t) : t ∈ [a, b]} ⊆ ℂ` of a complex trigonometric curve `z : ℝ → ℂ` on
`[a, b]`. -/
def trigCurveImage (a b : ℝ) (z : ℝ → ℂ) : Set ℂ :=
  z '' Set.Icc a b

/-- Definitional unfolding of `trigCurveImage`. -/
theorem trigCurveImage_def (a b : ℝ) (z : ℝ → ℂ) :
    trigCurveImage a b z = z '' Set.Icc a b := by
  rfl

@[simp, grind =]
theorem mem_trigCurveImage_iff {a b : ℝ} {z : ℝ → ℂ} {w : ℂ} :
    w ∈ trigCurveImage a b z ↔ ∃ t ∈ Set.Icc a b, z t = w := by
  rfl

/-- The mapped Chebyshev polynomial mesh `Z_n^m(k) = z(X_{nk}^m)` on a trigonometric polynomial
curve `z : ℝ → ℂ` of degree bound `k` on `[a, b]`. -/
noncomputable def trigCurveMesh (kind : ChebyshevNodeKind) (a b m : ℝ) (k : ℕ) (z : ℝ → ℂ)
    (n : ℕ) : Finset ℂ :=
  (trigChebyshevMesh kind a b m (n * k)).image z

/-- Definitional unfolding of `trigCurveMesh`. -/
theorem trigCurveMesh_def (kind : ChebyshevNodeKind) (a b m : ℝ) (k : ℕ) (z : ℝ → ℂ) (n : ℕ) :
    trigCurveMesh kind a b m k z n = (trigChebyshevMesh kind a b m (n * k)).image z := by
  rfl

/-- A parametric algebraic or trigonometric curve arc in `ℂ`, carrying its parameter interval
`[a, b]`, Chebyshev node family choice, degree bound `k`, and underlying polynomial `q : ℂ[X]` or
trigonometric parametrization `z : ℝ → ℂ`. -/
inductive ParametricArc : Type
  | algebraic (kind : ChebyshevNodeKind) (a b : ℝ) (k : ℕ) (q : ℂ[X])
  | trigonometric (kind : ChebyshevNodeKind) (a b : ℝ) (k : ℕ) (z : ℝ → ℂ)

/-- Left endpoint `a` of a `ParametricArc`. -/
def ParametricArc.leftEnd : ParametricArc → ℝ
  | .algebraic _ a _ _ _ => a
  | .trigonometric _ a _ _ _ => a

@[simp, grind =]
theorem ParametricArc.leftEnd_algebraic (kind : ChebyshevNodeKind) (a b : ℝ) (k : ℕ) (q : ℂ[X]) :
    (ParametricArc.algebraic kind a b k q).leftEnd = a := by
  rfl

@[simp, grind =]
theorem ParametricArc.leftEnd_trigonometric (kind : ChebyshevNodeKind) (a b : ℝ) (k : ℕ)
    (z : ℝ → ℂ) : (ParametricArc.trigonometric kind a b k z).leftEnd = a := by
  rfl

/-- Right endpoint `b` of a `ParametricArc`. -/
def ParametricArc.rightEnd : ParametricArc → ℝ
  | .algebraic _ _ b _ _ => b
  | .trigonometric _ _ b _ _ => b

@[simp, grind =]
theorem ParametricArc.rightEnd_algebraic (kind : ChebyshevNodeKind) (a b : ℝ) (k : ℕ) (q : ℂ[X]) :
    (ParametricArc.algebraic kind a b k q).rightEnd = b := by
  rfl

@[simp, grind =]
theorem ParametricArc.rightEnd_trigonometric (kind : ChebyshevNodeKind) (a b : ℝ) (k : ℕ)
    (z : ℝ → ℂ) : (ParametricArc.trigonometric kind a b k z).rightEnd = b := by
  rfl

/-- Degree bound `k` of a `ParametricArc`. -/
def ParametricArc.degBound : ParametricArc → ℕ
  | .algebraic _ _ _ k _ => k
  | .trigonometric _ _ _ k _ => k

@[simp, grind =]
theorem ParametricArc.degBound_algebraic (kind : ChebyshevNodeKind) (a b : ℝ) (k : ℕ) (q : ℂ[X]) :
    (ParametricArc.algebraic kind a b k q).degBound = k := by
  rfl

@[simp, grind =]
theorem ParametricArc.degBound_trigonometric (kind : ChebyshevNodeKind) (a b : ℝ) (k : ℕ)
    (z : ℝ → ℂ) : (ParametricArc.trigonometric kind a b k z).degBound = k := by
  rfl

/-- Pointwise evaluation `t ↦ z(t)` of a `ParametricArc`. -/
noncomputable def ParametricArc.eval : ParametricArc → ℝ → ℂ
  | .algebraic _ _ _ _ q, t => q.eval (t : ℂ)
  | .trigonometric _ _ _ _ z, t => z t

@[simp, grind =]
theorem ParametricArc.eval_algebraic (kind : ChebyshevNodeKind) (a b : ℝ) (k : ℕ) (q : ℂ[X])
    (t : ℝ) : (ParametricArc.algebraic kind a b k q).eval t = q.eval (t : ℂ) := by
  rfl

@[simp, grind =]
theorem ParametricArc.eval_trigonometric (kind : ChebyshevNodeKind) (a b : ℝ) (k : ℕ)
    (z : ℝ → ℂ) (t : ℝ) : (ParametricArc.trigonometric kind a b k z).eval t = z t := by
  rfl

/-- Planar trace `Γ_j ⊆ ℂ` of a `ParametricArc`. -/
def ParametricArc.image : ParametricArc → Set ℂ
  | .algebraic _ a b _ q => algCurveImage a b q
  | .trigonometric _ a b _ z => trigCurveImage a b z

@[simp, grind =]
theorem ParametricArc.image_algebraic (kind : ChebyshevNodeKind) (a b : ℝ) (k : ℕ) (q : ℂ[X]) :
    (ParametricArc.algebraic kind a b k q).image = algCurveImage a b q := by
  rfl

@[simp, grind =]
theorem ParametricArc.image_trigonometric (kind : ChebyshevNodeKind) (a b : ℝ) (k : ℕ)
    (z : ℝ → ℂ) : (ParametricArc.trigonometric kind a b k z).image = trigCurveImage a b z := by
  rfl

/-- Mapped Chebyshev mesh `Z_n^m(k_j)` on a `ParametricArc` at polynomial degree `n` and
oversampling parameter `m`. -/
noncomputable def ParametricArc.mesh : ParametricArc → ℝ → ℕ → Finset ℂ
  | .algebraic kind a b k q, m, n => algCurveMesh kind a b m k q n
  | .trigonometric kind a b k z, m, n => trigCurveMesh kind a b m k z n

@[simp, grind =]
theorem ParametricArc.mesh_algebraic (kind : ChebyshevNodeKind) (a b : ℝ) (k : ℕ) (q : ℂ[X])
    (m : ℝ) (n : ℕ) :
    (ParametricArc.algebraic kind a b k q).mesh m n = algCurveMesh kind a b m k q n := by
  rfl

@[simp, grind =]
theorem ParametricArc.mesh_trigonometric (kind : ChebyshevNodeKind) (a b : ℝ) (k : ℕ)
    (z : ℝ → ℂ) (m : ℝ) (n : ℕ) :
    (ParametricArc.trigonometric kind a b k z).mesh m n = trigCurveMesh kind a b m k z n := by
  rfl

/-- Well-formedness of a `ParametricArc`: nonempty interval `a ≤ b`, positive degree bound `k ≥ 1`,
and polynomial/trigonometric degree at most `k` (with `b - a ≤ 2π` in the trigonometric case). -/
def IsParametricArc : ParametricArc → Prop
  | .algebraic _ a b k q => a ≤ b ∧ 1 ≤ k ∧ q.natDegree ≤ k
  | .trigonometric _ a b k z => a ≤ b ∧ b - a ≤ 2 * Real.pi ∧ 1 ≤ k ∧ Complex.IsTrigPolyDegLE k z

@[simp, grind =]
theorem isParametricArc_algebraic {kind : ChebyshevNodeKind} {a b : ℝ} {k : ℕ} {q : ℂ[X]} :
    IsParametricArc (.algebraic kind a b k q) ↔ a ≤ b ∧ 1 ≤ k ∧ q.natDegree ≤ k :=
  Iff.rfl

@[simp, grind =]
theorem isParametricArc_trigonometric {kind : ChebyshevNodeKind} {a b : ℝ} {k : ℕ}
    {z : ℝ → ℂ} :
    IsParametricArc (.trigonometric kind a b k z) ↔
      a ≤ b ∧ b - a ≤ 2 * Real.pi ∧ 1 ≤ k ∧ Complex.IsTrigPolyDegLE k z :=
  Iff.rfl

/-- Non-constancy of a `ParametricArc` on its parameter interval `[leftEnd, rightEnd]`, ensuring
that its connected trace has at least two distinct points (and is therefore infinite). -/
def IsNonconstantOnInterval (arc : ParametricArc) : Prop :=
  ∃ t₁ ∈ Set.Icc arc.leftEnd arc.rightEnd,
    ∃ t₂ ∈ Set.Icc arc.leftEnd arc.rightEnd, arc.eval t₁ ≠ arc.eval t₂

/-- Definitional unfolding of `IsNonconstantOnInterval`. -/
theorem isNonconstantOnInterval_def (arc : ParametricArc) :
    IsNonconstantOnInterval arc ↔
      ∃ t₁ ∈ Set.Icc arc.leftEnd arc.rightEnd,
        ∃ t₂ ∈ Set.Icc arc.leftEnd arc.rightEnd, arc.eval t₁ ≠ arc.eval t₂ :=
  Iff.rfl

/-- Finite union `Γ = ⋃_{j ∈ J} Γ_j` of parametric curve arcs. -/
def piecewiseCurveImage {ι : Type*} (J : Finset ι) (arcs : ι → ParametricArc) : Set ℂ :=
  ⋃ j ∈ J, (arcs j).image

/-- Definitional unfolding of `piecewiseCurveImage`. -/
theorem piecewiseCurveImage_def {ι : Type*} (J : Finset ι) (arcs : ι → ParametricArc) :
    piecewiseCurveImage J arcs = ⋃ j ∈ J, (arcs j).image := by
  rfl

@[simp, grind =]
theorem mem_piecewiseCurveImage_iff {ι : Type*} {J : Finset ι} {arcs : ι → ParametricArc}
    {w : ℂ} :
    w ∈ piecewiseCurveImage J arcs ↔ ∃ j ∈ J, w ∈ (arcs j).image := by
  rw [piecewiseCurveImage_def, Set.mem_iUnion₂]; simp

/-- Finite union `Z_n^m = ⋃_{j ∈ J} Z_n^m(k_j)` of Chebyshev arc meshes. -/
noncomputable def piecewiseChebyshevMesh {ι : Type*} (J : Finset ι) (arcs : ι → ParametricArc)
    (m : ℝ) (n : ℕ) : Finset ℂ :=
  J.biUnion fun j ↦ (arcs j).mesh m n

/-- Definitional unfolding of `piecewiseChebyshevMesh`. -/
theorem piecewiseChebyshevMesh_def {ι : Type*} (J : Finset ι) (arcs : ι → ParametricArc)
    (m : ℝ) (n : ℕ) :
    piecewiseChebyshevMesh J arcs m n = J.biUnion fun j ↦ (arcs j).mesh m n := by
  rfl

@[simp, grind =]
theorem mem_piecewiseChebyshevMesh_iff {ι : Type*} {J : Finset ι} {arcs : ι → ParametricArc}
    {m : ℝ} {n : ℕ} {w : ℂ} :
    w ∈ piecewiseChebyshevMesh J arcs m n ↔ ∃ j ∈ J, w ∈ (arcs j).mesh m n := by
  rw [piecewiseChebyshevMesh_def, Finset.mem_biUnion]

/-! ### 4. Mesh Barycenter, Mesh Radius, Shifted-Scaled Basis, and Benchmark Curves -/

/-- Barycenter `z_b = (1 / M) ∑_{i=1}^M z_i` of an `M`-point discrete mesh `z : Fin M → ℂ`. -/
noncomputable def meshBarycenter {M : ℕ} (z : Fin M → ℂ) : ℂ :=
  (M : ℂ)⁻¹ * ∑ i : Fin M, z i

/-- Definitional unfolding of `meshBarycenter`. -/
theorem meshBarycenter_def {M : ℕ} (z : Fin M → ℂ) :
    meshBarycenter z = (M : ℂ)⁻¹ * ∑ i : Fin M, z i := by
  rfl

/-- Maximum radius `δ = max_{1 ≤ i ≤ M} ‖z_b - z_i‖` of an `M`-point discrete mesh around its
barycenter `meshBarycenter z` (`0` if `M = 0`). -/
noncomputable def meshRadius {M : ℕ} (z : Fin M → ℂ) : ℝ :=
  ((Finset.univ : Finset (Fin M)).sup fun i ↦ ‖meshBarycenter z - z i‖₊ : NNReal)

/-- Definitional unfolding of `meshRadius`. -/
theorem meshRadius_def {M : ℕ} (z : Fin M → ℂ) :
    meshRadius z =
      ((Finset.univ : Finset (Fin M)).sup fun i ↦ ‖meshBarycenter z - z i‖₊ : NNReal) := by
  rfl

/-- The `j`-th shifted and scaled monomial `((ζ - z_b) / δ)^j` associated with a discrete mesh
`z : Fin M → ℂ`. -/
noncomputable def meshShiftedScaledBasis {M : ℕ} (z : Fin M → ℂ) (j : ℕ) : ℂ[X] :=
  ((Polynomial.X - Polynomial.C (meshBarycenter z)) *
    Polynomial.C ((meshRadius z : ℂ)⁻¹)) ^ j

/-- Definitional unfolding of `meshShiftedScaledBasis`. -/
theorem meshShiftedScaledBasis_def {M : ℕ} (z : Fin M → ℂ) (j : ℕ) :
    meshShiftedScaledBasis z j =
      ((Polynomial.X - Polynomial.C (meshBarycenter z)) *
        Polynomial.C ((meshRadius z : ℂ)⁻¹)) ^ j := by
  rfl

@[simp, grind =]
theorem meshShiftedScaledBasis_zero {M : ℕ} (z : Fin M → ℂ) :
    meshShiftedScaledBasis z 0 = 1 := by
  simp [meshShiftedScaledBasis]

@[simp, grind =]
theorem meshShiftedScaledBasis_eval {M : ℕ} (z : Fin M → ℂ) (j : ℕ) (ζ : ℂ) :
    (meshShiftedScaledBasis z j).eval ζ =
      ((ζ - meshBarycenter z) / (meshRadius z : ℂ)) ^ j := by
  simp [meshShiftedScaledBasis, div_eq_mul_inv]

/-- Every `meshShiftedScaledBasis z j` with `j ≤ n` belongs to `Polynomial.degreeLE ℂ n`. -/
theorem meshShiftedScaledBasis_mem_degreeLE {M n j : ℕ} (z : Fin M → ℂ) (hj : j ≤ n) :
    meshShiftedScaledBasis z j ∈ Polynomial.degreeLE ℂ n := by
  rw [Polynomial.mem_degreeLE, meshShiftedScaledBasis_def]
  have h1 : ((Polynomial.X - Polynomial.C (meshBarycenter z)) *
      Polynomial.C ((meshRadius z : ℂ)⁻¹)).degree ≤ 1 := by
    refine (Polynomial.degree_mul_le _ _).trans ?_
    rw [Polynomial.degree_X_sub_C]
    exact (add_le_add_right Polynomial.degree_C_le 1).trans_eq (add_zero 1)
  exact (Polynomial.degree_pow_le _ j).trans
    ((nsmul_le_nsmul_right h1 j).trans ((nsmul_one j).trans_le (WithBot.coe_le_coe.mpr hj)))

/-- Parametric cardioid boundary curve
`z(t) = cos(t)(1 - cos(t)) + i sin(t)(1 - cos(t))` on `[0, 2π]`. -/
noncomputable def cardioidCurve (t : ℝ) : ℂ :=
  ((Real.cos t * (1 - Real.cos t) : ℝ) : ℂ) +
    Complex.I * ((Real.sin t * (1 - Real.cos t) : ℝ) : ℂ)

/-- Definitional unfolding of `cardioidCurve`. -/
theorem cardioidCurve_def (t : ℝ) :
    cardioidCurve t =
      ((Real.cos t * (1 - Real.cos t) : ℝ) : ℂ) +
        Complex.I * ((Real.sin t * (1 - Real.cos t) : ℝ) : ℂ) := by
  rfl

/-- Parametric self-intersecting torpedo curve `z(t) = cos(t) cos(2t) exp(i t)` on `[0, 2π]`. -/
noncomputable def torpedoCurve (t : ℝ) : ℂ :=
  (Real.cos t : ℂ) * (Real.cos (2 * t) : ℂ) * Complex.exp (Complex.I * (t : ℂ))

/-- Definitional unfolding of `torpedoCurve`. -/
theorem torpedoCurve_def (t : ℝ) :
    torpedoCurve t =
      (Real.cos t : ℂ) * (Real.cos (2 * t) : ℂ) * Complex.exp (Complex.I * (t : ℂ)) := by
  rfl

end Papers.arxiv_2311_06511
end
