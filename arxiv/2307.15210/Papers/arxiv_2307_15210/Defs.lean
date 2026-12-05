module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andreas Fring, Bethan Turner, "Integrable
   scattering theory with higher derivative Hamiltonians", arXiv:2307.15210 (v1),
   https://arxiv.org/abs/2307.15210v1, DOI: https://doi.org/10.1140/epjp/s13360-023-04726-3.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.LaxPair
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Spectrum
public import TauCeti.Geometry.Symplectic.Hamiltonian.Standard

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Definitions and Canonical Carriers for Higher-Charge Calogero–Moser–Sutherland Models

Core definitions for the classical and higher-charge Calogero–Moser–Sutherland (CMS) integrable
scattering theory of `arXiv:2307.15210v1`, built on `EuclideanSpace ℝ (Fin n)`,
`TauCeti.stdSymplecticForm`, `Matrix.IsHermitian`, and `Matrix.IsLaxPairAt`.

## Main declarations

* `Papers.arxiv_2307_15210.PhaseSpace`: cotangent phase space `EuclideanSpace ℝ (Fin n) ×
  EuclideanSpace ℝ (Fin n)` carrying `TauCeti.stdSymplecticForm`.
* `Papers.arxiv_2307_15210.cmsHamiltonian`,
  `Papers.arxiv_2307_15210.IsCalogeroFactorization`: general CMS Hamiltonian (`Calogero.tex:70`)
  and Calogero functional relation (`Calogero.tex:74`), verified for rational (`1 / x`),
  hyperbolic (`1 / sinh x`), and trigonometric (`1 / sin x`) potentials.
* `Papers.arxiv_2307_15210.anLaxMatrix`, `Papers.arxiv_2307_15210.anCharge`,
  `Papers.arxiv_2307_15210.comCoord`: $A_n$-CMS Lax matrix, trace conserved charges $Q_m$, and
  center-of-mass coordinate $\chi$.
* `Papers.arxiv_2307_15210.a2Root`, `Papers.arxiv_2307_15210.a2LaxL`,
  `Papers.arxiv_2307_15210.a2LaxM2`, `Papers.arxiv_2307_15210.a2Q1`–`a2Q5`,
  `Papers.arxiv_2307_15210.a2LaxM3Calogero`, `Papers.arxiv_2307_15210.a2LaxM3CM`: $A_2$-CMS
  roots, $Q_2$ and repaired $Q_3$ Lax pairs, and explicit charges $Q_1, \dots, Q_5$.

## Source correspondence

* `Calogero.tex:68–75`: `cmsHamiltonian`, `IsCalogeroFactorization`,
  `calogeroF_isCalogeroFactorization`, `calogeroMoserF_isCalogeroFactorization`,
  `sutherlandF_isCalogeroFactorization`.
* `Calogero.tex:84–156`: `anLaxMatrix`, `anCharge`, `a2Root`, `a2LaxL`, `a2LaxM2`, `a2Q1`,
  `a2Q2`, `a2Q3`, `a2Q4`, `a2Q5`, `a2LaxM3Calogero`, `a2LaxM3CM`, `comCoord`.

## Formalization Notes

* `a2LaxM3Calogero` and `a2LaxM3CM` carry the repaired $Q_3$ Lax $M$-operator normalizations and
  signs for `Calogero.tex:134–155` (detailed with counterexamples in
  `README.md#formalization-notes`).
-/

public section

namespace Papers.arxiv_2307_15210

open scoped ComplexConjugate InnerProductSpace Matrix Real

/-! ### Phase Space, Roots, and Functional Equation -/

/-- Classical phase space $T^* \mathbb{R}^n \cong \mathbb{R}^n \times \mathbb{R}^n$ of positions
`q` and momenta `p`, carrying `TauCeti.stdSymplecticForm`. -/
abbrev PhaseSpace (n : ℕ) : Type :=
  EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)

/-- Standard $A_n$ positive root `e_i - e_j` in `EuclideanSpace ℝ (Fin (n + 1))`. -/
noncomputable def typeAPosRoot {n : ℕ} (i j : Fin (n + 1)) : EuclideanSpace ℝ (Fin (n + 1)) :=
  WithLp.toLp 2 (fun k ↦ (if k = i then (1 : ℝ) else 0) - if k = j then 1 else 0)

theorem typeAPosRoot_def {n : ℕ} (i j : Fin (n + 1)) :
    typeAPosRoot i j =
      WithLp.toLp 2 (fun k ↦ (if k = i then (1 : ℝ) else 0) - if k = j then 1 else 0) := by
  rfl

@[simp]
theorem typeAPosRoot_apply {n : ℕ} (i j k : Fin (n + 1)) :
    typeAPosRoot i j k = (if k = i then (1 : ℝ) else 0) - if k = j then 1 else 0 := by
  rfl

/-- Inner product of `typeAPosRoot i j` with `q` is `q i - q j`. -/
@[simp]
theorem inner_typeAPosRoot {n : ℕ} (i j : Fin (n + 1)) (q : EuclideanSpace ℝ (Fin (n + 1))) :
    ⟪typeAPosRoot i j, q⟫_ℝ = q i - q j := by
  rw [PiLp.inner_apply]
  simp only [typeAPosRoot_apply, RCLike.inner_apply, conj_trivial, mul_comm (q _)]
  simp only [sub_mul, one_mul, zero_mul, ite_mul, Finset.sum_sub_distrib, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte]

/-- The three positive roots of $A_2$ in the standard 3-dimensional representation
(`Calogero.tex:87–90, 249`): $\alpha_1 = (1, -1, 0)$, $\alpha_2 = (0, 1, -1)$,
$\alpha_3 = \alpha_1 + \alpha_2 = (1, 0, -1)$. -/
noncomputable def a2Root : Fin 3 → EuclideanSpace ℝ (Fin 3)
  | 0 => typeAPosRoot 0 1
  | 1 => typeAPosRoot 1 2
  | 2 => typeAPosRoot 0 2

theorem a2Root_def (j : Fin 3) :
    a2Root j = match j with
      | 0 => typeAPosRoot 0 1
      | 1 => typeAPosRoot 1 2
      | 2 => typeAPosRoot 0 2 := by
  fin_cases j <;> rfl

@[simp] theorem a2Root_zero : a2Root 0 = typeAPosRoot 0 1 := by rfl
@[simp] theorem a2Root_one : a2Root 1 = typeAPosRoot 1 2 := by rfl
@[simp] theorem a2Root_two : a2Root 2 = typeAPosRoot 0 2 := by rfl

theorem a2Root_two_eq_add : a2Root 2 = a2Root 0 + a2Root 1 := by
  ext k; fin_cases k <;> simp

theorem inner_a2Root_zero (q : EuclideanSpace ℝ (Fin 3)) : ⟪a2Root 0, q⟫_ℝ = q 0 - q 1 := by
  simp

theorem inner_a2Root_one (q : EuclideanSpace ℝ (Fin 3)) : ⟪a2Root 1, q⟫_ℝ = q 1 - q 2 := by
  simp

theorem inner_a2Root_two (q : EuclideanSpace ℝ (Fin 3)) : ⟪a2Root 2, q⟫_ℝ = q 0 - q 2 := by
  simp

/-- General Calogero–Moser–Sutherland Hamiltonian (`Calogero.tex:68–71`):
$H(q, p) = \frac{1}{2} \sum_{i=1}^\ell p_i^2 + \sum_{\alpha} c_\alpha V(\langle \alpha, q\rangle)$.
-/
noncomputable def cmsHamiltonian {ℓ : ℕ} {ι : Type*} [Fintype ι]
    (α : ι → EuclideanSpace ℝ (Fin ℓ)) (c : ι → ℝ) (V : ℝ → ℝ) (x : PhaseSpace ℓ) : ℝ :=
  (1 / 2 : ℝ) * ∑ i : Fin ℓ, (x.2 i) ^ 2 + ∑ a : ι, c a * V ⟪α a, x.1⟫_ℝ

theorem cmsHamiltonian_def {ℓ : ℕ} {ι : Type*} [Fintype ι]
    (α : ι → EuclideanSpace ℝ (Fin ℓ)) (c : ι → ℝ) (V : ℝ → ℝ) (x : PhaseSpace ℓ) :
    cmsHamiltonian α c V x =
      (1 / 2 : ℝ) * ∑ i : Fin ℓ, (x.2 i) ^ 2 + ∑ a : ι, c a * V ⟪α a, x.1⟫_ℝ := by
  rfl

/-- Calogero functional equation (`Calogero.tex:73–75`) for a pair `(f, V)` with derivative `fp` on
a symmetric domain `D`: $V(x) = -f(x) f(-x)$ and
$f(x + y) = (f(x) fp(y) - fp(x) f(y)) / (V(x) - V(y))$ whenever $x, y, x + y \in D$ and
$V(x) \neq V(y)$. -/
def IsCalogeroFactorization (f fp V : ℝ → ℝ) (D : Set ℝ) : Prop :=
  (∀ x ∈ D, -x ∈ D ∧ V x = -f x * f (-x)) ∧
    (∀ x ∈ D, ∀ y ∈ D, x + y ∈ D → V x ≠ V y →
      f (x + y) = (f x * fp y - fp x * f y) / (V x - V y))

theorem isCalogeroFactorization_iff (f fp V : ℝ → ℝ) (D : Set ℝ) :
    IsCalogeroFactorization f fp V D ↔
      (∀ x ∈ D, -x ∈ D ∧ V x = -f x * f (-x)) ∧
        (∀ x ∈ D, ∀ y ∈ D, x + y ∈ D → V x ≠ V y →
          f (x + y) = (f x * fp y - fp x * f y) / (V x - V y)) :=
  Iff.rfl

/-- Rational Calogero function $f(x) = 1 / x$. -/
noncomputable def calogeroF (x : ℝ) : ℝ := 1 / x

/-- Rational Calogero derivative $f'(x) = -1 / x^2$. -/
noncomputable def calogeroFp (x : ℝ) : ℝ := -1 / x ^ 2

/-- Rational Calogero potential $V(x) = 1 / x^2$. -/
noncomputable def calogeroV (x : ℝ) : ℝ := 1 / x ^ 2

/-- Hyperbolic Calogero–Moser function $f(x) = 1 / \sinh x$. -/
noncomputable def calogeroMoserF (x : ℝ) : ℝ := 1 / Real.sinh x

/-- Hyperbolic Calogero–Moser derivative $f'(x) = -\cosh x / \sinh^2 x$. -/
noncomputable def calogeroMoserFp (x : ℝ) : ℝ := -Real.cosh x / (Real.sinh x) ^ 2

/-- Hyperbolic Calogero–Moser potential $V(x) = 1 / \sinh^2 x$. -/
noncomputable def calogeroMoserV (x : ℝ) : ℝ := 1 / (Real.sinh x) ^ 2

/-- Trigonometric Sutherland function $f(x) = 1 / \sin x$. -/
noncomputable def sutherlandF (x : ℝ) : ℝ := 1 / Real.sin x

/-- Trigonometric Sutherland derivative $f'(x) = -\cos x / \sin^2 x$. -/
noncomputable def sutherlandFp (x : ℝ) : ℝ := -Real.cos x / (Real.sin x) ^ 2

/-- Trigonometric Sutherland potential $V(x) = 1 / \sin^2 x$. -/
noncomputable def sutherlandV (x : ℝ) : ℝ := 1 / (Real.sin x) ^ 2

@[simp] theorem calogeroF_apply (x : ℝ) : calogeroF x = 1 / x := by rfl
@[simp] theorem calogeroFp_apply (x : ℝ) : calogeroFp x = -1 / x ^ 2 := by rfl
@[simp] theorem calogeroV_apply (x : ℝ) : calogeroV x = 1 / x ^ 2 := by rfl
@[simp] theorem calogeroMoserF_apply (x : ℝ) : calogeroMoserF x = 1 / Real.sinh x := by rfl
@[simp] theorem calogeroMoserFp_apply (x : ℝ) :
    calogeroMoserFp x = -Real.cosh x / (Real.sinh x) ^ 2 := by rfl
@[simp] theorem calogeroMoserV_apply (x : ℝ) :
    calogeroMoserV x = 1 / (Real.sinh x) ^ 2 := by rfl
@[simp] theorem sutherlandF_apply (x : ℝ) : sutherlandF x = 1 / Real.sin x := by rfl
@[simp] theorem sutherlandFp_apply (x : ℝ) :
    sutherlandFp x = -Real.cos x / (Real.sin x) ^ 2 := by rfl
@[simp] theorem sutherlandV_apply (x : ℝ) : sutherlandV x = 1 / (Real.sin x) ^ 2 := by rfl

theorem hasDerivAt_calogeroF {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt calogeroF (calogeroFp x) x := by
  have hd : HasDerivAt (fun t : ℝ ↦ t⁻¹) (-1 / x ^ 2) x :=
    (hasDerivAt_inv hx).congr_deriv (by ring)
  have heq : (fun t : ℝ ↦ t⁻¹) = calogeroF := by ext t; simp [one_div]
  rw [← heq]
  simpa [calogeroFp] using hd

theorem hasDerivAt_calogeroMoserF {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt calogeroMoserF (calogeroMoserFp x) x := by
  have hs : Real.sinh x ≠ 0 := Real.sinh_ne_zero.mpr hx
  have hd : HasDerivAt (fun t ↦ (Real.sinh t)⁻¹) (-Real.cosh x / (Real.sinh x) ^ 2) x :=
    ((Real.hasDerivAt_sinh x).inv hs).congr_deriv (by ring)
  have heq : (fun t ↦ (Real.sinh t)⁻¹) = calogeroMoserF := by ext t; simp [one_div]
  rw [← heq]
  simpa [calogeroMoserFp] using hd

theorem hasDerivAt_sutherlandF {x : ℝ} (hx : Real.sin x ≠ 0) :
    HasDerivAt sutherlandF (sutherlandFp x) x := by
  have hd : HasDerivAt (fun t ↦ (Real.sin t)⁻¹) (-Real.cos x / (Real.sin x) ^ 2) x :=
    ((Real.hasDerivAt_sin x).inv hx).congr_deriv (by ring)
  have heq : (fun t ↦ (Real.sin t)⁻¹) = sutherlandF := by ext t; simp [one_div]
  rw [← heq]
  simpa [sutherlandFp] using hd

/-- The rational pair `(1 / x, 1 / x^2)` satisfies the Calogero functional equation on `ℝ \ {0}`.
-/
theorem calogeroF_isCalogeroFactorization :
    IsCalogeroFactorization calogeroF calogeroFp calogeroV {x : ℝ | x ≠ 0} := by
  refine ⟨fun x hx ↦ ⟨neg_ne_zero.mpr hx, ?_⟩, fun x hx y hy hxy hV ↦ ?_⟩
  · simp only [calogeroV_apply, calogeroF_apply]; field_simp [hx]
  · simp only [Set.mem_ofPred_eq] at hx hy hxy
    simp only [calogeroV_apply, calogeroF_apply, calogeroFp_apply] at hV ⊢
    have hsq : y ^ 2 - x ^ 2 ≠ 0 := by
      intro h0
      apply hV
      field_simp [hx, hy]
      linarith
    field_simp [hx, hy, hxy, hsq]
    ring

/-- The hyperbolic pair `(1 / sinh x, 1 / sinh^2 x)` satisfies the Calogero functional equation
on `ℝ \ {0}`. -/
theorem calogeroMoserF_isCalogeroFactorization :
    IsCalogeroFactorization calogeroMoserF calogeroMoserFp calogeroMoserV {x : ℝ | x ≠ 0} := by
  refine ⟨fun x hx ↦ ⟨neg_ne_zero.mpr hx, ?_⟩, fun x hx y hy hxy hV ↦ ?_⟩
  · have hs : Real.sinh x ≠ 0 := Real.sinh_ne_zero.mpr hx
    simp only [calogeroMoserV_apply, calogeroMoserF_apply, Real.sinh_neg]
    field_simp [hs]
  · simp only [Set.mem_ofPred_eq] at hx hy hxy
    have hsx : Real.sinh x ≠ 0 := Real.sinh_ne_zero.mpr hx
    have hsy : Real.sinh y ≠ 0 := Real.sinh_ne_zero.mpr hy
    have hsxy : Real.sinh (x + y) ≠ 0 := Real.sinh_ne_zero.mpr hxy
    have hsq : Real.sinh y ^ 2 - Real.sinh x ^ 2 ≠ 0 := by
      intro h0
      apply hV
      simp only [calogeroMoserV_apply]
      field_simp [hsx, hsy]
      linarith
    simp only [calogeroMoserV_apply, calogeroMoserF_apply, calogeroMoserFp_apply]
    have hadd : Real.sinh (x + y) = Real.sinh x * Real.cosh y + Real.cosh x * Real.sinh y :=
      Real.sinh_add x y
    have hdiff : Real.sinh (y - x) = Real.sinh y * Real.cosh x - Real.cosh y * Real.sinh x :=
      Real.sinh_sub y x
    have hprod : Real.sinh y ^ 2 - Real.sinh x ^ 2 = Real.sinh (y - x) * Real.sinh (x + y) := by
      rw [Real.sinh_sq, Real.sinh_sq, hadd, hdiff]
      have hcx := Real.cosh_sq_sub_sinh_sq x
      have hcy := Real.cosh_sq_sub_sinh_sq y
      nlinarith
    field_simp [hsx, hsy, hsxy, hsq]
    rw [hprod, hadd, hdiff]
    ring

/-- The trigonometric pair `(1 / sin x, 1 / sin^2 x)` satisfies the Calogero functional equation
on `{x : ℝ | sin x ≠ 0}`. -/
theorem sutherlandF_isCalogeroFactorization :
    IsCalogeroFactorization sutherlandF sutherlandFp sutherlandV {x : ℝ | Real.sin x ≠ 0} := by
  refine ⟨fun x hx ↦ ⟨?_, ?_⟩, fun x hx y hy hxy hV ↦ ?_⟩
  · simpa [Real.sin_neg] using hx
  · simp only [Set.mem_ofPred_eq] at hx
    simp only [sutherlandV_apply, sutherlandF_apply, Real.sin_neg]
    field_simp [hx]
  · simp only [Set.mem_ofPred_eq] at hx hy hxy
    have hsq : Real.sin y ^ 2 - Real.sin x ^ 2 ≠ 0 := by
      intro h0
      apply hV
      simp only [sutherlandV_apply]
      field_simp [hx, hy]
      linarith
    have hprod : Real.sin y ^ 2 - Real.sin x ^ 2 = Real.sin (y - x) * Real.sin (x + y) := by
      rw [Real.sin_sub, Real.sin_add]
      have hcx := Real.sin_sq_add_cos_sq x
      have hcy := Real.sin_sq_add_cos_sq y
      nlinarith
    simp only [sutherlandV_apply, sutherlandF_apply, sutherlandFp_apply]
    field_simp [hx, hy, hxy, hsq]
    rw [hprod, Real.sin_sub, Real.sin_add]
    ring

/-! ### $A_n$ Lax Matrices, Trace Charges, and Center-of-Mass Coordinate -/

/-- The $A_n$ CMS Lax operator $L(q, p)$ (`Calogero.tex:84–91`) as an $(n+1) \times (n+1)$
complex matrix with diagonal $p_i$ and off-diagonal entries $+i \sqrt{g} f(q_i - q_j)$ for $i < j$
and $-i \sqrt{g} f(q_j - q_i)$ for $i > j$. When `f` is odd this equals
$i\sqrt{g} f(q_i - q_j)$ for all $i \neq j$. -/
noncomputable def anLaxMatrix {n : ℕ} (f : ℝ → ℝ) (g : ℝ)
    (q p : EuclideanSpace ℝ (Fin (n + 1))) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
  Matrix.of fun i j ↦
    if i = j then (p i : ℂ)
    else if i < j then Complex.I * (Real.sqrt g : ℂ) * (f (q i - q j) : ℂ)
    else -Complex.I * (Real.sqrt g : ℂ) * (f (q j - q i) : ℂ)

theorem anLaxMatrix_def {n : ℕ} (f : ℝ → ℝ) (g : ℝ)
    (q p : EuclideanSpace ℝ (Fin (n + 1))) :
    anLaxMatrix f g q p = Matrix.of fun i j ↦
      if i = j then (p i : ℂ)
      else if i < j then Complex.I * (Real.sqrt g : ℂ) * (f (q i - q j) : ℂ)
      else -Complex.I * (Real.sqrt g : ℂ) * (f (q j - q i) : ℂ) := by
  rfl

@[simp]
theorem anLaxMatrix_diag {n : ℕ} (f : ℝ → ℝ) (g : ℝ)
    (q p : EuclideanSpace ℝ (Fin (n + 1))) (i : Fin (n + 1)) :
    anLaxMatrix f g q p i i = (p i : ℂ) := by
  simp [anLaxMatrix]

@[simp]
theorem anLaxMatrix_lt {n : ℕ} (f : ℝ → ℝ) (g : ℝ)
    (q p : EuclideanSpace ℝ (Fin (n + 1))) {i j : Fin (n + 1)} (hij : i < j) :
    anLaxMatrix f g q p i j = Complex.I * (Real.sqrt g : ℂ) * (f (q i - q j) : ℂ) := by
  simp [anLaxMatrix, hij.ne, hij]

@[simp]
theorem anLaxMatrix_gt {n : ℕ} (f : ℝ → ℝ) (g : ℝ)
    (q p : EuclideanSpace ℝ (Fin (n + 1))) {i j : Fin (n + 1)} (hij : j < i) :
    anLaxMatrix f g q p i j = -Complex.I * (Real.sqrt g : ℂ) * (f (q j - q i) : ℂ) := by
  simp [anLaxMatrix, hij.ne', not_lt_of_gt hij]

theorem anLaxMatrix_ne_of_odd {n : ℕ} {f : ℝ → ℝ} (hf : Function.Odd f) (g : ℝ)
    (q p : EuclideanSpace ℝ (Fin (n + 1))) {i j : Fin (n + 1)} (hij : i ≠ j) :
    anLaxMatrix f g q p i j = Complex.I * (Real.sqrt g : ℂ) * (f (q i - q j) : ℂ) := by
  rcases lt_trichotomy i j with hlt | heq | hgt
  · exact anLaxMatrix_lt f g q p hlt
  · exact absurd heq hij
  · rw [anLaxMatrix_gt f g q p hgt, show q j - q i = -(q i - q j) by ring, hf (q i - q j)]
    push_cast; ring

/-- `anLaxMatrix f g q p` is Hermitian (`Lᴴ = L`) for every `f`, `g`, `q`, `p`. -/
theorem isHermitian_anLaxMatrix {n : ℕ} (f : ℝ → ℝ) (g : ℝ)
    (q p : EuclideanSpace ℝ (Fin (n + 1))) :
    (anLaxMatrix f g q p).IsHermitian := by
  ext i j
  rw [Matrix.conjTranspose_apply]
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · rw [anLaxMatrix_gt f g q p hlt, anLaxMatrix_lt f g q p hlt]
    simp only [star_mul, Complex.star_def, Complex.conj_ofReal, map_neg, Complex.conj_I]
    ring
  · simp [anLaxMatrix_diag]
  · rw [anLaxMatrix_lt f g q p hgt, anLaxMatrix_gt f g q p hgt]
    simp only [star_mul, Complex.star_def, Complex.conj_ofReal, Complex.conj_I]
    ring

/-- The $m$-th conserved charge $Q_m = \frac{1}{m} \mathrm{Re}\,\mathrm{tr}(L^m)$
(`Calogero.tex:106–116`) for `m ≥ 1` (and `0` at `m = 0`). -/
noncomputable def anCharge {n : ℕ} (f : ℝ → ℝ) (g : ℝ) (m : ℕ)
    (x : PhaseSpace (n + 1)) : ℝ :=
  if m = 0 then 0 else ((1 / (m : ℝ)) * ((anLaxMatrix f g x.1 x.2 ^ m).trace).re)

theorem anCharge_def {n : ℕ} (f : ℝ → ℝ) (g : ℝ) (m : ℕ) (x : PhaseSpace (n + 1)) :
    anCharge f g m x =
      if m = 0 then 0 else ((1 / (m : ℝ)) * ((anLaxMatrix f g x.1 x.2 ^ m).trace).re) := by
  rfl

@[simp]
theorem anCharge_zero {n : ℕ} (f : ℝ → ℝ) (g : ℝ) (x : PhaseSpace (n + 1)) :
    anCharge f g 0 x = 0 := by
  simp [anCharge]

@[simp]
theorem anCharge_succ {n : ℕ} (f : ℝ → ℝ) (g : ℝ) (m : ℕ) (x : PhaseSpace (n + 1)) :
    anCharge f g (m + 1) x =
      (1 / ((m + 1 : ℕ) : ℝ)) * ((anLaxMatrix f g x.1 x.2 ^ (m + 1)).trace).re := by
  simp [anCharge]

/-- Center-of-mass coordinate $\chi(q, p) = \sum_{i=1}^{n+1} q_i$ (`Calogero.tex:122`). -/
noncomputable def comCoord {n : ℕ} (x : PhaseSpace n) : ℝ :=
  ∑ i : Fin n, x.1 i

theorem comCoord_def {n : ℕ} (x : PhaseSpace n) : comCoord x = ∑ i : Fin n, x.1 i := by
  rfl

/-! ### $A_2$ Lax Pairs and Explicit Conserved Charges -/

/-- The $A_2$-CMS $L$-operator (`Calogero.tex:84–91`). -/
noncomputable abbrev a2LaxL (f : ℝ → ℝ) (g : ℝ) (x : PhaseSpace 3) : Matrix (Fin 3) (Fin 3) ℂ :=
  anLaxMatrix f g x.1 x.2

/-- The $A_2$-CMS $Q_2$-flow $M$-operator (`Calogero.tex:92–100`). -/
noncomputable def a2LaxM2 (f fp : ℝ → ℝ) (g : ℝ) (q : EuclideanSpace ℝ (Fin 3)) :
    Matrix (Fin 3) (Fin 3) ℂ :=
  let a1 := f ⟪a2Root 0, q⟫_ℝ
  let a2 := f ⟪a2Root 1, q⟫_ℝ
  let a3 := f ⟪a2Root 2, q⟫_ℝ
  let ap1 := fp ⟪a2Root 0, q⟫_ℝ
  let ap2 := fp ⟪a2Root 1, q⟫_ℝ
  let ap3 := fp ⟪a2Root 2, q⟫_ℝ
  (Complex.I * (Real.sqrt g : ℂ)) • Matrix.of fun (i j : Fin 3) ↦ match i, j with
    | 0, 0 => (((a3 * ap2 + a2 * ap3) / a1 : ℝ) : ℂ)
    | 0, 1 => (ap1 : ℂ)
    | 0, 2 => (ap3 : ℂ)
    | 1, 0 => (ap1 : ℂ)
    | 1, 1 => 0
    | 1, 2 => (ap2 : ℂ)
    | 2, 0 => (ap3 : ℂ)
    | 2, 1 => (ap2 : ℂ)
    | 2, 2 => (((a3 * ap1 + a1 * ap3) / a2 : ℝ) : ℂ)

theorem a2LaxM2_def (f fp : ℝ → ℝ) (g : ℝ) (q : EuclideanSpace ℝ (Fin 3)) :
    a2LaxM2 f fp g q =
      (Complex.I * (Real.sqrt g : ℂ)) • Matrix.of fun (i j : Fin 3) ↦ match i, j with
        | 0, 0 => (((f ⟪a2Root 2, q⟫_ℝ * fp ⟪a2Root 1, q⟫_ℝ +
            f ⟪a2Root 1, q⟫_ℝ * fp ⟪a2Root 2, q⟫_ℝ) / f ⟪a2Root 0, q⟫_ℝ : ℝ) : ℂ)
        | 0, 1 => (fp ⟪a2Root 0, q⟫_ℝ : ℂ)
        | 0, 2 => (fp ⟪a2Root 2, q⟫_ℝ : ℂ)
        | 1, 0 => (fp ⟪a2Root 0, q⟫_ℝ : ℂ)
        | 1, 1 => 0
        | 1, 2 => (fp ⟪a2Root 1, q⟫_ℝ : ℂ)
        | 2, 0 => (fp ⟪a2Root 2, q⟫_ℝ : ℂ)
        | 2, 1 => (fp ⟪a2Root 1, q⟫_ℝ : ℂ)
        | 2, 2 => (((f ⟪a2Root 2, q⟫_ℝ * fp ⟪a2Root 0, q⟫_ℝ +
            f ⟪a2Root 0, q⟫_ℝ * fp ⟪a2Root 2, q⟫_ℝ) / f ⟪a2Root 1, q⟫_ℝ : ℝ) : ℂ) := by
  rfl

/-- Explicit $A_2$ charge $Q_1 = p_1 + p_2 + p_3$ (`Calogero.tex:108`). -/
noncomputable def a2Q1 (x : PhaseSpace 3) : ℝ :=
  x.2 0 + x.2 1 + x.2 2

/-- Explicit $A_2$ charge $Q_2$ (`Calogero.tex:109–111`). -/
noncomputable def a2Q2 (f : ℝ → ℝ) (g : ℝ) (x : PhaseSpace 3) : ℝ :=
  (1 / 2 : ℝ) * (x.2 0 ^ 2 + x.2 1 ^ 2 + x.2 2 ^ 2) +
    g * (f ⟪a2Root 0, x.1⟫_ℝ ^ 2 + f ⟪a2Root 1, x.1⟫_ℝ ^ 2 + f ⟪a2Root 2, x.1⟫_ℝ ^ 2)

/-- Explicit $A_2$ charge $Q_3$ (`Calogero.tex:112–114`). -/
noncomputable def a2Q3 (f : ℝ → ℝ) (g : ℝ) (x : PhaseSpace 3) : ℝ :=
  (1 / 3 : ℝ) * (x.2 0 ^ 3 + x.2 1 ^ 3 + x.2 2 ^ 3) +
    g * ((x.2 0 + x.2 1) * f ⟪a2Root 0, x.1⟫_ℝ ^ 2 +
      (x.2 1 + x.2 2) * f ⟪a2Root 1, x.1⟫_ℝ ^ 2 +
      (x.2 0 + x.2 2) * f ⟪a2Root 2, x.1⟫_ℝ ^ 2)

/-- Explicit $A_2$ charge $Q_4$ expressed via $Q_1, Q_2, Q_3$ (`Calogero.tex:115`). -/
noncomputable def a2Q4 (f : ℝ → ℝ) (g : ℝ) (x : PhaseSpace 3) : ℝ :=
  a2Q1 x ^ 4 / 24 - a2Q1 x ^ 2 * a2Q2 f g x / 2 + a2Q1 x * a2Q3 f g x + a2Q2 f g x ^ 2 / 2

/-- Explicit $A_2$ charge $Q_5$ expressed via $Q_1, Q_2, Q_3, Q_4$ (`Calogero.tex:116`). -/
noncomputable def a2Q5 (f : ℝ → ℝ) (g : ℝ) (x : PhaseSpace 3) : ℝ :=
  a2Q1 x ^ 5 / 80 - a2Q1 x ^ 3 * a2Q2 f g x / 12 - a2Q1 x * a2Q2 f g x ^ 2 / 4 +
    a2Q1 x * a2Q4 f g x / 2 + a2Q2 f g x * a2Q3 f g x

theorem a2Q1_def (x : PhaseSpace 3) : a2Q1 x = x.2 0 + x.2 1 + x.2 2 := by rfl

theorem a2Q2_def (f : ℝ → ℝ) (g : ℝ) (x : PhaseSpace 3) :
    a2Q2 f g x = (1 / 2 : ℝ) * (x.2 0 ^ 2 + x.2 1 ^ 2 + x.2 2 ^ 2) +
      g * (f ⟪a2Root 0, x.1⟫_ℝ ^ 2 + f ⟪a2Root 1, x.1⟫_ℝ ^ 2 +
        f ⟪a2Root 2, x.1⟫_ℝ ^ 2) := by
  rfl

theorem a2Q3_def (f : ℝ → ℝ) (g : ℝ) (x : PhaseSpace 3) :
    a2Q3 f g x = (1 / 3 : ℝ) * (x.2 0 ^ 3 + x.2 1 ^ 3 + x.2 2 ^ 3) +
      g * ((x.2 0 + x.2 1) * f ⟪a2Root 0, x.1⟫_ℝ ^ 2 +
        (x.2 1 + x.2 2) * f ⟪a2Root 1, x.1⟫_ℝ ^ 2 +
        (x.2 0 + x.2 2) * f ⟪a2Root 2, x.1⟫_ℝ ^ 2) := by
  rfl

theorem a2Q4_def (f : ℝ → ℝ) (g : ℝ) (x : PhaseSpace 3) :
    a2Q4 f g x = a2Q1 x ^ 4 / 24 - a2Q1 x ^ 2 * a2Q2 f g x / 2 +
      a2Q1 x * a2Q3 f g x + a2Q2 f g x ^ 2 / 2 := by
  rfl

theorem a2Q5_def (f : ℝ → ℝ) (g : ℝ) (x : PhaseSpace 3) :
    a2Q5 f g x = a2Q1 x ^ 5 / 80 - a2Q1 x ^ 3 * a2Q2 f g x / 12 -
      a2Q1 x * a2Q2 f g x ^ 2 / 4 + a2Q1 x * a2Q4 f g x / 2 + a2Q2 f g x * a2Q3 f g x := by
  rfl

/-- Repaired $Q_3$-flow $M$-operator for the $A_2$-Calogero model ($f(x) = 1/x$,
`Calogero.tex:134–147`). Relative to the printed text, `m_i` omits the duplicate $-i\sqrt{g}$
with $h(x) = f(x)^2 = 1/x^2$, and `Z = -i\sqrt{g} f_1 f_2 f_3`. -/
noncomputable def a2LaxM3Calogero (g : ℝ) (x : PhaseSpace 3) : Matrix (Fin 3) (Fin 3) ℂ :=
  let q := x.1
  let p := x.2
  let f1 := calogeroF (q 0 - q 1)
  let f2 := calogeroF (q 1 - q 2)
  let f3 := calogeroF (q 0 - q 2)
  let fp1 := calogeroFp (q 0 - q 1)
  let fp2 := calogeroFp (q 1 - q 2)
  let fp3 := calogeroFp (q 0 - q 2)
  let sg : ℂ := Complex.I * (Real.sqrt g : ℂ)
  let Z : ℂ := -sg * ((f1 * f2 * f3 : ℝ) : ℂ)
  let m1 : ℂ := ((f1 ^ 2 * (p 0 + p 1) + f3 ^ 2 * (p 0 + p 2) : ℝ) : ℂ)
  let m2 : ℂ := ((f1 ^ 2 * (p 0 + p 1) + f2 ^ 2 * (p 1 + p 2) : ℝ) : ℂ)
  let m3 : ℂ := ((f3 ^ 2 * (p 0 + p 2) + f2 ^ 2 * (p 1 + p 2) : ℝ) : ℂ)
  sg • Matrix.of fun (i j : Fin 3) ↦ match i, j with
    | 0, 0 => m1
    | 0, 1 => (fp1 * (p 0 + p 1) : ℂ) - Z
    | 0, 2 => (fp3 * (p 0 + p 2) : ℂ) + Z
    | 1, 0 => (fp1 * (p 0 + p 1) : ℂ) + Z
    | 1, 1 => m2
    | 1, 2 => (fp2 * (p 1 + p 2) : ℂ) - Z
    | 2, 0 => (fp3 * (p 0 + p 2) : ℂ) - Z
    | 2, 1 => (fp2 * (p 1 + p 2) : ℂ) + Z
    | 2, 2 => m3

/-- Repaired $Q_3$-flow $M$-operator for the $A_2$-Calogero–Moser model ($f(x) = 1/\sinh x$,
`Calogero.tex:134–140, 149–155`). Relative to the printed text, `m_1, m_3` omit the duplicate
$i\sqrt{g}$ with $h = -f'$, `m_3` uses $f^2(q_1-q_3) - f^2(q_1-q_2)$ on $p_1$, and
$Z = -i\sqrt{g} f_1 f_2 f_3$. -/
noncomputable def a2LaxM3CM (g : ℝ) (x : PhaseSpace 3) : Matrix (Fin 3) (Fin 3) ℂ :=
  let q := x.1
  let p := x.2
  let f1 := calogeroMoserF (q 0 - q 1)
  let f2 := calogeroMoserF (q 1 - q 2)
  let f3 := calogeroMoserF (q 0 - q 2)
  let fp1 := calogeroMoserFp (q 0 - q 1)
  let fp2 := calogeroMoserFp (q 1 - q 2)
  let fp3 := calogeroMoserFp (q 0 - q 2)
  let c1 := Real.cosh (q 0 - q 1)
  let c2 := Real.cosh (q 1 - q 2)
  let c3 := Real.cosh (q 0 - q 2)
  let sg : ℂ := Complex.I * (Real.sqrt g : ℂ)
  let Z : ℂ := -sg * ((f1 * f2 * f3 : ℝ) : ℂ)
  let Z1 : ℂ := Z * ((c1 * c3 : ℝ) : ℂ)
  let Z2 : ℂ := Z * ((c1 * c2 : ℝ) : ℂ)
  let Z3 : ℂ := Z * ((c3 * c2 : ℝ) : ℂ)
  let m1 : ℂ := (((fp3 / f3) ^ 2 * p 0 - (fp2 / f2) ^ 2 * p 1 +
    (f3 ^ 2 - f2 ^ 2) * p 2 : ℝ) : ℂ)
  let m3 : ℂ := (((fp3 / f3) ^ 2 * p 2 - (fp1 / f1) ^ 2 * p 1 +
    (f3 ^ 2 - f1 ^ 2) * p 0 : ℝ) : ℂ)
  sg • Matrix.of fun (i j : Fin 3) ↦ match i, j with
    | 0, 0 => m1
    | 0, 1 => (fp1 * (p 0 + p 1) : ℂ) - Z3
    | 0, 2 => (fp3 * (p 0 + p 2) : ℂ) + Z2
    | 1, 0 => (fp1 * (p 0 + p 1) : ℂ) + Z3
    | 1, 1 => 0
    | 1, 2 => (fp2 * (p 1 + p 2) : ℂ) - Z1
    | 2, 0 => (fp3 * (p 0 + p 2) : ℂ) - Z2
    | 2, 1 => (fp2 * (p 1 + p 2) : ℂ) + Z1
    | 2, 2 => m3

theorem a2LaxM3Calogero_def (g : ℝ) (x : PhaseSpace 3) :
    a2LaxM3Calogero g x =
      let q := x.1
      let p := x.2
      let f1 := calogeroF (q 0 - q 1)
      let f2 := calogeroF (q 1 - q 2)
      let f3 := calogeroF (q 0 - q 2)
      let fp1 := calogeroFp (q 0 - q 1)
      let fp2 := calogeroFp (q 1 - q 2)
      let fp3 := calogeroFp (q 0 - q 2)
      let sg : ℂ := Complex.I * (Real.sqrt g : ℂ)
      let Z : ℂ := -sg * ((f1 * f2 * f3 : ℝ) : ℂ)
      let m1 : ℂ := ((f1 ^ 2 * (p 0 + p 1) + f3 ^ 2 * (p 0 + p 2) : ℝ) : ℂ)
      let m2 : ℂ := ((f1 ^ 2 * (p 0 + p 1) + f2 ^ 2 * (p 1 + p 2) : ℝ) : ℂ)
      let m3 : ℂ := ((f3 ^ 2 * (p 0 + p 2) + f2 ^ 2 * (p 1 + p 2) : ℝ) : ℂ)
      sg • Matrix.of fun (i j : Fin 3) ↦ match i, j with
        | 0, 0 => m1
        | 0, 1 => (fp1 * (p 0 + p 1) : ℂ) - Z
        | 0, 2 => (fp3 * (p 0 + p 2) : ℂ) + Z
        | 1, 0 => (fp1 * (p 0 + p 1) : ℂ) + Z
        | 1, 1 => m2
        | 1, 2 => (fp2 * (p 1 + p 2) : ℂ) - Z
        | 2, 0 => (fp3 * (p 0 + p 2) : ℂ) - Z
        | 2, 1 => (fp2 * (p 1 + p 2) : ℂ) + Z
        | 2, 2 => m3 := by
  rfl

theorem a2LaxM3CM_def (g : ℝ) (x : PhaseSpace 3) :
    a2LaxM3CM g x =
      let q := x.1
      let p := x.2
      let f1 := calogeroMoserF (q 0 - q 1)
      let f2 := calogeroMoserF (q 1 - q 2)
      let f3 := calogeroMoserF (q 0 - q 2)
      let fp1 := calogeroMoserFp (q 0 - q 1)
      let fp2 := calogeroMoserFp (q 1 - q 2)
      let fp3 := calogeroMoserFp (q 0 - q 2)
      let c1 := Real.cosh (q 0 - q 1)
      let c2 := Real.cosh (q 1 - q 2)
      let c3 := Real.cosh (q 0 - q 2)
      let sg : ℂ := Complex.I * (Real.sqrt g : ℂ)
      let Z : ℂ := -sg * ((f1 * f2 * f3 : ℝ) : ℂ)
      let Z1 : ℂ := Z * ((c1 * c3 : ℝ) : ℂ)
      let Z2 : ℂ := Z * ((c1 * c2 : ℝ) : ℂ)
      let Z3 : ℂ := Z * ((c3 * c2 : ℝ) : ℂ)
      let m1 : ℂ := (((fp3 / f3) ^ 2 * p 0 - (fp2 / f2) ^ 2 * p 1 +
        (f3 ^ 2 - f2 ^ 2) * p 2 : ℝ) : ℂ)
      let m3 : ℂ := (((fp3 / f3) ^ 2 * p 2 - (fp1 / f1) ^ 2 * p 1 +
        (f3 ^ 2 - f1 ^ 2) * p 0 : ℝ) : ℂ)
      sg • Matrix.of fun (i j : Fin 3) ↦ match i, j with
        | 0, 0 => m1
        | 0, 1 => (fp1 * (p 0 + p 1) : ℂ) - Z3
        | 0, 2 => (fp3 * (p 0 + p 2) : ℂ) + Z2
        | 1, 0 => (fp1 * (p 0 + p 1) : ℂ) + Z3
        | 1, 1 => 0
        | 1, 2 => (fp2 * (p 1 + p 2) : ℂ) - Z1
        | 2, 0 => (fp3 * (p 0 + p 2) : ℂ) - Z2
        | 2, 1 => (fp2 * (p 1 + p 2) : ℂ) + Z1
        | 2, 2 => m3 := by
  rfl

@[simp]
theorem a2LaxM2_apply (f fp : ℝ → ℝ) (g : ℝ) (q : EuclideanSpace ℝ (Fin 3)) (i j : Fin 3) :
    a2LaxM2 f fp g q i j =
      let a1 := f ⟪a2Root 0, q⟫_ℝ
      let a2 := f ⟪a2Root 1, q⟫_ℝ
      let a3 := f ⟪a2Root 2, q⟫_ℝ
      let ap1 := fp ⟪a2Root 0, q⟫_ℝ
      let ap2 := fp ⟪a2Root 1, q⟫_ℝ
      let ap3 := fp ⟪a2Root 2, q⟫_ℝ
      (Complex.I * (Real.sqrt g : ℂ)) * match i, j with
        | 0, 0 => (((a3 * ap2 + a2 * ap3) / a1 : ℝ) : ℂ)
        | 0, 1 => (ap1 : ℂ)
        | 0, 2 => (ap3 : ℂ)
        | 1, 0 => (ap1 : ℂ)
        | 1, 1 => 0
        | 1, 2 => (ap2 : ℂ)
        | 2, 0 => (ap3 : ℂ)
        | 2, 1 => (ap2 : ℂ)
        | 2, 2 => (((a3 * ap1 + a1 * ap3) / a2 : ℝ) : ℂ) := by
  rfl

@[simp]
theorem a2LaxM3Calogero_apply (g : ℝ) (x : PhaseSpace 3) (i j : Fin 3) :
    a2LaxM3Calogero g x i j =
      let q := x.1
      let p := x.2
      let f1 := calogeroF (q 0 - q 1)
      let f2 := calogeroF (q 1 - q 2)
      let f3 := calogeroF (q 0 - q 2)
      let fp1 := calogeroFp (q 0 - q 1)
      let fp2 := calogeroFp (q 1 - q 2)
      let fp3 := calogeroFp (q 0 - q 2)
      let sg : ℂ := Complex.I * (Real.sqrt g : ℂ)
      let Z : ℂ := -sg * ((f1 * f2 * f3 : ℝ) : ℂ)
      let m1 : ℂ := ((f1 ^ 2 * (p 0 + p 1) + f3 ^ 2 * (p 0 + p 2) : ℝ) : ℂ)
      let m2 : ℂ := ((f1 ^ 2 * (p 0 + p 1) + f2 ^ 2 * (p 1 + p 2) : ℝ) : ℂ)
      let m3 : ℂ := ((f3 ^ 2 * (p 0 + p 2) + f2 ^ 2 * (p 1 + p 2) : ℝ) : ℂ)
      sg * match i, j with
        | 0, 0 => m1
        | 0, 1 => (fp1 * (p 0 + p 1) : ℂ) - Z
        | 0, 2 => (fp3 * (p 0 + p 2) : ℂ) + Z
        | 1, 0 => (fp1 * (p 0 + p 1) : ℂ) + Z
        | 1, 1 => m2
        | 1, 2 => (fp2 * (p 1 + p 2) : ℂ) - Z
        | 2, 0 => (fp3 * (p 0 + p 2) : ℂ) - Z
        | 2, 1 => (fp2 * (p 1 + p 2) : ℂ) + Z
        | 2, 2 => m3 := by
  rfl

@[simp]
theorem a2LaxM3CM_apply (g : ℝ) (x : PhaseSpace 3) (i j : Fin 3) :
    a2LaxM3CM g x i j =
      let q := x.1
      let p := x.2
      let f1 := calogeroMoserF (q 0 - q 1)
      let f2 := calogeroMoserF (q 1 - q 2)
      let f3 := calogeroMoserF (q 0 - q 2)
      let fp1 := calogeroMoserFp (q 0 - q 1)
      let fp2 := calogeroMoserFp (q 1 - q 2)
      let fp3 := calogeroMoserFp (q 0 - q 2)
      let c1 := Real.cosh (q 0 - q 1)
      let c2 := Real.cosh (q 1 - q 2)
      let c3 := Real.cosh (q 0 - q 2)
      let sg : ℂ := Complex.I * (Real.sqrt g : ℂ)
      let Z : ℂ := -sg * ((f1 * f2 * f3 : ℝ) : ℂ)
      let Z1 : ℂ := Z * ((c1 * c3 : ℝ) : ℂ)
      let Z2 : ℂ := Z * ((c1 * c2 : ℝ) : ℂ)
      let Z3 : ℂ := Z * ((c3 * c2 : ℝ) : ℂ)
      let m1 : ℂ := (((fp3 / f3) ^ 2 * p 0 - (fp2 / f2) ^ 2 * p 1 +
        (f3 ^ 2 - f2 ^ 2) * p 2 : ℝ) : ℂ)
      let m3 : ℂ := (((fp3 / f3) ^ 2 * p 2 - (fp1 / f1) ^ 2 * p 1 +
        (f3 ^ 2 - f1 ^ 2) * p 0 : ℝ) : ℂ)
      sg * match i, j with
        | 0, 0 => m1
        | 0, 1 => (fp1 * (p 0 + p 1) : ℂ) - Z3
        | 0, 2 => (fp3 * (p 0 + p 2) : ℂ) + Z2
        | 1, 0 => (fp1 * (p 0 + p 1) : ℂ) + Z3
        | 1, 1 => 0
        | 1, 2 => (fp2 * (p 1 + p 2) : ℂ) - Z1
        | 2, 0 => (fp3 * (p 0 + p 2) : ℂ) - Z2
        | 2, 1 => (fp2 * (p 1 + p 2) : ℂ) + Z1
        | 2, 2 => m3 := by
  rfl

end Papers.arxiv_2307_15210
