module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Massimo Marino, Doriano Brogioli,
   "Covariant Lyapunov vectors as global solutions of a partial differential equation on the
   phase space", arXiv:2301.12543v2, https://arxiv.org/abs/2301.12543, DOI:
   https://doi.org/10.1088/1751-8121/ae1f6d. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Birkhoff.FlowErgodic.Basic
public import Mathlib.Analysis.Fourier.AddCircle
public import TauCeti.Geometry.Manifold.Flow.Complete
public import TauCeti.Geometry.Manifold.Foliation.Leaf
public import TauCeti.Geometry.Manifold.Instances.MappingTorus
public import TauCeti.Geometry.Manifold.Riemannian.Pullback.Descent
public import TauCeti.Geometry.Manifold.Riemannian.WithMetric.Basic
public import TauCeti.Geometry.Manifold.VectorField.MappingTorus

import PaperLib.Dynamics.Flow.SuspensionMeasure.Basic
import PaperLib.Dynamics.Flow.SuspensionMeasure.Ergodicity
import PaperLib.Dynamics.Torus.Automorphism
import TauCeti.Dynamics.CatMap
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Prod.Basic
import TauCeti.Geometry.Manifold.Riemannian.WarpedProd
import TauCeti.Geometry.Manifold.VectorField.LieBracket
import TauCeti.Geometry.Manifold.VectorField.Related

/-!
# Three-Dimensional Anosov Cat-Map Suspension Torus

This module constructs the compact connected three-dimensional smooth Anosov mapping torus
`CatSuspension` over Arnold's hyperbolic cat automorphism on `UnitAddCircle × UnitAddCircle`,
equipped with its smooth Sol-adapted Riemannian metric, global orthonormal eigenframe, rank-two
weak-unstable and weak-stable smooth foliations, closed zero-orbit, and ergodic Haar suspension
probability measure for Massimo Marino and Doriano Brogioli, `arXiv:2301.12543v2`
(`lyapunov.tex`).

## Main declarations

* `Papers.arxiv_2301_12543.catEigenval`, `Papers.arxiv_2301_12543.catLyapunovExp`,
  `Papers.arxiv_2301_12543.catUnstableVec`, `Papers.arxiv_2301_12543.catStableVec`:
  eigenvalue `(3 + √5) / 2`, Lyapunov exponent, and orthonormal eigenbasis of `!![2, 1; 1, 1]`.
* `Papers.arxiv_2301_12543.catDiffeo`, `Papers.arxiv_2301_12543.CatSuspension`: smooth cat
  automorphism `(x, y) ↦ (2x + y, x + y)` and compact 3D smooth Riemannian mapping torus.
* `Papers.arxiv_2301_12543.catVectorField`, `Papers.arxiv_2301_12543.catUnstableField`,
  `Papers.arxiv_2301_12543.catStableField`: smooth global orthonormal eigenframe on
  `CatSuspension`.
* `Papers.arxiv_2301_12543.catWeakUnstableFoliation`,
  `Papers.arxiv_2301_12543.catWeakStableFoliation`: smooth rank-two weak-unstable and weak-stable
  foliations on `CatSuspension`.
* `Papers.arxiv_2301_12543.catZeroOrbitSet`, `Papers.arxiv_2301_12543.catMeasure`: closed
  periodic zero-orbit and ergodic Haar suspension probability measure on `CatSuspension`.

## Source correspondence

* Section 3 (lines 365–375 of `arXiv:2301.12543v2`): `CatSuspension`, `catVectorField`,
  `catUnstableField`, `catStableField`, `catMeasure`.
* Section 7 (lines 1305–1310 of `arXiv:2301.12543v2`): `catWeakUnstableFoliation`,
  `catWeakStableFoliation`.

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2301_12543

open Bundle Filter Function MeasureTheory Set TauCeti
open scoped ContDiff Manifold RealInnerProductSpace Topology

/-! ### 1. Hyperbolic eigenvalues and orthonormal eigenbasis of the cat matrix -/

/-- Expanding eigenvalue `(3 + √5) / 2` of Arnold's cat matrix `!![2, 1; 1, 1]`. -/
def catEigenval : ℝ := (3 + Real.sqrt 5) / 2
/-- Definitional formula for `catEigenval`. -/
theorem catEigenval_def : catEigenval = (3 + Real.sqrt 5) / 2 := by rfl

/-- Strict lower bound `1 < catEigenval`. -/
theorem one_lt_catEigenval : 1 < catEigenval := by
  rw [catEigenval_def]
  have : (2 : ℝ) < Real.sqrt 5 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  linarith
/-- Positivity of `catEigenval`. -/
theorem catEigenval_pos : 0 < catEigenval := zero_lt_one.trans one_lt_catEigenval
/-- Nonvanishing of `catEigenval`. -/
theorem catEigenval_ne_zero : catEigenval ≠ 0 := catEigenval_pos.ne'

/-- Characteristic quadratic equation `catEigenval ^ 2 = 3 * catEigenval - 1`. -/
theorem catEigenval_sq : catEigenval ^ 2 = 3 * catEigenval - 1 := by
  rw [catEigenval_def]; have := Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num); nlinarith
/-- Product of `catEigenval` with its algebraic conjugate `(3 - √5) / 2`. -/
theorem catEigenval_mul_conj : catEigenval * ((3 - Real.sqrt 5) / 2) = 1 := by
  rw [catEigenval_def]; have := Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num); nlinarith
/-- Explicit formula for `catEigenval⁻¹`. -/
theorem catEigenval_inv : catEigenval⁻¹ = (3 - Real.sqrt 5) / 2 :=
  inv_eq_of_mul_eq_one_right catEigenval_mul_conj
/-- Trace relation `catEigenval + catEigenval⁻¹ = 3`. -/
theorem catEigenval_add_inv : catEigenval + catEigenval⁻¹ = 3 := by
  rw [catEigenval_inv, catEigenval_def]; ring

/-- Positive Lyapunov exponent `log ((3 + √5) / 2)` of the cat suspension flow. -/
def catLyapunovExp : ℝ := Real.log catEigenval
/-- Definitional formula for `catLyapunovExp`. -/
theorem catLyapunovExp_def : catLyapunovExp = Real.log catEigenval := by rfl
/-- Strict positivity `0 < catLyapunovExp`. -/
theorem catLyapunovExp_pos : 0 < catLyapunovExp := Real.log_pos one_lt_catEigenval
/-- Nonvanishing of `catLyapunovExp`. -/
theorem catLyapunovExp_ne_zero : catLyapunovExp ≠ 0 := catLyapunovExp_pos.ne'

@[simp, grind =]
theorem exp_catLyapunovExp : Real.exp catLyapunovExp = catEigenval := Real.exp_log catEigenval_pos
/-- Exponential of `-catLyapunovExp` equals `(3 - √5) / 2`. -/
theorem exp_neg_catLyapunovExp : Real.exp (-catLyapunovExp) = (3 - Real.sqrt 5) / 2 := by
  rw [Real.exp_neg, exp_catLyapunovExp, catEigenval_inv]
/-- Exponential of `-catLyapunovExp` equals `catEigenval⁻¹`. -/
theorem exp_neg_catLyapunovExp_eq_inv : Real.exp (-catLyapunovExp) = catEigenval⁻¹ := by
  rw [Real.exp_neg, exp_catLyapunovExp]

/-- Integer multiples of `catLyapunovExp` exponentiate to integer powers of `catEigenval`. -/
theorem exp_catLyapunovExp_mul_intCast (k : ℤ) :
    Real.exp (catLyapunovExp * k) = catEigenval ^ k := by
  induction k using Int.induction_on with
  | zero => simp
  | succ n ih =>
    push_cast at ih ⊢
    rw [mul_add, mul_one, Real.exp_add, ih, exp_catLyapunovExp, zpow_add_one₀ catEigenval_ne_zero]
  | pred n ih =>
    push_cast at ih ⊢
    rw [mul_sub, mul_one, Real.exp_sub, ih, exp_catLyapunovExp, zpow_sub_one₀ catEigenval_ne_zero,
      div_eq_mul_inv]
/-- Negative integer multiples of `catLyapunovExp` exponentiate to `catEigenval ^ (-k)`. -/
theorem exp_neg_catLyapunovExp_mul_intCast (k : ℤ) :
    Real.exp (-catLyapunovExp * k) = catEigenval ^ (-k) := by
  rw [show -catLyapunovExp * (k : ℝ) = catLyapunovExp * ((-k : ℤ) : ℝ) by push_cast; ring,
    exp_catLyapunovExp_mul_intCast]

private def catNormDenom : ℝ := Real.sqrt (1 + (catEigenval - 2) ^ 2)
private lemma catNormDenom_ne_zero : catNormDenom ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
private lemma catNormDenom_sq : catNormDenom ^ 2 = 1 + (catEigenval - 2) ^ 2 :=
  Real.sq_sqrt (by positivity)

/-- Unit expanding eigenvector of `!![2, 1; 1, 1]` in `ℝ × ℝ` with eigenvalue `catEigenval`. -/
def catUnstableVec : ℝ × ℝ := (1 / catNormDenom, (catEigenval - 2) / catNormDenom)
/-- Definitional formula for `catUnstableVec`. -/
theorem catUnstableVec_def :
    catUnstableVec = (1 / Real.sqrt (1 + (catEigenval - 2) ^ 2),
      (catEigenval - 2) / Real.sqrt (1 + (catEigenval - 2) ^ 2)) := by rfl

/-- Unit contracting eigenvector of `!![2, 1; 1, 1]` in `ℝ × ℝ` with eigenvalue `catEigenval⁻¹`. -/
def catStableVec : ℝ × ℝ := (-(catEigenval - 2) / catNormDenom, 1 / catNormDenom)
/-- Definitional formula for `catStableVec`. -/
theorem catStableVec_def :
    catStableVec = (-(catEigenval - 2) / Real.sqrt (1 + (catEigenval - 2) ^ 2),
      1 / Real.sqrt (1 + (catEigenval - 2) ^ 2)) := by rfl

/-- Standard Euclidean dot product with `w` on `ℝ × ℝ` as a continuous linear functional. -/
def catDot (w : ℝ × ℝ) : (ℝ × ℝ) →L[ℝ] ℝ :=
  w.1 • ContinuousLinearMap.fst ℝ ℝ ℝ + w.2 • ContinuousLinearMap.snd ℝ ℝ ℝ
/-- Definitional formula for `catDot`. -/
theorem catDot_def (w : ℝ × ℝ) :
    catDot w = w.1 • ContinuousLinearMap.fst ℝ ℝ ℝ + w.2 • ContinuousLinearMap.snd ℝ ℝ ℝ := by rfl
/-- Coordinate formula for `catDot w v`. -/
@[grind =] theorem catDot_apply (w v : ℝ × ℝ) : catDot w v = w.1 * v.1 + w.2 * v.2 := by rfl
/-- Symmetry of `catDot`. -/
theorem catDot_comm (w v : ℝ × ℝ) : catDot w v = catDot v w := by simp only [catDot_apply]; ring
@[simp, grind =]
theorem catDot_catUnstableVec_self : catDot catUnstableVec catUnstableVec = 1 := by
  simp only [catDot_apply, catUnstableVec]
  have := catNormDenom_ne_zero; have := catNormDenom_sq; field_simp; linarith
@[simp, grind =]
theorem catDot_catStableVec_self : catDot catStableVec catStableVec = 1 := by
  simp only [catDot_apply, catStableVec]
  have := catNormDenom_ne_zero; have := catNormDenom_sq; field_simp; linarith
@[simp, grind =]
theorem catDot_catUnstableVec_catStableVec : catDot catUnstableVec catStableVec = 0 := by
  simp only [catDot_apply, catUnstableVec, catStableVec]; ring
@[simp, grind =]
theorem catDot_catStableVec_catUnstableVec : catDot catStableVec catUnstableVec = 0 := by
  rw [catDot_comm, catDot_catUnstableVec_catStableVec]

/-- Unit Euclidean squared norm of `catUnstableVec`. -/
theorem catUnstableVec_norm_sq :
    catUnstableVec.1 * catUnstableVec.1 + catUnstableVec.2 * catUnstableVec.2 = 1 :=
  catDot_catUnstableVec_self
/-- Unit Euclidean squared norm of `catStableVec`. -/
theorem catStableVec_norm_sq :
    catStableVec.1 * catStableVec.1 + catStableVec.2 * catStableVec.2 = 1 :=
  catDot_catStableVec_self
/-- Euclidean orthogonality of `catUnstableVec` and `catStableVec`. -/
theorem catUnstableVec_dot_catStableVec :
    catUnstableVec.1 * catStableVec.1 + catUnstableVec.2 * catStableVec.2 = 0 :=
  catDot_catUnstableVec_catStableVec

/-- Orthonormal expansion of any `v : ℝ × ℝ` along `catUnstableVec` and `catStableVec`. -/
theorem eq_catDot_smul_add (v : ℝ × ℝ) :
    catDot catUnstableVec v • catUnstableVec + catDot catStableVec v • catStableVec = v := by
  have := catNormDenom_ne_zero; have hsq := catNormDenom_sq
  ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
    catDot_apply, catUnstableVec, catStableVec] <;> field_simp <;> rw [hsq] <;> ring
/-- Linear independence of the eigenbasis `![catUnstableVec, catStableVec]` of `ℝ × ℝ`. -/
theorem linearIndependent_catEigenbasis : LinearIndependent ℝ ![catUnstableVec, catStableVec] := by
  rw [Fintype.linearIndependent_iff]; intro c hc i
  have hsum : c 0 • catUnstableVec + c 1 • catStableVec = 0 := by simpa [Fin.sum_univ_two] using hc
  fin_cases i
  · have h0 := congrArg (catDot catUnstableVec) hsum
    rwa [map_add, map_smul, map_smul, map_zero, catDot_catUnstableVec_self,
      catDot_catUnstableVec_catStableVec, smul_eq_mul, smul_eq_mul, mul_one, mul_zero,
      add_zero] at h0
  · have h1 := congrArg (catDot catStableVec) hsum
    rwa [map_add, map_smul, map_smul, map_zero, catDot_catStableVec_catUnstableVec,
      catDot_catStableVec_self, smul_eq_mul, smul_eq_mul, mul_zero, mul_one, zero_add] at h1

/-- Expanding eigenvector relation `(2 * u.1 + u.2, u.1 + u.2) = catEigenval • u`. -/
theorem catUnstableVec_eigen :
    (2 * catUnstableVec.1 + catUnstableVec.2, catUnstableVec.1 + catUnstableVec.2) =
      catEigenval • catUnstableVec := by
  have := catNormDenom_ne_zero; have := catEigenval_sq
  ext <;> simp only [catUnstableVec, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;>
    field_simp <;> linarith
/-- Contracting eigenvector relation `(2 * s.1 + s.2, s.1 + s.2) = catEigenval⁻¹ • s`. -/
theorem catStableVec_eigen :
    (2 * catStableVec.1 + catStableVec.2, catStableVec.1 + catStableVec.2) =
      catEigenval⁻¹ • catStableVec := by
  have := catNormDenom_ne_zero; have := catEigenval_ne_zero; have := catEigenval_sq
  ext <;> simp only [catStableVec, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;>
    field_simp <;> linarith

/-- Continuous linear automorphism `(x, y) ↦ (2x + y, x + y)` on `ℝ × ℝ` from `!![2, 1; 1, 1]`. -/
def catLinearEquiv : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun v ↦ (2 * v.1 + v.2, v.1 + v.2)
      map_add' := fun _ _ ↦ by ext <;> dsimp <;> ring
      map_smul' := fun _ _ ↦ by ext <;> dsimp <;> ring
      invFun := fun v ↦ (v.1 - v.2, -v.1 + 2 * v.2)
      left_inv := fun _ ↦ by ext <;> dsimp <;> ring
      right_inv := fun _ ↦ by ext <;> dsimp <;> ring }
@[simp, grind =]
theorem catLinearEquiv_apply (v : ℝ × ℝ) : catLinearEquiv v = (2 * v.1 + v.2, v.1 + v.2) := by rfl
@[simp, grind =]
theorem catLinearEquiv_symm_apply (v : ℝ × ℝ) :
    catLinearEquiv.symm v = (v.1 - v.2, -v.1 + 2 * v.2) := by rfl
/-- Unstable coordinate scaling under `catLinearEquiv`. -/
@[grind =] theorem catDot_catUnstableVec_catLinearEquiv (v : ℝ × ℝ) :
    catDot catUnstableVec (catLinearEquiv v) = catEigenval * catDot catUnstableVec v := by
  have hu1 := congrArg Prod.fst catUnstableVec_eigen
  have hu2 := congrArg Prod.snd catUnstableVec_eigen
  dsimp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at hu1 hu2
  simp only [catDot_apply, catLinearEquiv_apply]; linear_combination v.1 * hu1 + v.2 * hu2
/-- Stable coordinate scaling under `catLinearEquiv`. -/
@[grind =] theorem catDot_catStableVec_catLinearEquiv (v : ℝ × ℝ) :
    catDot catStableVec (catLinearEquiv v) = catEigenval⁻¹ * catDot catStableVec v := by
  have hs1 := congrArg Prod.fst catStableVec_eigen
  have hs2 := congrArg Prod.snd catStableVec_eigen
  dsimp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at hs1 hs2
  simp only [catDot_apply, catLinearEquiv_apply]; linear_combination v.1 * hs1 + v.2 * hs2

private lemma cle_one_apply (v : ℝ × ℝ) : (1 : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ)) v = v := rfl
private lemma cle_mul_apply (e₁ e₂ : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ)) (v : ℝ × ℝ) :
    (e₁ * e₂) v = e₁ (e₂ v) := rfl
private lemma cle_inv_apply (e : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ)) (v : ℝ × ℝ) :
    (e⁻¹ : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ)) v = e.symm v := rfl
private lemma catLinearEquiv_zpow_eigen {f : (ℝ × ℝ) → ℝ} {μ : ℝ} (hμ : μ ≠ 0)
    (hf : ∀ v, f (catLinearEquiv v) = μ * f v) (k : ℤ) (v : ℝ × ℝ) :
    f ((catLinearEquiv ^ k) v) = μ ^ k * f v := by
  have hsymm : ∀ w, f (catLinearEquiv.symm w) = μ⁻¹ * f w := fun w ↦ by
    have h := hf (catLinearEquiv.symm w); rw [ContinuousLinearEquiv.apply_symm_apply] at h
    calc f (catLinearEquiv.symm w)
        = μ⁻¹ * (μ * f (catLinearEquiv.symm w)) := by rw [← mul_assoc, inv_mul_cancel₀ hμ, one_mul]
      _ = μ⁻¹ * f w := by rw [← h]
  induction k using Int.induction_on generalizing v with
  | zero => simp [cle_one_apply]
  | succ n ih => rw [zpow_add_one, cle_mul_apply, ih, hf, zpow_add_one₀ hμ]; ring
  | pred n ih => rw [zpow_sub_one, cle_mul_apply, cle_inv_apply, ih, hsymm, zpow_sub_one₀ hμ]; ring

/-- Scaling of unstable coordinates under integer iterates of `catLinearEquiv`. -/
theorem catDot_catUnstableVec_catLinearEquiv_zpow (k : ℤ) (v : ℝ × ℝ) :
    catDot catUnstableVec ((catLinearEquiv ^ k) v) = catEigenval ^ k * catDot catUnstableVec v :=
  catLinearEquiv_zpow_eigen catEigenval_ne_zero catDot_catUnstableVec_catLinearEquiv k v
/-- Scaling of stable coordinates under integer iterates of `catLinearEquiv`. -/
theorem catDot_catStableVec_catLinearEquiv_zpow (k : ℤ) (v : ℝ × ℝ) :
    catDot catStableVec ((catLinearEquiv ^ k) v) = catEigenval ^ (-k) * catDot catStableVec v := by
  rw [catLinearEquiv_zpow_eigen (inv_ne_zero catEigenval_ne_zero)
    catDot_catStableVec_catLinearEquiv k v, inv_zpow, zpow_neg]
/-- Action of `catLinearEquiv ^ k` on `catUnstableVec`. -/
theorem catLinearEquiv_zpow_catUnstableVec (k : ℤ) :
    (catLinearEquiv ^ k) catUnstableVec = (catEigenval ^ k) • catUnstableVec := by
  rw [← eq_catDot_smul_add ((catLinearEquiv ^ k) catUnstableVec),
    catDot_catUnstableVec_catLinearEquiv_zpow, catDot_catStableVec_catLinearEquiv_zpow,
    catDot_catUnstableVec_self, catDot_catStableVec_catUnstableVec, mul_one, mul_zero, zero_smul,
    add_zero]
/-- Action of `catLinearEquiv ^ k` on `catStableVec`. -/
theorem catLinearEquiv_zpow_catStableVec (k : ℤ) :
    (catLinearEquiv ^ k) catStableVec = (catEigenval ^ (-k)) • catStableVec := by
  rw [← eq_catDot_smul_add ((catLinearEquiv ^ k) catStableVec),
    catDot_catUnstableVec_catLinearEquiv_zpow, catDot_catStableVec_catLinearEquiv_zpow,
    catDot_catUnstableVec_catStableVec, catDot_catStableVec_self, mul_zero, mul_one, zero_smul,
    zero_add]

/-! ### 2. Smooth cat torus diffeomorphism and linearized iterates -/

/-- Two-torus `UnitAddCircle × UnitAddCircle` underlying the cat-map suspension. -/
abbrev CatTorus : Type := UnitAddCircle × UnitAddCircle
/-- Smooth boundaryless model with corners `𝓘(ℝ).prod 𝓘(ℝ)` for `CatTorus`. -/
abbrev CatTorusModel : ModelWithCorners ℝ (ℝ × ℝ) (ModelProd ℝ ℝ) := 𝓘(ℝ).prod 𝓘(ℝ)

/-- Smooth hyperbolic cat automorphism `(x, y) ↦ (2 • x + y, x + y)` on `CatTorus`. -/
def catDiffeo : CatTorus ≃ₘ^∞⟮CatTorusModel, CatTorusModel⟯ CatTorus where
  toFun p := (2 • p.1 + p.2, p.1 + p.2)
  invFun p := (p.1 - p.2, -p.1 + 2 • p.2)
  left_inv p := by ext <;> dsimp <;> simp only [two_nsmul] <;> abel
  right_inv p := by ext <;> dsimp <;> simp only [two_nsmul] <;> abel
  contMDiff_toFun := (((contMDiff_fst.add contMDiff_fst).add contMDiff_snd).congr
    fun _ ↦ by simp [two_nsmul]).prodMk (contMDiff_fst.add contMDiff_snd)
  contMDiff_invFun := (contMDiff_fst.sub contMDiff_snd).prodMk
    ((contMDiff_fst.neg.add (contMDiff_snd.add contMDiff_snd)).congr fun _ ↦ by simp [two_nsmul])
/-- Definitional formula for `catDiffeo`. -/
theorem catDiffeo_def (p : CatTorus) : catDiffeo p = (2 • p.1 + p.2, p.1 + p.2) := by rfl
@[simp, grind =]
theorem catDiffeo_apply (p : CatTorus) : catDiffeo p = (2 • p.1 + p.2, p.1 + p.2) := by rfl
@[simp, grind =]
theorem catDiffeo_symm_apply (p : CatTorus) :
    catDiffeo.symm p = (p.1 - p.2, -p.1 + 2 • p.2) := by rfl
/-- Fixed point `(0, 0)` of `catDiffeo`. -/
@[grind =] theorem catDiffeo_zero : catDiffeo (0, 0) = (0, 0) := by simp
@[simp, grind =]
theorem catDiffeo_zpow_zero (k : ℤ) : (catDiffeo ^ k) (0, 0) = (0, 0) := by
  induction k using Int.induction_on with
  | zero => simp
  | succ n ih => rw [zpow_add_one, Diffeomorph.mul_apply, catDiffeo_zero, ih]
  | pred n ih =>
    rw [zpow_sub_one, Diffeomorph.mul_apply, Diffeomorph.inv_apply, catDiffeo_symm_apply]
    simpa using ih

private abbrev torusProj : ℝ × ℝ → CatTorus :=
  Prod.map ((↑) : ℝ → UnitAddCircle) ((↑) : ℝ → UnitAddCircle)
private lemma torusProj_add (u v : ℝ × ℝ) : torusProj (u + v) = torusProj u + torusProj v := by
  ext <;> simp [torusProj]
private lemma torusProj_sub (u v : ℝ × ℝ) : torusProj (u - v) = torusProj u - torusProj v := by
  ext <;> simp [torusProj]

private lemma catDiffeo_zpow_torusProj (k : ℤ) (v : ℝ × ℝ) :
    (catDiffeo ^ k) (torusProj v) = torusProj ((catLinearEquiv ^ k) v) := by
  have h1 : ∀ w, catDiffeo (torusProj w) = torusProj (catLinearEquiv w) := fun w ↦ by
    ext <;> simp [torusProj, two_nsmul, two_mul]
  have hinv : ∀ w, catDiffeo.symm (torusProj w) = torusProj (catLinearEquiv.symm w) := fun w ↦
    catDiffeo.injective <| by
      change catDiffeo _ = catDiffeo _
      rw [Diffeomorph.apply_symm_apply, h1, ContinuousLinearEquiv.apply_symm_apply]
  induction k using Int.induction_on generalizing v with
  | zero => simp [cle_one_apply]
  | succ n ih => rw [zpow_add_one, zpow_add_one, Diffeomorph.mul_apply, cle_mul_apply, h1, ih]
  | pred n ih =>
    rw [zpow_sub_one, zpow_sub_one, Diffeomorph.mul_apply, cle_mul_apply, Diffeomorph.inv_apply,
      cle_inv_apply, hinv, ih]

/-- Explicit differential of every integer iterate `catDiffeo ^ k` on `CatTorus`. -/
@[simp, grind =]
theorem mfderiv_catDiffeo_zpow (k : ℤ) (p : CatTorus) :
    mfderiv CatTorusModel CatTorusModel (catDiffeo ^ k) p =
      (catLinearEquiv ^ k).toContinuousLinearMap := by
  obtain ⟨v, rfl⟩ := AddCircle.prodMap_coe_surjective (p := 1) (q := 1) p
  change mfderiv CatTorusModel CatTorusModel (catDiffeo ^ k) (torusProj v) = _
  ext w
  let w₀ : TangentSpace 𝓘(ℝ, ℝ × ℝ) v :=
    (ContinuousLinearEquiv.refl ℝ (ℝ × ℝ) : TangentSpace CatTorusModel (torusProj v) ≃L[ℝ] _) w
  have hp := AddCircle.hasMFDerivAt_prodMap_coe 1 1 v
  have hpw : mfderiv 𝓘(ℝ, ℝ × ℝ) CatTorusModel torusProj v w₀ = w := by rw [hp.mfderiv]; rfl
  have hchain := mfderiv_comp_apply_of_eq v
    (((catDiffeo ^ k).contMDiff (torusProj v)).mdifferentiableAt (by simp))
    hp.mdifferentiableAt rfl w₀
  rw [hpw, show (catDiffeo ^ k) ∘ torusProj = torusProj ∘ (catLinearEquiv ^ k) from
    funext (catDiffeo_zpow_torusProj k)] at hchain
  have hlin : HasMFDerivAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (catLinearEquiv ^ k) v
      (catLinearEquiv ^ k).toContinuousLinearMap :=
    hasMFDerivAt_iff_hasFDerivAt.mpr (catLinearEquiv ^ k).toContinuousLinearMap.hasFDerivAt
  have hrhs := ((AddCircle.hasMFDerivAt_prodMap_coe 1 1 ((catLinearEquiv ^ k) v)).comp v
    hlin).congr_mfderiv (ContinuousLinearMap.id_comp _)
  exact hchain.symm.trans (DFunLike.congr_fun hrhs.mfderiv w₀)
@[simp, grind =]
theorem mfderiv_catDiffeo (p : CatTorus) :
    mfderiv CatTorusModel CatTorusModel catDiffeo p = catLinearEquiv.toContinuousLinearMap := by
  have h := mfderiv_catDiffeo_zpow 1 p; rwa [zpow_one, zpow_one] at h

/-! ### 3. Sol-adapted smooth Riemannian metric and `CatSuspension` carrier -/

/-- Smooth boundaryless model with corners `𝓘(ℝ).prod (𝓘(ℝ).prod 𝓘(ℝ))` for `CatSuspension`. -/
abbrev CatModel : ModelWithCorners ℝ (ℝ × (ℝ × ℝ)) (ModelProd ℝ (ModelProd ℝ ℝ)) :=
  𝓘(ℝ).prod CatTorusModel

/-- Canonical linear identification `TangentSpace CatModel q ≃L[ℝ] ℝ × (ℝ × ℝ)` on the cover. -/
def catCoverTangentEquiv (q : ℝ × CatTorus) : TangentSpace CatModel q ≃L[ℝ] ℝ × (ℝ × ℝ) :=
  ContinuousLinearEquiv.refl ℝ (ℝ × (ℝ × ℝ))

private def univTangentEquiv (w : ℝ × (ℝ × ℝ)) : TangentSpace CatModel w ≃L[ℝ] ℝ × (ℝ × ℝ) :=
  ContinuousLinearEquiv.refl ℝ (ℝ × (ℝ × ℝ))

private def solCoordEquiv : (ℝ × (ℝ × ℝ)) ≃L[ℝ] ((ℝ × ℝ) × ℝ) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun w ↦ ((w.1, catDot catUnstableVec w.2), catDot catStableVec w.2)
      map_add' := fun _ _ ↦ by ext <;> simp [map_add]
      map_smul' := fun _ _ ↦ by ext <;> simp [map_smul]
      invFun := fun q ↦ (q.1.1, q.1.2 • catUnstableVec + q.2 • catStableVec)
      left_inv := fun w ↦ Prod.ext rfl (eq_catDot_smul_add w.2)
      right_inv := fun q ↦ by
        ext <;> simp only [map_add, map_smul, catDot_catUnstableVec_self,
          catDot_catUnstableVec_catStableVec, catDot_catStableVec_catUnstableVec,
          catDot_catStableVec_self, smul_eq_mul, mul_one, mul_zero, add_zero, zero_add] }
private lemma hasMFDerivAt_solCoordEquiv (w : ℝ × (ℝ × ℝ)) :
    HasMFDerivAt CatModel ((𝓘(ℝ).prod 𝓘(ℝ)).prod 𝓘(ℝ)) solCoordEquiv w
      solCoordEquiv.toContinuousLinearMap := by
  have hd (u : ℝ × ℝ) : HasMFDerivAt CatModel 𝓘(ℝ) (fun z : ℝ × (ℝ × ℝ) ↦ catDot u z.2) w
      ((catDot u).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) :=
    (((hasMFDerivAt_fst (I := 𝓘(ℝ)) (I' := 𝓘(ℝ)) w.2).const_smul u.1).add
      ((hasMFDerivAt_snd (I := 𝓘(ℝ)) (I' := 𝓘(ℝ)) w.2).const_smul u.2)).comp w (hasMFDerivAt_snd w)
  exact (((hasMFDerivAt_fst w).prodMk (hd catUnstableVec)).prodMk
    (hd catStableVec)).congr_mfderiv (by ext <;> rfl)
private lemma contMDiff_solCoordEquiv {n : ℕ∞ω} :
    ContMDiff CatModel ((𝓘(ℝ).prod 𝓘(ℝ)).prod 𝓘(ℝ)) n solCoordEquiv :=
  let hd (u : ℝ × ℝ) : ContMDiff CatModel 𝓘(ℝ) n (fun z : ℝ × (ℝ × ℝ) ↦ catDot u z.2) :=
    (contMDiff_const.mul (contMDiff_fst.comp contMDiff_snd)).add
      (contMDiff_const.mul (contMDiff_snd.comp contMDiff_snd))
  (contMDiff_fst.prodMk (hd catUnstableVec)).prodMk (hd catStableVec)

private def catUnivMetric :
    ContMDiffRiemannianMetric CatModel ∞ (ℝ × (ℝ × ℝ))
      (fun w : ℝ × (ℝ × ℝ) ↦ TangentSpace CatModel w) :=
  let gR : ContMDiffRiemannianMetric 𝓘(ℝ) ∞ ℝ (fun t : ℝ ↦ TangentSpace 𝓘(ℝ) t) :=
    { riemannianMetricVectorSpace ℝ with
      contMDiff := (riemannianMetricVectorSpace ℝ).contMDiff.of_le le_top }
  let g12 := gR.warpedProdTangentSpace (fun t : ℝ ↦ Real.exp (catLyapunovExp * t))
    (contDiff_const.mul contDiff_id).exp.contMDiff (fun _ ↦ (Real.exp_pos _).ne') gR
  let g123 := g12.warpedProdTangentSpace (fun ta : ℝ × ℝ ↦ Real.exp (-catLyapunovExp * ta.1))
    (Real.contDiff_exp.contMDiff.comp (contMDiff_const.mul contMDiff_fst))
    (fun _ ↦ (Real.exp_pos _).ne') gR
  g123.pullback solCoordEquiv contMDiff_solCoordEquiv fun w ↦ by
    rw [(hasMFDerivAt_solCoordEquiv w).mfderiv]; exact solCoordEquiv.injective
private lemma catUnivMetric_inner (w : ℝ × (ℝ × ℝ)) (u v : TangentSpace CatModel w) :
    catUnivMetric.inner w u v =
      (univTangentEquiv w u).1 * (univTangentEquiv w v).1 +
        Real.exp (2 * catLyapunovExp * w.1) *
          catDot catUnstableVec (univTangentEquiv w u).2 *
          catDot catUnstableVec (univTangentEquiv w v).2 +
        Real.exp (-2 * catLyapunovExp * w.1) *
          catDot catStableVec (univTangentEquiv w u).2 *
          catDot catStableVec (univTangentEquiv w v).2 := by
  let r (t : ℝ) : TangentSpace 𝓘(ℝ) t ≃L[ℝ] ℝ := ContinuousLinearEquiv.refl ℝ ℝ
  have hgR (t : ℝ) (a b : TangentSpace 𝓘(ℝ) t) :
      (riemannianMetricVectorSpace ℝ).inner t a b = r t a * r t b := by
    change inner ℝ (r t a) (r t b) = r t a * r t b; simp [mul_comm]
  dsimp only [catUnivMetric]
  rw [ContMDiffRiemannianMetric.pullback_inner, (hasMFDerivAt_solCoordEquiv w).mfderiv,
    ContMDiffRiemannianMetric.warpedProdTangentSpace_inner,
    ContMDiffRiemannianMetric.warpedProdTangentSpace_inner]
  dsimp only []; rw [hgR, hgR, hgR]; simp only [TauCeti.Manifold.tangentSpaceProdEquiv_apply]
  have h1 : Real.exp (catLyapunovExp * (solCoordEquiv w).1.1) ^ 2 =
      Real.exp (2 * catLyapunovExp * w.1) := by
    change Real.exp (catLyapunovExp * w.1) ^ 2 = _; rw [← Real.exp_nat_mul]; ring_nf
  have h2 : Real.exp (-catLyapunovExp * (solCoordEquiv w).1.1) ^ 2 =
      Real.exp (-2 * catLyapunovExp * w.1) := by
    change Real.exp (-catLyapunovExp * w.1) ^ 2 = _; rw [← Real.exp_nat_mul]; ring_nf
  rw [h1, h2]
  change ((univTangentEquiv w u).1 * (univTangentEquiv w v).1 +
      Real.exp (2 * catLyapunovExp * w.1) *
        (catDot catUnstableVec (univTangentEquiv w u).2 *
          catDot catUnstableVec (univTangentEquiv w v).2)) +
      Real.exp (-2 * catLyapunovExp * w.1) *
        (catDot catStableVec (univTangentEquiv w u).2 *
          catDot catStableVec (univTangentEquiv w v).2) = _
  ring

private abbrev coverUnivProj : ℝ × (ℝ × ℝ) → ℝ × CatTorus := Prod.map id torusProj
private lemma isLocalDiffeomorph_coverUnivProj (n : ℕ∞ω) :
    IsLocalDiffeomorph CatModel CatModel n coverUnivProj :=
  (Diffeomorph.refl 𝓘(ℝ) ℝ n).isLocalDiffeomorph.prodMap
    ((AddCircle.isLocalDiffeomorph_coe 1 n).prodMap (AddCircle.isLocalDiffeomorph_coe 1 n))
private lemma coverUnivProj_surjective : Surjective coverUnivProj :=
  surjective_id.prodMap (AddCircle.prodMap_coe_surjective (p := 1) (q := 1))
private lemma mfderiv_coverUnivProj (w : ℝ × (ℝ × ℝ)) :
    mfderiv CatModel CatModel coverUnivProj w = ContinuousLinearMap.id ℝ (ℝ × (ℝ × ℝ)) := by
  have htor : HasMFDerivAt CatTorusModel CatTorusModel torusProj w.2
      (ContinuousLinearMap.id ℝ (ℝ × ℝ)) :=
    ((AddCircle.hasMFDerivAt_coe 1 w.2.1).prodMap
      (AddCircle.hasMFDerivAt_coe 1 w.2.2)).congr_mfderiv <| by
      rw [AddCircle.mfderiv_coe, AddCircle.mfderiv_coe]; ext <;> rfl
  exact (((hasMFDerivAt_id (I := 𝓘(ℝ)) w.1).prodMap htor).congr_mfderiv <| by
    rw [mfderiv_id, htor.mfderiv]; ext <;> rfl).mfderiv

/-- Smooth Sol-adapted Riemannian metric on the cyclic cover `ℝ × CatTorus`. -/
def catCoverMetric :
    ContMDiffRiemannianMetric CatModel ∞ (ℝ × (ℝ × ℝ))
      (fun q : ℝ × CatTorus ↦ TangentSpace CatModel q) :=
  catUnivMetric.descend (isLocalDiffeomorph_coverUnivProj (∞ + 1)) coverUnivProj_surjective <| by
    intro x x' v w v' w' hx hv hw
    rw [mfderiv_coverUnivProj, mfderiv_coverUnivProj] at hv hw
    have ht : x.1 = x'.1 := congrArg (Prod.fst : ℝ × CatTorus → ℝ) hx
    have hv' : univTangentEquiv x v = univTangentEquiv x' v' := hv
    have hw' : univTangentEquiv x w = univTangentEquiv x' w' := hw
    rw [catUnivMetric_inner, catUnivMetric_inner, ht, hv', hw']
@[simp, grind =]
theorem catCoverMetric_inner (q : ℝ × CatTorus) (v w : TangentSpace CatModel q) :
    catCoverMetric.inner q v w =
      (catCoverTangentEquiv q v).1 * (catCoverTangentEquiv q w).1 +
        Real.exp (2 * catLyapunovExp * q.1) *
          catDot catUnstableVec (catCoverTangentEquiv q v).2 *
          catDot catUnstableVec (catCoverTangentEquiv q w).2 +
        Real.exp (-2 * catLyapunovExp * q.1) *
          catDot catStableVec (catCoverTangentEquiv q v).2 *
          catDot catStableVec (catCoverTangentEquiv q w).2 := by
  obtain ⟨x, rfl⟩ := coverUnivProj_surjective q
  let v₀ := (univTangentEquiv x).symm (catCoverTangentEquiv (coverUnivProj x) v)
  let w₀ := (univTangentEquiv x).symm (catCoverTangentEquiv (coverUnivProj x) w)
  have hv : mfderiv CatModel CatModel coverUnivProj x v₀ = v := by rw [mfderiv_coverUnivProj]; rfl
  have hw : mfderiv CatModel CatModel coverUnivProj x w₀ = w := by rw [mfderiv_coverUnivProj]; rfl
  conv_lhs => rw [← hv, ← hw]
  rw [catCoverMetric, ContMDiffRiemannianMetric.descend_inner_mfderiv, catUnivMetric_inner]; rfl

private lemma catCoverMetric_deck_compat
    (x x' : ℝ × CatTorus) (v w : TangentSpace CatModel x) (v' w' : TangentSpace CatModel x')
    (hx : uncurry (TauCeti.SmoothMappingTorus.mk catDiffeo) x =
      uncurry (TauCeti.SmoothMappingTorus.mk catDiffeo) x')
    (hv : mfderiv CatModel CatModel (uncurry (TauCeti.SmoothMappingTorus.mk catDiffeo)) x v =
      mfderiv CatModel CatModel (uncurry (TauCeti.SmoothMappingTorus.mk catDiffeo)) x' v')
    (hw : mfderiv CatModel CatModel (uncurry (TauCeti.SmoothMappingTorus.mk catDiffeo)) x w =
      mfderiv CatModel CatModel (uncurry (TauCeti.SmoothMappingTorus.mk catDiffeo)) x' w') :
    catCoverMetric.inner x v w = catCoverMetric.inner x' v' w' := by
  obtain ⟨k, htk, hpk⟩ := (TauCeti.SmoothMappingTorus.mk_eq_mk_iff catDiffeo).mp hx
  let D : ℝ × CatTorus → ℝ × CatTorus := fun q ↦ (q.1 + k, (catDiffeo ^ (-k)) q.2)
  have hDx : D x' = x := Prod.ext htk.symm hpk.symm
  have hD_diff : ContMDiff CatModel CatModel ∞ D :=
    (contMDiff_fst.add contMDiff_const).prodMk ((catDiffeo ^ (-k)).contMDiff.comp contMDiff_snd)
  have hfD : uncurry (TauCeti.SmoothMappingTorus.mk catDiffeo) ∘ D =
      uncurry (TauCeti.SmoothMappingTorus.mk catDiffeo) := by
    funext ⟨r, p⟩; simp [D, TauCeti.SmoothMappingTorus.mk_add_intCast]
  have hinj := ((TauCeti.SmoothMappingTorus.isLocalDiffeomorph_uncurry_mk
    catDiffeo).isInvertible_mfderiv (by simp) x).injective
  have hvec (u : TangentSpace CatModel x) (u' : TangentSpace CatModel x')
      (hu : mfderiv CatModel CatModel (uncurry (TauCeti.SmoothMappingTorus.mk catDiffeo)) x u =
        mfderiv CatModel CatModel (uncurry (TauCeti.SmoothMappingTorus.mk catDiffeo)) x' u') :
      catCoverTangentEquiv x u =
        ((catCoverTangentEquiv x' u').1,
          (catLinearEquiv ^ (-k)) (catCoverTangentEquiv x' u').2) := by
    have h1 : HasMFDerivAt CatModel 𝓘(ℝ) (fun q : ℝ × CatTorus ↦ q.1 + (k : ℝ)) x'
        ((ContinuousLinearMap.id ℝ ℝ).comp (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ))) :=
      ((hasFDerivAt_id x'.1).add_const (k : ℝ) |> hasMFDerivAt_iff_hasFDerivAt.mpr).comp x'
        (hasMFDerivAt_fst x')
    have hd := (((catDiffeo ^ (-k)).contMDiff x'.2).mdifferentiableAt (by simp)).hasMFDerivAt
    rw [mfderiv_catDiffeo_zpow] at hd
    have hm := DFunLike.congr_fun (h1.prodMk (hd.comp x' (hasMFDerivAt_snd x'))).mfderiv u'
    have hchain := mfderiv_comp_apply_of_eq x'
      (((TauCeti.SmoothMappingTorus.contMDiff_uncurry_mk catDiffeo) x).mdifferentiableAt (by simp))
      ((hD_diff x').mdifferentiableAt (by simp)) hDx u'
    rw [hfD] at hchain; have heq := hinj (hu.trans hchain); subst hDx
    exact (congrArg (catCoverTangentEquiv (D x')) heq).trans (congrArg (catCoverTangentEquiv _) hm)
  rw [catCoverMetric_inner, catCoverMetric_inner, hvec v v' hv, hvec w w' hw, htk]; dsimp only []
  rw [catDot_catUnstableVec_catLinearEquiv_zpow, catDot_catUnstableVec_catLinearEquiv_zpow,
    catDot_catStableVec_catLinearEquiv_zpow, catDot_catStableVec_catLinearEquiv_zpow]
  have hexp_u : Real.exp (2 * catLyapunovExp * (x'.1 + k)) =
      Real.exp (2 * catLyapunovExp * x'.1) * catEigenval ^ k * catEigenval ^ k := by
    rw [show 2 * catLyapunovExp * (x'.1 + (k : ℝ)) =
        2 * catLyapunovExp * x'.1 + (catLyapunovExp * k + catLyapunovExp * k) by ring,
      Real.exp_add, Real.exp_add, exp_catLyapunovExp_mul_intCast]; ring
  have hexp_s : Real.exp (-2 * catLyapunovExp * (x'.1 + k)) =
      Real.exp (-2 * catLyapunovExp * x'.1) * catEigenval ^ (-k) * catEigenval ^ (-k) := by
    rw [show -2 * catLyapunovExp * (x'.1 + (k : ℝ)) =
        -2 * catLyapunovExp * x'.1 + (-catLyapunovExp * k + -catLyapunovExp * k) by ring,
      Real.exp_add, Real.exp_add, exp_neg_catLyapunovExp_mul_intCast]; ring
  have hcan : catEigenval ^ k * catEigenval ^ (-k) = 1 := by
    rw [← zpow_add₀ catEigenval_ne_zero, add_neg_cancel, zpow_zero]
  simp only [neg_neg, hexp_u, hexp_s]
  linear_combination
    (Real.exp (2 * catLyapunovExp * x'.1) * (catEigenval ^ k * catEigenval ^ (-k) + 1) *
        catDot catUnstableVec (catCoverTangentEquiv x' v').2 *
        catDot catUnstableVec (catCoverTangentEquiv x' w').2 +
      Real.exp (-2 * catLyapunovExp * x'.1) * (catEigenval ^ (-k) * catEigenval ^ k + 1) *
        catDot catStableVec (catCoverTangentEquiv x' v').2 *
        catDot catStableVec (catCoverTangentEquiv x' w').2) * hcan

/-- Smooth Sol-adapted Riemannian metric descended to `TauCeti.SmoothMappingTorus catDiffeo`. -/
def catBaseMetric :
    ContMDiffRiemannianMetric CatModel ∞ (ℝ × (ℝ × ℝ))
      (fun y : TauCeti.SmoothMappingTorus catDiffeo ↦ TangentSpace CatModel y) :=
  catCoverMetric.descend
    (show IsLocalDiffeomorph CatModel CatModel (∞ + 1)
        (uncurry (TauCeti.SmoothMappingTorus.mk catDiffeo)) from
      TauCeti.SmoothMappingTorus.isLocalDiffeomorph_uncurry_mk catDiffeo)
    (TauCeti.SmoothMappingTorus.uncurry_mk_surjective catDiffeo) catCoverMetric_deck_compat

/-- Compact connected three-dimensional smooth Riemannian mapping torus over `catDiffeo`. -/
abbrev CatSuspension : Type := TauCeti.WithMetric catBaseMetric

/-- Equivalence projection `(t, p) ↦ [t, p]` onto `CatSuspension`. -/
def catMk (t : ℝ) (p : CatTorus) : CatSuspension :=
  TauCeti.WithMetric.toWithMetric catBaseMetric (TauCeti.SmoothMappingTorus.mk catDiffeo t p)
/-- Definitional formula for `catMk`. -/
theorem catMk_def (t : ℝ) (p : CatTorus) :
    catMk t p = TauCeti.WithMetric.toWithMetric catBaseMetric
      (TauCeti.SmoothMappingTorus.mk catDiffeo t p) := by rfl
@[simp, grind =]
theorem ofWithMetric_catMk (t : ℝ) (p : CatTorus) :
    (catMk t p).ofWithMetric = TauCeti.SmoothMappingTorus.mk catDiffeo t p := by rfl

/-- Surjectivity of `uncurry catMk : ℝ × CatTorus → CatSuspension`. -/
theorem uncurry_catMk_surjective : Surjective (uncurry catMk) := fun z ↦ by
  obtain ⟨⟨t, p⟩, hq⟩ := (TauCeti.SmoothMappingTorus.uncurry_mk_surjective catDiffeo) z.ofWithMetric
  have hq' : TauCeti.SmoothMappingTorus.mk catDiffeo t p = z.ofWithMetric := hq
  exact ⟨(t, p), by rw [uncurry_apply_pair, catMk_def, hq',
    TauCeti.WithMetric.toWithMetric_ofWithMetric]⟩
/-- Continuity of `uncurry catMk`. -/
theorem continuous_uncurry_catMk : Continuous (uncurry catMk) :=
  (TauCeti.WithMetric.continuous_toWithMetric (g := catBaseMetric)).comp
    (TauCeti.SmoothMappingTorus.continuous_uncurry_mk catDiffeo)
/-- `uncurry catMk` is a smooth local diffeomorphism. -/
theorem isLocalDiffeomorph_uncurry_catMk :
    IsLocalDiffeomorph CatModel CatModel ∞ (uncurry catMk) := fun q ↦ by
  have hto : IsLocalDiffeomorph CatModel CatModel ∞
      (TauCeti.WithMetric.toWithMetric catBaseMetric) := by
    rw [← TauCeti.WithMetric.coe_diffeomorph_symm (g := catBaseMetric) ∞]
    exact (TauCeti.WithMetric.diffeomorph catBaseMetric ∞).symm.isLocalDiffeomorph
  exact ((TauCeti.SmoothMappingTorus.isLocalDiffeomorph_uncurry_mk catDiffeo) q).comp _ _ (hto _)
/-- Smoothness of `uncurry catMk`. -/
theorem contMDiff_uncurry_catMk : ContMDiff CatModel CatModel ∞ (uncurry catMk) :=
  isLocalDiffeomorph_uncurry_catMk.contMDiff

/-- Orbit relation characterizing equality of points in `CatSuspension`. -/
theorem catMk_eq_catMk_iff {t s : ℝ} {p q : CatTorus} :
    catMk t p = catMk s q ↔ ∃ k : ℤ, t = s + k ∧ p = (catDiffeo ^ (-k)) q := by
  rw [catMk_def, catMk_def, TauCeti.WithMetric.toWithMetric_inj,
    TauCeti.SmoothMappingTorus.mk_eq_mk_iff]
@[simp, grind =]
theorem catMk_add_intCast (t : ℝ) (k : ℤ) (p : CatTorus) :
    catMk (t + k) p = catMk t ((catDiffeo ^ k) p) := by
  rw [catMk_def, catMk_def, TauCeti.SmoothMappingTorus.mk_add_intCast]
@[simp, grind =]
theorem catMk_add_natCast (t : ℝ) (j : ℕ) (p : CatTorus) :
    catMk (t + j) p = catMk t ((⇑catDiffeo)^[j] p) := by
  rw [catMk_def, catMk_def, TauCeti.SmoothMappingTorus.mk_add_natCast]
@[simp, grind =]
theorem catMk_add_one (t : ℝ) (p : CatTorus) :
    catMk (t + 1) p = catMk t (catDiffeo p) := by
  rw [catMk_def, catMk_def, TauCeti.SmoothMappingTorus.mk_add_one]

/-- Hausdorff property of `CatSuspension`. -/
theorem catSuspension_t2Space : T2Space CatSuspension :=
  (TauCeti.WithMetric.homeomorph catBaseMetric).symm.t2Space
/-- Scoped Hausdorff instance on `CatSuspension`. -/
scoped instance instT2SpaceCatSuspension : T2Space CatSuspension := catSuspension_t2Space
/-- Second countability of `CatSuspension`. -/
theorem catSuspension_secondCountableTopology : SecondCountableTopology CatSuspension :=
  (TauCeti.WithMetric.homeomorph catBaseMetric).secondCountableTopology
/-- Scoped second-countability instance on `CatSuspension`. -/
scoped instance instSecondCountableTopologyCatSuspension :
    SecondCountableTopology CatSuspension := catSuspension_secondCountableTopology
/-- Scoped `C^(∞ + 1)` manifold instance on `CatSuspension` for smooth foliations. -/
scoped instance instIsManifoldCatSuspensionSucc : IsManifold CatModel (∞ + 1) CatSuspension :=
  IsManifold.of_le (n := ∞) (by simp)
/-- Scoped `C²` manifold instance on `CatSuspension` for distribution brackets. -/
scoped instance instIsManifoldCatSuspensionTwo : IsManifold CatModel 2 CatSuspension :=
  IsManifold.of_le (n := ∞) (by simp)
/-- Scoped `C^(minSmoothness ℝ 2)` manifold instance on `CatSuspension` for Lie brackets. -/
scoped instance instIsManifoldCatSuspensionMinSmoothness :
    IsManifold CatModel (minSmoothness ℝ 2) CatSuspension :=
  IsManifold.of_le (n := ∞) (by simp)
/-- Nonemptiness of `CatSuspension`. -/
theorem catSuspension_nonempty : Nonempty CatSuspension := ⟨catMk 0 (0, 0)⟩
/-- Scoped nonemptiness instance on `CatSuspension`. -/
scoped instance instNonemptyCatSuspension : Nonempty CatSuspension := catSuspension_nonempty

/-- Compactness of `CatSuspension`. -/
theorem catSuspension_compactSpace : CompactSpace CatSuspension := by
  refine ⟨?_⟩
  have huniv : (univ : Set CatSuspension) =
      uncurry catMk '' (Icc (0 : ℝ) 1 ×ˢ (univ : Set CatTorus)) := by
    ext z; simp only [mem_univ, true_iff, mem_image]
    obtain ⟨⟨t, p⟩, rfl⟩ := uncurry_catMk_surjective z
    refine ⟨(t - ⌊t⌋, (catDiffeo ^ ⌊t⌋) p),
      ⟨⟨sub_nonneg.mpr (Int.floor_le t), (sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one t)).le⟩,
        trivial⟩, ?_⟩
    have h := catMk_add_intCast (t - ⌊t⌋) ⌊t⌋ p; rw [sub_add_cancel] at h; exact h.symm
  rw [huniv]; exact (isCompact_Icc.prod isCompact_univ).image continuous_uncurry_catMk
/-- Scoped compactness instance on `CatSuspension`. -/
scoped instance instCompactSpaceCatSuspension : CompactSpace CatSuspension :=
  catSuspension_compactSpace
/-- Connectedness of `CatSuspension`. -/
theorem catSuspension_connectedSpace : ConnectedSpace CatSuspension :=
  uncurry_catMk_surjective.connectedSpace continuous_uncurry_catMk
/-- Scoped connectedness instance on `CatSuspension`. -/
scoped instance instConnectedSpaceCatSuspension : ConnectedSpace CatSuspension :=
  catSuspension_connectedSpace
/-- Tangent space dimension `finrank ℝ (TangentSpace CatModel z) = 3` at every point `z`. -/
theorem finrank_tangentSpace_catSuspension (z : CatSuspension) :
    Module.finrank ℝ (TangentSpace CatModel z) = 3 := by
  change Module.finrank ℝ (ℝ × (ℝ × ℝ)) = 3
  rw [Module.finrank_prod, Module.finrank_prod, Module.finrank_self]

/-- Local Riemannian isometry identity for `uncurry catMk`. -/
theorem inner_mfderiv_uncurry_catMk (q : ℝ × CatTorus) (v w : TangentSpace CatModel q) :
    inner ℝ (mfderiv CatModel CatModel (uncurry catMk) q v)
        (mfderiv CatModel CatModel (uncurry catMk) q w) = catCoverMetric.inner q v w := by
  obtain ⟨t, p⟩ := q; rw [TauCeti.WithMetric.inner_def]
  have hm (u : TangentSpace CatModel (t, p)) :
      mfderiv CatModel CatModel TauCeti.WithMetric.ofWithMetric (uncurry catMk (t, p))
        (mfderiv CatModel CatModel (uncurry catMk) (t, p) u) =
        mfderiv CatModel CatModel (uncurry (TauCeti.SmoothMappingTorus.mk catDiffeo)) (t, p) u :=
    (mfderiv_comp_apply_of_eq (t, p)
      ((TauCeti.WithMetric.contMDiff_ofWithMetric (g := catBaseMetric) (k := ∞)
        (uncurry catMk (t, p))).mdifferentiableAt (by simp))
      ((contMDiff_uncurry_catMk (t, p)).mdifferentiableAt (by simp)) rfl u).symm
  rw [hm v, hm w]
  change (catBaseMetric.inner (uncurry (TauCeti.SmoothMappingTorus.mk catDiffeo) (t, p))) _ _ = _
  rw [catBaseMetric, ContMDiffRiemannianMetric.descend_inner_mfderiv]

/-! ### 4. Suspension vector field, global orthonormal eigenframe, flow, and Lie brackets -/

private abbrev SolSpace : Type := ℝ × (ℝ × ℝ)
private abbrev SolVecField : Type := (w : SolSpace) → TangentSpace 𝓘(ℝ, SolSpace) w
private def toSolTan (w : SolSpace) : SolSpace ≃L[ℝ] TangentSpace 𝓘(ℝ, SolSpace) w :=
  (ContinuousLinearEquiv.refl ℝ SolSpace).symm
private lemma toSolTan_symm_apply (w : SolSpace) (x : SolSpace) :
    (toSolTan w).symm (toSolTan w x) = x := ContinuousLinearEquiv.symm_apply_apply _ _

private abbrev catUnivMk : SolSpace → CatSuspension := uncurry catMk ∘ coverUnivProj
private lemma catUnivMk_surjective : Surjective catUnivMk :=
  uncurry_catMk_surjective.comp coverUnivProj_surjective
private lemma isLocalDiffeomorph_catUnivMk :
    IsLocalDiffeomorph 𝓘(ℝ, SolSpace) CatModel ∞ catUnivMk := by
  have hcov : IsLocalDiffeomorph 𝓘(ℝ, SolSpace) CatModel ∞ coverUnivProj := by
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
    exact (Diffeomorph.refl 𝓘(ℝ) ℝ ∞).isLocalDiffeomorph.prodMap
      (AddCircle.isLocalDiffeomorph_prodMap_coe 1 1 ∞)
  exact fun w ↦ (hcov w).comp _ _ (isLocalDiffeomorph_uncurry_catMk (coverUnivProj w))
private lemma contMDiff_catUnivMk : ContMDiff 𝓘(ℝ, SolSpace) CatModel ∞ catUnivMk :=
  isLocalDiffeomorph_catUnivMk.contMDiff
private lemma mfderiv_catUnivMk_apply (w : SolSpace) (u : TangentSpace 𝓘(ℝ, SolSpace) w) :
    mfderiv 𝓘(ℝ, SolSpace) CatModel catUnivMk w u =
      mfderiv CatModel CatModel (uncurry catMk) (coverUnivProj w)
        ((catCoverTangentEquiv (coverUnivProj w)).symm ((toSolTan w).symm u)) := by
  have hcov : HasMFDerivAt 𝓘(ℝ, SolSpace) CatModel coverUnivProj w
      (ContinuousLinearMap.id ℝ SolSpace) := by
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
    refine ((hasMFDerivAt_id (I := 𝓘(ℝ)) w.1).prodMap
      (AddCircle.hasMFDerivAt_prodMap_coe 1 1 w.2)).congr_mfderiv ?_
    rw [mfderiv_id, AddCircle.mfderiv_prodMap_coe]; ext <;> rfl
  have hc := mfderiv_comp_apply_of_eq w
    ((contMDiff_uncurry_catMk (coverUnivProj w)).mdifferentiableAt (by simp))
    hcov.mdifferentiableAt rfl u
  rw [hcov.mfderiv] at hc; exact hc
private lemma inner_mfderiv_catUnivMk (w : SolSpace) (u v : TangentSpace 𝓘(ℝ, SolSpace) w) :
    inner ℝ (mfderiv 𝓘(ℝ, SolSpace) CatModel catUnivMk w u)
        (mfderiv 𝓘(ℝ, SolSpace) CatModel catUnivMk w v) =
      ((toSolTan w).symm u).1 * ((toSolTan w).symm v).1 +
        Real.exp (2 * catLyapunovExp * w.1) *
          catDot catUnstableVec ((toSolTan w).symm u).2 *
          catDot catUnstableVec ((toSolTan w).symm v).2 +
        Real.exp (-2 * catLyapunovExp * w.1) *
          catDot catStableVec ((toSolTan w).symm u).2 *
          catDot catStableVec ((toSolTan w).symm v).2 := by
  rw [mfderiv_catUnivMk_apply, mfderiv_catUnivMk_apply, inner_mfderiv_uncurry_catMk,
    catCoverMetric_inner]; rfl
private lemma mfderiv_congr_fun_heq {f g : SolSpace → CatSuspension} (h : f = g)
    (x : SolSpace) (u : TangentSpace 𝓘(ℝ, SolSpace) x) :
    mfderiv 𝓘(ℝ, SolSpace) CatModel f x u ≍ mfderiv 𝓘(ℝ, SolSpace) CatModel g x u := by
  subst h; rfl
private lemma section_smul_congr_heq (F : (z : CatSuspension) → TangentSpace CatModel z)
    {z₁ z₂ : CatSuspension} (h : z₁ = z₂) (c : ℝ) : c • F z₁ ≍ c • F z₂ := by subst h; rfl
private def descendSolField (V : SolVecField) (z : CatSuspension) : TangentSpace CatModel z :=
  cast (congrArg (TangentSpace CatModel) (surjInv_eq catUnivMk_surjective z))
    (mfderiv 𝓘(ℝ, SolSpace) CatModel catUnivMk (surjInv catUnivMk_surjective z)
      (V (surjInv catUnivMk_surjective z)))
private lemma mfderiv_catUnivMk_heq_of_deck {V : SolVecField}
    (hV : ∀ (w w' : SolSpace) (k : ℤ), w.1 = w'.1 + k →
      (toSolTan w).symm (V w) =
        (((toSolTan w').symm (V w')).1, (catLinearEquiv ^ (-k)) ((toSolTan w').symm (V w')).2))
    {w w' : SolSpace} (hw : catUnivMk w = catUnivMk w') :
    mfderiv 𝓘(ℝ, SolSpace) CatModel catUnivMk w (V w) ≍
      mfderiv 𝓘(ℝ, SolSpace) CatModel catUnivMk w' (V w') := by
  obtain ⟨k, htk, hpk⟩ := catMk_eq_catMk_iff.mp (show catMk w.1 (torusProj w.2) =
    catMk w'.1 (torusProj w'.2) from hw)
  obtain ⟨d, hd0, rfl⟩ : ∃ d : ℝ × ℝ, torusProj d = 0 ∧
      w = (w'.1 + k, (catLinearEquiv ^ (-k)) w'.2 + d) :=
    ⟨w.2 - (catLinearEquiv ^ (-k)) w'.2, by
      rw [torusProj_sub, hpk, catDiffeo_zpow_torusProj, sub_self],
      Prod.ext htk (add_sub_cancel _ _).symm⟩
  let D : SolSpace → SolSpace := fun x ↦ (x.1 + k, (catLinearEquiv ^ (-k)) x.2 + d)
  let L : SolSpace →L[ℝ] SolSpace :=
    (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
      ((catLinearEquiv ^ (-k)).toContinuousLinearMap.comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))
  have hD_deriv : HasMFDerivAt 𝓘(ℝ, SolSpace) 𝓘(ℝ, SolSpace) D w' L :=
    hasMFDerivAt_iff_hasFDerivAt.mpr <|
      (((hasFDerivAt_fst (p := w')).add_const (k : ℝ)).prodMk
        (((catLinearEquiv ^ (-k)).toContinuousLinearMap.hasFDerivAt.comp w'
          (hasFDerivAt_snd (p := w'))).add_const d)).congr_fderiv (by ext <;> rfl)
  have hfD : catUnivMk ∘ D = catUnivMk := funext fun x ↦ by
    change catMk (x.1 + k) (torusProj ((catLinearEquiv ^ (-k)) x.2 + d)) = catMk x.1 (torusProj x.2)
    rw [torusProj_add, hd0, add_zero, ← catDiffeo_zpow_torusProj, catMk_add_intCast,
      ← Diffeomorph.mul_apply, ← zpow_add, add_neg_cancel, zpow_zero, Diffeomorph.one_apply]
  have hchain := mfderiv_comp_apply_of_eq w'
    ((contMDiff_catUnivMk (D w')).mdifferentiableAt (by simp))
    hD_deriv.mdifferentiableAt rfl (V w')
  have hLu : mfderiv 𝓘(ℝ, SolSpace) 𝓘(ℝ, SolSpace) D w' (V w') = V (D w') := by
    apply (toSolTan (D w')).symm.injective; rw [hD_deriv.mfderiv]; exact (hV (D w') w' k rfl).symm
  rw [hLu] at hchain; exact (heq_of_eq hchain).symm.trans (mfderiv_congr_fun_heq hfD w' (V w'))
private lemma descendSolField_catUnivMk {V : SolVecField}
    (hV : ∀ (w w' : SolSpace) (k : ℤ), w.1 = w'.1 + k →
      (toSolTan w).symm (V w) =
        (((toSolTan w').symm (V w')).1, (catLinearEquiv ^ (-k)) ((toSolTan w').symm (V w')).2))
    (w : SolSpace) :
    descendSolField V (catUnivMk w) = mfderiv 𝓘(ℝ, SolSpace) CatModel catUnivMk w (V w) :=
  eq_of_heq <| (cast_heq _ _).trans
    (mfderiv_catUnivMk_heq_of_deck hV (surjInv_eq catUnivMk_surjective (catUnivMk w)))
private lemma descendSolField_totalSpace_eq {V : SolVecField}
    (hrel : ∀ w, descendSolField V (catUnivMk w) =
      mfderiv 𝓘(ℝ, SolSpace) CatModel catUnivMk w (V w))
    {w : SolSpace} {z : CatSuspension} (hw : catUnivMk w = z) :
    (⟨z, descendSolField V z⟩ : TangentBundle CatModel CatSuspension) =
      ⟨catUnivMk w, mfderiv 𝓘(ℝ, SolSpace) CatModel catUnivMk w (V w)⟩ := by
  subst hw; exact congrArg (fun v ↦ (⟨catUnivMk w, v⟩ : TangentBundle CatModel CatSuspension))
    (hrel w)
private lemma contMDiff_descendSolField {V : SolVecField}
    (hV : ContDiff ℝ ∞ (fun w : SolSpace ↦ (toSolTan w).symm (V w)))
    (hrel : ∀ w : SolSpace,
      descendSolField V (catUnivMk w) = mfderiv 𝓘(ℝ, SolSpace) CatModel catUnivMk w (V w)) :
    ContMDiff CatModel CatModel.tangent ∞ (T% (descendSolField V)) := fun z₀ ↦ by
  obtain ⟨w₀, rfl⟩ := catUnivMk_surjective z₀
  have hloc := isLocalDiffeomorph_catUnivMk w₀; set s := hloc.localInverse
  have hV_sec : ContMDiff 𝓘(ℝ, SolSpace) (𝓘(ℝ, SolSpace)).tangent ∞ (T% V) :=
    (contMDiff_vectorSpace_iff_contDiff (V := V)).2 hV
  have hcomp : ContMDiffAt CatModel CatModel.tangent ∞
      (tangentMap 𝓘(ℝ, SolSpace) CatModel catUnivMk ∘ (T% V) ∘ s) (catUnivMk w₀) :=
    (contMDiff_catUnivMk.contMDiff_tangentMap le_rfl).contMDiffAt.comp (catUnivMk w₀)
      ((hV_sec (s (catUnivMk w₀))).comp (catUnivMk w₀) hloc.contMDiffAt_localInverse)
  refine hcomp.congr_of_eventuallyEq ?_
  filter_upwards [s.open_source.mem_nhds hloc.localInverse_mem_source] with z hz
  exact descendSolField_totalSpace_eq hrel (hloc.localInverse_right_inv hz)
private def solTimeField : SolVecField := fun w ↦ toSolTan w (1, (0, 0))
private def solExpField (c : ℝ) (u : ℝ × ℝ) : SolVecField :=
  fun w ↦ toSolTan w (0, Real.exp (c * w.1) • u)
private lemma contDiff_solExpField (c : ℝ) (u : ℝ × ℝ) :
    ContDiff ℝ ∞ (fun w : SolSpace ↦ (toSolTan w).symm (solExpField c u w)) :=
  contDiff_const.prodMk (((contDiff_const.mul contDiff_fst).exp).smul contDiff_const)
private lemma solExpField_deck {c : ℝ} {u : ℝ × ℝ}
    (hu : ∀ k : ℤ, (catLinearEquiv ^ (-k)) u = Real.exp (c * k) • u)
    (w w' : SolSpace) (k : ℤ) (htk : w.1 = w'.1 + k) :
    (toSolTan w).symm (solExpField c u w) =
      (((toSolTan w').symm (solExpField c u w')).1,
        (catLinearEquiv ^ (-k)) ((toSolTan w').symm (solExpField c u w')).2) :=
  Prod.ext rfl <| by
    simp only [solExpField, toSolTan_symm_apply, htk, map_smul, hu k, smul_smul]
    rw [show c * (w'.1 + (k : ℝ)) = c * w'.1 + c * k by ring, Real.exp_add]

/-- Suspension vector field `∂_t` on `CatSuspension`, transported from `timeVectorField`. -/
def catVectorField (z : CatSuspension) : TangentSpace CatModel z :=
  mfderiv CatModel CatModel (TauCeti.WithMetric.toWithMetric catBaseMetric) z.ofWithMetric
    (TauCeti.SmoothMappingTorus.timeVectorField catDiffeo z.ofWithMetric)
/-- Definitional formula for `catVectorField`. -/
theorem catVectorField_def (z : CatSuspension) :
    catVectorField z =
      mfderiv CatModel CatModel (TauCeti.WithMetric.toWithMetric catBaseMetric) z.ofWithMetric
        (TauCeti.SmoothMappingTorus.timeVectorField catDiffeo z.ofWithMetric) := by rfl
/-- Coordinate expression of `catVectorField` at `catMk t p`. -/
theorem catVectorField_catMk (t : ℝ) (p : CatTorus) :
    catVectorField (catMk t p) =
      mfderiv CatModel CatModel (uncurry catMk) (t, p)
        ((catCoverTangentEquiv (t, p)).symm (1, 0)) := by
  rw [catVectorField_def, ofWithMetric_catMk, TauCeti.SmoothMappingTorus.timeVectorField_mk]
  have hc := (mfderiv_comp_apply_of_eq (t, p)
    ((TauCeti.WithMetric.contMDiff_toWithMetric (g := catBaseMetric) (k := ∞)
      (TauCeti.SmoothMappingTorus.mk catDiffeo t p)).mdifferentiableAt (by simp))
    (((TauCeti.SmoothMappingTorus.contMDiff_uncurry_mk catDiffeo) (t, p)).mdifferentiableAt
      (by simp))
    rfl ((TauCeti.Manifold.tangentSpaceProdEquiv (t, p)).symm (1, 0))).symm
  have hfn : TauCeti.WithMetric.toWithMetric catBaseMetric ∘
      uncurry (TauCeti.SmoothMappingTorus.mk catDiffeo) = uncurry catMk := rfl
  have hv : (TauCeti.Manifold.tangentSpaceProdEquiv (t, p)).symm (1, 0) =
      (catCoverTangentEquiv (t, p)).symm (1, 0) := by
    rw [TauCeti.Manifold.tangentSpaceProdEquiv_symm_apply (I := 𝓘(ℝ)) (J := CatTorusModel)]; rfl
  rw [hfn, hv] at hc; rw [hv]; exact hc
private lemma catVectorField_catUnivMk (w : SolSpace) :
    catVectorField (catUnivMk w) =
      mfderiv 𝓘(ℝ, SolSpace) CatModel catUnivMk w (solTimeField w) :=
  (catVectorField_catMk w.1 (torusProj w.2)).trans (mfderiv_catUnivMk_apply w (solTimeField w)).symm
/-- Smoothness of the suspension vector field `catVectorField`. -/
theorem contMDiff_catVectorField : ContMDiff CatModel CatModel.tangent ∞ (T% catVectorField) := by
  have heq : catVectorField = descendSolField solTimeField := funext fun z ↦ by
    obtain ⟨w, rfl⟩ := catUnivMk_surjective z
    refine (catVectorField_catUnivMk w).trans
      (descendSolField_catUnivMk (V := solTimeField) (fun _ _ k _ ↦ ?_) w).symm
    simp only [solTimeField, toSolTan_symm_apply]
    exact Prod.ext rfl (map_zero (catLinearEquiv ^ (-k))).symm
  rw [heq]
  exact contMDiff_descendSolField contDiff_const fun w ↦ by rw [← heq, catVectorField_catUnivMk]
/-- Completeness of `catVectorField` on the compact manifold `CatSuspension`. -/
theorem isCompleteVectorField_catVectorField : IsCompleteVectorField catVectorField :=
  TauCeti.isCompleteVectorField_of_compactSpace (contMDiff_catVectorField.of_le (by simp))

/-- Explicit evaluation of `TauCeti.flowOf catVectorField` via `SmoothMappingTorus.flow`. -/
theorem flowOf_catVectorField_eq (s : ℝ) (z : CatSuspension) :
    TauCeti.flowOf catVectorField s z =
      TauCeti.WithMetric.toWithMetric catBaseMetric
        (TauCeti.SmoothMappingTorus.flow catDiffeo s z.ofWithMetric) := by
  let γ : ℝ → CatSuspension := fun r ↦
    TauCeti.WithMetric.toWithMetric catBaseMetric
      (TauCeti.SmoothMappingTorus.flow catDiffeo r z.ofWithMetric)
  have hγ : IsMIntegralCurve γ catVectorField := fun r ↦ by
    refine ((TauCeti.WithMetric.hasMFDerivAt_toWithMetric (g := catBaseMetric)
      (TauCeti.SmoothMappingTorus.flow catDiffeo r z.ofWithMetric)).comp r
      (TauCeti.SmoothMappingTorus.isMIntegralCurve_flow catDiffeo z.ofWithMetric r)).congr_mfderiv
      (ContinuousLinearMap.ext fun a ↦ ?_)
    let eγ : TangentSpace CatModel (γ r) ≃L[ℝ] ℝ × (ℝ × ℝ) :=
      ContinuousLinearEquiv.refl ℝ (ℝ × (ℝ × ℝ))
    let ef : TangentSpace CatModel (TauCeti.SmoothMappingTorus.flow catDiffeo r z.ofWithMetric)
        ≃L[ℝ] ℝ × (ℝ × ℝ) := ContinuousLinearEquiv.refl ℝ (ℝ × (ℝ × ℝ))
    apply eγ.injective
    let r1 : TangentSpace 𝓘(ℝ) r ≃L[ℝ] ℝ := ContinuousLinearEquiv.refl ℝ ℝ
    have hval : eγ (catVectorField (γ r)) =
        ef (TauCeti.SmoothMappingTorus.timeVectorField catDiffeo
          (TauCeti.SmoothMappingTorus.flow catDiffeo r z.ofWithMetric)) := by
      rw [catVectorField_def, TauCeti.WithMetric.ofWithMetric_toWithMetric,
        TauCeti.WithMetric.mfderiv_toWithMetric_apply]; rfl
    change r1 a • ef (TauCeti.SmoothMappingTorus.timeVectorField catDiffeo
        (TauCeti.SmoothMappingTorus.flow catDiffeo r z.ofWithMetric)) =
      r1 a • eγ (catVectorField (γ r))
    rw [hval]
  have hf := TauCeti.flowOf_eq_of_isMIntegralCurve (contMDiff_catVectorField.of_le (by simp)) hγ s
  simpa [γ, TauCeti.WithMetric.toWithMetric_ofWithMetric] using hf
/-- Action of `TauCeti.flowOf catVectorField s` on `catMk t p`. -/
@[grind =] theorem flowOf_catVectorField_catMk (s t : ℝ) (p : CatTorus) :
    TauCeti.flowOf catVectorField s (catMk t p) = catMk (t + s) p := by
  rw [flowOf_catVectorField_eq, ofWithMetric_catMk, TauCeti.SmoothMappingTorus.flow_mk, catMk_def]

/-- Smooth unit expanding vector field on `CatSuspension`. -/
def catUnstableField : (z : CatSuspension) → TangentSpace CatModel z :=
  descendSolField (solExpField (-catLyapunovExp) catUnstableVec)
private lemma catUnstableVec_deck (k : ℤ) :
    (catLinearEquiv ^ (-k)) catUnstableVec = Real.exp (-catLyapunovExp * k) • catUnstableVec := by
  rw [catLinearEquiv_zpow_catUnstableVec, exp_neg_catLyapunovExp_mul_intCast]
private lemma catUnstableField_catUnivMk (w : SolSpace) :
    catUnstableField (catUnivMk w) =
      mfderiv 𝓘(ℝ, SolSpace) CatModel catUnivMk w
        (solExpField (-catLyapunovExp) catUnstableVec w) :=
  descendSolField_catUnivMk (solExpField_deck catUnstableVec_deck) w
/-- Coordinate expression of `catUnstableField` at `catMk t p`. -/
theorem catUnstableField_catMk (t : ℝ) (p : CatTorus) :
    catUnstableField (catMk t p) =
      mfderiv CatModel CatModel (uncurry catMk) (t, p)
        ((catCoverTangentEquiv (t, p)).symm
          (0, Real.exp (-catLyapunovExp * t) • catUnstableVec)) := by
  obtain ⟨v, rfl⟩ := AddCircle.prodMap_coe_surjective (p := 1) (q := 1) p
  exact (catUnstableField_catUnivMk (t, v)).trans (mfderiv_catUnivMk_apply (t, v) _)
/-- Smoothness of `catUnstableField`. -/
theorem contMDiff_catUnstableField :
    ContMDiff CatModel CatModel.tangent ∞ (T% catUnstableField) :=
  contMDiff_descendSolField (contDiff_solExpField _ _) catUnstableField_catUnivMk

/-- Smooth unit contracting vector field on `CatSuspension`. -/
def catStableField : (z : CatSuspension) → TangentSpace CatModel z :=
  descendSolField (solExpField catLyapunovExp catStableVec)
private lemma catStableVec_deck (k : ℤ) :
    (catLinearEquiv ^ (-k)) catStableVec = Real.exp (catLyapunovExp * k) • catStableVec := by
  rw [catLinearEquiv_zpow_catStableVec, neg_neg, exp_catLyapunovExp_mul_intCast]
private lemma catStableField_catUnivMk (w : SolSpace) :
    catStableField (catUnivMk w) =
      mfderiv 𝓘(ℝ, SolSpace) CatModel catUnivMk w (solExpField catLyapunovExp catStableVec w) :=
  descendSolField_catUnivMk (solExpField_deck catStableVec_deck) w
/-- Coordinate expression of `catStableField` at `catMk t p`. -/
theorem catStableField_catMk (t : ℝ) (p : CatTorus) :
    catStableField (catMk t p) =
      mfderiv CatModel CatModel (uncurry catMk) (t, p)
        ((catCoverTangentEquiv (t, p)).symm (0, Real.exp (catLyapunovExp * t) • catStableVec)) := by
  obtain ⟨v, rfl⟩ := AddCircle.prodMap_coe_surjective (p := 1) (q := 1) p
  exact (catStableField_catUnivMk (t, v)).trans (mfderiv_catUnivMk_apply (t, v) _)
/-- Smoothness of `catStableField`. -/
theorem contMDiff_catStableField : ContMDiff CatModel CatModel.tangent ∞ (T% catStableField) :=
  contMDiff_descendSolField (contDiff_solExpField _ _) catStableField_catUnivMk

/-- Unit Riemannian inner product of `catVectorField` with itself. -/
@[grind =] theorem inner_catVectorField_self (z : CatSuspension) :
    inner ℝ (catVectorField z) (catVectorField z) = 1 := by
  obtain ⟨w, rfl⟩ := catUnivMk_surjective z
  rw [catVectorField_catUnivMk, inner_mfderiv_catUnivMk]; simp [solTimeField, catDot_apply]
/-- Unit Riemannian inner product of `catUnstableField` with itself. -/
@[grind =] theorem inner_catUnstableField_self (z : CatSuspension) :
    inner ℝ (catUnstableField z) (catUnstableField z) = 1 := by
  obtain ⟨w, rfl⟩ := catUnivMk_surjective z
  rw [catUnstableField_catUnivMk, inner_mfderiv_catUnivMk]
  simp only [solExpField, toSolTan_symm_apply, map_smul, catDot_catUnstableVec_self,
    catDot_catStableVec_catUnstableVec, smul_eq_mul, mul_one, mul_zero, zero_add, add_zero]
  rw [← Real.exp_add, ← Real.exp_add,
    show 2 * catLyapunovExp * w.1 + -catLyapunovExp * w.1 + -catLyapunovExp * w.1 = 0 by ring,
    Real.exp_zero]
/-- Unit Riemannian inner product of `catStableField` with itself. -/
@[grind =] theorem inner_catStableField_self (z : CatSuspension) :
    inner ℝ (catStableField z) (catStableField z) = 1 := by
  obtain ⟨w, rfl⟩ := catUnivMk_surjective z
  rw [catStableField_catUnivMk, inner_mfderiv_catUnivMk]
  simp only [solExpField, toSolTan_symm_apply, map_smul, catDot_catUnstableVec_catStableVec,
    catDot_catStableVec_self, smul_eq_mul, mul_zero, mul_one, zero_add]
  rw [← Real.exp_add, ← Real.exp_add,
    show -2 * catLyapunovExp * w.1 + catLyapunovExp * w.1 + catLyapunovExp * w.1 = 0 by ring,
    Real.exp_zero]

@[simp, grind =]
theorem norm_catVectorField (z : CatSuspension) : ‖catVectorField z‖ = 1 := by
  rw [norm_eq_sqrt_real_inner, inner_catVectorField_self, Real.sqrt_one]
@[simp, grind =]
theorem norm_catUnstableField (z : CatSuspension) : ‖catUnstableField z‖ = 1 := by
  rw [norm_eq_sqrt_real_inner, inner_catUnstableField_self, Real.sqrt_one]
@[simp, grind =]
theorem norm_catStableField (z : CatSuspension) : ‖catStableField z‖ = 1 := by
  rw [norm_eq_sqrt_real_inner, inner_catStableField_self, Real.sqrt_one]
@[simp, grind =]
theorem inner_catVectorField_catUnstableField (z : CatSuspension) :
    inner ℝ (catVectorField z) (catUnstableField z) = 0 := by
  obtain ⟨w, rfl⟩ := catUnivMk_surjective z
  rw [catVectorField_catUnivMk, catUnstableField_catUnivMk, inner_mfderiv_catUnivMk]
  simp [solTimeField, solExpField, catDot_apply]
@[simp, grind =]
theorem inner_catUnstableField_catVectorField (z : CatSuspension) :
    inner ℝ (catUnstableField z) (catVectorField z) = 0 := by
  rw [real_inner_comm, inner_catVectorField_catUnstableField]
@[simp, grind =]
theorem inner_catVectorField_catStableField (z : CatSuspension) :
    inner ℝ (catVectorField z) (catStableField z) = 0 := by
  obtain ⟨w, rfl⟩ := catUnivMk_surjective z
  rw [catVectorField_catUnivMk, catStableField_catUnivMk, inner_mfderiv_catUnivMk]
  simp [solTimeField, solExpField, catDot_apply]
@[simp, grind =]
theorem inner_catStableField_catVectorField (z : CatSuspension) :
    inner ℝ (catStableField z) (catVectorField z) = 0 := by
  rw [real_inner_comm, inner_catVectorField_catStableField]
@[simp, grind =]
theorem inner_catUnstableField_catStableField (z : CatSuspension) :
    inner ℝ (catUnstableField z) (catStableField z) = 0 := by
  obtain ⟨w, rfl⟩ := catUnivMk_surjective z
  rw [catUnstableField_catUnivMk, catStableField_catUnivMk, inner_mfderiv_catUnivMk]
  simp only [solExpField, toSolTan_symm_apply, map_smul, catDot_catUnstableVec_catStableVec,
    catDot_catStableVec_catUnstableVec, smul_eq_mul, mul_zero, zero_mul, add_zero]
@[simp, grind =]
theorem inner_catStableField_catUnstableField (z : CatSuspension) :
    inner ℝ (catStableField z) (catUnstableField z) = 0 := by
  rw [real_inner_comm, inner_catUnstableField_catStableField]

/-- Global orthonormal frame `![catVectorField z, catUnstableField z, catStableField z]`. -/
theorem orthonormal_catGlobalFrame (z : CatSuspension) :
    Orthonormal ℝ ![catVectorField z, catUnstableField z, catStableField z] :=
  ⟨fun i ↦ by fin_cases i <;> simp, fun {i j} hij ↦ by fin_cases i <;> fin_cases j <;> simp_all⟩

/-- Smoothness of `TauCeti.flowOf catVectorField s` on `CatSuspension`. -/
theorem contMDiff_flowOf_catVectorField (s : ℝ) :
    ContMDiff CatModel CatModel ∞ (TauCeti.flowOf catVectorField s) := by
  rw [show TauCeti.flowOf catVectorField s =
      TauCeti.WithMetric.toWithMetric catBaseMetric ∘
        TauCeti.SmoothMappingTorus.flow catDiffeo s ∘ TauCeti.WithMetric.ofWithMetric from
    funext (flowOf_catVectorField_eq s)]
  exact (TauCeti.WithMetric.contMDiff_toWithMetric (g := catBaseMetric)).comp
    ((TauCeti.SmoothMappingTorus.contMDiff_flow catDiffeo s).comp
      (TauCeti.WithMetric.contMDiff_ofWithMetric (g := catBaseMetric)))
@[simp, grind =]
theorem mfderiv_flowOf_catVectorField_self (s : ℝ) (z : CatSuspension) :
    mfderiv CatModel CatModel (TauCeti.flowOf catVectorField s) z (catVectorField z) =
      catVectorField (TauCeti.flowOf catVectorField s z) :=
  TauCeti.mfderiv_flowOf_apply_self (contMDiff_catVectorField.of_le (by simp))
    (isCompleteVectorField_catVectorField.mem_flowDomain s z)

private lemma mfderiv_flowOf_solExpField {c : ℝ} {u : ℝ × ℝ}
    {E : (z : CatSuspension) → TangentSpace CatModel z}
    (hE : ∀ w, E (catUnivMk w) = mfderiv 𝓘(ℝ, SolSpace) CatModel catUnivMk w (solExpField c u w))
    (s : ℝ) (z : CatSuspension) :
    mfderiv CatModel CatModel (TauCeti.flowOf catVectorField s) z (E z) =
      Real.exp (-c * s) • E (TauCeti.flowOf catVectorField s z) := by
  obtain ⟨w, rfl⟩ := catUnivMk_surjective z
  let T_s : SolSpace → SolSpace := fun x ↦ (x.1 + s, x.2)
  have hcomm : TauCeti.flowOf catVectorField s ∘ catUnivMk = catUnivMk ∘ T_s :=
    funext fun x ↦ flowOf_catVectorField_catMk s x.1 (torusProj x.2)
  have hT_deriv : HasMFDerivAt 𝓘(ℝ, SolSpace) 𝓘(ℝ, SolSpace) T_s w
      (ContinuousLinearMap.id ℝ SolSpace) :=
    hasMFDerivAt_iff_hasFDerivAt.mpr <|
      (((hasFDerivAt_fst (p := w)).add_const s).prodMk (hasFDerivAt_snd (p := w))).congr_fderiv
        (by ext <;> rfl)
  have hlhs := mfderiv_comp_apply_of_eq w
    ((contMDiff_flowOf_catVectorField s (catUnivMk w)).mdifferentiableAt (by simp))
    ((contMDiff_catUnivMk w).mdifferentiableAt (by simp)) rfl (solExpField c u w)
  have hrhs := mfderiv_comp_apply_of_eq w
    ((contMDiff_catUnivMk (T_s w)).mdifferentiableAt (by simp))
    hT_deriv.mdifferentiableAt rfl (solExpField c u w)
  have hTv : mfderiv 𝓘(ℝ, SolSpace) 𝓘(ℝ, SolSpace) T_s w (solExpField c u w) =
      Real.exp (-c * s) • solExpField c u (T_s w) := by
    apply (toSolTan (T_s w)).symm.injective; rw [hT_deriv.mfderiv, map_smul]
    change (0, Real.exp (c * w.1) • u) = Real.exp (-c * s) • (0, Real.exp (c * (w.1 + s)) • u)
    simp only [Prod.smul_mk, smul_zero, smul_smul, Prod.mk.injEq, true_and]
    rw [← Real.exp_add, show -c * s + c * (w.1 + s) = c * w.1 by ring]
  rw [hTv, map_smul, ← hE (T_s w)] at hrhs; rw [hE w]
  exact eq_of_heq <| (heq_of_eq hlhs.symm).trans <|
    (mfderiv_congr_fun_heq hcomm w (solExpField c u w)).trans <|
      (heq_of_eq hrhs).trans <|
        section_smul_congr_heq E (flowOf_catVectorField_catMk s w.1 (torusProj w.2)).symm _

@[simp, grind =]
theorem mfderiv_flowOf_catVectorField_catUnstableField (s : ℝ) (z : CatSuspension) :
    mfderiv CatModel CatModel (TauCeti.flowOf catVectorField s) z (catUnstableField z) =
      Real.exp (catLyapunovExp * s) • catUnstableField (TauCeti.flowOf catVectorField s z) := by
  simpa using mfderiv_flowOf_solExpField catUnstableField_catUnivMk s z
@[simp, grind =]
theorem mfderiv_flowOf_catVectorField_catStableField (s : ℝ) (z : CatSuspension) :
    mfderiv CatModel CatModel (TauCeti.flowOf catVectorField s) z (catStableField z) =
      Real.exp (-catLyapunovExp * s) • catStableField (TauCeti.flowOf catVectorField s z) :=
  mfderiv_flowOf_solExpField catStableField_catUnivMk s z

private lemma mlieBracket_solExpField {c : ℝ} {u : ℝ × ℝ}
    {E : (z : CatSuspension) → TangentSpace CatModel z}
    (hE_diff : ContMDiff CatModel CatModel.tangent ∞ (T% E))
    (hE : ∀ w, E (catUnivMk w) = mfderiv 𝓘(ℝ, SolSpace) CatModel catUnivMk w (solExpField c u w))
    (z : CatSuspension) :
    VectorField.mlieBracket CatModel catVectorField E z = c • E z := by
  obtain ⟨w, rfl⟩ := catUnivMk_surjective z
  have htime_mdiff : ContMDiff 𝓘(ℝ, SolSpace) (𝓘(ℝ, SolSpace)).tangent ∞ (T% solTimeField) :=
    (contMDiff_vectorSpace_iff_contDiff (V := solTimeField)).2 contDiff_const
  have hexp_mdiff : ContMDiff 𝓘(ℝ, SolSpace) (𝓘(ℝ, SolSpace)).tangent ∞ (T% (solExpField c u)) :=
    (contMDiff_vectorSpace_iff_contDiff (V := solExpField c u)).2 (contDiff_solExpField c u)
  have hrel := TauCeti.mfderiv_mlieBracket_of_eventually_related
    (f := catUnivMk) (V := solTimeField) (W := solExpField c u) (V' := catVectorField) (W' := E)
    (y := w) (contMDiff_catUnivMk w) (by simp)
    ((htime_mdiff w).mdifferentiableAt (by simp)) ((hexp_mdiff w).mdifferentiableAt (by simp))
    ((contMDiff_catVectorField (catUnivMk w)).mdifferentiableAt (by simp))
    ((hE_diff (catUnivMk w)).mdifferentiableAt (by simp))
    (Eventually.of_forall fun x ↦ (catVectorField_catUnivMk x).symm)
    (Eventually.of_forall fun x ↦ (hE x).symm)
  rw [← hrel, VectorField.mlieBracket_eq_lieBracket]
  let V₀ : SolSpace → SolSpace := fun _ ↦ (1, (0, 0))
  let W₀ : SolSpace → SolSpace := fun x ↦ (0, Real.exp (c * x.1) • u)
  have hf_exp : HasFDerivAt W₀
      ((0 : SolSpace →L[ℝ] ℝ).prod
        (((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) u)).comp
          (Real.exp (c * w.1) • (c • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ))))) w := by
    have hlin : HasFDerivAt (fun x : SolSpace ↦ c * x.1)
        (c • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)) w := by
      simpa [smul_eq_mul] using (hasFDerivAt_fst (p := w)).const_mul c
    exact (hasFDerivAt_const (0 : ℝ) w).prodMk (hlin.exp.smul_const u)
  have hbr : VectorField.lieBracket ℝ V₀ W₀ w = c • W₀ w := by
    rw [← VectorField.lieBracketWithin_univ, VectorField.lieBracketWithin_eq]
    simp [fderivWithin_univ, show fderiv ℝ V₀ w = 0 from fderiv_const_apply (1, (0, 0)),
      hf_exp.fderiv, V₀, W₀, smul_comm (Real.exp (c * w.1)) c u]
  change mfderiv 𝓘(ℝ, SolSpace) CatModel catUnivMk w
    (toSolTan w (VectorField.lieBracket ℝ V₀ W₀ w)) = c • E (catUnivMk w)
  rw [hbr, map_smul, map_smul]; exact congrArg (c • ·) (hE w).symm

@[simp, grind =]
theorem mlieBracket_catVectorField_catUnstableField (z : CatSuspension) :
    VectorField.mlieBracket CatModel catVectorField catUnstableField z =
      -catLyapunovExp • catUnstableField z := by
  simpa [neg_smul] using mlieBracket_solExpField contMDiff_catUnstableField
    catUnstableField_catUnivMk z
@[simp, grind =]
theorem mlieBracket_catVectorField_catStableField (z : CatSuspension) :
    VectorField.mlieBracket CatModel catVectorField catStableField z =
      catLyapunovExp • catStableField z :=
  mlieBracket_solExpField contMDiff_catStableField catStableField_catUnivMk z

/-! ### 5. Smooth rank-two weak-unstable and weak-stable foliations -/

private lemma eq_inner_smul_of_mem_span_two {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] {e₀ e₁ : V} (h0 : ⟪e₀, e₀⟫ = 1) (h1 : ⟪e₁, e₁⟫ = 1)
    (h01 : ⟪e₀, e₁⟫ = 0) {v : V} (hv : v ∈ Submodule.span ℝ (range ![e₀, e₁])) :
    v = ⟪v, e₀⟫ • e₀ + ⟪v, e₁⟫ • e₁ := by
  have hspan : range ![e₀, e₁] = {e₀, e₁} := by
    ext x; refine ⟨by rintro ⟨i, rfl⟩; fin_cases i <;> simp, ?_⟩
    rintro (rfl | rfl)
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
  rw [hspan, Submodule.mem_span_pair] at hv; obtain ⟨a, b, rfl⟩ := hv
  have ha : ⟪a • e₀ + b • e₁, e₀⟫ = a := by
    rw [inner_add_left, inner_smul_left, inner_smul_left, h0, real_inner_comm e₀ e₁, h01]; simp
  have hb : ⟪a • e₀ + b • e₁, e₁⟫ = b := by
    rw [inner_add_left, inner_smul_left, inner_smul_left, h01, h1]; simp
  rw [ha, hb]

private def weakFrame (E₁ : (z : CatSuspension) → TangentSpace CatModel z) :
    Fin 2 → (z : CatSuspension) → TangentSpace CatModel z
  | 0 => catVectorField
  | 1 => E₁
private lemma weakFrame_apply (E₁ : (z : CatSuspension) → TangentSpace CatModel z)
    (z : CatSuspension) : (weakFrame E₁ · z) = ![catVectorField z, E₁ z] := by
  funext i; fin_cases i <;> rfl

private def mkWeakFoliation (E₁ : (z : CatSuspension) → TangentSpace CatModel z)
    (hE₁ : ContMDiff CatModel CatModel.tangent ∞ (T% E₁))
    (h11 : ∀ z, inner ℝ (E₁ z) (E₁ z) = 1)
    (h01 : ∀ z, inner ℝ (catVectorField z) (E₁ z) = 0)
    (c : ℝ) (hc : ∀ z, VectorField.mlieBracket CatModel catVectorField E₁ z = c • E₁ z) :
    TauCeti.Foliation CatModel ∞ CatSuspension 2 where
  one_le := by simp
  distribution z := Submodule.span ℝ (range ![catVectorField z, E₁ z])
  isContMDiffDistribution := by
    refine TauCeti.IsDistributionFrameOn.isContMDiffDistribution (X := weakFrame E₁)
      ⟨fun i ↦ ?_, fun {z} _ ↦ ?_, fun {_} _ ↦ by rw [weakFrame_apply]⟩
    · fin_cases i
      · exact contMDiff_catVectorField.contMDiffOn
      · exact hE₁.contMDiffOn
    · rw [weakFrame_apply]
      refine Orthonormal.linearIndependent ⟨fun i ↦ ?_, fun {i j} hij ↦ ?_⟩
      · fin_cases i
        · exact norm_catVectorField z
        · dsimp; rw [norm_eq_sqrt_real_inner, h11 z, Real.sqrt_one]
      · fin_cases i <;> fin_cases j <;> first
          | exact absurd rfl hij | exact h01 z | (dsimp; rw [real_inner_comm]; exact h01 z)
  isInvolutiveDistribution := by
    let X := weakFrame E₁
    rw [TauCeti.isInvolutiveDistribution_iff]; intro U hU V W hV hW hVD hWD z hz
    have hXi (i : Fin 2) : ContMDiff CatModel CatModel.tangent ∞ (T% (X i)) := by
      fin_cases i
      · exact contMDiff_catVectorField
      · exact hE₁
    have hexp {F : (y : CatSuspension) → TangentSpace CatModel y}
        (hFD : ∀ y ∈ U, F y ∈ Submodule.span ℝ (range ![catVectorField y, E₁ y])) :
        F =ᶠ[𝓝 z] ∑ i : Fin 2, (fun y ↦ inner ℝ (F y) (X i y)) • X i := by
      filter_upwards [hU.mem_nhds hz] with y hy
      exact (eq_inner_smul_of_mem_span_two (inner_catVectorField_self y) (h11 y) (h01 y)
        (hFD y hy)).trans ((Fin.sum_univ_two fun i ↦ inner ℝ (F y) (X i y) • X i y).symm.trans
          (Finset.sum_apply y Finset.univ fun i ↦ (fun y ↦ inner ℝ (F y) (X i y)) • X i).symm)
    rw [(hexp hVD).mlieBracket_vectorField_eq (hexp hWD)]
    refine TauCeti.mlieBracket_sum_smul_mem (I := CatModel)
      (D := Submodule.span ℝ (range ![catVectorField z, E₁ z]))
      (fun i _ ↦ ((hXi i) z).mdifferentiableAt (by simp))
      (fun i _ ↦ Submodule.subset_span ⟨i, by rw [← weakFrame_apply]⟩) (fun i _ j _ ↦ ?_)
      (fun i _ ↦ ((hV z hz).mdifferentiableAt (hU.mem_nhds hz)).inner_bundle
        (((hXi i) z).mdifferentiableAt (by simp)))
      (fun i _ ↦ ((hW z hz).mdifferentiableAt (hU.mem_nhds hz)).inner_bundle
        (((hXi i) z).mdifferentiableAt (by simp)))
    fin_cases i <;> fin_cases j
    · simp
    · dsimp [X, weakFrame]; rw [hc z]
      exact Submodule.smul_mem _ c (Submodule.subset_span ⟨1, rfl⟩)
    · dsimp [X, weakFrame]; rw [VectorField.mlieBracket_swap_apply, hc z]
      exact Submodule.neg_mem _ (Submodule.smul_mem _ c (Submodule.subset_span ⟨1, rfl⟩))
    · simp

/-- Smooth rank-two weak-unstable foliation spanned by `catVectorField` and `catUnstableField`. -/
def catWeakUnstableFoliation : TauCeti.Foliation CatModel ∞ CatSuspension 2 :=
  mkWeakFoliation catUnstableField contMDiff_catUnstableField inner_catUnstableField_self
    inner_catVectorField_catUnstableField (-catLyapunovExp) (fun _ ↦ by simp [neg_smul])
@[simp, grind =]
theorem catWeakUnstableFoliation_distribution (z : CatSuspension) :
    catWeakUnstableFoliation.distribution z =
      Submodule.span ℝ (range ![catVectorField z, catUnstableField z]) := by rfl
/-- Smooth rank-two weak-stable foliation spanned by `catVectorField` and `catStableField`. -/
def catWeakStableFoliation : TauCeti.Foliation CatModel ∞ CatSuspension 2 :=
  mkWeakFoliation catStableField contMDiff_catStableField inner_catStableField_self
    inner_catVectorField_catStableField catLyapunovExp mlieBracket_catVectorField_catStableField
@[simp, grind =]
theorem catWeakStableFoliation_distribution (z : CatSuspension) :
    catWeakStableFoliation.distribution z =
      Submodule.span ℝ (range ![catVectorField z, catStableField z]) := by rfl

/-! ### 6. Closed periodic zero-orbit and ergodic Haar suspension probability measure -/

/-- Closed periodic orbit `Set.range (fun t : ℝ ↦ catMk t (0, 0))` through `(0, 0)`. -/
def catZeroOrbitSet : Set CatSuspension := range (fun t : ℝ ↦ catMk t (0, 0))
/-- Definitional formula for `catZeroOrbitSet`. -/
theorem catZeroOrbitSet_def : catZeroOrbitSet = range (fun t : ℝ ↦ catMk t (0, 0)) := by rfl
/-- Membership characterization for `catZeroOrbitSet`. -/
@[grind =] theorem mem_catZeroOrbitSet_iff (z : CatSuspension) :
    z ∈ catZeroOrbitSet ↔ ∃ t : ℝ, catMk t (0, 0) = z := by rfl
@[simp, grind =]
theorem catMk_mem_catZeroOrbitSet_iff (t : ℝ) (p : CatTorus) :
    catMk t p ∈ catZeroOrbitSet ↔ p = (0, 0) :=
  ⟨fun ⟨_, hs⟩ ↦ by
      obtain ⟨k, _, hpk⟩ := catMk_eq_catMk_iff.mp hs.symm; rw [hpk, catDiffeo_zpow_zero],
    fun hp ↦ ⟨t, hp ▸ rfl⟩⟩

/-- Closedness of `catZeroOrbitSet` in `CatSuspension`. -/
theorem isClosed_catZeroOrbitSet : IsClosed catZeroOrbitSet := by
  have hcont : Continuous (fun t : ℝ ↦ catMk t (0, 0)) :=
    continuous_uncurry_catMk.comp (continuous_id.prodMk continuous_const)
  have hrange : catZeroOrbitSet = (fun t : ℝ ↦ catMk t (0, 0)) '' Icc 0 1 := by
    ext z; constructor
    · rintro ⟨t, rfl⟩
      refine ⟨t - ⌊t⌋,
        ⟨sub_nonneg.mpr (Int.floor_le t), (sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one t)).le⟩, ?_⟩
      have h := catMk_add_intCast (t - ⌊t⌋) ⌊t⌋ (0, 0)
      rw [sub_add_cancel, catDiffeo_zpow_zero] at h; exact h.symm
    · rintro ⟨t, _, rfl⟩; exact ⟨t, rfl⟩
  rw [hrange]; exact (isCompact_Icc.image hcont).isClosed

/-- Invariance of `catZeroOrbitSet` under `TauCeti.flowOf catVectorField s`. -/
theorem flowOf_catVectorField_mem_catZeroOrbitSet {z : CatSuspension}
    (hz : z ∈ catZeroOrbitSet) (s : ℝ) :
    TauCeti.flowOf catVectorField s z ∈ catZeroOrbitSet := by
  obtain ⟨t, rfl⟩ := hz; rw [flowOf_catVectorField_catMk]; exact ⟨t + s, rfl⟩
@[simp, grind =]
theorem preimage_flowOf_catVectorField_catZeroOrbitSet (s : ℝ) :
    TauCeti.flowOf catVectorField s ⁻¹' catZeroOrbitSet = catZeroOrbitSet := by
  ext z; obtain ⟨⟨t, p⟩, rfl⟩ := uncurry_catMk_surjective z
  change TauCeti.flowOf catVectorField s (catMk t p) ∈ catZeroOrbitSet ↔ catMk t p ∈ catZeroOrbitSet
  rw [flowOf_catVectorField_catMk, catMk_mem_catZeroOrbitSet_iff, catMk_mem_catZeroOrbitSet_iff]

/-- Haar probability measure on `CatTorus = UnitAddCircle × UnitAddCircle`. -/
def catTorusMeasure : Measure CatTorus :=
  (AddCircle.haarAddCircle (T := (1 : ℝ))).prod (AddCircle.haarAddCircle (T := (1 : ℝ)))
/-- Definitional formula for `catTorusMeasure`. -/
theorem catTorusMeasure_def : catTorusMeasure =
    (AddCircle.haarAddCircle (T := (1 : ℝ))).prod (AddCircle.haarAddCircle (T := (1 : ℝ))) := by
  rfl
/-- Haar suspension probability measure on `CatSuspension`. -/
def catMeasure : Measure CatSuspension :=
  Measure.map (uncurry catMk) ((volume.restrict (Ico (0 : ℝ) 1)).prod catTorusMeasure)
/-- Definitional formula for `catMeasure`. -/
theorem catMeasure_def : catMeasure = Measure.map (uncurry catMk)
    ((volume.restrict (Ico (0 : ℝ) 1)).prod catTorusMeasure) := by rfl
/-- Evaluation of `catMeasure` on measurable subsets via `uncurry catMk`. -/
@[grind =] theorem catMeasure_apply {A : Set CatSuspension} (hA : MeasurableSet A) :
    catMeasure A =
      ((volume.restrict (Ico (0 : ℝ) 1)).prod catTorusMeasure) (uncurry catMk ⁻¹' A) :=
  Measure.map_apply continuous_uncurry_catMk.measurable hA
private lemma volume_unitAddCircle_eq_haar :
    (volume : Measure UnitAddCircle) = AddCircle.haarAddCircle (T := (1 : ℝ)) := by
  simpa using (AddCircle.volume_eq_smul_haarAddCircle (T := (1 : ℝ)))
private lemma isProbabilityMeasure_catTorusMeasure : IsProbabilityMeasure catTorusMeasure := by
  rw [catTorusMeasure_def]; infer_instance
private lemma sfinite_catTorusMeasure : SFinite catTorusMeasure := by
  rw [catTorusMeasure_def]; infer_instance

/-- Total mass `catMeasure univ = 1`. -/
@[grind =] theorem catMeasure_univ : catMeasure univ = 1 := by
  have := isProbabilityMeasure_catTorusMeasure
  rw [catMeasure_apply MeasurableSet.univ, preimage_univ, ← univ_prod_univ, Measure.prod_prod,
    Measure.restrict_apply MeasurableSet.univ, univ_inter, Real.volume_Ico, sub_zero,
    ENNReal.ofReal_one, measure_univ, mul_one]
/-- Probability measure property of `catMeasure`. -/
theorem isProbabilityMeasure_catMeasure : IsProbabilityMeasure catMeasure := ⟨catMeasure_univ⟩
/-- Scoped probability-measure instance for `catMeasure`. -/
scoped instance instIsProbabilityMeasureCatMeasure : IsProbabilityMeasure catMeasure :=
  isProbabilityMeasure_catMeasure
@[simp, grind =]
theorem catMeasure_catZeroOrbitSet : catMeasure catZeroOrbitSet = 0 := by
  have := sfinite_catTorusMeasure
  rw [catMeasure_apply isClosed_catZeroOrbitSet.measurableSet]
  have hpre : uncurry catMk ⁻¹' catZeroOrbitSet = univ ×ˢ ({(0, 0)} : Set CatTorus) := by
    ext ⟨t, p⟩; rw [mem_preimage, uncurry_apply_pair, catMk_mem_catZeroOrbitSet_iff]; simp
  have h0_circle : (AddCircle.haarAddCircle (T := (1 : ℝ))) {0} = 0 := by
    rw [← volume_unitAddCircle_eq_haar]
    simp [← Metric.closedBall_zero, AddCircle.volume_closedBall (T := (1 : ℝ)) (x := 0) 0]
  have h0_torus : catTorusMeasure {(0, 0)} = 0 := by
    rw [catTorusMeasure_def,
      show ({((0 : UnitAddCircle), (0 : UnitAddCircle))} : Set CatTorus) = {0} ×ˢ {0} from
        Set.singleton_prod_singleton.symm, Measure.prod_prod, h0_circle, mul_zero]
  rw [hpre, Measure.prod_prod, h0_torus, mul_zero]

/-- Positivity of `catMeasure` on every nonempty open subset of `CatSuspension`. -/
theorem isOpenPosMeasure_catMeasure : catMeasure.IsOpenPosMeasure := by
  have := sfinite_catTorusMeasure; refine ⟨fun U hU ⟨z, hz⟩ ↦ ?_⟩
  obtain ⟨⟨t₀, p₀⟩, rfl⟩ := uncurry_catMk_surjective z
  set t := t₀ - ⌊t₀⌋; set p := (catDiffeo ^ ⌊t₀⌋) p₀
  have htp_eq : catMk t p = catMk t₀ p₀ := by
    have h := catMk_add_intCast (t₀ - ⌊t₀⌋) ⌊t₀⌋ p₀; rw [sub_add_cancel] at h; exact h.symm
  obtain ⟨A, B, hA, hB, htA, hpB, hAB⟩ :=
    isOpen_prod_iff.mp (hU.preimage continuous_uncurry_catMk) t p (by simpa [htp_eq] using hz)
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hA t htA
  set b := min (t + δ) 1
  have ht0 : 0 ≤ t := sub_nonneg.mpr (Int.floor_le t₀)
  have htb : t < b := lt_min (lt_add_of_pos_right t hδ)
    (sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one t₀))
  have hIoo_sub : Ioo t b ⊆ A ∩ Ico 0 1 := fun r hr ↦
    ⟨hball (by
        rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hr.1)]
        exact sub_lt_iff_lt_add'.mpr (hr.2.trans_le (min_le_left _ _))),
      ⟨ht0.trans hr.1.le, hr.2.trans_le (min_le_right _ _)⟩⟩
  have hpos_t : 0 < (volume.restrict (Ico (0 : ℝ) 1)) A :=
    (ENNReal.ofReal_pos.mpr (sub_pos.mpr htb)).trans_le <| by
      rw [← Real.volume_Ioo, Measure.restrict_apply' measurableSet_Ico]; exact measure_mono hIoo_sub
  have : catTorusMeasure.IsOpenPosMeasure := by rw [catTorusMeasure_def]; infer_instance
  have hpos_B : 0 < catTorusMeasure B := hB.measure_pos catTorusMeasure ⟨p, hpB⟩
  rw [catMeasure_apply hU.measurableSet]
  exact ne_of_gt <| lt_of_lt_of_le (ENNReal.mul_pos hpos_t.ne' hpos_B.ne').bot_lt <| by
    rw [← Measure.prod_prod]; exact measure_mono hAB
/-- Scoped open-positivity instance for `catMeasure`. -/
scoped instance instIsOpenPosMeasureCatMeasure : catMeasure.IsOpenPosMeasure :=
  isOpenPosMeasure_catMeasure

private lemma ergodic_catDiffeo : Ergodic catDiffeo catTorusMeasure := by
  have hvol : (volume : Measure CatTorus) = catTorusMeasure := by
    rw [Measure.volume_eq_prod, volume_unitAddCircle_eq_haar, catTorusMeasure_def]
  have hmp : MeasurePreserving (@MeasurableEquiv.finTwoArrow UnitAddCircle _)
      volume catTorusMeasure := hvol ▸ MeasureTheory.volume_preserving_finTwoArrow UnitAddCircle
  have hsemi : Function.Semiconj (@MeasurableEquiv.finTwoArrow UnitAddCircle _)
      (UnitAddTorus.matrixAutomorphism UnitAddTorus.catMapGL) catDiffeo := fun f ↦ by
    ext <;> simp [UnitAddTorus.matrixAutomorphism_apply, UnitAddTorus.matrixEndomorphism_apply,
      Fin.sum_univ_two, UnitAddTorus.catMapGL_val, TauCeti.catMap_def, catDiffeo_apply,
      two_zsmul, two_nsmul]
  exact hmp.ergodic_of_ergodic_semiconj UnitAddTorus.ergodic_catMap
    catDiffeo.continuous.measurable hsemi
private def suspProj : CatTorus × ℝ → CatSuspension := fun q ↦ catMk q.2 q.1
private lemma measurable_suspProj : Measurable suspProj :=
  (continuous_uncurry_catMk.comp continuous_swap).measurable
private lemma catMeasure_eq_map_suspProj :
    catMeasure = Measure.map suspProj
      ((catTorusMeasure.prod volume).restrict
        (Dynamics.specialPhaseSpace (fun _ : CatTorus ↦ (1 : ℝ)))) := by
  have := isProbabilityMeasure_catTorusMeasure
  have hphase : Dynamics.specialPhaseSpace (fun _ : CatTorus ↦ (1 : ℝ)) =
      (univ : Set CatTorus) ×ˢ Ico (0 : ℝ) 1 := by
    ext ⟨p, t⟩; simp [Dynamics.mem_specialPhaseSpace_iff]
  have hswap : Measure.map Prod.swap
      ((catTorusMeasure.prod volume).restrict ((univ : Set CatTorus) ×ˢ Ico (0 : ℝ) 1)) =
      (volume.restrict (Ico (0 : ℝ) 1)).prod catTorusMeasure := by
    rw [← Measure.prod_restrict, Measure.restrict_univ, Measure.prod_swap]
  rw [catMeasure_def, ← hswap, hphase,
    Measure.map_map continuous_uncurry_catMk.measurable measurable_swap]; rfl
private lemma suspProj_specialSemiflow (s : ℝ) (q : CatTorus × ℝ) :
    suspProj (Dynamics.specialSemiflow catDiffeo (fun _ ↦ (1 : ℝ)) s q) =
      TauCeti.flowOf catVectorField s (suspProj q) := by
  set m := Dynamics.lapCount catDiffeo (fun _ ↦ (1 : ℝ)) q.1 (q.2 + s)
  have hsum : birkhoffSum catDiffeo (fun _ : CatTorus ↦ (1 : ℝ)) m q.1 = (m : ℝ) := by
    simp [birkhoffSum]
  change catMk (q.2 + s - birkhoffSum catDiffeo (fun _ ↦ (1 : ℝ)) m q.1) ((⇑catDiffeo)^[m] q.1) =
    TauCeti.flowOf catVectorField s (catMk q.2 q.1)
  rw [hsum, flowOf_catVectorField_catMk]
  have h := catMk_add_natCast (q.2 + s - (m : ℝ)) m q.1; rw [sub_add_cancel] at h; exact h.symm

/-- Measure preservation of `TauCeti.flowOf catVectorField s` with respect to `catMeasure`. -/
theorem measurePreserving_flowOf_catVectorField (s : ℝ) :
    MeasurePreserving (TauCeti.flowOf catVectorField s) catMeasure catMeasure := by
  have hnonneg : ∀ r : ℝ, 0 ≤ r →
      MeasurePreserving (TauCeti.flowOf catVectorField r) catMeasure catMeasure := fun r hr ↦ by
    have hmp_spec := Dynamics.measurePreserving_specialSemiflow_restrict
      ergodic_catDiffeo.toMeasurePreserving
      (f := fun _ : CatTorus ↦ (1 : ℝ)) measurable_const zero_lt_one (fun _ ↦ le_rfl) hr
    have hmeas_flow := (contMDiff_flowOf_catVectorField r).continuous.measurable
    refine ⟨hmeas_flow, ?_⟩
    rw [catMeasure_eq_map_suspProj, Measure.map_map hmeas_flow measurable_suspProj,
      show TauCeti.flowOf catVectorField r ∘ suspProj =
          suspProj ∘ Dynamics.specialSemiflow catDiffeo (fun _ ↦ (1 : ℝ)) r from
        funext fun q ↦ (suspProj_specialSemiflow r q).symm,
      ← Measure.map_map measurable_suspProj hmp_spec.measurable, hmp_spec.map_eq]
  rcases le_or_gt 0 s with hs | hs
  · exact hnonneg s hs
  · have hinv (r : ℝ) (z : CatSuspension) :
        TauCeti.flowOf catVectorField (-r) (TauCeti.flowOf catVectorField r z) = z := by
      obtain ⟨⟨t, p⟩, rfl⟩ := uncurry_catMk_surjective z
      change TauCeti.flowOf catVectorField (-r)
        (TauCeti.flowOf catVectorField r (catMk t p)) = catMk t p
      rw [flowOf_catVectorField_catMk, flowOf_catVectorField_catMk]; ring_nf
    exact (hnonneg (-s) (by linarith)).symm
      { toFun := TauCeti.flowOf catVectorField (-s)
        invFun := TauCeti.flowOf catVectorField s
        left_inv := fun z ↦ by simpa using hinv (-s) z
        right_inv := hinv s
        measurable_toFun := (contMDiff_flowOf_catVectorField (-s)).continuous.measurable
        measurable_invFun := (contMDiff_flowOf_catVectorField s).continuous.measurable }

/-- Ergodicity of the cat suspension semiflow with respect to `catMeasure`. -/
theorem isErgodicSemiflow_flowOf_catVectorField :
    MeasureTheory.IsErgodicSemiflow (TauCeti.flowOf catVectorField) catMeasure := by
  rw [MeasureTheory.isErgodicSemiflow_iff]; intro A hA hinv
  set ν := (catTorusMeasure.prod volume).restrict
    (Dynamics.specialPhaseSpace (fun _ : CatTorus ↦ (1 : ℝ)))
  have herg := Dynamics.isErgodicSemigroupAction_specialSemiflow_restrict ergodic_catDiffeo
    (f := fun _ : CatTorus ↦ (1 : ℝ)) measurable_const zero_lt_one (fun _ ↦ le_rfl)
  rw [Dynamics.isErgodicSemigroupAction_iff] at herg
  have hE_inv : Dynamics.IsAlmostInvariantSemigroupSet NNReal ν
      (fun t : NNReal ↦ Dynamics.specialSemiflow catDiffeo (fun _ ↦ (1 : ℝ)) (t : ℝ))
      (suspProj ⁻¹' A) := by
    rw [Dynamics.isAlmostInvariantSemigroupSet_iff]; intro t
    have hpre : Dynamics.specialSemiflow catDiffeo (fun _ ↦ (1 : ℝ)) (t : ℝ) ⁻¹'
        (suspProj ⁻¹' A) = suspProj ⁻¹' A := by
      ext q; rw [mem_preimage, mem_preimage, suspProj_specialSemiflow]
      exact Set.ext_iff.mp (hinv t t.coe_nonneg) (suspProj q)
    rw [hpre, symmDiff_self, Set.bot_eq_empty, measure_empty]
  rcases herg (suspProj ⁻¹' A) (hA.preimage measurable_suspProj) hE_inv with h0 | h0c
  · left; rw [catMeasure_eq_map_suspProj, Measure.map_apply measurable_suspProj hA]; exact h0
  · right; rw [catMeasure_eq_map_suspProj, Measure.map_apply measurable_suspProj hA.compl]
    exact h0c

end Papers.arxiv_2301_12543
