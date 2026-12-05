module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rasha Almughrabi, "Bergman Kernels of Two
   Dimensional Monomial Polyhedra", arXiv:2303.14268, https://arxiv.org/abs/2303.14268. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SeveralComplexVariables.Reinhardt
public import PaperLib.Geometry.BoundedSymmetricDomain.BergmanKernel
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.WithLp
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Permanent

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Definitions and Structural Preliminaries for Two-Dimensional Monomial Polyhedra

Foundational definitions, Reinhardt/topological properties, 2D boundedness consequences,
reduced matrix invariants, combinatorial polynomials, and generalized Hartogs triangles from
Rasha Almughrabi, *Bergman Kernels of Two Dimensional Monomial Polyhedra* (`arXiv:2303.14268v3`),
proved under standard Lean axioms.

## Source correspondence (`paperv3.tex`)

* Definition 1 (`\label{dom1}`, lines 95-111): `monomialPolyhedron`, `reinhardtShadow`,
  `IsMonomialPolyhedron`.
* Section 1.2 & Section 4 (`\label{matAAA}`, lines 173-201, 683-715): `rowSwap`,
  `gcdFactorMatrix`, `reducedMatrix`, boundedness consequences, denominator nonvanishing.
* Lines 203-259: `polyDegCoeff`, `lemma1_poly`, `lemma1_event`, `swapMatR`, `exponentShift`,
  `monomialPolyNumerator`.
* Section 3 (line 457): `generalizedHartogsTriangle`.
-/

public section

namespace Papers.arxiv_2303_14268

open Complex MeasureTheory Metric Matrix Set

/-! ### Ambient measure and Definition 1 -/

/-- Canonical product Lebesgue measure on `EuclideanSpace ℂ (Fin 2)`. -/
noncomputable def piLpMeasure2 : Measure (EuclideanSpace ℂ (Fin 2)) :=
  Complex.piLpMeasure (fun _ : Fin 2 ↦ (volume : Measure ℂ))

theorem piLpMeasure2_def :
    piLpMeasure2 = Complex.piLpMeasure (fun _ : Fin 2 ↦ (volume : Measure ℂ)) := by
  rw [piLpMeasure2]

/-- Definition 1: the monomial polyhedron associated with `B : Matrix (Fin n)
(Fin n) ℤ`, separating positive and negative exponents to avoid `0 ^ (-1) = 0` junk. -/
noncomputable def monomialPolyhedron {n : ℕ} (B : Matrix (Fin n) (Fin n) ℤ) :
    Set (EuclideanSpace ℂ (Fin n)) :=
  {z | ∀ i : Fin n,
    (∏ k with 0 < B i k, ‖z k‖ ^ (B i k).natAbs) <
      (∏ k with B i k < 0, ‖z k‖ ^ (B i k).natAbs)}

theorem monomialPolyhedron_def {n : ℕ} (B : Matrix (Fin n) (Fin n) ℤ) :
    monomialPolyhedron B =
      {z | ∀ i : Fin n,
        (∏ k with 0 < B i k, ‖z k‖ ^ (B i k).natAbs) <
          (∏ k with B i k < 0, ‖z k‖ ^ (B i k).natAbs)} := by rw [monomialPolyhedron]

@[simp] theorem mem_monomialPolyhedron_iff {n : ℕ} (B : Matrix (Fin n) (Fin n) ℤ)
    (z : EuclideanSpace ℂ (Fin n)) :
    z ∈ monomialPolyhedron B ↔
      ∀ i : Fin n,
        (∏ k with 0 < B i k, ‖z k‖ ^ (B i k).natAbs) <
          (∏ k with B i k < 0, ‖z k‖ ^ (B i k).natAbs) := by rw [monomialPolyhedron]; rfl

private lemma prod_zpow_mul_neg_eq_pos {n : ℕ} (b : Fin n → ℤ) (z : EuclideanSpace ℂ (Fin n))
    (hne : ∀ k : Fin n, b k < 0 → z k ≠ 0) :
    (∏ k : Fin n, ‖z k‖ ^ b k) * (∏ k with b k < 0, ‖z k‖ ^ (b k).natAbs) =
      ∏ k with 0 < b k, ‖z k‖ ^ (b k).natAbs := by
  rw [Finset.prod_filter, Finset.prod_filter, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  split_ifs with h1 h2 h3
  · omega
  · have hzk : ‖z k‖ ≠ 0 := norm_ne_zero_iff.mpr (hne k h1)
    have hbk : b k = -((b k).natAbs : ℤ) := by omega
    conv_lhs => rw [hbk]
    rw [_root_.zpow_neg, zpow_natCast, Int.natAbs_neg, Int.natAbs_natCast,
      inv_mul_cancel₀ (pow_ne_zero _ hzk)]
  · have hbk : b k = ((b k).natAbs : ℤ) := by omega
    conv_lhs => rw [hbk, zpow_natCast, mul_one]
  · rw [show b k = 0 by omega, zpow_zero, mul_one]

/-- Equivalence between `monomialPolyhedron B` and `∏ k, ‖z k‖ ^ B i k < 1` together with
coordinate nonvanishing on negative exponents. -/
theorem mem_monomialPolyhedron_iff_zpow {n : ℕ} (B : Matrix (Fin n) (Fin n) ℤ)
    (z : EuclideanSpace ℂ (Fin n)) :
    z ∈ monomialPolyhedron B ↔
      (∀ i k : Fin n, B i k < 0 → z k ≠ 0) ∧
        ∀ i : Fin n, (∏ k : Fin n, ‖z k‖ ^ B i k) < 1 := by
  constructor
  · intro hz; rw [mem_monomialPolyhedron_iff] at hz
    have hne : ∀ i k : Fin n, B i k < 0 → z k ≠ 0 := fun i k hk hzk ↦ by
      have hpos : 0 ≤ ∏ m with 0 < B i m, ‖z m‖ ^ (B i m).natAbs :=
        Finset.prod_nonneg fun _ _ ↦ pow_nonneg (norm_nonneg _) _
      have hneg : (∏ m with B i m < 0, ‖z m‖ ^ (B i m).natAbs) = 0 :=
        Finset.prod_eq_zero (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩)
          (by simp [hzk, show (B i k).natAbs ≠ 0 by omega])
      linarith [hz i]
    refine ⟨hne, fun i ↦ ?_⟩
    have hrhs : 0 < ∏ k with B i k < 0, ‖z k‖ ^ (B i k).natAbs := Finset.prod_pos fun k hk ↦
      pow_pos (norm_pos_iff.mpr (hne i k (Finset.mem_filter.mp hk).2)) _
    exact lt_of_mul_lt_mul_right (by
      simpa [one_mul, prod_zpow_mul_neg_eq_pos (B i) z (hne i)] using hz i) hrhs.le
  · rintro ⟨hne, hlt⟩; rw [mem_monomialPolyhedron_iff]; intro i
    have hrhs : 0 < ∏ k with B i k < 0, ‖z k‖ ^ (B i k).natAbs := Finset.prod_pos fun k hk ↦
      pow_pos (norm_pos_iff.mpr (hne i k (Finset.mem_filter.mp hk).2)) _
    rw [← prod_zpow_mul_neg_eq_pos (B i) z (hne i)]
    exact mul_lt_of_lt_one_left hrhs (hlt i)

private lemma real_exp_zpow (x : ℝ) (m : ℤ) : Real.exp x ^ m = Real.exp ((m : ℝ) * x) := by
  rcases Int.eq_nat_or_neg m with ⟨k, rfl | rfl⟩
  · rw [zpow_natCast, ← Real.exp_nat_mul]; simp
  · rw [_root_.zpow_neg, zpow_natCast, ← Real.exp_nat_mul, ← Real.exp_neg, Int.cast_neg,
      Int.cast_natCast, neg_mul]

private lemma norm_toLp_exp {n : ℕ} (x : Fin n → ℝ) (k : Fin n) :
    ‖((WithLp.equiv 2 (Fin n → ℂ)).symm (fun j ↦ (Real.exp (x j) : ℂ))) k‖ = Real.exp (x k) := by
  change ‖(Real.exp (x k) : ℂ)‖ = Real.exp (x k)
  rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]

/-- Logarithmic-coordinate membership criterion for `monomialPolyhedron B`. -/
theorem exp_mem_monomialPolyhedron_iff {n : ℕ} (B : Matrix (Fin n) (Fin n) ℤ) (x : Fin n → ℝ) :
    (WithLp.equiv 2 (Fin n → ℂ)).symm (fun k ↦ (Real.exp (x k) : ℂ)) ∈ monomialPolyhedron B ↔
      ∀ i : Fin n, (B.map (Int.cast : ℤ → ℝ) *ᵥ x) i < 0 := by
  rw [mem_monomialPolyhedron_iff_zpow]
  have hprod : ∀ i : Fin n, (∏ k : Fin n, ‖((WithLp.equiv 2 (Fin n → ℂ)).symm
      (fun j ↦ (Real.exp (x j) : ℂ))) k‖ ^ B i k) =
      Real.exp ((B.map (Int.cast : ℤ → ℝ) *ᵥ x) i) := fun i ↦ by
    calc (∏ k : Fin n, ‖((WithLp.equiv 2 (Fin n → ℂ)).symm
          (fun j ↦ (Real.exp (x j) : ℂ))) k‖ ^ B i k)
        = ∏ k : Fin n, Real.exp ((B i k : ℝ) * x k) :=
          Finset.prod_congr rfl fun k _ ↦ by rw [norm_toLp_exp, real_exp_zpow]
      _ = Real.exp (∑ k : Fin n, (B i k : ℝ) * x k) := (Real.exp_sum _ _).symm
      _ = Real.exp ((B.map (Int.cast : ℤ → ℝ) *ᵥ x) i) := by simp [Matrix.mulVec, dotProduct]
  refine ⟨fun ⟨_, hlt⟩ i ↦ Real.exp_lt_one_iff.mp (hprod i ▸ hlt i),
    fun h ↦ ⟨fun _ k _ ↦ Complex.ofReal_ne_zero.mpr (Real.exp_pos (x k)).ne',
      fun i ↦ hprod i ▸ Real.exp_lt_one_iff.mpr (h i)⟩⟩

private lemma continuous_finset_prod_apply {X ι : Type*} [TopologicalSpace X] (s : Finset ι)
    {f : ι → X → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) : Continuous fun x ↦ ∏ i ∈ s, f i x := by
  classical
  induction s using Finset.induction with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    simp only [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Every monomial polyhedron is open in `EuclideanSpace ℂ (Fin n)`. -/
theorem isOpen_monomialPolyhedron {n : ℕ} (B : Matrix (Fin n) (Fin n) ℤ) :
    IsOpen (monomialPolyhedron B) := by
  rw [show monomialPolyhedron B = ⋂ i : Fin n, {z : EuclideanSpace ℂ (Fin n) |
    (∏ k with 0 < B i k, ‖z k‖ ^ (B i k).natAbs) <
      (∏ k with B i k < 0, ‖z k‖ ^ (B i k).natAbs)} from by ext z; simp]
  refine isOpen_iInter_of_finite fun i ↦ isOpen_lt ?_ ?_ <;>
    exact continuous_finset_prod_apply _ fun k _ ↦
      (PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℂ) k).norm.pow _

/-- The Reinhardt shadow `|Ω| ⊆ ℝ^n` of `Ω ⊆ EuclideanSpace ℂ (Fin n)` (lines 108-111). -/
noncomputable def reinhardtShadow {n : ℕ} (Ω : Set (EuclideanSpace ℂ (Fin n))) :
    Set (Fin n → ℝ) := (fun z i ↦ ‖z i‖) '' Ω

theorem reinhardtShadow_def {n : ℕ} (Ω : Set (EuclideanSpace ℂ (Fin n))) :
    reinhardtShadow Ω = (fun z i ↦ ‖z i‖) '' Ω := by rw [reinhardtShadow]

@[simp] theorem mem_reinhardtShadow_iff {n : ℕ} (Ω : Set (EuclideanSpace ℂ (Fin n)))
    (r : Fin n → ℝ) : r ∈ reinhardtShadow Ω ↔ ∃ z ∈ Ω, (fun i ↦ ‖z i‖) = r := by
  rw [reinhardtShadow_def]; exact Set.mem_image _ _ _

/-- Every monomial polyhedron is a Reinhardt set (`Complex.IsReinhardt`). -/
theorem isReinhardt_monomialPolyhedron {n : ℕ} (B : Matrix (Fin n) (Fin n) ℤ) :
    Complex.IsReinhardt ((WithLp.equiv 2 (Fin n → ℂ)).symm ⁻¹' monomialPolyhedron B) := by
  rw [Complex.isReinhardt_iff]; intro z w hz hw
  rw [Set.mem_preimage, mem_monomialPolyhedron_iff] at hz ⊢; intro i
  have hnorm : ∀ k : Fin n, ‖((WithLp.equiv 2 (Fin n → ℂ)).symm w) k‖ =
      ‖((WithLp.equiv 2 (Fin n → ℂ)).symm z) k‖ := fun k ↦ hw k
  simpa only [hnorm] using hz i

/-- Definition 1: `U ⊆ EuclideanSpace ℂ (Fin n)` is a monomial polyhedron if
it is an open, connected, bounded set cut out by an integer matrix `B`. -/
noncomputable def IsMonomialPolyhedron {n : ℕ} (U : Set (EuclideanSpace ℂ (Fin n))) : Prop :=
  IsOpen U ∧ IsConnected U ∧ Bornology.IsBounded U ∧
    ∃ B : Matrix (Fin n) (Fin n) ℤ, U = monomialPolyhedron B

theorem isMonomialPolyhedron_def {n : ℕ} (U : Set (EuclideanSpace ℂ (Fin n))) :
    IsMonomialPolyhedron U = (IsOpen U ∧ IsConnected U ∧ Bornology.IsBounded U ∧
      ∃ B : Matrix (Fin n) (Fin n) ℤ, U = monomialPolyhedron B) := by rw [IsMonomialPolyhedron]

/-! ### Boundedness, Determinant Criterion, Adjugate Nonnegativity, and Connectedness -/

/-- If `B.det ≠ 0`, then `monomialPolyhedron B` is nonempty. -/
theorem nonempty_monomialPolyhedron_of_det_ne_zero {n : ℕ} {B : Matrix (Fin n) (Fin n) ℤ}
    (hdet : B.det ≠ 0) : (monomialPolyhedron B).Nonempty := by
  set Bℝ : Matrix (Fin n) (Fin n) ℝ := B.map Int.cast
  have hunit : IsUnit Bℝ.det := by
    rw [show Bℝ = (Int.castRingHom ℝ).mapMatrix B from rfl, ← RingHom.map_det]
    exact Ne.isUnit (Int.cast_ne_zero.mpr hdet)
  set x : Fin n → ℝ := -(Bℝ⁻¹ *ᵥ fun _ ↦ (1 : ℝ))
  refine ⟨(WithLp.equiv 2 (Fin n → ℂ)).symm (fun k ↦ (Real.exp (x k) : ℂ)), ?_⟩
  rw [exp_mem_monomialPolyhedron_iff]
  have hmul : Bℝ *ᵥ x = fun _ ↦ (-1 : ℝ) := by
    simp only [x, Matrix.mulVec_neg, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hunit,
      Matrix.one_mulVec]
    rfl
  intro i; rw [hmul]; norm_num

private lemma log_norm_mem_mulVec_neg {n : ℕ} {B : Matrix (Fin n) (Fin n) ℤ}
    {z : EuclideanSpace ℂ (Fin n)} (hz : z ∈ monomialPolyhedron B) (hne : ∀ k : Fin n, z k ≠ 0) :
    ∀ i : Fin n, (B.map (Int.cast : ℤ → ℝ) *ᵥ fun k ↦ Real.log ‖z k‖) i < 0 := by
  rw [← exp_mem_monomialPolyhedron_iff]; refine (mem_monomialPolyhedron_iff _ _).mpr fun i ↦ ?_
  have hnorm : ∀ k : Fin n, ‖((WithLp.equiv 2 (Fin n → ℂ)).symm
      (fun j ↦ (Real.exp (Real.log ‖z j‖) : ℂ))) k‖ = ‖z k‖ := fun k ↦ by
    rw [norm_toLp_exp, Real.exp_log (norm_pos_iff.mpr (hne k))]
  simpa only [hnorm] using (mem_monomialPolyhedron_iff B z).mp hz i

private lemma exists_nonzero_coords_joinedIn {n : ℕ} {B : Matrix (Fin n) (Fin n) ℤ}
    {z : EuclideanSpace ℂ (Fin n)} (hz : z ∈ monomialPolyhedron B) :
    ∃ w : EuclideanSpace ℂ (Fin n), w ∈ monomialPolyhedron B ∧ (∀ k : Fin n, w k ≠ 0) ∧
      JoinedIn (monomialPolyhedron B) z w := by
  obtain ⟨δ, hδpos, hball⟩ := Metric.isOpen_iff.mp (isOpen_monomialPolyhedron B) z hz
  set ε : ℝ := δ / (2 * ((n : ℝ) + 1))
  have hεpos : 0 < ε := by positivity
  set w : EuclideanSpace ℂ (Fin n) :=
    (WithLp.equiv 2 (Fin n → ℂ)).symm fun k ↦ if z k = 0 then (ε : ℂ) else z k
  have hdist : dist w z < δ := by
    rw [dist_eq_norm]
    have hsq : ‖w - z‖ ^ 2 ≤ (n : ℝ) * ε ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]
      calc ∑ i : Fin n, ‖(w - z) i‖ ^ 2 ≤ ∑ _i : Fin n, ε ^ 2 := Finset.sum_le_sum fun k _ ↦ by
            have hwk : (w - z) k = if z k = 0 then (ε : ℂ) else 0 := by
              change w k - z k = _; split_ifs with hk <;> simp [w, hk]
            rw [hwk]; split_ifs <;> simp [hεpos.le]
        _ = (n : ℝ) * ε ^ 2 := by simp
    have hlt : (n : ℝ) * ε ^ 2 < δ ^ 2 := by
      have hn : (n : ℝ) / (2 * ((n : ℝ) + 1)) ^ 2 < 1 :=
        (div_lt_one (by positivity)).mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) n])
      rw [show (n : ℝ) * ε ^ 2 = ((n : ℝ) / (2 * ((n : ℝ) + 1)) ^ 2) * δ ^ 2 by
        simp only [ε, div_pow]; ring]
      simpa using mul_lt_mul_of_pos_right hn (sq_pos_of_pos hδpos)
    exact (sq_lt_sq₀ (norm_nonneg _) hδpos.le).mp (lt_of_le_of_lt hsq hlt)
  refine ⟨w, hball (by simpa [Metric.mem_ball] using hdist), fun k ↦ ?_,
    ((convex_ball z δ).isPathConnected ⟨z, Metric.mem_ball_self hδpos⟩).joinedIn z
      (Metric.mem_ball_self hδpos) w (by simpa [Metric.mem_ball] using hdist) |>.mono hball⟩
  change (if z k = 0 then (ε : ℂ) else z k) ≠ 0
  split_ifs with hk <;> [exact Complex.ofReal_ne_zero.mpr hεpos.ne'; exact hk]

private lemma exists_norm_le_of_isBounded {α : Type*} [NormedAddCommGroup α]
    {s : Set α} (hs : Bornology.IsBounded s) : ∃ C : ℝ, ∀ x ∈ s, ‖x‖ ≤ C := by
  obtain ⟨r, hr⟩ := hs.subset_closedBall 0
  exact ⟨r, fun x hx ↦ mem_closedBall_zero_iff.mp (hr hx)⟩

/-- If `monomialPolyhedron B` is nonempty and bounded, then `B.det ≠ 0` (line 193). -/
theorem det_ne_zero_of_isBounded_monomialPolyhedron {n : ℕ} {B : Matrix (Fin n) (Fin n) ℤ}
    (hne : (monomialPolyhedron B).Nonempty)
    (hbdd : Bornology.IsBounded (monomialPolyhedron B)) : B.det ≠ 0 := by
  intro hdet; obtain ⟨z₀, hz₀⟩ := hne
  obtain ⟨z₁, hz₁, hne1, -⟩ := exists_nonzero_coords_joinedIn hz₀
  set x₀ : Fin n → ℝ := fun k ↦ Real.log ‖z₁ k‖
  set Bℝ : Matrix (Fin n) (Fin n) ℝ := B.map Int.cast
  have hdetℝ : Bℝ.det = 0 := by
    rw [show Bℝ = (Int.castRingHom ℝ).mapMatrix B from rfl, ← RingHom.map_det, hdet, map_zero]
  obtain ⟨v, hv_ne, hv_ker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdetℝ
  obtain ⟨k₀, hk₀⟩ := Function.ne_iff.mp hv_ne
  set w : Fin n → ℝ := if 0 < v k₀ then v else -v
  have hw_pos : 0 < w k₀ := by
    dsimp only [w]
    split_ifs with h <;> [exact h; exact neg_pos.mpr (lt_of_le_of_ne (not_lt.mp h) hk₀)]
  have hw_ker : Bℝ *ᵥ w = 0 := by dsimp only [w]; split_ifs <;> simp [Matrix.mulVec_neg, hv_ker]
  obtain ⟨C, hC⟩ := exists_norm_le_of_isBounded hbdd
  set t : ℝ := max 0 ((Real.log (max C 1 + 1) - x₀ k₀) / w k₀)
  set zt : EuclideanSpace ℂ (Fin n) :=
    (WithLp.equiv 2 (Fin n → ℂ)).symm (fun k ↦ (Real.exp (x₀ k + t * w k) : ℂ))
  have hzt_mem : zt ∈ monomialPolyhedron B := by
    rw [exp_mem_monomialPolyhedron_iff]
    have hmv : Bℝ *ᵥ (fun k ↦ x₀ k + t * w k) = Bℝ *ᵥ x₀ := by
      change Bℝ *ᵥ (x₀ + t • w) = Bℝ *ᵥ x₀
      rw [Matrix.mulVec_add, Matrix.mulVec_smul, hw_ker, smul_zero, add_zero]
    exact fun i ↦ hmv ▸ log_norm_mem_mulVec_neg hz₁ hne1 i
  have hle : Real.exp (x₀ k₀ + t * w k₀) ≤ C :=
    (norm_toLp_exp (fun k ↦ x₀ k + t * w k) k₀) ▸ (PiLp.norm_apply_le zt k₀).trans (hC zt hzt_mem)
  have hge : max C 1 + 1 ≤ Real.exp (x₀ k₀ + t * w k₀) := by
    have := (div_le_iff₀ hw_pos).mp (le_max_right 0 ((Real.log (max C 1 + 1) - x₀ k₀) / w k₀))
    calc max C 1 + 1 = Real.exp (Real.log (max C 1 + 1)) := (Real.exp_log (by positivity)).symm
      _ ≤ Real.exp (x₀ k₀ + t * w k₀) := Real.exp_le_exp.mpr (by linarith)
  linarith [le_max_left C 1]

/-- If `monomialPolyhedron B` is bounded and `0 < B.det`, then every entry of `B.adjugate`
is nonnegative. -/
theorem entry_nonneg_adjugate_of_isBounded {n : ℕ} {B : Matrix (Fin n) (Fin n) ℤ}
    (hbdd : Bornology.IsBounded (monomialPolyhedron B)) (hdet : 0 < B.det) :
    ∀ i j : Fin n, 0 ≤ B.adjugate i j := by
  intro i j; by_contra hlt; push Not at hlt
  set Bℝ : Matrix (Fin n) (Fin n) ℝ := B.map Int.cast
  have hdetℝ : 0 < Bℝ.det := by
    rw [show Bℝ = (Int.castRingHom ℝ).mapMatrix B from rfl, ← RingHom.map_det]
    exact Int.cast_pos.mpr hdet
  have hinv_entry : Bℝ⁻¹ i j < 0 := by
    rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv]
    have hadj : Bℝ.adjugate i j = (B.adjugate i j : ℝ) := by
      rw [show Bℝ = (Int.castRingHom ℝ).mapMatrix B from rfl, ← RingHom.map_adjugate]; rfl
    rw [hadj]; exact mul_neg_of_pos_of_neg (inv_pos.mpr hdetℝ) (Int.cast_lt_zero.mpr hlt)
  obtain ⟨C, hC⟩ := exists_norm_le_of_isBounded hbdd
  set c₀ : ℝ := ∑ k : Fin n, Bℝ⁻¹ i k
  set t : ℝ := max 1 ((Real.log (max C 1 + 1) + c₀) / (-Bℝ⁻¹ i j))
  set x : Fin n → ℝ := -(Bℝ⁻¹ *ᵥ fun k ↦ if k = j then t + 1 else 1)
  set z : EuclideanSpace ℂ (Fin n) :=
    (WithLp.equiv 2 (Fin n → ℂ)).symm (fun k ↦ (Real.exp (x k) : ℂ))
  have hz_mem : z ∈ monomialPolyhedron B := by
    rw [exp_mem_monomialPolyhedron_iff]
    have hmv : Bℝ *ᵥ x = -(fun k ↦ if k = j then t + 1 else 1) := by
      simp only [x, Matrix.mulVec_neg, Matrix.mulVec_mulVec,
        Matrix.mul_nonsing_inv _ hdetℝ.ne'.isUnit, Matrix.one_mulVec]
    intro r; rw [hmv]; change -(if r = j then t + 1 else 1) < 0
    have ht : 0 < t := lt_of_lt_of_le zero_lt_one (le_max_left _ _); split_ifs <;> linarith
  have hxi_eq : x i = (-Bℝ⁻¹ i j) * t - c₀ := by
    simp only [x, Pi.neg_apply, Matrix.mulVec, dotProduct]
    have hsplit : ∑ k : Fin n, Bℝ⁻¹ i k * (if k = j then t + 1 else 1) = Bℝ⁻¹ i j * t + c₀ := by
      rw [Finset.sum_congr rfl fun k _ ↦ show Bℝ⁻¹ i k * (if k = j then t + 1 else 1) =
        (if k = j then Bℝ⁻¹ i k * t else 0) + Bℝ⁻¹ i k from by split_ifs <;> ring,
        Finset.sum_add_distrib]
      simp [c₀]
    rw [hsplit]; ring
  have hle : Real.exp (x i) ≤ C :=
    (norm_toLp_exp x i) ▸ (PiLp.norm_apply_le z i).trans (hC z hz_mem)
  have hge : max C 1 + 1 ≤ Real.exp (x i) := by
    have h1 : Real.log (max C 1 + 1) + c₀ ≤ (-Bℝ⁻¹ i j) * t := by
      rw [mul_comm]
      exact (div_le_iff₀ (neg_pos.mpr hinv_entry)).mp
        (le_max_right 1 ((Real.log (max C 1 + 1) + c₀) / (-Bℝ⁻¹ i j)))
    calc max C 1 + 1 = Real.exp (Real.log (max C 1 + 1)) := (Real.exp_log (by positivity)).symm
      _ ≤ Real.exp (x i) := Real.exp_le_exp.mpr (by linarith [hxi_eq])
  linarith [le_max_left C 1]

private lemma joinedIn_monomialPolyhedron {n : ℕ} (B : Matrix (Fin n) (Fin n) ℤ)
    {z₁ z₂ : EuclideanSpace ℂ (Fin n)} (hz₁ : z₁ ∈ monomialPolyhedron B)
    (hz₂ : z₂ ∈ monomialPolyhedron B) : JoinedIn (monomialPolyhedron B) z₁ z₂ := by
  obtain ⟨w₁, hw₁, hne₁, hj₁⟩ := exists_nonzero_coords_joinedIn hz₁
  obtain ⟨w₂, hw₂, hne₂, hj₂⟩ := exists_nonzero_coords_joinedIn hz₂
  have hrot : ∀ w : EuclideanSpace ℂ (Fin n), w ∈ monomialPolyhedron B →
      JoinedIn (monomialPolyhedron B) w
        ((WithLp.equiv 2 (Fin n → ℂ)).symm fun k ↦ (‖w k‖ : ℂ)) := fun w hw ↦ by
    let γ : unitInterval → EuclideanSpace ℂ (Fin n) := fun t ↦
      (WithLp.equiv 2 (Fin n → ℂ)).symm fun k ↦
        (‖w k‖ : ℂ) * Complex.exp (((1 - (t : ℝ)) * Complex.arg (w k) : ℝ) * Complex.I)
    have hcont : Continuous γ := (PiLp.continuous_toLp 2 (fun _ : Fin n ↦ ℂ)).comp <|
      continuous_pi fun k ↦ by fun_prop
    refine ⟨⟨⟨γ, hcont⟩, ?_, ?_⟩, fun t ↦ ?_⟩
    · ext k; change (‖w k‖ : ℂ) * Complex.exp (((1 - (0 : ℝ)) * Complex.arg (w k) : ℝ) *
        Complex.I) = w k; simp [Complex.norm_mul_exp_arg_mul_I]
    · ext k; change (‖w k‖ : ℂ) * Complex.exp (((1 - (1 : ℝ)) * Complex.arg (w k) : ℝ) *
        Complex.I) = (‖w k‖ : ℂ); simp
    · change γ t ∈ monomialPolyhedron B; rw [mem_monomialPolyhedron_iff] at hw ⊢; intro i
      have hnorm (k : Fin n) : ‖γ t k‖ = ‖w k‖ := by
        change ‖(‖w k‖ : ℂ) *
          Complex.exp (((1 - (t : ℝ)) * Complex.arg (w k) : ℝ) * Complex.I)‖ = ‖w k‖
        rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
          Real.norm_of_nonneg (norm_nonneg _)]
      simpa only [hnorm] using hw i
  let x₁ : Fin n → ℝ := fun k ↦ Real.log ‖w₁ k‖; let x₂ : Fin n → ℝ := fun k ↦ Real.log ‖w₂ k‖
  have hx₁ := log_norm_mem_mulVec_neg hw₁ hne₁; have hx₂ := log_norm_mem_mulVec_neg hw₂ hne₂
  let γ : unitInterval → EuclideanSpace ℂ (Fin n) := fun t ↦
    (WithLp.equiv 2 (Fin n → ℂ)).symm fun k ↦
      (Real.exp ((1 - (t : ℝ)) * x₁ k + (t : ℝ) * x₂ k) : ℂ)
  have hcont : Continuous γ := (PiLp.continuous_toLp 2 (fun _ : Fin n ↦ ℂ)).comp <|
    continuous_pi fun k ↦ by fun_prop
  have hr_join : JoinedIn (monomialPolyhedron B)
      ((WithLp.equiv 2 (Fin n → ℂ)).symm fun k ↦ (‖w₁ k‖ : ℂ))
      ((WithLp.equiv 2 (Fin n → ℂ)).symm fun k ↦ (‖w₂ k‖ : ℂ)) := by
    refine ⟨⟨⟨γ, hcont⟩, ?_, ?_⟩, fun t ↦ ?_⟩
    · ext k; change (Real.exp ((1 - (0 : ℝ)) * x₁ k + 0 * x₂ k) : ℂ) = (‖w₁ k‖ : ℂ)
      simp [x₁, Real.exp_log (norm_pos_iff.mpr (hne₁ k))]
    · ext k; change (Real.exp ((1 - (1 : ℝ)) * x₁ k + 1 * x₂ k) : ℂ) = (‖w₂ k‖ : ℂ)
      simp [x₂, Real.exp_log (norm_pos_iff.mpr (hne₂ k))]
    · change γ t ∈ monomialPolyhedron B; rw [exp_mem_monomialPolyhedron_iff]; intro i
      have hlin : (B.map (Int.cast : ℤ → ℝ) *ᵥ
          fun k ↦ (1 - (t : ℝ)) * x₁ k + (t : ℝ) * x₂ k) i =
          (1 - (t : ℝ)) * (B.map (Int.cast : ℤ → ℝ) *ᵥ x₁) i +
            (t : ℝ) * (B.map (Int.cast : ℤ → ℝ) *ᵥ x₂) i := by
        simp only [Matrix.mulVec, dotProduct, Matrix.map_apply]
        rw [Finset.sum_congr rfl fun j _ ↦ show (B i j : ℝ) * ((1 - (t : ℝ)) * x₁ j +
          (t : ℝ) * x₂ j) = (1 - (t : ℝ)) * ((B i j : ℝ) * x₁ j) +
          (t : ℝ) * ((B i j : ℝ) * x₂ j) from by ring,
          Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      rw [hlin]
      rcases eq_or_lt_of_le t.2.1 with ht0 | ht0
      · rw [← ht0]; linarith [hx₁ i]
      · have h1 := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr t.2.2) (hx₁ i).le
        have h2 := mul_neg_of_pos_of_neg ht0 (hx₂ i); linarith
  exact hj₁.trans ((hrot w₁ hw₁).trans (hr_join.trans (hrot w₂ hw₂).symm |>.trans hj₂.symm))

/-- Every nonempty monomial polyhedron is path-connected. -/
theorem isPathConnected_monomialPolyhedron {n : ℕ} {B : Matrix (Fin n) (Fin n) ℤ}
    (hne : (monomialPolyhedron B).Nonempty) : IsPathConnected (monomialPolyhedron B) :=
  ⟨hne.some, hne.some_mem, fun _ hy ↦ joinedIn_monomialPolyhedron B hne.some_mem hy⟩

/-- Every monomial polyhedron is preconnected. -/
theorem isPreconnected_monomialPolyhedron {n : ℕ} (B : Matrix (Fin n) (Fin n) ℤ) :
    IsPreconnected (monomialPolyhedron B) := by
  by_cases hne : (monomialPolyhedron B).Nonempty
  · exact (isPathConnected_monomialPolyhedron hne).isConnected.isPreconnected
  · rw [Set.not_nonempty_iff_eq_empty.mp hne]; exact isPreconnected_empty

/-- Every nonempty monomial polyhedron is connected. -/
theorem isConnected_monomialPolyhedron {n : ℕ} {B : Matrix (Fin n) (Fin n) ℤ}
    (hne : (monomialPolyhedron B).Nonempty) : IsConnected (monomialPolyhedron B) :=
  ⟨hne, isPreconnected_monomialPolyhedron B⟩

/-- When `B.det ≠ 0`, `monomialPolyhedron B` is connected. -/
theorem isConnected_monomialPolyhedron_of_det_ne_zero {n : ℕ} {B : Matrix (Fin n) (Fin n) ℤ}
    (hdet : B.det ≠ 0) : IsConnected (monomialPolyhedron B) :=
  isConnected_monomialPolyhedron (nonempty_monomialPolyhedron_of_det_ne_zero hdet)

/-- Any nonempty bounded `monomialPolyhedron B` satisfies `IsMonomialPolyhedron`. -/
theorem isMonomialPolyhedron_of_isBounded {n : ℕ} {B : Matrix (Fin n) (Fin n) ℤ}
    (hne : (monomialPolyhedron B).Nonempty)
    (hbdd : Bornology.IsBounded (monomialPolyhedron B)) :
    IsMonomialPolyhedron (monomialPolyhedron B) :=
  ⟨isOpen_monomialPolyhedron B, isConnected_monomialPolyhedron hne, hbdd, B, rfl⟩

/-! ### 2D Row-Swap, Sign Bounds, and Reduced Matrix `A` -/

/-- Swap the two rows of a `2 × 2` integer matrix (line 193). -/
def rowSwap (B : Matrix (Fin 2) (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ :=
  Matrix.of ![![B 1 0, B 1 1], ![B 0 0, B 0 1]]

theorem rowSwap_def (B : Matrix (Fin 2) (Fin 2) ℤ) :
    rowSwap B = Matrix.of ![![B 1 0, B 1 1], ![B 0 0, B 0 1]] := by rw [rowSwap]
@[simp] theorem rowSwap_00 (B : Matrix (Fin 2) (Fin 2) ℤ) : rowSwap B 0 0 = B 1 0 := by
  rw [rowSwap_def]; simp
@[simp] theorem rowSwap_01 (B : Matrix (Fin 2) (Fin 2) ℤ) : rowSwap B 0 1 = B 1 1 := by
  rw [rowSwap_def]; simp
@[simp] theorem rowSwap_10 (B : Matrix (Fin 2) (Fin 2) ℤ) : rowSwap B 1 0 = B 0 0 := by
  rw [rowSwap_def]; simp
@[simp] theorem rowSwap_11 (B : Matrix (Fin 2) (Fin 2) ℤ) : rowSwap B 1 1 = B 0 1 := by
  rw [rowSwap_def]; simp

@[simp] theorem rowSwap_rowSwap (B : Matrix (Fin 2) (Fin 2) ℤ) : rowSwap (rowSwap B) = B := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

theorem monomialPolyhedron_rowSwap (B : Matrix (Fin 2) (Fin 2) ℤ) :
    monomialPolyhedron (rowSwap B) = monomialPolyhedron B := by
  have hr0 : ∀ j : Fin 2, rowSwap B 0 j = B 1 j := fun j ↦ by fin_cases j <;> simp
  have hr1 : ∀ j : Fin 2, rowSwap B 1 j = B 0 j := fun j ↦ by fin_cases j <;> simp
  ext z; simp only [mem_monomialPolyhedron_iff, Fin.forall_fin_two, hr0, hr1]; exact and_comm

theorem det_rowSwap (B : Matrix (Fin 2) (Fin 2) ℤ) : (rowSwap B).det = -B.det := by
  rw [Matrix.det_fin_two, Matrix.det_fin_two, rowSwap_00, rowSwap_01, rowSwap_10, rowSwap_11]
  ring

theorem entry_01_nonpos_of_isBounded {B : Matrix (Fin 2) (Fin 2) ℤ}
    (hbdd : Bornology.IsBounded (monomialPolyhedron B)) (hdet : 0 < B.det) : B 0 1 ≤ 0 := by
  simpa [Matrix.adjugate_fin_two] using entry_nonneg_adjugate_of_isBounded hbdd hdet 0 1

theorem entry_10_nonpos_of_isBounded {B : Matrix (Fin 2) (Fin 2) ℤ}
    (hbdd : Bornology.IsBounded (monomialPolyhedron B)) (hdet : 0 < B.det) : B 1 0 ≤ 0 := by
  simpa [Matrix.adjugate_fin_two] using entry_nonneg_adjugate_of_isBounded hbdd hdet 1 0

private lemma diag_pos_of_isBounded_aux {B : Matrix (Fin 2) (Fin 2) ℤ}
    (hbdd : Bornology.IsBounded (monomialPolyhedron B)) (hdet : 0 < B.det) :
    0 < B 0 0 * B 1 1 := by
  have h01 := entry_01_nonpos_of_isBounded hbdd hdet
  have h10 := entry_10_nonpos_of_isBounded hbdd hdet
  rw [Matrix.det_fin_two] at hdet; nlinarith

theorem entry_00_pos_of_isBounded {B : Matrix (Fin 2) (Fin 2) ℤ}
    (hbdd : Bornology.IsBounded (monomialPolyhedron B)) (hdet : 0 < B.det) : 0 < B 0 0 := by
  have h00 : 0 ≤ B 0 0 := by
    simpa [Matrix.adjugate_fin_two] using entry_nonneg_adjugate_of_isBounded hbdd hdet 1 1
  have hmul := diag_pos_of_isBounded_aux hbdd hdet
  exact lt_of_le_of_ne h00 fun h ↦ by rw [← h, zero_mul] at hmul; omega

theorem entry_11_pos_of_isBounded {B : Matrix (Fin 2) (Fin 2) ℤ}
    (hbdd : Bornology.IsBounded (monomialPolyhedron B)) (hdet : 0 < B.det) : 0 < B 1 1 := by
  have h11 : 0 ≤ B 1 1 := by
    simpa [Matrix.adjugate_fin_two] using entry_nonneg_adjugate_of_isBounded hbdd hdet 0 0
  have hmul := diag_pos_of_isBounded_aux hbdd hdet
  exact lt_of_le_of_ne h11 fun h ↦ by rw [← h, mul_zero] at hmul; omega

/-- The diagonal GCD matrix `G = diag(gcd(b₂², b₁²), gcd(b₂¹, b₁¹))` (line 705). -/
def gcdFactorMatrix (B : Matrix (Fin 2) (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ :=
  Matrix.of ![![(Nat.gcd (B 1 1).natAbs (B 1 0).natAbs : ℤ), 0],
    ![0, (Nat.gcd (B 0 1).natAbs (B 0 0).natAbs : ℤ)]]

theorem gcdFactorMatrix_def (B : Matrix (Fin 2) (Fin 2) ℤ) :
    gcdFactorMatrix B = Matrix.of ![![(Nat.gcd (B 1 1).natAbs (B 1 0).natAbs : ℤ), 0],
      ![0, (Nat.gcd (B 0 1).natAbs (B 0 0).natAbs : ℤ)]] := by rw [gcdFactorMatrix]
@[simp] theorem gcdFactorMatrix_00 (B : Matrix (Fin 2) (Fin 2) ℤ) :
    gcdFactorMatrix B 0 0 = (Nat.gcd (B 1 1).natAbs (B 1 0).natAbs : ℤ) := by
  rw [gcdFactorMatrix_def]; simp
@[simp] theorem gcdFactorMatrix_01 (B : Matrix (Fin 2) (Fin 2) ℤ) :
    gcdFactorMatrix B 0 1 = 0 := by rw [gcdFactorMatrix_def]; simp
@[simp] theorem gcdFactorMatrix_10 (B : Matrix (Fin 2) (Fin 2) ℤ) :
    gcdFactorMatrix B 1 0 = 0 := by rw [gcdFactorMatrix_def]; simp
@[simp] theorem gcdFactorMatrix_11 (B : Matrix (Fin 2) (Fin 2) ℤ) :
    gcdFactorMatrix B 1 1 = (Nat.gcd (B 0 1).natAbs (B 0 0).natAbs : ℤ) := by
  rw [gcdFactorMatrix_def]; simp

theorem gcdFactorMatrix_00_pos {B : Matrix (Fin 2) (Fin 2) ℤ} (hdet : B.det ≠ 0) :
    0 < gcdFactorMatrix B 0 0 := by
  rw [gcdFactorMatrix_00, Int.natCast_pos, Nat.pos_iff_ne_zero]; intro h0
  rw [Nat.gcd_eq_zero_iff, Int.natAbs_eq_zero, Int.natAbs_eq_zero] at h0
  exact hdet (by rw [Matrix.det_fin_two, h0.1, h0.2]; ring)

theorem gcdFactorMatrix_11_pos {B : Matrix (Fin 2) (Fin 2) ℤ} (hdet : B.det ≠ 0) :
    0 < gcdFactorMatrix B 1 1 := by
  rw [gcdFactorMatrix_11, Int.natCast_pos, Nat.pos_iff_ne_zero]; intro h0
  rw [Nat.gcd_eq_zero_iff, Int.natAbs_eq_zero, Int.natAbs_eq_zero] at h0
  exact hdet (by rw [Matrix.det_fin_two, h0.1, h0.2]; ring)

/-- The reduced integer matrix `A` from Eq. `\eqref{matAAA}` (`C = A * G`). -/
def reducedMatrix (B : Matrix (Fin 2) (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ :=
  let g₁ : ℤ := (Nat.gcd (B 1 1).natAbs (B 1 0).natAbs : ℤ)
  let g₂ : ℤ := (Nat.gcd (B 0 1).natAbs (B 0 0).natAbs : ℤ)
  Matrix.of ![![B 1 1 / g₁, (-B 0 1) / g₂], ![(-B 1 0) / g₁, B 0 0 / g₂]]

theorem reducedMatrix_def (B : Matrix (Fin 2) (Fin 2) ℤ) :
    reducedMatrix B =
      let g₁ : ℤ := (Nat.gcd (B 1 1).natAbs (B 1 0).natAbs : ℤ)
      let g₂ : ℤ := (Nat.gcd (B 0 1).natAbs (B 0 0).natAbs : ℤ)
      Matrix.of ![![B 1 1 / g₁, (-B 0 1) / g₂], ![(-B 1 0) / g₁, B 0 0 / g₂]] := by
  rw [reducedMatrix]

@[simp] theorem reducedMatrix_00 (B : Matrix (Fin 2) (Fin 2) ℤ) :
    reducedMatrix B 0 0 = B 1 1 / (Nat.gcd (B 1 1).natAbs (B 1 0).natAbs : ℤ) := by
  rw [reducedMatrix_def]; simp
@[simp] theorem reducedMatrix_01 (B : Matrix (Fin 2) (Fin 2) ℤ) :
    reducedMatrix B 0 1 = (-B 0 1) / (Nat.gcd (B 0 1).natAbs (B 0 0).natAbs : ℤ) := by
  rw [reducedMatrix_def]; simp
@[simp] theorem reducedMatrix_10 (B : Matrix (Fin 2) (Fin 2) ℤ) :
    reducedMatrix B 1 0 = (-B 1 0) / (Nat.gcd (B 1 1).natAbs (B 1 0).natAbs : ℤ) := by
  rw [reducedMatrix_def]; simp
@[simp] theorem reducedMatrix_11 (B : Matrix (Fin 2) (Fin 2) ℤ) :
    reducedMatrix B 1 1 = B 0 0 / (Nat.gcd (B 0 1).natAbs (B 0 0).natAbs : ℤ) := by
  rw [reducedMatrix_def]; simp

private lemma natAbs_gcd_dvd_int {x : ℤ} {d : ℕ} (h : d ∣ x.natAbs) : (d : ℤ) ∣ x :=
  Int.natCast_dvd.mpr h

/-- Eq. (705): `B.adjugate = reducedMatrix B * gcdFactorMatrix B`. -/
theorem adjugate_eq_reducedMatrix_mul_gcdFactorMatrix (B : Matrix (Fin 2) (Fin 2) ℤ) :
    B.adjugate = reducedMatrix B * gcdFactorMatrix B := by
  ext i j; fin_cases i <;> fin_cases j <;>
    (rw [Matrix.adjugate_fin_two]; simp only [Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.of_apply]; dsimp; simp only [reducedMatrix_00, reducedMatrix_01, reducedMatrix_10,
      reducedMatrix_11, gcdFactorMatrix_00, gcdFactorMatrix_01, gcdFactorMatrix_10,
      gcdFactorMatrix_11, mul_zero, add_zero, zero_add])
  · exact (Int.ediv_mul_cancel (natAbs_gcd_dvd_int (Nat.gcd_dvd_left _ _))).symm
  · exact (Int.ediv_mul_cancel (dvd_neg.mpr (natAbs_gcd_dvd_int (Nat.gcd_dvd_left _ _)))).symm
  · exact (Int.ediv_mul_cancel (dvd_neg.mpr (natAbs_gcd_dvd_int (Nat.gcd_dvd_right _ _)))).symm
  · exact (Int.ediv_mul_cancel (natAbs_gcd_dvd_int (Nat.gcd_dvd_right _ _))).symm

/-- Determinant relation `(reducedMatrix B).det * g₁ * g₂ = B.det` (line 713). -/
theorem det_reducedMatrix_mul (B : Matrix (Fin 2) (Fin 2) ℤ) :
    (reducedMatrix B).det * (Nat.gcd (B 1 1).natAbs (B 1 0).natAbs : ℤ) *
      (Nat.gcd (B 0 1).natAbs (B 0 0).natAbs : ℤ) = B.det := by
  have h1 := congr_arg Matrix.det (adjugate_eq_reducedMatrix_mul_gcdFactorMatrix B)
  have hadj : B.adjugate.det = B.det := by
    rw [Matrix.adjugate_fin_two, Matrix.det_fin_two_of, Matrix.det_fin_two]; ring
  rw [hadj, Matrix.det_mul, Matrix.det_fin_two (gcdFactorMatrix B), gcdFactorMatrix_00,
    gcdFactorMatrix_01, gcdFactorMatrix_10, gcdFactorMatrix_11] at h1; linarith

theorem det_reducedMatrix_pos {B : Matrix (Fin 2) (Fin 2) ℤ} (hdet : 0 < B.det) :
    0 < (reducedMatrix B).det := by
  have hg1 := gcdFactorMatrix_00_pos hdet.ne'; have hg2 := gcdFactorMatrix_11_pos hdet.ne'
  rw [gcdFactorMatrix_00] at hg1; rw [gcdFactorMatrix_11] at hg2
  have hg := mul_pos hg1 hg2
  have hmul := det_reducedMatrix_mul B; rw [mul_assoc] at hmul; nlinarith

theorem reducedMatrix_nonneg {B : Matrix (Fin 2) (Fin 2) ℤ}
    (hbdd : Bornology.IsBounded (monomialPolyhedron B)) (hdet : 0 < B.det) :
    ∀ i j : Fin 2, 0 ≤ reducedMatrix B i j := by
  have h00 := entry_00_pos_of_isBounded hbdd hdet
  have h11 := entry_11_pos_of_isBounded hbdd hdet
  have h01 := entry_01_nonpos_of_isBounded hbdd hdet
  have h10 := entry_10_nonpos_of_isBounded hbdd hdet
  intro i j; fin_cases i <;> fin_cases j <;>
    exact Int.ediv_nonneg (by linarith) (Int.natCast_nonneg _)

theorem reducedMatrix_diag_pos {B : Matrix (Fin 2) (Fin 2) ℤ}
    (hbdd : Bornology.IsBounded (monomialPolyhedron B)) (hdet : 0 < B.det) :
    0 < reducedMatrix B 0 0 ∧ 0 < reducedMatrix B 1 1 := by
  have h00 := entry_00_pos_of_isBounded hbdd hdet
  have h11 := entry_11_pos_of_isBounded hbdd hdet
  have hg1 := gcdFactorMatrix_00_pos hdet.ne'; have hg2 := gcdFactorMatrix_11_pos hdet.ne'
  have ha00 : reducedMatrix B 0 0 * gcdFactorMatrix B 0 0 = B 1 1 := by
    rw [reducedMatrix_00, gcdFactorMatrix_00]
    exact Int.ediv_mul_cancel (natAbs_gcd_dvd_int (Nat.gcd_dvd_left _ _))
  have ha11 : reducedMatrix B 1 1 * gcdFactorMatrix B 1 1 = B 0 0 := by
    rw [reducedMatrix_11, gcdFactorMatrix_11]
    exact Int.ediv_mul_cancel (natAbs_gcd_dvd_int (Nat.gcd_dvd_right _ _))
  exact ⟨by nlinarith, by nlinarith⟩

private lemma natAbs_div_gcd {x : ℤ} {d : ℕ} (hd : 0 < d) (hdiv : (d : ℤ) ∣ x) :
    (x / (d : ℤ)).natAbs = x.natAbs / d := by
  have h1 := congr_arg Int.natAbs (Int.ediv_mul_cancel hdiv)
  rw [Int.natAbs_mul, Int.natAbs_natCast] at h1; exact Nat.eq_div_of_mul_eq_left hd.ne' h1

theorem reducedMatrix_col_coprime {B : Matrix (Fin 2) (Fin 2) ℤ} (hdet : B.det ≠ 0) :
    Nat.gcd (reducedMatrix B 0 0).natAbs (reducedMatrix B 1 0).natAbs = 1 ∧
      Nat.gcd (reducedMatrix B 0 1).natAbs (reducedMatrix B 1 1).natAbs = 1 := by
  have hg1 : 0 < Nat.gcd (B 1 1).natAbs (B 1 0).natAbs :=
    Int.natCast_pos.mp (by simpa [gcdFactorMatrix_00] using gcdFactorMatrix_00_pos hdet)
  have hg2 : 0 < Nat.gcd (B 0 1).natAbs (B 0 0).natAbs :=
    Int.natCast_pos.mp (by simpa [gcdFactorMatrix_11] using gcdFactorMatrix_11_pos hdet)
  rw [reducedMatrix_00, reducedMatrix_10, reducedMatrix_01, reducedMatrix_11,
    natAbs_div_gcd hg1 (natAbs_gcd_dvd_int (Nat.gcd_dvd_left _ _)),
    natAbs_div_gcd hg1 (dvd_neg.mpr (natAbs_gcd_dvd_int (Nat.gcd_dvd_right _ _))),
    natAbs_div_gcd hg2 (dvd_neg.mpr (natAbs_gcd_dvd_int (Nat.gcd_dvd_left _ _))),
    natAbs_div_gcd hg2 (natAbs_gcd_dvd_int (Nat.gcd_dvd_right _ _)),
    Int.natAbs_neg, Int.natAbs_neg, Nat.gcd_div (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _),
    Nat.gcd_div (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _), Nat.div_self hg1,
    Nat.div_self hg2]
  exact ⟨rfl, rfl⟩

private lemma natAbs_eq_mul_of_dvd {x : ℤ} {d : ℕ} (hdiv : (d : ℤ) ∣ x) :
    x.natAbs = (x / (d : ℤ)).natAbs * d := by
  have h := congr_arg Int.natAbs (Int.ediv_mul_cancel hdiv)
  rw [Int.natAbs_mul, Int.natAbs_natCast] at h; exact h.symm

private lemma norm_pow_lt_row_aux {f : Fin 2 → ℤ} {r : Fin 2 → ℝ} (i j : Fin 2) (hij : i ≠ j)
    (hi : 0 < f i) (hj : f j ≤ 0) (hrj : 0 ≤ r j) {p q : ℕ} (g : ℕ)
    (hp : (f i).natAbs = p * g) (hq : (f j).natAbs = q * g)
    (hrow : (∏ k with 0 < f k, r k ^ (f k).natAbs) < ∏ k with f k < 0, r k ^ (f k).natAbs) :
    r i ^ p < r j ^ q := by
  have hlhs : (∏ k with 0 < f k, r k ^ (f k).natAbs) = r i ^ (f i).natAbs := by
    rw [show Finset.univ.filter (fun k ↦ 0 < f k) = {i} from by
      ext k; fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all, Finset.prod_singleton]
  have hrhs : (∏ k with f k < 0, r k ^ (f k).natAbs) = r j ^ (f j).natAbs := by
    rcases eq_or_lt_of_le hj with h0 | hlt
    · rw [show Finset.univ.filter (fun k ↦ f k < 0) = ∅ from by
        ext k; fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all <;> omega,
        Finset.prod_empty, h0, Int.natAbs_zero, pow_zero]
    · rw [show Finset.univ.filter (fun k ↦ f k < 0) = {j} from by
        ext k; fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all <;> omega,
        Finset.prod_singleton]
  rw [hlhs, hrhs, hp, hq] at hrow; by_contra hle; push Not at hle
  have hpow : r j ^ (q * g) ≤ r i ^ (p * g) := by
    rw [pow_mul, pow_mul]; exact pow_le_pow_left₀ (pow_nonneg hrj q) hle g
  linarith

/-- On `monomialPolyhedron B`, `‖z 0‖ ^ (A 1 1).natAbs < ‖z 1‖ ^ (A 0 1).natAbs`. -/
theorem norm_pow_lt_of_mem_monomialPolyhedron_0 {B : Matrix (Fin 2) (Fin 2) ℤ}
    (hbdd : Bornology.IsBounded (monomialPolyhedron B)) (hdet : 0 < B.det)
    {z : EuclideanSpace ℂ (Fin 2)} (hz : z ∈ monomialPolyhedron B) :
    ‖z 0‖ ^ (reducedMatrix B 1 1).natAbs < ‖z 1‖ ^ (reducedMatrix B 0 1).natAbs := by
  refine norm_pow_lt_row_aux 0 1 (by decide) (entry_00_pos_of_isBounded hbdd hdet)
    (entry_01_nonpos_of_isBounded hbdd hdet) (norm_nonneg (z 1))
    (Nat.gcd (B 0 1).natAbs (B 0 0).natAbs) ?_ ?_ ((mem_monomialPolyhedron_iff B z).mp hz 0)
  · simpa [reducedMatrix_11] using natAbs_eq_mul_of_dvd
      (natAbs_gcd_dvd_int (Nat.gcd_dvd_right (B 0 1).natAbs (B 0 0).natAbs))
  · simpa [reducedMatrix_01, Int.natAbs_neg] using natAbs_eq_mul_of_dvd
      (dvd_neg.mpr (natAbs_gcd_dvd_int (Nat.gcd_dvd_left (B 0 1).natAbs (B 0 0).natAbs)))

/-- On `monomialPolyhedron B`, `‖z 1‖ ^ (A 0 0).natAbs < ‖z 0‖ ^ (A 1 0).natAbs`. -/
theorem norm_pow_lt_of_mem_monomialPolyhedron_1 {B : Matrix (Fin 2) (Fin 2) ℤ}
    (hbdd : Bornology.IsBounded (monomialPolyhedron B)) (hdet : 0 < B.det)
    {z : EuclideanSpace ℂ (Fin 2)} (hz : z ∈ monomialPolyhedron B) :
    ‖z 1‖ ^ (reducedMatrix B 0 0).natAbs < ‖z 0‖ ^ (reducedMatrix B 1 0).natAbs := by
  refine norm_pow_lt_row_aux 1 0 (by decide) (entry_11_pos_of_isBounded hbdd hdet)
    (entry_10_nonpos_of_isBounded hbdd hdet) (norm_nonneg (z 0))
    (Nat.gcd (B 1 1).natAbs (B 1 0).natAbs) ?_ ?_ ((mem_monomialPolyhedron_iff B z).mp hz 1)
  · simpa [reducedMatrix_00] using natAbs_eq_mul_of_dvd
      (natAbs_gcd_dvd_int (Nat.gcd_dvd_left (B 1 1).natAbs (B 1 0).natAbs))
  · simpa [reducedMatrix_10, Int.natAbs_neg] using natAbs_eq_mul_of_dvd
      (dvd_neg.mpr (natAbs_gcd_dvd_int (Nat.gcd_dvd_right (B 1 1).natAbs (B 1 0).natAbs)))

/-- Nonvanishing of the Bergman kernel denominator factors on `monomialPolyhedron B ×
monomialPolyhedron B` (Eq. `\eqref{summation5}`). -/
theorem denom_ne_zero_of_mem_monomialPolyhedron {B : Matrix (Fin 2) (Fin 2) ℤ}
    (hbdd : Bornology.IsBounded (monomialPolyhedron B)) (hdet : 0 < B.det)
    {z w : EuclideanSpace ℂ (Fin 2)}
    (hz : z ∈ monomialPolyhedron B) (hw : w ∈ monomialPolyhedron B) :
    let A := reducedMatrix B
    let t : Fin 2 → ℂ := fun j ↦ z j * starRingEnd ℂ (w j)
    t 1 ^ (A 0 1).natAbs - t 0 ^ (A 1 1).natAbs ≠ 0 ∧
      t 0 ^ (A 1 0).natAbs - t 1 ^ (A 0 0).natAbs ≠ 0 := by
  intro A t
  have hnorm_t : ∀ j : Fin 2, ‖t j‖ = ‖z j‖ * ‖w j‖ := fun j ↦ by
    change ‖z j * star (w j)‖ = ‖z j‖ * ‖w j‖; rw [norm_mul, norm_star]
  have hstep : ∀ (a b : ℕ) (i j : Fin 2),
      (∀ u ∈ monomialPolyhedron B, ‖u i‖ ^ a < ‖u j‖ ^ b) →
      t j ^ b - t i ^ a ≠ 0 := fun a b i j hlt heq ↦ by
    have hmul : ‖t i‖ ^ a < ‖t j‖ ^ b := by
      rw [hnorm_t i, hnorm_t j, mul_pow, mul_pow]
      exact mul_lt_mul'' (hlt z hz) (hlt w hw) (pow_nonneg (norm_nonneg _) _)
        (pow_nonneg (norm_nonneg _) _)
    have h := congr_arg norm (sub_eq_zero.mp heq); simp only [norm_pow] at h; linarith
  exact ⟨hstep _ _ 0 1 fun _ h ↦ norm_pow_lt_of_mem_monomialPolyhedron_0 hbdd hdet h,
    hstep _ _ 1 0 fun _ h ↦ norm_pow_lt_of_mem_monomialPolyhedron_1 hbdd hdet h⟩

/-! ### Combinatorial & Polynomial Definitions and Generalized Hartogs Triangle -/

/-- The tent coefficient function `D_k(r)` from Eq. `\eqref{dkr}` (lines 203-212). -/
def polyDegCoeff (k r : ℤ) : ℤ :=
  if 0 ≤ r ∧ r ≤ k - 1 then 1 + r
  else if k ≤ r ∧ r ≤ 2 * k - 2 then 2 * k - (1 + r)
  else 0

theorem polyDegCoeff_def (k r : ℤ) :
    polyDegCoeff k r = if 0 ≤ r ∧ r ≤ k - 1 then 1 + r
      else if k ≤ r ∧ r ≤ 2 * k - 2 then 2 * k - (1 + r) else 0 := by rw [polyDegCoeff]

theorem polyDegCoeff_nonneg (r : ℤ) {k : ℤ} : 0 ≤ polyDegCoeff k r := by
  rw [polyDegCoeff_def]; split_ifs <;> omega

theorem polyDegCoeff_eq_zero_of_lt {k r : ℤ} (hr : r < 0) : polyDegCoeff k r = 0 := by
  rw [polyDegCoeff_def]; split_ifs <;> omega

theorem polyDegCoeff_eq_zero_of_gt {k r : ℤ} (hr : 2 * k - 2 < r) : polyDegCoeff k r = 0 := by
  rw [polyDegCoeff_def]; split_ifs <;> omega

/-- Polynomial form of Lemma 1. -/
theorem lemma1_poly (k : ℕ) (hk : 0 < k) :
    (∑ i ∈ Finset.range k, (Polynomial.X : Polynomial ℤ) ^ i) ^ 2 =
      ∑ r ∈ Finset.range (2 * k - 1), Polynomial.C (polyDegCoeff k r) * Polynomial.X ^ r := by
  induction k, hk using Nat.le_induction with
  | base => simp [polyDegCoeff_def]
  | succ k hk ih =>
    rw [Finset.sum_range_succ, add_sq, ih]
    set S := ∑ i ∈ Finset.range k, (Polynomial.X : Polynomial ℤ) ^ i
    ext r
    have hcoeff : ∀ (n : ℕ) (f : ℕ → ℤ) (m : ℕ),
        (∑ i ∈ Finset.range n, Polynomial.C (f i) * Polynomial.X ^ i).coeff m =
          if m < n then f m else 0 := fun n f m ↦ by
      rw [← Polynomial.lcoeff_apply, map_sum]
      simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_range]
    have hS : S = ∑ i ∈ Finset.range k, Polynomial.C (1 : ℤ) * Polynomial.X ^ i := by simp [S]
    have hcross : (2 * S * Polynomial.X ^ k).coeff r =
        if k ≤ r ∧ r ≤ 2 * k - 1 then 2 else 0 := by
      rw [mul_comm (2 * S) (Polynomial.X ^ k), Polynomial.coeff_X_pow_mul',
        Polynomial.coeff_ofNat_mul]
      split_ifs <;> try (rw [hS, hcoeff k (fun _ ↦ 1) (r - k)]; split_ifs <;> omega)
      all_goals omega
    have hpow2 : ((Polynomial.X ^ k : Polynomial ℤ) ^ 2).coeff r =
        if r = 2 * k then 1 else 0 := by rw [← pow_mul, mul_comm k 2, Polynomial.coeff_X_pow]
    rw [Polynomial.coeff_add, Polynomial.coeff_add,
      hcoeff (2 * k - 1) (fun i ↦ polyDegCoeff k i) r,
      hcoeff (2 * (k + 1) - 1) (fun i ↦ polyDegCoeff (↑(k + 1)) i) r, hcross, hpow2]
    simp only [polyDegCoeff_def]; split_ifs <;> omega

/-- Lemma 1 (`\label{lemma1,event}`, lines 214-220): for `k > 0` and `x ≠ 1` in `ℂ`,
`((1 - x ^ k) / (1 - x)) ^ 2 = ∑ r ∈ Finset.range (2 * k - 1), D_k(r) * x ^ r`. -/
theorem lemma1_event (k : ℕ) (hk : 0 < k) {x : ℂ} (hx : x ≠ 1) :
    ((1 - x ^ k) / (1 - x)) ^ 2 =
      ∑ r ∈ Finset.range (2 * k - 1), (polyDegCoeff k r : ℂ) * x ^ r := by
  have h1x : 1 - x ≠ 0 := sub_ne_zero.mpr hx.symm
  have hgeom : (1 - x ^ k) / (1 - x) = ∑ i ∈ Finset.range k, x ^ i := by
    rw [div_eq_iff h1x, geom_sum_mul_neg]
  rw [hgeom]
  simpa [map_pow, map_sum, map_mul, Polynomial.aeval_C, Polynomial.aeval_X] using
    congr_arg (Polynomial.aeval x) (lemma1_poly k hk)

/-- The column-swap involution matrix `R = !![0, 1; 1, 0]` (lines 235-242). -/
def swapMatR : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of ![![0, 1], ![1, 0]]
theorem swapMatR_def : swapMatR = Matrix.of ![![0, 1], ![1, 0]] := by rw [swapMatR]
@[simp] theorem swapMatR_00 : swapMatR 0 0 = 0 := by rw [swapMatR_def]; simp
@[simp] theorem swapMatR_01 : swapMatR 0 1 = 1 := by rw [swapMatR_def]; simp
@[simp] theorem swapMatR_10 : swapMatR 1 0 = 1 := by rw [swapMatR_def]; simp
@[simp] theorem swapMatR_11 : swapMatR 1 1 = 0 := by rw [swapMatR_def]; simp
@[simp] theorem det_swapMatR : swapMatR.det = -1 := by
  rw [Matrix.det_fin_two, swapMatR_00, swapMatR_01, swapMatR_10, swapMatR_11]; ring
@[simp] theorem swapMatR_mul_swapMatR : swapMatR * swapMatR = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- Permanent formula for a `2 × 2` matrix over a commutative semiring. -/
theorem permanent_fin_two {R : Type*} [CommSemiring R] (P : Matrix (Fin 2) (Fin 2) R) :
    P.permanent = P 0 0 * P 1 1 + P 0 1 * P 1 0 := by
  have huniv : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by decide
  rw [Matrix.permanent, huniv, Finset.sum_pair (by decide), Fin.prod_univ_two, Fin.prod_univ_two]
  simp [Equiv.swap_apply_left, Equiv.swap_apply_right]; ring

/-- Exponent shift function `N(P, γ)` from Eq. `\eqref{funnn}` (line 232). -/
def exponentShift (P : Matrix (Fin 2) (Fin 2) ℤ) (γ : Fin 2 → ℤ) : ℤ :=
  P 0 0 * γ 0 + P 1 0 * γ 1 - 2 * P 0 0 * P 1 0 + P 0 0 + P 1 0 - 1 -
    Matrix.permanent P + |P.det|

theorem exponentShift_def (P : Matrix (Fin 2) (Fin 2) ℤ) (γ : Fin 2 → ℤ) :
    exponentShift P γ = P 0 0 * γ 0 + P 1 0 * γ 1 - 2 * P 0 0 * P 1 0 + P 0 0 + P 1 0 - 1 -
      Matrix.permanent P + |P.det| := by rw [exponentShift]

theorem exponentShift_of_det_pos {A : Matrix (Fin 2) (Fin 2) ℤ} (hdet : 0 < A.det)
    (γ : Fin 2 → ℤ) : exponentShift A γ = A 0 0 * γ 0 + A 1 0 * γ 1 - 2 * A 0 0 * A 1 0 +
      A 0 0 + A 1 0 - 2 * A 1 0 * A 0 1 - 1 := by
  rw [exponentShift_def, permanent_fin_two, abs_of_pos hdet, Matrix.det_fin_two]; ring

theorem exponentShift_mul_swapMatR_of_det_pos {A : Matrix (Fin 2) (Fin 2) ℤ} (hdet : 0 < A.det)
    (γ : Fin 2 → ℤ) : exponentShift (A * swapMatR) γ = A 0 1 * γ 0 + A 1 1 * γ 1 -
      2 * A 1 0 * A 0 1 + A 0 1 + A 1 1 - 2 * A 0 1 * A 1 1 - 1 := by
  have hdetR : (A * swapMatR).det = -A.det := by rw [Matrix.det_mul, det_swapMatR]; ring
  have hm : A * swapMatR = Matrix.of ![![A 0 1, A 0 0], ![A 1 1, A 1 0]] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  rw [exponentShift_def, permanent_fin_two, hdetR, abs_neg, abs_of_pos hdet, hm,
    Matrix.det_fin_two]; simp; ring

/-- The numerator polynomial `g(t₁, t₂) ∈ ℤ[t₁, t₂]` from Theorem 2. -/
noncomputable def monomialPolyNumerator (A : Matrix (Fin 2) (Fin 2) ℤ) : MvPolynomial (Fin 2) ℤ :=
  ∑ γ₀ ∈ Finset.range (2 * A 1 0 + 2 * A 1 1 - 1).toNat,
    ∑ γ₁ ∈ Finset.range (2 * A 0 0 + 2 * A 0 1 - 1).toNat,
      (polyDegCoeff A.det (exponentShift A ![(γ₀ : ℤ), (γ₁ : ℤ)]) *
        polyDegCoeff A.det (exponentShift (A * swapMatR) ![(γ₀ : ℤ), (γ₁ : ℤ)])) •
          (MvPolynomial.X 0 ^ γ₀ * MvPolynomial.X 1 ^ γ₁)

theorem monomialPolyNumerator_def (A : Matrix (Fin 2) (Fin 2) ℤ) :
    monomialPolyNumerator A =
      ∑ γ₀ ∈ Finset.range (2 * A 1 0 + 2 * A 1 1 - 1).toNat,
        ∑ γ₁ ∈ Finset.range (2 * A 0 0 + 2 * A 0 1 - 1).toNat,
          (polyDegCoeff A.det (exponentShift A ![(γ₀ : ℤ), (γ₁ : ℤ)]) *
            polyDegCoeff A.det (exponentShift (A * swapMatR) ![(γ₀ : ℤ), (γ₁ : ℤ)])) •
              (MvPolynomial.X 0 ^ γ₀ * MvPolynomial.X 1 ^ γ₁) := by rw [monomialPolyNumerator]

theorem monomialPolyNumerator_coeff (A : Matrix (Fin 2) (Fin 2) ℤ) (m : Fin 2 →₀ ℕ) :
    (monomialPolyNumerator A).coeff m =
      if m 0 < (2 * A 1 0 + 2 * A 1 1 - 1).toNat ∧
          m 1 < (2 * A 0 0 + 2 * A 0 1 - 1).toNat then
        polyDegCoeff A.det (exponentShift A ![(m 0 : ℤ), (m 1 : ℤ)]) *
          polyDegCoeff A.det (exponentShift (A * swapMatR) ![(m 0 : ℤ), (m 1 : ℤ)])
      else 0 := by
  rw [monomialPolyNumerator_def]
  simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_smul, smul_eq_mul,
    MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial, one_mul,
    MvPolynomial.coeff_monomial]
  have hsingle (a b : ℕ) :
      (Finsupp.single (0 : Fin 2) a + Finsupp.single 1 b = m) ↔ a = m 0 ∧ b = m 1 := by
    refine ⟨fun h ↦ ?_, fun ⟨ha, hb⟩ ↦ by subst ha hb; ext i; fin_cases i <;> simp⟩
    have h0 := DFunLike.congr_fun h 0; have h1 := DFunLike.congr_fun h 1
    simp only [Finsupp.add_apply, Finsupp.single_apply, Fin.isValue] at h0 h1
    exact ⟨by simpa using h0, by simpa using h1⟩
  simp only [hsingle, mul_ite, mul_one, mul_zero]
  by_cases h : m 0 < (2 * A 1 0 + 2 * A 1 1 - 1).toNat ∧
      m 1 < (2 * A 0 0 + 2 * A 0 1 - 1).toNat
  · rw [ite_eq_left_iff.mpr fun hc ↦ False.elim (hc h)]
    rw [Finset.sum_eq_single (m 0) (fun a _ ha ↦ Finset.sum_eq_zero fun b _ ↦ by simp [ha])
      (fun hm0 ↦ False.elim (hm0 (Finset.mem_range.mpr h.1)))]
    rw [Finset.sum_eq_single (m 1) (fun b _ hb ↦ by simp [hb])
      (fun hm1 ↦ False.elim (hm1 (Finset.mem_range.mpr h.2)))]
    simp
  · rw [ite_eq_right_iff.mpr fun hc ↦ False.elim (h hc)]
    exact Finset.sum_eq_zero fun a ha ↦ Finset.sum_eq_zero fun b hb ↦ by
      have hne : ¬ (a = m 0 ∧ b = m 1) := fun ⟨ea, eb⟩ ↦
        h ⟨ea ▸ Finset.mem_range.mp ha, eb ▸ Finset.mem_range.mp hb⟩
      simp [hne]

theorem eval_monomialPolyNumerator {R : Type*} [CommRing R] (A : Matrix (Fin 2) (Fin 2) ℤ)
    (t : Fin 2 → R) :
    MvPolynomial.eval t (MvPolynomial.map (Int.castRingHom R) (monomialPolyNumerator A)) =
      ∑ γ₀ ∈ Finset.range (2 * A 1 0 + 2 * A 1 1 - 1).toNat,
        ∑ γ₁ ∈ Finset.range (2 * A 0 0 + 2 * A 0 1 - 1).toNat,
          ((polyDegCoeff A.det (exponentShift A ![(γ₀ : ℤ), (γ₁ : ℤ)]) *
            polyDegCoeff A.det (exponentShift (A * swapMatR) ![(γ₀ : ℤ), (γ₁ : ℤ)]) : ℤ) : R) *
              (t 0 ^ γ₀ * t 1 ^ γ₁) := by
  rw [monomialPolyNumerator_def]
  simp only [map_sum, zsmul_eq_mul, map_mul, map_pow, MvPolynomial.map_X, MvPolynomial.eval_X,
    map_intCast]

/-- The generalized Hartogs triangle `ℋ(k₁, -k₂) ⊂ ℂ²` from Eq. (457). -/
noncomputable def generalizedHartogsTriangle (k₁ k₂ : ℕ) : Set (EuclideanSpace ℂ (Fin 2)) :=
  {z | ‖z 0‖ ^ k₁ < ‖z 1‖ ^ k₂ ∧ ‖z 1‖ ^ k₂ < 1}

theorem generalizedHartogsTriangle_def (k₁ k₂ : ℕ) :
    generalizedHartogsTriangle k₁ k₂ = {z | ‖z 0‖ ^ k₁ < ‖z 1‖ ^ k₂ ∧ ‖z 1‖ ^ k₂ < 1} := by
  rw [generalizedHartogsTriangle]

@[simp] theorem mem_generalizedHartogsTriangle_iff (k₁ k₂ : ℕ) (z : EuclideanSpace ℂ (Fin 2)) :
    z ∈ generalizedHartogsTriangle k₁ k₂ ↔ ‖z 0‖ ^ k₁ < ‖z 1‖ ^ k₂ ∧ ‖z 1‖ ^ k₂ < 1 := by
  rw [generalizedHartogsTriangle]; rfl

theorem isOpen_generalizedHartogsTriangle (k₁ k₂ : ℕ) :
    IsOpen (generalizedHartogsTriangle k₁ k₂) := by
  rw [generalizedHartogsTriangle_def]
  exact IsOpen.inter
    (isOpen_lt ((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℂ) 0).norm.pow k₁)
      ((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℂ) 1).norm.pow k₂))
    (isOpen_lt ((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℂ) 1).norm.pow k₂) continuous_const)

theorem isBounded_generalizedHartogsTriangle (k₁ k₂ : ℕ) :
    Bornology.IsBounded (generalizedHartogsTriangle k₁ k₂) := by
  rw [Metric.isBounded_iff_subset_closedBall (0 : EuclideanSpace ℂ (Fin 2))]
  refine ⟨2, fun z hz ↦ ?_⟩
  rw [mem_generalizedHartogsTriangle_iff] at hz; rw [mem_closedBall_zero_iff]
  have hlt1 : ∀ {x : ℝ} {k : ℕ}, x ^ k < 1 → x < 1 := fun h ↦ by
    by_contra hle; push Not at hle; exact not_le.mpr h (one_le_pow₀ hle)
  have hz1 : ‖z 1‖ < 1 := hlt1 hz.2; have hz0 : ‖z 0‖ < 1 := hlt1 (hz.1.trans hz.2)
  have hsq : ‖z‖ ^ 2 < 2 ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]; nlinarith [norm_nonneg (z 0), norm_nonneg (z 1)]
  exact ((sq_lt_sq₀ (norm_nonneg z) (by norm_num)).mp hsq).le

theorem generalizedHartogsTriangle_zero_eq_empty (k₁ : ℕ) :
    generalizedHartogsTriangle k₁ 0 = ∅ := by ext z; simp

theorem generalizedHartogsTriangle_eq_monomialPolyhedron {k₁ k₂ : ℕ} (hk₁ : 0 < k₁)
    (hk₂ : 0 < k₂) :
    generalizedHartogsTriangle k₁ k₂ =
      monomialPolyhedron (Matrix.of ![![(k₁ : ℤ), -(k₂ : ℤ)], ![0, 1]]) := by
  ext z
  simp only [mem_generalizedHartogsTriangle_iff, mem_monomialPolyhedron_iff, Fin.forall_fin_two]
  rw [show Finset.univ.filter (fun k : Fin 2 ↦
      0 < (Matrix.of ![![(k₁ : ℤ), -(k₂ : ℤ)], ![0, 1]]) 0 k) = {0} from by
      ext k; fin_cases k <;> simp [hk₁],
    show Finset.univ.filter (fun k : Fin 2 ↦
      (Matrix.of ![![(k₁ : ℤ), -(k₂ : ℤ)], ![0, 1]]) 0 k < 0) = {1} from by
      ext k; fin_cases k <;> simp [hk₂],
    show Finset.univ.filter (fun k : Fin 2 ↦
      0 < (Matrix.of ![![(k₁ : ℤ), -(k₂ : ℤ)], ![0, 1]]) 1 k) = {1} from by
      ext k; fin_cases k <;> simp,
    show Finset.univ.filter (fun k : Fin 2 ↦
      (Matrix.of ![![(k₁ : ℤ), -(k₂ : ℤ)], ![0, 1]]) 1 k < 0) = ∅ from by
      ext k; fin_cases k <;> simp]
  simp only [Finset.prod_singleton, Finset.prod_empty, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Int.natAbs_natCast, Int.natAbs_neg, Int.natAbs_one, pow_one]
  refine and_congr_right fun _ ↦ ⟨fun h ↦ by
    by_contra hle; push Not at hle; exact not_le.mpr h (one_le_pow₀ hle),
    fun h ↦ pow_lt_one₀ (norm_nonneg _) h hk₂.ne'⟩

end Papers.arxiv_2303_14268
