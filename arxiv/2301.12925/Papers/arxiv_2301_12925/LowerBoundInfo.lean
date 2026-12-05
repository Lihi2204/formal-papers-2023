module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aadil Oufkir, "Sample-Optimal Quantum
   Process Tomography with Non-Adaptive Incoherent Measurements", arXiv:2301.12925,
   https://arxiv.org/abs/2301.12925, DOI: https://doi.org/10.1109/ISIT54713.2023.10206538.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_12925.Defs

import CslibFrontier.Foundations.Quantum.POVM.Density
import CslibFrontier.Probability.Entropy
import CslibFrontier.Probability.MutualInformation
import CslibFrontier.Probability.Product
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Information-Theoretic Lemmas for the Process Tomography Lower Bound

This module establishes the core technical lemmas of Section 2 (`main.tex:255-578`):

1. **Logarithmic quadratic upper bound** (`neg_log_one_add_le_quad`) and a concrete witness
   (`neg_log_one_add_half_counterexample`) showing why the literal `x² / 2` bound in
   `main.tex:393` fails on `(-1/2, 0)` while `x² / (2 (1 - B))` preserves the exact constant `3`
   of Lemma 2.4 for `|Φ| ≤ 1/3` (and constant `6` for `|Φ| ≤ 3/4`).
2. **Ancilla-dimension-independent Choi probe representation** (`probeChoiMat`): expresses
   `⟨φ | (id ⊗ L)(ρ) | φ⟩ = Tr(J_L S)` for a PSD matrix `S` of trace `D ⟨φ | (id ⊗ D)(ρ) | φ⟩`,
   working uniformly for every ancilla dimension `d_anc : ℕ` (resolving the `main.tex:528` typo).
3. **Rank-1 POVM refinement, chain rule, and Lemma 2.4 (`lem: cond-mut-inf`, `main.tex:343-349`)**:
   bounds `I(X : I_t | I_{< t})` by the weighted chi-square average.
   (see `LowerBoundMoments` for the Haar and clamped-GUE second-moment bounds).
-/

public section

namespace Papers.arxiv_2301_12925

open Matrix Finset MeasureTheory Filter Topology Cslib.Quantum
open scoped BigOperators ENNReal Real Kronecker ComplexOrder MatrixOrder Matrix.Norms.L2Operator

section LogInequalities

/-- Witness showing that the literal inequality `-log(1 + x) ≤ -x + x² / 2` asserted for
`x ∈ (-1/2, ∞)` in `main.tex:393` fails on `(-1/2, 0)` (specifically at `x = -9/20`). -/
theorem neg_log_one_add_half_counterexample :
    ∃ x : ℝ, -1 / 2 < x ∧ -x + x ^ 2 / 2 < -Real.log (1 + x) := by
  refine ⟨-9 / 20, by norm_num, ?_⟩
  let t : ℝ := -(-9 / 20 : ℝ) + (-9 / 20 : ℝ) ^ 2 / 2
  have ht_pos : 0 < 1 - t / 4 := by dsimp only [t]; norm_num
  have h1 : 1 - t / 4 < Real.exp (-(t / 4)) := by
    have h := Real.add_one_lt_exp (show -(t / 4) ≠ 0 by dsimp only [t]; norm_num)
    linarith only [h]
  have hpow : (1 - t / 4) ^ 4 < Real.exp (-t) := by
    have h4 : (1 - t / 4) ^ 4 < (Real.exp (-(t / 4))) ^ 4 :=
      pow_lt_pow_left₀ h1 ht_pos.le (by norm_num)
    have hexp : (Real.exp (-(t / 4))) ^ 4 = Real.exp (-t) := by
      rw [← Real.exp_nat_mul]; congr 1; ring
    rwa [hexp] at h4
  have hnum : (1 + (-9 / 20 : ℝ)) < (1 - t / 4) ^ 4 := by dsimp only [t]; norm_num
  have hlt : 1 + (-9 / 20 : ℝ) < Real.exp (-t) := hnum.trans hpow
  have hlog : Real.log (1 + (-9 / 20 : ℝ)) < -t := by
    have := Real.log_lt_log (by norm_num) hlt
    rwa [Real.log_exp] at this
  dsimp only [t] at hlog
  linarith only [hlog]

/-- Sharp quadratic upper bound on `-log(1 + x)` for `x ≥ -B` (`0 ≤ B < 1`):
`-log(1 + x) ≤ -x + x² / (2 (1 - B))`. -/
theorem neg_log_one_add_le_quad {B x : ℝ} (hB0 : 0 ≤ B) (hB1 : B < 1) (hx : -B ≤ x) :
    -Real.log (1 + x) ≤ -x + (2 * (1 - B))⁻¹ * x ^ 2 := by
  let c : ℝ := (2 * (1 - B))⁻¹
  let f : ℝ → ℝ := fun u ↦ -u + c * u ^ 2 + Real.log (1 + u)
  have hf_deriv : ∀ u : ℝ, -1 < u →
      HasDerivAt f (-1 + 2 * c * u + (1 + u)⁻¹) u := fun u hu ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ -t) (-1) u := (hasDerivAt_id u).neg
    have h2 : HasDerivAt (fun t : ℝ ↦ c * t ^ 2) (c * (2 * u ^ (2 - 1))) u :=
      (hasDerivAt_pow 2 u).const_mul c
    have h2' : HasDerivAt (fun t : ℝ ↦ c * t ^ 2) (2 * c * u) u := by
      convert h2 using 1; ring
    have h3 : HasDerivAt (fun t : ℝ ↦ Real.log (1 + t)) (1 + u)⁻¹ u := by
      have h := ((hasDerivAt_id u).const_add 1).log (by change 1 + u ≠ 0; linarith only [hu])
      simpa only [id_eq, one_div] using h
    exact (h1.add h2').add h3
  have hf_cont : ContinuousOn f (Set.Ici (-B)) := fun u hu ↦
    (hf_deriv u (by have : -B ≤ u := hu; linarith only [this, hB1])).continuousAt.continuousWithinAt
  have hf_deriv_eq : ∀ u : ℝ, -B ≤ u →
      deriv f u = u * (2 * c * (1 + u) - 1) / (1 + u) := fun u hu ↦ by
    have hu1 : 0 < 1 + u := by linarith only [hu, hB1]
    rw [(hf_deriv u (by linarith only [hu1])).deriv]
    field_simp [hu1.ne']
    ring
  have hf0 : f 0 = 0 := by simp [f]
  have hge0 : 0 ≤ f x := by
    rcases le_total x 0 with hx0 | hx0
    · have hanti : AntitoneOn f (Set.Icc (-B) 0) := by
        refine antitoneOn_of_deriv_nonpos (convex_Icc (-B) 0)
          (hf_cont.mono fun u hu ↦ hu.1)
          (fun u hu ↦ (hf_deriv u (by
            have h1 : -B ≤ u := (interior_subset hu).1
            linarith only [h1, hB1])).differentiableAt.differentiableWithinAt)
          fun u hu ↦ ?_
        have hmem : u ∈ Set.Icc (-B) 0 := interior_subset hu
        rw [hf_deriv_eq u hmem.1]
        have hu1 : 0 < 1 + u := by linarith only [hmem.1, hB1]
        have hfac : 0 ≤ 2 * c * (1 + u) - 1 := by
          have h2c : 2 * c * (1 - B) = 1 := by
            dsimp only [c]; field_simp [show 1 - B ≠ 0 by linarith only [hB1]]
          have hc_nn : 0 ≤ c := by dsimp only [c]; positivity
          nlinarith only [h2c, hc_nn, hmem.1]
        exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hmem.2 hfac) hu1.le
      have := hanti ⟨hx, hx0⟩ ⟨by linarith only [hB0], le_rfl⟩ hx0
      linarith only [this, hf0]
    · have hmono : MonotoneOn f (Set.Ici 0) := by
        refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
          (hf_cont.mono fun u hu ↦ by
            change -B ≤ u
            have : 0 ≤ u := hu
            linarith only [this, hB0])
          (fun u hu ↦ (hf_deriv u (by
            have h1 : 0 ≤ u := interior_subset hu
            linarith only [h1])).differentiableAt.differentiableWithinAt)
          fun u hu ↦ ?_
        have hmem : 0 ≤ u := interior_subset hu
        rw [hf_deriv_eq u (by linarith only [hmem, hB0])]
        have hu1 : 0 < 1 + u := by linarith only [hmem]
        have hfac : 0 ≤ 2 * c * (1 + u) - 1 := by
          have h2c : 2 * c * (1 - B) = 1 := by
            dsimp only [c]; field_simp [show 1 - B ≠ 0 by linarith only [hB1]]
          have hc_nn : 0 ≤ c := by dsimp only [c]; positivity
          nlinarith only [h2c, hc_nn, hmem, hB0]
        exact div_nonneg (mul_nonneg hmem hfac) hu1.le
      have := hmono (le_rfl : (0 : ℝ) ∈ Set.Ici 0) hx0 hx0
      linarith only [this, hf0]
  dsimp only [f, c] at hge0
  linarith only [hge0]

end LogInequalities

section ProbeChoiRepresentation

/-- Trace of the product of two positive semidefinite matrices has nonnegative real part. -/
theorem posSemidef_trace_mul_nonneg {n : Type*} [Fintype n]
    {A B : Matrix n n ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    0 ≤ (A * B).trace.re := by
  classical
  let U : Matrix n n ℂ := hA.isHermitian.eigenvectorUnitary
  let D : Matrix n n ℂ := Matrix.diagonal (fun i ↦ (hA.isHermitian.eigenvalues i : ℂ))
  have hspec : A = U * D * Uᴴ := by
    have hs := hA.isHermitian.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at hs
    exact hs
  have htr : (A * B).trace = (D * (Uᴴ * B * U)).trace := by
    rw [hspec, Matrix.mul_assoc U D, Matrix.mul_assoc U, Matrix.trace_mul_comm U]
    simp only [Matrix.mul_assoc]
  have hB' : (Uᴴ * B * U).PosSemidef := hB.conjTranspose_mul_mul_same U
  rw [htr, Matrix.trace, Complex.re_sum]
  refine Finset.sum_nonneg fun i _ ↦ ?_
  simp only [Matrix.diag_apply, Matrix.mul_apply, D, Matrix.diagonal_apply, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero]
  have hdiag : 0 ≤ ((Uᴴ * B * U) i i).re := by
    have hq := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hB').2 (Pi.single i (1 : ℂ))
    have heq : star (Pi.single i (1 : ℂ)) ⬝ᵥ (Uᴴ * B * U).mulVec (Pi.single i (1 : ℂ)) =
        (Uᴴ * B * U) i i := by
      simp [dotProduct, Matrix.mulVec, Pi.single_apply]
    rw [heq] at hq
    exact (Complex.nonneg_iff.mp hq).1
  exact mul_nonneg (hA.eigenvalues_nonneg i) hdiag

/-- For any positive semidefinite matrix `A`, `Tr(A²) ≤ (Tr A)²`. -/
theorem posSemidef_trace_sq_le_sq_trace {n : Type*} [Fintype n]
    {A : Matrix n n ℂ} (hA : A.PosSemidef) :
    (A * A).trace.re ≤ (A.trace.re) ^ 2 := by
  classical
  have h2 : (A * A).trace.re = ∑ i : n, hA.isHermitian.eigenvalues i ^ 2 := by
    rw [← sq, hA.isHermitian.trace_pow_eq_sum_eigenvalues_pow, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ ↦ by simp [← Complex.ofReal_pow]
  have h1 : A.trace.re = ∑ i : n, hA.isHermitian.eigenvalues i := by
    rw [hA.isHermitian.trace_eq_sum_eigenvalues, Complex.re_sum]
    simp
  rw [h2, h1, sq, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [Finset.mul_sum, sq]
  exact Finset.single_le_sum (f := fun j ↦ hA.isHermitian.eigenvalues i *
    hA.isHermitian.eigenvalues j)
    (fun j _ ↦ mul_nonneg (hA.eigenvalues_nonneg i) (hA.eigenvalues_nonneg j)) (Finset.mem_univ i)

/-- **Choi probe matrix** `S(ρ, φ)` associated with an arbitrary ancilla-assisted input state `ρ`
on `ℂ^{d_anc} ⊗ ℂ^{d_in}` and measurement vector `φ` on `ℂ^{d_anc} ⊗ ℂ^{d_out}`. It is PSD for
every ancilla dimension `d_anc : ℕ` and satisfies `⟨φ | (id ⊗ L)(ρ) | φ⟩ = Tr(J_L S)`. -/
def probeChoiMat {d din dout : ℕ}
    (ρ : Matrix (Fin d × Fin din) (Fin d × Fin din) ℂ) (φ : Fin d × Fin dout → ℂ) :
    Matrix (Fin din × Fin dout) (Fin din × Fin dout) ℂ :=
  Matrix.of fun p q ↦
    (din : ℂ) * ∑ u : Fin d, ∑ v : Fin d, star (φ (u, q.2)) * φ (v, p.2) * ρ (u, q.1) (v, p.1)

/-- `probeChoiMat ρ φ` is positive semidefinite whenever `ρ` is positive semidefinite
(for arbitrary ancilla dimension `d : ℕ`). -/
theorem probeChoiMat_posSemidef {d din dout : ℕ}
    {ρ : Matrix (Fin d × Fin din) (Fin d × Fin din) ℂ} (hρ : ρ.PosSemidef)
    (φ : Fin d × Fin dout → ℂ) :
    (probeChoiMat ρ φ).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun w ↦ ?_⟩
  · ext ⟨b, y'⟩ ⟨a, y⟩
    simp only [Matrix.conjTranspose_apply, probeChoiMat, Matrix.of_apply, star_mul', star_sum,
      star_natCast, star_star]
    rw [Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
    have hH := congrFun (congrFun hρ.isHermitian.eq (u, a)) (v, b)
    simp only [Matrix.conjTranspose_apply] at hH
    rw [← hH]; ring
  · let ψ : Fin d × Fin din → ℂ := fun q ↦ ∑ y' : Fin dout, φ (q.1, y') * star (w (q.2, y'))
    have hq : star w ⬝ᵥ (probeChoiMat ρ φ).mulVec w =
        (din : ℂ) * (star ψ ⬝ᵥ ρ.mulVec ψ) := by
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, probeChoiMat, Matrix.of_apply,
        Fintype.sum_prod_type, Finset.mul_sum, Finset.sum_mul, ψ, star_sum, star_mul', star_star]
      have hL : ∑ b : Fin din, ∑ y' : Fin dout, ∑ a : Fin din, ∑ y : Fin dout,
          ∑ u : Fin d, ∑ v : Fin d,
            star (w (b, y')) * ((din : ℂ) *
              (star (φ (u, y)) * φ (v, y') * ρ (u, a) (v, b)) * w (a, y)) =
          ∑ u : Fin d, ∑ a : Fin din, ∑ v : Fin d, ∑ b : Fin din,
            ∑ y : Fin dout, ∑ y' : Fin dout,
              (din : ℂ) * (star (φ (u, y)) * w (a, y) * (ρ (u, a) (v, b) *
                (φ (v, y') * star (w (b, y'))))) := by
        conv_lhs =>
          arg 2; ext b; arg 2; ext y'; arg 2; ext a; arg 2; ext y; arg 2; ext u; arg 2; ext v
          rw [show star (w (b, y')) * ((din : ℂ) *
              (star (φ (u, y)) * φ (v, y') * ρ (u, a) (v, b)) * w (a, y)) =
            (din : ℂ) * (star (φ (u, y)) * w (a, y) * (ρ (u, a) (v, b) *
              (φ (v, y') * star (w (b, y'))))) by ring]
        conv_lhs => arg 2; ext b; arg 2; ext y'; arg 2; ext a; rw [Finset.sum_comm]
        conv_lhs => arg 2; ext b; arg 2; ext y'; rw [Finset.sum_comm]
        conv_lhs => arg 2; ext b; rw [Finset.sum_comm]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        conv_lhs => arg 2; ext b; rw [Finset.sum_comm]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        conv_lhs => arg 2; ext b; arg 2; ext y'; rw [Finset.sum_comm]
        conv_lhs => arg 2; ext b; rw [Finset.sum_comm]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_comm
      have hR : ∑ u : Fin d, ∑ a : Fin din, ∑ v : Fin d, ∑ b : Fin din,
          ∑ y' : Fin dout, ∑ y : Fin dout,
            (din : ℂ) * (star (φ (u, y)) * w (a, y) * (ρ (u, a) (v, b) *
              (φ (v, y') * star (w (b, y'))))) =
          ∑ u : Fin d, ∑ a : Fin din, ∑ v : Fin d, ∑ b : Fin din,
            ∑ y : Fin dout, ∑ y' : Fin dout,
              (din : ℂ) * (star (φ (u, y)) * w (a, y) * (ρ (u, a) (v, b) *
                (φ (v, y') * star (w (b, y'))))) :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      exact hL.trans hR.symm
    rw [hq]
    exact mul_nonneg (Nat.cast_nonneg din) ((Matrix.posSemidef_iff_dotProduct_mulVec.mp hρ).2 ψ)

/-- Fundamental duality identity: for any linear map `L` on matrices (`0 < din`),
`⟨φ | (id ⊗ L)(ρ) | φ⟩ = Tr(choiMatrix L * probeChoiMat ρ φ)`. -/
theorem quadForm_tensorIdMap_eq_trace_probeChoiMat {d din dout : ℕ} (hdin : 0 < din)
    (L : Matrix (Fin din) (Fin din) ℂ →ₗ[ℂ] Matrix (Fin dout) (Fin dout) ℂ)
    (ρ : Matrix (Fin d × Fin din) (Fin d × Fin din) ℂ) (φ : Fin d × Fin dout → ℂ) :
    star φ ⬝ᵥ (tensorIdMap (Fin d) L ρ).mulVec φ =
      (choiMatrix L * probeChoiMat ρ φ).trace := by
  have hdin_ne : (din : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hdin.ne'
  simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Matrix.trace, Matrix.diag_apply,
    Matrix.mul_apply, choiMatrix_apply, probeChoiMat, Matrix.of_apply, tensorIdMap_apply,
    Fintype.sum_prod_type]
  have hR : ∑ a : Fin din, ∑ y : Fin dout, ∑ b : Fin din, ∑ y' : Fin dout,
      ((din : ℂ)⁻¹ * L (Matrix.single a b 1) y y') *
        ((din : ℂ) * ∑ u : Fin d, ∑ v : Fin d,
          star (φ (u, y)) * φ (v, y') * ρ (u, a) (v, b)) =
      ∑ u : Fin d, ∑ y : Fin dout, ∑ v : Fin d, ∑ y' : Fin dout,
        ∑ a : Fin din, ∑ b : Fin din,
          star (φ (u, y)) * (ρ (u, a) (v, b) * L (Matrix.single a b 1) y y' * φ (v, y')) := by
    have hsimp : ∀ a b y y',
        ((din : ℂ)⁻¹ * L (Matrix.single a b 1) y y') *
          ((din : ℂ) * ∑ u : Fin d, ∑ v : Fin d,
            star (φ (u, y)) * φ (v, y') * ρ (u, a) (v, b)) =
        ∑ u : Fin d, ∑ v : Fin d,
          star (φ (u, y)) * (ρ (u, a) (v, b) * L (Matrix.single a b 1) y y' * φ (v, y')) := by
      intro a b y y'
      rw [← mul_assoc, mul_comm ((din : ℂ)⁻¹ * _) (din : ℂ), ← mul_assoc,
        mul_inv_cancel₀ hdin_ne, one_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ ↦ by ring
    simp_rw [hsimp]
    conv_lhs => arg 2; ext a; arg 2; ext y; arg 2; ext b; rw [Finset.sum_comm]
    conv_lhs => arg 2; ext a; arg 2; ext y; rw [Finset.sum_comm]
    conv_lhs => arg 2; ext a; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    conv_lhs => arg 2; ext a; arg 2; ext b; rw [Finset.sum_comm]
    conv_lhs => arg 2; ext a; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    conv_lhs => arg 2; ext a; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
  rw [hR]
  refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y' _ ↦ ?_
  have hdec : Matrix.of (fun i j : Fin din ↦ ρ (u, i) (v, j)) =
      ∑ a : Fin din, ∑ b : Fin din, ρ (u, a) (v, b) • Matrix.single a b (1 : ℂ) := by
    ext i j
    simp [Matrix.sum_apply, Matrix.single_apply, ite_and]
  rw [hdec, map_sum]
  simp_rw [map_sum, map_smul, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    Finset.sum_mul, Finset.mul_sum]

/-- Specialization of `quadForm_tensorIdMap_eq_trace_probeChoiMat` to a channel difference
`N₁ - N₂`. -/
theorem quadForm_channel_sub_eq_trace_probeChoiMat {d din dout : ℕ} (hdin : 0 < din)
    (N₁ N₂ : QuantumChannel din dout)
    (ρ : Matrix (Fin d × Fin din) (Fin d × Fin din) ℂ) (φ : Fin d × Fin dout → ℂ) :
    star φ ⬝ᵥ (tensorIdMap (Fin d) (N₁.toLinearMap - N₂.toLinearMap) ρ).mulVec φ =
      ((choiState N₁ - choiState N₂) * probeChoiMat ρ φ).trace := by
  rw [quadForm_tensorIdMap_eq_trace_probeChoiMat hdin]
  have hchoi : choiMatrix (N₁.toLinearMap - N₂.toLinearMap) =
      choiState N₁ - choiState N₂ := by
    ext ⟨i, y⟩ ⟨j, y'⟩
    simp only [choiMatrix_apply, Matrix.sub_apply, choiState_eq_choiMatrix,
      LinearMap.sub_apply, mul_sub]
  rw [hchoi]

/-- Specialization to the completely depolarizing channel:
`D · ⟨φ | (id ⊗ D_dep)(ρ) | φ⟩ = Tr(probeChoiMat ρ φ)`. -/
theorem quadForm_depolarizing_eq_trace_probeChoiMat {d din dout : ℕ} (hdin : 0 < din)
    (hdout : 0 < dout)
    (ρ : Matrix (Fin d × Fin din) (Fin d × Fin din) ℂ) (φ : Fin d × Fin dout → ℂ) :
    star φ ⬝ᵥ (tensorIdMap (Fin d) (depolarizingChannel din dout hdout).toLinearMap ρ).mulVec φ =
      (((din * dout : ℕ) : ℂ)⁻¹) * (probeChoiMat ρ φ).trace := by
  rw [quadForm_tensorIdMap_eq_trace_probeChoiMat hdin, ← choiState_eq_choiMatrix,
    choiState_depolarizingChannel hdout, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul,
    smul_eq_mul, Nat.cast_mul]

/-- Adjoint identity for partial-trace projection under the Hilbert–Schmidt trace pairing:
`Tr((Tr₂(A) ⊗ (I / dout)) * S) = Tr(A * (Tr₂(S) ⊗ (I / dout)))`. -/
theorem trace_partialTraceRight_kronecker_mul {din dout : ℕ}
    (A S : Matrix (Fin din × Fin dout) (Fin din × Fin dout) ℂ) :
    ((partialTraceRight A ⊗ₖ (((dout : ℂ)⁻¹) • (1 : Matrix (Fin dout) (Fin dout) ℂ))) * S).trace =
      (A * (partialTraceRight S ⊗ₖ
        (((dout : ℂ)⁻¹) • (1 : Matrix (Fin dout) (Fin dout) ℂ)))).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_prod_type,
    kroneckerMap_apply, partialTraceRight_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  have hL : ∑ a : Fin din, ∑ y : Fin dout, ∑ b : Fin din, ∑ y' : Fin dout,
      ((∑ k : Fin dout, A (a, k) (b, k)) * ((dout : ℂ)⁻¹ * if y = y' then 1 else 0)) *
        S (b, y') (a, y) =
      ∑ a : Fin din, ∑ b : Fin din, ∑ k : Fin dout, ∑ y : Fin dout,
        (dout : ℂ)⁻¹ * (A (a, k) (b, k) * S (b, y) (a, y)) := by
    have h1 : ∀ a y b, ∑ y' : Fin dout,
        ((∑ k : Fin dout, A (a, k) (b, k)) * ((dout : ℂ)⁻¹ * if y = y' then 1 else 0)) *
          S (b, y') (a, y) =
        ∑ k : Fin dout, (dout : ℂ)⁻¹ * (A (a, k) (b, k) * S (b, y) (a, y)) := fun a y b ↦ by
      rw [Finset.sum_eq_single y (fun y' _ hy' ↦ by simp [Ne.symm hy']) (by simp)]
      simp only [ite_true, mul_one, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    simp_rw [h1]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_comm
  have hR : ∑ a : Fin din, ∑ k : Fin dout, ∑ b : Fin din, ∑ l : Fin dout,
      A (a, k) (b, l) *
        ((∑ y : Fin dout, S (b, y) (a, y)) * ((dout : ℂ)⁻¹ * if l = k then 1 else 0)) =
      ∑ a : Fin din, ∑ b : Fin din, ∑ k : Fin dout, ∑ y : Fin dout,
        (dout : ℂ)⁻¹ * (A (a, k) (b, k) * S (b, y) (a, y)) := by
    have h1 : ∀ a k b, ∑ l : Fin dout,
        A (a, k) (b, l) *
          ((∑ y : Fin dout, S (b, y) (a, y)) * ((dout : ℂ)⁻¹ * if l = k then 1 else 0)) =
        ∑ y : Fin dout, (dout : ℂ)⁻¹ * (A (a, k) (b, k) * S (b, y) (a, y)) := fun a k b ↦ by
      rw [Finset.sum_eq_single k (fun l _ hlk ↦ by simp [hlk]) (by simp)]
      simp only [ite_true, mul_one, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ ↦ by ring
    simp_rw [h1]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_comm
  rw [hL, hR]

/-- Pointwise bound on `|Re Tr(Δ * S)|` from two-sided Loewner bounds `-c I ≼ Δ ≼ c I` and
`S ≽ 0`. -/
theorem abs_re_trace_mul_le_of_loewner {n : Type*} [Fintype n] [DecidableEq n]
    {Δ S : Matrix n n ℂ} {c : ℝ}
    (hlo : ((c : ℝ) • (1 : Matrix n n ℂ) + Δ).PosSemidef)
    (hhi : ((c : ℝ) • (1 : Matrix n n ℂ) - Δ).PosSemidef)
    (hS : S.PosSemidef) :
    |(Δ * S).trace.re| ≤ c * S.trace.re := by
  have h1 := posSemidef_trace_mul_nonneg hlo hS
  have h2 := posSemidef_trace_mul_nonneg hhi hS
  rw [Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_add, Matrix.trace_smul,
    Complex.add_re] at h1
  rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_sub, Matrix.trace_smul,
    Complex.sub_re] at h2
  have hre : ∀ z : ℂ, (c • z).re = c * z.re := fun z ↦ by simp [Complex.real_smul]
  rw [hre] at h1 h2
  exact abs_le.mpr ⟨by linarith only [h1], by linarith only [h2]⟩

end ProbeChoiRepresentation

section RankOneAndChainRule

/-- **Rank-1 refinement** of an arbitrary `AncillaMeasurementStep`: splits every PSD POVM effect
`M_x` into its spectral rank-1 projectors `λ_{x,k} |φ_{x,k}⟩⟨φ_{x,k}|` (`main.tex:340`). -/
@[expose] noncomputable def AncillaMeasurementStep.refineRankOne {din dout : ℕ}
    (step : AncillaMeasurementStep din dout) : AncillaMeasurementStep din dout where
  ancillaDim := step.ancillaDim
  Outcome := step.Outcome × (Fin step.ancillaDim × Fin dout)
  fintypeOutcome := inferInstance
  inputState := step.inputState
  isDensityMatrix_input := step.isDensityMatrix_input
  povm :=
    { effect := fun ⟨x, k⟩ ↦
        let hM := step.povm.posSemidef x
        (hM.isHermitian.eigenvalues k : ℝ) • pureState (hM.isHermitian.eigenvectorBasis k)
      posSemidef := fun ⟨x, k⟩ ↦
        (isDensityMatrix_pureState
          ((step.povm.posSemidef x).isHermitian.eigenvectorBasis.orthonormal.1 k)).posSemidef.smul
          ((step.povm.posSemidef x).eigenvalues_nonneg k)
      sum_effect := by
        rw [Fintype.sum_prod_type]
        have hspec : ∀ x : step.Outcome,
            ∑ k : Fin step.ancillaDim × Fin dout,
              ((step.povm.posSemidef x).isHermitian.eigenvalues k : ℝ) •
                pureState ((step.povm.posSemidef x).isHermitian.eigenvectorBasis k) =
              step.povm.effect x := fun x ↦ by
          have hH := (step.povm.posSemidef x).isHermitian
          ext p q
          have hs := congrFun (congrFun hH.spectral_theorem p) q
          rw [Unitary.conjStarAlgAut_apply] at hs
          rw [Matrix.sum_apply, hs]
          simp only [Matrix.smul_apply, Matrix.mul_apply, Matrix.diagonal_apply,
            Matrix.star_apply, pureState_apply, Complex.real_smul, mul_ite, mul_zero,
            Finset.sum_ite_eq', Finset.mem_univ, ite_true]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [hH.eigenvectorUnitary_apply p k, hH.eigenvectorUnitary_apply q k]
          simp only [Function.comp_apply, RCLike.ofReal_eq_complex_ofReal]
          ring
        simp_rw [hspec]
        exact step.povm.sum_effect }

/-- Projecting the rank-1 refined outcome onto `Prod.fst` reproduces the original outcome law. -/
theorem AncillaMeasurementStep.outcomePMF_refineRankOne_map_fst {din dout : ℕ}
    (step : AncillaMeasurementStep din dout) (N : QuantumChannel din dout) :
    (step.refineRankOne.outcomePMF N).map Prod.fst = step.outcomePMF N := by
  classical
  refine PMF.ext fun x ↦ ?_
  have hL : ((step.refineRankOne.outcomePMF N).map Prod.fst) x =
      ∑' p : step.Outcome × (Fin step.ancillaDim × Fin dout),
        if x = p.1 then step.refineRankOne.outcomePMF N p else 0 :=
    PMF.map_apply Prod.fst (step.refineRankOne.outcomePMF N) x
  rw [hL]
  have hsum : (∑' p : step.Outcome × (Fin step.ancillaDim × Fin dout),
      if x = p.1 then step.refineRankOne.outcomePMF N p else 0) =
      ∑ k : Fin step.ancillaDim × Fin dout,
        ENNReal.ofReal (step.refineRankOne.povm.densityProb
          (tensorIdMap (Fin step.refineRankOne.ancillaDim) N.toLinearMap
            step.refineRankOne.inputState) (x, k)) := by
    rw [tsum_fintype, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single x (fun y _ hyx ↦ Finset.sum_eq_zero fun k _ ↦ by
      simp [Ne.symm hyx]) (by simp)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [ite_true]
    exact POVM.measureDensity_apply step.refineRankOne.povm
      (tensorIdMap (Fin step.refineRankOne.ancillaDim) N.toLinearMap step.refineRankOne.inputState)
      (N.isDensityMatrix_tensorIdMap step.refineRankOne.isDensityMatrix_input) (x, k)
  rw [hsum, ← ENNReal.ofReal_sum_of_nonneg (fun k _ ↦
    POVM.densityProb_nonneg step.refineRankOne.povm
      (N.isDensityMatrix_tensorIdMap step.refineRankOne.isDensityMatrix_input).posSemidef (x, k)),
    AncillaMeasurementStep.outcomePMF_apply]
  congr 1
  let ρout := tensorIdMap (Fin step.ancillaDim) N.toLinearMap step.inputState
  change ∑ k : Fin step.ancillaDim × Fin dout,
      ((((step.povm.posSemidef x).isHermitian.eigenvalues k : ℝ) •
        pureState ((step.povm.posSemidef x).isHermitian.eigenvectorBasis k)) * ρout).trace.re =
    (step.povm.effect x * ρout).trace.re
  rw [← Complex.re_sum, ← Matrix.trace_sum, ← Finset.sum_mul]
  congr 3
  have hH := (step.povm.posSemidef x).isHermitian
  ext p q
  have hs := congrFun (congrFun hH.spectral_theorem p) q
  rw [Unitary.conjStarAlgAut_apply] at hs
  rw [Matrix.sum_apply, hs]
  simp only [Matrix.smul_apply, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.star_apply,
    pureState_apply, Complex.real_smul, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [hH.eigenvectorUnitary_apply p k, hH.eigenvectorUnitary_apply q k]
  simp only [Function.comp_apply, RCLike.ofReal_eq_complex_ofReal]
  ring

/-- Rank-1 refinement of an entire `NonAdaptiveAncillaAlg`. -/
@[expose] noncomputable def NonAdaptiveAncillaAlg.refineRankOne {din dout : ℕ}
    (alg : NonAdaptiveAncillaAlg din dout) : NonAdaptiveAncillaAlg din dout where
  numMeasurements := alg.numMeasurements
  step t := (alg.step t).refineRankOne
  estimate I := alg.estimate (fun t ↦ (I t).1)

/-- For any rank-1 refined step, the Born probability of `(x, k)` equals
`μ_{x,k} * ⟨φ_{x,k} | (id ⊗ N)(ρ) | φ_{x,k}⟩.re`. -/
theorem AncillaMeasurementStep.densityProb_refineRankOne {din dout : ℕ}
    (step : AncillaMeasurementStep din dout) (N : QuantumChannel din dout)
    (x : step.Outcome) (k : Fin step.ancillaDim × Fin dout) :
    step.refineRankOne.povm.densityProb
        (tensorIdMap (Fin step.ancillaDim) N.toLinearMap step.inputState) (x, k) =
      (step.povm.posSemidef x).isHermitian.eigenvalues k *
        (star ((step.povm.posSemidef x).isHermitian.eigenvectorBasis k).ofLp ⬝ᵥ
          (tensorIdMap (Fin step.ancillaDim) N.toLinearMap step.inputState).mulVec
            ((step.povm.posSemidef x).isHermitian.eigenvectorBasis k).ofLp).re := by
  let hH := (step.povm.posSemidef x).isHermitian
  let φ : Fin step.ancillaDim × Fin dout → ℂ := (hH.eigenvectorBasis k).ofLp
  let ρout := tensorIdMap (Fin step.ancillaDim) N.toLinearMap step.inputState
  change (((hH.eigenvalues k : ℝ) • pureState (hH.eigenvectorBasis k)) * ρout).trace.re = _
  rw [Matrix.smul_mul, Matrix.trace_smul, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero]
  congr 1
  have htr : (pureState (hH.eigenvectorBasis k) * ρout).trace = star φ ⬝ᵥ ρout.mulVec φ := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, pureState_apply,
      dotProduct, Matrix.mulVec, Pi.star_apply, φ, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ by ring
  rw [htr]

/-- Joint distribution of `(X, I)` where `X ~ Unif(Fin M)` and `I ~ alg.transcriptPMF (ch X)`. -/
noncomputable def channelTranscriptJoint {din dout M : ℕ} (hM : 0 < M)
    (ch : Fin M → QuantumChannel din dout) (alg : NonAdaptiveAncillaAlg din dout) :
    PMF (Fin M × (∀ t : Fin alg.numMeasurements, (alg.step t).Outcome)) :=
  let : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
  (Cslib.Probability.PMF.uniformOfFintype (Fin M)).bind fun x ↦
    (alg.transcriptPMF (ch x)).map (x, ·)

/-- Pointwise evaluation of `channelTranscriptJoint`. -/
theorem channelTranscriptJoint_apply {din dout M : ℕ} (hM : 0 < M)
    (ch : Fin M → QuantumChannel din dout) (alg : NonAdaptiveAncillaAlg din dout)
    (x : Fin M) (I : ∀ t : Fin alg.numMeasurements, (alg.step t).Outcome) :
    channelTranscriptJoint hM ch alg (x, I) =
      ((M : ℝ≥0∞)⁻¹) * alg.transcriptPMF (ch x) I := by
  let : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
  simp only [channelTranscriptJoint, PMF.bind_apply, PMF.map_apply,
    Cslib.Probability.PMF.uniformOfFintype_apply, Fintype.card_fin]
  rw [tsum_fintype, Finset.sum_eq_single x (fun x' _ hx' ↦ by
    rw [tsum_fintype]
    exact mul_eq_zero_of_right _ (Finset.sum_eq_zero fun I' _ ↦ by
      simp [Ne.symm hx'])) (by simp)]
  congr 1
  rw [tsum_fintype, Finset.sum_eq_single I (fun I' _ hI' ↦ by simp [Ne.symm hI']) (by simp)]
  simp

/-- First marginal of `channelTranscriptJoint` is uniform on `Fin M`. -/
theorem channelTranscriptJoint_map_fst {din dout M : ℕ} (hM : 0 < M)
    (ch : Fin M → QuantumChannel din dout) (alg : NonAdaptiveAncillaAlg din dout) :
    (channelTranscriptJoint hM ch alg).map Prod.fst =
      @Cslib.Probability.PMF.uniformOfFintype (Fin M) _ ⟨⟨0, hM⟩⟩ := by
  let : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
  simp only [channelTranscriptJoint, PMF.map_bind, PMF.map_comp, Function.comp_def]
  have hconst : ∀ a : Fin M,
      (alg.transcriptPMF (ch a)).map (fun _ ↦ a) = PMF.pure a := fun a ↦ by
    refine PMF.ext fun b ↦ ?_
    simp only [PMF.map_apply, PMF.pure_apply]
    by_cases hba : b = a
    · subst hba
      simp only [ite_true]
      exact (alg.transcriptPMF (ch b)).tsum_coe
    · simp [hba]
  simp_rw [hconst, PMF.bind_pure]

/-- Data processing inequality: refining every step of `alg` to rank-1 POVMs can only increase
the mutual information `I(X : I_1, ..., I_N)`. -/
theorem mutualInfoNats_le_refineRankOne {din dout M : ℕ} (hM : 0 < M)
    (ch : Fin M → QuantumChannel din dout) (alg : NonAdaptiveAncillaAlg din dout) :
    mutualInfoNats (channelTranscriptJoint hM ch alg) ≤
      mutualInfoNats (channelTranscriptJoint hM ch alg.refineRankOne) := by
  let g : (∀ t : Fin alg.numMeasurements, ((alg.step t).refineRankOne).Outcome) →
      (∀ t : Fin alg.numMeasurements, (alg.step t).Outcome) :=
    fun I t ↦ (I t).1
  have hmap : (channelTranscriptJoint hM ch alg.refineRankOne).map (fun z ↦ (z.1, g z.2)) =
      channelTranscriptJoint hM ch alg := by
    let : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
    dsimp only [channelTranscriptJoint]
    simp only [PMF.map_bind, PMF.map_comp, Function.comp_def]
    congr 1; funext y
    let p : PMF (∀ t : Fin alg.numMeasurements, ((alg.step t).refineRankOne).Outcome) :=
      alg.refineRankOne.transcriptPMF (ch y)
    have hpi : p.map g = alg.transcriptPMF (ch y) := by
      have hpi_eq : p = Cslib.Probability.PMF.pi
          (fun t : Fin alg.numMeasurements ↦ (alg.step t).refineRankOne.outcomePMF (ch y)) :=
        PMF.ext fun I ↦
          (alg.refineRankOne.transcriptPMF_apply (ch y) I).trans
            (Cslib.Probability.PMF.pi_apply
              (fun t : Fin alg.numMeasurements ↦
                (alg.step t).refineRankOne.outcomePMF (ch y)) I).symm
      rw [hpi_eq]
      refine (Cslib.Probability.PMF.pi_map
        (fun t : Fin alg.numMeasurements ↦ (alg.step t).refineRankOne.outcomePMF (ch y))
        (fun (_ : Fin alg.numMeasurements) p ↦ p.1)).symm.trans ?_
      refine PMF.ext fun I ↦ ?_
      rw [NonAdaptiveAncillaAlg.transcriptPMF_apply, Cslib.Probability.PMF.pi_apply]
      refine Finset.prod_congr rfl fun t _ ↦ ?_
      exact congrArg (fun q : PMF (alg.step t).Outcome ↦ q (I t))
        ((alg.step t).outcomePMF_refineRankOne_map_fst (ch y))
    change p.map ((fun K ↦ (y, K)) ∘ g) = (alg.transcriptPMF (ch y)).map (fun K ↦ (y, K))
    rw [← PMF.map_comp, hpi]
  have hdpi := mutualInfoNats_comp_right_le (channelTranscriptJoint hM ch alg.refineRankOne)
    Prod.fst Prod.snd g
  have hid : (channelTranscriptJoint hM ch alg.refineRankOne).map (fun z ↦ (z.1, z.2)) =
      channelTranscriptJoint hM ch alg.refineRankOne := PMF.map_id _
  rwa [hmap, hid] at hdpi

/-- Joint law of `(I_{< t}, X, I_t)` at step `t : Fin alg.numMeasurements` (where `I_{< t}` is the
prefix of outcomes at indices `j : Fin t.1`). -/
noncomputable def stepCondJoint {din dout M : ℕ} (hM : 0 < M)
    (ch : Fin M → QuantumChannel din dout) (alg : NonAdaptiveAncillaAlg din dout)
    (t : Fin alg.numMeasurements) :
    PMF ((∀ j : Fin t.1, (alg.step ⟨j.1, lt_trans j.2 t.2⟩).Outcome) ×
      Fin M × (alg.step t).Outcome) :=
  (channelTranscriptJoint hM ch alg).map fun z ↦
    ((fun j : Fin t.1 ↦ z.2 ⟨j.1, lt_trans j.2 t.2⟩), z.1, z.2 t)

/-- **Mutual information chain rule** (`main.tex:338`):
`I(X : I_1, ..., I_N) = ∑_{t=1}^N I(X : I_t | I_{< t})`. -/
theorem mutualInfoNats_channelTranscriptJoint_eq_sum_cond {din dout M : ℕ} (hM : 0 < M)
    (ch : Fin M → QuantumChannel din dout) (alg : NonAdaptiveAncillaAlg din dout) :
    mutualInfoNats (channelTranscriptJoint hM ch alg) =
      ∑ t : Fin alg.numMeasurements, condMutualInfoNats (stepCondJoint hM ch alg t) := by
  let ν := channelTranscriptJoint hM ch alg
  let pref : (k : ℕ) → (hk : k ≤ alg.numMeasurements) →
      (Fin M × (∀ t : Fin alg.numMeasurements, (alg.step t).Outcome)) →
      (∀ j : Fin k, (alg.step ⟨j.1, lt_of_lt_of_le j.2 hk⟩).Outcome) :=
    fun k hk z j ↦ z.2 ⟨j.1, lt_of_lt_of_le j.2 hk⟩
  have hstep : ∀ (k : ℕ) (hk : k + 1 ≤ alg.numMeasurements),
      mutualInfoNats (ν.map fun z ↦ (z.1, pref (k + 1) hk z)) =
        mutualInfoNats (ν.map fun z ↦ (z.1, pref k (Nat.le_of_succ_le hk) z)) +
          condMutualInfoNats (stepCondJoint hM ch alg ⟨k, hk⟩) := fun k hk ↦ by
    rw [mutualInfoNats_map_eq_entropy, mutualInfoNats_map_eq_entropy, stepCondJoint,
      condMutualInfoNats_map_eq_entropy, ← add_mul]
    congr 1
    let e : (∀ j : Fin k, (alg.step ⟨j.1, lt_of_lt_of_le j.2 (Nat.le_of_succ_le hk)⟩).Outcome) ×
        (alg.step ⟨k, hk⟩).Outcome →
        (∀ j : Fin (k + 1), (alg.step ⟨j.1, lt_of_lt_of_le j.2 hk⟩).Outcome) :=
      fun p j ↦ if hjk : j.1 < k then p.1 ⟨j.1, hjk⟩ else
        cast (congrArg (fun m ↦ (alg.step m).Outcome)
          (Fin.ext (show k = j.1 by have := j.2; omega))) p.2
    have he_inj : Function.Injective e := by
      intro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h
      have ha : a₁ = a₂ := funext fun j ↦ by
        have := congrFun h ⟨j.1, Nat.lt_succ_of_lt j.2⟩
        simpa [e, j.2] using this
      have hb : b₁ = b₂ := by
        have hcast : ∀ {α β : Type} (hc : α = β) {x y : α}, cast hc x = cast hc y → x = y := by
          rintro α _ rfl x y hxy; exact hxy
        have := congrFun h ⟨k, Nat.lt_succ_self k⟩
        simp only [e, lt_irrefl, dite_false] at this
        exact hcast _ this
      exact Prod.ext ha hb
    have hcomp : ∀ z ∈ ν.support,
        pref (k + 1) hk z = e (pref k (Nat.le_of_succ_le hk) z, z.2 ⟨k, hk⟩) := fun z _ ↦ by
      have hcast_eq : ∀ {a b : Fin alg.numMeasurements} (hab : a = b)
          (f : ∀ t, (alg.step t).Outcome),
          cast (congrArg (fun m ↦ (alg.step m).Outcome) hab) (f a) = f b := by
        rintro a _ rfl f; rfl
      funext j
      by_cases hjk : j.1 < k
      · simp [e, hjk, pref]
      · simp only [e, hjk, dite_false, pref]
        exact (hcast_eq (Fin.ext (show k = j.1 by have := j.2; omega)) z.2).symm
    have hE1 : Cslib.Probability.PMF.entropy (ν.map (pref (k + 1) hk)) =
        Cslib.Probability.PMF.entropy
          (ν.map fun z ↦ (pref k (Nat.le_of_succ_le hk) z, z.2 ⟨k, hk⟩)) :=
      Cslib.Probability.PMF.entropy_map_eq_of_comp ν he_inj hcomp
    have hE2 : Cslib.Probability.PMF.entropy (ν.map fun z ↦ (z.1, pref (k + 1) hk z)) =
        Cslib.Probability.PMF.entropy
          (ν.map fun z ↦ (pref k (Nat.le_of_succ_le hk) z, z.1, z.2 ⟨k, hk⟩)) :=
      Cslib.Probability.PMF.entropy_map_eq_of_comp ν
        (e := fun t ↦ (t.2.1, e (t.1, t.2.2)))
        (fun ⟨p₁, x₁, b₁⟩ ⟨p₂, x₂, b₂⟩ h ↦ by
          simp only [Prod.mk.injEq] at h
          have hp := Prod.mk.inj (he_inj h.2)
          exact Prod.ext hp.1 (Prod.ext h.1 hp.2))
        (fun z hz ↦ by simp only [Prod.mk.injEq, true_and]; exact hcomp z hz)
    have hE3 : Cslib.Probability.PMF.entropy
          (ν.map fun z ↦ (z.1, pref k (Nat.le_of_succ_le hk) z)) =
        Cslib.Probability.PMF.entropy
          (ν.map fun z ↦ (pref k (Nat.le_of_succ_le hk) z, z.1)) :=
      Cslib.Probability.PMF.entropy_map_eq_of_comp ν
        (e := Prod.swap) Prod.swap_injective (fun _ _ ↦ rfl)
    rw [hE1, hE2, hE3]
    change Cslib.Probability.PMF.entropy (ν.map Prod.fst) +
        Cslib.Probability.PMF.entropy
          (ν.map fun z ↦ (pref k (Nat.le_of_succ_le hk) z, z.2 ⟨k, hk⟩)) -
        Cslib.Probability.PMF.entropy
          (ν.map fun z ↦ (pref k (Nat.le_of_succ_le hk) z, z.1, z.2 ⟨k, hk⟩)) =
      Cslib.Probability.PMF.entropy (ν.map Prod.fst) +
        Cslib.Probability.PMF.entropy (ν.map (pref k (Nat.le_of_succ_le hk))) -
        Cslib.Probability.PMF.entropy (ν.map fun z ↦ (pref k (Nat.le_of_succ_le hk) z, z.1)) +
      (Cslib.Probability.PMF.entropy (ν.map fun z ↦ (pref k (Nat.le_of_succ_le hk) z, z.1)) +
        Cslib.Probability.PMF.entropy
          (ν.map fun z ↦ (pref k (Nat.le_of_succ_le hk) z, z.2 ⟨k, hk⟩)) -
        Cslib.Probability.PMF.entropy
          (ν.map fun z ↦ (pref k (Nat.le_of_succ_le hk) z, z.1, z.2 ⟨k, hk⟩)) -
        Cslib.Probability.PMF.entropy (ν.map (pref k (Nat.le_of_succ_le hk))))
    ring
  have hind : ∀ (k : ℕ) (hk : k ≤ alg.numMeasurements),
      mutualInfoNats (ν.map fun z ↦ (z.1, pref k hk z)) =
        ∑ j : Fin k, condMutualInfoNats (stepCondJoint hM ch alg ⟨j.1, lt_of_lt_of_le j.2 hk⟩) := by
    intro k
    induction k with
    | zero =>
      intro hk
      simp only [Finset.univ_eq_empty, Finset.sum_empty]
      refine mutualInfoNats_eq_zero_of_subsingleton_snd _ ?_
      intro a _ b _; exact funext fun j ↦ j.elim0
    | succ k ih =>
      intro hk
      rw [hstep k hk, ih (Nat.le_of_succ_le hk), Fin.sum_univ_castSucc]
      rfl
  have hfull := hind alg.numMeasurements le_rfl
  have hid : (ν.map fun z ↦ (z.1, pref alg.numMeasurements le_rfl z)) = ν := by
    have hfun : (fun z ↦ (z.1, pref alg.numMeasurements le_rfl z)) = id := by
      funext ⟨x, I⟩; rfl
    rw [hfun, PMF.map_id]
  rwa [hid] at hfull

end RankOneAndChainRule

section Lemma23CondMutualInfo

/-- **Abstract conditional mutual information chi-square bound** (`Lemma 2.4`, `main.tex:343-349`):
given a finite prior `X ~ Unif(Fin M)` and conditionally independent step outcome `I_t` given `X`
with probabilities `q(x, i) = lam i * (1 + Phi x i)` where `∑ i, lam i * Phi x i = 0`,
`0 ≤ lam i`, and `|Phi x i| ≤ B < 1`, we have
`I(X : I_t | I_{< t}) ≤ (2 + (1 + B) / (2 * (1 - B))) * (1 / M) * ∑ x, ∑ i, lam i * (Phi x i)²`. -/
theorem condMutualInfoNats_le_chiSq {M : ℕ} (hM : 0 < M)
    {C B_out : Type*} [Finite C] [Fintype B_out]
    (pPrev : Fin M → PMF C) (qStep : Fin M → PMF B_out)
    (lam : B_out → ℝ) (Phi : Fin M → B_out → ℝ) {B : ℝ}
    (hB0 : 0 ≤ B) (hB1 : B < 1)
    (hlam_nn : ∀ i, 0 ≤ lam i)
    (hPhi_bdd : ∀ x i, |Phi x i| ≤ B)
    (hPhi_zero : ∀ x, ∑ i : B_out, lam i * Phi x i = 0)
    (hq_eq : ∀ x i, (qStep x i).toReal = lam i * (1 + Phi x i)) :
    let : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
    let joint : PMF (C × Fin M × B_out) :=
      (Cslib.Probability.PMF.uniformOfFintype (Fin M)).bind fun x ↦
        (pPrev x).bind fun c ↦ (qStep x).map fun b ↦ (c, x, b)
    condMutualInfoNats joint ≤
      (2 + (1 + B) / (2 * (1 - B))) *
        ((M : ℝ)⁻¹ * ∑ x : Fin M, ∑ i : B_out, lam i * (Phi x i) ^ 2) := by
  intro _ joint
  have : Fintype C := Fintype.ofFinite C
  classical
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  -- Real-valued probability tables
  let P : C → Fin M → B_out → ℝ := fun c x i ↦ (joint (c, x, i)).toReal
  let Pcx : C → Fin M → ℝ := fun c x ↦ ((joint.map (Prod.map id Prod.fst)) (c, x)).toReal
  let Pci : C → B_out → ℝ := fun c i ↦ ((joint.map (Prod.map id Prod.snd)) (c, i)).toReal
  let Pc : C → ℝ := fun c ↦ ((joint.map Prod.fst) c).toReal
  have hP_eq : ∀ c x i, P c x i = (M : ℝ)⁻¹ * (pPrev x c).toReal * (qStep x i).toReal := by
    intro c x i
    have hval : joint (c, x, i) =
        ((M : ℝ≥0∞)⁻¹) * pPrev x c * qStep x i := by
      simp only [joint, PMF.bind_apply, PMF.map_apply,
        Cslib.Probability.PMF.uniformOfFintype_apply, Fintype.card_fin]
      rw [tsum_fintype, Finset.sum_eq_single x (fun y _ hyx ↦ by
        rw [tsum_fintype]
        refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun a _ ↦ ?_)
        rw [tsum_fintype]
        exact mul_eq_zero_of_right _
          (Finset.sum_eq_zero fun b _ ↦ by simp [Ne.symm hyx])) (by simp)]
      rw [tsum_fintype, Finset.sum_eq_single c (fun c' _ hc' ↦ by
        rw [tsum_fintype]
        exact mul_eq_zero_of_right _
          (Finset.sum_eq_zero fun b _ ↦ by simp [Ne.symm hc'])) (by simp)]
      rw [tsum_fintype, Finset.sum_eq_single i (fun b _ hbi ↦ by simp [Ne.symm hbi]) (by simp)]
      simp [mul_assoc]
    simp only [P, hval, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast]
  have hPcx_eq : ∀ c x, Pcx c x = (M : ℝ)⁻¹ * (pPrev x c).toReal := fun c x ↦ by
    have hsum : Pcx c x = ∑ i : B_out, P c x i := by
      simp only [Pcx, P, PMF.map_apply, tsum_fintype, Fintype.sum_prod_type]
      rw [Finset.sum_eq_single c (fun c' _ hc' ↦ Finset.sum_eq_zero fun y _ ↦
        Finset.sum_eq_zero fun b _ ↦ by simp [Ne.symm hc']) (by simp)]
      rw [Finset.sum_eq_single x (fun y _ hyx ↦ Finset.sum_eq_zero fun b _ ↦ by
        simp [Ne.symm hyx]) (by simp)]
      simp only [Prod.map_apply, id_eq, ite_true]
      exact ENNReal.toReal_sum (fun b _ ↦ PMF.apply_ne_top _ _)
    rw [hsum]
    simp_rw [hP_eq, ← Finset.mul_sum]
    have hq1 : ∑ i : B_out, (qStep x i).toReal = 1 := by
      have hts := (qStep x).tsum_coe
      rw [tsum_fintype] at hts
      rw [← ENNReal.toReal_sum (fun i _ ↦ PMF.apply_ne_top _ _), hts, ENNReal.toReal_one]
    rw [hq1, mul_one]
  have hPci_eq : ∀ c i, Pci c i = ∑ x : Fin M, P c x i := fun c i ↦ by
    simp only [Pci, P, PMF.map_apply, tsum_fintype, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single c (fun c' _ hc' ↦ Finset.sum_eq_zero fun y _ ↦
      Finset.sum_eq_zero fun b _ ↦ by simp [Ne.symm hc']) (by simp)]
    rw [ENNReal.toReal_sum (fun y _ ↦
      ENNReal.sum_ne_top.mpr fun b _ ↦ by split_ifs <;> simp [PMF.apply_ne_top])]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [Finset.sum_eq_single i (fun b _ hbi ↦ by simp [Ne.symm hbi]) (by simp)]
    simp
  have hPc_eq : ∀ c, Pc c = ∑ x : Fin M, Pcx c x := fun c ↦ by
    have h1 : Pc c = ∑ x : Fin M, ∑ i : B_out, P c x i := by
      simp only [Pc, P, PMF.map_apply, tsum_fintype, Fintype.sum_prod_type]
      rw [Finset.sum_eq_single c (fun c' _ hc' ↦ Finset.sum_eq_zero fun y _ ↦
        Finset.sum_eq_zero fun b _ ↦ by simp [Ne.symm hc']) (by simp)]
      rw [ENNReal.toReal_sum (fun y _ ↦
        ENNReal.sum_ne_top.mpr fun b _ ↦ by simp [PMF.apply_ne_top])]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [ENNReal.toReal_sum (fun b _ ↦ by simp [PMF.apply_ne_top])]
      refine Finset.sum_congr rfl fun b _ ↦ by simp
    rw [h1]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [hPcx_eq]
    simp_rw [hP_eq, ← Finset.mul_sum]
    have hq1 : ∑ i : B_out, (qStep x i).toReal = 1 := by
      have hts := (qStep x).tsum_coe
      rw [tsum_fintype] at hts
      rw [← ENNReal.toReal_sum (fun i _ ↦ PMF.apply_ne_top _ _), hts, ENNReal.toReal_one]
    rw [hq1, mul_one]
  have hPcx_sum_c : ∀ x, ∑ c : C, Pcx c x = (M : ℝ)⁻¹ := fun x ↦ by
    simp_rw [hPcx_eq, ← Finset.mul_sum]
    have hp1 : ∑ c : C, (pPrev x c).toReal = 1 := by
      have hts := (pPrev x).tsum_coe
      rw [tsum_fintype] at hts
      rw [← ENNReal.toReal_sum (fun c _ ↦ PMF.apply_ne_top _ _), hts, ENNReal.toReal_one]
    rw [hp1, mul_one]
  have hPcx_nn : ∀ c x, 0 ≤ Pcx c x := fun _ _ ↦ ENNReal.toReal_nonneg
  have hPc_nn : ∀ c, 0 ≤ Pc c := fun _ ↦ ENNReal.toReal_nonneg
  -- Rewrite `condMutualInfoNats joint` as a finite sum of `P c x i * log(...)`
  have hCMI_sum : condMutualInfoNats joint =
      ∑ c : C, ∑ x : Fin M, ∑ i : B_out,
        P c x i * (Real.log (P c x i) + Real.log (Pc c) -
          Real.log (Pcx c x) - Real.log (Pci c i)) := by
    have hid_j : joint = joint.map (fun ω ↦ (ω.1, ω.2.1, ω.2.2)) := (PMF.map_id _).symm
    conv_lhs => rw [hid_j, condMutualInfoNats_map_eq_entropy]
    rw [← hid_j, Cslib.Probability.PMF.entropy_eq_sum, Cslib.Probability.PMF.entropy_eq_sum,
      Cslib.Probability.PMF.entropy_eq_sum, Cslib.Probability.PMF.entropy_eq_sum]
    have hdiv : ∀ a b c d : ℝ,
        (a / Real.log 2 + b / Real.log 2 - c / Real.log 2 - d / Real.log 2) * Real.log 2 =
        a + b - c - d := fun a b c d ↦ by field_simp [hlog2_pos.ne']
    rw [hdiv]
    simp only [Real.negMulLog, Fintype.sum_prod_type]
    have hS1 : ∑ c : C, ∑ x : Fin M, -Pcx c x * Real.log (Pcx c x) =
        ∑ c : C, ∑ x : Fin M, ∑ i : B_out, P c x i * (-Real.log (Pcx c x)) := by
      refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun x _ ↦ ?_
      rw [← Finset.sum_mul]
      have hs : ∑ i : B_out, P c x i = Pcx c x := by
        rw [hPcx_eq]; simp_rw [hP_eq, ← Finset.mul_sum]
        have hq1 : ∑ i : B_out, (qStep x i).toReal = 1 := by
          have hts := (qStep x).tsum_coe
          rw [tsum_fintype] at hts
          rw [← ENNReal.toReal_sum (fun i _ ↦ PMF.apply_ne_top _ _), hts, ENNReal.toReal_one]
        rw [hq1, mul_one]
      rw [hs]; ring
    have hS2 : ∑ c : C, ∑ i : B_out, -Pci c i * Real.log (Pci c i) =
        ∑ c : C, ∑ x : Fin M, ∑ i : B_out, P c x i * (-Real.log (Pci c i)) := by
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_mul, ← hPci_eq]; ring
    have hS3 : ∑ c : C, ∑ x : Fin M, ∑ i : B_out, -P c x i * Real.log (P c x i) =
        -(∑ c : C, ∑ x : Fin M, ∑ i : B_out, P c x i * Real.log (P c x i)) := by
      simp only [neg_mul, Finset.sum_neg_distrib]
    have hS4 : ∑ c : C, -Pc c * Real.log (Pc c) =
        -(∑ c : C, ∑ x : Fin M, ∑ i : B_out, P c x i * Real.log (Pc c)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      have hs : ∑ x : Fin M, ∑ i : B_out, P c x i = Pc c := by
        rw [hPc_eq]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [hPcx_eq]; simp_rw [hP_eq, ← Finset.mul_sum]
        have hq1 : ∑ i : B_out, (qStep x i).toReal = 1 := by
          have hts := (qStep x).tsum_coe
          rw [tsum_fintype] at hts
          rw [← ENNReal.toReal_sum (fun i _ ↦ PMF.apply_ne_top _ _), hts, ENNReal.toReal_one]
        rw [hq1, mul_one]
      have hpull : ∑ x : Fin M, ∑ i : B_out, P c x i * Real.log (Pc c) =
          (∑ x : Fin M, ∑ i : B_out, P c x i) * Real.log (Pc c) := by
        simp_rw [← Finset.sum_mul]
      rw [hpull, hs]; ring
    change (∑ c : C, ∑ x : Fin M, -Pcx c x * Real.log (Pcx c x)) +
        (∑ c : C, ∑ i : B_out, -Pci c i * Real.log (Pci c i)) -
        (∑ c : C, ∑ x : Fin M, ∑ i : B_out, -P c x i * Real.log (P c x i)) -
        (∑ c : C, -Pc c * Real.log (Pc c)) = _
    rw [hS1, hS2, hS3, hS4]
    simp only [sub_neg_eq_add, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun x _ ↦
      Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hCMI_sum]
  -- Pointwise Jensen + quadratic log bound for each fixed `c : C`
  let cquad : ℝ := (2 * (1 - B))⁻¹
  have hterm_c : ∀ c : C,
      (∑ x : Fin M, ∑ i : B_out,
        P c x i * (Real.log (P c x i) + Real.log (Pc c) -
          Real.log (Pcx c x) - Real.log (Pci c i))) ≤
      (2 + (1 + B) / (2 * (1 - B))) *
        ∑ x : Fin M, Pcx c x * ∑ i : B_out, lam i * (Phi x i) ^ 2 := fun c ↦ by
    rcases eq_or_lt_of_le (hPc_nn c) with hPc0 | hPc_pos
    · have hPcx0 : ∀ x, Pcx c x = 0 := fun x ↦ by
        have hle : Pcx c x ≤ Pc c := by
          rw [hPc_eq]; exact Finset.single_le_sum (fun y _ ↦ hPcx_nn c y) (Finset.mem_univ x)
        linarith only [hle, hPc0, hPcx_nn c x]
      have hP0 : ∀ x i, P c x i = 0 := fun x i ↦ by
        rw [hP_eq, ← hPcx_eq, hPcx0 x, zero_mul]
      simp [hP0, hPcx0]
    · let w : Fin M → ℝ := fun y ↦ Pcx c y / Pc c
      have hw_nn : ∀ y, 0 ≤ w y := fun y ↦ div_nonneg (hPcx_nn c y) hPc_pos.le
      have hw_sum : ∑ y : Fin M, w y = 1 := by
        simp only [w, ← Finset.sum_div, ← hPc_eq, div_self hPc_pos.ne']
      have hstep1 : ∀ x i,
          P c x i * (Real.log (P c x i) + Real.log (Pc c) -
            Real.log (Pcx c x) - Real.log (Pci c i)) ≤
          Pcx c x * (lam i * (1 + Phi x i)) *
            (Phi x i + ∑ y : Fin M, w y * (-Phi y i + cquad * (Phi y i) ^ 2)) := fun x i ↦ by
        have hP_fac : P c x i = Pcx c x * (lam i * (1 + Phi x i)) := by
          rw [hP_eq, hPcx_eq, hq_eq]
        have h1Phi_pos : ∀ y, 0 < 1 + Phi y i := fun y ↦ by
          have := (abs_le.mp (hPhi_bdd y i)).1; linarith only [this, hB1]
        rcases eq_or_lt_of_le (show 0 ≤ P c x i from ENNReal.toReal_nonneg) with hP0 | hPpos
        · rw [← hP0, zero_mul]
          rw [hP_fac] at hP0
          rw [← hP0, zero_mul]
        · have hPcx_pos : 0 < Pcx c x := by
            by_contra h
            have h0 : Pcx c x = 0 := le_antisymm (not_lt.mp h) (hPcx_nn c x)
            rw [hP_fac, h0, zero_mul] at hPpos; linarith only [hPpos]
          have hlam_pos : 0 < lam i := by
            by_contra h
            have h0 : lam i = 0 := le_antisymm (not_lt.mp h) (hlam_nn i)
            rw [hP_fac, h0, zero_mul, mul_zero] at hPpos; linarith only [hPpos]
          have hPci_eq' : Pci c i = lam i * Pc c * ∑ y : Fin M, w y * (1 + Phi y i) := by
            rw [hPci_eq, Finset.mul_sum]
            refine Finset.sum_congr rfl fun y _ ↦ ?_
            rw [hP_eq, ← hPcx_eq, hq_eq]
            dsimp only [w]
            field_simp [hPc_pos.ne']
          have havg_pos : 0 < ∑ y : Fin M, w y * (1 + Phi y i) := by
            have hge : 1 - B ≤ ∑ y : Fin M, w y * (1 + Phi y i) := by
              calc 1 - B = (∑ y : Fin M, w y) * (1 - B) := by rw [hw_sum, one_mul]
                _ = ∑ y : Fin M, w y * (1 - B) := Finset.sum_mul _ _ _
                _ ≤ ∑ y : Fin M, w y * (1 + Phi y i) := Finset.sum_le_sum fun y _ ↦
                    mul_le_mul_of_nonneg_left (by linarith only [(abs_le.mp (hPhi_bdd y i)).1])
                      (hw_nn y)
            linarith only [hge, hB1]
          have hlog_eq : Real.log (P c x i) + Real.log (Pc c) -
              Real.log (Pcx c x) - Real.log (Pci c i) =
              Real.log (1 + Phi x i) - Real.log (∑ y : Fin M, w y * (1 + Phi y i)) := by
            rw [hP_fac, hPci_eq',
              Real.log_mul hPcx_pos.ne' (mul_pos hlam_pos (h1Phi_pos x)).ne',
              Real.log_mul hlam_pos.ne' (h1Phi_pos x).ne',
              Real.log_mul (mul_pos hlam_pos hPc_pos).ne' havg_pos.ne',
              Real.log_mul hlam_pos.ne' hPc_pos.ne']
            ring
          rw [hlog_eq, ← hP_fac]
          refine mul_le_mul_of_nonneg_left ?_ hPpos.le
          have hjensen : ∑ y : Fin M, w y * Real.log (1 + Phi y i) ≤
              Real.log (∑ y : Fin M, w y * (1 + Phi y i)) := by
            have h := strictConcaveOn_log_Ioi.concaveOn.le_map_sum
              (t := (univ : Finset (Fin M))) (w := w) (p := fun y ↦ 1 + Phi y i)
              (fun y _ ↦ hw_nn y) hw_sum (fun y _ ↦ h1Phi_pos y)
            simpa only [smul_eq_mul] using h
          have hlog1 : Real.log (1 + Phi x i) ≤ Phi x i := by
            have := Real.log_le_sub_one_of_pos (h1Phi_pos x); linarith only [this]
          have hlog2 : -∑ y : Fin M, w y * Real.log (1 + Phi y i) ≤
              ∑ y : Fin M, w y * (-Phi y i + cquad * (Phi y i) ^ 2) := by
            rw [← Finset.sum_neg_distrib]
            refine Finset.sum_le_sum fun y _ ↦ ?_
            rw [← mul_neg]
            refine mul_le_mul_of_nonneg_left ?_ (hw_nn y)
            exact neg_log_one_add_le_quad hB0 hB1 (abs_le.mp (hPhi_bdd y i)).1
          linarith only [hjensen, hlog1, hlog2]
      refine (Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum fun i _ ↦ hstep1 x i).trans ?_
      -- Split into term 1 (`Phi x i`) and term 2 (`∑ y, w y * (-Phi y i + cquad * (Phi y i)²)`)
      have hsplit : ∀ x i,
          Pcx c x * (lam i * (1 + Phi x i)) *
            (Phi x i + ∑ y : Fin M, w y * (-Phi y i + cquad * (Phi y i) ^ 2)) =
          Pcx c x * (lam i * (1 + Phi x i) * Phi x i) +
          ∑ y : Fin M, Pcx c x * w y *
            (lam i * (1 + Phi x i) * (-Phi y i + cquad * (Phi y i) ^ 2)) := fun x i ↦ by
        rw [mul_add, Finset.mul_sum]
        congr 1
        · ring
        · refine Finset.sum_congr rfl fun y _ ↦ by ring
      simp_rw [hsplit, Finset.sum_add_distrib]
      -- Term 1: simplify using `hPhi_zero`
      have hT1 : ∑ x : Fin M, ∑ i : B_out, Pcx c x * (lam i * (1 + Phi x i) * Phi x i) =
          ∑ x : Fin M, Pcx c x * ∑ i : B_out, lam i * (Phi x i) ^ 2 := by
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [← Finset.mul_sum]
        congr 1
        have hrew : ∀ i, lam i * (1 + Phi x i) * Phi x i =
            lam i * Phi x i + lam i * (Phi x i) ^ 2 :=
          fun i ↦ by ring
        simp_rw [hrew, Finset.sum_add_distrib, hPhi_zero x, zero_add]
      -- Term 2: upper bound each `(x, y)` sum over `i`
      have hT2_xy : ∀ x y : Fin M,
          ∑ i : B_out, lam i * (1 + Phi x i) * (-Phi y i + cquad * (Phi y i) ^ 2) ≤
          (1 / 2 : ℝ) * (∑ i : B_out, lam i * (Phi x i) ^ 2) +
          (1 / 2 + cquad * (1 + B)) * (∑ i : B_out, lam i * (Phi y i) ^ 2) := fun x y ↦ by
        have hrew : ∀ i, lam i * (1 + Phi x i) * (-Phi y i + cquad * (Phi y i) ^ 2) =
            -(lam i * Phi y i) +
              lam i * (-Phi x i * Phi y i + cquad * (1 + Phi x i) * (Phi y i) ^ 2) :=
          fun i ↦ by ring
        simp_rw [hrew, Finset.sum_add_distrib, Finset.sum_neg_distrib, hPhi_zero y, neg_zero,
          zero_add]
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have ham : -Phi x i * Phi y i ≤
            (1 / 2 : ℝ) * (Phi x i) ^ 2 + (1 / 2 : ℝ) * (Phi y i) ^ 2 := by
          nlinarith only [sq_nonneg (Phi x i + Phi y i)]
        have h1x : 1 + Phi x i ≤ 1 + B := by linarith only [(abs_le.mp (hPhi_bdd x i)).2]
        have hcquad_nn : 0 ≤ cquad := by dsimp only [cquad]; positivity
        have hquad : cquad * (1 + Phi x i) * (Phi y i) ^ 2 ≤
            cquad * (1 + B) * (Phi y i) ^ 2 := by
          have := mul_le_mul_of_nonneg_left h1x hcquad_nn
          exact mul_le_mul_of_nonneg_right this (sq_nonneg _)
        have hcomb : -Phi x i * Phi y i + cquad * (1 + Phi x i) * (Phi y i) ^ 2 ≤
            (1 / 2 : ℝ) * (Phi x i) ^ 2 + (1 / 2 + cquad * (1 + B)) * (Phi y i) ^ 2 := by
          linarith only [ham, hquad]
        have hmul := mul_le_mul_of_nonneg_left hcomb (hlam_nn i)
        linarith only [hmul]
      have hT2 : ∑ x : Fin M, ∑ i : B_out, ∑ y : Fin M,
          Pcx c x * w y * (lam i * (1 + Phi x i) * (-Phi y i + cquad * (Phi y i) ^ 2)) ≤
          (1 + cquad * (1 + B)) * ∑ x : Fin M, Pcx c x * ∑ i : B_out, lam i * (Phi x i) ^ 2 := by
        have hswap : ∀ x, ∑ i : B_out, ∑ y : Fin M,
            Pcx c x * w y * (lam i * (1 + Phi x i) * (-Phi y i + cquad * (Phi y i) ^ 2)) =
            ∑ y : Fin M, Pcx c x * w y *
              ∑ i : B_out, lam i * (1 + Phi x i) * (-Phi y i + cquad * (Phi y i) ^ 2) := fun x ↦ by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun y _ ↦ (Finset.mul_sum _ _ _).symm
        simp_rw [hswap]
        have hle1 : ∑ x : Fin M, ∑ y : Fin M, Pcx c x * w y *
            ∑ i : B_out, lam i * (1 + Phi x i) * (-Phi y i + cquad * (Phi y i) ^ 2) ≤
            ∑ x : Fin M, ∑ y : Fin M, Pcx c x * w y *
              ((1 / 2 : ℝ) * (∑ i : B_out, lam i * (Phi x i) ^ 2) +
                (1 / 2 + cquad * (1 + B)) * (∑ i : B_out, lam i * (Phi y i) ^ 2)) :=
          Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum fun y _ ↦
            mul_le_mul_of_nonneg_left (hT2_xy x y) (mul_nonneg (hPcx_nn c x) (hw_nn y))
        refine hle1.trans_eq ?_
        have hadd_dist : ∀ x y,
            Pcx c x * w y *
              ((1 / 2 : ℝ) * (∑ i : B_out, lam i * (Phi x i) ^ 2) +
                (1 / 2 + cquad * (1 + B)) * (∑ i : B_out, lam i * (Phi y i) ^ 2)) =
            Pcx c x * w y * ((1 / 2 : ℝ) * (∑ i : B_out, lam i * (Phi x i) ^ 2)) +
            Pcx c x * w y * ((1 / 2 + cquad * (1 + B)) * (∑ i : B_out, lam i * (Phi y i) ^ 2)) :=
          fun x y ↦ mul_add _ _ _
        simp_rw [hadd_dist, Finset.sum_add_distrib]
        have hA : ∑ x : Fin M, ∑ y : Fin M,
            Pcx c x * w y * ((1 / 2 : ℝ) * ∑ i : B_out, lam i * (Phi x i) ^ 2) =
            (1 / 2 : ℝ) * ∑ x : Fin M, Pcx c x * ∑ i : B_out, lam i * (Phi x i) ^ 2 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          have hp : ∀ y, Pcx c x * w y * ((1 / 2 : ℝ) * ∑ i : B_out, lam i * (Phi x i) ^ 2) =
              w y * ((1 / 2 : ℝ) * (Pcx c x * ∑ i : B_out, lam i * (Phi x i) ^ 2)) :=
            fun y ↦ by ring
          simp_rw [hp, ← Finset.sum_mul, hw_sum, one_mul]
        have hB_eq : ∑ x : Fin M, ∑ y : Fin M,
            Pcx c x * w y * ((1 / 2 + cquad * (1 + B)) * ∑ i : B_out, lam i * (Phi y i) ^ 2) =
            (1 / 2 + cquad * (1 + B)) *
              ∑ y : Fin M, Pcx c y * ∑ i : B_out, lam i * (Phi y i) ^ 2 := by
          rw [Finset.sum_comm, Finset.mul_sum]
          refine Finset.sum_congr rfl fun y _ ↦ ?_
          have hp : ∀ x, Pcx c x * w y *
              ((1 / 2 + cquad * (1 + B)) * ∑ i : B_out, lam i * (Phi y i) ^ 2) =
              Pcx c x * (w y * ((1 / 2 + cquad * (1 + B)) * ∑ i : B_out, lam i * (Phi y i) ^ 2)) :=
            fun x ↦ by ring
          simp_rw [hp, ← Finset.sum_mul, ← hPc_eq]
          dsimp only [w]
          field_simp [hPc_pos.ne']
        rw [hA, hB_eq]; ring
      rw [hT1]
      have hcoef : (1 : ℝ) + (1 + cquad * (1 + B)) = 2 + (1 + B) / (2 * (1 - B)) := by
        dsimp only [cquad]; ring
      have hsum_eq :
          (∑ x : Fin M, Pcx c x * ∑ i : B_out, lam i * (Phi x i) ^ 2) +
            (1 + cquad * (1 + B)) *
              (∑ x : Fin M, Pcx c x * ∑ i : B_out, lam i * (Phi x i) ^ 2) =
          (2 + (1 + B) / (2 * (1 - B))) *
            (∑ x : Fin M, Pcx c x * ∑ i : B_out, lam i * (Phi x i) ^ 2) := by
        rw [← hcoef]; ring
      linarith only [hT2, hsum_eq]
  refine (Finset.sum_le_sum fun c _ ↦ hterm_c c).trans_eq ?_
  rw [← Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [← Finset.sum_mul, hPcx_sum_c x]

/-- Weighted chi-square average of a channel family `ch` at rank-1 refined step `step` relative
to the depolarizing channel (`main.tex:346`). -/
@[expose] noncomputable def stepRefinedChiSqAvg {din dout M : ℕ} (hdout : 0 < dout)
    (ch : Fin M → QuantumChannel din dout) (step : AncillaMeasurementStep din dout) : ℝ :=
  let dep := depolarizingChannel din dout hdout
  (M : ℝ)⁻¹ * ∑ x : Fin M,
    ∑ p : step.Outcome × (Fin step.ancillaDim × Fin dout),
      let φ := ((step.povm.posSemidef p.1).isHermitian.eigenvectorBasis p.2).ofLp
      step.refineRankOne.povm.densityProb
        (tensorIdMap (Fin step.ancillaDim) dep.toLinearMap step.inputState) p *
        ((star φ ⬝ᵥ (tensorIdMap (Fin step.ancillaDim) ((ch x).toLinearMap - dep.toLinearMap)
            step.inputState).mulVec φ).re /
          (star φ ⬝ᵥ (tensorIdMap (Fin step.ancillaDim) dep.toLinearMap
            step.inputState).mulVec φ).re) ^ 2

/-- **Lemma 2.4 (`lem: cond-mut-inf`, `main.tex:343-349`)**, general bounded-perturbation form:
if every channel `ch x` satisfies `|⟨φ | (id ⊗ (ch x - D))(ρ_t) | φ⟩| ≤ B · ⟨φ | (id ⊗ D)(ρ_t) | φ⟩`
for a constant `0 ≤ B < 1`, then for the rank-1 refined step at index `t`,
`I(X : I_t | I_{< t}) ≤ (2 + (1 + B) / (2 (1 - B))) * stepRefinedChiSqAvg hdout ch (alg.step t)`. -/
theorem condMutualInfoNats_step_refineRankOne_le {din dout M : ℕ}
    (hM : 0 < M) (hdout : 0 < dout)
    (ch : Fin M → QuantumChannel din dout) (alg : NonAdaptiveAncillaAlg din dout)
    (t : Fin alg.numMeasurements) {B : ℝ} (hB0 : 0 ≤ B) (hB1 : B < 1)
    (hbdd : ∀ (x : Fin M) (φ : Fin (alg.step t).ancillaDim × Fin dout → ℂ),
      |(star φ ⬝ᵥ (tensorIdMap (Fin (alg.step t).ancillaDim)
        ((ch x).toLinearMap - (depolarizingChannel din dout hdout).toLinearMap)
          (alg.step t).inputState).mulVec φ).re| ≤
      B * (star φ ⬝ᵥ (tensorIdMap (Fin (alg.step t).ancillaDim)
        (depolarizingChannel din dout hdout).toLinearMap (alg.step t).inputState).mulVec φ).re) :
    condMutualInfoNats (stepCondJoint hM ch alg.refineRankOne t) ≤
      (2 + (1 + B) / (2 * (1 - B))) * stepRefinedChiSqAvg hdout ch (alg.step t) := by
  let step := alg.step t
  let dep := depolarizingChannel din dout hdout
  let lam : step.Outcome × (Fin step.ancillaDim × Fin dout) → ℝ := fun p ↦
    step.refineRankOne.povm.densityProb
      (tensorIdMap (Fin step.ancillaDim) dep.toLinearMap step.inputState) p
  let Phi : Fin M → step.Outcome × (Fin step.ancillaDim × Fin dout) → ℝ := fun x p ↦
    let φ := ((step.povm.posSemidef p.1).isHermitian.eigenvectorBasis p.2).ofLp
    (star φ ⬝ᵥ (tensorIdMap (Fin step.ancillaDim) ((ch x).toLinearMap - dep.toLinearMap)
        step.inputState).mulVec φ).re /
    (star φ ⬝ᵥ (tensorIdMap (Fin step.ancillaDim) dep.toLinearMap
        step.inputState).mulVec φ).re
  change condMutualInfoNats (stepCondJoint hM ch alg.refineRankOne t) ≤
    (2 + (1 + B) / (2 * (1 - B))) *
      ((M : ℝ)⁻¹ * ∑ x : Fin M,
        ∑ p : step.Outcome × (Fin step.ancillaDim × Fin dout), lam p * (Phi x p) ^ 2)
  classical
  let : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
  let C := ∀ j : Fin t.1, ((alg.step ⟨j.1, lt_trans j.2 t.2⟩).refineRankOne).Outcome
  let pPrev : Fin M → PMF C := fun x ↦
    Cslib.Probability.PMF.pi fun j : Fin t.1 ↦
      ((alg.step ⟨j.1, lt_trans j.2 t.2⟩).refineRankOne).outcomePMF (ch x)
  let qStep : Fin M → PMF ((alg.step t).refineRankOne).Outcome := fun x ↦
    step.refineRankOne.outcomePMF (ch x)
  have hjoint_eq : stepCondJoint hM ch alg.refineRankOne t =
      (Cslib.Probability.PMF.uniformOfFintype (Fin M)).bind fun x ↦
        (pPrev x).bind fun c ↦ (qStep x).map fun b ↦ (c, x, b) := by
    have hpi_x : ∀ x : Fin M, alg.refineRankOne.transcriptPMF (ch x) =
        Cslib.Probability.PMF.pi
          (fun s : Fin alg.numMeasurements ↦ ((alg.step s).refineRankOne).outcomePMF (ch x)) :=
      fun x ↦ PMF.ext fun I ↦
        (alg.refineRankOne.transcriptPMF_apply (ch x) I).trans
          (Cslib.Probability.PMF.pi_apply
            (fun s : Fin alg.numMeasurements ↦
              ((alg.step s).refineRankOne).outcomePMF (ch x)) I).symm
    dsimp only [stepCondJoint, channelTranscriptJoint]
    rw [PMF.map_bind]
    congr 1; funext x
    rw [hpi_x x]
    dsimp only [NonAdaptiveAncillaAlg.refineRankOne]
    rw [PMF.map_comp]
    refine PMF.ext fun ⟨c, y, b⟩ ↦ ?_
    rw [PMF.map_apply, PMF.bind_apply]
    by_cases hyx : y = x
    · subst hyx
      have hmarg : ∀ (p : ∀ s : Fin alg.numMeasurements,
            PMF ((alg.step s).refineRankOne).Outcome),
          ∑' I : (∀ s : Fin alg.numMeasurements, ((alg.step s).refineRankOne).Outcome),
            (if ((fun j : Fin t.1 ↦ I ⟨j.1, lt_trans j.2 t.2⟩), y, I t) = (c, y, b)
             then Cslib.Probability.PMF.pi p I else 0) =
          (Cslib.Probability.PMF.pi fun j : Fin t.1 ↦ p ⟨j.1, lt_trans j.2 t.2⟩) c * p t b := by
        intro p
        let A := ∀ s : Fin alg.numMeasurements, ((alg.step s).refineRankOne).Outcome
        let rest := ∀ s : {s : Fin alg.numMeasurements // t.1 < s.1},
          ((alg.step s.1).refineRankOne).Outcome
        let e : (C × ((alg.step t).refineRankOne).Outcome × rest) ≃ A :=
          { toFun := fun ⟨c', b', r⟩ s ↦
              if hlt : s.1 < t.1 then c' ⟨s.1, hlt⟩
              else if heq : s.1 = t.1 then
                cast (congrArg (fun m ↦ ((alg.step m).refineRankOne).Outcome) (Fin.ext heq.symm)) b'
              else r ⟨s, by omega⟩
            invFun := fun I ↦
              ((fun j : Fin t.1 ↦ I ⟨j.1, lt_trans j.2 t.2⟩), I t, fun s ↦ I s.1)
            left_inv := fun ⟨c', b', r⟩ ↦ by
              ext1
              · funext j; simp [j.2]
              · ext1
                · simp
                · funext ⟨s, hs⟩
                  have h1 : ¬ s.1 < t.1 := by omega
                  have h2 : s.1 ≠ t.1 := by omega
                  simp [h1, h2]
            right_inv := fun I ↦ by
              funext s
              by_cases hlt : s.1 < t.1
              · simp [hlt]
              · by_cases heq : s.1 = t.1
                · have hfin : t = s := Fin.ext heq.symm
                  cases hfin; simp
                · simp [hlt, heq] }
        rw [← e.tsum_eq]
        have hprod : ∀ (c' : C) (b' : ((alg.step t).refineRankOne).Outcome) (r : rest),
            Cslib.Probability.PMF.pi p (e (c', b', r)) =
            (∏ j : Fin t.1, p ⟨j.1, lt_trans j.2 t.2⟩ (c' j)) * p t b' *
              ∏ s : {s : Fin alg.numMeasurements // t.1 < s.1}, p s.1 (r s) := fun c' b' r ↦ by
          rw [Cslib.Probability.PMF.pi_apply]
          have hpart : (Finset.univ : Finset (Fin alg.numMeasurements)) =
              (Finset.univ.filter (fun s : Fin alg.numMeasurements ↦ s.1 < t.1)) ∪
              ({t} ∪ Finset.univ.filter (fun s : Fin alg.numMeasurements ↦ t.1 < s.1)) := by
            ext s; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter,
              Finset.mem_singleton, true_and, true_iff, Fin.ext_iff]; omega
          have hdisj1 : Disjoint
              (Finset.univ.filter (fun s : Fin alg.numMeasurements ↦ s.1 < t.1))
              ({t} ∪ Finset.univ.filter (fun s : Fin alg.numMeasurements ↦ t.1 < s.1)) := by
            rw [Finset.disjoint_left]; intro s hs1 hs2
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
              Finset.mem_singleton, Fin.ext_iff] at hs1 hs2; omega
          have hdisj2 : Disjoint ({t} : Finset (Fin alg.numMeasurements))
              (Finset.univ.filter (fun s : Fin alg.numMeasurements ↦ t.1 < s.1)) := by
            rw [Finset.disjoint_left]; intro s hs1 hs2
            simp only [Finset.mem_singleton, Finset.mem_filter, Finset.mem_univ, true_and,
              Fin.ext_iff] at hs1 hs2; omega
          rw [hpart, Finset.prod_union hdisj1, Finset.prod_union hdisj2, Finset.prod_singleton,
            ← mul_assoc]
          congr 1
          · congr 1
            · symm
              refine Finset.prod_nbij (fun j : Fin t.1 ↦
                  (⟨j.1, lt_trans j.2 t.2⟩ : Fin alg.numMeasurements))
                (fun j _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩)
                (fun j₁ _ j₂ _ h ↦ Fin.ext (Fin.mk.inj h))
                (fun s hs ↦ by
                  have hlt : s.1 < t.1 := (Finset.mem_filter.mp hs).2
                  exact ⟨⟨s.1, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
                (fun j _ ↦ by
                  have hlt : (⟨j.1, lt_trans j.2 t.2⟩ : Fin alg.numMeasurements) < t := j.2
                  simp [e, hlt])
            · simp [e]
          · symm
            refine Finset.prod_nbij (fun s : {s : Fin alg.numMeasurements // t.1 < s.1} ↦ s.1)
              (fun s _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, s.2⟩)
              (fun s₁ _ s₂ _ h ↦ Subtype.ext h)
              (fun s hs ↦ ⟨⟨s, (Finset.mem_filter.mp hs).2⟩, Finset.mem_univ _, rfl⟩)
              (fun ⟨s, hs⟩ _ ↦ by
                have h1 : ¬ s < t := by rw [Fin.lt_def]; omega
                have h2 : s.1 ≠ t.1 := by omega
                simp [e, h1, h2])
        have hcond : ∀ (c' : C) (b' : ((alg.step t).refineRankOne).Outcome) (r : rest),
            (if ((fun j : Fin t.1 ↦ e (c', b', r) ⟨j.1, lt_trans j.2 t.2⟩), y, e (c', b', r) t) =
              (c, y, b) then Cslib.Probability.PMF.pi p (e (c', b', r)) else 0) =
            if c' = c ∧ b' = b then Cslib.Probability.PMF.pi p (e (c', b', r)) else 0 := by
          intro c' b' r
          have h1 : (fun j : Fin t.1 ↦ e (c', b', r) ⟨j.1, lt_trans j.2 t.2⟩) = c' :=
            funext fun j ↦ by
              have hlt : (⟨j.1, lt_trans j.2 t.2⟩ : Fin alg.numMeasurements) < t := j.2
              simp [e, hlt]
          have h2 : e (c', b', r) t = b' := by simp [e]
          simp [h1, h2]
        rw [tsum_fintype, Fintype.sum_prod_type]
        simp_rw [Fintype.sum_prod_type, hcond]
        rw [Finset.sum_eq_single c (fun c' _ hc' ↦ Finset.sum_eq_zero fun b' _ ↦
          Finset.sum_eq_zero fun r _ ↦ by simp [hc']) (by simp)]
        rw [Finset.sum_eq_single b (fun b' _ hb' ↦ Finset.sum_eq_zero fun r _ ↦
          by simp [hb']) (by simp)]
        simp only [and_self, ite_true, hprod, ← Finset.mul_sum, Cslib.Probability.PMF.pi_apply]
        have hrest1 : ∑ r : rest, ∏ s : {s : Fin alg.numMeasurements // t.1 < s.1}, p s.1 (r s) =
            1 := by
          have := (Cslib.Probability.PMF.pi fun s : {s : Fin alg.numMeasurements // t.1 < s.1} ↦
            p s.1).tsum_coe
          rwa [tsum_fintype] at this
        rw [hrest1, mul_one]
      have hL : ∑' I, (if (c, y, b) = ((fun j : Fin t.1 ↦ I ⟨j.1, lt_trans j.2 t.2⟩), y, I t)
          then Cslib.Probability.PMF.pi
            (fun s ↦ ((alg.step s).refineRankOne).outcomePMF (ch y)) I
          else 0) = pPrev y c * qStep y b := by
        have heq_cond : ∀ I : (∀ s : Fin alg.numMeasurements, ((alg.step s).refineRankOne).Outcome),
            (if (c, y, b) = ((fun j : Fin t.1 ↦ I ⟨j.1, lt_trans j.2 t.2⟩), y, I t)
             then Cslib.Probability.PMF.pi
               (fun s ↦ ((alg.step s).refineRankOne).outcomePMF (ch y)) I
             else 0) =
            (if ((fun j : Fin t.1 ↦ I ⟨j.1, lt_trans j.2 t.2⟩), y, I t) = (c, y, b)
             then Cslib.Probability.PMF.pi
               (fun s ↦ ((alg.step s).refineRankOne).outcomePMF (ch y)) I
             else 0) := fun I ↦ by
          by_cases h : (c, y, b) = ((fun j : Fin t.1 ↦ I ⟨j.1, lt_trans j.2 t.2⟩), y, I t)
          · simp [h]
          · simp [h, Ne.symm h]
        simp_rw [heq_cond]
        exact hmarg _
      have hR : ∑' c' : C, pPrev y c' *
          ((qStep y).map fun b' ↦ (c', y, b')) (c, y, b) = pPrev y c * qStep y b := by
        simp_rw [PMF.map_apply]
        rw [tsum_fintype, Finset.sum_eq_single c (fun c' _ hc' ↦ by
          rw [tsum_fintype]
          exact mul_eq_zero_of_right _ (Finset.sum_eq_zero fun b' _ ↦ by
            simp [Ne.symm hc'])) (by simp)]
        rw [tsum_fintype, Finset.sum_eq_single b (fun b' _ hb' ↦ by simp [Ne.symm hb']) (by simp)]
        simp
      convert hL.trans hR.symm using 2
      funext I
      by_cases h : (c, y, b) = ((fun j : Fin t.1 ↦ I ⟨j.1, lt_trans j.2 t.2⟩), y, I t) <;>
        simp [h]
    · have hL : (∑' I : (∀ s : Fin alg.numMeasurements, ((alg.step s).refineRankOne).Outcome),
          if (c, y, b) = ((fun j : Fin t.1 ↦ I ⟨j.1, lt_trans j.2 t.2⟩), x, I t)
          then Cslib.Probability.PMF.pi
            (fun s ↦ ((alg.step s).refineRankOne).outcomePMF (ch x)) I
          else 0) = 0 := by
        rw [tsum_fintype]; exact Finset.sum_eq_zero fun I _ ↦ by simp [hyx]
      have hR : (∑' c' : C, pPrev x c' *
          ((qStep x).map fun b' ↦ (c', x, b')) (c, y, b)) = 0 := by
        simp_rw [PMF.map_apply]
        rw [tsum_fintype]
        refine Finset.sum_eq_zero fun c' _ ↦ ?_
        rw [tsum_fintype]
        exact mul_eq_zero_of_right _ (Finset.sum_eq_zero fun b' _ ↦ by simp [hyx])
      convert hL.trans hR.symm using 2
      funext I
      by_cases h : (c, y, b) = ((fun j : Fin t.1 ↦ I ⟨j.1, lt_trans j.2 t.2⟩), x, I t) <;>
        simp [h]
  have hq_all : ∀ (x : Fin M) (p : step.Outcome × (Fin step.ancillaDim × Fin dout)),
      (qStep x p).toReal = lam p * (1 + Phi x p) := fun x ⟨o, k⟩ ↦ by
    let hH := (step.povm.posSemidef o).isHermitian
    let φ := (hH.eigenvectorBasis k).ofLp
    have hd_nn : 0 ≤ (star φ ⬝ᵥ (tensorIdMap (Fin step.ancillaDim) dep.toLinearMap
        step.inputState).mulVec φ).re :=
      (Complex.nonneg_iff.mp
        ((Matrix.posSemidef_iff_dotProduct_mulVec.mp
          (dep.isDensityMatrix_tensorIdMap step.isDensityMatrix_input).posSemidef).2 φ)).1
    have hq : (qStep x (o, k)).toReal =
        hH.eigenvalues k * (star φ ⬝ᵥ (tensorIdMap (Fin step.ancillaDim) (ch x).toLinearMap
          step.inputState).mulVec φ).re := by
      have hmd : qStep x (o, k) =
          ENNReal.ofReal (step.refineRankOne.povm.densityProb
            (tensorIdMap (Fin step.refineRankOne.ancillaDim) (ch x).toLinearMap
              step.refineRankOne.inputState) (o, k)) :=
        POVM.measureDensity_apply step.refineRankOne.povm _ _ (o, k)
      rw [hmd]
      exact (ENNReal.toReal_ofReal (POVM.densityProb_nonneg step.refineRankOne.povm
        ((ch x).isDensityMatrix_tensorIdMap
          step.refineRankOne.isDensityMatrix_input).posSemidef (o, k))).trans
        (step.densityProb_refineRankOne (ch x) o k)
    have hlam : lam (o, k) =
        hH.eigenvalues k * (star φ ⬝ᵥ (tensorIdMap (Fin step.ancillaDim) dep.toLinearMap
          step.inputState).mulVec φ).re := step.densityProb_refineRankOne dep o k
    have hsub : (star φ ⬝ᵥ (tensorIdMap (Fin step.ancillaDim)
        ((ch x).toLinearMap - dep.toLinearMap) step.inputState).mulVec φ).re =
        (star φ ⬝ᵥ (tensorIdMap (Fin step.ancillaDim) (ch x).toLinearMap
          step.inputState).mulVec φ).re -
        (star φ ⬝ᵥ (tensorIdMap (Fin step.ancillaDim) dep.toLinearMap
          step.inputState).mulVec φ).re := by
      rw [tensorIdMap_sub, Matrix.sub_mulVec, dotProduct_sub, Complex.sub_re]
    refine hq.trans ?_
    rw [hlam]
    dsimp only [Phi]
    rcases eq_or_lt_of_le hd_nn with hd0 | hd_pos
    · have hm0 : (star φ ⬝ᵥ (tensorIdMap (Fin step.ancillaDim)
          ((ch x).toLinearMap - dep.toLinearMap) step.inputState).mulVec φ).re = 0 := by
        have hb := hbdd x φ
        rw [← hd0, mul_zero] at hb
        exact abs_nonpos_iff.mp hb
      have hch0 : (star φ ⬝ᵥ (tensorIdMap (Fin step.ancillaDim) (ch x).toLinearMap
          step.inputState).mulVec φ).re = 0 := by linarith only [hsub, hm0, hd0]
      rw [hch0, ← hd0, mul_zero, zero_mul]
    · rw [mul_add, mul_one, mul_assoc, mul_div_cancel₀ _ hd_pos.ne', hsub]; ring
  rw [hjoint_eq]
  refine condMutualInfoNats_le_chiSq
    (B_out := step.Outcome × (Fin step.ancillaDim × Fin dout))
    hM pPrev qStep lam Phi hB0 hB1 ?_ ?_ ?_ hq_all
  · intro p
    exact POVM.densityProb_nonneg _
      (dep.isDensityMatrix_tensorIdMap step.isDensityMatrix_input).posSemidef p
  · intro x ⟨o, k⟩
    let φ := ((step.povm.posSemidef o).isHermitian.eigenvectorBasis k).ofLp
    have hd_nn : 0 ≤ (star φ ⬝ᵥ (tensorIdMap (Fin step.ancillaDim) dep.toLinearMap
        step.inputState).mulVec φ).re :=
      (Complex.nonneg_iff.mp
        ((Matrix.posSemidef_iff_dotProduct_mulVec.mp
          (dep.isDensityMatrix_tensorIdMap step.isDensityMatrix_input).posSemidef).2 φ)).1
    dsimp only [Phi]
    rcases eq_or_lt_of_le hd_nn with hd0 | hd_pos
    · rw [← hd0, div_zero, abs_zero]; exact hB0
    · rw [abs_div, abs_of_pos hd_pos, div_le_iff₀ hd_pos]
      exact hbdd x φ
  · intro x
    have hterm : ∀ p : step.Outcome × (Fin step.ancillaDim × Fin dout),
        lam p * Phi x p = (qStep x p).toReal - lam p := fun p ↦ by linarith only [hq_all x p]
    simp_rw [hterm, Finset.sum_sub_distrib]
    have h1 : ∑ p : step.Outcome × (Fin step.ancillaDim × Fin dout), (qStep x p).toReal = 1 := by
      have hts : ∑ p : step.Outcome × (Fin step.ancillaDim × Fin dout), qStep x p = 1 := by
        have h := (qStep x).tsum_coe
        rw [tsum_fintype] at h
        exact h
      exact (ENNReal.toReal_sum (fun p _ ↦ PMF.apply_ne_top (qStep x) p)).symm.trans
        ((congrArg ENNReal.toReal hts).trans ENNReal.toReal_one)
    have h2 : ∑ p : step.Outcome × (Fin step.ancillaDim × Fin dout), lam p = 1 := by
      exact (POVM.sum_densityProb step.refineRankOne.povm
        (tensorIdMap (Fin step.refineRankOne.ancillaDim) dep.toLinearMap
          step.refineRankOne.inputState)).trans
        (by rw [(dep.isDensityMatrix_tensorIdMap
          step.refineRankOne.isDensityMatrix_input).trace_eq_one, Complex.one_re])
    rw [h1, h2, sub_self]

/-- **Lemma 2.4 (`lem: cond-mut-inf`, `main.tex:343-349`) with exact constant `3`** whenever
`|Φ| ≤ 1/3` (e.g., Haar-unitary perturbations at `ε ≤ 1/16`, where `|Φ| ≤ 4 ε ≤ 1/4`). -/
theorem condMutualInfoNats_step_refineRankOne_le_three {din dout M : ℕ}
    (hM : 0 < M) (hdout : 0 < dout)
    (ch : Fin M → QuantumChannel din dout) (alg : NonAdaptiveAncillaAlg din dout)
    (t : Fin alg.numMeasurements)
    (hbdd : ∀ (x : Fin M) (φ : Fin (alg.step t).ancillaDim × Fin dout → ℂ),
      |(star φ ⬝ᵥ (tensorIdMap (Fin (alg.step t).ancillaDim)
        ((ch x).toLinearMap - (depolarizingChannel din dout hdout).toLinearMap)
          (alg.step t).inputState).mulVec φ).re| ≤
      (1 / 3 : ℝ) * (star φ ⬝ᵥ (tensorIdMap (Fin (alg.step t).ancillaDim)
        (depolarizingChannel din dout hdout).toLinearMap (alg.step t).inputState).mulVec φ).re) :
    condMutualInfoNats (stepCondJoint hM ch alg.refineRankOne t) ≤
      3 * stepRefinedChiSqAvg hdout ch (alg.step t) := by
  have h := condMutualInfoNats_step_refineRankOne_le hM hdout ch alg t
    (B := 1 / 3) (by norm_num) (by norm_num) hbdd
  have hc : (2 : ℝ) + (1 + 1 / 3) / (2 * (1 - 1 / 3)) = 3 := by norm_num
  rwa [hc] at h

/-- Constant-`6` variant of Lemma 2.4 valid for all `|Φ| ≤ 3/4` (used for the clamped-GUE family
at `β = 3 ε ≤ 3/16`). -/
theorem condMutualInfoNats_step_refineRankOne_le_six {din dout M : ℕ}
    (hM : 0 < M) (hdout : 0 < dout)
    (ch : Fin M → QuantumChannel din dout) (alg : NonAdaptiveAncillaAlg din dout)
    (t : Fin alg.numMeasurements)
    (hbdd : ∀ (x : Fin M) (φ : Fin (alg.step t).ancillaDim × Fin dout → ℂ),
      |(star φ ⬝ᵥ (tensorIdMap (Fin (alg.step t).ancillaDim)
        ((ch x).toLinearMap - (depolarizingChannel din dout hdout).toLinearMap)
          (alg.step t).inputState).mulVec φ).re| ≤
      (3 / 4 : ℝ) * (star φ ⬝ᵥ (tensorIdMap (Fin (alg.step t).ancillaDim)
        (depolarizingChannel din dout hdout).toLinearMap (alg.step t).inputState).mulVec φ).re) :
    condMutualInfoNats (stepCondJoint hM ch alg.refineRankOne t) ≤
      6 * stepRefinedChiSqAvg hdout ch (alg.step t) := by
  have h := condMutualInfoNats_step_refineRankOne_le hM hdout ch alg t
    (B := 3 / 4) (by norm_num) (by norm_num) hbdd
  have hc : (2 : ℝ) + (1 + 3 / 4) / (2 * (1 - 3 / 4)) ≤ 6 := by norm_num
  have hnn : 0 ≤ stepRefinedChiSqAvg hdout ch (alg.step t) :=
    mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg M)) <|
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun p _ ↦
        mul_nonneg (POVM.densityProb_nonneg _
          ((depolarizingChannel din dout hdout).isDensityMatrix_tensorIdMap
            (alg.step t).isDensityMatrix_input).posSemidef p) (sq_nonneg _)
  exact h.trans (mul_le_mul_of_nonneg_right hc hnn)

end Lemma23CondMutualInfo

end Papers.arxiv_2301_12925
