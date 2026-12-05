module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yifan Jia, Angela Capel, "A generic quantum
   Wielandt's inequality", arXiv:2301.08241 (v1), https://arxiv.org/abs/2301.08241, DOI:
   https://doi.org/10.22331/q-2024-05-02-1331. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Dynamics.Ergodic.MeasurePreserving
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import TauCeti.MeasureTheory.Measure.Lebesgue.Matrix

import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Topology.Algebra.MvPolynomial
import TauCeti.MeasureTheory.Constructions.Pi

/-!
# Lebesgue Nullity of Nonzero Polynomial Zero Loci

This module establishes Lebesgue measure-zero bridges for the zero loci of nonzero univariate
and multivariate polynomials over `ℝ` and `ℂ`, together with volume-preserving coordinate
identifications for tuples of complex matrices and tuples of real Euclidean vectors.

These null-set results support generic full-rank and spanning arguments across Yifan Jia and
Ángela Capel, *A generic quantum Wielandt's inequality* (`arXiv:2301.08241v1`), including
Theorem 1, Theorem 2, Corollaries 3 and 4, and Lemma 6, all proved under standard Lean axioms.

## Main Definitions & Theorems

- `volume_setOf_polynomial_eval_eq_zero_real`, `volume_setOf_polynomial_eval_eq_zero_complex`:
  the root set of any nonzero univariate polynomial over `ℝ` or `ℂ` has Lebesgue measure zero.
- `volume_setOf_mvPolynomial_aeval_eq_zero_real`,
  `volume_setOf_mvPolynomial_aeval_eq_zero_complex`:
  the zero locus of any nonzero multivariate polynomial over `ℝ` or `ℂ` in finitely many
  variables has product Lebesgue measure zero.
- `matrixTupleCoordEquiv`, `volume_preserving_matrixTupleCoordEquiv`,
  `volume_setOf_matrixTuple_poly_eq_zero`:
  volume-preserving coordinate flattening `(Fin g → Matrix (Fin n) (Fin n) ℂ) ≃ₗ[ℂ]
  (Fin g × Fin n × Fin n → ℂ)` and Lebesgue nullity of nonzero polynomial zero sets on complex
  matrix tuples.
- `realTupleCoordEquiv`, `volume_preserving_realTupleCoordEquiv`,
  `volume_setOf_realTuple_poly_eq_zero`:
  volume-preserving coordinate flattening `(Fin g → Fin d → ℝ) ≃ₗ[ℝ] (Fin g × Fin d → ℝ)` and
  Lebesgue nullity of nonzero polynomial zero sets on real vector tuples.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2301_08241

open MeasureTheory Set

/-! ### Generic Univariate and Multivariate Null-Set Bridges -/

private theorem volume_setOf_polynomial_eval_eq_zero {K : Type*} [Field K] [MeasureSpace K]
    [NullSingletonClass (volume : Measure K)] {p : Polynomial K} (hp : p ≠ 0) :
    volume {x : K | p.eval x = 0} = 0 := by
  classical
  have hsub : {x : K | p.eval x = 0} = (p.roots.toFinset : Set K) := by
    ext x
    simp [Polynomial.mem_roots hp, Polynomial.IsRoot]
  rw [hsub]
  exact p.roots.toFinset.countable_toSet.measure_zero volume

private theorem volume_setOf_mvPolynomial_eval_fin_eq_zero {K : Type*} [Field K]
    [TopologicalSpace K] [IsTopologicalRing K] [SecondCountableTopology K]
    [MeasureSpace K] [BorelSpace K] [MeasurableSingletonClass K]
    [SigmaFinite (volume : Measure K)]
    (huniv : ∀ p : Polynomial K, p ≠ 0 → volume {x : K | p.eval x = 0} = 0) :
    ∀ {n : ℕ} {P : MvPolynomial (Fin n) K}, P ≠ 0 →
      volume {x : Fin n → K | MvPolynomial.eval x P = 0} = 0
  | 0, P, hP => by
    have hemp : {x : Fin 0 → K | MvPolynomial.eval x P = 0} = ∅ := by
      ext x
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
      have hP_eq : P = MvPolynomial.C (P.coeff 0) := by
        ext s
        have hs : s = 0 := Subsingleton.elim s 0
        subst hs
        simp
      rw [hP_eq, MvPolynomial.eval_C]
      intro h0
      apply hP
      rw [hP_eq, h0, map_zero]
    rw [hemp, measure_empty]
  | n + 1, P, hP => by
    let S : Set (Fin (n + 1) → K) := {x | MvPolynomial.eval x P = 0}
    have hS_meas : MeasurableSet S :=
      (MvPolynomial.continuous_eval (p := P)).measurable (measurableSet_singleton 0)
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => K) 0
    let φ : (Fin n → K) × K ≃ᵐ (Fin (n + 1) → K) :=
      MeasurableEquiv.prodComm.trans e.symm
    have hφ_mp : MeasurePreserving φ volume volume :=
      (Measure.measurePreserving_swap).trans
        ((volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => K) 0).symm e)
    have hvol : volume S = volume (φ ⁻¹' S) := by
      rw [← hφ_mp.map_eq, Measure.map_apply φ.measurable hS_meas]
    rw [hvol, Measure.volume_eq_prod, Measure.measure_prod_null (φ.measurable hS_meas)]
    let Q : Polynomial (MvPolynomial (Fin n) K) := MvPolynomial.finSuccEquiv K n P
    have hQ : Q ≠ 0 := by
      intro h0
      exact hP ((MvPolynomial.finSuccEquiv K n).injective (by simpa [Q] using h0))
    have hex_coeff : ∃ k : ℕ, Q.coeff k ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hQ (AddMonoidAlgebra.ext (Finsupp.ext fun k ↦ by simpa using hall k))
    obtain ⟨k, hk⟩ := hex_coeff
    rw [Filter.EventuallyEq, ae_iff]
    refine measure_mono_null (fun s hs => ?_)
      (volume_setOf_mvPolynomial_eval_fin_eq_zero huniv (n := n) hk)
    simp only [Pi.zero_apply, mem_ofPred_eq] at hs ⊢
    by_contra hne
    apply hs
    have hslice : Prod.mk s ⁻¹' (φ ⁻¹' S) =
        {y : K | Polynomial.eval y (Polynomial.map (MvPolynomial.eval s) Q) = 0} := by
      ext y
      change MvPolynomial.eval
        ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => K) 0).symm (y, s)) P = 0 ↔
        Polynomial.eval y (Polynomial.map (MvPolynomial.eval s) Q) = 0
      rw [MeasurableEquiv.piFinSuccAbove_zero_symm_apply_eq_cons,
        MvPolynomial.eval_eq_eval_mv_eval' s y P]
    rw [hslice]
    refine huniv _ ?_
    intro hmap
    apply hne
    have hcoeff := congrArg (fun q : Polynomial K => q.coeff k) hmap
    simpa [MvPolynomial.coeff_eval_eq_eval_coeff] using hcoeff

private theorem volume_setOf_mvPolynomial_aeval_eq_zero {K : Type*} [Field K]
    [TopologicalSpace K] [IsTopologicalRing K] [SecondCountableTopology K]
    [MeasureSpace K] [BorelSpace K] [MeasurableSingletonClass K]
    [SigmaFinite (volume : Measure K)]
    (huniv : ∀ p : Polynomial K, p ≠ 0 → volume {x : K | p.eval x = 0} = 0)
    {σ : Type*} [Fintype σ] {P : MvPolynomial σ K} (hP : P ≠ 0) :
    volume {x : σ → K | MvPolynomial.aeval x P = 0} = 0 := by
  let e : σ ≃ Fin (Fintype.card σ) := Fintype.equivFin σ
  let ψ : (Fin (Fintype.card σ) → K) ≃ᵐ (σ → K) :=
    MeasurableEquiv.piCongrLeft (fun _ : σ => K) e.symm
  have hψ_mp : MeasurePreserving ψ volume volume :=
    volume_measurePreserving_piCongrLeft (fun _ : σ => K) e.symm
  let S : Set (σ → K) := {x | MvPolynomial.aeval x P = 0}
  have hS_meas : MeasurableSet S := by
    have hrew : S = {x | MvPolynomial.eval x P = 0} := by
      ext x
      rfl
    rw [hrew]
    exact (MvPolynomial.continuous_eval (p := P)).measurable (measurableSet_singleton 0)
  rw [← hψ_mp.map_eq, Measure.map_apply ψ.measurable hS_meas]
  have hpre : ψ ⁻¹' S =
      {y : Fin (Fintype.card σ) → K | MvPolynomial.eval y (MvPolynomial.rename e P) = 0} := by
    ext y
    simp only [mem_preimage, mem_ofPred_eq, S, ψ, MeasurableEquiv.coe_piCongrLeft,
      MvPolynomial.aeval_def, MvPolynomial.eval_rename]
    have hcomp : (Equiv.piCongrLeft (fun _ : σ => K) e.symm) y = y ∘ e := by
      funext i
      simp [Equiv.piCongrLeft]
    rw [hcomp]
    rfl
  rw [hpre]
  exact volume_setOf_mvPolynomial_eval_fin_eq_zero huniv
    (fun h0 => hP (MvPolynomial.rename_injective e e.injective (by simpa using h0)))

/-! ### Univariate and Multivariate Lebesgue Nullity over `ℝ` and `ℂ` -/

/-- The root locus of a nonzero univariate real polynomial has Lebesgue measure zero. -/
theorem volume_setOf_polynomial_eval_eq_zero_real {p : Polynomial ℝ} (hp : p ≠ 0) :
    MeasureTheory.volume {x : ℝ | p.eval x = 0} = 0 :=
  volume_setOf_polynomial_eval_eq_zero hp

/-- The root locus of a nonzero univariate complex polynomial has Lebesgue measure zero. -/
theorem volume_setOf_polynomial_eval_eq_zero_complex {p : Polynomial ℂ} (hp : p ≠ 0) :
    MeasureTheory.volume {z : ℂ | p.eval z = 0} = 0 :=
  volume_setOf_polynomial_eval_eq_zero hp

/-- The zero locus of a nonzero multivariate real polynomial in finitely many variables has
product Lebesgue measure zero. -/
theorem volume_setOf_mvPolynomial_aeval_eq_zero_real {σ : Type*} [Fintype σ]
    {P : MvPolynomial σ ℝ} (hP : P ≠ 0) :
    MeasureTheory.volume {x : σ → ℝ | MvPolynomial.aeval x P = 0} = 0 :=
  volume_setOf_mvPolynomial_aeval_eq_zero (fun _ hp => volume_setOf_polynomial_eval_eq_zero hp) hP

/-- The zero locus of a nonzero multivariate complex polynomial in finitely many variables has
product Lebesgue measure zero. -/
theorem volume_setOf_mvPolynomial_aeval_eq_zero_complex {σ : Type*} [Fintype σ]
    {P : MvPolynomial σ ℂ} (hP : P ≠ 0) :
    MeasureTheory.volume {z : σ → ℂ | MvPolynomial.aeval z P = 0} = 0 :=
  volume_setOf_mvPolynomial_aeval_eq_zero (fun _ hp => volume_setOf_polynomial_eval_eq_zero hp) hP

/-! ### Matrix-Tuple Coordinate Flattening and Null-Set Bridge -/

/-- The `ℂ`-linear equivalence flattening a `g`-tuple of `n × n` complex matrices into its
coordinate vector indexed by `Fin g × Fin n × Fin n`. -/
def matrixTupleCoordEquiv (g n : ℕ) :
    (Fin g → Matrix (Fin n) (Fin n) ℂ) ≃ₗ[ℂ] (Fin g × Fin n × Fin n → ℂ) where
  toFun A p := A p.1 p.2.1 p.2.2
  invFun x k := Matrix.of fun i j => x (k, i, j)
  left_inv A := by
    ext k i j
    rfl
  right_inv x := by
    ext ⟨k, i, j⟩
    rfl
  map_add' A B := by
    ext ⟨k, i, j⟩
    rfl
  map_smul' c A := by
    ext ⟨k, i, j⟩
    rfl

@[simp]
theorem matrixTupleCoordEquiv_apply (g n : ℕ) (A : Fin g → Matrix (Fin n) (Fin n) ℂ)
    (p : Fin g × Fin n × Fin n) :
    matrixTupleCoordEquiv g n A p = A p.1 p.2.1 p.2.2 :=
  rfl

@[simp]
theorem matrixTupleCoordEquiv_symm_apply (g n : ℕ) (x : Fin g × Fin n × Fin n → ℂ)
    (k : Fin g) (i j : Fin n) :
    (matrixTupleCoordEquiv g n).symm x k i j = x (k, i, j) :=
  rfl

/-- Flattening `g`-tuples of `n × n` complex matrices preserves product Lebesgue volume. -/
theorem volume_preserving_matrixTupleCoordEquiv (g n : ℕ) :
    MeasureTheory.MeasurePreserving (matrixTupleCoordEquiv g n)
      MeasureTheory.volume MeasureTheory.volume := by
  have h₁ : MeasurePreserving
      (fun (A : Fin g → Matrix (Fin n) (Fin n) ℂ) k =>
        (Matrix.ofMeasurableEquiv (Fin n) (Fin n) ℂ).symm (A k)) volume volume :=
    volume_preserving_pi fun _ =>
      (Matrix.volume_preserving_ofMeasurableEquiv (Fin n) (Fin n) ℂ).symm
        (Matrix.ofMeasurableEquiv (Fin n) (Fin n) ℂ)
  let c₁ := MeasurableEquiv.piCurry (fun (_ : Fin g) (_ : Fin n) => (Fin n → ℂ))
  have h₂ : MeasurePreserving c₁.symm volume volume := by
    simpa [MeasureTheory.volume_pi] using
      (TauCeti.measurePreserving_piCurry
        (fun (_ : Fin g) (_ : Fin n) => (volume : Measure (Fin n → ℂ)))).symm c₁
  let c₂ := MeasurableEquiv.piCurry (fun (_ : (i : Fin g) × Fin n) (_ : Fin n) => ℂ)
  have h₃ : MeasurePreserving c₂.symm volume volume := by
    simpa [MeasureTheory.volume_pi] using
      (TauCeti.measurePreserving_piCurry
        (fun (_ : (i : Fin g) × Fin n) (_ : Fin n) => (volume : Measure ℂ))).symm c₂
  let eIdx : (Fin g × Fin n × Fin n) ≃ Σ p : (Σ _ : Fin g, Fin n), Fin n :=
    { toFun := fun q => ⟨⟨q.1, q.2.1⟩, q.2.2⟩
      invFun := fun s => (s.1.1, s.1.2, s.2)
      left_inv := fun ⟨_, _, _⟩ => rfl
      right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl }
  let reIdx :=
    MeasurableEquiv.piCongrLeft (fun _ : Σ _ : (Σ _ : Fin g, Fin n), Fin n => ℂ) eIdx
  have h₄ : MeasurePreserving reIdx.symm volume volume :=
    (volume_measurePreserving_piCongrLeft
      (fun _ : Σ _ : (Σ _ : Fin g, Fin n), Fin n => ℂ) eIdx).symm reIdx
  have hcomp := h₄.comp (h₃.comp (h₂.comp h₁))
  have heq :
      ⇑reIdx.symm ∘ ⇑c₂.symm ∘ ⇑c₁.symm ∘
        (fun (A : Fin g → Matrix (Fin n) (Fin n) ℂ) k =>
          (Matrix.ofMeasurableEquiv (Fin n) (Fin n) ℂ).symm (A k)) =
      ⇑(matrixTupleCoordEquiv g n) := by
    funext A ⟨k, i, j⟩
    rfl
  rwa [heq] at hcomp

/-- The zero locus of a nonzero multivariate complex polynomial evaluated on the entries of a
`g`-tuple of `n × n` complex matrices has product Lebesgue measure zero. -/
theorem volume_setOf_matrixTuple_poly_eq_zero {g n : ℕ}
    {P : MvPolynomial (Fin g × Fin n × Fin n) ℂ} (hP : P ≠ 0) :
    MeasureTheory.volume
      {A : Fin g → Matrix (Fin n) (Fin n) ℂ |
        MvPolynomial.aeval (matrixTupleCoordEquiv g n A) P = 0} = 0 :=
  (volume_preserving_matrixTupleCoordEquiv g n).preimage_null
    (volume_setOf_mvPolynomial_aeval_eq_zero_complex hP)

/-! ### Real Tuple Coordinate Flattening and Null-Set Bridge -/

/-- The `ℝ`-linear equivalence flattening a `g`-tuple of `d`-dimensional real vectors into its
coordinate vector indexed by `Fin g × Fin d`. -/
def realTupleCoordEquiv (g d : ℕ) :
    (Fin g → Fin d → ℝ) ≃ₗ[ℝ] (Fin g × Fin d → ℝ) where
  toFun x p := x p.1 p.2
  invFun y k i := y (k, i)
  left_inv x := by
    ext k i
    rfl
  right_inv y := by
    ext ⟨k, i⟩
    rfl
  map_add' x y := by
    ext ⟨k, i⟩
    rfl
  map_smul' c x := by
    ext ⟨k, i⟩
    rfl

@[simp]
theorem realTupleCoordEquiv_apply (g d : ℕ) (x : Fin g → Fin d → ℝ) (p : Fin g × Fin d) :
    realTupleCoordEquiv g d x p = x p.1 p.2 :=
  rfl

@[simp]
theorem realTupleCoordEquiv_symm_apply (g d : ℕ) (y : Fin g × Fin d → ℝ) (k : Fin g) (i : Fin d) :
    (realTupleCoordEquiv g d).symm y k i = y (k, i) :=
  rfl

/-- Flattening `g`-tuples of `d`-dimensional real vectors preserves product Lebesgue volume. -/
theorem volume_preserving_realTupleCoordEquiv (g d : ℕ) :
    MeasureTheory.MeasurePreserving (realTupleCoordEquiv g d)
      MeasureTheory.volume MeasureTheory.volume := by
  let c₁ := MeasurableEquiv.piCurry (fun (_ : Fin g) (_ : Fin d) => ℝ)
  have h₁ : MeasurePreserving c₁.symm volume volume := by
    simpa [MeasureTheory.volume_pi] using
      (TauCeti.measurePreserving_piCurry
        (fun (_ : Fin g) (_ : Fin d) => (volume : Measure ℝ))).symm c₁
  let eIdx : (Fin g × Fin d) ≃ Σ _ : Fin g, Fin d :=
    { toFun := fun q => ⟨q.1, q.2⟩
      invFun := fun s => (s.1, s.2)
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun ⟨_, _⟩ => rfl }
  let reIdx := MeasurableEquiv.piCongrLeft (fun _ : Σ _ : Fin g, Fin d => ℝ) eIdx
  have h₂ : MeasurePreserving reIdx.symm volume volume :=
    (volume_measurePreserving_piCongrLeft (fun _ : Σ _ : Fin g, Fin d => ℝ) eIdx).symm reIdx
  have hcomp := h₂.comp h₁
  have heq : ⇑reIdx.symm ∘ ⇑c₁.symm = ⇑(realTupleCoordEquiv g d) := by
    funext x ⟨k, i⟩
    rfl
  rwa [heq] at hcomp

/-- The zero locus of a nonzero multivariate real polynomial evaluated on the coordinates of a
`g`-tuple of `d`-dimensional real vectors has product Lebesgue measure zero. -/
theorem volume_setOf_realTuple_poly_eq_zero {g d : ℕ}
    {P : MvPolynomial (Fin g × Fin d) ℝ} (hP : P ≠ 0) :
    MeasureTheory.volume
      {x : Fin g → Fin d → ℝ | MvPolynomial.aeval (realTupleCoordEquiv g d x) P = 0} = 0 :=
  (volume_preserving_realTupleCoordEquiv g d).preimage_null
    (volume_setOf_mvPolynomial_aeval_eq_zero_real hP)

end Papers.arxiv_2301_08241
