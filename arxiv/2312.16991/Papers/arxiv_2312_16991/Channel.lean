module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuanchen Zhao, Dong E. Liu, "Extracting
   Error Thresholds through the Framework of Approximate Quantum Error Correction Condition",
   arXiv:2312.16991 (v1), https://arxiv.org/abs/2312.16991, DOI:
   https://doi.org/10.1103/PhysRevResearch.6.043258. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2312_16991/README.md.
-/

public import PaperLib.InformationTheory.QuantumEntropy.Gibbs
public import TauCeti.LinearAlgebra.Matrix.Trace.Partial

import Mathlib.Data.Matrix.Basis
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.LinearAlgebra.Matrix.PosSemidef

/-!
# Finite-Dimensional CPTP Quantum Channels and Entanglement Fidelity

Formalizes universe-polymorphic finite-dimensional completely positive trace-preserving (CPTP)
quantum channels between matrix algebras over `ℂ` via Choi matrices, canonical Kraus operators,
Kraus-family construction, identity and sequential composition, left-identity tensor extension,
partial-trace compatibility, canonical Stinespring dilation, the maximally entangled Bell state,
and Schumacher channel entanglement fidelity. All results are proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2312_16991.QuantumChannel`: CPTP map from `Matrix m m ℂ` to `Matrix n n ℂ`
  represented by a positive semidefinite Choi matrix with unit right partial trace.
- `Papers.arxiv_2312_16991.QuantumChannel.apply`, `ext_apply`: action on matrices and
  extensionality by matrix inputs.
- `Papers.arxiv_2312_16991.QuantumChannel.krausOp`, `ofKraus`: canonical spectral Kraus
  decomposition and construction from any trace-preserving Kraus family.
- `Papers.arxiv_2312_16991.QuantumChannel.id`, `comp`, `tensorLeft`: identity channel, channel
  composition, and left-identity tensor product `id_k ⊗ Φ`.
- `Papers.arxiv_2312_16991.QuantumChannel.stinespringIso`: canonical Stinespring dilation
  isometry `V : Matrix ((m × n) × n) m ℂ` satisfying `Vᴴ * V = 1` and
  `(V * ρ * Vᴴ).partialTraceLeft = Φ.apply ρ`.
- `Papers.arxiv_2312_16991.bellState`, `QuantumChannel.entanglementFidelity`: maximally
  entangled Bell state on `m × m` and Schumacher entanglement fidelity with Kraus trace-square
  formula and `[0, 1]` bounds.

## Source correspondence

Corresponds to the CPTP channel formalism (encoding, physical noise, recovery, Stinespring
purification, and Schumacher entanglement fidelity) in Yuanchen Zhao and Dong E. Liu,
*"Extracting Error Thresholds through the Framework of Approximate Quantum Error Correction
Condition"*, `arXiv:2312.16991v1`, Main Text and Supplemental Information Sec. SI (Eqs. S1–S6).
-/

public section

noncomputable section

open scoped ComplexOrder Kronecker Matrix MatrixOrder

namespace Papers.arxiv_2312_16991

/-! ### Choi Representation, Action, and Canonical Kraus Operators -/

/-- A finite-dimensional completely positive trace-preserving (CPTP) quantum channel from
`Matrix m m ℂ` to `Matrix n n ℂ`, represented by its Choi matrix on `m × n`. -/
@[ext]
structure QuantumChannel (m n : Type*) [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] where
  /-- The Choi matrix indexed by `(input, output)` pairs. -/
  choi : Matrix (m × n) (m × n) ℂ
  /-- Complete positivity: the Choi matrix is positive semidefinite. -/
  posSemidef : choi.PosSemidef
  /-- Trace preservation: right partial trace over output indices equals the input identity. -/
  tracePreserving : choi.partialTraceRight = 1

namespace QuantumChannel

section Basic

variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- Action of a quantum channel `Φ` on an input matrix `ρ`. -/
def apply (Φ : QuantumChannel m n) (ρ : Matrix m m ℂ) : Matrix n n ℂ :=
  Matrix.of fun y₁ y₂ ↦ ∑ x₁ : m, ∑ x₂ : m, Φ.choi (x₁, y₁) (x₂, y₂) * ρ x₁ x₂

/-- Definitional expansion of `QuantumChannel.apply`. -/
theorem apply_def (Φ : QuantumChannel m n) (ρ : Matrix m m ℂ) :
    Φ.apply ρ = Matrix.of fun y₁ y₂ ↦ ∑ x₁ : m, ∑ x₂ : m, Φ.choi (x₁, y₁) (x₂, y₂) * ρ x₁ x₂ := by
  rfl

/-- Entrywise evaluation of `QuantumChannel.apply`. -/
@[simp, grind =]
theorem apply_apply (Φ : QuantumChannel m n) (ρ : Matrix m m ℂ) (y₁ y₂ : n) :
    Φ.apply ρ y₁ y₂ = ∑ x₁ : m, ∑ x₂ : m, Φ.choi (x₁, y₁) (x₂, y₂) * ρ x₁ x₂ := by
  rfl

/-- Applying a quantum channel to the zero matrix yields zero. -/
@[simp]
theorem apply_zero (Φ : QuantumChannel m n) : Φ.apply 0 = 0 := by
  ext y₁ y₂; simp

/-- Applying a quantum channel distributes over matrix addition. -/
@[simp]
theorem apply_add (Φ : QuantumChannel m n) (ρ₁ ρ₂ : Matrix m m ℂ) :
    Φ.apply (ρ₁ + ρ₂) = Φ.apply ρ₁ + Φ.apply ρ₂ := by
  ext y₁ y₂
  simp only [apply_apply, Matrix.add_apply, mul_add, Finset.sum_add_distrib]

/-- Applying a quantum channel commutes with complex scalar multiplication. -/
@[simp]
theorem apply_smul (Φ : QuantumChannel m n) (c : ℂ) (ρ : Matrix m m ℂ) :
    Φ.apply (c • ρ) = c • Φ.apply ρ := by
  ext y₁ y₂
  simp only [apply_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Evaluating a quantum channel on the matrix unit `Matrix.single x₁ x₂ 1` recovers the Choi
matrix entry `Φ.choi (x₁, y₁) (x₂, y₂)`. -/
theorem apply_single_one (Φ : QuantumChannel m n) (x₁ x₂ : m) (y₁ y₂ : n) :
    Φ.apply (Matrix.single x₁ x₂ 1) y₁ y₂ = Φ.choi (x₁, y₁) (x₂, y₂) := by
  rw [apply_apply, Finset.sum_eq_single x₁]
  · rw [Finset.sum_eq_single x₂]
    · simp
    · intro b _ hb; simp [hb.symm]
    · intro h; exact (h (Finset.mem_univ _)).elim
  · intro a _ ha
    exact Finset.sum_eq_zero fun b _ ↦ by simp [ha.symm]
  · intro h; exact (h (Finset.mem_univ _)).elim

/-- Two quantum channels are equal whenever they agree on every input matrix. -/
@[ext]
theorem ext_apply {Φ Ψ : QuantumChannel m n} (h : ∀ ρ, Φ.apply ρ = Ψ.apply ρ) : Φ = Ψ := by
  refine QuantumChannel.ext ?_
  ext ⟨x₁, y₁⟩ ⟨x₂, y₂⟩
  simpa only [apply_single_one] using congr_fun₂ (h (Matrix.single x₁ x₂ 1)) y₁ y₂

/-- A quantum channel preserves matrix trace. -/
@[simp]
theorem trace_apply (Φ : QuantumChannel m n) (ρ : Matrix m m ℂ) :
    (Φ.apply ρ).trace = ρ.trace := by
  rw [Matrix.trace, Matrix.trace]
  simp only [Matrix.diag_apply, apply_apply]
  rw [Finset.sum_comm]
  have h1 : (∑ x₁ : m, ∑ y : n, ∑ x₂ : m, Φ.choi (x₁, y) (x₂, y) * ρ x₁ x₂) =
      ∑ x₁ : m, ∑ x₂ : m, (∑ y : n, Φ.choi (x₁, y) (x₂, y)) * ρ x₁ x₂ := by
    refine Finset.sum_congr rfl fun x₁ _ ↦ ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun x₂ _ ↦ (Finset.sum_mul _ _ _).symm
  have htr : ∀ x₁ x₂ : m, (∑ y : n, Φ.choi (x₁, y) (x₂, y)) = (1 : Matrix m m ℂ) x₁ x₂ := by
    intro x₁ x₂
    simpa [Matrix.partialTraceRight_apply] using congr_fun₂ Φ.tracePreserving x₁ x₂
  rw [h1]
  simp_rw [htr, Matrix.one_apply]
  refine Finset.sum_congr rfl fun x₁ _ ↦ ?_
  rw [Finset.sum_eq_single x₁]
  · simp
  · intro x₂ _ hx₂; simp [hx₂.symm]
  · intro h; exact (h (Finset.mem_univ _)).elim

/-- Canonical Kraus operators of `Φ : QuantumChannel m n` indexed by `m × n`, obtained from the
spectral decomposition of `Φ.choi`. -/
def krausOp (Φ : QuantumChannel m n) (k : m × n) : Matrix n m ℂ :=
  Matrix.of fun y x ↦
    ((Real.sqrt (Φ.posSemidef.1.eigenvalues k) : ℝ) : ℂ) *
      (Φ.posSemidef.1.eigenvectorUnitary : Matrix (m × n) (m × n) ℂ) (x, y) k

/-- Definitional expansion of `QuantumChannel.krausOp`. -/
theorem krausOp_def (Φ : QuantumChannel m n) (k : m × n) :
    Φ.krausOp k = Matrix.of fun y x ↦
      ((Real.sqrt (Φ.posSemidef.1.eigenvalues k) : ℝ) : ℂ) *
        (Φ.posSemidef.1.eigenvectorUnitary : Matrix (m × n) (m × n) ℂ) (x, y) k := by
  rfl

/-- Entrywise evaluation of `QuantumChannel.krausOp`. -/
@[simp, grind =]
theorem krausOp_apply (Φ : QuantumChannel m n) (k : m × n) (y : n) (x : m) :
    Φ.krausOp k y x = ((Real.sqrt (Φ.posSemidef.1.eigenvalues k) : ℝ) : ℂ) *
      (Φ.posSemidef.1.eigenvectorUnitary : Matrix (m × n) (m × n) ℂ) (x, y) k := by
  rfl

private lemma ofReal_sqrt_mul_star_ofReal_sqrt {r : ℝ} (hr : 0 ≤ r) :
    ((Real.sqrt r : ℝ) : ℂ) * star ((Real.sqrt r : ℝ) : ℂ) = (r : ℂ) := by
  rw [RCLike.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt hr]

private lemma choi_eq_sum_krausOp (Φ : QuantumChannel m n) (x₁ x₂ : m) (y₁ y₂ : n) :
    Φ.choi (x₁, y₁) (x₂, y₂) = ∑ k : m × n, Φ.krausOp k y₁ x₁ * star (Φ.krausOp k y₂ x₂) := by
  rw [Φ.posSemidef.1.apply_eq_sum_eigenvalues]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hsq := ofReal_sqrt_mul_star_ofReal_sqrt (Φ.posSemidef.eigenvalues_nonneg k)
  simp only [krausOp_apply, star_mul, RCLike.ofReal_eq_complex_ofReal]
  linear_combination
    (Φ.posSemidef.1.eigenvectorUnitary : Matrix (m × n) (m × n) ℂ) (x₁, y₁) k *
      star ((Φ.posSemidef.1.eigenvectorUnitary : Matrix (m × n) (m × n) ℂ) (x₂, y₂) k) *
      hsq.symm

/-- Kraus representation of `Φ.apply ρ` in terms of `Φ.krausOp`. -/
theorem apply_eq_sum_krausOp (Φ : QuantumChannel m n) (ρ : Matrix m m ℂ) :
    Φ.apply ρ = ∑ k : m × n, Φ.krausOp k * ρ * (Φ.krausOp k)ᴴ := by
  ext y₁ y₂
  simp only [apply_apply, choi_eq_sum_krausOp, Matrix.sum_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply]
  calc (∑ x₁ : m, ∑ x₂ : m,
          (∑ k : m × n, Φ.krausOp k y₁ x₁ * star (Φ.krausOp k y₂ x₂)) * ρ x₁ x₂)
      = ∑ x₁ : m, ∑ k : m × n, ∑ x₂ : m,
          Φ.krausOp k y₁ x₁ * ρ x₁ x₂ * star (Φ.krausOp k y₂ x₂) := by
          refine Finset.sum_congr rfl fun x₁ _ ↦ ?_
          simp only [Finset.sum_mul]; rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun x₂ _ ↦ by ring
    _ = ∑ k : m × n, ∑ x₂ : m,
          (∑ x₁ : m, Φ.krausOp k y₁ x₁ * ρ x₁ x₂) * star (Φ.krausOp k y₂ x₂) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun x₂ _ ↦ (Finset.sum_mul _ _ _).symm

/-- The canonical Kraus operators of `Φ` satisfy `∑ k, (krausOp k)ᴴ * krausOp k = 1`. -/
theorem sum_conjTranspose_mul_krausOp (Φ : QuantumChannel m n) :
    ∑ k : m × n, (Φ.krausOp k)ᴴ * Φ.krausOp k = 1 := by
  ext x₂ x₁
  have htr : (∑ y : n, Φ.choi (x₁, y) (x₂, y)) = (1 : Matrix m m ℂ) x₁ x₂ := by
    simpa [Matrix.partialTraceRight_apply] using congr_fun₂ Φ.tracePreserving x₁ x₂
  simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
  rw [Finset.sum_comm]
  have hsum : (∑ y : n, ∑ k : m × n, star (Φ.krausOp k y x₂) * Φ.krausOp k y x₁) =
      ∑ y : n, Φ.choi (x₁, y) (x₂, y) := by
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [choi_eq_sum_krausOp]
    exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
  rw [hsum, htr, Matrix.one_apply, Matrix.one_apply]
  by_cases h : x₁ = x₂
  · subst h; simp
  · simp [h, mt Eq.symm h]

/-- A quantum channel preserves positive semidefiniteness. -/
theorem posSemidef_apply (Φ : QuantumChannel m n) {ρ : Matrix m m ℂ} (hρ : ρ.PosSemidef) :
    (Φ.apply ρ).PosSemidef := by
  rw [Φ.apply_eq_sum_krausOp]
  exact Matrix.posSemidef_sum _ fun k _ ↦ hρ.mul_mul_conjTranspose_same (Φ.krausOp k)

/-- A quantum channel preserves Hermiticity. -/
theorem isHermitian_apply (Φ : QuantumChannel m n) {ρ : Matrix m m ℂ} (hρ : ρ.IsHermitian) :
    (Φ.apply ρ).IsHermitian := by
  rw [Φ.apply_eq_sum_krausOp, Matrix.IsHermitian, Matrix.conjTranspose_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hρ.eq,
    Matrix.mul_assoc]

/-- A quantum channel maps density matrices to density matrices. -/
theorem isDensityMatrix_apply (Φ : QuantumChannel m n) {ρ : Matrix m m ℂ}
    (hρ : ρ.IsDensityMatrix) : (Φ.apply ρ).IsDensityMatrix :=
  Matrix.isDensityMatrix_iff.mpr
    ⟨Φ.posSemidef_apply hρ.posSemidef, (Φ.trace_apply ρ).trans hρ.trace⟩

/-- Construct a quantum channel from an arbitrary finite family of Kraus operators `{Eᵤ}` with
`∑ u, Eᵤᴴ * Eᵤ = 1`. -/
def ofKraus {κ : Type*} [Fintype κ] (E : κ → Matrix n m ℂ)
    (hE : ∑ u : κ, (E u)ᴴ * E u = 1) : QuantumChannel m n where
  choi := Matrix.of fun p q ↦ ∑ u : κ, E u p.2 p.1 * star (E u q.2 q.1)
  posSemidef := by
    let M : Matrix κ (m × n) ℂ := Matrix.of fun u p ↦ star (E u p.2 p.1)
    have hM : Mᴴ * M = Matrix.of fun p q ↦ ∑ u : κ, E u p.2 p.1 * star (E u q.2 q.1) := by
      ext p q; simp [M, Matrix.mul_apply]
    rw [← hM]
    exact Matrix.posSemidef_conjTranspose_mul_self M
  tracePreserving := by
    ext x₁ x₂
    have h := congr_fun₂ hE x₂ x₁
    simp only [Matrix.partialTraceRight_apply, Matrix.of_apply, Matrix.sum_apply,
      Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] at h ⊢
    rw [Finset.sum_comm]
    have heq : (∑ u : κ, ∑ y : n, E u y x₁ * star (E u y x₂)) =
        ∑ u : κ, ∑ y : n, star (E u y x₂) * E u y x₁ :=
      Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun y _ ↦ mul_comm _ _
    rw [heq, h]
    by_cases hx : x₁ = x₂
    · subst hx; simp
    · simp [hx, mt Eq.symm hx]

/-- Definitional expansion of the Choi matrix of `QuantumChannel.ofKraus`. -/
theorem ofKraus_def {κ : Type*} [Fintype κ] (E : κ → Matrix n m ℂ)
    (hE : ∑ u : κ, (E u)ᴴ * E u = 1) :
    (ofKraus E hE).choi = Matrix.of fun p q ↦ ∑ u : κ, E u p.2 p.1 * star (E u q.2 q.1) := by
  rfl

/-- Entrywise evaluation of the Choi matrix of `QuantumChannel.ofKraus`. -/
@[simp, grind =]
theorem choi_ofKraus_apply {κ : Type*} [Fintype κ] (E : κ → Matrix n m ℂ)
    (hE : ∑ u : κ, (E u)ᴴ * E u = 1) (p q : m × n) :
    (ofKraus E hE).choi p q = ∑ u : κ, E u p.2 p.1 * star (E u q.2 q.1) := by
  rfl

/-- Applying `QuantumChannel.ofKraus E hE` to `ρ` evaluates to `∑ u, E u * ρ * (E u)ᴴ`. -/
@[simp, grind =]
theorem ofKraus_apply {κ : Type*} [Fintype κ] (E : κ → Matrix n m ℂ)
    (hE : ∑ u : κ, (E u)ᴴ * E u = 1) (ρ : Matrix m m ℂ) :
    (ofKraus E hE).apply ρ = ∑ u : κ, E u * ρ * (E u)ᴴ := by
  ext y₁ y₂
  simp only [apply_apply, choi_ofKraus_apply, Matrix.sum_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply]
  calc (∑ x₁ : m, ∑ x₂ : m,
          (∑ u : κ, E u y₁ x₁ * star (E u y₂ x₂)) * ρ x₁ x₂)
      = ∑ x₁ : m, ∑ u : κ, ∑ x₂ : m,
          E u y₁ x₁ * ρ x₁ x₂ * star (E u y₂ x₂) := by
          refine Finset.sum_congr rfl fun x₁ _ ↦ ?_
          simp only [Finset.sum_mul]; rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun x₂ _ ↦ by ring
    _ = ∑ u : κ, ∑ x₂ : m,
          (∑ x₁ : m, E u y₁ x₁ * ρ x₁ x₂) * star (E u y₂ x₂) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun x₂ _ ↦ (Finset.sum_mul _ _ _).symm

/-- Every quantum channel equals `ofKraus` applied to its canonical Kraus operators. -/
theorem eq_ofKraus_krausOp (Φ : QuantumChannel m n) :
    Φ = ofKraus Φ.krausOp Φ.sum_conjTranspose_mul_krausOp :=
  ext_apply fun ρ ↦ (Φ.apply_eq_sum_krausOp ρ).trans (ofKraus_apply _ _ ρ).symm

end Basic

/-! ### Identity, Composition, Tensor Extension, and Stinespring Dilation -/

section Combinators

/-- The identity quantum channel on `Matrix m m ℂ`. -/
def id (m : Type*) [Fintype m] [DecidableEq m] : QuantumChannel m m :=
  ofKraus (fun _ : Unit ↦ (1 : Matrix m m ℂ)) (by simp)

/-- Definitional expansion of `QuantumChannel.id`. -/
theorem id_def (m : Type*) [Fintype m] [DecidableEq m] :
    QuantumChannel.id m = ofKraus (fun _ : Unit ↦ (1 : Matrix m m ℂ)) (by simp) := by
  rfl

/-- Applying the identity quantum channel leaves every matrix unchanged. -/
@[simp, grind =]
theorem id_apply {m : Type*} [Fintype m] [DecidableEq m] (ρ : Matrix m m ℂ) :
    (QuantumChannel.id m).apply ρ = ρ := by
  rw [id_def, ofKraus_apply]
  simp

/-- Product Kraus families of two trace-preserving families remain trace-preserving. -/
theorem sum_conjTranspose_mul_prod {m n p κ ι : Type*} [DecidableEq m]
    [Fintype n] [DecidableEq n] [Fintype p] [Fintype κ] [Fintype ι]
    {F : ι → Matrix p n ℂ} {E : κ → Matrix n m ℂ}
    (hF : ∑ a : ι, (F a)ᴴ * F a = 1) (hE : ∑ b : κ, (E b)ᴴ * E b = 1) :
    ∑ ab : ι × κ, (F ab.1 * E ab.2)ᴴ * (F ab.1 * E ab.2) = 1 := by
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  have hinner : ∀ b : κ,
      (∑ a : ι, (F a * E b)ᴴ * (F a * E b)) = (E b)ᴴ * E b := fun b ↦ by
    have hassoc : ∀ a : ι, (F a * E b)ᴴ * (F a * E b) =
        (E b)ᴴ * ((F a)ᴴ * F a) * E b := fun a ↦ by
      rw [Matrix.conjTranspose_mul]
      simp only [Matrix.mul_assoc]
    rw [Finset.sum_congr rfl fun a _ ↦ hassoc a]
    rw [← Matrix.sum_mul, ← Matrix.mul_sum, hF, Matrix.mul_one]
  rw [Finset.sum_congr rfl fun b _ ↦ hinner b, hE]

/-- Trace-preservation identity for composed canonical Kraus operators. -/
theorem sum_conjTranspose_mul_krausOp_comp {m n p : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] [Fintype p] [DecidableEq p]
    (Ψ : QuantumChannel n p) (Φ : QuantumChannel m n) :
    ∑ ab : (n × p) × (m × n),
      (Ψ.krausOp ab.1 * Φ.krausOp ab.2)ᴴ * (Ψ.krausOp ab.1 * Φ.krausOp ab.2) = 1 :=
  sum_conjTranspose_mul_prod Ψ.sum_conjTranspose_mul_krausOp Φ.sum_conjTranspose_mul_krausOp

/-- Sequential composition `Ψ ∘ Φ` of two quantum channels `Φ : m → n` and `Ψ : n → p`. -/
def comp {m n p : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    [Fintype p] [DecidableEq p] (Ψ : QuantumChannel n p) (Φ : QuantumChannel m n) :
    QuantumChannel m p :=
  ofKraus (fun ab : (n × p) × (m × n) ↦ Ψ.krausOp ab.1 * Φ.krausOp ab.2)
    (sum_conjTranspose_mul_krausOp_comp Ψ Φ)

/-- Definitional expansion of `QuantumChannel.comp`. -/
theorem comp_def {m n p : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    [Fintype p] [DecidableEq p] (Ψ : QuantumChannel n p) (Φ : QuantumChannel m n) :
    Ψ.comp Φ = ofKraus (fun ab : (n × p) × (m × n) ↦ Ψ.krausOp ab.1 * Φ.krausOp ab.2)
      (sum_conjTranspose_mul_krausOp_comp Ψ Φ) := by
  rfl

/-- Applying `Ψ.comp Φ` equals applying `Φ` followed by `Ψ`. -/
@[simp, grind =]
theorem comp_apply {m n p : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    [Fintype p] [DecidableEq p] (Ψ : QuantumChannel n p) (Φ : QuantumChannel m n)
    (ρ : Matrix m m ℂ) : (Ψ.comp Φ).apply ρ = Ψ.apply (Φ.apply ρ) := by
  rw [comp_def, ofKraus_apply, Fintype.sum_prod_type]
  rw [Ψ.apply_eq_sum_krausOp, Φ.apply_eq_sum_krausOp]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc]

/-- Composing two `ofKraus` channels yields `ofKraus` of the pairwise product Kraus operators. -/
theorem ofKraus_comp_ofKraus {m n p κ ι : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] [Fintype p] [DecidableEq p] [Fintype κ] [Fintype ι]
    (F : ι → Matrix p n ℂ) (hF : ∑ a : ι, (F a)ᴴ * F a = 1)
    (E : κ → Matrix n m ℂ) (hE : ∑ b : κ, (E b)ᴴ * E b = 1) :
    (ofKraus F hF).comp (ofKraus E hE) =
      ofKraus (fun ab : ι × κ ↦ F ab.1 * E ab.2) (sum_conjTranspose_mul_prod hF hE) := by
  refine ext_apply fun ρ ↦ ?_
  rw [comp_apply, ofKraus_apply, ofKraus_apply, ofKraus_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc]

/-- Right composition with the identity channel is the identity. -/
@[simp]
theorem comp_id {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (Φ : QuantumChannel m n) : Φ.comp (QuantumChannel.id m) = Φ :=
  ext_apply fun ρ ↦ by simp

/-- Left composition with the identity channel is the identity. -/
@[simp]
theorem id_comp {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (Φ : QuantumChannel m n) : (QuantumChannel.id n).comp Φ = Φ :=
  ext_apply fun ρ ↦ by simp

/-- Sequential composition of quantum channels is associative. -/
theorem comp_assoc {m n p q : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    [Fintype p] [DecidableEq p] [Fintype q] [DecidableEq q]
    (Θ : QuantumChannel p q) (Ψ : QuantumChannel n p) (Φ : QuantumChannel m n) :
    (Θ.comp Ψ).comp Φ = Θ.comp (Ψ.comp Φ) :=
  ext_apply fun ρ ↦ by simp

/-- Trace-preservation identity for left-tensored canonical Kraus operators. -/
theorem sum_conjTranspose_mul_krausOp_tensorLeft (k : Type*) [Fintype k] [DecidableEq k]
    {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (Φ : QuantumChannel m n) :
    ∑ u : m × n, ((1 : Matrix k k ℂ) ⊗ₖ Φ.krausOp u)ᴴ *
      ((1 : Matrix k k ℂ) ⊗ₖ Φ.krausOp u) = 1 := by
  ext ⟨a₁, x₁⟩ ⟨a₂, x₂⟩
  simp only [Matrix.sum_apply, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
    ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.kronecker_apply, Matrix.one_apply]
  rw [← Finset.mul_sum]
  have hsum := congr_fun₂ Φ.sum_conjTranspose_mul_krausOp x₁ x₂
  simp only [Matrix.sum_apply, Matrix.one_apply] at hsum
  rw [hsum]
  by_cases ha : a₁ = a₂ <;> by_cases hx : x₁ = x₂ <;> simp [ha, hx]

/-- Tensor product `id_k ⊗ Φ` of the identity channel on `k` with a quantum channel
`Φ : QuantumChannel m n`. -/
def tensorLeft (k : Type*) [Fintype k] [DecidableEq k] {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (Φ : QuantumChannel m n) : QuantumChannel (k × m) (k × n) :=
  ofKraus (fun u : m × n ↦ (1 : Matrix k k ℂ) ⊗ₖ Φ.krausOp u)
    (sum_conjTranspose_mul_krausOp_tensorLeft k Φ)

/-- Definitional expansion of `QuantumChannel.tensorLeft`. -/
theorem tensorLeft_def (k : Type*) [Fintype k] [DecidableEq k] {m n : Type*}
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] (Φ : QuantumChannel m n) :
    Φ.tensorLeft k = ofKraus (fun u : m × n ↦ (1 : Matrix k k ℂ) ⊗ₖ Φ.krausOp u)
      (sum_conjTranspose_mul_krausOp_tensorLeft k Φ) := by
  rfl

private lemma kronecker_one_conj_apply {k m n : Type*} [Fintype k] [DecidableEq k] [Fintype m]
    (E : Matrix n m ℂ) (τ : Matrix (k × m) (k × m) ℂ) (a₁ : k) (y₁ : n) (a₂ : k) (y₂ : n) :
    (((1 : Matrix k k ℂ) ⊗ₖ E) * τ * ((1 : Matrix k k ℂ) ⊗ₖ E)ᴴ) (a₁, y₁) (a₂, y₂) =
      ∑ x₁ : m, ∑ x₂ : m, E y₁ x₁ * star (E y₂ x₂) * τ (a₁, x₁) (a₂, x₂) := by
  simp only [Matrix.mul_apply, Matrix.kronecker_apply, Matrix.one_apply,
    Matrix.conjTranspose_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single a₂]
  · simp only [↓reduceIte, one_mul]
    have hleft : ∀ x₂ : m,
        (∑ b₁ : k, ∑ x₁ : m,
          (if a₁ = b₁ then (1 : ℂ) else 0) * E y₁ x₁ * τ (b₁, x₁) (a₂, x₂)) =
        ∑ x₁ : m, E y₁ x₁ * τ (a₁, x₁) (a₂, x₂) := fun x₂ ↦ by
      rw [Finset.sum_eq_single a₁]
      · simp
      · intro b₁ _ hb₁; simp [hb₁.symm]
      · intro h; exact (h (Finset.mem_univ _)).elim
    simp_rw [hleft, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun x₁ _ ↦ Finset.sum_congr rfl fun x₂ _ ↦ by ring
  · intro b₂ _ hb₂
    exact Finset.sum_eq_zero fun x₂ _ ↦ by simp [hb₂.symm]
  · intro h; exact (h (Finset.mem_univ _)).elim

/-- Entrywise evaluation of `(Φ.tensorLeft k).apply τ`. -/
@[grind =]
theorem tensorLeft_apply (k : Type*) [Fintype k] [DecidableEq k] {m n : Type*}
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] (Φ : QuantumChannel m n)
    (τ : Matrix (k × m) (k × m) ℂ) (a₁ : k) (y₁ : n) (a₂ : k) (y₂ : n) :
    (Φ.tensorLeft k).apply τ (a₁, y₁) (a₂, y₂) =
      ∑ x₁ : m, ∑ x₂ : m, Φ.choi (x₁, y₁) (x₂, y₂) * τ (a₁, x₁) (a₂, x₂) := by
  rw [tensorLeft_def, ofKraus_apply, Matrix.sum_apply]
  have hsum : (∑ u : m × n,
      (((1 : Matrix k k ℂ) ⊗ₖ Φ.krausOp u) * τ * ((1 : Matrix k k ℂ) ⊗ₖ Φ.krausOp u)ᴴ)
        (a₁, y₁) (a₂, y₂)) =
      ∑ u : m × n, ∑ x₁ : m, ∑ x₂ : m,
        Φ.krausOp u y₁ x₁ * star (Φ.krausOp u y₂ x₂) * τ (a₁, x₁) (a₂, x₂) :=
    Finset.sum_congr rfl fun u _ ↦ kronecker_one_conj_apply (Φ.krausOp u) τ a₁ y₁ a₂ y₂
  rw [hsum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun x₁ _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x₂ _ ↦ ?_
  rw [← Finset.sum_mul, ← choi_eq_sum_krausOp]

/-- Kraus action of `((ofKraus E hE).tensorLeft k).apply τ` via `1 ⊗ₖ E u`. -/
@[simp, grind =]
theorem tensorLeft_ofKraus_apply (k : Type*) [Fintype k] [DecidableEq k]
    {m n κ : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] [Fintype κ]
    (E : κ → Matrix n m ℂ) (hE : ∑ u : κ, (E u)ᴴ * E u = 1)
    (τ : Matrix (k × m) (k × m) ℂ) :
    ((ofKraus E hE).tensorLeft k).apply τ =
      ∑ u : κ, ((1 : Matrix k k ℂ) ⊗ₖ E u) * τ * ((1 : Matrix k k ℂ) ⊗ₖ E u)ᴴ := by
  ext ⟨a₁, y₁⟩ ⟨a₂, y₂⟩
  rw [tensorLeft_apply, Matrix.sum_apply]
  have hrhs : (∑ u : κ,
      (((1 : Matrix k k ℂ) ⊗ₖ E u) * τ * ((1 : Matrix k k ℂ) ⊗ₖ E u)ᴴ) (a₁, y₁) (a₂, y₂)) =
      ∑ u : κ, ∑ x₁ : m, ∑ x₂ : m, E u y₁ x₁ * star (E u y₂ x₂) * τ (a₁, x₁) (a₂, x₂) :=
    Finset.sum_congr rfl fun u _ ↦ kronecker_one_conj_apply (E u) τ a₁ y₁ a₂ y₂
  rw [hrhs]
  simp only [choi_ofKraus_apply]
  calc (∑ x₁ : m, ∑ x₂ : m, (∑ u : κ, E u y₁ x₁ * star (E u y₂ x₂)) * τ (a₁, x₁) (a₂, x₂))
      = ∑ x₁ : m, ∑ u : κ, ∑ x₂ : m, E u y₁ x₁ * star (E u y₂ x₂) * τ (a₁, x₁) (a₂, x₂) := by
          refine Finset.sum_congr rfl fun x₁ _ ↦ ?_
          rw [Finset.sum_congr rfl fun x₂ _ ↦ Finset.sum_mul _ _ _]
          rw [Finset.sum_comm]
    _ = ∑ u : κ, ∑ x₁ : m, ∑ x₂ : m, E u y₁ x₁ * star (E u y₂ x₂) * τ (a₁, x₁) (a₂, x₂) :=
          Finset.sum_comm

/-- Tensoring the identity channel on `m` with the left identity on `k` yields the identity
channel on `k × m`. -/
@[simp]
theorem tensorLeft_id (k m : Type*) [Fintype k] [DecidableEq k] [Fintype m] [DecidableEq m] :
    (QuantumChannel.id m).tensorLeft k = QuantumChannel.id (k × m) := by
  refine ext_apply fun τ ↦ ?_
  rw [id_apply, id_def, tensorLeft_ofKraus_apply]
  simp

/-- Left-identity tensoring distributes functorially over channel composition. -/
@[simp]
theorem tensorLeft_comp (k : Type*) [Fintype k] [DecidableEq k] {m n p : Type*}
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] [Fintype p] [DecidableEq p]
    (Ψ : QuantumChannel n p) (Φ : QuantumChannel m n) :
    (Ψ.comp Φ).tensorLeft k = (Ψ.tensorLeft k).comp (Φ.tensorLeft k) := by
  refine ext_apply fun τ ↦ ?_
  rw [comp_apply, comp_def, tensorLeft_ofKraus_apply, tensorLeft_def, tensorLeft_def,
    ofKraus_apply, ofKraus_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  have hk : ((1 : Matrix k k ℂ) ⊗ₖ (Ψ.krausOp a * Φ.krausOp b)) =
      ((1 : Matrix k k ℂ) ⊗ₖ Ψ.krausOp a) * ((1 : Matrix k k ℂ) ⊗ₖ Φ.krausOp b) := by
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]
  rw [hk, Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc]

/-- Partial trace over the auxiliary left system commutes with `id_k ⊗ Φ`. -/
@[simp]
theorem partialTraceLeft_tensorLeft (k : Type*) [Fintype k] [DecidableEq k] {m n : Type*}
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] (Φ : QuantumChannel m n)
    (τ : Matrix (k × m) (k × m) ℂ) :
    ((Φ.tensorLeft k).apply τ).partialTraceLeft = Φ.apply τ.partialTraceLeft := by
  ext y₁ y₂
  rw [Matrix.partialTraceLeft_apply, apply_apply]
  simp_rw [tensorLeft_apply, Matrix.partialTraceLeft_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x₁ _ ↦ ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun x₂ _ ↦ (Finset.mul_sum _ _ _).symm

/-- Partial trace over the channel output after `id_k ⊗ Φ` equals the right partial trace of
`τ`. -/
@[simp]
theorem partialTraceRight_tensorLeft (k : Type*) [Fintype k] [DecidableEq k] {m n : Type*}
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] (Φ : QuantumChannel m n)
    (τ : Matrix (k × m) (k × m) ℂ) :
    ((Φ.tensorLeft k).apply τ).partialTraceRight = τ.partialTraceRight := by
  ext a₁ a₂
  rw [Matrix.partialTraceRight_apply, Matrix.partialTraceRight_apply]
  simp_rw [tensorLeft_apply]
  rw [Finset.sum_comm]
  have h1 : (∑ x₁ : m, ∑ y : n, ∑ x₂ : m, Φ.choi (x₁, y) (x₂, y) * τ (a₁, x₁) (a₂, x₂)) =
      ∑ x₁ : m, ∑ x₂ : m, (∑ y : n, Φ.choi (x₁, y) (x₂, y)) * τ (a₁, x₁) (a₂, x₂) := by
    refine Finset.sum_congr rfl fun x₁ _ ↦ ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun x₂ _ ↦ (Finset.sum_mul _ _ _).symm
  have htr : ∀ x₁ x₂ : m, (∑ y : n, Φ.choi (x₁, y) (x₂, y)) = (1 : Matrix m m ℂ) x₁ x₂ := by
    intro x₁ x₂
    simpa [Matrix.partialTraceRight_apply] using congr_fun₂ Φ.tracePreserving x₁ x₂
  rw [h1]
  simp_rw [htr, Matrix.one_apply]
  refine Finset.sum_congr rfl fun x₁ _ ↦ ?_
  rw [Finset.sum_eq_single x₁]
  · simp
  · intro x₂ _ hx₂; simp [hx₂.symm]
  · intro h; exact (h (Finset.mem_univ _)).elim

/-- Canonical Stinespring dilation isometry `V : Matrix ((m × n) × n) m ℂ` of a quantum channel
`Φ`, coupling the output system `n` to an environment `m × n` via `Φ.krausOp`. -/
def stinespringIso {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (Φ : QuantumChannel m n) : Matrix ((m × n) × n) m ℂ :=
  Matrix.of fun ky x ↦ Φ.krausOp ky.1 ky.2 x

/-- Definitional expansion of `QuantumChannel.stinespringIso`. -/
theorem stinespringIso_def {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (Φ : QuantumChannel m n) :
    Φ.stinespringIso = Matrix.of fun ky x ↦ Φ.krausOp ky.1 ky.2 x := by
  rfl

/-- Entrywise evaluation of `QuantumChannel.stinespringIso`. -/
@[simp, grind =]
theorem stinespringIso_apply {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (Φ : QuantumChannel m n) (k : m × n) (y : n) (x : m) :
    Φ.stinespringIso (k, y) x = Φ.krausOp k y x := by
  rfl

/-- The canonical Stinespring matrix of a quantum channel is an isometry: `Vᴴ * V = 1`. -/
@[simp]
theorem conjTranspose_mul_stinespringIso {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (Φ : QuantumChannel m n) :
    (Φ.stinespringIso)ᴴ * Φ.stinespringIso = 1 := by
  ext x₁ x₂
  simpa only [Matrix.mul_apply, Matrix.conjTranspose_apply, stinespringIso_apply,
    Fintype.sum_prod_type, Matrix.sum_apply] using
      congr_fun₂ Φ.sum_conjTranspose_mul_krausOp x₁ x₂

/-- Tracing out the Stinespring environment `m × n` recovers the channel output `Φ.apply ρ`. -/
@[simp]
theorem partialTraceLeft_stinespringIso_conj {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (Φ : QuantumChannel m n) (ρ : Matrix m m ℂ) :
    (Φ.stinespringIso * ρ * (Φ.stinespringIso)ᴴ).partialTraceLeft = Φ.apply ρ := by
  ext y₁ y₂
  rw [Φ.apply_eq_sum_krausOp]
  simp only [Matrix.partialTraceLeft_apply, Matrix.sum_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply, stinespringIso_apply]

end Combinators

end QuantumChannel

/-! ### Maximally Entangled Bell State and Schumacher Entanglement Fidelity -/

/-- Maximally entangled Bell state `|Φ_m⁺⟩⟨Φ_m⁺|` on `m × m` with entries
`(card m)⁻¹ δ_{x₁, y₁} δ_{x₂, y₂}` (SI Eq. S5). -/
def bellState (m : Type*) [Fintype m] [DecidableEq m] : Matrix (m × m) (m × m) ℂ :=
  Matrix.of fun p₁ p₂ ↦ if p₁.1 = p₁.2 ∧ p₂.1 = p₂.2 then (Fintype.card m : ℂ)⁻¹ else 0

/-- Definitional expansion of `bellState`. -/
theorem bellState_def (m : Type*) [Fintype m] [DecidableEq m] :
    bellState m = Matrix.of fun p₁ p₂ ↦
      if p₁.1 = p₁.2 ∧ p₂.1 = p₂.2 then (Fintype.card m : ℂ)⁻¹ else 0 := by
  rfl

/-- Entrywise evaluation of `bellState`. -/
@[simp, grind =]
theorem bellState_apply {m : Type*} [Fintype m] [DecidableEq m] (x₁ y₁ x₂ y₂ : m) :
    bellState m (x₁, y₁) (x₂, y₂) =
      if x₁ = y₁ ∧ x₂ = y₂ then (Fintype.card m : ℂ)⁻¹ else 0 := by
  rfl

/-- On a nonempty finite type `m`, `bellState m` is a density matrix. -/
theorem isDensityMatrix_bellState {m : Type*} [Fintype m] [DecidableEq m] [Nonempty m] :
    (bellState m).IsDensityMatrix := by
  let w : Matrix Unit (m × m) ℂ :=
    Matrix.of fun _ p ↦ if p.1 = p.2 then (((Real.sqrt (Fintype.card m))⁻¹ : ℝ) : ℂ) else 0
  have hsq : (((Real.sqrt (Fintype.card m))⁻¹ : ℝ) : ℂ) *
      (((Real.sqrt (Fintype.card m))⁻¹ : ℝ) : ℂ) = (Fintype.card m : ℂ)⁻¹ := by
    rw [← Complex.ofReal_mul, ← mul_inv,
      Real.mul_self_sqrt (Nat.cast_nonneg _), Complex.ofReal_inv, Complex.ofReal_natCast]
  have hw : wᴴ * w = bellState m := by
    ext ⟨x₁, y₁⟩ ⟨x₂, y₂⟩
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, bellState_apply,
      Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton, w, Matrix.of_apply]
    by_cases h1 : x₁ = y₁ <;> by_cases h2 : x₂ = y₂
    · simp only [h1, h2, ↓reduceIte, RCLike.star_def, Complex.conj_ofReal]
      exact hsq
    · simp [h1, h2]
    · simp [h1, h2]
    · simp [h1, h2]
  rw [Matrix.isDensityMatrix_iff]
  refine ⟨by rw [← hw]; exact Matrix.posSemidef_conjTranspose_mul_self w, ?_⟩
  rw [Matrix.trace]
  simp only [Matrix.diag_apply, bellState_apply, and_self, Fintype.sum_prod_type]
  have hrow : ∀ x : m,
      (∑ y : m, if x = y then (Fintype.card m : ℂ)⁻¹ else 0) =
        (Fintype.card m : ℂ)⁻¹ := fun x ↦ by
    rw [Finset.sum_eq_single x]
    · simp
    · intro y _ hxy; simp [hxy.symm]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hne : (Fintype.card m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp_rw [hrow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_inv_cancel₀ hne]

/-- Right partial trace of `bellState m` yields the maximally mixed state `(card m)⁻¹ • 1`. -/
@[simp]
theorem partialTraceRight_bellState {m : Type*} [Fintype m] [DecidableEq m] :
    (bellState m).partialTraceRight = (Fintype.card m : ℝ)⁻¹ • (1 : Matrix m m ℂ) := by
  ext x₁ x₂
  simp only [Matrix.partialTraceRight_apply, bellState_apply, Matrix.smul_apply, Matrix.one_apply,
    RCLike.real_smul_eq_coe_mul, RCLike.ofReal_inv, RCLike.ofReal_natCast]
  by_cases h : x₁ = x₂
  · subst h
    rw [Finset.sum_eq_single x₁]
    · simp
    · intro y _ hxy; simp [hxy.symm]
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  · simp only [h, ↓reduceIte, mul_zero]
    exact Finset.sum_eq_zero fun y _ ↦ by
      split_ifs with hy
      · exact (h (hy.1.trans hy.2.symm)).elim
      · rfl

/-- Left partial trace of `bellState m` yields the maximally mixed state `(card m)⁻¹ • 1`. -/
@[simp]
theorem partialTraceLeft_bellState {m : Type*} [Fintype m] [DecidableEq m] :
    (bellState m).partialTraceLeft = (Fintype.card m : ℝ)⁻¹ • (1 : Matrix m m ℂ) := by
  ext y₁ y₂
  simp only [Matrix.partialTraceLeft_apply, bellState_apply, Matrix.smul_apply, Matrix.one_apply,
    RCLike.real_smul_eq_coe_mul, RCLike.ofReal_inv, RCLike.ofReal_natCast]
  by_cases h : y₁ = y₂
  · subst h
    rw [Finset.sum_eq_single y₁]
    · simp
    · intro x _ hxy; simp [hxy]
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  · simp only [h, ↓reduceIte, mul_zero]
    exact Finset.sum_eq_zero fun x _ ↦ by
      split_ifs with hx
      · exact (h (hx.1.symm.trans hx.2)).elim
      · rfl

namespace QuantumChannel

/-- Schumacher channel entanglement fidelity `F_e(I / K, Φ) = Tr(|Φ⁺⟩⟨Φ⁺| (I ⊗ Φ)(|Φ⁺⟩⟨Φ⁺|))`
with respect to the maximally mixed input state on `m` (SI Eq. S4). -/
def entanglementFidelity {m : Type*} [Fintype m] [DecidableEq m] (Φ : QuantumChannel m m) : ℝ :=
  RCLike.re (bellState m * (Φ.tensorLeft m).apply (bellState m)).trace

/-- Definitional expansion of `QuantumChannel.entanglementFidelity`. -/
theorem entanglementFidelity_def {m : Type*} [Fintype m] [DecidableEq m]
    (Φ : QuantumChannel m m) :
    Φ.entanglementFidelity =
      RCLike.re (bellState m * (Φ.tensorLeft m).apply (bellState m)).trace := by
  rfl

private lemma trace_bellState_mul {m : Type*} [Fintype m] [DecidableEq m]
    (X : Matrix (m × m) (m × m) ℂ) :
    (bellState m * X).trace =
      ∑ q₁ : m, ∑ q₂ : m, (Fintype.card m : ℂ)⁻¹ * X (q₂, q₂) (q₁, q₁) := by
  rw [Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_prod_type, bellState_apply]
  refine Finset.sum_congr rfl fun q₁ _ ↦ ?_
  rw [Finset.sum_eq_single q₁]
  · simp only [true_and]
    refine Finset.sum_congr rfl fun q₂ _ ↦ ?_
    rw [Finset.sum_eq_single q₂]
    · simp
    · intro y₂ _ hy₂; simp [hy₂.symm]
    · intro h; exact (h (Finset.mem_univ _)).elim
  · intro y₁ _ hy₁
    exact Finset.sum_eq_zero fun q₂ _ ↦ Finset.sum_eq_zero fun y₂ _ ↦ by simp [hy₁.symm]
  · intro h; exact (h (Finset.mem_univ _)).elim

private lemma trace_bellState_mul_kronecker_conj {m : Type*} [Fintype m] [DecidableEq m]
    (A : Matrix m m ℂ) :
    (bellState m * (((1 : Matrix m m ℂ) ⊗ₖ A) * bellState m *
      ((1 : Matrix m m ℂ) ⊗ₖ A)ᴴ)).trace =
      ((Fintype.card m : ℂ)⁻¹ * A.trace) * star ((Fintype.card m : ℂ)⁻¹ * A.trace) := by
  have hmid : ∀ q₂ q₁ : m,
      (((1 : Matrix m m ℂ) ⊗ₖ A) * bellState m * ((1 : Matrix m m ℂ) ⊗ₖ A)ᴴ)
        (q₂, q₂) (q₁, q₁) =
        (Fintype.card m : ℂ)⁻¹ * A q₂ q₂ * star (A q₁ q₁) := by
    intro q₂ q₁
    simp only [Matrix.mul_apply, Matrix.kronecker_apply, Matrix.one_apply,
      Matrix.conjTranspose_apply, bellState_apply, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single q₁]
    · rw [Finset.sum_eq_single q₁]
      · simp only [↓reduceIte, one_mul]
        rw [Finset.sum_eq_single q₂]
        · rw [Finset.sum_eq_single q₂]
          · simp only [and_self, ↓reduceIte, one_mul]; ring
          · intro x₁ _ hx₁; simp [hx₁.symm]
          · intro h; exact (h (Finset.mem_univ _)).elim
        · intro r₁ _ hr₁; simp [hr₁.symm]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · intro x₂ _ hx₂
        have hzero : (∑ r₁ : m, ∑ x₁ : m,
            (if q₂ = r₁ then (1 : ℂ) else 0) * A q₂ x₁ *
              if r₁ = x₁ ∧ q₁ = x₂ then (Fintype.card m : ℂ)⁻¹ else 0) = 0 :=
          Finset.sum_eq_zero fun r₁ _ ↦ Finset.sum_eq_zero fun x₁ _ ↦ by simp [hx₂.symm]
        rw [hzero, zero_mul]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · intro r₂ _ hr₂; simp [hr₂.symm]
    · intro h; exact (h (Finset.mem_univ _)).elim
  rw [trace_bellState_mul]
  have hsum : (∑ q₁ : m, ∑ q₂ : m,
      (Fintype.card m : ℂ)⁻¹ *
        (((1 : Matrix m m ℂ) ⊗ₖ A) * bellState m * ((1 : Matrix m m ℂ) ⊗ₖ A)ᴴ)
          (q₂, q₂) (q₁, q₁)) =
      ∑ q₁ : m, ∑ q₂ : m,
        (Fintype.card m : ℂ)⁻¹ * ((Fintype.card m : ℂ)⁻¹ * A q₂ q₂ * star (A q₁ q₁)) :=
    Finset.sum_congr rfl fun q₁ _ ↦ Finset.sum_congr rfl fun q₂ _ ↦ by rw [hmid]
  rw [hsum, Matrix.trace]
  simp only [Matrix.diag_apply, RCLike.star_def, map_mul, map_inv₀, map_natCast, map_sum,
    Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun q₁ _ ↦ Finset.sum_congr rfl fun q₂ _ ↦ by ring

/-- Kraus trace-square formula for Schumacher entanglement fidelity:
`(ofKraus E hE).entanglementFidelity = ∑ u, ‖(card m)⁻¹ * Tr(E u)‖²`. -/
theorem entanglementFidelity_ofKraus {m κ : Type*} [Fintype m] [DecidableEq m] [Fintype κ]
    (E : κ → Matrix m m ℂ) (hE : ∑ u : κ, (E u)ᴴ * E u = 1) :
    (ofKraus E hE).entanglementFidelity =
      ∑ u : κ, ‖(Fintype.card m : ℂ)⁻¹ * (E u).trace‖ ^ 2 := by
  rw [entanglementFidelity_def, tensorLeft_ofKraus_apply, Matrix.mul_sum, Matrix.trace_sum,
    map_sum]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [trace_bellState_mul_kronecker_conj, mul_comm, RCLike.star_def,
    ← Complex.normSq_eq_conj_mul_self, RCLike.re_eq_complex_re, Complex.ofReal_re,
    Complex.normSq_eq_norm_sq]

/-- Canonical Kraus trace-square expansion of `Φ.entanglementFidelity`. -/
theorem entanglementFidelity_eq_sum_krausOp {m : Type*} [Fintype m] [DecidableEq m]
    (Φ : QuantumChannel m m) :
    Φ.entanglementFidelity =
      ∑ k : m × m, ‖(Fintype.card m : ℂ)⁻¹ * (Φ.krausOp k).trace‖ ^ 2 := by
  conv_lhs => rw [Φ.eq_ofKraus_krausOp]
  exact entanglementFidelity_ofKraus Φ.krausOp Φ.sum_conjTranspose_mul_krausOp

/-- On a nonempty finite type `m`, the identity channel has entanglement fidelity `1`. -/
@[simp]
theorem entanglementFidelity_id {m : Type*} [Fintype m] [DecidableEq m] [Nonempty m] :
    (QuantumChannel.id m).entanglementFidelity = 1 := by
  rw [id_def, entanglementFidelity_ofKraus]
  simp [Matrix.trace_one]

/-- Channel entanglement fidelity is always nonnegative. -/
theorem entanglementFidelity_nonneg {m : Type*} [Fintype m] [DecidableEq m]
    (Φ : QuantumChannel m m) : 0 ≤ Φ.entanglementFidelity := by
  rw [Φ.entanglementFidelity_eq_sum_krausOp]
  exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

private lemma norm_trace_sq_le_card_mul_re_trace_conjTranspose_mul {m : Type*} [Fintype m]
    (A : Matrix m m ℂ) :
    ‖A.trace‖ ^ 2 ≤ (Fintype.card m : ℝ) * RCLike.re (Aᴴ * A).trace := by
  have hcs : (∑ x : m, ‖A x x‖) ^ 2 ≤ (Fintype.card m : ℝ) * ∑ x : m, ‖A x x‖ ^ 2 := by
    have hnn : 0 ≤ ∑ x : m, ∑ y : m, (‖A x x‖ - ‖A y y‖) ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hexp : (∑ x : m, ∑ y : m, (‖A x x‖ - ‖A y y‖) ^ 2) =
        2 * ((Fintype.card m : ℝ) * ∑ x : m, ‖A x x‖ ^ 2 - (∑ x : m, ‖A x x‖) ^ 2) := by
      have hterm : ∀ x y : m, (‖A x x‖ - ‖A y y‖) ^ 2 =
          ‖A x x‖ ^ 2 - 2 * (‖A x x‖ * ‖A y y‖) + ‖A y y‖ ^ 2 := fun _ _ ↦ by ring
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul]
      ring
    linarith
  have h1 : ‖A.trace‖ ^ 2 ≤ (∑ x : m, ‖A x x‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le Finset.univ fun x ↦ A x x) 2
  have h2 : (∑ x : m, ‖A x x‖ ^ 2) ≤ RCLike.re (Aᴴ * A).trace := by
    rw [Matrix.trace, map_sum]
    refine Finset.sum_le_sum fun x _ ↦ ?_
    simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, map_sum]
    have hdiag : ∀ y : m, RCLike.re (star (A y x) * A y x) = ‖A y x‖ ^ 2 := fun y ↦ by
      rw [RCLike.star_def, ← Complex.normSq_eq_conj_mul_self, RCLike.re_eq_complex_re,
        Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    simp_rw [hdiag]
    exact Finset.single_le_sum (fun y _ ↦ sq_nonneg ‖A y x‖) (Finset.mem_univ x)
  exact (h1.trans hcs).trans
    (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (Fintype.card m)))

/-- Channel entanglement fidelity never exceeds `1`. -/
theorem entanglementFidelity_le_one {m : Type*} [Fintype m] [DecidableEq m]
    (Φ : QuantumChannel m m) : Φ.entanglementFidelity ≤ 1 := by
  by_cases hm : Fintype.card m = 0
  · rw [Φ.entanglementFidelity_eq_sum_krausOp]; simp [hm]
  · have hne : (Fintype.card m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm
    rw [Φ.entanglementFidelity_eq_sum_krausOp]
    have hterm : ∀ k : m × m,
        ‖(Fintype.card m : ℂ)⁻¹ * (Φ.krausOp k).trace‖ ^ 2 ≤
          (Fintype.card m : ℝ)⁻¹ * RCLike.re ((Φ.krausOp k)ᴴ * Φ.krausOp k).trace := by
      intro k
      rw [norm_mul, norm_inv, Complex.norm_natCast, mul_pow]
      calc ((Fintype.card m : ℝ)⁻¹ ^ 2 * ‖(Φ.krausOp k).trace‖ ^ 2)
          ≤ (Fintype.card m : ℝ)⁻¹ ^ 2 *
              ((Fintype.card m : ℝ) * RCLike.re ((Φ.krausOp k)ᴴ * Φ.krausOp k).trace) :=
            mul_le_mul_of_nonneg_left
              (norm_trace_sq_le_card_mul_re_trace_conjTranspose_mul (Φ.krausOp k))
              (sq_nonneg _)
        _ = (Fintype.card m : ℝ)⁻¹ * RCLike.re ((Φ.krausOp k)ᴴ * Φ.krausOp k).trace := by
            field_simp [hne]
    calc (∑ k : m × m, ‖(Fintype.card m : ℂ)⁻¹ * (Φ.krausOp k).trace‖ ^ 2)
        ≤ ∑ k : m × m,
            (Fintype.card m : ℝ)⁻¹ * RCLike.re ((Φ.krausOp k)ᴴ * Φ.krausOp k).trace :=
          Finset.sum_le_sum fun k _ ↦ hterm k
      _ = (Fintype.card m : ℝ)⁻¹ *
            RCLike.re (∑ k : m × m, (Φ.krausOp k)ᴴ * Φ.krausOp k).trace := by
          rw [← Finset.mul_sum, ← map_sum, ← Matrix.trace_sum]
      _ = 1 := by
          rw [Φ.sum_conjTranspose_mul_krausOp, Matrix.trace_one, RCLike.natCast_re,
            inv_mul_cancel₀ hne]

end QuantumChannel

end Papers.arxiv_2312_16991
