module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nhat A. Nghiem, Xianfeng David Gu,
   Tzu-Chieh Wei, "Quantum Algorithm for Estimating Betti Numbers Using Cohomology Approach",
   arXiv:2309.10800, https://arxiv.org/abs/2309.10800. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Analysis.MarkovBrothersInequality
public import CslibFrontier.Foundations.Quantum.DensityMatrix
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Block Encodings, QSVT Arithmetic Lemmas, and Refutations of Appendix A / Appendix F

This module formalizes Definition 1 (`def: blockencode`, `main.tex:572-594`), the sound
block-encoding arithmetic lemmas of Appendix A (`main.tex:839-950`), and the formal refutations
of the two core quantum-algorithmic bottlenecks in arXiv:2309.10800:

1. **Definition 1 (`def: blockencode`) & Corollaries (`main.tex:572-594`)**: exact and
   `ε`-approximate unitary block encodings `IsBlockEncoding` / `IsApproxBlockEncoding`, the
   state-action decomposition `U (|a₀⟩ ⊗ |φ⟩) = |a₀⟩ ⊗ A|φ⟩ + |Garbage⟩` with orthogonality
   (`eqn: action`, `main.tex:584`), and all three corollaries (self-encoding of a unitary,
   ancilla padding `I_m ⊗ U`, and identity encoding `σ_z ⊗ I_m`).
2. **Sound Appendix A Block-Encoding Constructions**:
   - `lemma: product` (`main.tex:844-847`): exact block encoding of `A₁ * A₂` using each
     constituent unitary once.
   - `lemma: tensorproduct` (`main.tex:849-854`): exact block encoding of `A₁ ⊗ₖ A₂` via
     register-permutation (SWAP) conjugation.
   - `lemma: sumencoding` (`main.tex:862-865`): exact LCU (`PREP† · SELECT · PREP`) block
     encoding of `(1 / m) • ∑ i, (s i) • A i` for unit-modulus signs `s i` (in particular `±1`).
   - `lemma: scale` (`main.tex:867-878`): exact `R_Y(θ)` rotation construction with
     `θ = 2 arccos(1/p)` (`p > 1`) producing a block encoding of `(1 / p) • A`.
   - `lemma: improveddme` (`main.tex:939-942`): exact density-matrix block encoding of
     `ρ = partialTraceLeft (pureState Φ)` via `(U† ⊗ I)(I ⊗ SWAP)(U ⊗ I)` using `U` and `U†`
     once each (built on `CslibFrontier.Foundations.Quantum.DensityMatrix`).
   - Exact partial-trace identity of `lemma: nghiem2025refined` Step 1 (`main.tex:936-938`).
3. **Refutation of Lemma 9 / Lemma 10's Square-Root Dilation Step (`main.tex:910-971`)**:
   - The claimed transformation `(‖A‖_F⁻² Aᴴ A)^{1/2} = ‖A‖_F⁻¹ A` (`main.tex:944-951`) is
     false for every Hermitian matrix with a negative eigenvalue.
   - For the Hermitian dilation `A' = fromBlocks 0 A Aᴴ 0` (`main.tex:954-971`), we prove
     `‖A'‖_F² = 2 ‖A‖_F²`, `(A')ᴴ A' = fromBlocks (A Aᴴ) 0 0 (Aᴴ A)`, and that its positive
     semidefinite square root `CFC.sqrt (c • (A')ᴴ A')` is block-diagonal, so multiplying by
     `X ⊗ I` produces **top-left block `0`** rather than `(‖A'‖_F)⁻¹ A` for every nonzero `A`.
   - Moreover, `M = ‖A‖_F⁻² Aᴴ A` has `Tr(M) = 1`, so its smallest positive eigenvalue is at
     most `1 / rank(A)` (hence `κ_M ≥ rank(A)`), contradicting the polylogarithmic complexity
     claimed via Lemma 13 (`lemma: positive`, `main.tex:949`).
4. **Refutation of Appendix F (`sec: invertinglarge`, `main.tex:1562-1592`)**:
   - The rescaled polynomial `P'(x) = ‖A‖_F P(x)` violates the QSVT boundedness constraint
     `|P'(x)| ≤ 1` on `[-1, 1]` whenever `‖A‖_F > 1 + ε'`.
   - Using Bernstein's inequality (`Polynomial.sqrt_mul_abs_eval_derivative_le` from
     `CslibFrontier.Foundations.Analysis.MarkovBrothersInequality`), any real polynomial `Q`
     with `|Q(x)| ≤ 1` on `[-1, 1]` approximating `1 / (κ F x)` within `ε < 1/4` on
     `[1 / (κ F), 1 / F]` (`κ ≥ 2`, `F ≥ 2`) MUST satisfy
     `Q.natDegree ≥ (√3 / 2) * (1/2 - 2ε) * κ * F = Ω(κ F)`, exponentially refuting the
     claimed `O(log ‖A‖_F)` / `O((1/κ) log log (‖A‖_F / ε))` polynomial degree.
-/

public section

namespace Papers.arxiv_2309_10800

noncomputable section

open scoped Matrix MatrixOrder ComplexOrder Kronecker Matrix.Norms.Frobenius

private lemma conjTranspose_mem_unitaryGroup_of_mem {α : Type*} [Fintype α] [DecidableEq α]
    {U : Matrix α α ℂ} (hU : U ∈ Matrix.unitaryGroup α ℂ) :
    Uᴴ ∈ Matrix.unitaryGroup α ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose]
  exact Matrix.mem_unitaryGroup_iff'.mp hU

private lemma reindex_mem_unitaryGroup {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (e : α ≃ β) {U : Matrix α α ℂ}
    (hU : U ∈ Matrix.unitaryGroup α ℂ) :
    Matrix.reindex e e U ∈ Matrix.unitaryGroup β ℂ := by
  rw [Matrix.mem_unitaryGroup_iff] at hU ⊢
  ext x y
  have hmul := congrArg (fun M : Matrix α α ℂ => M (e.symm x) (e.symm y)) hU
  simp only [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
    Matrix.one_apply, Matrix.reindex_apply, Matrix.submatrix_apply] at hmul ⊢
  have hsum : ∑ z : β, U (e.symm x) (e.symm z) * star (U (e.symm y) (e.symm z)) =
      ∑ w : α, U (e.symm x) w * star (U (e.symm y) w) :=
    Fintype.sum_equiv e.symm _ _ (fun _ => rfl)
  rw [hsum, hmul]
  simp [e.symm.injective.eq_iff]

section BlockEncodingDefs

variable {Anc Sys : Type*} [Fintype Anc] [DecidableEq Anc] [Fintype Sys] [DecidableEq Sys]

/-- **Definition 1 (`def: blockencode`, `main.tex:572-587`)**:
A unitary matrix `U ∈ unitaryGroup (Anc × Sys) ℂ` is an exact block encoding of
`A : Matrix Sys Sys ℂ` at ancilla basis state `a₀ : Anc` if the `(a₀, a₀)` block of `U` equals `A`.
-/
def IsBlockEncoding (U : Matrix (Anc × Sys) (Anc × Sys) ℂ) (a₀ : Anc)
    (A : Matrix Sys Sys ℂ) : Prop :=
  U ∈ Matrix.unitaryGroup (Anc × Sys) ℂ ∧ ∀ i j : Sys, U (a₀, i) (a₀, j) = A i j

/-- **Approximate Block Encoding (`def: blockencode`, `main.tex:581`)**:
`U` is an `ε`-approximate block encoding of `A` (in Frobenius norm) if `U` is unitary and its
`(a₀, a₀)` block `Ã` satisfies `‖Ã - A‖ ≤ ε`. -/
def IsApproxBlockEncoding (U : Matrix (Anc × Sys) (Anc × Sys) ℂ) (a₀ : Anc)
    (A : Matrix Sys Sys ℂ) (ε : ℝ) : Prop :=
  U ∈ Matrix.unitaryGroup (Anc × Sys) ℂ ∧
    ‖Matrix.of (fun i j => U (a₀, i) (a₀, j)) - A‖ ≤ ε

/-- An exact block encoding is a `0`-approximate block encoding. -/
theorem IsBlockEncoding.isApprox_zero {U : Matrix (Anc × Sys) (Anc × Sys) ℂ} {a₀ : Anc}
    {A : Matrix Sys Sys ℂ} (h : IsBlockEncoding U a₀ A) :
    IsApproxBlockEncoding U a₀ A 0 := by
  refine ⟨h.1, ?_⟩
  have heq : Matrix.of (fun i j => U (a₀, i) (a₀, j)) = A := by
    ext i j
    exact h.2 i j
  rw [heq, sub_self, norm_zero]

/-- Product-state embedding `|a₀⟩ ⊗ |φ⟩` in `EuclideanSpace ℂ (Anc × Sys)`. -/
def ancillaEmbed (a₀ : Anc) (φ : EuclideanSpace ℂ Sys) : EuclideanSpace ℂ (Anc × Sys) :=
  WithLp.toLp 2 fun p : Anc × Sys => if p.1 = a₀ then φ.ofLp p.2 else 0

/-- **Action of a Block Encoding (`eqn: action`, `main.tex:582-586`)**:
`U (|a₀⟩ ⊗ |φ⟩) = |a₀⟩ ⊗ (A |φ⟩) + |Garbage⟩`, where `|Garbage⟩` is orthogonal to
`|a₀⟩ ⊗ (A |φ⟩)`. -/
theorem IsBlockEncoding.action_decomp {U : Matrix (Anc × Sys) (Anc × Sys) ℂ} {a₀ : Anc}
    {A : Matrix Sys Sys ℂ} (h : IsBlockEncoding U a₀ A) (φ : EuclideanSpace ℂ Sys) :
    ∃ garbage : EuclideanSpace ℂ (Anc × Sys),
      WithLp.toLp 2 (U *ᵥ (ancillaEmbed a₀ φ).ofLp) =
        ancillaEmbed a₀ (WithLp.toLp 2 (A *ᵥ φ.ofLp)) + garbage ∧
      inner ℂ (ancillaEmbed a₀ (WithLp.toLp 2 (A *ᵥ φ.ofLp))) garbage = 0 := by
  let lhs : EuclideanSpace ℂ (Anc × Sys) := WithLp.toLp 2 (U *ᵥ (ancillaEmbed a₀ φ).ofLp)
  let main : EuclideanSpace ℂ (Anc × Sys) := ancillaEmbed a₀ (WithLp.toLp 2 (A *ᵥ φ.ofLp))
  refine ⟨lhs - main, by simp [lhs, main], ?_⟩
  rw [PiLp.inner_apply, Fintype.sum_prod_type]
  apply Finset.sum_eq_zero
  intro a _
  by_cases ha : a = a₀
  · apply Finset.sum_eq_zero
    intro i _
    have hEq : lhs.ofLp (a, i) = main.ofLp (a, i) := by
      rw [ha]
      simp only [lhs, main, ancillaEmbed, WithLp.ofLp_toLp, Matrix.mulVec, dotProduct,
        Fintype.sum_prod_type]
      rw [Finset.sum_eq_single a₀]
      · refine Finset.sum_congr rfl fun j _ => ?_
        simp only [ite_true, h.2 i j]
      · intro a' _ ha'
        simp [ha']
      · simp
    simp only [PiLp.sub_apply, hEq, sub_self, inner_zero_right]
  · apply Finset.sum_eq_zero
    intro i _
    simp [main, ancillaEmbed, ha]

/-- **Corollary 1 of Definition 1 (`main.tex:590`)**:
Every unitary matrix `U` block-encodes itself (with trivial `PUnit` ancilla). -/
theorem blockEncoding_self {U : Matrix Sys Sys ℂ} (hU : U ∈ Matrix.unitaryGroup Sys ℂ) :
    IsBlockEncoding (Matrix.reindex (Equiv.punitProd Sys).symm (Equiv.punitProd Sys).symm U)
      PUnit.unit U :=
  ⟨reindex_mem_unitaryGroup (Equiv.punitProd Sys).symm hU, fun i j => by
    simp [Matrix.reindex_apply]⟩

/-- **Corollary 2 of Definition 1 (`main.tex:591-592`)**:
If `U` block-encodes `A`, then `I_m ⊗ₖ U` block-encodes `A` with an enlarged ancilla register. -/
theorem blockEncoding_pad_left {Pad : Type*} [Fintype Pad] [DecidableEq Pad]
    {U : Matrix (Anc × Sys) (Anc × Sys) ℂ} {a₀ : Anc} {A : Matrix Sys Sys ℂ}
    (h : IsBlockEncoding U a₀ A) (p₀ : Pad) :
    IsBlockEncoding
      (Matrix.reindex (Equiv.prodAssoc Pad Anc Sys).symm (Equiv.prodAssoc Pad Anc Sys).symm
        ((1 : Matrix Pad Pad ℂ) ⊗ₖ U))
      (p₀, a₀) A :=
  ⟨reindex_mem_unitaryGroup (Equiv.prodAssoc Pad Anc Sys).symm
      (Matrix.kronecker_mem_unitary (OneMemClass.one_mem _) h.1),
   fun i j => by simp [Matrix.reindex_apply, Matrix.kroneckerMap_apply, h.2]⟩

/-- The Pauli `Z` matrix `diag(1, -1)`. -/
def pauliZ : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.diagonal ![1, -1]

theorem pauliZ_mem_unitaryGroup : pauliZ ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pauliZ, Matrix.mul_apply, Matrix.star_eq_conjTranspose, Fin.sum_univ_two]

/-- **Corollary 3 of Definition 1 (`main.tex:593`)**:
`σ_z ⊗ₖ I` is an exact block encoding of the identity matrix `I`. -/
theorem blockEncoding_pauliZ_one :
    IsBlockEncoding (pauliZ ⊗ₖ (1 : Matrix Sys Sys ℂ)) (0 : Fin 2) (1 : Matrix Sys Sys ℂ) := by
  refine ⟨Matrix.kronecker_mem_unitary pauliZ_mem_unitaryGroup (OneMemClass.one_mem _), ?_⟩
  intro i j
  simp [pauliZ, Matrix.kroneckerMap_apply, Matrix.one_apply]

end BlockEncodingDefs

section AppendixALemmas

/-- **Lemma 3 (`lemma: product`, `main.tex:844-847`)**:
Given unitary block encodings `U₁` of `A₁` (ancilla `Anc₁`) and `U₂` of `A₂` (ancilla `Anc₂`),
there is a unitary block encoding of `A₁ * A₂` on ancilla `Anc₁ × Anc₂` built from one application
of `U₁` and one application of `U₂`. -/
theorem blockEncoding_product {Anc₁ Anc₂ Sys : Type*}
    [Fintype Anc₁] [DecidableEq Anc₁] [Fintype Anc₂] [DecidableEq Anc₂]
    [Fintype Sys] [DecidableEq Sys]
    {U₁ : Matrix (Anc₁ × Sys) (Anc₁ × Sys) ℂ} {a₁ : Anc₁} {A₁ : Matrix Sys Sys ℂ}
    {U₂ : Matrix (Anc₂ × Sys) (Anc₂ × Sys) ℂ} {a₂ : Anc₂} {A₂ : Matrix Sys Sys ℂ}
    (h₁ : IsBlockEncoding U₁ a₁ A₁) (h₂ : IsBlockEncoding U₂ a₂ A₂) :
    ∃ U : Matrix ((Anc₁ × Anc₂) × Sys) ((Anc₁ × Anc₂) × Sys) ℂ,
      IsBlockEncoding U (a₁, a₂) (A₁ * A₂) := by
  let e₁ : (Anc₂ × (Anc₁ × Sys)) ≃ ((Anc₁ × Anc₂) × Sys) :=
    { toFun := fun ⟨b, a, s⟩ => ((a, b), s)
      invFun := fun ⟨⟨a, b⟩, s⟩ => (b, (a, s))
      left_inv := fun ⟨_, _, _⟩ => rfl
      right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl }
  let e₂ : (Anc₁ × (Anc₂ × Sys)) ≃ ((Anc₁ × Anc₂) × Sys) := (Equiv.prodAssoc Anc₁ Anc₂ Sys).symm
  let W₁ : Matrix ((Anc₁ × Anc₂) × Sys) ((Anc₁ × Anc₂) × Sys) ℂ :=
    Matrix.reindex e₁ e₁ ((1 : Matrix Anc₂ Anc₂ ℂ) ⊗ₖ U₁)
  let W₂ : Matrix ((Anc₁ × Anc₂) × Sys) ((Anc₁ × Anc₂) × Sys) ℂ :=
    Matrix.reindex e₂ e₂ ((1 : Matrix Anc₁ Anc₁ ℂ) ⊗ₖ U₂)
  refine ⟨W₁ * W₂, ?_, ?_⟩
  · have hW₁ : W₁ ∈ Matrix.unitaryGroup ((Anc₁ × Anc₂) × Sys) ℂ :=
      reindex_mem_unitaryGroup e₁ (Matrix.kronecker_mem_unitary (OneMemClass.one_mem _) h₁.1)
    have hW₂ : W₂ ∈ Matrix.unitaryGroup ((Anc₁ × Anc₂) × Sys) ℂ :=
      reindex_mem_unitaryGroup e₂ (Matrix.kronecker_mem_unitary (OneMemClass.one_mem _) h₂.1)
    exact Submonoid.mul_mem _ hW₁ hW₂
  · intro i j
    simp only [Matrix.mul_apply, W₁, W₂, Matrix.reindex_apply, Matrix.submatrix_apply, e₁, e₂,
      Equiv.coe_fn_symm_mk, Equiv.symm_symm, Equiv.prodAssoc_apply, Matrix.kroneckerMap_apply,
      Matrix.one_apply, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single a₁]
    · rw [Finset.sum_eq_single a₂]
      · refine Finset.sum_congr rfl fun k _ => ?_
        simp [h₁.2 i k, h₂.2 k j]
      · intro b _ hb
        simp [Ne.symm hb]
      · simp
    · intro a _ ha
      simp [ha]
    · simp

/-- **Lemma 4 (`lemma: tensorproduct`, `main.tex:849-854`)**:
Given unitary block encodings `U₁` of `A₁` and `U₂` of `A₂`, permuting the middle ancilla/system
registers of `U₁ ⊗ₖ U₂` yields an exact unitary block encoding of `A₁ ⊗ₖ A₂`. -/
theorem blockEncoding_tensorProduct {Anc₁ Anc₂ Sys₁ Sys₂ : Type*}
    [Fintype Anc₁] [DecidableEq Anc₁] [Fintype Anc₂] [DecidableEq Anc₂]
    [Fintype Sys₁] [DecidableEq Sys₁] [Fintype Sys₂] [DecidableEq Sys₂]
    {U₁ : Matrix (Anc₁ × Sys₁) (Anc₁ × Sys₁) ℂ} {a₁ : Anc₁} {A₁ : Matrix Sys₁ Sys₁ ℂ}
    {U₂ : Matrix (Anc₂ × Sys₂) (Anc₂ × Sys₂) ℂ} {a₂ : Anc₂} {A₂ : Matrix Sys₂ Sys₂ ℂ}
    (h₁ : IsBlockEncoding U₁ a₁ A₁) (h₂ : IsBlockEncoding U₂ a₂ A₂) :
    ∃ U : Matrix ((Anc₁ × Anc₂) × (Sys₁ × Sys₂)) ((Anc₁ × Anc₂) × (Sys₁ × Sys₂)) ℂ,
      IsBlockEncoding U (a₁, a₂) (A₁ ⊗ₖ A₂) := by
  let e : ((Anc₁ × Sys₁) × (Anc₂ × Sys₂)) ≃ ((Anc₁ × Anc₂) × (Sys₁ × Sys₂)) :=
    Equiv.prodProdProdComm Anc₁ Sys₁ Anc₂ Sys₂
  refine ⟨Matrix.reindex e e (U₁ ⊗ₖ U₂),
    reindex_mem_unitaryGroup e (Matrix.kronecker_mem_unitary h₁.1 h₂.1), ?_⟩
  rintro ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  simp [e, Matrix.reindex_apply, Matrix.kroneckerMap_apply, h₁.2 i₁ j₁, h₂.2 i₂ j₂]

/-- The `2 × 2` real rotation matrix `R_Y(θ)` (`main.tex:873-876`). -/
def ryGate (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j =>
    match i, j with
    | 0, 0 => ((Real.cos (θ / 2) : ℝ) : ℂ)
    | 0, 1 => ((-Real.sin (θ / 2) : ℝ) : ℂ)
    | 1, 0 => ((Real.sin (θ / 2) : ℝ) : ℂ)
    | 1, 1 => ((Real.cos (θ / 2) : ℝ) : ℂ)

theorem ryGate_mem_unitaryGroup (θ : ℝ) : ryGate θ ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  have hcs : ((Real.cos (θ / 2) : ℝ) : ℂ) * ((Real.cos (θ / 2) : ℝ) : ℂ) +
      ((Real.sin (θ / 2) : ℝ) : ℂ) * ((Real.sin (θ / 2) : ℝ) : ℂ) = 1 := by
    exact_mod_cast (by rw [← sq, ← sq, Real.cos_sq_add_sin_sq] :
      Real.cos (θ / 2) * Real.cos (θ / 2) + Real.sin (θ / 2) * Real.sin (θ / 2) = 1)
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [ryGate, Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
      Matrix.of_apply, Matrix.one_apply, Fin.sum_univ_two, Fin.isValue, Complex.ofReal_neg,
      Complex.star_def, map_neg, Complex.conj_ofReal, Fin.zero_eta, Fin.mk_one, zero_ne_one,
      one_ne_zero, ↓reduceIte]
  · linear_combination hcs
  · ring
  · ring
  · linear_combination hcs

/-- **Lemma 7 (`lemma: scale`, `main.tex:867-878`)**:
Given an exact unitary block encoding `U` of `A` and any scaling factor `p > 1`, choosing
`θ = 2 arccos(1/p)` yields `R_Y(θ) ⊗ I` block-encoding `(1/p) • I`, and combining with `U` via
Lemma 3 produces a unitary block encoding of `(1/p) • A`. -/
theorem blockEncoding_scale {Anc Sys : Type*}
    [Fintype Anc] [DecidableEq Anc] [Fintype Sys] [DecidableEq Sys]
    {U : Matrix (Anc × Sys) (Anc × Sys) ℂ} {a₀ : Anc} {A : Matrix Sys Sys ℂ}
    (hU : IsBlockEncoding U a₀ A) {p : ℝ} (hp : 1 < p) :
    ∃ V : Matrix ((Fin 2 × Anc) × Sys) ((Fin 2 × Anc) × Sys) ℂ,
      IsBlockEncoding V (0, a₀) (((p⁻¹ : ℝ) : ℂ) • A) := by
  let θ : ℝ := 2 * Real.arccos p⁻¹
  have hp_pos : 0 < p := by linarith
  have hcos : Real.cos (θ / 2) = p⁻¹ := by
    simp only [θ, mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
    refine Real.cos_arccos ?_ ?_
    · have : 0 < p⁻¹ := inv_pos.mpr hp_pos
      linarith
    · exact inv_le_one_of_one_le₀ hp.le
  have hRY : IsBlockEncoding (ryGate θ ⊗ₖ (1 : Matrix Sys Sys ℂ)) (0 : Fin 2)
      (((p⁻¹ : ℝ) : ℂ) • (1 : Matrix Sys Sys ℂ)) := by
    refine ⟨Matrix.kronecker_mem_unitary (ryGate_mem_unitaryGroup θ) (OneMemClass.one_mem _), ?_⟩
    intro i j
    simp [ryGate, Matrix.kroneckerMap_apply, Matrix.one_apply, hcos]
  obtain ⟨V, hV⟩ := blockEncoding_product hRY hU
  refine ⟨V, ?_⟩
  simpa [Matrix.smul_mul] using hV

/-- The unitary discrete Fourier transform matrix on `Fin m` (`m > 0`), whose `0`-th column is
the uniform superposition `(1/√m, ..., 1/√m)`. -/
def dftMatrix (m : ℕ) : Matrix (Fin m) (Fin m) ℂ :=
  Matrix.of fun i j =>
    ((Real.sqrt m : ℝ) : ℂ)⁻¹ *
      Complex.exp (2 * Real.pi * Complex.I * (i.val * j.val : ℂ) / (m : ℂ))

theorem dftMatrix_mem_unitaryGroup {m : ℕ} (hm : 0 < m) :
    dftMatrix m ∈ Matrix.unitaryGroup (Fin m) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  ext j k
  simp only [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
    Matrix.one_apply, dftMatrix, Matrix.of_apply]
  have hm_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hm)
  have hsqrt_sq : ((Real.sqrt m : ℝ) : ℂ)⁻¹ * ((Real.sqrt m : ℝ) : ℂ)⁻¹ = ((m : ℂ))⁻¹ := by
    rw [← mul_inv]
    congr 1
    exact_mod_cast Real.mul_self_sqrt (Nat.cast_nonneg m)
  have hstar_inv : star (((Real.sqrt m : ℝ) : ℂ)⁻¹) = ((Real.sqrt m : ℝ) : ℂ)⁻¹ := by
    rw [star_inv₀, Complex.star_def, Complex.conj_ofReal]
  have hstar : ∀ i : Fin m,
      star (((Real.sqrt m : ℝ) : ℂ)⁻¹ *
        Complex.exp (2 * Real.pi * Complex.I * ((i.val : ℂ) * (j.val : ℂ)) / (m : ℂ))) *
      (((Real.sqrt m : ℝ) : ℂ)⁻¹ *
        Complex.exp (2 * Real.pi * Complex.I * ((i.val : ℂ) * (k.val : ℂ)) / (m : ℂ))) =
      ((m : ℂ))⁻¹ *
        (Complex.exp (2 * Real.pi * Complex.I * (((k.val : ℂ) - (j.val : ℂ)) / (m : ℂ)))) ^
          i.val := by
    intro i
    rw [star_mul', hstar_inv, Complex.star_def, ← Complex.exp_conj]
    simp only [map_div₀, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, map_natCast]
    have hexp :
        Complex.exp (2 * ↑Real.pi * -Complex.I * (↑(i : ℕ) * ↑(j : ℕ)) / ↑m) *
          Complex.exp (2 * ↑Real.pi * Complex.I * (↑(i : ℕ) * ↑(k : ℕ)) / ↑m) =
        Complex.exp (2 * ↑Real.pi * Complex.I * ((↑(k : ℕ) - ↑(j : ℕ)) / ↑m)) ^ (i : ℕ) := by
      rw [← Complex.exp_add, ← Complex.exp_nat_mul]
      congr 1
      ring
    calc
      ((Real.sqrt m : ℝ) : ℂ)⁻¹ *
          Complex.exp (2 * ↑Real.pi * -Complex.I * (↑(i : ℕ) * ↑(j : ℕ)) / ↑m) *
          (((Real.sqrt m : ℝ) : ℂ)⁻¹ *
            Complex.exp (2 * ↑Real.pi * Complex.I * (↑(i : ℕ) * ↑(k : ℕ)) / ↑m))
          = (((Real.sqrt m : ℝ) : ℂ)⁻¹ * ((Real.sqrt m : ℝ) : ℂ)⁻¹) *
            (Complex.exp (2 * ↑Real.pi * -Complex.I * (↑(i : ℕ) * ↑(j : ℕ)) / ↑m) *
              Complex.exp (2 * ↑Real.pi * Complex.I * (↑(i : ℕ) * ↑(k : ℕ)) / ↑m)) := by ring
      _ = _ := by rw [hsqrt_sq, hexp]
  simp_rw [hstar, ← Finset.mul_sum]
  by_cases hjk : j = k
  · subst hjk
    simp [hm_ne]
  · rw [ite_eq_right_iff.mpr (fun h => absurd h hjk)]
    set ω := Complex.exp (2 * Real.pi * Complex.I * (((k.val : ℂ) - (j.val : ℂ)) / (m : ℂ)))
    have hω_pow : ω ^ m = 1 := by
      simp only [ω, ← Complex.exp_nat_mul]
      have harg : (m : ℂ) * (2 * Real.pi * Complex.I * (((k.val : ℂ) - (j.val : ℂ)) / (m : ℂ))) =
          (((k.val : ℤ) - (j.val : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
        push_cast
        field_simp [hm_ne]
      rw [harg]
      exact Complex.exp_int_mul_two_pi_mul_I ((k.val : ℤ) - (j.val : ℤ))
    have hω_ne : ω ≠ 1 := by
      intro h1
      rw [Complex.exp_eq_one_iff] at h1
      rcases h1 with ⟨n, hn⟩
      have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have hfrac : (((k.val : ℂ) - (j.val : ℂ)) / (m : ℂ)) = (n : ℂ) := by
        apply mul_left_cancel₀ hpi
        linear_combination hn
      have hdiff : (((k.val : ℤ) - (j.val : ℤ) : ℤ) : ℂ) = ((n * (m : ℤ) : ℤ) : ℂ) := by
        push_cast
        rw [← hfrac]
        field_simp [hm_ne]
      have hint : (k.val : ℤ) - (j.val : ℤ) = n * (m : ℤ) := by exact_mod_cast hdiff
      have hlt1 : (k.val : ℤ) - (j.val : ℤ) < (m : ℤ) := by omega
      have hlt2 : -(m : ℤ) < (k.val : ℤ) - (j.val : ℤ) := by omega
      have hn0 : n = 0 := by nlinarith
      rw [hn0, zero_mul] at hint
      exact hjk (Fin.ext (by omega))
    have hgeom : ∑ i : Fin m, ω ^ (i : ℕ) = 0 := by
      rw [Fin.sum_univ_eq_sum_range (fun t => ω ^ t) m, geom_sum_eq hω_ne, hω_pow, sub_self,
        zero_div]
    rw [hgeom, mul_zero]

/-- **Lemma 6 (`lemma: sumencoding`, Linear Combination of Unitaries, `main.tex:862-865`)**:
Given unitary block encodings `U i` of `A i` (`i : Fin m`, `m > 0`) on common ancilla `Anc` and
signs `s : Fin m → ℂ` with `‖s i‖ = 1` (in particular `s i ∈ {1, -1}`), the LCU unitary
`(DFT† ⊗ I) · SELECT · (DFT ⊗ I)` is an exact unitary block encoding of `(1 / m) • ∑ i, s i • A i`.
-/
theorem blockEncoding_linearCombination {m : ℕ} (hm : 0 < m)
    {Anc Sys : Type*} [Fintype Anc] [DecidableEq Anc] [Fintype Sys] [DecidableEq Sys]
    (U : Fin m → Matrix (Anc × Sys) (Anc × Sys) ℂ) (a₀ : Anc)
    (A : Fin m → Matrix Sys Sys ℂ) (s : Fin m → ℂ)
    (hs : ∀ i, s i * star (s i) = 1)
    (hU : ∀ i, IsBlockEncoding (U i) a₀ (A i)) :
    ∃ V : Matrix ((Fin m × Anc) × Sys) ((Fin m × Anc) × Sys) ℂ,
      IsBlockEncoding V (⟨0, hm⟩, a₀) (((m : ℂ))⁻¹ • ∑ i : Fin m, s i • A i) := by
  let e : (Fin m × (Anc × Sys)) ≃ ((Fin m × Anc) × Sys) := (Equiv.prodAssoc (Fin m) Anc Sys).symm
  let prep : Matrix (Fin m × (Anc × Sys)) (Fin m × (Anc × Sys)) ℂ :=
    dftMatrix m ⊗ₖ (1 : Matrix (Anc × Sys) (Anc × Sys) ℂ)
  let sel : Matrix (Fin m × (Anc × Sys)) (Fin m × (Anc × Sys)) ℂ :=
    Matrix.of fun p q => if p.1 = q.1 then s p.1 * U p.1 p.2 q.2 else 0
  have hprep : prep ∈ Matrix.unitaryGroup (Fin m × (Anc × Sys)) ℂ :=
    Matrix.kronecker_mem_unitary (dftMatrix_mem_unitaryGroup hm) (OneMemClass.one_mem _)
  have hsel : sel ∈ Matrix.unitaryGroup (Fin m × (Anc × Sys)) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff]
    ext ⟨i, p⟩ ⟨j, q⟩
    simp only [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
      Matrix.one_apply, sel, Matrix.of_apply]
    rw [Fintype.sum_prod_type]
    by_cases hij : i = j
    · subst hij
      rw [Finset.sum_eq_single i]
      · simp only [ite_true]
        have hUi := (Matrix.mem_unitaryGroup_iff.mp (hU i).1)
        have hentry := congrArg (fun M => M p q) hUi
        simp only [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
          Matrix.one_apply] at hentry
        have hfac : ∑ r : Anc × Sys, s i * U i p r * star (s i * U i q r) =
            (s i * star (s i)) * ∑ r : Anc × Sys, U i p r * star (U i q r) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [star_mul']
          ring
        rw [hfac, hs i, one_mul, hentry]
        simp [Prod.mk.injEq]
      · intro k _ hk
        simp [Ne.symm hk]
      · simp
    · simp only [Prod.mk.injEq, hij, false_and, ↓reduceIte]
      apply Finset.sum_eq_zero
      intro k _
      by_cases hik : i = k
      · subst hik
        simp [Ne.symm hij]
      · simp [hik]
  let W : Matrix (Fin m × (Anc × Sys)) (Fin m × (Anc × Sys)) ℂ := prepᴴ * sel * prep
  have hW : W ∈ Matrix.unitaryGroup (Fin m × (Anc × Sys)) ℂ :=
    Submonoid.mul_mem _ (Submonoid.mul_mem _ (conjTranspose_mem_unitaryGroup_of_mem hprep) hsel)
      hprep
  refine ⟨Matrix.reindex e e W, reindex_mem_unitaryGroup e hW, ?_⟩
  intro x y
  have hsqrt_sq : ((Real.sqrt m : ℝ) : ℂ)⁻¹ * ((Real.sqrt m : ℝ) : ℂ)⁻¹ = ((m : ℂ))⁻¹ := by
    rw [← mul_inv]
    congr 1
    exact_mod_cast Real.mul_self_sqrt (Nat.cast_nonneg m)
  have hdft0 : ∀ i : Fin m, dftMatrix m i ⟨0, hm⟩ = ((Real.sqrt m : ℝ) : ℂ)⁻¹ := fun i => by
    simp [dftMatrix]
  have hstar_inv : star (((Real.sqrt m : ℝ) : ℂ)⁻¹) = ((Real.sqrt m : ℝ) : ℂ)⁻¹ := by
    rw [star_inv₀, Complex.star_def, Complex.conj_ofReal]
  have hW_entry : W (⟨0, hm⟩, (a₀, x)) (⟨0, hm⟩, (a₀, y)) =
      (((m : ℂ))⁻¹ • ∑ i : Fin m, s i • A i) x y := by
    simp only [W, Matrix.mul_apply, Matrix.conjTranspose_apply, prep, sel,
      Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.of_apply]
    rw [Fintype.sum_prod_type]
    have hinner : ∀ i : Fin m, ∀ q : Anc × Sys,
        (∑ r : Fin m × (Anc × Sys),
          star (dftMatrix m r.1 ⟨0, hm⟩ * (if r.2 = (a₀, x) then (1 : ℂ) else 0)) *
            (if r.1 = i then s r.1 * U r.1 r.2 q else 0)) =
        ((Real.sqrt m : ℝ) : ℂ)⁻¹ * (s i * U i (a₀, x) q) := by
      intro i q
      rw [Fintype.sum_prod_type, Finset.sum_eq_single i]
      · rw [Finset.sum_eq_single (a₀, x)]
        · simp [hdft0, hstar_inv]
        · intro p _ hp; simp [hp]
        · simp
      · intro j _ hj; simp [hj]
      · simp
    simp_rw [hinner]
    have hsum_q : ∀ i : Fin m,
        ∑ q : Anc × Sys,
          ((Real.sqrt m : ℝ) : ℂ)⁻¹ * (s i * U i (a₀, x) q) *
            (dftMatrix m i ⟨0, hm⟩ * if q = (a₀, y) then 1 else 0) =
        ((m : ℂ))⁻¹ * (s i * A i x y) := by
      intro i
      rw [Finset.sum_eq_single (a₀, y)]
      · simp only [ite_true, mul_one, hdft0, (hU i).2 x y]
        calc
          ((Real.sqrt m : ℝ) : ℂ)⁻¹ * (s i * A i x y) * ((Real.sqrt m : ℝ) : ℂ)⁻¹
              = (((Real.sqrt m : ℝ) : ℂ)⁻¹ * ((Real.sqrt m : ℝ) : ℂ)⁻¹) * (s i * A i x y) := by
                ring
          _ = _ := by rw [hsqrt_sq]
      · intro q _ hq; simp [hq]
      · simp
    simp_rw [hsum_q, ← Finset.mul_sum]
    simp [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  simpa only [Matrix.reindex_apply, Matrix.submatrix_apply, e, Equiv.symm_symm,
    Equiv.prodAssoc_apply] using hW_entry

/-- **Lemma 13 (`lemma: improveddme`, Block Encoding of a Density Matrix, `main.tex:939-942`)**:
Given a unitary `U` on `A × B` preparing `|Φ⟩ = U |a₀, b₀⟩`, the unitary
`(U† ⊗ I_B) (I_A ⊗ SWAP_{B,B'}) (U ⊗ I_B)` on `(A × B) × B` (built from single uses of `U` and
`U†`) is an exact unitary block encoding of the reduced density matrix
`ρ = Cslib.Quantum.partialTraceLeft (Cslib.Quantum.pureState Φ)`. -/
theorem blockEncoding_densityMatrix {A B : Type*}
    [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    {U : Matrix (A × B) (A × B) ℂ} (hU : U ∈ Matrix.unitaryGroup (A × B) ℂ)
    (a₀ : A) (b₀ : B) :
    let Φ : EuclideanSpace ℂ (A × B) := WithLp.toLp 2 fun p => U p (a₀, b₀)
    ∃ V : Matrix ((A × B) × B) ((A × B) × B) ℂ,
      IsBlockEncoding V (a₀, b₀)
        (Cslib.Quantum.partialTraceLeft (Cslib.Quantum.pureState Φ)) := by
  intro Φ
  let swapB : ((A × B) × B) ≃ ((A × B) × B) :=
    { toFun := fun ⟨⟨a, b₁⟩, b₂⟩ => ((a, b₂), b₁)
      invFun := fun ⟨⟨a, b₁⟩, b₂⟩ => ((a, b₂), b₁)
      left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
      right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl }
  let S : Matrix ((A × B) × B) ((A × B) × B) ℂ :=
    Matrix.of fun p q => if swapB p = q then 1 else 0
  have hS : S ∈ Matrix.unitaryGroup ((A × B) × B) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff]
    ext p q
    simp only [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
      Matrix.one_apply, S, Matrix.of_apply]
    rw [Finset.sum_eq_single (swapB p)]
    · simp only [ite_true, one_mul]
      by_cases hpq : p = q
      · subst hpq; simp
      · have hne : swapB q ≠ swapB p := fun h => hpq (swapB.injective h.symm)
        simp [hpq, hne]
    · intro r _ hr
      simp [Ne.symm hr]
    · simp
  let U1 : Matrix ((A × B) × B) ((A × B) × B) ℂ := U ⊗ₖ (1 : Matrix B B ℂ)
  have hU1 : U1 ∈ Matrix.unitaryGroup ((A × B) × B) ℂ :=
    Matrix.kronecker_mem_unitary hU (OneMemClass.one_mem _)
  have hU1H : U1ᴴ ∈ Matrix.unitaryGroup ((A × B) × B) ℂ :=
    conjTranspose_mem_unitaryGroup_of_mem hU1
  let V : Matrix ((A × B) × B) ((A × B) × B) ℂ := U1ᴴ * S * U1
  refine ⟨V, Submonoid.mul_mem _ (Submonoid.mul_mem _ hU1H hS) hU1, ?_⟩
  intro b' b
  simp only [V, Matrix.mul_apply, Matrix.conjTranspose_apply, U1, S, Matrix.kroneckerMap_apply,
    Matrix.one_apply, Matrix.of_apply, swapB, Equiv.coe_fn_mk, Fintype.sum_prod_type]
  rw [Cslib.Quantum.partialTraceLeft_apply]
  have hterm : ∀ a : A, ∀ x y : B,
      (∑ a₁ : A, ∑ x₁ : B, ∑ y₁ : B,
        star (U (a₁, x₁) (a₀, b₀) * (if y₁ = b' then (1 : ℂ) else 0)) *
          (if ((a₁, y₁), x₁) = ((a, x), y) then 1 else 0)) *
        (U (a, x) (a₀, b₀) * (if y = b then (1 : ℂ) else 0)) =
      if x = b' ∧ y = b then U (a, b') (a₀, b₀) * star (U (a, b) (a₀, b₀)) else 0 := by
    intro a x y
    by_cases hy : y = b
    · simp only [hy, ↓reduceIte, mul_one]
      rw [Finset.sum_eq_single a]
      · rw [Finset.sum_eq_single b]
        · rw [Finset.sum_eq_single x]
          · by_cases hx : x = b'
            · rw [hx]; simp [mul_comm]
            · simp [hx]
          · intro y₁ _ hy₁
            simp [Prod.mk.injEq, hy₁]
          · simp
        · intro x₁ _ hx₁
          simp [Prod.mk.injEq, hx₁]
        · simp
      · intro a₁ _ ha₁
        simp [Prod.mk.injEq, ha₁]
      · simp
    · simp [hy]
  simp_rw [hterm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_eq_single b']
  · rw [Finset.sum_eq_single b]
    · simp [Cslib.Quantum.pureState_apply, Φ]
    · intro y _ hy; simp [hy]
    · simp
  · intro x _ hx; simp [hx]
  · simp

/-- **Exact partial-trace identity of `lemma: nghiem2025refined` Step 1 (`main.tex:936-938`)**:
For any nonzero matrix `A : Matrix M N ℂ`, defining the normalized state
`|Φ⟩ = (1 / ‖A‖_F) ∑ i j, A j i |i, j⟩`, tracing out the second register yields
`(1 / ‖A‖_F²) • (Aᴴ * A)ᵀ` (which equals `(1 / ‖A‖_F²) • (Aᴴ * A)` when `A` has real entries). -/
theorem partialTraceRight_column_state {M N : Type*} [Fintype M] [Fintype N]
    (A : Matrix M N ℂ) :
    let Φ : EuclideanSpace ℂ (N × M) :=
      WithLp.toLp 2 fun p => (((‖A‖ : ℝ) : ℂ)⁻¹) * A p.2 p.1
    Cslib.Quantum.partialTraceRight (Cslib.Quantum.pureState Φ) =
      (((‖A‖ ^ 2 : ℝ) : ℂ)⁻¹) • (Aᴴ * A)ᵀ := by
  intro Φ
  ext i j
  rw [Cslib.Quantum.partialTraceRight_apply]
  simp only [Cslib.Quantum.pureState_apply, Matrix.smul_apply, Matrix.transpose_apply,
    Matrix.mul_apply, Matrix.conjTranspose_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hstar_inv : star (((‖A‖ : ℝ) : ℂ)⁻¹) = ((‖A‖ : ℝ) : ℂ)⁻¹ := by
    rw [star_inv₀, Complex.star_def, Complex.conj_ofReal]
  rw [star_mul', hstar_inv]
  have hsq : (((‖A‖ : ℝ) : ℂ)⁻¹) * (((‖A‖ : ℝ) : ℂ)⁻¹) = (((‖A‖ ^ 2 : ℝ) : ℂ)⁻¹) := by
    push_cast
    rw [sq, mul_inv]
  calc
    (((‖A‖ : ℝ) : ℂ)⁻¹) * A k i * ((((‖A‖ : ℝ) : ℂ)⁻¹) * star (A k j))
        = ((((‖A‖ : ℝ) : ℂ)⁻¹) * (((‖A‖ : ℝ) : ℂ)⁻¹)) * (star (A k j) * A k i) := by ring
    _ = _ := by rw [hsq]

end AppendixALemmas

section RefutationLemma9And10

private lemma frobenius_norm_sq_complex {α β : Type*} [Fintype α] [Fintype β]
    (B : Matrix α β ℂ) :
    ‖B‖ ^ 2 = ∑ i, ∑ j, ‖B i j‖ ^ 2 := by
  rw [Matrix.frobenius_norm_def]
  have hnonneg : 0 ≤ ∑ i : α, ∑ j : β, ‖B i j‖ ^ (2 : ℝ) :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity
  rw [← Real.rpow_natCast, ← Real.rpow_mul hnonneg]
  norm_num

/-- **Hermitian dilation `A'` of `A` (`main.tex:954-959`)**:
`A' = [[0, A], [Aᴴ, 0]]`. -/
def hermitianDilation {M N : Type*} (A : Matrix M N ℂ) : Matrix (M ⊕ N) (M ⊕ N) ℂ :=
  Matrix.fromBlocks 0 A Aᴴ 0

theorem hermitianDilation_isHermitian {M N : Type*} (A : Matrix M N ℂ) :
    (hermitianDilation A).IsHermitian := by
  ext i j
  cases i <;> cases j <;> simp [hermitianDilation, Matrix.conjTranspose_apply]

/-- The squared Frobenius norm of the Hermitian dilation satisfies `‖A'‖_F² = 2 ‖A‖_F²`
(`main.tex:971`). -/
theorem frobenius_norm_sq_hermitianDilation {M N : Type*} [Fintype M] [Fintype N]
    (A : Matrix M N ℂ) :
    ‖hermitianDilation A‖ ^ 2 = 2 * ‖A‖ ^ 2 := by
  rw [frobenius_norm_sq_complex (hermitianDilation A), frobenius_norm_sq_complex A,
    Fintype.sum_sum_type]
  simp only [Fintype.sum_sum_type, hermitianDilation, Matrix.fromBlocks_apply₁₁,
    Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
    Matrix.zero_apply, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    Finset.sum_const_zero, zero_add, add_zero, Matrix.conjTranspose_apply, norm_star]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ) (f := fun j i => ‖A i j‖ ^ 2)]
  ring

/-- `(A')ᴴ * A'` is block-diagonal: `fromBlocks (A * Aᴴ) 0 0 (Aᴴ * A)`. -/
theorem conjTranspose_mul_hermitianDilation {M N : Type*} [Fintype M] [Fintype N]
    (A : Matrix M N ℂ) :
    (hermitianDilation A)ᴴ * hermitianDilation A =
      Matrix.fromBlocks (A * Aᴴ) 0 0 (Aᴴ * A) := by
  rw [(hermitianDilation_isHermitian A).eq]
  simp [hermitianDilation, Matrix.fromBlocks_multiply]

/-- **Refutation 1 of Lemma 10 (`lemma: nghiem2025refined`, `main.tex:944-951`)**:
The claimed square-root transformation `(‖A‖_F⁻² Aᴴ A)^{1/2} = ‖A‖_F⁻¹ A` fails for every
Hermitian matrix `A` having a negative Rayleigh quotient (such as `A = -I` or the negative
semidefinite discrete Laplacian `A` of Lemma 1), because any positive semidefinite square root `S`
satisfies `0 ≤ Re ⟨v, S v⟩` for all `v`. -/
theorem not_psd_sqrt_eq_hermitian_of_neg_rayleigh {N : Type*} [Fintype N]
    {A S : Matrix N N ℂ} (hS : S.PosSemidef) {c : ℝ} (hc : 0 < c)
    {v : N → ℂ} (hv : (star v ⬝ᵥ (A *ᵥ v)).re < 0) :
    S ≠ ((c : ℂ) • A) := by
  intro heq
  have hnonneg : 0 ≤ (star v ⬝ᵥ (S *ᵥ v)).re :=
    (Complex.le_def.mp (hS.dotProduct_mulVec_nonneg v)).1
  rw [heq, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hnonneg
  nlinarith

/-- **Refutation 2 of Lemma 9 (`lemma: entrycomputablematrix`, `main.tex:953-971`)**:
For **every** nonzero matrix `A : Matrix M N ℂ`, its Hermitian dilation `A' = [[0, A], [Aᴴ, 0]]`
is **never** equal to any positive semidefinite matrix `S` (in particular never equal to
`CFC.sqrt (c • (A')ᴴ * A')`), because `A'` always attains a strictly negative Rayleigh quotient. -/
theorem not_psd_eq_smul_hermitianDilation {M N : Type*} [Finite M] [Finite N]
    {A : Matrix M N ℂ} (hA : A ≠ 0) {S : Matrix (M ⊕ N) (M ⊕ N) ℂ} (hS : S.PosSemidef)
    {c : ℝ} (hc : 0 < c) :
    S ≠ ((c : ℂ) • hermitianDilation A) := by
  classical
  have : Fintype M := Fintype.ofFinite M
  have : Fintype N := Fintype.ofFinite N
  have hex : ∃ i j, A i j ≠ 0 := by
    by_contra h
    push Not at h
    exact hA (Matrix.ext h)
  obtain ⟨i₀, j₀, hne⟩ := hex
  let u : M → ℂ := fun i => if i = i₀ then A i₀ j₀ else 0
  let v : N → ℂ := fun j => if j = j₀ then -1 else 0
  let w : M ⊕ N → ℂ := Sum.elim u v
  have hneg : (star w ⬝ᵥ (hermitianDilation A *ᵥ w)).re < 0 := by
    have hnorm : star (A i₀ j₀) * A i₀ j₀ = ((‖A i₀ j₀‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
    have h1 : star w ⬝ᵥ (hermitianDilation A *ᵥ w) =
        -((2 : ℂ) * ((‖A i₀ j₀‖ ^ 2 : ℝ) : ℂ)) := by
      simp only [dotProduct, Matrix.mulVec, Fintype.sum_sum_type, Pi.star_apply, w,
        Sum.elim_inl, Sum.elim_inr, hermitianDilation, Matrix.fromBlocks_apply₁₁,
        Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
        Matrix.zero_apply, zero_mul, Finset.sum_const_zero, zero_add, add_zero,
        Matrix.conjTranspose_apply, u, v]
      have hL : (∑ x : M, star (if x = i₀ then A i₀ j₀ else 0) *
            ∑ j : N, A x j * (if j = j₀ then -1 else 0)) = -((‖A i₀ j₀‖ ^ 2 : ℝ) : ℂ) := by
        rw [Finset.sum_eq_single i₀]
        · rw [Finset.sum_eq_single j₀]
          · simp only [ite_true, mul_neg, mul_one]
            linear_combination -hnorm
          · intro j _ hj; simp [hj]
          · simp
        · intro i _ hi; simp [hi]
        · simp
      have hR : (∑ x : N, star (if x = j₀ then (-1 : ℂ) else 0) *
            ∑ i : M, star (A i x) * (if i = i₀ then A i₀ j₀ else 0)) =
          -((‖A i₀ j₀‖ ^ 2 : ℝ) : ℂ) := by
        rw [Finset.sum_eq_single j₀]
        · rw [Finset.sum_eq_single i₀]
          · simp only [ite_true, star_neg, star_one, neg_mul, one_mul]
            linear_combination -hnorm
          · intro i _ hi; simp [hi]
          · simp
        · intro j _ hj; simp [hj]
        · simp
      rw [hL, hR]
      ring
    rw [h1]
    simp only [Complex.neg_re, Complex.mul_re, Complex.re_ofNat, Complex.ofReal_re,
      Complex.im_ofNat, Complex.ofReal_im, mul_zero, sub_zero]
    have hpos : 0 < ‖A i₀ j₀‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hne)
    linarith
  exact not_psd_sqrt_eq_hermitian_of_neg_rayleigh hS hc hneg

private lemma posSemidef_fromBlocks_diag {M N : Type*} [Finite M] [Finite N]
    {A : Matrix M M ℂ} {D : Matrix N N ℂ} (hA : A.PosSemidef) (hD : D.PosSemidef) :
    (Matrix.fromBlocks A 0 0 D).PosSemidef := by
  have : Fintype M := Fintype.ofFinite M
  have : Fintype N := Fintype.ofFinite N
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ ?_
  · ext i j
    cases i <;> cases j <;>
      simp [Matrix.conjTranspose_apply, Matrix.IsHermitian.apply hA.1,
        Matrix.IsHermitian.apply hD.1]
  · intro x
    have hsplit :
        star x ⬝ᵥ (Matrix.fromBlocks A 0 0 D *ᵥ x) =
          star (x ∘ Sum.inl) ⬝ᵥ (A *ᵥ (x ∘ Sum.inl)) +
            star (x ∘ Sum.inr) ⬝ᵥ (D *ᵥ (x ∘ Sum.inr)) := by
      simp [dotProduct, Matrix.mulVec, Fintype.sum_sum_type]
    rw [hsplit]
    exact add_nonneg (hA.dotProduct_mulVec_nonneg _) (hD.dotProduct_mulVec_nonneg _)

/-- **Refutation 3 of Lemma 9 (`main.tex:964-971`) — Top-Left Block Vanishes Identically**:
For any square matrix `A : Matrix N N ℂ` and `c ≥ 0`, the positive semidefinite square root
`S = fromBlocks (CFC.sqrt (c • (A * Aᴴ))) 0 0 (CFC.sqrt (c • (Aᴴ * A)))` satisfies
`S.PosSemidef` and `S * S = c • (A')ᴴ * A'`, and multiplying by the block-swap matrix
`X ⊗ I = [[0, I], [I, 0]]` produces **top-left block `0`**, NOT `c^(1/2) • A`. -/
theorem hermitianDilation_psd_sqrt_mul_swap_topLeft_eq_zero {N : Type*} [Fintype N] [DecidableEq N]
    (A : Matrix N N ℂ) (c : ℝ) (hc : 0 ≤ c) :
    let S : Matrix (N ⊕ N) (N ⊕ N) ℂ :=
      Matrix.fromBlocks (CFC.sqrt (((c : ℂ) • (A * Aᴴ)))) 0 0
        (CFC.sqrt (((c : ℂ) • (Aᴴ * A))))
    let Xswap : Matrix (N ⊕ N) (N ⊕ N) ℂ := Matrix.fromBlocks 0 1 1 0
    S.PosSemidef ∧
      S * S = ((c : ℂ) • ((hermitianDilation A)ᴴ * hermitianDilation A)) ∧
      ∀ i j : N, (S * Xswap) (Sum.inl i) (Sum.inl j) = 0 := by
  intro S Xswap
  have hAAH : (((c : ℂ) • (A * Aᴴ))).PosSemidef := by
    have h1 : (A * Aᴴ).PosSemidef := Matrix.posSemidef_self_mul_conjTranspose A
    simpa [Complex.real_smul] using h1.smul hc
  have hAHA : (((c : ℂ) • (Aᴴ * A))).PosSemidef := by
    have h1 : (Aᴴ * A).PosSemidef := Matrix.posSemidef_conjTranspose_mul_self A
    simpa [Complex.real_smul] using h1.smul hc
  have hS1 : (CFC.sqrt ((c : ℂ) • (A * Aᴴ))).PosSemidef :=
    Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)
  have hS2 : (CFC.sqrt ((c : ℂ) • (Aᴴ * A))).PosSemidef :=
    Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)
  refine ⟨posSemidef_fromBlocks_diag hS1 hS2, ?_, ?_⟩
  · rw [conjTranspose_mul_hermitianDilation]
    simp only [S, Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
      CFC.sqrt_mul_sqrt_self _ hAAH.nonneg, CFC.sqrt_mul_sqrt_self _ hAHA.nonneg,
      Matrix.fromBlocks_smul, smul_zero]
  · intro i j
    simp [S, Xswap, Matrix.fromBlocks_multiply]

/-- **Refutation 4 of Lemma 10's complexity (`main.tex:925`, `944-951`)**:
For any nonzero matrix `A : Matrix M N ℂ`, the normalized Gram matrix `G = ‖A‖_F⁻² • (Aᴴ * A)`
has `Tr(G) = 1`, so any uniform lower bound `lamMin` on its nonzero eigenvalues satisfies
`(#nonzero eigenvalues) * lamMin ≤ 1` (i.e., condition number `κ_G ≥ rank(A)`). -/
theorem normalized_gram_trace_eq_one_and_min_eig_le_inv_rank {M N : Type*}
    [Fintype M] [Fintype N] [DecidableEq N] {A : Matrix M N ℂ} (hA : A ≠ 0) :
    let G : Matrix N N ℂ := (((‖A‖ ^ 2 : ℝ) : ℂ)⁻¹) • (Aᴴ * A)
    G.trace = 1 ∧
      ∀ (hG : G.IsHermitian) (lamMin : ℝ),
        (∀ i : N, hG.eigenvalues i ≠ 0 → lamMin ≤ hG.eigenvalues i) →
        (Finset.univ.filter fun i : N => hG.eigenvalues i ≠ 0).card * lamMin ≤ 1 := by
  intro G
  have hnorm_pos : 0 < ‖A‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hA)
  have htr_eq : (Aᴴ * A).trace = ((‖A‖ ^ 2 : ℝ) : ℂ) := by
    rw [Matrix.trace, frobenius_norm_sq_complex A]
    push_cast
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Complex.star_def, Complex.conj_mul']
  have hGtr : G.trace = 1 := by
    simp only [G, Matrix.trace_smul, smul_eq_mul, htr_eq]
    exact inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hnorm_pos.ne')
  refine ⟨hGtr, ?_⟩
  intro hG lamMin hlam
  have hsum_eig : ∑ i : N, hG.eigenvalues i = 1 := by
    have htr := hG.trace_eq_sum_eigenvalues
    rw [hGtr] at htr
    have hre := congrArg Complex.re htr
    simpa using hre.symm
  have hsum_filter : ∑ i ∈ Finset.univ.filter (fun i : N => hG.eigenvalues i ≠ 0),
      hG.eigenvalues i = 1 := by
    rw [← hsum_eig, Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : hG.eigenvalues i = 0
    · simp [hi]
    · simp [hi]
  calc
    ((Finset.univ.filter fun i : N => hG.eigenvalues i ≠ 0).card : ℝ) * lamMin
        = ∑ _i ∈ Finset.univ.filter (fun i : N => hG.eigenvalues i ≠ 0), lamMin := by
          rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ i ∈ Finset.univ.filter (fun i : N => hG.eigenvalues i ≠ 0), hG.eigenvalues i := by
          refine Finset.sum_le_sum fun i hi => hlam i (Finset.mem_filter.mp hi).2
    _ = 1 := hsum_filter

end RefutationLemma9And10

section RefutationAppendixF

open Polynomial Set

/-- **Refutation 1 of Appendix F (`sec: invertinglarge`, `main.tex:1580-1592`)**:
The rescaled polynomial `P'(x) = F * P(x)` violates the mandatory QSVT bound `|P'(x)| ≤ 1` on
`[-1, 1]` whenever `|P(1) - 1| ≤ ε'/F` and `F > 1 + ε'`. -/
theorem appendixF_rescaled_poly_violates_qsvt_bound {P : ℝ[X]} {F ε' : ℝ}
    (hF : 0 < F) (happrox : |P.eval 1 - 1| ≤ ε' / F) (hbig : 1 + ε' < F) :
    1 < |(C F * P).eval 1| := by
  have h1 : 1 - ε' / F ≤ P.eval 1 := by linarith [(abs_le.mp happrox).1]
  have h2 : F - ε' ≤ F * P.eval 1 := by
    have := mul_le_mul_of_nonneg_left h1 hF.le
    have hcancel : F * (1 - ε' / F) = F - ε' := by field_simp [hF.ne']
    linarith
  have h3 : 1 < F * P.eval 1 := by linarith
  simp only [eval_mul, eval_C]
  exact h3.trans_le (le_abs_self _)

/-- **Refutation 2 of Appendix F (`sec: invertinglarge`, `main.tex:1562-1592`) via Bernstein's
Inequality (`CslibFrontier.Foundations.Analysis.MarkovBrothersInequality`)**:
Any real polynomial `Q` satisfying the QSVT bound `|Q(x)| ≤ 1` on `[-1, 1]` that approximates the
rescaled inverse `x ↦ 1 / (κ * F * x)` to error `ε` (`ε < 1/4`) on the spectrum interval
`[1 / (κ * F), 1 / F]` (`κ ≥ 2`, `F ≥ 2`) MUST have degree at least
`(√3 / 2) * (1/2 - 2ε) * κ * F = Ω(κ * F)`. -/
theorem appendixF_poly_degree_lower_bound {Q : ℝ[X]} {κ F ε : ℝ}
    (hκ : 2 ≤ κ) (hF : 2 ≤ F) (hε : ε < 1 / 4)
    (hQ_bound : ∀ y ∈ Icc (-1 : ℝ) 1, |Q.eval y| ≤ 1)
    (hQ_approx : ∀ x ∈ Icc (1 / (κ * F)) (1 / F), |Q.eval x - 1 / (κ * F * x)| ≤ ε) :
    (Real.sqrt 3 / 2) * (1 / 2 - 2 * ε) * (κ * F) ≤ (Q.natDegree : ℝ) := by
  have hκF_pos : 0 < κ * F := by nlinarith
  let a : ℝ := 1 / (κ * F)
  let b : ℝ := 2 / (κ * F)
  have hab : a < b := by
    dsimp only [a, b]
    exact div_lt_div_of_pos_right (by norm_num) hκF_pos
  have ha_mem : a ∈ Icc (1 / (κ * F)) (1 / F) := by
    refine ⟨le_rfl, ?_⟩
    rw [div_le_div_iff₀ hκF_pos (by linarith)]
    nlinarith
  have hb_mem : b ∈ Icc (1 / (κ * F)) (1 / F) := by
    refine ⟨hab.le, ?_⟩
    rw [div_le_div_iff₀ hκF_pos (by linarith)]
    nlinarith
  have hQa : 1 - ε ≤ Q.eval a := by
    have h := hQ_approx a ha_mem
    have hval : 1 / (κ * F * a) = 1 := by
      dsimp only [a]
      field_simp [hκF_pos.ne']
    rw [hval] at h
    linarith [(abs_le.mp h).1]
  have hQb : Q.eval b ≤ 1 / 2 + ε := by
    have h := hQ_approx b hb_mem
    have hval : 1 / (κ * F * b) = 1 / 2 := by
      dsimp only [b]
      field_simp [hκF_pos.ne']
    rw [hval] at h
    linarith [(abs_le.mp h).2]
  have hcont : ContinuousOn (fun t => Q.eval t) (Icc a b) := Q.continuous.continuousOn
  have hdiff : DifferentiableOn ℝ (fun t => Q.eval t) (Ioo a b) :=
    Q.differentiable.differentiableOn
  obtain ⟨ξ, hξ_mem, hξ_deriv⟩ := exists_deriv_eq_slope (fun t => Q.eval t) hab hcont hdiff
  have hderiv_eq : deriv (fun t => Q.eval t) ξ = (Polynomial.derivative Q).eval ξ :=
    (Polynomial.hasDerivAt Q ξ).deriv
  rw [hderiv_eq] at hξ_deriv
  have hba : b - a = 1 / (κ * F) := by
    dsimp only [a, b]
    ring
  have hslope_le : (Polynomial.derivative Q).eval ξ ≤ -((1 / 2 - 2 * ε) * (κ * F)) := by
    rw [hξ_deriv, hba, one_div, div_inv_eq_mul]
    nlinarith
  have habs_deriv : (1 / 2 - 2 * ε) * (κ * F) ≤ |(Polynomial.derivative Q).eval ξ| := by
    rw [abs_of_nonpos (by nlinarith)]
    linarith
  have hξ_pos : 0 < ξ := lt_trans (by positivity : 0 < a) hξ_mem.1
  have hξ_le_half : ξ ≤ 1 / 2 := by
    have hb_le : b ≤ 1 / 2 := by
      dsimp only [b]
      rw [div_le_div_iff₀ hκF_pos (by norm_num : (0 : ℝ) < 2)]
      nlinarith
    exact hξ_mem.2.le.trans hb_le
  have hξ_Icc : ξ ∈ Icc (-1 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hsqrt_ge : Real.sqrt 3 / 2 ≤ Real.sqrt (1 - ξ ^ 2) := by
    have hsq : (3 / 4 : ℝ) ≤ 1 - ξ ^ 2 := by nlinarith
    have h1 : Real.sqrt (3 / 4) ≤ Real.sqrt (1 - ξ ^ 2) := Real.sqrt_le_sqrt hsq
    have h2 : Real.sqrt (3 / 4) = Real.sqrt 3 / 2 := by
      rw [Real.sqrt_div (by norm_num), show Real.sqrt 4 = 2 by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    linarith
  have hbern := Polynomial.sqrt_mul_abs_eval_derivative_le (n := Q.natDegree) le_rfl hQ_bound hξ_Icc
  rw [mul_one] at hbern
  have hcomb : (Real.sqrt 3 / 2) * ((1 / 2 - 2 * ε) * (κ * F)) ≤
      Real.sqrt (1 - ξ ^ 2) * |(Polynomial.derivative Q).eval ξ| :=
    mul_le_mul hsqrt_ge habs_deriv (by nlinarith) (Real.sqrt_nonneg _)
  linarith

/-- **Asymptotic Refutation of Appendix F (`sec: invertinglarge`, `main.tex:1564`, `1592`)**:
No constant `C > 0` allows QSVT inversion polynomials of degree `≤ C * Real.log F` uniformly in
`F = ‖A‖_F ≥ 2` (for fixed `κ = 2`, `ε = 1/8`). -/
theorem not_log_degree_qsvt_matrix_inversion :
    ¬ ∃ C : ℝ, ∀ F : ℝ, 2 ≤ F →
      ∃ Q : ℝ[X],
        (Q.natDegree : ℝ) ≤ C * Real.log F ∧
        (∀ y ∈ Icc (-1 : ℝ) 1, |Q.eval y| ≤ 1) ∧
        (∀ x ∈ Icc (1 / (2 * F)) (1 / F), |Q.eval x - 1 / (2 * F * x)| ≤ 1 / 8) := by
  rintro ⟨C, hC⟩
  let R : ℝ := max 2 (8 * max C 1 + 1)
  let F : ℝ := R ^ 2
  have hR2 : 2 ≤ R := le_max_left _ _
  have hF : 2 ≤ F := by dsimp only [F]; nlinarith
  obtain ⟨Q, hdeg, hbound, happrox⟩ := hC F hF
  have hlb := appendixF_poly_degree_lower_bound (κ := 2) (F := F) (ε := 1 / 8)
    le_rfl hF (by norm_num) hbound happrox
  have hsqrt3 : (1 : ℝ) ≤ Real.sqrt 3 := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]
    norm_num
  have hlb' : (1 / 4 : ℝ) * F ≤ (Q.natDegree : ℝ) := by nlinarith
  have hsqrtF : Real.sqrt F = R := Real.sqrt_sq (by linarith)
  have hlog_le : Real.log F ≤ 2 * R := by
    have hF_pos : 0 < F := by linarith
    have hR_pos : 0 < R := by linarith
    have h1 := Real.log_le_sub_one_of_pos hR_pos
    have h2 : Real.log F = 2 * Real.log R := by
      rw [← hsqrtF, Real.log_sqrt hF_pos.le]
      ring
    linarith
  have hC_le : C * Real.log F ≤ max C 1 * (2 * R) := by
    have hlog_nn : 0 ≤ Real.log F := Real.log_nonneg (by linarith)
    calc
      C * Real.log F ≤ max C 1 * Real.log F :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) hlog_nn
      _ ≤ max C 1 * (2 * R) :=
        mul_le_mul_of_nonneg_left hlog_le (by positivity)
  have hRbig : 8 * max C 1 + 1 ≤ R := le_max_right _ _
  have hgt : max C 1 * (2 * R) < (1 / 4 : ℝ) * F := by
    dsimp only [F]
    have hRpos : 0 < R := by linarith
    nlinarith
  linarith

end RefutationAppendixF

end

end Papers.arxiv_2309_10800
