module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qipeng Liu, Ran Raz, Wei Zhan,
   "Memory-Sample Lower Bounds for Learning with Classical-Quantum Hybrid Memory",
   arXiv:2303.00209, https://arxiv.org/abs/2303.00209. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/


public import Papers.arxiv_2303_00209.Defs
public import Papers.arxiv_2303_00209.QuantumInfo
public import Cslib.Probability.PMF
public import CslibFrontier.Foundations.Quantum.DensityMatrix.Holevo
import CslibFrontier.Foundations.Quantum.DensityMatrix.ClassicalQuantumEntropy
import CslibFrontier.Foundations.Quantum.DensityMatrix.RelativeEntropy
import CslibFrontier.Foundations.Quantum.DensityMatrix.TraceDistanceDataProcessing
import CslibFrontier.Probability.Divergence
import CslibFrontier.Probability.Entropy
import Mathlib.Analysis.Convex.SpecificFunctions.Pow

/-!
# Appendix C Quantum Extractors, Dependency Measure, and Lemmas C.1–C.2

Formalizes `X`-strong `(q, r)`-quantum extractors, the trace-distance dependency measure
`ξ^ρ(X; V)`, Eq. `eq:tauv`, **Lemma C.1** (`lemma:C1`), and **Lemma C.2**
(`appendix_linear_quantum.tex:7-93`).
-/

public section

namespace Papers.arxiv_2303_00209

open Matrix Finset Cslib.Quantum Cslib.Probability.PMF
open scoped MatrixOrder ComplexOrder Kronecker

section AppendixC

variable {X A : Type*}

/-- A quantum register `V` (whose normalized state given `(A, X) = (a, x)` is `ρV a x`)
depends only on `f(A, X)` (`appendix_linear_quantum.tex:9`). -/
def DependsOnlyOn {V α : Type*} (ρV : A → X → Matrix V V ℂ) (f : A → X → α) : Prop :=
  ∀ a a' x x', f a x = f a' x' → ρV a x = ρV a' x'

theorem dependsOnlyOn_iff {V α : Type*} {ρV : A → X → Matrix V V ℂ} {f : A → X → α} :
    DependsOnlyOn ρV f ↔ ∀ a a' x x', f a x = f a' x' → ρV a x = ρV a' x' := by rfl

/-- Marginal quantum state `ρ_V = (|A| · |X|)⁻¹ ∑_{a, x} ρ_{V|a,x}` of a classical–quantum
system `ρ_{AXV}` with uniform independent `(A, X)`. -/
noncomputable def margVOfAXV [Fintype A] [Fintype X] {V : Type*}
    (ρV : A → X → Matrix V V ℂ) : Matrix V V ℂ :=
  ((Fintype.card A * Fintype.card X : ℝ)⁻¹ : ℂ) • ∑ a : A, ∑ x : X, ρV a x

theorem margVOfAXV_apply [Fintype A] [Fintype X] {V : Type*} (ρV : A → X → Matrix V V ℂ)
    (i j : V) :
    margVOfAXV ρV i j =
      ((Fintype.card A * Fintype.card X : ℝ)⁻¹ : ℂ) * ∑ a : A, ∑ x : X, ρV a x i j := by
  simp [margVOfAXV, Matrix.smul_apply, Matrix.sum_apply]

theorem isDensityMatrix_margVOfAXV [Fintype A] [Nonempty A] [Fintype X] [Nonempty X]
    {V : Type*} [Fintype V] {ρV : A → X → Matrix V V ℂ}
    (hρV : ∀ a x, IsDensityMatrix (ρV a x)) : IsDensityMatrix (margVOfAXV ρV) := by
  have hcA : (0 : ℝ) < Fintype.card A := Nat.cast_pos.mpr Fintype.card_pos
  have hcX : (0 : ℝ) < Fintype.card X := Nat.cast_pos.mpr Fintype.card_pos
  refine ⟨?_, ?_⟩
  · have hpos : (0 : ℝ) ≤ (Fintype.card A * Fintype.card X : ℝ)⁻¹ := by positivity
    have hsm : margVOfAXV ρV =
        ((Fintype.card A * Fintype.card X : ℝ)⁻¹ : ℝ) • ∑ a : A, ∑ x : X, ρV a x := by
      ext i j; simp [margVOfAXV, Complex.real_smul]
    rw [hsm]
    exact (posSemidef_sum _ fun a _ => posSemidef_sum _ fun x _ => (hρV a x).posSemidef).smul hpos
  · rw [margVOfAXV, trace_smul, trace_sum]
    simp_rw [trace_sum, (hρV _ _).trace_eq_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      mul_one, smul_eq_mul]
    push_cast
    have hneA : (Fintype.card A : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
    have hneX : (Fintype.card X : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
    field_simp [hneA, hneX]

/-- Classical–quantum system `ρ_{M(A,X)XV}` (`appendix_linear_quantum.tex:14`), indexed by
`V × (Bool × X)`, with `(b, x)`-block equal to
`(|A| · |X|)⁻¹ ∑_{a : signToBool (M a x) = b} ρV a x`. -/
noncomputable def cqSystemOfBXV [Fintype A] [Fintype X] [DecidableEq X] {V : Type*}
    (M : A → X → ℝ) (ρV : A → X → Matrix V V ℂ) : Matrix (V × (Bool × X)) (V × (Bool × X)) ℂ :=
  Matrix.of fun ⟨i, b, x⟩ ⟨j, b', x'⟩ =>
    if b = b' ∧ x = x' then
      ((Fintype.card A * Fintype.card X : ℝ)⁻¹ : ℂ) *
        ∑ a ∈ Finset.univ.filter (fun a : A => signToBool (M a x) = b), ρV a x i j
    else 0

theorem cqSystemOfBXV_apply [Fintype A] [Fintype X] [DecidableEq X] {V : Type*}
    (M : A → X → ℝ) (ρV : A → X → Matrix V V ℂ) (i j : V) (b b' : Bool) (x x' : X) :
    cqSystemOfBXV M ρV (i, b, x) (j, b', x') =
      if b = b' ∧ x = x' then
        ((Fintype.card A * Fintype.card X : ℝ)⁻¹ : ℂ) *
          ∑ a ∈ Finset.univ.filter (fun a : A => signToBool (M a x) = b), ρV a x i j
      else 0 := by rfl

/-- Uniform-bit product reference state `U ⊗ ρ_X ⊗ ρ_V` (`appendix_linear_quantum.tex:12`),
indexed by `V × (Bool × X)` to align directly with `cqSystemOfBXV`. -/
noncomputable def unifProdBXV [Fintype A] [Fintype X] [DecidableEq X] {V : Type*}
    (ρV : A → X → Matrix V V ℂ) : Matrix (V × (Bool × X)) (V × (Bool × X)) ℂ :=
  margVOfAXV ρV ⊗ₖ
    (((2 : ℂ)⁻¹ • (1 : Matrix Bool Bool ℂ)) ⊗ₖ
      ((Fintype.card X : ℂ)⁻¹ • (1 : Matrix X X ℂ)))

theorem unifProdBXV_apply [Fintype A] [Fintype X] [DecidableEq X] {V : Type*}
    (ρV : A → X → Matrix V V ℂ) (i j : V) (b b' : Bool) (x x' : X) :
    unifProdBXV ρV (i, b, x) (j, b', x') =
      margVOfAXV ρV i j *
        (((2 : ℂ)⁻¹ * (if b = b' then 1 else 0)) *
          ((Fintype.card X : ℂ)⁻¹ * (if x = x' then 1 else 0))) := by
  simp [unifProdBXV, kroneckerMap_apply, Matrix.smul_apply, Matrix.one_apply]

/-- **`X`-strong `(q, r)`-quantum extractor** (`appendix_linear_quantum.tex:11-14`):
for every classical–quantum system `ρ_{AXV}` whose `q`-qubit subsystem `V` depends only on `A`,
`‖ρ_{M(A,X)XV} - U ⊗ ρ_X ⊗ ρ_V‖_Tr ≤ 2^{-r}`. -/
def IsXStrongQuantumExtractor [Fintype A] [Fintype X] [DecidableEq X]
    (M : A → X → ℝ) (q : ℕ) (r : ℝ) : Prop :=
  ∀ (ρV : A → X → Matrix (QubitBasis q) (QubitBasis q) ℂ),
    (∀ a x, IsDensityMatrix (ρV a x)) →
    DependsOnlyOn ρV (fun a _ => a) →
    (cqSystemOfBXV M ρV - unifProdBXV ρV).traceNorm ≤ (2 : ℝ) ^ (-r)

theorem isXStrongQuantumExtractor_iff [Fintype A] [Fintype X] [DecidableEq X]
    (M : A → X → ℝ) (q : ℕ) (r : ℝ) :
    IsXStrongQuantumExtractor M q r ↔
      ∀ (ρV : A → X → Matrix (QubitBasis q) (QubitBasis q) ℂ),
        (∀ a x, IsDensityMatrix (ρV a x)) →
        DependsOnlyOn ρV (fun a _ => a) →
        (cqSystemOfBXV M ρV - unifProdBXV ρV).traceNorm ≤ (2 : ℝ) ^ (-r) := by rfl

/-- Dependency measure `ξ^ρ(X; V) = inf_{τ_V} ‖ρ_{XV} - ρ_X ⊗ τ_V‖_Tr` over density operators
`τ_V` on `V` (`appendix_linear_quantum.tex:30-33`). -/
noncomputable def quantumDependency [Fintype X] [DecidableEq X] {V : Type*} [Fintype V]
    [DecidableEq V] (p : PMF X) (ρV : X → Matrix V V ℂ) : ℝ :=
  ⨅ τ : {τ : Matrix V V ℂ // IsDensityMatrix τ},
    (classicalQuantumState p ρV - τ.1 ⊗ₖ diagonal fun x => ((p x).toReal : ℂ)).traceNorm


/-- Trace distance between a classical–quantum state and a product state equals the average of
block trace norms. -/
theorem traceNorm_cq_sub_prod [Fintype X] [DecidableEq X] {V : Type*} [Fintype V] [DecidableEq V]
    (p : PMF X) (ρV : X → Matrix V V ℂ) (τ : Matrix V V ℂ) :
    (classicalQuantumState p ρV - τ ⊗ₖ diagonal fun x => ((p x).toReal : ℂ)).traceNorm =
      ∑ x : X, (p x).toReal * (ρV x - τ).traceNorm := by
  have hmat : classicalQuantumState p ρV - τ ⊗ₖ diagonal (fun x => ((p x).toReal : ℂ)) =
      Matrix.of fun (a b : V × X) =>
        if a.2 = b.2 then ((((p a.2).toReal : ℝ) : ℂ) • (ρV a.2 - τ)) a.1 b.1 else 0 := by
    ext ⟨i, x⟩ ⟨j, y⟩
    simp only [Matrix.sub_apply, classicalQuantumState, blockDiagonal_apply, kroneckerMap_apply,
      diagonal_apply, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, Complex.real_smul]
    by_cases hxy : x = y
    · subst hxy
      simp only [ite_true]
      ring
    · simp [hxy]
  rw [hmat, traceNorm_blockDiag_eq_sum (B := fun x => (((p x).toReal : ℝ) : ℂ) • (ρV x - τ))]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [traceNorm_smul, Complex.norm_real, Real.norm_of_nonneg ENNReal.toReal_nonneg]

theorem quantumDependency_nonneg [Fintype X] [DecidableEq X] {V : Type*} [Fintype V] [DecidableEq V]
    (p : PMF X) (ρV : X → Matrix V V ℂ) : 0 ≤ quantumDependency p ρV :=
  Real.iInf_nonneg fun _ => traceNorm_nonneg _

theorem quantumDependency_le [Fintype X] [DecidableEq X] {V : Type*} [Fintype V] [DecidableEq V]
    (p : PMF X) (ρV : X → Matrix V V ℂ) {τ : Matrix V V ℂ} (hτ : IsDensityMatrix τ) :
    quantumDependency p ρV ≤
      (classicalQuantumState p ρV - τ ⊗ₖ diagonal fun x => ((p x).toReal : ℂ)).traceNorm := by
  have hbdd : BddBelow (Set.range fun t : {t : Matrix V V ℂ // IsDensityMatrix t} =>
      (classicalQuantumState p ρV - t.1 ⊗ₖ diagonal fun x => ((p x).toReal : ℂ)).traceNorm) :=
    ⟨0, by rintro _ ⟨_, rfl⟩; exact traceNorm_nonneg _⟩
  exact ciInf_le hbdd ⟨τ, hτ⟩

theorem le_quantumDependency [Fintype X] [DecidableEq X] {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] (p : PMF X) (ρV : X → Matrix V V ℂ) {c : ℝ}
    (h : ∀ τ : Matrix V V ℂ, IsDensityMatrix τ →
      c ≤ (classicalQuantumState p ρV - τ ⊗ₖ diagonal fun x => ((p x).toReal : ℂ)).traceNorm) :
    c ≤ quantumDependency p ρV := by
  have hne : Nonempty {τ : Matrix V V ℂ // IsDensityMatrix τ} := by
    refine ⟨⟨(Fintype.card V : ℂ)⁻¹ • 1, ?_, ?_⟩⟩
    · have hcast : ((Fintype.card V : ℂ)⁻¹ • (1 : Matrix V V ℂ)) =
          ((Fintype.card V : ℝ)⁻¹ : ℝ) • (1 : Matrix V V ℂ) := by
        ext i j; simp [Complex.real_smul]
      rw [hcast]; exact PosSemidef.one.smul (by positivity)
    · rw [trace_smul, trace_one, smul_eq_mul]
      exact inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_pos.ne')
  exact le_ciInf fun τ => h τ.1 τ.2

/-- **Equation `eq:tauv`** (`appendix_linear_quantum.tex:34-38`): taking `τ_V = ρ_V` is within a
factor of `2` of optimal in `quantumDependency`. -/
theorem eq_tauv [Fintype X] [DecidableEq X] {V : Type*} [Fintype V] [DecidableEq V]
    (p : PMF X) (ρV : X → Matrix V V ℂ) (τ : Matrix V V ℂ) :
    let ρAvg := ∑ x : X, (p x).toReal • ρV x
    (classicalQuantumState p ρV - ρAvg ⊗ₖ diagonal fun x => ((p x).toReal : ℂ)).traceNorm ≤
      (classicalQuantumState p ρV - τ ⊗ₖ diagonal fun x => ((p x).toReal : ℂ)).traceNorm +
        (ρAvg - τ).traceNorm ∧
    (ρAvg - τ).traceNorm ≤
      (classicalQuantumState p ρV - τ ⊗ₖ diagonal fun x => ((p x).toReal : ℂ)).traceNorm := by
  intro ρAvg
  have hdiff : (classicalQuantumState p ρV - ρAvg ⊗ₖ diagonal fun x => ((p x).toReal : ℂ)) =
      (classicalQuantumState p ρV - τ ⊗ₖ diagonal fun x => ((p x).toReal : ℂ)) +
        ((τ - ρAvg) ⊗ₖ diagonal fun x => ((p x).toReal : ℂ)) := by
    ext ⟨i, x⟩ ⟨j, y⟩
    simp only [Matrix.sub_apply, Matrix.add_apply, kroneckerMap_apply]
    ring
  have hprod_tr : ((τ - ρAvg) ⊗ₖ diagonal fun x => ((p x).toReal : ℂ)).traceNorm =
      (ρAvg - τ).traceNorm := by
    have h1 : (τ - ρAvg) ⊗ₖ diagonal (fun x => ((p x).toReal : ℂ)) =
        Matrix.of fun (a b : V × X) =>
          if a.2 = b.2 then ((((p a.2).toReal : ℝ) : ℂ) • (τ - ρAvg)) a.1 b.1 else 0 := by
      ext ⟨i, x⟩ ⟨j, y⟩
      simp only [kroneckerMap_apply, diagonal_apply, Matrix.of_apply, Matrix.smul_apply,
        smul_eq_mul]
      by_cases hxy : x = y <;> simp [hxy, mul_comm]
    rw [h1, traceNorm_blockDiag_eq_sum (B := fun x => (((p x).toReal : ℝ) : ℂ) • (τ - ρAvg))]
    have h2 : ∑ x : X, ((((p x).toReal : ℝ) : ℂ) • (τ - ρAvg)).traceNorm =
        (∑ x : X, (p x).toReal) * (τ - ρAvg).traceNorm := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [traceNorm_smul, Complex.norm_real, Real.norm_of_nonneg ENNReal.toReal_nonneg]
    rw [h2, sum_toReal p, one_mul, ← traceNorm_neg (ρAvg - τ), neg_sub]
  have hpart : partialTraceRight
      (classicalQuantumState p ρV - τ ⊗ₖ diagonal fun x => ((p x).toReal : ℂ)) = ρAvg - τ := by
    ext i j
    simp only [partialTraceRight_apply, Matrix.sub_apply, classicalQuantumState,
      blockDiagonal_apply, kroneckerMap_apply, diagonal_apply, ite_true, Finset.sum_sub_distrib,
      ρAvg, Matrix.sum_apply, Matrix.smul_apply, Complex.real_smul, ← Finset.mul_sum,
      ← Complex.ofReal_sum, sum_toReal p, Complex.ofReal_one, mul_one]
  refine ⟨?_, ?_⟩
  · rw [hdiff]
    exact (traceNorm_add_le _ _).trans_eq (by rw [hprod_tr])
  · rw [← hpart]
    exact traceNorm_partialTraceRight_le _

/-- Corollary of `eq_tauv`: `‖ρ_{XV} - ρ_X ⊗ ρ_V‖_Tr ≤ 2 · ξ^ρ(X; V)`. -/
theorem traceNorm_cq_sub_marginal_le_two_mul_dep [Fintype X] [DecidableEq X] {V : Type*}
    [Fintype V] [DecidableEq V] [Nonempty V] (p : PMF X) (ρV : X → Matrix V V ℂ) :
    (classicalQuantumState p ρV -
      (∑ x : X, (p x).toReal • ρV x) ⊗ₖ diagonal fun x => ((p x).toReal : ℂ)).traceNorm ≤
      2 * quantumDependency p ρV := by
  have hne : Nonempty {τ : Matrix V V ℂ // IsDensityMatrix τ} := by
    refine ⟨⟨(Fintype.card V : ℂ)⁻¹ • 1, ?_⟩⟩
    refine ⟨?_, ?_⟩
    · have hnn : (0 : ℝ) ≤ (Fintype.card V : ℝ)⁻¹ := by positivity
      have hcast : ((Fintype.card V : ℂ)⁻¹ • (1 : Matrix V V ℂ)) =
          ((Fintype.card V : ℝ)⁻¹ : ℝ) • (1 : Matrix V V ℂ) := by
        ext i j; simp [Complex.real_smul]
      rw [hcast]
      exact PosSemidef.one.smul hnn
    · rw [trace_smul, trace_one, smul_eq_mul]
      exact inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_pos.ne')
  rw [quantumDependency, Real.mul_iInf_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  refine le_ciInf fun τ => ?_
  obtain ⟨h1, h2⟩ := eq_tauv p ρV τ.1
  linarith

/-- General dimension form of **Lemma C.1** (`lemma:C1`, `appendix_linear_quantum.tex:45-47`):
for any finite `V`, `(1 / 2) ξ^ρ(X; V)² ≤ I^ρ(X; V) ≤ log₂(|V|) · ξ^ρ(X; V) + 2 √(ξ^ρ(X; V))`. -/
theorem lemma_C1_general [Fintype X] [DecidableEq X] {V : Type*} [Fintype V] [DecidableEq V]
    (p : PMF X) {ρV : X → Matrix V V ℂ} (hρV : ∀ x, IsDensityMatrix (ρV x)) :
    (1 / 2 : ℝ) * (quantumDependency p ρV) ^ 2 ≤ holevoInformation p ρV ∧
    holevoInformation p ρV ≤
      Real.logb 2 (Fintype.card V) * quantumDependency p ρV +
        2 * Real.sqrt (quantumDependency p ρV) := by
  let ρAvg : Matrix V V ℂ := ∑ x : X, (p x).toReal • ρV x
  have hρAvg : IsDensityMatrix ρAvg := by
    rw [show ρAvg = partialTraceRight (classicalQuantumState p ρV) from
      (partialTraceRight_classicalQuantumState p ρV).symm]
    exact (isDensityMatrix_classicalQuantumState p hρV).partialTraceRight
  have hVne : Nonempty V := by
    by_contra h
    rw [not_nonempty_iff] at h
    have htr := hρAvg.trace_eq_one
    simp [Matrix.trace] at htr
  set D := (classicalQuantumState p ρV - ρAvg ⊗ₖ diagonal fun x => ((p x).toReal : ℂ)).traceNorm
  have hD_eq : D = ∑ x : X, (p x).toReal * (ρV x - ρAvg).traceNorm :=
    traceNorm_cq_sub_prod p ρV ρAvg
  refine ⟨?_, ?_⟩
  · -- Lower bound via Quantum Pinsker + Cauchy–Schwarz.
    have hξ_le_D : quantumDependency p ρV ≤ D := quantumDependency_le p ρV hρAvg
    have hsq_le : D ^ 2 ≤ ∑ x : X, (p x).toReal * (ρV x - ρAvg).traceNorm ^ 2 := by
      rw [hD_eq]
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset X)
        (fun x => Real.sqrt (p x).toReal)
        (fun x => Real.sqrt (p x).toReal * (ρV x - ρAvg).traceNorm)
      have hL : ∑ x : X, Real.sqrt (p x).toReal *
          (Real.sqrt (p x).toReal * (ρV x - ρAvg).traceNorm) =
          ∑ x : X, (p x).toReal * (ρV x - ρAvg).traceNorm :=
        Finset.sum_congr rfl fun x _ => by
          rw [← mul_assoc, Real.mul_self_sqrt ENNReal.toReal_nonneg]
      have hR1 : ∑ x : X, Real.sqrt (p x).toReal ^ 2 = 1 := by
        simp_rw [Real.sq_sqrt ENNReal.toReal_nonneg]
        exact sum_toReal p
      have hR2 : ∑ x : X, (Real.sqrt (p x).toReal * (ρV x - ρAvg).traceNorm) ^ 2 =
          ∑ x : X, (p x).toReal * (ρV x - ρAvg).traceNorm ^ 2 :=
        Finset.sum_congr rfl fun x _ => by
          rw [mul_pow, Real.sq_sqrt ENNReal.toReal_nonneg]
      rw [hL, hR1, one_mul, hR2] at hcs
      exact hcs
    have hpinsker_sum : (1 / 2 : ℝ) * ∑ x : X, (p x).toReal * (ρV x - ρAvg).traceNorm ^ 2 ≤
        Real.log 2 * holevoInformation p ρV := by
      have hmi := mutualInformation_classicalQuantumState_eq_holevoInformation p hρV
      rw [mutualInformation_classicalQuantumState_eq_coe_sum p hρV, WithTop.coe_eq_coe] at hmi
      rw [← hmi, partialTraceRight_classicalQuantumState p ρV, Finset.mul_sum]
      refine Finset.sum_le_sum fun x _ => ?_
      by_cases hx : x ∈ p.support
      · have hsup : SupportLE (ρV x) ρAvg := by
          rw [show ρAvg = partialTraceRight (classicalQuantumState p ρV) from
            (partialTraceRight_classicalQuantumState p ρV).symm]
          exact supportLE_partialTraceRight_classicalQuantumState p hρV hx
        have hp := half_traceNorm_sq_le_relativeEntropyReal (hρV x) hρAvg hsup
        calc (1 / 2 : ℝ) * ((p x).toReal * (ρV x - ρAvg).traceNorm ^ 2)
            = (p x).toReal * ((1 / 2 : ℝ) * (ρV x - ρAvg).traceNorm ^ 2) := by ring
          _ ≤ (p x).toReal * relativeEntropyReal (ρV x) ρAvg :=
            mul_le_mul_of_nonneg_left hp ENNReal.toReal_nonneg
      · have h0 : (p x).toReal = 0 := by simp [(p.apply_eq_zero_iff x).mpr hx]
        simp [h0]
    have hlog2_le1 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
      linarith
    have hhol_nn : 0 ≤ holevoInformation p ρV := holevoInformation_nonneg p hρV
    have hsq_ξ : (quantumDependency p ρV) ^ 2 ≤ D ^ 2 :=
      pow_le_pow_left₀ (quantumDependency_nonneg p ρV) hξ_le_D 2
    calc (1 / 2 : ℝ) * (quantumDependency p ρV) ^ 2
        ≤ (1 / 2 : ℝ) * D ^ 2 := mul_le_mul_of_nonneg_left hsq_ξ (by norm_num)
      _ ≤ (1 / 2 : ℝ) * ∑ x : X, (p x).toReal * (ρV x - ρAvg).traceNorm ^ 2 :=
        mul_le_mul_of_nonneg_left hsq_le (by norm_num)
      _ ≤ Real.log 2 * holevoInformation p ρV := hpinsker_sum
      _ ≤ 1 * holevoInformation p ρV := mul_le_mul_of_nonneg_right hlog2_le1 hhol_nn
      _ = holevoInformation p ρV := one_mul _
  · -- Upper bound via Fannes–Audenaert + concavity of `√` + `eq_tauv`.
    have hhol_eq : holevoInformation p ρV =
        ∑ x : X, (p x).toReal * (vonNeumannEntropy ρAvg - vonNeumannEntropy (ρV x)) := by
      rw [holevoInformation]
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, sum_toReal p, one_mul]
      rfl
    have hterm_le : ∀ x : X,
        vonNeumannEntropy ρAvg - vonNeumannEntropy (ρV x) ≤
          ((ρV x - ρAvg).traceNorm / 2) * Real.logb 2 (Fintype.card V) +
            2 * Real.sqrt ((ρV x - ρAvg).traceNorm / 2) := fun x => by
      have hfa := abs_vonNeumannEntropy_sub_le_sqrt (hρV x) hρAvg
      rw [traceDistance] at hfa
      linarith [(neg_le_abs _).trans hfa]
    have hD_bound : holevoInformation p ρV ≤
        (Real.logb 2 (Fintype.card V) / 2) * D + 2 * Real.sqrt (D / 2) := by
      rw [hhol_eq]
      have h1 : ∑ x : X, (p x).toReal * (vonNeumannEntropy ρAvg - vonNeumannEntropy (ρV x)) ≤
          ∑ x : X, (p x).toReal *
            (((ρV x - ρAvg).traceNorm / 2) * Real.logb 2 (Fintype.card V) +
              2 * Real.sqrt ((ρV x - ρAvg).traceNorm / 2)) :=
        Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hterm_le x) ENNReal.toReal_nonneg
      have h2 : ∑ x : X, (p x).toReal *
            (((ρV x - ρAvg).traceNorm / 2) * Real.logb 2 (Fintype.card V) +
              2 * Real.sqrt ((ρV x - ρAvg).traceNorm / 2)) =
          (Real.logb 2 (Fintype.card V) / 2) * D +
            2 * ∑ x : X, (p x).toReal * Real.sqrt ((ρV x - ρAvg).traceNorm / 2) := by
        simp_rw [mul_add, Finset.sum_add_distrib, hD_eq, Finset.mul_sum]
        congr 1 <;> refine Finset.sum_congr rfl fun x _ => by ring
      have hjensen : ∑ x : X, (p x).toReal * Real.sqrt ((ρV x - ρAvg).traceNorm / 2) ≤
          Real.sqrt (D / 2) := by
        have hj := Real.strictConcaveOn_sqrt.concaveOn.le_map_sum (t := Finset.univ)
          (w := fun x => (p x).toReal) (p := fun x => (ρV x - ρAvg).traceNorm / 2)
          (fun _ _ => ENNReal.toReal_nonneg) (sum_toReal p)
          (fun x _ => div_nonneg (traceNorm_nonneg _) (by norm_num))
        have havg : ∑ x : X, (p x).toReal • ((ρV x - ρAvg).traceNorm / 2) = D / 2 := by
          simp only [smul_eq_mul, hD_eq, Finset.sum_div]
          exact Finset.sum_congr rfl fun x _ => by ring
        rw [havg] at hj
        simpa only [smul_eq_mul] using hj
      linarith
    have hD_le_2ξ : D ≤ 2 * quantumDependency p ρV :=
      traceNorm_cq_sub_marginal_le_two_mul_dep p ρV
    have hlogV_nn : 0 ≤ Real.logb 2 (Fintype.card V) :=
      Real.logb_nonneg (by norm_num) (by exact_mod_cast Fintype.card_pos (α := V))
    have hpart1 : (Real.logb 2 (Fintype.card V) / 2) * D ≤
        Real.logb 2 (Fintype.card V) * quantumDependency p ρV := by
      have := mul_le_mul_of_nonneg_left hD_le_2ξ (div_nonneg hlogV_nn (by norm_num : (0 : ℝ) ≤ 2))
      linarith
    have hpart2 : 2 * Real.sqrt (D / 2) ≤ 2 * Real.sqrt (quantumDependency p ρV) := by
      have : D / 2 ≤ quantumDependency p ρV := by linarith
      exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt this) (by norm_num)
    linarith

/-- **Lemma C.1** (`lemma:C1`, `appendix_linear_quantum.tex:45-47`): when `V` consists of `q`
qubits, `(1 / 2) ξ^ρ(X; V)² ≤ I^ρ(X; V) ≤ q · ξ^ρ(X; V) + 2 √(ξ^ρ(X; V))`. -/
theorem lemma_C1 [Fintype X] [DecidableEq X] {q : ℕ} (p : PMF X)
    {ρV : X → Matrix (QubitBasis q) (QubitBasis q) ℂ} (hρV : ∀ x, IsDensityMatrix (ρV x)) :
    (1 / 2 : ℝ) * (quantumDependency p ρV) ^ 2 ≤ holevoInformation p ρV ∧
    holevoInformation p ρV ≤
      (q : ℝ) * quantumDependency p ρV + 2 * Real.sqrt (quantumDependency p ρV) := by
  have h := lemma_C1_general p hρV
  have hcard : Real.logb 2 (Fintype.card (QubitBasis q)) = (q : ℝ) := by
    simp [Real.logb_pow]
  rwa [hcard] at h

/-- Conditional state `ρ_{BV|x}` on `V × Bool` given `X = x` for the CQ system `ρ_{M(A,X)XV}`. -/
noncomputable def condBVOfX [Fintype A] {V : Type*} (M : A → X → ℝ)
    (ρV : A → X → Matrix V V ℂ) (x : X) : Matrix (V × Bool) (V × Bool) ℂ :=
  Matrix.of fun ⟨i, b⟩ ⟨j, b'⟩ =>
    if b = b' then
      ((Fintype.card A : ℝ)⁻¹ : ℂ) *
        ∑ a ∈ Finset.univ.filter (fun a : A => signToBool (M a x) = b), ρV a x i j
    else 0

theorem condBVOfX_apply [Fintype A] {V : Type*} (M : A → X → ℝ) (ρV : A → X → Matrix V V ℂ)
    (x : X) (i j : V) (b b' : Bool) :
    condBVOfX M ρV x (i, b) (j, b') =
      if b = b' then
        ((Fintype.card A : ℝ)⁻¹ : ℂ) *
          ∑ a ∈ Finset.univ.filter (fun a : A => signToBool (M a x) = b), ρV a x i j
      else 0 := by rfl

theorem isDensityMatrix_condBVOfX [Fintype A] [Nonempty A] {V : Type*} [Fintype V]
    (M : A → X → ℝ) {ρV : A → X → Matrix V V ℂ} (hρV : ∀ a x, IsDensityMatrix (ρV a x)) (x : X) :
    IsDensityMatrix (condBVOfX M ρV x) := by
  have hcA : (0 : ℝ) < Fintype.card A := Nat.cast_pos.mpr Fintype.card_pos
  have hblock : ∀ b : Bool, (Matrix.of fun (i j : V) =>
      ((Fintype.card A : ℝ)⁻¹ : ℂ) *
        ∑ a ∈ Finset.univ.filter (fun a : A => signToBool (M a x) = b), ρV a x i j).PosSemidef :=
    fun b => by
      have heq : (Matrix.of fun (i j : V) =>
          ((Fintype.card A : ℝ)⁻¹ : ℂ) *
            ∑ a ∈ Finset.univ.filter (fun a : A => signToBool (M a x) = b), ρV a x i j) =
          (Fintype.card A : ℝ)⁻¹ •
            ∑ a ∈ Finset.univ.filter (fun a : A => signToBool (M a x) = b), ρV a x := by
        ext i j; simp [Complex.real_smul, Matrix.sum_apply]
      rw [heq]
      exact (posSemidef_sum _ fun a _ => (hρV a x).posSemidef).smul (inv_nonneg.mpr hcA.le)
  refine ⟨?_, ?_⟩
  · rw [posSemidef_iff_dotProduct_mulVec]
    refine ⟨?_, fun u => ?_⟩
    · ext ⟨i, b⟩ ⟨j, b'⟩
      simp only [conjTranspose_apply, condBVOfX, Matrix.of_apply]
      by_cases hbb' : b' = b
      · subst hbb'
        simp only [ite_true, star_mul', star_sum]
        congr 1
        · simp
        · refine Finset.sum_congr rfl fun a _ => ?_
          simpa [conjTranspose_apply] using
            congrFun (congrFun (hρV a x).posSemidef.isHermitian.eq i) j
      · simp [hbb', Ne.symm hbb']
    · have hsum : star u ⬝ᵥ (condBVOfX M ρV x *ᵥ u) =
          ∑ b : Bool, star (fun i => u (i, b)) ⬝ᵥ
            ((Matrix.of fun (i j : V) =>
              ((Fintype.card A : ℝ)⁻¹ : ℂ) *
                ∑ a ∈ Finset.univ.filter (fun a : A => signToBool (M a x) = b), ρV a x i j) *ᵥ
              (fun i => u (i, b))) := by
        simp only [dotProduct, mulVec, Fintype.sum_prod_type_right]
        refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun i _ => ?_
        congr 1
        rw [Finset.sum_eq_single b]
        · refine Finset.sum_congr rfl fun j _ => by simp [condBVOfX]
        · intro b' _ hb'
          exact Finset.sum_eq_zero fun j _ => by simp [condBVOfX, Ne.symm hb']
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hsum]
      exact Finset.sum_nonneg fun b _ => (hblock b).dotProduct_mulVec_nonneg _
  · simp only [Matrix.trace, diag_apply, Fintype.sum_prod_type_right]
    have htr_b : ∀ b : Bool, ∑ i : V, condBVOfX M ρV x (i, b) (i, b) =
        ((Fintype.card A : ℝ)⁻¹ : ℂ) *
          ((Finset.univ.filter (fun a : A => signToBool (M a x) = b)).card : ℂ) := fun b => by
      simp only [condBVOfX, Matrix.of_apply, ite_true, ← Finset.mul_sum]
      congr 1
      rw [Finset.sum_comm]
      have h1 : ∀ a : A, ∑ i : V, ρV a x i i = 1 := fun a => (hρV a x).trace_eq_one
      simp_rw [h1, Finset.sum_const, nsmul_eq_mul, mul_one]
    simp_rw [htr_b, ← Finset.mul_sum, Fintype.sum_bool]
    have hpart : (Finset.univ.filter (fun a : A => signToBool (M a x) = true)).card +
        (Finset.univ.filter (fun a : A => signToBool (M a x) = false)).card = Fintype.card A := by
      have hcompl : Finset.univ.filter (fun a : A => signToBool (M a x) = false) =
          Finset.univ.filter (fun a : A => ¬ signToBool (M a x) = true) := by
        ext a; cases signToBool (M a x) <;> simp
      rw [hcompl]
      simp_rw [Finset.card_eq_sum_ones]
      exact (Finset.sum_filter_add_sum_filter_not _ _ _).trans (by simp)
    have hpartC : ((Finset.univ.filter (fun a : A => signToBool (M a x) = true)).card : ℂ) +
        ((Finset.univ.filter (fun a : A => signToBool (M a x) = false)).card : ℂ) =
        (Fintype.card A : ℂ) := by exact_mod_cast hpart
    rw [hpartC]
    exact inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_pos.ne')

private theorem vonNeumannEntropy_cq {K W : Type*} [Fintype K] [DecidableEq K] [Fintype W]
    [DecidableEq W] (μ : PMF K) (σ : K → Matrix W W ℂ) (hσ : ∀ k, IsDensityMatrix (σ k)) :
    vonNeumannEntropy (classicalQuantumState μ σ) =
      entropy μ + ∑ k : K, (μ k).toReal * vonNeumannEntropy (σ k) := by
  let M := classicalQuantumState μ σ
  have hM : IsDensityMatrix M := isDensityMatrix_classicalQuantumState μ hσ
  have hM_spec : ∀ k : K, ∃ U : unitaryGroup W ℂ,
      (U : Matrix W W ℂ)ᴴ * σ k * (U : Matrix W W ℂ) =
        diagonal fun i : W => (((hσ k).posSemidef.isHermitian.eigenvalues i : ℝ) : ℂ) :=
    fun k =>
      ⟨(hσ k).posSemidef.isHermitian.eigenvectorUnitary, by
        have hdiag : diagonal (RCLike.ofReal ∘ (hσ k).posSemidef.isHermitian.eigenvalues) =
            diagonal fun i : W =>
              (((hσ k).posSemidef.isHermitian.eigenvalues i : ℝ) : ℂ) := by
          congr 1
        have hs := (hσ k).posSemidef.isHermitian.conjStarAlgAut_star_eigenvectorUnitary
        rw [hdiag, Unitary.conjStarAlgAut_star_apply] at hs
        simpa only [Unitary.coe_star, Matrix.star_eq_conjTranspose] using hs⟩
  choose Uk hUk using hM_spec
  let U : Matrix (W × K) (W × K) ℂ :=
    Matrix.of fun p q => if p.2 = q.2 then (Uk p.2 : Matrix W W ℂ) p.1 q.1 else 0
  have hU_conj : Uᴴ * M * U = diagonal fun p : W × K =>
      (((μ p.2).toReal * (hσ p.2).posSemidef.isHermitian.eigenvalues p.1 : ℝ) : ℂ) := by
    ext ⟨i, k⟩ ⟨j, k'⟩
    rw [diagonal_apply]
    by_cases hkk' : k = k'
    · subst hkk'
      have h1 : (Uᴴ * M * U) (i, k) (j, k) =
          (((μ k).toReal : ℝ) : ℂ) *
            ((Uk k : Matrix W W ℂ)ᴴ * σ k * (Uk k : Matrix W W ℂ)) i j := by
        rw [Matrix.mul_apply, Fintype.sum_prod_type_right, Finset.sum_eq_single k]
        · simp only [Matrix.mul_apply, Fintype.sum_prod_type_right, Finset.mul_sum]
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [Finset.sum_eq_single k]
          · simp only [U, M, classicalQuantumState, blockDiagonal_apply, Matrix.of_apply,
              conjTranspose_apply, Matrix.smul_apply, ite_true, Complex.real_smul,
              Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun a _ => by ring
          · intro r _ hr
            exact Finset.sum_eq_zero fun a _ => by
              simp [M, classicalQuantumState, blockDiagonal_apply, hr]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro r _ hr
          exact Finset.sum_eq_zero fun b _ => by simp [U, hr]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [h1, hUk k, diagonal_apply]
      by_cases hij : i = j
      · subst hij; simp [← Complex.ofReal_mul]
      · simp [hij]
    · have hne : (i, k) ≠ (j, k') := fun h => hkk' (Prod.mk.inj h).2
      simp only [hne, ite_false]
      rw [Matrix.mul_apply]
      refine Finset.sum_eq_zero fun ⟨b, r⟩ _ => ?_
      by_cases hr : r = k'
      · subst hr
        rw [Matrix.mul_apply]
        have h0 : ∑ p : W × K, Uᴴ (i, k) p * M p (b, r) = 0 :=
          Finset.sum_eq_zero fun ⟨a, s⟩ _ => by
            by_cases hs : s = r
            · subst hs
              simp [U, conjTranspose_apply, Ne.symm hkk']
            · simp [M, classicalQuantumState, blockDiagonal_apply, hs]
        rw [h0, zero_mul]
      · simp [U, hr]
  have hU_iso' : (Uᴴ)ᴴ * Uᴴ = 1 := by
    rw [conjTranspose_conjTranspose]
    ext ⟨i, k⟩ ⟨j, k'⟩
    rw [Matrix.mul_apply, Matrix.one_apply]
    by_cases hkk' : k = k'
    · subst hkk'
      have h1 : ∑ p : W × K, U (i, k) p * Uᴴ p (j, k) =
          ∑ a : W, (Uk k : Matrix W W ℂ) i a * (Uk k : Matrix W W ℂ)ᴴ a j := by
        rw [Fintype.sum_prod_type_right, Finset.sum_eq_single k]
        · refine Finset.sum_congr rfl fun a _ => by simp [U, conjTranspose_apply]
        · intro r _ hr; exact Finset.sum_eq_zero fun a _ => by simp [U, Ne.symm hr]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [h1]
      have hu := Unitary.coe_mul_star_self (Uk k)
      have hij := congrFun (congrFun hu i) j
      simpa [Matrix.mul_apply, Matrix.one_apply, Unitary.coe_star,
        Matrix.star_eq_conjTranspose] using hij
    · simp only [Prod.mk.injEq, hkk', and_false, ite_false]
      exact Finset.sum_eq_zero fun p _ => by
        by_cases hp : k = p.2
        · have : ¬ k' = p.2 := fun h => hkk' (hp.trans h.symm)
          simp [U, conjTranspose_apply, this]
        · simp [U, hp]
  have hS_eq : vonNeumannEntropy M = vonNeumannEntropy (Uᴴ * M * U) := by
    have := vonNeumannEntropy_conj_isometry hU_iso' hM.posSemidef.isHermitian
    simpa [conjTranspose_conjTranspose] using this.symm
  rw [hS_eq, hU_conj, vonNeumannEntropy_diagonal, Fintype.sum_prod_type_right, entropy_eq_sum]
  have hinner : ∀ k : K,
      ∑ i : W, Real.negMulLog ((μ k).toReal * (hσ k).posSemidef.isHermitian.eigenvalues i) =
        Real.negMulLog (μ k).toReal +
          (μ k).toReal *
            ∑ i : W, Real.negMulLog ((hσ k).posSemidef.isHermitian.eigenvalues i) := fun k => by
    simp_rw [Real.negMulLog_mul, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
    have htr : ∑ i : W, (hσ k).posSemidef.isHermitian.eigenvalues i = 1 := by
      have := congrArg Complex.re (hσ k).posSemidef.isHermitian.trace_eq_sum_eigenvalues
      rw [(hσ k).trace_eq_one, Complex.one_re, Complex.re_sum] at this
      simpa using this.symm
    rw [htr, one_mul]
  simp_rw [hinner, Finset.sum_add_distrib, add_div, Finset.sum_div]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [vonNeumannEntropy_eq_sum_eigenvalues (hσ k).posSemidef.isHermitian, mul_div_assoc]

/-- **Lemma C.2** (`appendix_linear_quantum.tex:74-77`):
if `M` is an `X`-strong `(q, r)`-quantum extractor and `V` is a `q`-qubit subsystem depending
only on `A`, then `I^ρ(X; M(A, X), V) ≤ 2 (n + q) · 2^{-r / 2}` where `n = log₂ |X|`. -/
theorem lemma_C2 [Fintype A] [Nonempty A] [Fintype X] [DecidableEq X] [Nonempty X]
    {M : A → X → ℝ} {q : ℕ} {r : ℝ} (hM : IsXStrongQuantumExtractor M q r)
    {ρV : A → X → Matrix (QubitBasis q) (QubitBasis q) ℂ}
    (hρV : ∀ a x, IsDensityMatrix (ρV a x)) (hdep : DependsOnlyOn ρV (fun a _ => a)) :
    holevoInformation (uniformOfFintype X) (condBVOfX M ρV) ≤
      2 * (Real.logb 2 (Fintype.card X) + (q : ℝ)) * (2 : ℝ) ^ (-r / 2) := by
  let n : ℝ := Real.logb 2 (Fintype.card X)
  have hn_nn : 0 ≤ n := Real.logb_nonneg (by norm_num) (by exact_mod_cast Fintype.card_pos (α := X))
  have hcond_dm : ∀ x, IsDensityMatrix (condBVOfX M ρV x) := isDensityMatrix_condBVOfX M hρV
  -- Edge case `|X| = 1`: uniform `X` has zero Shannon entropy, so Holevo info is `0`.
  by_cases hX1 : Fintype.card X = 1
  · have hle := holevoInformation_le_entropy (uniformOfFintype X) hcond_dm
    rw [entropy_uniform, hX1, Nat.cast_one, Real.logb_one] at hle
    exact hle.trans (by positivity)
  have hX_ge2 : 2 ≤ Fintype.card X := by
    have := Fintype.card_pos (α := X); omega
  have hn_ge1 : 1 ≤ n := by
    dsimp only [n]
    rw [← Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
    exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by exact_mod_cast hX_ge2)
  -- Construct the `B`-marginal `pB : PMF Bool` and conditional states `ρXV_b`.
  let cnt : Bool → ℕ := fun b =>
    (Finset.univ.filter fun p : A × X => signToBool (M p.1 p.2) = b).card
  have hcnt_sum : cnt true + cnt false = Fintype.card A * Fintype.card X := by
    have hcompl : Finset.univ.filter (fun p : A × X => signToBool (M p.1 p.2) = false) =
        Finset.univ.filter (fun p : A × X => ¬ signToBool (M p.1 p.2) = true) := by
      ext p; cases signToBool (M p.1 p.2) <;> simp
    dsimp only [cnt]
    rw [hcompl]
    simp_rw [Finset.card_eq_sum_ones]
    exact (Finset.sum_filter_add_sum_filter_not _ _ _).trans (by simp [Fintype.card_prod])
  let pB_real : Bool → ℝ := fun b => (cnt b : ℝ) / (Fintype.card A * Fintype.card X : ℝ)
  have hpB_nn : ∀ b, 0 ≤ pB_real b := fun _ => by positivity
  have hpB_sum : pB_real true + pB_real false = 1 := by
    dsimp only [pB_real]
    rw [← add_div]
    have hnum : (cnt true : ℝ) + (cnt false : ℝ) = (Fintype.card A * Fintype.card X : ℝ) := by
      exact_mod_cast hcnt_sum
    rw [hnum, div_self (by positivity)]
  have hpB_hasSum : HasSum (fun b : Bool => ENNReal.ofReal (pB_real b)) 1 := by
    have h := hasSum_fintype (fun b : Bool => ENNReal.ofReal (pB_real b))
    rwa [Fintype.sum_bool, ← ENNReal.ofReal_add (hpB_nn true) (hpB_nn false),
      hpB_sum, ENNReal.ofReal_one] at h
  let pB : PMF Bool := ⟨fun b => ENNReal.ofReal (pB_real b), hpB_hasSum⟩
  have hpB_toReal : ∀ b, (pB b).toReal = pB_real b := fun b => ENNReal.toReal_ofReal (hpB_nn b)
  let ρV_avg : Matrix (QubitBasis q) (QubitBasis q) ℂ := margVOfAXV ρV
  have hρV_avg : IsDensityMatrix ρV_avg := isDensityMatrix_margVOfAXV hρV
  let ρXV_prod : Matrix (QubitBasis q × X) (QubitBasis q × X) ℂ :=
    ρV_avg ⊗ₖ ((Fintype.card X : ℂ)⁻¹ • (1 : Matrix X X ℂ))
  have hρXV_prod : IsDensityMatrix ρXV_prod := by
    have heq : ρXV_prod = classicalQuantumState (uniformOfFintype X) (fun _ => ρV_avg) := by
      ext ⟨i, x⟩ ⟨j, y⟩
      simp only [ρXV_prod, classicalQuantumState, blockDiagonal_apply, kroneckerMap_apply,
        Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, uniformOfFintype_apply,
        ENNReal.toReal_inv, ENNReal.toReal_natCast, Complex.real_smul]
      by_cases hxy : x = y <;> simp [hxy, mul_comm]
    rw [heq]
    exact isDensityMatrix_classicalQuantumState _ (fun _ => hρV_avg)
  let rawB : Bool → Matrix (QubitBasis q × X) (QubitBasis q × X) ℂ := fun b =>
    Matrix.of fun ⟨i, x⟩ ⟨j, y⟩ =>
      if x = y then
        ((Fintype.card A * Fintype.card X : ℝ)⁻¹ : ℂ) *
          ∑ a ∈ Finset.univ.filter (fun a : A => signToBool (M a x) = b), ρV a x i j
      else 0
  have hrawB_psd : ∀ b, (rawB b).PosSemidef := fun b => by
    have hblk : ∀ x : X, (Matrix.of fun (i j : QubitBasis q) =>
        ((Fintype.card A * Fintype.card X : ℝ)⁻¹ : ℂ) *
          ∑ a ∈ Finset.univ.filter (fun a : A => signToBool (M a x) = b), ρV a x i j).PosSemidef :=
      fun x => by
        have heq : (Matrix.of fun (i j : QubitBasis q) =>
            ((Fintype.card A * Fintype.card X : ℝ)⁻¹ : ℂ) *
              ∑ a ∈ Finset.univ.filter (fun a : A => signToBool (M a x) = b), ρV a x i j) =
            ((Fintype.card A * Fintype.card X : ℝ)⁻¹) •
              ∑ a ∈ Finset.univ.filter (fun a : A => signToBool (M a x) = b), ρV a x := by
          ext i j; simp [Complex.real_smul, Matrix.sum_apply]
        rw [heq]
        exact (posSemidef_sum _ fun a _ => (hρV a x).posSemidef).smul (by positivity)
    rw [posSemidef_iff_dotProduct_mulVec]
    refine ⟨?_, fun u => ?_⟩
    · ext ⟨i, x⟩ ⟨j, y⟩
      simp only [conjTranspose_apply, rawB, Matrix.of_apply]
      by_cases hxy : y = x
      · subst hxy
        simp only [ite_true, star_mul', star_sum]
        congr 1
        · simp
        · refine Finset.sum_congr rfl fun a _ => ?_
          simpa [conjTranspose_apply] using
            congrFun (congrFun (hρV a y).posSemidef.isHermitian.eq i) j
      · simp [hxy, Ne.symm hxy]
    · have hsum : star u ⬝ᵥ (rawB b *ᵥ u) =
          ∑ x : X, star (fun i => u (i, x)) ⬝ᵥ
            ((Matrix.of fun (i j : QubitBasis q) =>
              ((Fintype.card A * Fintype.card X : ℝ)⁻¹ : ℂ) *
                ∑ a ∈ Finset.univ.filter (fun a : A => signToBool (M a x) = b), ρV a x i j) *ᵥ
              (fun i => u (i, x))) := by
        simp only [dotProduct, mulVec, Fintype.sum_prod_type_right]
        refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun i _ => ?_
        congr 1
        rw [Finset.sum_eq_single x]
        · refine Finset.sum_congr rfl fun j _ => by simp [rawB]
        · intro y _ hy; exact Finset.sum_eq_zero fun j _ => by simp [rawB, Ne.symm hy]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hsum]
      exact Finset.sum_nonneg fun x _ => (hblk x).dotProduct_mulVec_nonneg _
  have hrawB_tr : ∀ b, (rawB b).trace = (pB_real b : ℂ) := fun b => by
    simp only [Matrix.trace, diag_apply, Fintype.sum_prod_type_right]
    have hx : ∀ x : X, ∑ i : QubitBasis q, rawB b (i, x) (i, x) =
        ((Fintype.card A * Fintype.card X : ℝ)⁻¹ : ℂ) *
          ((Finset.univ.filter (fun a : A => signToBool (M a x) = b)).card : ℂ) := fun x => by
      simp only [rawB, Matrix.of_apply, ite_true, ← Finset.mul_sum]
      congr 1
      rw [Finset.sum_comm]
      have h1 : ∀ a : A, ∑ i : QubitBasis q, ρV a x i i = 1 := fun a => (hρV a x).trace_eq_one
      simp_rw [h1, Finset.sum_const, nsmul_eq_mul, mul_one]
    simp_rw [hx, ← Finset.mul_sum]
    have hcard_eq : ∑ x : X, (Finset.univ.filter (fun a : A => signToBool (M a x) = b)).card =
        cnt b := by
      dsimp only [cnt]
      rw [Finset.card_eq_sum_ones, Finset.sum_filter, Fintype.sum_prod_type_right]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.card_eq_sum_ones, Finset.sum_filter]
    have hcardC : ∑ x : X, ((Finset.univ.filter (fun a : A => signToBool (M a x) = b)).card : ℂ) =
        (cnt b : ℂ) := by exact_mod_cast hcard_eq
    rw [hcardC]
    simp [pB_real, div_eq_inv_mul, mul_comm]
  let ρXV_b : Bool → Matrix (QubitBasis q × X) (QubitBasis q × X) ℂ := fun b =>
    if 0 < pB_real b then (pB_real b)⁻¹ • rawB b else ρXV_prod
  have hρXV_b : ∀ b, IsDensityMatrix (ρXV_b b) := fun b => by
    dsimp only [ρXV_b]
    split_ifs with hp
    · refine ⟨(hrawB_psd b).smul (inv_nonneg.mpr hp.le), ?_⟩
      rw [trace_smul, hrawB_tr b, Complex.real_smul, ← Complex.ofReal_mul, inv_mul_cancel₀ hp.ne',
        Complex.ofReal_one]
    · exact hρXV_prod
  have hρXV_b_mul : ∀ b, (pB b).toReal • ρXV_b b = rawB b := fun b => by
    rw [hpB_toReal b]
    dsimp only [ρXV_b]
    split_ifs with hp
    · rw [smul_smul, mul_inv_cancel₀ hp.ne', one_smul]
    · have h0 : pB_real b = 0 := le_antisymm (le_of_not_gt hp) (hpB_nn b)
      have htr0 : (rawB b).trace.re = 0 := by
        rw [hrawB_tr b, h0, Complex.ofReal_zero, Complex.zero_re]
      have hraw0 : rawB b = 0 := by
        have htn : (rawB b).traceNorm = 0 := by
          rw [traceNorm_of_posSemidef (hrawB_psd b), htr0]
        exact (traceNorm_eq_zero_iff _).mp htn
      rw [h0, zero_smul, hraw0]
  have hsum_rawB : rawB true + rawB false = ρXV_prod := by
    ext ⟨i, x⟩ ⟨j, y⟩
    simp only [Matrix.add_apply, rawB, Matrix.of_apply, ρXV_prod, kroneckerMap_apply,
      Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    by_cases hxy : x = y
    · subst hxy
      simp only [ite_true, mul_one, ← mul_add, ρV_avg, margVOfAXV, Matrix.smul_apply,
        Matrix.sum_apply, smul_eq_mul]
      have hpart : (∑ a ∈ Finset.univ.filter (fun a : A => signToBool (M a x) = true), ρV a x i j) +
          (∑ a ∈ Finset.univ.filter (fun a : A => signToBool (M a x) = false), ρV a x i j) =
          ∑ a : A, ρV a x i j := by
        have hcompl : Finset.univ.filter (fun a : A => signToBool (M a x) = false) =
            Finset.univ.filter (fun a : A => ¬ signToBool (M a x) = true) := by
          ext a; cases signToBool (M a x) <;> simp
        rw [hcompl]
        exact Finset.sum_filter_add_sum_filter_not _ _ _
      rw [hpart]
      have hconst : ∑ a : A, ∑ x' : X, ρV a x' i j =
          (Fintype.card X : ℂ) * ∑ a : A, ρV a x i j := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        have hsame : ∀ x' : X, ρV a x' i j = ρV a x i j := fun x' => by
          rw [hdep a a x' x rfl]
        simp_rw [hsame, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      rw [hconst]
      push_cast
      have hneX : (Fintype.card X : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
      field_simp [hneX]
    · simp [hxy]
  -- Step 1: Show `I^ρ(X; M(A, X), V) ≤ I^ρ(M(A, X); X, V)` via subadditivity + `V ⊥ X`.
  have hI_le_IB : holevoInformation (uniformOfFintype X) (condBVOfX M ρV) ≤
      holevoInformation pB ρXV_b := by
    let ρBXV_X := classicalQuantumState (uniformOfFintype X) (condBVOfX M ρV)
    let ρBXV_B := classicalQuantumState pB ρXV_b
    let ePerm : (QubitBasis q × Bool) × X ≃ (QubitBasis q × X) × Bool :=
      { toFun := fun ⟨⟨i, b⟩, x⟩ => ⟨⟨i, x⟩, b⟩
        invFun := fun ⟨⟨i, x⟩, b⟩ => ⟨⟨i, b⟩, x⟩
        left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
        right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl }
    let Pperm : Matrix ((QubitBasis q × X) × Bool) ((QubitBasis q × Bool) × X) ℂ :=
      Matrix.of fun q' p' => if q' = ePerm p' then 1 else 0
    have hPperm_iso : Ppermᴴ * Pperm = 1 := by
      ext p1 p2
      rw [Matrix.mul_apply, Matrix.one_apply, Finset.sum_eq_single (ePerm p1)]
      · simp [Pperm, conjTranspose_apply, ePerm.injective.eq_iff]
      · intro q' _ hq'; simp [Pperm, conjTranspose_apply, hq']
      · intro h; exact absurd (Finset.mem_univ _) h
    have hPperm_conj : Pperm * ρBXV_X * Ppermᴴ = ρBXV_B := by
      ext ⟨⟨i, x⟩, b⟩ ⟨⟨j, y⟩, b'⟩
      rw [Matrix.mul_apply, Finset.sum_eq_single ((j, b'), y)]
      · rw [Matrix.mul_apply, Finset.sum_eq_single ((i, b), x)]
        · simp only [Pperm, Matrix.of_apply, conjTranspose_apply, ePerm, Equiv.coe_fn_mk,
            ite_true, one_mul, mul_one, star_one, ρBXV_X, ρBXV_B, classicalQuantumState,
            blockDiagonal_apply]
          by_cases hbb' : b = b'
          · subst hbb'
            simp only [ite_true]
            rw [hρXV_b_mul b]
            simp only [rawB, Matrix.of_apply, condBVOfX, uniformOfFintype_apply,
              ENNReal.toReal_inv, ENNReal.toReal_natCast, Complex.real_smul, Matrix.smul_apply]
            by_cases hxy : x = y
            · subst hxy
              simp only [ite_true]; push_cast; ring
            · simp [hxy]
          · simp only [hbb', ite_false]
            by_cases hxy : x = y
            · subst hxy; simp [condBVOfX, hbb']
            · simp [hxy]
        · intro p' _ hp'
          have : ¬ ((i, x), b) = ePerm p' :=
            fun h => hp' (ePerm.injective (by simpa [ePerm] using h.symm))
          simp [Pperm, this]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro q' _ hq'
        have : ¬ ((j, y), b') = ePerm q' :=
          fun h => hq' (ePerm.injective (by simpa [ePerm] using h.symm))
        simp [Pperm, conjTranspose_apply, this]
      · intro h; exact absurd (Finset.mem_univ _) h
    -- Express both Holevo informations as `S(marg1) + S(marg2) - S(joint)`.
    have hS_joint : vonNeumannEntropy ρBXV_X = vonNeumannEntropy ρBXV_B := by
      rw [← hPperm_conj]
      exact (vonNeumannEntropy_conj_isometry hPperm_iso
        (isDensityMatrix_classicalQuantumState _ hcond_dm).posSemidef.isHermitian).symm
    have hSX := vonNeumannEntropy_cq (uniformOfFintype X) (condBVOfX M ρV) hcond_dm
    have hSB := vonNeumannEntropy_cq pB ρXV_b hρXV_b
    -- Identify the marginal `ρ_{BV} = ∑_x |X|⁻¹ condBVOfX x` and its partial traces.
    let ρBV : Matrix (QubitBasis q × Bool) (QubitBasis q × Bool) ℂ :=
      ∑ x : X, ((uniformOfFintype X x).toReal) • condBVOfX M ρV x
    have hρBV_dm : IsDensityMatrix ρBV := by
      rw [show ρBV = partialTraceRight ρBXV_X from
        (partialTraceRight_classicalQuantumState _ _).symm]
      exact (isDensityMatrix_classicalQuantumState _ hcond_dm).partialTraceRight
    have hptR_BV : partialTraceRight ρBV = ρV_avg := by
      ext i j
      simp only [partialTraceRight_apply, ρBV, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
        condBVOfX, Matrix.of_apply, ite_true, uniformOfFintype_apply, ENNReal.toReal_inv,
        ENNReal.toReal_natCast, Complex.real_smul, Complex.ofReal_inv, Fintype.sum_bool, ρV_avg,
        margVOfAXV]
      have hmerge : ∀ x : X,
          ((Fintype.card X : ℝ)⁻¹ : ℂ) * (((Fintype.card A : ℝ)⁻¹ : ℂ) *
            ∑ a ∈ Finset.univ.filter (fun a : A => signToBool (M a x) = true), ρV a x i j) +
          ((Fintype.card X : ℝ)⁻¹ : ℂ) * (((Fintype.card A : ℝ)⁻¹ : ℂ) *
            ∑ a ∈ Finset.univ.filter (fun a : A => signToBool (M a x) = false), ρV a x i j) =
          ((Fintype.card A * Fintype.card X : ℝ)⁻¹ : ℂ) * ∑ a : A, ρV a x i j := fun x => by
        have hpart :
            (∑ a ∈ Finset.univ.filter (fun a : A => signToBool (M a x) = true), ρV a x i j) +
            (∑ a ∈ Finset.univ.filter (fun a : A => signToBool (M a x) = false), ρV a x i j) =
            ∑ a : A, ρV a x i j := by
          have hcompl : Finset.univ.filter (fun a : A => signToBool (M a x) = false) =
              Finset.univ.filter (fun a : A => ¬ signToBool (M a x) = true) := by
            ext a; cases signToBool (M a x) <;> simp
          rw [hcompl]; exact Finset.sum_filter_add_sum_filter_not _ _ _
        rw [← mul_add, ← mul_add, hpart]; push_cast; ring
      rw [← Finset.sum_add_distrib, Finset.sum_congr rfl fun x _ => hmerge x, ← Finset.mul_sum]
      congr 1; exact Finset.sum_comm
    have hptL_BV : partialTraceLeft ρBV = diagonal fun b : Bool => ((pB b).toReal : ℂ) := by
      ext b b'
      simp only [partialTraceLeft_apply, diagonal_apply, ρBV, Matrix.sum_apply, Matrix.smul_apply,
        condBVOfX, Matrix.of_apply, uniformOfFintype_apply, ENNReal.toReal_inv,
        ENNReal.toReal_natCast, Complex.real_smul, Complex.ofReal_inv]
      by_cases hbb' : b = b'
      · subst hbb'
        simp only [ite_true, hpB_toReal b, pB_real]
        have h1 : ∀ x : X, ∑ i : QubitBasis q,
            ((Fintype.card X : ℝ)⁻¹ : ℂ) * (((Fintype.card A : ℝ)⁻¹ : ℂ) *
              ∑ a ∈ Finset.univ.filter (fun a : A => signToBool (M a x) = b), ρV a x i i) =
            ((Fintype.card A * Fintype.card X : ℝ)⁻¹ : ℂ) *
              ((Finset.univ.filter (fun a : A => signToBool (M a x) = b)).card : ℂ) := fun x => by
          rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_comm]
          have htr1 : ∀ a : A, ∑ i : QubitBasis q, ρV a x i i = 1 := fun a => (hρV a x).trace_eq_one
          simp_rw [htr1, Finset.sum_const, nsmul_eq_mul, mul_one]; push_cast; ring
        rw [Finset.sum_comm, Finset.sum_congr rfl fun x _ => h1 x, ← Finset.mul_sum]
        have hcard_eq : ∑ x : X, (Finset.univ.filter (fun a : A => signToBool (M a x) = b)).card =
            cnt b := by
          dsimp only [cnt]
          rw [Finset.card_eq_sum_ones, Finset.sum_filter, Fintype.sum_prod_type_right]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.card_eq_sum_ones, Finset.sum_filter]
        have hcardC :
            ∑ x : X, ((Finset.univ.filter (fun a : A => signToBool (M a x) = b)).card : ℂ) =
            (cnt b : ℂ) := by exact_mod_cast hcard_eq
        rw [hcardC]; push_cast; ring
      · simp [hbb']
    have hsubadd : vonNeumannEntropy ρBV ≤ vonNeumannEntropy ρV_avg + entropy pB := by
      have h := vonNeumannEntropy_subadditivity hρBV_dm
      rw [hptR_BV, hptL_BV, vonNeumannEntropy_diagonal, ← entropy_eq_sum] at h
      exact h
    have havg_B : ∑ b : Bool, (pB b).toReal • ρXV_b b = ρXV_prod := by
      rw [Fintype.sum_bool, hρXV_b_mul true, hρXV_b_mul false, hsum_rawB]
    have hS_prod : vonNeumannEntropy ρXV_prod =
        vonNeumannEntropy ρV_avg + entropy (uniformOfFintype X) := by
      have hXdm : IsDensityMatrix ((Fintype.card X : ℂ)⁻¹ • (1 : Matrix X X ℂ)) := by
        refine ⟨?_, ?_⟩
        · have hcast : ((Fintype.card X : ℂ)⁻¹ • (1 : Matrix X X ℂ)) =
              ((Fintype.card X : ℝ)⁻¹ : ℝ) • (1 : Matrix X X ℂ) := by
            ext i j; simp [Complex.real_smul]
          rw [hcast]; exact PosSemidef.one.smul (by positivity)
        · rw [trace_smul, trace_one, smul_eq_mul]
          exact inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_pos.ne')
      rw [show ρXV_prod = ρV_avg ⊗ₖ ((Fintype.card X : ℂ)⁻¹ • (1 : Matrix X X ℂ)) from rfl,
        vonNeumannEntropy_kronecker hρV_avg hXdm, vonNeumannEntropy_maximallyMixed, entropy_uniform]
    rw [holevoInformation, holevoInformation, havg_B]
    change vonNeumannEntropy ρBV -
        ∑ x : X, (uniformOfFintype X x).toReal * vonNeumannEntropy (condBVOfX M ρV x) ≤
      vonNeumannEntropy ρXV_prod - ∑ b : Bool, (pB b).toReal * vonNeumannEntropy (ρXV_b b)
    linarith [hS_joint, hSX, hSB, hsubadd, hS_prod]
  -- Step 2: Handle `r < 0` directly via `I^ρ(B; X, V) ≤ H(B) ≤ 1`.
  by_cases hr_neg : r < 0
  · have hIB_le1 : holevoInformation pB ρXV_b ≤ 1 := by
      have h1 := holevoInformation_le_entropy pB hρXV_b
      have h2 := entropy_le_log_card pB
      have h3 : Real.logb 2 (Fintype.card Bool) = 1 := by simp
      linarith
    have hpow_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ (-r / 2) := by
      calc (1 : ℝ) = (2 : ℝ) ^ (0 : ℝ) := (Real.rpow_zero 2).symm
        _ ≤ (2 : ℝ) ^ (-r / 2) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    have hnq_ge1 : 1 ≤ n + (q : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) q]
    have hfin : (1 : ℝ) ≤ 2 * (n + (q : ℝ)) * (2 : ℝ) ^ (-r / 2) := by nlinarith
    exact hI_le_IB.trans (hIB_le1.trans hfin)
  have hr_nn : 0 ≤ r := le_of_not_gt hr_neg
  -- Step 3: Bound `D_B = ‖ρ_{BXV} - ρ_B ⊗ ρ_{XV}‖_Tr ≤ 2 · 2^{-r}` from extractor property.
  let D_B : ℝ :=
    (classicalQuantumState pB ρXV_b - ρXV_prod ⊗ₖ diagonal fun b => ((pB b).toReal : ℂ)).traceNorm
  have hDB_le : D_B ≤ 2 * (2 : ℝ) ^ (-r) := by
    have hext := hM ρV hρV hdep
    let ePerm2 : QubitBasis q × (Bool × X) ≃ (QubitBasis q × X) × Bool :=
      { toFun := fun ⟨i, b, x⟩ => ⟨⟨i, x⟩, b⟩
        invFun := fun ⟨⟨i, x⟩, b⟩ => ⟨i, b, x⟩
        left_inv := fun ⟨_, _, _⟩ => rfl
        right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl }
    let P2 : Matrix ((QubitBasis q × X) × Bool) (QubitBasis q × (Bool × X)) ℂ :=
      Matrix.of fun q' p' => if q' = ePerm2 p' then 1 else 0
    have hP2_iso : P2ᴴ * P2 = 1 := by
      ext p1 p2
      rw [Matrix.mul_apply, Matrix.one_apply, Finset.sum_eq_single (ePerm2 p1)]
      · simp [P2, conjTranspose_apply, ePerm2.injective.eq_iff]
      · intro q' _ hq'; simp [P2, conjTranspose_apply, hq']
      · intro h; exact absurd (Finset.mem_univ _) h
    have hP2_sub : P2 * (cqSystemOfBXV M ρV - unifProdBXV ρV) * P2ᴴ =
        classicalQuantumState pB ρXV_b -
          ρXV_prod ⊗ₖ ((2 : ℂ)⁻¹ • (1 : Matrix Bool Bool ℂ)) := by
      ext ⟨⟨i, x⟩, b⟩ ⟨⟨j, y⟩, b'⟩
      rw [Matrix.mul_apply, Finset.sum_eq_single (j, b', y)]
      · rw [Matrix.mul_apply, Finset.sum_eq_single (i, b, x)]
        · simp only [P2, Matrix.of_apply, conjTranspose_apply, ePerm2, Equiv.coe_fn_mk,
            ite_true, one_mul, mul_one, star_one, Matrix.sub_apply]
          congr 1
          · simp only [cqSystemOfBXV, Matrix.of_apply, classicalQuantumState, blockDiagonal_apply]
            by_cases hbb' : b = b'
            · subst hbb'
              rw [ite_eq_left_iff.mpr (fun h => absurd rfl h), hρXV_b_mul b]
              simp only [rawB, Matrix.of_apply, true_and]
            · simp [hbb']
          · simp only [unifProdBXV, ρXV_prod, kroneckerMap_apply, Matrix.smul_apply,
              Matrix.one_apply, smul_eq_mul]
            ring
        · intro p' _ hp'
          have : ¬ ((i, x), b) = ePerm2 p' :=
            fun h => hp' (ePerm2.injective (by simpa [ePerm2] using h.symm))
          simp [P2, this]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro q' _ hq'
        have : ¬ ((j, y), b') = ePerm2 q' :=
          fun h => hq' (ePerm2.injective (by simpa [ePerm2] using h.symm))
        simp [P2, conjTranspose_apply, this]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hU_dist : (classicalQuantumState pB ρXV_b -
        ρXV_prod ⊗ₖ ((2 : ℂ)⁻¹ • (1 : Matrix Bool Bool ℂ))).traceNorm ≤ (2 : ℝ) ^ (-r) := by
      rw [← hP2_sub, traceNorm_isometry_conj hP2_iso]
      exact hext
    -- Partial trace over `QubitBasis q × X` bounds `‖diag pB - (1/2) I‖_Tr ≤ 2^{-r}`.
    have hB_diff : (diagonal (fun b : Bool => ((pB b).toReal : ℂ)) -
        ((2 : ℂ)⁻¹ • (1 : Matrix Bool Bool ℂ))).traceNorm ≤ (2 : ℝ) ^ (-r) := by
      have hpt : partialTraceLeft (classicalQuantumState pB ρXV_b -
            ρXV_prod ⊗ₖ ((2 : ℂ)⁻¹ • (1 : Matrix Bool Bool ℂ))) =
          diagonal (fun b : Bool => ((pB b).toReal : ℂ)) -
            ((2 : ℂ)⁻¹ • (1 : Matrix Bool Bool ℂ)) := by
        ext b b'
        simp only [partialTraceLeft_apply, Matrix.sub_apply, Finset.sum_sub_distrib,
          classicalQuantumState, blockDiagonal_apply, kroneckerMap_apply, Matrix.smul_apply,
          Matrix.one_apply, diagonal_apply, smul_eq_mul]
        congr 1
        · by_cases hbb' : b = b'
          · subst hbb'
            simp only [ite_true, Complex.real_smul, ← Finset.mul_sum]
            have htr : ∑ i : QubitBasis q × X, ρXV_b b i i = 1 := (hρXV_b b).trace_eq_one
            rw [htr, mul_one]
          · simp [hbb']
        · rw [← Finset.sum_mul]
          have htr : ∑ i : QubitBasis q × X, ρXV_prod i i = 1 := hρXV_prod.trace_eq_one
          rw [htr, one_mul]
      rw [← hpt]
      exact (traceNorm_partialTraceLeft_le _).trans hU_dist
    have hprod_B : (ρXV_prod ⊗ₖ (((2 : ℂ)⁻¹ • (1 : Matrix Bool Bool ℂ)) -
          diagonal fun b : Bool => ((pB b).toReal : ℂ))).traceNorm =
        (diagonal (fun b : Bool => ((pB b).toReal : ℂ)) -
          ((2 : ℂ)⁻¹ • (1 : Matrix Bool Bool ℂ))).traceNorm := by
      have hmat : ρXV_prod ⊗ₖ (((2 : ℂ)⁻¹ • (1 : Matrix Bool Bool ℂ)) -
            diagonal fun b : Bool => ((pB b).toReal : ℂ)) =
          Matrix.of fun (a b : (QubitBasis q × X) × Bool) =>
            if a.2 = b.2 then (((1 / 2 - (pB a.2).toReal : ℝ) : ℂ) • ρXV_prod) a.1 b.1 else 0 := by
        ext ⟨p1, b1⟩ ⟨p2, b2⟩
        simp only [kroneckerMap_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
          diagonal_apply, Matrix.of_apply, smul_eq_mul]
        by_cases h12 : b1 = b2
        · subst h12; simp only [ite_true]; push_cast; ring
        · simp [h12]
      rw [hmat, traceNorm_blockDiag_eq_sum
        (B := fun b : Bool => (((1 / 2 - (pB b).toReal : ℝ) : ℂ) • ρXV_prod))]
      have hL : ∑ b : Bool, ((((1 / 2 - (pB b).toReal : ℝ) : ℂ) • ρXV_prod)).traceNorm =
          ∑ b : Bool, |1 / 2 - (pB b).toReal| := by
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [traceNorm_smul, Complex.norm_real, Real.norm_eq_abs,
          traceNorm_of_posSemidef hρXV_prod.posSemidef, hρXV_prod.trace_eq_one, Complex.one_re,
          mul_one]
      have hR : (diagonal (fun b : Bool => ((pB b).toReal : ℂ)) -
          ((2 : ℂ)⁻¹ • (1 : Matrix Bool Bool ℂ))).traceNorm =
          ∑ b : Bool, |1 / 2 - (pB b).toReal| := by
        have hdiag : diagonal (fun b : Bool => ((pB b).toReal : ℂ)) -
            ((2 : ℂ)⁻¹ • (1 : Matrix Bool Bool ℂ)) =
            diagonal fun b : Bool => (((pB b).toReal - 1 / 2 : ℝ) : ℂ) := by
          ext b1 b2; simp only [Matrix.sub_apply, diagonal_apply, Matrix.smul_apply,
            Matrix.one_apply, smul_eq_mul]
          by_cases h : b1 = b2
          · subst h; simp only [ite_true]; push_cast; ring
          · simp [h]
        rw [hdiag]
        have hdiag_norm : (diagonal fun b : Bool => (((pB b).toReal - 1 / 2 : ℝ) : ℂ)).traceNorm =
            ∑ b : Bool, |(pB b).toReal - 1 / 2| := by
          let D : Matrix Bool Bool ℂ := diagonal fun b => (((pB b).toReal - 1 / 2 : ℝ) : ℂ)
          let Aabs : Matrix Bool Bool ℂ := diagonal fun b => ((|(pB b).toReal - 1 / 2| : ℝ) : ℂ)
          have hAabs_psd : Aabs.PosSemidef :=
            PosSemidef.diagonal fun b => Complex.nonneg_iff.mpr ⟨abs_nonneg _, rfl⟩
          have hsqrt : CFC.sqrt (Dᴴ * D) = Aabs := by
            apply CFC.sqrt_unique _ hAabs_psd.nonneg
            simp only [Aabs, D, diagonal_conjTranspose, diagonal_mul_diagonal]
            congr 1; funext b
            rw [Pi.star_apply, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
              ← Complex.ofReal_mul, abs_mul_abs_self]
          change (CFC.sqrt (Dᴴ * D)).trace.re = _
          rw [hsqrt, trace_diagonal, Complex.re_sum]
          exact Finset.sum_congr rfl fun _ _ => Complex.ofReal_re _
        rw [hdiag_norm]
        exact Finset.sum_congr rfl fun b _ => abs_sub_comm _ _
      rw [hL, hR]
    have hsplit : classicalQuantumState pB ρXV_b -
          ρXV_prod ⊗ₖ diagonal (fun b => ((pB b).toReal : ℂ)) =
        (classicalQuantumState pB ρXV_b -
          ρXV_prod ⊗ₖ ((2 : ℂ)⁻¹ • (1 : Matrix Bool Bool ℂ))) +
        (ρXV_prod ⊗ₖ (((2 : ℂ)⁻¹ • (1 : Matrix Bool Bool ℂ)) -
          diagonal fun b => ((pB b).toReal : ℂ))) := by
      ext ⟨p1, b1⟩ ⟨p2, b2⟩
      simp only [Matrix.sub_apply, Matrix.add_apply, kroneckerMap_apply]; ring
    dsimp only [D_B]
    rw [hsplit]
    exact (traceNorm_add_le _ _).trans (by rw [hprod_B]; linarith)
  -- Step 4: Apply sharp Fannes–Audenaert directly to `D_B ≤ 2 · 2^{-r}`.
  have hIB_sharp : holevoInformation pB ρXV_b ≤
      (Real.logb 2 ((Fintype.card (QubitBasis q × X) : ℝ) - 1) / 2) * D_B +
        2 * Real.sqrt (D_B / 2) := by
    have havg_B : ∑ b : Bool, (pB b).toReal • ρXV_b b = ρXV_prod := by
      rw [Fintype.sum_bool, hρXV_b_mul true, hρXV_b_mul false, hsum_rawB]
    rw [holevoInformation, havg_B]
    have hhol_eq : vonNeumannEntropy ρXV_prod -
          ∑ b : Bool, (pB b).toReal * vonNeumannEntropy (ρXV_b b) =
        ∑ b : Bool, (pB b).toReal * (vonNeumannEntropy ρXV_prod - vonNeumannEntropy (ρXV_b b)) := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, sum_toReal pB, one_mul]
    rw [hhol_eq]
    have hterm : ∀ b : Bool, vonNeumannEntropy ρXV_prod - vonNeumannEntropy (ρXV_b b) ≤
        ((ρXV_b b - ρXV_prod).traceNorm / 2) *
          Real.logb 2 ((Fintype.card (QubitBasis q × X) : ℝ) - 1) +
        2 * Real.sqrt ((ρXV_b b - ρXV_prod).traceNorm / 2) := fun b => by
      have hfa := abs_vonNeumannEntropy_sub_le_sqrt_sharp (hρXV_b b) hρXV_prod
      rw [traceDistance] at hfa
      linarith [(neg_le_abs _).trans hfa]
    have hD_sum : D_B = ∑ b : Bool, (pB b).toReal * (ρXV_b b - ρXV_prod).traceNorm :=
      traceNorm_cq_sub_prod pB ρXV_b ρXV_prod
    have h1 := Finset.sum_le_sum fun b (_ : b ∈ Finset.univ) =>
      mul_le_mul_of_nonneg_left (hterm b) (ENNReal.toReal_nonneg (a := pB b))
    have h2 : ∑ b : Bool, (pB b).toReal *
          (((ρXV_b b - ρXV_prod).traceNorm / 2) *
            Real.logb 2 ((Fintype.card (QubitBasis q × X) : ℝ) - 1) +
            2 * Real.sqrt ((ρXV_b b - ρXV_prod).traceNorm / 2)) =
        (Real.logb 2 ((Fintype.card (QubitBasis q × X) : ℝ) - 1) / 2) * D_B +
          2 * ∑ b : Bool, (pB b).toReal * Real.sqrt ((ρXV_b b - ρXV_prod).traceNorm / 2) := by
      simp_rw [mul_add, Finset.sum_add_distrib, hD_sum, Finset.mul_sum]
      congr 1 <;> refine Finset.sum_congr rfl fun b _ => by ring
    have hjensen : ∑ b : Bool, (pB b).toReal * Real.sqrt ((ρXV_b b - ρXV_prod).traceNorm / 2) ≤
        Real.sqrt (D_B / 2) := by
      have hj := Real.strictConcaveOn_sqrt.concaveOn.le_map_sum (t := Finset.univ)
        (w := fun b => (pB b).toReal) (p := fun b => (ρXV_b b - ρXV_prod).traceNorm / 2)
        (fun _ _ => ENNReal.toReal_nonneg) (sum_toReal pB)
        (fun b _ => div_nonneg (traceNorm_nonneg _) (by norm_num))
      have havg : ∑ b : Bool, (pB b).toReal • ((ρXV_b b - ρXV_prod).traceNorm / 2) = D_B / 2 := by
        simp only [smul_eq_mul, hD_sum, Finset.sum_div]
        exact Finset.sum_congr rfl fun b _ => by ring
      rw [havg] at hj
      simpa only [smul_eq_mul] using hj
    linarith
  have hsqrt_DB : 2 * Real.sqrt (D_B / 2) ≤ 2 * (2 : ℝ) ^ (-r / 2) := by
    have h1 : D_B / 2 ≤ (2 : ℝ) ^ (-r) := by linarith
    have hsq : Real.sqrt ((2 : ℝ) ^ (-r)) = (2 : ℝ) ^ (-r / 2) := by
      rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (-r / 2))]
      congr 1
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      congr 1; push_cast; ring
    rw [← hsq]
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h1) (by norm_num)
  have hcard_prod : (Fintype.card (QubitBasis q × X) : ℝ) = (2 : ℝ) ^ q * (Fintype.card X : ℝ) := by
    simp
  -- Case split on `|V × X| = 2`, `|V × X| = 3`, or `|V × X| ≥ 4`.
  by_cases hcard2 : Fintype.card (QubitBasis q × X) = 2
  · have hlog0 : Real.logb 2 ((Fintype.card (QubitBasis q × X) : ℝ) - 1) = 0 := by
      rw [hcard2]; norm_num
    rw [hlog0, zero_div, zero_mul, zero_add] at hIB_sharp
    have hnq_ge1 : 1 ≤ n + (q : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) q]
    have hfin : 2 * (2 : ℝ) ^ (-r / 2) ≤ 2 * (n + (q : ℝ)) * (2 : ℝ) ^ (-r / 2) := by
      have : 2 ≤ 2 * (n + (q : ℝ)) := by linarith
      exact mul_le_mul_of_nonneg_right this (by positivity)
    exact hI_le_IB.trans (hIB_sharp.trans (hsqrt_DB.trans hfin))
  · have hcard_ge3 : 3 ≤ Fintype.card (QubitBasis q × X) := by
      have hge2 : 2 ≤ Fintype.card (QubitBasis q × X) := by
        rw [Fintype.card_prod]
        have hV : 1 ≤ Fintype.card (QubitBasis q) := Fintype.card_pos
        nlinarith
      omega
    have hlog_le : Real.logb 2 ((Fintype.card (QubitBasis q × X) : ℝ) - 1) ≤ n + (q : ℝ) := by
      have h1 : Real.logb 2 ((Fintype.card (QubitBasis q × X) : ℝ) - 1) ≤
          Real.logb 2 (Fintype.card (QubitBasis q × X)) :=
        Real.logb_le_logb_of_le (by norm_num) (by
          have : (3 : ℝ) ≤ Fintype.card (QubitBasis q × X) := by exact_mod_cast hcard_ge3
          linarith) (by linarith)
      have h2 : Real.logb 2 (Fintype.card (QubitBasis q × X)) = n + (q : ℝ) := by
        rw [hcard_prod, Real.logb_mul (by positivity) (Nat.cast_ne_zero.mpr Fintype.card_pos.ne'),
          Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one, add_comm]
      linarith
    have hlog_nn : 0 ≤ Real.logb 2 ((Fintype.card (QubitBasis q × X) : ℝ) - 1) :=
      Real.logb_nonneg (by norm_num) (by
        have : (3 : ℝ) ≤ Fintype.card (QubitBasis q × X) := by exact_mod_cast hcard_ge3
        linarith)
    have hpow_le : (2 : ℝ) ^ (-r) ≤ (2 : ℝ) ^ (-r / 2) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    -- When `|V × X| ≥ 4`, `n + q ≥ 2`, giving `(n + q) 2^{-r} + 2 · 2^{-r/2} ≤ 2(n+q) 2^{-r/2}`.
    -- For `|V × X| = 3`, `log₂(3 - 1) = 1` and `n + q = log₂ 3 ≥ 3 / 2`.
    by_cases hcard3 : Fintype.card (QubitBasis q × X) = 3
    · have hlog1 : Real.logb 2 ((Fintype.card (QubitBasis q × X) : ℝ) - 1) = 1 := by
        rw [hcard3]; norm_num
      have hnq_ge : (3 / 2 : ℝ) ≤ n + (q : ℝ) := by
        have h2 : Real.logb 2 (Fintype.card (QubitBasis q × X)) = n + (q : ℝ) := by
          rw [hcard_prod, Real.logb_mul (by positivity) (Nat.cast_ne_zero.mpr Fintype.card_pos.ne'),
            Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one, add_comm]
        rw [← h2, hcard3, Nat.cast_ofNat, Real.le_logb_iff_rpow_le (by norm_num) (by norm_num)]
        have hsq : ((2 : ℝ) ^ (3 / 2 : ℝ)) ^ 2 ≤ (3 : ℝ) ^ 2 := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
          norm_num
        nlinarith [Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (3 / 2 : ℝ)]
      rw [hlog1] at hIB_sharp
      have hterm1 : (1 / 2 : ℝ) * D_B ≤ (2 : ℝ) ^ (-r / 2) := by linarith
      have hfin : 3 * (2 : ℝ) ^ (-r / 2) ≤ 2 * (n + (q : ℝ)) * (2 : ℝ) ^ (-r / 2) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      linarith [hI_le_IB, hIB_sharp, hsqrt_DB, hterm1, hfin]
    · have hcard_ge4 : 4 ≤ Fintype.card (QubitBasis q × X) := by omega
      have hnq_ge2 : 2 ≤ n + (q : ℝ) := by
        have h2 : Real.logb 2 (Fintype.card (QubitBasis q × X)) = n + (q : ℝ) := by
          rw [hcard_prod, Real.logb_mul (by positivity) (Nat.cast_ne_zero.mpr Fintype.card_pos.ne'),
            Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one, add_comm]
        rw [← h2, Real.le_logb_iff_rpow_le (by norm_num) (by positivity),
          show (2 : ℝ) ^ (2 : ℝ) = 4 by norm_num]
        exact_mod_cast hcard_ge4
      have hterm1 : (Real.logb 2 ((Fintype.card (QubitBasis q × X) : ℝ) - 1) / 2) * D_B ≤
          (n + (q : ℝ)) * (2 : ℝ) ^ (-r / 2) := by
        calc (Real.logb 2 ((Fintype.card (QubitBasis q × X) : ℝ) - 1) / 2) * D_B
            ≤ ((n + (q : ℝ)) / 2) * (2 * (2 : ℝ) ^ (-r)) :=
              mul_le_mul (div_le_div_of_nonneg_right hlog_le (by norm_num)) hDB_le
                (traceNorm_nonneg _) (by positivity)
          _ = (n + (q : ℝ)) * (2 : ℝ) ^ (-r) := by ring
          _ ≤ (n + (q : ℝ)) * (2 : ℝ) ^ (-r / 2) :=
              mul_le_mul_of_nonneg_left hpow_le (by positivity)
      have hterm2 : 2 * (2 : ℝ) ^ (-r / 2) ≤ (n + (q : ℝ)) * (2 : ℝ) ^ (-r / 2) :=
        mul_le_mul_of_nonneg_right hnq_ge2 (by positivity)
      linarith [hI_le_IB, hIB_sharp, hsqrt_DB, hterm1, hterm2]

end AppendixC

end Papers.arxiv_2303_00209
