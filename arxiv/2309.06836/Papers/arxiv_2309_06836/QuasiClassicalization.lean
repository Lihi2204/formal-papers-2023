module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shun Umekawa, Jaeha Lee, Naomichi Hatano,
   "Advantages of the Kirkwood-Dirac distribution among general quasi-probabilities for
   finite-state quantum systems", arXiv:2309.06836 (v1), https://arxiv.org/abs/2309.06836, DOI:
   https://doi.org/10.1093/ptep/ptae005. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2309_06836.Defs

import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.MeasureTheory.Measure.OpenPos

/-!
# Standard Quasi-Classicalizations, Reality Criteria, and Possible Values

This module formalizes the canonical hashed-operator families, marginal consistency conditions,
real quasi-classicalization equivalences, possible-value sets, and state-distinguishability
predicate from Subsections 2.1, 2.2, and 2.3 of Shun Umekawa, Jaeha Lee, and Naomichi Hatano,
*Advantages of the Kirkwood-Dirac distribution among general quasi-probabilities for finite-state
quantum systems* (`arXiv:2309.06836v1`), under standard Lean axioms.

## Main declarations

- **Standard hashed operators and distributions**: `kirkwoodDiracHashedOp`,
  `kirkwoodDiracHashedOp2`, `wignerHashedOp`, `wignerHashedOp2`, `sAlphaHashedOp`,
  `margenauHillHashedOp`, `bornJordanHashedOp`, `kirkwoodDiracDist`, `kirkwoodDiracDist2`,
  `wignerDist`, `wignerDist2`, `HasStandardMarginals2`.
- **Real quasi-classicalizations and Hermitian QJSDs**: `IsRealDist`, `IsHermitianQJSD`,
  `qjpd_isRealDist_forall_iff_isHermitianQJSD`, `isHermitianQJSD_qjsd_iff_conjTranspose_neg`,
  `isHermitianQJSD_wigner`, `isRealDist_wignerDist`, `isHermitian_quantize_of_isHermitianQJSD`.
- **Possible values and distinguishability**: `IsPossibleValue`, `possibleValueFinset`,
  `IsStateDistinguishable`.

## Source correspondence

Corresponds to `umekawa-lee-hatano.tex` (`arXiv:2309.06836v1`):
- Subsection 2.1 (`\label{hashed operatorの例}`, lines 183–248): `kirkwoodDiracHashedOp`,
  `kirkwoodDiracHashedOp2`, `wignerHashedOp`, `wignerHashedOp2`, `sAlphaHashedOp`,
  `margenauHillHashedOp`, `bornJordanHashedOp`, `kirkwoodDiracDist`, `kirkwoodDiracDist2`,
  `wignerDist`, `wignerDist2`, `HasStandardMarginals2`.
- Subsection 2.2 (`\label{real QJSD}`, lines 269–306):
  `IsRealDist`, `IsHermitianQJSD`, `qjpd_isRealDist_forall_iff_isHermitianQJSD`,
  `isHermitianQJSD_qjsd_iff_conjTranspose_neg`, `isHermitianQJSD_wigner`,
  `isRealDist_wignerDist`, `isHermitian_quantize_of_isHermitianQJSD`.
- Subsection 2.3 (lines 322–326) and Subsection 5.1 (lines 1519–1524): `IsPossibleValue`,
  `possibleValueFinset`, `IsStateDistinguishable`.

## Formalization notes

No source formula adjustments were required in Subsections 2.1–2.3.
-/

public section

noncomputable section

namespace Papers.arxiv_2309_06836

open Complex Filter MeasureTheory Set
open scoped ComplexOrder ContDiff ENNReal FourierTransform InnerProductSpace Matrix SchwartzMap
  Topology

/-! ### 1. Standard Hashed Operators and Marginal Consistency (Subsection 2.1) -/

section StandardHashedOperators

variable {n : ℕ} {m : Type*} [Fintype m] [DecidableEq m]

/-- Kirkwood-Dirac hashed operator `∏_{k=1}^n e^{-i s_k A_k}` in ascending index order. -/
def kirkwoodDiracHashedOp (A : Fin n → Matrix m m ℂ) (s : EuclideanSpace ℝ (Fin n)) :
    Matrix m m ℂ :=
  (List.ofFn fun k : Fin n ↦ unitaryExp (A k) (s.ofLp k)).prod

/-- Definitional formula for `kirkwoodDiracHashedOp`. -/
theorem kirkwoodDiracHashedOp_def (A : Fin n → Matrix m m ℂ) (s : EuclideanSpace ℝ (Fin n)) :
    kirkwoodDiracHashedOp A s =
      (List.ofFn fun k : Fin n ↦ unitaryExp (A k) (s.ofLp k)).prod := by rfl

/-- Two-observable Kirkwood-Dirac hashed operator `e^{-i s A} e^{-i t B}`. -/
def kirkwoodDiracHashedOp2 (A B : Matrix m m ℂ) (p : EuclideanSpace ℝ (Fin 2)) : Matrix m m ℂ :=
  unitaryExp A (p.ofLp 0) * unitaryExp B (p.ofLp 1)

@[simp]
theorem kirkwoodDiracHashedOp2_apply (A B : Matrix m m ℂ) (p : EuclideanSpace ℝ (Fin 2)) :
    kirkwoodDiracHashedOp2 A B p = unitaryExp A (p.ofLp 0) * unitaryExp B (p.ofLp 1) := by rfl

/-- Agreement of `kirkwoodDiracHashedOp ![A, B]` with `kirkwoodDiracHashedOp2 A B`. -/
theorem kirkwoodDiracHashedOp_fin_two (A B : Matrix m m ℂ) (p : EuclideanSpace ℝ (Fin 2)) :
    kirkwoodDiracHashedOp ![A, B] p = kirkwoodDiracHashedOp2 A B p := by
  simp [kirkwoodDiracHashedOp, List.ofFn_succ]

/-- Wigner hashed operator `e^{-i ∑_{k=1}^n s_k A_k}`. -/
def wignerHashedOp (A : Fin n → Matrix m m ℂ) (s : EuclideanSpace ℝ (Fin n)) : Matrix m m ℂ :=
  NormedSpace.exp ((-Complex.I) • ∑ k : Fin n, (s.ofLp k : ℂ) • A k)

/-- Definitional formula for `wignerHashedOp`. -/
theorem wignerHashedOp_def (A : Fin n → Matrix m m ℂ) (s : EuclideanSpace ℝ (Fin n)) :
    wignerHashedOp A s = NormedSpace.exp ((-Complex.I) • ∑ k : Fin n, (s.ofLp k : ℂ) • A k) := by
  rfl

/-- Two-observable Wigner hashed operator `e^{-i (s A + t B)}`. -/
def wignerHashedOp2 (A B : Matrix m m ℂ) (p : EuclideanSpace ℝ (Fin 2)) : Matrix m m ℂ :=
  NormedSpace.exp ((-Complex.I) • ((p.ofLp 0 : ℂ) • A + (p.ofLp 1 : ℂ) • B))

@[simp]
theorem wignerHashedOp2_apply (A B : Matrix m m ℂ) (p : EuclideanSpace ℝ (Fin 2)) :
    wignerHashedOp2 A B p =
      NormedSpace.exp ((-Complex.I) • ((p.ofLp 0 : ℂ) • A + (p.ofLp 1 : ℂ) • B)) := by rfl

/-- Agreement of `wignerHashedOp ![A, B]` with `wignerHashedOp2 A B`. -/
theorem wignerHashedOp_fin_two (A B : Matrix m m ℂ) (p : EuclideanSpace ℝ (Fin 2)) :
    wignerHashedOp ![A, B] p = wignerHashedOp2 A B p := by
  simp [wignerHashedOp, Fin.sum_univ_two]

/-- Symmetric-ordering family `S_α` hashed operator `e^{-i α s A} e^{-i t B} e^{-i (1 - α) s A}`. -/
def sAlphaHashedOp (α : ℝ) (A B : Matrix m m ℂ) (p : EuclideanSpace ℝ (Fin 2)) : Matrix m m ℂ :=
  unitaryExp A (α * p.ofLp 0) * unitaryExp B (p.ofLp 1) * unitaryExp A ((1 - α) * p.ofLp 0)

@[simp]
theorem sAlphaHashedOp_apply (α : ℝ) (A B : Matrix m m ℂ) (p : EuclideanSpace ℝ (Fin 2)) :
    sAlphaHashedOp α A B p =
      unitaryExp A (α * p.ofLp 0) * unitaryExp B (p.ofLp 1) *
        unitaryExp A ((1 - α) * p.ofLp 0) := by rfl

/-- Margenau-Hill family `M_α` hashed operator
`((1 + α)/2) e^{-i s A} e^{-i t B} + ((1 - α)/2) e^{-i t B} e^{-i s A}`. -/
def margenauHillHashedOp (α : ℝ) (A B : Matrix m m ℂ) (p : EuclideanSpace ℝ (Fin 2)) :
    Matrix m m ℂ :=
  (((1 + α) / 2 : ℝ) : ℂ) • (unitaryExp A (p.ofLp 0) * unitaryExp B (p.ofLp 1)) +
    (((1 - α) / 2 : ℝ) : ℂ) • (unitaryExp B (p.ofLp 1) * unitaryExp A (p.ofLp 0))

@[simp]
theorem margenauHillHashedOp_apply (α : ℝ) (A B : Matrix m m ℂ) (p : EuclideanSpace ℝ (Fin 2)) :
    margenauHillHashedOp α A B p =
      (((1 + α) / 2 : ℝ) : ℂ) • (unitaryExp A (p.ofLp 0) * unitaryExp B (p.ofLp 1)) +
        (((1 - α) / 2 : ℝ) : ℂ) • (unitaryExp B (p.ofLp 1) * unitaryExp A (p.ofLp 0)) := by rfl

/-- Born-Jordan hashed operator
`(1/2) ∫_{-1}^1 e^{-i ((1-k)/2) s A} e^{-i t B} e^{-i ((1+k)/2) s A} dk`, evaluated entrywise in
`ℂ`. -/
def bornJordanHashedOp (A B : Matrix m m ℂ) (p : EuclideanSpace ℝ (Fin 2)) : Matrix m m ℂ :=
  fun i j ↦
    ((1 / 2 : ℝ) : ℂ) *
      ∫ k in (-1 : ℝ)..1,
        (unitaryExp A (((1 - k) / 2) * p.ofLp 0) * unitaryExp B (p.ofLp 1) *
          unitaryExp A (((1 + k) / 2) * p.ofLp 0)) i j

@[simp]
theorem bornJordanHashedOp_apply (A B : Matrix m m ℂ) (p : EuclideanSpace ℝ (Fin 2)) (i j : m) :
    bornJordanHashedOp A B p i j =
      ((1 / 2 : ℝ) : ℂ) *
        ∫ k in (-1 : ℝ)..1,
          (unitaryExp A (((1 - k) / 2) * p.ofLp 0) * unitaryExp B (p.ofLp 1) *
            unitaryExp A (((1 + k) / 2) * p.ofLp 0)) i j := by rfl

/-- Kirkwood-Dirac quasi-joint-probability distribution `K_ρ` for `n` observables. -/
def kirkwoodDiracDist (A : Fin n → Matrix m m ℂ) (ρ : Matrix m m ℂ) :
    𝓢'(EuclideanSpace ℝ (Fin n), ℂ) :=
  qjpd (kirkwoodDiracHashedOp A) ρ

/-- Definitional formula for `kirkwoodDiracDist`. -/
theorem kirkwoodDiracDist_def (A : Fin n → Matrix m m ℂ) (ρ : Matrix m m ℂ) :
    kirkwoodDiracDist A ρ = qjpd (kirkwoodDiracHashedOp A) ρ := by rfl

/-- Kirkwood-Dirac quasi-joint-probability distribution `K_ρ` for two observables `A` and `B`. -/
def kirkwoodDiracDist2 (A B : Matrix m m ℂ) (ρ : Matrix m m ℂ) :
    𝓢'(EuclideanSpace ℝ (Fin 2), ℂ) :=
  qjpd (kirkwoodDiracHashedOp2 A B) ρ

/-- Definitional formula for `kirkwoodDiracDist2`. -/
theorem kirkwoodDiracDist2_def (A B : Matrix m m ℂ) (ρ : Matrix m m ℂ) :
    kirkwoodDiracDist2 A B ρ = qjpd (kirkwoodDiracHashedOp2 A B) ρ := by rfl

/-- Agreement of `kirkwoodDiracDist ![A, B]` with `kirkwoodDiracDist2 A B`. -/
theorem kirkwoodDiracDist_fin_two (A B : Matrix m m ℂ) (ρ : Matrix m m ℂ) :
    kirkwoodDiracDist ![A, B] ρ = kirkwoodDiracDist2 A B ρ := by
  simp only [kirkwoodDiracDist, kirkwoodDiracDist2, qjpd_def]
  congr 2
  ext p : 1
  exact kirkwoodDiracHashedOp_fin_two A B p

/-- Wigner quasi-joint-probability distribution `W_ρ` for `n` observables. -/
def wignerDist (A : Fin n → Matrix m m ℂ) (ρ : Matrix m m ℂ) :
    𝓢'(EuclideanSpace ℝ (Fin n), ℂ) :=
  qjpd (wignerHashedOp A) ρ

/-- Definitional formula for `wignerDist`. -/
theorem wignerDist_def (A : Fin n → Matrix m m ℂ) (ρ : Matrix m m ℂ) :
    wignerDist A ρ = qjpd (wignerHashedOp A) ρ := by rfl

/-- Wigner quasi-joint-probability distribution `W_ρ` for two observables `A` and `B`. -/
def wignerDist2 (A B : Matrix m m ℂ) (ρ : Matrix m m ℂ) :
    𝓢'(EuclideanSpace ℝ (Fin 2), ℂ) :=
  qjpd (wignerHashedOp2 A B) ρ

/-- Definitional formula for `wignerDist2`. -/
theorem wignerDist2_def (A B : Matrix m m ℂ) (ρ : Matrix m m ℂ) :
    wignerDist2 A B ρ = qjpd (wignerHashedOp2 A B) ρ := by rfl

private lemma continuous_list_prod_matrix {X : Type*} [TopologicalSpace X] :
    ∀ L : List (X → Matrix m m ℂ), (∀ f ∈ L, Continuous f) →
      Continuous (fun x ↦ (L.map (fun f ↦ f x)).prod)
  | [], _ => continuous_const
  | f :: fs, hf => by
      simp only [List.map_cons, List.prod_cons]
      exact (hf f List.mem_cons_self).mul
        (continuous_list_prod_matrix fs fun g hg ↦ hf g (List.mem_cons_of_mem f hg))

/-- Admissibility of `kirkwoodDiracHashedOp A` for Hermitian observables `A`. -/
theorem isAdmissibleHashedOp_kirkwoodDiracHashedOp {A : Fin n → Matrix m m ℂ}
    (hA : ∀ k, (A k).IsHermitian) : IsAdmissibleHashedOp (kirkwoodDiracHashedOp A) := by
  refine isAdmissibleHashedOp_of_unitary ?_ fun s ↦ ?_
  · have hcont : ∀ k : Fin n, Continuous fun s : EuclideanSpace ℝ (Fin n) ↦
        unitaryExp (A k) (s.ofLp k) := fun k ↦
      (continuous_unitaryExp (A k)).comp
        ((continuous_apply k).comp (PiLp.continuous_ofLp 2 _))
    let L : List (EuclideanSpace ℝ (Fin n) → Matrix m m ℂ) :=
      List.ofFn fun k : Fin n ↦ fun s ↦ unitaryExp (A k) (s.ofLp k)
    have hL : Continuous fun s ↦ (L.map (fun f ↦ f s)).prod :=
      continuous_list_prod_matrix L fun f hf ↦ by
        rcases List.mem_ofFn.mp hf with ⟨k, rfl⟩
        exact hcont k
    have heq : kirkwoodDiracHashedOp A = fun s ↦ (L.map (fun f ↦ f s)).prod := by
      ext s i j
      rw [kirkwoodDiracHashedOp_def]
      simp only [L, List.map_ofFn]
      rfl
    rwa [heq]
  · unfold kirkwoodDiracHashedOp
    exact Submonoid.list_prod_mem _ fun x hx ↦ by
      rcases List.mem_ofFn.mp hx with ⟨k, rfl⟩
      exact unitaryExp_mem_unitaryGroup (hA k) (s.ofLp k)

/-- Admissibility of `kirkwoodDiracHashedOp2 A B` for Hermitian observables `A, B`. -/
theorem isAdmissibleHashedOp_kirkwoodDiracHashedOp2 {A B : Matrix m m ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    IsAdmissibleHashedOp (kirkwoodDiracHashedOp2 A B) := by
  have h := isAdmissibleHashedOp_kirkwoodDiracHashedOp (A := ![A, B]) fun k ↦ by
    fin_cases k <;> assumption
  convert h using 1
  ext p : 1
  exact (kirkwoodDiracHashedOp_fin_two A B p).symm

/-- Admissibility of `wignerHashedOp A` for Hermitian observables `A`. -/
theorem isAdmissibleHashedOp_wignerHashedOp {A : Fin n → Matrix m m ℂ}
    (hA : ∀ k, (A k).IsHermitian) : IsAdmissibleHashedOp (wignerHashedOp A) := by
  refine isAdmissibleHashedOp_of_unitary ?_ fun s ↦ ?_
  · unfold wignerHashedOp
    have hlin : Continuous fun s : EuclideanSpace ℝ (Fin n) ↦
        (-Complex.I) • ∑ k : Fin n, (s.ofLp k : ℂ) • A k := by fun_prop
    open scoped Matrix.Norms.Operator in exact NormedSpace.exp_continuous.comp hlin
  · have hsum_herm : (∑ k : Fin n, (s.ofLp k : ℂ) • A k).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Matrix.conjTranspose_smul, (hA k).eq, RCLike.star_def, Complex.conj_ofReal]
    have hmem := unitaryExp_mem_unitaryGroup hsum_herm 1
    rw [unitaryExp_def] at hmem
    simpa [wignerHashedOp] using hmem

/-- Admissibility of `wignerHashedOp2 A B` for Hermitian observables `A, B`. -/
theorem isAdmissibleHashedOp_wignerHashedOp2 {A B : Matrix m m ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    IsAdmissibleHashedOp (wignerHashedOp2 A B) := by
  have h := isAdmissibleHashedOp_wignerHashedOp (A := ![A, B]) fun k ↦ by
    fin_cases k <;> assumption
  convert h using 1
  ext p : 1
  exact (wignerHashedOp_fin_two A B p).symm

/-- Admissibility of `sAlphaHashedOp α A B` for Hermitian observables `A, B`. -/
theorem isAdmissibleHashedOp_sAlphaHashedOp (α : ℝ) {A B : Matrix m m ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    IsAdmissibleHashedOp (sAlphaHashedOp α A B) := by
  refine isAdmissibleHashedOp_of_unitary ?_ fun p ↦ ?_
  · unfold sAlphaHashedOp
    have hc0 : Continuous fun p : EuclideanSpace ℝ (Fin 2) ↦ p.ofLp 0 :=
      (continuous_apply 0).comp (PiLp.continuous_ofLp 2 _)
    have hc1 : Continuous fun p : EuclideanSpace ℝ (Fin 2) ↦ p.ofLp 1 :=
      (continuous_apply 1).comp (PiLp.continuous_ofLp 2 _)
    exact (((continuous_unitaryExp A).comp (continuous_const.mul hc0)).mul
      ((continuous_unitaryExp B).comp hc1)).mul
      ((continuous_unitaryExp A).comp (continuous_const.mul hc0))
  · exact Submonoid.mul_mem _ (Submonoid.mul_mem _
      (unitaryExp_mem_unitaryGroup hA _) (unitaryExp_mem_unitaryGroup hB _))
      (unitaryExp_mem_unitaryGroup hA _)

/-- Marginal consistency condition on a two-observable hashed operator `H`: setting `t = 0` gives
`e^{-i s A}` and setting `s = 0` gives `e^{-i t B}`. -/
def HasStandardMarginals2 (A B : Matrix m m ℂ)
    (H : EuclideanSpace ℝ (Fin 2) → Matrix m m ℂ) : Prop :=
  (∀ s : ℝ, H (phaseVec2 s 0) = unitaryExp A s) ∧
    (∀ t : ℝ, H (phaseVec2 0 t) = unitaryExp B t)

@[simp]
theorem hasStandardMarginals2_iff {A B : Matrix m m ℂ}
    {H : EuclideanSpace ℝ (Fin 2) → Matrix m m ℂ} :
    HasStandardMarginals2 A B H ↔
      (∀ s : ℝ, H (phaseVec2 s 0) = unitaryExp A s) ∧
        (∀ t : ℝ, H (phaseVec2 0 t) = unitaryExp B t) := by rfl

/-- First marginal consistency identity `H(s, 0) = exp(-i s A)`. -/
theorem HasStandardMarginals2.left {A B : Matrix m m ℂ}
    {H : EuclideanSpace ℝ (Fin 2) → Matrix m m ℂ} (h : HasStandardMarginals2 A B H) (s : ℝ) :
    H (phaseVec2 s 0) = unitaryExp A s :=
  (hasStandardMarginals2_iff.mp h).1 s

/-- Second marginal consistency identity `H(0, t) = exp(-i t B)`. -/
theorem HasStandardMarginals2.right {A B : Matrix m m ℂ}
    {H : EuclideanSpace ℝ (Fin 2) → Matrix m m ℂ} (h : HasStandardMarginals2 A B H) (t : ℝ) :
    H (phaseVec2 0 t) = unitaryExp B t :=
  (hasStandardMarginals2_iff.mp h).2 t

/-- `kirkwoodDiracHashedOp2 A B` satisfies `HasStandardMarginals2 A B`. -/
theorem hasStandardMarginals2_kirkwoodDiracHashedOp2 (A B : Matrix m m ℂ) :
    HasStandardMarginals2 A B (kirkwoodDiracHashedOp2 A B) := by
  rw [hasStandardMarginals2_iff]
  refine ⟨fun s ↦ ?_, fun t ↦ ?_⟩ <;> simp [kirkwoodDiracHashedOp2]

/-- `wignerHashedOp2 A B` satisfies `HasStandardMarginals2 A B`. -/
theorem hasStandardMarginals2_wignerHashedOp2 (A B : Matrix m m ℂ) :
    HasStandardMarginals2 A B (wignerHashedOp2 A B) := by
  rw [hasStandardMarginals2_iff]
  refine ⟨fun s ↦ ?_, fun t ↦ ?_⟩ <;>
    simp [wignerHashedOp2, unitaryExp_def, mul_smul]

/-- `sAlphaHashedOp α A B` satisfies `HasStandardMarginals2 A B`. -/
theorem hasStandardMarginals2_sAlphaHashedOp (α : ℝ) (A B : Matrix m m ℂ) :
    HasStandardMarginals2 A B (sAlphaHashedOp α A B) := by
  rw [hasStandardMarginals2_iff]
  refine ⟨fun s ↦ ?_, fun t ↦ ?_⟩
  · simp only [sAlphaHashedOp_apply, phaseVec2_ofLp_zero, phaseVec2_ofLp_one, unitaryExp_zero,
      Matrix.mul_one, ← unitaryExp_add]
    congr 1; ring
  · simp [sAlphaHashedOp]

/-- `margenauHillHashedOp α A B` satisfies `HasStandardMarginals2 A B`. -/
theorem hasStandardMarginals2_margenauHillHashedOp (α : ℝ) (A B : Matrix m m ℂ) :
    HasStandardMarginals2 A B (margenauHillHashedOp α A B) := by
  rw [hasStandardMarginals2_iff]
  refine ⟨fun s ↦ ?_, fun t ↦ ?_⟩
  · simp only [margenauHillHashedOp_apply, phaseVec2_ofLp_zero, phaseVec2_ofLp_one,
      unitaryExp_zero, Matrix.mul_one, Matrix.one_mul, ← add_smul]
    have hsum : (((1 + α) / 2 : ℝ) : ℂ) + (((1 - α) / 2 : ℝ) : ℂ) = 1 := by push_cast; ring
    rw [hsum, one_smul]
  · simp only [margenauHillHashedOp_apply, phaseVec2_ofLp_zero, phaseVec2_ofLp_one,
      unitaryExp_zero, Matrix.mul_one, Matrix.one_mul, ← add_smul]
    have hsum : (((1 + α) / 2 : ℝ) : ℂ) + (((1 - α) / 2 : ℝ) : ℂ) = 1 := by push_cast; ring
    rw [hsum, one_smul]

/-- `bornJordanHashedOp A B` satisfies `HasStandardMarginals2 A B`. -/
theorem hasStandardMarginals2_bornJordanHashedOp (A B : Matrix m m ℂ) :
    HasStandardMarginals2 A B (bornJordanHashedOp A B) := by
  rw [hasStandardMarginals2_iff]
  refine ⟨fun s ↦ ?_, fun t ↦ ?_⟩
  · ext i j
    simp only [bornJordanHashedOp_apply, phaseVec2_ofLp_zero, phaseVec2_ofLp_one, unitaryExp_zero,
      Matrix.mul_one]
    have hmul : ∀ k : ℝ,
        unitaryExp A (((1 - k) / 2) * s) * unitaryExp A (((1 + k) / 2) * s) = unitaryExp A s :=
      fun k ↦ by
        rw [← unitaryExp_add]
        congr 1; ring
    simp_rw [hmul]
    simp only [intervalIntegral.integral_const, sub_neg_eq_add, one_add_one_eq_two,
      Complex.real_smul]
    push_cast; ring
  · ext i j
    simp only [bornJordanHashedOp_apply, phaseVec2_ofLp_zero, phaseVec2_ofLp_one, mul_zero,
      unitaryExp_zero, Matrix.one_mul, Matrix.mul_one, intervalIntegral.integral_const,
      sub_neg_eq_add, one_add_one_eq_two, Complex.real_smul]
    push_cast; ring

end StandardHashedOperators

/-! ### 2. Real Quasi-Classicalizations and Hermitian QJSDs (Subsection 2.2) -/

section RealQuasiClassicalization

/-- A scalar tempered distribution `u : 𝓢'(ℝⁿ, ℂ)` is real-valued if it is invariant under
distributional complex conjugation `TemperedDistribution.conjDist`. -/
def IsRealDist {n : ℕ} (u : 𝓢'(EuclideanSpace ℝ (Fin n), ℂ)) : Prop :=
  TemperedDistribution.conjDist u = u

@[simp]
theorem isRealDist_iff {n : ℕ} {u : 𝓢'(EuclideanSpace ℝ (Fin n), ℂ)} :
    IsRealDist u ↔ TemperedDistribution.conjDist u = u := by rfl

/-- A quasi-joint-spectral distribution `Q : Matrix m m 𝓢'(ℝⁿ, ℂ)` is Hermitian (`Q = Q†`) if
`conjDist (Q j i) = Q i j` for all `i, j : m`. -/
def IsHermitianQJSD {n : ℕ} {m : Type*}
    (Q : Matrix m m 𝓢'(EuclideanSpace ℝ (Fin n), ℂ)) : Prop :=
  ∀ i j : m, TemperedDistribution.conjDist (Q j i) = Q i j

@[simp]
theorem isHermitianQJSD_iff {n : ℕ} {m : Type*}
    {Q : Matrix m m 𝓢'(EuclideanSpace ℝ (Fin n), ℂ)} :
    IsHermitianQJSD Q ↔ ∀ i j : m, TemperedDistribution.conjDist (Q j i) = Q i j := by rfl

private lemma inv_sqrt_two_mul_self :
    (((Real.sqrt 2 : ℝ)⁻¹ : ℂ) * ((Real.sqrt 2 : ℝ)⁻¹ : ℂ)) = (2⁻¹ : ℂ) := by
  rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, ← mul_inv,
    Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2), Complex.ofReal_inv, Complex.ofReal_ofNat]

private lemma isDensityMatrix_single_basis {m : Type*} [Fintype m] [DecidableEq m] (i : m) :
    (Matrix.vecMulVec (Pi.single i (1 : ℂ)) (star (Pi.single i (1 : ℂ)))).IsDensityMatrix := by
  rw [Matrix.isDensityMatrix_iff]
  refine ⟨Matrix.posSemidef_vecMulVec_self_star _, ?_⟩
  rw [Matrix.trace]
  simp [Matrix.vecMulVec_apply, Pi.single_apply]

private lemma isDensityMatrix_two_point_superpos {m : Type*} [Fintype m] [DecidableEq m]
    {i j : m} (hij : i ≠ j) (c : ℂ) (hc : ‖c‖ = 1) :
    (Matrix.vecMulVec
      (fun k : m ↦
        if k = i then ((Real.sqrt 2 : ℝ)⁻¹ : ℂ)
        else if k = j then c * ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) else 0)
      (star fun k : m ↦
        if k = i then ((Real.sqrt 2 : ℝ)⁻¹ : ℂ)
        else if k = j then c * ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) else 0)).IsDensityMatrix := by
  let ψ : m → ℂ := fun k ↦
    if k = i then ((Real.sqrt 2 : ℝ)⁻¹ : ℂ)
    else if k = j then c * ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) else 0
  change (Matrix.vecMulVec ψ (star ψ)).IsDensityMatrix
  rw [Matrix.isDensityMatrix_iff]
  refine ⟨Matrix.posSemidef_vecMulVec_self_star ψ, ?_⟩
  rw [Matrix.trace]
  simp only [Matrix.diag_apply]
  have hji : j ≠ i := Ne.symm hij
  have hsum :
      (∑ k : m, Matrix.vecMulVec ψ (star ψ) k k) =
        Matrix.vecMulVec ψ (star ψ) i i + Matrix.vecMulVec ψ (star ψ) j j := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩)]
    have hzero : ∑ k ∈ (Finset.univ.erase i).erase j, Matrix.vecMulVec ψ (star ψ) k k = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
      have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
      simp [ψ, Matrix.vecMulVec_apply, hki, hkj]
    rw [hzero, add_zero]
  rw [hsum]
  have hii : Matrix.vecMulVec ψ (star ψ) i i = (2⁻¹ : ℂ) := by
    simp only [ψ, Matrix.vecMulVec_apply, Pi.star_apply, ↓reduceIte, RCLike.star_def,
      map_inv₀, Complex.conj_ofReal]
    exact inv_sqrt_two_mul_self
  have hjj : Matrix.vecMulVec ψ (star ψ) j j = (2⁻¹ : ℂ) := by
    simp only [ψ, Matrix.vecMulVec_apply, Pi.star_apply, hji, ↓reduceIte, star_mul',
      RCLike.star_def, map_inv₀, Complex.conj_ofReal]
    have hcc : c * (starRingEnd ℂ) c = 1 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hc, one_pow, Complex.ofReal_one]
    calc c * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * (((starRingEnd ℂ) c) * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹)
        = (c * (starRingEnd ℂ) c) *
            (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹) := by ring
      _ = (2⁻¹ : ℂ) := by rw [hcc, one_mul, inv_sqrt_two_mul_self]
  rw [hii, hjj]
  norm_num

/-- Equation (25): a quasi-classicalization generates real quasi-joint-probability distributions
for all density matrices `ρ` if and only if its QJSD `Q` is Hermitian (`Q = Q†`). -/
theorem qjpd_isRealDist_forall_iff_isHermitianQJSD {n : ℕ} {m : Type*} [Fintype m]
    (Q : Matrix m m 𝓢'(EuclideanSpace ℝ (Fin n), ℂ)) :
    (∀ ρ : Matrix m m ℂ, ρ.IsDensityMatrix → IsRealDist (qjpdOfQJSD Q ρ)) ↔
      IsHermitianQJSD Q := by
  classical
  constructor
  · intro hAll i j
    have hdiag : ∀ k : m, TemperedDistribution.conjDist (Q k k) = Q k k := fun k ↦ by
      have hk := hAll _ (isDensityMatrix_single_basis k)
      rw [isRealDist_iff, qjpdOfQJSD_pureState] at hk
      have hsimp :
          (∑ a : m, ∑ b : m,
            (star ((Pi.single k (1 : ℂ) : m → ℂ) a) * (Pi.single k (1 : ℂ) : m → ℂ) b) •
              Q a b) = Q k k := by
        rw [Finset.sum_eq_single k, Finset.sum_eq_single k]
        · simp
        · intro b _ hbk; simp [Pi.single_eq_of_ne hbk]
        · intro hk'; exact absurd (Finset.mem_univ k) hk'
        · intro a _ hak
          refine Finset.sum_eq_zero fun b _ ↦ ?_
          simp [Pi.single_eq_of_ne hak]
        · intro hk'; exact absurd (Finset.mem_univ k) hk'
      rwa [hsimp] at hk
    by_cases hij : i = j
    · subst hij; exact hdiag i
    · have hji : j ≠ i := Ne.symm hij
      have eval_two (c : ℂ) (hc : ‖c‖ = 1) :
          TemperedDistribution.conjDist (star c • Q i j + c • Q j i) =
            star c • Q i j + c • Q j i := by
        let s2 : ℂ := ((Real.sqrt 2 : ℝ)⁻¹ : ℂ)
        let ψ : m → ℂ := fun k ↦
          if k = j then s2 else if k = i then c * s2 else 0
        have hρ := hAll (Matrix.vecMulVec ψ (star ψ)) (isDensityMatrix_two_point_superpos hji c hc)
        rw [isRealDist_iff, qjpdOfQJSD_pureState] at hρ
        have hs2_star : star s2 = s2 := by
          simp [s2, RCLike.star_def, ← Complex.ofReal_inv]
        have hs2_sq : s2 * s2 = (2⁻¹ : ℂ) := inv_sqrt_two_mul_self
        have hcc : star c * c = 1 := by
          rw [Complex.star_def, Complex.conj_mul', hc, Complex.ofReal_one, one_pow]
        have hsum_eq :
            (∑ a : m, ∑ b : m, (star (ψ a) * ψ b) • Q a b) =
              (2⁻¹ : ℂ) • (Q j j + Q i i + (star c • Q i j + c • Q j i)) := by
          have hrow : ∀ a : m, a ≠ j → a ≠ i →
              ∑ b : m, (star (ψ a) * ψ b) • Q a b = 0 := fun a haj hai ↦ by
            refine Finset.sum_eq_zero fun b _ ↦ ?_
            simp [ψ, haj, hai]
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j),
            ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩),
            Finset.sum_eq_zero fun a ha ↦
              hrow a (Finset.mem_erase.mp (Finset.mem_erase.mp ha).2).1
                (Finset.mem_erase.mp ha).1,
            add_zero]
          have hcol (a : m) :
              ∑ b : m, (star (ψ a) * ψ b) • Q a b =
                (star (ψ a) * ψ j) • Q a j + (star (ψ a) * ψ i) • Q a i := by
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j),
              ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩),
              Finset.sum_eq_zero fun b hb ↦ by
                have hbi : b ≠ i := (Finset.mem_erase.mp hb).1
                have hbj : b ≠ j := (Finset.mem_erase.mp (Finset.mem_erase.mp hb).2).1
                simp [ψ, hbi, hbj],
              add_zero]
          rw [hcol j, hcol i]
          simp only [ψ, ↓reduceIte, hij, star_mul', hs2_star]
          have h1 : s2 * (c * s2) = (2⁻¹ : ℂ) * c := by linear_combination c * hs2_sq
          have h2 : (star c * s2) * s2 = (2⁻¹ : ℂ) * star c := by
            linear_combination star c * hs2_sq
          have h3 : (star c * s2) * (c * s2) = (2⁻¹ : ℂ) := by
            calc (star c * s2) * (c * s2) = (star c * c) * (s2 * s2) := by ring
              _ = (2⁻¹ : ℂ) := by rw [hcc, one_mul, hs2_sq]
          rw [hs2_sq, h1, h2, h3]
          simp only [smul_add, smul_smul]
          abel
        rw [hsum_eq] at hρ
        have hstar2 : star (2⁻¹ : ℂ) = (2⁻¹ : ℂ) := by simp
        rw [TemperedDistribution.conjDist_smul, hstar2, TemperedDistribution.conjDist_add,
          TemperedDistribution.conjDist_add, hdiag j, hdiag i] at hρ
        have hmul2 := congrArg ((2 : ℂ) • ·) hρ
        simp only [smul_smul] at hmul2
        have h2inv : (2 : ℂ) * (2⁻¹ : ℂ) = 1 := by norm_num
        rw [h2inv, one_smul, one_smul] at hmul2
        have hsub := congrArg (fun u ↦ u - (Q j j + Q i i)) hmul2
        simpa [add_sub_cancel_left] using hsub
      have hreal := eval_two 1 norm_one
      have himag := eval_two Complex.I Complex.norm_I
      simp only [star_one, one_smul, TemperedDistribution.conjDist_add] at hreal
      have hstarI : star (Complex.I : ℂ) = -Complex.I := by simp
      rw [hstarI] at himag
      simp only [neg_smul, TemperedDistribution.conjDist_add, TemperedDistribution.conjDist_neg,
        TemperedDistribution.conjDist_smul, hstarI, neg_neg] at himag
      have himag' := congrArg (Complex.I • ·) himag
      simp only [smul_add, smul_neg, smul_smul, Complex.I_mul_I, neg_one_smul, neg_neg] at himag'
      have hsum2 :
          (2 : ℂ) • TemperedDistribution.conjDist (Q j i) = (2 : ℂ) • Q i j := by
        calc (2 : ℂ) • TemperedDistribution.conjDist (Q j i)
            = (TemperedDistribution.conjDist (Q i j) + TemperedDistribution.conjDist (Q j i)) +
                (-TemperedDistribution.conjDist (Q i j) +
                  TemperedDistribution.conjDist (Q j i)) := by
              rw [two_smul]; abel
          _ = (Q i j + Q j i) + (Q i j + -Q j i) := by
              rw [hreal, himag']
          _ = (2 : ℂ) • Q i j := by rw [two_smul]; abel
      have hhalf := congrArg ((2⁻¹ : ℂ) • ·) hsum2
      simpa [smul_smul] using hhalf
  · intro hHerm ρ hρ
    rw [isRealDist_iff, qjpdOfQJSD_def, TemperedDistribution.conjDist_sum]
    simp_rw [TemperedDistribution.conjDist_sum, TemperedDistribution.conjDist_smul]
    have hρH := hρ.isHermitian
    have hswap :
        (∑ i : m, ∑ j : m, star (ρ j i) • TemperedDistribution.conjDist (Q i j)) =
          ∑ i : m, ∑ j : m, ρ i j • Q j i := by
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      have hentry : star (ρ j i) = ρ i j := by
        simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hρH.eq i) j
      rw [hentry, hHerm j i]
    rw [hswap, Finset.sum_comm]

/-- Equation (27): for an admissible (hence continuous and bounded) hashed operator `H`, its QJSD
`qjsd H` is Hermitian if and only if `H s = (H (-s))ᴴ` for all `s ∈ ℝⁿ`. -/
theorem isHermitianQJSD_qjsd_iff_conjTranspose_neg {n : ℕ} {m : Type*}
    {H : EuclideanSpace ℝ (Fin n) → Matrix m m ℂ} (hH : IsAdmissibleHashedOp H) :
    IsHermitianQJSD (qjsd H) ↔ ∀ s : EuclideanSpace ℝ (Fin n), H s = (H (-s))ᴴ := by
  rcases isAdmissibleHashedOp_iff.mp hH with ⟨hcont, C, hC⟩
  have hH_neg : IsAdmissibleHashedOp (fun s ↦ (H (-s))ᴴ) := by
    rw [isAdmissibleHashedOp_iff]
    refine ⟨?_, C, fun s i j ↦ ?_⟩
    · exact Continuous.matrix_conjTranspose (hcont.comp continuous_neg)
    · simpa [Matrix.conjTranspose_apply] using hC (-s) j i
  constructor
  · intro hHerm s
    ext i j
    have hij := hHerm i j
    rw [qjsd_apply_of_admissible hH j i, qjsd_apply_of_admissible hH i j] at hij
    have hneg_mem : MemLp (fun ξ : EuclideanSpace ℝ (Fin n) ↦
        star (H ((2 * Real.pi) • (-ξ)) j i)) ⊤
        (volume : Measure (EuclideanSpace ℝ (Fin n))) := by
      simpa [Matrix.conjTranspose_apply, smul_neg] using hH_neg.memLp_rescaled i j
    rw [TemperedDistribution.conjDist_fourierInv_toLp_top (hH.memLp_rescaled j i) hneg_mem] at hij
    have hinj :
        (((hneg_mem.toLp fun ξ ↦ star (H ((2 * Real.pi) • (-ξ)) j i)) :
            Lp ℂ ⊤ (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
            𝓢'(EuclideanSpace ℝ (Fin n), ℂ)) =
          ((((hH.memLp_rescaled i j).toLp fun ξ ↦ H ((2 * Real.pi) • ξ) i j) :
            Lp ℂ ⊤ (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
            𝓢'(EuclideanSpace ℝ (Fin n), ℂ)) := by
      have hf := congrArg 𝓕 hij
      simpa [FourierTransform.fourier_fourierInv_eq] using hf
    have hclm :
        MeasureTheory.Lp.toTemperedDistributionCLM ℂ
            (volume : Measure (EuclideanSpace ℝ (Fin n))) ⊤
            (hneg_mem.toLp fun ξ ↦ star (H ((2 * Real.pi) • (-ξ)) j i)) =
          MeasureTheory.Lp.toTemperedDistributionCLM ℂ
            (volume : Measure (EuclideanSpace ℝ (Fin n))) ⊤
            ((hH.memLp_rescaled i j).toLp fun ξ ↦ H ((2 * Real.pi) • ξ) i j) := by
      simpa only [MeasureTheory.Lp.toTemperedDistributionCLM_apply] using hinj
    have hlp :
        hneg_mem.toLp (fun ξ ↦ star (H ((2 * Real.pi) • (-ξ)) j i)) =
          (hH.memLp_rescaled i j).toLp (fun ξ ↦ H ((2 * Real.pi) • ξ) i j) := by
      have hsub :
          MeasureTheory.Lp.toTemperedDistributionCLM ℂ
              (volume : Measure (EuclideanSpace ℝ (Fin n))) ⊤
              (hneg_mem.toLp (fun ξ ↦ star (H ((2 * Real.pi) • (-ξ)) j i)) -
                (hH.memLp_rescaled i j).toLp (fun ξ ↦ H ((2 * Real.pi) • ξ) i j)) = 0 := by
        rw [map_sub, hclm, sub_self]
      have hker := (LinearMap.mem_ker.mpr hsub)
      rw [MeasureTheory.Lp.ker_toTemperedDistributionCLM_eq_bot] at hker
      exact sub_eq_zero.mp hker
    have hae :
        (fun ξ : EuclideanSpace ℝ (Fin n) ↦ star (H ((2 * Real.pi) • (-ξ)) j i)) =ᵐ[volume]
          fun ξ : EuclideanSpace ℝ (Fin n) ↦ H ((2 * Real.pi) • ξ) i j := by
      refine hneg_mem.coeFn_toLp.symm.trans ?_
      rw [hlp]
      exact (hH.memLp_rescaled i j).coeFn_toLp
    have hcontL : Continuous fun ξ : EuclideanSpace ℝ (Fin n) ↦
        star (H ((2 * Real.pi) • (-ξ)) j i) := by
      fun_prop
    have hcontR : Continuous fun ξ : EuclideanSpace ℝ (Fin n) ↦
        H ((2 * Real.pi) • ξ) i j := by
      fun_prop
    have hpt := (Continuous.ae_eq_iff_eq (μ := volume) hcontL hcontR).mp hae
    have hval :
        star (H ((2 * Real.pi) • (-((2 * Real.pi)⁻¹ • s))) j i) =
          H ((2 * Real.pi) • ((2 * Real.pi)⁻¹ • s)) i j :=
      congrFun hpt ((2 * Real.pi)⁻¹ • s)
    have hscale : (2 * Real.pi) • ((2 * Real.pi)⁻¹ • s) = s := by
      rw [smul_smul, mul_inv_cancel₀ Real.two_pi_pos.ne', one_smul]
    rw [smul_neg, hscale] at hval
    simpa [Matrix.conjTranspose_apply] using hval.symm
  · intro hSym i j
    rw [qjsd_apply_of_admissible hH j i, qjsd_apply_of_admissible hH i j]
    have hneg_mem : MemLp (fun ξ : EuclideanSpace ℝ (Fin n) ↦
        star (H ((2 * Real.pi) • (-ξ)) j i)) ⊤
        (volume : Measure (EuclideanSpace ℝ (Fin n))) := by
      simpa [Matrix.conjTranspose_apply, smul_neg] using hH_neg.memLp_rescaled i j
    rw [TemperedDistribution.conjDist_fourierInv_toLp_top (hH.memLp_rescaled j i) hneg_mem]
    congr 2
    apply MemLp.toLp_congr
    refine Filter.Eventually.of_forall fun ξ ↦ ?_
    have hpt := congrFun (congrFun (hSym ((2 * Real.pi) • ξ)) i) j
    simpa [Matrix.conjTranspose_apply, smul_neg] using hpt.symm

/-- The Wigner hashed operator satisfies `wignerHashedOp A s = (wignerHashedOp A (-s))ᴴ` for all
Hermitian observables `A`. -/
theorem wignerHashedOp_eq_conjTranspose_neg {n : ℕ} {m : Type*} [Fintype m] [DecidableEq m]
    {A : Fin n → Matrix m m ℂ} (hA : ∀ k, (A k).IsHermitian) (s : EuclideanSpace ℝ (Fin n)) :
    wignerHashedOp A s = (wignerHashedOp A (-s))ᴴ := by
  unfold wignerHashedOp
  rw [← Matrix.exp_conjTranspose, Matrix.conjTranspose_smul, Matrix.conjTranspose_sum]
  have harg :
      (-Complex.I) • ∑ k : Fin n, (s.ofLp k : ℂ) • A k =
        star (-Complex.I) • ∑ k : Fin n, (((-s).ofLp k : ℂ) • A k)ᴴ := by
    have hstar : star (-Complex.I : ℂ) = Complex.I := by simp
    rw [hstar]
    have hsum :
        (∑ k : Fin n, (((-s).ofLp k : ℂ) • A k)ᴴ) =
          -∑ k : Fin n, (s.ofLp k : ℂ) • A k := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hnegk : (-s).ofLp k = -(s.ofLp k) := rfl
      rw [hnegk, Matrix.conjTranspose_smul, (hA k).eq, Complex.ofReal_neg, star_neg,
        RCLike.star_def, Complex.conj_ofReal, neg_smul]
    rw [hsum, smul_neg, ← neg_smul]
  rw [harg]

/-- The Wigner QJSD is Hermitian for all Hermitian observables `A`. -/
theorem isHermitianQJSD_wigner {n : ℕ} {m : Type*} [Fintype m] [DecidableEq m]
    {A : Fin n → Matrix m m ℂ} (hA : ∀ k, (A k).IsHermitian) :
    IsHermitianQJSD (qjsd (wignerHashedOp A)) :=
  (isHermitianQJSD_qjsd_iff_conjTranspose_neg (isAdmissibleHashedOp_wignerHashedOp hA)).mpr
    (wignerHashedOp_eq_conjTranspose_neg hA)

/-- The Wigner quasi-joint-probability distribution is real-valued for every density matrix `ρ`. -/
theorem isRealDist_wignerDist {n : ℕ} {m : Type*} [Fintype m] [DecidableEq m]
    {A : Fin n → Matrix m m ℂ} (hA : ∀ k, (A k).IsHermitian) {ρ : Matrix m m ℂ}
    (hρ : ρ.IsDensityMatrix) :
    IsRealDist (wignerDist A ρ) := by
  rw [wignerDist_def, qjpd_def]
  exact (qjpd_isRealDist_forall_iff_isHermitianQJSD (qjsd (wignerHashedOp A))).mpr
    (isHermitianQJSD_wigner hA) ρ hρ

/-- Equations (28)–(29): a Hermitian QJSD quantizes every real-valued (`conjMap`-invariant)
Schwartz observable `f` to a Hermitian matrix. -/
theorem isHermitian_quantize_of_isHermitianQJSD {n : ℕ} {m : Type*}
    {Q : Matrix m m 𝓢'(EuclideanSpace ℝ (Fin n), ℂ)} (hQ : IsHermitianQJSD Q)
    {f : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)} (hf : f.conjMap = f) :
    (quantize Q f).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, quantize_apply]
  have hji := congrArg (fun u ↦ u f) (hQ i j)
  simpa [TemperedDistribution.conjDist_apply, hf] using hji

end RealQuasiClassicalization

/-! ### 3. Possible Values of Observables and State Distinguishability (Subsections 2.3 & 5.1) -/

section PossibleValues

/-- A vector `x ∈ ℝⁿ` is a possible value of observables `A₁, ..., Aₙ` if each coordinate `xₖ` is
an eigenvalue of `Aₖ`. -/
def IsPossibleValue {n : ℕ} {m : Type*} [Fintype m] {A : Fin n → Matrix m m ℂ}
    (hA : ∀ k, (A k).IsHermitian) (x : EuclideanSpace ℝ (Fin n)) : Prop :=
  ∀ k : Fin n, x.ofLp k ∈ (hA k).eigenvalueFinset

@[simp]
theorem isPossibleValue_iff {n : ℕ} {m : Type*} [Fintype m] {A : Fin n → Matrix m m ℂ}
    (hA : ∀ k, (A k).IsHermitian) {x : EuclideanSpace ℝ (Fin n)} :
    IsPossibleValue hA x ↔ ∀ k : Fin n, x.ofLp k ∈ (hA k).eigenvalueFinset := by rfl

/-- Finite set of all possible-value vectors `(α₁, ..., αₙ) ∈ ℝⁿ` of Hermitian observables
`A₁, ..., Aₙ`. -/
def possibleValueFinset {n : ℕ} {m : Type*} [Fintype m] {A : Fin n → Matrix m m ℂ}
    (hA : ∀ k, (A k).IsHermitian) : Finset (EuclideanSpace ℝ (Fin n)) := by
  classical
  exact (Fintype.piFinset fun k : Fin n ↦ (hA k).eigenvalueFinset).image (WithLp.toLp 2)

@[simp]
theorem mem_possibleValueFinset_iff {n : ℕ} {m : Type*} [Fintype m]
    {A : Fin n → Matrix m m ℂ} (hA : ∀ k, (A k).IsHermitian) {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ possibleValueFinset hA ↔ IsPossibleValue hA x := by
  classical
  unfold possibleValueFinset IsPossibleValue
  simp only [Finset.mem_image, Fintype.mem_piFinset]
  constructor
  · rintro ⟨f, hf, rfl⟩ k
    exact hf k
  · intro hx
    exact ⟨x.ofLp, hx, WithLp.toLp_ofLp 2 x⟩

/-- A quasi-probability mapping `D : Matrix m m ℂ → α` completely distinguishes the states of a
finite-state quantum system if `D ρ = D ρ'` implies `ρ = ρ'` for all density matrices `ρ, ρ'`. -/
def IsStateDistinguishable {m α : Type*} [Fintype m] (D : Matrix m m ℂ → α) : Prop :=
  ∀ ⦃ρ ρ' : Matrix m m ℂ⦄, ρ.IsDensityMatrix → ρ'.IsDensityMatrix → D ρ = D ρ' → ρ = ρ'

@[simp]
theorem isStateDistinguishable_iff {m α : Type*} [Fintype m] {D : Matrix m m ℂ → α} :
    IsStateDistinguishable D ↔
      ∀ ⦃ρ ρ' : Matrix m m ℂ⦄, ρ.IsDensityMatrix → ρ'.IsDensityMatrix → D ρ = D ρ' → ρ = ρ' := by
  rfl

end PossibleValues

end Papers.arxiv_2309_06836
