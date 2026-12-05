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

public import Papers.arxiv_2312_16991.ToricReplicaLimits

import PaperLib.Probability.StatisticalMechanics.MultiBodyGKS
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Toric Code Truncated Replica Spin Model and GKS Monotonicity

Formalizes the truncated `n → ∞` replica Ising model for the imperfectly POVM-prepared 2D toric
code via `ProbabilityTheory.multiBodyIsingHamiltonian` (SI Eqs. S93–S98):

1. Embedding `ToricReplicaEdge L R := Fin R × ToricEdge L` and `toricTruncatedCoupling L R J h`
   matching the truncated replica Ising Hamiltonian.
2. Nonnegative Walsh–Fourier spin-product expansion of the logical matching observable
   `toricTruncatedMatchObs` and GKS I/II correlation inequalities.
3. Exact `J`- and `h`-derivatives via `hasDerivAt_multiBodyIsingExpect_line`, monotonicity of
   `toricTruncatedMatchExpect` wrt `J`, `h`, and `β`, and repaired monotonicity of the truncated
   Rényi AQEC relative entropy `toricTruncatedRenyiRelEntJH` (`deriv ≤ 0` in `J, h, β`, and
   monotonically increasing wrt `1 / β`).

All results are proved under standard Lean axioms.

## Source correspondence

Corresponds to Yuanchen Zhao and Dong E. Liu, *"Extracting Error Thresholds through the Framework
of Approximate Quantum Error Correction Condition"*, `arXiv:2312.16991v1`, Main Text line 52
and Supplemental Information Sec. SIII, Eqs. (S93)–(S98).
-/

public section

noncomputable section

open scoped ComplexOrder Kronecker Matrix MatrixOrder

namespace Papers.arxiv_2312_16991

/-! ### Truncated `n → ∞` Replica Spin Model via `MultiBodyGKS` -/

/-- Replica-indexed edge type `Fin R × ToricEdge L` for the classical multi-body spin model. -/
abbrev ToricReplicaEdge (L R : ℕ) : Type := Fin R × ToricEdge L

/-- Canonical equivalence between replica spin assignments `Fin R → ToricConfig L` and
configurations `ToricReplicaEdge L R → Bool`. -/
def toricReplicaSpinEquiv (L R : ℕ) :
    (Fin R → ToricConfig L) ≃ (ToricReplicaEdge L R → Bool) where
  toFun η x := η x.1 x.2
  invFun ω α e := ω (α, e)
  left_inv _ := rfl
  right_inv _ := rfl

/-- Definitional expansion of `toricReplicaSpinEquiv`. -/
theorem toricReplicaSpinEquiv_def (L R : ℕ) :
    toricReplicaSpinEquiv L R =
      { toFun := fun η x ↦ η x.1 x.2
        invFun := fun ω α e ↦ ω (α, e)
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl } := by rfl

/-- Forward evaluation of `toricReplicaSpinEquiv`. -/
@[simp, grind =]
theorem toricReplicaSpinEquiv_apply {L R : ℕ} (η : Fin R → ToricConfig L)
    (x : ToricReplicaEdge L R) :
    toricReplicaSpinEquiv L R η x = η x.1 x.2 := by rfl

/-- Inverse evaluation of `toricReplicaSpinEquiv`. -/
@[simp, grind =]
theorem toricReplicaSpinEquiv_symm_apply {L R : ℕ} (ω : ToricReplicaEdge L R → Bool)
    (α : Fin R) (e : ToricEdge L) :
    (toricReplicaSpinEquiv L R).symm ω α e = ω (α, e) := by rfl

/-- Edge subset of `ToricReplicaEdge L R` forming the boundary of plaquette `p` in replica `α`. -/
def plaquetteEdgeSet {L R : ℕ} (α : Fin R) (p : ToricSite L) :
    Finset (ToricReplicaEdge L R) :=
  (plaquetteBoundary p).image (fun e ↦ (α, e))

/-- Definitional expansion of `plaquetteEdgeSet`. -/
theorem plaquetteEdgeSet_def {L R : ℕ} (α : Fin R) (p : ToricSite L) :
    plaquetteEdgeSet α p = (plaquetteBoundary p).image (fun e ↦ (α, e)) := by rfl

private lemma isingSpinProd_plaquetteEdgeSet {L R : ℕ} (α : Fin R) (p : ToricSite L)
    (η : Fin R → ToricConfig L) :
    ProbabilityTheory.isingSpinProd (plaquetteEdgeSet α p) (toricReplicaSpinEquiv L R η) =
      plaquetteSpin (η α) p := by
  rw [plaquetteEdgeSet_def, ProbabilityTheory.isingSpinProd_def, plaquetteSpin_def,
    ProbabilityTheory.isingSpinProd_def, Finset.prod_image]
  · simp
  · intro e₁ _ e₂ _ h
    exact (Prod.mk.inj h).2

/-- Hypergraph coupling `J_A` for the truncated `n → ∞` replica Ising Hamiltonian (SI Eq. S93),
using `symmDiff` so multi-spin products match `U_p^(α) U_p^(α+1)` for every `R ≥ 1`. -/
def toricTruncatedCoupling (L R : ℕ) [NeZero L] [NeZero R] (J h : ℝ)
    (A : Finset (ToricReplicaEdge L R)) : ℝ :=
  h * ∑ α : Fin R, ∑ e : ToricEdge L, (if A = {(α, e)} then 1 else 0) +
    J * ∑ α : Fin R, ∑ p : ToricSite L,
      (if A = symmDiff (plaquetteEdgeSet α p) (plaquetteEdgeSet (α + 1) p) then 1 else 0)

/-- Definitional expansion of `toricTruncatedCoupling`. -/
theorem toricTruncatedCoupling_def (L R : ℕ) [NeZero L] [NeZero R] (J h : ℝ)
    (A : Finset (ToricReplicaEdge L R)) :
    toricTruncatedCoupling L R J h A =
      h * ∑ α : Fin R, ∑ e : ToricEdge L, (if A = {(α, e)} then 1 else 0) +
        J * ∑ α : Fin R, ∑ p : ToricSite L,
          (if A = symmDiff (plaquetteEdgeSet α p) (plaquetteEdgeSet (α + 1) p)
            then 1 else 0) := by
  rfl

/-- Nonnegativity of `toricTruncatedCoupling L R J h` when `0 ≤ J` and `0 ≤ h`. -/
theorem toricTruncatedCoupling_nonneg {L R : ℕ} [NeZero L] [NeZero R] {J h : ℝ}
    (hJ : 0 ≤ J) (hh : 0 ≤ h) (A : Finset (ToricReplicaEdge L R)) :
    0 ≤ toricTruncatedCoupling L R J h A := by
  rw [toricTruncatedCoupling_def]
  refine add_nonneg (mul_nonneg hh ?_) (mul_nonneg hJ ?_)
  · refine Finset.sum_nonneg fun α _ ↦ Finset.sum_nonneg fun e _ ↦ by
      split_ifs <;> norm_num
  · refine Finset.sum_nonneg fun α _ ↦ Finset.sum_nonneg fun p _ ↦ by
      split_ifs <;> norm_num

/-- Nonnegativity of `(1 / 2) * Real.log (Real.cosh β)` for all `β : ℝ`. -/
theorem half_log_cosh_nonneg (β : ℝ) : 0 ≤ (1 / 2 : ℝ) * Real.log (Real.cosh β) :=
  mul_nonneg (by norm_num) (Real.log_nonneg (Real.one_le_cosh β))

/-- Nonnegativity of `toricReplicaField p` for `0 < p ≤ 1 / 2`. -/
theorem toricReplicaField_nonneg {p : ℝ} (hp0 : 0 < p) (hp12 : p ≤ 1 / 2) :
    0 ≤ toricReplicaField p := by
  rw [toricReplicaField_def]
  refine mul_nonneg (by norm_num) (Real.log_nonneg ?_)
  rw [le_div_iff₀ hp0]
  linarith

/-- Nonnegativity of `toricTruncatedCoupling` at physical parameters `(β, p)` with `0 < p ≤ 1/2`.
-/
theorem toricTruncatedCoupling_field_nonneg {L R : ℕ} [NeZero L] [NeZero R] (β : ℝ) {p : ℝ}
    (hp0 : 0 < p) (hp12 : p ≤ 1 / 2) (A : Finset (ToricReplicaEdge L R)) :
    0 ≤ toricTruncatedCoupling L R ((1 / 2 : ℝ) * Real.log (Real.cosh β))
      (toricReplicaField p) A :=
  toricTruncatedCoupling_nonneg (half_log_cosh_nonneg β) (toricReplicaField_nonneg hp0 hp12) A

/-- Exact equality between `ProbabilityTheory.multiBodyIsingHamiltonian` of
`toricTruncatedCoupling` and the truncated `n → ∞` replica Ising Hamiltonian (SI Eq. S93). -/
theorem multiBodyIsingHamiltonian_toricTruncated (L R : ℕ) [NeZero L] [NeZero R] (J h : ℝ)
    (η : Fin R → ToricConfig L) :
    ProbabilityTheory.multiBodyIsingHamiltonian (toricTruncatedCoupling L R J h)
        (toricReplicaSpinEquiv L R η) =
      -(∑ α : Fin R,
        (h * ∑ e : ToricEdge L, ProbabilityTheory.isingSpin (η α e) +
          J * ∑ p : ToricSite L, plaquetteSpin (η α) p * plaquetteSpin (η (α + 1)) p)) := by
  rw [ProbabilityTheory.multiBodyIsingHamiltonian_def]
  congr 1
  simp_rw [toricTruncatedCoupling_def, add_mul, Finset.sum_add_distrib]
  have h1 : (∑ A : Finset (ToricReplicaEdge L R),
      (h * ∑ α : Fin R, ∑ e : ToricEdge L, (if A = {(α, e)} then (1 : ℝ) else 0)) *
        ProbabilityTheory.isingSpinProd A (toricReplicaSpinEquiv L R η)) =
      ∑ α : Fin R, h * ∑ e : ToricEdge L, ProbabilityTheory.isingSpin (η α e) := by
    have hre : ∀ A : Finset (ToricReplicaEdge L R),
        (h * ∑ α : Fin R, ∑ e : ToricEdge L, (if A = {(α, e)} then (1 : ℝ) else 0)) *
          ProbabilityTheory.isingSpinProd A (toricReplicaSpinEquiv L R η) =
        ∑ α : Fin R, h * ∑ e : ToricEdge L,
          if A = {(α, e)} then ProbabilityTheory.isingSpinProd A (toricReplicaSpinEquiv L R η)
          else 0 := fun A ↦ by
      rw [mul_assoc, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      congr 1
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      split_ifs <;> ring
    simp_rw [hre, Finset.sum_comm (s := (Finset.univ : Finset (Finset (ToricReplicaEdge L R))))]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [← Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm (s := (Finset.univ : Finset (Finset (ToricReplicaEdge L R))))]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    have hit : (∑ A : Finset (ToricReplicaEdge L R),
        if A = {(α, e)} then ProbabilityTheory.isingSpinProd A (toricReplicaSpinEquiv L R η)
        else 0) = ProbabilityTheory.isingSpinProd ({(α, e)}) (toricReplicaSpinEquiv L R η) := by
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [hit, ProbabilityTheory.isingSpinProd_singleton, toricReplicaSpinEquiv_apply]
  have h2 : (∑ A : Finset (ToricReplicaEdge L R),
      (J * ∑ α : Fin R, ∑ p : ToricSite L,
        (if A = symmDiff (plaquetteEdgeSet α p) (plaquetteEdgeSet (α + 1) p)
          then (1 : ℝ) else 0)) *
        ProbabilityTheory.isingSpinProd A (toricReplicaSpinEquiv L R η)) =
      ∑ α : Fin R, J * ∑ p : ToricSite L,
        plaquetteSpin (η α) p * plaquetteSpin (η (α + 1)) p := by
    have hre : ∀ A : Finset (ToricReplicaEdge L R),
        (J * ∑ α : Fin R, ∑ p : ToricSite L,
          (if A = symmDiff (plaquetteEdgeSet α p) (plaquetteEdgeSet (α + 1) p)
            then (1 : ℝ) else 0)) *
          ProbabilityTheory.isingSpinProd A (toricReplicaSpinEquiv L R η) =
        ∑ α : Fin R, J * ∑ p : ToricSite L,
          if A = symmDiff (plaquetteEdgeSet α p) (plaquetteEdgeSet (α + 1) p)
          then ProbabilityTheory.isingSpinProd A (toricReplicaSpinEquiv L R η)
          else 0 := fun A ↦ by
      rw [mul_assoc, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      congr 1
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      split_ifs <;> ring
    simp_rw [hre, Finset.sum_comm (s := (Finset.univ : Finset (Finset (ToricReplicaEdge L R))))]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [← Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm (s := (Finset.univ : Finset (Finset (ToricReplicaEdge L R))))]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    have hit : (∑ A : Finset (ToricReplicaEdge L R),
        if A = symmDiff (plaquetteEdgeSet α p) (plaquetteEdgeSet (α + 1) p)
        then ProbabilityTheory.isingSpinProd A (toricReplicaSpinEquiv L R η) else 0) =
        ProbabilityTheory.isingSpinProd
          (symmDiff (plaquetteEdgeSet α p) (plaquetteEdgeSet (α + 1) p))
          (toricReplicaSpinEquiv L R η) := by
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [hit, ← ProbabilityTheory.isingSpinProd_mul_isingSpinProd,
      isingSpinProd_plaquetteEdgeSet, isingSpinProd_plaquetteEdgeSet]
  rw [h1, h2, ← Finset.sum_add_distrib]

/-- Logical-class replica matching observable on `ToricReplicaEdge L R → Bool`. -/
def toricTruncatedMatchObs (L R : ℕ) [NeZero L] [NeZero R]
    (ω : ToricReplicaEdge L R → Bool) : ℝ :=
  toricLogicalMatchFactor L R ((toricReplicaSpinEquiv L R).symm ω)

/-- Definitional expansion of `toricTruncatedMatchObs`. -/
theorem toricTruncatedMatchObs_def (L R : ℕ) [NeZero L] [NeZero R]
    (ω : ToricReplicaEdge L R → Bool) :
    toricTruncatedMatchObs L R ω =
      toricLogicalMatchFactor L R ((toricReplicaSpinEquiv L R).symm ω) := by rfl

/-- Nonnegativity of `toricTruncatedMatchObs`. -/
theorem toricTruncatedMatchObs_nonneg (L R : ℕ) [NeZero L] [NeZero R]
    (ω : ToricReplicaEdge L R → Bool) :
    0 ≤ toricTruncatedMatchObs L R ω :=
  toricLogicalMatchFactor_nonneg L R _

/-- `toricTruncatedMatchObs` evaluates to `1` on the all-`true` spin configuration. -/
@[simp]
theorem toricTruncatedMatchObs_true (L R : ℕ) [NeZero L] [NeZero R] :
    toricTruncatedMatchObs L R (fun _ ↦ true) = 1 :=
  toricLogicalMatchFactor_true L R

private def loopEdgeSet {L R : ℕ} (α : Fin R) (l : Finset (ToricEdge L)) :
    Finset (ToricReplicaEdge L R) :=
  l.image (fun e ↦ (α, e))

private lemma isingSpinProd_loopEdgeSet {L R : ℕ} (α : Fin R) (l : Finset (ToricEdge L))
    (ω : ToricReplicaEdge L R → Bool) :
    ProbabilityTheory.isingSpinProd (loopEdgeSet α l) ω =
      ProbabilityTheory.isingSpinProd l ((toricReplicaSpinEquiv L R).symm ω α) := by
  rw [loopEdgeSet, ProbabilityTheory.isingSpinProd_def, ProbabilityTheory.isingSpinProd_def,
    Finset.prod_image]
  · simp
  · intro e₁ _ e₂ _ h
    exact (Prod.mk.inj h).2

private def matchBondSet (L R : ℕ) [NeZero L] [NeZero R] :
    Bool × Fin R → Finset (ToricReplicaEdge L R)
  | (false, α) =>
      symmDiff (loopEdgeSet α (logicalZLoop1 L)) (loopEdgeSet (α + 1) (logicalZLoop1 L))
  | (true, α) =>
      symmDiff (loopEdgeSet α (logicalZLoop2 L)) (loopEdgeSet (α + 1) (logicalZLoop2 L))

private def foldSymmDiff {ι V : Type*} [DecidableEq V] (g : ι → Finset V) (t : Finset ι) :
    Finset V :=
  let _ : Std.Commutative (symmDiff : Finset V → Finset V → Finset V) := ⟨symmDiff_comm⟩
  let _ : Std.Associative (symmDiff : Finset V → Finset V → Finset V) := ⟨symmDiff_assoc⟩
  t.fold symmDiff ∅ g

private lemma prod_isingSpinProd_eq_foldSymmDiff {ι V : Type*} [DecidableEq V]
    (g : ι → Finset V) (t : Finset ι) (ω : V → Bool) :
    (∏ i ∈ t, ProbabilityTheory.isingSpinProd (g i) ω) =
      ProbabilityTheory.isingSpinProd (foldSymmDiff g t) ω := by
  classical
  let _ : Std.Commutative (symmDiff : Finset V → Finset V → Finset V) := ⟨symmDiff_comm⟩
  let _ : Std.Associative (symmDiff : Finset V → Finset V → Finset V) := ⟨symmDiff_assoc⟩
  induction t using Finset.induction_on with
  | empty => simp [foldSymmDiff]
  | @insert a s ha ih =>
    change _ = ProbabilityTheory.isingSpinProd (Finset.fold symmDiff ∅ g (insert a s)) ω
    rw [Finset.prod_insert ha, Finset.fold_insert ha]
    change _ = ProbabilityTheory.isingSpinProd (symmDiff (g a) (foldSymmDiff g s)) ω
    rw [ih, ProbabilityTheory.isingSpinProd_mul_isingSpinProd]

/-- Nonnegative Walsh–Fourier spin-product expansion of `toricTruncatedMatchObs` via
`Finset.prod_one_add` and `isingSpinProd_mul_isingSpinProd`. -/
theorem toricTruncatedMatchObs_eq_nonneg_spinExpansion (L R : ℕ) [NeZero L] [NeZero R] :
    ∃ c : Finset (ToricReplicaEdge L R) → ℝ,
      (∀ A, 0 ≤ c A) ∧
      ∀ ω : ToricReplicaEdge L R → Bool,
        toricTruncatedMatchObs L R ω =
          ∑ A : Finset (ToricReplicaEdge L R), c A * ProbabilityTheory.isingSpinProd A ω := by
  classical
  let foldMap : Finset (Bool × Fin R) → Finset (ToricReplicaEdge L R) :=
    foldSymmDiff (matchBondSet L R)
  refine ⟨fun A ↦ (1 / 2 : ℝ) ^ (2 * R) *
      ∑ t ∈ (Finset.univ : Finset (Bool × Fin R)).powerset, if foldMap t = A then 1 else 0,
    fun A ↦ mul_nonneg (by positivity) (Finset.sum_nonneg fun t _ ↦ by split_ifs <;> norm_num),
    fun ω ↦ ?_⟩
  have hprod : toricTruncatedMatchObs L R ω =
      (1 / 2 : ℝ) ^ (2 * R) *
        ∏ k : Bool × Fin R, (1 + ProbabilityTheory.isingSpinProd (matchBondSet L R k) ω) := by
    rw [toricTruncatedMatchObs_def, toricLogicalMatchFactor_def]
    have hfac : ∀ α : Fin R,
        (((1 + ProbabilityTheory.isingSpinProd (logicalZLoop1 L)
            ((toricReplicaSpinEquiv L R).symm ω α) *
            ProbabilityTheory.isingSpinProd (logicalZLoop1 L)
              ((toricReplicaSpinEquiv L R).symm ω (α + 1))) / 2) *
          ((1 + ProbabilityTheory.isingSpinProd (logicalZLoop2 L)
            ((toricReplicaSpinEquiv L R).symm ω α) *
            ProbabilityTheory.isingSpinProd (logicalZLoop2 L)
              ((toricReplicaSpinEquiv L R).symm ω (α + 1))) / 2)) =
        (1 / 2 : ℝ) ^ 2 *
          ((1 + ProbabilityTheory.isingSpinProd (matchBondSet L R (false, α)) ω) *
            (1 + ProbabilityTheory.isingSpinProd (matchBondSet L R (true, α)) ω)) := fun α ↦ by
      simp only [matchBondSet, ← ProbabilityTheory.isingSpinProd_mul_isingSpinProd,
        isingSpinProd_loopEdgeSet]
      ring
    simp_rw [hfac, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ← pow_mul, mul_comm 2 R, Fintype.prod_prod_type, Fintype.prod_bool]
    congr 1
    exact mul_comm _ _
  rw [hprod, Finset.prod_one_add]
  have hfold : ∀ t ∈ (Finset.univ : Finset (Bool × Fin R)).powerset,
      (∏ k ∈ t, ProbabilityTheory.isingSpinProd (matchBondSet L R k) ω) =
        ∑ A : Finset (ToricReplicaEdge L R),
          (if foldMap t = A then (1 : ℝ) else 0) * ProbabilityTheory.isingSpinProd A ω :=
    fun t _ ↦ by
      rw [prod_isingSpinProd_eq_foldSymmDiff]
      simp [foldMap]
  rw [Finset.sum_congr rfl hfold, Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun A _ ↦ ?_
  rw [← Finset.sum_mul, mul_assoc]

/-- First GKS inequality for the truncated `n → ∞` replica Ising model (SI Eq. S94). -/
theorem toricTruncated_expect_isingSpinProd_nonneg (L R : ℕ) [NeZero L] [NeZero R] {J h : ℝ}
    (hJ : 0 ≤ J) (hh : 0 ≤ h) (A : Finset (ToricReplicaEdge L R)) :
    0 ≤ ProbabilityTheory.multiBodyIsingExpect (toricTruncatedCoupling L R J h)
      (ProbabilityTheory.isingSpinProd A) :=
  ProbabilityTheory.multiBodyIsingExpect_isingSpinProd_nonneg
    (toricTruncatedCoupling_nonneg hJ hh) A

/-- Second GKS inequality for the truncated `n → ∞` replica Ising model (SI Eq. S94). -/
theorem toricTruncated_cov_isingSpinProd_nonneg (L R : ℕ) [NeZero L] [NeZero R] {J h : ℝ}
    (hJ : 0 ≤ J) (hh : 0 ≤ h) (A B : Finset (ToricReplicaEdge L R)) :
    0 ≤ ProbabilityTheory.multiBodyIsingCov (toricTruncatedCoupling L R J h)
      (ProbabilityTheory.isingSpinProd A) (ProbabilityTheory.isingSpinProd B) :=
  ProbabilityTheory.multiBodyIsingCov_isingSpinProd_nonneg
    (toricTruncatedCoupling_nonneg hJ hh) A B

/-- Gibbs expectation of `toricTruncatedMatchObs` in the truncated `n → ∞` replica model. -/
def toricTruncatedMatchExpect (L R : ℕ) [NeZero L] [NeZero R] (J h : ℝ) : ℝ :=
  ProbabilityTheory.multiBodyIsingExpect (toricTruncatedCoupling L R J h)
    (toricTruncatedMatchObs L R)

/-- Definitional expansion of `toricTruncatedMatchExpect`. -/
theorem toricTruncatedMatchExpect_def (L R : ℕ) [NeZero L] [NeZero R] (J h : ℝ) :
    toricTruncatedMatchExpect L R J h =
      ProbabilityTheory.multiBodyIsingExpect (toricTruncatedCoupling L R J h)
        (toricTruncatedMatchObs L R) := by rfl

/-- Strict positivity `0 < toricTruncatedMatchExpect L R J h` for all `J, h : ℝ`. -/
theorem toricTruncatedMatchExpect_pos (L R : ℕ) [NeZero L] [NeZero R] (J h : ℝ) :
    0 < toricTruncatedMatchExpect L R J h := by
  classical
  rw [toricTruncatedMatchExpect_def, ProbabilityTheory.multiBodyIsingExpect_eq_sum]
  refine div_pos ?_ (ProbabilityTheory.multiBodyIsingPartition_pos _)
  refine Finset.sum_pos' (fun ω _ ↦ mul_nonneg
      (ProbabilityTheory.multiBodyIsingWeight_nonneg _ _)
      (toricTruncatedMatchObs_nonneg L R ω)) ?_
  refine ⟨fun _ ↦ true, Finset.mem_univ _, ?_⟩
  rw [toricTruncatedMatchObs_true, mul_one]
  exact ProbabilityTheory.multiBodyIsingWeight_pos _ _

private def fieldCouplingIndicator (L R : ℕ) [NeZero L]
    (A : Finset (ToricReplicaEdge L R)) : ℝ :=
  ∑ α : Fin R, ∑ e : ToricEdge L, if A = {(α, e)} then 1 else 0

private def plaqCouplingIndicator (L R : ℕ) [NeZero L] [NeZero R]
    (A : Finset (ToricReplicaEdge L R)) : ℝ :=
  ∑ α : Fin R, ∑ p : ToricSite L,
    if A = symmDiff (plaquetteEdgeSet α p) (plaquetteEdgeSet (α + 1) p) then 1 else 0

/-- Exact `J`-derivative of `toricTruncatedMatchExpect L R J h` via GKS II (SI Eqs. S96–S97). -/
theorem hasDerivAt_toricTruncated_matchExpect_J (L R : ℕ) [NeZero L] [NeZero R] (J h : ℝ) :
    HasDerivAt (fun J' : ℝ ↦ toricTruncatedMatchExpect L R J' h)
      (∑ α : Fin R, ∑ p : ToricSite L,
        ProbabilityTheory.multiBodyIsingCov (toricTruncatedCoupling L R J h)
          (toricTruncatedMatchObs L R)
          (ProbabilityTheory.isingSpinProd
            (symmDiff (plaquetteEdgeSet α p) (plaquetteEdgeSet (α + 1) p)))) J := by
  have hline := ProbabilityTheory.hasDerivAt_multiBodyIsingExpect_line
    (toricTruncatedCoupling L R 0 h) (plaqCouplingIndicator L R) (toricTruncatedMatchObs L R) J
  have hfun : (fun s : ℝ ↦ ProbabilityTheory.multiBodyIsingExpect
      (fun B ↦ toricTruncatedCoupling L R 0 h B + s * plaqCouplingIndicator L R B)
      (toricTruncatedMatchObs L R)) = fun J' : ℝ ↦ toricTruncatedMatchExpect L R J' h := by
    ext J'
    rw [toricTruncatedMatchExpect_def]
    congr 1; ext B
    simp only [toricTruncatedCoupling_def, plaqCouplingIndicator, zero_mul, add_zero]
  have hcoupl : (fun C ↦ toricTruncatedCoupling L R 0 h C + J * plaqCouplingIndicator L R C) =
      toricTruncatedCoupling L R J h := by
    ext C
    simp only [toricTruncatedCoupling_def, plaqCouplingIndicator, zero_mul, add_zero]
  rw [hfun, hcoupl] at hline
  refine hline.congr_deriv ?_
  have hre : ∀ B : Finset (ToricReplicaEdge L R),
      plaqCouplingIndicator L R B *
        ProbabilityTheory.multiBodyIsingCov (toricTruncatedCoupling L R J h)
          (toricTruncatedMatchObs L R) (ProbabilityTheory.isingSpinProd B) =
      ∑ α : Fin R, ∑ p : ToricSite L,
        if B = symmDiff (plaquetteEdgeSet α p) (plaquetteEdgeSet (α + 1) p)
        then ProbabilityTheory.multiBodyIsingCov (toricTruncatedCoupling L R J h)
          (toricTruncatedMatchObs L R) (ProbabilityTheory.isingSpinProd B)
        else 0 := fun B ↦ by
    rw [plaqCouplingIndicator, Finset.sum_mul]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    split_ifs <;> ring
  simp_rw [hre, Finset.sum_comm (s := (Finset.univ : Finset (Finset (ToricReplicaEdge L R))))]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- Exact `h`-derivative of `toricTruncatedMatchExpect L R J h` via GKS II (SI Eqs. S96–S97). -/
theorem hasDerivAt_toricTruncated_matchExpect_h (L R : ℕ) [NeZero L] [NeZero R] (J h : ℝ) :
    HasDerivAt (fun h' : ℝ ↦ toricTruncatedMatchExpect L R J h')
      (∑ α : Fin R, ∑ e : ToricEdge L,
        ProbabilityTheory.multiBodyIsingCov (toricTruncatedCoupling L R J h)
          (toricTruncatedMatchObs L R) (ProbabilityTheory.isingSpinProd {(α, e)})) h := by
  have hline := ProbabilityTheory.hasDerivAt_multiBodyIsingExpect_line
    (toricTruncatedCoupling L R J 0) (fieldCouplingIndicator L R) (toricTruncatedMatchObs L R) h
  have hfun : (fun s : ℝ ↦ ProbabilityTheory.multiBodyIsingExpect
      (fun B ↦ toricTruncatedCoupling L R J 0 B + s * fieldCouplingIndicator L R B)
      (toricTruncatedMatchObs L R)) = fun h' : ℝ ↦ toricTruncatedMatchExpect L R J h' := by
    ext h'
    rw [toricTruncatedMatchExpect_def]
    congr 1; ext B
    simp only [toricTruncatedCoupling_def, fieldCouplingIndicator, zero_mul, zero_add]
    ring
  have hcoupl : (fun C ↦ toricTruncatedCoupling L R J 0 C + h * fieldCouplingIndicator L R C) =
      toricTruncatedCoupling L R J h := by
    ext C
    simp only [toricTruncatedCoupling_def, fieldCouplingIndicator, zero_mul, zero_add]
    ring
  rw [hfun, hcoupl] at hline
  refine hline.congr_deriv ?_
  have hre : ∀ B : Finset (ToricReplicaEdge L R),
      fieldCouplingIndicator L R B *
        ProbabilityTheory.multiBodyIsingCov (toricTruncatedCoupling L R J h)
          (toricTruncatedMatchObs L R) (ProbabilityTheory.isingSpinProd B) =
      ∑ α : Fin R, ∑ e : ToricEdge L,
        if B = {(α, e)}
        then ProbabilityTheory.multiBodyIsingCov (toricTruncatedCoupling L R J h)
          (toricTruncatedMatchObs L R) (ProbabilityTheory.isingSpinProd B)
        else 0 := fun B ↦ by
    rw [fieldCouplingIndicator, Finset.sum_mul]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    split_ifs <;> ring
  simp_rw [hre, Finset.sum_comm (s := (Finset.univ : Finset (Finset (ToricReplicaEdge L R))))]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

private lemma cov_toricTruncatedMatchObs_nonneg (L R : ℕ) [NeZero L] [NeZero R] {J h : ℝ}
    (hJ : 0 ≤ J) (hh : 0 ≤ h) (B : Finset (ToricReplicaEdge L R)) :
    0 ≤ ProbabilityTheory.multiBodyIsingCov (toricTruncatedCoupling L R J h)
      (toricTruncatedMatchObs L R) (ProbabilityTheory.isingSpinProd B) := by
  classical
  rcases toricTruncatedMatchObs_eq_nonneg_spinExpansion L R with ⟨c, hc, hexp⟩
  have hobs : toricTruncatedMatchObs L R =
      fun ω ↦ ∑ A : Finset (ToricReplicaEdge L R), c A * ProbabilityTheory.isingSpinProd A ω :=
    funext hexp
  have hB : ProbabilityTheory.isingSpinProd B =
      fun ω ↦ ∑ A : Finset (ToricReplicaEdge L R),
        (if A = B then (1 : ℝ) else 0) * ProbabilityTheory.isingSpinProd A ω := by
    ext ω; simp
  rw [hobs, hB]
  exact ProbabilityTheory.multiBodyIsingCov_nonneg_of_nonneg_spinExpansion
    (toricTruncatedCoupling_nonneg hJ hh) hc (fun A ↦ by split_ifs <;> norm_num)

/-- Monotonicity of `toricTruncatedMatchExpect` wrt `J ≥ 0` when `0 ≤ h` (SI Eq. S97). -/
theorem monotoneOn_toricTruncated_matchExpect_J (L R : ℕ) [NeZero L] [NeZero R] {h : ℝ}
    (hh : 0 ≤ h) :
    MonotoneOn (fun J : ℝ ↦ toricTruncatedMatchExpect L R J h) (Set.Ici 0) := by
  have hdiff : ∀ J : ℝ, DifferentiableAt ℝ (fun J' ↦ toricTruncatedMatchExpect L R J' h) J :=
    fun J ↦ (hasDerivAt_toricTruncated_matchExpect_J L R J h).differentiableAt
  refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
    (fun J _ ↦ (hdiff J).continuousAt.continuousWithinAt)
    (fun J _ ↦ (hdiff J).differentiableWithinAt) fun J hJ ↦ ?_
  have hJ0 : 0 ≤ J := (interior_subset hJ : 0 ≤ J)
  rw [(hasDerivAt_toricTruncated_matchExpect_J L R J h).deriv]
  exact Finset.sum_nonneg fun α _ ↦ Finset.sum_nonneg fun p _ ↦
    cov_toricTruncatedMatchObs_nonneg L R hJ0 hh _

/-- Monotonicity of `toricTruncatedMatchExpect` wrt `h ≥ 0` when `0 ≤ J` (SI Eq. S97). -/
theorem monotoneOn_toricTruncated_matchExpect_h (L R : ℕ) [NeZero L] [NeZero R] {J : ℝ}
    (hJ : 0 ≤ J) :
    MonotoneOn (fun h : ℝ ↦ toricTruncatedMatchExpect L R J h) (Set.Ici 0) := by
  have hdiff : ∀ h : ℝ, DifferentiableAt ℝ (fun h' ↦ toricTruncatedMatchExpect L R J h') h :=
    fun h ↦ (hasDerivAt_toricTruncated_matchExpect_h L R J h).differentiableAt
  refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
    (fun h _ ↦ (hdiff h).continuousAt.continuousWithinAt)
    (fun h _ ↦ (hdiff h).differentiableWithinAt) fun h hh ↦ ?_
  have hh0 : 0 ≤ h := (interior_subset hh : 0 ≤ h)
  rw [(hasDerivAt_toricTruncated_matchExpect_h L R J h).deriv]
  exact Finset.sum_nonneg fun α _ ↦ Finset.sum_nonneg fun e _ ↦
    cov_toricTruncatedMatchObs_nonneg L R hJ hh0 _

/-- Monotonicity of `toricTruncatedMatchExpect` wrt `β ≥ 0` at `J = (1/2) log cosh β`
when `0 ≤ h`. -/
theorem monotoneOn_toricTruncated_matchExpect_beta (L R : ℕ) [NeZero L] [NeZero R] {h : ℝ}
    (hh : 0 ≤ h) :
    MonotoneOn (fun β : ℝ ↦ toricTruncatedMatchExpect L R ((1 / 2 : ℝ) * Real.log (Real.cosh β)) h)
      (Set.Ici 0) := by
  intro β₁ hβ₁ β₂ hβ₂ hle
  have hJ1 : 0 ≤ (1 / 2 : ℝ) * Real.log (Real.cosh β₁) := half_log_cosh_nonneg β₁
  have hJ2 : 0 ≤ (1 / 2 : ℝ) * Real.log (Real.cosh β₂) := half_log_cosh_nonneg β₂
  have hJle : (1 / 2 : ℝ) * Real.log (Real.cosh β₁) ≤
      (1 / 2 : ℝ) * Real.log (Real.cosh β₂) := by
    refine mul_le_mul_of_nonneg_left (Real.log_le_log (Real.cosh_pos β₁) ?_) (by norm_num)
    exact Real.cosh_strictMonoOn.monotoneOn hβ₁ hβ₂ hle
  exact monotoneOn_toricTruncated_matchExpect_J L R hh hJ1 hJ2 hJle

/-- Truncated `n → ∞` Rényi AQEC relative entropy parametrized by `(J, h)`. -/
def toricTruncatedRenyiRelEntJH (L R : ℕ) [NeZero L] [NeZero R] (J h : ℝ) : ℝ :=
  (1 - (R : ℝ))⁻¹ * Real.log (toricTruncatedMatchExpect L R J h)

/-- Definitional expansion of `toricTruncatedRenyiRelEntJH`. -/
theorem toricTruncatedRenyiRelEntJH_def (L R : ℕ) [NeZero L] [NeZero R] (J h : ℝ) :
    toricTruncatedRenyiRelEntJH L R J h =
      (1 - (R : ℝ))⁻¹ * Real.log (toricTruncatedMatchExpect L R J h) := by rfl

/-- Truncated `n → ∞` Rényi AQEC relative entropy parametrized by `(J, p)`. -/
def toricTruncatedRenyiRelEnt (L R : ℕ) [NeZero L] [NeZero R] (J p : ℝ) : ℝ :=
  toricTruncatedRenyiRelEntJH L R J (toricReplicaField p)

/-- Definitional expansion of `toricTruncatedRenyiRelEnt`. -/
theorem toricTruncatedRenyiRelEnt_def (L R : ℕ) [NeZero L] [NeZero R] (J p : ℝ) :
    toricTruncatedRenyiRelEnt L R J p =
      (1 - (R : ℝ))⁻¹ *
        Real.log (ProbabilityTheory.multiBodyIsingExpect
          (toricTruncatedCoupling L R J (toricReplicaField p))
          (toricTruncatedMatchObs L R)) := by rfl

/-- Repaired SI Eq. (S98): for `2 ≤ R`, the `J`-derivative of `toricTruncatedRenyiRelEntJH` is
nonpositive whenever `0 ≤ J` and `0 ≤ h`. -/
theorem hasDerivAt_toricTruncatedRenyiRelEnt_J (L R : ℕ) [NeZero L] [NeZero R] (hR : 2 ≤ R)
    (J h : ℝ) (hJ : 0 ≤ J) (hh : 0 ≤ h) :
    ∃ d : ℝ, d ≤ 0 ∧ HasDerivAt (fun J' : ℝ ↦ toricTruncatedRenyiRelEntJH L R J' h) d J := by
  have hE := hasDerivAt_toricTruncated_matchExpect_J L R J h
  have hlog := (hE.log (toricTruncatedMatchExpect_pos L R J h).ne').const_mul (1 - (R : ℝ))⁻¹
  have hR_neg : (1 - (R : ℝ))⁻¹ < 0 := by
    rw [inv_lt_zero]
    have : (2 : ℝ) ≤ R := by exact_mod_cast hR
    linarith
  have hd_nn : 0 ≤ ∑ α : Fin R, ∑ p : ToricSite L,
      ProbabilityTheory.multiBodyIsingCov (toricTruncatedCoupling L R J h)
        (toricTruncatedMatchObs L R)
        (ProbabilityTheory.isingSpinProd
          (symmDiff (plaquetteEdgeSet α p) (plaquetteEdgeSet (α + 1) p))) :=
    Finset.sum_nonneg fun α _ ↦ Finset.sum_nonneg fun p _ ↦
      cov_toricTruncatedMatchObs_nonneg L R hJ hh _
  refine ⟨_, mul_nonpos_of_nonpos_of_nonneg hR_neg.le
    (div_nonneg hd_nn (toricTruncatedMatchExpect_pos L R J h).le), hlog⟩

/-- Repaired SI Eq. (S98): for `2 ≤ R`, the `h`-derivative of `toricTruncatedRenyiRelEntJH` is
nonpositive whenever `0 ≤ J` and `0 ≤ h`. -/
theorem hasDerivAt_toricTruncatedRenyiRelEnt_h (L R : ℕ) [NeZero L] [NeZero R] (hR : 2 ≤ R)
    (J h : ℝ) (hJ : 0 ≤ J) (hh : 0 ≤ h) :
    ∃ d : ℝ, d ≤ 0 ∧ HasDerivAt (fun h' : ℝ ↦ toricTruncatedRenyiRelEntJH L R J h') d h := by
  have hE := hasDerivAt_toricTruncated_matchExpect_h L R J h
  have hlog := (hE.log (toricTruncatedMatchExpect_pos L R J h).ne').const_mul (1 - (R : ℝ))⁻¹
  have hR_neg : (1 - (R : ℝ))⁻¹ < 0 := by
    rw [inv_lt_zero]
    have : (2 : ℝ) ≤ R := by exact_mod_cast hR
    linarith
  have hd_nn : 0 ≤ ∑ α : Fin R, ∑ e : ToricEdge L,
      ProbabilityTheory.multiBodyIsingCov (toricTruncatedCoupling L R J h)
        (toricTruncatedMatchObs L R) (ProbabilityTheory.isingSpinProd {(α, e)}) :=
    Finset.sum_nonneg fun α _ ↦ Finset.sum_nonneg fun e _ ↦
      cov_toricTruncatedMatchObs_nonneg L R hJ hh _
  refine ⟨_, mul_nonpos_of_nonpos_of_nonneg hR_neg.le
    (div_nonneg hd_nn (toricTruncatedMatchExpect_pos L R J h).le), hlog⟩

/-- Repaired SI Eq. (S98): for `2 ≤ R`, the `β`-derivative of `toricTruncatedRenyiRelEntJH` at
`J = (1 / 2) * Real.log (Real.cosh β)` is nonpositive for `0 ≤ β` and `0 ≤ h`. -/
theorem hasDerivAt_toricTruncatedRenyiRelEnt_beta (L R : ℕ) [NeZero L] [NeZero R] (hR : 2 ≤ R)
    (β h : ℝ) (hβ : 0 ≤ β) (hh : 0 ≤ h) :
    ∃ d : ℝ, d ≤ 0 ∧
      HasDerivAt (fun β' : ℝ ↦
        toricTruncatedRenyiRelEntJH L R ((1 / 2 : ℝ) * Real.log (Real.cosh β')) h) d β := by
  have hJ_der : HasDerivAt (fun β' : ℝ ↦ (1 / 2 : ℝ) * Real.log (Real.cosh β'))
      ((1 / 2 : ℝ) * Real.tanh β) β := by
    have hc := ((Real.hasDerivAt_cosh β).log (Real.cosh_pos β).ne').const_mul (1 / 2 : ℝ)
    simpa [Real.tanh_eq_sinh_div_cosh] using hc
  obtain ⟨dJ, hdJ, hSJ⟩ :=
    hasDerivAt_toricTruncatedRenyiRelEnt_J L R hR ((1 / 2 : ℝ) * Real.log (Real.cosh β)) h
      (half_log_cosh_nonneg β) hh
  have htanh : 0 ≤ (1 / 2 : ℝ) * Real.tanh β :=
    mul_nonneg (by norm_num) (tanh_nonneg_of_nonneg hβ)
  refine ⟨dJ * ((1 / 2 : ℝ) * Real.tanh β), mul_nonpos_of_nonpos_of_nonneg hdJ htanh, ?_⟩
  exact HasDerivAt.comp β
    (h₂ := fun J' : ℝ ↦ toricTruncatedRenyiRelEntJH L R J' h)
    (h := fun β' : ℝ ↦ (1 / 2 : ℝ) * Real.log (Real.cosh β')) hSJ hJ_der

/-- Repaired SI Eq. (S98): `toricTruncatedRenyiRelEntJH` is antitone in `h ≥ 0` for `2 ≤ R`
and `0 ≤ J`. -/
theorem antitoneOn_toricTruncatedRenyiRelEnt_h (L R : ℕ) [NeZero L] [NeZero R] (hR : 2 ≤ R)
    {J : ℝ} (hJ : 0 ≤ J) :
    AntitoneOn (fun h : ℝ ↦ toricTruncatedRenyiRelEntJH L R J h) (Set.Ici 0) := by
  intro h₁ hh₁ h₂ hh₂ hle
  have hR_neg : (1 - (R : ℝ))⁻¹ < 0 := by
    rw [inv_lt_zero]
    have : (2 : ℝ) ≤ R := by exact_mod_cast hR
    linarith
  have hmono := monotoneOn_toricTruncated_matchExpect_h L R hJ hh₁ hh₂ hle
  have hlog : Real.log (toricTruncatedMatchExpect L R J h₁) ≤
      Real.log (toricTruncatedMatchExpect L R J h₂) :=
    Real.log_le_log (toricTruncatedMatchExpect_pos L R J h₁) hmono
  exact mul_le_mul_of_nonpos_left hlog hR_neg.le

/-- Repaired SI Eq. (S98): `toricTruncatedRenyiRelEntJH` is antitone in `β ≥ 0` for `2 ≤ R`
and `0 ≤ h`. -/
theorem antitoneOn_toricTruncatedRenyiRelEnt_beta (L R : ℕ) [NeZero L] [NeZero R] (hR : 2 ≤ R)
    {h : ℝ} (hh : 0 ≤ h) :
    AntitoneOn (fun β : ℝ ↦
      toricTruncatedRenyiRelEntJH L R ((1 / 2 : ℝ) * Real.log (Real.cosh β)) h) (Set.Ici 0) := by
  intro β₁ hβ₁ β₂ hβ₂ hle
  have hR_neg : (1 - (R : ℝ))⁻¹ < 0 := by
    rw [inv_lt_zero]
    have : (2 : ℝ) ≤ R := by exact_mod_cast hR
    linarith
  have hmono := monotoneOn_toricTruncated_matchExpect_beta L R hh hβ₁ hβ₂ hle
  have hlog : Real.log (toricTruncatedMatchExpect L R ((1 / 2 : ℝ) * Real.log (Real.cosh β₁)) h) ≤
      Real.log (toricTruncatedMatchExpect L R ((1 / 2 : ℝ) * Real.log (Real.cosh β₂)) h) :=
    Real.log_le_log (toricTruncatedMatchExpect_pos L R _ h) hmono
  exact mul_le_mul_of_nonpos_left hlog hR_neg.le

/-- Main Text line 52 monotonicity: `toricTruncatedRenyiRelEntJH` is monotonically increasing wrt
the effective inverse temperature `1 / β` on `(0, +∞)` for `2 ≤ R` and `0 ≤ h`. -/
theorem monotoneOn_toricTruncatedRenyiRelEnt_invBeta (L R : ℕ) [NeZero L] [NeZero R] (hR : 2 ≤ R)
    {h : ℝ} (hh : 0 ≤ h) :
    MonotoneOn (fun T : ℝ ↦
      toricTruncatedRenyiRelEntJH L R ((1 / 2 : ℝ) * Real.log (Real.cosh T⁻¹)) h) (Set.Ioi 0) := by
  intro T₁ hT₁ T₂ hT₂ hle
  have hinv_le : T₂⁻¹ ≤ T₁⁻¹ := inv_anti₀ hT₁ hle
  exact antitoneOn_toricTruncatedRenyiRelEnt_beta L R hR hh
    (inv_pos.mpr hT₂).le (inv_pos.mpr hT₁).le hinv_le

/-- Effective field identity `toricReplicaField ((1 + Real.exp (2 * h))⁻¹) = h`. -/
@[simp]
theorem toricReplicaField_inv_one_add_exp (h : ℝ) :
    toricReplicaField ((1 + Real.exp (2 * h))⁻¹) = h := by
  have hp0 : 0 < (1 + Real.exp (2 * h))⁻¹ := by positivity
  have h1p : 1 - (1 + Real.exp (2 * h))⁻¹ = Real.exp (2 * h) * (1 + Real.exp (2 * h))⁻¹ := by
    have hne : 1 + Real.exp (2 * h) ≠ 0 := by positivity
    field_simp [hne]
    ring
  rw [toricReplicaField_def, h1p, mul_div_cancel_right₀ _ hp0.ne', Real.log_exp]
  ring

end Papers.arxiv_2312_16991
