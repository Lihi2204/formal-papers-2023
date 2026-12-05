module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Krishnat Masalkar, Anil Khairnar, Anita
   Lande, Lata Kadam, "On spectrum of the zero-divisor graph of matrix ring", arXiv:2312.09934,
   https://arxiv.org/abs/2312.09934. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.RingTheory.Noncommutative.ZeroDivisorGraph.UnitModular
public import PaperLib.Combinatorics.SpectralGraph.GeneralizedJoinSpectrum
public import Mathlib.Data.Fintype.Option
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

import Mathlib.Tactic

/-!
# Core Definitions for `arXiv:2312.09934`

Core matrix families, projective-line rank-one coordinates on `ℙ¹(F) × ℙ¹(F)`, equivalence-class
quotient and idempotent/nilpotent subgraphs `H, H₁, H₂, H₃, H₄`, and diagonal perturbation matrices
`T` and `D_nilp` for Masalkar–Khairnar–Lande–Kadam,
*"On spectrum of the zero-divisor graph of matrix ring"* (`arXiv:2312.09934v1`).
-/

namespace Papers.arxiv_2312_09934

public section

open PaperLib

section FieldParameter

/-- Dimension parameter `n = |F| - 1` of a finite field `F`. -/
def fieldOrderPred (F : Type*) [Fintype F] : ℕ :=
  Fintype.card F - 1

/-- Definitional unfolding of `fieldOrderPred`. -/
theorem fieldOrderPred_def (F : Type*) [Fintype F] :
    fieldOrderPred F = Fintype.card F - 1 := by
  rfl

/-- For any finite field `F`, `1 ≤ fieldOrderPred F`. -/
theorem one_le_fieldOrderPred (F : Type*) [Field F] [Fintype F] :
    1 ≤ fieldOrderPred F := by
  have h2 : 2 ≤ Fintype.card F := Fintype.one_lt_card
  simp only [fieldOrderPred]
  omega

/-- For any finite field `F`, `fieldOrderPred F + 1 = Fintype.card F`. -/
theorem fieldOrderPred_add_one (F : Type*) [Field F] [Fintype F] :
    fieldOrderPred F + 1 = Fintype.card F := by
  have h1 := one_le_fieldOrderPred F
  simp only [fieldOrderPred] at h1 ⊢
  omega

end FieldParameter

section MatrixFamilies

variable {F : Type*} [Field F]

/-- The idempotent matrix `E₀ = diag(0, 1)` in `M_2(F)`. -/
def matE0 : Matrix (Fin 2) (Fin 2) F := !![0, 0; 0, 1]

/-- The idempotent matrix `E⁰ = diag(1, 0)` in `M_2(F)`. -/
def matEUp0 : Matrix (Fin 2) (Fin 2) F := !![1, 0; 0, 0]

/-- The idempotent family `E_a = [[0, 0], [a, 1]]` for `a ∈ F`. -/
def matE (a : F) : Matrix (Fin 2) (Fin 2) F := !![0, 0; a, 1]

/-- The idempotent family `E^a = [[1, a], [0, 0]]` for `a ∈ F`. -/
def matEUp (a : F) : Matrix (Fin 2) (Fin 2) F := !![1, a; 0, 0]

/-- The idempotent family `F^a = [[0, a], [0, 1]]` for `a ∈ F`. -/
def matFUp (a : F) : Matrix (Fin 2) (Fin 2) F := !![0, a; 0, 1]

/-- The idempotent family `F_a = [[1, 0], [a, 0]]` for `a ∈ F`. -/
def matF (a : F) : Matrix (Fin 2) (Fin 2) F := !![1, 0; a, 0]

/-- The generic two-parameter idempotent family `E_{ij} = [[i, j(1-i)], [i/j, 1-i]]`. -/
def matEij (i j : F) : Matrix (Fin 2) (Fin 2) F := !![i, j * (1 - i); i / j, 1 - i]

/-- The nilpotent matrix `N = [[0, 1], [0, 0]]` in `M_2(F)`. -/
def matN : Matrix (Fin 2) (Fin 2) F := !![0, 1; 0, 0]

/-- The nilpotent matrix `M = [[0, 0], [1, 0]]` in `M_2(F)`. -/
def matM : Matrix (Fin 2) (Fin 2) F := !![0, 0; 1, 0]

/-- The nilpotent family `N_k = [[1, k], [-1/k, -1]]` for `k ∈ F`. -/
def matNk (k : F) : Matrix (Fin 2) (Fin 2) F := !![1, k; -k⁻¹, -1]

@[simp] theorem matE0_apply (r c : Fin 2) :
    (matE0 (F := F)) r c = (!![0, 0; 0, 1] : Matrix (Fin 2) (Fin 2) F) r c := by rfl

@[simp] theorem matEUp0_apply (r c : Fin 2) :
    (matEUp0 (F := F)) r c = (!![1, 0; 0, 0] : Matrix (Fin 2) (Fin 2) F) r c := by rfl

@[simp] theorem matE_apply (a : F) (r c : Fin 2) :
    (matE a) r c = (!![0, 0; a, 1] : Matrix (Fin 2) (Fin 2) F) r c := by rfl

@[simp] theorem matEUp_apply (a : F) (r c : Fin 2) :
    (matEUp a) r c = (!![1, a; 0, 0] : Matrix (Fin 2) (Fin 2) F) r c := by rfl

@[simp] theorem matFUp_apply (a : F) (r c : Fin 2) :
    (matFUp a) r c = (!![0, a; 0, 1] : Matrix (Fin 2) (Fin 2) F) r c := by rfl

@[simp] theorem matF_apply (a : F) (r c : Fin 2) :
    (matF a) r c = (!![1, 0; a, 0] : Matrix (Fin 2) (Fin 2) F) r c := by rfl

@[simp] theorem matEij_apply (i j : F) (r c : Fin 2) :
    (matEij i j) r c = (!![i, j * (1 - i); i / j, 1 - i] : Matrix (Fin 2) (Fin 2) F) r c := by rfl

@[simp] theorem matN_apply (r c : Fin 2) :
    (matN (F := F)) r c = (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) F) r c := by rfl

@[simp] theorem matM_apply (r c : Fin 2) :
    (matM (F := F)) r c = (!![0, 0; 1, 0] : Matrix (Fin 2) (Fin 2) F) r c := by rfl

@[simp] theorem matNk_apply (k : F) (r c : Fin 2) :
    (matNk k) r c = (!![1, k; -k⁻¹, -1] : Matrix (Fin 2) (Fin 2) F) r c := by rfl

theorem matE0_ne_zero : (matE0 (F := F)) ≠ 0 := by
  intro h; have h1 := congrFun (congrFun h 1) 1; simp at h1

theorem matEUp0_ne_zero : (matEUp0 (F := F)) ≠ 0 := by
  intro h; have h1 := congrFun (congrFun h 0) 0; simp at h1

theorem matE_ne_zero (a : F) : matE a ≠ 0 := by
  intro h; have h1 := congrFun (congrFun h 1) 1; simp at h1

theorem matEUp_ne_zero (a : F) : matEUp a ≠ 0 := by
  intro h; have h1 := congrFun (congrFun h 0) 0; simp at h1

theorem matFUp_ne_zero (a : F) : matFUp a ≠ 0 := by
  intro h; have h1 := congrFun (congrFun h 1) 1; simp at h1

theorem matF_ne_zero (a : F) : matF a ≠ 0 := by
  intro h; have h1 := congrFun (congrFun h 0) 0; simp at h1

theorem matEij_ne_zero (i j : F) : matEij i j ≠ 0 := by
  by_cases hi : i = 0
  · subst hi; intro h; have h1 := congrFun (congrFun h 1) 1; simp at h1
  · intro h; have h1 := congrFun (congrFun h 0) 0; simp [hi] at h1

theorem matN_ne_zero : (matN (F := F)) ≠ 0 := by
  intro h; have h1 := congrFun (congrFun h 0) 1; simp at h1

theorem matM_ne_zero : (matM (F := F)) ≠ 0 := by
  intro h; have h1 := congrFun (congrFun h 1) 0; simp at h1

theorem matNk_ne_zero (k : F) : matNk k ≠ 0 := by
  intro h; have h1 := congrFun (congrFun h 0) 0; simp at h1

theorem matE0_sq : (matE0 (F := F)) * matE0 = matE0 := by
  ext r c; fin_cases r <;> fin_cases c <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

theorem matEUp0_sq : (matEUp0 (F := F)) * matEUp0 = matEUp0 := by
  ext r c; fin_cases r <;> fin_cases c <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

theorem matE_sq (a : F) : matE a * matE a = matE a := by
  ext r c; fin_cases r <;> fin_cases c <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

theorem matEUp_sq (a : F) : matEUp a * matEUp a = matEUp a := by
  ext r c; fin_cases r <;> fin_cases c <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

theorem matFUp_sq (a : F) : matFUp a * matFUp a = matFUp a := by
  ext r c; fin_cases r <;> fin_cases c <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

theorem matF_sq (a : F) : matF a * matF a = matF a := by
  ext r c; fin_cases r <;> fin_cases c <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

theorem matEij_sq {i j : F} (hj : j ≠ 0) : matEij i j * matEij i j = matEij i j := by
  ext r c
  fin_cases r <;> fin_cases c <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp [hj] <;>
    ring

theorem matN_sq : (matN (F := F)) * matN = 0 := by
  ext r c; fin_cases r <;> fin_cases c <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

theorem matM_sq : (matM (F := F)) * matM = 0 := by
  ext r c; fin_cases r <;> fin_cases c <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

theorem matNk_sq {k : F} (hk : k ≠ 0) : matNk k * matNk k = 0 := by
  ext r c
  fin_cases r <;> fin_cases c <;> simp [Matrix.mul_apply, Fin.sum_univ_two, hk]

end MatrixFamilies

section ProjectiveCoordinates

variable {F : Type*} [Field F]

/-- Homogeneous column vector `u(p) ∈ F²` for `p ∈ ℙ¹(F) = Option F`:
`u(∞) = (0, 1)ᵀ` and `u(a) = (1, a)ᵀ`. -/
def projColVec (p : Option F) : Fin 2 → F :=
  Option.rec ![0, 1] (fun a ↦ ![1, a]) p

/-- Homogeneous dual row vector `v(q) ∈ F²` for `q ∈ ℙ¹(F) = Option F`:
`v(∞) = (1, 0)ᵀ` and `v(b) = (-b, 1)ᵀ`. -/
def projRowVec (q : Option F) : Fin 2 → F :=
  Option.rec ![1, 0] (fun b ↦ ![-b, 1]) q

/-- Rank-one matrix `X_{p,q} = u(p) v(q)ᵀ` indexed by `(p, q) ∈ ℙ¹(F) × ℙ¹(F)`. -/
def rankOneMat (p q : Option F) : Matrix (Fin 2) (Fin 2) F :=
  Matrix.vecMulVec (projColVec p) (projRowVec q)

@[simp] theorem projColVec_none : projColVec (none : Option F) = ![0, 1] := by rfl

@[simp] theorem projColVec_some (a : F) : projColVec (some a) = ![1, a] := by rfl

@[simp] theorem projRowVec_none : projRowVec (none : Option F) = ![1, 0] := by rfl

@[simp] theorem projRowVec_some (b : F) : projRowVec (some b) = ![-b, 1] := by rfl

@[simp] theorem rankOneMat_apply (p q : Option F) (r c : Fin 2) :
    rankOneMat p q r c = projColVec p r * projRowVec q c := by
  rfl

/-- Every projective rank-one matrix `rankOneMat p q` is nonzero. -/
theorem rankOneMat_ne_zero (p q : Option F) : rankOneMat p q ≠ 0 := by
  cases p <;> cases q <;> intro h
  · have h1 := congrFun (congrFun h 1) 0; simp at h1
  · have h1 := congrFun (congrFun h 1) 1; simp at h1
  · have h1 := congrFun (congrFun h 0) 0; simp at h1
  · have h1 := congrFun (congrFun h 0) 1; simp at h1

/-- Every projective rank-one matrix `rankOneMat p q` has determinant `0`. -/
theorem rankOneMat_det (p q : Option F) : (rankOneMat p q).det = 0 := by
  rw [Matrix.det_fin_two]
  simp only [rankOneMat_apply]
  ring

/-- Every projective rank-one matrix lies in `Z₂*(M_2(F))`. -/
theorem rankOneMat_mem_twoSidedNonZeroZeroDivisors (p q : Option F) :
    rankOneMat p q ∈ Ring.nonZeroTwoSidedZeroDivisors (Matrix (Fin 2) (Fin 2) F) :=
  Matrix.mem_nonZeroTwoSidedZeroDivisors_iff.mpr ⟨rankOneMat_ne_zero p q, rankOneMat_det p q⟩

/-- Incidence pairing on `ℙ¹(F)`: `v(q) · u(p) = 0 ↔ p = q`. -/
theorem projRowVec_dotProduct_projColVec_eq_zero_iff (p q : Option F) :
    projRowVec q ⬝ᵥ projColVec p = 0 ↔ p = q := by
  cases p <;> cases q
  · simp [dotProduct, Fin.sum_univ_two]
  · simp [dotProduct, Fin.sum_univ_two]
  · simp [dotProduct, Fin.sum_univ_two]
  · simp [dotProduct, Fin.sum_univ_two, neg_add_eq_zero, eq_comm]

/-- Rank-one multiplication rule `X_{p₁, q₁} X_{p₂, q₂} = (v(q₁) · u(p₂)) X_{p₁, q₂}`. -/
theorem rankOneMat_mul_rankOneMat (p₁ q₁ p₂ q₂ : Option F) :
    rankOneMat p₁ q₁ * rankOneMat p₂ q₂ =
      (projRowVec q₁ ⬝ᵥ projColVec p₂) • rankOneMat p₁ q₂ := by
  ext r c
  simp only [Matrix.mul_apply, rankOneMat_apply, Matrix.smul_apply, smul_eq_mul, dotProduct,
    Fin.sum_univ_two]
  ring

/-- Annihilation characterization `X_{p₁, q₁} X_{p₂, q₂} = 0 ↔ p₂ = q₁`. -/
theorem rankOneMat_mul_eq_zero_iff (p₁ q₁ p₂ q₂ : Option F) :
    rankOneMat p₁ q₁ * rankOneMat p₂ q₂ = 0 ↔ p₂ = q₁ := by
  rw [rankOneMat_mul_rankOneMat, smul_eq_zero,
    or_iff_left (rankOneMat_ne_zero p₁ q₂), projRowVec_dotProduct_projColVec_eq_zero_iff]

/-- Nilpotence characterization `X_{p, q}² = 0 ↔ p = q`. -/
theorem rankOneMat_sq_eq_zero_iff (p q : Option F) :
    rankOneMat p q * rankOneMat p q = 0 ↔ p = q :=
  rankOneMat_mul_eq_zero_iff p q p q

theorem rankOneMat_none_none : rankOneMat (none : Option F) none = matM := by
  ext r c; fin_cases r <;> fin_cases c <;> simp

theorem rankOneMat_some_zero_some_zero : rankOneMat (some (0 : F)) (some 0) = matN := by
  ext r c; fin_cases r <;> fin_cases c <;> simp

theorem rankOneMat_none_some_zero : rankOneMat (none : Option F) (some 0) = matE0 := by
  ext r c; fin_cases r <;> fin_cases c <;> simp

theorem rankOneMat_some_zero_none : rankOneMat (some (0 : F)) none = matEUp0 := by
  ext r c; fin_cases r <;> fin_cases c <;> simp

theorem rankOneMat_none_some (a : F) : rankOneMat (none : Option F) (some (-a)) = matE a := by
  ext r c; fin_cases r <;> fin_cases c <;> simp

theorem rankOneMat_some_zero_some {a : F} (ha : a ≠ 0) :
    rankOneMat (some (0 : F)) (some (-a⁻¹)) = a⁻¹ • matEUp a := by
  ext r c; fin_cases r <;> fin_cases c <;> simp [ha]

theorem rankOneMat_some_none (a : F) : rankOneMat (some a) (none : Option F) = matF a := by
  ext r c; fin_cases r <;> fin_cases c <;> simp

theorem rankOneMat_some_some_zero {a : F} (ha : a ≠ 0) :
    rankOneMat (some a⁻¹) (some (0 : F)) = a⁻¹ • matFUp a := by
  ext r c; fin_cases r <;> fin_cases c <;> simp [ha]

theorem rankOneMat_some_self_of_ne_zero {k : F} (hk : k ≠ 0) :
    rankOneMat (some (-k⁻¹)) (some (-k⁻¹)) = k⁻¹ • matNk k := by
  ext r c
  fin_cases r <;> fin_cases c <;> simp [hk]

theorem rankOneMat_some_some_of_ne {x y : F} (hx : x ≠ 0) (hxy : x ≠ y) :
    rankOneMat (some x) (some y) = (x - y) • matEij (-y / (x - y)) x⁻¹ := by
  have hxy' : x - y ≠ 0 := sub_ne_zero.mpr hxy
  ext r c
  fin_cases r <;> fin_cases c <;> simp <;> field_simp [hx, hxy'] <;> ring

end ProjectiveCoordinates

section GraphsAndMatrices

/-- The projective-line zero-divisor graph on `ℙ¹(F) × ℙ¹(F)`: distinct pairs `(p₁, q₁) ≠ (p₂, q₂)`
are adjacent iff `p₁ = q₂ ∨ q₁ = p₂`. -/
def projLineGraph (F : Type*) : SimpleGraph (Option F × Option F) where
  Adj x y := x ≠ y ∧ (x.1 = y.2 ∨ x.2 = y.1)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, (h.2.imp Eq.symm Eq.symm).symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

@[simp] theorem projLineGraph_adj {F : Type*} (x y : Option F × Option F) :
    (projLineGraph F).Adj x y ↔ x ≠ y ∧ (x.1 = y.2 ∨ x.2 = y.1) := by
  rfl

instance instDecidableRelProjLineGraphAdj {F : Type*} [DecidableEq F] :
    DecidableRel (projLineGraph F).Adj :=
  fun x y ↦ inferInstanceAs (Decidable (x ≠ y ∧ (x.1 = y.2 ∨ x.2 = y.1)))

/-- Predicate characterizing idempotent (`A² = A`) or nilpotent (`A² = 0`) matrices. -/
def IsIdemOrNilp {F : Type*} [Field F] (A : Matrix (Fin 2) (Fin 2) F) : Prop :=
  A * A = A ∨ A * A = 0

/-- Vertex subtype of idempotent and nilpotent elements in `Z₂*(M_2(F))`. -/
abbrev IdemNilpZeroDivisor (F : Type*) [Field F] : Type _ :=
  {A : Ring.nonZeroTwoSidedZeroDivisors (Matrix (Fin 2) (Fin 2) F) // IsIdemOrNilp A.1}

/-- The graph `H` of Section 2: induced subgraph of `Γ(M_2(F))` on all nonzero idempotent and
nilpotent elements of `M_2(F)`. -/
def idemNilpGraph (F : Type*) [Field F] : SimpleGraph (IdemNilpZeroDivisor F) :=
  (SimpleGraph.twoSidedZeroDivisorGraph (Matrix (Fin 2) (Fin 2) F)).induce {A | IsIdemOrNilp A.1}

/-- The modular quotient graph `H` of Section 3: quotient of `Γ(M_2(F))` modulo two-sided unit
equivalence `~`. -/
def classQuotientGraph (F : Type*) [Field F] :
    SimpleGraph (Quotient (Ring.twoSidedZeroDivisorSetoid (Matrix (Fin 2) (Fin 2) F))) :=
  (SimpleGraph.twoSidedZeroDivisorGraph (Matrix (Fin 2) (Fin 2) F)).modularQuotient
    (SimpleGraph.twoSidedZeroDivisorFiber (Matrix (Fin 2) (Fin 2) F))

/-- The four-vertex set `S₀ = {M, N, E₀, E⁰}` in `ℙ¹(F) × ℙ¹(F)`. -/
def isS0Vertex {F : Type*} [Zero F] (x : Option F × Option F) : Prop :=
  (x.1 = none ∨ x.1 = some 0) ∧ (x.2 = none ∨ x.2 = some 0)

/-- The five-vertex fiber `S_j` associated to `a = a_j ∈ F \ {0}` in `ℙ¹(F) × ℙ¹(F)`:
`(none, some a⁻¹)` (`E_{-1/a}`), `(some 0, some a⁻¹)` (`E^{-a}`), `(some a⁻¹, none)` (`F_{1/a}`),
`(some a⁻¹, some 0)` (`F^a`), and the repaired nilpotent `(some a⁻¹, some a⁻¹)` (`N_{-a}`,
replacing the paper's misprinted `N_a` at line 230). -/
def isSjVertex {F : Type*} [Field F] (a : F) (x : Option F × Option F) : Prop :=
  x = (none, some a⁻¹) ∨ x = (some 0, some a⁻¹) ∨ x = (some a⁻¹, none) ∨
    x = (some a⁻¹, some 0) ∨ x = (some a⁻¹, some a⁻¹)

/-- The `(n - 1)`-vertex fiber `T_j` associated to `a = a_j ∈ F \ {0}` in `ℙ¹(F) × ℙ¹(F)`. -/
def isTjVertex {F : Type*} [Field F] (a : F) (x : Option F × Option F) : Prop :=
  ∃ b : F, b ≠ 0 ∧ b ≠ a ∧ x = (some a⁻¹, some b⁻¹)

/-- Vertex predicate for `H₁ = ⋃_{j=1}^n (S_j \ {N_{-a_j}})` (`4n` vertices). -/
def isH1Vertex {F : Type*} [Field F] (x : Option F × Option F) : Prop :=
  (x.1 = none ∧ ∃ b : F, b ≠ 0 ∧ x.2 = some b) ∨
  (x.1 = some 0 ∧ ∃ b : F, b ≠ 0 ∧ x.2 = some b) ∨
  (x.2 = none ∧ ∃ a : F, a ≠ 0 ∧ x.1 = some a) ∨
  (x.2 = some 0 ∧ ∃ a : F, a ≠ 0 ∧ x.1 = some a)

/-- Vertex predicate for `H₂ = ⋃_{j=0}^n S_j \ {N_{-a_j}}` (`4n + 4` vertices). -/
def isH2Vertex {F : Type*} [Field F] (x : Option F × Option F) : Prop :=
  isS0Vertex x ∨ isH1Vertex x

/-- Vertex predicate for `H₃ = ⋃_{j=0}^n S_j` (`5n + 4` vertices). -/
def isH3Vertex {F : Type*} [Zero F] (x : Option F × Option F) : Prop :=
  x.1 = none ∨ x.1 = some 0 ∨ x.2 = none ∨ x.2 = some 0 ∨ x.1 = x.2

/-- Vertex predicate for `H₄ = ⋃_{j=1}^n T_j` (`n(n - 1)` vertices). -/
def isH4Vertex {F : Type*} [Zero F] (x : Option F × Option F) : Prop :=
  ¬ isH3Vertex x

/-- Induced subgraph `H₁` of `projLineGraph F`. -/
def subgraphH1 (F : Type*) [Field F] :
    SimpleGraph {x : Option F × Option F // isH1Vertex x} :=
  (projLineGraph F).induce {x | isH1Vertex x}

/-- Induced subgraph `H₂` of `projLineGraph F`. -/
def subgraphH2 (F : Type*) [Field F] :
    SimpleGraph {x : Option F × Option F // isH2Vertex x} :=
  (projLineGraph F).induce {x | isH2Vertex x}

/-- Induced subgraph `H₃` of `projLineGraph F`. -/
def subgraphH3 (F : Type*) [Zero F] :
    SimpleGraph {x : Option F × Option F // isH3Vertex x} :=
  (projLineGraph F).induce {x | isH3Vertex x}

/-- Induced subgraph `H₄` of `projLineGraph F`. -/
def subgraphH4 (F : Type*) [Zero F] :
    SimpleGraph {x : Option F × Option F // isH4Vertex x} :=
  (projLineGraph F).induce {x | isH4Vertex x}

theorem isIdemOrNilp_iff {F : Type*} [Field F] (A : Matrix (Fin 2) (Fin 2) F) :
    IsIdemOrNilp A ↔ A * A = A ∨ A * A = 0 :=
  Iff.rfl

theorem idemNilpGraph_def (F : Type*) [Field F] :
    idemNilpGraph F =
      (SimpleGraph.twoSidedZeroDivisorGraph (Matrix (Fin 2) (Fin 2) F)).induce
        {A | IsIdemOrNilp A.1} := by
  rfl

@[simp] theorem idemNilpGraph_adj {F : Type*} [Field F] (u v : IdemNilpZeroDivisor F) :
    (idemNilpGraph F).Adj u v ↔
      (SimpleGraph.twoSidedZeroDivisorGraph (Matrix (Fin 2) (Fin 2) F)).Adj u.1 v.1 := by
  rfl

theorem classQuotientGraph_def (F : Type*) [Field F] :
    classQuotientGraph F =
      (SimpleGraph.twoSidedZeroDivisorGraph (Matrix (Fin 2) (Fin 2) F)).modularQuotient
        (SimpleGraph.twoSidedZeroDivisorFiber (Matrix (Fin 2) (Fin 2) F)) := by
  rfl

theorem classQuotientGraph_adj {F : Type*} [Field F]
    (c₁ c₂ : Quotient (Ring.twoSidedZeroDivisorSetoid (Matrix (Fin 2) (Fin 2) F))) :
    (classQuotientGraph F).Adj c₁ c₂ ↔
      c₁ ≠ c₂ ∧
        ∃ u ∈ SimpleGraph.twoSidedZeroDivisorFiber (Matrix (Fin 2) (Fin 2) F) c₁,
        ∃ v ∈ SimpleGraph.twoSidedZeroDivisorFiber (Matrix (Fin 2) (Fin 2) F) c₂,
          (SimpleGraph.twoSidedZeroDivisorGraph (Matrix (Fin 2) (Fin 2) F)).Adj u v := by
  rw [classQuotientGraph_def, SimpleGraph.modularQuotient_adj]

@[simp] theorem isS0Vertex_iff {F : Type*} [Zero F] (x : Option F × Option F) :
    isS0Vertex x ↔ (x.1 = none ∨ x.1 = some 0) ∧ (x.2 = none ∨ x.2 = some 0) :=
  Iff.rfl

@[simp] theorem isSjVertex_iff {F : Type*} [Field F] (a : F) (x : Option F × Option F) :
    isSjVertex a x ↔
      x = (none, some a⁻¹) ∨ x = (some 0, some a⁻¹) ∨ x = (some a⁻¹, none) ∨
        x = (some a⁻¹, some 0) ∨ x = (some a⁻¹, some a⁻¹) :=
  Iff.rfl

@[simp] theorem isTjVertex_iff {F : Type*} [Field F] (a : F) (x : Option F × Option F) :
    isTjVertex a x ↔ ∃ b : F, b ≠ 0 ∧ b ≠ a ∧ x = (some a⁻¹, some b⁻¹) :=
  Iff.rfl

@[simp] theorem isH1Vertex_iff {F : Type*} [Field F] (x : Option F × Option F) :
    isH1Vertex x ↔
      (x.1 = none ∧ ∃ b : F, b ≠ 0 ∧ x.2 = some b) ∨
      (x.1 = some 0 ∧ ∃ b : F, b ≠ 0 ∧ x.2 = some b) ∨
      (x.2 = none ∧ ∃ a : F, a ≠ 0 ∧ x.1 = some a) ∨
      (x.2 = some 0 ∧ ∃ a : F, a ≠ 0 ∧ x.1 = some a) :=
  Iff.rfl

@[simp] theorem isH2Vertex_iff {F : Type*} [Field F] (x : Option F × Option F) :
    isH2Vertex x ↔ isS0Vertex x ∨ isH1Vertex x :=
  Iff.rfl

@[simp] theorem isH3Vertex_iff {F : Type*} [Zero F] (x : Option F × Option F) :
    isH3Vertex x ↔
      x.1 = none ∨ x.1 = some 0 ∨ x.2 = none ∨ x.2 = some 0 ∨ x.1 = x.2 :=
  Iff.rfl

@[simp] theorem isH4Vertex_iff {F : Type*} [Zero F] (x : Option F × Option F) :
    isH4Vertex x ↔ ¬ isH3Vertex x :=
  Iff.rfl

@[simp] theorem subgraphH1_adj {F : Type*} [Field F]
    (u v : {x // isH1Vertex x}) :
    (subgraphH1 F).Adj u v ↔ (projLineGraph F).Adj u.1 v.1 :=
  Iff.rfl

@[simp] theorem subgraphH2_adj {F : Type*} [Field F]
    (u v : {x // isH2Vertex x}) :
    (subgraphH2 F).Adj u v ↔ (projLineGraph F).Adj u.1 v.1 :=
  Iff.rfl

@[simp] theorem subgraphH3_adj {F : Type*} [Zero F]
    (u v : {x // isH3Vertex x}) :
    (subgraphH3 F).Adj u v ↔ (projLineGraph F).Adj u.1 v.1 :=
  Iff.rfl

@[simp] theorem subgraphH4_adj {F : Type*} [Zero F]
    (u v : {x // isH4Vertex x}) :
    (subgraphH4 F).Adj u v ↔ (projLineGraph F).Adj u.1 v.1 :=
  Iff.rfl

instance instDecidableRelSubgraphH1Adj {F : Type*} [Field F] [DecidableEq F] :
    DecidableRel (subgraphH1 F).Adj :=
  fun u v ↦ decidable_of_iff' ((projLineGraph F).Adj u.1 v.1) (subgraphH1_adj u v)

instance instDecidableRelSubgraphH2Adj {F : Type*} [Field F] [DecidableEq F] :
    DecidableRel (subgraphH2 F).Adj :=
  fun u v ↦ decidable_of_iff' ((projLineGraph F).Adj u.1 v.1) (subgraphH2_adj u v)

instance instDecidableRelSubgraphH3Adj {F : Type*} [Zero F] [DecidableEq F] :
    DecidableRel (subgraphH3 F).Adj :=
  fun u v ↦ decidable_of_iff' ((projLineGraph F).Adj u.1 v.1) (subgraphH3_adj u v)

instance instDecidableRelSubgraphH4Adj {F : Type*} [Zero F] [DecidableEq F] :
    DecidableRel (subgraphH4 F).Adj :=
  fun u v ↦ decidable_of_iff' ((projLineGraph F).Adj u.1 v.1) (subgraphH4_adj u v)

/-- Rank-one matrices corresponding to the five projective coordinates of `S_j` (`a ≠ 0`):
`E_{-1/a}`, `E^{-a}`, `F_{1/a}`, `F^a`, and the repaired nilpotent `N_{-a}`. -/
theorem rankOneMat_of_isSjVertex {F : Type*} [Field F] {a : F} (ha : a ≠ 0)
    {x : Option F × Option F} (hx : isSjVertex a x) :
    rankOneMat x.1 x.2 = matE (-a⁻¹) ∨
      rankOneMat x.1 x.2 = (-a⁻¹) • matEUp (-a) ∨
      rankOneMat x.1 x.2 = matF a⁻¹ ∨
      rankOneMat x.1 x.2 = a⁻¹ • matFUp a ∨
      rankOneMat x.1 x.2 = (-a)⁻¹ • matNk (-a) := by
  rcases hx with rfl | rfl | rfl | rfl | rfl
  · exact Or.inl (by simpa using rankOneMat_none_some (-a⁻¹))
  · exact Or.inr (Or.inl (by simpa using rankOneMat_some_zero_some (neg_ne_zero.mpr ha)))
  · exact Or.inr (Or.inr (Or.inl (rankOneMat_some_none a⁻¹)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (rankOneMat_some_some_zero ha))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (by
      simpa using rankOneMat_some_self_of_ne_zero (neg_ne_zero.mpr ha)))))

/-- Rank-one matrix formula for any coordinate `(some a⁻¹, some b⁻¹)` in `T_j`. -/
theorem rankOneMat_of_isTjVertex {F : Type*} [Field F] {a : F} (ha : a ≠ 0)
    {x : Option F × Option F} (hx : isTjVertex a x) :
    ∃ b : F, b ≠ 0 ∧ b ≠ a ∧
      rankOneMat x.1 x.2 = (a⁻¹ - b⁻¹) • matEij (a / (a - b)) a := by
  rcases hx with ⟨b, hb0, hba, rfl⟩
  have hne : a⁻¹ ≠ b⁻¹ := fun h ↦ hba (inv_inj.mp h).symm
  have hsub : a - b ≠ 0 := sub_ne_zero.mpr hba.symm
  have hsub_inv : a⁻¹ - b⁻¹ ≠ 0 := sub_ne_zero.mpr hne
  refine ⟨b, hb0, hba, ?_⟩
  rw [rankOneMat_some_some_of_ne (inv_ne_zero ha) hne, inv_inv]
  congr 2
  field_simp [ha, hb0, hsub, hsub_inv]
  ring

/-- Partition of `H₁`: `isH1Vertex x` holds iff `x` belongs to `S_j \ {N_{-a_j}}` for some
`a ≠ 0`. -/
theorem isH1Vertex_iff_exists_isSjVertex {F : Type*} [Field F] (x : Option F × Option F) :
    isH1Vertex x ↔ ∃ a : F, a ≠ 0 ∧ isSjVertex a x ∧ x.1 ≠ x.2 := by
  rw [isH1Vertex_iff]
  constructor
  · rintro (⟨h1, b, hb, h2⟩ | ⟨h1, b, hb, h2⟩ | ⟨h2, a, ha, h1⟩ | ⟨h2, a, ha, h1⟩)
    · refine ⟨b⁻¹, inv_ne_zero hb, Or.inl ?_, ?_⟩
      · ext <;> simp [h1, h2]
      · simp [h1, h2]
    · refine ⟨b⁻¹, inv_ne_zero hb, Or.inr (Or.inl ?_), ?_⟩
      · ext <;> simp [h1, h2]
      · simp [h1, h2, hb.symm]
    · refine ⟨a⁻¹, inv_ne_zero ha, Or.inr (Or.inr (Or.inl ?_)), ?_⟩
      · ext <;> simp [h1, h2]
      · simp [h1, h2]
    · refine ⟨a⁻¹, inv_ne_zero ha, Or.inr (Or.inr (Or.inr (Or.inl ?_))), ?_⟩
      · ext <;> simp [h1, h2]
      · simp [h1, h2, ha]
  · rintro ⟨a, ha, hsj, hne⟩
    rcases hsj with rfl | rfl | rfl | rfl | rfl
    · exact Or.inl ⟨rfl, a⁻¹, inv_ne_zero ha, rfl⟩
    · exact Or.inr (Or.inl ⟨rfl, a⁻¹, inv_ne_zero ha, rfl⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨rfl, a⁻¹, inv_ne_zero ha, rfl⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨rfl, a⁻¹, inv_ne_zero ha, rfl⟩))
    · exact False.elim (hne rfl)

/-- Partition of `H₂`: `isH2Vertex x` holds iff `x ∈ S₀` or `x ∈ S_j \ {N_{-a_j}}` for some
`a ≠ 0`. -/
theorem isH2Vertex_iff_isS0_or_isSj_ne {F : Type*} [Field F] (x : Option F × Option F) :
    isH2Vertex x ↔ isS0Vertex x ∨ ∃ a : F, a ≠ 0 ∧ isSjVertex a x ∧ x.1 ≠ x.2 := by
  rw [isH2Vertex_iff, isH1Vertex_iff_exists_isSjVertex]

/-- Partition of `H₃ = ⋃_{j=0}^n S_j`: `isH3Vertex x` holds iff `x ∈ S₀` or `x ∈ S_j` for some
`a ≠ 0`. -/
theorem isH3Vertex_iff_isS0_or_isSj {F : Type*} [Field F] (x : Option F × Option F) :
    isH3Vertex x ↔ isS0Vertex x ∨ ∃ a : F, a ≠ 0 ∧ isSjVertex a x := by
  rw [isH3Vertex_iff, isS0Vertex_iff]
  constructor
  · rintro hx
    rcases x with ⟨p, q⟩
    rcases p with _ | u <;> rcases q with _ | v
    · exact Or.inl ⟨Or.inl rfl, Or.inl rfl⟩
    · by_cases hv : v = 0
      · subst hv; exact Or.inl ⟨Or.inl rfl, Or.inr rfl⟩
      · exact Or.inr ⟨v⁻¹, inv_ne_zero hv, Or.inl (by simp)⟩
    · by_cases hu : u = 0
      · subst hu; exact Or.inl ⟨Or.inr rfl, Or.inl rfl⟩
      · exact Or.inr ⟨u⁻¹, inv_ne_zero hu, Or.inr (Or.inr (Or.inl (by simp)))⟩
    · by_cases hu : u = 0
      · subst hu
        by_cases hv : v = 0
        · subst hv; exact Or.inl ⟨Or.inr rfl, Or.inr rfl⟩
        · exact Or.inr ⟨v⁻¹, inv_ne_zero hv, Or.inr (Or.inl (by simp))⟩
      · by_cases hv : v = 0
        · subst hv; exact Or.inr ⟨u⁻¹, inv_ne_zero hu, Or.inr (Or.inr (Or.inr (Or.inl (by simp))))⟩
        · rcases hx with h | h | h | h | h
          · cases h
          · exact False.elim (hu (Option.some.inj h))
          · cases h
          · exact False.elim (hv (Option.some.inj h))
          · obtain rfl := Option.some.inj h
            exact Or.inr ⟨u⁻¹, inv_ne_zero hu, Or.inr (Or.inr (Or.inr (Or.inr (by simp))))⟩
  · rintro (⟨hp, hq⟩ | ⟨a, -, hsj⟩)
    · rcases hp with hp | hp
      · exact Or.inl hp
      · exact Or.inr (Or.inl hp)
    · rcases hsj with rfl | rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))

/-- Partition of `H₄ = ⋃_{j=1}^n T_j`: `isH4Vertex x` holds iff `x ∈ T_j` for some `a ≠ 0`. -/
theorem isH4Vertex_iff_exists_isTjVertex {F : Type*} [Field F] (x : Option F × Option F) :
    isH4Vertex x ↔ ∃ a : F, a ≠ 0 ∧ isTjVertex a x := by
  rw [isH4Vertex_iff, isH3Vertex_iff]
  constructor
  · intro hx
    rcases x with ⟨p, q⟩
    rcases p with _ | u
    · exact False.elim (hx (Or.inl rfl))
    · rcases q with _ | v
      · exact False.elim (hx (Or.inr (Or.inr (Or.inl rfl))))
      · have hu : u ≠ 0 := fun h ↦ hx (Or.inr (Or.inl (congrArg some h)))
        have hv : v ≠ 0 := fun h ↦ hx (Or.inr (Or.inr (Or.inr (Or.inl (congrArg some h)))))
        have huv : u ≠ v := fun h ↦ hx (Or.inr (Or.inr (Or.inr (Or.inr (congrArg some h)))))
        exact ⟨u⁻¹, inv_ne_zero hu, v⁻¹, inv_ne_zero hv, fun h ↦ huv (inv_inj.mp h).symm,
          by simp⟩
  · rintro ⟨a, ha, b, hb, hab, rfl⟩ (h | h | h | h | h)
    · cases h
    · exact ha (inv_eq_zero.mp (Option.some.inj h))
    · cases h
    · exact hb (inv_eq_zero.mp (Option.some.inj h))
    · exact hab (inv_inj.mp (Option.some.inj h)).symm

/-- The paper's diagonal matrix `T = diag(0_4, Y, ..., Y)` having `1` on the `n` nonzero-parameter
nilpotent classes `(some a, some a)` (`a ≠ 0`) and `0` elsewhere. -/
noncomputable def diagT (F : Type*) [Zero F] [DecidableEq F] :
    Matrix (Option F × Option F) (Option F × Option F) ℝ :=
  Matrix.diagonal fun x ↦ if x.1 ≠ none ∧ x.1 ≠ some 0 ∧ x.1 = x.2 then (1 : ℝ) else 0

/-- The complete nilpotent-class indicator matrix `D_nilp = diag(1_{x₁ = x₂})` having `1` on all
`n + 2` nilpotent classes (`M`, `N`, and `N_{-a_j}` for `a_j ≠ 0`) and `0` on the
`(n + 2)(n + 1)` idempotent classes. -/
noncomputable def diagNilp (F : Type*) [DecidableEq F] :
    Matrix (Option F × Option F) (Option F × Option F) ℝ :=
  Matrix.diagonal fun x ↦ if x.1 = x.2 then (1 : ℝ) else 0

@[simp] theorem diagT_apply {F : Type*} [Zero F] [DecidableEq F] (x y : Option F × Option F) :
    diagT F x y =
      if x = y then (if x.1 ≠ none ∧ x.1 ≠ some 0 ∧ x.1 = x.2 then (1 : ℝ) else 0) else 0 := by
  simp [diagT, Matrix.diagonal_apply]

@[simp] theorem diagNilp_apply {F : Type*} [DecidableEq F] (x y : Option F × Option F) :
    diagNilp F x y = if x = y then (if x.1 = x.2 then (1 : ℝ) else 0) else 0 := by
  simp [diagNilp, Matrix.diagonal_apply]

end GraphsAndMatrices

end

end Papers.arxiv_2312_09934
