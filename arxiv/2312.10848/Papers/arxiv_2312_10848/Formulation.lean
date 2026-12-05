module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yaru Qian, Qingna Li, Alain Zemkoho,
   "Global relaxation-based LP-Newton method for multiple hyperparameter selection in support
   vector classification with feature selection", arXiv:2312.10848,
   https://arxiv.org/abs/2312.10848. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Complementarity.MPEC
public import Papers.arxiv_2312_10848.BilevelSVC

import Mathlib.Analysis.Calculus.FDeriv.Linear

/-!
# Matrix and Compact MPEC Reformulation

Formalization of the matrix MPEC reformulation `(MPEC)` and compact affine MPEC `(compact)`
at the end of Section 1 of Qian, Li, and Zemkoho (`arXiv:2312.10848`) under standard Lean axioms:

1. **Structured variable and constraint index spaces**: `MPECVarIdx`, `MPECIneqIdx`,
   `MPECCompIdx`, dimensions `nBar`, `mBar`, `qBar`, cardinality identities, and the coordinate
   vector space `MPECVar K n m1 m2` equipped with the `ℓ^∞` norm and equivalence
   `mpec1PointEquiv : MPEC1Point K n m1 m2 ≃ MPECVar K n m1 m2`.
2. **Fold and block matrices**: `SVCProblem.matAFold`, `SVCProblem.matBFold`,
   `SVCProblem.matA`, `SVCProblem.matB`, `matEK`, and exact `mulVec` identities connecting
   `wHat`, `ABᵀ`, and `BBᵀ`.
3. **Compact affine MPEC data and canonical carrier**: `compactVecM`, `compactVecA`,
   `SVCProblem.compactVecB`, `compactMatQ`, `SVCProblem.compactMatP`, `compactMatR`,
   `SVCProblem.toCompactMPEC : Optimization.MPEC ...`, affine difference identities, and Fréchet
   derivative formulas.
4. **Equivalence `(MPEC1) ↔ (MPEC) ↔ (compact)`**: exact feasibility and global optimality
   equivalences linking `SVCProblem.IsMPEC1Feasible` / `IsMPEC1Opt`, matrix `(MPEC)` feasibility
   `SVCProblem.IsMPECMatrixFeasible`, and `Optimization.MPEC.IsFeasible` on `P.toCompactMPEC`.
-/

@[expose] public section

namespace Papers.arxiv_2312_10848

open Optimization Matrix
open scoped BigOperators

/-! ### 1. Dimensions, Index Types, and Variable Equivalence -/

section Indexing

/-- Hyperparameter dimension `n̄ = 1 + n`. -/
def nBar (n : ℕ) : ℕ := 1 + n

/-- Complementarity constraint dimension `m̄ = 2 * K * (m₁ + m₂ + n)`. -/
def mBar (K n m1 m2 : ℕ) : ℕ := 2 * K * (m1 + m2 + n)

/-- KKT system dimension `q̄ = 3 * n̄ + 5 * m̄`. -/
def qBar (K n m1 m2 : ℕ) : ℕ := 3 * nBar n + 5 * mBar K n m1 m2

/-- Structured coordinate index for `(C, w̄, ζ, z, α, ξ, β, γ)` in `ℝ^{n̄ + m̄}`. -/
inductive MPECVarIdx (K n m1 m2 : ℕ) : Type
  | C : MPECVarIdx K n m1 m2
  | wbar : Fin n → MPECVarIdx K n m1 m2
  | zeta : Fin K → Fin m1 → MPECVarIdx K n m1 m2
  | z : Fin K → Fin m1 → MPECVarIdx K n m1 m2
  | alpha : Fin K → Fin m2 → MPECVarIdx K n m1 m2
  | xi : Fin K → Fin m2 → MPECVarIdx K n m1 m2
  | beta : Fin K → Fin n → MPECVarIdx K n m1 m2
  | gamma : Fin K → Fin n → MPECVarIdx K n m1 m2
  deriving DecidableEq

/-- Sum-type representation of `MPECVarIdx` for automatic `Fintype` and cardinality proofs. -/
def mpecVarIdxEquivSum (K n m1 m2 : ℕ) :
    MPECVarIdx K n m1 m2 ≃
      Unit ⊕ Fin n ⊕ (Fin K × Fin m1) ⊕ (Fin K × Fin m1) ⊕
        (Fin K × Fin m2) ⊕ (Fin K × Fin m2) ⊕ (Fin K × Fin n) ⊕ (Fin K × Fin n) where
  toFun
    | .C => .inl ()
    | .wbar j => .inr (.inl j)
    | .zeta t i => .inr (.inr (.inl (t, i)))
    | .z t i => .inr (.inr (.inr (.inl (t, i))))
    | .alpha t i => .inr (.inr (.inr (.inr (.inl (t, i)))))
    | .xi t i => .inr (.inr (.inr (.inr (.inr (.inl (t, i))))))
    | .beta t j => .inr (.inr (.inr (.inr (.inr (.inr (.inl (t, j)))))))
    | .gamma t j => .inr (.inr (.inr (.inr (.inr (.inr (.inr (t, j)))))))
  invFun
    | .inl () => .C
    | .inr (.inl j) => .wbar j
    | .inr (.inr (.inl p)) => .zeta p.1 p.2
    | .inr (.inr (.inr (.inl p))) => .z p.1 p.2
    | .inr (.inr (.inr (.inr (.inl p)))) => .alpha p.1 p.2
    | .inr (.inr (.inr (.inr (.inr (.inl p))))) => .xi p.1 p.2
    | .inr (.inr (.inr (.inr (.inr (.inr (.inl p)))))) => .beta p.1 p.2
    | .inr (.inr (.inr (.inr (.inr (.inr (.inr p)))))) => .gamma p.1 p.2
  left_inv x := by cases x <;> rfl
  right_inv x := by
    rcases x with ⟨⟩ | j | p | p | p | p | p | p <;> rfl

instance instFintypeMPECVarIdx (K n m1 m2 : ℕ) : Fintype (MPECVarIdx K n m1 m2) :=
  Fintype.ofEquiv _ (mpecVarIdxEquivSum K n m1 m2).symm

/-- Cardinality of `MPECVarIdx K n m1 m2` equals `nBar n + mBar K n m1 m2`. -/
theorem card_mpecVarIdx (K n m1 m2 : ℕ) :
    Fintype.card (MPECVarIdx K n m1 m2) = nBar n + mBar K n m1 m2 := by
  rw [Fintype.card_congr (mpecVarIdxEquivSum K n m1 m2)]
  simp only [Fintype.card_sum, Fintype.card_unit, Fintype.card_fin, Fintype.card_prod,
    nBar, mBar]
  ring

/-- Inequality constraint index for `g(v) = R v + b ≥ 0` in `ℝ^{2 n̄}`. -/
inductive MPECIneqIdx (n : ℕ) : Type
  | cUpper : MPECIneqIdx n
  | cLower : MPECIneqIdx n
  | wbarUpper : Fin n → MPECIneqIdx n
  | wbarLower : Fin n → MPECIneqIdx n
  deriving DecidableEq

/-- Sum-type representation of `MPECIneqIdx` for automatic `Fintype` and cardinality proofs. -/
def mpecIneqIdxEquivSum (n : ℕ) :
    MPECIneqIdx n ≃ Unit ⊕ Unit ⊕ Fin n ⊕ Fin n where
  toFun
    | .cUpper => .inl ()
    | .cLower => .inr (.inl ())
    | .wbarUpper j => .inr (.inr (.inl j))
    | .wbarLower j => .inr (.inr (.inr j))
  invFun
    | .inl () => .cUpper
    | .inr (.inl ()) => .cLower
    | .inr (.inr (.inl j)) => .wbarUpper j
    | .inr (.inr (.inr j)) => .wbarLower j
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with ⟨⟩ | ⟨⟩ | j | j <;> rfl

instance instFintypeMPECIneqIdx (n : ℕ) : Fintype (MPECIneqIdx n) :=
  Fintype.ofEquiv _ (mpecIneqIdxEquivSum n).symm

/-- Cardinality of `MPECIneqIdx n` equals `2 * nBar n`. -/
theorem card_mpecIneqIdx (n : ℕ) : Fintype.card (MPECIneqIdx n) = 2 * nBar n := by
  rw [Fintype.card_congr (mpecIneqIdxEquivSum n)]
  simp only [Fintype.card_sum, Fintype.card_unit, Fintype.card_fin, nBar]
  ring

/-- Complementarity constraint index across Parts 1–6 in `ℝ^{m̄}`. -/
inductive MPECCompIdx (K n m1 m2 : ℕ) : Type
  | part1 : Fin K → Fin m1 → MPECCompIdx K n m1 m2
  | part2 : Fin K → Fin m1 → MPECCompIdx K n m1 m2
  | part3 : Fin K → Fin m2 → MPECCompIdx K n m1 m2
  | part4 : Fin K → Fin m2 → MPECCompIdx K n m1 m2
  | part5 : Fin K → Fin n → MPECCompIdx K n m1 m2
  | part6 : Fin K → Fin n → MPECCompIdx K n m1 m2
  deriving DecidableEq

/-- Sum-type representation of `MPECCompIdx` for automatic `Fintype` and cardinality proofs. -/
def mpecCompIdxEquivSum (K n m1 m2 : ℕ) :
    MPECCompIdx K n m1 m2 ≃
      (Fin K × Fin m1) ⊕ (Fin K × Fin m1) ⊕
        (Fin K × Fin m2) ⊕ (Fin K × Fin m2) ⊕ (Fin K × Fin n) ⊕ (Fin K × Fin n) where
  toFun
    | .part1 t i => .inl (t, i)
    | .part2 t i => .inr (.inl (t, i))
    | .part3 t i => .inr (.inr (.inl (t, i)))
    | .part4 t i => .inr (.inr (.inr (.inl (t, i))))
    | .part5 t j => .inr (.inr (.inr (.inr (.inl (t, j)))))
    | .part6 t j => .inr (.inr (.inr (.inr (.inr (t, j)))))
  invFun
    | .inl p => .part1 p.1 p.2
    | .inr (.inl p) => .part2 p.1 p.2
    | .inr (.inr (.inl p)) => .part3 p.1 p.2
    | .inr (.inr (.inr (.inl p))) => .part4 p.1 p.2
    | .inr (.inr (.inr (.inr (.inl p)))) => .part5 p.1 p.2
    | .inr (.inr (.inr (.inr (.inr p)))) => .part6 p.1 p.2
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with p | p | p | p | p | p <;> rfl

instance instFintypeMPECCompIdx (K n m1 m2 : ℕ) : Fintype (MPECCompIdx K n m1 m2) :=
  Fintype.ofEquiv _ (mpecCompIdxEquivSum K n m1 m2).symm

/-- Cardinality of `MPECCompIdx K n m1 m2` equals `mBar K n m1 m2`. -/
theorem card_mpecCompIdx (K n m1 m2 : ℕ) :
    Fintype.card (MPECCompIdx K n m1 m2) = mBar K n m1 m2 := by
  rw [Fintype.card_congr (mpecCompIdxEquivSum K n m1 m2)]
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, mBar]
  ring

/-- Variable vector `v ∈ ℝ^{n̄ + m̄}` for `(MPEC)` and `(compact)` equipped with the `ℓ^∞` norm. -/
abbrev MPECVar (K n m1 m2 : ℕ) : Type := MPECVarIdx K n m1 m2 → ℝ

namespace MPECVar

variable {K n m1 m2 : ℕ}

/-- Scalar regularization variable `C` extracted from `v : MPECVar K n m1 m2`. -/
def C (v : MPECVar K n m1 m2) : ℝ := v .C

/-- Feature bound vector `w̄` extracted from `v : MPECVar K n m1 m2`. -/
def wbar (v : MPECVar K n m1 m2) : Fin n → ℝ := fun j ↦ v (.wbar j)

/-- Validation indicator vector `ζ^t` on fold `t`. -/
def zeta (v : MPECVar K n m1 m2) (t : Fin K) (i : Fin m1) : ℝ := v (.zeta t i)

/-- Validation upper-bound multiplier vector `z^t` on fold `t`. -/
def z (v : MPECVar K n m1 m2) (t : Fin K) (i : Fin m1) : ℝ := v (.z t i)

/-- Training margin multiplier vector `α^t` on fold `t`. -/
def alpha (v : MPECVar K n m1 m2) (t : Fin K) (i : Fin m2) : ℝ := v (.alpha t i)

/-- Training slack vector `ξ^t` on fold `t`. -/
def xi (v : MPECVar K n m1 m2) (t : Fin K) (i : Fin m2) : ℝ := v (.xi t i)

/-- Lower feature bound multiplier vector `β^t` on fold `t`. -/
def beta (v : MPECVar K n m1 m2) (t : Fin K) (j : Fin n) : ℝ := v (.beta t j)

/-- Upper feature bound multiplier vector `γ^t` on fold `t`. -/
def gamma (v : MPECVar K n m1 m2) (t : Fin K) (j : Fin n) : ℝ := v (.gamma t j)

@[simp, grind =] lemma C_eq (v : MPECVar K n m1 m2) : C v = v .C := rfl
@[simp, grind =] lemma wbar_apply (v : MPECVar K n m1 m2) (j : Fin n) :
    wbar v j = v (.wbar j) := rfl
@[simp, grind =] lemma zeta_apply (v : MPECVar K n m1 m2) (t : Fin K) (i : Fin m1) :
    zeta v t i = v (.zeta t i) := rfl
@[simp, grind =] lemma z_apply (v : MPECVar K n m1 m2) (t : Fin K) (i : Fin m1) :
    z v t i = v (.z t i) := rfl
@[simp, grind =] lemma alpha_apply (v : MPECVar K n m1 m2) (t : Fin K) (i : Fin m2) :
    alpha v t i = v (.alpha t i) := rfl
@[simp, grind =] lemma xi_apply (v : MPECVar K n m1 m2) (t : Fin K) (i : Fin m2) :
    xi v t i = v (.xi t i) := rfl
@[simp, grind =] lemma beta_apply (v : MPECVar K n m1 m2) (t : Fin K) (j : Fin n) :
    beta v t j = v (.beta t j) := rfl
@[simp, grind =] lemma gamma_apply (v : MPECVar K n m1 m2) (t : Fin K) (j : Fin n) :
    gamma v t j = v (.gamma t j) := rfl

end MPECVar

/-- Embed an `MPEC1Point` tuple into the stacked vector space `MPECVar K n m1 m2`. -/
def toMPECVar {K n m1 m2 : ℕ} (p : MPEC1Point K n m1 m2) : MPECVar K n m1 m2
  | .C => p.C
  | .wbar j => p.wbar j
  | .zeta t i => p.ζ t i
  | .z t i => p.z t i
  | .alpha t i => p.α t i
  | .xi t i => p.ξ t i
  | .beta t j => p.β t j
  | .gamma t j => p.γ t j

/-- Recover an `MPEC1Point` tuple from `v : MPECVar K n m1 m2`. -/
def fromMPECVar {K n m1 m2 : ℕ} (v : MPECVar K n m1 m2) : MPEC1Point K n m1 m2 where
  C := v .C
  wbar j := v (.wbar j)
  ζ t i := v (.zeta t i)
  z t i := v (.z t i)
  α t i := v (.alpha t i)
  ξ t i := v (.xi t i)
  β t j := v (.beta t j)
  γ t j := v (.gamma t j)

/-- Equivalence between `MPEC1Point K n m1 m2` and `MPECVar K n m1 m2`. -/
def mpec1PointEquiv (K n m1 m2 : ℕ) : MPEC1Point K n m1 m2 ≃ MPECVar K n m1 m2 where
  toFun := toMPECVar
  invFun := fromMPECVar
  left_inv p := by ext <;> rfl
  right_inv v := by
    funext idx
    cases idx <;> rfl

@[simp, grind =] lemma toMPECVar_C {K n m1 m2 : ℕ} (p : MPEC1Point K n m1 m2) :
    toMPECVar p .C = p.C := rfl
@[simp, grind =] lemma toMPECVar_wbar {K n m1 m2 : ℕ} (p : MPEC1Point K n m1 m2) (j : Fin n) :
    toMPECVar p (.wbar j) = p.wbar j := rfl
@[simp, grind =] lemma toMPECVar_zeta {K n m1 m2 : ℕ} (p : MPEC1Point K n m1 m2)
    (t : Fin K) (i : Fin m1) :
    toMPECVar p (.zeta t i) = p.ζ t i := rfl
@[simp, grind =] lemma toMPECVar_z {K n m1 m2 : ℕ} (p : MPEC1Point K n m1 m2)
    (t : Fin K) (i : Fin m1) :
    toMPECVar p (.z t i) = p.z t i := rfl
@[simp, grind =] lemma toMPECVar_alpha {K n m1 m2 : ℕ} (p : MPEC1Point K n m1 m2)
    (t : Fin K) (i : Fin m2) :
    toMPECVar p (.alpha t i) = p.α t i := rfl
@[simp, grind =] lemma toMPECVar_xi {K n m1 m2 : ℕ} (p : MPEC1Point K n m1 m2)
    (t : Fin K) (i : Fin m2) :
    toMPECVar p (.xi t i) = p.ξ t i := rfl
@[simp, grind =] lemma toMPECVar_beta {K n m1 m2 : ℕ} (p : MPEC1Point K n m1 m2)
    (t : Fin K) (j : Fin n) :
    toMPECVar p (.beta t j) = p.β t j := rfl
@[simp, grind =] lemma toMPECVar_gamma {K n m1 m2 : ℕ} (p : MPEC1Point K n m1 m2)
    (t : Fin K) (j : Fin n) :
    toMPECVar p (.gamma t j) = p.γ t j := rfl

@[simp, grind =] lemma fromMPECVar_C {K n m1 m2 : ℕ} (v : MPECVar K n m1 m2) :
    (fromMPECVar v).C = v .C := rfl
@[simp, grind =] lemma fromMPECVar_wbar {K n m1 m2 : ℕ} (v : MPECVar K n m1 m2) :
    (fromMPECVar v).wbar = fun j ↦ v (.wbar j) := rfl
@[simp, grind =] lemma fromMPECVar_zeta {K n m1 m2 : ℕ} (v : MPECVar K n m1 m2) :
    (fromMPECVar v).ζ = fun t i ↦ v (.zeta t i) := rfl
@[simp, grind =] lemma fromMPECVar_z {K n m1 m2 : ℕ} (v : MPECVar K n m1 m2) :
    (fromMPECVar v).z = fun t i ↦ v (.z t i) := rfl
@[simp, grind =] lemma fromMPECVar_alpha {K n m1 m2 : ℕ} (v : MPECVar K n m1 m2) :
    (fromMPECVar v).α = fun t i ↦ v (.alpha t i) := rfl
@[simp, grind =] lemma fromMPECVar_xi {K n m1 m2 : ℕ} (v : MPECVar K n m1 m2) :
    (fromMPECVar v).ξ = fun t i ↦ v (.xi t i) := rfl
@[simp, grind =] lemma fromMPECVar_beta {K n m1 m2 : ℕ} (v : MPECVar K n m1 m2) :
    (fromMPECVar v).β = fun t j ↦ v (.beta t j) := rfl
@[simp, grind =] lemma fromMPECVar_gamma {K n m1 m2 : ℕ} (v : MPECVar K n m1 m2) :
    (fromMPECVar v).γ = fun t j ↦ v (.gamma t j) := rfl

lemma toMPECVar_fromMPECVar {K n m1 m2 : ℕ} (v : MPECVar K n m1 m2) :
    toMPECVar (fromMPECVar v) = v := (mpec1PointEquiv K n m1 m2).right_inv v

lemma fromMPECVar_toMPECVar {K n m1 m2 : ℕ} (p : MPEC1Point K n m1 m2) :
    fromMPECVar (toMPECVar p) = p := (mpec1PointEquiv K n m1 m2).left_inv p

end Indexing

/-! ### 2. Fold and Block Matrices (`A^t`, `B^t`, `A`, `B`, `E_K^n`) -/

section BlockMatrices

/-- Vertical replication matrix `E_K^n ∈ ℝ^{(K n) × n}` stacking `K` identity blocks `I_n`. -/
def matEK (K n : ℕ) : Matrix (Fin K × Fin n) (Fin n) ℝ :=
  Matrix.of fun p j ↦ if p.2 = j then 1 else 0

lemma matEK_apply (K n : ℕ) (t : Fin K) (j j' : Fin n) :
    matEK K n (t, j) j' = if j = j' then 1 else 0 := rfl

@[simp, grind =]
lemma matEK_mulVec_apply (K n : ℕ) (w : Fin n → ℝ) (t : Fin K) (j : Fin n) :
    (matEK K n *ᵥ w) (t, j) = w j := by
  simp [matEK, Matrix.mulVec, dotProduct]

namespace SVCProblem

variable {K n m1 m2 : ℕ}

/-- Fold validation design matrix `A^t ∈ ℝ^{m₁ × n}` with rows `yVal t i • xVal t i`. -/
noncomputable def matAFold (P : SVCProblem K n m1 m2) (t : Fin K) :
    Matrix (Fin m1) (Fin n) ℝ :=
  Matrix.of fun i j ↦ P.yVal t i * P.xVal t i j

/-- Fold training design matrix `B^t ∈ ℝ^{m₂ × n}` with rows `yTrain t i • xTrain t i`. -/
noncomputable def matBFold (P : SVCProblem K n m1 m2) (t : Fin K) :
    Matrix (Fin m2) (Fin n) ℝ :=
  Matrix.of fun i j ↦ P.yTrain t i * P.xTrain t i j

/-- Block-diagonal validation matrix `A ∈ ℝ^{(K m₁) × (K n)}`. -/
noncomputable def matA (P : SVCProblem K n m1 m2) :
    Matrix (Fin K × Fin m1) (Fin K × Fin n) ℝ :=
  Matrix.of fun r c ↦ if r.1 = c.1 then P.matAFold r.1 r.2 c.2 else 0

/-- Block-diagonal training matrix `B ∈ ℝ^{(K m₂) × (K n)}`. -/
noncomputable def matB (P : SVCProblem K n m1 m2) :
    Matrix (Fin K × Fin m2) (Fin K × Fin n) ℝ :=
  Matrix.of fun r c ↦ if r.1 = c.1 then P.matBFold r.1 r.2 c.2 else 0

@[simp, grind =]
lemma matAFold_apply (P : SVCProblem K n m1 m2) (t : Fin K) (i : Fin m1) (j : Fin n) :
    P.matAFold t i j = P.yVal t i * P.xVal t i j := rfl

@[simp, grind =]
lemma matBFold_apply (P : SVCProblem K n m1 m2) (t : Fin K) (i : Fin m2) (j : Fin n) :
    P.matBFold t i j = P.yTrain t i * P.xTrain t i j := rfl

@[simp, grind =]
lemma matA_apply (P : SVCProblem K n m1 m2) (t₁ : Fin K) (i : Fin m1) (t₂ : Fin K)
    (j : Fin n) :
    P.matA (t₁, i) (t₂, j) = if t₁ = t₂ then P.yVal t₁ i * P.xVal t₁ i j else 0 := rfl

@[simp, grind =]
lemma matB_apply (P : SVCProblem K n m1 m2) (t₁ : Fin K) (i : Fin m2) (t₂ : Fin K)
    (j : Fin n) :
    P.matB (t₁, i) (t₂, j) = if t₁ = t₂ then P.yTrain t₁ i * P.xTrain t₁ i j else 0 := rfl

@[simp, grind =]
lemma matA_mulVec_apply (P : SVCProblem K n m1 m2) (w : Fin K × Fin n → ℝ)
    (t : Fin K) (i : Fin m1) :
    (P.matA *ᵥ w) (t, i) = P.yVal t i * (P.xVal t i ⬝ᵥ fun j ↦ w (t, j)) := by
  simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Finset.mul_sum, mul_assoc]

@[simp, grind =]
lemma matB_mulVec_apply (P : SVCProblem K n m1 m2) (w : Fin K × Fin n → ℝ)
    (t : Fin K) (i : Fin m2) :
    (P.matB *ᵥ w) (t, i) = P.yTrain t i * (P.xTrain t i ⬝ᵥ fun j ↦ w (t, j)) := by
  simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Finset.mul_sum, mul_assoc]

@[simp, grind =]
lemma matB_transpose_mulVec_apply (P : SVCProblem K n m1 m2) (α : Fin K × Fin m2 → ℝ)
    (t : Fin K) (j : Fin n) :
    ((P.matB)ᵀ *ᵥ α) (t, j) = ∑ k : Fin m2, P.yTrain t k * α (t, k) * P.xTrain t k j := by
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, matB_apply,
    Fintype.sum_prod_type]
  rw [Finset.sum_eq_single t
    (fun s _ hst ↦ Finset.sum_eq_zero fun k _ ↦ by
      have hne : s ≠ t := hst
      simp [hne])
    (fun h ↦ absurd (Finset.mem_univ _) h)]
  refine Finset.sum_congr rfl fun k _ ↦ by simp; ring

/-- Reconstructed fold weight `w^t` expressed in block matrix form `Bᵀ α + β - γ`. -/
theorem matB_transpose_mulVec_add_sub (P : SVCProblem K n m1 m2)
    (v : MPECVar K n m1 m2) (t : Fin K) (j : Fin n) :
    ((P.matB)ᵀ *ᵥ (fun p : Fin K × Fin m2 ↦ v.alpha p.1 p.2) +
      (fun p : Fin K × Fin n ↦ v.beta p.1 p.2) -
      (fun p : Fin K × Fin n ↦ v.gamma p.1 p.2)) (t, j) =
      P.wHat t (v.alpha t) (v.beta t) (v.gamma t) j := by
  simp [wHat_apply]

/-- Row `(t, i)` of `A Bᵀ α + A β - A γ` matches the validation margin score `y_i x_iᵀ w^t`. -/
theorem matA_matB_transpose_action (P : SVCProblem K n m1 m2)
    (v : MPECVar K n m1 m2) (t : Fin K) (i : Fin m1) :
    ((P.matA * (P.matB)ᵀ) *ᵥ (fun p : Fin K × Fin m2 ↦ v.alpha p.1 p.2) +
      P.matA *ᵥ (fun p : Fin K × Fin n ↦ v.beta p.1 p.2) -
      P.matA *ᵥ (fun p : Fin K × Fin n ↦ v.gamma p.1 p.2)) (t, i) =
      P.yVal t i * (P.xVal t i ⬝ᵥ P.wHat t (v.alpha t) (v.beta t) (v.gamma t)) := by
  rw [Pi.sub_apply, Pi.add_apply, ← Matrix.mulVec_mulVec]
  have hr : (P.matA *ᵥ ((P.matB)ᵀ *ᵥ fun p : Fin K × Fin m2 ↦ v.alpha p.1 p.2)) (t, i) +
      (P.matA *ᵥ fun p : Fin K × Fin n ↦ v.beta p.1 p.2) (t, i) -
      (P.matA *ᵥ fun p : Fin K × Fin n ↦ v.gamma p.1 p.2) (t, i) =
      (P.matA *ᵥ ((P.matB)ᵀ *ᵥ (fun p : Fin K × Fin m2 ↦ v.alpha p.1 p.2) +
        (fun p : Fin K × Fin n ↦ v.beta p.1 p.2) -
        (fun p : Fin K × Fin n ↦ v.gamma p.1 p.2))) (t, i) := by
    rw [Matrix.mulVec_sub, Matrix.mulVec_add, Pi.sub_apply, Pi.add_apply]
  rw [hr, matA_mulVec_apply]
  congr 1
  exact congrArg (P.xVal t i ⬝ᵥ ·) (funext fun j ↦ P.matB_transpose_mulVec_add_sub v t j)

/-- Row `(t, i)` of `B Bᵀ α + B β - B γ` matches the training margin score `y_i x_iᵀ w^t`. -/
theorem matB_matB_transpose_action (P : SVCProblem K n m1 m2)
    (v : MPECVar K n m1 m2) (t : Fin K) (i : Fin m2) :
    ((P.matB * (P.matB)ᵀ) *ᵥ (fun p : Fin K × Fin m2 ↦ v.alpha p.1 p.2) +
      P.matB *ᵥ (fun p : Fin K × Fin n ↦ v.beta p.1 p.2) -
      P.matB *ᵥ (fun p : Fin K × Fin n ↦ v.gamma p.1 p.2)) (t, i) =
      P.yTrain t i * (P.xTrain t i ⬝ᵥ P.wHat t (v.alpha t) (v.beta t) (v.gamma t)) := by
  rw [Pi.sub_apply, Pi.add_apply, ← Matrix.mulVec_mulVec]
  have hr : (P.matB *ᵥ ((P.matB)ᵀ *ᵥ fun p : Fin K × Fin m2 ↦ v.alpha p.1 p.2)) (t, i) +
      (P.matB *ᵥ fun p : Fin K × Fin n ↦ v.beta p.1 p.2) (t, i) -
      (P.matB *ᵥ fun p : Fin K × Fin n ↦ v.gamma p.1 p.2) (t, i) =
      (P.matB *ᵥ ((P.matB)ᵀ *ᵥ (fun p : Fin K × Fin m2 ↦ v.alpha p.1 p.2) +
        (fun p : Fin K × Fin n ↦ v.beta p.1 p.2) -
        (fun p : Fin K × Fin n ↦ v.gamma p.1 p.2))) (t, i) := by
    rw [Matrix.mulVec_sub, Matrix.mulVec_add, Pi.sub_apply, Pi.add_apply]
  rw [hr, matB_mulVec_apply]
  congr 1
  exact congrArg (P.xTrain t i ⬝ᵥ ·) (funext fun j ↦ P.matB_transpose_mulVec_add_sub v t j)

end SVCProblem

end BlockMatrices

/-! ### 3. Compact Affine MPEC Matrices, Vectors, and Fréchet Derivatives -/

section CompactData

/-- Objective vector `M ∈ ℝ^{n̄ + m̄}` with weight `(1 / (K m₁))` on the `ζ` block. -/
noncomputable def compactVecM (K n m1 m2 : ℕ) : MPECVar K n m1 m2
  | .zeta _ _ => 1 / ((K : ℝ) * (m1 : ℝ))
  | _ => 0

/-- Constant complementarity offset vector `a ∈ ℝ^{m̄}` with `1` on `part2` and `-1` on
`part3`. -/
def compactVecA (K n m1 m2 : ℕ) : MPECCompIdx K n m1 m2 → ℝ
  | .part2 _ _ => 1
  | .part3 _ _ => -1
  | _ => 0

/-- Inequality offset vector `b ∈ ℝ^{2 n̄}` holding hyperparameter box bounds
`[C_ub, -C_lb, w̄_ub, -w̄_lb]`. -/
def SVCProblem.compactVecB {K n m1 m2 : ℕ} (P : SVCProblem K n m1 m2) : MPECIneqIdx n → ℝ
  | .cUpper => P.cUb
  | .cLower => -P.cLb
  | .wbarUpper j => P.wbarUb j
  | .wbarLower j => -P.wbarLb j

/-- Complementarity projection matrix `Q = [0  I_{m̄}]` extracting `(ζ, z, α, ξ, β, γ)`. -/
def compactMatQ (K n m1 m2 : ℕ) :
    Matrix (MPECCompIdx K n m1 m2) (MPECVarIdx K n m1 m2) ℝ :=
  Matrix.of fun r c ↦ match r, c with
    | .part1 t i, .zeta t' i' => if t = t' ∧ i = i' then 1 else 0
    | .part2 t i, .z t' i' => if t = t' ∧ i = i' then 1 else 0
    | .part3 t i, .alpha t' i' => if t = t' ∧ i = i' then 1 else 0
    | .part4 t i, .xi t' i' => if t = t' ∧ i = i' then 1 else 0
    | .part5 t j, .beta t' j' => if t = t' ∧ j = j' then 1 else 0
    | .part6 t j, .gamma t' j' => if t = t' ∧ j = j' then 1 else 0
    | _, _ => 0

/-- Linear constraint matrix `R ∈ ℝ^{2 n̄ × (n̄ + m̄)}` for hyperparameter box inequalities. -/
def compactMatR (K n m1 m2 : ℕ) :
    Matrix (MPECIneqIdx n) (MPECVarIdx K n m1 m2) ℝ :=
  Matrix.of fun r c ↦ match r, c with
    | .cUpper, .C => -1
    | .cLower, .C => 1
    | .wbarUpper j, .wbar j' => if j = j' then -1 else 0
    | .wbarLower j, .wbar j' => if j = j' then 1 else 0
    | _, _ => 0

/-- Block matrix `P ∈ ℝ^{m̄ × (n̄ + m̄)}` defining `G(v) = P v + a`. -/
noncomputable def SVCProblem.compactMatP {K n m1 m2 : ℕ} (P : SVCProblem K n m1 m2) :
    Matrix (MPECCompIdx K n m1 m2) (MPECVarIdx K n m1 m2) ℝ :=
  Matrix.of fun r c ↦ match r, c with
    | .part1 t i, .z t' i' => if t = t' ∧ i = i' then 1 else 0
    | .part1 t i, .alpha t' i' => (P.matA * (P.matB)ᵀ) (t, i) (t', i')
    | .part1 t i, .beta t' j' => P.matA (t, i) (t', j')
    | .part1 t i, .gamma t' j' => -P.matA (t, i) (t', j')
    | .part2 t i, .zeta t' i' => if t = t' ∧ i = i' then -1 else 0
    | .part3 t i, .alpha t' i' => (P.matB * (P.matB)ᵀ) (t, i) (t', i')
    | .part3 t i, .xi t' i' => if t = t' ∧ i = i' then 1 else 0
    | .part3 t i, .beta t' j' => P.matB (t, i) (t', j')
    | .part3 t i, .gamma t' j' => -P.matB (t, i) (t', j')
    | .part4 _ _, .C => 1
    | .part4 t i, .alpha t' i' => if t = t' ∧ i = i' then -1 else 0
    | .part5 _ j, .wbar j' => if j = j' then 1 else 0
    | .part5 t j, .alpha t' i' => (P.matB)ᵀ (t, j) (t', i')
    | .part5 t j, .beta t' j' => if t = t' ∧ j = j' then 1 else 0
    | .part5 t j, .gamma t' j' => if t = t' ∧ j = j' then -1 else 0
    | .part6 _ j, .wbar j' => if j = j' then 1 else 0
    | .part6 t j, .alpha t' i' => -(P.matB)ᵀ (t, j) (t', i')
    | .part6 t j, .beta t' j' => if t = t' ∧ j = j' then -1 else 0
    | .part6 t j, .gamma t' j' => if t = t' ∧ j = j' then 1 else 0
    | _, _ => 0

section CompactEval

variable {K n m1 m2 : ℕ}

private lemma sum_mpecVarIdx (f : MPECVarIdx K n m1 m2 → ℝ) :
    ∑ c, f c =
      f .C + (∑ j, f (.wbar j)) + (∑ t, ∑ i, f (.zeta t i)) + (∑ t, ∑ i, f (.z t i)) +
        (∑ t, ∑ i, f (.alpha t i)) + (∑ t, ∑ i, f (.xi t i)) +
        (∑ t, ∑ j, f (.beta t j)) + (∑ t, ∑ j, f (.gamma t j)) := by
  rw [Fintype.sum_equiv (mpecVarIdxEquivSum K n m1 m2) f
    (fun s ↦ f ((mpecVarIdxEquivSum K n m1 m2).symm s)) (fun c ↦ by simp)]
  simp [mpecVarIdxEquivSum, Fintype.sum_sum_type, Fintype.sum_prod_type, add_assoc]

private lemma sum_ite_pair {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (a : α) (b : β) (g : α → β → ℝ) :
    (∑ x : α, ∑ y : β, if a = x ∧ b = y then g x y else 0) = g a b := by
  simp [ite_and]

@[simp, grind =]
lemma compactVecM_dotProduct (v : MPECVar K n m1 m2) :
    compactVecM K n m1 m2 ⬝ᵥ v =
      (∑ t : Fin K, ∑ i : Fin m1, v (.zeta t i)) / ((K : ℝ) * (m1 : ℝ)) := by
  dsimp [dotProduct]
  rw [sum_mpecVarIdx]
  simp [compactVecM, ← Finset.mul_sum, one_div, inv_mul_eq_div]
  ring

@[simp, grind =]
lemma compactMatQ_mulVec_part1 (v : MPECVar K n m1 m2) (t : Fin K) (i : Fin m1) :
    (compactMatQ K n m1 m2 *ᵥ v) (.part1 t i) = v (.zeta t i) := by
  dsimp [Matrix.mulVec, dotProduct]
  rw [sum_mpecVarIdx]
  simp [compactMatQ, sum_ite_pair]

@[simp, grind =]
lemma compactMatQ_mulVec_part2 (v : MPECVar K n m1 m2) (t : Fin K) (i : Fin m1) :
    (compactMatQ K n m1 m2 *ᵥ v) (.part2 t i) = v (.z t i) := by
  dsimp [Matrix.mulVec, dotProduct]
  rw [sum_mpecVarIdx]
  simp [compactMatQ, sum_ite_pair]

@[simp, grind =]
lemma compactMatQ_mulVec_part3 (v : MPECVar K n m1 m2) (t : Fin K) (i : Fin m2) :
    (compactMatQ K n m1 m2 *ᵥ v) (.part3 t i) = v (.alpha t i) := by
  dsimp [Matrix.mulVec, dotProduct]
  rw [sum_mpecVarIdx]
  simp [compactMatQ, sum_ite_pair]

@[simp, grind =]
lemma compactMatQ_mulVec_part4 (v : MPECVar K n m1 m2) (t : Fin K) (i : Fin m2) :
    (compactMatQ K n m1 m2 *ᵥ v) (.part4 t i) = v (.xi t i) := by
  dsimp [Matrix.mulVec, dotProduct]
  rw [sum_mpecVarIdx]
  simp [compactMatQ, sum_ite_pair]

@[simp, grind =]
lemma compactMatQ_mulVec_part5 (v : MPECVar K n m1 m2) (t : Fin K) (j : Fin n) :
    (compactMatQ K n m1 m2 *ᵥ v) (.part5 t j) = v (.beta t j) := by
  dsimp [Matrix.mulVec, dotProduct]
  rw [sum_mpecVarIdx]
  simp [compactMatQ, sum_ite_pair]

@[simp, grind =]
lemma compactMatQ_mulVec_part6 (v : MPECVar K n m1 m2) (t : Fin K) (j : Fin n) :
    (compactMatQ K n m1 m2 *ᵥ v) (.part6 t j) = v (.gamma t j) := by
  dsimp [Matrix.mulVec, dotProduct]
  rw [sum_mpecVarIdx]
  simp [compactMatQ, sum_ite_pair]

@[simp, grind =]
lemma compactMatR_mulVec_cUpper (v : MPECVar K n m1 m2) :
    (compactMatR K n m1 m2 *ᵥ v) .cUpper = -v .C := by
  dsimp [Matrix.mulVec, dotProduct]
  rw [sum_mpecVarIdx]
  simp [compactMatR]

@[simp, grind =]
lemma compactMatR_mulVec_cLower (v : MPECVar K n m1 m2) :
    (compactMatR K n m1 m2 *ᵥ v) .cLower = v .C := by
  dsimp [Matrix.mulVec, dotProduct]
  rw [sum_mpecVarIdx]
  simp [compactMatR]

@[simp, grind =]
lemma compactMatR_mulVec_wbarUpper (v : MPECVar K n m1 m2) (j : Fin n) :
    (compactMatR K n m1 m2 *ᵥ v) (.wbarUpper j) = -v (.wbar j) := by
  dsimp [Matrix.mulVec, dotProduct]
  rw [sum_mpecVarIdx]
  simp [compactMatR]

@[simp, grind =]
lemma compactMatR_mulVec_wbarLower (v : MPECVar K n m1 m2) (j : Fin n) :
    (compactMatR K n m1 m2 *ᵥ v) (.wbarLower j) = v (.wbar j) := by
  dsimp [Matrix.mulVec, dotProduct]
  rw [sum_mpecVarIdx]
  simp [compactMatR]

@[simp, grind =]
lemma compactMatP_mulVec_part1 (P : SVCProblem K n m1 m2) (v : MPECVar K n m1 m2)
    (t : Fin K) (i : Fin m1) :
    (P.compactMatP *ᵥ v) (.part1 t i) =
      ((P.matA * (P.matB)ᵀ) *ᵥ (fun p : Fin K × Fin m2 ↦ v.alpha p.1 p.2) +
        P.matA *ᵥ (fun p : Fin K × Fin n ↦ v.beta p.1 p.2) -
        P.matA *ᵥ (fun p : Fin K × Fin n ↦ v.gamma p.1 p.2)) (t, i) +
        v (.z t i) := by
  dsimp [Matrix.mulVec, dotProduct]
  rw [sum_mpecVarIdx]
  simp [SVCProblem.compactMatP, Fintype.sum_prod_type, sum_ite_pair]
  ring

@[simp, grind =]
lemma compactMatP_mulVec_part2 (P : SVCProblem K n m1 m2) (v : MPECVar K n m1 m2)
    (t : Fin K) (i : Fin m1) :
    (P.compactMatP *ᵥ v) (.part2 t i) = -v (.zeta t i) := by
  dsimp [Matrix.mulVec, dotProduct]
  rw [sum_mpecVarIdx]
  simp [SVCProblem.compactMatP, sum_ite_pair]

@[simp, grind =]
lemma compactMatP_mulVec_part3 (P : SVCProblem K n m1 m2) (v : MPECVar K n m1 m2)
    (t : Fin K) (i : Fin m2) :
    (P.compactMatP *ᵥ v) (.part3 t i) =
      ((P.matB * (P.matB)ᵀ) *ᵥ (fun p : Fin K × Fin m2 ↦ v.alpha p.1 p.2) +
        P.matB *ᵥ (fun p : Fin K × Fin n ↦ v.beta p.1 p.2) -
        P.matB *ᵥ (fun p : Fin K × Fin n ↦ v.gamma p.1 p.2)) (t, i) +
        v (.xi t i) := by
  dsimp [Matrix.mulVec, dotProduct]
  rw [sum_mpecVarIdx]
  simp [SVCProblem.compactMatP, Fintype.sum_prod_type, sum_ite_pair]
  ring

@[simp, grind =]
lemma compactMatP_mulVec_part4 (P : SVCProblem K n m1 m2) (v : MPECVar K n m1 m2)
    (t : Fin K) (i : Fin m2) :
    (P.compactMatP *ᵥ v) (.part4 t i) = v .C - v (.alpha t i) := by
  dsimp [Matrix.mulVec, dotProduct]
  rw [sum_mpecVarIdx]
  simp [SVCProblem.compactMatP, sum_ite_pair, sub_eq_add_neg]

@[simp, grind =]
lemma compactMatP_mulVec_part5 (P : SVCProblem K n m1 m2) (v : MPECVar K n m1 m2)
    (t : Fin K) (j : Fin n) :
    (P.compactMatP *ᵥ v) (.part5 t j) =
      ((P.matB)ᵀ *ᵥ (fun p : Fin K × Fin m2 ↦ v.alpha p.1 p.2)) (t, j) +
        v (.beta t j) - v (.gamma t j) + (matEK K n *ᵥ v.wbar) (t, j) := by
  dsimp [Matrix.mulVec, dotProduct]
  rw [sum_mpecVarIdx]
  simp [SVCProblem.compactMatP, Fintype.sum_prod_type, sum_ite_pair, matEK]
  ring

@[simp, grind =]
lemma compactMatP_mulVec_part6 (P : SVCProblem K n m1 m2) (v : MPECVar K n m1 m2)
    (t : Fin K) (j : Fin n) :
    (P.compactMatP *ᵥ v) (.part6 t j) =
      -((P.matB)ᵀ *ᵥ (fun p : Fin K × Fin m2 ↦ v.alpha p.1 p.2)) (t, j) -
        v (.beta t j) + v (.gamma t j) + (matEK K n *ᵥ v.wbar) (t, j) := by
  dsimp [Matrix.mulVec, dotProduct]
  rw [sum_mpecVarIdx]
  simp [SVCProblem.compactMatP, Fintype.sum_prod_type, sum_ite_pair, matEK]
  ring

end CompactEval

/-! ### 4. Compact `Optimization.MPEC` Program and Affine Calculus -/

/-- The compact affine MPEC `(compact)` corresponding to `P : SVCProblem K n m1 m2` via
`Optimization.MPEC`. -/
noncomputable def SVCProblem.toCompactMPEC {K n m1 m2 : ℕ} (P : SVCProblem K n m1 m2) :
    Optimization.MPEC (MPECVar K n m1 m2) (MPECIneqIdx n) (MPECCompIdx K n m1 m2) where
  obj v := compactVecM K n m1 m2 ⬝ᵥ v
  ineqCon j v := (compactMatR K n m1 m2 *ᵥ v + P.compactVecB) j
  compG i v := (P.compactMatP *ᵥ v + compactVecA K n m1 m2) i
  compH i v := (compactMatQ K n m1 m2 *ᵥ v) i

section CompactAPI

variable {K n m1 m2 : ℕ}

lemma toCompactMPEC_obj_def (P : SVCProblem K n m1 m2) :
    P.toCompactMPEC.obj = fun v ↦ compactVecM K n m1 m2 ⬝ᵥ v := rfl

lemma toCompactMPEC_ineqCon_def (P : SVCProblem K n m1 m2) (j : MPECIneqIdx n) :
    P.toCompactMPEC.ineqCon j = fun v ↦ (compactMatR K n m1 m2 *ᵥ v + P.compactVecB) j := rfl

lemma toCompactMPEC_compG_def (P : SVCProblem K n m1 m2) (i : MPECCompIdx K n m1 m2) :
    P.toCompactMPEC.compG i = fun v ↦ (P.compactMatP *ᵥ v + compactVecA K n m1 m2) i := rfl

lemma toCompactMPEC_compH_def (P : SVCProblem K n m1 m2) (i : MPECCompIdx K n m1 m2) :
    P.toCompactMPEC.compH i = fun v ↦ (compactMatQ K n m1 m2 *ᵥ v) i := rfl

@[simp, grind =]
lemma toCompactMPEC_obj_apply (P : SVCProblem K n m1 m2) (v : MPECVar K n m1 m2) :
    P.toCompactMPEC.obj v =
      (∑ t : Fin K, ∑ i : Fin m1, v (.zeta t i)) / ((K : ℝ) * (m1 : ℝ)) := by
  simp [SVCProblem.toCompactMPEC]

@[simp, grind =]
lemma toCompactMPEC_ineqCon_cUpper (P : SVCProblem K n m1 m2) (v : MPECVar K n m1 m2) :
    P.toCompactMPEC.ineqCon .cUpper v = P.cUb - v .C := by
  simp [SVCProblem.toCompactMPEC, SVCProblem.compactVecB, sub_eq_neg_add]

@[simp, grind =]
lemma toCompactMPEC_ineqCon_cLower (P : SVCProblem K n m1 m2) (v : MPECVar K n m1 m2) :
    P.toCompactMPEC.ineqCon .cLower v = v .C - P.cLb := by
  simp [SVCProblem.toCompactMPEC, SVCProblem.compactVecB, sub_eq_add_neg]

@[simp, grind =]
lemma toCompactMPEC_ineqCon_wbarUpper (P : SVCProblem K n m1 m2) (j : Fin n)
    (v : MPECVar K n m1 m2) :
    P.toCompactMPEC.ineqCon (.wbarUpper j) v = P.wbarUb j - v (.wbar j) := by
  simp [SVCProblem.toCompactMPEC, SVCProblem.compactVecB, sub_eq_neg_add]

@[simp, grind =]
lemma toCompactMPEC_ineqCon_wbarLower (P : SVCProblem K n m1 m2) (j : Fin n)
    (v : MPECVar K n m1 m2) :
    P.toCompactMPEC.ineqCon (.wbarLower j) v = v (.wbar j) - P.wbarLb j := by
  simp [SVCProblem.toCompactMPEC, SVCProblem.compactVecB, sub_eq_add_neg]

@[simp, grind =]
lemma toCompactMPEC_compG_part1 (P : SVCProblem K n m1 m2) (t : Fin K) (i : Fin m1)
    (v : MPECVar K n m1 m2) :
    P.toCompactMPEC.compG (.part1 t i) v =
      P.yVal t i * (P.xVal t i ⬝ᵥ P.wHat t (v.alpha t) (v.beta t) (v.gamma t)) +
        v (.z t i) := by
  simp only [SVCProblem.toCompactMPEC, Pi.add_apply, compactMatP_mulVec_part1, compactVecA,
    add_zero]
  rw [P.matA_matB_transpose_action v t i]

@[simp, grind =]
lemma toCompactMPEC_compG_part2 (P : SVCProblem K n m1 m2) (t : Fin K) (i : Fin m1)
    (v : MPECVar K n m1 m2) :
    P.toCompactMPEC.compG (.part2 t i) v = 1 - v (.zeta t i) := by
  simp [SVCProblem.toCompactMPEC, compactVecA, sub_eq_neg_add]

@[simp, grind =]
lemma toCompactMPEC_compG_part3 (P : SVCProblem K n m1 m2) (t : Fin K) (i : Fin m2)
    (v : MPECVar K n m1 m2) :
    P.toCompactMPEC.compG (.part3 t i) v =
      P.yTrain t i * (P.xTrain t i ⬝ᵥ P.wHat t (v.alpha t) (v.beta t) (v.gamma t)) -
        1 + v (.xi t i) := by
  simp only [SVCProblem.toCompactMPEC, Pi.add_apply, compactMatP_mulVec_part3, compactVecA]
  rw [P.matB_matB_transpose_action v t i]
  ring

@[simp, grind =]
lemma toCompactMPEC_compG_part4 (P : SVCProblem K n m1 m2) (t : Fin K) (i : Fin m2)
    (v : MPECVar K n m1 m2) :
    P.toCompactMPEC.compG (.part4 t i) v = v .C - v (.alpha t i) := by
  simp [SVCProblem.toCompactMPEC, compactVecA]

@[simp, grind =]
lemma toCompactMPEC_compG_part5 (P : SVCProblem K n m1 m2) (t : Fin K) (j : Fin n)
    (v : MPECVar K n m1 m2) :
    P.toCompactMPEC.compG (.part5 t j) v =
      P.wHat t (v.alpha t) (v.beta t) (v.gamma t) j + v (.wbar j) := by
  simp only [SVCProblem.toCompactMPEC, Pi.add_apply, compactMatP_mulVec_part5,
    matEK_mulVec_apply, MPECVar.wbar_apply, compactVecA, add_zero]
  have h := P.matB_transpose_mulVec_add_sub v t j
  rw [Pi.sub_apply, Pi.add_apply] at h
  simp only [MPECVar.beta_apply, MPECVar.gamma_apply] at h
  linarith

@[simp, grind =]
lemma toCompactMPEC_compG_part6 (P : SVCProblem K n m1 m2) (t : Fin K) (j : Fin n)
    (v : MPECVar K n m1 m2) :
    P.toCompactMPEC.compG (.part6 t j) v =
      -P.wHat t (v.alpha t) (v.beta t) (v.gamma t) j + v (.wbar j) := by
  simp only [SVCProblem.toCompactMPEC, Pi.add_apply, compactMatP_mulVec_part6,
    matEK_mulVec_apply, MPECVar.wbar_apply, compactVecA, add_zero]
  have h := P.matB_transpose_mulVec_add_sub v t j
  rw [Pi.sub_apply, Pi.add_apply] at h
  simp only [MPECVar.beta_apply, MPECVar.gamma_apply] at h
  linarith

@[simp, grind =]
lemma toCompactMPEC_compH_part1 (P : SVCProblem K n m1 m2) (t : Fin K) (i : Fin m1)
    (v : MPECVar K n m1 m2) :
    P.toCompactMPEC.compH (.part1 t i) v = v (.zeta t i) := by
  simp [SVCProblem.toCompactMPEC]

@[simp, grind =]
lemma toCompactMPEC_compH_part2 (P : SVCProblem K n m1 m2) (t : Fin K) (i : Fin m1)
    (v : MPECVar K n m1 m2) :
    P.toCompactMPEC.compH (.part2 t i) v = v (.z t i) := by
  simp [SVCProblem.toCompactMPEC]

@[simp, grind =]
lemma toCompactMPEC_compH_part3 (P : SVCProblem K n m1 m2) (t : Fin K) (i : Fin m2)
    (v : MPECVar K n m1 m2) :
    P.toCompactMPEC.compH (.part3 t i) v = v (.alpha t i) := by
  simp [SVCProblem.toCompactMPEC]

@[simp, grind =]
lemma toCompactMPEC_compH_part4 (P : SVCProblem K n m1 m2) (t : Fin K) (i : Fin m2)
    (v : MPECVar K n m1 m2) :
    P.toCompactMPEC.compH (.part4 t i) v = v (.xi t i) := by
  simp [SVCProblem.toCompactMPEC]

@[simp, grind =]
lemma toCompactMPEC_compH_part5 (P : SVCProblem K n m1 m2) (t : Fin K) (j : Fin n)
    (v : MPECVar K n m1 m2) :
    P.toCompactMPEC.compH (.part5 t j) v = v (.beta t j) := by
  simp [SVCProblem.toCompactMPEC]

@[simp, grind =]
lemma toCompactMPEC_compH_part6 (P : SVCProblem K n m1 m2) (t : Fin K) (j : Fin n)
    (v : MPECVar K n m1 m2) :
    P.toCompactMPEC.compH (.part6 t j) v = v (.gamma t j) := by
  simp [SVCProblem.toCompactMPEC]

/-- Continuous linear functional `v ↦ r ⬝ᵥ v` on `MPECVar K n m1 m2`. -/
def dotDual {ι : Type*} [Fintype ι] (r : ι → ℝ) : StrongDual ℝ (ι → ℝ) :=
  { toFun := fun v ↦ r ⬝ᵥ v
    map_add' := fun u v ↦ dotProduct_add r u v
    map_smul' := fun c v ↦ dotProduct_smul c r v
    cont := by
      unfold dotProduct
      fun_prop }

@[simp, grind =]
lemma dotDual_apply {ι : Type*} [Fintype ι] (r v : ι → ℝ) : dotDual r v = r ⬝ᵥ v := rfl

/-- Linear bijection identifying `(ι → ℝ)` with `StrongDual ℝ (ι → ℝ)` via `dotDual`. -/
def dotDualLinearEquiv (ι : Type*) [Fintype ι] [DecidableEq ι] :
    (ι → ℝ) ≃ₗ[ℝ] StrongDual ℝ (ι → ℝ) where
  toFun := dotDual
  invFun L i := L (Pi.single i 1)
  map_add' r₁ r₂ := by ext v; simp [add_dotProduct]
  map_smul' c r := by ext v; simp [smul_dotProduct]
  left_inv r := by ext i; simp
  right_inv L := by
    ext v
    have hv : v = ∑ i : ι, v i • Pi.single i (1 : ℝ) := by
      ext j; simp [Finset.sum_apply, Pi.single_apply]
    conv_rhs => rw [hv, map_sum]
    simp only [map_smul, smul_eq_mul, dotDual_apply, dotProduct]
    refine Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

lemma fderiv_dotDual_add_const {ι : Type*} [Fintype ι] (r : ι → ℝ) (c : ℝ) (v : ι → ℝ) :
    fderiv ℝ (fun w : ι → ℝ ↦ r ⬝ᵥ w + c) v = dotDual r :=
  ((dotDual r).hasFDerivAt.add_const c).fderiv

lemma fderiv_matrix_mulVec_add_const {α ι : Type*} [Fintype ι]
    (M : Matrix α ι ℝ) (c : α → ℝ) (j : α) (v : ι → ℝ) :
    fderiv ℝ (fun w : ι → ℝ ↦ (M *ᵥ w + c) j) v = dotDual (M j) := by
  have heq : (fun w : ι → ℝ ↦ (M *ᵥ w + c) j) = fun w : ι → ℝ ↦ M j ⬝ᵥ w + c j := rfl
  rw [heq]
  exact fderiv_dotDual_add_const (M j) (c j) v

/-- Fréchet derivative of `P.toCompactMPEC.obj` at `v`. -/
@[simp] lemma fderiv_toCompactMPEC_obj (P : SVCProblem K n m1 m2) (v : MPECVar K n m1 m2) :
    fderiv ℝ P.toCompactMPEC.obj v = dotDual (compactVecM K n m1 m2) := by
  have h0 : P.toCompactMPEC.obj = fun w ↦ compactVecM K n m1 m2 ⬝ᵥ w + 0 := by
    ext w; simp [SVCProblem.toCompactMPEC]
  rw [h0]
  exact fderiv_dotDual_add_const _ 0 v

/-- Fréchet derivative of `P.toCompactMPEC.ineqCon j` at `v`. -/
@[simp] lemma fderiv_toCompactMPEC_ineqCon (P : SVCProblem K n m1 m2) (j : MPECIneqIdx n)
    (v : MPECVar K n m1 m2) :
    fderiv ℝ (P.toCompactMPEC.ineqCon j) v = dotDual (compactMatR K n m1 m2 j) :=
  fderiv_matrix_mulVec_add_const (compactMatR K n m1 m2) P.compactVecB j v

/-- Fréchet derivative of `P.toCompactMPEC.compG i` at `v`. -/
@[simp] lemma fderiv_toCompactMPEC_compG (P : SVCProblem K n m1 m2) (i : MPECCompIdx K n m1 m2)
    (v : MPECVar K n m1 m2) :
    fderiv ℝ (P.toCompactMPEC.compG i) v = dotDual (P.compactMatP i) :=
  fderiv_matrix_mulVec_add_const P.compactMatP (compactVecA K n m1 m2) i v

/-- Fréchet derivative of `P.toCompactMPEC.compH i` at `v`. -/
@[simp] lemma fderiv_toCompactMPEC_compH (P : SVCProblem K n m1 m2) (i : MPECCompIdx K n m1 m2)
    (v : MPECVar K n m1 m2) :
    fderiv ℝ (P.toCompactMPEC.compH i) v = dotDual (compactMatQ K n m1 m2 i) := by
  have h0 : P.toCompactMPEC.compH i =
      fun w ↦ (compactMatQ K n m1 m2 *ᵥ w + (0 : MPECCompIdx K n m1 m2 → ℝ)) i := by
    ext w; simp [SVCProblem.toCompactMPEC]
  rw [h0]
  exact fderiv_matrix_mulVec_add_const (compactMatQ K n m1 m2) 0 i v

/-- `P.toCompactMPEC.obj` is affine with derivative `dotDual (compactVecM ...)`. -/
lemma toCompactMPEC_obj_sub (P : SVCProblem K n m1 m2) (x y : MPECVar K n m1 m2) :
    P.toCompactMPEC.obj x - P.toCompactMPEC.obj y = dotDual (compactVecM K n m1 m2) (x - y) := by
  simp [SVCProblem.toCompactMPEC, dotProduct_sub]

/-- `P.toCompactMPEC.ineqCon j` is affine with derivative `dotDual (compactMatR ... j)`. -/
lemma toCompactMPEC_ineqCon_sub (P : SVCProblem K n m1 m2) (j : MPECIneqIdx n)
    (x y : MPECVar K n m1 m2) :
    P.toCompactMPEC.ineqCon j x - P.toCompactMPEC.ineqCon j y =
      dotDual (compactMatR K n m1 m2 j) (x - y) := by
  simp [SVCProblem.toCompactMPEC, Matrix.mulVec, dotProduct_sub]

/-- `P.toCompactMPEC.compG i` is affine with derivative `dotDual (P.compactMatP i)`. -/
lemma toCompactMPEC_compG_sub (P : SVCProblem K n m1 m2) (i : MPECCompIdx K n m1 m2)
    (x y : MPECVar K n m1 m2) :
    P.toCompactMPEC.compG i x - P.toCompactMPEC.compG i y = dotDual (P.compactMatP i) (x - y) := by
  simp [SVCProblem.toCompactMPEC, Matrix.mulVec, dotProduct_sub]

/-- `P.toCompactMPEC.compH i` is affine with derivative `dotDual (compactMatQ ... i)`. -/
lemma toCompactMPEC_compH_sub (P : SVCProblem K n m1 m2) (i : MPECCompIdx K n m1 m2)
    (x y : MPECVar K n m1 m2) :
    P.toCompactMPEC.compH i x - P.toCompactMPEC.compH i y =
      dotDual (compactMatQ K n m1 m2 i) (x - y) := by
  simp [SVCProblem.toCompactMPEC, Matrix.mulVec, dotProduct_sub]

end CompactAPI

end CompactData

/-! ### 5. Equivalence `(MPEC1) ↔ (MPEC) ↔ (compact)` -/

section Equivalence

variable {K n m1 m2 : ℕ}

/-- Matrix-form `(MPEC)` feasibility in terms of `matA`, `matB`, and `matEK`. -/
def SVCProblem.IsMPECMatrixFeasible (P : SVCProblem K n m1 m2) (v : MPECVar K n m1 m2) : Prop :=
  P.IsHyperparamFeasible v.C v.wbar ∧
  (∀ t i, 0 ≤ v (.zeta t i) ∧
    0 ≤ ((P.matA * (P.matB)ᵀ) *ᵥ (fun p : Fin K × Fin m2 ↦ v.alpha p.1 p.2) +
      P.matA *ᵥ (fun p : Fin K × Fin n ↦ v.beta p.1 p.2) -
      P.matA *ᵥ (fun p : Fin K × Fin n ↦ v.gamma p.1 p.2)) (t, i) +
      v (.z t i) ∧
    v (.zeta t i) * (((P.matA * (P.matB)ᵀ) *ᵥ (fun p : Fin K × Fin m2 ↦ v.alpha p.1 p.2) +
      P.matA *ᵥ (fun p : Fin K × Fin n ↦ v.beta p.1 p.2) -
      P.matA *ᵥ (fun p : Fin K × Fin n ↦ v.gamma p.1 p.2)) (t, i) +
      v (.z t i)) = 0) ∧
  (∀ t i, 0 ≤ v (.z t i) ∧ 0 ≤ 1 - v (.zeta t i) ∧ v (.z t i) * (1 - v (.zeta t i)) = 0) ∧
  (∀ t i, 0 ≤ v (.alpha t i) ∧
    0 ≤ ((P.matB * (P.matB)ᵀ) *ᵥ (fun p : Fin K × Fin m2 ↦ v.alpha p.1 p.2) +
      P.matB *ᵥ (fun p : Fin K × Fin n ↦ v.beta p.1 p.2) -
      P.matB *ᵥ (fun p : Fin K × Fin n ↦ v.gamma p.1 p.2)) (t, i) -
      1 + v (.xi t i) ∧
    v (.alpha t i) * (((P.matB * (P.matB)ᵀ) *ᵥ (fun p : Fin K × Fin m2 ↦ v.alpha p.1 p.2) +
      P.matB *ᵥ (fun p : Fin K × Fin n ↦ v.beta p.1 p.2) -
      P.matB *ᵥ (fun p : Fin K × Fin n ↦ v.gamma p.1 p.2)) (t, i) -
      1 + v (.xi t i)) = 0) ∧
  (∀ t i, 0 ≤ v (.xi t i) ∧ 0 ≤ v .C - v (.alpha t i) ∧
    v (.xi t i) * (v .C - v (.alpha t i)) = 0) ∧
  (∀ t j, 0 ≤ v (.beta t j) ∧
    0 ≤ ((P.matB)ᵀ *ᵥ (fun p : Fin K × Fin m2 ↦ v.alpha p.1 p.2) +
      (fun p : Fin K × Fin n ↦ v.beta p.1 p.2) -
      (fun p : Fin K × Fin n ↦ v.gamma p.1 p.2)) (t, j) + (matEK K n *ᵥ v.wbar) (t, j) ∧
    v (.beta t j) * (((P.matB)ᵀ *ᵥ (fun p : Fin K × Fin m2 ↦ v.alpha p.1 p.2) +
      (fun p : Fin K × Fin n ↦ v.beta p.1 p.2) -
      (fun p : Fin K × Fin n ↦ v.gamma p.1 p.2)) (t, j) +
      (matEK K n *ᵥ v.wbar) (t, j)) = 0) ∧
  (∀ t j, 0 ≤ v (.gamma t j) ∧
    0 ≤ -((P.matB)ᵀ *ᵥ (fun p : Fin K × Fin m2 ↦ v.alpha p.1 p.2)) (t, j) -
      v (.beta t j) + v (.gamma t j) + (matEK K n *ᵥ v.wbar) (t, j) ∧
    v (.gamma t j) * (-((P.matB)ᵀ *ᵥ (fun p : Fin K × Fin m2 ↦ v.alpha p.1 p.2)) (t, j) -
      v (.beta t j) + v (.gamma t j) + (matEK K n *ᵥ v.wbar) (t, j)) = 0)

/-- Exact equivalence between expanded `(MPEC1)` feasibility and matrix `(MPEC)` feasibility. -/
theorem isMPEC1Feasible_iff_isMPECMatrixFeasible (P : SVCProblem K n m1 m2)
    (v : MPECVar K n m1 m2) :
    (fromMPECVar v).IsFeasible P ↔ P.IsMPECMatrixFeasible v := by
  rw [mpec1Point_isFeasible_iff, SVCProblem.isMPEC1Feasible_iff_constraints]
  simp only [fromMPECVar_C, fromMPECVar_wbar, fromMPECVar_zeta, fromMPECVar_z, fromMPECVar_alpha,
    fromMPECVar_xi, fromMPECVar_beta, fromMPECVar_gamma, SVCProblem.IsMPECMatrixFeasible,
    SVCProblem.isHyperparamFeasible_iff, MPECVar.C_eq, MPECVar.wbar_apply,
    SVCProblem.matA_matB_transpose_action, SVCProblem.matB_matB_transpose_action,
    matEK_mulVec_apply]
  simp_rw [SVCProblem.matB_transpose_mulVec_add_sub]
  simp only [MPECVar.alpha_apply]
  have h1 : ∀ t j,
      -((P.matB)ᵀ *ᵥ (fun p : Fin K × Fin m2 ↦ v (.alpha p.1 p.2))) (t, j) -
        v (.beta t j) + v (.gamma t j) + v (.wbar j) =
      -P.wHat t (fun i ↦ v (.alpha t i)) (fun j ↦ v (.beta t j))
        (fun j ↦ v (.gamma t j)) j + v (.wbar j) := fun t j ↦ by
    change -((P.matB)ᵀ *ᵥ (fun p : Fin K × Fin m2 ↦ v (.alpha p.1 p.2))) (t, j) -
      v (.beta t j) + v (.gamma t j) + v (.wbar j) =
      -P.wHat t (v.alpha t) (v.beta t) (v.gamma t) j + v (.wbar j)
    have h := P.matB_transpose_mulVec_add_sub v t j
    rw [Pi.sub_apply, Pi.add_apply] at h
    simp only [MPECVar.alpha_apply, MPECVar.beta_apply, MPECVar.gamma_apply] at h
    linarith
  simp_rw [h1]
  rfl

/-- Exact equivalence between matrix `(MPEC)` feasibility and `Optimization.MPEC.IsFeasible` on
`P.toCompactMPEC`. -/
theorem isMPECMatrixFeasible_iff_toCompactMPEC_isFeasible (P : SVCProblem K n m1 m2)
    (v : MPECVar K n m1 m2) :
    P.IsMPECMatrixFeasible v ↔ P.toCompactMPEC.IsFeasible v := by
  rw [Optimization.MPEC.isFeasible_iff, SVCProblem.IsMPECMatrixFeasible,
    SVCProblem.isHyperparamFeasible_iff]
  have hineq : (P.cLb ≤ v .C ∧ v .C ≤ P.cUb ∧ ∀ j, P.wbarLb j ≤ v (.wbar j) ∧
      v (.wbar j) ≤ P.wbarUb j) ↔ ∀ j : MPECIneqIdx n, 0 ≤ P.toCompactMPEC.ineqCon j v := by
    constructor
    · rintro ⟨hc1, hc2, hw⟩ j
      cases j with
      | cUpper => simp; linarith
      | cLower => simp; linarith
      | wbarUpper j => simp; linarith [(hw j).2]
      | wbarLower j => simp; linarith [(hw j).1]
    · intro h
      refine ⟨?_, ?_, fun j ↦ ⟨?_, ?_⟩⟩
      · have := h .cLower; simp at this; linarith
      · have := h .cUpper; simp at this; linarith
      · have := h (.wbarLower j); simp at this; linarith
      · have := h (.wbarUpper j); simp at this; linarith
  have hcomp :
      ((∀ t i, 0 ≤ v (.zeta t i) ∧
        0 ≤ ((P.matA * (P.matB)ᵀ) *ᵥ (fun p : Fin K × Fin m2 ↦ v.alpha p.1 p.2) +
          P.matA *ᵥ (fun p : Fin K × Fin n ↦ v.beta p.1 p.2) -
          P.matA *ᵥ (fun p : Fin K × Fin n ↦ v.gamma p.1 p.2)) (t, i) +
          v (.z t i) ∧
        v (.zeta t i) * (((P.matA * (P.matB)ᵀ) *ᵥ (fun p : Fin K × Fin m2 ↦ v.alpha p.1 p.2) +
          P.matA *ᵥ (fun p : Fin K × Fin n ↦ v.beta p.1 p.2) -
          P.matA *ᵥ (fun p : Fin K × Fin n ↦ v.gamma p.1 p.2)) (t, i) +
          v (.z t i)) = 0) ∧
      (∀ t i, 0 ≤ v (.z t i) ∧ 0 ≤ 1 - v (.zeta t i) ∧ v (.z t i) * (1 - v (.zeta t i)) = 0) ∧
      (∀ t i, 0 ≤ v (.alpha t i) ∧
        0 ≤ ((P.matB * (P.matB)ᵀ) *ᵥ (fun p : Fin K × Fin m2 ↦ v.alpha p.1 p.2) +
          P.matB *ᵥ (fun p : Fin K × Fin n ↦ v.beta p.1 p.2) -
          P.matB *ᵥ (fun p : Fin K × Fin n ↦ v.gamma p.1 p.2)) (t, i) -
          1 + v (.xi t i) ∧
        v (.alpha t i) * (((P.matB * (P.matB)ᵀ) *ᵥ (fun p : Fin K × Fin m2 ↦ v.alpha p.1 p.2) +
          P.matB *ᵥ (fun p : Fin K × Fin n ↦ v.beta p.1 p.2) -
          P.matB *ᵥ (fun p : Fin K × Fin n ↦ v.gamma p.1 p.2)) (t, i) -
          1 + v (.xi t i)) = 0) ∧
      (∀ t i, 0 ≤ v (.xi t i) ∧ 0 ≤ v .C - v (.alpha t i) ∧
        v (.xi t i) * (v .C - v (.alpha t i)) = 0) ∧
      (∀ t j, 0 ≤ v (.beta t j) ∧
        0 ≤ ((P.matB)ᵀ *ᵥ (fun p : Fin K × Fin m2 ↦ v.alpha p.1 p.2) +
          (fun p : Fin K × Fin n ↦ v.beta p.1 p.2) -
          (fun p : Fin K × Fin n ↦ v.gamma p.1 p.2)) (t, j) + (matEK K n *ᵥ v.wbar) (t, j) ∧
        v (.beta t j) * (((P.matB)ᵀ *ᵥ (fun p : Fin K × Fin m2 ↦ v.alpha p.1 p.2) +
          (fun p : Fin K × Fin n ↦ v.beta p.1 p.2) -
          (fun p : Fin K × Fin n ↦ v.gamma p.1 p.2)) (t, j) +
          (matEK K n *ᵥ v.wbar) (t, j)) = 0) ∧
      (∀ t j, 0 ≤ v (.gamma t j) ∧
        0 ≤ -((P.matB)ᵀ *ᵥ (fun p : Fin K × Fin m2 ↦ v.alpha p.1 p.2)) (t, j) -
          v (.beta t j) + v (.gamma t j) + (matEK K n *ᵥ v.wbar) (t, j) ∧
        v (.gamma t j) * (-((P.matB)ᵀ *ᵥ (fun p : Fin K × Fin m2 ↦ v.alpha p.1 p.2)) (t, j) -
          v (.beta t j) + v (.gamma t j) + (matEK K n *ᵥ v.wbar) (t, j)) = 0)) ↔
      ((∀ i, 0 ≤ P.toCompactMPEC.compG i v) ∧ (∀ i, 0 ≤ P.toCompactMPEC.compH i v) ∧
        (∀ i, P.toCompactMPEC.compG i v * P.toCompactMPEC.compH i v = 0)) := by
    simp only [SVCProblem.matA_matB_transpose_action, SVCProblem.matB_matB_transpose_action,
      matEK_mulVec_apply, MPECVar.wbar_apply]
    simp_rw [SVCProblem.matB_transpose_mulVec_add_sub]
    constructor
    · rintro ⟨h1, h2, h3, h4, h5, h6⟩
      refine ⟨fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_⟩
      · cases i with
        | part1 t i => simpa using (h1 t i).2.1
        | part2 t i => simpa using (h2 t i).2.1
        | part3 t i => simpa using (h3 t i).2.1
        | part4 t i => simpa using (h4 t i).2.1
        | part5 t j => simpa using (h5 t j).2.1
        | part6 t j =>
          have hsub := P.matB_transpose_mulVec_add_sub v t j
          rw [Pi.sub_apply, Pi.add_apply] at hsub
          simp only [MPECVar.beta_apply, MPECVar.gamma_apply] at hsub
          simp only [toCompactMPEC_compG_part6]
          linarith [(h6 t j).2.1]
      · cases i with
        | part1 t i => simpa using (h1 t i).1
        | part2 t i => simpa using (h2 t i).1
        | part3 t i => simpa using (h3 t i).1
        | part4 t i => simpa using (h4 t i).1
        | part5 t j => simpa using (h5 t j).1
        | part6 t j => simpa using (h6 t j).1
      · cases i with
        | part1 t i => simp only [toCompactMPEC_compG_part1, toCompactMPEC_compH_part1]
                       rw [mul_comm]; exact (h1 t i).2.2
        | part2 t i => simp only [toCompactMPEC_compG_part2, toCompactMPEC_compH_part2]
                       rw [mul_comm]; exact (h2 t i).2.2
        | part3 t i => simp only [toCompactMPEC_compG_part3, toCompactMPEC_compH_part3]
                       rw [mul_comm]; exact (h3 t i).2.2
        | part4 t i => simp only [toCompactMPEC_compG_part4, toCompactMPEC_compH_part4]
                       rw [mul_comm]; exact (h4 t i).2.2
        | part5 t j => simp only [toCompactMPEC_compG_part5, toCompactMPEC_compH_part5]
                       rw [mul_comm]; exact (h5 t j).2.2
        | part6 t j =>
          have hsub := P.matB_transpose_mulVec_add_sub v t j
          rw [Pi.sub_apply, Pi.add_apply] at hsub
          simp only [MPECVar.beta_apply, MPECVar.gamma_apply] at hsub
          simp only [toCompactMPEC_compG_part6, toCompactMPEC_compH_part6]
          rw [mul_comm]
          convert (h6 t j).2.2 using 2
          linarith
    · rintro ⟨hG, hH, hGH⟩
      have hp1 : ∀ t i, 0 ≤ v (.zeta t i) ∧
          0 ≤ P.yVal t i * (P.xVal t i ⬝ᵥ P.wHat t (v.alpha t) (v.beta t) (v.gamma t)) +
            v (.z t i) ∧
          v (.zeta t i) *
            (P.yVal t i * (P.xVal t i ⬝ᵥ P.wHat t (v.alpha t) (v.beta t) (v.gamma t)) +
              v (.z t i)) = 0 := fun t i ↦ by
        refine ⟨by simpa using hH (.part1 t i), by simpa using hG (.part1 t i), ?_⟩
        simpa [mul_comm] using hGH (.part1 t i)
      have hp2 : ∀ t i, 0 ≤ v (.z t i) ∧ 0 ≤ 1 - v (.zeta t i) ∧
          v (.z t i) * (1 - v (.zeta t i)) = 0 := fun t i ↦
        ⟨by simpa using hH (.part2 t i), by simpa using hG (.part2 t i),
          by simpa [mul_comm] using hGH (.part2 t i)⟩
      have hp3 : ∀ t i, 0 ≤ v (.alpha t i) ∧
          0 ≤ P.yTrain t i * (P.xTrain t i ⬝ᵥ P.wHat t (v.alpha t) (v.beta t) (v.gamma t)) -
            1 + v (.xi t i) ∧
          v (.alpha t i) *
            (P.yTrain t i * (P.xTrain t i ⬝ᵥ P.wHat t (v.alpha t) (v.beta t) (v.gamma t)) -
              1 + v (.xi t i)) = 0 :=
        fun t i ↦ ⟨by simpa using hH (.part3 t i), by simpa using hG (.part3 t i),
          by simpa [mul_comm] using hGH (.part3 t i)⟩
      have hp4 : ∀ t i, 0 ≤ v (.xi t i) ∧ 0 ≤ v .C - v (.alpha t i) ∧
          v (.xi t i) * (v .C - v (.alpha t i)) = 0 := fun t i ↦
        ⟨by simpa using hH (.part4 t i), by simpa using hG (.part4 t i),
          by simpa [mul_comm] using hGH (.part4 t i)⟩
      have hp5 : ∀ t j, 0 ≤ v (.beta t j) ∧
          0 ≤ P.wHat t (v.alpha t) (v.beta t) (v.gamma t) j + v (.wbar j) ∧
          v (.beta t j) * (P.wHat t (v.alpha t) (v.beta t) (v.gamma t) j + v (.wbar j)) = 0 :=
        fun t j ↦ ⟨by simpa using hH (.part5 t j), by simpa using hG (.part5 t j),
          by simpa [mul_comm] using hGH (.part5 t j)⟩
      have hp6 : ∀ t j, 0 ≤ v (.gamma t j) ∧
          0 ≤ -((P.matB)ᵀ *ᵥ (fun p : Fin K × Fin m2 ↦ v.alpha p.1 p.2)) (t, j) -
            v (.beta t j) + v (.gamma t j) + v (.wbar j) ∧
          v (.gamma t j) * (-((P.matB)ᵀ *ᵥ (fun p : Fin K × Fin m2 ↦ v.alpha p.1 p.2)) (t, j) -
            v (.beta t j) + v (.gamma t j) + v (.wbar j)) = 0 := fun t j ↦ by
        have hsub := P.matB_transpose_mulVec_add_sub v t j
        rw [Pi.sub_apply, Pi.add_apply] at hsub
        simp only [MPECVar.beta_apply, MPECVar.gamma_apply] at hsub
        have hG6 := hG (.part6 t j)
        have hGH6 := hGH (.part6 t j)
        simp only [toCompactMPEC_compG_part6, toCompactMPEC_compH_part6] at hG6 hGH6
        refine ⟨by simpa using hH (.part6 t j), by linarith, ?_⟩
        convert Eq.trans (mul_comm _ _) hGH6 using 2
        linarith
      exact ⟨hp1, hp2, hp3, hp4, hp5, hp6⟩
  exact and_congr hineq hcomp

/-- Exact equivalence between expanded `(MPEC1)` feasibility and compact MPEC feasibility
`P.toCompactMPEC.IsFeasible v`. -/
theorem isMPEC1Feasible_iff_toCompactMPEC_isFeasible (P : SVCProblem K n m1 m2)
    (v : MPECVar K n m1 m2) :
    (fromMPECVar v).IsFeasible P ↔ P.toCompactMPEC.IsFeasible v :=
  (isMPEC1Feasible_iff_isMPECMatrixFeasible P v).trans
    (isMPECMatrixFeasible_iff_toCompactMPEC_isFeasible P v)

lemma mpec1Point_obj_def (P : SVCProblem K n m1 m2) (p : MPEC1Point K n m1 m2) :
    p.obj P = P.mpec1Obj p.ζ := rfl

/-- Objective values of `(MPEC1)` and `(compact)` agree identically under `fromMPECVar`. -/
theorem toCompactMPEC_obj_eq_mpec1Point_obj (P : SVCProblem K n m1 m2)
    (v : MPECVar K n m1 m2) :
    P.toCompactMPEC.obj v = (fromMPECVar v).obj P := by
  rw [toCompactMPEC_obj_apply, mpec1Point_obj_def, SVCProblem.mpec1Obj_def]
  rfl

/-- Exact global optimality equivalence between `(MPEC1)` and the compact MPEC `(compact)`. -/
theorem isMPEC1Opt_iff_toCompactMPEC_isOpt (P : SVCProblem K n m1 m2) (p : MPEC1Point K n m1 m2) :
    P.IsMPEC1Opt p.C p.wbar p.ζ p.z p.α p.ξ p.β p.γ ↔
      P.toCompactMPEC.IsFeasible (toMPECVar p) ∧
        ∀ v, P.toCompactMPEC.IsFeasible v →
          P.toCompactMPEC.obj (toMPECVar p) ≤ P.toCompactMPEC.obj v := by
  rw [SVCProblem.isMPEC1Opt_iff]
  have hp : p = fromMPECVar (toMPECVar p) := (fromMPECVar_toMPECVar p).symm
  constructor
  · rintro ⟨hfeas, hopt⟩
    refine ⟨(isMPEC1Feasible_iff_toCompactMPEC_isFeasible P (toMPECVar p)).mp
        (by rw [← hp]; exact hfeas), fun v hv ↦ ?_⟩
    have hv' := (isMPEC1Feasible_iff_toCompactMPEC_isFeasible P v).mpr hv
    rw [toCompactMPEC_obj_eq_mpec1Point_obj, toCompactMPEC_obj_eq_mpec1Point_obj, ← hp]
    exact hopt _ _ _ _ _ _ _ _ hv'
  · rintro ⟨hfeas, hopt⟩
    refine ⟨?_, fun C' wbar' ζ' z' α' ξ' β' γ' hfeas' ↦ ?_⟩
    · have hf := (isMPEC1Feasible_iff_toCompactMPEC_isFeasible P (toMPECVar p)).mpr hfeas
      rw [mpec1Point_isFeasible_iff, fromMPECVar_toMPECVar] at hf
      exact hf
    · let q : MPEC1Point K n m1 m2 := ⟨C', wbar', ζ', z', α', ξ', β', γ'⟩
      have hq : P.toCompactMPEC.IsFeasible (toMPECVar q) := by
        rw [← isMPEC1Feasible_iff_toCompactMPEC_isFeasible, fromMPECVar_toMPECVar]
        exact hfeas'
      have h1 := hopt (toMPECVar q) hq
      simp only [toCompactMPEC_obj_eq_mpec1Point_obj, fromMPECVar_toMPECVar] at h1
      exact h1

end Equivalence

/-! ### 6. Witness on `(compact)` -/

section Witnesses

/-- Nontrivial feasible point for `P.toCompactMPEC` constructed from `(MPEC1)` (`K = 2, n = 2`). -/
theorem exists_nontrivial_compactMPEC_feasible :
    ∃ (P : SVCProblem 2 2 2 2) (v : MPECVar 2 2 2 2),
      P.toCompactMPEC.IsFeasible v ∧
      (∀ t i, P.xVal t i ⬝ᵥ P.wHat t (v.alpha t) (v.beta t) (v.gamma t) ≠ 0) ∧
      P.toCompactMPEC.obj v = 1 / 2 := by
  obtain ⟨P, C, wbar, ζ, z, α, ξ, β, γ, hfeas, hnb, hobj, _⟩ := exists_nontrivial_mpec1_witness
  let p : MPEC1Point 2 2 2 2 := ⟨C, wbar, ζ, z, α, ξ, β, γ⟩
  let v := toMPECVar p
  have hv_eq : fromMPECVar v = p := fromMPECVar_toMPECVar p
  have hfeas_v : P.toCompactMPEC.IsFeasible v := by
    rw [← isMPEC1Feasible_iff_toCompactMPEC_isFeasible, hv_eq]
    exact hfeas
  refine ⟨P, v, hfeas_v, hnb, ?_⟩
  rw [toCompactMPEC_obj_eq_mpec1Point_obj, hv_eq]
  exact hobj

end Witnesses

end Papers.arxiv_2312_10848
