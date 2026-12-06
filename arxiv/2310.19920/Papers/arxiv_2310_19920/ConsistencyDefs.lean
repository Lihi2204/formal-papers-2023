module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Atefeh Rajabalizadeh, Danial Davarnia,
   "Solving a Class of Cut-Generating Linear Programs via Machine Learning", arXiv:2310.19920,
   https://arxiv.org/abs/2310.19920v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.IntegerProgramming.Basic
public import PaperLib.Optimization.IntegerProgramming.BlockFixing
public import Mathlib.Data.EReal.Basic

import Mathlib.Tactic.Linarith

/-!
# Core Definitions for 0--1 LP-Consistency and Rank-`r` RLT Consistency CGLPs

Core mathematical carriers, definitions, and immediate simplification lemmas for Section 3 of
Atefeh Rajabalizadeh and Danial Davarnia, *Solving a Class of Cut-Generating Linear Programs via
Machine Learning* (`arXiv:2310.19920`, INFORMS Journal on Computing, 2023).

## Main declarations

- **0--1 Linear Systems & LP-Consistency**:
  `zeroOneSolSet`, `lpRelaxSet`, `HasUnitBounds`, `partialAssignSlice`, `IsBinaryAssign`,
  `IsLPConsistent`, `HasPartialLPConsistency`.
- **Rank-`r` RLT Linearization & Consistency CGLPs**:
  `RLTRowIdx`, `RLTProdIdx`, `rltMonomialEval`, `rltFactor`, `rltVarFactor`, `rltRowForm`,
  `rltMatI`, `rltMatUnfixed`, `rltMatBeta`, `rltRhs`, `rltLinearSet`, `rltProjSet`,
  `consistencyCglpCone`, `consistencyCglpVal`, `ineqConsistencyCglpCone`,
  `ineqConsistencyCglpVal`, `clausalValidCut`.

## Source correspondence

- `CGLP.tex` lines 604--623 (Section 3, Definitions 1--2)
- `CGLP.tex` lines 628--696 (Algorithm 1, Proposition 7 setup)

## Formalization Notes

None in definitions; `HasPartialLPConsistency` explicitly includes `0 < r ∧ r ≤ n - I.card` from
Definition 2 (`CGLP.tex:622`).
-/

public section

namespace Papers.arxiv_2310_19920

open Matrix Optimization

/-! ### Section 3: 0--1 Linear Programs, LP-Consistency, and RLT Linearization -/

section ConsistencyDefs

/-- Feasible 0--1 solution set `S = {α ∈ {0, 1}ⁿ | A α ≤ b}` (`CGLP.tex:604`). -/
def zeroOneSolSet {m : Type*} {n : ℕ} (A : Matrix m (Fin n) ℝ) (b : m → ℝ) :
    Set (Fin n → ℝ) :=
  {α | α ∈ A.halfspacePolyhedron b ∧ IsBinaryVec α}

lemma zeroOneSolSet_def {m : Type*} {n : ℕ} (A : Matrix m (Fin n) ℝ) (b : m → ℝ) :
    zeroOneSolSet A b = {α | α ∈ A.halfspacePolyhedron b ∧ IsBinaryVec α} := by rfl

@[simp, grind =]
lemma mem_zeroOneSolSet_iff {m : Type*} {n : ℕ}
    {A : Matrix m (Fin n) ℝ} {b : m → ℝ} {α : Fin n → ℝ} :
    α ∈ zeroOneSolSet A b ↔ A *ᵥ α ≤ b ∧ IsBinaryVec α := by
  simp [zeroOneSolSet_def]

/-- Linear-programming relaxation `S_LP = {α ∈ [0, 1]ⁿ | A α ≤ b}` of `zeroOneSolSet A b`
(`CGLP.tex:605`). -/
def lpRelaxSet {m : Type*} {n : ℕ} (A : Matrix m (Fin n) ℝ) (b : m → ℝ) :
    Set (Fin n → ℝ) :=
  {α | α ∈ A.halfspacePolyhedron b ∧ IsUnitIntervalVec α}

lemma lpRelaxSet_def {m : Type*} {n : ℕ} (A : Matrix m (Fin n) ℝ) (b : m → ℝ) :
    lpRelaxSet A b = {α | α ∈ A.halfspacePolyhedron b ∧ IsUnitIntervalVec α} := by rfl

@[simp, grind =]
lemma mem_lpRelaxSet_iff {m : Type*} {n : ℕ}
    {A : Matrix m (Fin n) ℝ} {b : m → ℝ} {α : Fin n → ℝ} :
    α ∈ lpRelaxSet A b ↔ A *ᵥ α ≤ b ∧ IsUnitIntervalVec α := by
  simp [lpRelaxSet_def]

lemma zeroOneSolSet_subset_lpRelaxSet {m : Type*} {n : ℕ}
    (A : Matrix m (Fin n) ℝ) (b : m → ℝ) :
    zeroOneSolSet A b ⊆ lpRelaxSet A b := by
  intro α hα
  rw [mem_zeroOneSolSet_iff] at hα
  rw [mem_lpRelaxSet_iff]
  exact ⟨hα.1, hα.2.isUnitIntervalVec⟩

/-- Predicate stating that the linear system `A α ≤ b` explicitly includes the variable bounds
`-α_k ≤ 0` and `α_k ≤ 1` for every coordinate `k ∈ {0, ..., n - 1}` (`CGLP.tex:644`). -/
def HasUnitBounds {m : Type*} {n : ℕ} (A : Matrix m (Fin n) ℝ) (b : m → ℝ) : Prop :=
  (∀ k : Fin n, ∃ i : m, A i = -Pi.single k (1 : ℝ) ∧ b i = 0) ∧
  (∀ k : Fin n, ∃ i : m, A i = Pi.single k (1 : ℝ) ∧ b i = 1)

lemma hasUnitBounds_def {m : Type*} {n : ℕ} (A : Matrix m (Fin n) ℝ) (b : m → ℝ) :
    HasUnitBounds A b =
      ((∀ k : Fin n, ∃ i : m, A i = -Pi.single k (1 : ℝ) ∧ b i = 0) ∧
      (∀ k : Fin n, ∃ i : m, A i = Pi.single k (1 : ℝ) ∧ b i = 1)) := by rfl

/-- When `A α ≤ b` includes the unit-interval bounds, `lpRelaxSet A b` coincides with the raw
halfspace polyhedron `{α | A α ≤ b}`. -/
theorem HasUnitBounds.lpRelaxSet_eq_halfspacePolyhedron {m : Type*} {n : ℕ}
    {A : Matrix m (Fin n) ℝ} {b : m → ℝ} (hbnd : HasUnitBounds A b) :
    lpRelaxSet A b = A.halfspacePolyhedron b := by
  rw [hasUnitBounds_def] at hbnd
  ext α
  simp only [mem_lpRelaxSet_iff, Matrix.mem_halfspacePolyhedron_iff, isUnitIntervalVec_iff,
    and_iff_left_iff_imp]
  intro hA k
  obtain ⟨i₀, hi₀A, hi₀b⟩ := hbnd.1 k
  obtain ⟨i₁, hi₁A, hi₁b⟩ := hbnd.2 k
  have h0 : A i₀ ⬝ᵥ α ≤ b i₀ := hA i₀
  have h1 : A i₁ ⬝ᵥ α ≤ b i₁ := hA i₁
  rw [hi₀A, hi₀b, neg_dotProduct, single_dotProduct, one_mul, neg_nonpos] at h0
  rw [hi₁A, hi₁b, single_dotProduct, one_mul] at h1
  exact ⟨h0, h1⟩

/-- Affine coordinate slice `{α ∈ ℝⁿ | α_J = v_J}` fixing coordinates in `J` (`CGLP.tex:606`). -/
def partialAssignSlice {n : ℕ} (J : Finset (Fin n)) (v : J → ℝ) : Set (Fin n → ℝ) :=
  {α | ∀ j : J, α j.1 = v j}

lemma partialAssignSlice_def {n : ℕ} (J : Finset (Fin n)) (v : J → ℝ) :
    partialAssignSlice J v = {α | ∀ j : J, α j.1 = v j} := by rfl

@[simp, grind =]
lemma mem_partialAssignSlice_iff {n : ℕ} {J : Finset (Fin n)} {v : J → ℝ} {α : Fin n → ℝ} :
    α ∈ partialAssignSlice J v ↔ ∀ j : J, α j.1 = v j := by rfl

/-- A partial assignment `v : J → ℝ` is a 0--1 assignment if `v j ∈ {0, 1}` for all `j ∈ J`
(`CGLP.tex:607`). -/
def IsBinaryAssign {n : ℕ} {J : Finset (Fin n)} (v : J → ℝ) : Prop :=
  ∀ j : J, IsBinary (v j)

lemma isBinaryAssign_def {n : ℕ} {J : Finset (Fin n)} (v : J → ℝ) :
    IsBinaryAssign v = ∀ j : J, IsBinary (v j) := by rfl

@[simp, grind =]
lemma isBinaryAssign_iff {n : ℕ} {J : Finset (Fin n)} {v : J → ℝ} :
    IsBinaryAssign v ↔ ∀ j : J, IsBinary (v j) := by rfl

/-- *LP-consistency* of a formulated 0--1 set `S = {α ∈ {0, 1}ⁿ | A α ≤ b}`: every 0--1 partial
assignment `α_J = v_J` compatible with `S_LP` extends to a full feasible 0--1 solution in `S`
(Definition 1, `CGLP.tex:611-613`). -/
def IsLPConsistent {m : Type*} {n : ℕ} (A : Matrix m (Fin n) ℝ) (b : m → ℝ) : Prop :=
  ∀ (J : Finset (Fin n)) (v : J → ℝ), IsBinaryAssign v →
    (lpRelaxSet A b ∩ partialAssignSlice J v).Nonempty →
    (zeroOneSolSet A b ∩ partialAssignSlice J v).Nonempty

lemma isLPConsistent_def {m : Type*} {n : ℕ} (A : Matrix m (Fin n) ℝ) (b : m → ℝ) :
    IsLPConsistent A b =
      ∀ (J : Finset (Fin n)) (v : J → ℝ), IsBinaryAssign v →
        (lpRelaxSet A b ∩ partialAssignSlice J v).Nonempty →
        (zeroOneSolSet A b ∩ partialAssignSlice J v).Nonempty := by rfl

/-- *Partial LP-consistency of rank `r` over `I`* (`0 < r ≤ n - |I|`) for a formulated 0--1 set
`S = {α ∈ {0, 1}ⁿ | A α ≤ b}` (Definition 2,
`CGLP.tex:620-623`). -/
def HasPartialLPConsistency {m : Type*} {n : ℕ}
    (A : Matrix m (Fin n) ℝ) (b : m → ℝ) (I : Finset (Fin n)) (r : ℕ) : Prop :=
  0 < r ∧ r ≤ n - I.card ∧
  ∀ (vI : I → ℝ), IsBinaryAssign vI →
    (lpRelaxSet A b ∩ partialAssignSlice I vI).Nonempty →
    ∀ J : Finset (Fin n), Disjoint J I → J.card = r →
      ∃ vJ : J → ℝ, IsBinaryAssign vJ ∧
        (lpRelaxSet A b ∩ partialAssignSlice I vI ∩ partialAssignSlice J vJ).Nonempty

lemma hasPartialLPConsistency_def {m : Type*} {n : ℕ}
    (A : Matrix m (Fin n) ℝ) (b : m → ℝ) (I : Finset (Fin n)) (r : ℕ) :
    HasPartialLPConsistency A b I r =
      (0 < r ∧ r ≤ n - I.card ∧
      ∀ (vI : I → ℝ), IsBinaryAssign vI →
        (lpRelaxSet A b ∩ partialAssignSlice I vI).Nonempty →
        ∀ J : Finset (Fin n), Disjoint J I → J.card = r →
          ∃ vJ : J → ℝ, IsBinaryAssign vJ ∧
            (lpRelaxSet A b ∩ partialAssignSlice I vI ∩ partialAssignSlice J vJ).Nonempty) := by
  rfl

/-- Row index type `(i₀, J, J₁)` for the rank-`r` RLT augmented system generated in Step 2 of
Algorithm 1 (`CGLP.tex:635`), ranging over rows `i₀ : m`,
subsets `J ⊆ N` with `|J| = r`, and subsets `J₁ ⊆ J`. -/
abbrev RLTRowIdx (m : Type*) (n r : ℕ) : Type _ :=
  m × Σ J : {S : Finset (Fin n) // S.card = r}, {S : Finset (Fin n) // S ⊆ J.1}

/-- Index type `{K ⊆ N | 2 ≤ |K| ≤ r + 1}` of linearized multilinear product variables `β_K` in
Step 3 of Algorithm 1 (`CGLP.tex:636`). -/
abbrev RLTProdIdx (n r : ℕ) : Type :=
  {K : Finset (Fin n) // 2 ≤ K.card ∧ K.card ≤ r + 1}

/-- Evaluation of any squarefree monomial `K ⊆ N` at partitioned variables `(α_I, α_{N \ I}, β)`
after multilinearization (`∅ ↦ 1`, `{k} ↦ α_k`, `|K| ≥ 2 ↦ β_K`, `CGLP.tex:636`). -/
noncomputable def rltMonomialEval {n r : ℕ} (I : Finset (Fin n))
    (αI : I → ℝ) (αUnfixed : {k : Fin n // k ∉ I} → ℝ) (β : RLTProdIdx n r → ℝ)
    (K : Finset (Fin n)) : ℝ :=
  if h0 : K.card = 0 then 1
  else if h1 : K.card = 1 then
    let k : Fin n := (Finset.card_eq_one.mp h1).choose
    if hkI : k ∈ I then αI ⟨k, hkI⟩ else αUnfixed ⟨k, hkI⟩
  else if hle : K.card ≤ r + 1 then
    β ⟨K, ⟨by omega, hle⟩⟩
  else 0

lemma rltMonomialEval_def {n r : ℕ} (I : Finset (Fin n))
    (αI : I → ℝ) (αUnfixed : {k : Fin n // k ∉ I} → ℝ) (β : RLTProdIdx n r → ℝ)
    (K : Finset (Fin n)) :
    rltMonomialEval I αI αUnfixed β K =
      if h0 : K.card = 0 then 1
      else if h1 : K.card = 1 then
        let k : Fin n := (Finset.card_eq_one.mp h1).choose
        if hkI : k ∈ I then αI ⟨k, hkI⟩ else αUnfixed ⟨k, hkI⟩
      else if hle : K.card ≤ r + 1 then
        β ⟨K, ⟨by omega, hle⟩⟩
      else 0 := by rfl

@[simp]
lemma rltMonomialEval_empty {n r : ℕ} (I : Finset (Fin n))
    (αI : I → ℝ) (αUnfixed : {k : Fin n // k ∉ I} → ℝ) (β : RLTProdIdx n r → ℝ) :
    rltMonomialEval I αI αUnfixed β ∅ = 1 := by
  simp [rltMonomialEval]

lemma rltMonomialEval_singleton_of_mem {n r : ℕ} {I : Finset (Fin n)}
    (αI : I → ℝ) (αUnfixed : {k : Fin n // k ∉ I} → ℝ) (β : RLTProdIdx n r → ℝ)
    {k : Fin n} (hk : k ∈ I) :
    rltMonomialEval I αI αUnfixed β {k} = αI ⟨k, hk⟩ := by
  unfold rltMonomialEval
  have h1 : ({k} : Finset (Fin n)).card = 1 := Finset.card_singleton k
  have hchoose : (Finset.card_eq_one.mp h1).choose = k :=
    Finset.singleton_injective (Finset.card_eq_one.mp h1).choose_spec.symm
  rw [dite_eq_right (by simp), dite_eq_left h1]
  dsimp only
  simp_rw [hchoose]
  exact dite_eq_left hk

lemma rltMonomialEval_singleton_of_notMem {n r : ℕ} {I : Finset (Fin n)}
    (αI : I → ℝ) (αUnfixed : {k : Fin n // k ∉ I} → ℝ) (β : RLTProdIdx n r → ℝ)
    {k : Fin n} (hk : k ∉ I) :
    rltMonomialEval I αI αUnfixed β {k} = αUnfixed ⟨k, hk⟩ := by
  unfold rltMonomialEval
  have h1 : ({k} : Finset (Fin n)).card = 1 := Finset.card_singleton k
  have hchoose : (Finset.card_eq_one.mp h1).choose = k :=
    Finset.singleton_injective (Finset.card_eq_one.mp h1).choose_spec.symm
  rw [dite_eq_right (by simp), dite_eq_left h1]
  dsimp only
  simp_rw [hchoose]
  exact dite_eq_right hk

@[simp]
lemma rltMonomialEval_of_two_le {n r : ℕ} (I : Finset (Fin n))
    (αI : I → ℝ) (αUnfixed : {k : Fin n // k ∉ I} → ℝ) (β : RLTProdIdx n r → ℝ)
    (K : RLTProdIdx n r) :
    rltMonomialEval I αI αUnfixed β K.1 = β K := by
  have h0 : K.1.card ≠ 0 := by omega
  have h1 : K.1.card ≠ 1 := by omega
  simp [rltMonomialEval, h0, h1, K.2.2]

/-- Linearized evaluation of the RLT multiplier `∏_{j ∈ J₁} α_j ∏_{j ∈ J \ J₁} (1 - α_j)` on a
monomial functional `μ : Finset (Fin n) → ℝ` (`CGLP.tex:635-636`). -/
def rltFactor {n : ℕ} (J J₁ : Finset (Fin n)) (μ : Finset (Fin n) → ℝ) : ℝ :=
  ∑ T ∈ (J \ J₁).powerset, (-1 : ℝ) ^ T.card * μ (J₁ ∪ T)

lemma rltFactor_def {n : ℕ} (J J₁ : Finset (Fin n)) (μ : Finset (Fin n) → ℝ) :
    rltFactor J J₁ μ = ∑ T ∈ (J \ J₁).powerset, (-1 : ℝ) ^ T.card * μ (J₁ ∪ T) := by rfl

/-- Linearized evaluation of `α_k ∏_{j ∈ J₁} α_j ∏_{j ∈ J \ J₁} (1 - α_j)` after applying the
idempotence reduction `α_k² ↦ α_k` (`CGLP.tex:635-636`). -/
def rltVarFactor {n : ℕ} (k : Fin n) (J J₁ : Finset (Fin n)) (μ : Finset (Fin n) → ℝ) : ℝ :=
  ∑ T ∈ (J \ J₁).powerset, (-1 : ℝ) ^ T.card * μ (insert k (J₁ ∪ T))

lemma rltVarFactor_def {n : ℕ} (k : Fin n) (J J₁ : Finset (Fin n)) (μ : Finset (Fin n) → ℝ) :
    rltVarFactor k J J₁ μ =
      ∑ T ∈ (J \ J₁).powerset, (-1 : ℝ) ^ T.card * μ (insert k (J₁ ∪ T)) := by rfl

/-- Linearized left-hand side of `(A_{i₀} α - b_{i₀}) ∏_{j ∈ J₁} α_j ∏_{j ∈ J \ J₁} (1 - α_j)` on a
monomial functional `μ`, isolating homogeneous monomials (`μ ∅ = 0`) vs. the constant term. -/
def rltRowForm {m : Type*} {n : ℕ} (A : Matrix m (Fin n) ℝ) (b : m → ℝ)
    (i₀ : m) (J J₁ : Finset (Fin n)) (μ : Finset (Fin n) → ℝ) : ℝ :=
  (∑ k : Fin n, A i₀ k * rltVarFactor k J J₁ μ) - b i₀ * rltFactor J J₁ μ

lemma rltRowForm_def {m : Type*} {n : ℕ} (A : Matrix m (Fin n) ℝ) (b : m → ℝ)
    (i₀ : m) (J J₁ : Finset (Fin n)) (μ : Finset (Fin n) → ℝ) :
    rltRowForm A b i₀ J J₁ μ =
      (∑ k : Fin n, A i₀ k * rltVarFactor k J J₁ μ) - b i₀ * rltFactor J J₁ μ := by rfl

/-- Coefficient matrix `A_I` of fixed-candidate variables `α_I` in the lifted linear system
`R(S_LP) = {A_I α_I + A_J α_J + B β ≤ d}` (`CGLP.tex:646`). -/
def rltMatI {m : Type*} {n r : ℕ} (A : Matrix m (Fin n) ℝ) (b : m → ℝ) (I : Finset (Fin n)) :
    Matrix (RLTRowIdx m n r) I ℝ :=
  Matrix.of fun row i ↦
    rltRowForm A b row.1 row.2.1.1 row.2.2.1 (fun K ↦ if K = {i.1} then 1 else 0)

@[simp]
lemma rltMatI_apply {m : Type*} {n r : ℕ}
    (A : Matrix m (Fin n) ℝ) (b : m → ℝ) (I : Finset (Fin n))
    (row : RLTRowIdx m n r) (i : I) :
    rltMatI (r := r) A b I row i =
      rltRowForm A b row.1 row.2.1.1 row.2.2.1 (fun K ↦ if K = {i.1} then 1 else 0) := by rfl

/-- Coefficient matrix `A_J` of unfixed original variables `α_{N \ I}` in `R(S_LP)`
(`CGLP.tex:646`). -/
def rltMatUnfixed {m : Type*} {n r : ℕ}
    (A : Matrix m (Fin n) ℝ) (b : m → ℝ) (I : Finset (Fin n)) :
    Matrix (RLTRowIdx m n r) {k : Fin n // k ∉ I} ℝ :=
  Matrix.of fun row k ↦
    rltRowForm A b row.1 row.2.1.1 row.2.2.1 (fun K ↦ if K = {k.1} then 1 else 0)

@[simp]
lemma rltMatUnfixed_apply {m : Type*} {n r : ℕ}
    (A : Matrix m (Fin n) ℝ) (b : m → ℝ) (I : Finset (Fin n))
    (row : RLTRowIdx m n r) (k : {k : Fin n // k ∉ I}) :
    rltMatUnfixed (r := r) A b I row k =
      rltRowForm A b row.1 row.2.1.1 row.2.2.1 (fun K ↦ if K = {k.1} then 1 else 0) := by rfl

/-- Coefficient matrix `B` of multilinear product variables `β` in `R(S_LP)` (`CGLP.tex:646`). -/
def rltMatBeta {m : Type*} {n r : ℕ} (A : Matrix m (Fin n) ℝ) (b : m → ℝ) :
    Matrix (RLTRowIdx m n r) (RLTProdIdx n r) ℝ :=
  Matrix.of fun row K₀ ↦
    rltRowForm A b row.1 row.2.1.1 row.2.2.1 (fun K ↦ if K = K₀.1 then 1 else 0)

@[simp]
lemma rltMatBeta_apply {m : Type*} {n r : ℕ}
    (A : Matrix m (Fin n) ℝ) (b : m → ℝ)
    (row : RLTRowIdx m n r) (K₀ : RLTProdIdx n r) :
    rltMatBeta (r := r) A b row K₀ =
      rltRowForm A b row.1 row.2.1.1 row.2.2.1 (fun K ↦ if K = K₀.1 then 1 else 0) := by rfl

/-- Right-hand side vector `d` in `R(S_LP) = {A_I α_I + A_J α_J + B β ≤ d}` (`CGLP.tex:646`). -/
def rltRhs {m : Type*} {n r : ℕ} (A : Matrix m (Fin n) ℝ) (b : m → ℝ) :
    RLTRowIdx m n r → ℝ :=
  fun row ↦ -rltRowForm A b row.1 row.2.1.1 row.2.2.1 (fun K ↦ if K = ∅ then 1 else 0)

@[simp]
lemma rltRhs_apply {m : Type*} {n r : ℕ}
    (A : Matrix m (Fin n) ℝ) (b : m → ℝ) (row : RLTRowIdx m n r) :
    rltRhs (r := r) A b row =
      -rltRowForm A b row.1 row.2.1.1 row.2.2.1 (fun K ↦ if K = ∅ then 1 else 0) := by rfl

/-- Lifted linear constraint set `R(S_LP) = {(α_I, α_{N \ I}, β) | A_I α_I + A_J α_J + B β ≤ d}`
generated in Step 3 of Algorithm 1 (`CGLP.tex:636, 646`). -/
def rltLinearSet {m : Type*} {n r : ℕ}
    (A : Matrix m (Fin n) ℝ) (b : m → ℝ) (I : Finset (Fin n)) :
    Set ((I → ℝ) × ({k : Fin n // k ∉ I} → ℝ) × (RLTProdIdx n r → ℝ)) :=
  {z | rltMatI A b I *ᵥ z.1 + rltMatUnfixed A b I *ᵥ z.2.1 + rltMatBeta A b *ᵥ z.2.2 ≤
    rltRhs A b}

lemma rltLinearSet_def {m : Type*} {n r : ℕ}
    (A : Matrix m (Fin n) ℝ) (b : m → ℝ) (I : Finset (Fin n)) :
    rltLinearSet (r := r) A b I =
      {z | rltMatI A b I *ᵥ z.1 + rltMatUnfixed A b I *ᵥ z.2.1 + rltMatBeta A b *ᵥ z.2.2 ≤
        rltRhs A b} := by rfl

@[simp, grind =]
lemma mem_rltLinearSet_iff {m : Type*} {n r : ℕ}
    {A : Matrix m (Fin n) ℝ} {b : m → ℝ} {I : Finset (Fin n)}
    {z : (I → ℝ) × ({k : Fin n // k ∉ I} → ℝ) × (RLTProdIdx n r → ℝ)} :
    z ∈ rltLinearSet (r := r) A b I ↔
      rltMatI A b I *ᵥ z.1 + rltMatUnfixed A b I *ᵥ z.2.1 + rltMatBeta A b *ᵥ z.2.2 ≤
        rltRhs A b := by rfl

/-- Projection `R(S_LP)|_I` of `rltLinearSet` onto the `α_I`-space (`CGLP.tex:636`). -/
def rltProjSet {m : Type*} {n r : ℕ}
    (A : Matrix m (Fin n) ℝ) (b : m → ℝ) (I : Finset (Fin n)) : Set (I → ℝ) :=
  Prod.fst '' rltLinearSet (r := r) A b I

lemma rltProjSet_def {m : Type*} {n r : ℕ}
    (A : Matrix m (Fin n) ℝ) (b : m → ℝ) (I : Finset (Fin n)) :
    rltProjSet (r := r) A b I = Prod.fst '' rltLinearSet (r := r) A b I := by rfl

@[simp, grind =]
lemma mem_rltProjSet_iff {m : Type*} {n r : ℕ}
    {A : Matrix m (Fin n) ℝ} {b : m → ℝ} {I : Finset (Fin n)} {vI : I → ℝ} :
    vI ∈ rltProjSet (r := r) A b I ↔
      ∃ (αU : {k : Fin n // k ∉ I} → ℝ) (β : RLTProdIdx n r → ℝ),
        (vI, αU, β) ∈ rltLinearSet (r := r) A b I := by
  rw [rltProjSet_def]
  exact ⟨fun ⟨z, hz, hv⟩ ↦ ⟨z.2.1, z.2.2, hv ▸ hz⟩, fun ⟨αU, β, hz⟩ ↦ ⟨(vI, αU, β), hz, rfl⟩⟩

/-- Feasible cone `{x ≥ 0 | A_Jᵀ x = 0 ∧ Bᵀ x = 0}` of the equality-constrained consistency CGLP
(Equations (1b)--(1d)) in Proposition 6 (`CGLP.tex:651-655`). -/
def consistencyCglpCone {m : Type*} [Fintype m] {n r : ℕ}
    (A : Matrix m (Fin n) ℝ) (b : m → ℝ) (I : Finset (Fin n)) :
    Set (RLTRowIdx m n r → ℝ) :=
  {x | 0 ≤ x ∧ (rltMatUnfixed (r := r) A b I)ᵀ *ᵥ x = 0 ∧ (rltMatBeta (r := r) A b)ᵀ *ᵥ x = 0}

@[simp, grind =]
lemma mem_consistencyCglpCone_iff {m : Type*} [Fintype m] {n r : ℕ}
    {A : Matrix m (Fin n) ℝ} {b : m → ℝ} {I : Finset (Fin n)} {x : RLTRowIdx m n r → ℝ} :
    x ∈ consistencyCglpCone (r := r) A b I ↔
      0 ≤ x ∧ (rltMatUnfixed (r := r) A b I)ᵀ *ᵥ x = 0 ∧
        (rltMatBeta (r := r) A b)ᵀ *ᵥ x = 0 := by rfl

/-- Extended-real optimal value `w*(v_I)` of the consistency CGLP
(Equations (1a)--(1d)) in Proposition 6 (`CGLP.tex:650-655`). -/
noncomputable def consistencyCglpVal {m : Type*} [Fintype m] {n r : ℕ}
    (A : Matrix m (Fin n) ℝ) (b : m → ℝ) (I : Finset (Fin n)) (vI : I → ℝ) : EReal :=
  sSup ((fun x : RLTRowIdx m n r → ℝ ↦
    (((rltMatI (r := r) A b I *ᵥ vI - rltRhs (r := r) A b) ⬝ᵥ x : ℝ) : EReal)) ''
    consistencyCglpCone (r := r) A b I)

lemma consistencyCglpVal_def {m : Type*} [Fintype m] {n r : ℕ}
    (A : Matrix m (Fin n) ℝ) (b : m → ℝ) (I : Finset (Fin n)) (vI : I → ℝ) :
    consistencyCglpVal (r := r) A b I vI =
      sSup ((fun x : RLTRowIdx m n r → ℝ ↦
        (((rltMatI (r := r) A b I *ᵥ vI - rltRhs (r := r) A b) ⬝ᵥ x : ℝ) : EReal)) ''
        consistencyCglpCone (r := r) A b I) := by rfl

/-- Feasible cone `{x ≥ 0 | A_Jᵀ x ≥ 0 ∧ Bᵀ x ≥ 0}` of the inequality-reformulated consistency
CGLP (Equations (2b)--(2d)) in Proposition 7 (`CGLP.tex:692-695`). -/
def ineqConsistencyCglpCone {m : Type*} [Fintype m] {n r : ℕ}
    (A : Matrix m (Fin n) ℝ) (b : m → ℝ) (I : Finset (Fin n)) :
    Set (RLTRowIdx m n r → ℝ) :=
  {x | 0 ≤ x ∧ 0 ≤ (rltMatUnfixed (r := r) A b I)ᵀ *ᵥ x ∧ 0 ≤ (rltMatBeta (r := r) A b)ᵀ *ᵥ x}

@[simp, grind =]
lemma mem_ineqConsistencyCglpCone_iff {m : Type*} [Fintype m] {n r : ℕ}
    {A : Matrix m (Fin n) ℝ} {b : m → ℝ} {I : Finset (Fin n)} {x : RLTRowIdx m n r → ℝ} :
    x ∈ ineqConsistencyCglpCone (r := r) A b I ↔
      0 ≤ x ∧ 0 ≤ (rltMatUnfixed (r := r) A b I)ᵀ *ᵥ x ∧
        0 ≤ (rltMatBeta (r := r) A b)ᵀ *ᵥ x := by rfl

/-- Extended-real optimal value `w̄*(v_I)` of the inequality-reformulated consistency CGLP
(Equations (2a)--(2d)) in Proposition 7 (`CGLP.tex:691-695`). -/
noncomputable def ineqConsistencyCglpVal {m : Type*} [Fintype m] {n r : ℕ}
    (A : Matrix m (Fin n) ℝ) (b : m → ℝ) (I : Finset (Fin n)) (vI : I → ℝ) : EReal :=
  sSup ((fun x : RLTRowIdx m n r → ℝ ↦
    (((rltMatI (r := r) A b I *ᵥ vI - rltRhs (r := r) A b) ⬝ᵥ x : ℝ) : EReal)) ''
    ineqConsistencyCglpCone (r := r) A b I)

lemma ineqConsistencyCglpVal_def {m : Type*} [Fintype m] {n r : ℕ}
    (A : Matrix m (Fin n) ℝ) (b : m → ℝ) (I : Finset (Fin n)) (vI : I → ℝ) :
    ineqConsistencyCglpVal (r := r) A b I vI =
      sSup ((fun x : RLTRowIdx m n r → ℝ ↦
        (((rltMatI (r := r) A b I *ᵥ vI - rltRhs (r := r) A b) ⬝ᵥ x : ℝ) : EReal)) ''
        ineqConsistencyCglpCone (r := r) A b I) := by rfl

/-- Clausal inequality `∑_{i ∈ I : v_i = 0} α_i + ∑_{i ∈ I : v_i = 1} (1 - α_i) ≥ 1` separating
an inconsistent binary partial assignment `vI` (Remark 2,
`CGLP.tex:670`). -/
noncomputable def clausalValidCut {n : ℕ} (I : Finset (Fin n)) (vI : I → ℝ) : Set (Fin n → ℝ) :=
  {α | (1 : ℝ) ≤
    (∑ i : I, if vI i = 0 then α i.1 else 0) + (∑ i : I, if vI i = 1 then 1 - α i.1 else 0)}

lemma clausalValidCut_def {n : ℕ} (I : Finset (Fin n)) (vI : I → ℝ) :
    clausalValidCut I vI =
      {α | (1 : ℝ) ≤ (∑ i : I, if vI i = 0 then α i.1 else 0) +
        (∑ i : I, if vI i = 1 then 1 - α i.1 else 0)} := by rfl

@[simp, grind =]
lemma mem_clausalValidCut_iff {n : ℕ} {I : Finset (Fin n)} {vI : I → ℝ} {α : Fin n → ℝ} :
    α ∈ clausalValidCut I vI ↔
      (1 : ℝ) ≤
        (∑ i : I, if vI i = 0 then α i.1 else 0) +
          (∑ i : I, if vI i = 1 then 1 - α i.1 else 0) := by rfl

end ConsistencyDefs

end Papers.arxiv_2310_19920
