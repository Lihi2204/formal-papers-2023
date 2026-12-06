module

/- Source paper attribution (adapted work):
   Adapted from: Arpan Kanrar and Saikat Panja, "Cycle matrices: A combinatorial
   approach to the solutions of Quantum Yang-Baxter Equations",
   arXiv:2303.09398 (v1), https://arxiv.org/abs/2303.09398v1.
   Copyright (c) 2023 Arpan Kanrar, Saikat Panja. Licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without
   warranties (Section 5). Modifications: AI-generated Lean 4 formalization;
   no endorsement by the original authors is implied.
-/

public import Papers.arxiv_2303_09398.Basic

/-!
# Coupled Block Constructions of Cycle Matrices

This module formalizes the automorphism-coupled block constructions from Section 4 of Arpan Kanrar
and Saikat Panja, *Cycle matrices: A combinatorial approach to the solutions of Quantum Yang-Baxter
Equations* (`arXiv:2303.09398v1`), under standard Lean axioms:

- **Coupled $2 \times 2$ union (`CycleMatrix.unionAut`)** and $5 \times 5$ benchmark
  (`CycleMatrix.exampleFiveUnionAut`).
- **Iterated telescope (`CycleMatrix.TelescopedUnion`)** with `TelescopedUnion.totalSize` and
  $6 \times 6$ witness (`CycleMatrix.exampleTelescopedUnionThree`).
- **General $k \times k$ $\Theta$-coupled blocks (`CycleMatrix.thetaBlockCycleMatrix`,
  `CycleMatrix.thetaPermBlockCycleMatrix`)**, $3 \times 3$ specializations, and non-isomorphic
  $9 \times 9$ benchmarks (`CycleMatrix.exampleNineA`, `CycleMatrix.exampleNineB`).
-/

public section

namespace Papers.arxiv_2303_09398

open YangBaxter PaperLib.YangBaxter

namespace CycleMatrix

/-! ### Coupled $2 \times 2$ Union and Iterated Telescope -/

section UnionAutAndTelescope

/-- Cycle matrix criterion for coupling two cycle matrices `M₁` and `M₂` via automorphisms
`α₁ : Equiv.Perm (Fin k₁)` and `α₂ : Equiv.Perm (Fin k₂)`. -/
theorem isCycleMatrix_unionAut {k₁ k₂ : ℕ} (M₁ : CycleMatrix k₁) (M₂ : CycleMatrix k₂)
    (α₁ : Equiv.Perm (Fin k₁)) (α₂ : Equiv.Perm (Fin k₂))
    (hα₁ : M₁.IsAutPerm α₁) (hα₂ : M₂.IsAutPerm α₂) :
    IsCycleMatrix (blockMatrix2x2 M₁.toMatrix M₂.toMatrix (fun _ ↦ α₁) (fun _ ↦ α₂)) := by
  let M := blockMatrix2x2 M₁.toMatrix M₂.toMatrix (fun _ ↦ α₁) (fun _ ↦ α₂)
  rw [isCycleMatrix_iff_explicit]
  refine ⟨fun i ↦ ?_, fun i j r ↦ ?_, ?_⟩
  · refine Fin.addCases (fun i₁ ↦ ?_) (fun i₂ ↦ ?_) i
    · have hrow : M (Fin.castAdd k₂ i₁) =
          finSumFinEquiv.permCongr (Equiv.Perm.sumCongr (M₁.rowPerm i₁) α₂) :=
        funext fun x ↦ Fin.addCases (fun _ ↦ by simp [M]) (fun _ ↦ by simp [M]) x
      change Function.Bijective (M (Fin.castAdd k₂ i₁)); rw [hrow]; exact Equiv.bijective _
    · have hrow : M (Fin.natAdd k₁ i₂) =
          finSumFinEquiv.permCongr (Equiv.Perm.sumCongr α₁ (M₂.rowPerm i₂)) :=
        funext fun x ↦ Fin.addCases (fun _ ↦ by simp [M]) (fun _ ↦ by simp [M]) x
      change Function.Bijective (M (Fin.natAdd k₁ i₂)); rw [hrow]; exact Equiv.bijective _
  · have h₁ := (isAutPerm_iff M₁ α₁).mp hα₁
    have h₂ := (isAutPerm_iff M₂ α₂).mp hα₂
    refine Fin.addCases (fun i₁ ↦ ?_) (fun i₂ ↦ ?_) i <;>
      refine Fin.addCases (fun j₁ ↦ ?_) (fun j₂ ↦ ?_) j <;>
      refine Fin.addCases (fun r₁ ↦ ?_) (fun r₂ ↦ ?_) r
    · simp only [blockMatrix2x2_castAdd_castAdd, toMatrix_apply, M₁.cycle_eq]
    · simp only [blockMatrix2x2_castAdd_castAdd, blockMatrix2x2_castAdd_natAdd]
    · simp only [blockMatrix2x2_castAdd_natAdd, blockMatrix2x2_castAdd_castAdd,
        blockMatrix2x2_natAdd_castAdd, toMatrix_apply, h₁ i₁ r₁]
    · simp only [blockMatrix2x2_castAdd_natAdd, blockMatrix2x2_natAdd_natAdd,
        blockMatrix2x2_natAdd_castAdd, toMatrix_apply, h₂ j₂ r₂]
    · simp only [blockMatrix2x2_natAdd_castAdd, blockMatrix2x2_castAdd_castAdd,
        blockMatrix2x2_castAdd_natAdd, toMatrix_apply, h₁ j₁ r₁]
    · simp only [blockMatrix2x2_natAdd_castAdd, blockMatrix2x2_castAdd_natAdd,
        blockMatrix2x2_natAdd_natAdd, toMatrix_apply, h₂ i₂ r₂]
    · simp only [blockMatrix2x2_natAdd_natAdd, blockMatrix2x2_natAdd_castAdd]
    · simp only [blockMatrix2x2_natAdd_natAdd, toMatrix_apply, M₂.cycle_eq]
  · have hdiag : (fun i : Fin (k₁ + k₂) ↦ M i i) =
        finSumFinEquiv.permCongr (Equiv.Perm.sumCongr M₁.diagPerm M₂.diagPerm) :=
      funext fun i ↦ Fin.addCases (fun _ ↦ by simp [M, Equiv.permCongr_apply])
        (fun _ ↦ by simp [M, Equiv.permCongr_apply]) i
    rw [hdiag]; exact Equiv.bijective _

/-- Coupled $2 \times 2$ block union $X_1 \cup_{\alpha_1, \alpha_2} X_2$ of two cycle matrices
`M₁` and `M₂` along automorphisms `α₁` and `α₂`. -/
@[expose, nolint defsWithUnderscore]
def unionAut {k₁ k₂ : ℕ} (M₁ : CycleMatrix k₁) (M₂ : CycleMatrix k₂)
    (α₁ : Equiv.Perm (Fin k₁)) (α₂ : Equiv.Perm (Fin k₂))
    (hα₁ : M₁.IsAutPerm α₁) (hα₂ : M₂.IsAutPerm α₂) : CycleMatrix (k₁ + k₂) where
  toMatrix := blockMatrix2x2 M₁.toMatrix M₂.toMatrix (fun _ ↦ α₁) (fun _ ↦ α₂)
  isCycleMatrix' := isCycleMatrix_unionAut M₁ M₂ α₁ α₂ hα₁ hα₂

/-- Definitional equality for `CycleMatrix.unionAut`. -/
lemma unionAut_def {k₁ k₂ : ℕ} (M₁ : CycleMatrix k₁) (M₂ : CycleMatrix k₂)
    (α₁ : Equiv.Perm (Fin k₁)) (α₂ : Equiv.Perm (Fin k₂))
    (hα₁ : M₁.IsAutPerm α₁) (hα₂ : M₂.IsAutPerm α₂) :
    (M₁.unionAut M₂ α₁ α₂ hα₁ hα₂).toMatrix =
      blockMatrix2x2 M₁.toMatrix M₂.toMatrix (fun _ ↦ α₁) (fun _ ↦ α₂) := rfl

@[simp, grind =] lemma unionAut_castAdd_castAdd {k₁ k₂ : ℕ} (M₁ : CycleMatrix k₁)
    (M₂ : CycleMatrix k₂) (α₁ : Equiv.Perm (Fin k₁)) (α₂ : Equiv.Perm (Fin k₂))
    (hα₁ : M₁.IsAutPerm α₁) (hα₂ : M₂.IsAutPerm α₂) (i j : Fin k₁) :
    M₁.unionAut M₂ α₁ α₂ hα₁ hα₂ (Fin.castAdd k₂ i) (Fin.castAdd k₂ j) =
      Fin.castAdd k₂ (M₁ i j) := by
  rw [← toMatrix_apply, unionAut_def, blockMatrix2x2_castAdd_castAdd, toMatrix_apply]
@[simp, grind =] lemma unionAut_castAdd_natAdd {k₁ k₂ : ℕ} (M₁ : CycleMatrix k₁)
    (M₂ : CycleMatrix k₂) (α₁ : Equiv.Perm (Fin k₁)) (α₂ : Equiv.Perm (Fin k₂))
    (hα₁ : M₁.IsAutPerm α₁) (hα₂ : M₂.IsAutPerm α₂) (i : Fin k₁) (j : Fin k₂) :
    M₁.unionAut M₂ α₁ α₂ hα₁ hα₂ (Fin.castAdd k₂ i) (Fin.natAdd k₁ j) =
      Fin.natAdd k₁ (α₂ j) := by
  rw [← toMatrix_apply, unionAut_def, blockMatrix2x2_castAdd_natAdd]
@[simp, grind =] lemma unionAut_natAdd_castAdd {k₁ k₂ : ℕ} (M₁ : CycleMatrix k₁)
    (M₂ : CycleMatrix k₂) (α₁ : Equiv.Perm (Fin k₁)) (α₂ : Equiv.Perm (Fin k₂))
    (hα₁ : M₁.IsAutPerm α₁) (hα₂ : M₂.IsAutPerm α₂) (i : Fin k₂) (j : Fin k₁) :
    M₁.unionAut M₂ α₁ α₂ hα₁ hα₂ (Fin.natAdd k₁ i) (Fin.castAdd k₂ j) =
      Fin.castAdd k₂ (α₁ j) := by
  rw [← toMatrix_apply, unionAut_def, blockMatrix2x2_natAdd_castAdd]
@[simp, grind =] lemma unionAut_natAdd_natAdd {k₁ k₂ : ℕ} (M₁ : CycleMatrix k₁)
    (M₂ : CycleMatrix k₂) (α₁ : Equiv.Perm (Fin k₁)) (α₂ : Equiv.Perm (Fin k₂))
    (hα₁ : M₁.IsAutPerm α₁) (hα₂ : M₂.IsAutPerm α₂) (i j : Fin k₂) :
    M₁.unionAut M₂ α₁ α₂ hα₁ hα₂ (Fin.natAdd k₁ i) (Fin.natAdd k₁ j) =
      Fin.natAdd k₁ (M₂ i j) := by
  rw [← toMatrix_apply, unionAut_def, blockMatrix2x2_natAdd_natAdd, toMatrix_apply]

/-- When a cycle matrix `M` is doubled via `M.unionAut M α α hα hα`, swapping the two blocks
via `finSumFinEquiv.permCongr (Equiv.sumComm (Fin k) (Fin k))` is an automorphism. -/
theorem isAutPerm_unionAut_sumComm {k : ℕ} (M : CycleMatrix k)
    (α : Equiv.Perm (Fin k)) (hα : M.IsAutPerm α) :
    (M.unionAut M α α hα hα).IsAutPerm
      (finSumFinEquiv.permCongr (Equiv.sumComm (Fin k) (Fin k))) := by
  rw [isAutPerm_iff]
  intro i j
  have hcast : ∀ x : Fin k,
      (finSumFinEquiv.permCongr (Equiv.sumComm (Fin k) (Fin k))) (Fin.castAdd k x) =
        Fin.natAdd k x := fun x ↦ by simp [Equiv.permCongr_apply]
  have hnat : ∀ x : Fin k,
      (finSumFinEquiv.permCongr (Equiv.sumComm (Fin k) (Fin k))) (Fin.natAdd k x) =
        Fin.castAdd k x := fun x ↦ by
    rw [Equiv.permCongr_apply, finSumFinEquiv_symm_apply_natAdd]; simp
  refine Fin.addCases (fun i₁ ↦ ?_) (fun i₂ ↦ ?_) i <;>
    refine Fin.addCases (fun j₁ ↦ ?_) (fun j₂ ↦ ?_) j
  · rw [unionAut_castAdd_castAdd M M α α hα hα, hcast, hcast, hcast, unionAut_natAdd_natAdd]
  · rw [unionAut_castAdd_natAdd, hnat, hcast, hnat, unionAut_natAdd_castAdd]
  · rw [unionAut_natAdd_castAdd, hcast, hnat, hcast, unionAut_castAdd_natAdd]
  · rw [unionAut_natAdd_natAdd, hnat, hnat, hnat, unionAut_castAdd_castAdd]

/-- Concrete $5 \times 5$ coupled union built from trivial cycle matrices of sizes $2$ and $3$
with automorphisms $\alpha_1 = (0\,1)$ and $\alpha_2 = (0\,1\,2)$. -/
@[expose, nolint defsWithUnderscore]
def exampleFiveUnionAut : CycleMatrix 5 :=
  (trivial 2).unionAut (trivial 3) (Equiv.swap 0 1) (Equiv.addRight (1 : Fin 3))
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Entrywise verification of `exampleFiveUnionAut` against the explicit $5 \times 5$ matrix. -/
theorem exampleFiveUnionAut_toMatrix_eq :
    exampleFiveUnionAut.toMatrix =
      Matrix.of ![![0, 1, 3, 4, 2], ![0, 1, 3, 4, 2],
        ![1, 0, 2, 3, 4], ![1, 0, 2, 3, 4], ![1, 0, 2, 3, 4]] := by decide

/-- One-indexed integer verification of `exampleFiveUnionAut` on $\{1, \ldots, 5\}$. -/
theorem exampleFiveUnionAut_intMatrix_eq :
    exampleFiveUnionAut.intMatrix =
      Matrix.of ![![1, 2, 4, 5, 3], ![1, 2, 4, 5, 3],
        ![2, 1, 3, 4, 5], ![2, 1, 3, 4, 5], ![2, 1, 3, 4, 5]] := by decide

/-- Inductive telescope of `l + 1` cycle matrices coupled sequentially via `CycleMatrix.unionAut`.
At step `0`, the prefix has size `k 0` and cycle matrix `M 0`; at step `t + 1`, the prefix cycle
matrix `prevMat` is coupled with `M (Fin.last (t + 1))` using automorphisms `prevAut` and
`stepAut`. -/
inductive TelescopedUnion : ∀ {l : ℕ} (k : Fin (l + 1) → ℕ),
    (∀ i, CycleMatrix (k i)) → (n : ℕ) → CycleMatrix n → Type
  | base (k : Fin 1 → ℕ) (M : ∀ i, CycleMatrix (k i)) : TelescopedUnion k M (k 0) (M 0)
  | snoc {l n : ℕ} {k : Fin (l + 2) → ℕ} {M : ∀ i, CycleMatrix (k i)} {prevMat : CycleMatrix n}
      (prev : TelescopedUnion (fun i : Fin (l + 1) ↦ k i.castSucc) (fun i ↦ M i.castSucc)
        n prevMat)
      (prevAut : Equiv.Perm (Fin n)) (stepAut : Equiv.Perm (Fin (k (Fin.last (l + 1)))))
      (hprev : prevMat.IsAutPerm prevAut) (hstep : (M (Fin.last (l + 1))).IsAutPerm stepAut) :
      TelescopedUnion k M (n + k (Fin.last (l + 1)))
        (prevMat.unionAut (M (Fin.last (l + 1))) prevAut stepAut hprev hstep)

/-- Canonical partial sum `∑ i, k i` associated to an inductive `TelescopedUnion`. -/
@[expose, nolint defsWithUnderscore]
def TelescopedUnion.totalSize : ∀ {l : ℕ}, (Fin (l + 1) → ℕ) → ℕ
  | 0, k => k 0
  | l + 1, k => TelescopedUnion.totalSize (fun i : Fin (l + 1) ↦ k i.castSucc) +
      k (Fin.last (l + 1))

/-- `TelescopedUnion.totalSize k` equals `∑ i : Fin (l + 1), k i`. -/
theorem TelescopedUnion.totalSize_eq_sum :
    ∀ {l : ℕ} (k : Fin (l + 1) → ℕ), TelescopedUnion.totalSize k = ∑ i : Fin (l + 1), k i
  | 0, k => by simp [TelescopedUnion.totalSize]
  | l + 1, k => by
    rw [TelescopedUnion.totalSize, TelescopedUnion.totalSize_eq_sum, ← Fin.sum_univ_castSucc]

/-- Every `TelescopedUnion` witnesses that `n = TelescopedUnion.totalSize k`. -/
theorem TelescopedUnion.size_eq_totalSize :
    ∀ {l : ℕ} {k : Fin (l + 1) → ℕ} {M : ∀ i, CycleMatrix (k i)} {n : ℕ} {res : CycleMatrix n},
      TelescopedUnion k M n res → n = TelescopedUnion.totalSize k
  | 0, _, _, _, _, .base _ _ => rfl
  | _ + 1, _, _, _, _, .snoc prev _ _ _ _ =>
      congrArg (· + _) (TelescopedUnion.size_eq_totalSize prev)

/-- Every `TelescopedUnion` yields a cycle matrix on `Fin (TelescopedUnion.totalSize k)`. -/
@[expose, nolint defsWithUnderscore]
def TelescopedUnion.toCycleMatrix
    {l : ℕ} {k : Fin (l + 1) → ℕ} {M : ∀ i, CycleMatrix (k i)}
    {n : ℕ} {res : CycleMatrix n} (t : TelescopedUnion k M n res) :
    CycleMatrix (TelescopedUnion.totalSize k) := (TelescopedUnion.size_eq_totalSize t) ▸ res

/-- Nontrivial $3$-step ($l = 2$, $2 + 2 + 2 = 6$) instantiation of `TelescopedUnion` built from
trivial $2 \times 2$ cycle matrices with non-identity automorphisms at every step. -/
@[expose, nolint defsWithUnderscore]
def exampleTelescopedUnionThree :
    Σ n : ℕ, Σ res : CycleMatrix n,
      TelescopedUnion (fun _ : Fin 3 ↦ 2) (fun _ ↦ trivial 2) n res :=
  let t0 : TelescopedUnion (fun _ : Fin 1 ↦ 2) (fun _ ↦ trivial 2) 2 (trivial 2) :=
    TelescopedUnion.base _ _
  let M1 := (trivial 2).unionAut (trivial 2) (Equiv.swap 0 1) (Equiv.swap 0 1)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
  let t1 : TelescopedUnion (fun _ : Fin 2 ↦ 2) (fun _ ↦ trivial 2) (2 + 2) M1 :=
    TelescopedUnion.snoc t0 (Equiv.swap 0 1) (Equiv.swap 0 1) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
  let β1 := finSumFinEquiv.permCongr (Equiv.sumComm (Fin 2) (Fin 2))
  let hβ1 := isAutPerm_unionAut_sumComm (trivial 2) (Equiv.swap 0 1) (fun _ _ ↦ rfl)
  let M2 := M1.unionAut (trivial 2) β1 (Equiv.swap 0 1) hβ1 (fun _ _ ↦ rfl)
  ⟨(2 + 2) + 2, M2, TelescopedUnion.snoc t1 β1 (Equiv.swap 0 1) hβ1 (fun _ _ ↦ rfl)⟩

end UnionAutAndTelescope

/-! ### General $k \times k$ $\Theta$-Coupled Blocks and $3 \times 3$ Specializations -/

section ThetaBlockConstructions

/-- Canonical equivalence `(Σ μ : Fin k, Fin (m μ)) ≃ Fin (∑ μ, m μ)`. -/
@[expose, nolint defsWithUnderscore]
def sigmaFinEquivSum :
    ∀ {k : ℕ} (m : Fin k → ℕ), (Σ μ : Fin k, Fin (m μ)) ≃ Fin (∑ μ, m μ) :=
  fun _ ↦ finSigmaFinEquiv

/-- Definitional equality for `CycleMatrix.sigmaFinEquivSum`. -/
lemma sigmaFinEquivSum_def {k : ℕ} (m : Fin k → ℕ) :
    sigmaFinEquivSum m = finSigmaFinEquiv := rfl

@[simp, grind =] lemma sigmaFinEquivSum_val {k : ℕ} (m : Fin k → ℕ)
    (x : Σ μ : Fin k, Fin (m μ)) :
    (sigmaFinEquivSum m x : ℕ) = ∑ μ : Fin x.1, m (Fin.castLE x.1.2.le μ) + x.2 :=
  finSigmaFinEquiv_apply x

/-- Sigma-carrier operation coupling `k` cycle matrices `M μ : CycleMatrix (m μ)` along a map
`Θ : Fin k → Fin k` and automorphisms `α μ` of `M μ`: on diagonal block `(μ, μ)` it applies
`M μ`; on off-diagonal block `(μ, ν)` it applies `α ν` if `Θ μ = ν` and `id` otherwise. -/
@[expose, nolint defsWithUnderscore]
def thetaSigmaOp {k : ℕ} {m : Fin k → ℕ} (M : ∀ μ : Fin k, CycleMatrix (m μ))
    (α : ∀ μ : Fin k, Equiv.Perm (Fin (m μ))) (Θ : Fin k → Fin k)
    (x y : Σ μ : Fin k, Fin (m μ)) : Σ μ : Fin k, Fin (m μ) :=
  ⟨y.1, if h : x.1 = y.1 then M y.1 (h ▸ x.2) y.2 else if Θ x.1 = y.1 then α y.1 y.2 else y.2⟩

/-- Definitional equality for `CycleMatrix.thetaSigmaOp`. -/
lemma thetaSigmaOp_def {k : ℕ} {m : Fin k → ℕ} (M : ∀ μ : Fin k, CycleMatrix (m μ))
    (α : ∀ μ : Fin k, Equiv.Perm (Fin (m μ))) (Θ : Fin k → Fin k) (x y : Σ μ : Fin k, Fin (m μ)) :
    thetaSigmaOp M α Θ x y =
      ⟨y.1, if h : x.1 = y.1 then M y.1 (h ▸ x.2) y.2
        else if Θ x.1 = y.1 then α y.1 y.2 else y.2⟩ := rfl

@[simp, grind =] lemma thetaSigmaOp_fst {k : ℕ} {m : Fin k → ℕ} (M : ∀ μ : Fin k, CycleMatrix (m μ))
    (α : ∀ μ : Fin k, Equiv.Perm (Fin (m μ))) (Θ : Fin k → Fin k) (x y : Σ μ : Fin k, Fin (m μ)) :
    (thetaSigmaOp M α Θ x y).1 = y.1 := rfl
@[simp, grind =] lemma thetaSigmaOp_same {k : ℕ} {m : Fin k → ℕ}
    (M : ∀ μ : Fin k, CycleMatrix (m μ)) (α : ∀ μ : Fin k, Equiv.Perm (Fin (m μ)))
    (Θ : Fin k → Fin k) (μ : Fin k) (i j : Fin (m μ)) :
    thetaSigmaOp M α Θ ⟨μ, i⟩ ⟨μ, j⟩ = ⟨μ, M μ i j⟩ := by simp [thetaSigmaOp_def]
@[simp, grind =] lemma thetaSigmaOp_of_ne {k : ℕ} {m : Fin k → ℕ}
    (M : ∀ μ : Fin k, CycleMatrix (m μ)) (α : ∀ μ : Fin k, Equiv.Perm (Fin (m μ)))
    (Θ : Fin k → Fin k) {μ ν : Fin k} (hne : μ ≠ ν) (i : Fin (m μ)) (j : Fin (m ν)) :
    thetaSigmaOp M α Θ ⟨μ, i⟩ ⟨ν, j⟩ = ⟨ν, if Θ μ = ν then α ν j else j⟩ := by
  simp [thetaSigmaOp_def, hne]

private def gammaPerm {k : ℕ} {m : Fin k → ℕ}
    (α : ∀ μ : Fin k, Equiv.Perm (Fin (m μ))) (Θ : Fin k → Fin k) (μ ν : Fin k) :
    Equiv.Perm (Fin (m ν)) := if Θ μ = ν then α ν else 1

private lemma gammaPerm_isAut {k : ℕ} {m : Fin k → ℕ} (M : ∀ μ : Fin k, CycleMatrix (m μ))
    (α : ∀ μ : Fin k, Equiv.Perm (Fin (m μ))) (hα : ∀ μ : Fin k, (M μ).IsAutPerm (α μ))
    (Θ : Fin k → Fin k) (μ ν : Fin k) : (M ν).IsAutPerm (gammaPerm α Θ μ ν) := by
  by_cases h : Θ μ = ν
  · simpa [gammaPerm, h] using hα ν
  · simp [gammaPerm, h, isAutPerm_iff]

/-- `thetaSigmaOp M α Θ` defines a non-degenerate cycle set multiplication on the disjoint union
`Σ μ : Fin k, Fin (m μ)` whenever each `α μ` is an automorphism of `M μ`. -/
theorem isNondegenerateCycleSetMul_thetaSigmaOp {k : ℕ} {m : Fin k → ℕ}
    (M : ∀ μ : Fin k, CycleMatrix (m μ)) (α : ∀ μ : Fin k, Equiv.Perm (Fin (m μ)))
    (hα : ∀ μ : Fin k, (M μ).IsAutPerm (α μ)) (Θ : Fin k → Fin k) :
    IsNondegenerateCycleSetMul (thetaSigmaOp M α Θ) := by
  refine ⟨⟨fun x ↦ ?_, fun ⟨μ, i⟩ ⟨ν, j⟩ ⟨lam, r⟩ ↦ ?_⟩, ?_⟩
  · let rowE : Equiv.Perm (Σ ν : Fin k, Fin (m ν)) := Equiv.sigmaCongrRight fun ν ↦
      if h : x.1 = ν then Equiv.ofBijective ((M ν) (h ▸ x.2)) ((M ν).bijective_row _)
      else gammaPerm α Θ x.1 ν
    have hrow : thetaSigmaOp M α Θ x = rowE := by
      ext ⟨ν, j⟩
      · rfl
      · refine heq_of_eq ?_
        change (thetaSigmaOp M α Θ x ⟨ν, j⟩).2 =
          (if h : x.1 = ν then Equiv.ofBijective ((M ν) (h ▸ x.2)) ((M ν).bijective_row _)
            else gammaPerm α Θ x.1 ν) j
        by_cases h : x.1 = ν
        · subst h; simp [thetaSigmaOp_def]
        · by_cases hΘ : Θ x.1 = ν <;> simp [thetaSigmaOp_def, gammaPerm, h, hΘ]
    rw [hrow]; exact rowE.bijective
  · by_cases hμν : μ = ν
    · subst hμν
      by_cases hμlam : μ = lam
      · subst hμlam; simp [(M μ).cycle_eq]
      · simp only [thetaSigmaOp_same, thetaSigmaOp_of_ne M α Θ hμlam]
    · have hνμ : ν ≠ μ := Ne.symm hμν
      by_cases hμlam : μ = lam
      · subst hμlam
        simp only [thetaSigmaOp_of_ne M α Θ hμν, thetaSigmaOp_same, thetaSigmaOp_of_ne M α Θ hνμ]
        have haut := (isAutPerm_iff (M μ) (gammaPerm α Θ ν μ)).mp
          (gammaPerm_isAut M α hα Θ ν μ) i r
        by_cases hΘ : Θ ν = μ <;> simp [gammaPerm, hΘ] at haut ⊢; simp [haut]
      · by_cases hνlam : ν = lam
        · subst hνlam
          simp only [thetaSigmaOp_of_ne M α Θ hμν, thetaSigmaOp_same,
            thetaSigmaOp_of_ne M α Θ hνμ]
          have haut := (isAutPerm_iff (M ν) (gammaPerm α Θ μ ν)).mp
            (gammaPerm_isAut M α hα Θ μ ν) j r
          by_cases hΘ : Θ μ = ν <;> simp [gammaPerm, hΘ] at haut ⊢; simp [haut]
        · simp only [thetaSigmaOp_of_ne M α Θ hμν, thetaSigmaOp_of_ne M α Θ hμlam,
            thetaSigmaOp_of_ne M α Θ hνμ, thetaSigmaOp_of_ne M α Θ hνlam]
          by_cases h1 : Θ μ = lam <;> by_cases h2 : Θ ν = lam <;> simp [h1, h2]
  · let diagE : Equiv.Perm (Σ μ : Fin k, Fin (m μ)) :=
      Equiv.sigmaCongrRight fun μ ↦ Equiv.ofBijective (fun i ↦ M μ i i) (M μ).bijective_diag
    have hdiag : (fun x : Σ μ : Fin k, Fin (m μ) ↦ thetaSigmaOp M α Θ x x) = diagE := by
      ext ⟨μ, i⟩; · rfl
      · exact heq_of_eq (by
          change (thetaSigmaOp M α Θ ⟨μ, i⟩ ⟨μ, i⟩).2 =
            (Equiv.ofBijective (fun a ↦ M μ a a) (M μ).bijective_diag) i; simp [thetaSigmaOp_def])
    rw [hdiag]; exact diagE.bijective

/-- General $k \times k$ $\Theta$-coupled block cycle matrix on `Fin (∑ μ, m μ)` constructed from
cycle matrices `M μ : CycleMatrix (m μ)`, automorphisms `α μ`, and `Θ : Fin k → Fin k`. -/
@[expose, nolint defsWithUnderscore]
def thetaBlockCycleMatrix {k : ℕ} {m : Fin k → ℕ} (M : ∀ μ : Fin k, CycleMatrix (m μ))
    (α : ∀ μ : Fin k, Equiv.Perm (Fin (m μ))) (hα : ∀ μ : Fin k, (M μ).IsAutPerm (α μ))
    (Θ : Fin k → Fin k) : CycleMatrix (∑ μ, m μ) where
  toMatrix := Matrix.of fun i j ↦
    sigmaFinEquivSum m
      (thetaSigmaOp M α Θ ((sigmaFinEquivSum m).symm i) ((sigmaFinEquivSum m).symm j))
  isCycleMatrix' := by
    have hmul := isNondegenerateCycleSetMul_thetaSigmaOp M α hα Θ
    let e := sigmaFinEquivSum m
    have hbij_row : ∀ i : Fin (∑ μ, m μ), Function.Bijective fun j ↦
        e (thetaSigmaOp M α Θ (e.symm i) (e.symm j)) := fun i ↦
      e.bijective.comp ((hmul.1.1 (e.symm i)).comp e.symm.bijective)
    have hcyc : ∀ i j r : Fin (∑ μ, m μ),
        e (thetaSigmaOp M α Θ (e.symm (e (thetaSigmaOp M α Θ (e.symm i) (e.symm j))))
            (e.symm (e (thetaSigmaOp M α Θ (e.symm i) (e.symm r))))) =
          e (thetaSigmaOp M α Θ (e.symm (e (thetaSigmaOp M α Θ (e.symm j) (e.symm i))))
            (e.symm (e (thetaSigmaOp M α Θ (e.symm j) (e.symm r))))) := fun i j r ↦ by
      simp only [e.symm_apply_apply]; exact congrArg e (hmul.1.2 (e.symm i) (e.symm j) (e.symm r))
    exact (isCycleMatrix_iff_explicit _).mpr
      ⟨hbij_row, hcyc, e.bijective.comp (hmul.2.comp e.symm.bijective)⟩

/-- Definitional equality for `CycleMatrix.thetaBlockCycleMatrix`. -/
lemma thetaBlockCycleMatrix_def {k : ℕ} {m : Fin k → ℕ} (M : ∀ μ : Fin k, CycleMatrix (m μ))
    (α : ∀ μ : Fin k, Equiv.Perm (Fin (m μ))) (hα : ∀ μ : Fin k, (M μ).IsAutPerm (α μ))
    (Θ : Fin k → Fin k) (i j : Fin (∑ μ, m μ)) :
    thetaBlockCycleMatrix M α hα Θ i j =
      sigmaFinEquivSum m
        (thetaSigmaOp M α Θ ((sigmaFinEquivSum m).symm i) ((sigmaFinEquivSum m).symm j)) := rfl
@[simp, grind =] theorem thetaBlockCycleMatrix_block {k : ℕ} {m : Fin k → ℕ}
    (M : ∀ μ : Fin k, CycleMatrix (m μ)) (α : ∀ μ : Fin k, Equiv.Perm (Fin (m μ)))
    (hα : ∀ μ : Fin k, (M μ).IsAutPerm (α μ)) (Θ : Fin k → Fin k)
    (μ ν : Fin k) (i : Fin (m μ)) (j : Fin (m ν)) :
    thetaBlockCycleMatrix M α hα Θ (sigmaFinEquivSum m ⟨μ, i⟩) (sigmaFinEquivSum m ⟨ν, j⟩) =
      sigmaFinEquivSum m
        ⟨ν, if h : μ = ν then M ν (h ▸ i) j else if Θ μ = ν then α ν j else j⟩ := by
  rw [thetaBlockCycleMatrix_def, Equiv.symm_apply_apply, Equiv.symm_apply_apply, thetaSigmaOp_def]
@[grind =] theorem thetaBlockCycleMatrix_diagBlock {k : ℕ} {m : Fin k → ℕ}
    (M : ∀ μ : Fin k, CycleMatrix (m μ)) (α : ∀ μ : Fin k, Equiv.Perm (Fin (m μ)))
    (hα : ∀ μ : Fin k, (M μ).IsAutPerm (α μ)) (Θ : Fin k → Fin k)
    (μ : Fin k) (i j : Fin (m μ)) :
    thetaBlockCycleMatrix M α hα Θ (sigmaFinEquivSum m ⟨μ, i⟩) (sigmaFinEquivSum m ⟨μ, j⟩) =
      sigmaFinEquivSum m ⟨μ, M μ i j⟩ := by simp
theorem thetaBlockCycleMatrix_offDiagBlock {k : ℕ} {m : Fin k → ℕ}
    (M : ∀ μ : Fin k, CycleMatrix (m μ)) (α : ∀ μ : Fin k, Equiv.Perm (Fin (m μ)))
    (hα : ∀ μ : Fin k, (M μ).IsAutPerm (α μ)) (Θ : Fin k → Fin k)
    {μ ν : Fin k} (hne : μ ≠ ν) (i : Fin (m μ)) (j : Fin (m ν)) :
    thetaBlockCycleMatrix M α hα Θ (sigmaFinEquivSum m ⟨μ, i⟩) (sigmaFinEquivSum m ⟨ν, j⟩) =
      sigmaFinEquivSum m ⟨ν, if Θ μ = ν then α ν j else j⟩ := by simp [hne]

/-- General $k \times k$ $\Theta$-coupled block cycle matrix on `Fin (∑ μ, m μ)` for a permutation
`Θ : Equiv.Perm (Fin k)`. -/
@[expose, nolint defsWithUnderscore]
def thetaPermBlockCycleMatrix {k : ℕ} {m : Fin k → ℕ}
    (M : ∀ μ : Fin k, CycleMatrix (m μ)) (α : ∀ μ : Fin k, Equiv.Perm (Fin (m μ)))
    (hα : ∀ μ : Fin k, (M μ).IsAutPerm (α μ)) (Θ : Equiv.Perm (Fin k)) :
    CycleMatrix (∑ μ, m μ) :=
  thetaBlockCycleMatrix M α hα Θ
lemma thetaPermBlockCycleMatrix_def {k : ℕ} {m : Fin k → ℕ} (M : ∀ μ : Fin k, CycleMatrix (m μ))
    (α : ∀ μ : Fin k, Equiv.Perm (Fin (m μ))) (hα : ∀ μ : Fin k, (M μ).IsAutPerm (α μ))
    (Θ : Equiv.Perm (Fin k)) :
    thetaPermBlockCycleMatrix M α hα Θ = thetaBlockCycleMatrix M α hα Θ := rfl
@[simp, grind =] theorem thetaPermBlockCycleMatrix_block {k : ℕ} {m : Fin k → ℕ}
    (M : ∀ μ : Fin k, CycleMatrix (m μ)) (α : ∀ μ : Fin k, Equiv.Perm (Fin (m μ)))
    (hα : ∀ μ : Fin k, (M μ).IsAutPerm (α μ)) (Θ : Equiv.Perm (Fin k))
    (μ ν : Fin k) (i : Fin (m μ)) (j : Fin (m ν)) :
    thetaPermBlockCycleMatrix M α hα Θ (sigmaFinEquivSum m ⟨μ, i⟩) (sigmaFinEquivSum m ⟨ν, j⟩) =
      sigmaFinEquivSum m
        ⟨ν, if h : μ = ν then M ν (h ▸ i) j else if Θ μ = ν then α ν j else j⟩ :=
  thetaBlockCycleMatrix_block M α hα Θ μ ν i j
@[grind =] theorem thetaPermBlockCycleMatrix_diagBlock {k : ℕ} {m : Fin k → ℕ}
    (M : ∀ μ : Fin k, CycleMatrix (m μ)) (α : ∀ μ : Fin k, Equiv.Perm (Fin (m μ)))
    (hα : ∀ μ : Fin k, (M μ).IsAutPerm (α μ)) (Θ : Equiv.Perm (Fin k))
    (μ : Fin k) (i j : Fin (m μ)) :
    thetaPermBlockCycleMatrix M α hα Θ (sigmaFinEquivSum m ⟨μ, i⟩) (sigmaFinEquivSum m ⟨μ, j⟩) =
      sigmaFinEquivSum m ⟨μ, M μ i j⟩ :=
  thetaBlockCycleMatrix_diagBlock M α hα Θ μ i j
theorem thetaPermBlockCycleMatrix_offDiagBlock {k : ℕ} {m : Fin k → ℕ}
    (M : ∀ μ : Fin k, CycleMatrix (m μ)) (α : ∀ μ : Fin k, Equiv.Perm (Fin (m μ)))
    (hα : ∀ μ : Fin k, (M μ).IsAutPerm (α μ)) (Θ : Equiv.Perm (Fin k))
    {μ ν : Fin k} (hne : μ ≠ ν) (i : Fin (m μ)) (j : Fin (m ν)) :
    thetaPermBlockCycleMatrix M α hα Θ (sigmaFinEquivSum m ⟨μ, i⟩) (sigmaFinEquivSum m ⟨ν, j⟩) =
      sigmaFinEquivSum m ⟨ν, if Θ μ = ν then α ν j else j⟩ :=
  thetaBlockCycleMatrix_offDiagBlock M α hα Θ hne i j

/-- Block sizes `![k₁, k₂, k₃]` for $3 \times 3$ block constructions. -/
@[expose, nolint defsWithUnderscore]
def threeBlockSizes (k₁ k₂ k₃ : ℕ) : Fin 3 → ℕ := ![k₁, k₂, k₃]
lemma threeBlockSizes_def (k₁ k₂ k₃ : ℕ) : threeBlockSizes k₁ k₂ k₃ = ![k₁, k₂, k₃] := rfl

/-- Family of three cycle matrices indexed by `Fin 3`. -/
@[expose, nolint defsWithUnderscore]
def threeBlockMatrices {k₁ k₂ k₃ : ℕ} (M₁ : CycleMatrix k₁) (M₂ : CycleMatrix k₂)
    (M₃ : CycleMatrix k₃) : ∀ μ : Fin 3, CycleMatrix (threeBlockSizes k₁ k₂ k₃ μ)
  | ⟨0, _⟩ => M₁ | ⟨1, _⟩ => M₂ | ⟨2, _⟩ => M₃

/-- Family of three block permutations indexed by `Fin 3`. -/
@[expose, nolint defsWithUnderscore]
def threeBlockPerms {k₁ k₂ k₃ : ℕ} (α₁ : Equiv.Perm (Fin k₁)) (α₂ : Equiv.Perm (Fin k₂))
    (α₃ : Equiv.Perm (Fin k₃)) : ∀ μ : Fin 3, Equiv.Perm (Fin (threeBlockSizes k₁ k₂ k₃ μ))
  | ⟨0, _⟩ => α₁ | ⟨1, _⟩ => α₂ | ⟨2, _⟩ => α₃

/-- Proof that `threeBlockPerms` acts by automorphisms on `threeBlockMatrices`. -/
lemma threeBlockIsAut {k₁ k₂ k₃ : ℕ} (M₁ : CycleMatrix k₁) (M₂ : CycleMatrix k₂)
    (M₃ : CycleMatrix k₃) (α₁ : Equiv.Perm (Fin k₁)) (α₂ : Equiv.Perm (Fin k₂))
    (α₃ : Equiv.Perm (Fin k₃)) (hα₁ : M₁.IsAutPerm α₁) (hα₂ : M₂.IsAutPerm α₂)
    (hα₃ : M₃.IsAutPerm α₃) :
    ∀ μ : Fin 3, (threeBlockMatrices M₁ M₂ M₃ μ).IsAutPerm (threeBlockPerms α₁ α₂ α₃ μ)
  | ⟨0, _⟩ => hα₁ | ⟨1, _⟩ => hα₂ | ⟨2, _⟩ => hα₃

/-- Sum of `threeBlockSizes k₁ k₂ k₃` equals `k₁ + k₂ + k₃`. -/
lemma threeBlockSizes_sum (k₁ k₂ k₃ : ℕ) :
    ∑ μ : Fin 3, threeBlockSizes k₁ k₂ k₃ μ = k₁ + k₂ + k₃ := by
  simp [threeBlockSizes, Fin.sum_univ_three, add_assoc]

/-- Canonical block-index equivalence `(Σ μ : Fin 3, Fin (threeBlockSizes k₁ k₂ k₃ μ)) ≃
Fin (k₁ + k₂ + k₃)`. -/
@[expose, nolint defsWithUnderscore]
def threeBlockIndex (k₁ k₂ k₃ : ℕ) :
    (Σ μ : Fin 3, Fin (threeBlockSizes k₁ k₂ k₃ μ)) ≃ Fin (k₁ + k₂ + k₃) :=
  (sigmaFinEquivSum (threeBlockSizes k₁ k₂ k₃)).trans (finCongr (threeBlockSizes_sum k₁ k₂ k₃))
lemma threeBlockIndex_def (k₁ k₂ k₃ : ℕ) :
    threeBlockIndex k₁ k₂ k₃ = (sigmaFinEquivSum (threeBlockSizes k₁ k₂ k₃)).trans
      (finCongr (threeBlockSizes_sum k₁ k₂ k₃)) := rfl
lemma threeBlockIndex_val {k₁ k₂ k₃ : ℕ} (x : Σ μ : Fin 3, Fin (threeBlockSizes k₁ k₂ k₃ μ)) :
    (threeBlockIndex k₁ k₂ k₃ x : ℕ) =
      ∑ μ : Fin x.1, threeBlockSizes k₁ k₂ k₃ (Fin.castLE x.1.2.le μ) + x.2 := by
  change (Fin.cast (threeBlockSizes_sum k₁ k₂ k₃) (sigmaFinEquivSum _ x) : ℕ) = _
  rw [Fin.val_cast, sigmaFinEquivSum_val]
@[simp, grind =] lemma threeBlockIndex_zero_val {k₁ k₂ k₃ : ℕ}
    (i : Fin (threeBlockSizes k₁ k₂ k₃ 0)) : (threeBlockIndex k₁ k₂ k₃ ⟨0, i⟩ : ℕ) = i.val := by
  rw [threeBlockIndex_val]; simp [threeBlockSizes]
@[simp, grind =] lemma threeBlockIndex_one_val {k₁ k₂ k₃ : ℕ}
    (i : Fin (threeBlockSizes k₁ k₂ k₃ 1)) :
    (threeBlockIndex k₁ k₂ k₃ ⟨1, i⟩ : ℕ) = k₁ + i.val := by
  rw [threeBlockIndex_val]; simp [threeBlockSizes]
@[simp, grind =] lemma threeBlockIndex_two_val {k₁ k₂ k₃ : ℕ}
    (i : Fin (threeBlockSizes k₁ k₂ k₃ 2)) :
    (threeBlockIndex k₁ k₂ k₃ ⟨2, i⟩ : ℕ) = k₁ + k₂ + i.val := by
  rw [threeBlockIndex_val]; simp [threeBlockSizes, Fin.sum_univ_two, add_assoc]

private lemma cast_threeBlock_apply {k₁ k₂ k₃ : ℕ}
    (M₁ : CycleMatrix k₁) (M₂ : CycleMatrix k₂) (M₃ : CycleMatrix k₃)
    (α₁ : Equiv.Perm (Fin k₁)) (α₂ : Equiv.Perm (Fin k₂)) (α₃ : Equiv.Perm (Fin k₃))
    (hα₁ : M₁.IsAutPerm α₁) (hα₂ : M₂.IsAutPerm α₂) (hα₃ : M₃.IsAutPerm α₃)
    (Θ : Fin 3 → Fin 3) (μ ν : Fin 3)
    (i : Fin (threeBlockSizes k₁ k₂ k₃ μ)) (j : Fin (threeBlockSizes k₁ k₂ k₃ ν)) :
    (threeBlockSizes_sum k₁ k₂ k₃ ▸
      thetaBlockCycleMatrix (threeBlockMatrices M₁ M₂ M₃) (threeBlockPerms α₁ α₂ α₃)
        (threeBlockIsAut M₁ M₂ M₃ α₁ α₂ α₃ hα₁ hα₂ hα₃) Θ)
      (threeBlockIndex k₁ k₂ k₃ ⟨μ, i⟩) (threeBlockIndex k₁ k₂ k₃ ⟨ν, j⟩) =
      threeBlockIndex k₁ k₂ k₃
        ⟨ν, if h : μ = ν then threeBlockMatrices M₁ M₂ M₃ ν (h ▸ i) j
          else if Θ μ = ν then threeBlockPerms α₁ α₂ α₃ ν j else j⟩ := by
  have hcast : ∀ {a b : ℕ} (hab : a = b) (T : CycleMatrix a) (x y : Fin a),
      (hab ▸ T) (finCongr hab x) (finCongr hab y) = finCongr hab (T x y) := by
    intro a b hab T x y; subst hab; rfl
  simp only [threeBlockIndex_def, Equiv.trans_apply]
  rw [hcast (threeBlockSizes_sum k₁ k₂ k₃), thetaBlockCycleMatrix_block]

/-- Cyclic $3 \times 3$ block cycle matrix with diagonal blocks `M₁, M₂, M₃` and off-diagonal
couplings $\alpha_1$ in $(1,0)$, $\alpha_2$ in $(2,1)$, $\alpha_3$ in $(0,2)$. -/
@[expose, nolint defsWithUnderscore]
def block3x3CyclicCycleMatrix {k₁ k₂ k₃ : ℕ}
    (M₁ : CycleMatrix k₁) (M₂ : CycleMatrix k₂) (M₃ : CycleMatrix k₃)
    (α₁ : Equiv.Perm (Fin k₁)) (α₂ : Equiv.Perm (Fin k₂)) (α₃ : Equiv.Perm (Fin k₃))
    (hα₁ : M₁.IsAutPerm α₁) (hα₂ : M₂.IsAutPerm α₂) (hα₃ : M₃.IsAutPerm α₃) :
    CycleMatrix (k₁ + k₂ + k₃) :=
  threeBlockSizes_sum k₁ k₂ k₃ ▸
    thetaBlockCycleMatrix (threeBlockMatrices M₁ M₂ M₃) (threeBlockPerms α₁ α₂ α₃)
      (threeBlockIsAut M₁ M₂ M₃ α₁ α₂ α₃ hα₁ hα₂ hα₃)
      (((Equiv.swap (0 : Fin 3) 1 * Equiv.swap 0 2 : Equiv.Perm (Fin 3)) : Fin 3 → Fin 3))
lemma block3x3CyclicCycleMatrix_def {k₁ k₂ k₃ : ℕ}
    (M₁ : CycleMatrix k₁) (M₂ : CycleMatrix k₂) (M₃ : CycleMatrix k₃)
    (α₁ : Equiv.Perm (Fin k₁)) (α₂ : Equiv.Perm (Fin k₂)) (α₃ : Equiv.Perm (Fin k₃))
    (hα₁ : M₁.IsAutPerm α₁) (hα₂ : M₂.IsAutPerm α₂) (hα₃ : M₃.IsAutPerm α₃) :
    block3x3CyclicCycleMatrix M₁ M₂ M₃ α₁ α₂ α₃ hα₁ hα₂ hα₃ =
      threeBlockSizes_sum k₁ k₂ k₃ ▸
        thetaBlockCycleMatrix (threeBlockMatrices M₁ M₂ M₃) (threeBlockPerms α₁ α₂ α₃)
          (threeBlockIsAut M₁ M₂ M₃ α₁ α₂ α₃ hα₁ hα₂ hα₃)
          (((Equiv.swap (0 : Fin 3) 1 * Equiv.swap 0 2 : Equiv.Perm (Fin 3)) : Fin 3 → Fin 3)) :=
  rfl

/-- Rule-consistent $3 \times 3$ transposition block cycle matrix for $\Theta = (0\,1)$ in `Fin 3`
($\alpha_2$ in block $(0,1)$, $\alpha_1$ in block $(1,0)$, identity elsewhere). -/
@[expose, nolint defsWithUnderscore]
def block3x3SwapCycleMatrix {k₁ k₂ k₃ : ℕ}
    (M₁ : CycleMatrix k₁) (M₂ : CycleMatrix k₂) (M₃ : CycleMatrix k₃)
    (α₁ : Equiv.Perm (Fin k₁)) (α₂ : Equiv.Perm (Fin k₂)) (α₃ : Equiv.Perm (Fin k₃))
    (hα₁ : M₁.IsAutPerm α₁) (hα₂ : M₂.IsAutPerm α₂) (hα₃ : M₃.IsAutPerm α₃) :
    CycleMatrix (k₁ + k₂ + k₃) :=
  threeBlockSizes_sum k₁ k₂ k₃ ▸
    thetaBlockCycleMatrix (threeBlockMatrices M₁ M₂ M₃) (threeBlockPerms α₁ α₂ α₃)
      (threeBlockIsAut M₁ M₂ M₃ α₁ α₂ α₃ hα₁ hα₂ hα₃) (Equiv.swap (0 : Fin 3) 1)
lemma block3x3SwapCycleMatrix_def {k₁ k₂ k₃ : ℕ}
    (M₁ : CycleMatrix k₁) (M₂ : CycleMatrix k₂) (M₃ : CycleMatrix k₃)
    (α₁ : Equiv.Perm (Fin k₁)) (α₂ : Equiv.Perm (Fin k₂)) (α₃ : Equiv.Perm (Fin k₃))
    (hα₁ : M₁.IsAutPerm α₁) (hα₂ : M₂.IsAutPerm α₂) (hα₃ : M₃.IsAutPerm α₃) :
    block3x3SwapCycleMatrix M₁ M₂ M₃ α₁ α₂ α₃ hα₁ hα₂ hα₃ =
      threeBlockSizes_sum k₁ k₂ k₃ ▸
        thetaBlockCycleMatrix (threeBlockMatrices M₁ M₂ M₃) (threeBlockPerms α₁ α₂ α₃)
          (threeBlockIsAut M₁ M₂ M₃ α₁ α₂ α₃ hα₁ hα₂ hα₃) (Equiv.swap (0 : Fin 3) 1) := rfl

/-- Second $3 \times 3$ block cycle matrix placement ($\alpha_2$ in block $(0,1)$, $\alpha_1$ in
block $(2,0)$, identity elsewhere), built via `Θ : 0 ↦ 1, 1 ↦ 1, 2 ↦ 0`. -/
@[expose, nolint defsWithUnderscore]
def block3x3PrintedSecondCycleMatrix {k₁ k₂ k₃ : ℕ}
    (M₁ : CycleMatrix k₁) (M₂ : CycleMatrix k₂) (M₃ : CycleMatrix k₃)
    (α₁ : Equiv.Perm (Fin k₁)) (α₂ : Equiv.Perm (Fin k₂)) (α₃ : Equiv.Perm (Fin k₃))
    (hα₁ : M₁.IsAutPerm α₁) (hα₂ : M₂.IsAutPerm α₂) (hα₃ : M₃.IsAutPerm α₃) :
    CycleMatrix (k₁ + k₂ + k₃) :=
  threeBlockSizes_sum k₁ k₂ k₃ ▸
    thetaBlockCycleMatrix (threeBlockMatrices M₁ M₂ M₃) (threeBlockPerms α₁ α₂ α₃)
      (threeBlockIsAut M₁ M₂ M₃ α₁ α₂ α₃ hα₁ hα₂ hα₃) ![1, 1, 0]
lemma block3x3PrintedSecondCycleMatrix_def {k₁ k₂ k₃ : ℕ}
    (M₁ : CycleMatrix k₁) (M₂ : CycleMatrix k₂) (M₃ : CycleMatrix k₃)
    (α₁ : Equiv.Perm (Fin k₁)) (α₂ : Equiv.Perm (Fin k₂)) (α₃ : Equiv.Perm (Fin k₃))
    (hα₁ : M₁.IsAutPerm α₁) (hα₂ : M₂.IsAutPerm α₂) (hα₃ : M₃.IsAutPerm α₃) :
    block3x3PrintedSecondCycleMatrix M₁ M₂ M₃ α₁ α₂ α₃ hα₁ hα₂ hα₃ =
      threeBlockSizes_sum k₁ k₂ k₃ ▸
        thetaBlockCycleMatrix (threeBlockMatrices M₁ M₂ M₃) (threeBlockPerms α₁ α₂ α₃)
          (threeBlockIsAut M₁ M₂ M₃ α₁ α₂ α₃ hα₁ hα₂ hα₃) ![1, 1, 0] := rfl

section Block3x3Evaluation

variable {k₁ k₂ k₃ : ℕ} (M₁ : CycleMatrix k₁) (M₂ : CycleMatrix k₂) (M₃ : CycleMatrix k₃)
  (α₁ : Equiv.Perm (Fin k₁)) (α₂ : Equiv.Perm (Fin k₂)) (α₃ : Equiv.Perm (Fin k₃))
  (hα₁ : M₁.IsAutPerm α₁) (hα₂ : M₂.IsAutPerm α₂) (hα₃ : M₃.IsAutPerm α₃)

@[simp, grind =] theorem threeBlockMatrices_zero : threeBlockMatrices M₁ M₂ M₃ 0 = M₁ := rfl
@[simp, grind =] theorem threeBlockMatrices_one : threeBlockMatrices M₁ M₂ M₃ 1 = M₂ := rfl
@[simp, grind =] theorem threeBlockMatrices_two : threeBlockMatrices M₁ M₂ M₃ 2 = M₃ := rfl
@[simp, grind =] theorem threeBlockPerms_zero : threeBlockPerms α₁ α₂ α₃ 0 = α₁ := rfl
@[simp, grind =] theorem threeBlockPerms_one : threeBlockPerms α₁ α₂ α₃ 1 = α₂ := rfl
@[simp, grind =] theorem threeBlockPerms_two : threeBlockPerms α₁ α₂ α₃ 2 = α₃ := rfl

/-- Block-indexed evaluation of `block3x3CyclicCycleMatrix`. -/
@[simp, grind =] theorem block3x3CyclicCycleMatrix_block (μ ν : Fin 3)
    (i : Fin (threeBlockSizes k₁ k₂ k₃ μ)) (j : Fin (threeBlockSizes k₁ k₂ k₃ ν)) :
    block3x3CyclicCycleMatrix M₁ M₂ M₃ α₁ α₂ α₃ hα₁ hα₂ hα₃
        (threeBlockIndex k₁ k₂ k₃ ⟨μ, i⟩) (threeBlockIndex k₁ k₂ k₃ ⟨ν, j⟩) =
      threeBlockIndex k₁ k₂ k₃
        ⟨ν, if h : μ = ν then threeBlockMatrices M₁ M₂ M₃ ν (h ▸ i) j
          else if ![2, 0, 1] μ = ν then threeBlockPerms α₁ α₂ α₃ ν j else j⟩ := by
  have hΘ : (((Equiv.swap (0 : Fin 3) 1 * Equiv.swap 0 2 : Equiv.Perm (Fin 3)) :
      Fin 3 → Fin 3)) = ![2, 0, 1] := by decide
  rw [block3x3CyclicCycleMatrix_def, hΘ]
  exact cast_threeBlock_apply M₁ M₂ M₃ α₁ α₂ α₃ hα₁ hα₂ hα₃ _ μ ν i j

/-- Block-indexed evaluation of `block3x3SwapCycleMatrix`. -/
@[simp, grind =] theorem block3x3SwapCycleMatrix_block (μ ν : Fin 3)
    (i : Fin (threeBlockSizes k₁ k₂ k₃ μ)) (j : Fin (threeBlockSizes k₁ k₂ k₃ ν)) :
    block3x3SwapCycleMatrix M₁ M₂ M₃ α₁ α₂ α₃ hα₁ hα₂ hα₃
        (threeBlockIndex k₁ k₂ k₃ ⟨μ, i⟩) (threeBlockIndex k₁ k₂ k₃ ⟨ν, j⟩) =
      threeBlockIndex k₁ k₂ k₃
        ⟨ν, if h : μ = ν then threeBlockMatrices M₁ M₂ M₃ ν (h ▸ i) j
          else if ![1, 0, 2] μ = ν then threeBlockPerms α₁ α₂ α₃ ν j else j⟩ := by
  have hΘ : ((Equiv.swap (0 : Fin 3) 1 : Equiv.Perm (Fin 3)) : Fin 3 → Fin 3) = ![1, 0, 2] := by
    decide
  rw [block3x3SwapCycleMatrix_def, hΘ]
  exact cast_threeBlock_apply M₁ M₂ M₃ α₁ α₂ α₃ hα₁ hα₂ hα₃ _ μ ν i j

/-- Block-indexed evaluation of `block3x3PrintedSecondCycleMatrix`. -/
@[simp, grind =] theorem block3x3PrintedSecondCycleMatrix_block (μ ν : Fin 3)
    (i : Fin (threeBlockSizes k₁ k₂ k₃ μ)) (j : Fin (threeBlockSizes k₁ k₂ k₃ ν)) :
    block3x3PrintedSecondCycleMatrix M₁ M₂ M₃ α₁ α₂ α₃ hα₁ hα₂ hα₃
        (threeBlockIndex k₁ k₂ k₃ ⟨μ, i⟩) (threeBlockIndex k₁ k₂ k₃ ⟨ν, j⟩) =
      threeBlockIndex k₁ k₂ k₃
        ⟨ν, if h : μ = ν then threeBlockMatrices M₁ M₂ M₃ ν (h ▸ i) j
          else if ![1, 1, 0] μ = ν then threeBlockPerms α₁ α₂ α₃ ν j else j⟩ := by
  rw [block3x3PrintedSecondCycleMatrix_def]
  exact cast_threeBlock_apply M₁ M₂ M₃ α₁ α₂ α₃ hα₁ hα₂ hα₃ _ μ ν i j

end Block3x3Evaluation

/-- First $9 \times 9$ cycle matrix $A$ with trivial blocks of sizes $4, 3, 2$ and couplings
$\alpha_1 = (0\,1)(2\,3)$, $\alpha_2 = (0\,1\,2)$, $\alpha_3 = (0\,1)$. -/
@[expose, nolint defsWithUnderscore]
def exampleNineA : CycleMatrix 9 where
  toMatrix := Matrix.of
    ![![0, 1, 2, 3, 5, 6, 4, 7, 8], ![0, 1, 2, 3, 5, 6, 4, 7, 8], ![0, 1, 2, 3, 5, 6, 4, 7, 8],
      ![0, 1, 2, 3, 5, 6, 4, 7, 8], ![0, 1, 2, 3, 4, 5, 6, 8, 7], ![0, 1, 2, 3, 4, 5, 6, 8, 7],
      ![0, 1, 2, 3, 4, 5, 6, 8, 7], ![1, 0, 3, 2, 4, 5, 6, 7, 8], ![1, 0, 3, 2, 4, 5, 6, 7, 8]]
  isCycleMatrix' := by decide

/-- Second $9 \times 9$ cycle matrix $B$ with trivial blocks of sizes $4, 3, 2$, the same
automorphisms $\alpha_1, \alpha_2, \alpha_3$, and the inverse $3$-cycle $\Theta^{-1}$. -/
@[expose, nolint defsWithUnderscore]
def exampleNineB : CycleMatrix 9 where
  toMatrix := Matrix.of
    ![![0, 1, 2, 3, 4, 5, 6, 8, 7], ![0, 1, 2, 3, 4, 5, 6, 8, 7], ![0, 1, 2, 3, 4, 5, 6, 8, 7],
      ![0, 1, 2, 3, 4, 5, 6, 8, 7], ![1, 0, 3, 2, 4, 5, 6, 7, 8], ![1, 0, 3, 2, 4, 5, 6, 7, 8],
      ![1, 0, 3, 2, 4, 5, 6, 7, 8], ![0, 1, 2, 3, 5, 6, 4, 7, 8], ![0, 1, 2, 3, 5, 6, 4, 7, 8]]
  isCycleMatrix' := by decide

/-- Sum of `threeBlockSizes 4 3 2` equals `9`. -/
lemma block3x3_size_432 : ∑ μ : Fin 3, threeBlockSizes 4 3 2 μ = 9 := threeBlockSizes_sum 4 3 2

private lemma eq_theta_nine {Θ : Fin 3 → Fin 3} (A : CycleMatrix 9)
    (hA : ∀ (μ ν : Fin 3) (i : Fin (threeBlockSizes 4 3 2 μ)) (j : Fin (threeBlockSizes 4 3 2 ν)),
      A (threeBlockIndex 4 3 2 ⟨μ, i⟩) (threeBlockIndex 4 3 2 ⟨ν, j⟩) =
        threeBlockIndex 4 3 2 ⟨ν,
          if h : μ = ν then threeBlockMatrices (trivial 4) (trivial 3) (trivial 2) ν (h ▸ i) j
          else if Θ μ = ν then
            threeBlockPerms (Equiv.swap 0 1 * Equiv.swap 2 3)
              (Equiv.addRight (1 : Fin 3)) (Equiv.swap 0 1) ν j else j⟩) :
    A = block3x3_size_432 ▸
      thetaBlockCycleMatrix (threeBlockMatrices (trivial 4) (trivial 3) (trivial 2))
        (threeBlockPerms (Equiv.swap 0 1 * Equiv.swap 2 3)
          (Equiv.addRight (1 : Fin 3)) (Equiv.swap 0 1))
        (threeBlockIsAut (trivial 4) (trivial 3) (trivial 2)
          (Equiv.swap 0 1 * Equiv.swap 2 3) (Equiv.addRight (1 : Fin 3)) (Equiv.swap 0 1)
          (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)) Θ := by
  ext a b; obtain ⟨⟨μ, i⟩, rfl⟩ := (threeBlockIndex 4 3 2).surjective a
  obtain ⟨⟨ν, j⟩, rfl⟩ := (threeBlockIndex 4 3 2).surjective b
  exact congrArg Fin.val ((hA μ ν i j).trans
    (cast_threeBlock_apply (trivial 4) (trivial 3) (trivial 2)
      (Equiv.swap 0 1 * Equiv.swap 2 3) (Equiv.addRight (1 : Fin 3)) (Equiv.swap 0 1)
      (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) Θ μ ν i j).symm)

/-- `exampleNineA` coincides with the $\Theta$-coupled $3 \times 3$ block cycle matrix for
$\Theta = (0\,1\,2)$ on blocks of sizes $4, 3, 2$. -/
theorem exampleNineA_eq_theta :
    exampleNineA = block3x3_size_432 ▸
      thetaBlockCycleMatrix (threeBlockMatrices (trivial 4) (trivial 3) (trivial 2))
        (threeBlockPerms (Equiv.swap 0 1 * Equiv.swap 2 3)
          (Equiv.addRight (1 : Fin 3)) (Equiv.swap 0 1))
        (threeBlockIsAut (trivial 4) (trivial 3) (trivial 2)
          (Equiv.swap 0 1 * Equiv.swap 2 3) (Equiv.addRight (1 : Fin 3)) (Equiv.swap 0 1)
          (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl))
        (((Equiv.swap (0 : Fin 3) 2 * Equiv.swap 0 1 : Equiv.Perm (Fin 3)) : Fin 3 → Fin 3)) := by
  refine eq_theta_nine exampleNineA fun μ ν i j ↦ ?_
  fin_cases μ <;> fin_cases ν <;> fin_cases i <;> fin_cases j <;> decide

/-- `exampleNineB` coincides with the $\Theta$-coupled $3 \times 3$ block cycle matrix on
`trivial 4`, `trivial 3`, and `trivial 2` for $\Theta = (0\,2\,1)$. -/
theorem exampleNineB_eq_theta :
    exampleNineB = block3x3_size_432 ▸
      thetaBlockCycleMatrix (threeBlockMatrices (trivial 4) (trivial 3) (trivial 2))
        (threeBlockPerms (Equiv.swap 0 1 * Equiv.swap 2 3)
          (Equiv.addRight (1 : Fin 3)) (Equiv.swap 0 1))
        (threeBlockIsAut (trivial 4) (trivial 3) (trivial 2)
          (Equiv.swap 0 1 * Equiv.swap 2 3) (Equiv.addRight (1 : Fin 3)) (Equiv.swap 0 1)
          (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl))
        (((Equiv.swap (0 : Fin 3) 1 * Equiv.swap 0 2 : Equiv.Perm (Fin 3)) : Fin 3 → Fin 3)) := by
  refine eq_theta_nine exampleNineB fun μ ν i j ↦ ?_
  fin_cases μ <;> fin_cases ν <;> fin_cases i <;> fin_cases j <;> decide

/-- `exampleNineB` equals `block3x3CyclicCycleMatrix` instantiated on `trivial 4`, `trivial 3`, and
`trivial 2` with couplings `(0 1)(2 3)`, `(0 1 2)`, and `(0 1)`. -/
theorem exampleNineB_eq_block3x3CyclicCycleMatrix :
    exampleNineB = block3x3CyclicCycleMatrix (trivial 4) (trivial 3) (trivial 2)
      (Equiv.swap 0 1 * Equiv.swap 2 3) (Equiv.addRight (1 : Fin 3)) (Equiv.swap 0 1)
      (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) :=
  exampleNineB_eq_theta

/-- Entrywise check that `exampleNineA` matches the printed $9 \times 9$ cycle matrix $A$. -/
theorem exampleNineA_intMatrix_eq :
    exampleNineA.intMatrix = Matrix.of
      ![![1, 2, 3, 4, 6, 7, 5, 8, 9], ![1, 2, 3, 4, 6, 7, 5, 8, 9], ![1, 2, 3, 4, 6, 7, 5, 8, 9],
        ![1, 2, 3, 4, 6, 7, 5, 8, 9], ![1, 2, 3, 4, 5, 6, 7, 9, 8], ![1, 2, 3, 4, 5, 6, 7, 9, 8],
        ![1, 2, 3, 4, 5, 6, 7, 9, 8], ![2, 1, 4, 3, 5, 6, 7, 8, 9], ![2, 1, 4, 3, 5, 6, 7, 8, 9]] :=
  by decide

/-- Entrywise check that `exampleNineB` matches the printed $9 \times 9$ cycle matrix $B$. -/
theorem exampleNineB_intMatrix_eq :
    exampleNineB.intMatrix = Matrix.of
      ![![1, 2, 3, 4, 5, 6, 7, 9, 8], ![1, 2, 3, 4, 5, 6, 7, 9, 8], ![1, 2, 3, 4, 5, 6, 7, 9, 8],
        ![1, 2, 3, 4, 5, 6, 7, 9, 8], ![2, 1, 4, 3, 5, 6, 7, 8, 9], ![2, 1, 4, 3, 5, 6, 7, 8, 9],
        ![2, 1, 4, 3, 5, 6, 7, 8, 9], ![1, 2, 3, 4, 6, 7, 5, 8, 9], ![1, 2, 3, 4, 6, 7, 5, 8, 9]] :=
  by decide

/-- The two $9 \times 9$ cycle matrices `exampleNineA` and `exampleNineB` are not isomorphic. -/
theorem not_isIsomorphic_exampleNine : ¬ exampleNineA.IsIsomorphic exampleNineB := by
  intro hiso; obtain ⟨α, hα⟩ := (isIsomorphic_iff_exists_perm exampleNineA exampleNineB).mp hiso
  have hcubeA : ∀ i : Fin 9, i.val < 4 →
      exampleNineA (exampleNineA (exampleNineA i 4) 4) 4 = 4 ∧ exampleNineA i 4 ≠ 4 := fun i hi ↦ by
    fin_cases i <;> first | exact ⟨by decide, by decide⟩ | contradiction
  have hsqB : ∀ j : Fin 9, j.val < 7 → ∀ y : Fin 9, exampleNineB j (exampleNineB j y) = y := by
    intro j hj y; fin_cases j <;> first | (fin_cases y <;> decide) | contradiction
  have hmap : ∀ i : Fin 9, i.val < 4 → 7 ≤ (α i).val := fun i hi ↦ by
    by_contra! hlt
    have hpow3 : ∀ z : Fin 9, exampleNineA i (exampleNineA i (exampleNineA i z)) = z := fun z ↦ by
      fin_cases i <;> first | (fin_cases z <;> decide) | contradiction
    have hpow2A : ∀ z : Fin 9, exampleNineA i (exampleNineA i z) = z := fun z ↦ by
      have hz := hsqB (α i) hlt (α z); rw [← hα, ← hα] at hz; exact α.injective hz
    have h3 := hpow3 4; rw [hpow2A (exampleNineA i 4)] at h3; exact (hcubeA i hi).2 h3
  have hinj : ({0, 1, 2, 3} : Finset (Fin 9)).card ≤
      ((Finset.univ.filter fun j : Fin 9 ↦ 7 ≤ j.val)).card :=
    Finset.card_le_card_of_injOn α (fun i hi ↦ Finset.mem_coe.mpr <| Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, hmap i (by
        simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hi
        rcases hi with rfl | rfl | rfl | rfl <;> decide)⟩) fun _ _ _ _ h ↦ α.injective h
  have hc1 : ({0, 1, 2, 3} : Finset (Fin 9)).card = 4 := by decide
  have hc2 : ((Finset.univ.filter fun j : Fin 9 ↦ 7 ≤ j.val)).card = 2 := by decide
  omega

end ThetaBlockConstructions
end CycleMatrix
end Papers.arxiv_2303_09398
