module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anton Baranov, Andrei Lishanskii, Dimitris
   Papathanasiou, "Hypercyclic shifts on lattice graphs", arXiv:2312.13934v1,
   https://arxiv.org/abs/2312.13934v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Basis.Defs
public import Papers.arxiv_2312_13934.QuarterLattice

import PaperLib.Dynamics.LinearDynamics.Chaos.Hypercyclicity
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Vandermonde

/-!
# Vandermonde Diagonal Basis Proof of Quarter-Plane Topological Mixing

This module formalizes the **second proof of Statement 1 of Theorem `\ref{nxn}`** in
`arXiv:2312.13934v1` (Section 4) via Vandermonde diagonal bases and the full-sequence
Hypercyclicity Criterion, proved entirely under standard Lean axioms:

1. **Diagonal subspaces $X_k$ and finite-support dense subspace $Y$**:
   `quarterDiagSubspace basis k` spans the $(k + 1)$-dimensional diagonal space
   $\mathrm{span}\{e_{k-j, j} : 0 \le j \le k\}$, and `quarterFiniteDiagSubspace basis` is the
   supremum $\bigvee_{k=0}^\infty X_k = \mathrm{span}\{e_v : v \in \mathbb{N} \times \mathbb{N}\}$,
   which is dense in both $\ell^p(V_\infty, \mu)$ ($1 \le p < \infty$) and $c_0(V_\infty, \mu)$.
2. **Vandermonde diagonal basis**: for any injective real sequence $a : \mathbb{N} \to \mathbb{R}$,
   the vectors $f_i^k = \sum_{j=0}^k a_i^j e_{k-j, j}$ ($0 \le i \le k$) form a basis
   `vandermondeDiagBasis` of $X_k$ because their coefficient matrix is a Vandermonde matrix with
   nonzero determinant (`Matrix.det_vandermonde_ne_zero_iff`).
3. **Explicit right inverses $R_n$ and algebraic identities**: defining
   $R_n f_i^k = (1 + a_i)^{-n} \sum_{j=0}^{k+n} a_i^j e_{k+n-j, j}$, extending linearly first to
   $X_k \to X_{k+n}$ (`quarterRightInvDiagMap`) and then to $Y \to X$
   (`quarterRightInvSubspaceMap`), we prove the explicit basis iterate formula for
   $B^n e_{i,j}$, $(B^n)(R_n f_i^k) = f_i^k$, $B^n f_i^k = 0$ for $n > k$, and hence
   $(B^n)(R_n y) = y$ and $B^n y \to 0$ for every $y \in Y$.
4. **Geometric norm decay and Hypercyclicity Criterion**: when $|\mu_{i,j}| \le C r^{i+j}$ with
   $1 < r < 2$, choosing $a_i = 1 - (2 - r)/(i + 2) \in (r - 1, 1)$ yields geometric decay
   $\|R_n f_i^k\| \to 0$ on $\ell^p(V_\infty, \mu)$ ($1 \le p < \infty$) and $c_0(V_\infty, \mu)$,
   so the full-sequence Hypercyclicity Criterion yields `Dynamics.IsTopologicallyMixing ⇑B` (and
   hence hypercyclicity).

## Main declarations

- **Diagonal subspaces and Vandermonde basis**:
  `Papers.arxiv_2312_13934.quarterDiagSubspace`,
  `Papers.arxiv_2312_13934.quarterFiniteDiagSubspace`,
  `Papers.arxiv_2312_13934.finrank_quarterDiagSubspace`,
  `Papers.arxiv_2312_13934.vandermondeDiagVec`,
  `Papers.arxiv_2312_13934.vandermondeDiagBasis`.
- **Right inverse $R_n$ and iterate identities**:
  `Papers.arxiv_2312_13934.quarterRightInvDiagVec`,
  `Papers.arxiv_2312_13934.quarterRightInvDiagMap`,
  `Papers.arxiv_2312_13934.quarterRightInvSubspaceMap`,
  `Papers.arxiv_2312_13934.quarterRightInvSeq`,
  `Papers.arxiv_2312_13934.quarter_pow_basisVec`,
  `Papers.arxiv_2312_13934.quarter_pow_vandermondeDiagVec_eq_zero_of_lt`,
  `Papers.arxiv_2312_13934.quarter_pow_rightInvDiagVec`,
  `Papers.arxiv_2312_13934.quarter_pow_quarterRightInvSeq`.
- **Geometric estimates and headline mixing theorems**:
  `Papers.arxiv_2312_13934.quarterVandermondeSeq`,
  `Papers.arxiv_2312_13934.norm_quarterRightInvDiagVec_lp_le`,
  `Papers.arxiv_2312_13934.norm_quarterRightInvDiagVec_c0_le`,
  `Papers.arxiv_2312_13934.rootedQuarter_isTopologicallyMixing_vandermonde_lp_of_eventually_le`,
  `Papers.arxiv_2312_13934.rootedQuarter_isTopologicallyMixing_vandermonde_c0_of_eventually_le`,
  `Papers.arxiv_2312_13934.rootedQuarter_isTopologicallyMixing_vandermonde_lp`,
  `Papers.arxiv_2312_13934.rootedQuarter_isTopologicallyMixing_vandermonde_c0`,
  `Papers.arxiv_2312_13934.rootedQuarter_isHypercyclic_vandermonde_lp`,
  `Papers.arxiv_2312_13934.rootedQuarter_isHypercyclic_vandermonde_c0`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2312.13934v1`, Section 4,
Second proof of Statement 1 of `\label{nxn}`).

## Formalization Notes

None.
-/

public section

open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2312_13934

/-! ### 1. Diagonal subspaces $X_k$ and finite-support dense subspace $Y$ -/

section DiagonalSubspaces

/-- The $k$-th diagonal subspace $X_k = \mathrm{span}\{e_{k-j, j} : 0 \le j \le k\}$ in `X`. -/
def quarterDiagSubspace {X : Type*} [AddCommGroup X] [Module ℂ X]
    (basis : ℕ × ℕ → X) (k : ℕ) : Submodule ℂ X :=
  Submodule.span ℂ (Set.range fun j : Fin (k + 1) ↦ basis (k - j.1, j.1))

lemma quarterDiagSubspace_def {X : Type*} [AddCommGroup X] [Module ℂ X]
    (basis : ℕ × ℕ → X) (k : ℕ) :
    quarterDiagSubspace basis k =
      Submodule.span ℂ (Set.range fun j : Fin (k + 1) ↦ basis (k - j.1, j.1)) := by
  rfl

lemma basis_mem_quarterDiagSubspace {X : Type*} [AddCommGroup X] [Module ℂ X]
    (basis : ℕ × ℕ → X) (i j : ℕ) :
    basis (i, j) ∈ quarterDiagSubspace basis (i + j) := by
  refine Submodule.subset_span ⟨⟨j, Nat.lt_succ_of_le (Nat.le_add_left j i)⟩, ?_⟩
  simp

lemma quarterDiagSubspace_eq_span_antidiag {X : Type*} [AddCommGroup X] [Module ℂ X]
    (basis : ℕ × ℕ → X) (k : ℕ) :
    quarterDiagSubspace basis k = Submodule.span ℂ (basis '' {v : ℕ × ℕ | v.1 + v.2 = k}) := by
  rw [quarterDiagSubspace_def]
  congr 1
  ext x
  constructor
  · rintro ⟨j, rfl⟩
    exact ⟨(k - j.1, j.1), Nat.sub_add_cancel (Nat.lt_succ_iff.mp j.isLt), rfl⟩
  · rintro ⟨⟨i, j⟩, hij, rfl⟩
    change i + j = k at hij
    refine ⟨⟨j, Nat.lt_succ_of_le (by omega)⟩, ?_⟩
    have : k - j = i := by omega
    dsimp only; rw [this]

/-- The algebraic sum $Y = \bigvee_{k=0}^\infty X_k$ of all diagonal subspaces in `X`. -/
def quarterFiniteDiagSubspace {X : Type*} [AddCommGroup X] [Module ℂ X]
    (basis : ℕ × ℕ → X) : Submodule ℂ X :=
  ⨆ k : ℕ, quarterDiagSubspace basis k

lemma quarterFiniteDiagSubspace_def {X : Type*} [AddCommGroup X] [Module ℂ X]
    (basis : ℕ × ℕ → X) :
    quarterFiniteDiagSubspace basis = ⨆ k : ℕ, quarterDiagSubspace basis k := by
  rfl

lemma quarterDiagSubspace_le_finite {X : Type*} [AddCommGroup X] [Module ℂ X]
    (basis : ℕ × ℕ → X) (k : ℕ) :
    quarterDiagSubspace basis k ≤ quarterFiniteDiagSubspace basis := by
  rw [quarterFiniteDiagSubspace_def]
  exact le_iSup (quarterDiagSubspace basis) k

lemma mem_quarterFiniteDiagSubspace_of_mem {X : Type*} [AddCommGroup X] [Module ℂ X]
    {basis : ℕ × ℕ → X} {k : ℕ} {x : X} (hx : x ∈ quarterDiagSubspace basis k) :
    x ∈ quarterFiniteDiagSubspace basis :=
  quarterDiagSubspace_le_finite basis k hx

theorem quarterFiniteDiagSubspace_eq_span_range {X : Type*} [AddCommGroup X] [Module ℂ X]
    (basis : ℕ × ℕ → X) :
    quarterFiniteDiagSubspace basis = Submodule.span ℂ (Set.range basis) := by
  refine le_antisymm ?_ ?_
  · refine iSup_le fun k ↦ Submodule.span_le.mpr ?_
    rintro x ⟨j, rfl⟩
    exact Submodule.subset_span ⟨(k - j.1, j.1), rfl⟩
  · refine Submodule.span_le.mpr ?_
    rintro x ⟨⟨i, j⟩, rfl⟩
    exact Submodule.mem_iSup_of_mem (i + j) (basis_mem_quarterDiagSubspace basis i j)

theorem dense_quarterFiniteDiagSubspace {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {basis : ℕ × ℕ → X} (hDense : Dense (Submodule.span ℂ (Set.range basis) : Set X)) :
    Dense (quarterFiniteDiagSubspace basis : Set X) := by
  rw [quarterFiniteDiagSubspace_eq_span_range]
  exact hDense

private def evalLinearMap {X : Type*} [AddCommGroup X] [Module ℂ X]
    (eval : X → ℕ × ℕ → ℂ)
    (heval_add : ∀ f g v, eval (f + g) v = eval f v + eval g v)
    (heval_smul : ∀ c f v, eval (c • f) v = c * eval f v) :
    X →ₗ[ℂ] (ℕ × ℕ → ℂ) where
  toFun := eval
  map_add' f g := funext (heval_add f g)
  map_smul' c f := funext (heval_smul c f)

theorem linearIndependent_quarterBasis {X : Type*} [AddCommGroup X] [Module ℂ X]
    {eval : X → ℕ × ℕ → ℂ} {basis : ℕ × ℕ → X}
    (heval_add : ∀ f g v, eval (f + g) v = eval f v + eval g v)
    (heval_smul : ∀ c f v, eval (c • f) v = c * eval f v)
    (heval_basis : ∀ u v, eval (basis u) v = if v = u then 1 else 0) :
    LinearIndependent ℂ basis := by
  let L := evalLinearMap eval heval_add heval_smul
  rw [linearIndependent_iff]
  intro l hl
  ext u
  have h0 : L (l.linearCombination ℂ basis) u = 0 := by rw [hl, map_zero]; rfl
  simp only [Finsupp.linearCombination_apply, Finsupp.sum, map_sum, map_smul, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul] at h0
  have hsum : ∑ x ∈ l.support, l x * L (basis x) u = if u ∈ l.support then l u else 0 := by
    by_cases hu : u ∈ l.support
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hu h, Finset.sum_eq_single u]
      · simp [L, evalLinearMap, heval_basis u u]
      · intro x _ hxu
        have hne : u ≠ x := hxu.symm
        simp [L, evalLinearMap, heval_basis x u, hne]
      · exact fun h ↦ absurd hu h
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hu]
      refine Finset.sum_eq_zero fun x hx ↦ ?_
      have hne : u ≠ x := fun h ↦ hu (h ▸ hx)
      simp [L, evalLinearMap, heval_basis x u, hne]
  rw [hsum] at h0
  by_cases hu : u ∈ l.support
  · simpa only [hu, ↓reduceIte, Finsupp.coe_zero, Pi.zero_apply] using h0
  · exact Finsupp.notMem_support_iff.mp hu

theorem linearIndependent_stdDiagVec {X : Type*} [AddCommGroup X] [Module ℂ X]
    {eval : X → ℕ × ℕ → ℂ} {basis : ℕ × ℕ → X}
    (heval_add : ∀ f g v, eval (f + g) v = eval f v + eval g v)
    (heval_smul : ∀ c f v, eval (c • f) v = c * eval f v)
    (heval_basis : ∀ u v, eval (basis u) v = if v = u then 1 else 0)
    (k : ℕ) :
    LinearIndependent ℂ (fun j : Fin (k + 1) ↦ basis (k - j.1, j.1)) := by
  have hinj : Function.Injective (fun j : Fin (k + 1) ↦ (k - j.1, j.1)) := fun j₁ j₂ h ↦
    Fin.ext (congrArg Prod.snd h)
  exact (linearIndependent_quarterBasis heval_add heval_smul heval_basis).comp _ hinj

/-- Each diagonal subspace $X_k$ has complex dimension $k + 1$. -/
theorem finrank_quarterDiagSubspace {X : Type*} [AddCommGroup X] [Module ℂ X]
    {eval : X → ℕ × ℕ → ℂ} {basis : ℕ × ℕ → X}
    (heval_add : ∀ f g v, eval (f + g) v = eval f v + eval g v)
    (heval_smul : ∀ c f v, eval (c • f) v = c * eval f v)
    (heval_basis : ∀ u v, eval (basis u) v = if v = u then 1 else 0)
    (k : ℕ) :
    Module.finrank ℂ (quarterDiagSubspace basis k) = k + 1 := by
  rw [quarterDiagSubspace_def,
    finrank_span_eq_card (linearIndependent_stdDiagVec heval_add heval_smul heval_basis k),
    Fintype.card_fin]

/-- The standard basis $\{e_{k-j, j}\}_{j=0}^k$ of the diagonal subspace $X_k$. -/
noncomputable def stdDiagBasis {X : Type*} [AddCommGroup X] [Module ℂ X]
    {eval : X → ℕ × ℕ → ℂ} {basis : ℕ × ℕ → X}
    (heval_add : ∀ f g v, eval (f + g) v = eval f v + eval g v)
    (heval_smul : ∀ c f v, eval (c • f) v = c * eval f v)
    (heval_basis : ∀ u v, eval (basis u) v = if v = u then 1 else 0)
    (k : ℕ) :
    Module.Basis (Fin (k + 1)) ℂ (quarterDiagSubspace basis k) :=
  (Module.Basis.span (linearIndependent_stdDiagVec heval_add heval_smul heval_basis k)).map
    (LinearEquiv.ofEq _ _ (quarterDiagSubspace_def basis k).symm)

@[simp] lemma stdDiagBasis_coe_apply {X : Type*} [AddCommGroup X] [Module ℂ X]
    {eval : X → ℕ × ℕ → ℂ} {basis : ℕ × ℕ → X}
    (heval_add : ∀ f g v, eval (f + g) v = eval f v + eval g v)
    (heval_smul : ∀ c f v, eval (c • f) v = c * eval f v)
    (heval_basis : ∀ u v, eval (basis u) v = if v = u then 1 else 0)
    (k : ℕ) (j : Fin (k + 1)) :
    (stdDiagBasis heval_add heval_smul heval_basis k j : X) = basis (k - j.1, j.1) := by
  dsimp only [stdDiagBasis]
  simp [Module.Basis.span_apply]

end DiagonalSubspaces

/-! ### 2. Vandermonde diagonal basis $\{f_i^k\}_{i=0}^k$ on $X_k$ -/

section VandermondeBasis

/-- The Vandermonde diagonal vector $f_i^k = \sum_{j=0}^k a_i^j e_{k-j, j}$ in $X$. -/
def vandermondeDiagVec {X : Type*} [AddCommGroup X] [Module ℂ X]
    (basis : ℕ × ℕ → X) (a : ℕ → ℝ) (k : ℕ) (i : Fin (k + 1)) : X :=
  ∑ j ∈ Finset.range (k + 1), ((a i.1 : ℂ) ^ j) • basis (k - j, j)

lemma vandermondeDiagVec_def {X : Type*} [AddCommGroup X] [Module ℂ X]
    (basis : ℕ × ℕ → X) (a : ℕ → ℝ) (k : ℕ) (i : Fin (k + 1)) :
    vandermondeDiagVec basis a k i =
      ∑ j ∈ Finset.range (k + 1), ((a i.1 : ℂ) ^ j) • basis (k - j, j) := by
  rfl

lemma vandermondeDiagVec_mem_quarterDiagSubspace {X : Type*} [AddCommGroup X] [Module ℂ X]
    (basis : ℕ × ℕ → X) (a : ℕ → ℝ) (k : ℕ) (i : Fin (k + 1)) :
    vandermondeDiagVec basis a k i ∈ quarterDiagSubspace basis k := by
  refine Submodule.sum_mem _ fun j hj ↦ Submodule.smul_mem _ _ ?_
  exact Submodule.subset_span ⟨⟨j, Finset.mem_range.mp hj⟩, rfl⟩

/-- `vandermondeDiagVec` viewed inside `quarterDiagSubspace basis k`. -/
def vandermondeDiagSubVec {X : Type*} [AddCommGroup X] [Module ℂ X]
    (basis : ℕ × ℕ → X) (a : ℕ → ℝ) (k : ℕ) (i : Fin (k + 1)) :
    quarterDiagSubspace basis k :=
  ⟨vandermondeDiagVec basis a k i, vandermondeDiagVec_mem_quarterDiagSubspace basis a k i⟩

@[simp] lemma coe_vandermondeDiagSubVec {X : Type*} [AddCommGroup X] [Module ℂ X]
    (basis : ℕ × ℕ → X) (a : ℕ → ℝ) (k : ℕ) (i : Fin (k + 1)) :
    (vandermondeDiagSubVec basis a k i : X) = vandermondeDiagVec basis a k i := by
  rfl

lemma eval_vandermondeDiagVec {X : Type*} [AddCommGroup X] [Module ℂ X]
    {eval : X → ℕ × ℕ → ℂ} {basis : ℕ × ℕ → X}
    (heval_add : ∀ f g v, eval (f + g) v = eval f v + eval g v)
    (heval_smul : ∀ c f v, eval (c • f) v = c * eval f v)
    (heval_basis : ∀ u v, eval (basis u) v = if v = u then 1 else 0)
    (a : ℕ → ℝ) (k : ℕ) (i : Fin (k + 1)) (u w : ℕ) :
    eval (vandermondeDiagVec basis a k i) (u, w) =
      if u + w = k then (a i.1 : ℂ) ^ w else 0 := by
  let L := evalLinearMap eval heval_add heval_smul
  change L (∑ j ∈ Finset.range (k + 1), ((a i.1 : ℂ) ^ j) • basis (k - j, j)) (u, w) = _
  simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  by_cases hsum : u + w = k
  · have hw_mem : w ∈ Finset.range (k + 1) := Finset.mem_range.mpr (by omega)
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hsum h, Finset.sum_eq_single w]
    · have hk_sub : k - w = u := by omega
      simp [L, evalLinearMap, heval_basis, hk_sub]
    · intro j _ hjw
      have hne : (u, w) ≠ (k - j, j) := fun h ↦ hjw (congrArg Prod.snd h).symm
      simp [L, evalLinearMap, heval_basis, hne]
    · exact fun h ↦ absurd hw_mem h
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hsum]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hj_le : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hne : (u, w) ≠ (k - j, j) := fun h ↦ by
      have hu : u = k - j := congrArg Prod.fst h
      have hw : w = j := congrArg Prod.snd h
      omega
    simp [L, evalLinearMap, heval_basis, hne]

theorem linearIndependent_vandermondeDiagSubVec {X : Type*} [AddCommGroup X] [Module ℂ X]
    {eval : X → ℕ × ℕ → ℂ} {basis : ℕ × ℕ → X}
    (heval_add : ∀ f g v, eval (f + g) v = eval f v + eval g v)
    (heval_smul : ∀ c f v, eval (c • f) v = c * eval f v)
    (heval_basis : ∀ u v, eval (basis u) v = if v = u then 1 else 0)
    {a : ℕ → ℝ} (ha : Function.Injective a) (k : ℕ) :
    LinearIndependent ℂ (vandermondeDiagSubVec basis a k) := by
  let v : Fin (k + 1) → ℂ := fun i ↦ (a i.1 : ℂ)
  have hv_inj : Function.Injective v := fun i₁ i₂ h ↦
    Fin.ext (ha (Complex.ofReal_injective h))
  have hdet : (Matrix.vandermonde v).det ≠ 0 :=
    Matrix.det_vandermonde_ne_zero_iff.mpr hv_inj
  have hrows : LinearIndependent ℂ (fun i : Fin (k + 1) ↦ Matrix.vandermonde v i) :=
    Matrix.linearIndependent_rows_of_det_ne_zero hdet
  let L := evalLinearMap eval heval_add heval_smul
  let rowEval : quarterDiagSubspace basis k →ₗ[ℂ] (Fin (k + 1) → ℂ) :=
    { toFun := fun x j ↦ L x.1 (k - j.1, j.1)
      map_add' := fun x y ↦ funext fun j ↦ by simp [L, map_add]
      map_smul' := fun c x ↦ funext fun j ↦ by simp [L, map_smul] }
  have hrow_eq : ∀ i : Fin (k + 1),
      rowEval (vandermondeDiagSubVec basis a k i) = Matrix.vandermonde v i := fun i ↦ by
    ext j
    change eval (vandermondeDiagVec basis a k i) (k - j.1, j.1) = Matrix.vandermonde v i j
    have hsum : (k - j.1) + j.1 = k := Nat.sub_add_cancel (Nat.lt_succ_iff.mp j.isLt)
    simp only [eval_vandermondeDiagVec heval_add heval_smul heval_basis, hsum, ↓reduceIte,
      Matrix.vandermonde_apply, v]
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hc' : ∑ i : Fin (k + 1), c i • Matrix.vandermonde v i = 0 := by
    have h0 := congrArg rowEval hc
    rw [map_zero, map_sum] at h0
    refine (Finset.sum_congr rfl fun i _ ↦ ?_).symm.trans h0
    rw [map_smul, hrow_eq i]
  exact Fintype.linearIndependent_iff.mp hrows c hc'

/-- For any injective sequence `a : ℕ → ℝ`, the Vandermonde diagonal vectors $\{f_i^k\}_{i=0}^k$
form a basis of $X_k$. -/
noncomputable def vandermondeDiagBasis {X : Type*} [AddCommGroup X] [Module ℂ X]
    {eval : X → ℕ × ℕ → ℂ} {basis : ℕ × ℕ → X}
    (heval_add : ∀ f g v, eval (f + g) v = eval f v + eval g v)
    (heval_smul : ∀ c f v, eval (c • f) v = c * eval f v)
    (heval_basis : ∀ u v, eval (basis u) v = if v = u then 1 else 0)
    {a : ℕ → ℝ} (ha : Function.Injective a) (k : ℕ) :
    Module.Basis (Fin (k + 1)) ℂ (quarterDiagSubspace basis k) :=
  basisOfLinearIndependentOfCardEqFinrank
    (linearIndependent_vandermondeDiagSubVec heval_add heval_smul heval_basis ha k)
    (by rw [finrank_quarterDiagSubspace heval_add heval_smul heval_basis, Fintype.card_fin])

@[simp] lemma vandermondeDiagBasis_apply {X : Type*} [AddCommGroup X] [Module ℂ X]
    {eval : X → ℕ × ℕ → ℂ} {basis : ℕ × ℕ → X}
    (heval_add : ∀ f g v, eval (f + g) v = eval f v + eval g v)
    (heval_smul : ∀ c f v, eval (c • f) v = c * eval f v)
    (heval_basis : ∀ u v, eval (basis u) v = if v = u then 1 else 0)
    {a : ℕ → ℝ} (ha : Function.Injective a) (k : ℕ) (i : Fin (k + 1)) :
    vandermondeDiagBasis heval_add heval_smul heval_basis ha k i =
      vandermondeDiagSubVec basis a k i := by
  dsimp only [vandermondeDiagBasis]
  rw [coe_basisOfLinearIndependentOfCardEqFinrank]

end VandermondeBasis

/-! ### 3. Right inverse $R_n$, linear extensions, and binomial iterate identities -/

section RightInverseOperators

/-- Explicit right-inverse image $R_n f_i^k = (1 + a_i)^{-n} \sum_{j=0}^{k+n} a_i^j e_{k+n-j,j}$
of the Vandermonde basis vector $f_i^k$. -/
noncomputable def quarterRightInvDiagVec {X : Type*} [AddCommGroup X] [Module ℂ X]
    (basis : ℕ × ℕ → X) (a : ℕ → ℝ) (n k : ℕ) (i : Fin (k + 1)) : X :=
  ((1 + (a i.1 : ℂ)) ^ n)⁻¹ •
    ∑ j ∈ Finset.range (k + n + 1), ((a i.1 : ℂ) ^ j) • basis (k + n - j, j)

lemma quarterRightInvDiagVec_def {X : Type*} [AddCommGroup X] [Module ℂ X]
    (basis : ℕ × ℕ → X) (a : ℕ → ℝ) (n k : ℕ) (i : Fin (k + 1)) :
    quarterRightInvDiagVec basis a n k i =
      ((1 + (a i.1 : ℂ)) ^ n)⁻¹ •
        ∑ j ∈ Finset.range (k + n + 1), ((a i.1 : ℂ) ^ j) • basis (k + n - j, j) := by
  rfl

lemma quarterRightInvDiagVec_mem_quarterDiagSubspace {X : Type*} [AddCommGroup X] [Module ℂ X]
    (basis : ℕ × ℕ → X) (a : ℕ → ℝ) (n k : ℕ) (i : Fin (k + 1)) :
    quarterRightInvDiagVec basis a n k i ∈ quarterDiagSubspace basis (k + n) := by
  refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun j hj ↦ Submodule.smul_mem _ _ ?_)
  exact Submodule.subset_span ⟨⟨j, Finset.mem_range.mp hj⟩, rfl⟩

/-- `quarterRightInvDiagVec` viewed as a vector in $X_{k+n}$. -/
noncomputable def quarterRightInvDiagSubVec {X : Type*} [AddCommGroup X] [Module ℂ X]
    (basis : ℕ × ℕ → X) (a : ℕ → ℝ) (n k : ℕ) (i : Fin (k + 1)) :
    quarterDiagSubspace basis (k + n) :=
  ⟨quarterRightInvDiagVec basis a n k i,
    quarterRightInvDiagVec_mem_quarterDiagSubspace basis a n k i⟩

@[simp] lemma coe_quarterRightInvDiagSubVec {X : Type*} [AddCommGroup X] [Module ℂ X]
    (basis : ℕ × ℕ → X) (a : ℕ → ℝ) (n k : ℕ) (i : Fin (k + 1)) :
    (quarterRightInvDiagSubVec basis a n k i : X) = quarterRightInvDiagVec basis a n k i := by
  rfl

/-- Linear extension of $R_n$ as an operator $X_k \to X_{k+n}$ via the Vandermonde basis. -/
noncomputable def quarterRightInvDiagMap {X : Type*} [AddCommGroup X] [Module ℂ X]
    {eval : X → ℕ × ℕ → ℂ} {basis : ℕ × ℕ → X}
    (heval_add : ∀ f g v, eval (f + g) v = eval f v + eval g v)
    (heval_smul : ∀ c f v, eval (c • f) v = c * eval f v)
    (heval_basis : ∀ u v, eval (basis u) v = if v = u then 1 else 0)
    {a : ℕ → ℝ} (ha : Function.Injective a) (n k : ℕ) :
    quarterDiagSubspace basis k →ₗ[ℂ] quarterDiagSubspace basis (k + n) :=
  (vandermondeDiagBasis heval_add heval_smul heval_basis ha k).constr ℂ
    (quarterRightInvDiagSubVec basis a n k)

@[simp] lemma quarterRightInvDiagMap_vandermonde {X : Type*} [AddCommGroup X] [Module ℂ X]
    {eval : X → ℕ × ℕ → ℂ} {basis : ℕ × ℕ → X}
    (heval_add : ∀ f g v, eval (f + g) v = eval f v + eval g v)
    (heval_smul : ∀ c f v, eval (c • f) v = c * eval f v)
    (heval_basis : ∀ u v, eval (basis u) v = if v = u then 1 else 0)
    {a : ℕ → ℝ} (ha : Function.Injective a) (n k : ℕ) (i : Fin (k + 1)) :
    quarterRightInvDiagMap heval_add heval_smul heval_basis ha n k
        (vandermondeDiagSubVec basis a k i) =
      quarterRightInvDiagSubVec basis a n k i := by
  dsimp only [quarterRightInvDiagMap]
  rw [← vandermondeDiagBasis_apply heval_add heval_smul heval_basis ha k i,
    Module.Basis.constr_basis]

/-- The basis of $Y = \mathrm{span}(\mathrm{range}\ e)$ given by all coordinate basis vectors. -/
noncomputable def quarterFiniteDiagBasis {X : Type*} [AddCommGroup X] [Module ℂ X]
    {eval : X → ℕ × ℕ → ℂ} {basis : ℕ × ℕ → X}
    (heval_add : ∀ f g v, eval (f + g) v = eval f v + eval g v)
    (heval_smul : ∀ c f v, eval (c • f) v = c * eval f v)
    (heval_basis : ∀ u v, eval (basis u) v = if v = u then 1 else 0) :
    Module.Basis (ℕ × ℕ) ℂ (quarterFiniteDiagSubspace basis) :=
  (Module.Basis.span (linearIndependent_quarterBasis heval_add heval_smul heval_basis)).map
    (LinearEquiv.ofEq _ _ (quarterFiniteDiagSubspace_eq_span_range basis).symm)

@[simp] lemma quarterFiniteDiagBasis_coe_apply {X : Type*} [AddCommGroup X] [Module ℂ X]
    {eval : X → ℕ × ℕ → ℂ} {basis : ℕ × ℕ → X}
    (heval_add : ∀ f g v, eval (f + g) v = eval f v + eval g v)
    (heval_smul : ∀ c f v, eval (c • f) v = c * eval f v)
    (heval_basis : ∀ u v, eval (basis u) v = if v = u then 1 else 0)
    (v : ℕ × ℕ) :
    (quarterFiniteDiagBasis heval_add heval_smul heval_basis v : X) = basis v := by
  dsimp only [quarterFiniteDiagBasis]
  simp [Module.Basis.span_apply]

/-- Linear extension of $R_n$ to a linear operator $Y \to X$ agreeing with
`quarterRightInvDiagMap` on every diagonal subspace $X_k$. -/
noncomputable def quarterRightInvSubspaceMap {X : Type*} [AddCommGroup X] [Module ℂ X]
    {eval : X → ℕ × ℕ → ℂ} {basis : ℕ × ℕ → X}
    (heval_add : ∀ f g v, eval (f + g) v = eval f v + eval g v)
    (heval_smul : ∀ c f v, eval (c • f) v = c * eval f v)
    (heval_basis : ∀ u v, eval (basis u) v = if v = u then 1 else 0)
    {a : ℕ → ℝ} (ha : Function.Injective a) (n : ℕ) :
    quarterFiniteDiagSubspace basis →ₗ[ℂ] X :=
  (quarterFiniteDiagBasis heval_add heval_smul heval_basis).constr ℂ fun v ↦
    (quarterRightInvDiagMap heval_add heval_smul heval_basis ha n (v.1 + v.2)
      ⟨basis v, basis_mem_quarterDiagSubspace basis v.1 v.2⟩ : X)

theorem quarterRightInvSubspaceMap_mem_diag {X : Type*} [AddCommGroup X] [Module ℂ X]
    {eval : X → ℕ × ℕ → ℂ} {basis : ℕ × ℕ → X}
    (heval_add : ∀ f g v, eval (f + g) v = eval f v + eval g v)
    (heval_smul : ∀ c f v, eval (c • f) v = c * eval f v)
    (heval_basis : ∀ u v, eval (basis u) v = if v = u then 1 else 0)
    {a : ℕ → ℝ} (ha : Function.Injective a) (n k : ℕ) (x : quarterDiagSubspace basis k) :
    quarterRightInvSubspaceMap heval_add heval_smul heval_basis ha n
        ⟨x.1, mem_quarterFiniteDiagSubspace_of_mem x.2⟩ =
      (quarterRightInvDiagMap heval_add heval_smul heval_basis ha n k x : X) := by
  let bK := stdDiagBasis heval_add heval_smul heval_basis k
  let incl : quarterDiagSubspace basis k →ₗ[ℂ] quarterFiniteDiagSubspace basis :=
    Submodule.inclusion (quarterDiagSubspace_le_finite basis k)
  let L₁ : quarterDiagSubspace basis k →ₗ[ℂ] X :=
    (quarterRightInvSubspaceMap heval_add heval_smul heval_basis ha n).comp incl
  let L₂ : quarterDiagSubspace basis k →ₗ[ℂ] X :=
    (quarterDiagSubspace basis (k + n)).subtype.comp
      (quarterRightInvDiagMap heval_add heval_smul heval_basis ha n k)
  change L₁ x = L₂ x
  have hmap_eq : ∀ {k₁ k₂ : ℕ} (hk : k₁ = k₂)
      (x₁ : quarterDiagSubspace basis k₁) (x₂ : quarterDiagSubspace basis k₂),
      (x₁ : X) = (x₂ : X) →
      (quarterRightInvDiagMap heval_add heval_smul heval_basis ha n k₁ x₁ : X) =
        (quarterRightInvDiagMap heval_add heval_smul heval_basis ha n k₂ x₂ : X) := by
    rintro k₁ _ rfl x₁ x₂ hx
    obtain rfl : x₁ = x₂ := Subtype.ext hx
    rfl
  refine LinearMap.congr_fun (bK.ext fun j ↦ ?_) x
  let v : ℕ × ℕ := (k - j.1, j.1)
  have hv_sum : v.1 + v.2 = k := Nat.sub_add_cancel (Nat.lt_succ_iff.mp j.isLt)
  have hinc_eq : incl (bK j) = quarterFiniteDiagBasis heval_add heval_smul heval_basis v := by
    ext1
    change (bK j : X) = _
    rw [stdDiagBasis_coe_apply, quarterFiniteDiagBasis_coe_apply]
  change quarterRightInvSubspaceMap heval_add heval_smul heval_basis ha n (incl (bK j)) =
    (quarterRightInvDiagMap heval_add heval_smul heval_basis ha n k (bK j) : X)
  rw [hinc_eq, quarterRightInvSubspaceMap, Module.Basis.constr_basis]
  exact hmap_eq hv_sum ⟨basis v, basis_mem_quarterDiagSubspace basis v.1 v.2⟩ (bK j)
    (stdDiagBasis_coe_apply heval_add heval_smul heval_basis k j).symm

@[simp] lemma quarterRightInvSubspaceMap_vandermonde {X : Type*} [AddCommGroup X] [Module ℂ X]
    {eval : X → ℕ × ℕ → ℂ} {basis : ℕ × ℕ → X}
    (heval_add : ∀ f g v, eval (f + g) v = eval f v + eval g v)
    (heval_smul : ∀ c f v, eval (c • f) v = c * eval f v)
    (heval_basis : ∀ u v, eval (basis u) v = if v = u then 1 else 0)
    {a : ℕ → ℝ} (ha : Function.Injective a) (n k : ℕ) (i : Fin (k + 1)) :
    quarterRightInvSubspaceMap heval_add heval_smul heval_basis ha n
        ⟨vandermondeDiagVec basis a k i, mem_quarterFiniteDiagSubspace_of_mem
          (vandermondeDiagVec_mem_quarterDiagSubspace basis a k i)⟩ =
      quarterRightInvDiagVec basis a n k i := by
  change quarterRightInvSubspaceMap heval_add heval_smul heval_basis ha n
      ⟨(vandermondeDiagSubVec basis a k i).1,
        mem_quarterFiniteDiagSubspace_of_mem (vandermondeDiagSubVec basis a k i).2⟩ =
    quarterRightInvDiagVec basis a n k i
  rw [quarterRightInvSubspaceMap_mem_diag, quarterRightInvDiagMap_vandermonde]
  rfl

/-- Extension of `quarterRightInvSubspaceMap` by `0` outside $Y$ as a map `ℕ → X → X`. -/
noncomputable def quarterRightInvSeq {X : Type*} [AddCommGroup X] [Module ℂ X]
    {eval : X → ℕ × ℕ → ℂ} {basis : ℕ × ℕ → X}
    (heval_add : ∀ f g v, eval (f + g) v = eval f v + eval g v)
    (heval_smul : ∀ c f v, eval (c • f) v = c * eval f v)
    (heval_basis : ∀ u v, eval (basis u) v = if v = u then 1 else 0)
    {a : ℕ → ℝ} (ha : Function.Injective a) (n : ℕ) (y : X) : X :=
  by classical exact
    if hy : y ∈ quarterFiniteDiagSubspace basis then
      quarterRightInvSubspaceMap heval_add heval_smul heval_basis ha n ⟨y, hy⟩
    else 0

lemma quarterRightInvSeq_of_mem {X : Type*} [AddCommGroup X] [Module ℂ X]
    {eval : X → ℕ × ℕ → ℂ} {basis : ℕ × ℕ → X}
    (heval_add : ∀ f g v, eval (f + g) v = eval f v + eval g v)
    (heval_smul : ∀ c f v, eval (c • f) v = c * eval f v)
    (heval_basis : ∀ u v, eval (basis u) v = if v = u then 1 else 0)
    {a : ℕ → ℝ} (ha : Function.Injective a) (n : ℕ) {y : X}
    (hy : y ∈ quarterFiniteDiagSubspace basis) :
    quarterRightInvSeq heval_add heval_smul heval_basis ha n y =
      quarterRightInvSubspaceMap heval_add heval_smul heval_basis ha n ⟨y, hy⟩ := by
  classical exact dite_eq_left hy

/-- Explicit iterate formula $B^n e_{i,j} = \sum_{l=\max(0,n-j)}^{\min(n,i)} \binom{n}{l}
e_{i-l, j-(n-l)}$ on $G_\infty$. -/
theorem quarter_pow_basisVec {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {eval : X → ℕ × ℕ → ℂ} {basis : ℕ × ℕ → X}
    (heval_add : ∀ f g v, eval (f + g) v = eval f v + eval g v)
    (heval_smul : ∀ c f v, eval (c • f) v = c * eval f v)
    (heval_basis : ∀ u v, eval (basis u) v = if v = u then 1 else 0)
    (heval_inj : ∀ x₁ x₂ : X, (∀ v, eval x₁ v = eval x₂ v) → x₁ = x₂)
    {B : X →L[ℂ] X}
    (hBpow : ∀ (n : ℕ) (f : X) (u w : ℕ),
      eval ((B ^ n) f) (u, w) =
        ∑ l ∈ Finset.range (n + 1), (Nat.choose n l : ℂ) * eval f (u + l, w + (n - l)))
    (n i j : ℕ) :
    (B ^ n) (basis (i, j)) =
      ∑ l ∈ Finset.Icc (n - j) (min n i), (Nat.choose n l : ℂ) • basis (i - l, j - (n - l)) := by
  let L := evalLinearMap eval heval_add heval_smul
  refine heval_inj _ _ fun ⟨u, w⟩ ↦ ?_
  rw [hBpow n (basis (i, j)) u w]
  change (∑ l ∈ Finset.range (n + 1),
      (Nat.choose n l : ℂ) * eval (basis (i, j)) (u + l, w + (n - l))) =
    L (∑ l ∈ Finset.Icc (n - j) (min n i),
      (Nat.choose n l : ℂ) • basis (i - l, j - (n - l))) (u, w)
  simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  change (∑ l ∈ Finset.range (n + 1),
      (Nat.choose n l : ℂ) * eval (basis (i, j)) (u + l, w + (n - l))) =
    ∑ l ∈ Finset.Icc (n - j) (min n i),
      (Nat.choose n l : ℂ) * eval (basis (i - l, j - (n - l))) (u, w)
  by_cases hcond : ∃ l₀ ∈ Finset.Icc (n - j) (min n i), u + l₀ = i ∧ w + (n - l₀) = j
  · obtain ⟨l₀, hl₀_mem, hl₀_u, hl₀_w⟩ := hcond
    have hl₀_range : l₀ ∈ Finset.range (n + 1) := by
      rw [Finset.mem_Icc] at hl₀_mem
      exact Finset.mem_range.mpr (by omega)
    rw [Finset.sum_eq_single l₀, Finset.sum_eq_single l₀]
    · have h1 : (u + l₀, w + (n - l₀)) = (i, j) := Prod.ext hl₀_u hl₀_w
      have h2 : (u, w) = (i - l₀, j - (n - l₀)) := Prod.ext (by omega) (by omega)
      simp [heval_basis, h1, h2]
    · intro l hl hne
      rw [Finset.mem_Icc] at hl
      have hne' : (u, w) ≠ (i - l, j - (n - l)) := fun h ↦ by
        have h1 := congrArg Prod.fst h
        dsimp only at h1
        omega
      simp [heval_basis, hne']
    · exact fun h ↦ absurd hl₀_mem h
    · intro l _ hne
      have hne' : (u + l, w + (n - l)) ≠ (i, j) := fun h ↦ by
        have h1 := congrArg Prod.fst h
        dsimp only at h1
        omega
      simp [heval_basis, hne']
    · exact fun h ↦ absurd hl₀_range h
  · have hlhs : ∑ l ∈ Finset.range (n + 1),
        (Nat.choose n l : ℂ) * eval (basis (i, j)) (u + l, w + (n - l)) = 0 := by
      refine Finset.sum_eq_zero fun l hl ↦ ?_
      have hl_le : l ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
      have hne : (u + l, w + (n - l)) ≠ (i, j) := fun h ↦ hcond ⟨l, by
        have h1 := congrArg Prod.fst h
        have h2 := congrArg Prod.snd h
        dsimp only at h1 h2
        rw [Finset.mem_Icc]
        refine ⟨⟨by omega, le_min hl_le (by omega)⟩, h1, h2⟩⟩
      simp [heval_basis, hne]
    have hrhs : ∑ l ∈ Finset.Icc (n - j) (min n i),
        (Nat.choose n l : ℂ) * eval (basis (i - l, j - (n - l))) (u, w) = 0 := by
      refine Finset.sum_eq_zero fun l hl ↦ ?_
      rw [Finset.mem_Icc] at hl
      have hne : (u, w) ≠ (i - l, j - (n - l)) := fun h ↦ hcond ⟨l, Finset.mem_Icc.mpr hl, by
        have h1 := congrArg Prod.fst h
        have h2 := congrArg Prod.snd h
        dsimp only at h1 h2
        have hli : l ≤ i := le_trans hl.2 (min_le_right _ _)
        have hlj : n - l ≤ j := by omega
        exact ⟨by omega, by omega⟩⟩
      simp [heval_basis, hne]
    rw [hlhs, hrhs]

/-- For $n > k$, $B^n f_i^k = 0$ (in fact $B^n$ annihilates the entire diagonal subspace $X_k$). -/
theorem quarter_pow_vandermondeDiagVec_eq_zero_of_lt {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] {eval : X → ℕ × ℕ → ℂ} {basis : ℕ × ℕ → X}
    (heval_add : ∀ f g v, eval (f + g) v = eval f v + eval g v)
    (heval_smul : ∀ c f v, eval (c • f) v = c * eval f v)
    (heval_basis : ∀ u v, eval (basis u) v = if v = u then 1 else 0)
    (heval_inj : ∀ x₁ x₂ : X, (∀ v, eval x₁ v = eval x₂ v) → x₁ = x₂)
    {B : X →L[ℂ] X}
    (hBpow : ∀ (n : ℕ) (f : X) (u w : ℕ),
      eval ((B ^ n) f) (u, w) =
        ∑ l ∈ Finset.range (n + 1), (Nat.choose n l : ℂ) * eval f (u + l, w + (n - l)))
    (a : ℕ → ℝ) {k n : ℕ} (hkn : k < n) (i : Fin (k + 1)) :
    (B ^ n) (vandermondeDiagVec basis a k i) = 0 := by
  rw [vandermondeDiagVec_def, map_sum]
  refine Finset.sum_eq_zero fun j hj ↦ ?_
  have hj_le : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [map_smul, quarter_pow_basisVec heval_add heval_smul heval_basis heval_inj hBpow]
  have hempty : Finset.Icc (n - j) (min n (k - j)) = ∅ := by
    rw [Finset.Icc_eq_empty_iff]; omega
  rw [hempty, Finset.sum_empty, smul_zero]

theorem quarter_pow_eventually_zero_of_mem_finiteDiagSubspace {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℂ X]
    {eval : X → ℕ × ℕ → ℂ} {basis : ℕ × ℕ → X}
    (heval_add : ∀ f g v, eval (f + g) v = eval f v + eval g v)
    (heval_smul : ∀ c f v, eval (c • f) v = c * eval f v)
    (heval_basis : ∀ u v, eval (basis u) v = if v = u then 1 else 0)
    (heval_inj : ∀ x₁ x₂ : X, (∀ v, eval x₁ v = eval x₂ v) → x₁ = x₂)
    {B : X →L[ℂ] X}
    (hBpow : ∀ (n : ℕ) (f : X) (u w : ℕ),
      eval ((B ^ n) f) (u, w) =
        ∑ l ∈ Finset.range (n + 1), (Nat.choose n l : ℂ) * eval f (u + l, w + (n - l)))
    {y : X} (hy : y ∈ quarterFiniteDiagSubspace basis) :
    ∃ N : ℕ, ∀ n ≥ N, (B ^ n) y = 0 := by
  rw [quarterFiniteDiagSubspace_def] at hy
  refine Submodule.iSup_induction (quarterDiagSubspace basis)
    (motive := fun z ↦ ∃ N : ℕ, ∀ n ≥ N, (B ^ n) z = 0) hy ?_ ⟨0, fun n _ ↦ map_zero _⟩ ?_
  · intro k x hx
    refine ⟨k + 1, fun n hn ↦ ?_⟩
    rw [quarterDiagSubspace_def] at hx
    induction hx using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨j, rfl⟩ := hz
      rw [quarter_pow_basisVec heval_add heval_smul heval_basis heval_inj hBpow]
      have hempty : Finset.Icc (n - j.1) (min n (k - j.1)) = ∅ := by
        rw [Finset.Icc_eq_empty_iff]; omega
      rw [hempty, Finset.sum_empty]
    | zero => exact map_zero _
    | add x₁ x₂ _ _ ih₁ ih₂ => rw [map_add, ih₁, ih₂, add_zero]
    | smul c x₁ _ ih => rw [map_smul, ih, smul_zero]
  · rintro x₁ x₂ ⟨N₁, hN₁⟩ ⟨N₂, hN₂⟩
    exact ⟨max N₁ N₂, fun n hn ↦ by
      rw [map_add, hN₁ n ((le_max_left N₁ N₂).trans hn),
        hN₂ n ((le_max_right N₁ N₂).trans hn), add_zero]⟩

private lemma eval_quarterRightInvDiagVec {X : Type*} [AddCommGroup X] [Module ℂ X]
    {eval : X → ℕ × ℕ → ℂ} {basis : ℕ × ℕ → X}
    (heval_add : ∀ f g v, eval (f + g) v = eval f v + eval g v)
    (heval_smul : ∀ c f v, eval (c • f) v = c * eval f v)
    (heval_basis : ∀ u v, eval (basis u) v = if v = u then 1 else 0)
    (a : ℕ → ℝ) (n k : ℕ) (i : Fin (k + 1)) (u w : ℕ) :
    eval (quarterRightInvDiagVec basis a n k i) (u, w) =
      ((1 + (a i.1 : ℂ)) ^ n)⁻¹ * (if u + w = k + n then (a i.1 : ℂ) ^ w else 0) := by
  let L := evalLinearMap eval heval_add heval_smul
  change L (((1 + (a i.1 : ℂ)) ^ n)⁻¹ •
      ∑ j ∈ Finset.range (k + n + 1), ((a i.1 : ℂ) ^ j) • basis (k + n - j, j)) (u, w) = _
  rw [map_smul, Pi.smul_apply, smul_eq_mul]
  congr 1
  simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  by_cases hsum : u + w = k + n
  · have hw_mem : w ∈ Finset.range (k + n + 1) := Finset.mem_range.mpr (by omega)
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hsum h, Finset.sum_eq_single w]
    · have hk_sub : k + n - w = u := by omega
      simp [L, evalLinearMap, heval_basis, hk_sub]
    · intro j _ hjw
      have hne : (u, w) ≠ (k + n - j, j) := fun h ↦ hjw (congrArg Prod.snd h).symm
      simp [L, evalLinearMap, heval_basis, hne]
    · exact fun h ↦ absurd hw_mem h
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hsum]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hj_le : j ≤ k + n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hne : (u, w) ≠ (k + n - j, j) := fun h ↦ by
      have hu : u = k + n - j := congrArg Prod.fst h
      have hw : w = j := congrArg Prod.snd h
      omega
    simp [L, evalLinearMap, heval_basis, hne]

/-- Direct identity $(B^n)(R_n f_i^k) = f_i^k$ for all $n, k \in \mathbb{N}$ and $0 \le i \le k$. -/
theorem quarter_pow_rightInvDiagVec {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {eval : X → ℕ × ℕ → ℂ} {basis : ℕ × ℕ → X}
    (heval_add : ∀ f g v, eval (f + g) v = eval f v + eval g v)
    (heval_smul : ∀ c f v, eval (c • f) v = c * eval f v)
    (heval_basis : ∀ u v, eval (basis u) v = if v = u then 1 else 0)
    (heval_inj : ∀ x₁ x₂ : X, (∀ v, eval x₁ v = eval x₂ v) → x₁ = x₂)
    {B : X →L[ℂ] X}
    (hBpow : ∀ (n : ℕ) (f : X) (u w : ℕ),
      eval ((B ^ n) f) (u, w) =
        ∑ l ∈ Finset.range (n + 1), (Nat.choose n l : ℂ) * eval f (u + l, w + (n - l)))
    {a : ℕ → ℝ} (ha1 : ∀ m, 1 + a m ≠ 0) (n k : ℕ) (i : Fin (k + 1)) :
    (B ^ n) (quarterRightInvDiagVec basis a n k i) = vandermondeDiagVec basis a k i := by
  refine heval_inj _ _ fun ⟨u, w⟩ ↦ ?_
  rw [hBpow n _ u w, eval_vandermondeDiagVec heval_add heval_smul heval_basis]
  have hterm : ∀ l ∈ Finset.range (n + 1),
      (Nat.choose n l : ℂ) * eval (quarterRightInvDiagVec basis a n k i) (u + l, w + (n - l)) =
        ((1 + (a i.1 : ℂ)) ^ n)⁻¹ * (if u + w = k then
          (a i.1 : ℂ) ^ w * (1 ^ l * (a i.1 : ℂ) ^ (n - l) * (Nat.choose n l : ℂ))
        else 0) := fun l hl ↦ by
    have hl_le : l ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
    have hsum_eq : (u + l) + (w + (n - l)) = k + n ↔ u + w = k := by omega
    simp only [eval_quarterRightInvDiagVec heval_add heval_smul heval_basis, hsum_eq]
    split_ifs with h
    · rw [pow_add]; ring
    · simp
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  by_cases h : u + w = k
  · simp only [h, ↓reduceIte]
    have hbin : ∑ l ∈ Finset.range (n + 1),
        (a i.1 : ℂ) ^ w * (1 ^ l * (a i.1 : ℂ) ^ (n - l) * (Nat.choose n l : ℂ)) =
        (a i.1 : ℂ) ^ w * (1 + (a i.1 : ℂ)) ^ n := by
      rw [← Finset.mul_sum, add_pow (1 : ℂ) (a i.1 : ℂ) n]
    have ha1C : (1 + (a i.1 : ℂ)) ^ n ≠ 0 := by
      refine pow_ne_zero n ?_
      exact_mod_cast ha1 i.1
    rw [hbin]
    field_simp [ha1C]
  · simp only [h, ↓reduceIte, Finset.sum_const_zero, mul_zero]

/-- Full right-inverse identity $(B^n)(R_n y) = y$ for all $y \in Y$ and $n \in \mathbb{N}$. -/
theorem quarter_pow_quarterRightInvSeq {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {eval : X → ℕ × ℕ → ℂ} {basis : ℕ × ℕ → X}
    (heval_add : ∀ f g v, eval (f + g) v = eval f v + eval g v)
    (heval_smul : ∀ c f v, eval (c • f) v = c * eval f v)
    (heval_basis : ∀ u v, eval (basis u) v = if v = u then 1 else 0)
    (heval_inj : ∀ x₁ x₂ : X, (∀ v, eval x₁ v = eval x₂ v) → x₁ = x₂)
    {B : X →L[ℂ] X}
    (hBpow : ∀ (n : ℕ) (f : X) (u w : ℕ),
      eval ((B ^ n) f) (u, w) =
        ∑ l ∈ Finset.range (n + 1), (Nat.choose n l : ℂ) * eval f (u + l, w + (n - l)))
    {a : ℕ → ℝ} (ha : Function.Injective a) (ha1 : ∀ m, 1 + a m ≠ 0)
    (n : ℕ) {y : X} (hy : y ∈ quarterFiniteDiagSubspace basis) :
    (B ^ n) (quarterRightInvSeq heval_add heval_smul heval_basis ha n y) = y := by
  rw [quarterRightInvSeq_of_mem heval_add heval_smul heval_basis ha n hy]
  let R := quarterRightInvSubspaceMap heval_add heval_smul heval_basis ha n
  have hdiag : ∀ k : ℕ, ∀ x : quarterDiagSubspace basis k,
      (B ^ n) (R ⟨x.1, mem_quarterFiniteDiagSubspace_of_mem x.2⟩) = x.1 := by
    intro k x
    let bV := vandermondeDiagBasis heval_add heval_smul heval_basis ha k
    let incl : quarterDiagSubspace basis k →ₗ[ℂ] quarterFiniteDiagSubspace basis :=
      Submodule.inclusion (quarterDiagSubspace_le_finite basis k)
    let L₁ : quarterDiagSubspace basis k →ₗ[ℂ] X := (B ^ n).toLinearMap.comp (R.comp incl)
    let L₂ : quarterDiagSubspace basis k →ₗ[ℂ] X := (quarterDiagSubspace basis k).subtype
    change L₁ x = L₂ x
    refine LinearMap.congr_fun (bV.ext fun i ↦ ?_) x
    change (B ^ n) (R ⟨(bV i : X), mem_quarterFiniteDiagSubspace_of_mem (bV i).2⟩) = (bV i : X)
    have hbv : bV i = vandermondeDiagSubVec basis a k i :=
      vandermondeDiagBasis_apply heval_add heval_smul heval_basis ha k i
    rw [hbv]
    change (B ^ n) (R ⟨vandermondeDiagVec basis a k i, _⟩) = vandermondeDiagVec basis a k i
    rw [show R ⟨vandermondeDiagVec basis a k i, _⟩ = quarterRightInvDiagVec basis a n k i from
      quarterRightInvSubspaceMap_vandermonde heval_add heval_smul heval_basis ha n k i]
    exact quarter_pow_rightInvDiagVec heval_add heval_smul heval_basis heval_inj hBpow ha1 n k i
  let bY := quarterFiniteDiagBasis heval_add heval_smul heval_basis
  let M₁ : quarterFiniteDiagSubspace basis →ₗ[ℂ] X := (B ^ n).toLinearMap.comp R
  let M₂ : quarterFiniteDiagSubspace basis →ₗ[ℂ] X := (quarterFiniteDiagSubspace basis).subtype
  change M₁ ⟨y, hy⟩ = M₂ ⟨y, hy⟩
  refine LinearMap.congr_fun (bY.ext fun v ↦ ?_) ⟨y, hy⟩
  change (B ^ n) (R (bY v)) = (bY v : X)
  have hbY_eq : (bY v : X) = basis v :=
    quarterFiniteDiagBasis_coe_apply heval_add heval_smul heval_basis v
  have hmem : (bY v : X) ∈ quarterDiagSubspace basis (v.1 + v.2) := by
    rw [hbY_eq]; exact basis_mem_quarterDiagSubspace basis v.1 v.2
  exact hdiag (v.1 + v.2) ⟨(bY v : X), hmem⟩

end RightInverseOperators

/-! ### 4. Geometric norm decay and abstract Vandermonde Hypercyclicity Criterion -/

section GeometricEstimates

/-- Concrete strictly increasing Vandermonde sequence $a_i = 1 - (2 - r)/(i + 2) \in (r - 1, 1)$
for $r \in (1, 2)$. -/
noncomputable def quarterVandermondeSeq (r : ℝ) (i : ℕ) : ℝ :=
  1 - (2 - r) / ((i + 2 : ℕ) : ℝ)

lemma quarterVandermondeSeq_def (r : ℝ) (i : ℕ) :
    quarterVandermondeSeq r i = 1 - (2 - r) / ((i + 2 : ℕ) : ℝ) := by
  rfl

lemma quarterVandermondeSeq_strictMono {r : ℝ} (hr : r < 2) :
    StrictMono (quarterVandermondeSeq r) := fun i j hij ↦ by
  dsimp only [quarterVandermondeSeq]
  have hnum : 0 < 2 - r := sub_pos.mpr hr
  have hi_pos : (0 : ℝ) < ((i + 2 : ℕ) : ℝ) := by positivity
  have hij_real : ((i + 2 : ℕ) : ℝ) < ((j + 2 : ℕ) : ℝ) := by
    exact_mod_cast Nat.add_lt_add_right hij 2
  have hdiv : (2 - r) / ((j + 2 : ℕ) : ℝ) < (2 - r) / ((i + 2 : ℕ) : ℝ) :=
    div_lt_div_of_pos_left hnum hi_pos hij_real
  linarith

lemma quarterVandermondeSeq_injective {r : ℝ} (hr : r < 2) :
    Function.Injective (quarterVandermondeSeq r) :=
  (quarterVandermondeSeq_strictMono hr).injective

lemma quarterVandermondeSeq_gt_sub_one {r : ℝ} (hr : r < 2) (i : ℕ) :
    r - 1 < quarterVandermondeSeq r i := by
  dsimp only [quarterVandermondeSeq]
  have hnum : 0 < 2 - r := sub_pos.mpr hr
  have hi_gt1 : (1 : ℝ) < ((i + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 < i + 2)
  have hdiv : (2 - r) / ((i + 2 : ℕ) : ℝ) < 2 - r := (div_lt_iff₀ (by linarith)).mpr (by nlinarith)
  linarith

lemma quarterVandermondeSeq_pos {r : ℝ} (hr1 : 1 < r) (hr2 : r < 2) (i : ℕ) :
    0 < quarterVandermondeSeq r i :=
  lt_trans (sub_pos.mpr hr1) (quarterVandermondeSeq_gt_sub_one hr2 i)

lemma quarterVandermondeSeq_lt_one {r : ℝ} (hr2 : r < 2) (i : ℕ) :
    quarterVandermondeSeq r i < 1 := by
  dsimp only [quarterVandermondeSeq]
  have hdiv : 0 < (2 - r) / ((i + 2 : ℕ) : ℝ) := div_pos (sub_pos.mpr hr2) (by positivity)
  linarith

lemma quarterVandermondeSeq_add_one_ne_zero {r : ℝ} (hr1 : 1 < r) (hr2 : r < 2) (i : ℕ) :
    1 + quarterVandermondeSeq r i ≠ 0 :=
  (add_pos zero_lt_one (quarterVandermondeSeq_pos hr1 hr2 i)).ne'

lemma div_one_add_quarterVandermondeSeq_lt_one {r : ℝ} (hr1 : 1 < r) (hr2 : r < 2) (i : ℕ) :
    r / (1 + quarterVandermondeSeq r i) < 1 := by
  have ha_gt : r - 1 < quarterVandermondeSeq r i := quarterVandermondeSeq_gt_sub_one hr2 i
  have hden : 0 < 1 + quarterVandermondeSeq r i :=
    add_pos zero_lt_one (quarterVandermondeSeq_pos hr1 hr2 i)
  exact (div_lt_one hden).mpr (by linarith)

private lemma tendsto_finset_sum_zero {ι X : Type*} [AddCommMonoid X] [TopologicalSpace X]
    [ContinuousAdd X] (s : Finset ι) {f : ι → ℕ → X}
    (hf : ∀ i ∈ s, Filter.Tendsto (f i) Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun n : ℕ ↦ ∑ i ∈ s, f i n) Filter.atTop (nhds 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact tendsto_const_nhds
  | @insert i s his ih =>
    simp only [Finset.sum_insert his]
    simpa only [zero_add] using
      (hf i (Finset.mem_insert_self i s)).add
        (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- Abstract Vandermonde full-sequence Hypercyclicity Criterion on `X`: if $R_n f_i^k \to 0$ for
every $k \in \mathbb{N}$ and $i \in \mathrm{Fin}(k + 1)$, then $B$ is topologically mixing. -/
theorem quarterVandermonde_isTopologicallyMixing_abstract {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℂ X]
    {eval : X → ℕ × ℕ → ℂ} {basis : ℕ × ℕ → X}
    (heval_add : ∀ f g v, eval (f + g) v = eval f v + eval g v)
    (heval_smul : ∀ c f v, eval (c • f) v = c * eval f v)
    (heval_basis : ∀ u v, eval (basis u) v = if v = u then 1 else 0)
    (heval_inj : ∀ x₁ x₂ : X, (∀ v, eval x₁ v = eval x₂ v) → x₁ = x₂)
    {B : X →L[ℂ] X}
    (hBpow : ∀ (n : ℕ) (f : X) (u w : ℕ),
      eval ((B ^ n) f) (u, w) =
        ∑ l ∈ Finset.range (n + 1), (Nat.choose n l : ℂ) * eval f (u + l, w + (n - l)))
    (hDense_basis : Dense (Submodule.span ℂ (Set.range basis) : Set X))
    {a : ℕ → ℝ} (ha : Function.Injective a) (ha1 : ∀ m, 1 + a m ≠ 0)
    (hRn_tendsto : ∀ (k : ℕ) (i : Fin (k + 1)),
      Filter.Tendsto (fun n : ℕ ↦ quarterRightInvDiagVec basis a n k i) Filter.atTop (nhds 0)) :
    Dynamics.IsTopologicallyMixing ⇑B := by
  let Y := quarterFiniteDiagSubspace basis
  let S : ℕ → X → X := quarterRightInvSeq heval_add heval_smul heval_basis ha
  have hDenseY : Dense (Y : Set X) := dense_quarterFiniteDiagSubspace hDense_basis
  have hB0 : ∀ x ∈ (Y : Set X), Filter.Tendsto (fun n : ℕ ↦ (B ^ n) x) Filter.atTop (nhds 0) := by
    intro x hx
    obtain ⟨N, hN⟩ := quarter_pow_eventually_zero_of_mem_finiteDiagSubspace heval_add heval_smul
      heval_basis heval_inj hBpow hx
    exact tendsto_const_nhds.congr' (Filter.eventually_atTop.mpr ⟨N, fun n hn ↦ (hN n hn).symm⟩)
  have hBS : ∀ y ∈ (Y : Set X),
      Filter.Tendsto (fun n : ℕ ↦ (B ^ n) (S n y)) Filter.atTop (nhds y) := fun y hy ↦
    tendsto_const_nhds.congr fun n ↦
      (quarter_pow_quarterRightInvSeq heval_add heval_smul heval_basis heval_inj hBpow ha ha1
        n hy).symm
  have hS0 : ∀ y ∈ (Y : Set X), Filter.Tendsto (fun n : ℕ ↦ S n y) Filter.atTop (nhds 0) := by
    intro y hy
    change Filter.Tendsto
      (fun n : ℕ ↦ quarterRightInvSeq heval_add heval_smul heval_basis ha n y) Filter.atTop (nhds 0)
    have hm : ∀ (k : ℕ) (x : X) (hx : x ∈ quarterDiagSubspace basis k),
        Filter.Tendsto (fun n : ℕ ↦ quarterRightInvSeq heval_add heval_smul heval_basis ha n x)
          Filter.atTop (nhds 0) := by
      intro k x hx
      let bV := vandermondeDiagBasis heval_add heval_smul heval_basis ha k
      let xSub : quarterDiagSubspace basis k := ⟨x, hx⟩
      have hx_rep : xSub = ∑ i : Fin (k + 1), bV.repr xSub i • bV i :=
        (bV.sum_repr xSub).symm
      have hRn_eq : ∀ n : ℕ,
          quarterRightInvSeq heval_add heval_smul heval_basis ha n x =
            ∑ i : Fin (k + 1),
              bV.repr xSub i • quarterRightInvDiagVec basis a n k i := fun n ↦ by
        rw [quarterRightInvSeq_of_mem heval_add heval_smul heval_basis ha n
          (mem_quarterFiniteDiagSubspace_of_mem hx)]
        change quarterRightInvSubspaceMap heval_add heval_smul heval_basis ha n
          ⟨xSub.1, mem_quarterFiniteDiagSubspace_of_mem xSub.2⟩ = _
        rw [quarterRightInvSubspaceMap_mem_diag]
        have hx_eq :
            xSub = ∑ i : Fin (k + 1), bV.repr xSub i • vandermondeDiagSubVec basis a k i := by
          refine hx_rep.trans (Finset.sum_congr rfl fun i _ ↦ ?_)
          rw [vandermondeDiagBasis_apply]
        conv_lhs => rw [hx_eq]
        rw [map_sum, Submodule.coe_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [map_smul, quarterRightInvDiagMap_vandermonde]
        rfl
      simp_rw [hRn_eq]
      exact tendsto_finset_sum_zero Finset.univ fun i _ ↦ by
        simpa only [smul_zero] using (hRn_tendsto k i).const_smul (bV.repr xSub i)
    have hzero : Filter.Tendsto
        (fun n : ℕ ↦ quarterRightInvSeq heval_add heval_smul heval_basis ha n 0)
        Filter.atTop (nhds 0) :=
      tendsto_const_nhds.congr fun n ↦ by
        rw [quarterRightInvSeq_of_mem heval_add heval_smul heval_basis ha n (zero_mem Y),
          show (⟨(0 : X), zero_mem Y⟩ : Y) = 0 from rfl, map_zero]
    have hmem_add : ∀ x₁ x₂ (hx₁ : x₁ ∈ Y) (hx₂ : x₂ ∈ Y),
        Filter.Tendsto (fun n : ℕ ↦ quarterRightInvSeq heval_add heval_smul heval_basis ha n x₁)
          Filter.atTop (nhds 0) →
        Filter.Tendsto (fun n : ℕ ↦ quarterRightInvSeq heval_add heval_smul heval_basis ha n x₂)
          Filter.atTop (nhds 0) →
        Filter.Tendsto (fun n : ℕ ↦
            quarterRightInvSeq heval_add heval_smul heval_basis ha n (x₁ + x₂))
          Filter.atTop (nhds 0) := by
      intro x₁ x₂ hx₁ hx₂ ht₁ ht₂
      have hsum_eq : ∀ n : ℕ,
          quarterRightInvSeq heval_add heval_smul heval_basis ha n (x₁ + x₂) =
            quarterRightInvSeq heval_add heval_smul heval_basis ha n x₁ +
              quarterRightInvSeq heval_add heval_smul heval_basis ha n x₂ := fun n ↦ by
        rw [quarterRightInvSeq_of_mem heval_add heval_smul heval_basis ha n (add_mem hx₁ hx₂),
          quarterRightInvSeq_of_mem heval_add heval_smul heval_basis ha n hx₁,
          quarterRightInvSeq_of_mem heval_add heval_smul heval_basis ha n hx₂,
          show (⟨x₁ + x₂, add_mem hx₁ hx₂⟩ : Y) = ⟨x₁, hx₁⟩ + ⟨x₂, hx₂⟩ from rfl, map_add]
      simp_rw [hsum_eq]
      simpa only [add_zero] using ht₁.add ht₂
    dsimp only [Y] at hy
    rw [quarterFiniteDiagSubspace_def] at hy
    exact Submodule.iSup_induction' (quarterDiagSubspace basis)
      (motive := fun x _ ↦ Filter.Tendsto
        (fun n : ℕ ↦ quarterRightInvSeq heval_add heval_smul heval_basis ha n x)
        Filter.atTop (nhds 0))
      hm hzero hmem_add hy
  exact Dynamics.isTopologicallyMixing_clm_of_dense_tendsto_zero hDenseY hDenseY hB0 hS0 hBS

private lemma geom_sum_le_one_sub_inv {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) (m : ℕ) :
    ∑ j ∈ Finset.range m, θ ^ j ≤ (1 - θ)⁻¹ := by
  have h1 : 0 < 1 - θ := sub_pos.mpr hθ1
  have hmul : (∑ j ∈ Finset.range m, θ ^ j) * (1 - θ) = 1 - θ ^ m := geom_sum_mul_neg θ m
  have hle1 : 1 - θ ^ m ≤ 1 := sub_le_self 1 (pow_nonneg hθ0 m)
  rw [← one_div]
  exact (le_div_iff₀ h1).mpr (by linarith)

/-- Geometric norm estimate for $R_n f_i^k$ on $\ell^p(V_\infty, \mu)$ (`1 ≤ p < ∞`). -/
theorem norm_quarterRightInvDiagVec_lp_le {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    {μ : ℕ × ℕ → ℂ} {hμ : ∀ v, μ v ≠ 0} {C r : ℝ} (hC : 0 < C) (hr_gt1 : 1 < r)
    (hmu : ∀ i j : ℕ, ‖μ (i, j)‖ ≤ C * r ^ (i + j))
    {a : ℕ → ℝ} (ha_pos : ∀ m, 0 < a m) (ha_lt1 : ∀ m, a m < 1)
    (n k : ℕ) (i : Fin (k + 1)) :
    ‖quarterRightInvDiagVec (weightedLpBasisVec μ hμ p) a n k i‖ ≤
      (C * r ^ k / (1 - (a i.1) ^ p.toReal) ^ (1 / p.toReal)) *
        (r / (1 + a i.1)) ^ n := by
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le Fact.out).ne' hp
  have hai_pos : 0 < a i.1 := ha_pos i.1
  have hai_lt1 : a i.1 < 1 := ha_lt1 i.1
  have haip_lt1 : (a i.1) ^ p.toReal < 1 := Real.rpow_lt_one hai_pos.le hai_lt1 hp_pos
  have ha1_pos : 0 < 1 + a i.1 := by linarith
  let c : ℕ × ℕ → ℂ := fun v ↦ (a i.1 : ℂ) ^ v.2
  let s : Finset (ℕ × ℕ) := (Finset.range (k + n + 1)).image (fun j ↦ (k + n - j, j))
  have hinj : Set.InjOn (fun j : ℕ ↦ (k + n - j, j)) (Finset.range (k + n + 1) : Set ℕ) :=
    fun j₁ _ j₂ _ h ↦ congrArg Prod.snd h
  have hsum_eq :
      ∑ j ∈ Finset.range (k + n + 1),
          ((a i.1 : ℂ) ^ j) • weightedLpBasisVec μ hμ p (k + n - j, j) =
        ∑ v ∈ s, c v • weightedLpBasisVec μ hμ p v :=
    (Finset.sum_image (f := fun v ↦ c v • weightedLpBasisVec μ hμ p v) hinj).symm
  have hnorm_rpow :
      ‖∑ j ∈ Finset.range (k + n + 1),
          ((a i.1 : ℂ) ^ j) • weightedLpBasisVec μ hμ p (k + n - j, j)‖ ^ p.toReal ≤
        (C * r ^ (k + n)) ^ p.toReal / (1 - (a i.1) ^ p.toReal) := by
    rw [hsum_eq, norm_sum_weightedLpBasisVec_rpow hp c s,
      Finset.sum_image (f := fun v ↦ ‖μ v * c v‖ ^ p.toReal) hinj]
    calc ∑ j ∈ Finset.range (k + n + 1), ‖μ (k + n - j, j) * c (k + n - j, j)‖ ^ p.toReal
        ≤ ∑ j ∈ Finset.range (k + n + 1),
            (C * r ^ (k + n) * (a i.1) ^ j) ^ p.toReal := by
          refine Finset.sum_le_sum fun j hj ↦ Real.rpow_le_rpow (norm_nonneg _) ?_ hp_pos.le
          have hj_le : j ≤ k + n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          have hsum_idx : (k + n - j) + j = k + n := Nat.sub_add_cancel hj_le
          have hc_norm : ‖c (k + n - j, j)‖ = (a i.1) ^ j := by
            dsimp only [c]; rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg hai_pos.le]
          have hmu_j := hmu (k + n - j) j
          rw [hsum_idx] at hmu_j
          rw [norm_mul, hc_norm]
          exact mul_le_mul_of_nonneg_right hmu_j (pow_nonneg hai_pos.le j)
      _ = (C * r ^ (k + n)) ^ p.toReal *
            ∑ j ∈ Finset.range (k + n + 1), ((a i.1) ^ p.toReal) ^ j := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Real.mul_rpow (mul_nonneg hC.le (by positivity)) (pow_nonneg hai_pos.le j),
            ← Real.rpow_natCast (a i.1) j, ← Real.rpow_mul hai_pos.le,
            mul_comm (j : ℝ) p.toReal, Real.rpow_mul hai_pos.le, Real.rpow_natCast]
      _ ≤ (C * r ^ (k + n)) ^ p.toReal * (1 - (a i.1) ^ p.toReal)⁻¹ :=
          mul_le_mul_of_nonneg_left
            (geom_sum_le_one_sub_inv (Real.rpow_nonneg hai_pos.le p.toReal) haip_lt1 (k + n + 1))
            (by positivity)
      _ = (C * r ^ (k + n)) ^ p.toReal / (1 - (a i.1) ^ p.toReal) := div_eq_mul_inv _ _ |>.symm
  have hnorm_sum :
      ‖∑ j ∈ Finset.range (k + n + 1),
          ((a i.1 : ℂ) ^ j) • weightedLpBasisVec μ hμ p (k + n - j, j)‖ ≤
        (C * r ^ (k + n)) / (1 - (a i.1) ^ p.toReal) ^ (1 / p.toReal) := by
    have h1 := Real.rpow_le_rpow (by positivity) hnorm_rpow (by positivity : 0 ≤ 1 / p.toReal)
    rw [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hp_pos.ne', Real.rpow_one,
      Real.div_rpow (by positivity) (sub_nonneg.mpr haip_lt1.le),
      ← Real.rpow_mul (by positivity), mul_one_div_cancel hp_pos.ne', Real.rpow_one] at h1
    exact h1
  have hscale : ‖((1 + (a i.1 : ℂ)) ^ n)⁻¹‖ = ((1 + a i.1) ^ n)⁻¹ := by
    rw [norm_inv, norm_pow]
    congr 2
    have hc : (1 + (a i.1 : ℂ)) = ((1 + a i.1 : ℝ) : ℂ) := by push_cast; rfl
    rw [hc, Complex.norm_real, Real.norm_of_nonneg ha1_pos.le]
  rw [quarterRightInvDiagVec_def, norm_smul, hscale]
  calc ((1 + a i.1) ^ n)⁻¹ *
        ‖∑ j ∈ Finset.range (k + n + 1),
            ((a i.1 : ℂ) ^ j) • weightedLpBasisVec μ hμ p (k + n - j, j)‖
      ≤ ((1 + a i.1) ^ n)⁻¹ *
          ((C * r ^ (k + n)) / (1 - (a i.1) ^ p.toReal) ^ (1 / p.toReal)) :=
        mul_le_mul_of_nonneg_left hnorm_sum (by positivity)
    _ = (C * r ^ k / (1 - (a i.1) ^ p.toReal) ^ (1 / p.toReal)) * (r / (1 + a i.1)) ^ n := by
        rw [pow_add, div_pow]
        ring

lemma tendsto_quarterRightInvDiagVec_lp_zero {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    {μ : ℕ × ℕ → ℂ} {hμ : ∀ v, μ v ≠ 0} {C r : ℝ} (hC : 0 < C) (hr_gt1 : 1 < r)
    (hmu : ∀ i j : ℕ, ‖μ (i, j)‖ ≤ C * r ^ (i + j))
    {a : ℕ → ℝ} (ha_pos : ∀ m, 0 < a m) (ha_lt1 : ∀ m, a m < 1)
    (ha_gt : ∀ m, r < 1 + a m) (k : ℕ) (i : Fin (k + 1)) :
    Filter.Tendsto (fun n : ℕ ↦ quarterRightInvDiagVec (weightedLpBasisVec μ hμ p) a n k i)
      Filter.atTop (nhds 0) := by
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le Fact.out).ne' hp
  let M : ℝ := C * r ^ k / (1 - (a i.1) ^ p.toReal) ^ (1 / p.toReal)
  have hθ_nn : 0 ≤ r / (1 + a i.1) := div_nonneg (by positivity) (by linarith [ha_pos i.1])
  have hθ_lt1 : r / (1 + a i.1) < 1 :=
    (div_lt_one (by linarith [ha_pos i.1])).mpr (ha_gt i.1)
  have hlim : Filter.Tendsto (fun n : ℕ ↦ M * (r / (1 + a i.1)) ^ n) Filter.atTop (nhds 0) := by
    simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one hθ_nn hθ_lt1).const_mul M
  exact tendsto_zero_iff_norm_tendsto_zero.mpr <|
    squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun n ↦ norm_quarterRightInvDiagVec_lp_le hp hC hr_gt1 hmu ha_pos ha_lt1 n k i) hlim

/-- Geometric norm estimate for $R_n f_i^k$ on $c_0(V_\infty, \mu)$. -/
theorem norm_quarterRightInvDiagVec_c0_le {μ : ℕ × ℕ → ℂ} {hμ : ∀ v, μ v ≠ 0}
    {C r : ℝ} (hC : 0 < C) (hr_gt1 : 1 < r)
    (hmu : ∀ i j : ℕ, ‖μ (i, j)‖ ≤ C * r ^ (i + j))
    {a : ℕ → ℝ} (ha_pos : ∀ m, 0 < a m) (ha_lt1 : ∀ m, a m < 1)
    (n k : ℕ) (i : Fin (k + 1)) :
    ‖quarterRightInvDiagVec (WeightedC0.basisVec μ hμ) a n k i‖ ≤
      (C * r ^ k) * (r / (1 + a i.1)) ^ n := by
  have hai_pos : 0 < a i.1 := ha_pos i.1
  have hai_lt1 : a i.1 < 1 := ha_lt1 i.1
  have ha1_pos : 0 < 1 + a i.1 := by linarith
  have hnorm_sum :
      ‖∑ j ∈ Finset.range (k + n + 1),
          ((a i.1 : ℂ) ^ j) • WeightedC0.basisVec μ hμ (k + n - j, j)‖ ≤
        C * r ^ (k + n) := by
    refine WeightedC0.norm_le_of_forall_le (mul_nonneg hC.le (by positivity)) fun ⟨u, w⟩ ↦ ?_
    rw [WeightedC0.coe_sum, Finset.sum_apply]
    have hterm : (∑ j ∈ Finset.range (k + n + 1),
          (((a i.1 : ℂ) ^ j) • WeightedC0.basisVec μ hμ (k + n - j, j)) (u, w)) =
        if u + w = k + n then (a i.1 : ℂ) ^ w else 0 := by
      by_cases hsum : u + w = k + n
      · have hw_mem : w ∈ Finset.range (k + n + 1) := Finset.mem_range.mpr (by omega)
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hsum h, Finset.sum_eq_single w]
        · have hk_sub : k + n - w = u := by omega
          simp [WeightedC0.coe_smul, Pi.smul_apply, smul_eq_mul, hk_sub]
        · intro j _ hjw
          have hne : (u, w) ≠ (k + n - j, j) := fun h ↦ hjw (congrArg Prod.snd h).symm
          simp [WeightedC0.coe_smul, Pi.smul_apply, smul_eq_mul, WeightedC0.basisVec_ne hne]
        · exact fun h ↦ absurd hw_mem h
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hsum]
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        have hj_le : j ≤ k + n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        have hne : (u, w) ≠ (k + n - j, j) := fun h ↦ by
          have hu : u = k + n - j := congrArg Prod.fst h
          have hw : w = j := congrArg Prod.snd h
          omega
        simp [WeightedC0.coe_smul, Pi.smul_apply, smul_eq_mul, WeightedC0.basisVec_ne hne]
    rw [hterm]
    split_ifs with hsum
    · have ha_pow_le1 : ‖(a i.1 : ℂ) ^ w‖ ≤ 1 := by
        rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg hai_pos.le]
        exact pow_le_one₀ hai_pos.le hai_lt1.le
      calc ‖μ (u, w) * (a i.1 : ℂ) ^ w‖
          = ‖μ (u, w)‖ * ‖(a i.1 : ℂ) ^ w‖ := norm_mul _ _
        _ ≤ (C * r ^ (u + w)) * 1 := mul_le_mul (hmu u w) ha_pow_le1 (norm_nonneg _)
            (mul_nonneg hC.le (by positivity))
        _ = C * r ^ (k + n) := by rw [mul_one, hsum]
    · simp only [mul_zero, norm_zero]; positivity
  have hscale : ‖((1 + (a i.1 : ℂ)) ^ n)⁻¹‖ = ((1 + a i.1) ^ n)⁻¹ := by
    rw [norm_inv, norm_pow]
    congr 2
    have hc : (1 + (a i.1 : ℂ)) = ((1 + a i.1 : ℝ) : ℂ) := by push_cast; rfl
    rw [hc, Complex.norm_real, Real.norm_of_nonneg ha1_pos.le]
  rw [quarterRightInvDiagVec_def, norm_smul, hscale]
  calc ((1 + a i.1) ^ n)⁻¹ *
        ‖∑ j ∈ Finset.range (k + n + 1),
            ((a i.1 : ℂ) ^ j) • WeightedC0.basisVec μ hμ (k + n - j, j)‖
      ≤ ((1 + a i.1) ^ n)⁻¹ * (C * r ^ (k + n)) :=
        mul_le_mul_of_nonneg_left hnorm_sum (by positivity)
    _ = (C * r ^ k) * (r / (1 + a i.1)) ^ n := by rw [pow_add, div_pow]; ring

lemma tendsto_quarterRightInvDiagVec_c0_zero {μ : ℕ × ℕ → ℂ} {hμ : ∀ v, μ v ≠ 0}
    {C r : ℝ} (hC : 0 < C) (hr_gt1 : 1 < r)
    (hmu : ∀ i j : ℕ, ‖μ (i, j)‖ ≤ C * r ^ (i + j))
    {a : ℕ → ℝ} (ha_pos : ∀ m, 0 < a m) (ha_lt1 : ∀ m, a m < 1)
    (ha_gt : ∀ m, r < 1 + a m) (k : ℕ) (i : Fin (k + 1)) :
    Filter.Tendsto (fun n : ℕ ↦ quarterRightInvDiagVec (WeightedC0.basisVec μ hμ) a n k i)
      Filter.atTop (nhds 0) := by
  have hθ_nn : 0 ≤ r / (1 + a i.1) := div_nonneg (by positivity) (by linarith [ha_pos i.1])
  have hθ_lt1 : r / (1 + a i.1) < 1 :=
    (div_lt_one (by linarith [ha_pos i.1])).mpr (ha_gt i.1)
  have hlim : Filter.Tendsto (fun n : ℕ ↦ (C * r ^ k) * (r / (1 + a i.1)) ^ n)
      Filter.atTop (nhds 0) := by
    simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one hθ_nn hθ_lt1).const_mul (C * r ^ k)
  exact tendsto_zero_iff_norm_tendsto_zero.mpr <|
    squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun n ↦ norm_quarterRightInvDiagVec_c0_le hC hr_gt1 hmu ha_pos ha_lt1 n k i) hlim

end GeometricEstimates

/-! ### 5. Second proof of Statement 1 of Theorem `\ref{nxn}` via Vandermonde bases -/

section SecondProofNxN

/-- **Second proof of Statement 1 of `\label{nxn}` on $\ell^p(V_\infty, \mu)$ (`1 ≤ p < ∞`,
eventual bound)** via Vandermonde diagonal bases and the Hypercyclicity Criterion. -/
theorem rootedQuarter_isTopologicallyMixing_vandermonde_lp_of_eventually_le
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    {hfin : ∀ v, (chi rootedQuarterDigraph v).Finite} {μ : ℕ × ℕ → ℂ} {hμ : ∀ v, μ v ≠ 0}
    {B : WeightedLp μ hμ p →L[ℂ] WeightedLp μ hμ p}
    (hB : ∀ f v, B f v = backwardShiftFun rootedQuarterDigraph hfin f v)
    {q' : ℝ} (hq' : q' < 2) {M₀ : ℕ}
    (hbound : ∀ i j : ℕ, M₀ ≤ i + j → ‖μ (i, j)‖ ^ (1 / ((i + j : ℕ) : ℝ)) ≤ q') :
    Dynamics.IsTopologicallyMixing ⇑B := by
  obtain ⟨r, hr_gt1, hr_lt2, C, hC, hmu⟩ :=
    exists_quarter_weight_pow_bound_of_eventually hq' hbound
  let a := quarterVandermondeSeq r
  have ha_inj : Function.Injective a := quarterVandermondeSeq_injective hr_lt2
  have ha_pos : ∀ m, 0 < a m := quarterVandermondeSeq_pos hr_gt1 hr_lt2
  have ha_lt1 : ∀ m, a m < 1 := quarterVandermondeSeq_lt_one hr_lt2
  have ha1 : ∀ m, 1 + a m ≠ 0 := quarterVandermondeSeq_add_one_ne_zero hr_gt1 hr_lt2
  have ha_gt : ∀ m, r < 1 + a m := fun m ↦ by
    linarith [quarterVandermondeSeq_gt_sub_one hr_lt2 m]
  exact quarterVandermonde_isTopologicallyMixing_abstract
    (eval := fun f v ↦ f v) (basis := weightedLpBasisVec μ hμ p)
    (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl)
    (fun u v ↦ by
      by_cases huv : v = u
      · subst huv; simp
      · simp [huv])
    (fun _ _ h ↦ SequenceSpace.WeightedLp.ext h)
    (rootedQuarter_pow_apply_lp hB) (dense_span_weightedLpBasisVec hp) ha_inj ha1
    (tendsto_quarterRightInvDiagVec_lp_zero hp hC hr_gt1 hmu ha_pos ha_lt1 ha_gt)

/-- **Second proof of Statement 1 of `\label{nxn}` on $c_0(V_\infty, \mu)$ (eventual bound)**
via Vandermonde diagonal bases and the Hypercyclicity Criterion. -/
theorem rootedQuarter_isTopologicallyMixing_vandermonde_c0_of_eventually_le
    {hfin : ∀ v, (chi rootedQuarterDigraph v).Finite} {μ : ℕ × ℕ → ℂ} {hμ : ∀ v, μ v ≠ 0}
    {B : WeightedC0 μ hμ →L[ℂ] WeightedC0 μ hμ}
    (hB : ∀ f v, B f v = backwardShiftFun rootedQuarterDigraph hfin f v)
    {q' : ℝ} (hq' : q' < 2) {M₀ : ℕ}
    (hbound : ∀ i j : ℕ, M₀ ≤ i + j → ‖μ (i, j)‖ ^ (1 / ((i + j : ℕ) : ℝ)) ≤ q') :
    Dynamics.IsTopologicallyMixing ⇑B := by
  obtain ⟨r, hr_gt1, hr_lt2, C, hC, hmu⟩ :=
    exists_quarter_weight_pow_bound_of_eventually hq' hbound
  let a := quarterVandermondeSeq r
  have ha_inj : Function.Injective a := quarterVandermondeSeq_injective hr_lt2
  have ha_pos : ∀ m, 0 < a m := quarterVandermondeSeq_pos hr_gt1 hr_lt2
  have ha_lt1 : ∀ m, a m < 1 := quarterVandermondeSeq_lt_one hr_lt2
  have ha1 : ∀ m, 1 + a m ≠ 0 := quarterVandermondeSeq_add_one_ne_zero hr_gt1 hr_lt2
  have ha_gt : ∀ m, r < 1 + a m := fun m ↦ by
    linarith [quarterVandermondeSeq_gt_sub_one hr_lt2 m]
  exact quarterVandermonde_isTopologicallyMixing_abstract
    (eval := fun f v ↦ f v) (basis := WeightedC0.basisVec μ hμ)
    (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl)
    (fun u v ↦ by
      by_cases huv : v = u
      · subst huv; simp
      · simp [huv])
    (fun _ _ h ↦ WeightedC0.ext h)
    (rootedQuarter_pow_apply_c0 hB) WeightedC0.dense_span_basisVec ha_inj ha1
    (tendsto_quarterRightInvDiagVec_c0_zero hC hr_gt1 hmu ha_pos ha_lt1 ha_gt)

/-- **Second proof of Statement 1 of `\label{nxn}` on $\ell^p(V_\infty, \mu)$ (`1 ≤ p < ∞`)**:
if $B$ is bounded and $\limsup_{i+j \to \infty} |\mu_{v_{i,j}}|^{1/(i+j)} < 2$ in `[0, ∞]`, then
$B$ is topologically mixing (proved via Vandermonde diagonal bases and the Hypercyclicity
Criterion). -/
theorem rootedQuarter_isTopologicallyMixing_vandermonde_lp {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p ≠ ⊤) {hfin : ∀ v, (chi rootedQuarterDigraph v).Finite} {μ : ℕ × ℕ → ℂ}
    {hμ : ∀ v, μ v ≠ 0} {B : WeightedLp μ hμ p →L[ℂ] WeightedLp μ hμ p}
    (hB : ∀ f v, B f v = backwardShiftFun rootedQuarterDigraph hfin f v)
    (hlim : Filter.limsup
      (fun p : ℕ × ℕ ↦ ENNReal.ofReal (‖μ p‖ ^ (1 / ((p.1 + p.2 : ℕ) : ℝ))))
      (Filter.comap (fun p : ℕ × ℕ ↦ p.1 + p.2) Filter.atTop) < (2 : ℝ≥0∞)) :
    Dynamics.IsTopologicallyMixing ⇑B := by
  obtain ⟨q₀, hq₀, M₀, hM₀⟩ := exists_quarter_eventually_lt_two_of_ennreal_limsup_lt_two hlim
  exact rootedQuarter_isTopologicallyMixing_vandermonde_lp_of_eventually_le hp hB hq₀ hM₀

/-- **Second proof of Statement 1 of `\label{nxn}` on $c_0(V_\infty, \mu)$**: if $B$ is bounded
and $\limsup_{i+j \to \infty} |\mu_{v_{i,j}}|^{1/(i+j)} < 2$ in `[0, ∞]`, then $B$ is
topologically mixing (proved via Vandermonde diagonal bases and the Hypercyclicity Criterion). -/
theorem rootedQuarter_isTopologicallyMixing_vandermonde_c0
    {hfin : ∀ v, (chi rootedQuarterDigraph v).Finite} {μ : ℕ × ℕ → ℂ} {hμ : ∀ v, μ v ≠ 0}
    {B : WeightedC0 μ hμ →L[ℂ] WeightedC0 μ hμ}
    (hB : ∀ f v, B f v = backwardShiftFun rootedQuarterDigraph hfin f v)
    (hlim : Filter.limsup
      (fun p : ℕ × ℕ ↦ ENNReal.ofReal (‖μ p‖ ^ (1 / ((p.1 + p.2 : ℕ) : ℝ))))
      (Filter.comap (fun p : ℕ × ℕ ↦ p.1 + p.2) Filter.atTop) < (2 : ℝ≥0∞)) :
    Dynamics.IsTopologicallyMixing ⇑B := by
  obtain ⟨q₀, hq₀, M₀, hM₀⟩ := exists_quarter_eventually_lt_two_of_ennreal_limsup_lt_two hlim
  exact rootedQuarter_isTopologicallyMixing_vandermonde_c0_of_eventually_le hB hq₀ hM₀

/-- **Hypercyclicity on $\ell^p(V_\infty, \mu)$ (`1 ≤ p < ∞`) via the Vandermonde Hypercyclicity
Criterion**. -/
theorem rootedQuarter_isHypercyclic_vandermonde_lp {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p ≠ ⊤) {hfin : ∀ v, (chi rootedQuarterDigraph v).Finite} {μ : ℕ × ℕ → ℂ}
    {hμ : ∀ v, μ v ≠ 0} {B : WeightedLp μ hμ p →L[ℂ] WeightedLp μ hμ p}
    (hB : ∀ f v, B f v = backwardShiftFun rootedQuarterDigraph hfin f v)
    (hlim : Filter.limsup
      (fun p : ℕ × ℕ ↦ ENNReal.ofReal (‖μ p‖ ^ (1 / ((p.1 + p.2 : ℕ) : ℝ))))
      (Filter.comap (fun p : ℕ × ℕ ↦ p.1 + p.2) Filter.atTop) < (2 : ℝ≥0∞)) :
    Dynamics.IsHypercyclic B :=
  have : TopologicalSpace.SeparableSpace (WeightedLp μ hμ p) := separableSpace_weightedLp hp
  (rootedQuarter_isTopologicallyMixing_vandermonde_lp hp hB
    hlim).isTopologicallyTransitive.isHypercyclic

/-- **Hypercyclicity on $c_0(V_\infty, \mu)$ via the Vandermonde Hypercyclicity Criterion**. -/
theorem rootedQuarter_isHypercyclic_vandermonde_c0
    {hfin : ∀ v, (chi rootedQuarterDigraph v).Finite} {μ : ℕ × ℕ → ℂ} {hμ : ∀ v, μ v ≠ 0}
    {B : WeightedC0 μ hμ →L[ℂ] WeightedC0 μ hμ}
    (hB : ∀ f v, B f v = backwardShiftFun rootedQuarterDigraph hfin f v)
    (hlim : Filter.limsup
      (fun p : ℕ × ℕ ↦ ENNReal.ofReal (‖μ p‖ ^ (1 / ((p.1 + p.2 : ℕ) : ℝ))))
      (Filter.comap (fun p : ℕ × ℕ ↦ p.1 + p.2) Filter.atTop) < (2 : ℝ≥0∞)) :
    Dynamics.IsHypercyclic B :=
  (rootedQuarter_isTopologicallyMixing_vandermonde_c0 hB
    hlim).isTopologicallyTransitive.isHypercyclic

end SecondProofNxN

end Papers.arxiv_2312_13934
