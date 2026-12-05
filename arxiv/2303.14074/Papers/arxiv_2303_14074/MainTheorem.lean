module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francesco Dell'Accio, Alvise Sommariva,
   Marco Vianello, "Random sampling and unisolvent interpolation by almost everywhere analytic
   functions", arXiv:2303.14074, https://arxiv.org/abs/2303.14074. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Probability.Independence.Basic

import PaperLib.Analysis.Analytic.ZeroSet
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Topology.Bases

/-!
# Almost Sure Unisolvency of Random Interpolation by Almost Everywhere Analytic Functions

This module formalizes the core probabilistic unisolvency theorem and least-squares rank and
Gram-matrix corollaries for multivariate interpolation in spaces of almost everywhere real-analytic
functions on an open connected domain $\Omega \subseteq \mathbb{R}^d$:

1. **Vandermonde-like interpolation matrices and componentwise linear independence**: defines
   `vandermondeLikeMatrix`, the augmented bordered matrix `borderedVandermondeMatrix`, and the
   hypothesis bundle `IsAEAnalyticIndependent` asserting that each function $f_j$ is real analytic
   on $\Omega \setminus I_j$ for a relatively closed Lebesgue-null exceptional set
   $I_j \subseteq \Omega$, and that $\{f_0, \dots, f_{m-1}\}$ are linearly independent on every
   connected component `connectedComponentIn (Ω \ ⋃ j < m, I j) x` of the regular locus.
2. **Lebesgue-null zero sets of nontrivial linear combinations
   (`measure_setOf_linearComb_eq_zero`)**:
   uses second countability of $\mathbb{R}^d$ to enumerate the open connected components of
   $\Omega \setminus \bigcup_{j < m} I_j$ countably and applies Mityagin's zero-set theorem on
   each component.
3. **Almost sure nonsingularity under i.i.d. sampling with any probability density**: proves
   inductively via Laplace expansion along the last row (`det_borderedVandermondeMatrix`) and
   product-measure Fubini integration (`ae_imp_of_indepFun_withDensity`) that for any i.i.d.
   sequence $\{X_i\}_{i \ge 0}$ distributed on $\Omega$ with density $\sigma$, the square
   interpolation matrix $[f_j(X_i)]_{0 \le i, j < m}$ is almost surely nonsingular for every
   $m \ge 1$ (`ae_isUnit_vandermondeLike` and `ae_forall_isUnit_vandermondeLike`).
4. **Least-squares maximal rank and positive-definite Gram matrix**: proves that for
   $N \ge m \ge 1$, the rectangular $N \times m$ Vandermonde-like matrix has almost surely full
   column rank $m$ (`ae_rank_vandermondeLike_eq`) and almost surely positive definite Gram matrix
   $V^\top V$ (`ae_posDef_gram_vandermondeLike`), together with the global-density specialization
   (`ae_isUnit_vandermondeLike_univ`).

## Main declarations

* `Papers.arxiv_2303_14074.vandermondeLikeMatrix`: Vandermonde-like evaluation matrix
  $[f_j(x_i)]$.
* `Papers.arxiv_2303_14074.borderedVandermondeMatrix`: bordered $(k + 1) \times (k + 1)$
  interpolation matrix extending $V_k$ by a new node $x$.
* `Papers.arxiv_2303_14074.IsAEAnalyticIndependent`: hypothesis predicate for functions that are
  real analytic outside relatively closed Lebesgue-null sets and linearly independent on every
  connected component of the regular locus.
* `Papers.arxiv_2303_14074.measure_setOf_linearComb_eq_zero`: Lebesgue-nullity of the zero set of
  any nontrivial linear combination in $\Omega$.
* `Papers.arxiv_2303_14074.ae_isUnit_vandermondeLike`,
  `Papers.arxiv_2303_14074.ae_forall_isUnit_vandermondeLike`: almost sure invertibility of the
  square interpolation matrices $V_m$.
* `Papers.arxiv_2303_14074.ae_rank_vandermondeLike_eq`,
  `Papers.arxiv_2303_14074.ae_posDef_gram_vandermondeLike`: almost sure maximal rank of
  rectangular Vandermonde-like matrices and positive definiteness of their Gram matrices.

## Source correspondence

`mainAML.tex` (`arXiv:2303.14074v1`):
* Lines 142–181 (`\begin{theorem}`): `IsAEAnalyticIndependent`, `borderedVandermondeMatrix`,
  `measure_setOf_linearComb_eq_zero`, `ae_isUnit_vandermondeLike`,
  `ae_forall_isUnit_vandermondeLike`.
* Lines 184–188 (`\begin{Remark}`): `ae_isUnit_vandermondeLike_univ`.
* Lines 191–196 (`\begin{Remark}`): `ae_rank_vandermondeLike_eq`,
  `ae_posDef_gram_vandermondeLike`.

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Topology Matrix
open scoped ENNReal NNReal Matrix

namespace Papers.arxiv_2303_14074

/-! ### 1. Vandermonde-Like Interpolation Matrices -/

/-- The Vandermonde-like evaluation matrix $V_{i, j} = f_j(x_i)$ for functions `f : α → X → ℝ`
and evaluation nodes `x : ι → X`. -/
def vandermondeLikeMatrix {ι α X : Type*} (f : α → X → ℝ) (x : ι → X) : Matrix ι α ℝ :=
  Matrix.of fun i j ↦ f j (x i)

/-- Definitional formula for `vandermondeLikeMatrix`. -/
theorem vandermondeLikeMatrix_def {ι α X : Type*} (f : α → X → ℝ) (x : ι → X) :
    vandermondeLikeMatrix f x = Matrix.of fun i j ↦ f j (x i) := rfl

/-- Entry evaluation lemma for `vandermondeLikeMatrix`. -/
@[simp, grind =]
theorem vandermondeLikeMatrix_apply {ι α X : Type*} (f : α → X → ℝ) (x : ι → X) (i : ι) (j : α) :
    vandermondeLikeMatrix f x i j = f j (x i) := rfl

/-- The $(k + 1) \times (k + 1)$ bordered interpolation matrix $U_{k + 1}(x)$ formed by appending
row $(f_0(x), \dots, f_k(x))$ and column $(f_k(x_0), \dots, f_k(x_{k - 1}), f_k(x))^\top$ to the
$k \times k$ matrix $V_k = [f_j(x_i)]_{i, j < k}$. -/
def borderedVandermondeMatrix {X : Type*} {k : ℕ} (f : ℕ → X → ℝ) (x₀ : Fin k → X) (x : X) :
    Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ :=
  vandermondeLikeMatrix (fun j : Fin (k + 1) ↦ f j.1) (Fin.snoc x₀ x)

/-- Definitional formula for `borderedVandermondeMatrix`. -/
theorem borderedVandermondeMatrix_def {X : Type*} {k : ℕ} (f : ℕ → X → ℝ) (x₀ : Fin k → X)
    (x : X) :
    borderedVandermondeMatrix f x₀ x =
      vandermondeLikeMatrix (fun j : Fin (k + 1) ↦ f j.1) (Fin.snoc x₀ x) := rfl

/-- The leading $k \times k$ principal submatrix of `borderedVandermondeMatrix f x₀ x` is
`vandermondeLikeMatrix (fun j : Fin k ↦ f j.1) x₀`. -/
theorem borderedVandermondeMatrix_submatrix_castSucc {X : Type*} {k : ℕ} (f : ℕ → X → ℝ)
    (x₀ : Fin k → X) (x : X) :
    (borderedVandermondeMatrix f x₀ x).submatrix Fin.castSucc Fin.castSucc =
      vandermondeLikeMatrix (fun j : Fin k ↦ f j.1) x₀ := by
  ext i j
  simp [borderedVandermondeMatrix_def, vandermondeLikeMatrix_def, Fin.snoc_castSucc]

/-- Laplace expansion of $\det U_{k + 1}(x)$ along the last row:
$\det U_{k + 1}(x) = \det(V_k) f_k(x) + \sum_{j < k} \alpha_j f_j(x)$, where the minor
coefficients $\alpha_j$ depend only on `x₀` and not on `x`. -/
theorem det_borderedVandermondeMatrix {X : Type*} {k : ℕ} (f : ℕ → X → ℝ) (x₀ : Fin k → X)
    (x : X) :
    (borderedVandermondeMatrix f x₀ x).det =
      (vandermondeLikeMatrix (fun j : Fin k ↦ f j.1) x₀).det * f k x +
        ∑ j : Fin k,
          ((-1 : ℝ) ^ (k + (j : ℕ)) *
            ((borderedVandermondeMatrix f x₀ x).submatrix
              Fin.castSucc j.castSucc.succAbove).det) * f j.1 x := by
  rw [borderedVandermondeMatrix_def, Matrix.det_succ_row _ (Fin.last k), Fin.sum_univ_castSucc]
  have hlast_sign : (-1 : ℝ) ^ (k + k) = 1 := by
    rw [← two_mul, pow_mul]; norm_num
  have hlast_sub :
      (vandermondeLikeMatrix (fun j : Fin (k + 1) ↦ f j.1) (Fin.snoc x₀ x)).submatrix
        (Fin.last k).succAbove (Fin.last k).succAbove =
      vandermondeLikeMatrix (fun j : Fin k ↦ f j.1) x₀ := by
    simpa [Fin.succAbove_last, borderedVandermondeMatrix_def] using
      borderedVandermondeMatrix_submatrix_castSucc f x₀ x
  rw [add_comm]
  congr 1
  · simp only [Fin.val_last, hlast_sign, one_mul, vandermondeLikeMatrix_apply, Fin.snoc_last,
      hlast_sub]
    ring
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Fin.val_last, Fin.val_castSucc, Fin.succAbove_last, vandermondeLikeMatrix_apply,
      Fin.snoc_last]
    ring

/-! ### 2. Almost Everywhere Analytic Independent Families -/

/-- A sequence of functions $\{f_j\}_{j \in \mathbb{N}}$ on $\Omega \subseteq \mathbb{R}^d$ is
*almost everywhere analytic and componentwise linearly independent* up to order `m` if there exist
relatively closed Lebesgue-null exceptional sets $I_j \subseteq \Omega$ ($j < m$) such that each
$f_j$ is real analytic on $\Omega \setminus I_j$ and $\{f_0, \dots, f_{m-1}\}$ are linearly
independent on every connected component `connectedComponentIn (Ω \ ⋃ j < m, I j) u` of the
regular locus. -/
def IsAEAnalyticIndependent {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ) (m : ℕ) : Prop :=
  ∃ I : Fin m → Set (EuclideanSpace ℝ (Fin d)),
    (∀ j : Fin m, I j ⊆ Ω) ∧
    (∀ j : Fin m, IsOpen (Ω \ I j)) ∧
    (∀ j : Fin m, volume (I j) = 0) ∧
    (∀ j : Fin m, AnalyticOnNhd ℝ (f j.1) (Ω \ I j)) ∧
    ∀ u ∈ Ω \ ⋃ j : Fin m, I j,
      LinearIndependent ℝ
        (fun j : Fin m ↦ fun x : connectedComponentIn (Ω \ ⋃ j : Fin m, I j) u ↦ f j.1 x.1)

/-- Definitional characterization of `IsAEAnalyticIndependent`. -/
theorem isAEAnalyticIndependent_def {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ) (m : ℕ) :
    IsAEAnalyticIndependent Ω f m ↔
      ∃ I : Fin m → Set (EuclideanSpace ℝ (Fin d)),
        (∀ j : Fin m, I j ⊆ Ω) ∧
        (∀ j : Fin m, IsOpen (Ω \ I j)) ∧
        (∀ j : Fin m, volume (I j) = 0) ∧
        (∀ j : Fin m, AnalyticOnNhd ℝ (f j.1) (Ω \ I j)) ∧
        ∀ u ∈ Ω \ ⋃ j : Fin m, I j,
          LinearIndependent ℝ
            (fun j : Fin m ↦ fun x : connectedComponentIn (Ω \ ⋃ j : Fin m, I j) u ↦ f j.1 x.1) :=
  Iff.rfl

/-- Constructor for `IsAEAnalyticIndependent` in the everywhere-analytic case ($I_j = \emptyset$)
on a nonempty connected open domain $\Omega \subseteq \mathbb{R}^d$. -/
theorem isAEAnalyticIndependent_of_analyticOnNhd {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ_open : IsOpen Ω) (hΩ_conn : IsConnected Ω)
    {f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ} {m : ℕ}
    (hf_an : ∀ j : Fin m, AnalyticOnNhd ℝ (f j.1) Ω)
    (hf_li : LinearIndependent ℝ (fun j : Fin m ↦ fun x : Ω ↦ f j.1 x.1)) :
    IsAEAnalyticIndependent Ω f m := by
  refine ⟨fun _ ↦ ∅, fun _ ↦ empty_subset Ω, fun _ ↦ by simpa using hΩ_open,
    fun _ ↦ measure_empty, fun j ↦ by simpa using hf_an j, fun u hu ↦ ?_⟩
  have hdiff : Ω \ ⋃ _ : Fin m, (∅ : Set (EuclideanSpace ℝ (Fin d))) = Ω := by simp
  have hcomp :
      connectedComponentIn (Ω \ ⋃ _ : Fin m, (∅ : Set (EuclideanSpace ℝ (Fin d)))) u = Ω := by
    rw [hdiff]
    exact hΩ_conn.2.connectedComponentIn (by simpa [hdiff] using hu)
  rw [Fintype.linearIndependent_iff] at hf_li ⊢
  intro c hc
  refine hf_li c ?_
  ext ⟨x, hxΩ⟩
  have hxC :
      x ∈ connectedComponentIn (Ω \ ⋃ _ : Fin m, (∅ : Set (EuclideanSpace ℝ (Fin d)))) u := by
    rw [hcomp]; exact hxΩ
  simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using congrFun hc ⟨x, hxC⟩

private lemma isOpen_sdiff_iUnion_of_isOpen_sdiff {d m : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ_open : IsOpen Ω)
    {I : Fin m → Set (EuclideanSpace ℝ (Fin d))}
    (hI_open : ∀ j : Fin m, IsOpen (Ω \ I j)) :
    IsOpen (Ω \ ⋃ j : Fin m, I j) := by
  cases m with
  | zero => simpa using hΩ_open
  | succ k =>
    have heq : Ω \ ⋃ j : Fin (k + 1), I j = ⋂ j : Fin (k + 1), (Ω \ I j) := by
      ext x
      simp only [mem_sdiff, mem_iUnion, not_exists, mem_iInter]
      exact ⟨fun h j ↦ ⟨h.1, h.2 j⟩, fun h ↦ ⟨(h 0).1, fun j ↦ (h j).2⟩⟩
    rw [heq]
    exact isOpen_iInter_of_finite hI_open

/-- **Zero-set Lebesgue-nullity lemma**: under `IsAEAnalyticIndependent Ω f m`, for every nonzero
coefficient vector $c \in \mathbb{R}^m$, the zero set
$\{x \in \Omega \mid \sum_{j < m} c_j f_j(x) = 0\}$ has Lebesgue measure zero. -/
theorem measure_setOf_linearComb_eq_zero {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ_open : IsOpen Ω)
    {f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ} {m : ℕ}
    (hf : IsAEAnalyticIndependent Ω f m) {c : Fin m → ℝ} (hc : c ≠ 0) :
    volume {x ∈ Ω | ∑ j : Fin m, c j * f j.1 x = 0} = 0 := by
  obtain ⟨I, _, hI_open, hI_null, hI_an, hI_li⟩ := hf
  let Iall : Set (EuclideanSpace ℝ (Fin d)) := ⋃ j : Fin m, I j
  let U : Set (EuclideanSpace ℝ (Fin d)) := Ω \ Iall
  let g : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ ∑ j : Fin m, c j * f j.1 x
  have hU_open : IsOpen U := isOpen_sdiff_iUnion_of_isOpen_sdiff hΩ_open hI_open
  have hIall_null : volume Iall = 0 := measure_iUnion_null hI_null
  have hsub : {x ∈ Ω | g x = 0} ⊆ {x ∈ U | g x = 0} ∪ Iall := by
    rintro x ⟨hxΩ, hxg⟩
    by_cases hxI : x ∈ Iall
    · exact Or.inr hxI
    · exact Or.inl ⟨⟨hxΩ, hxI⟩, hxg⟩
  refine measure_mono_null hsub (measure_union_null ?_ hIall_null)
  let Comps : Set (Set (EuclideanSpace ℝ (Fin d))) :=
    Set.range fun u : U ↦ connectedComponentIn U u.1
  have hU_decomp : {x ∈ U | g x = 0} ⊆ ⋃ C ∈ Comps, {x ∈ C | g x = 0} := by
    rintro x ⟨hxU, hxg⟩
    exact mem_iUnion.mpr ⟨connectedComponentIn U x,
      mem_iUnion.mpr ⟨⟨⟨x, hxU⟩, rfl⟩, ⟨mem_connectedComponentIn hxU, hxg⟩⟩⟩
  have hctbl : Comps.Countable := by
    have hdisj : Comps.PairwiseDisjoint id := fun C₁ hC₁ C₂ hC₂ hne ↦ by
      obtain ⟨u₁, hC₁⟩ := hC₁
      obtain ⟨u₂, hC₂⟩ := hC₂
      subst hC₁ hC₂
      refine Set.disjoint_left.mpr fun y hy₁ hy₂ ↦ hne ?_
      dsimp only [id] at hy₁ hy₂ ⊢
      exact (connectedComponentIn_eq hy₁).trans (connectedComponentIn_eq hy₂).symm
    refine hdisj.countable_of_isOpen (fun C hC ↦ ?_) (fun C hC ↦ ?_)
    · obtain ⟨u, rfl⟩ := hC
      exact hU_open.connectedComponentIn
    · obtain ⟨u, rfl⟩ := hC
      exact ⟨u.1, mem_connectedComponentIn u.2⟩
  refine measure_mono_null hU_decomp ((measure_biUnion_null_iff hctbl).mpr fun C hC ↦ ?_)
  obtain ⟨u, rfl⟩ := hC
  have hCU : connectedComponentIn U u.1 ⊆ U := connectedComponentIn_subset U u.1
  have hC_conn : IsPreconnected (connectedComponentIn U u.1) := isPreconnected_connectedComponentIn
  have hg_an : AnalyticOnNhd ℝ g (connectedComponentIn U u.1) := by
    intro x hxC
    dsimp only [g]
    refine Finset.induction_on Finset.univ (by simpa using analyticAt_const) fun j s hjs ih ↦ ?_
    simp only [Finset.sum_insert hjs]
    have hxIj : x ∈ Ω \ I j := by
      have hxU := hCU hxC
      exact ⟨hxU.1, fun hxmem ↦ hxU.2 (mem_iUnion.mpr ⟨j, hxmem⟩)⟩
    exact (analyticAt_const.mul (hI_an j x hxIj)).add ih
  have hg_ne : ∃ x ∈ connectedComponentIn U u.1, g x ≠ 0 := by
    by_contra hall
    push Not at hall
    have hlin :
        ∑ j : Fin m,
          c j • (fun x : connectedComponentIn U u.1 ↦ f j.1 x.1) = 0 := by
      ext ⟨x, hxC⟩
      simpa [g, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hall x hxC
    exact hc (funext (Fintype.linearIndependent_iff.mp (hI_li u.1 u.2) c hlin))
  exact hg_an.measure_setOf_eq_zero hC_conn hg_ne

/-! ### 3. Probabilistic Induction Under Continuous Density Sampling -/

/-- A family of functions `f` is `IsAEAnalyticIndependent Ω f k` for every `k ≤ m` once it is
`IsAEAnalyticIndependent Ω f m` on an open set `Ω`. -/
private theorem isAEAnalyticIndependent_of_le {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ_open : IsOpen Ω)
    {f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ} {k m : ℕ} (hkm : k ≤ m)
    (hf : IsAEAnalyticIndependent Ω f m) :
    IsAEAnalyticIndependent Ω f k := by
  obtain ⟨I, hI_sub, hI_open, hI_null, hI_an, hI_li⟩ := hf
  let emb : Fin k ↪ Fin m := Fin.castLEEmb hkm
  let I' : Fin k → Set (EuclideanSpace ℝ (Fin d)) := fun j ↦ I (emb j)
  refine ⟨I', fun j ↦ hI_sub (emb j), fun j ↦ hI_open (emb j),
    fun j ↦ hI_null (emb j), fun j ↦ hI_an (emb j), fun u hu ↦ ?_⟩
  let U' : Set (EuclideanSpace ℝ (Fin d)) := Ω \ ⋃ j : Fin k, I' j
  let U : Set (EuclideanSpace ℝ (Fin d)) := Ω \ ⋃ j : Fin m, I j
  have hU_sub_U' : U ⊆ U' := by
    intro y hy
    refine ⟨hy.1, fun hyI' ↦ hy.2 ?_⟩
    obtain ⟨j, hj⟩ := mem_iUnion.mp hyI'
    exact mem_iUnion.mpr ⟨emb j, hj⟩
  let C' : Set (EuclideanSpace ℝ (Fin d)) := connectedComponentIn U' u
  have hC'_open : IsOpen C' :=
    (isOpen_sdiff_iUnion_of_isOpen_sdiff hΩ_open fun j ↦ hI_open (emb j)).connectedComponentIn
  have huC' : u ∈ C' := mem_connectedComponentIn hu
  have hC'U_nonempty : (C' ∩ U).Nonempty := by
    have hdiff_null : volume (C' \ U) = 0 := by
      refine measure_mono_null (fun y hy ↦ ?_) (measure_iUnion_null hI_null)
      have hyU' : y ∈ U' := connectedComponentIn_subset U' u hy.1
      by_contra hyI
      exact hy.2 ⟨hyU'.1, hyI⟩
    by_contra hemp
    rw [not_nonempty_iff_eq_empty] at hemp
    have hsub_diff : C' ⊆ C' \ U := fun y hy ↦ ⟨hy, fun hyU ↦ by
      have : y ∈ C' ∩ U := ⟨hy, hyU⟩
      rw [hemp] at this
      exact this⟩
    have hC'_null : volume C' = 0 := measure_mono_null hsub_diff hdiff_null
    exact (hC'_open.measure_ne_zero volume ⟨u, huC'⟩) hC'_null
  obtain ⟨y₀, hy₀C', hy₀U⟩ := hC'U_nonempty
  let D : Set (EuclideanSpace ℝ (Fin d)) := connectedComponentIn U y₀
  have hD_sub_C' : D ⊆ C' := by
    dsimp only [D, C'] at hy₀C' ⊢
    rw [connectedComponentIn_eq hy₀C']
    exact connectedComponentIn_mono y₀ hU_sub_U'
  rw [Fintype.linearIndependent_iff]
  intro c hc j
  let c' : Fin m → ℝ := fun i ↦ if h : i.1 < k then c ⟨i.1, h⟩ else 0
  have hc' : ∑ i : Fin m, c' i • (fun z : D ↦ f i.1 z.1) = 0 := by
    ext ⟨z, hzD⟩
    have hzC' := hD_sub_C' hzD
    have hcz := congrFun hc ⟨z, hzC'⟩
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hcz ⊢
    have hsum_eq : (∑ i : Fin m, c' i * f i.1 z) = ∑ r : Fin k, c r * f r.1 z := by
      have hsplit : (∑ i : Fin m, c' i * f i.1 z) =
          ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ i.1 < k), c' i * f i.1 z := by
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi ↦ ?_
        have hnot : ¬ i.1 < k := by simpa using hi
        simp [c', hnot]
      rw [hsplit]
      refine Finset.sum_bij
        (fun (i : Fin m) (hi : i ∈ Finset.univ.filter (fun i : Fin m ↦ i.1 < k)) ↦
          (⟨i.1, (Finset.mem_filter.mp hi).2⟩ : Fin k))
        (fun _ _ ↦ Finset.mem_univ _)
        (fun i₁ _ i₂ _ h ↦ Fin.ext (Fin.mk.inj h))
        (fun r _ ↦ ⟨emb r,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, r.2⟩, Fin.ext rfl⟩)
        (fun i hi ↦ by
          have hik : i.1 < k := (Finset.mem_filter.mp hi).2
          simp [c', hik])
    rw [hsum_eq, hcz]
  have hci := Fintype.linearIndependent_iff.mp (hI_li y₀ hy₀U) c' hc' (emb j)
  simpa [c', emb] using hci

/-- Product-measure Fubini bridge: if $Y$ and $Z$ are independent random variables, $Z$ has density
$\sigma$ supported on $\Omega$ with respect to Lebesgue measure, and for every $y \in G$ the zero
set $\{x \in \Omega \mid P(y, x) = 0\}$ is Lebesgue-null, then almost surely $Y(\omega) \in G$
implies $Z(\omega) \in \Omega$ and $P(Y(\omega), Z(\omega)) \neq 0$. -/
private theorem ae_imp_of_indepFun_withDensity {d : ℕ} {Ω₀ β : Type*} [MeasurableSpace Ω₀]
    [MeasurableSpace β] {μ₀ : Measure Ω₀} [IsProbabilityMeasure μ₀]
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ_meas : MeasurableSet Ω)
    {σ : EuclideanSpace ℝ (Fin d) → ℝ≥0∞}
    {Y : Ω₀ → β} (hY_meas : Measurable Y)
    {Z : Ω₀ → EuclideanSpace ℝ (Fin d)} (hZ_meas : Measurable Z)
    (hindep : IndepFun Y Z μ₀)
    (hlaw : μ₀.map Z = volume.withDensity (Ω.indicator σ))
    {G : Set β} (hG_meas : MeasurableSet G)
    {P : β → EuclideanSpace ℝ (Fin d) → ℝ} (hP_meas : Measurable (Function.uncurry P))
    (hnull : ∀ y ∈ G, volume {x ∈ Ω | P y x = 0} = 0) :
    ∀ᵐ ω ∂μ₀, Y ω ∈ G → Z ω ∈ Ω ∧ P (Y ω) (Z ω) ≠ 0 := by
  let B : Set (β × EuclideanSpace ℝ (Fin d)) :=
    {p | p.1 ∈ G ∧ ¬ (p.2 ∈ Ω ∧ P p.1 p.2 ≠ 0)}
  have hB_meas : MeasurableSet B :=
    (hG_meas.preimage measurable_fst).inter
      ((hΩ_meas.preimage measurable_snd).inter
        (isClosed_singleton.measurableSet.preimage hP_meas).compl).compl
  have hprod : μ₀.map (fun ω ↦ (Y ω, Z ω)) = (μ₀.map Y).prod (μ₀.map Z) :=
    (indepFun_iff_map_prod_eq_prod_map_map hY_meas.aemeasurable hZ_meas.aemeasurable).mp hindep
  have hB_zero : (μ₀.map (fun ω ↦ (Y ω, Z ω))) B = 0 := by
    rw [hprod, Measure.prod_apply hB_meas]
    refine lintegral_eq_zero_of_ae_eq_zero (ae_of_all _ fun y ↦ ?_)
    dsimp only [Pi.zero_apply]
    by_cases hyG : y ∈ G
    · have hslice : Prod.mk y ⁻¹' B = {x ∈ Ω | P y x = 0} ∪ Ωᶜ := by
        ext x
        simp only [B, mem_preimage, mem_ofPred_eq, hyG, true_and, mem_union, mem_compl_iff]
        tauto
      rw [hslice, hlaw]
      refine measure_union_null ?_ ?_
      · have hzero_meas : MeasurableSet {x ∈ Ω | P y x = 0} :=
          hΩ_meas.inter
            (isClosed_singleton.measurableSet.preimage
              (hP_meas.comp (measurable_const.prodMk measurable_id)))
        rw [withDensity_apply _ hzero_meas]
        exact setLIntegral_measure_zero _ _ (hnull y hyG)
      · rw [withDensity_apply _ hΩ_meas.compl]
        have hzero : ∀ x ∈ Ωᶜ, Ω.indicator σ x = 0 := fun x hx ↦ Set.indicator_of_notMem hx σ
        rw [setLIntegral_congr_fun hΩ_meas.compl hzero]
        simp
    · have hempty : Prod.mk y ⁻¹' B = ∅ := by
        ext x
        simp [B, hyG]
      simp [hempty]
  have hpre : (fun ω ↦ (Y ω, Z ω)) ⁻¹' B = {ω | ¬ (Y ω ∈ G → Z ω ∈ Ω ∧ P (Y ω) (Z ω) ≠ 0)} := by
    ext ω
    simp [B]
  rw [Measure.map_apply (hY_meas.prodMk hZ_meas) hB_meas, hpre] at hB_zero
  exact ae_iff.mpr hB_zero

/-! ### 4. Main Theorems: Almost Sure Unisolvency and Least-Squares Full Rank -/

/-- **Main Theorem (fixed truncation order $m \ge 1$)**: Let $\Omega \subseteq \mathbb{R}^d$ be an
open connected set, $\{f_j\}_{j \ge 0}$ a sequence of functions satisfying
`IsAEAnalyticIndependent Ω f m`, and $\{X_i\}_{i \ge 0}$ a sequence of independent random
variables distributed on $\Omega$ with probability density $\sigma$ (with respect to Lebesgue
measure). Then for any $m \ge 1$, the $m \times m$ interpolation matrix
$[f_j(X_i)]_{0 \le i, j < m}$ is almost surely nonsingular (invertible), and every $X_i$ lies
in $\Omega$ almost surely. -/
theorem ae_isUnit_vandermondeLike {d : ℕ} {Ω₀ : Type*} [MeasurableSpace Ω₀]
    {μ₀ : Measure Ω₀} [IsProbabilityMeasure μ₀]
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ_open : IsOpen Ω)
    {f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ} (hf_meas : ∀ j : ℕ, Measurable (f j))
    {m : ℕ} (hm : 1 ≤ m) (hf : IsAEAnalyticIndependent Ω f m)
    {σ : EuclideanSpace ℝ (Fin d) → ℝ≥0∞}
    {X : ℕ → Ω₀ → EuclideanSpace ℝ (Fin d)} (hX_meas : ∀ i : ℕ, Measurable (X i))
    (hindep : iIndepFun X μ₀)
    (hlaw : ∀ i : ℕ, μ₀.map (X i) = volume.withDensity (Ω.indicator σ)) :
    ∀ᵐ ω ∂μ₀, (∀ i : Fin m, X i.1 ω ∈ Ω) ∧
      IsUnit (vandermondeLikeMatrix (fun j : Fin m ↦ f j.1) (fun i : Fin m ↦ X i.1 ω)) := by
  obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hm)
  suffices hrec : ∀ k : ℕ, k ≤ m' + 1 →
      ∀ᵐ ω ∂μ₀, (∀ i : Fin k, X i.1 ω ∈ Ω) ∧
        (vandermondeLikeMatrix (fun j : Fin k ↦ f j.1) (fun i : Fin k ↦ X i.1 ω)).det ≠ 0 by
    filter_upwards [hrec (m' + 1) le_rfl] with ω hω
    exact ⟨hω.1, (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hω.2)⟩
  intro k
  induction k with
  | zero =>
    intro _
    exact ae_of_all _ fun _ ↦ ⟨fun i ↦ Fin.elim0 i, by simp⟩
  | succ k ih =>
    intro hkm
    have hk_le : k ≤ m' + 1 := Nat.le_of_succ_le hkm
    have hfk : IsAEAnalyticIndependent Ω f (k + 1) :=
      isAEAnalyticIndependent_of_le hΩ_open hkm hf
    let Y : Ω₀ → Fin k → EuclideanSpace ℝ (Fin d) := fun ω i ↦ X i.1 ω
    have hY_meas : Measurable Y := Measurable.of_eval fun i ↦ hX_meas i.1
    have hindep_k : IndepFun Y (X k) μ₀ := by
      let S : Finset ℕ := Finset.range k
      have hdisj : Disjoint S {k} := Finset.disjoint_singleton_right.mpr Finset.notMem_range_self
      have hsub := hindep.indepFun_finset S {k} hdisj hX_meas
      let πL : (S → EuclideanSpace ℝ (Fin d)) → (Fin k → EuclideanSpace ℝ (Fin d)) :=
        fun u i ↦ u ⟨i.1, Finset.mem_range.mpr i.2⟩
      let πR : (({k} : Finset ℕ) → EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d) :=
        fun u ↦ u ⟨k, Finset.mem_singleton_self k⟩
      have hcomp :
          IndepFun (πL ∘ fun ω (i : S) ↦ X i.1 ω)
            (πR ∘ fun ω (i : ({k} : Finset ℕ)) ↦ X i.1 ω) μ₀ :=
        hsub.comp (Measurable.of_eval fun i ↦ measurable_pi_apply _) (measurable_pi_apply _)
      exact hcomp
    let G : Set (Fin k → EuclideanSpace ℝ (Fin d)) :=
      {y | (∀ i : Fin k, y i ∈ Ω) ∧
        (vandermondeLikeMatrix (fun j : Fin k ↦ f j.1) y).det ≠ 0}
    have hG_meas : MeasurableSet G := by
      have h1 : MeasurableSet {y : Fin k → EuclideanSpace ℝ (Fin d) | ∀ i : Fin k, y i ∈ Ω} := by
        have heq : {y : Fin k → EuclideanSpace ℝ (Fin d) | ∀ i : Fin k, y i ∈ Ω} =
            ⋂ i : Fin k, (fun y : Fin k → EuclideanSpace ℝ (Fin d) ↦ y i) ⁻¹' Ω := by
          ext y
          simp only [mem_ofPred_eq, mem_iInter, mem_preimage]
        rw [heq]
        exact MeasurableSet.iInter fun i ↦ hΩ_open.measurableSet.preimage (measurable_pi_apply i)
      have hdet_meas :
          Measurable fun y : Fin k → EuclideanSpace ℝ (Fin d) ↦
            (vandermondeLikeMatrix (fun j : Fin k ↦ f j.1) y).det := by
        simp_rw [Matrix.det_apply]
        refine Finset.measurable_sum _ fun σ _ ↦ ?_
        refine (Finset.measurable_prod _ fun i _ ↦ ?_).const_smul _
        exact (hf_meas i.1).comp (measurable_pi_apply (σ i))
      exact h1.inter (isClosed_singleton.measurableSet.preimage hdet_meas).compl
    let P : (Fin k → EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d) → ℝ :=
      fun y x ↦ (borderedVandermondeMatrix f y x).det
    have hP_meas : Measurable (Function.uncurry P) := by
      dsimp only [P, Function.uncurry]
      simp_rw [Matrix.det_apply]
      refine Finset.measurable_sum _ fun σ _ ↦ ?_
      refine (Finset.measurable_prod _ fun j _ ↦ ?_).const_smul _
      refine Fin.lastCases ?_ ?_ (σ j)
      · simp only [borderedVandermondeMatrix_def, vandermondeLikeMatrix_apply, Fin.snoc_last]
        exact (hf_meas j.1).comp measurable_snd
      · intro i'
        simp only [borderedVandermondeMatrix_def, vandermondeLikeMatrix_apply, Fin.snoc_castSucc]
        exact (hf_meas j.1).comp ((measurable_pi_apply i').comp measurable_fst)
    have hnull : ∀ y ∈ G, volume {x ∈ Ω | P y x = 0} = 0 := by
      intro y hy
      let c : Fin (k + 1) → ℝ := Fin.snoc
        (fun j : Fin k ↦ (-1 : ℝ) ^ (k + (j : ℕ)) *
          ((borderedVandermondeMatrix f y 0).submatrix Fin.castSucc j.castSucc.succAbove).det)
        (vandermondeLikeMatrix (fun j : Fin k ↦ f j.1) y).det
      have hc : c ≠ 0 := by
        intro hc0
        have hlast := congrFun hc0 (Fin.last k)
        simp only [c, Fin.snoc_last, Pi.zero_apply] at hlast
        exact hy.2 hlast
      have hP_eq : ∀ x : EuclideanSpace ℝ (Fin d),
          P y x = ∑ j : Fin (k + 1), c j * f j.1 x := fun x ↦ by
        dsimp only [P]
        rw [det_borderedVandermondeMatrix, Fin.sum_univ_castSucc]
        simp only [c, Fin.snoc_last, Fin.snoc_castSucc]
        rw [add_comm]
        congr 1
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        congr 1
        have hsub_eq :
            (borderedVandermondeMatrix f y x).submatrix Fin.castSucc j.castSucc.succAbove =
              (borderedVandermondeMatrix f y 0).submatrix Fin.castSucc j.castSucc.succAbove := by
          ext a b
          simp [borderedVandermondeMatrix_def, vandermondeLikeMatrix_def, Fin.snoc_castSucc]
        rw [hsub_eq]
      have hset_eq : {x ∈ Ω | P y x = 0} = {x ∈ Ω | ∑ j : Fin (k + 1), c j * f j.1 x = 0} := by
        ext x; simp [hP_eq x]
      rw [hset_eq]
      exact measure_setOf_linearComb_eq_zero hΩ_open hfk hc
    have hstep := ae_imp_of_indepFun_withDensity hΩ_open.measurableSet hY_meas (hX_meas k)
      hindep_k (hlaw k) hG_meas hP_meas hnull
    filter_upwards [ih hk_le, hstep] with ω hω_prev hω_step
    obtain ⟨hxkΩ, hdet_ne⟩ := hω_step hω_prev
    refine ⟨fun i ↦ Fin.lastCases hxkΩ hω_prev.1 i, ?_⟩
    have hmat_eq : vandermondeLikeMatrix (fun j : Fin (k + 1) ↦ f j.1)
        (fun i : Fin (k + 1) ↦ X i.1 ω) = borderedVandermondeMatrix f (Y ω) (X k ω) := by
      ext i j
      refine Fin.lastCases ?_ ?_ i
      · simp [borderedVandermondeMatrix_def, Fin.snoc_last]
      · intro i'
        simp [Y, borderedVandermondeMatrix_def, Fin.snoc_castSucc]
    rw [hmat_eq]
    exact hdet_ne

/-- **Main Theorem (full random sequence $\{X_i\}_{i \ge 0}$)**: if `IsAEAnalyticIndependent Ω f m`
holds for every $m \ge 1$, then almost surely the square interpolation matrix $V_m = [f_j(X_i)]$
is nonsingular simultaneously for all $m \ge 1$. -/
theorem ae_forall_isUnit_vandermondeLike {d : ℕ} {Ω₀ : Type*} [MeasurableSpace Ω₀]
    {μ₀ : Measure Ω₀} [IsProbabilityMeasure μ₀]
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ_open : IsOpen Ω)
    {f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ} (hf_meas : ∀ j : ℕ, Measurable (f j))
    (hf : ∀ m : ℕ, 1 ≤ m → IsAEAnalyticIndependent Ω f m)
    {σ : EuclideanSpace ℝ (Fin d) → ℝ≥0∞}
    {X : ℕ → Ω₀ → EuclideanSpace ℝ (Fin d)} (hX_meas : ∀ i : ℕ, Measurable (X i))
    (hindep : iIndepFun X μ₀)
    (hlaw : ∀ i : ℕ, μ₀.map (X i) = volume.withDensity (Ω.indicator σ)) :
    ∀ᵐ ω ∂μ₀, ∀ m : ℕ, 1 ≤ m →
      (∀ i : Fin m, X i.1 ω ∈ Ω) ∧
        IsUnit (vandermondeLikeMatrix (fun j : Fin m ↦ f j.1) (fun i : Fin m ↦ X i.1 ω)) := by
  rw [ae_all_iff]
  intro m
  by_cases hm : 1 ≤ m
  · filter_upwards [ae_isUnit_vandermondeLike hΩ_open hf_meas hm (hf m hm) hX_meas hindep hlaw]
      with ω hω _
    exact hω
  · exact ae_of_all _ fun _ h ↦ absurd h hm

/-- **Least-Squares Maximal Rank**: for $N \ge m \ge 1$, the rectangular $N \times m$
Vandermonde-like matrix $V = [f_j(X_i)]_{0 \le i < N,\, 0 \le j < m}$ has almost surely injective
column-action `V.mulVec` and maximal matrix rank `V.rank = m`. -/
theorem ae_rank_vandermondeLike_eq {d : ℕ} {Ω₀ : Type*} [MeasurableSpace Ω₀]
    {μ₀ : Measure Ω₀} [IsProbabilityMeasure μ₀]
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ_open : IsOpen Ω)
    {f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ} (hf_meas : ∀ j : ℕ, Measurable (f j))
    {m N : ℕ} (hm : 1 ≤ m) (hmn : m ≤ N) (hf : IsAEAnalyticIndependent Ω f m)
    {σ : EuclideanSpace ℝ (Fin d) → ℝ≥0∞}
    {X : ℕ → Ω₀ → EuclideanSpace ℝ (Fin d)} (hX_meas : ∀ i : ℕ, Measurable (X i))
    (hindep : iIndepFun X μ₀)
    (hlaw : ∀ i : ℕ, μ₀.map (X i) = volume.withDensity (Ω.indicator σ)) :
    ∀ᵐ ω ∂μ₀,
      Function.Injective
          (vandermondeLikeMatrix (fun j : Fin m ↦ f j.1) (fun i : Fin N ↦ X i.1 ω)).mulVec ∧
        (vandermondeLikeMatrix (fun j : Fin m ↦ f j.1) (fun i : Fin N ↦ X i.1 ω)).rank = m := by
  filter_upwards [ae_isUnit_vandermondeLike hΩ_open hf_meas hm hf hX_meas hindep hlaw] with ω hω
  let V : Matrix (Fin N) (Fin m) ℝ :=
    vandermondeLikeMatrix (fun j : Fin m ↦ f j.1) (fun i : Fin N ↦ X i.1 ω)
  let Vm : Matrix (Fin m) (Fin m) ℝ :=
    vandermondeLikeMatrix (fun j : Fin m ↦ f j.1) (fun i : Fin m ↦ X i.1 ω)
  have hinj : Function.Injective V.mulVec := by
    change Function.Injective (Matrix.mulVecLin V)
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro c hc
    have hc0 : V *ᵥ c = 0 := LinearMap.mem_ker.mp hc
    have hmc0 : Vm *ᵥ c = 0 := by
      ext i
      have hi : (V *ᵥ c) (Fin.castLE hmn i) = 0 := congrFun hc0 (Fin.castLE hmn i)
      simpa [V, Vm, Matrix.mulVec, dotProduct] using hi
    exact Matrix.mulVec_injective_iff_isUnit.mpr hω.2 (hmc0.trans (Matrix.mulVec_zero Vm).symm)
  refine ⟨hinj, ?_⟩
  have hle : V.rank ≤ m := (Matrix.rank_le_width V).trans (by simp)
  have hge : m ≤ V.rank := by
    have hker : LinearMap.ker (Matrix.mulVecLin V) = ⊥ :=
      LinearMap.ker_eq_bot.mpr hinj
    have hfin := LinearMap.finrank_range_add_finrank_ker (Matrix.mulVecLin V)
    rw [hker, finrank_bot, add_zero, Module.finrank_pi, Fintype.card_fin] at hfin
    exact hfin.symm.le
  exact le_antisymm hle hge

/-- **Least-Squares Positive-Definite Gram Matrix**: for $N \ge m \ge 1$, the $m \times m$ Gram
matrix $V^\top V$ of the rectangular Vandermonde-like matrix
$V = [f_j(X_i)]_{0 \le i < N,\, 0 \le j < m}$ is almost surely positive definite. -/
theorem ae_posDef_gram_vandermondeLike {d : ℕ} {Ω₀ : Type*} [MeasurableSpace Ω₀]
    {μ₀ : Measure Ω₀} [IsProbabilityMeasure μ₀]
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ_open : IsOpen Ω)
    {f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ} (hf_meas : ∀ j : ℕ, Measurable (f j))
    {m N : ℕ} (hm : 1 ≤ m) (hmn : m ≤ N) (hf : IsAEAnalyticIndependent Ω f m)
    {σ : EuclideanSpace ℝ (Fin d) → ℝ≥0∞}
    {X : ℕ → Ω₀ → EuclideanSpace ℝ (Fin d)} (hX_meas : ∀ i : ℕ, Measurable (X i))
    (hindep : iIndepFun X μ₀)
    (hlaw : ∀ i : ℕ, μ₀.map (X i) = volume.withDensity (Ω.indicator σ)) :
    ∀ᵐ ω ∂μ₀,
      ((vandermondeLikeMatrix (fun j : Fin m ↦ f j.1) (fun i : Fin N ↦ X i.1 ω))ᵀ *
        vandermondeLikeMatrix (fun j : Fin m ↦ f j.1) (fun i : Fin N ↦ X i.1 ω)).PosDef := by
  filter_upwards [ae_rank_vandermondeLike_eq hΩ_open hf_meas hm hmn hf hX_meas hindep hlaw]
    with ω hω
  let V : Matrix (Fin N) (Fin m) ℝ :=
    vandermondeLikeMatrix (fun j : Fin m ↦ f j.1) (fun i : Fin N ↦ X i.1 ω)
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨?_, fun c hc ↦ ?_⟩
  · ext i j
    simp [Matrix.conjTranspose_apply, Matrix.mul_apply, mul_comm]
  · have hVc : V *ᵥ c ≠ 0 := fun h0 ↦ hc (hω.1 (h0.trans (Matrix.mulVec_zero V).symm))
    have hquad : star c ⬝ᵥ ((Vᵀ * V) *ᵥ c) = ∑ i : Fin N, (V *ᵥ c) i ^ 2 := by
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
      simp [dotProduct, sq]
    rw [hquad]
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hVc
    exact Finset.sum_pos' (fun i _ ↦ sq_nonneg _)
      ⟨i₀, Finset.mem_univ i₀, sq_pos_of_ne_zero hi₀⟩

/-- **Global-Density Specialization**: when $\Omega = \mathbb{R}^d$ (`Set.univ`), every density
$\sigma : \mathbb{R}^d \to \mathbb{R}_{\ge 0\infty}$ (such as a multivariate Gaussian density)
yields almost sure nonsingularity of $V_m$. -/
theorem ae_isUnit_vandermondeLike_univ {d : ℕ} {Ω₀ : Type*} [MeasurableSpace Ω₀]
    {μ₀ : Measure Ω₀} [IsProbabilityMeasure μ₀]
    {f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ} (hf_meas : ∀ j : ℕ, Measurable (f j))
    {m : ℕ} (hm : 1 ≤ m) (hf : IsAEAnalyticIndependent Set.univ f m)
    {σ : EuclideanSpace ℝ (Fin d) → ℝ≥0∞}
    {X : ℕ → Ω₀ → EuclideanSpace ℝ (Fin d)} (hX_meas : ∀ i : ℕ, Measurable (X i))
    (hindep : iIndepFun X μ₀)
    (hlaw : ∀ i : ℕ, μ₀.map (X i) = volume.withDensity σ) :
    ∀ᵐ ω ∂μ₀,
      IsUnit (vandermondeLikeMatrix (fun j : Fin m ↦ f j.1) (fun i : Fin m ↦ X i.1 ω)) := by
  have hlaw' : ∀ i : ℕ, μ₀.map (X i) = volume.withDensity (Set.univ.indicator σ) := fun i ↦ by
    simpa using hlaw i
  filter_upwards [ae_isUnit_vandermondeLike isOpen_univ hf_meas hm hf hX_meas hindep hlaw']
    with ω hω
  exact hω.2

end Papers.arxiv_2303_14074
