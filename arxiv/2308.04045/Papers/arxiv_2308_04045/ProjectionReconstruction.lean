module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gary Froyland, Dimitrios Giannakis, Edoardo
   Luna, Joanna Slawinska, "Revealing trends and persistent cycles of non-autonomous systems
   with operator-theoretic techniques: Applications to past and present climate dynamics",
   arXiv:2308.04045 (v1), https://arxiv.org/abs/2308.04045. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.LinearAlgebra.Matrix.ToLin

import Mathlib.Basic.Complex.Basic
import Mathlib.Basic.Complex.BigOperators
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Biorthonormal Eigenfunction Projections and Observable Reconstruction

This module formalizes the finite-dimensional biorthonormal eigenfunction projection and
observable reconstruction framework from the Methods section ("Reconstruction of observables by
projection onto eigenfunctions") of Froyland, Giannakis, Luna, and Slawinska
(`arXiv:2308.04045v1`).

Given eigenvectors $v_j \in \mathbb{C}^N$ of an operator $A$ and corresponding eigenvectors
$v'_i \in \mathbb{C}^N$ of the adjoint operator $A^\dag$ (for real transfer/generator matrices $P$,
$A^\dag = P^\top$), we formalize:

1. **Conjugate inner product and adjoint biorthogonality**: `conjInner`,
   `conjInner_eq_zero_of_eigenvectors`, and conjugate closure for real matrices
   (`mulVec_ofReal_star_comp`, `conjTranspose_ofReal_mulVec_star_comp`,
   `eigenvector_conj_of_real`).
2. **Rank-$1$ projections**: `rankOneProj`, `rankOneProj_mul_rankOneProj`,
   `rankOneProj_mul_self`, `range_rankOneProj_mulVecLin`, and `ker_rankOneProj_mulVecLin`.
3. **Biorthonormal systems and rank-$r$ projections**: `IsBiorthonormal`, `rankRProj`, idempotency
   (`rankRProj_mul_self_of_isBiorthonormal`), exact range characterization
   (`range_rankRProj_eq_span_of_isBiorthonormal`, `finrank_range_rankRProj_eq_card`), invariance on
   the span (`rankRProj_mulVec_eq_self_of_mem_span`), and kernel characterization
   (`rankRProj_mulVec_eq_zero_of_orthogonal`, `rankRProj_mulVec_eq_zero_iff_of_isBiorthonormal`,
   `IsBiorthonormal.ker_rankOneProj_eq_span_erase_of_card_eq`).
4. **Vector-valued observable reconstruction and reality**: `reconstructObs`,
   `reconstructObs_rankRProj_apply`, `IsConjClosedPair`, and
   `reconstructObs_im_eq_zero_of_isConjClosedPair`, proving that projections onto families of real
   eigenvectors and complex-conjugate pairs yield real-valued reconstructed observables.
5. **Non-degenerate intended-domain witness**: a non-normal $3 \times 3$ real matrix family
   `witnessMatrix α` with eigenvalues $1, e^{\pm i\alpha}$ and a $3 \times 2$ real observable
   matrix `witnessObs`, verifying biorthonormality, idempotency, exact span and kernel, and reality.

## Main declarations

* `Papers.«arxiv-2308.04045».conjInner`,
  `Papers.«arxiv-2308.04045».conjInner_eq_zero_of_eigenvectors`,
  `Papers.«arxiv-2308.04045».eigenvector_conj_of_real`
* `Papers.«arxiv-2308.04045».rankOneProj`, `Papers.«arxiv-2308.04045».rankOneProj_mul_rankOneProj`,
  `Papers.«arxiv-2308.04045».rankOneProj_mul_self`,
  `Papers.«arxiv-2308.04045».range_rankOneProj_mulVecLin`,
  `Papers.«arxiv-2308.04045».mem_ker_rankOneProj_mulVecLin_iff`
* `Papers.«arxiv-2308.04045».IsBiorthonormal`, `Papers.«arxiv-2308.04045».rankRProj`,
  `Papers.«arxiv-2308.04045».rankRProj_mul_self_of_isBiorthonormal`,
  `Papers.«arxiv-2308.04045».range_rankRProj_eq_span_of_isBiorthonormal`,
  `Papers.«arxiv-2308.04045».rankRProj_mulVec_eq_self_of_mem_span`,
  `Papers.«arxiv-2308.04045».rankRProj_mulVec_eq_zero_iff_of_isBiorthonormal`
* `Papers.«arxiv-2308.04045».reconstructObs`,
  `Papers.«arxiv-2308.04045».reconstructObs_rankRProj_apply`,
  `Papers.«arxiv-2308.04045».IsConjClosedPair`,
  `Papers.«arxiv-2308.04045».reconstructObs_im_eq_zero_of_isConjClosedPair`
* `Papers.«arxiv-2308.04045».witnessMatrix`, `Papers.«arxiv-2308.04045».witness_isBiorthonormal`,
  `Papers.«arxiv-2308.04045».witness_osc_reconstructObs_im_eq_zero`

## Source correspondence

* `main.tex` (Methods, "Reconstruction of observables by
  projection onto eigenfunctions", lines 531–539):
  - Lines 533–534: `conjInner`, `conjInner_eq_zero_of_eigenvectors`, `eigenvector_conj_of_real`,
    `rankOneProj`, `rankOneProj_mul_self`, `range_rankOneProj_mulVecLin`,
    `IsBiorthonormal.ker_rankOneProj_eq_span_erase_of_card_eq`.
  - Lines 535–537: `rankRProj`, `reconstructObs`, `reconstructObs_rankRProj_apply`,
    `rankRProj_mul_self_of_isBiorthonormal`, `range_rankRProj_eq_span_of_isBiorthonormal`,
    `IsConjClosedPair`, `reconstructObs_im_eq_zero_of_isConjClosedPair`.
-/

public section

namespace Papers.arxiv_2308_04045

open Matrix

section ConjInner

variable {N : ℕ}

/-- Conjugate-linear-in-first-slot inner product $u^\dag v = \sum_{n=1}^N \overline{u_n} v_n$ on
$\mathbb{C}^N$. -/
def conjInner (u v : Fin N → ℂ) : ℂ :=
  ∑ n : Fin N, star (u n) * v n

theorem conjInner_def (u v : Fin N → ℂ) :
    conjInner u v = ∑ n : Fin N, star (u n) * v n := by
  rfl

theorem conjInner_eq_dotProduct (u v : Fin N → ℂ) :
    conjInner u v = star u ⬝ᵥ v := by
  rfl

@[simp]
theorem conjInner_zero_left (v : Fin N → ℂ) : conjInner 0 v = 0 := by
  simp [conjInner_def]

@[simp]
theorem conjInner_zero_right (u : Fin N → ℂ) : conjInner u 0 = 0 := by
  simp [conjInner_def]

@[simp]
theorem conjInner_add_left (u₁ u₂ v : Fin N → ℂ) :
    conjInner (u₁ + u₂) v = conjInner u₁ v + conjInner u₂ v := by
  simp [conjInner_def, add_mul, Finset.sum_add_distrib]

@[simp]
theorem conjInner_add_right (u v₁ v₂ : Fin N → ℂ) :
    conjInner u (v₁ + v₂) = conjInner u v₁ + conjInner u v₂ := by
  simp [conjInner_def, mul_add, Finset.sum_add_distrib]

@[simp]
theorem conjInner_neg_left (u v : Fin N → ℂ) :
    conjInner (-u) v = -conjInner u v := by
  simp [conjInner_def]

@[simp]
theorem conjInner_neg_right (u v : Fin N → ℂ) :
    conjInner u (-v) = -conjInner u v := by
  simp [conjInner_def]

@[simp]
theorem conjInner_smul_left (c : ℂ) (u v : Fin N → ℂ) :
    conjInner (c • u) v = star c * conjInner u v := by
  simp [conjInner_def, Finset.mul_sum, mul_assoc]

@[simp]
theorem conjInner_smul_right (c : ℂ) (u v : Fin N → ℂ) :
    conjInner u (c • v) = c * conjInner u v := by
  simp [conjInner_def, Finset.mul_sum, mul_left_comm]

/-- Additivity of `conjInner` over finite sums in the first argument. -/
theorem conjInner_sum_left {ι : Type*} (s : Finset ι) (u : ι → Fin N → ℂ)
    (v : Fin N → ℂ) :
    conjInner (∑ j ∈ s, u j) v = ∑ j ∈ s, conjInner (u j) v := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih => simp [ha, ih]

/-- Additivity of `conjInner` over finite sums in the second argument. -/
theorem conjInner_sum_right {ι : Type*} (s : Finset ι) (u : Fin N → ℂ)
    (v : ι → Fin N → ℂ) :
    conjInner u (∑ j ∈ s, v j) = ∑ j ∈ s, conjInner u (v j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih => simp [ha, ih]

/-- Conjugate symmetry of `conjInner`: `conjInner v u = star (conjInner u v)`. -/
theorem conjInner_symm (u v : Fin N → ℂ) :
    conjInner v u = star (conjInner u v) := by
  simp [conjInner_def, mul_comm]

/-- Entrywise complex conjugation conjugates `conjInner`. -/
theorem conjInner_star_comp (u v : Fin N → ℂ) :
    conjInner (star ∘ u) (star ∘ v) = star (conjInner u v) := by
  simp [conjInner_def]

/-- Biorthonormality `conjInner u v = 1` is preserved under entrywise complex conjugation. -/
theorem conjInner_star_comp_eq_one {u v : Fin N → ℂ} (h : conjInner u v = 1) :
    conjInner (star ∘ u) (star ∘ v) = 1 := by
  rw [conjInner_star_comp, h, star_one]

/-- Self inner product expressed as the sum of squared moduli. -/
theorem conjInner_self_eq_sum_normSq (v : Fin N → ℂ) :
    conjInner v v = ∑ n : Fin N, (Complex.normSq (v n) : ℂ) := by
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  simpa [Complex.star_def, mul_comm] using Complex.mul_conj (v n)

/-- Positive definiteness of `conjInner` for nonzero vectors. -/
theorem conjInner_self_ne_zero_of_ne_zero {v : Fin N → ℂ} (hv : v ≠ 0) :
    conjInner v v ≠ 0 := by
  obtain ⟨n₀, hn₀⟩ := Function.ne_iff.mp hv
  have hre : 0 < (conjInner v v).re := by
    rw [conjInner_self_eq_sum_normSq]
    simp only [Complex.re_sum, Complex.ofReal_re]
    refine Finset.sum_pos' (fun n _ ↦ Complex.normSq_nonneg (v n))
      ⟨n₀, Finset.mem_univ n₀, Complex.normSq_pos.mpr hn₀⟩
  intro hzero
  rw [hzero, Complex.zero_re] at hre
  exact lt_irrefl 0 hre

/-- Matrix-adjoint transfer identity `conjInner v' (A *ᵥ v) = conjInner (Aᴴ *ᵥ v') v`. -/
theorem conjInner_mulVec_right (A : Matrix (Fin N) (Fin N) ℂ) (v' v : Fin N → ℂ) :
    conjInner v' (A *ᵥ v) = conjInner (Aᴴ *ᵥ v') v := by
  rw [conjInner_eq_dotProduct, conjInner_eq_dotProduct]
  rw [Matrix.mulVec_conjTranspose, star_star, Matrix.dotProduct_mulVec]

/-- Adjoint eigenvector biorthogonality: if $A v = \mu v$ and $A^\dag v' = \overline{\nu} v'$
with $\mu \neq \nu$, then $v'^\dag v = 0$. -/
theorem conjInner_eq_zero_of_eigenvectors {A : Matrix (Fin N) (Fin N) ℂ}
    {v v' : Fin N → ℂ} {μ ν : ℂ} (hv : A *ᵥ v = μ • v)
    (hv' : Aᴴ *ᵥ v' = star ν • v') (hne : μ ≠ ν) :
    conjInner v' v = 0 := by
  have h1 : μ * conjInner v' v = conjInner v' (A *ᵥ v) := by
    rw [hv, conjInner_smul_right]
  have h2 : conjInner v' (A *ᵥ v) = ν * conjInner v' v := by
    rw [conjInner_mulVec_right, hv', conjInner_smul_left, star_star]
  have hmul : (μ - ν) * conjInner v' v = 0 := by
    calc (μ - ν) * conjInner v' v
        = μ * conjInner v' v - ν * conjInner v' v := sub_mul μ ν _
      _ = 0 := sub_eq_zero.mpr (h1.trans h2)
  exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hne)

private lemma conjTranspose_map_ofReal {M : ℕ} (P : Matrix (Fin N) (Fin M) ℝ) :
    (P.map Complex.ofReal)ᴴ = Pᵀ.map Complex.ofReal := by
  ext i j
  simp [Matrix.conjTranspose_apply]

/-- Biorthogonality specialized to real matrices `P` and transpose eigenvectors `Pᵀ`. -/
theorem conjInner_eq_zero_of_real_eigenvectors {P : Matrix (Fin N) (Fin N) ℝ}
    {v v' : Fin N → ℂ} {μ ν : ℂ}
    (hv : (P.map Complex.ofReal) *ᵥ v = μ • v)
    (hv' : (Pᵀ.map Complex.ofReal) *ᵥ v' = star ν • v') (hne : μ ≠ ν) :
    conjInner v' v = 0 :=
  conjInner_eq_zero_of_eigenvectors hv (by rwa [conjTranspose_map_ofReal]) hne

private theorem map_starRingEnd_ofReal_matrix {M : ℕ} (P : Matrix (Fin N) (Fin M) ℝ) :
    (P.map Complex.ofReal).map (starRingEnd ℂ) = P.map Complex.ofReal := by
  ext i j
  simp

/-- Complex conjugation closure for right eigenvectors of a real matrix $P$: if $P v = \mu v$,
then $P \overline{v} = \overline{\mu}\,\overline{v}$. -/
theorem mulVec_ofReal_star_comp {P : Matrix (Fin N) (Fin N) ℝ} {v : Fin N → ℂ} {μ : ℂ}
    (hv : (P.map Complex.ofReal) *ᵥ v = μ • v) :
    (P.map Complex.ofReal) *ᵥ (star ∘ v) = star μ • (star ∘ v) := by
  ext m
  have hm := congrArg (starRingEnd ℂ) (congrFun hv m)
  rw [RingHom.map_mulVec, map_starRingEnd_ofReal_matrix] at hm
  simpa [Complex.star_def, Function.comp_def] using hm

/-- Complex conjugation closure for adjoint eigenvectors of a real matrix $P$: if
$P^\dag v' = \overline{\mu} v'$, then $P^\dag \overline{v'} = \mu\,\overline{v'}$. -/
theorem conjTranspose_ofReal_mulVec_star_comp {P : Matrix (Fin N) (Fin N) ℝ}
    {v' : Fin N → ℂ} {μ : ℂ}
    (hv' : (P.map Complex.ofReal)ᴴ *ᵥ v' = star μ • v') :
    (P.map Complex.ofReal)ᴴ *ᵥ (star ∘ v') = μ • (star ∘ v') := by
  rw [conjTranspose_map_ofReal] at hv' ⊢
  simpa [star_star] using mulVec_ofReal_star_comp (P := Pᵀ) (v := v') (μ := star μ) hv'

/-- Combined conjugate-pair eigenvector closure for a real matrix $P \in \mathbb{R}^{N \times N}$:
if $v$ is a right eigenvector with eigenvalue $\mu$ and $v'$ is an adjoint eigenvector with
eigenvalue $\overline{\mu}$, then $\overline{v}$ and $\overline{v'}$ are right and adjoint
eigenvectors for $\overline{\mu}$ and $\mu$ respectively. -/
theorem eigenvector_conj_of_real {P : Matrix (Fin N) (Fin N) ℝ}
    {v v' : Fin N → ℂ} {μ : ℂ}
    (hv : (P.map Complex.ofReal) *ᵥ v = μ • v)
    (hv' : (P.map Complex.ofReal)ᴴ *ᵥ v' = star μ • v') :
    (P.map Complex.ofReal) *ᵥ (star ∘ v) = star μ • (star ∘ v) ∧
      (P.map Complex.ofReal)ᴴ *ᵥ (star ∘ v') = μ • (star ∘ v') :=
  ⟨mulVec_ofReal_star_comp hv, conjTranspose_ofReal_mulVec_star_comp hv'⟩

end ConjInner

section RankOneProj

variable {N : ℕ}

/-- The rank-1 projection matrix $\Pi = v v'^\dag \in \mathbb{C}^{N \times N}$ with entries
$\Pi_{mn} = v_m \overline{v'_n}$. -/
def rankOneProj (v v' : Fin N → ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  fun m n ↦ v m * star (v' n)

theorem rankOneProj_def (v v' : Fin N → ℂ) :
    rankOneProj v v' = fun m n ↦ v m * star (v' n) := by
  rfl

@[simp, grind =]
theorem rankOneProj_apply (v v' : Fin N → ℂ) (m n : Fin N) :
    rankOneProj v v' m n = v m * star (v' n) := by
  rfl

/-- Matrix identity `rankOneProj v v' = Matrix.vecMulVec v (star v')`. -/
theorem rankOneProj_eq_vecMulVec (v v' : Fin N → ℂ) :
    rankOneProj v v' = Matrix.vecMulVec v (star v') := by
  rfl

/-- Coordinate action of `rankOneProj v v'` on a vector `w`. -/
theorem rankOneProj_mulVec_apply (v v' w : Fin N → ℂ) (m : Fin N) :
    ((rankOneProj v v') *ᵥ w) m = v m * conjInner v' w := by
  simp [Matrix.mulVec, dotProduct, rankOneProj_apply, conjInner_def, Finset.mul_sum, mul_assoc]

/-- Vector action of `rankOneProj v v'` on `w`: `(v v'ᴴ) w = (v'ᴴ w) • v`. -/
theorem rankOneProj_mulVec (v v' w : Fin N → ℂ) :
    (rankOneProj v v') *ᵥ w = (conjInner v' w) • v := by
  ext m
  rw [rankOneProj_mulVec_apply, Pi.smul_apply, smul_eq_mul, mul_comm]

/-- Multiplication law `(u u'ᴴ)(v v'ᴴ) = (u'ᴴ v) • (u v'ᴴ)` for rank-1 matrices. -/
theorem rankOneProj_mul_rankOneProj (u u' v v' : Fin N → ℂ) :
    (rankOneProj u u') * (rankOneProj v v') = (conjInner u' v) • rankOneProj u v' := by
  ext m n
  simp only [Matrix.mul_apply, rankOneProj_apply, Matrix.smul_apply, smul_eq_mul, conjInner_def]
  calc ∑ k : Fin N, u m * star (u' k) * (v k * star (v' n))
      = ∑ k : Fin N, u m * star (v' n) * (star (u' k) * v k) := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          ring
    _ = (u m * star (v' n)) * ∑ k : Fin N, star (u' k) * v k := by
          rw [← Finset.mul_sum]
    _ = (∑ k : Fin N, star (u' k) * v k) * (u m * star (v' n)) := mul_comm _ _

/-- Idempotency of `rankOneProj v v'` when `v'ᴴ v = 1`. -/
theorem rankOneProj_mul_self {v v' : Fin N → ℂ} (h : conjInner v' v = 1) :
    (rankOneProj v v') * (rankOneProj v v') = rankOneProj v v' := by
  rw [rankOneProj_mul_rankOneProj, h, one_smul]

/-- Orthogonality of rank-1 projectors when `u'ᴴ v = 0`. -/
theorem rankOneProj_mul_eq_zero {u u' v v' : Fin N → ℂ} (h : conjInner u' v = 0) :
    (rankOneProj u u') * (rankOneProj v v') = 0 := by
  rw [rankOneProj_mul_rankOneProj, h, zero_smul]

/-- Range of `rankOneProj v v'` equals `span {v}` whenever `v' ≠ 0`. -/
theorem range_rankOneProj_mulVecLin {v v' : Fin N → ℂ} (hv' : v' ≠ 0) :
    LinearMap.range (rankOneProj v v').mulVecLin = Submodule.span ℂ {v} := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨w, rfl⟩
    rw [Matrix.mulVecLin_apply, rankOneProj_mulVec]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton v))
  · rw [Submodule.span_le, Set.singleton_subset_iff]
    refine ⟨(conjInner v' v')⁻¹ • v', ?_⟩
    rw [Matrix.mulVecLin_apply, rankOneProj_mulVec, conjInner_smul_right,
      inv_mul_cancel₀ (conjInner_self_ne_zero_of_ne_zero hv'), one_smul]

/-- Range of `rankOneProj v v'` equals `span {v}` under normalization `v'ᴴ v = 1`. -/
theorem range_rankOneProj_mulVecLin_of_conjInner_eq_one {v v' : Fin N → ℂ}
    (h : conjInner v' v = 1) :
    LinearMap.range (rankOneProj v v').mulVecLin = Submodule.span ℂ {v} := by
  have hv' : v' ≠ 0 := by
    intro h0
    rw [h0, conjInner_zero_left] at h
    exact zero_ne_one h
  exact range_rankOneProj_mulVecLin hv'

/-- Membership in the kernel of `rankOneProj v v'` characterizes orthogonality to `v'` when
`v ≠ 0`. -/
theorem mem_ker_rankOneProj_mulVecLin_iff {v v' w : Fin N → ℂ} (hv : v ≠ 0) :
    w ∈ LinearMap.ker (rankOneProj v v').mulVecLin ↔ conjInner v' w = 0 := by
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, rankOneProj_mulVec, smul_eq_zero]
  exact or_iff_left hv

/-- Set-level kernel of `rankOneProj v v'` when `v ≠ 0`: `{w | conjInner v' w = 0}`. -/
theorem ker_rankOneProj_mulVecLin {v v' : Fin N → ℂ} (hv : v ≠ 0) :
    (LinearMap.ker (rankOneProj v v').mulVecLin : Set (Fin N → ℂ)) =
      {w : Fin N → ℂ | conjInner v' w = 0} := by
  ext w
  exact mem_ker_rankOneProj_mulVecLin_iff hv

end RankOneProj

section RankRProj

variable {N : ℕ}

/-- A finite family `(v, v')` indexed by `s : Finset ι` is biorthonormal if
$v'_i{}^\dag v_j = \delta_{ij}$ for all $i, j \in s$. -/
def IsBiorthonormal {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (v v' : ι → Fin N → ℂ) : Prop :=
  ∀ i ∈ s, ∀ j ∈ s, conjInner (v' i) (v j) = if i = j then 1 else 0

theorem isBiorthonormal_def {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (v v' : ι → Fin N → ℂ) :
    IsBiorthonormal s v v' ↔
      ∀ i ∈ s, ∀ j ∈ s, conjInner (v' i) (v j) = if i = j then 1 else 0 := by
  rfl

theorem isBiorthonormal_iff {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (v v' : ι → Fin N → ℂ) :
    IsBiorthonormal s v v' ↔
      (∀ i ∈ s, conjInner (v' i) (v i) = 1) ∧
        (∀ i ∈ s, ∀ j ∈ s, i ≠ j → conjInner (v' i) (v j) = 0) := by
  constructor
  · intro h
    refine ⟨fun i hi ↦ ?_, fun i hi j hj hij ↦ ?_⟩
    · simpa using h i hi i hi
    · simpa [hij] using h i hi j hj
  · rintro ⟨hdiag, hoff⟩ i hi j hj
    split_ifs with hij
    · subst hij
      exact hdiag i hi
    · exact hoff i hi j hj hij

/-- Restriction of biorthonormality to a subset `t ⊆ s`. -/
theorem IsBiorthonormal.subset {ι : Type*} [DecidableEq ι] {s t : Finset ι}
    {v v' : ι → Fin N → ℂ} (hts : t ⊆ s) (hs : IsBiorthonormal s v v') :
    IsBiorthonormal t v v' :=
  fun i hi j hj ↦ hs i (hts hi) j (hts hj)

/-- Diagonal normalization `v'_iᴴ v_i = 1` for a biorthonormal family. -/
theorem IsBiorthonormal.diag_eq_one {ι : Type*} [DecidableEq ι] {s : Finset ι}
    {v v' : ι → Fin N → ℂ} (hs : IsBiorthonormal s v v') {i : ι} (hi : i ∈ s) :
    conjInner (v' i) (v i) = 1 := by
  simpa using hs i hi i hi

/-- Off-diagonal orthogonality `v'_iᴴ v_j = 0` for `i ≠ j` in a biorthonormal family. -/
theorem IsBiorthonormal.offDiag_eq_zero {ι : Type*} [DecidableEq ι] {s : Finset ι}
    {v v' : ι → Fin N → ℂ} (hs : IsBiorthonormal s v v') {i j : ι}
    (hi : i ∈ s) (hj : j ∈ s) (hij : i ≠ j) :
    conjInner (v' i) (v j) = 0 := by
  simpa [hij] using hs i hi j hj

/-- Every right vector `v i` (`i ∈ s`) in a biorthonormal family is nonzero. -/
theorem IsBiorthonormal.ne_zero_left {ι : Type*} [DecidableEq ι] {s : Finset ι}
    {v v' : ι → Fin N → ℂ} (hs : IsBiorthonormal s v v') {i : ι} (hi : i ∈ s) :
    v i ≠ 0 := by
  intro h0
  have h1 := hs.diag_eq_one hi
  rw [h0, conjInner_zero_right] at h1
  exact zero_ne_one h1

/-- Every adjoint vector `v' i` (`i ∈ s`) in a biorthonormal family is nonzero. -/
theorem IsBiorthonormal.ne_zero_right {ι : Type*} [DecidableEq ι] {s : Finset ι}
    {v v' : ι → Fin N → ℂ} (hs : IsBiorthonormal s v v') {i : ι} (hi : i ∈ s) :
    v' i ≠ 0 := by
  intro h0
  have h1 := hs.diag_eq_one hi
  rw [h0, conjInner_zero_left] at h1
  exact zero_ne_one h1

/-- Biorthonormality implies injectivity of `v` on `s`. -/
theorem IsBiorthonormal.injOn {ι : Type*} [DecidableEq ι] {s : Finset ι}
    {v v' : ι → Fin N → ℂ} (hs : IsBiorthonormal s v v') :
    Set.InjOn v (s : Set ι) := by
  intro i hi j hj hv
  by_contra hij
  have h0 := hs.offDiag_eq_zero hi hj hij
  rw [← hv, hs.diag_eq_one hi] at h0
  exact one_ne_zero h0

/-- A biorthonormal family `{v_j : j ∈ s}` is linearly independent over `ℂ`. -/
theorem IsBiorthonormal.linearIndependent {ι : Type*} [DecidableEq ι] {s : Finset ι}
    {v v' : ι → Fin N → ℂ} (hs : IsBiorthonormal s v v') :
    LinearIndependent ℂ (fun j : s ↦ v j.1) := by
  refine Fintype.linearIndependent_iff.mpr fun c hc i ↦ ?_
  have h0 := congrArg (conjInner (v' i.1)) hc
  rw [conjInner_zero_right, conjInner_sum_right] at h0
  have hsum : (∑ j : s, conjInner (v' i.1) (c j • v j.1)) = c i := by
    calc ∑ j : s, conjInner (v' i.1) (c j • v j.1)
        = ∑ j : s, c j * conjInner (v' i.1) (v j.1) := by
            refine Finset.sum_congr rfl fun j _ ↦ conjInner_smul_right _ _ _
      _ = ∑ j : s, c j * (if i = j then 1 else 0) := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            have hij := hs i.1 i.2 j.1 j.2
            by_cases h : i = j
            · subst h
              simp only [↓reduceIte] at hij ⊢
              rw [hij]
            · have hne : i.1 ≠ j.1 := fun h1 ↦ h (Subtype.ext h1)
              simp only [h, hne, ↓reduceIte] at hij ⊢
              rw [hij]
      _ = c i := by simp
  exact hsum.symm.trans h0

/-- A biorthonormal family of cardinality `N` spans `ℂ^N`. -/
theorem IsBiorthonormal.span_eq_top_of_card_eq {ι : Type*} [DecidableEq ι] {s : Finset ι}
    {v v' : ι → Fin N → ℂ} (hs : IsBiorthonormal s v v') (hcard : s.card = N) :
    Submodule.span ℂ (v '' (s : Set ι)) = ⊤ := by
  have hli := hs.linearIndependent
  have hfin : Fintype.card s = Module.finrank ℂ (Fin N → ℂ) := by
    rw [Fintype.card_coe, hcard, Module.finrank_fin_fun]
  have htop : Submodule.span ℂ (Set.range fun j : s ↦ v j.1) = ⊤ :=
    hli.span_eq_top_of_card_eq_finrank' hfin
  have himg : Set.range (fun j : s ↦ v j.1) = v '' (s : Set ι) := by
    ext x
    simp
  rwa [himg] at htop

/-- The rank-$r$ projection matrix $\Pi = \sum_{j \in s} v_j v'_j{}^\dag$ onto the span of
$\{v_j : j \in s\}$. -/
def rankRProj {ι : Type*} (s : Finset ι) (v v' : ι → Fin N → ℂ) :
    Matrix (Fin N) (Fin N) ℂ :=
  ∑ j ∈ s, rankOneProj (v j) (v' j)

theorem rankRProj_def {ι : Type*} (s : Finset ι) (v v' : ι → Fin N → ℂ) :
    rankRProj s v v' = ∑ j ∈ s, rankOneProj (v j) (v' j) := by
  rfl

@[simp, grind =]
theorem rankRProj_apply {ι : Type*} (s : Finset ι) (v v' : ι → Fin N → ℂ)
    (m n : Fin N) :
    rankRProj s v v' m n = ∑ j ∈ s, v j m * star (v' j n) := by
  simp only [rankRProj_def, Matrix.sum_apply, rankOneProj_apply]

/-- Vector action of `rankRProj s v v'` on `w` as a linear combination of `{v j : j ∈ s}`. -/
theorem rankRProj_mulVec {ι : Type*} (s : Finset ι) (v v' : ι → Fin N → ℂ)
    (w : Fin N → ℂ) :
    (rankRProj s v v') *ᵥ w = ∑ j ∈ s, (conjInner (v' j) w) • v j := by
  ext m
  simp only [Matrix.mulVec, dotProduct, rankRProj_apply, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, conjInner_def, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun n _ ↦ ?_
  ring

/-- Coordinate evaluation of `(rankRProj s v v') *ᵥ w` at index `m`. -/
theorem rankRProj_mulVec_apply {ι : Type*} (s : Finset ι) (v v' : ι → Fin N → ℂ)
    (w : Fin N → ℂ) (m : Fin N) :
    ((rankRProj s v v') *ᵥ w) m = ∑ j ∈ s, v j m * conjInner (v' j) w := by
  rw [rankRProj_mulVec, Finset.sum_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp [mul_comm]

/-- Idempotency of `rankRProj s v v'` for any biorthonormal family `(v, v')` on `s`. -/
theorem rankRProj_mul_self_of_isBiorthonormal {ι : Type*} [DecidableEq ι]
    {s : Finset ι} {v v' : ι → Fin N → ℂ} (hs : IsBiorthonormal s v v') :
    (rankRProj s v v') * (rankRProj s v v') = rankRProj s v v' := by
  simp only [rankRProj_def, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [Finset.mul_sum]
  calc ∑ j ∈ s, rankOneProj (v i) (v' i) * rankOneProj (v j) (v' j)
      = ∑ j ∈ s, (conjInner (v' i) (v j)) • rankOneProj (v i) (v' j) := by
          refine Finset.sum_congr rfl fun j _ ↦ rankOneProj_mul_rankOneProj _ _ _ _
    _ = ∑ j ∈ s, (if i = j then (1 : ℂ) else 0) • rankOneProj (v i) (v' j) := by
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          rw [hs i hi j hj]
    _ = rankOneProj (v i) (v' i) := by
          simp [ite_smul, hi]

/-- Every projected vector `(rankRProj s v v') *ᵥ y` lies in `span {v j : j ∈ s}`. -/
theorem rankRProj_mulVec_mem_span {ι : Type*} (s : Finset ι) (v v' : ι → Fin N → ℂ)
    (y : Fin N → ℂ) :
    (rankRProj s v v') *ᵥ y ∈ Submodule.span ℂ (v '' (s : Set ι)) := by
  rw [rankRProj_mulVec]
  refine Submodule.sum_mem _ fun j hj ↦ ?_
  exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_image_of_mem v hj))

/-- `rankRProj s v v'` fixes every selected eigenvector `v i` (`i ∈ s`) under biorthonormality. -/
theorem rankRProj_mulVec_eq_self_of_mem_basis {ι : Type*} [DecidableEq ι]
    {s : Finset ι} {v v' : ι → Fin N → ℂ} (hs : IsBiorthonormal s v v')
    {i : ι} (hi : i ∈ s) :
    (rankRProj s v v') *ᵥ (v i) = v i := by
  rw [rankRProj_mulVec]
  calc ∑ j ∈ s, (conjInner (v' j) (v i)) • v j
      = ∑ j ∈ s, (if j = i then (1 : ℂ) else 0) • v j := by
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          rw [hs j hj i hi]
    _ = v i := by simp [ite_smul, Finset.sum_ite_eq', hi]

/-- `rankRProj s v v'` acts as the identity on `span {v j : j ∈ s}` under biorthonormality. -/
theorem rankRProj_mulVec_eq_self_of_mem_span {ι : Type*} [DecidableEq ι]
    {s : Finset ι} {v v' : ι → Fin N → ℂ} (hs : IsBiorthonormal s v v')
    {y : Fin N → ℂ} (hy : y ∈ Submodule.span ℂ (v '' (s : Set ι))) :
    (rankRProj s v v') *ᵥ y = y := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hy
  · rintro _ ⟨i, hi, rfl⟩
    exact rankRProj_mulVec_eq_self_of_mem_basis hs hi
  · exact Matrix.mulVec_zero _
  · intro x y _ _ hx hy
    rw [Matrix.mulVec_add, hx, hy]
  · intro c x _ hx
    rw [Matrix.mulVec_smul, hx]

/-- The range of `rankRProj s v v'` equals `span {v j : j ∈ s}` under biorthonormality. -/
theorem range_rankRProj_eq_span_of_isBiorthonormal {ι : Type*} [DecidableEq ι]
    {s : Finset ι} {v v' : ι → Fin N → ℂ} (hs : IsBiorthonormal s v v') :
    LinearMap.range (rankRProj s v v').mulVecLin = Submodule.span ℂ (v '' (s : Set ι)) := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨y, rfl⟩
    rw [Matrix.mulVecLin_apply]
    exact rankRProj_mulVec_mem_span s v v' y
  · intro y hy
    exact ⟨y, by rw [Matrix.mulVecLin_apply]; exact rankRProj_mulVec_eq_self_of_mem_span hs hy⟩

/-- The complex dimension of the range of `rankRProj s v v'` equals `s.card` under
biorthonormality. -/
theorem finrank_range_rankRProj_eq_card {ι : Type*} [DecidableEq ι]
    {s : Finset ι} {v v' : ι → Fin N → ℂ} (hs : IsBiorthonormal s v v') :
    Module.finrank ℂ (LinearMap.range (rankRProj s v v').mulVecLin) = s.card := by
  rw [range_rankRProj_eq_span_of_isBiorthonormal hs]
  have himg : v '' (s : Set ι) = Set.range (fun j : s ↦ v j.1) := by
    ext x
    simp
  rw [himg, finrank_span_eq_card hs.linearIndependent, Fintype.card_coe]

/-- Any vector orthogonal to all `v' j` (`j ∈ s`) is annihilated by `rankRProj s v v'`. -/
theorem rankRProj_mulVec_eq_zero_of_orthogonal {ι : Type*} (s : Finset ι)
    (v v' : ι → Fin N → ℂ) {w : Fin N → ℂ} (hw : ∀ j ∈ s, conjInner (v' j) w = 0) :
    (rankRProj s v v') *ᵥ w = 0 := by
  rw [rankRProj_mulVec]
  refine Finset.sum_eq_zero fun j hj ↦ ?_
  rw [hw j hj, zero_smul]

/-- Under linear independence of `{v j : j ∈ s}`, `(rankRProj s v v') *ᵥ w = 0` iff `w` is
orthogonal to every `v' j` (`j ∈ s`). -/
theorem rankRProj_mulVec_eq_zero_iff_of_linearIndependent {ι : Type*} (s : Finset ι)
    {v v' : ι → Fin N → ℂ} (hli : LinearIndependent ℂ (fun j : s ↦ v j.1))
    (w : Fin N → ℂ) :
    (rankRProj s v v') *ᵥ w = 0 ↔ ∀ j ∈ s, conjInner (v' j) w = 0 := by
  constructor
  · intro hw j hj
    rw [rankRProj_mulVec] at hw
    have hsum : (∑ k : s, conjInner (v' k.1) w • v k.1) = 0 := by
      rw [Finset.sum_coe_sort s (fun j ↦ conjInner (v' j) w • v j)]
      exact hw
    exact Fintype.linearIndependent_iff.mp hli (fun k : s ↦ conjInner (v' k.1) w) hsum ⟨j, hj⟩
  · exact rankRProj_mulVec_eq_zero_of_orthogonal s v v'

/-- Under biorthonormality on `s`, `(rankRProj s v v') *ᵥ w = 0` iff `conjInner (v' j) w = 0` for
all `j ∈ s`. -/
theorem rankRProj_mulVec_eq_zero_iff_of_isBiorthonormal {ι : Type*} [DecidableEq ι]
    {s : Finset ι} {v v' : ι → Fin N → ℂ} (hs : IsBiorthonormal s v v') (w : Fin N → ℂ) :
    (rankRProj s v v') *ᵥ w = 0 ↔ ∀ j ∈ s, conjInner (v' j) w = 0 :=
  rankRProj_mulVec_eq_zero_iff_of_linearIndependent s hs.linearIndependent w

/-- Kernel membership characterization for `rankRProj s v v'` under biorthonormality. -/
theorem mem_ker_rankRProj_iff_of_isBiorthonormal {ι : Type*} [DecidableEq ι]
    {s : Finset ι} {v v' : ι → Fin N → ℂ} (hs : IsBiorthonormal s v v') (w : Fin N → ℂ) :
    w ∈ LinearMap.ker (rankRProj s v v').mulVecLin ↔ ∀ j ∈ s, conjInner (v' j) w = 0 := by
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
  exact rankRProj_mulVec_eq_zero_iff_of_isBiorthonormal hs w

/-- Under biorthonormality, `span {v j : j ∈ s \ {i}}` lies in the kernel of
`rankOneProj (v i) (v' i)`. -/
theorem IsBiorthonormal.span_erase_le_ker_rankOneProj {ι : Type*} [DecidableEq ι]
    {s : Finset ι} {v v' : ι → Fin N → ℂ} (hs : IsBiorthonormal s v v')
    {i : ι} (hi : i ∈ s) :
    Submodule.span ℂ (v '' ((s.erase i : Finset ι) : Set ι)) ≤
      LinearMap.ker (rankOneProj (v i) (v' i)).mulVecLin := by
  rw [Submodule.span_le]
  rintro _ ⟨j, hj, rfl⟩
  have hj' := Finset.mem_erase.mp hj
  rw [SetLike.mem_coe, mem_ker_rankOneProj_mulVecLin_iff (hs.ne_zero_left hi)]
  exact hs.offDiag_eq_zero hi hj'.2 hj'.1.symm

/-- For a spanning biorthonormal family, the kernel of `rankOneProj (v i) (v' i)` is the span of
`{v j : j ∈ s \ {i}}`. -/
theorem IsBiorthonormal.ker_rankOneProj_eq_span_erase_of_span_eq_top {ι : Type*}
    [DecidableEq ι] {s : Finset ι} {v v' : ι → Fin N → ℂ}
    (hs : IsBiorthonormal s v v') (hspan : Submodule.span ℂ (v '' (s : Set ι)) = ⊤)
    {i : ι} (hi : i ∈ s) :
    LinearMap.ker (rankOneProj (v i) (v' i)).mulVecLin =
      Submodule.span ℂ (v '' ((s.erase i : Finset ι) : Set ι)) := by
  refine le_antisymm ?_ ?_
  · intro w hw
    have hw_span : w ∈ Submodule.span ℂ (v '' (s : Set ι)) := by
      rw [hspan]
      exact Submodule.mem_top
    have hw_eq : (rankRProj s v v') *ᵥ w = w :=
      rankRProj_mulVec_eq_self_of_mem_span hs hw_span
    have hcoeff : conjInner (v' i) w = 0 :=
      (mem_ker_rankOneProj_mulVecLin_iff (hs.ne_zero_left hi)).mp hw
    rw [← hw_eq, rankRProj_mulVec, ← Finset.add_sum_erase s _ hi, hcoeff, zero_smul, zero_add]
    refine Submodule.sum_mem _ fun j hj ↦ ?_
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_image_of_mem v hj))
  · rw [Submodule.span_le]
    rintro _ ⟨j, hj, rfl⟩
    have hj' := Finset.mem_erase.mp hj
    rw [SetLike.mem_coe, mem_ker_rankOneProj_mulVecLin_iff (hs.ne_zero_left hi)]
    exact hs.offDiag_eq_zero hi hj'.2 hj'.1.symm

/-- For a full biorthonormal eigenbasis (`s.card = N`), the nullspace of the rank-1 projector
$\Pi_i = v_i v'_i{}^\dag$ equals $\mathrm{span}\{v_j\}_{j \neq i}$. -/
theorem IsBiorthonormal.ker_rankOneProj_eq_span_erase_of_card_eq {ι : Type*}
    [DecidableEq ι] {s : Finset ι} {v v' : ι → Fin N → ℂ}
    (hs : IsBiorthonormal s v v') (hcard : s.card = N) {i : ι} (hi : i ∈ s) :
    LinearMap.ker (rankOneProj (v i) (v' i)).mulVecLin =
      Submodule.span ℂ (v '' ((s.erase i : Finset ι) : Set ι)) :=
  hs.ker_rankOneProj_eq_span_erase_of_span_eq_top (hs.span_eq_top_of_card_eq hcard) hi

end RankRProj

section ObservableReconstruction

/-- Vector-valued observable reconstruction $P(Y) = P Y \in \mathbb{C}^{N \times d}$ for
$Y \in \mathbb{R}^{N \times d}$, acting componentwise across columns of $Y$. -/
def reconstructObs {N d : ℕ} (P : Matrix (Fin N) (Fin N) ℂ)
    (Y : Matrix (Fin N) (Fin d) ℝ) : Matrix (Fin N) (Fin d) ℂ :=
  P * (Y.map Complex.ofReal)

theorem reconstructObs_def {N d : ℕ} (P : Matrix (Fin N) (Fin N) ℂ)
    (Y : Matrix (Fin N) (Fin d) ℝ) :
    reconstructObs P Y = P * (Y.map Complex.ofReal) := by
  rfl

@[simp, grind =]
theorem reconstructObs_apply {N d : ℕ} (P : Matrix (Fin N) (Fin N) ℂ)
    (Y : Matrix (Fin N) (Fin d) ℝ) (m : Fin N) (k : Fin d) :
    reconstructObs P Y m k = ∑ n : Fin N, P m n * (Y n k : ℂ) := by
  rfl

/-- Columnwise action of `reconstructObs P Y`: each spatial component `k` is projected by `P`. -/
theorem reconstructObs_col {N d : ℕ} (P : Matrix (Fin N) (Fin N) ℂ)
    (Y : Matrix (Fin N) (Fin d) ℝ) (k : Fin d) :
    (reconstructObs P Y).col k = P *ᵥ (Complex.ofReal ∘ Y.col k) := by
  ext m
  simp [Matrix.mulVec, dotProduct, reconstructObs_apply]

/-- Rank-1 observable reconstruction formula
$(\Pi_i(Y))_{m,k} = v_{i,m} \sum_{n=1}^N \overline{v'_{i,n}} Y_{n,k}$. -/
theorem reconstructObs_rankOneProj_apply {N d : ℕ} (v v' : Fin N → ℂ)
    (Y : Matrix (Fin N) (Fin d) ℝ) (m : Fin N) (k : Fin d) :
    reconstructObs (rankOneProj v v') Y m k =
      v m * ∑ n : Fin N, star (v' n) * (Y n k : ℂ) := by
  simp [reconstructObs_apply, Finset.mul_sum, mul_assoc]

/-- Decomposition of rank-$r$ reconstruction as the sum of rank-$1$ reconstructions:
$\Pi(Y) = \sum_{j \in s} \Pi_j(Y)$. -/
theorem reconstructObs_rankRProj_eq_sum {ι : Type*} {N d : ℕ} (s : Finset ι)
    (v v' : ι → Fin N → ℂ) (Y : Matrix (Fin N) (Fin d) ℝ) :
    reconstructObs (rankRProj s v v') Y =
      ∑ j ∈ s, reconstructObs (rankOneProj (v j) (v' j)) Y := by
  ext m k
  simp only [Matrix.sum_apply, reconstructObs_apply, rankRProj_apply, rankOneProj_apply,
    Finset.sum_mul]
  exact Finset.sum_comm

/-- Explicit coordinate formula for rank-$r$ observable reconstruction:
$(\Pi(Y))_{m,k} = \sum_{j \in s} v_{j,m} \sum_{n=1}^N \overline{v'_{j,n}} Y_{n,k}$. -/
theorem reconstructObs_rankRProj_apply {ι : Type*} {N d : ℕ} (s : Finset ι)
    (v v' : ι → Fin N → ℂ) (Y : Matrix (Fin N) (Fin d) ℝ) (m : Fin N) (k : Fin d) :
    reconstructObs (rankRProj s v v') Y m k =
      ∑ j ∈ s, v j m * ∑ n : Fin N, star (v' j n) * (Y n k : ℂ) := by
  simp only [reconstructObs_apply, rankRProj_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun n _ ↦ ?_
  ring

/-- Idempotency of rank-$r$ observable reconstruction under biorthonormality. -/
theorem rankRProj_mul_reconstructObs_of_isBiorthonormal {ι : Type*} [DecidableEq ι]
    {N d : ℕ} {s : Finset ι} {v v' : ι → Fin N → ℂ} (hs : IsBiorthonormal s v v')
    (Y : Matrix (Fin N) (Fin d) ℝ) :
    (rankRProj s v v') * reconstructObs (rankRProj s v v') Y =
      reconstructObs (rankRProj s v v') Y := by
  rw [reconstructObs_def, ← Matrix.mul_assoc, rankRProj_mul_self_of_isBiorthonormal hs]

/-- A finite eigenvector/adjoint-eigenvector family `(v, v')` indexed by `s` is closed under
complex conjugation if there exists an involution `σ : Equiv.Perm ι` preserving `s` such that
$v_{\sigma(j)} = \overline{v_j}$ and $v'_{\sigma(j)} = \overline{v'_j}$ for all $j \in s$.
Fixed points $\sigma(j) = j$ represent real modes, and $2$-cycles represent complex-conjugate
pairs. -/
def IsConjClosedPair {ι : Type*} {N : ℕ} (s : Finset ι)
    (v v' : ι → Fin N → ℂ) : Prop :=
  ∃ σ : Equiv.Perm ι,
    (∀ j ∈ s, σ j ∈ s) ∧
      (∀ j ∈ s, σ (σ j) = j) ∧
      (∀ j ∈ s, v (σ j) = star ∘ v j ∧ v' (σ j) = star ∘ v' j)

theorem isConjClosedPair_def {ι : Type*} {N : ℕ} (s : Finset ι)
    (v v' : ι → Fin N → ℂ) :
    IsConjClosedPair s v v' ↔
      ∃ σ : Equiv.Perm ι,
        (∀ j ∈ s, σ j ∈ s) ∧
          (∀ j ∈ s, σ (σ j) = j) ∧
          (∀ j ∈ s, v (σ j) = star ∘ v j ∧ v' (σ j) = star ∘ v' j) := by
  rfl

/-- Entrywise conjugation invariance of `rankRProj s v v'` for any conjugate-closed family. -/
theorem rankRProj_conj_eq_of_isConjClosedPair {ι : Type*} {N : ℕ} {s : Finset ι}
    {v v' : ι → Fin N → ℂ} (hclosed : IsConjClosedPair s v v') :
    (rankRProj s v v').map star = rankRProj s v v' := by
  obtain ⟨σ, hmem, hinv, hconj⟩ := hclosed
  ext m n
  simp only [Matrix.map_apply, rankRProj_apply, star_sum, star_mul, star_star]
  symm
  refine Finset.sum_bij (fun j _ ↦ σ j) hmem ?_ ?_ ?_
  · intro a _ b _ hab
    exact σ.injective hab
  · intro b hb
    exact ⟨σ b, hmem b hb, hinv b hb⟩
  · intro j hj
    obtain ⟨hvj, hv'j⟩ := hconj j hj
    have hvm : v (σ j) m = star (v j m) := congrFun hvj m
    have hv'n : v' (σ j) n = star (v' j n) := congrFun hv'j n
    rw [hvm, hv'n, star_star, mul_comm]

/-- Every entry of `rankRProj s v v'` is real when `(v, v')` is conjugate-closed on `s`. -/
theorem rankRProj_im_eq_zero_of_isConjClosedPair {ι : Type*} {N : ℕ} {s : Finset ι}
    {v v' : ι → Fin N → ℂ} (hclosed : IsConjClosedPair s v v') (m n : Fin N) :
    (rankRProj s v v' m n).im = 0 := by
  have hconj : star (rankRProj s v v' m n) = rankRProj s v v' m n := by
    have hm := congrFun (congrFun (rankRProj_conj_eq_of_isConjClosedPair hclosed) m) n
    simpa [Matrix.map_apply] using hm
  exact Complex.conj_eq_iff_im.mp (by simpa [Complex.star_def] using hconj)

/-- Reality theorem: if a finite collection of eigenvectors and adjoint eigenvectors consists of
real modes and/or complex-conjugate pairs (`IsConjClosedPair s v v'`), then the reconstructed
vector-valued observable `reconstructObs (rankRProj s v v') Y` is purely real-valued. -/
theorem reconstructObs_im_eq_zero_of_isConjClosedPair {ι : Type*} {N d : ℕ}
    {s : Finset ι} {v v' : ι → Fin N → ℂ} (hclosed : IsConjClosedPair s v v')
    (Y : Matrix (Fin N) (Fin d) ℝ) (m : Fin N) (k : Fin d) :
    (reconstructObs (rankRProj s v v') Y m k).im = 0 := by
  rw [reconstructObs_apply]
  simp only [Complex.im_sum]
  refine Finset.sum_eq_zero fun n _ ↦ ?_
  rw [Complex.mul_im, rankRProj_im_eq_zero_of_isConjClosedPair hclosed m n,
    Complex.ofReal_im, mul_zero, zero_mul, add_zero]

/-- Matrix-level reality identity: `reconstructObs (rankRProj s v v') Y` equals the complex coercion
of its real part when `(v, v')` is conjugate-closed on `s`. -/
theorem reconstructObs_eq_ofReal_re_of_isConjClosedPair {ι : Type*} {N d : ℕ}
    {s : Finset ι} {v v' : ι → Fin N → ℂ} (hclosed : IsConjClosedPair s v v')
    (Y : Matrix (Fin N) (Fin d) ℝ) :
    reconstructObs (rankRProj s v v') Y =
      ((reconstructObs (rankRProj s v v') Y).map Complex.re).map Complex.ofReal := by
  ext m k
  simp only [Matrix.map_apply]
  exact Complex.ext rfl (reconstructObs_im_eq_zero_of_isConjClosedPair hclosed Y m k)

end ObservableReconstruction

section IntendedDomainWitness

/-- A non-normal $3 \times 3$ real matrix with eigenvalues $1$ and $e^{\pm i\alpha}$, obtained by
conjugating a block rotation matrix by an upper-triangular shear. -/
noncomputable def witnessMatrix (α : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 1
    | 0, 1 => Real.cos α - 1
    | 0, 2 => -Real.sin α
    | 1, 0 => 0
    | 1, 1 => Real.cos α
    | 1, 2 => -Real.sin α
    | 2, 0 => 0
    | 2, 1 => Real.sin α
    | 2, 2 => Real.cos α

/-- Eigenvalues $(1, e^{i\alpha}, e^{-i\alpha})$ of `witnessMatrix α`. -/
@[expose] noncomputable def witnessEigval (α : ℝ) : Fin 3 → ℂ
  | 0 => 1
  | 1 => Complex.exp (α * Complex.I)
  | 2 => Complex.exp (-(α * Complex.I))

/-- Right eigenvectors of `witnessMatrix α`: one real mode $v_0 = (1, 0, 0)^\top$ and one
complex-conjugate pair $v_1 = (1, 1, -i)^\top$, $v_2 = (1, 1, i)^\top$. -/
@[expose] def witnessRightVec : Fin 3 → Fin 3 → ℂ
  | 0 => fun
    | 0 => 1
    | 1 => 0
    | 2 => 0
  | 1 => fun
    | 0 => 1
    | 1 => 1
    | 2 => -Complex.I
  | 2 => fun
    | 0 => 1
    | 1 => 1
    | 2 => Complex.I

/-- Adjoint eigenvectors of `(witnessMatrix α)ᵀ`: $v'_0 = (1, -1, 0)^\top$,
$v'_1 = (0, 1/2, -i/2)^\top$, $v'_2 = (0, 1/2, i/2)^\top$. -/
@[expose] noncomputable def witnessLeftVec : Fin 3 → Fin 3 → ℂ
  | 0 => fun
    | 0 => 1
    | 1 => -1
    | 2 => 0
  | 1 => fun
    | 0 => 0
    | 1 => 1 / 2
    | 2 => -(Complex.I / 2)
  | 2 => fun
    | 0 => 0
    | 1 => 1 / 2
    | 2 => Complex.I / 2

/-- Sample $3 \times 2$ real vector-valued observable time series for the $N = 3, d = 2$ witness. -/
def witnessObs : Matrix (Fin 3) (Fin 2) ℝ :=
  Matrix.of fun i k ↦
    match i, k with
    | 0, 0 => 1
    | 0, 1 => 2
    | 1, 0 => 3
    | 1, 1 => -1
    | 2, 0 => 4
    | 2, 1 => 5

private theorem exp_pos_mul_I (α : ℝ) :
    Complex.exp (α * Complex.I) = (Real.cos α : ℂ) + (Real.sin α : ℂ) * Complex.I := by
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]

private theorem exp_neg_mul_I (α : ℝ) :
    Complex.exp (-(α * Complex.I)) = (Real.cos α : ℂ) - (Real.sin α : ℂ) * Complex.I := by
  have h : -(α * Complex.I) = ((-α : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [h, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Real.cos_neg, Real.sin_neg]
  push_cast
  ring

/-- Right-eigenvector identity `witnessMatrix α *ᵥ witnessRightVec j = witnessEigval α j • ...`. -/
theorem witness_right_eigenvector (α : ℝ) (j : Fin 3) :
    ((witnessMatrix α).map Complex.ofReal) *ᵥ witnessRightVec j =
      witnessEigval α j • witnessRightVec j := by
  ext m
  fin_cases j <;> fin_cases m <;>
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.map_apply,
      witnessMatrix, Matrix.of_apply, witnessEigval, witnessRightVec,
      Pi.smul_apply, smul_eq_mul, exp_pos_mul_I, exp_neg_mul_I] <;>
    push_cast <;> ring_nf <;> simp only [Complex.I_sq] <;> ring

/-- Adjoint-eigenvector identity for `(witnessMatrix α)ᴴ` and `witnessLeftVec j`. -/
theorem witness_adjoint_eigenvector (α : ℝ) (j : Fin 3) :
    ((witnessMatrix α).map Complex.ofReal)ᴴ *ᵥ witnessLeftVec j =
      star (witnessEigval α j) • witnessLeftVec j := by
  rw [conjTranspose_map_ofReal]
  ext m
  fin_cases j <;> fin_cases m <;>
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.map_apply,
      Matrix.transpose_apply, witnessMatrix, Matrix.of_apply, witnessEigval,
      witnessLeftVec, Pi.smul_apply, smul_eq_mul, Complex.star_def,
      exp_pos_mul_I, exp_neg_mul_I, map_add, map_sub, map_mul, map_one,
      Complex.conj_ofReal, Complex.conj_I] <;>
    push_cast <;> ring_nf <;> simp only [Complex.I_sq] <;> ring

/-- Pairwise distinctness of the three eigenvalues `1, e^{iα}, e^{-iα}` when `sin α ≠ 0`. -/
theorem witness_eigvals_pairwise_ne {α : ℝ} (hsin : Real.sin α ≠ 0) :
    Pairwise fun i j ↦ witnessEigval α i ≠ witnessEigval α j := by
  intro i j hij hEq
  have him := congrArg Complex.im hEq
  fin_cases i <;> fin_cases j <;>
    simp only [witnessEigval, exp_pos_mul_I, exp_neg_mul_I, Complex.one_im,
      Complex.add_im, Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero, zero_add] at him
  · exact absurd rfl hij
  · exact hsin (by linarith)
  · exact hsin (by linarith)
  · exact hsin (by linarith)
  · exact absurd rfl hij
  · exact hsin (by linarith)
  · exact hsin (by linarith)
  · exact hsin (by linarith)
  · exact absurd rfl hij

/-- Full biorthonormality of `(witnessRightVec, witnessLeftVec)` on `Fin 3`. -/
theorem witness_isBiorthonormal :
    IsBiorthonormal Finset.univ witnessRightVec witnessLeftVec := by
  have hconjHalf : star (1 / 2 : ℂ) = 1 / 2 := by simp
  have hconjIHalf : star (Complex.I / 2) = -(Complex.I / 2) := by simp [neg_div]
  have hconjNIHalf : star (-(Complex.I / 2)) = Complex.I / 2 := by simp [neg_div]
  intro i _ j _
  fin_cases i <;> fin_cases j <;>
    simp only [conjInner_def, Fin.sum_univ_three, witnessRightVec, witnessLeftVec,
      hconjHalf, hconjIHalf, hconjNIHalf, star_zero, star_one, star_neg,
      mul_zero, zero_mul, mul_one, add_zero, zero_add,
      Fin.mk_one, Fin.isValue, Fin.reduceFinMk, Fin.reduceEq, ↓reduceIte] <;>
    ring_nf <;> simp only [Complex.I_sq] <;> norm_num

/-- Biorthonormality of the oscillatory pair `{1, 2}` of `(witnessRightVec, witnessLeftVec)`. -/
theorem witness_osc_isBiorthonormal :
    IsBiorthonormal ({1, 2} : Finset (Fin 3)) witnessRightVec witnessLeftVec :=
  witness_isBiorthonormal.subset (Finset.subset_univ _)

/-- Conjugate-pair closure of the oscillatory subset `{1, 2}`. -/
theorem witness_osc_isConjClosedPair :
    IsConjClosedPair ({1, 2} : Finset (Fin 3)) witnessRightVec witnessLeftVec := by
  refine ⟨Equiv.swap (1 : Fin 3) 2, ?_, ?_, ?_⟩
  · intro j hj
    fin_cases j <;> simp at hj ⊢
  · intro j _
    simp [Equiv.swap_apply_self]
  · intro j hj
    fin_cases j
    · simp at hj
    · refine ⟨funext fun m ↦ ?_, funext fun m ↦ ?_⟩ <;>
        fin_cases m <;>
        simp [witnessRightVec, witnessLeftVec, map_ofNat, neg_div]
    · refine ⟨funext fun m ↦ ?_, funext fun m ↦ ?_⟩ <;>
        fin_cases m <;>
        simp [witnessRightVec, witnessLeftVec, map_ofNat, neg_div]

/-- Conjugate-pair closure of the full three-mode eigenbasis `Finset.univ`. -/
theorem witness_univ_isConjClosedPair :
    IsConjClosedPair Finset.univ witnessRightVec witnessLeftVec := by
  refine ⟨Equiv.swap (1 : Fin 3) 2, fun j _ ↦ Finset.mem_univ _, fun j _ ↦ by simp, ?_⟩
  intro j _
  fin_cases j <;>
    refine ⟨funext fun m ↦ ?_, funext fun m ↦ ?_⟩ <;>
      fin_cases m <;>
      simp [Equiv.swap_apply_def, witnessRightVec, witnessLeftVec, map_ofNat] <;> ring

/-- Idempotency of the rank-2 oscillatory projector on `{1, 2}`. -/
theorem witness_osc_proj_idempotent :
    (rankRProj ({1, 2} : Finset (Fin 3)) witnessRightVec witnessLeftVec) *
        (rankRProj ({1, 2} : Finset (Fin 3)) witnessRightVec witnessLeftVec) =
      rankRProj ({1, 2} : Finset (Fin 3)) witnessRightVec witnessLeftVec :=
  rankRProj_mul_self_of_isBiorthonormal witness_osc_isBiorthonormal

/-- Exact range of the rank-2 oscillatory projector on `{1, 2}`. -/
theorem witness_osc_range :
    LinearMap.range
        (rankRProj ({1, 2} : Finset (Fin 3)) witnessRightVec witnessLeftVec).mulVecLin =
      Submodule.span ℂ
        (witnessRightVec '' (({1, 2} : Finset (Fin 3)) : Set (Fin 3))) :=
  range_rankRProj_eq_span_of_isBiorthonormal witness_osc_isBiorthonormal

/-- Exact kernel `span {v₀}` of the rank-2 oscillatory projector on `{1, 2}`. -/
theorem witness_osc_ker :
    LinearMap.ker
        (rankRProj ({1, 2} : Finset (Fin 3)) witnessRightVec witnessLeftVec).mulVecLin =
      Submodule.span ℂ {witnessRightVec 0} := by
  refine le_antisymm ?_ ?_
  · intro w hw
    have hcoeff :=
      (mem_ker_rankRProj_iff_of_isBiorthonormal witness_osc_isBiorthonormal w).mp hw
    have h1 : conjInner (witnessLeftVec 1) w = 0 := hcoeff 1 (by simp)
    have h2 : conjInner (witnessLeftVec 2) w = 0 := hcoeff 2 (by simp)
    have hw_span : w ∈ Submodule.span ℂ
        (witnessRightVec '' ((Finset.univ : Finset (Fin 3)) : Set (Fin 3))) := by
      rw [witness_isBiorthonormal.span_eq_top_of_card_eq (by decide)]
      exact Submodule.mem_top
    have hfull := rankRProj_mulVec_eq_self_of_mem_span witness_isBiorthonormal hw_span
    have hw_eq : w = conjInner (witnessLeftVec 0) w • witnessRightVec 0 := by
      calc w = rankRProj Finset.univ witnessRightVec witnessLeftVec *ᵥ w := hfull.symm
        _ = ∑ j : Fin 3, conjInner (witnessLeftVec j) w • witnessRightVec j :=
            rankRProj_mulVec Finset.univ witnessRightVec witnessLeftVec w
        _ = conjInner (witnessLeftVec 0) w • witnessRightVec 0 +
            conjInner (witnessLeftVec 1) w • witnessRightVec 1 +
            conjInner (witnessLeftVec 2) w • witnessRightVec 2 := by
            simp [Fin.sum_univ_three, add_assoc]
        _ = conjInner (witnessLeftVec 0) w • witnessRightVec 0 := by
            rw [h1, h2, zero_smul, zero_smul, add_zero, add_zero]
    rw [hw_eq]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
  · rw [Submodule.span_le, Set.singleton_subset_iff, SetLike.mem_coe,
      mem_ker_rankRProj_iff_of_isBiorthonormal witness_osc_isBiorthonormal]
    intro j hj
    have hne : j ≠ 0 := by fin_cases j <;> simp at hj ⊢
    exact witness_isBiorthonormal.offDiag_eq_zero (Finset.mem_univ j) (Finset.mem_univ 0) hne

/-- Nullspace characterization for each rank-1 witness projector `i : Fin 3`. -/
theorem witness_univ_rankOne_ker (i : Fin 3) :
    LinearMap.ker (rankOneProj (witnessRightVec i) (witnessLeftVec i)).mulVecLin =
      Submodule.span ℂ
        (witnessRightVec '' ((Finset.univ.erase i : Finset (Fin 3)) : Set (Fin 3))) :=
  witness_isBiorthonormal.ker_rankOneProj_eq_span_erase_of_card_eq
    (by decide) (Finset.mem_univ i)

/-- Reality of the rank-2 oscillatory reconstruction of `witnessObs`. -/
theorem witness_osc_reconstructObs_im_eq_zero (m : Fin 3) (k : Fin 2) :
    (reconstructObs
        (rankRProj ({1, 2} : Finset (Fin 3)) witnessRightVec witnessLeftVec)
        witnessObs m k).im = 0 :=
  reconstructObs_im_eq_zero_of_isConjClosedPair witness_osc_isConjClosedPair witnessObs m k

/-- Exact `(0, 0)` entry evaluation (`= 3`) of the rank-2 oscillatory reconstruction of
`witnessObs`. -/
theorem witness_osc_reconstructObs_entry_zero_zero :
    reconstructObs
        (rankRProj ({1, 2} : Finset (Fin 3)) witnessRightVec witnessLeftVec)
        witnessObs 0 0 = 3 := by
  rw [reconstructObs_rankRProj_apply, Finset.sum_insert (by decide), Finset.sum_singleton]
  simp [Fin.sum_univ_three, witnessRightVec, witnessLeftVec, witnessObs, map_ofNat]
  ring

/-- Non-vanishing of the rank-2 oscillatory reconstruction of `witnessObs`. -/
theorem witness_osc_reconstructObs_ne_zero :
    reconstructObs
        (rankRProj ({1, 2} : Finset (Fin 3)) witnessRightVec witnessLeftVec)
        witnessObs ≠ 0 := by
  intro h0
  have hentry := congrFun (congrFun h0 0) 0
  rw [witness_osc_reconstructObs_entry_zero_zero, Matrix.zero_apply] at hentry
  norm_num at hentry

/-- Reality of the full rank-3 reconstruction of `witnessObs`. -/
theorem witness_univ_reconstructObs_im_eq_zero (m : Fin 3) (k : Fin 2) :
    (reconstructObs
        (rankRProj Finset.univ witnessRightVec witnessLeftVec)
        witnessObs m k).im = 0 :=
  reconstructObs_im_eq_zero_of_isConjClosedPair witness_univ_isConjClosedPair witnessObs m k

/-- Non-symmetry and non-degenerate angle `α = π / 3` of `witnessMatrix (π / 3)`. -/
theorem witness_nonnormal_pi_div_three :
    Real.sin (Real.pi / 3) ≠ 0 ∧ (witnessMatrix (Real.pi / 3))ᵀ ≠ witnessMatrix (Real.pi / 3) := by
  refine ⟨by rw [Real.sin_pi_div_three]; positivity, ?_⟩
  intro hT
  have h10 := congrFun (congrFun hT 1) 0
  simp only [Matrix.transpose_apply, witnessMatrix, Matrix.of_apply, Real.cos_pi_div_three] at h10
  norm_num at h10

end IntendedDomainWitness

end Papers.arxiv_2308_04045

end
