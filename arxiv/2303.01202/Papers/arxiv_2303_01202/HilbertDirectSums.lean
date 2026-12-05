module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lukas Köhldorfer, Peter Balazs, Pete
   Casazza, Sigrid Heineken, Clara Hollomey, Patricia Morillas, Mitra Shamsabadi, "A Survey of
   Fusion Frames in Hilbert Spaces", arXiv:2303.01202 (v1), https://arxiv.org/abs/2303.01202,
   DOI: https://doi.org/10.1007/978-3-031-41130-4_11. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_01202.Defs

import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
import PaperLib.Analysis.InnerProductSpace.OrthogonalSum

/-!
# Operators Between Hilbert Direct Sums

Formalization of Subsection 3.1 (*Operators between Hilbert direct sums*) of
*A Survey of Fusion Frames in Hilbert Spaces* (`arXiv:2303.01202v1`), built on `Mathlib`,
`TauCeti`, and `PaperLib` carriers inside `namespace Papers.arxiv_2303_01202`.

## Main declarations

- Completeness, dense finite-support subspace, and coordinate expansions:
  `completeSpace_lp_iff_forall_completeSpace`, `lpFinsupp`, `dense_lpFinsupp`,
  `hasSum_coordAdjointCLM`, `isClosed_directSumSubmodule_iff`,
  `completeSpace_directSumSubmodule_iff`, `orthogonal_directSumSubmodule`,
  `directSumHilbertBasis`.
- Coordinate operators `coordCLM`, `coordAdjointCLM`, `coordProjCLM` and `finsetProjCLM`:
  norm, isometry, adjoint, symmetric projection, idempotence, and resolution-of-identity API.
- Matrix representation of bounded operators (`LemmaBounded2` and `LemmaBounded`):
  `hasSum_opMatrixEntry`, `opMatrixEntry_unique`, `existsUnique_opMatrixEntry`,
  `clmOfMatrix`, `existsUnique_clm_of_matrix`, `opMatrixEntry_fusionAnalysisCLM`,
  `opMatrixEntry_fusionSynthesisCLM`.
- Block-diagonal and component-preserving operators (`blockdiagonalbounded`, `blockdiagonallem`):
  `blockDiagCLM`, `norm_blockDiagCLM`, `exists_blockDiagCLM_iff_bddAbove`,
  `memℓp_blockDiag_iff_bddAbove`, `adjoint_blockDiagCLM`, `isBlockDiagOp_tfae`,
  `isCompPreservingOp_iff_range_comp_coordProjCLM_eq`.

## Source correspondence

Corresponds to Subsection 3.1 (`\ref{Operators between Hilbert direct sums}`), Lemmas
`\ref{complete2}`, `\ref{complete3}`, `\ref{ONBHDS}`, Propositions `\ref{LemmaBounded2}`,
`\ref{LemmaBounded}`, Example `\ref{matrixDC}`, Lemmas `\ref{blockdiagonalbounded}`,
`\ref{blockdiagonallem}`, and the adjoint remark in `Main.tex`
(`arXiv:2303.01202v1`).

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Set Topology ContinuousLinearMap
open scoped InnerProductSpace ENNReal NNReal ComplexConjugate lp

namespace Papers.arxiv_2303_01202

/-! ### Completeness of `lp V 2` -/

/-- The Hilbert direct sum `lp V 2` is complete if and only if every summand `V j` is
complete. -/
theorem completeSpace_lp_iff_forall_completeSpace {J : Type*} (V : J → Type*)
    [∀ j, NormedAddCommGroup (V j)] :
    CompleteSpace (lp V 2) ↔ ∀ j, CompleteSpace (V j) := by
  classical
  have : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  refine ⟨fun hlp j ↦ ?_, fun hV ↦ lp.completeSpace⟩
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  have hiso : Isometry (fun x : V j ↦ (lp.single 2 j x : lp V 2)) := fun x y ↦ by
    have hsub : (lp.single 2 j x : lp V 2) - lp.single 2 j y = lp.single 2 j (x - y) := by
      ext k; by_cases hk : k = j <;> simp [hk]
    rw [edist_dist, edist_dist, dist_eq_norm, dist_eq_norm, hsub, lp.norm_single (by norm_num)]
  have hcu : CauchySeq (fun n ↦ (lp.single 2 j (u n) : lp V 2)) :=
    hiso.uniformContinuous.comp_cauchySeq hu
  obtain ⟨f, hf⟩ := cauchySeq_tendsto_of_complete hcu
  refine ⟨f j, ?_⟩
  have heval : Continuous (fun g : lp V 2 ↦ g j) := (lp.lipschitzWith_one_eval 2 j).continuous
  have hf' := heval.continuousAt.tendsto.comp hf
  have hcomp : ((fun g : lp V 2 ↦ g j) ∘ fun n ↦ (lp.single 2 j (u n) : lp V 2)) = u :=
    funext fun n ↦ lp.single_apply_self 2 j (u n)
  rwa [hcomp] at hf'

/-! ### Coordinate Operators and Finitely-Supported Sequences -/

section CoordinateAPI

variable {𝕜 J : Type*} [RCLike 𝕜] {V : J → Type*}
  [∀ j, NormedAddCommGroup (V j)] [∀ j, InnerProductSpace 𝕜 (V j)]

/-- Coordinatewise identification of `coordAdjointCLM 𝕜 V k x` with `lp.single 2 k x`. -/
theorem coordAdjointCLM_eq_single [DecidableEq J] (k : J) (x : V k) :
    coordAdjointCLM 𝕜 V k x = lp.single 2 k x := by
  ext j
  by_cases h : j = k
  · subst h; simp
  · simp [h]

/-- Each coordinate evaluation `coordCLM 𝕜 V k` has operator norm at most `1`. -/
theorem opNorm_coordCLM_le (k : J) : ‖coordCLM 𝕜 V k‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f ↦ ?_
  rw [coordCLM_apply, one_mul]
  exact lp.norm_apply_le_norm (by norm_num) f k

/-- Each coordinate inclusion `coordAdjointCLM 𝕜 V k` preserves norms. -/
theorem norm_coordAdjointCLM_apply (k : J) (x : V k) : ‖coordAdjointCLM 𝕜 V k x‖ = ‖x‖ := by
  classical
  rw [coordAdjointCLM_eq_single]
  exact lp.norm_single (by norm_num) k x

/-- Each coordinate inclusion `coordAdjointCLM 𝕜 V k` is an isometry. -/
theorem isometry_coordAdjointCLM (k : J) : Isometry (coordAdjointCLM 𝕜 V k) :=
  AddMonoidHomClass.isometry_of_norm (coordAdjointCLM 𝕜 V k) (norm_coordAdjointCLM_apply k)

/-- Each coordinate inclusion `coordAdjointCLM 𝕜 V k` has operator norm at most `1`. -/
theorem opNorm_coordAdjointCLM_le (k : J) : ‖coordAdjointCLM 𝕜 V k‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by
    rw [norm_coordAdjointCLM_apply, one_mul]

/-- When `V k` is nontrivial, `‖coordCLM 𝕜 V k‖ = 1`. -/
theorem opNorm_coordCLM_eq_one (k : J) [Nontrivial (V k)] : ‖coordCLM 𝕜 V k‖ = 1 := by
  refine le_antisymm (opNorm_coordCLM_le k) ?_
  obtain ⟨x, hx⟩ := exists_ne (0 : V k)
  have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hratio := (coordCLM 𝕜 V k).ratio_le_opNorm (coordAdjointCLM 𝕜 V k x)
  rwa [coordCLM_apply, coordAdjointCLM_apply_self, norm_coordAdjointCLM_apply,
    div_self hpos.ne'] at hratio

/-- When `V k` is nontrivial, `‖coordAdjointCLM 𝕜 V k‖ = 1`. -/
theorem opNorm_coordAdjointCLM_eq_one (k : J) [Nontrivial (V k)] :
    ‖coordAdjointCLM 𝕜 V k‖ = 1 := by
  refine le_antisymm (opNorm_coordAdjointCLM_le k) ?_
  obtain ⟨x, hx⟩ := exists_ne (0 : V k)
  have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hratio := (coordAdjointCLM 𝕜 V k).ratio_le_opNorm x
  rwa [norm_coordAdjointCLM_apply, div_self hpos.ne'] at hratio

/-- Inner-product pairing of `coordAdjointCLM 𝕜 V k x` on the left with `g : lp V 2`. -/
theorem inner_coordAdjointCLM_left (k : J) (x : V k) (g : lp V 2) :
    ⟪coordAdjointCLM 𝕜 V k x, g⟫_𝕜 = ⟪x, g k⟫_𝕜 := by
  classical
  rw [coordAdjointCLM_eq_single, lp.inner_single_left]

/-- Inner-product pairing of `coordAdjointCLM 𝕜 V k y` on the right with `f : lp V 2`. -/
theorem inner_coordAdjointCLM_right (k : J) (f : lp V 2) (y : V k) :
    ⟪f, coordAdjointCLM 𝕜 V k y⟫_𝕜 = ⟪f k, y⟫_𝕜 := by
  classical
  rw [coordAdjointCLM_eq_single, lp.inner_single_right]

/-- Composition `(coordCLM 𝕜 V k).comp (coordAdjointCLM 𝕜 V k)` is the identity on `V k`. -/
@[simp]
theorem coordCLM_comp_coordAdjointCLM_self (k : J) :
    (coordCLM 𝕜 V k).comp (coordAdjointCLM 𝕜 V k) = ContinuousLinearMap.id 𝕜 (V k) := by
  ext x; simp

/-- Composition `(coordCLM 𝕜 V i).comp (coordAdjointCLM 𝕜 V j)` vanishes for `i ≠ j`. -/
@[simp]
theorem coordCLM_comp_coordAdjointCLM_ne {i j : J} (hij : i ≠ j) :
    (coordCLM 𝕜 V i).comp (coordAdjointCLM 𝕜 V j) = 0 := by
  ext x; simp [hij]

/-- Unconditional coordinate expansion `f = ∑' i, coordAdjointCLM 𝕜 V i (f i)` in `lp V 2`. -/
theorem hasSum_coordAdjointCLM (f : lp V 2) :
    HasSum (fun i ↦ coordAdjointCLM 𝕜 V i (f i)) f := by
  classical
  simpa only [coordAdjointCLM_eq_single] using
    lp.hasSum_single (E := V) (p := 2) ENNReal.ofNat_ne_top f

/-- Norm-squared formula for a finite sum of single-coordinate vectors via `coordAdjointCLM`. -/
theorem norm_sum_coordAdjointCLM_sq (s : Finset J) (w : ∀ j, V j) :
    ‖∑ j ∈ s, coordAdjointCLM 𝕜 V j (w j)‖ ^ 2 = ∑ j ∈ s, ‖w j‖ ^ 2 := by
  classical
  simp_rw [coordAdjointCLM_eq_single]
  exact lp.norm_sum_single_sq w s

section CompleteCoordAdjoint
variable [∀ j, CompleteSpace (V j)]

/-- On complete summands, `(coordCLM 𝕜 V k).adjoint = coordAdjointCLM 𝕜 V k`. -/
@[simp]
theorem adjoint_coordCLM (k : J) : (coordCLM 𝕜 V k).adjoint = coordAdjointCLM 𝕜 V k := by
  symm
  rw [ContinuousLinearMap.eq_adjoint_iff]
  intro x g
  rw [inner_coordAdjointCLM_left, coordCLM_apply]

/-- On complete summands, `(coordAdjointCLM 𝕜 V k).adjoint = coordCLM 𝕜 V k`. -/
@[simp]
theorem adjoint_coordAdjointCLM (k : J) : (coordAdjointCLM 𝕜 V k).adjoint = coordCLM 𝕜 V k := by
  rw [← adjoint_coordCLM k, ContinuousLinearMap.adjoint_adjoint]

end CompleteCoordAdjoint

end CoordinateAPI

section LPFinsupp

variable (𝕜 : Type*) [RCLike 𝕜] {J : Type*} (V : J → Type*)
  [∀ j, NormedAddCommGroup (V j)] [∀ j, InnerProductSpace 𝕜 (V j)]

/-- Submodule `lpFinsupp 𝕜 V` of finitely-supported sequences in `lp V 2`
(`{f | {j | f j ≠ 0}.Finite}`). -/
def lpFinsupp : Submodule 𝕜 (lp V 2) where
  carrier := {f : lp V 2 | {j : J | f j ≠ 0}.Finite}
  zero_mem' := by simp
  add_mem' {f g} hf hg := by
    refine (hf.union hg).subset fun j hj ↦ ?_
    simp only [Set.mem_union, Set.mem_ofPred_eq, lp.coeFn_add, Pi.add_apply, ne_eq] at hj ⊢
    by_contra! h
    exact hj (by simp [h.1, h.2])
  smul_mem' c {f} hf := by
    refine hf.subset fun j hj ↦ ?_
    simp only [Set.mem_ofPred_eq, lp.coeFn_smul, Pi.smul_apply, ne_eq] at hj ⊢
    intro hfj
    exact hj (by simp [hfj])

/-- Carrier identity for `lpFinsupp`. -/
theorem lpFinsupp_carrier :
    (lpFinsupp 𝕜 V : Set (lp V 2)) = {f : lp V 2 | {j : J | f j ≠ 0}.Finite} := by rfl

section
variable {𝕜 V}

/-- Membership characterization for `lpFinsupp`. -/
@[simp]
theorem mem_lpFinsupp_iff {f : lp V 2} :
    f ∈ lpFinsupp 𝕜 V ↔ {j : J | f j ≠ 0}.Finite := by rfl

end

/-- Every single-coordinate image `coordAdjointCLM 𝕜 V k x` belongs to `lpFinsupp 𝕜 V`. -/
theorem coordAdjointCLM_mem_lpFinsupp (k : J) (x : V k) :
    coordAdjointCLM 𝕜 V k x ∈ lpFinsupp 𝕜 V := by
  rw [mem_lpFinsupp_iff]
  refine (Set.finite_singleton k).subset fun j hj ↦ ?_
  by_contra hjk
  exact hj (coordAdjointCLM_apply_ne 𝕜 V k x hjk)

/-- The finitely-supported subspace `lpFinsupp 𝕜 V` is dense in `lp V 2`. -/
theorem dense_lpFinsupp : Dense (lpFinsupp 𝕜 V : Set (lp V 2)) := by
  intro f
  refine mem_closure_of_tendsto (hasSum_coordAdjointCLM (𝕜 := 𝕜) f)
    (Eventually.of_forall fun s ↦ ?_)
  exact Submodule.sum_mem (lpFinsupp 𝕜 V) fun j _ ↦ coordAdjointCLM_mem_lpFinsupp 𝕜 V j (f j)

/-- The topological closure of `lpFinsupp 𝕜 V` is `⊤`. -/
theorem topologicalClosure_lpFinsupp : (lpFinsupp 𝕜 V).topologicalClosure = ⊤ :=
  Submodule.dense_iff_topologicalClosure_eq_top.mp (dense_lpFinsupp 𝕜 V)

end LPFinsupp

section CoordinateAPI

variable {𝕜 J : Type*} [RCLike 𝕜] {V : J → Type*}
  [∀ j, NormedAddCommGroup (V j)] [∀ j, InnerProductSpace 𝕜 (V j)]

section CoordProjAPI

/-- Factorization `coordProjCLM 𝕜 V k = (coordAdjointCLM 𝕜 V k).comp (coordCLM 𝕜 V k)`. -/
theorem coordProjCLM_eq_comp (k : J) :
    coordProjCLM 𝕜 V k = (coordAdjointCLM 𝕜 V k).comp (coordCLM 𝕜 V k) := by
  ext f j
  by_cases hj : j = k
  · subst hj; simp
  · simp [hj]

/-- Coordinatewise action of `coordProjCLM 𝕜 V k` expressed via `coordAdjointCLM`. -/
theorem coordProjCLM_apply_eq_coordAdjointCLM (k : J) (f : lp V 2) :
    coordProjCLM 𝕜 V k f = coordAdjointCLM 𝕜 V k (f k) := by
  rw [coordProjCLM_eq_comp, comp_apply, coordCLM_apply]

/-- Each `coordProjCLM 𝕜 V k` has operator norm at most `1`. -/
theorem opNorm_coordProjCLM_le (k : J) : ‖coordProjCLM 𝕜 V k‖ ≤ 1 := by
  rw [coordProjCLM_eq_comp]
  exact (opNorm_comp_le _ _).trans <|
    (mul_le_mul (opNorm_coordAdjointCLM_le k) (opNorm_coordCLM_le k)
      (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)

/-- Each `coordProjCLM 𝕜 V k` is idempotent. -/
@[simp]
theorem coordProjCLM_comp_coordProjCLM_self (k : J) :
    (coordProjCLM 𝕜 V k).comp (coordProjCLM 𝕜 V k) = coordProjCLM 𝕜 V k := by
  ext f j
  by_cases hj : j = k
  · subst hj; simp
  · simp [hj]

/-- `coordProjCLM 𝕜 V k` is an idempotent element in `lp V 2 →L[𝕜] lp V 2`. -/
@[simp]
theorem isIdempotentElem_coordProjCLM (k : J) : IsIdempotentElem (coordProjCLM 𝕜 V k) :=
  coordProjCLM_comp_coordProjCLM_self k

/-- Distinct coordinate projections `coordProjCLM 𝕜 V k` and `coordProjCLM 𝕜 V l` are orthogonal. -/
@[simp]
theorem coordProjCLM_comp_coordProjCLM_ne {k l : J} (hkl : k ≠ l) :
    (coordProjCLM 𝕜 V k).comp (coordProjCLM 𝕜 V l) = 0 := by
  ext f j
  by_cases hjk : j = k
  · subst hjk; simp [hkl]
  · simp [hjk]

/-- `coordProjCLM 𝕜 V k` is symmetric on `lp V 2`. -/
theorem isSymmetric_coordProjCLM (k : J) :
    (coordProjCLM 𝕜 V k : lp V 2 →ₗ[𝕜] lp V 2).IsSymmetric := by
  intro f g
  change ⟪coordProjCLM 𝕜 V k f, g⟫_𝕜 = ⟪f, coordProjCLM 𝕜 V k g⟫_𝕜
  rw [coordProjCLM_apply_eq_coordAdjointCLM, coordProjCLM_apply_eq_coordAdjointCLM,
    inner_coordAdjointCLM_left, inner_coordAdjointCLM_right]

/-- `coordProjCLM 𝕜 V k` is a symmetric projection. -/
@[simp]
theorem isSymmetricProjection_coordProjCLM (k : J) :
    (coordProjCLM 𝕜 V k).IsSymmetricProjection :=
  ⟨(isIdempotentElem_coordProjCLM k).toLinearMap, isSymmetric_coordProjCLM k⟩

/-- Resolution of the identity `HasSum (fun k ↦ coordProjCLM 𝕜 V k f) f`. -/
theorem hasSum_coordProjCLM (f : lp V 2) : HasSum (fun k ↦ coordProjCLM 𝕜 V k f) f := by
  simpa only [coordProjCLM_apply_eq_coordAdjointCLM] using hasSum_coordAdjointCLM (𝕜 := 𝕜) f

/-- Membership characterization for `LinearMap.range (coordProjCLM 𝕜 V k).toLinearMap`. -/
theorem mem_range_coordProjCLM_iff (k : J) {f : lp V 2} :
    f ∈ LinearMap.range (coordProjCLM 𝕜 V k).toLinearMap ↔ ∀ j, j ≠ k → f j = 0 := by
  refine ⟨fun ⟨g, hg⟩ j hjk ↦ ?_, fun h ↦ ⟨f, ?_⟩⟩
  · rw [← hg]
    exact coordProjCLM_apply_ne 𝕜 V k g hjk
  · ext j
    by_cases hj : j = k
    · subst hj; simp
    · simp [hj, h j hj]

/-- `LinearMap.range (coordProjCLM 𝕜 V k).toLinearMap` equals the range of `coordAdjointCLM`. -/
theorem range_coordProjCLM_eq_range_coordAdjointCLM (k : J) :
    LinearMap.range (coordProjCLM 𝕜 V k).toLinearMap =
      LinearMap.range (coordAdjointCLM 𝕜 V k).toLinearMap := by
  ext f
  rw [mem_range_coordProjCLM_iff]
  refine ⟨fun h ↦ ⟨f k, ?_⟩, fun ⟨x, hx⟩ j hjk ↦ ?_⟩
  · ext j
    by_cases hj : j = k
    · subst hj; simp
    · simp [hj, h j hj]
  · rw [← hx]
    exact coordAdjointCLM_apply_ne 𝕜 V k x hjk

/-- `coordProjCLM 𝕜 V k` acts as the identity on `coordAdjointCLM 𝕜 V k`. -/
@[simp]
theorem coordProjCLM_comp_coordAdjointCLM_self (k : J) :
    (coordProjCLM 𝕜 V k).comp (coordAdjointCLM 𝕜 V k) = coordAdjointCLM 𝕜 V k := by
  ext x j
  by_cases hj : j = k
  · subst hj; simp
  · simp [hj]

/-- `coordProjCLM 𝕜 V k` annihilates `coordAdjointCLM 𝕜 V l` when `k ≠ l`. -/
@[simp]
theorem coordProjCLM_comp_coordAdjointCLM_ne {k l : J} (hkl : k ≠ l) :
    (coordProjCLM 𝕜 V k).comp (coordAdjointCLM 𝕜 V l) = 0 := by
  ext x j
  by_cases hj : j = k
  · subst hj; simp [hkl]
  · simp [hj]

section CompleteProj
variable [∀ j, CompleteSpace (V j)]

/-- On complete summands, `coordProjCLM 𝕜 V k` is self-adjoint. -/
theorem isSelfAdjoint_coordProjCLM (k : J) : IsSelfAdjoint (coordProjCLM 𝕜 V k) :=
  ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr (isSymmetric_coordProjCLM k)

/-- On complete summands, `(coordProjCLM 𝕜 V k).adjoint = coordProjCLM 𝕜 V k`. -/
@[simp]
theorem adjoint_coordProjCLM (k : J) : (coordProjCLM 𝕜 V k).adjoint = coordProjCLM 𝕜 V k :=
  (isSelfAdjoint_coordProjCLM k).adjoint_eq

/-- On complete summands, `coordProjCLM 𝕜 V k` is a star projection. -/
theorem isStarProjection_coordProjCLM (k : J) : IsStarProjection (coordProjCLM 𝕜 V k) :=
  ⟨isIdempotentElem_coordProjCLM k, isSelfAdjoint_coordProjCLM k⟩

/-- On complete summands, `coordProjCLM 𝕜 V k` equals the orthogonal `starProjection` onto its
range. -/
theorem coordProjCLM_eq_starProjection (k : J) :
    have : (LinearMap.range (coordProjCLM 𝕜 V k).toLinearMap).HasOrthogonalProjection :=
      (isIdempotentElem_coordProjCLM k).hasOrthogonalProjection_range
    coordProjCLM 𝕜 V k = (LinearMap.range (coordProjCLM 𝕜 V k).toLinearMap).starProjection := by
  have hsym : (coordProjCLM 𝕜 V k : lp V 2 →ₗ[𝕜] lp V 2).IsSymmetricProjection :=
    isSymmetricProjection_coordProjCLM k
  obtain ⟨hproj, heq⟩ :=
    LinearMap.isSymmetricProjection_iff_eq_coe_starProjection_range.mp hsym
  change (coordProjCLM 𝕜 V k : lp V 2 →ₗ[𝕜] lp V 2) =
    ((LinearMap.range (coordProjCLM 𝕜 V k).toLinearMap).starProjection :
      lp V 2 →ₗ[𝕜] lp V 2) at heq
  exact ContinuousLinearMap.coe_inj.mp heq

end CompleteProj

end CoordProjAPI

end CoordinateAPI

/-! ### Closedness, Orthogonal Complements, and Orthonormal Bases (`complete2`, `complete3`,
`ONBHDS`) -/

section SubmodulesAndBases

variable {𝕜 I : Type*} [RCLike 𝕜] {V : I → Type*}
  [∀ i, NormedAddCommGroup (V i)] [∀ i, InnerProductSpace 𝕜 (V i)]

/-- Lemma `complete2` (closedness): `(∑_{i ∈ I} ⊕ U_i)_{ℓ²}` is a closed subspace of `lp V 2`
if and only if each `U i` is closed in `V i`. -/
theorem isClosed_directSumSubmodule_iff (U : ∀ i, Submodule 𝕜 (V i)) :
    IsClosed (directSumSubmodule U : Set (lp V 2)) ↔ ∀ i, IsClosed (U i : Set (V i)) := by
  refine ⟨fun h i ↦ ?_, fun h ↦ ?_⟩
  · have hpre : (U i : Set (V i)) =
        (coordAdjointCLM 𝕜 V i) ⁻¹' (directSumSubmodule U : Set (lp V 2)) := by
      ext x
      simp only [Set.mem_preimage, SetLike.mem_coe, mem_directSumSubmodule_iff]
      refine ⟨fun hx j ↦ ?_, fun hx ↦ by simpa using hx i⟩
      by_cases hj : j = i
      · subst hj; simpa
      · simp [hj]
    rw [hpre]
    exact h.preimage (coordAdjointCLM 𝕜 V i).continuous
  · have hinter : (directSumSubmodule U : Set (lp V 2)) =
        ⋂ i : I, (coordCLM 𝕜 V i) ⁻¹' (U i : Set (V i)) := by
      ext f
      simp only [SetLike.mem_coe, mem_directSumSubmodule_iff, Set.mem_iInter, Set.mem_preimage,
        coordCLM_apply]
    rw [hinter]
    exact isClosed_iInter fun i ↦ (h i).preimage (coordCLM 𝕜 V i).continuous

/-- Lemma `complete2` (completeness): on Hilbert spaces `V i`, `directSumSubmodule U` is complete
if and only if every `U i` is complete (equivalently, closed). -/
theorem completeSpace_directSumSubmodule_iff [∀ i, CompleteSpace (V i)]
    (U : ∀ i, Submodule 𝕜 (V i)) :
    CompleteSpace ↥(directSumSubmodule U) ↔ ∀ i, CompleteSpace ↥(U i) := by
  have h1 : CompleteSpace ↥(directSumSubmodule U) ↔
      IsClosed (directSumSubmodule U : Set (lp V 2)) :=
    ⟨fun h ↦ (completeSpace_coe_iff_isComplete.mp h).isClosed,
      fun h ↦ @IsClosed.completeSpace_coe _ _ _ _ h⟩
  have h2 (i : I) : CompleteSpace ↥(U i) ↔ IsClosed (U i : Set (V i)) :=
    ⟨fun h ↦ (completeSpace_coe_iff_isComplete.mp h).isClosed,
      fun h ↦ @IsClosed.completeSpace_coe _ _ _ _ h⟩
  simp_rw [h1, h2]
  exact isClosed_directSumSubmodule_iff U

/-- Lemma `complete3`: `(directSumSubmodule U)ᗮ = directSumSubmodule (fun i ↦ (U i)ᗮ)` for any
family of submodules `U i` (not necessarily closed). -/
theorem orthogonal_directSumSubmodule (U : ∀ i, Submodule 𝕜 (V i)) :
    (directSumSubmodule U)ᗮ = directSumSubmodule (fun i ↦ (U i)ᗮ) := by
  ext g
  simp only [Submodule.mem_orthogonal, mem_directSumSubmodule_iff]
  refine ⟨fun hg i u hu ↦ ?_, fun hg f hf ↦ ?_⟩
  · have hmem : ∀ j, (coordAdjointCLM 𝕜 V i u) j ∈ U j := fun j ↦ by
      by_cases hj : j = i
      · subst hj; simpa
      · simp [hj]
    have h0 := hg (coordAdjointCLM 𝕜 V i u) hmem
    rwa [inner_coordAdjointCLM_left] at h0
  · rw [lp.inner_eq_tsum]
    simp_rw [(Submodule.mem_orthogonal _ _).mp (hg _) _ (hf _), tsum_zero]

section ONBHDS
variable [∀ i, CompleteSpace (V i)] {J : I → Type*} (e : ∀ i, HilbertBasis (J i) 𝕜 (V i))

omit [∀ i, CompleteSpace (V i)] in
private lemma directSumHilbertBasis_orthonormal :
    Orthonormal 𝕜 (fun p : Σ i, J i ↦ coordAdjointCLM 𝕜 V p.1 (e p.1 p.2)) := by
  refine ⟨fun ⟨i, j⟩ ↦ ?_, fun ⟨i, j⟩ ⟨i', j'⟩ hne ↦ ?_⟩
  · rw [norm_coordAdjointCLM_apply]
    exact (e i).orthonormal.1 j
  · dsimp only
    rw [inner_coordAdjointCLM_left]
    by_cases hii' : i = i'
    · subst hii'
      have hjj' : j ≠ j' := fun h ↦ hne (by subst h; rfl)
      simpa using (e i).orthonormal.2 hjj'
    · rw [coordAdjointCLM_apply_ne 𝕜 V i' (e i' j') hii', inner_zero_right]

omit [∀ i, CompleteSpace (V i)] in
private lemma directSumHilbertBasis_dense_span :
    (Submodule.span 𝕜
      (Set.range (fun p : Σ i, J i ↦ coordAdjointCLM 𝕜 V p.1 (e p.1 p.2)))).topologicalClosure =
      ⊤ := by
  set S₀ : Submodule 𝕜 (lp V 2) :=
    Submodule.span 𝕜
      (Set.range (fun p : Σ i, J i ↦ coordAdjointCLM 𝕜 V p.1 (e p.1 p.2)))
  set S : Submodule 𝕜 (lp V 2) := S₀.topologicalClosure
  rw [eq_top_iff]
  intro f _
  have hmem_coord : ∀ i : I, coordAdjointCLM 𝕜 V i (f i) ∈ S := by
    intro i
    have hi := ((e i).hasSum_repr (f i)).mapL (coordAdjointCLM 𝕜 V i)
    refine S₀.isClosed_topologicalClosure.mem_of_tendsto hi (Eventually.of_forall fun t ↦ ?_)
    refine Submodule.sum_mem S fun j _ ↦ ?_
    rw [map_smul]
    exact Submodule.smul_mem S _
      (Submodule.le_topologicalClosure S₀ (Submodule.subset_span ⟨⟨i, j⟩, rfl⟩))
  refine S₀.isClosed_topologicalClosure.mem_of_tendsto (hasSum_coordAdjointCLM (𝕜 := 𝕜) f)
    (Eventually.of_forall fun s ↦ ?_)
  exact Submodule.sum_mem S fun i _ ↦ hmem_coord i

variable (𝕜) in
/-- Lemma `ONBHDS`: orthonormal basis for `lp V 2` assembled from local Hilbert bases
`e i : HilbertBasis (J i) 𝕜 (V i)` via `coordAdjointCLM 𝕜 V i (e i j)`. -/
def directSumHilbertBasis : HilbertBasis (Σ i, J i) 𝕜 (lp V 2) :=
  HilbertBasis.mk (directSumHilbertBasis_orthonormal e)
    (directSumHilbertBasis_dense_span e).ge

/-- Coercion of `directSumHilbertBasis 𝕜 e` to a function `(Σ i, J i) → lp V 2`. -/
theorem coe_directSumHilbertBasis :
    ⇑(directSumHilbertBasis 𝕜 e) = fun p : Σ i, J i ↦ coordAdjointCLM 𝕜 V p.1 (e p.1 p.2) := by
  exact HilbertBasis.coe_mk _ _

/-- Pointwise evaluation of `directSumHilbertBasis`. -/
@[simp]
theorem directSumHilbertBasis_apply (i : I) (j : J i) :
    directSumHilbertBasis 𝕜 e ⟨i, j⟩ = coordAdjointCLM 𝕜 V i (e i j) := by
  rw [coe_directSumHilbertBasis]

/-- Coordinate representation of `f : lp V 2` in `directSumHilbertBasis 𝕜 e`. -/
@[simp]
theorem directSumHilbertBasis_repr_apply (f : lp V 2) (i : I) (j : J i) :
    (directSumHilbertBasis 𝕜 e).repr f ⟨i, j⟩ = (e i).repr (f i) j := by
  rw [HilbertBasis.repr_apply_apply, HilbertBasis.repr_apply_apply,
    directSumHilbertBasis_apply, inner_coordAdjointCLM_left]

end ONBHDS

end SubmodulesAndBases

/-! ### Matrix Representation of Bounded Operators (`LemmaBounded2` and `LemmaBounded`) -/

section MatrixRepresentation

variable {𝕜 I J : Type*} [RCLike 𝕜]
  {V : J → Type*} [∀ j, NormedAddCommGroup (V j)] [∀ j, InnerProductSpace 𝕜 (V j)]
  {W : I → Type*} [∀ i, NormedAddCommGroup (W i)] [∀ i, InnerProductSpace 𝕜 (W i)]

/-- Factorization `opMatrixEntry Q i j = (coordCLM 𝕜 W i).comp (Q.comp (coordAdjointCLM 𝕜 V j))`.
-/
theorem opMatrixEntry_eq_comp (Q : lp V 2 →L[𝕜] lp W 2) (i : I) (j : J) :
    opMatrixEntry Q i j = (coordCLM 𝕜 W i).comp (Q.comp (coordAdjointCLM 𝕜 V j)) := by
  ext x; simp

/-- Every matrix entry satisfies `‖opMatrixEntry Q i j‖ ≤ ‖Q‖`. -/
theorem opNorm_opMatrixEntry_le (Q : lp V 2 →L[𝕜] lp W 2) (i : I) (j : J) :
    ‖opMatrixEntry Q i j‖ ≤ ‖Q‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg Q) fun x ↦ ?_
  rw [opMatrixEntry_apply]
  calc ‖Q (coordAdjointCLM 𝕜 V j x) i‖
      ≤ ‖Q (coordAdjointCLM 𝕜 V j x)‖ := lp.norm_apply_le_norm (by norm_num) _ i
    _ ≤ ‖Q‖ * ‖coordAdjointCLM 𝕜 V j x‖ := Q.le_opNorm _
    _ = ‖Q‖ * ‖x‖ := by rw [norm_coordAdjointCLM_apply]

/-- Adjoint of a matrix entry: `(opMatrixEntry Q i j).adjoint = opMatrixEntry Q.adjoint j i`. -/
@[simp]
theorem adjoint_opMatrixEntry [∀ j, CompleteSpace (V j)] [∀ i, CompleteSpace (W i)]
    (Q : lp V 2 →L[𝕜] lp W 2) (i : I) (j : J) :
    (opMatrixEntry Q i j).adjoint = opMatrixEntry Q.adjoint j i := by
  rw [opMatrixEntry_eq_comp, opMatrixEntry_eq_comp, ContinuousLinearMap.adjoint_comp,
    ContinuousLinearMap.adjoint_comp, adjoint_coordCLM, adjoint_coordAdjointCLM,
    ContinuousLinearMap.comp_assoc]

/-- Matrix entries of the identity operator on `lp V 2`: diagonal entries equal `id`. -/
@[simp]
theorem opMatrixEntry_id_self (i : J) :
    opMatrixEntry (ContinuousLinearMap.id 𝕜 (lp V 2)) i i = ContinuousLinearMap.id 𝕜 (V i) := by
  ext x; simp

/-- Matrix entries of the identity operator on `lp V 2`: off-diagonal entries vanish. -/
@[simp]
theorem opMatrixEntry_id_ne {i j : J} (hij : i ≠ j) :
    opMatrixEntry (ContinuousLinearMap.id 𝕜 (lp V 2)) i j = 0 := by
  ext x; simp [hij]

/-- Matrix entries of `0` vanish. -/
@[simp]
theorem opMatrixEntry_zero (i : I) (j : J) :
    opMatrixEntry (0 : lp V 2 →L[𝕜] lp W 2) i j = 0 := by
  ext x; simp

/-- Matrix entries are additive in the operator. -/
theorem opMatrixEntry_add (Q₁ Q₂ : lp V 2 →L[𝕜] lp W 2) (i : I) (j : J) :
    opMatrixEntry (Q₁ + Q₂) i j = opMatrixEntry Q₁ i j + opMatrixEntry Q₂ i j := by
  ext x; simp

/-- Matrix entries are homogeneous in the operator. -/
theorem opMatrixEntry_smul (c : 𝕜) (Q : lp V 2 →L[𝕜] lp W 2) (i : I) (j : J) :
    opMatrixEntry (c • Q) i j = c • opMatrixEntry Q i j := by
  ext x; simp

/-- Proposition `LemmaBounded2`: for every bounded `Q : lp V 2 →L[𝕜] lp W 2`, `f : lp V 2`,
and `i : I`, the coordinate action `(Q f) i` is given unconditionally by
`∑' j, opMatrixEntry Q i j (f j)`. -/
theorem hasSum_opMatrixEntry (Q : lp V 2 →L[𝕜] lp W 2) (f : lp V 2) (i : I) :
    HasSum (fun j ↦ opMatrixEntry Q i j (f j)) (Q f i) := by
  have h := (hasSum_coordAdjointCLM (𝕜 := 𝕜) f).mapL ((coordCLM 𝕜 W i).comp Q)
  simpa [opMatrixEntry_apply] using h

/-- Summability of the matrix series `fun j ↦ opMatrixEntry Q i j (f j)`. -/
theorem summable_opMatrixEntry (Q : lp V 2 →L[𝕜] lp W 2) (f : lp V 2) (i : I) :
    Summable (fun j ↦ opMatrixEntry Q i j (f j)) :=
  (hasSum_opMatrixEntry Q f i).summable

/-- Series evaluation `∑' j, opMatrixEntry Q i j (f j) = Q f i`. -/
theorem tsum_opMatrixEntry (Q : lp V 2 →L[𝕜] lp W 2) (f : lp V 2) (i : I) :
    ∑' j, opMatrixEntry Q i j (f j) = Q f i :=
  (hasSum_opMatrixEntry Q f i).tsum_eq

/-- Uniqueness part of Proposition `LemmaBounded2`: any matrix `A` satisfying
`∀ f i, HasSum (fun j ↦ A i j (f j)) (Q f i)` equals `opMatrixEntry Q`. -/
theorem opMatrixEntry_unique {Q : lp V 2 →L[𝕜] lp W 2} {A : ∀ i j, V j →L[𝕜] W i}
    (hA : ∀ (f : lp V 2) (i : I), HasSum (fun j ↦ A i j (f j)) (Q f i)) :
    A = opMatrixEntry Q := by
  classical
  funext i j
  ext x
  have hs := hA (coordAdjointCLM 𝕜 V j x) i
  have hsingle : HasSum (fun k ↦ A i k ((coordAdjointCLM 𝕜 V j x) k)) (A i j x) := by
    convert hasSum_ite_eq j (A i j x) using 1
    ext k
    by_cases hkj : k = j
    · subst hkj; simp
    · simp [hkj]
  exact hsingle.unique hs |>.trans (opMatrixEntry_apply Q i j x).symm

/-- Existence-and-uniqueness formulation of Proposition `LemmaBounded2`. -/
theorem existsUnique_opMatrixEntry (Q : lp V 2 →L[𝕜] lp W 2) :
    ∃! A : ∀ i j, V j →L[𝕜] W i,
      ∀ (f : lp V 2) (i : I), HasSum (fun j ↦ A i j (f j)) (Q f i) :=
  ⟨opMatrixEntry Q, hasSum_opMatrixEntry Q, fun _ hA ↦ opMatrixEntry_unique hA⟩

/-- Two operators between `lp V 2` and `lp W 2` are equal iff their canonical matrices agree. -/
theorem ext_opMatrixEntry {Q₁ Q₂ : lp V 2 →L[𝕜] lp W 2}
    (h : opMatrixEntry Q₁ = opMatrixEntry Q₂) : Q₁ = Q₂ := by
  ext f i
  rw [← tsum_opMatrixEntry Q₁ f i, ← tsum_opMatrixEntry Q₂ f i, h]

/-- Matrix multiplication identity for composition:
`HasSum (fun j ↦ opMatrixEntry Q₁ i j (opMatrixEntry Q₂ j k x))` has limit
`opMatrixEntry (Q₁.comp Q₂) i k x`. -/
theorem hasSum_opMatrixEntry_comp {K : Type*} {U : K → Type*}
    [∀ k, NormedAddCommGroup (U k)] [∀ k, InnerProductSpace 𝕜 (U k)]
    (Q₁ : lp W 2 →L[𝕜] lp U 2) (Q₂ : lp V 2 →L[𝕜] lp W 2) (i : K) (k : J) (x : V k) :
    HasSum (fun j ↦ opMatrixEntry Q₁ i j (opMatrixEntry Q₂ j k x))
      (opMatrixEntry (Q₁.comp Q₂) i k x) := by
  simpa [opMatrixEntry_apply] using hasSum_opMatrixEntry Q₁ (Q₂ (coordAdjointCLM 𝕜 V k x)) i

/-! #### Finite-Subset Projections and Proposition `LemmaBounded` -/

section FinsetProj
variable (𝕜 V)

/-- Orthogonal projection `P_s^V : lp V 2 →L[𝕜] lp V 2` onto the finite subset of coordinates
`s : Finset J`. -/
def finsetProjCLM (s : Finset J) : lp V 2 →L[𝕜] lp V 2 := by
  classical
  exact lp.mapCLM 2 (fun j ↦ if j ∈ s then ContinuousLinearMap.id 𝕜 (V j) else 0)
    zero_le_one fun j ↦ by
      split_ifs
      · exact ContinuousLinearMap.norm_id_le
      · simp

/-- Coordinate evaluation of `finsetProjCLM 𝕜 V s f` inside `s`. -/
@[simp]
theorem finsetProjCLM_apply_mem (s : Finset J) (f : lp V 2) {j : J} (hj : j ∈ s) :
    finsetProjCLM 𝕜 V s f j = f j := by
  classical
  simp [finsetProjCLM, hj]

/-- Coordinate evaluation of `finsetProjCLM 𝕜 V s f` outside `s`. -/
@[simp]
theorem finsetProjCLM_apply_notMem (s : Finset J) (f : lp V 2) {j : J} (hj : j ∉ s) :
    finsetProjCLM 𝕜 V s f j = 0 := by
  classical
  simp [finsetProjCLM, hj]

variable {𝕜 V}

/-- Explicit finite-sum formula `finsetProjCLM 𝕜 V s = ∑ j ∈ s, coordProjCLM 𝕜 V j`. -/
theorem finsetProjCLM_eq_sum_coordProjCLM (s : Finset J) :
    finsetProjCLM 𝕜 V s = ∑ j ∈ s, coordProjCLM 𝕜 V j := by
  ext f i
  rw [FunLike.coe_sum, Finset.sum_apply, lp.coeFn_sum, Finset.sum_apply]
  by_cases hi : i ∈ s
  · rw [finsetProjCLM_apply_mem 𝕜 V s f hi,
      Finset.sum_eq_single_of_mem i hi fun j _ hji ↦ coordProjCLM_apply_ne 𝕜 V j f (Ne.symm hji),
      coordProjCLM_apply_self]
  · rw [finsetProjCLM_apply_notMem 𝕜 V s f hi, Finset.sum_eq_zero fun j hj ↦ ?_]
    exact coordProjCLM_apply_ne 𝕜 V j f fun h ↦ hi (h ▸ hj)

/-- `finsetProjCLM 𝕜 V s` has operator norm at most `1`. -/
theorem opNorm_finsetProjCLM_le (s : Finset J) : ‖finsetProjCLM 𝕜 V s‖ ≤ 1 := by
  classical
  simpa [finsetProjCLM] using
    lp.norm_mapCLM_le (E := V) (F := V) (𝕜 := 𝕜) 2
      (fun j ↦ if j ∈ s then ContinuousLinearMap.id 𝕜 (V j) else 0) zero_le_one fun j ↦ by
        split_ifs
        · exact ContinuousLinearMap.norm_id_le
        · simp

/-- `finsetProjCLM 𝕜 V s` is idempotent. -/
@[simp]
theorem isIdempotentElem_finsetProjCLM (s : Finset J) :
    IsIdempotentElem (finsetProjCLM 𝕜 V s) := by
  ext f j
  by_cases hj : j ∈ s <;> simp [hj]

/-- `finsetProjCLM 𝕜 V s` is symmetric. -/
theorem isSymmetric_finsetProjCLM (s : Finset J) :
    (finsetProjCLM 𝕜 V s : lp V 2 →ₗ[𝕜] lp V 2).IsSymmetric := by
  intro f g
  change ⟪finsetProjCLM 𝕜 V s f, g⟫_𝕜 = ⟪f, finsetProjCLM 𝕜 V s g⟫_𝕜
  simp only [lp.inner_eq_tsum]
  refine tsum_congr fun j ↦ ?_
  by_cases hj : j ∈ s <;> simp [hj]

/-- `finsetProjCLM 𝕜 V s` is self-adjoint when each `V j` is complete. -/
theorem isSelfAdjoint_finsetProjCLM [∀ j, CompleteSpace (V j)] (s : Finset J) :
    IsSelfAdjoint (finsetProjCLM 𝕜 V s) :=
  ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr (isSymmetric_finsetProjCLM s)

/-- The net `(finsetProjCLM 𝕜 V s f)_{s : Finset J}` converges to `f` in `lp V 2`. -/
theorem tendsto_finsetProjCLM (f : lp V 2) :
    Tendsto (fun s : Finset J ↦ finsetProjCLM 𝕜 V s f) atTop (𝓝 f) := by
  simp_rw [finsetProjCLM_eq_sum_coordProjCLM, sum_apply]
  exact hasSum_coordProjCLM (𝕜 := 𝕜) f

end FinsetProj

private lemma exists_norm_sum_le_of_summable {α E : Type*} [NormedAddCommGroup E]
    {g : α → E} (hg : Summable g) : ∃ C : ℝ, ∀ t : Finset α, ‖∑ j ∈ t, g j‖ ≤ C := by
  classical
  obtain ⟨a, ha⟩ := hg
  obtain ⟨t₀, ht₀⟩ := Metric.tendsto_atTop.mp ha 1 zero_lt_one
  refine ⟨(∑ j ∈ t₀, ‖g j‖) + 2, fun t ↦ ?_⟩
  have h0 : dist (∑ j ∈ t₀, g j) a < 1 := ht₀ t₀ le_rfl
  have h1 : dist (∑ j ∈ t₀ ∪ (t \ t₀), g j) a < 1 := ht₀ _ Finset.subset_union_left
  have hdisj_u : Disjoint t₀ (t \ t₀) := Finset.disjoint_sdiff
  have hsum_u : ∑ j ∈ t₀ ∪ (t \ t₀), g j = (∑ j ∈ t₀, g j) + ∑ j ∈ t \ t₀, g j :=
    Finset.sum_union hdisj_u
  have htail : ‖∑ j ∈ t \ t₀, g j‖ ≤ 2 := by
    have hdiff : ∑ j ∈ t \ t₀, g j = (∑ j ∈ t₀ ∪ (t \ t₀), g j - a) - (∑ j ∈ t₀, g j - a) := by
      rw [hsum_u]; abel
    rw [hdiff]
    refine (norm_sub_le _ _).trans ?_
    rw [← dist_eq_norm, ← dist_eq_norm]
    linarith
  have hdisj : Disjoint (t ∩ t₀) (t \ t₀) :=
    Finset.disjoint_left.mpr fun _ h1 h2 ↦
      (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2
  have hunion : (t ∩ t₀) ∪ (t \ t₀) = t := by
    ext x
    simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
    tauto
  have hsplit : ∑ j ∈ t, g j = (∑ j ∈ t ∩ t₀, g j) + ∑ j ∈ t \ t₀, g j := by
    rw [← Finset.sum_union hdisj, hunion]
  have hhead : ‖∑ j ∈ t ∩ t₀, g j‖ ≤ ∑ j ∈ t₀, ‖g j‖ :=
    (norm_sum_le _ _).trans
      (Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right fun _ _ _ ↦ norm_nonneg _)
  rw [hsplit]
  exact (norm_add_le _ _).trans (add_le_add hhead htail)

private lemma exists_clmOfMatrix_bound [∀ j, CompleteSpace (V j)]
    (Qij : ∀ i j, V j →L[𝕜] W i)
    (hsummable : ∀ (f : lp V 2) (i : I), Summable (fun j ↦ Qij i j (f j)))
    (hmem : ∀ f : lp V 2, Memℓp (fun i ↦ ∑' j, Qij i j (f j)) 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : lp V 2,
      ‖(⟨fun i ↦ ∑' j, Qij i j (f j), hmem f⟩ : lp W 2)‖ ≤ C * ‖f‖ := by
  classical
  have hrow : ∀ s : Finset I, ∃ Ts : lp V 2 →L[𝕜] lp W 2, ∀ f : lp V 2,
      Ts f = ∑ i ∈ s, coordAdjointCLM 𝕜 W i (∑' j, Qij i j (f j)) := by
    intro s
    let Tsub (t : Finset J) : lp V 2 →L[𝕜] lp W 2 :=
      ∑ i ∈ s, (coordAdjointCLM 𝕜 W i).comp (∑ j ∈ t, (Qij i j).comp (coordCLM 𝕜 V j))
    have hTsub_apply (t : Finset J) (f : lp V 2) :
        Tsub t f = ∑ i ∈ s, coordAdjointCLM 𝕜 W i (∑ j ∈ t, Qij i j (f j)) := by
      simp [Tsub]
    have hTsub_pt : ∀ f : lp V 2, ∃ C : ℝ, ∀ t : Finset J, ‖Tsub t f‖ ≤ C := by
      intro f
      choose C hC using fun i ↦ exists_norm_sum_le_of_summable (hsummable f i)
      refine ⟨Real.sqrt (∑ i ∈ s, (max (C i) 0) ^ 2), fun t ↦ ?_⟩
      rw [← Real.sqrt_sq (norm_nonneg (Tsub t f))]
      refine Real.sqrt_le_sqrt ?_
      rw [hTsub_apply, norm_sum_coordAdjointCLM_sq]
      exact Finset.sum_le_sum fun i _ ↦
        pow_le_pow_left₀ (norm_nonneg _) ((hC i t).trans (le_max_left _ _)) 2
    obtain ⟨Cs, hCs⟩ := banach_steinhaus hTsub_pt
    let Trow : lp V 2 →ₗ[𝕜] lp W 2 :=
      { toFun := fun f ↦ ∑ i ∈ s, coordAdjointCLM 𝕜 W i (∑' j, Qij i j (f j))
        map_add' := fun f g ↦ by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have hfg : (fun j ↦ Qij i j ((f + g) j)) = fun j ↦ Qij i j (f j) + Qij i j (g j) := by
            ext j; simp
          rw [hfg, (hsummable f i).tsum_add (hsummable g i), map_add]
        map_smul' := fun c f ↦ by
          rw [RingHom.id_apply, Finset.smul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have hcf : (fun j ↦ Qij i j ((c • f) j)) = fun j ↦ c • Qij i j (f j) := by
            ext j; simp
          rw [hcf, (hsummable f i).tsum_const_smul c, map_smul] }
    have hlim (f : lp V 2) : Tendsto (fun t : Finset J ↦ Tsub t f) atTop (𝓝 (Trow f)) := by
      simp_rw [hTsub_apply]
      change Tendsto (fun t : Finset J ↦ ∑ i ∈ s, coordAdjointCLM 𝕜 W i (∑ j ∈ t, Qij i j (f j)))
        atTop (𝓝 (∑ i ∈ s, coordAdjointCLM 𝕜 W i (∑' j, Qij i j (f j))))
      have hfin : ∀ u : Finset I,
          Tendsto (fun t : Finset J ↦ ∑ i ∈ u, coordAdjointCLM 𝕜 W i (∑ j ∈ t, Qij i j (f j)))
            atTop (𝓝 (∑ i ∈ u, coordAdjointCLM 𝕜 W i (∑' j, Qij i j (f j)))) := by
        intro u
        induction u using Finset.induction_on with
        | empty => simp
        | @insert i u hiu ih =>
          simp_rw [Finset.sum_insert hiu]
          exact ((coordAdjointCLM 𝕜 W i).continuous.continuousAt.tendsto.comp
            (hsummable f i).hasSum).add ih
      exact hfin s
    refine ⟨Trow.mkContinuous Cs fun f ↦ ?_, fun f ↦ rfl⟩
    exact le_of_tendsto (hlim f).norm (Eventually.of_forall fun t ↦
      (Tsub t).le_opNorm f |>.trans (mul_le_mul_of_nonneg_right (hCs t) (norm_nonneg f)))
  choose Ts hTs using hrow
  let Qfun : lp V 2 → lp W 2 := fun f ↦ ⟨fun i ↦ ∑' j, Qij i j (f j), hmem f⟩
  have hTs_pt : ∀ f : lp V 2, ∃ C : ℝ, ∀ s : Finset I, ‖Ts s f‖ ≤ C := by
    intro f
    refine ⟨‖Qfun f‖, fun s ↦ ?_⟩
    rw [← Real.sqrt_sq (norm_nonneg (Ts s f)), ← Real.sqrt_sq (norm_nonneg (Qfun f))]
    refine Real.sqrt_le_sqrt ?_
    rw [hTs s f, norm_sum_coordAdjointCLM_sq]
    simpa [Qfun, Real.rpow_two] using
      lp.sum_rpow_le_norm_rpow (p := 2) (by norm_num) (Qfun f) s
  obtain ⟨C, hC⟩ := banach_steinhaus hTs_pt
  refine ⟨max C 0, le_max_right _ _, fun f ↦ ?_⟩
  have hlim : Tendsto (fun s : Finset I ↦ Ts s f) atTop (𝓝 (Qfun f)) := by
    simp_rw [hTs]
    exact hasSum_coordAdjointCLM (𝕜 := 𝕜) (Qfun f)
  have hle : ‖Qfun f‖ ≤ C * ‖f‖ :=
    le_of_tendsto hlim.norm (Eventually.of_forall fun s ↦
      (Ts s).le_opNorm f |>.trans (mul_le_mul_of_nonneg_right (hC s) (norm_nonneg f)))
  exact hle.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg f))

/-- Bounded operator `lp V 2 →L[𝕜] lp W 2` constructed from an everywhere-defined operator
matrix `Qij` (`Proposition LemmaBounded`), proved via two applications of `banach_steinhaus` for
arbitrary index types `I` and `J`. -/
def clmOfMatrix [∀ j, CompleteSpace (V j)] (Qij : ∀ i j, V j →L[𝕜] W i)
    (hsummable : ∀ (f : lp V 2) (i : I), Summable (fun j ↦ Qij i j (f j)))
    (hmem : ∀ f : lp V 2, Memℓp (fun i ↦ ∑' j, Qij i j (f j)) 2) :
    lp V 2 →L[𝕜] lp W 2 :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ ⟨fun i ↦ ∑' j, Qij i j (f j), hmem f⟩
      map_add' := fun f g ↦ by
        ext i
        simpa only [lp.coeFn_add, Pi.add_apply, map_add] using
          (hsummable f i).tsum_add (hsummable g i)
      map_smul' := fun c f ↦ by
        ext i
        simpa only [RingHom.id_apply, lp.coeFn_smul, Pi.smul_apply, map_smul] using
          (hsummable f i).tsum_const_smul c }
    (Classical.choose (exists_clmOfMatrix_bound Qij hsummable hmem))
    (Classical.choose_spec (exists_clmOfMatrix_bound Qij hsummable hmem)).2

/-- Coordinate evaluation of `clmOfMatrix`. -/
@[simp]
theorem clmOfMatrix_apply [∀ j, CompleteSpace (V j)] (Qij : ∀ i j, V j →L[𝕜] W i)
    (hsummable : ∀ (f : lp V 2) (i : I), Summable (fun j ↦ Qij i j (f j)))
    (hmem : ∀ f : lp V 2, Memℓp (fun i ↦ ∑' j, Qij i j (f j)) 2)
    (f : lp V 2) (i : I) :
    clmOfMatrix Qij hsummable hmem f i = ∑' j, Qij i j (f j) := by rfl

/-- The canonical matrix of `clmOfMatrix Qij ...` recovers `Qij`. -/
@[simp]
theorem opMatrixEntry_clmOfMatrix [∀ j, CompleteSpace (V j)] (Qij : ∀ i j, V j →L[𝕜] W i)
    (hsummable : ∀ (f : lp V 2) (i : I), Summable (fun j ↦ Qij i j (f j)))
    (hmem : ∀ f : lp V 2, Memℓp (fun i ↦ ∑' j, Qij i j (f j)) 2) (i : I) (j : J) :
    opMatrixEntry (clmOfMatrix Qij hsummable hmem) i j = Qij i j := by
  classical
  ext x
  rw [opMatrixEntry_apply, clmOfMatrix_apply, tsum_eq_single j]
  · simp
  · intro k hkj
    simp [coordAdjointCLM_apply_ne 𝕜 V j x hkj]

/-- Proposition `LemmaBounded`: an operator matrix `(Qij)` defined everywhere on `lp V 2` with
values in `lp W 2` uniquely defines a bounded operator `Q : lp V 2 →L[𝕜] lp W 2`. -/
theorem existsUnique_clm_of_matrix [∀ j, CompleteSpace (V j)] (Qij : ∀ i j, V j →L[𝕜] W i)
    (hsummable : ∀ (f : lp V 2) (i : I), Summable (fun j ↦ Qij i j (f j)))
    (hmem : ∀ f : lp V 2, Memℓp (fun i ↦ ∑' j, Qij i j (f j)) 2) :
    ∃! Q : lp V 2 →L[𝕜] lp W 2,
      (∀ (f : lp V 2) (i : I), Q f i = ∑' j, Qij i j (f j)) ∧ opMatrixEntry Q = Qij := by
  refine ⟨clmOfMatrix Qij hsummable hmem,
    ⟨clmOfMatrix_apply Qij hsummable hmem,
      funext₂ (opMatrixEntry_clmOfMatrix Qij hsummable hmem)⟩,
    fun Q' ⟨hQ', _⟩ ↦ ?_⟩
  ext f i
  rw [hQ' f i, clmOfMatrix_apply]

end MatrixRepresentation

/-! ### Example `matrixDC`: Canonical Matrices of Fusion Analysis and Synthesis Operators -/

section UnitDirectSum

variable (𝕜 H : Type*) [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- Canonical linear isometric equivalence `lp (fun _ : Unit ↦ H) 2 ≃ₗᵢ[𝕜] H`. -/
def unitDirectSumEquiv : lp (fun _ : Unit ↦ H) 2 ≃ₗᵢ[𝕜] H where
  toFun := coordCLM 𝕜 (fun _ : Unit ↦ H) ()
  invFun := coordAdjointCLM 𝕜 (fun _ : Unit ↦ H) ()
  map_add' := map_add _
  map_smul' := map_smul _
  left_inv f := by ext ⟨⟩; simp
  right_inv x := by simp
  norm_map' f := by
    have h2 : ((2 : ℝ≥0∞).toReal : ℝ) = 2 := by norm_num
    have h := lp.norm_rpow_eq_tsum (p := 2) (by rw [h2]; positivity) f
    rw [h2, tsum_eq_single () fun u hu ↦ absurd (Subsingleton.elim u ()) hu] at h
    simp only [Real.rpow_two] at h
    change ‖coordCLM 𝕜 (fun _ : Unit ↦ H) () f‖ = ‖f‖
    rw [coordCLM_apply]
    nlinarith [norm_nonneg (f ()), norm_nonneg f]

section
variable {𝕜 H}

/-- Definitional equation for `unitDirectSumEquiv`. -/
theorem unitDirectSumEquiv_def :
    (unitDirectSumEquiv 𝕜 H : lp (fun _ : Unit ↦ H) 2 → H) =
      coordCLM 𝕜 (fun _ : Unit ↦ H) () := by rfl

/-- Forward evaluation of `unitDirectSumEquiv`. -/
@[simp]
theorem unitDirectSumEquiv_apply (f : lp (fun _ : Unit ↦ H) 2) :
    unitDirectSumEquiv 𝕜 H f = f () := by
  change coordCLM 𝕜 (fun _ : Unit ↦ H) () f = f ()
  simp

/-- Inverse evaluation of `unitDirectSumEquiv`. -/
@[simp]
theorem unitDirectSumEquiv_symm_apply (x : H) :
    (unitDirectSumEquiv 𝕜 H).symm x = coordAdjointCLM 𝕜 (fun _ : Unit ↦ H) () x := by rfl

end

end UnitDirectSum

section ExampleMatrixDC

variable {𝕜 H I : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

private lemma isGBessel_fusionGFamily_of_isBesselFusionSeq
    {V : I → Submodule 𝕜 H} [∀ i, (V i).HasOrthogonalProjection] {v : I → ℝ}
    (hV : IsBesselFusionSeq V v) :
    InnerProductSpace.IsGBessel (FusionFrame.fusionGFamily V v) := by
  obtain ⟨B, hB⟩ := isBesselFusionSeq_iff.mp hV
  exact (isBesselFusionSeqWithBound_iff.mp hB).2.2.isGBessel

/-- Example `matrixDC` (analysis coordinate form): for a Bessel fusion sequence `(V, v)`,
`coordCLM 𝕜 _ i ∘L fusionAnalysisCLM V v = (v i : 𝕜) • (V i).starProjection`. -/
theorem coordCLM_comp_fusionAnalysisCLM {V : I → Submodule 𝕜 H}
    [∀ i, (V i).HasOrthogonalProjection] {v : I → ℝ} (hV : IsBesselFusionSeq V v) (i : I) :
    (coordCLM 𝕜 (fun _ : I ↦ H) i).comp (fusionAnalysisCLM V v) =
      (v i : 𝕜) • (V i).starProjection := by
  have hg := isGBessel_fusionGFamily_of_isBesselFusionSeq hV
  ext x
  rw [comp_apply, coordCLM_apply, fusionAnalysisCLM_def,
    InnerProductSpace.gAnalysisCLM_apply hg x i, FusionFrame.fusionGFamily_apply]
  rfl

/-- Example `matrixDC` (matrix-entry form for `C_V`): under `unitDirectSumEquiv`, the `(i, ())`
matrix entry of `fusionAnalysisCLM V v` is `(v i : 𝕜) • (V i).starProjection`. -/
theorem opMatrixEntry_fusionAnalysisCLM {V : I → Submodule 𝕜 H}
    [∀ i, (V i).HasOrthogonalProjection] {v : I → ℝ} (hV : IsBesselFusionSeq V v) (i : I) :
    opMatrixEntry
      ((fusionAnalysisCLM V v).comp
        (unitDirectSumEquiv 𝕜 H : lp (fun _ : Unit ↦ H) 2 →L[𝕜] H)) i () =
      (v i : 𝕜) • (V i).starProjection := by
  ext x
  have h := DFunLike.congr_fun (coordCLM_comp_fusionAnalysisCLM hV i) x
  simpa [opMatrixEntry_apply] using h

section SynthesisMatrix
variable [CompleteSpace H]

/-- Example `matrixDC` (synthesis coordinate form): for a Bessel fusion sequence `(V, v)`,
`fusionSynthesisCLM V v ∘L coordAdjointCLM 𝕜 _ j = (v j : 𝕜) • (V j).starProjection`. -/
theorem fusionSynthesisCLM_comp_coordAdjointCLM {V : I → Submodule 𝕜 H}
    [∀ i, (V i).HasOrthogonalProjection] {v : I → ℝ} (hV : IsBesselFusionSeq V v) (j : I) :
    (fusionSynthesisCLM V v).comp (coordAdjointCLM 𝕜 (fun _ : I ↦ H) j) =
      (v j : 𝕜) • (V j).starProjection := by
  have hg := isGBessel_fusionGFamily_of_isBesselFusionSeq hV
  ext x
  have hs := InnerProductSpace.hasSum_gSynthesisCLM hg (coordAdjointCLM 𝕜 (fun _ : I ↦ H) j x)
  rw [← fusionSynthesisCLM_def] at hs
  have hadj :
      (FusionFrame.fusionGFamily V v j).adjoint = (v j : 𝕜) • (V j).starProjection := by
    rw [FusionFrame.fusionGFamily_def, map_smulₛₗ ContinuousLinearMap.adjoint,
      RCLike.conj_ofReal, (isSelfAdjoint_starProjection (V j)).adjoint_eq]
  have hs' : HasSum (fun i ↦ (FusionFrame.fusionGFamily V v i).adjoint
      ((coordAdjointCLM 𝕜 (fun _ : I ↦ H) j x) i))
      ((v j : 𝕜) • (V j).starProjection x) := by
    classical
    convert hasSum_ite_eq j ((v j : 𝕜) • (V j).starProjection x) using 1
    ext i
    by_cases hij : i = j
    · subst hij; simp [hadj]
    · simp [hij]
  exact hs.unique hs'

/-- Example `matrixDC` (matrix-entry form for `D_V`): under `unitDirectSumEquiv`, the `((), j)`
matrix entry of `fusionSynthesisCLM V v` is `(v j : 𝕜) • (V j).starProjection`. -/
theorem opMatrixEntry_fusionSynthesisCLM {V : I → Submodule 𝕜 H}
    [∀ i, (V i).HasOrthogonalProjection] {v : I → ℝ} (hV : IsBesselFusionSeq V v) (j : I) :
    opMatrixEntry
      (((unitDirectSumEquiv 𝕜 H).symm : H →L[𝕜] lp (fun _ : Unit ↦ H) 2).comp
        (fusionSynthesisCLM V v)) () j =
      (v j : 𝕜) • (V j).starProjection := by
  ext x
  have h := DFunLike.congr_fun (fusionSynthesisCLM_comp_coordAdjointCLM hV j) x
  simpa [opMatrixEntry_apply] using h

end SynthesisMatrix

end ExampleMatrixDC

/-! ### Block-Diagonal and Component-Preserving Operators (`blockdiagonalbounded`,
`blockdiagonallem`) -/

section BlockDiagonalOperators

variable {𝕜 I : Type*} [RCLike 𝕜]
  {V : I → Type*} [∀ i, NormedAddCommGroup (V i)] [∀ i, InnerProductSpace 𝕜 (V i)]
  {W : I → Type*} [∀ i, NormedAddCommGroup (W i)] [∀ i, InnerProductSpace 𝕜 (W i)]

/-- Bounded block-diagonal operator `⨁_{i ∈ I} Q_i : lp V 2 →L[𝕜] lp W 2` built from a
uniformly bounded family `Q : ∀ i, V i →L[𝕜] W i`. -/
def blockDiagCLM (Q : ∀ i, V i →L[𝕜] W i) (hQ : BddAbove (Set.range fun i ↦ ‖Q i‖)) :
    lp V 2 →L[𝕜] lp W 2 :=
  lp.mapCLM 2 Q (Real.iSup_nonneg fun i ↦ norm_nonneg (Q i)) fun i ↦ le_ciSup hQ i

/-- Coordinate evaluation `(blockDiagCLM Q hQ f) i = Q i (f i)`. -/
@[simp]
theorem blockDiagCLM_apply (Q : ∀ i, V i →L[𝕜] W i)
    (hQ : BddAbove (Set.range fun i ↦ ‖Q i‖)) (f : lp V 2) (i : I) :
    blockDiagCLM Q hQ f i = Q i (f i) := by rfl

/-- Characterization of equality to `blockDiagCLM Q hQ` by coordinate action. -/
theorem blockDiagCLM_eq_iff (T : lp V 2 →L[𝕜] lp W 2) (Q : ∀ i, V i →L[𝕜] W i)
    (hQ : BddAbove (Set.range fun i ↦ ‖Q i‖)) :
    T = blockDiagCLM Q hQ ↔ ∀ (f : lp V 2) (i : I), T f i = Q i (f i) :=
  ⟨fun h f i ↦ by rw [h, blockDiagCLM_apply], fun h ↦ by ext f i; exact h f i⟩

/-- Diagonal matrix entry `opMatrixEntry (blockDiagCLM Q hQ) i i = Q i`. -/
@[simp]
theorem opMatrixEntry_blockDiagCLM_self (Q : ∀ i, V i →L[𝕜] W i)
    (hQ : BddAbove (Set.range fun i ↦ ‖Q i‖)) (i : I) :
    opMatrixEntry (blockDiagCLM Q hQ) i i = Q i := by
  ext x; simp

/-- Off-diagonal matrix entry `opMatrixEntry (blockDiagCLM Q hQ) i j = 0` for `i ≠ j`. -/
@[simp]
theorem opMatrixEntry_blockDiagCLM_ne (Q : ∀ i, V i →L[𝕜] W i)
    (hQ : BddAbove (Set.range fun i ↦ ‖Q i‖)) {i j : I} (hij : i ≠ j) :
    opMatrixEntry (blockDiagCLM Q hQ) i j = 0 := by
  ext x; simp [hij]

/-- Every `blockDiagCLM Q hQ` is block-diagonal. -/
theorem isBlockDiagOp_blockDiagCLM (Q : ∀ i, V i →L[𝕜] W i)
    (hQ : BddAbove (Set.range fun i ↦ ‖Q i‖)) : IsBlockDiagOp (blockDiagCLM Q hQ) :=
  isBlockDiagOp_iff.mpr fun _ _ hij ↦ opMatrixEntry_blockDiagCLM_ne Q hQ hij

/-- `blockDiagCLM Q hQ` is component preserving iff each `Q i` is surjective. -/
theorem isCompPreservingOp_blockDiagCLM_iff (Q : ∀ i, V i →L[𝕜] W i)
    (hQ : BddAbove (Set.range fun i ↦ ‖Q i‖)) :
    IsCompPreservingOp (blockDiagCLM Q hQ) ↔ ∀ i, Function.Surjective (Q i) := by
  rw [isCompPreservingOp_iff, and_iff_right (isBlockDiagOp_blockDiagCLM Q hQ)]
  simp

/-- Congruence of `blockDiagCLM` when the operator family changes without changing values. -/
theorem blockDiagCLM_congr {Q₁ Q₂ : ∀ i, V i →L[𝕜] W i} (h : Q₁ = Q₂)
    (hQ₁ : BddAbove (Set.range fun i ↦ ‖Q₁ i‖)) (hQ₂ : BddAbove (Set.range fun i ↦ ‖Q₂ i‖)) :
    blockDiagCLM Q₁ hQ₁ = blockDiagCLM Q₂ hQ₂ := by
  subst h; ext f i; rfl

/-- Composition of block-diagonal operators is block-diagonal. -/
theorem blockDiagCLM_comp {U : I → Type*} [∀ i, NormedAddCommGroup (U i)]
    [∀ i, InnerProductSpace 𝕜 (U i)]
    (Q₁ : ∀ i, W i →L[𝕜] U i) (hQ₁ : BddAbove (Set.range fun i ↦ ‖Q₁ i‖))
    (Q₂ : ∀ i, V i →L[𝕜] W i) (hQ₂ : BddAbove (Set.range fun i ↦ ‖Q₂ i‖))
    (hQ : BddAbove (Set.range fun i ↦ ‖Q₁ i ∘L Q₂ i‖)) :
    (blockDiagCLM Q₁ hQ₁).comp (blockDiagCLM Q₂ hQ₂) =
      blockDiagCLM (fun i ↦ Q₁ i ∘L Q₂ i) hQ := by
  ext f i; simp

/-- Lemma `blockdiagonalbounded` (operator norm formula): `‖blockDiagCLM Q hQ‖ = ⨆ i, ‖Q i‖`. -/
theorem norm_blockDiagCLM (Q : ∀ i, V i →L[𝕜] W i)
    (hQ : BddAbove (Set.range fun i ↦ ‖Q i‖)) :
    ‖blockDiagCLM Q hQ‖ = ⨆ i, ‖Q i‖ :=
  lp.norm_mapCLM Q (Real.iSup_nonneg fun i ↦ norm_nonneg (Q i)) fun i ↦ le_ciSup hQ i

/-- Lemma `blockdiagonalbounded` (`sSup` form):
`‖blockDiagCLM Q hQ‖ = sSup (Set.range fun i ↦ ‖Q i‖)`. -/
theorem norm_blockDiagCLM_eq_sSup (Q : ∀ i, V i →L[𝕜] W i)
    (hQ : BddAbove (Set.range fun i ↦ ‖Q i‖)) :
    ‖blockDiagCLM Q hQ‖ = sSup (Set.range fun i ↦ ‖Q i‖) :=
  norm_blockDiagCLM Q hQ

/-- Lemma `blockdiagonalbounded` (boundedness characterization via operator existence):
a family `(Q i)` defines a bounded operator `T : lp V 2 →L[𝕜] lp W 2` via `T f i = Q i (f i)`
if and only if `BddAbove (Set.range fun i ↦ ‖Q i‖)`. -/
theorem exists_blockDiagCLM_iff_bddAbove (Q : ∀ i, V i →L[𝕜] W i) :
    (∃ T : lp V 2 →L[𝕜] lp W 2, ∀ (f : lp V 2) (i : I), T f i = Q i (f i)) ↔
      BddAbove (Set.range fun i ↦ ‖Q i‖) := by
  refine ⟨fun ⟨T, hT⟩ ↦ ⟨‖T‖, ?_⟩, fun hQ ↦ ⟨blockDiagCLM Q hQ, blockDiagCLM_apply Q hQ⟩⟩
  rintro _ ⟨i, rfl⟩
  refine (Q i).opNorm_le_bound (norm_nonneg T) fun x ↦ ?_
  calc ‖Q i x‖ = ‖T (coordAdjointCLM 𝕜 V i x) i‖ := by rw [hT, coordAdjointCLM_apply_self]
    _ ≤ ‖T (coordAdjointCLM 𝕜 V i x)‖ := lp.norm_apply_le_norm (by norm_num) _ i
    _ ≤ ‖T‖ * ‖coordAdjointCLM 𝕜 V i x‖ := T.le_opNorm _
    _ = ‖T‖ * ‖x‖ := by rw [norm_coordAdjointCLM_apply]

/-- Lemma `blockdiagonalbounded` (domain characterization on Hilbert spaces):
`∀ f : lp V 2, Memℓp (fun i ↦ Q i (f i)) 2` if and only if
`BddAbove (Set.range fun i ↦ ‖Q i‖)`. -/
theorem memℓp_blockDiag_iff_bddAbove [∀ i, CompleteSpace (V i)] (Q : ∀ i, V i →L[𝕜] W i) :
    (∀ f : lp V 2, Memℓp (fun i ↦ Q i (f i)) 2) ↔ BddAbove (Set.range fun i ↦ ‖Q i‖) := by
  classical
  refine ⟨fun hmem ↦ ?_, fun hQ f ↦ (blockDiagCLM Q hQ f).2⟩
  let Qlin : lp V 2 →ₗ[𝕜] lp W 2 :=
    { toFun := fun f ↦ ⟨fun i ↦ Q i (f i), hmem f⟩
      map_add' := fun f g ↦ by ext i; simp only [lp.coeFn_add, Pi.add_apply, map_add]
      map_smul' := fun c f ↦ by
        ext i; simp only [RingHom.id_apply, lp.coeFn_smul, Pi.smul_apply, map_smul] }
  let Ts (i : I) : lp V 2 →L[𝕜] lp W 2 :=
    (coordAdjointCLM 𝕜 W i).comp ((Q i).comp (coordCLM 𝕜 V i))
  have hpt : ∀ f : lp V 2, ∃ C : ℝ, ∀ i : I, ‖Ts i f‖ ≤ C := fun f ↦
    ⟨‖Qlin f‖, fun i ↦ by
      have hTs_eq : Ts i f = coordAdjointCLM 𝕜 W i (Q i (f i)) := by simp [Ts]
      rw [hTs_eq, norm_coordAdjointCLM_apply]
      exact lp.norm_apply_le_norm (by norm_num) (Qlin f) i⟩
  obtain ⟨C, hC⟩ := banach_steinhaus hpt
  refine ⟨C, ?_⟩
  rintro _ ⟨i, rfl⟩
  refine (Q i).opNorm_le_bound ((norm_nonneg (Ts i)).trans (hC i)) fun x ↦ ?_
  calc ‖Q i x‖ = ‖Ts i (coordAdjointCLM 𝕜 V i x)‖ := by simp [Ts, norm_coordAdjointCLM_apply]
    _ ≤ ‖Ts i‖ * ‖coordAdjointCLM 𝕜 V i x‖ := (Ts i).le_opNorm _
    _ ≤ C * ‖x‖ := by
      rw [norm_coordAdjointCLM_apply]
      exact mul_le_mul_of_nonneg_right (hC i) (norm_nonneg x)

/-- Characterization of block-diagonal operators: `IsBlockDiagOp T` holds iff `T` is of the
form `blockDiagCLM Q hQ`. -/
theorem isBlockDiagOp_iff_exists_blockDiagCLM (T : lp V 2 →L[𝕜] lp W 2) :
    IsBlockDiagOp T ↔
      ∃ (Q : ∀ i, V i →L[𝕜] W i) (hQ : BddAbove (Set.range fun i ↦ ‖Q i‖)),
        T = blockDiagCLM Q hQ := by
  refine ⟨fun hT ↦ ?_, fun ⟨Q, hQ, hTQ⟩ ↦ hTQ ▸ isBlockDiagOp_blockDiagCLM Q hQ⟩
  have hQ : BddAbove (Set.range fun i ↦ ‖opMatrixEntry T i i‖) := by
    refine ⟨‖T‖, ?_⟩
    rintro _ ⟨i, rfl⟩
    exact opNorm_opMatrixEntry_le T i i
  refine ⟨fun i ↦ opMatrixEntry T i i, hQ, ?_⟩
  ext f i
  rw [blockDiagCLM_apply, ← tsum_opMatrixEntry T f i, tsum_eq_single i]
  intro j hji
  rw [isBlockDiagOp_iff.mp hT i j hji.symm, zero_apply]

section AdjointRemark
variable [∀ i, CompleteSpace (V i)] [∀ i, CompleteSpace (W i)]

/-- Uniform norm boundedness is preserved under taking fiberwise adjoints. -/
theorem bddAbove_norm_adjoint {Q : ∀ i, V i →L[𝕜] W i}
    (hQ : BddAbove (Set.range fun i ↦ ‖Q i‖)) :
    BddAbove (Set.range fun i ↦ ‖(Q i).adjoint‖) := by
  obtain ⟨C, hC⟩ := hQ
  refine ⟨C, ?_⟩
  rintro _ ⟨i, rfl⟩
  dsimp only
  rw [LinearIsometryEquiv.norm_map]
  exact hC ⟨i, rfl⟩

/-- The adjoint of `blockDiagCLM Q hQ` is the block-diagonal operator
`blockDiagCLM (fun i ↦ (Q i).adjoint) ...`. -/
@[simp]
theorem adjoint_blockDiagCLM (Q : ∀ i, V i →L[𝕜] W i)
    (hQ : BddAbove (Set.range fun i ↦ ‖Q i‖)) :
    (blockDiagCLM Q hQ).adjoint =
      blockDiagCLM (fun i ↦ (Q i).adjoint) (bddAbove_norm_adjoint hQ) :=
  lp.adjoint_mapCLM Q (Real.iSup_nonneg fun i ↦ norm_nonneg (Q i)) (fun i ↦ le_ciSup hQ i)
    (Real.iSup_nonneg fun i ↦ norm_nonneg ((Q i).adjoint))
    (fun i ↦ le_ciSup (bddAbove_norm_adjoint hQ) i)

/-- The adjoint of a bounded operator is block-diagonal iff the operator itself is
block-diagonal. -/
theorem isBlockDiagOp_adjoint_iff (T : lp V 2 →L[𝕜] lp W 2) :
    IsBlockDiagOp T.adjoint ↔ IsBlockDiagOp T := by
  simp only [isBlockDiagOp_iff, ← adjoint_opMatrixEntry]
  refine ⟨fun h i j hij ↦ ?_, fun h i j hij ↦ ?_⟩
  · have h0 := h j i hij.symm
    have h1 := congr_arg ContinuousLinearMap.adjoint h0
    simpa only [ContinuousLinearMap.adjoint_adjoint, map_zero] using h1
  · rw [h j i hij.symm, map_zero]

end AdjointRemark

section BlockDiagonalLem
variable (Q : lp V 2 →L[𝕜] lp W 2)

/-- Lemma `blockdiagonallem` ((i) ↔ (ii)): `Q` is block-diagonal iff `Q` intertwines
`coordProjCLM 𝕜 V k` and `coordProjCLM 𝕜 W k` for all `k : I`. -/
theorem isBlockDiagOp_iff_comm_coordProjCLM :
    IsBlockDiagOp Q ↔ ∀ k : I, Q.comp (coordProjCLM 𝕜 V k) = (coordProjCLM 𝕜 W k).comp Q := by
  rw [isBlockDiagOp_iff]
  refine ⟨fun hQ k ↦ ?_, fun hcomm i j hij ↦ ?_⟩
  · ext f i
    rw [comp_apply, comp_apply, coordProjCLM_apply_eq_coordAdjointCLM, ← opMatrixEntry_apply]
    by_cases hik : i = k
    · subst hik
      rw [coordProjCLM_apply_self, ← tsum_opMatrixEntry Q f i, tsum_eq_single i]
      intro j hji
      rw [hQ i j hji.symm, zero_apply]
    · rw [coordProjCLM_apply_ne 𝕜 W k (Q f) hik, hQ i k hik, zero_apply]
  · ext x
    have hproj : coordProjCLM 𝕜 V j (coordAdjointCLM 𝕜 V j x) = coordAdjointCLM 𝕜 V j x := by
      ext k
      by_cases hk : k = j
      · subst hk; rw [coordProjCLM_apply_self, coordAdjointCLM_apply_self]
      · rw [coordProjCLM_apply_ne 𝕜 V j _ hk, coordAdjointCLM_apply_ne 𝕜 V j _ hk]
    have h := congrArg (fun g : lp W 2 ↦ g i)
      (DFunLike.congr_fun (hcomm j) (coordAdjointCLM 𝕜 V j x))
    rw [comp_apply, comp_apply, hproj, coordProjCLM_apply_ne 𝕜 W j _ hij] at h
    rw [opMatrixEntry_apply, zero_apply]
    exact h

/-- Lemma `blockdiagonallem` ((i) ↔ (iii)): `Q` is block-diagonal iff
`Q (M_{V, k} K_V^2) ⊆ M_{W, k} K_W^2` for all `k : I`. -/
theorem isBlockDiagOp_iff_range_comp_coordProjCLM_le :
    IsBlockDiagOp Q ↔
      ∀ k : I,
        LinearMap.range (Q.comp (coordProjCLM 𝕜 V k)).toLinearMap ≤
          LinearMap.range (coordProjCLM 𝕜 W k).toLinearMap := by
  refine ⟨fun hQ k _ ⟨f, hf⟩ ↦ ?_, fun hle ↦ isBlockDiagOp_iff.mpr fun i j hij ↦ ?_⟩
  · have hcomm := (isBlockDiagOp_iff_comm_coordProjCLM Q).mp hQ k
    refine ⟨Q f, ?_⟩
    rw [ContinuousLinearMap.coe_coe] at hf ⊢
    rw [← comp_apply, ← hcomm, comp_apply]
    exact hf
  · ext x
    have hproj : coordProjCLM 𝕜 V j (coordAdjointCLM 𝕜 V j x) = coordAdjointCLM 𝕜 V j x := by
      ext k
      by_cases hk : k = j
      · subst hk; rw [coordProjCLM_apply_self, coordAdjointCLM_apply_self]
      · rw [coordProjCLM_apply_ne 𝕜 V j _ hk, coordAdjointCLM_apply_ne 𝕜 V j _ hk]
    have hmem : Q (coordAdjointCLM 𝕜 V j x) ∈
        LinearMap.range (Q.comp (coordProjCLM 𝕜 V j)).toLinearMap :=
      ⟨coordAdjointCLM 𝕜 V j x, by rw [ContinuousLinearMap.coe_coe, comp_apply, hproj]⟩
    have hr := (mem_range_coordProjCLM_iff j).mp (hle j hmem) i hij
    simpa [opMatrixEntry_apply] using hr

/-- Lemma `blockdiagonallem` ((i), (ii), (iii) TFAE). -/
theorem isBlockDiagOp_tfae :
    List.TFAE
      [IsBlockDiagOp Q,
       ∀ k : I, Q.comp (coordProjCLM 𝕜 V k) = (coordProjCLM 𝕜 W k).comp Q,
       ∀ k : I,
         LinearMap.range (Q.comp (coordProjCLM 𝕜 V k)).toLinearMap ≤
           LinearMap.range (coordProjCLM 𝕜 W k).toLinearMap] := by
  tfae_have 1 ↔ 2 := isBlockDiagOp_iff_comm_coordProjCLM Q
  tfae_have 1 ↔ 3 := isBlockDiagOp_iff_range_comp_coordProjCLM_le Q
  tfae_finish

/-- Lemma `blockdiagonallem` ((iv) ↔ (v)): `Q` is component preserving iff
`Q (M_{V, k} K_V^2) = M_{W, k} K_W^2` for all `k : I`. -/
theorem isCompPreservingOp_iff_range_comp_coordProjCLM_eq :
    IsCompPreservingOp Q ↔
      ∀ k : I,
        LinearMap.range (Q.comp (coordProjCLM 𝕜 V k)).toLinearMap =
          LinearMap.range (coordProjCLM 𝕜 W k).toLinearMap := by
  rw [isCompPreservingOp_iff]
  refine ⟨fun ⟨hbd, hsurj⟩ k ↦ le_antisymm ?_ ?_, fun heq ↦ ⟨?_, fun k w ↦ ?_⟩⟩
  · exact (isBlockDiagOp_iff_range_comp_coordProjCLM_le Q).mp hbd k
  · rintro y ⟨g, rfl⟩
    obtain ⟨x, hx⟩ := hsurj k (g k)
    refine ⟨coordAdjointCLM 𝕜 V k x, ?_⟩
    change (Q.comp (coordProjCLM 𝕜 V k)) (coordAdjointCLM 𝕜 V k x) = coordProjCLM 𝕜 W k g
    rw [comp_apply, coordProjCLM_apply_eq_coordAdjointCLM, coordAdjointCLM_apply_self]
    ext i
    by_cases hik : i = k
    · subst hik
      rw [← opMatrixEntry_apply, hx, coordProjCLM_apply_self]
    · rw [← opMatrixEntry_apply, isBlockDiagOp_iff.mp hbd i k hik,
        zero_apply, coordProjCLM_apply_ne 𝕜 W k g hik]
  · exact (isBlockDiagOp_iff_range_comp_coordProjCLM_le Q).mpr fun k ↦ (heq k).le
  · have hy : coordAdjointCLM 𝕜 W k w ∈ LinearMap.range (coordProjCLM 𝕜 W k).toLinearMap :=
      ⟨coordAdjointCLM 𝕜 W k w, by
        change coordProjCLM 𝕜 W k (coordAdjointCLM 𝕜 W k w) = coordAdjointCLM 𝕜 W k w
        rw [coordProjCLM_apply_eq_coordAdjointCLM, coordAdjointCLM_apply_self]⟩
    rw [← heq k] at hy
    obtain ⟨f, hf⟩ := hy
    refine ⟨f k, ?_⟩
    have hfk : (Q (coordProjCLM 𝕜 V k f)) k = (coordAdjointCLM 𝕜 W k w) k :=
      congrArg (fun g : lp W 2 ↦ g k) hf
    rw [opMatrixEntry_apply, ← coordProjCLM_apply_eq_coordAdjointCLM, hfk,
      coordAdjointCLM_apply_self]

end BlockDiagonalLem

end BlockDiagonalOperators

end Papers.arxiv_2303_01202
