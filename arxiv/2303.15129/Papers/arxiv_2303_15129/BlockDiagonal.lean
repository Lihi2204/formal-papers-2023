module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lukas Köhldorfer, Peter Balazs, "On the
   relation of the frame-related operators of fusion frame systems", arXiv:2303.15129 (v1),
   https://arxiv.org/abs/2303.15129v1, DOI: https://doi.org/10.1007/s43670-023-00049-7. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.InnerProductSpace.MoorePenrose
public import TauCeti.Analysis.InnerProductSpace.HilbertSum
import Mathlib.Analysis.PSeries
import Mathlib.NumberTheory.ZetaValues

/-!
# Bounded Block Diagonal Operators on Hilbert Direct Sums

Formalization of Section 3 of Lukas Köhldorfer and Peter Balazs, *On the
relation of the frame-related operators of fusion frame systems*, `arXiv:2303.15129v1`
(`main_arxiv.tex`, lines 360–597). All results are proved under
standard Lean axioms over an arbitrary `RCLike` scalar field `𝕜` and arbitrary index type `ι`.

## Main declarations

* Subspace direct sums: `completeSpace_lp_iff`, `directSumSubmodule`, `directSumSubmodule_def`,
  `mem_directSumSubmodule_iff`, `isClosed_directSumSubmodule_iff`, `orthogonal_directSumSubmodule`.
* Completely bounded and component-preserving families: `IsCompletelyBounded`,
  `IsComponentPreserving`, `blockDiagCLM`, `norm_blockDiagCLM`,
  `exists_blockDiagCLM_iff_isCompletelyBounded`, `memℓp_apply_iff_isCompletelyBounded`.
* Algebraic laws, range/kernel, Moore–Penrose pseudoinverses, and invertibility:
  `adjoint_blockDiagCLM`, `isSelfAdjoint_blockDiagCLM_iff`, `blockDiagCLM_comp`,
  `boundedBelow_blockDiagCLM_iff`, `boundedBelow_blockDiagCLM_iff_of_pos`, `ker_blockDiagCLM`,
  `range_blockDiagCLM_le`, `range_blockDiagCLM_eq_of_finite`, `range_blockDiagCLM_of_isClosed`,
  `isClosed_range_of_isClosed_range_blockDiagCLM`, `moorePenrose_blockDiagCLM`,
  `isClosed_range_blockDiagCLM_moorePenrose`, `injective_blockDiagCLM_iff`,
  `surjective_of_surjective_blockDiagCLM`, `surjective_blockDiagCLM_of_surjective`,
  `bijective_of_bijective_blockDiagCLM`, `isCompletelyBounded_symm_of_bijective_blockDiagCLM`,
  `blockDiagCLM_symm_of_bijective`, `blockDiagCLE`, `bijective_blockDiagCLM_of_bijective`.
* Scaling counterexample: `invSqrtScale`, `isCompletelyBounded_invSqrtScale`,
  `bijective_invSqrtScale`, `exists_mem_directSumSubmodule_range_not_mem_range_invSqrtScale`,
  `not_surjective_blockDiagCLM_invSqrtScale`, `norm_moorePenrose_invSqrtScale`,
  `not_isCompletelyBounded_moorePenrose_invSqrtScale`.

## Source correspondence

Cites `main_arxiv.tex` (Section 3 `\label{sec3}`):
* Lines 382–384 (`\label{HDS}`–`\label{norm2}`): `completeSpace_lp_iff`.
* Corollary 3.1: `directSumSubmodule`, `isClosed_directSumSubmodule_iff`.
* Lemma 3.2: `orthogonal_directSumSubmodule`.
* Lemma 3.3: `IsCompletelyBounded`, `IsComponentPreserving`,
  `blockDiagCLM`, `norm_blockDiagCLM`, `exists_blockDiagCLM_iff_isCompletelyBounded`,
  `memℓp_apply_iff_isCompletelyBounded`.
* Lemma 3.4: `adjoint_blockDiagCLM`, `isSelfAdjoint_blockDiagCLM_iff`,
  `blockDiagCLM_comp`, `boundedBelow_blockDiagCLM_iff`, `boundedBelow_blockDiagCLM_iff_of_pos`.
* Lemma 3.5:
  `ker_blockDiagCLM`, `range_blockDiagCLM_le`, `range_blockDiagCLM_eq_of_finite`.
* Proposition 3.6: `range_blockDiagCLM_of_isClosed`,
  `isClosed_range_of_isClosed_range_blockDiagCLM`.
* Proposition 3.7: `moorePenrose_blockDiagCLM`,
  `isClosed_range_blockDiagCLM_moorePenrose`.
* Proposition 3.8: `injective_blockDiagCLM_iff`,
  `surjective_of_surjective_blockDiagCLM`, `surjective_blockDiagCLM_of_surjective`,
  `bijective_of_bijective_blockDiagCLM`, `blockDiagCLM_symm_of_bijective`, `blockDiagCLE`,
  `bijective_blockDiagCLM_of_bijective`.
* Example 3.9: `invSqrtScale`, `isCompletelyBounded_invSqrtScale`,
  `bijective_invSqrtScale`, `exists_mem_directSumSubmodule_range_not_mem_range_invSqrtScale`,
  `not_surjective_blockDiagCLM_invSqrtScale`, `norm_moorePenrose_invSqrtScale`,
  `not_isCompletelyBounded_moorePenrose_invSqrtScale`.

## Formalization Notes

None. Note that `moorePenrose_blockDiagCLM` proves `(⊕ Oᵢ)⁺ = ⊕ (Oᵢ⁺)` without assuming closed
range of `⊕ (Oᵢ⁺)`, and `isClosed_range_blockDiagCLM_moorePenrose` derives closed range of
`⊕ (Oᵢ⁺)` automatically.
-/

public section

open Filter
open scoped ENNReal InnerProduct InnerProductSpace lp Topology

namespace Papers.arxiv_2303_15129

/-! ### Subspace direct sums and orthogonality -/

section DirectSumSubmodule

/-- An `ℓ²` direct sum `lp V 2` is complete iff every coordinate space `V i` is complete. -/
theorem completeSpace_lp_iff {ι : Type*} (V : ι → Type*) [∀ i, NormedAddCommGroup (V i)] :
    CompleteSpace (lp V 2) ↔ ∀ i, CompleteSpace (V i) := by
  classical
  refine ⟨fun _ i ↦ Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_, fun _ ↦ inferInstance⟩
  obtain ⟨f, hf⟩ := cauchySeq_tendsto_of_complete
    ((lp.isometry_single (E := V) (p := 2) i).uniformContinuous.comp_cauchySeq hu)
  refine ⟨f i, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hf ε hε
  refine ⟨N, fun n hn ↦ lt_of_le_of_lt ?_ (hN n hn)⟩
  simpa [dist_eq_norm, lp.single_apply_self] using
    lp.norm_apply_le_norm (by simp) (lp.single (E := V) 2 i (u n) - f) i

variable {ι 𝕜 : Type*} [RCLike 𝕜] {V : ι → Type*}
  [∀ i, NormedAddCommGroup (V i)] [∀ i, InnerProductSpace 𝕜 (V i)]

/-- The subspace Hilbert direct sum `{f : lp V 2 | ∀ i, f i ∈ U i}` of submodules `U i ≤ V i`. -/
def directSumSubmodule (U : ∀ i, Submodule 𝕜 (V i)) : Submodule 𝕜 (lp V 2) where
  carrier := {f : lp V 2 | ∀ i, f i ∈ U i}
  add_mem' hf hg i := by rw [lp.coeFn_add, Pi.add_apply]; exact (U i).add_mem (hf i) (hg i)
  zero_mem' i := by rw [lp.coeFn_zero, Pi.zero_apply]; exact (U i).zero_mem
  smul_mem' c f hf i := by rw [lp.coeFn_smul, Pi.smul_apply]; exact (U i).smul_mem c (hf i)

/-- Explicit carrier formula for `directSumSubmodule`. -/
theorem directSumSubmodule_def (U : ∀ i, Submodule 𝕜 (V i)) :
    (directSumSubmodule U : Set (lp V 2)) = {f : lp V 2 | ∀ i, f i ∈ U i} := by rfl

/-- Membership in `directSumSubmodule U` is checked coordinatewise. -/
@[simp, grind =]
theorem mem_directSumSubmodule_iff (U : ∀ i, Submodule 𝕜 (V i)) {f : lp V 2} :
    f ∈ directSumSubmodule U ↔ ∀ i, f i ∈ U i := by rfl

/-- A subspace direct sum `(⊕ Uᵢ)_{ℓ²}` is closed iff every submodule `Uᵢ` is closed in `Vᵢ`. -/
theorem isClosed_directSumSubmodule_iff (U : ∀ i, Submodule 𝕜 (V i)) :
    IsClosed (directSumSubmodule U : Set (lp V 2)) ↔ ∀ i, IsClosed (U i : Set (V i)) := by
  classical
  constructor
  · intro hclosed i
    have hpre : (lp.single 2 i : V i → lp V 2) ⁻¹' (directSumSubmodule U : Set (lp V 2)) =
        (U i : Set (V i)) := by
      ext x
      simp only [Set.mem_preimage, SetLike.mem_coe, mem_directSumSubmodule_iff]
      refine ⟨fun hx ↦ by simpa using hx i, fun hx j ↦ ?_⟩
      rcases eq_or_ne j i with rfl | hji
      · simpa using hx
      · rw [lp.single_apply_ne 2 i x hji]; exact (U j).zero_mem
    rw [← hpre]; exact hclosed.preimage (lp.isometry_single (p := 2) i).continuous
  · intro hU
    have heq : (directSumSubmodule U : Set (lp V 2)) =
        ⋂ i, (lp.evalCLM 𝕜 V 2 i) ⁻¹' (U i : Set (V i)) := by
      ext f; simp [directSumSubmodule_def, lp.evalCLM_apply]
    rw [heq]; exact isClosed_iInter fun i ↦ (hU i).preimage (lp.evalCLM 𝕜 V 2 i).continuous

/-- The orthogonal complement of `(⊕ Uᵢ)_{ℓ²}` is `(⊕ Uᵢᗮ)_{ℓ²}`. -/
theorem orthogonal_directSumSubmodule (U : ∀ i, Submodule 𝕜 (V i)) :
    (directSumSubmodule U)ᗮ = directSumSubmodule (fun i ↦ (U i)ᗮ) := by
  classical
  ext h
  simp only [Submodule.mem_orthogonal, mem_directSumSubmodule_iff]
  refine ⟨fun hh i u hu ↦ ?_, fun hh f hf ↦ ?_⟩
  · have hsingle : lp.single 2 i u ∈ directSumSubmodule U := fun j ↦ by
      rcases eq_or_ne j i with rfl | hji
      · simpa using hu
      · rw [lp.single_apply_ne 2 i u hji]; exact (U j).zero_mem
    simpa [lp.inner_single_left] using hh (lp.single 2 i u) hsingle
  · rw [lp.inner_eq_tsum, show (fun i ↦ ⟪f i, h i⟫_𝕜) = fun _ ↦ 0 from
      funext fun i ↦ hh i (f i) (hf i), tsum_zero]

end DirectSumSubmodule

/-! ### Completely bounded families and block diagonal operators -/

section CompletelyBounded

variable {ι 𝕜 : Type*} [NontriviallyNormedField 𝕜] {U V W : ι → Type*}
  [∀ i, NormedAddCommGroup (U i)] [∀ i, NormedSpace 𝕜 (U i)]
  [∀ i, NormedAddCommGroup (V i)] [∀ i, NormedSpace 𝕜 (V i)]
  [∀ i, NormedAddCommGroup (W i)] [∀ i, NormedSpace 𝕜 (W i)]

/-- A family `O i : V i →L[𝕜] W i` is **completely bounded** if `∃ C > 0, ∀ i, ‖O i‖ ≤ C`. -/
def IsCompletelyBounded (O : ∀ i, V i →L[𝕜] W i) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ i, ‖O i‖ ≤ C

/-- Explicit characterization of `IsCompletelyBounded`. -/
theorem isCompletelyBounded_def (O : ∀ i, V i →L[𝕜] W i) :
    IsCompletelyBounded O ↔ ∃ C : ℝ, 0 < C ∧ ∀ i, ‖O i‖ ≤ C := by rfl

/-- Characterization of `IsCompletelyBounded` as an existential positive norm bound. -/
@[simp, grind =]
theorem isCompletelyBounded_iff (O : ∀ i, V i →L[𝕜] W i) :
    IsCompletelyBounded O ↔ ∃ C : ℝ, 0 < C ∧ ∀ i, ‖O i‖ ≤ C := by rfl

/-- Extracts the existential positive bound from `IsCompletelyBounded O`. -/
theorem IsCompletelyBounded.exists_pos {O : ∀ i, V i →L[𝕜] W i} (hO : IsCompletelyBounded O) :
    ∃ C : ℝ, 0 < C ∧ ∀ i, ‖O i‖ ≤ C := hO

/-- Complete boundedness is equivalent to the existence of a nonnegative uniform norm bound. -/
theorem isCompletelyBounded_iff_exists_nonneg (O : ∀ i, V i →L[𝕜] W i) :
    IsCompletelyBounded O ↔ ∃ C : ℝ, 0 ≤ C ∧ ∀ i, ‖O i‖ ≤ C :=
  ⟨fun ⟨C, hC0, hC⟩ ↦ ⟨C, hC0.le, hC⟩, fun ⟨C, _, hC⟩ ↦
    ⟨max C 0 + 1, by positivity, fun i ↦ (hC i).trans (by linarith [le_max_left C 0])⟩⟩

/-- Complete boundedness is equivalent to `BddAbove (Set.range fun i ↦ ‖O i‖)`. -/
theorem isCompletelyBounded_iff_bddAbove (O : ∀ i, V i →L[𝕜] W i) :
    IsCompletelyBounded O ↔ BddAbove (Set.range fun i ↦ ‖O i‖) := by
  rw [isCompletelyBounded_iff_exists_nonneg]
  exact ⟨fun ⟨C, _, hC⟩ ↦ ⟨C, by rintro _ ⟨i, rfl⟩; exact hC i⟩,
    fun ⟨C, hC⟩ ↦ ⟨max C 0, le_max_right _ _, fun i ↦ (hC ⟨i, rfl⟩).trans (le_max_left _ _)⟩⟩

/-- Coordinatewise composition of completely bounded families is completely bounded. -/
theorem IsCompletelyBounded.comp {O : ∀ i, V i →L[𝕜] W i} {P : ∀ i, U i →L[𝕜] V i}
    (hO : IsCompletelyBounded O) (hP : IsCompletelyBounded P) :
    IsCompletelyBounded (fun i ↦ O i ∘L P i) := by
  obtain ⟨C, hC0, hC⟩ := hO; obtain ⟨D, hD0, hD⟩ := hP
  exact ⟨C * D, mul_pos hC0 hD0, fun i ↦ (ContinuousLinearMap.opNorm_comp_le (O i) (P i)).trans
    (mul_le_mul (hC i) (hD i) (norm_nonneg _) hC0.le)⟩

/-- Coordinatewise sum of completely bounded families is completely bounded. -/
theorem IsCompletelyBounded.add {O P : ∀ i, V i →L[𝕜] W i}
    (hO : IsCompletelyBounded O) (hP : IsCompletelyBounded P) :
    IsCompletelyBounded (fun i ↦ O i + P i) := by
  obtain ⟨C, hC0, hC⟩ := hO; obtain ⟨D, hD0, hD⟩ := hP
  exact ⟨C + D, add_pos hC0 hD0, fun i ↦ (norm_add_le _ _).trans (add_le_add (hC i) (hD i))⟩

/-- Coordinatewise difference of completely bounded families is completely bounded. -/
theorem IsCompletelyBounded.sub {O P : ∀ i, V i →L[𝕜] W i}
    (hO : IsCompletelyBounded O) (hP : IsCompletelyBounded P) :
    IsCompletelyBounded (fun i ↦ O i - P i) := by
  obtain ⟨C, hC0, hC⟩ := hO; obtain ⟨D, hD0, hD⟩ := hP
  exact ⟨C + D, add_pos hC0 hD0, fun i ↦ (norm_sub_le _ _).trans (add_le_add (hC i) (hD i))⟩

/-- Scalar multiplication preserves complete boundedness. -/
theorem IsCompletelyBounded.smul {O : ∀ i, V i →L[𝕜] W i} (hO : IsCompletelyBounded O) (c : 𝕜) :
    IsCompletelyBounded (fun i ↦ c • O i) := by
  rw [isCompletelyBounded_iff_exists_nonneg] at hO ⊢
  obtain ⟨C, hC0, hC⟩ := hO
  exact ⟨‖c‖ * C, mul_nonneg (norm_nonneg _) hC0, fun i ↦
    (norm_smul_le c (O i)).trans (mul_le_mul_of_nonneg_left (hC i) (norm_nonneg _))⟩

/-- The family of identity operators is completely bounded by `1`. -/
theorem isCompletelyBounded_id :
    IsCompletelyBounded (fun i ↦ ContinuousLinearMap.id 𝕜 (V i)) :=
  ⟨1, zero_lt_one, fun _ ↦ ContinuousLinearMap.norm_id_le⟩

/-- A family `O i : V i →L[𝕜] W i` is **component preserving** if it is completely bounded and
every coordinate operator `O i` is surjective. -/
def IsComponentPreserving (O : ∀ i, V i →L[𝕜] W i) : Prop :=
  IsCompletelyBounded O ∧ ∀ i, Function.Surjective (O i)

/-- Explicit characterization of `IsComponentPreserving`. -/
theorem isComponentPreserving_def (O : ∀ i, V i →L[𝕜] W i) :
    IsComponentPreserving O ↔ IsCompletelyBounded O ∧ ∀ i, Function.Surjective (O i) := by rfl

/-- `IsComponentPreserving O` holds iff `O` is completely bounded and coordinatewise surjective. -/
@[simp, grind =]
theorem isComponentPreserving_iff (O : ∀ i, V i →L[𝕜] W i) :
    IsComponentPreserving O ↔ IsCompletelyBounded O ∧ ∀ i, Function.Surjective (O i) := by rfl

/-- The **bounded block diagonal operator** `⊕ᵢ Oᵢ : lp V 2 →L[𝕜] lp W 2` associated to a
completely bounded family `O i : V i →L[𝕜] W i`. -/
noncomputable def blockDiagCLM (O : ∀ i, V i →L[𝕜] W i) (hO : IsCompletelyBounded O) :
    lp V 2 →L[𝕜] lp W 2 :=
  lp.mapCLM 2 O hO.exists_pos.choose_spec.1.le hO.exists_pos.choose_spec.2

/-- Explicit expression of `blockDiagCLM` in terms of `lp.mapCLM`. -/
theorem blockDiagCLM_def (O : ∀ i, V i →L[𝕜] W i) (hO : IsCompletelyBounded O) :
    blockDiagCLM O hO =
      lp.mapCLM 2 O hO.exists_pos.choose_spec.1.le hO.exists_pos.choose_spec.2 := by rfl

/-- `blockDiagCLM O hO` acts coordinatewise by `O i`. -/
@[simp, grind =]
theorem blockDiagCLM_apply (O : ∀ i, V i →L[𝕜] W i) (hO : IsCompletelyBounded O)
    (f : lp V 2) (i : ι) : blockDiagCLM O hO f i = O i (f i) := by rfl

/-- `blockDiagCLM O hO` maps `lp.single 2 i x` to `lp.single 2 i (O i x)`. -/
@[simp]
theorem blockDiagCLM_single [DecidableEq ι] (O : ∀ i, V i →L[𝕜] W i) (hO : IsCompletelyBounded O)
    (i : ι) (x : V i) : blockDiagCLM O hO (lp.single 2 i x) = lp.single 2 i (O i x) :=
  lp.mapCLM_single O hO.exists_pos.choose_spec.1.le hO.exists_pos.choose_spec.2 i x

/-- `blockDiagCLM` is independent of the proof of complete boundedness. -/
theorem blockDiagCLM_congr {O P : ∀ i, V i →L[𝕜] W i} (h : O = P)
    (hO : IsCompletelyBounded O) (hP : IsCompletelyBounded P) :
    blockDiagCLM O hO = blockDiagCLM P hP :=
  lp.mapCLM_congr h hO.exists_pos.choose_spec.1.le hO.exists_pos.choose_spec.2
    hP.exists_pos.choose_spec.1.le hP.exists_pos.choose_spec.2

/-- Two block diagonal operators are equal iff their coordinate families agree. -/
theorem blockDiagCLM_inj {O P : ∀ i, V i →L[𝕜] W i}
    (hO : IsCompletelyBounded O) (hP : IsCompletelyBounded P) :
    blockDiagCLM O hO = blockDiagCLM P hP ↔ O = P :=
  lp.mapCLM_inj hO.exists_pos.choose_spec.1.le hO.exists_pos.choose_spec.2
    hP.exists_pos.choose_spec.1.le hP.exists_pos.choose_spec.2

/-- The block diagonal operator of identity operators is the identity on `lp V 2`. -/
@[simp]
theorem blockDiagCLM_id (hid : IsCompletelyBounded (fun i ↦ ContinuousLinearMap.id 𝕜 (V i))) :
    blockDiagCLM (fun i ↦ ContinuousLinearMap.id 𝕜 (V i)) hid = ContinuousLinearMap.id 𝕜 _ :=
  lp.mapCLM_id hid.exists_pos.choose_spec.1.le hid.exists_pos.choose_spec.2

/-- Addition of block diagonal operators is computed coordinatewise. -/
theorem blockDiagCLM_add (O P : ∀ i, V i →L[𝕜] W i)
    (hO : IsCompletelyBounded O) (hP : IsCompletelyBounded P) :
    blockDiagCLM (fun i ↦ O i + P i) (hO.add hP) = blockDiagCLM O hO + blockDiagCLM P hP :=
  lp.mapCLM_add O P hO.exists_pos.choose_spec.1.le hO.exists_pos.choose_spec.2
    hP.exists_pos.choose_spec.1.le hP.exists_pos.choose_spec.2
    (hO.add hP).exists_pos.choose_spec.1.le (hO.add hP).exists_pos.choose_spec.2

/-- Subtraction of block diagonal operators is computed coordinatewise. -/
theorem blockDiagCLM_sub (O P : ∀ i, V i →L[𝕜] W i)
    (hO : IsCompletelyBounded O) (hP : IsCompletelyBounded P) :
    blockDiagCLM (fun i ↦ O i - P i) (hO.sub hP) = blockDiagCLM O hO - blockDiagCLM P hP :=
  lp.mapCLM_sub O P hO.exists_pos.choose_spec.1.le hO.exists_pos.choose_spec.2
    hP.exists_pos.choose_spec.1.le hP.exists_pos.choose_spec.2
    (hO.sub hP).exists_pos.choose_spec.1.le (hO.sub hP).exists_pos.choose_spec.2

/-- Scalar multiplication of a block diagonal operator is computed coordinatewise. -/
theorem blockDiagCLM_smul (c : 𝕜) (O : ∀ i, V i →L[𝕜] W i) (hO : IsCompletelyBounded O) :
    blockDiagCLM (fun i ↦ c • O i) (hO.smul c) = c • blockDiagCLM O hO :=
  lp.mapCLM_smul c O hO.exists_pos.choose_spec.1.le hO.exists_pos.choose_spec.2
    (hO.smul c).exists_pos.choose_spec.1.le (hO.smul c).exists_pos.choose_spec.2

/-- Composition of block diagonal operators is the block diagonal operator of the compositions. -/
theorem blockDiagCLM_comp (O : ∀ i, V i →L[𝕜] W i) (P : ∀ i, U i →L[𝕜] V i)
    (hO : IsCompletelyBounded O) (hP : IsCompletelyBounded P) :
    blockDiagCLM (fun i ↦ O i ∘L P i) (hO.comp hP) = blockDiagCLM O hO ∘L blockDiagCLM P hP :=
  lp.mapCLM_comp O P hO.exists_pos.choose_spec.1.le hO.exists_pos.choose_spec.2
    hP.exists_pos.choose_spec.1.le hP.exists_pos.choose_spec.2
    (hO.comp hP).exists_pos.choose_spec.1.le (hO.comp hP).exists_pos.choose_spec.2

/-- The operator norm of `blockDiagCLM O hO` equals `⨆ i, ‖O i‖`. -/
theorem norm_blockDiagCLM (O : ∀ i, V i →L[𝕜] W i) (hO : IsCompletelyBounded O) :
    ‖blockDiagCLM O hO‖ = ⨆ i, ‖O i‖ :=
  lp.norm_mapCLM O hO.exists_pos.choose_spec.1.le hO.exists_pos.choose_spec.2

/-- If a bounded operator `T : lp V 2 →L[𝕜] lp W 2` acts coordinatewise by `O i`, then `O` is
completely bounded. -/
theorem isCompletelyBounded_of_exists_blockDiag (O : ∀ i, V i →L[𝕜] W i)
    (hT : ∃ T : lp V 2 →L[𝕜] lp W 2, ∀ (f : lp V 2) i, T f i = O i (f i)) :
    IsCompletelyBounded O := by
  classical
  rw [isCompletelyBounded_iff_exists_nonneg]
  obtain ⟨T, hT⟩ := hT
  refine ⟨‖T‖, norm_nonneg T, fun i ↦
    ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg T) fun x ↦ ?_⟩
  have h1 : ‖O i x‖ ≤ ‖T (lp.single 2 i x)‖ := by
    rw [← show T (lp.single 2 i x) i = O i x by simpa using hT (lp.single 2 i x) i]
    exact lp.norm_apply_le_norm (by simp) (T (lp.single 2 i x)) i
  have h2 : ‖T (lp.single 2 i x)‖ ≤ ‖T‖ * ‖x‖ := by
    simpa [lp.norm_single (show (0 : ℝ≥0∞) < 2 by simp)] using T.le_opNorm (lp.single 2 i x)
  exact h1.trans h2

/-- Any bounded linear operator acting coordinatewise by `O` equals `blockDiagCLM O hO`. -/
theorem eq_blockDiagCLM_of_apply (O : ∀ i, V i →L[𝕜] W i) (hO : IsCompletelyBounded O)
    {T : lp V 2 →L[𝕜] lp W 2} (hT : ∀ (f : lp V 2) i, T f i = O i (f i)) :
    T = blockDiagCLM O hO := by ext f i; exact hT f i

/-- Coordinatewise action by `O` defines a bounded linear operator `lp V 2 →L[𝕜] lp W 2` iff `O`
is completely bounded. -/
theorem exists_blockDiagCLM_iff_isCompletelyBounded (O : ∀ i, V i →L[𝕜] W i) :
    (∃ T : lp V 2 →L[𝕜] lp W 2, ∀ (f : lp V 2) i, T f i = O i (f i)) ↔ IsCompletelyBounded O :=
  ⟨isCompletelyBounded_of_exists_blockDiag O,
    fun hO ↦ ⟨blockDiagCLM O hO, fun f i ↦ blockDiagCLM_apply O hO f i⟩⟩

/-- `blockDiagCLM O hO` is bounded from below by `m ≥ 0` iff every `O i` is bounded below by `m`. -/
theorem boundedBelow_blockDiagCLM_iff (O : ∀ i, V i →L[𝕜] W i) (hO : IsCompletelyBounded O)
    {m : ℝ} (hm : 0 ≤ m) :
    (∀ f : lp V 2, m * ‖f‖ ≤ ‖blockDiagCLM O hO f‖) ↔ ∀ i, ∀ x : V i, m * ‖x‖ ≤ ‖O i x‖ := by
  classical
  have h2 : 0 < (2 : ℝ≥0∞).toReal := by simp
  refine ⟨fun h i x ↦ ?_, fun h f ↦ le_of_sq_le_sq ?_ (norm_nonneg _)⟩
  · simpa [blockDiagCLM_single, lp.norm_single (show (0 : ℝ≥0∞) < 2 by simp)] using
      h (lp.single 2 i x)
  · have hfn : ‖f‖ ^ 2 = ∑' i, ‖f i‖ ^ 2 := by
      simpa [ENNReal.toReal_ofNat, Real.rpow_two] using lp.norm_rpow_eq_tsum h2 f
    have hOfn : ‖blockDiagCLM O hO f‖ ^ 2 = ∑' i, ‖O i (f i)‖ ^ 2 := by
      simpa [ENNReal.toReal_ofNat, Real.rpow_two] using
        lp.norm_rpow_eq_tsum h2 (blockDiagCLM O hO f)
    have hsf : Summable fun i ↦ ‖f i‖ ^ 2 := by
      simpa [ENNReal.toReal_ofNat, Real.rpow_two] using (lp.memℓp f).summable h2
    have hsOf : Summable fun i ↦ ‖O i (f i)‖ ^ 2 := by
      simpa [ENNReal.toReal_ofNat, Real.rpow_two] using
        (lp.memℓp (blockDiagCLM O hO f)).summable h2
    rw [mul_pow, hfn, hOfn, ← tsum_mul_left]
    exact (hsf.mul_left (m ^ 2)).tsum_le_tsum (fun i ↦ by
      rw [← mul_pow]; exact pow_le_pow_left₀ (mul_nonneg hm (norm_nonneg _)) (h i (f i)) 2) hsOf

/-- Specialization of `boundedBelow_blockDiagCLM_iff` to a strictly positive lower bound `m > 0`. -/
theorem boundedBelow_blockDiagCLM_iff_of_pos (O : ∀ i, V i →L[𝕜] W i) (hO : IsCompletelyBounded O)
    {m : ℝ} (hm : 0 < m) :
    (∀ f : lp V 2, m * ‖f‖ ≤ ‖blockDiagCLM O hO f‖) ↔ ∀ i, ∀ x : V i, m * ‖x‖ ≤ ‖O i x‖ :=
  boundedBelow_blockDiagCLM_iff O hO hm.le

end CompletelyBounded

/-! ### Kernel, range, adjoints, Moore–Penrose, and invertibility (`\label{Op2}`–`\label{Op6}`) -/

section HilbertBlockDiag

variable {ι 𝕜 : Type*} [RCLike 𝕜] {V W : ι → Type*}
  [∀ i, NormedAddCommGroup (V i)] [∀ i, InnerProductSpace 𝕜 (V i)]
  [∀ i, NormedAddCommGroup (W i)] [∀ i, InnerProductSpace 𝕜 (W i)]

/-- The kernel of `blockDiagCLM O hO` is the subspace direct sum of the kernels of `O i`. -/
theorem ker_blockDiagCLM (O : ∀ i, V i →L[𝕜] W i) (hO : IsCompletelyBounded O) :
    LinearMap.ker (blockDiagCLM O hO).toLinearMap =
      directSumSubmodule (fun i ↦ LinearMap.ker (O i).toLinearMap) := by
  ext f; simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, mem_directSumSubmodule_iff,
    lp.ext_iff, funext_iff, blockDiagCLM_apply, lp.coeFn_zero, Pi.zero_apply]

/-- The range of `blockDiagCLM O hO` is contained in the direct sum of the ranges of `O i`. -/
theorem range_blockDiagCLM_le (O : ∀ i, V i →L[𝕜] W i) (hO : IsCompletelyBounded O) :
    LinearMap.range (blockDiagCLM O hO).toLinearMap ≤
      directSumSubmodule (fun i ↦ LinearMap.range (O i).toLinearMap) := by
  rintro g ⟨f, rfl⟩ i; exact ⟨f i, rfl⟩

/-- Over a finite index type, the range of `blockDiagCLM O hO` equals `(⊕ range (O i))_{ℓ²}`. -/
theorem range_blockDiagCLM_eq_of_finite [Finite ι] (O : ∀ i, V i →L[𝕜] W i)
    (hO : IsCompletelyBounded O) :
    LinearMap.range (blockDiagCLM O hO).toLinearMap =
      directSumSubmodule (fun i ↦ LinearMap.range (O i).toLinearMap) := by
  refine le_antisymm (range_blockDiagCLM_le O hO) fun g hg ↦ ?_
  choose f hf using fun i ↦ hg i; exact ⟨⟨f, Memℓp.all f⟩, by ext i; exact hf i⟩

/-- `blockDiagCLM O hO` is injective iff every coordinate operator `O i` is injective. -/
theorem injective_blockDiagCLM_iff (O : ∀ i, V i →L[𝕜] W i) (hO : IsCompletelyBounded O) :
    Function.Injective (blockDiagCLM O hO) ↔ ∀ i, Function.Injective (O i) := by
  classical
  refine ⟨fun hinj i x y hxy ↦ ?_, fun hinj f g hfg ↦ ?_⟩
  · have hs : blockDiagCLM O hO (lp.single 2 i x) = blockDiagCLM O hO (lp.single 2 i y) := by
      rw [blockDiagCLM_single, blockDiagCLM_single, hxy]
    simpa using congrArg (fun f : lp V 2 ↦ f i) (hinj hs)
  · ext i; exact hinj i (by simpa using congrArg (fun h : lp W 2 ↦ h i) hfg)

/-- If `blockDiagCLM O hO` is surjective, then every coordinate operator `O i` is surjective. -/
theorem surjective_of_surjective_blockDiagCLM (O : ∀ i, V i →L[𝕜] W i) (hO : IsCompletelyBounded O)
    (hsurj : Function.Surjective (blockDiagCLM O hO)) : ∀ i, Function.Surjective (O i) := by
  classical
  intro i y; obtain ⟨f, hf⟩ := hsurj (lp.single 2 i y)
  exact ⟨f i, by simpa using congrArg (fun g : lp W 2 ↦ g i) hf⟩

/-- If `blockDiagCLM O hO` is bijective, then every coordinate operator `O i` is bijective. -/
theorem bijective_of_bijective_blockDiagCLM (O : ∀ i, V i →L[𝕜] W i) (hO : IsCompletelyBounded O)
    (hbij : Function.Bijective (blockDiagCLM O hO)) : ∀ i, Function.Bijective (O i) :=
  fun i ↦ ⟨(injective_blockDiagCLM_iff O hO).mp hbij.1 i,
    surjective_of_surjective_blockDiagCLM O hO hbij.2 i⟩

/-- Block diagonal continuous linear equivalence induced by `e i : V i ≃L[𝕜] W i` when both
`e` and `e⁻¹` are completely bounded. -/
noncomputable def blockDiagCLE (e : ∀ i, V i ≃L[𝕜] W i)
    (he : IsCompletelyBounded (fun i ↦ (e i : V i →L[𝕜] W i)))
    (he_inv : IsCompletelyBounded (fun i ↦ (e i).symm.toContinuousLinearMap)) :
    lp V 2 ≃L[𝕜] lp W 2 :=
  ContinuousLinearEquiv.equivOfInverse (blockDiagCLM (fun i ↦ (e i : V i →L[𝕜] W i)) he)
    (blockDiagCLM (fun i ↦ (e i).symm.toContinuousLinearMap) he_inv)
    (fun f ↦ by ext i; simp) (fun g ↦ by ext i; simp)

/-- `blockDiagCLE` acts coordinatewise by `e i`. -/
@[simp, grind =]
theorem blockDiagCLE_apply (e : ∀ i, V i ≃L[𝕜] W i)
    (he : IsCompletelyBounded (fun i ↦ (e i : V i →L[𝕜] W i)))
    (he_inv : IsCompletelyBounded (fun i ↦ (e i).symm.toContinuousLinearMap))
    (f : lp V 2) (i : ι) : blockDiagCLE e he he_inv f i = e i (f i) := by rfl

/-- `(blockDiagCLE e he he_inv).symm` acts coordinatewise by `(e i).symm`. -/
@[simp, grind =]
theorem blockDiagCLE_symm_apply (e : ∀ i, V i ≃L[𝕜] W i)
    (he : IsCompletelyBounded (fun i ↦ (e i : V i →L[𝕜] W i)))
    (he_inv : IsCompletelyBounded (fun i ↦ (e i).symm.toContinuousLinearMap))
    (g : lp W 2) (i : ι) : (blockDiagCLE e he he_inv).symm g i = (e i).symm (g i) := by rfl

/-- The forward continuous linear map of `blockDiagCLE` is `blockDiagCLM`. -/
@[simp]
theorem blockDiagCLE_toContinuousLinearMap (e : ∀ i, V i ≃L[𝕜] W i)
    (he : IsCompletelyBounded (fun i ↦ (e i : V i →L[𝕜] W i)))
    (he_inv : IsCompletelyBounded (fun i ↦ (e i).symm.toContinuousLinearMap)) :
    (blockDiagCLE e he he_inv).toContinuousLinearMap =
      blockDiagCLM (fun i ↦ (e i : V i →L[𝕜] W i)) he := by rfl

/-- The inverse continuous linear map of `blockDiagCLE` is `blockDiagCLM` of the inverses. -/
@[simp]
theorem blockDiagCLE_symm_toContinuousLinearMap (e : ∀ i, V i ≃L[𝕜] W i)
    (he : IsCompletelyBounded (fun i ↦ (e i : V i →L[𝕜] W i)))
    (he_inv : IsCompletelyBounded (fun i ↦ (e i).symm.toContinuousLinearMap)) :
    (blockDiagCLE e he he_inv).symm.toContinuousLinearMap =
      blockDiagCLM (fun i ↦ (e i).symm.toContinuousLinearMap) he_inv := by rfl

section Complete

variable [∀ i, CompleteSpace (V i)] [∀ i, CompleteSpace (W i)]

/-- On Hilbert direct sums, coordinatewise application of `O` maps `lp V 2` into `lp W 2` iff `O`
is completely bounded. -/
theorem memℓp_apply_iff_isCompletelyBounded (O : ∀ i, V i →L[𝕜] W i) :
    (∀ f : lp V 2, Memℓp (fun i ↦ O i (f i)) 2) ↔ IsCompletelyBounded O := by
  refine ⟨fun hmem ↦ ?_, fun hO f ↦ lp.memℓp (blockDiagCLM O hO f)⟩
  let L : lp V 2 →ₗ[𝕜] lp W 2 :=
    { toFun := fun f ↦ ⟨fun i ↦ O i (f i), hmem f⟩
      map_add' := fun f g ↦ by ext i; exact map_add (O i) (f i) (g i)
      map_smul' := fun c f ↦ by ext i; exact map_smul (O i) c (f i) }
  have hcont : Continuous L := L.continuous_of_seq_closed_graph fun u x y hu hLu ↦ by
    ext i
    exact tendsto_nhds_unique ((lp.evalCLM 𝕜 W 2 i).continuous.tendsto y |>.comp hLu)
      ((O i).continuous.tendsto _ |>.comp ((lp.evalCLM 𝕜 V 2 i).continuous.tendsto x |>.comp hu))
  exact isCompletelyBounded_of_exists_blockDiag O ⟨⟨L, hcont⟩, fun _ _ ↦ rfl⟩

/-- Taking Hilbert-space adjoints preserves complete boundedness. -/
theorem IsCompletelyBounded.adjoint {O : ∀ i, V i →L[𝕜] W i} (hO : IsCompletelyBounded O) :
    IsCompletelyBounded (fun i ↦ (O i).adjoint) := by
  obtain ⟨C, hC0, hC⟩ := hO
  exact ⟨C, hC0, fun i ↦ by rw [ContinuousLinearMap.adjoint.norm_map]; exact hC i⟩

/-- The Hilbert-space adjoint of `blockDiagCLM O hO` is `blockDiagCLM` of the adjoints. -/
theorem adjoint_blockDiagCLM (O : ∀ i, V i →L[𝕜] W i) (hO : IsCompletelyBounded O) :
    (blockDiagCLM O hO).adjoint = blockDiagCLM (fun i ↦ (O i).adjoint) hO.adjoint :=
  lp.adjoint_mapCLM O hO.exists_pos.choose_spec.1.le hO.exists_pos.choose_spec.2
    hO.adjoint.exists_pos.choose_spec.1.le hO.adjoint.exists_pos.choose_spec.2

/-- `blockDiagCLM O hO` is self-adjoint iff every coordinate operator `O i` is self-adjoint. -/
theorem isSelfAdjoint_blockDiagCLM_iff (O : ∀ i, V i →L[𝕜] V i) (hO : IsCompletelyBounded O) :
    IsSelfAdjoint (blockDiagCLM O hO) ↔ ∀ i, IsSelfAdjoint (O i) :=
  lp.isSelfAdjoint_mapCLM_iff O hO.exists_pos.choose_spec.1.le hO.exists_pos.choose_spec.2

/-- If `blockDiagCLM O hO` has closed range, its range equals `(⊕ range (O i))_{ℓ²}`. -/
theorem range_blockDiagCLM_of_isClosed (O : ∀ i, V i →L[𝕜] W i) (hO : IsCompletelyBounded O)
    (hclosed : IsClosed (LinearMap.range (blockDiagCLM O hO).toLinearMap : Set (lp W 2))) :
    LinearMap.range (blockDiagCLM O hO).toLinearMap =
      directSumSubmodule (fun i ↦ LinearMap.range (O i).toLinearMap) := by
  have hcl : (directSumSubmodule (fun i ↦ LinearMap.range (O i).toLinearMap)).topologicalClosure =
      LinearMap.range (blockDiagCLM O hO).toLinearMap := by
    rw [← Submodule.orthogonal_orthogonal_eq_closure, orthogonal_directSumSubmodule,
      show (fun i ↦ (LinearMap.range (O i).toLinearMap)ᗮ) =
          (fun i ↦ LinearMap.ker (O i).adjoint.toLinearMap) from
        funext fun i ↦ (O i).orthogonal_range,
      ← ker_blockDiagCLM (fun i ↦ (O i).adjoint) hO.adjoint,
      ← adjoint_blockDiagCLM O hO, ← (blockDiagCLM O hO).orthogonal_range,
      Submodule.orthogonal_orthogonal_eq_closure, hclosed.submodule_topologicalClosure_eq]
  exact le_antisymm (range_blockDiagCLM_le O hO) (hcl ▸ Submodule.le_topologicalClosure _)

/-- If `blockDiagCLM O hO` has closed range, then every `O i` has closed range. -/
theorem isClosed_range_of_isClosed_range_blockDiagCLM (O : ∀ i, V i →L[𝕜] W i)
    (hO : IsCompletelyBounded O)
    (hclosed : IsClosed (LinearMap.range (blockDiagCLM O hO).toLinearMap : Set (lp W 2))) :
    ∀ i, IsClosed (LinearMap.range (O i).toLinearMap : Set (W i)) := by
  rw [range_blockDiagCLM_of_isClosed O hO hclosed] at hclosed
  exact (isClosed_directSumSubmodule_iff _).mp hclosed

/-- If `blockDiagCLM O hO` has closed range and `(O i)⁺` is completely bounded, then
`(blockDiagCLM O hO).moorePenrose` is the block diagonal operator of `(O i)⁺`. -/
theorem moorePenrose_blockDiagCLM (O : ∀ i, V i →L[𝕜] W i) (hO : IsCompletelyBounded O)
    (hclosed : IsClosed (LinearMap.range (blockDiagCLM O hO).toLinearMap : Set (lp W 2)))
    (hmp : IsCompletelyBounded
      (fun i ↦ (O i).moorePenrose (isClosed_range_of_isClosed_range_blockDiagCLM O hO hclosed i))) :
    (blockDiagCLM O hO).moorePenrose hclosed = blockDiagCLM
      (fun i ↦ (O i).moorePenrose (isClosed_range_of_isClosed_range_blockDiagCLM O hO hclosed i))
      hmp := by
  set hci := isClosed_range_of_isClosed_range_blockDiagCLM O hO hclosed
  set A := blockDiagCLM O hO; set B := blockDiagCLM (fun i ↦ (O i).moorePenrose (hci i)) hmp
  have hpi := fun i ↦ (O i).isMoorePenroseInverse_moorePenrose (hci i)
  refine ((A.eq_moorePenrose_iff_isMoorePenroseInverse hclosed B).mp ⟨?_, ?_, ?_, ?_⟩).symm
  · ext f i; simpa [A, B] using LinearMap.congr_fun (hpi i).comp_comp_self (f i)
  · ext g i; simpa [A, B] using LinearMap.congr_fun (hpi i).comp_comp_self' (g i)
  · intro x y; change ⟪A (B x), y⟫_𝕜 = ⟪x, A (B y)⟫_𝕜
    simp only [lp.inner_eq_tsum, A, B, blockDiagCLM_apply]
    exact tsum_congr fun i ↦ by simpa using (hpi i).isSymmetric_comp (x i) (y i)
  · intro x y; change ⟪B (A x), y⟫_𝕜 = ⟪x, B (A y)⟫_𝕜
    simp only [lp.inner_eq_tsum, A, B, blockDiagCLM_apply]
    exact tsum_congr fun i ↦ by simpa using (hpi i).isSymmetric_comp' (x i) (y i)

/-- Under the hypotheses of `moorePenrose_blockDiagCLM`, `⊕ (O i)⁺` automatically has closed
range. -/
theorem isClosed_range_blockDiagCLM_moorePenrose (O : ∀ i, V i →L[𝕜] W i)
    (hO : IsCompletelyBounded O)
    (hclosed : IsClosed (LinearMap.range (blockDiagCLM O hO).toLinearMap : Set (lp W 2)))
    (hmp : IsCompletelyBounded
      (fun i ↦ (O i).moorePenrose (isClosed_range_of_isClosed_range_blockDiagCLM O hO hclosed i))) :
    IsClosed (LinearMap.range (blockDiagCLM
      (fun i ↦ (O i).moorePenrose (isClosed_range_of_isClosed_range_blockDiagCLM O hO hclosed i))
      hmp).toLinearMap : Set (lp V 2)) := by
  rw [← moorePenrose_blockDiagCLM O hO hclosed hmp]
  exact (blockDiagCLM O hO).isClosed_range_moorePenrose hclosed

/-- If every `O i` is surjective and `(O i)⁺` is completely bounded, then `blockDiagCLM O hO` is
surjective. -/
theorem surjective_blockDiagCLM_of_surjective (O : ∀ i, V i →L[𝕜] W i) (hO : IsCompletelyBounded O)
    (hsurj : ∀ i, Function.Surjective (O i))
    (hmp : IsCompletelyBounded (fun i ↦
      (O i).moorePenrose (by rw [LinearMap.range_eq_top.mpr (hsurj i)]; exact isClosed_univ))) :
    Function.Surjective (blockDiagCLM O hO) := fun g ↦
  ⟨blockDiagCLM _ hmp g, by
    ext i; rw [blockDiagCLM_apply, blockDiagCLM_apply]
    exact (O i).apply_moorePenrose_of_mem_range _ (LinearMap.range_eq_top.mpr (hsurj i) ▸ trivial)⟩

private lemma symm_apply_eq_coord_symm (O : ∀ i, V i →L[𝕜] W i) (hO : IsCompletelyBounded O)
    (hbij : Function.Bijective (blockDiagCLM O hO)) (g : lp W 2) (i : ι) :
    ((ContinuousLinearEquiv.ofBijective (blockDiagCLM O hO) (LinearMap.ker_eq_bot.mpr hbij.1)
      (LinearMap.range_eq_top.mpr hbij.2)).symm.toContinuousLinearMap g) i =
    (ContinuousLinearEquiv.toContinuousLinearMap (ContinuousLinearEquiv.ofBijective (O i)
      (LinearMap.ker_eq_bot.mpr (bijective_of_bijective_blockDiagCLM O hO hbij i).1)
      (LinearMap.range_eq_top.mpr (bijective_of_bijective_blockDiagCLM O hO hbij i).2)).symm)
      (g i) := by
  set E := ContinuousLinearEquiv.ofBijective (blockDiagCLM O hO)
    (LinearMap.ker_eq_bot.mpr hbij.1) (LinearMap.range_eq_top.mpr hbij.2)
  have hcoord : O i (E.symm g i) = g i := by
    have hEg : blockDiagCLM O hO (E.symm g) = g :=
      ContinuousLinearEquiv.ofBijective_apply_symm_apply _ _ _ g
    simpa only [blockDiagCLM_apply] using congrArg (fun w : lp W 2 ↦ w i) hEg
  exact (bijective_of_bijective_blockDiagCLM O hO hbij i).1
    (hcoord.trans (ContinuousLinearEquiv.ofBijective_apply_symm_apply _ _ _ (g i)).symm)

/-- If `blockDiagCLM O hO` is bijective, the coordinatewise bounded inverses are completely
bounded. -/
theorem isCompletelyBounded_symm_of_bijective_blockDiagCLM (O : ∀ i, V i →L[𝕜] W i)
    (hO : IsCompletelyBounded O) (hbij : Function.Bijective (blockDiagCLM O hO)) :
    IsCompletelyBounded (fun i ↦ ContinuousLinearEquiv.toContinuousLinearMap
      (ContinuousLinearEquiv.ofBijective (O i)
        (LinearMap.ker_eq_bot.mpr (bijective_of_bijective_blockDiagCLM O hO hbij i).1)
        (LinearMap.range_eq_top.mpr (bijective_of_bijective_blockDiagCLM O hO hbij i).2)).symm) :=
  isCompletelyBounded_of_exists_blockDiag _
    ⟨(ContinuousLinearEquiv.ofBijective (blockDiagCLM O hO) (LinearMap.ker_eq_bot.mpr hbij.1)
      (LinearMap.range_eq_top.mpr hbij.2)).symm.toContinuousLinearMap,
      symm_apply_eq_coord_symm O hO hbij⟩

/-- If `blockDiagCLM O hO` is bijective, its bounded inverse is the block diagonal operator of
the coordinatewise inverses. -/
theorem blockDiagCLM_symm_of_bijective (O : ∀ i, V i →L[𝕜] W i) (hO : IsCompletelyBounded O)
    (hbij : Function.Bijective (blockDiagCLM O hO)) :
    (ContinuousLinearEquiv.ofBijective (blockDiagCLM O hO) (LinearMap.ker_eq_bot.mpr hbij.1)
      (LinearMap.range_eq_top.mpr hbij.2)).symm.toContinuousLinearMap =
    blockDiagCLM (fun i ↦ ContinuousLinearEquiv.toContinuousLinearMap
      (ContinuousLinearEquiv.ofBijective (O i)
        (LinearMap.ker_eq_bot.mpr (bijective_of_bijective_blockDiagCLM O hO hbij i).1)
        (LinearMap.range_eq_top.mpr (bijective_of_bijective_blockDiagCLM O hO hbij i).2)).symm)
      (isCompletelyBounded_symm_of_bijective_blockDiagCLM O hO hbij) :=
  eq_blockDiagCLM_of_apply _ _ (symm_apply_eq_coord_symm O hO hbij)

/-- If every `O i` is bijective and `(O i)⁻¹` is completely bounded, then `blockDiagCLM O hO` is
bijective. -/
theorem bijective_blockDiagCLM_of_bijective (O : ∀ i, V i →L[𝕜] W i) (hO : IsCompletelyBounded O)
    (hbij : ∀ i, Function.Bijective (O i))
    (hinv : IsCompletelyBounded (fun i ↦ (ContinuousLinearEquiv.ofBijective (O i)
      (LinearMap.ker_eq_bot.mpr (hbij i).1)
      (LinearMap.range_eq_top.mpr (hbij i).2)).symm.toContinuousLinearMap)) :
    Function.Bijective (blockDiagCLM O hO) := by
  let e : ∀ i, V i ≃L[𝕜] W i := fun i ↦ ContinuousLinearEquiv.ofBijective (O i)
    (LinearMap.ker_eq_bot.mpr (hbij i).1) (LinearMap.range_eq_top.mpr (hbij i).2)
  have he_eq : (fun i ↦ (e i : V i →L[𝕜] W i)) = O :=
    funext fun i ↦ ContinuousLinearEquiv.coe_ofBijective _ _ _
  have he : IsCompletelyBounded (fun i ↦ (e i : V i →L[𝕜] W i)) := he_eq ▸ hO
  have hclm : (blockDiagCLE e he hinv : lp V 2 →L[𝕜] lp W 2) = blockDiagCLM O hO := by
    rw [blockDiagCLE_toContinuousLinearMap]; exact blockDiagCLM_congr he_eq he hO
  rw [show (blockDiagCLM O hO : lp V 2 → lp W 2) = ⇑(blockDiagCLE e he hinv) by rw [← hclm]; rfl]
  exact (blockDiagCLE e he hinv).bijective

end Complete

end HilbertBlockDiag

/-! ### Scaling counterexample -/

section Counterexample

variable {𝕜 : Type*} [RCLike 𝕜] {V : ℕ → Type*}
  [∀ n, NormedAddCommGroup (V n)] [∀ n, InnerProductSpace 𝕜 (V n)]

/-- The scaling family `O n = (1 / √(n + 1)) • id` on a sequence of inner product spaces `V n`. -/
noncomputable def invSqrtScale (V : ℕ → Type*) [∀ n, NormedAddCommGroup (V n)]
    [∀ n, InnerProductSpace 𝕜 (V n)] (n : ℕ) : V n →L[𝕜] V n :=
  ((1 / Real.sqrt (n + 1 : ℝ) : ℝ) : 𝕜) • ContinuousLinearMap.id 𝕜 (V n)

/-- Explicit definition of `invSqrtScale` as scalar multiplication of the identity operator. -/
theorem invSqrtScale_def (V : ℕ → Type*) [∀ n, NormedAddCommGroup (V n)]
    [∀ n, InnerProductSpace 𝕜 (V n)] (n : ℕ) :
    invSqrtScale (𝕜 := 𝕜) V n =
      ((1 / Real.sqrt (n + 1 : ℝ) : ℝ) : 𝕜) • ContinuousLinearMap.id 𝕜 (V n) := by rfl

/-- Evaluation of `invSqrtScale V n` on a vector `x : V n`. -/
@[simp, grind =]
theorem invSqrtScale_apply (V : ℕ → Type*) [∀ n, NormedAddCommGroup (V n)]
    [∀ n, InnerProductSpace 𝕜 (V n)] (n : ℕ) (x : V n) :
    invSqrtScale (𝕜 := 𝕜) V n x = ((1 / Real.sqrt (n + 1 : ℝ) : ℝ) : 𝕜) • x := by rfl

/-- The scaling family `invSqrtScale` is completely bounded by `1`. -/
theorem isCompletelyBounded_invSqrtScale : IsCompletelyBounded (invSqrtScale (𝕜 := 𝕜) V) := by
  refine ⟨1, zero_lt_one, fun n ↦ ?_⟩
  have hsqrt1 : (1 : ℝ) ≤ Real.sqrt (n + 1 : ℝ) := by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt (show (1 : ℝ) ≤ n + 1 by linarith)
  have hpos : 0 < Real.sqrt (n + 1 : ℝ) := lt_of_lt_of_le zero_lt_one hsqrt1
  have hle1 : 1 / Real.sqrt (n + 1 : ℝ) ≤ 1 := (div_le_one hpos).mpr hsqrt1
  calc ‖invSqrtScale (𝕜 := 𝕜) V n‖
      ≤ ‖((1 / Real.sqrt (n + 1 : ℝ) : ℝ) : 𝕜)‖ * ‖ContinuousLinearMap.id 𝕜 (V n)‖ :=
        norm_smul_le _ _
    _ ≤ (1 / Real.sqrt (n + 1 : ℝ)) * 1 := by
        rw [RCLike.norm_ofReal, abs_of_pos (one_div_pos.mpr hpos)]
        exact mul_le_mul_of_nonneg_left ContinuousLinearMap.norm_id_le (one_div_nonneg.mpr hpos.le)
    _ ≤ 1 := by linarith

/-- Every coordinate operator `invSqrtScale V n` is bijective. -/
theorem bijective_invSqrtScale (n : ℕ) : Function.Bijective (invSqrtScale (𝕜 := 𝕜) V n) := by
  have hpos : 0 < Real.sqrt (n + 1 : ℝ) := Real.sqrt_pos.mpr (by positivity)
  have hne : (((1 / Real.sqrt (n + 1 : ℝ) : ℝ) : 𝕜)) ≠ 0 := by
    exact_mod_cast (one_div_pos.mpr hpos).ne'
  refine ⟨fun x y hxy ↦ smul_right_injective (V n) hne hxy, fun y ↦
    ⟨(((Real.sqrt (n + 1 : ℝ) : ℝ) : 𝕜)) • y, ?_⟩⟩
  rw [invSqrtScale_apply, smul_smul, ← map_mul, one_div_mul_cancel hpos.ne', map_one, one_smul]

/-- For nontrivial `V n`, there exists `g : lp V 2` with `‖g‖ ^ 2 = π ^ 2 / 6` in
`(⊕ range (invSqrtScale V n))_{ℓ²}` outside `range (blockDiagCLM (invSqrtScale V) _)`. -/
theorem exists_mem_directSumSubmodule_range_not_mem_range_invSqrtScale [∀ n, Nontrivial (V n)] :
    ∃ g : lp V 2, ‖g‖ ^ 2 = Real.pi ^ 2 / 6 ∧
      g ∈ directSumSubmodule (fun n ↦ LinearMap.range (invSqrtScale (𝕜 := 𝕜) V n).toLinearMap) ∧
      g ∉ LinearMap.range (blockDiagCLM (invSqrtScale (𝕜 := 𝕜) V)
        (isCompletelyBounded_invSqrtScale (𝕜 := 𝕜) (V := V))).toLinearMap := by
  have h2 : 0 < (2 : ℝ≥0∞).toReal := by simp
  have hex : ∀ n, ∃ h : V n, ‖h‖ = 1 := fun n ↦ by
    obtain ⟨v, hv⟩ := exists_ne (0 : V n)
    refine ⟨((‖v‖⁻¹ : ℝ) : 𝕜) • v, ?_⟩
    rw [norm_smul, RCLike.norm_ofReal, abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hv)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]
  choose h hh using hex
  let gfun : ∀ n, V n := fun n ↦ (((1 / (n + 1 : ℝ) : ℝ) : 𝕜)) • h n
  have hnorm_sq : ∀ n, ‖gfun n‖ ^ 2 = 1 / ((n + 1 : ℕ) : ℝ) ^ 2 := fun n ↦ by
    rw [norm_smul, RCLike.norm_ofReal, abs_of_pos (one_div_pos.mpr (by positivity)), hh n,
      mul_one, div_pow, one_pow, Nat.cast_add, Nat.cast_one]
  have hzeta : HasSum (fun n : ℕ ↦ 1 / ((n + 1 : ℕ) : ℝ) ^ 2) (Real.pi ^ 2 / 6) := by
    simpa [Finset.sum_range_one] using (hasSum_nat_add_iff' 1).mpr hasSum_zeta_two
  let g : lp V 2 := ⟨gfun, (memℓp_gen_iff h2).mpr <| hzeta.summable.congr fun n ↦ by
    simpa [ENNReal.toReal_ofNat, Real.rpow_two] using (hnorm_sq n).symm⟩
  have hgnorm : ‖g‖ ^ 2 = Real.pi ^ 2 / 6 := by
    rw [show ‖g‖ ^ 2 = ∑' n, ‖g n‖ ^ 2 by
      simpa [ENNReal.toReal_ofNat, Real.rpow_two] using lp.norm_rpow_eq_tsum h2 g]
    simp_rw [show ∀ n, ‖g n‖ ^ 2 = 1 / ((n + 1 : ℕ) : ℝ) ^ 2 from hnorm_sq]
    exact hzeta.tsum_eq
  refine ⟨g, hgnorm, fun n ↦ (bijective_invSqrtScale (𝕜 := 𝕜) (V := V) n).2 (g n), ?_⟩
  rintro ⟨f, hf⟩
  have hf_eq : ∀ n, ‖f n‖ ^ 2 = 1 / ((n + 1 : ℕ) : ℝ) := fun n ↦ by
    have hpos_n : 0 < (n + 1 : ℝ) := by positivity
    have hcoord : invSqrtScale (𝕜 := 𝕜) V n (f n) = g n := by
      simpa using congrArg (fun w : lp V 2 ↦ w n) hf
    have hfn : f n = (((1 / Real.sqrt (n + 1 : ℝ) : ℝ) : 𝕜)) • h n := by
      apply (bijective_invSqrtScale (𝕜 := 𝕜) (V := V) n).1
      rw [hcoord, invSqrtScale_apply, smul_smul, ← map_mul, one_div_mul_one_div,
        Real.mul_self_sqrt hpos_n.le]
    rw [hfn, norm_smul, RCLike.norm_ofReal, abs_of_pos (one_div_pos.mpr (Real.sqrt_pos.mpr hpos_n)),
      hh n, mul_one, one_div, inv_pow, Real.sq_sqrt hpos_n.le, ← one_div, Nat.cast_add,
      Nat.cast_one]
  exact Real.not_summable_one_div_natCast <|
    (summable_nat_add_iff (f := fun n : ℕ ↦ 1 / (n : ℝ)) 1).mp <|
      ((lp.memℓp f).summable h2).congr fun n ↦ by
        simpa [ENNReal.toReal_ofNat, Real.rpow_two] using hf_eq n

/-- Although every `invSqrtScale V n` is bijective and the family is completely bounded,
`blockDiagCLM (invSqrtScale V) _` is not surjective when every `V n` is nontrivial. -/
theorem not_surjective_blockDiagCLM_invSqrtScale [∀ n, Nontrivial (V n)] :
    ¬ Function.Surjective (blockDiagCLM (invSqrtScale (𝕜 := 𝕜) V)
      (isCompletelyBounded_invSqrtScale (𝕜 := 𝕜) (V := V))) := by
  intro hsurj
  obtain ⟨g, _, _, hg_not⟩ :=
    exists_mem_directSumSubmodule_range_not_mem_range_invSqrtScale (𝕜 := 𝕜) (V := V)
  obtain ⟨f, hf⟩ := hsurj g; exact hg_not ⟨f, hf⟩

/-- When `V n` is complete and nontrivial, `‖(invSqrtScale V n)⁺‖ = √(n + 1)`. -/
theorem norm_moorePenrose_invSqrtScale [∀ n, CompleteSpace (V n)] (n : ℕ) [Nontrivial (V n)]
    (hclosed : IsClosed (LinearMap.range (invSqrtScale (𝕜 := 𝕜) V n).toLinearMap : Set (V n)) := by
      rw [LinearMap.range_eq_top.mpr (bijective_invSqrtScale (𝕜 := 𝕜) (V := V) n).2]
      exact isClosed_univ) :
    ‖(invSqrtScale (𝕜 := 𝕜) V n).moorePenrose hclosed‖ = Real.sqrt (n + 1 : ℝ) := by
  have hpos : 0 < Real.sqrt (n + 1 : ℝ) := Real.sqrt_pos.mpr (by positivity)
  have hmp_eq : (invSqrtScale (𝕜 := 𝕜) V n).moorePenrose hclosed =
      ((Real.sqrt (n + 1 : ℝ) : ℝ) : 𝕜) • ContinuousLinearMap.id 𝕜 (V n) := by
    ext y; apply (bijective_invSqrtScale (𝕜 := 𝕜) (V := V) n).1
    have hlhs := (invSqrtScale (𝕜 := 𝕜) V n).apply_moorePenrose_of_mem_range hclosed
      (y := y) (LinearMap.range_eq_top.mpr (bijective_invSqrtScale (𝕜 := 𝕜) (V := V) n).2 ▸ trivial)
    rw [hlhs, smul_apply, ContinuousLinearMap.id_apply, invSqrtScale_apply, smul_smul, ← map_mul,
      one_div_mul_cancel hpos.ne', map_one, one_smul]
  rw [hmp_eq, norm_smul, RCLike.norm_ofReal, abs_of_pos hpos, ContinuousLinearMap.norm_id, mul_one]

/-- The Moore–Penrose pseudoinverses of `invSqrtScale V n` fail to be completely bounded when
every `V n` is complete and nontrivial. -/
theorem not_isCompletelyBounded_moorePenrose_invSqrtScale
    [∀ n, CompleteSpace (V n)] [∀ n, Nontrivial (V n)] :
    ¬ IsCompletelyBounded (fun n ↦ (invSqrtScale (𝕜 := 𝕜) V n).moorePenrose (by
      rw [LinearMap.range_eq_top.mpr (bijective_invSqrtScale (𝕜 := 𝕜) (V := V) n).2]
      exact isClosed_univ)) := by
  rintro ⟨C, _, hC⟩; obtain ⟨n, hn⟩ := exists_nat_gt (C ^ 2)
  have hnorm := hC n; rw [norm_moorePenrose_invSqrtScale (𝕜 := 𝕜) (V := V) n] at hnorm
  have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hnorm 2
  rw [Real.sq_sqrt (by positivity)] at hsq; linarith

end Counterexample

end Papers.arxiv_2303_15129
