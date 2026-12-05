module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marius-Constantin Dinu, Markus Holzleitner,
   Maximilian Beck, Hoan Duc Nguyen, Andrea Huber, Hamid Eghbal-zadeh, Bernhard A. Moser, Sergei
   Pereverzyev, Sepp Hochreiter, Werner Zellinger, "Addressing Parameter Choice Issues in
   Unsupervised Domain Adaptation by Aggregation", arXiv:2305.01281 (v1),
   https://arxiv.org/abs/2305.01281. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.PositiveDefinite.KernelOperations
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.InnerProductSpace.Reproducing.Operations
public import Papers.arxiv_2305_01281.RKHSModel

/-!
# Construction of Vector-Valued Reproducing Kernel Hilbert Spaces

Formalizes the reproducing kernel Hilbert space constructions of Appendix B (`\label{sec:spaces}`)
and Section 3 of `arXiv:2305.01281v1` under standard Lean axioms:

1. **Finite-span vector-valued RKHS (`FiniteSpanRKHS`)**: any finite family `g : Fin r → X → Y` of
   functions into a real Hilbert space `Y` generates a finite-dimensional (hence separable) real
   RKHS `FiniteSpanRKHS g` realized as `(ker (spanEvalCLM g))ᗮ ⊆ EuclideanSpace ℝ (Fin r)`. When
   each `g i` is strongly measurable and uniformly bounded, `FiniteSpanRKHS g` satisfies
   `IsRKHSModelSpace`.
2. **Single-function outer-kernel RKHS**: for a single function `f : X → Y`, `FiniteSpanRKHS ![f]`
   has reproducing kernel `RKHS.outerKernel ℝ f` (reducing to `(x, y) ↦ f x * f y` when `Y = ℝ`),
   and is one-dimensional with unit-norm generator whenever `f` is not identically zero.
3. **Compact-domain continuous models + regression function
   (`exists_rkhsModelSpace_of_continuous_models`)**:
   given continuous models `f : Fin l → X → Y` on a compact measurable space `X` with
   `[OpensMeasurableSpace X]` into a separable real Hilbert space `Y`, together with a bounded
   strongly measurable regression function `fReg : X → Y`, `FiniteSpanRKHS (Fin.cons fReg f)` is a
   separable RKHS satisfying `IsRKHSModelSpace` and containing every `f k` as well as `fReg`.
4. **Aronszajn–Godement sum of RKHSs on `RKHS.Add'.sumSpace`**: reuses Mathlib's canonical quotient
   sum RKHS `RKHS.Add'.sumSpace H₁ H₂` and `PaperLib.Analysis.PositiveDefinite.KernelOperations`
   (`RKHS.Add'.sumLeftCLM`, `RKHS.Add'.sumRightCLM`), establishing `separableSpace_sumSpace`,
   `IsRKHSModelSpace.sumSpace` with trace bound `κ₁ + κ₂`, and the iterated finite-sequence sum
   RKHS theorem `exists_rkhsModelSpace_fin_sum` for `(H_k)_{k=0}^r`.

## Main declarations
- `spanEvalCLM`, `FiniteSpanRKHS`, `finiteSpanGen`, `isRKHSModelSpace_finiteSpanRKHS`
- `kernel_finiteSpanRKHS_singleton`, `kernel_finiteSpanRKHS_singleton_real`,
  `norm_finiteSpanGen_singleton_zero`, `finrank_finiteSpanRKHS_singleton`
- `exists_rkhsModelSpace_of_continuous_models`
- `separableSpace_sumSpace`, `IsRKHSModelSpace.sumSpace`, `exists_rkhsModelSpace_fin_sum`

## Source correspondence
- Section 3 (proof outline of Theorem 1): existence of a common RKHS containing continuous models
  `f₁, ..., f_l` on compact `X` and the bounded regression function `f_q`.
- Appendix B (`\label{sec:spaces}`): single-function outer kernel `k(x, y) = f(x) f(y)`,
  vector-valued extension, and Aronszajn–Godement sum of finite sequences of RKHSs.
-/

namespace Papers.arxiv_2305_01281

open MeasureTheory ContinuousLinearMap InnerProductSpace Filter Set Submodule TopologicalSpace
open scoped BigOperators InnerProductSpace ENNReal Topology

public section

section OrthogonalKerHelpers

private lemma operatorTrace_adjoint_comp_eq_sq_hsNorm' {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    (T : E →L[ℝ] F) :
    (adjoint T ∘L T).operatorTrace = T.hilbertSchmidtNorm ^ 2 := by
  have hsq : T.hilbertSchmidtInner T = T.hilbertSchmidtNorm ^ 2 := by
    simpa using T.hilbertSchmidtInner_self_eq_sq_hilbertSchmidtNorm
  rw [operatorTrace_def, ← hsq, hilbertSchmidtInner_def]
  refine tsum_congr fun i ↦ ?_
  rw [comp_apply, adjoint_inner_right]

private lemma toContinuousLinearMap_finset_sum {ι E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    (s : Finset ι) (f : ι → TauCeti.HilbertSchmidtOp ℝ E F) :
    (∑ i ∈ s, f i).toContinuousLinearMap = ∑ i ∈ s, (f i).toContinuousLinearMap := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty]
    rfl
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_add, ih]

private instance instCompleteSpaceKerCLM {E Z : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [TopologicalSpace Z] [T1Space Z] [AddCommMonoid Z] [Module ℝ Z]
    (Φ : E →L[ℝ] Z) :
    CompleteSpace (LinearMap.ker Φ.toLinearMap) :=
  (ContinuousLinearMap.isClosed_ker Φ).completeSpace_coe

private lemma eval_starProjection_kerOrtho {X Y E : Type*}
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (Φ : E →L[ℝ] (X → Y)) (u : E) :
    Φ ((LinearMap.ker Φ.toLinearMap)ᗮ.starProjection u) = Φ u := by
  let K : Submodule ℝ E := LinearMap.ker Φ.toLinearMap
  have hcomplete : CompleteSpace K := instCompleteSpaceKerCLM Φ
  have hortho : K.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace K
  have hmem : u - Kᗮ.starProjection u ∈ Kᗮᗮ := Submodule.sub_starProjection_mem_orthogonal u
  rw [Submodule.orthogonal_orthogonal] at hmem
  have hzero : Φ (u - Kᗮ.starProjection u) = 0 := LinearMap.mem_ker.mp hmem
  rw [map_sub, sub_eq_zero] at hzero
  exact hzero.symm

private lemma kerOrtho_coeCLM_injective {X Y E : Type*}
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (Φ : E →L[ℝ] (X → Y)) :
    Function.Injective (Φ.comp (LinearMap.ker Φ.toLinearMap)ᗮ.subtypeL :
      (LinearMap.ker Φ.toLinearMap)ᗮ → (X → Y)) := by
  refine (injective_iff_map_eq_zero _).mpr fun w hw ↦ ?_
  have hmem_ker : (w : E) ∈ LinearMap.ker Φ.toLinearMap := LinearMap.mem_ker.mpr hw
  have hbot : (w : E) ∈ (LinearMap.ker Φ.toLinearMap) ⊓ (LinearMap.ker Φ.toLinearMap)ᗮ :=
    ⟨hmem_ker, w.2⟩
  rw [Submodule.inf_orthogonal_eq_bot, Submodule.mem_bot] at hbot
  exact Subtype.ext hbot

private lemma mem_kerOrtho_of_inner_eq_eval {X Y E : Type*}
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (Φ : E →L[ℝ] (X → Y)) {L : X → Y →L[ℝ] E}
    (hL : ∀ x v u, ⟪L x v, u⟫_ℝ = ⟪v, Φ u x⟫_ℝ) (x : X) (v : Y) :
    L x v ∈ (LinearMap.ker Φ.toLinearMap)ᗮ := by
  rw [Submodule.mem_orthogonal]
  intro u hu
  have hzero : Φ u = 0 := LinearMap.mem_ker.mp hu
  rw [real_inner_comm, hL x v u, hzero, Pi.zero_apply, inner_zero_right]

end OrthogonalKerHelpers

/-! ### Finite-span vector-valued RKHS -/

section FiniteSpanRKHS

variable {X Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

/-- Continuous linear map evaluating a coefficient vector `c : EuclideanSpace ℝ (Fin r)` as the
linear combination `x ↦ ∑ i, c i • g i x`. -/
noncomputable def spanEvalCLM {r : ℕ} (g : Fin r → X → Y) :
    EuclideanSpace ℝ (Fin r) →L[ℝ] (X → Y) :=
  ContinuousLinearMap.pi fun x ↦ ∑ i : Fin r, (EuclideanSpace.proj i).smulRight (g i x)

theorem spanEvalCLM_def {r : ℕ} (g : Fin r → X → Y) :
    spanEvalCLM g =
      ContinuousLinearMap.pi fun x ↦ ∑ i : Fin r, (EuclideanSpace.proj i).smulRight (g i x) := by
  rw [spanEvalCLM]

@[simp, grind =]
theorem spanEvalCLM_apply {r : ℕ} (g : Fin r → X → Y) (c : EuclideanSpace ℝ (Fin r)) (x : X) :
    spanEvalCLM g c x = ∑ i : Fin r, c i • g i x := by
  rw [spanEvalCLM_def, ContinuousLinearMap.pi_apply, sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [smulRight_apply, EuclideanSpace.coe_proj]

/-- Finite-dimensional real reproducing kernel Hilbert space spanned by a finite family
`g : Fin r → X → Y`, realized as `(ker (spanEvalCLM g))ᗮ ⊆ EuclideanSpace ℝ (Fin r)`. -/
@[expose] def FiniteSpanRKHS {r : ℕ} (g : Fin r → X → Y) : Type :=
  (LinearMap.ker (spanEvalCLM g).toLinearMap)ᗮ

/-- `NormedAddCommGroup` structure on `FiniteSpanRKHS g` inherited from `EuclideanSpace ℝ (Fin r)`.
-/
noncomputable instance instNormedAddCommGroupFiniteSpanRKHS {r : ℕ} (g : Fin r → X → Y) :
    NormedAddCommGroup (FiniteSpanRKHS g) :=
  inferInstanceAs (NormedAddCommGroup (LinearMap.ker (spanEvalCLM g).toLinearMap)ᗮ)

/-- `InnerProductSpace ℝ` structure on `FiniteSpanRKHS g`. -/
noncomputable instance instInnerProductSpaceFiniteSpanRKHS {r : ℕ} (g : Fin r → X → Y) :
    InnerProductSpace ℝ (FiniteSpanRKHS g) :=
  inferInstanceAs (InnerProductSpace ℝ (LinearMap.ker (spanEvalCLM g).toLinearMap)ᗮ)

/-- Completeness of `FiniteSpanRKHS g` as a closed orthogonal complement in `EuclideanSpace`. -/
instance instCompleteSpaceFiniteSpanRKHS {r : ℕ} (g : Fin r → X → Y) :
    CompleteSpace (FiniteSpanRKHS g) :=
  inferInstanceAs (CompleteSpace (LinearMap.ker (spanEvalCLM g).toLinearMap)ᗮ)

/-- Separability of `FiniteSpanRKHS g`. -/
instance instSeparableSpaceFiniteSpanRKHS {r : ℕ} (g : Fin r → X → Y) :
    SeparableSpace (FiniteSpanRKHS g) :=
  inferInstanceAs (SeparableSpace (LinearMap.ker (spanEvalCLM g).toLinearMap)ᗮ)

/-- Finite dimensionality of `FiniteSpanRKHS g` over `ℝ`. -/
instance instFiniteDimensionalFiniteSpanRKHS {r : ℕ} (g : Fin r → X → Y) :
    FiniteDimensional ℝ (FiniteSpanRKHS g) :=
  inferInstanceAs (FiniteDimensional ℝ (LinearMap.ker (spanEvalCLM g).toLinearMap)ᗮ)

/-- `RKHS ℝ (FiniteSpanRKHS g) X Y` instance via pointwise evaluation of `(ker (spanEvalCLM g))ᗮ`.
-/
noncomputable instance instRKHSFiniteSpanRKHS {r : ℕ} (g : Fin r → X → Y) :
    RKHS ℝ (FiniteSpanRKHS g) X Y where
  coeCLM := (spanEvalCLM g).comp (LinearMap.ker (spanEvalCLM g).toLinearMap)ᗮ.subtypeL
  coeCLM_injective := by exact kerOrtho_coeCLM_injective (spanEvalCLM g)

/-- Canonical linear isometric embedding of `FiniteSpanRKHS g` into `EuclideanSpace ℝ (Fin r)`. -/
noncomputable def finiteSpanToEuclidean {r : ℕ} (g : Fin r → X → Y) :
    FiniteSpanRKHS g →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin r) :=
  (LinearMap.ker (spanEvalCLM g).toLinearMap)ᗮ.subtypeₗᵢ

/-- Orthogonal projection from `EuclideanSpace ℝ (Fin r)` onto `FiniteSpanRKHS g`. -/
noncomputable def euclideanToFiniteSpan {r : ℕ} (g : Fin r → X → Y) :
    EuclideanSpace ℝ (Fin r) →L[ℝ] FiniteSpanRKHS g :=
  (LinearMap.ker (spanEvalCLM g).toLinearMap)ᗮ.orthogonalProjectionOnto

/-- Evaluating `spanEvalCLM g (finiteSpanToEuclidean g h) x` recovers the function value `h x`. -/
theorem spanEvalCLM_finiteSpanToEuclidean {r : ℕ} (g : Fin r → X → Y)
    (h : FiniteSpanRKHS g) (x : X) :
    spanEvalCLM g (finiteSpanToEuclidean g h) x = h x := by
  rw [finiteSpanToEuclidean]
  rfl

@[simp, grind =]
theorem euclideanToFiniteSpan_eval {r : ℕ} (g : Fin r → X → Y)
    (c : EuclideanSpace ℝ (Fin r)) (x : X) :
    (euclideanToFiniteSpan g c) x = spanEvalCLM g c x := by
  rw [euclideanToFiniteSpan]
  change spanEvalCLM g (((LinearMap.ker (spanEvalCLM g).toLinearMap)ᗮ.orthogonalProjectionOnto c :
    (LinearMap.ker (spanEvalCLM g).toLinearMap)ᗮ) : EuclideanSpace ℝ (Fin r)) x =
      spanEvalCLM g c x
  rw [Submodule.coe_orthogonalProjectionOnto_apply, eval_starProjection_kerOrtho (spanEvalCLM g) c]

/-- The orthogonal projection `euclideanToFiniteSpan g` has operator norm at most `1`. -/
theorem norm_euclideanToFiniteSpan_le {r : ℕ} (g : Fin r → X → Y) :
    ‖euclideanToFiniteSpan g‖ ≤ 1 :=
  Submodule.orthogonalProjectionOnto_norm_le (LinearMap.ker (spanEvalCLM g).toLinearMap)ᗮ

/-- The `i`-th generator in `FiniteSpanRKHS g`, defined as the orthogonal projection of the
`i`-th standard basis vector of `EuclideanSpace ℝ (Fin r)`. -/
noncomputable def finiteSpanGen {r : ℕ} (g : Fin r → X → Y) (i : Fin r) : FiniteSpanRKHS g :=
  euclideanToFiniteSpan g (EuclideanSpace.single i (1 : ℝ))

theorem finiteSpanGen_def {r : ℕ} (g : Fin r → X → Y) (i : Fin r) :
    finiteSpanGen g i = euclideanToFiniteSpan g (EuclideanSpace.single i (1 : ℝ)) := by
  rw [finiteSpanGen]

/-- Evaluating `finiteSpanGen g i` at any `x : X` recovers `g i x`. -/
@[simp, grind =]
theorem finiteSpanGen_apply {r : ℕ} (g : Fin r → X → Y) (i : Fin r) (x : X) :
    (finiteSpanGen g i : FiniteSpanRKHS g) x = g i x := by
  rw [finiteSpanGen_def, euclideanToFiniteSpan_eval, spanEvalCLM_apply]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    simp [hji]
  · intro hi
    exact False.elim (hi (Finset.mem_univ i))

/-- Every canonical generator `finiteSpanGen g i` has norm at most `1`. -/
theorem norm_finiteSpanGen_le_one {r : ℕ} (g : Fin r → X → Y) (i : Fin r) :
    ‖finiteSpanGen g i‖ ≤ 1 := by
  rw [finiteSpanGen_def]
  calc
    ‖euclideanToFiniteSpan g (EuclideanSpace.single i (1 : ℝ))‖ ≤
        ‖EuclideanSpace.single i (1 : ℝ)‖ :=
      Submodule.norm_orthogonalProjectionOnto_apply_le
        (LinearMap.ker (spanEvalCLM g).toLinearMap)ᗮ _
    _ = 1 := (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin r)).1 i

private noncomputable def spanRawKerCLM {r : ℕ} (g : Fin r → X → Y) (x : X) :
    Y →L[ℝ] EuclideanSpace ℝ (Fin r) :=
  ∑ i : Fin r, (innerSL ℝ (g i x)).smulRight (EuclideanSpace.single i (1 : ℝ))

private lemma spanRawKerCLM_apply {r : ℕ} (g : Fin r → X → Y) (x : X) (v : Y) :
    spanRawKerCLM g x v = WithLp.toLp 2 fun i : Fin r ↦ ⟪g i x, v⟫_ℝ := by
  refine ext_inner_right ℝ fun u ↦ ?_
  rw [spanRawKerCLM, sum_apply, sum_inner]
  have h1 :
      ∑ i : Fin r,
          ⟪((innerSL ℝ (g i x)).smulRight (EuclideanSpace.single i (1 : ℝ))) v, u⟫_ℝ =
        ∑ i : Fin r, ⟪g i x, v⟫_ℝ * u i := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [smulRight_apply, innerSL_apply_apply, real_inner_smul_left,
      EuclideanSpace.inner_single_left, RCLike.conj_to_real, one_mul]
  rw [h1, EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial, dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

private lemma inner_spanRawKerCLM_eq_eval {r : ℕ} (g : Fin r → X → Y) (x : X) (v : Y)
    (c : EuclideanSpace ℝ (Fin r)) :
    ⟪spanRawKerCLM g x v, c⟫_ℝ = ⟪v, spanEvalCLM g c x⟫_ℝ := by
  rw [spanRawKerCLM_apply, spanEvalCLM_apply, inner_sum]
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial, dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [inner_smul_right, real_inner_comm]

section CompleteY

variable [CompleteSpace Y]

/-- Explicit operator formula for `RKHS.kerFun (FiniteSpanRKHS g) x` as the orthogonal projection
of `∑ i, (innerSL ℝ (g i x)).smulRight (EuclideanSpace.single i 1)`. -/
theorem kerFun_finiteSpanRKHS {r : ℕ} (g : Fin r → X → Y) (x : X) :
    RKHS.kerFun (FiniteSpanRKHS g) x =
      euclideanToFiniteSpan g ∘L
        ∑ i : Fin r, (innerSL ℝ (g i x)).smulRight (EuclideanSpace.single i (1 : ℝ)) := by
  ext1 v
  refine ext_inner_right ℝ fun w ↦ ?_
  have hmem : spanRawKerCLM g x v ∈ (LinearMap.ker (spanEvalCLM g).toLinearMap)ᗮ :=
    mem_kerOrtho_of_inner_eq_eval (spanEvalCLM g) (inner_spanRawKerCLM_eq_eval g) x v
  have hproj :
      finiteSpanToEuclidean g (euclideanToFiniteSpan g (spanRawKerCLM g x v)) =
        spanRawKerCLM g x v := by
    change (((LinearMap.ker (spanEvalCLM g).toLinearMap)ᗮ.orthogonalProjectionOnto
      (spanRawKerCLM g x v) : (LinearMap.ker (spanEvalCLM g).toLinearMap)ᗮ) :
      EuclideanSpace ℝ (Fin r)) = spanRawKerCLM g x v
    rw [Submodule.coe_orthogonalProjectionOnto_apply, Submodule.starProjection_eq_self_iff]
    exact hmem
  rw [RKHS.kerFun_inner, comp_apply, ← spanRawKerCLM, ← (finiteSpanToEuclidean g).inner_map_map,
    hproj, inner_spanRawKerCLM_eq_eval, spanEvalCLM_finiteSpanToEuclidean]

/-- Explicit vector formula for `RKHS.kerFun (FiniteSpanRKHS g) x v`. -/
theorem kerFun_finiteSpanRKHS_apply {r : ℕ} (g : Fin r → X → Y) (x : X) (v : Y) :
    RKHS.kerFun (FiniteSpanRKHS g) x v =
      euclideanToFiniteSpan g (WithLp.toLp 2 fun i : Fin r ↦ ⟪g i x, v⟫_ℝ) := by
  rw [kerFun_finiteSpanRKHS, comp_apply, ← spanRawKerCLM, spanRawKerCLM_apply]

/-- Embedding `RKHS.kerFun (FiniteSpanRKHS g) x v` into `EuclideanSpace ℝ (Fin r)` yields
`WithLp.toLp 2 (fun i ↦ ⟪g i x, v⟫_ℝ)` directly because this vector already lies in
`(ker (spanEvalCLM g))ᗮ`. -/
@[simp, grind =]
theorem finiteSpanToEuclidean_kerFun {r : ℕ} (g : Fin r → X → Y) (x : X) (v : Y) :
    finiteSpanToEuclidean g (RKHS.kerFun (FiniteSpanRKHS g) x v) =
      WithLp.toLp 2 fun i : Fin r ↦ ⟪g i x, v⟫_ℝ := by
  have hmem : spanRawKerCLM g x v ∈ (LinearMap.ker (spanEvalCLM g).toLinearMap)ᗮ :=
    mem_kerOrtho_of_inner_eq_eval (spanEvalCLM g) (inner_spanRawKerCLM_eq_eval g) x v
  rw [kerFun_finiteSpanRKHS, comp_apply, ← spanRawKerCLM, ← spanRawKerCLM_apply]
  change (((LinearMap.ker (spanEvalCLM g).toLinearMap)ᗮ.orthogonalProjectionOnto
    (spanRawKerCLM g x v) : (LinearMap.ker (spanEvalCLM g).toLinearMap)ᗮ) :
    EuclideanSpace ℝ (Fin r)) = spanRawKerCLM g x v
  rw [Submodule.coe_orthogonalProjectionOnto_apply, Submodule.starProjection_eq_self_iff]
  exact hmem

/-- Inner product of kernel sections in `FiniteSpanRKHS g`. -/
theorem inner_kerFun_finiteSpanRKHS {r : ℕ} (g : Fin r → X → Y) (t x : X) (v w : Y) :
    ⟪RKHS.kerFun (FiniteSpanRKHS g) t v, RKHS.kerFun (FiniteSpanRKHS g) x w⟫_ℝ =
      ∑ i : Fin r, ⟪g i t, v⟫_ℝ * ⟪g i x, w⟫_ℝ := by
  rw [← (finiteSpanToEuclidean g).inner_map_map, finiteSpanToEuclidean_kerFun,
    finiteSpanToEuclidean_kerFun, EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial, dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

/-- The reproducing kernel of `FiniteSpanRKHS g` is the sum of the outer kernels of `g i`. -/
theorem kernel_finiteSpanRKHS {r : ℕ} (g : Fin r → X → Y) :
    RKHS.kernel (FiniteSpanRKHS g) = ∑ i : Fin r, RKHS.outerKernel ℝ (g i) := by
  ext x y v
  refine ext_inner_right ℝ fun w ↦ ?_
  rw [RKHS.kernel_inner, inner_kerFun_finiteSpanRKHS, Matrix.sum_apply, sum_apply, sum_inner]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [RKHS.outerKernel_inner, RCLike.conj_to_real]

/-- Any finite family `g : Fin r → X → Y` of uniformly bounded strongly measurable maps generates
a vector-valued RKHS `FiniteSpanRKHS g` satisfying `IsRKHSModelSpace`. -/
theorem isRKHSModelSpace_finiteSpanRKHS [MeasurableSpace X] {r : ℕ} {g : Fin r → X → Y}
    (hg_meas : ∀ i, StronglyMeasurable (g i))
    {M : ℝ} (hM_nonneg : 0 ≤ M) (hg_bound : ∀ i x, ‖g i x‖ ≤ M) :
    IsRKHSModelSpace (FiniteSpanRKHS g) ((r : ℝ) ^ 2 * M ^ 2 + 1) := by
  have hκ_pos : 0 < (r : ℝ) ^ 2 * M ^ 2 + 1 :=
    add_pos_of_nonneg_of_pos (mul_nonneg (sq_nonneg _) (pow_nonneg hM_nonneg 2)) zero_lt_one
  have h_hs_bound : ∀ x : X, (RKHS.kerFun (FiniteSpanRKHS g) x).IsHilbertSchmidt ∧
      (RKHS.kerFun (FiniteSpanRKHS g) x).hilbertSchmidtNorm ≤ (r : ℝ) * M := by
    intro x
    let S : TauCeti.HilbertSchmidtOp ℝ Y (EuclideanSpace ℝ (Fin r)) :=
      ∑ i : Fin r, TauCeti.HilbertSchmidtOp.rankOne (g i x) (EuclideanSpace.single i (1 : ℝ))
    let T : TauCeti.HilbertSchmidtOp ℝ Y (FiniteSpanRKHS g) :=
      TauCeti.HilbertSchmidtOp.postComp (euclideanToFiniteSpan g) S
    have hT_eq : T.toContinuousLinearMap = RKHS.kerFun (FiniteSpanRKHS g) x := by
      rw [TauCeti.HilbertSchmidtOp.toContinuousLinearMap_postComp, kerFun_finiteSpanRKHS]
      congr 1
      rw [toContinuousLinearMap_finset_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [TauCeti.HilbertSchmidtOp.toContinuousLinearMap_rankOne]
    refine ⟨hT_eq ▸ T.isHilbertSchmidt_toContinuousLinearMap, ?_⟩
    rw [← hT_eq, ← TauCeti.HilbertSchmidtOp.norm_eq_hilbertSchmidtNorm]
    calc
      ‖T‖ ≤ ‖euclideanToFiniteSpan g‖ * ‖S‖ :=
        TauCeti.HilbertSchmidtOp.norm_postComp_apply_le _ _
      _ ≤ 1 * ‖S‖ := mul_le_mul_of_nonneg_right (norm_euclideanToFiniteSpan_le g) (norm_nonneg S)
      _ = ‖S‖ := one_mul ‖S‖
      _ ≤ ∑ i : Fin r,
          ‖TauCeti.HilbertSchmidtOp.rankOne (g i x) (EuclideanSpace.single i (1 : ℝ))‖ :=
        norm_sum_le _ _
      _ ≤ ∑ _i : Fin r, M := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [TauCeti.HilbertSchmidtOp.norm_rankOne,
          (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin r)).1 i, mul_one]
        exact hg_bound i x
      _ = (r : ℝ) * M := by simp
  rw [isRKHSModelSpace_iff]
  refine ⟨hκ_pos, fun x ↦ (h_hs_bound x).1, ?_, ?_⟩
  · intro v w
    have h_eq :
        (fun p : X × X ↦
          ⟪RKHS.kerFun (FiniteSpanRKHS g) p.2 v, RKHS.kerFun (FiniteSpanRKHS g) p.1 w⟫_ℝ) =
        fun p : X × X ↦ ∑ i : Fin r, ⟪g i p.2, v⟫_ℝ * ⟪g i p.1, w⟫_ℝ := by
      funext p
      exact inner_kerFun_finiteSpanRKHS g p.2 p.1 v w
    rw [h_eq]
    refine Finset.measurable_sum _ fun i _ ↦ ?_
    have hm_snd : Measurable fun p : X × X ↦ ⟪g i p.2, v⟫_ℝ :=
      ((hg_meas i).inner stronglyMeasurable_const).measurable.comp measurable_snd
    have hm_fst : Measurable fun p : X × X ↦ ⟪g i p.1, w⟫_ℝ :=
      ((hg_meas i).inner stronglyMeasurable_const).measurable.comp measurable_fst
    exact hm_snd.mul hm_fst
  · intro x
    rw [operatorTrace_adjoint_comp_eq_sq_hsNorm']
    have hle : (RKHS.kerFun (FiniteSpanRKHS g) x).hilbertSchmidtNorm ^ 2 ≤ ((r : ℝ) * M) ^ 2 :=
      pow_le_pow_left₀ (hilbertSchmidtNorm_nonneg _) (h_hs_bound x).2 2
    linarith [hle]

end CompleteY

end FiniteSpanRKHS

/-! ### Single-function outer-kernel RKHS -/

section SingletonOuterKernel

variable {X Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

private lemma ker_spanEvalCLM_singleton_eq_bot {f : X → Y} (hf : ∃ x₀, f x₀ ≠ 0) :
    LinearMap.ker (spanEvalCLM ![f]).toLinearMap = ⊥ := by
  obtain ⟨x₀, hx₀⟩ := hf
  rw [Submodule.eq_bot_iff]
  intro c hc
  have hzero : spanEvalCLM ![f] c = 0 := LinearMap.mem_ker.mp hc
  have hval : spanEvalCLM ![f] c x₀ = 0 := by rw [hzero, Pi.zero_apply]
  rw [spanEvalCLM_apply, Fin.sum_univ_one, Matrix.cons_val_zero, smul_eq_zero] at hval
  have hc0 : c 0 = 0 := hval.resolve_right hx₀
  ext i
  fin_cases i
  exact hc0

/-- When `f : X → Y` is not identically zero, the single generator `finiteSpanGen ![f] 0` has unit
norm. -/
theorem norm_finiteSpanGen_singleton_zero {f : X → Y} (hf : ∃ x₀, f x₀ ≠ 0) :
    ‖finiteSpanGen ![f] 0‖ = 1 := by
  have htop : (LinearMap.ker (spanEvalCLM ![f]).toLinearMap)ᗮ = ⊤ := by
    rw [ker_spanEvalCLM_singleton_eq_bot hf, Submodule.bot_orthogonal_eq_top]
  have hmem : EuclideanSpace.single (0 : Fin 1) (1 : ℝ) ∈
      (LinearMap.ker (spanEvalCLM ![f]).toLinearMap)ᗮ := by
    rw [htop]
    trivial
  change ‖(LinearMap.ker (spanEvalCLM ![f]).toLinearMap)ᗮ.orthogonalProjectionOnto
    (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))‖ = 1
  rw [Submodule.norm_orthogonalProjectionOnto_apply _ hmem]
  exact (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 1)).1 0

/-- When `f : X → Y` is not identically zero, `FiniteSpanRKHS ![f]` has dimension `1`. -/
theorem finrank_finiteSpanRKHS_singleton {f : X → Y} (hf : ∃ x₀, f x₀ ≠ 0) :
    Module.finrank ℝ (FiniteSpanRKHS ![f]) = 1 := by
  change Module.finrank ℝ (LinearMap.ker (spanEvalCLM ![f]).toLinearMap)ᗮ = 1
  rw [ker_spanEvalCLM_singleton_eq_bot hf, Submodule.bot_orthogonal_eq_top,
    finrank_top, finrank_euclideanSpace, Fintype.card_fin]

/-- For a single function `f : X → Y`, the reproducing kernel of `FiniteSpanRKHS ![f]` is the
rank-one outer kernel `(x, y) ↦ rankOne ℝ (f x) (f y)`. -/
@[simp]
theorem kernel_finiteSpanRKHS_singleton [CompleteSpace Y] (f : X → Y) (x y : X) :
    RKHS.kernel (FiniteSpanRKHS ![f]) x y = RKHS.outerKernel ℝ f x y := by
  rw [kernel_finiteSpanRKHS, Matrix.sum_apply, Fin.sum_univ_one, Matrix.cons_val_zero]

/-- For a scalar function `f : X → ℝ`, the reproducing kernel entry of `FiniteSpanRKHS ![f]` acts
on `1 : ℝ` by `f x * f y`. -/
theorem kernel_finiteSpanRKHS_singleton_real (f : X → ℝ) (x y : X) :
    RKHS.kernel (FiniteSpanRKHS ![f]) x y 1 = f x * f y := by
  rw [kernel_finiteSpanRKHS_singleton, RKHS.outerKernel_apply, rankOne_apply]
  simp [mul_comm]

end SingletonOuterKernel

/-! ### Compact-domain continuous models and regression function -/

section ContinuousModels

/-- Given continuous models `f : Fin l → X → Y` on a compact measurable space `X` with
`[OpensMeasurableSpace X]` into a separable real Hilbert space `Y`, together with a bounded
strongly measurable regression function `fReg : X → Y`, the finite-span RKHS
`FiniteSpanRKHS (Fin.cons fReg f)` satisfies `IsRKHSModelSpace` and contains every `f k` and
`fReg`. -/
theorem exists_rkhsModelSpace_of_continuous_models {X Y : Type*}
    [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y] [SeparableSpace Y]
    {l : ℕ} {f : Fin l → X → Y} (hf : ∀ k, Continuous (f k))
    {fReg : X → Y} {y₀ : ℝ} (hy₀ : 0 ≤ y₀)
    (hfReg_meas : StronglyMeasurable fReg) (hfReg_bound : ∀ x, ‖fReg x‖ ≤ y₀) :
    ∃ κ > 0,
      IsRKHSModelSpace (FiniteSpanRKHS (Fin.cons fReg f)) κ ∧
        (∃ fH : Fin l → FiniteSpanRKHS (Fin.cons fReg f), ∀ k x, fH k x = f k x) ∧
        (∃ fRegH : FiniteSpanRKHS (Fin.cons fReg f), ∀ x, fRegH x = fReg x) := by
  let g : Fin (l + 1) → X → Y := Fin.cons fReg f
  have hg_meas : ∀ i : Fin (l + 1), StronglyMeasurable (g i) := by
    refine Fin.cases hfReg_meas ?_
    intro k
    exact (hf k).stronglyMeasurable
  have hC : ∀ k : Fin l, ∃ C : ℝ, ∀ x : X, ‖f k x‖ ≤ C := fun k ↦ by
    simpa using isCompact_univ.exists_bound_of_continuousOn (hf k).continuousOn
  choose C hC using hC
  let M : ℝ := y₀ + ∑ k : Fin l, max 0 (C k)
  have hM_nonneg : 0 ≤ M :=
    add_nonneg hy₀ (Finset.sum_nonneg fun k _ ↦ le_max_left 0 (C k))
  have hg_bound : ∀ i : Fin (l + 1), ∀ x : X, ‖g i x‖ ≤ M := by
    refine Fin.cases (fun x ↦ ?_) (fun k x ↦ ?_)
    · simp only [g, Fin.cons_zero]
      have hsum_nonneg : 0 ≤ ∑ k : Fin l, max 0 (C k) :=
        Finset.sum_nonneg fun k _ ↦ le_max_left 0 (C k)
      linarith [hfReg_bound x]
    · simp only [g, Fin.cons_succ]
      have hle_max : ‖f k x‖ ≤ max 0 (C k) := (hC k x).trans (le_max_right 0 (C k))
      have hmax_le_sum : max 0 (C k) ≤ ∑ j : Fin l, max 0 (C j) :=
        Finset.single_le_sum (fun j _ ↦ le_max_left 0 (C j)) (Finset.mem_univ k)
      linarith
  have hModel : IsRKHSModelSpace (FiniteSpanRKHS g) (((l + 1 : ℕ) : ℝ) ^ 2 * M ^ 2 + 1) :=
    isRKHSModelSpace_finiteSpanRKHS hg_meas hM_nonneg hg_bound
  have hκ_pos : 0 < ((l + 1 : ℕ) : ℝ) ^ 2 * M ^ 2 + 1 := (isRKHSModelSpace_iff _ _).mp hModel |>.1
  refine ⟨((l + 1 : ℕ) : ℝ) ^ 2 * M ^ 2 + 1, hκ_pos, hModel, ?_, ?_⟩
  · refine ⟨fun k ↦ finiteSpanGen g k.succ, fun k x ↦ ?_⟩
    rw [finiteSpanGen_apply]
    rfl
  · refine ⟨finiteSpanGen g 0, fun x ↦ ?_⟩
    rw [finiteSpanGen_apply]
    rfl

end ContinuousModels

/-! ### Aronszajn–Godement sum of RKHSs on `RKHS.Add'.sumSpace` -/

section SumSpace

section Separability

/-- Separability is preserved by Mathlib's Aronszajn–Godement quotient sum RKHS
`RKHS.Add'.sumSpace H₁ H₂`. -/
theorem separableSpace_sumSpace {X Y : Type*}
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    (H₁ H₂ : Type*)
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [RKHS ℝ H₁ X Y]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [RKHS ℝ H₂ X Y]
    [SeparableSpace H₁] [SeparableSpace H₂] :
    SeparableSpace (RKHS.Add'.sumSpace H₁ H₂) := by
  have hsep : SeparableSpace (WithLp 2 (H₁ × H₂)) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ H₁ H₂).symm.surjective.denseRange.separableSpace
      (WithLp.prodContinuousLinearEquiv 2 ℝ H₁ H₂).symm.continuous
  exact (Submodule.mkQ_surjective (RKHS.Add'.generator H₁ H₂).ker).denseRange.separableSpace
    ((RKHS.Add'.generator H₁ H₂).ker.mkQL.continuous)

end Separability

section BinaryModelSum

variable {X Y : Type*} [MeasurableSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
  {H₁ H₂ : Type*}
  [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁] [RKHS ℝ H₁ X Y]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂] [RKHS ℝ H₂ X Y]

/-- Mathlib's Aronszajn–Godement sum RKHS `RKHS.Add'.sumSpace H₁ H₂` preserves `IsRKHSModelSpace`
with additive trace bound `κ₁ + κ₂`. -/
theorem IsRKHSModelSpace.sumSpace {κ₁ κ₂ : ℝ}
    (hH₁ : IsRKHSModelSpace H₁ κ₁) (hH₂ : IsRKHSModelSpace H₂ κ₂) :
    IsRKHSModelSpace (RKHS.Add'.sumSpace H₁ H₂) (κ₁ + κ₂) := by
  obtain ⟨hκ₁, hHS₁, hMeas₁, _⟩ := (isRKHSModelSpace_iff H₁ κ₁).mp hH₁
  obtain ⟨hκ₂, hHS₂, hMeas₂, _⟩ := (isRKHSModelSpace_iff H₂ κ₂).mp hH₂
  have hκ : 0 < κ₁ + κ₂ := add_pos hκ₁ hκ₂
  have h_inner_ker (t x : X) (v w : Y) :
      ⟪RKHS.kerFun (RKHS.Add'.sumSpace H₁ H₂) t v,
          RKHS.kerFun (RKHS.Add'.sumSpace H₁ H₂) x w⟫_ℝ =
        ⟪RKHS.kerFun H₁ t v, RKHS.kerFun H₁ x w⟫_ℝ +
          ⟪RKHS.kerFun H₂ t v, RKHS.kerFun H₂ x w⟫_ℝ := by
    rw [← (RKHS.Add'.projection H₁ H₂).inner_map_map, RKHS.Add'.projection_kerFun,
      RKHS.Add'.projection_kerFun, WithLp.prod_inner_apply]
  have h_hs : ∀ x : X, (RKHS.kerFun (RKHS.Add'.sumSpace H₁ H₂) x).IsHilbertSchmidt := by
    intro x
    let S₁ : TauCeti.HilbertSchmidtOp ℝ Y (RKHS.Add'.sumSpace H₁ H₂) :=
      TauCeti.HilbertSchmidtOp.postComp (RKHS.Add'.sumLeftCLM H₁ H₂)
        (TauCeti.HilbertSchmidtOp.ofIsHilbertSchmidt (RKHS.kerFun H₁ x) (hHS₁ x))
    let S₂ : TauCeti.HilbertSchmidtOp ℝ Y (RKHS.Add'.sumSpace H₁ H₂) :=
      TauCeti.HilbertSchmidtOp.postComp (RKHS.Add'.sumRightCLM H₁ H₂)
        (TauCeti.HilbertSchmidtOp.ofIsHilbertSchmidt (RKHS.kerFun H₂ x) (hHS₂ x))
    have hT_eq : (S₁ + S₂).toContinuousLinearMap = RKHS.kerFun (RKHS.Add'.sumSpace H₁ H₂) x := by
      ext1 v
      rw [TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_add, add_apply,
        TauCeti.HilbertSchmidtOp.toContinuousLinearMap_postComp,
        TauCeti.HilbertSchmidtOp.toContinuousLinearMap_postComp,
        TauCeti.HilbertSchmidtOp.toContinuousLinearMap_ofIsHilbertSchmidt,
        TauCeti.HilbertSchmidtOp.toContinuousLinearMap_ofIsHilbertSchmidt,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
        RKHS.Add'.sumLeftCLM_def, RKHS.Add'.sumRightCLM_def,
        ← Submodule.Quotient.mk_add, RKHS.Add'.kerFun_apply_eq_mk]
      exact congrArg Submodule.Quotient.mk (congrArg (WithLp.toLp 2) (by simp))
    exact hT_eq ▸ (S₁ + S₂).isHilbertSchmidt_toContinuousLinearMap
  rw [isRKHSModelSpace_iff]
  refine ⟨hκ, h_hs, ?_, ?_⟩
  · intro v w
    have h_eq :
        (fun p : X × X ↦
          ⟪RKHS.kerFun (RKHS.Add'.sumSpace H₁ H₂) p.2 v,
            RKHS.kerFun (RKHS.Add'.sumSpace H₁ H₂) p.1 w⟫_ℝ) =
        fun p : X × X ↦
          ⟪RKHS.kerFun H₁ p.2 v, RKHS.kerFun H₁ p.1 w⟫_ℝ +
            ⟪RKHS.kerFun H₂ p.2 v, RKHS.kerFun H₂ p.1 w⟫_ℝ := by
      funext p
      exact h_inner_ker p.2 p.1 v w
    rw [h_eq]
    exact (hMeas₁ v w).add (hMeas₂ v w)
  · intro x
    obtain ⟨_, b, -⟩ := exists_hilbertBasis ℝ Y
    rw [operatorTrace_adjoint_comp_eq_sq_hsNorm', ← (h_hs x).tsum_norm_sq_apply b]
    simp_rw [RKHS.Add'.norm_sq_kerFun_add]
    rw [Summable.tsum_add ((hHS₁ x).summable_norm_sq_apply b)
      ((hHS₂ x).summable_norm_sq_apply b),
      (hHS₁ x).tsum_norm_sq_apply b, (hHS₂ x).tsum_norm_sq_apply b]
    exact add_le_add (hH₁.hilbertSchmidtNorm_kerFun_sq_le x)
      (hH₂.hilbertSchmidtNorm_kerFun_sq_le x)

end BinaryModelSum

section IteratedSequenceSum

universe u_H

/-- **Aronszajn–Godement finite-sequence sum theorem (Appendix B, `\label{sec:spaces}`)**:
for any nonempty finite family `(H_k)_{k=0}^r` of separable real RKHS model spaces of functions
`X → Y` satisfying `IsRKHSModelSpace (H k) (κ k)`, there exists a separable real RKHS `S` of
functions `X → Y` with reproducing kernel `∑ k, RKHS.kernel (H k)` satisfying
`IsRKHSModelSpace S (∑ k, κ k)` and admitting continuous linear contractions `H k →L[ℝ] S`
preserving pointwise function evaluation (`(J k f) x = f x` and `‖J k f‖ ≤ ‖f‖`). -/
theorem exists_rkhsModelSpace_fin_sum {X Y : Type*} [MeasurableSpace X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y] :
    ∀ {r : ℕ} (H : Fin (r + 1) → Type u_H)
      [∀ k, NormedAddCommGroup (H k)] [∀ k, InnerProductSpace ℝ (H k)]
      [∀ k, CompleteSpace (H k)] [∀ k, SeparableSpace (H k)] [∀ k, RKHS ℝ (H k) X Y]
      (κ : Fin (r + 1) → ℝ) (_ : ∀ k, IsRKHSModelSpace (H k) (κ k)),
      ∃ (S : Type u_H) (_ : NormedAddCommGroup S) (_ : InnerProductSpace ℝ S)
        (_ : CompleteSpace S) (_ : SeparableSpace S) (_ : RKHS ℝ S X Y),
        RKHS.kernel S = ∑ k : Fin (r + 1), RKHS.kernel (H k) ∧
          IsRKHSModelSpace S (∑ k : Fin (r + 1), κ k) ∧
          ∀ k : Fin (r + 1), ∃ J : H k →L[ℝ] S,
            (∀ f x, J f x = f x) ∧ (∀ f, ‖J f‖ ≤ ‖f‖)
  | 0, H, _, _, _, _, _, κ, hH => by
    refine ⟨H 0, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, ?_, ?_,
      ?_⟩
    · exact (Fin.sum_univ_one (fun k : Fin (0 + 1) ↦ RKHS.kernel (H k))).symm
    · exact (Fin.sum_univ_one κ).symm ▸ hH 0
    · intro k
      rw [Fin.eq_zero k]
      exact ⟨ContinuousLinearMap.id ℝ (H 0), fun _ _ ↦ rfl, fun _ ↦ le_rfl⟩
  | r + 1, H, _, _, _, _, _, κ, hH => by
    obtain ⟨S₀, hN₀, hI₀, hC₀, hSep₀, hR₀, hKer₀, hModel₀, hInc₀⟩ :=
      exists_rkhsModelSpace_fin_sum (fun k : Fin (r + 1) ↦ H k.castSucc)
        (fun k : Fin (r + 1) ↦ κ k.castSucc) (fun k ↦ hH k.castSucc)
    let _ := hN₀
    let _ := hI₀
    let _ := hC₀
    let _ := hSep₀
    let _ := hR₀
    let S := RKHS.Add'.sumSpace S₀ (H (Fin.last (r + 1)))
    have hSep : SeparableSpace S := separableSpace_sumSpace S₀ (H (Fin.last (r + 1)))
    have hKer : RKHS.kernel S = ∑ k : Fin (r + 2), RKHS.kernel (H k) := by
      rw [RKHS.Add'.kernel_sum_eq_sum_of_kernel, hKer₀]
      exact (Fin.sum_univ_castSucc (fun k : Fin (r + 2) ↦ RKHS.kernel (H k))).symm
    have hModel : IsRKHSModelSpace S (∑ k : Fin (r + 2), κ k) := by
      rw [Fin.sum_univ_castSucc]
      exact hModel₀.sumSpace (hH (Fin.last (r + 1)))
    refine ⟨S, inferInstance, inferInstance, inferInstance, hSep, inferInstance, hKer, hModel, ?_⟩
    intro k
    refine Fin.lastCases ?_ ?_ k
    · refine ⟨RKHS.Add'.sumRightCLM S₀ (H (Fin.last (r + 1))), ?_, ?_⟩
      · intro f x
        exact RKHS.Add'.sumRightCLM_apply_fun f x
      · intro f
        exact RKHS.Add'.norm_sumRightCLM_apply_le f
    · intro j
      obtain ⟨J₀, hJ₀_eval, hJ₀_norm⟩ := hInc₀ j
      refine ⟨(RKHS.Add'.sumLeftCLM S₀ (H (Fin.last (r + 1)))).comp J₀, ?_, ?_⟩
      · intro f x
        rw [ContinuousLinearMap.comp_apply, RKHS.Add'.sumLeftCLM_apply_fun, hJ₀_eval]
      · intro f
        rw [ContinuousLinearMap.comp_apply]
        exact (RKHS.Add'.norm_sumLeftCLM_apply_le (J₀ f)).trans (hJ₀_norm f)

end IteratedSequenceSum

end SumSpace

end

end Papers.arxiv_2305_01281
