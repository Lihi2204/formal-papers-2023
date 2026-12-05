module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sudipta Sarkar, Niraj K. Shukla, "A
   characterization of MG Dual frames using infimum cosine angle", arXiv:2301.07448 (v1),
   https://arxiv.org/abs/2301.07448. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.InnerProductSpace.MinimalFrame
public import Papers.arxiv_2301_07448.ObliqueDuals
public import Papers.arxiv_2301_07448.CounterexampleModels
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable

/-!
# Riesz Bases and Biorthogonal MG-Duals in Global and Local Setups

Formalization of Theorem 1.4 (`\label{Result-II}`, lines 260–297 and 863–911 of
`main.tex`) of S. Sarkar and N. K. Shukla, *A characterization of
MG Dual frames using infimum cosine angle* (`arXiv:2301.07448v1`), together with a self-contained
proof of Iverson's Riesz-sequence localization theorem, global-to-local biorthogonality, a
concrete counterexample disproving the unrestricted pointwise converse in Part (ii), and the
repaired uniform local converse.

## Main declarations

* `Papers.«arxiv-2301.07448».lpTopToTwo`, `Papers.«arxiv-2301.07448».lpTopToTwo_def`,
  `Papers.«arxiv-2301.07448».coeFn_lpTopToTwo`,
  `Papers.«arxiv-2301.07448».dense_span_lpTopToTwo_of_isParsevalDetermining`,
  `Papers.«arxiv-2301.07448».hilbertBasis_of_isParsevalDetermining`,
  `Papers.«arxiv-2301.07448».hilbertBasis_of_isParsevalDetermining_apply`: embedding
  `Lp ℂ ∞ μX → Lp ℂ 2 μX` on finite measure spaces, span density, and `HilbertBasis`
  construction from Parseval-determining orthonormal families.
* `Papers.«arxiv-2301.07448».IsMultiplicationInvariant.univ_of_isParsevalDetermining`,
  `Papers.«arxiv-2301.07448».starProjection_multiplicationOperator_eq`,
  `Papers.«arxiv-2301.07448».eq_mgSpace_of_isRieszBasis`,
  `Papers.«arxiv-2301.07448».generator_mem_mgSpace`: invariance lifting and projection
  commutation.
* `Papers.«arxiv-2301.07448».thm_1_4_global_forward`,
  `Papers.«arxiv-2301.07448».thm_1_4_global`, `Papers.«arxiv-2301.07448».thm_1_4_global_iff`,
  `Papers.«arxiv-2301.07448».thm_1_4_global_iterated_reproducing`: global setup
  (`\label{biorthogonal}`, `\label{Infimum}`, and iterated reproducing series).
* `Papers.«arxiv-2301.07448».isRieszSequence_ae_of_isRieszSequence_mgSystem`,
  `Papers.«arxiv-2301.07448».biorthogonal_ae_of_mgSystem`: Riesz-sequence and biorthogonality
  localization.
* `Papers.«arxiv-2301.07448».thm_1_4_local_forward`,
  `Papers.«arxiv-2301.07448».thm_1_4_local_converse_counterexample`,
  `Papers.«arxiv-2301.07448».not_thm_1_4_local_converse`,
  `Papers.«arxiv-2301.07448».thm_1_4_local_converse_uniform`: local setup
  (`\label{Localbiorthogonal}`, `\label{LocalInfimum}`), counterexample and negation for the
  unrestricted pointwise converse, and repaired uniform converse.

## Source correspondence & formalization notes

`main.tex` (`arXiv:2301.07448v1`), Theorem 1.4
(`\label{Result-II}`), lines 260–297 and 863–911. Verified under standard Lean axioms. See
`Papers/arxiv-2301.07448/README.md` (`## Refuted Key Results` and `## Formalization Notes`)
for the unrestricted local converse in Part (ii) and the minor typographical index `m → r` in
(`\label{Localbiorthogonal}`).
-/

public section
noncomputable section
namespace Papers.arxiv_2301_07448

open Filter MeasureTheory Set Topology
open scoped ENNReal InnerProductSpace NNReal lp

section LpHelpers

/-- Canonical embedding `Lp ℂ ∞ μX → Lp ℂ 2 μX` on a finite measure space. -/
def lpTopToTwo {X : Type*} [MeasurableSpace X] {μX : Measure X} [IsFiniteMeasure μX]
    (φ : Lp ℂ ∞ μX) : Lp ℂ 2 μX :=
  ((Lp.memLp φ).mono_exponent le_top).toLp (φ : X → ℂ)

/-- Definitional equation for `lpTopToTwo`. -/
theorem lpTopToTwo_def {X : Type*} [MeasurableSpace X] {μX : Measure X} [IsFiniteMeasure μX]
    (φ : Lp ℂ ∞ μX) :
    lpTopToTwo φ = ((Lp.memLp φ).mono_exponent le_top).toLp (φ : X → ℂ) := by rfl

/-- Almost-everywhere pointwise identification of `lpTopToTwo φ` with `φ`. -/
theorem coeFn_lpTopToTwo {X : Type*} [MeasurableSpace X] {μX : Measure X} [IsFiniteMeasure μX]
    (φ : Lp ℂ ∞ μX) : (lpTopToTwo φ : X → ℂ) =ᵐ[μX] (φ : X → ℂ) :=
  ((Lp.memLp φ).mono_exponent le_top).coeFn_toLp

private lemma orthogonal_span_lpTopToTwo_eq_bot_of_isParsevalDetermining {X M : Type*}
    [MeasurableSpace X] [MeasurableSpace M] {μX : Measure X} [IsFiniteMeasure μX]
    {μM : Measure M} {g : M → Lp ℂ ∞ μX} (hg : IsParsevalDetermining μX μM g) :
    (Submodule.span ℂ (Set.range fun s : M ↦ lpTopToTwo (g s)))ᗮ = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro f hf
  have hf_int : Integrable (f : X → ℂ) μX :=
    memLp_one_iff_integrable.mp ((Lp.memLp f).mono_exponent one_le_two)
  have hint0 : ∀ s : M,
      (∫ x : X, (f : X → ℂ) x * star ((g s : X → ℂ) x) ∂μX) = 0 := fun s ↦ by
    have hinner : ⟪f, lpTopToTwo (g s)⟫_ℂ = 0 :=
      ((Submodule.span ℂ (Set.range fun s : M ↦ lpTopToTwo (g s))).mem_orthogonal' f).1
        hf _ (Submodule.subset_span ⟨s, rfl⟩)
    have hinner' : ⟪lpTopToTwo (g s), f⟫_ℂ = 0 := by
      rw [← inner_conj_symm, hinner, map_zero]
    rw [L2.inner_def] at hinner'
    refine (integral_congr_ae ?_).symm.trans hinner'
    filter_upwards [coeFn_lpTopToTwo (g s)] with x hx
    rw [hx, RCLike.inner_apply, starRingEnd_apply, mul_comm]
  exact Lp.ext_iff.mpr ((hg.ae_eq_zero_of_integral_eq_zero hf_int
    (Eventually.of_forall hint0)).trans (Lp.coeFn_zero ℂ 2 μX).symm)

/-- On a finite measure space, a Parseval-determining family `g : M → Lp ℂ ∞ μX` has dense
linear span in `Lp ℂ 2 μX`. -/
theorem dense_span_lpTopToTwo_of_isParsevalDetermining {X M : Type*} [MeasurableSpace X]
    [MeasurableSpace M] {μX : Measure X} [IsFiniteMeasure μX] {μM : Measure M}
    {g : M → Lp ℂ ∞ μX} (hg : IsParsevalDetermining μX μM g) :
    (Submodule.span ℂ (Set.range fun s : M ↦ lpTopToTwo (g s))).topologicalClosure = ⊤ := by
  let S : Submodule ℂ (Lp ℂ 2 μX) :=
    Submodule.span ℂ (Set.range fun s : M ↦ lpTopToTwo (g s))
  have hSperp : Sᗮ = ⊥ := orthogonal_span_lpTopToTwo_eq_bot_of_isParsevalDetermining hg
  have hKperp : S.topologicalClosureᗮ = ⊥ :=
    eq_bot_iff.2 ((Submodule.orthogonal_le S.le_topologicalClosure).trans hSperp.le)
  have : CompleteSpace S.topologicalClosure := S.isClosed_topologicalClosure.completeSpace_coe
  rw [← S.topologicalClosure.orthogonal_orthogonal, hKperp, Submodule.bot_orthogonal_eq_top]

/-- On a finite measure space, an orthonormal Parseval-determining family `g : M → Lp ℂ ∞ μX`
induces a `HilbertBasis M ℂ (Lp ℂ 2 μX)` via `lpTopToTwo`. -/
def hilbertBasis_of_isParsevalDetermining {X M : Type*} [MeasurableSpace X]
    [MeasurableSpace M] {μX : Measure X} [IsFiniteMeasure μX] {μM : Measure M}
    {g : M → Lp ℂ ∞ μX} (hg : IsParsevalDetermining μX μM g)
    (hg_orth : Orthonormal ℂ (fun s : M ↦ lpTopToTwo (g s))) :
    HilbertBasis M ℂ (Lp ℂ 2 μX) :=
  HilbertBasis.mkOfOrthogonalEqBot hg_orth
    (orthogonal_span_lpTopToTwo_eq_bot_of_isParsevalDetermining hg)

/-- Pointwise evaluation of `hilbertBasis_of_isParsevalDetermining` at index `s : M`. -/
@[simp]
theorem hilbertBasis_of_isParsevalDetermining_apply {X M : Type*} [MeasurableSpace X]
    [MeasurableSpace M] {μX : Measure X} [IsFiniteMeasure μX] {μM : Measure M}
    {g : M → Lp ℂ ∞ μX} (hg : IsParsevalDetermining μX μM g)
    (hg_orth : Orthonormal ℂ (fun s : M ↦ lpTopToTwo (g s))) (s : M) :
    hilbertBasis_of_isParsevalDetermining hg hg_orth s = lpTopToTwo (g s) :=
  congrFun (HilbertBasis.coe_mkOfOrthogonalEqBot hg_orth
    (orthogonal_span_lpTopToTwo_eq_bot_of_isParsevalDetermining hg)) s

private lemma norm_sq_lp_two_eq_integral {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] (f : Lp E 2 μ) : ‖f‖ ^ 2 = ∫ x : α, ‖(f : α → E) x‖ ^ 2 ∂μ := by
  have hlint : (∫⁻ x : α, ‖(f : α → E) x‖ₑ ^ 2 ∂μ) = ‖f‖ₑ ^ 2 := by
    simpa [Lp.eNorm_def, ENNReal.rpow_natCast] using
      (eLpNorm_nnreal_pow_eq_lintegral (p := 2) two_ne_zero (Lp.aestronglyMeasurable f)).symm
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ ↦ sq_nonneg _)
    ((Lp.memLp f).integrable_norm_pow two_ne_zero).aestronglyMeasurable]
  simp_rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  rw [hlint]
  simp [eNorm_eq_nnNorm, ENNReal.toReal_pow]

private lemma coeFn_finset_sum {α E γ : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] (s : Finset γ) (f : γ → Lp E 2 μ) :
    ((∑ i ∈ s, f i : Lp E 2 μ) : α → E) =ᵐ[μ] fun x ↦ ∑ i ∈ s, (f i : α → E) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    filter_upwards [Lp.coeFn_zero E 2 μ] with x hx
    simp only [Finset.sum_empty, hx, Pi.zero_apply]
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    filter_upwards [Lp.coeFn_add (f a) (∑ i ∈ s, f i), ih] with x hx1 hx2
    rw [hx1, Pi.add_apply, hx2]

private lemma eq_of_forall_inner_submodule_eq {K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] (W : Submodule ℂ K) {a b : K} (ha : a ∈ W) (hb : b ∈ W)
    (h : ∀ y : W, ⟪a, (y : K)⟫_ℂ = ⟪b, (y : K)⟫_ℂ) : a = b :=
  sub_eq_zero.1 ((inner_self_eq_zero (𝕜 := ℂ)).1 <| by
    rw [inner_sub_left, sub_eq_zero]; exact h ⟨a - b, W.sub_mem ha hb⟩)

private lemma integrable_mul_lpTop {X E : Type*} [MeasurableSpace X] {μX : Measure X}
    [NormedAddCommGroup E] [NormedSpace ℂ E] {f : X → E} (hf : Integrable f μX)
    (φ : Lp ℂ ∞ μX) : Integrable (fun x : X ↦ (φ : X → ℂ) x • f x) μX := by
  have hmem := (ContinuousLinearMap.lsmul ℂ ℂ : ℂ →L[ℂ] E →L[ℂ] E).memLp_of_bilin 1
    (Lp.memLp φ) (memLp_one_iff_integrable.mpr hf)
  simpa only [ContinuousLinearMap.lsmul_apply] using memLp_one_iff_integrable.mp hmem

end LpHelpers

section MultiplicationInvariance

/-- A closed subspace invariant under `Set.range g` is invariant under all `Lp ℂ ∞ μX`
multiplications whenever `g` is Parseval determining. -/
theorem IsMultiplicationInvariant.univ_of_isParsevalDetermining {X M H : Type*}
    [MeasurableSpace X] [MeasurableSpace M] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H]
    {μX : Measure X} {μM : Measure M} {g : M → Lp ℂ ∞ μX}
    (hg : IsParsevalDetermining μX μM g) {W : Submodule ℂ (Lp H 2 μX)}
    (hW : IsMultiplicationInvariant (Set.range g) W) :
    IsMultiplicationInvariant (Set.univ : Set (Lp ℂ ∞ μX)) W := by
  have : CompleteSpace W := hW.isClosed.completeSpace_coe
  rw [isMultiplicationInvariant_iff]
  refine ⟨hW.isClosed, fun φ _ f hf ↦ ?_⟩
  rw [← W.orthogonal_orthogonal]
  refine (Wᗮ.mem_orthogonal _).2 fun z hz ↦ ?_
  have hgs : ∀ s : M,
      (∫ x : X, ⟪(f : X → H) x, (z : X → H) x⟫_ℂ * star ((g s : X → ℂ) x) ∂μX) = 0 := fun s ↦ by
    have h0 : ⟪Lp.multiplicationOperator (E := H) (g s) f, z⟫_ℂ = 0 :=
      (W.mem_orthogonal z).1 hz _ (hW.mul_mem ⟨s, rfl⟩ hf)
    rw [L2.inner_def] at h0
    refine (integral_congr_ae ?_).symm.trans h0
    filter_upwards [Lp.multiplicationOperator_ae (g s) f] with x hx
    rw [hx, inner_smul_left, starRingEnd_apply, mul_comm]
  have hae0 : (fun x : X ↦ ⟪(f : X → H) x, (z : X → H) x⟫_ℂ) =ᵐ[μX] 0 :=
    hg.ae_eq_zero_of_integral_eq_zero (L2.integrable_inner f z) (Eventually.of_forall hgs)
  rw [← inner_conj_symm, L2.inner_def]
  have hint0 : (fun x : X ↦ ⟪(Lp.multiplicationOperator (E := H) φ f : X → H) x,
      (z : X → H) x⟫_ℂ) =ᵐ[μX] fun _ ↦ (0 : ℂ) := by
    filter_upwards [Lp.multiplicationOperator_ae φ f, hae0] with x hmul hx
    simp only [Pi.zero_apply] at hx
    rw [hmul, inner_smul_left, hx, mul_zero]
  rw [integral_congr_ae hint0, integral_zero, map_zero]

/-- Orthogonal projection onto a `Set.range g`-multiplication-invariant subspace commutes with all
`Lp ℂ ∞ μX` multiplication operators when `g` is Parseval determining. -/
theorem starProjection_multiplicationOperator_eq {X M H : Type*} [MeasurableSpace X]
    [MeasurableSpace M] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {μX : Measure X} {μM : Measure M} {g : M → Lp ℂ ∞ μX}
    (hg : IsParsevalDetermining μX μM g) {W : Submodule ℂ (Lp H 2 μX)}
    [W.HasOrthogonalProjection] (hW : IsMultiplicationInvariant (Set.range g) W)
    (φ : Lp ℂ ∞ μX) (f : Lp H 2 μX) :
    W.starProjection (Lp.multiplicationOperator (E := H) φ f) =
      Lp.multiplicationOperator (E := H) φ (W.starProjection f) := by
  have hW_univ := hW.univ_of_isParsevalDetermining hg
  have hWperp : IsMultiplicationInvariant (Set.univ : Set (Lp ℂ ∞ μX)) Wᗮ :=
    hW_univ.orthogonal fun _ _ ↦ trivial
  have hsplit : f = W.starProjection f + (f - W.starProjection f) := by abel
  conv_lhs => rw [hsplit, map_add, map_add]
  have h1 : W.starProjection
      (Lp.multiplicationOperator (E := H) φ (W.starProjection f)) =
      Lp.multiplicationOperator (E := H) φ (W.starProjection f) :=
    Submodule.starProjection_eq_self_iff.2
      (hW_univ.mul_mem trivial (Submodule.starProjection_apply_mem W f))
  have h2 : W.starProjection
      (Lp.multiplicationOperator (E := H) φ (f - W.starProjection f)) = 0 :=
    (Submodule.starProjection_apply_eq_zero_iff W).2
      (hWperp.mul_mem trivial (Submodule.sub_starProjection_mem_orthogonal f))
  rw [h1, h2, add_zero]

/-- If `mgSystem g A` lies in a closed subspace `V` and forms a Riesz basis for `V`, then
`V = mgSpace g A`. -/
theorem eq_mgSpace_of_isRieszBasis {X M H ι : Type*} [MeasurableSpace X]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] {μX : Measure X} {g : M → Lp ℂ ∞ μX}
    {V : Submodule ℂ (Lp H 2 μX)} (hV : IsClosed (V : Set (Lp H 2 μX)))
    {A : ι → Lp H 2 μX} {A₀ B₀ : ℝ} (hAV : ∀ p : M × ι, mgSystem g A p ∈ V)
    (hbA : InnerProductSpace.IsRieszBasis ℂ (fun p : M × ι ↦ (⟨mgSystem g A p, hAV p⟩ : V))
      A₀ B₀) :
    V = mgSpace g A := by
  refine le_antisymm ?_ ?_
  · intro x hx
    have hclosed : IsClosed {z : V | (z : Lp H 2 μX) ∈ mgSpace g A} :=
      (isClosed_mgSpace g A).preimage continuous_subtype_val
    have hsub : (Submodule.span ℂ
        (Set.range fun p : M × ι ↦ (⟨mgSystem g A p, hAV p⟩ : V)) : Set V) ⊆
        {z : V | (z : Lp H 2 μX) ∈ mgSpace g A} := by
      intro z hz
      induction hz using Submodule.span_induction with
      | mem _ hp => obtain ⟨p, rfl⟩ := hp; exact mgSystem_mem_mgSpace g A p
      | zero => exact Submodule.zero_mem _
      | add _ _ _ _ ha hb => exact Submodule.add_mem _ ha hb
      | smul c _ _ ha => exact Submodule.smul_mem _ c ha
    have hcl := closure_minimal hsub hclosed
    rw [(InnerProductSpace.isRieszBasis_iff.1 hbA).2.closure_eq] at hcl
    exact hcl (Set.mem_univ ⟨x, hx⟩)
  · rw [mgSpace_def]
    refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.2 ?_) hV
    rintro _ ⟨p, rfl⟩; exact hAV p

/-- Each generator `A i` belongs to `mgSpace g A` whenever `g` is Parseval determining. -/
theorem generator_mem_mgSpace {X M H ι : Type*} [MeasurableSpace X] [MeasurableSpace M]
    [Countable ι] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {μX : Measure X} {μM : Measure M} {g : M → Lp ℂ ∞ μX}
    (hg : IsParsevalDetermining μX μM g) (A : ι → Lp H 2 μX) (i : ι) :
    A i ∈ mgSpace g A := by
  have : CompleteSpace (mgSpace g A) := (isClosed_mgSpace g A).completeSpace_coe
  rw [← (mgSpace g A).orthogonal_orthogonal]
  refine ((mgSpace g A)ᗮ.mem_orthogonal _).2 fun z hz ↦ ?_
  rw [L2.inner_def]
  have hae0 : (fun x : X ↦ ⟪(z : X → H) x, (A i : X → H) x⟫_ℂ) =ᵐ[μX] fun _ ↦ (0 : ℂ) := by
    filter_upwards [(mem_orthogonal_mgSpace_iff_ae hg A z).1 hz] with x hx
    rw [← inner_conj_symm, ((rangeFunction A x).mem_orthogonal _).1 hx _
      (generator_mem_rangeFunction A x i), map_zero]
  rw [integral_congr_ae hae0, integral_zero]

end MultiplicationInvariance

section GlobalSetup

private lemma reproducing_of_biorthogonal_rieszBasis {X M H ι : Type*} [MeasurableSpace X]
    [DecidableEq M] [DecidableEq ι] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {μX : Measure X} {g : M → Lp ℂ ∞ μX} {V W : Submodule ℂ (Lp H 2 μX)}
    [CompleteSpace V] [CompleteSpace W]
    {A A' : ι → Lp H 2 μX} {A₀ B₀ A₀' B₀' : ℝ}
    (hAV : ∀ p : M × ι, mgSystem g A p ∈ V)
    (hbA : InnerProductSpace.IsRieszBasis ℂ (fun p : M × ι ↦ (⟨mgSystem g A p, hAV p⟩ : V))
      A₀ B₀)
    (hA'W : ∀ p : M × ι, mgSystem g A' p ∈ W)
    (hbA' : InnerProductSpace.IsRieszBasis ℂ (fun p : M × ι ↦ (⟨mgSystem g A' p, hA'W p⟩ : W))
      A₀' B₀')
    (hbio : ∀ s s' i i', ⟪mgSystem g A (s, i), mgSystem g A' (s', i')⟫_ℂ =
      if i = i' ∧ s = s' then 1 else 0) :
    (∀ f ∈ V, HasSum (fun p : M × ι ↦ ⟪mgSystem g A' p, f⟫_ℂ • mgSystem g A p) f) ∧
      (∀ h ∈ W, HasSum (fun p : M × ι ↦ ⟪mgSystem g A p, h⟫_ℂ • mgSystem g A' p) h) := by
  have hdualA : (fun p : M × ι ↦ V.orthogonalProjectionOnto (mgSystem g A' p)) =
      hbA.isHilbertFrame.dualFamily := by
    refine hbA.eq_dualFamily_of_biorthogonal fun p q ↦ ?_
    rw [Submodule.coe_inner, V.coe_orthogonalProjectionOnto_apply,
      V.inner_starProjection_left_eq_right, Submodule.starProjection_eq_self_iff.2 (hAV q),
      ← inner_conj_symm, hbio q.1 p.1 q.2 p.2]
    by_cases hpq : p = q
    · subst hpq; simp
    · have hneq : ¬ (q.2 = p.2 ∧ q.1 = p.1) := fun ⟨h2, h1⟩ ↦ hpq (Prod.ext h1.symm h2.symm)
      simp [hpq, hneq]
  have hdualA' : (fun p : M × ι ↦ W.orthogonalProjectionOnto (mgSystem g A p)) =
      hbA'.isHilbertFrame.dualFamily := by
    refine hbA'.eq_dualFamily_of_biorthogonal fun p q ↦ ?_
    rw [Submodule.coe_inner, W.coe_orthogonalProjectionOnto_apply,
      W.inner_starProjection_left_eq_right, Submodule.starProjection_eq_self_iff.2 (hA'W q),
      hbio p.1 q.1 p.2 q.2]
    by_cases hpq : p = q
    · subst hpq; simp
    · have hneq : ¬ (p.2 = q.2 ∧ p.1 = q.1) := fun ⟨h2, h1⟩ ↦ hpq (Prod.ext h1 h2)
      simp [hpq, hneq]
  refine ⟨fun f hf ↦ ?_, fun h hh ↦ ?_⟩
  · have hs := V.subtypeL.hasSum (hbA.isHilbertFrame.hasSum_dualFamily_inner ⟨f, hf⟩)
    refine hs.congr_fun fun p ↦ ?_
    have hcoeff : ⟪hbA.isHilbertFrame.dualFamily p, (⟨f, hf⟩ : V)⟫_ℂ =
        ⟪mgSystem g A' p, f⟫_ℂ := by
      rw [← hdualA, Submodule.coe_inner, V.coe_orthogonalProjectionOnto_apply,
        V.inner_starProjection_left_eq_right, Submodule.starProjection_eq_self_iff.2 hf]
    rw [hcoeff]; rfl
  · have hs := W.subtypeL.hasSum (hbA'.isHilbertFrame.hasSum_dualFamily_inner ⟨h, hh⟩)
    refine hs.congr_fun fun p ↦ ?_
    have hcoeff : ⟪hbA'.isHilbertFrame.dualFamily p, (⟨h, hh⟩ : W)⟫_ℂ =
        ⟪mgSystem g A p, h⟫_ℂ := by
      rw [← hdualA', Submodule.coe_inner, W.coe_orthogonalProjectionOnto_apply,
        W.inner_starProjection_left_eq_right, Submodule.starProjection_eq_self_iff.2 hh]
    rw [hcoeff]; rfl

private lemma infCosineAngle_pos_of_biorthogonal_rieszBases {X M H ι : Type*} [MeasurableSpace X]
    [DecidableEq M] [DecidableEq ι] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {μX : Measure X} {g : M → Lp ℂ ∞ μX} {V W : Submodule ℂ (Lp H 2 μX)}
    [CompleteSpace V] [CompleteSpace W]
    {A A' : ι → Lp H 2 μX} {A₀ B₀ A₀' B₀' : ℝ}
    (hAV : ∀ p : M × ι, mgSystem g A p ∈ V)
    (hbA : InnerProductSpace.IsRieszBasis ℂ (fun p : M × ι ↦ (⟨mgSystem g A p, hAV p⟩ : V))
      A₀ B₀)
    (hA'W : ∀ p : M × ι, mgSystem g A' p ∈ W)
    (hbA' : InnerProductSpace.IsRieszBasis ℂ (fun p : M × ι ↦ (⟨mgSystem g A' p, hA'W p⟩ : W))
      A₀' B₀')
    (hbio : ∀ s s' i i', ⟪mgSystem g A (s, i), mgSystem g A' (s', i')⟫_ℂ =
      if i = i' ∧ s = s' then 1 else 0) :
    0 < W.infCosineAngle V := by
  by_cases hWbot : W = ⊥
  · simp [hWbot]
  have hB₀ : 0 < B₀ := by
    obtain ⟨hr, _⟩ := InnerProductSpace.isRieszBasis_iff.1 hbA
    obtain ⟨h1, h2, _⟩ := InnerProductSpace.isRieszSequence_iff.1 hr
    exact h1.trans_le h2
  have hB₀' : 0 < B₀' := by
    obtain ⟨hr, _⟩ := InnerProductSpace.isRieszBasis_iff.1 hbA'
    obtain ⟨h1, h2, _⟩ := InnerProductSpace.isRieszSequence_iff.1 hr
    exact h1.trans_le h2
  let T_w := hbA'.isHilbertFrame.isBesselFamily.synthesisCLM
  let T_v := hbA.isHilbertFrame.isBesselFamily.analysisCLM
  let L : lp (fun _ : M × ι ↦ ℂ) 2 →L[ℂ] lp (fun _ : M × ι ↦ ℂ) 2 :=
    T_v.comp (V.orthogonalProjectionOnto.comp (W.subtypeL.comp T_w))
  have hL_single : ∀ (p : M × ι) (c : ℂ), L (lp.single 2 p c) = lp.single 2 p c := fun p c ↦ by
    refine lp.ext (funext fun q ↦ ?_)
    dsimp only [L, ContinuousLinearMap.comp_apply]
    rw [InnerProductSpace.IsBesselFamily.analysisCLM_apply, Submodule.coe_inner,
      V.coe_orthogonalProjectionOnto_apply, ← V.inner_starProjection_left_eq_right,
      Submodule.starProjection_eq_self_iff.2 (hAV q)]
    have hTw : ((W.subtypeL (T_w (lp.single 2 p c))) : Lp H 2 μX) = c • mgSystem g A' p := by
      change ((T_w (lp.single 2 p c) : W) : Lp H 2 μX) = _
      rw [InnerProductSpace.IsBesselFamily.synthesisCLM_single]; rfl
    rw [hTw, inner_smul_right, hbio q.1 p.1 q.2 p.2, lp.single_apply, Pi.single_apply]
    by_cases hqp : q = p
    · subst hqp; simp
    · have hneq : ¬ (q.2 = p.2 ∧ q.1 = p.1) := fun ⟨h2, h1⟩ ↦ hqp (Prod.ext h1 h2)
      simp [hqp, hneq]
  have hL_id : ∀ c : lp (fun _ : M × ι ↦ ℂ) 2, L c = c := fun c ↦ by
    have hs := L.hasSum (lp.hasSum_single (E := fun _ : M × ι ↦ ℂ) (p := 2) (by norm_num) c)
    have hsingle : (fun p : M × ι ↦ L (lp.single 2 p (c p))) =
        fun p : M × ι ↦ lp.single 2 p (c p) := funext fun p ↦ hL_single p (c p)
    rw [hsingle] at hs
    exact hs.unique (lp.hasSum_single (E := fun _ : M × ι ↦ ℂ) (p := 2) (by norm_num) c)
  have hc_pos : 0 < (√(B₀ * B₀'))⁻¹ := by positivity
  refine hc_pos.trans_le ((Submodule.le_infCosineAngle_iff W V hWbot).2 fun x hxW ↦ ?_)
  let c := hbA'.isHilbertFrame.isHilbertFrame_dualFamily.isBesselFamily.analysisCLM ⟨x, hxW⟩
  have hTw_c : T_w c = ⟨x, hxW⟩ :=
    hbA'.isHilbertFrame.synthesisCLM_dualFamily_analysisCLM ⟨x, hxW⟩
  have hc_eq : c = T_v (V.orthogonalProjectionOnto x) := by
    have h1 := hL_id c
    dsimp [L] at h1
    rw [hTw_c] at h1
    exact h1.symm
  have hx_sq : ‖x‖ ^ 2 ≤ B₀' * ‖c‖ ^ 2 := by
    have hx1 : ‖x‖ = ‖T_w c‖ := by rw [hTw_c]; rfl
    have hx2 : ‖T_w c‖ ≤ √B₀' * ‖c‖ :=
      (T_w.le_opNorm c).trans
        (mul_le_mul_of_nonneg_right hbA'.isHilbertFrame.isBesselFamily.norm_synthesisCLM_le
          (norm_nonneg c))
    calc ‖x‖ ^ 2 = ‖T_w c‖ ^ 2 := by rw [hx1]
      _ ≤ (√B₀' * ‖c‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hx2 2
      _ = B₀' * ‖c‖ ^ 2 := by rw [mul_pow, Real.sq_sqrt hB₀'.le]
  have hc_sq : ‖c‖ ^ 2 ≤ B₀ * ‖V.starProjection x‖ ^ 2 := by
    have hc1 : ‖c‖ ≤ √B₀ * ‖V.starProjection x‖ := by
      rw [hc_eq]
      have hle := (T_v.le_opNorm (V.orthogonalProjectionOnto x)).trans
        (mul_le_mul_of_nonneg_right hbA.isHilbertFrame.isBesselFamily.norm_analysisCLM_le
          (norm_nonneg _))
      have hnorm : ‖V.orthogonalProjectionOnto x‖ = ‖V.starProjection x‖ := by
        rw [← Submodule.norm_coe, V.coe_orthogonalProjectionOnto_apply]
      rwa [hnorm] at hle
    calc ‖c‖ ^ 2 ≤ (√B₀ * ‖V.starProjection x‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hc1 2
      _ = B₀ * ‖V.starProjection x‖ ^ 2 := by rw [mul_pow, Real.sq_sqrt hB₀.le]
  have hsq : ((√(B₀ * B₀'))⁻¹ * ‖x‖) ^ 2 ≤ ‖V.starProjection x‖ ^ 2 := by
    rw [mul_pow, inv_pow, Real.sq_sqrt (mul_pos hB₀ hB₀').le]
    rw [inv_mul_le_iff₀ (mul_pos hB₀ hB₀')]
    calc ‖x‖ ^ 2 ≤ B₀' * ‖c‖ ^ 2 := hx_sq
      _ ≤ B₀' * (B₀ * ‖V.starProjection x‖ ^ 2) := mul_le_mul_of_nonneg_left hc_sq hB₀'.le
      _ = B₀ * B₀' * ‖V.starProjection x‖ ^ 2 := by ring
  exact (pow_le_pow_iff_left₀ (by positivity) (norm_nonneg _) two_ne_zero).1 hsq

/-- Global forward implication: if two closed subspaces `V` and `W` admit biorthogonal MG
Riesz bases `E_D(A)` and `E_D(A')`, then both infimum cosine angles `R(V, W)` and `R(W, V)`
are strictly positive and the unconditional MG reproducing formulas hold. -/
theorem thm_1_4_global_forward {X M H ι : Type*} [MeasurableSpace X] [DecidableEq M]
    [DecidableEq ι] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {μX : Measure X} {g : M → Lp ℂ ∞ μX} {V W : Submodule ℂ (Lp H 2 μX)}
    [CompleteSpace V] [CompleteSpace W]
    {A A' : ι → Lp H 2 μX} {A₀ B₀ A₀' B₀' : ℝ}
    (hAV : ∀ p : M × ι, mgSystem g A p ∈ V)
    (hbA : InnerProductSpace.IsRieszBasis ℂ (fun p : M × ι ↦ (⟨mgSystem g A p, hAV p⟩ : V))
      A₀ B₀)
    (hA'W : ∀ p : M × ι, mgSystem g A' p ∈ W)
    (hbA' : InnerProductSpace.IsRieszBasis ℂ (fun p : M × ι ↦ (⟨mgSystem g A' p, hA'W p⟩ : W))
      A₀' B₀')
    (hbio : ∀ s s' i i', ⟪mgSystem g A (s, i), mgSystem g A' (s', i')⟫_ℂ =
      if i = i' ∧ s = s' then 1 else 0) :
    (0 < V.infCosineAngle W ∧ 0 < W.infCosineAngle V) ∧
      (∀ f ∈ V, HasSum (fun p : M × ι ↦ ⟪mgSystem g A' p, f⟫_ℂ • mgSystem g A p) f) ∧
      (∀ h ∈ W, HasSum (fun p : M × ι ↦ ⟪mgSystem g A p, h⟫_ℂ • mgSystem g A' p) h) := by
  have hbio' : ∀ s' s i' i, ⟪mgSystem g A' (s', i'), mgSystem g A (s, i)⟫_ℂ =
      if i' = i ∧ s' = s then 1 else 0 := fun s' s i' i ↦ by
    rw [← inner_conj_symm, hbio s s' i i']
    by_cases h : i' = i ∧ s' = s
    · simp [h.1.symm, h.2.symm]
    · have h' : ¬ (i = i' ∧ s = s') := fun ⟨hi, hs⟩ ↦ h ⟨hi.symm, hs.symm⟩
      simp [h, h']
  have hWV := infCosineAngle_pos_of_biorthogonal_rieszBases hAV hbA hA'W hbA' hbio
  have hVW := infCosineAngle_pos_of_biorthogonal_rieszBases hA'W hbA' hAV hbA hbio'
  exact ⟨⟨hVW, hWV⟩, reproducing_of_biorthogonal_rieszBasis hAV hbA hA'W hbA' hbio⟩

private lemma isRieszBasis_map_continuousLinearEquiv {E₁ E₂ ι : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℂ E₁] [NormedAddCommGroup E₂]
    [InnerProductSpace ℂ E₂] {v : ι → E₁} {A₀ B₀ : ℝ}
    (hb : InnerProductSpace.IsRieszBasis ℂ v A₀ B₀) (e : E₁ ≃L[ℂ] E₂) :
    ∃ A₁ B₁ : ℝ, InnerProductSpace.IsRieszBasis ℂ (fun i ↦ e (v i)) A₁ B₁ := by
  classical
  let C₁ : ℝ := max ‖(e : E₁ →L[ℂ] E₂)‖ 1
  let C₂ : ℝ := max ‖(e.symm : E₂ →L[ℂ] E₁)‖ 1
  have hC₁ : 1 ≤ C₁ := le_max_right _ _
  have hC₂ : 1 ≤ C₂ := le_max_right _ _
  obtain ⟨hr, hdense⟩ := InnerProductSpace.isRieszBasis_iff.1 hb
  obtain ⟨hA₀, hAB₀, _⟩ := InnerProductSpace.isRieszSequence_iff.1 hr
  let A₁ : ℝ := A₀ / C₂ ^ 2
  let B₁ : ℝ := C₁ ^ 2 * B₀
  have hA₁ : 0 < A₁ := div_pos hA₀ (sq_pos_of_pos (zero_lt_one.trans_le hC₂))
  have hAB₁ : A₁ ≤ B₁ := by
    have h1 : A₁ ≤ A₀ := div_le_self hA₀.le (one_le_pow₀ hC₂)
    have h2 : B₀ ≤ B₁ := le_mul_of_one_le_left (hA₀.trans_le hAB₀).le (one_le_pow₀ hC₁)
    exact h1.trans (hAB₀.trans h2)
  refine ⟨A₁, B₁, InnerProductSpace.isRieszBasis_iff.mpr
    ⟨InnerProductSpace.isRieszSequence_iff_finset.mpr ⟨hA₁, hAB₁, fun s c ↦ ⟨?_, ?_⟩⟩, ?_⟩⟩
  · have he_low : ‖∑ i ∈ s, c i • v i‖ ≤ C₂ * ‖∑ i ∈ s, c i • e (v i)‖ := by
      have hmap : e.symm (∑ i ∈ s, c i • e (v i)) = ∑ i ∈ s, c i • v i := by
        simp [map_sum, map_smul]
      rw [← hmap]
      exact ((e.symm : E₂ →L[ℂ] E₁).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
    have hsq1 := pow_le_pow_left₀ (norm_nonneg _) he_low 2
    rw [mul_pow] at hsq1
    have hlow := hr.le_norm_sum_sq s c
    rw [div_mul_eq_mul_div, div_le_iff₀ (sq_pos_of_pos (zero_lt_one.trans_le hC₂))]
    exact hlow.trans (by nlinarith)
  · have he_upp : ‖∑ i ∈ s, c i • e (v i)‖ ≤ C₁ * ‖∑ i ∈ s, c i • v i‖ := by
      have hmap : e (∑ i ∈ s, c i • v i) = ∑ i ∈ s, c i • e (v i) := by
        simp [map_sum, map_smul]
      rw [← hmap]
      exact ((e : E₁ →L[ℂ] E₂).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
    calc ‖∑ i ∈ s, c i • e (v i)‖ ^ 2 ≤ (C₁ * ‖∑ i ∈ s, c i • v i‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) he_upp 2
      _ = C₁ ^ 2 * ‖∑ i ∈ s, c i • v i‖ ^ 2 := by rw [mul_pow]
      _ ≤ C₁ ^ 2 * (B₀ * ∑ i ∈ s, ‖c i‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (hr.norm_sum_sq_le s c) (sq_nonneg C₁)
      _ = B₁ * ∑ i ∈ s, ‖c i‖ ^ 2 := by ring
  · rw [Metric.dense_iff]
    intro y ε hε
    obtain ⟨x, hx_dist, hx_mem⟩ := Metric.dense_iff.mp hdense (e.symm y) (ε / C₁)
      (div_pos hε (zero_lt_one.trans_le hC₁))
    refine ⟨e x, ?_, ?_⟩
    · rw [Metric.mem_ball, dist_eq_norm, ← e.apply_symm_apply y, ← map_sub]
      have hnorm : ‖e (x - e.symm y)‖ ≤ C₁ * ‖x - e.symm y‖ :=
        ((e : E₁ →L[ℂ] E₂).le_opNorm _).trans
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
      calc ‖e (x - e.symm y)‖ ≤ C₁ * dist x (e.symm y) := by simpa [dist_eq_norm] using hnorm
        _ < C₁ * (ε / C₁) := mul_lt_mul_of_pos_left hx_dist (zero_lt_one.trans_le hC₁)
        _ = ε := mul_div_cancel₀ ε (zero_lt_one.trans_le hC₁).ne'
    · have he_mem : ∀ z ∈ Submodule.span ℂ (Set.range v),
          e z ∈ Submodule.span ℂ (Set.range fun i ↦ e (v i)) := by
        intro z hz
        induction hz using Submodule.span_induction with
        | mem _ hp => obtain ⟨p, rfl⟩ := hp; exact Submodule.subset_span ⟨p, rfl⟩
        | zero => simp
        | add _ _ _ _ ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
        | smul c _ _ ha => rw [map_smul]; exact Submodule.smul_mem _ c ha
      exact he_mem x hx_mem

private lemma sum_prod_count_fintype_eq {M ι E : Type*} [Fintype ι] [AddCommGroup E]
    [UniformSpace E] [IsUniformAddGroup E] [CompleteSpace E] [T0Space E]
    {f : M × ι → E} (hf : Summable f) :
    (∑' p : M × ι, f p) = ∑ i : ι, ∑' s : M, f (s, i) := by
  have hf' : Summable (fun p : ι × M ↦ f (p.2, p.1)) :=
    (Equiv.prodComm ι M).summable_iff.2 hf
  rw [← (Equiv.prodComm ι M).tsum_eq f,
    show (fun c : ι × M ↦ f ((Equiv.prodComm ι M) c)) = fun p ↦ f (p.2, p.1) from rfl,
    hf'.tsum_prod, tsum_fintype]

private lemma isContinuousFrame_of_isRieszBasis_mgSystem {X M H ι : Type*} [MeasurableSpace X]
    [MeasurableSpace M] [MeasurableSingletonClass M] [Countable M] [Finite ι]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {μX : Measure X}
    {g : M → Lp ℂ ∞ μX} {W : Submodule ℂ (Lp H 2 μX)}
    (hW_closed : IsClosed (W : Set (Lp H 2 μX)))
    {u : ι → Lp H 2 μX} {A₁ B₁ : ℝ} (huW : ∀ p : M × ι, mgSystem g u p ∈ W)
    (hb_u : InnerProductSpace.IsRieszBasis ℂ (fun p : M × ι ↦ (⟨mgSystem g u p, huW p⟩ : W))
      A₁ B₁) :
    let : MeasurableSpace ι := ⊤
    IsContinuousFrame ((Measure.count : Measure M).prod Measure.count) (mgSystem g u) W
      A₁ B₁ := by
  cases nonempty_fintype ι
  let : MeasurableSpace ι := ⊤
  have : MeasurableSingletonClass ι := ⟨fun _ ↦ trivial⟩
  have : CompleteSpace W := hW_closed.completeSpace_coe
  have hfr := hb_u.isHilbertFrame
  obtain ⟨hA₁, hAB₁, hfr_sum⟩ := InnerProductSpace.isHilbertFrame_iff.1 hfr
  have hB₁ : 0 ≤ B₁ := (hA₁.trans_le hAB₁).le
  have hbes : IsContinuousBessel ((Measure.count : Measure M).prod Measure.count)
      (mgSystem g u) B₁ := by
    rw [isContinuousBessel_iff]
    refine ⟨hB₁, fun f ↦ ?_⟩
    let fw : W := W.orthogonalProjectionOnto f
    have hinner : ∀ p : M × ι,
        ⟪mgSystem g u p, f⟫_ℂ = ⟪(⟨mgSystem g u p, huW p⟩ : W), fw⟫_ℂ := fun p ↦ by
      rw [Submodule.coe_inner, W.coe_orthogonalProjectionOnto_apply,
        ← W.inner_starProjection_left_eq_right, Submodule.starProjection_eq_self_iff.2 (huW p)]
    have htsum : (∑' p : M × ι, ‖⟪mgSystem g u p, f⟫_ℂ‖ ^ 2) ≤ B₁ * ‖f‖ ^ 2 := by
      simp_rw [hinner]
      have h1 := hfr.isBesselFamily.tsum_le fw
      have hfw_norm : ‖fw‖ ≤ ‖f‖ := by
        rw [← Submodule.norm_coe, W.coe_orthogonalProjectionOnto_apply]
        exact W.norm_starProjection_apply_le f
      exact h1.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hfw_norm 2) hB₁)
    have hsum : Summable (fun p : M × ι ↦ ‖⟪mgSystem g u p, f⟫_ℂ‖ ^ 2) := by
      simp_rw [hinner]; exact hfr.isBesselFamily.summable fw
    have hasm : AEStronglyMeasurable (fun p : M × ι ↦ ⟪mgSystem g u p, f⟫_ℂ)
        ((Measure.count : Measure M).prod Measure.count) :=
      (measurable_of_countable _).aestronglyMeasurable
    have hlint : (∫⁻ p : M × ι, ‖⟪mgSystem g u p, f⟫_ℂ‖ₑ ^ 2 ∂
        ((Measure.count : Measure M).prod Measure.count)) =
        ENNReal.ofReal (∑' p : M × ι, ‖⟪mgSystem g u p, f⟫_ℂ‖ ^ 2) := by
      rw [lintegral_prod_count fun _ ↦ (measurable_of_countable _).aemeasurable]
      simp_rw [lintegral_count]
      have htsum_enorm : (∑ i : ι, ∑' s : M, ‖⟪mgSystem g u (s, i), f⟫_ℂ‖ₑ ^ 2) =
          ENNReal.ofReal (∑ i : ι, ∑' s : M, ‖⟪mgSystem g u (s, i), f⟫_ℂ‖ ^ 2) := by
        rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ tsum_nonneg fun _ ↦ sq_nonneg _]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hsum_i : Summable (fun s : M ↦ ‖⟪mgSystem g u (s, i), f⟫_ℂ‖ ^ 2) :=
          hsum.comp_injective fun _ _ h ↦ (Prod.ext_iff.1 h).1
        rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) hsum_i]
        refine tsum_congr fun s ↦ ?_
        rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
      rw [htsum_enorm, sum_prod_count_fintype_eq hsum]
    have hle : (∫⁻ p : M × ι, ‖⟪mgSystem g u p, f⟫_ℂ‖ₑ ^ 2 ∂
        ((Measure.count : Measure M).prod Measure.count)) ≤ ENNReal.ofReal B₁ * ‖f‖ₑ ^ 2 := by
      rw [hlint, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg f), ← ENNReal.ofReal_mul hB₁]
      exact ENNReal.ofReal_le_ofReal htsum
    refine ⟨(memLp_two_iff_integrable_sq_norm hasm).2 ⟨hasm.norm.pow 2, ?_⟩, hle⟩
    simpa [HasFiniteIntegral, Real.eNorm_of_nonneg (sq_nonneg _),
      ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm] using
        hle.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.pow_lt_top eNorm_lt_top))
  rw [isContinuousFrame_iff]
  refine ⟨hA₁, hAB₁, hbes, huW, fun f hfW ↦ ?_⟩
  have hmem := hbes.memLp f
  have hlint : (∫⁻ p : M × ι, ‖⟪mgSystem g u p, f⟫_ℂ‖ₑ ^ 2 ∂
      ((Measure.count : Measure M).prod Measure.count)) =
      ENNReal.ofReal (∑' p : M × ι, ‖⟪mgSystem g u p, f⟫_ℂ‖ ^ 2) := by
    rw [lintegral_prod_count fun _ ↦ (measurable_of_countable _).aemeasurable]
    simp_rw [lintegral_count]
    have hsum : Summable (fun p : M × ι ↦ ‖⟪mgSystem g u p, f⟫_ℂ‖ ^ 2) := by
      have hinner : ∀ p : M × ι,
          ⟪mgSystem g u p, f⟫_ℂ = ⟪(⟨mgSystem g u p, huW p⟩ : W), (⟨f, hfW⟩ : W)⟫_ℂ := fun _ ↦
        rfl
      simp_rw [hinner]; exact hfr.isBesselFamily.summable ⟨f, hfW⟩
    have htsum_enorm : (∑ i : ι, ∑' s : M, ‖⟪mgSystem g u (s, i), f⟫_ℂ‖ₑ ^ 2) =
        ENNReal.ofReal (∑ i : ι, ∑' s : M, ‖⟪mgSystem g u (s, i), f⟫_ℂ‖ ^ 2) := by
      rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ tsum_nonneg fun _ ↦ sq_nonneg _]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hsum_i : Summable (fun s : M ↦ ‖⟪mgSystem g u (s, i), f⟫_ℂ‖ ^ 2) :=
        hsum.comp_injective fun _ _ h ↦ (Prod.ext_iff.1 h).1
      rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) hsum_i]
      refine tsum_congr fun s ↦ ?_
      rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
    rw [htsum_enorm, sum_prod_count_fintype_eq hsum]
  have hint_eq : (∫ p : M × ι, ‖⟪mgSystem g u p, f⟫_ℂ‖ ^ 2 ∂
      ((Measure.count : Measure M).prod Measure.count)) =
      ∑' p : M × ι, ‖⟪mgSystem g u p, f⟫_ℂ‖ ^ 2 := by
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ ↦ sq_nonneg _)
      (hmem.integrable_norm_pow two_ne_zero).aestronglyMeasurable]
    simp_rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
    rw [hlint, ENNReal.toReal_ofReal (tsum_nonneg fun _ ↦ sq_nonneg _)]
  rw [hint_eq]
  have hinner : ∀ p : M × ι,
      ⟪mgSystem g u p, f⟫_ℂ = ⟪(⟨mgSystem g u p, huW p⟩ : W), (⟨f, hfW⟩ : W)⟫_ℂ := fun _ ↦ rfl
  simp_rw [hinner]
  exact (hfr_sum ⟨f, hfW⟩).2.1

/-- Global setup of the biorthogonal MG Riesz-basis characterization: under Parseval-determining
`g`, closed `V` and multiplication-invariant `W` with `E_D(A)` a Riesz basis for `V` satisfy
`R(V, W) > 0` and `R(W, V) > 0` iff there exists `A'` such that `E_D(A')` is a biorthogonal
Riesz basis for `W`, in which case the MG reproducing formulas hold. -/
theorem thm_1_4_global {X M H ι : Type*} [MeasurableSpace X] [MeasurableSpace M]
    [MeasurableSingletonClass M] [Countable M] [DecidableEq M] [Finite ι] [DecidableEq ι]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {μX : Measure X} {g : M → Lp ℂ ∞ μX}
    (hg : IsParsevalDetermining μX Measure.count g) {V W : Submodule ℂ (Lp H 2 μX)}
    [CompleteSpace V] [CompleteSpace W]
    (hW_mi : IsMultiplicationInvariant (Set.range g) W)
    {A : ι → Lp H 2 μX} {A₀ B₀ : ℝ}
    (hAV : ∀ p : M × ι, mgSystem g A p ∈ V)
    (hbA : InnerProductSpace.IsRieszBasis ℂ (fun p : M × ι ↦ (⟨mgSystem g A p, hAV p⟩ : V))
      A₀ B₀) :
    ((∃ (A' : ι → Lp H 2 μX) (A₀' B₀' : ℝ) (hA'W : ∀ p : M × ι, mgSystem g A' p ∈ W),
        InnerProductSpace.IsRieszBasis ℂ (fun p : M × ι ↦ (⟨mgSystem g A' p, hA'W p⟩ : W))
          A₀' B₀' ∧
        (∀ s s' i i', ⟪mgSystem g A (s, i), mgSystem g A' (s', i')⟫_ℂ =
          if i = i' ∧ s = s' then 1 else 0)) →
        0 < V.infCosineAngle W ∧ 0 < W.infCosineAngle V) ∧
      ((0 < V.infCosineAngle W ∧ 0 < W.infCosineAngle V) →
        ∃ (A' : ι → Lp H 2 μX) (A₀' B₀' : ℝ) (hA'W : ∀ p : M × ι, mgSystem g A' p ∈ W),
          InnerProductSpace.IsRieszBasis ℂ (fun p : M × ι ↦ (⟨mgSystem g A' p, hA'W p⟩ : W))
            A₀' B₀' ∧
          (∀ s s' i i', ⟪mgSystem g A (s, i), mgSystem g A' (s', i')⟫_ℂ =
            if i = i' ∧ s = s' then 1 else 0) ∧
          (∀ f ∈ V, HasSum (fun p : M × ι ↦ ⟪mgSystem g A' p, f⟫_ℂ • mgSystem g A p) f) ∧
          (∀ h ∈ W, HasSum (fun p : M × ι ↦ ⟪mgSystem g A p, h⟫_ℂ • mgSystem g A' p) h)) := by
  cases nonempty_fintype ι
  refine ⟨fun ⟨A', A₀', B₀', hA'W, hbA', hbio⟩ ↦
      (thm_1_4_global_forward hAV hbA hA'W hbA' hbio).1,
    fun ⟨hVW, hWV⟩ ↦ ?_⟩
  let P : V ≃L[ℂ] W := Submodule.restrictedOrthogonalProjEquiv hVW hWV
  let u : ι → Lp H 2 μX := fun i ↦ W.starProjection (A i)
  have hu_mem : ∀ i : ι, u i ∈ W := fun i ↦ Submodule.starProjection_apply_mem W (A i)
  have hu_eq : ∀ p : M × ι, mgSystem g u p = ((P ⟨mgSystem g A p, hAV p⟩ : W) : Lp H 2 μX) :=
    fun ⟨s, i⟩ ↦ by
      dsimp only [P]
      rw [Submodule.coe_restrictedOrthogonalProjEquiv_apply, Submodule.coe_mk,
        mgSystem_apply, mgSystem_apply]
      exact (starProjection_multiplicationOperator_eq hg hW_mi (g s) (A i)).symm
  have huW : ∀ p : M × ι, mgSystem g u p ∈ W := fun p ↦ by
    rw [hu_eq p]; exact (P ⟨mgSystem g A p, hAV p⟩).2
  have hu_sub : (fun p : M × ι ↦ (⟨mgSystem g u p, huW p⟩ : W)) =
      fun p : M × ι ↦ P ⟨mgSystem g A p, hAV p⟩ := funext fun p ↦ Subtype.ext (hu_eq p)
  obtain ⟨A₁, B₁, hb_u0⟩ := isRieszBasis_map_continuousLinearEquiv hbA P
  have hb_u : InnerProductSpace.IsRieszBasis ℂ (fun p : M × ι ↦ (⟨mgSystem g u p, huW p⟩ : W))
      A₁ B₁ := by rw [hu_sub]; exact hb_u0
  let : MeasurableSpace ι := ⊤
  have : MeasurableSingletonClass ι := ⟨fun _ ↦ trivial⟩
  have hf_u := isContinuousFrame_of_isRieszBasis_mgSystem hW_mi.isClosed huW hb_u
  let S_W : W ≃L[ℂ] W := hb_u.isHilbertFrame.frameEquiv
  have hSW_eq : ∀ z : W, (S_W z : Lp H 2 μX) =
      hf_u.isContinuousBessel.synthesisCLM
        (hf_u.isContinuousBessel.analysisCLM (z : Lp H 2 μX)) :=
    fun z ↦ by
      refine eq_of_forall_inner_submodule_eq W (S_W z).2
        (hf_u.isContinuousBessel.synthesisCLM_mem hW_mi.isClosed huW _) fun y ↦ ?_
      have hL : ⟪(S_W z : Lp H 2 μX), (y : Lp H 2 μX)⟫_ℂ =
          ∑' p : M × ι, ⟪(z : Lp H 2 μX), mgSystem g u p⟫_ℂ *
            ⟪mgSystem g u p, (y : Lp H 2 μX)⟫_ℂ := by
        have hfl := hb_u.isHilbertFrame.isBesselFamily.inner_frameCLM_left z y
        rw [← hb_u.isHilbertFrame.frameEquiv_apply z] at hfl
        have hlp := lp.inner_eq_tsum (𝕜 := ℂ)
          (hb_u.isHilbertFrame.isBesselFamily.analysisCLM z)
          (hb_u.isHilbertFrame.isBesselFamily.analysisCLM y)
        rw [← Submodule.coe_inner, hfl, hlp]
        refine tsum_congr fun p ↦ ?_
        simp only [InnerProductSpace.IsBesselFamily.analysisCLM_apply, Submodule.coe_inner,
          RCLike.inner_apply, inner_conj_symm, mul_comm]
      have hR : ⟪hf_u.isContinuousBessel.synthesisCLM
            (hf_u.isContinuousBessel.analysisCLM (z : Lp H 2 μX)), (y : Lp H 2 μX)⟫_ℂ =
          ∑' p : M × ι, ⟪(z : Lp H 2 μX), mgSystem g u p⟫_ℂ *
            ⟪mgSystem g u p, (y : Lp H 2 μX)⟫_ℂ := by
        rw [inner_synthesisCLM_analysisCLM_left hf_u.isContinuousBessel hf_u.isContinuousBessel]
        have hint : Integrable (fun p : M × ι ↦
            ⟪(z : Lp H 2 μX), mgSystem g u p⟫_ℂ * ⟪mgSystem g u p, (y : Lp H 2 μX)⟫_ℂ)
            ((Measure.count : Measure M).prod Measure.count) := by
          have hz_mem := hf_u.isContinuousBessel.memLp (z : Lp H 2 μX)
          have hy_mem := hf_u.isContinuousBessel.memLp (y : Lp H 2 μX)
          refine (hz_mem.star.integrable_mul hy_mem).congr (Eventually.of_forall fun p ↦ ?_)
          rw [Pi.mul_apply, Pi.star_apply, ← starRingEnd_apply, inner_conj_symm]
        rw [integral_prod_count hint]
        have hsum_all : Summable (fun p : M × ι ↦
            ⟪(z : Lp H 2 μX), mgSystem g u p⟫_ℂ * ⟪mgSystem g u p, (y : Lp H 2 μX)⟫_ℂ) :=
          (lp.summable_inner
            (hb_u.isHilbertFrame.isBesselFamily.analysisCLM z)
            (hb_u.isHilbertFrame.isBesselFamily.analysisCLM y)).congr fun p ↦ by
            simp only [InnerProductSpace.IsBesselFamily.analysisCLM_apply, Submodule.coe_inner,
              RCLike.inner_apply, inner_conj_symm, mul_comm]
        rw [sum_prod_count_fintype_eq hsum_all]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hint_i := (integrable_prod_count_iff.1 hint) i
        rw [integral_countable hint_i]
        refine tsum_congr fun s ↦ ?_
        simp [Measure.real]
      exact hL.trans hR.symm
  have hW_univ := hW_mi.univ_of_isParsevalDetermining hg
  have hSW_comm : ∀ (φ : Lp ℂ ∞ μX) (z : W),
      (S_W ⟨Lp.multiplicationOperator (E := H) φ (z : Lp H 2 μX),
        hW_univ.mul_mem trivial z.2⟩ : Lp H 2 μX) =
      Lp.multiplicationOperator (E := H) φ (S_W z : Lp H 2 μX) := fun φ z ↦ by
    refine eq_of_forall_inner_submodule_eq W (S_W _).2
      (hW_univ.mul_mem trivial (S_W z).2) fun y ↦ ?_
    have hL : ⟪(S_W ⟨Lp.multiplicationOperator (E := H) φ (z : Lp H 2 μX),
        hW_univ.mul_mem trivial z.2⟩ : Lp H 2 μX), (y : Lp H 2 μX)⟫_ℂ =
        ∫ x : X, star ((φ : X → ℂ) x) *
          ⟪dualGramOp u x (((z : Lp H 2 μX) : X → H) x),
            ((y : Lp H 2 μX) : X → H) x⟫_ℂ ∂μX := by
      rw [hSW_eq, prop_2_3_inner_synthesisCLM_analysisCLM hg hf_u.isContinuousBessel
        hf_u.isContinuousBessel]
      refine integral_congr_ae ?_
      filter_upwards [Lp.multiplicationOperator_ae φ (z : Lp H 2 μX)] with x hx
      rw [← ContinuousLinearMap.comp_apply, ← dualGramOp_def u x, hx, map_smul,
        inner_smul_left, starRingEnd_apply]
    have hR : ⟪Lp.multiplicationOperator (E := H) φ (S_W z : Lp H 2 μX),
        (y : Lp H 2 μX)⟫_ℂ =
        ∫ x : X, star ((φ : X → ℂ) x) *
          ⟪dualGramOp u x (((z : Lp H 2 μX) : X → H) x),
            ((y : Lp H 2 μX) : X → H) x⟫_ℂ ∂μX := by
      rw [← (Lp.multiplicationOperator (E := H) φ).adjoint_inner_right,
        Lp.adjoint_multiplicationOperator, hSW_eq,
        prop_2_3_inner_synthesisCLM_analysisCLM hg hf_u.isContinuousBessel
        hf_u.isContinuousBessel]
      refine integral_congr_ae ?_
      filter_upwards [Lp.multiplicationOperator_ae (star φ) (y : Lp H 2 μX),
        Lp.coeFn_star φ] with x hx hstar
      rw [← ContinuousLinearMap.comp_apply, ← dualGramOp_def u x, hx, hstar, Pi.star_apply,
        inner_smul_right]
    exact hL.trans hR.symm
  have hSW_symm_comm : ∀ (φ : Lp ℂ ∞ μX) (z : W),
      (S_W.symm ⟨Lp.multiplicationOperator (E := H) φ (z : Lp H 2 μX),
        hW_univ.mul_mem trivial z.2⟩ : Lp H 2 μX) =
      Lp.multiplicationOperator (E := H) φ (S_W.symm z : Lp H 2 μX) := fun φ z ↦ by
    let w := S_W.symm z
    have hz : z = S_W w := (S_W.apply_symm_apply z).symm
    have hcomm := hSW_comm φ w
    have hinv := congrArg (fun v : W ↦ (S_W.symm v : Lp H 2 μX))
      (Subtype.ext hcomm.symm :
        ⟨Lp.multiplicationOperator (E := H) φ (S_W w : Lp H 2 μX),
          hW_univ.mul_mem trivial (S_W w).2⟩ =
        S_W ⟨Lp.multiplicationOperator (E := H) φ (w : Lp H 2 μX),
          hW_univ.mul_mem trivial w.2⟩)
    simpa only [S_W.symm_apply_apply, ← hz] using hinv
  let A' : ι → Lp H 2 μX := fun i ↦ (S_W.symm ⟨u i, hu_mem i⟩ : Lp H 2 μX)
  have hA'_eq : ∀ p : M × ι, mgSystem g A' p =
      ((hb_u.isHilbertFrame.dualFamily p : W) : Lp H 2 μX) := fun ⟨s, i⟩ ↦ by
    rw [mgSystem_apply, ← hSW_symm_comm (g s) ⟨u i, hu_mem i⟩,
      InnerProductSpace.IsHilbertFrame.dualFamily_apply]
    dsimp only [S_W]
    exact congrArg (fun v : W ↦ (hb_u.isHilbertFrame.frameEquiv.symm v : Lp H 2 μX))
      (Subtype.ext (mgSystem_apply g u (s, i)).symm)
  have hA'W : ∀ p : M × ι, mgSystem g A' p ∈ W := fun p ↦ by
    rw [hA'_eq p]; exact (hb_u.isHilbertFrame.dualFamily p).2
  have hA'_sub : (fun p : M × ι ↦ (⟨mgSystem g A' p, hA'W p⟩ : W)) =
      hb_u.isHilbertFrame.dualFamily := funext fun p ↦ Subtype.ext (hA'_eq p)
  have hmin : InnerProductSpace.IsMinimalFamily ℂ hb_u.isHilbertFrame.dualFamily := by
    rw [InnerProductSpace.isMinimalFamily_iff]
    intro p hmem
    let w_p : W := ⟨mgSystem g u p, huW p⟩
    have h0 : ∀ z ∈ (Submodule.span ℂ
        (hb_u.isHilbertFrame.dualFamily '' {q : M × ι | q ≠ p})).topologicalClosure,
        ⟪z, w_p⟫_ℂ = 0 := by
      have hclosed : IsClosed {z : W | ⟪z, w_p⟫_ℂ = 0} :=
        isClosed_eq (continuous_id.inner continuous_const) continuous_const
      have hsub : (Submodule.span ℂ
          (hb_u.isHilbertFrame.dualFamily '' {q : M × ι | q ≠ p}) : Set W) ⊆
          {z : W | ⟪z, w_p⟫_ℂ = 0} := by
        intro z hz
        refine Submodule.span_induction ?_ (by simp)
          (fun a b _ _ ha hb ↦ by
            change ⟪a, w_p⟫_ℂ = 0 at ha; change ⟪b, w_p⟫_ℂ = 0 at hb
            change ⟪a + b, w_p⟫_ℂ = 0; rw [inner_add_left, ha, hb, add_zero])
          (fun c a _ ha ↦ by
            change ⟪a, w_p⟫_ℂ = 0 at ha
            change ⟪c • a, w_p⟫_ℂ = 0; rw [inner_smul_left, ha, mul_zero]) hz
        rintro _ ⟨q, hqp, rfl⟩
        have hne : q ≠ p := hqp
        simpa [w_p, hne] using hb_u.dualFamily_inner_eq_ite q p
      exact fun z hz ↦ closure_minimal hsub hclosed hz
    have h1 := h0 (hb_u.isHilbertFrame.dualFamily p) hmem
    have h2 : ⟪hb_u.isHilbertFrame.dualFamily p, w_p⟫_ℂ = 1 := by
      simpa [w_p] using hb_u.dualFamily_inner_eq_ite p p
    rw [h2] at h1
    exact one_ne_zero h1
  have hbA' : InnerProductSpace.IsRieszBasis ℂ
      (fun p : M × ι ↦ (⟨mgSystem g A' p, hA'W p⟩ : W)) B₁⁻¹ A₁⁻¹ := by
    rw [hA'_sub]
    exact hb_u.isHilbertFrame.isHilbertFrame_dualFamily.isRieszBasis_of_isMinimalFamily hmin
  have hbio : ∀ s s' i i', ⟪mgSystem g A (s, i), mgSystem g A' (s', i')⟫_ℂ =
      if i = i' ∧ s = s' then 1 else 0 := fun s s' i i' ↦ by
    conv_lhs => rw [← Submodule.starProjection_eq_self_iff.2 (hA'W (s', i'))]
    rw [← W.inner_starProjection_left_eq_right]
    have hproj : W.starProjection (mgSystem g A (s, i)) = mgSystem g u (s, i) := by
      rw [mgSystem_apply, mgSystem_apply]
      exact starProjection_multiplicationOperator_eq hg hW_mi (g s) (A i)
    rw [hproj, hA'_eq (s', i')]
    change ⟪(⟨mgSystem g u (s, i), huW (s, i)⟩ : W).1,
      (hb_u.isHilbertFrame.dualFamily (s', i') : W).1⟫_ℂ = _
    rw [← Submodule.coe_inner, hb_u.inner_dualFamily_eq_ite (s, i) (s', i')]
    by_cases hsi : (s, i) = (s', i')
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hsi; simp
    · have hneq : ¬ (i = i' ∧ s = s') := fun ⟨hi, hs⟩ ↦ hsi (Prod.ext hs hi)
      simp [hsi, hneq]
  have hrep := reproducing_of_biorthogonal_rieszBasis hAV hbA hA'W hbA' hbio
  exact ⟨A', B₁⁻¹, A₁⁻¹, hA'W, hbA', hbio, hrep.1, hrep.2⟩

/-- Global characterization of mutual positivity of infimum cosine angles in terms of
biorthogonal MG Riesz bases, together with the reproducing formulas for every biorthogonal MG
Riesz basis `A'`. -/
theorem thm_1_4_global_iff {X M H ι : Type*} [MeasurableSpace X] [MeasurableSpace M]
    [MeasurableSingletonClass M] [Countable M] [DecidableEq M] [Finite ι] [DecidableEq ι]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {μX : Measure X} {g : M → Lp ℂ ∞ μX}
    (hg : IsParsevalDetermining μX Measure.count g) {V W : Submodule ℂ (Lp H 2 μX)}
    [CompleteSpace V] [CompleteSpace W]
    (hW_mi : IsMultiplicationInvariant (Set.range g) W)
    {A : ι → Lp H 2 μX} {A₀ B₀ : ℝ}
    (hAV : ∀ p : M × ι, mgSystem g A p ∈ V)
    (hbA : InnerProductSpace.IsRieszBasis ℂ (fun p : M × ι ↦ (⟨mgSystem g A p, hAV p⟩ : V))
      A₀ B₀) :
    ((0 < V.infCosineAngle W ∧ 0 < W.infCosineAngle V) ↔
      ∃ (A' : ι → Lp H 2 μX) (A₀' B₀' : ℝ) (hA'W : ∀ p : M × ι, mgSystem g A' p ∈ W),
        InnerProductSpace.IsRieszBasis ℂ (fun p : M × ι ↦ (⟨mgSystem g A' p, hA'W p⟩ : W))
          A₀' B₀' ∧
        (∀ s s' i i', ⟪mgSystem g A (s, i), mgSystem g A' (s', i')⟫_ℂ =
          if i = i' ∧ s = s' then 1 else 0)) ∧
      ∀ (A' : ι → Lp H 2 μX) (A₀' B₀' : ℝ) (hA'W : ∀ p : M × ι, mgSystem g A' p ∈ W),
        InnerProductSpace.IsRieszBasis ℂ (fun p : M × ι ↦ (⟨mgSystem g A' p, hA'W p⟩ : W))
          A₀' B₀' →
        (∀ s s' i i', ⟪mgSystem g A (s, i), mgSystem g A' (s', i')⟫_ℂ =
          if i = i' ∧ s = s' then 1 else 0) →
        (∀ f ∈ V, HasSum (fun p : M × ι ↦ ⟪mgSystem g A' p, f⟫_ℂ • mgSystem g A p) f) ∧
          (∀ h ∈ W, HasSum (fun p : M × ι ↦ ⟪mgSystem g A p, h⟫_ℂ • mgSystem g A' p) h) := by
  have hmain := thm_1_4_global hg hW_mi hAV hbA
  refine ⟨⟨fun hpos ↦ ?_, hmain.1⟩, fun A' A₀' B₀' hA'W hbA' hbio ↦ ?_⟩
  · obtain ⟨A', A₀', B₀', hA'W, hbA', hbio, _, _⟩ := hmain.2 hpos
    exact ⟨A', A₀', B₀', hA'W, hbA', hbio⟩
  · exact (thm_1_4_global_forward hAV hbA hA'W hbA' hbio).2

/-- Iterated series form of the global MG reproducing formulas: summing over the finite generator
index `i : ι` first and then over `s : M` recovers `f ∈ V` and `h ∈ W` unconditionally. -/
theorem thm_1_4_global_iterated_reproducing {X M H ι : Type*} [MeasurableSpace X]
    [MeasurableSpace M] [MeasurableSingletonClass M] [Countable M] [DecidableEq M]
    [Fintype ι] [DecidableEq ι] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {μX : Measure X} {g : M → Lp ℂ ∞ μX}
    (hg : IsParsevalDetermining μX Measure.count g) {V W : Submodule ℂ (Lp H 2 μX)}
    [CompleteSpace V] [CompleteSpace W]
    (hW_mi : IsMultiplicationInvariant (Set.range g) W)
    {A : ι → Lp H 2 μX} {A₀ B₀ : ℝ}
    (hAV : ∀ p : M × ι, mgSystem g A p ∈ V)
    (hbA : InnerProductSpace.IsRieszBasis ℂ (fun p : M × ι ↦ (⟨mgSystem g A p, hAV p⟩ : V))
      A₀ B₀)
    (hpos : 0 < V.infCosineAngle W ∧ 0 < W.infCosineAngle V) :
    ∃ (A' : ι → Lp H 2 μX) (A₀' B₀' : ℝ) (hA'W : ∀ p : M × ι, mgSystem g A' p ∈ W),
      InnerProductSpace.IsRieszBasis ℂ (fun p : M × ι ↦ (⟨mgSystem g A' p, hA'W p⟩ : W))
        A₀' B₀' ∧
      (∀ s s' i i', ⟪mgSystem g A (s, i), mgSystem g A' (s', i')⟫_ℂ =
        if i = i' ∧ s = s' then 1 else 0) ∧
      (∀ f ∈ V,
        HasSum (fun s : M ↦ ∑ i : ι, ⟪mgSystem g A' (s, i), f⟫_ℂ • mgSystem g A (s, i)) f) ∧
      (∀ h ∈ W,
        HasSum (fun s : M ↦ ∑ i : ι, ⟪mgSystem g A (s, i), h⟫_ℂ • mgSystem g A' (s, i)) h) := by
  obtain ⟨A', A₀', B₀', hA'W, hbA', hbio, hrepV, hrepW⟩ :=
    (thm_1_4_global hg hW_mi hAV hbA).2 hpos
  exact ⟨A', A₀', B₀', hA'W, hbA', hbio,
    fun f hf ↦ (hrepV f hf).prod_fiberwise fun _ ↦ hasSum_fintype _,
    fun h hh ↦ (hrepW h hh).prod_fiberwise fun _ ↦ hasSum_fintype _⟩

end GlobalSetup

section Localization

/-- Pointwise Riesz-sequence localization: if `mgSystem g A` is an `(A₀, B₀)`-Riesz sequence
in `Lp H 2 μX` with Parseval-determining and orthonormal `g`, then `{A i x | i : ι}` is an
`(A₀, B₀)`-Riesz sequence in `H` for `μX`-a.e. `x`. -/
theorem isRieszSequence_ae_of_isRieszSequence_mgSystem {X M H ι : Type*} [MeasurableSpace X]
    [MeasurableSpace M] [MeasurableSingletonClass M] [Countable M] [Finite ι]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {μX : Measure X} [IsFiniteMeasure μX] {g : M → Lp ℂ ∞ μX}
    (hg : IsParsevalDetermining μX Measure.count g)
    (hg_orth : Orthonormal ℂ (fun s : M ↦ lpTopToTwo (g s)))
    {A : ι → Lp H 2 μX} {A₀ B₀ : ℝ}
    (hr : InnerProductSpace.IsRieszSequence ℂ (mgSystem g A) A₀ B₀) :
    ∀ᵐ x ∂μX, InnerProductSpace.IsRieszSequence ℂ (fun i : ι ↦ (A i : X → H) x) A₀ B₀ := by
  classical
  cases nonempty_fintype ι
  let : MeasurableSpace ι := ⊤
  have : MeasurableSingletonClass ι := ⟨fun _ ↦ trivial⟩
  obtain ⟨hA₀, hAB₀, _⟩ := InnerProductSpace.isRieszSequence_iff.1 hr
  have hB₀ : 0 ≤ B₀ := (hA₀.trans_le hAB₀).le
  have hbes : IsContinuousBessel ((Measure.count : Measure M).prod Measure.count)
      (mgSystem g A) B₀ := by
    rw [isContinuousBessel_iff]
    refine ⟨hB₀, fun f ↦ ?_⟩
    have hsum : Summable (fun p : M × ι ↦ ‖⟪mgSystem g A p, f⟫_ℂ‖ ^ 2) :=
      hr.isBesselFamily.summable f
    have htsum : (∑' p : M × ι, ‖⟪mgSystem g A p, f⟫_ℂ‖ ^ 2) ≤ B₀ * ‖f‖ ^ 2 :=
      hr.isBesselFamily.tsum_le f
    have hasm : AEStronglyMeasurable (fun p : M × ι ↦ ⟪mgSystem g A p, f⟫_ℂ)
        ((Measure.count : Measure M).prod Measure.count) :=
      (measurable_of_countable _).aestronglyMeasurable
    have hlint : (∫⁻ p : M × ι, ‖⟪mgSystem g A p, f⟫_ℂ‖ₑ ^ 2 ∂
        ((Measure.count : Measure M).prod Measure.count)) =
        ENNReal.ofReal (∑' p : M × ι, ‖⟪mgSystem g A p, f⟫_ℂ‖ ^ 2) := by
      rw [lintegral_prod_count fun _ ↦ (measurable_of_countable _).aemeasurable]
      simp_rw [lintegral_count]
      rw [sum_prod_count_fintype_eq hsum,
        ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ tsum_nonneg fun _ ↦ sq_nonneg _]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hsum_i : Summable (fun s : M ↦ ‖⟪mgSystem g A (s, i), f⟫_ℂ‖ ^ 2) :=
        hsum.comp_injective fun _ _ h ↦ (Prod.ext_iff.1 h).1
      rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) hsum_i]
      refine tsum_congr fun s ↦ ?_
      rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
    have hle : (∫⁻ p : M × ι, ‖⟪mgSystem g A p, f⟫_ℂ‖ₑ ^ 2 ∂
        ((Measure.count : Measure M).prod Measure.count)) ≤ ENNReal.ofReal B₀ * ‖f‖ₑ ^ 2 := by
      rw [hlint, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg f), ← ENNReal.ofReal_mul hB₀]
      exact ENNReal.ofReal_le_ofReal htsum
    refine ⟨(memLp_two_iff_integrable_sq_norm hasm).2 ⟨hasm.norm.pow 2, ?_⟩, hle⟩
    simpa [HasFiniteIntegral, Real.eNorm_of_nonneg (sq_nonneg _),
      ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm] using
        hle.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.pow_lt_top eNorm_lt_top))
  have hae_dual : ∀ᵐ x ∂μX, ∀ u : H,
      ∑ i : ι, ‖⟪(A i : X → H) x, u⟫_ℂ‖ ^ 2 ≤ B₀ * ‖u‖ ^ 2 :=
    ((isContinuousBessel_mgSystem_iff_ae hg A B₀).1 hbes).2
  have hae_upp : ∀ᵐ x ∂μX, ∀ (s : Finset ι) (c : ι → ℂ),
      ‖∑ i ∈ s, c i • (A i : X → H) x‖ ^ 2 ≤ B₀ * ∑ i ∈ s, ‖c i‖ ^ 2 := by
    filter_upwards [hae_dual] with x hx s c
    set u := ∑ i ∈ s, c i • (A i : X → H) x
    by_cases hu0 : ‖u‖ = 0
    · rw [hu0, zero_pow two_ne_zero]
      exact mul_nonneg hB₀ (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    have hu_pos : 0 < ‖u‖ ^ 2 := sq_pos_of_pos (lt_of_le_of_ne (norm_nonneg u) (Ne.symm hu0))
    have h1 : ‖u‖ ^ 2 ≤ ∑ i ∈ s, ‖c i‖ * ‖⟪(A i : X → H) x, u⟫_ℂ‖ := by
      have hre : ‖u‖ ^ 2 = RCLike.re ⟪u, u⟫_ℂ := (inner_self_eq_norm_sq (𝕜 := ℂ) u).symm
      rw [hre]; dsimp [u]; simp only [sum_inner, inner_smul_left]; rw [Complex.re_sum]
      refine (Finset.sum_le_sum fun i _ ↦ ?_)
      calc RCLike.re (star (c i) * ⟪(A i : X → H) x, u⟫_ℂ)
          ≤ ‖star (c i) * ⟪(A i : X → H) x, u⟫_ℂ‖ := RCLike.re_le_norm _
        _ = ‖c i‖ * ‖⟪(A i : X → H) x, u⟫_ℂ‖ := by rw [norm_mul, norm_star]
    have h2 : (‖u‖ ^ 2) * (‖u‖ ^ 2) ≤ (‖u‖ ^ 2) * (B₀ * ∑ i ∈ s, ‖c i‖ ^ 2) := by
      calc (‖u‖ ^ 2) * (‖u‖ ^ 2) = (‖u‖ ^ 2) ^ 2 := (sq _).symm
        _ ≤ (∑ i ∈ s, ‖c i‖ * ‖⟪(A i : X → H) x, u⟫_ℂ‖) ^ 2 :=
            pow_le_pow_left₀ (sq_nonneg _) h1 2
        _ ≤ (∑ i ∈ s, ‖c i‖ ^ 2) * (∑ i ∈ s, ‖⟪(A i : X → H) x, u⟫_ℂ‖ ^ 2) :=
            Finset.sum_mul_sq_le_sq_mul_sq s _ _
        _ ≤ (∑ i ∈ s, ‖c i‖ ^ 2) * (∑ i : ι, ‖⟪(A i : X → H) x, u⟫_ℂ‖ ^ 2) :=
            mul_le_mul_of_nonneg_left
              (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _)
              (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        _ ≤ (∑ i ∈ s, ‖c i‖ ^ 2) * (B₀ * ‖u‖ ^ 2) :=
            mul_le_mul_of_nonneg_left (hx u) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        _ = (‖u‖ ^ 2) * (B₀ * ∑ i ∈ s, ‖c i‖ ^ 2) := by ring
    exact le_of_mul_le_mul_left h2 hu_pos
  let b := hilbertBasis_of_isParsevalDetermining hg hg_orth
  have hb_coe : ∀ s : M, b s = lpTopToTwo (g s) :=
    hilbertBasis_of_isParsevalDetermining_apply hg hg_orth
  have hae_low_c : ∀ c : ι → ℂ, ∀ᵐ x ∂μX,
      A₀ * ∑ i : ι, ‖c i‖ ^ 2 ≤ ‖∑ i : ι, c i • (A i : X → H) x‖ ^ 2 := fun c ↦ by
    let F : X → H := fun x ↦ ∑ i : ι, c i • (A i : X → H) x
    have hF_asm : AEStronglyMeasurable F μX := Finset.aestronglyMeasurable_fun_sum Finset.univ
      fun i _ ↦ (Lp.aestronglyMeasurable (A i)).const_smul (c i)
    let M_c : ℝ := √(B₀ * ∑ i : ι, ‖c i‖ ^ 2)
    have hF_bdd : ∀ᵐ x ∂μX, ‖F x‖ ≤ M_c := by
      filter_upwards [hae_upp] with x hx
      rw [← Real.sqrt_sq (norm_nonneg (F x))]
      exact Real.sqrt_le_sqrt (hx Finset.univ c)
    have hF_int : Integrable (fun x : X ↦ ‖F x‖ ^ 2) μX :=
      (MemLp.of_bound hF_asm M_c hF_bdd).integrable_norm_pow two_ne_zero
    refine ae_le_of_forall_setIntegral_le (integrable_const _) hF_int fun E hE _ ↦ ?_
    let χ : Lp ℂ 2 μX := indicatorConstLp 2 hE (measure_ne_top μX E) (1 : ℂ)
    let d : M → ℂ := b.repr χ
    let ψ : Finset M → Lp ℂ 2 μX := fun K ↦ ∑ s ∈ K, d s • lpTopToTwo (g s)
    let Φ : Finset M → Lp H 2 μX := fun K ↦
      ∑ p ∈ K ×ˢ Finset.univ, (d p.1 * c p.2) • mgSystem g A p
    have hψ_tend : Tendsto ψ atTop (𝓝 χ) := (b.hasSum_repr χ).congr_fun fun s ↦ by rw [hb_coe]
    have hG_mem : MemLp (fun x : X ↦ (χ : X → ℂ) x • F x) 2 μX :=
      (Lp.memLp χ).of_le_mul ((Lp.aestronglyMeasurable χ).smul hF_asm)
        (by filter_upwards [hF_bdd] with x hx
            rw [norm_smul, mul_comm]; exact mul_le_mul_of_nonneg_right hx (norm_nonneg _))
    let G : Lp H 2 μX := hG_mem.toLp (fun x : X ↦ (χ : X → ℂ) x • F x)
    have hΦ_coe : ∀ K : Finset M, (Φ K : X → H) =ᵐ[μX]
        fun x ↦ (ψ K : X → ℂ) x • F x := fun K ↦ by
      have hae1 : (Φ K : X → H) =ᵐ[μX] fun x ↦ ∑ p ∈ K ×ˢ Finset.univ,
          (d p.1 * c p.2) • ((g p.1 : X → ℂ) x • (A p.2 : X → H) x) := by
        have hsum_fn := coeFn_finset_sum (K ×ˢ Finset.univ) fun p ↦
          (d p.1 * c p.2) • mgSystem g A p
        have hterm : ∀ p : M × ι, ∀ᵐ x ∂μX,
            (((d p.1 * c p.2) • mgSystem g A p : Lp H 2 μX) : X → H) x =
              (d p.1 * c p.2) • ((g p.1 : X → ℂ) x • (A p.2 : X → H) x) := fun p ↦ by
          filter_upwards [Lp.coeFn_smul (d p.1 * c p.2) (mgSystem g A p),
            mgSystem_ae g A p] with x hx1 hx2
          rw [hx1, Pi.smul_apply, hx2]
        filter_upwards [hsum_fn, ae_all_iff.2 hterm] with x hx1 hx2
        rw [hx1]; exact Finset.sum_congr rfl fun p _ ↦ hx2 p
      have hae2 : (ψ K : X → ℂ) =ᵐ[μX] fun x ↦ ∑ s ∈ K, d s * (g s : X → ℂ) x := by
        have hsum_fn := coeFn_finset_sum K fun s ↦ d s • lpTopToTwo (g s)
        have hterm : ∀ s : M, ∀ᵐ x ∂μX,
            ((d s • lpTopToTwo (g s) : Lp ℂ 2 μX) : X → ℂ) x =
              d s * (g s : X → ℂ) x := fun s ↦ by
          filter_upwards [Lp.coeFn_smul (d s) (lpTopToTwo (g s)),
            coeFn_lpTopToTwo (g s)] with x hx1 hx2
          rw [hx1, Pi.smul_apply, smul_eq_mul, hx2]
        filter_upwards [hsum_fn, ae_all_iff.2 hterm] with x hx1 hx2
        rw [hx1]; exact Finset.sum_congr rfl fun s _ ↦ hx2 s
      filter_upwards [hae1, hae2] with x h1 h2
      rw [h1, h2, Finset.sum_product]
      simp only [Finset.sum_smul, F]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [smul_smul, smul_smul]; ring_nf
    have hΦ_tend : Tendsto Φ atTop (𝓝 G) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      have hbnd : ∀ K : Finset M, ‖Φ K - G‖ ≤ M_c * ‖ψ K - χ‖ := fun K ↦ by
        rw [← pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero]
        have h1 : ‖Φ K - G‖ ^ 2 = ∫ x : X, ‖((ψ K - χ : Lp ℂ 2 μX) : X → ℂ) x • F x‖ ^ 2 ∂μX := by
          rw [norm_sq_lp_two_eq_integral]
          refine integral_congr_ae ?_
          filter_upwards [Lp.coeFn_sub (Φ K) G, hΦ_coe K, hG_mem.coeFn_toLp,
            Lp.coeFn_sub (ψ K) χ] with x hsub hΦ hG hψ
          rw [hsub, Pi.sub_apply, hΦ, hG, hψ, Pi.sub_apply, sub_smul]
        have h2 : (∫ x : X, ‖((ψ K - χ : Lp ℂ 2 μX) : X → ℂ) x • F x‖ ^ 2 ∂μX) ≤
            ∫ x : X, M_c ^ 2 * ‖((ψ K - χ : Lp ℂ 2 μX) : X → ℂ) x‖ ^ 2 ∂μX := by
          refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ sq_nonneg _) ?_ ?_
          · exact ((Lp.memLp (ψ K - χ)).integrable_norm_pow two_ne_zero).const_mul _
          · filter_upwards [hF_bdd] with x hx
            rw [norm_smul, mul_pow, mul_comm (M_c ^ 2)]
            exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hx 2) (sq_nonneg _)
        have h3 : (∫ x : X, M_c ^ 2 * ‖((ψ K - χ : Lp ℂ 2 μX) : X → ℂ) x‖ ^ 2 ∂μX) =
            (M_c * ‖ψ K - χ‖) ^ 2 := by
          rw [integral_const_mul, ← norm_sq_lp_two_eq_integral, mul_pow]
        exact h1 ▸ h2.trans_eq h3
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
        (fun _ ↦ norm_nonneg _) hbnd
      have h0 := (tendsto_iff_norm_sub_tendsto_zero.1 hψ_tend).const_mul M_c
      simpa [mul_zero] using h0
    have hlhs_tend : Tendsto (fun K : Finset M ↦
        A₀ * ∑ p ∈ K ×ˢ Finset.univ, ‖d p.1 * c p.2‖ ^ 2) atTop
        (𝓝 (A₀ * (∑ i : ι, ‖c i‖ ^ 2) * ‖χ‖ ^ 2)) := by
      have hd_sum : HasSum (fun s : M ↦ ‖d s‖ ^ 2) (‖χ‖ ^ 2) := by
        have hn := lp.hasSum_norm (p := 2) (by norm_num) (b.repr χ)
        simpa [d, Real.rpow_two, b.repr.norm_map] using hn
      have hmul : Tendsto (fun K : Finset M ↦
          A₀ * ∑ p ∈ K ×ˢ Finset.univ, ‖d p.1 * c p.2‖ ^ 2) atTop
          (𝓝 ((A₀ * ∑ i : ι, ‖c i‖ ^ 2) * ‖χ‖ ^ 2)) := by
        refine Tendsto.congr (fun K ↦ ?_) (hd_sum.const_mul (A₀ * ∑ i : ι, ‖c i‖ ^ 2))
        rw [Finset.sum_product]
        have hprod : ∑ s ∈ K, ∑ i : ι, ‖d s * c i‖ ^ 2 =
            (∑ s ∈ K, ‖d s‖ ^ 2) * ∑ i : ι, ‖c i‖ ^ 2 := by
          simp_rw [norm_mul, mul_pow, ← Finset.mul_sum, ← Finset.sum_mul]
        rw [hprod]; ring
      simpa [mul_assoc] using hmul
    have hlow_all : ∀ K : Finset M,
        A₀ * ∑ p ∈ K ×ˢ Finset.univ, ‖d p.1 * c p.2‖ ^ 2 ≤ ‖Φ K‖ ^ 2 := fun K ↦
      hr.le_norm_sum_sq (K ×ˢ Finset.univ) fun p ↦ d p.1 * c p.2
    have hle_G : A₀ * (∑ i : ι, ‖c i‖ ^ 2) * ‖χ‖ ^ 2 ≤ ‖G‖ ^ 2 :=
      le_of_tendsto_of_tendsto hlhs_tend
        ((continuous_pow 2).continuousAt.tendsto.comp hΦ_tend.norm)
        (Eventually.of_forall hlow_all)
    have hχ_sq : ‖χ‖ ^ 2 = μX.real E := by
      rw [norm_indicatorConstLp two_ne_zero ENNReal.ofNat_ne_top, norm_one, one_mul,
        ENNReal.toReal_ofNat, one_div, ← Real.rpow_natCast, ← Real.rpow_mul measureReal_nonneg]
      norm_num
    have hG_sq : ‖G‖ ^ 2 = ∫ x in E, ‖F x‖ ^ 2 ∂μX := by
      rw [norm_sq_lp_two_eq_integral, ← integral_indicator hE]
      refine integral_congr_ae ?_
      filter_upwards [hG_mem.coeFn_toLp,
        indicatorConstLp_coeFn (μ := μX) (p := 2) (hs := hE)
          (hμs := measure_ne_top μX E) (c := (1 : ℂ))] with x hG hx
      rw [hG, hx]
      by_cases hxE : x ∈ E <;> simp [hxE]
    have hset_L : (∫ _x in E, A₀ * ∑ i : ι, ‖c i‖ ^ 2 ∂μX) =
        A₀ * (∑ i : ι, ‖c i‖ ^ 2) * ‖χ‖ ^ 2 := by
      rw [setIntegral_const, smul_eq_mul, hχ_sq, mul_comm]
    rw [hset_L]; exact hle_G.trans_eq hG_sq
  have hae_dense : ∀ᵐ x ∂μX, ∀ n : ℕ,
      A₀ * ∑ i : ι, ‖TopologicalSpace.denseSeq (ι → ℂ) n i‖ ^ 2 ≤
        ‖∑ i : ι, TopologicalSpace.denseSeq (ι → ℂ) n i • (A i : X → H) x‖ ^ 2 :=
    ae_all_iff.2 fun n ↦ hae_low_c (TopologicalSpace.denseSeq (ι → ℂ) n)
  rw [eventually_congr
    (Eventually.of_forall fun x ↦ InnerProductSpace.isRieszSequence_iff_finset)]
  filter_upwards [hae_upp, hae_dense] with x hx_upp hx_dense
  refine ⟨hA₀, hAB₀, fun s c ↦ ⟨?_, hx_upp s c⟩⟩
  let c' : ι → ℂ := fun i ↦ if i ∈ s then c i else 0
  have hsum_c : ∑ i ∈ s, ‖c i‖ ^ 2 = ∑ i : ι, ‖c' i‖ ^ 2 := by
    calc ∑ i ∈ s, ‖c i‖ ^ 2
        = ∑ i ∈ s, ‖c' i‖ ^ 2 := Finset.sum_congr rfl fun i hi ↦ by simp [c', hi]
      _ = ∑ i : ι, ‖c' i‖ ^ 2 :=
          Finset.sum_subset (Finset.subset_univ s) fun i _ hi ↦ by simp [c', hi]
  have hsum_v : ∑ i ∈ s, c i • (A i : X → H) x = ∑ i : ι, c' i • (A i : X → H) x := by
    calc ∑ i ∈ s, c i • (A i : X → H) x
        = ∑ i ∈ s, c' i • (A i : X → H) x := Finset.sum_congr rfl fun i hi ↦ by simp [c', hi]
      _ = ∑ i : ι, c' i • (A i : X → H) x :=
          Finset.sum_subset (Finset.subset_univ s) fun i _ hi ↦ by simp [c', hi]
  rw [hsum_c, hsum_v]
  have hcont_l : Continuous fun w : ι → ℂ ↦ A₀ * ∑ i : ι, ‖w i‖ ^ 2 := by fun_prop
  have hcont_r : Continuous fun w : ι → ℂ ↦ ‖∑ i : ι, w i • (A i : X → H) x‖ ^ 2 := by fun_prop
  exact closure_minimal (Set.range_subset_iff.2 hx_dense) (isClosed_le hcont_l hcont_r)
    ((TopologicalSpace.denseRange_denseSeq (ι → ℂ)) c')

/-- Global-to-local biorthogonality: if `E_D(A)` and `E_D(A')` are globally biorthogonal in
`Lp H 2 μX` with Parseval-determining and orthonormal `g` on a finite measure space, then
`{A i x}` and `{A' j x}` are biorthogonal in `H` for `μX`-a.e. `x`. -/
theorem biorthogonal_ae_of_mgSystem {X M H ι : Type*} [MeasurableSpace X] [MeasurableSpace M]
    [Countable M] [DecidableEq M] [Finite ι] [DecidableEq ι]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {μX : Measure X} [IsFiniteMeasure μX] {g : M → Lp ℂ ∞ μX}
    (hg : IsParsevalDetermining μX Measure.count g)
    (hg_orth : Orthonormal ℂ (fun s : M ↦ lpTopToTwo (g s)))
    {A A' : ι → Lp H 2 μX}
    (hbio : ∀ s s' i j, ⟪mgSystem g A (s, i), mgSystem g A' (s', j)⟫_ℂ =
      if i = j ∧ s = s' then 1 else 0) :
    ∀ᵐ x ∂μX, ∀ i j : ι, ⟪(A i : X → H) x, (A' j : X → H) x⟫_ℂ = if i = j then 1 else 0 := by
  have hae_mul : ∀ s' : M, ∀ i j : ι, ∀ᵐ x ∂μX,
      (g s' : X → ℂ) x * (⟪(A i : X → H) x, (A' j : X → H) x⟫_ℂ -
        if i = j then 1 else 0) = 0 := fun s' i j ↦ by
    let f : X → ℂ := fun x ↦
      (g s' : X → ℂ) x * (⟪(A i : X → H) x, (A' j : X → H) x⟫_ℂ - if i = j then 1 else 0)
    have hf_int : Integrable f μX := by
      have hdiff : Integrable (fun x : X ↦
          ⟪(A i : X → H) x, (A' j : X → H) x⟫_ℂ - if i = j then 1 else 0) μX :=
        (L2.integrable_inner (A i) (A' j)).sub (integrable_const _)
      simpa only [f, smul_eq_mul] using integrable_mul_lpTop hdiff (g s')
    have hzero : ∀ s : M, (∫ x : X, f x * star ((g s : X → ℂ) x) ∂μX) = 0 := fun s ↦ by
      have h1 : ⟪mgSystem g A (s, i), mgSystem g A' (s', j)⟫_ℂ =
          ∫ x : X, ((g s' : X → ℂ) x * ⟪(A i : X → H) x, (A' j : X → H) x⟫_ℂ) *
            star ((g s : X → ℂ) x) ∂μX := by
        rw [L2.inner_def]; refine integral_congr_ae ?_
        filter_upwards [mgSystem_ae g A (s, i), mgSystem_ae g A' (s', j)] with x hx1 hx2
        rw [hx1, hx2, inner_smul_left, inner_smul_right, starRingEnd_apply]; ring
      have h2 : ⟪lpTopToTwo (g s), lpTopToTwo (g s')⟫_ℂ =
          ∫ x : X, (g s' : X → ℂ) x * star ((g s : X → ℂ) x) ∂μX := by
        rw [L2.inner_def]; refine integral_congr_ae ?_
        filter_upwards [coeFn_lpTopToTwo (g s), coeFn_lpTopToTwo (g s')] with x hx1 hx2
        rw [hx1, hx2, RCLike.inner_apply, starRingEnd_apply, mul_comm]
      have hint1 : Integrable (fun x : X ↦
          ((g s' : X → ℂ) x * ⟪(A i : X → H) x, (A' j : X → H) x⟫_ℂ) *
            star ((g s : X → ℂ) x)) μX := by
        have h1' : Integrable (fun x : X ↦
            (g s' : X → ℂ) x * ⟪(A i : X → H) x, (A' j : X → H) x⟫_ℂ) μX :=
          integrable_mul_lpTop (L2.integrable_inner (𝕜 := ℂ) (A i) (A' j)) (g s')
        refine (integrable_mul_lpTop h1' (star (g s))).congr ?_
        filter_upwards [Lp.coeFn_star (g s)] with x hx
        rw [smul_eq_mul, hx, Pi.star_apply]; ring
      have hint2 : Integrable (fun x : X ↦
          (if i = j then (1 : ℂ) else 0) *
            ((g s' : X → ℂ) x * star ((g s : X → ℂ) x))) μX := by
        have h2' := integrable_mul_lpTop (integrable_const (1 : ℂ)) (g s')
        refine ((integrable_mul_lpTop h2' (star (g s))).const_mul
          (if i = j then (1 : ℂ) else 0)).congr ?_
        filter_upwards [Lp.coeFn_star (g s)] with x hx
        rw [smul_eq_mul, smul_eq_mul, hx, Pi.star_apply]; ring
      have hsub : (∫ x : X, f x * star ((g s : X → ℂ) x) ∂μX) =
          ⟪mgSystem g A (s, i), mgSystem g A' (s', j)⟫_ℂ -
            (if i = j then (1 : ℂ) else 0) * ⟪lpTopToTwo (g s), lpTopToTwo (g s')⟫_ℂ := by
        rw [h1, h2, ← integral_const_mul, ← integral_sub hint1 hint2]
        refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
        dsimp [f]; ring
      rw [hsub, hbio s s' i j, orthonormal_iff_ite.1 hg_orth s s']
      by_cases hij : i = j <;> by_cases hss : s = s' <;> simp [hij, hss]
    exact hg.ae_eq_zero_of_integral_eq_zero hf_int (Eventually.of_forall hzero)
  let Z : Set X := {x : X | ∀ s' : M, (g s' : X → ℂ) x = 0}
  have hZ_meas : MeasurableSet Z := by
    have hZ_eq : Z = ⋂ s' : M, (g s' : X → ℂ) ⁻¹' {0} := by ext x; simp [Z]
    rw [hZ_eq]
    exact MeasurableSet.iInter fun s' ↦
      (Lp.stronglyMeasurable (g s')).measurable (measurableSet_singleton 0)
  have hae_nZ : ∀ᵐ x ∂μX, ∃ s' : M, (g s' : X → ℂ) x ≠ 0 := by
    have h1_int : Integrable (Z.indicator (fun _ : X ↦ (1 : ℂ))) μX :=
      (integrable_const (1 : ℂ)).indicator hZ_meas
    have h1_zero : ∀ s : M,
        (∫ x : X, Z.indicator (fun _ : X ↦ (1 : ℂ)) x * star ((g s : X → ℂ) x) ∂μX) = 0 :=
      fun s ↦ by
        have hae0 : (fun x : X ↦
            Z.indicator (fun _ : X ↦ (1 : ℂ)) x * star ((g s : X → ℂ) x)) =ᵐ[μX]
            fun _ ↦ (0 : ℂ) :=
          Eventually.of_forall fun x ↦ by
            by_cases hx : x ∈ Z
            · have hgx := hx s; simp [hx, hgx]
            · simp [hx]
        rw [integral_congr_ae hae0, integral_zero]
    have hae_Z0 := hg.ae_eq_zero_of_integral_eq_zero h1_int (Eventually.of_forall h1_zero)
    filter_upwards [hae_Z0] with x hx
    by_contra hno
    push Not at hno
    have hxZ : x ∈ Z := hno
    simp [hxZ] at hx
  filter_upwards [ae_all_iff.2 fun s' ↦ ae_all_iff.2 fun i ↦ ae_all_iff.2 fun j ↦
    hae_mul s' i j, hae_nZ] with x hx_mul ⟨s', hs'⟩ i j
  have hzero := (mul_eq_zero.1 (hx_mul s' i j)).resolve_left hs'
  exact sub_eq_zero.1 hzero

end Localization

section LocalSetup

private lemma infCosineAngle_congr_right {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] {V W₁ W₂ : Submodule 𝕜 E} [W₁.HasOrthogonalProjection]
    [W₂.HasOrthogonalProjection] (h : W₁ = W₂) :
    V.infCosineAngle W₁ = V.infCosineAngle W₂ := by
  subst h; rfl

/-- Local forward implication: pointwise a.e. biorthogonal families `{A i x}` and `{A' j x}`
have strictly positive mutual pointwise infimum cosine angles and satisfy the pointwise
biorthogonal reproducing expansions on `rangeFunction A x` and `rangeFunction A' x` a.e. -/
theorem thm_1_4_local_forward {X H ι : Type*} [MeasurableSpace X] [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] {μX : Measure X}
    (A A' : ι → Lp H 2 μX)
    (hbio : ∀ᵐ x ∂μX, ∀ i j : ι,
      ⟪(A i : X → H) x, (A' j : X → H) x⟫_ℂ = if i = j then 1 else 0) :
    (∀ᵐ x ∂μX,
      0 < (rangeFunction A x).infCosineAngle (rangeFunction A' x) ∧
      0 < (rangeFunction A' x).infCosineAngle (rangeFunction A x)) ∧
    (∀ᵐ x ∂μX,
      (∀ u ∈ rangeFunction A x,
        u = ∑ i : ι, ⟪(A' i : X → H) x, u⟫_ℂ • (A i : X → H) x) ∧
      (∀ v ∈ rangeFunction A' x,
        v = ∑ i : ι, ⟪(A i : X → H) x, v⟫_ℂ • (A' i : X → H) x)) := by
  have hae : ∀ᵐ x ∂μX,
      (0 < (rangeFunction A x).infCosineAngle (rangeFunction A' x) ∧
       0 < (rangeFunction A' x).infCosineAngle (rangeFunction A x)) ∧
      ((∀ u ∈ rangeFunction A x,
        u = ∑ i : ι, ⟪(A' i : X → H) x, u⟫_ℂ • (A i : X → H) x) ∧
       (∀ v ∈ rangeFunction A' x,
        v = ∑ i : ι, ⟪(A i : X → H) x, v⟫_ℂ • (A' i : X → H) x)) := by
    filter_upwards [hbio] with x hx
    have : FiniteDimensional ℂ (rangeFunction A x) := by
      rw [rangeFunction_def]; exact FiniteDimensional.span_of_finite ℂ (Set.finite_range _)
    have : FiniteDimensional ℂ (rangeFunction A' x) := by
      rw [rangeFunction_def]; exact FiniteDimensional.span_of_finite ℂ (Set.finite_range _)
    have hdisj1 : Disjoint (rangeFunction A x) (rangeFunction A' x)ᗮ := by
      rw [disjoint_iff_inf_le, le_bot_iff, Submodule.eq_bot_iff]
      rintro u ⟨hu1, hu2⟩
      rw [rangeFunction_def] at hu1
      obtain ⟨c₀, hc₀⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hu1
      have hc0 : ∀ j : ι, c₀ j = 0 := fun j ↦ by
        have horth := (Submodule.mem_orthogonal _ _).1 hu2 _
          (generator_mem_rangeFunction A' x j)
        rw [← hc₀, Finsupp.sum_fintype _ (fun i a ↦ a • (A i : X → H) x)
          (fun _ ↦ zero_smul ℂ _), inner_sum] at horth
        simp_rw [inner_smul_right, ← inner_conj_symm ((A' j : X → H) x), hx] at horth
        simpa [Finset.sum_ite_eq'] using horth
      rw [← hc₀, Finsupp.sum_fintype _ (fun i a ↦ a • (A i : X → H) x) fun _ ↦ zero_smul ℂ _]
      exact Finset.sum_eq_zero fun j _ ↦ by simp [hc0 j]
    have hdisj2 : Disjoint (rangeFunction A' x) (rangeFunction A x)ᗮ := by
      rw [disjoint_iff_inf_le, le_bot_iff, Submodule.eq_bot_iff]
      rintro v ⟨hv1, hv2⟩
      rw [rangeFunction_def] at hv1
      obtain ⟨c₀, hc₀⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hv1
      have hc0 : ∀ i : ι, c₀ i = 0 := fun i ↦ by
        have horth := (Submodule.mem_orthogonal _ _).1 hv2 _
          (generator_mem_rangeFunction A x i)
        rw [← hc₀, Finsupp.sum_fintype _ (fun j a ↦ a • (A' j : X → H) x)
          (fun _ ↦ zero_smul ℂ _), inner_sum] at horth
        simpa [inner_smul_right, hx, Finset.sum_ite_eq] using horth
      rw [← hc₀, Finsupp.sum_fintype _ (fun j a ↦ a • (A' j : X → H) x) fun _ ↦ zero_smul ℂ _]
      exact Finset.sum_eq_zero fun j _ ↦ by simp [hc0 j]
    have hrep1 : ∀ u ∈ rangeFunction A x,
        u = ∑ i : ι, ⟪(A' i : X → H) x, u⟫_ℂ • (A i : X → H) x := fun u hu ↦ by
      rw [rangeFunction_def] at hu
      obtain ⟨c₀, hc₀⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hu
      rw [← hc₀, Finsupp.sum_fintype _ (fun i a ↦ a • (A i : X → H) x) fun _ ↦ zero_smul ℂ _]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [inner_sum]
      simp_rw [inner_smul_right, ← inner_conj_symm ((A' j : X → H) x), hx]
      simp [Finset.sum_ite_eq']
    have hrep2 : ∀ v ∈ rangeFunction A' x,
        v = ∑ i : ι, ⟪(A i : X → H) x, v⟫_ℂ • (A' i : X → H) x := fun v hv ↦ by
      rw [rangeFunction_def] at hv
      obtain ⟨c₀, hc₀⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hv
      rw [← hc₀, Finsupp.sum_fintype _ (fun i a ↦ a • (A' i : X → H) x) fun _ ↦ zero_smul ℂ _]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [inner_sum]
      simp [inner_smul_right, hx, Finset.sum_ite_eq]
    exact ⟨⟨(Submodule.infCosineAngle_pos_iff_disjoint_orthogonal _ _).2 hdisj1,
        (Submodule.infCosineAngle_pos_iff_disjoint_orthogonal _ _).2 hdisj2⟩, hrep1, hrep2⟩
  exact ⟨hae.mono fun _ h ↦ h.1, hae.mono fun _ h ↦ h.2⟩

/-- Concrete harmonic-analysis counterexample showing that the unrestricted pointwise local
converse fails: on `(XDual, μDual)` with `g γ = dualEvalLp γ`, there exist
`A, B : Fin 1 → Lp HCoset 2 μDual` (`A = A_e₀` and `B = B_rot dFun`) satisfying all standing
global and local hypotheses of Theorem 1.4 (`\label{Result-II}`) and pointwise a.e. positive
infimum cosine angles, yet no `A'` in `mgSpace g B` can satisfy pointwise a.e. biorthogonality
with `A`. -/
theorem thm_1_4_local_converse_counterexample :
    (IsFiniteMeasure μDual ∧ Countable Γℤ ∧ DiscreteTopology Γℤ ∧
      MeasurableSingletonClass Γℤ ∧ TopologicalSpace.SeparableSpace HCoset ∧
      TopologicalSpace.SeparableSpace (Lp ℂ 2 μDual)) ∧
    ∃ (g : Γℤ → Lp ℂ ∞ μDual) (A B : Fin 1 → Lp HCoset 2 μDual),
      g = (fun γ ↦ PontryaginDual.dualEvalLp γ) ∧
      IsParsevalDetermining μDual (Measure.count : Measure Γℤ) g ∧
      Orthonormal ℂ (fun γ : Γℤ ↦ lpTopToTwo (g γ)) ∧
      (Submodule.span ℂ (Set.range fun γ : Γℤ ↦ lpTopToTwo (g γ))).topologicalClosure = ⊤ ∧
      IsMultiplicationInvariant (Set.range g) (mgSpace g A) ∧
      IsMultiplicationInvariant (Set.range g) (mgSpace g B) ∧
      InnerProductSpace.IsRieszBasis ℂ
        (fun p : Γℤ × Fin 1 ↦ (⟨mgSystem g A p, mgSystem_mem_mgSpace g A p⟩ : mgSpace g A)) 1 1 ∧
      (∀ᵐ α ∂μDual,
        0 < (rangeFunction A α).infCosineAngle (rangeFunction B α) ∧
        0 < (rangeFunction B α).infCosineAngle (rangeFunction A α)) ∧
      ¬ ∃ A' : Fin 1 → Lp HCoset 2 μDual,
        (∀ i : Fin 1, A' i ∈ mgSpace g B) ∧
        (∀ᵐ α ∂μDual, ∀ i j : Fin 1,
          ⟪(A i : XDual → HCoset) α, (A' j : XDual → HCoset) α⟫_ℂ =
            if i = j then 1 else 0) := by
  let g : Γℤ → Lp ℂ ∞ μDual := fun γ ↦ PontryaginDual.dualEvalLp γ
  let B : Fin 1 → Lp HCoset 2 μDual :=
    B_rot dFun measurable_dFun.aestronglyMeasurable fun α ↦ ⟨dFun_nonneg α, dFun_le_one α⟩
  have horth : Orthonormal ℂ (fun γ : Γℤ ↦ lpTopToTwo (g γ)) := by
    have heq : (fun γ : Γℤ ↦ lpTopToTwo (g γ)) = PontryaginDual.dualEvalHilbertBasis Γℤ := by
      ext1 γ
      exact Lp.ext_iff.mpr <|
        (coeFn_lpTopToTwo (g γ)).trans
          (PontryaginDual.coeFn_dualEvalHilbertBasis_ae_eq_dualEvalLp γ).symm
    rw [heq]
    exact (PontryaginDual.dualEvalHilbertBasis Γℤ).orthonormal
  have hae_pos : ∀ᵐ α ∂μDual,
      0 < (rangeFunction A_e₀ α).infCosineAngle (rangeFunction B α) ∧
      0 < (rangeFunction B α).infCosineAngle (rangeFunction A_e₀ α) := by
    filter_upwards [ae_dFun_pos,
      infCosineAngle_rangeFunction_A_e₀_B_rot_ae dFun measurable_dFun.aestronglyMeasurable
        fun α ↦ ⟨dFun_nonneg α, dFun_le_one α⟩,
      infCosineAngle_rangeFunction_B_rot_A_e₀_ae dFun measurable_dFun.aestronglyMeasurable
        fun α ↦ ⟨dFun_nonneg α, dFun_le_one α⟩] with α hα h1 h2
    rw [h1, h2]; exact ⟨hα, hα⟩
  refine ⟨⟨inferInstance, inferInstance, inferInstance, inferInstance,
      separableSpace_HCoset, separableSpace_lp_μDual⟩,
    g, A_e₀, B, rfl, isParsevalDetermining_XDual, horth,
    dense_span_lpTopToTwo_of_isParsevalDetermining isParsevalDetermining_XDual,
    isMultiplicationInvariant_mgSpace isParsevalDetermining_XDual A_e₀ (Set.range g),
    isMultiplicationInvariant_mgSpace isParsevalDetermining_XDual B (Set.range g),
    isRieszBasis_mgSpace_A_e₀, hae_pos, ?_⟩
  rintro ⟨A', hA'W, hbio⟩
  have hfmem : ∀ᵐ α ∂μDual, (A' 0 : XDual → HCoset) α ∈ rangeFunction B α :=
    (mem_mgSpace_iff_ae isParsevalDetermining_XDual B (A' 0)).1 (hA'W 0)
  have hbio0 : ∀ᵐ α ∂μDual, ⟪(A_e₀ 0 : XDual → HCoset) α, (A' 0 : XDual → HCoset) α⟫_ℂ = 1 := by
    filter_upwards [hbio] with α hα
    simpa using hα 0 0
  exact not_exists_local_biorthogonal_dFun A' hfmem hbio0

/-- Direct negation of the unrestricted pointwise local converse in Theorem 1.4(ii) under all
standing global and local hypotheses on `(XDual, μDual)`. -/
theorem not_thm_1_4_local_converse :
    ¬ ∀ (g : Γℤ → Lp ℂ ∞ μDual) (A B : Fin 1 → Lp HCoset 2 μDual),
      IsFiniteMeasure μDual →
      Countable Γℤ →
      DiscreteTopology Γℤ →
      MeasurableSingletonClass Γℤ →
      TopologicalSpace.SeparableSpace HCoset →
      TopologicalSpace.SeparableSpace (Lp ℂ 2 μDual) →
      IsParsevalDetermining μDual (Measure.count : Measure Γℤ) g →
      Orthonormal ℂ (fun γ : Γℤ ↦ lpTopToTwo (g γ)) →
      (Submodule.span ℂ (Set.range fun γ : Γℤ ↦ lpTopToTwo (g γ))).topologicalClosure = ⊤ →
      IsMultiplicationInvariant (Set.range g) (mgSpace g A) →
      IsMultiplicationInvariant (Set.range g) (mgSpace g B) →
      InnerProductSpace.IsRieszBasis ℂ
        (fun p : Γℤ × Fin 1 ↦ (⟨mgSystem g A p, mgSystem_mem_mgSpace g A p⟩ : mgSpace g A)) 1 1 →
      (∀ᵐ α ∂μDual,
        0 < (rangeFunction A α).infCosineAngle (rangeFunction B α) ∧
        0 < (rangeFunction B α).infCosineAngle (rangeFunction A α)) →
      ∃ A' : Fin 1 → Lp HCoset 2 μDual,
        (∀ i : Fin 1, A' i ∈ mgSpace g B) ∧
        (∀ᵐ α ∂μDual, ∀ i j : Fin 1,
          ⟪(A i : XDual → HCoset) α, (A' j : XDual → HCoset) α⟫_ℂ =
            if i = j then 1 else 0) := by
  intro hall
  obtain ⟨⟨hfin, hcnt, hdisc, hmsing, hsepH, hsepL⟩,
    g, A, B, _, hg, horth, hdense, hmiA, hmiB, hbA, hae, hnot⟩ :=
    thm_1_4_local_converse_counterexample
  exact hnot (hall g A B hfin hcnt hdisc hmsing hsepH hsepL hg horth hdense hmiA hmiB hbA hae)

/-- Repaired local converse under a uniform lower bound on the pointwise infimum cosine angles:
if `δ ≤ R(J_A(x), J_B(x))` and `δ ≤ R(J_B(x), J_A(x))` a.e. for some `δ > 0`, then there exists
`A'` generating `W = mgSpace g B` whose fiberwise evaluations form an a.e. Riesz sequence with
uniform bounds, satisfy a.e. biorthogonality with `A`, and reproduce `J_A(x)` and `J_{A'}(x)`
a.e. -/
theorem thm_1_4_local_converse_uniform {X M H ι κ : Type*} [MeasurableSpace X]
    [MeasurableSpace M] [MeasurableSingletonClass M] [Countable M] [Fintype ι] [DecidableEq ι]
    [Finite κ] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {μX : Measure X} [IsFiniteMeasure μX] {g : M → Lp ℂ ∞ μX}
    (hg : IsParsevalDetermining μX Measure.count g)
    (hg_orth : Orthonormal ℂ (fun s : M ↦ lpTopToTwo (g s)))
    {V W : Submodule ℂ (Lp H 2 μX)}
    (hV_mi : IsMultiplicationInvariant (Set.range g) V)
    {B : κ → Lp H 2 μX} (hW : W = mgSpace g B)
    {A : ι → Lp H 2 μX} {A₀ B₀ : ℝ}
    (hAV : ∀ p : M × ι, mgSystem g A p ∈ V)
    (hbA : InnerProductSpace.IsRieszBasis ℂ (fun p : M × ι ↦ (⟨mgSystem g A p, hAV p⟩ : V))
      A₀ B₀)
    (h_unif : ∃ δ > 0, ∀ᵐ x ∂μX,
      δ ≤ (rangeFunction A x).infCosineAngle (rangeFunction B x) ∧
      δ ≤ (rangeFunction B x).infCosineAngle (rangeFunction A x)) :
    ∃ A' : ι → Lp H 2 μX,
      (∀ i : ι, A' i ∈ W) ∧
      mgSpace g A' = W ∧
      (∀ᵐ x ∂μX, rangeFunction A' x = rangeFunction B x) ∧
      (∃ A₀' B₀' : ℝ, ∀ᵐ x ∂μX,
        InnerProductSpace.IsRieszSequence ℂ (fun i : ι ↦ (A' i : X → H) x) A₀' B₀') ∧
      (∀ᵐ x ∂μX, ∀ i j : ι,
        ⟪(A i : X → H) x, (A' j : X → H) x⟫_ℂ = if i = j then 1 else 0) ∧
      (∀ᵐ x ∂μX,
        (∀ u ∈ rangeFunction A x,
          u = ∑ i : ι, ⟪(A' i : X → H) x, u⟫_ℂ • (A i : X → H) x) ∧
        (∀ v ∈ rangeFunction A' x,
          v = ∑ i : ι, ⟪(A i : X → H) x, v⟫_ℂ • (A' i : X → H) x)) := by
  classical
  have : CompleteSpace V := hV_mi.isClosed.completeSpace_coe
  have : CompleteSpace W := hW ▸ (isClosed_mgSpace g B).completeSpace_coe
  have hV_eq : V = mgSpace g A := eq_mgSpace_of_isRieszBasis hV_mi.isClosed hAV hbA
  have hW_mi : IsMultiplicationInvariant (Set.range g) W :=
    hW ▸ isMultiplicationInvariant_mgSpace hg B (Set.range g)
  obtain ⟨δ, hδ, hae_unif⟩ := h_unif
  have hVW : 0 < V.infCosineAngle W := by
    rw [hV_eq, infCosineAngle_congr_right hW]
    exact (infCosineAngle_mgSpace_pos_iff hg A B).2 ⟨δ, hδ, hae_unif.mono fun _ h ↦ h.1⟩
  have hWV : 0 < W.infCosineAngle V := by
    rw [hW, infCosineAngle_congr_right hV_eq]
    exact (infCosineAngle_mgSpace_pos_iff hg B A).2 ⟨δ, hδ, hae_unif.mono fun _ h ↦ h.2⟩
  obtain ⟨A', A₀', B₀', hA'W, hbA', hbio, _, _⟩ :=
    (thm_1_4_global hg hW_mi hAV hbA).2 ⟨hVW, hWV⟩
  have hW_eq : mgSpace g A' = W := (eq_mgSpace_of_isRieszBasis hW_mi.isClosed hA'W hbA').symm
  have hA'_mem : ∀ i : ι, A' i ∈ W := fun i ↦ hW_eq ▸ generator_mem_mgSpace hg A' i
  have hae_range : ∀ᵐ x ∂μX, rangeFunction A' x = rangeFunction B x := by
    have hAB : ∀ᵐ x ∂μX, ∀ i : ι, (A' i : X → H) x ∈ rangeFunction B x :=
      ae_all_iff.2 fun i ↦ (mem_mgSpace_iff_ae hg B (A' i)).1 (hW ▸ hA'_mem i)
    have hBA : ∀ᵐ x ∂μX, ∀ k : κ, (B k : X → H) x ∈ rangeFunction A' x :=
      ae_all_iff.2 fun k ↦ (mem_mgSpace_iff_ae hg A' (B k)).1
        (hW_eq.symm ▸ hW ▸ generator_mem_mgSpace hg B k)
    filter_upwards [hAB, hBA] with x h1 h2
    refine le_antisymm ?_ ?_
    · rw [rangeFunction_def, Submodule.span_le]; rintro _ ⟨i, rfl⟩; exact h1 i
    · rw [rangeFunction_def, Submodule.span_le]; rintro _ ⟨k, rfl⟩; exact h2 k
  have hrA' : InnerProductSpace.IsRieszSequence ℂ (mgSystem g A') A₀' B₀' := by
    obtain ⟨hr, _⟩ := InnerProductSpace.isRieszBasis_iff.1 hbA'
    obtain ⟨hA₀', hAB₀', hc⟩ := InnerProductSpace.isRieszSequence_iff.1 hr
    refine InnerProductSpace.isRieszSequence_iff.2 ⟨hA₀', hAB₀', fun c ↦ ?_⟩
    have hcoe : ((∑ p ∈ c.support, c p • (⟨mgSystem g A' p, hA'W p⟩ : W) : W) : Lp H 2 μX) =
        ∑ p ∈ c.support, c p • mgSystem g A' p := by
      rw [← Submodule.coe_subtype, map_sum]; rfl
    have hnorm : ‖∑ p ∈ c.support, c p • (⟨mgSystem g A' p, hA'W p⟩ : W)‖ =
        ‖∑ p ∈ c.support, c p • mgSystem g A' p‖ := by
      rw [← Submodule.norm_coe, hcoe]
    simpa only [hnorm] using hc c
  have hae_riesz := isRieszSequence_ae_of_isRieszSequence_mgSystem hg hg_orth hrA'
  have hae_bio := biorthogonal_ae_of_mgSystem hg hg_orth hbio
  have hae_rep := (thm_1_4_local_forward A A' hae_bio).2
  exact ⟨A', hA'_mem, hW_eq, hae_range, ⟨A₀', B₀', hae_riesz⟩, hae_bio, hae_rep⟩

end LocalSetup

end Papers.arxiv_2301_07448
