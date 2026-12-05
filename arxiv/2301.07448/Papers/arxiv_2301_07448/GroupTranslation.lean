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

public import PaperLib.Analysis.HarmonicAnalysis.GroupZakTransform
public import Papers.arxiv_2301_07448.Defs

/-!
# Native Translation-Invariant Subspaces and Translation-Generated Systems

Formalization of the native `Γ`-translation-invariant (`Γ`-TI) subspace setup, `Γ`-translation-
generated (`Γ`-TG) systems `ℰ^Γ(𝒜)` and spaces `𝒮^Γ(𝒜)`, alternate and oblique TG-duals, and
their unconditional weak and strong reproducing formulas from Section 4 (`\label{Application}`,
lines 913–965 of `main.tex`) of S. Sarkar and N. K. Shukla, *A
characterization of MG Dual frames using infimum cosine angle* (`arXiv:2301.07448v1`).

## Main declarations

* `Papers.«arxiv-2301.07448».countable_discrete_subgroup`,
  `Papers.«arxiv-2301.07448».discreteMeasurableSpace_discrete_subgroup`,
  `Papers.«arxiv-2301.07448».hasSum_iterated_of_prod`: discrete subgroup and product-sum helpers.
* `Papers.«arxiv-2301.07448».IsTranslationInvariant`, `Papers.«arxiv-2301.07448».tgSystem`,
  `Papers.«arxiv-2301.07448».tgSpace`, `Papers.«arxiv-2301.07448».isTranslationInvariant_tgSpace`:
  native `Γ`-translation-invariant subspaces and `Γ`-translation-generated (`Γ`-TG) systems.
* `Papers.«arxiv-2301.07448».IsAlternateTGDual`, `Papers.«arxiv-2301.07448».IsObliqueTGDual`,
  `Papers.«arxiv-2301.07448».ObliqueTGDualExists`,
  `Papers.«arxiv-2301.07448».IsAlternateTGDual.inner_reproducing`,
  `Papers.«arxiv-2301.07448».IsAlternateTGDual.hasSum_reproducing`,
  `Papers.«arxiv-2301.07448».IsAlternateTGDual.hasSum_iterated_reproducing`: alternate and oblique
  TG-duals and their reproducing expansions.

## Source correspondence & formalization notes

`main.tex` (`arXiv:2301.07448v1`), Section 4 (`\label{Application}`),
lines 913–965. Verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
Formalization notes: None in these native definitions and reproducing properties.
-/

public section
noncomputable section
namespace Papers.arxiv_2301_07448

open Filter MeasureTheory Set Topology
open scoped ENNReal InnerProductSpace NNReal lp

section GroupHelpers

/-- Any discrete subgroup of a second-countable topological group is countable. -/
theorem countable_discrete_subgroup {G : Type*} [Group G] [TopologicalSpace G]
    [SecondCountableTopology G] (Γ : Subgroup G) [DiscreteTopology Γ] :
    Countable Γ := by
  obtain ⟨s, hsc, hsd⟩ := TopologicalSpace.exists_countable_dense Γ
  have hsu : s = univ := by
    rw [← (isClosed_discrete s).closure_eq, hsd.closure_eq]
  rw [hsu] at hsc
  exact countable_univ_iff.mp hsc

/-- Any discrete subgroup of a second-countable Borel topological group has discrete measurable
structure. -/
theorem discreteMeasurableSpace_discrete_subgroup {G : Type*} [Group G]
    [TopologicalSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (Γ : Subgroup G) [DiscreteTopology Γ] :
    DiscreteMeasurableSpace Γ := by
  have _ : Countable Γ := countable_discrete_subgroup Γ
  have _ : BorelSpace Γ := Subtype.borelSpace _
  infer_instance

private lemma sum_prod_count_fintype_eq {M ι E : Type*} [Fintype ι] [AddCommGroup E]
    [UniformSpace E] [IsUniformAddGroup E] [CompleteSpace E] [T0Space E]
    {f : M × ι → E} (hf : Summable f) :
    (∑' p : M × ι, f p) = ∑ i : ι, ∑' s : M, f (s, i) := by
  have hf' : Summable (fun p : ι × M ↦ f (p.2, p.1)) :=
    (Equiv.prodComm ι M).summable_iff.2 hf
  rw [← (Equiv.prodComm ι M).tsum_eq f,
    show (fun c : ι × M ↦ f ((Equiv.prodComm ι M) c)) = fun p ↦ f (p.2, p.1) from rfl,
    hf'.tsum_prod, tsum_fintype]

/-- Passing from an unconditional product `HasSum` over `M × ι` to an iterated `HasSum` over
`M` with finite inner sum over `ι`. -/
theorem hasSum_iterated_of_prod {M ι E : Type*} [Fintype ι] [AddCommGroup E]
    [UniformSpace E] [IsUniformAddGroup E] [CompleteSpace E] [T0Space E]
    {g : M × ι → E} {a : E} (hg : HasSum g a) :
    HasSum (fun s : M ↦ ∑ i : ι, g (s, i)) a := by
  have hsum : Summable g := hg.summable
  have hsum_i : ∀ i : ι, Summable (fun s : M ↦ g (s, i)) := fun i ↦
    hsum.comp_injective fun _ _ h ↦ (Prod.ext_iff.1 h).1
  have hiter : HasSum (fun s : M ↦ ∑ i : ι, g (s, i)) (∑ i : ι, ∑' s : M, g (s, i)) :=
    hasSum_sum fun i _ ↦ (hsum_i i).hasSum
  rwa [← sum_prod_count_fintype_eq hsum, hg.tsum_eq] at hiter

private lemma isBesselFamily_of_isContinuousBessel_prod {Γ ι K : Type*} [MeasurableSpace Γ]
    [MeasurableSingletonClass Γ] [Countable Γ] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    [Finite ι] [NormedAddCommGroup K] [InnerProductSpace ℂ K] {v : Γ × ι → K} {B : ℝ}
    (hv : IsContinuousBessel ((Measure.count : Measure Γ).prod Measure.count) v B) :
    InnerProductSpace.IsBesselFamily ℂ v B := by
  classical
  let _ := Fintype.ofFinite ι
  rw [InnerProductSpace.isBesselFamily_iff]
  refine ⟨hv.nonneg, fun x ↦ ?_⟩
  have hfin : ∀ s : Finset (Γ × ι), ∑ p ∈ s, ‖⟪v p, x⟫_ℂ‖ ^ 2 ≤ B * ‖x‖ ^ 2 := fun s ↦ by
    have hsub : s ⊆ s.image Prod.fst ×ˢ Finset.univ := fun p hp ↦
      Finset.mem_product.2 ⟨Finset.mem_image_of_mem Prod.fst hp, Finset.mem_univ p.2⟩
    have hle1 : ∑ p ∈ s, ‖⟪v p, x⟫_ℂ‖ ^ 2 ≤
        ∑ i : ι, ∑ γ ∈ s.image Prod.fst, ‖⟪v (γ, i), x⟫_ℂ‖ ^ 2 := by
      calc ∑ p ∈ s, ‖⟪v p, x⟫_ℂ‖ ^ 2
          ≤ ∑ p ∈ s.image Prod.fst ×ˢ Finset.univ, ‖⟪v p, x⟫_ℂ‖ ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ sq_nonneg _
        _ = ∑ i : ι, ∑ γ ∈ s.image Prod.fst, ‖⟪v (γ, i), x⟫_ℂ‖ ^ 2 :=
            Finset.sum_product_right (s.image Prod.fst) Finset.univ (fun p ↦ ‖⟪v p, x⟫_ℂ‖ ^ 2)
    have henn : ENNReal.ofReal (∑ i : ι, ∑ γ ∈ s.image Prod.fst, ‖⟪v (γ, i), x⟫_ℂ‖ ^ 2) ≤
        ENNReal.ofReal (B * ‖x‖ ^ 2) := by
      rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _]
      calc ∑ i : ι, ENNReal.ofReal (∑ γ ∈ s.image Prod.fst, ‖⟪v (γ, i), x⟫_ℂ‖ ^ 2)
          ≤ ∑ i : ι, ∑' γ : Γ, ‖⟪v (γ, i), x⟫_ℂ‖ₑ ^ 2 := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ sq_nonneg _]
            refine (Summable.sum_le_tsum (s.image Prod.fst) (fun _ _ ↦ zero_le)
              CompleteLattice.summable).trans_eq ?_
            refine tsum_congr fun γ ↦ ?_
            rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
        _ = ∫⁻ p : Γ × ι, ‖⟪v p, x⟫_ℂ‖ₑ ^ 2 ∂
              ((Measure.count : Measure Γ).prod Measure.count) := by
            rw [lintegral_prod_count fun _ ↦ (measurable_of_countable _).aemeasurable]
            simp_rw [lintegral_count]
        _ ≤ ENNReal.ofReal B * ‖x‖ₑ ^ 2 := hv.lintegral_le x
        _ = ENNReal.ofReal (B * ‖x‖ ^ 2) := by
            rw [ENNReal.ofReal_mul hv.nonneg, ENNReal.ofReal_pow (norm_nonneg x), ofReal_norm]
    exact hle1.trans ((ENNReal.ofReal_le_ofReal_iff (mul_nonneg hv.nonneg (sq_nonneg ‖x‖))).1 henn)
  exact ⟨summable_of_sum_le (fun _ ↦ sq_nonneg _) hfin,
    Real.tsum_le_of_sum_le (fun _ ↦ sq_nonneg _) hfin⟩

end GroupHelpers

section NativeTGSystems

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G]

/-- Closedness and invariance under left translations `L_γ` (`γ ∈ Γ`) in `Lp ℂ 2 μG`. -/
def IsTranslationInvariant (Γ : Subgroup G) (μG : Measure G) [μG.IsMulLeftInvariant]
    (V : Submodule ℂ (Lp ℂ 2 μG)) : Prop :=
  IsClosed (V : Set (Lp ℂ 2 μG)) ∧ ∀ γ : Γ, ∀ f ∈ V, leftTranslateLp μG (γ : G) f ∈ V

/-- Definitional characterization of `IsTranslationInvariant`. -/
theorem isTranslationInvariant_def (Γ : Subgroup G) (μG : Measure G) [μG.IsMulLeftInvariant]
    (V : Submodule ℂ (Lp ℂ 2 μG)) :
    IsTranslationInvariant Γ μG V = (IsClosed (V : Set (Lp ℂ 2 μG)) ∧
      ∀ γ : Γ, ∀ f ∈ V, leftTranslateLp μG (γ : G) f ∈ V) := by rfl

/-- Characterization of `IsTranslationInvariant`. -/
@[simp, grind =]
theorem isTranslationInvariant_iff {Γ : Subgroup G} {μG : Measure G} [μG.IsMulLeftInvariant]
    {V : Submodule ℂ (Lp ℂ 2 μG)} :
    IsTranslationInvariant Γ μG V ↔ IsClosed (V : Set (Lp ℂ 2 μG)) ∧
      ∀ γ : Γ, ∀ f ∈ V, leftTranslateLp μG (γ : G) f ∈ V := by rfl

/-- A `Γ`-translation-invariant subspace is closed in `Lp ℂ 2 μG`. -/
theorem IsTranslationInvariant.isClosed {Γ : Subgroup G} {μG : Measure G}
    [μG.IsMulLeftInvariant] {V : Submodule ℂ (Lp ℂ 2 μG)}
    (hV : IsTranslationInvariant Γ μG V) :
    IsClosed (V : Set (Lp ℂ 2 μG)) := hV.1

/-- A `Γ`-translation-invariant subspace is closed under `leftTranslateLp μG γ` for `γ : Γ`. -/
theorem IsTranslationInvariant.translate_mem {Γ : Subgroup G} {μG : Measure G}
    [μG.IsMulLeftInvariant] {V : Submodule ℂ (Lp ℂ 2 μG)}
    (hV : IsTranslationInvariant Γ μG V) (γ : Γ) {f : Lp ℂ 2 μG} (hf : f ∈ V) :
    leftTranslateLp μG (γ : G) f ∈ V := hV.2 γ f hf

/-- Translation-generated (`Γ`-TG) system `(γ, i) ↦ L_γ (A i)` in `Lp ℂ 2 μG`. -/
def tgSystem {ι : Type*} (Γ : Subgroup G) (μG : Measure G) [μG.IsMulLeftInvariant]
    (A : ι → Lp ℂ 2 μG) : Γ × ι → Lp ℂ 2 μG :=
  fun p ↦ leftTranslateLp μG (p.1 : G) (A p.2)

/-- Definitional characterization of `tgSystem`. -/
theorem tgSystem_def {ι : Type*} (Γ : Subgroup G) (μG : Measure G) [μG.IsMulLeftInvariant]
    (A : ι → Lp ℂ 2 μG) :
    tgSystem Γ μG A = fun p ↦ leftTranslateLp μG (p.1 : G) (A p.2) := by rfl

/-- Pointwise evaluation formula for `tgSystem`. -/
@[simp, grind =]
theorem tgSystem_apply {ι : Type*} (Γ : Subgroup G) (μG : Measure G) [μG.IsMulLeftInvariant]
    (A : ι → Lp ℂ 2 μG) (p : Γ × ι) :
    tgSystem Γ μG A p = leftTranslateLp μG (p.1 : G) (A p.2) := by rfl

/-- Closed `Γ`-translation-invariant subspace
`𝒮^Γ(A) = closure (span (range (tgSystem Γ μG A)))`. -/
def tgSpace {ι : Type*} (Γ : Subgroup G) (μG : Measure G) [μG.IsMulLeftInvariant]
    (A : ι → Lp ℂ 2 μG) : Submodule ℂ (Lp ℂ 2 μG) :=
  (Submodule.span ℂ (Set.range (tgSystem Γ μG A))).topologicalClosure

/-- Definitional characterization of `tgSpace`. -/
theorem tgSpace_def {ι : Type*} (Γ : Subgroup G) (μG : Measure G) [μG.IsMulLeftInvariant]
    (A : ι → Lp ℂ 2 μG) :
    tgSpace Γ μG A = (Submodule.span ℂ (Set.range (tgSystem Γ μG A))).topologicalClosure := by
  rfl

/-- `tgSpace Γ μG A` is closed in `Lp ℂ 2 μG`. -/
theorem isClosed_tgSpace {ι : Type*} (Γ : Subgroup G) (μG : Measure G) [μG.IsMulLeftInvariant]
    (A : ι → Lp ℂ 2 μG) :
    IsClosed (tgSpace Γ μG A : Set (Lp ℂ 2 μG)) :=
  Submodule.isClosed_topologicalClosure _

instance instCompleteSpaceTgSpace {ι : Type*} (Γ : Subgroup G) (μG : Measure G)
    [μG.IsMulLeftInvariant] (A : ι → Lp ℂ 2 μG) :
    CompleteSpace (tgSpace Γ μG A) :=
  (isClosed_tgSpace Γ μG A).completeSpace_coe

/-- Every element of `tgSystem Γ μG A` belongs to `tgSpace Γ μG A`. -/
theorem tgSystem_mem_tgSpace {ι : Type*} (Γ : Subgroup G) (μG : Measure G)
    [μG.IsMulLeftInvariant] (A : ι → Lp ℂ 2 μG) (p : Γ × ι) :
    tgSystem Γ μG A p ∈ tgSpace Γ μG A :=
  Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨p, rfl⟩)

/-- Every generator `A i` belongs to `tgSpace Γ μG A`. -/
theorem generator_mem_tgSpace {ι : Type*} (Γ : Subgroup G) (μG : Measure G)
    [μG.IsMulLeftInvariant] (A : ι → Lp ℂ 2 μG) (i : ι) :
    A i ∈ tgSpace Γ μG A := by
  have h : tgSystem Γ μG A (1, i) = A i := by
    rw [tgSystem_apply, Subgroup.coe_one, leftTranslateLp_one]
  exact h ▸ tgSystem_mem_tgSpace Γ μG A (1, i)

/-- The generated subspace `tgSpace Γ μG A` is `Γ`-translation invariant. -/
theorem isTranslationInvariant_tgSpace {ι : Type*} (Γ : Subgroup G) (μG : Measure G)
    [μG.IsMulLeftInvariant] (A : ι → Lp ℂ 2 μG) :
    IsTranslationInvariant Γ μG (tgSpace Γ μG A) := by
  refine ⟨isClosed_tgSpace Γ μG A, fun γ f hf ↦ ?_⟩
  have hcont : Continuous (leftTranslateLp μG (γ : G)) :=
    (leftTranslateLp μG (γ : G)).toContinuousLinearEquiv.continuous
  have hpre : IsClosed ((leftTranslateLp μG (γ : G)) ⁻¹' (tgSpace Γ μG A : Set (Lp ℂ 2 μG))) :=
    (isClosed_tgSpace Γ μG A).preimage hcont
  have hsub : (Submodule.span ℂ (Set.range (tgSystem Γ μG A)) : Set (Lp ℂ 2 μG)) ⊆
      (leftTranslateLp μG (γ : G)) ⁻¹' (tgSpace Γ μG A : Set (Lp ℂ 2 μG)) := by
    intro g hg
    induction hg using Submodule.span_induction with
    | mem _ hp =>
      obtain ⟨⟨ξ, i⟩, rfl⟩ := hp
      change leftTranslateLp μG (γ : G) (tgSystem Γ μG A (ξ, i)) ∈ tgSpace Γ μG A
      rw [tgSystem_apply, ← leftTranslateLp_mul, ← Subgroup.coe_mul]
      exact tgSystem_mem_tgSpace Γ μG A (γ * ξ, i)
    | zero => simp
    | add _ _ _ _ ha hb =>
      change leftTranslateLp μG (γ : G) (_ + _) ∈ tgSpace Γ μG A
      rw [map_add]
      exact Submodule.add_mem _ ha hb
    | smul c _ _ ha =>
      change leftTranslateLp μG (γ : G) (c • _) ∈ tgSpace Γ μG A
      rw [map_smul]
      exact Submodule.smul_mem _ c ha
  exact closure_minimal hsub hpre hf

/-- Alternate TG-dual predicate: `tgSystem Γ μG A` is a continuous frame for `tgSpace Γ μG A`
and `tgSystem Γ μG A'` is a continuous Bessel family reproducing every `f ∈ tgSpace Γ μG A`. -/
def IsAlternateTGDual {ι : Type*} [MeasurableSpace ι] (Γ : Subgroup G) (μG : Measure G)
    [μG.IsMulLeftInvariant] (A A' : ι → Lp ℂ 2 μG) : Prop :=
  ∃ (A₀ B B' : ℝ)
    (hA : IsContinuousFrame ((Measure.count : Measure Γ).prod Measure.count)
      (tgSystem Γ μG A) (tgSpace Γ μG A) A₀ B)
    (hA' : IsContinuousBessel ((Measure.count : Measure Γ).prod Measure.count)
      (tgSystem Γ μG A') B'),
    ∀ f ∈ tgSpace Γ μG A, hA.isContinuousBessel.synthesisCLM (hA'.analysisCLM f) = f

/-- Definitional characterization of `IsAlternateTGDual`. -/
theorem isAlternateTGDual_def {ι : Type*} [MeasurableSpace ι] (Γ : Subgroup G) (μG : Measure G)
    [μG.IsMulLeftInvariant] (A A' : ι → Lp ℂ 2 μG) :
    IsAlternateTGDual Γ μG A A' = (∃ (A₀ B B' : ℝ)
      (hA : IsContinuousFrame ((Measure.count : Measure Γ).prod Measure.count)
        (tgSystem Γ μG A) (tgSpace Γ μG A) A₀ B)
      (hA' : IsContinuousBessel ((Measure.count : Measure Γ).prod Measure.count)
        (tgSystem Γ μG A') B'),
      ∀ f ∈ tgSpace Γ μG A, hA.isContinuousBessel.synthesisCLM (hA'.analysisCLM f) = f) := by rfl

/-- Characterization of `IsAlternateTGDual`. -/
@[simp, grind =]
theorem isAlternateTGDual_iff {ι : Type*} [MeasurableSpace ι] {Γ : Subgroup G} {μG : Measure G}
    [μG.IsMulLeftInvariant] {A A' : ι → Lp ℂ 2 μG} :
    IsAlternateTGDual Γ μG A A' ↔ ∃ (A₀ B B' : ℝ)
      (hA : IsContinuousFrame ((Measure.count : Measure Γ).prod Measure.count)
        (tgSystem Γ μG A) (tgSpace Γ μG A) A₀ B)
      (hA' : IsContinuousBessel ((Measure.count : Measure Γ).prod Measure.count)
        (tgSystem Γ μG A') B'),
      ∀ f ∈ tgSpace Γ μG A, hA.isContinuousBessel.synthesisCLM (hA'.analysisCLM f) = f := by rfl

/-- Weak inner-product reproducing formula for an alternate TG-dual pair. -/
theorem IsAlternateTGDual.inner_reproducing {ι : Type*} [MeasurableSpace ι]
    [MeasurableSingletonClass ι] [Fintype ι] {Γ : Subgroup G} [MeasurableSingletonClass Γ]
    [Countable Γ] {μG : Measure G} [μG.IsMulLeftInvariant] {A A' : ι → Lp ℂ 2 μG}
    (h : IsAlternateTGDual Γ μG A A') {f : Lp ℂ 2 μG} (hf : f ∈ tgSpace Γ μG A)
    (ψ : Lp ℂ 2 μG) :
    ⟪f, ψ⟫_ℂ = ∑ i : ι, ∫ γ : Γ,
      ⟪f, tgSystem Γ μG A' (γ, i)⟫_ℂ * ⟪tgSystem Γ μG A (γ, i), ψ⟫_ℂ ∂Measure.count := by
  obtain ⟨_, _, _, hA, hA', hrep⟩ := isAlternateTGDual_iff.1 h
  have hinner : ⟪f, ψ⟫_ℂ =
      ∫ p : Γ × ι, ⟪f, tgSystem Γ μG A' p⟫_ℂ * ⟪tgSystem Γ μG A p, ψ⟫_ℂ
        ∂((Measure.count : Measure Γ).prod Measure.count) := by
    calc ⟪f, ψ⟫_ℂ
        = ⟪hA.isContinuousBessel.synthesisCLM (hA'.analysisCLM f), ψ⟫_ℂ := by rw [hrep f hf]
      _ = ∫ p : Γ × ι, ⟪f, tgSystem Γ μG A' p⟫_ℂ * ⟪tgSystem Γ μG A p, ψ⟫_ℂ
            ∂((Measure.count : Measure Γ).prod Measure.count) :=
          inner_synthesisCLM_analysisCLM_left hA.isContinuousBessel hA' f ψ
  have hint : Integrable
      (fun p : Γ × ι ↦ ⟪f, tgSystem Γ μG A' p⟫_ℂ * ⟪tgSystem Γ μG A p, ψ⟫_ℂ)
      ((Measure.count : Measure Γ).prod Measure.count) := by
    refine (L2.integrable_inner (hA'.analysisCLM f)
      (hA.isContinuousBessel.analysisCLM ψ)).congr ?_
    filter_upwards [hA'.analysisCLM_coeFn_ae f,
      hA.isContinuousBessel.analysisCLM_coeFn_ae ψ] with p h1 h2
    rw [h1, h2, RCLike.inner_apply, inner_conj_symm, mul_comm]
  rw [hinner, integral_prod_count hint]

/-- Unconditional product-indexed `HasSum` reproducing formula for an alternate TG-dual pair. -/
theorem IsAlternateTGDual.hasSum_reproducing {ι : Type*} [MeasurableSpace ι]
    [MeasurableSingletonClass ι] [Finite ι] {Γ : Subgroup G} [MeasurableSingletonClass Γ]
    [Countable Γ] {μG : Measure G} [μG.IsMulLeftInvariant] {A A' : ι → Lp ℂ 2 μG}
    (h : IsAlternateTGDual Γ μG A A') {f : Lp ℂ 2 μG} (hf : f ∈ tgSpace Γ μG A) :
    HasSum (fun p : Γ × ι ↦ ⟪tgSystem Γ μG A' p, f⟫_ℂ • tgSystem Γ μG A p) f := by
  let _ := Fintype.ofFinite ι
  obtain ⟨_, _, _, hA, hA', hrep⟩ := isAlternateTGDual_iff.1 h
  have hv_bes := isBesselFamily_of_isContinuousBessel_prod hA.isContinuousBessel
  have hw_bes := isBesselFamily_of_isContinuousBessel_prod hA'
  have hs := hv_bes.hasSum_synthesisCLM (hw_bes.analysisCLM f)
  have heq : hv_bes.synthesisCLM (hw_bes.analysisCLM f) = f := by
    refine ext_inner_right ℂ fun ψ ↦ ?_
    rw [hv_bes.inner_synthesisCLM_left, lp.inner_eq_tsum (𝕜 := ℂ), h.inner_reproducing hf ψ]
    have hterm : ∀ p : Γ × ι,
        ⟪(hw_bes.analysisCLM f : Γ × ι → ℂ) p, (hv_bes.analysisCLM ψ : Γ × ι → ℂ) p⟫_ℂ =
          ⟪f, tgSystem Γ μG A' p⟫_ℂ * ⟪tgSystem Γ μG A p, ψ⟫_ℂ := fun p ↦ by
      simp only [InnerProductSpace.IsBesselFamily.analysisCLM_apply, RCLike.inner_apply,
        inner_conj_symm, mul_comm]
    simp_rw [hterm]
    have hsum_all : Summable (fun p : Γ × ι ↦
        ⟪f, tgSystem Γ μG A' p⟫_ℂ * ⟪tgSystem Γ μG A p, ψ⟫_ℂ) :=
      (lp.summable_inner (hw_bes.analysisCLM f) (hv_bes.analysisCLM ψ)).congr fun p ↦ hterm p
    rw [sum_prod_count_fintype_eq hsum_all]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hint_i : Integrable (fun γ : Γ ↦
        ⟪f, tgSystem Γ μG A' (γ, i)⟫_ℂ * ⟪tgSystem Γ μG A (γ, i), ψ⟫_ℂ) Measure.count := by
      have hint_prod : Integrable
          (fun p : Γ × ι ↦ ⟪f, tgSystem Γ μG A' p⟫_ℂ * ⟪tgSystem Γ μG A p, ψ⟫_ℂ)
          ((Measure.count : Measure Γ).prod Measure.count) := by
        refine (L2.integrable_inner (hA'.analysisCLM f)
          (hA.isContinuousBessel.analysisCLM ψ)).congr ?_
        filter_upwards [hA'.analysisCLM_coeFn_ae f,
          hA.isContinuousBessel.analysisCLM_coeFn_ae ψ] with p h1 h2
        rw [h1, h2, RCLike.inner_apply, inner_conj_symm, mul_comm]
      exact (integrable_prod_count_iff.1 hint_prod) i
    rw [integral_countable hint_i]
    refine tsum_congr fun γ ↦ ?_
    simp [Measure.real]
  simpa only [heq, InnerProductSpace.IsBesselFamily.analysisCLM_apply] using hs

/-- Iterated `HasSum` reproducing formula over `Γ` and `ι` for an alternate TG-dual pair. -/
theorem IsAlternateTGDual.hasSum_iterated_reproducing {ι : Type*} [MeasurableSpace ι]
    [MeasurableSingletonClass ι] [Fintype ι] {Γ : Subgroup G} [MeasurableSingletonClass Γ]
    [Countable Γ] {μG : Measure G} [μG.IsMulLeftInvariant] {A A' : ι → Lp ℂ 2 μG}
    (h : IsAlternateTGDual Γ μG A A') {f : Lp ℂ 2 μG} (hf : f ∈ tgSpace Γ μG A) :
    HasSum (fun γ : Γ ↦ ∑ i : ι, ⟪tgSystem Γ μG A' (γ, i), f⟫_ℂ • tgSystem Γ μG A (γ, i)) f :=
  hasSum_iterated_of_prod
    (g := fun p : Γ × ι ↦ ⟪tgSystem Γ μG A' p, f⟫_ℂ • tgSystem Γ μG A p)
    (h.hasSum_reproducing hf)

/-- Oblique TG-dual predicate (mutual alternate TG-duality on `tgSpace Γ μG A` and
`tgSpace Γ μG A'`). -/
def IsObliqueTGDual {ι : Type*} [MeasurableSpace ι] (Γ : Subgroup G) (μG : Measure G)
    [μG.IsMulLeftInvariant] (A A' : ι → Lp ℂ 2 μG) : Prop :=
  IsAlternateTGDual Γ μG A A' ∧ IsAlternateTGDual Γ μG A' A

/-- Definitional characterization of `IsObliqueTGDual`. -/
theorem isObliqueTGDual_def {ι : Type*} [MeasurableSpace ι] (Γ : Subgroup G) (μG : Measure G)
    [μG.IsMulLeftInvariant] (A A' : ι → Lp ℂ 2 μG) :
    IsObliqueTGDual Γ μG A A' =
      (IsAlternateTGDual Γ μG A A' ∧ IsAlternateTGDual Γ μG A' A) := by rfl

/-- Characterization of `IsObliqueTGDual`. -/
@[simp, grind =]
theorem isObliqueTGDual_iff {ι : Type*} [MeasurableSpace ι] {Γ : Subgroup G} {μG : Measure G}
    [μG.IsMulLeftInvariant] {A A' : ι → Lp ℂ 2 μG} :
    IsObliqueTGDual Γ μG A A' ↔
      IsAlternateTGDual Γ μG A A' ∧ IsAlternateTGDual Γ μG A' A := by rfl

/-- Symmetry of `IsObliqueTGDual`. -/
theorem IsObliqueTGDual.symm {ι : Type*} [MeasurableSpace ι] {Γ : Subgroup G} {μG : Measure G}
    [μG.IsMulLeftInvariant] {A A' : ι → Lp ℂ 2 μG} (h : IsObliqueTGDual Γ μG A A') :
    IsObliqueTGDual Γ μG A' A :=
  And.symm h

/-- Left-hand weak reproducing formula for an oblique TG-dual pair on `tgSpace Γ μG A`. -/
theorem IsObliqueTGDual.inner_reproducing_left {ι : Type*} [MeasurableSpace ι]
    [MeasurableSingletonClass ι] [Fintype ι] {Γ : Subgroup G} [MeasurableSingletonClass Γ]
    [Countable Γ] {μG : Measure G} [μG.IsMulLeftInvariant] {A A' : ι → Lp ℂ 2 μG}
    (h : IsObliqueTGDual Γ μG A A') {f : Lp ℂ 2 μG} (hf : f ∈ tgSpace Γ μG A)
    (ψ : Lp ℂ 2 μG) :
    ⟪f, ψ⟫_ℂ = ∑ i : ι, ∫ γ : Γ,
      ⟪f, tgSystem Γ μG A' (γ, i)⟫_ℂ * ⟪tgSystem Γ μG A (γ, i), ψ⟫_ℂ ∂Measure.count :=
  (isObliqueTGDual_iff.1 h).1.inner_reproducing hf ψ

/-- Right-hand weak reproducing formula for an oblique TG-dual pair on `tgSpace Γ μG A'`. -/
theorem IsObliqueTGDual.inner_reproducing_right {ι : Type*} [MeasurableSpace ι]
    [MeasurableSingletonClass ι] [Fintype ι] {Γ : Subgroup G} [MeasurableSingletonClass Γ]
    [Countable Γ] {μG : Measure G} [μG.IsMulLeftInvariant] {A A' : ι → Lp ℂ 2 μG}
    (h : IsObliqueTGDual Γ μG A A') {h₀ : Lp ℂ 2 μG} (hh₀ : h₀ ∈ tgSpace Γ μG A')
    (ψ : Lp ℂ 2 μG) :
    ⟪h₀, ψ⟫_ℂ = ∑ i : ι, ∫ γ : Γ,
      ⟪h₀, tgSystem Γ μG A (γ, i)⟫_ℂ * ⟪tgSystem Γ μG A' (γ, i), ψ⟫_ℂ ∂Measure.count :=
  (isObliqueTGDual_iff.1 h).2.inner_reproducing hh₀ ψ

/-- Existence of an oblique TG-dual pair `A', B' : Fin r → Lp ℂ 2 μG` generating `tgSpace Γ μG A`
and `tgSpace Γ μG B`. -/
def ObliqueTGDualExists {ι κ : Type*} (Γ : Subgroup G) (μG : Measure G) [μG.IsMulLeftInvariant]
    (A : ι → Lp ℂ 2 μG) (B : κ → Lp ℂ 2 μG) : Prop :=
  ∃ (r : ℕ) (A' B' : Fin r → Lp ℂ 2 μG),
    IsObliqueTGDual Γ μG A' B' ∧ tgSpace Γ μG A' = tgSpace Γ μG A ∧
      tgSpace Γ μG B' = tgSpace Γ μG B

/-- Definitional characterization of `ObliqueTGDualExists`. -/
theorem obliqueTGDualExists_def {ι κ : Type*} (Γ : Subgroup G) (μG : Measure G)
    [μG.IsMulLeftInvariant] (A : ι → Lp ℂ 2 μG) (B : κ → Lp ℂ 2 μG) :
    ObliqueTGDualExists Γ μG A B = (∃ (r : ℕ) (A' B' : Fin r → Lp ℂ 2 μG),
      IsObliqueTGDual Γ μG A' B' ∧ tgSpace Γ μG A' = tgSpace Γ μG A ∧
        tgSpace Γ μG B' = tgSpace Γ μG B) := by rfl

/-- Characterization of `ObliqueTGDualExists`. -/
@[grind =]
theorem obliqueTGDualExists_iff {ι κ : Type*} {Γ : Subgroup G} {μG : Measure G}
    [μG.IsMulLeftInvariant] {A : ι → Lp ℂ 2 μG} {B : κ → Lp ℂ 2 μG} :
    ObliqueTGDualExists Γ μG A B ↔ ∃ (r : ℕ) (A' B' : Fin r → Lp ℂ 2 μG),
      IsObliqueTGDual Γ μG A' B' ∧ tgSpace Γ μG A' = tgSpace Γ μG A ∧
        tgSpace Γ μG B' = tgSpace Γ μG B := by rfl

end NativeTGSystems

end Papers.arxiv_2301_07448
