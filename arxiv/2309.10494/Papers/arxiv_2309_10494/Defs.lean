module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tattwamasi Amrutam, Yair Hartman, Hanna
   Oppelmayer, "On the amenable subalgebras of group von Neumann algebras", arXiv:2309.10494v2,
   https://arxiv.org/abs/2309.10494v2, DOI: https://doi.org/10.1016/j.jfa.2024.110718. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.VonNeumannAlgebra.EffrosMarechal
public import PaperLib.Analysis.VonNeumannAlgebra.TracialCondExp
public import PaperLib.Analysis.VonNeumannAlgebra.Hypertrace
public import PaperLib.GroupTheory.Amenable.AmenableRadical
public import PaperLib.GroupTheory.Amenable.FurstenbergBoundary
public import Mathlib.Analysis.CStarAlgebra.ContinuousMap

import Mathlib.Analysis.Complex.OperatorNorm
import Mathlib.Analysis.RCLike.ContinuousMap

/-!
# Shared Definitions and Preliminaries (`arXiv:2309.10494`)

Foundational definitions, Borel and group-action plumbing, and preliminary propositions from
Sections 1–3 of Tattwamasi Amrutam, Yair Hartman, and Hanna Oppelmayer,
*"On the amenable subalgebras of group von Neumann algebras"* (`arXiv:2309.10494`,
*J. Funct. Anal.* 2025).

## Main declarations

* Borel and conjugation action plumbing on `SubVonNeumannAlgebra` and `WeakDual ℂ B(ℓ²(G))`:
  `borelSpace_subVonNeumannAlgebra`, `measurable_subtype_val_subVonNeumannAlgebra`,
  `instMulActionSubGroupVN`, `instContinuousSMulSubGroupVN`,
  `instMeasurableConstSMulSubGroupVN`, `stateConjAct`, `stateConjAct_one`, `stateConjAct_mul`,
  `continuous_stateConjAct`, `stateConjAct_mem_stateSpace`.
* Definition 1.1 (`iras`): `IsInvariantRandomSubalgebra`, `IsIRA`.
* Section 2 preliminaries: `IsAmenableSubgroupVN`, `amenableSubalgebrasL`,
  `isAmenableSubgroupVN_iff_isInjective`, `tendsto_sotStar_groupCondExp_of_tendsto`,
  `exists_extHypertrace_of_isAmenableTracial`, `exists_extHypertrace_gns_of_isAmenableTracial`,
  `exists_extHypertrace_group_of_isAmenable`, `furstenbergBoundary_universal_and_kernel`.
* Definition 3.1 (`invstate`) and minimal-space multiplication embedding:
  `mTauInvariantStates`, `IsMTauInvariantState`, `mulEmbed`, `mulEmbed_groupDelta`,
  `norm_mulEmbed_le`, `norm_mulEmbed_eq_of_isMinimal`, `injective_mulEmbed_of_isMinimal`,
  `conj_mulEmbed`, `leftRegular_conj_mulEmbed`, `restrictMulEmbedReal`,
  `continuous_restrictMulEmbedReal`, `restrictMulEmbedReal_mem_probStateSet`,
  `restrictMulEmbedReal_stateConjAct`, `restrictMulEmbedReal_mem_mTauInvariant_iff`.
-/

public section

open Filter MeasureTheory Set Topology
open scoped BoundedContinuousFunction ComplexOrder ENNReal InnerProductSpace lp

namespace Papers.arxiv_2309_10494

open VonNeumannAlgebra ContinuousMap

/-! ### Section 1: Scoped Borel and Action Plumbing -/

section ActionPlumbing

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- When `EffrosMarechal H` carries its Borel space structure (e.g. when `H` is separable),
`SubVonNeumannAlgebra M` inherits a canonical `BorelSpace` structure via `Subtype.borelSpace`. -/
theorem borelSpace_subVonNeumannAlgebra [MeasurableSpace (EffrosMarechal H)]
    [BorelSpace (EffrosMarechal H)] (M : VonNeumannAlgebra H) :
    BorelSpace (SubVonNeumannAlgebra M) :=
  inferInstance

/-- Measurability of the subtype inclusion `SubVonNeumannAlgebra M → EffrosMarechal H`. -/
theorem measurable_subtype_val_subVonNeumannAlgebra [MeasurableSpace (EffrosMarechal H)]
    (M : VonNeumannAlgebra H) :
    Measurable (Subtype.val : SubVonNeumannAlgebra M → EffrosMarechal H) :=
  measurable_subtype_coe

/-- Measurability of `N ↦ N.1.toVNA` (Equivalently, `Subtype.val` has closed range). -/
private lemma isClosed_range_subVonNeumannAlgebra (M : VonNeumannAlgebra H) :
    IsClosed (Set.range (Subtype.val : SubVonNeumannAlgebra M → EffrosMarechal H)) :=
  EffrosMarechal.isClosed_range_subVonNeumannAlgebra M

end ActionPlumbing

section GroupActionPlumbing

variable (G : Type*) [Group G]

/-- Scoped left conjugation action of `G` on `SubVonNeumannAlgebra (groupVonNeumannAlgebra G)`,
given by `g • N = λ(g) N λ(g)*`. -/
noncomputable scoped instance instMulActionSubGroupVN :
    MulAction G (SubVonNeumannAlgebra (groupVonNeumannAlgebra G)) :=
  EffrosMarechal.subGroupVonNeumannConjMulAction G

/-- Definitional formula for the `G`-action on `SubVonNeumannAlgebra (groupVonNeumannAlgebra G)`. -/
private lemma subGroupVN_smul_def (g : G) (N : SubVonNeumannAlgebra (groupVonNeumannAlgebra G)) :
    g • N = EffrosMarechal.subGroupVonNeumannConjHomeomorph G g N := by rfl

/-- Underlying von Neumann algebra of `g • N`. -/
@[simp, grind =]
theorem subGroupVN_smul_toVNA (g : G) (N : SubVonNeumannAlgebra (groupVonNeumannAlgebra G)) :
    (g • N).1.toVNA =
      N.1.toVNA.mapLinearIsometryEquiv (lpReindexEquiv (Equiv.mulLeft g⁻¹)) := by rfl

/-- Membership characterization in `(g • N).1.toVNA`. -/
theorem mem_subGroupVN_smul_iff (g : G) (N : SubVonNeumannAlgebra (groupVonNeumannAlgebra G))
    {T : lp (fun _ : G ↦ ℂ) 2 →L[ℂ] lp (fun _ : G ↦ ℂ) 2} :
    T ∈ (g • N).1.toVNA ↔
      star (leftRegularCLM G g) * T * leftRegularCLM G g ∈ N.1.toVNA := by
  rw [subGroupVN_smul_toVNA, VonNeumannAlgebra.mem_mapLinearIsometryEquiv_iff]
  have hsymm : (lpReindexEquiv (Equiv.mulLeft g⁻¹)).conjStarAlgEquiv.symm T =
      star (leftRegularCLM G g) * T * leftRegularCLM G g := by
    ext ξ t
    have hinv : (lpReindexEquiv (Equiv.mulLeft g⁻¹)).symm =
        lpReindexEquiv (Equiv.mulLeft g⁻¹).symm := by
      ext η s; rfl
    change (lpReindexEquiv (Equiv.mulLeft g⁻¹)).symm
      (T ((lpReindexEquiv (Equiv.mulLeft g⁻¹)) ξ)) t = _
    rw [hinv]
    simp only [lpReindexEquiv_apply, Equiv.mulLeft_symm_apply, inv_inv, mul_apply_eq_comp,
      star_leftRegularCLM, leftRegularCLM_apply]
    rfl
  rw [hsymm]

variable [TopologicalSpace G] [DiscreteTopology G]

/-- Joint continuity of the left conjugation action of a discrete group `G` on
`SubVonNeumannAlgebra (groupVonNeumannAlgebra G)`. -/
scoped instance instContinuousSMulSubGroupVN :
    ContinuousSMul G (SubVonNeumannAlgebra (groupVonNeumannAlgebra G)) :=
  ⟨EffrosMarechal.continuous_subGroupVonNeumannConjAction G⟩

/-- Measurable constant scalar multiplication for `G` on
`SubVonNeumannAlgebra (groupVonNeumannAlgebra G)` when `G` is countable. -/
scoped instance instMeasurableConstSMulSubGroupVN [Countable G] :
    MeasurableConstSMul G (SubVonNeumannAlgebra (groupVonNeumannAlgebra G)) := by
  have _ : TopologicalSpace.SeparableSpace (lp (fun _ : G ↦ ℂ) 2) :=
    lp.separableSpace (by norm_num)
  exact inferInstance

end GroupActionPlumbing

section StateAction

variable (G : Type*) [Group G]

/-- Left action of `G` on weak-$*$ functionals `φ : WeakDual ℂ B(ℓ²(G))` given by
`(g • φ)(T) = φ(λ(g)⁻¹ T λ(g)) = φ(λ(g)* T λ(g))`, matching `(g · φ)(x) = φ(λ(g⁻¹) x λ(g))`. -/
noncomputable def stateConjAct
    (g : G) (φ : WeakDual ℂ (lp (fun _ : G ↦ ℂ) 2 →L[ℂ] lp (fun _ : G ↦ ℂ) 2)) :
    WeakDual ℂ (lp (fun _ : G ↦ ℂ) 2 →L[ℂ] lp (fun _ : G ↦ ℂ) 2) :=
  StrongDual.toWeakDual
    ((WeakDual.toStrongDual φ).comp
      (ContinuousLinearMap.mulLeftRight ℂ
        (lp (fun _ : G ↦ ℂ) 2 →L[ℂ] lp (fun _ : G ↦ ℂ) 2)
        (star (leftRegularCLM G g)) (leftRegularCLM G g)))

/-- Definitional unfolding of `stateConjAct`. -/
theorem stateConjAct_def (g : G)
    (φ : WeakDual ℂ (lp (fun _ : G ↦ ℂ) 2 →L[ℂ] lp (fun _ : G ↦ ℂ) 2)) :
    stateConjAct G g φ = StrongDual.toWeakDual
      ((WeakDual.toStrongDual φ).comp
        (ContinuousLinearMap.mulLeftRight ℂ
          (lp (fun _ : G ↦ ℂ) 2 →L[ℂ] lp (fun _ : G ↦ ℂ) 2)
          (star (leftRegularCLM G g)) (leftRegularCLM G g))) := by rfl

/-- Evaluation formula `(stateConjAct G g φ) T = φ (λ(g)* T λ(g))`. -/
@[simp, grind =]
theorem stateConjAct_apply (g : G)
    (φ : WeakDual ℂ (lp (fun _ : G ↦ ℂ) 2 →L[ℂ] lp (fun _ : G ↦ ℂ) 2))
    (T : lp (fun _ : G ↦ ℂ) 2 →L[ℂ] lp (fun _ : G ↦ ℂ) 2) :
    stateConjAct G g φ T = φ (star (leftRegularCLM G g) * T * leftRegularCLM G g) := by rfl

/-- The identity element acts trivially under `stateConjAct`. -/
@[simp]
theorem stateConjAct_one
    (φ : WeakDual ℂ (lp (fun _ : G ↦ ℂ) 2 →L[ℂ] lp (fun _ : G ↦ ℂ) 2)) :
    stateConjAct G (1 : G) φ = φ := by
  refine DFunLike.ext _ _ fun T ↦ ?_
  simp

/-- Multiplicativity of the left action `stateConjAct`:
`stateConjAct G (g * h) φ = stateConjAct G g (stateConjAct G h φ)`. -/
theorem stateConjAct_mul (g h : G)
    (φ : WeakDual ℂ (lp (fun _ : G ↦ ℂ) 2 →L[ℂ] lp (fun _ : G ↦ ℂ) 2)) :
    stateConjAct G (g * h) φ = stateConjAct G g (stateConjAct G h φ) := by
  refine DFunLike.ext _ _ fun T ↦ ?_
  rw [stateConjAct_apply, stateConjAct_apply, stateConjAct_apply,
    star_leftRegularCLM, mul_inv_rev, leftRegularCLM_mul, leftRegularCLM_mul,
    star_leftRegularCLM, star_leftRegularCLM]
  simp only [mul_assoc]

/-- Weak-$*$ continuity of `stateConjAct G g`. -/
theorem continuous_stateConjAct (g : G) :
    Continuous (stateConjAct G g) :=
  WeakDual.continuous_of_continuous_eval fun T ↦ by
    simpa only [stateConjAct_apply] using
      WeakDual.eval_continuous (star (leftRegularCLM G g) * T * leftRegularCLM G g)

/-- `stateConjAct G g` preserves `TauCeti.stateSpace B(ℓ²(G))`. -/
theorem stateConjAct_mem_stateSpace (g : G)
    {φ : WeakDual ℂ (lp (fun _ : G ↦ ℂ) 2 →L[ℂ] lp (fun _ : G ↦ ℂ) 2)}
    (hφ : φ ∈ TauCeti.stateSpace (lp (fun _ : G ↦ ℂ) 2 →L[ℂ] lp (fun _ : G ↦ ℂ) 2)) :
    stateConjAct G g φ ∈
      TauCeti.stateSpace (lp (fun _ : G ↦ ℂ) 2 →L[ℂ] lp (fun _ : G ↦ ℂ) 2) := by
  rw [TauCeti.mem_stateSpace_iff_map_one] at hφ ⊢
  refine ⟨fun T hT ↦ ?_, ?_⟩
  · rw [stateConjAct_apply]
    apply hφ.1
    rw [show star (leftRegularCLM G g) * T * leftRegularCLM G g =
        (leftRegularCLM G g).adjoint ∘L T ∘L leftRegularCLM G g by
      rw [ContinuousLinearMap.star_eq_adjoint]; rfl,
      ContinuousLinearMap.nonneg_iff_isPositive]
    exact (ContinuousLinearMap.nonneg_iff_isPositive.mp hT).adjoint_conj (leftRegularCLM G g)
  · rw [stateConjAct_apply, mul_one,
      (Unitary.mem_iff.mp (leftRegularCLM_mem_unitary g)).1, hφ.2]

end StateAction

/-! ### Section 2: Invariant Random Subalgebras (Definition 1.1) -/

section InvariantRandomSubalgebra

/-- **Definition 1.1 (`iras`):** A Borel probability measure `μ` on `SubVonNeumannAlgebra M`
that is invariant under the `G`-action is called an **Invariant Random Subalgebra (IRA)**. -/
def IsInvariantRandomSubalgebra (G : Type*) {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (M : VonNeumannAlgebra H) [SMul G (SubVonNeumannAlgebra M)]
    [MeasurableSpace (SubVonNeumannAlgebra M)]
    (μ : Measure (SubVonNeumannAlgebra M)) : Prop :=
  IsProbabilityMeasure μ ∧ SMulInvariantMeasure G (SubVonNeumannAlgebra M) μ

/-- Short alias for `IsInvariantRandomSubalgebra`. -/
abbrev IsIRA (G : Type*) {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (M : VonNeumannAlgebra H) [SMul G (SubVonNeumannAlgebra M)]
    [MeasurableSpace (SubVonNeumannAlgebra M)]
    (μ : Measure (SubVonNeumannAlgebra M)) : Prop :=
  IsInvariantRandomSubalgebra G M μ

/-- Definitional unfolding of `IsInvariantRandomSubalgebra`. -/
theorem isInvariantRandomSubalgebra_def (G : Type*) {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (M : VonNeumannAlgebra H) [SMul G (SubVonNeumannAlgebra M)]
    [MeasurableSpace (SubVonNeumannAlgebra M)]
    (μ : Measure (SubVonNeumannAlgebra M)) :
    IsInvariantRandomSubalgebra G M μ =
      (IsProbabilityMeasure μ ∧ SMulInvariantMeasure G (SubVonNeumannAlgebra M) μ) := by rfl

/-- Characterization of `IsIRA` as a `G`-invariant probability measure on
`SubVonNeumannAlgebra M`. -/
@[simp, grind =]
theorem isIRA_iff {G : Type*} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : VonNeumannAlgebra H} [SMul G (SubVonNeumannAlgebra M)]
    [MeasurableSpace (SubVonNeumannAlgebra M)]
    {μ : Measure (SubVonNeumannAlgebra M)} :
    IsIRA G M μ ↔ IsProbabilityMeasure μ ∧ SMulInvariantMeasure G (SubVonNeumannAlgebra M) μ := by
  rfl

/-- An IRA on `SubVonNeumannAlgebra M` is a probability measure. -/
theorem IsInvariantRandomSubalgebra.isProbabilityMeasure {G : Type*} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : VonNeumannAlgebra H} [SMul G (SubVonNeumannAlgebra M)]
    [MeasurableSpace (SubVonNeumannAlgebra M)]
    {μ : Measure (SubVonNeumannAlgebra M)}
    (hμ : IsInvariantRandomSubalgebra G M μ) : IsProbabilityMeasure μ :=
  hμ.1

/-- An IRA on `SubVonNeumannAlgebra M` is `G`-invariant. -/
theorem IsInvariantRandomSubalgebra.smulInvariantMeasure {G : Type*} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : VonNeumannAlgebra H} [SMul G (SubVonNeumannAlgebra M)]
    [MeasurableSpace (SubVonNeumannAlgebra M)]
    {μ : Measure (SubVonNeumannAlgebra M)}
    (hμ : IsInvariantRandomSubalgebra G M μ) :
    SMulInvariantMeasure G (SubVonNeumannAlgebra M) μ :=
  hμ.2

end InvariantRandomSubalgebra


/-! ### Section 3: Preliminaries (Section 2 of the Paper) -/

section Section2Prelims

/-- A von Neumann subalgebra `N ∈ SubVonNeumannAlgebra (groupVonNeumannAlgebra G)` is **amenable**
(Definition 2.3) if `(N, τ_0|_N)` admits a hypertrace on `B(ℓ²(G))`. -/
def IsAmenableSubgroupVN {G : Type*} [Group G]
    (N : SubVonNeumannAlgebra (groupVonNeumannAlgebra G)) : Prop :=
  IsAmenableTracial N.1.toVNA (restrictTrace N.2 (groupTrace G))

/-- The collection `SA_am(L(G))` of all amenable von Neumann subalgebras of `L(G)`. -/
def amenableSubalgebrasL (G : Type*) [Group G] :
    Set (SubVonNeumannAlgebra (groupVonNeumannAlgebra G)) :=
  {N | IsAmenableSubgroupVN N}

/-- Definitional unfolding of `IsAmenableSubgroupVN`. -/
theorem isAmenableSubgroupVN_def {G : Type*} [Group G]
    (N : SubVonNeumannAlgebra (groupVonNeumannAlgebra G)) :
    IsAmenableSubgroupVN N =
      IsAmenableTracial N.1.toVNA (restrictTrace N.2 (groupTrace G)) := by rfl

/-- Membership characterization for `amenableSubalgebrasL G`. -/
@[simp, grind =]
theorem mem_amenableSubalgebrasL_iff {G : Type*} [Group G]
    {N : SubVonNeumannAlgebra (groupVonNeumannAlgebra G)} :
    N ∈ amenableSubalgebrasL G ↔ IsAmenableSubgroupVN N := Iff.rfl

/-- Characterization of `IsAmenableSubgroupVN` via hypertraces, extended hypertraces, and
injectivity. -/
theorem isAmenableSubgroupVN_iff_isInjective {G : Type*} [Group G]
    (N : SubVonNeumannAlgebra (groupVonNeumannAlgebra G)) :
    IsAmenableSubgroupVN N ↔ N.1.toVNA.IsInjective :=
  ((isAmenableTracial_group_tfae N.2).out 2 1)

/-- Characterization of `IsAmenableSubgroupVN` via nonemptiness of `extHypertraceSet`. -/
theorem isAmenableSubgroupVN_iff_extHypertraceSet_nonempty {G : Type*} [Group G]
    (N : SubVonNeumannAlgebra (groupVonNeumannAlgebra G)) :
    IsAmenableSubgroupVN N ↔
      (extHypertraceSet (groupVonNeumannAlgebra G) N.1.toVNA (groupTrace G)).Nonempty :=
  ((isAmenableTracial_group_tfae N.2).out 2 3)

/-- **Equation `(1)` (`exp`)**: for a finite von Neumann algebra `(M, τ_Ω)` on a separable Hilbert
space `H`, Effros–Maréchal convergence `N_n → N_0` implies `so*`-convergence of the canonical
conditional expectations `E_{N_n}(x) → E_{N_0}(x)` for all `x ∈ M`. -/
theorem tendsto_sotStar_tracialCondExp_eq1 {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H] {M : VonNeumannAlgebra H} {Ω : H}
    (hΩ : IsTracialCyclicVector M Ω) {N : ℕ → SubVonNeumannAlgebra M}
    {N₀ : SubVonNeumannAlgebra M}
    (hlim : Tendsto (fun n ↦ (N n).1) atTop (𝓝 N₀.1)) (x : M) :
    Tendsto (fun n ↦ sotStarMap (tracialCondExp hΩ (N n).2 x).1) atTop
      (𝓝 (sotStarMap (tracialCondExp hΩ N₀.2 x).1)) :=
  tendsto_sotStar_tracialCondExp_of_tendsto hΩ (fun n ↦ (N n).2) N₀.2 hlim x

/-- **Equation `(1)` (`exp`) specialized to `L(G)`**: for a countable discrete group `G`, if
`N_n → N_0` in `SubVonNeumannAlgebra (groupVonNeumannAlgebra G)`, then
`E_{N_n}(x) → E_{N_0}(x)` in the `so*`-topology for all `x ∈ L(G)`. -/
theorem tendsto_sotStar_groupCondExp_of_tendsto {G : Type*} [Group G] [Countable G]
    {N : ℕ → SubVonNeumannAlgebra (groupVonNeumannAlgebra G)}
    {N₀ : SubVonNeumannAlgebra (groupVonNeumannAlgebra G)}
    (hlim : Tendsto N atTop (𝓝 N₀)) (x : groupVonNeumannAlgebra G) :
    Tendsto
      (fun n ↦ sotStarMap (tracialCondExp (isTracialCyclicVector_groupDelta_one G) (N n).2 x).1)
      atTop (𝓝 (sotStarMap (tracialCondExp (isTracialCyclicVector_groupDelta_one G) N₀.2 x).1)) :=
  let _ : TopologicalSpace.SeparableSpace (lp (fun _ : G ↦ ℂ) 2) :=
    lp.separableSpace (by norm_num)
  tendsto_sotStar_tracialCondExp_eq1 (isTracialCyclicVector_groupDelta_one G)
    (continuous_subtype_val.continuousAt.tendsto.comp hlim) x

/-- **Proposition 2.4 (`keylink`, tracial cyclic vector form):** if `(M, Ω)` is a concrete von
Neumann algebra with a tracial cyclic vector and `N ≤ M` is amenable, then there exists an
`N`-hypertrace on `B(H)` restricting to the vector trace on `M`. -/
theorem exists_extHypertrace_of_isAmenableTracial {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M N : VonNeumannAlgebra H} {Ω : H} (hΩ : IsTracialCyclicVector M Ω) (hNM : N ≤ M)
    (ham : IsAmenableTracial N (restrictTrace hNM (vectorTrace M Ω))) :
    (extHypertraceSet M N (vectorTrace M Ω)).Nonempty :=
  ((isAmenableTracial_tfae hΩ hNM).out 2 3).mp ham

/-- **Proposition 2.4 (`keylink`, GNS form):** for a faithful vector-approximable tracial state `τ`
on `M`, if `N ≤ M` (viewed on `L²(M, τ)`) is amenable, then there exists an `N`-hypertrace on
`B(L²(M, τ))` restricting to `τ` on `M`. -/
theorem exists_extHypertrace_gns_of_isAmenableTracial {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : VonNeumannAlgebra H} {τ : M →ₚ[ℂ] ℂ}
    (hτ : τ.IsTracialState) (hfaith : τ.IsFaithful)
    (happrox : ∀ ε : ℝ, 0 < ε → ∃ (n : ℕ) (η : Fin n → H),
      ∀ x : M, ‖τ x - ∑ j : Fin n, ⟪η j, (x : H →L[ℂ] H) (η j)⟫_ℂ‖ ≤ ε * ‖x‖)
    {N : VonNeumannAlgebra τ.GNS} (hNM : N ≤ gnsVonNeumannAlgebra hfaith happrox)
    (ham : IsAmenableTracial N
      (restrictTrace hNM (vectorTrace (gnsVonNeumannAlgebra hfaith happrox) τ.gnsVector))) :
    (extHypertraceSet (gnsVonNeumannAlgebra hfaith happrox) N
      (vectorTrace (gnsVonNeumannAlgebra hfaith happrox) τ.gnsVector)).Nonempty :=
  ((isAmenableTracial_gns_tfae hτ hfaith happrox hNM).out 2 3).mp ham

/-- **Proposition 2.4 (`keylink`, `L(G)` form):** if `N ≤ L(G)` is an amenable von Neumann
subalgebra, then there exists an `N`-hypertrace on `B(ℓ²(G))` restricting to `τ_0` on `L(G)`. -/
theorem exists_extHypertrace_group_of_isAmenable {G : Type*} [Group G]
    (N : SubVonNeumannAlgebra (groupVonNeumannAlgebra G)) (ham : IsAmenableSubgroupVN N) :
    (extHypertraceSet (groupVonNeumannAlgebra G) N.1.toVNA (groupTrace G)).Nonempty :=
  (isAmenableSubgroupVN_iff_extHypertraceSet_nonempty N).mp ham

/-- **Proposition 2.5 (Universal Furstenberg boundary, kernel, and affine irreducibility):**
`Group.FurstenbergBoundary G` is a compact Hausdorff `G`-boundary that is minimal, universal among
all compact Hausdorff `G`-boundaries `Y` (via a continuous `G`-equivariant surjection),
affinely irreducible on `probStateSet (FurstenbergBoundary G)`, and has kernel equal to
`Group.amenableRadical G`. -/
theorem furstenbergBoundary_universal_and_kernel (G : Type*) [Group G] :
    MulAction.IsBoundaryAction G (Group.FurstenbergBoundary G) ∧
      MulAction.IsMinimal G (Group.FurstenbergBoundary G) ∧
      (∀ (Y : Type*) [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
          [MulAction G Y] [ContinuousConstSMul G Y],
        MulAction.IsBoundaryAction G Y →
        ∃ φ : Group.FurstenbergBoundary G → Y,
          Continuous φ ∧
          (∀ (g : G) (x : Group.FurstenbergBoundary G), φ (g • x) = g • φ x) ∧
          Function.Surjective φ) ∧
      (∀ {K : Set (WeakDual ℝ C(Group.FurstenbergBoundary G, ℝ))},
        K ⊆ probStateSet (Group.FurstenbergBoundary G) → K.Nonempty → IsClosed K →
        Convex ℝ K → (∀ g : G, weakDualSMul g '' K ⊆ K) →
        K = probStateSet (Group.FurstenbergBoundary G)) ∧
      (∀ g : G, (∀ x : Group.FurstenbergBoundary G, g • x = x) ↔ g ∈ Group.amenableRadical G) :=
  ⟨Group.isBoundaryAction_furstenbergBoundary G,
    (Group.isBoundaryAction_furstenbergBoundary G).isMinimal,
    fun _ _ _ _ _ _ hY ↦ Group.FurstenbergBoundary.exists_continuous_equivariant_surjective hY,
    fun h1 h2 h3 h4 h5 ↦
      (Group.isBoundaryAction_furstenbergBoundary G).eq_probStateSet_of_isClosed_convex_invariant
        h1 h2 h3 h4 h5,
    fun g ↦ Group.ker_furstenbergBoundary_eq_amenableRadical G g⟩

end Section2Prelims

/-! ### Section 4: `(M, τ₀)`-Invariant States and Multiplication Embedding (Section 3) -/

section InvariantStatesAndMulEmbed

/-- **Definition 3.1 (`invstate`):** for a unital `C*`-subalgebra `A` (represented via a unital
`*`-homomorphism `ι : A →⋆ₐ[ℂ] B(ℓ²(G))`) and an amenable subalgebra `M ≤ L(G)`, a state
`φ ∈ S(A)` is `(M, τ_0)`-invariant if it extends along `ι` to a state
`ψ ∈ extHypertraceSet (L(G)) M τ_0` on `B(ℓ²(G))`. -/
def mTauInvariantStates (G : Type*) [Group G]
    (M : SubVonNeumannAlgebra (groupVonNeumannAlgebra G))
    {A : Type*} [CStarAlgebra A] [PartialOrder A]
    (ι : A →⋆ₐ[ℂ] (lp (fun _ : G ↦ ℂ) 2 →L[ℂ] lp (fun _ : G ↦ ℂ) 2)) :
    Set (WeakDual ℂ A) :=
  {φ ∈ TauCeti.stateSpace A |
    ∃ ψ ∈ extHypertraceSet (groupVonNeumannAlgebra G) M.1.toVNA (groupTrace G),
      ∀ a : A, ψ (ι a) = φ a}

/-- Predicate form of `mTauInvariantStates`. -/
abbrev IsMTauInvariantState (G : Type*) [Group G]
    (M : SubVonNeumannAlgebra (groupVonNeumannAlgebra G))
    {A : Type*} [CStarAlgebra A] [PartialOrder A]
    (ι : A →⋆ₐ[ℂ] (lp (fun _ : G ↦ ℂ) 2 →L[ℂ] lp (fun _ : G ↦ ℂ) 2))
    (φ : WeakDual ℂ A) : Prop :=
  φ ∈ mTauInvariantStates G M ι

/-- Definitional unfolding of `mTauInvariantStates`. -/
theorem mTauInvariantStates_def (G : Type*) [Group G]
    (M : SubVonNeumannAlgebra (groupVonNeumannAlgebra G))
    {A : Type*} [CStarAlgebra A] [PartialOrder A]
    (ι : A →⋆ₐ[ℂ] (lp (fun _ : G ↦ ℂ) 2 →L[ℂ] lp (fun _ : G ↦ ℂ) 2)) :
    mTauInvariantStates G M ι =
      {φ ∈ TauCeti.stateSpace A |
        ∃ ψ ∈ extHypertraceSet (groupVonNeumannAlgebra G) M.1.toVNA (groupTrace G),
          ∀ a : A, ψ (ι a) = φ a} := by rfl

/-- Membership characterization for `mTauInvariantStates`. -/
@[simp, grind =]
theorem mem_mTauInvariantStates_iff {G : Type*} [Group G]
    {M : SubVonNeumannAlgebra (groupVonNeumannAlgebra G)}
    {A : Type*} [CStarAlgebra A] [PartialOrder A]
    {ι : A →⋆ₐ[ℂ] (lp (fun _ : G ↦ ℂ) 2 →L[ℂ] lp (fun _ : G ↦ ℂ) 2)}
    {φ : WeakDual ℂ A} :
    φ ∈ mTauInvariantStates G M ι ↔
      φ ∈ TauCeti.stateSpace A ∧
        ∃ ψ ∈ extHypertraceSet (groupVonNeumannAlgebra G) M.1.toVNA (groupTrace G),
          ∀ a : A, ψ (ι a) = φ a := Iff.rfl

section MulEmbed

variable (G : Type*) [Group G] (X : Type*) [TopologicalSpace X] [CompactSpace X] [MulAction G X]

private noncomputable def mulEmbedDiag (x₀ : X) (f : C(X, ℂ)) : lp (fun _ : G ↦ ℂ) ∞ :=
  ⟨fun t ↦ f (t • x₀), memℓp_infty ⟨‖f‖, by
    rintro _ ⟨t, rfl⟩
    exact f.norm_coe_le_norm (t • x₀)⟩⟩

private lemma mulEmbedDiag_apply (x₀ : X) (f : C(X, ℂ)) (t : G) :
    mulEmbedDiag G X x₀ f t = f (t • x₀) := by rfl

/-- Covariant multiplication embedding `M : C(X, ℂ) →⋆ₐ[ℂ] B(ℓ²(G))` associated to a basepoint
`x₀ : X`, sending `f` to `ξ ↦ (t ↦ f (t • x₀) * ξ t)` (so `M(f) δ_t = f(t • x₀) δ_t`). -/
noncomputable def mulEmbed (x₀ : X) :
    C(X, ℂ) →⋆ₐ[ℂ] (lp (fun _ : G ↦ ℂ) 2 →L[ℂ] lp (fun _ : G ↦ ℂ) 2) where
  toFun f := lp.diagonalCLM (p := 2) (mulEmbedDiag G X x₀ f)
  map_one' := by
    rw [show mulEmbedDiag G X x₀ 1 = 1 from lp.ext rfl]
    exact lp.diagonalCLM_one
  map_mul' f₁ f₂ := by
    rw [show mulEmbedDiag G X x₀ (f₁ * f₂) =
        mulEmbedDiag G X x₀ f₁ * mulEmbedDiag G X x₀ f₂ from lp.ext rfl]
    exact lp.diagonalCLM_mul _ _
  map_zero' := by
    rw [show mulEmbedDiag G X x₀ 0 = 0 from lp.ext rfl]
    exact lp.diagonalCLM_zero
  map_add' f₁ f₂ := by
    rw [show mulEmbedDiag G X x₀ (f₁ + f₂) =
        mulEmbedDiag G X x₀ f₁ + mulEmbedDiag G X x₀ f₂ from lp.ext rfl]
    exact lp.diagonalCLM_add _ _
  commutes' c := by
    ext ξ t
    rw [lp.diagonalCLM_apply, mulEmbedDiag_apply, Algebra.algebraMap_eq_smul_one,
      Algebra.algebraMap_eq_smul_one]
    simp
  map_star' f := by
    refine ContinuousLinearMap.ext fun ξ ↦ ext_inner_left ℂ fun η ↦ ?_
    rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right,
      lp.inner_eq_tsum, lp.inner_eq_tsum]
    refine tsum_congr fun t ↦ ?_
    rw [lp.diagonalCLM_apply, lp.diagonalCLM_apply, mulEmbedDiag_apply, mulEmbedDiag_apply,
      ContinuousMap.star_apply, RCLike.inner_apply, RCLike.inner_apply]
    simp only [starRingEnd_apply, star_mul']
    ring

/-- Coordinatewise evaluation `(mulEmbed G X x₀ f ξ) t = f (t • x₀) * ξ t`. -/
@[simp, grind =]
theorem mulEmbed_apply (x₀ : X) (f : C(X, ℂ)) (ξ : lp (fun _ : G ↦ ℂ) 2) (t : G) :
    mulEmbed G X x₀ f ξ t = f (t • x₀) * ξ t := by
  simp [mulEmbed, mulEmbedDiag_apply]

/-- Action of `mulEmbed G X x₀ f` on the standard basis vector `groupDelta t`. -/
@[simp]
theorem mulEmbed_groupDelta (x₀ : X) (f : C(X, ℂ)) (t : G) :
    mulEmbed G X x₀ f (groupDelta t) = f (t • x₀) • groupDelta t := by
  classical
  ext s
  rw [mulEmbed_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, groupDelta_eq_single,
    lp.single_apply]
  by_cases hst : s = t
  · subst hst; simp [Pi.single_eq_same]
  · simp [Pi.single_eq_of_ne hst]

/-- `mulEmbed G X x₀` is contractive: `‖mulEmbed G X x₀ f‖ ≤ ‖f‖`. -/
theorem norm_mulEmbed_le (x₀ : X) (f : C(X, ℂ)) : ‖mulEmbed G X x₀ f‖ ≤ ‖f‖ := by
  change ‖lp.diagonalCLM (p := 2) (mulEmbedDiag G X x₀ f)‖ ≤ ‖f‖
  rw [lp.norm_diagonalCLM]
  exact lp.norm_le_of_forall_le (norm_nonneg f) fun t ↦ f.norm_coe_le_norm (t • x₀)

/-- On a compact minimal `G`-space `X`, `mulEmbed G X x₀` is isometric:
`‖mulEmbed G X x₀ f‖ = ‖f‖`. -/
theorem norm_mulEmbed_eq_of_isMinimal [MulAction.IsMinimal G X] (x₀ : X) (f : C(X, ℂ)) :
    ‖mulEmbed G X x₀ f‖ = ‖f‖ := by
  refine le_antisymm (norm_mulEmbed_le G X x₀ f) ?_
  rw [ContinuousMap.norm_le _ (norm_nonneg _)]
  intro x
  have hbound : ∀ t : G, ‖f (t • x₀)‖ ≤ ‖mulEmbed G X x₀ f‖ := fun t ↦ by
    have hnorm := (mulEmbed G X x₀ f).le_opNorm (groupDelta t)
    have hδ : ‖groupDelta t‖ = 1 := by
      classical rw [groupDelta_eq_single, lp.norm_single (by norm_num), norm_one]
    rw [mulEmbed_groupDelta, norm_smul, hδ, mul_one] at hnorm
    simpa [mul_one] using hnorm
  have hmem : x ∈ closure (MulAction.orbit G x₀) := (MulAction.dense_orbit G x₀) x
  exact closure_minimal (by rintro _ ⟨t, rfl⟩; exact hbound t)
    (isClosed_le (continuous_norm.comp f.continuous) continuous_const) hmem

/-- On a compact minimal `G`-space `X`, `mulEmbed G X x₀` is injective. -/
theorem injective_mulEmbed_of_isMinimal [MulAction.IsMinimal G X] (x₀ : X) :
    Function.Injective (mulEmbed G X x₀) :=
  (AddMonoidHomClass.isometry_of_norm (mulEmbed G X x₀)
    (norm_mulEmbed_eq_of_isMinimal G X x₀)).injective

/-- Right-conjugation covariance of `mulEmbed`:
`λ(g)* M(f) λ(g) = M(f ∘ (g • ·))` (matching `(g⁻¹ · M_f)`). -/
theorem conj_mulEmbed [ContinuousConstSMul G X] (x₀ : X) (g : G) (f : C(X, ℂ)) :
    star (leftRegularCLM G g) * mulEmbed G X x₀ f * leftRegularCLM G g =
      mulEmbed G X x₀ (f.comp ⟨(g • ·), continuous_const_smul g⟩) := by
  ext ξ t
  simp only [mul_apply_eq_comp, star_leftRegularCLM, leftRegularCLM_apply, inv_inv,
    mulEmbed_apply, ContinuousMap.comp_apply, ContinuousMap.coe_mk, mul_smul]
  rw [← mul_assoc, inv_mul_cancel, one_mul]

/-- Simp-normal-form version of `conj_mulEmbed`:
`λ(g⁻¹) M(f) λ(g) = M(f ∘ (g • ·))`. -/
@[simp]
theorem leftRegular_inv_mul_mulEmbed_mul_leftRegular [ContinuousConstSMul G X]
    (x₀ : X) (g : G) (f : C(X, ℂ)) :
    leftRegularCLM G g⁻¹ * mulEmbed G X x₀ f * leftRegularCLM G g =
      mulEmbed G X x₀ (f.comp ⟨(g • ·), continuous_const_smul g⟩) := by
  simpa [star_leftRegularCLM] using conj_mulEmbed G X x₀ g f

/-- Left-conjugation covariance of `mulEmbed`:
`λ(g) M(f) λ(g)* = M(f ∘ (g⁻¹ • ·))` (matching `λ(g) f λ(g)* = g • f` for `g • f = f(g⁻¹ ·)`).
-/
theorem leftRegular_conj_mulEmbed [ContinuousConstSMul G X] (x₀ : X) (g : G) (f : C(X, ℂ)) :
    leftRegularCLM G g * mulEmbed G X x₀ f * star (leftRegularCLM G g) =
      mulEmbed G X x₀ (f.comp ⟨(g⁻¹ • ·), continuous_const_smul g⁻¹⟩) := by
  ext ξ t
  simp only [mul_apply_eq_comp, star_leftRegularCLM, leftRegularCLM_apply, inv_inv,
    mulEmbed_apply, ContinuousMap.comp_apply, ContinuousMap.coe_mk, mul_smul]
  rw [← mul_assoc, mul_inv_cancel, one_mul]

/-- Simp-normal-form version of `leftRegular_conj_mulEmbed`:
`λ(g) M(f) λ(g⁻¹) = M(f ∘ (g⁻¹ • ·))`. -/
@[simp]
theorem leftRegular_mul_mulEmbed_mul_leftRegular_inv [ContinuousConstSMul G X]
    (x₀ : X) (g : G) (f : C(X, ℂ)) :
    leftRegularCLM G g * mulEmbed G X x₀ f * leftRegularCLM G g⁻¹ =
      mulEmbed G X x₀ (f.comp ⟨(g⁻¹ • ·), continuous_const_smul g⁻¹⟩) := by
  simpa [star_leftRegularCLM] using leftRegular_conj_mulEmbed G X x₀ g f

end MulEmbed

section RestrictMulEmbedReal

variable (G : Type*) [Group G] (X : Type*) [TopologicalSpace X] [CompactSpace X] [MulAction G X]

private noncomputable def mulEmbedRealCLM (x₀ : X) :
    C(X, ℝ) →L[ℝ] (lp (fun _ : G ↦ ℂ) 2 →L[ℂ] lp (fun _ : G ↦ ℂ) 2) :=
  LinearMap.mkContinuous
    ({ toFun := fun f ↦ mulEmbed G X x₀ (f.realToRCLike ℂ)
       map_add' := fun f₁ f₂ ↦ by
         have hadd : (f₁ + f₂).realToRCLike ℂ = f₁.realToRCLike ℂ + f₂.realToRCLike ℂ := by
           ext x; simp
         rw [hadd, map_add]
       map_smul' := fun c f ↦ by
         have hsmul : (c • f).realToRCLike ℂ = (c : ℂ) • f.realToRCLike ℂ := by
           ext x; simp [smul_eq_mul]
         rw [hsmul, map_smul, RingHom.id_apply]
         rfl } :
      C(X, ℝ) →ₗ[ℝ] (lp (fun _ : G ↦ ℂ) 2 →L[ℂ] lp (fun _ : G ↦ ℂ) 2))
    1 fun f ↦ by
      rw [one_mul]
      calc ‖mulEmbed G X x₀ (f.realToRCLike ℂ)‖
          ≤ ‖f.realToRCLike ℂ‖ := norm_mulEmbed_le G X x₀ _
        _ = ‖f‖ := by
          rw [(ContinuousMap.isometry_realToRCLike (X := X) ℂ).norm_map_of_map_zero
            (by ext; simp)]

/-- Restriction of a weak-$*$ functional `ψ : WeakDual ℂ B(ℓ²(G))` along `mulEmbed G X x₀` to a
real weak-$*$ functional in `WeakDual ℝ C(X, ℝ)`. -/
noncomputable def restrictMulEmbedReal (x₀ : X)
    (ψ : WeakDual ℂ (lp (fun _ : G ↦ ℂ) 2 →L[ℂ] lp (fun _ : G ↦ ℂ) 2)) :
    WeakDual ℝ C(X, ℝ) :=
  StrongDual.toWeakDual
    (Complex.reCLM.comp
      (((WeakDual.toStrongDual ψ).restrictScalars ℝ).comp (mulEmbedRealCLM G X x₀)))

/-- Evaluation formula for `restrictMulEmbedReal`. -/
@[simp, grind =]
theorem restrictMulEmbedReal_apply (x₀ : X)
    (ψ : WeakDual ℂ (lp (fun _ : G ↦ ℂ) 2 →L[ℂ] lp (fun _ : G ↦ ℂ) 2)) (f : C(X, ℝ)) :
    restrictMulEmbedReal G X x₀ ψ f = (ψ (mulEmbed G X x₀ (f.realToRCLike ℂ))).re := by rfl

/-- Weak-$*$ continuity of `restrictMulEmbedReal G X x₀`. -/
theorem continuous_restrictMulEmbedReal (x₀ : X) :
    Continuous (restrictMulEmbedReal G X x₀) :=
  WeakDual.continuous_of_continuous_eval fun f ↦
    Complex.continuous_re.comp (WeakDual.eval_continuous (mulEmbed G X x₀ (f.realToRCLike ℂ)))

/-- `restrictMulEmbedReal G X x₀` maps states on `B(ℓ²(G))` into `probStateSet X`. -/
theorem restrictMulEmbedReal_mem_probStateSet (x₀ : X)
    {ψ : WeakDual ℂ (lp (fun _ : G ↦ ℂ) 2 →L[ℂ] lp (fun _ : G ↦ ℂ) 2)}
    (hψ : ψ ∈ TauCeti.stateSpace (lp (fun _ : G ↦ ℂ) 2 →L[ℂ] lp (fun _ : G ↦ ℂ) 2)) :
    restrictMulEmbedReal G X x₀ ψ ∈ probStateSet X := by
  rw [mem_probStateSet_iff]
  refine ⟨fun f hf ↦ ?_, ?_⟩
  · have hpos_c : 0 ≤ f.realToRCLike ℂ := by
      rw [show (0 : C(X, ℂ)) = (0 : C(X, ℝ)).realToRCLike ℂ from by ext; simp,
        ContinuousMap.realToRCLike_le_realToRCLike_iff]
      exact hf
    have hpos_op : 0 ≤ mulEmbed G X x₀ (f.realToRCLike ℂ) := map_nonneg (mulEmbed G X x₀) hpos_c
    exact (Complex.le_def.mp (TauCeti.map_nonneg_of_mem_stateSpace hψ hpos_op)).1
  · have h1 : (1 : C(X, ℝ)).realToRCLike ℂ = 1 := by ext x; simp
    rw [restrictMulEmbedReal_apply, h1, map_one, TauCeti.map_one_of_mem_stateSpace hψ,
      Complex.one_re]

/-- Equivariance of `restrictMulEmbedReal` with respect to `stateConjAct` and `weakDualSMul`:
`restrictMulEmbedReal G X x₀ (stateConjAct G g ψ) = weakDualSMul g (restrictMulEmbedReal G X x₀ ψ)`.
-/
theorem restrictMulEmbedReal_stateConjAct [ContinuousConstSMul G X] (x₀ : X) (g : G)
    (ψ : WeakDual ℂ (lp (fun _ : G ↦ ℂ) 2 →L[ℂ] lp (fun _ : G ↦ ℂ) 2)) :
    restrictMulEmbedReal G X x₀ (stateConjAct G g ψ) =
      weakDualSMul g (restrictMulEmbedReal G X x₀ ψ) := by
  refine DFunLike.ext _ _ fun f ↦ ?_
  rw [restrictMulEmbedReal_apply, stateConjAct_apply, conj_mulEmbed, weakDualSMul_apply,
    restrictMulEmbedReal_apply]
  have hcomp : (f.realToRCLike ℂ).comp ⟨(g • ·), continuous_const_smul g⟩ =
      (f.comp ⟨(g • ·), continuous_const_smul g⟩).realToRCLike ℂ := by
    ext x; rfl
  rw [hcomp]

omit [CompactSpace X] in
/-- Complex point evaluation `f ↦ f x` on `C(X, ℂ)` as a weak-$*$ state in `WeakDual ℂ C(X, ℂ)`.
-/
noncomputable def complexDiracState (x : X) : WeakDual ℂ C(X, ℂ) :=
  StrongDual.toWeakDual (ContinuousMap.evalCLM ℂ x)

omit [CompactSpace X] in
/-- Evaluation formula for `complexDiracState`. -/
@[simp, grind =]
theorem complexDiracState_apply (x : X) (f : C(X, ℂ)) :
    complexDiracState X x f = f x := by rfl

/-- `complexDiracState X x` is a state on `C(X, ℂ)`. -/
theorem complexDiracState_mem_stateSpace (x : X) :
    complexDiracState X x ∈ TauCeti.stateSpace C(X, ℂ) := by
  rw [TauCeti.mem_stateSpace_iff_map_one]
  refine ⟨fun f hf ↦ ?_, by simp⟩
  exact hf x

/-- Bridge between real probability states `restrictMulEmbedReal G X x₀ ψ` and complex states in
`mTauInvariantStates G M (mulEmbed G X x₀)`. -/
theorem restrictMulEmbedReal_mem_mTauInvariant_iff
    (M : SubVonNeumannAlgebra (groupVonNeumannAlgebra G)) (x₀ : X) (x : X) :
    (∃ ψ ∈ extHypertraceSet (groupVonNeumannAlgebra G) M.1.toVNA (groupTrace G),
      restrictMulEmbedReal G X x₀ ψ = (diracState x).1) ↔
      complexDiracState X x ∈ mTauInvariantStates G M (mulEmbed G X x₀) := by
  constructor
  · rintro ⟨ψ, hψ, hres⟩
    rw [mem_mTauInvariantStates_iff]
    refine ⟨complexDiracState_mem_stateSpace X x, ψ, hψ, fun g ↦ ?_⟩
    have hψ_state : ψ ∈ TauCeti.stateSpace (lp (fun _ : G ↦ ℂ) 2 →L[ℂ] lp (fun _ : G ↦ ℂ) 2) :=
      (mem_extHypertraceSet_iff.mp hψ).1
    have hreal : ∀ h : C(X, ℝ), ψ (mulEmbed G X x₀ (h.realToRCLike ℂ)) = ((h x : ℝ) : ℂ) := by
      intro h
      have hre : (ψ (mulEmbed G X x₀ (h.realToRCLike ℂ))).re = h x := by
        simpa [restrictMulEmbedReal_apply, diracState_apply] using DFunLike.congr_fun hres h
      have hsa :
          star (mulEmbed G X x₀ (h.realToRCLike ℂ)) = mulEmbed G X x₀ (h.realToRCLike ℂ) := by
        rw [← map_star, (ContinuousMap.isSelfAdjoint_realToRCLike (𝕜 := ℂ) (f := h)).star_eq]
      have hconj : star (ψ (mulEmbed G X x₀ (h.realToRCLike ℂ))) =
          ψ (mulEmbed G X x₀ (h.realToRCLike ℂ)) := by
        rw [← VonNeumannAlgebra.state_map_star hψ_state, hsa]
      have him : (ψ (mulEmbed G X x₀ (h.realToRCLike ℂ))).im = 0 := by
        have := congrArg Complex.im hconj
        simp only [Complex.star_def, Complex.conj_im] at this
        linarith
      exact Complex.ext hre him
    let g₁ : C(X, ℝ) := g.rclikeToReal
    let g₂ : C(X, ℝ) := ((-Complex.I) • g).rclikeToReal
    have hg : g = g₁.realToRCLike ℂ + Complex.I • g₂.realToRCLike ℂ := by
      ext y
      simp [g₁, g₂, Complex.ext_iff]
    rw [hg, map_add, map_add, map_smul, map_smul, hreal g₁, hreal g₂]
    simp [g₁, g₂]
  · intro hm
    rw [mem_mTauInvariantStates_iff] at hm
    obtain ⟨_, ψ, hψ, hext⟩ := hm
    refine ⟨ψ, hψ, DFunLike.ext _ _ fun f ↦ ?_⟩
    rw [restrictMulEmbedReal_apply, diracState_apply, hext (f.realToRCLike ℂ)]
    simp

end RestrictMulEmbedReal

end InvariantStatesAndMulEmbed

end Papers.arxiv_2309_10494
