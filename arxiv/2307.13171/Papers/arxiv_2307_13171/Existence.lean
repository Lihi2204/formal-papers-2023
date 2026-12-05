module

public import Papers.arxiv_2307_13171.Defs

import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.FinCases
import TauCeti.Analysis.Convex.Caratheodory

/-!
# Existence of Projected Solutions for Generalized Nash Equilibrium Problems

This module formalizes the existence theory for projected solutions to generalized Nash equilibrium
problems from Subsection 3.1 of Carlos Calderón and John Cotrina, *Remarks on projected solutions
for generalized Nash games* (`main.tex`), together with concrete
two-player examples verifying every hypothesis and sharpness claim:

1. **Parametric Berge minimum regularity under pseudo-continuity**:
   `GameTheory.parametricArgmin` packages the parametric minimizer correspondence
   `(x, z) ↦ {y ∈ T x | ∀ w ∈ T x, f (y, z) ≤ f (w, z)}`, identified with
   `pseudocontinuousArgmin` and shown to inherit upper hemicontinuity, compactness, nonemptiness,
   and convexity (`GameTheory.applyBerge`, `GameTheory.upperHemicontinuous_parametricArgmin`,
   `GameTheory.upperHemicontinuousOn_parametricArgmin`, `GameTheory.isCompact_parametricArgmin`,
   `GameTheory.nonempty_parametricArgmin`, `GameTheory.convex_parametricArgmin`).
2. **Compact projected-solution existence**:
   `GameTheory.nonempty_psgnepSet_of_isCompact` proves existence of projected solutions for any real
   seminorm on a finite product of finite-dimensional real normed spaces via Lassonde's coupled
   fixed-point theorem (`exists_coupled_kakutani_fixedPt`), Deutsch–Pollul–Singer projection
   regularity (`Seminorm.upperHemicontinuousOn_projSet_of_isCompact`), and Carathéodory convex-hull
   compactness (`IsCompact.convexHull`), specializing to `EuclideanSpace` products
   (`GameTheory.nonempty_psgnepSet_euclideanSpace_of_isCompact`) and discharging
   `GameTheory.CompactProjectedSolutionExistence`.
3. **Pseudocontinuous Arrow–Debreu GNEP existence**:
   `GameTheory.nonempty_gnepSet_of_isCompact` and `GameTheory.arrowDebreuPseudocontinuousGNEP`
   deduce existence of classical generalized Nash equilibria when each constraint correspondence
   maps into the player's own strategy set.
4. **Two-player non-self-map example and strict inclusion**:
   formalizes the concrete two-player game on `[0, 1]^2` (`GameTheory.example34StrategySet`,
   `GameTheory.example34Constraint`, `GameTheory.example34Loss`), proving absence of fixed points
   and classical GNEPs for arbitrary loss functions, explicit best-response formulas, simultaneous
   satisfaction of all compact-existence hypotheses, the unique Euclidean projected solution
   `(1, 1)`, and failure of the converse inclusion
   (`GameTheory.exists_psgnepSet_not_subset_gnepSet`).
5. **Unbounded closed-convex existence under continuous unique projections**:
   `GameTheory.nonempty_psgnepSet_of_unique_continuous_proj` handles arbitrary norms with a
   continuous single-valued projection onto `Set.pi Set.univ K` via closed-graph Kakutani fixed
   points (`exists_isKakutaniFixedPtOn_of_isCompact_of_convex`), yielding the Euclidean
   closed-convex existence theorem (`GameTheory.nonempty_psgnepSet_euclidean_of_isClosed_isBounded`,
   `GameTheory.nonempty_psgnepSet_euclideanSpace_of_isClosed_isBounded`) and an unbounded two-player
   witness whose strategy sets are `Set.Iic (1 : ℝ)`.

## Main declarations

- `GameTheory.parametricArgmin`, `GameTheory.parametricArgmin_def`,
  `GameTheory.mem_parametricArgmin_iff`, `GameTheory.parametricArgmin_subset`,
  `GameTheory.parametricArgmin_eq_pseudocontinuousArgmin`, `GameTheory.convex_parametricArgmin`,
  `GameTheory.isCompact_parametricArgmin`, `GameTheory.nonempty_parametricArgmin`,
  `GameTheory.upperHemicontinuousOn_parametricArgmin`,
  `GameTheory.upperHemicontinuous_parametricArgmin`, `GameTheory.applyBerge`: parametric Berge
  minimum correspondence and regularity theorems under pseudo-continuity.
- `GameTheory.nonempty_psgnepSet_of_isCompact`,
  `GameTheory.nonempty_psgnepSet_euclideanSpace_of_isCompact`,
  `GameTheory.compactProjectedSolutionExistence`: existence of projected solutions on compact
  convex strategy sets under arbitrary real seminorms.
- `GameTheory.nonempty_gnepSet_of_isCompact`, `GameTheory.arrowDebreuPseudocontinuousGNEP`:
  Arrow–Debreu generalized Nash equilibrium existence under pseudo-continuity and unilateral
  quasiconvexity.
- `GameTheory.example34StrategySet`, `GameTheory.example34Constraint`, `GameTheory.example34Loss`,
  `GameTheory.not_subset_example34JointConstraint`,
  `GameTheory.not_exists_fixedPt_example34JointConstraint`, `GameTheory.example34_gnepSet_eq_empty`,
  `GameTheory.example34_literal_printed_M1_one_zero_eq_empty`,
  `GameTheory.example34_bestResponse_zero_eq_singleton`,
  `GameTheory.example34_bestResponse_one_eq_singleton`,
  `GameTheory.example34_satisfies_compactProjected_hypotheses`,
  `GameTheory.example34_psgnepSet_eq_singleton`, `GameTheory.exists_psgnepSet_not_subset_gnepSet`:
  two-player non-self-map example, best-response calculation, and unique Euclidean projected
  solution `(1, 1)`.
- `GameTheory.nonempty_psgnepSet_of_unique_continuous_proj`,
  `GameTheory.nonempty_psgnepSet_euclidean_of_isClosed_isBounded`,
  `GameTheory.nonempty_psgnepSet_euclideanSpace_of_isClosed_isBounded`,
  `GameTheory.noncompactExampleStrategySet`, `GameTheory.noncompactExampleConstraint`,
  `GameTheory.noncompactExample_not_isCompact`,
  `GameTheory.noncompactExample_satisfies_unbounded_hypotheses`,
  `GameTheory.noncompactExample_psgnepSet_nonempty`: projected-solution existence on possibly
  unbounded closed convex strategy sets and explicit non-compact witness.

## Source correspondence

Anchored to `main.tex` (Subsection 3.1, `lines 177–301`):

- `\label{ApplyBerge}` (`lines 182–195`): `GameTheory.parametricArgmin`,
  `GameTheory.parametricArgmin_def`, `GameTheory.mem_parametricArgmin_iff`,
  `GameTheory.parametricArgmin_subset`, `GameTheory.parametricArgmin_eq_pseudocontinuousArgmin`,
  `GameTheory.convex_parametricArgmin`, `GameTheory.isCompact_parametricArgmin`,
  `GameTheory.nonempty_parametricArgmin`, `GameTheory.upperHemicontinuousOn_parametricArgmin`,
  `GameTheory.upperHemicontinuous_parametricArgmin`, `GameTheory.applyBerge`.
- `\label{MS}` (`lines 198–232`): `GameTheory.nonempty_psgnepSet_of_isCompact`,
  `GameTheory.nonempty_psgnepSet_euclideanSpace_of_isCompact`,
  `GameTheory.compactProjectedSolutionExistence`.
- `\label{cor-PS}` (`lines 235–245`): `GameTheory.nonempty_gnepSet_of_isCompact`,
  `GameTheory.arrowDebreuPseudocontinuousGNEP`.
- `Example` (`lines 249–274`): `GameTheory.example34StrategySet`,
  `GameTheory.example34Constraint`, `GameTheory.example34Loss`,
  `GameTheory.not_subset_example34JointConstraint`,
  `GameTheory.not_exists_fixedPt_example34JointConstraint`, `GameTheory.example34_gnepSet_eq_empty`,
  `GameTheory.example34_literal_printed_M1_one_zero_eq_empty`,
  `GameTheory.example34_bestResponse_zero_eq_singleton`,
  `GameTheory.example34_bestResponse_one_eq_singleton`,
  `GameTheory.example34_satisfies_compactProjected_hypotheses`,
  `GameTheory.example34_psgnepSet_eq_singleton`, `GameTheory.exists_psgnepSet_not_subset_gnepSet`.
- `\label{MS2}` and `Remark` (`lines 279–301`):
  `Papers.«arxiv_2307_13171».nonempty_psgnepSet_of_unique_continuous_proj`,
  `Papers.«arxiv_2307_13171».nonempty_psgnepSet_euclidean_of_isClosed_isBounded`,
  `Papers.«arxiv_2307_13171».nonempty_psgnepSet_euclideanSpace_of_isClosed_isBounded`,
  `Papers.«arxiv_2307_13171».noncompactExampleStrategySet`,
  `Papers.«arxiv_2307_13171».noncompactExampleConstraint`,
  `Papers.«arxiv_2307_13171».noncompactExample_not_isCompact`,
  `Papers.«arxiv_2307_13171».noncompactExample_satisfies_unbounded_hypotheses`,
  `Papers.«arxiv_2307_13171».noncompactExample_psgnepSet_nonempty`.
-/

@[expose] public section

open Filter Metric Set Topology

namespace Papers.«arxiv_2307_13171»

/-! ### 1. Parametric Berge Regularity under Pseudo-Continuity -/

section ParametricBerge

/-- Parametric minimizer correspondence `(x, z) ↦ {y ∈ T x | ∀ w ∈ T x, f (y, z) ≤ f (w, z)}`
for a constraint correspondence `T : X → Set Y` and parametric objective `f : Y × Z → ℝ`. -/
def parametricArgmin {X Y Z : Type*} (T : X → Set Y) (f : Y × Z → ℝ) (q : X × Z) : Set Y :=
  {y ∈ T q.1 | ∀ w ∈ T q.1, f (y, q.2) ≤ f (w, q.2)}

/-- Definitional unfolding of `GameTheory.parametricArgmin`. -/
theorem parametricArgmin_def {X Y Z : Type*} (T : X → Set Y) (f : Y × Z → ℝ) (q : X × Z) :
    parametricArgmin T f q = {y ∈ T q.1 | ∀ w ∈ T q.1, f (y, q.2) ≤ f (w, q.2)} :=
  rfl

/-- Membership characterization for `GameTheory.parametricArgmin`. -/
@[simp, grind =]
theorem mem_parametricArgmin_iff {X Y Z : Type*} {T : X → Set Y} {f : Y × Z → ℝ}
    {q : X × Z} {y : Y} :
    y ∈ parametricArgmin T f q ↔ y ∈ T q.1 ∧ ∀ w ∈ T q.1, f (y, q.2) ≤ f (w, q.2) :=
  Iff.rfl

/-- Every parametric minimizer at `q` belongs to the feasible set `T q.1`. -/
theorem parametricArgmin_subset {X Y Z : Type*} (T : X → Set Y) (f : Y × Z → ℝ) (q : X × Z) :
    parametricArgmin T f q ⊆ T q.1 :=
  fun _ hy ↦ hy.1

/-- Identification of `GameTheory.parametricArgmin` with `pseudocontinuousArgmin` on the product
parameter space `X × Z`. -/
theorem parametricArgmin_eq_pseudocontinuousArgmin {X Y Z : Type*} (T : X → Set Y)
    (f : Y × Z → ℝ) :
    parametricArgmin T f =
      pseudocontinuousArgmin (fun q : X × Z ↦ T q.1) (fun r : (X × Z) × Y ↦ f (r.2, r.1.2)) :=
  rfl

/-- If the slice `y ↦ f (y, q.2)` is `𝕜`-quasiconvex on `T q.1`, then `parametricArgmin T f q` is
`𝕜`-convex. -/
theorem convex_parametricArgmin {𝕜 X Y Z : Type*} [Semiring 𝕜] [PartialOrder 𝕜]
    [AddCommMonoid Y] [SMul 𝕜 Y] {T : X → Set Y} {f : Y × Z → ℝ} {q : X × Z}
    (hf : QuasiconvexOn 𝕜 (T q.1) (fun y ↦ f (y, q.2))) :
    Convex 𝕜 (parametricArgmin T f q) := by
  rw [parametricArgmin_eq_pseudocontinuousArgmin]
  exact convex_pseudocontinuousArgmin hf

/-- Fiberwise compactness of `parametricArgmin T f q` when `f : Y × Z → ℝ` is pseudo-continuous and
`T q.1` is compact. -/
theorem isCompact_parametricArgmin {X Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z]
    {T : X → Set Y} {f : Y × Z → ℝ} {q : X × Z}
    (hf : IsPseudocontinuous f) (hTc : IsCompact (T q.1)) :
    IsCompact (parametricArgmin T f q) := by
  rw [parametricArgmin_eq_pseudocontinuousArgmin]
  have hf_slice : IsLowerPseudocontinuousOn (fun y : Y ↦ f (y, q.2)) (T q.1) :=
    (hf.1.comp_continuous (continuous_id.prodMk continuous_const)).isLowerPseudocontinuousOn
      (T q.1)
  exact hf_slice.isCompact_pseudocontinuousArgmin hTc

/-- Fiberwise nonemptiness of `parametricArgmin T f q` when `f : Y × Z → ℝ` is pseudo-continuous
and `T q.1` is nonempty and compact. -/
theorem nonempty_parametricArgmin {X Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z]
    {T : X → Set Y} {f : Y × Z → ℝ} {q : X × Z}
    (hf : IsPseudocontinuous f) (hTc : IsCompact (T q.1)) (hTn : (T q.1).Nonempty) :
    (parametricArgmin T f q).Nonempty := by
  rw [parametricArgmin_eq_pseudocontinuousArgmin]
  have hf_slice : IsLowerPseudocontinuousOn (fun y : Y ↦ f (y, q.2)) (T q.1) :=
    (hf.1.comp_continuous (continuous_id.prodMk continuous_const)).isLowerPseudocontinuousOn
      (T q.1)
  exact hf_slice.nonempty_pseudocontinuousArgmin hTc hTn

/-- Upper hemicontinuity of `parametricArgmin T f` on `s ×ˢ u` when `f : Y × Z → ℝ` is
pseudo-continuous and `T` is upper and lower hemicontinuous on `s` with compact values on `s`. -/
theorem upperHemicontinuousOn_parametricArgmin {X Y Z : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {T : X → Set Y} {f : Y × Z → ℝ} {s : Set X} {u : Set Z}
    (hf : IsPseudocontinuous f) (hTu : UpperHemicontinuousOn T s)
    (hTl : LowerHemicontinuousOn T s) (hTc : ∀ x ∈ s, IsCompact (T x)) :
    UpperHemicontinuousOn (parametricArgmin T f) (s ×ˢ u) := by
  rw [parametricArgmin_eq_pseudocontinuousArgmin]
  have hf_hat : IsPseudocontinuous (fun r : (X × Z) × Y ↦ f (r.2, r.1.2)) :=
    hf.comp_continuous (continuous_snd.prodMk (continuous_snd.comp continuous_fst))
  have hTu_hat : UpperHemicontinuousOn (fun q : X × Z ↦ T q.1) (s ×ˢ u) :=
    hTu.comp continuous_fst.continuousOn (fun _ hq ↦ hq.1)
  have hTl_hat : LowerHemicontinuousOn (fun q : X × Z ↦ T q.1) (s ×ˢ u) :=
    hTl.comp continuous_fst.continuousOn (fun _ hq ↦ hq.1)
  exact upperHemicontinuousOn_pseudocontinuousArgmin hf_hat hTu_hat hTl_hat
    (fun _ hq ↦ hTc _ hq.1)

/-- Global upper hemicontinuity of `parametricArgmin T f` when `f : Y × Z → ℝ` is
pseudo-continuous and `T` is globally upper and lower hemicontinuous with compact values. -/
theorem upperHemicontinuous_parametricArgmin {X Y Z : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {T : X → Set Y} {f : Y × Z → ℝ}
    (hf : IsPseudocontinuous f) (hTu : UpperHemicontinuous T)
    (hTl : LowerHemicontinuous T) (hTc : ∀ x, IsCompact (T x)) :
    UpperHemicontinuous (parametricArgmin T f) := by
  rw [← upperHemicontinuousOn_univ_iff, ← Set.univ_prod_univ]
  exact upperHemicontinuousOn_parametricArgmin hf
    (hTu.upperHemicontinuousOn Set.univ) (hTl.lowerHemicontinuousOn Set.univ) (fun x _ ↦ hTc x)

/-- Parametric pseudo-continuous Berge minimum theorem: if `f : Y × Z → ℝ` is pseudo-continuous
and `T : X → Set Y` is upper and lower hemicontinuous with nonempty compact values, then
`parametricArgmin T f` is globally upper hemicontinuous with nonempty compact values. -/
theorem applyBerge {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] {T : X → Set Y} {f : Y × Z → ℝ}
    (hf : IsPseudocontinuous f) (hTu : UpperHemicontinuous T)
    (hTl : LowerHemicontinuous T) (hTc : ∀ x, IsCompact (T x))
    (hTn : ∀ x, (T x).Nonempty) :
    UpperHemicontinuous (parametricArgmin T f) ∧
      (∀ q, IsCompact (parametricArgmin T f q)) ∧
      ∀ q, (parametricArgmin T f q).Nonempty :=
  ⟨upperHemicontinuous_parametricArgmin hf hTu hTl hTc,
    fun q ↦ isCompact_parametricArgmin hf (hTc q.1),
    fun q ↦ nonempty_parametricArgmin hf (hTc q.1) (hTn q.1)⟩

end ParametricBerge

/-! ### 2. Projected Solution Existence on Compact Convex Strategy Sets -/

section ExistenceHelpers

private lemma isClosed_subspace_graph_pi_of_upperHemicontinuousOn_of_isCompact
    {N X : Type*} {E : N → Type*}
    [TopologicalSpace X] [∀ ν, TopologicalSpace (E ν)] [∀ ν, T2Space (E ν)]
    {s : Set X} {t : ∀ ν, Set (E ν)} {F : ∀ ν, X → Set (E ν)}
    (hF : ∀ ν, UpperHemicontinuousOn (F ν) s)
    (hcpt : ∀ ν, ∀ x ∈ s, IsCompact (F ν x)) :
    IsClosed {q : ↥s × ↥(Set.pi Set.univ t) |
      (q.2 : ∀ ν, E ν) ∈ Set.pi Set.univ (fun ν ↦ F ν (q.1 : X))} := by
  have heq : {q : ↥s × ↥(Set.pi Set.univ t) |
      (q.2 : ∀ ν, E ν) ∈ Set.pi Set.univ (fun ν ↦ F ν (q.1 : X))} =
      ⋂ ν : N, (fun q : ↥s × ↥(Set.pi Set.univ t) ↦
        (q.1, (⟨q.2.1 ν, q.2.2 ν (Set.mem_univ ν)⟩ : ↥(t ν)))) ⁻¹'
          {r : ↥s × ↥(t ν) | (r.2 : E ν) ∈ F ν (r.1 : X)} := by
    ext q
    simp
  rw [heq]
  refine isClosed_iInter fun ν ↦ ?_
  refine (isClosed_subspace_graph_of_upperHemicontinuousOn_of_isCompact
    (hF ν) (hcpt ν)).preimage ?_
  exact continuous_fst.prodMk
    (((continuous_apply ν).comp (continuous_subtype_val.comp continuous_snd)).subtype_mk
      fun q ↦ Set.mem_pi.mp q.2.2 ν (Set.mem_univ ν))

private lemma upperHemicontinuousOn_pi_of_isCompact
    {N X : Type*} {E : N → Type*}
    [TopologicalSpace X] [∀ ν, TopologicalSpace (E ν)] [∀ ν, T2Space (E ν)]
    {s : Set X} {t : ∀ ν, Set (E ν)} {F : ∀ ν, X → Set (E ν)}
    (ht_cpt : IsCompact (Set.pi Set.univ t))
    (hF_uhc : ∀ ν, UpperHemicontinuousOn (F ν) s)
    (hF_cpt : ∀ ν, ∀ x ∈ s, IsCompact (F ν x))
    (hF_sub : ∀ ν, ∀ x ∈ s, F ν x ⊆ t ν) :
    UpperHemicontinuousOn (fun x ↦ Set.pi Set.univ (fun ν ↦ F ν x)) s :=
  upperHemicontinuousOn_of_isClosed_subspace_graph ht_cpt
    (fun x hx ↦ Set.pi_mono fun ν _ ↦ hF_sub ν x hx)
    (isClosed_subspace_graph_pi_of_upperHemicontinuousOn_of_isCompact hF_uhc hF_cpt)

end ExistenceHelpers

section CompactExistence

/-- Existence of projected solutions on compact convex strategy sets for any real seminorm `p`:
if each player's strategy set `K ν` is convex, compact, and nonempty, each constraint
correspondence `X ν` is upper and lower hemicontinuous on `Set.pi Set.univ K` with convex,
compact, and nonempty values, and each loss function `θ ν` is pseudo-continuous and unilaterally
quasiconvex on `ℝ`, then `psgnepSet p K X θ` is nonempty. -/
theorem nonempty_psgnepSet_of_isCompact {N : Type*} [Finite N] {E : N → Type*}
    [∀ ν, NormedAddCommGroup (E ν)] [∀ ν, NormedSpace ℝ (E ν)] [∀ ν, FiniteDimensional ℝ (E ν)]
    (p : Seminorm ℝ (∀ ν, E ν)) {K : ∀ ν, Set (E ν)}
    {X : ∀ ν, (∀ μ, E μ) → Set (E ν)} {θ : N → (∀ μ, E μ) → ℝ}
    (hK_conv : ∀ ν, Convex ℝ (K ν)) (hK_cpt : ∀ ν, IsCompact (K ν))
    (hK_ne : ∀ ν, (K ν).Nonempty)
    (hX_uhc : ∀ ν, UpperHemicontinuousOn (X ν) (Set.pi Set.univ K))
    (hX_lhc : ∀ ν, LowerHemicontinuousOn (X ν) (Set.pi Set.univ K))
    (hX_conv : ∀ ν, ∀ x ∈ Set.pi Set.univ K, Convex ℝ (X ν x))
    (hX_cpt : ∀ ν, ∀ x ∈ Set.pi Set.univ K, IsCompact (X ν x))
    (hX_ne : ∀ ν, ∀ x ∈ Set.pi Set.univ K, (X ν x).Nonempty)
    (hθ_pc : ∀ ν, IsPseudocontinuous (θ ν))
    (hθ_qc : ∀ ν (x : ∀ μ, E μ), QuasiconvexOn ℝ Set.univ (fun z ↦ θ ν (updateStrategy x ν z))) :
    (psgnepSet p K X θ).Nonempty := by
  let _ : Fintype N := Fintype.ofFinite N
  let Kprod : Set (∀ ν, E ν) := Set.pi Set.univ K
  have hKprod_ne : Kprod.Nonempty := Set.univ_pi_nonempty_iff.mpr hK_ne
  have hKprod_cpt : IsCompact Kprod := isCompact_univ_pi hK_cpt
  have hKprod_conv : Convex ℝ Kprod := convex_pi fun ν _ ↦ hK_conv ν
  let D : ∀ ν, Set (E ν) := fun ν ↦ convexHull ℝ (⋃ x ∈ Kprod, X ν x)
  have hD_ne : ∀ ν, (D ν).Nonempty := fun ν ↦ by
    obtain ⟨x₀, hx₀⟩ := hKprod_ne
    obtain ⟨z₀, hz₀⟩ := hX_ne ν x₀ hx₀
    exact ⟨z₀, subset_convexHull ℝ _ (Set.mem_biUnion hx₀ hz₀)⟩
  have hD_cpt : ∀ ν, IsCompact (D ν) := fun ν ↦
    (hKprod_cpt.biUnion_of_upperHemicontinuousOn (hX_uhc ν) (hX_cpt ν)).convexHull
  have hD_conv : ∀ ν, Convex ℝ (D ν) := fun ν ↦ convex_convexHull ℝ _
  let Dprod : Set (∀ ν, E ν) := Set.pi Set.univ D
  have hDprod_ne : Dprod.Nonempty := Set.univ_pi_nonempty_iff.mpr hD_ne
  have hDprod_cpt : IsCompact Dprod := isCompact_univ_pi hD_cpt
  have hDprod_conv : Convex ℝ Dprod := convex_pi fun ν _ ↦ hD_conv ν
  let f : ∀ ν, E ν × (∀ μ, E μ) → ℝ := fun ν q ↦ θ ν (updateStrategy q.2 ν q.1)
  have hf_pc : ∀ ν, IsPseudocontinuous (f ν) := fun ν ↦
    (hθ_pc ν).comp_continuous (continuous_swap_updateStrategy ν)
  let Mν : ∀ ν, (∀ μ, E μ) × (∀ μ, E μ) → Set (E ν) := fun ν ↦ parametricArgmin (X ν) (f ν)
  let M : (∀ μ, E μ) × (∀ μ, E μ) → Set (∀ μ, E μ) := fun q ↦ Set.pi Set.univ (fun ν ↦ Mν ν q)
  have hMν_uhc : ∀ ν, UpperHemicontinuousOn (Mν ν) (Kprod ×ˢ Dprod) := fun ν ↦
    upperHemicontinuousOn_parametricArgmin (hf_pc ν) (hX_uhc ν) (hX_lhc ν) (hX_cpt ν)
  have hMν_cpt : ∀ ν, ∀ q ∈ Kprod ×ˢ Dprod, IsCompact (Mν ν q) := fun ν q hq ↦
    isCompact_parametricArgmin (hf_pc ν) (hX_cpt ν q.1 hq.1)
  have hMν_sub : ∀ ν, ∀ q ∈ Kprod ×ˢ Dprod, Mν ν q ⊆ D ν := fun ν q hq ↦
    (parametricArgmin_subset (X ν) (f ν) q).trans
      ((Set.subset_biUnion_of_mem (u := fun x ↦ X ν x) hq.1).trans (subset_convexHull ℝ _))
  have hM_uhc : UpperHemicontinuousOn M (Kprod ×ˢ Dprod) :=
    upperHemicontinuousOn_pi_of_isCompact hDprod_cpt hMν_uhc hMν_cpt hMν_sub
  have hM_closed : ∀ q ∈ Kprod ×ˢ Dprod, IsClosed (M q) := fun q hq ↦
    isClosed_set_pi fun ν _ ↦ (hMν_cpt ν q hq).isClosed
  have hM_ne : ∀ q ∈ Kprod ×ˢ Dprod, (M q).Nonempty := fun q hq ↦
    Set.univ_pi_nonempty_iff.mpr fun ν ↦
      nonempty_parametricArgmin (hf_pc ν) (hX_cpt ν q.1 hq.1) (hX_ne ν q.1 hq.1)
  have hM_conv : ∀ q ∈ Kprod ×ˢ Dprod, Convex ℝ (M q) := fun q hq ↦
    convex_pi fun ν _ ↦ convex_parametricArgmin
      (Convex.quasiconvexOn_restrict (hθ_qc ν q.2) (Set.subset_univ _) (hX_conv ν q.1 hq.1))
  have hM_sub : ∀ q ∈ Kprod ×ˢ Dprod, M q ⊆ Dprod := fun q hq ↦
    Set.pi_mono fun ν _ ↦ hMν_sub ν q hq
  obtain ⟨xHat, _, yHat, _, hxHat_proj, hyHat_M⟩ := exists_coupled_kakutani_fixedPt
    hKprod_ne hKprod_cpt hKprod_conv hDprod_ne hDprod_cpt hDprod_conv
    (p.upperHemicontinuousOn_projSet_of_isCompact hKprod_cpt)
    (fun y _ ↦ p.isClosed_projSet_of_isClosed hKprod_cpt.isClosed y)
    (fun y _ ↦ p.nonempty_projSet_of_isCompact hKprod_ne hKprod_cpt y)
    (fun y _ ↦ p.convex_projSet hKprod_conv y)
    (fun y _ ↦ p.projSet_subset Kprod y)
    hM_uhc hM_closed hM_ne hM_conv hM_sub
  refine ⟨xHat, mem_psgnepSet_iff_exists_nepSet.mpr ⟨yHat, hxHat_proj, ?_⟩⟩
  rw [mem_nepSet_iff]
  refine ⟨fun ν _ ↦ (mem_parametricArgmin_iff.mp (hyHat_M ν (Set.mem_univ ν))).1,
    fun ν w hw ↦ ?_⟩
  have hmin := (mem_parametricArgmin_iff.mp (hyHat_M ν (Set.mem_univ ν))).2 w hw
  dsimp only [f] at hmin
  simpa only [updateStrategy_eq_self] using hmin

/-- Specialization of `GameTheory.nonempty_psgnepSet_of_isCompact` to finite products of
`EuclideanSpace ℝ (Fin (n ν))`. -/
theorem nonempty_psgnepSet_euclideanSpace_of_isCompact {N : Type*} [Finite N] (n : N → ℕ)
    (p : Seminorm ℝ (∀ ν, EuclideanSpace ℝ (Fin (n ν))))
    {K : ∀ ν, Set (EuclideanSpace ℝ (Fin (n ν)))}
    {X : ∀ ν, (∀ μ, EuclideanSpace ℝ (Fin (n μ))) → Set (EuclideanSpace ℝ (Fin (n ν)))}
    {θ : N → (∀ μ, EuclideanSpace ℝ (Fin (n μ))) → ℝ}
    (hK_conv : ∀ ν, Convex ℝ (K ν)) (hK_cpt : ∀ ν, IsCompact (K ν))
    (hK_ne : ∀ ν, (K ν).Nonempty)
    (hX_uhc : ∀ ν, UpperHemicontinuousOn (X ν) (Set.pi Set.univ K))
    (hX_lhc : ∀ ν, LowerHemicontinuousOn (X ν) (Set.pi Set.univ K))
    (hX_conv : ∀ ν, ∀ x ∈ Set.pi Set.univ K, Convex ℝ (X ν x))
    (hX_cpt : ∀ ν, ∀ x ∈ Set.pi Set.univ K, IsCompact (X ν x))
    (hX_ne : ∀ ν, ∀ x ∈ Set.pi Set.univ K, (X ν x).Nonempty)
    (hθ_pc : ∀ ν, IsPseudocontinuous (θ ν))
    (hθ_qc : ∀ ν (x : ∀ μ, EuclideanSpace ℝ (Fin (n μ))),
      QuasiconvexOn ℝ Set.univ (fun z ↦ θ ν (updateStrategy x ν z))) :
    (psgnepSet p K X θ).Nonempty :=
  nonempty_psgnepSet_of_isCompact p hK_conv hK_cpt hK_ne hX_uhc hX_lhc hX_conv hX_cpt hX_ne
    hθ_pc hθ_qc

universe u in
/-- Proof of the shared universally quantified existence statement
`GameTheory.CompactProjectedSolutionExistence.{u}` via
`GameTheory.nonempty_psgnepSet_of_isCompact`. -/
theorem compactProjectedSolutionExistence : CompactProjectedSolutionExistence.{u} := by
  rw [compactProjectedSolutionExistence_def]
  intro N _ _ E _ _ _ p _ K X θ hK_conv hK_cpt hK_ne hX_uhc hX_lhc hX_conv hX_cpt hX_ne
    hθ_pc hθ_qc
  exact nonempty_psgnepSet_of_isCompact p hK_conv hK_cpt hK_ne hX_uhc hX_lhc hX_conv hX_cpt
    hX_ne hθ_pc hθ_qc

end CompactExistence

/-! ### 3. Arrow–Debreu Generalized Nash Equilibrium Existence under Pseudo-Continuity -/

section ArrowDebreuGNEP

/-- Existence of classical generalized Nash equilibria under compact convex strategy sets,
continuous compact-convex-nonempty self-map constraints (`X ν x ⊆ K ν`), and pseudo-continuous
unilaterally quasiconvex loss functions. -/
theorem nonempty_gnepSet_of_isCompact {N : Type*} [Finite N] {E : N → Type*}
    [∀ ν, NormedAddCommGroup (E ν)] [∀ ν, NormedSpace ℝ (E ν)] [∀ ν, FiniteDimensional ℝ (E ν)]
    {K : ∀ ν, Set (E ν)} {X : ∀ ν, (∀ μ, E μ) → Set (E ν)} {θ : N → (∀ μ, E μ) → ℝ}
    (hK_conv : ∀ ν, Convex ℝ (K ν)) (hK_cpt : ∀ ν, IsCompact (K ν))
    (hK_ne : ∀ ν, (K ν).Nonempty)
    (hX_sub : ∀ ν, ∀ x ∈ Set.pi Set.univ K, X ν x ⊆ K ν)
    (hX_uhc : ∀ ν, UpperHemicontinuousOn (X ν) (Set.pi Set.univ K))
    (hX_lhc : ∀ ν, LowerHemicontinuousOn (X ν) (Set.pi Set.univ K))
    (hX_conv : ∀ ν, ∀ x ∈ Set.pi Set.univ K, Convex ℝ (X ν x))
    (hX_cpt : ∀ ν, ∀ x ∈ Set.pi Set.univ K, IsCompact (X ν x))
    (hX_ne : ∀ ν, ∀ x ∈ Set.pi Set.univ K, (X ν x).Nonempty)
    (hθ_pc : ∀ ν, IsPseudocontinuous (θ ν))
    (hθ_qc : ∀ ν (x : ∀ μ, E μ), QuasiconvexOn ℝ Set.univ (fun z ↦ θ ν (updateStrategy x ν z))) :
    (gnepSet K X θ).Nonempty := by
  let _ : Fintype N := Fintype.ofFinite N
  have heq : psgnepSet (normSeminorm ℝ (∀ ν, E ν)) K X θ = gnepSet K X θ :=
    psgnepSet_eq_gnepSet_of_subset (fun _ hv ↦ norm_eq_zero.mp hv) hX_sub
  rw [← heq]
  exact nonempty_psgnepSet_of_isCompact (normSeminorm ℝ (∀ ν, E ν))
    hK_conv hK_cpt hK_ne hX_uhc hX_lhc hX_conv hX_cpt hX_ne hθ_pc hθ_qc

universe u in
/-- Proof of the shared universally quantified existence statement
`GameTheory.ArrowDebreuPseudocontinuousGNEP.{u}` via `GameTheory.nonempty_gnepSet_of_isCompact`. -/
theorem arrowDebreuPseudocontinuousGNEP : ArrowDebreuPseudocontinuousGNEP.{u} := by
  rw [arrowDebreuPseudocontinuousGNEP_def]
  intro N _ _ E _ _ _ K X θ hK_conv hK_cpt hK_ne hX_sub hX_uhc hX_lhc hX_conv hX_cpt hX_ne
    hθ_pc hθ_qc
  exact nonempty_gnepSet_of_isCompact hK_conv hK_cpt hK_ne hX_sub hX_uhc hX_lhc hX_conv
    hX_cpt hX_ne hθ_pc hθ_qc

end ArrowDebreuGNEP

/-! ### 4. Two-Player Non-Self-Map Example and Strict Inclusion -/

section IntervalHemicontinuityHelpers

private lemma upperHemicontinuous_Icc_prod :
    UpperHemicontinuous (fun p : ℝ × ℝ ↦ Set.Icc p.1 p.2) := by
  rw [upperHemicontinuous_iff_forall_isOpen]
  rintro ⟨a, b⟩ U hUo hsub
  by_cases hab : a ≤ b
  · obtain ⟨δ₁, hδ₁, hball₁⟩ := Metric.isOpen_iff.mp hUo a (hsub ⟨le_rfl, hab⟩)
    obtain ⟨δ₂, hδ₂, hball₂⟩ := Metric.isOpen_iff.mp hUo b (hsub ⟨hab, le_rfl⟩)
    let δ : ℝ := min δ₁ δ₂
    have hδ : 0 < δ := lt_min hδ₁ hδ₂
    have hnhds : Metric.ball a δ ×ˢ Metric.ball b δ ∈ 𝓝 (a, b) :=
      mem_nhds_prod_iff.mpr
        ⟨Metric.ball a δ, Metric.ball_mem_nhds a hδ, Metric.ball b δ, Metric.ball_mem_nhds b hδ,
          Subset.rfl⟩
    refine Filter.mem_of_superset hnhds ?_
    rintro ⟨a', b'⟩ ⟨ha', hb'⟩ z ⟨hza', hzb'⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_sub_lt_iff] at ha' hb'
    by_cases hza : z < a
    · refine hball₁ (Metric.mem_ball.mpr ?_)
      rw [Real.dist_eq, abs_sub_lt_iff]
      exact ⟨by linarith, by linarith [ha'.2, min_le_left δ₁ δ₂]⟩
    · by_cases hbz : b < z
      · refine hball₂ (Metric.mem_ball.mpr ?_)
        rw [Real.dist_eq, abs_sub_lt_iff]
        exact ⟨by linarith [hb'.1, min_le_right δ₁ δ₂], by linarith⟩
      · exact hsub ⟨not_lt.mp hza, not_lt.mp hbz⟩
  · have hlt : b < a := not_le.mp hab
    set δ : ℝ := (a - b) / 2
    have hδ : 0 < δ := by dsimp only [δ]; linarith
    have hnhds : Metric.ball a δ ×ˢ Metric.ball b δ ∈ 𝓝 (a, b) :=
      mem_nhds_prod_iff.mpr
        ⟨Metric.ball a δ, Metric.ball_mem_nhds a hδ, Metric.ball b δ, Metric.ball_mem_nhds b hδ,
          Subset.rfl⟩
    refine Filter.mem_of_superset hnhds ?_
    rintro ⟨a', b'⟩ ⟨ha', hb'⟩ z ⟨hza', hzb'⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_sub_lt_iff] at ha' hb'
    dsimp only [δ] at ha' hb'
    dsimp only at ha' hb' hza' hzb'
    exfalso
    linarith

private lemma upperHemicontinuousOn_Icc {X : Type*} [TopologicalSpace X] {s : Set X}
    {a b : X → ℝ} (ha : ContinuousOn a s) (hb : ContinuousOn b s) :
    UpperHemicontinuousOn (fun x ↦ Set.Icc (a x) (b x)) s :=
  (upperHemicontinuous_Icc_prod.upperHemicontinuousOn Set.univ).comp
    (ha.prodMk hb) (fun _ _ ↦ Set.mem_univ _)

private lemma lowerHemicontinuousOn_Icc {X : Type*} [TopologicalSpace X] {s : Set X}
    {a b : X → ℝ} (ha : ContinuousOn a s) (hb : ContinuousOn b s)
    (hle : ∀ x ∈ s, a x ≤ b x) :
    LowerHemicontinuousOn (fun x ↦ Set.Icc (a x) (b x)) s := by
  intro x hx U ⟨hUo, z, hzIcc, hzU⟩
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hUo z hzU
  have ha_lt : ∀ᶠ x' in 𝓝[s] x, a x' < z + ε :=
    (ha x hx).eventually (gt_mem_nhds (by linarith [hzIcc.1]))
  have hb_gt : ∀ᶠ x' in 𝓝[s] x, z - ε < b x' :=
    (hb x hx).eventually (lt_mem_nhds (by linarith [hzIcc.2]))
  filter_upwards [ha_lt, hb_gt, self_mem_nhdsWithin] with x' hax' hbx' hx's
  refine ⟨hUo, max (a x') (min (b x') z), ⟨le_max_left _ _,
    max_le (hle x' hx's) (min_le_left _ _)⟩, hball ?_⟩
  rw [Metric.mem_ball, Real.dist_eq, abs_sub_lt_iff]
  have h1 : z - ε < max (a x') (min (b x') z) :=
    lt_max_of_lt_right (lt_min hbx' (by linarith))
  have h2 : max (a x') (min (b x') z) < z + ε :=
    max_lt hax' ((min_le_right _ _).trans_lt (by linarith))
  exact ⟨by linarith, by linarith⟩

private lemma cube_le_cube_iff {a b : ℝ} : a ^ 3 ≤ b ^ 3 ↔ a ≤ b := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · by_contra hgt
    have hlt : b < a := not_le.mp hgt
    have hsq_pos : 0 < (a - b) ^ 2 := sq_pos_of_pos (sub_pos.mpr hlt)
    have hpos : 0 < a ^ 2 + a * b + b ^ 2 := by nlinarith [sq_nonneg (a + b)]
    have hdiff : (a - b) * (a ^ 2 + a * b + b ^ 2) = a ^ 3 - b ^ 3 := by ring
    have hprod : 0 < (a - b) * (a ^ 2 + a * b + b ^ 2) := mul_pos (sub_pos.mpr hlt) hpos
    linarith
  · have hnonneg : 0 ≤ a ^ 2 + a * b + b ^ 2 := by nlinarith [sq_nonneg (a + b)]
    have hdiff : (b - a) * (a ^ 2 + a * b + b ^ 2) = b ^ 3 - a ^ 3 := by ring
    nlinarith [mul_nonneg (sub_nonneg.mpr h) hnonneg]

end IntervalHemicontinuityHelpers

section Example34

/-- Strategy set `K ν = [0, 1]` for each player `ν : Fin 2` in the non-self-map example. -/
def example34StrategySet (_ : Fin 2) : Set ℝ := Set.Icc 0 1

/-- Definitional unfolding of `GameTheory.example34StrategySet`. -/
theorem example34StrategySet_def (ν : Fin 2) :
    example34StrategySet ν = Set.Icc 0 1 :=
  rfl

/-- Evaluation formula for `GameTheory.example34StrategySet`. -/
@[simp, grind =]
theorem example34StrategySet_apply (ν : Fin 2) :
    example34StrategySet ν = Set.Icc 0 1 :=
  rfl

/-- Coupled constraint correspondence for player `ν : Fin 2` at profile `x : Fin 2 → ℝ`,
mapping `0` to `[x 0 + 1, x 1 + 2]` and `1` to `[x 1 + 1, x 0 + 2]`. -/
def example34Constraint (ν : Fin 2) (x : Fin 2 → ℝ) : Set ℝ :=
  if ν = 0 then Set.Icc (x 0 + 1) (x 1 + 2) else Set.Icc (x 1 + 1) (x 0 + 2)

/-- Definitional unfolding of `GameTheory.example34Constraint`. -/
theorem example34Constraint_def (ν : Fin 2) (x : Fin 2 → ℝ) :
    example34Constraint ν x =
      if ν = 0 then Set.Icc (x 0 + 1) (x 1 + 2) else Set.Icc (x 1 + 1) (x 0 + 2) :=
  rfl

/-- Coordinate evaluation of `GameTheory.example34Constraint` for player `0`. -/
@[simp, grind =]
theorem example34Constraint_zero (x : Fin 2 → ℝ) :
    example34Constraint 0 x = Set.Icc (x 0 + 1) (x 1 + 2) :=
  rfl

/-- Coordinate evaluation of `GameTheory.example34Constraint` for player `1`. -/
@[simp, grind =]
theorem example34Constraint_one (x : Fin 2 → ℝ) :
    example34Constraint 1 x = Set.Icc (x 1 + 1) (x 0 + 2) := by
  simp [example34Constraint_def]

/-- Loss function for player `ν : Fin 2` in the non-self-map example: `x 0 ^ 3 - x 1` for
player `0` and `x 0 + x 1 ^ 3` for player `1`. -/
def example34Loss (ν : Fin 2) (x : Fin 2 → ℝ) : ℝ :=
  if ν = 0 then (x 0) ^ 3 - x 1 else x 0 + (x 1) ^ 3

/-- Definitional unfolding of `GameTheory.example34Loss`. -/
theorem example34Loss_def (ν : Fin 2) (x : Fin 2 → ℝ) :
    example34Loss ν x = if ν = 0 then (x 0) ^ 3 - x 1 else x 0 + (x 1) ^ 3 :=
  rfl

/-- Coordinate evaluation of `GameTheory.example34Loss` for player `0`. -/
@[simp, grind =]
theorem example34Loss_zero (x : Fin 2 → ℝ) :
    example34Loss 0 x = (x 0) ^ 3 - x 1 :=
  rfl

/-- Coordinate evaluation of `GameTheory.example34Loss` for player `1`. -/
@[simp, grind =]
theorem example34Loss_one (x : Fin 2 → ℝ) :
    example34Loss 1 x = x 0 + (x 1) ^ 3 := by
  simp [example34Loss_def]

/-- The joint constraint correspondence `jointConstraint example34Constraint` does not map
`[0, 1]^2` into itself. -/
theorem not_subset_example34JointConstraint :
    ¬ ∀ x ∈ Set.pi Set.univ example34StrategySet,
      jointConstraint example34Constraint x ⊆ Set.pi Set.univ example34StrategySet := by
  intro hsub
  have h0 : (fun _ : Fin 2 ↦ (0 : ℝ)) ∈ Set.pi Set.univ example34StrategySet := by
    intro _ _
    simp [Set.mem_Icc]
  have h1 : (fun _ : Fin 2 ↦ (1.5 : ℝ)) ∈ jointConstraint example34Constraint 0 := by
    rw [mem_jointConstraint_iff]
    intro ν
    fin_cases ν <;> simp <;> norm_num
  have hmem := hsub 0 h0 h1 0 (Set.mem_univ 0)
  simp only [example34StrategySet_apply, Set.mem_Icc] at hmem
  norm_num at hmem

/-- The joint constraint correspondence `jointConstraint example34Constraint` has no fixed points
on `[0, 1]^2`. -/
theorem not_exists_fixedPt_example34JointConstraint :
    ¬ ∃ x ∈ Set.pi Set.univ example34StrategySet,
      x ∈ jointConstraint example34Constraint x := by
  rintro ⟨x, _, hx⟩
  rw [mem_jointConstraint_iff] at hx
  have hx0 := hx 0
  simp only [example34Constraint_zero, Set.mem_Icc] at hx0
  linarith

/-- For ANY pair of player loss functions `θ : Fin 2 → (Fin 2 → ℝ) → ℝ`, the classical GNEP
set `gnepSet example34StrategySet example34Constraint θ` is empty. -/
theorem example34_gnepSet_eq_empty (θ : Fin 2 → (Fin 2 → ℝ) → ℝ) :
    gnepSet example34StrategySet example34Constraint θ = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  intro x hx
  exact not_exists_fixedPt_example34JointConstraint
    ⟨x, mem_pi_of_mem_gnepSet hx, mem_jointConstraint_of_mem_gnepSet hx⟩

/-- Witness confirming the subscript discrepancy in the printed formula for `M_1(x, y)`: at
`(x, y) = (1, 0) ∈ [0, 1]^2`, using `θ_2(w, y)` on the right-hand side makes the minimizer set
empty rather than `{2}`. -/
theorem example34_literal_printed_M1_one_zero_eq_empty :
    {z ∈ Set.Icc ((1 : ℝ) + 1) ((0 : ℝ) + 2) |
      ∀ w ∈ Set.Icc ((1 : ℝ) + 1) ((0 : ℝ) + 2),
        example34Loss 0 ![z, 0] ≤ example34Loss 1 ![w, 0]} = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  rintro z ⟨hz, hmin⟩
  have hz_eq : z = 2 := le_antisymm (by linarith [hz.2]) (by linarith [hz.1])
  have h2 := hmin 2 ⟨by norm_num, by norm_num⟩
  simp only [example34Loss_zero, example34Loss_one, Matrix.cons_val_zero,
    Matrix.cons_val_one] at h2
  rw [hz_eq] at h2
  norm_num at h2

/-- Best-response formula for player `0` in the two-player non-self-map example on `[0, 1]^2`:
the unique minimizer of `z ↦ θ_1(z, x 1)` over `[x 0 + 1, x 1 + 2]` is `x 0 + 1`. -/
theorem example34_bestResponse_zero_eq_singleton {x : Fin 2 → ℝ}
    (hx : x ∈ Set.pi Set.univ example34StrategySet) :
    {z ∈ example34Constraint 0 x |
      ∀ w ∈ example34Constraint 0 x, example34Loss 0 ![z, x 1] ≤ example34Loss 0 ![w, x 1]} =
      {x 0 + 1} := by
  have hx0 : x 0 ∈ Set.Icc (0 : ℝ) 1 := hx 0 (Set.mem_univ 0)
  have hx1 : x 1 ∈ Set.Icc (0 : ℝ) 1 := hx 1 (Set.mem_univ 1)
  ext z
  simp only [example34Constraint_zero, Set.mem_ofPred_eq, Set.mem_Icc, example34Loss_zero,
    Matrix.cons_val_zero, Matrix.cons_val_one, sub_le_sub_iff_right, cube_le_cube_iff,
    Set.mem_singleton_iff]
  refine ⟨fun ⟨hz, hmin⟩ ↦ ?_, ?_⟩
  · exact le_antisymm (hmin (x 0 + 1) ⟨le_rfl, by linarith [hx0.2, hx1.1]⟩) hz.1
  · rintro rfl
    exact ⟨⟨le_rfl, by linarith [hx0.2, hx1.1]⟩, fun w hw ↦ hw.1⟩

/-- Best-response formula for player `1` in the two-player non-self-map example on `[0, 1]^2`:
the unique minimizer of `z ↦ θ_2(x 0, z)` over `[x 1 + 1, x 0 + 2]` is `x 1 + 1`. -/
theorem example34_bestResponse_one_eq_singleton {x : Fin 2 → ℝ}
    (hx : x ∈ Set.pi Set.univ example34StrategySet) :
    {z ∈ example34Constraint 1 x |
      ∀ w ∈ example34Constraint 1 x, example34Loss 1 ![x 0, z] ≤ example34Loss 1 ![x 0, w]} =
      {x 1 + 1} := by
  have hx0 : x 0 ∈ Set.Icc (0 : ℝ) 1 := hx 0 (Set.mem_univ 0)
  have hx1 : x 1 ∈ Set.Icc (0 : ℝ) 1 := hx 1 (Set.mem_univ 1)
  ext z
  simp only [example34Constraint_one, Set.mem_ofPred_eq, Set.mem_Icc, example34Loss_one,
    Matrix.cons_val_zero, Matrix.cons_val_one, add_le_add_iff_left, cube_le_cube_iff,
    Set.mem_singleton_iff]
  refine ⟨fun ⟨hz, hmin⟩ ↦ ?_, ?_⟩
  · exact le_antisymm (hmin (x 1 + 1) ⟨le_rfl, by linarith [hx0.1, hx1.2]⟩) hz.1
  · rintro rfl
    exact ⟨⟨le_rfl, by linarith [hx0.1, hx1.2]⟩, fun w hw ↦ hw.1⟩

private lemma isPseudocontinuous_example34Loss (ν : Fin 2) :
    IsPseudocontinuous (example34Loss ν) := by
  refine Continuous.isPseudocontinuous ?_
  fin_cases ν
  · simp only [Fin.zero_eta, Fin.isValue]
    have heq : example34Loss 0 = fun x : Fin 2 → ℝ ↦ (x 0) ^ 3 - x 1 :=
      funext example34Loss_zero
    rw [heq]
    exact ((continuous_apply 0).pow 3).sub (continuous_apply 1)
  · simp only [Fin.mk_one, Fin.isValue]
    have heq : example34Loss 1 = fun x : Fin 2 → ℝ ↦ x 0 + (x 1) ^ 3 :=
      funext example34Loss_one
    rw [heq]
    exact (continuous_apply 0).add ((continuous_apply 1).pow 3)

private lemma quasiconvexOn_example34Loss (ν : Fin 2) (x : Fin 2 → ℝ) :
    QuasiconvexOn ℝ Set.univ (fun z ↦ example34Loss ν (updateStrategy x ν z)) := by
  have hmono : Monotone (fun z ↦ example34Loss ν (updateStrategy x ν z)) := by
    intro a b hab
    fin_cases ν
    · simp only [Fin.zero_eta, Fin.isValue, example34Loss_zero, updateStrategy_self,
        updateStrategy_of_ne (by decide : (1 : Fin 2) ≠ 0), sub_le_sub_iff_right,
        cube_le_cube_iff]
      exact hab
    · simp only [Fin.mk_one, Fin.isValue, example34Loss_one, updateStrategy_self,
        updateStrategy_of_ne (by decide : (0 : Fin 2) ≠ 1), add_le_add_iff_left,
        cube_le_cube_iff]
      exact hab
  exact (hmono.monotoneOn _).quasiconvexOn convex_univ

/-- Joint intended-domain non-vacuity check: `(example34StrategySet, example34Constraint,
example34Loss)` satisfies every hypothesis of `GameTheory.nonempty_psgnepSet_of_isCompact`
simultaneously. -/
theorem example34_satisfies_compactProjected_hypotheses :
    (∀ ν, Convex ℝ (example34StrategySet ν)) ∧
      (∀ ν, IsCompact (example34StrategySet ν)) ∧
      (∀ ν, (example34StrategySet ν).Nonempty) ∧
      (∀ ν, UpperHemicontinuousOn (example34Constraint ν)
        (Set.pi Set.univ example34StrategySet)) ∧
      (∀ ν, LowerHemicontinuousOn (example34Constraint ν)
        (Set.pi Set.univ example34StrategySet)) ∧
      (∀ ν, ∀ x ∈ Set.pi Set.univ example34StrategySet, Convex ℝ (example34Constraint ν x)) ∧
      (∀ ν, ∀ x ∈ Set.pi Set.univ example34StrategySet, IsCompact (example34Constraint ν x)) ∧
      (∀ ν, ∀ x ∈ Set.pi Set.univ example34StrategySet, (example34Constraint ν x).Nonempty) ∧
      (∀ ν, IsPseudocontinuous (example34Loss ν)) ∧
      (∀ ν (x : Fin 2 → ℝ), QuasiconvexOn ℝ Set.univ
        (fun z ↦ example34Loss ν (updateStrategy x ν z))) := by
  have hle : ∀ ν : Fin 2, ∀ x ∈ Set.pi Set.univ example34StrategySet,
      (if ν = 0 then x 0 + 1 else x 1 + 1) ≤ (if ν = 0 then x 1 + 2 else x 0 + 2) := by
    intro ν x hx
    have hx0 : x 0 ∈ Set.Icc (0 : ℝ) 1 := hx 0 (Set.mem_univ 0)
    have hx1 : x 1 ∈ Set.Icc (0 : ℝ) 1 := hx 1 (Set.mem_univ 1)
    fin_cases ν <;> simp <;> linarith [hx0.1, hx0.2, hx1.1, hx1.2]
  have heq : ∀ ν : Fin 2, example34Constraint ν = fun x : Fin 2 → ℝ ↦
      Set.Icc (if ν = 0 then x 0 + 1 else x 1 + 1)
        (if ν = 0 then x 1 + 2 else x 0 + 2) := by
    intro ν
    ext x y
    fin_cases ν <;> simp [example34Constraint_zero, example34Constraint_one]
  refine ⟨fun _ ↦ convex_Icc 0 1, fun _ ↦ isCompact_Icc,
    fun _ ↦ Set.nonempty_Icc.mpr zero_le_one, fun ν ↦ ?_, fun ν ↦ ?_,
    fun ν _ _ ↦ ?_, fun ν _ _ ↦ ?_, fun ν x hx ↦ ?_,
    isPseudocontinuous_example34Loss, quasiconvexOn_example34Loss⟩
  · rw [heq ν]
    fin_cases ν
    · exact upperHemicontinuousOn_Icc ((continuous_apply 0).add continuous_const).continuousOn
        ((continuous_apply 1).add continuous_const).continuousOn
    · exact upperHemicontinuousOn_Icc ((continuous_apply 1).add continuous_const).continuousOn
        ((continuous_apply 0).add continuous_const).continuousOn
  · rw [heq ν]
    fin_cases ν
    · exact lowerHemicontinuousOn_Icc ((continuous_apply 0).add continuous_const).continuousOn
        ((continuous_apply 1).add continuous_const).continuousOn (hle 0)
    · exact lowerHemicontinuousOn_Icc ((continuous_apply 1).add continuous_const).continuousOn
        ((continuous_apply 0).add continuous_const).continuousOn (hle 1)
  · fin_cases ν <;> simp [convex_Icc]
  · fin_cases ν <;> simp [isCompact_Icc]
  · fin_cases ν
    · simp only [Fin.zero_eta, Fin.isValue, example34Constraint_zero, Set.nonempty_Icc]
      have hx0 := hx 0 (Set.mem_univ 0)
      have hx1 := hx 1 (Set.mem_univ 1)
      simp only [example34StrategySet_apply, Set.mem_Icc] at hx0 hx1
      linarith
    · simp only [Fin.mk_one, Fin.isValue, example34Constraint_one, Set.nonempty_Icc]
      have hx0 := hx 0 (Set.mem_univ 0)
      have hx1 := hx 1 (Set.mem_univ 1)
      simp only [example34StrategySet_apply, Set.mem_Icc] at hx0 hx1
      linarith

/-- Under the Euclidean norm on `Fin 2 → ℝ`, `(1, 1)` is the unique projected solution of the
two-player non-self-map example. -/
theorem example34_psgnepSet_eq_singleton :
    psgnepSet (euclideanProdSeminorm (fun _ : Fin 2 ↦ ℝ))
      example34StrategySet example34Constraint example34Loss = {fun _ ↦ 1} := by
  ext x
  rw [mem_psgnepSet_iff_exists_nepSet, Set.mem_singleton_iff]
  refine ⟨fun ⟨y, hx_proj, hy_nep⟩ ↦ ?_, ?_⟩
  · obtain ⟨hxK, hproj_min⟩ := Seminorm.mem_projSet_iff.mp hx_proj
    obtain ⟨hyX, hy_opt⟩ := mem_nepSet_iff.mp hy_nep
    have hy0_opt : y 0 ∈ {z ∈ example34Constraint 0 x |
        ∀ w ∈ example34Constraint 0 x, example34Loss 0 ![z, x 1] ≤ example34Loss 0 ![w, x 1]} := by
      refine ⟨hyX 0 (Set.mem_univ 0), fun w hw ↦ ?_⟩
      have hmin := hy_opt 0 w hw
      simp only [example34Loss_zero, updateStrategy_self,
        updateStrategy_of_ne (by decide : (1 : Fin 2) ≠ 0), Matrix.cons_val_zero,
        Matrix.cons_val_one, sub_le_sub_iff_right] at hmin ⊢
      exact hmin
    rw [example34_bestResponse_zero_eq_singleton hxK, Set.mem_singleton_iff] at hy0_opt
    have hy1_opt : y 1 ∈ {z ∈ example34Constraint 1 x |
        ∀ w ∈ example34Constraint 1 x, example34Loss 1 ![x 0, z] ≤ example34Loss 1 ![x 0, w]} := by
      refine ⟨hyX 1 (Set.mem_univ 1), fun w hw ↦ ?_⟩
      have hmin := hy_opt 1 w hw
      simp only [example34Loss_one, updateStrategy_self,
        updateStrategy_of_ne (by decide : (0 : Fin 2) ≠ 1), Matrix.cons_val_zero,
        Matrix.cons_val_one, add_le_add_iff_left] at hmin ⊢
      exact hmin
    rw [example34_bestResponse_one_eq_singleton hxK, Set.mem_singleton_iff] at hy1_opt
    have honeK : (fun _ : Fin 2 ↦ (1 : ℝ)) ∈ Set.pi Set.univ example34StrategySet := by
      intro _ _
      simp [Set.mem_Icc]
    have hle := hproj_min (fun _ ↦ 1) honeK
    have hsq : (euclideanProdSeminorm (fun _ : Fin 2 ↦ ℝ) (y - x)) ^ 2 ≤
        (euclideanProdSeminorm (fun _ : Fin 2 ↦ ℝ) (y - fun _ ↦ 1)) ^ 2 :=
      pow_le_pow_left₀ (apply_nonneg _ _) hle 2
    rw [euclideanProdSeminorm_sq, euclideanProdSeminorm_sq, Fin.sum_univ_two,
      Fin.sum_univ_two] at hsq
    simp only [Pi.sub_apply, Real.norm_eq_abs, sq_abs, hy0_opt, hy1_opt] at hsq
    have hx0 := hxK 0 (Set.mem_univ 0)
    have hx1 := hxK 1 (Set.mem_univ 1)
    simp only [example34StrategySet_apply, Set.mem_Icc] at hx0 hx1
    have hx0_sq : (x 0) ^ 2 ≤ 1 := by nlinarith [hx0.1, hx0.2]
    have hx1_sq : (x 1) ^ 2 ≤ 1 := by nlinarith [hx1.1, hx1.2]
    have hx0_eq : x 0 = 1 := by nlinarith [hx0.1, hx0.2, hx0_sq, hx1_sq]
    have hx1_eq : x 1 = 1 := by nlinarith [hx1.1, hx1.2, hx0_sq, hx1_sq]
    ext ν
    fin_cases ν <;> simp [hx0_eq, hx1_eq]
  · rintro rfl
    refine ⟨fun _ ↦ 2, ?_, ?_⟩
    · rw [Seminorm.mem_projSet_iff]
      refine ⟨fun _ _ ↦ by simp [Set.mem_Icc], fun w hw ↦ ?_⟩
      have hw0 := hw 0 (Set.mem_univ 0)
      have hw1 := hw 1 (Set.mem_univ 1)
      simp only [example34StrategySet_apply, Set.mem_Icc] at hw0 hw1
      refine le_of_sq_le_sq ?_ (apply_nonneg _ _)
      rw [euclideanProdSeminorm_sq, euclideanProdSeminorm_sq, Fin.sum_univ_two,
        Fin.sum_univ_two]
      simp only [Pi.sub_apply, Real.norm_eq_abs, sq_abs]
      nlinarith [hw0.2, hw1.2]
    · rw [mem_nepSet_iff]
      refine ⟨fun ν _ ↦ ?_, fun ν w hw ↦ ?_⟩
      · fin_cases ν <;> simp <;> norm_num
      · fin_cases ν
        · simp only [Fin.zero_eta, Fin.isValue, example34Constraint_zero, Set.mem_Icc] at hw
          simp only [Fin.zero_eta, Fin.isValue, example34Loss_zero, updateStrategy_self,
            updateStrategy_of_ne (by decide : (1 : Fin 2) ≠ 0), sub_le_sub_iff_right,
            cube_le_cube_iff]
          linarith [hw.1]
        · simp only [Fin.mk_one, Fin.isValue, example34Constraint_one, Set.mem_Icc] at hw
          simp only [Fin.mk_one, Fin.isValue, example34Loss_one, updateStrategy_self,
            updateStrategy_of_ne (by decide : (0 : Fin 2) ≠ 1), add_le_add_iff_left,
            cube_le_cube_iff]
          linarith [hw.1]

/-- Failure of the converse inclusion to `GameTheory.gnepSet_subset_psgnepSet`: there exist a
Euclidean product seminorm, strategy sets, constraint maps, and loss functions whose projected
solution set is nonempty while its generalized Nash equilibrium set is empty. -/
theorem exists_psgnepSet_not_subset_gnepSet :
    ∃ (p : Seminorm ℝ (Fin 2 → ℝ)) (K : ∀ _ : Fin 2, Set ℝ)
      (X : ∀ _ : Fin 2, (Fin 2 → ℝ) → Set ℝ) (θ : Fin 2 → (Fin 2 → ℝ) → ℝ),
      ¬ psgnepSet p K X θ ⊆ gnepSet K X θ := by
  refine ⟨euclideanProdSeminorm (fun _ : Fin 2 ↦ ℝ), example34StrategySet,
    example34Constraint, example34Loss, ?_⟩
  rw [example34_psgnepSet_eq_singleton, example34_gnepSet_eq_empty]
  simp

end Example34

/-! ### 5. Unbounded Closed-Convex Existence under Unique Continuous Projections -/

section UnboundedExistence

/-- Existence of projected solutions on possibly unbounded strategy sets under any real seminorm
`p` admitting a continuous single-valued projection selector `projK` onto `Set.pi Set.univ K`: if
each `K ν` is nonempty, each `X ν` is upper and lower hemicontinuous on `Set.pi Set.univ K` with
convex, compact, and nonempty values whose union over `Set.pi Set.univ K` is bounded, and each
`θ ν` is pseudo-continuous and unilaterally quasiconvex on `ℝ`, then `psgnepSet p K X θ` is
nonempty. -/
theorem nonempty_psgnepSet_of_unique_continuous_proj {N : Type*} [Finite N] {E : N → Type*}
    [∀ ν, NormedAddCommGroup (E ν)] [∀ ν, NormedSpace ℝ (E ν)] [∀ ν, FiniteDimensional ℝ (E ν)]
    (p : Seminorm ℝ (∀ ν, E ν)) {K : ∀ ν, Set (E ν)}
    {X : ∀ ν, (∀ μ, E μ) → Set (E ν)} {θ : N → (∀ μ, E μ) → ℝ}
    {projK : (∀ ν, E ν) → (∀ ν, E ν)}
    (hproj_cont : Continuous projK)
    (hproj_eq : ∀ y, p.projSet (Set.pi Set.univ K) y = {projK y})
    (hK_ne : ∀ ν, (K ν).Nonempty)
    (hX_uhc : ∀ ν, UpperHemicontinuousOn (X ν) (Set.pi Set.univ K))
    (hX_lhc : ∀ ν, LowerHemicontinuousOn (X ν) (Set.pi Set.univ K))
    (hX_conv : ∀ ν, ∀ x ∈ Set.pi Set.univ K, Convex ℝ (X ν x))
    (hX_cpt : ∀ ν, ∀ x ∈ Set.pi Set.univ K, IsCompact (X ν x))
    (hX_ne : ∀ ν, ∀ x ∈ Set.pi Set.univ K, (X ν x).Nonempty)
    (hX_bdd : ∀ ν, Bornology.IsBounded (⋃ x ∈ Set.pi Set.univ K, X ν x))
    (hθ_pc : ∀ ν, IsPseudocontinuous (θ ν))
    (hθ_qc : ∀ ν (x : ∀ μ, E μ), QuasiconvexOn ℝ Set.univ (fun z ↦ θ ν (updateStrategy x ν z))) :
    (psgnepSet p K X θ).Nonempty := by
  let _ : Fintype N := Fintype.ofFinite N
  let Kprod : Set (∀ ν, E ν) := Set.pi Set.univ K
  have hKprod_ne : Kprod.Nonempty := Set.univ_pi_nonempty_iff.mpr hK_ne
  have hproj_mem_proj : ∀ y, projK y ∈ p.projSet Kprod y := fun y ↦ by
    rw [hproj_eq y]
    exact Set.mem_singleton (projK y)
  have hproj_mem : ∀ y, projK y ∈ Kprod := fun y ↦ p.projSet_subset Kprod y (hproj_mem_proj y)
  let D : ∀ ν, Set (E ν) := fun ν ↦ closure (convexHull ℝ (⋃ x ∈ Kprod, X ν x))
  have hD_ne : ∀ ν, (D ν).Nonempty := fun ν ↦ by
    obtain ⟨x₀, hx₀⟩ := hKprod_ne
    obtain ⟨z₀, hz₀⟩ := hX_ne ν x₀ hx₀
    exact ⟨z₀, subset_closure (subset_convexHull ℝ _ (Set.mem_biUnion hx₀ hz₀))⟩
  have hD_cpt : ∀ ν, IsCompact (D ν) := fun ν ↦
    (isBounded_convexHull.mpr (hX_bdd ν)).isCompact_closure
  have hD_conv : ∀ ν, Convex ℝ (D ν) := fun ν ↦ (convex_convexHull ℝ _).closure
  let Dprod : Set (∀ ν, E ν) := Set.pi Set.univ D
  have hDprod_ne : Dprod.Nonempty := Set.univ_pi_nonempty_iff.mpr hD_ne
  have hDprod_cpt : IsCompact Dprod := isCompact_univ_pi hD_cpt
  have hDprod_conv : Convex ℝ Dprod := convex_pi fun ν _ ↦ hD_conv ν
  let f : ∀ ν, E ν × (∀ μ, E μ) → ℝ := fun ν q ↦ θ ν (updateStrategy q.2 ν q.1)
  have hf_pc : ∀ ν, IsPseudocontinuous (f ν) := fun ν ↦
    (hθ_pc ν).comp_continuous (continuous_swap_updateStrategy ν)
  let Mν : ∀ ν, (∀ μ, E μ) × (∀ μ, E μ) → Set (E ν) := fun ν ↦ parametricArgmin (X ν) (f ν)
  let Sν : ∀ ν, (∀ μ, E μ) → Set (E ν) := fun ν y ↦ Mν ν (projK y, y)
  let S : (∀ μ, E μ) → Set (∀ μ, E μ) := fun y ↦ Set.pi Set.univ (fun ν ↦ Sν ν y)
  have hMν_uhc : ∀ ν, UpperHemicontinuousOn (Mν ν) (Kprod ×ˢ Dprod) := fun ν ↦
    upperHemicontinuousOn_parametricArgmin (hf_pc ν) (hX_uhc ν) (hX_lhc ν) (hX_cpt ν)
  have hSν_uhc : ∀ ν, UpperHemicontinuousOn (Sν ν) Dprod := fun ν ↦
    (hMν_uhc ν).comp (hproj_cont.prodMk continuous_id).continuousOn
      (fun y hy ↦ ⟨hproj_mem y, hy⟩)
  have hSν_cpt : ∀ ν, ∀ y ∈ Dprod, IsCompact (Sν ν y) := fun ν y _ ↦
    isCompact_parametricArgmin (hf_pc ν) (hX_cpt ν (projK y) (hproj_mem y))
  have hS_closed : HasClosedGraphOn Dprod S :=
    hasClosedGraphOn_iff.mpr
      (isClosed_subspace_graph_pi_of_upperHemicontinuousOn_of_isCompact hSν_uhc hSν_cpt)
  have hS_ne : ∀ y ∈ Dprod, (S y).Nonempty := fun y _ ↦
    Set.univ_pi_nonempty_iff.mpr fun ν ↦
      nonempty_parametricArgmin (hf_pc ν) (hX_cpt ν (projK y) (hproj_mem y))
        (hX_ne ν (projK y) (hproj_mem y))
  have hS_conv : ∀ y ∈ Dprod, Convex ℝ (S y) := fun y _ ↦
    convex_pi fun ν _ ↦ convex_parametricArgmin
      (Convex.quasiconvexOn_restrict (hθ_qc ν y) (Set.subset_univ _)
        (hX_conv ν (projK y) (hproj_mem y)))
  have hS_sub : ∀ y ∈ Dprod, S y ⊆ Dprod := fun y _ ↦
    Set.pi_mono fun ν _ ↦ (parametricArgmin_subset (X ν) (f ν) (projK y, y)).trans
      ((Set.subset_biUnion_of_mem (u := fun x ↦ X ν x) (hproj_mem y)).trans
        ((subset_convexHull ℝ _).trans subset_closure))
  obtain ⟨yHat, hyHat⟩ := exists_isKakutaniFixedPtOn_of_isCompact_of_convex
    hDprod_ne hDprod_cpt hDprod_conv hS_closed hS_ne hS_conv hS_sub
  refine ⟨projK yHat, mem_psgnepSet_iff_exists_nepSet.mpr ⟨yHat, hproj_mem_proj yHat, ?_⟩⟩
  rw [mem_nepSet_iff]
  have hyHat_S := hyHat.mem_apply
  refine ⟨fun ν _ ↦ (mem_parametricArgmin_iff.mp (hyHat_S ν (Set.mem_univ ν))).1,
    fun ν w hw ↦ ?_⟩
  have hmin := (mem_parametricArgmin_iff.mp (hyHat_S ν (Set.mem_univ ν))).2 w hw
  dsimp only [f] at hmin
  simpa only [updateStrategy_eq_self] using hmin

/-- Existence of projected solutions for the Euclidean product norm on closed convex (not
necessarily compact) strategy sets when the constraint images `⋃ x ∈ Set.pi Set.univ K, X ν x` are
bounded. -/
theorem nonempty_psgnepSet_euclidean_of_isClosed_isBounded {N : Type*} [Fintype N]
    {E : N → Type*} [∀ ν, NormedAddCommGroup (E ν)] [∀ ν, InnerProductSpace ℝ (E ν)]
    [∀ ν, FiniteDimensional ℝ (E ν)] {K : ∀ ν, Set (E ν)}
    {X : ∀ ν, (∀ μ, E μ) → Set (E ν)} {θ : N → (∀ μ, E μ) → ℝ}
    (hK_conv : ∀ ν, Convex ℝ (K ν)) (hK_closed : ∀ ν, IsClosed (K ν))
    (hK_ne : ∀ ν, (K ν).Nonempty)
    (hX_uhc : ∀ ν, UpperHemicontinuousOn (X ν) (Set.pi Set.univ K))
    (hX_lhc : ∀ ν, LowerHemicontinuousOn (X ν) (Set.pi Set.univ K))
    (hX_conv : ∀ ν, ∀ x ∈ Set.pi Set.univ K, Convex ℝ (X ν x))
    (hX_cpt : ∀ ν, ∀ x ∈ Set.pi Set.univ K, IsCompact (X ν x))
    (hX_ne : ∀ ν, ∀ x ∈ Set.pi Set.univ K, (X ν x).Nonempty)
    (hX_bdd : ∀ ν, Bornology.IsBounded (⋃ x ∈ Set.pi Set.univ K, X ν x))
    (hθ_pc : ∀ ν, IsPseudocontinuous (θ ν))
    (hθ_qc : ∀ ν (x : ∀ μ, E μ), QuasiconvexOn ℝ Set.univ (fun z ↦ θ ν (updateStrategy x ν z))) :
    (psgnepSet (euclideanProdSeminorm E) K X θ).Nonempty :=
  nonempty_psgnepSet_of_unique_continuous_proj (euclideanProdSeminorm E)
    (continuous_euclideanProdProj hK_ne hK_closed hK_conv)
    (projSet_euclideanProdSeminorm_eq_singleton hK_ne hK_closed hK_conv)
    hK_ne hX_uhc hX_lhc hX_conv hX_cpt hX_ne hX_bdd hθ_pc hθ_qc

/-- Specialization of `GameTheory.nonempty_psgnepSet_euclidean_of_isClosed_isBounded` to finite
products of `EuclideanSpace ℝ (Fin (n ν))`. -/
theorem nonempty_psgnepSet_euclideanSpace_of_isClosed_isBounded {N : Type*} [Fintype N]
    (n : N → ℕ) {K : ∀ ν, Set (EuclideanSpace ℝ (Fin (n ν)))}
    {X : ∀ ν, (∀ μ, EuclideanSpace ℝ (Fin (n μ))) → Set (EuclideanSpace ℝ (Fin (n ν)))}
    {θ : N → (∀ μ, EuclideanSpace ℝ (Fin (n μ))) → ℝ}
    (hK_conv : ∀ ν, Convex ℝ (K ν)) (hK_closed : ∀ ν, IsClosed (K ν))
    (hK_ne : ∀ ν, (K ν).Nonempty)
    (hX_uhc : ∀ ν, UpperHemicontinuousOn (X ν) (Set.pi Set.univ K))
    (hX_lhc : ∀ ν, LowerHemicontinuousOn (X ν) (Set.pi Set.univ K))
    (hX_conv : ∀ ν, ∀ x ∈ Set.pi Set.univ K, Convex ℝ (X ν x))
    (hX_cpt : ∀ ν, ∀ x ∈ Set.pi Set.univ K, IsCompact (X ν x))
    (hX_ne : ∀ ν, ∀ x ∈ Set.pi Set.univ K, (X ν x).Nonempty)
    (hX_bdd : ∀ ν, Bornology.IsBounded (⋃ x ∈ Set.pi Set.univ K, X ν x))
    (hθ_pc : ∀ ν, IsPseudocontinuous (θ ν))
    (hθ_qc : ∀ ν (x : ∀ μ, EuclideanSpace ℝ (Fin (n μ))),
      QuasiconvexOn ℝ Set.univ (fun z ↦ θ ν (updateStrategy x ν z))) :
    (psgnepSet (euclideanProdSeminorm (fun ν ↦ EuclideanSpace ℝ (Fin (n ν)))) K X θ).Nonempty :=
  nonempty_psgnepSet_euclidean_of_isClosed_isBounded
    hK_conv hK_closed hK_ne hX_uhc hX_lhc hX_conv hX_cpt hX_ne hX_bdd hθ_pc hθ_qc

end UnboundedExistence

section NonCompactWitness

/-- Unbounded closed convex strategy set `(-∞, 1]` for each player `ν : Fin 2` in the non-compact
projected-solution witness. -/
def noncompactExampleStrategySet (_ : Fin 2) : Set ℝ := Set.Iic 1

/-- Definitional unfolding of `GameTheory.noncompactExampleStrategySet`. -/
theorem noncompactExampleStrategySet_def (ν : Fin 2) :
    noncompactExampleStrategySet ν = Set.Iic 1 :=
  rfl

/-- Evaluation formula for `GameTheory.noncompactExampleStrategySet`. -/
@[simp, grind =]
theorem noncompactExampleStrategySet_apply (ν : Fin 2) :
    noncompactExampleStrategySet ν = Set.Iic 1 :=
  rfl

/-- Constant bounded constraint correspondence `[2, 3]` for each player `ν : Fin 2` in the
non-compact projected-solution witness. -/
def noncompactExampleConstraint (_ : Fin 2) (_ : Fin 2 → ℝ) : Set ℝ := Set.Icc 2 3

/-- Definitional unfolding of `GameTheory.noncompactExampleConstraint`. -/
theorem noncompactExampleConstraint_def (ν : Fin 2) (x : Fin 2 → ℝ) :
    noncompactExampleConstraint ν x = Set.Icc 2 3 :=
  rfl

/-- Evaluation formula for `GameTheory.noncompactExampleConstraint`. -/
@[simp, grind =]
theorem noncompactExampleConstraint_apply (ν : Fin 2) (x : Fin 2 → ℝ) :
    noncompactExampleConstraint ν x = Set.Icc 2 3 :=
  rfl

/-- The strategy set `Set.Iic (1 : ℝ)` in the non-compact witness fails compactness. -/
theorem noncompactExample_not_isCompact : ¬ IsCompact (Set.Iic (1 : ℝ)) := by
  intro hcpt
  obtain ⟨R, hR⟩ := hcpt.isBounded.subset_closedBall 0
  have hmem : min 0 (-|R| - 1) ∈ Set.Iic (1 : ℝ) := by
    rw [Set.mem_Iic]
    exact (min_le_left _ _).trans zero_le_one
  have hball := hR hmem
  rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_of_nonpos (min_le_left _ _)] at hball
  have hle : -(-|R| - 1) ≤ -(min 0 (-|R| - 1)) := neg_le_neg (min_le_right _ _)
  linarith [le_abs_self R]

/-- Non-compact intended-domain witness: `(noncompactExampleStrategySet,
noncompactExampleConstraint, example34Loss)` satisfies all hypotheses of
`GameTheory.nonempty_psgnepSet_euclidean_of_isClosed_isBounded` while each strategy set
`noncompactExampleStrategySet ν = Set.Iic 1` fails compactness. -/
theorem noncompactExample_satisfies_unbounded_hypotheses :
    (∀ ν, ¬ IsCompact (noncompactExampleStrategySet ν)) ∧
      (∀ ν, Convex ℝ (noncompactExampleStrategySet ν)) ∧
      (∀ ν, IsClosed (noncompactExampleStrategySet ν)) ∧
      (∀ ν, (noncompactExampleStrategySet ν).Nonempty) ∧
      (∀ ν, UpperHemicontinuousOn (noncompactExampleConstraint ν)
        (Set.pi Set.univ noncompactExampleStrategySet)) ∧
      (∀ ν, LowerHemicontinuousOn (noncompactExampleConstraint ν)
        (Set.pi Set.univ noncompactExampleStrategySet)) ∧
      (∀ ν, ∀ x ∈ Set.pi Set.univ noncompactExampleStrategySet,
        Convex ℝ (noncompactExampleConstraint ν x)) ∧
      (∀ ν, ∀ x ∈ Set.pi Set.univ noncompactExampleStrategySet,
        IsCompact (noncompactExampleConstraint ν x)) ∧
      (∀ ν, ∀ x ∈ Set.pi Set.univ noncompactExampleStrategySet,
        (noncompactExampleConstraint ν x).Nonempty) ∧
      (∀ ν, Bornology.IsBounded (⋃ x ∈ Set.pi Set.univ noncompactExampleStrategySet,
        noncompactExampleConstraint ν x)) ∧
      (∀ ν, IsPseudocontinuous (example34Loss ν)) ∧
      (∀ ν (x : Fin 2 → ℝ), QuasiconvexOn ℝ Set.univ
        (fun z ↦ example34Loss ν (updateStrategy x ν z))) :=
  ⟨fun _ ↦ noncompactExample_not_isCompact,
    fun _ ↦ convex_Iic 1,
    fun _ ↦ isClosed_Iic,
    fun _ ↦ ⟨1, Set.mem_Iic.mpr le_rfl⟩,
    fun _ ↦ UpperHemicontinuousOn.const,
    fun _ ↦ LowerHemicontinuousOn.const,
    fun _ _ _ ↦ convex_Icc 2 3,
    fun _ _ _ ↦ isCompact_Icc,
    fun _ _ _ ↦ Set.nonempty_Icc.mpr (by norm_num),
    fun _ ↦ (Metric.isBounded_Icc (2 : ℝ) 3).subset (Set.iUnion₂_subset fun _ _ ↦ Subset.rfl),
    isPseudocontinuous_example34Loss,
    quasiconvexOn_example34Loss⟩

/-- Existence of a Euclidean projected solution in the non-compact witness via
`GameTheory.nonempty_psgnepSet_euclidean_of_isClosed_isBounded`. -/
theorem noncompactExample_psgnepSet_nonempty :
    (psgnepSet (euclideanProdSeminorm (fun _ : Fin 2 ↦ ℝ))
      noncompactExampleStrategySet noncompactExampleConstraint example34Loss).Nonempty := by
  rcases noncompactExample_satisfies_unbounded_hypotheses with
    ⟨_, hK_conv, hK_closed, hK_ne, hX_uhc, hX_lhc, hX_conv, hX_cpt, hX_ne, hX_bdd, hθ_pc,
      hθ_qc⟩
  exact nonempty_psgnepSet_euclidean_of_isClosed_isBounded
    hK_conv hK_closed hK_ne hX_uhc hX_lhc hX_conv hX_cpt hX_ne hX_bdd hθ_pc hθ_qc

end NonCompactWitness

end Papers.«arxiv_2307_13171»
