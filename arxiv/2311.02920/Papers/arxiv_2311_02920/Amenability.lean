module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marek Cúth, Tomáš Raunig, "Canonical
   embedding of Lipschitz-free $p$-spaces", arXiv:2311.02920, https://arxiv.org/abs/2311.02920,
   DOI: https://doi.org/10.1007/s43037-024-00339-9. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2311_02920.TreeAlgorithm

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Topology.MetricSpace.Lipschitz

/-!
# `p`-Amenability, Constants, and Point-Omission Reductions (Section 3)

Formalization of the opening of Section 3 (`def:amen_p` / L328–344, `fact:choiceOfZero`,
`fact:attainMin`, `lem:removeNullVertex`, and `prop:omitPoints`) of
Marek Cúth and Tomáš Raunig, "Canonical embedding of Lipschitz-free $p$-spaces",
`arXiv:2311.02920v1` (`pNorm_arxiv.tex`), working over standard
Lean axioms.

## Main declarations

* `subDist`, `IsPAmenableWith`, `IsIsometricallyPAmenable`, `amenConst`, `absAmenSpace`,
  `absAmenBounded`, `absAmen`: `p`-amenability and its relative and absolute constants.
* `isPAmenableWith_independent_of_basepoint`, `amenConst_independent_of_basepoint`: basepoint
  invariance of `amenConst`.
* `exists_deltaSum_eq_amenConst`, `exists_deltaSum_eq_amenConst_of_isPMetric`: attainment of
  `amenConst` on finite nontrivial subspaces.
* `vertexCost`, `removeNullVertex_le`, `removeNullVertex_rpow_le`: vertex-deletion inequality
  for null-coefficient vertices in a rooted tree.
* `isLeast_omitPoints`, `norm_deltaSum_eq_sInf_omitPoints`,
  `norm_deltaSum_eq_min_sInf_omitPoints`: reduction of a null-coefficient vertex to branching
  degree at least `2`.

## Source correspondence

* `def:amen_p` (L328–344): `subDist`, `IsPAmenableWith`, `IsIsometricallyPAmenable`,
  `amenConst`, `absAmenSpace`, `absAmenBounded`, `absAmen`.
* `fact:choiceOfZero` (L348–359): `inclusionLinearization_changeRoot`,
  `isPAmenableWith_iff_of_basepoint`, `isPAmenableWith_independent_of_basepoint`,
  `amenConst_independent_of_basepoint`.
* `fact:attainMin` (L361–373): `exists_deltaSum_eq_amenConst_of_isPMetric`,
  `exists_deltaSum_eq_amenConst` (`[Nontrivial N]` is explicit from the standing convention at
  L126/L174, since `N = {o}` yields `N \ {o} = ∅`).
* `lem:removeNullVertex` (L377–397): `vertexCost`, `removeNullVertex_treeFunctionalRpow_le`,
  `removeNullVertex_rpow_le`, `removeNullVertex_le`.
* `prop:omitPoints` (L401–413): `isLeast_omitPoints`, `norm_deltaSum_eq_sInf_omitPoints`,
  `norm_deltaSum_eq_min_sInf_omitPoints`.
-/

public section

universe u v

namespace Papers.arxiv_2311_02920

open PaperLib
open Filter Finset Function Set

/-! ### 1. `p`-Amenability Definitions, Constants, and Basic Bridges -/

section AmenabilityDefs

/-- Restricted distance function `subDist d N` on a subset `N : Set M`. -/
abbrev subDist {M : Type u} (d : M → M → ℝ) (N : Set M) : N → N → ℝ := fun u v ↦ d u.1 v.1

theorem subDist_def {M : Type u} (d : M → M → ℝ) (N : Set M) :
    subDist d N = fun u v : N ↦ d u.1 v.1 := by rfl

theorem subDist_apply {M : Type u} (d : M → M → ℝ) (N : Set M) (u v : N) :
    subDist d N u v = d u.1 v.1 := by rfl

/-- `N ⊆ M` is `p`-amenable in `(M, d)` with constant `C` if `d` is a `p`-metric, `0 ≤ C`, and
the canonical inclusion linearization satisfies `‖z‖ ≤ C * ‖L_j z‖` for every basepoint `o ∈ N`. -/
def IsPAmenableWith (p : ℝ) {M : Type u} (d : M → M → ℝ) (N : Set M) (C : ℝ) : Prop :=
  ∃ hd : Metric.IsPMetric p d, 0 ≤ C ∧ ∀ (o : M) (ho : o ∈ N),
    ∀ z : NormedSpace.LipschitzFreeP p (subDist d N) ⟨o, ho⟩,
      ‖z‖ ≤ C * ‖NormedSpace.LipschitzFreeP.inclusionLinearization hd N ho z‖

theorem isPAmenableWith_def (p : ℝ) {M : Type u} (d : M → M → ℝ) (N : Set M) (C : ℝ) :
    IsPAmenableWith p d N C = (∃ hd : Metric.IsPMetric p d, 0 ≤ C ∧
      ∀ (o : M) (ho : o ∈ N), ∀ z : NormedSpace.LipschitzFreeP p (subDist d N) ⟨o, ho⟩,
        ‖z‖ ≤ C * ‖NormedSpace.LipschitzFreeP.inclusionLinearization hd N ho z‖) := by rfl

theorem isPAmenableWith_iff {p : ℝ} {M : Type u} {d : M → M → ℝ} {N : Set M} {C : ℝ} :
    IsPAmenableWith p d N C ↔ ∃ hd : Metric.IsPMetric p d, 0 ≤ C ∧
      ∀ (o : M) (ho : o ∈ N), ∀ z : NormedSpace.LipschitzFreeP p (subDist d N) ⟨o, ho⟩,
        ‖z‖ ≤ C * ‖NormedSpace.LipschitzFreeP.inclusionLinearization hd N ho z‖ := by
  exact Iff.rfl

theorem IsPAmenableWith.isPMetric {p : ℝ} {M : Type u} {d : M → M → ℝ} {N : Set M} {C : ℝ}
    (h : IsPAmenableWith p d N C) : Metric.IsPMetric p d :=
  let ⟨hd, _⟩ := isPAmenableWith_iff.mp h; hd

theorem IsPAmenableWith.nonneg {p : ℝ} {M : Type u} {d : M → M → ℝ} {N : Set M} {C : ℝ}
    (h : IsPAmenableWith p d N C) : 0 ≤ C :=
  let ⟨_, hC, _⟩ := isPAmenableWith_iff.mp h; hC

theorem IsPAmenableWith.bound {p : ℝ} {M : Type u} {d : M → M → ℝ} {N : Set M} {C : ℝ}
    (h : IsPAmenableWith p d N C) (hd : Metric.IsPMetric p d) {o : M} (ho : o ∈ N)
    (z : NormedSpace.LipschitzFreeP p (subDist d N) ⟨o, ho⟩) :
    ‖z‖ ≤ C * ‖NormedSpace.LipschitzFreeP.inclusionLinearization hd N ho z‖ :=
  (isPAmenableWith_iff.mp h).2.2 o ho z

theorem IsPAmenableWith.mono {p : ℝ} {M : Type u} {d : M → M → ℝ} {N : Set M} {C C' : ℝ}
    (h : IsPAmenableWith p d N C) (hCC' : C ≤ C') : IsPAmenableWith p d N C' := by
  rcases isPAmenableWith_iff.mp h with ⟨hd, hC, hbound⟩
  refine isPAmenableWith_iff.mpr ⟨hd, hC.trans hCC', fun o ho z ↦ (hbound o ho z).trans ?_⟩
  exact mul_le_mul_of_nonneg_right hCC'
    ((NormedSpace.LipschitzFreeP.isPBanachSpace (o := o) hd).norm_nonneg _)

/-- `N` is isometrically `p`-amenable in `(M, d)` when it is `p`-amenable with constant `1`. -/
def IsIsometricallyPAmenable (p : ℝ) {M : Type u} (d : M → M → ℝ) (N : Set M) : Prop :=
  IsPAmenableWith p d N 1

theorem isIsometricallyPAmenable_def (p : ℝ) {M : Type u} (d : M → M → ℝ) (N : Set M) :
    IsIsometricallyPAmenable p d N = IsPAmenableWith p d N 1 := by rfl

theorem isIsometricallyPAmenable_iff {p : ℝ} {M : Type u} {d : M → M → ℝ} {N : Set M} :
    IsIsometricallyPAmenable p d N ↔ IsPAmenableWith p d N 1 := by exact Iff.rfl

/-- The `p`-amenability constant `amen_p(N, M) = inf {C : N is p-amenable in M with C}`. -/
noncomputable def amenConst (p : ℝ) {M : Type u} (d : M → M → ℝ) (N : Set M) : ℝ :=
  sInf {C : ℝ | IsPAmenableWith p d N C}

theorem amenConst_def (p : ℝ) {M : Type u} (d : M → M → ℝ) (N : Set M) :
    amenConst p d N = sInf {C : ℝ | IsPAmenableWith p d N C} := by rfl

theorem amenConst_nonneg (p : ℝ) {M : Type u} (d : M → M → ℝ) (N : Set M) :
    0 ≤ amenConst p d N := Real.sInf_nonneg fun _ hC ↦ hC.nonneg

theorem bddBelow_isPAmenableWith (p : ℝ) {M : Type u} (d : M → M → ℝ) (N : Set M) :
    BddBelow {C : ℝ | IsPAmenableWith p d N C} := ⟨0, fun _ hC ↦ hC.nonneg⟩

theorem amenConst_le_of_isPAmenableWith {p : ℝ} {M : Type u} {d : M → M → ℝ} {N : Set M}
    {C : ℝ} (hC : IsPAmenableWith p d N C) : amenConst p d N ≤ C :=
  csInf_le (bddBelow_isPAmenableWith p d N) hC

theorem one_le_of_isPAmenableWith {p : ℝ} {M : Type u} {d : M → M → ℝ} {N : Set M}
    {C : ℝ} (hN : N.Nontrivial) (hC : IsPAmenableWith p d N C) : 1 ≤ C := by
  rcases hN with ⟨o, ho, x, hx, hxo⟩
  have hd := hC.isPMetric
  have hbd := hC.bound hd ho (NormedSpace.LipschitzFreeP.delta ⟨x, hx⟩)
  rw [NormedSpace.LipschitzFreeP.norm_delta (hd.restrict N) ⟨x, hx⟩,
    NormedSpace.LipschitzFreeP.inclusionLinearization_delta hd N ho ⟨x, hx⟩,
    NormedSpace.LipschitzFreeP.norm_delta hd x] at hbd
  nlinarith [hd.pos_of_ne hxo.symm]

theorem one_le_amenConst {p : ℝ} {M : Type u} {d : M → M → ℝ} {N : Set M}
    (hN : N.Nontrivial) (hne : {C : ℝ | IsPAmenableWith p d N C}.Nonempty) :
    1 ≤ amenConst p d N := le_csInf hne fun _ hC ↦ one_le_of_isPAmenableWith hN hC

theorem isPAmenableWith_amenConst {p : ℝ} {M : Type u} {d : M → M → ℝ} {N : Set M}
    (hne : {C : ℝ | IsPAmenableWith p d N C}.Nonempty) :
    IsPAmenableWith p d N (amenConst p d N) := by
  obtain ⟨C₀, hC₀⟩ := hne
  have hd := hC₀.isPMetric
  refine isPAmenableWith_iff.mpr ⟨hd, amenConst_nonneg p d N, fun o ho z ↦ ?_⟩
  have hFM := NormedSpace.LipschitzFreeP.isPBanachSpace (o := o) hd
  rcases eq_or_lt_of_le (hFM.norm_nonneg
      (NormedSpace.LipschitzFreeP.inclusionLinearization hd N ho z)) with h0 | hpos
  · have hC₀z := hC₀.bound hd ho z; rw [← h0, mul_zero] at hC₀z
    have hFS := NormedSpace.LipschitzFreeP.isPBanachSpace (o := ⟨o, ho⟩) (hd.restrict N)
    rw [le_antisymm hC₀z (hFS.norm_nonneg z), ← h0, mul_zero]
  · exact (div_le_iff₀ hpos).mp (le_csInf ⟨C₀, hC₀⟩ fun _ hC ↦
      (div_le_iff₀ hpos).mpr (hC.bound hd ho z))

theorem isLeast_amenConst {p : ℝ} {M : Type u} {d : M → M → ℝ} {N : Set M}
    (hne : {C : ℝ | IsPAmenableWith p d N C}.Nonempty) :
    IsLeast {C : ℝ | IsPAmenableWith p d N C} (amenConst p d N) :=
  ⟨isPAmenableWith_amenConst hne, fun _ hC ↦ amenConst_le_of_isPAmenableWith hC⟩

/-- The absolute `q`-to-`p`-amenability constant `absamen_p^q(N)` over all `q`-metric supersets
`M'` into which `(N, dN)` embeds isometrically. -/
noncomputable def absAmenSpace (p q : ℝ) {N : Type u} (dN : N → N → ℝ) : ℝ :=
  sSup {r : ℝ | ∃ (M' : Type u) (dM' : M' → M' → ℝ) (ι : N → M'),
    Metric.IsPMetric q dM' ∧ Function.Injective ι ∧ (∀ x y : N, dM' (ι x) (ι y) = dN x y) ∧
      r = amenConst p dM' (Set.range ι)}

theorem absAmenSpace_def (p q : ℝ) {N : Type u} (dN : N → N → ℝ) :
    absAmenSpace p q dN =
      sSup {r : ℝ | ∃ (M' : Type u) (dM' : M' → M' → ℝ) (ι : N → M'),
        Metric.IsPMetric q dM' ∧ Function.Injective ι ∧
          (∀ x y : N, dM' (ι x) (ι y) = dN x y) ∧ r = amenConst p dM' (Set.range ι)} := by rfl

theorem absAmenSpace_nonneg (p q : ℝ) {N : Type u} (dN : N → N → ℝ) :
    0 ≤ absAmenSpace p q dN :=
  Real.sSup_nonneg fun _ ⟨_, _, _, _, _, _, hr⟩ ↦ hr ▸ amenConst_nonneg _ _ _

/-- The bounded-size absolute amenability constant `absamen_p^q(n, k)` over finite `q`-metric
pairs `o ∈ N ⊆ M` with `|N \ {o}| ≤ n` and `|M \ {o}| ≤ k`. -/
noncomputable def absAmenBounded (p q : ℝ) (n k : ℕ) : ℝ :=
  sSup {r : ℝ | ∃ (M : Type) (_ : Finite M) (d : M → M → ℝ) (N : Set M) (o : M),
    Metric.IsPMetric q d ∧ o ∈ N ∧ Nat.card ↥(N \ {o}) ≤ n ∧
      Nat.card ↥({o}ᶜ : Set M) ≤ k ∧ r = amenConst p d N}

theorem absAmenBounded_def (p q : ℝ) (n k : ℕ) :
    absAmenBounded p q n k =
      sSup {r : ℝ | ∃ (M : Type) (_ : Finite M) (d : M → M → ℝ) (N : Set M) (o : M),
        Metric.IsPMetric q d ∧ o ∈ N ∧ Nat.card ↥(N \ {o}) ≤ n ∧
          Nat.card ↥({o}ᶜ : Set M) ≤ k ∧ r = amenConst p d N} := by rfl

theorem absAmenBounded_nonneg (p q : ℝ) (n k : ℕ) : 0 ≤ absAmenBounded p q n k :=
  Real.sSup_nonneg fun _ ⟨_, _, _, _, _, _, _, _, _, hr⟩ ↦ hr ▸ amenConst_nonneg _ _ _

/-- The global absolute amenability constant `absamen_p^q(n)` over finite `q`-metric spaces
`N` with `|N \ {o}| ≤ n`. -/
noncomputable def absAmen (p q : ℝ) (n : ℕ) : ℝ :=
  sSup {r : ℝ | ∃ (N : Type) (_ : Finite N) (dN : N → N → ℝ) (o : N),
    Metric.IsPMetric q dN ∧ Nat.card ↥({o}ᶜ : Set N) ≤ n ∧ r = absAmenSpace p q dN}

theorem absAmen_def (p q : ℝ) (n : ℕ) :
    absAmen p q n =
      sSup {r : ℝ | ∃ (N : Type) (_ : Finite N) (dN : N → N → ℝ) (o : N),
        Metric.IsPMetric q dN ∧ Nat.card ↥({o}ᶜ : Set N) ≤ n ∧ r = absAmenSpace p q dN} := by rfl

theorem absAmen_nonneg (p q : ℝ) (n : ℕ) : 0 ≤ absAmen p q n :=
  Real.sSup_nonneg fun _ ⟨_, _, _, _, _, _, hr⟩ ↦ hr ▸ absAmenSpace_nonneg _ _ _

end AmenabilityDefs

/-! ### 2. Basepoint Independence (`fact:choiceOfZero`), `deltaSum` Bridges, and Attainment -/

section BasepointAndDeltaSum

/-- Commutation of basepoint shift `changeRoot` with `inclusionLinearization` (`fact:choiceOfZero`).
-/
theorem inclusionLinearization_changeRoot {p : ℝ} {M : Type u} {d : M → M → ℝ}
    (hd : Metric.IsPMetric p d) {N : Set M} {o₁ o₂ : M} (ho₁ : o₁ ∈ N) (ho₂ : o₂ ∈ N) :
    (NormedSpace.LipschitzFreeP.changeRoot (o := o₁) hd o₂).toLinearMap.comp
        (NormedSpace.LipschitzFreeP.inclusionLinearization hd N ho₁) =
      (NormedSpace.LipschitzFreeP.inclusionLinearization hd N ho₂).comp
        (NormedSpace.LipschitzFreeP.changeRoot
          (o := ⟨o₁, ho₁⟩) (hd.restrict N) ⟨o₂, ho₂⟩).toLinearMap := by
  rw [NormedSpace.LipschitzFreeP.inclusionLinearization_def,
    NormedSpace.LipschitzFreeP.inclusionLinearization_def]
  have hlip : ∃ L, MeasureTheory.QuasiMetric.IsDistLipschitzWith (subDist d N) d L Subtype.val :=
    ⟨1, MeasureTheory.QuasiMetric.isDistLipschitzWith_iff.mpr ⟨zero_le_one, fun _ _ ↦ by simp⟩⟩
  exact NormedSpace.LipschitzFreeP.changeRoot_comp_canonicalLinearization
    (hd.restrict N) hd hlip ⟨o₂, ho₂⟩

/-- Basepoint independence of the `p`-amenability norm inequality (`fact:choiceOfZero`). -/
theorem isPAmenableWith_independent_of_basepoint {p : ℝ} {M : Type u} {d : M → M → ℝ}
    (hd : Metric.IsPMetric p d) {N : Set M} {o₁ o₂ : M} (ho₁ : o₁ ∈ N) (ho₂ : o₂ ∈ N) {C : ℝ} :
    (∀ z : NormedSpace.LipschitzFreeP p (subDist d N) ⟨o₁, ho₁⟩,
      ‖z‖ ≤ C * ‖NormedSpace.LipschitzFreeP.inclusionLinearization hd N ho₁ z‖) ↔
    (∀ z : NormedSpace.LipschitzFreeP p (subDist d N) ⟨o₂, ho₂⟩,
      ‖z‖ ≤ C * ‖NormedSpace.LipschitzFreeP.inclusionLinearization hd N ho₂ z‖) := by
  have himp : ∀ {a b : M} (ha : a ∈ N) (hb : b ∈ N),
      (∀ z : NormedSpace.LipschitzFreeP p (subDist d N) ⟨a, ha⟩,
        ‖z‖ ≤ C * ‖NormedSpace.LipschitzFreeP.inclusionLinearization hd N ha z‖) →
      (∀ w : NormedSpace.LipschitzFreeP p (subDist d N) ⟨b, hb⟩,
        ‖w‖ ≤ C * ‖NormedSpace.LipschitzFreeP.inclusionLinearization hd N hb w‖) := by
    intro a b ha hb h w
    let e := NormedSpace.LipschitzFreeP.changeRoot (o := ⟨a, ha⟩) (hd.restrict N) ⟨b, hb⟩
    let z := e.symm w
    have hw : e z = w := e.apply_symm_apply w
    have hcomm := LinearMap.congr_fun (inclusionLinearization_changeRoot hd ha hb) z
    simp only [LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe] at hcomm
    rw [show ‖w‖ = ‖z‖ by rw [← hw]; exact NormedSpace.LipschitzFreeP.norm_changeRoot _ _ _,
      show ‖NormedSpace.LipschitzFreeP.inclusionLinearization hd N hb w‖ =
          ‖NormedSpace.LipschitzFreeP.inclusionLinearization hd N ha z‖ by
        rw [← hw, ← hcomm]; exact NormedSpace.LipschitzFreeP.norm_changeRoot hd b _]
    exact h z
  exact ⟨himp ho₁ ho₂, himp ho₂ ho₁⟩

/-- `IsPAmenableWith p d N C` holds iff `0 ≤ C` and the bound holds at a single basepoint
`o ∈ N` (`fact:choiceOfZero`). -/
theorem isPAmenableWith_iff_of_basepoint {p : ℝ} {M : Type u} {d : M → M → ℝ}
    (hd : Metric.IsPMetric p d) {N : Set M} {o : M} (ho : o ∈ N) {C : ℝ} :
    IsPAmenableWith p d N C ↔
      0 ≤ C ∧ ∀ z : NormedSpace.LipschitzFreeP p (subDist d N) ⟨o, ho⟩,
        ‖z‖ ≤ C * ‖NormedSpace.LipschitzFreeP.inclusionLinearization hd N ho z‖ :=
  ⟨fun h ↦ ⟨h.nonneg, h.bound hd ho⟩, fun ⟨hC, hb⟩ ↦ isPAmenableWith_iff.mpr
    ⟨hd, hC, fun _ ho' ↦ (isPAmenableWith_independent_of_basepoint hd ho ho').mp hb⟩⟩

/-- `amenConst p d N` equals the infimum of inverse bounds at any single basepoint `o ∈ N`. -/
theorem amenConst_eq_sInf_of_basepoint {p : ℝ} {M : Type u} {d : M → M → ℝ}
    (hd : Metric.IsPMetric p d) {N : Set M} {o : M} (ho : o ∈ N) :
    amenConst p d N =
      sInf {C : ℝ | 0 ≤ C ∧
        ∀ z : NormedSpace.LipschitzFreeP p (subDist d N) ⟨o, ho⟩,
          ‖z‖ ≤ C * ‖NormedSpace.LipschitzFreeP.inclusionLinearization hd N ho z‖} := by
  rw [amenConst_def]; congr 1; ext C; exact isPAmenableWith_iff_of_basepoint hd ho

/-- Pointed `amenConst` is independent of the choice of basepoint `o₁, o₂ ∈ N`
(`fact:choiceOfZero`). -/
theorem amenConst_independent_of_basepoint {p : ℝ} {M : Type u} {d : M → M → ℝ}
    (hd : Metric.IsPMetric p d) {N : Set M} {o₁ o₂ : M} (ho₁ : o₁ ∈ N) (ho₂ : o₂ ∈ N) :
    sInf {C : ℝ | 0 ≤ C ∧ ∀ z : NormedSpace.LipschitzFreeP p (subDist d N) ⟨o₁, ho₁⟩,
      ‖z‖ ≤ C * ‖NormedSpace.LipschitzFreeP.inclusionLinearization hd N ho₁ z‖} =
    sInf {C : ℝ | 0 ≤ C ∧ ∀ z : NormedSpace.LipschitzFreeP p (subDist d N) ⟨o₂, ho₂⟩,
      ‖z‖ ≤ C * ‖NormedSpace.LipschitzFreeP.inclusionLinearization hd N ho₂ z‖} := by
  rw [← amenConst_eq_sInf_of_basepoint hd ho₁, ← amenConst_eq_sInf_of_basepoint hd ho₂]

private lemma deltaSum_eq_sum_of_support_subset {p : ℝ} {M : Type u} {d : M → M → ℝ} {o : M}
    {F : Finset M} {a : M → ℝ} (ha : ∀ x ∉ F, a x = 0) :
    deltaSum p d o a = ∑ x ∈ F, a x •
      (NormedSpace.LipschitzFreeP.delta x : NormedSpace.LipschitzFreeP p d o) := by
  rw [deltaSum_def, finsum_eq_sum_of_support_subset]
  intro x hx; by_contra hmem; exact hx (by simp [ha x hmem])

/-- `inclusionLinearization hd N ho` maps `deltaSum` on `(N, subDist d N)` to `deltaSum` on
`(M, d)` whenever `a` has finite support inside `N`. -/
theorem inclusionLinearization_deltaSum {p : ℝ} {M : Type u} {d : M → M → ℝ}
    (hd : Metric.IsPMetric p d) {N : Set M} {o : M} (ho : o ∈ N) {a : M → ℝ}
    (ha : ∀ x ∉ N, a x = 0) (hfin : {x ∈ N | a x ≠ 0}.Finite) :
    NormedSpace.LipschitzFreeP.inclusionLinearization hd N ho
        (deltaSum p (subDist d N) ⟨o, ho⟩ (fun u ↦ a u.1)) = deltaSum p d o a := by
  classical
  have hfinN : {u : N | a u.1 ≠ 0}.Finite :=
    (hfin.preimage Subtype.val_injective.injOn).subset fun u hu ↦ ⟨u.2, hu⟩
  let F : Finset N := hfinN.toFinset
  have hsubN : deltaSum p (subDist d N) ⟨o, ho⟩ (fun u ↦ a u.1) = ∑ u ∈ F, a u.1 •
      (NormedSpace.LipschitzFreeP.delta u : NormedSpace.LipschitzFreeP p (subDist d N) ⟨o, ho⟩) :=
    deltaSum_eq_sum_of_support_subset fun u hu ↦ by
      by_contra h0; exact hu (hfinN.mem_toFinset.mpr h0)
  have hsubM : deltaSum p d o a = ∑ u ∈ F, a u.1 •
      (NormedSpace.LipschitzFreeP.delta u.1 : NormedSpace.LipschitzFreeP p d o) := by
    rw [deltaSum_eq_sum_of_support_subset (F := F.map ⟨Subtype.val, Subtype.val_injective⟩)
      fun x hx ↦ by
        by_contra h0
        have hxN : x ∈ N := by_contra fun hn ↦ h0 (ha x hn)
        exact hx (Finset.mem_map.mpr ⟨⟨x, hxN⟩, hfinN.mem_toFinset.mpr h0, rfl⟩), Finset.sum_map]
    rfl
  rw [hsubN, map_sum, hsubM]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [map_smul, NormedSpace.LipschitzFreeP.inclusionLinearization_delta]

/-- Contraction bound for `deltaSum` on any subset `N ⊆ M` containing `o`. -/
theorem norm_deltaSum_le_of_subset {p : ℝ} {M : Type u} {d : M → M → ℝ}
    (hd : Metric.IsPMetric p d) {N : Set M} {o : M} (ho : o ∈ N) {a : M → ℝ}
    (ha : ∀ x ∉ N, a x = 0) (hfin : {x ∈ N | a x ≠ 0}.Finite) :
    ‖deltaSum p d o a‖ ≤ ‖deltaSum p (subDist d N) ⟨o, ho⟩ (fun u ↦ a u.1)‖ := by
  rw [← inclusionLinearization_deltaSum hd ho ha hfin]
  exact NormedSpace.LipschitzFreeP.norm_inclusionLinearization_le hd N ho _

/-- Characterization of `IsPAmenableWith p d N C` in terms of `deltaSum` over finitely
supported functions on `N`. -/
theorem isPAmenableWith_iff_forall_deltaSum {p : ℝ} {M : Type u} {d : M → M → ℝ}
    (hd : Metric.IsPMetric p d) {N : Set M} {o : M} (ho : o ∈ N) {C : ℝ} :
    IsPAmenableWith p d N C ↔
      0 ≤ C ∧ ∀ a : M → ℝ, (∀ x ∉ N, a x = 0) → {x ∈ N | a x ≠ 0}.Finite →
        ‖deltaSum p (subDist d N) ⟨o, ho⟩ (fun u ↦ a u.1)‖ ≤ C * ‖deltaSum p d o a‖ := by
  classical
  rw [isPAmenableWith_iff_of_basepoint hd ho]
  refine ⟨fun ⟨hC, hb⟩ ↦ ⟨hC, fun a ha hfin ↦ ?_⟩, fun ⟨hC, ha⟩ ↦ ⟨hC, ?_⟩⟩
  · have h := hb (deltaSum p (subDist d N) ⟨o, ho⟩ (fun u ↦ a u.1))
    rwa [inclusionLinearization_deltaSum hd ho ha hfin] at h
  · rw [NormedSpace.LipschitzFreeP.bound_inclusionLinearization_iff hd N ho hC]
    intro μ
    let a : M → ℝ := fun x ↦ if hx : x ∈ N then μ.coeff ⟨x, hx⟩ else 0
    have ha_supp : ∀ x ∉ N, a x = 0 := fun x hx ↦ dite_eq_right_iff.mpr fun h ↦ absurd h hx
    let F : Finset N := μ.toFinsupp.support.map ⟨Subtype.val, Subtype.val_injective⟩
    have hfin : {x ∈ N | a x ≠ 0}.Finite :=
      (F.map ⟨Subtype.val, Subtype.val_injective⟩).finite_toSet.subset fun x ⟨hxN, hx0⟩ ↦ by
        simp only [Finset.coe_map, Set.mem_image, Finset.mem_coe, Function.Embedding.coeFn_mk]
        have hne : (⟨x, hxN⟩ : N) ≠ ⟨o, ho⟩ := fun heq ↦
          hx0 (by simp only [a, hxN, ↓reduceDIte, heq, NormedSpace.MolecularSpace.coeff_root])
        refine ⟨⟨x, hxN⟩, Finset.mem_map.mpr ⟨⟨⟨x, hxN⟩, hne⟩, ?_, rfl⟩, rfl⟩
        rw [Finsupp.mem_support_iff, ← NormedSpace.MolecularSpace.coeff_of_ne _ hne]
        simpa only [a, hxN, ↓reduceDIte] using hx0
    have hμ_eq : NormedSpace.LipschitzFreeP.ofMolecular μ =
        deltaSum p (subDist d N) ⟨o, ho⟩ (fun u ↦ a u.1) := by
      conv_lhs => rw [← μ.sum_toFinsupp_support_delta, map_sum]
      rw [deltaSum_eq_sum_of_support_subset (F := F) (a := fun u ↦ a u.1) fun u hu ↦ by
        by_cases huo : u = ⟨o, ho⟩
        · simp [a, huo, NormedSpace.MolecularSpace.coeff_root]
        · have h0 := Finsupp.notMem_support_iff.mp fun hm ↦
            hu (Finset.mem_map.mpr ⟨⟨u, huo⟩, hm, rfl⟩)
          rw [← NormedSpace.MolecularSpace.coeff_of_ne _ huo] at h0; simp [a, u.2, h0],
        Finset.sum_map]
      exact Finset.sum_congr rfl fun u _ ↦ by
        rw [map_smul, NormedSpace.LipschitzFreeP.ofMolecular_delta]
        simp [a, u.1.2, NormedSpace.MolecularSpace.coeff_of_ne _ u.2]
    have hmap_eq : NormedSpace.LipschitzFreeP.ofMolecular
          (NormedSpace.MolecularSpace.map (dN := d) (oN := o) Subtype.val μ) =
        deltaSum p d o a := by
      rw [← NormedSpace.LipschitzFreeP.inclusionLinearization_ofMolecular hd N ho μ,
        hμ_eq, inclusionLinearization_deltaSum hd ho ha_supp hfin]
    rw [← NormedSpace.LipschitzFreeP.norm_ofMolecular (hd.restrict N) μ, hμ_eq,
      ← NormedSpace.LipschitzFreeP.norm_ofMolecular hd _, hmap_eq]
    exact ha a ha_supp hfin

/-- Finite-`N` version of `isPAmenableWith_iff_forall_deltaSum` without the `Set.Finite`
hypothesis. -/
theorem isPAmenableWith_iff_forall_deltaSum_of_finite {p : ℝ} {M : Type u} {d : M → M → ℝ}
    (hd : Metric.IsPMetric p d) {N : Set M} [Finite N] {o : M} (ho : o ∈ N) {C : ℝ} :
    IsPAmenableWith p d N C ↔
      0 ≤ C ∧ ∀ a : M → ℝ, (∀ x ∉ N, a x = 0) →
        ‖deltaSum p (subDist d N) ⟨o, ho⟩ (fun u ↦ a u.1)‖ ≤ C * ‖deltaSum p d o a‖ := by
  rw [isPAmenableWith_iff_forall_deltaSum hd ho]
  exact ⟨fun ⟨hC, hb⟩ ↦ ⟨hC, fun a ha ↦ hb a ha ((Set.toFinite N).subset fun _ h ↦ h.1)⟩,
    fun ⟨hC, hb⟩ ↦ ⟨hC, fun a ha _ ↦ hb a ha⟩⟩

/-- Every `deltaSum` supported on `N` satisfies
`‖deltaSum_N‖ ≤ amenConst p d N * ‖deltaSum_M‖` when `{C | IsPAmenableWith p d N C}` is
nonempty. -/
theorem norm_deltaSum_le_amenConst_mul {p : ℝ} {M : Type u} {d : M → M → ℝ}
    (hd : Metric.IsPMetric p d) {N : Set M} {o : M} (ho : o ∈ N)
    (hne : {C : ℝ | IsPAmenableWith p d N C}.Nonempty) {a : M → ℝ}
    (ha : ∀ x ∉ N, a x = 0) (hfin : {x ∈ N | a x ≠ 0}.Finite) :
    ‖deltaSum p (subDist d N) ⟨o, ho⟩ (fun u ↦ a u.1)‖ ≤
      amenConst p d N * ‖deltaSum p d o a‖ :=
  ((isPAmenableWith_iff_forall_deltaSum hd ho).mp (isPAmenableWith_amenConst hne)).2 a ha hfin

/-- Lower bound on `amenConst p d N` from any `deltaSum` supported on `N`. -/
theorem le_amenConst_of_deltaSum {p : ℝ} {M : Type u} {d : M → M → ℝ}
    (hd : Metric.IsPMetric p d) {N : Set M} {o : M} (ho : o ∈ N)
    (hne : {C : ℝ | IsPAmenableWith p d N C}.Nonempty) {a : M → ℝ}
    (ha : ∀ x ∉ N, a x = 0) (hfin : {x ∈ N | a x ≠ 0}.Finite)
    (hpos : 0 < ‖deltaSum p d o a‖) :
    ‖deltaSum p (subDist d N) ⟨o, ho⟩ (fun u ↦ a u.1)‖ / ‖deltaSum p d o a‖ ≤
      amenConst p d N :=
  (div_le_iff₀ hpos).mpr (norm_deltaSum_le_amenConst_mul hd ho hne ha hfin)

/-- Supremum-of-ratios formula for `amenConst p d N` over finitely supported `deltaSum`s. -/
theorem amenConst_eq_sSup_deltaSum {p : ℝ} {M : Type u} {d : M → M → ℝ}
    (hd : Metric.IsPMetric p d) {N : Set M} [Nontrivial N] {o : M} (ho : o ∈ N)
    (hne : {C : ℝ | IsPAmenableWith p d N C}.Nonempty) :
    amenConst p d N =
      sSup {r : ℝ | ∃ a : M → ℝ, (∀ x ∉ N, a x = 0) ∧ {x ∈ N | a x ≠ 0}.Finite ∧
        0 < ‖deltaSum p d o a‖ ∧
        r = ‖deltaSum p (subDist d N) ⟨o, ho⟩ (fun u ↦ a u.1)‖ / ‖deltaSum p d o a‖} := by
  classical
  let S : Set ℝ := {r : ℝ | ∃ a : M → ℝ, (∀ x ∉ N, a x = 0) ∧ {x ∈ N | a x ≠ 0}.Finite ∧
    0 < ‖deltaSum p d o a‖ ∧
    r = ‖deltaSum p (subDist d N) ⟨o, ho⟩ (fun u ↦ a u.1)‖ / ‖deltaSum p d o a‖}
  have hS_ne : S.Nonempty := by
    obtain ⟨u, hu⟩ := exists_ne (⟨o, ho⟩ : N)
    let a : M → ℝ := fun y ↦ if y = u.1 then 1 else 0
    have hds : deltaSum p d o a =
        (NormedSpace.LipschitzFreeP.delta u.1 : NormedSpace.LipschitzFreeP p d o) := by
      simpa [a] using deltaSum_eq_sum_of_support_subset (p := p) (d := d) (o := o) (F := {u.1})
        (a := a) fun y hy ↦ by simp only [Finset.mem_singleton] at hy; simp [a, hy]
    exact ⟨_, a, fun y hy ↦ ite_eq_right_iff.mpr fun h ↦ absurd (h ▸ u.2) hy,
      (Set.finite_singleton u.1).subset fun y ⟨_, hy0⟩ ↦
        by_contra fun hne ↦ hy0 (ite_eq_right_iff.mpr fun h ↦ absurd h hne),
      by rw [hds, NormedSpace.LipschitzFreeP.norm_delta hd u.1]
         exact hd.pos_of_ne (fun h ↦ hu (Subtype.ext h)), rfl⟩
  have hS_bdd : BddAbove S := ⟨amenConst p d N, fun r ⟨a, ha, hfin, hpos, hr⟩ ↦
    hr ▸ le_amenConst_of_deltaSum hd ho hne ha hfin hpos⟩
  refine le_antisymm ?_ (csSup_le hS_ne fun r ⟨a, ha, hfin, hpos, hr⟩ ↦
    hr ▸ le_amenConst_of_deltaSum hd ho hne ha hfin hpos)
  have hFM := NormedSpace.LipschitzFreeP.isPBanachSpace (o := o) hd
  have hFS := NormedSpace.LipschitzFreeP.isPBanachSpace (o := ⟨o, ho⟩) (hd.restrict N)
  refine amenConst_le_of_isPAmenableWith ((isPAmenableWith_iff_forall_deltaSum hd ho).mpr
    ⟨Real.sSup_nonneg fun r ⟨_, _, _, _, hr⟩ ↦
      hr ▸ div_nonneg (hFS.norm_nonneg _) (hFM.norm_nonneg _), fun a ha hfin ↦ ?_⟩)
  rcases eq_or_lt_of_le (hFM.norm_nonneg (deltaSum p d o a)) with h0 | hpos
  · have hC₀ := norm_deltaSum_le_amenConst_mul hd ho hne ha hfin
    rw [← h0, mul_zero] at hC₀
    rw [le_antisymm hC₀ (hFS.norm_nonneg _), ← h0, mul_zero]
  · exact (div_le_iff₀ hpos).mp (le_csSup hS_bdd ⟨a, ha, hfin, hpos, rfl⟩)

/-- Finite-`N` version of `amenConst_eq_sSup_deltaSum`. -/
theorem amenConst_eq_sSup_ratio {p : ℝ} {M : Type u} {d : M → M → ℝ}
    (hd : Metric.IsPMetric p d) {N : Set M} [Finite N] [Nontrivial N] {o : M} (ho : o ∈ N)
    (hne : {C : ℝ | IsPAmenableWith p d N C}.Nonempty) :
    amenConst p d N =
      sSup {r : ℝ | ∃ a : M → ℝ, (∀ x ∉ N, a x = 0) ∧ 0 < ‖deltaSum p d o a‖ ∧
        r = ‖deltaSum p (subDist d N) ⟨o, ho⟩ (fun u ↦ a u.1)‖ / ‖deltaSum p d o a‖} := by
  rw [amenConst_eq_sSup_deltaSum hd ho hne]; congr 1; ext r
  exact ⟨fun ⟨a, ha, _, hpos, hr⟩ ↦ ⟨a, ha, hpos, hr⟩,
    fun ⟨a, ha, hpos, hr⟩ ↦ ⟨a, ha, (Set.toFinite N).subset fun _ h ↦ h.1, hpos, hr⟩⟩

/-- Isometric equivalences preserve `deltaSum` norms for finitely supported functions. -/
theorem norm_deltaSum_eq_of_isometry {p : ℝ} {M₁ : Type u} {M₂ : Type v}
    {d₁ : M₁ → M₁ → ℝ} {d₂ : M₂ → M₂ → ℝ} (hd₁ : Metric.IsPMetric p d₁)
    (hd₂ : Metric.IsPMetric p d₂) (e : M₁ ≃ M₂) (he : ∀ x y : M₁, d₂ (e x) (e y) = d₁ x y)
    (o₁ : M₁) {a : M₁ → ℝ} (hfin : {x : M₁ | a x ≠ 0}.Finite) :
    ‖deltaSum p d₂ (e o₁) (fun y ↦ a (e.symm y))‖ = ‖deltaSum p d₁ o₁ a‖ := by
  classical
  have he' : ∀ x y : M₂, d₁ (e.symm x) (e.symm y) = d₂ x y := fun x y ↦ by
    have h := he (e.symm x) (e.symm y); simp only [e.apply_symm_apply] at h; exact h.symm
  have h12 : MeasureTheory.QuasiMetric.IsDistLipschitzWith d₁ d₂ 1 e :=
    MeasureTheory.QuasiMetric.isDistLipschitzWith_iff.mpr
      ⟨zero_le_one, fun x y ↦ by rw [he, one_mul]⟩
  have h21 : MeasureTheory.QuasiMetric.IsDistLipschitzWith d₂ d₁ 1 e.symm :=
    MeasureTheory.QuasiMetric.isDistLipschitzWith_iff.mpr
      ⟨zero_le_one, fun x y ↦ by rw [he', one_mul]⟩
  let Φ := NormedSpace.LipschitzFreeP.canonicalLinearization (o := o₁) (oN := e o₁) hd₁ hd₂ e
  let Ψ := NormedSpace.LipschitzFreeP.canonicalLinearization (o := e o₁) (oN := o₁) hd₂ hd₁ e.symm
  have hΦ_le : ∀ z, ‖Φ z‖ ≤ ‖z‖ := fun z ↦ by
    simpa only [one_mul] using NormedSpace.LipschitzFreeP.norm_canonicalLinearization_le
      hd₁ hd₂ zero_le_one (fun x y ↦ by rw [he, one_mul]) z
  have hΨ_le : ∀ w, ‖Ψ w‖ ≤ ‖w‖ := fun w ↦ by
    simpa only [one_mul] using NormedSpace.LipschitzFreeP.norm_canonicalLinearization_le
      hd₂ hd₁ zero_le_one (fun x y ↦ by rw [he', one_mul]) w
  have hΨΦ : Ψ.comp Φ = LinearMap.id := by
    rw [← NormedSpace.LipschitzFreeP.canonicalLinearization_comp (o := o₁) (oN := e o₁) (oP := o₁)
        hd₁ hd₂ hd₁ rfl (e.symm_apply_apply o₁) ⟨1, h12⟩ ⟨1, h21⟩,
      show e.symm ∘ e = id from funext e.symm_apply_apply,
      NormedSpace.LipschitzFreeP.canonicalLinearization_id]
  have hmap : Φ (deltaSum p d₁ o₁ a) = deltaSum p d₂ (e o₁) (fun y ↦ a (e.symm y)) := by
    let F : Finset M₁ := hfin.toFinset
    rw [deltaSum_eq_sum_of_support_subset (F := F) fun x hx ↦
          by_contra fun h0 ↦ hx (hfin.mem_toFinset.mpr h0),
      map_sum, deltaSum_eq_sum_of_support_subset (F := F.map e.toEmbedding) fun y hy ↦
        by_contra fun h0 ↦ hy (Finset.mem_map.mpr
          ⟨e.symm y, hfin.mem_toFinset.mpr h0, e.apply_symm_apply y⟩), Finset.sum_map]
    exact Finset.sum_congr rfl fun x _ ↦ by
      rw [map_smul, NormedSpace.LipschitzFreeP.canonicalLinearization_delta hd₁ hd₂ rfl ⟨1, h12⟩ x]
      simp
  rw [← hmap]
  exact le_antisymm (hΦ_le _) <|
    (by simp only [← LinearMap.comp_apply, hΨΦ, LinearMap.id_apply] :
      ‖deltaSum p d₁ o₁ a‖ = ‖Ψ (Φ (deltaSum p d₁ o₁ a))‖).trans_le (hΨ_le _)

private lemma isPAmenableWith_of_isometry {p : ℝ} {A : Type u} {B : Type v}
    {dA : A → A → ℝ} {dB : B → B → ℝ} (f : A ≃ B) (hf : ∀ x y : A, dB (f x) (f y) = dA x y)
    {NA : Set A} {NB : Set B} (hfN : f '' NA = NB) {C : ℝ}
    (hC : IsPAmenableWith p dA NA C) : IsPAmenableWith p dB NB C := by
  have hdA := hC.isPMetric
  have hAB : ∀ x y : B, dA (f.symm x) (f.symm y) = dB x y := fun x y ↦ by
    have h := hf (f.symm x) (f.symm y); simp only [f.apply_symm_apply] at h; exact h.symm
  have hdB : Metric.IsPMetric p dB := by
    rcases Metric.isPMetric_iff.mp (hdA.comp_injective f.symm.injective) with
      ⟨hp0, hp1, hnn, heq0, hsym, htri⟩
    exact Metric.isPMetric_iff.mpr ⟨hp0, hp1, fun x y ↦ by simpa only [hAB] using hnn x y,
      fun x y ↦ by simpa only [hAB] using heq0 x y,
      fun x y ↦ by simpa only [hAB] using hsym x y,
      fun x y z ↦ by simpa only [hAB] using htri x y z⟩
  rcases Set.eq_empty_or_nonempty NB with rfl | ⟨oB, hoB⟩
  · exact isPAmenableWith_iff.mpr ⟨hdB, hC.nonneg, fun _ h ↦ h.elim⟩
  · have hoA : f.symm oB ∈ NA := by
      rw [← hfN] at hoB; rcases hoB with ⟨x, hx, rfl⟩; simpa using hx
    refine (isPAmenableWith_iff_forall_deltaSum hdB hoB).mpr ⟨hC.nonneg, fun aB haB hfinB ↦ ?_⟩
    let aA : A → ℝ := fun x ↦ aB (f x)
    have haA : ∀ x ∉ NA, aA x = 0 := fun x hx ↦ haB (f x) fun hm ↦ hx <| by
      rw [← hfN] at hm; rcases hm with ⟨y, hy, hyf⟩; exact (f.injective hyf) ▸ hy
    have hfinA_all : {x : A | aA x ≠ 0}.Finite := by
      have hsub : {x : A | aA x ≠ 0} = f.symm '' {y ∈ NB | aB y ≠ 0} := by
        ext x; simp only [Set.mem_ofPred_eq, Set.mem_image, aA]
        exact ⟨fun h0 ↦ ⟨f x, ⟨by_contra fun hn ↦ h0 (haB _ hn), h0⟩, f.symm_apply_apply x⟩,
          fun ⟨y, ⟨_, hy0⟩, hy⟩ ↦ by simpa [← hy] using hy0⟩
      rw [hsub]; exact hfinB.image f.symm
    have hfinA : {x ∈ NA | aA x ≠ 0}.Finite := hfinA_all.subset fun _ h ↦ h.2
    let fN : NA ≃ NB :=
      { toFun := fun u ↦ ⟨f u.1, hfN ▸ Set.mem_image_of_mem f u.2⟩
        invFun := fun v ↦ ⟨f.symm v.1, by
          have hv : v.1 ∈ f '' NA := hfN.symm ▸ v.2
          rcases hv with ⟨x, hx, hxf⟩
          exact congrArg f.symm hxf ▸ (f.symm_apply_apply x).symm ▸ hx⟩
        left_inv := fun u ↦ Subtype.ext (f.symm_apply_apply u.1)
        right_inv := fun v ↦ Subtype.ext (f.apply_symm_apply v.1) }
    have hN_eq : ‖deltaSum p (subDist dB NB) ⟨oB, hoB⟩ (fun v ↦ aB v.1)‖ =
        ‖deltaSum p (subDist dA NA) ⟨f.symm oB, hoA⟩ (fun u ↦ aA u.1)‖ := by
      have h := norm_deltaSum_eq_of_isometry (hdA.restrict NA) (hdB.restrict NB) fN
        (fun u v ↦ hf u.1 v.1) ⟨f.symm oB, hoA⟩
        ((hfinA.preimage Subtype.val_injective.injOn).subset fun u hu ↦ ⟨u.2, hu⟩)
      rw [show fN ⟨f.symm oB, hoA⟩ = ⟨oB, hoB⟩ from Subtype.ext (f.apply_symm_apply oB)] at h
      rw [subDist_def, subDist_def, ← h]
      exact congrArg norm (deltaSum_congr_of_ne fun v _ ↦ by simp [aA, fN, f.apply_symm_apply])
    have hM_eq : ‖deltaSum p dB oB aB‖ = ‖deltaSum p dA (f.symm oB) aA‖ := by
      have h := norm_deltaSum_eq_of_isometry hdA hdB f hf (f.symm oB) hfinA_all
      rw [f.apply_symm_apply] at h
      rw [← h]; exact congrArg norm (deltaSum_congr_of_ne fun y _ ↦ by simp [aA])
    rw [hN_eq, hM_eq]
    exact ((isPAmenableWith_iff_forall_deltaSum hdA hoA).mp hC).2 aA haA hfinA

/-- Isometric equivalences mapping `N₁` onto `N₂` preserve `IsPAmenableWith` and `amenConst`. -/
theorem amenConst_eq_amenConst_of_isometry {p : ℝ} {M₁ : Type u} {M₂ : Type v}
    {d₁ : M₁ → M₁ → ℝ} {d₂ : M₂ → M₂ → ℝ} (e : M₁ ≃ M₂) (he : ∀ x y : M₁, d₂ (e x) (e y) = d₁ x y)
    {N₁ : Set M₁} {N₂ : Set M₂} (hN : e '' N₁ = N₂) :
    amenConst p d₁ N₁ = amenConst p d₂ N₂ := by
  have hiff : ∀ C : ℝ, IsPAmenableWith p d₁ N₁ C ↔ IsPAmenableWith p d₂ N₂ C := fun C ↦ by
    refine ⟨isPAmenableWith_of_isometry e he hN,
      isPAmenableWith_of_isometry e.symm (fun x y ↦ ?_) ?_⟩
    · have h := he (e.symm x) (e.symm y); simp only [e.apply_symm_apply] at h; exact h.symm
    · ext x; simp only [Set.mem_image, ← hN]; constructor
      · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩; simpa using hy
      · intro hx; exact ⟨e x, ⟨x, hx, rfl⟩, e.symm_apply_apply x⟩
  rw [amenConst_def, amenConst_def]; congr 1; ext C; exact hiff C

/-- Any finite `p`-metric space admits a `p`-amenable constant for any subset (via Basso
retraction). -/
theorem amenConst_le_rpow_of_finite {p q : ℝ} (hp0 : 0 < p) (hpq : p ≤ q)
    {M : Type u} [Finite M] {d : M → M → ℝ} (hd : Metric.IsPMetric q d)
    {N : Set M} {o : M} (ho : o ∈ N) :
    IsPAmenableWith p d N ((((Nᶜ : Set M).ncard : ℝ) + 1) ^ (1 / q)) ∧
      amenConst p d N ≤ (((Nᶜ : Set M).ncard : ℝ) + 1) ^ (1 / q) := by
  obtain ⟨r, hr_mem, hr_id, hr_lip⟩ := _root_.Metric.IsPMetric.exists_retraction_ncard hd ⟨o, ho⟩
  have hdp := hd.mono hp0 hpq
  have hC0 : 0 ≤ (((Nᶜ : Set M).ncard : ℝ) + 1) ^ (1 / q) := by positivity
  obtain ⟨_, _, _, hbound, _⟩ := NormedSpace.LipschitzFreeP.bound_of_isSetRetraction hdp N ho hC0
    (Metric.isSetRetraction_iff.mpr ⟨hr_mem, hr_id⟩) hr_lip
  have hAm := (isPAmenableWith_iff_of_basepoint hdp ho).mpr ⟨hC0, hbound⟩
  exact ⟨hAm, amenConst_le_of_isPAmenableWith hAm⟩

theorem exists_isPAmenableWith_of_finite {p : ℝ} {M : Type u} [Finite M] {d : M → M → ℝ}
    (hd : Metric.IsPMetric p d) (N : Set M) : {C : ℝ | IsPAmenableWith p d N C}.Nonempty := by
  rcases Set.eq_empty_or_nonempty N with rfl | ⟨o, ho⟩
  · exact ⟨0, isPAmenableWith_iff.mpr ⟨hd, le_rfl, fun _ h ↦ h.elim⟩⟩
  · exact ⟨_, (amenConst_le_rpow_of_finite hd.pos le_rfl hd ho).1⟩

private structure OneBanachWrap (α : Type u) where
  val : α
private def oneBanachEquiv (α : Type u) : OneBanachWrap α ≃ α :=
  ⟨OneBanachWrap.val, OneBanachWrap.mk, fun ⟨_⟩ ↦ rfl, fun _ ↦ rfl⟩
private noncomputable instance instAddCommGroupOneBanachWrap {α : Type u} [AddCommGroup α] :
    AddCommGroup (OneBanachWrap α) := (oneBanachEquiv α).addCommGroup
private noncomputable instance instModuleOneBanachWrap {α : Type u} [AddCommGroup α]
    [Module ℝ α] : Module ℝ (OneBanachWrap α) :=
  AddEquiv.module ℝ ⟨oneBanachEquiv α, fun _ _ ↦ rfl⟩
private instance instNormOneBanachWrap {α : Type u} [Norm α] :
    Norm (OneBanachWrap α) := ⟨fun x ↦ ‖x.val‖⟩

/-- Every subset of any `1`-metric space (finite or infinite) is isometrically `1`-amenable. -/
theorem isPAmenableWith_one_of_isPMetric {M : Type u} {d : M → M → ℝ}
    (hd : Metric.IsPMetric 1 d) (N : Set M) : IsPAmenableWith 1 d N 1 := by
  classical
  refine isPAmenableWith_iff.mpr ⟨hd, zero_le_one, fun o ho z ↦ ?_⟩
  rw [one_mul]
  let X := NormedSpace.LipschitzFreeP 1 (subDist d N) ⟨o, ho⟩
  have hX := NormedSpace.LipschitzFreeP.isPBanachSpace (o := ⟨o, ho⟩) (hd.restrict N)
  let core : NormedSpace.Core ℝ (OneBanachWrap X) :=
    { norm_nonneg := fun x ↦ hX.norm_nonneg x.val
      norm_smul := fun c x ↦ by
        change ‖c • x.val‖ = ‖c‖ * ‖x.val‖; rw [Real.norm_eq_abs, hX.norm_smul]
      norm_triangle := fun x y ↦ by
        change ‖(x + y).val‖ ≤ ‖x.val‖ + ‖y.val‖
        have h := hX.norm_add_rpow_le x.val y.val; simp only [Real.rpow_one] at h; exact h
      norm_eq_zero_iff := fun {x} ↦
        ⟨fun hx ↦ by cases x; exact congrArg _ ((hX.norm_eq_zero _).mp hx),
          fun hx ↦ by subst hx; exact hX.norm_zero⟩ }
  let _ : NormedAddCommGroup (OneBanachWrap X) := NormedAddCommGroup.ofCore core
  let _ : NormedSpace ℝ (OneBanachWrap X) := NormedSpace.ofCore core
  let zw : OneBanachWrap X := ⟨z⟩
  obtain ⟨g, hg_norm, hgz⟩ := exists_dual_vector'' (𝕜 := ℝ) zw
  let f₀ : M → ℝ := fun x ↦ if hx : x ∈ N then g ⟨NormedSpace.LipschitzFreeP.delta ⟨x, hx⟩⟩ else 0
  let _ : MetricSpace M := hd.toMetricSpace
  have hf₀_lip : LipschitzOnWith 1 f₀ N := by
    rw [lipschitzOnWith_iff_dist_le_mul]; intro x hx y hy
    simp only [f₀, hx, hy, ↓reduceDIte, NNReal.coe_one, one_mul, Real.dist_eq]
    let ux : OneBanachWrap X := ⟨NormedSpace.LipschitzFreeP.delta ⟨x, hx⟩⟩
    let uy : OneBanachWrap X := ⟨NormedSpace.LipschitzFreeP.delta ⟨y, hy⟩⟩
    calc |g ux - g uy| = ‖g (ux - uy)‖ := by rw [← map_sub]; rfl
      _ ≤ ‖g‖ * ‖ux - uy‖ := g.le_opNorm _
      _ ≤ 1 * ‖ux - uy‖ := mul_le_mul_of_nonneg_right hg_norm (norm_nonneg _)
      _ = d x y := by
          rw [one_mul]; change ‖(NormedSpace.LipschitzFreeP.delta ⟨x, hx⟩ : X) -
            NormedSpace.LipschitzFreeP.delta ⟨y, hy⟩‖ = d x y
          exact NormedSpace.LipschitzFreeP.norm_delta_sub (hd.restrict N) ⟨x, hx⟩ ⟨y, hy⟩
      _ = dist x y := by rw [hd.toMetricSpace_dist, Real.rpow_one]
  obtain ⟨F, hF_lip, hF_eq⟩ := hf₀_lip.extend_real
  let G := NormedSpace.LipschitzFreeP.lift (o := o) hd
    (NormedSpace.isPBanachSpace_real zero_lt_one le_rfl) (fun x ↦ F x - F o)
  have hG_lip : ∀ x y : M, ‖(F x - F o) - (F y - F o)‖ ≤ 1 * d x y := fun x y ↦ by
    rw [sub_sub_sub_cancel_right, one_mul, Real.norm_eq_abs, ← Real.dist_eq]
    simpa only [NNReal.coe_one, one_mul, hd.toMetricSpace_dist, Real.rpow_one] using
      hF_lip.dist_le_mul x y
  have hG_norm : ∀ w, ‖G w‖ ≤ ‖w‖ := fun w ↦ by
    simpa only [one_mul] using NormedSpace.LipschitzFreeP.norm_lift_le hd
      (NormedSpace.isPBanachSpace_real zero_lt_one le_rfl) zero_le_one hG_lip w
  let gLin : X →ₗ[ℝ] ℝ :=
    { toFun := fun w ↦ g ⟨w⟩, map_add' := fun u v ↦ g.map_add ⟨u⟩ ⟨v⟩,
      map_smul' := fun c u ↦ g.map_smul c ⟨u⟩ }
  have hG_comp : G.comp (NormedSpace.LipschitzFreeP.inclusionLinearization hd N ho) = gLin := by
    refine NormedSpace.LipschitzFreeP.linearMap_eq_of_eq_ofMolecular (hd.restrict N)
      (NormedSpace.isPBanachSpace_real zero_lt_one le_rfl)
      ⟨1, zero_le_one, fun w ↦ by
        simp only [LinearMap.coe_comp, Function.comp_apply, one_mul]
        exact (hG_norm _).trans
          (NormedSpace.LipschitzFreeP.norm_inclusionLinearization_le hd N ho w)⟩
      ⟨1, zero_le_one, fun w ↦ (g.le_opNorm ⟨w⟩).trans
        (mul_le_mul_of_nonneg_right hg_norm (norm_nonneg (⟨w⟩ : OneBanachWrap X)))⟩
      (LinearMap.congr_fun ((NormedSpace.MolecularSpace.basisOfNe 1 (subDist d N) ⟨o, ho⟩).ext
        (f₁ := (G.comp (NormedSpace.LipschitzFreeP.inclusionLinearization hd N ho)).comp
          NormedSpace.LipschitzFreeP.ofMolecular)
        (f₂ := gLin.comp NormedSpace.LipschitzFreeP.ofMolecular) fun u ↦ by
          simp only [LinearMap.comp_apply, NormedSpace.MolecularSpace.basisOfNe_apply,
            NormedSpace.LipschitzFreeP.ofMolecular_delta,
            NormedSpace.LipschitzFreeP.inclusionLinearization_delta, gLin]
          have hGl : ∃ L, MeasureTheory.QuasiMetric.IsDistLipschitzWith d
              (fun u v : ℝ ↦ ‖u - v‖) L (fun x ↦ F x - F o) :=
            ⟨1, MeasureTheory.QuasiMetric.isDistLipschitzWith_iff.mpr ⟨zero_le_one, hG_lip⟩⟩
          rw [NormedSpace.LipschitzFreeP.lift_delta hd
              (NormedSpace.isPBanachSpace_real zero_lt_one le_rfl) (sub_self _) hGl u.1.1,
            ← hF_eq u.1.2, ← hF_eq ho]
          simp only [f₀, u.1.2, ho, ↓reduceDIte]
          have hroot : (⟨NormedSpace.LipschitzFreeP.delta ⟨o, ho⟩⟩ : OneBanachWrap X) = 0 := by
            change (⟨(NormedSpace.LipschitzFreeP.delta ⟨o, ho⟩ : X)⟩ : OneBanachWrap X) = ⟨0⟩
            rw [NormedSpace.LipschitzFreeP.delta_root]
          rw [hroot, map_zero, sub_zero, NormedSpace.LipschitzFreeP.ofMolecular_delta]; rfl))
  have hnorm_z : ‖z‖ = ‖G (NormedSpace.LipschitzFreeP.inclusionLinearization hd N ho z)‖ := by
    rw [← LinearMap.comp_apply, hG_comp]; change ‖z‖ = ‖g zw‖
    rw [hgz]; change ‖z‖ = ‖‖zw‖‖; rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg zw)]; rfl
  rw [hnorm_z]; exact hG_norm _

/-- Any subset `N` with `N.ncard ≤ 2` (when finite) is isometrically `p`-amenable in any
`p`-metric superspace `M`. -/
theorem isPAmenableWith_of_ncard_le_two {p : ℝ} {M : Type u} {d : M → M → ℝ}
    (hd : Metric.IsPMetric p d) {N : Set M} (hNfin : N.Finite) (hN : N.ncard ≤ 2) :
    IsPAmenableWith p d N 1 := by
  classical
  rcases Set.eq_empty_or_nonempty N with rfl | ⟨o, ho⟩
  · exact isPAmenableWith_iff.mpr ⟨hd, zero_le_one, fun _ h ↦ h.elim⟩
  · let _ : Finite N := hNfin
    refine (isPAmenableWith_iff_forall_deltaSum_of_finite hd ho).mpr ⟨zero_le_one, fun a ha ↦ ?_⟩
    rw [one_mul]
    rcases le_or_gt N.ncard 1 with h1 | h2
    · have hsub : Subsingleton N :=
        ⟨fun u v ↦ Subtype.ext ((Set.ncard_le_one hNfin).mp h1 u.1 u.2 v.1 v.2)⟩
      rw [(deltaSum_congr_of_ne (b := 0) fun u hu ↦
          absurd (Subsingleton.elim u ⟨o, ho⟩) hu).trans deltaSum_zero,
        (NormedSpace.LipschitzFreeP.isPBanachSpace (o := ⟨o, ho⟩) (hd.restrict N)).norm_zero]
      exact (NormedSpace.LipschitzFreeP.isPBanachSpace (o := o) hd).norm_nonneg _
    · obtain ⟨x, hx⟩ := Set.ncard_eq_one.mp
        (by rw [Set.ncard_sdiff_singleton_of_mem ho, le_antisymm hN h2])
      have hxN : x ∈ N := ((Set.ext_iff.mp hx x).mpr rfl).1
      have hsub : deltaSum p (subDist d N) ⟨o, ho⟩ (fun u ↦ a u.1) =
          a x • (NormedSpace.LipschitzFreeP.delta ⟨x, hxN⟩ :
            NormedSpace.LipschitzFreeP p (subDist d N) ⟨o, ho⟩) := by
        rw [deltaSum_congr_of_ne (b := fun u ↦ if u = ⟨x, hxN⟩ then a x else 0) fun u hu ↦ by
            have hu_mem : u.1 ∈ N \ {o} := ⟨u.2, fun h ↦ hu (Subtype.ext h)⟩
            rw [hx, Set.mem_singleton_iff] at hu_mem
            simp [show u = ⟨x, hxN⟩ from Subtype.ext hu_mem],
          deltaSum_eq_sum_of_support_subset (F := {⟨x, hxN⟩})
            (fun u hu ↦ by simp only [Finset.mem_singleton] at hu; simp [hu])]; simp
      have hamb : deltaSum p d o a =
          a x • (NormedSpace.LipschitzFreeP.delta x : NormedSpace.LipschitzFreeP p d o) := by
        rw [deltaSum_congr_of_ne (b := fun y ↦ if y = x then a x else 0) fun y hyo ↦ by
            by_cases hyN : y ∈ N
            · have hy_mem : y ∈ N \ {o} := ⟨hyN, hyo⟩
              rw [hx, Set.mem_singleton_iff] at hy_mem; simp [hy_mem]
            · simp [ha y hyN, show y ≠ x from fun h ↦ hyN (h ▸ hxN)],
          deltaSum_eq_sum_of_support_subset (F := {x})
            (fun y hy ↦ by simp only [Finset.mem_singleton] at hy; simp [hy])]; simp
      rw [hsub, hamb,
        (NormedSpace.LipschitzFreeP.isPBanachSpace (o := ⟨o, ho⟩) (hd.restrict N)).norm_smul,
        (NormedSpace.LipschitzFreeP.isPBanachSpace (o := o) hd).norm_smul,
        NormedSpace.LipschitzFreeP.norm_delta (hd.restrict N) ⟨x, hxN⟩,
        NormedSpace.LipschitzFreeP.norm_delta hd x]

end BasepointAndDeltaSum

/-! ### 3. Attainment of `amenConst` on Finite Nontrivial Subspaces (`fact:attainMin`) -/

section AttainMin

private lemma continuous_norm_deltaSum {p : ℝ} {M U : Type*} [Finite M] [Finite U]
    {d : M → M → ℝ} (hd : Metric.IsPMetric p d) (o : M) (g : (U → ℝ) →ₗ[ℝ] (M → ℝ)) :
    Continuous (fun c : U → ℝ ↦ ‖deltaSum p d o (g c)‖) := by
  classical
  let _ : Fintype M := Fintype.ofFinite M
  let _ : Fintype U := Fintype.ofFinite U
  let _ : DecidableEq M := Classical.decEq M
  let _ : DecidableEq U := Classical.decEq U
  have hpb := NormedSpace.LipschitzFreeP.isPBanachSpace (o := o) hd
  rw [show (fun c : U → ℝ ↦ ‖deltaSum p d o (g c)‖) =
      fun c ↦ (‖deltaSum p d o (g c)‖ ^ p) ^ (1 / p) by
    ext c; rw [← Real.rpow_mul (hpb.norm_nonneg _), mul_one_div_cancel hd.pos.ne', Real.rpow_one]]
  refine (Real.continuous_rpow_const (one_div_pos.mpr hd.pos).le).comp ?_
  let K : M → ℝ := fun m ↦ ∑ u : U, |g (Pi.single u 1) m|
  let C : ℝ := ∑ m ∈ Finset.univ.erase o, (K m * d m o) ^ p
  have hK0 : ∀ m, 0 ≤ K m := fun _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hbound : ∀ v : U → ℝ, ‖deltaSum p d o (g v)‖ ^ p ≤ C * ‖v‖ ^ p := fun v ↦ by
    rw [deltaSum_eq_sum_erase]
    refine (hpb.norm_sum_rpow_le (Finset.univ.erase o) _).trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun m _ ↦ ?_
    rw [hpb.norm_smul, NormedSpace.LipschitzFreeP.norm_delta hd m, ← Real.mul_rpow
      (mul_nonneg (hK0 m) (hd.nonneg m o)) (norm_nonneg v)]
    refine Real.rpow_le_rpow (mul_nonneg (abs_nonneg _) (hd.nonneg m o)) ?_ hd.pos.le
    rw [mul_right_comm]
    refine mul_le_mul_of_nonneg_right ?_ (hd.nonneg m o)
    have hv : v = ∑ u : U, v u • Pi.single u (1 : ℝ) := by
      ext w; simp [Finset.sum_apply, Pi.single_apply]
    calc |g v m| = |∑ u : U, v u * g (Pi.single u 1) m| := by
            conv_lhs => rw [hv, map_sum]
            simp only [map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      _ ≤ ∑ u : U, |v u * g (Pi.single u 1) m| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ u : U, ‖v‖ * |g (Pi.single u 1) m| := Finset.sum_le_sum fun u _ ↦ by
            rw [abs_mul]
            exact mul_le_mul_of_nonneg_right (by simpa using norm_le_pi_norm v u) (abs_nonneg _)
      _ = K m * ‖v‖ := by rw [← Finset.mul_sum, mul_comm]
  rw [Metric.continuous_iff]
  intro c ε hε
  have hC0 : 0 ≤ C := Finset.sum_nonneg fun m _ ↦
    Real.rpow_nonneg (mul_nonneg (hK0 m) (hd.nonneg m o)) p
  refine ⟨(ε / (2 * (C + 1))) ^ (1 / p), by positivity, fun {c'} hdist ↦ ?_⟩
  have h1 : ‖deltaSum p d o (g c)‖ ^ p - ‖deltaSum p d o (g c')‖ ^ p ≤
      ‖deltaSum p d o (g (c - c'))‖ ^ p := by
    have h := hpb.norm_add_rpow_le (deltaSum p d o (g c')) (deltaSum p d o (g (c - c')))
    rw [← deltaSum_add, ← map_add, add_sub_cancel] at h; linarith
  have h2 : ‖deltaSum p d o (g c')‖ ^ p - ‖deltaSum p d o (g c)‖ ^ p ≤
      ‖deltaSum p d o (g (c - c'))‖ ^ p := by
    have h := hpb.norm_add_rpow_le (deltaSum p d o (g c)) (-deltaSum p d o (g (c - c')))
    rw [hpb.norm_neg, ← deltaSum_neg, ← deltaSum_add, ← map_neg, ← map_add,
      show c + -(c - c') = c' by abel] at h
    linarith
  have hrpow : ‖c - c'‖ ^ p < ε / (2 * (C + 1)) := by
    have hlt := Real.rpow_lt_rpow (norm_nonneg _)
      (by rwa [← dist_eq_norm, dist_comm] : ‖c - c'‖ < (ε / (2 * (C + 1))) ^ (1 / p)) hd.pos
    rwa [← Real.rpow_mul (by positivity), one_div_mul_cancel hd.pos.ne', Real.rpow_one] at hlt
  calc |‖deltaSum p d o (g c')‖ ^ p - ‖deltaSum p d o (g c)‖ ^ p|
      ≤ C * ‖c - c'‖ ^ p := (abs_sub_le_iff.mpr ⟨h2, h1⟩).trans (hbound (c - c'))
    _ ≤ (C + 1) * ‖c - c'‖ ^ p :=
        mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg (norm_nonneg _) p)
    _ < (C + 1) * (ε / (2 * (C + 1))) := mul_lt_mul_of_pos_left hrpow (by linarith)
    _ = ε / 2 := by field_simp
    _ < ε := half_lt_self hε

/-- For any finite `p`-metric space `(M, d)` and nontrivial subset `N` containing `o`,
`amenConst p d N` is attained by a function `a : M → ℝ` (vanishing outside `N` and at `o`) and a
rooted tree `T : RootedTree M o` with `treeFunctional p d o T.2 a = 1 = ‖deltaSum‖`
(`fact:attainMin`). -/
theorem exists_deltaSum_eq_amenConst_of_isPMetric {p : ℝ} {M : Type u} [Finite M]
    {d : M → M → ℝ} (hd : Metric.IsPMetric p d) {N : Set M} [Nontrivial N] {o : M}
    (ho : o ∈ N) :
    ∃ (a : M → ℝ) (T : RootedTree M o),
      (∀ x ∉ N, a x = 0) ∧ a o = 0 ∧
      treeFunctional p d o T.2 a = 1 ∧
      ‖deltaSum p d o a‖ = 1 ∧
      amenConst p d N =
        ‖deltaSum p (subDist d N) ⟨o, ho⟩ (fun u ↦ a u.1)‖ := by
  classical
  let _ : Fintype M := Fintype.ofFinite M
  let _ : DecidableEq M := Classical.decEq M
  let U := {x : M // x ∈ N ∧ x ≠ o}
  let _ : Fintype U := Fintype.ofFinite U
  obtain ⟨u₀, hu₀⟩ := exists_ne (⟨o, ho⟩ : N)
  have hu₀_ne : u₀.1 ≠ o := fun h ↦ hu₀ (Subtype.ext h)
  let _ : Nontrivial M := ⟨⟨u₀.1, o, hu₀_ne⟩⟩
  let _ : Nonempty U := ⟨⟨u₀.1, u₀.2, hu₀_ne⟩⟩
  let extM : (U → ℝ) →ₗ[ℝ] (M → ℝ) :=
    { toFun := fun c x ↦ if hx : x ∈ N then if hxo : x = o then 0 else c ⟨x, hx, hxo⟩ else 0
      map_add' := fun _ _ ↦ by
        ext x; by_cases hx : x ∈ N <;> by_cases hxo : x = o <;> simp [hx, hxo]
      map_smul' := fun _ _ ↦ by
        ext x; by_cases hx : x ∈ N <;> by_cases hxo : x = o <;> simp [hx, hxo] }
  let extN : (U → ℝ) →ₗ[ℝ] (N → ℝ) :=
    { toFun := fun c u ↦ extM c u.1
      map_add' := fun c₁ c₂ ↦ by ext u; exact congrFun (extM.map_add c₁ c₂) u.1
      map_smul' := fun r c ↦ by ext u; exact congrFun (extM.map_smul r c) u.1 }
  let fN : (U → ℝ) → ℝ := fun c ↦ ‖deltaSum p (subDist d N) ⟨o, ho⟩ (extN c)‖
  let fM : (U → ℝ) → ℝ := fun c ↦ ‖deltaSum p d o (extM c)‖
  have hFM := NormedSpace.LipschitzFreeP.isPBanachSpace (o := o) hd
  have hFS := NormedSpace.LipschitzFreeP.isPBanachSpace (o := ⟨o, ho⟩) (hd.restrict N)
  have hfM_pos : ∀ c : U → ℝ, c ≠ 0 → 0 < fM c := fun c hc ↦
    lt_of_le_of_ne (hFM.norm_nonneg _) (Ne.symm fun h0 ↦ hc <| by
      have hzero := (hFM.norm_eq_zero _).mp h0
      rw [deltaSum_eq_sum_subtype] at hzero
      have hsum_b : ∑ x : {x : M // x ≠ o},
          (if hx : x.1 ∈ N then c ⟨x.1, hx, x.2⟩ else 0) •
            NormedSpace.LipschitzFreeP.basisOfNe hd x = 0 := by
        convert hzero using 1; refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [NormedSpace.LipschitzFreeP.basisOfNe_apply hd x]
        simp only [extM, LinearMap.coe_mk, AddHom.coe_mk, x.2, ↓reduceDIte]
      ext u
      simpa [u.2.1] using Fintype.linearIndependent_iff.mp
        (NormedSpace.LipschitzFreeP.basisOfNe hd).linearIndependent _ hsum_b ⟨u.1, u.2.2⟩)
  have hcont_div : ContinuousOn (fun c ↦ fN c / fM c) (Metric.sphere (0 : U → ℝ) 1) :=
    (continuous_norm_deltaSum (hd.restrict N) ⟨o, ho⟩ extN).continuousOn.div
      (continuous_norm_deltaSum hd o extM).continuousOn fun c hc ↦
        (hfM_pos c fun h0 ↦ by simp [h0] at hc).ne'
  obtain ⟨c, hcS, hcMax⟩ := (isCompact_sphere (0 : U → ℝ) 1).exists_isMaxOn
    (NormedSpace.sphere_nonempty.mpr zero_le_one) hcont_div
  have hfMc_pos : 0 < fM c := hfM_pos c fun h0 ↦ by simp [h0] at hcS
  let a : M → ℝ := (fM c)⁻¹ • extM c
  have ha_supp : ∀ x ∉ N, a x = 0 := fun x hx ↦ by simp [a, extM, hx]
  have ha_norm : ‖deltaSum p d o a‖ = 1 := by
    rw [show deltaSum p d o a = (fM c)⁻¹ • deltaSum p d o (extM c) from deltaSum_smul _ _,
      hFM.norm_smul, abs_of_pos (inv_pos.mpr hfMc_pos), inv_mul_cancel₀ hfMc_pos.ne']
  obtain ⟨T, hTa⟩ := exists_rootedTree_treeFunctional_eq_norm hd a
  refine ⟨a, T, ha_supp, by simp [a, extM], hTa.trans ha_norm, ha_norm, ?_⟩
  have hne := exists_isPAmenableWith_of_finite hd N
  refine le_antisymm ?_ ?_
  · rw [amenConst_eq_sSup_ratio hd ho hne]
    refine csSup_le ⟨fN c / fM c, extM c, fun x hx ↦ by simp [extM, hx], hfMc_pos, rfl⟩ ?_
    rintro r ⟨a', ha', hpos', rfl⟩
    let c' : U → ℝ := fun u ↦ a' u.1
    have hcongrM : deltaSum p d o a' = deltaSum p d o (extM c') :=
      deltaSum_congr_of_ne fun x hx ↦ by
        by_cases hxN : x ∈ N <;> simp [extM, hxN, hx, c', ha']
    have hcongrN : deltaSum p (subDist d N) ⟨o, ho⟩ (fun u ↦ a' u.1) =
        deltaSum p (subDist d N) ⟨o, ho⟩ (extN c') :=
      deltaSum_congr_of_ne fun u hu ↦ by
        simp [extN, extM, show u.1 ≠ o from fun h ↦ hu (Subtype.ext h), c']
    have hc'0 : 0 < ‖c'‖ := norm_pos_iff.mpr fun h0 ↦ by
      rw [hcongrM, h0, map_zero, deltaSum_zero, hFM.norm_zero] at hpos'; exact lt_irrefl 0 hpos'
    let c'' : U → ℝ := (‖c'‖)⁻¹ • c'
    have hc''S : c'' ∈ Metric.sphere (0 : U → ℝ) 1 := by
      simp [c'', norm_smul, inv_mul_cancel₀ hc'0.ne']
    have hratio_c'' : fN c'' / fM c'' =
        ‖deltaSum p (subDist d N) ⟨o, ho⟩ (fun u ↦ a' u.1)‖ / ‖deltaSum p d o a'‖ := by
      dsimp only [fN, fM, c'']
      rw [map_smul, map_smul, deltaSum_smul, deltaSum_smul, hFS.norm_smul, hFM.norm_smul,
        hcongrN, hcongrM, mul_div_mul_left _ _ (abs_ne_zero.mpr (inv_ne_zero hc'0.ne'))]
    have hratio_a : fN c / fM c = ‖deltaSum p (subDist d N) ⟨o, ho⟩ (fun u ↦ a u.1)‖ := by
      rw [show (fun u : N ↦ a u.1) = (fM c)⁻¹ • extN c from rfl, deltaSum_smul, hFS.norm_smul,
        abs_of_pos (inv_pos.mpr hfMc_pos), inv_mul_eq_div]
    rw [← hratio_c'', ← hratio_a]; exact hcMax hc''S
  · simpa only [ha_norm, div_one] using le_amenConst_of_deltaSum hd ho hne ha_supp
      ((Set.toFinite N).subset fun _ h ↦ h.1) (by rw [ha_norm]; exact zero_lt_one)

/-- `q`-metric version of `exists_deltaSum_eq_amenConst_of_isPMetric` for `0 < p ≤ q`
(`fact:attainMin`). -/
theorem exists_deltaSum_eq_amenConst {p q : ℝ} (hp0 : 0 < p) (hpq : p ≤ q) {M : Type u}
    [Finite M] {d : M → M → ℝ} (hd : Metric.IsPMetric q d) {N : Set M} [Nontrivial N]
    {o : M} (ho : o ∈ N) :
    ∃ (a : M → ℝ) (T : RootedTree M o),
      (∀ x ∉ N, a x = 0) ∧ a o = 0 ∧
      treeFunctional p d o T.2 a = 1 ∧
      ‖deltaSum p d o a‖ = 1 ∧
      amenConst p d N =
        ‖deltaSum p (subDist d N) ⟨o, ho⟩ (fun u ↦ a u.1)‖ :=
  exists_deltaSum_eq_amenConst_of_isPMetric (hd.mono hp0 hpq) ho

end AttainMin

/-! ### 4. Removing a Null-Coefficient Vertex (`lem:removeNullVertex`) -/

section RemoveNullVertex

/-- The sum `T(z, a)` of `p`-th power edge contributions in `treeFunctionalRpow` adjacent to
vertex `z` when `a z = 0` (`lem:removeNullVertex`). -/
noncomputable def vertexCost (p : ℝ) {M : Type u} (d : M → M → ℝ) (o : M)
    {T : SimpleGraph M} (hT : T.IsTree) (a : M → ℝ) (z : M) : ℝ :=
  (∑ᶠ y ∈ treeDesc hT o z, |subtreeCoeff hT o y a * d z y| ^ p) +
    |∑ᶠ y ∈ treeDesc hT o z, subtreeCoeff hT o y a| ^ p * d (treePred hT o z) z ^ p

theorem vertexCost_def (p : ℝ) {M : Type u} (d : M → M → ℝ) (o : M)
    {T : SimpleGraph M} (hT : T.IsTree) (a : M → ℝ) (z : M) :
    vertexCost p d o hT a z =
      (∑ᶠ y ∈ treeDesc hT o z, |subtreeCoeff hT o y a * d z y| ^ p) +
        |∑ᶠ y ∈ treeDesc hT o z, subtreeCoeff hT o y a| ^ p * d (treePred hT o z) z ^ p := by
  rfl

private lemma treePred_graphOfParentMap {V : Type u} {o : V} {p : V → V}
    (hp0 : p o = o) (hp : ∀ v : V, ∃ k, p^[k] v = o) (v : V) :
    treePred (SimpleGraph.isTree_graphOfParentMap hp0 hp) o v = p v := by
  let hT := SimpleGraph.isTree_graphOfParentMap hp0 hp
  rcases eq_or_ne v o with rfl | hv
  · rw [treePred_root, hp0]
  · have hroot : hT.rootParent o v = p v := congrFun
      (congrArg Subtype.val ((SimpleGraph.rootedTreeEquivParentMap o).right_inv ⟨p, hp0, hp⟩)) v
    refine (treePred_eq_iff hT hv).mpr ((hT.isChild_iff_adj_and_dist_eq).mpr
      ⟨by have hadj := (hT.adj_rootParent_of_ne hv).symm; rwa [hroot] at hadj, by
        have hdist := hT.dist_rootParent_add_one hv
        rw [hroot, SimpleGraph.dist_comm, SimpleGraph.dist_comm (u := v) (v := o)] at hdist
        exact hdist.symm⟩)

private noncomputable def collapseParent {M : Type u} {T : SimpleGraph M} (hT : T.IsTree)
    {o z : M} (hz : z ≠ o) (u : ({z}ᶜ : Set M)) : ({z}ᶜ : Set M) := by
  classical
  exact if h : treePred hT o u.1 = z then ⟨treePred hT o z, treePred_ne_self hT hz⟩
    else ⟨treePred hT o u.1, h⟩

private lemma collapseParent_root {M : Type u} {T : SimpleGraph M} (hT : T.IsTree)
    {o z : M} (hz : z ≠ o) : collapseParent hT hz ⟨o, hz.symm⟩ = ⟨o, hz.symm⟩ := by
  classical
  dsimp only [collapseParent]; split_ifs with h
  · exfalso; rw [treePred_root] at h; exact hz h.symm
  · exact Subtype.ext (treePred_root hT o)

private lemma collapseParent_rank_lt {M : Type u} {T : SimpleGraph M} (hT : T.IsTree)
    {o z : M} (hz : z ≠ o) {u : ({z}ᶜ : Set M)} (hu : u ≠ ⟨o, hz.symm⟩) :
    treeRank T o (collapseParent hT hz u).1 < treeRank T o u.1 := by
  classical
  have hr1 := treeRank_treePred_add_one hT (fun h ↦ hu (Subtype.ext h) : u.1 ≠ o)
  dsimp only [collapseParent]; split_ifs with h
  · have hr2 := treeRank_treePred_add_one hT hz
    have hr3 : treeRank T o z + 1 = treeRank T o u.1 := by rwa [h] at hr1
    change treeRank T o (treePred hT o z) < treeRank T o u.1; omega
  · change treeRank T o (treePred hT o u.1) < treeRank T o u.1; omega

private lemma collapseParent_iter_root {M : Type u} {T : SimpleGraph M} (hT : T.IsTree)
    {o z : M} (hz : z ≠ o) (u : ({z}ᶜ : Set M)) :
    ∃ k, (collapseParent hT hz)^[k] u = ⟨o, hz.symm⟩ := by
  suffices h : ∀ n : ℕ, ∀ v : ({z}ᶜ : Set M), treeRank T o v.1 ≤ n →
      ∃ k, (collapseParent hT hz)^[k] v = ⟨o, hz.symm⟩ from h (treeRank T o u.1) u le_rfl
  intro n; induction n with
  | zero => intro v hv; exact ⟨0, Subtype.ext
      ((treeRank_eq_zero_iff hT).mp (Nat.eq_zero_of_le_zero hv))⟩
  | succ n ih =>
    intro v hv; by_cases hvo : v = ⟨o, hz.symm⟩
    · exact ⟨0, hvo⟩
    · have hlt := collapseParent_rank_lt hT hz hvo
      obtain ⟨k, hk⟩ := ih (collapseParent hT hz v) (by omega)
      exact ⟨k + 1, by rwa [Function.iterate_succ_apply]⟩

private lemma collapse_isAncestor_iff {M : Type u} {T : SimpleGraph M} (hT : T.IsTree)
    {o z : M} (hz : z ≠ o) (u w : ({z}ᶜ : Set M)) :
    (SimpleGraph.isTree_graphOfParentMap (collapseParent_root hT hz)
        (collapseParent_iter_root hT hz)).IsAncestor ⟨o, hz.symm⟩ u w ↔
      hT.IsAncestor o u.1 w.1 := by
  let hT' := SimpleGraph.isTree_graphOfParentMap (collapseParent_root hT hz)
    (collapseParent_iter_root hT hz)
  suffices h : ∀ n : ℕ, ∀ w : ({z}ᶜ : Set M), treeRank T o w.1 ≤ n →
      (hT'.IsAncestor ⟨o, hz.symm⟩ u w ↔ hT.IsAncestor o u.1 w.1) from
    h (treeRank T o w.1) w le_rfl
  intro n; induction n with
  | zero =>
    intro w hw; have hwo : w = ⟨o, hz.symm⟩ :=
      Subtype.ext ((treeRank_eq_zero_iff hT).mp (Nat.eq_zero_of_le_zero hw))
    subst hwo; simp only [hT'.isAncestor_root_iff, hT.isAncestor_root_iff, Subtype.ext_iff]
  | succ n ih =>
    intro w hw; by_cases hwo : w = ⟨o, hz.symm⟩
    · subst hwo; simp only [hT'.isAncestor_root_iff, hT.isAncestor_root_iff, Subtype.ext_iff]
    · have hpred' : hT'.treeParent ⟨o, hz.symm⟩ w = collapseParent hT hz w := by
        rw [← treePred_def hT']
        exact treePred_graphOfParentMap (collapseParent_root hT hz)
          (collapseParent_iter_root hT hz) w
      rw [hT'.isAncestor_iff_eq_or_isAncestor_treeParent hwo, hpred',
        ih (collapseParent hT hz w) (by have := collapseParent_rank_lt hT hz hwo; omega),
        hT.isAncestor_iff_eq_or_isAncestor_treeParent (fun h ↦ hwo (Subtype.ext h)),
        ← treePred_def]
      classical
      dsimp only [collapseParent]; split_ifs with h
      · rw [h, hT.isAncestor_iff_eq_or_isAncestor_treeParent hz, ← treePred_def]
        have hu_ne : u.1 ≠ z := u.2; simp [Subtype.ext_iff, hu_ne]
      · simp [Subtype.ext_iff]

private lemma collapse_subtreeCoeff_eq {M : Type u} [Finite M] {T : SimpleGraph M}
    (hT : T.IsTree) {o z : M} (hz : z ≠ o) {a : M → ℝ} (haz : a z = 0) (u : ({z}ᶜ : Set M)) :
    subtreeCoeff (SimpleGraph.isTree_graphOfParentMap (collapseParent_root hT hz)
        (collapseParent_iter_root hT hz)) ⟨o, hz.symm⟩ u (fun x ↦ a x.1) =
      subtreeCoeff hT o u.1 a := by
  classical
  let _ : Fintype M := Fintype.ofFinite M
  let _ : DecidableEq M := Classical.decEq M
  let _ : Fintype ({z}ᶜ : Set M) := Fintype.ofFinite _
  rw [subtreeCoeff_def, subtreeCoeff_def, finsum_mem_def, finsum_mem_def,
    finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype]
  have hz0 : Set.indicator (subtreeVertices hT o u.1) a z = 0 := by
    rw [Set.indicator_apply]; split_ifs <;> simp [haz]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ z), hz0, zero_add]
  exact Finset.sum_bij (fun x _ ↦ x.1) (fun x _ ↦ Finset.mem_erase.mpr ⟨x.2, Finset.mem_univ _⟩)
    (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun x hx ↦ ⟨⟨x, (Finset.mem_erase.mp hx).1⟩, Finset.mem_univ _, rfl⟩)
    (fun _ _ ↦ by simp only [Set.indicator_apply, mem_subtreeVertices_iff, collapse_isAncestor_iff])

private lemma collapse_treeFunctionalRpow_add {p : ℝ} {M : Type u} [Finite M]
    {d : M → M → ℝ} (hd : Metric.IsPMetric p d) {o z : M} (hz : z ≠ o)
    {a : M → ℝ} (haz : a z = 0) {T : SimpleGraph M} (hT : T.IsTree) :
    treeFunctionalRpow p (subDist d ({z}ᶜ : Set M)) ⟨o, hz.symm⟩
        (SimpleGraph.isTree_graphOfParentMap (collapseParent_root hT hz)
          (collapseParent_iter_root hT hz)) (fun x ↦ a x.1) +
        vertexCost p d o hT a z =
      treeFunctionalRpow p d o hT a +
        ∑ᶠ y ∈ treeDesc hT o z, |subtreeCoeff hT o y a * d (treePred hT o z) y| ^ p := by
  classical
  let _ : Fintype M := Fintype.ofFinite M
  let _ : DecidableEq M := Classical.decEq M
  let _ : Fintype ({z}ᶜ : Set M) := Fintype.ofFinite _
  let _ : DecidableEq ({z}ᶜ : Set M) := Classical.decEq _
  let hT' := SimpleGraph.isTree_graphOfParentMap (collapseParent_root hT hz)
    (collapseParent_iter_root hT hz)
  rw [treeFunctionalRpow_eq_sum_erase, treeFunctionalRpow_eq_sum_erase]
  let S : Finset M := (Finset.univ.erase o).erase z
  let f' : M → ℝ := fun x ↦ |subtreeCoeff hT o x a *
      d (if treePred hT o x = z then treePred hT o z else treePred hT o x) x| ^ p
  let f : M → ℝ := fun x ↦ |subtreeCoeff hT o x a * d (treePred hT o x) x| ^ p
  have hLHS_bij : ∑ u ∈ Finset.univ.erase (⟨o, hz.symm⟩ : ({z}ᶜ : Set M)),
      |subtreeCoeff hT' ⟨o, hz.symm⟩ u (fun x ↦ a x.1) *
        subDist d ({z}ᶜ : Set M) (treePred hT' ⟨o, hz.symm⟩ u) u| ^ p = ∑ x ∈ S, f' x := by
    refine Finset.sum_bij (fun u _ ↦ u.1)
      (fun u hu ↦ Finset.mem_erase.mpr
        ⟨u.2, Finset.mem_erase.mpr ⟨fun h ↦ (Finset.mem_erase.mp hu).1 (Subtype.ext h),
          Finset.mem_univ _⟩⟩) (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun x hx ↦ ⟨⟨x, (Finset.mem_erase.mp hx).1⟩, Finset.mem_erase.mpr
        ⟨fun h ↦ (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1 (congrArg Subtype.val h),
          Finset.mem_univ _⟩, rfl⟩)
      (fun u _ ↦ by
        rw [collapse_subtreeCoeff_eq hT hz haz u, subDist_apply, treePred_graphOfParentMap
          (collapseParent_root hT hz) (collapseParent_iter_root hT hz) u]
        dsimp only [collapseParent, f']; split_ifs <;> rfl)
  have hS_desc : S.filter (fun x ↦ treePred hT o x = z) =
      (Set.toFinite (treeDesc hT o z)).toFinset := by
    ext x; simp only [S, Finset.mem_filter, Finset.mem_erase, ne_eq, Finset.mem_univ, and_true,
      Set.Finite.mem_toFinset]
    exact ⟨fun ⟨⟨_, hxo⟩, hpx⟩ ↦ hpx ▸ mem_treeDesc_treePred hT hxo, fun hx ↦
      ⟨⟨((mem_treeDesc_iff hT).mp hx).ne.symm, ((mem_treeDesc_iff hT).mp hx).ne_root⟩,
        treePred_eq_of_mem_treeDesc hT hx⟩⟩
  have hsum_desc : ∀ (g : M → ℝ) (h : M → ℝ),
      (∀ x ∈ treeDesc hT o z, g x = h x) →
      ∑ x ∈ S.filter (fun x ↦ treePred hT o x = z), g x = ∑ᶠ y ∈ treeDesc hT o z, h y := by
    intro g h hgh
    rw [hS_desc, ← (Set.toFinite (treeDesc hT o z)).coe_toFinset, finsum_mem_coe_finset]
    exact Finset.sum_congr (by ext x; simp) fun x hx ↦
      hgh x ((Set.Finite.mem_toFinset _).mp hx)
  have hf'_desc := hsum_desc f' (fun y ↦ |subtreeCoeff hT o y a * d (treePred hT o z) y| ^ p)
    fun y hy ↦ by simp [f', treePred_eq_of_mem_treeDesc hT hy]
  have hf_desc := hsum_desc f (fun y ↦ |subtreeCoeff hT o y a * d z y| ^ p)
    fun y hy ↦ by simp [f, treePred_eq_of_mem_treeDesc hT hy]
  have hS_rest : ∑ x ∈ S.filter (fun x ↦ ¬treePred hT o x = z), f' x =
      ∑ x ∈ S.filter (fun x ↦ ¬treePred hT o x = z), f x :=
    Finset.sum_congr rfl fun x hx ↦ by simp [f', f, (Finset.mem_filter.mp hx).2]
  have hfz : f z =
      |∑ᶠ y ∈ treeDesc hT o z, subtreeCoeff hT o y a| ^ p * d (treePred hT o z) z ^ p := by
    dsimp only [f]
    rw [subtreeCoeff_eq_add_finsum_treeDesc hT o z a, haz, zero_add, abs_mul,
      abs_of_nonneg (hd.nonneg _ _), Real.mul_rpow (abs_nonneg _) (hd.nonneg _ _)]
  rw [hLHS_bij, (Finset.add_sum_erase (Finset.univ.erase o) f
      (Finset.mem_erase.mpr ⟨hz, Finset.mem_univ z⟩)).symm,
    ← Finset.sum_filter_add_sum_filter_not S (fun x ↦ treePred hT o x = z) f',
    ← Finset.sum_filter_add_sum_filter_not S (fun x ↦ treePred hT o x = z) f,
    hf'_desc, hf_desc, hS_rest, hfz, vertexCost_def]
  ring

/-- `p`-th power tree-functional bound for removing a null-coefficient vertex
(`lem:removeNullVertex`). -/
theorem removeNullVertex_treeFunctionalRpow_le {p : ℝ} {M : Type u} [Finite M]
    {d : M → M → ℝ} (hd : Metric.IsPMetric p d) {o z : M} (hz : z ≠ o)
    {a : M → ℝ} (haz : a z = 0) (T : RootedTree M o)
    (hle : ∑ᶠ y ∈ treeDesc T.2 o z, |subtreeCoeff T.2 o y a * d (treePred T.2 o z) y| ^ p ≤
      vertexCost p d o T.2 a z) :
    ∃ T' : RootedTree ({z}ᶜ : Set M) ⟨o, hz.symm⟩,
      treeFunctionalRpow p (subDist d ({z}ᶜ : Set M)) ⟨o, hz.symm⟩ T'.2 (fun u ↦ a u.1) ≤
        treeFunctionalRpow p d o T.2 a := by
  refine ⟨⟨SimpleGraph.graphOfParentMap (collapseParent T.2 hz),
    SimpleGraph.isTree_graphOfParentMap (collapseParent_root T.2 hz)
      (collapseParent_iter_root T.2 hz)⟩, ?_⟩
  linarith [collapse_treeFunctionalRpow_add hd hz haz T.2]

/-- `p`-th power norm bound for removing a null-coefficient vertex (`lem:removeNullVertex`). -/
theorem removeNullVertex_rpow_le {p : ℝ} {M : Type u} [Finite M] {d : M → M → ℝ}
    (hd : Metric.IsPMetric p d) {o z : M} (hz : z ≠ o) {a : M → ℝ} (haz : a z = 0)
    (T : RootedTree M o)
    (hle : ∑ᶠ y ∈ treeDesc T.2 o z, |subtreeCoeff T.2 o y a * d (treePred T.2 o z) y| ^ p ≤
      vertexCost p d o T.2 a z) :
    ‖deltaSum p (subDist d ({z}ᶜ : Set M)) ⟨o, hz.symm⟩ (fun u ↦ a u.1)‖ ^ p ≤
      treeFunctionalRpow p d o T.2 a :=
  let ⟨T', hT'⟩ := removeNullVertex_treeFunctionalRpow_le hd hz haz T hle
  (norm_rpow_le_treeFunctionalRpow (hd.restrict ({z}ᶜ : Set M)) T'.2 _).trans hT'

/-- Norm bound for removing a null-coefficient vertex (`lem:removeNullVertex`). -/
theorem removeNullVertex_le {p : ℝ} {M : Type u} [Finite M] {d : M → M → ℝ}
    (hd : Metric.IsPMetric p d) {o z : M} (hz : z ≠ o) {a : M → ℝ} (haz : a z = 0)
    (T : RootedTree M o)
    (hle : ∑ᶠ y ∈ treeDesc T.2 o z, |subtreeCoeff T.2 o y a * d (treePred T.2 o z) y| ^ p ≤
      vertexCost p d o T.2 a z) :
    ‖deltaSum p (subDist d ({z}ᶜ : Set M)) ⟨o, hz.symm⟩ (fun u ↦ a u.1)‖ ≤
      treeFunctional p d o T.2 a := by
  have hFS := NormedSpace.LipschitzFreeP.isPBanachSpace (o := ⟨o, hz.symm⟩)
    (hd.restrict ({z}ᶜ : Set M))
  have hpow := Real.rpow_le_rpow (Real.rpow_nonneg (hFS.norm_nonneg _) p)
    (removeNullVertex_rpow_le hd hz haz T hle) (one_div_pos.mpr hd.pos).le
  rwa [← Real.rpow_mul (hFS.norm_nonneg _), mul_one_div_cancel hd.pos.ne', Real.rpow_one,
    ← treeFunctional_def] at hpow

end RemoveNullVertex

/-! ### 5. Point-Omission Reduction to Degree `≥ 2` (`prop:omitPoints`) -/

section OmitPoints

private lemma norm_sub_le_treeFunctional_of_ncard_lt_two {p : ℝ} {M : Type u} [Finite M]
    {d : M → M → ℝ} (hd : Metric.IsPMetric p d) {o z : M} (hz : z ≠ o) {a : M → ℝ}
    (haz : a z = 0) (T : RootedTree M o) (hlt : (treeDesc T.2 o z).ncard < 2) :
    ‖deltaSum p (subDist d ({z}ᶜ : Set M)) ⟨o, hz.symm⟩ (fun u ↦ a u.1)‖ ≤
      treeFunctional p d o T.2 a := by
  refine removeNullVertex_le hd hz haz T ?_
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (Nat.lt_succ_iff.mp hlt) with h0 | h1
  · simp [vertexCost_def, (Set.ncard_eq_zero (Set.toFinite _)).mp h0, Real.zero_rpow hd.pos.ne']
  · obtain ⟨y, hy⟩ := Set.ncard_eq_one.mp h1
    rw [hy, finsum_mem_singleton, vertexCost_def, hy, finsum_mem_singleton, finsum_mem_singleton,
      abs_mul, abs_mul, abs_of_nonneg (hd.nonneg _ _), abs_of_nonneg (hd.nonneg _ _),
      Real.mul_rpow (abs_nonneg _) (hd.nonneg _ _), Real.mul_rpow (abs_nonneg _) (hd.nonneg _ _),
      ← mul_add, add_comm (d z y ^ p)]
    exact mul_le_mul_of_nonneg_left (hd.rpow_triangle (treePred T.2 o z) z y)
      (Real.rpow_nonneg (abs_nonneg _) p)

/-- `IsLeast` formulation of `prop:omitPoints` (immune to empty tree sets via `insert`): for
`z ≠ o` with `a z = 0`, `‖deltaSum p d o a‖` is the least element of
`insert ‖deltaSum_{M\{z}} a‖ {treeFunctional p d o T.2 a | 2 ≤ |desc_T(z)|}`. -/
theorem isLeast_omitPoints {p : ℝ} {M : Type u} [Finite M] {d : M → M → ℝ}
    (hd : Metric.IsPMetric p d) {o z : M} (hz : z ≠ o) {a : M → ℝ} (haz : a z = 0) :
    IsLeast
      (insert ‖deltaSum p (subDist d ({z}ᶜ : Set M)) ⟨o, hz.symm⟩ (fun u ↦ a u.1)‖
        {r : ℝ | ∃ T : RootedTree M o, 2 ≤ (treeDesc T.2 o z).ncard ∧
          r = treeFunctional p d o T.2 a})
      ‖deltaSum p d o a‖ := by
  have hle_sub : ‖deltaSum p d o a‖ ≤
      ‖deltaSum p (subDist d ({z}ᶜ : Set M)) ⟨o, hz.symm⟩ (fun u ↦ a u.1)‖ :=
    norm_deltaSum_le_of_subset hd (by simp [hz.symm])
      (fun x hx ↦ (by simpa using hx : x = z) ▸ haz) (Set.toFinite _)
  refine ⟨?_, by rintro r (rfl | ⟨T, _, rfl⟩); exacts [hle_sub, norm_le_treeFunctional hd T.2 a]⟩
  let _ : Nontrivial M := ⟨⟨z, o, hz⟩⟩
  obtain ⟨T, hTa⟩ := exists_rootedTree_treeFunctional_eq_norm hd a
  by_cases hdeg : 2 ≤ (treeDesc T.2 o z).ncard
  · exact Set.mem_insert_of_mem _ ⟨T, hdeg, hTa.symm⟩
  · have hge := (norm_sub_le_treeFunctional_of_ncard_lt_two hd hz haz T
      (lt_of_not_ge hdeg)).trans_eq hTa
    exact Set.mem_insert_iff.mpr (Or.inl (le_antisymm hle_sub hge))

/-- `sInf` formulation of `prop:omitPoints` (valid even when `{T | 2 ≤ |desc_T(z)|}` is empty).
-/
theorem norm_deltaSum_eq_sInf_omitPoints {p : ℝ} {M : Type u} [Finite M] {d : M → M → ℝ}
    (hd : Metric.IsPMetric p d) {o z : M} (hz : z ≠ o) {a : M → ℝ} (haz : a z = 0) :
    ‖deltaSum p d o a‖ =
      sInf (insert ‖deltaSum p (subDist d ({z}ᶜ : Set M)) ⟨o, hz.symm⟩ (fun u ↦ a u.1)‖
        {r : ℝ | ∃ T : RootedTree M o, 2 ≤ (treeDesc T.2 o z).ncard ∧
          r = treeFunctional p d o T.2 a}) :=
  (isLeast_omitPoints hd hz haz).csInf_eq.symm

/-- `min` + `sInf` formulation of `prop:omitPoints` when at least one tree has `≥ 2` children at
`z`. -/
theorem norm_deltaSum_eq_min_sInf_omitPoints {p : ℝ} {M : Type u} [Finite M] {d : M → M → ℝ}
    (hd : Metric.IsPMetric p d) {o z : M} (hz : z ≠ o) {a : M → ℝ} (haz : a z = 0)
    (hne : ∃ T : RootedTree M o, 2 ≤ (treeDesc T.2 o z).ncard) :
    ‖deltaSum p d o a‖ =
      min ‖deltaSum p (subDist d ({z}ᶜ : Set M)) ⟨o, hz.symm⟩ (fun u ↦ a u.1)‖
        (sInf {r : ℝ | ∃ T : RootedTree M o, 2 ≤ (treeDesc T.2 o z).ncard ∧
          r = treeFunctional p d o T.2 a}) := by
  have hl := isLeast_omitPoints hd hz haz
  obtain ⟨T₀, hT₀⟩ := hne
  have hS_ne : ({r : ℝ | ∃ T : RootedTree M o, 2 ≤ (treeDesc T.2 o z).ncard ∧
      r = treeFunctional p d o T.2 a}).Nonempty := ⟨_, T₀, hT₀, rfl⟩
  refine le_antisymm (le_min (hl.2 (Set.mem_insert _ _))
    (le_csInf hS_ne fun r hr ↦ hl.2 (Set.mem_insert_of_mem _ hr))) ?_
  rcases Set.mem_insert_iff.mp hl.1 with heq | hmem
  · exact min_le_of_left_le heq.symm.le
  · exact min_le_of_right_le
      (csInf_le ⟨0, fun r ⟨T, _, hr⟩ ↦ hr ▸ treeFunctional_nonneg _ _ _ _ _⟩ hmem)

end OmitPoints

end Papers.arxiv_2311_02920
