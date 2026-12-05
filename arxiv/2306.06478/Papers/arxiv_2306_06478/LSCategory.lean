module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Enrique Macías-Virgós, Reihaneh Mehrabi,
   "Relative De Rham cohomology in diffeological spaces", arXiv:2306.06478,
   https://arxiv.org/abs/2306.06478. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_06478.SecondCupProduct
public import Papers.arxiv_2306_06478.Circle
public import Papers.arxiv_2306_06478.IrrationalTorus
public import Papers.arxiv_2306_06478.NonHausdorffManifold

/-!
# Diffeological Cohomological LS-Category, Cup-Product Length, and Bound Theorem

This module formalizes Section 12 of Enrique Macías-Virgós and Reihaneh Mehrabi, *Relative De Rham
cohomology in diffeological spaces* (`arXiv:2306.06478v1`, Section 12):

1. **Cohomological nullity**: positive-degree cohomological nullity
   `IsCohomNull` and horizontal cohomological nullity `IsHorizCohomNull` for open-domain plots,
   their unconditional implication `IsHorizCohomNull.isCohomNull`, and their equivalence for
   injective plots.
2. **Cohomological invariants in `ℕ∞`**: the cup-product length `cupLength X`, the literal
   cohomological LS-category `hcat X`, the horizontal variant `hcatHoriz X`, and the repaired
   Mayer-Vietoris cohomological LS-category `hcatMV X` (each taking values in `ℕ∞` so spaces
   without finite admissible generating families receive `⊤` rather than a collapsed `0`).
3. **Repaired Theorem `BOUND`**: `cupLength_le_hcatMV`, proving
   `cupLength X ≤ hcatMV X` unconditionally for every diffeological space `X`.
4. **Concrete evaluations (circle, irrational torus, and 4D non-Hausdorff manifold)**:
   - On `Circle`: `cupLength Circle = 1`, `hcatMV Circle = 1`, `hcatHoriz Circle = 1`, while
     literal `hcat Circle = 0`.
   - On `DiffeologicalTorus a` (`Irrational a`): `cupLength (DiffeologicalTorus a) = 1`, literal
     `hcat (DiffeologicalTorus a) = 0`, and `hcatHoriz (DiffeologicalTorus a) = ⊤ = hcatMV ...`.
   - On `NonHausdorffManifold`: `hcatHoriz NonHausdorffManifold ≤ 1 < 2 ≤ cupLength ...`.

All results are proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2306_06478.IsCohomNull`, `Papers.arxiv_2306_06478.IsHorizCohomNull`,
  `Papers.arxiv_2306_06478.isHorizCohomNull_iff_isCohomNull_of_injective`,
  `Papers.arxiv_2306_06478.isCohomNull_of_starConvex`.
* `Papers.arxiv_2306_06478.cupLength`, `Papers.arxiv_2306_06478.hcat`,
  `Papers.arxiv_2306_06478.hcatHoriz`, `Papers.arxiv_2306_06478.hcatMV`,
  `Papers.arxiv_2306_06478.cupLength_le_hcatMV`.
* `Papers.arxiv_2306_06478.cupLength_circle_eq_one`,
  `Papers.arxiv_2306_06478.hcatMV_circle_eq_one`,
  `Papers.arxiv_2306_06478.hcatHoriz_circle_eq_one`,
  `Papers.arxiv_2306_06478.hcat_circle_eq_zero`.
* `Papers.arxiv_2306_06478.cupLength_irrationalTorus_eq_one`,
  `Papers.arxiv_2306_06478.hcat_irrationalTorus_eq_zero`,
  `Papers.arxiv_2306_06478.hcatHoriz_irrationalTorus_eq_top`,
  `Papers.arxiv_2306_06478.hcatMV_irrationalTorus_eq_top`.
* `Papers.arxiv_2306_06478.hcatHoriz_lt_cupLength_nonHausdorffManifold`.

## Source correspondence

* `arXiv:2306.06478v1` (`main.tex`):
  Section 12 (`\label{LS-CAT}`, lines 765–824).

## Formalization Notes

Literal `cupLength X ≤ hcat X` fails on `Circle` and `DiffeologicalTorus a`, and even
`cupLength X ≤ hcatHoriz X` fails on `NonHausdorffManifold`; `cupLength_le_hcatMV` proves the
repaired bound `cupLength X ≤ hcatMV X`, and `cupLength_irrationalTorus_eq_one` establishes
`cupLength (DiffeologicalTorus a) = 1`. See `Papers/arxiv_2306_06478/README.md`
(`## Formalization Notes`, §4–§5).
-/

@[expose] public section

noncomputable section

open Function Set Diffeology TauCeti.Diffeology
open scoped Topology Diffeology

namespace Papers.arxiv_2306_06478

/-! ### 1. Cohomological nullity predicates and LS-category invariants -/

section Definitions

universe u

variable {X : Type u} [DiffeologicalSpace X]

/-- Positive-degree cohomological nullity of an open plot `α : OpenPlot X` (`main.tex:765-768`,
following the reduced/positive-degree convention under which contractible open charts are
cohomologically null): the induced morphism `α* : H^{k+1}(X) → H^{k+1}(U)` vanishes for all `k`. -/
def IsCohomNull (α : OpenPlot X) : Prop :=
  ∀ k : ℕ, DeRhamCohomology.map (k := k + 1) (V := ℝ) α.dSmooth_toFun = 0

/-- Positive-degree horizontal cohomological nullity of `α : OpenPlot X`: the horizontal pullback
morphism `horizPullbackCohom (k + 1) α.toFun : H^{k+1}(X) → H^{k+1}(α)` vanishes for all `k`. -/
def IsHorizCohomNull (α : OpenPlot X) : Prop :=
  ∀ k : ℕ, horizPullbackCohom (k + 1) α.toFun α.dSmooth_toFun = 0

/-- Unfolding lemma for `IsCohomNull`. -/
theorem isCohomNull_def (α : OpenPlot X) :
    IsCohomNull α ↔ ∀ k : ℕ, DeRhamCohomology.map (k := k + 1) (V := ℝ) α.dSmooth_toFun = 0 :=
  Iff.rfl

/-- Unfolding lemma for `IsHorizCohomNull`. -/
theorem isHorizCohomNull_def (α : OpenPlot X) :
    IsHorizCohomNull α ↔ ∀ k : ℕ, horizPullbackCohom (k + 1) α.toFun α.dSmooth_toFun = 0 :=
  Iff.rfl

/-- Horizontal cohomological nullity always implies full cohomological nullity. -/
theorem IsHorizCohomNull.isCohomNull {α : OpenPlot X} (h : IsHorizCohomNull α) :
    IsCohomNull α := fun k ↦ by
  rw [← horizToFullCohom_comp_horizPullbackCohom (k + 1) α.toFun α.dSmooth_toFun, h k,
    LinearMap.comp_zero]

/-- For an injective open plot `α`, horizontal cohomological nullity is equivalent to ordinary
cohomological nullity. -/
theorem isHorizCohomNull_iff_isCohomNull_of_injective {α : OpenPlot X}
    (hinj : Function.Injective α.toFun) :
    IsHorizCohomNull α ↔ IsCohomNull α := by
  refine ⟨IsHorizCohomNull.isCohomNull, fun h k ↦ ?_⟩
  ext c
  apply (horizCohomEquivOfInjective (k + 1) hinj).injective
  change horizToFullCohom (k + 1) α.toFun
      (horizPullbackCohom (k + 1) α.toFun α.dSmooth_toFun c) =
    horizToFullCohom (k + 1) α.toFun 0
  have hcomp := congrFun (congrArg DFunLike.coe
    (horizToFullCohom_comp_horizPullbackCohom (k + 1) α.toFun α.dSmooth_toFun)) c
  rw [LinearMap.comp_apply] at hcomp
  rw [hcomp, h k, LinearMap.zero_apply, map_zero]

/-- An open plot with star-convex domain is cohomologically null. -/
theorem isCohomNull_of_starConvex {α : OpenPlot X} {x₀ : EuclideanSpace ℝ (Fin α.dim)}
    (hstar : StarConvex ℝ x₀ (α.domain : Set (EuclideanSpace ℝ (Fin α.dim)))) :
    IsCohomNull α := fun k ↦ by
  have : Subsingleton (RealDeRhamCohomology (k + 1) α.domain) :=
    DeRhamCohomology.subsingleton_of_starConvex α.domain.isOpen hstar
  exact Subsingleton.elim _ _

/-- An injective open plot with star-convex domain is horizontally cohomologically null. -/
theorem isHorizCohomNull_of_injective_starConvex {α : OpenPlot X}
    (hinj : Function.Injective α.toFun) {x₀ : EuclideanSpace ℝ (Fin α.dim)}
    (hstar : StarConvex ℝ x₀ (α.domain : Set (EuclideanSpace ℝ (Fin α.dim)))) :
    IsHorizCohomNull α :=
  (isHorizCohomNull_iff_isCohomNull_of_injective hinj).mpr (isCohomNull_of_starConvex hstar)

variable (X)

/-- **Cup-product length** $\mathrm{cup}(X) \in \mathbb{N}_\infty$ (`main.tex:782`): the infimum of
`n : ℕ` such that every iterated cup product `c₀ ∪ ⋯ ∪ cₙ` of `n + 1` positive-degree De Rham
cohomology classes on `X` vanishes. -/
def cupLength : ℕ∞ :=
  ⨅ (n : ℕ) (_ : ∀ (deg : Fin (n + 1) → ℕ), (∀ i, 0 < deg i) →
      ∀ (c : ∀ i, RealDeRhamCohomology (deg i) X), iterAbsCup c = 0), (n : ℕ∞)

/-- **Literal cohomological LS-category** $\mathrm{hcat}(X) \in \mathbb{N}_\infty$ (`main.tex:770`):
the infimum of `n : ℕ` admitting a generating family `α : Fin (n + 1) → OpenPlot X` of `n + 1`
cohomologically null plots. -/
def hcat : ℕ∞ :=
  ⨅ (n : ℕ) (_ : ∃ α : Fin (n + 1) → OpenPlot X,
      IsGeneratingFamily α ∧ ∀ i, IsCohomNull (α i)), (n : ℕ∞)

/-- **Horizontal cohomological LS-category**
$\mathrm{hcat}_{\mathrm{horiz}}(X) \in \mathbb{N}_\infty$: the infimum of `n : ℕ` admitting a
generating family of `n + 1` horizontally cohomologically null plots. -/
def hcatHoriz : ℕ∞ :=
  ⨅ (n : ℕ) (_ : ∃ α : Fin (n + 1) → OpenPlot X,
      IsGeneratingFamily α ∧ ∀ i, IsHorizCohomNull (α i)), (n : ℕ∞)

/-- **Mayer-Vietoris cohomological LS-category**
$\mathrm{hcat}_{\mathrm{MV}}(X) \in \mathbb{N}_\infty$ (repaired invariant for Theorem `BOUND`):
the infimum of `n : ℕ` admitting a generating family of `n + 1` horizontally cohomologically null
plots satisfying `HasIterMayerVietorisSurj`. -/
def hcatMV : ℕ∞ :=
  ⨅ (n : ℕ) (_ : ∃ α : Fin (n + 1) → OpenPlot X,
      IsGeneratingFamily α ∧ (∀ i, IsHorizCohomNull (α i)) ∧
        HasIterMayerVietorisSurj (fun i ↦ (α i).toFun)), (n : ℕ∞)

end Definitions

/-! ### 2. API bounds, hierarchy, and repaired Theorem `BOUND` -/

section BoundsAndHierarchy

private lemma iterAbsCup_prefix_zero_aux {X : Type*} [DiffeologicalSpace X] :
    ∀ {m n : ℕ} (h : n ≤ m) {deg : Fin (m + 1) → ℕ}
      (c : ∀ i, RealDeRhamCohomology (deg i) X),
      iterAbsCup (fun i : Fin (n + 1) ↦ c (Fin.castLE (Nat.succ_le_succ h) i)) = 0 →
      iterAbsCup c = 0
  | 0, 0, _, _, _, h0 => h0
  | m + 1, n, h, _, c, h0 => by
      rcases Nat.eq_or_lt_of_le h with rfl | hlt
      · exact h0
      · have hle : n ≤ m := Nat.lt_succ_iff.mp hlt
        change DeRhamCohomology.cup (iterAbsCup (fun i : Fin (m + 1) ↦ c i.castSucc))
            (c (Fin.last (m + 1))) = 0
        rw [iterAbsCup_prefix_zero_aux hle (fun i ↦ c i.castSucc) h0, map_zero,
          LinearMap.zero_apply]

section Bounds

variable {X : Type*} [DiffeologicalSpace X]

/-- Upper bound criterion for `cupLength X`. -/
theorem cupLength_le {n : ℕ}
    (h : ∀ (deg : Fin (n + 1) → ℕ), (∀ i, 0 < deg i) →
      ∀ (c : ∀ i, RealDeRhamCohomology (deg i) X), iterAbsCup c = 0) :
    cupLength X ≤ (n : ℕ∞) :=
  iInf₂_le n h

/-- Lower bound criterion for `cupLength X`: if an `(m + 1)`-fold positive-degree iterated cup
product is nonzero, then `(m + 1 : ℕ∞) ≤ cupLength X`. -/
theorem le_cupLength_of_ne_zero {m : ℕ} {deg : Fin (m + 1) → ℕ}
    (hdeg : ∀ i, 0 < deg i) {c : ∀ i, RealDeRhamCohomology (deg i) X}
    (hc : iterAbsCup c ≠ 0) :
    ((m + 1 : ℕ) : ℕ∞) ≤ cupLength X := by
  refine le_iInf₂ fun n hn ↦ ?_
  by_contra hlt
  have hle : n ≤ m := by
    have hlt' : (n : ℕ∞) < ((m + 1 : ℕ) : ℕ∞) := not_le.mp hlt
    exact Nat.lt_succ_iff.mp (Nat.cast_lt.mp hlt')
  have hpre : iterAbsCup (fun i : Fin (n + 1) ↦ c (Fin.castLE (Nat.succ_le_succ hle) i)) = 0 :=
    hn (fun i ↦ deg (Fin.castLE (Nat.succ_le_succ hle) i))
      (fun i ↦ hdeg (Fin.castLE (Nat.succ_le_succ hle) i))
      (fun i ↦ c (Fin.castLE (Nat.succ_le_succ hle) i))
  exact hc (iterAbsCup_prefix_zero_aux hle c hpre)

/-- Upper bound criterion for literal `hcat X`. -/
theorem hcat_le {n : ℕ} (α : Fin (n + 1) → OpenPlot X) (hgen : IsGeneratingFamily α)
    (hnull : ∀ i, IsCohomNull (α i)) :
    hcat X ≤ (n : ℕ∞) :=
  iInf₂_le n ⟨α, hgen, hnull⟩

/-- Upper bound criterion for `hcatHoriz X`. -/
theorem hcatHoriz_le {n : ℕ} (α : Fin (n + 1) → OpenPlot X) (hgen : IsGeneratingFamily α)
    (hnull : ∀ i, IsHorizCohomNull (α i)) :
    hcatHoriz X ≤ (n : ℕ∞) :=
  iInf₂_le n ⟨α, hgen, hnull⟩

/-- Upper bound criterion for `hcatMV X`. -/
theorem hcatMV_le {n : ℕ} (α : Fin (n + 1) → OpenPlot X) (hgen : IsGeneratingFamily α)
    (hnull : ∀ i, IsHorizCohomNull (α i))
    (hmv : HasIterMayerVietorisSurj (fun i ↦ (α i).toFun)) :
    hcatMV X ≤ (n : ℕ∞) :=
  iInf₂_le n ⟨α, hgen, hnull, hmv⟩

end Bounds

/-- Comparison `hcat X ≤ hcatHoriz X`. -/
theorem hcat_le_hcatHoriz (X : Type*) [DiffeologicalSpace X] :
    hcat X ≤ hcatHoriz X :=
  le_iInf₂ fun _ ⟨α, hgen, hnull⟩ ↦ hcat_le α hgen fun i ↦ (hnull i).isCohomNull

/-- Comparison `hcatHoriz X ≤ hcatMV X`. -/
theorem hcatHoriz_le_hcatMV (X : Type*) [DiffeologicalSpace X] :
    hcatHoriz X ≤ hcatMV X :=
  le_iInf₂ fun _ ⟨α, hgen, hnull, _⟩ ↦ hcatHoriz_le α hgen hnull

/-- **Repaired Theorem `BOUND` (`\label{BOUND}`, `main.tex:786`)**: for every diffeological space
`X`, the cup-product length is bounded above by the Mayer-Vietoris cohomological LS-category:
$$\mathrm{cup}(X) \le \mathrm{hcat}_{\mathrm{MV}}(X).$$ -/
theorem cupLength_le_hcatMV (X : Type*) [DiffeologicalSpace X] :
    cupLength X ≤ hcatMV X :=
  le_iInf₂ fun _ ⟨α, hgen, hnull, hmv⟩ ↦
    cupLength_le fun _ hdeg c ↦
      iterAbsCup_eq_zero_of_isGeneratingFamily_horizNull_mv α hgen hmv hnull hdeg c

end BoundsAndHierarchy

/-! ### 3. Concrete invariant computations -/

section ConcreteSpaces

/-- `circleExpOpenPlot` is cohomologically null in all positive degrees. -/
theorem isCohomNull_circleExpOpenPlot : IsCohomNull circleExpOpenPlot :=
  isCohomNull_of_starConvex (x₀ := 0) (starConvex_univ 0)

/-- Under the literal (non-horizontal) definition, `hcat Circle = 0`, witnessed by the single
universal covering plot `circleExpOpenPlot`. -/
theorem hcat_circle_eq_zero : hcat Circle = 0 :=
  le_antisymm
    (hcat_le (fun _ : Fin 1 ↦ circleExpOpenPlot) isGeneratingFamily_circleExpOpenPlot
      fun _ ↦ isCohomNull_circleExpOpenPlot)
    zero_le

/-- Both charts in `circleCharts` are horizontally cohomologically null. -/
theorem isHorizCohomNull_circleCharts (i : Fin 2) : IsHorizCohomNull (circleCharts i) := by
  fin_cases i
  · exact circlePlotPos_horizCohomNull
  · exact circlePlotNeg_horizCohomNull

/-- The two-chart family `circleCharts` satisfies `HasIterMayerVietorisSurj`. -/
theorem hasIterMayerVietorisSurj_circleCharts :
    HasIterMayerVietorisSurj (fun i ↦ (circleCharts i).toFun) :=
  (hasIterMayerVietorisSurj_two_iff (fun i ↦ (circleCharts i).toFun)).mpr
    hasMayerVietorisSurj_circleCharts

/-- Upper bound `hcatMV Circle ≤ 1` from the two-chart atlas `circleCharts`
(Example `CIRCLE`, `main.tex:775`). -/
theorem hcatMV_circle_le_one : hcatMV Circle ≤ 1 :=
  hcatMV_le circleCharts isGeneratingFamily_circleCharts isHorizCohomNull_circleCharts
    hasIterMayerVietorisSurj_circleCharts

/-- Lower bound `1 ≤ cupLength Circle` from `[circleVol] ≠ 0`. -/
theorem one_le_cupLength_circle : 1 ≤ cupLength Circle := by
  simpa using le_cupLength_of_ne_zero (m := 0) (deg := fun _ ↦ 1) (fun _ ↦ Nat.zero_lt_one)
    (c := fun _ ↦ DeRhamCohomology.mk ⟨circleVol, circleVol_mem_closedForms⟩)
    circleVol_cohom_ne_zero

/-- Upper bound `cupLength Circle ≤ 1` because `H^{≥ 2}(Circle) = 0`. -/
theorem cupLength_circle_le_one : cupLength Circle ≤ 1 := by
  refine cupLength_le fun deg hdeg c ↦ ?_
  have hge : 2 ≤ iterDeg deg := by
    rw [iterDeg_eq_sum, Fin.sum_univ_two]
    have h0 := hdeg 0
    have h1 := hdeg 1
    omega
  have : Subsingleton (RealDeRhamCohomology (iterDeg deg) Circle) := by
    rw [show iterDeg deg = (iterDeg deg - 2) + 2 by omega]
    exact subsingleton_circleCohom_ge_two (iterDeg deg - 2)
  exact Subsingleton.elim _ _

/-- Exact cup-product length of the circle (`main.tex:814`): `cupLength Circle = 1`. -/
theorem cupLength_circle_eq_one : cupLength Circle = 1 :=
  le_antisymm cupLength_circle_le_one one_le_cupLength_circle

/-- Exact Mayer-Vietoris cohomological LS-category of the circle (`main.tex:814`):
`hcatMV Circle = 1`. -/
theorem hcatMV_circle_eq_one : hcatMV Circle = 1 :=
  le_antisymm hcatMV_circle_le_one (cupLength_circle_eq_one ▸ cupLength_le_hcatMV Circle)

/-- Exact horizontal cohomological LS-category of the circle: `hcatHoriz Circle = 1`. -/
theorem hcatHoriz_circle_eq_one : hcatHoriz Circle = 1 := by
  refine le_antisymm ((hcatHoriz_le_hcatMV Circle).trans hcatMV_circle_le_one) ?_
  refine le_iInf₂ fun n ⟨α, hgen, hnull⟩ ↦ ?_
  by_contra hlt
  have hn0 : n = 0 := by
    have : (n : ℕ∞) < (1 : ℕ∞) := not_le.mp hlt
    exact Nat.lt_one_iff.mp (Nat.cast_lt.mp this)
  subst hn0
  have h1 : horizPullbackCohom 1 (α 0).toFun (α 0).dSmooth_toFun = 0 := hnull 0 0
  have hsub : IsSubduction (α 0).toFun :=
    isSubduction_iterJoinMap_of_isGeneratingFamily α hgen
  have hinj : Function.Injective (horizPullbackCohom 1 (α 0).toFun (α 0).dSmooth_toFun) :=
    (subductionHorizCohomEquiv 1 hsub).injective
  have heq0 : DeRhamCohomology.mk ⟨circleVol, circleVol_mem_closedForms⟩ = (0 :
      RealDeRhamCohomology 1 Circle) := hinj <| by
    rw [h1, LinearMap.zero_apply, map_zero]
  exact circleVol_cohom_ne_zero heq0

/-- `irrationalTorusPlot a` is cohomologically null in all positive degrees. -/
theorem isCohomNull_irrationalTorusPlot (a : ℝ) : IsCohomNull (irrationalTorusPlot a) :=
  isCohomNull_of_starConvex (x₀ := 0) (starConvex_univ 0)

/-- Literal `hcat (DiffeologicalTorus a) = 0`, witnessed by `irrationalTorusPlot a`. -/
theorem hcat_irrationalTorus_eq_zero (a : ℝ) : hcat (DiffeologicalTorus a) = 0 :=
  le_antisymm
    (hcat_le (fun _ : Fin 1 ↦ irrationalTorusPlot a) (isGeneratingFamily_irrationalTorusPlot a)
      fun _ ↦ isCohomNull_irrationalTorusPlot a)
    zero_le

/-- Lower bound `1 ≤ cupLength (DiffeologicalTorus a)` for irrational `a`. -/
theorem one_le_cupLength_irrationalTorus {a : ℝ} (ha : Irrational a) :
    1 ≤ cupLength (DiffeologicalTorus a) := by
  simpa using le_cupLength_of_ne_zero (m := 0) (deg := fun _ ↦ 1) (fun _ ↦ Nat.zero_lt_one)
    (c := fun _ ↦ DeRhamCohomology.mk
      ⟨irrationalTorusFormOne a, irrationalTorusFormOne_mem_closedForms a⟩)
    (irrationalTorusFormOne_cohom_ne_zero ha)

/-- Upper bound `cupLength (DiffeologicalTorus a) ≤ 1` because
`H^{≥ 2}(DiffeologicalTorus a) = 0`. -/
theorem cupLength_irrationalTorus_le_one (a : ℝ) : cupLength (DiffeologicalTorus a) ≤ 1 := by
  refine cupLength_le fun deg hdeg c ↦ ?_
  have hge : 2 ≤ iterDeg deg := by
    rw [iterDeg_eq_sum, Fin.sum_univ_two]
    have h0 := hdeg 0
    have h1 := hdeg 1
    omega
  have : Subsingleton (RealDeRhamCohomology (iterDeg deg) (DiffeologicalTorus a)) := by
    rw [show iterDeg deg = (iterDeg deg - 2) + 2 by omega]
    exact subsingleton_irrationalTorusCohom_ge_two a (iterDeg deg - 2)
  exact Subsingleton.elim _ _

/-- Exact cup-product length of the irrational torus (`Irrational a`):
`cupLength (DiffeologicalTorus a) = 1`. -/
theorem cupLength_irrationalTorus_eq_one {a : ℝ} (ha : Irrational a) :
    cupLength (DiffeologicalTorus a) = 1 :=
  le_antisymm (cupLength_irrationalTorus_le_one a) (one_le_cupLength_irrationalTorus ha)

/-- `DiffeologicalTorus a` (`Irrational a`) has infinite `hcatHoriz`: no finite generating family
consists of horizontally cohomologically null plots. -/
theorem hcatHoriz_irrationalTorus_eq_top {a : ℝ} (ha : Irrational a) :
    hcatHoriz (DiffeologicalTorus a) = ⊤ :=
  eq_top_iff.mpr <| le_iInf₂ fun _ ⟨α, hgen, hnull⟩ ↦
    False.elim (not_exists_horizNull_generatingFamily_irrationalTorus ha α hgen fun i ↦ hnull i 0)

/-- `DiffeologicalTorus a` (`Irrational a`) has infinite `hcatMV`:
`hcatMV (DiffeologicalTorus a) = ⊤`. -/
theorem hcatMV_irrationalTorus_eq_top {a : ℝ} (ha : Irrational a) :
    hcatMV (DiffeologicalTorus a) = ⊤ :=
  eq_top_iff.mpr <| (hcatHoriz_irrationalTorus_eq_top ha).symm ▸ hcatHoriz_le_hcatMV _

/-- Both injective charts in `nhCharts` are horizontally cohomologically null. -/
theorem isHorizCohomNull_nhCharts (i : Fin 2) : IsHorizCohomNull (nhCharts i) :=
  horizPullbackCohom_nhCharts_eq_zero i

/-- On the 4D non-Hausdorff manifold, the two-chart atlas `nhCharts` witnesses
`hcatHoriz NonHausdorffManifold ≤ 1`. -/
theorem hcatHoriz_nonHausdorffManifold_le_one : hcatHoriz NonHausdorffManifold ≤ 1 :=
  hcatHoriz_le nhCharts isGeneratingFamily_nhCharts isHorizCohomNull_nhCharts

/-- On the 4D non-Hausdorff manifold, `[nhForm₀] ∪ [nhForm₁] ≠ 0` witnesses
`2 ≤ cupLength NonHausdorffManifold`. -/
theorem two_le_cupLength_nonHausdorffManifold : 2 ≤ cupLength NonHausdorffManifold := by
  let c : ∀ i : Fin 2, RealDeRhamCohomology ((fun _ ↦ 1) i) NonHausdorffManifold :=
    ![DeRhamCohomology.mk ⟨nhForm₀, nhForm₀_mem_closedForms⟩,
      DeRhamCohomology.mk ⟨nhForm₁, nhForm₁_mem_closedForms⟩]
  have hne : iterAbsCup c ≠ 0 := by
    change DeRhamCohomology.cup (c 0) (c 1) ≠ 0
    exact cup_nhForm₀_nhForm₁_ne_zero
  simpa using le_cupLength_of_ne_zero (m := 1) (deg := fun _ ↦ 1) (fun _ ↦ Nat.zero_lt_one) hne

/-- Strict failure of `cupLength ≤ hcatHoriz` on `NonHausdorffManifold`:
`hcatHoriz NonHausdorffManifold ≤ 1 < 2 ≤ cupLength NonHausdorffManifold`. -/
theorem hcatHoriz_lt_cupLength_nonHausdorffManifold :
    hcatHoriz NonHausdorffManifold < cupLength NonHausdorffManifold :=
  lt_of_le_of_lt hcatHoriz_nonHausdorffManifold_le_one
    (lt_of_lt_of_le (by norm_num) two_le_cupLength_nonHausdorffManifold)

end ConcreteSpaces

end Papers.arxiv_2306_06478
