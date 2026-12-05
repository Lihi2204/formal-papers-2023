/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Orestes Bueno, John Cotrina, Yboon García,
   "Generalized Ordinal Nash Games: Variational Approach", arXiv:2301.12327,
   https://arxiv.org/abs/2301.12327. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2301_12327/README.md.
-/
module

public import PaperLib.Optimization.GameTheory.Basic
public import PaperLib.Optimization.GameTheory.ConcaveGame
public import PaperLib.Optimization.GameTheory.VariationalInequality
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Topology.MetricSpace.Defs

import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Generalized Ordinal Nash Games and Quasivariational Inequality Operators: Definitions

This module formalizes the foundational definitions and basic structural characterizations from
Sections 2 and 3 of Bueno, Cotrina, and García, *Generalized Ordinal Nash Games: Variational
Approach* (`arXiv:2301.12327`):

1. **Product strategy spaces and rival profiles** (Section 2): joint strategies in the $\ell^2$
   product Hilbert space `PiLp 2 E` over a finite player set `ι`, Cartesian product strategy sets
   `GameTheory.piLpStrategySet X`, rival profiles `RivalProfile E ν` ($X_{-\nu}$), projection
   `rivalOf`, unilateral substitution `insertStrategy` ($(y^\nu, x^{-\nu})$), and assembly
   `combineStrategy`.
2. **Ordinal preference relations and equilibria** (Section 2): player preference relations
   `pref : ι → PiLp 2 E → PiLp 2 E → Prop`, asymmetric strict preferences `strictPref`,
   rival-indexed induced preferences `inducedPref` ($\succeq_{\nu, w^{-\nu}}$) and strict induced
   preferences `inducedStrictPref` ($\succ_{\nu, w^{-\nu}}$), pure ordinal Nash equilibria
   `IsOrdinalNashEquilibrium`, generalized ordinal Nash equilibria
   `IsGeneralizedOrdinalNashEquilibrium` under rival-dependent constraint maps
   `K : ∀ ν, RivalProfile E ν → Set (E ν)`, strict upper contour sets `strictUpperContour`
   ($U_\nu^s(x)$), and the disjointness characterization
   `isGeneralizedOrdinalNashEquilibrium_iff_disjoint_strictUpperContour`.
3. **Stampacchia quasivariational inequalities and normal cone operators** (Section 3): the
   Stampacchia quasivariational inequality solution set `svipSet` ($\mathrm{SVIP}(T, K)$), the
   nonconvex polar/normal cone `normalCone` ($\mathscr{N}_A(x)$) with its empty/nonempty piecewise
   characterization, the player normal cone correspondence `normalConeMap` ($N_\nu(x)$), the
   nonzero normal cone correspondence `nonzeroNormalConeMap` ($N_0(x)$), and the convexified
   spherical normal cone correspondence `sphericalNormalHullMap` ($T(x)$).

## Main declarations

- `Papers.arxiv_2301_12327.RivalProfile`, `Papers.arxiv_2301_12327.rivalOf`,
  `Papers.arxiv_2301_12327.insertStrategy`, `Papers.arxiv_2301_12327.combineStrategy`:
  rival strategy profiles and unilateral strategy updates on `PiLp 2 E`.
- `Papers.arxiv_2301_12327.strictPref`, `Papers.arxiv_2301_12327.inducedPref`,
  `Papers.arxiv_2301_12327.inducedStrictPref`: asymmetric preference relation $\succ_\nu$ and
  rival-induced preference relations $\succeq_{\nu, w^{-\nu}}$ and $\succ_{\nu, w^{-\nu}}$.
- `Papers.arxiv_2301_12327.IsOrdinalNashEquilibrium`, `Papers.arxiv_2301_12327.jointConstraint`,
  `Papers.arxiv_2301_12327.IsGeneralizedOrdinalNashEquilibrium`,
  `Papers.arxiv_2301_12327.strictUpperContour`,
  `Papers.arxiv_2301_12327.isGeneralizedOrdinalNashEquilibrium_iff_disjoint_strictUpperContour`:
  ordinal Nash equilibria, generalized ordinal Nash equilibria, strict upper contour sets
  $U_\nu^s(x)$, and their empty-intersection characterization.
- `Papers.arxiv_2301_12327.IsStampacchiaQVISol`, `Papers.arxiv_2301_12327.svipSet`,
  `Papers.arxiv_2301_12327.normalCone`, `Papers.arxiv_2301_12327.normalConeMap`,
  `Papers.arxiv_2301_12327.nonzeroNormalConeMap`,
  `Papers.arxiv_2301_12327.sphericalNormalHullMap`: Stampacchia quasivariational inequality
  solution set $\mathrm{SVIP}(T, K)$ and normal cone correspondences $N_\nu$, $N_0$, and $T$.

## Source correspondence

- `main.tex`, Section 2 (lines 103–133):
  `RivalProfile`, `rivalOf`, `insertStrategy`, `combineStrategy`, `strictPref`, `inducedPref`,
  `inducedStrictPref`, `IsOrdinalNashEquilibrium`, `jointConstraint`,
  `IsGeneralizedOrdinalNashEquilibrium`, `strictUpperContour`, and
  `isGeneralizedOrdinalNashEquilibrium_iff_disjoint_strictUpperContour`.
- `main.tex`, Section 3 (lines 135–158, 170, 238–240):
  `IsStampacchiaQVISol`, `svipSet`, `normalCone`, `normalConeMap`,
  `nonzeroNormalConeMap`, and `sphericalNormalHullMap`.
-/

@[expose] public section

namespace Papers.arxiv_2301_12327

section RivalProfiles

variable {ι : Type*} {E : ι → Type*}

/-- The rival strategy profile space $E_{-\nu} = \prod_{j \neq \nu} E_j$ for player $\nu \in \iota$.
-/
abbrev RivalProfile (E : ι → Type*) (ν : ι) : Type _ :=
  ∀ j : {j : ι // j ≠ ν}, E j.1

/-- Restrict a joint strategy profile $x \in \mathrm{PiLp}\ 2\ E$ to the rival profile $x^{-\nu}$
of player $\nu$. -/
def rivalOf (x : PiLp 2 E) (ν : ι) : RivalProfile E ν :=
  fun (j : {j : ι // j ≠ ν}) ↦ x j.1

/-- Definitional equality for `rivalOf`. -/
theorem rivalOf_def (x : PiLp 2 E) (ν : ι) :
    rivalOf x ν = fun (j : {j : ι // j ≠ ν}) ↦ x j.1 :=
  rfl

/-- Coordinatewise evaluation of `rivalOf`. -/
@[simp]
theorem rivalOf_apply (x : PiLp 2 E) (ν : ι) (j : {j : ι // j ≠ ν}) :
    rivalOf x ν j = x j.1 :=
  rfl

/-- Unilateral replacement $(y^\nu, x^{-\nu}) \in \mathrm{PiLp}\ 2\ E$ obtained by replacing
player $\nu$'s coordinate in $x$ with $y \in E_\nu$. -/
def insertStrategy [DecidableEq ι] (x : PiLp 2 E) (ν : ι) (y : E ν) : PiLp 2 E :=
  WithLp.toLp 2 (Function.update (WithLp.ofLp x) ν y)

/-- Definitional equality for `insertStrategy`. -/
theorem insertStrategy_def [DecidableEq ι] (x : PiLp 2 E) (ν : ι) (y : E ν) :
    insertStrategy x ν y = WithLp.toLp 2 (Function.update (WithLp.ofLp x) ν y) :=
  rfl

/-- Evaluating `insertStrategy x ν y` at player $\nu$ returns $y$. -/
@[simp]
theorem insertStrategy_apply_self [DecidableEq ι] (x : PiLp 2 E) (ν : ι) (y : E ν) :
    insertStrategy x ν y ν = y := by
  simp [insertStrategy]

/-- Evaluating `insertStrategy x ν y` at any rival player $j \neq \nu$ returns $x_j$. -/
@[simp]
theorem insertStrategy_apply_of_ne [DecidableEq ι] (x : PiLp 2 E) {ν j : ι} (hj : j ≠ ν)
    (y : E ν) :
    insertStrategy x ν y j = x j := by
  simp [insertStrategy, hj]

/-- Replacing player $\nu$'s coordinate with its existing value $x_\nu$ leaves $x$ unchanged. -/
@[simp]
theorem insertStrategy_self [DecidableEq ι] (x : PiLp 2 E) (ν : ι) :
    insertStrategy x ν (x ν) = x := by
  ext j
  by_cases hj : j = ν
  · subst hj; simp
  · simp [hj]

/-- Inserting a strategy for player $\nu$ preserves the rival profile $x^{-\nu}$. -/
@[simp]
theorem rivalOf_insertStrategy [DecidableEq ι] (x : PiLp 2 E) (ν : ι) (y : E ν) :
    rivalOf (insertStrategy x ν y) ν = rivalOf x ν := by
  ext j
  simp [j.2]

/-- Assemble a full joint strategy profile $(y^\nu, w^{-\nu}) \in \mathrm{PiLp}\ 2\ E$ from player
$\nu$'s action $y \in E_\nu$ and a rival profile $w \in \mathrm{RivalProfile}\ E\ \nu$. -/
def combineStrategy [DecidableEq ι] (ν : ι) (y : E ν) (w : RivalProfile E ν) : PiLp 2 E :=
  WithLp.toLp 2 fun j ↦ if hj : j = ν then hj ▸ y else w ⟨j, hj⟩

/-- Definitional equality for `combineStrategy`. -/
theorem combineStrategy_def [DecidableEq ι] (ν : ι) (y : E ν) (w : RivalProfile E ν) :
    combineStrategy ν y w = WithLp.toLp 2 fun j ↦ if hj : j = ν then hj ▸ y else w ⟨j, hj⟩ :=
  rfl

/-- Evaluating `combineStrategy ν y w` at player $\nu$ yields $y$. -/
@[simp]
theorem combineStrategy_apply_self [DecidableEq ι] (ν : ι) (y : E ν) (w : RivalProfile E ν) :
    combineStrategy ν y w ν = y := by
  simp [combineStrategy]

/-- Evaluating `combineStrategy ν y w` at any rival $j \neq \nu$ yields $w_j$. -/
@[simp]
theorem combineStrategy_apply_of_ne [DecidableEq ι] {ν j : ι} (hj : j ≠ ν) (y : E ν)
    (w : RivalProfile E ν) :
    combineStrategy ν y w j = w ⟨j, hj⟩ := by
  simp [combineStrategy, hj]

/-- Combining $y^\nu$ with `rivalOf x ν` coincides with `insertStrategy x ν y`. -/
@[simp]
theorem combineStrategy_rivalOf_eq_insertStrategy [DecidableEq ι] (x : PiLp 2 E) (ν : ι)
    (y : E ν) :
    combineStrategy ν y (rivalOf x ν) = insertStrategy x ν y := by
  ext j
  by_cases hj : j = ν
  · subst hj; simp
  · simp [hj]

/-- Reassembling `(x ν, rivalOf x ν)` recovers `x`. -/
theorem combineStrategy_self_rivalOf [DecidableEq ι] (x : PiLp 2 E) (ν : ι) :
    combineStrategy ν (x ν) (rivalOf x ν) = x := by
  simp

end RivalProfiles

section PreferencesAndEquilibria

variable {ι : Type*} {E : ι → Type*}

/-- Asymmetric (strict) part $x \succ_\nu y$ of player $\nu$'s preference relation
$\succeq_\nu$ on $\mathrm{PiLp}\ 2\ E$, defined by $x \succeq_\nu y \land \neg (y \succeq_\nu x)$.
-/
def strictPref (pref : ι → PiLp 2 E → PiLp 2 E → Prop) (ν : ι) (x y : PiLp 2 E) : Prop :=
  pref ν x y ∧ ¬ pref ν y x

/-- Definitional equality for `strictPref`. -/
theorem strictPref_def (pref : ι → PiLp 2 E → PiLp 2 E → Prop) (ν : ι) (x y : PiLp 2 E) :
    strictPref pref ν x y = (pref ν x y ∧ ¬ pref ν y x) :=
  rfl

/-- Logical characterization of `strictPref`. -/
@[simp]
theorem strictPref_iff {pref : ι → PiLp 2 E → PiLp 2 E → Prop} {ν : ι} {x y : PiLp 2 E} :
    strictPref pref ν x y ↔ pref ν x y ∧ ¬ pref ν y x :=
  Iff.rfl

/-- Strict preference is irreflexive. -/
theorem strictPref_irrefl (pref : ι → PiLp 2 E → PiLp 2 E → Prop) (ν : ι) (x : PiLp 2 E) :
    ¬ strictPref pref ν x x :=
  fun h ↦ h.2 h.1

/-- Induced preference relation $y_1^\nu \succeq_{\nu, w^{-\nu}} y_2^\nu$ on $E_\nu$ given rival
strategies $w^{-\nu}$, defined by $(y_1^\nu, w^{-\nu}) \succeq_\nu (y_2^\nu, w^{-\nu})$. -/
def inducedPref [DecidableEq ι] (pref : ι → PiLp 2 E → PiLp 2 E → Prop) (ν : ι)
    (w : RivalProfile E ν) (y₁ y₂ : E ν) : Prop :=
  pref ν (combineStrategy ν y₁ w) (combineStrategy ν y₂ w)

/-- Definitional equality for `inducedPref`. -/
theorem inducedPref_def [DecidableEq ι] (pref : ι → PiLp 2 E → PiLp 2 E → Prop) (ν : ι)
    (w : RivalProfile E ν) (y₁ y₂ : E ν) :
    inducedPref pref ν w y₁ y₂ = pref ν (combineStrategy ν y₁ w) (combineStrategy ν y₂ w) :=
  rfl

/-- Logical characterization of `inducedPref`. -/
@[simp]
theorem inducedPref_iff [DecidableEq ι] {pref : ι → PiLp 2 E → PiLp 2 E → Prop} {ν : ι}
    {w : RivalProfile E ν} {y₁ y₂ : E ν} :
    inducedPref pref ν w y₁ y₂ ↔ pref ν (combineStrategy ν y₁ w) (combineStrategy ν y₂ w) :=
  Iff.rfl

/-- Asymmetric part $y_1^\nu \succ_{\nu, w^{-\nu}} y_2^\nu$ of the induced preference relation
$\succeq_{\nu, w^{-\nu}}$ on $E_\nu$. -/
def inducedStrictPref [DecidableEq ι] (pref : ι → PiLp 2 E → PiLp 2 E → Prop) (ν : ι)
    (w : RivalProfile E ν) (y₁ y₂ : E ν) : Prop :=
  inducedPref pref ν w y₁ y₂ ∧ ¬ inducedPref pref ν w y₂ y₁

/-- Definitional equality for `inducedStrictPref`. -/
theorem inducedStrictPref_def [DecidableEq ι] (pref : ι → PiLp 2 E → PiLp 2 E → Prop) (ν : ι)
    (w : RivalProfile E ν) (y₁ y₂ : E ν) :
    inducedStrictPref pref ν w y₁ y₂ =
      (inducedPref pref ν w y₁ y₂ ∧ ¬ inducedPref pref ν w y₂ y₁) :=
  rfl

/-- Logical characterization of `inducedStrictPref` in terms of `strictPref`. -/
@[simp]
theorem inducedStrictPref_iff_strictPref [DecidableEq ι] {pref : ι → PiLp 2 E → PiLp 2 E → Prop}
    {ν : ι} {w : RivalProfile E ν} {y₁ y₂ : E ν} :
    inducedStrictPref pref ν w y₁ y₂ ↔
      strictPref pref ν (combineStrategy ν y₁ w) (combineStrategy ν y₂ w) :=
  Iff.rfl

/-- Induced strict preference is irreflexive. -/
theorem inducedStrictPref_irrefl [DecidableEq ι] (pref : ι → PiLp 2 E → PiLp 2 E → Prop) (ν : ι)
    (w : RivalProfile E ν) (y : E ν) :
    ¬ inducedStrictPref pref ν w y y :=
  fun h ↦ h.2 h.1

/-- A strategy profile $\hat{x} \in \prod_{\nu \in \iota} X_\nu$ is an *ordinal Nash equilibrium*
if for every player $\nu \in \iota$, no deviation $y^\nu \in X_\nu$ satisfies
$y^\nu \succ_{\nu, \hat{x}^{-\nu}} \hat{x}^\nu$. -/
def IsOrdinalNashEquilibrium [DecidableEq ι] (X : ∀ ν, Set (E ν))
    (pref : ι → PiLp 2 E → PiLp 2 E → Prop) (x : PiLp 2 E) : Prop :=
  x ∈ GameTheory.piLpStrategySet X ∧
    ∀ ν : ι, ∀ y ∈ X ν, ¬ inducedStrictPref pref ν (rivalOf x ν) y (x ν)

/-- Definitional equality for `IsOrdinalNashEquilibrium`. -/
theorem isOrdinalNashEquilibrium_def [DecidableEq ι] (X : ∀ ν, Set (E ν))
    (pref : ι → PiLp 2 E → PiLp 2 E → Prop) (x : PiLp 2 E) :
    IsOrdinalNashEquilibrium X pref x =
      (x ∈ GameTheory.piLpStrategySet X ∧
        ∀ ν : ι, ∀ y ∈ X ν, ¬ inducedStrictPref pref ν (rivalOf x ν) y (x ν)) :=
  rfl

/-- Logical characterization of `IsOrdinalNashEquilibrium`. -/
@[simp]
theorem isOrdinalNashEquilibrium_iff [DecidableEq ι] {X : ∀ ν, Set (E ν)}
    {pref : ι → PiLp 2 E → PiLp 2 E → Prop} {x : PiLp 2 E} :
    IsOrdinalNashEquilibrium X pref x ↔
      (∀ ν, x ν ∈ X ν) ∧ ∀ ν : ι, ∀ y ∈ X ν, ¬ inducedStrictPref pref ν (rivalOf x ν) y (x ν) :=
  Iff.rfl

/-- The joint feasible set correspondence $K(x) = \prod_{\nu \in \iota} K_\nu(x^{-\nu})$ in
$\mathrm{PiLp}\ 2\ E$ induced by the rival-dependent constraint maps
$K_\nu : E_{-\nu} \rightrightarrows E_\nu$. -/
def jointConstraint (K : ∀ ν, RivalProfile E ν → Set (E ν)) (x : PiLp 2 E) : Set (PiLp 2 E) :=
  GameTheory.piLpStrategySet fun ν ↦ K ν (rivalOf x ν)

/-- Definitional equality for `jointConstraint`. -/
theorem jointConstraint_def (K : ∀ ν, RivalProfile E ν → Set (E ν)) (x : PiLp 2 E) :
    jointConstraint K x = GameTheory.piLpStrategySet fun ν ↦ K ν (rivalOf x ν) :=
  rfl

/-- Membership characterization for `jointConstraint`. -/
@[simp]
theorem mem_jointConstraint_iff {K : ∀ ν, RivalProfile E ν → Set (E ν)} {x y : PiLp 2 E} :
    y ∈ jointConstraint K x ↔ ∀ ν, y ν ∈ K ν (rivalOf x ν) :=
  Iff.rfl

/-- A strategy profile $\hat{x} \in K(\hat{x}) = \prod_{\nu \in \iota} K_\nu(\hat{x}^{-\nu})$ is
a *generalized ordinal Nash equilibrium* if for every player $\nu \in \iota$, there is no
$y^\nu \in K_\nu(\hat{x}^{-\nu})$ such that $y^\nu \succ_{\nu, \hat{x}^{-\nu}} \hat{x}^\nu$. -/
def IsGeneralizedOrdinalNashEquilibrium [DecidableEq ι] (K : ∀ ν, RivalProfile E ν → Set (E ν))
    (pref : ι → PiLp 2 E → PiLp 2 E → Prop) (x : PiLp 2 E) : Prop :=
  x ∈ jointConstraint K x ∧
    ∀ ν : ι, ∀ y ∈ K ν (rivalOf x ν), ¬ inducedStrictPref pref ν (rivalOf x ν) y (x ν)

/-- Definitional equality for `IsGeneralizedOrdinalNashEquilibrium`. -/
theorem isGeneralizedOrdinalNashEquilibrium_def [DecidableEq ι]
    (K : ∀ ν, RivalProfile E ν → Set (E ν)) (pref : ι → PiLp 2 E → PiLp 2 E → Prop)
    (x : PiLp 2 E) :
    IsGeneralizedOrdinalNashEquilibrium K pref x =
      (x ∈ jointConstraint K x ∧
        ∀ ν : ι, ∀ y ∈ K ν (rivalOf x ν), ¬ inducedStrictPref pref ν (rivalOf x ν) y (x ν)) :=
  rfl

/-- Logical characterization of `IsGeneralizedOrdinalNashEquilibrium`. -/
@[simp]
theorem isGeneralizedOrdinalNashEquilibrium_iff [DecidableEq ι]
    {K : ∀ ν, RivalProfile E ν → Set (E ν)} {pref : ι → PiLp 2 E → PiLp 2 E → Prop}
    {x : PiLp 2 E} :
    IsGeneralizedOrdinalNashEquilibrium K pref x ↔
      x ∈ jointConstraint K x ∧
        ∀ ν : ι, ∀ y ∈ K ν (rivalOf x ν), ¬ inducedStrictPref pref ν (rivalOf x ν) y (x ν) :=
  Iff.rfl

/-- A generalized ordinal Nash equilibrium with constant constraint sets $K_\nu(w) = X_\nu$ is an
ordinal Nash equilibrium. -/
theorem isGeneralizedOrdinalNashEquilibrium_const_iff [DecidableEq ι] {X : ∀ ν, Set (E ν)}
    {pref : ι → PiLp 2 E → PiLp 2 E → Prop} {x : PiLp 2 E} :
    IsGeneralizedOrdinalNashEquilibrium (fun ν _ ↦ X ν) pref x ↔
      IsOrdinalNashEquilibrium X pref x :=
  Iff.rfl

/-- The strict upper contour set $U_\nu^s(x) = \{y^\nu \in E_\nu : y^\nu \succ_{\nu, x^{-\nu}}
x^\nu\}$ of player $\nu$ at profile $x$. -/
def strictUpperContour [DecidableEq ι] (pref : ι → PiLp 2 E → PiLp 2 E → Prop) (ν : ι)
    (x : PiLp 2 E) : Set (E ν) :=
  {y : E ν | inducedStrictPref pref ν (rivalOf x ν) y (x ν)}

/-- Definitional equality for `strictUpperContour`. -/
theorem strictUpperContour_def [DecidableEq ι] (pref : ι → PiLp 2 E → PiLp 2 E → Prop) (ν : ι)
    (x : PiLp 2 E) :
    strictUpperContour pref ν x = {y : E ν | inducedStrictPref pref ν (rivalOf x ν) y (x ν)} :=
  rfl

/-- Membership characterization for `strictUpperContour`. -/
@[simp]
theorem mem_strictUpperContour_iff [DecidableEq ι] {pref : ι → PiLp 2 E → PiLp 2 E → Prop} {ν : ι}
    {x : PiLp 2 E} {y : E ν} :
    y ∈ strictUpperContour pref ν x ↔ strictPref pref ν (insertStrategy x ν y) x := by
  simp [strictUpperContour]

/-- Player $\nu$'s own coordinate $x_\nu$ never belongs to $U_\nu^s(x)$. -/
theorem self_notMem_strictUpperContour [DecidableEq ι] (pref : ι → PiLp 2 E → PiLp 2 E → Prop)
    (ν : ι) (x : PiLp 2 E) :
    x ν ∉ strictUpperContour pref ν x := by
  simp

/-- Section 2 equivalence: $\hat{x} \in K(\hat{x})$ is a generalized ordinal Nash equilibrium if
and only if $U_\nu^s(\hat{x}) \cap K_\nu(\hat{x}^{-\nu}) = \emptyset$ for all $\nu \in \iota$. -/
theorem isGeneralizedOrdinalNashEquilibrium_iff_disjoint_strictUpperContour [DecidableEq ι]
    {K : ∀ ν, RivalProfile E ν → Set (E ν)} {pref : ι → PiLp 2 E → PiLp 2 E → Prop}
    {x : PiLp 2 E} :
    IsGeneralizedOrdinalNashEquilibrium K pref x ↔
      x ∈ jointConstraint K x ∧
        ∀ ν : ι, Disjoint (strictUpperContour pref ν x) (K ν (rivalOf x ν)) := by
  simp only [isGeneralizedOrdinalNashEquilibrium_iff, Set.disjoint_left, strictUpperContour,
    Set.mem_ofPred_eq]
  refine and_congr_right fun _ ↦ forall_congr' fun _ ↦ ?_
  exact ⟨fun h y hyU hyK ↦ h y hyK hyU, fun h y hyK hyU ↦ h hyU hyK⟩

end PreferencesAndEquilibria

section QuasivariationalAndNormalCones

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- A point $\hat{x} \in X$ solves the *Stampacchia quasivariational inequality problem*
$\mathrm{SVIP}(T, K)$ if $\hat{x} \in K(\hat{x})$ and there exists $\hat{x}^* \in T(\hat{x})$ such
that $\langle \hat{x}^*, y - \hat{x} \rangle \ge 0$ for all $y \in K(\hat{x})$. -/
def IsStampacchiaQVISol (T K : V → Set V) (x : V) : Prop :=
  x ∈ K x ∧ ∃ xStar ∈ T x, ∀ y ∈ K x, 0 ≤ inner ℝ xStar (y - x)

/-- Definitional equality for `IsStampacchiaQVISol`. -/
theorem isStampacchiaQVISol_def (T K : V → Set V) (x : V) :
    IsStampacchiaQVISol T K x = (x ∈ K x ∧ ∃ xStar ∈ T x, ∀ y ∈ K x, 0 ≤ inner ℝ xStar (y - x)) :=
  rfl

/-- Logical characterization of `IsStampacchiaQVISol`. -/
@[simp]
theorem isStampacchiaQVISol_iff {T K : V → Set V} {x : V} :
    IsStampacchiaQVISol T K x ↔ x ∈ K x ∧ ∃ xStar ∈ T x, ∀ y ∈ K x, 0 ≤ inner ℝ xStar (y - x) :=
  Iff.rfl

/-- The solution set $\mathrm{SVIP}(T, K) = \{x \in V : \mathrm{IsStampacchiaQVISol}\ T\ K\ x\}$. -/
def svipSet (T K : V → Set V) : Set V :=
  {x : V | IsStampacchiaQVISol T K x}

/-- Definitional equality for `svipSet`. -/
theorem svipSet_def (T K : V → Set V) :
    svipSet T K = {x : V | IsStampacchiaQVISol T K x} :=
  rfl

/-- Membership characterization for `svipSet`. -/
@[simp]
theorem mem_svipSet_iff {T K : V → Set V} {x : V} :
    x ∈ svipSet T K ↔ IsStampacchiaQVISol T K x :=
  Iff.rfl

/-- Relation between `IsStampacchiaQVISol` and `GameTheory.IsVariationalInequalitySol`:
$x \in \mathrm{SVIP}(T, K)$ if and only if there exists $x^* \in T(x)$ such that $x$ solves the
constant-operator variational inequality $\mathrm{VI}(K(x), \text{const } x^*)$. -/
theorem isStampacchiaQVISol_iff_exists_isVariationalInequalitySol {T K : V → Set V} {x : V} :
    IsStampacchiaQVISol T K x ↔
      ∃ xStar ∈ T x, GameTheory.IsVariationalInequalitySol (K x) (fun _ ↦ xStar) x := by
  simp only [isStampacchiaQVISol_iff, GameTheory.isVariationalInequalitySol_iff]
  constructor
  · rintro ⟨hxK, xStar, hxStar, hvi⟩
    exact ⟨xStar, hxStar, hxK, hvi⟩
  · rintro ⟨xStar, hxStar, hxK, hvi⟩
    exact ⟨hxK, xStar, hxStar, hvi⟩

/-- The normal cone $\mathscr{N}_A(x) = \{x^* \in V : \langle x^*, y - x \rangle \le 0,
\forall y \in A\}$ of an arbitrary subset $A \subseteq V$ at $x \in V$ (without requiring
convexity, closedness, or $x \in A$). -/
def normalCone (A : Set V) (x : V) : Set V :=
  {xStar : V | ∀ y ∈ A, inner ℝ xStar (y - x) ≤ 0}

/-- Definitional equality for `normalCone`. -/
theorem normalCone_def (A : Set V) (x : V) :
    normalCone A x = {xStar : V | ∀ y ∈ A, inner ℝ xStar (y - x) ≤ 0} :=
  rfl

/-- Membership characterization for `normalCone`. -/
@[simp]
theorem mem_normalCone_iff {A : Set V} {x xStar : V} :
    xStar ∈ normalCone A x ↔ ∀ y ∈ A, inner ℝ xStar (y - x) ≤ 0 :=
  Iff.rfl

/-- Piecewise characterization of `normalCone` when $A = \emptyset$: $\mathscr{N}_\emptyset(x) = V$.
-/
@[simp]
theorem normalCone_empty (x : V) :
    normalCone (∅ : Set V) x = Set.univ := by
  ext xStar
  simp

/-- Piecewise characterization of `normalCone` when $A \neq \emptyset$. -/
theorem normalCone_of_nonempty {A : Set V} (_hA : A.Nonempty) (x : V) :
    normalCone A x = {xStar : V | ∀ y ∈ A, inner ℝ xStar (y - x) ≤ 0} :=
  rfl

/-- Zero always belongs to $\mathscr{N}_A(x)$. -/
theorem zero_mem_normalCone (A : Set V) (x : V) :
    (0 : V) ∈ normalCone A x := by
  simp

/-- Positive scalar multiples preserve membership in $\mathscr{N}_A(x)$. -/
theorem smul_mem_normalCone {A : Set V} {x xStar : V} (hxStar : xStar ∈ normalCone A x)
    {c : ℝ} (hc : 0 ≤ c) :
    c • xStar ∈ normalCone A x := by
  intro y hy
  rw [inner_smul_left]
  exact mul_nonpos_of_nonneg_of_nonpos hc (hxStar y hy)

/-- Addition preserves membership in $\mathscr{N}_A(x)$. -/
theorem add_mem_normalCone {A : Set V} {x xStar₁ xStar₂ : V}
    (h₁ : xStar₁ ∈ normalCone A x) (h₂ : xStar₂ ∈ normalCone A x) :
    xStar₁ + xStar₂ ∈ normalCone A x := by
  intro y hy
  rw [inner_add_left]
  exact add_nonpos (h₁ y hy) (h₂ y hy)

/-- If $A$ is open and $x^* \in \mathscr{N}_A(x)$ with $x^* \neq 0$, then the inequality
$\langle x^*, y - x \rangle < 0$ holds strictly for every $y \in A$. -/
theorem inner_lt_zero_of_mem_normalCone_of_isOpen {A : Set V} (hA : IsOpen A) {x xStar y : V}
    (hxStar : xStar ∈ normalCone A x) (hne : xStar ≠ 0) (hy : y ∈ A) :
    inner ℝ xStar (y - x) < 0 := by
  have hle : inner ℝ xStar (y - x) ≤ 0 := hxStar y hy
  rcases lt_or_eq_of_le hle with hlt | heq
  · exact hlt
  · exfalso
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hA y hy
    have hnorm_pos : 0 < ‖xStar‖ := norm_pos_iff.mpr hne
    set t : ℝ := r / (2 * ‖xStar‖)
    have ht_pos : 0 < t := div_pos hr (by positivity)
    have hy'_mem : y + t • xStar ∈ A := by
      apply hball
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg ht_pos.le]
      calc t * ‖xStar‖ = r / 2 := by
            dsimp [t]
            field_simp [hnorm_pos.ne']
        _ < r := half_lt_self hr
    have hle' := hxStar (y + t • xStar) hy'_mem
    have hadd : y + t • xStar - x = (y - x) + t • xStar := by abel
    rw [hadd, inner_add_right, inner_smul_right, heq, zero_add,
      real_inner_self_eq_norm_sq] at hle'
    have hpos : 0 < t * ‖xStar‖ ^ 2 := mul_pos ht_pos (sq_pos_of_pos hnorm_pos)
    linarith

/-- If $A$ is open and nonempty, and both $x^* \in \mathscr{N}_A(x)$ and
$-x^* \in \mathscr{N}_A(x)$, then $x^* = 0$. -/
theorem eq_zero_of_mem_normalCone_of_neg_mem_of_isOpen_of_nonempty {A : Set V} (hA : IsOpen A)
    (hAne : A.Nonempty) {x xStar : V}
    (hpos : xStar ∈ normalCone A x) (hneg : -xStar ∈ normalCone A x) :
    xStar = 0 := by
  by_contra hne
  obtain ⟨y, hy⟩ := hAne
  have h1 : inner ℝ xStar (y - x) < 0 :=
    inner_lt_zero_of_mem_normalCone_of_isOpen hA hpos hne hy
  have h2 : inner ℝ (-xStar) (y - x) ≤ 0 := hneg y hy
  rw [inner_neg_left] at h2
  linarith

/-- If $A$ is open and nonempty, then $0 \notin \mathrm{conv}(\mathscr{N}_A(x) \cap S(0, 1))$.
-/
theorem zero_notMem_convexHull_normalCone_inter_sphere_of_isOpen_of_nonempty {A : Set V}
    (hA : IsOpen A) (hAne : A.Nonempty) (x : V) :
    (0 : V) ∉ convexHull ℝ (normalCone A x ∩ Metric.sphere (0 : V) 1) := by
  classical
  rw [mem_convexHull_iff_exists_fintype]
  rintro ⟨κ, _, t, z, ht_nonneg, ht_sum, hz_mem, hz_sum⟩
  have hex : ∃ j : κ, t j ≠ 0 := by
    by_contra hall
    push Not at hall
    simp [hall] at ht_sum
  obtain ⟨j, hj⟩ := hex
  have hj_pos : 0 < t j := lt_of_le_of_ne (ht_nonneg j) (Ne.symm hj)
  have h_eq : -z j = ∑ i ∈ Finset.univ.erase j, (t i / t j) • z i := by
    have hsplit : ∑ i : κ, t i • z i = t j • z j + ∑ i ∈ Finset.univ.erase j, t i • z i := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
    rw [hsplit] at hz_sum
    have hneg_smul : -(t j • z j) = ∑ i ∈ Finset.univ.erase j, t i • z i :=
      eq_of_sub_eq_zero (by simpa [sub_eq_add_neg, add_comm] using hz_sum)
    calc -z j = (t j)⁻¹ • -(t j • z j) := by
          rw [smul_neg, inv_smul_smul₀ hj]
      _ = (t j)⁻¹ • ∑ i ∈ Finset.univ.erase j, t i • z i := by rw [hneg_smul]
      _ = ∑ i ∈ Finset.univ.erase j, (t i / t j) • z i := by
          rw [Finset.smul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [smul_smul, div_eq_inv_mul]
  have hz_neg_cone : -z j ∈ normalCone A x := by
    rw [h_eq]
    refine Finset.sum_induction _ (fun v ↦ v ∈ normalCone A x)
      (fun a b ha hb ↦ add_mem_normalCone ha hb) (zero_mem_normalCone A x) fun i _ ↦ ?_
    exact smul_mem_normalCone (hz_mem i).1 (div_nonneg (ht_nonneg i) hj_pos.le)
  have hzj_zero : z j = 0 :=
    eq_zero_of_mem_normalCone_of_neg_mem_of_isOpen_of_nonempty hA hAne (hz_mem j).1 hz_neg_cone
  have hzj_norm : ‖z j‖ = 1 := by
    simpa [Metric.mem_sphere] using (hz_mem j).2
  rw [hzj_zero, norm_zero] at hzj_norm
  norm_num at hzj_norm

section PlayerNormalConeMaps

variable {ι : Type*} [DecidableEq ι] {E : ι → Type*}
  [∀ ν, NormedAddCommGroup (E ν)] [∀ ν, InnerProductSpace ℝ (E ν)]

/-- Player $\nu$'s normal cone map $N_\nu : \mathrm{PiLp}\ 2\ E \rightrightarrows E_\nu$ defined
by $N_\nu(x) = \mathscr{N}_{U_\nu^s(x)}(x^\nu)$. -/
def normalConeMap (pref : ι → PiLp 2 E → PiLp 2 E → Prop) (ν : ι) (x : PiLp 2 E) : Set (E ν) :=
  normalCone (strictUpperContour pref ν x) (x ν)

/-- Definitional equality for `normalConeMap`. -/
theorem normalConeMap_def (pref : ι → PiLp 2 E → PiLp 2 E → Prop) (ν : ι) (x : PiLp 2 E) :
    normalConeMap pref ν x = normalCone (strictUpperContour pref ν x) (x ν) :=
  rfl

/-- Membership characterization for `normalConeMap`. -/
@[simp]
theorem mem_normalConeMap_iff {pref : ι → PiLp 2 E → PiLp 2 E → Prop} {ν : ι}
    {x : PiLp 2 E} {xStar : E ν} :
    xStar ∈ normalConeMap pref ν x ↔
      ∀ y ∈ strictUpperContour pref ν x, inner ℝ xStar (y - x ν) ≤ 0 :=
  Iff.rfl

/-- When $U_\nu^s(x) = \emptyset$, $N_\nu(x) = E_\nu$. -/
theorem normalConeMap_eq_univ_of_strictUpperContour_eq_empty
    {pref : ι → PiLp 2 E → PiLp 2 E → Prop} {ν : ι} {x : PiLp 2 E}
    (hempty : strictUpperContour pref ν x = ∅) :
    normalConeMap pref ν x = Set.univ := by
  simp [normalConeMap, hempty]

/-- The nonzero normal cone correspondence $N_0(x) = \prod_{\nu \in \iota} (N_\nu(x) \setminus
\{0_\nu\})$ in $\mathrm{PiLp}\ 2\ E$ from Theorem 3.1. -/
def nonzeroNormalConeMap (pref : ι → PiLp 2 E → PiLp 2 E → Prop) (x : PiLp 2 E) :
    Set (PiLp 2 E) :=
  GameTheory.piLpStrategySet fun ν ↦ normalConeMap pref ν x \ {0}

/-- Definitional equality for `nonzeroNormalConeMap`. -/
theorem nonzeroNormalConeMap_def (pref : ι → PiLp 2 E → PiLp 2 E → Prop) (x : PiLp 2 E) :
    nonzeroNormalConeMap pref x =
      GameTheory.piLpStrategySet fun ν ↦ normalConeMap pref ν x \ {0} :=
  rfl

/-- Membership characterization for `nonzeroNormalConeMap`. -/
@[simp]
theorem mem_nonzeroNormalConeMap_iff {pref : ι → PiLp 2 E → PiLp 2 E → Prop}
    {x xStar : PiLp 2 E} :
    xStar ∈ nonzeroNormalConeMap pref x ↔
      ∀ ν, xStar ν ∈ normalConeMap pref ν x ∧ xStar ν ≠ 0 :=
  Iff.rfl

/-- The convexified spherical normal cone correspondence
$T(x) = \prod_{\nu \in \iota} \mathrm{conv}(N_\nu(x) \cap S_\nu(0, 1))$ in
$\mathrm{PiLp}\ 2\ E$ from Section 3.2. -/
def sphericalNormalHullMap (pref : ι → PiLp 2 E → PiLp 2 E → Prop) (x : PiLp 2 E) :
    Set (PiLp 2 E) :=
  GameTheory.piLpStrategySet fun ν ↦
    convexHull ℝ (normalConeMap pref ν x ∩ Metric.sphere (0 : E ν) 1)

/-- Definitional equality for `sphericalNormalHullMap`. -/
theorem sphericalNormalHullMap_def (pref : ι → PiLp 2 E → PiLp 2 E → Prop) (x : PiLp 2 E) :
    sphericalNormalHullMap pref x =
      GameTheory.piLpStrategySet fun ν ↦
        convexHull ℝ (normalConeMap pref ν x ∩ Metric.sphere (0 : E ν) 1) :=
  rfl

/-- Membership characterization for `sphericalNormalHullMap`. -/
@[simp]
theorem mem_sphericalNormalHullMap_iff {pref : ι → PiLp 2 E → PiLp 2 E → Prop}
    {x xStar : PiLp 2 E} :
    xStar ∈ sphericalNormalHullMap pref x ↔
      ∀ ν, xStar ν ∈ convexHull ℝ (normalConeMap pref ν x ∩ Metric.sphere (0 : E ν) 1) :=
  Iff.rfl

end PlayerNormalConeMaps

end QuasivariationalAndNormalCones

end Papers.arxiv_2301_12327
