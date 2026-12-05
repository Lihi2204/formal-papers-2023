module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marwa El Halabi, George Orfanides, Tim
   Hoheisel, "Difference of Submodular Minimization via DC Programming", arXiv:2305.11046 (v1),
   https://arxiv.org/abs/2305.11046. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Combinatorial.LovaszSubdifferential
public import PaperLib.Optimization.VariationalAnalysis.StrongEpsSubdifferential

import TauCeti.Analysis.Convex.EffectiveDomain
import TauCeti.Analysis.Convex.FenchelMoreau

/-!
# Preliminaries on DS Minimization, Lovász Extensions, and DC Programming

Formalization of Section 2 (`preliminaries.tex`) of El Halabi, Orfanides, and Hoheisel
(`arXiv:2305.11046v1`): approximate discrete local and strong local minima of set functions,
the Euclidean unit hypercube `[0, 1]^E`, `{0, 1}`-indicators and level-set rounding, all seven
properties of the Lovász extension, approximate Fenchel–Young subdifferential duality,
well-definedness of approximate DCA, and local optimality bounds from approximate criticality
and strong criticality under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2305_11046.IsEpsLocalMin`,
  `Papers.arxiv_2305_11046.IsEpsStrongLocalMin`: `ε`-local and `ε`-strong local minima of a
  set function, monotonicity in `ε`, and `IsEpsStrongLocalMin.isEpsLocalMin`.
* `Papers.arxiv_2305_11046.indicatorLp`, `Papers.arxiv_2305_11046.hypercubeSet`,
  `Papers.arxiv_2305_11046.roundSetWith`, `Papers.arxiv_2305_11046.roundSet`:
  Euclidean `{0, 1}`-indicators, unit hypercube `[0, 1]^E` (convexity, compactness, diameter
  `√|E|`), hypercube rounding, and all seven items of the Lovász extension summary proposition.
* `Papers.arxiv_2305_11046.domSubdiff`, `Papers.arxiv_2305_11046.domEpsSubdiff`,
  `Papers.arxiv_2305_11046.fenchelDualPairs_iff`, `Papers.arxiv_2305_11046.dca_wellDefined`,
  `Papers.arxiv_2305_11046.isCriticalPoint_iff_isStrongCriticalPoint_of_singleton`,
  `Papers.arxiv_2305_11046.localOptCondition_inter`,
  `Papers.arxiv_2305_11046.localOptCondition_strongCritical`: subdifferential domains,
  approximate Fenchel–Young duality, well-definedness of approximate DCA, equivalence of weak and
  strong criticality under singleton `∂h(x)`, and local optimality bounds.

## Source correspondence

Formalizes Section 2 (`preliminaries.tex`) of El Halabi–Orfanides–Hoheisel (`arXiv:2305.11046v1`):

* `preliminaries.tex`: `IsEpsLocalMin`, `IsEpsStrongLocalMin`,
  `IsEpsStrongLocalMin.isEpsLocalMin`.
* `preliminaries.tex`:
  `indicatorLp`, `hypercubeSet`, `roundSetWith`, `roundSet`,
  `lovaszExtension_indicatorLp_of_map_empty`, `lovaszExtension_sub_left`,
  `sInf_lovaszExtension_hypercubeSet_eq_sInf_range`, `isLeast_lovaszExtension_hypercubeSet`,
  `roundSetWith_le_lovaszExtension`, `roundSet_le_lovaszExtension`,
  `isMinOn_indicatorLp_of_isMinOn`, `isMinOn_roundSet_of_isMinOn_hypercubeSet`,
  `convexOn_lovaszExtension_euclidean_iff`, `isGreatest_lovaszExtension_basePolyhedron`,
  `greedyVec_mem_subdifferential_lovaszExtension_euclidean`,
  `lovaszExtension_lipschitz_three_mul_sup`, `lovaszExtension_lipschitz_univ_of_monotone`.
* `preliminaries.tex`: `domSubdiff`, `domEpsSubdiff`,
  `fenchelDualPairs_iff`, `dca_wellDefined`,
  `isCriticalPoint_iff_isStrongCriticalPoint_of_singleton`, `localOptCondition_inter`,
  `localOptCondition_strongCritical`.
-/

public section
noncomputable section

open Filter Set Topology Optimization
open scoped BigOperators NNReal RealInnerProductSpace

namespace Papers.arxiv_2305_11046

/-! ### Approximate local and strong local minima of set functions -/

section DiscreteLocalMinima

variable {E : Type*}

/-- A set `X : Finset E` is an `ε`-*local minimum* of `F : Finset E → ℝ` (`0 ≤ ε`) if inserting
any element outside `X` or removing any element of `X` reduces `F` by at most `ε`. -/
def IsEpsLocalMin [DecidableEq E] (F : Finset E → ℝ) (ε : ℝ) (X : Finset E) : Prop :=
  0 ≤ ε ∧ (∀ i : E, i ∉ X → F X ≤ F (insert i X) + ε) ∧
    (∀ i ∈ X, F X ≤ F (X.erase i) + ε)

/-- Definitional unfolding of `IsEpsLocalMin`. -/
theorem isEpsLocalMin_def [DecidableEq E] (F : Finset E → ℝ) (ε : ℝ) (X : Finset E) :
    IsEpsLocalMin F ε X ↔
      0 ≤ ε ∧ (∀ i : E, i ∉ X → F X ≤ F (insert i X) + ε) ∧
        (∀ i ∈ X, F X ≤ F (X.erase i) + ε) :=
  Iff.rfl

@[simp, grind =]
theorem isEpsLocalMin_iff [DecidableEq E] {F : Finset E → ℝ} {ε : ℝ} {X : Finset E} :
    IsEpsLocalMin F ε X ↔
      0 ≤ ε ∧ (∀ i : E, i ∉ X → F X ≤ F (insert i X) + ε) ∧
        (∀ i ∈ X, F X ≤ F (X.erase i) + ε) :=
  Iff.rfl

/-- Any tolerance `ε` in `IsEpsLocalMin F ε X` is nonnegative. -/
theorem IsEpsLocalMin.nonneg [DecidableEq E] {F : Finset E → ℝ} {ε : ℝ} {X : Finset E}
    (h : IsEpsLocalMin F ε X) : 0 ≤ ε :=
  h.1

/-- Monotonicity of `IsEpsLocalMin` in `ε`. -/
theorem IsEpsLocalMin.mono [DecidableEq E] {F : Finset E → ℝ} {ε₁ ε₂ : ℝ} {X : Finset E}
    (hε : ε₁ ≤ ε₂) (h : IsEpsLocalMin F ε₁ X) : IsEpsLocalMin F ε₂ X :=
  ⟨h.1.trans hε,
    fun i hi ↦ (h.2.1 i hi).trans (add_le_add_right hε _),
    fun i hi ↦ (h.2.2 i hi).trans (add_le_add_right hε _)⟩

/-- Equivalence between `IsEpsLocalMin F ε X` and single-element symmetric-difference bounds
`|Y ∆ X| = 1 → F X ≤ F Y + ε` for `0 ≤ ε`. -/
theorem isEpsLocalMin_iff_symmDiff_card_eq_one [DecidableEq E] {F : Finset E → ℝ} {ε : ℝ}
    {X : Finset E} :
    IsEpsLocalMin F ε X ↔
      0 ≤ ε ∧ ∀ Y : Finset E, (symmDiff Y X).card = 1 → F X ≤ F Y + ε := by
  rw [isEpsLocalMin_iff]
  refine and_congr_right fun _ ↦ ⟨fun ⟨hins, her⟩ Y hcard ↦ ?_, fun h ↦ ⟨?_, ?_⟩⟩
  · obtain ⟨a, ha⟩ := Finset.card_eq_one.1 hcard
    have hmem : a ∈ symmDiff Y X := ha ▸ Finset.mem_singleton_self a
    rw [Finset.mem_symmDiff] at hmem
    rcases hmem with ⟨haY, haX⟩ | ⟨haX, haY⟩
    · have hY : Y = insert a X := by
        ext e
        by_cases he : e = a
        · subst he; simp [haY]
        · have hnot : e ∉ symmDiff Y X := by simp [ha, he]
          rw [Finset.mem_symmDiff, not_or, not_and, not_and] at hnot
          by_cases heY : e ∈ Y
          · have heX : e ∈ X := of_not_not (hnot.1 heY)
            simp [heY, heX]
          · have heX : e ∉ X := fun hx ↦ hnot.2 hx heY
            simp [heY, heX, he]
      rw [hY]
      exact hins a haX
    · have hY : Y = X.erase a := by
        ext e
        by_cases he : e = a
        · subst he; simp [haY]
        · have hnot : e ∉ symmDiff Y X := by simp [ha, he]
          rw [Finset.mem_symmDiff, not_or, not_and, not_and] at hnot
          by_cases heY : e ∈ Y
          · have heX : e ∈ X := of_not_not (hnot.1 heY)
            simp [heY, heX, he]
          · have heX : e ∉ X := fun hx ↦ hnot.2 hx heY
            simp [heY, heX]
      rw [hY]
      exact her a haX
  · intro i hi
    refine h (insert i X) ?_
    have hsd : symmDiff (insert i X) X = {i} := by
      ext e; simp only [Finset.mem_symmDiff, Finset.mem_insert, Finset.mem_singleton]
      by_cases he : e = i
      · subst he; simp [hi]
      · simp [he]
    rw [hsd, Finset.card_singleton]
  · intro i hi
    refine h (X.erase i) ?_
    have hsd : symmDiff (X.erase i) X = {i} := by
      ext e; simp only [Finset.mem_symmDiff, Finset.mem_erase, Finset.mem_singleton]
      by_cases he : e = i
      · subst he; simp [hi]
      · simp [he]
    rw [hsd, Finset.card_singleton]

/-- A set `X : Finset E` is an `ε`-*strong local minimum* of `F : Finset E → ℝ` if
`F X ≤ F Y + ε` for every subset `Y ⊆ X` and every superset `X ⊆ Y`. -/
def IsEpsStrongLocalMin (F : Finset E → ℝ) (ε : ℝ) (X : Finset E) : Prop :=
  (∀ Y : Finset E, Y ⊆ X → F X ≤ F Y + ε) ∧ (∀ Y : Finset E, X ⊆ Y → F X ≤ F Y + ε)

/-- Definitional unfolding of `IsEpsStrongLocalMin`. -/
theorem isEpsStrongLocalMin_def (F : Finset E → ℝ) (ε : ℝ) (X : Finset E) :
    IsEpsStrongLocalMin F ε X ↔
      (∀ Y : Finset E, Y ⊆ X → F X ≤ F Y + ε) ∧
        (∀ Y : Finset E, X ⊆ Y → F X ≤ F Y + ε) :=
  Iff.rfl

@[simp, grind =]
theorem isEpsStrongLocalMin_iff {F : Finset E → ℝ} {ε : ℝ} {X : Finset E} :
    IsEpsStrongLocalMin F ε X ↔
      (∀ Y : Finset E, Y ⊆ X → F X ≤ F Y + ε) ∧
        (∀ Y : Finset E, X ⊆ Y → F X ≤ F Y + ε) :=
  Iff.rfl

/-- Any tolerance `ε` in `IsEpsStrongLocalMin F ε X` is nonnegative (tested at `Y = X`). -/
theorem IsEpsStrongLocalMin.nonneg {F : Finset E → ℝ} {ε : ℝ} {X : Finset E}
    (h : IsEpsStrongLocalMin F ε X) : 0 ≤ ε := by
  linarith [h.1 X Subset.rfl]

/-- Monotonicity of `IsEpsStrongLocalMin` in `ε`. -/
theorem IsEpsStrongLocalMin.mono {F : Finset E → ℝ} {ε₁ ε₂ : ℝ} {X : Finset E}
    (hε : ε₁ ≤ ε₂) (h : IsEpsStrongLocalMin F ε₁ X) : IsEpsStrongLocalMin F ε₂ X :=
  ⟨fun Y hYX ↦ (h.1 Y hYX).trans (add_le_add_right hε _),
    fun Y hXY ↦ (h.2 Y hXY).trans (add_le_add_right hε _)⟩

/-- Every `ε`-strong local minimum is an `ε`-local minimum. -/
theorem IsEpsStrongLocalMin.isEpsLocalMin [DecidableEq E] {F : Finset E → ℝ} {ε : ℝ}
    {X : Finset E} (h : IsEpsStrongLocalMin F ε X) : IsEpsLocalMin F ε X :=
  ⟨h.nonneg,
    fun i _ ↦ h.2 (insert i X) (Finset.subset_insert i X),
    fun i _ ↦ h.1 (X.erase i) (Finset.erase_subset i X)⟩

/-- Any global minimizer of `F` is an `ε`-strong local minimum for every `0 ≤ ε`. -/
theorem isEpsStrongLocalMin_of_isMinOn {F : Finset E → ℝ} {ε : ℝ} (hε : 0 ≤ ε)
    {X : Finset E} (hX : IsMinOn F Set.univ X) : IsEpsStrongLocalMin F ε X :=
  ⟨fun Y _ ↦ by have hXY : F X ≤ F Y := hX (Set.mem_univ Y); linarith,
    fun Y _ ↦ by have hXY : F X ≤ F Y := hX (Set.mem_univ Y); linarith⟩

end DiscreteLocalMinima

/-! ### Euclidean unit hypercube, `{0, 1}` indicators, and rounding -/

section Indicators

variable {E : Type*}

/-- The `{0, 1}`-indicator vector `1_S` in `EuclideanSpace ℝ E`. -/
def indicatorLp [DecidableEq E] (S : Finset E) : EuclideanSpace ℝ E :=
  WithLp.toLp 2 (fun e ↦ if e ∈ S then (1 : ℝ) else 0)

/-- Definitional formula for `indicatorLp`. -/
theorem indicatorLp_def [DecidableEq E] (S : Finset E) :
    indicatorLp S = WithLp.toLp 2 (fun e ↦ if e ∈ S then (1 : ℝ) else 0) := by
  rfl

@[simp, grind =]
theorem indicatorLp_apply [DecidableEq E] (S : Finset E) (e : E) :
    indicatorLp S e = if e ∈ S then (1 : ℝ) else 0 := by
  rfl

@[simp]
theorem indicatorLp_ofLp [DecidableEq E] (S : Finset E) :
    (indicatorLp S).ofLp = fun e ↦ if e ∈ S then (1 : ℝ) else 0 := by
  rfl

/-- The indicator map `indicatorLp : Finset E → EuclideanSpace ℝ E` is injective. -/
theorem indicatorLp_injective [DecidableEq E] : Function.Injective (indicatorLp (E := E)) := by
  intro S T hST
  ext e
  have he := congrFun (congrArg WithLp.ofLp hST) e
  by_cases hS : e ∈ S <;> by_cases hT : e ∈ T <;> simp [hS, hT] at he ⊢

@[simp]
theorem indicatorLp_empty [DecidableEq E] : indicatorLp (∅ : Finset E) = 0 := by
  ext e; simp

/-- Inner product of `indicatorLp S` with `y` equals `∑ e ∈ S, y e`. -/
theorem inner_indicatorLp_left [Fintype E] [DecidableEq E] (S : Finset E)
    (y : EuclideanSpace ℝ E) :
    ⟪indicatorLp S, y⟫ = ∑ e ∈ S, y.ofLp e := by
  rw [Optimization.euclideanSpace_inner_eq_sum]
  simp only [indicatorLp_ofLp, ite_mul, one_mul, zero_mul, Finset.sum_ite_mem, Finset.univ_inter]

/-- Inner product of `y` with `indicatorLp S` equals `∑ e ∈ S, y e`. -/
theorem inner_indicatorLp_right [Fintype E] [DecidableEq E] (y : EuclideanSpace ℝ E)
    (S : Finset E) :
    ⟪y, indicatorLp S⟫ = ∑ e ∈ S, y.ofLp e := by
  rw [real_inner_comm, inner_indicatorLp_left]

end Indicators

section HypercubeAndIndicators

/-- The Euclidean unit hypercube `[0, 1]^E` inside `EuclideanSpace ℝ E`. -/
def hypercubeSet (E : Type*) : Set (EuclideanSpace ℝ E) :=
  {x : EuclideanSpace ℝ E | ∀ e : E, x.ofLp e ∈ Set.Icc (0 : ℝ) 1}

/-- Definitional formula for `hypercubeSet`. -/
theorem hypercubeSet_def (E : Type*) :
    hypercubeSet E = {x : EuclideanSpace ℝ E | ∀ e : E, x.ofLp e ∈ Set.Icc (0 : ℝ) 1} := by
  rfl

variable {E : Type*}

@[simp, grind =]
theorem mem_hypercubeSet_iff {x : EuclideanSpace ℝ E} :
    x ∈ hypercubeSet E ↔ ∀ e : E, x.ofLp e ∈ Set.Icc (0 : ℝ) 1 :=
  Iff.rfl

/-- The origin `0 : EuclideanSpace ℝ E` belongs to `hypercubeSet E`. -/
theorem zero_mem_hypercubeSet : (0 : EuclideanSpace ℝ E) ∈ hypercubeSet E := fun _ ↦
  ⟨le_rfl, zero_le_one⟩

/-- The unit hypercube `hypercubeSet E` is nonempty. -/
theorem hypercubeSet_nonempty : (hypercubeSet E).Nonempty :=
  ⟨0, zero_mem_hypercubeSet⟩

/-- The unit hypercube `hypercubeSet E` is convex in `EuclideanSpace ℝ E`. -/
theorem convex_hypercubeSet : Convex ℝ (hypercubeSet E) := by
  intro x hx y hy a b ha hb hab e
  simp only [mem_hypercubeSet_iff] at hx hy
  simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Set.mem_Icc]
  refine ⟨add_nonneg (mul_nonneg ha (hx e).1) (mul_nonneg hb (hy e).1), ?_⟩
  nlinarith [(hx e).2, (hy e).2]

/-- Every `{0, 1}`-indicator vector lies in `hypercubeSet E`. -/
theorem indicatorLp_mem_hypercubeSet [DecidableEq E] (S : Finset E) :
    indicatorLp S ∈ hypercubeSet E := fun e ↦ by
  by_cases he : e ∈ S <;> simp [he]

/-- The unit hypercube `hypercubeSet E` is compact in `EuclideanSpace ℝ E`. -/
theorem isCompact_hypercubeSet [Finite E] : IsCompact (hypercubeSet E) := by
  let _ := Fintype.ofFinite E
  have heq : hypercubeSet E =
      WithLp.ofLp ⁻¹' (Set.pi Set.univ fun _ : E ↦ Set.Icc (0 : ℝ) 1) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left, mem_hypercubeSet_iff]
  rw [heq]
  exact (PiLp.homeomorph 2 (fun _ : E ↦ ℝ)).isCompact_preimage.mpr
    (isCompact_univ_pi fun _ ↦ isCompact_Icc)

/-- The unit hypercube `hypercubeSet E` is closed in `EuclideanSpace ℝ E`. -/
theorem isClosed_hypercubeSet [Finite E] : IsClosed (hypercubeSet E) :=
  isCompact_hypercubeSet.isClosed

/-- Euclidean diameter bound on `hypercubeSet E`: `‖u - v‖ ≤ Real.sqrt (Fintype.card E)`. -/
theorem norm_sub_le_sqrt_card_of_mem_hypercubeSet [Fintype E] {u v : EuclideanSpace ℝ E}
    (hu : u ∈ hypercubeSet E) (hv : v ∈ hypercubeSet E) :
    ‖u - v‖ ≤ Real.sqrt (Fintype.card E) := by
  refine Real.le_sqrt_of_sq_le ?_
  rw [EuclideanSpace.real_norm_sq_eq]
  calc
    ∑ e : E, ((u - v) e) ^ 2 ≤ ∑ _e : E, (1 : ℝ) := by
      refine Finset.sum_le_sum fun e _ ↦ ?_
      have h1 : |u.ofLp e - v.ofLp e| ≤ 1 := by
        rw [abs_le]
        exact ⟨by linarith [(hu e).1, (hv e).2], by linarith [(hu e).2, (hv e).1]⟩
      have hsq : (u.ofLp e - v.ofLp e) ^ 2 ≤ 1 := by
        rw [← sq_abs]
        nlinarith [abs_nonneg (u.ofLp e - v.ofLp e)]
      simpa only [WithLp.ofLp_sub, Pi.sub_apply] using hsq
    _ = (Fintype.card E : ℝ) := by simp

/-- Euclidean squared norm of `indicatorLp S` equals `S.card`. -/
theorem norm_sq_indicatorLp [Fintype E] [DecidableEq E] (S : Finset E) :
    ‖indicatorLp S‖ ^ 2 = (S.card : ℝ) := by
  rw [EuclideanSpace.real_norm_sq_eq]
  have hsum : ∑ e : E, (indicatorLp S e) ^ 2 = ∑ e : E, if e ∈ S then (1 : ℝ) else 0 := by
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    by_cases he : e ∈ S <;> simp [he]
  rw [hsum, Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]

end HypercubeAndIndicators

/-! ### Lovász extension properties (`Proposition prop:LEproperties`) -/

section LovaszProperties

variable {E : Type*} [Fintype E]

/-- **Extension property (item a)**: when `F ∅ = 0`, `lovaszExtension F` agrees with `F` at
`indicatorLp X`. -/
theorem lovaszExtension_indicatorLp_of_map_empty [DecidableEq E] {F : Finset E → ℝ}
    (h0 : F ∅ = 0) (X : Finset E) :
    lovaszExtension F (indicatorLp X).ofLp = F X :=
  lovaszExtension_indicator_of_map_empty h0 X

/-- **Difference linearity (item b)**: subtraction of set functions distributes through
`lovaszExtension`. -/
theorem lovaszExtension_sub_left (G H : Finset E → ℝ) (x : E → ℝ) :
    lovaszExtension (fun S ↦ G S - H S) x = lovaszExtension G x - lovaszExtension H x := by
  classical
  obtain ⟨σ, hxσ⟩ := exists_equiv_antitone x
  rw [lovaszExtension_eq_sum_greedyVec _ hxσ, lovaszExtension_eq_sum_greedyVec G hxσ,
    lovaszExtension_eq_sum_greedyVec H hxσ]
  simp only [greedyVec_sub, mul_sub, Finset.sum_sub_distrib]

/-- **Minimum equivalence on the Euclidean hypercube (item c)**: for `F ∅ = 0`,
`sInf ((fun x ↦ lovaszExtension F x.ofLp) '' hypercubeSet E) = sInf (Set.range F)`. -/
theorem sInf_lovaszExtension_hypercubeSet_eq_sInf_range {F : Finset E → ℝ} (h0 : F ∅ = 0) :
    sInf ((fun x : EuclideanSpace ℝ E ↦ lovaszExtension F x.ofLp) '' hypercubeSet E) =
      sInf (Set.range F) := by
  have himg : (fun x : EuclideanSpace ℝ E ↦ lovaszExtension F x.ofLp) '' hypercubeSet E =
      lovaszExtension F '' {x : E → ℝ | ∀ e : E, x e ∈ Set.Icc 0 1} := by
    ext r
    simp only [Set.mem_image, mem_hypercubeSet_iff, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨x, hx, rfl⟩; exact ⟨x.ofLp, hx, rfl⟩
    · rintro ⟨x, hx, rfl⟩; exact ⟨WithLp.toLp 2 x, hx, rfl⟩
  rw [himg]
  exact sInf_lovaszExtension_Icc_eq_sInf_range h0

/-- **Attained minimum equivalence on the Euclidean hypercube (item c)**: for `F ∅ = 0`,
`sInf (Set.range F)` is the attained minimum of `lovaszExtension F ·.ofLp` on `hypercubeSet E`. -/
theorem isLeast_lovaszExtension_hypercubeSet {F : Finset E → ℝ} (h0 : F ∅ = 0) :
    IsLeast ((fun x : EuclideanSpace ℝ E ↦ lovaszExtension F x.ofLp) '' hypercubeSet E)
      (sInf (Set.range F)) := by
  have himg : (fun x : EuclideanSpace ℝ E ↦ lovaszExtension F x.ofLp) '' hypercubeSet E =
      lovaszExtension F '' {x : E → ℝ | ∀ e : E, x e ∈ Set.Icc 0 1} := by
    ext r
    simp only [Set.mem_image, mem_hypercubeSet_iff, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨x, hx, rfl⟩; exact ⟨x.ofLp, hx, rfl⟩
    · rintro ⟨x, hx, rfl⟩; exact ⟨WithLp.toLp 2 x, hx, rfl⟩
  rw [himg]
  exact isLeast_lovaszExtension_Icc_sInf_range h0

/-- **Hypercube rounding along a specified ordering `σ` (item d)**: picks a prefix
`chainPrefix σ k` minimizing `F` along the chain `k ∈ {0, ..., |E|}`. -/
def roundSetWith (F : Finset E → ℝ) (σ : Fin (Fintype.card E) ≃ E) : Finset E :=
  chainPrefix σ
    (Finset.exists_min_image Finset.univ (fun j : Fin (Fintype.card E + 1) ↦ F (chainPrefix σ j))
      Finset.univ_nonempty).choose

/-- Definitional formula for `roundSetWith`. -/
theorem roundSetWith_def (F : Finset E → ℝ) (σ : Fin (Fintype.card E) ≃ E) :
    roundSetWith F σ = chainPrefix σ
      (Finset.exists_min_image Finset.univ
        (fun j : Fin (Fintype.card E + 1) ↦ F (chainPrefix σ j)) Finset.univ_nonempty).choose := by
  rfl

/-- `roundSetWith F σ` belongs to `Set.range (chainPrefix σ)`. -/
theorem roundSetWith_mem_range_chainPrefix (F : Finset E → ℝ) (σ : Fin (Fintype.card E) ≃ E) :
    roundSetWith F σ ∈ Set.range (chainPrefix σ) := by
  exact ⟨_, rfl⟩

/-- `roundSetWith F σ` attains the minimum of `F (chainPrefix σ ·)` over all prefix indices. -/
theorem roundSetWith_le (F : Finset E → ℝ) (σ : Fin (Fintype.card E) ≃ E)
    (j : Fin (Fintype.card E + 1)) :
    F (roundSetWith F σ) ≤ F (chainPrefix σ j) := by
  exact (Finset.exists_min_image Finset.univ
    (fun k : Fin (Fintype.card E + 1) ↦ F (chainPrefix σ k))
    Finset.univ_nonempty).choose_spec.2 j (Finset.mem_univ j)

/-- **Rounding inequality along `σ` (item d)**: when `F ∅ = 0`, `x ∈ hypercubeSet E`, and `σ`
sorts `x.ofLp` nonincreasingly, `F (roundSetWith F σ) ≤ lovaszExtension F x.ofLp`. -/
theorem roundSetWith_le_lovaszExtension {F : Finset E → ℝ} (h0 : F ∅ = 0)
    {x : EuclideanSpace ℝ E} (hx : x ∈ hypercubeSet E) {σ : Fin (Fintype.card E) ≃ E}
    (hxσ : Antitone (x.ofLp ∘ σ)) :
    F (roundSetWith F σ) ≤ lovaszExtension F x.ofLp :=
  chainPrefix_le_lovaszExtension_of_map_empty h0 (fun e ↦ hx e) hxσ (roundSetWith_le F σ)

/-- **Canonical hypercube rounding `\round(x)`** using `(exists_equiv_antitone x.ofLp).choose`. -/
def roundSet (F : Finset E → ℝ) (x : EuclideanSpace ℝ E) : Finset E :=
  roundSetWith F (exists_equiv_antitone x.ofLp).choose

/-- Definitional formula for `roundSet`. -/
theorem roundSet_def (F : Finset E → ℝ) (x : EuclideanSpace ℝ E) :
    roundSet F x = roundSetWith F (exists_equiv_antitone x.ofLp).choose := by
  rfl

/-- **Rounding guarantee (item d)**: when `F ∅ = 0` and `x ∈ hypercubeSet E`,
`F (roundSet F x) ≤ lovaszExtension F x.ofLp`. -/
theorem roundSet_le_lovaszExtension {F : Finset E → ℝ} (h0 : F ∅ = 0)
    {x : EuclideanSpace ℝ E} (hx : x ∈ hypercubeSet E) :
    F (roundSet F x) ≤ lovaszExtension F x.ofLp :=
  roundSetWith_le_lovaszExtension h0 hx (exists_equiv_antitone x.ofLp).choose_spec

/-- If `X` globally minimizes `F` and `F ∅ = 0`, then `indicatorLp X` minimizes
`lovaszExtension F ·.ofLp` over `hypercubeSet E`. -/
theorem isMinOn_indicatorLp_of_isMinOn [DecidableEq E] {F : Finset E → ℝ} (h0 : F ∅ = 0)
    {X : Finset E} (hX : IsMinOn F Set.univ X) :
    IsMinOn (fun x : EuclideanSpace ℝ E ↦ lovaszExtension F x.ofLp) (hypercubeSet E)
      (indicatorLp X) := by
  intro x hx
  exact isMinOn_indicator_lovaszExtension h0 hX (a := x.ofLp) hx

/-- If `x* ∈ hypercubeSet E` minimizes `lovaszExtension F ·.ofLp` over `hypercubeSet E` and
`F ∅ = 0`, then `roundSet F x*` globally minimizes `F` on `Finset E`. -/
theorem isMinOn_roundSet_of_isMinOn_hypercubeSet {F : Finset E → ℝ}
    (h0 : F ∅ = 0) {x : EuclideanSpace ℝ E} (hx : x ∈ hypercubeSet E)
    (hmin : IsMinOn (fun z : EuclideanSpace ℝ E ↦ lovaszExtension F z.ofLp) (hypercubeSet E) x) :
    IsMinOn F Set.univ (roundSet F x) := by
  classical
  intro Y _
  calc
    F (roundSet F x) ≤ lovaszExtension F x.ofLp := roundSet_le_lovaszExtension h0 hx
    _ ≤ lovaszExtension F (indicatorLp Y).ofLp := hmin (indicatorLp_mem_hypercubeSet Y)
    _ = F Y := lovaszExtension_indicatorLp_of_map_empty h0 Y

/-- **Euclidean convexity equivalence (item e)**: for `F ∅ = 0`, `z ↦ lovaszExtension F z.ofLp`
is convex on `EuclideanSpace ℝ E` iff `F` is submodular. -/
theorem convexOn_lovaszExtension_euclidean_iff [DecidableEq E] {F : Finset E → ℝ}
    (h0 : F ∅ = 0) :
    ConvexOn ℝ Set.univ (fun z : EuclideanSpace ℝ E ↦ lovaszExtension F z.ofLp) ↔
      TauCeti.IsSubmodular F := by
  constructor
  · intro hconv
    rw [isSubmodular_iff_convexOn_lovaszExtension h0]
    refine ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ ?_⟩
    simpa only [WithLp.ofLp_add, WithLp.ofLp_smul] using
      hconv.2 (Set.mem_univ (WithLp.toLp 2 u)) (Set.mem_univ (WithLp.toLp 2 v)) ha hb hab
  · exact fun hF ↦ convexOn_lovaszExtension_euclidean h0 hF

/-- **Support-function representation on `EuclideanSpace ℝ E` (item f)**: for normalized
submodular `F`, `lovaszExtension F x.ofLp` is the maximum of `s ↦ ⟪x, s⟫` over
`WithLp.toLp 2 '' basePolyhedron F`. -/
theorem isGreatest_lovaszExtension_basePolyhedron [DecidableEq E] {F : Finset E → ℝ}
    (h0 : F ∅ = 0) (hF : TauCeti.IsSubmodular F) (x : EuclideanSpace ℝ E) :
    IsGreatest ((fun s : EuclideanSpace ℝ E ↦ ⟪x, s⟫) ''
        (WithLp.toLp 2 '' basePolyhedron F))
      (lovaszExtension F x.ofLp) := by
  have heq : (fun s : EuclideanSpace ℝ E ↦ ⟪x, s⟫) '' (WithLp.toLp 2 '' basePolyhedron F) =
      (fun s : E → ℝ ↦ ∑ e : E, x.ofLp e * s e) '' basePolyhedron F := by
    ext r
    simp only [Set.mem_image]
    constructor
    · rintro ⟨_, ⟨s, hs, rfl⟩, rfl⟩
      exact ⟨s, hs, (euclideanSpace_inner_eq_sum x (WithLp.toLp 2 s)).symm⟩
    · rintro ⟨s, hs, rfl⟩
      exact ⟨WithLp.toLp 2 s, ⟨s, hs, rfl⟩, euclideanSpace_inner_eq_sum x (WithLp.toLp 2 s)⟩
  rw [heq]
  exact isGreatest_image_basePolyhedron_lovaszExtension h0 hF x.ofLp

/-- **Greedy subgradient and base-polyhedron maximizer (item f)**: for normalized submodular `F`
and any enumeration `σ` ordering `x.ofLp` nonincreasingly, `y = WithLp.toLp 2 (greedyVec F σ)`
lies in `WithLp.toLp 2 '' basePolyhedron F`, attains `⟪x, y⟫ = lovaszExtension F x.ofLp`, and
belongs to `∂ (lovaszExtension F ·.ofLp)(x)`. -/
theorem greedyVec_mem_subdifferential_lovaszExtension_euclidean [DecidableEq E]
    {F : Finset E → ℝ} (h0 : F ∅ = 0) (hF : TauCeti.IsSubmodular F)
    (x : EuclideanSpace ℝ E) {n : ℕ} {σ : Fin n ≃ E} (hxσ : Antitone (x.ofLp ∘ σ)) :
    WithLp.toLp 2 (greedyVec F σ) ∈ WithLp.toLp 2 '' basePolyhedron F ∧
      ⟪x, WithLp.toLp 2 (greedyVec F σ)⟫ = lovaszExtension F x.ofLp ∧
      WithLp.toLp 2 (greedyVec F σ) ∈
        TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ E))
          (fun z : EuclideanSpace ℝ E ↦ ((lovaszExtension F z.ofLp : ℝ) : EReal)) x :=
  ⟨⟨greedyVec F σ, greedyVec_mem_basePolyhedron h0 hF σ, rfl⟩,
    by rw [euclideanSpace_inner_eq_sum, WithLp.ofLp_toLp,
      (lovaszExtension_eq_sum_greedyVec F hxσ).symm],
    greedyVec_mem_subdifferential_lovaszExtension h0 hF x hxσ⟩

/-- **Global `ℓ₂`-Lipschitz bound for submodular `F` (item g)**: for normalized submodular `F`,
`|f_L(x) - f_L(y)| ≤ (3 * max_{X ⊆ E} |F X|) * ‖x - y‖`. -/
theorem lovaszExtension_lipschitz_three_mul_sup [DecidableEq E] {F : Finset E → ℝ}
    (h0 : F ∅ = 0) (hF : TauCeti.IsSubmodular F) (x y : EuclideanSpace ℝ E) :
    |lovaszExtension F x.ofLp - lovaszExtension F y.ofLp| ≤
      3 * Finset.univ.sup' ⟨∅, Finset.mem_univ _⟩ (fun S ↦ |F S|) * ‖x - y‖ :=
  abs_lovaszExtension_sub_le h0 hF x y

/-- **Refined `ℓ₂`-Lipschitz bound for monotone submodular `F` (item g)**: for normalized
monotone submodular `F`, `|f_L(x) - f_L(y)| ≤ F Finset.univ * ‖x - y‖`. -/
theorem lovaszExtension_lipschitz_univ_of_monotone [DecidableEq E] {F : Finset E → ℝ}
    (h0 : F ∅ = 0) (hF : TauCeti.IsSubmodular F) (hmono : Monotone F)
    (x y : EuclideanSpace ℝ E) :
    |lovaszExtension F x.ofLp - lovaszExtension F y.ofLp| ≤ F Finset.univ * ‖x - y‖ :=
  abs_lovaszExtension_sub_le_of_monotone h0 hmono hF x y

end LovaszProperties

/-! ### Approximate Fenchel duality, DCA well-definedness, and local optimality -/

section DCProgrammingPreliminaries

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Effective domain `dom ∂Φ = {x | (∂Φ(x)).Nonempty}` of the Hilbert-space subdifferential. -/
def domSubdiff (Φ : H → EReal) : Set H :=
  {x : H | (TauCeti.subdifferential (innerₗ H) Φ x).Nonempty}

/-- Definitional formula for `domSubdiff`. -/
theorem domSubdiff_def (Φ : H → EReal) :
    domSubdiff Φ = {x : H | (TauCeti.subdifferential (innerₗ H) Φ x).Nonempty} := by
  rfl

@[simp, grind =]
theorem mem_domSubdiff_iff {Φ : H → EReal} {x : H} :
    x ∈ domSubdiff Φ ↔ (TauCeti.subdifferential (innerₗ H) Φ x).Nonempty := by
  rfl

/-- Effective domain `dom ∂_ε Φ = {x | (∂_ε Φ(x)).Nonempty}` of the Hilbert-space
`ε`-subdifferential. -/
def domEpsSubdiff (Φ : H → EReal) (ε : ℝ) : Set H :=
  {x : H | (TauCeti.epsSubdifferential (innerₗ H) Φ ε x).Nonempty}

/-- Definitional formula for `domEpsSubdiff`. -/
theorem domEpsSubdiff_def (Φ : H → EReal) (ε : ℝ) :
    domEpsSubdiff Φ ε = {x : H | (TauCeti.epsSubdifferential (innerₗ H) Φ ε x).Nonempty} := by
  rfl

@[simp, grind =]
theorem mem_domEpsSubdiff_iff {Φ : H → EReal} {ε : ℝ} {x : H} :
    x ∈ domEpsSubdiff Φ ε ↔ (TauCeti.epsSubdifferential (innerₗ H) Φ ε x).Nonempty := by
  rfl

/-- **Fenchel dual `ε`-subgradient pairs (`Proposition prop:FenchelDualPairs`)** on a real
Hilbert space: for `f ∈ Γ₀` (`TauCeti.InGamma0 f`),
`y ∈ ∂_ε f(x) ↔ f⋆ y + f x - ⟪y, x⟫ ≤ ε ↔ x ∈ ∂_ε f⋆(y)`. -/
theorem fenchelDualPairs_iff [CompleteSpace H] {f : H → EReal} (hf : TauCeti.InGamma0 f)
    {ε : ℝ} {x y : H} :
    [y ∈ TauCeti.epsSubdifferential (innerₗ H) f ε x,
      TauCeti.fenchelConjugate (innerₗ H) f y + f x - (⟪y, x⟫ : EReal) ≤ (ε : EReal),
      x ∈ TauCeti.epsSubdifferential (innerₗ H)
        (TauCeti.fenchelConjugate (innerₗ H) f) ε y].TFAE := by
  have hbiconj :
      TauCeti.fenchelConjugate (innerₗ H) (TauCeti.fenchelConjugate (innerₗ H) f) x = f x :=
    congr_fun (TauCeti.fenchelConjugate_innerₗ_fenchelConjugate_innerₗ hf.convex_epigraph
      hf.lowerSemicontinuous hf.isProper.ne_bot) x
  have h12 : y ∈ TauCeti.epsSubdifferential (innerₗ H) f ε x ↔
      TauCeti.fenchelConjugate (innerₗ H) f y + f x - (⟪y, x⟫ : EReal) ≤ (ε : EReal) := by
    rw [TauCeti.mem_epsSubdifferential_iff_add_fenchelConjugate_le, innerₗ_apply_apply,
      real_inner_comm]
    constructor
    · rintro ⟨_, _, hle⟩
      rw [add_comm]
      exact EReal.sub_le_of_le_add
        (hle.trans_eq (by rw [← EReal.coe_add, add_comm ε ⟪y, x⟫]))
    · intro hle
      have hx_bot : f x ≠ ⊥ := hf.isProper.ne_bot x
      obtain ⟨x₀, hx₀⟩ := hf.isProper.exists_ne_top
      have hfy_bot : TauCeti.fenchelConjugate (innerₗ H) f y ≠ ⊥ :=
        TauCeti.fenchelConjugate_ne_bot (innerₗ H) hx₀ y
      have hx_top : f x ≠ ⊤ := by
        intro hxt
        rw [hxt, EReal.add_top_of_ne_bot hfy_bot, EReal.top_sub_coe] at hle
        exact EReal.coe_ne_top ε (top_le_iff.1 hle)
      refine ⟨hx_bot, hx_top, ?_⟩
      have hadd := (EReal.sub_le_iff_le_add (.inl (EReal.coe_ne_bot _))
        (.inl (EReal.coe_ne_top _))).1 hle
      rw [add_comm (TauCeti.fenchelConjugate (innerₗ H) f y), ← EReal.coe_add, add_comm ε] at hadd
      exact hadd
  have hflip : (innerₗ H).flip = innerₗ H := LinearMap.ext₂ fun _ _ ↦ by simp
  have h13 : y ∈ TauCeti.epsSubdifferential (innerₗ H) f ε x ↔
      x ∈ TauCeti.epsSubdifferential (innerₗ H) (TauCeti.fenchelConjugate (innerₗ H) f) ε y := by
    simpa only [hflip] using
      (TauCeti.mem_epsSubdifferential_fenchelConjugate_iff (innerₗ H)
        (by simpa only [hflip] using hbiconj)).symm
  tfae_have 1 ↔ 2 := h12
  tfae_have 1 ↔ 3 := h13
  tfae_finish

/-- **Exact two-way `ε`-subgradient reciprocity** for `f ∈ Γ₀` on a real Hilbert space. -/
theorem mem_epsSubdifferential_iff_mem_epsSubdifferential_fenchelConjugate [CompleteSpace H]
    {f : H → EReal} (hf : TauCeti.InGamma0 f) {ε : ℝ} {x y : H} :
    y ∈ TauCeti.epsSubdifferential (innerₗ H) f ε x ↔
      x ∈ TauCeti.epsSubdifferential (innerₗ H) (TauCeti.fenchelConjugate (innerₗ H) f) ε y :=
  (fenchelDualPairs_iff hf).out 1 3

/-- **Well-definedness of approximate DCA (`Lemma lem:wellDefined`)**: if `g ∈ Γ₀` and `h`
satisfy `domSubdiff g ⊆ domSubdiff h` and `domSubdiff h⋆ ⊆ domSubdiff g⋆`, then from any
`x₀ ∈ domSubdiff g` and tolerances `0 ≤ εx`, `0 ≤ εy`, one can construct infinite iterate
sequences `xSeq` (`xSeq 0 = x₀`) and `ySeq` with `ySeq k ∈ ∂_{εy} h(xSeq k)` and
`xSeq (k + 1) ∈ ∂_{εx} g⋆(ySeq k)`. -/
theorem dca_wellDefined [CompleteSpace H] {g h : H → EReal} (hg : TauCeti.InGamma0 g)
    (hgh : domSubdiff g ⊆ domSubdiff h)
    (hconj : domSubdiff (TauCeti.fenchelConjugate (innerₗ H) h) ⊆
      domSubdiff (TauCeti.fenchelConjugate (innerₗ H) g))
    {εx εy : ℝ} (hεx : 0 ≤ εx) (hεy : 0 ≤ εy) {x₀ : H} (hx₀ : x₀ ∈ domSubdiff g) :
    ∃ (xSeq ySeq : ℕ → H),
      xSeq 0 = x₀ ∧
      (∀ k : ℕ, xSeq k ∈ domSubdiff g) ∧
      (∀ k : ℕ, ySeq k ∈ TauCeti.epsSubdifferential (innerₗ H) h εy (xSeq k)) ∧
      (∀ k : ℕ, xSeq (k + 1) ∈
        TauCeti.epsSubdifferential (innerₗ H) (TauCeti.fenchelConjugate (innerₗ H) g) εx
          (ySeq k)) := by
  classical
  have hflip : (innerₗ H).flip = innerₗ H := LinearMap.ext₂ fun _ _ ↦ by simp
  have step : ∀ x : H, x ∈ domSubdiff g →
      ∃ (y xNext : H),
        xNext ∈ domSubdiff g ∧
        y ∈ TauCeti.epsSubdifferential (innerₗ H) h εy x ∧
        xNext ∈ TauCeti.epsSubdifferential (innerₗ H) (TauCeti.fenchelConjugate (innerₗ H) g)
          εx y := by
    intro x hx
    obtain ⟨y, hy_h⟩ := hgh hx
    have hx_hstar : x ∈ TauCeti.subdifferential (innerₗ H)
        (TauCeti.fenchelConjugate (innerₗ H) h) y := by
      simpa only [hflip] using
        TauCeti.mem_subdifferential_fenchelConjugate_of_mem_subdifferential (innerₗ H) hy_h
    obtain ⟨xNext, hxNext_gstar⟩ := hconj ⟨x, hx_hstar⟩
    have hy_g : y ∈ TauCeti.subdifferential (innerₗ H) g xNext := by
      have hbiconj := congr_fun (TauCeti.fenchelConjugate_innerₗ_fenchelConjugate_innerₗ
        hg.convex_epigraph hg.lowerSemicontinuous hg.isProper.ne_bot) xNext
      refine (TauCeti.mem_subdifferential_fenchelConjugate_iff (innerₗ H)
        (by simpa only [hflip] using hbiconj)).1 ?_
      simpa only [hflip] using hxNext_gstar
    exact ⟨y, xNext, ⟨y, hy_g⟩,
      TauCeti.subdifferential_subset_epsSubdifferential (innerₗ H) hεy hy_h,
      TauCeti.subdifferential_subset_epsSubdifferential (innerₗ H) hεx hxNext_gstar⟩
  let nextState : {x : H // x ∈ domSubdiff g} → {x : H // x ∈ domSubdiff g} × H := fun ⟨x, hx⟩ ↦
    let hstep := step x hx
    (⟨hstep.choose_spec.choose, hstep.choose_spec.choose_spec.1⟩, hstep.choose)
  let seq : ℕ → {x : H // x ∈ domSubdiff g} × H :=
    Nat.rec (⟨x₀, hx₀⟩, (step x₀ hx₀).choose) fun _ p ↦ nextState p.1
  have hx_eq : ∀ k : ℕ, (seq (k + 1)).1 = (nextState (seq k).1).1 := fun k ↦ rfl
  refine ⟨fun k ↦ (seq k).1.1, fun k ↦ (step (seq k).1.1 (seq k).1.2).choose, rfl,
    fun k ↦ (seq k).1.2, fun k ↦ (step (seq k).1.1 (seq k).1.2).choose_spec.choose_spec.2.1,
    fun k ↦ ?_⟩
  simpa only [hx_eq k, nextState] using
    (step (seq k).1.1 (seq k).1.2).choose_spec.choose_spec.2.2

/-- When `∂h(x) = {v}` is a singleton (e.g. `h` differentiable at `x`), `(ε, 0)`-criticality at
`x` is equivalent to `ε`-strong criticality at `x` (`preliminaries.tex:168`). -/
theorem isCriticalPoint_iff_isStrongCriticalPoint_of_singleton {g h : H → EReal} {ε : ℝ} {x v : H}
    (hsing : TauCeti.subdifferential (innerₗ H) h x = {v}) :
    IsCriticalPoint g h ε 0 x ↔ IsStrongCriticalPoint g h ε x := by
  rw [isCriticalPoint_iff, isStrongCriticalPoint_iff, TauCeti.epsSubdifferential_zero, hsing,
    Set.inter_singleton_nonempty, Set.singleton_subset_iff]

/-- **Approximate DC local optimality bound, item (a) (`Proposition prop:LocalOptCondition`)**:
if `∂_{ε₁} g(xHat) ∩ ∂_{ε₂} h(x)` is nonempty with `ε₁ + ε₂ = ε`, `h xHat ≠ ⊤`, and `g x ≠ ⊤`,
then `(g xHat).toReal - (h xHat).toReal ≤ (g x).toReal - (h x).toReal + ε`. -/
theorem localOptCondition_inter {g h : H → EReal} {ε₁ ε₂ ε : ℝ} (hε : ε₁ + ε₂ = ε)
    {xHat x : H}
    (hne : (TauCeti.epsSubdifferential (innerₗ H) g ε₁ xHat ∩
      TauCeti.epsSubdifferential (innerₗ H) h ε₂ x).Nonempty)
    (hxHat_h : h xHat ≠ ⊤) (hx_g : g x ≠ ⊤) :
    (g xHat).toReal - (h xHat).toReal ≤ (g x).toReal - (h x).toReal + ε := by
  obtain ⟨y, hyg, hyh⟩ := hne
  simpa only [hε] using
    toReal_sub_le_of_mem_epsSubdifferential_inter hyg hyh hxHat_h hx_g

/-- **Approximate DC local optimality bound, item (b) (`Proposition prop:LocalOptCondition`)**:
if `xHat` is an `ε`-strong critical point of `(g, h)`, `(∂h(xHat) ∩ ∂h(x)).Nonempty`, and
`g x ≠ ⊤`, then `(g xHat).toReal - (h xHat).toReal ≤ (g x).toReal - (h x).toReal + ε`. -/
theorem localOptCondition_strongCritical {g h : H → EReal} {ε : ℝ} {xHat x : H}
    (hcrit : IsStrongCriticalPoint g h ε xHat)
    (hne : (TauCeti.subdifferential (innerₗ H) h xHat ∩
      TauCeti.subdifferential (innerₗ H) h x).Nonempty)
    (hx_g : g x ≠ ⊤) :
    (g xHat).toReal - (h xHat).toReal ≤ (g x).toReal - (h x).toReal + ε :=
  hcrit.toReal_sub_le_of_inter_subdifferential hne hx_g

end DCProgrammingPreliminaries

end Papers.arxiv_2305_11046

end
end
