module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Xinyi Guan and Velibor V. Mišić, "Randomized Robust Price Optimization", arXiv:2306.09659 (v2),
https://arxiv.org/abs/2306.09659v2. Original paper copyright (c) 2023 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2306_09659.FinitePriceCuttingPlanes
public import PaperLib.Optimization.Convex.SupportConstraints
public import PaperLib.Optimization.LinearProgramming.DantzigWolfe.BasicFeasible

import PaperLib.Probability.Control.MeanFieldGame.Entropic
import Mathlib.Analysis.Convex.Continuous
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Support Complexity Bounds for Finite-Price Randomized Robust Pricing

Formalizes the support-size complexity theorems for finite-price randomized robust price
optimization (RRPO) over convex compact uncertainty sets and finite uncertainty sets:

1. **Theorem 4 (`theorem:complexity_convexUcal`, Section EC.1.8)**: for nonempty finite `P`,
   nonempty compact convex `U` in a finite-dimensional real TVS `Θ` (in particular `ℝ^M`), and
   convex continuous slices `R p` on `U` (or `ConvexOn ℝ Set.univ` on a finite-dimensional real
   normed space), there is an optimal simplex weight `π*` for `rrpoDiscreteValue P U R` with
   `(P.filter (fun p ↦ 0 < π* p)).card ≤ Module.finrank ℝ Θ + 1` (`M + 1` on `Fin M → ℝ`),
   proved via epigraph reduction `algorithm1Reduce` (Algorithm 1, Lemmas 1–4),
   `Optimization.card_filter_isSupportConstraint_func_le_finrank`, and Sion minimax extraction.
2. **Proposition 2 (`proposition:complexity_discreteUcal`, Section EC.7.4)**: for nonempty finite
   `P`, `U` with `0 ≤ R p u`, a standard-form LP gives an optimal simplex weight `π*` with
   `(P.filter (fun p ↦ 0 < π* p)).card ≤ U.card + 1` via
   `LinearProgramming.exists_isBasicOptimal_of_bddBelow` and `card_posCoords_le`.
3. **Non-degenerate two-product witnesses**: explicit two-product linear-demand instances
   (`P.card = 4 > 3`, `6 < 20 / 3`) under convex compact (`M = 2`, support `3 ≤ 3`) and finite
   (`U.card = 2`, support `2 ≤ 3`) uncertainty sets.

## Source correspondence

Formalizes Theorem 4 (`theorem:complexity_convexUcal`, lines 743–745), Section EC.1.8 (Algorithm 1
and Lemmas 1–4, lines 1631–1796), and Proposition 2 (`proposition:complexity_discreteUcal`,
Section EC.7.4, lines 3093–3110) of `arXiv:2306.09659v2`.

## Formalization notes

None.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2306_09659

/-! ### Section EC.1.8: Epigraph formulation and Algorithm 1 reduction -/

section ConvexUCapacity

/-- Base domain `{x : ℝ × Θ | tFloor ≤ x.1 ∧ x.2 ∈ U}` for $\mathrm{RR}(\bar{\mathcal{P}})$. -/
@[expose] def rrEpigraphBase {Θ : Type*} (U : Set Θ) (tFloor : ℝ) : Set (ℝ × Θ) :=
  {x | tFloor ≤ x.1 ∧ x.2 ∈ U}

/-- Definitional expansion of `rrEpigraphBase`. -/
lemma rrEpigraphBase_def {Θ : Type*} (U : Set Θ) (tFloor : ℝ) :
    rrEpigraphBase U tFloor = {x | tFloor ≤ x.1 ∧ x.2 ∈ U} := rfl

/-- Membership characterization for `rrEpigraphBase`. -/
@[simp, grind =] lemma mem_rrEpigraphBase_iff {Θ : Type*} {U : Set Θ} {tFloor : ℝ}
    {x : ℝ × Θ} : x ∈ rrEpigraphBase U tFloor ↔ tFloor ≤ x.1 ∧ x.2 ∈ U := Iff.rfl

/-- Convexity of `rrEpigraphBase U tFloor` whenever `U` is convex. -/
theorem convex_rrEpigraphBase {Θ : Type*} [AddCommMonoid Θ] [Module ℝ Θ]
    {U : Set Θ} (hU : Convex ℝ U) (tFloor : ℝ) : Convex ℝ (rrEpigraphBase U tFloor) := by
  have heq : rrEpigraphBase U tFloor = Set.Ici tFloor ×ˢ U := by
    ext x; simp only [mem_rrEpigraphBase_iff, Set.mem_prod, Set.mem_Ici]
  rw [heq]; exact (convex_Ici tFloor).prod hU

/-- Epigraph constraint set `{x : ℝ × Θ | R p x.2 ≤ x.1}` corresponding to price `p`. -/
@[expose] def rrEpigraphConstraint {E Θ : Type*} (R : E → Θ → ℝ) (p : E) : Set (ℝ × Θ) :=
  {x | R p x.2 ≤ x.1}

/-- Definitional expansion of `rrEpigraphConstraint`. -/
lemma rrEpigraphConstraint_def {E Θ : Type*} (R : E → Θ → ℝ) (p : E) :
    rrEpigraphConstraint R p = {x | R p x.2 ≤ x.1} := rfl

/-- Membership characterization for `rrEpigraphConstraint`. -/
@[simp, grind =] lemma mem_rrEpigraphConstraint_iff {E Θ : Type*} {R : E → Θ → ℝ} {p : E}
    {x : ℝ × Θ} : x ∈ rrEpigraphConstraint R p ↔ R p x.2 ≤ x.1 := Iff.rfl

/-- Optimal objective value $Z^*_{\mathrm{RR}}(\bar{\mathcal{P}})$ of the auxiliary epigraph
convex program over constraint set `Pbar`. -/
@[expose] noncomputable def rrEpigraphOptValue {E Θ : Type*} (U : Set Θ) (R : E → Θ → ℝ)
    (tFloor : ℝ) (Pbar : Finset E) : ℝ :=
  sInf (Prod.fst ''
    Optimization.convexProgramFeasibleSet (rrEpigraphBase U tFloor) (rrEpigraphConstraint R) Pbar)

/-- Definitional expansion of `rrEpigraphOptValue`. -/
lemma rrEpigraphOptValue_def {E Θ : Type*} (U : Set Θ) (R : E → Θ → ℝ)
    (tFloor : ℝ) (Pbar : Finset E) :
    rrEpigraphOptValue U R tFloor Pbar = sInf (Prod.fst ''
      Optimization.convexProgramFeasibleSet (rrEpigraphBase U tFloor)
        (rrEpigraphConstraint R) Pbar) := rfl

/-- Support-constraint finset $\mathcal{S} \subseteq \bar{\mathcal{P}}$ of the auxiliary
epigraph program. -/
@[expose] noncomputable def rrSupportSet {E Θ : Type*} [DecidableEq E]
    (U : Set Θ) (R : E → Θ → ℝ) (tFloor : ℝ) (Pbar : Finset E) : Finset E :=
  @Finset.filter E
    (Optimization.IsSupportConstraint (rrEpigraphBase U tFloor) Prod.fst
      (rrEpigraphConstraint R) Pbar)
    (Classical.decPred _) Pbar

/-- Definitional expansion of `rrSupportSet`. -/
lemma rrSupportSet_def {E Θ : Type*} [DecidableEq E]
    (U : Set Θ) (R : E → Θ → ℝ) (tFloor : ℝ) (Pbar : Finset E) :
    rrSupportSet U R tFloor Pbar = @Finset.filter E
      (Optimization.IsSupportConstraint (rrEpigraphBase U tFloor) Prod.fst
        (rrEpigraphConstraint R) Pbar)
      (Classical.decPred _) Pbar := rfl

/-- Membership characterization for `rrSupportSet`. -/
@[simp, grind =] lemma mem_rrSupportSet_iff {E Θ : Type*} [DecidableEq E]
    {U : Set Θ} {R : E → Θ → ℝ} {tFloor : ℝ} {Pbar : Finset E} {p : E} :
    p ∈ rrSupportSet U R tFloor Pbar ↔
      p ∈ Pbar ∧ Optimization.IsSupportConstraint (rrEpigraphBase U tFloor) Prod.fst
        (rrEpigraphConstraint R) Pbar p := by
  simp [rrSupportSet_def]

/-- Active non-support constraint finset $\mathcal{N} \subseteq \bar{\mathcal{P}} \setminus
\mathcal{S}$ at `xStar`. -/
@[expose] noncomputable def rrActiveNonSupportSet {E Θ : Type*} [DecidableEq E]
    (U : Set Θ) (R : E → Θ → ℝ) (tFloor : ℝ) (Pbar : Finset E) (xStar : ℝ × Θ) : Finset E :=
  @Finset.filter E (fun q ↦ R q xStar.2 = xStar.1) (Classical.decPred _)
    (Pbar \ rrSupportSet U R tFloor Pbar)

/-- Definitional expansion of `rrActiveNonSupportSet`. -/
lemma rrActiveNonSupportSet_def {E Θ : Type*} [DecidableEq E]
    (U : Set Θ) (R : E → Θ → ℝ) (tFloor : ℝ) (Pbar : Finset E) (xStar : ℝ × Θ) :
    rrActiveNonSupportSet U R tFloor Pbar xStar =
      @Finset.filter E (fun q ↦ R q xStar.2 = xStar.1) (Classical.decPred _)
        (Pbar \ rrSupportSet U R tFloor Pbar) := rfl

/-- Membership characterization for `rrActiveNonSupportSet`. -/
@[simp, grind =] lemma mem_rrActiveNonSupportSet_iff {E Θ : Type*} [DecidableEq E]
    {U : Set Θ} {R : E → Θ → ℝ} {tFloor : ℝ} {Pbar : Finset E} {xStar : ℝ × Θ} {q : E} :
    q ∈ rrActiveNonSupportSet U R tFloor Pbar xStar ↔
      q ∈ Pbar ∧ q ∉ rrSupportSet U R tFloor Pbar ∧ R q xStar.2 = xStar.1 := by
  simp [rrActiveNonSupportSet_def, and_assoc]

/-- On an empty constraint set `∅`, `rrEpigraphOptValue` collapses to `tFloor`. -/
theorem rrEpigraphOptValue_empty {E Θ : Type*} {U : Set Θ} (hU : U.Nonempty)
    (R : E → Θ → ℝ) (tFloor : ℝ) :
    rrEpigraphOptValue U R tFloor (∅ : Finset E) = tFloor := by
  rcases hU with ⟨u₀, hu₀⟩
  rw [rrEpigraphOptValue_def, Optimization.convexProgramFeasibleSet_empty]
  have himg : Prod.fst '' rrEpigraphBase U tFloor = Set.Ici tFloor := by
    ext t
    simp only [Set.mem_image, mem_rrEpigraphBase_iff, Set.mem_Ici]
    exact ⟨fun ⟨_, ⟨ht, _⟩, heq⟩ ↦ heq ▸ ht, fun ht ↦ ⟨(t, u₀), ⟨ht, hu₀⟩, rfl⟩⟩
  rw [himg, csInf_Ici]

private lemma continuousOn_finset_sup' {E Θ : Type*} [TopologicalSpace Θ]
    {s : Finset E} (hs : s.Nonempty) {U : Set Θ} {f : E → Θ → ℝ}
    (hf : ∀ p ∈ s, ContinuousOn (f p) U) : ContinuousOn (fun u ↦ s.sup' hs (fun p ↦ f p u)) U := by
  classical
  induction s using Finset.cons_induction with
  | empty => exact absurd hs Finset.not_nonempty_empty
  | cons a t ha ih =>
    by_cases ht : t.Nonempty
    · have hmax : (fun u ↦ (Finset.cons a t ha).sup' hs (fun p ↦ f p u)) =
          fun u ↦ max (f a u) (t.sup' ht (fun p ↦ f p u)) := by
        ext u; exact Finset.sup'_cons ht (fun p ↦ f p u)
      rw [hmax]
      exact ContinuousOn.sup (hf a (Finset.mem_cons_self a t))
        (ih ht fun p hp ↦ hf p (Finset.mem_cons_of_mem hp))
    · rw [Finset.not_nonempty_iff_eq_empty] at ht; subst ht
      simpa using hf a (Finset.mem_cons_self a ∅)

private lemma bddBelow_rrEpigraph {E Θ : Type*} (U : Set Θ) (R : E → Θ → ℝ)
    (tFloor : ℝ) (Pbar : Finset E) :
    BddBelow (Prod.fst '' Optimization.convexProgramFeasibleSet (rrEpigraphBase U tFloor)
      (rrEpigraphConstraint R) Pbar) :=
  ⟨tFloor, fun _ ⟨_, hx, heq⟩ ↦ heq ▸
    (mem_rrEpigraphBase_iff.mp (Optimization.convexProgramFeasibleSet_subset _ _ _ hx)).1⟩

/-- On a nonempty compact domain `U` with continuous slices `R p` bounded below by `tFloor`,
every nonempty finite constraint set `Pbar` admits an optimal epigraph point `xStar` attaining
`rrEpigraphOptValue U R tFloor Pbar`. -/
theorem exists_isMinOn_rrEpigraph {E Θ : Type*} [TopologicalSpace Θ]
    {U : Set Θ} (hU_ne : U.Nonempty) (hU_comp : IsCompact U)
    {R : E → Θ → ℝ} {tFloor : ℝ} {Pbar : Finset E} (hPbar_ne : Pbar.Nonempty)
    (hR_cont : ∀ p ∈ Pbar, ContinuousOn (R p) U)
    (hfloor : ∀ p ∈ Pbar, ∀ u ∈ U, tFloor ≤ R p u) :
    ∃ xStar ∈ Optimization.convexProgramFeasibleSet (rrEpigraphBase U tFloor)
        (rrEpigraphConstraint R) Pbar,
      IsMinOn Prod.fst (Optimization.convexProgramFeasibleSet (rrEpigraphBase U tFloor)
        (rrEpigraphConstraint R) Pbar) xStar ∧ rrEpigraphOptValue U R tFloor Pbar = xStar.1 := by
  let g : Θ → ℝ := fun u ↦ Pbar.sup' hPbar_ne (fun p ↦ R p u)
  obtain ⟨uStar, huStar_mem, huStar_min⟩ :=
    hU_comp.exists_isMinOn hU_ne (continuousOn_finset_sup' hPbar_ne hR_cont)
  let xStar : ℝ × Θ := (g uStar, uStar)
  have hp₀ := hPbar_ne.choose_spec
  have hxStar_mem : xStar ∈ Optimization.convexProgramFeasibleSet (rrEpigraphBase U tFloor)
      (rrEpigraphConstraint R) Pbar :=
    Optimization.mem_convexProgramFeasibleSet_iff.mpr
      ⟨mem_rrEpigraphBase_iff.mpr ⟨(hfloor hPbar_ne.choose hp₀ uStar huStar_mem).trans
          (Finset.le_sup' (fun p ↦ R p uStar) hp₀), huStar_mem⟩,
        fun p hp ↦ mem_rrEpigraphConstraint_iff.mpr (Finset.le_sup' (fun q ↦ R q uStar) hp)⟩
  have hxStar_min : IsMinOn Prod.fst (Optimization.convexProgramFeasibleSet
      (rrEpigraphBase U tFloor) (rrEpigraphConstraint R) Pbar) xStar := fun y hy ↦ by
    rw [Optimization.mem_convexProgramFeasibleSet_iff] at hy
    exact (huStar_min (mem_rrEpigraphBase_iff.mp hy.1).2).trans
      (Finset.sup'_le hPbar_ne _ fun p hp ↦ mem_rrEpigraphConstraint_iff.mp (hy.2 p hp))
  exact ⟨xStar, hxStar_mem, hxStar_min, IsLeast.csInf_eq
    ⟨⟨xStar, hxStar_mem, rfl⟩, fun _ ⟨y, hy, heq⟩ ↦ heq ▸ hxStar_min hy⟩⟩

/-- Equality between `rrEpigraphOptValue U R tFloor Pbar` and the minimax objective
`sInf ((fun u ↦ Pbar.sup' hPbar_ne (fun p ↦ R p u)) '' U)`. -/
theorem rrEpigraphOptValue_eq_sInf_sup' {E Θ : Type*} [TopologicalSpace Θ]
    {U : Set Θ} (hU_ne : U.Nonempty) (hU_comp : IsCompact U)
    {R : E → Θ → ℝ} {tFloor : ℝ} {Pbar : Finset E} (hPbar_ne : Pbar.Nonempty)
    (hR_cont : ∀ p ∈ Pbar, ContinuousOn (R p) U)
    (hfloor : ∀ p ∈ Pbar, ∀ u ∈ U, tFloor ≤ R p u) :
    rrEpigraphOptValue U R tFloor Pbar =
      sInf ((fun u ↦ Pbar.sup' hPbar_ne (fun p ↦ R p u)) '' U) := by
  obtain ⟨xStar, hxStar_mem, hxStar_min, hval⟩ :=
    exists_isMinOn_rrEpigraph hU_ne hU_comp hPbar_ne hR_cont hfloor
  rw [hval]
  have hx_mem' := Optimization.mem_convexProgramFeasibleSet_iff.mp hxStar_mem
  have hmem_xStar : xStar.2 ∈ U := (mem_rrEpigraphBase_iff.mp hx_mem'.1).2
  have hp₀ := hPbar_ne.choose_spec
  have hfeas_sup : ∀ u ∈ U, (Pbar.sup' hPbar_ne (fun p ↦ R p u), u) ∈
      Optimization.convexProgramFeasibleSet (rrEpigraphBase U tFloor)
        (rrEpigraphConstraint R) Pbar := fun u hu ↦
    Optimization.mem_convexProgramFeasibleSet_iff.mpr
      ⟨mem_rrEpigraphBase_iff.mpr ⟨(hfloor hPbar_ne.choose hp₀ u hu).trans
          (Finset.le_sup' (fun p ↦ R p u) hp₀), hu⟩,
        fun p hp ↦ mem_rrEpigraphConstraint_iff.mpr (Finset.le_sup' (fun q ↦ R q u) hp)⟩
  have hxStar_eq : Pbar.sup' hPbar_ne (fun p ↦ R p xStar.2) = xStar.1 := le_antisymm
    (Finset.sup'_le hPbar_ne _ fun p hp ↦ mem_rrEpigraphConstraint_iff.mp (hx_mem'.2 p hp))
    (hxStar_min (hfeas_sup xStar.2 hmem_xStar))
  have hleast : IsLeast ((fun u ↦ Pbar.sup' hPbar_ne (fun p ↦ R p u)) '' U) xStar.1 :=
    ⟨⟨xStar.2, hmem_xStar, hxStar_eq⟩, fun _ ⟨u, hu, heq⟩ ↦ heq ▸ hxStar_min (hfeas_sup u hu)⟩
  exact hleast.csInf_eq.symm

private lemma convexOn_epigraph_diff {Θ : Type*} [AddCommGroup Θ] [Module ℝ Θ]
    {U : Set Θ} (hU : Convex ℝ U) (tFloor : ℝ) {f : Θ → ℝ} (hf : ConvexOn ℝ U f) :
    ConvexOn ℝ (rrEpigraphBase U tFloor) (fun x : ℝ × Θ ↦ f x.2 - x.1) := by
  have hX : Convex ℝ (rrEpigraphBase U tFloor) := convex_rrEpigraphBase hU tFloor
  have hf_prod : ConvexOn ℝ (rrEpigraphBase U tFloor) (fun x : ℝ × Θ ↦ f x.2) :=
    ⟨hX, fun x hx y hy a b ha hb hab ↦
      hf.2 (mem_rrEpigraphBase_iff.mp hx).2 (mem_rrEpigraphBase_iff.mp hy).2 ha hb hab⟩
  exact (hf_prod.add ((-(LinearMap.fst ℝ ℝ Θ)).convexOn hX)).congr
    fun _ _ ↦ (sub_eq_add_neg _ _).symm

private lemma rrEpigraphConstraint_eq_sub_nonpos {E Θ : Type*} (R : E → Θ → ℝ) (p : E) :
    rrEpigraphConstraint R p = {x : ℝ × Θ | R p x.2 - x.1 ≤ 0} := by
  ext x; simp [rrEpigraphConstraint_def]

/-- **Active-constraint property for support constraints in $\mathrm{RR}(\bar{\mathcal{P}})$**:
every support constraint `p` of `rrEpigraphOptValue` satisfies `R p xStar.2 = xStar.1` at every
optimal feasible point `xStar`. -/
theorem eq_of_isSupportConstraint_rrEpigraph {E Θ : Type*} [DecidableEq E]
    [AddCommGroup Θ] [Module ℝ Θ] {U : Set Θ} (hU_conv : Convex ℝ U)
    {R : E → Θ → ℝ} {tFloor : ℝ} {Pbar : Finset E}
    (hR_conv : ∀ q ∈ Pbar, ConvexOn ℝ U (R q)) {p : E}
    (hsup : Optimization.IsSupportConstraint (rrEpigraphBase U tFloor) Prod.fst
      (rrEpigraphConstraint R) Pbar p)
    {xStar : ℝ × Θ} (hx_mem : xStar ∈ Optimization.convexProgramFeasibleSet
      (rrEpigraphBase U tFloor) (rrEpigraphConstraint R) Pbar)
    (hx_opt : ∀ y ∈ Optimization.convexProgramFeasibleSet (rrEpigraphBase U tFloor)
      (rrEpigraphConstraint R) Pbar, xStar.1 ≤ y.1) : R p xStar.2 = xStar.1 := by
  let X := rrEpigraphBase U tFloor; let g : E → (ℝ × Θ) → ℝ := fun q x ↦ R q x.2 - x.1
  have hX := convex_rrEpigraphBase hU_conv tFloor
  have hJ : ConvexOn ℝ X Prod.fst := (LinearMap.fst ℝ ℝ Θ).convexOn hX
  have hC_eq : rrEpigraphConstraint R = fun q ↦ {x : ℝ × Θ | g q x ≤ 0} :=
    funext (rrEpigraphConstraint_eq_sub_nonpos R)
  have hsup' : Optimization.IsSupportConstraint X Prod.fst (fun q ↦ {x ∈ X | g q x ≤
    0}) Pbar p := by
    rw [Optimization.isSupportConstraint_setOf_le_iff]; simpa only [← hC_eq] using hsup
  have hx_mem' : xStar ∈ Optimization.convexProgramFeasibleSet X
      (fun q ↦ {x ∈ X | g q x ≤ 0}) Pbar := by
    rw [Optimization.convexProgramFeasibleSet_setOf_le_eq]; simpa only [← hC_eq] using hx_mem
  have hx_opt' : ∀ y ∈ Optimization.convexProgramFeasibleSet X
      (fun q ↦ {x ∈ X | g q x ≤ 0}) Pbar, xStar.1 ≤ y.1 := fun y hy ↦ by
    rw [Optimization.convexProgramFeasibleSet_setOf_le_eq] at hy
    exact hx_opt y (by simpa only [hC_eq] using hy)
  have hg_conv : ∀ q ∈ Pbar, ConvexOn ℝ X (g q) :=
    fun q hq ↦ convexOn_epigraph_diff hU_conv tFloor (hR_conv q hq)
  have hC_conv : ∀ q ∈ Pbar.erase p, Convex ℝ {x ∈ X | g q x ≤ 0} :=
    fun q hq ↦ (hg_conv q (Finset.erase_subset p Pbar hq)).convex_le 0
  exact sub_eq_zero.mp (Optimization.eq_zero_of_isSupportConstraint_of_mem_iff
    hJ (hg_conv p hsup.mem) hC_conv (fun x hx ↦ by simp [hx]) hsup' hx_mem' hx_opt')

/-- Whenever `Pbar` is nonempty and `tFloor < R p u` on `U`, any optimal epigraph solution
`xStar` has at least one active constraint `p ∈ Pbar` with `R p xStar.2 = xStar.1`. -/
theorem exists_active_constraint_of_isMinOn_rrEpigraph {E Θ : Type*}
    {U : Set Θ} {R : E → Θ → ℝ} {tFloor : ℝ} {Pbar : Finset E} (hPbar_ne : Pbar.Nonempty)
    (hfloor : ∀ p ∈ Pbar, ∀ u ∈ U, tFloor < R p u) {xStar : ℝ × Θ}
    (hx_mem : xStar ∈ Optimization.convexProgramFeasibleSet (rrEpigraphBase U tFloor)
      (rrEpigraphConstraint R) Pbar)
    (hx_opt : IsMinOn Prod.fst (Optimization.convexProgramFeasibleSet (rrEpigraphBase U tFloor)
      (rrEpigraphConstraint R) Pbar) xStar) : ∃ p ∈ Pbar, R p xStar.2 = xStar.1 := by
  by_contra hnone; push Not at hnone
  rw [Optimization.mem_convexProgramFeasibleSet_iff] at hx_mem
  have huStar : xStar.2 ∈ U := (mem_rrEpigraphBase_iff.mp hx_mem.1).2
  let t' : ℝ := Pbar.sup' hPbar_ne (fun p ↦ R p xStar.2)
  have ht'_lt : t' < xStar.1 := (Finset.sup'_lt_iff hPbar_ne).mpr fun p hp ↦
    lt_of_le_of_ne (mem_rrEpigraphConstraint_iff.mp (hx_mem.2 p hp)) (hnone p hp)
  have hp₀ := hPbar_ne.choose_spec
  have hfloor' : tFloor ≤ t' := (hfloor hPbar_ne.choose hp₀ xStar.2 huStar).le.trans
    (Finset.le_sup' (fun p ↦ R p xStar.2) hp₀)
  have ht'_mem : (t', xStar.2) ∈ Optimization.convexProgramFeasibleSet
      (rrEpigraphBase U tFloor) (rrEpigraphConstraint R) Pbar :=
    Optimization.mem_convexProgramFeasibleSet_iff.mpr
      ⟨mem_rrEpigraphBase_iff.mpr ⟨hfloor', huStar⟩,
        fun p hp ↦ mem_rrEpigraphConstraint_iff.mpr (Finset.le_sup' (fun q ↦ R q xStar.2) hp)⟩
  exact ht'_lt.not_ge (hx_opt ht'_mem)

/-- **Algorithm 1 Lemma 1 & Lemma 2 (nonemptiness)**: removing one active non-support
constraint `p ∈ N` from `S ∪ N` leaves a nonempty constraint set `S ∪ N.erase p`. -/
theorem algorithm1_step_nonempty {E Θ : Type*} [DecidableEq E]
    {U : Set Θ} {R : E → Θ → ℝ} {tFloor : ℝ} {Pbar : Finset E}
    (hfloor : ∀ q ∈ Pbar, ∀ u ∈ U, tFloor < R q u) {xStar : ℝ × Θ}
    (hx_mem : xStar ∈ Optimization.convexProgramFeasibleSet (rrEpigraphBase U tFloor)
      (rrEpigraphConstraint R) Pbar)
    (hx_opt : IsMinOn Prod.fst (Optimization.convexProgramFeasibleSet (rrEpigraphBase U tFloor)
      (rrEpigraphConstraint R) Pbar) xStar)
    {p : E} (hpN : p ∈ rrActiveNonSupportSet U R tFloor Pbar xStar) :
    (rrSupportSet U R tFloor Pbar ∪
      (rrActiveNonSupportSet U R tFloor Pbar xStar).erase p).Nonempty := by
  by_contra h_empty
  rw [Finset.not_nonempty_iff_eq_empty, Finset.union_eq_empty] at h_empty
  rcases h_empty with ⟨hS_empty, hN_erase⟩
  obtain ⟨hpP, _, hp_eq⟩ := mem_rrActiveNonSupportSet_iff.mp hpN
  have hx_mem' := Optimization.mem_convexProgramFeasibleSet_iff.mp hx_mem
  have huStar : xStar.2 ∈ U := (mem_rrEpigraphBase_iff.mp hx_mem'.1).2
  have hlt_other : ∀ q ∈ Pbar.erase p, R q xStar.2 < xStar.1 := fun q hq ↦ by
    have hqp : q ≠ p := (Finset.mem_erase.mp hq).1
    have hqP : q ∈ Pbar := (Finset.mem_erase.mp hq).2
    have hq_not_S : q ∉ rrSupportSet U R tFloor Pbar := by
      rw [hS_empty]; exact Finset.notMem_empty q
    have hq_not_N : q ∉ rrActiveNonSupportSet U R tFloor Pbar xStar := fun hqN ↦ by
      have hmem := Finset.mem_erase.mpr ⟨hqp, hqN⟩; rw [hN_erase] at hmem
      exact Finset.notMem_empty q hmem
    exact lt_of_le_of_ne (mem_rrEpigraphConstraint_iff.mp (hx_mem'.2 q hqP)) fun heq ↦
      hq_not_N (mem_rrActiveNonSupportSet_iff.mpr ⟨hqP, hq_not_S, heq⟩)
  let t' : ℝ := if hE : (Pbar.erase p).Nonempty
    then max tFloor ((Pbar.erase p).sup' hE (fun q ↦ R q xStar.2)) else tFloor
  have ht'_ge : tFloor ≤ t' := by
    dsimp only [t']; split_ifs <;> [exact le_max_left _ _; exact le_rfl]
  have ht'_lt : t' < xStar.1 := by
    have hfloor_p : tFloor < R p xStar.2 := hfloor p hpP xStar.2 huStar
    dsimp only [t']; split_ifs with hE
    · exact max_lt (hp_eq ▸ hfloor_p) ((Finset.sup'_lt_iff hE).mpr hlt_other)
    · exact hp_eq ▸ hfloor_p
  have ht'_feas : (t', xStar.2) ∈ Optimization.convexProgramFeasibleSet
      (rrEpigraphBase U tFloor) (rrEpigraphConstraint R) (Pbar.erase p) := by
    refine Optimization.mem_convexProgramFeasibleSet_iff.mpr
      ⟨mem_rrEpigraphBase_iff.mpr ⟨ht'_ge, huStar⟩, fun q hq ↦ ?_⟩
    have hE : (Pbar.erase p).Nonempty := ⟨q, hq⟩
    dsimp only [t']; rw [dite_eq_left_of_eq_true (eq_true hE)]
    exact mem_rrEpigraphConstraint_iff.mpr
      ((Finset.le_sup' (fun r ↦ R r xStar.2) hq).trans (le_max_right _ _))
  have hp_sup : p ∈ rrSupportSet U R tFloor Pbar := mem_rrSupportSet_iff.mpr ⟨hpP,
    (Optimization.isSupportConstraint_iff_exists_lt_of_isMinOn hx_mem hx_opt).mpr
      ⟨hpP, (t', xStar.2), ht'_feas, ht'_lt⟩⟩
  rw [hS_empty] at hp_sup; exact Finset.notMem_empty p hp_sup

/-- **Algorithm 1 Lemma 1 (strict cardinality decrease)**: `S ∪ N.erase p` has strictly fewer
elements than `Pbar` whenever `p ∈ N`. -/
theorem algorithm1_step_card_lt {E Θ : Type*} [DecidableEq E]
    {U : Set Θ} {R : E → Θ → ℝ} {tFloor : ℝ} {Pbar : Finset E} {xStar : ℝ × Θ} {p : E}
    (hpN : p ∈ rrActiveNonSupportSet U R tFloor Pbar xStar) :
    (rrSupportSet U R tFloor Pbar ∪
      (rrActiveNonSupportSet U R tFloor Pbar xStar).erase p).card < Pbar.card := by
  obtain ⟨hpP, hpS, _⟩ := mem_rrActiveNonSupportSet_iff.mp hpN
  have hsub : rrSupportSet U R tFloor Pbar ∪
      (rrActiveNonSupportSet U R tFloor Pbar xStar).erase p ⊆ Pbar := fun q hq ↦
    (Finset.mem_union.mp hq).elim (fun h ↦ (mem_rrSupportSet_iff.mp h).1)
      fun h ↦ (mem_rrActiveNonSupportSet_iff.mp (Finset.erase_subset _ _ h)).1
  have hp_not : p ∉ rrSupportSet U R tFloor Pbar ∪
      (rrActiveNonSupportSet U R tFloor Pbar xStar).erase p := fun hmem ↦
    (Finset.mem_union.mp hmem).elim hpS fun hmemN ↦ (Finset.mem_erase.mp hmemN).1 rfl
  exact Finset.card_lt_card
    (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun heq ↦ hp_not (by rw [heq]; exact hpP)⟩)

/-- **Algorithm 1 Lemma 3 (nonemptiness at termination)**: when no active non-support constraints
remain (`N = ∅`), the support-constraint set `S` is nonempty. -/
theorem algorithm1_base_nonempty {E Θ : Type*} [DecidableEq E]
    {U : Set Θ} {R : E → Θ → ℝ} {tFloor : ℝ} {Pbar : Finset E} (hPbar_ne : Pbar.Nonempty)
    (hfloor : ∀ p ∈ Pbar, ∀ u ∈ U, tFloor < R p u) {xStar : ℝ × Θ}
    (hx_mem : xStar ∈ Optimization.convexProgramFeasibleSet (rrEpigraphBase U tFloor)
      (rrEpigraphConstraint R) Pbar)
    (hx_opt : IsMinOn Prod.fst (Optimization.convexProgramFeasibleSet (rrEpigraphBase U tFloor)
      (rrEpigraphConstraint R) Pbar) xStar)
    (hN_empty : rrActiveNonSupportSet U R tFloor Pbar xStar = ∅) :
    (rrSupportSet U R tFloor Pbar).Nonempty := by
  obtain ⟨p, hpP, hp_eq⟩ :=
    exists_active_constraint_of_isMinOn_rrEpigraph hPbar_ne hfloor hx_mem hx_opt
  by_contra hS_empty; rw [Finset.not_nonempty_iff_eq_empty] at hS_empty
  have hpN : p ∈ rrActiveNonSupportSet U R tFloor Pbar xStar :=
    mem_rrActiveNonSupportSet_iff.mpr ⟨hpP, by rw [hS_empty]; exact Finset.notMem_empty p, hp_eq⟩
  rw [hN_empty] at hpN; exact Finset.notMem_empty p hpN

/-- **Algorithm 1 Lemma 3 (Calafiore–Campi cardinality bound)**: in `ℝ × Θ`, at most
`Module.finrank ℝ Θ + 1` constraints in `Pbar` are support constraints of
`rrEpigraphOptValue`. -/
theorem algorithm1_base_card_le {E Θ : Type*} [DecidableEq E]
    [AddCommGroup Θ] [Module ℝ Θ] [FiniteDimensional ℝ Θ]
    {U : Set Θ} (hU_conv : Convex ℝ U) {R : E → Θ → ℝ} {tFloor : ℝ} {Pbar : Finset E}
    (hR_conv : ∀ p ∈ Pbar, ConvexOn ℝ U (R p)) :
    (rrSupportSet U R tFloor Pbar).card ≤ Module.finrank ℝ Θ + 1 := by
  classical
  let X := rrEpigraphBase U tFloor; let g : E → (ℝ × Θ) → ℝ := fun q x ↦ R q x.2 - x.1
  have hX := convex_rrEpigraphBase hU_conv tFloor
  have hJ : ConvexOn ℝ X Prod.fst := (LinearMap.fst ℝ ℝ Θ).convexOn hX
  have hg : ∀ p ∈ Pbar, ConvexOn ℝ X (g p) :=
    fun p hp ↦ convexOn_epigraph_diff hU_conv tFloor (hR_conv p hp)
  have hC_eq : rrEpigraphConstraint R = fun q ↦ {x : ℝ × Θ | g q x ≤ 0} :=
    funext (rrEpigraphConstraint_eq_sub_nonpos R)
  have hle := Optimization.card_filter_isSupportConstraint_func_le_finrank hX hJ hg
  have hfin : Module.finrank ℝ (ℝ × Θ) = Module.finrank ℝ Θ + 1 := by
    rw [Module.finrank_prod, Module.finrank_self ℝ, add_comm]
  have hsub : rrSupportSet U R tFloor Pbar =
      Pbar.filter (Optimization.IsSupportConstraint X Prod.fst (fun q ↦ {x | g q x ≤ 0}) Pbar) := by
    ext p; simp [mem_rrSupportSet_iff, hC_eq, X]
  rw [hsub]; exact hle.trans_eq hfin

private lemma convex_combo_feasible_of_lt {E Θ : Type*} [DecidableEq E]
    [AddCommGroup Θ] [Module ℝ Θ] {U : Set Θ} (hU_conv : Convex ℝ U)
    {R : E → Θ → ℝ} {tFloor : ℝ} {Pbar T Q : Finset E}
    (hR_conv : ∀ q ∈ Pbar, ConvexOn ℝ U (R q)) (hT : T ⊆ Pbar) (hQ : Q ⊆ Pbar)
    {xStar y : ℝ × Θ} (hx_mem : xStar ∈ Optimization.convexProgramFeasibleSet
      (rrEpigraphBase U tFloor) (rrEpigraphConstraint R) Pbar)
    (hQ_lt : ∀ q ∈ Q, R q xStar.2 < xStar.1)
    (hy_mem : y ∈ Optimization.convexProgramFeasibleSet (rrEpigraphBase U tFloor)
      (rrEpigraphConstraint R) T) (hy_lt : y.1 < xStar.1) :
    ∃ z ∈ Optimization.convexProgramFeasibleSet (rrEpigraphBase U tFloor)
      (rrEpigraphConstraint R) (T ∪ Q), z.1 < xStar.1 := by
  classical
  rw [Optimization.mem_convexProgramFeasibleSet_iff] at hx_mem hy_mem
  have hX := convex_rrEpigraphBase hU_conv tFloor
  let gap : E → ℝ := fun q ↦ max ((R q y.2 - y.1) - (R q xStar.2 - xStar.1)) 1
  let θ : ℝ := if hQne : Q.Nonempty
    then min (1 / 2) ((Q.inf' hQne (fun q ↦ xStar.1 - R q xStar.2)) / Q.sup' hQne gap) else 1 / 2
  have hθ_pos : 0 < θ := by
    dsimp only [θ]; split_ifs with hQne
    · have hd_pos : 0 < Q.sup' hQne gap := lt_of_lt_of_le zero_lt_one
        ((le_max_right _ 1).trans (Finset.le_sup' gap hQne.choose_spec))
      exact lt_min (by norm_num) (div_pos
        ((Finset.lt_inf'_iff hQne).mpr fun q hq ↦ sub_pos.mpr (hQ_lt q hq)) hd_pos)
    · norm_num
  have hθ_lt : θ < 1 := by
    dsimp only [θ]; split_ifs with hQne
    · exact (min_le_left _ _).trans_lt (by norm_num)
    · norm_num
  have hθ_nonneg : 0 ≤ θ := hθ_pos.le
  have h1θ_nonneg : 0 ≤ 1 - θ := sub_nonneg.mpr hθ_lt.le
  have hsum : (1 - θ) + θ = 1 := sub_add_cancel 1 θ
  let z : ℝ × Θ := (1 - θ) • xStar + θ • y
  have hz_feas : z ∈ Optimization.convexProgramFeasibleSet (rrEpigraphBase U tFloor)
      (rrEpigraphConstraint R) (T ∪ Q) := by
    refine Optimization.mem_convexProgramFeasibleSet_iff.mpr
      ⟨hX hx_mem.1 hy_mem.1 h1θ_nonneg hθ_nonneg hsum, fun q hq ↦ ?_⟩
    have hqP : q ∈ Pbar := (Finset.mem_union.mp hq).elim (fun h ↦ hT h) (fun h ↦ hQ h)
    have hg_conv := (convexOn_epigraph_diff hU_conv tFloor (hR_conv q hqP)).2
      hx_mem.1 hy_mem.1 h1θ_nonneg hθ_nonneg hsum
    simp only [smul_eq_mul] at hg_conv
    have hq_nonpos : R q z.2 - z.1 ≤ 0 := by
      rcases Finset.mem_union.mp hq with hqT | hqQ
      · exact hg_conv.trans (add_nonpos
          (mul_nonpos_of_nonneg_of_nonpos h1θ_nonneg
            (sub_nonpos.mpr (mem_rrEpigraphConstraint_iff.mp (hx_mem.2 q (hT hqT)))))
          (mul_nonpos_of_nonneg_of_nonpos hθ_nonneg
            (sub_nonpos.mpr (mem_rrEpigraphConstraint_iff.mp (hy_mem.2 q hqT)))))
      · have hQne : Q.Nonempty := ⟨q, hqQ⟩
        let sMin := Q.inf' hQne (fun r ↦ xStar.1 - R r xStar.2); let dMax := Q.sup' hQne gap
        have hd_pos : 0 < dMax :=
          lt_of_lt_of_le zero_lt_one ((le_max_right _ 1).trans (Finset.le_sup' gap hqQ))
        have hθ_eq : θ ≤ sMin / dMax := by
          dsimp only [θ]; rw [dite_eq_left_of_eq_true (eq_true hQne)]; exact min_le_right _ _
        have hs_le : sMin ≤ xStar.1 - R q xStar.2 := Finset.inf'_le _ hqQ
        have hd_ge : (R q y.2 - y.1) - (R q xStar.2 - xStar.1) ≤ dMax :=
          (le_max_left _ 1).trans (Finset.le_sup' gap hqQ)
        have hmul : θ * ((R q y.2 - y.1) - (R q xStar.2 - xStar.1)) ≤ sMin :=
          (mul_le_mul_of_nonneg_left hd_ge hθ_nonneg).trans
            ((mul_le_mul_of_nonneg_right hθ_eq hd_pos.le).trans
              (div_mul_cancel₀ sMin hd_pos.ne').le)
        have hcomb : (1 - θ) * (R q xStar.2 - xStar.1) + θ * (R q y.2 - y.1) =
            (R q xStar.2 - xStar.1) + θ * ((R q y.2 - y.1) - (R q xStar.2 - xStar.1)) := by ring
        linarith
    exact mem_rrEpigraphConstraint_iff.mpr (sub_nonpos.mp hq_nonpos)
  exact ⟨z, hz_feas, by
    have h1 : z.1 = (1 - θ) * xStar.1 + θ * y.1 := by simp [z]
    linarith [mul_neg_of_pos_of_neg hθ_pos (sub_neg.mpr hy_lt)]⟩

private lemma rrEpigraph_inactive_lt_and_exists_lt {E Θ : Type*} [DecidableEq E]
    {U : Set Θ} {R : E → Θ → ℝ} {tFloor : ℝ} {Pbar T : Finset E} (hT : T ⊆ Pbar)
    {xStar : ℝ × Θ} (hx_mem : xStar ∈ Optimization.convexProgramFeasibleSet
      (rrEpigraphBase U tFloor) (rrEpigraphConstraint R) Pbar)
    (hx_opt : IsMinOn Prod.fst (Optimization.convexProgramFeasibleSet (rrEpigraphBase U tFloor)
      (rrEpigraphConstraint R) Pbar) xStar)
    (hlt : rrEpigraphOptValue U R tFloor T < rrEpigraphOptValue U R tFloor Pbar) :
    (∀ q ∈ Pbar \ (rrSupportSet U R tFloor Pbar ∪ rrActiveNonSupportSet U R tFloor Pbar xStar),
        R q xStar.2 < xStar.1) ∧ ∃ y ∈ Optimization.convexProgramFeasibleSet
        (rrEpigraphBase U tFloor) (rrEpigraphConstraint R) T, y.1 < xStar.1 := by
  have hx_mem' := Optimization.mem_convexProgramFeasibleSet_iff.mp hx_mem
  have hQ_lt : ∀ q ∈ Pbar \ (rrSupportSet U R tFloor Pbar ∪
      rrActiveNonSupportSet U R tFloor Pbar xStar), R q xStar.2 < xStar.1 := fun q hq ↦ by
    have hqP := (Finset.mem_sdiff.mp hq).1; have hqSN := (Finset.mem_sdiff.mp hq).2
    exact lt_of_le_of_ne (mem_rrEpigraphConstraint_iff.mp (hx_mem'.2 q hqP)) fun heq ↦
      hqSN (Finset.mem_union_right _ (mem_rrActiveNonSupportSet_iff.mpr
        ⟨hqP, fun h ↦ hqSN (Finset.mem_union_left _ h), heq⟩))
  have hopt_val : rrEpigraphOptValue U R tFloor Pbar = xStar.1 :=
    IsLeast.csInf_eq ⟨⟨xStar, hx_mem, rfl⟩, fun _ ⟨y, hy, heq⟩ ↦ heq ▸ hx_opt hy⟩
  rw [hopt_val, rrEpigraphOptValue_def] at hlt
  have hne : (Prod.fst '' Optimization.convexProgramFeasibleSet (rrEpigraphBase U tFloor)
      (rrEpigraphConstraint R) T).Nonempty :=
    ⟨xStar.1, xStar, Optimization.convexProgramFeasibleSet_antitone _ _ hT hx_mem, rfl⟩
  obtain ⟨_, ⟨y, hy_mem, rfl⟩, hy_lt⟩ :=
    (csInf_lt_iff (bddBelow_rrEpigraph U R tFloor _) hne).mp hlt
  exact ⟨hQ_lt, y, hy_mem, hy_lt⟩

/-- **Algorithm 1 Lemma 4(a)**: dropping all inactive constraints `O = Pbar \ (S ∪ N)` preserves
the auxiliary epigraph optimal value: $Z^*_{\mathrm{RR}}(\bar{\mathcal{P}}) =
Z^*_{\mathrm{RR}}(\mathcal{S} \cup \mathcal{N})$. -/
theorem rrEpigraphOptValue_eq_union {E Θ : Type*} [DecidableEq E]
    [AddCommGroup Θ] [Module ℝ Θ] {U : Set Θ} (hU_conv : Convex ℝ U)
    {R : E → Θ → ℝ} {tFloor : ℝ} {Pbar : Finset E}
    (hR_conv : ∀ q ∈ Pbar, ConvexOn ℝ U (R q)) {xStar : ℝ × Θ}
    (hx_mem : xStar ∈ Optimization.convexProgramFeasibleSet (rrEpigraphBase U tFloor)
      (rrEpigraphConstraint R) Pbar)
    (hx_opt : IsMinOn Prod.fst (Optimization.convexProgramFeasibleSet (rrEpigraphBase U tFloor)
      (rrEpigraphConstraint R) Pbar) xStar) :
    rrEpigraphOptValue U R tFloor Pbar = rrEpigraphOptValue U R tFloor
      (rrSupportSet U R tFloor Pbar ∪ rrActiveNonSupportSet U R tFloor Pbar xStar) := by
  set S := rrSupportSet U R tFloor Pbar; set N := rrActiveNonSupportSet U R tFloor Pbar xStar
  have hsub : S ∪ N ⊆ Pbar := fun q hq ↦ (Finset.mem_union.mp hq).elim
    (fun h ↦ (mem_rrSupportSet_iff.mp h).1) (fun h ↦ (mem_rrActiveNonSupportSet_iff.mp h).1)
  have hge : rrEpigraphOptValue U R tFloor (S ∪ N) ≤ rrEpigraphOptValue U R tFloor Pbar :=
    csInf_le_csInf (bddBelow_rrEpigraph U R tFloor (S ∪ N)) ⟨xStar.1, xStar, hx_mem, rfl⟩
      (Set.image_mono (Optimization.convexProgramFeasibleSet_antitone _ _ hsub))
  refine le_antisymm ?_ hge; by_contra hlt; push Not at hlt
  obtain ⟨hQ_lt, y, hy_mem, hy_lt⟩ := rrEpigraph_inactive_lt_and_exists_lt hsub hx_mem hx_opt hlt
  obtain ⟨z, hz_mem, hz_lt⟩ := convex_combo_feasible_of_lt hU_conv hR_conv hsub
    Finset.sdiff_subset hx_mem hQ_lt hy_mem hy_lt
  exact hz_lt.not_ge (hx_opt (Optimization.convexProgramFeasibleSet_antitone _ _
    (fun q hq ↦ (Finset.union_sdiff_of_subset hsub).symm ▸ hq) hz_mem))

/-- **Algorithm 1 Lemma 4(b)**: dropping any active non-support constraint `p' ∈ N` along with all
inactive constraints preserves the auxiliary epigraph optimal value:
$Z^*_{\mathrm{RR}}(\bar{\mathcal{P}}) =
Z^*_{\mathrm{RR}}(\mathcal{S} \cup (\mathcal{N} \setminus \{p'\}))$. -/
theorem rrEpigraphOptValue_eq_union_erase {E Θ : Type*} [DecidableEq E]
    [AddCommGroup Θ] [Module ℝ Θ] {U : Set Θ} (hU_conv : Convex ℝ U)
    {R : E → Θ → ℝ} {tFloor : ℝ} {Pbar : Finset E}
    (hR_conv : ∀ q ∈ Pbar, ConvexOn ℝ U (R q)) {xStar : ℝ × Θ}
    (hx_mem : xStar ∈ Optimization.convexProgramFeasibleSet (rrEpigraphBase U tFloor)
      (rrEpigraphConstraint R) Pbar)
    (hx_opt : IsMinOn Prod.fst (Optimization.convexProgramFeasibleSet (rrEpigraphBase U tFloor)
      (rrEpigraphConstraint R) Pbar) xStar)
    {p' : E} (hp'N : p' ∈ rrActiveNonSupportSet U R tFloor Pbar xStar) :
    rrEpigraphOptValue U R tFloor Pbar = rrEpigraphOptValue U R tFloor
      (rrSupportSet U R tFloor Pbar ∪ (rrActiveNonSupportSet U R tFloor Pbar xStar).erase p') := by
  set S := rrSupportSet U R tFloor Pbar; set N := rrActiveNonSupportSet U R tFloor Pbar xStar
  have hsub : S ∪ N.erase p' ⊆ Pbar := fun q hq ↦ (Finset.mem_union.mp hq).elim
    (fun h ↦ (mem_rrSupportSet_iff.mp h).1)
    fun h ↦ (mem_rrActiveNonSupportSet_iff.mp (Finset.erase_subset _ _ h)).1
  have hge : rrEpigraphOptValue U R tFloor (S ∪ N.erase p') ≤ rrEpigraphOptValue U R tFloor Pbar :=
    csInf_le_csInf (bddBelow_rrEpigraph U R tFloor (S ∪ N.erase p'))
      ⟨xStar.1, xStar, hx_mem, rfl⟩
      (Set.image_mono (Optimization.convexProgramFeasibleSet_antitone _ _ hsub))
  refine le_antisymm ?_ hge; by_contra hlt; push Not at hlt
  obtain ⟨hQ_lt, y, hy_mem, hy_lt⟩ := rrEpigraph_inactive_lt_and_exists_lt hsub hx_mem hx_opt hlt
  obtain ⟨z, hz_mem, hz_lt⟩ := convex_combo_feasible_of_lt hU_conv hR_conv hsub
    Finset.sdiff_subset hx_mem hQ_lt hy_mem hy_lt
  have herase_sub : Pbar.erase p' ⊆ (S ∪ N.erase p') ∪ (Pbar \ (S ∪ N)) := fun q hq ↦ by
    have hqp := (Finset.mem_erase.mp hq).1; have hqP := (Finset.mem_erase.mp hq).2
    by_cases hqSN : q ∈ S ∪ N
    · exact Finset.mem_union_left _ ((Finset.mem_union.mp hqSN).elim
        (fun hS ↦ Finset.mem_union_left _ hS)
        (fun hN ↦ Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hqp, hN⟩)))
    · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hqP, hqSN⟩)
  have hz_erase := Optimization.convexProgramFeasibleSet_antitone _ _ herase_sub hz_mem
  obtain ⟨hp'P, hp'S, _⟩ := mem_rrActiveNonSupportSet_iff.mp hp'N
  exact hp'S (mem_rrSupportSet_iff.mpr ⟨hp'P,
    (Optimization.isSupportConstraint_iff_exists_lt_of_isMinOn hx_mem hx_opt).mpr
      ⟨hp'P, z, hz_erase, hz_lt⟩⟩)

/-- Constructive price-set reduction procedure (Algorithm 1 of Section EC.1.8): iteratively
discards all inactive constraints and one active non-support constraint until only support
constraints remain. -/
@[expose] noncomputable def algorithm1Reduce {E Θ : Type*} [DecidableEq E] [TopologicalSpace Θ]
    (P : Finset E) (U : Set Θ) (R : E → Θ → ℝ) (tFloor : ℝ)
    (hU_ne : U.Nonempty) (hU_comp : IsCompact U) (hR_cont : ∀ p ∈ P, ContinuousOn (R p) U)
    (hfloor : ∀ p ∈ P, ∀ u ∈ U, tFloor < R p u)
    (Pbar : Finset E) (hPbar_sub : Pbar ⊆ P) (hPbar_ne : Pbar.Nonempty) : Finset E :=
  let hex := exists_isMinOn_rrEpigraph hU_ne hU_comp hPbar_ne
    (fun p hp ↦ hR_cont p (hPbar_sub hp)) (fun p hp u hu ↦ (hfloor p (hPbar_sub hp) u hu).le)
  let S := rrSupportSet U R tFloor Pbar; let N := rrActiveNonSupportSet U R tFloor Pbar hex.choose
  if hN : N.Nonempty then
    let Pnext := S ∪ N.erase hN.choose
    have hPnext_sub : Pnext ⊆ P := fun q hq ↦ hPbar_sub ((Finset.mem_union.mp hq).elim
      (fun h ↦ (mem_rrSupportSet_iff.mp h).1)
      fun h ↦ (mem_rrActiveNonSupportSet_iff.mp (Finset.erase_subset _ _ h)).1)
    have hPnext_ne : Pnext.Nonempty := algorithm1_step_nonempty
      (fun q hq u hu ↦ hfloor q (hPbar_sub hq) u hu) hex.choose_spec.1 hex.choose_spec.2.1
      hN.choose_spec
    algorithm1Reduce P U R tFloor hU_ne hU_comp hR_cont hfloor Pnext hPnext_sub hPnext_ne
  else S
termination_by Pbar.card
decreasing_by exact algorithm1_step_card_lt hN.choose_spec

private lemma algorithm1Reduce_basic_spec {E Θ : Type*} [DecidableEq E] [TopologicalSpace Θ]
    (P : Finset E) (U : Set Θ) (R : E → Θ → ℝ) (tFloor : ℝ)
    (hU_ne : U.Nonempty) (hU_comp : IsCompact U) (hR_cont : ∀ p ∈ P, ContinuousOn (R p) U)
    (hfloor : ∀ p ∈ P, ∀ u ∈ U, tFloor < R p u)
    (Pbar : Finset E) (hPbar_sub : Pbar ⊆ P) (hPbar_ne : Pbar.Nonempty) :
    let res := algorithm1Reduce P U R tFloor hU_ne hU_comp hR_cont hfloor Pbar hPbar_sub hPbar_ne
    res ⊆ Pbar ∧ res.Nonempty := by
  suffices h : ∀ k (Pbar : Finset E) (hPbar_sub : Pbar ⊆ P) (hPbar_ne : Pbar.Nonempty),
      Pbar.card = k →
      let res := algorithm1Reduce P U R tFloor hU_ne hU_comp hR_cont hfloor Pbar hPbar_sub hPbar_ne
      res ⊆ Pbar ∧ res.Nonempty from h Pbar.card Pbar hPbar_sub hPbar_ne rfl
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro Pbar hPbar_sub hPbar_ne hk; dsimp only; rw [algorithm1Reduce]; dsimp only
    let hex := exists_isMinOn_rrEpigraph hU_ne hU_comp hPbar_ne
      (fun p hp ↦ hR_cont p (hPbar_sub hp)) (fun p hp u hu ↦ (hfloor p (hPbar_sub hp) u hu).le)
    split_ifs with hN
    · have hPnext_sub : rrSupportSet U R tFloor Pbar ∪
          (rrActiveNonSupportSet U R tFloor Pbar hex.choose).erase hN.choose ⊆ P := fun q hq ↦
        hPbar_sub ((Finset.mem_union.mp hq).elim (fun h ↦ (mem_rrSupportSet_iff.mp h).1)
          fun h ↦ (mem_rrActiveNonSupportSet_iff.mp (Finset.erase_subset _ _ h)).1)
      have hPnext_ne := algorithm1_step_nonempty (fun q hq u hu ↦ hfloor q (hPbar_sub hq) u hu)
        hex.choose_spec.1 hex.choose_spec.2.1 hN.choose_spec
      have hih := ih _ (hk ▸ algorithm1_step_card_lt hN.choose_spec) _ hPnext_sub hPnext_ne rfl
      refine ⟨hih.1.trans fun q hq ↦ (Finset.mem_union.mp hq).elim
        (fun h ↦ (mem_rrSupportSet_iff.mp h).1)
        fun h ↦ (mem_rrActiveNonSupportSet_iff.mp (Finset.erase_subset _ _ h)).1, hih.2⟩
    · rw [Finset.not_nonempty_iff_eq_empty] at hN
      exact ⟨fun q hq ↦ (mem_rrSupportSet_iff.mp hq).1, algorithm1_base_nonempty hPbar_ne
        (fun p hp u hu ↦ hfloor p (hPbar_sub hp) u hu) hex.choose_spec.1 hex.choose_spec.2.1 hN⟩

/-- The output of `algorithm1Reduce` is a subset of the starting price set `Pbar`. -/
theorem algorithm1Reduce_subset {E Θ : Type*} [DecidableEq E] [TopologicalSpace Θ]
    (P : Finset E) (U : Set Θ) (R : E → Θ → ℝ) (tFloor : ℝ)
    (hU_ne : U.Nonempty) (hU_comp : IsCompact U) (hR_cont : ∀ p ∈ P, ContinuousOn (R p) U)
    (hfloor : ∀ p ∈ P, ∀ u ∈ U, tFloor < R p u)
    (Pbar : Finset E) (hPbar_sub : Pbar ⊆ P) (hPbar_ne : Pbar.Nonempty) :
    algorithm1Reduce P U R tFloor hU_ne hU_comp hR_cont hfloor Pbar hPbar_sub hPbar_ne ⊆ Pbar :=
  (algorithm1Reduce_basic_spec P U R tFloor hU_ne hU_comp hR_cont hfloor Pbar hPbar_sub hPbar_ne).1

/-- The output of `algorithm1Reduce` is nonempty. -/
theorem algorithm1Reduce_nonempty {E Θ : Type*} [DecidableEq E] [TopologicalSpace Θ]
    (P : Finset E) (U : Set Θ) (R : E → Θ → ℝ) (tFloor : ℝ)
    (hU_ne : U.Nonempty) (hU_comp : IsCompact U) (hR_cont : ∀ p ∈ P, ContinuousOn (R p) U)
    (hfloor : ∀ p ∈ P, ∀ u ∈ U, tFloor < R p u)
    (Pbar : Finset E) (hPbar_sub : Pbar ⊆ P) (hPbar_ne : Pbar.Nonempty) :
    (algorithm1Reduce P U R tFloor hU_ne hU_comp hR_cont hfloor
      Pbar hPbar_sub hPbar_ne).Nonempty :=
  (algorithm1Reduce_basic_spec P U R tFloor hU_ne hU_comp hR_cont hfloor Pbar hPbar_sub hPbar_ne).2

private lemma algorithm1Reduce_convex_spec {E Θ : Type*} [DecidableEq E]
    [TopologicalSpace Θ] [AddCommGroup Θ] [Module ℝ Θ] [FiniteDimensional ℝ Θ]
    (P : Finset E) (U : Set Θ) (R : E → Θ → ℝ) (tFloor : ℝ)
    (hU_ne : U.Nonempty) (hU_comp : IsCompact U) (hU_conv : Convex ℝ U)
    (hR_conv : ∀ p ∈ P, ConvexOn ℝ U (R p)) (hR_cont : ∀ p ∈ P, ContinuousOn (R p) U)
    (hfloor : ∀ p ∈ P, ∀ u ∈ U, tFloor < R p u)
    (Pbar : Finset E) (hPbar_sub : Pbar ⊆ P) (hPbar_ne : Pbar.Nonempty) :
    let res := algorithm1Reduce P U R tFloor hU_ne hU_comp hR_cont hfloor Pbar hPbar_sub hPbar_ne
    res.card ≤ Module.finrank ℝ Θ + 1 ∧
      rrEpigraphOptValue U R tFloor res = rrEpigraphOptValue U R tFloor Pbar := by
  suffices h : ∀ k (Pbar : Finset E) (hPbar_sub : Pbar ⊆ P) (hPbar_ne : Pbar.Nonempty),
      Pbar.card = k →
      let res := algorithm1Reduce P U R tFloor hU_ne hU_comp hR_cont hfloor Pbar hPbar_sub hPbar_ne
      res.card ≤ Module.finrank ℝ Θ + 1 ∧
        rrEpigraphOptValue U R tFloor res = rrEpigraphOptValue U R tFloor Pbar from
    h Pbar.card Pbar hPbar_sub hPbar_ne rfl
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro Pbar hPbar_sub hPbar_ne hk; dsimp only; rw [algorithm1Reduce]; dsimp only
    let hex := exists_isMinOn_rrEpigraph hU_ne hU_comp hPbar_ne
      (fun p hp ↦ hR_cont p (hPbar_sub hp)) (fun p hp u hu ↦ (hfloor p (hPbar_sub hp) u hu).le)
    split_ifs with hN
    · have hPnext_sub : rrSupportSet U R tFloor Pbar ∪
          (rrActiveNonSupportSet U R tFloor Pbar hex.choose).erase hN.choose ⊆ P := fun q hq ↦
        hPbar_sub ((Finset.mem_union.mp hq).elim (fun h ↦ (mem_rrSupportSet_iff.mp h).1)
          fun h ↦ (mem_rrActiveNonSupportSet_iff.mp (Finset.erase_subset _ _ h)).1)
      have hPnext_ne := algorithm1_step_nonempty (fun q hq u hu ↦ hfloor q (hPbar_sub hq) u hu)
        hex.choose_spec.1 hex.choose_spec.2.1 hN.choose_spec
      have hih := ih _ (hk ▸ algorithm1_step_card_lt hN.choose_spec) _ hPnext_sub hPnext_ne rfl
      exact ⟨hih.1, hih.2.trans (rrEpigraphOptValue_eq_union_erase hU_conv
        (fun q hq ↦ hR_conv q (hPbar_sub hq)) hex.choose_spec.1 hex.choose_spec.2.1
        hN.choose_spec).symm⟩
    · rw [Finset.not_nonempty_iff_eq_empty] at hN
      have hstep := rrEpigraphOptValue_eq_union hU_conv
        (fun q hq ↦ hR_conv q (hPbar_sub hq)) hex.choose_spec.1 hex.choose_spec.2.1
      rw [hN, Finset.union_empty] at hstep
      exact ⟨algorithm1_base_card_le hU_conv fun p hp ↦ hR_conv p (hPbar_sub hp), hstep.symm⟩

/-- The output of `algorithm1Reduce` has cardinality at most `Module.finrank ℝ Θ + 1`. -/
theorem algorithm1Reduce_card_le {E Θ : Type*} [DecidableEq E]
    [TopologicalSpace Θ] [AddCommGroup Θ] [Module ℝ Θ] [FiniteDimensional ℝ Θ]
    (P : Finset E) (U : Set Θ) (R : E → Θ → ℝ) (tFloor : ℝ)
    (hU_ne : U.Nonempty) (hU_comp : IsCompact U) (hU_conv : Convex ℝ U)
    (hR_conv : ∀ p ∈ P, ConvexOn ℝ U (R p)) (hR_cont : ∀ p ∈ P, ContinuousOn (R p) U)
    (hfloor : ∀ p ∈ P, ∀ u ∈ U, tFloor < R p u)
    (Pbar : Finset E) (hPbar_sub : Pbar ⊆ P) (hPbar_ne : Pbar.Nonempty) :
    (algorithm1Reduce P U R tFloor hU_ne hU_comp hR_cont hfloor
      Pbar hPbar_sub hPbar_ne).card ≤ Module.finrank ℝ Θ + 1 :=
  (algorithm1Reduce_convex_spec P U R tFloor hU_ne hU_comp hU_conv hR_conv hR_cont hfloor
    Pbar hPbar_sub hPbar_ne).1

/-- `algorithm1Reduce` preserves the auxiliary epigraph optimal value:
$Z^*_{\mathrm{RR}}(\mathcal{S}^*) = Z^*_{\mathrm{RR}}(\bar{\mathcal{P}})$. -/
theorem algorithm1Reduce_optValue_eq {E Θ : Type*} [DecidableEq E]
    [TopologicalSpace Θ] [AddCommGroup Θ] [Module ℝ Θ] [FiniteDimensional ℝ Θ]
    (P : Finset E) (U : Set Θ) (R : E → Θ → ℝ) (tFloor : ℝ)
    (hU_ne : U.Nonempty) (hU_comp : IsCompact U) (hU_conv : Convex ℝ U)
    (hR_conv : ∀ p ∈ P, ConvexOn ℝ U (R p)) (hR_cont : ∀ p ∈ P, ContinuousOn (R p) U)
    (hfloor : ∀ p ∈ P, ∀ u ∈ U, tFloor < R p u)
    (Pbar : Finset E) (hPbar_sub : Pbar ⊆ P) (hPbar_ne : Pbar.Nonempty) :
    rrEpigraphOptValue U R tFloor
        (algorithm1Reduce P U R tFloor hU_ne hU_comp hR_cont hfloor Pbar hPbar_sub hPbar_ne) =
      rrEpigraphOptValue U R tFloor Pbar :=
  (algorithm1Reduce_convex_spec P U R tFloor hU_ne hU_comp hU_conv hR_conv hR_cont hfloor
    Pbar hPbar_sub hPbar_ne).2

end ConvexUCapacity

/-! ### Theorem 4: Support complexity over convex compact uncertainty sets -/

section Theorem4

private lemma exists_tFloor_lt {E Θ : Type*} [TopologicalSpace Θ]
    {P : Finset E} (hP : P.Nonempty) {U : Set Θ} (hU_comp : IsCompact U)
    {R : E → Θ → ℝ} (hR_cont : ∀ p ∈ P, ContinuousOn (R p) U) :
    ∃ tFloor : ℝ, ∀ p ∈ P, ∀ u ∈ U, tFloor < R p u := by
  let tFloor : ℝ := P.inf' hP (fun p ↦ sInf ((fun u ↦ R p u) '' U)) - 1
  refine ⟨tFloor, fun p hp u hu ↦ ?_⟩
  have hbdd : BddBelow ((fun u ↦ R p u) '' U) :=
    (hU_comp.image_of_continuousOn (hR_cont p hp)).bddBelow
  have hle₁ : sInf ((fun u ↦ R p u) '' U) ≤ R p u := csInf_le hbdd ⟨u, hu, rfl⟩
  have hle₂ : P.inf' hP (fun q ↦ sInf ((fun v ↦ R q v) '' U)) ≤
      sInf ((fun v ↦ R p v) '' U) := Finset.inf'_le _ hp
  dsimp only [tFloor]
  linarith

private lemma exists_optimal_on_reduced_subset {E Θ : Type*}
    [TopologicalSpace Θ] [AddCommGroup Θ] [Module ℝ Θ] [IsTopologicalAddGroup Θ]
    [ContinuousSMul ℝ Θ]
    {SStar : Finset E} (hS_ne : SStar.Nonempty) {U : Set Θ} (hU_ne : U.Nonempty)
    (hU_comp : IsCompact U) (hU_conv : Convex ℝ U) {R : E → Θ → ℝ}
    (hR_conv : ∀ p ∈ SStar, ConvexOn ℝ U (R p))
    (hR_cont : ∀ p ∈ SStar, ContinuousOn (R p) U) :
    ∃ πSub : {p : E // p ∈ SStar} → ℝ,
      πSub ∈ PaperLib.ProbabilityTheory.discreteSimplex {p : E // p ∈ SStar} ∧
      sInf ((fun u ↦ ∑ x : {p : E // p ∈ SStar}, R x.1 u * πSub x) '' U) =
        sInf ((fun u ↦ SStar.sup' hS_ne (fun p ↦ R p u)) '' U) := by
  classical
  let SSub := {p : E // p ∈ SStar}
  have hSSub_ne : Nonempty SSub := ⟨⟨hS_ne.choose, hS_ne.choose_spec⟩⟩
  let Y : Set (SSub → ℝ) := PaperLib.ProbabilityTheory.discreteSimplex SSub
  let L : Θ → (SSub → ℝ) → ℝ := fun u π ↦ ∑ x : SSub, R x.1 u * π x
  have hbdd_below : ∀ π ∈ Y, BddBelow ((fun u ↦ L u π) '' U) := fun π _ ↦
    (hU_comp.image_of_continuousOn (continuousOn_finsetSum Finset.univ fun x _ ↦
      (hR_cont x.1 x.2).mul continuousOn_const)).bddBelow
  have hlsc : ∀ π ∈ Y, LowerSemicontinuousOn (fun u ↦ L u π) U := fun π _ ↦
    (continuousOn_finsetSum Finset.univ fun x _ ↦
      (hR_cont x.1 x.2).mul continuousOn_const).lowerSemicontinuousOn
  have hqconv : ∀ π ∈ Y, QuasiconvexOn ℝ U (fun u ↦ L u π) := fun π hπ ↦ by
    rw [PaperLib.ProbabilityTheory.mem_discreteSimplex_iff] at hπ
    exact ConvexOn.quasiconvexOn ⟨hU_conv, fun u hu v hv a b ha hb hab ↦ by
      simp only [L, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun x _ ↦ by
        have hx := (hR_conv x.1 x.2).2 hu hv ha hb hab
        simp only [smul_eq_mul] at hx
        linarith [mul_le_mul_of_nonneg_right hx (hπ.1 x)]⟩
  have husc : ∀ u ∈ U, UpperSemicontinuousOn (fun π ↦ L u π) Y := fun u _ ↦
    (continuous_finsetSum Finset.univ fun x _ ↦
      continuous_const.mul (continuous_apply x)).continuousOn.upperSemicontinuousOn
  have hqconc : ∀ u ∈ U, QuasiconcaveOn ℝ Y (fun π ↦ L u π) := fun u _ ↦
    ConcaveOn.quasiconcaveOn
      ⟨PaperLib.ProbabilityTheory.convex_discreteSimplex, fun π₁ _ π₂ _ a b _ _ _ ↦ by
        simp only [L, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, ← mul_assoc,
          Finset.sum_add_distrib]
        refine le_of_eq (congrArg₂ (· + ·) ?_ ?_) <;>
          · rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ ↦ by ring⟩
  obtain ⟨πSub, hπSub_mem, hπSub_eq, _⟩ :=
    Optimization.exists_sInf_eq_minimaxValue_of_quasiconvexOn
      hU_ne PaperLib.ProbabilityTheory.nonempty_discreteSimplex
      PaperLib.ProbabilityTheory.isCompact_discreteSimplex
      hbdd_below hlsc hqconv husc hqconc
  have hminimax :
      GameTheory.minimaxValue U Y L = sInf ((fun u ↦ SStar.sup' hS_ne (fun p ↦ R p u)) '' U) := by
    rw [GameTheory.minimaxValue_def]
    refine congrArg sInf (Set.ext fun z ↦ ?_)
    have hinner : ∀ u, sSup ((fun π ↦ L u π) '' Y) = SStar.sup' hS_ne (fun p ↦ R p u) := fun u ↦ by
      rw [← sSup_sum_mul_simplex_eq_sup' hS_ne (fun p ↦ R p u)]
      refine congrArg sSup (Set.ext fun r ↦ ?_)
      simp only [Set.mem_image, Set.mem_ofPred_eq, L]
      constructor
      · rintro ⟨π, hπ, rfl⟩
        rw [PaperLib.ProbabilityTheory.mem_discreteSimplex_iff] at hπ
        refine ⟨fun p ↦ if hp : p ∈ SStar then π ⟨p, hp⟩ else 0,
          ⟨fun p hp ↦ by simp [hp, hπ.1 ⟨p, hp⟩], by
            rw [← Finset.sum_attach SStar, ← Finset.univ_eq_attach]
            exact (Finset.sum_congr rfl fun x _ ↦ by simp).trans hπ.2⟩,
          by rw [← Finset.sum_attach SStar, ← Finset.univ_eq_attach]
             exact Finset.sum_congr rfl fun x _ ↦ by simp⟩
      · rintro ⟨π, hπ, rfl⟩
        exact ⟨fun x : SSub ↦ π x.1, PaperLib.ProbabilityTheory.mem_discreteSimplex_iff.mpr
          ⟨fun x ↦ hπ.1 x.1 x.2,
            by rw [Finset.univ_eq_attach]; exact (Finset.sum_attach SStar π).trans hπ.2⟩,
          by rw [Finset.univ_eq_attach]; exact Finset.sum_attach SStar (fun p ↦ R p u * π p)⟩
    simp only [Set.mem_image]
    exact ⟨fun ⟨u, hu, hz⟩ ↦ ⟨u, hu, (hinner u).symm.trans hz⟩,
      fun ⟨u, hu, hz⟩ ↦ ⟨u, hu, (hinner u).trans hz⟩⟩
  exact ⟨πSub, hπSub_mem, hπSub_eq.trans hminimax⟩

/-- **Theorem 4 (`theorem:complexity_convexUcal`)**: when `P` is a nonempty finite price set,
`U` is a nonempty compact convex subset of a finite-dimensional real topological vector space `Θ`,
and every revenue slice `R p` is convex and continuous on `U`, there exists an optimal simplex
weight `π*` for `rrpoDiscreteValue P U R` supported on at most `Module.finrank ℝ Θ + 1` price
vectors. -/
theorem exists_optimal_support_card_le_of_convexUcal {E Θ : Type*}
    [TopologicalSpace Θ] [AddCommGroup Θ] [Module ℝ Θ] [IsTopologicalAddGroup Θ]
    [ContinuousSMul ℝ Θ] [FiniteDimensional ℝ Θ]
    {P : Finset E} (hP : P.Nonempty) {U : Set Θ} (hU_ne : U.Nonempty)
    (hU_comp : IsCompact U) (hU_conv : Convex ℝ U) {R : E → Θ → ℝ}
    (hR_conv : ∀ p ∈ P, ConvexOn ℝ U (R p))
    (hR_cont : ∀ p ∈ P, ContinuousOn (R p) U) :
    ∃ πStar : E → ℝ, P.IsSimplexWeightOn πStar ∧
      (P.filter (fun p ↦ 0 < πStar p)).card ≤ Module.finrank ℝ Θ + 1 ∧
      sInf ((fun u ↦ ∑ p ∈ P, R p u * πStar p) '' U) = rrpoDiscreteValue P U R := by
  classical
  obtain ⟨tFloor, hfloor⟩ := exists_tFloor_lt hP hU_comp hR_cont
  let SStar := algorithm1Reduce P U R tFloor hU_ne hU_comp hR_cont hfloor P Finset.Subset.rfl hP
  have hS_sub : SStar ⊆ P :=
    algorithm1Reduce_subset P U R tFloor hU_ne hU_comp hR_cont hfloor P Finset.Subset.rfl hP
  have hS_ne : SStar.Nonempty :=
    algorithm1Reduce_nonempty P U R tFloor hU_ne hU_comp hR_cont hfloor P Finset.Subset.rfl hP
  have hS_card : SStar.card ≤ Module.finrank ℝ Θ + 1 :=
    algorithm1Reduce_card_le P U R tFloor hU_ne hU_comp hU_conv hR_conv hR_cont hfloor P
      Finset.Subset.rfl hP
  have hS_opt : rrEpigraphOptValue U R tFloor SStar = rrEpigraphOptValue U R tFloor P :=
    algorithm1Reduce_optValue_eq P U R tFloor hU_ne hU_comp hU_conv hR_conv hR_cont hfloor P
      Finset.Subset.rfl hP
  obtain ⟨πSub, hπSub_mem, hπSub_eq⟩ := exists_optimal_on_reduced_subset hS_ne hU_ne hU_comp
    hU_conv (fun p hp ↦ hR_conv p (hS_sub hp)) (fun p hp ↦ hR_cont p (hS_sub hp))
  let πStar : E → ℝ := fun p ↦ if hp : p ∈ SStar then πSub ⟨p, hp⟩ else 0
  rw [PaperLib.ProbabilityTheory.mem_discreteSimplex_iff] at hπSub_mem
  have hπStar_simplex : P.IsSimplexWeightOn πStar := by
    refine ⟨fun p _ ↦ ?_, ?_⟩
    · by_cases hp : p ∈ SStar
      · simpa [πStar, hp] using hπSub_mem.1 ⟨p, hp⟩
      · simp [πStar, hp]
    · have hsum_sub : ∑ p ∈ P, πStar p = ∑ p ∈ SStar, πStar p :=
        (Finset.sum_subset hS_sub fun p _ hpS ↦ by simp [πStar, hpS]).symm
      rw [hsum_sub, ← Finset.sum_attach SStar πStar, ← Finset.univ_eq_attach]
      exact (Finset.sum_congr rfl fun x _ ↦ by simp [πStar, x.2]).trans hπSub_mem.2
  have hsupp_sub : P.filter (fun p ↦ 0 < πStar p) ⊆ SStar := fun p hp ↦ by
    have hpos : 0 < πStar p := (Finset.mem_filter.mp hp).2
    by_contra hpS
    simp [πStar, hpS] at hpos
  have hsum_eq : ∀ u, ∑ p ∈ P, R p u * πStar p =
      ∑ x : {p : E // p ∈ SStar}, R x.1 u * πSub x := fun u ↦ by
    rw [← (Finset.sum_subset hS_sub fun p _ hpS ↦ by simp [πStar, hpS]),
      ← Finset.sum_attach SStar (fun p ↦ R p u * πStar p), ← Finset.univ_eq_attach]
    exact Finset.sum_congr rfl fun x _ ↦ by simp [πStar, x.2]
  refine ⟨πStar, hπStar_simplex, (Finset.card_le_card hsupp_sub).trans hS_card, ?_⟩
  calc sInf ((fun u ↦ ∑ p ∈ P, R p u * πStar p) '' U)
      = sInf ((fun u ↦ ∑ x : {p : E // p ∈ SStar}, R x.1 u * πSub x) '' U) := by
          congr 1; ext r; simp [hsum_eq]
    _ = sInf ((fun u ↦ SStar.sup' hS_ne (fun p ↦ R p u)) '' U) := hπSub_eq
    _ = rrEpigraphOptValue U R tFloor SStar :=
          (rrEpigraphOptValue_eq_sInf_sup' hU_ne hU_comp hS_ne
            (fun p hp ↦ hR_cont p (hS_sub hp))
            (fun p hp u hu ↦ (hfloor p (hS_sub hp) u hu).le)).symm
    _ = rrEpigraphOptValue U R tFloor P := hS_opt
    _ = sInf ((fun u ↦ P.sup' hP (fun p ↦ R p u)) '' U) :=
          rrEpigraphOptValue_eq_sInf_sup' hU_ne hU_comp hP hR_cont
            (fun p hp u hu ↦ (hfloor p hp u hu).le)
    _ = rrpoDiscreteValue P U R :=
          (rrpoDiscreteValue_eq_inf_sup_of_convexOn_isCompact hP hU_ne hU_comp hR_cont hR_conv).symm

/-- Corollary of Theorem 4 for globally convex slices `ConvexOn ℝ Set.univ (R p)` on any
finite-dimensional real normed space, discharging continuity automatically via
`ConvexOn.continuousOn`. -/
theorem exists_optimal_support_card_le_of_convexOn_univ {E Θ : Type*}
    [NormedAddCommGroup Θ] [NormedSpace ℝ Θ] [FiniteDimensional ℝ Θ]
    {P : Finset E} (hP : P.Nonempty) {U : Set Θ} (hU_ne : U.Nonempty)
    (hU_comp : IsCompact U) (hU_conv : Convex ℝ U) {R : E → Θ → ℝ}
    (hR_univ : ∀ p ∈ P, ConvexOn ℝ Set.univ (R p)) :
    ∃ πStar : E → ℝ, P.IsSimplexWeightOn πStar ∧
      (P.filter (fun p ↦ 0 < πStar p)).card ≤ Module.finrank ℝ Θ + 1 ∧
      sInf ((fun u ↦ ∑ p ∈ P, R p u * πStar p) '' U) = rrpoDiscreteValue P U R :=
  exists_optimal_support_card_le_of_convexUcal hP hU_ne hU_comp hU_conv
    (fun p hp ↦ (hR_univ p hp).subset (Set.subset_univ U) hU_conv)
    (fun p hp ↦ ((hR_univ p hp).continuousOn isOpen_univ).mono (Set.subset_univ U))

/-- Euclidean $\mathbb{R}^M$ specialization of Theorem 4
(`exists_optimal_support_card_le_of_convexUcal`), bounding optimal support cardinality by `M +
  1`. -/
theorem exists_optimal_support_card_le_fin {E : Type*} {M : ℕ}
    {P : Finset E} (hP : P.Nonempty) {U : Set (Fin M → ℝ)} (hU_ne : U.Nonempty)
    (hU_comp : IsCompact U) (hU_conv : Convex ℝ U) {R : E → (Fin M → ℝ) → ℝ}
    (hR_conv : ∀ p ∈ P, ConvexOn ℝ U (R p))
    (hR_cont : ∀ p ∈ P, ContinuousOn (R p) U) :
    ∃ πStar : E → ℝ, P.IsSimplexWeightOn πStar ∧
      (P.filter (fun p ↦ 0 < πStar p)).card ≤ M + 1 ∧
      sInf ((fun u ↦ ∑ p ∈ P, R p u * πStar p) '' U) = rrpoDiscreteValue P U R := by
  simpa only [Module.finrank_fin_fun] using
    exists_optimal_support_card_le_of_convexUcal hP hU_ne hU_comp hU_conv hR_conv hR_cont

/-- Euclidean $\mathbb{R}^M$ specialization of Theorem 4 for globally convex slices
`ConvexOn ℝ Set.univ (R p)`, requiring no explicit continuity hypothesis. -/
theorem exists_optimal_support_card_le_fin_of_convexOn_univ {E : Type*} {M : ℕ}
    {P : Finset E} (hP : P.Nonempty) {U : Set (Fin M → ℝ)} (hU_ne : U.Nonempty)
    (hU_comp : IsCompact U) (hU_conv : Convex ℝ U) {R : E → (Fin M → ℝ) → ℝ}
    (hR_univ : ∀ p ∈ P, ConvexOn ℝ Set.univ (R p)) :
    ∃ πStar : E → ℝ, P.IsSimplexWeightOn πStar ∧
      (P.filter (fun p ↦ 0 < πStar p)).card ≤ M + 1 ∧
      sInf ((fun u ↦ ∑ p ∈ P, R p u * πStar p) '' U) = rrpoDiscreteValue P U R := by
  simpa only [Module.finrank_fin_fun] using
    exists_optimal_support_card_le_of_convexOn_univ hP hU_ne hU_comp hU_conv hR_univ

end Theorem4

/-! ### Section EC.7.4 Proposition 2: Support complexity over finite uncertainty sets -/

section Proposition2

private noncomputable def finiteUcalLPMatrix {E Θ : Type*} (P : Finset E) (U : Finset Θ)
    (R : E → Θ → ℝ) :
    Matrix (Option {u : Θ // u ∈ U}) ({p : E // p ∈ P} ⊕ ({u : Θ // u ∈ U} ⊕ Unit)) ℝ :=
  Matrix.of fun r c ↦ match r, c with
    | none, .inl _ => 1
    | none, .inr _ => 0
    | some u, .inl p => -R p.1 u.1
    | some u, .inr (.inl u') => @ite ℝ (u' = u) (Classical.propDecidable _) 1 0
    | some _, .inr (.inr ()) => 1

private def finiteUcalLPRhs {Θ : Type*} (U : Finset Θ) : Option {u : Θ // u ∈ U} → ℝ
  | none => 1
  | some _ => 0

private def finiteUcalLPCost {E Θ : Type*} (P : Finset E) (U : Finset Θ) :
    {p : E // p ∈ P} ⊕ ({u : Θ // u ∈ U} ⊕ Unit) → ℝ
  | .inl _ => 0
  | .inr (.inl _) => 0
  | .inr (.inr ()) => -1

private lemma finiteUcalLPMatrix_mulVec_none {E Θ : Type*} (P : Finset E) (U : Finset Θ)
    (R : E → Θ → ℝ) (x : {p : E // p ∈ P} ⊕ ({u : Θ // u ∈ U} ⊕ Unit) → ℝ) :
    (finiteUcalLPMatrix P U R *ᵥ x) none = ∑ p : {p : E // p ∈ P}, x (.inl p) := by
  simp [Matrix.mulVec, dotProduct, finiteUcalLPMatrix, Fintype.sum_sum_type]

private lemma finiteUcalLPMatrix_mulVec_some {E Θ : Type*} (P : Finset E) (U : Finset Θ)
    (R : E → Θ → ℝ) (x : {p : E // p ∈ P} ⊕ ({u : Θ // u ∈ U} ⊕ Unit) → ℝ)
    (u : {u : Θ // u ∈ U}) :
    (finiteUcalLPMatrix P U R *ᵥ x) (some u) =
      x (.inr (.inr ())) + x (.inr (.inl u)) - ∑ p : {p : E // p ∈ P}, R p.1 u.1 * x (.inl p) := by
  classical
  have hsum_ite : ∑ u' : {u : Θ // u ∈ U},
      (@ite ℝ (u' = u) (Classical.propDecidable _) 1 0) * x (.inr (.inl u')) =
        x (.inr (.inl u)) := by
    rw [Finset.sum_eq_single u (fun u' _ hu' ↦ by simp [hu'])
      (fun habs ↦ False.elim (habs (Finset.mem_univ u)))]
    simp
  simp only [Matrix.mulVec, dotProduct, finiteUcalLPMatrix, Matrix.of_apply,
    Fintype.sum_sum_type, hsum_ite, Fintype.sum_unique, one_mul, neg_mul,
    Finset.sum_neg_distrib]
  ring

private lemma finiteUcalLPCost_dotProduct {E Θ : Type*} (P : Finset E) (U : Finset Θ)
    (x : {p : E // p ∈ P} ⊕ ({u : Θ // u ∈ U} ⊕ Unit) → ℝ) :
    finiteUcalLPCost P U ⬝ᵥ x = -x (.inr (.inr ())) := by
  simp [dotProduct, finiteUcalLPCost, Fintype.sum_sum_type]

/-- **Section EC.7.4 Proposition 2 (`proposition:complexity_discreteUcal`)**: when `P` and `U`
are nonempty finite sets and `0 ≤ R p u` for all `p ∈ P` and `u ∈ U`, there exists an optimal
simplex weight `π*` for `rrpoDiscreteValue P (U : Set Θ) R` supported on at most `U.card + 1`
price vectors. -/
theorem exists_optimal_support_card_le_of_finiteUcal {E Θ : Type*}
    {P : Finset E} (hP : P.Nonempty) {U : Finset Θ} (hU : U.Nonempty)
    {R : E → Θ → ℝ} (hRnn : ∀ p ∈ P, ∀ u ∈ U, 0 ≤ R p u) :
    ∃ πStar : E → ℝ, P.IsSimplexWeightOn πStar ∧
      (P.filter (fun p ↦ 0 < πStar p)).card ≤ U.card + 1 ∧
      sInf ((fun u ↦ ∑ p ∈ P, R p u * πStar p) '' (U : Set Θ)) =
        rrpoDiscreteValue P (U : Set Θ) R := by
  classical
  let PSub := {p : E // p ∈ P}; let USub := {u : Θ // u ∈ U}
  let A := finiteUcalLPMatrix P U R; let b := finiteUcalLPRhs U; let c := finiteUcalLPCost P U
  let p₀ := hP.choose; have hp₀ : p₀ ∈ P := hP.choose_spec
  let x₀ : PSub ⊕ (USub ⊕ Unit) → ℝ := Sum.elim
    (fun p : PSub ↦ if p.1 = p₀ then 1 else 0) (Sum.elim (fun u : USub ↦ R p₀ u.1) (fun _ ↦ 0))
  have hx₀_feas : LinearProgramming.IsPrimalFeasible A b x₀ := by
    rw [LinearProgramming.isPrimalFeasible_iff]
    refine ⟨funext fun r ↦ ?_, fun j ↦ ?_⟩
    · cases r with
      | none =>
        rw [finiteUcalLPMatrix_mulVec_none]; dsimp only [b, finiteUcalLPRhs]
        rw [Finset.sum_eq_single (⟨p₀, hp₀⟩ : PSub)
          (fun p _ hp ↦ by simp [x₀, Subtype.ext_iff.not.mp hp])
          (fun habs ↦ False.elim (habs (Finset.mem_univ _)))]
        simp [x₀]
      | some u =>
        rw [finiteUcalLPMatrix_mulVec_some]; dsimp only [b, finiteUcalLPRhs]
        rw [Finset.sum_eq_single (⟨p₀, hp₀⟩ : PSub)
          (fun p _ hp ↦ by simp [x₀, Subtype.ext_iff.not.mp hp])
          (fun habs ↦ False.elim (habs (Finset.mem_univ _)))]
        simp [x₀]
    · rcases j with p | (u | _)
      · simp only [x₀, Sum.elim_inl]; split_ifs <;> norm_num
      · exact hRnn p₀ hp₀ u.1 u.2
      · exact le_rfl
  let u₀ := hU.choose; have hu₀ : u₀ ∈ U := hU.choose_spec
  let M : ℝ := P.sup' hP (fun p ↦ R p u₀)
  have hbdd : ∃ L : ℝ, ∀ x', LinearProgramming.IsPrimalFeasible A b x' → L ≤ c ⬝ᵥ x' :=
    ⟨-M, fun x' hx' ↦ by
      rw [finiteUcalLPCost_dotProduct]
      have hrow_none :=
        congrFun hx'.mulVec_eq none; rw [finiteUcalLPMatrix_mulVec_none] at hrow_none
      have hrow_u₀ := congrFun hx'.mulVec_eq (some ⟨u₀, hu₀⟩)
      rw [finiteUcalLPMatrix_mulVec_some] at hrow_u₀
      dsimp only [b, finiteUcalLPRhs] at hrow_none hrow_u₀
      have hs_nonneg : 0 ≤ x' (.inr (.inl ⟨u₀, hu₀⟩)) := hx'.nonneg (.inr (.inl ⟨u₀, hu₀⟩))
      have hsum_le : ∑ p : PSub, R p.1 u₀ * x' (.inl p) ≤ M := calc
        _ ≤ ∑ p : PSub, M * x' (.inl p) := Finset.sum_le_sum fun p _ ↦
          mul_le_mul_of_nonneg_right (Finset.le_sup' (fun q ↦ R q u₀) p.2) (hx'.nonneg (.inl p))
        _ = M * ∑ p : PSub, x' (.inl p) := (Finset.mul_sum Finset.univ _ M).symm
        _ = M := by rw [hrow_none, mul_one]
      linarith⟩
  obtain ⟨xStar, hxStar⟩ :=
    PaperLib.LinearProgramming.exists_isBasicOptimal_of_bddBelow hx₀_feas hbdd
  let πStar : E → ℝ := fun p ↦ if hp : p ∈ P then xStar (.inl ⟨p, hp⟩) else 0
  have hπStar_simplex : P.IsSimplexWeightOn πStar := by
    refine ⟨fun p _ ↦ ?_, ?_⟩
    · by_cases hp : p ∈ P
      · simpa [πStar, hp] using hxStar.isPrimalFeasible.nonneg (.inl ⟨p, hp⟩)
      · simp [πStar, hp]
    · have hrow_none := congrFun hxStar.isPrimalFeasible.mulVec_eq none
      rw [finiteUcalLPMatrix_mulVec_none] at hrow_none; dsimp only [b, finiteUcalLPRhs] at hrow_none
      rw [← Finset.sum_attach P πStar, ← Finset.univ_eq_attach]
      exact (Finset.sum_congr rfl fun p _ ↦ by simp [πStar, p.2]).trans hrow_none
  have hsupp_card : (P.filter (fun p ↦ 0 < πStar p)).card ≤ U.card + 1 := by
    let f : E → PSub ⊕ (USub ⊕ Unit) := fun p ↦ if hp : p ∈ P then .inl ⟨p, hp⟩ else .inr (.inr ())
    have hmaps : Set.MapsTo f (P.filter (fun p ↦ 0 < πStar p) : Set E)
        (PaperLib.LinearProgramming.posCoords xStar : Set (PSub ⊕ (USub ⊕ Unit))) := fun p hp ↦ by
      have hp' := Finset.mem_filter.mp (Finset.mem_coe.mp hp)
      have hpos : 0 < xStar (.inl ⟨p, hp'.1⟩) := by simpa [πStar, hp'.1] using hp'.2
      exact Finset.mem_coe.mpr (PaperLib.LinearProgramming.mem_posCoords_iff.mpr
        (by simpa [f, hp'.1] using hpos))
    have hinj : Set.InjOn f (P.filter (fun p ↦ 0 < πStar p) : Set E) := fun p hp q hq heq ↦ by
      have hpP := (Finset.mem_filter.mp (Finset.mem_coe.mp hp)).1
      have hqP := (Finset.mem_filter.mp (Finset.mem_coe.mp hq)).1
      simp only [f, dite_eq_left_of_eq_true (eq_true hpP),
        dite_eq_left_of_eq_true (eq_true hqP), Sum.inl.injEq] at heq
      exact congrArg Subtype.val heq
    have hle_m := hxStar.isBasicFeasible.card_posCoords_le
    rw [Fintype.card_option, Fintype.card_coe] at hle_m
    exact (Finset.card_le_card_of_injOn f hmaps hinj).trans hle_m
  let tStar := xStar (.inr (.inr ()))
  have hsInf_eq_inf' : ∀ π : E → ℝ,
      sInf ((fun u ↦ ∑ p ∈ P, R p u * π p) '' (U : Set Θ)) =
        U.inf' hU (fun u ↦ ∑ p ∈ P, R p u * π p) := fun π ↦ by
    obtain ⟨uMin, huMin_mem, huMin_eq⟩ := U.exists_mem_eq_inf' hU (fun u ↦ ∑ p ∈ P, R p u * π p)
    exact IsLeast.csInf_eq ⟨⟨uMin, huMin_mem, huMin_eq.symm⟩,
      fun _ ⟨u, hu, heq⟩ ↦ heq ▸ Finset.inf'_le _ hu⟩
  have htStar_le_eval : tStar ≤ sInf ((fun u ↦ ∑ p ∈ P, R p u * πStar p) '' (U : Set Θ)) := by
    rw [hsInf_eq_inf', Finset.le_inf'_iff]; intro u hu
    have hrow_u := congrFun hxStar.isPrimalFeasible.mulVec_eq (some ⟨u, hu⟩)
    rw [finiteUcalLPMatrix_mulVec_some] at hrow_u; dsimp only [b, finiteUcalLPRhs] at hrow_u
    have hs_nn : 0 ≤ xStar (.inr (.inl ⟨u, hu⟩)) := hxStar.isPrimalFeasible.nonneg _
    have hsum_eq : ∑ p : PSub, R p.1 u * xStar (.inl p) = ∑ p ∈ P, R p u * πStar p := by
      rw [← Finset.sum_attach P (fun p ↦ R p u * πStar p), ← Finset.univ_eq_attach]
      exact Finset.sum_congr rfl fun p _ ↦ by simp [πStar, p.2]
    linarith
  have heval_le_rrpo : sInf ((fun u ↦ ∑ p ∈ P, R p u * πStar p) '' (U : Set Θ)) ≤
      rrpoDiscreteValue P (U : Set Θ) R :=
    le_csSup (bddAbove_rrpoDiscreteValue P (U : Set Θ) R) ⟨πStar, hπStar_simplex, rfl⟩
  have hrrpo_le_tStar : rrpoDiscreteValue P (U : Set Θ) R ≤ tStar := by
    rw [rrpoDiscreteValue_def]
    refine csSup_le ⟨_, ⟨πStar, hπStar_simplex, rfl⟩⟩ ?_
    rintro _ ⟨π, hπ, rfl⟩; dsimp only; rw [hsInf_eq_inf']
    let tπ := U.inf' hU (fun u ↦ ∑ p ∈ P, R p u * π p)
    have htπ_nn : 0 ≤ tπ := (Finset.le_inf'_iff hU _).mpr fun u hu ↦
      Finset.sum_nonneg fun p hp ↦ mul_nonneg (hRnn p hp u hu) (hπ.1 p hp)
    let xπ : PSub ⊕ (USub ⊕ Unit) → ℝ := Sum.elim (fun p : PSub ↦ π p.1)
      (Sum.elim (fun u : USub ↦ (∑ p ∈ P, R p u.1 * π p) - tπ) (fun _ ↦ tπ))
    have hxπ_feas : LinearProgramming.IsPrimalFeasible A b xπ := by
      rw [LinearProgramming.isPrimalFeasible_iff]
      refine ⟨funext fun r ↦ ?_, fun j ↦ ?_⟩
      · cases r with
        | none =>
          rw [finiteUcalLPMatrix_mulVec_none]; dsimp only [b, finiteUcalLPRhs]
          simp only [xπ, Sum.elim_inl,
            Finset.univ_eq_attach]; exact (Finset.sum_attach P π).trans hπ.2
        | some u =>
          rw [finiteUcalLPMatrix_mulVec_some]; dsimp only [b, finiteUcalLPRhs]
          simp only [xπ, Sum.elim_inr, Sum.elim_inl, Finset.univ_eq_attach]
          rw [Finset.sum_attach P (fun p ↦ R p u.1 * π p)]; ring
      · rcases j with p | (u | _)
        · exact hπ.1 p.1 p.2
        · exact sub_nonneg.mpr (Finset.inf'_le _ u.2)
        · exact htπ_nn
    have hopt := hxStar.isPrimalOptimal.le_dotProduct hxπ_feas
    rw [finiteUcalLPCost_dotProduct, finiteUcalLPCost_dotProduct] at hopt
    simp only [xπ, Sum.elim_inr] at hopt
    exact neg_le_neg_iff.mp hopt
  exact ⟨πStar, hπStar_simplex, hsupp_card,
    le_antisymm heval_le_rrpo (hrrpo_le_tStar.trans htStar_le_eval)⟩

end Proposition2

/-! ### Non-degenerate two-product witnesses -/

section Witnesses

/-- Two-product linear demand parameters $\alpha_i(u) = 4 + 3 u_i$, $\beta_i(u) = 1 + 2 u_i$,
$\gamma_{i,j} = 0$ used in the complexity witnesses. -/
@[expose] def witnessParams (u : Fin 2 → ℝ) : DemandParams 2 where
  alpha := fun i ↦ 4 + 3 * u i
  beta := fun i ↦ 1 + 2 * u i
  gamma := fun _ _ ↦ 0

private lemma witnessRev_eq (p u : Fin 2 → ℝ) :
    linearRevenue (witnessParams u) p =
      p 0 * ((4 + 3 * u 0) - (1 + 2 * u 0) * p 0) +
        p 1 * ((4 + 3 * u 1) - (1 + 2 * u 1) * p 1) := by
  simp [linearRevenue_def, revenue_def, linearDemand_def, witnessParams, Fin.sum_univ_two]

private lemma witnessRev_eval_11 (u : Fin 2 → ℝ) :
    linearRevenue (witnessParams u) ![1, 1] = 6 + u 0 + u 1 := by
  rw [witnessRev_eq]; norm_num; ring

private lemma witnessRev_eval_12 (u : Fin 2 → ℝ) :
    linearRevenue (witnessParams u) ![1, 2] = 7 + u 0 - 2 * u 1 := by
  rw [witnessRev_eq]; norm_num; ring

private lemma witnessRev_eval_21 (u : Fin 2 → ℝ) :
    linearRevenue (witnessParams u) ![2, 1] = 7 - 2 * u 0 + u 1 := by
  rw [witnessRev_eq]; norm_num; ring

private lemma witnessRev_eval_22 (u : Fin 2 → ℝ) :
    linearRevenue (witnessParams u) ![2, 2] = 8 - 2 * u 0 - 2 * u 1 := by
  rw [witnessRev_eq]; norm_num; ring

private lemma witness_four_distinct :
    (![1, 1] : Fin 2 → ℝ) ≠ ![1, 2] ∧ (![1, 1] : Fin 2 → ℝ) ≠ ![2, 1] ∧
      (![1, 1] : Fin 2 → ℝ) ≠ ![2, 2] ∧ (![1, 2] : Fin 2 → ℝ) ≠ ![2, 1] ∧
      (![1, 2] : Fin 2 → ℝ) ≠ ![2, 2] ∧ (![2, 1] : Fin 2 → ℝ) ≠ ![2, 2] := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro h <;>
    [have := congrFun h 1; have := congrFun h 0; have := congrFun h 0;
     have := congrFun h 0; have := congrFun h 0; have := congrFun h 1] <;> norm_num at this

private lemma witness_price_set_eq :
    cartesianPriceSet (fun _ : Fin 2 ↦ ({1, 2} : Finset ℝ)) =
      {![1, 1], ![1, 2], ![2, 1], ![2, 2]} := by
  ext p; rw [mem_cartesianPriceSet_iff]; simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro h
    rcases h 0 with h0 | h0 <;> rcases h 1 with h1 | h1 <;>
      [left; (right; left); (right; right; left); (right; right; right)] <;>
      ext i <;> fin_cases i <;> assumption
  · rintro (rfl | rfl | rfl | rfl) i <;> fin_cases i <;> simp

private lemma witness_price_card :
    (cartesianPriceSet (fun _ : Fin 2 ↦ ({1, 2} : Finset ℝ))).card = 4 := by
  obtain ⟨h12, h13, h14, h23, h24, h34⟩ := witness_four_distinct
  rw [witness_price_set_eq, Finset.card_insert_of_notMem (by simp [h12, h13, h14]),
    Finset.card_insert_of_notMem (by simp [h23, h24]),
    Finset.card_insert_of_notMem (by simp [h34]), Finset.card_singleton]

private lemma witness_sum_eq (f : (Fin 2 → ℝ) → ℝ) :
    ∑ p ∈ cartesianPriceSet (fun _ : Fin 2 ↦ ({1, 2} : Finset ℝ)), f p =
      f ![1, 1] + f ![1, 2] + f ![2, 1] + f ![2, 2] := by
  obtain ⟨h12, h13, h14, h23, h24, h34⟩ := witness_four_distinct
  rw [witness_price_set_eq, Finset.sum_insert (by simp [h12, h13, h14]),
    Finset.sum_insert (by simp [h23, h24]),
    Finset.sum_insert (by simp [h34]), Finset.sum_singleton]
  ring

private lemma witness_drpo_eq_six (U : Set (Fin 2 → ℝ))
    (hU0 : (0 : Fin 2 → ℝ) ∈ U) (hU1 : (fun _ : Fin 2 ↦ (1 : ℝ)) ∈ U)
    (hUb : ∀ u ∈ U, 0 ≤ u 0 ∧ u 0 ≤ 1 ∧ 0 ≤ u 1 ∧ u 1 ≤ 1) :
    drpoParamValue (cartesianPriceSet (fun _ : Fin 2 ↦ ({1, 2} : Finset ℝ)) : Set (Fin 2 → ℝ))
      U (fun p u ↦ linearRevenue (witnessParams u) p) = 6 := by
  let P := cartesianPriceSet (fun _ : Fin 2 ↦ ({1, 2} : Finset ℝ))
  let R : (Fin 2 → ℝ) → (Fin 2 → ℝ) → ℝ := fun p u ↦ linearRevenue (witnessParams u) p
  have hP_ne : P.Nonempty := cartesianPriceSet_nonempty_iff.mpr fun _ ↦ ⟨1, by simp⟩
  have hP_eq : P = {![1, 1], ![1, 2], ![2, 1], ![2, 2]} := witness_price_set_eq
  rw [drpoParamValue_def]
  have hinf_11 : sInf ((fun u ↦ R ![1, 1] u) '' U) = 6 :=
    IsLeast.csInf_eq ⟨⟨0, hU0, by simp [R, witnessRev_eval_11]⟩, fun _ ⟨u, hu, heq⟩ ↦ by
      rcases hUb u hu with ⟨h00, _, h10, _⟩
      rw [← heq]; simp only [R, witnessRev_eval_11]; linarith⟩
  have hinf_le : ∀ p ∈ P, sInf ((fun u ↦ R p u) '' U) ≤ 6 := fun p hp ↦ by
    rw [hP_eq] at hp
    rcases by simpa using hp with rfl | rfl | rfl | rfl
    · exact hinf_11.le
    · have hbdd : BddBelow ((fun u ↦ R ![1, 2] u) '' U) := ⟨5, fun _ ⟨u, hu, heq⟩ ↦ by
        rcases hUb u hu with ⟨_, _, _, h11⟩; rw [← heq]; simp only [R, witnessRev_eval_12]
        linarith⟩
      exact (csInf_le hbdd ⟨fun _ ↦ 1, hU1, rfl⟩).trans (by norm_num [R, witnessRev_eval_12])
    · have hbdd : BddBelow ((fun u ↦ R ![2, 1] u) '' U) := ⟨5, fun _ ⟨u, hu, heq⟩ ↦ by
        rcases hUb u hu with ⟨_, h01, _, _⟩; rw [← heq]; simp only [R, witnessRev_eval_21]
        linarith⟩
      exact (csInf_le hbdd ⟨fun _ ↦ 1, hU1, rfl⟩).trans (by norm_num [R, witnessRev_eval_21])
    · have hbdd : BddBelow ((fun u ↦ R ![2, 2] u) '' U) := ⟨4, fun _ ⟨u, hu, heq⟩ ↦ by
        rcases hUb u hu with ⟨_, h01, _, h11⟩; rw [← heq]; simp only [R, witnessRev_eval_22]
        linarith⟩
      exact (csInf_le hbdd ⟨fun _ ↦ 1, hU1, rfl⟩).trans (by norm_num [R, witnessRev_eval_22])
  exact le_antisymm (csSup_le ((Finset.coe_nonempty.mpr hP_ne).image _)
    fun _ ⟨p, hp, heq⟩ ↦ heq ▸ hinf_le p hp)
    (le_csSup ⟨6, fun _ ⟨p, hp, heq⟩ ↦ heq ▸ hinf_le p hp⟩
      ⟨![1, 1], by rw [Finset.mem_coe, witness_price_set_eq]; simp, hinf_11⟩)

/-- **Non-degenerate two-product witness for Theorem 4 (`theorem:complexity_convexUcal`)**:
on `P = {1, 2} × {1, 2}` (`P.card = 4 > 3`) and `U = [0, 1]² ⊆ ℝ²` (`M = 2`), two-product linear
demand has strictly positive demands (`≥ 1`), strict randomization gain
$Z^*_{\mathrm{DR}} = 6 < 20 / 3 = Z^*_{\mathrm{RR}}$, and an optimal simplex distribution
supported on `3 ≤ M + 1` price vectors. -/
theorem complexity_convexUcal_two_product_witness :
    let P := cartesianPriceSet (fun _ : Fin 2 ↦ ({1, 2} : Finset ℝ))
    let U : Set (Fin 2 → ℝ) := Set.Icc (0 : Fin 2 → ℝ) (fun _ ↦ 1)
    let R : (Fin 2 → ℝ) → (Fin 2 → ℝ) → ℝ := fun p u ↦ linearRevenue (witnessParams u) p
    P.card = 4 ∧ 3 < P.card ∧
      (∀ p ∈ P, ∀ u ∈ U, ∀ i : Fin 2, 1 ≤ linearDemand (witnessParams u) p i) ∧
      drpoParamValue (P : Set (Fin 2 → ℝ)) U R = 6 ∧ rrpoDiscreteValue P U R = 20 / 3 ∧
      ∃ πStar : (Fin 2 → ℝ) → ℝ, P.IsSimplexWeightOn πStar ∧
        (P.filter (fun p ↦ 0 < πStar p)).card = 3 ∧
        (P.filter (fun p ↦ 0 < πStar p)).card ≤ 2 + 1 ∧
        sInf ((fun u ↦ ∑ p ∈ P, R p u * πStar p) '' U) = rrpoDiscreteValue P U R := by
  intro P U R
  have hP_eq : P = {![1, 1], ![1, 2], ![2, 1], ![2, 2]} := witness_price_set_eq
  have hdem : ∀ p ∈ P, ∀ u ∈ U, ∀ i : Fin 2, 1 ≤ linearDemand (witnessParams u) p i := by
    intro p hp u hu i
    have hp' : p i = 1 ∨ p i = 2 := by simpa using mem_cartesianPriceSet_iff.mp hp i
    have hu0 : (0 : ℝ) ≤ u i := hu.1 i
    have hu1 : u i ≤ 1 := hu.2 i
    simp only [linearDemand_def, witnessParams, zero_mul, Finset.sum_const_zero, add_zero]
    rcases hp' with h1 | h2 <;> [rw [h1]; rw [h2]] <;> linarith
  have hu00 : (0 : Fin 2 → ℝ) ∈ U := ⟨le_rfl, fun _ ↦ zero_le_one⟩
  have hu11 : (fun _ : Fin 2 ↦ (1 : ℝ)) ∈ U := ⟨fun _ ↦ zero_le_one, fun _ ↦ le_rfl⟩
  have huThird : (fun _ : Fin 2 ↦ (1 / 3 : ℝ)) ∈ U := ⟨fun _ ↦ by norm_num, fun _ ↦ by norm_num⟩
  have hdrpo : drpoParamValue (P : Set (Fin 2 → ℝ)) U R = 6 :=
    witness_drpo_eq_six U hu00 hu11 fun u hu ↦ ⟨hu.1 0, hu.2 0, hu.1 1, hu.2 1⟩
  let πStar : (Fin 2 → ℝ) → ℝ := fun p ↦
    if p = ![1, 1] ∨ p = ![1, 2] ∨ p = ![2, 1] then 1 / 3 else 0
  obtain ⟨h12, h13, h14, h23, h24, h34⟩ := witness_four_distinct
  have hπStar_simplex : P.IsSimplexWeightOn πStar :=
    ⟨fun p _ ↦ by dsimp only [πStar]; split_ifs <;> norm_num,
      by rw [witness_sum_eq πStar]; simp [πStar, h14.symm, h24.symm, h34.symm]; norm_num⟩
  have hπStar_eval : ∀ u, ∑ p ∈ P, R p u * πStar p = 20 / 3 := fun u ↦ by
    rw [witness_sum_eq (fun p ↦ R p u * πStar p)]
    simp only [πStar, h14.symm, h24.symm, h34.symm, R, witnessRev_eval_11, witnessRev_eval_12,
      witnessRev_eval_21, witnessRev_eval_22, true_or, or_true, ↓reduceIte, false_or, mul_zero,
      add_zero]
    ring
  have hsInf_πStar : sInf ((fun u ↦ ∑ p ∈ P, R p u * πStar p) '' U) = 20 / 3 := by
    have himg : (fun u ↦ ∑ p ∈ P, R p u * πStar p) '' U = {20 / 3} := by
      ext y; simp only [Set.mem_image, hπStar_eval, Set.mem_singleton_iff]
      exact ⟨fun ⟨_, _, h⟩ ↦ h.symm, fun h ↦ ⟨0, hu00, h.symm⟩⟩
    rw [himg, csInf_singleton]
  have hrrpo : rrpoDiscreteValue P U R = 20 / 3 := by
    refine le_antisymm ?_
      (hsInf_πStar ▸ le_csSup (bddAbove_rrpoDiscreteValue P U R) ⟨πStar, hπStar_simplex, rfl⟩)
    rw [rrpoDiscreteValue_def]
    refine csSup_le ⟨_, ⟨πStar, hπStar_simplex, rfl⟩⟩ fun _ ⟨π, hπ, heq⟩ ↦ ?_
    rw [← heq]
    have hbdd : BddBelow ((fun u ↦ ∑ p ∈ P, R p u * π p) '' U) := ⟨-10, fun _ ⟨u, hu, heq'⟩ ↦ by
      have hle_p : ∀ p ∈ P, -(10 : ℝ) ≤ R p u := fun p hp ↦ by
        have h00 : (0 : ℝ) ≤ u 0 := hu.1 0; have h01 : u 0 ≤ 1 := hu.2 0
        have h10 : (0 : ℝ) ≤ u 1 := hu.1 1; have h11 : u 1 ≤ 1 := hu.2 1
        rw [hP_eq] at hp
        rcases by simpa using hp with rfl | rfl | rfl | rfl <;>
          [simp only [R, witnessRev_eval_11]; simp only [R, witnessRev_eval_12];
           simp only [R, witnessRev_eval_21]; simp only [R, witnessRev_eval_22]] <;> linarith
      rw [← heq']
      exact (by rw [← Finset.mul_sum, hπ.2, mul_one] : -(10 : ℝ) =
        ∑ p ∈ P, -(10 : ℝ) * π p).trans_le
        (Finset.sum_le_sum fun p hp ↦ mul_le_mul_of_nonneg_right (hle_p p hp) (hπ.1 p hp))⟩
    have hthird : ∀ p ∈ P, R p (fun _ ↦ 1 / 3) = 20 / 3 := fun p hp ↦ by
      rw [hP_eq] at hp
      rcases by simpa using hp with rfl | rfl | rfl | rfl <;>
        simp [R, witnessRev_eval_11, witnessRev_eval_12, witnessRev_eval_21,
          witnessRev_eval_22] <;> ring
    exact (csInf_le hbdd ⟨fun _ ↦ 1 / 3, huThird, rfl⟩).trans_eq
      ((Finset.sum_congr rfl fun p hp ↦ by rw [hthird p hp]).trans (by rw [← Finset.mul_sum, hπ.2,
        mul_one]))
  have hfilt : P.filter (fun p ↦ 0 < πStar p) = {![1, 1], ![1, 2], ![2, 1]} := by
    ext p; rw [Finset.mem_filter, hP_eq]; simp only [Finset.mem_insert, Finset.mem_singleton, πStar]
    constructor
    · rintro ⟨(rfl | rfl | rfl | rfl), hpos⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
      · simp [h14.symm, h24.symm, h34.symm] at hpos
    · rintro (rfl | rfl | rfl) <;> [exact ⟨Or.inl rfl, by norm_num⟩;
        exact ⟨Or.inr (Or.inl rfl), by norm_num⟩; exact ⟨Or.inr (Or.inr (Or.inl rfl)), by norm_num⟩]
  have hcard_filt : (P.filter (fun p ↦ 0 < πStar p)).card = 3 := by
    rw [hfilt, Finset.card_insert_of_notMem (by simp [h12, h13]),
      Finset.card_insert_of_notMem (by simp [h23]), Finset.card_singleton]
  exact ⟨witness_price_card, by rw [witness_price_card]; norm_num, hdem, hdrpo, hrrpo, πStar,
    hπStar_simplex, hcard_filt, by omega, hsInf_πStar.trans hrrpo.symm⟩

/-- **Non-degenerate two-product witness for Proposition 2**
(`proposition:complexity_discreteUcal`): on `P = {1, 2} × {1, 2}` (`P.card = 4`) and finite
uncertainty set `U = {0, 1}` (`U.card = 2`, so `U.card + 1 = 3 < P.card`), every revenue value is
strictly positive (`≥ 4`), randomization strictly improves the optimal value
($Z^*_{\mathrm{DR}} = 6 < 20 / 3 = Z^*_{\mathrm{RR}}$), and an optimal simplex distribution is
supported on `2 ≤ U.card + 1` price vectors. -/
theorem complexity_discreteUcal_two_product_witness :
    let P := cartesianPriceSet (fun _ : Fin 2 ↦ ({1, 2} : Finset ℝ))
    let U : Finset (Fin 2 → ℝ) := {0, fun _ ↦ 1}
    let R : (Fin 2 → ℝ) → (Fin 2 → ℝ) → ℝ := fun p u ↦ linearRevenue (witnessParams u) p
    P.card = 4 ∧ U.card = 2 ∧ U.card + 1 < P.card ∧ (∀ p ∈ P, ∀ u ∈ U, 4 ≤ R p u) ∧
      drpoParamValue (P : Set (Fin 2 → ℝ)) (U : Set (Fin 2 → ℝ)) R = 6 ∧
      rrpoDiscreteValue P (U : Set (Fin 2 → ℝ)) R = 20 / 3 ∧
      ∃ πStar : (Fin 2 → ℝ) → ℝ, P.IsSimplexWeightOn πStar ∧
        (P.filter (fun p ↦ 0 < πStar p)).card = 2 ∧
        (P.filter (fun p ↦ 0 < πStar p)).card ≤ U.card + 1 ∧
        sInf ((fun u ↦ ∑ p ∈ P, R p u * πStar p) '' (U : Set (Fin 2 → ℝ))) =
          rrpoDiscreteValue P (U : Set (Fin 2 → ℝ)) R := by
  intro P U R
  have hP_eq : P = {![1, 1], ![1, 2], ![2, 1], ![2, 2]} := witness_price_set_eq
  have hu_ne : (0 : Fin 2 → ℝ) ≠ (fun _ : Fin 2 ↦ 1) :=
    fun h ↦ by have := congrFun h 0; norm_num at this
  have hU_card : U.card = 2 := by
    rw [Finset.card_insert_of_notMem (by simp [hu_ne]), Finset.card_singleton]
  have hR_ge : ∀ p ∈ P, ∀ u ∈ U, 4 ≤ R p u := fun p hp u hu ↦ by
    rw [hP_eq] at hp
    rcases by simpa [U] using hu with rfl | rfl <;>
      rcases by simpa using hp with rfl | rfl | rfl | rfl <;>
      norm_num [R, witnessRev_eval_11, witnessRev_eval_12, witnessRev_eval_21, witnessRev_eval_22]
  have h0_mem : (0 : Fin 2 → ℝ) ∈ (U : Set (Fin 2 → ℝ)) := by simp [U]
  have h1_mem : (fun _ : Fin 2 ↦ (1 : ℝ)) ∈ (U : Set (Fin 2 → ℝ)) := by simp [U]
  have hdrpo : drpoParamValue (P : Set (Fin 2 → ℝ)) (U : Set (Fin 2 → ℝ)) R = 6 :=
    witness_drpo_eq_six (U : Set (Fin 2 → ℝ)) h0_mem h1_mem fun u hu ↦ by
      rcases by simpa [U] using hu with rfl | rfl <;> norm_num
  let πStar : (Fin 2 → ℝ) → ℝ := fun p ↦
    if p = ![1, 1] then 2 / 3 else if p = ![2, 2] then 1 / 3 else 0
  obtain ⟨h12, h13, h14, h23, h24, h34⟩ := witness_four_distinct
  have hπStar_simplex : P.IsSimplexWeightOn πStar :=
    ⟨fun p _ ↦ by dsimp only [πStar]; split_ifs <;> norm_num,
      by rw [witness_sum_eq πStar]; simp [πStar, h12.symm, h13.symm, h14.symm]; norm_num⟩
  have hπStar_0 : ∑ p ∈ P, R p 0 * πStar p = 20 / 3 := by
    rw [witness_sum_eq (fun p ↦ R p 0 * πStar p)]
    simp only [πStar, h12.symm, h13.symm, h14.symm, ↓reduceIte, R]
    rw [witnessRev_eval_11, witnessRev_eval_22]; norm_num
  have hπStar_1 : ∑ p ∈ P, R p (fun _ ↦ 1) * πStar p = 20 / 3 := by
    rw [witness_sum_eq (fun p ↦ R p (fun _ ↦ 1) * πStar p)]
    simp only [πStar, h12.symm, h13.symm, h14.symm, ↓reduceIte, R]
    rw [witnessRev_eval_11, witnessRev_eval_22]; norm_num
  have hsInf_πStar : sInf ((fun u ↦ ∑ p ∈ P, R p u * πStar p) '' (U : Set (Fin 2 → ℝ))) =
      20 / 3 := by
    have himg : (fun u ↦ ∑ p ∈ P, R p u * πStar p) '' (U : Set (Fin 2 → ℝ)) = {20 / 3} := by
      ext y; simp only [Set.mem_image, Set.mem_singleton_iff]
      exact ⟨fun ⟨u, hu, heq⟩ ↦ by
        rcases by simpa [U] using hu with rfl | rfl <;>
          [exact heq.symm.trans hπStar_0; exact heq.symm.trans hπStar_1],
        fun h ↦ ⟨0, h0_mem, h.symm ▸ hπStar_0⟩⟩
    rw [himg, csInf_singleton]
  have hrrpo : rrpoDiscreteValue P (U : Set (Fin 2 → ℝ)) R = 20 / 3 := by
    refine le_antisymm ?_
      (hsInf_πStar ▸ le_csSup (bddAbove_rrpoDiscreteValue P (U : Set (Fin 2 → ℝ)) R)
        ⟨πStar, hπStar_simplex, rfl⟩)
    rw [rrpoDiscreteValue_def]
    refine csSup_le ⟨_, ⟨πStar, hπStar_simplex, rfl⟩⟩ fun _ ⟨π, hπ, heq⟩ ↦ ?_
    rw [← heq]
    have hbdd : BddBelow ((fun u ↦ ∑ p ∈ P, R p u * π p) '' (U : Set (Fin 2 → ℝ))) :=
      ⟨0, fun _ ⟨u, hu, heq'⟩ ↦ heq' ▸ Finset.sum_nonneg fun p hp ↦
        mul_nonneg (by linarith [hR_ge p hp u hu]) (hπ.1 p hp)⟩
    have hle_0 := csInf_le hbdd ⟨0, h0_mem, rfl⟩
    have hle_1 := csInf_le hbdd ⟨fun _ ↦ 1, h1_mem, rfl⟩
    have hlin : ∀ p ∈ P, (2 / 3 : ℝ) * R p 0 + (1 / 3 : ℝ) * R p (fun _ ↦ 1) = 20 / 3 :=
      fun p hp ↦ by
        rw [hP_eq] at hp
        rcases by simpa using hp with rfl | rfl | rfl | rfl <;>
          norm_num [R, witnessRev_eval_11, witnessRev_eval_12, witnessRev_eval_21,
            witnessRev_eval_22]
    have hcomb : (2 / 3 : ℝ) * ∑ p ∈ P, R p 0 * π p +
        (1 / 3 : ℝ) * ∑ p ∈ P, R p (fun _ ↦ 1) * π p = 20 / 3 :=
      calc _ = ∑ p ∈ P, ((2 / 3 : ℝ) * R p 0 + (1 / 3 : ℝ) * R p (fun _ ↦ 1)) * π p := by
              simp only [Finset.mul_sum]; rw [← Finset.sum_add_distrib]
              exact Finset.sum_congr rfl fun p _ ↦ by ring
        _ = ∑ p ∈ P, (20 / 3 : ℝ) * π p := Finset.sum_congr rfl fun p hp ↦ by rw [hlin p hp]
        _ = 20 / 3 := by rw [← Finset.mul_sum, hπ.2, mul_one]
    linarith
  have hfilt : P.filter (fun p ↦ 0 < πStar p) = {![1, 1], ![2, 2]} := by
    ext p; rw [Finset.mem_filter, hP_eq]; simp only [Finset.mem_insert, Finset.mem_singleton, πStar]
    constructor
    · rintro ⟨(rfl | rfl | rfl | rfl), hpos⟩
      · exact Or.inl rfl
      · simp [h12.symm, h24] at hpos
      · simp [h13.symm, h34] at hpos
      · exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact ⟨Or.inl rfl, by norm_num⟩
      · exact ⟨Or.inr (Or.inr (Or.inr rfl)), by simp [h14.symm]⟩
  have hcard_filt : (P.filter (fun p ↦ 0 < πStar p)).card = 2 := by
    rw [hfilt, Finset.card_insert_of_notMem (by simp [h14]), Finset.card_singleton]
  exact ⟨witness_price_card, hU_card, by rw [witness_price_card, hU_card]; norm_num, hR_ge,
    hdrpo, hrrpo, πStar, hπStar_simplex, hcard_filt, by omega, hsInf_πStar.trans hrrpo.symm⟩

end Witnesses

end Papers.arxiv_2306_09659
