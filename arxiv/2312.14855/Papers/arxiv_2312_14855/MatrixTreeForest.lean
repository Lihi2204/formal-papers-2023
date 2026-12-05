module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin Doyon, Friedrich Hübner, Takato
   Yoshimura, "Generalised $T\bar{T}$-deformations of classical free particles",
   arXiv:2312.14855 (v1), https://arxiv.org/abs/2312.14855. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.LabeledTree.RootedForest
public import PaperLib.Combinatorics.MatrixTree.ConeGraph
public import PaperLib.Combinatorics.MatrixTree.Laplacian
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Finsupp.Defs
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2312_14855.CanonTreeSym
public import Papers.arxiv_2312_14855.DirectedMatrixTree

import PaperLib.Combinatorics.LabeledTree.RootedAut
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Symmetric Matrix-Tree Forest Expansion and Root-Integral Factorization

This module formalizes the symmetric matrix-tree forest expansion
(`\eqref{Gamma}`–`\eqref{eq:laplace}`), rooted and total canonical-tree phase-space integrals,
root-integral factorization (`\eqref{Vmintegral}`), and the child-subtree recursion
(`treeRootedValue_node`) for Doyon–Hübner–Yoshimura (`arXiv:2312.14855v1`), re-exporting
`DirectedMatrixTree` and `CanonTreeSym`, under standard Lean axioms. Multi-particle forest
factorization, exponential resummation, and the Schwinger–Dyson equation build on this module in
`ForestResummation`.

## Main declarations

- `RootedForest`, `rootedForestWeightSum`, `det_one_add_outLapMatrix_eq_rootedForestWeightSum`
- `PhasePt`, `invTwoPi`, `graphWeight`, `measurable_graphWeight`, `lintegral_graphWeight_congr`
- `extendAt`, `treeRootedIntegral`, `treeRootedValue`, `treeTotalValue`
- `treeTotalValue_eq_integral_treeRootedValue` (`\eqref{Vmintegral}`)
- `lintegral_pi_prod_finset`, `treeRootedValue_node`

## Source correspondence

- `main.tex`, lines 1195–1249 and Appendix A lines 1527–1596.

## Formalization notes

None.
-/

public section

open scoped BigOperators Matrix ENNReal Nat
open SimpleGraph MeasureTheory

namespace Papers.arxiv_2312_14855

/-! ### 3. Symmetric Matrix-Tree and Rooted Forest Weight Sum -/

section SymmetricMatrixTree

/-- Type of rooted spanning forests `(F, roots)` on vertex type `V`. -/
abbrev RootedForest (V : Type*) : Type _ :=
  {p : SimpleGraph V × Set V // p.1.IsRootedForest p.2}

/-- Scoped `Fintype` instance for `RootedForest V` when `[Fintype V]`. -/
noncomputable scoped instance instFintypeRootedForest (V : Type*) [Fintype V] :
    Fintype (RootedForest V) := by
  classical
  have _ : Finite {T : SimpleGraph (Option V) // T.IsTree} :=
    Finite.of_injective (fun T : {T : SimpleGraph (Option V) // T.IsTree} ↦ T.1.edgeSet)
      (fun _ _ h ↦ Subtype.ext (edgeSet_injective h))
  have _ : Finite (RootedForest V) := Finite.of_equiv _ rootedForestEquivTreeOption.symm
  exact Fintype.ofFinite _

private lemma coneGraph_top_eq_top (V : Type*) :
    coneGraph (⊤ : SimpleGraph V) = (⊤ : SimpleGraph (Option V)) := by
  ext (_ | a) (_ | b) <;> simp

private lemma outLapMatrix_eq_weightedLapMatrix_top {V R : Type*} [Fintype V] [DecidableEq V]
    [CommRing R] {K : V → V → R} (hK : ∀ i j, K i j = K j i) :
    outLapMatrix (Matrix.of K) = weightedLapMatrix (⊤ : SimpleGraph V) K := by
  let _ : DecidableRel (⊤ : SimpleGraph V).Adj := Classical.decRel _
  ext i j
  by_cases hij : i = j
  · subst hij
    rw [outLapMatrix_apply_same, weightedLapMatrix_apply_same,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    simp only [top_adj, ne_eq, not_true_eq_false, ↓reduceIte, zero_add]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hki : k ≠ i := (Finset.mem_erase.mp hk).1
    simp [hki, hK]
  · rw [outLapMatrix_apply_ne _ hij, weightedLapMatrix_apply_of_adj _ _ hij]
    simp

/-- Weighted rooted forest sum `∑ F : RootedForest V, ∏ e ∈ E(F), K(e)` for symmetric `K`. -/
@[expose] noncomputable def rootedForestWeightSum {V R : Type*} [Fintype V] [CommRing R]
    (K : V → V → R) (hK : ∀ i j, K i j = K j i) : R :=
  ∑ F : RootedForest V, ∏ e ∈ F.1.1.edgeFinsetClassical, Sym2.lift ⟨K, hK⟩ e

/-- Definitional expansion of `rootedForestWeightSum`. -/
theorem rootedForestWeightSum_def {V R : Type*} [Fintype V] [CommRing R]
    (K : V → V → R) (hK : ∀ i j, K i j = K j i) :
    rootedForestWeightSum K hK =
      ∑ F : RootedForest V, ∏ e ∈ F.1.1.edgeFinsetClassical, Sym2.lift ⟨K, hK⟩ e :=
  rfl

/-- **Symmetric Matrix-Tree Rooted-Forest Expansion**: for symmetric `K : V → V → R`,
`(1 + outLapMatrix (Matrix.of K)).det = rootedForestWeightSum K hK`. -/
theorem det_one_add_outLapMatrix_eq_rootedForestWeightSum {V R : Type*} [Fintype V] [DecidableEq V]
    [CommRing R] (K : V → V → R) (hK : ∀ i j, K i j = K j i) :
    (1 + outLapMatrix (Matrix.of K)).det = rootedForestWeightSum K hK := by
  classical
  have hmat : 1 + outLapMatrix (Matrix.of K) =
      groundedLapMatrix (⊤ : SimpleGraph V) K (fun _ ↦ 1) := by
    rw [groundedLapMatrix_def, outLapMatrix_eq_weightedLapMatrix_top hK, Matrix.diagonal_one,
      add_comm]
  rw [hmat, det_groundedLapMatrix_eq_sum_spanningTree (⊤ : SimpleGraph V) hK (fun _ ↦ 1),
    rootedForestWeightSum_def]
  let eTree : (coneGraph (⊤ : SimpleGraph V)).SpanningTree ≃
      {T : SimpleGraph (Option V) // T.IsTree} :=
    { toFun := fun T ↦ ⟨T.toSimpleGraph, T.isTree⟩
      invFun := fun T ↦ ⟨T.1, coneGraph_top_eq_top V ▸ le_top, T.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let eTot := eTree.trans rootedForestEquivTreeOption.symm
  refine Finset.sum_bij (fun T _ ↦ eTot T) (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ _ _ h ↦ eTot.injective h)
    (fun F _ ↦ ⟨eTot.symm F, Finset.mem_univ _, eTot.apply_symm_apply F⟩)
    (fun T _ ↦ ?_)
  simp only [Finset.prod_const_one, mul_one]
  have hG : (eTot T).1.1 = coneForest T := by ext a b; rfl
  rw [hG]
  refine Finset.prod_congr rfl fun e _ ↦ ?_
  induction e using Sym2.ind with
  | _ a b => simp [sym2Weight_mk_of_symm hK]

end SymmetricMatrixTree

/-! ### 4. Phase-Space Forest Factorization, Schwinger–Dyson Equation, and Resummation -/

section ForestFactorization

/-- Single-particle phase space `(x, θ) ∈ ℝ × ℝ`. -/
abbrev PhasePt : Type := ℝ × ℝ

/-- Phase-space normalization factor `(2π)⁻¹` in `ℝ≥0∞`. -/
@[expose] noncomputable def invTwoPi : ℝ≥0∞ := ENNReal.ofReal (1 / (2 * Real.pi))

theorem invTwoPi_def : invTwoPi = ENNReal.ofReal (1 / (2 * Real.pi)) := rfl

theorem invTwoPi_pos : 0 < invTwoPi :=
  ENNReal.ofReal_pos.mpr (one_div_pos.mpr (mul_pos two_pos Real.pi_pos))

theorem invTwoPi_ne_top : invTwoPi ≠ ⊤ := ENNReal.ofReal_ne_top

theorem invTwoPi_ne_one : invTwoPi ≠ 1 := by
  intro h
  have hpi : 1 / (2 * Real.pi) = 1 := by
    have := congrArg ENNReal.toReal h
    rw [invTwoPi_def, ENNReal.toReal_ofReal (le_of_lt (one_div_pos.mpr (mul_pos two_pos
      Real.pi_pos))), ENNReal.toReal_one] at this
    exact this
  have hpi2 : 2 * Real.pi = 1 := by simpa using congrArg Inv.inv hpi
  have : 2 ≤ Real.pi := Real.two_le_pi
  linarith

/-- Edge-and-vertex integrand `∏ v, w(p v) * ∏ e ∈ E(G), κ(p u, p v)` of a finite graph `G`. -/
@[expose] noncomputable def graphWeight (w : PhasePt → ℝ≥0∞) (κ : PhasePt → PhasePt → ℝ≥0∞)
    (hκ : ∀ p q, κ p q = κ q p) {V : Type*} [Fintype V] (G : SimpleGraph V)
    (p : V → PhasePt) : ℝ≥0∞ :=
  (∏ v : V, w (p v)) *
    ∏ e ∈ G.edgeFinsetClassical, Sym2.lift ⟨fun u v ↦ κ (p u) (p v), fun u v ↦ hκ (p u) (p v)⟩ e

theorem graphWeight_def (w : PhasePt → ℝ≥0∞) (κ : PhasePt → PhasePt → ℝ≥0∞)
    (hκ : ∀ p q, κ p q = κ q p) {V : Type*} [Fintype V] (G : SimpleGraph V)
    (p : V → PhasePt) :
    graphWeight w κ hκ G p = (∏ v : V, w (p v)) *
      ∏ e ∈ G.edgeFinsetClassical,
        Sym2.lift ⟨fun u v ↦ κ (p u) (p v), fun u v ↦ hκ (p u) (p v)⟩ e :=
  rfl

private lemma measurable_sym2Weight {V : Type*} (κ : PhasePt → PhasePt → ℝ≥0∞)
    (hκ : ∀ p q, κ p q = κ q p) (hκ_meas : Measurable (Function.uncurry κ)) (e : Sym2 V) :
    Measurable fun p : V → PhasePt ↦
      Sym2.lift ⟨fun u v ↦ κ (p u) (p v), fun u v ↦ hκ (p u) (p v)⟩ e := by
  induction e using Sym2.ind with
  | _ u v =>
    change Measurable fun p : V → PhasePt ↦ (Function.uncurry κ) (p u, p v)
    exact hκ_meas.comp ((measurable_pi_apply u).prodMk (measurable_pi_apply v))

theorem measurable_graphWeight {w : PhasePt → ℝ≥0∞} {κ : PhasePt → PhasePt → ℝ≥0∞}
    (hκ : ∀ p q, κ p q = κ q p) (hw : Measurable w) (hκ_meas : Measurable (Function.uncurry κ))
    {V : Type*} [Fintype V] (G : SimpleGraph V) :
    Measurable (graphWeight w κ hκ G) := by
  unfold graphWeight
  refine (Finset.measurable_prod _ fun v _ ↦ hw.comp (measurable_pi_apply v)).mul ?_
  exact Finset.measurable_prod _ fun e _ ↦ measurable_sym2Weight κ hκ hκ_meas e

theorem lintegral_graphWeight_congr (w : PhasePt → ℝ≥0∞) (κ : PhasePt → PhasePt → ℝ≥0∞)
    (hκ : ∀ p q, κ p q = κ q p) {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} (eIso : G₁ ≃g G₂) :
    (∫⁻ p : V₂ → PhasePt, graphWeight w κ hκ G₂ p) =
      ∫⁻ q : V₁ → PhasePt, graphWeight w κ hκ G₁ q := by
  classical
  let ePi := MeasurableEquiv.piCongrLeft (fun _ ↦ PhasePt) eIso.toEquiv
  have hmp : MeasurePreserving ePi volume volume :=
    volume_measurePreserving_piCongrLeft (fun _ ↦ PhasePt) eIso.toEquiv
  rw [← hmp.lintegral_comp_emb ePi.measurableEmbedding]
  refine lintegral_congr fun q ↦ ?_
  simp only [graphWeight]
  congr 1
  · exact Fintype.prod_equiv eIso.symm _ _ fun v ↦ by
      have hv : v = eIso.toEquiv (eIso.toEquiv.symm v) := (eIso.toEquiv.apply_symm_apply v).symm
      conv_lhs => rw [hv]
      change w (ePi q (eIso.toEquiv (eIso.toEquiv.symm v))) = w (q (eIso.toEquiv.symm v))
      rw [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_apply]
  · refine Finset.prod_bij (fun e _ ↦ Sym2.map eIso.symm e)
      (fun e he ↦ ?_) (fun e₁ _ e₂ _ h ↦ ?_)
      (fun e he ↦ ⟨Sym2.map eIso e, ?_, ?_⟩)
      (fun e _ ↦ ?_)
    · induction e using Sym2.ind with
      | _ a b => rw [mem_edgeFinsetClassical] at he ⊢; exact eIso.symm.map_rel_iff.mpr he
    · induction e₁ using Sym2.ind with | _ a₁ b₁ =>
      induction e₂ using Sym2.ind with | _ a₂ b₂ =>
      simp only [Sym2.map_mk, Sym2.eq_iff] at h ⊢
      rcases h with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · exact Or.inl ⟨eIso.symm.injective ha, eIso.symm.injective hb⟩
      · exact Or.inr ⟨eIso.symm.injective ha, eIso.symm.injective hb⟩
    · induction e using Sym2.ind with
      | _ a b => rw [mem_edgeFinsetClassical] at he ⊢; exact eIso.map_rel_iff.mpr he
    · induction e using Sym2.ind with
      | _ a b => simp only [Sym2.map_mk, Sym2.eq_iff]; exact Or.inl ⟨by simp, by simp⟩
    · induction e using Sym2.ind with
      | _ a b =>
        change Sym2.lift _ s(a, b) = Sym2.lift _ (Sym2.map eIso.symm s(a, b))
        simp only [Sym2.map_mk, Sym2.lift_mk]
        have ha : a = eIso.toEquiv (eIso.toEquiv.symm a) := (eIso.toEquiv.apply_symm_apply a).symm
        have hb : b = eIso.toEquiv (eIso.toEquiv.symm b) := (eIso.toEquiv.apply_symm_apply b).symm
        conv_lhs => rw [ha, hb]
        change κ (ePi q (eIso.toEquiv (eIso.toEquiv.symm a)))
          (ePi q (eIso.toEquiv (eIso.toEquiv.symm b))) =
          κ (q (eIso.toEquiv.symm a)) (q (eIso.toEquiv.symm b))
        rw [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_apply,
          Equiv.piCongrLeft_apply_apply]

/-- Extending a configuration `p : {v // v ≠ r} → PhasePt` to `V → PhasePt` by assigning `p₀` to
the root `r`. -/
@[expose] def extendAt {V : Type*} [DecidableEq V] (r : V) (p₀ : PhasePt)
    (p : {v : V // v ≠ r} → PhasePt) : V → PhasePt :=
  fun v ↦ if hv : v = r then p₀ else p ⟨v, hv⟩

/-- Un-symmetrized rooted phase-space integral `∫ d^{|V|-1}(x, θ)` of a graph `(G, r)` with root
fixed at `p₀` (omitting `w(p₀)` and `(2π)^{|V|-1}`). -/
@[expose] noncomputable def treeRootedIntegral (w : PhasePt → ℝ≥0∞)
    (κ : PhasePt → PhasePt → ℝ≥0∞) (hκ : ∀ p q, κ p q = κ q p)
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (r : V) (p₀ : PhasePt) : ℝ≥0∞ :=
  ∫⁻ p : {v : V // v ≠ r} → PhasePt,
    (∏ v : {v : V // v ≠ r}, w (p v)) *
      ∏ e ∈ G.edgeFinsetClassical,
        Sym2.lift ⟨fun u v ↦ κ (extendAt r p₀ p u) (extendAt r p₀ p v),
          fun _ _ ↦ hκ _ _⟩ e

/-- Rooted tree value `V_τ(p₀)` from `\eqref{eq:Vmx1t1}` for a canonical rooted tree `τ`. -/
noncomputable def treeRootedValue (w : PhasePt → ℝ≥0∞)
    (κ : PhasePt → PhasePt → ℝ≥0∞) (hκ : ∀ p q, κ p q = κ q p)
    (τ : CanonTree) (p₀ : PhasePt) : ℝ≥0∞ :=
  ((symFactor τ : ℝ≥0∞)⁻¹) * invTwoPi ^ (τ.size - 1) *
    treeRootedIntegral w κ hκ (repTree τ) ⟨0, τ.size_pos⟩ p₀

/-- Total phase-space value `V_τ` of a canonical tree `τ` (`\eqref{termforest}`). -/
noncomputable def treeTotalValue (w : PhasePt → ℝ≥0∞) (κ : PhasePt → PhasePt → ℝ≥0∞)
    (hκ : ∀ p q, κ p q = κ q p) (τ : CanonTree) : ℝ≥0∞ :=
  ((symFactor τ : ℝ≥0∞)⁻¹) * invTwoPi ^ τ.size *
    ∫⁻ p : Fin τ.size → PhasePt, graphWeight w κ hκ (repTree τ) p

theorem treeTotalValue_def (w : PhasePt → ℝ≥0∞) (κ : PhasePt → PhasePt → ℝ≥0∞)
    (hκ : ∀ p q, κ p q = κ q p) (τ : CanonTree) :
    treeTotalValue w κ hκ τ =
      ((symFactor τ : ℝ≥0∞)⁻¹) * invTwoPi ^ τ.size *
        ∫⁻ p : Fin τ.size → PhasePt, graphWeight w κ hκ (repTree τ) p := by
  rfl

theorem treeRootedValue_def (w : PhasePt → ℝ≥0∞) (κ : PhasePt → PhasePt → ℝ≥0∞)
    (hκ : ∀ p q, κ p q = κ q p) (τ : CanonTree) (p₀ : PhasePt) :
    treeRootedValue w κ hκ τ p₀ =
      ((symFactor τ : ℝ≥0∞)⁻¹) * invTwoPi ^ (τ.size - 1) *
        treeRootedIntegral w κ hκ (repTree τ) ⟨0, τ.size_pos⟩ p₀ := by
  rfl

private lemma measurable_extendAt_uncurry {V : Type*} [DecidableEq V] (r : V)
    (u : V) : Measurable fun z : PhasePt × ({v : V // v ≠ r} → PhasePt) ↦
      extendAt r z.1 z.2 u := by
  by_cases hu : u = r
  · subst hu; simp only [extendAt, ↓reduceDIte]; exact measurable_fst
  · simp only [extendAt, hu, ↓reduceDIte]
    exact (measurable_pi_apply (⟨u, hu⟩ : {v : V // v ≠ r})).comp measurable_snd

private lemma measurable_treeRootedIntegrand {w : PhasePt → ℝ≥0∞} {κ : PhasePt → PhasePt → ℝ≥0∞}
    (hκ : ∀ p q, κ p q = κ q p) (hw : Measurable w) (hκ_meas : Measurable (Function.uncurry κ))
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (r : V) :
    Measurable fun z : PhasePt × ({v : V // v ≠ r} → PhasePt) ↦
      (∏ v : {v : V // v ≠ r}, w (z.2 v)) *
        ∏ e ∈ G.edgeFinsetClassical,
          Sym2.lift ⟨fun u v ↦ κ (extendAt r z.1 z.2 u) (extendAt r z.1 z.2 v),
            fun _ _ ↦ hκ _ _⟩ e := by
  refine (Finset.measurable_prod _ fun v _ ↦
    hw.comp ((measurable_pi_apply v).comp measurable_snd)).mul ?_
  refine Finset.measurable_prod _ fun e _ ↦ ?_
  induction e using Sym2.ind with
  | _ u v =>
    change Measurable fun z : PhasePt × ({v : V // v ≠ r} → PhasePt) ↦
      (Function.uncurry κ) (extendAt r z.1 z.2 u, extendAt r z.1 z.2 v)
    exact hκ_meas.comp ((measurable_extendAt_uncurry r u).prodMk (measurable_extendAt_uncurry r v))

theorem measurable_treeRootedIntegral {w : PhasePt → ℝ≥0∞} {κ : PhasePt → PhasePt → ℝ≥0∞}
    (hκ : ∀ p q, κ p q = κ q p) (hw : Measurable w) (hκ_meas : Measurable (Function.uncurry κ))
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (r : V) :
    Measurable (treeRootedIntegral w κ hκ G r) :=
  (measurable_treeRootedIntegrand hκ hw hκ_meas G r).lintegral_prod_right'

theorem measurable_treeRootedValue {w : PhasePt → ℝ≥0∞} {κ : PhasePt → PhasePt → ℝ≥0∞}
    (hκ : ∀ p q, κ p q = κ q p) (hw : Measurable w) (hκ_meas : Measurable (Function.uncurry κ))
    (τ : CanonTree) : Measurable (treeRootedValue w κ hκ τ) := by
  unfold treeRootedValue
  exact (measurable_treeRootedIntegral hκ hw hκ_meas (repTree τ) ⟨0, τ.size_pos⟩).const_mul _

private lemma lintegral_split_root {V : Type*} [Fintype V] [DecidableEq V] (r : V)
    (f : (V → PhasePt) → ℝ≥0∞) :
    (∫⁻ p : V → PhasePt, f p) =
      ∫⁻ z : PhasePt × ({v : V // v ≠ r} → PhasePt), f (extendAt r z.1 z.2) := by
  let eSub : V ≃ Unit ⊕ {v : V // v ≠ r} :=
    { toFun := fun v ↦ if hv : v = r then Sum.inl () else Sum.inr ⟨v, hv⟩
      invFun := fun
        | Sum.inl () => r
        | Sum.inr v => v.1
      left_inv := fun v ↦ by by_cases hv : v = r <;> simp [hv]
      right_inv := fun
        | Sum.inl () => by simp
        | Sum.inr v => by simp [v.2] }
  let ePi1 := MeasurableEquiv.piCongrLeft (fun _ ↦ PhasePt) eSub.symm
  let ePi2 := MeasurableEquiv.sumPiEquivProdPi (fun _ : Unit ⊕ {v : V // v ≠ r} ↦ PhasePt)
  let ePi3 := (MeasurableEquiv.funUnique Unit PhasePt).prodCongr
    (MeasurableEquiv.refl ({v : V // v ≠ r} → PhasePt))
  have hm1 : MeasurePreserving ePi1 volume volume :=
    volume_measurePreserving_piCongrLeft (fun _ ↦ PhasePt) eSub.symm
  have hm2 : MeasurePreserving ePi2 volume volume :=
    volume_measurePreserving_sumPiEquivProdPi (fun _ : Unit ⊕ {v : V // v ≠ r} ↦ PhasePt)
  have hm3 : MeasurePreserving ePi3 volume volume :=
    (volume_preserving_funUnique Unit PhasePt).prod (MeasurePreserving.id _)
  let eTot : (PhasePt × ({v : V // v ≠ r} → PhasePt)) ≃ᵐ (V → PhasePt) :=
    (ePi3.symm.trans ePi2.symm).trans ePi1
  have hmp : MeasurePreserving eTot volume volume := hm1.comp (hm2.symm.comp hm3.symm)
  rw [← hmp.lintegral_comp_emb eTot.measurableEmbedding]
  refine lintegral_congr fun ⟨p₀, p⟩ ↦ ?_
  congr 1
  funext v
  by_cases hv : v = r
  · subst hv
    change ePi1 (ePi2.symm (ePi3.symm (p₀, p))) (eSub.symm (Sum.inl ())) = extendAt v p₀ p v
    rw [MeasurableEquiv.coe_piCongrLeft, MeasurableEquiv.coe_sumPiEquivProdPi_symm,
      Equiv.piCongrLeft_sumInl]
    simp only [extendAt, ↓reduceDIte]
    rfl
  · change ePi1 (ePi2.symm (ePi3.symm (p₀, p))) (eSub.symm (Sum.inr ⟨v, hv⟩)) = extendAt r p₀ p v
    rw [MeasurableEquiv.coe_piCongrLeft, MeasurableEquiv.coe_sumPiEquivProdPi_symm,
      Equiv.piCongrLeft_sumInr]
    simp only [extendAt, hv, ↓reduceDIte]
    rfl

/-- **Root-Integral Factorization (`\eqref{Vmintegral}`)**:
`treeTotalValue w κ hκ τ = invTwoPi * ∫⁻ p₀, w p₀ * treeRootedValue w κ hκ τ p₀`. -/
theorem treeTotalValue_eq_integral_treeRootedValue {w : PhasePt → ℝ≥0∞}
    {κ : PhasePt → PhasePt → ℝ≥0∞} (hκ : ∀ p q, κ p q = κ q p) (hw : Measurable w)
    (hκ_meas : Measurable (Function.uncurry κ)) (τ : CanonTree) :
    treeTotalValue w κ hκ τ = invTwoPi * ∫⁻ p₀ : PhasePt, w p₀ * treeRootedValue w κ hκ τ p₀ := by
  let r : Fin τ.size := ⟨0, τ.size_pos⟩
  have hind : ∫⁻ p : Fin τ.size → PhasePt, graphWeight w κ hκ (repTree τ) p =
      ∫⁻ p₀ : PhasePt, w p₀ * treeRootedIntegral w κ hκ (repTree τ) r p₀ := by
    rw [lintegral_split_root r (graphWeight w κ hκ (repTree τ))]
    have hm_integrand : Measurable fun z : PhasePt × ({v : Fin τ.size // v ≠ r} → PhasePt) ↦
        w z.1 * ((∏ v, w (z.2 v)) * ∏ e ∈ (repTree τ).edgeFinsetClassical,
          Sym2.lift ⟨fun u v ↦ κ (extendAt r z.1 z.2 u) (extendAt r z.1 z.2 v),
            fun _ _ ↦ hκ _ _⟩ e) :=
      (hw.comp measurable_fst).mul (measurable_treeRootedIntegrand hκ hw hκ_meas (repTree τ) r)
    have hcongr : (fun z : PhasePt × ({v : Fin τ.size // v ≠ r} → PhasePt) ↦
        graphWeight w κ hκ (repTree τ) (extendAt r z.1 z.2)) =
        fun z ↦ w z.1 * ((∏ v, w (z.2 v)) * ∏ e ∈ (repTree τ).edgeFinsetClassical,
          Sym2.lift ⟨fun u v ↦ κ (extendAt r z.1 z.2 u) (extendAt r z.1 z.2 v),
            fun _ _ ↦ hκ _ _⟩ e) := by
      funext ⟨p₀, p⟩
      simp only [graphWeight]
      rw [← mul_assoc]
      congr 1
      let eV : Fin τ.size ≃ Unit ⊕ {v : Fin τ.size // v ≠ r} :=
        { toFun := fun u ↦ if hu : u = r then Sum.inl () else Sum.inr ⟨u, hu⟩
          invFun := fun | Sum.inl () => r | Sum.inr v => v.1
          left_inv := fun u ↦ by by_cases hu : u = r <;> simp [hu]
          right_inv := fun | Sum.inl () => by simp | Sum.inr v => by simp [v.2] }
      rw [Fintype.prod_equiv eV _ (fun | Sum.inl () => w p₀ | Sum.inr v => w (p v))
        (fun u ↦ by by_cases hu : u = r <;> simp [eV, hu, extendAt])]
      simp [Fintype.prod_sum_type]
    rw [hcongr, Measure.volume_eq_prod, lintegral_prod _ hm_integrand.aemeasurable]
    refine lintegral_congr fun p₀ ↦ ?_
    dsimp only
    have hm_y : Measurable fun y : {v : Fin τ.size // v ≠ r} → PhasePt ↦
        (∏ v, w (y v)) * ∏ e ∈ (repTree τ).edgeFinsetClassical,
          Sym2.lift ⟨fun u v ↦ κ (extendAt r p₀ y u) (extendAt r p₀ y v),
            fun _ _ ↦ hκ _ _⟩ e :=
      (measurable_treeRootedIntegrand hκ hw hκ_meas (repTree τ) r).comp measurable_prodMk_left
    exact (lintegral_const_mul (μ := volume) (w p₀) hm_y).trans (by rw [treeRootedIntegral])
  rw [treeTotalValue_def, hind,
    show invTwoPi ^ τ.size = invTwoPi * invTwoPi ^ (τ.size - 1) from by
      rw [← pow_succ', Nat.sub_add_cancel τ.size_pos]]
  simp only [treeRootedValue_def]
  have hpull : ∫⁻ p₀ : PhasePt, w p₀ * (((symFactor τ : ℝ≥0∞)⁻¹) * invTwoPi ^ (τ.size - 1) *
      treeRootedIntegral w κ hκ (repTree τ) r p₀) =
      ((symFactor τ : ℝ≥0∞)⁻¹) * invTwoPi ^ (τ.size - 1) *
        ∫⁻ p₀ : PhasePt, w p₀ * treeRootedIntegral w κ hκ (repTree τ) r p₀ := by
    rw [show (fun p₀ : PhasePt ↦ w p₀ * (((symFactor τ : ℝ≥0∞)⁻¹) * invTwoPi ^ (τ.size - 1) *
        treeRootedIntegral w κ hκ (repTree τ) r p₀)) = fun p₀ ↦
        (((symFactor τ : ℝ≥0∞)⁻¹) * invTwoPi ^ (τ.size - 1)) *
          (w p₀ * treeRootedIntegral w κ hκ (repTree τ) r p₀) from by funext p₀; ring]
    exact lintegral_const_mul _ (hw.mul (measurable_treeRootedIntegral hκ hw hκ_meas
      (repTree τ) r))
  rw [hpull]
  ring

private lemma treeRootedIntegral_congr (w : PhasePt → ℝ≥0∞) (κ : PhasePt → PhasePt → ℝ≥0∞)
    (hκ : ∀ p q, κ p q = κ q p) {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    [DecidableEq V₁] [DecidableEq V₂] {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    {r₁ : V₁} {r₂ : V₂} (eIso : RootedTreeIso G₁ r₁ G₂ r₂) (p₀ : PhasePt) :
    treeRootedIntegral w κ hκ G₂ r₂ p₀ = treeRootedIntegral w κ hκ G₁ r₁ p₀ := by
  classical
  let eSub : {v : V₁ // v ≠ r₁} ≃ {v : V₂ // v ≠ r₂} :=
    { toFun := fun v ↦ ⟨eIso.1 v.1, fun h ↦ v.2 (eIso.1.injective (h.trans eIso.2.symm))⟩
      invFun := fun v ↦ ⟨eIso.1.symm v.1, fun h ↦
        v.2 ((eIso.1.symm_apply_eq.trans (by rw [eIso.2])).mp h)⟩
      left_inv := fun v ↦ Subtype.ext (eIso.1.symm_apply_apply v.1)
      right_inv := fun v ↦ Subtype.ext (eIso.1.apply_symm_apply v.1) }
  let ePi := MeasurableEquiv.piCongrLeft (fun _ ↦ PhasePt) eSub
  have hmp : MeasurePreserving ePi volume volume :=
    volume_measurePreserving_piCongrLeft (fun _ ↦ PhasePt) eSub
  rw [treeRootedIntegral, treeRootedIntegral, ← hmp.lintegral_comp_emb ePi.measurableEmbedding]
  refine lintegral_congr fun q ↦ ?_
  have hext : ∀ u : V₁,
      extendAt r₂ p₀ (ePi q) (eIso.1 u) = extendAt r₁ p₀ q u := by
    intro u
    by_cases hu : u = r₁
    · subst hu; simp [extendAt, eIso.2]
    · have hu2 : eIso.1 u ≠ r₂ := fun h ↦ hu (eIso.1.injective (h.trans eIso.2.symm))
      simp only [extendAt, hu, hu2, ↓reduceDIte]
      have harg : (⟨eIso.1 u, hu2⟩ : {v : V₂ // v ≠ r₂}) = eSub ⟨u, hu⟩ := rfl
      rw [harg, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_apply]
  congr 1
  · exact Fintype.prod_equiv eSub.symm _ _ fun v ↦ by
      have hv : v = eSub (eSub.symm v) := (eSub.apply_symm_apply v).symm
      conv_lhs => rw [hv, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_apply]
  · refine Finset.prod_bij (fun e _ ↦ Sym2.map eIso.1.symm e)
      (fun e he ↦ ?_) (fun e₁ _ e₂ _ h ↦ ?_)
      (fun e he ↦ ⟨Sym2.map eIso.1 e, ?_, ?_⟩)
      (fun e _ ↦ ?_)
    · induction e using Sym2.ind with
      | _ a b => rw [mem_edgeFinsetClassical] at he ⊢; exact eIso.1.symm.map_rel_iff.mpr he
    · induction e₁ using Sym2.ind with | _ a₁ b₁ =>
      induction e₂ using Sym2.ind with | _ a₂ b₂ =>
      simp only [Sym2.map_mk, Sym2.eq_iff] at h ⊢
      rcases h with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · exact Or.inl ⟨eIso.1.symm.injective ha, eIso.1.symm.injective hb⟩
      · exact Or.inr ⟨eIso.1.symm.injective ha, eIso.1.symm.injective hb⟩
    · induction e using Sym2.ind with
      | _ a b => rw [mem_edgeFinsetClassical] at he ⊢; exact eIso.1.map_rel_iff.mpr he
    · induction e using Sym2.ind with
      | _ a b =>
        simp only [Sym2.map_mk, Sym2.eq_iff]
        exact Or.inl ⟨eIso.1.symm_apply_apply a, eIso.1.symm_apply_apply b⟩
    · induction e using Sym2.ind with
      | _ a b =>
        change Sym2.lift _ s(a, b) = Sym2.lift _ (Sym2.map eIso.1.symm s(a, b))
        simp only [Sym2.map_mk, Sym2.lift_mk]
        have ha := hext (eIso.1.symm a)
        have hb := hext (eIso.1.symm b)
        simp only [RelIso.apply_symm_apply] at ha hb
        rw [ha, hb]

theorem lintegral_pi_prod_finset {ι : Type*}
    (β : ι → Type*) [∀ i, Fintype (β i)] (g : ∀ i, (β i → PhasePt) → ℝ≥0∞)
    (hg : ∀ i, Measurable (g i)) (s : Finset ι) :
    (∫⁻ p : (Σ i : s, β i) → PhasePt, ∏ i : s, g i.1 (fun b ↦ p ⟨i, b⟩)) =
      ∏ i ∈ s, ∫⁻ q : β i → PhasePt, g i q := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have : IsEmpty (Σ i : (∅ : Finset ι), β i) := ⟨fun x ↦ Finset.notMem_empty _ x.1.2⟩
    change ∫⁻ p, _ ∂(Measure.pi fun _ ↦ volume) = _
    rw [Measure.pi_of_empty, lintegral_dirac, Finset.prod_empty]
    simp
  | @insert a s ha ih =>
    let eSig : (β a) ⊕ (Σ i : s, β i) ≃ (Σ i : ↥(insert a s), β i) :=
      { toFun := fun
          | Sum.inl b => ⟨⟨a, Finset.mem_insert_self a s⟩, b⟩
          | Sum.inr p => ⟨⟨p.1.1, Finset.mem_insert_of_mem p.1.2⟩, p.2⟩
        invFun := fun ⟨⟨i, hi⟩, b⟩ ↦
          if hia : i = a then Sum.inl (hia ▸ b)
          else Sum.inr ⟨⟨i, (Finset.mem_insert.mp hi).resolve_left hia⟩, b⟩
        left_inv := fun
          | Sum.inl b => by simp
          | Sum.inr ⟨⟨i, hi⟩, b⟩ => by
            have hne : i ≠ a := fun h ↦ ha (h ▸ hi)
            simp [hne]
        right_inv := fun ⟨⟨i, hi⟩, b⟩ ↦ by
          by_cases hia : i = a
          · subst hia; simp
          · simp [hia] }
    let ePi1 := MeasurableEquiv.piCongrLeft (fun _ ↦ PhasePt) eSig
    let ePi2 := MeasurableEquiv.sumPiEquivProdPi (fun _ : (β a) ⊕ (Σ i : s, β i) ↦ PhasePt)
    let eTot : ((β a → PhasePt) × ((Σ i : s, β i) → PhasePt)) ≃ᵐ
        ((Σ i : ↥(insert a s), β i) → PhasePt) := ePi2.symm.trans ePi1
    have hmp : MeasurePreserving eTot volume volume :=
      (volume_measurePreserving_piCongrLeft (fun _ ↦ PhasePt) eSig).comp
        (volume_measurePreserving_sumPiEquivProdPi
          (fun _ : (β a) ⊕ (Σ i : s, β i) ↦ PhasePt)).symm
    rw [← hmp.lintegral_comp_emb eTot.measurableEmbedding]
    have hprod : (fun z : (β a → PhasePt) × ((Σ i : s, β i) → PhasePt) ↦
        ∏ i : ↥(insert a s), g i.1 (fun b ↦ eTot z ⟨i, b⟩)) =
        fun z ↦ g a z.1 * ∏ i : s, g i.1 (fun b ↦ z.2 ⟨i, b⟩) := by
      funext ⟨q₁, q₂⟩
      let eSub : Unit ⊕ s ≃ ↥(insert a s) :=
        { toFun := fun
            | Sum.inl () => ⟨a, Finset.mem_insert_self a s⟩
            | Sum.inr i => ⟨i.1, Finset.mem_insert_of_mem i.2⟩
          invFun := fun ⟨i, hi⟩ ↦
            if hia : i = a then Sum.inl ()
            else Sum.inr ⟨i, (Finset.mem_insert.mp hi).resolve_left hia⟩
          left_inv := fun
            | Sum.inl () => by simp
            | Sum.inr ⟨i, hi⟩ => by have hne : i ≠ a := fun h ↦ ha (h ▸ hi); simp [hne]
          right_inv := fun ⟨i, hi⟩ ↦ by
            by_cases hia : i = a
            · subst hia; simp
            · simp [hia] }
      rw [← Fintype.prod_equiv eSub (fun
        | Sum.inl () => g a q₁
        | Sum.inr i => g i.1 (fun b ↦ q₂ ⟨i, b⟩)) _ (fun
        | Sum.inl () => by
          dsimp only [eSub, eTot, ePi1, ePi2]
          congr 1; funext b
          change _ = ePi1 (ePi2.symm (q₁, q₂)) (eSig (Sum.inl b))
          exact (Equiv.piCongrLeft_sumInl (fun _ ↦ PhasePt) eSig q₁ q₂ b).symm
        | Sum.inr i => by
          dsimp only [eSub, eTot, ePi1, ePi2]
          congr 1; funext b
          change _ = ePi1 (ePi2.symm (q₁, q₂)) (eSig (Sum.inr ⟨i, b⟩))
          exact (Equiv.piCongrLeft_sumInr (fun _ ↦ PhasePt) eSig q₁ q₂ ⟨i, b⟩).symm)]
      simp [Fintype.prod_sum_type]
    change ∫⁻ z, ∏ i : ↥(insert a s), g i.1 (fun b ↦ eTot z ⟨i, b⟩) = _
    have hg2 : Measurable fun q₂ : (Σ i : s, β i) → PhasePt ↦
        ∏ i : s, g i.1 (fun b ↦ q₂ ⟨i, b⟩) :=
      Finset.measurable_prod _ fun i _ ↦ (hg i.1).comp
        (measurable_pi_iff.mpr fun b ↦ measurable_pi_apply (⟨i, b⟩ : Σ i : ↥s, β i.1))
    rw [hprod, Measure.volume_eq_prod,
      lintegral_prod_mul (μ := volume) (ν := volume) (hg a).aemeasurable hg2.aemeasurable,
      ih, Finset.prod_insert ha]

private noncomputable def treeEdgeEquivRootPlusSubtrees {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} (hT : T.IsTree) (r : V)
    [∀ c : T.neighborSet r, Fintype (subtreeVerts T hT r c.1)] :
    (T.neighborSet r) ⊕ (Σ c : T.neighborSet r, (subtreeGraph T hT r c.1).edgeFinsetClassical) ≃
      T.edgeFinsetClassical := by
  classical
  let f : (T.neighborSet r) ⊕
      (Σ c : T.neighborSet r, (subtreeGraph T hT r c.1).edgeFinsetClassical) →
      T.edgeFinsetClassical := fun
    | Sum.inl c => ⟨s(r, c.1), (mem_edgeFinsetClassical _ _).mpr ((mem_neighborSet T r c.1).mp c.2)⟩
    | Sum.inr ⟨c, e⟩ =>
      ⟨Sym2.map Subtype.val e.1, by
        induction he' : e.1 using Sym2.ind with
        | _ u v =>
          have huv : (subtreeGraph T hT r c.1).Adj u v :=
            (mem_edgeFinsetClassical _ _).mp (he' ▸ e.2)
          rw [mem_edgeFinsetClassical]
          exact huv⟩
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · rintro (c₁ | ⟨c₁, e₁⟩) (c₂ | ⟨c₂, e₂⟩) h
    · simp only [f, Subtype.mk.injEq, Sym2.eq_iff] at h
      rcases h with ⟨_, hc⟩ | ⟨_, hc⟩
      · exact congrArg Sum.inl (Subtype.ext hc)
      · exact absurd hc.symm c₁.2.ne
    · exfalso
      have hmem : r ∈ Sym2.map Subtype.val e₂.1 := by
        have := congrArg Subtype.val h
        dsimp only [f] at this
        rw [← this]
        exact Sym2.mem_mk_left r c₁.1
      rcases Sym2.mem_map.mp hmem with ⟨x, _, hxr⟩
      exact hT.root_notMem_subtreeVerts_neighborSet c₂.2 (Set.mem_of_eq_of_mem hxr.symm x.2)
    · exfalso
      have hmem : r ∈ Sym2.map Subtype.val e₁.1 := by
        have := congrArg Subtype.val h
        dsimp only [f] at this
        rw [this]
        exact Sym2.mem_mk_left r c₂.1
      rcases Sym2.mem_map.mp hmem with ⟨x, _, hxr⟩
      exact hT.root_notMem_subtreeVerts_neighborSet c₁.2 (Set.mem_of_eq_of_mem hxr.symm x.2)
    · have hval : Sym2.map Subtype.val e₁.1 = Sym2.map Subtype.val e₂.1 :=
        congrArg Subtype.val h
      obtain ⟨x, hx⟩ : ∃ x, x ∈ e₁.1 := by
        induction he₁ : e₁.1 using Sym2.ind with
        | _ a b => exact ⟨a, Sym2.mem_mk_left a b⟩
      have hmem : x.1 ∈ Sym2.map Subtype.val e₂.1 :=
        hval ▸ (Sym2.mem_map.mpr ⟨x, hx, rfl⟩)
      rcases Sym2.mem_map.mp hmem with ⟨y, _, hyx⟩
      have hc : c₁ = c₂ := by
        by_contra hne
        have hdisj := hT.disjoint_subtreeVerts_neighborSet c₁.2 c₂.2
          (fun h' ↦ hne (Subtype.ext h'))
        exact Set.disjoint_left.mp hdisj x.2 (Set.mem_of_eq_of_mem hyx.symm y.2)
      subst hc
      congr 1
      refine Sigma.ext rfl (heq_of_eq (Subtype.ext ?_))
      rcases e₁ with ⟨e₁', _⟩
      rcases e₂ with ⟨e₂', _⟩
      dsimp only at hval ⊢
      induction e₁' using Sym2.ind with | _ a₁ b₁ =>
      induction e₂' using Sym2.ind with | _ a₂ b₂ =>
      simp only [Sym2.map_mk, Sym2.eq_iff] at hval ⊢
      rcases hval with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · exact Or.inl ⟨Subtype.val_injective ha, Subtype.val_injective hb⟩
      · exact Or.inr ⟨Subtype.val_injective ha, Subtype.val_injective hb⟩
  · rintro ⟨e, he⟩
    induction e using Sym2.ind with
    | _ u v =>
      have huv : T.Adj u v := (mem_edgeFinsetClassical _ _).mp he
      by_cases hu : u = r
      · subst hu
        refine ⟨Sum.inl ⟨v, (mem_neighborSet T u v).mpr huv⟩, Subtype.ext rfl⟩
      · by_cases hv : v = r
        · subst hv
          refine ⟨Sum.inl ⟨u, (mem_neighborSet T v u).mpr huv.symm⟩,
            Subtype.ext (Sym2.eq_swap)⟩
        · obtain ⟨c, ⟨hc, huc⟩, _⟩ := hT.existsUnique_child_mem_subtreeVerts hu
          have hvc := adj_mem_subtreeVerts_of_mem_subtreeVerts hT hc huc hv huv
          refine ⟨Sum.inr ⟨⟨c, hc⟩, ⟨s(⟨u, huc⟩, ⟨v, hvc⟩),
            (mem_edgeFinsetClassical _ _).mpr huv⟩⟩, Subtype.ext rfl⟩

private lemma treeEdgeEquivRootPlusSubtrees_inl {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} (hT : T.IsTree) (r : V)
    [∀ c : T.neighborSet r, Fintype (subtreeVerts T hT r c.1)] (c : T.neighborSet r) :
    (treeEdgeEquivRootPlusSubtrees hT r (Sum.inl c)).1 = s(r, c.1) := rfl

private lemma treeEdgeEquivRootPlusSubtrees_inr {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} (hT : T.IsTree) (r : V)
    [∀ c : T.neighborSet r, Fintype (subtreeVerts T hT r c.1)] (c : T.neighborSet r)
    (e : (subtreeGraph T hT r c.1).edgeFinsetClassical) :
    (treeEdgeEquivRootPlusSubtrees hT r (Sum.inr ⟨c, e⟩)).1 = Sym2.map Subtype.val e.1 := rfl

private lemma treeRootedIntegral_eq_prod_children {w : PhasePt → ℝ≥0∞}
    {κ : PhasePt → PhasePt → ℝ≥0∞} (hκ : ∀ p q, κ p q = κ q p) (hw : Measurable w)
    (hκ_meas : Measurable (Function.uncurry κ)) {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} (hT : T.IsTree) (r : V)
    [Fintype (T.neighborSet r)] [∀ c : T.neighborSet r, Fintype (subtreeVerts T hT r c.1)]
    (p₀ : PhasePt) :
    treeRootedIntegral w κ hκ T r p₀ =
      ∏ c : T.neighborSet r, ∫⁻ q : PhasePt,
        κ p₀ q * (w q * treeRootedIntegral w κ hκ (subtreeGraph T hT r c.1)
          ⟨c.1, self_mem_subtreeVerts hT r c.1⟩ q) := by
  classical
  let eSig := hT.rootChildrenSubtreeSigmaEquiv r
  let ePi := MeasurableEquiv.piCongrLeft (fun _ ↦ PhasePt) eSig
  have hmp : MeasurePreserving ePi volume volume :=
    volume_measurePreserving_piCongrLeft (fun _ ↦ PhasePt) eSig
  rw [treeRootedIntegral, ← hmp.lintegral_comp_emb ePi.measurableEmbedding]
  let g (c : T.neighborSet r) (q : subtreeVerts T hT r c.1 → PhasePt) : ℝ≥0∞ :=
    (∏ x : subtreeVerts T hT r c.1, w (q x)) *
      κ p₀ (q ⟨c.1, self_mem_subtreeVerts hT r c.1⟩) *
      ∏ e ∈ (subtreeGraph T hT r c.1).edgeFinsetClassical,
        Sym2.lift ⟨fun u v ↦ κ (q u) (q v), fun _ _ ↦ hκ _ _⟩ e
  have hg : ∀ c : T.neighborSet r, Measurable (g c) := fun c ↦ by
    refine ((Finset.measurable_prod _ fun x _ ↦ hw.comp (measurable_pi_apply x)).mul ?_).mul ?_
    · exact hκ_meas.comp (measurable_const.prodMk
        (measurable_pi_apply (⟨c.1, self_mem_subtreeVerts hT r c.1⟩ : subtreeVerts T hT r c.1)))
    · exact Finset.measurable_prod _ fun e _ ↦ measurable_sym2Weight κ hκ hκ_meas e
  have hre : (fun p : (Σ c : T.neighborSet r, subtreeVerts T hT r c.1) → PhasePt ↦
      (∏ v : {v : V // v ≠ r}, w (ePi p v)) *
        ∏ e ∈ T.edgeFinsetClassical, Sym2.lift ⟨fun u v ↦
          κ (extendAt r p₀ (ePi p) u) (extendAt r p₀ (ePi p) v),
          fun _ _ ↦ hκ _ _⟩ e) =
      fun p ↦ ∏ c : T.neighborSet r, g c (fun x ↦ p ⟨c, x⟩) := by
    funext p
    have hval : ∀ (c : T.neighborSet r) (x : subtreeVerts T hT r c.1),
        extendAt r p₀ (ePi p) x.1 = p ⟨c, x⟩ := fun c x ↦ by
      have hx_ne : x.1 ≠ r := fun h ↦
        hT.root_notMem_subtreeVerts_neighborSet c.2 (Set.mem_of_eq_of_mem h.symm x.2)
      simp only [extendAt, hx_ne, ↓reduceDIte]
      have harg : (⟨x.1, hx_ne⟩ : {v : V // v ≠ r}) = eSig ⟨c, x⟩ := rfl
      rw [harg, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_apply]
    have hv_prod : (∏ v : {v : V // v ≠ r}, w (ePi p v)) =
        ∏ c : T.neighborSet r, ∏ x : subtreeVerts T hT r c.1, w (p ⟨c, x⟩) := by
      rw [(Fintype.prod_equiv eSig (fun z ↦ w (p z)) (fun v ↦ w (ePi p v))
        (fun z ↦ by
          rw [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_apply])).symm,
        Fintype.prod_sigma]
    have he_prod : (∏ e ∈ T.edgeFinsetClassical, Sym2.lift ⟨fun u v ↦
          κ (extendAt r p₀ (ePi p) u) (extendAt r p₀ (ePi p) v),
          fun _ _ ↦ hκ _ _⟩ e) =
        (∏ c : T.neighborSet r, κ p₀ (p ⟨c, ⟨c.1, self_mem_subtreeVerts hT r c.1⟩⟩)) *
          ∏ c : T.neighborSet r, ∏ e ∈ (subtreeGraph T hT r c.1).edgeFinsetClassical,
            Sym2.lift ⟨fun u v ↦ κ (p ⟨c, u⟩) (p ⟨c, v⟩), fun _ _ ↦ hκ _ _⟩ e := by
      let lhsEdgeSym2 (e : Sym2 V) : ℝ≥0∞ :=
        Sym2.lift ⟨fun u v ↦ κ (extendAt r p₀ (ePi p) u) (extendAt r p₀ (ePi p) v),
          fun _ _ ↦ hκ _ _⟩ e
      let rhsSum : (T.neighborSet r) ⊕
          (Σ c : T.neighborSet r, (subtreeGraph T hT r c.1).edgeFinsetClassical) → ℝ≥0∞ := fun
        | Sum.inl c => κ p₀ (p ⟨c, ⟨c.1, self_mem_subtreeVerts hT r c.1⟩⟩)
        | Sum.inr ⟨c, e⟩ => Sym2.lift ⟨fun u v ↦ κ (p ⟨c, u⟩) (p ⟨c, v⟩), fun _ _ ↦ hκ _ _⟩ e.1
      rw [← Finset.prod_coe_sort T.edgeFinsetClassical lhsEdgeSym2,
        (Fintype.prod_equiv (treeEdgeEquivRootPlusSubtrees hT r) rhsSum (fun e ↦ lhsEdgeSym2 e.1)
          fun
          | Sum.inl c => by
            have hr_val : extendAt r p₀ (ePi p) r = p₀ := by simp [extendAt]
            dsimp only [rhsSum, lhsEdgeSym2]
            rw [treeEdgeEquivRootPlusSubtrees_inl, Sym2.lift_mk]
            dsimp only
            rw [hr_val, hval c ⟨c.1, self_mem_subtreeVerts hT r c.1⟩]
          | Sum.inr ⟨c, e⟩ => by
            rcases e with ⟨e', he'⟩
            induction e' using Sym2.ind with
            | _ u v =>
              dsimp only [rhsSum, lhsEdgeSym2]
              rw [treeEdgeEquivRootPlusSubtrees_inr, Sym2.map_mk, Sym2.lift_mk, Sym2.lift_mk]
              dsimp only
              rw [hval c u, hval c v]).symm,
        Fintype.prod_sum_type, Fintype.prod_sigma]
      congr 1
      refine Fintype.prod_congr _ _ fun c ↦ ?_
      rw [Finset.prod_coe_sort]
    rw [hv_prod, he_prod]
    simp only [g, Finset.prod_mul_distrib]
    ring
  change ∫⁻ p, _ = _
  rw [hre]
  have hpi := lintegral_pi_prod_finset (fun c : T.neighborSet r ↦ subtreeVerts T hT r c.1) g hg
    Finset.univ
  have hpi_univ : (∫⁻ p : (Σ c : T.neighborSet r, subtreeVerts T hT r c.1) → PhasePt,
      ∏ c : T.neighborSet r, g c (fun x ↦ p ⟨c, x⟩)) =
      ∏ c : T.neighborSet r, ∫⁻ q : subtreeVerts T hT r c.1 → PhasePt, g c q := by
    let eAll : (Σ c : (Finset.univ : Finset (T.neighborSet r)), subtreeVerts T hT r c.1.1) ≃
        (Σ c : T.neighborSet r, subtreeVerts T hT r c.1) :=
      { toFun := fun p ↦ ⟨p.1.1, p.2⟩
        invFun := fun p ↦ ⟨⟨p.1, Finset.mem_univ _⟩, p.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    have hmp2 := volume_measurePreserving_piCongrLeft (fun _ ↦ PhasePt) eAll
    rw [← hmp2.lintegral_comp_emb (MeasurableEquiv.piCongrLeft _ eAll).measurableEmbedding]
    change (∫⁻ p : (Σ c : ↥(Finset.univ : Finset (T.neighborSet r)), subtreeVerts T hT r c.1.1) →
        PhasePt, ∏ c : T.neighborSet r,
          g c (fun x ↦ (MeasurableEquiv.piCongrLeft (fun _ ↦ PhasePt) eAll) p ⟨c, x⟩)) =
      ∏ c ∈ Finset.univ, ∫⁻ q : subtreeVerts T hT r c.1 → PhasePt, g c q
    rw [← hpi]
    refine lintegral_congr fun p ↦ ?_
    let eFinsetUniv : ↥(Finset.univ : Finset (T.neighborSet r)) ≃ T.neighborSet r :=
      { toFun := fun i ↦ i.1
        invFun := fun c ↦ ⟨c, Finset.mem_univ _⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [← Fintype.prod_equiv eFinsetUniv
      (fun i : ↥(Finset.univ : Finset (T.neighborSet r)) ↦
        g i.1 (fun b ↦ p ⟨i, b⟩))
      (fun c : T.neighborSet r ↦
        g c (fun x ↦ (MeasurableEquiv.piCongrLeft (fun _ ↦ PhasePt) eAll) p ⟨c, x⟩))
      fun _ ↦ rfl]
  rw [hpi_univ]
  refine Fintype.prod_congr _ _ fun c ↦ ?_
  let r_c : subtreeVerts T hT r c.1 := ⟨c.1, self_mem_subtreeVerts hT r c.1⟩
  rw [lintegral_split_root r_c (g c)]
  have hsub_meas :
      Measurable fun z : PhasePt × ({x : subtreeVerts T hT r c.1 // x ≠ r_c} → PhasePt) ↦
      κ p₀ z.1 * (w z.1 * ((∏ x, w (z.2 x)) *
        ∏ e ∈ (subtreeGraph T hT r c.1).edgeFinsetClassical, Sym2.lift ⟨fun u v ↦
          κ (extendAt r_c z.1 z.2 u) (extendAt r_c z.1 z.2 v), fun _ _ ↦ hκ _ _⟩ e)) :=
    (hκ_meas.comp (measurable_const.prodMk measurable_fst)).mul
      ((hw.comp measurable_fst).mul (measurable_treeRootedIntegrand hκ hw hκ_meas
        (subtreeGraph T hT r c.1) r_c))
  have hcg : (fun z : PhasePt × ({x : subtreeVerts T hT r c.1 // x ≠ r_c} → PhasePt) ↦
      g c (extendAt r_c z.1 z.2)) =
      fun z ↦ κ p₀ z.1 * (w z.1 * ((∏ x, w (z.2 x)) *
        ∏ e ∈ (subtreeGraph T hT r c.1).edgeFinsetClassical, Sym2.lift ⟨fun u v ↦
          κ (extendAt r_c z.1 z.2 u) (extendAt r_c z.1 z.2 v), fun _ _ ↦ hκ _ _⟩ e)) := by
    funext ⟨q, qrest⟩
    simp only [g]
    have hp_x : (∏ x : subtreeVerts T hT r c.1, w (extendAt r_c q qrest x)) =
        w q * ∏ x : {x : subtreeVerts T hT r c.1 // x ≠ r_c}, w (qrest x) := by
      let eV : subtreeVerts T hT r c.1 ≃
          Unit ⊕ {x : subtreeVerts T hT r c.1 // x ≠ r_c} :=
        { toFun := fun x ↦ if hx : x = r_c then Sum.inl () else Sum.inr ⟨x, hx⟩
          invFun := fun | Sum.inl () => r_c | Sum.inr x => x.1
          left_inv := fun x ↦ by by_cases hx : x = r_c <;> simp [hx]
          right_inv := fun | Sum.inl () => by simp | Sum.inr x => by simp [x.2] }
      rw [Fintype.prod_equiv eV _ (fun | Sum.inl () => w q | Sum.inr x => w (qrest x))
        (fun x ↦ by by_cases hx : x = r_c <;> simp [eV, hx, extendAt])]
      simp [Fintype.prod_sum_type]
    rw [hp_x, show extendAt r_c q qrest r_c = q from by simp [extendAt]]
    ring
  rw [hcg, Measure.volume_eq_prod, lintegral_prod _ hsub_meas.aemeasurable]
  refine lintegral_congr fun q ↦ ?_
  dsimp only
  have hm_y : Measurable fun y : {x : subtreeVerts T hT r c.1 // x ≠ r_c} → PhasePt ↦
      (∏ x, w (y x)) * ∏ e ∈ (subtreeGraph T hT r c.1).edgeFinsetClassical,
        Sym2.lift ⟨fun u v ↦ κ (extendAt r_c q y u) (extendAt r_c q y v),
          fun _ _ ↦ hκ _ _⟩ e :=
    (measurable_treeRootedIntegrand hκ hw hκ_meas
      (subtreeGraph T hT r c.1) r_c).comp measurable_prodMk_left
  rw [lintegral_const_mul (μ := volume) (κ p₀ q) (hm_y.const_mul (w q)),
    lintegral_const_mul (μ := volume) (w q) hm_y, treeRootedIntegral]

theorem treeRootedValue_node {w : PhasePt → ℝ≥0∞} {κ : PhasePt → PhasePt → ℝ≥0∞}
    (hκ : ∀ p q, κ p q = κ q p) (hw : Measurable w) (hκ_meas : Measurable (Function.uncurry κ))
    {cs : List CanonTree} (hcs : (CanonTree.node cs).IsCanon) (p₀ : PhasePt) :
    treeRootedValue w κ hκ (.node cs) p₀ =
      (∏ s ∈ cs.toFinset, (((cs : Multiset CanonTree).count s)! : ℝ≥0∞)⁻¹) *
        (cs.map fun c ↦ invTwoPi * ∫⁻ q : PhasePt,
          κ p₀ q * (w q * treeRootedValue w κ hκ c q)).prod := by
  classical
  let τ := CanonTree.node cs
  let T := repTree τ
  let hT := isTree_repTree τ
  let r : Fin τ.size := ⟨0, τ.size_pos⟩
  let _ : Fintype (T.neighborSet r) := Fintype.ofFinite _
  let _ : ∀ c : T.neighborSet r, Fintype (subtreeVerts T hT r c.1) := fun _ ↦ Fintype.ofFinite _
  have hcanon : canonLabel T hT r r = τ := canonLabel_repTree hcs
  have hchild : (hT.children r r).toFinset = T.neighborFinset r := by
    ext c
    rw [Set.mem_toFinset, mem_neighborFinset]
    exact (isTree_repTree τ).isChild_root_iff_mem_neighborSet
  have hms : (T.neighborFinset r).val.map (canonLabel T hT r) = (cs : Multiset CanonTree) := by
    have hsort_eq : Multiset.sort ((hT.children r r).toFinset.val.map (canonLabel T hT r))
        (· ≤ ·) = cs := by
      have h0 := hcanon
      rw [canonLabel_eq_node_sort T hT r r] at h0
      exact CanonTree.node.inj h0
    have hcoe := Multiset.sort_eq ((hT.children r r).toFinset.val.map (canonLabel T hT r)) (· ≤ ·)
    rw [hsort_eq, hchild] at hcoe
    exact hcoe.symm
  have hsub_val : ∀ c : T.neighborSet r,
      treeRootedIntegral w κ hκ (subtreeGraph T hT r c.1)
        ⟨c.1, self_mem_subtreeVerts hT r c.1⟩ =
      treeRootedIntegral w κ hκ (repTree (canonLabel T hT r c.1))
        ⟨0, (canonLabel T hT r c.1).size_pos⟩ := by
    intro c
    ext q
    let c_sub : subtreeVerts T hT r c.1 := ⟨c.1, self_mem_subtreeVerts hT r c.1⟩
    have hceq : canonLabel (subtreeGraph T hT r c.1) (hT.isTree_subtreeGraph r c.1) c_sub c_sub =
        canonLabel (repTree (canonLabel T hT r c.1)) (isTree_repTree (canonLabel T hT r c.1))
          ⟨0, (canonLabel T hT r c.1).size_pos⟩ ⟨0, (canonLabel T hT r c.1).size_pos⟩ := by
      rw [canonLabel_subtreeGraph, canonLabel_repTree]
      rw [CanonTree.isCanon_node] at hcs
      have hmem : canonLabel T hT r c.1 ∈ cs := by
        rw [← Multiset.mem_coe, ← hms, Multiset.mem_map]
        exact ⟨c.1, Finset.mem_val.mpr ((mem_neighborFinset T r c.1).mpr c.2), rfl⟩
      exact hcs.2 _ hmem
    obtain ⟨eIso⟩ := (canonLabel_eq_iff_nonempty_rootedTreeIso (hT.isTree_subtreeGraph r c.1)
      (isTree_repTree (canonLabel T hT r c.1))).mp hceq
    exact (treeRootedIntegral_congr w κ hκ eIso q).symm
  have hS_inv : ((symFactor τ : ℝ≥0∞)⁻¹) =
      (∏ s ∈ cs.toFinset, (((cs : Multiset CanonTree).count s)! : ℝ≥0∞)⁻¹) *
        (cs.map fun c ↦ ((symFactor c : ℝ≥0∞)⁻¹)).prod := by
    rw [symFactor_node hcs, Nat.cast_mul,
      ENNReal.mul_inv (Or.inr (ENNReal.natCast_ne_top _)) (Or.inl (ENNReal.natCast_ne_top _))]
    have h1_aux : ∀ l : List CanonTree,
        (((l.map symFactor).prod : ℕ) : ℝ≥0∞)⁻¹ =
          (l.map fun c ↦ (symFactor c : ℝ≥0∞)⁻¹).prod := fun l ↦ by
      induction l with
      | nil => simp
      | cons c cs' ih =>
        simp only [List.map_cons, List.prod_cons, Nat.cast_mul]
        rw [ENNReal.mul_inv (Or.inr (ENNReal.natCast_ne_top _))
          (Or.inl (ENNReal.natCast_ne_top _)), ih]
    have h2_aux : ∀ (S : Finset CanonTree) (f : CanonTree → ℕ),
        ((∏ s ∈ S, f s : ℕ) : ℝ≥0∞)⁻¹ = ∏ s ∈ S, (f s : ℝ≥0∞)⁻¹ := fun S f ↦ by
      induction S using Finset.induction_on with
      | empty => simp
      | @insert s S' hs ihS =>
        rw [Finset.prod_insert hs, Nat.cast_mul,
          ENNReal.mul_inv (Or.inr (ENNReal.natCast_ne_top _))
            (Or.inl (ENNReal.natCast_ne_top _)), ihS, Finset.prod_insert hs]
    rw [h1_aux cs, h2_aux, mul_comm]
  have hpow : invTwoPi ^ (τ.size - 1) =
      (cs.map fun c ↦ invTwoPi * invTwoPi ^ (c.size - 1)).prod := by
    have hsz : τ.size - 1 = (cs.map fun c ↦ 1 + (c.size - 1)).sum := by
      simp only [τ, CanonTree.size_node, Nat.add_sub_cancel_left]
      congr 1; exact List.map_congr_left fun c _ ↦ (Nat.add_sub_cancel' c.size_pos).symm
    have hpow_list : ∀ l : List CanonTree,
        invTwoPi ^ (l.map fun c ↦ 1 + (c.size - 1)).sum =
          (l.map fun c ↦ invTwoPi * invTwoPi ^ (c.size - 1)).prod := fun l ↦ by
      induction l with
      | nil => simp
      | cons c l' ih =>
        simp only [List.map_cons, List.sum_cons, List.prod_cons, pow_add, pow_one, ← ih]
    rw [hsz, hpow_list cs]
  rw [treeRootedValue_def, treeRootedIntegral_eq_prod_children hκ hw hκ_meas hT r p₀]
  have hsub_prod : (∏ c : T.neighborSet r, ∫⁻ q : PhasePt,
      κ p₀ q * (w q * treeRootedIntegral w κ hκ (subtreeGraph T hT r c.1)
        ⟨c.1, self_mem_subtreeVerts hT r c.1⟩ q)) =
      ∏ c : T.neighborSet r, ∫⁻ q : PhasePt,
        κ p₀ q * (w q * treeRootedIntegral w κ hκ (repTree (canonLabel T hT r c.1))
          ⟨0, (canonLabel T hT r c.1).size_pos⟩ q) :=
    Fintype.prod_congr _ _ fun c ↦ by rw [hsub_val c]
  rw [hsub_prod]
  let eN : T.neighborSet r ≃ T.neighborFinset r :=
    { toFun := fun c ↦ ⟨c.1, (mem_neighborFinset T r c.1).mpr c.2⟩
      invFun := fun c ↦ ⟨c.1, (mem_neighborFinset T r c.1).mp c.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hprod_eq : (∏ c : T.neighborSet r, ∫⁻ q : PhasePt,
      κ p₀ q * (w q * treeRootedIntegral w κ hκ (repTree (canonLabel T hT r c.1))
        ⟨0, (canonLabel T hT r c.1).size_pos⟩ q)) =
      (cs.map fun c ↦ ∫⁻ q : PhasePt, κ p₀ q * (w q * treeRootedIntegral w κ hκ (repTree c)
        ⟨0, c.size_pos⟩ q)).prod := by
    let F : CanonTree → ℝ≥0∞ := fun c ↦
      ∫⁻ q : PhasePt, κ p₀ q * (w q * treeRootedIntegral w κ hκ (repTree c) ⟨0, c.size_pos⟩ q)
    rw [Fintype.prod_equiv eN (fun c : T.neighborSet r ↦ F (canonLabel T hT r c.1))
      (fun c : T.neighborFinset r ↦ F (canonLabel T hT r c.1)) (fun _ ↦ rfl),
      Finset.prod_coe_sort (T.neighborFinset r) (fun c ↦ F (canonLabel T hT r c))]
    change ((T.neighborFinset r).val.map (F ∘ canonLabel T hT r)).prod = (cs.map F).prod
    rw [← Multiset.map_map, hms, Multiset.map_coe, Multiset.prod_coe]
  rw [hprod_eq, hS_inv, hpow]
  have hcombine : ∀ l : List CanonTree,
      (l.map fun c ↦ ((symFactor c : ℝ≥0∞)⁻¹)).prod *
        (l.map fun c ↦ invTwoPi * invTwoPi ^ (c.size - 1)).prod *
        (l.map fun c ↦ ∫⁻ q : PhasePt, κ p₀ q * (w q * treeRootedIntegral w κ hκ (repTree c)
          ⟨0, c.size_pos⟩ q)).prod =
        (l.map fun c ↦ invTwoPi *
          ∫⁻ q : PhasePt, κ p₀ q * (w q * treeRootedValue w κ hκ c q)).prod := fun l ↦ by
    induction l with
    | nil => simp
    | cons c cs' ih =>
      simp only [List.map_cons, List.prod_cons]
      have hpull : (symFactor c : ℝ≥0∞)⁻¹ * (invTwoPi * invTwoPi ^ (c.size - 1)) *
          (∫⁻ q : PhasePt, κ p₀ q * (w q * treeRootedIntegral w κ hκ (repTree c)
            ⟨0, c.size_pos⟩ q)) =
          invTwoPi * ∫⁻ q : PhasePt, κ p₀ q * (w q * treeRootedValue w κ hκ c q) := by
        simp only [treeRootedValue_def]
        have hm_q : Measurable fun q : PhasePt ↦
            κ p₀ q * (w q * treeRootedIntegral w κ hκ (repTree c) ⟨0, c.size_pos⟩ q) :=
          (hκ_meas.comp (measurable_const.prodMk measurable_id)).mul
            (hw.mul (measurable_treeRootedIntegral hκ hw hκ_meas (repTree c) ⟨0, c.size_pos⟩))
        have hm_q' : Measurable fun q : PhasePt ↦
            κ p₀ q * (w q * (((symFactor c : ℝ≥0∞)⁻¹ * invTwoPi ^ (c.size - 1)) *
              treeRootedIntegral w κ hκ (repTree c) ⟨0, c.size_pos⟩ q)) :=
          (hκ_meas.comp (measurable_const.prodMk measurable_id)).mul
            (hw.mul ((measurable_treeRootedIntegral hκ hw hκ_meas (repTree c)
              ⟨0, c.size_pos⟩).const_mul _))
        have heq1 : (fun q : PhasePt ↦
            ((symFactor c : ℝ≥0∞)⁻¹ * (invTwoPi * invTwoPi ^ (c.size - 1))) *
              (κ p₀ q * (w q * treeRootedIntegral w κ hκ (repTree c) ⟨0, c.size_pos⟩ q))) =
            fun q ↦ invTwoPi * (κ p₀ q * (w q *
              (((symFactor c : ℝ≥0∞)⁻¹ * invTwoPi ^ (c.size - 1)) *
                treeRootedIntegral w κ hκ (repTree c) ⟨0, c.size_pos⟩ q))) := by
          funext q; ring
        have hLHS := lintegral_const_mul (μ := volume)
          ((symFactor c : ℝ≥0∞)⁻¹ * (invTwoPi * invTwoPi ^ (c.size - 1))) hm_q
        rw [heq1] at hLHS
        exact hLHS.symm.trans (lintegral_const_mul (μ := volume) invTwoPi hm_q')
      rw [← hpull, ← ih]
      ring
  calc
    (∏ s ∈ cs.toFinset, (((cs : Multiset CanonTree).count s)! : ℝ≥0∞)⁻¹) *
        (cs.map fun c ↦ ((symFactor c : ℝ≥0∞)⁻¹)).prod *
        (cs.map fun c ↦ invTwoPi * invTwoPi ^ (c.size - 1)).prod *
        (cs.map fun c ↦ ∫⁻ q : PhasePt, κ p₀ q * (w q * treeRootedIntegral w κ hκ (repTree c)
          ⟨0, c.size_pos⟩ q)).prod
      = (∏ s ∈ cs.toFinset, (((cs : Multiset CanonTree).count s)! : ℝ≥0∞)⁻¹) *
          ((cs.map fun c ↦ ((symFactor c : ℝ≥0∞)⁻¹)).prod *
            (cs.map fun c ↦ invTwoPi * invTwoPi ^ (c.size - 1)).prod *
            (cs.map fun c ↦ ∫⁻ q : PhasePt, κ p₀ q * (w q * treeRootedIntegral w κ hκ (repTree c)
              ⟨0, c.size_pos⟩ q)).prod) := by ring
    _ = (∏ s ∈ cs.toFinset, (((cs : Multiset CanonTree).count s)! : ℝ≥0∞)⁻¹) *
          (cs.map fun c ↦ invTwoPi *
            ∫⁻ q : PhasePt, κ p₀ q * (w q * treeRootedValue w κ hκ c q)).prod := by
      rw [hcombine cs]

end ForestFactorization

end Papers.arxiv_2312_14855
