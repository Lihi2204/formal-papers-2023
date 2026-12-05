module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Muzaffar M. Rahmatullaev, Bunyod U. Abraev,
   "A new set of Gibbs measures for the SOS model on a Cayley tree", arXiv:2310.15824 (v1),
   https://arxiv.org/abs/2310.15824. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_15824.CompatibilityAndGibbs
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Convex.Deriv

import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Three-State Reduction ($m = 2$) and Analytic Properties of $f(x, \theta)$ (Lemma 1)

Formalizes the beginning of Section 2 (`\label{Res}`) of Muzaffar M. Rahmatullaev and
Bunyod U. Abraev, *"A new set of Gibbs measures for the SOS model on a Cayley tree"*
(`arXiv:2310.15824v1`), lines 151–237:

1. **Two-valued tree boundary fields (`twoStateFieldExt`, `twoValuedTreeField`,
   `twoValuedTreeField_satisfiesBoundaryEq`, `twoValuedTreeField_sgm_injective`)**: on a
   $(k + 1)$-regular Cayley tree ($m = 2$), partitioning the $k$ children $S(x)$ of each
   non-root vertex into subsets $S_a(x), S_b(x)$ ($a + b = k$) when $h^*_x = \bar{h}$ and
   $S_c(x), S_d(x)$ ($c + d = k$) when $h^*_x = \bar{l}$ reduces Equation (2) to the four-variable
   system (3)–(4) and yields distinct splitting Gibbs measures $\mu_{\bar{h}, \bar{l}}$ for
   distinct solutions $(\bar{h}, \bar{l})$ whenever both states occur outside the root.
2. **Invariant subspace $I$ and one-dimensional reduction (`sosOperatorW`, `invariantSubspaceI`,
   `sosOneDimMap`, `solvesTwoStateSystem_invariantSubspaceI_iff`)**: restricts the 4D operator
   $W$ of Equation (4) to $I = \{(h_1, h_2, l_1, l_2) \in \mathbb{R}^4 : h_1 = l_1 = 0\}$,
   reducing Equation (4) to system (6) governed by
   $f(x, \theta) = \ln \frac{e^x + 2\theta}{\theta^2 + \theta e^x + 1}$.
3. **Analytic properties of $f(x, \theta)$ (Lemma 1, `\label{L1}`)**: establishes exact first and
   second derivatives of $f(x, \theta)$, strict monotonicity for $0 < \theta < 1$ and strict
   antitonicity for $\theta > 1$, sharp asymptotic limits and bounds (ii), strict
   concavity/convexity intervals across the inflection point $x^* = \frac{1}{2}\ln(2\theta^2 + 2)$
   (iii), and an explicit witness (`lemma1_iii_sign_counterexample`) documenting the swapped
   convex/concave wording in `Abraev_B.U.tex` lines 213–214 and 233–234.

## Main declarations

- `Papers.«arxiv-2310.15824».twoValuedTreeField`
- `Papers.«arxiv-2310.15824».twoValuedTreeField_satisfiesBoundaryEq`
- `Papers.«arxiv-2310.15824».twoValuedTreeField_sgm_injective`
- `Papers.«arxiv-2310.15824».sosOperatorW`
- `Papers.«arxiv-2310.15824».sosOneDimMap`
- `Papers.«arxiv-2310.15824».strictMono_sosOneDimMap`
- `Papers.«arxiv-2310.15824».strictAnti_sosOneDimMap`
- `Papers.«arxiv-2310.15824».sosOneDimMap_bounds`
- `Papers.«arxiv-2310.15824».strictConcaveOn_sosOneDimMap_Iio`
- `Papers.«arxiv-2310.15824».strictConvexOn_sosOneDimMap_Ioi`
- `Papers.«arxiv-2310.15824».lemma1_iii_sign_counterexample`
-/

@[expose] public section

open SimpleGraph Finset Filter Topology
open scoped BigOperators

namespace Papers.arxiv_2310_15824

section TwoValuedTreeField

variable {V : Type*} {G : SimpleGraph V} [G.LocallyFinite] (hG : G.IsTree)
  {k : ℕ} (hreg : G.IsRegularOfDegree (k + 1)) (root : V)

/-- Extension of a two-component reduced vector $\bar{u} = (u_1, u_2) \in \mathbb{R}^2$ to a
three-state boundary vector $(u_1, u_2, 0) \in \mathbb{R}^3$ ($m = 2$). -/
def twoStateFieldExt (u : Fin 2 → ℝ) : SpinState 2 → ℝ :=
  Fin.lastCases 0 u

@[simp]
theorem twoStateFieldExt_last (u : Fin 2 → ℝ) :
    twoStateFieldExt u (Fin.last 2) = 0 :=
  Fin.lastCases_last

@[simp]
theorem reducedField_twoStateFieldExt (u : Fin 2 → ℝ) :
    reducedField (twoStateFieldExt u) = u := by
  funext i
  rw [reducedField_def, twoStateFieldExt, Fin.lastCases_castSucc]
  exact sub_eq_self.mpr (twoStateFieldExt_last u)

/-- System (3) for a pair of reduced vectors $\bar{h} = (h_1, h_2)$ and $\bar{l} = (l_1, l_2)$ in
$\mathbb{R}^2$ with integer branching counts $a, b, c, d$:
$$\bar{h} = a\,F(\bar{h}, 2, \theta) + b\,F(\bar{l}, 2, \theta), \qquad
\bar{l} = c\,F(\bar{h}, 2, \theta) + d\,F(\bar{l}, 2, \theta).$$ -/
def SolvesTwoStateSystem (θ : ℝ) (a b c d : ℕ) (hbar lbar : Fin 2 → ℝ) : Prop :=
  hbar = (a : ℝ) • sosStepMap 2 θ hbar + (b : ℝ) • sosStepMap 2 θ lbar ∧
    lbar = (c : ℝ) • sosStepMap 2 θ hbar + (d : ℝ) • sosStepMap 2 θ lbar

/-- Auxiliary recursive boolean assignment on vertices $x \in V$ of a $(k + 1)$-regular Cayley
tree: `true` represents $\bar{h}$ and `false` represents $\bar{l}$. At each non-root parent $p$,
its $k$ children are partitioned so that $a$ receive `true` and $b = k - a$ receive `false` when
$p$ is `true`, while $c$ receive `true` and $d = k - c$ receive `false` when $p$ is `false`. -/
noncomputable def twoValuedTreeLabelAux (a c : ℕ) (rootIsH : Bool) : ℕ → V → Bool
  | 0, _ => rootIsH
  | n + 1, x => by
    classical
    exact if x = root then rootIsH
    else
      let p := hG.treeParent root x
      if hp : x ∈ hG.childrenFinset root p then
        let e : {y : V // y ∈ hG.childrenFinset root p} ≃ Fin (hG.childrenFinset root p).card :=
          (hG.childrenFinset root p).equivFin
        let threshold := if twoValuedTreeLabelAux a c rootIsH n p then a else c
        decide ((e ⟨x, hp⟩).1 < threshold)
      else rootIsH

/-- Vertex labeling `twoValuedTreeLabel hG root a c rootIsH x` (`true` for $\bar{h}$, `false` for
$\bar{l}$), defined by recursion on `G.vertexLength root x`. -/
noncomputable def twoValuedTreeLabel (a c : ℕ) (rootIsH : Bool) (x : V) : Bool :=
  twoValuedTreeLabelAux hG root a c rootIsH (G.vertexLength root x) x

@[simp]
theorem twoValuedTreeLabel_root (a c : ℕ) (rootIsH : Bool) :
    twoValuedTreeLabel hG root a c rootIsH root = rootIsH := by
  simp [twoValuedTreeLabel, twoValuedTreeLabelAux, SimpleGraph.vertexLength_self]

theorem twoValuedTreeLabel_of_ne_root {a c : ℕ} {rootIsH : Bool} {x : V} (hx : x ≠ root) :
    twoValuedTreeLabel hG root a c rootIsH x =
      let p := hG.treeParent root x
      let e : {y : V // y ∈ hG.childrenFinset root p} ≃ Fin (hG.childrenFinset root p).card :=
        (hG.childrenFinset root p).equivFin
      let threshold := if twoValuedTreeLabel hG root a c rootIsH p then a else c
      have hp : x ∈ hG.childrenFinset root p :=
        (hG.mem_childrenFinset_iff).mpr (hG.isChild_treeParent hx)
      decide ((e ⟨x, hp⟩).1 < threshold) := by
  classical
  have hlen_pos : 0 < G.vertexLength root x := hG.vertexLength_pos_of_ne hx
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hlen_pos)
  have hchild : hG.IsChild root (hG.treeParent root x) x :=
    hG.isChild_treeParent hx
  have hp_mem : x ∈ hG.childrenFinset root (hG.treeParent root x) :=
    (hG.mem_childrenFinset_iff).mpr hchild
  have hplen : G.vertexLength root (hG.treeParent root x) = n := by
    have := hchild.vertexLength_eq
    omega
  simp only [twoValuedTreeLabel, hn, twoValuedTreeLabelAux, ite_eq_right_iff,
    dite_eq_left hp_mem, hplen]
  exact fun hxr ↦ (hx hxr).elim

theorem twoValuedTreeLabel_of_mem_childrenFinset {a c : ℕ} {rootIsH : Bool} {p y : V}
    (hy : y ∈ hG.childrenFinset root p) :
    twoValuedTreeLabel hG root a c rootIsH y =
      decide ((((hG.childrenFinset root p).equivFin ⟨y, hy⟩).1) <
        if twoValuedTreeLabel hG root a c rootIsH p then a else c) := by
  have hy_ne : y ≠ root := ((hG.mem_childrenFinset_iff).mp hy).ne_root
  have hpar : hG.treeParent root y = p :=
    hG.isAncestor_treeParent_of_isChild ((hG.mem_childrenFinset_iff).mp hy)
  rw [twoValuedTreeLabel_of_ne_root hG root hy_ne]
  rcases hpar with rfl
  rfl

theorem card_childrenFinset_filter_twoValuedTreeLabel
    {k : ℕ} (hreg : G.IsRegularOfDegree (k + 1)) {a b c d : ℕ}
    (hab : a + b = k) (hcd : c + d = k) (rootIsH : Bool) {p : V} (hp : p ≠ root) :
    ((hG.childrenFinset root p).filter
      (fun y ↦ twoValuedTreeLabel hG root a c rootIsH y = true)).card =
      if twoValuedTreeLabel hG root a c rootIsH p then a else c := by
  classical
  have hcard : (hG.childrenFinset root p).card = k :=
    hG.card_childrenFinset_ne_root hreg root hp
  let threshold := if twoValuedTreeLabel hG root a c rootIsH p then a else c
  have hthr_le : threshold ≤ (hG.childrenFinset root p).card := by
    dsimp only [threshold]
    split_ifs <;> omega
  let e : {y : V // y ∈ hG.childrenFinset root p} ≃ Fin (hG.childrenFinset root p).card :=
    (hG.childrenFinset root p).equivFin
  have hbij :
      ((hG.childrenFinset root p).filter
        (fun y ↦ twoValuedTreeLabel hG root a c rootIsH y = true)).card =
      (Finset.univ : Finset (Fin threshold)).card := by
    refine Finset.card_bij (fun j _ ↦ (e.symm (Fin.castLE hthr_le j)).1) ?_ ?_ ?_ |>.symm
    · intro j _
      have hy_mem : (e.symm (Fin.castLE hthr_le j)).1 ∈ hG.childrenFinset root p :=
        (e.symm (Fin.castLE hthr_le j)).2
      refine Finset.mem_filter.mpr ⟨hy_mem, ?_⟩
      rw [twoValuedTreeLabel_of_mem_childrenFinset hG root hy_mem]
      simp only [e, Subtype.coe_eta, Equiv.apply_symm_apply, Fin.val_castLE,
        decide_eq_true_eq]
      exact j.isLt
    · intro j₁ _ j₂ _ heq
      have hsub : e.symm (Fin.castLE hthr_le j₁) = e.symm (Fin.castLE hthr_le j₂) :=
        Subtype.ext heq
      exact Fin.castLE_injective hthr_le (e.symm.injective hsub)
    · intro y hy
      rcases Finset.mem_filter.mp hy with ⟨hyp, hlbl⟩
      rw [twoValuedTreeLabel_of_mem_childrenFinset hG root hyp] at hlbl
      simp only [decide_eq_true_eq] at hlbl
      refine ⟨⟨(e ⟨y, hyp⟩).1, hlbl⟩, Finset.mem_univ _, ?_⟩
      have hcast : Fin.castLE hthr_le ⟨(e ⟨y, hyp⟩).1, hlbl⟩ = e ⟨y, hyp⟩ :=
        Fin.ext rfl
      rw [hcast, Equiv.symm_apply_apply]
  rw [hbij, Finset.card_fin]

theorem card_childrenFinset_filter_not_twoValuedTreeLabel
    {k : ℕ} (hreg : G.IsRegularOfDegree (k + 1)) {a b c d : ℕ}
    (hab : a + b = k) (hcd : c + d = k) (rootIsH : Bool) {p : V} (hp : p ≠ root) :
    ((hG.childrenFinset root p).filter
      (fun y ↦ !(twoValuedTreeLabel hG root a c rootIsH y = true))).card =
      if twoValuedTreeLabel hG root a c rootIsH p then b else d := by
  classical
  have hcard : (hG.childrenFinset root p).card = k :=
    hG.card_childrenFinset_ne_root hreg root hp
  have hsum := Finset.card_filter_add_card_filter_not
    (fun y ↦ twoValuedTreeLabel hG root a c rootIsH y = true) (s := hG.childrenFinset root p)
  have hfilter_eq :
      (hG.childrenFinset root p).filter
        (fun y ↦ ¬twoValuedTreeLabel hG root a c rootIsH y = true) =
      (hG.childrenFinset root p).filter
        (fun y ↦ !(twoValuedTreeLabel hG root a c rootIsH y = true)) :=
    Finset.filter_congr fun y _ ↦ by simp
  rw [card_childrenFinset_filter_twoValuedTreeLabel hG root hreg hab hcd rootIsH hp,
    hfilter_eq, hcard] at hsum
  split_ifs at hsum ⊢ <;> omega

/-- Boundary field $h : V \to \mathbb{R}^3$ on a $(k + 1)$-regular Cayley tree determined by
$\bar{h}, \bar{l} \in \mathbb{R}^2$: non-root vertices take `twoStateFieldExt hbar` or
`twoStateFieldExt lbar` according to `twoValuedTreeLabel`, and the root value is set so that
Equation (2) holds at every vertex $x \in V$ (including `root`). -/
noncomputable def twoValuedTreeField (θ : ℝ) (a c : ℕ) (rootIsH : Bool)
    (hbar lbar : Fin 2 → ℝ) (x : V) : SpinState 2 → ℝ := by
  classical
  exact if x = root then
    twoStateFieldExt
      (∑ y ∈ hG.childrenFinset root root,
        sosStepMap 2 θ (if twoValuedTreeLabel hG root a c rootIsH y then hbar else lbar))
  else
    twoStateFieldExt (if twoValuedTreeLabel hG root a c rootIsH x then hbar else lbar)

theorem twoValuedTreeField_of_ne_root (θ : ℝ) (a c : ℕ) (rootIsH : Bool)
    (hbar lbar : Fin 2 → ℝ) {x : V} (hx : x ≠ root) :
    twoValuedTreeField hG root θ a c rootIsH hbar lbar x =
      twoStateFieldExt (if twoValuedTreeLabel hG root a c rootIsH x then hbar else lbar) := by
  classical
  simp [twoValuedTreeField, hx]

@[simp]
theorem twoValuedTreeField_last (θ : ℝ) (a c : ℕ) (rootIsH : Bool)
    (hbar lbar : Fin 2 → ℝ) (x : V) :
    twoValuedTreeField hG root θ a c rootIsH hbar lbar x (Fin.last 2) = 0 := by
  classical
  dsimp only [twoValuedTreeField]
  split_ifs <;> exact twoStateFieldExt_last _

theorem twoValuedTreeField_satisfiesBoundaryEq
    {k : ℕ} (hreg : G.IsRegularOfDegree (k + 1)) {θ : ℝ} {a b c d : ℕ}
    (hab : a + b = k) (hcd : c + d = k) (rootIsH : Bool)
    {hbar lbar : Fin 2 → ℝ} (hsol : SolvesTwoStateSystem θ a b c d hbar lbar) :
    SatisfiesBoundaryEq hG 2 root θ
      (twoValuedTreeField hG root θ a c rootIsH hbar lbar) := by
  classical
  have hred_ne : ∀ y : V, y ≠ root →
      reducedField (twoValuedTreeField hG root θ a c rootIsH hbar lbar y) =
        if twoValuedTreeLabel hG root a c rootIsH y then hbar else lbar := by
    intro y hy
    simp [twoValuedTreeField, hy]
  intro x
  by_cases hx : x = root
  · rw [hx]
    have hsum_eq :
        (∑ y ∈ hG.childrenFinset root root,
          sosStepMap 2 θ
            (reducedField (twoValuedTreeField hG root θ a c rootIsH hbar lbar y))) =
        ∑ y ∈ hG.childrenFinset root root,
          sosStepMap 2 θ (if twoValuedTreeLabel hG root a c rootIsH y then hbar else lbar) := by
      refine Finset.sum_congr rfl fun y hy ↦ ?_
      have hy0 : y ≠ root := ((hG.mem_childrenFinset_iff).mp hy).ne_root
      rw [hred_ne y hy0]
    simp only [twoValuedTreeField, ↓reduceIte, reducedField_twoStateFieldExt]
    exact hsum_eq.symm
  · rw [hred_ne x hx]
    have hsum_eq :
        (∑ y ∈ hG.childrenFinset root x,
          sosStepMap 2 θ
            (reducedField (twoValuedTreeField hG root θ a c rootIsH hbar lbar y))) =
        ∑ y ∈ hG.childrenFinset root x,
          sosStepMap 2 θ (if twoValuedTreeLabel hG root a c rootIsH y then hbar else lbar) := by
      refine Finset.sum_congr rfl fun y hy ↦ ?_
      have hy0 : y ≠ root := ((hG.mem_childrenFinset_iff).mp hy).ne_root
      rw [hred_ne y hy0]
    rw [hsum_eq, ← Finset.sum_filter_add_sum_filter_not (hG.childrenFinset root x)
      (fun y ↦ twoValuedTreeLabel hG root a c rootIsH y = true)]
    have hsum_true :
        (∑ y ∈ (hG.childrenFinset root x).filter
            (fun y ↦ twoValuedTreeLabel hG root a c rootIsH y = true),
          sosStepMap 2 θ (if twoValuedTreeLabel hG root a c rootIsH y then hbar else lbar)) =
        ((if twoValuedTreeLabel hG root a c rootIsH x then a else c : ℕ) : ℝ) •
          sosStepMap 2 θ hbar := by
      have hconst : ∀ y ∈ (hG.childrenFinset root x).filter
          (fun y ↦ twoValuedTreeLabel hG root a c rootIsH y = true),
          sosStepMap 2 θ (if twoValuedTreeLabel hG root a c rootIsH y then hbar else lbar) =
            sosStepMap 2 θ hbar := by
        intro y hy
        simp [(Finset.mem_filter.mp hy).2]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const,
        card_childrenFinset_filter_twoValuedTreeLabel hG root hreg hab hcd rootIsH hx]
      funext i
      simp [nsmul_eq_mul]
    have hsum_false :
        (∑ y ∈ (hG.childrenFinset root x).filter
            (fun y ↦ ¬twoValuedTreeLabel hG root a c rootIsH y = true),
          sosStepMap 2 θ (if twoValuedTreeLabel hG root a c rootIsH y then hbar else lbar)) =
        ((if twoValuedTreeLabel hG root a c rootIsH x then b else d : ℕ) : ℝ) •
          sosStepMap 2 θ lbar := by
      have hconst : ∀ y ∈ (hG.childrenFinset root x).filter
          (fun y ↦ ¬twoValuedTreeLabel hG root a c rootIsH y = true),
          sosStepMap 2 θ (if twoValuedTreeLabel hG root a c rootIsH y then hbar else lbar) =
            sosStepMap 2 θ lbar := by
        intro y hy
        have hnot : twoValuedTreeLabel hG root a c rootIsH y = false :=
          Bool.eq_false_iff.mpr (Finset.mem_filter.mp hy).2
        simp [hnot]
      have hcard_not :=
        card_childrenFinset_filter_not_twoValuedTreeLabel hG root hreg hab hcd rootIsH hx
      have hfilter_eq :
          (hG.childrenFinset root x).filter
            (fun y ↦ ¬twoValuedTreeLabel hG root a c rootIsH y = true) =
          (hG.childrenFinset root x).filter
            (fun y ↦ !(twoValuedTreeLabel hG root a c rootIsH y = true)) :=
        Finset.filter_congr fun y _ ↦ by simp
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, hfilter_eq, hcard_not]
      funext i
      simp [nsmul_eq_mul]
    rw [hsum_true, hsum_false]
    cases hlbl : twoValuedTreeLabel hG root a c rootIsH x
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact hsol.2
    · simp only [↓reduceIte]
      exact hsol.1

/-- Whenever both labels `true` ($\bar{h}$) and `false` ($\bar{l}$) appear on $V \setminus \{x^0\}$,
distinct solutions $(\bar{h}, \bar{l})$ of system (3) induce distinct splitting Gibbs measures
$\mu_{\bar{h}, \bar{l}}$. -/
theorem twoValuedTreeField_sgm_injective (J β : ℝ) (a c : ℕ) (rootIsH : Bool)
    (hxH : ∃ xH : V, xH ≠ root ∧ twoValuedTreeLabel hG root a c rootIsH xH = true)
    (hxL : ∃ xL : V, xL ≠ root ∧ twoValuedTreeLabel hG root a c rootIsH xL = false)
    {hbar₁ lbar₁ hbar₂ lbar₂ : Fin 2 → ℝ}
    (hsat₁ : SatisfiesBoundaryEq hG 2 root (Real.exp (J * β))
      (twoValuedTreeField hG root (Real.exp (J * β)) a c rootIsH hbar₁ lbar₁))
    (hsat₂ : SatisfiesBoundaryEq hG 2 root (Real.exp (J * β))
      (twoValuedTreeField hG root (Real.exp (J * β)) a c rootIsH hbar₂ lbar₂))
    (hμ : splittingGibbsMeasure hG 2 root J β
        (twoValuedTreeField hG root (Real.exp (J * β)) a c rootIsH hbar₁ lbar₁) =
      splittingGibbsMeasure hG 2 root J β
        (twoValuedTreeField hG root (Real.exp (J * β)) a c rootIsH hbar₂ lbar₂)) :
    hbar₁ = hbar₂ ∧ lbar₁ = lbar₂ := by
  have hfield_eq := splittingGibbsMeasure_injective hG 2 root J β hsat₁ hsat₂
    (twoValuedTreeField_last hG root _ a c rootIsH hbar₁ lbar₁)
    (twoValuedTreeField_last hG root _ a c rootIsH hbar₂ lbar₂) hμ
  obtain ⟨xH, hxH_ne, hxH_lbl⟩ := hxH
  obtain ⟨xL, hxL_ne, hxL_lbl⟩ := hxL
  have hH_val := congrArg reducedField (congrFun hfield_eq xH)
  have hL_val := congrArg reducedField (congrFun hfield_eq xL)
  simp only [twoValuedTreeField, hxH_ne, ↓reduceIte, hxH_lbl, reducedField_twoStateFieldExt]
    at hH_val
  simp only [twoValuedTreeField, hxL_ne, ↓reduceIte, hxL_lbl, Bool.false_eq_true,
    reducedField_twoStateFieldExt] at hL_val
  exact ⟨hH_val, hL_val⟩

/-- The splitting Gibbs measure $\mu_{h,l}$ associated to vectors $\bar{h} = (h_1, h_2)$ and
$\bar{l} = (l_1, l_2)$ in $\mathbb{R}^2$ (`Abraev_B.U.tex` line 354). -/
noncomputable def muHL (J β : ℝ) (a c : ℕ) (rootIsH : Bool) (hbar lbar : Fin 2 → ℝ) :
    MeasureTheory.Measure (FullConfig V 2) :=
  splittingGibbsMeasure hG 2 root J β
    (twoValuedTreeField hG root (Real.exp (J * β)) a c rootIsH hbar lbar)

theorem muHL_def (J β : ℝ) (a c : ℕ) (rootIsH : Bool) (hbar lbar : Fin 2 → ℝ) :
    muHL hG root J β a c rootIsH hbar lbar =
      splittingGibbsMeasure hG 2 root J β
        (twoValuedTreeField hG root (Real.exp (J * β)) a c rootIsH hbar lbar) := rfl

theorem isSplittingGibbsMeasure_muHL {k : ℕ} (hreg : G.IsRegularOfDegree (k + 1))
    (J β : ℝ) {a b c d : ℕ} (hab : a + b = k) (hcd : c + d = k) (rootIsH : Bool)
    {hbar lbar : Fin 2 → ℝ}
    (hsol : SolvesTwoStateSystem (Real.exp (J * β)) a b c d hbar lbar) :
    IsSplittingGibbsMeasure hG 2 root J β
      (twoValuedTreeField hG root (Real.exp (J * β)) a c rootIsH hbar lbar)
      (muHL hG root J β a c rootIsH hbar lbar) :=
  isSplittingGibbsMeasure_splittingGibbsMeasure hG 2 root J β _
    (twoValuedTreeField_satisfiesBoundaryEq hG root hreg hab hcd rootIsH hsol)

theorem muHL_injective {k : ℕ} (hreg : G.IsRegularOfDegree (k + 1))
    (J β : ℝ) {a b c d : ℕ} (hab : a + b = k) (hcd : c + d = k) (rootIsH : Bool)
    (hxH : ∃ xH : V, xH ≠ root ∧ twoValuedTreeLabel hG root a c rootIsH xH = true)
    (hxL : ∃ xL : V, xL ≠ root ∧ twoValuedTreeLabel hG root a c rootIsH xL = false)
    {hbar₁ lbar₁ hbar₂ lbar₂ : Fin 2 → ℝ}
    (hsol₁ : SolvesTwoStateSystem (Real.exp (J * β)) a b c d hbar₁ lbar₁)
    (hsol₂ : SolvesTwoStateSystem (Real.exp (J * β)) a b c d hbar₂ lbar₂)
    (hμ : muHL hG root J β a c rootIsH hbar₁ lbar₁ =
      muHL hG root J β a c rootIsH hbar₂ lbar₂) :
    hbar₁ = hbar₂ ∧ lbar₁ = lbar₂ :=
  twoValuedTreeField_sgm_injective hG root J β a c rootIsH hxH hxL
    (twoValuedTreeField_satisfiesBoundaryEq hG root hreg hab hcd rootIsH hsol₁)
    (twoValuedTreeField_satisfiesBoundaryEq hG root hreg hab hcd rootIsH hsol₂)
    hμ

end TwoValuedTreeField

/-! ### Four-Dimensional Operator $W$, Invariant Set $I$, and One-Dimensional Map $f(x, \theta)$ -/

section InvariantReduction

/-- The four-dimensional operator $W : \mathbb{R}^4 \to \mathbb{R}^4$ defined by the right-hand
side of Equation (4), acting on $(h_1, h_2, l_1, l_2) \in \mathbb{R}^4$. -/
noncomputable def sosOperatorW (θ : ℝ) (a b c d : ℕ) (v : ℝ × ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ × ℝ :=
  let (h₁, h₂, l₁, l₂) := v
  ( (a : ℝ) * Real.log
      ((Real.exp h₁ + θ * Real.exp h₂ + θ ^ 2) / (θ ^ 2 * Real.exp h₁ + θ * Real.exp h₂ + 1)) +
    (b : ℝ) * Real.log
      ((Real.exp l₁ + θ * Real.exp l₂ + θ ^ 2) / (θ ^ 2 * Real.exp l₁ + θ * Real.exp l₂ + 1)),
    (a : ℝ) * Real.log
      ((θ * Real.exp h₁ + Real.exp h₂ + θ) / (θ ^ 2 * Real.exp h₁ + θ * Real.exp h₂ + 1)) +
    (b : ℝ) * Real.log
      ((θ * Real.exp l₁ + Real.exp l₂ + θ) / (θ ^ 2 * Real.exp l₁ + θ * Real.exp l₂ + 1)),
    (c : ℝ) * Real.log
      ((Real.exp h₁ + θ * Real.exp h₂ + θ ^ 2) / (θ ^ 2 * Real.exp h₁ + θ * Real.exp h₂ + 1)) +
    (d : ℝ) * Real.log
      ((Real.exp l₁ + θ * Real.exp l₂ + θ ^ 2) / (θ ^ 2 * Real.exp l₁ + θ * Real.exp l₂ + 1)),
    (c : ℝ) * Real.log
      ((θ * Real.exp h₁ + Real.exp h₂ + θ) / (θ ^ 2 * Real.exp h₁ + θ * Real.exp h₂ + 1)) +
    (d : ℝ) * Real.log
      ((θ * Real.exp l₁ + Real.exp l₂ + θ) / (θ ^ 2 * Real.exp l₁ + θ * Real.exp l₂ + 1)) )

/-- Invariant set $I = \{(h_1, h_2, l_1, l_2) \in \mathbb{R}^4 : h_1 = l_1 = 0\}$. -/
def invariantSubspaceI : Set (ℝ × ℝ × ℝ × ℝ) :=
  {v | v.1 = 0 ∧ v.2.2.1 = 0}

/-- One-dimensional recursion function from Equation (5):
$$f(x, \theta) := \ln \frac{\exp(x) + 2\theta}{\theta^2 + \theta \exp(x) + 1}.$$ -/
noncomputable def sosOneDimMap (θ x : ℝ) : ℝ :=
  Real.log ((Real.exp x + 2 * θ) / (θ ^ 2 + θ * Real.exp x + 1))

theorem sosOneDimMap_def (θ x : ℝ) :
    sosOneDimMap θ x = Real.log ((Real.exp x + 2 * θ) / (θ ^ 2 + θ * Real.exp x + 1)) := rfl

theorem sosStepMap_two_zero_first (θ x : ℝ) :
    sosStepMap 2 θ (fun i : Fin 2 ↦ if i = 0 then 0 else x) 0 = 0 := by
  simp only [sosStepMap_def, Fin.sum_univ_two, Fin.val_zero, Fin.val_one, Nat.cast_zero,
    Nat.cast_one, sub_self, Int.natAbs_zero, pow_zero, Real.exp_zero, Nat.sub_zero, ↓reduceIte,
    one_ne_zero, mul_one]
  have habs : ((0 : ℤ) - 1).natAbs = 1 := rfl
  have hsub : (2 : ℕ) - 1 = 1 := rfl
  rw [habs, hsub, pow_one]
  by_cases hden : θ ^ 2 + θ * Real.exp x + 1 = 0
  · simp [hden]
  · have h1 : (1 + θ * Real.exp x + θ ^ 2) / (θ ^ 2 + θ * Real.exp x + 1) = 1 := by
      rw [div_eq_one_iff_eq hden]
      ring
    rw [h1, Real.log_one]

theorem sosStepMap_two_zero_second (θ x : ℝ) :
    sosStepMap 2 θ (fun i : Fin 2 ↦ if i = 0 then 0 else x) 1 = sosOneDimMap θ x := by
  simp only [sosStepMap_def, sosOneDimMap, Fin.sum_univ_two, Fin.val_zero, Fin.val_one,
    Nat.cast_zero, Nat.cast_one, one_ne_zero, ↓reduceIte, Real.exp_zero, mul_one, sub_self,
    Int.natAbs_zero, pow_zero, one_mul, Nat.sub_zero]
  have habs : ((1 : ℤ) - 0).natAbs = 1 := rfl
  have hsub : (2 : ℕ) - 1 = 1 := rfl
  rw [habs, hsub, pow_one]
  congr 1
  ring

/-- Invariance of $I$ under $W$: if $(h_1, h_2, l_1, l_2) \in I$, then
$W(h_1, h_2, l_1, l_2) \in I$. -/
theorem sosOperatorW_mem_invariantSubspaceI {θ : ℝ} (hθ : 0 < θ) (a b c d : ℕ)
    {v : ℝ × ℝ × ℝ × ℝ} (hv : v ∈ invariantSubspaceI) :
    sosOperatorW θ a b c d v ∈ invariantSubspaceI := by
  rcases v with ⟨h₁, h₂, l₁, l₂⟩
  rcases hv with ⟨rfl, rfl⟩
  have hd_h : θ ^ 2 + θ * Real.exp h₂ + 1 ≠ 0 := by positivity
  have hd_l : θ ^ 2 + θ * Real.exp l₂ + 1 ≠ 0 := by positivity
  have hn_h : (1 + θ * Real.exp h₂ + θ ^ 2) / (θ ^ 2 + θ * Real.exp h₂ + 1) = 1 := by
    rw [div_eq_one_iff_eq hd_h]; ring
  have hn_l : (1 + θ * Real.exp l₂ + θ ^ 2) / (θ ^ 2 + θ * Real.exp l₂ + 1) = 1 := by
    rw [div_eq_one_iff_eq hd_l]; ring
  simp [invariantSubspaceI, sosOperatorW, Real.exp_zero, hn_h, hn_l, Real.log_one]

/-- System (6) on the invariant set $I$:
$$h_2 = a\,f(h_2, \theta) + b\,f(l_2, \theta), \qquad
l_2 = c\,f(h_2, \theta) + d\,f(l_2, \theta).$$ -/
def SolvesReducedTwoStateSystem (θ : ℝ) (a b c d : ℕ) (h₂ l₂ : ℝ) : Prop :=
  h₂ = (a : ℝ) * sosOneDimMap θ h₂ + (b : ℝ) * sosOneDimMap θ l₂ ∧
    l₂ = (c : ℝ) * sosOneDimMap θ h₂ + (d : ℝ) * sosOneDimMap θ l₂

theorem solvesReducedTwoStateSystem_iff (θ : ℝ) (a b c d : ℕ) (h₂ l₂ : ℝ) :
    SolvesReducedTwoStateSystem θ a b c d h₂ l₂ ↔
      h₂ = (a : ℝ) * sosOneDimMap θ h₂ + (b : ℝ) * sosOneDimMap θ l₂ ∧
        l₂ = (c : ℝ) * sosOneDimMap θ h₂ + (d : ℝ) * sosOneDimMap θ l₂ := Iff.rfl

theorem solvesTwoStateSystem_invariantSubspaceI_iff (θ : ℝ) (a b c d : ℕ) (h₂ l₂ : ℝ) :
    SolvesTwoStateSystem θ a b c d
        (fun i : Fin 2 ↦ if i = 0 then 0 else h₂)
        (fun i : Fin 2 ↦ if i = 0 then 0 else l₂) ↔
      SolvesReducedTwoStateSystem θ a b c d h₂ l₂ := by
  constructor
  · rintro ⟨hh, hl⟩
    refine ⟨?_, ?_⟩
    · have hh1 := congrFun hh 1
      simp only [one_ne_zero, ↓reduceIte, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        sosStepMap_two_zero_second] at hh1
      exact hh1
    · have hl1 := congrFun hl 1
      simp only [one_ne_zero, ↓reduceIte, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        sosStepMap_two_zero_second] at hl1
      exact hl1
  · rintro ⟨hh, hl⟩
    refine ⟨funext fun i ↦ ?_, funext fun i ↦ ?_⟩
    · match i with
      | 0 => exact (sosStepMap_two_zero_first θ h₂).symm.trans (by
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul,
            sosStepMap_two_zero_first, mul_zero, add_zero])
      | 1 =>
          simp only [one_ne_zero, ↓reduceIte, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
            sosStepMap_two_zero_second]
          exact hh
    · match i with
      | 0 => exact (sosStepMap_two_zero_first θ l₂).symm.trans (by
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul,
            sosStepMap_two_zero_first, mul_zero, add_zero])
      | 1 =>
          simp only [one_ne_zero, ↓reduceIte, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
            sosStepMap_two_zero_second]
          exact hl

end InvariantReduction

/-! ### Analytic Properties of $f(x, \theta)$ (Lemma 1, `\label{L1}`) -/

section Lemma1

private theorem sosOneDimMap_num_pos {θ : ℝ} (hθ : 0 < θ) (x : ℝ) :
    0 < Real.exp x + 2 * θ := by positivity

private theorem sosOneDimMap_den_pos {θ : ℝ} (hθ : 0 < θ) (x : ℝ) :
    0 < θ ^ 2 + θ * Real.exp x + 1 := by positivity

theorem sosOneDimMap_eq_sub_log {θ : ℝ} (hθ : 0 < θ) (x : ℝ) :
    sosOneDimMap θ x =
      Real.log (Real.exp x + 2 * θ) - Real.log (θ ^ 2 + θ * Real.exp x + 1) :=
  Real.log_div (ne_of_gt (sosOneDimMap_num_pos hθ x)) (ne_of_gt (sosOneDimMap_den_pos hθ x))

theorem continuous_sosOneDimMap {θ : ℝ} (hθ : 0 < θ) :
    Continuous (sosOneDimMap θ) := by
  have heq : sosOneDimMap θ =
      fun x ↦ Real.log (Real.exp x + 2 * θ) - Real.log (θ ^ 2 + θ * Real.exp x + 1) :=
    funext (sosOneDimMap_eq_sub_log hθ)
  rw [heq]
  exact ((Real.continuous_exp.add continuous_const).log
      fun x ↦ ne_of_gt (sosOneDimMap_num_pos hθ x)).sub
    (((continuous_const.add (continuous_const.mul Real.continuous_exp)).add continuous_const).log
      fun x ↦ ne_of_gt (sosOneDimMap_den_pos hθ x))

/-- Explicit first derivative formula for $f(x, \theta)$:
$$f'(x, \theta) = -\frac{e^x (\theta^2 - 1)}{(e^x + 2\theta)(\theta^2 + \theta e^x + 1)}.$$ -/
noncomputable def sosOneDimDeriv (θ x : ℝ) : ℝ :=
  -(Real.exp x * (θ ^ 2 - 1)) / ((Real.exp x + 2 * θ) * (θ ^ 2 + θ * Real.exp x + 1))

theorem sosOneDimDeriv_def (θ x : ℝ) :
    sosOneDimDeriv θ x =
      -(Real.exp x * (θ ^ 2 - 1)) / ((Real.exp x + 2 * θ) * (θ ^ 2 + θ * Real.exp x + 1)) := rfl

theorem hasDerivAt_sosOneDimMap {θ : ℝ} (hθ : 0 < θ) (x : ℝ) :
    HasDerivAt (sosOneDimMap θ) (sosOneDimDeriv θ x) x := by
  have heq : sosOneDimMap θ =
      fun t ↦ Real.log (Real.exp t + 2 * θ) - Real.log (θ ^ 2 + θ * Real.exp t + 1) :=
    funext (sosOneDimMap_eq_sub_log hθ)
  rw [heq]
  have h1 : HasDerivAt (fun t ↦ Real.exp t + 2 * θ) (Real.exp x) x :=
    (Real.hasDerivAt_exp x).add_const (2 * θ)
  have h2 : HasDerivAt (fun t ↦ θ ^ 2 + θ * Real.exp t + 1) (θ * Real.exp x) x := by
    simpa using (((Real.hasDerivAt_exp x).const_mul θ).const_add (θ ^ 2)).add_const 1
  have hlog := (h1.log (ne_of_gt (sosOneDimMap_num_pos hθ x))).sub
    (h2.log (ne_of_gt (sosOneDimMap_den_pos hθ x)))
  convert hlog using 1
  have hn : Real.exp x + 2 * θ ≠ 0 := ne_of_gt (sosOneDimMap_num_pos hθ x)
  have hd : θ ^ 2 + θ * Real.exp x + 1 ≠ 0 := ne_of_gt (sosOneDimMap_den_pos hθ x)
  dsimp only [sosOneDimDeriv]
  field_simp
  ring

theorem differentiable_sosOneDimMap {θ : ℝ} (hθ : 0 < θ) :
    Differentiable ℝ (sosOneDimMap θ) :=
  fun x ↦ (hasDerivAt_sosOneDimMap hθ x).differentiableAt

theorem deriv_sosOneDimMap {θ : ℝ} (hθ : 0 < θ) (x : ℝ) :
    deriv (sosOneDimMap θ) x = sosOneDimDeriv θ x :=
  (hasDerivAt_sosOneDimMap hθ x).deriv

/-- **Lemma 1(i) (`\label{L1}`)**: $f(\cdot, \theta)$ is strictly increasing on $\mathbb{R}$ for
$0 < \theta < 1$, and strictly decreasing on $\mathbb{R}$ for $\theta > 1$. -/
theorem strictMono_sosOneDimMap {θ : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ < 1) :
    StrictMono (sosOneDimMap θ) := by
  refine strictMono_of_deriv_pos fun x ↦ ?_
  rw [deriv_sosOneDimMap hθ₀ x, sosOneDimDeriv]
  have hnum : 0 < -(Real.exp x * (θ ^ 2 - 1)) := by
    have : θ ^ 2 < 1 := by nlinarith
    have : 0 < Real.exp x := Real.exp_pos x
    nlinarith
  have hden : 0 < (Real.exp x + 2 * θ) * (θ ^ 2 + θ * Real.exp x + 1) :=
    mul_pos (sosOneDimMap_num_pos hθ₀ x) (sosOneDimMap_den_pos hθ₀ x)
  exact div_pos hnum hden

theorem strictAnti_sosOneDimMap {θ : ℝ} (hθ : 1 < θ) :
    StrictAnti (sosOneDimMap θ) := by
  have hθ₀ : 0 < θ := lt_trans zero_lt_one hθ
  refine strictAnti_of_deriv_neg fun x ↦ ?_
  rw [deriv_sosOneDimMap hθ₀ x, sosOneDimDeriv]
  have hnum : -(Real.exp x * (θ ^ 2 - 1)) < 0 := by
    have : 1 < θ ^ 2 := by nlinarith
    have : 0 < Real.exp x := Real.exp_pos x
    nlinarith
  have hden : 0 < (Real.exp x + 2 * θ) * (θ ^ 2 + θ * Real.exp x + 1) :=
    mul_pos (sosOneDimMap_num_pos hθ₀ x) (sosOneDimMap_den_pos hθ₀ x)
  exact div_neg_of_neg_of_pos hnum hden

/-- Asymptotic limits $\lim_{x \to +\infty} f(x, \theta) = \ln(1 / \theta)$ and
$\lim_{x \to -\infty} f(x, \theta) = \ln(2\theta / (\theta^2 + 1))$. -/
theorem tendsto_sosOneDimMap_atTop {θ : ℝ} (hθ : 0 < θ) :
    Tendsto (sosOneDimMap θ) atTop (𝓝 (Real.log (1 / θ))) := by
  have hratio :
      Tendsto (fun x : ℝ ↦ (Real.exp x + 2 * θ) / (θ ^ 2 + θ * Real.exp x + 1))
        atTop (𝓝 (1 / θ)) := by
    have hrew : ∀ x : ℝ,
        (Real.exp x + 2 * θ) / (θ ^ 2 + θ * Real.exp x + 1) =
          (1 + 2 * θ * Real.exp (-x)) / ((θ ^ 2 + 1) * Real.exp (-x) + θ) := by
      intro x
      have hexp : Real.exp x * Real.exp (-x) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      have hd1 : θ ^ 2 + θ * Real.exp x + 1 ≠ 0 := ne_of_gt (sosOneDimMap_den_pos hθ x)
      have hd2 : (θ ^ 2 + 1) * Real.exp (-x) + θ ≠ 0 := by positivity
      rw [div_eq_div_iff hd1 hd2]
      calc
        (Real.exp x + 2 * θ) * ((θ ^ 2 + 1) * Real.exp (-x) + θ) =
            (θ ^ 2 + 1) * (Real.exp x * Real.exp (-x)) + θ * Real.exp x +
              2 * θ * (θ ^ 2 + 1) * Real.exp (-x) + 2 * θ ^ 2 := by ring
        _ = (1 + 2 * θ * Real.exp (-x)) * (θ ^ 2 + θ * Real.exp x + 1) := by
            symm
            calc
              (1 + 2 * θ * Real.exp (-x)) * (θ ^ 2 + θ * Real.exp x + 1) =
                  (θ ^ 2 + 1) * 1 + θ * Real.exp x +
                    2 * θ * (θ ^ 2 + 1) * Real.exp (-x) +
                    2 * θ ^ 2 * (Real.exp x * Real.exp (-x)) := by ring
              _ = (θ ^ 2 + 1) * (Real.exp x * Real.exp (-x)) + θ * Real.exp x +
                    2 * θ * (θ ^ 2 + 1) * Real.exp (-x) + 2 * θ ^ 2 := by
                  rw [hexp]; ring
    simp_rw [hrew]
    have hneg : Tendsto (fun x : ℝ ↦ Real.exp (-x)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
    have hnum_lim : Tendsto (fun x : ℝ ↦ 1 + 2 * θ * Real.exp (-x)) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.add (hneg.const_mul (2 * θ))
    have hden_lim : Tendsto (fun x : ℝ ↦ (θ ^ 2 + 1) * Real.exp (-x) + θ) atTop (𝓝 θ) := by
      simpa using (hneg.const_mul (θ ^ 2 + 1)).add tendsto_const_nhds
    exact hnum_lim.div hden_lim (ne_of_gt hθ)
  exact (Real.continuousAt_log (by positivity)).tendsto.comp hratio

theorem tendsto_sosOneDimMap_atBot {θ : ℝ} (hθ : 0 < θ) :
    Tendsto (sosOneDimMap θ) atBot (𝓝 (Real.log (2 * θ / (θ ^ 2 + 1)))) := by
  have hnum_lim : Tendsto (fun x : ℝ ↦ Real.exp x + 2 * θ) atBot (𝓝 (2 * θ)) := by
    simpa using Real.tendsto_exp_atBot.add tendsto_const_nhds
  have hden_lim : Tendsto (fun x : ℝ ↦ θ ^ 2 + θ * Real.exp x + 1) atBot (𝓝 (θ ^ 2 + 1)) := by
    have : Tendsto (fun x : ℝ ↦ θ ^ 2 + θ * Real.exp x + 1) atBot (𝓝 (θ ^ 2 + θ * 0 + 1)) :=
      (tendsto_const_nhds.add (Real.tendsto_exp_atBot.const_mul θ)).add tendsto_const_nhds
    simpa [add_comm, add_left_comm] using this
  have hratio := hnum_lim.div hden_lim (by positivity)
  exact (Real.continuousAt_log (by positivity)).tendsto.comp hratio

/-- **Lemma 1(ii) (`\label{L1}`)**: sharp bounds on $f(x, \theta)$ for $\theta > 1$,
$0 < \theta < 1$, and all $\theta > 0$ ($\theta \ne 1$). -/
theorem sosOneDimMap_bounds_of_one_lt {θ : ℝ} (hθ : 1 < θ) (x : ℝ) :
    Real.log (1 / θ) < sosOneDimMap θ x ∧ sosOneDimMap θ x < Real.log (2 * θ / (θ ^ 2 + 1)) := by
  have hθ₀ : 0 < θ := lt_trans zero_lt_one hθ
  have hanti := strictAnti_sosOneDimMap hθ
  have h1 : Real.log (1 / θ) < sosOneDimMap θ x := by
    have hlim := tendsto_sosOneDimMap_atTop hθ₀
    have hle : Real.log (1 / θ) ≤ sosOneDimMap θ (x + 1) :=
      le_of_tendsto hlim (eventually_atTop.mpr ⟨x + 2, fun y hy ↦ le_of_lt (hanti (by linarith))⟩)
    exact lt_of_le_of_lt hle (hanti (by linarith : x < x + 1))
  have h2 : sosOneDimMap θ x < Real.log (2 * θ / (θ ^ 2 + 1)) := by
    have hlim := tendsto_sosOneDimMap_atBot hθ₀
    have hle : sosOneDimMap θ (x - 1) ≤ Real.log (2 * θ / (θ ^ 2 + 1)) :=
      ge_of_tendsto hlim (eventually_atBot.mpr ⟨x - 2, fun y hy ↦ le_of_lt (hanti (by linarith))⟩)
    exact lt_of_lt_of_le (hanti (by linarith : x - 1 < x)) hle
  exact ⟨h1, h2⟩

theorem sosOneDimMap_bounds_of_lt_one {θ : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ < 1) (x : ℝ) :
    Real.log (2 * θ / (θ ^ 2 + 1)) < sosOneDimMap θ x ∧ sosOneDimMap θ x < Real.log (1 / θ) := by
  have hmono := strictMono_sosOneDimMap hθ₀ hθ₁
  have h1 : Real.log (2 * θ / (θ ^ 2 + 1)) < sosOneDimMap θ x := by
    have hlim := tendsto_sosOneDimMap_atBot hθ₀
    have hle : Real.log (2 * θ / (θ ^ 2 + 1)) ≤ sosOneDimMap θ (x - 1) :=
      le_of_tendsto hlim (eventually_atBot.mpr ⟨x - 2, fun y hy ↦ le_of_lt (hmono (by linarith))⟩)
    exact lt_of_le_of_lt hle (hmono (by linarith : x - 1 < x))
  have h2 : sosOneDimMap θ x < Real.log (1 / θ) := by
    have hlim := tendsto_sosOneDimMap_atTop hθ₀
    have hle : sosOneDimMap θ (x + 1) ≤ Real.log (1 / θ) :=
      ge_of_tendsto hlim (eventually_atTop.mpr ⟨x + 2, fun y hy ↦ le_of_lt (hmono (by linarith))⟩)
    exact lt_of_lt_of_le (hmono (by linarith : x < x + 1)) hle
  exact ⟨h1, h2⟩

theorem sosOneDimMap_bounds {θ : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ ≠ 1) (x : ℝ) :
    min (Real.log (2 * θ / (θ ^ 2 + 1))) (Real.log (1 / θ)) < sosOneDimMap θ x ∧
      sosOneDimMap θ x < max (Real.log (2 * θ / (θ ^ 2 + 1))) (Real.log (1 / θ)) := by
  rcases lt_or_gt_of_ne hθ₁ with hlt | hgt
  · rcases sosOneDimMap_bounds_of_lt_one hθ₀ hlt x with ⟨ha, hb⟩
    exact ⟨lt_of_le_of_lt (min_le_left _ _) ha, lt_of_lt_of_le hb (le_max_right _ _)⟩
  · rcases sosOneDimMap_bounds_of_one_lt hgt x with ⟨ha, hb⟩
    exact ⟨lt_of_le_of_lt (min_le_right _ _) ha, lt_of_lt_of_le hb (le_max_left _ _)⟩

/-- Global uniform bound $|f(x, \theta)| \le M(\theta)$ for all $\theta > 0$ and
$x \in \mathbb{R}$. -/
theorem abs_sosOneDimMap_le {θ : ℝ} (hθ : 0 < θ) (x : ℝ) :
    |sosOneDimMap θ x| ≤
      max |Real.log (2 * θ / (θ ^ 2 + 1))| |Real.log (1 / θ)| + 1 := by
  by_cases h1 : θ = 1
  · rw [h1]
    have harg : (Real.exp x + 2 * 1) / (1 ^ 2 + 1 * Real.exp x + 1) = 1 := by
      rw [div_eq_one_iff_eq (by positivity)]
      ring
    rw [sosOneDimMap, harg, Real.log_one, abs_zero]
    positivity
  · rcases sosOneDimMap_bounds hθ h1 x with ⟨hmin, hmax⟩
    rw [abs_le]
    constructor
    · have : -(max |Real.log (2 * θ / (θ ^ 2 + 1))| |Real.log (1 / θ)|) ≤
          min (Real.log (2 * θ / (θ ^ 2 + 1))) (Real.log (1 / θ)) := by
        rcases le_total (Real.log (2 * θ / (θ ^ 2 + 1))) (Real.log (1 / θ)) with hle | hle
        · rw [min_eq_left hle]
          linarith [neg_abs_le (Real.log (2 * θ / (θ ^ 2 + 1))),
            le_max_left |Real.log (2 * θ / (θ ^ 2 + 1))| |Real.log (1 / θ)|]
        · rw [min_eq_right hle]
          linarith [neg_abs_le (Real.log (1 / θ)),
            le_max_right |Real.log (2 * θ / (θ ^ 2 + 1))| |Real.log (1 / θ)|]
      linarith
    · have : max (Real.log (2 * θ / (θ ^ 2 + 1))) (Real.log (1 / θ)) ≤
          max |Real.log (2 * θ / (θ ^ 2 + 1))| |Real.log (1 / θ)| := by
        rcases le_total (Real.log (2 * θ / (θ ^ 2 + 1))) (Real.log (1 / θ)) with hle | hle
        · rw [max_eq_right hle]
          exact le_trans (le_abs_self _) (le_max_right _ _)
        · rw [max_eq_left hle]
          exact le_trans (le_abs_self _) (le_max_left _ _)
      linarith

/-- Explicit second derivative formula for $f(x, \theta)$:
$$f''(x, \theta) = \frac{\theta(\theta^2 - 1)(e^{2x} - 2\theta^2 - 2) e^x}
{(e^x + 2\theta)^2 (\theta^2 + \theta e^x + 1)^2}.$$ -/
noncomputable def sosOneDimSecondDeriv (θ x : ℝ) : ℝ :=
  (θ * (θ ^ 2 - 1) * (Real.exp (2 * x) - 2 * θ ^ 2 - 2) * Real.exp x) /
    ((Real.exp x + 2 * θ) ^ 2 * (θ ^ 2 + θ * Real.exp x + 1) ^ 2)

theorem hasDerivAt_deriv_sosOneDimMap {θ : ℝ} (hθ : 0 < θ) (x : ℝ) :
    HasDerivAt (deriv (sosOneDimMap θ)) (sosOneDimSecondDeriv θ x) x := by
  have heq : deriv (sosOneDimMap θ) = sosOneDimDeriv θ := funext (deriv_sosOneDimMap hθ)
  rw [heq]
  unfold sosOneDimDeriv
  have hnum :
      HasDerivAt (fun t ↦ -(Real.exp t * (θ ^ 2 - 1))) (-(Real.exp x * (θ ^ 2 - 1))) x :=
    ((Real.hasDerivAt_exp x).mul_const (θ ^ 2 - 1)).neg
  have hden :
      HasDerivAt (fun t ↦ (Real.exp t + 2 * θ) * (θ ^ 2 + θ * Real.exp t + 1))
        (Real.exp x * (θ ^ 2 + θ * Real.exp x + 1) +
          (Real.exp x + 2 * θ) * (θ * Real.exp x)) x := by
    have ha : HasDerivAt (fun t ↦ Real.exp t + 2 * θ) (Real.exp x) x :=
      (Real.hasDerivAt_exp x).add_const (2 * θ)
    have hb : HasDerivAt (fun t ↦ θ ^ 2 + θ * Real.exp t + 1) (θ * Real.exp x) x := by
      simpa using (((Real.hasDerivAt_exp x).const_mul θ).const_add (θ ^ 2)).add_const 1
    exact ha.mul hb
  have hd_ne : (Real.exp x + 2 * θ) * (θ ^ 2 + θ * Real.exp x + 1) ≠ 0 :=
    mul_ne_zero (ne_of_gt (sosOneDimMap_num_pos hθ x)) (ne_of_gt (sosOneDimMap_den_pos hθ x))
  convert hnum.div hden hd_ne using 1
  have hn_ne : Real.exp x + 2 * θ ≠ 0 := ne_of_gt (sosOneDimMap_num_pos hθ x)
  have hdn_ne : θ ^ 2 + θ * Real.exp x + 1 ≠ 0 := ne_of_gt (sosOneDimMap_den_pos hθ x)
  have hexp2 : Real.exp (2 * x) = Real.exp x * Real.exp x := by
    rw [two_mul, Real.exp_add]
  dsimp only [sosOneDimSecondDeriv]
  rw [hexp2]
  field_simp
  ring

theorem deriv2_sosOneDimMap {θ : ℝ} (hθ : 0 < θ) (x : ℝ) :
    deriv (deriv (sosOneDimMap θ)) x = sosOneDimSecondDeriv θ x :=
  (hasDerivAt_deriv_sosOneDimMap hθ x).deriv

/-- Inflection point $x^* = \frac{1}{2}\ln(2\theta^2 + 2)$ of $f(\cdot, \theta)$ from
Lemma 1(iii). -/
noncomputable def sosInflectionPoint (θ : ℝ) : ℝ :=
  (1 / 2 : ℝ) * Real.log (2 * θ ^ 2 + 2)

theorem exp_two_mul_lt_iff_lt_sosInflectionPoint (θ x : ℝ) :
    Real.exp (2 * x) < 2 * θ ^ 2 + 2 ↔ x < sosInflectionPoint θ := by
  have hpos : 0 < 2 * θ ^ 2 + 2 := by positivity
  rw [← Real.log_lt_log_iff (Real.exp_pos _) hpos, Real.log_exp]
  dsimp only [sosInflectionPoint]
  constructor <;> intro h <;> linarith

theorem exp_two_mul_gt_iff_gt_sosInflectionPoint (θ x : ℝ) :
    2 * θ ^ 2 + 2 < Real.exp (2 * x) ↔ sosInflectionPoint θ < x := by
  have hpos : 0 < 2 * θ ^ 2 + 2 := by positivity
  rw [← Real.log_lt_log_iff hpos (Real.exp_pos _), Real.log_exp]
  dsimp only [sosInflectionPoint]
  constructor <;> intro h <;> linarith

/-- **Lemma 1(iii) (`\label{L1}`)**: for $\theta > 1$, $f''(x, \theta) < 0$ for
$x < x^* = \frac{1}{2}\ln(2\theta^2 + 2)$ (strictly concave on $(-\infty, x^*)$, hence on
$(0, x^*)$) and $f''(x, \theta) > 0$ for $x > x^*$ (strictly convex on $(x^*, +\infty)$). -/
theorem strictConcaveOn_sosOneDimMap_Iio {θ : ℝ} (hθ : 1 < θ) :
    StrictConcaveOn ℝ (Set.Iio (sosInflectionPoint θ)) (sosOneDimMap θ) := by
  have hθ₀ : 0 < θ := lt_trans zero_lt_one hθ
  refine strictConcaveOn_of_deriv2_neg (convex_Iio _) (continuous_sosOneDimMap hθ₀).continuousOn
    fun x hx ↦ ?_
  rw [interior_Iio] at hx
  change deriv (deriv (sosOneDimMap θ)) x < 0
  rw [deriv2_sosOneDimMap hθ₀ x, sosOneDimSecondDeriv]
  have hlt : Real.exp (2 * x) < 2 * θ ^ 2 + 2 :=
    (exp_two_mul_lt_iff_lt_sosInflectionPoint θ x).mpr hx
  have hnum : θ * (θ ^ 2 - 1) * (Real.exp (2 * x) - 2 * θ ^ 2 - 2) * Real.exp x < 0 := by
    have h1 : 0 < θ * (θ ^ 2 - 1) := by nlinarith
    have h2 : Real.exp (2 * x) - 2 * θ ^ 2 - 2 < 0 := by linarith
    have h3 : 0 < Real.exp x := Real.exp_pos x
    exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg h1 h2) h3
  have hden : 0 < (Real.exp x + 2 * θ) ^ 2 * (θ ^ 2 + θ * Real.exp x + 1) ^ 2 := by positivity
  exact div_neg_of_neg_of_pos hnum hden

theorem strictConvexOn_sosOneDimMap_Ioi {θ : ℝ} (hθ : 1 < θ) :
    StrictConvexOn ℝ (Set.Ioi (sosInflectionPoint θ)) (sosOneDimMap θ) := by
  have hθ₀ : 0 < θ := lt_trans zero_lt_one hθ
  refine strictConvexOn_of_deriv2_pos (convex_Ioi _) (continuous_sosOneDimMap hθ₀).continuousOn
    fun x hx ↦ ?_
  rw [interior_Ioi] at hx
  change 0 < deriv (deriv (sosOneDimMap θ)) x
  rw [deriv2_sosOneDimMap hθ₀ x, sosOneDimSecondDeriv]
  have hgt : 2 * θ ^ 2 + 2 < Real.exp (2 * x) :=
    (exp_two_mul_gt_iff_gt_sosInflectionPoint θ x).mpr hx
  have hnum : 0 < θ * (θ ^ 2 - 1) * (Real.exp (2 * x) - 2 * θ ^ 2 - 2) * Real.exp x := by
    have h1 : 0 < θ * (θ ^ 2 - 1) := by nlinarith
    have h2 : 0 < Real.exp (2 * x) - 2 * θ ^ 2 - 2 := by linarith
    have h3 : 0 < Real.exp x := Real.exp_pos x
    positivity
  have hden : 0 < (Real.exp x + 2 * θ) ^ 2 * (θ ^ 2 + θ * Real.exp x + 1) ^ 2 := by positivity
  exact div_pos hnum hden

/-- **Lemma 1(iii) (`\label{L1}`)**: for $0 < \theta < 1$, $f''(x, \theta) > 0$ for $x < x^*$
(strictly convex on $(-\infty, x^*)$, hence on $(0, x^*)$) and $f''(x, \theta) < 0$ for
$x > x^*$ (strictly concave on $(x^*, +\infty)$). -/
theorem strictConvexOn_sosOneDimMap_Iio {θ : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ < 1) :
    StrictConvexOn ℝ (Set.Iio (sosInflectionPoint θ)) (sosOneDimMap θ) := by
  refine strictConvexOn_of_deriv2_pos (convex_Iio _) (continuous_sosOneDimMap hθ₀).continuousOn
    fun x hx ↦ ?_
  rw [interior_Iio] at hx
  change 0 < deriv (deriv (sosOneDimMap θ)) x
  rw [deriv2_sosOneDimMap hθ₀ x, sosOneDimSecondDeriv]
  have hlt : Real.exp (2 * x) < 2 * θ ^ 2 + 2 :=
    (exp_two_mul_lt_iff_lt_sosInflectionPoint θ x).mpr hx
  have hnum : 0 < θ * (θ ^ 2 - 1) * (Real.exp (2 * x) - 2 * θ ^ 2 - 2) * Real.exp x := by
    have h1 : θ * (θ ^ 2 - 1) < 0 := by nlinarith
    have h2 : Real.exp (2 * x) - 2 * θ ^ 2 - 2 < 0 := by linarith
    have h3 : 0 < Real.exp x := Real.exp_pos x
    exact mul_pos (mul_pos_of_neg_of_neg h1 h2) h3
  have hden : 0 < (Real.exp x + 2 * θ) ^ 2 * (θ ^ 2 + θ * Real.exp x + 1) ^ 2 := by positivity
  exact div_pos hnum hden

theorem strictConcaveOn_sosOneDimMap_Ioi {θ : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ < 1) :
    StrictConcaveOn ℝ (Set.Ioi (sosInflectionPoint θ)) (sosOneDimMap θ) := by
  refine strictConcaveOn_of_deriv2_neg (convex_Ioi _) (continuous_sosOneDimMap hθ₀).continuousOn
    fun x hx ↦ ?_
  rw [interior_Ioi] at hx
  change deriv (deriv (sosOneDimMap θ)) x < 0
  rw [deriv2_sosOneDimMap hθ₀ x, sosOneDimSecondDeriv]
  have hgt : 2 * θ ^ 2 + 2 < Real.exp (2 * x) :=
    (exp_two_mul_gt_iff_gt_sosInflectionPoint θ x).mpr hx
  have hnum : θ * (θ ^ 2 - 1) * (Real.exp (2 * x) - 2 * θ ^ 2 - 2) * Real.exp x < 0 := by
    have h1 : θ * (θ ^ 2 - 1) < 0 := by nlinarith
    have h2 : 0 < Real.exp (2 * x) - 2 * θ ^ 2 - 2 := by linarith
    have h3 : 0 < Real.exp x := Real.exp_pos x
    exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos h1 h2) h3
  have hden : 0 < (Real.exp x + 2 * θ) ^ 2 * (θ ^ 2 + θ * Real.exp x + 1) ^ 2 := by positivity
  exact div_neg_of_neg_of_pos hnum hden

/-- Concrete witness documenting the concavity/convexity sign swap in Lemma 1(iii)
(`Abraev_B.U.tex` lines 213–214 and 233–234): at $\theta = 2 > 1$ and $x = 1/2 \in (0, x^*)$
(where $x^* = \frac{1}{2}\ln 10 > 1$), we have $e^{2x} = e < 10 = 2\theta^2 + 2$ and hence
$f''(1/2, 2) < 0$ (strictly concave, rather than $f''(x) > 0$). -/
theorem lemma1_iii_sign_counterexample :
    (0 : ℝ) < (1 / 2 : ℝ) ∧ (1 / 2 : ℝ) < sosInflectionPoint 2 ∧
      deriv (deriv (sosOneDimMap 2)) (1 / 2 : ℝ) < 0 := by
  have hexp_lt : Real.exp 1 < 3 := by
    have hb := Real.exp_bound (x := 1) (by norm_num) (n := 4) (by norm_num)
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial,
      one_pow, abs_one] at hb
    rw [abs_le] at hb
    norm_num at hb
    linarith [hb.2]
  refine ⟨by norm_num, ?_, ?_⟩
  · have hlt : Real.exp (2 * (1 / 2 : ℝ)) < 2 * (2 : ℝ) ^ 2 + 2 := by
      have hexp1 : Real.exp (2 * (1 / 2 : ℝ)) = Real.exp 1 := by norm_num
      rw [hexp1]
      linarith
    exact (exp_two_mul_lt_iff_lt_sosInflectionPoint 2 (1 / 2 : ℝ)).mp hlt
  · rw [deriv2_sosOneDimMap (by norm_num : (0 : ℝ) < 2) (1 / 2 : ℝ), sosOneDimSecondDeriv]
    have hexp1 : Real.exp (2 * (1 / 2 : ℝ)) = Real.exp 1 := by norm_num
    have hnum : (2 : ℝ) * ((2 : ℝ) ^ 2 - 1) * (Real.exp (2 * (1 / 2 : ℝ)) - 2 * 2 ^ 2 - 2) *
        Real.exp (1 / 2 : ℝ) < 0 := by
      rw [hexp1]
      have h1 : Real.exp 1 - 10 < 0 := by linarith
      have h2 : 0 < Real.exp (1 / 2 : ℝ) := Real.exp_pos _
      nlinarith
    have hden :
        0 < (Real.exp (1 / 2 : ℝ) + 2 * 2) ^ 2 * (2 ^ 2 + 2 * Real.exp (1 / 2 : ℝ) + 1) ^ 2 := by
      positivity
    exact div_neg_of_neg_of_pos hnum hden

end Lemma1

end Papers.arxiv_2310_15824
