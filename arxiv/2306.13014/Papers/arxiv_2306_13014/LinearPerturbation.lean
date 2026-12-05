module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vishesh Jain, Marcus Michelen, Fan Wei,
   "The Binomial Random Graph is a Bad Inducer", arXiv:2306.13014,
   https://arxiv.org/abs/2306.13014, DOI: https://doi.org/10.1002/rsa.70067. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Data.Fin.VecNotation
public import Papers.arxiv_2306_13014.GraphonBridge
public import Papers.arxiv_2306_13014.LowEdgeSubgraphs
public import TauCeti.MeasureTheory.Constructions.UnitInterval

import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.FinCases

/-!
# Linear Perturbations Around $W_p$ and Small-Order Sharpness

This module formalizes Proposition 2.1, Example 2.5, and the $|V(F)| \le 2$ sharpness observation
of Section 1 in *The Binomial Random Graph is a Bad Inducer* (`arXiv:2306.13014`) under standard
Lean axioms (building on the cubic balanced expansion `\label{cor:local-zero}` from
`Papers.arxiv_2306_13014.LowEdgeSubgraphs`):

1. **Sharpness for $|V(F)| \le 2$**: when $|V(F)| \le 2$ and $|V(F)| \le |V(G)|$,
   $\rho(F, G) = \mathrm{rand}(F, \rho(G))$ and $I(F, p) = \mathrm{rand}(F, p)$ on $[0, 1]$.
2. **Universal linear perturbation outside at most three densities**: `universalLinearKernel`
   takes values in $[-2, 2]$, is $0$-regular (`universalLinearKernel.IsRegularOf 0`), has
   $t(K_3, \Delta) = 28 / 27$, and strictly beats $\mathrm{rand}(F, p)$ along
   $W_p \pm \delta \Delta$ outside at most three roots of `triangleBernsteinPoly`.
3. **Worked example ($P_4 \sqcup K_1$ at $p = 3 / 10$)**: for `pathFourDisjointOne`, the $K_3$
   split counts are $(0, 2, 5, 3)$, the roots in $(0, 1)$ are $\{2 / 5, 1 / 2\}$, and
   $\mathrm{rand}(F, 3 / 10) < I(F, 3 / 10)$.

## Main declarations

- `Papers.arxiv_2306_13014.inducedCopyDensity_eq_randInducedDensity_edgeDensityFin_of_card_le_two`
- `Papers.arxiv_2306_13014.maxInducedDensityAtEdgeDensity_eq_randInducedDensity_of_card_le_two`
- `Papers.arxiv_2306_13014.universalLinearKernel`,
  `Papers.arxiv_2306_13014.triangleBernsteinPoly`,
  `Papers.arxiv_2306_13014.exists_universal_linear_perturbation`,
  `Papers.arxiv_2306_13014.not_strict_ineq_at_delta_zero`
- `Papers.arxiv_2306_13014.pathFourDisjointOne`,
  `Papers.arxiv_2306_13014.setOf_mem_Ioo_expansionPoly_pathFourDisjointOne_eq_zero`,
  `Papers.arxiv_2306_13014.randInducedDensity_pathFourDisjointOne_three_tenths_lt`

## Source correspondence

- Section 1 (`main.tex`, line 167): sharpness for $|V(F)| \le 2$.
- Section 2 (`main.tex`, lines 239–243, 292–305):
  `\label{prop:three-points}`, `\label{example}`.

## Formalization notes

- In `\label{prop:three-points}` (`main.tex`, line 240,
  `arXiv:2306.13014`), $0 \le \delta \le \delta_0$ gives equality at $\delta = 0$
  (`not_strict_ineq_at_delta_zero`); `exists_universal_linear_perturbation` states
  $0 < \delta \le \delta_0$.
-/

public section

noncomputable section

open Finset Filter MeasureTheory Set SimpleGraph TauCeti.DenseGraphLimits

open scoped Polynomial Topology unitInterval

namespace Papers.arxiv_2306_13014

/-! ### 1. Sharpness of $|V(F)| \ge 3$: exactness of $\mathrm{rand}$ for $|V(F)| \le 2$ -/

section SmallOrderGraphs

private theorem inducedCopyDensity_of_isEmpty {V W : Type*} [Fintype V] [Fintype W] [IsEmpty V]
    (F : SimpleGraph V) (G : SimpleGraph W) :
    inducedCopyDensity F G = 1 := by
  have : Unique (F ↪g G) :=
    { default :=
        { toFun := isEmptyElim
          inj' := fun a ↦ isEmptyElim a
          map_rel_iff' := fun {a} ↦ isEmptyElim a }
      uniq := fun f ↦ by ext v; exact isEmptyElim v }
  rw [inducedCopyDensity_def, inducedCopyCount_def, Nat.card_unique, Fintype.card_eq_zero (α := V),
    Nat.descFactorial_zero]
  norm_num

private theorem inducedCopyDensity_subsingleton {V W : Type*} [Fintype V] [Fintype W]
    [Subsingleton V] [Nonempty V] [Nonempty W] (F : SimpleGraph V) (G : SimpleGraph W) :
    inducedCopyDensity F G = 1 := by
  let v₀ : V := Classical.arbitrary V
  have : Unique V := uniqueOfSubsingleton v₀
  have heqv : (F ↪g G) ≃ W :=
    { toFun := fun f ↦ f v₀
      invFun := fun w ↦
        { toFun := fun _ ↦ w
          inj' := fun _ _ _ ↦ Subsingleton.elim _ _
          map_rel_iff' := fun {a b} ↦ by rw [Subsingleton.elim a b]; simp }
      left_inv := fun f ↦ by ext v; rw [Subsingleton.elim v v₀]; rfl
      right_inv := fun _ ↦ rfl }
  have hcardV : Fintype.card V = 1 := Fintype.card_unique
  have hWne : (Fintype.card W : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [inducedCopyDensity_def, inducedCopyCount_def, Nat.card_congr heqv, Nat.card_eq_fintype_card,
    hcardV, Nat.descFactorial_one, div_self hWne]

private theorem inducedCopyDensity_bot_fin_two {W : Type*} [Fintype W] (G : SimpleGraph W)
    (h2W : 2 ≤ Fintype.card W) :
    inducedCopyDensity (⊥ : SimpleGraph (Fin 2)) G = 1 - edgeDensityFin G := by
  classical
  have heqv : (((⊥ : SimpleGraph (Fin 2)) ↪g G) ⊕ ((⊤ : SimpleGraph (Fin 2)) ↪g G)) ≃
      (Fin 2 ↪ W) :=
    { toFun := Sum.elim (fun f ↦ f.toEmbedding) (fun f ↦ f.toEmbedding)
      invFun := fun e ↦
        if h : G.Adj (e 0) (e 1) then
          Sum.inr
            { toEmbedding := e
              map_rel_iff' := fun {a b} ↦ by
                fin_cases a <;> fin_cases b <;> simp [h, h.symm] }
        else
          Sum.inl
            { toEmbedding := e
              map_rel_iff' := fun {a b} ↦ by
                have h' : ¬ G.Adj (e 1) (e 0) := fun hadj ↦ h hadj.symm
                fin_cases a <;> fin_cases b <;> simp [h, h'] }
      left_inv := fun s ↦ by
        rcases s with f | f
        · have hnot : ¬ G.Adj (f 0) (f 1) := by
            intro h; exact (f.map_rel_iff.mp h).elim
          simp [hnot]
        · have hadj : G.Adj (f 0) (f 1) := f.map_rel_iff.mpr (by decide)
          simp [hadj]
      right_inv := fun e ↦ by
        by_cases h : G.Adj (e 0) (e 1) <;> simp [h] }
  have hcount :
      inducedCopyCount (⊥ : SimpleGraph (Fin 2)) G +
          inducedCopyCount (⊤ : SimpleGraph (Fin 2)) G =
        (Fintype.card W).descFactorial (Fintype.card (Fin 2)) := by
    rw [inducedCopyCount_def, inducedCopyCount_def, Nat.card_eq_fintype_card,
      Nat.card_eq_fintype_card, ← Fintype.card_sum, Fintype.card_congr heqv,
      Fintype.card_embedding_eq]
  have hden_pos : 0 < (Fintype.card W).descFactorial (Fintype.card (Fin 2)) := by
    rw [Fintype.card_fin]
    exact Nat.descFactorial_pos.mpr h2W
  have hden_ne : ((Fintype.card W).descFactorial (Fintype.card (Fin 2)) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr hden_pos.ne'
  have hsum :
      inducedCopyDensity (⊥ : SimpleGraph (Fin 2)) G +
        inducedCopyDensity (⊤ : SimpleGraph (Fin 2)) G = 1 := by
    rw [inducedCopyDensity_def, inducedCopyDensity_def, ← add_div, ← Nat.cast_add, hcount,
      div_self hden_ne]
  rw [inducedCopyDensity_top_fin_two] at hsum
  linarith

private theorem inducedCopyDensity_fin_two {W : Type*} [Fintype W]
    (F' : SimpleGraph (Fin 2)) (G : SimpleGraph W) (h2W : Fintype.card (Fin 2) ≤ Fintype.card W) :
    inducedCopyDensity F' G = randInducedDensity F' (edgeDensityFin G) := by
  classical
  by_cases hadj : F'.Adj 0 1
  · have hF'_top : F' = ⊤ := by ext i j; fin_cases i <;> fin_cases j <;> simp [hadj, hadj.symm]
    subst hF'_top
    rw [inducedCopyDensity_top_fin_two, randInducedDensity_def,
      show #(⊤ : SimpleGraph (Fin 2)).edgeFinset = 1 by
        rw [SimpleGraph.card_edgeFinset_top_eq_card_choose_two]; decide,
      show (Fintype.card (Fin 2)).choose 2 = 1 by decide, Nat.sub_self, pow_one, pow_zero, mul_one]
  · have hadj' : ¬ F'.Adj 1 0 := fun h ↦ hadj h.symm
    have hF'_bot : F' = ⊥ := by ext i j; fin_cases i <;> fin_cases j <;> simp [hadj, hadj']
    subst hF'_bot
    have hbot0 : ∀ [Fintype (⊥ : SimpleGraph (Fin 2)).edgeSet],
        #(⊥ : SimpleGraph (Fin 2)).edgeFinset = 0 := fun {_} ↦
      Finset.card_eq_zero.mpr (by ext e; simp)
    rw [inducedCopyDensity_bot_fin_two G (by simpa using h2W), randInducedDensity_def]
    simp only [hbot0, show (Fintype.card (Fin 2)).choose 2 = 1 by decide,
      Nat.sub_zero, pow_zero, one_mul, pow_one]

/-- For any finite pattern graph `F` with `Fintype.card V ≤ 2` and any finite host graph `G` with
`Fintype.card V ≤ Fintype.card W`, `inducedCopyDensity F G` equals
`randInducedDensity F (edgeDensityFin G)`. -/
theorem inducedCopyDensity_eq_randInducedDensity_edgeDensityFin_of_card_le_two
    {V W : Type*} [Fintype V] [Fintype W] (F : SimpleGraph V) (G : SimpleGraph W)
    (hV : Fintype.card V ≤ 2) (hVW : Fintype.card V ≤ Fintype.card W) :
    inducedCopyDensity F G = randInducedDensity F (edgeDensityFin G) := by
  rcases Nat.lt_or_eq_of_le hV with hlt2 | hcard2
  · classical
    have hchoose : (Fintype.card V).choose 2 = 0 := Nat.choose_eq_zero_of_lt hlt2
    have hF_empty : #F.edgeFinset = 0 := by
      have hle := F.card_edgeFinset_le_card_choose_two
      omega
    have hrand : randInducedDensity F (edgeDensityFin G) = 1 := by
      rw [randInducedDensity_def, hF_empty, hchoose, Nat.sub_zero, pow_zero, pow_zero, mul_one]
    rw [hrand]
    rcases isEmpty_or_nonempty V with hV_empty | hV_nonempty
    · exact inducedCopyDensity_of_isEmpty F G
    · have : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp (Nat.lt_succ_iff.mp hlt2)
      have : Nonempty W := Fintype.card_pos_iff.mp (lt_of_lt_of_le Fintype.card_pos hVW)
      exact inducedCopyDensity_subsingleton F G
  · let e : Fin 2 ≃ V := (Fintype.equivOfCardEq (hcard2.trans (Fintype.card_fin 2).symm)).symm
    let φ : F.comap e ≃g F := { toEquiv := e, map_rel_iff' := Iff.rfl }
    rw [← inducedCopyDensity_eq_of_iso φ SimpleGraph.Iso.refl,
      ← randInducedDensity_eq_of_iso φ (edgeDensityFin G)]
    exact inducedCopyDensity_fin_two (F.comap e) G (by simpa [hcard2] using hVW)

/-- When `Fintype.card V ≤ 2` and `p ∈ [0, 1]`, `maxInducedDensityAtEdgeDensity F p` equals
`randInducedDensity F p`. -/
theorem maxInducedDensityAtEdgeDensity_eq_randInducedDensity_of_card_le_two
    {V : Type*} [Fintype V] (F : SimpleGraph V) (hV : Fintype.card V ≤ 2)
    {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    maxInducedDensityAtEdgeDensity F p = randInducedDensity F p := by
  have hset : {y : ℝ | IsAchievableInducedDensity F p y} = {randInducedDensity F p} := by
    ext y; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]; constructor
    · rw [isAchievableInducedDensity_def]; rintro ⟨n, G, hn, hedge, hind⟩
      have hev : ∀ᶠ k in atTop,
          inducedCopyDensity F (G k) = randInducedDensity F (edgeDensityFin (G k)) := by
        filter_upwards [hn.eventually_ge_atTop (Fintype.card V)] with k hk
        exact inducedCopyDensity_eq_randInducedDensity_edgeDensityFin_of_card_le_two F (G k) hV
          (by simpa using hk)
      exact tendsto_nhds_unique (hind.congr' hev)
        (((continuous_randInducedDensity F).tendsto p).comp hedge)
    · rintro rfl
      simpa [Graphon.edgeDensity_const, indHomDensity_const_unitInterval] using
        isAchievableInducedDensity_of_graphon F (Graphon.const (volume : Measure I) ⟨p, hp⟩)
  rw [maxInducedDensityAtEdgeDensity_def, hset, csSup_singleton]

end SmallOrderGraphs

/-! ### 2. Clique edge-set bijection, universal step kernel, and universal linear perturbation -/

section UniversalLinearPerturbation

/-- The pair-edge finset inside $E(K_V)$ induced by a vertex subset `T : Finset V`. -/
def cliqueEdges {V : Type*} [Fintype V] [DecidableEq V] (T : Finset V) : Finset (Sym2 V) :=
  (⊤ : SimpleGraph V).edgeFinset.filter fun e ↦ e.toFinset ⊆ T

/-- Membership in `cliqueEdges T` holds iff `e` connects two distinct vertices of `T`. -/
theorem mem_cliqueEdges_iff {V : Type*} [Fintype V] [DecidableEq V] {T : Finset V} {a b : V} :
    s(a, b) ∈ cliqueEdges T ↔ a ≠ b ∧ a ∈ T ∧ b ∈ T := by
  simp only [cliqueEdges, Finset.mem_filter, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet,
    SimpleGraph.top_adj, ne_eq, Finset.subset_iff, Sym2.mem_toFinset, Sym2.mem_iff]
  exact ⟨fun ⟨hne, h⟩ ↦ ⟨hne, h (Or.inl rfl), h (Or.inr rfl)⟩,
    fun ⟨hne, ha, hb⟩ ↦ ⟨hne, by rintro _ (rfl | rfl) <;> assumption⟩⟩

private theorem edgeSupport_cliqueEdges_of_two_le_card {V : Type*} [Fintype V] [DecidableEq V]
    {T : Finset V} (hT : 2 ≤ T.card) : edgeSupport (cliqueEdges T) = T := by
  ext v; rw [mem_edgeSupport]
  refine ⟨fun ⟨e, he, hve⟩ ↦ (Finset.mem_filter.mp he).2 (Sym2.mem_toFinset.mpr hve), fun hvT ↦ ?_⟩
  obtain ⟨w, hwT, hwv⟩ := Finset.exists_mem_ne hT v
  exact ⟨s(v, w), mem_cliqueEdges_iff.mpr ⟨hwv.symm, hvT, hwT⟩, by simp⟩

/-- The number of pair edges in `cliqueEdges T` is `T.card.choose 2`. -/
theorem card_cliqueEdges {V : Type*} [Fintype V] [DecidableEq V] (T : Finset V) :
    #(cliqueEdges T) = T.card.choose 2 := by
  have heq : cliqueEdges T =
      ((⊤ : SimpleGraph T).map (Function.Embedding.subtype _)).edgeFinset := by
    ext e; induction e using Sym2.ind with
    | _ a b =>
      rw [mem_cliqueEdges_iff, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet,
        SimpleGraph.map_adj]
      simp only [Function.Embedding.coe_subtype, SimpleGraph.top_adj, ne_eq, Subtype.ext_iff]
      exact ⟨fun ⟨hne, ha, hb⟩ ↦ ⟨⟨a, ha⟩, ⟨b, hb⟩, hne, rfl, rfl⟩,
        by rintro ⟨⟨a', ha⟩, ⟨b', hb⟩, hne, rfl, rfl⟩; exact ⟨hne, ha, hb⟩⟩
  rw [heq, SimpleGraph.edgeFinset_map, Finset.card_map,
    SimpleGraph.card_edgeFinset_top_eq_card_choose_two, Fintype.card_coe]

/-- Characterization of `subgraphEdgeSets` for any clique $K_z$ (`2 ≤ z ≤ |V|`). -/
theorem mem_subgraphEdgeSets_cliqueSubgraph_iff {V : Type*} [Fintype V] [DecidableEq V]
    (F : SimpleGraph V) [DecidableRel F.Adj] {z : ℕ} (hz : 2 ≤ z) (hzm : z ≤ Fintype.card V)
    (j : ℕ) {E : Finset (Sym2 V)} :
    E ∈ subgraphEdgeSets F (UnlabeledSubgraph.cliqueSubgraph hz hzm) j ↔
      ∃ T ∈ (Finset.univ : Finset V).powersetCard z,
        E = cliqueEdges T ∧ #(cliqueEdges T \ F.edgeFinset) = j := by
  rw [mem_subgraphEdgeSets]; constructor
  · rintro ⟨hsub, _, _, hmk, hj⟩
    let T := edgeSupport E
    have hTz : T.card = z := by
      have hv := congrArg UnlabeledSubgraph.vertexCount hmk
      rwa [UnlabeledSubgraph.vertexCount_mk, UnlabeledSubgraph.vertexCount_cliqueSubgraph,
        Fintype.card_coe] at hv
    have hEsub : E ⊆ cliqueEdges T := fun e he ↦ by
      induction e using Sym2.ind with
      | _ a b => exact mem_cliqueEdges_iff.mpr ⟨SimpleGraph.mem_edgeFinset.mp (hsub he),
          mem_edgeSupport.mpr ⟨s(a, b), he, by simp⟩, mem_edgeSupport.mpr ⟨s(a, b), he, by simp⟩⟩
    have hed := congrArg UnlabeledSubgraph.edgeCount hmk
    rw [UnlabeledSubgraph.edgeCount_mk, UnlabeledSubgraph.edgeCount_cliqueSubgraph] at hed
    have hEq : E = cliqueEdges T :=
      Finset.eq_of_subset_of_card_le hEsub (by rw [hed, card_cliqueEdges, hTz])
    exact ⟨T, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hTz⟩, hEq, hEq ▸ hj⟩
  · rintro ⟨T, hT, rfl, hj⟩
    have hTz : T.card = z := (Finset.mem_powersetCard.mp hT).2
    have hsub : cliqueEdges T ⊆ (⊤ : SimpleGraph V).edgeFinset := Finset.filter_subset _ _
    have hdiag : ∀ e ∈ cliqueEdges T, ¬ e.IsDiag :=
      fun e he ↦ SimpleGraph.not_isDiag_of_mem_edgeFinset (hsub he)
    have hne : (cliqueEdges T).Nonempty :=
      Finset.card_pos.mp (by rw [card_cliqueEdges, hTz]; exact Nat.choose_pos hz)
    refine ⟨hsub, hdiag, hne, eq_cliqueSubgraph_of_counts hz hzm ?_ ?_, hj⟩
    · rw [UnlabeledSubgraph.vertexCount_mk, Fintype.card_coe,
        edgeSupport_cliqueEdges_of_two_le_card (hTz ▸ hz), hTz]
    · rw [UnlabeledSubgraph.edgeCount_mk, card_cliqueEdges, hTz]

/-- Computable formula for `subgraphSplitCount F (cliqueSubgraph hz hzm) j` over `z`-vertex
subsets of `V`. -/
theorem subgraphSplitCount_cliqueSubgraph {V : Type*} [Fintype V] [DecidableEq V]
    (F : SimpleGraph V) [DecidableRel F.Adj] {z : ℕ} (hz : 2 ≤ z) (hzm : z ≤ Fintype.card V)
    (j : ℕ) :
    subgraphSplitCount F (UnlabeledSubgraph.cliqueSubgraph hz hzm) j =
      #(((Finset.univ : Finset V).powersetCard z).filter
        fun T ↦ #(cliqueEdges T \ F.edgeFinset) = j) := by
  rw [subgraphSplitCount_def]; symm
  refine Finset.card_bij (fun T _ ↦ cliqueEdges T)
    (fun T hT ↦ (mem_subgraphEdgeSets_cliqueSubgraph_iff F hz hzm j).mpr
      ⟨T, (Finset.mem_filter.mp hT).1, rfl, (Finset.mem_filter.mp hT).2⟩)
    (fun T₁ hT₁ T₂ hT₂ hEq ↦ ?_) (fun E hE ↦ ?_)
  · have h1 : 2 ≤ T₁.card := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hT₁).1).2 ▸ hz
    have h2 : 2 ≤ T₂.card := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hT₂).1).2 ▸ hz
    rw [← edgeSupport_cliqueEdges_of_two_le_card h1, ← edgeSupport_cliqueEdges_of_two_le_card h2,
      hEq]
  · obtain ⟨T, hT, rfl, hj⟩ := (mem_subgraphEdgeSets_cliqueSubgraph_iff F hz hzm j).mp hE
    exact ⟨T, Finset.mem_filter.mpr ⟨hT, hj⟩, rfl⟩

/-- The sum of split counts $n_j(K_z, F)$ over $0 \le j \le \binom{z}{2}$ equals
$\binom{|V|}{z}$. -/
theorem sum_subgraphSplitCount_cliqueSubgraph {V : Type*} [Fintype V] (F : SimpleGraph V)
    {z : ℕ} (hz : 2 ≤ z) (hzm : z ≤ Fintype.card V) :
    (∑ j ∈ Finset.range (z.choose 2 + 1),
      subgraphSplitCount F (UnlabeledSubgraph.cliqueSubgraph hz hzm) j) =
      (Fintype.card V).choose z := by
  classical
  simp_rw [subgraphSplitCount_cliqueSubgraph F hz hzm]
  let P := (Finset.univ : Finset V).powersetCard z
  have hdisj : Set.PairwiseDisjoint ↑(Finset.range (z.choose 2 + 1))
      (fun j ↦ P.filter fun T ↦ #(cliqueEdges T \ F.edgeFinset) = j) :=
    fun _ _ _ _ hne ↦ Finset.disjoint_left.mpr fun _ h1 h2 ↦
      hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  rw [← Finset.card_biUnion hdisj]
  have hcover : (Finset.range (z.choose 2 + 1)).biUnion
      (fun j ↦ P.filter fun T ↦ #(cliqueEdges T \ F.edgeFinset) = j) = P := by
    ext T; simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
    refine ⟨fun ⟨_, _, hTP, _⟩ ↦ hTP, fun hTP ↦ ⟨#(cliqueEdges T \ F.edgeFinset), ?_, hTP, rfl⟩⟩
    exact Nat.lt_succ_of_le ((Finset.card_le_card Finset.sdiff_subset).trans_eq
      (by rw [card_cliqueEdges, (Finset.mem_powersetCard.mp hTP).2]))
  rw [hcover, Finset.card_powersetCard, Finset.card_univ]

/-- The symmetric $3 \times 3$ array defining `universalLinearKernel`. -/
def universalLinearMatrix : Fin 3 → Fin 3 → ℝ := ![![2, -1, -1], ![-1, 1, 0], ![-1, 0, 1]]

/-- Defining formula for `universalLinearMatrix`. -/
theorem universalLinearMatrix_def :
    universalLinearMatrix = ![![2, -1, -1], ![-1, 1, 0], ![-1, 0, 1]] := (rfl)

/-- The universal $3 \times 3$ balanced step kernel on $([0, 1], \mathrm{volume})$ with block
values $\begin{bmatrix} 2 & -1 & -1 \\ -1 & 1 & 0 \\ -1 & 0 & 1 \end{bmatrix}$. -/
def universalLinearKernel : SymmKernel I (volume : Measure I) where
  toFun x y :=
    universalLinearMatrix (TauCeti.unitInterval.cellFin 3 x) (TauCeti.unitInterval.cellFin 3 y)
  symm' x y := by
    generalize TauCeti.unitInterval.cellFin 3 x = i, TauCeti.unitInterval.cellFin 3 y = j
    fin_cases i <;> fin_cases j <;> rfl
  meas' :=
    (measurable_of_countable fun q : Fin 3 × Fin 3 ↦ universalLinearMatrix q.1 q.2).comp
      ((TauCeti.unitInterval.measurable_cellFin (m := 3)).prodMap
        (TauCeti.unitInterval.measurable_cellFin (m := 3)))
  bdd' := ⟨2, fun x y ↦ by
    generalize TauCeti.unitInterval.cellFin 3 x = i, TauCeti.unitInterval.cellFin 3 y = j
    fin_cases i <;> fin_cases j <;> norm_num [universalLinearMatrix]⟩

/-- Underlying-function formula for `universalLinearKernel`. -/
theorem universalLinearKernel_def : ⇑universalLinearKernel = fun x y : I ↦
    universalLinearMatrix (TauCeti.unitInterval.cellFin 3 x)
      (TauCeti.unitInterval.cellFin 3 y) := (rfl)

/-- Evaluating `universalLinearKernel` at `(x, y)`. -/
@[simp, grind =] theorem universalLinearKernel_apply (x y : I) : universalLinearKernel x y =
    universalLinearMatrix (TauCeti.unitInterval.cellFin 3 x)
      (TauCeti.unitInterval.cellFin 3 y) := (rfl)

/-- `universalLinearKernel` takes values in `[-2, 2]`. -/
theorem isKernelBoundedBy_universalLinearKernel : IsKernelBoundedBy universalLinearKernel 2 := by
  rw [isKernelBoundedBy_iff]; intro x y; rw [universalLinearKernel_apply]
  generalize TauCeti.unitInterval.cellFin 3 x = i, TauCeti.unitInterval.cellFin 3 y = j
  fin_cases i <;> fin_cases j <;> norm_num [universalLinearMatrix]

private def universalLinearNat (a b : ℕ) : ℝ :=
  if ha : a < 3 then if hb : b < 3 then universalLinearMatrix ⟨a, ha⟩ ⟨b, hb⟩ else 0 else 0

private theorem universalLinearKernel_eq_nat (x y : I) :
    universalLinearKernel x y =
      universalLinearNat (TauCeti.unitInterval.cellIdx 3 x)
        (TauCeti.unitInterval.cellIdx 3 y) := by
  have hx := TauCeti.unitInterval.cellIdx_lt (by decide : 0 < 3) x
  have hy := TauCeti.unitInterval.cellIdx_lt (by decide : 0 < 3) y
  have hfx : TauCeti.unitInterval.cellFin 3 x = ⟨_, hx⟩ :=
    Fin.ext (TauCeti.unitInterval.coe_cellFin x)
  have hfy : TauCeti.unitInterval.cellFin 3 y = ⟨_, hy⟩ :=
    Fin.ext (TauCeti.unitInterval.coe_cellFin y)
  simp [universalLinearNat, hx, hy, hfx, hfy]

/-- Every horizontal slice of `universalLinearKernel` integrates to `0`. -/
theorem integral_universalLinearKernel_right (x : I) :
    (∫ y : I, universalLinearKernel x y ∂volume) = 0 := by
  have hmp := TauCeti.unitInterval.measurePreserving_cellFin (m := 3)
  have heq : (fun y : I ↦ universalLinearKernel x y) =
      fun y : I ↦ universalLinearMatrix (TauCeti.unitInterval.cellFin 3 x)
        (TauCeti.unitInterval.cellFin 3 y) := rfl
  rw [heq, ← integral_map hmp.measurable.aemeasurable
      (measurable_of_countable _).aestronglyMeasurable,
    hmp.map_eq, integral_fintype Integrable.of_finite]
  generalize TauCeti.unitInterval.cellFin 3 x = i
  fin_cases i <;>
    simp [Fin.sum_univ_three, ProbabilityTheory.uniformOn_univ, measureReal_def,
      universalLinearMatrix]
  norm_num

/-- `universalLinearKernel` is $0$-regular (`IsRegularOf 0`). -/
theorem isRegularOf_zero_universalLinearKernel :
    universalLinearKernel.IsRegularOf (0 : ℝ) := by
  rw [SymmKernel.isRegularOf_iff]
  exact ae_of_all _ fun x ↦ by
    rw [SymmKernel.degree_def]
    exact integral_universalLinearKernel_right x

/-- `universalLinearKernel` has mean degree `0`. -/
@[simp] theorem meanDegree_universalLinearKernel :
    universalLinearKernel.meanDegree = 0 :=
  isRegularOf_zero_universalLinearKernel.meanDegree_eq

/-- The triangle homomorphism density $t(K_3, \Delta)$ of `universalLinearKernel` is `28 / 27`. -/
theorem kernelHomDensity_top_fin_three_universalLinearKernel :
    kernelHomDensity (⊤ : SimpleGraph (Fin 3)) universalLinearKernel = 28 / 27 := by
  rw [kernelHomDensity_def]
  let f : (Fin 3 → ℕ) → ℝ := fun c ↦
    universalLinearNat (c 0) (c 1) *
      (universalLinearNat (c 0) (c 2) * universalLinearNat (c 1) (c 2))
  have hpt : (fun x : Fin 3 → I ↦
        ∏ e ∈ (⊤ : SimpleGraph (Fin 3)).edgeFinset, universalLinearKernel.edgeFactor x e) =
      fun x : Fin 3 → I ↦ f (fun v ↦ TauCeti.unitInterval.cellIdx 3 (x v)) := by
    ext x
    rw [show (⊤ : SimpleGraph (Fin 3)).edgeFinset = {s(0, 1), s(0, 2), s(1, 2)} by decide,
      Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]
    simp only [SymmKernel.edgeFactor_mk, universalLinearKernel_eq_nat, f]
  rw [hpt, TauCeti.unitInterval.integral_pi_comp_cellIdx_eq_inv_smul_sum (by decide : 0 < 3) f,
    Fintype.card_fin, smul_eq_mul]
  let eqv : (Fin 3 × Fin 3 × Fin 3) ≃ (Fin 3 → Fin 3) :=
    ⟨fun t ↦ ![t.1, t.2.1, t.2.2], fun ψ ↦ (ψ 0, ψ 1, ψ 2), fun _ ↦ rfl,
      fun ψ ↦ by ext v; fin_cases v <;> rfl⟩
  have hsum : (∑ ψ : Fin 3 → Fin 3, f (fun v ↦ (ψ v : ℕ))) =
      ∑ t : Fin 3 × Fin 3 × Fin 3,
        universalLinearMatrix t.1 t.2.1 *
          (universalLinearMatrix t.1 t.2.2 * universalLinearMatrix t.2.1 t.2.2) := by
    refine (Fintype.sum_equiv eqv _ _ fun t ↦ ?_).symm
    change universalLinearMatrix t.1 t.2.1 *
        (universalLinearMatrix t.1 t.2.2 * universalLinearMatrix t.2.1 t.2.2) =
      universalLinearNat (t.1 : ℕ) (t.2.1 : ℕ) *
        (universalLinearNat (t.1 : ℕ) (t.2.2 : ℕ) * universalLinearNat (t.2.1 : ℕ) (t.2.2 : ℕ))
    simp only [universalLinearNat, t.1.isLt, t.2.1.isLt, t.2.2.isLt, ↓reduceDIte]
  trans ((3 : ℝ) ^ 3)⁻¹ *
      ∑ t : Fin 3 × Fin 3 × Fin 3,
        universalLinearMatrix t.1 t.2.1 *
          (universalLinearMatrix t.1 t.2.2 * universalLinearMatrix t.2.1 t.2.2)
  · congr 1
    convert hsum
  · rw [Fintype.sum_prod_type]; simp_rw [Fintype.sum_prod_type]
    norm_num [Fin.sum_univ_three, universalLinearMatrix]

/-- The cubic Bernstein numerator polynomial associated to $K_3$ in `F`. -/
def triangleBernsteinPoly {V : Type*} [Fintype V] (F : SimpleGraph V)
    (hm : 3 ≤ Fintype.card V) : Polynomial ℝ :=
  ∑ j ∈ Finset.range 4, (1 - Polynomial.X) ^ (3 - j) * (-Polynomial.X) ^ j *
    Polynomial.C
      (subgraphSplitCount F (UnlabeledSubgraph.cliqueSubgraph (by decide : 2 ≤ 3) hm) j : ℝ)

/-- Defining formula for `triangleBernsteinPoly`. -/
theorem triangleBernsteinPoly_def {V : Type*} [Fintype V] (F : SimpleGraph V)
    (hm : 3 ≤ Fintype.card V) :
    triangleBernsteinPoly F hm = ∑ j ∈ Finset.range 4,
      (1 - Polynomial.X) ^ (3 - j) * (-Polynomial.X) ^ j * Polynomial.C
        (subgraphSplitCount F (UnlabeledSubgraph.cliqueSubgraph (by decide) hm) j : ℝ) := (rfl)

/-- Evaluating `triangleBernsteinPoly F hm` at `p : ℝ`. -/
theorem triangleBernsteinPoly_eval {V : Type*} [Fintype V] (F : SimpleGraph V)
    (hm : 3 ≤ Fintype.card V) (p : ℝ) :
    (triangleBernsteinPoly F hm).eval p = ∑ j ∈ Finset.range 4, (1 - p) ^ (3 - j) * (-p) ^ j *
      (subgraphSplitCount F (UnlabeledSubgraph.cliqueSubgraph (by decide) hm) j : ℝ) := by
  rw [triangleBernsteinPoly_def, ← Polynomial.coe_evalRingHom, map_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp

/-- `triangleBernsteinPoly F hm` has degree at most `3`. -/
theorem natDegree_triangleBernsteinPoly_le {V : Type*} [Fintype V] (F : SimpleGraph V)
    (hm : 3 ≤ Fintype.card V) : (triangleBernsteinPoly F hm).natDegree ≤ 3 := by
  rw [triangleBernsteinPoly_def]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun j hj ↦ ?_
  have hj3 : j ≤ 3 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  let P₁ : Polynomial ℝ := 1 - Polynomial.X
  let P₂ : Polynomial ℝ := -Polynomial.X
  let Pc : Polynomial ℝ := Polynomial.C
    (subgraphSplitCount F (UnlabeledSubgraph.cliqueSubgraph (by decide : 2 ≤ 3) hm) j : ℝ)
  have hP₁ : P₁.natDegree ≤ 1 := by
    have hsub : P₁ = 1 + (-Polynomial.X) := sub_eq_add_neg _ _
    exact hsub ▸ (Polynomial.natDegree_add_le _ _).trans (by simp)
  have hP₂ : P₂.natDegree ≤ 1 := by simp [P₂]
  have hPc : Pc.natDegree = 0 := Polynomial.natDegree_C _
  have hm1 := Polynomial.natDegree_mul_le (p := P₁ ^ (3 - j) * P₂ ^ j) (q := Pc)
  have hm2 := Polynomial.natDegree_mul_le (p := P₁ ^ (3 - j)) (q := P₂ ^ j)
  have hp1 := Polynomial.natDegree_pow_le.trans (Nat.mul_le_mul_left (3 - j) hP₁)
  have hp2 := Polynomial.natDegree_pow_le.trans (Nat.mul_le_mul_left j hP₂)
  change (P₁ ^ (3 - j) * P₂ ^ j * Pc).natDegree ≤ 3; omega

/-- Whenever `3 ≤ Fintype.card V`, `triangleBernsteinPoly F hm` is non-zero (at `X = -1`). -/
theorem triangleBernsteinPoly_ne_zero {V : Type*} [Fintype V] (F : SimpleGraph V)
    (hm : 3 ≤ Fintype.card V) : triangleBernsteinPoly F hm ≠ 0 := by
  intro h0
  have heval := congrArg (Polynomial.eval (-1 : ℝ)) h0
  rw [Polynomial.eval_zero, triangleBernsteinPoly_eval] at heval
  let K₃ := UnlabeledSubgraph.cliqueSubgraph (by decide : 2 ≤ 3) hm
  have h4 : (∑ j ∈ Finset.range 4, subgraphSplitCount F K₃ j) = (Fintype.card V).choose 3 :=
    sum_subgraphSplitCount_cliqueSubgraph F (by decide : 2 ≤ 3) hm
  have hsum_real : (0 : ℝ) < ∑ j ∈ Finset.range 4, (subgraphSplitCount F K₃ j : ℝ) := by
    rw [← Nat.cast_sum, h4]; exact_mod_cast Nat.choose_pos hm
  have hle : (∑ j ∈ Finset.range 4, (subgraphSplitCount F K₃ j : ℝ)) ≤
      ∑ j ∈ Finset.range 4,
        (1 - (-1 : ℝ)) ^ (3 - j) * (-(-1 : ℝ)) ^ j * (subgraphSplitCount F K₃ j : ℝ) := by
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ (3 - j) := one_le_pow₀ (by norm_num)
    rw [show (1 - (-1 : ℝ)) ^ (3 - j) * (-(-1 : ℝ)) ^ j = (2 : ℝ) ^ (3 - j) by norm_num]
    simpa using mul_le_mul_of_nonneg_right hpow (Nat.cast_nonneg (subgraphSplitCount F K₃ j))
  linarith

/-- For $p \in (0, 1)$, `(expansionPoly F K₃).eval p = 0` iff
`(triangleBernsteinPoly F hm).eval p = 0`. -/
theorem expansionPoly_clique_three_eval_eq_zero_iff {V : Type*} [Fintype V] (F : SimpleGraph V)
    (hm : 3 ≤ Fintype.card V) {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    (expansionPoly F (UnlabeledSubgraph.cliqueSubgraph (by decide : 2 ≤ 3) hm)).eval p = 0 ↔
      (triangleBernsteinPoly F hm).eval p = 0 := by
  classical
  let K₃ := UnlabeledSubgraph.cliqueSubgraph (by decide : 2 ≤ 3) hm
  rw [expansionPoly_eval_eq_div F K₃ hp.1.ne' hp.2.ne, show K₃.edgeCount = 3 by simp [K₃],
    ← triangleBernsteinPoly_eval F hm p, mul_eq_zero]
  have hrand_pos : 0 < randInducedDensity F p := by
    rw [randInducedDensity_def]; exact mul_pos (pow_pos hp.1 _) (pow_pos (sub_pos.mpr hp.2) _)
  have hfac_ne : randInducedDensity F p / (p * (1 - p)) ^ 3 ≠ 0 :=
    (div_pos hrand_pos (pow_pos (mul_pos hp.1 (sub_pos.mpr hp.2)) 3)).ne'
  exact ⟨fun h ↦ h.resolve_left hfac_ne, Or.inr⟩

/-- Core linear perturbation step for `universalLinearKernel` at any single density
$p \in (0, 1)$ where `(expansionPoly F K₃).eval p ≠ 0`. -/
theorem universalLinearKernel_perturbation_of_eval_ne_zero {V : Type*} [Fintype V]
    (hm : 3 ≤ Fintype.card V) (F : SimpleGraph V) {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hexp_ne : (expansionPoly F (UnlabeledSubgraph.cliqueSubgraph (by decide) hm)).eval p ≠ 0) :
    ∃ sgn : ℝ, sgn ∈ ({(-1 : ℝ), 1} : Set ℝ) ∧ ∃ δ₀ : ℝ, 0 < δ₀ ∧
      ∀ {δ : ℝ}, 0 < δ → δ ≤ δ₀ →
        ∃ hmem : ∀ x y : I,
            Graphon.const (volume : Measure I) ⟨p, Set.Ioo_subset_Icc_self hp⟩ x y +
              ((sgn * δ) • universalLinearKernel) x y ∈ Set.Icc (0 : ℝ) 1,
          (addKernel (Graphon.const (volume : Measure I) ⟨p, Set.Ioo_subset_Icc_self hp⟩)
              ((sgn * δ) • universalLinearKernel) hmem).edgeDensity = p ∧
          randInducedDensity F p < indHomDensity F
              (addKernel (Graphon.const (volume : Measure I) ⟨p, Set.Ioo_subset_Icc_self hp⟩)
                ((sgn * δ) • universalLinearKernel) hmem) := by
  let pI : I := ⟨p, Set.Ioo_subset_Icc_self hp⟩
  let K₃ := UnlabeledSubgraph.cliqueSubgraph (by decide : 2 ≤ 3) hm
  let a : ℝ := (expansionPoly F K₃).eval p *
    kernelHomDensity (⊤ : SimpleGraph (Fin 3)) universalLinearKernel
  have ha_ne : a ≠ 0 := by
    dsimp only [a]; rw [kernelHomDensity_top_fin_three_universalLinearKernel]
    exact mul_ne_zero hexp_ne (by norm_num)
  let sgn : ℝ := if 0 < a then 1 else -1
  have hsgn_mem : sgn ∈ ({(-1 : ℝ), 1} : Set ℝ) := by dsimp only [sgn]; split_ifs <;> simp
  have hsgn_abs : |sgn| = 1 := by dsimp only [sgn]; split_ifs <;> norm_num
  have hsgn_pow4 : sgn ^ 4 = 1 := by dsimp only [sgn]; split_ifs <;> norm_num
  have hsgn_cube_a : sgn ^ 3 * a = |a| := by
    dsimp only [sgn]; split_ifs with hpos
    · rw [one_pow, one_mul, abs_of_pos hpos]
    · rw [abs_of_neg (lt_of_le_of_ne (le_of_not_gt hpos) ha_ne)]; ring
  obtain ⟨C, hC0, hC⟩ :=
    abs_indHomDensity_addKernel_smul_sub_cubic_le hm F pI isRegularOf_zero_universalLinearKernel
  let δ₀ : ℝ := min (min p (1 - p) / 2) (|a| / (2 * (C + 1)))
  refine ⟨sgn, hsgn_mem, δ₀,
    lt_min (half_pos (lt_min hp.1 (sub_pos.mpr hp.2))) (div_pos (abs_pos.mpr ha_ne) (by linarith)),
    fun {δ} hδ_pos hδ_le ↦ ?_⟩
  have hbU : ∀ x y : I, |universalLinearKernel x y| ≤ 2 := fun x y ↦
    abs_le.mpr ((isKernelBoundedBy_iff _ _).mp isKernelBoundedBy_universalLinearKernel x y)
  have hmem := mem_Icc_constGraphon_add_smul (p := pI) (ε := sgn * δ) hbU
    (by rw [abs_mul, hsgn_abs, one_mul, abs_of_pos hδ_pos]
        have h1 := hδ_le.trans (min_le_left _ _); change δ * 2 ≤ min p (1 - p); linarith)
  refine ⟨hmem, ?_, ?_⟩
  · rw [edgeDensity_addKernel, Graphon.edgeDensity_const, SymmKernel.meanDegree_smul,
      meanDegree_universalLinearKernel, mul_zero, add_zero]
  · have hε1 : |sgn * δ| ≤ 1 := by
      rw [abs_mul, hsgn_abs, one_mul, abs_of_pos hδ_pos]
      linarith [(min_le_left p (1 - p)).trans hp.2.le, hδ_le.trans (min_le_left _ _)]
    have hlow := (abs_le.mp (hC (sgn * δ) hε1 hmem)).1
    have hCa : C * δ ≤ |a| / 2 := by
      have h1 := (le_div_iff₀ (by linarith)).mp (hδ_le.trans (min_le_right _ _)); nlinarith
    have hmain : (sgn * δ) ^ 3 * a - C * (sgn * δ) ^ 4 = δ ^ 3 * (|a| - C * δ) := by
      rw [show (sgn * δ) ^ 3 * a - C * (sgn * δ) ^ 4 =
          δ ^ 3 * (sgn ^ 3 * a) - C * (sgn ^ 4 * δ ^ 4) by ring, hsgn_cube_a, hsgn_pow4]; ring
    have hpos_diff : 0 < δ ^ 3 * (|a| - C * δ) :=
      mul_pos (pow_pos hδ_pos 3) (by linarith [abs_pos.mpr ha_ne])
    change randInducedDensity F (pI : ℝ) < _; linarith [hlow, hmain, hpos_diff]

/-- Existence of a universal $[-2, 2]$-valued $0$-regular kernel certifying that $W_p$ is not a
local maximizer along a linear ray for every finite graph `F` with `3 ≤ Fintype.card V` and all
but at most three densities $p \in (0, 1)$. -/
theorem exists_universal_linear_perturbation.{u} :
    ∃ Δ : SymmKernel I (volume : Measure I),
      IsKernelBoundedBy Δ 2 ∧ Δ.IsRegularOf (0 : ℝ) ∧
      ∀ (V : Type u) [Fintype V], 3 ≤ Fintype.card V → ∀ (F : SimpleGraph V),
        ∃ S : Finset ℝ, (↑S : Set ℝ) ⊆ Set.Ioo (0 : ℝ) 1 ∧ S.card ≤ 3 ∧
          ∀ {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1), p ∉ S →
            ∃ sgn : ℝ, sgn ∈ ({(-1 : ℝ), 1} : Set ℝ) ∧ ∃ δ₀ : ℝ, 0 < δ₀ ∧
              ∀ {δ : ℝ}, 0 < δ → δ ≤ δ₀ →
                ∃ hmem : ∀ x y : I,
                    Graphon.const (volume : Measure I) ⟨p, Set.Ioo_subset_Icc_self hp⟩ x y +
                      ((sgn * δ) • Δ) x y ∈ Set.Icc (0 : ℝ) 1,
                  (addKernel (Graphon.const (volume : Measure I) ⟨p, Set.Ioo_subset_Icc_self hp⟩)
                      ((sgn * δ) • Δ) hmem).edgeDensity = p ∧
                  randInducedDensity F p < indHomDensity F
                      (addKernel (Graphon.const (volume : Measure I)
                          ⟨p, Set.Ioo_subset_Icc_self hp⟩)
                        ((sgn * δ) • Δ) hmem) := by
  refine ⟨universalLinearKernel, isKernelBoundedBy_universalLinearKernel,
    isRegularOf_zero_universalLinearKernel, fun V _ hm F ↦ ?_⟩
  classical
  let P := triangleBernsteinPoly F hm
  let S : Finset ℝ := P.roots.toFinset.filter fun p ↦ 0 < p ∧ p < 1
  refine ⟨S, fun p hp ↦ (Finset.mem_filter.mp hp).2,
    (Finset.card_filter_le _ _).trans ((Multiset.toFinset_card_le P.roots).trans
      ((Polynomial.card_roots' P).trans (natDegree_triangleBernsteinPoly_le F hm))),
    fun {p} hp hpS ↦ ?_⟩
  have hP_ne : P.eval p ≠ 0 := fun h0 ↦ hpS <| Finset.mem_filter.mpr
    ⟨Multiset.mem_toFinset.mpr ((Polynomial.mem_roots (triangleBernsteinPoly_ne_zero F hm)).mpr
      h0), hp.1, hp.2⟩
  exact universalLinearKernel_perturbation_of_eval_ne_zero hm F hp
    (mt (expansionPoly_clique_three_eval_eq_zero_iff F hm hp).mp hP_ne)

/-- Boundary counterexample at $\delta = 0$: for $F = K_3$ and $p = 1 / 2$, the $\delta = 0$
perturbation equals `Graphon.const volume (1 / 2)` and achieves equality rather than strict
inequality. -/
theorem not_strict_ineq_at_delta_zero (Δ : SymmKernel I (volume : Measure I)) (sgn : ℝ) :
    ∃ hmem : ∀ x y : I,
      Graphon.const (volume : Measure I) ⟨1 / 2, by norm_num⟩ x y +
        ((sgn * (0 : ℝ)) • Δ) x y ∈ Set.Icc (0 : ℝ) 1,
      indHomDensity (⊤ : SimpleGraph (Fin 3))
          (addKernel (Graphon.const (volume : Measure I) ⟨1 / 2, by norm_num⟩)
            ((sgn * (0 : ℝ)) • Δ) hmem) =
        randInducedDensity (⊤ : SimpleGraph (Fin 3)) (1 / 2) ∧
      ¬ randInducedDensity (⊤ : SimpleGraph (Fin 3)) (1 / 2) <
          indHomDensity (⊤ : SimpleGraph (Fin 3))
            (addKernel (Graphon.const (volume : Measure I) ⟨1 / 2, by norm_num⟩)
              ((sgn * (0 : ℝ)) • Δ) hmem) := by
  have hmem : ∀ x y : I,
      Graphon.const (volume : Measure I) ⟨1 / 2, by norm_num⟩ x y +
        ((sgn * (0 : ℝ)) • Δ) x y ∈ Set.Icc (0 : ℝ) 1 :=
    fun _ _ ↦ by simp; norm_num
  have hW : addKernel (Graphon.const (volume : Measure I) ⟨1 / 2, by norm_num⟩)
        ((sgn * (0 : ℝ)) • Δ) hmem =
      Graphon.const (volume : Measure I) ⟨1 / 2, by norm_num⟩ := by ext x y; simp
  exact ⟨hmem, by rw [hW, indHomDensity_const_unitInterval],
    by rw [hW, indHomDensity_const_unitInterval]; exact lt_irrefl _⟩

end UniversalLinearPerturbation

/-! ### 3. Worked example: $P_4 \sqcup K_1$ at edge density $3 / 10$ -/

section ExamplePathFourDisjointOne

/-- The $5$-vertex simple graph consisting of the $3$-edge path `0 - 1 - 2 - 3` together with the
isolated vertex `4`. -/
def pathFourDisjointOne : SimpleGraph (Fin 5) where
  Adj u v := (u.1 + 1 = v.1 ∧ u.1 < 3) ∨ (v.1 + 1 = u.1 ∧ v.1 < 3)
  symm := ⟨fun _ _ h ↦ Or.symm h⟩
  loopless := ⟨fun _ h ↦ by omega⟩

instance instDecidableRelPathFourDisjointOneAdj : DecidableRel pathFourDisjointOne.Adj :=
  fun u v ↦ inferInstanceAs (Decidable ((u.1 + 1 = v.1 ∧ u.1 < 3) ∨ (v.1 + 1 = u.1 ∧ v.1 < 3)))

/-- Defining adjacency characterization for `pathFourDisjointOne`. -/
@[simp, grind =] theorem pathFourDisjointOne_adj (u v : Fin 5) :
    pathFourDisjointOne.Adj u v ↔
      ((u.1 + 1 = v.1 ∧ u.1 < 3) ∨ (v.1 + 1 = u.1 ∧ v.1 < 3)) := Iff.rfl

/-- The edge finset of `pathFourDisjointOne` is `{s(0, 1), s(1, 2), s(2, 3)}`. -/
theorem edgeFinset_pathFourDisjointOne :
    pathFourDisjointOne.edgeFinset = {s(0, 1), s(1, 2), s(2, 3)} := by
  ext e; induction e using Sym2.ind with | _ u v => fin_cases u <;> fin_cases v <;> decide

/-- Vertex `4` is isolated in `pathFourDisjointOne`. -/
theorem isIsolated_four_pathFourDisjointOne : pathFourDisjointOne.IsIsolated 4 := by
  intro v hv; fin_cases v <;> simp at hv

/-- Triangle split counts $n_j(K_3, P_4 \sqcup K_1)$ for $j = 0, 1, 2, 3$ equal $(0, 2, 5, 3)$. -/
theorem subgraphSplitCount_pathFourDisjointOne :
    let K₃ := UnlabeledSubgraph.cliqueSubgraph (by decide : 2 ≤ 3)
      (by decide : 3 ≤ Fintype.card (Fin 5))
    subgraphSplitCount pathFourDisjointOne K₃ 0 = 0 ∧
    subgraphSplitCount pathFourDisjointOne K₃ 1 = 2 ∧
    subgraphSplitCount pathFourDisjointOne K₃ 2 = 5 ∧
    subgraphSplitCount pathFourDisjointOne K₃ 3 = 3 := by
  dsimp only; repeat' rw [subgraphSplitCount_cliqueSubgraph]
  decide

/-- The zeros of $P_{K_3, P_4 \sqcup K_1}(p)$ in $(0, 1)$ are $\{2 / 5, 1 / 2\}$. -/
theorem setOf_mem_Ioo_expansionPoly_pathFourDisjointOne_eq_zero :
    {p ∈ Set.Ioo (0 : ℝ) 1 |
      (expansionPoly pathFourDisjointOne
        (UnlabeledSubgraph.cliqueSubgraph (by decide : 2 ≤ 3) (by decide))).eval p = 0} =
      ({(2 / 5 : ℝ), (1 / 2 : ℝ)} : Set ℝ) := by
  ext p; simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  obtain ⟨h0, h1, h2, h3⟩ := subgraphSplitCount_pathFourDisjointOne
  have hpoly (q : ℝ) :
      (triangleBernsteinPoly pathFourDisjointOne (by decide)).eval q =
        -q * (5 * q - 2) * (2 * q - 1) := by
    rw [triangleBernsteinPoly_eval]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, h0, h1, h2, h3,
      Nat.cast_zero, Nat.cast_ofNat]; ring
  constructor
  · rintro ⟨hp, hz⟩
    rw [expansionPoly_clique_three_eval_eq_zero_iff pathFourDisjointOne (by decide) hp,
      hpoly] at hz
    rcases mul_eq_zero.mp hz with ha | hb
    · rcases mul_eq_zero.mp ha with hq | h5
      exacts [absurd hq (by linarith [hp.1]), Or.inl (by linarith)]
    · exact Or.inr (by linarith)
  · rintro (rfl | rfl) <;>
    · refine ⟨by norm_num, ?_⟩
      rw [expansionPoly_clique_three_eval_eq_zero_iff pathFourDisjointOne (by decide)
        (by norm_num), hpoly]; ring

/-- Even-Zohar and Linial's question resolved negatively: for $F = P_4 \sqcup K_1$,
$\mathrm{rand}(F, 3 / 10) < I(F, 3 / 10)$. -/
theorem randInducedDensity_pathFourDisjointOne_three_tenths_lt :
    randInducedDensity pathFourDisjointOne (3 / 10) <
      maxInducedDensityAtEdgeDensity pathFourDisjointOne (3 / 10) := by
  refine randInducedDensity_lt_maxInducedDensity_of_exists_graphon pathFourDisjointOne ?_
  have hp : (3 / 10 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by norm_num
  have hne :
      (expansionPoly pathFourDisjointOne
        (UnlabeledSubgraph.cliqueSubgraph (by decide : 2 ≤ 3) (by decide))).eval (3 / 10) ≠ 0 := by
    intro h0
    have hmem : (3 / 10 : ℝ) ∈ ({(2 / 5 : ℝ), (1 / 2 : ℝ)} : Set ℝ) := by
      rw [← setOf_mem_Ioo_expansionPoly_pathFourDisjointOne_eq_zero]; exact ⟨hp, h0⟩
    norm_num at hmem
  obtain ⟨sgn, _, δ₀, hδ₀, hδ⟩ := universalLinearKernel_perturbation_of_eval_ne_zero
    (by decide : 3 ≤ Fintype.card (Fin 5)) pathFourDisjointOne hp hne
  obtain ⟨_, hedge, hlt⟩ := hδ hδ₀ le_rfl
  exact ⟨_, hedge, hlt⟩

end ExamplePathFourDisjointOne

end Papers.arxiv_2306_13014

end
