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

public import TauCeti.Combinatorics.DenseGraphLimits.HomDensity.Finite
public import PaperLib.Combinatorics.DenseGraphLimits.GraphonFunctionals
public import PaperLib.Combinatorics.DenseGraphLimits.InducedDensity
public import PaperLib.Combinatorics.DenseGraphLimits.KernelOperations
public import Mathlib.MeasureTheory.Constructions.UnitInterval

/-!
# Core Definitions for arXiv:2306.13014

Thin core definitions spine for *The Binomial Random Graph is a Bad Inducer* (`arXiv:2306.13014`).

## Main declarations

- `Papers.arxiv_2306_13014.inducedCopyCount`, `Papers.arxiv_2306_13014.edgeDensityFin`,
  `Papers.arxiv_2306_13014.inducedCopyDensity`,
  `Papers.arxiv_2306_13014.IsAchievableInducedDensity`,
  `Papers.arxiv_2306_13014.maxInducedDensityAtEdgeDensity`,
  `Papers.arxiv_2306_13014.randInducedDensity`: finite copy counts, edge and induced densities,
  $I(F, p)$, and $\mathrm{rand}(F, p)$.
- `Papers.arxiv_2306_13014.IsKernelBoundedBy`, `Papers.arxiv_2306_13014.addKernel`,
  `Papers.arxiv_2306_13014.mem_Icc_const_add_of_le_min`: bounded kernel perturbations.
- `Papers.arxiv_2306_13014.edgeSupport`, `Papers.arxiv_2306_13014.supportGraph`,
  `Papers.arxiv_2306_13014.UnlabeledSubgraph`: non-empty unlabeled subgraphs of $K_V$.

## Source correspondence

- Section 1 (`main.tex`, lines 151–159, 176–202):
  $\rho(G)$, $N(F, G)$, $\rho(F, G)$, $I(F, p)$, $\mathrm{rand}(F, p)$, $W_p + \Delta$.
- Section 2 (`main.tex`, lines 259–289):
  `edgeSupport`, `supportGraph`, `UnlabeledSubgraph`.

## Formalization notes

None.
-/

public section

noncomputable section

open Finset Filter MeasureTheory Set SimpleGraph TauCeti.DenseGraphLimits
open scoped Topology unitInterval

namespace Papers.arxiv_2306_13014

section FiniteGraphs
variable {V W V' W' : Type*}

/-- The **number of labelled induced copies** $N(F, G)$ of `F` in `G`. -/
def inducedCopyCount (F : SimpleGraph V) (G : SimpleGraph W) : ℕ := Nat.card (F ↪g G)
/-- Defining formula for `inducedCopyCount`. -/
theorem inducedCopyCount_def (F : SimpleGraph V) (G : SimpleGraph W) :
    inducedCopyCount F G = Nat.card (F ↪g G) := (rfl)
/-- Graph isomorphisms in either argument preserve `inducedCopyCount`. -/
theorem inducedCopyCount_eq_of_iso {F₁ : SimpleGraph V} {F₂ : SimpleGraph V'}
    {G₁ : SimpleGraph W} {G₂ : SimpleGraph W'} (φ : F₁ ≃g F₂) (ψ : G₁ ≃g G₂) :
    inducedCopyCount F₁ G₁ = inducedCopyCount F₂ G₂ :=
  Nat.card_congr
    { toFun := fun f ↦ ψ.toEmbedding.comp (f.comp φ.symm.toEmbedding)
      invFun := fun g ↦ ψ.symm.toEmbedding.comp (g.comp φ.toEmbedding)
      left_inv := fun f ↦ by ext v; simp
      right_inv := fun g ↦ by ext v; simp }
private theorem card_edgeFinset_eq_natCard {U : Type*} (G : SimpleGraph U) [Fintype G.edgeSet] :
    #G.edgeFinset = Nat.card G.edgeSet := by
  rw [G.edgeFinset_card, Nat.card_eq_fintype_card]

/-- The **edge density** of a finite simple graph `G` on vertex type `W`:
$|E(G)| / \binom{|W|}{2}$ (taking value `0` when $|W| \le 1$ by real division by zero). -/
def edgeDensityFin [Fintype W] (G : SimpleGraph W) : ℝ := by
  classical
  exact (#G.edgeFinset : ℝ) / ((Fintype.card W).choose 2 : ℝ)

/-- Defining formula for `edgeDensityFin`. -/
theorem edgeDensityFin_def [Fintype W] (G : SimpleGraph W) [DecidableRel G.Adj] :
    edgeDensityFin G = (#G.edgeFinset : ℝ) / ((Fintype.card W).choose 2 : ℝ) := by
  dsimp only [edgeDensityFin]
  rw [card_edgeFinset_eq_natCard, card_edgeFinset_eq_natCard]

/-- The edge density of a finite graph is nonnegative. -/
theorem edgeDensityFin_nonneg [Fintype W] (G : SimpleGraph W) : 0 ≤ edgeDensityFin G := by
  classical
  rw [edgeDensityFin_def]
  positivity

/-- The edge density of a finite graph is at most `1`. -/
theorem edgeDensityFin_le_one [Fintype W] (G : SimpleGraph W) : edgeDensityFin G ≤ 1 := by
  classical
  rw [edgeDensityFin_def]
  exact div_le_one_of_le₀ (Nat.cast_le.mpr G.card_edgeFinset_le_card_choose_two)
    (Nat.cast_nonneg _)

/-- Finite edge density equals the injective homomorphism density of $K_2$. -/
theorem edgeDensityFin_eq_injHomDensity_top_fin_two [Fintype W] (G : SimpleGraph W) :
    edgeDensityFin G = injHomDensity (⊤ : SimpleGraph (Fin 2)) G := by
  classical
  rw [edgeDensityFin_def, TauCeti.DenseGraphLimits.injHomDensity_top_fin_two]

/-- Graph isomorphisms preserve `edgeDensityFin`. -/
theorem edgeDensityFin_eq_of_iso [Fintype W] [Fintype W'] {G₁ : SimpleGraph W}
    {G₂ : SimpleGraph W'} (φ : G₁ ≃g G₂) : edgeDensityFin G₁ = edgeDensityFin G₂ := by
  classical
  rw [edgeDensityFin_def, edgeDensityFin_def, Fintype.card_congr φ.toEquiv,
    G₁.edgeFinset_card, G₂.edgeFinset_card, Fintype.card_congr φ.mapEdgeSet]

/-- The **induced copy density** $\rho(F, G) = N(F, G) / (|W|)_{|V|}$ of a finite simple graph
`F` in a finite simple graph `G`. -/
def inducedCopyDensity [Fintype V] [Fintype W] (F : SimpleGraph V) (G : SimpleGraph W) : ℝ :=
  (inducedCopyCount F G : ℝ) / ((Fintype.card W).descFactorial (Fintype.card V) : ℝ)

/-- Defining formula for `inducedCopyDensity`. -/
theorem inducedCopyDensity_def [Fintype V] [Fintype W] (F : SimpleGraph V) (G : SimpleGraph W) :
    inducedCopyDensity F G =
      (inducedCopyCount F G : ℝ) / ((Fintype.card W).descFactorial (Fintype.card V) : ℝ) :=
  (rfl)

/-- The induced copy density is nonnegative. -/
theorem inducedCopyDensity_nonneg [Fintype V] [Fintype W] (F : SimpleGraph V) (G : SimpleGraph W) :
    0 ≤ inducedCopyDensity F G := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-- Every graph embedding `F ↪g G` has an underlying vertex embedding `V ↪ W`, so
`inducedCopyCount F G ≤ (Fintype.card W).descFactorial (Fintype.card V)`. -/
theorem inducedCopyCount_le_descFactorial [Fintype V] [Fintype W] (F : SimpleGraph V)
    (G : SimpleGraph W) :
    inducedCopyCount F G ≤ (Fintype.card W).descFactorial (Fintype.card V) := by
  classical
  refine (Nat.card_le_card_of_injective (fun f : F ↪g G ↦ f.toEmbedding) fun f g h ↦ ?_).trans_eq
    (by rw [Nat.card_eq_fintype_card, Fintype.card_embedding_eq])
  ext v; exact DFunLike.congr_fun h v

/-- The induced copy density is at most `1`. -/
theorem inducedCopyDensity_le_one [Fintype V] [Fintype W] (F : SimpleGraph V) (G : SimpleGraph W) :
    inducedCopyDensity F G ≤ 1 :=
  div_le_one_of_le₀ (Nat.cast_le.mpr (inducedCopyCount_le_descFactorial F G)) (Nat.cast_nonneg _)

/-- Graph isomorphisms in either argument preserve `inducedCopyDensity`. -/
theorem inducedCopyDensity_eq_of_iso [Fintype V] [Fintype W] [Fintype V'] [Fintype W']
    {F₁ : SimpleGraph V} {F₂ : SimpleGraph V'} {G₁ : SimpleGraph W} {G₂ : SimpleGraph W'}
    (φ : F₁ ≃g F₂) (ψ : G₁ ≃g G₂) :
    inducedCopyDensity F₁ G₁ = inducedCopyDensity F₂ G₂ := by
  rw [inducedCopyDensity_def, inducedCopyDensity_def, inducedCopyCount_eq_of_iso φ ψ,
    Fintype.card_congr φ.toEquiv, Fintype.card_congr ψ.toEquiv]

/-- An induced density `y` is **achievable at edge density** `p` for `F` via finite graphs. -/
def IsAchievableInducedDensity [Fintype V] (F : SimpleGraph V) (p y : ℝ) : Prop :=
  ∃ (n : ℕ → ℕ) (G : ∀ k, SimpleGraph (Fin (n k))),
    Tendsto n atTop atTop ∧ Tendsto (fun k ↦ edgeDensityFin (G k)) atTop (𝓝 p) ∧
    Tendsto (fun k ↦ inducedCopyDensity F (G k)) atTop (𝓝 y)
/-- Defining equation for `IsAchievableInducedDensity`. -/
theorem isAchievableInducedDensity_def [Fintype V] (F : SimpleGraph V) (p y : ℝ) :
    IsAchievableInducedDensity F p y =
      (∃ (n : ℕ → ℕ) (G : ∀ k, SimpleGraph (Fin (n k))),
        Tendsto n atTop atTop ∧ Tendsto (fun k ↦ edgeDensityFin (G k)) atTop (𝓝 p) ∧
        Tendsto (fun k ↦ inducedCopyDensity F (G k)) atTop (𝓝 y)) := (rfl)
/-- The **maximum achievable induced `F`-density at edge density `p`**, $I(F, p)$. -/
def maxInducedDensityAtEdgeDensity [Fintype V] (F : SimpleGraph V) (p : ℝ) : ℝ :=
  sSup {y : ℝ | IsAchievableInducedDensity F p y}
/-- Defining formula for `maxInducedDensityAtEdgeDensity`. -/
theorem maxInducedDensityAtEdgeDensity_def [Fintype V] (F : SimpleGraph V) (p : ℝ) :
    maxInducedDensityAtEdgeDensity F p = sSup {y : ℝ | IsAchievableInducedDensity F p y} := (rfl)
/-- The **binomial random induced `F`-density benchmark** $\mathrm{rand}(F, p)$. -/
def randInducedDensity [Fintype V] (F : SimpleGraph V) (p : ℝ) : ℝ := by
  classical exact p ^ #F.edgeFinset * (1 - p) ^ ((Fintype.card V).choose 2 - #F.edgeFinset)
/-- Defining formula for `randInducedDensity`. -/
theorem randInducedDensity_def [Fintype V] (F : SimpleGraph V) [DecidableRel F.Adj] (p : ℝ) :
    randInducedDensity F p =
      p ^ #F.edgeFinset * (1 - p) ^ ((Fintype.card V).choose 2 - #F.edgeFinset) := by
  dsimp only [randInducedDensity]
  convert rfl
/-- For $p \in [0, 1]$, `randInducedDensity F p` is nonnegative. -/
theorem randInducedDensity_nonneg [Fintype V] (F : SimpleGraph V) {p : ℝ}
    (hp : p ∈ Set.Icc (0 : ℝ) 1) : 0 ≤ randInducedDensity F p := by
  classical rw [randInducedDensity_def]
  exact mul_nonneg (pow_nonneg hp.1 _) (pow_nonneg (sub_nonneg.mpr hp.2) _)
/-- For $p \in [0, 1]$, `randInducedDensity F p` is at most `1`. -/
theorem randInducedDensity_le_one [Fintype V] (F : SimpleGraph V) {p : ℝ}
    (hp : p ∈ Set.Icc (0 : ℝ) 1) : randInducedDensity F p ≤ 1 := by
  classical rw [randInducedDensity_def]
  simpa using mul_le_mul (pow_le_one₀ hp.1 hp.2)
    (pow_le_one₀ (sub_nonneg.mpr hp.2) (sub_le_self _ hp.1))
    (pow_nonneg (sub_nonneg.mpr hp.2) _) zero_le_one
/-- Graph isomorphisms preserve `randInducedDensity`. -/
theorem randInducedDensity_eq_of_iso [Fintype V] [Fintype V'] {F₁ : SimpleGraph V}
    {F₂ : SimpleGraph V'} (φ : F₁ ≃g F₂) (p : ℝ) :
    randInducedDensity F₁ p = randInducedDensity F₂ p := by
  classical rw [randInducedDensity_def, randInducedDensity_def, Fintype.card_congr φ.toEquiv,
    F₁.edgeFinset_card, F₂.edgeFinset_card, Fintype.card_congr φ.mapEdgeSet]
/-- `randInducedDensity F` is continuous in `p : ℝ`. -/
theorem continuous_randInducedDensity [Fintype V] (F : SimpleGraph V) :
    Continuous (randInducedDensity F) := by
  classical rw [show randInducedDensity F = fun p : ℝ ↦
      p ^ #F.edgeFinset * (1 - p) ^ ((Fintype.card V).choose 2 - #F.edgeFinset) from
    funext (randInducedDensity_def F)]; fun_prop
/-- The induced density of `F` in `Graphon.const volume p` equals `randInducedDensity F p`. -/
theorem indHomDensity_const_unitInterval [Fintype V] (F : SimpleGraph V) (p : I) :
    indHomDensity F (Graphon.const (volume : Measure I) p) = randInducedDensity F (p : ℝ) := by
  classical rw [indHomDensity_const, randInducedDensity_def]
end FiniteGraphs

section GraphonsAndKernels
/-- Pointwise bound predicate: `K x y ∈ [-δ, δ]` for all `x, y : I`. -/
def IsKernelBoundedBy (K : SymmKernel I (volume : Measure I)) (δ : ℝ) : Prop :=
  ∀ x y : I, K x y ∈ Set.Icc (-δ) δ
/-- Definitional unfolding of `IsKernelBoundedBy`. -/
theorem isKernelBoundedBy_def (K : SymmKernel I (volume : Measure I)) (δ : ℝ) :
    IsKernelBoundedBy K δ = (∀ x y : I, K x y ∈ Set.Icc (-δ) δ) := (rfl)
/-- A kernel satisfies `IsKernelBoundedBy K δ` iff `K x y ∈ [-δ, δ]` for all `x, y`. -/
@[simp, grind =] theorem isKernelBoundedBy_iff (K : SymmKernel I (volume : Measure I)) (δ : ℝ) :
    IsKernelBoundedBy K δ ↔ ∀ x y : I, K x y ∈ Set.Icc (-δ) δ := Iff.rfl
/-- Adding a symmetric kernel `K` to a graphon `W`, provided all values remain in `[0, 1]`. -/
def addKernel (W : Graphon I (volume : Measure I)) (K : SymmKernel I (volume : Measure I))
    (h : ∀ x y : I, W x y + K x y ∈ Set.Icc (0 : ℝ) 1) : Graphon I (volume : Measure I) where
  toSymmKernel := W.toSymmKernel + K
  mem01' := h
/-- Underlying-function characterization of `addKernel`. -/
theorem addKernel_def (W : Graphon I (volume : Measure I)) (K : SymmKernel I (volume : Measure I))
    (h : ∀ x y : I, W x y + K x y ∈ Set.Icc (0 : ℝ) 1) :
    ⇑(addKernel W K h) = fun x y ↦ W x y + K x y := (rfl)
@[simp, grind =] theorem addKernel_apply (W : Graphon I (volume : Measure I))
    (K : SymmKernel I (volume : Measure I)) (h : ∀ x y : I, W x y + K x y ∈ Set.Icc (0 : ℝ) 1)
    (x y : I) : addKernel W K h x y = W x y + K x y := (rfl)
/-- The underlying symmetric kernel of `addKernel W K h` is `W.toSymmKernel + K`. -/
@[simp] theorem toSymmKernel_addKernel (W : Graphon I (volume : Measure I))
    (K : SymmKernel I (volume : Measure I)) (h : ∀ x y : I, W x y + K x y ∈ Set.Icc (0 : ℝ) 1) :
    (addKernel W K h).toSymmKernel = W.toSymmKernel + K := (rfl)
/-- The edge density of `addKernel W K h` is `W.edgeDensity + K.meanDegree`. -/
@[simp] theorem edgeDensity_addKernel (W : Graphon I (volume : Measure I))
    (K : SymmKernel I (volume : Measure I)) (h : ∀ x y : I, W x y + K x y ∈ Set.Icc (0 : ℝ) 1) :
    (addKernel W K h).edgeDensity = W.edgeDensity + K.meanDegree := by
  rw [Graphon.edgeDensity_eq_integral, Graphon.edgeDensity_eq_integral,
    SymmKernel.meanDegree_eq_kernelHomDensity_top_fin_two, kernelHomDensity_top_fin_two]
  have h1 : (fun q : I × I ↦ addKernel W K h q.1 q.2) =
      fun q : I × I ↦ W.toSymmKernel q.1 q.2 + K q.1 q.2 := rfl
  have h2 : (fun q : I × I ↦ W q.1 q.2) = fun q : I × I ↦ W.toSymmKernel q.1 q.2 := rfl
  rw [h1, h2]
  exact integral_add W.toSymmKernel.integrable_uncurry K.integrable_uncurry
/-- If `δ ≤ min p (1 - p)` and `IsKernelBoundedBy K δ`, then `Graphon.const volume p + K ∈ [0, 1]`.
-/
theorem mem_Icc_const_add_of_le_min {p : I} {δ : ℝ} (hδ : δ ≤ min (p : ℝ) (1 - (p : ℝ)))
    {K : SymmKernel I (volume : Measure I)} (hK : IsKernelBoundedBy K δ) :
    ∀ x y : I, Graphon.const (volume : Measure I) p x y + K x y ∈ Set.Icc (0 : ℝ) 1 := by
  intro x y; rw [Graphon.const_apply]; obtain ⟨hlo, hhi⟩ := hK x y
  exact ⟨by linarith [hδ.trans (min_le_left _ _)], by linarith [hδ.trans (min_le_right _ _)]⟩
end GraphonsAndKernels

section UnlabeledSubgraphs
variable {V : Type*}
/-- The vertex support of an edge set `E : Finset (Sym2 V)`. -/
def edgeSupport (E : Finset (Sym2 V)) : Finset V := by classical exact E.biUnion Sym2.toFinset
@[simp] theorem mem_edgeSupport {E : Finset (Sym2 V)} {v : V} :
    v ∈ edgeSupport E ↔ ∃ e ∈ E, v ∈ e := by classical simp [edgeSupport]
/-- The simple graph induced by `E` on `edgeSupport E`, eliminating isolated vertices. -/
@[expose] def supportGraph (E : Finset (Sym2 V)) : SimpleGraph (edgeSupport E) :=
  (SimpleGraph.fromEdgeSet (E : Set (Sym2 V))).induce (edgeSupport E : Set V)
/-- Adjacency in `supportGraph E` characterizes membership in `E` between distinct vertices. -/
@[simp] theorem supportGraph_adj {E : Finset (Sym2 V)} (u v : edgeSupport E) :
    (supportGraph E).Adj u v ↔ s((u : V), (v : V)) ∈ E ∧ (u : V) ≠ (v : V) := by
  simp [supportGraph, SimpleGraph.fromEdgeSet_adj]
/-- Non-empty edge subsets of the complete graph on `V`. -/
abbrev NonemptyEdgeSet (V : Type*) : Type _ :=
  {E : Finset (Sym2 V) // (∀ e ∈ E, ¬ e.IsDiag) ∧ E.Nonempty}
/-- Graph-isomorphism equivalence relation on `NonemptyEdgeSet V` via `supportGraph`. -/
@[expose] def unlabeledSubgraphSetoid (V : Type*) : Setoid (NonemptyEdgeSet V) where
  r E₁ E₂ := Nonempty (supportGraph E₁.1 ≃g supportGraph E₂.1)
  iseqv := ⟨fun _ ↦ ⟨SimpleGraph.Iso.refl⟩, fun ⟨φ⟩ ↦ ⟨φ.symm⟩, fun ⟨φ⟩ ⟨ψ⟩ ↦ ⟨φ.trans ψ⟩⟩
/-- **Non-empty unlabeled subgraphs of $K_V$ without isolated vertices**. -/
@[expose] def UnlabeledSubgraph (V : Type*) : Type _ := Quotient (unlabeledSubgraphSetoid V)
instance instFiniteUnlabeledSubgraph [Finite V] : Finite (UnlabeledSubgraph V) := by
  classical exact Quotient.finite (unlabeledSubgraphSetoid V)
instance instFintypeUnlabeledSubgraph [Fintype V] : Fintype (UnlabeledSubgraph V) :=
  Fintype.ofFinite _
/-- Constructor for `UnlabeledSubgraph V` from a non-empty loop-free edge finset `E`. -/
@[expose] def UnlabeledSubgraph.mk (E : Finset (Sym2 V)) (hdiag : ∀ e ∈ E, ¬ e.IsDiag)
    (hne : E.Nonempty) : UnlabeledSubgraph V :=
  Quotient.mk (unlabeledSubgraphSetoid V) ⟨E, hdiag, hne⟩
/-- Soundness lemma for `UnlabeledSubgraph.mk`. -/
theorem UnlabeledSubgraph.mk_eq_mk_iff {E₁ E₂ : Finset (Sym2 V)} {hd₁ : ∀ e ∈ E₁, ¬ e.IsDiag}
    {hne₁ : E₁.Nonempty} {hd₂ : ∀ e ∈ E₂, ¬ e.IsDiag} {hne₂ : E₂.Nonempty} :
    UnlabeledSubgraph.mk E₁ hd₁ hne₁ = UnlabeledSubgraph.mk E₂ hd₂ hne₂ ↔
      Nonempty (supportGraph E₁ ≃g supportGraph E₂) :=
  Quotient.eq (r := unlabeledSubgraphSetoid V)
/-- Every `H : UnlabeledSubgraph V` is represented by a non-empty loop-free edge finset `E`. -/
theorem UnlabeledSubgraph.exists_repr (H : UnlabeledSubgraph V) :
    ∃ (E : Finset (Sym2 V)) (hdiag : ∀ e ∈ E, ¬ e.IsDiag) (hne : E.Nonempty),
      H = UnlabeledSubgraph.mk E hdiag hne := by
  induction H using Quotient.ind with | _ E => exact ⟨E.1, E.2.1, E.2.2, rfl⟩
end UnlabeledSubgraphs

end Papers.arxiv_2306_13014
