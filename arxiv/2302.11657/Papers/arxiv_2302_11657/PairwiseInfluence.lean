module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Charilaos Efthymiou, Kostas Zampetakis,
   "Broadcasting with Random Matrices", arXiv:2302.11657 (v1), https://arxiv.org/abs/2302.11657v1.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.StatisticalMechanics.DilutedSpinGlass.Defs
public import Papers.arxiv_2302_11657.TreeInfluences

/-!
# Broadcasting with Random Matrices: Pairwise Conditional Influence Bound

Formalization of Theorem `thrm:PairwiseInfluenceBound` in Section 3 (`sec:TreeRecurInf`) of
Efthymiou and Zampetakis, *"Broadcasting with Random Matrices"* (`arXiv:2302.11657v1`):
on any finite tree $T = (V, E)$, for any two vertices $u, w \in V$ and any boundary pinning
$(M, \tau)$ on $M \subseteq V \setminus \{u, w\}$,
$$\|\mu_w(\cdot \mid (M, \tau), (u, +1)) - \mu_w(\cdot \mid (M, \tau), (u, -1))\|_{\mathrm{TV}}
  \le \prod_{e \in \mathrm{path}(u, w)} \Gamma_e.$$

## Main declarations

- `Papers.arxiv_2302_11657.condVertexLaw`: conditional single-site marginal
  $\mu_w(\cdot \mid M, \tau)$ at vertex $w \in V$.
- `Papers.arxiv_2302_11657.extendPinning`: extension of a pinned configuration
  $\tau \in \{\pm 1\}^M$ to $M \cup \{u\}$.
- `Papers.arxiv_2302_11657.pairwiseInfluenceBound`: tree pairwise conditional total-variation
  influence bound (`thrm:PairwiseInfluenceBound`).

## Source correspondence

In Efthymiou & Zampetakis (`arXiv:2302.11657v1`), Section 3 (`sec:TreeRecurInf`):
- `thrm:PairwiseInfluenceBound` (`\eqref{thrm:PairwiseInfluenceBound}`): `condVertexLaw`,
  `extendPinning`, `pairwiseInfluenceBound`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2302_11657

open Finset MeasureTheory ProbabilityTheory SimpleGraph SimpleGraph.ConnectedComponent
open scoped ENNReal NNReal

section PairwiseInfluence

/-- Conditional single-site marginal `μ_w(· | M, τ)` at vertex `w : V`. -/
noncomputable def condVertexLaw {V : Type*} [Fintype V] (G : SimpleGraph V)
    (J : Sym2 V → ℝ) (β : ℝ) (M : Finset V) (τ : M → Bool) (w : V) : Measure Bool :=
  (condPinnedSpinGlassMeasure G J β M τ).map (fun σ ↦ σ w)

/-- Definitional unfolding of `condVertexLaw`. -/
theorem condVertexLaw_def {V : Type*} [Fintype V] (G : SimpleGraph V)
    (J : Sym2 V → ℝ) (β : ℝ) (M : Finset V) (τ : M → Bool) (w : V) :
    condVertexLaw G J β M τ w = (condPinnedSpinGlassMeasure G J β M τ).map (fun σ ↦ σ w) := rfl

/-- `condVertexLaw` is a probability measure for every pinning `(M, τ)`. -/
instance instIsProbabilityMeasureCondVertexLaw {V : Type*} [Fintype V] (G : SimpleGraph V)
    (J : Sym2 V → ℝ) (β : ℝ) (M : Finset V) (τ : M → Bool) (w : V) :
    IsProbabilityMeasure (condVertexLaw G J β M τ w) := by
  have _ : AEMeasurable (fun σ : V → Bool ↦ σ w) (condPinnedSpinGlassMeasure G J β M τ) :=
    (measurable_pi_apply w).aemeasurable
  rw [condVertexLaw_def]
  infer_instance

/-- Singleton evaluation of `condVertexLaw`. -/
theorem condVertexLaw_real_singleton {V : Type*} [Fintype V] (G : SimpleGraph V)
    (J : Sym2 V → ℝ) (β : ℝ) (M : Finset V) (τ : M → Bool) (w : V) (b : Bool) :
    (condVertexLaw G J β M τ w).real {b} =
      (condPinnedSpinGlassMeasure G J β M τ).real {σ : V → Bool | σ w = b} := by
  rw [condVertexLaw_def, measureReal_def,
    Measure.map_apply (measurable_pi_apply w) (measurableSet_singleton b), ← measureReal_def]
  rfl

/-- Total variation distance between two single-site laws on `Bool` equals
`|p₁(true) - p₂(true)|`. -/
theorem condVertexLaw_tv_eq_abs_sub {V : Type*} [Fintype V] (G : SimpleGraph V)
    (J : Sym2 V → ℝ) (β : ℝ) (M₁ : Finset V) (τ₁ : M₁ → Bool)
    (M₂ : Finset V) (τ₂ : M₂ → Bool) (w : V) :
    (1 / 2 : ℝ) * ∑ b : Bool,
      |(condVertexLaw G J β M₁ τ₁ w).real {b} - (condVertexLaw G J β M₂ τ₂ w).real {b}| =
      |(condVertexLaw G J β M₁ τ₁ w).real {true} -
        (condVertexLaw G J β M₂ τ₂ w).real {true}| := by
  have hsum : ∀ (M : Finset V) (τ : M → Bool),
      (condVertexLaw G J β M τ w).real {true} + (condVertexLaw G J β M τ w).real {false} = 1 := by
    intro M τ
    have hdisj : Disjoint ({true} : Set Bool) {false} := by simp
    have huniv : ({true} : Set Bool) ∪ {false} = Set.univ := by ext b; cases b <;> simp
    rw [← measureReal_union hdisj (measurableSet_singleton false), huniv, probReal_univ]
  have hf1 := hsum M₁ τ₁
  have hf2 := hsum M₂ τ₂
  rw [Fintype.sum_bool,
    show (condVertexLaw G J β M₁ τ₁ w).real {false} - (condVertexLaw G J β M₂ τ₂ w).real {false} =
      -((condVertexLaw G J β M₁ τ₁ w).real {true} - (condVertexLaw G J β M₂ τ₂ w).real {true}) by
        linarith,
    abs_neg]
  ring

/-- Extend a pinned configuration `τ : M → Bool` to `insert u M` by assigning `s` to `u`. -/
def extendPinning {V : Type*} [DecidableEq V] (u : V) (M : Finset V) (_hu : u ∉ M)
    (τ : M → Bool) (s : Bool) (v : (insert u M : Finset V)) : Bool :=
  if hv : v.1 = u then s else τ ⟨v.1, (Finset.mem_insert.mp v.2).resolve_left hv⟩

/-- Equivalence between `extendPinning u M hu τ s` and `(∀ a : M, σ a.1 = τ a) ∧ σ u = s`. -/
theorem forall_extendPinning_iff {V : Type*} [DecidableEq V] (u : V) (M : Finset V)
    (hu : u ∉ M) (τ : M → Bool) (s : Bool) (σ : V → Bool) :
    (∀ v : (insert u M : Finset V), σ v.1 = extendPinning u M hu τ s v) ↔
      (∀ a : M, σ a.1 = τ a) ∧ σ u = s := by
  constructor
  · intro h
    refine ⟨fun a ↦ ?_, ?_⟩
    · have hne : a.1 ≠ u := fun heq ↦ hu (heq ▸ a.2)
      have hv := h ⟨a.1, Finset.mem_insert_of_mem a.2⟩
      simp only [extendPinning, dite_eq_right hne] at hv
      exact hv
    · have hv := h ⟨u, Finset.mem_insert_self u M⟩
      simp only [extendPinning, ↓reduceDIte] at hv
      exact hv
  · rintro ⟨hM, hu_eq⟩ ⟨v, hv⟩
    by_cases hvu : v = u
    · subst hvu; simp [extendPinning, hu_eq]
    · simp only [extendPinning, dite_eq_right hvu]
      exact hM ⟨v, (Finset.mem_insert.mp hv).resolve_left hvu⟩

private lemma walk_reachable_deleteEdges {V : Type*} (T : SimpleGraph V) {u v : V}
    {y x : V} (p : T.Walk y x) (hp : p.IsPath) :
    let T' := T.deleteEdges {s(u, v)}
    T'.Reachable y x ∨ T'.Reachable u x ∨ T'.Reachable v x := by
  intro T'
  induction p with
  | nil => exact Or.inl SimpleGraph.Reachable.rfl
  | @cons a b c hab q ih =>
    by_cases he : s(a, b) = s(u, v)
    · have hnd : s(a, b) ∉ q.edges := (List.nodup_cons.mp hp.edges_nodup).1
      have hsub : ∀ e ∈ q.edges, e ∈ T'.edgeSet := fun e heq ↦ by
        rw [SimpleGraph.edgeSet_deleteEdges, Set.mem_sdiff, Set.mem_singleton_iff]
        exact ⟨q.edges_subset_edgeSet heq, fun heuv ↦ hnd (he.symm ▸ heuv ▸ heq)⟩
      have hreach_bc : T'.Reachable b c := ⟨q.transfer T' hsub⟩
      rcases Sym2.eq_iff.mp he with ⟨_, rfl⟩ | ⟨_, rfl⟩
      · exact Or.inr (Or.inr hreach_bc)
      · exact Or.inr (Or.inl hreach_bc)
    · have hadj' : T'.Adj a b := T.deleteEdges_adj.mpr ⟨hab, he⟩
      rcases ih hp.of_cons with hbc | huc | hvc
      · exact Or.inl (hadj'.reachable.trans hbc)
      · exact Or.inr (Or.inl huc)
      · exact Or.inr (Or.inr hvc)

private lemma connectedComponent_deleteEdges_mem_or {V : Type*} (T : SimpleGraph V) (hT : T.IsTree)
    {u v : V} (x : V) :
    let T' := T.deleteEdges {s(u, v)}
    T'.connectedComponentMk x = T'.connectedComponentMk u ∨
      T'.connectedComponentMk x = T'.connectedComponentMk v := by
  intro T'
  obtain ⟨p, hp, _⟩ := hT.existsUnique_path u x
  rcases walk_reachable_deleteEdges T p hp with hux | hux | hvx
  · exact Or.inl (SimpleGraph.ConnectedComponent.eq.mpr hux).symm
  · exact Or.inl (SimpleGraph.ConnectedComponent.eq.mpr hux).symm
  · exact Or.inr (SimpleGraph.ConnectedComponent.eq.mpr hvx).symm

private lemma sum_spinGlassIndWeight_edgeCut_dec {V : Type*} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) (hT : T.IsTree) (J : Sym2 V → ℝ) (β : ℝ) {u v : V} (hadj : T.Adj u v)
    (Pu : ((T.deleteEdges {s(u, v)}).connectedComponentMk u → Bool) → Prop)
    (Pv : ((T.deleteEdges {s(u, v)}).connectedComponentMk v → Bool) → Prop)
    (ξ : Bool) :
    let cu := (T.deleteEdges {s(u, v)}).connectedComponentMk u
    let cv := (T.deleteEdges {s(u, v)}).connectedComponentMk v
    let _ := Classical.decPred (· ∈ cu)
    let _ := Classical.decPred (· ∈ cv)
    let _ := Classical.decEq cu
    let _ := Classical.decEq cv
    (∑ σ : V → Bool, @ite ℝ (Pu (fun x ↦ σ x.1) ∧ Pv (fun x ↦ σ x.1) ∧ σ v = ξ)
        (Classical.propDecidable _) (spinGlassIndWeight T J β σ) 0) =
      (∑ σ₁ : cu → Bool, @ite ℝ (Pu σ₁) (Classical.propDecidable _)
        (spinGlassIndWeight cu.toSimpleGraph (J ∘ Sym2.map Subtype.val) β σ₁ *
          Real.exp (β * (if σ₁ ⟨u, connectedComponentMk_mem⟩ = ξ then J s(u, v) else 0))) 0) *
      (∑ σ₂ : cv → Bool, @ite ℝ (Pv σ₂ ∧ σ₂ ⟨v, connectedComponentMk_mem⟩ = ξ)
        (Classical.propDecidable _)
        (spinGlassIndWeight cv.toSimpleGraph (J ∘ Sym2.map Subtype.val) β σ₂) 0) := by
  intro cu cv _ _ _ _
  have hlhs : (∑ σ : V → Bool, @ite ℝ (Pu (fun x ↦ σ x.1) ∧ Pv (fun x ↦ σ x.1) ∧ σ v = ξ)
        (Classical.propDecidable _) (spinGlassIndWeight T J β σ) 0) =
      @Finset.sum (V → Bool) ℝ _
        (@Finset.univ (V → Bool) (@Pi.instFintype V (fun _ ↦ Bool) (Classical.decEq V) _ _))
        (fun σ ↦ @ite ℝ (Pu (fun x ↦ σ x.1) ∧ Pv (fun x ↦ σ x.1) ∧ σ v = ξ)
          (Classical.propDecidable _) (spinGlassIndWeight T J β σ) 0) :=
    Finset.sum_congr (Finset.ext fun _ ↦ by simp only [Finset.mem_univ]) fun _ _ ↦ rfl
  have hcut := sum_spinGlassIndWeight_edgeCut T hT J β hadj Pu Pv ξ
  dsimp only at hcut
  refine hlhs.trans (hcut.trans ?_)
  congr 1
  · exact Finset.sum_congr (Finset.ext fun _ ↦ by simp only [Finset.mem_univ]) fun _ _ ↦ rfl
  · exact Finset.sum_congr (Finset.ext fun _ ↦ by simp only [Finset.mem_univ]) fun _ _ ↦ rfl

private lemma sum_spinGlassIndWeight_treeCut_pair {V : Type*} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) (hT : T.IsTree) (J : Sym2 V → ℝ) (β : ℝ) {u v : V} (hadj : T.Adj u v)
    (Pu : ((T.deleteEdges {s(u, v)}).connectedComponentMk u → Bool) → Prop)
    (Pv : ((T.deleteEdges {s(u, v)}).connectedComponentMk v → Bool) → Prop)
    (s ξ : Bool) :
    let cu := (T.deleteEdges {s(u, v)}).connectedComponentMk u
    let cv := (T.deleteEdges {s(u, v)}).connectedComponentMk v
    let _ := Classical.decPred (· ∈ cu)
    let _ := Classical.decPred (· ∈ cv)
    let _ := Classical.decEq cu
    let _ := Classical.decEq cv
    (∑ σ : V → Bool, @ite ℝ ((Pu (fun x ↦ σ x.1) ∧ σ u = s) ∧ (Pv (fun x ↦ σ x.1) ∧ σ v = ξ))
        (Classical.propDecidable _) (spinGlassIndWeight T J β σ) 0) =
      (∑ σ₁ : cu → Bool, @ite ℝ (Pu σ₁ ∧ σ₁ ⟨u, connectedComponentMk_mem⟩ = s)
        (Classical.propDecidable _)
        (spinGlassIndWeight cu.toSimpleGraph (J ∘ Sym2.map Subtype.val) β σ₁) 0) *
      Real.exp (β * (if s = ξ then J s(u, v) else 0)) *
      (∑ σ₂ : cv → Bool, @ite ℝ (Pv σ₂ ∧ σ₂ ⟨v, connectedComponentMk_mem⟩ = ξ)
        (Classical.propDecidable _)
        (spinGlassIndWeight cv.toSimpleGraph (J ∘ Sym2.map Subtype.val) β σ₂) 0) := by
  intro cu cv _ _ _ _
  let Pu' : (cu → Bool) → Prop := fun σ₁ ↦ Pu σ₁ ∧ σ₁ ⟨u, connectedComponentMk_mem⟩ = s
  have hcut := sum_spinGlassIndWeight_edgeCut_dec T hT J β hadj Pu' Pv ξ
  dsimp only at hcut
  have hlhs : (∑ σ : V → Bool,
      @ite ℝ ((Pu (fun x ↦ σ x.1) ∧ σ u = s) ∧ (Pv (fun x ↦ σ x.1) ∧ σ v = ξ))
        (Classical.propDecidable _) (spinGlassIndWeight T J β σ) 0) =
      ∑ σ : V → Bool,
        @ite ℝ (Pu' (fun x ↦ σ x.1) ∧ Pv (fun x ↦ σ x.1) ∧ σ v = ξ)
          (Classical.propDecidable _) (spinGlassIndWeight T J β σ) 0 := rfl
  have hrhs : (∑ σ₁ : cu → Bool, @ite ℝ (Pu' σ₁) (Classical.propDecidable _)
      (spinGlassIndWeight cu.toSimpleGraph (J ∘ Sym2.map Subtype.val) β σ₁ *
        Real.exp (β * (if σ₁ ⟨u, connectedComponentMk_mem⟩ = ξ then J s(u, v) else 0))) 0) =
      (∑ σ₁ : cu → Bool, @ite ℝ (Pu σ₁ ∧ σ₁ ⟨u, connectedComponentMk_mem⟩ = s)
        (Classical.propDecidable _)
        (spinGlassIndWeight cu.toSimpleGraph (J ∘ Sym2.map Subtype.val) β σ₁) 0) *
      Real.exp (β * (if s = ξ then J s(u, v) else 0)) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun σ₁ _ ↦ ?_
    by_cases h1 : Pu σ₁ ∧ σ₁ ⟨u, connectedComponentMk_mem⟩ = s
    · have h1' : Pu' σ₁ := h1
      rw [ite_eq_left h1', ite_eq_left h1, h1.2]
    · have h1' : ¬ Pu' σ₁ := h1
      rw [ite_eq_right h1', ite_eq_right h1, zero_mul]
  rw [hlhs, hcut]
  exact congrArg₂ (· * ·)
    ((Finset.sum_congr (Finset.ext fun _ ↦ by simp only [Finset.mem_univ])
      fun _ _ ↦ rfl).trans hrhs)
    (Finset.sum_congr (Finset.ext fun _ ↦ by simp only [Finset.mem_univ]) fun _ _ ↦ rfl)

private noncomputable def cutHalfPred {V : Type*} (T : SimpleGraph V) (u v x : V) (M : Finset V)
    (τ : M → Bool)
    (σx : (T.deleteEdges {s(u, v)}).connectedComponentMk x → Bool) : Prop :=
  ∀ a : M, (h : a.1 ∈ (T.deleteEdges {s(u, v)}).connectedComponentMk x) → σx ⟨a.1, h⟩ = τ a

private noncomputable def cutHalfWeight {V : Type*} [Fintype V] (T : SimpleGraph V)
    (J : Sym2 V → ℝ) (β : ℝ) (u v x : V) (M : Finset V) (τ : M → Bool) (s : Bool) : ℝ :=
  let cx := (T.deleteEdges {s(u, v)}).connectedComponentMk x
  let _ := Classical.decPred (· ∈ cx)
  let _ := Classical.decEq cx
  ∑ σx : cx → Bool,
    @ite ℝ (cutHalfPred T u v x M τ σx ∧ σx ⟨x, connectedComponentMk_mem⟩ = s)
      (Classical.propDecidable _)
      (spinGlassIndWeight cx.toSimpleGraph (J ∘ Sym2.map Subtype.val) β σx) 0

private lemma cutHalfWeight_pos {V : Type*} [Fintype V] (T : SimpleGraph V)
    (J : Sym2 V → ℝ) (β : ℝ) (u v x : V) (M : Finset V) (hx : x ∉ M) (τ : M → Bool) (s : Bool) :
    0 < cutHalfWeight T J β u v x M τ s := by
  dsimp only [cutHalfWeight]
  let cx := (T.deleteEdges {s(u, v)}).connectedComponentMk x
  let _ := Classical.decEq V
  let _ := Classical.decPred (· ∈ cx)
  let _ := Classical.decEq cx
  let σ₀ : cx → Bool := fun z ↦
    if hz : z.1 ∈ M then τ ⟨z.1, hz⟩ else if z.1 = x then s else true
  have hσ₀ : cutHalfPred T u v x M τ σ₀ ∧ σ₀ ⟨x, connectedComponentMk_mem⟩ = s :=
    ⟨fun a _ ↦ by simp [σ₀, a.2], by simp [σ₀, hx]⟩
  refine Finset.sum_pos' (fun σx _ ↦ ?_)
    ⟨σ₀, Finset.mem_univ _, by rw [ite_eq_left hσ₀]; exact spinGlassIndWeight_pos _ _ _ _⟩
  by_cases h1 : cutHalfPred T u v x M τ σx ∧ σx ⟨x, connectedComponentMk_mem⟩ = s
  · rw [ite_eq_left h1]; exact (spinGlassIndWeight_pos _ _ _ _).le
  · rw [ite_eq_right h1]

private noncomputable def cutHalfTargetWeight {V : Type*} [Fintype V] (T : SimpleGraph V)
    (J : Sym2 V → ℝ) (β : ℝ) {u v w : V}
    (hw : (T.deleteEdges {s(u, v)}).connectedComponentMk w =
      (T.deleteEdges {s(u, v)}).connectedComponentMk v)
    (M : Finset V) (τ : M → Bool) (bw ξ : Bool) : ℝ :=
  let cv := (T.deleteEdges {s(u, v)}).connectedComponentMk v
  let _ := Classical.decPred (· ∈ cv)
  let _ := Classical.decEq cv
  ∑ σ₂ : cv → Bool,
    @ite ℝ ((cutHalfPred T u v v M τ σ₂ ∧ σ₂ ⟨w, hw⟩ = bw) ∧ σ₂ ⟨v, connectedComponentMk_mem⟩ = ξ)
      (Classical.propDecidable _)
      (spinGlassIndWeight cv.toSimpleGraph (J ∘ Sym2.map Subtype.val) β σ₂) 0

private lemma condVertexLaw_true_eq_div {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (J : Sym2 V → ℝ) (β : ℝ) (M : Finset V) (τ : M → Bool) (w : V) :
    (condVertexLaw G J β M τ w).real {true} =
      (∑ σ : V → Bool, @ite ℝ ((∀ a : M, σ a.1 = τ a) ∧ σ w = true)
          (Classical.propDecidable _) (spinGlassIndWeight G J β σ) 0) /
        ((∑ σ : V → Bool, @ite ℝ ((∀ a : M, σ a.1 = τ a) ∧ σ w = true)
            (Classical.propDecidable _) (spinGlassIndWeight G J β σ) 0) +
         (∑ σ : V → Bool, @ite ℝ ((∀ a : M, σ a.1 = τ a) ∧ σ w = false)
            (Classical.propDecidable _) (spinGlassIndWeight G J β σ) 0)) := by
  rw [condVertexLaw_real_singleton, condPinnedSpinGlassMeasure_real_eval, pinnedSpinGlassWeight_def]
  have hnum : (@Finset.sum (V → Bool) ℝ _
      (@Finset.univ (V → Bool) (@Pi.instFintype V (fun _ ↦ Bool) (Classical.decEq V) _ _))
      fun σ ↦ @ite ℝ ((∀ v : M, σ v.1 = τ v) ∧ σ w = true)
        (Classical.propDecidable _) (spinGlassIndWeight G J β σ) 0) =
      ∑ σ : V → Bool, @ite ℝ ((∀ a : M, σ a.1 = τ a) ∧ σ w = true)
        (Classical.propDecidable _) (spinGlassIndWeight G J β σ) 0 :=
    Finset.sum_congr (Finset.ext fun _ ↦ by simp only [Finset.mem_univ]) fun _ _ ↦ rfl
  have hden : (@Finset.sum (V → Bool) ℝ _
      (@Finset.univ (V → Bool) (@Pi.instFintype V (fun _ ↦ Bool) (Classical.decEq V) _ _))
      fun σ ↦ if ∀ v : M, σ v.1 = τ v then spinGlassIndWeight G J β σ else 0) =
      (∑ σ : V → Bool, @ite ℝ ((∀ a : M, σ a.1 = τ a) ∧ σ w = true)
        (Classical.propDecidable _) (spinGlassIndWeight G J β σ) 0) +
      (∑ σ : V → Bool, @ite ℝ ((∀ a : M, σ a.1 = τ a) ∧ σ w = false)
        (Classical.propDecidable _) (spinGlassIndWeight G J β σ) 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr (Finset.ext fun _ ↦ by simp only [Finset.mem_univ]) fun σ _ ↦ ?_
    by_cases h : ∀ v : M, σ v.1 = τ v
    · cases σ w
      · rw [ite_eq_left h, ite_eq_right (fun hc ↦ Bool.false_ne_true hc.2),
          ite_eq_left ⟨h, rfl⟩, zero_add]
      · rw [ite_eq_left h, ite_eq_left ⟨h, rfl⟩,
          ite_eq_right (fun hc ↦ Bool.false_ne_true hc.2.symm), add_zero]
    · rw [ite_eq_right h, ite_eq_right (fun hc ↦ h hc.1), ite_eq_right (fun hc ↦ h hc.1), add_zero]
  dsimp only
  rw [hnum, hden]

private lemma treePathEdges_first_step {V : Type*} [DecidableEq V] (T : SimpleGraph V)
    (hT : T.IsTree) {u w : V} (huw : u ≠ w) :
    ∃ v : V, T.Adj u v ∧
      (T.deleteEdges {s(u, v)}).connectedComponentMk w =
        (T.deleteEdges {s(u, v)}).connectedComponentMk v ∧
      treePathEdges T u w = insert s(u, v) (treePathEdges T v w) ∧
      s(u, v) ∉ treePathEdges T v w ∧
      (treePathEdges T v w).card < (treePathEdges T u w).card := by
  obtain ⟨p, hp, _⟩ := hT.existsUnique_path u w
  cases p with
  | nil => exact (huw rfl).elim
  | @cons _ v _ hadj q =>
    have hq : q.IsPath := hp.of_cons
    have hnd : s(u, v) ∉ q.edges := (List.nodup_cons.mp hp.edges_nodup).1
    have hedges_uw : treePathEdges T u w = insert s(u, v) (treePathEdges T v w) := by
      rw [treePathEdges_eq_edges_toFinset T hT hp, treePathEdges_eq_edges_toFinset T hT hq,
        SimpleGraph.Walk.edges_cons, List.toFinset_cons]
    have hnot_mem : s(u, v) ∉ treePathEdges T v w := by
      rw [treePathEdges_eq_edges_toFinset T hT hq, List.mem_toFinset]
      exact hnd
    have hcard : (treePathEdges T v w).card < (treePathEdges T u w).card := by
      rw [hedges_uw, Finset.card_insert_of_notMem hnot_mem]
      exact Nat.lt_succ_self _
    have hsub : ∀ e ∈ q.edges, e ∈ (T.deleteEdges {s(u, v)}).edgeSet := fun e he ↦ by
      rw [SimpleGraph.edgeSet_deleteEdges, Set.mem_sdiff, Set.mem_singleton_iff]
      exact ⟨q.edges_subset_edgeSet he, fun heq ↦ hnd (heq ▸ he)⟩
    have hcomp : (T.deleteEdges {s(u, v)}).connectedComponentMk w =
        (T.deleteEdges {s(u, v)}).connectedComponentMk v :=
      (SimpleGraph.ConnectedComponent.eq.mpr ⟨q.transfer (T.deleteEdges {s(u, v)}) hsub⟩).symm
    exact ⟨v, hadj, hcomp, hedges_uw, hnot_mem, hcard⟩

private lemma condPinnedSpinGlassMeasure_real_eval_dec {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (J : Sym2 V → ℝ) (β : ℝ) (K : Finset V) (τ : K → Bool)
    (P : (V → Bool) → Prop) :
    (condPinnedSpinGlassMeasure G J β K τ).real {σ : V → Bool | P σ} =
      (∑ σ : V → Bool, @ite ℝ ((∀ a : K, σ a.1 = τ a) ∧ P σ) (Classical.propDecidable _)
          (spinGlassIndWeight G J β σ) 0) /
        (∑ σ : V → Bool, @ite ℝ (∀ a : K, σ a.1 = τ a) (Classical.propDecidable _)
          (spinGlassIndWeight G J β σ) 0) := by
  rw [condPinnedSpinGlassMeasure_real_eval, pinnedSpinGlassWeight_def]
  have h1 : (@Finset.sum (V → Bool) ℝ _
      (@Finset.univ (V → Bool) (@Pi.instFintype V (fun _ ↦ Bool) (Classical.decEq V) _ _))
      fun σ ↦ @ite ℝ ((∀ v : K, σ v.1 = τ v) ∧ P σ) (Classical.propDecidable _)
        (spinGlassIndWeight G J β σ) 0) =
      ∑ σ : V → Bool, @ite ℝ ((∀ a : K, σ a.1 = τ a) ∧ P σ) (Classical.propDecidable _)
        (spinGlassIndWeight G J β σ) 0 :=
    Finset.sum_congr (Finset.ext fun _ ↦ by simp only [Finset.mem_univ]) fun _ _ ↦ rfl
  have h2 : (@Finset.sum (V → Bool) ℝ _
      (@Finset.univ (V → Bool) (@Pi.instFintype V (fun _ ↦ Bool) (Classical.decEq V) _ _))
      fun σ ↦ if ∀ v : K, σ v.1 = τ v then spinGlassIndWeight G J β σ else 0) =
      ∑ σ : V → Bool, @ite ℝ (∀ a : K, σ a.1 = τ a) (Classical.propDecidable _)
        (spinGlassIndWeight G J β σ) 0 :=
    Finset.sum_congr (Finset.ext fun _ ↦ by simp only [Finset.mem_univ]) fun σ _ ↦ by
      by_cases h : ∀ a : K, σ a.1 = τ a
      · rw [ite_eq_left h, ite_eq_left h]
      · rw [ite_eq_right h, ite_eq_right h]
  dsimp only
  rw [h1, h2]

private lemma sum_extendPinning_cut_pair {V : Type*} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) (hT : T.IsTree) (J : Sym2 V → ℝ) (β : ℝ) {u v : V} (hadj : T.Adj u v)
    (M : Finset V) (hu : u ∉ M) (τ : M → Bool) (s ξ : Bool) :
    (∑ σ : V → Bool,
      @ite ℝ ((∀ a : (insert u M : Finset V), σ a.1 = extendPinning u M hu τ s a) ∧ σ v = ξ)
        (Classical.propDecidable _) (spinGlassIndWeight T J β σ) 0) =
      cutHalfWeight T J β u v u M τ s * Real.exp (β * (if s = ξ then J s(u, v) else 0)) *
        cutHalfWeight T J β u v v M τ ξ := by
  have hsum_eq : (∑ σ : V → Bool,
      @ite ℝ ((∀ a : (insert u M : Finset V), σ a.1 = extendPinning u M hu τ s a) ∧ σ v = ξ)
        (Classical.propDecidable _) (spinGlassIndWeight T J β σ) 0) =
      ∑ σ : V → Bool,
        @ite ℝ ((cutHalfPred T u v u M τ (fun x ↦ σ x.1) ∧ σ u = s) ∧
            (cutHalfPred T u v v M τ (fun x ↦ σ x.1) ∧ σ v = ξ))
          (Classical.propDecidable _) (spinGlassIndWeight T J β σ) 0 := by
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    have hiff : ((∀ a : (insert u M : Finset V), σ a.1 = extendPinning u M hu τ s a) ∧ σ v = ξ) ↔
        ((cutHalfPred T u v u M τ (fun x ↦ σ x.1) ∧ σ u = s) ∧
          (cutHalfPred T u v v M τ (fun x ↦ σ x.1) ∧ σ v = ξ)) := by
      rw [forall_extendPinning_iff]
      constructor
      · rintro ⟨⟨hM, hsu⟩, hξ⟩
        exact ⟨⟨fun a _ ↦ hM a, hsu⟩, ⟨fun a _ ↦ hM a, hξ⟩⟩
      · rintro ⟨⟨hPu, hsu⟩, ⟨hPv, hξ⟩⟩
        refine ⟨⟨fun a ↦ ?_, hsu⟩, hξ⟩
        rcases connectedComponent_deleteEdges_mem_or T hT a.1 with hcu | hcv
        · exact hPu a hcu
        · exact hPv a hcv
    by_cases h1 : (∀ a : (insert u M : Finset V), σ a.1 = extendPinning u M hu τ s a) ∧ σ v = ξ
    · rw [ite_eq_left h1, ite_eq_left (hiff.mp h1)]
    · rw [ite_eq_right h1, ite_eq_right (fun h ↦ h1 (hiff.mpr h))]
  rw [hsum_eq]
  have hcut := sum_spinGlassIndWeight_treeCut_pair T hT J β hadj
    (cutHalfPred T u v u M τ) (cutHalfPred T u v v M τ) s ξ
  dsimp only [cutHalfWeight] at hcut ⊢
  exact hcut

private lemma condVertexLaw_adjacent_sub_le {V : Type*} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) (hT : T.IsTree) (J : Sym2 V → ℝ) (β : ℝ) {u v : V} (hadj : T.Adj u v)
    (M : Finset V) (hu : u ∉ M) (hv : v ∉ M) (τ : M → Bool) :
    |(condVertexLaw T J β (insert u M) (extendPinning u M hu τ true) v).real {true} -
      (condVertexLaw T J β (insert u M) (extendPinning u M hu τ false) v).real {true}| ≤
      edgeInfluence β (J s(u, v)) := by
  let A : Bool → ℝ := cutHalfWeight T J β u v u M τ
  let B : Bool → ℝ := cutHalfWeight T J β u v v M τ
  have hA_pos : ∀ s : Bool, 0 < A s := cutHalfWeight_pos T J β u v u M hu τ
  have hB_pos : ∀ ξ : Bool, 0 < B ξ := cutHalfWeight_pos T J β u v v M hv τ
  let b := Real.exp (β * J s(u, v))
  let t := B true / B false
  have hb : 0 < b := Real.exp_pos _
  have ht : 0 < t := div_pos (hB_pos true) (hB_pos false)
  have hAt_ne : A true ≠ 0 := (hA_pos true).ne'
  have hAf_ne : A false ≠ 0 := (hA_pos false).ne'
  have hBf_ne : B false ≠ 0 := (hB_pos false).ne'
  have hp_true : (condVertexLaw T J β (insert u M) (extendPinning u M hu τ true) v).real {true} =
      b * t / (b * t + 1) := by
    rw [condVertexLaw_true_eq_div,
      sum_extendPinning_cut_pair T hT J β hadj M hu τ true true,
      sum_extendPinning_cut_pair T hT J β hadj M hu τ true false]
    simp only [↓reduceIte, Bool.true_eq_false, mul_zero, Real.exp_zero, mul_one]
    change A true * b * B true / (A true * b * B true + A true * B false) =
      b * (B true / B false) / (b * (B true / B false) + 1)
    have hden1 : A true * b * B true + A true * B false ≠ 0 := by
      have := hA_pos true; have := hB_pos true; have := hB_pos false; positivity
    have hden2 : b * (B true / B false) + 1 ≠ 0 := by positivity
    field_simp [hAt_ne, hBf_ne, hden1, hden2]
  have hp_false : (condVertexLaw T J β (insert u M) (extendPinning u M hu τ false) v).real {true} =
      t / (t + b) := by
    rw [condVertexLaw_true_eq_div,
      sum_extendPinning_cut_pair T hT J β hadj M hu τ false true,
      sum_extendPinning_cut_pair T hT J β hadj M hu τ false false]
    simp only [↓reduceIte, Bool.false_eq_true, mul_zero, Real.exp_zero, mul_one]
    change A false * B true / (A false * B true + A false * b * B false) =
      (B true / B false) / (B true / B false + b)
    have hden1 : A false * B true + A false * b * B false ≠ 0 := by
      have := hA_pos false; have := hB_pos true; have := hB_pos false; positivity
    have hden2 : B true / B false + b ≠ 0 := by positivity
    field_simp [hAf_ne, hBf_ne, hden1, hden2]
  rw [hp_true, hp_false, edgeInfluence_def]
  have hden1 : 0 < (b * t + 1) * (t + b) := by positivity
  have hden2 : 0 < 1 + b := by positivity
  have hdiff : b * t / (b * t + 1) - t / (t + b) =
      -((1 - b) * (1 + b) * t) / ((b * t + 1) * (t + b)) := by
    have h1 : b * t + 1 ≠ 0 := by positivity
    have h2 : t + b ≠ 0 := by positivity
    field_simp [h1, h2]
    ring
  rw [hdiff, abs_div, abs_of_pos hden1, abs_neg, abs_mul, abs_mul,
    abs_of_pos hden2, abs_of_pos ht, div_le_div_iff₀ hden1 hden2]
  have hsq : 0 ≤ b * (t - 1) ^ 2 := by positivity
  have hmul : |1 - b| * (1 + b) * t * (1 + b) ≤ |1 - b| * ((b * t + 1) * (t + b)) := by
    nlinarith [abs_nonneg (1 - b)]
  linarith

private lemma condVertexLaw_cut_factor {V : Type*} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) (hT : T.IsTree) (J : Sym2 V → ℝ) (β : ℝ) {u v w : V} (hadj : T.Adj u v)
    (hw : (T.deleteEdges {s(u, v)}).connectedComponentMk w =
      (T.deleteEdges {s(u, v)}).connectedComponentMk v)
    (M : Finset V) (hu : u ∉ M) (τ : M → Bool) (s ξ bw : Bool) :
    (∑ σ : V → Bool,
      @ite ℝ ((∀ a : (insert u M : Finset V), σ a.1 = extendPinning u M hu τ s a) ∧
          σ v = ξ ∧ σ w = bw)
        (Classical.propDecidable _) (spinGlassIndWeight T J β σ) 0) =
      cutHalfWeight T J β u v u M τ s * Real.exp (β * (if s = ξ then J s(u, v) else 0)) *
        cutHalfTargetWeight T J β hw M τ bw ξ := by
  let cv := (T.deleteEdges {s(u, v)}).connectedComponentMk v
  let Pv' : (cv → Bool) → Prop := fun σ₂ ↦ cutHalfPred T u v v M τ σ₂ ∧ σ₂ ⟨w, hw⟩ = bw
  have hsum_eq : (∑ σ : V → Bool,
      @ite ℝ ((∀ a : (insert u M : Finset V), σ a.1 = extendPinning u M hu τ s a) ∧
          σ v = ξ ∧ σ w = bw)
        (Classical.propDecidable _) (spinGlassIndWeight T J β σ) 0) =
      ∑ σ : V → Bool,
        @ite ℝ ((cutHalfPred T u v u M τ (fun x ↦ σ x.1) ∧ σ u = s) ∧
            (Pv' (fun x ↦ σ x.1) ∧ σ v = ξ))
          (Classical.propDecidable _) (spinGlassIndWeight T J β σ) 0 := by
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    have hiff : ((∀ a : (insert u M : Finset V), σ a.1 = extendPinning u M hu τ s a) ∧
          σ v = ξ ∧ σ w = bw) ↔
        ((cutHalfPred T u v u M τ (fun x ↦ σ x.1) ∧ σ u = s) ∧
          (Pv' (fun x ↦ σ x.1) ∧ σ v = ξ)) := by
      rw [forall_extendPinning_iff]
      constructor
      · rintro ⟨⟨hM, hsu⟩, hξ, hwt⟩
        exact ⟨⟨fun a _ ↦ hM a, hsu⟩, ⟨⟨fun a _ ↦ hM a, hwt⟩, hξ⟩⟩
      · rintro ⟨⟨hPu, hsu⟩, ⟨⟨hPv, hwt⟩, hξ⟩⟩
        refine ⟨⟨fun a ↦ ?_, hsu⟩, hξ, hwt⟩
        rcases connectedComponent_deleteEdges_mem_or T hT a.1 with hcu | hcv
        · exact hPu a hcu
        · exact hPv a hcv
    by_cases h1 : (∀ a : (insert u M : Finset V), σ a.1 = extendPinning u M hu τ s a) ∧
        σ v = ξ ∧ σ w = bw
    · rw [ite_eq_left h1, ite_eq_left (hiff.mp h1)]
    · rw [ite_eq_right h1, ite_eq_right (fun h ↦ h1 (hiff.mpr h))]
  rw [hsum_eq]
  have hcut := sum_spinGlassIndWeight_treeCut_pair T hT J β hadj (cutHalfPred T u v u M τ) Pv' s ξ
  dsimp only [cutHalfWeight, cutHalfTargetWeight] at hcut ⊢
  exact hcut

private lemma condVertexLaw_cut_pinned_eq {V : Type*} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) (hT : T.IsTree) (J : Sym2 V → ℝ) (β : ℝ) {u v w : V} (hadj : T.Adj u v)
    (hw : (T.deleteEdges {s(u, v)}).connectedComponentMk w =
      (T.deleteEdges {s(u, v)}).connectedComponentMk v)
    (M : Finset V) (hu : u ∉ M) (hv : v ∈ M) (τ : M → Bool) :
    (condVertexLaw T J β (insert u M) (extendPinning u M hu τ true) w).real {true} =
      (condVertexLaw T J β (insert u M) (extendPinning u M hu τ false) w).real {true} := by
  let ξ := τ ⟨v, hv⟩
  let A : Bool → ℝ := cutHalfWeight T J β u v u M τ
  let Bw : Bool → ℝ := fun bw ↦ cutHalfTargetWeight T J β hw M τ bw ξ
  have hA_pos : ∀ s : Bool, 0 < A s := cutHalfWeight_pos T J β u v u M hu τ
  have hBw_pos : 0 < Bw true + Bw false := by
    dsimp only [Bw, cutHalfTargetWeight]
    let cv := (T.deleteEdges {s(u, v)}).connectedComponentMk v
    let _ := Classical.decPred (· ∈ cv)
    let _ := Classical.decEq cv
    let σ₂₀ : cv → Bool := fun x ↦ if hx : x.1 ∈ M then τ ⟨x.1, hx⟩ else true
    have hσ₂₀ : cutHalfPred T u v v M τ σ₂₀ ∧ σ₂₀ ⟨v, connectedComponentMk_mem⟩ = ξ :=
      ⟨fun a _ ↦ by simp [σ₂₀, a.2], by simp [σ₂₀, hv, ξ]⟩
    have hterm : 0 < (@ite ℝ ((cutHalfPred T u v v M τ σ₂₀ ∧ σ₂₀ ⟨w, hw⟩ = true) ∧
          σ₂₀ ⟨v, connectedComponentMk_mem⟩ = ξ) (Classical.propDecidable _)
        (spinGlassIndWeight cv.toSimpleGraph (J ∘ Sym2.map Subtype.val) β σ₂₀) 0) +
        (@ite ℝ ((cutHalfPred T u v v M τ σ₂₀ ∧ σ₂₀ ⟨w, hw⟩ = false) ∧
          σ₂₀ ⟨v, connectedComponentMk_mem⟩ = ξ) (Classical.propDecidable _)
        (spinGlassIndWeight cv.toSimpleGraph (J ∘ Sym2.map Subtype.val) β σ₂₀) 0) := by
      cases σ₂₀ ⟨w, hw⟩
      · rw [ite_eq_right (fun hc ↦ Bool.false_ne_true hc.1.2),
          ite_eq_left ⟨⟨hσ₂₀.1, rfl⟩, hσ₂₀.2⟩, zero_add]
        exact spinGlassIndWeight_pos _ _ _ _
      · rw [ite_eq_left ⟨⟨hσ₂₀.1, rfl⟩, hσ₂₀.2⟩,
          ite_eq_right (fun hc ↦ Bool.false_ne_true hc.1.2.symm), add_zero]
        exact spinGlassIndWeight_pos _ _ _ _
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_pos' (fun σ₂ _ ↦ add_nonneg ?_ ?_) ⟨σ₂₀, Finset.mem_univ _, hterm⟩
    · by_cases h1 : (cutHalfPred T u v v M τ σ₂ ∧ σ₂ ⟨w, hw⟩ = true) ∧
          σ₂ ⟨v, connectedComponentMk_mem⟩ = ξ
      · rw [ite_eq_left h1]; exact (spinGlassIndWeight_pos _ _ _ _).le
      · rw [ite_eq_right h1]
    · by_cases h2 : (cutHalfPred T u v v M τ σ₂ ∧ σ₂ ⟨w, hw⟩ = false) ∧
          σ₂ ⟨v, connectedComponentMk_mem⟩ = ξ
      · rw [ite_eq_left h2]; exact (spinGlassIndWeight_pos _ _ _ _).le
      · rw [ite_eq_right h2]
  have heval : ∀ s : Bool,
      (condVertexLaw T J β (insert u M) (extendPinning u M hu τ s) w).real {true} =
        Bw true / (Bw true + Bw false) := fun s ↦ by
    rw [condVertexLaw_true_eq_div]
    have hbw_term : ∀ bw : Bool, (∑ σ : V → Bool,
        @ite ℝ ((∀ a : (insert u M : Finset V), σ a.1 = extendPinning u M hu τ s a) ∧ σ w = bw)
          (Classical.propDecidable _) (spinGlassIndWeight T J β σ) 0) =
        (A s * Real.exp (β * (if s = ξ then J s(u, v) else 0))) * Bw bw := fun bw ↦ by
      have h1 : (∑ σ : V → Bool,
          @ite ℝ ((∀ a : (insert u M : Finset V), σ a.1 = extendPinning u M hu τ s a) ∧ σ w = bw)
            (Classical.propDecidable _) (spinGlassIndWeight T J β σ) 0) =
          ∑ σ : V → Bool,
            @ite ℝ ((∀ a : (insert u M : Finset V), σ a.1 = extendPinning u M hu τ s a) ∧
                σ v = ξ ∧ σ w = bw)
              (Classical.propDecidable _) (spinGlassIndWeight T J β σ) 0 := by
        refine Finset.sum_congr rfl fun σ _ ↦ ?_
        by_cases hM : ∀ a : (insert u M : Finset V), σ a.1 = extendPinning u M hu τ s a
        · have hv_eq : σ v = ξ := ((forall_extendPinning_iff u M hu τ s σ).mp hM).1 ⟨v, hv⟩
          by_cases hwb : σ w = bw
          · rw [ite_eq_left ⟨hM, hwb⟩, ite_eq_left ⟨hM, hv_eq, hwb⟩]
          · rw [ite_eq_right (fun hc ↦ hwb hc.2), ite_eq_right (fun hc ↦ hwb hc.2.2)]
        · rw [ite_eq_right (fun hc ↦ hM hc.1), ite_eq_right (fun hc ↦ hM hc.1)]
      rw [h1]
      exact condVertexLaw_cut_factor T hT J β hadj hw M hu τ s ξ bw
    rw [hbw_term true, hbw_term false, ← mul_add,
      mul_div_mul_left _ _ (mul_ne_zero (hA_pos s).ne' (Real.exp_ne_zero _))]
  rw [heval true, heval false]

private lemma condVertexLaw_cut_unpinned_sub {V : Type*} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) (hT : T.IsTree) (J : Sym2 V → ℝ) (β : ℝ) {u v w : V} (hadj : T.Adj u v)
    (hw : (T.deleteEdges {s(u, v)}).connectedComponentMk w =
      (T.deleteEdges {s(u, v)}).connectedComponentMk v)
    (M : Finset V) (hu : u ∉ M) (hv : v ∉ M) (τ : M → Bool) :
    (condVertexLaw T J β (insert u M) (extendPinning u M hu τ true) w).real {true} -
      (condVertexLaw T J β (insert u M) (extendPinning u M hu τ false) w).real {true} =
      ((condVertexLaw T J β (insert u M) (extendPinning u M hu τ true) v).real {true} -
        (condVertexLaw T J β (insert u M) (extendPinning u M hu τ false) v).real {true}) *
      ((condVertexLaw T J β (insert v M) (extendPinning v M hv τ true) w).real {true} -
        (condVertexLaw T J β (insert v M) (extendPinning v M hv τ false) w).real {true}) := by
  let A : Bool → ℝ := cutHalfWeight T J β u v u M τ
  let B : Bool → ℝ := cutHalfWeight T J β u v v M τ
  let Bw : Bool → ℝ := fun ξ ↦ cutHalfTargetWeight T J β hw M τ true ξ
  have hA_pos : ∀ s : Bool, 0 < A s := cutHalfWeight_pos T J β u v u M hu τ
  have hB_pos : ∀ ξ : Bool, 0 < B ξ := cutHalfWeight_pos T J β u v v M hv τ
  let cutCoeff (ξ : Bool) : ℝ :=
    let cu := (T.deleteEdges {s(u, v)}).connectedComponentMk u
    let _ := Classical.decPred (· ∈ cu)
    let _ := Classical.decEq cu
    ∑ σ₁ : cu → Bool, @ite ℝ (cutHalfPred T u v u M τ σ₁) (Classical.propDecidable _)
      (spinGlassIndWeight cu.toSimpleGraph (J ∘ Sym2.map Subtype.val) β σ₁ *
        Real.exp (β * (if σ₁ ⟨u, connectedComponentMk_mem⟩ = ξ then J s(u, v) else 0))) 0
  have hqv : ∀ ξ : Bool,
      (condVertexLaw T J β (insert v M) (extendPinning v M hv τ ξ) w).real {true} =
        Bw ξ / B ξ := fun ξ ↦ by
    let Pu := cutHalfPred T u v u M τ
    let Pv := cutHalfPred T u v v M τ
    rw [condVertexLaw_real_singleton, condPinnedSpinGlassMeasure_real_eval_dec]
    have hnum : (∑ σ : V → Bool,
        @ite ℝ ((∀ a : (insert v M : Finset V), σ a.1 = extendPinning v M hv τ ξ a) ∧ σ w = true)
          (Classical.propDecidable _) (spinGlassIndWeight T J β σ) 0) =
        cutCoeff ξ * Bw ξ := by
      let Pv' : ((T.deleteEdges {s(u, v)}).connectedComponentMk v → Bool) → Prop :=
        fun σ₂ ↦ Pv σ₂ ∧ σ₂ ⟨w, hw⟩ = true
      have hsum_eq : (∑ σ : V → Bool,
          @ite ℝ ((∀ a : (insert v M : Finset V), σ a.1 = extendPinning v M hv τ ξ a) ∧ σ w = true)
            (Classical.propDecidable _) (spinGlassIndWeight T J β σ) 0) =
          ∑ σ : V → Bool,
            @ite ℝ (Pu (fun x ↦ σ x.1) ∧ Pv' (fun x ↦ σ x.1) ∧ σ v = ξ)
              (Classical.propDecidable _) (spinGlassIndWeight T J β σ) 0 := by
        refine Finset.sum_congr rfl fun σ _ ↦ ?_
        have hiff : ((∀ a : (insert v M : Finset V), σ a.1 = extendPinning v M hv τ ξ a) ∧
              σ w = true) ↔
            (Pu (fun x ↦ σ x.1) ∧ Pv' (fun x ↦ σ x.1) ∧ σ v = ξ) := by
          rw [forall_extendPinning_iff]
          constructor
          · rintro ⟨⟨hM, hξ⟩, hwt⟩
            exact ⟨fun a _ ↦ hM a, ⟨fun a _ ↦ hM a, hwt⟩, hξ⟩
          · rintro ⟨hPu, ⟨hPv, hwt⟩, hξ⟩
            refine ⟨⟨fun a ↦ ?_, hξ⟩, hwt⟩
            rcases connectedComponent_deleteEdges_mem_or T hT a.1 with hcu | hcv
            · exact hPu a hcu
            · exact hPv a hcv
        by_cases h1 : (∀ a : (insert v M : Finset V), σ a.1 = extendPinning v M hv τ ξ a) ∧
            σ w = true
        · rw [ite_eq_left h1, ite_eq_left (hiff.mp h1)]
        · rw [ite_eq_right h1, ite_eq_right (fun h ↦ h1 (hiff.mpr h))]
      rw [hsum_eq]
      have hcut := sum_spinGlassIndWeight_edgeCut_dec T hT J β hadj Pu Pv' ξ
      dsimp only [cutCoeff, Bw, cutHalfTargetWeight] at hcut ⊢
      exact hcut
    have hden : (∑ σ : V → Bool,
        @ite ℝ (∀ a : (insert v M : Finset V), σ a.1 = extendPinning v M hv τ ξ a)
          (Classical.propDecidable _) (spinGlassIndWeight T J β σ) 0) =
        cutCoeff ξ * B ξ := by
      have hsum_eq : (∑ σ : V → Bool,
          @ite ℝ (∀ a : (insert v M : Finset V), σ a.1 = extendPinning v M hv τ ξ a)
            (Classical.propDecidable _) (spinGlassIndWeight T J β σ) 0) =
          ∑ σ : V → Bool,
            @ite ℝ (Pu (fun x ↦ σ x.1) ∧ Pv (fun x ↦ σ x.1) ∧ σ v = ξ)
              (Classical.propDecidable _) (spinGlassIndWeight T J β σ) 0 := by
        refine Finset.sum_congr rfl fun σ _ ↦ ?_
        have hiff : (∀ a : (insert v M : Finset V), σ a.1 = extendPinning v M hv τ ξ a) ↔
            (Pu (fun x ↦ σ x.1) ∧ Pv (fun x ↦ σ x.1) ∧ σ v = ξ) := by
          rw [forall_extendPinning_iff]
          constructor
          · rintro ⟨hM, hξ⟩
            exact ⟨fun a _ ↦ hM a, fun a _ ↦ hM a, hξ⟩
          · rintro ⟨hPu, hPv, hξ⟩
            refine ⟨fun a ↦ ?_, hξ⟩
            rcases connectedComponent_deleteEdges_mem_or T hT a.1 with hcu | hcv
            · exact hPu a hcu
            · exact hPv a hcv
        by_cases h1 : ∀ a : (insert v M : Finset V), σ a.1 = extendPinning v M hv τ ξ a
        · rw [ite_eq_left h1, ite_eq_left (hiff.mp h1)]
        · rw [ite_eq_right h1, ite_eq_right (fun h ↦ h1 (hiff.mpr h))]
      rw [hsum_eq]
      have hcut := sum_spinGlassIndWeight_edgeCut_dec T hT J β hadj Pu Pv ξ
      dsimp only [cutCoeff, B, cutHalfWeight] at hcut ⊢
      exact hcut
    have hcoeff_pos : 0 < cutCoeff ξ := by
      dsimp only [cutCoeff]
      let cu := (T.deleteEdges {s(u, v)}).connectedComponentMk u
      let _ := Classical.decPred (· ∈ cu)
      let _ := Classical.decEq cu
      let σ₁₀ : cu → Bool := fun x ↦ if hx : x.1 ∈ M then τ ⟨x.1, hx⟩ else true
      have hσ₁₀ : Pu σ₁₀ := fun a _ ↦ by simp [σ₁₀, a.2]
      refine Finset.sum_pos' (fun σ₁ _ ↦ ?_)
        ⟨σ₁₀, Finset.mem_univ _, by
          rw [ite_eq_left hσ₁₀]
          exact mul_pos (spinGlassIndWeight_pos _ _ _ _) (Real.exp_pos _)⟩
      by_cases h1 : Pu σ₁
      · rw [ite_eq_left h1]
        exact (mul_pos (spinGlassIndWeight_pos _ _ _ _) (Real.exp_pos _)).le
      · rw [ite_eq_right h1]
    rw [hnum, hden, mul_div_mul_left _ _ hcoeff_pos.ne']
  have hlaw_w : ∀ s : Bool,
      (condVertexLaw T J β (insert u M) (extendPinning u M hu τ s) w).real {true} =
        (condVertexLaw T J β (insert u M) (extendPinning u M hu τ s) v).real {true} *
          (Bw true / B true) +
        (1 - (condVertexLaw T J β (insert u M) (extendPinning u M hu τ s) v).real {true}) *
          (Bw false / B false) := fun s ↦ by
    let c : Bool → ℝ := fun ξ ↦ A s * Real.exp (β * (if s = ξ then J s(u, v) else 0))
    have hc_pos : ∀ ξ : Bool, 0 < c ξ := fun ξ ↦ mul_pos (hA_pos s) (Real.exp_pos _)
    have hw_eval : (condVertexLaw T J β (insert u M) (extendPinning u M hu τ s) w).real {true} =
        (c true * Bw true + c false * Bw false) / (c true * B true + c false * B false) := by
      rw [condVertexLaw_real_singleton, condPinnedSpinGlassMeasure_real_eval_dec]
      have hnum_split : (∑ σ : V → Bool,
          @ite ℝ ((∀ a : (insert u M : Finset V), σ a.1 = extendPinning u M hu τ s a) ∧ σ w = true)
            (Classical.propDecidable _) (spinGlassIndWeight T J β σ) 0) =
          (∑ σ : V → Bool,
            @ite ℝ ((∀ a : (insert u M : Finset V), σ a.1 = extendPinning u M hu τ s a) ∧
                σ v = true ∧ σ w = true)
              (Classical.propDecidable _) (spinGlassIndWeight T J β σ) 0) +
          (∑ σ : V → Bool,
            @ite ℝ ((∀ a : (insert u M : Finset V), σ a.1 = extendPinning u M hu τ s a) ∧
                σ v = false ∧ σ w = true)
              (Classical.propDecidable _) (spinGlassIndWeight T J β σ) 0) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun σ _ ↦ ?_
        by_cases h1 : (∀ a : (insert u M : Finset V), σ a.1 = extendPinning u M hu τ s a) ∧
            σ w = true
        · by_cases hsv : σ v = true
          · rw [ite_eq_left h1, ite_eq_left ⟨h1.1, hsv, h1.2⟩,
              ite_eq_right (fun hc ↦ Bool.false_ne_true (hc.2.1.symm.trans hsv)), add_zero]
          · have hsvf : σ v = false := Bool.eq_false_iff.mpr hsv
            rw [ite_eq_left h1, ite_eq_right (fun hc ↦ hsv hc.2.1),
              ite_eq_left ⟨h1.1, hsvf, h1.2⟩, zero_add]
        · rw [ite_eq_right h1, ite_eq_right (fun hc ↦ h1 ⟨hc.1, hc.2.2⟩),
            ite_eq_right (fun hc ↦ h1 ⟨hc.1, hc.2.2⟩), add_zero]
      have hden_split : (∑ σ : V → Bool,
          @ite ℝ (∀ a : (insert u M : Finset V), σ a.1 = extendPinning u M hu τ s a)
            (Classical.propDecidable _) (spinGlassIndWeight T J β σ) 0) =
          (∑ σ : V → Bool,
            @ite ℝ ((∀ a : (insert u M : Finset V), σ a.1 = extendPinning u M hu τ s a) ∧
                σ v = true)
              (Classical.propDecidable _) (spinGlassIndWeight T J β σ) 0) +
          (∑ σ : V → Bool,
            @ite ℝ ((∀ a : (insert u M : Finset V), σ a.1 = extendPinning u M hu τ s a) ∧
                σ v = false)
              (Classical.propDecidable _) (spinGlassIndWeight T J β σ) 0) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun σ _ ↦ ?_
        by_cases h1 : ∀ a : (insert u M : Finset V), σ a.1 = extendPinning u M hu τ s a
        · by_cases hsv : σ v = true
          · rw [ite_eq_left h1, ite_eq_left ⟨h1, hsv⟩,
              ite_eq_right (fun hc ↦ Bool.false_ne_true (hc.2.symm.trans hsv)), add_zero]
          · have hsvf : σ v = false := Bool.eq_false_iff.mpr hsv
            rw [ite_eq_left h1, ite_eq_right (fun hc ↦ hsv hc.2),
              ite_eq_left ⟨h1, hsvf⟩, zero_add]
        · rw [ite_eq_right h1, ite_eq_right (fun hc ↦ h1 hc.1),
            ite_eq_right (fun hc ↦ h1 hc.1), add_zero]
      rw [hnum_split, hden_split,
        condVertexLaw_cut_factor T hT J β hadj hw M hu τ s true true,
        condVertexLaw_cut_factor T hT J β hadj hw M hu τ s false true,
        sum_extendPinning_cut_pair T hT J β hadj M hu τ s true,
        sum_extendPinning_cut_pair T hT J β hadj M hu τ s false]
    have hv_eval : (condVertexLaw T J β (insert u M) (extendPinning u M hu τ s) v).real {true} =
        (c true * B true) / (c true * B true + c false * B false) := by
      rw [condVertexLaw_true_eq_div,
        sum_extendPinning_cut_pair T hT J β hadj M hu τ s true,
        sum_extendPinning_cut_pair T hT J β hadj M hu τ s false]
    rw [hw_eval, hv_eval]
    have hden_pos : 0 < c true * B true + c false * B false := by
      have := hc_pos true; have := hc_pos false; have := hB_pos true; have := hB_pos false
      positivity
    have hBt_ne : B true ≠ 0 := (hB_pos true).ne'
    have hBf_ne : B false ≠ 0 := (hB_pos false).ne'
    field_simp [hden_pos.ne', hBt_ne, hBf_ne]
    ring
  rw [hlaw_w true, hlaw_w false, hqv true, hqv false]
  ring

/-- **Theorem `thrm:PairwiseInfluenceBound` (`\eqref{thrm:PairwiseInfluenceBound}`)**:
On any finite tree `T` with edge couplings `J` and inverse temperature `β`, for any two vertices
`u, w : V` and any boundary pinning `(M, τ)` on `M ⊆ V \ {u, w}`,
`‖μ_w(· | (M, τ), (u, +1)) - μ_w(· | (M, τ), (u, -1))‖_TV ≤ ∏_{e ∈ path(u, w)} Γ_e`. -/
theorem pairwiseInfluenceBound {V : Type*} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) (hT : T.IsTree) (J : Sym2 V → ℝ) (β : ℝ)
    (u w : V) (M : Finset V) (hu : u ∉ M) (hw : w ∉ M) (τ : M → Bool) :
    (1 / 2 : ℝ) * ∑ b : Bool,
      |(condVertexLaw T J β (insert u M) (extendPinning u M hu τ true) w).real {b} -
       (condVertexLaw T J β (insert u M) (extendPinning u M hu τ false) w).real {b}| ≤
      ∏ e ∈ treePathEdges T u w, edgeInfluence β (J e) := by
  rw [condVertexLaw_tv_eq_abs_sub]
  suffices hmain : ∀ (k : ℕ) (u w : V) (hu : u ∉ M) (hw : w ∉ M),
      (treePathEdges T u w).card = k →
      |(condVertexLaw T J β (insert u M) (extendPinning u M hu τ true) w).real {true} -
       (condVertexLaw T J β (insert u M) (extendPinning u M hu τ false) w).real {true}| ≤
        ∏ e ∈ treePathEdges T u w, edgeInfluence β (J e) from
    hmain (treePathEdges T u w).card u w hu hw rfl
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro u w hu hw hcard
    by_cases huw : u = w
    · subst huw
      rw [treePathEdges_self T hT u, Finset.prod_empty]
      have h_true : (condVertexLaw T J β (insert u M) (extendPinning u M hu τ true) u).real {true} =
          1 := by
        rw [condVertexLaw_real_singleton, condPinnedSpinGlassMeasure_real_eval_dec]
        have heq : (∑ σ : V → Bool,
            @ite ℝ ((∀ a : (insert u M : Finset V), σ a.1 = extendPinning u M hu τ true a) ∧
                σ u = true)
              (Classical.propDecidable _) (spinGlassIndWeight T J β σ) 0) =
            ∑ σ : V → Bool,
              @ite ℝ (∀ a : (insert u M : Finset V), σ a.1 = extendPinning u M hu τ true a)
                (Classical.propDecidable _) (spinGlassIndWeight T J β σ) 0 := by
          refine Finset.sum_congr rfl fun σ _ ↦ ?_
          by_cases h1 : ∀ a : (insert u M : Finset V), σ a.1 = extendPinning u M hu τ true a
          · have h2 : σ u = true := ((forall_extendPinning_iff u M hu τ true σ).mp h1).2
            rw [ite_eq_left ⟨h1, h2⟩, ite_eq_left h1]
          · rw [ite_eq_right (fun hc ↦ h1 hc.1), ite_eq_right h1]
        have hpos : 0 < ∑ σ : V → Bool,
            @ite ℝ (∀ a : (insert u M : Finset V), σ a.1 = extendPinning u M hu τ true a)
              (Classical.propDecidable _) (spinGlassIndWeight T J β σ) 0 := by
          have hp := pinnedSpinGlassWeight_pos T J β (insert u M) (extendPinning u M hu τ true)
          rw [pinnedSpinGlassWeight_def] at hp
          refine hp.trans_eq ?_
          exact Finset.sum_congr (Finset.ext fun _ ↦ by simp only [Finset.mem_univ]) fun σ _ ↦ by
            by_cases h1 : ∀ a : (insert u M : Finset V), σ a.1 = extendPinning u M hu τ true a
            · rw [ite_eq_left h1, ite_eq_left h1]
            · rw [ite_eq_right h1, ite_eq_right h1]
        rw [heq, div_self hpos.ne']
      have h_false :
          (condVertexLaw T J β (insert u M) (extendPinning u M hu τ false) u).real {true} =
          0 := by
        rw [condVertexLaw_real_singleton, condPinnedSpinGlassMeasure_real_eval_dec]
        have heq : (∑ σ : V → Bool,
            @ite ℝ ((∀ a : (insert u M : Finset V), σ a.1 = extendPinning u M hu τ false a) ∧
                σ u = true)
              (Classical.propDecidable _) (spinGlassIndWeight T J β σ) 0) = 0 := by
          refine Finset.sum_eq_zero fun σ _ ↦ ?_
          refine ite_eq_right fun ⟨h1, h2⟩ ↦ ?_
          have h3 : σ u = false := ((forall_extendPinning_iff u M hu τ false σ).mp h1).2
          exact Bool.false_ne_true (h3.symm.trans h2)
        rw [heq, zero_div]
      rw [h_true, h_false]
      norm_num
    · obtain ⟨v, hadj, hcomp, hedges_uw, hnot_mem, hlt⟩ := treePathEdges_first_step T hT huw
      by_cases hv : v ∈ M
      · rw [condVertexLaw_cut_pinned_eq T hT J β hadj hcomp M hu hv τ, sub_self, abs_zero]
        exact Finset.prod_nonneg fun e _ ↦ edgeInfluence_nonneg β (J e)
      · rw [condVertexLaw_cut_unpinned_sub T hT J β hadj hcomp M hu hv τ, abs_mul,
          hedges_uw, Finset.prod_insert hnot_mem]
        have hstep1 := condVertexLaw_adjacent_sub_le T hT J β hadj M hu hv τ
        have hstep2 := ih (treePathEdges T v w).card (hcard ▸ hlt) v w hv hw rfl
        exact mul_le_mul hstep1 hstep2 (abs_nonneg _) (edgeInfluence_nonneg β (J s(u, v)))

end PairwiseInfluence

end Papers.arxiv_2302_11657
