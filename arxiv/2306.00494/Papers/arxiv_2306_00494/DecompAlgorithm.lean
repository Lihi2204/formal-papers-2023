module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Moises Ponce, Rebekah Herrman, Phillip C.
   Lotshaw, Sarah Powers, George Siopsis, Travis Humble, James Ostrowski, "Graph decomposition
   techniques for solving combinatorial optimization problems with variational quantum
   algorithms", arXiv:2306.00494 (v1), https://arxiv.org/abs/2306.00494v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_00494.MaxCutReweighting

/-!
# Iterative Decomposition Algorithms 1–2, Termination Bounds, and Multi-Step MaxCut Guarantees

Formalizes the multi-step graph decomposition algorithm and reweighting
subroutine of `arXiv:2306.00494v1`, Section III.A (lines 500–570) and
Section III.B (lines 602–757) on finite vertex subsets `U : Finset V` inside a fixed ambient
universe:

1. **Subset transport and single-step relations**: `liftSubfinset`, `transportWeightedGraph`,
   `univSubtypeEquiv`, `embedUnivWeightedGraph`, `ApproxDecompStep`, `ExactDecompStep`, and
   `IsDecompTerminal`, together with `isDecompTerminal_of_card_le_one` and
   `isDecompTerminal_iff_forall_not_isSplittingVertexCut`.
2. **Multi-step decomposition traces and iteration bounds**: `ApproxDecompTrace`,
   `ExactDecompTrace`, `maxPatchErr`, strict vertex reduction per step, and the upper bound
   `steps + U₁.card ≤ U₀.card` (hence `steps < Fintype.card V` when `U₀.Nonempty`).
3. **Existence of terminating executions**: `exists_terminating_approxDecompTrace` for arbitrary
   cut thresholds `M : ℕ`, and `exists_terminating_exactDecompTrace_of_le_four` when `M ≤ 4`.
4. **Multi-step MaxCut value and bitstring guarantees**: relaxed upper bound
   `maxWeightedCut W₁ + c ≤ maxWeightedCut W₀`, relaxed error sandwich
   `maxWeightedCut W₀ - E ≤ maxWeightedCut W₁ + c`, exact multi-step preservation
   `maxWeightedCut W₁ + c = maxWeightedCut W₀`, and optimal-bitstring projection equivalence.
5. **Two-step exact `K_{3,3}` execution**: concrete 2-step terminating `ExactDecompTrace 4`
   from `fig3WeightedGraph` (`6` vertices) through `5`- and `4`-vertex graphs ending at `K_4`,
   recovering `maxWeightedCut = 9`.

## Main declarations

- `Papers.arxiv_2306_00494.liftSubfinset`,
  `Papers.arxiv_2306_00494.transportWeightedGraph`,
  `Papers.arxiv_2306_00494.univSubtypeEquiv`,
  `Papers.arxiv_2306_00494.embedUnivWeightedGraph`
- `Papers.arxiv_2306_00494.IsDecompTerminal`,
  `Papers.arxiv_2306_00494.ApproxDecompStep`,
  `Papers.arxiv_2306_00494.ExactDecompStep`
- `Papers.arxiv_2306_00494.ApproxDecompTrace`,
  `Papers.arxiv_2306_00494.ExactDecompTrace`,
  `Papers.arxiv_2306_00494.maxPatchErr`
- `Papers.arxiv_2306_00494.ApproxDecompTrace.steps_add_card_le`,
  `Papers.arxiv_2306_00494.ApproxDecompTrace.steps_lt_card`,
  `Papers.arxiv_2306_00494.ExactDecompTrace.steps_add_card_le`,
  `Papers.arxiv_2306_00494.ExactDecompTrace.steps_lt_card`
- `Papers.arxiv_2306_00494.exists_terminating_approxDecompTrace`,
  `Papers.arxiv_2306_00494.exists_terminating_exactDecompTrace_of_le_four`
- `Papers.arxiv_2306_00494.ApproxDecompTrace.maxWeightedCut_add_le`,
  `Papers.arxiv_2306_00494.ApproxDecompTrace.le_maxWeightedCut_add`
- `Papers.arxiv_2306_00494.ExactDecompTrace.maxWeightedCut_add_eq`,
  `Papers.arxiv_2306_00494.ExactDecompTrace.isMaxWeightedCutBitstring_iff`,
  `Papers.arxiv_2306_00494.ExactDecompTrace.maxWeightedCut_add_eq_of_embedUniv`
- `Papers.arxiv_2306_00494.fig3_two_step_terminating_exactDecompTrace`

## Source correspondence

Corresponds to `Main.tex` (`arXiv:2306.00494v1`):
- Section III.A (`\label{alg:DecompAlg}`, lines 500–570): multi-step
  decomposition loop, termination criteria (`|K| ≥ M` or `|V| ≤ 1`), `≤ |V|` iteration bound,
  relaxed upper-bound guarantee, and exact MaxCut preservation for `M ≤ 4`.
- Section III.B (`\label{subsec:graphdecompexample}`, lines 602–757): multi-step exact reduction
  on `fig3Graph` (`K_{3,3}`), reducing `6 → 5 → 4` (`K_4`) with terminal cut value `3 + 6 = 9`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2306_00494

open Finset

/-! ### 1. Subset Transport, Equivalence Bridges, and Termination Predicates -/

section SubsetTransport

variable {V : Type*}

/-- Lift a sub-finset `S : Finset ↥U` back to `Finset V` along `Subtype.val`. -/
def liftSubfinset (U : Finset V) (S : Finset ↥U) : Finset V :=
  S.map ⟨Subtype.val, Subtype.val_injective⟩

theorem liftSubfinset_def (U : Finset V) (S : Finset ↥U) :
    liftSubfinset U S = S.map ⟨Subtype.val, Subtype.val_injective⟩ := rfl

@[simp]
theorem mem_liftSubfinset {U : Finset V} {S : Finset ↥U} {v : V} :
    v ∈ liftSubfinset U S ↔ ∃ hv : v ∈ U, ⟨v, hv⟩ ∈ S := by
  simp only [liftSubfinset_def, Finset.mem_map, Function.Embedding.coeFn_mk, Subtype.exists]
  exact ⟨fun ⟨a, ha, haS, hav⟩ ↦ hav ▸ ⟨ha, haS⟩, fun ⟨hv, hvS⟩ ↦ ⟨v, hv, hvS, rfl⟩⟩

theorem liftSubfinset_subset {U : Finset V} (S : Finset ↥U) : liftSubfinset U S ⊆ U := by
  intro v hv
  exact (mem_liftSubfinset.mp hv).1

@[simp]
theorem card_liftSubfinset {U : Finset V} (S : Finset ↥U) :
    (liftSubfinset U S).card = S.card := by
  rw [liftSubfinset_def, Finset.card_map]

/-- Canonical vertex bijection `↥(liftSubfinset U S) ≃ ↥S` identifying subtypes of `V` and `↥U`. -/
def liftSubfinsetEquiv {U : Finset V} (S : Finset ↥U) :
    ↥(liftSubfinset U S) ≃ ↥S where
  toFun u := ⟨⟨u.1, (mem_liftSubfinset.mp u.2).1⟩, (mem_liftSubfinset.mp u.2).2⟩
  invFun s := ⟨s.1.1, mem_liftSubfinset.mpr ⟨s.1.2, s.2⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp]
theorem liftSubfinsetEquiv_apply_val {U : Finset V} (S : Finset ↥U) (u : ↥(liftSubfinset U S)) :
    ((liftSubfinsetEquiv S u).1 : V) = u.1 := rfl

@[simp]
theorem liftSubfinsetEquiv_symm_apply_val {U : Finset V} (S : Finset ↥U) (s : ↥S) :
    ((liftSubfinsetEquiv S).symm s).1 = s.1.1 := rfl

/-- Transport a `WeightedSimpleGraph ↥S` onto `↥(liftSubfinset U S)` via `liftSubfinsetEquiv`. -/
def transportWeightedGraph {U : Finset V} (S : Finset ↥U) (W : WeightedSimpleGraph ↥S) :
    WeightedSimpleGraph ↥(liftSubfinset U S) where
  graph := W.graph.comap (liftSubfinsetEquiv S)
  weights := W.weights.submatrix (liftSubfinsetEquiv S) (liftSubfinsetEquiv S)
  isSymm := W.isSymm.submatrix (liftSubfinsetEquiv S)
  eq_zero_of_not_adj _ _ hne hnadj :=
    W.eq_zero_of_not_adj ((liftSubfinsetEquiv S).injective.ne hne) hnadj

@[simp]
theorem transportWeightedGraph_graph {U : Finset V} (S : Finset ↥U)
    (W : WeightedSimpleGraph ↥S) :
    (transportWeightedGraph S W).graph = W.graph.comap (liftSubfinsetEquiv S) := rfl

@[simp]
theorem transportWeightedGraph_weights {U : Finset V} (S : Finset ↥U)
    (W : WeightedSimpleGraph ↥S) (u v : ↥(liftSubfinset U S)) :
    (transportWeightedGraph S W).weights u v =
      W.weights (liftSubfinsetEquiv S u) (liftSubfinsetEquiv S v) := rfl

/-- Transporting `W` to `↥(liftSubfinset U S)` preserves `weightedCut` along
`liftSubfinsetEquiv`. -/
@[simp]
theorem weightedCut_transportWeightedGraph {U : Finset V} (S : Finset ↥U)
    (W : WeightedSimpleGraph ↥S) (z : ↥(liftSubfinset U S) → Bool) :
    weightedCut (transportWeightedGraph S W) z =
      weightedCut W (fun s ↦ z ((liftSubfinsetEquiv S).symm s)) := by
  rw [weightedCut_eq_half_sum_ne, weightedCut_eq_half_sum_ne]
  congr 1
  exact Fintype.sum_equiv (liftSubfinsetEquiv S) _ _ fun u ↦
    Fintype.sum_equiv (liftSubfinsetEquiv S) _ _ fun v ↦ by simp

/-- Transporting `W` to `↥(liftSubfinset U S)` preserves `maxWeightedCut`. -/
@[simp]
theorem maxWeightedCut_transportWeightedGraph {U : Finset V} (S : Finset ↥U)
    (W : WeightedSimpleGraph ↥S) :
    maxWeightedCut (transportWeightedGraph S W) = maxWeightedCut W := by
  refine le_antisymm ?_ ?_
  · exact (maxWeightedCut_le_iff _).mpr fun z ↦ by
      rw [weightedCut_transportWeightedGraph]
      exact weightedCut_le_maxWeightedCut W _
  · exact (maxWeightedCut_le_iff _).mpr fun z ↦ by
      have hle := weightedCut_le_maxWeightedCut (transportWeightedGraph S W)
        (fun u ↦ z (liftSubfinsetEquiv S u))
      have hfn :
          (fun s : ↥S ↦ z (liftSubfinsetEquiv S ((liftSubfinsetEquiv S).symm s))) = z := by
        ext s; simp
      rwa [weightedCut_transportWeightedGraph, hfn] at hle

/-- Bitstring optimality on `transportWeightedGraph S W` agrees with optimality on `W`. -/
theorem isMaxWeightedCutBitstring_transportWeightedGraph_iff {U : Finset V} (S : Finset ↥U)
    (W : WeightedSimpleGraph ↥S) (z : ↥(liftSubfinset U S) → Bool) :
    IsMaxWeightedCutBitstring (transportWeightedGraph S W) z ↔
      IsMaxWeightedCutBitstring W (fun s ↦ z ((liftSubfinsetEquiv S).symm s)) := by
  rw [isMaxWeightedCutBitstring_def, isMaxWeightedCutBitstring_def,
    weightedCut_transportWeightedGraph, maxWeightedCut_transportWeightedGraph]

/-- Canonical equivalence `↥(Finset.univ : Finset V) ≃ V` embedding full graphs into the trace. -/
def univSubtypeEquiv (V : Type*) [Fintype V] : ↥(Finset.univ : Finset V) ≃ V where
  toFun u := u.1
  invFun v := ⟨v, Finset.mem_univ v⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp]
theorem univSubtypeEquiv_apply [Fintype V] (u : ↥(Finset.univ : Finset V)) :
    univSubtypeEquiv V u = u.1 := rfl

@[simp]
theorem univSubtypeEquiv_symm_apply [Fintype V] (v : V) :
    ((univSubtypeEquiv V).symm v).1 = v := rfl

/-- Embed a `WeightedSimpleGraph V` onto `↥(Finset.univ : Finset V)`. -/
def embedUnivWeightedGraph [Fintype V] (W : WeightedSimpleGraph V) :
    WeightedSimpleGraph ↥(Finset.univ : Finset V) where
  graph := W.graph.comap (univSubtypeEquiv V)
  weights := W.weights.submatrix (univSubtypeEquiv V) (univSubtypeEquiv V)
  isSymm := W.isSymm.submatrix (univSubtypeEquiv V)
  eq_zero_of_not_adj _ _ hne hnadj :=
    W.eq_zero_of_not_adj ((univSubtypeEquiv V).injective.ne hne) hnadj

@[simp]
theorem embedUnivWeightedGraph_graph [Fintype V] (W : WeightedSimpleGraph V) :
    (embedUnivWeightedGraph W).graph = W.graph.comap (univSubtypeEquiv V) := rfl

@[simp]
theorem embedUnivWeightedGraph_weights [Fintype V] (W : WeightedSimpleGraph V)
    (u v : ↥(Finset.univ : Finset V)) :
    (embedUnivWeightedGraph W).weights u v = W.weights u.1 v.1 := rfl

@[simp]
theorem weightedCut_embedUnivWeightedGraph [Fintype V] (W : WeightedSimpleGraph V)
    (z : ↥(Finset.univ : Finset V) → Bool) :
    weightedCut (embedUnivWeightedGraph W) z =
      weightedCut W (fun v ↦ z ((univSubtypeEquiv V).symm v)) := by
  rw [weightedCut_eq_half_sum_ne, weightedCut_eq_half_sum_ne]
  congr 1
  exact Fintype.sum_equiv (univSubtypeEquiv V) _ _ fun u ↦
    Fintype.sum_equiv (univSubtypeEquiv V) _ _ fun v ↦ by
      have hu : (univSubtypeEquiv V).symm u.1 = u := Subtype.ext rfl
      have hv : (univSubtypeEquiv V).symm v.1 = v := Subtype.ext rfl
      simp [hu, hv]

@[simp]
theorem maxWeightedCut_embedUnivWeightedGraph [Fintype V] (W : WeightedSimpleGraph V) :
    maxWeightedCut (embedUnivWeightedGraph W) = maxWeightedCut W := by
  refine le_antisymm ?_ ?_
  · exact (maxWeightedCut_le_iff _).mpr fun z ↦ by
      rw [weightedCut_embedUnivWeightedGraph]
      exact weightedCut_le_maxWeightedCut W _
  · exact (maxWeightedCut_le_iff _).mpr fun z ↦ by
      have hle := weightedCut_le_maxWeightedCut (embedUnivWeightedGraph W)
        (fun u ↦ z (univSubtypeEquiv V u))
      have hfn : (fun v : V ↦ z (univSubtypeEquiv V ((univSubtypeEquiv V).symm v))) = z := by
        ext v; rfl
      rwa [weightedCut_embedUnivWeightedGraph, hfn] at hle

/-- Bitstring optimality on `embedUnivWeightedGraph W` agrees with optimality on `W`. -/
theorem isMaxWeightedCutBitstring_embedUnivWeightedGraph_iff [Fintype V]
    (W : WeightedSimpleGraph V) (z : ↥(Finset.univ : Finset V) → Bool) :
    IsMaxWeightedCutBitstring (embedUnivWeightedGraph W) z ↔
      IsMaxWeightedCutBitstring W (fun v ↦ z ((univSubtypeEquiv V).symm v)) := by
  rw [isMaxWeightedCutBitstring_def, isMaxWeightedCutBitstring_def,
    weightedCut_embedUnivWeightedGraph, maxWeightedCut_embedUnivWeightedGraph]

end SubsetTransport

section Termination

variable {V : Type*}

/-- Algorithm 1 termination condition (`\label{alg:DecompAlg}`, lines 500 & 514):
either at most one vertex remains or every splitting vertex cut has size at least `M`. -/
def IsDecompTerminal (M : ℕ) (U : Finset V) (G : SimpleGraph ↥U) : Prop :=
  U.card ≤ 1 ∨ ∀ K : Finset ↥U, IsSplittingVertexCut G (K : Set ↥U) → M ≤ K.card

theorem isDecompTerminal_def (M : ℕ) (U : Finset V) (G : SimpleGraph ↥U) :
    IsDecompTerminal M U G ↔
      U.card ≤ 1 ∨ ∀ K : Finset ↥U, IsSplittingVertexCut G (K : Set ↥U) → M ≤ K.card := Iff.rfl

/-- When `U.card ≤ 1`, no splitting vertex cut exists on `↥U`. -/
theorem not_isSplittingVertexCut_of_card_le_one {U : Finset V}
    (hU : U.card ≤ 1) (G : SimpleGraph ↥U) (K : Finset ↥U) :
    ¬ IsSplittingVertexCut G (K : Set ↥U) := by
  intro hK
  have hsub : Subsingleton ↑((K : Set ↥U)ᶜ) := by
    refine ⟨fun x y ↦ Subtype.ext ?_⟩
    have hcard : Fintype.card ↥U ≤ 1 := by simpa [Fintype.card_coe] using hU
    exact (Fintype.card_le_one_iff_subsingleton.mp hcard).elim x.1 y.1
  exact hK.2 fun u v ↦ (Subsingleton.elim u v) ▸ .rfl

/-- `IsDecompTerminal M U G` holds iff every splitting vertex cut of `G` has size at least `M`. -/
theorem isDecompTerminal_iff_forall_not_isSplittingVertexCut (M : ℕ)
    (U : Finset V) (G : SimpleGraph ↥U) :
    IsDecompTerminal M U G ↔
      ∀ K : Finset ↥U, IsSplittingVertexCut G (K : Set ↥U) → M ≤ K.card := by
  refine ⟨fun h K hK ↦ ?_, Or.inr⟩
  rcases h with hcard | hall
  · exact (not_isSplittingVertexCut_of_card_le_one hcard G K hK).elim
  · exact hall K hK

/-- Any graph with `U.card ≤ 1` satisfies `IsDecompTerminal M U G`. -/
theorem isDecompTerminal_of_card_le_one (M : ℕ) {U : Finset V}
    (hU : U.card ≤ 1) (G : SimpleGraph ↥U) : IsDecompTerminal M U G :=
  Or.inl hU

private lemma not_isSplittingVertexCut_top {α : Type*} (K : Set α) :
    ¬ IsSplittingVertexCut (⊤ : SimpleGraph α) K := by
  intro hK
  exact hK.2 fun u v ↦ by
    by_cases huv : u = v
    · subst huv; exact .rfl
    · exact SimpleGraph.Adj.reachable (Subtype.coe_ne_coe.mpr huv)

/-- Equivalence transfer of `IsSplittingVertexCut` along a graph isomorphism `e : G ≃g H`. -/
theorem isSplittingVertexCut_of_iso {α β : Type*} {G : SimpleGraph α} {H : SimpleGraph β}
    (e : G ≃g H) {K : Finset α} :
    IsSplittingVertexCut G (K : Set α) ↔
      IsSplittingVertexCut H ((K.map e.toEquiv.toEmbedding : Finset β) : Set β) := by
  have himg : ((K.map e.toEquiv.toEmbedding : Finset β) : Set β) = e '' (K : Set α) := by
    simp [Finset.coe_map]
  rw [himg]
  let φ : G.induce (K : Set α)ᶜ ≃g H.induce (e '' (K : Set α))ᶜ :=
    { toFun := fun x ↦ ⟨e x.1, fun ⟨u, hu, hue⟩ ↦ x.2 (e.injective hue ▸ hu)⟩
      invFun := fun y ↦ ⟨e.symm y.1, fun h ↦ y.2 ⟨e.symm y.1, h, e.apply_symm_apply y.1⟩⟩
      left_inv := fun x ↦ Subtype.ext (e.symm_apply_apply x.1)
      right_inv := fun y ↦ Subtype.ext (e.apply_symm_apply y.1)
      map_rel_iff' := e.map_adj_iff }
  refine ⟨fun ⟨⟨x⟩, hnp⟩ ↦ ⟨⟨φ x⟩, fun hpre ↦ hnp (φ.preconnected_iff.mpr hpre)⟩,
    fun ⟨⟨y⟩, hnp⟩ ↦ ⟨⟨φ.symm y⟩, fun hpre ↦ hnp (φ.preconnected_iff.mp hpre)⟩⟩

end Termination

/-! ### 2. Single-Step Relations and Multi-Step Iteration Traces (Algorithms 1 & 2) -/

section MaxPatchErr

/-- Worst-case patch error `max_{s : ι → Bool} err s` for a finite cut assignment error function. -/
noncomputable def maxPatchErr {ι : Type*} [Fintype ι] (err : (ι → Bool) → ℝ) : ℝ :=
  by classical exact (Finset.univ.image err).max' (Finset.univ_nonempty.image err)

/-- Every assignment error `err s` is bounded above by `maxPatchErr err`. -/
theorem le_maxPatchErr {ι : Type*} [Fintype ι] (err : (ι → Bool) → ℝ) (s : ι → Bool) :
    err s ≤ maxPatchErr err := by
  classical
  unfold maxPatchErr
  exact Finset.le_max' _ _ (Finset.mem_image_of_mem err (Finset.mem_univ s))

/-- If `err` is pointwise nonnegative, then `0 ≤ maxPatchErr err`. -/
theorem maxPatchErr_nonneg {ι : Type*} [Fintype ι] {err : (ι → Bool) → ℝ}
    (herr : ∀ s, 0 ≤ err s) : 0 ≤ maxPatchErr err :=
  (herr (fun _ ↦ false)).trans (le_maxPatchErr err _)

@[simp]
theorem maxPatchErr_zero {ι : Type*} [Fintype ι] :
    maxPatchErr (fun _ : ι → Bool ↦ (0 : ℝ)) = 0 := by
  classical
  let f : (ι → Bool) → ℝ := fun _ ↦ 0
  change (Finset.univ.image f).max' (Finset.univ_nonempty.image f) = 0
  have hmem : (0 : ℝ) ∈ Finset.univ.image f :=
    Finset.mem_image_of_mem f (Finset.mem_univ (fun _ ↦ false))
  have hle : ∀ y ∈ Finset.univ.image f, y ≤ (0 : ℝ) := fun y hy ↦ by
    obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hy
    exact le_rfl
  exact le_antisymm ((Finset.max'_le_iff _ _).mpr hle) (Finset.le_max' _ _ hmem)

end MaxPatchErr

section Traces

variable {V : Type*} [DecidableEq V]

/-- Single approximate decomposition step of Algorithms 1–2 with cut-size threshold `K.card < M`,
balanced split `V₂.card ≤ V₁.card`, LP patch `(what, chat, err)`, and worst-case step error
`stepErr = maxPatchErr err`. -/
structure ApproxDecompStep (M : ℕ) {U₀ : Finset V} (W₀ : WeightedSimpleGraph ↥U₀)
    (U₁ : Finset V) (W₁ : WeightedSimpleGraph ↥U₁) (chat stepErr : ℝ) where
  /-- Separated kept vertex set inside `U₀`. -/
  V₁ : Finset ↥U₀
  /-- Separated removed vertex set inside `U₀`. -/
  V₂ : Finset ↥U₀
  /-- Cut set inside `U₀`. -/
  K : Finset ↥U₀
  /-- `(V₁, V₂, K)` is a vertex separation of `W₀.graph`. -/
  sep : VertexSeparation W₀.graph V₁ V₂ K
  /-- Balancedness condition `|V₂| ≤ |V₁|` (`\label{alg:DecompAlg}`, line 512). -/
  balanced : V₂.card ≤ V₁.card
  /-- Cut-size threshold `|K| < M` (`\label{alg:DecompAlg}`, line 514). -/
  cut_lt : K.card < M
  /-- Reweighting matrix on `K`. -/
  what : Matrix K K ℝ
  /-- Nonnegative patch error function `s ↦ err s` over cut assignments. -/
  err : (K → Bool) → ℝ
  /-- Relaxed patch relation `\eqref{eq:soq_approx}` (`cutPatchVal + chat + err = subproblem`). -/
  approx : IsApproxMaxCutPatch (subproblemMaxCut W₀ V₂ K) what chat err
  /-- Worst-case step error equals `maxPatchErr err`. -/
  stepErr_eq : stepErr = maxPatchErr err
  /-- Next vertex subset `U₁` equals `V₁ ∪ K` lifted to `V`. -/
  next_U : liftSubfinset U₀ (V₁ ∪ K) = U₁
  /-- Next weighted graph `W₁` is the transported `patchMaxCutGraph`. -/
  next_W : W₁ = next_U ▸ transportWeightedGraph (V₁ ∪ K)
    (patchMaxCutGraph W₀ V₁ K what approx.1)

/-- Single exact decomposition step of Algorithms 1–2 for `K.card ≤ 3`, using
`reweightedMaxCutGraph` and `reweightedMaxCutOffset` with zero patch error. -/
structure ExactDecompStep (M : ℕ) {U₀ : Finset V} (W₀ : WeightedSimpleGraph ↥U₀)
    (U₁ : Finset V) (W₁ : WeightedSimpleGraph ↥U₁) (chat : ℝ) where
  /-- Separated kept vertex set inside `U₀`. -/
  V₁ : Finset ↥U₀
  /-- Separated removed vertex set inside `U₀`. -/
  V₂ : Finset ↥U₀
  /-- Cut set inside `U₀`. -/
  K : Finset ↥U₀
  /-- `(V₁, V₂, K)` is a vertex separation of `W₀.graph`. -/
  sep : VertexSeparation W₀.graph V₁ V₂ K
  /-- Balancedness condition `|V₂| ≤ |V₁|`. -/
  balanced : V₂.card ≤ V₁.card
  /-- Cut-size threshold `|K| < M`. -/
  cut_lt : K.card < M
  /-- Exact reweighting regime `|K| ≤ 3`. -/
  cut_le_three : K.card ≤ 3
  /-- Offset `chat` equals the unique `reweightedMaxCutOffset`. -/
  offset_eq : chat = reweightedMaxCutOffset W₀ V₂ K cut_le_three
  /-- Next vertex subset `U₁` equals `V₁ ∪ K` lifted to `V`. -/
  next_U : liftSubfinset U₀ (V₁ ∪ K) = U₁
  /-- Next weighted graph `W₁` is the transported `reweightedMaxCutGraph`. -/
  next_W : W₁ = next_U ▸ transportWeightedGraph (V₁ ∪ K)
    (reweightedMaxCutGraph W₀ V₁ V₂ K cut_le_three)

/-- Every `ExactDecompStep` induces an `ApproxDecompStep` with `stepErr = 0`. -/
noncomputable def ExactDecompStep.toApproxDecompStep {M : ℕ} {U₀ U₁ : Finset V}
    {W₀ : WeightedSimpleGraph ↥U₀} {W₁ : WeightedSimpleGraph ↥U₁} {chat : ℝ}
    (h : ExactDecompStep M W₀ U₁ W₁ chat) : ApproxDecompStep M W₀ U₁ W₁ chat 0 := by
  have hspec := isMaxCutPatch_reweightedMaxCutWeights W₀ h.V₂ h.K h.cut_le_three
  have happrox : IsApproxMaxCutPatch (subproblemMaxCut W₀ h.V₂ h.K)
      (reweightedMaxCutWeights W₀ h.V₂ h.K h.cut_le_three) chat (fun _ ↦ 0) :=
    ⟨hspec.1, hspec.2.1, fun _ ↦ le_rfl, fun s ↦ by
      simpa [h.offset_eq] using hspec.2.2 s⟩
  exact ⟨h.V₁, h.V₂, h.K, h.sep, h.balanced, h.cut_lt,
    reweightedMaxCutWeights W₀ h.V₂ h.K h.cut_le_three, fun _ ↦ 0,
    happrox, maxPatchErr_zero.symm, h.next_U, h.next_W⟩

/-- Nonnegativity of `stepErr` in an `ApproxDecompStep`. -/
theorem ApproxDecompStep.stepErr_nonneg {M : ℕ} {U₀ U₁ : Finset V}
    {W₀ : WeightedSimpleGraph ↥U₀} {W₁ : WeightedSimpleGraph ↥U₁} {chat stepErr : ℝ}
    (h : ApproxDecompStep M W₀ U₁ W₁ chat stepErr) : 0 ≤ stepErr :=
  h.stepErr_eq ▸ maxPatchErr_nonneg h.approx.2.2.1

/-- Pointwise bound `h.err s ≤ stepErr` in an `ApproxDecompStep`. -/
theorem ApproxDecompStep.err_le {M : ℕ} {U₀ U₁ : Finset V}
    {W₀ : WeightedSimpleGraph ↥U₀} {W₁ : WeightedSimpleGraph ↥U₁} {chat stepErr : ℝ}
    (h : ApproxDecompStep M W₀ U₁ W₁ chat stepErr) (s : h.K → Bool) :
    h.err s ≤ stepErr :=
  (le_maxPatchErr h.err s).trans_eq h.stepErr_eq.symm

/-- Inductive multi-step trace of approximate decomposition iterations,
tracking step count `steps`, accumulated scalar offset `totalOffset`, and accumulated worst-case
error `totalError`. -/
inductive ApproxDecompTrace (M : ℕ) :
    ∀ {U₀ U₁ : Finset V}, WeightedSimpleGraph ↥U₀ → WeightedSimpleGraph ↥U₁ →
      ℕ → ℝ → ℝ → Prop where
  | nil {U : Finset V} (W : WeightedSimpleGraph ↥U) :
      ApproxDecompTrace M W W 0 0 0
  | snoc {U₀ U₁ U₂ : Finset V} {W₀ : WeightedSimpleGraph ↥U₀}
      {W₁ : WeightedSimpleGraph ↥U₁} {W₂ : WeightedSimpleGraph ↥U₂}
      {n : ℕ} {c₁ e₁ c₂ e₂ : ℝ} :
      ApproxDecompTrace M W₀ W₁ n c₁ e₁ →
      ApproxDecompStep M W₁ U₂ W₂ c₂ e₂ →
      ApproxDecompTrace M W₀ W₂ (n + 1) (c₁ + c₂) (e₁ + e₂)

/-- Inductive multi-step trace of exact decomposition iterations (`|K| ≤ 3`), tracking step count
`steps` and accumulated scalar offset `totalOffset`. -/
inductive ExactDecompTrace (M : ℕ) :
    ∀ {U₀ U₁ : Finset V}, WeightedSimpleGraph ↥U₀ → WeightedSimpleGraph ↥U₁ →
      ℕ → ℝ → Prop where
  | nil {U : Finset V} (W : WeightedSimpleGraph ↥U) :
      ExactDecompTrace M W W 0 0
  | snoc {U₀ U₁ U₂ : Finset V} {W₀ : WeightedSimpleGraph ↥U₀}
      {W₁ : WeightedSimpleGraph ↥U₁} {W₂ : WeightedSimpleGraph ↥U₂}
      {n : ℕ} {c₁ c₂ : ℝ} :
      ExactDecompTrace M W₀ W₁ n c₁ →
      ExactDecompStep M W₁ U₂ W₂ c₂ →
      ExactDecompTrace M W₀ W₂ (n + 1) (c₁ + c₂)

/-- Single-step vertex-count reduction and subset containment for `ApproxDecompStep`. -/
theorem ApproxDecompStep.card_add_removed {M : ℕ} {U₀ U₁ : Finset V}
    {W₀ : WeightedSimpleGraph ↥U₀} {W₁ : WeightedSimpleGraph ↥U₁} {chat stepErr : ℝ}
    (h : ApproxDecompStep M W₀ U₁ W₁ chat stepErr) :
    U₁.card + h.V₂.card = U₀.card ∧ U₁.card < U₀.card ∧ 1 ≤ U₁.card ∧ U₁ ⊆ U₀ := by
  have hU₁ : U₁.card = (h.V₁ ∪ h.K).card :=
    (congrArg Finset.card h.next_U.symm).trans (card_liftSubfinset _)
  have hsub : U₁ ⊆ U₀ := by
    intro v hv
    rw [← h.next_U] at hv
    exact liftSubfinset_subset _ hv
  have hadd : U₁.card + h.V₂.card = U₀.card := by
    rw [hU₁, Finset.card_union_of_disjoint h.sep.disjoint_V₁_K]
    have hcard := h.sep.card_add
    rw [Fintype.card_coe] at hcard
    omega
  have hlt : U₁.card < U₀.card := by
    have hpos : 0 < h.V₂.card := Finset.card_pos.mpr h.sep.nonempty_V₂
    omega
  have h1 : 1 ≤ U₁.card := by
    rw [hU₁]
    have hne : (h.V₁ ∪ h.K).Nonempty := ⟨h.sep.nonempty_V₁.choose,
      Finset.mem_union_left h.K h.sep.nonempty_V₁.choose_spec⟩
    exact Finset.card_pos.mpr hne
  exact ⟨hadd, hlt, h1, hsub⟩

/-- Single-step vertex-count reduction and subset containment for `ExactDecompStep`. -/
theorem ExactDecompStep.card_add_removed {M : ℕ} {U₀ U₁ : Finset V}
    {W₀ : WeightedSimpleGraph ↥U₀} {W₁ : WeightedSimpleGraph ↥U₁} {chat : ℝ}
    (h : ExactDecompStep M W₀ U₁ W₁ chat) :
    U₁.card + h.V₂.card = U₀.card ∧ U₁.card < U₀.card ∧ 1 ≤ U₁.card ∧ U₁ ⊆ U₀ :=
  h.toApproxDecompStep.card_add_removed

/-- Multi-step vertex-count bound (`\label{alg:DecompAlg}`, L500): across `steps` approximate
iterations from `U₀` to `U₁`, `steps + U₁.card ≤ U₀.card`, `U₁ ⊆ U₀`, and `0 ≤ totalError`. -/
theorem ApproxDecompTrace.steps_add_card_le {M : ℕ} {U₀ U₁ : Finset V}
    {W₀ : WeightedSimpleGraph ↥U₀} {W₁ : WeightedSimpleGraph ↥U₁}
    {steps : ℕ} {totalOffset totalError : ℝ}
    (ht : ApproxDecompTrace M W₀ W₁ steps totalOffset totalError) :
    steps + U₁.card ≤ U₀.card ∧ U₁ ⊆ U₀ ∧ 0 ≤ totalError := by
  induction ht with
  | nil _ => exact ⟨by omega, Finset.Subset.rfl, le_rfl⟩
  | snoc _ hstep ih =>
    obtain ⟨_, hlt, _, hsub⟩ := hstep.card_add_removed
    refine ⟨by omega, hsub.trans ih.2.1, add_nonneg ih.2.2 hstep.stepErr_nonneg⟩

/-- Whenever `1 ≤ steps`, the decomposed vertex set `U₁` has strictly fewer vertices than `U₀`
(`\label{alg:DecompAlg}`, L502). -/
theorem ApproxDecompTrace.card_lt_of_pos {M : ℕ} {U₀ U₁ : Finset V}
    {W₀ : WeightedSimpleGraph ↥U₀} {W₁ : WeightedSimpleGraph ↥U₁}
    {steps : ℕ} {totalOffset totalError : ℝ}
    (ht : ApproxDecompTrace M W₀ W₁ steps totalOffset totalError) (hpos : 0 < steps) :
    U₁.card < U₀.card := by
  have hle := ht.steps_add_card_le.1
  omega

/-- Iteration upper bound (`\label{alg:DecompAlg}`, L500): if `U₀.Nonempty`, then every trace
requires strictly fewer than `|U₀|` (and hence at most `|V|`) iterations. -/
theorem ApproxDecompTrace.steps_lt_card [Fintype V] {M : ℕ} {U₀ U₁ : Finset V}
    {W₀ : WeightedSimpleGraph ↥U₀} {W₁ : WeightedSimpleGraph ↥U₁}
    {steps : ℕ} {totalOffset totalError : ℝ}
    (ht : ApproxDecompTrace M W₀ W₁ steps totalOffset totalError) (hU₀ : U₀.Nonempty) :
    steps < U₀.card ∧ steps ≤ Fintype.card V := by
  have hadd := ht.steps_add_card_le.1
  have hcard_le : U₀.card ≤ Fintype.card V := Finset.card_le_univ U₀
  cases ht with
  | nil _ => exact ⟨Finset.card_pos.mpr hU₀, Nat.zero_le _⟩
  | snoc _ hstep =>
    have h1 : 1 ≤ U₁.card := hstep.card_add_removed.2.2.1
    exact ⟨by omega, by omega⟩

/-- Exact multi-step vertex-count bound (`steps + U₁.card ≤ U₀.card`). -/
theorem ExactDecompTrace.steps_add_card_le {M : ℕ} {U₀ U₁ : Finset V}
    {W₀ : WeightedSimpleGraph ↥U₀} {W₁ : WeightedSimpleGraph ↥U₁}
    {steps : ℕ} {totalOffset : ℝ} (ht : ExactDecompTrace M W₀ W₁ steps totalOffset) :
    steps + U₁.card ≤ U₀.card ∧ U₁ ⊆ U₀ := by
  induction ht with
  | nil _ => exact ⟨by omega, Finset.Subset.rfl⟩
  | snoc _ hstep ih =>
    obtain ⟨_, hlt, _, hsub⟩ := hstep.card_add_removed
    exact ⟨by omega, hsub.trans ih.2⟩

/-- Exact multi-step strict vertex reduction when `0 < steps`. -/
theorem ExactDecompTrace.card_lt_of_pos {M : ℕ} {U₀ U₁ : Finset V}
    {W₀ : WeightedSimpleGraph ↥U₀} {W₁ : WeightedSimpleGraph ↥U₁}
    {steps : ℕ} {totalOffset : ℝ} (ht : ExactDecompTrace M W₀ W₁ steps totalOffset)
    (hpos : 0 < steps) : U₁.card < U₀.card := by
  have hle := ht.steps_add_card_le.1
  omega

/-- Exact multi-step iteration upper bound (`steps < U₀.card` and `steps ≤ Fintype.card V`). -/
theorem ExactDecompTrace.steps_lt_card [Fintype V] {M : ℕ} {U₀ U₁ : Finset V}
    {W₀ : WeightedSimpleGraph ↥U₀} {W₁ : WeightedSimpleGraph ↥U₁}
    {steps : ℕ} {totalOffset : ℝ} (ht : ExactDecompTrace M W₀ W₁ steps totalOffset)
    (hU₀ : U₀.Nonempty) : steps < U₀.card ∧ steps ≤ Fintype.card V := by
  have hadd := ht.steps_add_card_le.1
  have hcard_le : U₀.card ≤ Fintype.card V := Finset.card_le_univ U₀
  cases ht with
  | nil _ => exact ⟨Finset.card_pos.mpr hU₀, Nat.zero_le _⟩
  | snoc _ hstep =>
    have h1 : 1 ≤ U₁.card := hstep.card_add_removed.2.2.1
    exact ⟨by omega, by omega⟩

end Traces

/-! ### 3. Existence of Complete Terminating Executions (Algorithms 1 & 2) -/

section TerminationExistence

variable {V : Type*} [DecidableEq V]

private lemma approxDecompTrace_cons {M : ℕ} {U₀ U₁ U₂ : Finset V}
    {W₀ : WeightedSimpleGraph ↥U₀} {W₁ : WeightedSimpleGraph ↥U₁}
    {W₂ : WeightedSimpleGraph ↥U₂} {n : ℕ} {c₁ c₂ e₁ e₂ : ℝ}
    (hstep : ApproxDecompStep M W₀ U₁ W₁ c₁ e₁)
    (ht : ApproxDecompTrace M W₁ W₂ n c₂ e₂) :
    ApproxDecompTrace M W₀ W₂ (n + 1) (c₁ + c₂) (e₁ + e₂) := by
  induction ht generalizing U₀ W₀ c₁ e₁ with
  | nil _ =>
    simpa using ApproxDecompTrace.snoc (ApproxDecompTrace.nil W₀) hstep
  | snoc _ hstep' ih =>
    simpa [Nat.add_assoc, add_assoc] using ApproxDecompTrace.snoc (ih hstep) hstep'

private lemma exactDecompTrace_cons {M : ℕ} {U₀ U₁ U₂ : Finset V}
    {W₀ : WeightedSimpleGraph ↥U₀} {W₁ : WeightedSimpleGraph ↥U₁}
    {W₂ : WeightedSimpleGraph ↥U₂} {n : ℕ} {c₁ c₂ : ℝ}
    (hstep : ExactDecompStep M W₀ U₁ W₁ c₁) (ht : ExactDecompTrace M W₁ W₂ n c₂) :
    ExactDecompTrace M W₀ W₂ (n + 1) (c₁ + c₂) := by
  induction ht generalizing U₀ W₀ c₁ with
  | nil _ =>
    simpa using ExactDecompTrace.snoc (ExactDecompTrace.nil W₀) hstep
  | snoc _ hstep' ih =>
    simpa [Nat.add_assoc, add_assoc] using ExactDecompTrace.snoc (ih hstep) hstep'

private noncomputable def minSubproblemMaxCut {U : Finset V} (W : WeightedSimpleGraph ↥U)
    (V₂ K : Finset ↥U) : ℝ :=
  by
    classical
    exact (Finset.univ.image (subproblemMaxCut W V₂ K)).min'
      (Finset.univ_nonempty.image (subproblemMaxCut W V₂ K))

private lemma minSubproblemMaxCut_le {U : Finset V} (W : WeightedSimpleGraph ↥U)
    (V₂ K : Finset ↥U) (s : K → Bool) :
    minSubproblemMaxCut W V₂ K ≤ subproblemMaxCut W V₂ K s := by
  classical
  unfold minSubproblemMaxCut
  exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ s))

private lemma exists_terminating_approx_aux (M : ℕ) :
    ∀ (m : ℕ) {U : Finset V} (W : WeightedSimpleGraph ↥U),
      U.card ≤ m → U.Nonempty →
      ∃ (U' : Finset V) (W' : WeightedSimpleGraph ↥U') (steps : ℕ) (c E : ℝ),
        ApproxDecompTrace M W W' steps c E ∧ IsDecompTerminal M U' W'.graph ∧
        steps < U.card := by
  intro m
  induction m with
  | zero =>
    intro U W hle hne
    have hpos : 0 < U.card := Finset.card_pos.mpr hne
    omega
  | succ m ih =>
    intro U W hle hne
    by_cases hterm : IsDecompTerminal M U W.graph
    · exact ⟨U, W, 0, 0, 0, ApproxDecompTrace.nil W, hterm, Finset.card_pos.mpr hne⟩
    · simp only [IsDecompTerminal, not_or, not_le, not_forall] at hterm
      obtain ⟨_, K, hK, hKlt⟩ := hterm
      obtain ⟨V₁, V₂, hsep, hbal⟩ := exists_balanced_vertexSeparation_of_isSplittingVertexCut hK
      let chat : ℝ := minSubproblemMaxCut W V₂ K
      let err : (K → Bool) → ℝ := fun s ↦ subproblemMaxCut W V₂ K s - chat
      have herr_nn : ∀ s : K → Bool, 0 ≤ err s := fun s ↦
        sub_nonneg.mpr (minSubproblemMaxCut_le W V₂ K s)
      have happrox : IsApproxMaxCutPatch (subproblemMaxCut W V₂ K) 0 chat err := by
        refine ⟨Matrix.isSymm_zero, fun _ ↦ rfl, herr_nn, fun s ↦ ?_⟩
        rw [cutPatchVal_def]
        simp [err]
      let U₁ : Finset V := liftSubfinset U (V₁ ∪ K)
      let W₁ : WeightedSimpleGraph ↥U₁ :=
        transportWeightedGraph (V₁ ∪ K) (patchMaxCutGraph W V₁ K 0 happrox.1)
      have hstep : ApproxDecompStep M W U₁ W₁ chat (maxPatchErr err) :=
        ⟨V₁, V₂, K, hsep, hbal, hKlt, 0, err, happrox, rfl, rfl, rfl⟩
      obtain ⟨_, hlt, h1, _⟩ := hstep.card_add_removed
      have hU₁_le : U₁.card ≤ m := by omega
      have hU₁_ne : U₁.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨U', W', n, c', E', ht', hterm', hn_lt⟩ := ih W₁ hU₁_le hU₁_ne
      exact ⟨U', W', n + 1, chat + c', maxPatchErr err + E',
        approxDecompTrace_cons hstep ht', hterm', by omega⟩

private lemma exists_terminating_exact_aux {M : ℕ} (hM : M ≤ 4) :
    ∀ (m : ℕ) {U : Finset V} (W : WeightedSimpleGraph ↥U),
      U.card ≤ m → U.Nonempty →
      ∃ (U' : Finset V) (W' : WeightedSimpleGraph ↥U') (steps : ℕ) (c : ℝ),
        ExactDecompTrace M W W' steps c ∧ IsDecompTerminal M U' W'.graph ∧
        steps < U.card := by
  intro m
  induction m with
  | zero =>
    intro U W hle hne
    have hpos : 0 < U.card := Finset.card_pos.mpr hne
    omega
  | succ m ih =>
    intro U W hle hne
    by_cases hterm : IsDecompTerminal M U W.graph
    · exact ⟨U, W, 0, 0, ExactDecompTrace.nil W, hterm, Finset.card_pos.mpr hne⟩
    · simp only [IsDecompTerminal, not_or, not_le, not_forall] at hterm
      obtain ⟨_, K, hK, hKlt⟩ := hterm
      have hK3 : K.card ≤ 3 := by omega
      obtain ⟨V₁, V₂, hsep, hbal⟩ := exists_balanced_vertexSeparation_of_isSplittingVertexCut hK
      let U₁ : Finset V := liftSubfinset U (V₁ ∪ K)
      let W₁ : WeightedSimpleGraph ↥U₁ :=
        transportWeightedGraph (V₁ ∪ K) (reweightedMaxCutGraph W V₁ V₂ K hK3)
      let chat : ℝ := reweightedMaxCutOffset W V₂ K hK3
      have hstep : ExactDecompStep M W U₁ W₁ chat :=
        ⟨V₁, V₂, K, hsep, hbal, hKlt, hK3, rfl, rfl, rfl⟩
      obtain ⟨_, hlt, h1, _⟩ := hstep.card_add_removed
      have hU₁_le : U₁.card ≤ m := by omega
      have hU₁_ne : U₁.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨U', W', n, c', ht', hterm', hn_lt⟩ := ih W₁ hU₁_le hU₁_ne
      exact ⟨U', W', n + 1, chat + c',
        exactDecompTrace_cons hstep ht', hterm', by omega⟩

/-- Existence of a complete terminating `ApproxDecompTrace M` from any nonempty weighted graph
`W₀ : WeightedSimpleGraph V` in strictly fewer than `Fintype.card V` steps. -/
theorem exists_terminating_approxDecompTrace [Fintype V] [Nonempty V] (M : ℕ)
    (W₀ : WeightedSimpleGraph V) :
    ∃ (U' : Finset V) (W' : WeightedSimpleGraph ↥U') (steps : ℕ) (c E : ℝ),
      ApproxDecompTrace M (embedUnivWeightedGraph W₀) W' steps c E ∧
        IsDecompTerminal M U' W'.graph ∧ steps < Fintype.card V := by
  obtain ⟨U', W', steps, c, E, ht, hterm, hlt⟩ :=
    exists_terminating_approx_aux M (Fintype.card V) (embedUnivWeightedGraph W₀)
      (by simp [Finset.card_univ]) Finset.univ_nonempty
  exact ⟨U', W', steps, c, E, ht, hterm, by simpa [Finset.card_univ] using hlt⟩

/-- When `M ≤ 4`, every nonempty weighted graph `W₀ : WeightedSimpleGraph V` admits a complete
terminating `ExactDecompTrace M` in strictly fewer than `Fintype.card V` steps. -/
theorem exists_terminating_exactDecompTrace_of_le_four [Fintype V] [Nonempty V]
    {M : ℕ} (hM : M ≤ 4) (W₀ : WeightedSimpleGraph V) :
    ∃ (U' : Finset V) (W' : WeightedSimpleGraph ↥U') (steps : ℕ) (c : ℝ),
      ExactDecompTrace M (embedUnivWeightedGraph W₀) W' steps c ∧
        IsDecompTerminal M U' W'.graph ∧ steps < Fintype.card V := by
  obtain ⟨U', W', steps, c, ht, hterm, hlt⟩ :=
    exists_terminating_exact_aux hM (Fintype.card V) (embedUnivWeightedGraph W₀)
      (by simp [Finset.card_univ]) Finset.univ_nonempty
  exact ⟨U', W', steps, c, ht, hterm, by simpa [Finset.card_univ] using hlt⟩

end TerminationExistence

/-! ### 4. Multi-Step Relaxed and Exact MaxCut Value & Bitstring Theorems -/

section MultiStepMaxCut

private lemma eqRec_weightedGraph_maxWeightedCut {V : Type*} {A B : Finset V} (hAB : A = B)
    (W : WeightedSimpleGraph ↥A) :
    maxWeightedCut (hAB ▸ W) = maxWeightedCut W := by
  subst hAB
  rfl

private lemma eqRec_weightedGraph_isMaxWeightedCutBitstring {V : Type*} {A B : Finset V}
    (hAB : A = B) (W : WeightedSimpleGraph ↥A) (z : ↥B → Bool) :
    IsMaxWeightedCutBitstring (hAB ▸ W) z ↔
      IsMaxWeightedCutBitstring W (fun a : ↥A ↦ z ⟨a.1, hAB ▸ a.2⟩) := by
  subst hAB
  rfl

private lemma eqRec_weightedGraph_adj {V : Type*} {A B : Finset V} (hAB : A = B)
    (W : WeightedSimpleGraph ↥A) (u v : ↥B) :
    (hAB ▸ W).graph.Adj u v ↔ W.graph.Adj ⟨u.1, hAB ▸ u.2⟩ ⟨v.1, hAB ▸ v.2⟩ := by
  subst hAB
  rfl

variable {V : Type*} [DecidableEq V]

/-- Single-step MaxCut upper bound and error sandwich for `ApproxDecompStep`. -/
theorem ApproxDecompStep.maxWeightedCut_bounds {M : ℕ} {U₀ U₁ : Finset V}
    {W₀ : WeightedSimpleGraph ↥U₀} {W₁ : WeightedSimpleGraph ↥U₁} {chat stepErr : ℝ}
    (h : ApproxDecompStep M W₀ U₁ W₁ chat stepErr) :
    maxWeightedCut W₁ + chat ≤ maxWeightedCut W₀ ∧
      maxWeightedCut W₀ - stepErr ≤ maxWeightedCut W₁ + chat := by
  have herr := h.err_le
  rw [h.next_W, eqRec_weightedGraph_maxWeightedCut, maxWeightedCut_transportWeightedGraph]
  exact ⟨maxWeightedCut_patchMaxCutGraph_add_le W₀ h.sep h.approx,
    le_maxWeightedCut_patchMaxCutGraph_add_of_err_le W₀ h.sep h.approx herr⟩

/-- Multi-step relaxed upper bound (`\label{alg:DecompAlg}`, L502–503): across any
`ApproxDecompTrace M` from `W₀` to `W₁` with accumulated offset `c`, `maxWeightedCut W₁ + c ≤
maxWeightedCut W₀`. -/
theorem ApproxDecompTrace.maxWeightedCut_add_le {M : ℕ} {U₀ U₁ : Finset V}
    {W₀ : WeightedSimpleGraph ↥U₀} {W₁ : WeightedSimpleGraph ↥U₁}
    {steps : ℕ} {c E : ℝ} (ht : ApproxDecompTrace M W₀ W₁ steps c E) :
    maxWeightedCut W₁ + c ≤ maxWeightedCut W₀ := by
  induction ht with
  | nil _ => simp
  | snoc _ hstep ih =>
    linarith [hstep.maxWeightedCut_bounds.1, ih]

/-- Multi-step relaxed error sandwich: across any `ApproxDecompTrace M` from `W₀` to `W₁` with
accumulated offset `c` and accumulated error `E`,
`maxWeightedCut W₀ - E ≤ maxWeightedCut W₁ + c`. -/
theorem ApproxDecompTrace.le_maxWeightedCut_add {M : ℕ} {U₀ U₁ : Finset V}
    {W₀ : WeightedSimpleGraph ↥U₀} {W₁ : WeightedSimpleGraph ↥U₁}
    {steps : ℕ} {c E : ℝ} (ht : ApproxDecompTrace M W₀ W₁ steps c E) :
    maxWeightedCut W₀ - E ≤ maxWeightedCut W₁ + c := by
  induction ht with
  | nil _ => simp
  | snoc _ hstep ih =>
    linarith [hstep.maxWeightedCut_bounds.2, ih]

/-- End-to-end relaxed MaxCut sandwich starting from `embedUnivWeightedGraph W₀`. -/
theorem ApproxDecompTrace.maxWeightedCut_sandwich_of_embedUniv [Fintype V] {M : ℕ}
    {U₁ : Finset V} {W₀ : WeightedSimpleGraph V} {W₁ : WeightedSimpleGraph ↥U₁}
    {steps : ℕ} {c E : ℝ} (ht : ApproxDecompTrace M (embedUnivWeightedGraph W₀) W₁ steps c E) :
    maxWeightedCut W₁ + c ≤ maxWeightedCut W₀ ∧
      maxWeightedCut W₀ - E ≤ maxWeightedCut W₁ + c := by
  refine ⟨?_, ?_⟩
  · simpa [maxWeightedCut_embedUnivWeightedGraph] using ht.maxWeightedCut_add_le
  · simpa [maxWeightedCut_embedUnivWeightedGraph] using ht.le_maxWeightedCut_add

/-- Single-step exact MaxCut value preservation and reduced bitstring optimality equivalence for
`ExactDecompStep`. -/
theorem ExactDecompStep.maxCut_equiv {M : ℕ} {U₀ U₁ : Finset V}
    {W₀ : WeightedSimpleGraph ↥U₀} {W₁ : WeightedSimpleGraph ↥U₁} {chat : ℝ}
    (h : ExactDecompStep M W₀ U₁ W₁ chat) :
    maxWeightedCut W₁ + chat = maxWeightedCut W₀ ∧
      ∀ (hsub : U₁ ⊆ U₀) (z₁ : ↥U₁ → Bool),
        IsMaxWeightedCutBitstring W₁ z₁ ↔
          ∃ z₀ : ↥U₀ → Bool, IsMaxWeightedCutBitstring W₀ z₀ ∧
            (fun u : ↥U₁ ↦ z₀ ⟨u.1, hsub u.2⟩) = z₁ := by
  refine ⟨?_, ?_⟩
  · have hcut := (maxWeightedCut_eq_reweightedMaxCutGraph_add_offset W₀ h.sep h.cut_le_three).symm
    have hW : maxWeightedCut W₁ =
        maxWeightedCut (reweightedMaxCutGraph W₀ h.V₁ h.V₂ h.K h.cut_le_three) := by
      have h1 : maxWeightedCut W₁ = maxWeightedCut (h.next_U ▸ transportWeightedGraph (h.V₁ ∪ h.K)
          (reweightedMaxCutGraph W₀ h.V₁ h.V₂ h.K h.cut_le_three)) :=
        congrArg maxWeightedCut h.next_W
      exact h1.trans ((eqRec_weightedGraph_maxWeightedCut h.next_U _).trans
        (maxWeightedCut_transportWeightedGraph _ _))
    have hoff : chat = reweightedMaxCutOffset W₀ h.V₂ h.K h.cut_le_three := h.offset_eq
    linarith [hcut, hW, hoff]
  · intro hsub z₁
    have hWbit : IsMaxWeightedCutBitstring W₁ z₁ ↔
        IsMaxWeightedCutBitstring (h.next_U ▸ transportWeightedGraph (h.V₁ ∪ h.K)
          (reweightedMaxCutGraph W₀ h.V₁ h.V₂ h.K h.cut_le_three)) z₁ :=
      iff_of_eq (congrArg (fun W ↦ IsMaxWeightedCutBitstring W z₁) h.next_W)
    rw [hWbit, eqRec_weightedGraph_isMaxWeightedCutBitstring,
      isMaxWeightedCutBitstring_transportWeightedGraph_iff,
      isMaxWeightedCutBitstring_reweightedMaxCutGraph_iff W₀ h.sep h.cut_le_three]
    constructor
    · rintro ⟨z₀, hz₀, hproj⟩
      refine ⟨z₀, hz₀, ?_⟩
      ext ⟨u, hu⟩
      have hu' : u ∈ liftSubfinset U₀ (h.V₁ ∪ h.K) := h.next_U.symm ▸ hu
      exact congr_fun hproj ⟨⟨u, hsub hu⟩, (mem_liftSubfinset.mp hu').2⟩
    · rintro ⟨z₀, hz₀, hproj⟩
      refine ⟨z₀, hz₀, ?_⟩
      ext ⟨u, hu⟩
      have hu' : u.1 ∈ U₁ := h.next_U ▸ mem_liftSubfinset.mpr ⟨u.2, hu⟩
      exact congr_fun hproj ⟨u.1, hu'⟩

/-- Multi-step exact MaxCut value preservation (`maxWeightedCut W₁ + c = maxWeightedCut W₀`)
across any `ExactDecompTrace`. -/
theorem ExactDecompTrace.maxWeightedCut_add_eq {M : ℕ} {U₀ U₁ : Finset V}
    {W₀ : WeightedSimpleGraph ↥U₀} {W₁ : WeightedSimpleGraph ↥U₁}
    {steps : ℕ} {c : ℝ} (ht : ExactDecompTrace M W₀ W₁ steps c) :
    maxWeightedCut W₁ + c = maxWeightedCut W₀ := by
  induction ht with
  | nil _ => simp
  | snoc _ hstep ih =>
    linarith [hstep.maxCut_equiv.1, ih]

/-- Multi-step exact optimal-bitstring equivalence across any `ExactDecompTrace`: a bitstring `z₁`
on `↥U₁` is optimal for `W₁` iff it is the restriction of an optimal bitstring `z₀` on `↥U₀` for
`W₀`. -/
theorem ExactDecompTrace.isMaxWeightedCutBitstring_iff {M : ℕ} {U₀ U₁ : Finset V}
    {W₀ : WeightedSimpleGraph ↥U₀} {W₁ : WeightedSimpleGraph ↥U₁}
    {steps : ℕ} {c : ℝ} (ht : ExactDecompTrace M W₀ W₁ steps c) :
    ∀ (hsub : U₁ ⊆ U₀) (z₁ : ↥U₁ → Bool),
      IsMaxWeightedCutBitstring W₁ z₁ ↔
        ∃ z₀ : ↥U₀ → Bool, IsMaxWeightedCutBitstring W₀ z₀ ∧
          (fun u : ↥U₁ ↦ z₀ ⟨u.1, hsub u.2⟩) = z₁ := by
  induction ht with
  | nil _ =>
    intro hsub z₁
    refine ⟨fun hz ↦ ⟨z₁, hz, rfl⟩, ?_⟩
    rintro ⟨z₀, hz₀, hproj⟩
    have hfun : z₀ = z₁ := by
      ext u
      exact congr_fun hproj u
    exact hfun ▸ hz₀
  | snoc ht' hstep ih =>
    intro hsub₂ z₂
    have hsub₁ := ht'.steps_add_card_le.2
    have hstep_sub := hstep.card_add_removed.2.2.2
    rw [hstep.maxCut_equiv.2 hstep_sub]
    constructor
    · rintro ⟨z₁, hz₁, hproj₁⟩
      obtain ⟨z₀, hz₀, hproj₀⟩ := (ih hsub₁ z₁).mp hz₁
      refine ⟨z₀, hz₀, ?_⟩
      ext u
      have hu₁ := congr_fun hproj₀ ⟨u.1, hstep_sub u.2⟩
      exact hu₁.trans (congr_fun hproj₁ u)
    · rintro ⟨z₀, hz₀, hproj₀⟩
      refine ⟨fun u ↦ z₀ ⟨u.1, hsub₁ u.2⟩, (ih hsub₁ _).mpr ⟨z₀, hz₀, rfl⟩, ?_⟩
      ext u
      exact congr_fun hproj₀ u

/-- End-to-end exact multi-step MaxCut guarantee starting from an ambient graph
`W₀ : WeightedSimpleGraph V` embedded on `Finset.univ`. -/
theorem ExactDecompTrace.maxWeightedCut_add_eq_of_embedUniv [Fintype V] {M : ℕ}
    {U₁ : Finset V} {W₀ : WeightedSimpleGraph V} {W₁ : WeightedSimpleGraph ↥U₁}
    {steps : ℕ} {c : ℝ} (ht : ExactDecompTrace M (embedUnivWeightedGraph W₀) W₁ steps c) :
    maxWeightedCut W₁ + c = maxWeightedCut W₀ ∧
      ∀ z₁ : ↥U₁ → Bool,
        IsMaxWeightedCutBitstring W₁ z₁ ↔
          ∃ z₀ : V → Bool, IsMaxWeightedCutBitstring W₀ z₀ ∧ (fun u : ↥U₁ ↦ z₀ u.1) = z₁ := by
  refine ⟨ht.maxWeightedCut_add_eq.trans (maxWeightedCut_embedUnivWeightedGraph W₀), fun z₁ ↦ ?_⟩
  rw [ht.isMaxWeightedCutBitstring_iff (Finset.subset_univ U₁)]
  constructor
  · rintro ⟨z, hz, hproj⟩
    refine ⟨fun v ↦ z ⟨v, Finset.mem_univ v⟩, ?_, ?_⟩
    · exact (isMaxWeightedCutBitstring_embedUnivWeightedGraph_iff W₀ z).mp hz
    · ext u; exact congr_fun hproj u
  · rintro ⟨z₀, hz₀, hproj⟩
    let z : ↥(Finset.univ : Finset V) → Bool := fun v ↦ z₀ v.1
    refine ⟨z, (isMaxWeightedCutBitstring_embedUnivWeightedGraph_iff W₀ z).mpr hz₀, ?_⟩
    ext u; exact congr_fun hproj u

end MultiStepMaxCut

/-! ### 5. Concrete 2-Step Exact Trace on `fig3WeightedGraph` (`K_{3,3} → Fig. 4 → K_4`) -/

section Fig3TwoStep

private def fig3Step1U : Finset (Fin 6) := {1, 2, 3, 4, 5}

private def fig3Step2U : Finset (Fin 6) := {1, 2, 3, 4}

private def univFin6Map (S : Finset (Fin 6)) : Finset ↥(Finset.univ : Finset (Fin 6)) :=
  S.map ⟨(univSubtypeEquiv (Fin 6)).symm, (univSubtypeEquiv (Fin 6)).symm.injective⟩

private lemma mem_univFin6Map {S : Finset (Fin 6)} {u : ↥(Finset.univ : Finset (Fin 6))} :
    u ∈ univFin6Map S ↔ u.1 ∈ S := by
  simp [univFin6Map]

private lemma card_univFin6Map (S : Finset (Fin 6)) : (univFin6Map S).card = S.card := by
  simp [univFin6Map]

private def step1Fin6Map (S : Finset (Fin 6)) : Finset ↥fig3Step1U :=
  (fig3Step1U.attach).filter fun u ↦ u.1 ∈ S

private lemma mem_step1Fin6Map {S : Finset (Fin 6)} {u : ↥fig3Step1U} :
    u ∈ step1Fin6Map S ↔ u.1 ∈ S := by
  simp [step1Fin6Map]

private lemma card_step1Fin6Map {S : Finset (Fin 6)} (hS : S ⊆ fig3Step1U) :
    (step1Fin6Map S).card = S.card := by
  have himg : (step1Fin6Map S).map ⟨Subtype.val, Subtype.val_injective⟩ = S := by
    ext x
    simp only [Finset.mem_map, mem_step1Fin6Map, Function.Embedding.coeFn_mk, Subtype.exists]
    exact ⟨fun ⟨a, _, haS, hax⟩ ↦ hax ▸ haS, fun hx ↦ ⟨x, hS hx, hx, rfl⟩⟩
  calc
    (step1Fin6Map S).card =
        ((step1Fin6Map S).map ⟨Subtype.val, Subtype.val_injective⟩).card :=
      (Finset.card_map (f := ⟨Subtype.val, Subtype.val_injective⟩) (s := step1Fin6Map S)).symm
    _ = S.card := congrArg Finset.card himg

private def fig3V₁_step1 : Finset ↥(Finset.univ : Finset (Fin 6)) := univFin6Map {4, 5}

private def fig3V₂_step1 : Finset ↥(Finset.univ : Finset (Fin 6)) := univFin6Map {0}

private def fig3K_step1 : Finset ↥(Finset.univ : Finset (Fin 6)) := univFin6Map {1, 2, 3}

private lemma fig3_step1_sep :
    VertexSeparation (embedUnivWeightedGraph fig3WeightedGraph).graph
      fig3V₁_step1 fig3V₂_step1 fig3K_step1 := by
  refine ⟨Finset.disjoint_left.mpr ?_, Finset.disjoint_left.mpr ?_,
    Finset.disjoint_left.mpr ?_, ?_, ?_, ?_, ?_⟩
  · intro u hu₁ hu₂
    rw [fig3V₁_step1, mem_univFin6Map] at hu₁
    rw [fig3V₂_step1, mem_univFin6Map] at hu₂
    have hdisj : ∀ x : Fin 6, x ∈ ({4, 5} : Finset (Fin 6)) → x ∈ ({0} : Finset (Fin 6)) →
        False := by decide
    exact hdisj u.1 hu₁ hu₂
  · intro u hu₁ huK
    rw [fig3V₁_step1, mem_univFin6Map] at hu₁
    rw [fig3K_step1, mem_univFin6Map] at huK
    have hdisj : ∀ x : Fin 6, x ∈ ({4, 5} : Finset (Fin 6)) → x ∈ ({1, 2, 3} : Finset (Fin 6)) →
        False := by decide
    exact hdisj u.1 hu₁ huK
  · intro u hu₂ huK
    rw [fig3V₂_step1, mem_univFin6Map] at hu₂
    rw [fig3K_step1, mem_univFin6Map] at huK
    have hdisj : ∀ x : Fin 6, x ∈ ({0} : Finset (Fin 6)) → x ∈ ({1, 2, 3} : Finset (Fin 6)) →
        False := by decide
    exact hdisj u.1 hu₂ huK
  · ext u
    simp only [Finset.mem_union, Finset.mem_univ, iff_true, fig3V₁_step1, fig3V₂_step1,
      fig3K_step1, mem_univFin6Map]
    have hall : ∀ x : Fin 6, x ∈ ({4, 5} : Finset (Fin 6)) ∨ x ∈ ({0} : Finset (Fin 6)) ∨
        x ∈ ({1, 2, 3} : Finset (Fin 6)) := by decide
    rcases hall u.1 with h | h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
    · exact Or.inr h
  · exact ⟨⟨4, Finset.mem_univ 4⟩, by simp [fig3V₁_step1, mem_univFin6Map]⟩
  · exact ⟨⟨0, Finset.mem_univ 0⟩, by simp [fig3V₂_step1, mem_univFin6Map]⟩
  · intro u v hu hv hadj
    rw [fig3V₁_step1, mem_univFin6Map] at hu
    rw [fig3V₂_step1, mem_univFin6Map] at hv
    simp only [embedUnivWeightedGraph_graph, SimpleGraph.comap_adj, univSubtypeEquiv_apply] at hadj
    change fig3Graph.Adj u.1 v.1 at hadj
    have hno : ∀ a b : Fin 6, a ∈ ({4, 5} : Finset (Fin 6)) → b ∈ ({0} : Finset (Fin 6)) →
        ¬ fig3Graph.Adj a b := by decide
    exact hno u.1 v.1 hu hv hadj

private lemma fig3_step1_lift :
    liftSubfinset (Finset.univ : Finset (Fin 6)) (fig3V₁_step1 ∪ fig3K_step1) = fig3Step1U := by
  ext x
  simp only [mem_liftSubfinset, Finset.mem_union, fig3V₁_step1, fig3K_step1, mem_univFin6Map,
    Finset.mem_univ, exists_true_left]
  revert x
  decide

private noncomputable def fig3Step1W : WeightedSimpleGraph ↥fig3Step1U :=
  fig3_step1_lift ▸
    transportWeightedGraph (fig3V₁_step1 ∪ fig3K_step1)
      (reweightedMaxCutGraph (embedUnivWeightedGraph fig3WeightedGraph)
        fig3V₁_step1 fig3V₂_step1 fig3K_step1 (by decide))

private noncomputable def fig3_step1_exact :
    ExactDecompStep 4 (embedUnivWeightedGraph fig3WeightedGraph) fig3Step1U fig3Step1W
      (reweightedMaxCutOffset (embedUnivWeightedGraph fig3WeightedGraph)
        fig3V₂_step1 fig3K_step1 (by decide)) :=
  ⟨fig3V₁_step1, fig3V₂_step1, fig3K_step1, fig3_step1_sep,
    by simp [fig3V₁_step1, fig3V₂_step1, card_univFin6Map],
    by simp [fig3K_step1, card_univFin6Map],
    by simp [fig3K_step1, card_univFin6Map],
    rfl, fig3_step1_lift, rfl⟩

private lemma fig3Step1W_graph_adj (u v : ↥fig3Step1U) :
    fig3Step1W.graph.Adj u v ↔
      u ≠ v ∧ (fig3Graph.Adj u.1 v.1 ∨
        (u.1 ∈ ({1, 2, 3} : Finset (Fin 6)) ∧ v.1 ∈ ({1, 2, 3} : Finset (Fin 6)))) := by
  rw [fig3Step1W, eqRec_weightedGraph_adj]
  simp only [transportWeightedGraph_graph, SimpleGraph.comap_adj, reweightedMaxCutGraph_graph,
    decompSimpleGraph_adj, embedUnivWeightedGraph_graph, univSubtypeEquiv_apply]
  change (liftSubfinsetEquiv (fig3V₁_step1 ∪ fig3K_step1) _ ≠
      liftSubfinsetEquiv (fig3V₁_step1 ∪ fig3K_step1) _) ∧
    (fig3Graph.Adj _ _ ∨ (_ ∈ fig3K_step1 ∧ _ ∈ fig3K_step1)) ↔ _
  have hmemK : ∀ (x : ↥fig3Step1U) (hx : x.1 ∈ liftSubfinset (Finset.univ : Finset (Fin 6))
      (fig3V₁_step1 ∪ fig3K_step1)),
      ((liftSubfinsetEquiv (fig3V₁_step1 ∪ fig3K_step1) ⟨x.1, hx⟩).1 :
          ↥(Finset.univ : Finset (Fin 6))) ∈ fig3K_step1 ↔
        x.1 ∈ ({1, 2, 3} : Finset (Fin 6)) := by
    intro x hx
    exact mem_univFin6Map
  have hne_iff : ∀ (x y : ↥fig3Step1U) (hx : x.1 ∈ liftSubfinset (Finset.univ : Finset (Fin 6))
      (fig3V₁_step1 ∪ fig3K_step1)) (hy : y.1 ∈ liftSubfinset (Finset.univ : Finset (Fin 6))
      (fig3V₁_step1 ∪ fig3K_step1)),
      liftSubfinsetEquiv (fig3V₁_step1 ∪ fig3K_step1) ⟨x.1, hx⟩ ≠
        liftSubfinsetEquiv (fig3V₁_step1 ∪ fig3K_step1) ⟨y.1, hy⟩ ↔ x ≠ y := by
    intro x y hx hy
    constructor
    · intro hne heq
      apply hne
      apply Subtype.ext
      apply Subtype.ext
      exact congrArg (fun z ↦ (z.1 : Fin 6)) heq
    · intro hne heq
      apply hne
      apply Subtype.ext
      exact congrArg (fun z ↦ (z.1.1 : Fin 6)) heq
  rw [hne_iff, liftSubfinsetEquiv_apply_val, liftSubfinsetEquiv_apply_val, hmemK, hmemK]

private def fig3V₁_step2 : Finset ↥fig3Step1U := step1Fin6Map {4}

private def fig3V₂_step2 : Finset ↥fig3Step1U := step1Fin6Map {5}

private def fig3K_step2 : Finset ↥fig3Step1U := step1Fin6Map {1, 2, 3}

private lemma fig3_step2_sep :
    VertexSeparation fig3Step1W.graph fig3V₁_step2 fig3V₂_step2 fig3K_step2 := by
  refine ⟨Finset.disjoint_left.mpr ?_, Finset.disjoint_left.mpr ?_,
    Finset.disjoint_left.mpr ?_, ?_, ?_, ?_, ?_⟩
  · intro u hu₁ hu₂
    rw [fig3V₁_step2, mem_step1Fin6Map] at hu₁
    rw [fig3V₂_step2, mem_step1Fin6Map] at hu₂
    have hdisj : ∀ x : Fin 6, x ∈ ({4} : Finset (Fin 6)) → x ∈ ({5} : Finset (Fin 6)) →
        False := by decide
    exact hdisj u.1 hu₁ hu₂
  · intro u hu₁ huK
    rw [fig3V₁_step2, mem_step1Fin6Map] at hu₁
    rw [fig3K_step2, mem_step1Fin6Map] at huK
    have hdisj : ∀ x : Fin 6, x ∈ ({4} : Finset (Fin 6)) → x ∈ ({1, 2, 3} : Finset (Fin 6)) →
        False := by decide
    exact hdisj u.1 hu₁ huK
  · intro u hu₂ huK
    rw [fig3V₂_step2, mem_step1Fin6Map] at hu₂
    rw [fig3K_step2, mem_step1Fin6Map] at huK
    have hdisj : ∀ x : Fin 6, x ∈ ({5} : Finset (Fin 6)) → x ∈ ({1, 2, 3} : Finset (Fin 6)) →
        False := by decide
    exact hdisj u.1 hu₂ huK
  · ext u
    simp only [Finset.mem_union, Finset.mem_univ, iff_true, fig3V₁_step2, fig3V₂_step2,
      fig3K_step2, mem_step1Fin6Map]
    have hall : ∀ x ∈ fig3Step1U, x ∈ ({4} : Finset (Fin 6)) ∨ x ∈ ({5} : Finset (Fin 6)) ∨
        x ∈ ({1, 2, 3} : Finset (Fin 6)) := by decide
    rcases hall u.1 u.2 with h | h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
    · exact Or.inr h
  · exact ⟨⟨4, by decide⟩, by simp [fig3V₁_step2, mem_step1Fin6Map]⟩
  · exact ⟨⟨5, by decide⟩, by simp [fig3V₂_step2, mem_step1Fin6Map]⟩
  · intro u v hu hv hadj
    rw [fig3V₁_step2, mem_step1Fin6Map] at hu
    rw [fig3V₂_step2, mem_step1Fin6Map] at hv
    rw [fig3Step1W_graph_adj] at hadj
    have hno : ∀ a b : Fin 6, a ∈ ({4} : Finset (Fin 6)) → b ∈ ({5} : Finset (Fin 6)) →
        ¬ (fig3Graph.Adj a b ∨ (a ∈ ({1, 2, 3} : Finset (Fin 6)) ∧
          b ∈ ({1, 2, 3} : Finset (Fin 6)))) := by decide
    exact hno u.1 v.1 hu hv hadj.2

private lemma fig3_step2_lift :
    liftSubfinset fig3Step1U (fig3V₁_step2 ∪ fig3K_step2) = fig3Step2U := by
  ext x
  simp only [mem_liftSubfinset, Finset.mem_union, fig3V₁_step2, fig3K_step2, mem_step1Fin6Map]
  revert x
  decide

private lemma fig3V₁_step2_card : fig3V₁_step2.card = 1 := by
  rw [fig3V₁_step2, card_step1Fin6Map (by decide)]
  decide

private lemma fig3V₂_step2_card : fig3V₂_step2.card = 1 := by
  rw [fig3V₂_step2, card_step1Fin6Map (by decide)]
  decide

private lemma fig3K_step2_card : fig3K_step2.card = 3 := by
  rw [fig3K_step2, card_step1Fin6Map (by decide)]
  decide

private noncomputable def fig3Step2W : WeightedSimpleGraph ↥fig3Step2U :=
  fig3_step2_lift ▸
    transportWeightedGraph (fig3V₁_step2 ∪ fig3K_step2)
      (reweightedMaxCutGraph fig3Step1W fig3V₁_step2 fig3V₂_step2 fig3K_step2
        (by rw [fig3K_step2_card]))

private noncomputable def fig3_step2_exact :
    ExactDecompStep 4 fig3Step1W fig3Step2U fig3Step2W
      (reweightedMaxCutOffset fig3Step1W fig3V₂_step2 fig3K_step2
        (by rw [fig3K_step2_card])) :=
  ⟨fig3V₁_step2, fig3V₂_step2, fig3K_step2, fig3_step2_sep,
    by rw [fig3V₁_step2_card, fig3V₂_step2_card],
    by rw [fig3K_step2_card]; decide,
    by rw [fig3K_step2_card],
    rfl, fig3_step2_lift, rfl⟩

private lemma fig3Step2W_graph_adj (u v : ↥fig3Step2U) :
    fig3Step2W.graph.Adj u v ↔ u ≠ v := by
  rw [fig3Step2W, eqRec_weightedGraph_adj]
  simp only [transportWeightedGraph_graph, SimpleGraph.comap_adj, reweightedMaxCutGraph_graph,
    decompSimpleGraph_adj, fig3Step1W_graph_adj]
  have hmemK : ∀ (x : ↥fig3Step2U)
      (hx : x.1 ∈ liftSubfinset fig3Step1U (fig3V₁_step2 ∪ fig3K_step2)),
      (liftSubfinsetEquiv (fig3V₁_step2 ∪ fig3K_step2) ⟨x.1, hx⟩).1 ∈ fig3K_step2 ↔
        x.1 ∈ ({1, 2, 3} : Finset (Fin 6)) := by
    intro x hx
    exact mem_step1Fin6Map
  have hne_iff : ∀ (x y : ↥fig3Step2U)
      (hx : x.1 ∈ liftSubfinset fig3Step1U (fig3V₁_step2 ∪ fig3K_step2))
      (hy : y.1 ∈ liftSubfinset fig3Step1U (fig3V₁_step2 ∪ fig3K_step2)),
      liftSubfinsetEquiv (fig3V₁_step2 ∪ fig3K_step2) ⟨x.1, hx⟩ ≠
        liftSubfinsetEquiv (fig3V₁_step2 ∪ fig3K_step2) ⟨y.1, hy⟩ ↔ x ≠ y := by
    intro x y hx hy
    constructor
    · intro hne heq
      apply hne
      apply Subtype.ext
      apply Subtype.ext
      exact congrArg (fun z ↦ (z.1 : Fin 6)) heq
    · intro hne heq
      apply hne
      apply Subtype.ext
      exact congrArg (fun z ↦ (z.1.1 : Fin 6)) heq
  have hne1_iff : ∀ (x y : ↥fig3Step2U)
      (hx : x.1 ∈ liftSubfinset fig3Step1U (fig3V₁_step2 ∪ fig3K_step2))
      (hy : y.1 ∈ liftSubfinset fig3Step1U (fig3V₁_step2 ∪ fig3K_step2)),
      (liftSubfinsetEquiv (fig3V₁_step2 ∪ fig3K_step2) ⟨x.1, hx⟩).1 ≠
        (liftSubfinsetEquiv (fig3V₁_step2 ∪ fig3K_step2) ⟨y.1, hy⟩).1 ↔ x ≠ y := by
    intro x y hx hy
    constructor
    · intro hne heq
      apply hne
      apply Subtype.ext
      exact congrArg (fun z ↦ (z.1 : Fin 6)) heq
    · intro hne heq
      apply hne
      apply Subtype.ext
      exact congrArg (fun z ↦ (z.1 : Fin 6)) heq
  rw [hne_iff, hne1_iff, liftSubfinsetEquiv_apply_val, liftSubfinsetEquiv_apply_val, hmemK, hmemK]
  constructor
  · intro ⟨hne, _⟩; exact hne
  · intro hne
    refine ⟨hne, ?_⟩
    have hK4 : ∀ a b : Fin 6, a ∈ fig3Step2U → b ∈ fig3Step2U → a ≠ b →
        (fig3Graph.Adj a b ∨ (a ∈ ({1, 2, 3} : Finset (Fin 6)) ∧
          b ∈ ({1, 2, 3} : Finset (Fin 6)))) ∨
          (a ∈ ({1, 2, 3} : Finset (Fin 6)) ∧ b ∈ ({1, 2, 3} : Finset (Fin 6))) := by decide
    rcases hK4 u.1 v.1 u.2 v.2 (Subtype.coe_ne_coe.mpr hne) with h1 | h2
    · exact Or.inl ⟨hne, h1⟩
    · exact Or.inr h2

private def fig3Step2EquivFin4 : ↥fig3Step2U ≃ Fin 4 where
  toFun u := if u.1 = 1 then 0 else if u.1 = 2 then 1 else if u.1 = 3 then 2 else 3
  invFun
    | ⟨0, _⟩ => ⟨1, by decide⟩
    | ⟨1, _⟩ => ⟨2, by decide⟩
    | ⟨2, _⟩ => ⟨3, by decide⟩
    | ⟨3, _⟩ => ⟨4, by decide⟩
  left_inv := by
    have hmem : ∀ x ∈ fig3Step2U, x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 := by decide
    intro ⟨x, hx⟩
    rcases hmem x hx with rfl | rfl | rfl | rfl <;> rfl
  right_inv i := by fin_cases i <;> decide

private noncomputable def fig3Step2IsoTop : fig3Step2W.graph ≃g (⊤ : SimpleGraph (Fin 4)) where
  toEquiv := fig3Step2EquivFin4
  map_rel_iff' {u v} := by
    rw [fig3Step2W_graph_adj]
    simp [SimpleGraph.top_adj, fig3Step2EquivFin4.injective.ne_iff]

private lemma fig3Step2_isDecompTerminal :
    IsDecompTerminal 4 fig3Step2U fig3Step2W.graph := by
  refine Or.inr fun K hK ↦ ?_
  rw [isSplittingVertexCut_of_iso fig3Step2IsoTop] at hK
  exact (not_isSplittingVertexCut_top _ hK).elim

/-- Concrete 2-step terminating `ExactDecompTrace 4` starting from `fig3WeightedGraph` (`K_{3,3}`,
`6` vertices), reducing through the 5-vertex intermediate graph to a `4`-vertex graph isomorphic to
`K_4` (`⊤ : SimpleGraph (Fin 4)`), satisfying `IsDecompTerminal 4` and recovering
`maxWeightedCut W₂ + c = 9`. -/
theorem fig3_two_step_terminating_exactDecompTrace :
    ∃ (U₂ : Finset (Fin 6)) (W₂ : WeightedSimpleGraph ↥U₂) (c : ℝ),
      ExactDecompTrace 4 (embedUnivWeightedGraph fig3WeightedGraph) W₂ 2 c ∧
        U₂.card = 4 ∧ Nonempty (W₂.graph ≃g (⊤ : SimpleGraph (Fin 4))) ∧
        IsDecompTerminal 4 U₂ W₂.graph ∧ maxWeightedCut W₂ + c = 9 := by
  let c₁ := reweightedMaxCutOffset (embedUnivWeightedGraph fig3WeightedGraph)
    fig3V₂_step1 fig3K_step1 (by decide)
  let c₂ := reweightedMaxCutOffset fig3Step1W fig3V₂_step2 fig3K_step2
    (by rw [fig3K_step2_card])
  have htrace0 : ExactDecompTrace 4 (embedUnivWeightedGraph fig3WeightedGraph)
      fig3Step1W 1 (0 + c₁) :=
    ExactDecompTrace.snoc (ExactDecompTrace.nil (embedUnivWeightedGraph fig3WeightedGraph))
      fig3_step1_exact
  have htrace : ExactDecompTrace 4 (embedUnivWeightedGraph fig3WeightedGraph)
      fig3Step2W 2 ((0 + c₁) + c₂) :=
    ExactDecompTrace.snoc htrace0 fig3_step2_exact
  have hval : maxWeightedCut fig3Step2W + ((0 + c₁) + c₂) = 9 := by
    rw [(htrace.maxWeightedCut_add_eq_of_embedUniv).1, fig3Graph_maxCutSize_and_maxWeightedCut.2]
  exact ⟨fig3Step2U, fig3Step2W, (0 + c₁) + c₂, htrace, by decide, ⟨fig3Step2IsoTop⟩,
    fig3Step2_isDecompTerminal, hval⟩

end Fig3TwoStep

end Papers.arxiv_2306_00494
