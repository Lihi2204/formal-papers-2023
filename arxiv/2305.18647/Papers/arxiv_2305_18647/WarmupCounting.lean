module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Greg Bodwin, "An Alternate Proof of
   Near-Optimal Light Spanners", arXiv:2305.18647, https://arxiv.org/abs/2305.18647v6, DOI:
   https://doi.org/10.46298/theoretics.25.2. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2305_18647.BernoulliPowerset
public import Papers.arxiv_2305_18647.WarmupDispersion

/-!
# Hiker Paths, Warmup Counting Lemmas, and the Section 4 Lightness Bound

Formalizes Section 4.3 and Theorem 4.1 of Greg Bodwin
(`arXiv:2305.18647`): monotone safe `k`-path counting (`monotoneSafeKPathCountBy`,
`monotoneSafeKPathCountStrictWeight`), dispersion count bounds (`monotoneSafeKPathCountBy_le_sq`,
`monotoneSafeKPathCountStrictWeight_le_sq`), the Warmup Weak, Medium, and Full Counting Lemmas
(`lem:warmupwc`, `lem:warmupmed`, `lem:warmupfc`), Theorem 4.1
(`warmup_offCycle_totalEdgeWeight_le`, `warmup_totalEdgeWeight_le_add_card`,
`warmup_totalEdgeWeight_le` with zero distinct-weight assumption via canonical tie-breaking), and
a joint witness on `Fin 28`.

## Source correspondence
`final-theoretics.tex`, Section 4 (`\label{sec:warmup}`, lines 614–623, 723–757, 990–1066).

## Formalization Notes

In `final-theoretics.tex`, lines 614–618 and 1056–1066, the pure multiplicative bound
`w(H) = O(ε⁻¹ * k * |V| ^ (1 + 1 / k))` omits the `+ |V|` baseline of the unit-weight spanning
cycle when `ε` is arbitrarily large and `k ≥ 2` (refuted via
`not_totalEdgeWeight_le_const_div_eps_of_large_eps` in `MainTheorem.lean` instantiated at `C * k`).
The off-cycle bound (`warmup_offCycle_totalEdgeWeight_le`) and `+ |V|` total-weight bound
(`warmup_totalEdgeWeight_le_add_card`) hold for all `ε > 0`, and the pure multiplicative bound
(`warmup_totalEdgeWeight_le`) holds for `0 < ε ≤ 1`.
-/

public section

namespace Papers.arxiv_2305_18647

open SimpleGraph
open scoped BigOperators

/-! ### Part 1: Counting Infrastructure, Dispersion Count Bounds, and Subgraph Lifting -/

section CountingInfra
variable {V : Type*} {H : SimpleGraph V} {u₀ : V} {c : H.Walk u₀ u₀} {w : V → V → ℝ} {ε : ℝ}
  {r : Sym2 V → Sym2 V → Prop} {k : ℕ}

private lemma walk_eq_of_getVert_eq {G : SimpleGraph V} :
    ∀ {u v : V} {p₁ p₂ : G.Walk u v}, p₁.length = p₂.length →
      (∀ i, p₁.getVert i = p₂.getVert i) → p₁ = p₂
  | _, _, .nil, .nil, _, _ => rfl
  | _, _, .nil, .cons _ _, hl, _ | _, _, .cons _ _, .nil, hl, _ => by simp at hl
  | _, _, .cons _ q₁, .cons _ q₂, hl, hg => by
    have hz := q₁.getVert_zero.symm.trans ((hg 1).trans q₂.getVert_zero); subst hz
    exact congrArg _ (walk_eq_of_getVert_eq (Nat.succ.inj hl) fun i ↦ hg (i + 1))

instance instFiniteSafeKPathSigma [Finite V] (c : H.Walk u₀ u₀) (w : V → V → ℝ) (ε : ℝ)
    (k : ℕ) : Finite {x : Σ u v : V, H.Walk u v // IsSafeKPath c w ε k x.2.2} := by
  classical
  cases nonempty_fintype V
  let f : Sym2 V → ℕ := fun e ↦ 2 * Nat.floor (|ε| * |sym2EdgeWeight w e|) + 1
  let M : ℕ := H.edgeFinset.sup f
  have hM : ∀ {l : List (Sym2 V)} {a b : V} {p : H.Walk a b},
      IsSafeWalkForChords c w ε l p → p.length ≤ l.length * M := fun hp ↦ by
    induction hp with
    | nil _ => simp
    | cons hq _ ih =>
      rw [Walk.length_append, List.length_cons, Nat.succ_mul, Nat.add_comm (_ * _)]
      have := hq.length_le.trans (Finset.le_sup (f := f) (mem_edgeFinset.mpr hq.mem_edgeSet))
      omega
  let B : ℕ := k * M + 1
  have hB : ∀ x : {x : Σ u v : V, H.Walk u v // IsSafeKPath c w ε k x.2.2}, x.1.2.2.length < B :=
    fun x ↦ let ⟨_, hl, hp⟩ := isSafeKPath_iff.mp x.2
      Nat.lt_succ_of_le ((hM hp).trans_eq (congrArg (· * M) hl))
  refine Finite.of_injective (fun x : {x : Σ u v : V, H.Walk u v // IsSafeKPath c w ε k x.2.2} ↦
      (⟨x.1.1, x.1.2.1, ⟨x.1.2.2.length, hB x⟩, fun i : Fin B ↦ x.1.2.2.getVert i.val⟩ :
        V × V × Fin B × (Fin B → V))) fun ⟨⟨u₁, v₁, p₁⟩, hp₁⟩ ⟨⟨u₂, v₂, p₂⟩, _⟩ heq ↦ ?_
  dsimp only at heq; injection heq with hu hr₁; injection hr₁ with hv hr₂; subst hu hv
  injection hr₂ with hL hfn; have hlen : p₁.length = p₂.length := congrArg Fin.val hL
  have hl₁ : p₁.length < B := hB ⟨⟨u₁, v₁, p₁⟩, hp₁⟩
  have hp : p₁ = p₂ := walk_eq_of_getVert_eq hlen fun i ↦ if hi : i < B then congrFun hfn ⟨i, hi⟩
    else by rw [p₁.getVert_of_length_le (by omega), p₂.getVert_of_length_le (by omega)]
  subst hp; rfl

instance instFiniteMonotoneSafeKPathBySigma [Finite V] (c : H.Walk u₀ u₀) (w : V → V → ℝ)
    (ε : ℝ) (r : Sym2 V → Sym2 V → Prop) (k : ℕ) :
    Finite {x : Σ u v : V, H.Walk u v // IsMonotoneSafeKPathBy c w ε r k x.2.2} :=
  Finite.of_injective (fun x ↦ (⟨x.1, x.2.isSafeKPath⟩ :
      {y : Σ u v : V, H.Walk u v // IsSafeKPath c w ε k y.2.2}))
    fun _ _ h ↦ Subtype.ext (congrArg
      (fun y : {y : Σ u v : V, H.Walk u v // IsSafeKPath c w ε k y.2.2} ↦ y.1) h)

instance instFiniteMonotoneSafeKPathStrictWeightSigma [Finite V] (c : H.Walk u₀ u₀)
    (w : V → V → ℝ) (ε : ℝ) (k : ℕ) :
    Finite {x : Σ u v : V, H.Walk u v // IsMonotoneSafeKPathStrictWeight c w ε k x.2.2} := by
  simp_rw [isMonotoneSafeKPathStrictWeight_def]; infer_instance

/-- Number of directed monotone safe `k`-paths in `H` with respect to chord order `r`. -/
noncomputable def monotoneSafeKPathCountBy (c : H.Walk u₀ u₀) (w : V → V → ℝ) (ε : ℝ)
    (r : Sym2 V → Sym2 V → Prop) (k : ℕ) : ℕ :=
  Nat.card {x : Σ u v : V, H.Walk u v // IsMonotoneSafeKPathBy c w ε r k x.2.2}
theorem monotoneSafeKPathCountBy_def (c : H.Walk u₀ u₀) (w : V → V → ℝ) (ε : ℝ)
    (r : Sym2 V → Sym2 V → Prop) (k : ℕ) : monotoneSafeKPathCountBy c w ε r k =
      Nat.card {x : Σ u v : V, H.Walk u v // IsMonotoneSafeKPathBy c w ε r k x.2.2} := by rfl
/-- Number of directed strictly weight-monotone safe `k`-paths in `H`. -/
noncomputable def monotoneSafeKPathCountStrictWeight (c : H.Walk u₀ u₀) (w : V → V → ℝ)
    (ε : ℝ) (k : ℕ) : ℕ :=
  monotoneSafeKPathCountBy c w ε (fun e₁ e₂ ↦ sym2EdgeWeight w e₁ < sym2EdgeWeight w e₂) k
theorem monotoneSafeKPathCountStrictWeight_def (c : H.Walk u₀ u₀) (w : V → V → ℝ) (ε : ℝ)
    (k : ℕ) : monotoneSafeKPathCountStrictWeight c w ε k = monotoneSafeKPathCountBy c w ε
      (fun e₁ e₂ ↦ sym2EdgeWeight w e₁ < sym2EdgeWeight w e₂) k := by rfl
theorem monotoneSafeKPathCountStrictWeight_le_countBy [Finite V] (hr : IsChordOrder c w r) :
    monotoneSafeKPathCountStrictWeight c w ε k ≤ monotoneSafeKPathCountBy c w ε r k := by
  rw [monotoneSafeKPathCountStrictWeight_def, monotoneSafeKPathCountBy_def,
    monotoneSafeKPathCountBy_def]
  exact Nat.card_le_card_of_injective
    (fun x : {x : Σ u v : V, H.Walk u v // IsMonotoneSafeKPathBy c w ε
        (fun e₁ e₂ ↦ sym2EdgeWeight w e₁ < sym2EdgeWeight w e₂) k x.2.2} ↦
      (⟨x.1, IsMonotoneSafeKPathStrictWeight.isMonotoneSafeKPathBy hr
        (by rw [isMonotoneSafeKPathStrictWeight_def]; exact x.2)⟩ :
        {y : Σ u v : V, H.Walk u v // IsMonotoneSafeKPathBy c w ε r k y.2.2}))
    fun _ _ h ↦ Subtype.ext (congrArg
      (fun y : {y : Σ u v : V, H.Walk u v // IsMonotoneSafeKPathBy c w ε r k y.2.2} ↦ y.1) h)

/-- **Monotone Dispersion Count Bound (tie-broken order form)**: `H` contains at most
`Fintype.card V ^ 2` directed monotone safe `k`-paths with respect to any `IsChordOrder c w r`. -/
theorem monotoneSafeKPathCountBy_le_sq [Fintype V] [DecidableEq V]
    (hc : IsUnitWeightSpanningCycle w c) (hε : 0 < ε) (hk : 1 ≤ k)
    (hg : (((1 + 2 * ε) * (2 * (k : ℝ)) : ℝ) : EReal) < H.weightedGirth w)
    (hr : IsChordOrder c w r) : monotoneSafeKPathCountBy c w ε r k ≤ Fintype.card V ^ 2 := by
  have hle : monotoneSafeKPathCountBy c w ε r k ≤ Nat.card (V × V) :=
    Nat.card_le_card_of_injective (fun x : {x : Σ u v : V, H.Walk u v //
        IsMonotoneSafeKPathBy c w ε r k x.2.2} ↦ (x.1.1, x.1.2.1))
      fun ⟨⟨_, _, p₁⟩, hp₁⟩ ⟨⟨_, _, p₂⟩, hp₂⟩ heq ↦ by
        injection heq with hu hv; subst hu hv
        cases eq_of_isMonotoneSafeKPathBy hc hε hk hg hr hp₁ hp₂; rfl
  simpa [Nat.card_eq_fintype_card, Fintype.card_prod, sq] using hle

/-- **Monotone Dispersion Count Bound (strict-weight form)**: `H` contains at most
`Fintype.card V ^ 2` directed strictly weight-monotone safe `k`-paths. -/
theorem monotoneSafeKPathCountStrictWeight_le_sq [Fintype V] [DecidableEq V]
    (hc : IsUnitWeightSpanningCycle w c) (hε : 0 < ε) (hk : 1 ≤ k)
    (hg : (((1 + 2 * ε) * (2 * (k : ℝ)) : ℝ) : EReal) < H.weightedGirth w) :
    monotoneSafeKPathCountStrictWeight c w ε k ≤ Fintype.card V ^ 2 :=
  let ⟨_, hr⟩ := exists_isChordOrder c w
  (monotoneSafeKPathCountStrictWeight_le_countBy hr).trans
    (monotoneSafeKPathCountBy_le_sq hc hε hk hg hr)

theorem IsChordOrder.anti {H' : SimpleGraph V} (hH' : H' ≤ H)
    (hcH' : ∀ e ∈ c.edges, e ∈ H'.edgeSet) (hr : IsChordOrder c w r) :
    IsChordOrder (c.transfer H' hcH') w r := by
  have hsub : ∀ {e}, e ∈ (H' \ cycleSubgraph (c.transfer H' hcH')).edgeSet →
      e ∈ (H \ cycleSubgraph c).edgeSet := fun he ↦ by
    rw [mem_edgeSet_sdiff_cycleSubgraph_iff, Walk.edges_transfer] at he
    exact (mem_edgeSet_sdiff_cycleSubgraph_iff c).mpr ⟨edgeSet_mono hH' he.1, he.2⟩
  obtain ⟨h1, h2, h3, h4⟩ := isChordOrder_iff.mp hr
  exact isChordOrder_iff.mpr ⟨fun e he ↦ h1 e (hsub he),
    fun _ _ _ ha hb hd ↦ h2 (hsub ha) (hsub hb) (hsub hd),
    fun _ _ ha hb ↦ h3 (hsub ha) (hsub hb), fun _ _ ha hb ↦ h4 (hsub ha) (hsub hb)⟩

theorem IsChordOrder.nodup_of_isChain (hr : IsChordOrder c w r) {es : List (Sym2 V)}
    (hes : ∀ e ∈ es, e ∈ (H \ cycleSubgraph c).edgeSet) (hch : es.IsChain r) : es.Nodup := by
  obtain ⟨hirr, _⟩ := isChordOrder_iff.mp hr; have hpw := hr.pairwise_of_isChain hes hch
  induction hpw with
  | nil => exact .nil
  | @cons a _ ha _ ih => exact List.nodup_cons.mpr ⟨fun h ↦ hirr a (hes a List.mem_cons_self)
      (ha a h), ih (fun x hx ↦ hes x (List.mem_cons_of_mem _ hx)) hch.tail⟩

theorem IsSafeWalkForChords.toFinset_edges_sdiff [DecidableEq V] {es : List (Sym2 V)} {x y : V}
    {p : H.Walk x y} (hp : IsSafeWalkForChords c w ε es p) :
    p.edges.toFinset \ c.edges.toFinset = es.toFinset := by
  ext f; simp only [Finset.mem_sdiff, List.mem_toFinset]
  exact ⟨fun ⟨hfp, hfc⟩ ↦ (hp.edges_subset hfp).resolve_right hfc, fun hfe ↦
    ⟨hp.subset_edges hfe, ((mem_edgeSet_sdiff_cycleSubgraph_iff c).mp (hp.chords_subset hfe)).2⟩⟩

theorem IsSafeWalkForChords.exists_take :
    ∀ {es : List (Sym2 V)} {x y : V} {p : H.Walk x y} (m : ℕ),
      IsSafeWalkForChords c w ε es p → ∃ (z : V) (p₁ : H.Walk x z),
        IsSafeWalkForChords c w ε (es.take m) p₁
  | _, x, _, _, 0, _ | [], x, _, _, _ + 1, _ => ⟨x, .nil, .nil x⟩
  | _ :: _, _, _, _, m + 1, hp =>
    let ⟨_, q, _, hq, hr_tl, _⟩ := hp.of_cons; let ⟨z, p₁, hp₁⟩ := hr_tl.exists_take m
    ⟨z, q.append p₁, .cons hq hp₁⟩

private lemma mapLe_injective {H' G : SimpleGraph V} (h : H' ≤ G) {u v : V} :
    Function.Injective (fun p : H'.Walk u v ↦ p.mapLe h) :=
  Walk.map_injective_of_injective Function.injective_id u v

private lemma mapLe_transfer {G H' : SimpleGraph V} (hH'G : H' ≤ G) {u v : V} (p : G.Walk u v)
    (hp : ∀ e ∈ p.edges, e ∈ H'.edgeSet) : (p.transfer H' hp).mapLe hH'G = p := by
  induction p with
  | nil => rfl | cons _ q ih => simp only [Walk.transfer, Walk.mapLe]; exact congrArg _ (ih _)

private lemma isForwardDart_transfer_iff {H' : SimpleGraph V} (hH' : H' ≤ H)
    (c : H.Walk u₀ u₀) (hcH' : ∀ e ∈ c.edges, e ∈ H'.edgeSet) (d : H'.Dart) :
    IsForwardDart (c.transfer H' hcH') d ↔ IsForwardDart c ((Hom.ofLE hH').mapDart d) := by
  have hinj : Function.Injective (Hom.ofLE hH').mapDart := fun _ _ heq ↦
    Dart.ext _ _ (by simpa using congrArg Dart.toProd heq)
  rw [isForwardDart_def, isForwardDart_def]; conv_rhs => rw [← mapLe_transfer hH' c hcH']
  change d ∈ (c.transfer H' hcH').darts ↔
    (Hom.ofLE hH').mapDart d ∈ ((c.transfer H' hcH').map (Hom.ofLE hH')).darts
  rw [Walk.darts_map, List.mem_map_of_injective hinj]

theorem IsEdgeSafePath.mapLe {H' : SimpleGraph V} (hH' : H' ≤ H)
    (hcH' : ∀ e ∈ c.edges, e ∈ H'.edgeSet) {e : Sym2 V} {x y : V} {q : H'.Walk x y}
    (hq : IsEdgeSafePath (c.transfer H' hcH') w ε e q) :
    IsEdgeSafePath c w ε e (q.mapLe hH') := by
  rcases isEdgeSafePath_iff.mp hq with ⟨he, u, v, hadj, s, pf, pb, huv, hs, lf, df, lb, db, rfl⟩
  rw [mem_edgeSet_sdiff_cycleSubgraph_iff, Walk.edges_transfer] at he
  refine isEdgeSafePath_iff.mpr ⟨(mem_edgeSet_sdiff_cycleSubgraph_iff c).mpr
    ⟨edgeSet_mono hH' he.1, he.2⟩, u, v, hH' hadj, s, pf.mapLe hH', pb.mapLe hH', huv, hs,
    by simp [lf], fun d hd ↦ ?_, by simp [lb], fun d hd ↦ ?_, by simp [Walk.mapLe]⟩
  · obtain ⟨d', hd', rfl⟩ := List.mem_map.mp (Walk.darts_map _ _ ▸ hd)
    exact (isForwardDart_transfer_iff hH' c hcH' d').mp (df d' hd')
  · obtain ⟨d', hd', rfl⟩ := List.mem_map.mp (Walk.darts_map _ _ ▸ hd)
    rw [← isForwardDart_symm_iff]
    exact (isForwardDart_transfer_iff hH' c hcH' d'.symm).mp
      (isForwardDart_symm_iff.mpr (db d' hd'))

theorem IsSafeWalkForChords.mapLe {H' : SimpleGraph V} (hH' : H' ≤ H)
    (hcH' : ∀ e ∈ c.edges, e ∈ H'.edgeSet) {es : List (Sym2 V)} {x y : V} {q : H'.Walk x y}
    (hq : IsSafeWalkForChords (c.transfer H' hcH') w ε es q) :
    IsSafeWalkForChords c w ε es (q.mapLe hH') := by
  induction hq with
  | nil z => exact .nil z
  | cons hseg _ ih => rw [Walk.mapLe_append]; exact .cons (hseg.mapLe hH' hcH') ih

theorem IsMonotoneSafeKPathBy.mapLe {H' : SimpleGraph V} (hH' : H' ≤ H)
    (hcH' : ∀ e ∈ c.edges, e ∈ H'.edgeSet) {x y : V} {q : H'.Walk x y}
    (hq : IsMonotoneSafeKPathBy (c.transfer H' hcH') w ε r k q) :
    IsMonotoneSafeKPathBy c w ε r k (q.mapLe hH') :=
  let ⟨es, hl, hch, hs⟩ := isMonotoneSafeKPathBy_iff.mp hq
  isMonotoneSafeKPathBy_iff.mpr ⟨es, hl, hch, hs.mapLe hH' hcH'⟩
end CountingInfra

/-! ### Part 2: Warmup Weak Counting Lemma -/

section WeakCounting
variable {V : Type*} [Fintype V] [DecidableEq V] {H : SimpleGraph V} {w : V → V → ℝ}
  {u₀ : V} {c : H.Walk u₀ u₀}

omit [Fintype V] in
private lemma sort_chords_by_order {E₀ : Finset (Sym2 V)}
    (hE₀ : ∀ e, e ∈ E₀ ↔ e ∈ (H \ cycleSubgraph c).edgeSet)
    {r : Sym2 V → Sym2 V → Prop} (hr : IsChordOrder c w r) :
    ∃ chords : List (Sym2 V), chords.Nodup ∧ chords.Pairwise r ∧ chords.toFinset = E₀ := by
  classical
  obtain ⟨hirr, htr, htri, _⟩ := isChordOrder_iff.mp hr
  have hmem : ∀ x : ↥E₀, x.1 ∈ (H \ cycleSubgraph c).edgeSet := fun x ↦ (hE₀ x.1).mp x.2
  let rank (a : ↥E₀) : ℕ := ({b : ↥E₀ | r b.1 a.1} : Finset ↥E₀).card
  have hrank_lt : ∀ {a b : ↥E₀}, r a.1 b.1 → rank a < rank b := fun {a b} hab ↦
    Finset.card_lt_card <| lt_iff_le_not_ge.mpr
      ⟨fun x hx ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
        exact htr (hmem x) (hmem a) (hmem b) hx hab,
       fun hsub ↦ hirr a.1 (hmem a) <| by
        have ha : a ∈ ({x : ↥E₀ | r x.1 b.1} : Finset ↥E₀) := by simp [hab]
        simpa using hsub ha⟩
  obtain ⟨τ, hτ⟩ := exists_equiv_monotone rank
  let chords : List (Sym2 V) := (List.finRange (Fintype.card ↥E₀)).map fun i ↦ (τ i).1
  refine ⟨chords, (List.nodup_finRange _).map (Subtype.val_injective.comp τ.injective),
    List.pairwise_map.mpr ((List.pairwise_lt_finRange _).imp fun {i j} hij ↦ ?_), ?_⟩
  · have hne : (τ i).1 ≠ (τ j).1 := Subtype.coe_ne_coe.mpr fun h ↦ hij.ne (τ.injective h)
    exact (htri (hmem (τ i)) (hmem (τ j)) hne).resolve_right fun hji ↦
      (hrank_lt hji).not_ge (hτ hij.le)
  · ext e; simp only [chords, List.mem_toFinset, List.mem_map, List.mem_finRange, true_and]
    exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ (τ i).2, fun he ↦ ⟨τ.symm ⟨e, he⟩, by simp⟩⟩

private lemma isChain_snoc_of_forall {α : Type*} {r : α → α → Prop} :
    ∀ {l : List α} {e : α}, l.IsChain r → (∀ f ∈ l, r f e) → (l ++ [e]).IsChain r
  | [], _, _, _ => List.isChain_singleton _
  | [a], _, _, hall =>
    List.isChain_cons_cons.mpr ⟨hall a List.mem_cons_self, List.isChain_singleton _⟩
  | _ :: _ :: _, _, hch, hall =>
    let ⟨h1, h2⟩ := List.isChain_cons_cons.mp hch
    List.isChain_cons_cons.mpr ⟨h1,
      isChain_snoc_of_forall h2 fun f hf ↦ hall f (List.mem_cons_of_mem _ hf)⟩

private structure HikerState (c : H.Walk u₀ u₀) (w : V → V → ℝ) (ε : ℝ)
    (r : Sym2 V → Sym2 V → Prop) (allowed : List (Sym2 V)) where
  (orig : V → V) (es : V → List (Sym2 V)) (walk : ∀ z : V, H.Walk (orig z) z)
  (chain : ∀ z, (es z).IsChain r) (sub : ∀ z, ∀ f ∈ es z, f ∈ allowed)
  (safe : ∀ z, IsExtraSafeWalkForChords c w ε (es z) (walk z))

private noncomputable def stepHikers (hc : IsUnitWeightSpanningCycle w c) {ε : ℝ} (hε : 0 < ε)
    {k : ℕ} (hk : 1 ≤ k) (hg : (((1 + 2 * ε) * (2 * (k : ℝ)) : ℝ) : EReal) < H.weightedGirth w)
    {r : Sym2 V → Sym2 V → Prop} {prev : List (Sym2 V)} (st : HikerState c w ε r prev)
    {e : Sym2 V} (he : e ∈ (H \ cycleSubgraph c).edgeSet) (hprev : ∀ f ∈ prev, r f e) :
    {st' : HikerState c w ε r (prev ++ [e]) //
      ((∑ z : V, (st.es z).length : ℕ) : ℝ) + ε * sym2EdgeWeight w e ≤
        ((∑ z : V, (st'.es z).length : ℕ) : ℝ)} := by
  classical
  obtain ⟨heH, henc⟩ := (mem_edgeSet_sdiff_cycleSubgraph_iff c).mp he
  have hex : ∃ u v : V, s(u, v) = e ∧ H.Adj u v := by
    induction e using Sym2.ind with | _ u v => exact ⟨u, v, rfl, heH⟩
  let u := hex.choose; let v := hex.choose_spec.choose
  have huv : s(u, v) = e := hex.choose_spec.choose_spec.1
  have hadj : H.Adj u v := hex.choose_spec.choose_spec.2
  have henc_uv : s(u, v) ∉ c.edges := huv ▸ henc
  have hw_eq : sym2EdgeWeight w e = w u v := by rw [← huv, hc.isPosEdgeWeight.sym2EdgeWeight_mk]
  let t : ℕ := Nat.floor (ε * w u v / 2)
  have ht_le : ∀ s : Fin (t + 1), (s.val : ℝ) ≤ ε * w u v / 2 := fun s ↦
    (Nat.cast_le.mpr (Nat.lt_succ_iff.mp s.isLt)).trans
      (Nat.floor_le (by have := hc.isPosEdgeWeight.pos hadj; positivity))
  have ht4 : ∀ s : Fin (t + 1), (s.val : ℝ) ≤ 4 * ε * w u v := fun s ↦ by
    have := ht_le s; have := mul_nonneg hε.le (hc.isPosEdgeWeight.nonneg hadj); linarith
  have hinj_bwd : ∀ x : V, Function.Injective
      (fun s : Fin (t + 1) ↦ (hc.cycFwdEquiv.symm^[s.val]) x) := fun x s₁ s₂ h ↦ Fin.ext <|
    cycBwdEquiv_iterate_injOn hc.isHamiltonianCycle x
      (hc.step_lt_card_of_le_four_mul_weight hε.le hk hg hadj henc_uv (ht4 s₁))
      (hc.step_lt_card_of_le_four_mul_weight hε.le hk hg hadj henc_uv (ht4 s₂)) h
  have hdisj_uv : ∀ s₁ s₂ : Fin (t + 1),
      (hc.cycFwdEquiv.symm^[s₁.val]) u ≠ (hc.cycFwdEquiv.symm^[s₂.val]) v := fun s₁ s₂ ↦
    hc.cycBwd_iterate_ne_of_chord hε.le hk hg hadj henc_uv (ht4 s₁) (ht4 s₂)
  let Pu (z : V) : Prop := ∃ s : Fin (t + 1), (hc.cycFwdEquiv.symm^[s.val]) u = z
  let Pv (z : V) : Prop := ∃ s : Fin (t + 1), (hc.cycFwdEquiv.symm^[s.val]) v = z
  let permFn (z : V) : V :=
    if hu : Pu z then (hc.cycFwdEquiv.symm^[hu.choose.val]) v
    else if hv : Pv z then (hc.cycFwdEquiv.symm^[hv.choose.val]) u else z
  have hinv : Function.Involutive permFn := fun z ↦ by
    let wz := permFn z; have hwz : wz = permFn z := rfl
    dsimp only [permFn] at hwz; split_ifs at hwz with hu hv
    · change permFn wz = z; dsimp only [permFn]; split_ifs with hu' hv'
      · exact False.elim (hdisj_uv hu'.choose hu.choose (hu'.choose_spec.trans hwz))
      · rw [hinj_bwd v (hv'.choose_spec.trans hwz), hu.choose_spec]
      · exact False.elim (hv' ⟨hu.choose, hwz.symm⟩)
    · change permFn wz = z; dsimp only [permFn]; split_ifs with hu' hv'
      · rw [hinj_bwd u (hu'.choose_spec.trans hwz), hv.choose_spec]
      · exact False.elim (hu' ⟨hv.choose, hwz.symm⟩)
      · exact False.elim (hu' ⟨hv.choose, hwz.symm⟩)
    · have hpz : permFn z = z := hwz; change permFn (permFn z) = z; rw [hpz, hpz]
  let π : V ≃ V := ⟨permFn, permFn, hinv, hinv⟩
  let orig' (z : V) : V := st.orig (permFn z)
  let es' (z : V) : List (Sym2 V) :=
    if Pu z ∨ Pv z then st.es (permFn z) ++ [e] else st.es (permFn z)
  let walk' (z : V) : H.Walk (orig' z) z :=
    if hu : Pu z then
      have hpz : permFn z = (hc.cycFwdEquiv.symm^[hu.choose.val]) v := by
        simp only [permFn, hu, ↓reduceDIte]
      (st.walk (permFn z)).append ((edgeSafeWalk hc.isHamiltonianCycle hadj.symm
        hu.choose.val).copy hpz.symm hu.choose_spec)
    else if hv : Pv z then
      have hpz : permFn z = (hc.cycFwdEquiv.symm^[hv.choose.val]) u := by
        simp only [permFn, hu, hv, ↓reduceDIte]
      (st.walk (permFn z)).append ((edgeSafeWalk hc.isHamiltonianCycle hadj
        hv.choose.val).copy hpz.symm hv.choose_spec)
    else (st.walk (permFn z)).copy rfl (by simp only [permFn, hu, hv, ↓reduceDIte])
  let hst' : HikerState c w ε r (prev ++ [e]) :=
    { orig := orig', es := es', walk := walk'
      chain := fun z ↦ by
        dsimp only [es']; split_ifs
        · exact isChain_snoc_of_forall (st.chain _) fun f hf ↦ hprev f (st.sub _ f hf)
        · exact st.chain _
      sub := fun z f hf ↦ by
        dsimp only [es'] at hf; split_ifs at hf
        · exact (List.mem_append.mp hf).elim (fun hm ↦ List.mem_append_left _ (st.sub _ f hm))
            (List.mem_append_right _)
        · exact List.mem_append_left _ (st.sub _ f hf)
      safe := fun z ↦ by
        by_cases hu : Pu z
        · simp only [es', walk', hu, true_or, ↓reduceIte, ↓reduceDIte]
          have hpz : permFn z = (hc.cycFwdEquiv.symm^[hu.choose.val]) v := by
            simp only [permFn, hu, ↓reduceDIte]
          have he_vu : s(v, u) = e := Sym2.eq_swap.trans huv
          have hseg : IsEdgeExtraSafePath c w ε e
              ((edgeSafeWalk hc.isHamiltonianCycle hadj.symm hu.choose.val).copy
                hpz.symm hu.choose_spec) := by
            rw [isEdgeExtraSafePath_copy, ← he_vu]
            exact isEdgeExtraSafePath_edgeSafeWalk hc.isHamiltonianCycle hadj.symm
              (he_vu ▸ henc) (by rw [he_vu, hw_eq]; exact ht_le hu.choose)
          rw [isEdgeExtraSafePath_def] at hseg
          exact (st.safe _).append (by simpa using IsSafeWalkForChords.cons hseg (.nil z))
        · by_cases hv : Pv z
          · simp only [es', walk', hu, hv, or_true, ↓reduceIte, ↓reduceDIte]
            have hpz : permFn z = (hc.cycFwdEquiv.symm^[hv.choose.val]) u := by
              simp only [permFn, hu, hv, ↓reduceDIte]
            have hseg : IsEdgeExtraSafePath c w ε e
                ((edgeSafeWalk hc.isHamiltonianCycle hadj hv.choose.val).copy
                  hpz.symm hv.choose_spec) := by
              rw [isEdgeExtraSafePath_copy, ← huv]
              exact isEdgeExtraSafePath_edgeSafeWalk hc.isHamiltonianCycle hadj henc_uv
                (by rw [huv, hw_eq]; exact ht_le hv.choose)
            rw [isEdgeExtraSafePath_def] at hseg
            exact (st.safe _).append (by simpa using IsSafeWalkForChords.cons hseg (.nil z))
          · simp only [es', walk', hu, hv, or_self, ↓reduceIte, ↓reduceDIte]
            exact (isSafeWalkForChords_copy _ rfl _).mpr (st.safe (permFn z)) }
  refine ⟨hst', ?_⟩
  let Su := Finset.univ.image (fun s : Fin (t + 1) ↦ (hc.cycFwdEquiv.symm^[s.val]) u)
  let Sv := Finset.univ.image (fun s : Fin (t + 1) ↦ (hc.cycFwdEquiv.symm^[s.val]) v)
  have hcu : Su.card = t + 1 := by
    rw [Finset.card_image_of_injective _ (hinj_bwd u), Finset.card_fin]
  have hcv : Sv.card = t + 1 := by
    rw [Finset.card_image_of_injective _ (hinj_bwd v), Finset.card_fin]
  have hdisj_S : Disjoint Su Sv := Finset.disjoint_left.mpr fun z hzu hzv ↦ by
    obtain ⟨s₁, _, rfl⟩ := Finset.mem_image.mp hzu
    obtain ⟨s₂, _, hs₂⟩ := Finset.mem_image.mp hzv; exact hdisj_uv s₁ s₂ hs₂.symm
  have hlen_each : ∀ z : V, (es' z).length =
      (st.es (π z)).length + if z ∈ Su ∪ Sv then 1 else 0 := fun z ↦ by
    have hiff : (Pu z ∨ Pv z) ↔ z ∈ Su ∪ Sv := by
      simp only [Pu, Pv, Su, Sv, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
    change (if Pu z ∨ Pv z then st.es (permFn z) ++ [e] else st.es (permFn z)).length =
      (st.es (permFn z)).length + if z ∈ Su ∪ Sv then 1 else 0
    simp only [hiff]; split_ifs <;> simp
  have hsum_nat : (∑ z : V, (hst'.es z).length) = (∑ z : V, (st.es z).length) + 2 * (t + 1) := by
    change (∑ z : V, (es' z).length) = _
    rw [Finset.sum_congr rfl fun z _ ↦ hlen_each z, Finset.sum_add_distrib,
      Equiv.sum_comp π (fun z ↦ (st.es z).length)]
    simp only [Finset.sum_boole, Nat.cast_id, Finset.filter_mem_eq_inter, Finset.univ_inter,
      Finset.card_union_of_disjoint hdisj_S, hcu, hcv]; omega
  rw [hsum_nat, hw_eq]; push_cast; linarith [Nat.lt_floor_add_one (ε * w u v / 2)]

/-- **Warmup Weak Counting Lemma (`\label{lem:warmupwc}`, tie-broken order form)**: if
`w(H \ C) ≥ ε⁻¹ * k * |V|`, then `H` contains a monotone extra-safe `k`-path. -/
theorem exists_isMonotoneExtraSafeKPathBy (hc : IsUnitWeightSpanningCycle w c) {ε : ℝ}
    (hε : 0 < ε) {k : ℕ} (hk : 1 ≤ k)
    (hg : (((1 + 2 * ε) * (2 * (k : ℝ)) : ℝ) : EReal) < H.weightedGirth w)
    {r : Sym2 V → Sym2 V → Prop} (hr : IsChordOrder c w r)
    (hw_ge : ε⁻¹ * (k : ℝ) * (Fintype.card V : ℝ) ≤ (H \ cycleSubgraph c).sumEdgeWeights w) :
    ∃ (x y : V) (p : H.Walk x y), IsMonotoneExtraSafeKPathBy c w ε r k p := by
  classical
  let E₀ := (H \ cycleSubgraph c).edgeFinset
  obtain ⟨chords, hnd, hpw, htoFin⟩ :=
    sort_chords_by_order (E₀ := E₀) (fun _ ↦ mem_edgeFinset) hr
  have hrun : ∀ (l : List (Sym2 V)), l.Pairwise r →
      (∀ e ∈ l, e ∈ (H \ cycleSubgraph c).edgeSet) → ∃ st : HikerState c w ε r l,
        ε * (l.map (sym2EdgeWeight w)).sum ≤ ((∑ z : V, (st.es z).length : ℕ) : ℝ) := by
    intro l; induction l using List.reverseRecOn with
    | nil => exact fun _ _ ↦ ⟨⟨id, fun _ ↦ [], fun _ ↦ .nil, fun _ ↦ List.isChain_nil,
        fun _ _ h ↦ by simp at h, fun z ↦ .nil z⟩, by simp⟩
    | append_singleton init e ih =>
      intro hpw_l hsub_l; rw [List.pairwise_append] at hpw_l
      obtain ⟨st₀, hsum₀⟩ := ih hpw_l.1 fun f hf ↦ hsub_l f (List.mem_append_left _ hf)
      obtain ⟨st₁, hstep⟩ := stepHikers hc hε hk hg st₀ (hsub_l e (by simp))
        fun f hf ↦ hpw_l.2.2 f hf e (List.mem_singleton.mpr rfl)
      refine ⟨st₁, ?_⟩; rw [List.map_append, List.sum_append, List.map_singleton,
        List.sum_singleton, mul_add]; linarith
  have hsub_all : ∀ e ∈ chords, e ∈ (H \ cycleSubgraph c).edgeSet := fun e he ↦
    mem_edgeFinset.mp (show e ∈ E₀ from htoFin ▸ List.mem_toFinset.mpr he)
  obtain ⟨st, hsum⟩ := hrun chords hpw hsub_all
  have htot : (chords.map (sym2EdgeWeight w)).sum = (H \ cycleSubgraph c).sumEdgeWeights w := by
    rw [(H \ cycleSubgraph c).sumEdgeWeights_eq_sum_edgeFinset]
    change _ = ∑ e ∈ E₀, sym2EdgeWeight w e; rw [← htoFin, List.sum_toFinset _ hnd]
  have hkn : (k : ℝ) * (Fintype.card V : ℝ) ≤ ((∑ z : V, (st.es z).length : ℕ) : ℝ) :=
    calc (k : ℝ) * (Fintype.card V : ℝ)
        = ε * (ε⁻¹ * (k : ℝ) * (Fintype.card V : ℝ)) := by
          rw [← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hε.ne', one_mul]
      _ ≤ ε * (H \ cycleSubgraph c).sumEdgeWeights w := mul_le_mul_of_nonneg_left hw_ge hε.le
      _ ≤ ((∑ z : V, (st.es z).length : ℕ) : ℝ) := htot ▸ hsum
  have hkn_nat : Fintype.card V * k ≤ ∑ z ∈ Finset.univ, (st.es z).length :=
    (Nat.cast_le (α := ℝ)).mp (by rw [Nat.cast_mul]; linarith)
  have hsum_le : ∑ _ ∈ (Finset.univ : Finset V), k ≤ ∑ z ∈ Finset.univ, (st.es z).length := by
    simpa [Finset.sum_const, smul_eq_mul] using hkn_nat
  obtain ⟨z, _, hkz⟩ := Finset.exists_le_of_sum_le
    (Finset.univ_nonempty_iff.mpr (Fintype.card_pos_iff.mp hc.card_pos)) hsum_le
  obtain ⟨y, p₁, hp₁⟩ := (st.safe z).exists_take k
  exact ⟨st.orig z, y, p₁, isMonotoneExtraSafeKPathBy_iff.mpr
    ⟨(st.es z).take k, List.length_take_of_le hkz, (st.chain z).take k, hp₁⟩⟩

/-- **Warmup Weak Counting Lemma (`\label{lem:warmupwc}`, strict-weight form)**: under distinct
chord weights, `w(H \ C) ≥ ε⁻¹ * k * |V|` implies a strictly weight-monotone extra-safe
`k`-path. -/
theorem exists_isMonotoneExtraSafeKPathStrictWeight (hc : IsUnitWeightSpanningCycle w c)
    (hinj : Set.InjOn (sym2EdgeWeight w) (H \ cycleSubgraph c).edgeSet) {ε : ℝ} (hε : 0 < ε)
    {k : ℕ} (hk : 1 ≤ k)
    (hg : (((1 + 2 * ε) * (2 * (k : ℝ)) : ℝ) : EReal) < H.weightedGirth w)
    (hw_ge : ε⁻¹ * (k : ℝ) * (Fintype.card V : ℝ) ≤ (H \ cycleSubgraph c).sumEdgeWeights w) :
    ∃ (x y : V) (p : H.Walk x y), IsMonotoneExtraSafeKPathStrictWeight c w ε k p := by
  simpa only [isMonotoneExtraSafeKPathStrictWeight_def] using
    exists_isMonotoneExtraSafeKPathBy hc hε hk hg (isChordOrder_strictWeight_of_injOn hinj) hw_ge
end WeakCounting

/-! ### Part 3: Warmup Medium Counting Lemma -/

section MediumCounting
variable {V : Type*} [Fintype V] [DecidableEq V] {H : SimpleGraph V} {w : V → V → ℝ}
  {u₀ : V} {c : H.Walk u₀ u₀}

private lemma exists_shift_isSafeWalkForChords (hc : IsUnitWeightSpanningCycle w c) {ε M : ℝ}
    {s : ℕ} (hs : (s : ℝ) ≤ ε * M / 2) (hε : 0 ≤ ε) :
    ∀ {es : List (Sym2 V)} {x y : V} {p : H.Walk x y},
      IsExtraSafeWalkForChords c w ε es p → (∀ e ∈ es, M ≤ sym2EdgeWeight w e) →
      ∃ p' : H.Walk ((hc.cycFwdEquiv.symm^[s]) x) ((hc.cycFwdEquiv.symm^[s]) y),
        IsSafeWalkForChords c w ε es p'
  | _, _, _, _, .nil _, _ => ⟨.nil, .nil _⟩
  | _, _, _, _, @IsSafeWalkForChords.cons _ _ _ _ _ _ e _ x z _ q p_tl hq hp_tl, hM => by
    have hq_ex : IsEdgeExtraSafePath c w ε e q := by rwa [isEdgeExtraSafePath_def]
    obtain ⟨u, v, hadj, s₀, hxu, hzv, huv, hnot, hs₀, rfl⟩ :=
      (isEdgeExtraSafePath_iff_exists_edgeSafeWalk hc.isHamiltonianCycle).mp hq_ex
    subst huv
    have hstep : ((s₀ + s : ℕ) : ℝ) ≤ ε * sym2EdgeWeight w s(u, v) := by
      push_cast; have := mul_le_mul_of_nonneg_left (hM _ List.mem_cons_self) hε; linarith
    have hx' : ((cycFwdEquiv hc.isHamiltonianCycle).symm^[s₀ + s]) u =
        (hc.cycFwdEquiv.symm^[s]) x := by
      rw [Nat.add_comm, Function.iterate_add_apply]; exact congrArg _ hxu
    have hz' : ((cycFwdEquiv hc.isHamiltonianCycle).symm^[s₀ + s]) v =
        (hc.cycFwdEquiv.symm^[s]) z := by
      rw [Nat.add_comm, Function.iterate_add_apply]; exact congrArg _ hzv
    obtain ⟨r', hr'⟩ := exists_shift_isSafeWalkForChords hc hs hε hp_tl
      fun f hf ↦ hM f (List.mem_cons_of_mem _ hf)
    exact ⟨((edgeSafeWalk hc.isHamiltonianCycle hadj (s₀ + s)).copy hx' hz').append r',
      .cons ((isEdgeSafePath_copy _ hx' hz').mpr
        (isEdgeSafePath_edgeSafeWalk hc.isHamiltonianCycle hadj hnot hstep)) hr'⟩

/-- **Warmup Medium Counting Lemma (`\label{lem:warmupmed}`, tie-broken order form)**: `H`
contains at least `(ε / 2) * (w(H \ C) - ε⁻¹ * k * |V|)` directed monotone safe `k`-paths. -/
theorem monotoneSafeKPathCountBy_ge_medium (hc : IsUnitWeightSpanningCycle w c) {ε : ℝ}
    (hε : 0 < ε) {k : ℕ} (hk : 1 ≤ k)
    (hg : (((1 + 2 * ε) * (2 * (k : ℝ)) : ℝ) : EReal) < H.weightedGirth w)
    {r : Sym2 V → Sym2 V → Prop} (hr : IsChordOrder c w r) :
    (ε / 2) * ((H \ cycleSubgraph c).sumEdgeWeights w - ε⁻¹ * (k : ℝ) * (Fintype.card V : ℝ)) ≤
      (monotoneSafeKPathCountBy c w ε r k : ℝ) := by
  classical
  suffices ∀ (m : ℕ) (E : Finset (Sym2 V)) (G : SimpleGraph V) (cG : G.Walk u₀ u₀)
      (hcG : IsUnitWeightSpanningCycle w cG),
      (((1 + 2 * ε) * (2 * (k : ℝ)) : ℝ) : EReal) < G.weightedGirth w → IsChordOrder cG w r →
      E.card = m → (∀ e ∈ (G \ cycleSubgraph cG).edgeSet, e ∈ E) →
      (ε / 2) * ((G \ cycleSubgraph cG).sumEdgeWeights w -
        ε⁻¹ * (k : ℝ) * (Fintype.card V : ℝ)) ≤ (monotoneSafeKPathCountBy cG w ε r k : ℝ) from
    this _ (H \ cycleSubgraph c).edgeFinset H c hc hg hr rfl fun _ ↦ mem_edgeFinset.mpr
  intro m; induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro E G cG hcG hgG hrG hcard hE; subst hcard
    by_cases hw_lt : (G \ cycleSubgraph cG).sumEdgeWeights w <
        ε⁻¹ * (k : ℝ) * (Fintype.card V : ℝ)
    · exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr hw_lt.le)).trans
        (Nat.cast_nonneg _)
    · obtain ⟨x₀, y₀, p₀, hp₀_mono⟩ :=
        exists_isMonotoneExtraSafeKPathBy hcG hε hk hgG hrG (not_lt.mp hw_lt)
      obtain ⟨es, hlen, hch, hp₀⟩ := isMonotoneExtraSafeKPathBy_iff.mp hp₀_mono
      cases es with
      | nil => simp at hlen; omega
      | cons e₁ es' =>
        have he₁_sd := hp₀.chords_subset List.mem_cons_self
        obtain ⟨he₁_G, he₁_nc⟩ := (mem_edgeSet_sdiff_cycleSubgraph_iff cG).mp he₁_sd
        have hpw := List.pairwise_cons.mp
          (hrG.pairwise_of_isChain (fun _ h ↦ hp₀.chords_subset h) hch)
        have hmin : ∀ e ∈ e₁ :: es', sym2EdgeWeight w e₁ ≤ sym2EdgeWeight w e := fun e he ↦
          (List.mem_cons.mp he).elim (fun h ↦ h ▸ le_rfl) fun h ↦
            (isChordOrder_iff.mp hrG).2.2.2 he₁_sd
              (hp₀.chords_subset (List.mem_cons_of_mem _ h)) (hpw.1 e h)
        let t₁ : ℕ := Nat.floor (ε * sym2EdgeWeight w e₁ / 2)
        have hs_bd : ∀ s : Fin (t₁ + 1), (s.val : ℝ) ≤ ε * sym2EdgeWeight w e₁ / 2 := fun s ↦
          (Nat.cast_le.mpr (Nat.lt_succ_iff.mp s.isLt)).trans
            (Nat.floor_le (by have := hcG.isPosEdgeWeight.sym2EdgeWeight_pos he₁_G; positivity))
        have ht₁_lt : ∀ s : Fin (t₁ + 1), s.val < Fintype.card V := fun s ↦ by
          have hs_le := hs_bd s; induction e₁ using Sym2.ind with | _ u₁ v₁ =>
            rw [hcG.isPosEdgeWeight.sym2EdgeWeight_mk] at hs_le
            have := mul_nonneg hε.le (hcG.isPosEdgeWeight.nonneg he₁_G)
            exact hcG.step_lt_card_of_le_four_mul_weight hε.le hk hgG he₁_G he₁_nc (by linarith)
        have hfam : ∀ s : Fin (t₁ + 1), ∃ p_s : G.Walk ((hcG.cycFwdEquiv.symm^[s.val]) x₀)
              ((hcG.cycFwdEquiv.symm^[s.val]) y₀),
              IsMonotoneSafeKPathBy cG w ε r k p_s ∧ e₁ ∈ p_s.edges := fun s ↦
          let ⟨p_s, hp_s⟩ := exists_shift_isSafeWalkForChords hcG (hs_bd s) hε.le hp₀ hmin
          ⟨p_s, isMonotoneSafeKPathBy_iff.mpr ⟨e₁ :: es', hlen, hch, hp_s⟩,
            hp_s.subset_edges List.mem_cons_self⟩
        let fam (s : Fin (t₁ + 1)) :
            {x : Σ u v : V, G.Walk u v // IsMonotoneSafeKPathBy cG w ε r k x.2.2} :=
          ⟨⟨_, _, (hfam s).choose⟩, (hfam s).choose_spec.1⟩
        have hfam_inj : Function.Injective fam := fun s₁ s₂ heq ↦ Fin.ext <|
          cycBwdEquiv_iterate_injOn hcG.isHamiltonianCycle x₀ (ht₁_lt s₁) (ht₁_lt s₂)
            (congrArg (fun x ↦ x.1.1) heq)
        let G' : SimpleGraph V := G.deleteEdges {e₁}
        have hG'_le : G' ≤ G := G.deleteEdges_le {e₁}
        have hcG' : ∀ f ∈ cG.edges, f ∈ G'.edgeSet := fun f hf ↦ by
          rw [G.edgeSet_deleteEdges, Set.mem_sdiff, Set.mem_singleton_iff]
          exact ⟨cG.edges_subset_edgeSet hf, fun h ↦ he₁_nc (h ▸ hf)⟩
        let c' := cG.transfer G' hcG'
        have hed_eq : (G' \ cycleSubgraph c').edgeFinset =
            (G \ cycleSubgraph cG).edgeFinset.erase e₁ := by
          ext f; simp only [mem_edgeFinset, Finset.mem_erase, c', G',
            mem_edgeSet_sdiff_cycleSubgraph_iff, Walk.edges_transfer, edgeSet_deleteEdges,
            Set.mem_sdiff, Set.mem_singleton_iff]; tauto
        have hE' : ∀ f ∈ (G' \ cycleSubgraph c').edgeSet, f ∈ E.erase e₁ := fun f hf ↦ by
          rw [mem_edgeSet_sdiff_cycleSubgraph_iff, Walk.edges_transfer, G.edgeSet_deleteEdges,
            Set.mem_sdiff, Set.mem_singleton_iff] at hf
          exact Finset.mem_erase.mpr ⟨hf.1.2, hE f ((mem_edgeSet_sdiff_cycleSubgraph_iff cG).mpr
            ⟨hf.1.1, hf.2⟩)⟩
        have hwt_split : (G \ cycleSubgraph cG).sumEdgeWeights w =
            (G' \ cycleSubgraph c').sumEdgeWeights w + sym2EdgeWeight w e₁ := by
          rw [sumEdgeWeights_eq_sum_edgeFinset, sumEdgeWeights_eq_sum_edgeFinset, hed_eq,
            add_comm, Finset.add_sum_erase _ _ (mem_edgeFinset.mpr he₁_sd)]
        let lift : {x : Σ u v : V, G'.Walk u v // IsMonotoneSafeKPathBy c' w ε r k x.2.2} →
            {x : Σ u v : V, G.Walk u v // IsMonotoneSafeKPathBy cG w ε r k x.2.2} :=
          fun x ↦ ⟨⟨x.1.1, x.1.2.1, x.1.2.2.mapLe hG'_le⟩, x.2.mapLe hG'_le hcG'⟩
        have hlift_inj : Function.Injective lift := fun ⟨⟨_, _, _⟩, _⟩ ⟨⟨_, _, _⟩, _⟩ h ↦ by
          dsimp only [lift] at h; injection h with hsig; injection hsig with hu hvq; subst hu
          injection hvq with hv hq; subst hv; cases mapLe_injective hG'_le (eq_of_heq hq); rfl
        have hdisj : ∀ s y, fam s ≠ lift y := fun s y heq ↦ by
          have hmem : e₁ ∈ (fam s).1.2.2.edges := (hfam s).choose_spec.2
          rw [congrArg (fun x : {x : Σ u v : V, G.Walk u v // _} ↦ x.1.2.2.edges) heq] at hmem
          have hmap : (y.1.2.2.mapLe hG'_le).edges = y.1.2.2.edges := by simp [Walk.mapLe]
          have he₁_G' : e₁ ∈ G'.edgeSet := y.1.2.2.edges_subset_edgeSet (hmap ▸ hmem)
          rw [G.edgeSet_deleteEdges] at he₁_G'; exact he₁_G'.2 rfl
        have hcnt_le : (t₁ + 1) + monotoneSafeKPathCountBy c' w ε r k ≤
            monotoneSafeKPathCountBy cG w ε r k := by
          have hle := Nat.card_le_card_of_injective (Sum.elim fam lift)
            (Sum.elim_injective.mpr ⟨hfam_inj, hlift_inj, hdisj⟩)
          rw [Nat.card_sum, Nat.card_fin] at hle; exact hle
        have hrec := ih (E.erase e₁).card (Finset.card_erase_lt_of_mem (hE e₁ he₁_sd))
          (E.erase e₁) G' c' (hcG.transfer hG'_le hcG') (hgG.trans_le (weightedGirth_anti hG'_le))
          (hrG.anti hG'_le hcG') rfl hE'
        have hcnt_real : ((t₁ + 1 : ℕ) : ℝ) + (monotoneSafeKPathCountBy c' w ε r k : ℝ) ≤
            (monotoneSafeKPathCountBy cG w ε r k : ℝ) := by exact_mod_cast hcnt_le
        rw [hwt_split]; push_cast at hcnt_real
        linarith [Nat.lt_floor_add_one (ε * sym2EdgeWeight w e₁ / 2)]

/-- **Warmup Medium Counting Lemma (`\label{lem:warmupmed}`, strict-weight form)**: under distinct
chord weights, `H` contains at least `(ε / 2) * (w(H \ C) - ε⁻¹ * k * |V|)` strictly
weight-monotone safe `k`-paths. -/
theorem monotoneSafeKPathCountStrictWeight_ge_medium (hc : IsUnitWeightSpanningCycle w c)
    (hinj : Set.InjOn (sym2EdgeWeight w) (H \ cycleSubgraph c).edgeSet) {ε : ℝ} (hε : 0 < ε)
    {k : ℕ} (hk : 1 ≤ k)
    (hg : (((1 + 2 * ε) * (2 * (k : ℝ)) : ℝ) : EReal) < H.weightedGirth w) :
    (ε / 2) * ((H \ cycleSubgraph c).sumEdgeWeights w - ε⁻¹ * (k : ℝ) * (Fintype.card V : ℝ)) ≤
      (monotoneSafeKPathCountStrictWeight c w ε k : ℝ) :=
  monotoneSafeKPathCountBy_ge_medium hc hε hk hg (isChordOrder_strictWeight_of_injOn hinj)
end MediumCounting

/-! ### Part 4: Warmup Full Counting Lemma -/

section FullCounting
variable {V : Type*} [Fintype V] [DecidableEq V] {H : SimpleGraph V} {w : V → V → ℝ}
  {u₀ : V} {c : H.Walk u₀ u₀}

/-- **Warmup Full Counting Lemma (`\label{lem:warmupfc}`, tie-broken order form)**: for
`d := w(H \ C) / |V| ≥ 2 * k * ε⁻¹`, `H` contains at least
`(k * |V| / 2) * (ε * d / (2 * k)) ^ k` directed monotone safe `k`-paths. -/
theorem monotoneSafeKPathCountBy_ge_full (hc : IsUnitWeightSpanningCycle w c) {ε : ℝ}
    (hε : 0 < ε) {k : ℕ} (hk : 1 ≤ k)
    (hg : (((1 + 2 * ε) * (2 * (k : ℝ)) : ℝ) : EReal) < H.weightedGirth w)
    {r : Sym2 V → Sym2 V → Prop} (hr : IsChordOrder c w r)
    (hd : 2 * (k : ℝ) * ε⁻¹ ≤
      (H \ cycleSubgraph c).sumEdgeWeights w / (Fintype.card V : ℝ)) :
    ((k : ℝ) * (Fintype.card V : ℝ) / 2) *
      (ε * ((H \ cycleSubgraph c).sumEdgeWeights w / (Fintype.card V : ℝ)) /
        (2 * (k : ℝ))) ^ k ≤ (monotoneSafeKPathCountBy c w ε r k : ℝ) := by
  classical
  let n : ℝ := Fintype.card V; have hn_pos : 0 < n := Nat.cast_pos.mpr hc.card_pos
  have hk_pos : 0 < (k : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hk)
  let d : ℝ := (H \ cycleSubgraph c).sumEdgeWeights w / n
  have hd_pos : 0 < d := lt_of_lt_of_le (by positivity) hd
  let p₀ : ℝ := 2 * (k : ℝ) / (ε * d); have hp₀_pos : 0 < p₀ := by positivity
  have hp₀_le : p₀ ≤ 1 := (div_le_one (by positivity)).mpr <|
    calc 2 * (k : ℝ) = (2 * (k : ℝ) * ε⁻¹) * ε := by
          rw [mul_assoc, inv_mul_cancel₀ hε.ne', mul_one]
      _ ≤ d * ε := mul_le_mul_of_nonneg_right hd hε.le
      _ = ε * d := mul_comm _ _
  let E₀ : Finset (Sym2 V) := (H \ cycleSubgraph c).edgeFinset
  let P := {x : Σ u v : V, H.Walk u v // IsMonotoneSafeKPathBy c w ε r k x.2.2}
  let _ : Fintype P := Fintype.ofFinite P; let I : Finset P := Finset.univ
  let req (x : P) : Finset (Sym2 V) := x.1.2.2.edges.toFinset \ c.edges.toFinset
  have hreq_sub : ∀ x ∈ I, req x ⊆ E₀ := fun x _ f hf ↦ by
    obtain ⟨es, _, _, hs⟩ := isMonotoneSafeKPathBy_iff.mp x.2
    dsimp only [req] at hf; rw [hs.toFinset_edges_sdiff, List.mem_toFinset] at hf
    exact mem_edgeFinset.mpr (hs.chords_subset hf)
  have hreq_card : ∀ x : P, (req x).card = k := fun x ↦ by
    obtain ⟨es, hl, hch, hs⟩ := isMonotoneSafeKPathBy_iff.mp x.2; dsimp only [req]
    rw [hs.toFinset_edges_sdiff,
      List.toFinset_card_of_nodup (hr.nodup_of_isChain (fun _ h ↦ hs.chords_subset h) hch), hl]
  have hS_bound : ∀ S ∈ E₀.powerset,
      (ε / 2) * ((∑ e ∈ S, sym2EdgeWeight w e) - ε⁻¹ * (k : ℝ) * n) ≤
        ∑ x ∈ I with req x ⊆ S, (1 : ℝ) := fun S hS ↦ by
    have hSE₀ : S ⊆ E₀ := Finset.mem_powerset.mp hS
    let HS : SimpleGraph V := cycleSubgraph c ⊔ fromEdgeSet (S : Set (Sym2 V))
    have hHS_le : HS ≤ H := sup_le (cycleSubgraph_le c) fun u v huv ↦
      H.mem_edgeSet.mp (((mem_edgeSet_sdiff_cycleSubgraph_iff c).mp
        (mem_edgeFinset.mp (hSE₀ ((fromEdgeSet_adj _).mp huv).1))).1)
    have hcHS : ∀ e ∈ c.edges, e ∈ HS.edgeSet := fun e he ↦
      edgeSet_mono le_sup_left ((mem_edgeSet_cycleSubgraph_iff c).mpr he)
    let cS := c.transfer HS hcHS
    have hedS : (HS \ cycleSubgraph cS).edgeFinset = S := by
      ext e; induction e using Sym2.ind with | _ u v =>
      simp only [mem_edgeFinset, mem_edgeSet, sdiff_adj, HS, sup_adj, adj_cycleSubgraph_iff, cS,
        Walk.edges_transfer, fromEdgeSet_adj, Finset.mem_coe]
      refine ⟨fun ⟨he_or, hnc⟩ ↦ (he_or.resolve_left hnc).1, fun heS ↦ ?_⟩
      have he_sd := (mem_edgeSet_sdiff_cycleSubgraph_iff c).mp (mem_edgeFinset.mp (hSE₀ heS))
      exact ⟨Or.inr ⟨heS, H.ne_of_adj he_sd.1⟩, he_sd.2⟩
    have hmed := monotoneSafeKPathCountBy_ge_medium (hc.transfer hHS_le hcHS) hε hk
      (hg.trans_le (weightedGirth_anti hHS_le)) (hr.anti hHS_le hcHS)
    rw [sumEdgeWeights_eq_sum_edgeFinset, hedS] at hmed
    have hcnt_le : monotoneSafeKPathCountBy cS w ε r k ≤ ({x ∈ I | req x ⊆ S}).card := by
      let emb : {y : Σ u v : V, HS.Walk u v // IsMonotoneSafeKPathBy cS w ε r k y.2.2} →
          {x : P // x ∈ ({x ∈ I | req x ⊆ S} : Finset P)} := fun y ↦
        ⟨⟨⟨y.1.1, y.1.2.1, y.1.2.2.mapLe hHS_le⟩, y.2.mapLe hHS_le hcHS⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun f hf ↦ by
            simp only [req, Finset.mem_sdiff, List.mem_toFinset] at hf
            have hmap : (y.1.2.2.mapLe hHS_le).edges = y.1.2.2.edges := by simp [Walk.mapLe]
            have hfHS : f ∈ HS.edgeSet := y.1.2.2.edges_subset_edgeSet (hmap ▸ hf.1)
            exact hedS ▸ mem_edgeFinset.mpr
              ((mem_edgeSet_sdiff_cycleSubgraph_iff cS).mpr ⟨hfHS, by simpa [cS] using hf.2⟩)⟩⟩
      have hinj_emb : Function.Injective emb := fun ⟨⟨_, _, _⟩, _⟩ ⟨⟨_, _, _⟩, _⟩ heq ↦ by
        have h1 := congrArg (fun z ↦ z.1.1) heq; dsimp only [emb] at h1
        injection h1 with hu hvq; subst hu; injection hvq with hv hq; subst hv
        cases mapLe_injective hHS_le (eq_of_heq hq); rfl
      have hle := Nat.card_le_card_of_injective emb hinj_emb
      rw [← monotoneSafeKPathCountBy_def, Nat.card_eq_fintype_card, Fintype.card_coe] at hle
      exact hle
    refine hmed.trans ?_; rw [Finset.sum_const, nsmul_eq_mul, mul_one]; exact_mod_cast hcnt_le
  have hexp_le : ∑ S ∈ E₀.powerset, bernoulliProb E₀ p₀ S *
      ((ε / 2) * ((∑ e ∈ S, sym2EdgeWeight w e) - ε⁻¹ * (k : ℝ) * n)) ≤
      ∑ S ∈ E₀.powerset, bernoulliProb E₀ p₀ S * (∑ x ∈ I with req x ⊆ S, (1 : ℝ)) :=
    Finset.sum_le_sum fun S hS ↦
      mul_le_mul_of_nonneg_left (hS_bound S hS) (bernoulliProb_nonneg hp₀_pos.le hp₀_le)
  have hlhs : ∑ S ∈ E₀.powerset, bernoulliProb E₀ p₀ S *
      ((ε / 2) * ((∑ e ∈ S, sym2EdgeWeight w e) - ε⁻¹ * (k : ℝ) * n)) = (k : ℝ) * n / 2 := by
    have hlin : ∑ S ∈ E₀.powerset, bernoulliProb E₀ p₀ S *
        ((ε / 2) * ((∑ e ∈ S, sym2EdgeWeight w e) - ε⁻¹ * (k : ℝ) * n)) =
        (ε / 2) * ((∑ S ∈ E₀.powerset, bernoulliProb E₀ p₀ S * ∑ e ∈ S, sym2EdgeWeight w e) -
          ∑ S ∈ E₀.powerset, bernoulliProb E₀ p₀ S * (ε⁻¹ * (k : ℝ) * n)) := by
      conv_rhs => rw [mul_sub, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hsum_E₀ : ∑ e ∈ E₀, sym2EdgeWeight w e = d * n := by
      rw [← sumEdgeWeights_eq_sum_edgeFinset]; exact (div_mul_cancel₀ _ hn_pos.ne').symm
    rw [hlin, sum_bernoulliProb_mul_sum_mem, sum_bernoulliProb_mul_const, hsum_E₀]
    dsimp only [p₀]; have := hε.ne'; have := hd_pos.ne'; field_simp; ring
  have hrhs : ∑ S ∈ E₀.powerset, bernoulliProb E₀ p₀ S * (∑ x ∈ I with req x ⊆ S, (1 : ℝ)) =
      (monotoneSafeKPathCountBy c w ε r k : ℝ) * p₀ ^ k := by
    rw [sum_bernoulliProb_mul_sum_filter_subset E₀ p₀ I req _ hreq_sub,
      Finset.sum_congr rfl fun x _ ↦ by rw [hreq_card x, mul_one], Finset.sum_const, nsmul_eq_mul]
    have hcard_I : I.card = monotoneSafeKPathCountBy c w ε r k := by
      simp only [I, Finset.card_univ]; exact (Nat.card_eq_fintype_card (α := P)).symm
    rw [hcard_I]
  rw [hlhs, hrhs] at hexp_le
  have hmul := mul_le_mul_of_nonneg_right hexp_le
    (pow_nonneg (by positivity : 0 ≤ ε * d / (2 * (k : ℝ))) k)
  have hcancel : p₀ ^ k * (ε * d / (2 * (k : ℝ))) ^ k = 1 := by
    rw [← mul_pow]; dsimp only [p₀]
    have : (2 * (k : ℝ) / (ε * d)) * (ε * d / (2 * (k : ℝ))) = 1 := by
      have := hε.ne'; have := hd_pos.ne'; have := hk_pos.ne'; field_simp
    rw [this, one_pow]
  rwa [mul_assoc, hcancel, mul_one] at hmul

/-- **Warmup Full Counting Lemma (`\label{lem:warmupfc}`, strict-weight form)**: under distinct
chord weights and `d ≥ 2 * k * ε⁻¹`, `H` contains at least
`(k * |V| / 2) * (ε * d / (2 * k)) ^ k` strictly weight-monotone safe `k`-paths. -/
theorem monotoneSafeKPathCountStrictWeight_ge_full (hc : IsUnitWeightSpanningCycle w c)
    (hinj : Set.InjOn (sym2EdgeWeight w) (H \ cycleSubgraph c).edgeSet) {ε : ℝ} (hε : 0 < ε)
    {k : ℕ} (hk : 1 ≤ k)
    (hg : (((1 + 2 * ε) * (2 * (k : ℝ)) : ℝ) : EReal) < H.weightedGirth w)
    (hd : 2 * (k : ℝ) * ε⁻¹ ≤
      (H \ cycleSubgraph c).sumEdgeWeights w / (Fintype.card V : ℝ)) :
    ((k : ℝ) * (Fintype.card V : ℝ) / 2) *
      (ε * ((H \ cycleSubgraph c).sumEdgeWeights w / (Fintype.card V : ℝ)) /
        (2 * (k : ℝ))) ^ k ≤ (monotoneSafeKPathCountStrictWeight c w ε k : ℝ) :=
  monotoneSafeKPathCountBy_ge_full hc hε hk hg (isChordOrder_strictWeight_of_injOn hinj) hd
end FullCounting

/-! ### Part 5: Warmup Main Theorem -/

section MainTheorem
variable {V : Type*} [Fintype V] [DecidableEq V] {H : SimpleGraph V} {w : V → V → ℝ}
  {u₀ : V} {c : H.Walk u₀ u₀}

/-- **Warmup Off-Cycle Lightness Bound (`\label{thm:warmupmain}`, unconditional `ε > 0`)**:
with zero distinct-weight assumption, `w(H \ C) ≤ 4 * ε⁻¹ * k * |V| ^ (1 + 1 / k)`. -/
theorem warmup_offCycle_totalEdgeWeight_le (hc : IsUnitWeightSpanningCycle w c) {ε : ℝ}
    (hε : 0 < ε) {k : ℕ} (hk : 1 ≤ k)
    (hg : (((1 + 2 * ε) * (2 * (k : ℝ)) : ℝ) : EReal) < H.weightedGirth w) :
    (H \ cycleSubgraph c).sumEdgeWeights w ≤
      4 * ε⁻¹ * (k : ℝ) * (Fintype.card V : ℝ) ^ (1 + (1 : ℝ) / k) := by
  let n : ℝ := Fintype.card V
  have hn1 : 1 ≤ n := by dsimp only [n]; exact_mod_cast Nat.one_le_of_lt hc.three_le_card
  have hn_pos : 0 < n := lt_of_lt_of_le zero_lt_one hn1
  have hk1 : 1 ≤ (k : ℝ) := Nat.one_le_cast.mpr hk
  have hk_pos : 0 < (k : ℝ) := lt_of_lt_of_le zero_lt_one hk1
  let d : ℝ := (H \ cycleSubgraph c).sumEdgeWeights w / n
  have hwt_eq : (H \ cycleSubgraph c).sumEdgeWeights w = d * n :=
    (div_mul_cancel₀ _ hn_pos.ne').symm
  by_cases hd : 2 * (k : ℝ) * ε⁻¹ ≤ d
  · obtain ⟨r, hr⟩ := exists_isChordOrder c w
    have hfull := monotoneSafeKPathCountBy_ge_full hc hε hk hg hr hd
    have hdisp : (monotoneSafeKPathCountBy c w ε r k : ℝ) ≤ n ^ 2 := by
      dsimp only [n]; exact_mod_cast monotoneSafeKPathCountBy_le_sq hc hε hk hg hr
    have hcomb : (n / 2) * (ε * d / (2 * (k : ℝ))) ^ k ≤ (n / 2) * (2 * n) := by
      have hk_ge : (n / 2) * (ε * d / (2 * (k : ℝ))) ^ k ≤
          ((k : ℝ) * n / 2) * (ε * d / (2 * (k : ℝ))) ^ k :=
        mul_le_mul_of_nonneg_right (by nlinarith)
          (pow_nonneg (by have : 0 < d := lt_of_lt_of_le (by positivity) hd; positivity) k)
      linarith [hk_ge.trans (hfull.trans hdisp)]
    have hpow_le : (ε * d / (2 * (k : ℝ))) ^ k ≤ 2 * n :=
      le_of_mul_le_mul_left hcomb (by positivity)
    let Y : ℝ := 2 * n ^ ((1 : ℝ) / k)
    have hY_pow : Y ^ k = (2 : ℝ) ^ k * n := by
      rw [mul_pow, ← Real.rpow_mul_natCast hn_pos.le, one_div_mul_cancel hk_pos.ne',
        Real.rpow_one]
    have h2_le : (2 : ℝ) ≤ (2 : ℝ) ^ k := by
      simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hk
    have hXY : ε * d / (2 * (k : ℝ)) ≤ Y := le_of_pow_le_pow_left₀
      (Nat.one_le_iff_ne_zero.mp hk) (by positivity) (by rw [hY_pow]; nlinarith)
    have hd_le : d ≤ 4 * ε⁻¹ * (k : ℝ) * n ^ ((1 : ℝ) / k) := by
      have hmul := mul_le_mul_of_nonneg_left hXY (by positivity : 0 ≤ 2 * (k : ℝ) * ε⁻¹)
      have hl : (2 * (k : ℝ) * ε⁻¹) * (ε * d / (2 * (k : ℝ))) = d := by
        have := hε.ne'; have := hk_pos.ne'; field_simp
      rw [hl] at hmul; dsimp only [Y] at hmul; linarith
    have hrpow : n ^ ((1 : ℝ) / k) * n = n ^ (1 + (1 : ℝ) / k) := by
      rw [← Real.rpow_add_one hn_pos.ne', add_comm]
    rw [hwt_eq]; calc d * n ≤ (4 * ε⁻¹ * (k : ℝ) * n ^ ((1 : ℝ) / k)) * n :=
          mul_le_mul_of_nonneg_right hd_le hn_pos.le
      _ = 4 * ε⁻¹ * (k : ℝ) * n ^ (1 + (1 : ℝ) / k) := by rw [mul_assoc, hrpow]
  · have hd_lt : d ≤ 2 * (k : ℝ) * ε⁻¹ := le_of_not_ge hd
    have hn_rpow : n ≤ n ^ (1 + (1 : ℝ) / k) := by
      conv_lhs => rw [← Real.rpow_one n]
      exact Real.rpow_le_rpow_of_exponent_le hn1 (le_add_of_nonneg_right (by positivity))
    rw [hwt_eq]
    calc d * n ≤ (2 * (k : ℝ) * ε⁻¹) * n := mul_le_mul_of_nonneg_right hd_lt hn_pos.le
      _ ≤ (4 * ε⁻¹ * (k : ℝ)) * n := by
          have hpos : 0 ≤ ε⁻¹ * (k : ℝ) * n := by positivity
          linarith
      _ ≤ 4 * ε⁻¹ * (k : ℝ) * n ^ (1 + (1 : ℝ) / k) :=
          mul_le_mul_of_nonneg_left hn_rpow (by positivity)

/-- **Warmup Total Weight Bound (`\label{thm:warmupmain}`, unconditional `+ |V|` form)**:
for all `ε > 0`, `w(H) ≤ 4 * ε⁻¹ * k * |V| ^ (1 + 1 / k) + |V|`. -/
theorem warmup_totalEdgeWeight_le_add_card (hc : IsUnitWeightSpanningCycle w c) {ε : ℝ}
    (hε : 0 < ε) {k : ℕ} (hk : 1 ≤ k)
    (hg : (((1 + 2 * ε) * (2 * (k : ℝ)) : ℝ) : EReal) < H.weightedGirth w) :
    H.sumEdgeWeights w ≤
      4 * ε⁻¹ * (k : ℝ) * (Fintype.card V : ℝ) ^ (1 + (1 : ℝ) / k) + (Fintype.card V : ℝ) := by
  rw [← hc.totalEdgeWeight_sdiff_add]; linarith [warmup_offCycle_totalEdgeWeight_le hc hε hk hg]

/-- **Theorem 4.1 (`\label{thm:warmupmain}`, Warmup Monotone-Path Lightness Bound)**: for
`0 < ε ≤ 1` and `1 ≤ k`, any finite graph `H` with a unit-weight spanning cycle and weighted girth
strictly exceeding `(1 + 2 * ε) * (2 * k)` satisfies
`w(H) ≤ 5 * ε⁻¹ * k * |V| ^ (1 + 1 / k)` (with zero distinct-weight assumption). -/
theorem warmup_totalEdgeWeight_le (hc : IsUnitWeightSpanningCycle w c) {ε : ℝ} (hε : 0 < ε)
    (hε1 : ε ≤ 1) {k : ℕ} (hk : 1 ≤ k)
    (hg : (((1 + 2 * ε) * (2 * (k : ℝ)) : ℝ) : EReal) < H.weightedGirth w) :
    H.sumEdgeWeights w ≤
      5 * ε⁻¹ * (k : ℝ) * (Fintype.card V : ℝ) ^ (1 + (1 : ℝ) / k) := by
  let n : ℝ := Fintype.card V
  have hn1 : 1 ≤ n := by dsimp only [n]; exact_mod_cast Nat.one_le_of_lt hc.three_le_card
  have hn_rpow : n ≤ n ^ (1 + (1 : ℝ) / k) := by
    conv_lhs => rw [← Real.rpow_one n]
    exact Real.rpow_le_rpow_of_exponent_le hn1 (le_add_of_nonneg_right (by positivity))
  have h1_fac : 1 ≤ ε⁻¹ * (k : ℝ) :=
    one_le_mul_of_one_le_of_one_le ((one_le_inv₀ hε).mpr hε1) (Nat.one_le_cast.mpr hk)
  have hn_le : n ≤ ε⁻¹ * (k : ℝ) * n ^ (1 + (1 : ℝ) / k) :=
    hn_rpow.trans (le_mul_of_one_le_left (by positivity) h1_fac)
  linarith [warmup_totalEdgeWeight_le_add_card hc hε hk hg]
end MainTheorem

/-! ### Part 6: Concrete Non-Vacuity Witness on `Fin 28` (`K_{14, 14}` with Distinct Chords) -/

section Witness
private def bip28Graph : SimpleGraph (Fin 28) where
  Adj x y := x.val % 2 ≠ y.val % 2
  symm.symm _ _ h := h.symm
  loopless.irrefl _ h := h rfl

private instance instDecidableRelBip28Adj : DecidableRel bip28Graph.Adj := fun x y ↦
  inferInstanceAs (Decidable (x.val % 2 ≠ y.val % 2))

private lemma cycle28_sub_bip28 : ∀ x y : Fin 28, (cycleGraph 28).Adj x y → bip28Graph.Adj x y :=
  by decide

private lemma bip28_degree_eq : ∀ v : Fin 28, bip28Graph.degree v = 14 := by decide

private lemma length_le_weight_of_one_le {w : Fin 28 → Fin 28 → ℝ}
    (h1 : ∀ x y, 1 ≤ w x y) : ∀ {x y : Fin 28} (p : bip28Graph.Walk x y),
      (p.length : ℝ) ≤ p.weight w
  | _, _, .nil => by simp
  | x, _, @Walk.cons _ _ _ z _ _ q => by
    rw [Walk.length_cons, Nat.cast_add, Nat.cast_one, Walk.weight_cons]
    linarith [h1 x z, length_le_weight_of_one_le h1 q]

/-- Joint Section 4 non-vacuity witness on `Fin 28` (`K_{14, 14}` with distinct perturbed chord
weights in `(1, 1.08]` at `k = 1`, `ε = 1 / 3`): simultaneously inhabits
`IsUnitWeightSpanningCycle`, distinct chord weights, weighted girth `> 10 / 3`, the dense regime
`d ≥ 2 * k * ε⁻¹ = 6`, positive and `≤ 28 ^ 2` monotone safe path count, and `thm:warmupmain`. -/
theorem exists_warmup_monotone_lightness_witness_fin_twentyEight :
    ∃ (H : SimpleGraph (Fin 28)) (w : Fin 28 → Fin 28 → ℝ) (c : H.Walk 0 0),
      IsUnitWeightSpanningCycle w c ∧
      Set.InjOn (sym2EdgeWeight w) (H \ cycleSubgraph c).edgeSet ∧
      (((1 + 2 * (1 / 3 : ℝ)) * (2 * (1 : ℕ)) : ℝ) : EReal) < H.weightedGirth w ∧
      2 * ((1 : ℕ) : ℝ) * (1 / 3 : ℝ)⁻¹ ≤
        (H \ cycleSubgraph c).sumEdgeWeights w / (Fintype.card (Fin 28) : ℝ) ∧
      (∃ (x y : Fin 28) (p : H.Walk x y),
        p.IsPath ∧ IsMonotoneExtraSafeKPathStrictWeight c w (1 / 3) 1 p) ∧
      14 ≤ (monotoneSafeKPathCountStrictWeight c w (1 / 3) 1 : ℝ) ∧
      monotoneSafeKPathCountStrictWeight c w (1 / 3) 1 ≤ Fintype.card (Fin 28) ^ 2 ∧
      H.sumEdgeWeights w ≤
        5 * (1 / 3 : ℝ)⁻¹ * ((1 : ℕ) : ℝ) *
          (Fintype.card (Fin 28) : ℝ) ^ (1 + (1 : ℝ) / (1 : ℕ)) := by
  classical
  have htr : ∀ e ∈ (cycleGraph.cycle 25).edges, e ∈ bip28Graph.edgeSet := fun e he ↦ by
    induction e using Sym2.ind with
    | _ x y => exact cycle28_sub_bip28 x y ((cycleGraph.cycle 25).edges_subset_edgeSet he)
  let c₀ : bip28Graph.Walk 0 0 := (cycleGraph.cycle 25).transfer bip28Graph htr
  have hc_ham : c₀.IsHamiltonianCycle :=
    (Walk.IsHamiltonianCycle.cycleGraph_cycle 25).transfer htr
  let w₀ (x y : Fin 28) : ℝ := if s(x, y) ∈ c₀.edges then 1
    else 1 + ((min x.val y.val * 28 + max x.val y.val : ℕ) : ℝ) / 10000
  have h1_w₀ : ∀ x y : Fin 28, 1 ≤ w₀ x y := fun x y ↦ by
    dsimp only [w₀]; split_ifs
    · exact le_rfl
    · exact le_add_of_nonneg_right (by positivity)
  have hpos : bip28Graph.IsPosEdgeWeight w₀ :=
    ⟨fun x y _ ↦ lt_of_lt_of_le zero_lt_one (h1_w₀ x y), fun x y ↦ by
      simp only [w₀, Sym2.eq_swap, Nat.min_comm, Nat.max_comm]⟩
  have hc₀ : IsUnitWeightSpanningCycle w₀ c₀ := isUnitWeightSpanningCycle_iff.mpr
    ⟨hc_ham, hpos, fun e he ↦ by
      induction e using Sym2.ind with | _ _ _ => rw [hpos.sym2EdgeWeight_mk]; simp [w₀, he],
     fun x y _ ↦ h1_w₀ x y⟩
  have hinj : Set.InjOn (sym2EdgeWeight w₀)
      (bip28Graph \ cycleSubgraph c₀).edgeSet := fun e₁ h₁ e₂ h₂ heq ↦ by
    induction e₁ using Sym2.ind with | _ x₁ y₁ =>
    induction e₂ using Sym2.ind with | _ x₂ y₂ =>
      have hn₁ := ((mem_edgeSet_sdiff_cycleSubgraph_iff c₀).mp h₁).2
      have hn₂ := ((mem_edgeSet_sdiff_cycleSubgraph_iff c₀).mp h₂).2
      rw [hpos.sym2EdgeWeight_mk, hpos.sym2EdgeWeight_mk] at heq
      simp only [w₀, hn₁, hn₂, ↓reduceIte] at heq
      have hnat : min x₁.val y₁.val * 28 + max x₁.val y₁.val =
          min x₂.val y₂.val * 28 + max x₂.val y₂.val :=
        Nat.cast_inj.mp (by linarith : ((_ : ℕ) : ℝ) = ((_ : ℕ) : ℝ))
      have := x₁.isLt; have := y₁.isLt; have := x₂.isLt; have := y₂.isLt
      have hpair : (x₁.val = x₂.val ∧ y₁.val = y₂.val) ∨
          (x₁.val = y₂.val ∧ y₁.val = x₂.val) := by omega
      exact Sym2.eq_iff.mpr (hpair.imp (fun h ↦ ⟨Fin.ext h.1, Fin.ext h.2⟩)
        (fun h ↦ ⟨Fin.ext h.1, Fin.ext h.2⟩))
  have hgirth : (((1 + 2 * (1 / 3 : ℝ)) * (2 * (1 : ℕ)) : ℝ) : EReal) <
      bip28Graph.weightedGirth w₀ := by
    rw [bip28Graph.coe_lt_weightedGirth_iff]; intro u q hq
    have h4 : 4 ≤ q.length := by
      have := hq.three_le_length; match q with
      | .cons h1 (.cons h2 (.cons h3' .nil)) => dsimp [bip28Graph] at h1 h2 h3'; omega
      | .cons _ (.cons _ (.cons _ (.cons _ _))) => simp
    have hwt : (4 : ℝ) ≤ q.weight w₀ :=
      (by exact_mod_cast h4 : (4 : ℝ) ≤ q.length).trans (length_le_weight_of_one_le h1_w₀ q)
    obtain ⟨e, _, hmax_eq⟩ := Walk.exists_mem_edges_eq_maxEdgeWeight hpos.symm
      (fun _ _ h ↦ hpos.nonneg h) hq.not_nil
    have hmax_pos := Walk.maxEdgeWeight_pos hpos hq.not_nil
    have hmax_le : Walk.maxEdgeWeight w₀ q ≤ 108 / 100 := by
      rw [← hmax_eq]; induction e using Sym2.ind with | _ x y =>
        rw [hpos.sym2EdgeWeight_mk]; dsimp only [w₀]; split_ifs
        · norm_num
        · have hx := x.isLt; have hy := y.isLt
          have h784 : ((min x.val y.val * 28 + max x.val y.val : ℕ) : ℝ) ≤ 784 := by
            exact_mod_cast (by omega : min x.val y.val * 28 + max x.val y.val ≤ 784)
          linarith
    rw [Walk.normalizedWeight_def, lt_div_iff₀ hmax_pos]; push_cast; linarith
  have hgirth' : (((1 + 2 * (1 / 3 : ℝ)) * (2 * ((1 : ℕ) : ℝ)) : ℝ) : EReal) <
      bip28Graph.weightedGirth w₀ := by simpa using hgirth
  have hcard_edges : bip28Graph.edgeFinset.card = 196 := by
    have hdeg := bip28Graph.sum_degrees_eq_twice_card_edges
    rw [Finset.sum_congr rfl fun v _ ↦ bip28_degree_eq v, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul] at hdeg; omega
  have hsdiff_card : ((bip28Graph \ cycleSubgraph c₀).edgeFinset.card : ℝ) = 168 := by
    have hc_unit : IsUnitWeightSpanningCycle (fun _ _ : Fin 28 ↦ (1 : ℝ)) c₀ :=
      isUnitWeightSpanningCycle_iff.mpr ⟨hc_ham, bip28Graph.isPosEdgeWeight_const zero_lt_one,
        fun _ _ ↦ rfl, fun _ _ _ ↦ le_rfl⟩
    have hsum := hc_unit.totalEdgeWeight_sdiff_add
    rw [sumEdgeWeights_eq_sum_edgeFinset, sumEdgeWeights_eq_sum_edgeFinset] at hsum
    have h1_sym : ∀ e : Sym2 (Fin 28), sym2EdgeWeight (fun _ _ : Fin 28 ↦ (1 : ℝ)) e = 1 :=
      fun e ↦ by
        induction e using Sym2.ind with
        | _ _ _ => exact (bip28Graph.isPosEdgeWeight_const zero_lt_one).sym2EdgeWeight_mk _ _
    simp only [h1_sym, Finset.sum_const, nsmul_eq_mul, mul_one, hcard_edges,
      Fintype.card_fin] at hsum
    rw [edgeFinset_sdiff_cycleSubgraph c₀]; norm_num at hsum; linarith
  have hw_sdiff_ge : 168 ≤ (bip28Graph \ cycleSubgraph c₀).sumEdgeWeights w₀ := by
    rw [sumEdgeWeights_eq_sum_edgeFinset, ← hsdiff_card]
    have hle := Finset.sum_le_sum fun e (he : e ∈ (bip28Graph \ cycleSubgraph c₀).edgeFinset) ↦
      hc₀.one_le_sym2EdgeWeight
        (((mem_edgeSet_sdiff_cycleSubgraph_iff c₀).mp (mem_edgeFinset.mp he)).1)
    simpa using hle
  have hd_ge : 2 * ((1 : ℕ) : ℝ) * (1 / 3 : ℝ)⁻¹ ≤
      (bip28Graph \ cycleSubgraph c₀).sumEdgeWeights w₀ / (Fintype.card (Fin 28) : ℝ) := by
    rw [Fintype.card_fin]; linarith
  obtain ⟨x, y, p, hp_ex⟩ := exists_isMonotoneExtraSafeKPathStrictWeight hc₀ hinj
    (by norm_num) (by omega) hgirth' (by rw [Fintype.card_fin]; linarith)
  have hp_path : p.IsPath := by
    obtain ⟨es, hlen, _, hs⟩ := isMonotoneExtraSafeKPathStrictWeight_iff.mp hp_ex
    cases es with
    | nil => simp at hlen
    | cons e₁ es' =>
      cases es' with
      | cons _ _ => simp at hlen
      | nil =>
        obtain ⟨_, q, r_tl, hq, hr_tl, rfl⟩ := hs.of_cons
        obtain ⟨rfl, rfl⟩ := hr_tl.of_nil; simp only [Walk.copy_rfl_rfl, Walk.append_nil]
        have hq_ex : IsEdgeExtraSafePath c₀ w₀ (1 / 3) e₁ q := by rwa [isEdgeExtraSafePath_def]
        exact hq_ex.isEdgeSafePath.isPath hc₀ (by norm_num) (by omega) hgirth'
  have h14 : 14 ≤ (monotoneSafeKPathCountStrictWeight c₀ w₀ (1 / 3) 1 : ℝ) := by
    have hmed := monotoneSafeKPathCountStrictWeight_ge_medium hc₀ hinj (by norm_num) (by omega)
      hgirth'
    rw [Fintype.card_fin] at hmed; linarith
  exact ⟨bip28Graph, w₀, c₀, hc₀, hinj, hgirth, hd_ge, ⟨x, y, p, hp_path, hp_ex⟩, h14,
    monotoneSafeKPathCountStrictWeight_le_sq hc₀ (by norm_num) (by omega) hgirth',
    warmup_totalEdgeWeight_le hc₀ (by norm_num) (by norm_num) (by omega) hgirth'⟩
end Witness

end Papers.arxiv_2305_18647
