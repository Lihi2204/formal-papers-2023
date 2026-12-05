module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Frédérique Bassino, Cyril Nicaud, Pascal
   Weil, "Random Generation of Subgroups of the Modular Group with a Fixed Isomorphism Type",
   arXiv:2310.18923, https://arxiv.org/abs/2310.18923v1, DOI: https://doi.org/10.37236/12559.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_18923.SubgroupType
public import Papers.arxiv_2310_18923.CountingReduced
public import Papers.arxiv_2310_18923.Silhouette

/-!
# Rank Preservation Under Silhouetting and Counting Subgroups by Isomorphism Type

Formalization of Proposition 3.6 (`prop: rank and small silhouette`) and Proposition 4.3
(`prop: counting subgroups by isom type`, with repaired non-cyclically reduced Case-3 formulas and
explicit counterexamples to the un-repaired statements) of Bassino, Nicaud, and Weil
(`arXiv:2310.18923`), proved under standard Lean axioms.
-/

namespace Papers.arxiv_2310_18923

public section

open scoped MatrixGroups

/-! ### 1. Proposition 3.6: Free Rank Preservation and Small Silhouettes -/

private lemma weakLabeledGraph_toPSLGraph_combType (Γ : WeakLabeledGraph) :
    Γ.toPSLGraph.combType = Γ.combType := by
  classical
  have hcard : ∀ (p : Γ.verts → Prop) (q : ℕ → Prop) [DecidablePred p] [DecidablePred q],
      (∀ v : Γ.verts, p v ↔ q v.1) →
      (Finset.univ.filter p).card = (Γ.verts.filter q).card := fun p q _ _ hpq ↦
    Finset.card_bij (fun v _ ↦ v.1)
      (fun v hv ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
        exact ⟨v.2, (hpq v).mp hv⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun x hx ↦ by
        simp only [Finset.mem_filter] at hx
        exact ⟨⟨x, hx.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hpq _).mpr hx.2⟩, rfl⟩)
  have hmap : ∀ {f : Γ.verts → Option Γ.verts} {g : ℕ → Option ℕ},
      (∀ v, (f v).map Subtype.val = g v.1) → ∀ v w, f v = some w ↔ g v.1 = some w.1 := by
    intro f g hfg v w; rw [← hfg v, Option.map_eq_some_iff]
    exact ⟨fun h ↦ ⟨w, h, rfl⟩, fun ⟨z, hz, hzw⟩ ↦ by rwa [← Subtype.ext hzw]⟩
  ext
  · rw [PSLGraph.combType_n, WeakLabeledGraph.combType_n, Fintype.card_coe]
  · rw [PSLGraph.combType_k₂, WeakLabeledGraph.combType_k₂]; congr 1
    refine hcard _ _ fun v ↦ ?_
    rw [← Γ.toPSLGraph_aEdge v, Option.isSome_map, Option.isSome_iff_exists]
    exact ⟨fun ⟨w, hne, hw⟩ ↦ ⟨⟨w, hw⟩, fun heq ↦ hne (Subtype.ext <| by
        rw [hw, Option.map_some, Option.some.injEq] at heq; exact heq)⟩,
      fun ⟨⟨w, hw⟩, hne⟩ ↦ ⟨w, fun heq ↦ hne (by rw [hw, heq]; rfl), hw⟩⟩
  · rw [PSLGraph.combType_k₃, WeakLabeledGraph.combType_k₃]
    refine hcard _ _ fun v ↦ ⟨fun ⟨w, hne, hw, hbw⟩ ↦
      ⟨w.1, fun h ↦ hne (Subtype.ext h), (hmap Γ.toPSLGraph_bEdge v w).mp hw,
        by rw [← Γ.toPSLGraph_bEdge w, hbw]; rfl⟩,
      fun ⟨z, hne, hz, hbz⟩ ↦ ⟨⟨z, (Γ.bEdge_mem hz).2⟩, fun h ↦ hne (congr_arg Subtype.val h),
        (hmap Γ.toPSLGraph_bEdge v ⟨z, (Γ.bEdge_mem hz).2⟩).mpr hz,
        Option.map_eq_none_iff.mp ((Γ.toPSLGraph_bEdge ⟨z, (Γ.bEdge_mem hz).2⟩).trans hbz)⟩⟩
  · rw [PSLGraph.combType_l₂, WeakLabeledGraph.combType_l₂]
    exact hcard _ _ fun v ↦ hmap Γ.toPSLGraph_aEdge v v
  · rw [PSLGraph.combType_l₃, WeakLabeledGraph.combType_l₃]
    exact hcard _ _ fun v ↦ hmap Γ.toPSLGraph_bEdge v v

private lemma isCyclicallyReduced_of_iso {V₁ V₂ : Type*} {Γ₁ : PSLGraph V₁} {Γ₂ : PSLGraph V₂}
    (φ : Γ₁.Iso Γ₂) (h₂ : Γ₂.IsCyclicallyReduced) : Γ₁.IsCyclicallyReduced := by
  rw [PSLGraph.isCyclicallyReduced_iff] at h₂ ⊢
  rw [PSLGraph.isConnected_iff] at h₂ ⊢
  have hadj : ∀ {x y : V₂}, Γ₂.Adj x y → Γ₁.Adj (φ.toEquiv.symm x) (φ.toEquiv.symm y) := by
    intro x y hxy; rw [PSLGraph.adj_def] at hxy ⊢
    rcases hxy with h | h | h
    · left; have h1 := φ.map_aEdge (φ.toEquiv.symm x); rw [Equiv.apply_symm_apply, h] at h1
      rcases Option.map_eq_some_iff.mp h1.symm with ⟨z, hz, hzy⟩
      rwa [show z = φ.toEquiv.symm y from (φ.toEquiv.symm_apply_eq.mpr hzy.symm).symm] at hz
    · right; left; have h1 := φ.map_bEdge (φ.toEquiv.symm x)
      rw [Equiv.apply_symm_apply, h] at h1
      rcases Option.map_eq_some_iff.mp h1.symm with ⟨z, hz, hzy⟩
      rwa [show z = φ.toEquiv.symm y from (φ.toEquiv.symm_apply_eq.mpr hzy.symm).symm] at hz
    · right; right; have h1 := φ.map_bEdge (φ.toEquiv.symm y)
      rw [Equiv.apply_symm_apply, h] at h1
      rcases Option.map_eq_some_iff.mp h1.symm with ⟨z, hz, hzx⟩
      rwa [show z = φ.toEquiv.symm x from (φ.toEquiv.symm_apply_eq.mpr hzx.symm).symm] at hz
  refine ⟨⟨⟨φ.toEquiv.symm h₂.1.1.some⟩, fun u v ↦ ?_⟩, fun v ↦ ?_⟩
  · have hrt := h₂.1.2 (φ.toEquiv u) (φ.toEquiv v)
    suffices ∀ {x y : V₂}, Relation.ReflTransGen Γ₂.Adj x y →
        Relation.ReflTransGen Γ₁.Adj (φ.toEquiv.symm x) (φ.toEquiv.symm y) by simpa using this hrt
    intro x y p; induction p with
    | refl => exact .refl
    | @tail _ _ _ hbc ih => exact ih.tail (hadj hbc)
  · refine ⟨?_, ?_⟩
    · rw [PSLGraph.hasA_iff, ← Option.isSome_map (f := φ.toEquiv), ← φ.map_aEdge v]
      exact (PSLGraph.hasA_iff _ _).mp (h₂.2 (φ.toEquiv v)).1
    · rw [PSLGraph.hasB_iff]
      rcases (PSLGraph.hasB_iff _ _).mp (h₂.2 (φ.toEquiv v)).2 with hb | ⟨u, hbu⟩
      · left; rw [← Option.isSome_map (f := φ.toEquiv), ← φ.map_bEdge v]; exact hb
      · right; refine ⟨φ.toEquiv.symm u, ?_⟩
        have h1 := φ.map_bEdge (φ.toEquiv.symm u); rw [Equiv.apply_symm_apply, hbu] at h1
        rcases Option.map_eq_some_iff.mp h1.symm with ⟨z, hz, hzv⟩
        rwa [φ.toEquiv.injective hzv] at hz

private lemma freeRank_of_iso_weak {H : Subgroup PSL(2, ℤ)} (hfg : Group.FG H)
    (hcr : (stallingsGraph H).IsCyclicallyReduced) {W : WeakLabeledGraph}
    (hiso : Nonempty ((stallingsGraph H).Iso W.toPSLGraph)) {σ : IsomType}
    (hσ : HasIsomType H σ) : 6 * (σ.r : ℤ) = 6 + rankLinear W.combType := by
  classical
  have : Finite (StallingsVert H) := (stallingsGraph_finite_iff_fg H).mpr hfg
  let _instF : Fintype (StallingsVert H) := Fintype.ofFinite _
  rcases hasIsomType_of_isCyclicallyReduced H hfg hcr with ⟨r, hiso_r, _, hlin⟩
  have hr : σ.r = r := congr_arg IsomType.r (HasIsomType.unique hσ hiso_r)
  rcases hiso with ⟨φ⟩
  have hcomb : subgroupCombType H hfg = W.combType := by
    rw [subgroupCombType_eq H hfg, φ.combType_eq, weakLabeledGraph_toPSLGraph_combType]
  rw [hr, hlin, hcomb, rankLinear_def]; omega

/-- View `silh Γ` as a properly labeled `LabeledCRGraph (silh Γ).combType`. -/
noncomputable def silhLabeledCR (Γ : WeakLabeledGraph) : LabeledCRGraph (silh Γ).combType :=
  ⟨silh Γ, silh_isProperlyLabeled Γ, rfl⟩

theorem silhLabeledCR_val (Γ : WeakLabeledGraph) : (silhLabeledCR Γ).1 = silh Γ := by rfl

private lemma labeledCR_toLabeledReduced_iso {τ : CombType} (Δ : LabeledCRGraph τ)
    (r : Finset.Icc 1 τ.n) :
    Nonempty ((Δ.toLabeledReduced r).toPSLGraph.Iso Δ.1.toPSLGraph) := by
  refine ⟨⟨⟨fun v ↦ ⟨v.1, by rw [Δ.verts_eq]; exact v.2⟩,
    fun v ↦ ⟨v.1, by rw [← Δ.verts_eq]; exact v.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩,
    fun v ↦ ?_, fun v ↦ ?_⟩⟩
  · apply Option.map_injective Subtype.val_injective
    rw [Δ.1.toPSLGraph_aEdge, Option.map_map]
    change _ = ((Δ.toLabeledReduced r).toPSLGraph.aEdge v).map Subtype.val
    rw [(Δ.toLabeledReduced r).toPSLGraph_aEdge, LabeledCRGraph.toLabeledReduced_aEdge]
    rfl
  · apply Option.map_injective Subtype.val_injective
    rw [Δ.1.toPSLGraph_bEdge, Option.map_map]
    change _ = ((Δ.toLabeledReduced r).toPSLGraph.bEdge v).map Subtype.val
    rw [(Δ.toLabeledReduced r).toPSLGraph_bEdge, LabeledCRGraph.toLabeledReduced_bEdge]
    rfl

/-- **Proposition 3.6** (`prop: rank and small silhouette`): if `Γ` is a weakly labeled version of
the Stallings graph of a finitely generated `PSL`-cyclically reduced subgroup `H`, and `H'` has
Stallings graph isomorphic to `(silh Γ).toPSLGraph`, then `H` and `H'` have the same free rank
`r`, `silh Γ = delta1 ↔ r = 0`, and `silh Γ = delta2 ↔ r = 1`. -/
theorem prop_rank_and_small_silhouette {H H' : Subgroup PSL(2, ℤ)}
    (hfg : Group.FG H) (hcr : (stallingsGraph H).IsCyclicallyReduced)
    {Γ : WeakLabeledGraph}
    (hiso : Nonempty ((stallingsGraph H).Iso Γ.toPSLGraph))
    (hiso' : Nonempty ((stallingsGraph H').Iso (silh Γ).toPSLGraph))
    {σ σ' : IsomType} (hσ : HasIsomType H σ) (hσ' : HasIsomType H' σ') :
    σ.r = σ'.r ∧ (silh Γ = delta1 ↔ σ.r = 0) ∧ (silh Γ = delta2 ↔ σ.r = 1) := by
  rcases hiso' with ⟨φ'⟩
  have hfin' : Finite (StallingsVert H') := Finite.of_equiv _ φ'.toEquiv.symm
  have hfg' : Group.FG H' := (stallingsGraph_finite_iff_fg H').mp hfin'
  have hcr' : (stallingsGraph H').IsCyclicallyReduced :=
    isCyclicallyReduced_of_iso φ' (silh Γ).toPSLGraph_isCyclicallyReduced
  have h1 : 6 * (σ.r : ℤ) = 6 + rankLinear Γ.combType := freeRank_of_iso_weak hfg hcr hiso hσ
  have h2 : 6 * (σ'.r : ℤ) = 6 + rankLinear (silh Γ).combType :=
    freeRank_of_iso_weak hfg' hcr' ⟨φ'⟩ hσ'
  have h2s := h2; rw [silh_rankLinear Γ] at h2
  have hr : σ.r = σ'.r := by omega
  refine ⟨hr, ?_, ?_⟩
  · constructor
    · intro h; rw [h, delta1_combType, rankLinear_def] at h2s; dsimp only at h2s; omega
    · intro h0; rw [h0, ← silh_rankLinear Γ] at h1
      rcases (isSilhouette_def _).mp (silh_isSilhouette Γ) with hct | hct | ⟨hk3, hl2, hl3⟩
      · rw [silh_eq_delta1_iff]
        have hc : (silhRaw Γ).verts.card = 1 := by
          rw [← WeakLabeledGraph.combType_n, ← WeakLabeledGraph.norm_combType, ← silh_def, hct]
        rcases (isNormalForm_iff_silhouette (silhRaw Γ)).mp (silhRaw_spec Γ).2 with h | h | ⟨_, h3⟩
        · exact h
        · rw [h, delta2_verts] at hc; exact absurd hc (by decide)
        · omega
      · rw [hct, rankLinear_def] at h1; dsimp only at h1; omega
      · have hpos : 1 ≤ (silh Γ).combType.n := by
          rw [WeakLabeledGraph.combType_n]; exact Finset.card_pos.mpr (silh Γ).verts_nonempty
        rw [rankLinear_def, hk3, hl2, hl3] at h1; omega
  · constructor
    · intro h; rw [h, delta2_combType, rankLinear_def] at h2s; dsimp only at h2s; omega
    · intro h1r; rw [h1r, ← silh_rankLinear Γ] at h1
      rcases (isSilhouette_def _).mp (silh_isSilhouette Γ) with hct | hct | ⟨hk3, hl2, hl3⟩
      · rw [hct, rankLinear_def] at h1; dsimp only at h1; omega
      · rw [silh_eq_delta2_iff]
        have hc : (silhRaw Γ).verts.card = 2 := by
          rw [← WeakLabeledGraph.combType_n, ← WeakLabeledGraph.norm_combType, ← silh_def, hct]
        rcases (isNormalForm_iff_silhouette (silhRaw Γ)).mp (silhRaw_spec Γ).2 with h | h | ⟨_, h3⟩
        · rw [h, delta1_verts] at hc; exact absurd hc (by decide)
        · exact h
        · omega
      · have hpos : 1 ≤ (silh Γ).combType.n := by
          rw [WeakLabeledGraph.combType_n]; exact Finset.card_pos.mpr (silh Γ).verts_nonempty
        rw [rankLinear_def, hk3, hl2, hl3] at h1; omega

/-- Convenient corollary of Proposition 3.6 directly for a properly labeled `LabeledCRGraph`. -/
theorem prop_rank_and_small_silhouette_labeled {τ : CombType} (Γ : LabeledCRGraph τ)
    (r : Finset.Icc 1 τ.n) (r' : Finset.Icc 1 (silh Γ.1).combType.n)
    {σ σ' : IsomType}
    (hσ : HasIsomType (subgroupOfLabeled (Γ.toLabeledReduced r)) σ)
    (hσ' : HasIsomType (subgroupOfLabeled ((silhLabeledCR Γ.1).toLabeledReduced r')) σ') :
    σ.r = σ'.r ∧ (silh Γ.1 = delta1 ↔ σ.r = 0) ∧ (silh Γ.1 = delta2 ↔ σ.r = 1) := by
  have hfg : Group.FG (subgroupOfLabeled (Γ.toLabeledReduced r)) :=
    subgroupOfLabeled_fg (Γ.toLabeledReduced r)
  have hcr : (stallingsGraph (subgroupOfLabeled (Γ.toLabeledReduced r))).IsCyclicallyReduced := by
    have hcrL := (LabeledReducedGraph.isCyclicallyReduced_iff _).mpr
      ⟨Γ.toLabeledReduced_rootHasA r, Γ.toLabeledReduced_rootHasB r⟩
    rw [LabeledReducedGraph.isCyclicallyReduced_iff_toPSLGraph] at hcrL
    have φ := stallingsGraph_acceptedSubgroup (Γ.toLabeledReduced r).toPSLGraph
      ⟨(Γ.toLabeledReduced r).root, (Γ.toLabeledReduced r).root_mem⟩
      (Γ.toLabeledReduced r).toPSLGraph_isReduced
    rw [subgroupOfLabeled_def]
    exact isCyclicallyReduced_of_iso φ.toIso hcrL
  have hiso : Nonempty ((stallingsGraph (subgroupOfLabeled (Γ.toLabeledReduced r))).Iso
      Γ.1.toPSLGraph) := by
    have φ := stallingsGraph_acceptedSubgroup (Γ.toLabeledReduced r).toPSLGraph
      ⟨(Γ.toLabeledReduced r).root, (Γ.toLabeledReduced r).root_mem⟩
      (Γ.toLabeledReduced r).toPSLGraph_isReduced
    rcases labeledCR_toLabeledReduced_iso Γ r with ⟨ψ⟩
    rw [subgroupOfLabeled_def]
    exact ⟨⟨φ.toEquiv.trans ψ.toEquiv,
      fun v ↦ by simp only [Equiv.trans_apply, ψ.map_aEdge, φ.map_aEdge, Option.map_map]; rfl,
      fun v ↦ by simp only [Equiv.trans_apply, ψ.map_bEdge, φ.map_bEdge, Option.map_map]; rfl⟩⟩
  have hiso' : Nonempty ((stallingsGraph (subgroupOfLabeled
      ((silhLabeledCR Γ.1).toLabeledReduced r'))).Iso (silh Γ.1).toPSLGraph) := by
    let Δ := silhLabeledCR Γ.1
    have φ := stallingsGraph_acceptedSubgroup (Δ.toLabeledReduced r').toPSLGraph
      ⟨(Δ.toLabeledReduced r').root, (Δ.toLabeledReduced r').root_mem⟩
      (Δ.toLabeledReduced r').toPSLGraph_isReduced
    rcases labeledCR_toLabeledReduced_iso Δ r' with ⟨ψ⟩
    rw [silhLabeledCR_val Γ.1] at ψ
    change Nonempty ((stallingsGraph (subgroupOfLabeled (Δ.toLabeledReduced r'))).Iso
      (silh Γ.1).toPSLGraph)
    rw [subgroupOfLabeled_def]
    exact ⟨⟨φ.toEquiv.trans ψ.toEquiv,
      fun v ↦ by simp only [Equiv.trans_apply, ψ.map_aEdge, φ.map_aEdge, Option.map_map]; rfl,
      fun v ↦ by simp only [Equiv.trans_apply, ψ.map_bEdge, φ.map_bEdge, Option.map_map]; rfl⟩⟩
  exact prop_rank_and_small_silhouette hfg hcr hiso hiso' hσ hσ'

/-! ### 2. Combinatorial Type Targets and Counts for Isomorphism Types -/

/-- Arithmetic validity predicate for size-`n` `PSL`-cyclically reduced subgroups of isomorphism
type `σ`. -/
def ValidIsomCR (n : ℕ) (σ : IsomType) : Prop :=
  σ.l₂ ≤ n ∧ 2 ∣ (n - σ.l₂) ∧
    3 * σ.l₂ + 4 * σ.l₃ + 6 * σ.r ≤ n + 6 ∧ 2 ∣ (n + 6 - 3 * σ.l₂ - 4 * σ.l₃ - 6 * σ.r)

theorem validIsomCR_iff (n : ℕ) (σ : IsomType) :
    ValidIsomCR n σ ↔ σ.l₂ ≤ n ∧ 2 ∣ (n - σ.l₂) ∧
      3 * σ.l₂ + 4 * σ.l₃ + 6 * σ.r ≤ n + 6 ∧
      2 ∣ (n + 6 - 3 * σ.l₂ - 4 * σ.l₃ - 6 * σ.r) := Iff.rfl

instance instDecidableValidIsomCR (n : ℕ) (σ : IsomType) : Decidable (ValidIsomCR n σ) :=
  inferInstanceAs (Decidable (σ.l₂ ≤ n ∧ 2 ∣ (n - σ.l₂) ∧
    3 * σ.l₂ + 4 * σ.l₃ + 6 * σ.r ≤ n + 6 ∧ 2 ∣ (n + 6 - 3 * σ.l₂ - 4 * σ.l₃ - 6 * σ.r)))

/-- Unique combinatorial type of a size-`n` `PSL`-cyclically reduced graph of isomorphism type
`σ`. -/
@[expose] def combTypeIsomCR (n : ℕ) (σ : IsomType) : CombType :=
  ⟨n, (n - σ.l₂) / 2, (n + 6 - 3 * σ.l₂ - 4 * σ.l₃ - 6 * σ.r) / 2, σ.l₂, σ.l₃⟩

theorem combTypeIsomCR_def (n : ℕ) (σ : IsomType) :
    combTypeIsomCR n σ =
      ⟨n, (n - σ.l₂) / 2, (n + 6 - 3 * σ.l₂ - 4 * σ.l₃ - 6 * σ.r) / 2, σ.l₂, σ.l₃⟩ := by rfl
@[simp] theorem combTypeIsomCR_n (n : ℕ) (σ : IsomType) : (combTypeIsomCR n σ).n = n := by rfl
@[simp] theorem combTypeIsomCR_k₂ (n : ℕ) (σ : IsomType) :
    (combTypeIsomCR n σ).k₂ = (n - σ.l₂) / 2 := by rfl
@[simp] theorem combTypeIsomCR_k₃ (n : ℕ) (σ : IsomType) :
    (combTypeIsomCR n σ).k₃ = (n + 6 - 3 * σ.l₂ - 4 * σ.l₃ - 6 * σ.r) / 2 := by rfl
@[simp] theorem combTypeIsomCR_l₂ (n : ℕ) (σ : IsomType) : (combTypeIsomCR n σ).l₂ = σ.l₂ := by rfl
@[simp] theorem combTypeIsomCR_l₃ (n : ℕ) (σ : IsomType) : (combTypeIsomCR n σ).l₃ = σ.l₃ := by rfl

/-- Arithmetic validity predicate for size-`n` non-`PSL`-cyclically reduced graphs with root
incident to an $a$-edge and isomorphism type `σ`. -/
def ValidIsomHasA (n : ℕ) (σ : IsomType) : Prop :=
  σ.l₂ ≤ n ∧ 2 ∣ (n - σ.l₂) ∧
    3 * σ.l₂ + 4 * σ.l₃ + 6 * σ.r ≤ n + 2 ∧ 2 ∣ (n + 2 - 3 * σ.l₂ - 4 * σ.l₃ - 6 * σ.r)

theorem validIsomHasA_iff (n : ℕ) (σ : IsomType) :
    ValidIsomHasA n σ ↔ σ.l₂ ≤ n ∧ 2 ∣ (n - σ.l₂) ∧
      3 * σ.l₂ + 4 * σ.l₃ + 6 * σ.r ≤ n + 2 ∧
      2 ∣ (n + 2 - 3 * σ.l₂ - 4 * σ.l₃ - 6 * σ.r) := Iff.rfl

instance instDecidableValidIsomHasA (n : ℕ) (σ : IsomType) : Decidable (ValidIsomHasA n σ) :=
  inferInstanceAs (Decidable (σ.l₂ ≤ n ∧ 2 ∣ (n - σ.l₂) ∧
    3 * σ.l₂ + 4 * σ.l₃ + 6 * σ.r ≤ n + 2 ∧ 2 ∣ (n + 2 - 3 * σ.l₂ - 4 * σ.l₃ - 6 * σ.r)))

/-- Unique combinatorial type of a size-`n` non-CR graph with root $a$-edge and isomorphism
type `σ`. -/
@[expose] def combTypeIsomHasA (n : ℕ) (σ : IsomType) : CombType :=
  ⟨n, (n - σ.l₂) / 2, (n + 2 - 3 * σ.l₂ - 4 * σ.l₃ - 6 * σ.r) / 2, σ.l₂, σ.l₃⟩

/-- Combinatorial type of the `PSL`-cyclically reduced graph obtained by adding a $b$-loop at the
root in the `ValidIsomHasA` regime. -/
@[expose] def combTypeIsomHasA_cr (n : ℕ) (σ : IsomType) : CombType :=
  ⟨n, (n - σ.l₂) / 2, (n + 2 - 3 * σ.l₂ - 4 * σ.l₃ - 6 * σ.r) / 2, σ.l₂, σ.l₃ + 1⟩

theorem combTypeIsomHasA_def (n : ℕ) (σ : IsomType) :
    combTypeIsomHasA n σ =
      ⟨n, (n - σ.l₂) / 2, (n + 2 - 3 * σ.l₂ - 4 * σ.l₃ - 6 * σ.r) / 2, σ.l₂, σ.l₃⟩ := by rfl
theorem combTypeIsomHasA_cr_def (n : ℕ) (σ : IsomType) :
    combTypeIsomHasA_cr n σ =
      ⟨n, (n - σ.l₂) / 2, (n + 2 - 3 * σ.l₂ - 4 * σ.l₃ - 6 * σ.r) / 2, σ.l₂, σ.l₃ + 1⟩ := by rfl
@[simp] theorem combTypeIsomHasA_n (n : ℕ) (σ : IsomType) : (combTypeIsomHasA n σ).n = n := by rfl
@[simp] theorem combTypeIsomHasA_k₂ (n : ℕ) (σ : IsomType) :
    (combTypeIsomHasA n σ).k₂ = (n - σ.l₂) / 2 := by rfl
@[simp] theorem combTypeIsomHasA_k₃ (n : ℕ) (σ : IsomType) :
    (combTypeIsomHasA n σ).k₃ = (n + 2 - 3 * σ.l₂ - 4 * σ.l₃ - 6 * σ.r) / 2 := by rfl
@[simp] theorem combTypeIsomHasA_l₂ (n : ℕ) (σ : IsomType) :
    (combTypeIsomHasA n σ).l₂ = σ.l₂ := by rfl
@[simp] theorem combTypeIsomHasA_l₃ (n : ℕ) (σ : IsomType) :
    (combTypeIsomHasA n σ).l₃ = σ.l₃ := by rfl
@[simp] theorem combTypeIsomHasA_cr_n (n : ℕ) (σ : IsomType) :
    (combTypeIsomHasA_cr n σ).n = n := by rfl
@[simp] theorem combTypeIsomHasA_cr_l₃ (n : ℕ) (σ : IsomType) :
    (combTypeIsomHasA_cr n σ).l₃ = σ.l₃ + 1 := by rfl

/-- Arithmetic validity predicate for size-`n` non-`PSL`-cyclically reduced graphs with root
incident to a $b$-edge and isomorphism type `σ` (repaired Case-3 conditions). -/
def ValidIsomHasB (n : ℕ) (σ : IsomType) : Prop :=
  σ.l₂ + 1 ≤ n ∧ 2 ∣ (n - σ.l₂ - 1) ∧
    3 * σ.l₂ + 4 * σ.l₃ + 6 * σ.r ≤ n + 3 ∧ 2 ∣ (n + 3 - 3 * σ.l₂ - 4 * σ.l₃ - 6 * σ.r)

theorem validIsomHasB_iff (n : ℕ) (σ : IsomType) :
    ValidIsomHasB n σ ↔ σ.l₂ + 1 ≤ n ∧ 2 ∣ (n - σ.l₂ - 1) ∧
      3 * σ.l₂ + 4 * σ.l₃ + 6 * σ.r ≤ n + 3 ∧
      2 ∣ (n + 3 - 3 * σ.l₂ - 4 * σ.l₃ - 6 * σ.r) := Iff.rfl

instance instDecidableValidIsomHasB (n : ℕ) (σ : IsomType) : Decidable (ValidIsomHasB n σ) :=
  inferInstanceAs (Decidable (σ.l₂ + 1 ≤ n ∧ 2 ∣ (n - σ.l₂ - 1) ∧
    3 * σ.l₂ + 4 * σ.l₃ + 6 * σ.r ≤ n + 3 ∧ 2 ∣ (n + 3 - 3 * σ.l₂ - 4 * σ.l₃ - 6 * σ.r)))

/-- Unique combinatorial type of a size-`n` non-CR graph with root $b$-edge and isomorphism
type `σ`. -/
@[expose] def combTypeIsomHasB (n : ℕ) (σ : IsomType) : CombType :=
  ⟨n, (n - σ.l₂ - 1) / 2, (n + 3 - 3 * σ.l₂ - 4 * σ.l₃ - 6 * σ.r) / 2, σ.l₂, σ.l₃⟩

/-- Combinatorial type of the `PSL`-cyclically reduced graph obtained by adding an $a$-loop at the
root in the `ValidIsomHasB` regime. -/
@[expose] def combTypeIsomHasB_cr (n : ℕ) (σ : IsomType) : CombType :=
  ⟨n, (n - σ.l₂ - 1) / 2, (n + 3 - 3 * σ.l₂ - 4 * σ.l₃ - 6 * σ.r) / 2, σ.l₂ + 1, σ.l₃⟩

theorem combTypeIsomHasB_def (n : ℕ) (σ : IsomType) :
    combTypeIsomHasB n σ =
      ⟨n, (n - σ.l₂ - 1) / 2, (n + 3 - 3 * σ.l₂ - 4 * σ.l₃ - 6 * σ.r) / 2, σ.l₂, σ.l₃⟩ := by rfl
theorem combTypeIsomHasB_cr_def (n : ℕ) (σ : IsomType) :
    combTypeIsomHasB_cr n σ =
      ⟨n, (n - σ.l₂ - 1) / 2, (n + 3 - 3 * σ.l₂ - 4 * σ.l₃ - 6 * σ.r) / 2, σ.l₂ + 1, σ.l₃⟩ := by
  rfl
@[simp] theorem combTypeIsomHasB_n (n : ℕ) (σ : IsomType) : (combTypeIsomHasB n σ).n = n := by rfl
@[simp] theorem combTypeIsomHasB_k₂ (n : ℕ) (σ : IsomType) :
    (combTypeIsomHasB n σ).k₂ = (n - σ.l₂ - 1) / 2 := by rfl
@[simp] theorem combTypeIsomHasB_k₃ (n : ℕ) (σ : IsomType) :
    (combTypeIsomHasB n σ).k₃ = (n + 3 - 3 * σ.l₂ - 4 * σ.l₃ - 6 * σ.r) / 2 := by rfl
@[simp] theorem combTypeIsomHasB_l₂ (n : ℕ) (σ : IsomType) :
    (combTypeIsomHasB n σ).l₂ = σ.l₂ := by rfl
@[simp] theorem combTypeIsomHasB_l₃ (n : ℕ) (σ : IsomType) :
    (combTypeIsomHasB n σ).l₃ = σ.l₃ := by rfl
@[simp] theorem combTypeIsomHasB_cr_n (n : ℕ) (σ : IsomType) :
    (combTypeIsomHasB_cr n σ).n = n := by rfl
@[simp] theorem combTypeIsomHasB_cr_l₂ (n : ℕ) (σ : IsomType) :
    (combTypeIsomHasB_cr n σ).l₂ = σ.l₂ + 1 := by rfl

/-- A subgroup $H \le \mathrm{PSL}_2(\mathbb{Z})$ has size $n$ iff it is finitely generated and
its Stallings graph has $n$ vertices. -/
def HasSize (H : Subgroup PSL(2, ℤ)) (n : ℕ) : Prop :=
  ∃ hfg : Group.FG H, (subgroupCombType H hfg).n = n

theorem hasSize_iff (H : Subgroup PSL(2, ℤ)) (n : ℕ) :
    HasSize H n ↔ ∃ hfg : Group.FG H, (subgroupCombType H hfg).n = n := Iff.rfl

/-- Number of size-`n` labeled `PSL`-cyclically reduced graphs with isomorphism type `σ`. -/
noncomputable def LCountIsomCR (n : ℕ) (σ : IsomType) : ℕ := by
  classical
  exact Fintype.card { Γ : LabeledReducedGraph n //
    HasIsomType (subgroupOfLabeled Γ) σ ∧ Γ.IsCyclicallyReduced }

theorem LCountIsomCR_def (n : ℕ) (σ : IsomType)
    [Fintype { Γ : LabeledReducedGraph n //
      HasIsomType (subgroupOfLabeled Γ) σ ∧ Γ.IsCyclicallyReduced }] :
    LCountIsomCR n σ = Fintype.card { Γ : LabeledReducedGraph n //
      HasIsomType (subgroupOfLabeled Γ) σ ∧ Γ.IsCyclicallyReduced } := by
  dsimp only [LCountIsomCR]; congr 1; exact Subsingleton.elim _ _

/-- Number of size-`n` labeled `PSL`-reduced graphs of isomorphism type `σ` whose root has an
$a$-edge and no $b$-edge. -/
noncomputable def LCountIsomNotCRHasA (n : ℕ) (σ : IsomType) : ℕ := by
  classical
  exact Fintype.card { Γ : LabeledReducedGraph n //
    HasIsomType (subgroupOfLabeled Γ) σ ∧ Γ.rootHasA ∧ ¬ Γ.rootHasB }

theorem LCountIsomNotCRHasA_def (n : ℕ) (σ : IsomType)
    [Fintype { Γ : LabeledReducedGraph n //
      HasIsomType (subgroupOfLabeled Γ) σ ∧ Γ.rootHasA ∧ ¬ Γ.rootHasB }] :
    LCountIsomNotCRHasA n σ = Fintype.card { Γ : LabeledReducedGraph n //
      HasIsomType (subgroupOfLabeled Γ) σ ∧ Γ.rootHasA ∧ ¬ Γ.rootHasB } := by
  dsimp only [LCountIsomNotCRHasA]; congr 1; exact Subsingleton.elim _ _

/-- Number of size-`n` labeled `PSL`-reduced graphs of isomorphism type `σ` whose root has a
$b$-edge and no $a$-edge. -/
noncomputable def LCountIsomNotCRHasB (n : ℕ) (σ : IsomType) : ℕ := by
  classical
  exact Fintype.card { Γ : LabeledReducedGraph n //
    HasIsomType (subgroupOfLabeled Γ) σ ∧ ¬ Γ.rootHasA ∧ Γ.rootHasB }

theorem LCountIsomNotCRHasB_def (n : ℕ) (σ : IsomType)
    [Fintype { Γ : LabeledReducedGraph n //
      HasIsomType (subgroupOfLabeled Γ) σ ∧ ¬ Γ.rootHasA ∧ Γ.rootHasB }] :
    LCountIsomNotCRHasB n σ = Fintype.card { Γ : LabeledReducedGraph n //
      HasIsomType (subgroupOfLabeled Γ) σ ∧ ¬ Γ.rootHasA ∧ Γ.rootHasB } := by
  dsimp only [LCountIsomNotCRHasB]; congr 1; exact Subsingleton.elim _ _

/-- Total number of size-`n` labeled `PSL`-reduced graphs of isomorphism type `σ`. -/
noncomputable def LCountIsom (n : ℕ) (σ : IsomType) : ℕ := by
  classical
  exact Fintype.card { Γ : LabeledReducedGraph n // HasIsomType (subgroupOfLabeled Γ) σ }

theorem LCountIsom_def (n : ℕ) (σ : IsomType)
    [Fintype { Γ : LabeledReducedGraph n // HasIsomType (subgroupOfLabeled Γ) σ }] :
    LCountIsom n σ =
      Fintype.card { Γ : LabeledReducedGraph n // HasIsomType (subgroupOfLabeled Γ) σ } := by
  dsimp only [LCountIsom]; congr 1; exact Subsingleton.elim _ _

/-- Number of size-`n` `PSL`-cyclically reduced subgroups of isomorphism type `σ`. -/
noncomputable def HCountIsomCR (n : ℕ) (σ : IsomType) : ℕ :=
  Nat.card { H : Subgroup PSL(2, ℤ) //
    HasSize H n ∧ HasIsomType H σ ∧ (stallingsGraph H).IsCyclicallyReduced }

theorem HCountIsomCR_def (n : ℕ) (σ : IsomType) :
    HCountIsomCR n σ = Nat.card { H : Subgroup PSL(2, ℤ) //
      HasSize H n ∧ HasIsomType H σ ∧ (stallingsGraph H).IsCyclicallyReduced } := by rfl

/-- Number of size-`n` non-`PSL`-cyclically reduced subgroups of isomorphism type `σ` whose root
is incident to an $a$-edge. -/
noncomputable def HCountIsomNotCRHasA (n : ℕ) (σ : IsomType) : ℕ :=
  Nat.card { H : Subgroup PSL(2, ℤ) //
    HasSize H n ∧ HasIsomType H σ ∧
      ¬ (stallingsGraph H).IsCyclicallyReduced ∧ (stallingsGraph H).HasA (stallingsRoot H) }

theorem HCountIsomNotCRHasA_def (n : ℕ) (σ : IsomType) :
    HCountIsomNotCRHasA n σ = Nat.card { H : Subgroup PSL(2, ℤ) //
      HasSize H n ∧ HasIsomType H σ ∧
        ¬ (stallingsGraph H).IsCyclicallyReduced ∧ (stallingsGraph H).HasA (stallingsRoot H) } := by
  rfl

/-- Number of size-`n` non-`PSL`-cyclically reduced subgroups of isomorphism type `σ` whose root
is incident to a $b$-edge. -/
noncomputable def HCountIsomNotCRHasB (n : ℕ) (σ : IsomType) : ℕ :=
  Nat.card { H : Subgroup PSL(2, ℤ) //
    HasSize H n ∧ HasIsomType H σ ∧
      ¬ (stallingsGraph H).IsCyclicallyReduced ∧ (stallingsGraph H).HasB (stallingsRoot H) }

theorem HCountIsomNotCRHasB_def (n : ℕ) (σ : IsomType) :
    HCountIsomNotCRHasB n σ = Nat.card { H : Subgroup PSL(2, ℤ) //
      HasSize H n ∧ HasIsomType H σ ∧
        ¬ (stallingsGraph H).IsCyclicallyReduced ∧ (stallingsGraph H).HasB (stallingsRoot H) } := by
  rfl

/-- Total number of size-`n` subgroups of `PSL(2, ℤ)` of isomorphism type `σ`. -/
noncomputable def HCountIsom (n : ℕ) (σ : IsomType) : ℕ :=
  Nat.card { H : Subgroup PSL(2, ℤ) // HasSize H n ∧ HasIsomType H σ }

theorem HCountIsom_def (n : ℕ) (σ : IsomType) :
    HCountIsom n σ = Nat.card { H : Subgroup PSL(2, ℤ) // HasSize H n ∧ HasIsomType H σ } := by rfl

/-! ### 3. Structural Equivalences and Bijections for Isomorphism-Type Regimes -/

private noncomputable def rootedIso_subgroupOfLabeled {n : ℕ} (Γ : LabeledReducedGraph n) :
    (stallingsGraph (subgroupOfLabeled Γ)).RootedIso (stallingsRoot (subgroupOfLabeled Γ))
      Γ.toPSLGraph ⟨Γ.root, Γ.root_mem⟩ := by
  rw [subgroupOfLabeled_def]
  exact stallingsGraph_acceptedSubgroup Γ.toPSLGraph ⟨Γ.root, Γ.root_mem⟩ Γ.toPSLGraph_isReduced

private lemma subgroupOfLabeled_combType {n : ℕ} (Γ : LabeledReducedGraph n) :
    subgroupCombType (subgroupOfLabeled Γ) (subgroupOfLabeled_fg Γ) = Γ.combType := by
  have : Finite (StallingsVert (subgroupOfLabeled Γ)) :=
    (stallingsGraph_finite_iff_fg _).mpr (subgroupOfLabeled_fg Γ)
  let _instF : Fintype (StallingsVert (subgroupOfLabeled Γ)) := Fintype.ofFinite _
  rw [subgroupCombType_eq, (rootedIso_subgroupOfLabeled Γ).toIso.combType_eq,
    Γ.toPSLGraph_combType]

private lemma subgroupOfLabeled_hasA_iff {n : ℕ} (Γ : LabeledReducedGraph n) :
    (stallingsGraph (subgroupOfLabeled Γ)).HasA (stallingsRoot (subgroupOfLabeled Γ)) ↔
      Γ.rootHasA := by
  have φ := rootedIso_subgroupOfLabeled Γ
  rw [PSLGraph.hasA_iff, Γ.rootHasA_iff_toPSLGraph, PSLGraph.hasA_iff, ← φ.map_root,
    φ.map_aEdge, Option.isSome_map]

private lemma subgroupOfLabeled_hasB_iff {n : ℕ} (Γ : LabeledReducedGraph n) :
    (stallingsGraph (subgroupOfLabeled Γ)).HasB (stallingsRoot (subgroupOfLabeled Γ)) ↔
      Γ.rootHasB := by
  have φ := rootedIso_subgroupOfLabeled Γ
  rw [PSLGraph.hasB_iff, Γ.rootHasB_iff_toPSLGraph, PSLGraph.hasB_iff, ← φ.map_root,
    φ.map_bEdge, Option.isSome_map]
  refine or_congr_right ⟨fun ⟨u, hu⟩ ↦ ⟨φ.toEquiv u, by rw [φ.map_bEdge, hu, Option.map_some]⟩,
    fun ⟨u, hu⟩ ↦ ⟨φ.toEquiv.symm u, ?_⟩⟩
  have h1 := φ.map_bEdge (φ.toEquiv.symm u); rw [Equiv.apply_symm_apply, hu] at h1
  rcases Option.map_eq_some_iff.mp h1.symm with ⟨w, hw, hwe⟩
  exact hw.trans (congr_arg some (φ.toEquiv.injective hwe))

private lemma subgroupOfLabeled_isCR_iff {n : ℕ} (Γ : LabeledReducedGraph n) :
    (stallingsGraph (subgroupOfLabeled Γ)).IsCyclicallyReduced ↔ Γ.IsCyclicallyReduced := by
  rw [LabeledReducedGraph.isCyclicallyReduced_iff, ← subgroupOfLabeled_hasA_iff Γ,
    ← subgroupOfLabeled_hasB_iff Γ, PSLGraph.isCyclicallyReduced_iff]
  have hred := (PSLGraph.isReduced_iff _ _).mp (stallingsGraph_isReduced (subgroupOfLabeled Γ))
  exact ⟨fun h ↦ h.2 _, fun ⟨ha, hb⟩ ↦ ⟨hred.1, fun v ↦ by
    classical exact if hv : v = stallingsRoot (subgroupOfLabeled Γ) then hv ▸ ⟨ha, hb⟩
      else hred.2 v hv⟩⟩

private lemma labeledReduced_a_count {n : ℕ} (Γ : LabeledReducedGraph n) :
    2 * Γ.combType.k₂ + Γ.combType.l₂ + (if Γ.rootHasA then 0 else 1) = n := by
  classical
  have h := PSLGraph.combType_a_count Γ.toPSLGraph ⟨Γ.root, Γ.root_mem⟩ Γ.toPSLGraph_isReduced
  rw [Γ.toPSLGraph_combType, Γ.combType_n, ← Γ.rootHasA_iff_toPSLGraph] at h
  convert h

private lemma hasCombType_subgroupOfLabeled {n : ℕ} (Γ : LabeledReducedGraph n) :
    HasCombType (subgroupOfLabeled Γ) Γ.combType :=
  (hasCombType_iff _ _).mpr ⟨subgroupOfLabeled_fg Γ, subgroupOfLabeled_combType Γ⟩

private lemma hasIsomType_of_rank_eq {n : ℕ} {Γ : LabeledReducedGraph n} {σ : IsomType}
    {r : ℕ} (hiso : HasIsomType (subgroupOfLabeled Γ) ⟨Γ.combType.l₂, Γ.combType.l₃, r⟩)
    (hl2 : Γ.combType.l₂ = σ.l₂) (hl3 : Γ.combType.l₃ = σ.l₃) (hr : r = σ.r) :
    HasIsomType (subgroupOfLabeled Γ) σ := by
  have heq : (⟨Γ.combType.l₂, Γ.combType.l₃, r⟩ : IsomType) = σ := by
    ext <;> assumption
  exact heq ▸ hiso

/-- Equivalence characterizing size-`n` labeled `PSL`-cyclically reduced graphs of isomorphism
type `σ`. -/
theorem hasIsomType_and_cr_iff {n : ℕ} (σ : IsomType) (Γ : LabeledReducedGraph n) :
    HasIsomType (subgroupOfLabeled Γ) σ ∧ Γ.IsCyclicallyReduced ↔
      ValidIsomCR n σ ∧ Γ.combType = combTypeIsomCR n σ ∧ Γ.rootHasA ∧ Γ.rootHasB := by
  constructor
  · rintro ⟨hσ, hcr⟩
    have ha := labeledReduced_a_count Γ
    have hAB := (LabeledReducedGraph.isCyclicallyReduced_iff Γ).mp hcr
    have hcrH := (subgroupOfLabeled_isCR_iff Γ).mpr hcr
    rcases freeRank_eq_of_hasCombType_hasIsomType (hasCombType_subgroupOfLabeled Γ) hσ with
      ⟨hl2, hl3, hrank, _, _, _⟩
    have hrk := hrank hcrH
    simp only [hAB.1, ↓reduceIte, add_zero] at ha; rw [Γ.combType_n] at hrk
    refine ⟨⟨by omega, ⟨Γ.combType.k₂, by omega⟩, by omega, ⟨Γ.combType.k₃, by omega⟩⟩, ?_, hAB⟩
    ext <;> simp only [combTypeIsomCR_n, combTypeIsomCR_k₂, combTypeIsomCR_k₃, combTypeIsomCR_l₂,
      combTypeIsomCR_l₃, Γ.combType_n] <;> omega
  · rintro ⟨hval, hct, hA, hB⟩
    have hcr : Γ.IsCyclicallyReduced := (LabeledReducedGraph.isCyclicallyReduced_iff Γ).mpr ⟨hA, hB⟩
    rcases hasIsomType_of_isCyclicallyReduced (subgroupOfLabeled Γ) (subgroupOfLabeled_fg Γ)
        ((subgroupOfLabeled_isCR_iff Γ).mpr hcr) with
      ⟨r, hiso, hrank, _⟩
    rw [subgroupOfLabeled_combType Γ] at hiso hrank
    have hle := hval.2.2.1
    have h2k : 2 * Γ.combType.k₃ = n + 6 - 3 * σ.l₂ - 4 * σ.l₃ - 6 * σ.r := by
      rw [hct, combTypeIsomCR_k₃]; exact Nat.mul_div_cancel' hval.2.2.2
    have hct' := hct; rw [combTypeIsomCR_def] at hct'
    have h1 : Γ.combType.l₂ = σ.l₂ := by rw [hct']
    have h2 : Γ.combType.l₃ = σ.l₃ := by rw [hct']
    have hn : Γ.combType.n = n := Γ.combType_n
    rw [h1, h2, hn] at hrank
    exact ⟨hasIsomType_of_rank_eq hiso h1 h2 (by omega), hcr⟩

/-- Equivalence characterizing size-`n` (`2 ≤ n`) non-CR labeled graphs with root $a$-edge and
isomorphism type `σ`. -/
theorem hasIsomType_and_hasA_not_hasB_iff {n : ℕ} (hn : 2 ≤ n) (σ : IsomType)
    (Γ : LabeledReducedGraph n) :
    HasIsomType (subgroupOfLabeled Γ) σ ∧ Γ.rootHasA ∧ ¬ Γ.rootHasB ↔
      ValidIsomHasA n σ ∧ Γ.combType = combTypeIsomHasA n σ ∧ Γ.rootHasA ∧ ¬ Γ.rootHasB := by
  constructor
  · rintro ⟨hσ, hA, hnB⟩
    have ha := labeledReduced_a_count Γ
    have hncrH : ¬ (stallingsGraph (subgroupOfLabeled Γ)).IsCyclicallyReduced := fun h ↦
      hnB ((LabeledReducedGraph.isCyclicallyReduced_iff Γ).mp
        ((subgroupOfLabeled_isCR_iff Γ).mp h)).2
    have hAH := (subgroupOfLabeled_hasA_iff Γ).mpr hA
    rcases freeRank_eq_of_hasCombType_hasIsomType (hasCombType_subgroupOfLabeled Γ) hσ with
      ⟨hl2, hl3, _, hrank, _, _⟩
    have hrk := hrank (by rw [Γ.combType_n]; exact hn) hncrH hAH
    simp only [hA, ↓reduceIte, add_zero] at ha; rw [Γ.combType_n] at hrk
    refine ⟨⟨by omega, ⟨Γ.combType.k₂, by omega⟩, by omega, ⟨Γ.combType.k₃, by omega⟩⟩,
      ?_, hA, hnB⟩
    ext <;> simp only [combTypeIsomHasA_n, combTypeIsomHasA_k₂, combTypeIsomHasA_k₃,
      combTypeIsomHasA_l₂, combTypeIsomHasA_l₃, Γ.combType_n] <;> omega
  · rintro ⟨hval, hct, hA, hnB⟩
    have hncrH : ¬ (stallingsGraph (subgroupOfLabeled Γ)).IsCyclicallyReduced := fun h ↦
      hnB ((LabeledReducedGraph.isCyclicallyReduced_iff Γ).mp
        ((subgroupOfLabeled_isCR_iff Γ).mp h)).2
    have hAH := (subgroupOfLabeled_hasA_iff Γ).mpr hA
    have h2H : 2 ≤ (subgroupCombType (subgroupOfLabeled Γ) (subgroupOfLabeled_fg Γ)).n := by
      rw [subgroupOfLabeled_combType Γ, Γ.combType_n]; exact hn
    rcases hasIsomType_of_not_cr_hasA (subgroupOfLabeled Γ) (subgroupOfLabeled_fg Γ)
        h2H hncrH hAH with
      ⟨r, hiso, hrank, _⟩
    rw [subgroupOfLabeled_combType Γ] at hiso hrank
    have hle := hval.2.2.1
    have h2k : 2 * Γ.combType.k₃ = n + 2 - 3 * σ.l₂ - 4 * σ.l₃ - 6 * σ.r := by
      rw [hct, combTypeIsomHasA_k₃]; exact Nat.mul_div_cancel' hval.2.2.2
    have hct' := hct; rw [combTypeIsomHasA_def] at hct'
    have h1 : Γ.combType.l₂ = σ.l₂ := by rw [hct']
    have h2 : Γ.combType.l₃ = σ.l₃ := by rw [hct']
    have hne : Γ.combType.n = n := Γ.combType_n
    rw [h1, h2, hne] at hrank
    exact ⟨hasIsomType_of_rank_eq hiso h1 h2 (by omega), hA, hnB⟩

/-- Equivalence characterizing size-`n` (`2 ≤ n`) non-CR labeled graphs with root $b$-edge and
isomorphism type `σ` (repaired Case-3 characterization). -/
theorem hasIsomType_and_not_hasA_hasB_iff {n : ℕ} (hn : 2 ≤ n) (σ : IsomType)
    (Γ : LabeledReducedGraph n) :
    HasIsomType (subgroupOfLabeled Γ) σ ∧ ¬ Γ.rootHasA ∧ Γ.rootHasB ↔
      ValidIsomHasB n σ ∧ Γ.combType = combTypeIsomHasB n σ ∧ ¬ Γ.rootHasA ∧ Γ.rootHasB := by
  constructor
  · rintro ⟨hσ, hnA, hB⟩
    have ha := labeledReduced_a_count Γ
    have hncrH : ¬ (stallingsGraph (subgroupOfLabeled Γ)).IsCyclicallyReduced := fun h ↦
      hnA ((LabeledReducedGraph.isCyclicallyReduced_iff Γ).mp
        ((subgroupOfLabeled_isCR_iff Γ).mp h)).1
    have hBH := (subgroupOfLabeled_hasB_iff Γ).mpr hB
    rcases freeRank_eq_of_hasCombType_hasIsomType (hasCombType_subgroupOfLabeled Γ) hσ with
      ⟨hl2, hl3, _, _, hrank, _⟩
    have hrk := hrank (by rw [Γ.combType_n]; exact hn) hncrH hBH
    simp only [hnA, ↓reduceIte] at ha; rw [Γ.combType_n] at hrk
    refine ⟨⟨by omega, ⟨Γ.combType.k₂, by omega⟩, by omega, ⟨Γ.combType.k₃, by omega⟩⟩,
      ?_, hnA, hB⟩
    ext <;> simp only [combTypeIsomHasB_n, combTypeIsomHasB_k₂, combTypeIsomHasB_k₃,
      combTypeIsomHasB_l₂, combTypeIsomHasB_l₃, Γ.combType_n] <;> omega
  · rintro ⟨hval, hct, hnA, hB⟩
    have hncrH : ¬ (stallingsGraph (subgroupOfLabeled Γ)).IsCyclicallyReduced := fun h ↦
      hnA ((LabeledReducedGraph.isCyclicallyReduced_iff Γ).mp
        ((subgroupOfLabeled_isCR_iff Γ).mp h)).1
    have hBH := (subgroupOfLabeled_hasB_iff Γ).mpr hB
    have h2H : 2 ≤ (subgroupCombType (subgroupOfLabeled Γ) (subgroupOfLabeled_fg Γ)).n := by
      rw [subgroupOfLabeled_combType Γ, Γ.combType_n]; exact hn
    rcases hasIsomType_of_not_cr_hasB (subgroupOfLabeled Γ) (subgroupOfLabeled_fg Γ)
        h2H hncrH hBH with
      ⟨r, hiso, hrank, _⟩
    rw [subgroupOfLabeled_combType Γ] at hiso hrank
    have hle := hval.2.2.1
    have h2k : 2 * Γ.combType.k₃ = n + 3 - 3 * σ.l₂ - 4 * σ.l₃ - 6 * σ.r := by
      rw [hct, combTypeIsomHasB_k₃]; exact Nat.mul_div_cancel' hval.2.2.2
    have hct' := hct; rw [combTypeIsomHasB_def] at hct'
    have h1 : Γ.combType.l₂ = σ.l₂ := by rw [hct']
    have h2 : Γ.combType.l₃ = σ.l₃ := by rw [hct']
    have hne : Γ.combType.n = n := Γ.combType_n
    rw [h1, h2, hne] at hrank
    exact ⟨hasIsomType_of_rank_eq hiso h1 h2 (by omega), hnA, hB⟩

/-- Bijection between size-`n` labeled `PSL`-cyclically reduced graphs of isomorphism type `σ`
(when `ValidIsomCR n σ`) and pairs `(Δ, r)` of a `LabeledCRGraph` of type `combTypeIsomCR n σ`
and a root `r ∈ {1, ..., n}`. -/
noncomputable def labeledReducedIsomCREquiv (n : ℕ) (σ : IsomType) (hval : ValidIsomCR n σ) :
    { Γ : LabeledReducedGraph n //
      HasIsomType (subgroupOfLabeled Γ) σ ∧ Γ.IsCyclicallyReduced } ≃
      LabeledCRGraph (combTypeIsomCR n σ) × Finset.Icc 1 n :=
  (Equiv.subtypeEquivRight fun Γ ↦ by
    rw [hasIsomType_and_cr_iff]
    exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨hval, h⟩⟩).trans
    (labeledReducedEquivCR (combTypeIsomCR n σ))

/-- Bijection between size-`n` (`2 ≤ n`) non-CR labeled graphs of isomorphism type `σ` with root
$a$-edge (when `ValidIsomHasA n σ`) and `bLoops`-pairs over `combTypeIsomHasA_cr n σ`. -/
noncomputable def labeledReducedIsomHasAEquiv (n : ℕ) (σ : IsomType) (hn : 2 ≤ n)
    (hval : ValidIsomHasA n σ) :
    { Γ : LabeledReducedGraph n //
      HasIsomType (subgroupOfLabeled Γ) σ ∧ Γ.rootHasA ∧ ¬ Γ.rootHasB } ≃
      Σ Δ : LabeledCRGraph (combTypeIsomHasA_cr n σ), Δ.bLoops :=
  (Equiv.subtypeEquivRight fun Γ ↦ by
    rw [hasIsomType_and_hasA_not_hasB_iff hn]
    exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨hval, h⟩⟩).trans
    (labeledReducedEquivAddBLoop (combTypeIsomHasA n σ))

/-- Bijection between size-`n` (`2 ≤ n`) non-CR labeled graphs of isomorphism type `σ` with root
$b$-edge (when `ValidIsomHasB n σ`) and `aLoops`-pairs over `combTypeIsomHasB_cr n σ`. -/
noncomputable def labeledReducedIsomHasBEquiv (n : ℕ) (σ : IsomType) (hn : 2 ≤ n)
    (hval : ValidIsomHasB n σ) :
    { Γ : LabeledReducedGraph n //
      HasIsomType (subgroupOfLabeled Γ) σ ∧ ¬ Γ.rootHasA ∧ Γ.rootHasB } ≃
      Σ Δ : LabeledCRGraph (combTypeIsomHasB_cr n σ), Δ.aLoops :=
  (Equiv.subtypeEquivRight fun Γ ↦ by
    rw [hasIsomType_and_not_hasA_hasB_iff hn]
    exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨hval, h⟩⟩).trans
    (labeledReducedEquivAddALoop (combTypeIsomHasB n σ))

/-- Three-way decomposition equivalence of size-`n` (`2 ≤ n`) labeled `PSL`-reduced graphs of
isomorphism type `σ`. -/
noncomputable def labeledReducedIsomDecompEquiv (n : ℕ) (σ : IsomType) (hn : 2 ≤ n) :
    { Γ : LabeledReducedGraph n // HasIsomType (subgroupOfLabeled Γ) σ } ≃
      { Γ : LabeledReducedGraph n //
        HasIsomType (subgroupOfLabeled Γ) σ ∧ Γ.IsCyclicallyReduced } ⊕
      { Γ : LabeledReducedGraph n //
        HasIsomType (subgroupOfLabeled Γ) σ ∧ Γ.rootHasA ∧ ¬ Γ.rootHasB } ⊕
      { Γ : LabeledReducedGraph n //
        HasIsomType (subgroupOfLabeled Γ) σ ∧ ¬ Γ.rootHasA ∧ Γ.rootHasB } where
  toFun Γ := by
    classical
    exact if ha : Γ.1.rootHasA then
      if hb : Γ.1.rootHasB then
        .inl ⟨Γ.1, Γ.2, (LabeledReducedGraph.isCyclicallyReduced_iff _).mpr ⟨ha, hb⟩⟩
      else .inr (.inl ⟨Γ.1, Γ.2, ha, hb⟩)
    else .inr (.inr ⟨Γ.1, Γ.2, ha, (Γ.1.rootHasA_or_rootHasB hn).resolve_left ha⟩)
  invFun
    | .inl Γ => ⟨Γ.1, Γ.2.1⟩
    | .inr (.inl Γ) => ⟨Γ.1, Γ.2.1⟩
    | .inr (.inr Γ) => ⟨Γ.1, Γ.2.1⟩
  left_inv Γ := by classical dsimp only; split_ifs <;> rfl
  right_inv
    | .inl Γ => by
      classical
      have hAB := (LabeledReducedGraph.isCyclicallyReduced_iff Γ.1).mp Γ.2.2
      simp only [hAB.1, hAB.2, ↓reduceDIte]
    | .inr (.inl Γ) => by classical simp only [Γ.2.2.1, Γ.2.2.2, ↓reduceDIte]
    | .inr (.inr Γ) => by classical simp only [Γ.2.2.1, ↓reduceDIte]

/-! ### 4. Proposition 4.3: Labeled and Subgroup Counts by Isomorphism Type -/

/-- Labeled count for size-`n` `PSL`-cyclically reduced graphs of isomorphism type `σ`. -/
theorem LCountIsomCR_eq (n : ℕ) (σ : IsomType) :
    LCountIsomCR n σ = if ValidIsomCR n σ then n * sCount (combTypeIsomCR n σ) else 0 := by
  classical
  rw [LCountIsomCR_def]
  split_ifs with hval
  · rw [Fintype.card_congr (labeledReducedIsomCREquiv n σ hval), Fintype.card_prod,
      Fintype.card_coe, Nat.card_Icc, show n + 1 - 1 = n by omega, ← sCount_def, mul_comm]
  · rw [Fintype.card_eq_zero_iff]
    exact ⟨fun ⟨Γ, h⟩ ↦ hval ((hasIsomType_and_cr_iff σ Γ).mp h).1⟩

/-- Labeled count for size-`n` (`2 ≤ n`) non-CR graphs of isomorphism type `σ` with root
$a$-edge. -/
theorem LCountIsomNotCRHasA_eq (n : ℕ) (σ : IsomType) (hn : 2 ≤ n) :
    LCountIsomNotCRHasA n σ = if ValidIsomHasA n σ then
      (σ.l₃ + 1) * sCount ⟨n, (n - σ.l₂) / 2,
        (n + 2 - 3 * σ.l₂ - 4 * σ.l₃ - 6 * σ.r) / 2, σ.l₂, σ.l₃ + 1⟩
    else 0 := by
  classical
  rw [LCountIsomNotCRHasA_def]
  split_ifs with hval
  · rw [Fintype.card_congr (labeledReducedIsomHasAEquiv n σ hn hval), Fintype.card_sigma]
    simp only [Fintype.card_coe, LabeledCRGraph.card_bLoops, combTypeIsomHasA_cr_l₃,
      Finset.sum_const, Finset.card_univ, smul_eq_mul, ← sCount_def]
    rw [mul_comm]; rfl
  · rw [Fintype.card_eq_zero_iff]
    exact ⟨fun ⟨Γ, h⟩ ↦ hval ((hasIsomType_and_hasA_not_hasB_iff hn σ Γ).mp h).1⟩

/-- Labeled count for size-`n` (`2 ≤ n`) non-CR graphs of isomorphism type `σ` with root
$b$-edge (repaired Case-3 formula). -/
theorem LCountIsomNotCRHasB_eq (n : ℕ) (σ : IsomType) (hn : 2 ≤ n) :
    LCountIsomNotCRHasB n σ = if ValidIsomHasB n σ then
      (σ.l₂ + 1) * sCount ⟨n, (n - σ.l₂ - 1) / 2,
        (n + 3 - 3 * σ.l₂ - 4 * σ.l₃ - 6 * σ.r) / 2, σ.l₂ + 1, σ.l₃⟩
    else 0 := by
  classical
  rw [LCountIsomNotCRHasB_def]
  split_ifs with hval
  · rw [Fintype.card_congr (labeledReducedIsomHasBEquiv n σ hn hval), Fintype.card_sigma]
    simp only [Fintype.card_coe, LabeledCRGraph.card_aLoops, combTypeIsomHasB_cr_l₂,
      Finset.sum_const, Finset.card_univ, smul_eq_mul, ← sCount_def]
    rw [mul_comm]; rfl
  · rw [Fintype.card_eq_zero_iff]
    exact ⟨fun ⟨Γ, h⟩ ↦ hval ((hasIsomType_and_not_hasA_hasB_iff hn σ Γ).mp h).1⟩

/-- Total size-`n` (`2 ≤ n`) labeled count decomposes as the sum of the three regimes. -/
theorem LCountIsom_eq_sum (n : ℕ) (σ : IsomType) (hn : 2 ≤ n) :
    LCountIsom n σ =
      LCountIsomCR n σ + LCountIsomNotCRHasA n σ + LCountIsomNotCRHasB n σ := by
  classical
  rw [LCountIsom_def, LCountIsomCR_def, LCountIsomNotCRHasA_def, LCountIsomNotCRHasB_def,
    Fintype.card_congr (labeledReducedIsomDecompEquiv n σ hn), Fintype.card_sum,
    Fintype.card_sum, add_assoc]

private lemma combType_eq_of_fintype' {V : Type*} (Γ : PSLGraph V) (I₁ I₂ : Fintype V) :
    @PSLGraph.combType V I₁ Γ = @PSLGraph.combType V I₂ Γ := by rw [Subsingleton.elim I₁ I₂]

private lemma hasSize_of_isStallingsCombType {H : Subgroup PSL(2, ℤ)} {τ : CombType} {n : ℕ}
    (hτ : IsStallingsCombType H τ) (hn : τ.n = n) : HasSize H n := by
  rcases (isStallingsCombType_iff H τ).mp hτ with ⟨hfin, hcomb⟩
  have hfg : Group.FG H := (stallingsGraph_finite_iff_fg H).mp hfin
  let _instF : Fintype (StallingsVert H) := Fintype.ofFinite _
  exact ⟨hfg, by rw [subgroupCombType_eq H hfg, ← combType_eq_of_fintype' _ _ _instF, hcomb, hn]⟩

private lemma subgroupCombType_match {H : Subgroup PSL(2, ℤ)} {hfg : Group.FG H} {σ : IsomType}
    {r : ℕ} (hσ : HasIsomType H σ)
    (hiso : HasIsomType H ⟨(subgroupCombType H hfg).l₂, (subgroupCombType H hfg).l₃, r⟩) :
    (subgroupCombType H hfg).l₂ = σ.l₂ ∧ (subgroupCombType H hfg).l₃ = σ.l₃ ∧ r = σ.r := by
  have heq := HasIsomType.unique hσ hiso
  exact ⟨(congr_arg IsomType.l₂ heq).symm, (congr_arg IsomType.l₃ heq).symm,
    (congr_arg IsomType.r heq).symm⟩

private lemma subgroupCombType_a_count (H : Subgroup PSL(2, ℤ)) (hfg : Group.FG H)
    [Decidable ((stallingsGraph H).HasA (stallingsRoot H))] :
    2 * (subgroupCombType H hfg).k₂ + (subgroupCombType H hfg).l₂ +
      (if (stallingsGraph H).HasA (stallingsRoot H) then 0 else 1) =
        (subgroupCombType H hfg).n := by
  have hfin : Finite (StallingsVert H) := (stallingsGraph_finite_iff_fg H).mpr hfg
  let _instF : Fintype (StallingsVert H) := Fintype.ofFinite _
  have ha := PSLGraph.combType_a_count (stallingsGraph H) (stallingsRoot H)
    (stallingsGraph_isReduced H)
  rwa [← subgroupCombType_eq H hfg] at ha

private lemma cr_subgroup_combType {n : ℕ} {σ : IsomType} {H : Subgroup PSL(2, ℤ)}
    (hsz : HasSize H n) (hσ : HasIsomType H σ) (hcr : (stallingsGraph H).IsCyclicallyReduced) :
    ValidIsomCR n σ ∧ subgroupCombType H hsz.1 = combTypeIsomCR n σ := by
  classical
  rcases hsz with ⟨hfg, hn⟩
  rcases hasIsomType_of_isCyclicallyReduced H hfg hcr with ⟨r, hiso, hrank, _⟩
  rcases subgroupCombType_match hσ hiso with ⟨hl2, hl3, hr⟩
  have ha := subgroupCombType_a_count H hfg
  have hAB := ((PSLGraph.isCyclicallyReduced_iff _).mp hcr).2 (stallingsRoot H)
  simp only [hAB.1, ↓reduceIte, add_zero] at ha
  refine ⟨⟨by omega, ⟨(subgroupCombType H hfg).k₂, by omega⟩, by omega,
    ⟨(subgroupCombType H hfg).k₃, by omega⟩⟩, ?_⟩
  ext <;> simp only [combTypeIsomCR_n, combTypeIsomCR_k₂, combTypeIsomCR_k₃, combTypeIsomCR_l₂,
    combTypeIsomCR_l₃] <;> omega

private lemma hasA_subgroup_combType {n : ℕ} (hn : 2 ≤ n) {σ : IsomType} {H : Subgroup PSL(2, ℤ)}
    (hsz : HasSize H n) (hσ : HasIsomType H σ) (hncr : ¬ (stallingsGraph H).IsCyclicallyReduced)
    (hA : (stallingsGraph H).HasA (stallingsRoot H)) :
    ValidIsomHasA n σ ∧ subgroupCombType H hsz.1 = combTypeIsomHasA n σ := by
  classical
  rcases hsz with ⟨hfg, hsz⟩
  rcases hasIsomType_of_not_cr_hasA H hfg (hsz.symm ▸ hn) hncr hA with ⟨r, hiso, hrank, _⟩
  rcases subgroupCombType_match hσ hiso with ⟨hl2, hl3, hr⟩
  have ha := subgroupCombType_a_count H hfg
  simp only [hA, ↓reduceIte, add_zero] at ha
  refine ⟨⟨by omega, ⟨(subgroupCombType H hfg).k₂, by omega⟩, by omega,
    ⟨(subgroupCombType H hfg).k₃, by omega⟩⟩, ?_⟩
  ext <;> simp only [combTypeIsomHasA_n, combTypeIsomHasA_k₂, combTypeIsomHasA_k₃,
    combTypeIsomHasA_l₂, combTypeIsomHasA_l₃] <;> omega

private lemma hasB_subgroup_combType {n : ℕ} (hn : 2 ≤ n) {σ : IsomType} {H : Subgroup PSL(2, ℤ)}
    (hsz : HasSize H n) (hσ : HasIsomType H σ) (hncr : ¬ (stallingsGraph H).IsCyclicallyReduced)
    (hB : (stallingsGraph H).HasB (stallingsRoot H)) :
    ValidIsomHasB n σ ∧ subgroupCombType H hsz.1 = combTypeIsomHasB n σ := by
  classical
  rcases hsz with ⟨hfg, hsz⟩
  rcases hasIsomType_of_not_cr_hasB H hfg (hsz.symm ▸ hn) hncr hB with ⟨r, hiso, hrank, _⟩
  rcases subgroupCombType_match hσ hiso with ⟨hl2, hl3, hr⟩
  have hfin : Finite (StallingsVert H) := (stallingsGraph_finite_iff_fg H).mpr hfg
  let _instF : Fintype (StallingsVert H) := Fintype.ofFinite _
  have hnA : ¬ (stallingsGraph H).HasA (stallingsRoot H) :=
    (PSLGraph.hasA_xor_hasB_of_not_cr (stallingsGraph H) (stallingsRoot H)
      (stallingsGraph_isReduced H) (by rw [← subgroupCombType_eq H hfg, hsz]; exact hn)
      hncr).elim (fun h ↦ absurd hB h.2) And.left
  have ha := subgroupCombType_a_count H hfg
  simp only [hnA, ↓reduceIte] at ha
  refine ⟨⟨by omega, ⟨(subgroupCombType H hfg).k₂, by omega⟩, by omega,
    ⟨(subgroupCombType H hfg).k₃, by omega⟩⟩, ?_⟩
  ext <;> simp only [combTypeIsomHasB_n, combTypeIsomHasB_k₂, combTypeIsomHasB_k₃,
    combTypeIsomHasB_l₂, combTypeIsomHasB_l₃] <;> omega

private lemma subgroup_cr_iff_combType {n : ℕ} (σ : IsomType) (hval : ValidIsomCR n σ)
    (H : Subgroup PSL(2, ℤ)) :
    (HasSize H n ∧ HasIsomType H σ ∧ (stallingsGraph H).IsCyclicallyReduced) ↔
      (IsStallingsCombType H (combTypeIsomCR n σ) ∧ (stallingsGraph H).IsCyclicallyReduced) := by
  classical
  constructor
  · rintro ⟨hsz, hσ, hcr⟩
    have hfin : Finite (StallingsVert H) := (stallingsGraph_finite_iff_fg H).mpr hsz.1
    let _instF : Fintype (StallingsVert H) := Fintype.ofFinite _
    exact ⟨(isStallingsCombType_iff H _).mpr
      ⟨hfin, by rw [← subgroupCombType_eq H hsz.1, (cr_subgroup_combType hsz hσ hcr).2]⟩, hcr⟩
  · rintro ⟨hτ, hcr⟩
    refine ⟨hasSize_of_isStallingsCombType hτ rfl, ?_, hcr⟩
    rcases (isStallingsCombType_iff H _).mp hτ with ⟨hfin, hcomb⟩
    have hfg : Group.FG H := (stallingsGraph_finite_iff_fg H).mp hfin
    let _instF : Fintype (StallingsVert H) := Fintype.ofFinite _
    have hst : subgroupCombType H hfg = combTypeIsomCR n σ := by
      rw [subgroupCombType_eq H hfg, ← combType_eq_of_fintype' _ _ _instF, hcomb]
    rcases hasIsomType_of_isCyclicallyReduced H hfg hcr with ⟨r, hiso, hrank, _⟩
    rw [hst] at hiso hrank; rcases hval with ⟨_, _, _, hdvd⟩
    simp only [combTypeIsomCR_n, combTypeIsomCR_k₃, combTypeIsomCR_l₂, combTypeIsomCR_l₃] at hrank
    have h2k : 2 * ((n + 6 - 3 * σ.l₂ - 4 * σ.l₃ - 6 * σ.r) / 2) =
        n + 6 - 3 * σ.l₂ - 4 * σ.l₃ - 6 * σ.r := Nat.mul_div_cancel' hdvd
    have hr : r = σ.r := by omega
    simpa [hr] using hiso

private lemma subgroup_hasA_iff_combType {n : ℕ} (hn : 2 ≤ n) (σ : IsomType)
    (hval : ValidIsomHasA n σ) (H : Subgroup PSL(2, ℤ)) :
    (HasSize H n ∧ HasIsomType H σ ∧ ¬ (stallingsGraph H).IsCyclicallyReduced ∧
        (stallingsGraph H).HasA (stallingsRoot H)) ↔
      (IsStallingsCombType H (combTypeIsomHasA n σ) ∧
        ¬ (stallingsGraph H).IsCyclicallyReduced ∧ (stallingsGraph H).HasA (stallingsRoot H)) := by
  classical
  constructor
  · rintro ⟨hsz, hσ, hncr, hA⟩
    have hfin : Finite (StallingsVert H) := (stallingsGraph_finite_iff_fg H).mpr hsz.1
    let _instF : Fintype (StallingsVert H) := Fintype.ofFinite _
    exact ⟨(isStallingsCombType_iff H _).mpr
      ⟨hfin, by rw [← subgroupCombType_eq H hsz.1, (hasA_subgroup_combType hn hsz hσ hncr hA).2]⟩,
      hncr, hA⟩
  · rintro ⟨hτ, hncr, hA⟩
    refine ⟨hasSize_of_isStallingsCombType hτ rfl, ?_, hncr, hA⟩
    rcases (isStallingsCombType_iff H _).mp hτ with ⟨hfin, hcomb⟩
    have hfg : Group.FG H := (stallingsGraph_finite_iff_fg H).mp hfin
    let _instF : Fintype (StallingsVert H) := Fintype.ofFinite _
    have hst : subgroupCombType H hfg = combTypeIsomHasA n σ := by
      rw [subgroupCombType_eq H hfg, ← combType_eq_of_fintype' _ _ _instF, hcomb]
    rcases hasIsomType_of_not_cr_hasA H hfg (by rw [hst]; exact hn) hncr hA with
      ⟨r, hiso, hrank, _⟩
    rw [hst] at hiso hrank; rcases hval with ⟨_, _, _, hdvd⟩
    simp only [combTypeIsomHasA_n, combTypeIsomHasA_k₃, combTypeIsomHasA_l₂,
      combTypeIsomHasA_l₃] at hrank
    have h2k : 2 * ((n + 2 - 3 * σ.l₂ - 4 * σ.l₃ - 6 * σ.r) / 2) =
        n + 2 - 3 * σ.l₂ - 4 * σ.l₃ - 6 * σ.r := Nat.mul_div_cancel' hdvd
    have hr : r = σ.r := by omega
    simpa [hr] using hiso

private lemma subgroup_hasB_iff_combType {n : ℕ} (hn : 2 ≤ n) (σ : IsomType)
    (hval : ValidIsomHasB n σ) (H : Subgroup PSL(2, ℤ)) :
    (HasSize H n ∧ HasIsomType H σ ∧ ¬ (stallingsGraph H).IsCyclicallyReduced ∧
        (stallingsGraph H).HasB (stallingsRoot H)) ↔
      (IsStallingsCombType H (combTypeIsomHasB n σ) ∧
        ¬ (stallingsGraph H).IsCyclicallyReduced ∧ (stallingsGraph H).HasB (stallingsRoot H)) := by
  classical
  constructor
  · rintro ⟨hsz, hσ, hncr, hB⟩
    have hfin : Finite (StallingsVert H) := (stallingsGraph_finite_iff_fg H).mpr hsz.1
    let _instF : Fintype (StallingsVert H) := Fintype.ofFinite _
    exact ⟨(isStallingsCombType_iff H _).mpr
      ⟨hfin, by rw [← subgroupCombType_eq H hsz.1, (hasB_subgroup_combType hn hsz hσ hncr hB).2]⟩,
      hncr, hB⟩
  · rintro ⟨hτ, hncr, hB⟩
    refine ⟨hasSize_of_isStallingsCombType hτ rfl, ?_, hncr, hB⟩
    rcases (isStallingsCombType_iff H _).mp hτ with ⟨hfin, hcomb⟩
    have hfg : Group.FG H := (stallingsGraph_finite_iff_fg H).mp hfin
    let _instF : Fintype (StallingsVert H) := Fintype.ofFinite _
    have hst : subgroupCombType H hfg = combTypeIsomHasB n σ := by
      rw [subgroupCombType_eq H hfg, ← combType_eq_of_fintype' _ _ _instF, hcomb]
    rcases hasIsomType_of_not_cr_hasB H hfg (by rw [hst]; exact hn) hncr hB with
      ⟨r, hiso, hrank, _⟩
    rw [hst] at hiso hrank; rcases hval with ⟨_, _, _, hdvd⟩
    simp only [combTypeIsomHasB_n, combTypeIsomHasB_k₃, combTypeIsomHasB_l₂,
      combTypeIsomHasB_l₃] at hrank
    have h2k : 2 * ((n + 3 - 3 * σ.l₂ - 4 * σ.l₃ - 6 * σ.r) / 2) =
        n + 3 - 3 * σ.l₂ - 4 * σ.l₃ - 6 * σ.r := Nat.mul_div_cancel' hdvd
    have hr : r = σ.r := by omega
    simpa [hr] using hiso

/-- Labeling identity for the `PSL`-cyclically reduced isomorphism-type count. -/
theorem LCountIsomCR_eq_factorial_mul_HCountIsomCR (n : ℕ) (σ : IsomType) :
    LCountIsomCR n σ = n.factorial * HCountIsomCR n σ := by
  classical
  by_cases hval : ValidIsomCR n σ
  · rw [LCountIsomCR_def, HCountIsomCR_def, ← Nat.card_eq_fintype_card]
    have hL : Nat.card { Γ : LabeledReducedGraph n //
        HasIsomType (subgroupOfLabeled Γ) σ ∧ Γ.IsCyclicallyReduced } =
        Nat.card { Γ : LabeledReducedGraph n //
          Γ.combType = combTypeIsomCR n σ ∧
            (stallingsGraph (acceptedSubgroup Γ.toPSLGraph ⟨Γ.root, Γ.root_mem⟩
              Γ.toPSLGraph_isReduced)).IsCyclicallyReduced } := by
      refine Nat.card_congr (Equiv.subtypeEquivRight fun Γ ↦ ?_)
      have hacc : acceptedSubgroup Γ.toPSLGraph ⟨Γ.root, Γ.root_mem⟩ Γ.toPSLGraph_isReduced =
          subgroupOfLabeled Γ := (subgroupOfLabeled_def Γ).symm
      rw [hacc, hasIsomType_and_cr_iff, subgroupOfLabeled_isCR_iff Γ,
        LabeledReducedGraph.isCyclicallyReduced_iff]
      exact ⟨fun ⟨_, hct, hA, hB⟩ ↦ ⟨hct, ⟨hA, hB⟩⟩, fun ⟨hct, hA, hB⟩ ↦ ⟨hval, hct, hA, hB⟩⟩
    have hH : Nat.card { H : Subgroup PSL(2, ℤ) //
        HasSize H n ∧ HasIsomType H σ ∧ (stallingsGraph H).IsCyclicallyReduced } =
        Nat.card { H : Subgroup PSL(2, ℤ) //
          IsStallingsCombType H (combTypeIsomCR n σ) ∧
            (stallingsGraph H).IsCyclicallyReduced } :=
      Nat.card_congr (Equiv.subtypeEquivRight (subgroup_cr_iff_combType σ hval))
    rw [hL, hH]
    exact card_labeledReduced_pred_eq_factorial_mul (combTypeIsomCR n σ)
      (fun H ↦ (stallingsGraph H).IsCyclicallyReduced)
  · have hL0 : LCountIsomCR n σ = 0 := by
      rw [LCountIsomCR_eq, ite_eq_right_iff.mpr (absurd · hval)]
    have hE : IsEmpty { H : Subgroup PSL(2, ℤ) //
        HasSize H n ∧ HasIsomType H σ ∧ (stallingsGraph H).IsCyclicallyReduced } :=
      ⟨fun ⟨_, hsz, hσ, hcr⟩ ↦ hval (cr_subgroup_combType hsz hσ hcr).1⟩
    rw [hL0, HCountIsomCR_def, Nat.card_of_isEmpty, mul_zero]

/-- Labeling identity for the non-CR root-$a$-edge isomorphism-type count (`2 ≤ n`). -/
theorem LCountIsomNotCRHasA_eq_factorial_mul_HCountIsomNotCRHasA (n : ℕ) (σ : IsomType)
    (hn : 2 ≤ n) :
    LCountIsomNotCRHasA n σ = n.factorial * HCountIsomNotCRHasA n σ := by
  classical
  by_cases hval : ValidIsomHasA n σ
  · rw [LCountIsomNotCRHasA_def, HCountIsomNotCRHasA_def, ← Nat.card_eq_fintype_card]
    have hL : Nat.card { Γ : LabeledReducedGraph n //
        HasIsomType (subgroupOfLabeled Γ) σ ∧ Γ.rootHasA ∧ ¬ Γ.rootHasB } =
        Nat.card { Γ : LabeledReducedGraph n //
          Γ.combType = combTypeIsomHasA n σ ∧
            ¬ (stallingsGraph (acceptedSubgroup Γ.toPSLGraph ⟨Γ.root, Γ.root_mem⟩
              Γ.toPSLGraph_isReduced)).IsCyclicallyReduced ∧
            (stallingsGraph (acceptedSubgroup Γ.toPSLGraph ⟨Γ.root, Γ.root_mem⟩
              Γ.toPSLGraph_isReduced)).HasA (stallingsRoot (acceptedSubgroup Γ.toPSLGraph
              ⟨Γ.root, Γ.root_mem⟩ Γ.toPSLGraph_isReduced)) } := by
      refine Nat.card_congr (Equiv.subtypeEquivRight fun Γ ↦ ?_)
      have hacc : acceptedSubgroup Γ.toPSLGraph ⟨Γ.root, Γ.root_mem⟩ Γ.toPSLGraph_isReduced =
          subgroupOfLabeled Γ := (subgroupOfLabeled_def Γ).symm
      rw [hacc, hasIsomType_and_hasA_not_hasB_iff hn, subgroupOfLabeled_isCR_iff Γ,
        subgroupOfLabeled_hasA_iff Γ, LabeledReducedGraph.isCyclicallyReduced_iff]
      exact ⟨fun ⟨_, hct, ha, hnb⟩ ↦ ⟨hct, fun h ↦ hnb h.2, ha⟩,
        fun ⟨hct, hncr, ha⟩ ↦ ⟨hval, hct, ha, fun hb ↦ hncr ⟨ha, hb⟩⟩⟩
    have hH : Nat.card { H : Subgroup PSL(2, ℤ) //
        HasSize H n ∧ HasIsomType H σ ∧ ¬ (stallingsGraph H).IsCyclicallyReduced ∧
          (stallingsGraph H).HasA (stallingsRoot H) } =
        Nat.card { H : Subgroup PSL(2, ℤ) //
          IsStallingsCombType H (combTypeIsomHasA n σ) ∧
            ¬ (stallingsGraph H).IsCyclicallyReduced ∧
            (stallingsGraph H).HasA (stallingsRoot H) } :=
      Nat.card_congr (Equiv.subtypeEquivRight (subgroup_hasA_iff_combType hn σ hval))
    rw [hL, hH]
    exact card_labeledReduced_pred_eq_factorial_mul (combTypeIsomHasA n σ)
      (fun H ↦ ¬ (stallingsGraph H).IsCyclicallyReduced ∧ (stallingsGraph H).HasA (stallingsRoot H))
  · have hL0 : LCountIsomNotCRHasA n σ = 0 := by
      rw [LCountIsomNotCRHasA_eq n σ hn, ite_eq_right_iff.mpr (absurd · hval)]
    have hE : IsEmpty { H : Subgroup PSL(2, ℤ) //
        HasSize H n ∧ HasIsomType H σ ∧ ¬ (stallingsGraph H).IsCyclicallyReduced ∧
          (stallingsGraph H).HasA (stallingsRoot H) } :=
      ⟨fun ⟨_, hsz, hσ, hncr, hA⟩ ↦ hval (hasA_subgroup_combType hn hsz hσ hncr hA).1⟩
    rw [hL0, HCountIsomNotCRHasA_def, Nat.card_of_isEmpty, mul_zero]

/-- Labeling identity for the non-CR root-$b$-edge isomorphism-type count (`2 ≤ n`). -/
theorem LCountIsomNotCRHasB_eq_factorial_mul_HCountIsomNotCRHasB (n : ℕ) (σ : IsomType)
    (hn : 2 ≤ n) :
    LCountIsomNotCRHasB n σ = n.factorial * HCountIsomNotCRHasB n σ := by
  classical
  by_cases hval : ValidIsomHasB n σ
  · rw [LCountIsomNotCRHasB_def, HCountIsomNotCRHasB_def, ← Nat.card_eq_fintype_card]
    have hL : Nat.card { Γ : LabeledReducedGraph n //
        HasIsomType (subgroupOfLabeled Γ) σ ∧ ¬ Γ.rootHasA ∧ Γ.rootHasB } =
        Nat.card { Γ : LabeledReducedGraph n //
          Γ.combType = combTypeIsomHasB n σ ∧
            ¬ (stallingsGraph (acceptedSubgroup Γ.toPSLGraph ⟨Γ.root, Γ.root_mem⟩
              Γ.toPSLGraph_isReduced)).IsCyclicallyReduced ∧
            (stallingsGraph (acceptedSubgroup Γ.toPSLGraph ⟨Γ.root, Γ.root_mem⟩
              Γ.toPSLGraph_isReduced)).HasB (stallingsRoot (acceptedSubgroup Γ.toPSLGraph
              ⟨Γ.root, Γ.root_mem⟩ Γ.toPSLGraph_isReduced)) } := by
      refine Nat.card_congr (Equiv.subtypeEquivRight fun Γ ↦ ?_)
      have hacc : acceptedSubgroup Γ.toPSLGraph ⟨Γ.root, Γ.root_mem⟩ Γ.toPSLGraph_isReduced =
          subgroupOfLabeled Γ := (subgroupOfLabeled_def Γ).symm
      rw [hacc, hasIsomType_and_not_hasA_hasB_iff hn, subgroupOfLabeled_isCR_iff Γ,
        subgroupOfLabeled_hasB_iff Γ, LabeledReducedGraph.isCyclicallyReduced_iff]
      exact ⟨fun ⟨_, hct, hna, hb⟩ ↦ ⟨hct, fun h ↦ hna h.1, hb⟩,
        fun ⟨hct, hncr, hb⟩ ↦ ⟨hval, hct, fun ha ↦ hncr ⟨ha, hb⟩, hb⟩⟩
    have hH : Nat.card { H : Subgroup PSL(2, ℤ) //
        HasSize H n ∧ HasIsomType H σ ∧ ¬ (stallingsGraph H).IsCyclicallyReduced ∧
          (stallingsGraph H).HasB (stallingsRoot H) } =
        Nat.card { H : Subgroup PSL(2, ℤ) //
          IsStallingsCombType H (combTypeIsomHasB n σ) ∧
            ¬ (stallingsGraph H).IsCyclicallyReduced ∧
            (stallingsGraph H).HasB (stallingsRoot H) } :=
      Nat.card_congr (Equiv.subtypeEquivRight (subgroup_hasB_iff_combType hn σ hval))
    rw [hL, hH]
    exact card_labeledReduced_pred_eq_factorial_mul (combTypeIsomHasB n σ)
      (fun H ↦ ¬ (stallingsGraph H).IsCyclicallyReduced ∧ (stallingsGraph H).HasB (stallingsRoot H))
  · have hL0 : LCountIsomNotCRHasB n σ = 0 := by
      rw [LCountIsomNotCRHasB_eq n σ hn, ite_eq_right_iff.mpr (absurd · hval)]
    have hE : IsEmpty { H : Subgroup PSL(2, ℤ) //
        HasSize H n ∧ HasIsomType H σ ∧ ¬ (stallingsGraph H).IsCyclicallyReduced ∧
          (stallingsGraph H).HasB (stallingsRoot H) } :=
      ⟨fun ⟨_, hsz, hσ, hncr, hB⟩ ↦ hval (hasB_subgroup_combType hn hsz hσ hncr hB).1⟩
    rw [hL0, HCountIsomNotCRHasB_def, Nat.card_of_isEmpty, mul_zero]

private lemma finite_hasSize (n : ℕ) : Finite { H : Subgroup PSL(2, ℤ) // HasSize H n } := by
  classical
  have href : ∀ H : { H : Subgroup PSL(2, ℤ) // HasSize H n },
      Nonempty (StallingsVert H.1 ≃ Fin n) := fun ⟨H, hfg, hsz⟩ ↦ by
    have : Finite (StallingsVert H) := (stallingsGraph_finite_iff_fg H).mpr hfg
    let _instF : Fintype (StallingsVert H) := Fintype.ofFinite _
    exact ⟨Fintype.equivFinOfCardEq <| by
      rw [← PSLGraph.combType_n (stallingsGraph H), ← subgroupCombType_eq H hfg, hsz]⟩
  let ref (H : { H : Subgroup PSL(2, ℤ) // HasSize H n }) := (href H).some
  let toTuple (H : { H : Subgroup PSL(2, ℤ) // HasSize H n }) :
      Fin n × (Fin n → Option (Fin n)) × (Fin n → Option (Fin n)) :=
    (ref H (stallingsRoot H.1),
     fun i ↦ ((stallingsGraph H.1).aEdge ((ref H).symm i)).map (ref H),
     fun i ↦ ((stallingsGraph H.1).bEdge ((ref H).symm i)).map (ref H))
  refine Finite.of_injective toTuple fun H₁ H₂ h ↦ Subtype.ext <| by
    rw [eq_iff_stallingsGraph_rootedIso]
    let ψ := (ref H₁).trans (ref H₂).symm
    have hr : ψ (stallingsRoot H₁.1) = stallingsRoot H₂.1 := by
      have hf := congr_arg Prod.fst h; dsimp only [toTuple] at hf
      dsimp only [ψ, Equiv.trans_apply]; rw [hf, Equiv.symm_apply_apply]
    have ha : ∀ v, (stallingsGraph H₂.1).aEdge (ψ v) =
        ((stallingsGraph H₁.1).aEdge v).map ψ := fun v ↦ by
      have h1 := congr_fun (congr_arg (fun t ↦ t.2.1) h) (ref H₁ v)
      dsimp only [toTuple] at h1; rw [Equiv.symm_apply_apply] at h1
      have h2 := congr_arg (Option.map (ref H₂).symm) h1; rw [Option.map_map, Option.map_map] at h2
      simpa [ψ, Function.comp_def] using h2.symm
    have hb : ∀ v, (stallingsGraph H₂.1).bEdge (ψ v) =
        ((stallingsGraph H₁.1).bEdge v).map ψ := fun v ↦ by
      have h1 := congr_fun (congr_arg (fun t ↦ t.2.2) h) (ref H₁ v)
      dsimp only [toTuple] at h1; rw [Equiv.symm_apply_apply] at h1
      have h2 := congr_arg (Option.map (ref H₂).symm) h1; rw [Option.map_map, Option.map_map] at h2
      simpa [ψ, Function.comp_def] using h2.symm
    exact ⟨⟨⟨ψ, ha, hb⟩, hr⟩⟩

private lemma finite_hasSize_and {n : ℕ} (P : Subgroup PSL(2, ℤ) → Prop) :
    Finite { H : Subgroup PSL(2, ℤ) // HasSize H n ∧ P H } :=
  have := finite_hasSize n
  Finite.of_injective (fun H ↦ (⟨H.1, H.2.1⟩ : { H : Subgroup PSL(2, ℤ) // HasSize H n }))
    fun _ _ h ↦ Subtype.ext (congr_arg (Subtype.val : { H : Subgroup PSL(2, ℤ) // HasSize H n } →
      _) h)

/-- Total size-`n` (`2 ≤ n`) subgroup count decomposes as the sum of the three regimes. -/
theorem HCountIsom_eq_sum (n : ℕ) (σ : IsomType) (hn : 2 ≤ n) :
    HCountIsom n σ =
      HCountIsomCR n σ + HCountIsomNotCRHasA n σ + HCountIsomNotCRHasB n σ := by
  classical
  have hxor : ∀ H : Subgroup PSL(2, ℤ), HasSize H n →
      ¬ (stallingsGraph H).IsCyclicallyReduced →
      ((stallingsGraph H).HasA (stallingsRoot H) ∧
          ¬ (stallingsGraph H).HasB (stallingsRoot H)) ∨
        (¬ (stallingsGraph H).HasA (stallingsRoot H) ∧
          (stallingsGraph H).HasB (stallingsRoot H)) := by
    intro H ⟨hfg, hsz⟩ hncr
    have : Finite (StallingsVert H) := (stallingsGraph_finite_iff_fg H).mpr hfg
    let _instF : Fintype (StallingsVert H) := Fintype.ofFinite _
    exact PSLGraph.hasA_xor_hasB_of_not_cr (stallingsGraph H) (stallingsRoot H)
      (stallingsGraph_isReduced H) (by rw [← subgroupCombType_eq H hfg, hsz]; exact hn) hncr
  let e : { H : Subgroup PSL(2, ℤ) // HasSize H n ∧ HasIsomType H σ } ≃
      { H : Subgroup PSL(2, ℤ) //
        HasSize H n ∧ HasIsomType H σ ∧ (stallingsGraph H).IsCyclicallyReduced } ⊕
      { H : Subgroup PSL(2, ℤ) //
        HasSize H n ∧ HasIsomType H σ ∧ ¬ (stallingsGraph H).IsCyclicallyReduced ∧
          (stallingsGraph H).HasA (stallingsRoot H) } ⊕
      { H : Subgroup PSL(2, ℤ) //
        HasSize H n ∧ HasIsomType H σ ∧ ¬ (stallingsGraph H).IsCyclicallyReduced ∧
          (stallingsGraph H).HasB (stallingsRoot H) } :=
    { toFun := fun H ↦
        if hcr : (stallingsGraph H.1).IsCyclicallyReduced then .inl ⟨H.1, H.2.1, H.2.2, hcr⟩
        else if hA : (stallingsGraph H.1).HasA (stallingsRoot H.1) then
          .inr (.inl ⟨H.1, H.2.1, H.2.2, hcr, hA⟩)
        else .inr (.inr ⟨H.1, H.2.1, H.2.2, hcr,
          ((hxor H.1 H.2.1 hcr).resolve_left fun h ↦ hA h.1).2⟩)
      invFun
        | .inl H => ⟨H.1, H.2.1, H.2.2.1⟩
        | .inr (.inl H) => ⟨H.1, H.2.1, H.2.2.1⟩
        | .inr (.inr H) => ⟨H.1, H.2.1, H.2.2.1⟩
      left_inv := fun H ↦ by dsimp only; split_ifs <;> rfl
      right_inv
        | .inl H => by simp only [H.2.2.2, ↓reduceDIte]
        | .inr (.inl H) => by simp only [H.2.2.2.1, H.2.2.2.2, ↓reduceDIte]
        | .inr (.inr H) => by
          have hnA : ¬ (stallingsGraph H.1).HasA (stallingsRoot H.1) :=
            ((hxor H.1 H.2.1 H.2.2.2.1).elim (fun h ↦ absurd H.2.2.2.2 h.2) And.left)
          simp only [H.2.2.2.1, hnA, ↓reduceDIte] }
  have _ : Finite { H : Subgroup PSL(2, ℤ) //
      HasSize H n ∧ HasIsomType H σ ∧ (stallingsGraph H).IsCyclicallyReduced } :=
    finite_hasSize_and _
  have _ : Finite { H : Subgroup PSL(2, ℤ) //
      HasSize H n ∧ HasIsomType H σ ∧ ¬ (stallingsGraph H).IsCyclicallyReduced ∧
        (stallingsGraph H).HasA (stallingsRoot H) } := finite_hasSize_and _
  have _ : Finite { H : Subgroup PSL(2, ℤ) //
      HasSize H n ∧ HasIsomType H σ ∧ ¬ (stallingsGraph H).IsCyclicallyReduced ∧
        (stallingsGraph H).HasB (stallingsRoot H) } := finite_hasSize_and _
  rw [HCountIsom_def, HCountIsomCR_def, HCountIsomNotCRHasA_def, HCountIsomNotCRHasB_def,
    Nat.card_congr e, Nat.card_sum, Nat.card_sum, add_assoc]

/-- Labeling identity for the total size-`n` (`2 ≤ n`) isomorphism-type count. -/
theorem LCountIsom_eq_factorial_mul_HCountIsom (n : ℕ) (σ : IsomType) (hn : 2 ≤ n) :
    LCountIsom n σ = n.factorial * HCountIsom n σ := by
  rw [LCountIsom_eq_sum n σ hn, HCountIsom_eq_sum n σ hn,
    LCountIsomCR_eq_factorial_mul_HCountIsomCR,
    LCountIsomNotCRHasA_eq_factorial_mul_HCountIsomNotCRHasA n σ hn,
    LCountIsomNotCRHasB_eq_factorial_mul_HCountIsomNotCRHasB n σ hn]; ring

/-- **Proposition 4.3** (labeled total formula, `2 ≤ n`). -/
theorem LCountIsom_eq (n : ℕ) (σ : IsomType) (hn : 2 ≤ n) :
    LCountIsom n σ =
      (if ValidIsomCR n σ then n * sCount (combTypeIsomCR n σ) else 0) +
      (if ValidIsomHasA n σ then (σ.l₃ + 1) * sCount ⟨n, (n - σ.l₂) / 2,
        (n + 2 - 3 * σ.l₂ - 4 * σ.l₃ - 6 * σ.r) / 2, σ.l₂, σ.l₃ + 1⟩ else 0) +
      (if ValidIsomHasB n σ then (σ.l₂ + 1) * sCount ⟨n, (n - σ.l₂ - 1) / 2,
        (n + 3 - 3 * σ.l₂ - 4 * σ.l₃ - 6 * σ.r) / 2, σ.l₂ + 1, σ.l₃⟩ else 0) := by
  rw [LCountIsom_eq_sum n σ hn, LCountIsomCR_eq, LCountIsomNotCRHasA_eq n σ hn,
    LCountIsomNotCRHasB_eq n σ hn]

private lemma rat_eq_ite_div {n a b : ℕ} {P : Prop} [Decidable P]
    (h : (if P then b else 0) = n.factorial * a) :
    (a : ℚ) = if P then (b : ℚ) / (n.factorial : ℚ) else 0 := by
  split_ifs with hP
  · rw [ite_eq_left_iff.mpr (fun hn ↦ absurd hP hn)] at h
    rw [eq_div_iff (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))]
    exact_mod_cast (mul_comm n.factorial a ▸ h.symm)
  · rw [ite_eq_right_iff.mpr (fun hn ↦ absurd hn hP)] at h
    have ha : a = 0 := by have hp := Nat.factorial_pos n; nlinarith
    simp [ha]

/-- **Proposition 4.3** (`PSL`-cyclically reduced subgroup count, `ℕ` form). -/
theorem HCountIsomCR_eq (n : ℕ) (σ : IsomType) :
    HCountIsomCR n σ =
      (if ValidIsomCR n σ then n * sCount (combTypeIsomCR n σ) else 0) / n.factorial := by
  rw [← LCountIsomCR_eq n σ, LCountIsomCR_eq_factorial_mul_HCountIsomCR,
    Nat.mul_div_cancel_left _ (Nat.factorial_pos n)]

/-- **Proposition 4.3** (`PSL`-cyclically reduced subgroup count, `ℚ` form). -/
theorem HCountIsomCR_eq_rat (n : ℕ) (σ : IsomType) :
    (HCountIsomCR n σ : ℚ) =
      if ValidIsomCR n σ then (n * sCount (combTypeIsomCR n σ) : ℚ) / (n.factorial : ℚ)
      else 0 := by
  have h := LCountIsomCR_eq_factorial_mul_HCountIsomCR n σ
  rw [LCountIsomCR_eq] at h
  exact_mod_cast rat_eq_ite_div h

/-- **Proposition 4.3** (non-CR root-$a$-edge subgroup count, `ℕ` form, `2 ≤ n`). -/
theorem HCountIsomNotCRHasA_eq (n : ℕ) (σ : IsomType) (hn : 2 ≤ n) :
    HCountIsomNotCRHasA n σ = (if ValidIsomHasA n σ then
      (σ.l₃ + 1) * sCount ⟨n, (n - σ.l₂) / 2,
        (n + 2 - 3 * σ.l₂ - 4 * σ.l₃ - 6 * σ.r) / 2, σ.l₂, σ.l₃ + 1⟩
      else 0) / n.factorial := by
  rw [← LCountIsomNotCRHasA_eq n σ hn,
    LCountIsomNotCRHasA_eq_factorial_mul_HCountIsomNotCRHasA n σ hn,
    Nat.mul_div_cancel_left _ (Nat.factorial_pos n)]

/-- **Proposition 4.3** (non-CR root-$a$-edge subgroup count, `ℚ` form, `2 ≤ n`). -/
theorem HCountIsomNotCRHasA_eq_rat (n : ℕ) (σ : IsomType) (hn : 2 ≤ n) :
    (HCountIsomNotCRHasA n σ : ℚ) =
      if ValidIsomHasA n σ then
        (((σ.l₃ + 1) * sCount ⟨n, (n - σ.l₂) / 2,
          (n + 2 - 3 * σ.l₂ - 4 * σ.l₃ - 6 * σ.r) / 2, σ.l₂, σ.l₃ + 1⟩ : ℕ) : ℚ) /
          (n.factorial : ℚ)
      else 0 := by
  have h := LCountIsomNotCRHasA_eq_factorial_mul_HCountIsomNotCRHasA n σ hn
  rw [LCountIsomNotCRHasA_eq n σ hn] at h
  exact rat_eq_ite_div h

/-- **Proposition 4.3** (repaired non-CR root-$b$-edge subgroup count, `ℕ` form, `2 ≤ n`). -/
theorem HCountIsomNotCRHasB_eq (n : ℕ) (σ : IsomType) (hn : 2 ≤ n) :
    HCountIsomNotCRHasB n σ = (if ValidIsomHasB n σ then
      (σ.l₂ + 1) * sCount ⟨n, (n - σ.l₂ - 1) / 2,
        (n + 3 - 3 * σ.l₂ - 4 * σ.l₃ - 6 * σ.r) / 2, σ.l₂ + 1, σ.l₃⟩
      else 0) / n.factorial := by
  rw [← LCountIsomNotCRHasB_eq n σ hn,
    LCountIsomNotCRHasB_eq_factorial_mul_HCountIsomNotCRHasB n σ hn,
    Nat.mul_div_cancel_left _ (Nat.factorial_pos n)]

/-- **Proposition 4.3** (repaired non-CR root-$b$-edge subgroup count, `ℚ` form, `2 ≤ n`). -/
theorem HCountIsomNotCRHasB_eq_rat (n : ℕ) (σ : IsomType) (hn : 2 ≤ n) :
    (HCountIsomNotCRHasB n σ : ℚ) =
      if ValidIsomHasB n σ then
        (((σ.l₂ + 1) * sCount ⟨n, (n - σ.l₂ - 1) / 2,
          (n + 3 - 3 * σ.l₂ - 4 * σ.l₃ - 6 * σ.r) / 2, σ.l₂ + 1, σ.l₃⟩ : ℕ) : ℚ) /
          (n.factorial : ℚ)
      else 0 := by
  have h := LCountIsomNotCRHasB_eq_factorial_mul_HCountIsomNotCRHasB n σ hn
  rw [LCountIsomNotCRHasB_eq n σ hn] at h
  exact rat_eq_ite_div h

/-- **Proposition 4.3** (total subgroup count by isomorphism type, `LCountIsom / n!`). -/
theorem HCountIsom_eq_div (n : ℕ) (σ : IsomType) (hn : 2 ≤ n) :
    HCountIsom n σ = LCountIsom n σ / n.factorial := by
  rw [LCountIsom_eq_factorial_mul_HCountIsom n σ hn,
    Nat.mul_div_cancel_left _ (Nat.factorial_pos n)]

/-- **Proposition 4.3** (total subgroup count by isomorphism type, `ℕ` form, `2 ≤ n`). -/
theorem HCountIsom_eq (n : ℕ) (σ : IsomType) (hn : 2 ≤ n) :
    HCountIsom n σ =
      ((if ValidIsomCR n σ then n * sCount (combTypeIsomCR n σ) else 0) +
      (if ValidIsomHasA n σ then (σ.l₃ + 1) * sCount ⟨n, (n - σ.l₂) / 2,
        (n + 2 - 3 * σ.l₂ - 4 * σ.l₃ - 6 * σ.r) / 2, σ.l₂, σ.l₃ + 1⟩ else 0) +
      (if ValidIsomHasB n σ then (σ.l₂ + 1) * sCount ⟨n, (n - σ.l₂ - 1) / 2,
        (n + 3 - 3 * σ.l₂ - 4 * σ.l₃ - 6 * σ.r) / 2, σ.l₂ + 1, σ.l₃⟩ else 0)) /
      n.factorial := by
  rw [HCountIsom_eq_div n σ hn, LCountIsom_eq n σ hn]

/-- **Proposition 4.3** (total subgroup count by isomorphism type, `ℚ` form, `2 ≤ n`). -/
theorem HCountIsom_eq_rat (n : ℕ) (σ : IsomType) (hn : 2 ≤ n) :
    (HCountIsom n σ : ℚ) = (LCountIsom n σ : ℚ) / (n.factorial : ℚ) := by
  rw [eq_div_iff (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)), ← Nat.cast_mul, mul_comm,
    ← LCountIsom_eq_factorial_mul_HCountIsom n σ hn]

/-! ### 5. Verified Counterexamples to the Un-repaired Proposition 4.3 Statements -/

/-- Counterexample showing that Proposition 4.3 omits the `1 / n!` factor when counting subgroups
(rather than labeled graphs): for `n = 2` and `σ = (0, 0, 1)`, `LCountIsomCR = 4` while
`HCountIsomCR = 2 ≠ 2 * sCount (2, 1, 1, 0, 0) = 4`. -/
theorem prop_counting_subgroups_by_isom_type_missing_factorial_counterexample :
    LCountIsomCR 2 ⟨0, 0, 1⟩ = 4 ∧
      HCountIsomCR 2 ⟨0, 0, 1⟩ = 2 ∧
      HCountIsomCR 2 ⟨0, 0, 1⟩ ≠ 2 * sCount ⟨2, 1, 1, 0, 0⟩ := by
  have hval : ValidIsomCR 2 ⟨0, 0, 1⟩ := by decide
  have hct : combTypeIsomCR 2 ⟨0, 0, 1⟩ = ⟨2, 1, 1, 0, 0⟩ := by
    rw [combTypeIsomCR_def]; simp
  have hL : LCountIsomCR 2 ⟨0, 0, 1⟩ = 4 := by
    rw [LCountIsomCR_eq, ite_eq_left_iff.mpr (fun h ↦ absurd hval h), hct, sCount_delta2]
  have hH : HCountIsomCR 2 ⟨0, 0, 1⟩ = 2 := by
    rw [HCountIsomCR_eq, ite_eq_left_iff.mpr (fun h ↦ absurd hval h), hct, sCount_delta2]; decide
  refine ⟨hL, hH, ?_⟩
  rw [hH, sCount_delta2]; decide

/-- Counterexample showing that Case 3 of Proposition 4.3 (`main.tex:1051`) has wrong `k₂` and
`k₃''` formulas: for `n = 2` and `σ = (1, 0, 0)`, both `n - l₂ = 1` and `n - 3l₂ - 4l₃ - 6r + 4 = 3`
are odd, whereas the repaired Case-3 formulas give `LCountIsomNotCRHasB 2 (1, 0, 0) = 4` and
`HCountIsomNotCRHasB 2 (1, 0, 0) = 2`. -/
theorem prop_counting_subgroups_by_isom_type_case3_counterexample :
    ¬ 2 ∣ (2 - 1) ∧
      ¬ 2 ∣ (2 + 4 - 3) ∧
      LCountIsomNotCRHasB 2 ⟨1, 0, 0⟩ = 4 ∧
      HCountIsomNotCRHasB 2 ⟨1, 0, 0⟩ = 2 := by
  have hval : ValidIsomHasB 2 ⟨1, 0, 0⟩ := by decide
  have hL : LCountIsomNotCRHasB 2 ⟨1, 0, 0⟩ = 4 := by
    rw [LCountIsomNotCRHasB_eq 2 ⟨1, 0, 0⟩ le_rfl, ite_eq_left_iff.mpr (fun h ↦ absurd hval h)]
    simp [sCount_delta3]
  have hH : HCountIsomNotCRHasB 2 ⟨1, 0, 0⟩ = 2 := by
    rw [HCountIsomNotCRHasB_eq 2 ⟨1, 0, 0⟩ le_rfl, ite_eq_left_iff.mpr (fun h ↦ absurd hval h)]
    simp [sCount_delta3]
  exact ⟨by decide, by decide, hL, hH⟩

end

end Papers.arxiv_2310_18923
