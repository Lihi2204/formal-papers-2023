module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Frédérique Bassino, Cyril Nicaud, Pascal
   Weil, "Random Generation of Subgroups of the Modular Group with a Fixed Isomorphism Type",
   arXiv:2310.18923, https://arxiv.org/abs/2310.18923v2, DOI: https://doi.org/10.37236/12559.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_18923.Stallings

import Mathlib.Data.Fintype.Perm

/-!
# Rigidity, Labeling Identity, and Small Examples of Stallings Graphs

Rigidity of `PSL(2, ℤ)`-reduced graphs, the labeling identity $L(\tau) = n!\, H(\tau)$
(Section 2.3), and the small-size classification and labeling counts (Examples 2.3 and 2.6)
of Bassino, Nicaud, and Weil (`arXiv:2310.18923`).
-/

namespace Papers.arxiv_2310_18923

public section

open scoped MatrixGroups

/-! ### 1. Rigidity of `PSL`-Reduced Graphs and Labeling Identity (Section 2.3) -/

/-- A `PSL`-reduced graph has at most one rooted isomorphism to any other rooted `PSLGraph`
(in particular, no nontrivial rooted automorphism; Section 2.3). -/
theorem PSLGraph.RootedIso.subsingleton {V₁ V₂ : Type*} {Γ₁ : PSLGraph V₁} {r₁ : V₁}
    {Γ₂ : PSLGraph V₂} {r₂ : V₂} (h₁ : Γ₁.IsReduced r₁) (_h₂ : Γ₂.IsReduced r₂) :
    Subsingleton (Γ₁.RootedIso r₁ Γ₂ r₂) := by
  refine ⟨fun φ ψ ↦ ?_⟩
  have hfun : ∀ v : V₁, φ.toEquiv v = ψ.toEquiv v := fun v ↦ by
    have hconn := ((PSLGraph.isConnected_iff Γ₁).mp ((PSLGraph.isReduced_iff Γ₁ r₁).mp h₁).1).2 r₁ v
    induction hconn with
    | refl => exact φ.map_root.trans ψ.map_root.symm
    | @tail x y _ hxy ih =>
      rw [PSLGraph.adj_def] at hxy; rcases hxy with ha | hb | hbi
      · have h1 := φ.map_aEdge x; have h2 := ψ.map_aEdge x
        rw [ha, Option.map_some] at h1 h2; rw [ih] at h1; exact Option.some.inj (h1.symm.trans h2)
      · have h1 := φ.map_bEdge x; have h2 := ψ.map_bEdge x
        rw [hb, Option.map_some] at h1 h2; rw [ih] at h1; exact Option.some.inj (h1.symm.trans h2)
      · have h1 := φ.map_bEdge y; have h2 := ψ.map_bEdge y
        rw [hbi, Option.map_some] at h1 h2; rw [ih] at h1; exact Γ₂.bEdge_inj h1 h2
  cases φ with | mk φi _ => cases ψ with | mk ψi _ =>
    congr 1; cases φi; cases ψi; congr 1; exact Equiv.ext hfun

/-- Underlying `PSLGraph` of a `LabeledReducedGraph n` on the vertex subtype `Finset.Icc 1 n`. -/
def LabeledReducedGraph.toPSLGraph {n : ℕ} (Γ : LabeledReducedGraph n) :
    PSLGraph (Finset.Icc 1 n) where
  aEdge v := (Γ.aEdge v.1).pmap (fun w hw ↦ ⟨w, hw⟩) (fun _ h ↦ (Γ.aEdge_mem h).2)
  bEdge v := (Γ.bEdge v.1).pmap (fun w hw ↦ ⟨w, hw⟩) (fun _ h ↦ (Γ.bEdge_mem h).2)
  aEdge_symm := fun h ↦ by
    simp only [Option.pmap_eq_some_iff] at h ⊢
    rcases h with ⟨w, _, hw, hvw⟩; subst hvw; exact ⟨_, _, Γ.aEdge_symm hw, rfl⟩
  bEdge_inj := fun h₁ h₂ ↦ by
    simp only [Option.pmap_eq_some_iff] at h₁ h₂
    rcases h₁ with ⟨w₁, _, hw₁, rfl⟩; rcases h₂ with ⟨w₂, _, hw₂, hv⟩
    have hw : w₁ = w₂ := Subtype.mk.inj hv; subst hw; exact Subtype.ext (Γ.bEdge_inj hw₁ hw₂)
  bEdge_tri := fun h₁ h₂ ↦ by
    simp only [Option.pmap_eq_some_iff] at h₁ h₂ ⊢
    rcases h₁ with ⟨_, _, hx, rfl⟩; rcases h₂ with ⟨_, _, hy, rfl⟩
    exact ⟨_, _, Γ.bEdge_tri hx hy, rfl⟩
theorem LabeledReducedGraph.toPSLGraph_aEdge {n : ℕ} (Γ : LabeledReducedGraph n)
    (v : Finset.Icc 1 n) : (Γ.toPSLGraph.aEdge v).map Subtype.val = Γ.aEdge v.1 := by
  dsimp only [toPSLGraph]; rw [Option.map_pmap]; simp
theorem LabeledReducedGraph.toPSLGraph_bEdge {n : ℕ} (Γ : LabeledReducedGraph n)
    (v : Finset.Icc 1 n) : (Γ.toPSLGraph.bEdge v).map Subtype.val = Γ.bEdge v.1 := by
  dsimp only [toPSLGraph]; rw [Option.map_pmap]; simp

theorem LabeledReducedGraph.toPSLGraph_isReduced {n : ℕ} (Γ : LabeledReducedGraph n) :
    Γ.toPSLGraph.IsReduced ⟨Γ.root, Γ.root_mem⟩ := by
  rw [PSLGraph.isReduced_iff, PSLGraph.isConnected_iff]
  refine ⟨⟨⟨⟨Γ.root, Γ.root_mem⟩⟩, fun ⟨u, hu⟩ ⟨v, hv⟩ ↦ ?_⟩, fun ⟨v, hv⟩ hne ↦ ?_⟩
  · have hmem : ∀ {x y : ℕ}, NatAdj Γ.aEdge Γ.bEdge x y →
        x ∈ Finset.Icc 1 n ∧ y ∈ Finset.Icc 1 n := fun hadj ↦ by
      rw [natAdj_iff] at hadj; rcases hadj with h | h | h
      · exact Γ.aEdge_mem h
      · exact Γ.bEdge_mem h
      · exact (Γ.bEdge_mem h).symm
    induction Γ.connected u hu v hv with
    | refl => exact .refl
    | @tail b c _ hbc ih =>
      have hb : b ∈ Finset.Icc 1 n := (hmem hbc).1
      refine Relation.ReflTransGen.tail (ih hb) ?_; rw [natAdj_iff] at hbc; rw [PSLGraph.adj_def]
      rcases hbc with h | h | h
      · exact Or.inl (by simp only [toPSLGraph, Option.pmap_eq_some_iff]; exact ⟨c, hv, h, rfl⟩)
      · exact Or.inr (Or.inl
          (by simp only [toPSLGraph, Option.pmap_eq_some_iff]; exact ⟨c, hv, h, rfl⟩))
      · exact Or.inr (Or.inr
          (by simp only [toPSLGraph, Option.pmap_eq_some_iff]; exact ⟨b, hb, h, rfl⟩))
  · have hnev : v ≠ Γ.root := fun h ↦ hne (Subtype.ext h)
    rw [PSLGraph.hasA_iff, PSLGraph.hasB_iff]; refine ⟨?_, ?_⟩
    · have ha := Γ.hasA v hv hnev; rwa [← Γ.toPSLGraph_aEdge ⟨v, hv⟩, Option.isSome_map] at ha
    · rcases Γ.hasB v hv hnev with hb | ⟨u, hu, hbu⟩
      · left; rwa [← Γ.toPSLGraph_bEdge ⟨v, hv⟩, Option.isSome_map] at hb
      · right; exact ⟨⟨u, hu⟩, by
          simp only [toPSLGraph, Option.pmap_eq_some_iff]; exact ⟨v, hv, hbu, rfl⟩⟩

theorem LabeledReducedGraph.toPSLGraph_combType {n : ℕ} (Γ : LabeledReducedGraph n) :
    Γ.toPSLGraph.combType = Γ.combType := by
  classical
  have hcard : ∀ (p : Finset.Icc 1 n → Prop) (q : ℕ → Prop)
      [DecidablePred p] [DecidablePred q], (∀ v : Finset.Icc 1 n, p v ↔ q v.1) →
      (Finset.univ.filter p).card = ((Finset.Icc 1 n).filter q).card := fun p q _ _ hpq ↦
    Finset.card_bij (fun v _ ↦ v.1)
      (fun v hv ↦ by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
                     exact ⟨v.2, (hpq v).mp hv⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun x hx ↦ by
        simp only [Finset.mem_filter] at hx
        exact ⟨⟨x, hx.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hpq _).mpr hx.2⟩, rfl⟩)
  have hmap_some : ∀ {f : Finset.Icc 1 n → Option (Finset.Icc 1 n)} {g : ℕ → Option ℕ},
      (∀ v, (f v).map Subtype.val = g v.1) → ∀ v w, f v = some w ↔ g v.1 = some w.1 := by
    intro f g hfg v w; rw [← hfg v, Option.map_eq_some_iff]
    exact ⟨fun h ↦ ⟨w, h, rfl⟩, fun ⟨z, hz, hzw⟩ ↦ by rwa [← Subtype.ext hzw]⟩
  ext
  · rw [PSLGraph.combType_n, LabeledReducedGraph.combType_n, Fintype.card_coe, Nat.card_Icc]; omega
  · rw [PSLGraph.combType_k₂, LabeledReducedGraph.combType_k₂]; congr 1
    refine hcard _ _ fun v ↦ ?_
    rw [← Γ.toPSLGraph_aEdge v, Option.isSome_map, Option.isSome_iff_exists]
    exact ⟨fun ⟨w, hne, hw⟩ ↦ ⟨⟨w, hw⟩, fun heq ↦ hne (Subtype.ext <| by
        rw [hw, Option.map_some, Option.some.injEq] at heq; exact heq)⟩,
      fun ⟨⟨w, hw⟩, hne⟩ ↦ ⟨w, fun heq ↦ hne (by rw [hw, heq]; rfl), hw⟩⟩
  · rw [PSLGraph.combType_k₃, LabeledReducedGraph.combType_k₃]
    refine hcard _ _ fun v ↦ ⟨fun ⟨w, hne, hw, hbw⟩ ↦
      ⟨w.1, fun h ↦ hne (Subtype.ext h), (hmap_some Γ.toPSLGraph_bEdge v w).mp hw,
        by rw [← Γ.toPSLGraph_bEdge w, hbw]; rfl⟩,
      fun ⟨z, hne, hz, hbz⟩ ↦ ⟨⟨z, (Γ.bEdge_mem hz).2⟩, fun h ↦ hne (congr_arg Subtype.val h),
        (hmap_some Γ.toPSLGraph_bEdge v ⟨z, (Γ.bEdge_mem hz).2⟩).mpr hz,
        Option.map_eq_none_iff.mp ((Γ.toPSLGraph_bEdge ⟨z, (Γ.bEdge_mem hz).2⟩).trans hbz)⟩⟩
  · rw [PSLGraph.combType_l₂, LabeledReducedGraph.combType_l₂]
    exact hcard _ _ fun v ↦ hmap_some Γ.toPSLGraph_aEdge v v
  · rw [PSLGraph.combType_l₃, LabeledReducedGraph.combType_l₃]
    exact hcard _ _ fun v ↦ hmap_some Γ.toPSLGraph_bEdge v v

/-- The finitely generated subgroup of `PSL(2, ℤ)` associated with a `LabeledReducedGraph n`. -/
noncomputable def subgroupOfLabeled {n : ℕ} (Γ : LabeledReducedGraph n) : Subgroup PSL(2, ℤ) :=
  acceptedSubgroup Γ.toPSLGraph ⟨Γ.root, Γ.root_mem⟩ Γ.toPSLGraph_isReduced
theorem subgroupOfLabeled_fg {n : ℕ} (Γ : LabeledReducedGraph n) :
    Group.FG (subgroupOfLabeled Γ) :=
  acceptedSubgroup_fg Γ.toPSLGraph ⟨Γ.root, Γ.root_mem⟩ Γ.toPSLGraph_isReduced
/-- Combinatorial type of a finitely generated subgroup $H \le \mathrm{PSL}_2(\mathbb{Z})$:
the combinatorial type of its finite Stallings graph. -/
noncomputable def subgroupCombType (H : Subgroup PSL(2, ℤ)) (hH : Group.FG H) : CombType :=
  have : Finite (StallingsVert H) := (stallingsGraph_finite_iff_fg H).mpr hH
  @PSLGraph.combType _ (Fintype.ofFinite (StallingsVert H)) (stallingsGraph H)
/-- A subgroup $H \le \mathrm{PSL}_2(\mathbb{Z})$ has combinatorial type $\tau$ iff $H$ is
finitely generated and its Stallings graph has combinatorial type $\tau$. -/
def HasCombType (H : Subgroup PSL(2, ℤ)) (τ : CombType) : Prop :=
  ∃ hH : Group.FG H, subgroupCombType H hH = τ
theorem hasCombType_iff (H : Subgroup PSL(2, ℤ)) (τ : CombType) :
    HasCombType H τ ↔ ∃ hH : Group.FG H, subgroupCombType H hH = τ := by rfl
/-- Number $H(\tau)$ of finitely generated subgroups of `PSL(2, ℤ)` of combinatorial type $\tau$. -/
noncomputable def HCount (τ : CombType) : ℕ :=
  Nat.card { H : Subgroup PSL(2, ℤ) // HasCombType H τ }
theorem HCount_def (τ : CombType) :
    HCount τ = Nat.card { H : Subgroup PSL(2, ℤ) // HasCombType H τ } := by rfl

private lemma combType_eq_of_fintype {V : Type*} (Γ : PSLGraph V) (I₁ I₂ : Fintype V) :
    @PSLGraph.combType V I₁ Γ = @PSLGraph.combType V I₂ Γ := by rw [Subsingleton.elim I₁ I₂]

/-- Unfolding lemma for `subgroupOfLabeled`. -/
theorem subgroupOfLabeled_def {n : ℕ} (Γ : LabeledReducedGraph n) :
    subgroupOfLabeled Γ =
      acceptedSubgroup Γ.toPSLGraph ⟨Γ.root, Γ.root_mem⟩ Γ.toPSLGraph_isReduced := by
  rfl

/-- `subgroupCombType H hH` equals `(stallingsGraph H).combType` for any `Fintype` instance on
`StallingsVert H`. -/
theorem subgroupCombType_eq (H : Subgroup PSL(2, ℤ)) (hH : Group.FG H)
    [Fintype (StallingsVert H)] :
    subgroupCombType H hH = (stallingsGraph H).combType := by
  rw [subgroupCombType]
  exact combType_eq_of_fintype _ _ _


private noncomputable def labeledOfEquiv {V : Type*} {Γ : PSLGraph V} {r : V} (hΓ : Γ.IsReduced r)
    {n : ℕ} (e : V ≃ Finset.Icc 1 n) : LabeledReducedGraph n := by
  classical
  let mkE (f : V → Option V) (u : ℕ) : Option ℕ :=
    if hu : u ∈ Finset.Icc 1 n then (f (e.symm ⟨u, hu⟩)).map (fun w ↦ (e w).1) else none
  have hmk : ∀ {f : V → Option V} {u v : ℕ}, mkE f u = some v ↔
      ∃ (hu : u ∈ Finset.Icc 1 n) (w : V), f (e.symm ⟨u, hu⟩) = some w ∧ (e w).1 = v := by
    intro f u v; dsimp only [mkE]; split_ifs with hu <;> simp [hu]
  exact
    { root := (e r).1, root_mem := (e r).2, aEdge := mkE Γ.aEdge, bEdge := mkE Γ.bEdge
      aEdge_mem := fun h ↦ by rcases hmk.mp h with ⟨hu, w, _, rfl⟩; exact ⟨hu, (e w).2⟩
      aEdge_symm := fun h ↦ by
        rcases hmk.mp h with ⟨hu, w, hw, rfl⟩
        exact hmk.mpr ⟨(e w).2, e.symm ⟨_, hu⟩, by simpa using Γ.aEdge_symm hw, by simp⟩
      bEdge_mem := fun h ↦ by rcases hmk.mp h with ⟨hu, w, _, rfl⟩; exact ⟨hu, (e w).2⟩
      bEdge_inj := fun h₁ h₂ ↦ by
        rcases hmk.mp h₁ with ⟨_, w₁, hw₁, rfl⟩; rcases hmk.mp h₂ with ⟨_, w₂, hw₂, h2⟩
        have hw : w₁ = w₂ := e.injective (Subtype.ext h2.symm); subst hw
        exact congr_arg Subtype.val (e.symm.injective (Γ.bEdge_inj hw₁ hw₂))
      bEdge_tri := fun h₁ h₂ ↦ by
        rcases hmk.mp h₁ with ⟨hu, y, hy, rfl⟩; rcases hmk.mp h₂ with ⟨_, z, hz, rfl⟩
        simp only [Subtype.coe_eta, Equiv.symm_apply_apply] at hz
        exact hmk.mpr ⟨(e z).2, e.symm ⟨_, hu⟩, by simpa using Γ.bEdge_tri hy hz, by simp⟩
      connected := fun u hu v hv ↦ by
        have hmap : ∀ {x y : V}, Relation.ReflTransGen Γ.Adj x y →
            Relation.ReflTransGen (NatAdj (mkE Γ.aEdge) (mkE Γ.bEdge)) (e x).1 (e y).1 := by
          intro x y hp; induction hp with
          | refl => exact .refl
          | @tail a b _ hab ih =>
            refine Relation.ReflTransGen.tail ih ?_; rw [PSLGraph.adj_def] at hab; rw [natAdj_iff]
            rcases hab with ha | hb | hbi
            · exact Or.inl (by dsimp only [mkE]; simp [(e a).2, ha])
            · exact Or.inr (Or.inl (by dsimp only [mkE]; simp [(e a).2, hb]))
            · exact Or.inr (Or.inr (by dsimp only [mkE]; simp [(e b).2, hbi]))
        simpa using hmap (((PSLGraph.isConnected_iff Γ).mp
          ((PSLGraph.isReduced_iff Γ r).mp hΓ).1).2 (e.symm ⟨u, hu⟩) (e.symm ⟨v, hv⟩))
      hasA := fun v hv hne ↦ by
        have hne' : e.symm ⟨v, hv⟩ ≠ r := fun h ↦ hne (by simpa using congr_arg (fun x ↦ (e x).1) h)
        have ha := (PSLGraph.hasA_iff Γ _).mp (((PSLGraph.isReduced_iff Γ r).mp hΓ).2 _ hne').1
        dsimp only [mkE]; simp [hv, ha]
      hasB := fun v hv hne ↦ by
        have hne' : e.symm ⟨v, hv⟩ ≠ r := fun h ↦ hne (by simpa using congr_arg (fun x ↦ (e x).1) h)
        rcases (PSLGraph.hasB_iff Γ _).mp (((PSLGraph.isReduced_iff Γ r).mp hΓ).2 _ hne').2 with
          hb | ⟨u, hbu⟩
        · exact Or.inl (by dsimp only [mkE]; simp [hv, hb])
        · exact Or.inr ⟨(e u).1, (e u).2, by dsimp only [mkE]; simp [(e u).2, hbu]⟩ }

private noncomputable def labeledOfEquiv_rootedIso {V : Type*} {Γ : PSLGraph V} {r : V}
    (hΓ : Γ.IsReduced r) {n : ℕ} (e : V ≃ Finset.Icc 1 n) :
    Γ.RootedIso r (labeledOfEquiv hΓ e).toPSLGraph
      ⟨(labeledOfEquiv hΓ e).root, (labeledOfEquiv hΓ e).root_mem⟩ :=
  let liftEq : ∀ {x y : Option (Finset.Icc 1 n)}, x.map Subtype.val = y.map Subtype.val → x = y
    | none, none, _ => rfl | none, some _, h => by simp at h
    | some _, none, h => by simp at h
    | some _, some _, h => congr_arg some (Subtype.ext (Option.some.inj h))
  ⟨⟨e, fun v ↦ liftEq <| by
      rw [(labeledOfEquiv hΓ e).toPSLGraph_aEdge, Option.map_map]
      dsimp only [labeledOfEquiv]; simp [(e v).2, Function.comp_def],
    fun v ↦ liftEq <| by
      rw [(labeledOfEquiv hΓ e).toPSLGraph_bEdge, Option.map_map]
      dsimp only [labeledOfEquiv]; simp [(e v).2, Function.comp_def]⟩, Subtype.ext rfl⟩

/-- Labeling identity (Section 2.3): $L(\tau) = n!\, H(\tau)$ for every combinatorial type
$\tau = (n, k_2, k_3, \ell_2, \ell_3)$. -/
theorem LCount_eq_factorial_mul_HCount (τ : CombType) :
    LCount τ = τ.n.factorial * HCount τ := by
  classical
  have hcomb_lab : ∀ Γ : LabeledReducedGraph τ.n,
      subgroupCombType (subgroupOfLabeled Γ) (subgroupOfLabeled_fg Γ) = Γ.combType := fun Γ ↦ by
    have : Finite (StallingsVert (subgroupOfLabeled Γ)) :=
      (stallingsGraph_finite_iff_fg _).mpr (subgroupOfLabeled_fg Γ)
    let _instF : Fintype (StallingsVert (subgroupOfLabeled Γ)) := Fintype.ofFinite _
    have φ : (stallingsGraph (subgroupOfLabeled Γ)).RootedIso
        (stallingsRoot (subgroupOfLabeled Γ)) Γ.toPSLGraph ⟨Γ.root, Γ.root_mem⟩ :=
      stallingsGraph_acceptedSubgroup Γ.toPSLGraph ⟨Γ.root, Γ.root_mem⟩ Γ.toPSLGraph_isReduced
    rw [subgroupCombType, combType_eq_of_fintype _ _ _instF, φ.toIso.combType_eq,
      Γ.toPSLGraph_combType]
  have href_ex : ∀ H : { H : Subgroup PSL(2, ℤ) // HasCombType H τ },
      Nonempty (StallingsVert H.1 ≃ Finset.Icc 1 τ.n) := by
    rintro ⟨H, hH, hτ⟩
    have : Finite (StallingsVert H) := (stallingsGraph_finite_iff_fg H).mpr hH
    let _instF : Fintype (StallingsVert H) := Fintype.ofFinite _
    exact ⟨Fintype.equivOfCardEq <| by
      have h1 : (subgroupCombType H hH).n = τ.n := congr_arg CombType.n hτ
      have h2 : (subgroupCombType H hH).n = Fintype.card (StallingsVert H) := by
        rw [subgroupCombType, combType_eq_of_fintype _ _ _instF, PSLGraph.combType_n]
      rw [← h2, h1, Fintype.card_coe, Nat.card_Icc]; omega⟩
  let ref (H : { H : Subgroup PSL(2, ℤ) // HasCombType H τ }) := (href_ex H).some
  let fwd : Equiv.Perm (Finset.Icc 1 τ.n) × { H : Subgroup PSL(2, ℤ) // HasCombType H τ } →
      { Γ : LabeledReducedGraph τ.n // Γ.combType = τ } := fun ⟨σ, H⟩ ↦
    let Γ := labeledOfEquiv (stallingsGraph_isReduced H.1) ((ref H).trans σ)
    ⟨Γ, by
      have : Finite (StallingsVert H.1) := (stallingsGraph_finite_iff_fg H.1).mpr H.2.1
      let _instF : Fintype (StallingsVert H.1) := Fintype.ofFinite _
      have φ := labeledOfEquiv_rootedIso (stallingsGraph_isReduced H.1) ((ref H).trans σ)
      rw [← Γ.toPSLGraph_combType, ← φ.toIso.combType_eq,
        ← combType_eq_of_fintype (stallingsGraph H.1) _ _instF]; exact H.2.2⟩
  let inv : { Γ : LabeledReducedGraph τ.n // Γ.combType = τ } →
      Equiv.Perm (Finset.Icc 1 τ.n) × { H : Subgroup PSL(2, ℤ) // HasCombType H τ } := fun Γ ↦
    let H : { H : Subgroup PSL(2, ℤ) // HasCombType H τ } :=
      ⟨subgroupOfLabeled Γ.1, subgroupOfLabeled_fg Γ.1, (hcomb_lab Γ.1).trans Γ.2⟩
    let ψ := stallingsGraph_acceptedSubgroup Γ.1.toPSLGraph ⟨Γ.1.root, Γ.1.root_mem⟩
      Γ.1.toPSLGraph_isReduced
    ((ref H).symm.trans ψ.toEquiv, H)
  have huniq : ∀ {H₁ H₂ : { H : Subgroup PSL(2, ℤ) // HasCombType H τ }} (hEq : H₁ = H₂)
      {Γ : PSLGraph (Finset.Icc 1 τ.n)} {r : Finset.Icc 1 τ.n} (hΓ : Γ.IsReduced r)
      (ψ : (stallingsGraph H₁.1).RootedIso (stallingsRoot H₁.1) Γ r)
      (σ : Equiv.Perm (Finset.Icc 1 τ.n))
      (φ : (stallingsGraph H₂.1).RootedIso (stallingsRoot H₂.1) Γ r),
      φ.toEquiv = (ref H₂).trans σ → (ref H₁).symm.trans ψ.toEquiv = σ := by
    intro H₁ H₂ hEq _ _ hΓ ψ σ φ hφ; subst hEq
    have := PSLGraph.RootedIso.subsingleton (stallingsGraph_isReduced H₁.1) hΓ
    rw [Subsingleton.elim ψ φ, hφ]; ext x; simp
  have e : (Equiv.Perm (Finset.Icc 1 τ.n) × { H : Subgroup PSL(2, ℤ) // HasCombType H τ }) ≃
      { Γ : LabeledReducedGraph τ.n // Γ.combType = τ } :=
    { toFun := fwd, invFun := inv
      left_inv := fun ⟨σ, H⟩ ↦ by
        have hH : (inv (fwd (σ, H))).2 = H := Subtype.ext <| by
          ext g; dsimp only [fwd, inv, subgroupOfLabeled]
          rw [mem_acceptedSubgroup_iff, ← walk_root_iff_of_rootedIso
            (labeledOfEquiv_rootedIso (stallingsGraph_isReduced H.1) ((ref H).trans σ)),
            ← mem_iff_walk_stallingsGraph]
        exact Prod.ext (huniq hH (fwd (σ, H)).1.toPSLGraph_isReduced
          (stallingsGraph_acceptedSubgroup (fwd (σ, H)).1.toPSLGraph
            ⟨(fwd (σ, H)).1.root, (fwd (σ, H)).1.root_mem⟩ (fwd (σ, H)).1.toPSLGraph_isReduced)
          σ (labeledOfEquiv_rootedIso (stallingsGraph_isReduced H.1) ((ref H).trans σ)) rfl) hH
      right_inv := fun ⟨Γ, hΓ⟩ ↦ Subtype.ext <| by
        dsimp only [fwd, inv]
        let H : { H : Subgroup PSL(2, ℤ) // HasCombType H τ } :=
          ⟨subgroupOfLabeled Γ, subgroupOfLabeled_fg Γ, (hcomb_lab Γ).trans hΓ⟩
        let ψ := stallingsGraph_acceptedSubgroup Γ.toPSLGraph ⟨Γ.root, Γ.root_mem⟩
          Γ.toPSLGraph_isReduced
        have he_simp : (ref H).trans ((ref H).symm.trans ψ.toEquiv) = ψ.toEquiv := by
          ext1 x; exact congr_arg ψ.toEquiv ((ref H).symm_apply_apply x)
        change labeledOfEquiv (stallingsGraph_isReduced H.1)
            ((ref H).trans ((ref H).symm.trans ψ.toEquiv)) = Γ
        rw [he_simp]
        refine LabeledReducedGraph.ext_on_Icc (congr_arg Subtype.val ψ.map_root)
          (fun v hv ↦ ?_) (fun v hv ↦ ?_)
        · dsimp only [labeledOfEquiv]; simp only [hv, ↓reduceDIte]
          have ha := ψ.map_aEdge (ψ.toEquiv.symm ⟨v, hv⟩); rw [Equiv.apply_symm_apply] at ha
          have ha' := Γ.toPSLGraph_aEdge ⟨v, hv⟩; rw [ha, Option.map_map] at ha'; exact ha'
        · dsimp only [labeledOfEquiv]; simp only [hv, ↓reduceDIte]
          have hb := ψ.map_bEdge (ψ.toEquiv.symm ⟨v, hv⟩); rw [Equiv.apply_symm_apply] at hb
          have hb' := Γ.toPSLGraph_bEdge ⟨v, hv⟩; rw [hb, Option.map_map] at hb'; exact hb' }
  rw [LCount_def, HCount_def, ← Nat.card_eq_fintype_card, ← Nat.card_congr e, Nat.card_prod,
    Nat.card_eq_fintype_card (α := Equiv.Perm (Finset.Icc 1 τ.n)), Fintype.card_perm,
    Fintype.card_coe, Nat.card_Icc, show τ.n + 1 - 1 = τ.n by omega]

/-! ### 2. Classification and Labeling Counts for Sizes 1 and 2 (Examples 2.3 and 2.6) -/

/-- Every 1-vertex weakly labeled `PSL(2, ℤ)`-cyclically reduced graph normalizes to `delta1`
(Example 2.3). -/
theorem norm_eq_delta1_of_card_one (Γ : WeakLabeledGraph) (hcard : Γ.verts.card = 1) :
    Γ.norm = delta1 := by
  have hverts : Γ.norm.verts = {1} := by rw [WeakLabeledGraph.norm_verts, hcard]; decide
  have h1 : (1 : ℕ) ∈ Γ.norm.verts := hverts.symm ▸ Finset.mem_singleton_self 1
  apply WeakLabeledGraph.ext_on_verts (hverts.trans delta1_verts.symm)
  · intro v hv; rw [hverts, Finset.mem_singleton] at hv; subst hv
    rw [delta1_aEdge]; simp only [↓reduceIte]
    rcases Option.isSome_iff_exists.mp (Γ.norm.hasA 1 h1) with ⟨w, h⟩
    have hw : w = 1 := Finset.mem_singleton.mp (hverts ▸ (Γ.norm.aEdge_mem h).2); rw [h, hw]
  · intro v hv; rw [hverts, Finset.mem_singleton] at hv; subst hv
    rw [delta1_bEdge]; simp only [↓reduceIte]
    rcases Γ.norm.hasB 1 h1 with hb | ⟨u, hu, hbu⟩
    · rcases Option.isSome_iff_exists.mp hb with ⟨w, h⟩
      have hw : w = 1 := Finset.mem_singleton.mp (hverts ▸ (Γ.norm.bEdge_mem h).2); rw [h, hw]
    · rw [hverts, Finset.mem_singleton] at hu; subst hu; exact hbu

theorem sCount_delta1 : sCount ⟨1, 0, 0, 1, 1⟩ = 1 := by
  rw [sCount_def, Fintype.card_eq_one_iff]
  refine ⟨⟨delta1, by rw [WeakLabeledGraph.isProperlyLabeled_iff, delta1_verts]; decide,
    delta1_combType⟩, fun ⟨Γ, hprop, hτ⟩ ↦ Subtype.ext ?_⟩
  have hcard : Γ.verts.card = 1 := by
    simpa [WeakLabeledGraph.combType_n] using congr_arg CombType.n hτ
  exact (WeakLabeledGraph.norm_eq_self_of_isProperlyLabeled hprop).symm.trans
    (norm_eq_delta1_of_card_one Γ hcard)

theorem sCount_eq_zero_of_n_eq_one {τ : CombType} (hn : τ.n = 1)
    (hne : τ ≠ ⟨1, 0, 0, 1, 1⟩) : sCount τ = 0 := by
  rw [sCount_def, Fintype.card_eq_zero_iff]
  refine ⟨fun ⟨Γ, _, hτ⟩ ↦ hne ?_⟩
  have hcard : Γ.verts.card = 1 := by
    simpa [WeakLabeledGraph.combType_n, hn] using congr_arg CombType.n hτ
  rw [← hτ, ← WeakLabeledGraph.norm_combType Γ, norm_eq_delta1_of_card_one Γ hcard, delta1_combType]

private def swap12 (v : ℕ) : ℕ := if v = 1 then 2 else if v = 2 then 1 else v
private lemma swap12_injOn {Δ : WeakLabeledGraph} (hv : Δ.verts = {1, 2}) :
    Set.InjOn swap12 (Δ.verts : Set ℕ) := fun u hu v hv' h ↦ by
  rw [Finset.mem_coe, hv] at hu hv'
  rcases (by simpa using hu : u = 1 ∨ u = 2) with rfl | rfl <;>
    rcases (by simpa using hv' : v = 1 ∨ v = 2) with rfl | rfl <;> simp_all [swap12]
private noncomputable def flipPair (Δ : WeakLabeledGraph) (hv : Δ.verts = {1, 2}) :
    WeakLabeledGraph :=
  Δ.relabel swap12
    (fun v h ↦ by rw [hv] at h; rcases (by simpa using h : v = 1 ∨ v = 2) with rfl | rfl <;> decide)
    (swap12_injOn hv)
private lemma flipPair_verts (Δ : WeakLabeledGraph) (hv : Δ.verts = {1, 2}) :
    (flipPair Δ hv).verts = {1, 2} := by
  dsimp only [flipPair]; rw [WeakLabeledGraph.relabel_verts, hv]; decide
private lemma flipPair_combType (Δ : WeakLabeledGraph) (hv : Δ.verts = {1, 2}) :
    (flipPair Δ hv).combType = Δ.combType := WeakLabeledGraph.relabel_combType Δ _ _ _
private lemma flipPair_aEdge (Δ : WeakLabeledGraph) (hv : Δ.verts = {1, 2}) {v : ℕ}
    (h : v ∈ ({1, 2} : Finset ℕ)) : (flipPair Δ hv).aEdge (swap12 v) = (Δ.aEdge v).map swap12 :=
  WeakLabeledGraph.relabel_aEdge Δ swap12 _ (swap12_injOn hv) (hv.symm ▸ h)
private lemma flipPair_bEdge (Δ : WeakLabeledGraph) (hv : Δ.verts = {1, 2}) {v : ℕ}
    (h : v ∈ ({1, 2} : Finset ℕ)) : (flipPair Δ hv).bEdge (swap12 v) = (Δ.bEdge v).map swap12 :=
  WeakLabeledGraph.relabel_bEdge Δ swap12 _ (swap12_injOn hv) (hv.symm ▸ h)

private lemma eq_delta234_of_verts_eq_pair (Γ : WeakLabeledGraph) (hv : Γ.verts = {1, 2}) :
    Γ = delta2 ∨ Γ = flipPair delta2 delta2_verts ∨ Γ = delta3 ∨
      Γ = flipPair delta3 delta3_verts ∨ Γ = delta4 := by
  have h1 : (1 : ℕ) ∈ Γ.verts := hv ▸ by simp
  have h2 : (2 : ℕ) ∈ Γ.verts := hv ▸ by simp
  have hmem : ∀ {u : ℕ}, u ∈ Γ.verts → u = 1 ∨ u = 2 := fun hu ↦ by rw [hv] at hu; simpa using hu
  have ha_cases : (Γ.aEdge 1 = some 2 ∧ Γ.aEdge 2 = some 1) ∨
      (Γ.aEdge 1 = some 1 ∧ Γ.aEdge 2 = some 2) := by
    rcases Option.isSome_iff_exists.mp (Γ.hasA 1 h1) with ⟨w, h⟩
    rcases hmem (Γ.aEdge_mem h).2 with rfl | rfl
    · right; refine ⟨h, ?_⟩
      rcases Option.isSome_iff_exists.mp (Γ.hasA 2 h2) with ⟨z, h'⟩
      rcases hmem (Γ.aEdge_mem h').2 with rfl | rfl
      · have := Γ.aEdge_symm h'; rw [h] at this; simp at this
      · exact h'
    · exact Or.inl ⟨h, Γ.aEdge_symm h⟩
  have hb_cases : (Γ.bEdge 1 = some 2 ∧ Γ.bEdge 2 = none) ∨
      (Γ.bEdge 1 = none ∧ Γ.bEdge 2 = some 1) ∨
      (Γ.bEdge 1 = some 1 ∧ Γ.bEdge 2 = some 2) := by
    cases hb1 : Γ.bEdge 1 with
    | some w =>
      rcases hmem (Γ.bEdge_mem hb1).2 with rfl | rfl
      · right; right; refine ⟨rfl, ?_⟩
        rcases Γ.hasB 2 h2 with hb2 | ⟨u, hu, hbu⟩
        · rcases Option.isSome_iff_exists.mp hb2 with ⟨z, hb2'⟩
          rcases hmem (Γ.bEdge_mem hb2').2 with rfl | rfl
          · exact absurd (Γ.bEdge_inj hb1 hb2') (by decide)
          · exact hb2'
        · rcases hmem hu with rfl | rfl
          · rw [hb1] at hbu; simp at hbu
          · exact hbu
      · left; refine ⟨rfl, ?_⟩
        cases hb2 : Γ.bEdge 2 with
        | none => rfl
        | some z =>
          rcases hmem (Γ.bEdge_mem hb2).2 with rfl | rfl
          · have := Γ.bEdge_tri hb1 hb2; rw [hb1] at this; simp at this
          · exact absurd (Γ.bEdge_inj hb1 hb2) (by decide)
    | none =>
      right; left; refine ⟨rfl, ?_⟩
      rcases Γ.hasB 1 h1 with hb1' | ⟨u, hu, hbu⟩
      · rw [hb1] at hb1'; simp at hb1'
      · rcases hmem hu with rfl | rfl
        · rw [hb1] at hbu; simp at hbu
        · exact hbu
  have hmatch : ∀ (Δ : WeakLabeledGraph), Δ.verts = {1, 2} →
      Γ.aEdge 1 = Δ.aEdge 1 → Γ.aEdge 2 = Δ.aEdge 2 →
      Γ.bEdge 1 = Δ.bEdge 1 → Γ.bEdge 2 = Δ.bEdge 2 → Γ = Δ :=
    fun Δ hΔ ha1 ha2 hb1 hb2 ↦ WeakLabeledGraph.ext_on_verts (hv.trans hΔ.symm)
      (fun _ hvm ↦ by rcases hmem hvm with rfl | rfl <;> assumption)
      (fun _ hvm ↦ by rcases hmem hvm with rfl | rfl <;> assumption)
  have hmatchF : ∀ (Δ : WeakLabeledGraph) (hΔ : Δ.verts = {1, 2}),
      Γ.aEdge 1 = (Δ.aEdge 2).map swap12 → Γ.aEdge 2 = (Δ.aEdge 1).map swap12 →
      Γ.bEdge 1 = (Δ.bEdge 2).map swap12 → Γ.bEdge 2 = (Δ.bEdge 1).map swap12 →
      Γ = flipPair Δ hΔ := fun Δ hΔ ha1 ha2 hb1 hb2 ↦ hmatch (flipPair Δ hΔ) (flipPair_verts Δ hΔ)
    (ha1.trans (flipPair_aEdge Δ hΔ (by decide)).symm)
    (ha2.trans (flipPair_aEdge Δ hΔ (by decide)).symm)
    (hb1.trans (flipPair_bEdge Δ hΔ (by decide)).symm)
    (hb2.trans (flipPair_bEdge Δ hΔ (by decide)).symm)
  rcases ha_cases with ⟨ha1, ha2⟩ | ⟨ha1, ha2⟩ <;>
    rcases hb_cases with ⟨hb1, hb2⟩ | ⟨hb1, hb2⟩ | ⟨hb1, hb2⟩
  · exact Or.inl (hmatch delta2 delta2_verts (by simp [ha1]) (by simp [ha2])
      (by simp [hb1]) (by simp [hb2]))
  · exact Or.inr (Or.inl (hmatchF delta2 delta2_verts (by simp [swap12, ha1])
      (by simp [swap12, ha2]) (by simp [hb1]) (by simp [swap12, hb2])))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (hmatch delta4 delta4_verts (by simp [ha1])
      (by simp [ha2]) (by simp [hb1]) (by simp [hb2])))))
  · exact Or.inr (Or.inr (Or.inl (hmatch delta3 delta3_verts (by simp [ha1]) (by simp [ha2])
      (by simp [hb1]) (by simp [hb2]))))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (hmatchF delta3 delta3_verts (by simp [swap12, ha1])
      (by simp [swap12, ha2]) (by simp [hb1]) (by simp [swap12, hb2])))))
  · exfalso
    have hstay : ∀ {x y : ℕ}, Relation.ReflTransGen (NatAdj Γ.aEdge Γ.bEdge) x y →
        x = 1 → y = 1 := fun hp ↦ by
      induction hp with
      | refl => exact id
      | @tail b c _ hbc ih =>
        intro hx; have hb := ih hx; subst hb; rw [natAdj_iff] at hbc
        rcases hbc with ha | hb | hbi
        · rw [ha1] at ha; exact (Option.some.inj ha).symm
        · rw [hb1] at hb; exact (Option.some.inj hb).symm
        · rcases hmem (Γ.bEdge_mem hbi).1 with rfl | rfl
          · rfl
          · rw [hb2] at hbi; simp at hbi
    exact absurd (hstay (Γ.connected 1 h1 2 h2) rfl) (by decide)

/-- Every 2-vertex weakly labeled `PSL(2, ℤ)`-cyclically reduced graph has combinatorial type in
`{⟨2,1,1,0,0⟩, ⟨2,0,1,2,0⟩, ⟨2,1,0,0,2⟩}` (Example 2.3). -/
theorem combType_of_card_two (Γ : WeakLabeledGraph) (hcard : Γ.verts.card = 2) :
    Γ.combType = ⟨2, 1, 1, 0, 0⟩ ∨ Γ.combType = ⟨2, 0, 1, 2, 0⟩ ∨
      Γ.combType = ⟨2, 1, 0, 0, 2⟩ := by
  have hv : Γ.norm.verts = {1, 2} := by rw [WeakLabeledGraph.norm_verts, hcard]; decide
  rw [← WeakLabeledGraph.norm_combType Γ]
  rcases eq_delta234_of_verts_eq_pair Γ.norm hv with h | h | h | h | h <;>
    simp [h, flipPair_combType, delta2_combType, delta3_combType, delta4_combType]

private lemma verts_eq_pair_of_labeledCR {τ : CombType} (hn : τ.n = 2) (Γ : LabeledCRGraph τ) :
    Γ.1.verts = {1, 2} := by
  have h1 := (WeakLabeledGraph.isProperlyLabeled_iff Γ.1).mp Γ.2.1
  have h2 : Γ.1.verts.card = 2 := by
    simpa [WeakLabeledGraph.combType_n, hn] using congr_arg CombType.n Γ.2.2
  rw [h1, h2]; decide
private lemma sCount_pair_of_bEdge {τ : CombType} (Δ : WeakLabeledGraph)
    (hv : Δ.verts = {1, 2}) (hτ : Δ.combType = τ) (hb1 : Δ.bEdge 1 = some 2)
    (hb2 : Δ.bEdge 2 = none) (huniq : ∀ Γ : LabeledCRGraph τ, Γ.1 = Δ ∨ Γ.1 = flipPair Δ hv) :
    sCount τ = 2 := by
  classical rw [sCount_def]
  let g₁ : LabeledCRGraph τ :=
    ⟨Δ, by rw [WeakLabeledGraph.isProperlyLabeled_iff, hv]; decide, hτ⟩
  let g₂ : LabeledCRGraph τ := ⟨flipPair Δ hv, by
    rw [WeakLabeledGraph.isProperlyLabeled_iff, flipPair_verts]; decide,
    by rw [flipPair_combType, hτ]⟩
  have hne : g₁ ≠ g₂ := fun h ↦ by
    have hb := congr_arg (fun y : LabeledCRGraph τ ↦ y.1.bEdge 1) h
    have hf := flipPair_bEdge Δ hv (by decide : (2 : ℕ) ∈ ({1, 2} : Finset ℕ))
    simp only [g₁, g₂, swap12, hb1, hb2, Option.map_none, OfNat.ofNat_ne_one, ↓reduceIte] at hf hb
    rw [hf] at hb; simp at hb
  have hu : (Finset.univ : Finset (LabeledCRGraph τ)) = {g₁, g₂} := by
    ext x; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    exact (huniq x).imp Subtype.ext Subtype.ext
  rw [← Finset.card_univ, hu, Finset.card_pair hne]

/-- Example 2.6: $\Delta_2$ admits 2 distinct labelings, so $s(2, 1, 1, 0, 0) = 2$. -/
theorem sCount_delta2 : sCount ⟨2, 1, 1, 0, 0⟩ = 2 := by
  refine sCount_pair_of_bEdge delta2 delta2_verts delta2_combType (by simp) (by simp) fun x ↦ ?_
  rcases x with ⟨Γ, hprop, hτ⟩
  rcases eq_delta234_of_verts_eq_pair Γ (verts_eq_pair_of_labeledCR rfl ⟨Γ, hprop, hτ⟩) with
    rfl | rfl | rfl | rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr rfl
  all_goals simp [flipPair_combType, delta3_combType, delta4_combType] at hτ

/-- Example 2.6: $\Delta_3$ admits 2 distinct labelings, so $s(2, 0, 1, 2, 0) = 2$. -/
theorem sCount_delta3 : sCount ⟨2, 0, 1, 2, 0⟩ = 2 := by
  refine sCount_pair_of_bEdge delta3 delta3_verts delta3_combType (by simp) (by simp) fun x ↦ ?_
  rcases x with ⟨Γ, hprop, hτ⟩
  rcases eq_delta234_of_verts_eq_pair Γ (verts_eq_pair_of_labeledCR rfl ⟨Γ, hprop, hτ⟩) with
    rfl | rfl | rfl | rfl | rfl
  · simp [delta2_combType] at hτ
  · simp [flipPair_combType, delta2_combType] at hτ
  · exact Or.inl rfl
  · exact Or.inr rfl
  · simp [delta4_combType] at hτ

/-- Example 2.6: $\Delta_4$ admits a unique labeling, so $s(2, 1, 0, 0, 2) = 1$. -/
theorem sCount_delta4 : sCount ⟨2, 1, 0, 0, 2⟩ = 1 := by
  rw [sCount_def, Fintype.card_eq_one_iff]
  refine ⟨⟨delta4, by rw [WeakLabeledGraph.isProperlyLabeled_iff, delta4_verts]; decide,
    delta4_combType⟩, fun ⟨Γ, hprop, hτ⟩ ↦ Subtype.ext ?_⟩
  rcases eq_delta234_of_verts_eq_pair Γ (verts_eq_pair_of_labeledCR rfl ⟨Γ, hprop, hτ⟩) with
    rfl | rfl | rfl | rfl | rfl
  case inr.inr.inr.inr => rfl
  all_goals simp [flipPair_combType, delta2_combType, delta3_combType] at hτ

end

end Papers.arxiv_2310_18923
