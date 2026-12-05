module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Omer Bobrowski, Primoz Skraba,
   "Cluster-Persistence for Weighted Graphs", arXiv:2310.00350v1,
   https://arxiv.org/abs/2310.00350v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_00350.Persistence.Betti

/-!
# Add-One Edge Stability and Vertex-Boundary Stability for $k$-Cluster Persistence

This module proves the Appendix C add-one edge lemma
$|\beta_0^{r, s}(\tilde{G}^{(k)}) - \beta_0^{r, s}(G^{(k)})| \le 1$ (for arbitrary edge weights,
without requiring uniqueness) and the vertex-boundary stability bound
$|\beta_0^{r, s}(G_1^{(k)}) - \beta_0^{r, s}(G_2^{(k)})| \le |B|$ for graphs whose sublevel
edges agree outside a boundary set $B$.

## Main declarations

- `Papers.arxiv_2310_00350.abs_kClusterPersistentBetti_addEdge_sub_le_one_of_eq`,
  `Papers.arxiv_2310_00350.abs_kClusterPersistentBetti_addEdge_sub_le_one`:
  Appendix C add-one edge stability bound.
- `Papers.arxiv_2310_00350.abs_kClusterPersistentBetti_sub_le_card_boundary`:
  vertex-boundary stability bound for cube-partition and coupling arguments.

## Source correspondence

- `main.tex` Appendix C (lines 764–808): `abs_kClusterPersistentBetti_addEdge_sub_le_one`.
- `main.tex` Section 6.2 (lines 534–551): `abs_kClusterPersistentBetti_sub_le_card_boundary`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2310_00350

open SimpleGraph NNReal

universe u

section Stability

variable {V : Type u}

/-- Reachability after adjoining a single edge `SimpleGraph.edge u v` to a graph `H`. -/
private lemma reachable_sup_edge_iff {H : SimpleGraph V} {u v : V} (huv : u ≠ v) (a b : V) :
    (H ⊔ SimpleGraph.edge u v).Reachable a b ↔
      H.Reachable a b ∨ (H.Reachable a u ∧ H.Reachable v b) ∨
        (H.Reachable a v ∧ H.Reachable u b) := by
  constructor
  · rintro ⟨p⟩
    induction p with
    | nil => exact Or.inl (Reachable.refl _)
    | cons hadj p' ih =>
      rename_i x y z
      rcases hadj with hH | hedge
      · rcases ih with h1 | ⟨h2, h3⟩ | ⟨h4, h5⟩
        · exact Or.inl (hH.reachable.trans h1)
        · exact Or.inr (Or.inl ⟨hH.reachable.trans h2, h3⟩)
        · exact Or.inr (Or.inr ⟨hH.reachable.trans h4, h5⟩)
      · rw [SimpleGraph.edge_adj] at hedge
        rcases hedge.1 with ⟨hxu, hyv⟩ | ⟨hxv, hyu⟩
        · subst hxu; subst hyv
          rcases ih with h1 | ⟨_, h3⟩ | ⟨_, h5⟩
          · exact Or.inr (Or.inl ⟨Reachable.refl _, h1⟩)
          · exact Or.inr (Or.inl ⟨Reachable.refl _, h3⟩)
          · exact Or.inl h5
        · subst hxv; subst hyu
          rcases ih with h1 | ⟨_, h3⟩ | ⟨_, h5⟩
          · exact Or.inr (Or.inr ⟨Reachable.refl _, h1⟩)
          · exact Or.inl h3
          · exact Or.inr (Or.inr ⟨Reachable.refl _, h5⟩)
  · rintro (h1 | ⟨h2, h3⟩ | ⟨h4, h5⟩)
    · exact h1.mono le_sup_left
    · have huv_adj : (H ⊔ SimpleGraph.edge u v).Adj u v :=
        Or.inr ((SimpleGraph.edge_adj u v u v).mpr ⟨Or.inl ⟨rfl, rfl⟩, huv⟩)
      exact (h2.mono le_sup_left).trans (huv_adj.reachable.trans (h3.mono le_sup_left))
    · have hvu_adj : (H ⊔ SimpleGraph.edge u v).Adj v u :=
        Or.inr ((SimpleGraph.edge_adj u v v u).mpr ⟨Or.inr ⟨rfl, rfl⟩, huv.symm⟩)
      exact (h4.mono le_sup_left).trans (hvu_adj.reachable.trans (h5.mono le_sup_left))

/-- If two graphs `H₁` and `H₂` have identical edges incident to every vertex outside `B`, then any
vertex unreachable from `B` in `H₁` has the same reachable set in `H₁` and `H₂`. -/
private lemma reachable_iff_of_agree_outside {H₁ H₂ : SimpleGraph V} {B : Finset V}
    (hH : ∀ x y : V, x ∉ B → (H₁.Adj x y ↔ H₂.Adj x y))
    {x : V} (hx : ∀ b ∈ B, ¬ H₁.Reachable x b) (y : V) :
    H₁.Reachable x y ↔ H₂.Reachable x y := by
  have fwd : ∀ {a b : V}, H₁.Reachable a b → (∀ z ∈ B, ¬ H₁.Reachable a z) →
      H₂.Reachable a b := by
    intro a b ⟨p⟩
    induction p with
    | nil => intro _; exact Reachable.refl _
    | cons hadj p' ih =>
      rename_i u w v
      intro hu
      have huB : u ∉ B := fun hmem ↦ hu u hmem (Reachable.refl u)
      have hadj2 : H₂.Adj u w := (hH u w huB).mp hadj
      exact hadj2.reachable.trans (ih fun z hz hr ↦ hu z hz (hadj.reachable.trans hr))
  have bwd : ∀ {a b : V}, H₂.Reachable a b → (∀ z ∈ B, ¬ H₁.Reachable a z) →
      H₁.Reachable a b := by
    intro a b ⟨p⟩
    induction p with
    | nil => intro _; exact Reachable.refl _
    | cons hadj p' ih =>
      rename_i u w v
      intro hu
      have huB : u ∉ B := fun hmem ↦ hu u hmem (Reachable.refl u)
      have hadj1 : H₁.Adj u w := (hH u w huB).mpr hadj
      exact hadj1.reachable.trans (ih fun z hz hr ↦ hu z hz (hadj1.reachable.trans hr))
  exact ⟨fun h ↦ fwd h hx, fun h ↦ bwd h hx⟩

variable [Fintype V]

/-- **Appendix C Add-One Edge Lemma (weight-agreement form)**: adjoining a single edge `s(u, v)`
with weight `W' s(u, v)` while preserving weights on `G` changes $\beta_0^{r, s}(G^{(k)})$ by at
most `1`. -/
theorem abs_kClusterPersistentBetti_addEdge_sub_le_one_of_eq (G : SimpleGraph V)
    (W W' : Sym2 V → ℝ≥0) {u v : V} (huv : u ≠ v)
    (hW : ∀ a b, G.Adj a b → W' s(a, b) = W s(a, b))
    (k : ℕ) {r s : ℝ≥0} (hrs : r ≤ s) :
    |(kClusterPersistentBetti (G ⊔ SimpleGraph.edge u v) W' k r s hrs : ℤ) -
      (kClusterPersistentBetti G W k r s hrs : ℤ)| ≤ 1 := by
  let G' := G ⊔ SimpleGraph.edge u v
  let w₀ := W' s(u, v)
  have hsub_lt : ∀ t : ℝ≥0, t < w₀ → standardSublevel G' W' t = standardSublevel G W t := by
    intro t ht
    ext a b
    simp only [standardSublevel_adj, G', sup_adj, SimpleGraph.edge_adj]
    constructor
    · rintro ⟨hG | ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, _⟩, hwt⟩
      · exact ⟨hG, hW a b hG ▸ hwt⟩
      · exact absurd hwt (not_le_of_gt ht)
      · rw [Sym2.eq_swap] at hwt; exact absurd hwt (not_le_of_gt ht)
    · rintro ⟨hG, hwt⟩
      exact ⟨Or.inl hG, (hW a b hG).symm ▸ hwt⟩
  have hsub_ge : ∀ t : ℝ≥0, w₀ ≤ t →
      standardSublevel G' W' t = standardSublevel G W t ⊔ SimpleGraph.edge u v := by
    intro t ht
    ext a b
    simp only [standardSublevel_adj, G', sup_adj, SimpleGraph.edge_adj]
    constructor
    · rintro ⟨hG | hedge, hwt⟩
      · exact Or.inl ⟨hG, hW a b hG ▸ hwt⟩
      · exact Or.inr hedge
    · rintro (⟨hG, hwt⟩ | ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, hne⟩)
      · exact ⟨Or.inl hG, (hW a b hG).symm ▸ hwt⟩
      · exact ⟨Or.inr ⟨Or.inl ⟨rfl, rfl⟩, hne⟩, ht⟩
      · exact ⟨Or.inr ⟨Or.inr ⟨rfl, rfl⟩, hne⟩, by rw [Sym2.eq_swap]; exact ht⟩
  rcases lt_or_ge s w₀ with hlt | hge
  · have hsr : standardSublevel G' W' r = standardSublevel G W r := hsub_lt r (hrs.trans_lt hlt)
    have hss : standardSublevel G' W' s = standardSublevel G W s := hsub_lt s hlt
    have hsz : ∀ x : V, clusterSize G' W' r x = clusterSize G W r x := by
      intro x
      rw [clusterSize_eq_ncard_supp, clusterSize_eq_ncard_supp, hsr]
    have hbetti : kClusterPersistentBetti G' W' k r s hrs =
        kClusterPersistentBetti G W k r s hrs := by
      rw [kClusterPersistentBetti_eq_ncard_activeComponents,
        kClusterPersistentBetti_eq_ncard_activeComponents]
      have h1 : kClusterActiveComponents G' W' k r s =
          {C | ∃ v : V, (standardSublevel G' W' s).connectedComponentMk v = C ∧
            k ≤ clusterSize G' W' r v} := Set.ext fun _ ↦ mem_kClusterActiveComponents_iff
      have h2 : kClusterActiveComponents G W k r s =
          {C | ∃ v : V, (standardSublevel G W s).connectedComponentMk v = C ∧
            k ≤ clusterSize G W r v} := Set.ext fun _ ↦ mem_kClusterActiveComponents_iff
      rw [h1, h2]
      exact ncard_activeComponents_congr_graph hss fun x ↦ by rw [hsz x]
    rw [hbetti, sub_self, abs_zero]
    norm_num
  · let H := standardSublevel G W s
    let H' := standardSublevel G' W' s
    have hH' : H' = H ⊔ SimpleGraph.edge u v := hsub_ge s hge
    have hH_le : H ≤ H' := hH' ▸ le_sup_left
    let φ : H.ConnectedComponent → H'.ConnectedComponent :=
      ConnectedComponent.map (Hom.ofLE hH_le)
    let C_u := H.connectedComponentMk u
    let C_v := H.connectedComponentMk v
    let D_uv := H'.connectedComponentMk u
    have hφ_eq_D : ∀ C : H.ConnectedComponent, φ C = D_uv ↔ C = C_u ∨ C = C_v := by
      refine ConnectedComponent.ind fun x ↦ ?_
      simp only [φ, C_u, C_v, D_uv, ConnectedComponent.map_mk, Hom.ofLE_apply,
        ConnectedComponent.eq, hH', reachable_sup_edge_iff huv]
      constructor
      · rintro (h | ⟨h, _⟩ | ⟨h, _⟩)
        · exact Or.inl h
        · exact Or.inl h
        · exact Or.inr h
      · rintro (h | h)
        · exact Or.inl h
        · exact Or.inr (Or.inr ⟨h, Reachable.refl u⟩)
    have hφ_inj_out : Set.InjOn φ ({C_u, C_v}ᶜ : Set H.ConnectedComponent) := by
      intro C₁ hC₁ C₂ hC₂ hEq
      refine ConnectedComponent.ind₂ (fun x y h₁ h₂ h ↦ ?_) C₁ C₂ hC₁ hC₂ hEq
      simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or,
        C_u, C_v, ConnectedComponent.eq] at h₁ h₂
      simp only [φ, ConnectedComponent.map_mk, Hom.ofLE_apply, ConnectedComponent.eq, hH',
        reachable_sup_edge_iff huv] at h
      rcases h with hxy | ⟨hxu, _⟩ | ⟨hxv, _⟩
      · exact ConnectedComponent.sound hxy
      · exact absurd hxu h₁.1
      · exact absurd hxv h₁.2
    have hr_le : standardSublevel G W r ≤ standardSublevel G' W' r := by
      rcases lt_or_ge r w₀ with hlt | hge_r
      · rw [hsub_lt r hlt]
      · rw [hsub_ge r hge_r]; exact le_sup_left
    have hsz_mono : ∀ x : V, clusterSize G W r x ≤ clusterSize G' W' r x := by
      intro x
      rw [clusterSize_eq_ncard_supp, clusterSize_eq_ncard_supp]
      refine Set.ncard_le_ncard ?_ (Set.toFinite _)
      intro y hy
      simp only [ConnectedComponent.mem_supp_iff, ConnectedComponent.eq] at hy ⊢
      exact hy.mono hr_le
    have hsz_out : ∀ x : V, H.connectedComponentMk x ≠ C_u → H.connectedComponentMk x ≠ C_v →
        clusterSize G' W' r x = clusterSize G W r x := by
      intro x hxu hxv
      rcases lt_or_ge r w₀ with hlt | hge_r
      · rw [clusterSize_eq_ncard_supp, clusterSize_eq_ncard_supp, hsub_lt r hlt]
      · rw [clusterSize_eq_ncard_supp, clusterSize_eq_ncard_supp]
        congr 1
        ext y
        simp only [ConnectedComponent.mem_supp_iff, ConnectedComponent.eq, hsub_ge r hge_r,
          reachable_sup_edge_iff huv]
        have hnu : ¬ (standardSublevel G W r).Reachable x u := fun h ↦
          hxu (ConnectedComponent.sound (h.mono (standardSublevel_mono G W hrs)))
        have hnv : ¬ (standardSublevel G W r).Reachable x v := fun h ↦
          hxv (ConnectedComponent.sound (h.mono (standardSublevel_mono G W hrs)))
        constructor
        · rintro (h | ⟨_, hvx⟩ | ⟨_, hux⟩)
          · exact h
          · exact absurd hvx.symm hnv
          · exact absurd hux.symm hnu
        · exact Or.inl
    let A := kClusterActiveComponents G W k r s
    let A' := kClusterActiveComponents G' W' k r s
    let Out := A \ ({C_u, C_v} : Set H.ConnectedComponent)
    let Out' := A' \ ({D_uv} : Set H'.ConnectedComponent)
    let In := A ∩ ({C_u, C_v} : Set H.ConnectedComponent)
    let In' := A' ∩ ({D_uv} : Set H'.ConnectedComponent)
    have hφ_out : φ '' Out = Out' := by
      ext D
      constructor
      · rintro ⟨C, ⟨hCA, hCout⟩, rfl⟩
        obtain ⟨x, hxC, hkx⟩ := mem_kClusterActiveComponents_iff.mp hCA
        refine ⟨mem_kClusterActiveComponents_iff.mpr ⟨x, ?_, hkx.trans (hsz_mono x)⟩, ?_⟩
        · change φ (H.connectedComponentMk x) = φ C
          rw [hxC]
        · simp only [Set.mem_singleton_iff, hφ_eq_D]
          simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using hCout
      · rintro ⟨hDA', hDne⟩
        obtain ⟨x, hxD, hkx⟩ := mem_kClusterActiveComponents_iff.mp hDA'
        simp only [Set.mem_singleton_iff] at hDne
        let C := H.connectedComponentMk x
        have hφC : φ C = D := hxD
        have hCout : C ∉ ({C_u, C_v} : Set H.ConnectedComponent) := by
          intro hmem
          apply hDne
          rw [← hφC, hφ_eq_D]
          simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using hmem
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hCout
        refine ⟨C, ⟨mem_kClusterActiveComponents_iff.mpr ⟨x, rfl, ?_⟩, ?_⟩, hφC⟩
        · rwa [← hsz_out x hCout.1 hCout.2]
        · simpa only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] using hCout
    have hOut_eq : Out.ncard = Out'.ncard := by
      rw [← hφ_out]
      exact ((hφ_inj_out.mono (show Out ⊆ {C_u, C_v}ᶜ from fun _ h ↦ h.2)).ncard_image).symm
    have hA_split : A.ncard = Out.ncard + In.ncard := by
      have hd : Disjoint Out In := Set.disjoint_left.mpr fun _ h1 h2 ↦ h1.2 h2.2
      rw [← Set.ncard_union_eq hd (Set.toFinite _) (Set.toFinite _), Set.sdiff_union_inter]
    have hA'_split : A'.ncard = Out'.ncard + In'.ncard := by
      have hd : Disjoint Out' In' := Set.disjoint_left.mpr fun _ h1 h2 ↦ h1.2 h2.2
      rw [← Set.ncard_union_eq hd (Set.toFinite _) (Set.toFinite _), Set.sdiff_union_inter]
    have hIn_le : In.ncard ≤ 2 := by
      calc
        In.ncard ≤ ({C_u, C_v} : Set H.ConnectedComponent).ncard :=
          Set.ncard_le_ncard Set.inter_subset_right (Set.toFinite _)
        _ ≤ ({C_v} : Set H.ConnectedComponent).ncard + 1 := Set.ncard_insert_le _ _
        _ = 2 := by simp
    have hIn'_le : In'.ncard ≤ 1 := by
      calc
        In'.ncard ≤ ({D_uv} : Set H'.ConnectedComponent).ncard :=
          Set.ncard_le_ncard Set.inter_subset_right (Set.toFinite _)
        _ = 1 := Set.ncard_singleton _
    have hIn_imp : 1 ≤ In.ncard → In'.ncard = 1 := by
      intro hpos
      obtain ⟨C, hCA, hCmem⟩ := Set.nonempty_of_ncard_ne_zero (by omega : In.ncard ≠ 0)
      obtain ⟨x, hxC, hkx⟩ := mem_kClusterActiveComponents_iff.mp hCA
      have hD_mem : D_uv ∈ In' := by
        refine ⟨mem_kClusterActiveComponents_iff.mpr ⟨x, ?_, hkx.trans (hsz_mono x)⟩,
          Set.mem_singleton _⟩
        change φ (H.connectedComponentMk x) = D_uv
        rw [hxC, hφ_eq_D]
        simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using hCmem
      have hge1 : 0 < In'.ncard := (Set.ncard_pos (Set.toFinite _)).mpr ⟨D_uv, hD_mem⟩
      omega
    rw [kClusterPersistentBetti_eq_ncard_activeComponents,
      kClusterPersistentBetti_eq_ncard_activeComponents]
    change |(A'.ncard : ℤ) - (A.ncard : ℤ)| ≤ 1
    rw [hA'_split, hA_split, hOut_eq]
    by_cases h0 : In.ncard = 0
    · rw [abs_le]; omega
    · have h1 := hIn_imp (by omega)
      rw [abs_le]; omega

/-- **Appendix C Add-One Edge Lemma (`main.tex:778-781`)**: adjoining an edge `s(u, v) ∉ E` with
weight `w₀` via `Function.update W s(u, v) w₀` changes $\beta_0^{r, s}(G^{(k)})$ by at most `1`. -/
theorem abs_kClusterPersistentBetti_addEdge_sub_le_one [DecidableEq V]
    (G : SimpleGraph V) (W : Sym2 V → ℝ≥0) {u v : V} (huv : u ≠ v) (hnot : ¬ G.Adj u v)
    (w₀ : ℝ≥0) (k : ℕ) {r s : ℝ≥0} (hrs : r ≤ s) :
    |(kClusterPersistentBetti (G ⊔ SimpleGraph.edge u v)
        (Function.update W s(u, v) w₀) k r s hrs : ℤ) -
      (kClusterPersistentBetti G W k r s hrs : ℤ)| ≤ 1 := by
  refine abs_kClusterPersistentBetti_addEdge_sub_le_one_of_eq G W
    (Function.update W s(u, v) w₀) huv (fun a b hab ↦ ?_) k hrs
  have hne : s(a, b) ≠ s(u, v) := by
    intro heq
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hnot hab
    · exact hnot hab.symm
  exact Function.update_of_ne hne w₀ W

/-- Helper for interior active components of `(G₁, W₁)` mapping into `(G₂, W₂)` when sublevel
edges agree outside `B`. -/
private lemma interior_active_supp_subset {G₁ G₂ : SimpleGraph V} {W₁ W₂ : Sym2 V → ℝ≥0}
    {B : Finset V} {k : ℕ} {r s : ℝ≥0} (hrs : r ≤ s)
    (hagree_r : ∀ x y : V, x ∉ B →
      ((standardSublevel G₁ W₁ r).Adj x y ↔ (standardSublevel G₂ W₂ r).Adj x y))
    (hagree_s : ∀ x y : V, x ∉ B →
      ((standardSublevel G₁ W₁ s).Adj x y ↔ (standardSublevel G₂ W₂ s).Adj x y)) :
    ConnectedComponent.supp ''
        {C ∈ kClusterActiveComponents G₁ W₁ k r s | Disjoint C.supp (B : Set V)} ⊆
      ConnectedComponent.supp ''
        {C ∈ kClusterActiveComponents G₂ W₂ k r s | Disjoint C.supp (B : Set V)} := by
  rintro S ⟨C₁, ⟨hC₁, hdisj⟩, rfl⟩
  obtain ⟨x, rfl, hkx⟩ := mem_kClusterActiveComponents_iff.mp hC₁
  have hx_disj : ∀ b ∈ B, ¬ (standardSublevel G₁ W₁ s).Reachable x b := fun b hb hr ↦
    Set.disjoint_left.mp hdisj
      (by simpa [ConnectedComponent.mem_supp_iff, ConnectedComponent.eq] using hr.symm) hb
  have hsupp : ((standardSublevel G₂ W₂ s).connectedComponentMk x).supp =
      ((standardSublevel G₁ W₁ s).connectedComponentMk x).supp := by
    ext y
    simp only [ConnectedComponent.mem_supp_iff, ConnectedComponent.eq]
    rw [reachable_comm, ← reachable_iff_of_agree_outside hagree_s hx_disj y, reachable_comm]
  have hsz : clusterSize G₂ W₂ r x = clusterSize G₁ W₁ r x := by
    rw [clusterSize_eq_ncard_supp, clusterSize_eq_ncard_supp]
    congr 1
    ext y
    simp only [ConnectedComponent.mem_supp_iff, ConnectedComponent.eq]
    have hx_r : ∀ b ∈ B, ¬ (standardSublevel G₁ W₁ r).Reachable x b := fun b hb hr ↦
      hx_disj b hb (hr.mono (standardSublevel_mono G₁ W₁ hrs))
    rw [reachable_comm, ← reachable_iff_of_agree_outside hagree_r hx_r y, reachable_comm]
  exact ⟨(standardSublevel G₂ W₂ s).connectedComponentMk x,
    ⟨mem_kClusterActiveComponents_iff.mpr ⟨x, rfl, hsz.symm ▸ hkx⟩, hsupp.symm ▸ hdisj⟩, hsupp⟩

/-- Boundary active components of `(G, W)` meeting `B` have cardinality at most `B.card`. -/
private lemma ncard_boundary_active_le (G : SimpleGraph V) (W : Sym2 V → ℝ≥0) (B : Finset V)
    (k : ℕ) (r s : ℝ≥0) :
    (kClusterActiveComponents G W k r s \
        {C ∈ kClusterActiveComponents G W k r s | Disjoint C.supp (B : Set V)}).ncard ≤
      B.card := by
  have hsub : kClusterActiveComponents G W k r s \
        {C ∈ kClusterActiveComponents G W k r s | Disjoint C.supp (B : Set V)} ⊆
      (standardSublevel G W s).connectedComponentMk '' (B : Set V) := by
    intro C ⟨hCA, hCnI⟩
    have hnotdisj : ¬ Disjoint C.supp (B : Set V) := fun hd ↦ hCnI ⟨hCA, hd⟩
    rw [Set.not_disjoint_iff] at hnotdisj
    obtain ⟨b, hbC, hbB⟩ := hnotdisj
    exact ⟨b, hbB, hbC⟩
  calc
    (kClusterActiveComponents G W k r s \
          {C ∈ kClusterActiveComponents G W k r s | Disjoint C.supp (B : Set V)}).ncard ≤
        ((standardSublevel G W s).connectedComponentMk '' (B : Set V)).ncard :=
      Set.ncard_le_ncard hsub (Set.toFinite _)
    _ ≤ (B : Set V).ncard := Set.ncard_image_le (Set.toFinite _)
    _ = B.card := Set.ncard_coe_finset B

/-- **Vertex-Boundary Stability Lemma**: if `standardSublevel G₁ W₁ t` and
`standardSublevel G₂ W₂ t` agree on all edges incident to vertices outside `B` for `t ∈ {r, s}`,
then $|\beta_0^{r, s}(G_1^{(k)}) - \beta_0^{r, s}(G_2^{(k)})| \le |B|$. -/
theorem abs_kClusterPersistentBetti_sub_le_card_boundary (G₁ G₂ : SimpleGraph V)
    (W₁ W₂ : Sym2 V → ℝ≥0) (B : Finset V) (k : ℕ) {r s : ℝ≥0} (hrs : r ≤ s)
    (hagree : ∀ t ∈ ({r, s} : Set ℝ≥0), ∀ x y : V, x ∉ B →
      ((standardSublevel G₁ W₁ t).Adj x y ↔ (standardSublevel G₂ W₂ t).Adj x y)) :
    |(kClusterPersistentBetti G₁ W₁ k r s hrs : ℤ) -
      (kClusterPersistentBetti G₂ W₂ k r s hrs : ℤ)| ≤ (B.card : ℤ) := by
  have hagree_r : ∀ x y, x ∉ B →
      ((standardSublevel G₁ W₁ r).Adj x y ↔ (standardSublevel G₂ W₂ r).Adj x y) :=
    hagree r (Set.mem_insert _ _)
  have hagree_s : ∀ x y, x ∉ B →
      ((standardSublevel G₁ W₁ s).Adj x y ↔ (standardSublevel G₂ W₂ s).Adj x y) :=
    hagree s (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  let A₁ := kClusterActiveComponents G₁ W₁ k r s
  let A₂ := kClusterActiveComponents G₂ W₂ k r s
  let I₁ := {C ∈ A₁ | Disjoint C.supp (B : Set V)}
  let I₂ := {C ∈ A₂ | Disjoint C.supp (B : Set V)}
  have hI_eq : I₁.ncard = I₂.ncard := by
    rw [← Set.ncard_image_of_injective I₁ ConnectedComponent.supp_injective,
      ← Set.ncard_image_of_injective I₂ ConnectedComponent.supp_injective]
    congr 1
    exact Set.Subset.antisymm
      (interior_active_supp_subset hrs hagree_r hagree_s)
      (interior_active_supp_subset hrs (fun x y h ↦ (hagree_r x y h).symm)
        (fun x y h ↦ (hagree_s x y h).symm))
  have hE₁_le : (A₁ \ I₁).ncard ≤ B.card := ncard_boundary_active_le G₁ W₁ B k r s
  have hE₂_le : (A₂ \ I₂).ncard ≤ B.card := ncard_boundary_active_le G₂ W₂ B k r s
  have hA₁_split : A₁.ncard = I₁.ncard + (A₁ \ I₁).ncard := by
    rw [add_comm, ← Set.ncard_union_eq disjoint_sdiff_self_left (Set.toFinite _) (Set.toFinite _),
      Set.sdiff_union_of_subset (show I₁ ⊆ A₁ from fun _ h ↦ h.1)]
  have hA₂_split : A₂.ncard = I₂.ncard + (A₂ \ I₂).ncard := by
    rw [add_comm, ← Set.ncard_union_eq disjoint_sdiff_self_left (Set.toFinite _) (Set.toFinite _),
      Set.sdiff_union_of_subset (show I₂ ⊆ A₂ from fun _ h ↦ h.1)]
  rw [kClusterPersistentBetti_eq_ncard_activeComponents,
    kClusterPersistentBetti_eq_ncard_activeComponents]
  change |(A₁.ncard : ℤ) - (A₂.ncard : ℤ)| ≤ (B.card : ℤ)
  rw [hA₁_split, hA₂_split, hI_eq, abs_le]
  omega

end Stability

end Papers.arxiv_2310_00350
