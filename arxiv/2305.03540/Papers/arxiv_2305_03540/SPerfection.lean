module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: G. Ravindra, Sanghita Ghosh, and
   Abraham V. M., "Odd sun-free Triangulated Graphs are $S$-perfect", arXiv:2305.03540 (v1),
   https://arxiv.org/abs/2305.03540v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_03540.StarCovers

/-!
# $S$-Perfect, Minimal $S$-Imperfect, and Star-Perfect Graphs

Definitions and structural API for $S$-perfect graphs (`IsSPerfect`), minimal $S$-imperfect
graphs (`IsMinimalSImperfect`), induced star covers (`IsInducedStarCover`,
`inducedStarCoverNumber`), and star-perfect graphs (`IsStarPerfect`), including hereditary
closure, disjoint-union and connected-component characterizations, small-graph base cases,
minimal $S$-imperfect subgraphs, and the equivalence between star-perfection and $S$-perfection
on triangle-free graphs.

## Main declarations

- **$S$-perfect & minimal $S$-imperfect graphs**: `IsSPerfect`, `isSPerfect_iff_forall_set`,
  `IsSPerfect.induce`, `IsSPerfect.of_embedding`, `isSPerfect_sum_iff`,
  `isSPerfect_iff_forall_connectedComponent`, `isSPerfect_of_card_le_three`,
  `IsMinimalSImperfect`, `IsMinimalSImperfect.connected`, `IsMinimalSImperfect.four_le_card`,
  `exists_induce_isMinimalSImperfect_of_not_isSPerfect`.
- **Induced stars & star-perfect graphs**: `IsInducedStarCover`, `inducedStarCoverNumber`,
  `IsStarPerfect`, `IsStarPerfect.isSPerfect`,
  `isStarPerfect_iff_isSPerfect_of_cliqueFree_three`.

## Source correspondence

`main.tex` (`arXiv:2305.03540v1`), Section 1 (lines 95–103, 127).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2305_03540

open SimpleGraph

/-! ### 1. $S$-Perfect and Minimal $S$-Imperfect Graphs -/

section SPerfection

variable {V W : Type*}

/-- A graph `G` is **$S$-perfect** if every finite induced subgraph $H$ satisfies
$\theta_S(H) = \alpha_S(H)$. -/
def IsSPerfect (G : SimpleGraph V) : Prop :=
  ∀ S : Finset V, (G.induce (S : Set V)).dominationNumber = sIndepNumber (G.induce (S : Set V))

lemma isSPerfect_def (G : SimpleGraph V) :
    IsSPerfect G =
      ∀ S : Finset V,
        (G.induce (S : Set V)).dominationNumber = sIndepNumber (G.induce (S : Set V)) := rfl

lemma isSPerfect_iff (G : SimpleGraph V) :
    IsSPerfect G ↔
      ∀ S : Finset V,
        (G.induce (S : Set V)).dominationNumber = sIndepNumber (G.induce (S : Set V)) := Iff.rfl

/-- A graph `G` is $S$-perfect iff every finite induced subgraph `G.induce S` has
$\gamma = \alpha_S$. -/
theorem isSPerfect_iff_forall_set (G : SimpleGraph V) :
    IsSPerfect G ↔
      ∀ (S : Set V) [Fintype S], (G.induce S).dominationNumber = sIndepNumber (G.induce S) := by
  refine ⟨fun h S _ ↦ ?_, fun h S ↦ h (S : Set V)⟩; classical
  let iso : G.induce S ≃g G.induce (S.toFinset : Set V) :=
    (Iso.refl : G ≃g G).induce (by rw [Set.coe_toFinset]; exact Set.bijOn_id S)
  rw [iso.dominationNumber_eq, iso_sIndepNumber_eq iso]; exact h S.toFinset

theorem IsSPerfect.dominationNumber_eq_sIndepNumber [Fintype V] {G : SimpleGraph V}
    (hG : IsSPerfect G) : G.dominationNumber = sIndepNumber G := by
  have hiso : G ≃g G.induce (Finset.univ : Finset V) := by
    rw [Finset.coe_univ]; exact G.induceUnivIso.symm
  rw [hiso.dominationNumber_eq, iso_sIndepNumber_eq hiso]; exact hG Finset.univ

/-- Pulling back along an induced graph embedding preserves $S$-perfection. -/
theorem IsSPerfect.of_embedding {G : SimpleGraph V} {H : SimpleGraph W}
    (hH : IsSPerfect H) (f : G ↪g H) : IsSPerfect G := by
  intro S; let emb : G.induce (S : Set V) ↪g H := f.comp (Embedding.induce (S : Set V))
  have himg : Set.range emb = (S.map f.toEmbedding : Finset W) := by ext y; simp [emb]
  let iso : G.induce (S : Set V) ≃g H.induce ((S.map f.toEmbedding : Finset W) : Set W) :=
    himg ▸ emb.isoInduceRange
  rw [iso.dominationNumber_eq, iso_sIndepNumber_eq iso]; exact hH (S.map f.toEmbedding)

/-- $S$-perfection is hereditary: every induced subgraph of an $S$-perfect graph is $S$-perfect. -/
theorem IsSPerfect.induce {G : SimpleGraph V} (hG : IsSPerfect G) (S : Set V) :
    IsSPerfect (G.induce S) := hG.of_embedding (Embedding.induce S)

theorem IsSPerfect.deleteVertex {G : SimpleGraph V} (hG : IsSPerfect G) (v : V) :
    IsSPerfect (G.deleteVertex v) := hG.induce {w : V | w ≠ v}

theorem iso_isSPerfect_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    IsSPerfect G ↔ IsSPerfect H :=
  ⟨fun h ↦ h.of_embedding e.symm.toEmbedding, fun h ↦ h.of_embedding e.toEmbedding⟩

private def induceSumIso (G : SimpleGraph V) (H : SimpleGraph W) (S : Finset (V ⊕ W)) :
    (G ⊕g H).induce (S : Set (V ⊕ W)) ≃g
      (G.induce (S.toLeft : Set V)) ⊕g (H.induce (S.toRight : Set W)) where
  toFun | ⟨.inl v, hv⟩ => .inl ⟨v, Finset.mem_toLeft.mpr hv⟩
        | ⟨.inr w, hw⟩ => .inr ⟨w, Finset.mem_toRight.mpr hw⟩
  invFun | .inl v => ⟨.inl v.1, Finset.mem_toLeft.mp v.2⟩
         | .inr w => ⟨.inr w.1, Finset.mem_toRight.mp w.2⟩
  left_inv | ⟨.inl _, _⟩ => rfl | ⟨.inr _, _⟩ => rfl
  right_inv | .inl _ => rfl | .inr _ => rfl
  map_rel_iff' := by rintro ⟨a | a, _⟩ ⟨b | b, _⟩ <;> simp

/-- A binary disjoint sum `G ⊕g H` is $S$-perfect iff both `G` and `H` are $S$-perfect. -/
theorem isSPerfect_sum_iff {G : SimpleGraph V} {H : SimpleGraph W} :
    IsSPerfect (G ⊕g H) ↔ IsSPerfect G ∧ IsSPerfect H := by
  refine ⟨fun h ↦ ⟨h.of_embedding Embedding.sumInl, h.of_embedding Embedding.sumInr⟩,
    fun ⟨hG, hH⟩ S ↦ ?_⟩
  let iso := induceSumIso G H S
  rw [iso.dominationNumber_eq, iso_sIndepNumber_eq iso, dominationNumber_sum, sIndepNumber_sum,
    hG S.toLeft, hH S.toRight]

private def induceSigmaIso {ι : Type*} [DecidableEq ι] {W : ι → Type*}
    (G : ∀ i, SimpleGraph (W i)) (S : Finset (Σ i, W i)) :
    (sigmaGraph G).induce (S : Set (Σ i, W i)) ≃g
      sigmaGraph (fun i : S.image Sigma.fst ↦
        (G i.1).induce ((S.preimage (Sigma.mk i.1) sigma_mk_injective.injOn : Finset (W i.1)) :
          Set (W i.1))) where
  toFun x := ⟨⟨x.1.1, Finset.mem_image_of_mem _ x.2⟩, ⟨x.1.2, Finset.mem_preimage.mpr x.2⟩⟩
  invFun y := ⟨⟨y.1.1, y.2.1⟩, Finset.mem_preimage.mp y.2.2⟩
  left_inv x := Subtype.ext (by cases x.1; rfl)
  right_inv y := by rcases y with ⟨⟨i, hi⟩, ⟨w, hw⟩⟩; rfl
  map_rel_iff' := by
    rintro ⟨⟨i, u⟩, hu⟩ ⟨⟨j, v⟩, hv⟩; simp only [induce_adj, sigmaGraph_adj_mk]
    exact ⟨fun ⟨h, hadj⟩ ↦ by obtain rfl : i = j := congrArg Subtype.val h; exact ⟨rfl, hadj⟩,
      fun ⟨h, hadj⟩ ↦ by obtain rfl : i = j := h; exact ⟨rfl, hadj⟩⟩

/-- An indexed disjoint union `sigmaGraph G` is $S$-perfect iff every summand is $S$-perfect. -/
theorem isSPerfect_sigmaGraph_iff {ι : Type*} {W : ι → Type*} (G : ∀ i, SimpleGraph (W i)) :
    IsSPerfect (sigmaGraph G) ↔ ∀ i, IsSPerfect (G i) := by
  refine ⟨fun h i ↦ h.of_embedding ⟨⟨Sigma.mk i, sigma_mk_injective⟩, by simp⟩, fun h S ↦ ?_⟩
  classical
  let iso := induceSigmaIso G S
  rw [iso.dominationNumber_eq, iso_sIndepNumber_eq iso, dominationNumber_sigmaGraph,
    sIndepNumber_sigmaGraph]
  exact Finset.sum_congr rfl fun i _ ↦ h i.1 _

/-- A graph `G` is $S$-perfect iff every connected component is $S$-perfect. -/
theorem isSPerfect_iff_forall_connectedComponent (G : SimpleGraph V) :
    IsSPerfect G ↔ ∀ c : G.ConnectedComponent, IsSPerfect (G.induce c.supp) := by
  rw [iso_isSPerfect_iff G.connectedComponentSigmaIso, isSPerfect_sigmaGraph_iff]; rfl

@[simp] theorem isSPerfect_bot (V : Type*) : IsSPerfect (⊥ : SimpleGraph V) := fun S ↦ by
  rw [induce_bot, dominationNumber_bot, sIndepNumber_bot]

@[simp] theorem isSPerfect_top (V : Type*) : IsSPerfect (⊤ : SimpleGraph V) := fun S ↦ by
  rw [induce_top]; rcases S.eq_empty_or_nonempty with rfl | hne
  · simp
  · have : Nonempty (↥(S : Set V)) := hne.coe_sort; rw [dominationNumber_top, sIndepNumber_top]

private lemma dominationNumber_eq_sIndepNumber_of_card_le_three [Fintype W]
    (H : SimpleGraph W) (hcard : Fintype.card W ≤ 3) : H.dominationNumber = sIndepNumber H := by
  classical
  refine dominationNumber_eq_sIndepNumber_of_le ?_
  by_cases hEmpty : IsEmpty W
  · simp
  rw [not_isEmpty_iff] at hEmpty
  by_cases huniv : ∃ c : W, ∀ w : W, w ≠ c → H.Adj c w
  · obtain ⟨c, hc⟩ := huniv
    exact ((H.dominationNumber_le_of_isDominatingSet (S := {c}) fun u hu ↦
      ⟨c, Finset.mem_singleton_self c, (hc u (by simpa using hu)).symm⟩).trans_eq
      (Finset.card_singleton c)).trans (one_le_sIndepNumber_of_nonempty H)
  · push Not at huniv
    by_cases hbot : H = ⊥
    · subst hbot; rw [dominationNumber_bot, sIndepNumber_bot]
    · obtain ⟨a, b, hab⟩ := ne_bot_iff_exists_adj.mp hbot
      obtain ⟨c, hca, hnac⟩ := huniv a
      have hcb : c ≠ b := fun h ↦ hnac (h ▸ hab)
      have hw3 : ∀ w : W, w = a ∨ w = b ∨ w = c := fun w ↦ by
        by_contra! hno; have h4 := ({w, a, b, c} : Finset W).card_le_univ
        rw [Finset.card_insert_of_notMem (by simp [hno.1, hno.2.1, hno.2.2]),
          Finset.card_insert_of_notMem (by simp [hab.ne, hca.symm]),
          Finset.card_pair hcb.symm] at h4; omega
      have hdom2 : H.dominationNumber ≤ 2 :=
        (H.dominationNumber_le_of_isDominatingSet (S := {a, c}) fun u hu ↦ by
          rcases hw3 u with rfl | rfl | rfl
          · exact (hu (by simp)).elim
          · exact ⟨a, by simp, hab.symm⟩
          · exact (hu (by simp)).elim).trans Finset.card_le_two
      have hdisj : Disjoint (H.closedNeighborSet a) (H.closedNeighborSet c) :=
        Set.disjoint_left.mpr fun z hza hzc ↦ by
          rcases (H.mem_closedNeighborSet a z).mp hza with rfl | haz <;>
            rcases (H.mem_closedNeighborSet c z).mp hzc with rfl | hcz
          · exact hca rfl
          · exact hnac hcz.symm
          · exact hnac haz
          · rcases hw3 z with hza' | hzb | hzc'
            · exact hnac (hza' ▸ hcz.symm)
            · obtain ⟨w, hwb, hnw⟩ := huniv b
              rcases hw3 w with rfl | rfl | rfl
              · exact hnw hab.symm
              · exact hwb rfl
              · exact hnw (hzb ▸ hcz.symm)
            · exact hnac (hzc' ▸ haz)
      have hind2 : 2 ≤ sIndepNumber H :=
        (Finset.card_pair hca.symm) ▸ card_le_sIndepNumber_of_isSIndepSet (G := H) (T := {a, c})
          fun u hu v hv huv ↦ by
            simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
              Set.mem_singleton_iff] at hu hv
            rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;>
              first | exact absurd rfl huv | exact hdisj | exact hdisj.symm
      exact hdom2.trans hind2

/-- Every graph on at most `3` vertices is $S$-perfect. -/
theorem isSPerfect_of_card_le_three [Fintype V] {G : SimpleGraph V} (h : Fintype.card V ≤ 3) :
    IsSPerfect G := fun S ↦ by
  apply dominationNumber_eq_sIndepNumber_of_card_le_three; simpa using S.card_le_univ.trans h

/-- A finite graph `G` is **minimal $S$-imperfect** if $\theta_S(G) \ne \alpha_S(G)$ and every
proper vertex-deleted subgraph $G - v$ is $S$-perfect. -/
def IsMinimalSImperfect [Fintype V] (G : SimpleGraph V) : Prop :=
  G.dominationNumber ≠ sIndepNumber G ∧ ∀ v : V, IsSPerfect (G.deleteVertex v)

lemma isMinimalSImperfect_def [Fintype V] (G : SimpleGraph V) :
    IsMinimalSImperfect G =
      (G.dominationNumber ≠ sIndepNumber G ∧ ∀ v : V, IsSPerfect (G.deleteVertex v)) := rfl

-- `@[simp]` omitted on `isMinimalSImperfect_iff` so `ne_eq` keeps `simpNF`.
@[grind =] lemma isMinimalSImperfect_iff [Fintype V] (G : SimpleGraph V) :
    IsMinimalSImperfect G ↔
      G.dominationNumber ≠ sIndepNumber G ∧ ∀ v : V, IsSPerfect (G.deleteVertex v) := Iff.rfl

theorem IsMinimalSImperfect.not_isSPerfect [Fintype V] {G : SimpleGraph V}
    (h : IsMinimalSImperfect G) : ¬ IsSPerfect G := fun hP ↦ h.1 hP.dominationNumber_eq_sIndepNumber

theorem IsMinimalSImperfect.sIndepNumber_lt_dominationNumber [Fintype V] {G : SimpleGraph V}
    (h : IsMinimalSImperfect G) : sIndepNumber G < G.dominationNumber :=
  Nat.lt_of_le_of_ne (sIndepNumber_le_dominationNumber G) h.1.symm

/-- Every minimal $S$-imperfect graph is connected. -/
theorem IsMinimalSImperfect.connected [Fintype V] {G : SimpleGraph V}
    (h : IsMinimalSImperfect G) : G.Connected := by
  have hne : Nonempty V := by_contra fun hEmpty ↦ by
    rw [not_nonempty_iff] at hEmpty; exact h.1 (by simp)
  by_contra hnot
  have hpre : ¬ G.Preconnected := fun hp ↦ hnot ⟨hp⟩
  rw [Preconnected] at hpre; push Not at hpre
  obtain ⟨u, v, huv⟩ := hpre
  refine h.not_isSPerfect ((isSPerfect_iff_forall_connectedComponent G).mpr fun c ↦ ?_)
  have hex : ∃ w : V, w ∉ c.supp := by
    by_cases hu : u ∈ c.supp
    · exact ⟨v, fun hv ↦ huv (ConnectedComponent.exact (hu.trans hv.symm))⟩
    · exact ⟨u, hu⟩
  obtain ⟨w, hw⟩ := hex
  exact (h.2 w).of_embedding (G.induceHomOfLE fun z hz hzw ↦ hw (hzw ▸ hz))

/-- Every minimal $S$-imperfect graph has at least `4` vertices. -/
theorem IsMinimalSImperfect.four_le_card [Fintype V] {G : SimpleGraph V}
    (h : IsMinimalSImperfect G) : 4 ≤ Fintype.card V := by
  by_contra! hlt; exact h.not_isSPerfect (isSPerfect_of_card_le_three (Nat.le_of_lt_succ hlt))

/-- Every non-$S$-perfect graph contains a minimal $S$-imperfect induced subgraph. -/
theorem exists_induce_isMinimalSImperfect_of_not_isSPerfect {G : SimpleGraph V}
    (h : ¬ IsSPerfect G) : ∃ S : Finset V, IsMinimalSImperfect (G.induce (S : Set V)) := by
  classical
  have hS0 : ∃ S₀ : Finset V,
      (G.induce (S₀ : Set V)).dominationNumber ≠ sIndepNumber (G.induce (S₀ : Set V)) := by
    by_contra! hall; exact h hall
  obtain ⟨S₀, hS₀⟩ := hS0
  let bad : Finset (Finset V) := S₀.powerset.filter fun S : Finset V ↦
    (G.induce (S : Set V)).dominationNumber ≠ sIndepNumber (G.induce (S : Set V))
  obtain ⟨S, hS_mem, hS_min⟩ := bad.exists_min_image Finset.card
    ⟨S₀, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr le_rfl, hS₀⟩⟩
  obtain ⟨hS_pow, hS_ne⟩ := Finset.mem_filter.mp hS_mem
  have hSS₀ : S ⊆ S₀ := Finset.mem_powerset.mp hS_pow
  refine ⟨S, hS_ne, fun v T ↦ ?_⟩
  let T' : Finset V := T.map ⟨fun x ↦ x.1.1, fun x y hxy ↦ Subtype.ext (Subtype.ext hxy)⟩
  have hT'_sub : T' ⊆ S := fun x hx ↦ let ⟨y, _, hy⟩ := Finset.mem_map.mp hx; hy ▸ y.1.2
  have hv_notMem : v.1 ∉ T' := fun hv ↦ let ⟨y, _, hy⟩ := Finset.mem_map.mp hv; y.2 (Subtype.ext hy)
  have hT'_eq :
      (G.induce (T' : Set V)).dominationNumber = sIndepNumber (G.induce (T' : Set V)) := by
    by_contra hne
    exact Nat.not_lt_of_ge (hS_min T' (Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (hT'_sub.trans hSS₀), hne⟩))
      (Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
        ⟨hT'_sub, fun heq ↦ hv_notMem (by rw [heq]; exact v.2)⟩))
  let iso : ((G.induce (S : Set V)).deleteVertex v).induce (T : Set _) ≃g
      G.induce (T' : Set V) :=
    { toFun := fun x ↦ ⟨x.1.1.1, Finset.mem_map_of_mem _ x.2⟩
      invFun := fun y ↦
        ⟨⟨⟨y.1, hT'_sub y.2⟩, fun hv ↦ hv_notMem (congrArg Subtype.val hv ▸ y.2)⟩, by
          obtain ⟨z, hzT, hzy⟩ := Finset.mem_map.mp y.2
          exact (Subtype.ext (Subtype.ext hzy) :
            z = ⟨⟨y.1, hT'_sub y.2⟩, fun hv ↦ hv_notMem (congrArg Subtype.val hv ▸ y.2)⟩) ▸ hzT⟩
      left_inv := fun _ ↦ Subtype.ext (Subtype.ext (Subtype.ext rfl))
      right_inv := fun _ ↦ Subtype.ext rfl
      map_rel_iff' := by simp [deleteVertex_adj] }
  rw [iso.dominationNumber_eq, iso_sIndepNumber_eq iso]; exact hT'_eq

theorem iso_isMinimalSImperfect_iff [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) : IsMinimalSImperfect G ↔ IsMinimalSImperfect H := by
  rw [isMinimalSImperfect_iff, isMinimalSImperfect_iff,
    e.dominationNumber_eq, iso_sIndepNumber_eq e]
  refine and_congr_right fun _ ↦ ⟨fun h w ↦ ?_, fun h v ↦ ?_⟩
  · have h1 := (iso_isSPerfect_iff (e.deleteVertex (e.symm w))).mp (h (e.symm w))
    rwa [e.apply_symm_apply w] at h1
  · exact (iso_isSPerfect_iff (e.deleteVertex v)).mpr (h (e v))

end SPerfection

/-! ### 2. Induced Star Covers and Star-Perfect Graphs -/

section StarPerfection

variable {V W : Type*}

/-- A finite family `ℱ : Finset (Finset V)` is an **induced star cover** of `G` if every
`P ∈ ℱ` induces a star graph `G[P]` (allowing $K_1$ and $K_2$) and every vertex lies in some `P`. -/
def IsInducedStarCover (G : SimpleGraph V) (ℱ : Finset (Finset V)) : Prop :=
  (∀ P ∈ ℱ, (G.induce (P : Set V)).IsStar) ∧ ∀ v : V, ∃ P ∈ ℱ, v ∈ P

lemma isInducedStarCover_def (G : SimpleGraph V) (ℱ : Finset (Finset V)) :
    IsInducedStarCover G ℱ =
      ((∀ P ∈ ℱ, (G.induce (P : Set V)).IsStar) ∧ ∀ v : V, ∃ P ∈ ℱ, v ∈ P) := rfl

-- `@[simp]` omitted on `isInducedStarCover_iff` so `isInducedStarCover_empty_iff` stays `simpNF`.
@[grind =] lemma isInducedStarCover_iff (G : SimpleGraph V) (ℱ : Finset (Finset V)) :
    IsInducedStarCover G ℱ ↔
      (∀ P ∈ ℱ, (G.induce (P : Set V)).IsStar) ∧ ∀ v : V, ∃ P ∈ ℱ, v ∈ P := Iff.rfl

lemma IsInducedStarCover.isStar_induce {G : SimpleGraph V} {ℱ : Finset (Finset V)}
    (hℱ : IsInducedStarCover G ℱ) {P : Finset V} (hP : P ∈ ℱ) :
    (G.induce (P : Set V)).IsStar := hℱ.1 P hP

lemma IsInducedStarCover.exists_mem {G : SimpleGraph V} {ℱ : Finset (Finset V)}
    (hℱ : IsInducedStarCover G ℱ) (v : V) : ∃ P ∈ ℱ, v ∈ P := hℱ.2 v

@[simp] lemma isInducedStarCover_empty_iff (G : SimpleGraph V) :
    IsInducedStarCover G ∅ ↔ IsEmpty V := by simp [isInducedStarCover_iff, isEmpty_iff]

/-- Every finite graph admits an induced star cover by singleton stars `{v}`. -/
theorem exists_isInducedStarCover_finite [Fintype V] (G : SimpleGraph V) :
    ∃ ℱ : Finset (Finset V), IsInducedStarCover G ℱ ∧ ℱ.card ≤ Fintype.card V := by
  classical
  refine ⟨Finset.univ.image (fun v : V ↦ ({v} : Finset V)), ⟨fun P hP ↦ ?_, fun v ↦ ?_⟩,
    Finset.card_image_le.trans_eq Finset.card_univ⟩
  · obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hP; rw [Finset.coe_singleton]
    exact ⟨IsTree.of_subsingleton, ⟨v, rfl⟩, fun w hw ↦ (hw (Subsingleton.elim w _)).elim⟩
  · exact ⟨{v}, Finset.mem_image_of_mem _ (Finset.mem_univ v), Finset.mem_singleton_self v⟩

/-- The **induced star covering number** $\theta_{\mathrm{star}}(G)$ of a finite graph `G`:
the minimum cardinality of an induced star cover of `G`. -/
noncomputable def inducedStarCoverNumber [Fintype V] (G : SimpleGraph V) : ℕ :=
  sInf { k | k ≤ Fintype.card V ∧ ∃ ℱ : Finset (Finset V), IsInducedStarCover G ℱ ∧ ℱ.card = k }

lemma inducedStarCoverNumber_def [Fintype V] (G : SimpleGraph V) :
    inducedStarCoverNumber G =
      sInf { k | ∃ ℱ : Finset (Finset V), IsInducedStarCover G ℱ ∧ ℱ.card = k } := by
  rw [inducedStarCoverNumber]
  obtain ⟨ℱ₀, hℱ₀, hle₀⟩ := exists_isInducedStarCover_finite G
  let s : Set ℕ := { k | ∃ ℱ : Finset (Finset V), IsInducedStarCover G ℱ ∧ ℱ.card = k }
  refine le_antisymm (Nat.sInf_le (Set.mem_ofPred_eq.mpr
    ⟨(Nat.sInf_le (s := s) ⟨ℱ₀, hℱ₀, rfl⟩).trans hle₀,
      Nat.sInf_mem (s := s) ⟨ℱ₀.card, ℱ₀, hℱ₀, rfl⟩⟩))
    (le_csInf ⟨ℱ₀.card, hle₀, ℱ₀, hℱ₀, rfl⟩ fun _ hk ↦ Nat.sInf_le hk.2)

/-- Every finite graph admits an induced star cover achieving `inducedStarCoverNumber G`. -/
theorem exists_isInducedStarCover_card_eq_inducedStarCoverNumber [Fintype V] (G : SimpleGraph V) :
    ∃ ℱ : Finset (Finset V), IsInducedStarCover G ℱ ∧ ℱ.card = inducedStarCoverNumber G := by
  rw [inducedStarCoverNumber_def]
  exact Nat.sInf_mem
    (s := { k | ∃ ℱ : Finset (Finset V), IsInducedStarCover G ℱ ∧ ℱ.card = k })
    (let ⟨ℱ, hℱ, _⟩ := exists_isInducedStarCover_finite G; ⟨ℱ.card, ℱ, hℱ, rfl⟩)

lemma inducedStarCoverNumber_le_of_isInducedStarCover [Fintype V] {G : SimpleGraph V}
    {ℱ : Finset (Finset V)} (hℱ : IsInducedStarCover G ℱ) : inducedStarCoverNumber G ≤ ℱ.card := by
  rw [inducedStarCoverNumber_def]; exact Nat.sInf_le ⟨ℱ, hℱ, rfl⟩

lemma inducedStarCoverNumber_le_card [Fintype V] (G : SimpleGraph V) :
    inducedStarCoverNumber G ≤ Fintype.card V :=
  let ⟨_, hℱ, hle⟩ := exists_isInducedStarCover_finite G
  (inducedStarCoverNumber_le_of_isInducedStarCover hℱ).trans hle

/-- Every induced star cover yields a dominating set of at most the same cardinality. -/
theorem exists_isDominatingSet_of_isInducedStarCover {G : SimpleGraph V}
    {ℱ : Finset (Finset V)} (hℱ : IsInducedStarCover G ℱ) :
    ∃ D : Finset V, G.IsDominatingSet (D : Set V) ∧ D.card ≤ ℱ.card := by
  classical
  choose center hcenter using fun P : { P : Finset V // P ∈ ℱ } ↦
    isStar_iff_exists_center_adj_iff.mp (hℱ.isStar_induce P.2)
  let D : Finset V := ℱ.attach.image (fun P ↦ (center P).1)
  refine ⟨D, fun u hu ↦ ?_, Finset.card_image_le.trans_eq ℱ.card_attach⟩
  obtain ⟨P, hPℱ, huP⟩ := hℱ.exists_mem u
  have hne : (⟨u, huP⟩ : ↥(P : Set V)) ≠ center ⟨P, hPℱ⟩ := fun heq ↦
    hu (Finset.mem_image.mpr ⟨⟨P, hPℱ⟩, Finset.mem_attach _ _, congrArg Subtype.val heq.symm⟩)
  exact ⟨(center ⟨P, hPℱ⟩).1, Finset.mem_image_of_mem _ (Finset.mem_attach _ ⟨P, hPℱ⟩),
    (hcenter ⟨P, hPℱ⟩ ⟨u, huP⟩ (center ⟨P, hPℱ⟩)).mpr ⟨hne, Or.inr rfl⟩⟩

/-- For every finite graph `G`, $\theta_S(G) \le \theta_{\mathrm{star}}(G)$. -/
theorem dominationNumber_le_inducedStarCoverNumber [Fintype V] (G : SimpleGraph V) :
    G.dominationNumber ≤ inducedStarCoverNumber G := by
  obtain ⟨ℱ, hℱ, hcard⟩ := exists_isInducedStarCover_card_eq_inducedStarCoverNumber G
  obtain ⟨D, hD, hle⟩ := exists_isDominatingSet_of_isInducedStarCover hℱ
  exact (G.dominationNumber_le_of_isDominatingSet hD).trans (hle.trans_eq hcard)

/-- For every finite graph `G`, $\alpha_S(G) \le \theta_{\mathrm{star}}(G)$. -/
theorem sIndepNumber_le_inducedStarCoverNumber [Fintype V] (G : SimpleGraph V) :
    sIndepNumber G ≤ inducedStarCoverNumber G :=
  (sIndepNumber_le_dominationNumber G).trans (dominationNumber_le_inducedStarCoverNumber G)

private lemma iso_isStar_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    G.IsStar ↔ H.IsStar := by
  rw [isStar_iff_exists_center_adj_iff, isStar_iff_exists_center_adj_iff]
  refine ⟨fun ⟨c, hc⟩ ↦ ⟨e c, fun u v ↦ ?_⟩, fun ⟨c, hc⟩ ↦ ⟨e.symm c, fun u v ↦ ?_⟩⟩
  · simpa [e.apply_symm_apply, e.symm_apply_eq, e.injective.eq_iff, ← e.symm.map_adj_iff] using
      hc (e.symm u) (e.symm v)
  · simpa [e.injective.eq_iff, e.eq_symm_apply, e.map_adj_iff] using hc (e u) (e v)

lemma iso_isInducedStarCover_map_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (ℱ : Finset (Finset V)) :
    IsInducedStarCover H (ℱ.map (Finset.mapEmbedding e.toEquiv.toEmbedding).toEmbedding) ↔
      IsInducedStarCover G ℱ := by
  have hiso : ∀ P : Finset V,
      G.induce (P : Set V) ≃g H.induce ((P.map e.toEquiv.toEmbedding : Finset W) : Set W) :=
    fun P ↦ e.induce (by rw [Finset.coe_map]; exact Set.InjOn.bijOn_image e.injective.injOn)
  simp only [isInducedStarCover_iff, Finset.mem_map, RelEmbedding.coe_toEmbedding,
    Finset.mapEmbedding_apply]
  refine ⟨fun ⟨hS, hC⟩ ↦ ⟨fun P hP ↦ (iso_isStar_iff (hiso P)).mpr (hS _ ⟨P, hP, rfl⟩),
      fun v ↦ ?_⟩,
    fun ⟨hS, hC⟩ ↦ ⟨fun Q ⟨P, hP, hQ⟩ ↦ hQ ▸ (iso_isStar_iff (hiso P)).mp (hS P hP),
      fun w ↦ ?_⟩⟩
  · obtain ⟨Q, ⟨P, hP, rfl⟩, hv⟩ := hC (e v)
    exact ⟨P, hP, let ⟨x, hxP, hxe⟩ := Finset.mem_map.mp hv; e.injective hxe ▸ hxP⟩
  · obtain ⟨P, hP, hw⟩ := hC (e.symm w)
    exact ⟨P.map e.toEquiv.toEmbedding, ⟨P, hP, rfl⟩,
      Finset.mem_map.mpr ⟨e.symm w, hw, e.apply_symm_apply w⟩⟩

lemma iso_inducedStarCoverNumber_eq [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) :
    inducedStarCoverNumber G = inducedStarCoverNumber H := by
  refine le_antisymm ?_ ?_
  · obtain ⟨ℱ, hℱ, hcard⟩ := exists_isInducedStarCover_card_eq_inducedStarCoverNumber H
    exact (inducedStarCoverNumber_le_of_isInducedStarCover
      ((iso_isInducedStarCover_map_iff e.symm ℱ).mpr hℱ)).trans_eq ((Finset.card_map _).trans hcard)
  · obtain ⟨ℱ, hℱ, hcard⟩ := exists_isInducedStarCover_card_eq_inducedStarCoverNumber G
    exact (inducedStarCoverNumber_le_of_isInducedStarCover
      ((iso_isInducedStarCover_map_iff e ℱ).mpr hℱ)).trans_eq ((Finset.card_map _).trans hcard)

@[simp] lemma inducedStarCoverNumber_of_isEmpty [Fintype V] [IsEmpty V] (G : SimpleGraph V) :
    inducedStarCoverNumber G = 0 :=
  Nat.eq_zero_of_le_zero ((inducedStarCoverNumber_le_card G).trans_eq Fintype.card_eq_zero)

lemma one_le_inducedStarCoverNumber_of_nonempty [Fintype V] [Nonempty V] (G : SimpleGraph V) :
    1 ≤ inducedStarCoverNumber G :=
  G.one_le_dominationNumber_of_nonempty.trans (dominationNumber_le_inducedStarCoverNumber G)

/-- In a triangle-free (`CliqueFree 3`) finite graph, every star subgraph induces a star, so
$\theta_{\mathrm{star}}(G) = \theta_S(G)$. -/
theorem inducedStarCoverNumber_eq_dominationNumber_of_cliqueFree_three [Fintype V]
    {G : SimpleGraph V} (hcf : G.CliqueFree 3) :
    inducedStarCoverNumber G = G.dominationNumber := by
  classical
  refine le_antisymm ?_ (dominationNumber_le_inducedStarCoverNumber G)
  obtain ⟨ℱ, hℱ, hcard⟩ := exists_isStarCover_card_eq_dominationNumber G
  have hcov : IsInducedStarCover G (ℱ.image fun S ↦ S.verts.toFinset) := by
    refine ⟨fun P hP ↦ ?_, fun v ↦ ?_⟩
    · obtain ⟨S, hSℱ, rfl⟩ := Finset.mem_image.mp hP
      obtain ⟨c, hc, hadj⟩ := (Subgraph.isStar_iff_exists_center).mp (hℱ.isStar hSℱ)
      refine isStar_iff_exists_center_adj_iff.mpr ⟨⟨c, Set.mem_toFinset.mpr hc⟩, fun x y ↦ ?_⟩
      simp only [induce_adj, ne_eq]
      refine ⟨fun hxy ↦ ⟨fun heq ↦ hxy.ne (congrArg Subtype.val heq), by_contra fun hnc ↦ ?_⟩,
        fun ⟨hne, hxy⟩ ↦ ?_⟩
      · push Not at hnc
        have hcx : G.Adj c x.1 := S.adj_sub ((hadj c x.1).mpr
          ⟨hc, Set.mem_toFinset.mp x.2, fun h ↦ hnc.1 (Subtype.ext h.symm), Or.inl rfl⟩)
        have hcy : G.Adj c y.1 := S.adj_sub ((hadj c y.1).mpr
          ⟨hc, Set.mem_toFinset.mp y.2, fun h ↦ hnc.2 (Subtype.ext h.symm), Or.inl rfl⟩)
        exact hcf {c, x.1, y.1} (is3Clique_triple_iff.mpr ⟨hcx, hcy, hxy⟩)
      · exact S.adj_sub ((hadj x.1 y.1).mpr ⟨Set.mem_toFinset.mp x.2, Set.mem_toFinset.mp y.2,
          fun heq ↦ hne (Subtype.ext heq), hxy.imp (congrArg Subtype.val) (congrArg Subtype.val)⟩)
    · obtain ⟨S, hSℱ, hv⟩ := hℱ.exists_mem_verts v
      exact ⟨S.verts.toFinset, Finset.mem_image_of_mem _ hSℱ, Set.mem_toFinset.mpr hv⟩
  exact (inducedStarCoverNumber_le_of_isInducedStarCover hcov).trans
    (Finset.card_image_le.trans_eq hcard)

/-- A graph `G` is **star-perfect** if every finite induced subgraph $H$ satisfies
$\theta_{\mathrm{star}}(H) = \alpha_S(H)$. -/
def IsStarPerfect (G : SimpleGraph V) : Prop :=
  ∀ S : Finset V,
    inducedStarCoverNumber (G.induce (S : Set V)) = sIndepNumber (G.induce (S : Set V))

lemma isStarPerfect_def (G : SimpleGraph V) :
    IsStarPerfect G = ∀ S : Finset V,
      inducedStarCoverNumber (G.induce (S : Set V)) = sIndepNumber (G.induce (S : Set V)) := rfl

lemma isStarPerfect_iff (G : SimpleGraph V) :
    IsStarPerfect G ↔ ∀ S : Finset V,
      inducedStarCoverNumber (G.induce (S : Set V)) = sIndepNumber (G.induce (S : Set V)) := Iff.rfl

/-- Every star-perfect graph is $S$-perfect. -/
theorem IsStarPerfect.isSPerfect {G : SimpleGraph V} (h : IsStarPerfect G) : IsSPerfect G :=
  fun S ↦ le_antisymm
    ((dominationNumber_le_inducedStarCoverNumber (G.induce (S : Set V))).trans_eq (h S))
    (sIndepNumber_le_dominationNumber (G.induce (S : Set V)))

theorem IsStarPerfect.of_embedding {G : SimpleGraph V} {H : SimpleGraph W}
    (hH : IsStarPerfect H) (f : G ↪g H) : IsStarPerfect G := by
  intro S; let emb : G.induce (S : Set V) ↪g H := f.comp (Embedding.induce (S : Set V))
  have himg : Set.range emb = (S.map f.toEmbedding : Finset W) := by ext y; simp [emb]
  let iso : G.induce (S : Set V) ≃g H.induce ((S.map f.toEmbedding : Finset W) : Set W) :=
    himg ▸ emb.isoInduceRange
  rw [iso_inducedStarCoverNumber_eq iso, iso_sIndepNumber_eq iso]; exact hH (S.map f.toEmbedding)

theorem IsStarPerfect.induce {G : SimpleGraph V} (hG : IsStarPerfect G) (S : Set V) :
    IsStarPerfect (G.induce S) := hG.of_embedding (Embedding.induce S)

theorem iso_isStarPerfect_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    IsStarPerfect G ↔ IsStarPerfect H :=
  ⟨fun h ↦ h.of_embedding e.symm.toEmbedding, fun h ↦ h.of_embedding e.toEmbedding⟩

/-- For a triangle-free (`CliqueFree 3`) graph, star-perfection is equivalent to $S$-perfection. -/
theorem isStarPerfect_iff_isSPerfect_of_cliqueFree_three {G : SimpleGraph V}
    (hcf : G.CliqueFree 3) : IsStarPerfect G ↔ IsSPerfect G := by
  refine ⟨IsStarPerfect.isSPerfect, fun hS S ↦ ?_⟩
  rw [inducedStarCoverNumber_eq_dominationNumber_of_cliqueFree_three
    ((G.cliqueFree_induce_iff (S : Set V) 3).mpr hcf.cliqueFreeOn)]; exact hS S

@[simp] theorem isStarPerfect_bot (V : Type*) : IsStarPerfect (⊥ : SimpleGraph V) :=
  (isStarPerfect_iff_isSPerfect_of_cliqueFree_three (cliqueFree_bot (by decide))).mpr
    (isSPerfect_bot V)

end StarPerfection

end Papers.arxiv_2305_03540
