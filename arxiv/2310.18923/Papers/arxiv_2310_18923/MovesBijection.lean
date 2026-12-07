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

public import Papers.arxiv_2310_18923.Moves

/-!
# Inverse Moves and Bijection Lemmas (Lemmas 3.1, 3.2, and 3.3)

Formalization of the inverse move constructions via `shift1`/`shift2` and the bijections of
Lemmas 3.1, 3.2(1), 3.2(2), and 3.3 in Section 3.1 of Bassino, Nicaud, and Weil, *Random
Generation of Subgroups of the Modular Group with a Fixed Isomorphism Type* (`arXiv:2310.18923`).
-/

namespace Papers.arxiv_2310_18923

public section

open Finset WeakLabeledGraph

/-! ### Local Helpers -/

private lemma natAdj_symm {a b : ℕ → Option ℕ} (ha : ∀ {u v}, a u = some v → a v = some u)
    {u v : ℕ} (h : NatAdj a b u v) : NatAdj a b v u := by
  rw [natAdj_iff] at h ⊢; rcases h with h | h | h
  exacts [Or.inl (ha h), Or.inr (Or.inr h), Or.inr (Or.inl h)]

private lemma rtg_a {a b : ℕ → Option ℕ} {u v : ℕ} (h : a u = some v) :
    Relation.ReflTransGen (NatAdj a b) u v :=
  Relation.ReflTransGen.single ((natAdj_iff a b u v).mpr (Or.inl h))

private lemma rtg_b {a b : ℕ → Option ℕ} {u v : ℕ} (h : b u = some v) :
    Relation.ReflTransGen (NatAdj a b) u v :=
  Relation.ReflTransGen.single ((natAdj_iff a b u v).mpr (Or.inr (Or.inl h)))

private lemma rtg_bi {a b : ℕ → Option ℕ} {u v : ℕ} (h : b v = some u) :
    Relation.ReflTransGen (NatAdj a b) u v :=
  Relation.ReflTransGen.single ((natAdj_iff a b u v).mpr (Or.inr (Or.inr h)))

private lemma conn_expand {a b a' b' : ℕ → Option ℕ} {V V' : Finset ℕ}
    (ha'_symm : ∀ {u v}, a' u = some v → a' v = some u)
    (hconn : ∀ u ∈ V, ∀ v ∈ V, Relation.ReflTransGen (NatAdj a b) u v)
    (hstep : ∀ {x y}, NatAdj a b x y → Relation.ReflTransGen (NatAdj a' b') x y)
    (hattach : ∀ u ∈ V', ∃ x ∈ V, Relation.ReflTransGen (NatAdj a' b') u x) :
    ∀ u ∈ V', ∀ v ∈ V', Relation.ReflTransGen (NatAdj a' b') u v := by
  have hsymm : ∀ {x y}, Relation.ReflTransGen (NatAdj a' b') x y →
      Relation.ReflTransGen (NatAdj a' b') y x := fun hp ↦ by
    induction hp with
    | refl => exact .refl
    | @tail _ _ _ hcd ih =>
      exact (Relation.ReflTransGen.single (natAdj_symm ha'_symm hcd)).trans ih
  have hlift : ∀ {x y}, Relation.ReflTransGen (NatAdj a b) x y →
      Relation.ReflTransGen (NatAdj a' b') x y := fun hp ↦ by
    induction hp with
    | refl => exact .refl
    | @tail _ _ _ hcd ih => exact ih.trans (hstep hcd)
  intro u hu v hv; rcases hattach u hu with ⟨x, hx, hux⟩; rcases hattach v hv with ⟨y, hy, hvy⟩
  exact (hux.trans (hlift (hconn x hx y hy))).trans (hsymm hvy)

private lemma isoB_no_in (Γ : WeakLabeledGraph) {u v : ℕ} (huv : Γ.bEdge u = some v)
    (hv : Γ.bEdge v = none) (x : ℕ) : Γ.bEdge x ≠ some u := fun hx ↦ by
  have := Γ.bEdge_tri hx huv; rw [hv] at this; simp at this

private lemma aEdge_ne {Γ : WeakLabeledGraph} {u z x y : ℕ}
    (hxy : Γ.aEdge x = some y) (huz : Γ.aEdge u = some z) (huy : u ≠ y) : z ≠ x :=
  fun h ↦ huy (Option.some.inj (hxy.symm.trans (Γ.aEdge_symm (h ▸ huz)))).symm

private lemma card2 {V : Finset ℕ} {a b : ℕ} (ha : a ∈ V) (hb : b ∈ V) (hab : a ≠ b) :
    2 ≤ V.card := by
  have h := card_le_card (show ({a, b} : Finset ℕ) ⊆ V from fun x hx ↦ by
    simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption)
  rwa [card_pair hab] at h

private lemma card3 {V : Finset ℕ} {a b c : ℕ} (ha : a ∈ V) (hb : b ∈ V) (hc : c ∈ V)
    (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a) : 3 ≤ V.card := by
  have h := card_le_card (show ({a, b, c} : Finset ℕ) ⊆ V from fun x hx ↦ by
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> assumption)
  rw [card_insert_of_notMem (by simp [hab, hca.symm]), card_pair hbc] at h; exact h

private lemma card4 {V : Finset ℕ} {a b c d : ℕ} (ha : a ∈ V) (hb : b ∈ V) (hc : c ∈ V)
    (hd : d ∈ V) (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d)
    (hcd : c ≠ d) : 4 ≤ V.card := by
  have h := card_le_card (show ({a, b, c, d} : Finset ℕ) ⊆ V from fun x hx ↦ by
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> assumption)
  rw [card_insert_of_notMem (by simp [hab, hac, had]),
    card_insert_of_notMem (by simp [hbc, hbd]), card_pair hcd] at h; exact h

private lemma ins_pos {S : Finset ℕ} {v : ℕ} (hv : 1 ≤ v) (hS : ∀ u ∈ S, 1 ≤ u) :
    ∀ u ∈ insert v S, 1 ≤ u := fun u hu ↦ by
  rcases mem_insert.mp hu with rfl | hu; exacts [hv, hS u hu]

private lemma k2_pos_isoA {Γ : WeakLabeledGraph} {u v : ℕ} (hu : u ∈ Γ.verts) (hv : v ∈ Γ.verts)
    (huv : u ≠ v) (ha : Γ.aEdge u = some v) : 1 ≤ Γ.combType.k₂ := by
  rw [combType_k₂]
  set S := Γ.verts.filter fun x ↦ (Γ.aEdge x).isSome ∧ Γ.aEdge x ≠ some x
  have huS : u ∈ S := mem_filter.mpr ⟨hu, by simp [ha], by simp [ha, huv.symm]⟩
  have hvS : v ∈ S :=
    mem_filter.mpr ⟨hv, by simp [Γ.aEdge_symm ha], by simp [Γ.aEdge_symm ha, huv]⟩
  have := card2 huS hvS huv; omega

private lemma card_cr {τ : CombType} (Γ : LabeledCRGraph τ) : Γ.1.verts.card = τ.n := by
  rw [← combType_n, Γ.2.2]

private lemma verts_cr {τ : CombType} (Γ : LabeledCRGraph τ) : Γ.1.verts = Icc 1 τ.n := by
  have h := Γ.2.1; rwa [isProperlyLabeled_iff, card_cr Γ] at h

private lemma sigma_cr_ext {τ : CombType} {β : Type} {P : LabeledCRGraph τ → β → Prop}
    {p₁ p₂ : Σ Γ : LabeledCRGraph τ, { b : β // P Γ b }}
    (hG : p₁.1.1 = p₂.1.1) (hb : p₁.2.1 = p₂.2.1) : p₁ = p₂ := by
  rcases p₁ with ⟨⟨G₁, hG₁⟩, b₁, hp₁⟩
  rcases p₂ with ⟨⟨G₂, hG₂⟩, b₂, hp₂⟩
  dsimp only at hG hb; subst hG; subst hb; rfl

private lemma bAddIso_ok {Δ' : WeakLabeledGraph} {s t : ℕ}
    (hs : s ∉ Δ'.verts) (ht : t ∉ Δ'.verts) (hst : s ≠ t) :
    let V' := insert s (insert t Δ'.verts)
    let b' : ℕ → Option ℕ := fun u ↦ if u = s then some t else if u = t then none else Δ'.bEdge u
    (∀ {u z}, b' u = some z → u ∈ V' ∧ z ∈ V') ∧
    (∀ {u₁ u₂ z}, b' u₁ = some z → b' u₂ = some z → u₁ = u₂) ∧
    (∀ {x y z}, b' x = some y → b' y = some z → b' z = some x) ∧
    (∀ u ∈ V', (b' u).isSome ∨ ∃ x ∈ V', b' x = some u) := by
  have hm : ∀ {x}, x ∈ Δ'.verts → x ≠ s ∧ x ≠ t := fun hx ↦
    ⟨fun h ↦ hs (h ▸ hx), fun h ↦ ht (h ▸ hx)⟩
  refine ⟨fun {u z} hu ↦ ?_, fun {u₁ u₂ z} h₁ h₂ ↦ ?_, fun {x y z} h₁ h₂ ↦ ?_, fun u hu ↦ ?_⟩
  · dsimp only at hu; split_ifs at hu with hus
    · cases hu; subst hus; exact ⟨mem_insert_self u _, mem_insert_of_mem (mem_insert_self t _)⟩
    · exact ⟨mem_insert_of_mem (mem_insert_of_mem (Δ'.bEdge_mem hu).1),
        mem_insert_of_mem (mem_insert_of_mem (Δ'.bEdge_mem hu).2)⟩
  · dsimp only at h₁ h₂; split_ifs at h₁ h₂ with h1s h2s
    · exact h1s.trans h2s.symm
    · cases h₁; exact absurd (Δ'.bEdge_mem h₂).2 ht
    · cases h₂; exact absurd (Δ'.bEdge_mem h₁).2 ht
    · exact Δ'.bEdge_inj h₁ h₂
  · dsimp only at h₁ h₂ ⊢; by_cases hxs : x = s
    · subst x; simp only [↓reduceIte] at h₁; have hy : y = t := (Option.some.inj h₁).symm
      subst y; simp [hst.symm] at h₂
    · by_cases hxt : x = t; · subst x; simp [hxs] at h₁
      · simp only [hxs, hxt, ↓reduceIte] at h₁
        have hy := hm (Δ'.bEdge_mem h₁).2; simp only [hy.1, hy.2, ↓reduceIte] at h₂
        have hz := hm (Δ'.bEdge_mem h₂).2; simp [hz.1, hz.2, Δ'.bEdge_tri h₁ h₂]
  · rcases mem_insert.mp hu with rfl | hu; · exact Or.inl (by simp)
    · rcases mem_insert.mp hu with rfl | hu; · exact Or.inr ⟨s, mem_insert_self s _, by simp⟩
      · have hne := hm hu; rcases Δ'.hasB u hu with hb | ⟨x, hx, hbx⟩
        · exact Or.inl (by simp [hne.1, hne.2, hb])
        · have hxn := hm hx
          exact Or.inr ⟨x, mem_insert_of_mem (mem_insert_of_mem hx),
            by simp [hxn.1, hxn.2, hbx]⟩

/-! ### Inverse Moves via `shift1` and `shift2` -/

/-- Inverse $\lambda_3$-move via `shift1 v`. -/
noncomputable def invLambda3 (Δ : WeakLabeledGraph) (w v : ℕ) (hw : w ∈ Δ.verts)
    (haw : Δ.aEdge w = some w) (hv1 : 1 ≤ v) : WeakLabeledGraph :=
  let Δ' := shiftGraph1 Δ v; let w' := shift1 v w
  have hvN : v ∉ Δ'.verts := not_mem_shiftGraph1_verts Δ v
  have hw'_m : w' ∈ Δ'.verts := by rw [shiftGraph1_verts]; exact mem_image_of_mem _ hw
  have hvw' : v ≠ w' := (shift1_ne v w).symm
  have haw' : Δ'.aEdge w' = some w' := by rw [shiftGraph1_aEdge Δ v hw, haw]; rfl
  let V' := insert v Δ'.verts
  let a' := fun u ↦ if u = v then some w' else if u = w' then some v else Δ'.aEdge u
  let b' := fun u ↦ if u = v then some v else Δ'.bEdge u
  have haS : ∀ {u z}, a' u = some z → a' z = some u := fun {u z} hu ↦ by
    dsimp only [a'] at hu ⊢; split_ifs at hu with huv huw'
    · cases hu; subst u; simp [hvw'.symm]
    · cases hu; subst u; simp
    · simp [show z ≠ v from fun h ↦ hvN (h ▸ (Δ'.aEdge_mem hu).2),
        aEdge_ne haw' hu huw', Δ'.aEdge_symm hu]
  ⟨V', ins_pos hv1 Δ'.verts_pos, ⟨v, mem_insert_self v _⟩, a', b',
    fun {u z} hu ↦ by
      dsimp only [a'] at hu; split_ifs at hu with huv huw'
      · cases hu; subst u; exact ⟨mem_insert_self v _, mem_insert_of_mem hw'_m⟩
      · cases hu; subst u; exact ⟨mem_insert_of_mem hw'_m, mem_insert_self v _⟩
      · exact ⟨mem_insert_of_mem (Δ'.aEdge_mem hu).1, mem_insert_of_mem (Δ'.aEdge_mem hu).2⟩,
    haS,
    fun {u z} hu ↦ by
      dsimp only [b'] at hu; split_ifs at hu with huv
      · cases hu; subst u; exact ⟨mem_insert_self v _, mem_insert_self v _⟩
      · exact ⟨mem_insert_of_mem (Δ'.bEdge_mem hu).1, mem_insert_of_mem (Δ'.bEdge_mem hu).2⟩,
    fun {u₁ u₂ z} h₁ h₂ ↦ by
      dsimp only [b'] at h₁ h₂; split_ifs at h₁ h₂ with h1 h2
      · exact h1.trans h2.symm
      · cases h₁; exact absurd (Δ'.bEdge_mem h₂).2 hvN
      · cases h₂; exact absurd (Δ'.bEdge_mem h₁).2 hvN
      · exact Δ'.bEdge_inj h₁ h₂,
    fun {x y z} h₁ h₂ ↦ by
      dsimp only [b'] at h₁ h₂ ⊢; by_cases hxv : x = v
      · subst x; simp only [↓reduceIte] at h₁; have hy : y = v := (Option.some.inj h₁).symm
        subst y; simp only [↓reduceIte] at h₂; have hz : z = v := (Option.some.inj h₂).symm
        subst z; simp
      · simp only [hxv, ↓reduceIte] at h₁
        have hyv : y ≠ v := fun h ↦ hvN (h ▸ (Δ'.bEdge_mem h₁).2)
        simp only [hyv, ↓reduceIte] at h₂
        simp [show z ≠ v from fun h ↦ hvN (h ▸ (Δ'.bEdge_mem h₂).2), Δ'.bEdge_tri h₁ h₂],
    conn_expand haS Δ'.connected
      (fun {x y} hadj ↦ by
        rw [natAdj_iff] at hadj; rcases hadj with ha | hb | hb
        · by_cases hxw : x = w'
          · subst x; rw [Option.some.inj (haw'.symm.trans ha).symm]
          · exact rtg_a (by simp [a', show x ≠ v from fun h ↦ hvN (h ▸ (Δ'.aEdge_mem ha).1),
              hxw, ha])
        · exact rtg_b (by simp [b', show x ≠ v from fun h ↦ hvN (h ▸ (Δ'.bEdge_mem hb).1), hb])
        · exact rtg_bi (by simp [b', show y ≠ v from fun h ↦ hvN (h ▸ (Δ'.bEdge_mem hb).1), hb]))
      (fun u hu ↦ by
        rcases mem_insert.mp hu with rfl | hu
        exacts [⟨w', hw'_m, rtg_a (by simp [a'])⟩, ⟨u, hu, .refl⟩]),
    fun u hu ↦ by
      rcases mem_insert.mp hu with rfl | hu; · simp [a']
      · dsimp only [a']; have huv : u ≠ v := fun h ↦ hvN (h ▸ hu)
        by_cases huw' : u = w'; · subst u; simp [hvw'.symm]
        · simp [huv, huw', Δ'.hasA u hu],
    fun u hu ↦ by
      rcases mem_insert.mp hu with rfl | hu; · exact Or.inl (by simp [b'])
      · have huv : u ≠ v := fun h ↦ hvN (h ▸ hu)
        rcases Δ'.hasB u hu with hb | ⟨x, hx, hbx⟩
        · exact Or.inl (by simp [b', huv, hb])
        · exact Or.inr ⟨x, mem_insert_of_mem hx,
            by simp [b', show x ≠ v from fun h ↦ hvN (h ▸ hx), hbx]⟩⟩

@[simp] theorem invLambda3_verts (Δ : WeakLabeledGraph) (w v : ℕ) (hw : w ∈ Δ.verts)
    (haw : Δ.aEdge w = some w) (hv1 : 1 ≤ v) :
    (invLambda3 Δ w v hw haw hv1).verts = insert v (Δ.verts.image (shift1 v)) := by
  change insert v (shiftGraph1 Δ v).verts = _; rw [shiftGraph1_verts]
@[simp] theorem invLambda3_aEdge (Δ : WeakLabeledGraph) (w v : ℕ) (hw : w ∈ Δ.verts)
    (haw : Δ.aEdge w = some w) (hv1 : 1 ≤ v) (u : ℕ) : (invLambda3 Δ w v hw haw hv1).aEdge u =
      if u = v then some (shift1 v w) else if u = shift1 v w then some v
      else (shiftGraph1 Δ v).aEdge u := by rfl
@[simp] theorem invLambda3_bEdge (Δ : WeakLabeledGraph) (w v : ℕ) (hw : w ∈ Δ.verts)
    (haw : Δ.aEdge w = some w) (hv1 : 1 ≤ v) (u : ℕ) : (invLambda3 Δ w v hw haw hv1).bEdge u =
      if u = v then some v else (shiftGraph1 Δ v).bEdge u := by rfl

/-- Inverse $\lambda_{2,1}$-move via `shift1 v`. -/
noncomputable def invLambda21 (Δ : WeakLabeledGraph) (w' w v : ℕ) (hw' : w' ∈ Δ.verts)
    (hw : w ∈ Δ.verts) (hne : w' ≠ w) (hbw' : Δ.bEdge w' = some w) (hbw : Δ.bEdge w = none)
    (hv1 : 1 ≤ v) : WeakLabeledGraph :=
  let Δ' := shiftGraph1 Δ v; let w1 := shift1 v w'; let w0 := shift1 v w
  have hvN : v ∉ Δ'.verts := not_mem_shiftGraph1_verts Δ v
  have hw1_m : w1 ∈ Δ'.verts := by rw [shiftGraph1_verts]; exact mem_image_of_mem _ hw'
  have hw0_m : w0 ∈ Δ'.verts := by rw [shiftGraph1_verts]; exact mem_image_of_mem _ hw
  have hvw1 : v ≠ w1 := (shift1_ne v w').symm; have hvw0 : v ≠ w0 := (shift1_ne v w).symm
  have hw10 : w1 ≠ w0 := fun h ↦ hne ((shift1_strictMono v).injective h)
  have hbw1 : Δ'.bEdge w1 = some w0 := by rw [shiftGraph1_bEdge Δ v hw', hbw']; rfl
  have hbw0 : Δ'.bEdge w0 = none := by rw [shiftGraph1_bEdge Δ v hw, hbw]; rfl
  let V' := insert v Δ'.verts
  let a' := fun u ↦ if u = v then some v else Δ'.aEdge u
  let b' := fun u ↦ if u = v then some w1 else if u = w0 then some v else Δ'.bEdge u
  have haS : ∀ {u z}, a' u = some z → a' z = some u := fun {u z} hu ↦ by
    dsimp only [a'] at hu ⊢; split_ifs at hu with huv
    · cases hu; subst u; simp
    · simp [show z ≠ v from fun h ↦ hvN (h ▸ (Δ'.aEdge_mem hu).2), Δ'.aEdge_symm hu]
  ⟨V', ins_pos hv1 Δ'.verts_pos, ⟨v, mem_insert_self v _⟩, a', b',
    fun {u z} hu ↦ by
      dsimp only [a'] at hu; split_ifs at hu with huv
      · cases hu; subst u; exact ⟨mem_insert_self v _, mem_insert_self v _⟩
      · exact ⟨mem_insert_of_mem (Δ'.aEdge_mem hu).1, mem_insert_of_mem (Δ'.aEdge_mem hu).2⟩,
    haS,
    fun {u z} hu ↦ by
      dsimp only [b'] at hu; split_ifs at hu with huv huw0
      · cases hu; subst u; exact ⟨mem_insert_self v _, mem_insert_of_mem hw1_m⟩
      · cases hu; subst u; exact ⟨mem_insert_of_mem hw0_m, mem_insert_self v _⟩
      · exact ⟨mem_insert_of_mem (Δ'.bEdge_mem hu).1, mem_insert_of_mem (Δ'.bEdge_mem hu).2⟩,
    fun {u₁ u₂ z} h₁ h₂ ↦ by
      dsimp only [b'] at h₁ h₂; by_cases h1v : u₁ = v
      · subst u₁; simp only [↓reduceIte] at h₁
        have hz : z = w1 := (Option.some.inj h₁).symm; subst z
        split_ifs at h₂ with h2v h2w
        · exact h2v.symm
        · exact absurd (Option.some.inj h₂) hvw1
        · exact absurd h₂ (isoB_no_in Δ' hbw1 hbw0 u₂)
      · by_cases h1w : u₁ = w0
        · subst u₁; simp only [h1v, ↓reduceIte] at h₁
          have hz : z = v := (Option.some.inj h₁).symm; subst z
          split_ifs at h₂ with h2v h2w
          · exact absurd (Option.some.inj h₂) hvw1.symm
          · exact h2w.symm
          · exact absurd (Δ'.bEdge_mem h₂).2 hvN
        · simp only [h1v, h1w, ↓reduceIte] at h₁; split_ifs at h₂ with h2v h2w
          · exact absurd (Option.some.inj h₂ ▸ h₁) (isoB_no_in Δ' hbw1 hbw0 u₁)
          · exact absurd (Option.some.inj h₂ ▸ (Δ'.bEdge_mem h₁).2) hvN
          · exact Δ'.bEdge_inj h₁ h₂,
    fun {x y z} h₁ h₂ ↦ by
      dsimp only [b'] at h₁ h₂ ⊢; by_cases hxv : x = v
      · subst x; simp only [↓reduceIte] at h₁
        have hy : y = w1 := (Option.some.inj h₁).symm; subst y
        simp only [hvw1.symm, hw10, ↓reduceIte] at h₂
        rw [Option.some.inj (hbw1.symm.trans h₂).symm]; simp [hvw0.symm]
      · by_cases hxw : x = w0
        · subst x; simp only [hxv, ↓reduceIte] at h₁
          have hy : y = v := (Option.some.inj h₁).symm; subst y
          simp only [↓reduceIte] at h₂; have hz : z = w1 := (Option.some.inj h₂).symm
          subst z; simp [hvw1.symm, hw10, hbw1]
        · simp only [hxv, hxw, ↓reduceIte] at h₁
          have hyv : y ≠ v := fun h ↦ hvN (h ▸ (Δ'.bEdge_mem h₁).2)
          by_cases hyw : y = w0
          · subst y; simp only [hyv, ↓reduceIte] at h₂
            rw [Δ'.bEdge_inj h₁ hbw1, (Option.some.inj h₂).symm]; simp
          · simp only [hyv, hyw, ↓reduceIte] at h₂; have htri := Δ'.bEdge_tri h₁ h₂
            simp [show z ≠ v from fun h ↦ hvN (h ▸ (Δ'.bEdge_mem h₂).2),
              show z ≠ w0 from fun h ↦ by rw [h, hbw0] at htri; simp at htri, htri],
    conn_expand haS Δ'.connected
      (fun {x y} hadj ↦ by
        rw [natAdj_iff] at hadj; rcases hadj with ha | hb | hb
        · exact rtg_a (by simp [a', show x ≠ v from fun h ↦ hvN (h ▸ (Δ'.aEdge_mem ha).1), ha])
        · exact rtg_b (by simp [b', show x ≠ v from fun h ↦ hvN (h ▸ (Δ'.bEdge_mem hb).1),
            show x ≠ w0 from fun h ↦ by rw [h, hbw0] at hb; simp at hb, hb])
        · exact rtg_bi (by simp [b', show y ≠ v from fun h ↦ hvN (h ▸ (Δ'.bEdge_mem hb).1),
            show y ≠ w0 from fun h ↦ by rw [h, hbw0] at hb; simp at hb, hb]))
      (fun u hu ↦ by
        rcases mem_insert.mp hu with rfl | hu
        exacts [⟨w1, hw1_m, rtg_b (by simp [b'])⟩, ⟨u, hu, .refl⟩]),
    fun u hu ↦ by
      rcases mem_insert.mp hu with rfl | hu; · simp [a']
      · simp [a', show u ≠ v from fun h ↦ hvN (h ▸ hu), Δ'.hasA u hu],
    fun u hu ↦ by
      rcases mem_insert.mp hu with rfl | hu; · exact Or.inl (by simp [b'])
      · have huv : u ≠ v := fun h ↦ hvN (h ▸ hu)
        by_cases huw0 : u = w0; · subst u; exact Or.inl (by simp [b', huv])
        · rcases Δ'.hasB u hu with hb | ⟨x, hx, hbx⟩
          · exact Or.inl (by simp [b', huv, huw0, hb])
          · exact Or.inr ⟨x, mem_insert_of_mem hx, by simp [b',
              show x ≠ v from fun h ↦ hvN (h ▸ hx),
              show x ≠ w0 from fun h ↦ by rw [h, hbw0] at hbx; simp at hbx, hbx]⟩⟩

@[simp] theorem invLambda21_verts (Δ : WeakLabeledGraph) (w' w v : ℕ) (hw' : w' ∈ Δ.verts)
    (hw : w ∈ Δ.verts) (hne : w' ≠ w) (hbw' : Δ.bEdge w' = some w) (hbw : Δ.bEdge w = none)
    (hv1 : 1 ≤ v) :
    (invLambda21 Δ w' w v hw' hw hne hbw' hbw hv1).verts =
      insert v (Δ.verts.image (shift1 v)) := by
  change insert v (shiftGraph1 Δ v).verts = _; rw [shiftGraph1_verts]
@[simp] theorem invLambda21_aEdge (Δ : WeakLabeledGraph) (w' w v : ℕ) (hw' : w' ∈ Δ.verts)
    (hw : w ∈ Δ.verts) (hne : w' ≠ w) (hbw' : Δ.bEdge w' = some w) (hbw : Δ.bEdge w = none)
    (hv1 : 1 ≤ v) (u : ℕ) : (invLambda21 Δ w' w v hw' hw hne hbw' hbw hv1).aEdge u =
      if u = v then some v else (shiftGraph1 Δ v).aEdge u := by rfl
@[simp] theorem invLambda21_bEdge (Δ : WeakLabeledGraph) (w' w v : ℕ) (hw' : w' ∈ Δ.verts)
    (hw : w ∈ Δ.verts) (hne : w' ≠ w) (hbw' : Δ.bEdge w' = some w) (hbw : Δ.bEdge w = none)
    (hv1 : 1 ≤ v) (u : ℕ) : (invLambda21 Δ w' w v hw' hw hne hbw' hbw hv1).bEdge u =
      if u = v then some (shift1 v w') else if u = shift1 v w then some v
      else (shiftGraph1 Δ v).bEdge u := by rfl

/-- Inverse $\lambda_{2,2}$-move via `shift2 v w`. -/
noncomputable def invLambda22 (Δ : WeakLabeledGraph) (w' v w : ℕ) (dir : Bool)
    (hw' : w' ∈ Δ.verts) (haw' : Δ.aEdge w' = some w') (hvw : v ≠ w) (hv1 : 1 ≤ v)
    (hw1 : 1 ≤ w) : WeakLabeledGraph :=
  let Δ' := shiftGraph2 Δ hvw; let w1 := shift2 v w w'
  have hvN : v ∉ Δ'.verts := not_mem_shiftGraph2_verts_left Δ hvw
  have hwN : w ∉ Δ'.verts := not_mem_shiftGraph2_verts_right Δ hvw
  have hw1_m : w1 ∈ Δ'.verts := by rw [shiftGraph2_verts]; exact mem_image_of_mem _ hw'
  have hvw1 : v ≠ w1 := (shift2_ne_left hvw w').symm
  have hww1 : w ≠ w1 := (shift2_ne_right hvw w').symm
  have haw1 : Δ'.aEdge w1 = some w1 := by rw [shiftGraph2_aEdge Δ hvw hw', haw']; rfl
  let V' := insert v (insert w Δ'.verts)
  let a' := fun u ↦ if u = v then some v else if u = w then some w1
    else if u = w1 then some w else Δ'.aEdge u
  let s := if dir then v else w; let t := if dir then w else v
  let b' := fun u ↦ if u = s then some t else if u = t then none else Δ'.bEdge u
  have hV'_st : V' = insert s (insert t Δ'.verts) := by
    cases dir <;> simp only [s, t, V', ↓reduceIte, Bool.false_eq_true]
    exact insert_comm v w Δ'.verts
  have hok : (∀ {u z}, b' u = some z → u ∈ V' ∧ z ∈ V') ∧
      (∀ {u₁ u₂ z}, b' u₁ = some z → b' u₂ = some z → u₁ = u₂) ∧
      (∀ {x y z}, b' x = some y → b' y = some z → b' z = some x) ∧
      (∀ u ∈ V', (b' u).isSome ∨ ∃ x ∈ V', b' x = some u) := by
    rw [hV'_st]
    exact bAddIso_ok (by cases dir <;> simpa [s]) (by cases dir <;> simpa [t])
      (by cases dir <;> simpa [s, t, ne_comm])
  have hne_st : ∀ {x}, x ∈ Δ'.verts → x ≠ s ∧ x ≠ t := fun hx ↦ by
    cases dir <;> simp only [s, t, ↓reduceIte, Bool.false_eq_true]
    exacts [⟨fun h ↦ hwN (h ▸ hx), fun h ↦ hvN (h ▸ hx)⟩,
      ⟨fun h ↦ hvN (h ▸ hx), fun h ↦ hwN (h ▸ hx)⟩]
  have haS : ∀ {u z}, a' u = some z → a' z = some u := fun {u z} hu ↦ by
    dsimp only [a'] at hu ⊢; split_ifs at hu with huv huw huw1
    · cases hu; subst u; simp
    · cases hu; subst u; simp [hvw1.symm, hww1.symm]
    · cases hu; subst u; simp [hvw.symm]
    · simp [show z ≠ v from fun h ↦ hvN (h ▸ (Δ'.aEdge_mem hu).2),
        show z ≠ w from fun h ↦ hwN (h ▸ (Δ'.aEdge_mem hu).2),
        aEdge_ne haw1 hu huw1, Δ'.aEdge_symm hu]
  ⟨V', ins_pos hv1 (ins_pos hw1 Δ'.verts_pos), ⟨v, mem_insert_self v _⟩, a', b',
    fun {u z} hu ↦ by
      dsimp only [a'] at hu; split_ifs at hu with huv huw huw1
      · cases hu; subst u; exact ⟨mem_insert_self v _, mem_insert_self v _⟩
      · cases hu; subst u
        exact ⟨mem_insert_of_mem (mem_insert_self w _), mem_insert_of_mem (mem_insert_of_mem hw1_m)⟩
      · cases hu; subst u
        exact ⟨mem_insert_of_mem (mem_insert_of_mem hw1_m), mem_insert_of_mem (mem_insert_self w _)⟩
      · exact ⟨mem_insert_of_mem (mem_insert_of_mem (Δ'.aEdge_mem hu).1),
          mem_insert_of_mem (mem_insert_of_mem (Δ'.aEdge_mem hu).2)⟩,
    haS, hok.1, hok.2.1, hok.2.2.1,
    conn_expand haS Δ'.connected
      (fun {x y} hadj ↦ by
        rw [natAdj_iff] at hadj; rcases hadj with ha | hb | hb
        · by_cases hxw1 : x = w1
          · subst x; rw [Option.some.inj (haw1.symm.trans ha).symm]
          · exact rtg_a (by simp [a', show x ≠ v from fun h ↦ hvN (h ▸ (Δ'.aEdge_mem ha).1),
              show x ≠ w from fun h ↦ hwN (h ▸ (Δ'.aEdge_mem ha).1), hxw1, ha])
        · have hxn := hne_st (Δ'.bEdge_mem hb).1; exact rtg_b (by simp [b', hxn.1, hxn.2, hb])
        · have hyn := hne_st (Δ'.bEdge_mem hb).1; exact rtg_bi (by simp [b', hyn.1, hyn.2, hb]))
      (fun u hu ↦ by
        have hw_w1 : Relation.ReflTransGen (NatAdj a' b') w w1 := rtg_a (by simp [a', hvw.symm])
        have hv_w : Relation.ReflTransGen (NatAdj a' b') v w := by
          cases dir with
          | true => exact rtg_b (by simp [b', s, t])
          | false => exact rtg_bi (by simp [b', s, t])
        rcases mem_insert.mp hu with rfl | hu; · exact ⟨w1, hw1_m, hv_w.trans hw_w1⟩
        · rcases mem_insert.mp hu with rfl | hu; exacts [⟨w1, hw1_m, hw_w1⟩, ⟨u, hu, .refl⟩]),
    fun u hu ↦ by
      rcases mem_insert.mp hu with rfl | hu; · simp [a']
      · rcases mem_insert.mp hu with rfl | hu; · simp [a', hvw.symm]
        · dsimp only [a']; have huv : u ≠ v := fun h ↦ hvN (h ▸ hu)
          have huw : u ≠ w := fun h ↦ hwN (h ▸ hu)
          by_cases huw1 : u = w1; · subst u; simp [hvw1.symm, hww1.symm]
          · simp [huv, huw, huw1, Δ'.hasA u hu],
    hok.2.2.2⟩

@[simp] theorem invLambda22_verts (Δ : WeakLabeledGraph) (w' v w : ℕ) (dir : Bool)
    (hw' : w' ∈ Δ.verts) (haw' : Δ.aEdge w' = some w') (hvw : v ≠ w) (hv1 : 1 ≤ v) (hw1 : 1 ≤ w) :
    (invLambda22 Δ w' v w dir hw' haw' hvw hv1 hw1).verts =
      insert v (insert w (Δ.verts.image (shift2 v w))) := by
  change insert v (insert w (shiftGraph2 Δ hvw).verts) = _; rw [shiftGraph2_verts]
@[simp] theorem invLambda22_aEdge (Δ : WeakLabeledGraph) (w' v w : ℕ) (dir : Bool)
    (hw' : w' ∈ Δ.verts) (haw' : Δ.aEdge w' = some w') (hvw : v ≠ w) (hv1 : 1 ≤ v)
    (hw1 : 1 ≤ w) (u : ℕ) : (invLambda22 Δ w' v w dir hw' haw' hvw hv1 hw1).aEdge u =
      if u = v then some v else if u = w then some (shift2 v w w')
      else if u = shift2 v w w' then some w else (shiftGraph2 Δ hvw).aEdge u := by rfl
@[simp] theorem invLambda22_bEdge (Δ : WeakLabeledGraph) (w' v w : ℕ) (dir : Bool)
    (hw' : w' ∈ Δ.verts) (haw' : Δ.aEdge w' = some w') (hvw : v ≠ w) (hv1 : 1 ≤ v)
    (hw1 : 1 ≤ w) (u : ℕ) : (invLambda22 Δ w' v w dir hw' haw' hvw hv1 hw1).bEdge u =
      if u = (if dir then v else w) then some (if dir then w else v)
      else if u = (if dir then w else v) then none else (shiftGraph2 Δ hvw).bEdge u := by rfl

/-- Inverse $\kappa_3$-move via `shift2 v w`. -/
noncomputable def invKappa3 (Δ : WeakLabeledGraph) (u₁ u₂ v w : ℕ) (eps : Bool)
    (hu₁ : u₁ ∈ Δ.verts) (hu₂ : u₂ ∈ Δ.verts) (hu12 : u₁ ≠ u₂) (ha12 : Δ.aEdge u₁ = some u₂)
    (hvw : v ≠ w) (hv1 : 1 ≤ v) (hw1 : 1 ≤ w) : WeakLabeledGraph :=
  let Δ' := shiftGraph2 Δ hvw
  let v' := shift2 v w (if eps then u₁ else u₂); let w' := shift2 v w (if eps then u₂ else u₁)
  have hvN : v ∉ Δ'.verts := not_mem_shiftGraph2_verts_left Δ hvw
  have hwN : w ∉ Δ'.verts := not_mem_shiftGraph2_verts_right Δ hvw
  have hv'_m : v' ∈ Δ'.verts := by
    rw [shiftGraph2_verts]; exact mem_image_of_mem _ (by cases eps <;> simpa)
  have hw'_m : w' ∈ Δ'.verts := by
    rw [shiftGraph2_verts]; exact mem_image_of_mem _ (by cases eps <;> simpa)
  have hvv' : v ≠ v' := (shift2_ne_left hvw _).symm
  have hvw' : v ≠ w' := (shift2_ne_left hvw _).symm
  have hwv' : w ≠ v' := (shift2_ne_right hvw _).symm
  have hww' : w ≠ w' := (shift2_ne_right hvw _).symm
  have hv'w' : v' ≠ w' := fun h ↦ by
    have := (shift2_strictMono hvw).injective h; cases eps <;> simp_all
  have hav'w' : Δ'.aEdge v' = some w' := by
    cases eps <;> simp only [v', w', ↓reduceIte, Bool.false_eq_true]
    · rw [shiftGraph2_aEdge Δ hvw hu₂, Δ.aEdge_symm ha12]; rfl
    · rw [shiftGraph2_aEdge Δ hvw hu₁, ha12]; rfl
  have haw'v' := Δ'.aEdge_symm hav'w'
  let V' := insert v (insert w Δ'.verts)
  let a' := fun u ↦ if u = v then some v' else if u = w then some w'
    else if u = v' then some v else if u = w' then some w else Δ'.aEdge u
  let b' := fun u ↦ if u = v then some w else if u = w then none else Δ'.bEdge u
  have hok := bAddIso_ok hvN hwN hvw
  have haS : ∀ {u z}, a' u = some z → a' z = some u := fun {u z} hu ↦ by
    dsimp only [a'] at hu ⊢; split_ifs at hu with huv huw huv' huw'
    · cases hu; subst u; simp [hvv'.symm, hwv'.symm]
    · cases hu; subst u; simp [hvw'.symm, hww'.symm, hv'w'.symm]
    · cases hu; subst u; simp
    · cases hu; subst u; simp [hvw.symm]
    · simp [show z ≠ v from fun h ↦ hvN (h ▸ (Δ'.aEdge_mem hu).2),
        show z ≠ w from fun h ↦ hwN (h ▸ (Δ'.aEdge_mem hu).2),
        aEdge_ne hav'w' hu huw', aEdge_ne haw'v' hu huv', Δ'.aEdge_symm hu]
  ⟨V', ins_pos hv1 (ins_pos hw1 Δ'.verts_pos), ⟨v, mem_insert_self v _⟩, a', b',
    fun {u z} hu ↦ by
      dsimp only [a'] at hu; split_ifs at hu with huv huw huv' huw'
      · cases hu; subst u
        exact ⟨mem_insert_self v _, mem_insert_of_mem (mem_insert_of_mem hv'_m)⟩
      · cases hu; subst u
        exact ⟨mem_insert_of_mem (mem_insert_self w _), mem_insert_of_mem (mem_insert_of_mem hw'_m)⟩
      · cases hu; subst u
        exact ⟨mem_insert_of_mem (mem_insert_of_mem hv'_m), mem_insert_self v _⟩
      · cases hu; subst u
        exact ⟨mem_insert_of_mem (mem_insert_of_mem hw'_m), mem_insert_of_mem (mem_insert_self w _)⟩
      · exact ⟨mem_insert_of_mem (mem_insert_of_mem (Δ'.aEdge_mem hu).1),
          mem_insert_of_mem (mem_insert_of_mem (Δ'.aEdge_mem hu).2)⟩,
    haS, hok.1, hok.2.1, hok.2.2.1,
    conn_expand haS Δ'.connected
      (fun {x y} hadj ↦ by
        rw [natAdj_iff] at hadj; rcases hadj with ha | hb | hb
        · by_cases hxv' : x = v'
          · subst x; rw [Option.some.inj (hav'w'.symm.trans ha).symm]
            exact ((rtg_a (a := a') (b := b') (v := v) (by simp [a', hvv'.symm, hwv'.symm])).trans
              (rtg_b (a := a') (b := b') (v := w) (by simp [b']))).trans
              (rtg_a (a := a') (b := b') (by simp [a', hvw.symm]))
          · by_cases hxw' : x = w'
            · subst x; rw [Option.some.inj (haw'v'.symm.trans ha).symm]
              exact ((rtg_a (a := a') (b := b') (v := w)
                  (by simp [a', hvw'.symm, hww'.symm, hv'w'.symm])).trans
                (rtg_bi (a := a') (b := b') (v := v) (by simp [b']))).trans
                (rtg_a (a := a') (b := b') (by simp [a']))
            · exact rtg_a (by simp [a', show x ≠ v from fun h ↦ hvN (h ▸ (Δ'.aEdge_mem ha).1),
                show x ≠ w from fun h ↦ hwN (h ▸ (Δ'.aEdge_mem ha).1), hxv', hxw', ha])
        · exact rtg_b (by simp [b', show x ≠ v from fun h ↦ hvN (h ▸ (Δ'.bEdge_mem hb).1),
            show x ≠ w from fun h ↦ hwN (h ▸ (Δ'.bEdge_mem hb).1), hb])
        · exact rtg_bi (by simp [b', show y ≠ v from fun h ↦ hvN (h ▸ (Δ'.bEdge_mem hb).1),
            show y ≠ w from fun h ↦ hwN (h ▸ (Δ'.bEdge_mem hb).1), hb]))
      (fun u hu ↦ by
        rcases mem_insert.mp hu with rfl | hu; · exact ⟨v', hv'_m, rtg_a (by simp [a'])⟩
        · rcases mem_insert.mp hu with rfl | hu
          exacts [⟨w', hw'_m, rtg_a (by simp [a', hvw.symm])⟩, ⟨u, hu, .refl⟩]),
    fun u hu ↦ by
      rcases mem_insert.mp hu with rfl | hu; · simp [a']
      · rcases mem_insert.mp hu with rfl | hu; · simp [a', hvw.symm]
        · dsimp only [a']; have huv : u ≠ v := fun h ↦ hvN (h ▸ hu)
          have huw : u ≠ w := fun h ↦ hwN (h ▸ hu)
          by_cases huv' : u = v'; · subst u; simp [hvv'.symm, hwv'.symm]
          · by_cases huw' : u = w'; · subst u; simp [hvw'.symm, hww'.symm, hv'w'.symm]
            · simp [huv, huw, huv', huw', Δ'.hasA u hu],
    hok.2.2.2⟩

@[simp] theorem invKappa3_verts (Δ : WeakLabeledGraph) (u₁ u₂ v w : ℕ) (eps : Bool)
    (hu₁ : u₁ ∈ Δ.verts) (hu₂ : u₂ ∈ Δ.verts) (hu12 : u₁ ≠ u₂) (ha12 : Δ.aEdge u₁ = some u₂)
    (hvw : v ≠ w) (hv1 : 1 ≤ v) (hw1 : 1 ≤ w) :
    (invKappa3 Δ u₁ u₂ v w eps hu₁ hu₂ hu12 ha12 hvw hv1 hw1).verts =
      insert v (insert w (Δ.verts.image (shift2 v w))) := by
  change insert v (insert w (shiftGraph2 Δ hvw).verts) = _; rw [shiftGraph2_verts]
@[simp] theorem invKappa3_aEdge (Δ : WeakLabeledGraph) (u₁ u₂ v w : ℕ) (eps : Bool)
    (hu₁ : u₁ ∈ Δ.verts) (hu₂ : u₂ ∈ Δ.verts) (hu12 : u₁ ≠ u₂) (ha12 : Δ.aEdge u₁ = some u₂)
    (hvw : v ≠ w) (hv1 : 1 ≤ v) (hw1 : 1 ≤ w) (u : ℕ) :
    (invKappa3 Δ u₁ u₂ v w eps hu₁ hu₂ hu12 ha12 hvw hv1 hw1).aEdge u =
      if u = v then some (shift2 v w (if eps then u₁ else u₂))
      else if u = w then some (shift2 v w (if eps then u₂ else u₁))
      else if u = shift2 v w (if eps then u₁ else u₂) then some v
      else if u = shift2 v w (if eps then u₂ else u₁) then some w
      else (shiftGraph2 Δ hvw).aEdge u := by rfl
@[simp] theorem invKappa3_bEdge (Δ : WeakLabeledGraph) (u₁ u₂ v w : ℕ) (eps : Bool)
    (hu₁ : u₁ ∈ Δ.verts) (hu₂ : u₂ ∈ Δ.verts) (hu12 : u₁ ≠ u₂) (ha12 : Δ.aEdge u₁ = some u₂)
    (hvw : v ≠ w) (hv1 : 1 ≤ v) (hw1 : 1 ≤ w) (u : ℕ) :
    (invKappa3 Δ u₁ u₂ v w eps hu₁ hu₂ hu12 ha12 hvw hv1 hw1).bEdge u =
      if u = v then some w else if u = w then none else (shiftGraph2 Δ hvw).bEdge u := by rfl

/-! ### Bijection Lemmas (Lemmas 3.1, 3.2, and 3.3) -/

private lemma applyLambda3_inv (Δ : WeakLabeledGraph) (w v : ℕ) (hw : w ∈ Δ.verts)
    (haw : Δ.aEdge w = some w) (hv1 : 1 ≤ v) :
    ∃ h : CanLambda3 (invLambda3 Δ w v hw haw hv1) v (shift1 v w),
      applyLambda3 (invLambda3 Δ w v hw haw hv1) v (shift1 v w) h = shiftGraph1 Δ v := by
  have hcan : CanLambda3 (invLambda3 Δ w v hw haw hv1) v (shift1 v w) :=
    (canLambda3_def _ _ _).mpr
      ⟨by simp, by simp [mem_image_of_mem _ hw], (shift1_ne v w).symm, by simp, by simp⟩
  have hV : (applyLambda3 (invLambda3 Δ w v hw haw hv1) v (shift1 v w) hcan).verts =
      (shiftGraph1 Δ v).verts := by
    rw [applyLambda3_verts, invLambda3_verts, ← shiftGraph1_verts,
      erase_insert (not_mem_shiftGraph1_verts Δ v)]
  refine ⟨hcan, ext_on_verts hV ?_ ?_⟩
  · intro u hu; rw [hV] at hu
    have huv : u ≠ v := fun h ↦ not_mem_shiftGraph1_verts Δ v (h ▸ hu)
    rw [applyLambda3_aEdge, invLambda3_aEdge]; by_cases huw : u = shift1 v w
    · subst u; simp [huv, shiftGraph1_aEdge Δ v hw, haw]
    · simp [huv, huw]
  · intro u hu; rw [hV] at hu
    simp [show u ≠ v from fun h ↦ not_mem_shiftGraph1_verts Δ v (h ▸ hu)]

theorem invLambda3_combType {τ : CombType} (hn : 2 ≤ τ.n) (hl₃ : 0 < τ.l₃) (hk₂ : 1 ≤ τ.k₂)
    {Δ : WeakLabeledGraph} (hτ : Δ.combType = tauAddLambda3 τ) {w v : ℕ} (hw : w ∈ Δ.verts)
    (haw : Δ.aEdge w = some w) (hv1 : 1 ≤ v) : (invLambda3 Δ w v hw haw hv1).combType = τ := by
  rcases applyLambda3_inv Δ w v hw haw hv1 with ⟨hcan, heq⟩
  have hc := (canLambda3_def _ _ _).mp hcan
  have hct := congrArg combType heq; rw [applyLambda3_combType, shiftGraph1_combType, hτ] at hct
  have h1 := congrArg CombType.n hct; have h2 := congrArg CombType.k₂ hct
  have h3 := congrArg CombType.k₃ hct; have h4 := congrArg CombType.l₂ hct
  have h5 := congrArg CombType.l₃ hct
  simp only [tauAddLambda3_n, tauAddLambda3_k₂, tauAddLambda3_k₃, tauAddLambda3_l₂,
    tauAddLambda3_l₃] at h1 h2 h3 h4 h5
  have hΓn : 2 ≤ (invLambda3 Δ w v hw haw hv1).combType.n := by
    rw [combType_n]; exact card2 hc.1 hc.2.1 hc.2.2.1
  have hΓl3 : 1 ≤ (invLambda3 Δ w v hw haw hv1).combType.l₃ := by
    rw [combType_l₃]; exact card_pos.mpr ⟨v, mem_filter.mpr ⟨hc.1, hc.2.2.2.1⟩⟩
  have hΓk2 : 1 ≤ (invLambda3 Δ w v hw haw hv1).combType.k₂ :=
    k2_pos_isoA hc.1 hc.2.1 hc.2.2.1 hc.2.2.2.2
  ext <;> omega

private noncomputable def lambda3To {τ : CombType} (hn : 2 ≤ τ.n)
    (p : Σ Γ : LabeledCRGraph τ, { v : ℕ // v ∈ Γ.1.verts ∧ Γ.1.bEdge v = some v }) :
    (Σ Δ : LabeledCRGraph (tauAddLambda3 τ), { w : ℕ // w ∈ Δ.1.verts ∧ Δ.1.aEdge w = some w }) ×
      Icc 1 τ.n :=
  let Γ := p.1; let v := p.2.1
  have hex := canLambda3_of_bLoop (by rw [card_cr Γ]; exact hn) p.2.2.1 p.2.2.2
  let w := hex.choose; have hcan : CanLambda3 Γ.1 v w := hex.choose_spec
  have hc := (canLambda3_def _ _ _).mp hcan
  let Δ' := applyLambda3 Γ.1 v w hcan
  have hw_m : w ∈ Δ'.verts := by
    rw [applyLambda3_verts]; exact mem_erase.mpr ⟨hc.2.2.1.symm, hc.2.1⟩
  (⟨⟨Δ'.norm, Δ'.norm_isProperlyLabeled, by rw [Δ'.norm_combType, applyLambda3_combType, Γ.2.2]⟩,
    ⟨normMap Δ'.verts w, by rw [norm_verts, ← image_normMap]; exact mem_image_of_mem _ hw_m,
      by rw [norm_aEdge Δ' hw_m]; simp [Δ', hc.2.2.1.symm]⟩⟩,
    ⟨v, by rw [← verts_cr Γ]; exact p.2.2.1⟩)

private noncomputable def lambda3Inv {τ : CombType} (hn : 2 ≤ τ.n) (hl₃ : 0 < τ.l₃) (hk₂ : 1 ≤ τ.k₂)
    (q : (Σ Δ : LabeledCRGraph (tauAddLambda3 τ),
        { w : ℕ // w ∈ Δ.1.verts ∧ Δ.1.aEdge w = some w }) × Icc 1 τ.n) :
    Σ Γ : LabeledCRGraph τ, { v : ℕ // v ∈ Γ.1.verts ∧ Γ.1.bEdge v = some v } :=
  let Δ := q.1.1; let w := q.1.2.1; let v := q.2.1; have hvb := mem_Icc.mp q.2.2
  let Γ := invLambda3 Δ.1 w v q.1.2.2.1 q.1.2.2.2 hvb.1
  have hV : Γ.verts = Icc 1 τ.n := by
    rw [invLambda3_verts, ← shiftGraph1_verts]
    exact insert_shiftGraph1_verts (by rw [verts_cr Δ, tauAddLambda3_n]) hvb.1 hvb.2
  ⟨⟨Γ, by rw [isProperlyLabeled_iff, hV, Nat.card_Icc]; simp,
    invLambda3_combType hn hl₃ hk₂ Δ.2.2 q.1.2.2.1 q.1.2.2.2 hvb.1⟩,
    ⟨v, by rw [hV]; exact q.2.2, by rw [invLambda3_bEdge]; simp⟩⟩

/-- **Lemma 3.1**: Bijection established by $\lambda_3$-moves for $n \ge 2$, $\ell_3 > 0$,
$k_2 \ge 1$. -/
noncomputable def lambda3Equiv (τ : CombType) (hn : 2 ≤ τ.n) (hl₃ : 0 < τ.l₃) (hk₂ : 1 ≤ τ.k₂) :
    (Σ Γ : LabeledCRGraph τ, { v : ℕ // v ∈ Γ.1.verts ∧ Γ.1.bEdge v = some v }) ≃
      (Σ Δ : LabeledCRGraph (tauAddLambda3 τ), { w : ℕ // w ∈ Δ.1.verts ∧ Δ.1.aEdge w = some w }) ×
        Icc 1 τ.n where
  toFun := lambda3To hn
  invFun := lambda3Inv hn hl₃ hk₂
  left_inv p := by
    rcases p with ⟨Γ, ⟨v, hv, hbv⟩⟩; dsimp only [lambda3To, lambda3Inv]
    have hex := canLambda3_of_bLoop (by rw [card_cr Γ]; exact hn) hv hbv
    set w := hex.choose; have hcan : CanLambda3 Γ.1 v w := hex.choose_spec
    have hc := (canLambda3_def _ _ _).mp hcan
    set Δ' := applyLambda3 Γ.1 v w hcan; have hΓV : Γ.1.verts = Icc 1 τ.n := verts_cr Γ
    have hvb := mem_Icc.mp (hΓV ▸ hv)
    have hΔ'V : Δ'.verts = (Icc 1 τ.n).erase v := by rw [applyLambda3_verts, hΓV]
    have hsh : shiftGraph1 Δ'.norm v = Δ' := shiftGraph1_norm hΔ'V hvb.1 hvb.2
    have hsw : shift1 v (normMap Δ'.verts w) = w := by
      rw [hΔ'V]
      exact shift1_normMap_erase hvb.1 hvb.2 (mem_erase.mpr ⟨hc.2.2.1.symm, hΓV ▸ hc.2.1⟩)
    refine sigma_cr_ext ?_ rfl; apply ext_on_verts
    · rw [invLambda3_verts, ← shiftGraph1_verts, hsh, applyLambda3_verts, insert_erase hv]
    · intro u _; rw [invLambda3_aEdge, hsw, hsh, applyLambda3_aEdge]
      by_cases huv : u = v; · subst u; simp [hc.2.2.2.2]
      · by_cases huw : u = w; · subst u; simp [huv, Γ.1.aEdge_symm hc.2.2.2.2]
        · simp [huv, huw]
    · intro u _; rw [invLambda3_bEdge, hsh, applyLambda3_bEdge]
      by_cases huv : u = v; · subst u; simp [hbv]
      · simp [huv]
  right_inv q := by
    rcases q with ⟨⟨Δ, ⟨w, hw, haw⟩⟩, ⟨v, hvI⟩⟩; dsimp only [lambda3To, lambda3Inv]
    have hvb := mem_Icc.mp hvI
    have hΔV : Δ.1.verts = Icc 1 (τ.n - 1) := by rw [verts_cr Δ, tauAddLambda3_n]
    set Γ := invLambda3 Δ.1 w v hw haw hvb.1
    rcases applyLambda3_inv Δ.1 w v hw haw hvb.1 with ⟨hcan0, heq0⟩
    have hc0 := (canLambda3_def _ _ _).mp hcan0
    have hex := canLambda3_of_bLoop (Γ := Γ) (by
      rw [← combType_n, invLambda3_combType hn hl₃ hk₂ Δ.2.2 hw haw hvb.1]; exact hn)
      hc0.1 hc0.2.2.2.1
    have hwE : hex.choose = shift1 v w :=
      Option.some.inj (((canLambda3_def _ _ _).mp hex.choose_spec).2.2.2.2.symm.trans hc0.2.2.2.2)
    have hΔ'E : applyLambda3 Γ v hex.choose hex.choose_spec = shiftGraph1 Δ.1 v := by
      convert heq0 using 2
    have hnorm : (applyLambda3 Γ v hex.choose hex.choose_spec).norm = Δ.1 := by
      rw [hΔ'E, norm_shiftGraph1 Δ.2.1]
    have hmap : normMap (applyLambda3 Γ v hex.choose hex.choose_spec).verts hex.choose = w := by
      rw [hΔ'E, hwE, shiftGraph1_verts, hΔV, image_shift1_Icc hvb.1 hvb.2,
        normMap_erase_shift1 hvb.1 hvb.2 (hΔV ▸ hw)]
    exact Prod.ext (sigma_cr_ext hnorm hmap) rfl

theorem lambda3Equiv_apply_fst_val (τ : CombType) (hn : 2 ≤ τ.n) (hl₃ : 0 < τ.l₃)
    (hk₂ : 1 ≤ τ.k₂)
    (p : Σ Γ : LabeledCRGraph τ, { v : ℕ // v ∈ Γ.1.verts ∧ Γ.1.bEdge v = some v })
    (w : ℕ) (hcan : CanLambda3 p.1.1 p.2.1 w) :
    ((lambda3Equiv τ hn hl₃ hk₂ p).1.1 : WeakLabeledGraph) =
      (applyLambda3 p.1.1 p.2.1 w hcan).norm := by
  dsimp only [lambda3Equiv, lambda3To]
  have hex := canLambda3_of_bLoop (by rw [card_cr p.1]; exact hn) p.2.2.1 p.2.2.2
  have hw : hex.choose = w := Option.some.inj
    (((canLambda3_def _ _ _).mp hex.choose_spec).2.2.2.2.symm.trans
      ((canLambda3_def _ _ _).mp hcan).2.2.2.2)
  subst hw; rfl

private lemma applyLambda21_inv (Δ : WeakLabeledGraph) (w' w v : ℕ) (hw' : w' ∈ Δ.verts)
    (hw : w ∈ Δ.verts) (hne : w' ≠ w) (hbw' : Δ.bEdge w' = some w) (hbw : Δ.bEdge w = none)
    (hv1 : 1 ≤ v) :
    ∃ h : CanLambda21 (invLambda21 Δ w' w v hw' hw hne hbw' hbw hv1) v (shift1 v w) (shift1 v w'),
      applyLambda21 (invLambda21 Δ w' w v hw' hw hne hbw' hbw hv1) v (shift1 v w) (shift1 v w') h =
        shiftGraph1 Δ v := by
  have hw10 : shift1 v w' ≠ shift1 v w := fun h ↦ hne ((shift1_strictMono v).injective h)
  have hbw1 : (shiftGraph1 Δ v).bEdge (shift1 v w') = some (shift1 v w) := by
    rw [shiftGraph1_bEdge Δ v hw', hbw']; rfl
  have hcan : CanLambda21 (invLambda21 Δ w' w v hw' hw hne hbw' hbw hv1) v
      (shift1 v w) (shift1 v w') :=
    (canLambda21_def _ _ _ _).mpr
      ⟨by simp, by simp [mem_image_of_mem _ hw], by simp [mem_image_of_mem _ hw'],
        (shift1_ne v w).symm, hw10.symm, shift1_ne v w', by simp,
        by simp [shift1_ne v w], by simp, by simp [shift1_ne v w', hw10, hbw1]⟩
  have hV : (applyLambda21 (invLambda21 Δ w' w v hw' hw hne hbw' hbw hv1) v (shift1 v w)
      (shift1 v w') hcan).verts = (shiftGraph1 Δ v).verts := by
    rw [applyLambda21_verts, invLambda21_verts, ← shiftGraph1_verts,
      erase_insert (not_mem_shiftGraph1_verts Δ v)]
  refine ⟨hcan, ext_on_verts hV ?_ ?_⟩
  · intro u hu; rw [hV] at hu
    simp [show u ≠ v from fun h ↦ not_mem_shiftGraph1_verts Δ v (h ▸ hu)]
  · intro u hu; rw [hV] at hu
    have huv : u ≠ v := fun h ↦ not_mem_shiftGraph1_verts Δ v (h ▸ hu)
    rw [applyLambda21_bEdge, invLambda21_bEdge]; by_cases huw : u = shift1 v w
    · subst u; rw [shiftGraph1_bEdge Δ v hw, hbw]; simp
    · simp [huv, huw]

theorem invLambda21_combType {τ : CombType} (hn : 3 ≤ τ.n) (hl₂ : 0 < τ.l₂)
    {Δ : WeakLabeledGraph} (hτ : Δ.combType = tauAddLambda21 τ) {w' w v : ℕ} (hw' : w' ∈ Δ.verts)
    (hw : w ∈ Δ.verts) (hne : w' ≠ w) (hbw' : Δ.bEdge w' = some w) (hbw : Δ.bEdge w = none)
    (hv1 : 1 ≤ v) : (invLambda21 Δ w' w v hw' hw hne hbw' hbw hv1).combType = τ := by
  rcases applyLambda21_inv Δ w' w v hw' hw hne hbw' hbw hv1 with ⟨hcan, heq⟩
  have hc := (canLambda21_def _ _ _ _).mp hcan
  have hct := congrArg combType heq; rw [applyLambda21_combType, shiftGraph1_combType, hτ] at hct
  have h1 := congrArg CombType.n hct; have h2 := congrArg CombType.k₂ hct
  have h3 := congrArg CombType.k₃ hct; have h4 := congrArg CombType.l₂ hct
  have h5 := congrArg CombType.l₃ hct
  simp only [tauAddLambda21_n, tauAddLambda21_k₂, tauAddLambda21_k₃, tauAddLambda21_l₂,
    tauAddLambda21_l₃] at h1 h2 h3 h4 h5
  have hΓn : 3 ≤ (invLambda21 Δ w' w v hw' hw hne hbw' hbw hv1).combType.n := by
    rw [combType_n]
    exact card3 hc.1 hc.2.1 hc.2.2.1 hc.2.2.2.1 hc.2.2.2.2.1 hc.2.2.2.2.2.1
  have hΓl2 : 1 ≤ (invLambda21 Δ w' w v hw' hw hne hbw' hbw hv1).combType.l₂ := by
    rw [combType_l₂]; exact card_pos.mpr ⟨v, mem_filter.mpr ⟨hc.1, hc.2.2.2.2.2.2.1⟩⟩
  ext <;> omega

private noncomputable def lambda21To {τ : CombType}
    (q : Σ Γ : LabeledCRGraph τ,
      { v : ℕ // v ∈ Γ.1.verts ∧ Γ.1.aEdge v = some v ∧ ∃ w w', CanLambda21 Γ.1 v w w' }) :
    (Σ Δ : LabeledCRGraph (tauAddLambda21 τ),
      { p : ℕ × ℕ // p.1 ∈ Δ.1.verts ∧ p.2 ∈ Δ.1.verts ∧ p.1 ≠ p.2 ∧
        Δ.1.bEdge p.1 = some p.2 ∧ Δ.1.bEdge p.2 = none }) × Icc 1 τ.n :=
  let Γ := q.1; let v := q.2.1; have hex := q.2.2.2.2
  let w := hex.choose; let w' := hex.choose_spec.choose
  have hcan : CanLambda21 Γ.1 v w w' := hex.choose_spec.choose_spec
  have hc := (canLambda21_def _ _ _ _).mp hcan
  let Δ' := applyLambda21 Γ.1 v w w' hcan
  have hw_m : w ∈ Δ'.verts := by
    rw [applyLambda21_verts]; exact mem_erase.mpr ⟨hc.2.2.2.1.symm, hc.2.1⟩
  have hw'_m : w' ∈ Δ'.verts := by
    rw [applyLambda21_verts]; exact mem_erase.mpr ⟨hc.2.2.2.2.2.1, hc.2.2.1⟩
  (⟨⟨Δ'.norm, Δ'.norm_isProperlyLabeled, by rw [Δ'.norm_combType, applyLambda21_combType, Γ.2.2]⟩,
    ⟨(normMap Δ'.verts w', normMap Δ'.verts w),
      by rw [norm_verts, ← image_normMap]; exact mem_image_of_mem _ hw'_m,
      by rw [norm_verts, ← image_normMap]; exact mem_image_of_mem _ hw_m,
      fun h ↦ hc.2.2.2.2.1 (normMap_injOn Δ'.verts hw'_m hw_m h).symm,
      by rw [norm_bEdge Δ' hw'_m]
         simp [Δ', hc.2.2.2.2.2.1, hc.2.2.2.2.1.symm, hc.2.2.2.2.2.2.2.2.2],
      by rw [norm_bEdge Δ' hw_m]; simp [Δ']⟩⟩,
    ⟨v, by rw [← verts_cr Γ]; exact q.2.2.1⟩)

private noncomputable def lambda21Inv {τ : CombType} (hn : 3 ≤ τ.n) (hl₂ : 0 < τ.l₂)
    (q : (Σ Δ : LabeledCRGraph (tauAddLambda21 τ),
        { p : ℕ × ℕ // p.1 ∈ Δ.1.verts ∧ p.2 ∈ Δ.1.verts ∧ p.1 ≠ p.2 ∧
          Δ.1.bEdge p.1 = some p.2 ∧ Δ.1.bEdge p.2 = none }) × Icc 1 τ.n) :
    Σ Γ : LabeledCRGraph τ,
      { v : ℕ // v ∈ Γ.1.verts ∧ Γ.1.aEdge v = some v ∧ ∃ w w', CanLambda21 Γ.1 v w w' } :=
  let Δ := q.1.1; let w' := q.1.2.1.1; let w := q.1.2.1.2; let v := q.2.1
  have hp := q.1.2.2; have hvb := mem_Icc.mp q.2.2
  let Γ := invLambda21 Δ.1 w' w v hp.1 hp.2.1 hp.2.2.1 hp.2.2.2.1 hp.2.2.2.2 hvb.1
  have hV : Γ.verts = Icc 1 τ.n := by
    rw [invLambda21_verts, ← shiftGraph1_verts]
    exact insert_shiftGraph1_verts (by rw [verts_cr Δ, tauAddLambda21_n]) hvb.1 hvb.2
  ⟨⟨Γ, by rw [isProperlyLabeled_iff, hV, Nat.card_Icc]; simp,
    invLambda21_combType hn hl₂ Δ.2.2 hp.1 hp.2.1 hp.2.2.1 hp.2.2.2.1 hp.2.2.2.2 hvb.1⟩,
    ⟨v, by rw [hV]; exact q.2.2, by rw [invLambda21_aEdge]; simp, ⟨shift1 v w, shift1 v w',
      (applyLambda21_inv Δ.1 w' w v hp.1 hp.2.1 hp.2.2.1 hp.2.2.2.1 hp.2.2.2.2 hvb.1).1⟩⟩⟩

/-- **Lemma 3.2(1)**: Bijection established by $\lambda_{2,1}$-moves for $n \ge 3$, $\ell_2 > 0$. -/
noncomputable def lambda21Equiv (τ : CombType) (hn : 3 ≤ τ.n) (hl₂ : 0 < τ.l₂) :
    (Σ Γ : LabeledCRGraph τ,
        { v : ℕ // v ∈ Γ.1.verts ∧ Γ.1.aEdge v = some v ∧ ∃ w w', CanLambda21 Γ.1 v w w' }) ≃
      (Σ Δ : LabeledCRGraph (tauAddLambda21 τ),
        { p : ℕ × ℕ // p.1 ∈ Δ.1.verts ∧ p.2 ∈ Δ.1.verts ∧ p.1 ≠ p.2 ∧
          Δ.1.bEdge p.1 = some p.2 ∧ Δ.1.bEdge p.2 = none }) × Icc 1 τ.n where
  toFun := lambda21To
  invFun := lambda21Inv hn hl₂
  left_inv q := by
    rcases q with ⟨Γ, ⟨v, hv, hav, hex⟩⟩; dsimp only [lambda21To, lambda21Inv]
    set w := hex.choose; set w' := hex.choose_spec.choose
    have hcan : CanLambda21 Γ.1 v w w' := hex.choose_spec.choose_spec
    have hc := (canLambda21_def _ _ _ _).mp hcan
    set Δ' := applyLambda21 Γ.1 v w w' hcan; have hΓV : Γ.1.verts = Icc 1 τ.n := verts_cr Γ
    have hvb := mem_Icc.mp (hΓV ▸ hv)
    have hΔ'V : Δ'.verts = (Icc 1 τ.n).erase v := by rw [applyLambda21_verts, hΓV]
    have hsh : shiftGraph1 Δ'.norm v = Δ' := shiftGraph1_norm hΔ'V hvb.1 hvb.2
    have hsw : shift1 v (normMap Δ'.verts w) = w := by
      rw [hΔ'V]
      exact shift1_normMap_erase hvb.1 hvb.2 (mem_erase.mpr ⟨hc.2.2.2.1.symm, hΓV ▸ hc.2.1⟩)
    have hsw' : shift1 v (normMap Δ'.verts w') = w' := by
      rw [hΔ'V]
      exact shift1_normMap_erase hvb.1 hvb.2 (mem_erase.mpr ⟨hc.2.2.2.2.2.1, hΓV ▸ hc.2.2.1⟩)
    refine sigma_cr_ext ?_ rfl; apply ext_on_verts
    · rw [invLambda21_verts, ← shiftGraph1_verts, hsh, applyLambda21_verts, insert_erase hv]
    · intro u _; rw [invLambda21_aEdge, hsh, applyLambda21_aEdge]
      by_cases huv : u = v; · subst u; simp [hav]
      · simp [huv]
    · intro u _; rw [invLambda21_bEdge, hsw, hsw', hsh, applyLambda21_bEdge]
      by_cases huv : u = v; · subst u; simp [hc.2.2.2.2.2.2.2.2.1]
      · by_cases huw : u = w; · subst u; simp [huv, hc.2.2.2.2.2.2.2.1]
        · simp [huv, huw]
  right_inv q := by
    rcases q with ⟨⟨Δ, ⟨⟨w', w⟩, hw', hw, hne, hbw', hbw⟩⟩, ⟨v, hvI⟩⟩
    dsimp only [lambda21To, lambda21Inv]
    have hvb := mem_Icc.mp hvI
    have hΔV : Δ.1.verts = Icc 1 (τ.n - 1) := by rw [verts_cr Δ, tauAddLambda21_n]
    set Γ := invLambda21 Δ.1 w' w v hw' hw hne hbw' hbw hvb.1
    rcases applyLambda21_inv Δ.1 w' w v hw' hw hne hbw' hbw hvb.1 with ⟨hcan0, heq0⟩
    have hc0 := (canLambda21_def _ _ _ _).mp hcan0
    have hex : ∃ a b, CanLambda21 Γ v a b := ⟨shift1 v w, shift1 v w', hcan0⟩
    have hc1 := (canLambda21_def _ _ _ _).mp hex.choose_spec.choose_spec
    have hbE : hex.choose_spec.choose = shift1 v w' :=
      Option.some.inj (hc1.2.2.2.2.2.2.2.2.1.symm.trans hc0.2.2.2.2.2.2.2.2.1)
    have haE : hex.choose = shift1 v w :=
      Γ.bEdge_inj hc1.2.2.2.2.2.2.2.1 hc0.2.2.2.2.2.2.2.1
    have hΔ'E : applyLambda21 Γ v hex.choose hex.choose_spec.choose hex.choose_spec.choose_spec =
        shiftGraph1 Δ.1 v := by convert heq0 using 2
    have hnorm : (applyLambda21 Γ v hex.choose hex.choose_spec.choose
        hex.choose_spec.choose_spec).norm = Δ.1 := by rw [hΔ'E, norm_shiftGraph1 Δ.2.1]
    have hmap : (normMap (applyLambda21 Γ v hex.choose hex.choose_spec.choose
          hex.choose_spec.choose_spec).verts hex.choose_spec.choose,
        normMap (applyLambda21 Γ v hex.choose hex.choose_spec.choose
          hex.choose_spec.choose_spec).verts hex.choose) = (w', w) := by
      rw [hΔ'E, hbE, haE, shiftGraph1_verts, hΔV, image_shift1_Icc hvb.1 hvb.2,
        normMap_erase_shift1 hvb.1 hvb.2 (hΔV ▸ hw'),
        normMap_erase_shift1 hvb.1 hvb.2 (hΔV ▸ hw)]
    exact Prod.ext (sigma_cr_ext hnorm hmap) rfl

theorem lambda21Equiv_apply_fst_val (τ : CombType) (hn : 3 ≤ τ.n) (hl₂ : 0 < τ.l₂)
    (q : Σ Γ : LabeledCRGraph τ,
      { v : ℕ // v ∈ Γ.1.verts ∧ Γ.1.aEdge v = some v ∧ ∃ w w', CanLambda21 Γ.1 v w w' })
    (w w' : ℕ) (hcan : CanLambda21 q.1.1 q.2.1 w w') :
    ((lambda21Equiv τ hn hl₂ q).1.1 : WeakLabeledGraph) =
      (applyLambda21 q.1.1 q.2.1 w w' hcan).norm := by
  dsimp only [lambda21Equiv, lambda21To]
  have hex := q.2.2.2.2
  have hc1 := (canLambda21_def _ _ _ _).mp hex.choose_spec.choose_spec
  have hc2 := (canLambda21_def _ _ _ _).mp hcan
  have hw : hex.choose = w := q.1.1.bEdge_inj hc1.2.2.2.2.2.2.2.1 hc2.2.2.2.2.2.2.2.1
  have hw' : hex.choose_spec.choose = w' :=
    Option.some.inj (hc1.2.2.2.2.2.2.2.2.1.symm.trans hc2.2.2.2.2.2.2.2.2.1)
  subst hw; subst hw'; rfl

private lemma applyLambda22_inv (Δ : WeakLabeledGraph) (w' v w : ℕ) (dir : Bool)
    (hw' : w' ∈ Δ.verts) (haw' : Δ.aEdge w' = some w') (hvw : v ≠ w) (hv1 : 1 ≤ v) (hw1 : 1 ≤ w) :
    ∃ h : CanLambda22 (invLambda22 Δ w' v w dir hw' haw' hvw hv1 hw1) v w (shift2 v w w') dir,
      applyLambda22 (invLambda22 Δ w' v w dir hw' haw' hvw hv1 hw1) v w (shift2 v w w') dir h =
        shiftGraph2 Δ hvw := by
  have hcan : CanLambda22 (invLambda22 Δ w' v w dir hw' haw' hvw hv1 hw1) v w (shift2 v w w') dir :=
    (canLambda22_def _ _ _ _ _).mpr
      ⟨by simp, by simp, by simp [mem_image_of_mem _ hw'], hvw, (shift2_ne_right hvw w').symm,
        shift2_ne_left hvw w', by simp, by simp [hvw.symm], by cases dir <;> simp [hvw, hvw.symm]⟩
  have hvNot : v ∉ insert w (shiftGraph2 Δ hvw).verts := by
    rw [mem_insert, not_or]; exact ⟨hvw, not_mem_shiftGraph2_verts_left Δ hvw⟩
  have hV : (applyLambda22 (invLambda22 Δ w' v w dir hw' haw' hvw hv1 hw1) v w (shift2 v w w') dir
      hcan).verts = (shiftGraph2 Δ hvw).verts := by
    rw [applyLambda22_verts, invLambda22_verts, ← shiftGraph2_verts Δ hvw,
      erase_insert hvNot, erase_insert (not_mem_shiftGraph2_verts_right Δ hvw)]
  refine ⟨hcan, ext_on_verts hV ?_ ?_⟩
  · intro u hu; rw [hV] at hu
    have huv : u ≠ v := fun h ↦ not_mem_shiftGraph2_verts_left Δ hvw (h ▸ hu)
    have huw : u ≠ w := fun h ↦ not_mem_shiftGraph2_verts_right Δ hvw (h ▸ hu)
    rw [applyLambda22_aEdge, invLambda22_aEdge]; by_cases huw1 : u = shift2 v w w'
    · subst u; simp [huv, huw, shiftGraph2_aEdge Δ hvw hw', haw']
    · simp [huv, huw, huw1]
  · intro u hu; rw [hV] at hu
    have huv : u ≠ v := fun h ↦ not_mem_shiftGraph2_verts_left Δ hvw (h ▸ hu)
    have huw : u ≠ w := fun h ↦ not_mem_shiftGraph2_verts_right Δ hvw (h ▸ hu)
    cases dir <;> simp [huv, huw]

theorem invLambda22_combType {τ : CombType} (hn : 3 ≤ τ.n) (hk₂ : 1 ≤ τ.k₂) (hk₃ : 1 ≤ τ.k₃)
    {Δ : WeakLabeledGraph} (hτ : Δ.combType = tauAddLambda22 τ) {w' v w : ℕ} {dir : Bool}
    (hw' : w' ∈ Δ.verts) (haw' : Δ.aEdge w' = some w') (hvw : v ≠ w) (hv1 : 1 ≤ v) (hw1 : 1 ≤ w) :
    (invLambda22 Δ w' v w dir hw' haw' hvw hv1 hw1).combType = τ := by
  classical
  rcases applyLambda22_inv Δ w' v w dir hw' haw' hvw hv1 hw1 with ⟨hcan, heq⟩
  have hc := (canLambda22_def _ _ _ _ _).mp hcan
  have hct := congrArg combType heq; rw [applyLambda22_combType, shiftGraph2_combType, hτ] at hct
  have h1 := congrArg CombType.n hct; have h2 := congrArg CombType.k₂ hct
  have h3 := congrArg CombType.k₃ hct; have h4 := congrArg CombType.l₂ hct
  have h5 := congrArg CombType.l₃ hct
  simp only [tauAddLambda22_n, tauAddLambda22_k₂, tauAddLambda22_k₃, tauAddLambda22_l₂,
    tauAddLambda22_l₃] at h1 h2 h3 h4 h5
  have hΓn : 3 ≤ (invLambda22 Δ w' v w dir hw' haw' hvw hv1 hw1).combType.n := by
    rw [combType_n]
    exact card3 hc.1 hc.2.1 hc.2.2.1 hc.2.2.2.1 hc.2.2.2.2.1 hc.2.2.2.2.2.1
  have hΓk2 : 1 ≤ (invLambda22 Δ w' v w dir hw' haw' hvw hv1 hw1).combType.k₂ :=
    k2_pos_isoA hc.2.1 hc.2.2.1 hc.2.2.2.2.1 hc.2.2.2.2.2.2.2.1
  have hΓk3 : 1 ≤ (invLambda22 Δ w' v w dir hw' haw' hvw hv1 hw1).combType.k₃ := by
    rw [combType_k₃]; have hb := hc.2.2.2.2.2.2.2.2; cases dir with
    | true =>
      simp only [↓reduceIte] at hb
      exact card_pos.mpr ⟨v, mem_filter.mpr ⟨hc.1, w, hvw.symm, hb.1, hb.2⟩⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hb
      exact card_pos.mpr ⟨w, mem_filter.mpr ⟨hc.2.1, v, hvw, hb.1, hb.2⟩⟩
  ext <;> omega

private lemma canLambda22_uniq {Γ : WeakLabeledGraph} {v w₁ w₁' w₂ w₂' : ℕ} {d₁ d₂ : Bool}
    (h₁ : CanLambda22 Γ v w₁ w₁' d₁) (h₂ : CanLambda22 Γ v w₂ w₂' d₂) :
    w₁ = w₂ ∧ w₁' = w₂' ∧ d₁ = d₂ := by
  have hc₁ := (canLambda22_def _ _ _ _ _).mp h₁; have hc₂ := (canLambda22_def _ _ _ _ _).mp h₂
  have hb₁ := hc₁.2.2.2.2.2.2.2.2; have hb₂ := hc₂.2.2.2.2.2.2.2.2
  have hd : d₁ = d₂ := by
    cases d₁ <;> cases d₂ <;> simp only [↓reduceIte, Bool.false_eq_true] at hb₁ hb₂
    · rfl
    · rw [hb₁.2] at hb₂; simp at hb₂
    · rw [hb₂.2] at hb₁; simp at hb₁
    · rfl
  subst hd
  have hw : w₁ = w₂ := by
    cases d₁ <;> simp only [↓reduceIte, Bool.false_eq_true] at hb₁ hb₂
    exacts [Γ.bEdge_inj hb₁.1 hb₂.1, Option.some.inj (hb₁.1.symm.trans hb₂.1)]
  subst hw
  exact ⟨rfl, Option.some.inj (hc₁.2.2.2.2.2.2.2.1.symm.trans hc₂.2.2.2.2.2.2.2.1), rfl⟩

private noncomputable def lambda22To {τ : CombType}
    (q : Σ Γ : LabeledCRGraph τ,
      { v : ℕ // v ∈ Γ.1.verts ∧ Γ.1.aEdge v = some v ∧ ∃ w w' dir, CanLambda22 Γ.1 v w w' dir }) :
    (Σ Δ : LabeledCRGraph (tauAddLambda22 τ),
      { w' : ℕ // w' ∈ Δ.1.verts ∧ Δ.1.aEdge w' = some w' }) ×
      { p : ℕ × ℕ // p.1 ∈ Icc 1 τ.n ∧ p.2 ∈ Icc 1 τ.n ∧ p.1 ≠ p.2 } × Bool :=
  let Γ := q.1; let v := q.2.1; have hex := q.2.2.2.2
  let w := hex.choose; let w' := hex.choose_spec.choose
  let dir := hex.choose_spec.choose_spec.choose
  have hcan : CanLambda22 Γ.1 v w w' dir := hex.choose_spec.choose_spec.choose_spec
  have hc := (canLambda22_def _ _ _ _ _).mp hcan
  let Δ' := applyLambda22 Γ.1 v w w' dir hcan
  have hw'_m : w' ∈ Δ'.verts := by
    rw [applyLambda22_verts]
    exact mem_erase.mpr ⟨hc.2.2.2.2.1.symm, mem_erase.mpr ⟨hc.2.2.2.2.2.1, hc.2.2.1⟩⟩
  (⟨⟨Δ'.norm, Δ'.norm_isProperlyLabeled, by rw [Δ'.norm_combType, applyLambda22_combType, Γ.2.2]⟩,
    ⟨normMap Δ'.verts w', by rw [norm_verts, ← image_normMap]; exact mem_image_of_mem _ hw'_m,
      by rw [norm_aEdge Δ' hw'_m]; simp [Δ', hc.2.2.2.2.2.1, hc.2.2.2.2.1.symm]⟩⟩,
    ⟨(v, w), by rw [← verts_cr Γ]; exact q.2.2.1,
      by rw [← verts_cr Γ]; exact hc.2.1, hc.2.2.2.1⟩, dir)

private lemma invLambda22_applyLambda22_eq {Γ : WeakLabeledGraph} {n v w w' : ℕ} {dir : Bool}
    (hΓV : Γ.verts = Icc 1 n) (hcan : CanLambda22 Γ v w w' dir)
    (hw' : normMap (applyLambda22 Γ v w w' dir hcan).verts w' ∈
      (applyLambda22 Γ v w w' dir hcan).norm.verts)
    (haw' : (applyLambda22 Γ v w w' dir hcan).norm.aEdge
      (normMap (applyLambda22 Γ v w w' dir hcan).verts w') =
      some (normMap (applyLambda22 Γ v w w' dir hcan).verts w'))
    (hvw : v ≠ w) (hv1 : 1 ≤ v) (hw1 : 1 ≤ w) :
    invLambda22 (applyLambda22 Γ v w w' dir hcan).norm
      (normMap (applyLambda22 Γ v w w' dir hcan).verts w') v w dir hw' haw' hvw hv1 hw1 = Γ := by
  have hc := (canLambda22_def _ _ _ _ _).mp hcan
  have hvb := mem_Icc.mp (hΓV ▸ hc.1); have hwb := mem_Icc.mp (hΓV ▸ hc.2.1)
  have hΔ'V : (applyLambda22 Γ v w w' dir hcan).verts = ((Icc 1 n).erase v).erase w := by
    rw [applyLambda22_verts, hΓV]
  have hsh : shiftGraph2 (applyLambda22 Γ v w w' dir hcan).norm hvw =
      applyLambda22 Γ v w w' dir hcan :=
    shiftGraph2_norm hΔ'V hvw hvb.1 hvb.2 hwb.1 hwb.2
  have hsw' : shift2 v w (normMap (applyLambda22 Γ v w w' dir hcan).verts w') = w' := by
    rw [hΔ'V]; exact shift2_normMap_erase2 hvw hvb.1 hvb.2 hwb.1 hwb.2
      (mem_erase.mpr ⟨hc.2.2.2.2.1.symm, mem_erase.mpr ⟨hc.2.2.2.2.2.1, hΓV ▸ hc.2.2.1⟩⟩)
  apply ext_on_verts
  · rw [invLambda22_verts, ← shiftGraph2_verts _ hvw, hsh, applyLambda22_verts,
      insert_erase (mem_erase.mpr ⟨hvw.symm, hc.2.1⟩), insert_erase hc.1]
  · intro u _; rw [invLambda22_aEdge, hsw', hsh, applyLambda22_aEdge]
    by_cases huv : u = v; · subst u; simp [hc.2.2.2.2.2.2.1]
    · by_cases huw : u = w; · subst u; simp [huv, hc.2.2.2.2.2.2.2.1]
      · by_cases huw' : u = w'
        · subst u; simp [huv, huw, Γ.aEdge_symm hc.2.2.2.2.2.2.2.1]
        · simp [huv, huw, huw']
  · intro u _; rw [invLambda22_bEdge, hsh, applyLambda22_bEdge]
    have hb := hc.2.2.2.2.2.2.2.2
    by_cases huv : u = v
    · subst u; cases dir <;> simp only [↓reduceIte, Bool.false_eq_true] at hb ⊢ <;>
        simp [hvw, hb.1, hb.2]
    · by_cases huw : u = w
      · subst u; cases dir <;> simp only [↓reduceIte, Bool.false_eq_true] at hb ⊢ <;>
          simp [hvw.symm, hb.1, hb.2]
      · cases dir <;> simp [huv, huw]

private noncomputable def lambda22Inv {τ : CombType} (hn : 3 ≤ τ.n) (hk₂ : 1 ≤ τ.k₂)
    (hk₃ : 1 ≤ τ.k₃)
    (q : (Σ Δ : LabeledCRGraph (tauAddLambda22 τ),
        { w' : ℕ // w' ∈ Δ.1.verts ∧ Δ.1.aEdge w' = some w' }) ×
      { p : ℕ × ℕ // p.1 ∈ Icc 1 τ.n ∧ p.2 ∈ Icc 1 τ.n ∧ p.1 ≠ p.2 } × Bool) :
    Σ Γ : LabeledCRGraph τ,
      { v : ℕ // v ∈ Γ.1.verts ∧ Γ.1.aEdge v = some v ∧ ∃ w w' dir, CanLambda22 Γ.1 v w w' dir } :=
  let Δ := q.1.1; let w' := q.1.2.1; let v := q.2.1.1.1; let w := q.2.1.1.2; let dir := q.2.2
  have hp := q.2.1.2; have hvb := mem_Icc.mp hp.1; have hwb := mem_Icc.mp hp.2.1
  let Γ := invLambda22 Δ.1 w' v w dir q.1.2.2.1 q.1.2.2.2 hp.2.2 hvb.1 hwb.1
  have hV : Γ.verts = Icc 1 τ.n := by
    rw [invLambda22_verts, ← shiftGraph2_verts Δ.1 hp.2.2]
    exact insert_shiftGraph2_verts (by rw [verts_cr Δ, tauAddLambda22_n])
      hp.2.2 hvb.1 hvb.2 hwb.1 hwb.2
  ⟨⟨Γ, by rw [isProperlyLabeled_iff, hV, Nat.card_Icc]; simp,
    invLambda22_combType hn hk₂ hk₃ Δ.2.2 q.1.2.2.1 q.1.2.2.2 hp.2.2 hvb.1 hwb.1⟩,
    ⟨v, by rw [hV]; exact hp.1, by rw [invLambda22_aEdge]; simp, ⟨w, shift2 v w w', dir,
      (applyLambda22_inv Δ.1 w' v w dir q.1.2.2.1 q.1.2.2.2 hp.2.2 hvb.1 hwb.1).1⟩⟩⟩

/-- **Lemma 3.2(2)**: Bijection established by $\lambda_{2,2}$-moves for $n \ge 3$, $k_2 \ge 1$,
$k_3 \ge 1$. -/
noncomputable def lambda22Equiv (τ : CombType) (hn : 3 ≤ τ.n) (hk₂ : 1 ≤ τ.k₂) (hk₃ : 1 ≤ τ.k₃) :
    (Σ Γ : LabeledCRGraph τ,
        { v : ℕ // v ∈ Γ.1.verts ∧ Γ.1.aEdge v = some v ∧
          ∃ w w' dir, CanLambda22 Γ.1 v w w' dir }) ≃
      (Σ Δ : LabeledCRGraph (tauAddLambda22 τ),
        { w' : ℕ // w' ∈ Δ.1.verts ∧ Δ.1.aEdge w' = some w' }) ×
        { p : ℕ × ℕ // p.1 ∈ Icc 1 τ.n ∧ p.2 ∈ Icc 1 τ.n ∧ p.1 ≠ p.2 } × Bool where
  toFun := lambda22To
  invFun := lambda22Inv hn hk₂ hk₃
  left_inv q := by
    rcases q with ⟨Γ, ⟨v, hv, hav, hex⟩⟩
    refine sigma_cr_ext ?_ rfl
    dsimp only [lambda22To, lambda22Inv]
    exact invLambda22_applyLambda22_eq (verts_cr Γ) _ _ _ _ _ _
  right_inv q := by
    rcases q with ⟨⟨Δ, ⟨w', hw', haw'⟩⟩, ⟨⟨v, w⟩, hvI, hwI, hvw⟩, dir⟩
    dsimp only [lambda22To, lambda22Inv]
    have hvb := mem_Icc.mp hvI; have hwb := mem_Icc.mp hwI
    have hΔV : Δ.1.verts = Icc 1 (τ.n - 2) := by rw [verts_cr Δ, tauAddLambda22_n]
    set Γ := invLambda22 Δ.1 w' v w dir hw' haw' hvw hvb.1 hwb.1
    rcases applyLambda22_inv Δ.1 w' v w dir hw' haw' hvw hvb.1 hwb.1 with ⟨hcan0, heq0⟩
    have hex : ∃ a b d, CanLambda22 Γ v a b d := ⟨w, shift2 v w w', dir, hcan0⟩
    have ⟨hwa, hwb', hwd⟩ := canLambda22_uniq hex.choose_spec.choose_spec.choose_spec hcan0
    have hΔ'E : applyLambda22 Γ v hex.choose hex.choose_spec.choose
        hex.choose_spec.choose_spec.choose hex.choose_spec.choose_spec.choose_spec =
        shiftGraph2 Δ.1 hvw := by convert heq0 using 2
    have hnorm : (applyLambda22 Γ v hex.choose hex.choose_spec.choose
        hex.choose_spec.choose_spec.choose hex.choose_spec.choose_spec.choose_spec).norm = Δ.1 := by
      rw [hΔ'E, norm_shiftGraph2 Δ.2.1 hvw]
    have hmap : normMap (applyLambda22 Γ v hex.choose hex.choose_spec.choose
        hex.choose_spec.choose_spec.choose hex.choose_spec.choose_spec.choose_spec).verts
        hex.choose_spec.choose = w' := by
      rw [hΔ'E, hwb', shiftGraph2_verts, hΔV, image_shift2_Icc hvw hvb.1 hvb.2 hwb.1 hwb.2,
        normMap_erase2_shift2 hvw hvb.1 hvb.2 hwb.1 hwb.2 (hΔV ▸ hw')]
    exact Prod.ext (sigma_cr_ext hnorm hmap)
      (Prod.ext (Subtype.ext (Prod.ext rfl hwa)) hwd)

theorem lambda22Equiv_apply_fst_val (τ : CombType) (hn : 3 ≤ τ.n) (hk₂ : 1 ≤ τ.k₂)
    (hk₃ : 1 ≤ τ.k₃)
    (q : Σ Γ : LabeledCRGraph τ,
      { v : ℕ // v ∈ Γ.1.verts ∧ Γ.1.aEdge v = some v ∧ ∃ w w' dir, CanLambda22 Γ.1 v w w' dir })
    (w w' : ℕ) (dir : Bool) (hcan : CanLambda22 q.1.1 q.2.1 w w' dir) :
    ((lambda22Equiv τ hn hk₂ hk₃ q).1.1 : WeakLabeledGraph) =
      (applyLambda22 q.1.1 q.2.1 w w' dir hcan).norm := by
  dsimp only [lambda22Equiv, lambda22To]
  have hex := q.2.2.2.2
  have ⟨hw, hw', hd⟩ := canLambda22_uniq hex.choose_spec.choose_spec.choose_spec hcan
  subst hw; subst hw'; subst hd; rfl

private lemma applyKappa3_inv (Δ : WeakLabeledGraph) (u₁ u₂ v w : ℕ) (eps : Bool)
    (hu₁ : u₁ ∈ Δ.verts) (hu₂ : u₂ ∈ Δ.verts) (hu12 : u₁ ≠ u₂) (ha12 : Δ.aEdge u₁ = some u₂)
    (hvw : v ≠ w) (hv1 : 1 ≤ v) (hw1 : 1 ≤ w) :
    let v' := shift2 v w (if eps then u₁ else u₂); let w' := shift2 v w (if eps then u₂ else u₁)
    ∃ h : CanKappa3 (invKappa3 Δ u₁ u₂ v w eps hu₁ hu₂ hu12 ha12 hvw hv1 hw1) v w v' w',
      applyKappa3 (invKappa3 Δ u₁ u₂ v w eps hu₁ hu₂ hu12 ha12 hvw hv1 hw1) v w v' w' h =
        shiftGraph2 Δ hvw := by
  intro v' w'
  have hv'w' : v' ≠ w' := fun h ↦ by
    have := (shift2_strictMono hvw).injective h; cases eps <;> simp_all
  have hv'_m : v' ∈ (shiftGraph2 Δ hvw).verts := by
    rw [shiftGraph2_verts]; exact mem_image_of_mem _ (by cases eps <;> simpa)
  have hw'_m : w' ∈ (shiftGraph2 Δ hvw).verts := by
    rw [shiftGraph2_verts]; exact mem_image_of_mem _ (by cases eps <;> simpa)
  have hcan : CanKappa3 (invKappa3 Δ u₁ u₂ v w eps hu₁ hu₂ hu12 ha12 hvw hv1 hw1) v w v' w' :=
    (canKappa3_def _ _ _ _ _).mpr
      ⟨by simp, by simp,
        by rw [invKappa3_verts, ← shiftGraph2_verts Δ hvw]
           exact mem_insert_of_mem (mem_insert_of_mem hv'_m),
        by rw [invKappa3_verts, ← shiftGraph2_verts Δ hvw]
           exact mem_insert_of_mem (mem_insert_of_mem hw'_m),
        hvw, (shift2_ne_left hvw _).symm, (shift2_ne_left hvw _).symm,
        (shift2_ne_right hvw _).symm, (shift2_ne_right hvw _).symm, hv'w',
        by simp, by simp [hvw.symm], by simp [v'], by simp [w', hvw.symm]⟩
  have hvNot : v ∉ insert w (shiftGraph2 Δ hvw).verts := by
    rw [mem_insert, not_or]; exact ⟨hvw, not_mem_shiftGraph2_verts_left Δ hvw⟩
  have hV : (applyKappa3 (invKappa3 Δ u₁ u₂ v w eps hu₁ hu₂ hu12 ha12 hvw hv1 hw1) v w v' w'
      hcan).verts = (shiftGraph2 Δ hvw).verts := by
    rw [applyKappa3_verts, invKappa3_verts, ← shiftGraph2_verts Δ hvw,
      erase_insert hvNot, erase_insert (not_mem_shiftGraph2_verts_right Δ hvw)]
  refine ⟨hcan, ext_on_verts hV ?_ ?_⟩
  · intro u hu; rw [hV] at hu
    have huv : u ≠ v := fun h ↦ not_mem_shiftGraph2_verts_left Δ hvw (h ▸ hu)
    have huw : u ≠ w := fun h ↦ not_mem_shiftGraph2_verts_right Δ hvw (h ▸ hu)
    rw [applyKappa3_aEdge, invKappa3_aEdge]; by_cases huv' : u = v'
    · subst u; simp only [huv, huw, or_self, ↓reduceIte, v', w']
      cases eps <;> simp only [↓reduceIte, Bool.false_eq_true]
      · rw [shiftGraph2_aEdge Δ hvw hu₂, Δ.aEdge_symm ha12]; rfl
      · rw [shiftGraph2_aEdge Δ hvw hu₁, ha12]; rfl
    · by_cases huw' : u = w'
      · subst u; simp only [huv, huw, or_self, ↓reduceIte, hv'w'.symm, v', w']
        cases eps <;> simp only [↓reduceIte, Bool.false_eq_true]
        · rw [shiftGraph2_aEdge Δ hvw hu₁, ha12]; rfl
        · rw [shiftGraph2_aEdge Δ hvw hu₂, Δ.aEdge_symm ha12]; rfl
      · simp [huv, huw, huv', huw', v', w']
  · intro u hu; rw [hV] at hu
    have huv : u ≠ v := fun h ↦ not_mem_shiftGraph2_verts_left Δ hvw (h ▸ hu)
    have huw : u ≠ w := fun h ↦ not_mem_shiftGraph2_verts_right Δ hvw (h ▸ hu)
    simp [huv, huw]

theorem invKappa3_combType {τ : CombType} (hn : 4 ≤ τ.n) (hl₂ : τ.l₂ = 0) (hk₃ : 0 < τ.k₃)
    {Δ : WeakLabeledGraph} (hτ : Δ.combType = tauAddKappa3 τ) {u₁ u₂ v w : ℕ} {eps : Bool}
    (hu₁ : u₁ ∈ Δ.verts) (hu₂ : u₂ ∈ Δ.verts) (hu12 : u₁ ≠ u₂) (ha12 : Δ.aEdge u₁ = some u₂)
    (hvw : v ≠ w) (hv1 : 1 ≤ v) (hw1 : 1 ≤ w) :
    (invKappa3 Δ u₁ u₂ v w eps hu₁ hu₂ hu12 ha12 hvw hv1 hw1).combType = τ := by
  classical
  rcases applyKappa3_inv Δ u₁ u₂ v w eps hu₁ hu₂ hu12 ha12 hvw hv1 hw1 with ⟨hcan, heq⟩
  have hc := (canKappa3_def _ _ _ _ _).mp hcan
  have hct := congrArg combType heq; rw [applyKappa3_combType, shiftGraph2_combType, hτ] at hct
  have h1 := congrArg CombType.n hct; have h2 := congrArg CombType.k₂ hct
  have h3 := congrArg CombType.k₃ hct; have h4 := congrArg CombType.l₂ hct
  have h5 := congrArg CombType.l₃ hct
  simp only [tauAddKappa3_n, tauAddKappa3_k₂, tauAddKappa3_k₃, tauAddKappa3_l₂,
    tauAddKappa3_l₃] at h1 h2 h3 h4 h5
  have hΓn : 4 ≤ (invKappa3 Δ u₁ u₂ v w eps hu₁ hu₂ hu12 ha12 hvw hv1 hw1).combType.n := by
    rw [combType_n]
    exact card4 hc.1 hc.2.1 hc.2.2.1 hc.2.2.2.1 hc.2.2.2.2.1
      hc.2.2.2.2.2.1 hc.2.2.2.2.2.2.1 hc.2.2.2.2.2.2.2.1 hc.2.2.2.2.2.2.2.2.1
      hc.2.2.2.2.2.2.2.2.2.1
  have hΓk2 : 1 ≤ (invKappa3 Δ u₁ u₂ v w eps hu₁ hu₂ hu12 ha12 hvw hv1 hw1).combType.k₂ :=
    k2_pos_isoA hc.1 hc.2.2.1 hc.2.2.2.2.2.1 hc.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hΓk3 : 1 ≤ (invKappa3 Δ u₁ u₂ v w eps hu₁ hu₂ hu12 ha12 hvw hv1 hw1).combType.k₃ := by
    rw [combType_k₃]; exact card_pos.mpr ⟨v, mem_filter.mpr ⟨hc.1, w, hvw.symm,
      hc.2.2.2.2.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2.2.2.2.2.1⟩⟩
  have hΔ := Δ.two_mul_k₂_add_l₂; rw [hτ, tauAddKappa3_k₂, tauAddKappa3_l₂] at hΔ
  have hΔn := combType_n Δ; rw [hτ, tauAddKappa3_n] at hΔn
  ext <;> omega

private lemma invKappa3_applyKappa3_eq {Γ : WeakLabeledGraph} {n v w v' w' : ℕ}
    (hΓV : Γ.verts = Icc 1 n) (hcan : CanKappa3 Γ v w v' w')
    {eps : Bool} {u₁ u₂ : ℕ}
    (hu₁ : u₁ ∈ (applyKappa3 Γ v w v' w' hcan).norm.verts)
    (hu₂ : u₂ ∈ (applyKappa3 Γ v w v' w' hcan).norm.verts)
    (hu12 : u₁ ≠ u₂)
    (ha12 : (applyKappa3 Γ v w v' w' hcan).norm.aEdge u₁ = some u₂)
    (hvw : v ≠ w) (hv1 : 1 ≤ v) (hw1 : 1 ≤ w)
    (he1 : shift2 v w (if eps then u₁ else u₂) = v')
    (he2 : shift2 v w (if eps then u₂ else u₁) = w') :
    invKappa3 (applyKappa3 Γ v w v' w' hcan).norm u₁ u₂ v w eps
      hu₁ hu₂ hu12 ha12 hvw hv1 hw1 = Γ := by
  have hc := (canKappa3_def _ _ _ _ _).mp hcan
  have hvb := mem_Icc.mp (hΓV ▸ hc.1); have hwb := mem_Icc.mp (hΓV ▸ hc.2.1)
  have hΔ'V : (applyKappa3 Γ v w v' w' hcan).verts = ((Icc 1 n).erase v).erase w := by
    rw [applyKappa3_verts, hΓV]
  have hsh : shiftGraph2 (applyKappa3 Γ v w v' w' hcan).norm hvw =
      applyKappa3 Γ v w v' w' hcan :=
    shiftGraph2_norm hΔ'V hvw hvb.1 hvb.2 hwb.1 hwb.2
  apply ext_on_verts
  · rw [invKappa3_verts, ← shiftGraph2_verts _ hvw, hsh, applyKappa3_verts,
      insert_erase (mem_erase.mpr ⟨hvw.symm, hc.2.1⟩), insert_erase hc.1]
  · intro u _; rw [invKappa3_aEdge, he1, he2, hsh, applyKappa3_aEdge]
    by_cases huv : u = v; · subst u; simp only [↓reduceIte, hc.2.2.2.2.2.2.2.2.2.2.2.2.1]
    · by_cases huw : u = w
      · subst u; simp only [huv, ↓reduceIte, hc.2.2.2.2.2.2.2.2.2.2.2.2.2]
      · by_cases huv' : u = v'
        · subst u
          simp only [huv, huw, ↓reduceIte, Γ.aEdge_symm hc.2.2.2.2.2.2.2.2.2.2.2.2.1]
        · by_cases huw' : u = w'
          · subst u
            simp only [huv, huw, huv', ↓reduceIte, Γ.aEdge_symm hc.2.2.2.2.2.2.2.2.2.2.2.2.2]
          · simp only [huv, huw, huv', huw', or_self, ↓reduceIte]
  · intro u _; rw [invKappa3_bEdge, hsh, applyKappa3_bEdge]
    by_cases huv : u = v; · subst u; simp only [↓reduceIte, hc.2.2.2.2.2.2.2.2.2.2.1]
    · by_cases huw : u = w; · subst u; simp only [huv, ↓reduceIte, hc.2.2.2.2.2.2.2.2.2.2.2.1]
      · simp only [huv, huw, or_self, ↓reduceIte]

private noncomputable def kappa3To {τ : CombType} (hn : 4 ≤ τ.n) (hl₂ : τ.l₂ = 0)
    (q : Σ Γ : LabeledCRGraph τ,
      { p : ℕ × ℕ // p.1 ∈ Γ.1.verts ∧ p.2 ∈ Γ.1.verts ∧ p.1 ≠ p.2 ∧
        Γ.1.bEdge p.1 = some p.2 ∧ Γ.1.bEdge p.2 = none }) :
    (Σ Δ : LabeledCRGraph (tauAddKappa3 τ),
      { p : ℕ × ℕ // p.1 ∈ Δ.1.verts ∧ p.2 ∈ Δ.1.verts ∧ p.1 < p.2 ∧
        Δ.1.aEdge p.1 = some p.2 }) ×
      { p : ℕ × ℕ // p.1 ∈ Icc 1 τ.n ∧ p.2 ∈ Icc 1 τ.n ∧ p.1 ≠ p.2 } × Bool :=
  let Γ := q.1; let v := q.2.1.1; let w := q.2.1.2; have hp := q.2.2
  have hex := canKappa3_of_isolatedB (by rw [card_cr Γ]; exact hn)
    (by rw [Γ.2.2]; exact hl₂) hp.1 hp.2.1 hp.2.2.1 hp.2.2.2.1 hp.2.2.2.2
  let v' := hex.choose; let w' := hex.choose_spec.choose
  have hcan : CanKappa3 Γ.1 v w v' w' := hex.choose_spec.choose_spec
  have hc := (canKappa3_def _ _ _ _ _).mp hcan
  let Δ' := applyKappa3 Γ.1 v w v' w' hcan
  have hv'_m : v' ∈ Δ'.verts := by
    rw [applyKappa3_verts]
    exact mem_erase.mpr ⟨hc.2.2.2.2.2.2.2.1.symm, mem_erase.mpr ⟨hc.2.2.2.2.2.1.symm, hc.2.2.1⟩⟩
  have hw'_m : w' ∈ Δ'.verts := by
    rw [applyKappa3_verts]
    exact mem_erase.mpr ⟨hc.2.2.2.2.2.2.2.2.1.symm,
      mem_erase.mpr ⟨hc.2.2.2.2.2.2.1.symm, hc.2.2.2.1⟩⟩
  let eps : Bool := decide (v' < w')
  let u₁ := normMap Δ'.verts (if eps then v' else w')
  let u₂ := normMap Δ'.verts (if eps then w' else v')
  have hu_lt : u₁ < u₂ := by
    dsimp only [u₁, u₂, eps]; by_cases hlt : v' < w'
    · simp only [hlt, decide_true, ↓reduceIte]; exact normMap_strictMonoOn Δ'.verts hv'_m hw'_m hlt
    · have hgt : w' < v' := lt_of_le_of_ne (Nat.not_lt.mp hlt) hc.2.2.2.2.2.2.2.2.2.1.symm
      simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte]
      exact normMap_strictMonoOn Δ'.verts hw'_m hv'_m hgt
  have hu_a : Δ'.norm.aEdge u₁ = some u₂ := by
    dsimp only [u₁, u₂, eps]; by_cases hlt : v' < w'
    · simp only [hlt, decide_true, ↓reduceIte]; rw [norm_aEdge Δ' hv'_m]
      simp [Δ', hc.2.2.2.2.2.1.symm, hc.2.2.2.2.2.2.2.1.symm]
    · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte]; rw [norm_aEdge Δ' hw'_m]
      simp [Δ', hc.2.2.2.2.2.2.1.symm, hc.2.2.2.2.2.2.2.2.1.symm, hc.2.2.2.2.2.2.2.2.2.1.symm]
  (⟨⟨Δ'.norm, Δ'.norm_isProperlyLabeled, by rw [Δ'.norm_combType, applyKappa3_combType, Γ.2.2]⟩,
    ⟨(u₁, u₂),
      by rw [norm_verts, ← image_normMap]; exact mem_image_of_mem _ (by cases eps <;> simpa),
      by rw [norm_verts, ← image_normMap]; exact mem_image_of_mem _ (by cases eps <;> simpa),
      hu_lt, hu_a⟩⟩,
    ⟨(v, w), by rw [← verts_cr Γ]; exact hp.1, by rw [← verts_cr Γ]; exact hp.2.1, hp.2.2.1⟩, eps)

private lemma kappa3To_eq {τ : CombType} (hn : 4 ≤ τ.n) (hl₂ : τ.l₂ = 0)
    (q : Σ Γ : LabeledCRGraph τ,
      { p : ℕ × ℕ // p.1 ∈ Γ.1.verts ∧ p.2 ∈ Γ.1.verts ∧ p.1 ≠ p.2 ∧
        Γ.1.bEdge p.1 = some p.2 ∧ Γ.1.bEdge p.2 = none })
    {v' w' : ℕ} (hcan : CanKappa3 q.1.1 q.2.1.1 q.2.1.2 v' w') :
    let Δ' := applyKappa3 q.1.1 q.2.1.1 q.2.1.2 v' w' hcan
    let eps : Bool := decide (v' < w')
    (kappa3To hn hl₂ q).1.1.1 = Δ'.norm ∧
    (kappa3To hn hl₂ q).1.2.1 =
      (normMap Δ'.verts (if eps then v' else w'), normMap Δ'.verts (if eps then w' else v')) ∧
    (kappa3To hn hl₂ q).2.1.1 = q.2.1 ∧
    (kappa3To hn hl₂ q).2.2 = eps := by
  dsimp only [kappa3To]
  have hex := canKappa3_of_isolatedB (by rw [card_cr q.1]; exact hn)
    (by rw [q.1.2.2]; exact hl₂) q.2.2.1 q.2.2.2.1 q.2.2.2.2.1 q.2.2.2.2.2.1 q.2.2.2.2.2.2
  have hc1 := (canKappa3_def _ _ _ _ _).mp hex.choose_spec.choose_spec
  have hc2 := (canKappa3_def _ _ _ _ _).mp hcan
  have hv' : hex.choose = v' :=
    Option.some.inj (hc1.2.2.2.2.2.2.2.2.2.2.2.2.1.symm.trans hc2.2.2.2.2.2.2.2.2.2.2.2.2.1)
  have hw' : hex.choose_spec.choose = w' :=
    Option.some.inj (hc1.2.2.2.2.2.2.2.2.2.2.2.2.2.symm.trans hc2.2.2.2.2.2.2.2.2.2.2.2.2.2)
  revert hcan; rw [← hv', ← hw']; intro hcan
  exact ⟨rfl, rfl, rfl, rfl⟩

private noncomputable def kappa3Inv {τ : CombType} (hn : 4 ≤ τ.n) (hl₂ : τ.l₂ = 0) (hk₃ : 0 < τ.k₃)
    (q : (Σ Δ : LabeledCRGraph (tauAddKappa3 τ),
        { p : ℕ × ℕ // p.1 ∈ Δ.1.verts ∧ p.2 ∈ Δ.1.verts ∧ p.1 < p.2 ∧
          Δ.1.aEdge p.1 = some p.2 }) ×
      { p : ℕ × ℕ // p.1 ∈ Icc 1 τ.n ∧ p.2 ∈ Icc 1 τ.n ∧ p.1 ≠ p.2 } × Bool) :
    Σ Γ : LabeledCRGraph τ,
      { p : ℕ × ℕ // p.1 ∈ Γ.1.verts ∧ p.2 ∈ Γ.1.verts ∧ p.1 ≠ p.2 ∧
        Γ.1.bEdge p.1 = some p.2 ∧ Γ.1.bEdge p.2 = none } :=
  let Δ := q.1.1; let u₁ := q.1.2.1.1; let u₂ := q.1.2.1.2
  let v := q.2.1.1.1; let w := q.2.1.1.2; let eps := q.2.2
  have hu := q.1.2.2; have hp := q.2.1.2; have hvb := mem_Icc.mp hp.1; have hwb := mem_Icc.mp hp.2.1
  let Γ := invKappa3 Δ.1 u₁ u₂ v w eps hu.1 hu.2.1 (ne_of_lt hu.2.2.1) hu.2.2.2 hp.2.2 hvb.1 hwb.1
  have hV : Γ.verts = Icc 1 τ.n := by
    rw [invKappa3_verts, ← shiftGraph2_verts Δ.1 hp.2.2]
    exact insert_shiftGraph2_verts (by rw [verts_cr Δ, tauAddKappa3_n])
      hp.2.2 hvb.1 hvb.2 hwb.1 hwb.2
  ⟨⟨Γ, by rw [isProperlyLabeled_iff, hV, Nat.card_Icc]; simp,
    invKappa3_combType hn hl₂ hk₃ Δ.2.2 hu.1 hu.2.1
      (ne_of_lt hu.2.2.1) hu.2.2.2 hp.2.2 hvb.1 hwb.1⟩,
    ⟨(v, w), by rw [hV]; exact hp.1, by rw [hV]; exact hp.2.1, hp.2.2,
      by rw [invKappa3_bEdge]; simp,
      by rw [invKappa3_bEdge]; simp only [ite_eq_right_iff, ite_true]
         exact fun h ↦ absurd h.symm hp.2.2⟩⟩

/-- **Lemma 3.3**: Bijection established by $\kappa_3$-moves for $n \ge 4$, $\ell_2 = 0$,
$k_3 > 0$. -/
noncomputable def kappa3Equiv (τ : CombType) (hn : 4 ≤ τ.n) (hl₂ : τ.l₂ = 0) (hk₃ : 0 < τ.k₃) :
    (Σ Γ : LabeledCRGraph τ,
        { p : ℕ × ℕ // p.1 ∈ Γ.1.verts ∧ p.2 ∈ Γ.1.verts ∧ p.1 ≠ p.2 ∧
          Γ.1.bEdge p.1 = some p.2 ∧ Γ.1.bEdge p.2 = none }) ≃
      (Σ Δ : LabeledCRGraph (tauAddKappa3 τ),
        { p : ℕ × ℕ // p.1 ∈ Δ.1.verts ∧ p.2 ∈ Δ.1.verts ∧ p.1 < p.2 ∧
          Δ.1.aEdge p.1 = some p.2 }) ×
        { p : ℕ × ℕ // p.1 ∈ Icc 1 τ.n ∧ p.2 ∈ Icc 1 τ.n ∧ p.1 ≠ p.2 } × Bool where
  toFun := kappa3To hn hl₂
  invFun := kappa3Inv hn hl₂ hk₃
  left_inv q := by
    rcases q with ⟨Γ, ⟨⟨v, w⟩, hv, hw, hvw, hbv, hbw⟩⟩
    refine sigma_cr_ext ?_ rfl
    dsimp only [kappa3To, kappa3Inv]
    have hex := canKappa3_of_isolatedB (by rw [card_cr Γ]; exact hn)
      (by rw [Γ.2.2]; exact hl₂) hv hw hvw hbv hbw
    set v' := hex.choose; set w' := hex.choose_spec.choose
    have hcan : CanKappa3 Γ.1 v w v' w' := hex.choose_spec.choose_spec
    have hc := (canKappa3_def _ _ _ _ _).mp hcan
    set Δ' := applyKappa3 Γ.1 v w v' w' hcan; have hΓV : Γ.1.verts = Icc 1 τ.n := verts_cr Γ
    have hvb := mem_Icc.mp (hΓV ▸ hv); have hwb := mem_Icc.mp (hΓV ▸ hw)
    have hΔ'V : Δ'.verts = ((Icc 1 τ.n).erase v).erase w := by rw [applyKappa3_verts, hΓV]
    have hsv' : shift2 v w (normMap Δ'.verts v') = v' := by
      rw [hΔ'V]; exact shift2_normMap_erase2 hvw hvb.1 hvb.2 hwb.1 hwb.2
        (mem_erase.mpr ⟨hc.2.2.2.2.2.2.2.1.symm,
          mem_erase.mpr ⟨hc.2.2.2.2.2.1.symm, hΓV ▸ hc.2.2.1⟩⟩)
    have hsw' : shift2 v w (normMap Δ'.verts w') = w' := by
      rw [hΔ'V]; exact shift2_normMap_erase2 hvw hvb.1 hvb.2 hwb.1 hwb.2
        (mem_erase.mpr ⟨hc.2.2.2.2.2.2.2.2.1.symm,
          mem_erase.mpr ⟨hc.2.2.2.2.2.2.1.symm, hΓV ▸ hc.2.2.2.1⟩⟩)
    refine invKappa3_applyKappa3_eq hΓV hcan _ _ _ _ hvw hvb.1 hwb.1 ?_ ?_
    · cases decide (v' < w') <;> simp only [↓reduceIte, Bool.false_eq_true] <;> exact hsv'
    · cases decide (v' < w') <;> simp only [↓reduceIte, Bool.false_eq_true] <;> exact hsw'
  right_inv q := by
    rcases q with ⟨⟨Δ, ⟨⟨u₁, u₂⟩, hu₁, hu₂, hu_lt, ha12⟩⟩, ⟨⟨v, w⟩, hvI, hwI, hvw⟩, eps⟩
    have hvb := mem_Icc.mp hvI; have hwb := mem_Icc.mp hwI
    have hΔV : Δ.1.verts = Icc 1 (τ.n - 2) := by rw [verts_cr Δ, tauAddKappa3_n]
    rcases applyKappa3_inv Δ.1 u₁ u₂ v w eps hu₁ hu₂ (ne_of_lt hu_lt) ha12 hvw hvb.1 hwb.1
      with ⟨hcan0, heq0⟩
    have hres := kappa3To_eq hn hl₂ (kappa3Inv hn hl₂ hk₃
      (⟨Δ, ⟨(u₁, u₂), hu₁, hu₂, hu_lt, ha12⟩⟩, ⟨(v, w), hvI, hwI, hvw⟩, eps)) hcan0
    have heps : decide (shift2 v w (if eps then u₁ else u₂) <
        shift2 v w (if eps then u₂ else u₁)) = eps := by
      cases eps with
      | true => simp [(shift2_strictMono hvw) hu_lt]
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_false_iff_not, not_lt]
        exact le_of_lt ((shift2_strictMono hvw) hu_lt)
    have hnorm : (kappa3To hn hl₂ (kappa3Inv hn hl₂ hk₃
        (⟨Δ, ⟨(u₁, u₂), hu₁, hu₂, hu_lt, ha12⟩⟩, ⟨(v, w), hvI, hwI, hvw⟩, eps))).1.1.1 = Δ.1 := by
      rw [hres.1]; dsimp only [kappa3Inv]; rw [heq0, norm_shiftGraph2 Δ.2.1 hvw]
    have hmap : (kappa3To hn hl₂ (kappa3Inv hn hl₂ hk₃
        (⟨Δ, ⟨(u₁, u₂), hu₁, hu₂, hu_lt, ha12⟩⟩, ⟨(v, w), hvI, hwI, hvw⟩, eps))).1.2.1 =
        (u₁, u₂) := by
      rw [hres.2.1]; dsimp only [kappa3Inv]
      rw [heq0, heps, shiftGraph2_verts, hΔV, image_shift2_Icc hvw hvb.1 hvb.2 hwb.1 hwb.2]
      cases eps <;> simp only [↓reduceIte, Bool.false_eq_true] <;>
        rw [normMap_erase2_shift2 hvw hvb.1 hvb.2 hwb.1 hwb.2 (hΔV ▸ hu₁),
          normMap_erase2_shift2 hvw hvb.1 hvb.2 hwb.1 hwb.2 (hΔV ▸ hu₂)]
    exact Prod.ext (sigma_cr_ext hnorm hmap)
      (Prod.ext (Subtype.ext hres.2.2.1) (hres.2.2.2.trans heps))

theorem kappa3Equiv_apply_fst_val (τ : CombType) (hn : 4 ≤ τ.n) (hl₂ : τ.l₂ = 0) (hk₃ : 0 < τ.k₃)
    (q : Σ Γ : LabeledCRGraph τ,
      { p : ℕ × ℕ // p.1 ∈ Γ.1.verts ∧ p.2 ∈ Γ.1.verts ∧ p.1 ≠ p.2 ∧
        Γ.1.bEdge p.1 = some p.2 ∧ Γ.1.bEdge p.2 = none })
    (v' w' : ℕ) (hcan : CanKappa3 q.1.1 q.2.1.1 q.2.1.2 v' w') :
    ((kappa3Equiv τ hn hl₂ hk₃ q).1.1 : WeakLabeledGraph) =
      (applyKappa3 q.1.1 q.2.1.1 q.2.1.2 v' w' hcan).norm :=
  (kappa3To_eq hn hl₂ q hcan).1

end

end Papers.arxiv_2310_18923
