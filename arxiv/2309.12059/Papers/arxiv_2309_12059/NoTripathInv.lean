module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anantha Padmanabha, Luc Segoufin, Cristina
   Sirangelo, "A Dichotomy in the Complexity of Consistent Query Answering for Two Atom Queries
   With Self-Join", arXiv:2309.12059, https://arxiv.org/abs/2309.12059, DOI:
   https://doi.org/10.1145/3651137. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_12059.Defs
public import Papers.arxiv_2309_12059.TripathBase
public import Papers.arxiv_2309_12059.NoTripathState
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Nodup

/-!
# Round invariants, key-set `gKey`, and Mode A / Mode B loop state for Section 8

Internal invariants and trapping lemmas shared between `NoTripathStep`, `NoTripathDrain`, and
`NoTripath`.
-/

public section

namespace Papers.arxiv_2309_12059.NoTripathInternal

variable {α : Type*} [DecidableEq α] {S : Schema} {q : Query S}

/-! ### Key-level `gKey` and basic `EState` monotonicity helpers -/

/-- Key-set form of the center escape set `G(d, e, f)` on three key-variable sets. -/
@[expose] def gKey (kd ke kf : Finset α) : Finset α :=
  if kd ⊆ ke ∧ ¬(kf ⊆ ke) then kd
  else if ¬(kd ⊆ ke) ∧ kf ⊆ ke then kf
  else if kd ⊆ kf ∧ kf ⊆ ke then kd
  else if kf ⊆ kd ∧ kd ⊆ ke then kf
  else ke

theorem gSet_eq_gKey (d e f : Fact α S.arity) :
    gSet S d e f = gKey (keyOfKey (bkey S d)) (keyOfKey (bkey S e)) (keyOfKey (bkey S f)) :=
  rfl

theorem gKey_comm (kd ke kf : Finset α) : gKey kd ke kf = gKey kf ke kd := by
  by_cases h1 : kd ⊆ ke <;> by_cases h2 : kf ⊆ ke <;>
    by_cases h3 : kd ⊆ kf <;> by_cases h4 : kf ⊆ kd
  all_goals first
    | (simp [gKey, h1, h2, h3, h4]; done)
    | rw [Finset.Subset.antisymm h3 h4]

theorem gKey_mem_triple (kd ke kf : Finset α) :
    gKey kd ke kf = kd ∨ gKey kd ke kf = ke ∨ gKey kd ke kf = kf := by
  unfold gKey
  split_ifs <;> simp

theorem gKey_subset_mid (kd ke kf : Finset α) : gKey kd ke kf ⊆ ke := by
  unfold gKey
  split_ifs with h1 h2 h3 h4
  · exact h1.1
  · exact h2.2
  · exact h3.1.trans h3.2
  · exact h4.1.trans h4.2
  · exact Finset.Subset.rfl

theorem gKey_eq_of_not_sub (G kd ke kf : Finset α)
    (hGe : G ⊆ ke) (hng : ¬(G ⊆ gKey kd ke kf)) :
    (gKey kd ke kf = kd ∧ ¬(G ⊆ kd)) ∨ (gKey kd ke kf = kf ∧ ¬(G ⊆ kf)) := by
  rcases gKey_mem_triple kd ke kf with h | h | h
  · left; exact ⟨h, by rwa [← h]⟩
  · exfalso; exact hng (by rwa [h])
  · right; exact ⟨h, by rwa [← h]⟩

theorem sub_gKey_of_sub_all (G kd ke kf : Finset α)
    (h1 : G ⊆ kd) (h2 : G ⊆ ke) (h3 : G ⊆ kf) : G ⊆ gKey kd ke kf := by
  rcases gKey_mem_triple kd ke kf with h | h | h <;> rw [h] <;> assumption

theorem not_mem_actKeys_of_threats_empty {k₀ : ℕ} {D : Database α S.arity}
    (st : EState S q k₀ D) {κ : Fin S.keyArity → α} (hκ : κ ∈ st.U)
    (hempty : threats S q D st.U (chosenFact st hκ) = ∅) :
    κ ∉ actKeys st := by
  rw [mem_actKeys_iff st hκ, hempty]
  simp

theorem card_sdiff_lt_of_mem {k₀ : ℕ} {D : Database α S.arity}
    {st₁ st₂ : EState S q k₀ D} (hext : Extends st₁ st₂) {κ : Fin S.keyArity → α}
    (hκD : κ ∈ blockKeys S D) (hκ1 : κ ∉ st₁.U) (hκ2 : κ ∈ st₂.U) :
    (blockKeys S D \ st₂.U).card < (blockKeys S D \ st₁.U).card := by
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset (Finset.sdiff_subset_sdiff Finset.Subset.rfl hext.U_sub)]
  exact ⟨κ, Finset.mem_sdiff.mpr ⟨hκD, hκ1⟩, fun h => (Finset.mem_sdiff.mp h).2 hκ2⟩

theorem card_sdiff_le {k₀ : ℕ} {D : Database α S.arity}
    {st₁ st₂ : EState S q k₀ D} (hext : Extends st₁ st₂) :
    (blockKeys S D \ st₂.U).card ≤ (blockKeys S D \ st₁.U).card :=
  Finset.card_le_card (Finset.sdiff_subset_sdiff Finset.Subset.rfl hext.U_sub)

theorem mem_ancPath_parent {k₀ : ℕ} {D : Database α S.arity}
    (st : EState S q k₀ D) {c p : Fin S.keyArity → α} {b : Fact α S.arity}
    (hc : c ∈ st.U) (hpar : st.parent c = some (p, b)) :
    p ∈ ancPath st c hc := by
  rw [ancPath_eq_of_some st hc hpar]
  exact List.mem_append_left _ (mem_ancPath_self st (st.parent_spec c hc p b hpar).1)

private theorem mem_ancPath_of_parKey {k₀ : ℕ} {D : Database α S.arity}
    (st : EState S q k₀ D) {c p : Fin S.keyArity → α} (hc : c ∈ st.U)
    (hpc : parKey st c = some p) : p ∈ ancPath st c hc := by
  cases hp : st.parent c with
  | none =>
    rw [parKey_of_parent_none hp] at hpc
    cases hpc
  | some pb =>
    rcases pb with ⟨p', b⟩
    rw [parKey_of_parent_some hp] at hpc
    have hpeq : p' = p := Option.some.inj hpc
    subst hpeq
    exact mem_ancPath_parent st hc hp

theorem IsTrappedThreats.desc_of_child {k₀ : ℕ} {D : Database α S.arity}
    {st₀ st : EState S q k₀ D} (hext : Extends st₀ st) {G : Finset α}
    {v c y : Fin S.keyArity → α}
    (htrap : IsTrappedThreats st₀ G v)
    (hc : c ∈ st.U) (hc_not : c ∉ st₀.U) (hpc : parKey st c = some v)
    (hy : y ∈ st.U) (hcy : c ∈ ancPath st y hy) :
    G ⊆ keyOfKey y ∧ IsTrappedThreats st G y := by
  refine ⟨htrap st hext c hc hc_not hpc y hy hcy, ?_⟩
  intro st' hext' c' hc' _ hpc' w hw hc'w
  have hy' : y ∈ st'.U := hext'.U_sub hy
  have hy_anc_c' : y ∈ ancPath st' c' hc' := mem_ancPath_of_parKey st' hc' hpc'
  have hc_anc_y : c ∈ ancPath st' y hy' := by rwa [hext'.ancPath_eq hy]
  have hpc_st' : parKey st' c = some v :=
    (parKey_eq_of_parent_eq (hext'.parent_eq c hc)).trans hpc
  exact htrap st' (hext.trans hext') c (hext'.U_sub hc) hc_not hpc_st' w hw
    (mem_ancPath_trans st' hc_anc_y (mem_ancPath_trans st' hy_anc_c' hc'w))

/-! ### Round invariant and center-tripath trapping lemmas -/

/-- Round invariant: `U_base` contains all roots and every non-base block escapes `key(b_start)`. -/
structure RoundInv {k₀ : ℕ} {D : Database α S.arity}
    (U_base : Finset (Fin S.keyArity → α)) (b_start : Fin S.keyArity → α)
    (st : EState S q k₀ D) : Prop where
  base_sub : U_base ⊆ st.U
  nonbase_esc : ∀ κ ∈ blockKeys S D, κ ∉ U_base → ¬(keyOfKey κ ⊆ keyOfKey b_start)
  root_mem_base : ∀ κ ∈ st.U, st.parent κ = none → κ ∈ U_base
  nonbase_head_sub : ∀ κ (hκ : κ ∈ st.U), κ ∉ U_base →
    keyOfKey ((ancPath st κ hκ).head (ancPath_ne_nil st hκ)) ⊆ keyOfKey b_start

theorem RoundInv.stepChild {k₀ : ℕ} {D : Database α S.arity}
    {U_base : Finset (Fin S.keyArity → α)} {b_start : Fin S.keyArity → α}
    {st st' : EState S q k₀ D} (hinv : RoundInv U_base b_start st)
    (hext : Extends st st') {κ p : Fin S.keyArity → α} {b : Fact α S.arity}
    (hU' : st'.U = insert κ st.U) (hpar : st'.parent κ = some (p, b))
    (hpU : p ∈ st.U) (hp_not : p ∉ U_base) :
    RoundInv U_base b_start st' := by
  refine ⟨hinv.base_sub.trans hext.U_sub, hinv.nonbase_esc, ?_, ?_⟩
  · intro x hx hxp
    rw [hU'] at hx
    rcases Finset.mem_insert.mp hx with rfl | hxU
    · rw [hpar] at hxp; simp at hxp
    · exact hinv.root_mem_base x hxU ((hext.parent_eq x hxU).symm.trans hxp)
  · intro x hx hx_not
    by_cases hxU : x ∈ st.U
    · have heq := hext.ancPath_eq hxU
      have hhd : (ancPath st' x hx).head (ancPath_ne_nil st' hx) =
          (ancPath st x hxU).head (ancPath_ne_nil st hxU) := by simp [heq]
      rw [hhd]
      exact hinv.nonbase_head_sub x hxU hx_not
    · have hxκ : x = κ := by
        rw [hU'] at hx
        exact (Finset.mem_insert.mp hx).resolve_right hxU
      subst hxκ
      have hhd : (ancPath st' x hx).head (ancPath_ne_nil st' hx) =
          (ancPath st p hpU).head (ancPath_ne_nil st hpU) := by
        rw [List.head_eq_getElem, List.head_eq_getElem]
        simp only [ancPath_eq_of_some st' hx hpar, hext.ancPath_eq hpU]
        exact List.getElem_append_left (List.length_pos_of_ne_nil (ancPath_ne_nil st hpU))
      rw [hhd]
      exact hinv.nonbase_head_sub p hpU hp_not

theorem RoundInv.stepRootChild {k₀ : ℕ} {D : Database α S.arity}
    {U_base : Finset (Fin S.keyArity → α)} {b_start : Fin S.keyArity → α}
    {st st' : EState S q k₀ D} (hinv : RoundInv U_base b_start st)
    (hext : Extends st st') {κ r : Fin S.keyArity → α} {b : Fact α S.arity}
    (hU' : st'.U = insert κ st.U) (hpar : st'.parent κ = some (r, b))
    (hrU : r ∈ st.U) (hr_root : st.parent r = none) (hr_sub : keyOfKey r ⊆ keyOfKey b_start) :
    RoundInv U_base b_start st' := by
  refine ⟨hinv.base_sub.trans hext.U_sub, hinv.nonbase_esc, ?_, ?_⟩
  · intro x hx hxp
    rw [hU'] at hx
    rcases Finset.mem_insert.mp hx with rfl | hxU
    · rw [hpar] at hxp; simp at hxp
    · exact hinv.root_mem_base x hxU ((hext.parent_eq x hxU).symm.trans hxp)
  · intro x hx hx_not
    by_cases hxU : x ∈ st.U
    · have heq := hext.ancPath_eq hxU
      have hhd : (ancPath st' x hx).head (ancPath_ne_nil st' hx) =
          (ancPath st x hxU).head (ancPath_ne_nil st hxU) := by simp [heq]
      rw [hhd]
      exact hinv.nonbase_head_sub x hxU hx_not
    · have hxκ : x = κ := by
        rw [hU'] at hx
        exact (Finset.mem_insert.mp hx).resolve_right hxU
      subst hxκ
      have hpath : ancPath st' x hx = [r, x] := by
        rw [ancPath_eq_of_some st' hx hpar, hext.ancPath_eq hrU, ancPath_eq_of_none st hrU hr_root]
        rfl
      have hhd : (ancPath st' x hx).head (ancPath_ne_nil st' hx) = r := by simp [hpath]
      rwa [hhd]

private theorem ancPath_head_spec {k₀ : ℕ} {D : Database α S.arity}
    {U_base : Finset (Fin S.keyArity → α)} {b_start : Fin S.keyArity → α}
    (st : EState S q k₀ D) (hinv : RoundInv U_base b_start st)
    {w : Fin S.keyArity → α} (hw : w ∈ st.U) (hw_not : w ∉ U_base) :
    ∃ r₀, r₀ ∈ ancPath st w hw ∧ r₀ ∈ st.U ∧ st.parent r₀ = none ∧
      w ≠ r₀ ∧ keyOfKey r₀ ⊆ keyOfKey b_start := by
  let r₀ := (ancPath st w hw).head (ancPath_ne_nil st hw)
  have hr₀_anc : r₀ ∈ ancPath st w hw := List.head_mem (ancPath_ne_nil st hw)
  have hr₀_U : r₀ ∈ st.U := ancPath_sub_U st hw r₀ hr₀_anc
  have hr₀_root : st.parent r₀ = none := ancPath_head_root st hw
  have hr₀_base : r₀ ∈ U_base := hinv.root_mem_base r₀ hr₀_U hr₀_root
  exact ⟨r₀, hr₀_anc, hr₀_U, hr₀_root, fun h => hw_not (h ▸ hr₀_base),
    hinv.nonbase_head_sub w hw hw_not⟩

theorem false_of_branch_escapes {k₀ : ℕ} {D : Database α S.arity}
    (htwd : TwoWayDet q) (hnt : ¬ContainsTripath q D)
    {U_base : Finset (Fin S.keyArity → α)} {b_start : Fin S.keyArity → α}
    (st : EState S q k₀ D) (hinv : RoundInv U_base b_start st)
    {w c₁ c₂ z₁ z₂ : Fin S.keyArity → α} {b₁ b₂ : Fact α S.arity}
    (hw : w ∈ st.U) (hc₁ : c₁ ∈ st.U) (hc₂ : c₂ ∈ st.U)
    (hz₁ : z₁ ∈ st.U) (hz₂ : z₂ ∈ st.U)
    (hw_not : w ∉ U_base) (hc₁_not : c₁ ∉ U_base) (hc₂_not : c₂ ∉ U_base)
    (hc₁_par : st.parent c₁ = some (w, b₁)) (hc₂_par : st.parent c₂ = some (w, b₂))
    (hc_ne : c₁ ≠ c₂)
    (hc₁_anc : c₁ ∈ ancPath st z₁ hz₁) (hc₂_anc : c₂ ∈ ancPath st z₂ hz₂)
    {G' : Finset α}
    (hG'_sub : G' ⊆ gKey (keyOfKey c₁) (keyOfKey w) (keyOfKey c₂))
    (hz₁_esc : ¬(G' ⊆ keyOfKey z₁)) (hz₂_esc : ¬(G' ⊆ keyOfKey z₂)) : False := by
  obtain ⟨r₀, hr₀_anc, hr₀_U, hr₀_root, hw_ne_r₀, hr₀_sub⟩ :=
    ancPath_head_spec st hinv hw hw_not
  have hb1_bk : bkey S b₁ = c₁ :=
    (Finset.mem_filter.mp (st.parent_spec c₁ hc₁ w b₁ hc₁_par).2.2.1).2
  have hb2_bk : bkey S b₂ = c₂ :=
    (Finset.mem_filter.mp (st.parent_spec c₂ hc₂ w b₂ hc₂_par).2.2.1).2
  have hg_eq : ∀ d f, (d = b₁ ∧ f = b₂ ∨ d = b₂ ∧ f = b₁) →
      gSet S d (chosenFact st hw) f = gKey (keyOfKey c₁) (keyOfKey w) (keyOfKey c₂) := by
    intro d f hdf
    rw [gSet_eq_gKey, bkey_chosenFact st hw]
    rcases hdf with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [hb1_bk, hb2_bk]
    · rw [hb1_bk, hb2_bk, gKey_comm]
  apply hnt
  refine containsTripath_at_center htwd st hr₀_U hw hc₁ hc₂ hz₁ hz₂ hr₀_root hw_ne_r₀ hr₀_anc
    hc₁_par hc₂_par hc_ne hc₁_anc hc₂_anc ?_ ?_ ?_
  · intro d f hdf _ _ hsub
    rw [hg_eq d f hdf] at hsub
    have hsub' := hsub.trans hr₀_sub
    rcases gKey_mem_triple (keyOfKey c₁) (keyOfKey w) (keyOfKey c₂) with h | h | h
    · exact hinv.nonbase_esc c₁ (st.U_sub hc₁) hc₁_not (h ▸ hsub')
    · exact hinv.nonbase_esc w (st.U_sub hw) hw_not (h ▸ hsub')
    · exact hinv.nonbase_esc c₂ (st.U_sub hc₂) hc₂_not (h ▸ hsub')
  · intro d f hdf _ _ hsub
    rw [hg_eq d f hdf] at hsub
    exact hz₁_esc (hG'_sub.trans hsub)
  · intro d f hdf _ _ hsub
    rw [hg_eq d f hdf] at hsub
    exact hz₂_esc (hG'_sub.trans hsub)

theorem trapped_of_sibling_escape {k₀ : ℕ} {D : Database α S.arity}
    (htwd : TwoWayDet q) (hnt : ¬ContainsTripath q D)
    {U_base : Finset (Fin S.keyArity → α)} {b_start : Fin S.keyArity → α}
    (st : EState S q k₀ D) (hinv : RoundInv U_base b_start st)
    {w c₁ c₂ z₁ : Fin S.keyArity → α} {b₁ b₂ : Fact α S.arity}
    (hw : w ∈ st.U) (hc₁ : c₁ ∈ st.U) (hc₂ : c₂ ∈ st.U) (hz₁ : z₁ ∈ st.U)
    (hw_not : w ∉ U_base) (hc₁_not : c₁ ∉ U_base) (hc₂_not : c₂ ∉ U_base)
    (hc₁_par : st.parent c₁ = some (w, b₁)) (hc₂_par : st.parent c₂ = some (w, b₂))
    (hc_ne : c₁ ≠ c₂) (hc₁_anc : c₁ ∈ ancPath st z₁ hz₁)
    {G' : Finset α}
    (hG'_sub : G' ⊆ gKey (keyOfKey c₁) (keyOfKey w) (keyOfKey c₂))
    (hz₁_esc : ¬(G' ⊆ keyOfKey z₁)) :
    (∀ (st' : EState S q k₀ D), Extends st st' →
      ∀ y (hy : y ∈ st'.U), c₂ ∈ ancPath st' y hy → G' ⊆ keyOfKey y) ∧
    G' ⊆ keyOfKey c₂ ∧ IsTrappedThreats st G' c₂ := by
  have hall : ∀ (st' : EState S q k₀ D), Extends st st' →
      ∀ y (hy : y ∈ st'.U), c₂ ∈ ancPath st' y hy → G' ⊆ keyOfKey y := by
    intro st' hext y hy hc₂_anc
    by_contra hny
    obtain ⟨r₀, hr₀_anc, hr₀_U, hr₀_root, hw_ne_r₀, hr₀_sub⟩ :=
      ancPath_head_spec st hinv hw hw_not
    have hb1_bk : bkey S b₁ = c₁ :=
      (Finset.mem_filter.mp (st.parent_spec c₁ hc₁ w b₁ hc₁_par).2.2.1).2
    have hb2_bk : bkey S b₂ = c₂ :=
      (Finset.mem_filter.mp (st.parent_spec c₂ hc₂ w b₂ hc₂_par).2.2.1).2
    have hg_eq : ∀ d f, (d = b₁ ∧ f = b₂ ∨ d = b₂ ∧ f = b₁) →
        gSet S d (chosenFact st' (hext.U_sub hw)) f =
          gKey (keyOfKey c₁) (keyOfKey w) (keyOfKey c₂) := by
      intro d f hdf
      rw [gSet_eq_gKey, bkey_chosenFact st' (hext.U_sub hw)]
      rcases hdf with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [hb1_bk, hb2_bk]
      · rw [hb1_bk, hb2_bk, gKey_comm]
    apply hnt
    refine containsTripath_at_center htwd st'
      (hext.U_sub hr₀_U) (hext.U_sub hw) (hext.U_sub hc₁) (hext.U_sub hc₂)
      (hext.U_sub hz₁) hy
      ((hext.parent_eq r₀ hr₀_U).trans hr₀_root) hw_ne_r₀
      (by rwa [hext.ancPath_eq hw])
      ((hext.parent_eq c₁ hc₁).trans hc₁_par) ((hext.parent_eq c₂ hc₂).trans hc₂_par)
      hc_ne (by rwa [hext.ancPath_eq hz₁]) hc₂_anc ?_ ?_ ?_
    · intro d f hdf _ _ hsub
      rw [hg_eq d f hdf] at hsub
      have hsub' := hsub.trans hr₀_sub
      rcases gKey_mem_triple (keyOfKey c₁) (keyOfKey w) (keyOfKey c₂) with h | h | h
      · exact hinv.nonbase_esc c₁ (st.U_sub hc₁) hc₁_not (h ▸ hsub')
      · exact hinv.nonbase_esc w (st.U_sub hw) hw_not (h ▸ hsub')
      · exact hinv.nonbase_esc c₂ (st.U_sub hc₂) hc₂_not (h ▸ hsub')
    · intro d f hdf _ _ hsub
      rw [hg_eq d f hdf] at hsub
      exact hz₁_esc (hG'_sub.trans hsub)
    · intro d f hdf _ _ hsub
      rw [hg_eq d f hdf] at hsub
      exact hny (hG'_sub.trans hsub)
  refine ⟨hall, hall st (Extends.refl st) c₂ hc₂ (mem_ancPath_self st hc₂), ?_⟩
  intro st' hext c hc _ hpc y hy hcy
  exact hall st' hext y hy (mem_ancPath_trans st' (mem_ancPath_of_parKey st' hc hpc) hcy)

theorem trapped_of_pending_branch {k₀ : ℕ} {D : Database α S.arity}
    (htwd : TwoWayDet q) (hnt : ¬ContainsTripath q D)
    {U_base : Finset (Fin S.keyArity → α)} {b_start : Fin S.keyArity → α}
    (st : EState S q k₀ D) (hinv : RoundInv U_base b_start st)
    {w c₁ z₁ : Fin S.keyArity → α} {b₁ : Fact α S.arity}
    (hw : w ∈ st.U) (hc₁ : c₁ ∈ st.U) (hz₁ : z₁ ∈ st.U)
    (hw_not : w ∉ U_base) (hc₁_not : c₁ ∉ U_base)
    (hc₁_par : st.parent c₁ = some (w, b₁))
    (hc₁_anc : c₁ ∈ ancPath st z₁ hz₁)
    {G : Finset α} (hz₁_esc : ¬(G ⊆ keyOfKey z₁))
    (hrem : ∀ c₂ ∈ threats S q D st.U (chosenFact st hw),
      G ⊆ gKey (keyOfKey c₁) (keyOfKey w) (keyOfKey c₂)) :
    IsTrappedThreats st G w := by
  intro st' hext c₂ hc₂ hc₂_notU hpc₂ y hy hc₂_anc
  cases hp₂ : st'.parent c₂ with
  | none =>
    rw [parKey_of_parent_none hp₂] at hpc₂
    cases hpc₂
  | some pb =>
    rcases pb with ⟨p, b₂⟩
    rw [parKey_of_parent_some hp₂] at hpc₂
    have hpw : p = w := Option.some.inj hpc₂
    subst p
    have hspec2 := st'.parent_spec c₂ hc₂ w b₂ hp₂
    have hm2 : MatchesUnord q (chosenFact st hw) b₂ := by
      have := hspec2.2.2.2.2 (chosenFact st' (hext.U_sub hw))
        (chosenFact_mem st' (hext.U_sub hw)) (bkey_chosenFact st' (hext.U_sub hw))
      rwa [hext.chosenFact_eq hw] at this
    have hc₂_th : c₂ ∈ threats S q D st.U (chosenFact st hw) :=
      Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨st'.U_sub hc₂, hc₂_notU⟩,
        b₂, hspec2.2.2.1, hm2⟩
    have hc₂_notB : c₂ ∉ U_base := fun h => hc₂_notU (hinv.base_sub h)
    have hc_ne : c₁ ≠ c₂ := fun h => hc₂_notU (h ▸ hc₁)
    have hG_sub := hrem c₂ hc₂_th
    obtain ⟨r₀, hr₀_anc, hr₀_U, hr₀_root, hw_ne_r₀, hr₀_sub⟩ :=
      ancPath_head_spec st hinv hw hw_not
    have hb1_bk : bkey S b₁ = c₁ :=
      (Finset.mem_filter.mp (st.parent_spec c₁ hc₁ w b₁ hc₁_par).2.2.1).2
    have hb2_bk : bkey S b₂ = c₂ := (Finset.mem_filter.mp hspec2.2.2.1).2
    have hg_eq : ∀ d f, (d = b₁ ∧ f = b₂ ∨ d = b₂ ∧ f = b₁) →
        gSet S d (chosenFact st' (hext.U_sub hw)) f =
          gKey (keyOfKey c₁) (keyOfKey w) (keyOfKey c₂) := by
      intro d f hdf
      rw [gSet_eq_gKey, bkey_chosenFact st' (hext.U_sub hw)]
      rcases hdf with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [hb1_bk, hb2_bk]
      · rw [hb1_bk, hb2_bk, gKey_comm]
    by_contra hny
    apply hnt
    refine containsTripath_at_center htwd st'
      (hext.U_sub hr₀_U) (hext.U_sub hw) (hext.U_sub hc₁) hc₂ (hext.U_sub hz₁) hy
      ((hext.parent_eq r₀ hr₀_U).trans hr₀_root) hw_ne_r₀
      (by rwa [hext.ancPath_eq hw])
      ((hext.parent_eq c₁ hc₁).trans hc₁_par) hp₂ hc_ne
      (by rwa [hext.ancPath_eq hz₁]) hc₂_anc ?_ ?_ ?_
    · intro d f hdf _ _ hsub
      rw [hg_eq d f hdf] at hsub
      have hsub' := hsub.trans hr₀_sub
      rcases gKey_mem_triple (keyOfKey c₁) (keyOfKey w) (keyOfKey c₂) with h | h | h
      · exact hinv.nonbase_esc c₁ (st.U_sub hc₁) hc₁_not (h ▸ hsub')
      · exact hinv.nonbase_esc w (st.U_sub hw) hw_not (h ▸ hsub')
      · exact hinv.nonbase_esc c₂ (st'.U_sub hc₂) hc₂_notB (h ▸ hsub')
    · intro d f hdf _ _ hsub
      rw [hg_eq d f hdf] at hsub
      exact hz₁_esc (hG_sub.trans hsub)
    · intro d f hdf _ _ hsub
      rw [hg_eq d f hdf] at hsub
      exact hny (hG_sub.trans hsub)

/-! ### Budgets, escape records, charging, Mode A chain, and `LoopInv` -/

/-- Active-frontier budget available after descending to a key set of cardinality `m`. -/
@[expose] def bgBudget (S : Schema) (m : ℕ) : ℕ :=
  S.kappa + (S.keyArity - m) * (2 * S.kappa + 4)

theorem bgBudget_step (S : Schema) {m m' : ℕ} (hlt : m' < m) (hm : m ≤ S.keyArity) :
    bgBudget S m + (2 * S.kappa + 4) ≤ bgBudget S m' := by
  unfold bgBudget
  have h1 : S.keyArity - m + 1 ≤ S.keyArity - m' := by omega
  have h2 := Nat.mul_le_mul_right (2 * S.kappa + 4) h1
  have h3 : (S.keyArity - m + 1) * (2 * S.kappa + 4) =
      (S.keyArity - m) * (2 * S.kappa + 4) + (2 * S.kappa + 4) := by ring
  omega

theorem bgBudget_add_five_lt (S : Schema) (m : ℕ) :
    bgBudget S m + (2 * S.kappa + 5) < exploreK0 S := by
  rw [exploreK0_eq_formula]
  unfold bgBudget
  have hle : S.keyArity - m ≤ S.keyArity := Nat.sub_le _ _
  have hmul := Nat.mul_le_mul_right (2 * S.kappa + 4) hle
  omega

/-- An optional parent recorded when escaping `G` via its child `z` with `gKey = key(z)`. -/
structure PendingParent (S : Schema) (α : Type*) where
  /-- Parent block key in `st.U`. -/
  p : Fin S.keyArity → α
  /-- Unvisited sibling block key threatened by `p`. -/
  nextR : Fin S.keyArity → α

/-- Validity invariant for a `PendingParent` witness relative to `U_base`, `st`, and child `z`. -/
structure PendingParentOk {k₀ : ℕ} {D : Database α S.arity}
    (U_base : Finset (Fin S.keyArity → α)) (st : EState S q k₀ D)
    (z : Fin S.keyArity → α) (pp : PendingParent S α) : Prop where
  p_mem : pp.p ∈ st.U
  p_not_base : pp.p ∉ U_base
  z_par : parKey st z = some pp.p
  nextR_D : pp.nextR ∈ blockKeys S D
  nextR_ne : pp.nextR ≠ z
  nextR_not_base : pp.nextR ∉ U_base
  threats_sub : threats S q D st.U (chosenFact st p_mem) ⊆ {pp.nextR}
  nextR_match : ∃ b ∈ blockByKey S D pp.nextR, MatchesUnord q (chosenFact st p_mem) b
  gKey_eq : gKey (keyOfKey z) (keyOfKey pp.p) (keyOfKey pp.nextR) = keyOfKey z

theorem PendingParentOk.mono {k₀ : ℕ} {D : Database α S.arity}
    {U_base : Finset (Fin S.keyArity → α)} {st₁ st₂ : EState S q k₀ D}
    (hext : Extends st₁ st₂) {z : Fin S.keyArity → α} (hz : z ∈ st₁.U)
    {pp : PendingParent S α} (h : PendingParentOk U_base st₁ z pp) :
    PendingParentOk U_base st₂ z pp := by
  refine ⟨hext.U_sub h.p_mem, h.p_not_base, ?_, h.nextR_D, h.nextR_ne, h.nextR_not_base,
    ?_, ?_, h.gKey_eq⟩
  · exact (parKey_eq_of_parent_eq (hext.parent_eq z hz)).trans h.z_par
  · rw [hext.chosenFact_eq h.p_mem]
    exact (hext.threats_sub _).trans h.threats_sub
  · rw [hext.chosenFact_eq h.p_mem]
    exact h.nextR_match

/-- Recorded escape block `z` outside `G` together with an optional pending-parent witness. -/
structure EscData (S : Schema) (α : Type*) where
  /-- Escaped block key whose variable set does not contain `G`. -/
  z : Fin S.keyArity → α
  /-- Optional pending parent of `z` whose sibling branch remains open. -/
  parent : Option (PendingParent S α)

/-- Set of block keys (`∅`, `{z}`, or `{z, p}`) charged to an optional escape record. -/
@[expose] def escNodes (e : Option (EscData S α)) : Finset (Fin S.keyArity → α) :=
  match e with
  | none => ∅
  | some ed =>
    match ed.parent with
    | none => {ed.z}
    | some pp => {ed.z, pp.p}

@[simp] theorem escNodes_none : escNodes (S := S) (α := α) none = ∅ := rfl

@[simp] theorem escNodes_some_none (z : Fin S.keyArity → α) :
    escNodes (some (⟨z, none⟩ : EscData S α)) = {z} := rfl

@[simp] theorem escNodes_some_some (z : Fin S.keyArity → α) (pp : PendingParent S α) :
    escNodes (some (⟨z, some pp⟩ : EscData S α)) = {z, pp.p} := rfl

theorem escNodes_some_of_parent_none (ed : EscData S α) (h : ed.parent = none) :
    escNodes (some ed) = {ed.z} := by
  simp [escNodes, h]

theorem escNodes_some_of_parent_some (ed : EscData S α) {pp : PendingParent S α}
    (h : ed.parent = some pp) : escNodes (some ed) = {ed.z, pp.p} := by
  simp [escNodes, h]

theorem card_escNodes_le_two (e : Option (EscData S α)) :
    (escNodes e).card ≤ 2 := by
  cases e with
  | none => simp [escNodes]
  | some ed =>
    simp only [escNodes]
    cases ed.parent with
    | none => simp
    | some pp => exact (Finset.card_insert_le _ _).trans (by simp)

/-- Invariant certifying that an `EscData` record `ed` validly escapes `G` below `ancRoot`. -/
structure EscOk {k₀ : ℕ} {D : Database α S.arity}
    (U_base : Finset (Fin S.keyArity → α)) (st : EState S q k₀ D)
    (G : Finset α) (ancRoot : Fin S.keyArity → α) (ed : EscData S α) : Prop where
  z_mem : ed.z ∈ st.U
  z_not_base : ed.z ∉ U_base
  z_esc : ¬(G ⊆ keyOfKey ed.z)
  z_desc : ancRoot ∈ ancPath st ed.z z_mem
  parent_ok : ∀ pp, ed.parent = some pp →
    PendingParentOk U_base st ed.z pp ∧
    ∃ hp : pp.p ∈ st.U, ancRoot ∈ ancPath st pp.p hp

theorem EscOk.mono {k₀ : ℕ} {D : Database α S.arity}
    {U_base : Finset (Fin S.keyArity → α)} {st₁ st₂ : EState S q k₀ D}
    (hext : Extends st₁ st₂) {G : Finset α} {ancRoot : Fin S.keyArity → α}
    {ed : EscData S α} (h : EscOk U_base st₁ G ancRoot ed) :
    EscOk U_base st₂ G ancRoot ed := by
  refine ⟨hext.U_sub h.z_mem, h.z_not_base, h.z_esc, ?_, ?_⟩
  · rw [hext.ancPath_eq h.z_mem]; exact h.z_desc
  · intro pp hpp
    obtain ⟨hpok, hp, hanc⟩ := h.parent_ok pp hpp
    exact ⟨hpok.mono hext h.z_mem, hext.U_sub hp, by rw [hext.ancPath_eq hp]; exact hanc⟩

/-- Nodes on `stack.tail` are charged to `G` (giving `stack.tail.length ≤ 2κ`). -/
@[expose] def ChargedToG {k₀ : ℕ} {D : Database α S.arity}
    (st : EState S q k₀ D) (G : Finset α) (w : Fin S.keyArity → α) : Prop :=
  w ∈ st.U ∧ (keyOfKey w = G ∨ ∃ c ∈ st.U, parKey st c = some w ∧ keyOfKey c = G)

theorem ChargedToG.mono {k₀ : ℕ} {D : Database α S.arity}
    {st₁ st₂ : EState S q k₀ D} (hext : Extends st₁ st₂) {G : Finset α}
    {w : Fin S.keyArity → α} (h : ChargedToG st₁ G w) :
    ChargedToG st₂ G w := by
  refine ⟨hext.U_sub h.1, ?_⟩
  rcases h.2 with heq | ⟨c, hc, hpc, hkc⟩
  · exact Or.inl heq
  · exact Or.inr ⟨c, hext.U_sub hc,
      (parKey_eq_of_parent_eq (hext.parent_eq c hc)).trans hpc, hkc⟩

theorem length_le_two_kappa_of_charged {k₀ : ℕ} {D : Database α S.arity}
    (st : EState S q k₀ D) {G : Finset α} (hG : G.card ≤ S.keyArity)
    {l : List (Fin S.keyArity → α)} (hnodup : l.Nodup)
    (hch : ∀ w ∈ l, ChargedToG st G w) :
    l.length ≤ 2 * S.kappa := by
  classical
  let s := l.toFinset
  let A := s.filter fun w => keyOfKey w = G
  let B := s.filter fun w => keyOfKey w ≠ G
  have hlen : l.length = s.card := (List.toFinset_card_of_nodup hnodup).symm
  have hcov : s ⊆ A ∪ B := by
    intro w hw
    by_cases h : keyOfKey w = G
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hw, h⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hw, h⟩)
  have hA : A.card ≤ S.kappa := by
    have hsub : A ⊆ st.U.filter fun κ => keyOfKey κ ⊆ G := by
      intro w hw
      rcases Finset.mem_filter.mp hw with ⟨hws, hkw⟩
      exact Finset.mem_filter.mpr ⟨(hch w (List.mem_toFinset.mp hws)).1, hkw ▸ Finset.Subset.rfl⟩
    exact (Finset.card_le_card hsub).trans (card_filter_keyOfKey_subset_le st.U G hG)
  have hB : B.card ≤ S.kappa := by
    have hex : ∀ w ∈ B, ∃ c ∈ st.U.filter (fun κ => keyOfKey κ ⊆ G), parKey st c = some w := by
      intro w hw
      rcases Finset.mem_filter.mp hw with ⟨hws, hne⟩
      rcases (hch w (List.mem_toFinset.mp hws)).2 with heq | ⟨c, hcU, hpc, hkc⟩
      · exact absurd heq hne
      · exact ⟨c, Finset.mem_filter.mpr ⟨hcU, hkc ▸ Finset.Subset.rfl⟩, hpc⟩
    let f : (Fin S.keyArity → α) → (Fin S.keyArity → α) :=
      fun w => if hw : w ∈ B then (hex w hw).choose else w
    have hmaps : Set.MapsTo f (B : Set _) (st.U.filter (fun κ => keyOfKey κ ⊆ G) : Set _) := by
      intro w hw
      simp only [Finset.mem_coe] at hw ⊢
      simp only [f, dite_eq_left, hw]
      exact (hex w hw).choose_spec.1
    have hinj : Set.InjOn f (B : Set _) := by
      intro w₁ hw₁ w₂ hw₂ hfeq
      simp only [Finset.mem_coe] at hw₁ hw₂
      simp only [f, dite_eq_left, hw₁, hw₂] at hfeq
      have h1 := (hex w₁ hw₁).choose_spec.2
      have h2 := (hex w₂ hw₂).choose_spec.2
      rw [hfeq] at h1
      exact Option.some.inj (h1.symm.trans h2)
    exact (Finset.card_le_card_of_injOn f hmaps hinj).trans
      (card_filter_keyOfKey_subset_le st.U G hG)
  have hcard := (Finset.card_le_card hcov).trans (Finset.card_union_le A B)
  omega

/-- Adjacent link invariant on the Mode A stack (`stack = [s_0, s_1, ..., s_r]`). -/
@[expose] def ModeALink {k₀ : ℕ} {D : Database α S.arity}
    (U_base : Finset (Fin S.keyArity → α)) (st : EState S q k₀ D) (G : Finset α)
    (childNode parentNode : Fin S.keyArity → α) : Prop :=
  ∃ (hcN : childNode ∈ st.U) (hpN : parentNode ∈ st.U)
    (c₁ : Fin S.keyArity → α) (_ : c₁ ∈ st.U) (b₁ : Fact α S.arity),
    parentNode ∉ U_base ∧ c₁ ∉ U_base ∧
    st.parent c₁ = some (parentNode, b₁) ∧
    c₁ ∈ ancPath st childNode hcN ∧
    (∀ c₂ ∈ threats S q D st.U (chosenFact st hpN),
      G ⊆ gKey (keyOfKey c₁) (keyOfKey parentNode) (keyOfKey c₂))

theorem ModeALink.mono {k₀ : ℕ} {D : Database α S.arity}
    {U_base : Finset (Fin S.keyArity → α)} {st₁ st₂ : EState S q k₀ D}
    (hext : Extends st₁ st₂) {G : Finset α} {a b : Fin S.keyArity → α}
    (h : ModeALink U_base st₁ G a b) : ModeALink U_base st₂ G a b := by
  rcases h with ⟨ha, hb, c₁, hc₁, b₁, hb_not, hc₁_not, hpar, hanc, hrem⟩
  refine ⟨hext.U_sub ha, hext.U_sub hb, c₁, hext.U_sub hc₁, b₁, hb_not, hc₁_not,
    (hext.parent_eq c₁ hc₁).trans hpar, by rwa [hext.ancPath_eq ha], ?_⟩
  intro c₂ hc₂
  rw [hext.chosenFact_eq hb] at hc₂
  exact hrem c₂ (hext.threats_sub _ hc₂)

theorem ModeALink.of_desc {k₀ : ℕ} {D : Database α S.arity}
    {U_base : Finset (Fin S.keyArity → α)} {st₁ st₂ : EState S q k₀ D}
    (hext : Extends st₁ st₂) {G : Finset α} {a a' b : Fin S.keyArity → α}
    (h : ModeALink U_base st₁ G a b) (ha' : a' ∈ st₂.U) (hdesc : a ∈ ancPath st₂ a' ha') :
    ModeALink U_base st₂ G a' b := by
  rcases h.mono hext with ⟨_, hb, c₁, hc₁, b₁, hb_not, hc₁_not, hpar, hanc, hrem⟩
  exact ⟨ha', hb, c₁, hc₁, b₁, hb_not, hc₁_not, hpar, mem_ancPath_trans st₂ hanc hdesc, hrem⟩

theorem modeA_chain_to_trapped {k₀ : ℕ} {D : Database α S.arity}
    (htwd : TwoWayDet q) (hnt : ¬ContainsTripath q D)
    {U_base : Finset (Fin S.keyArity → α)} {b_start : Fin S.keyArity → α}
    (st : EState S q k₀ D) (hinv : RoundInv U_base b_start st)
    {G : Finset α} {z₁ : Fin S.keyArity → α} (hz₁ : z₁ ∈ st.U)
    (hz₁_esc : ¬(G ⊆ keyOfKey z₁)) :
    ∀ (rest : List (Fin S.keyArity → α)) (top : Fin S.keyArity → α),
      List.IsChain (ModeALink U_base st G) (top :: rest) →
      top ∈ ancPath st z₁ hz₁ →
      ∀ w ∈ rest, IsTrappedThreats st G w := by
  intro rest
  induction rest with
  | nil => intro _ _ _ _ hw; simp at hw
  | cons w rest' ih =>
    intro top hch htop u hu
    rw [List.isChain_cons_cons] at hch
    rcases hch.1 with ⟨_, hwU, c₁, hc₁, b₁, hw_not, hc₁_not, hpar, hc₁_anc, hrem⟩
    have hc₁_z₁ : c₁ ∈ ancPath st z₁ hz₁ := mem_ancPath_trans st hc₁_anc htop
    have hw_z₁ : w ∈ ancPath st z₁ hz₁ :=
      mem_ancPath_trans st (mem_ancPath_parent st hc₁ hpar) hc₁_z₁
    simp only [List.mem_cons] at hu
    rcases hu with rfl | hu'
    · exact trapped_of_pending_branch htwd hnt st hinv hwU hc₁ hz₁ hw_not hc₁_not
        hpar hc₁_z₁ hz₁_esc hrem
    · exact ih w hch.2 hw_z₁ u hu'

/-- Loop state invariant for `exists_drain_inside` (non-dependent `modeA`/`modeB` fields). -/
structure LoopInv {k₀ : ℕ} {D : Database α S.arity}
    (U_base bg : Finset (Fin S.keyArity → α)) (b_start : Fin S.keyArity → α)
    (G : Finset α) (start_x : Fin S.keyArity → α)
    (st : EState S q k₀ D) (stack : List (Fin S.keyArity → α))
    (esc : Option (EscData S α)) : Prop where
  round : RoundInv U_base b_start st
  nodup : stack.Nodup
  nodes_ok : ∀ u ∈ stack, ∃ hu : u ∈ st.U, u ∉ U_base ∧ G ⊆ keyOfKey u ∧
    start_x ∈ ancPath st u hu
  tail_charged : ∀ w ∈ stack.tail, ChargedToG st G w
  act_sub : actKeys st ⊆ bg ∪ stack.toFinset ∪ escNodes esc
  modeA : esc = none → List.IsChain (ModeALink U_base st G) stack
  modeB : ∀ ed, esc = some ed → EscOk U_base st G start_x ed ∧ ∀ u ∈ stack, IsTrappedThreats st G u

theorem card_act_lt_of_loopInv {D : Database α S.arity}
    {U_base bg : Finset (Fin S.keyArity → α)} {b_start : Fin S.keyArity → α}
    {G : Finset α} {start_x : Fin S.keyArity → α} {m : ℕ}
    (hG : G.card ≤ S.keyArity) (hbg : bg.card ≤ bgBudget S m)
    {st : EState S q (exploreK0 S) D} {stack : List (Fin S.keyArity → α)}
    {esc : Option (EscData S α)} (hli : LoopInv U_base bg b_start G start_x st stack esc) :
    (bg ∪ stack.toFinset ∪ escNodes esc).card ≤ bgBudget S m + (2 * S.kappa + 3) := by
  have hst_len : stack.length ≤ 2 * S.kappa + 1 := by
    cases stack with
    | nil => simp
    | cons v rest =>
      have htail := length_le_two_kappa_of_charged st hG (List.nodup_cons.mp hli.nodup).2
        hli.tail_charged
      simp only [List.length_cons]
      omega
  have hst_card : stack.toFinset.card ≤ 2 * S.kappa + 1 :=
    (List.toFinset_card_le stack).trans hst_len
  have hesc_card := card_escNodes_le_two esc
  have h1 := Finset.card_union_le (bg ∪ stack.toFinset) (escNodes esc)
  have h2 := Finset.card_union_le bg stack.toFinset
  omega

end Papers.arxiv_2309_12059.NoTripathInternal
