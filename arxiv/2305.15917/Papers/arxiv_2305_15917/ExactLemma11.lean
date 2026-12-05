module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leif Eriksson, Victor Lagerkvist, "A Fast
   Algorithm for Consistency Checking Partially Ordered Time", arXiv:2305.15917,
   https://arxiv.org/abs/2305.15917. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_15917.Defs
public import Papers.arxiv_2305_15917.BasicLemmas
public import Papers.arxiv_2305_15917.RankOrder

/-!
# Exact Lemma 11 (`no_forced_pair_of_no_pathChain`)

This module proves Exact Lemma 11 (repairing Lemma `lem:RRoracleDiff`, `main.tex:716-747` for all
POT instances including equality `=`): on a 4-consistent, consistent TOP network `P ∘ f` with no
Rule-2 pairs and no path-chains (`PC = ∅`), orienting any incomparable pair preserves consistency.
-/

public section

namespace Papers.arxiv_2305_15917

/-! ### Exact Lemma 11 (`no_forced_pair_of_no_pathChain`, repairing `lem:RRoracleDiff`) -/

/-- Auxiliary alternating-chain relation used in the proof of Exact Lemma 11:
`HasAltChain P T f u v` means there is a non-empty alternating chain of oriented `P`-pairs
(ordered with `p.2 <_T p.1` and `(f p.1 p.2).erase .eq = {.lt, .gt}`) linked by `f`-edges
`⊆ {.lt, .eq}` from `u` to `v`. -/
private def HasAltChain {n : ℕ} (P : PartialOrder (Fin n)) (T : LinearOrder (Fin n))
    (f : MultiRelNet (Fin n)) (u v : Fin n) : Prop :=
  ∃ pairs : List (Fin n × Fin n),
    pairs ≠ [] ∧
    (∀ p ∈ pairs, inducedRel P p.1 p.2 = .par ∧ T.lt p.2 p.1 ∧
      (f p.1 p.2).erase .eq = {.lt, .gt}) ∧
    (∀ i (hi : i + 1 < pairs.length),
      P.lt pairs[i].1 pairs[i + 1].1 ∧ f pairs[i].1 pairs[i + 1].2 ⊆ {.lt, .eq}) ∧
    (∀ first, pairs.head? = some first →
      u = first.2 ∨ (P.lt u first.2 ∧ f u first.2 ⊆ {.lt, .eq})) ∧
    (∀ last, pairs.getLast? = some last →
      v = last.1 ∨ (P.lt last.1 v ∧ f last.1 v ⊆ {.lt, .eq}))

/-- **Exact Lemma 11 (`lem:RRoracleDiff`, repaired for all POT instances including `=`)**:
Suppose `P ∘ f = f` is 4-consistent, consistent, has no Rule-2 pairs (`∀ x ∥_P y, <, > ∈ f x y`),
and has no path-chains (`PC = ∅`). Then orienting any incomparable pair `{a, b}` of `P` preserves
consistency. -/
public theorem no_forced_pair_of_no_pathChain {n : ℕ} {P : PartialOrder (Fin n)} (hTOP : IsTOP P)
    {f : MultiRelNet (Fin n)} (hfP : composePO P f = f) (h4 : IsFourConsistent f)
    (hcons : IsConsistentMultiRelNet f)
    (hrule2 : ∀ x y, inducedRel P x y = .par → .lt ∈ f x y ∧ .gt ∈ f x y)
    (hnoPC : ∀ x y, inducedRel P x y = .par → ¬ IsPathChainPair P f x y)
    {a b : Fin n} (hab : inducedRel P a b = .par) :
    IsConsistentMultiRelNet (composePO (orientPair P hTOP hab) f) := by
  classical
  have h3 : IsThreeConsistent f := h4.isThreeConsistent
  have hne : ∀ x y, (f x y).Nonempty := by
    rcases hcons with ⟨g, _, hgm⟩; exact fun x y => ⟨g x y, hgm x y⟩
  have hmem_P : ∀ x y r, r ∈ f x y →
      (P.lt x y → r ≠ .gt) ∧ (P.lt y x → r ≠ .lt) ∧ (x = y → r = .eq) := by
    intro x y r hr
    rw [← hfP, mem_composePO_iff] at hr
    exact ⟨fun h => hr.2.1 ((inducedRel_eq_lt_iff P x y).mpr h),
      fun h => hr.2.2.1 ((inducedRel_eq_gt_iff P x y).mpr h),
      fun h => hr.2.2.2 ((inducedRel_eq_eq_iff P x y).mpr h)⟩
  -- Step 1: No vertex `x` of an incomparable pair of `P` has `f x w = {.eq}` for `w ≠ x`.
  have hno_eq_on_par : ∀ x y w, inducedRel P x y = .par → f x w = {.eq} → w = x := by
    intro x y w hxy hxw
    by_contra hwx
    have hwy : w ≠ y := by
      intro h; subst w
      have hlt := (hrule2 x y hxy).1
      rw [hxw] at hlt; simp at hlt
    rcases hTOP.lt_or_gt_of_par hxy hwx hwy with ⟨hwx_lt, hwy_lt⟩ | ⟨hxw_lt, hyw_lt⟩
    · have hfx : f x y = f w y := h3.eq_congr_left hxw y
      have hgt := (hrule2 x y hxy).2
      rw [hfx] at hgt
      exact (hmem_P w y .gt hgt).1 hwy_lt rfl
    · have hfx : f x y = f w y := h3.eq_congr_left hxw y
      have hlt := (hrule2 x y hxy).1
      rw [hfx] at hlt
      exact (hmem_P w y .lt hlt).2.1 hyw_lt rfl
  -- Step 2: `f x y ⊆ {.lt, .eq}` is transitive by 3-consistency.
  have hle_trans : ∀ x y z, f x y ⊆ {.lt, .eq} → f y z ⊆ {.lt, .eq} → f x z ⊆ {.lt, .eq} := by
    intro x y z hxy hyz r hr
    have hloc := h3 x y z
    have hx : x ∈ ({x, y, z} : Set (Fin n)) := by simp
    have hy : y ∈ ({x, y, z} : Set (Fin n)) := by simp
    have hz : z ∈ ({x, y, z} : Set (Fin n)) := by simp
    obtain ⟨g, hg, hgm, hgr⟩ := (hloc x hx z hz r).mp hr
    have hgc := (isConsistentRelNet_iff g).mp hg
    have h1 : g ⟨x, hx⟩ ⟨y, hy⟩ = .lt ∨ g ⟨x, hx⟩ ⟨y, hy⟩ = .eq := by
      have := hxy (hgm ⟨x, hx⟩ ⟨y, hy⟩); simpa using this
    have h2 : g ⟨y, hy⟩ ⟨z, hz⟩ = .lt ∨ g ⟨y, hy⟩ ⟨z, hz⟩ = .eq := by
      have := hyz (hgm ⟨y, hy⟩ ⟨z, hz⟩); simpa using this
    have h3' := (hgc.2.2 ⟨x, hx⟩ ⟨y, hy⟩ ⟨z, hz⟩ h1 h2).1
    rw [hgr] at h3'; simpa using h3'
  -- Step 3: Extend `P' = orientPair P hTOP hab` to a linear order `T`!
  let P' := orientPair P hTOP hab
  have hP'_TOP : IsTOP P' := isTOP_orientPair hTOP hab
  -- Construct a linear extension `T` of `P'` directly using a trivial consistent `RelNet`.
  let g_triv : RelNet (Fin n) := fun x y => inducedRel P' x y
  have hg_triv : IsConsistentRelNet g_triv := ⟨Fin n, P', id, fun _ _ => rfl⟩
  have hnogt_triv : ∀ u v, P'.lt u v → g_triv u v ≠ .gt := fun u v h => by
    dsimp only [g_triv]; rw [(inducedRel_eq_lt_iff P' u v).mpr h]; decide
  let T : LinearOrder (Fin n) := linearOrderOfTOP P' hP'_TOP g_triv hg_triv hnogt_triv
  have hP_irrefl : ∀ x : Fin n, ¬ P.lt x x := @lt_irrefl _ P.toPreorder
  have hP_trans : ∀ {x y z : Fin n}, P.lt x y → P.lt y z → P.lt x z := @lt_trans _ P.toPreorder
  have hP_le_of_lt : ∀ {x y : Fin n}, P.lt x y → P.le x y := @le_of_lt _ P.toPreorder
  have hP_ne_of_lt : ∀ {x y : Fin n}, P.lt x y → x ≠ y := @ne_of_lt _ P.toPreorder
  have hT_irrefl : ∀ x : Fin n, ¬ T.lt x x := @lt_irrefl _ T.toPartialOrder.toPreorder
  have hT_trans : ∀ {x y z : Fin n}, T.lt x y → T.lt y z → T.lt x z :=
    @lt_trans _ T.toPartialOrder.toPreorder
  have hT_ne_of_lt : ∀ {x y : Fin n}, T.lt x y → x ≠ y := @ne_of_lt _ T.toPartialOrder.toPreorder
  have hT_trich : ∀ x y : Fin n, T.lt x y ∨ x = y ∨ T.lt y x := @lt_trichotomy _ T
  have hP_le_T : ∀ u v, P.le u v → T.le u v := fun u v h =>
    linearOrderOfTOP_extends P' hP'_TOP g_triv hg_triv hnogt_triv u v (Or.inl h)
  have hP_lt_T : ∀ u v, P.lt u v → T.lt u v := fun u v h => by
    have h' := (P.lt_iff_le_not_ge u v).mp h
    refine linearOrderOfTOP_lt_of_lt P' hP'_TOP g_triv hg_triv hnogt_triv u v ⟨Or.inl h'.1, ?_⟩
    rintro (hvu | ⟨h1, h2⟩)
    · exact h'.2 hvu
    · exact ((inducedRel_eq_par_iff P a b).mp hab).2 (h1 ▸ h2 ▸ h'.1)
  -- Step 4: Every `HasAltChain P T f u v` implies `T.lt u v ∧ .lt ∈ f u v`!
  have halt_props : ∀ u v, HasAltChain P T f u v → T.lt u v ∧ .lt ∈ f u v := by
    intro u v ⟨pairs, hne_p, hp_all, hp_step, hp_head, hp_last⟩
    have hlen_pos : 0 < pairs.length := List.length_pos_of_ne_nil hne_p
    let first := pairs[0]
    let last := pairs[pairs.length - 1]
    have hfirst_head : pairs.head? = some first := List.head?_eq_some_iff.mpr
      ⟨pairs.tail, by
        cases h : pairs with
        | nil => exact absurd h hne_p
        | cons x xs => simp [first, h]⟩
    have hlast_last : pairs.getLast? = some last := by
      rw [List.getLast?_eq_getElem?]
      simp [last, hlen_pos]
    have hfirst_mem : first ∈ pairs := List.getElem_mem hlen_pos
    have hlast_mem : last ∈ pairs := List.getElem_mem (Nat.sub_lt hlen_pos Nat.one_pos)
    have hfirst_par := (hp_all first hfirst_mem).1
    have hlast_par := (hp_all last hlast_mem).1
    have hchain_lt : ∀ k (hk : k < pairs.length), k > 0 → P.lt pairs[0].1 pairs[k].1 := by
      intro k hk hpos
      induction k with
      | zero => omega
      | succ k ih =>
        by_cases hk0 : k = 0
        · subst hk0; exact (hp_step 0 hk).1
        · exact hP_trans (ih (by omega) (by omega)) (hp_step k hk).1
    by_cases hsing : pairs.length = 1 ∧ u = first.2 ∧ v = last.1
    · rcases hsing with ⟨hlen1, rfl, rfl⟩
      have hfl : last = first := by simp [first, last, hlen1]
      rw [hfl]
      have hgt_12 : .gt ∈ f first.1 first.2 := by
        have := (hp_all first hfirst_mem).2.2
        have hmem_gt : .gt ∈ (f first.1 first.2).erase .eq := by rw [this]; simp
        exact Finset.mem_of_mem_erase hmem_gt
      have hlt_21 : .lt ∈ f first.2 first.1 := (h3.mem_swap_iff first.1 first.2 .gt).mpr hgt_12
      exact ⟨(hp_all first hfirst_mem).2.1, hlt_21⟩
    · have hPuv : P.lt u v := by
        have hle_u : P.lt u first.1 ∨ u = first.2 := by
          rcases hp_head first hfirst_head with rfl | ⟨hu_lt, _⟩
          · exact Or.inr rfl
          · left
            have hne1 : u ≠ first.1 := fun h => by
              subst h
              exact ((inducedRel_eq_par_iff P first.1 first.2).mp hfirst_par).1
                (hP_le_of_lt hu_lt)
            have hne2 : u ≠ first.2 := hP_ne_of_lt hu_lt
            rcases hTOP.lt_or_gt_of_par hfirst_par hne1 hne2 with ⟨h1, _⟩ | ⟨_, h2⟩
            · exact h1
            · exact absurd (hP_trans hu_lt h2) (hP_irrefl _)
        have hle_v : P.lt last.1 v ∨ v = last.1 := by
          rcases hp_last last hlast_last with rfl | ⟨hv_lt, _⟩
          · exact Or.inr rfl
          · exact Or.inl hv_lt
        by_cases hlen1 : pairs.length = 1
        · have hfl : last = first := by simp [first, last, hlen1]
          rw [hfl] at hle_v
          rcases hle_u with hu1 | rfl <;> rcases hle_v with hv1 | rfl
          · exact hP_trans hu1 hv1
          · exact hu1
          · have hne1 : v ≠ first.1 := (hP_ne_of_lt hv1).symm
            have hne2 : v ≠ first.2 := fun h => by
              subst h
              exact ((inducedRel_eq_par_iff P first.1 first.2).mp hfirst_par).1
                (hP_le_of_lt hv1)
            rcases hTOP.lt_or_gt_of_par hfirst_par hne1 hne2 with ⟨h1, _⟩ | ⟨_, h2⟩
            · exact absurd (hP_trans hv1 h1) (hP_irrefl _)
            · exact h2
          · exact absurd ⟨hlen1, rfl, congrArg Prod.fst hfl.symm⟩ hsing
        · have hfl_lt : P.lt first.1 last.1 := hchain_lt (pairs.length - 1) (by omega) (by omega)
          have hu_lt_last : P.lt u last.1 := by
            rcases hle_u with hu1 | rfl
            · exact hP_trans hu1 hfl_lt
            · have hne1 : last.1 ≠ first.1 := (hP_ne_of_lt hfl_lt).symm
              have hne2 : last.1 ≠ first.2 := fun h => by
                rw [h] at hfl_lt
                exact ((inducedRel_eq_par_iff P first.1 first.2).mp hfirst_par).1
                  (hP_le_of_lt hfl_lt)
              rcases hTOP.lt_or_gt_of_par hfirst_par hne1 hne2 with ⟨h1, _⟩ | ⟨_, h2⟩
              · exact absurd (hP_trans hfl_lt h1) (hP_irrefl _)
              · exact h2
          rcases hle_v with hv1 | rfl
          · exact hP_trans hu_lt_last hv1
          · exact hu_lt_last
      refine ⟨hP_lt_T u v hPuv, ?_⟩
      by_contra hnlt
      have hneq : f u v ≠ {.eq} := by
        intro heq_uv
        rcases hp_head first hfirst_head with rfl | ⟨hu_lt, hu_sub⟩
        · exact (hP_ne_of_lt hPuv).symm (hno_eq_on_par first.2 first.1 v
            (by rw [inducedRel_swap, hfirst_par]; rfl) heq_uv)
        · have hvu : f v u = {.eq} := by
            ext r; simp only [Finset.mem_singleton]
            constructor
            · intro hr
              have := (h3.mem_swap_iff u v r.inv).mp (by simpa using hr)
              rw [heq_uv, Finset.mem_singleton] at this
              simpa using congrArg PotRel.inv this
            · rintro rfl; exact (h3.mem_swap_iff u v .eq).mpr (by simp [heq_uv])
          have hfv_sub : f v first.2 ⊆ {.lt, .eq} := (h3.eq_congr_left hvu first.2) ▸ hu_sub
          have hfirst1_le_v : P.le first.1 v := by
            rcases hp_last last hlast_last with rfl | ⟨hv_lt, _⟩
            · by_cases hlen1 : pairs.length = 1
              · have hfl : last = first := by simp [first, last, hlen1]
                rw [hfl]; exact P.le_refl _
              · exact hP_le_of_lt (hchain_lt (pairs.length - 1) (by omega) (by omega))
            · by_cases hlen1 : pairs.length = 1
              · have hfl : last = first := by simp [first, last, hlen1]
                rw [hfl] at hv_lt; exact hP_le_of_lt hv_lt
              · exact hP_le_of_lt
                  (hP_trans (hchain_lt (pairs.length - 1) (by omega) (by omega)) hv_lt)
          have hfirst2_lt_v : P.lt first.2 v := by
            have hne1 : v ≠ first.1 := by
              intro h; subst h
              have hgt := (hrule2 first.1 first.2 hfirst_par).2
              have := hfv_sub hgt; simp at this
            have hne2 : v ≠ first.2 := fun h =>
              ((inducedRel_eq_par_iff P first.1 first.2).mp hfirst_par).1 (h ▸ hfirst1_le_v)
            rcases hTOP.lt_or_gt_of_par hfirst_par hne1 hne2 with ⟨_, hv2⟩ | ⟨_, h2v⟩
            · exact absurd (P.le_trans _ _ _ hfirst1_le_v (hP_le_of_lt hv2))
                ((inducedRel_eq_par_iff P first.1 first.2).mp hfirst_par).1
            · exact h2v
          have hfv_eq : f v first.2 = {.eq} := by
            ext r; simp only [Finset.mem_singleton]
            constructor
            · intro hr
              have hr' := hfv_sub hr; simp only [Finset.mem_insert, Finset.mem_singleton] at hr'
              rcases hr' with rfl | rfl
              · exact absurd rfl ((hmem_P v first.2 .lt hr).2.1 hfirst2_lt_v)
              · rfl
            · rintro rfl
              rcases hne v first.2 with ⟨r, hr⟩
              have hr' := hfv_sub hr; simp only [Finset.mem_insert, Finset.mem_singleton] at hr'
              rcases hr' with rfl | rfl
              · exact absurd rfl ((hmem_P v first.2 .lt hr).2.1 hfirst2_lt_v)
              · exact hr
          have hfv_swap : f first.2 v = {.eq} := by
            ext r; simp only [Finset.mem_singleton]
            constructor
            · intro hr
              have := (h3.mem_swap_iff v first.2 r.inv).mp (by simpa using hr)
              rw [hfv_eq, Finset.mem_singleton] at this
              simpa using congrArg PotRel.inv this
            · rintro rfl; exact (h3.mem_swap_iff v first.2 .eq).mpr (by simp [hfv_eq])
          exact (hP_ne_of_lt hfirst2_lt_v).symm (hno_eq_on_par first.2 first.1 v
            (by rw [inducedRel_swap, hfirst_par]; rfl) hfv_swap)
      have hpar_mem : .par ∈ f u v := by
        by_contra hnpar
        apply hneq
        ext t; simp only [Finset.mem_singleton]
        constructor
        · intro ht
          cases t
          · exact absurd ht hnlt
          · exact absurd rfl ((hmem_P u v .gt ht).1 hPuv)
          · exact absurd ht hnpar
          · rfl
        · rintro rfl
          rcases hne u v with ⟨r, hr⟩
          cases r
          · exact absurd hr hnlt
          · exact absurd rfl ((hmem_P u v .gt hr).1 hPuv)
          · exact absurd hr hnpar
          · exact hr
      have hpar_erase' : (composePO P f u v).erase .eq = {.par} := by
        rw [hfP]
        ext r; simp only [Finset.mem_erase, Finset.mem_singleton]
        constructor
        · rintro ⟨hrne, hrmem⟩
          cases r
          · exact absurd hrmem hnlt
          · exact absurd rfl ((hmem_P u v .gt hrmem).1 hPuv)
          · rfl
          · exact absurd rfl hrne
        · rintro rfl; exact ⟨by decide, hpar_mem⟩
      exact hnoPC first.1 first.2 hfirst_par ⟨u, v, pairs, hPuv, hpar_erase', hfirst_mem,
        fun p hp => ⟨(hp_all p hp).1, by rw [hfP]; exact (hp_all p hp).2.2⟩,
        fun i hi => ⟨(hp_step i hi).1, by rw [hfP]; exact (hp_step i hi).2⟩,
        fun q hq => by rw [hfP]; exact hp_head q hq,
        fun q hq => by rw [hfP]; exact hp_last q hq⟩
  -- Step 5: Define the preorder `R u v := f u v ⊆ {.lt, .eq} ∨ HasAltChain P T f u v` and prove
  -- it is reflexive and transitive!
  let R : Fin n → Fin n → Prop := fun u v => f u v ⊆ {.lt, .eq} ∨ HasAltChain P T f u v
  have hR_refl : ∀ x, R x x := fun x => Or.inl (by rw [h3.self_eq hne x]; simp)
  -- Helper: `f x p.2 ⊆ {.lt, .eq}` on a `P`-pair `p` forces `x = p.2 ∨ P.lt x p.2`.
  have hle_to_par : ∀ x (p : Fin n × Fin n), inducedRel P p.1 p.2 = .par →
      f x p.2 ⊆ {.lt, .eq} → x = p.2 ∨ P.lt x p.2 := by
    intro x p hp hsub
    cases hrel : inducedRel P x p.2
    · exact Or.inr ((inducedRel_eq_lt_iff P x p.2).mp hrel)
    · exfalso
      have hgt : P.lt p.2 x := (inducedRel_eq_gt_iff P x p.2).mp hrel
      have hfeq : f x p.2 = {.eq} := by
        ext r; simp only [Finset.mem_singleton]
        constructor
        · intro hr
          have hr' := hsub hr; simp only [Finset.mem_insert, Finset.mem_singleton] at hr'
          rcases hr' with rfl | rfl
          · exact absurd rfl ((hmem_P x p.2 .lt hr).2.1 hgt)
          · rfl
        · rintro rfl
          rcases hne x p.2 with ⟨r, hr⟩
          have hr' := hsub hr; simp only [Finset.mem_insert, Finset.mem_singleton] at hr'
          rcases hr' with rfl | rfl
          · exact absurd rfl ((hmem_P x p.2 .lt hr).2.1 hgt)
          · exact hr
      have hfeq' : f p.2 x = {.eq} := by
        ext r; simp only [Finset.mem_singleton]
        constructor
        · intro hr
          have := (h3.mem_swap_iff x p.2 r.inv).mp (by simpa using hr)
          rw [hfeq, Finset.mem_singleton] at this
          simpa using congrArg PotRel.inv this
        · rintro rfl; exact (h3.mem_swap_iff x p.2 .eq).mpr (by simp [hfeq])
      exact (hP_ne_of_lt hgt).symm
        (hno_eq_on_par p.2 p.1 x (by rw [inducedRel_swap, hp]; rfl) hfeq')
    · exfalso
      have hne_xp : x ≠ p.2 := fun h =>
        ((inducedRel_eq_par_iff P x p.2).mp hrel).1 (h ▸ P.le_refl _)
      have hp_ne : p.1 ≠ p.2 := fun h =>
        ((inducedRel_eq_par_iff P p.1 p.2).mp hp).1 (h ▸ P.le_refl _)
      have hxp1 : x = p.1 := hTOP p.2 x p.1 hne_xp hp_ne
        (by rw [inducedRel_swap, hrel]; rfl) (by rw [inducedRel_swap, hp]; rfl)
      subst hxp1
      have hgt := (hrule2 p.1 p.2 hp).2
      have := hsub hgt; simp at this
    · exact Or.inl ((inducedRel_eq_eq_iff P x p.2).mp hrel)
  have hle_from_par : ∀ (p : Fin n × Fin n) z, inducedRel P p.1 p.2 = .par →
      f p.1 z ⊆ {.lt, .eq} → z = p.1 ∨ P.lt p.1 z := by
    intro p z hp hsub
    cases hrel : inducedRel P p.1 z
    · exact Or.inr ((inducedRel_eq_lt_iff P p.1 z).mp hrel)
    · exfalso
      have hgt : P.lt z p.1 := (inducedRel_eq_gt_iff P p.1 z).mp hrel
      have hfeq : f p.1 z = {.eq} := by
        ext r; simp only [Finset.mem_singleton]
        constructor
        · intro hr
          have hr' := hsub hr; simp only [Finset.mem_insert, Finset.mem_singleton] at hr'
          rcases hr' with rfl | rfl
          · exact absurd rfl ((hmem_P p.1 z .lt hr).2.1 hgt)
          · rfl
        · rintro rfl
          rcases hne p.1 z with ⟨r, hr⟩
          have hr' := hsub hr; simp only [Finset.mem_insert, Finset.mem_singleton] at hr'
          rcases hr' with rfl | rfl
          · exact absurd rfl ((hmem_P p.1 z .lt hr).2.1 hgt)
          · exact hr
      exact hP_ne_of_lt hgt (hno_eq_on_par p.1 p.2 z hp hfeq)
    · exfalso
      have hne_zp : z ≠ p.1 := fun h =>
        ((inducedRel_eq_par_iff P p.1 z).mp hrel).1 (h ▸ P.le_refl _)
      have hp_ne : p.2 ≠ p.1 := fun h =>
        ((inducedRel_eq_par_iff P p.1 p.2).mp hp).2 (h ▸ P.le_refl _)
      have hzp2 : z = p.2 := hTOP p.1 z p.2 hne_zp hp_ne hrel hp
      subst hzp2
      have hgt := (hrule2 p.1 p.2 hp).2
      have := hsub hgt; simp at this
    · exact Or.inl ((inducedRel_eq_eq_iff P p.1 z).mp hrel).symm
  have hR_trans : ∀ x y z, R x y → R y z → R x z := by
    intro x y z hxy hyz
    rcases hxy with hxy0 | ⟨p₁, hne₁, hall₁, hstep₁, hhead₁, hlast₁⟩ <;>
      rcases hyz with hyz0 | ⟨p₂, hne₂, hall₂, hstep₂, hhead₂, hlast₂⟩
    · exact Or.inl (hle_trans x y z hxy0 hyz0)
    · right
      refine ⟨p₂, hne₂, hall₂, hstep₂, fun first hf => ?_, hlast₂⟩
      have hxf : f x first.2 ⊆ {.lt, .eq} := by
        rcases hhead₂ first hf with rfl | ⟨_, hsub⟩
        · exact hxy0
        · exact hle_trans x y first.2 hxy0 hsub
      have hmem : first ∈ p₂ := List.mem_of_head? hf
      rcases hle_to_par x first (hall₂ first hmem).1 hxf with rfl | hlt
      · exact Or.inl rfl
      · exact Or.inr ⟨hlt, hxf⟩
    · right
      refine ⟨p₁, hne₁, hall₁, hstep₁, hhead₁, fun last hl => ?_⟩
      have hlz : f last.1 z ⊆ {.lt, .eq} := by
        rcases hlast₁ last hl with rfl | ⟨_, hsub⟩
        · exact hyz0
        · exact hle_trans last.1 y z hsub hyz0
      have hmem : last ∈ p₁ := List.mem_of_getLast? hl
      rcases hle_from_par last z (hall₁ last hmem).1 hlz with rfl | hlt
      · exact Or.inl rfl
      · exact Or.inr ⟨hlt, hlz⟩
    · right
      have hlen₁ : 0 < p₁.length := List.length_pos_of_ne_nil hne₁
      have hlen₂ : 0 < p₂.length := List.length_pos_of_ne_nil hne₂
      let last₁ := p₁[p₁.length - 1]
      let first₂ := p₂[0]
      have hl₁ : p₁.getLast? = some last₁ := by rw [List.getLast?_eq_getElem?]; simp [last₁, hlen₁]
      have hf₂ : p₂.head? = some first₂ := List.head?_eq_some_iff.mpr
        ⟨p₂.tail, by cases h : p₂ with | nil => exact absurd h hne₂ | cons a as => simp [first₂, h]⟩
      have hmem_l₁ : last₁ ∈ p₁ := List.getElem_mem (Nat.sub_lt hlen₁ Nat.one_pos)
      have hmem_f₂ : first₂ ∈ p₂ := List.getElem_mem hlen₂
      have hjunc_sub : f last₁.1 first₂.2 ⊆ {.lt, .eq} := by
        rcases hlast₁ last₁ hl₁ with rfl | ⟨_, hsub1⟩ <;>
          rcases hhead₂ first₂ hf₂ with h | ⟨_, hsub2⟩
        · rw [h, h3.self_eq hne first₂.2]; simp
        · exact hsub2
        · rw [← h]; exact hsub1
        · exact hle_trans last₁.1 y first₂.2 hsub1 hsub2
      have hjunc_lt : P.lt last₁.1 first₂.1 := by
        have hlt2 : P.lt last₁.1 first₂.2 := by
          rcases hle_from_par last₁ first₂.2 (hall₁ last₁ hmem_l₁).1 hjunc_sub with heq | hlt
          · exfalso
            have hp_l₁ := (hall₁ last₁ hmem_l₁).1
            have hp_f₂ := (hall₂ first₂ hmem_f₂).1
            have hne_l : last₁.2 ≠ last₁.1 := fun h =>
              ((inducedRel_eq_par_iff P last₁.1 last₁.2).mp hp_l₁).2 (h ▸ P.le_refl _)
            have hne_f : first₂.1 ≠ first₂.2 := fun h =>
              ((inducedRel_eq_par_iff P first₂.1 first₂.2).mp hp_f₂).1 (h ▸ P.le_refl _)
            have hpar_l : inducedRel P last₁.1 last₁.2 = .par := hp_l₁
            have hpar_f : inducedRel P first₂.2 first₂.1 = .par := by
              rw [inducedRel_swap, hp_f₂]; rfl
            have hfeq : first₂.1 = last₁.2 :=
              hTOP last₁.1 first₂.1 last₁.2 (heq ▸ hne_f) hne_l (heq ▸ hpar_f) hpar_l
            have hT1 := (hall₁ last₁ hmem_l₁).2.1
            have hT2 := (hall₂ first₂ hmem_f₂).2.1
            rw [heq, hfeq] at hT2
            exact hT_irrefl _ (hT_trans hT1 hT2)
          · exact hlt
        have hp_f₂ := (hall₂ first₂ hmem_f₂).1
        have hne1 : last₁.1 ≠ first₂.1 := fun h => by
          rw [h] at hlt2
          exact ((inducedRel_eq_par_iff P first₂.1 first₂.2).mp hp_f₂).1 (hP_le_of_lt hlt2)
        have hne2 : last₁.1 ≠ first₂.2 := hP_ne_of_lt hlt2
        rcases hTOP.lt_or_gt_of_par hp_f₂ hne1 hne2 with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact h1
        · exact absurd (hP_trans hlt2 h2) (hP_irrefl _)
      refine ⟨p₁ ++ p₂, by simp [hne₁], fun p hp => ?_, fun i hi => ?_,
        fun first hf => ?_, fun last hl => ?_⟩
      · rcases List.mem_append.mp hp with h | h
        · exact hall₁ p h
        · exact hall₂ p h
      · simp only [List.length_append] at hi
        by_cases hlt1 : i + 1 < p₁.length
        · simp only [List.getElem_append_left (by omega : i < p₁.length),
            List.getElem_append_left hlt1]
          exact hstep₁ i hlt1
        · by_cases heq1 : i + 1 = p₁.length
          · have hi1 : i = p₁.length - 1 := by omega
            simp only [List.getElem_append_left (by omega : i < p₁.length),
              List.getElem_append_right (by omega : p₁.length ≤ i + 1)]
            have hfirst_eq : p₂[i + 1 - p₁.length] = first₂ := by
              dsimp only [first₂]; congr 1; omega
            have hlast_eq : p₁[i] = last₁ := by dsimp only [last₁]; congr 1
            rw [hlast_eq, hfirst_eq]
            exact ⟨hjunc_lt, hjunc_sub⟩
          · simp only [List.getElem_append_right (by omega : p₁.length ≤ i),
              List.getElem_append_right (by omega : p₁.length ≤ i + 1)]
            have hnext_eq : p₂[i + 1 - p₁.length] = p₂[(i - p₁.length) + 1] := by
              congr 1; omega
            rw [hnext_eq]
            exact hstep₂ (i - p₁.length) (by omega)
      · rw [List.head?_append_of_ne_nil _ hne₁] at hf
        exact hhead₁ first hf
      · rw [List.getLast?_append_of_ne_nil _ hne₂] at hl
        exact hlast₂ last hl
  -- Step 6: Build the consistent `RelNet` `g` from preorder `R` and verify `g ⪯ composePO T f`!
  let g : RelNet (Fin n) := fun u v =>
    if R u v ∧ R v u then .eq
    else if R u v then .lt
    else if R v u then .gt
    else .par
  have hg_cons : IsConsistentRelNet g := by
    rw [isConsistentRelNet_iff]
    refine ⟨fun x => by simp [g, hR_refl x], fun x y => by
      dsimp only [g]
      by_cases h1 : R x y <;> by_cases h2 : R y x <;> simp [h1, h2],
      fun x y z hxy hyz => ?_⟩
    have hxyR : R x y := by
      dsimp only [g] at hxy; split_ifs at hxy with h1 h2 h3 <;>
        first | exact h1.1 | exact h2 | (rcases hxy with h | h <;> cases h)
    have hyzR : R y z := by
      dsimp only [g] at hyz; split_ifs at hyz with h1 h2 h3 <;>
        first | exact h1.1 | exact h2 | (rcases hyz with h | h <;> cases h)
    have hxzR : R x z := hR_trans x y z hxyR hyzR
    refine ⟨?_, ?_⟩
    · dsimp only [g]; split_ifs <;> simp_all
    · intro hlt
      have hnot : ¬ R z x := by
        intro hzx
        rcases hlt with h1 | h2
        · have hyx : R y x := hR_trans y z x hyzR hzx
          dsimp only [g] at h1; simp [hxyR, hyx] at h1
        · have hzy : R z y := hR_trans z x y hzx hxyR
          dsimp only [g] at h2; simp [hyzR, hzy] at h2
      dsimp only [g]; simp [hxzR, hnot]
  have hg_mem : ∀ x y, g x y ∈ composePO T.toPartialOrder f x y := by
    -- Helper: `R u v ∧ R v u → f u v = {.eq}`!
    have hReq : ∀ u v, R u v → R v u → f u v = {.eq} := by
      intro u v huv hvu
      rcases huv with huv0 | halt1
      · rcases hvu with hvu0 | halt2
        · ext r; simp only [Finset.mem_singleton]
          constructor
          · intro hr
            have hr' := huv0 hr; simp only [Finset.mem_insert, Finset.mem_singleton] at hr'
            rcases hr' with rfl | rfl
            · have hgt : .gt ∈ f v u := (h3.mem_swap_iff u v .lt).mpr hr
              have := hvu0 hgt; simp at this
            · rfl
          · rintro rfl
            rcases hne u v with ⟨r, hr⟩
            have hr' := huv0 hr; simp only [Finset.mem_insert, Finset.mem_singleton] at hr'
            rcases hr' with rfl | rfl
            · have hgt : .gt ∈ f v u := (h3.mem_swap_iff u v .lt).mpr hr
              have := hvu0 hgt; simp at this
            · exact hr
        · exfalso
          have hlt := (halt_props v u halt2).2
          have hgt : .gt ∈ f u v := (h3.mem_swap_iff v u .lt).mpr hlt
          have := huv0 hgt; simp at this
      · exfalso
        have hlt := (halt_props u v halt1).2
        rcases hvu with hvu0 | halt2
        · have hgt : .gt ∈ f v u := (h3.mem_swap_iff u v .lt).mpr hlt
          have := hvu0 hgt; simp at this
        · exact hT_irrefl _ (hT_trans (halt_props u v halt1).1 (halt_props v u halt2).1)
    -- Helper: `R u v ∧ ¬ R v u → T.lt u v ∧ .lt ∈ f u v`!
    have hRlt : ∀ u v, R u v → ¬ R v u → T.lt u v ∧ .lt ∈ f u v := by
      intro u v huv hnvu
      rcases huv with huv0 | halt
      · have hneq : f u v ≠ {.eq} := by
          intro heq
          apply hnvu; left
          intro r hr
          have hr' : r.inv ∈ f u v := (h3.mem_swap_iff u v r.inv).mp (by simpa using hr)
          rw [heq, Finset.mem_singleton] at hr'
          have : r = .eq := by simpa using congrArg PotRel.inv hr'
          simp [this]
        have hlt_mem : .lt ∈ f u v := by
          by_contra hnlt
          apply hneq
          ext r; simp only [Finset.mem_singleton]
          constructor
          · intro hr
            have hr' := huv0 hr; simp only [Finset.mem_insert, Finset.mem_singleton] at hr'
            exact hr'.resolve_left (fun h => hnlt (h ▸ hr))
          · rintro rfl
            rcases hne u v with ⟨r, hr⟩
            have hr' := huv0 hr; simp only [Finset.mem_insert, Finset.mem_singleton] at hr'
            exact hr'.resolve_left (fun h => hnlt (h ▸ hr)) ▸ hr
        have hPuv : P.lt u v := by
          cases hrel : inducedRel P u v
          · exact (inducedRel_eq_lt_iff P u v).mp hrel
          · exact absurd rfl ((hmem_P u v .lt hlt_mem).2.1 ((inducedRel_eq_gt_iff P u v).mp hrel))
          · have hgt := (hrule2 u v hrel).2
            have := huv0 hgt; simp at this
          · exfalso
            have := (inducedRel_eq_eq_iff P u v).mp hrel
            subst this; exact hneq (h3.self_eq hne u)
        exact ⟨hP_lt_T u v hPuv, hlt_mem⟩
      · exact halt_props u v halt
    intro x y
    rw [mem_composePO_iff]
    dsimp only [g]
    split_ifs with h1 h2 h3'
    · have hfeq := hReq x y h1.1 h1.2
      refine ⟨by simp [hfeq], fun _ => by decide, fun _ => by decide, fun _ => rfl⟩
    · have hlt := hRlt x y h2 (fun h => h1 ⟨h2, h⟩)
      refine ⟨hlt.2, fun _ => by decide, fun hgt =>
        absurd (hT_trans hlt.1 ((inducedRel_eq_gt_iff T.toPartialOrder x y).mp hgt)) (hT_irrefl _),
        fun heq => absurd ((inducedRel_eq_eq_iff T.toPartialOrder x y).mp heq) (hT_ne_of_lt hlt.1)⟩
    · have hlt := hRlt y x h3' (fun h => h1 ⟨h, h3'⟩)
      have hgt_mem : .gt ∈ f x y := (h3.mem_swap_iff y x .lt).mpr hlt.2
      refine ⟨hgt_mem, fun hltT =>
        absurd (hT_trans hlt.1 ((inducedRel_eq_lt_iff T.toPartialOrder x y).mp hltT)) (hT_irrefl _),
        fun _ => by decide,
        fun heq =>
          absurd ((inducedRel_eq_eq_iff T.toPartialOrder x y).mp heq).symm (hT_ne_of_lt hlt.1)⟩
    · -- `¬ R x y` and `¬ R y x`, so `.par ∈ f x y`!
      have hxy_ne : x ≠ y := fun h => h2 (h ▸ hR_refl x)
      have hpar_mem : .par ∈ f x y := by
        by_contra hnpar
        rcases hT_trich x y with hTlt | heq | hTgt
        · -- `T.lt x y` and `.par ∉ f x y`: either `P.lt x y` or `x ∥_P y` (`HasAltChain`).
          cases hrel : inducedRel P x y
          · apply h2; left
            intro r hr
            cases r
            · simp
            · exact absurd rfl ((hmem_P x y .gt hr).1 ((inducedRel_eq_lt_iff P x y).mp hrel))
            · exact absurd hr hnpar
            · simp
          · exact absurd (hT_trans hTlt (hP_lt_T y x ((inducedRel_eq_gt_iff P x y).mp hrel)))
              (hT_irrefl _)
          · apply h2; right
            have hpar_yx : inducedRel P y x = .par := by rw [inducedRel_swap, hrel]; rfl
            have herase : (f y x).erase .eq = {.lt, .gt} := by
              ext r; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
              constructor
              · rintro ⟨hrne, hrmem⟩
                cases r
                · exact Or.inl rfl
                · exact Or.inr rfl
                · exact absurd ((h3.mem_swap_iff x y .par).mp hrmem) hnpar
                · exact absurd rfl hrne
              · rintro (rfl | rfl)
                · exact ⟨by decide, (hrule2 y x hpar_yx).1⟩
                · exact ⟨by decide, (hrule2 y x hpar_yx).2⟩
            exact ⟨[(y, x)], by simp, fun p hp => by
              simp only [List.mem_singleton] at hp; subst hp; exact ⟨hpar_yx, hTlt, herase⟩,
              fun i hi => by simp at hi,
              fun q hq => by
                simp only [List.head?_cons, Option.some.injEq] at hq
                subst hq; exact Or.inl rfl,
              fun q hq => by
                simp only [List.getLast?_singleton, Option.some.injEq] at hq
                subst hq; exact Or.inl rfl⟩
          · exact hxy_ne ((inducedRel_eq_eq_iff P x y).mp hrel)
        · exact hxy_ne heq
        · have hnpar_yx : .par ∉ f y x := fun h => hnpar ((h3.mem_swap_iff x y .par).mp h)
          cases hrel : inducedRel P y x
          · apply h3'; left
            intro r hr
            cases r
            · simp
            · exact absurd rfl ((hmem_P y x .gt hr).1 ((inducedRel_eq_lt_iff P y x).mp hrel))
            · exact absurd hr hnpar_yx
            · simp
          · exact absurd (hT_trans hTgt (hP_lt_T x y ((inducedRel_eq_gt_iff P y x).mp hrel)))
              (hT_irrefl _)
          · apply h3'; right
            have hpar_xy : inducedRel P x y = .par := by rw [inducedRel_swap, hrel]; rfl
            have herase : (f x y).erase .eq = {.lt, .gt} := by
              ext r; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
              constructor
              · rintro ⟨hrne, hrmem⟩
                cases r
                · exact Or.inl rfl
                · exact Or.inr rfl
                · exact absurd hrmem hnpar
                · exact absurd rfl hrne
              · rintro (rfl | rfl)
                · exact ⟨by decide, (hrule2 x y hpar_xy).1⟩
                · exact ⟨by decide, (hrule2 x y hpar_xy).2⟩
            exact ⟨[(x, y)], by simp, fun p hp => by
              simp only [List.mem_singleton] at hp; subst hp; exact ⟨hpar_xy, hTgt, herase⟩,
              fun i hi => by simp at hi,
              fun q hq => by
                simp only [List.head?_cons, Option.some.injEq] at hq
                subst hq; exact Or.inl rfl,
              fun q hq => by
                simp only [List.getLast?_singleton, Option.some.injEq] at hq
                subst hq; exact Or.inl rfl⟩
          · exact hxy_ne ((inducedRel_eq_eq_iff P y x).mp hrel).symm
      refine ⟨hpar_mem, fun _ => by decide, fun _ => by decide,
        fun heq => absurd ((inducedRel_eq_eq_iff T.toPartialOrder x y).mp heq) hxy_ne⟩
  -- Finally, `composePO T f ⪯ composePO P' f` gives consistency of `P' ∘ f`!
  refine ⟨g, hg_cons, fun x y => ?_⟩
  have hmem_T := hg_mem x y
  rw [mem_composePO_iff] at hmem_T ⊢
  refine ⟨hmem_T.1, fun hlt => hmem_T.2.1 ?_, fun hgt => hmem_T.2.2.1 ?_,
    fun heq => hmem_T.2.2.2 ?_⟩
  · exact (inducedRel_eq_lt_iff T.toPartialOrder x y).mpr
      (linearOrderOfTOP_lt_of_lt P' hP'_TOP g_triv hg_triv hnogt_triv x y
        ((inducedRel_eq_lt_iff P' x y).mp hlt))
  · exact (inducedRel_eq_gt_iff T.toPartialOrder x y).mpr
      (linearOrderOfTOP_lt_of_lt P' hP'_TOP g_triv hg_triv hnogt_triv y x
        ((inducedRel_eq_gt_iff P' x y).mp hgt))
  · exact (inducedRel_eq_eq_iff T.toPartialOrder x y).mpr ((inducedRel_eq_eq_iff P' x y).mp heq)


end Papers.arxiv_2305_15917
