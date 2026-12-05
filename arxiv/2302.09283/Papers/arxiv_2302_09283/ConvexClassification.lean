module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Akihiro Munemasa, Yuuho Tanaka, "Convex
   subgraphs and spanning trees of the square cycles", arXiv:2302.09283 (v1),
   https://arxiv.org/abs/2302.09283. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_09283.WindowChain

/-!
# Classification of Spanning Convex Subgraphs of Square Cycles

This module completes the classification of all connected spanning triangle-convex subgraphs of
the square cycle $C_n^2$ (`Papers.arxiv_2302_09283.squareCycleGraph n`) for $n \ge 5$:

- Identification of nontrivial connected spanning convex subgraphs containing at least one frame
  edge with $S_{n, k, j}$ for $0 \le k \le \lfloor (n - 2) / 2 \rfloor$
  (`Papers.arxiv_2302_09283.eq_stripGraphWithTails_of_not_disjoint_frameFinset`).
- Full classification of nontrivial connected spanning convex subgraphs as strip graphs with tails
  $S_{n, k, j}$ via
  `Papers.arxiv_2302_09283.exists_eq_stripGraphWithTails_of_isNontrivialConnectedConvexSubgraph`
  and `Papers.arxiv_2302_09283.isNontrivialConnectedConvexSubgraph_iff`, and the three-family
  classification of all connected spanning convex subgraphs
  (`Papers.arxiv_2302_09283.connected_and_isTriangleConvex_iff`).
- Parameter rigidity and inclusion rigidity of strip graphs with tails
  (`Papers.arxiv_2302_09283.stripGraphWithTails_le_iff`,
  `Papers.arxiv_2302_09283.stripGraphWithTails_eq_iff`,
  `Papers.arxiv_2302_09283.eq_of_connected_of_le_stripGraphWithTails`).

## Main declarations

- `Papers.arxiv_2302_09283.eq_stripGraphWithTails_of_not_disjoint_frameFinset`
- `Papers.arxiv_2302_09283.exists_eq_stripGraphWithTails_of_isNontrivialConnectedConvexSubgraph`
- `Papers.arxiv_2302_09283.isNontrivialConnectedConvexSubgraph_iff`
- `Papers.arxiv_2302_09283.connected_and_isTriangleConvex_iff`
- `Papers.arxiv_2302_09283.stripGraphWithTails_le_iff`,
  `Papers.arxiv_2302_09283.stripGraphWithTails_eq_iff`,
  `Papers.arxiv_2302_09283.eq_of_connected_of_le_stripGraphWithTails`

## Source correspondence

- `arXiv:2302.09283v1`, Section 3 (`\label{sec:3}`, Spanning convex subgraphs, lines 319–423) and
  Section 4 (`\label{sec:4}`, lines 460–466):
  - Case containing a frame edge (`\label{lem:2-2}`, lines 319–411):
    `eq_stripGraphWithTails_of_not_disjoint_frameFinset`.
  - Classification of nontrivial and general connected spanning convex subgraphs
    (`\label{th:4-4}`, lines 413–422, and Section 1 line 136):
    `exists_eq_stripGraphWithTails_of_isNontrivialConnectedConvexSubgraph`,
    `isNontrivialConnectedConvexSubgraph_iff`, `connected_and_isTriangleConvex_iff`.
  - Rigidity of $(j, k)$ under subgraph inclusion among $S_{n, k, j}$ and disjointness of
    spanning-tree containment (`\label{th:gsnkj}`, lines 460–466):
    `stripGraphWithTails_le_iff`, `stripGraphWithTails_eq_iff`,
    `eq_of_connected_of_le_stripGraphWithTails`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2302_09283

open SimpleGraph

/-! ### Private arithmetic, translation, and cut-exhaustion helpers -/

private lemma intCast_zmod_eq_iff_of_Icc {n : ℕ} {a i j : ℤ}
    (hi : i ∈ Finset.Icc a (a + (n : ℤ) - 1)) (hj : j ∈ Finset.Icc a (a + (n : ℤ) - 1)) :
    (i : ZMod n) = (j : ZMod n) ↔ i = j := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]⟩
  rw [Finset.mem_Icc] at hi hj
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at h
  obtain ⟨q, hq⟩ := h
  have hn_pos : (0 : ℤ) < n := by omega
  have hlt₁ : -(n : ℤ) < j - i := by omega
  have hlt₂ : j - i < (n : ℤ) := by omega
  rcases lt_trichotomy q 0 with hqneg | rfl | hqpos
  · nlinarith
  · omega
  · nlinarith

private lemma mem_edgeSet_comap_iff {V W : Type*} {G : SimpleGraph W} {f : V → W} {e : Sym2 V} :
    e ∈ (G.comap f).edgeSet ↔ Sym2.map f e ∈ G.edgeSet := by
  induction e with | h u v => rfl

private lemma comap_squareCycleTranslateIso_cancel (n : ℕ) (G : SimpleGraph (ZMod n)) (d : ℤ) :
    (G.comap (squareCycleTranslateIso n d)).comap (squareCycleTranslateIso n (-d)) = G := by
  ext u v; simp

private lemma run_cut_eq_univ {n l s t : ℕ} [NeZero n] (hl₁ : 1 ≤ l)
    {G₀ : SimpleGraph (ZMod n)} (hG₀_le : G₀ ≤ squareCycleGraph n) (hG₀_conn : G₀.Connected)
    (he_neg1 : frameEdge n (-1) ∉ G₀.edgeSet)
    (he_l : frameEdge n l ∉ G₀.edgeSet)
    (hf_neg1 : windowEdge n (-1) ∉ G₀.edgeSet)
    (hf_lm1 : windowEdge n ((l : ℤ) - 1) ∉ G₀.edgeSet)
    (hf_s_out : windowEdge n (-2 * ((s + 1 : ℕ) : ℤ)) ∉ G₀.edgeSet)
    (he_s_out : ∀ m : ℕ, m ≤ 2 * s → frameEdge n (-1 - (m : ℤ)) ∉ G₀.edgeSet)
    (hf_t_out : windowEdge n ((l : ℤ) + 2 * (t : ℤ)) ∉ G₀.edgeSet)
    (he_t_out : ∀ m : ℕ, m ≤ 2 * t → frameEdge n ((l : ℤ) + (m : ℤ)) ∉ G₀.edgeSet) :
    (Finset.Icc (1 : ℤ) s).image (fun a : ℤ ↦ ((-2 * a : ℤ) : ZMod n)) ∪
      (Finset.Icc (0 : ℤ) l).image (fun b : ℤ ↦ (b : ZMod n)) ∪
      (Finset.Icc (1 : ℤ) t).image (fun c : ℤ ↦ (((l : ℤ) + 2 * c : ℤ) : ZMod n)) =
      Finset.univ := by
  let K_left : Finset (ZMod n) :=
    (Finset.Icc (1 : ℤ) s).image (fun a : ℤ ↦ ((-2 * a : ℤ) : ZMod n))
  let K_mid : Finset (ZMod n) := (Finset.Icc (0 : ℤ) l).image (fun b : ℤ ↦ (b : ZMod n))
  let K_right : Finset (ZMod n) :=
    (Finset.Icc (1 : ℤ) t).image (fun c : ℤ ↦ (((l : ℤ) + 2 * c : ℤ) : ZMod n))
  let K : Finset (ZMod n) := K_left ∪ K_mid ∪ K_right
  change K = Finset.univ
  have h0_mem : (0 : ZMod n) ∈ (K : Set (ZMod n)) := by
    simp only [K, K_mid, Finset.coe_union, Set.mem_union, Finset.coe_image, Set.mem_image,
      Finset.mem_coe, Finset.mem_Icc]
    exact Or.inl (Or.inr ⟨0, ⟨le_rfl, by omega⟩, Int.cast_zero⟩)
  have hK_closed : ∀ ⦃x y : ZMod n⦄, x ∈ (K : Set (ZMod n)) → G₀.Adj x y →
      y ∈ (K : Set (ZMod n)) := by
    intro x y hx hadj
    simp only [K, K_left, K_mid, K_right, Finset.coe_union, Set.mem_union, Finset.coe_image,
      Set.mem_image, Finset.mem_coe, Finset.mem_Icc] at hx ⊢
    rcases hx with (⟨a, ⟨ha₁, ha₂⟩, rfl⟩ | ⟨b, ⟨hb₀, hb₁⟩, rfl⟩) | ⟨c, ⟨hc₁, hc₂⟩, rfl⟩
    · rcases adj_intCast_cases hG₀_le hadj with ⟨rfl, he⟩ | ⟨rfl, he⟩ | ⟨rfl, he⟩ | ⟨rfl, he⟩
      · have hm := he_s_out (2 * a).toNat (by omega)
        rw [Int.toNat_of_nonneg (by omega), show -1 - 2 * a = -2 * a - 1 by ring] at hm
        exact False.elim (hm he)
      · have hm := he_s_out (2 * a - 1).toNat (by omega)
        rw [Int.toNat_of_nonneg (by omega), show -1 - (2 * a - 1) = -2 * a by ring] at hm
        exact False.elim (hm he)
      · rcases eq_or_lt_of_le ha₂ with ha_eq | ha_lt
        · rw [ha_eq, show -2 * (s : ℤ) - 2 = -2 * ((s + 1 : ℕ) : ℤ) by omega] at he
          exact False.elim (hf_s_out he)
        · exact Or.inl (Or.inl ⟨a + 1, ⟨by omega, by omega⟩, by congr 1; ring⟩)
      · rcases eq_or_lt_of_le ha₁ with ha_eq | ha_gt
        · exact Or.inl (Or.inr ⟨0, ⟨le_rfl, by omega⟩, by congr 1; omega⟩)
        · exact Or.inl (Or.inl ⟨a - 1, ⟨by omega, by omega⟩, by congr 1; ring⟩)
    · rcases adj_intCast_cases hG₀_le hadj with ⟨rfl, he⟩ | ⟨rfl, he⟩ | ⟨rfl, he⟩ | ⟨rfl, he⟩
      · rcases eq_or_lt_of_le hb₀ with rfl | hb_pos
        · rw [zero_sub] at he; exact False.elim (he_neg1 he)
        · exact Or.inl (Or.inr ⟨b - 1, ⟨by omega, by omega⟩, rfl⟩)
      · rcases eq_or_lt_of_le hb₁ with hb_eq | hb_lt
        · rw [hb_eq] at he; exact False.elim (he_l he)
        · exact Or.inl (Or.inr ⟨b + 1, ⟨by omega, by omega⟩, rfl⟩)
      · rcases eq_or_lt_of_le hb₀ with rfl | hb_pos
        · rcases eq_or_ne s 0 with hs0 | hs0
          · rw [hs0] at hf_s_out; exact False.elim (hf_s_out (by simpa using he))
          · exact Or.inl (Or.inl ⟨1, ⟨le_rfl, by omega⟩, rfl⟩)
        · rcases eq_or_lt_of_le (show (1 : ℤ) ≤ b by omega) with rfl | hb_gt1
          · rw [show (1 : ℤ) - 2 = -1 by ring] at he; exact False.elim (hf_neg1 he)
          · exact Or.inl (Or.inr ⟨b - 2, ⟨by omega, by omega⟩, rfl⟩)
      · rcases eq_or_lt_of_le hb₁ with hb_eq | hb_lt
        · rcases eq_or_ne t 0 with ht0 | ht0
          · rw [hb_eq] at he; rw [ht0] at hf_t_out
            exact False.elim (hf_t_out (by simpa using he))
          · exact Or.inr ⟨1, ⟨le_rfl, by omega⟩, by congr 1; omega⟩
        · rcases eq_or_lt_of_le (show b + 1 ≤ (l : ℤ) by omega) with hb_eq1 | hb_lt2
          · rw [show b = (l : ℤ) - 1 by omega] at he; exact False.elim (hf_lm1 he)
          · exact Or.inl (Or.inr ⟨b + 2, ⟨by omega, by omega⟩, rfl⟩)
    · rcases adj_intCast_cases hG₀_le hadj with ⟨rfl, he⟩ | ⟨rfl, he⟩ | ⟨rfl, he⟩ | ⟨rfl, he⟩
      · have hm := he_t_out (2 * c - 1).toNat (by omega)
        rw [Int.toNat_of_nonneg (by omega),
          show (l : ℤ) + (2 * c - 1) = (l : ℤ) + 2 * c - 1 by ring] at hm
        exact False.elim (hm he)
      · have hm := he_t_out (2 * c).toNat (by omega)
        rw [Int.toNat_of_nonneg (by omega)] at hm
        exact False.elim (hm he)
      · rcases eq_or_lt_of_le hc₁ with hc_eq | hc_gt
        · exact Or.inl (Or.inr ⟨l, ⟨by omega, le_rfl⟩, by congr 1; omega⟩)
        · exact Or.inr ⟨c - 1, ⟨by omega, by omega⟩, by congr 1; ring⟩
      · rcases eq_or_lt_of_le hc₂ with hc_eq | hc_lt
        · rw [hc_eq] at he; exact False.elim (hf_t_out he)
        · exact Or.inr ⟨c + 1, ⟨by omega, by omega⟩, by congr 1; ring⟩
  by_contra hne
  obtain ⟨v, _, hv⟩ : ∃ v ∈ Finset.univ, v ∉ K :=
    Finset.not_subset.mp (fun hsub ↦ hne (Finset.eq_univ_iff_forall.mpr
      fun x ↦ hsub (Finset.mem_univ x)))
  exact not_connected_of_closed_cut h0_mem hv hK_closed hG₀_conn

private lemma eq_stripGraphWithTails_of_frame_run_at_zero {n l : ℕ} (hn : 5 ≤ n)
    (hl₁ : 1 ≤ l) (hl₂ : l ≤ n - 1) {G₀ : SimpleGraph (ZMod n)}
    (hG₀_le : G₀ ≤ squareCycleGraph n) (hG₀_conn : G₀.Connected)
    (hG₀_conv : IsTriangleConvex n G₀)
    (he_in : ∀ r : ℤ, 0 ≤ r → r < (l : ℤ) → frameEdge n r ∈ G₀.edgeSet)
    (he_neg1 : frameEdge n (-1) ∉ G₀.edgeSet)
    (he_l : frameEdge n l ∉ G₀.edgeSet) :
    ∃ t : ℕ, 2 * t = n - l - 1 ∧ G₀ = stripGraphWithTails n (t : ℤ) ((l : ℤ) - 1) := by
  have hne0 : NeZero n := ⟨by omega⟩
  have he_0 : frameEdge n 0 ∈ G₀.edgeSet := he_in 0 (le_refl 0) (by omega)
  have he_lm1 : frameEdge n ((l : ℤ) - 1) ∈ G₀.edgeSet :=
    he_in ((l : ℤ) - 1) (by omega) (by omega)
  have hf_in : ∀ r : ℤ, 0 ≤ r → r ≤ (l : ℤ) - 2 → windowEdge n r ∈ G₀.edgeSet := fun r hr₀ hr₁ ↦
    hG₀_conv.windowEdge_mem_of_frameEdge_mem hn
      (he_in r hr₀ (by omega)) (he_in (r + 1) (by omega) (by omega))
  have hf_neg1 : windowEdge n (-1) ∉ G₀.edgeSet := fun hf ↦
    he_neg1 (hG₀_conv.frameEdge_mem_of_frameEdge_add_one_mem_of_windowEdge_mem hn
      (by simpa using he_0) hf)
  have hf_lm1 : windowEdge n ((l : ℤ) - 1) ∉ G₀.edgeSet := fun hf ↦ by
    have he := hG₀_conv.frameEdge_add_one_mem_of_frameEdge_mem_of_windowEdge_mem hn he_lm1 hf
    rw [sub_add_cancel] at he; exact he_l he
  classical
  have hex_t : ∃ c : ℕ, 2 * c < n - l ∧ windowEdge n ((l : ℤ) + 2 * (c : ℤ)) ∉ G₀.edgeSet := by
    rcases Nat.even_or_odd (n - l) with ⟨q, hq⟩ | ⟨q, hq⟩
    · by_contra hnot
      push Not at hnot
      have hno := forward_no_frame_of_window_chain hn (t' := q) (by omega)
        hG₀_le hG₀_conn hG₀_conv he_lm1 he_l (fun c hc ↦ hnot c (by omega))
      have h2q := hno (2 * q) le_rfl
      rw [show (l : ℤ) + ((2 * q : ℕ) : ℤ) = (n : ℤ) by omega, frameEdge_natCast] at h2q
      exact h2q he_0
    · refine ⟨q, by omega, ?_⟩
      rwa [show (l : ℤ) + 2 * (q : ℤ) = -1 + (n : ℤ) by omega, windowEdge_add_natCast]
  have hex_t' : ∃ c : ℕ, windowEdge n ((l : ℤ) + 2 * (c : ℤ)) ∉ G₀.edgeSet :=
    let ⟨c, _, hc⟩ := hex_t; ⟨c, hc⟩
  let t : ℕ := Nat.find hex_t'
  have hf_t_out : windowEdge n ((l : ℤ) + 2 * (t : ℤ)) ∉ G₀.edgeSet := Nat.find_spec hex_t'
  have hf_t_in : ∀ c : ℕ, c < t → windowEdge n ((l : ℤ) + 2 * (c : ℤ)) ∈ G₀.edgeSet :=
    fun c hc ↦ of_not_not (Nat.find_min hex_t' hc)
  have ht_lt : 2 * t < n - l := by
    obtain ⟨c, hc_lt, hc_out⟩ := hex_t
    have hle : t ≤ c := Nat.find_min' hex_t' hc_out
    omega
  have he_t_out : ∀ m : ℕ, m ≤ 2 * t → frameEdge n ((l : ℤ) + (m : ℤ)) ∉ G₀.edgeSet :=
    forward_no_frame_of_window_chain hn (by omega) hG₀_le hG₀_conn hG₀_conv
      he_lm1 he_l hf_t_in
  have hex_s : ∃ a : ℕ, 2 * a < n - l ∧ windowEdge n (-2 * ((a + 1 : ℕ) : ℤ)) ∉ G₀.edgeSet := by
    rcases Nat.even_or_odd (n - l) with ⟨q, hq⟩ | ⟨q, hq⟩
    · by_contra hnot
      push Not at hnot
      have hno := backward_no_frame_of_window_chain hn (s' := q) (by omega)
        hG₀_le hG₀_conn hG₀_conv he_0 he_neg1 (fun a ha ↦ hnot a (by omega))
      have h2q := hno (2 * q) le_rfl
      have hcongr : frameEdge n (-1 - ((2 * q : ℕ) : ℤ)) = frameEdge n ((l : ℤ) - 1) := by
        rw [← show -1 - ((2 * q : ℕ) : ℤ) + (n : ℤ) = (l : ℤ) - 1 by omega, frameEdge_add_natCast]
      rw [hcongr] at h2q; exact h2q he_lm1
    · refine ⟨q, by omega, ?_⟩
      have hcongr : windowEdge n (-2 * ((q + 1 : ℕ) : ℤ)) = windowEdge n ((l : ℤ) - 1) := by
        rw [← show -2 * ((q + 1 : ℕ) : ℤ) + (n : ℤ) = (l : ℤ) - 1 by omega,
          windowEdge_add_natCast]
      rwa [hcongr]
  have hex_s' : ∃ a : ℕ, windowEdge n (-2 * ((a + 1 : ℕ) : ℤ)) ∉ G₀.edgeSet :=
    let ⟨a, _, ha⟩ := hex_s; ⟨a, ha⟩
  let s : ℕ := Nat.find hex_s'
  have hf_s_out : windowEdge n (-2 * ((s + 1 : ℕ) : ℤ)) ∉ G₀.edgeSet := Nat.find_spec hex_s'
  have hf_s_in : ∀ a : ℕ, a < s → windowEdge n (-2 * ((a + 1 : ℕ) : ℤ)) ∈ G₀.edgeSet :=
    fun a ha ↦ of_not_not (Nat.find_min hex_s' ha)
  have hs_lt : 2 * s < n - l := by
    obtain ⟨a, ha_lt, ha_out⟩ := hex_s
    have hle : s ≤ a := Nat.find_min' hex_s' ha_out
    omega
  have he_s_out : ∀ m : ℕ, m ≤ 2 * s → frameEdge n (-1 - (m : ℤ)) ∉ G₀.edgeSet :=
    backward_no_frame_of_window_chain hn (by omega) hG₀_le hG₀_conn hG₀_conv
      he_0 he_neg1 hf_s_in
  have hK_univ := run_cut_eq_univ hl₁ hG₀_le hG₀_conn he_neg1 he_l hf_neg1 hf_lm1
    hf_s_out he_s_out hf_t_out he_t_out
  have hcard_K : n ≤ s + (l + 1) + t := by
    let K_left := (Finset.Icc (1 : ℤ) s).image (fun a : ℤ ↦ ((-2 * a : ℤ) : ZMod n))
    let K_mid := (Finset.Icc (0 : ℤ) l).image (fun b : ℤ ↦ (b : ZMod n))
    let K_right := (Finset.Icc (1 : ℤ) t).image (fun c : ℤ ↦ (((l : ℤ) + 2 * c : ℤ) : ZMod n))
    have huniv : (K_left ∪ K_mid ∪ K_right).card = n := by
      rw [hK_univ, Finset.card_univ, ZMod.card]
    have h1 := Finset.card_union_le (K_left ∪ K_mid) K_right
    have h2 := Finset.card_union_le K_left K_mid
    have hc1 : K_left.card ≤ s := Finset.card_image_le.trans (by rw [Int.card_Icc]; omega)
    have hc2 : K_mid.card ≤ l + 1 := Finset.card_image_le.trans (by rw [Int.card_Icc]; omega)
    have hc3 : K_right.card ≤ t := Finset.card_image_le.trans (by rw [Int.card_Icc]; omega)
    omega
  have h2t_eq : 2 * t = n - l - 1 := by omega
  have hst_eq : s = t := by omega
  refine ⟨t, h2t_eq, edgeSet_inj.mp ?_⟩
  rw [edgeSet_stripGraphWithTails]
  have htop : ((l : ℤ) - 1) + 2 * (t : ℤ) + 1 = (n : ℤ) - 1 := by omega
  have hbot : ((l : ℤ) - 1) + 1 = (l : ℤ) := sub_add_cancel _ _
  ext e
  constructor
  · intro heG
    refine ⟨edgeSet_mono hG₀_le heG, ?_⟩
    simp only [Finset.mem_coe, escapeRoute_def, htop, hbot, Finset.mem_union, Finset.mem_insert,
      Finset.mem_singleton, Finset.mem_image, Finset.mem_Icc]
    rintro ((rfl | rfl) | ⟨r, ⟨hr₀, hr₁⟩, rfl⟩)
    · exact hf_lm1 heG
    · rw [show (n : ℤ) - 1 = -1 + (n : ℤ) by ring, windowEdge_add_natCast] at heG
      exact hf_neg1 heG
    · have hm := he_t_out (r - l).toNat (by omega)
      rw [Int.toNat_of_nonneg (by omega), show (l : ℤ) + (r - (l : ℤ)) = r by ring] at hm
      exact hm heG
  · rintro ⟨he_sq, hnot_esc⟩
    simp only [Finset.mem_coe, escapeRoute_def, htop, hbot, Finset.mem_union, Finset.mem_insert,
      Finset.mem_singleton, Finset.mem_image, Finset.mem_Icc] at hnot_esc
    rw [edgeSet_squareCycleGraph_eq_union hn] at he_sq
    rcases he_sq with hf | hw
    · rw [Finset.mem_coe, frameFinset_def, Finset.mem_image] at hf
      obtain ⟨r, hr_mem, rfl⟩ := hf
      rw [Finset.mem_Icc] at hr_mem
      rcases eq_or_lt_of_le hr_mem.2 with rfl | hr_lt
      · rw [frameEdge_natCast]; exact he_0
      · rcases lt_or_ge r (l : ℤ) with hrl | hrl
        · exact he_in r (by omega) hrl
        · exact False.elim (hnot_esc (Or.inr ⟨r, ⟨hrl, by omega⟩, rfl⟩))
    · rw [Finset.mem_coe, windowFinset_def, Finset.mem_image] at hw
      obtain ⟨r, hr_mem, rfl⟩ := hw
      rw [Finset.mem_Icc] at hr_mem
      rcases lt_trichotomy r ((l : ℤ) - 1) with hr_lt | rfl | hr_gt
      · exact hf_in r hr_mem.1 (by omega)
      · exact False.elim (hnot_esc (Or.inl (Or.inl rfl)))
      · rcases eq_or_lt_of_le hr_mem.2 with rfl | hr_lt2
        · exact False.elim (hnot_esc (Or.inl (Or.inr rfl)))
        · let d : ℕ := (r - (l : ℤ)).toNat
          have hd_eq : (d : ℤ) = r - (l : ℤ) := Int.toNat_of_nonneg (by omega)
          rcases Nat.even_or_odd d with ⟨c, hc⟩ | ⟨c, hc⟩
          · have h := hf_t_in c (by omega)
            rwa [show (l : ℤ) + 2 * (c : ℤ) = r by omega] at h
          · let a : ℕ := t - 1 - c
            have h := hf_s_in a (by omega)
            have hcongr : windowEdge n (-2 * ((a + 1 : ℕ) : ℤ)) = windowEdge n r := by
              rw [← show -2 * ((a + 1 : ℕ) : ℤ) + (n : ℤ) = r by omega, windowEdge_add_natCast]
            rwa [hcongr] at h

/-! ### Classification when $E(G)$ contains a frame edge -/

/-- For $n \ge 5$, if $G$ is a nontrivial connected spanning convex subgraph of $C_n^2$ whose edge
set contains at least one frame edge, then $G = S_{n, k, j}$ for some integers $j, k$ with
$0 \le j \le n - 1$ and $0 \le k \le \lfloor (n - 2) / 2 \rfloor$. -/
theorem eq_stripGraphWithTails_of_not_disjoint_frameFinset {n : ℕ} (hn : 5 ≤ n)
    {G : SimpleGraph (ZMod n)} (hG : IsNontrivialConnectedConvexSubgraph n G)
    (hframe : ¬Disjoint (frameFinset n : Set (Sym2 (ZMod n))) G.edgeSet) :
    ∃ j k : ℤ, 0 ≤ j ∧ j ≤ (n : ℤ) - 1 ∧ 0 ≤ k ∧ k ≤ ⌊((n : ℚ) - 2) / 2⌋ ∧
      G = stripGraphWithTails n k j := by
  have hnotall : ¬(frameFinset n : Set (Sym2 (ZMod n))) ⊆ G.edgeSet := fun hsub ↦
    hG.not_isTrivialConvexSubgraph ((isTrivialConvexSubgraph_def n G).mpr
      (Or.inl (eq_squareCycleGraph_of_frameFinset_subset hn hG.le hG.isTriangleConvex hsub)))
  obtain ⟨i₀, l, hl₁, hl₂, he_in, he_neg1, he_l⟩ := exists_frame_run hn hframe hnotall
  let G₀ : SimpleGraph (ZMod n) := G.comap (squareCycleTranslateIso n i₀)
  have hG₀ : IsNontrivialConnectedConvexSubgraph n G₀ :=
    (isNontrivialConnectedConvexSubgraph_comap_squareCycleTranslateIso n G i₀).mpr hG
  have hmem_frame : ∀ r : ℤ, frameEdge n r ∈ G₀.edgeSet ↔ frameEdge n (i₀ + r) ∈ G.edgeSet := by
    intro r
    rw [mem_edgeSet_comap_iff, map_frameEdge_squareCycleTranslateIso, add_comm]
  obtain ⟨t, h2t_eq, hG₀_eq⟩ := eq_stripGraphWithTails_of_frame_run_at_zero hn hl₁ hl₂
    hG₀.le hG₀.connected hG₀.isTriangleConvex
    (fun r hr₀ hrl ↦ (hmem_frame r).mpr (he_in r hr₀ hrl))
    (by rw [hmem_frame, show i₀ + -1 = i₀ - 1 by ring]; exact he_neg1)
    (by rw [hmem_frame]; exact he_l)
  have hG_eq : G = stripGraphWithTails n (t : ℤ) (((l : ℤ) - 1) + i₀) := by
    have hc := comap_squareCycleTranslateIso_cancel n G i₀
    rw [show G.comap (squareCycleTranslateIso n i₀) = G₀ from rfl, hG₀_eq,
      comap_squareCycleTranslateIso_stripGraphWithTails, sub_neg_eq_add] at hc
    exact hc.symm
  have hn₀ : (0 : ℤ) < n := by omega
  let j : ℤ := (((l : ℤ) - 1) + i₀) % (n : ℤ)
  have hj₀ : 0 ≤ j := Int.emod_nonneg _ hn₀.ne'
  have hj₁ : j ≤ (n : ℤ) - 1 := by
    have := Int.emod_lt_of_pos (((l : ℤ) - 1) + i₀) hn₀; omega
  have hk₁ : (t : ℤ) ≤ ⌊((n : ℚ) - 2) / 2⌋ := by
    rw [floor_sub_two_div_two_eq (by omega)]
    omega
  refine ⟨j, t, hj₀, hj₁, Nat.cast_nonneg t, hk₁, ?_⟩
  rw [hG_eq]
  exact stripGraphWithTails_congr (t : ℤ) (by simp [j])

/-! ### Full classification of connected spanning convex subgraphs -/

/-- For $n \ge 5$, every nontrivial connected spanning convex subgraph $G$ of $C_n^2$ equals a
strip graph with tails $S_{n, k, j}$ for some integers $j, k$ with $0 \le j \le n - 1$ and
$0 \le k \le \lceil (n - 2) / 2 \rceil$. -/
theorem exists_eq_stripGraphWithTails_of_isNontrivialConnectedConvexSubgraph {n : ℕ}
    (hn : 5 ≤ n) {G : SimpleGraph (ZMod n)}
    (hG : IsNontrivialConnectedConvexSubgraph n G) :
    ∃ j k : ℤ, 0 ≤ j ∧ j ≤ (n : ℤ) - 1 ∧ 0 ≤ k ∧ k ≤ ⌈((n : ℚ) - 2) / 2⌉ ∧
      G = stripGraphWithTails n k j := by
  classical
  by_cases hdisj : Disjoint (frameFinset n : Set (Sym2 (ZMod n))) G.edgeSet
  · obtain ⟨_, j, hj₀, hj₁, hG_eq⟩ :=
      eq_stripGraphWithTails_of_disjoint_frameFinset hn hG hdisj
    refine ⟨j, (((n - 1) / 2 : ℕ) : ℤ), hj₀, hj₁, Nat.cast_nonneg _, ?_, hG_eq⟩
    rw [ceil_sub_two_div_two_eq (by omega)]
  · obtain ⟨j, k, hj₀, hj₁, hk₀, hk₁, hG_eq⟩ :=
      eq_stripGraphWithTails_of_not_disjoint_frameFinset hn hG hdisj
    exact ⟨j, k, hj₀, hj₁, hk₀, hk₁.trans (Int.floor_le_ceil _), hG_eq⟩

/-- For $n \ge 5$, a graph $G$ on `ZMod n` is a nontrivial connected spanning convex subgraph of
$C_n^2$ if and only if $G = S_{n, k, j}$ for some integers $j, k$ with $0 \le j \le n - 1$ and
$0 \le k \le \lceil (n - 2) / 2 \rceil$. -/
theorem isNontrivialConnectedConvexSubgraph_iff {n : ℕ} (hn : 5 ≤ n)
    {G : SimpleGraph (ZMod n)} :
    IsNontrivialConnectedConvexSubgraph n G ↔
      ∃ j k : ℤ, 0 ≤ j ∧ j ≤ (n : ℤ) - 1 ∧ 0 ≤ k ∧ k ≤ ⌈((n : ℚ) - 2) / 2⌉ ∧
        G = stripGraphWithTails n k j :=
  ⟨exists_eq_stripGraphWithTails_of_isNontrivialConnectedConvexSubgraph hn,
    fun ⟨j, k, _, _, hk₀, hk₁, hG_eq⟩ ↦
      hG_eq ▸ isNontrivialConnectedConvexSubgraph_stripGraphWithTails (k := k) hn hk₀ hk₁ j⟩

/-- Three-family classification of connected spanning triangle-convex subgraphs of $C_n^2$ for
$n \ge 5$: any such subgraph is either $C_n^2$, the window circulant graph (with $n$ odd), or a
strip graph with tails $S_{n, k, j}$. -/
theorem connected_and_isTriangleConvex_iff {n : ℕ} (hn : 5 ≤ n) {G : SimpleGraph (ZMod n)} :
    G ≤ squareCycleGraph n ∧ G.Connected ∧ IsTriangleConvex n G ↔
      G = squareCycleGraph n ∨ (Odd n ∧ G = windowCycleGraph n) ∨
        ∃ j k : ℤ, 0 ≤ j ∧ j ≤ (n : ℤ) - 1 ∧ 0 ≤ k ∧ k ≤ ⌈((n : ℚ) - 2) / 2⌉ ∧
          G = stripGraphWithTails n k j := by
  refine ⟨fun ⟨hle, hconn, hconv⟩ ↦ ?_, fun h ↦ ?_⟩
  · classical
    by_cases htriv : IsTrivialConvexSubgraph n G
    · rcases (isTrivialConvexSubgraph_def n G).mp htriv with hsq | hwin
      · exact Or.inl hsq
      · exact Or.inr (Or.inl hwin)
    · refine Or.inr (Or.inr
        (exists_eq_stripGraphWithTails_of_isNontrivialConnectedConvexSubgraph hn ?_))
      exact (isNontrivialConnectedConvexSubgraph_def n G).mpr ⟨hle, hconn, hconv, htriv⟩
  · rcases h with rfl | ⟨hodd, rfl⟩ | ⟨j, k, _, _, hk₀, hk₁, rfl⟩
    · exact ⟨le_rfl, connected_squareCycleGraph hn, isTriangleConvex_squareCycleGraph n⟩
    · exact ⟨windowCycleGraph_le_squareCycleGraph n,
        (connected_windowCycleGraph_iff_odd hn).mpr hodd, isTriangleConvex_windowCycleGraph hn⟩
    · exact ⟨stripGraphWithTails_le n k j, connected_stripGraphWithTails hn hk₀ hk₁ j,
        isTriangleConvex_stripGraphWithTails hn hk₀ hk₁ j⟩

/-! ### Parameter rigidity and inclusion rigidity of $S_{n, k, j}$ -/

private lemma windowEdge_mem_escapeRoute_iff {n : ℕ} (hn : 5 ≤ n) (k j i : ℤ) :
    windowEdge n i ∈ escapeRoute n k j ↔
      (i : ZMod n) = (j : ZMod n) ∨ (i : ZMod n) = ((j + 2 * k + 1 : ℤ) : ZMod n) := by
  simp only [escapeRoute_def, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
    Finset.mem_image]
  have hnotframe : ¬∃ m ∈ Finset.Icc (j + 1) (j + 2 * k + 1), frameEdge n m = windowEdge n i :=
    fun ⟨m, _, hm⟩ ↦ frameEdge_ne_windowEdge hn m i hm
  rw [or_iff_left hnotframe, windowEdge_eq_windowEdge_iff hn, windowEdge_eq_windowEdge_iff hn]

private lemma frameEdge_mem_escapeRoute_iff {n : ℕ} (hn : 5 ≤ n) (k j i : ℤ) :
    frameEdge n i ∈ escapeRoute n k j ↔
      ∃ m ∈ Finset.Icc (j + 1) (j + 2 * k + 1), (i : ZMod n) = (m : ZMod n) := by
  simp only [escapeRoute_def, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
    Finset.mem_image]
  have hnotwin : ¬(frameEdge n i = windowEdge n j ∨
      frameEdge n i = windowEdge n (j + 2 * k + 1)) := by
    rintro (h | h)
    · exact frameEdge_ne_windowEdge hn i j h
    · exact frameEdge_ne_windowEdge hn i (j + 2 * k + 1) h
  rw [or_iff_right hnotwin]
  refine exists_congr fun m ↦ and_congr_right fun _ ↦ ?_
  rw [eq_comm, frameEdge_eq_frameEdge_iff hn]

/-- For $n \ge 5$ and canonical parameters $0 \le j, j' \le n - 1$ and
$0 \le k, k' \le \lceil (n - 2) / 2 \rceil$, one strip graph with tails $S_{n, k, j}$ is a
subgraph of $S_{n, k', j'}$ if and only if $(j, k) = (j', k')$. -/
theorem stripGraphWithTails_le_iff {n : ℕ} (hn : 5 ≤ n) {j k j' k' : ℤ}
    (hj₀ : 0 ≤ j) (hj₁ : j ≤ (n : ℤ) - 1)
    (hk₀ : 0 ≤ k) (hk₁ : k ≤ ⌈((n : ℚ) - 2) / 2⌉)
    (hj'₀ : 0 ≤ j') (hj'₁ : j' ≤ (n : ℤ) - 1)
    (hk'₀ : 0 ≤ k') (hk'₁ : k' ≤ ⌈((n : ℚ) - 2) / 2⌉) :
    stripGraphWithTails n k j ≤ stripGraphWithTails n k' j' ↔ j = j' ∧ k = k' := by
  refine ⟨fun hle ↦ ?_, fun ⟨hj, hk⟩ ↦ by rw [hj, hk]⟩
  rw [ceil_sub_two_div_two_eq (by omega)] at hk₁ hk'₁
  have hk_le : 2 * k + 1 ≤ (n : ℤ) := by omega
  have hk'_le : 2 * k' + 1 ≤ (n : ℤ) := by omega
  have hesc : escapeRoute n k' j' ⊆ escapeRoute n k j := by
    intro e he'
    have he_sq : e ∈ (squareCycleGraph n).edgeSet := escapeRoute_subset_edgeSet hn k' j' he'
    have hnot' : e ∉ (stripGraphWithTails n k' j').edgeSet := by
      rw [edgeSet_stripGraphWithTails, Set.mem_sdiff, Finset.mem_coe]
      exact fun h ↦ h.2 he'
    have hnot : e ∉ (stripGraphWithTails n k j).edgeSet := fun h ↦ hnot' (edgeSet_mono hle h)
    rw [edgeSet_stripGraphWithTails, Set.mem_sdiff, Finset.mem_coe] at hnot
    exact Classical.byContradiction fun hne ↦ hnot ⟨he_sq, hne⟩
  have hw1 : windowEdge n j' ∈ escapeRoute n k j := hesc (by simp [escapeRoute_def])
  have hw2 : windowEdge n (j' + 2 * k' + 1) ∈ escapeRoute n k j :=
    hesc (by simp [escapeRoute_def])
  rw [windowEdge_mem_escapeRoute_iff hn] at hw1 hw2
  have hj_mem : j ∈ Finset.Icc (0 : ℤ) (0 + (n : ℤ) - 1) :=
    Finset.mem_Icc.mpr ⟨hj₀, by omega⟩
  have hj'_mem : j' ∈ Finset.Icc (0 : ℤ) (0 + (n : ℤ) - 1) :=
    Finset.mem_Icc.mpr ⟨hj'₀, by omega⟩
  rcases eq_or_lt_of_le hk_le with hk_eq | hk_lt
  · have htop_eq : ((j + 2 * k + 1 : ℤ) : ZMod n) = (j : ZMod n) := by
      rw [show j + 2 * k + 1 = j + (n : ℤ) by omega]; push_cast; simp
    rw [htop_eq, or_self] at hw1 hw2
    have hjj' : j = j' := ((intCast_zmod_eq_iff_of_Icc hj'_mem hj_mem).mp hw1).symm
    subst hjj'
    have hdiv : ((2 * k' + 1 : ℤ) : ZMod n) = 0 := by
      push_cast at hw2 ⊢; linear_combination hw2
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hdiv
    obtain ⟨q, hq⟩ := hdiv
    have hq1 : q = 1 := by
      rcases lt_trichotomy q 1 with hqlt | rfl | hqgt
      · nlinarith
      · rfl
      · nlinarith
    subst hq1
    exact ⟨rfl, by omega⟩
  · have hk'_lt : 2 * k' + 1 < (n : ℤ) := by
      rcases eq_or_lt_of_le hk'_le with hk'_eq | hlt
      · exfalso
        have hfj : frameEdge n (j + n) ∈ escapeRoute n k' j' := by
          rw [frameEdge_mem_escapeRoute_iff hn]
          have hn₀ : (0 : ℤ) < n := by omega
          refine ⟨(j - (j' + 1)) % (n : ℤ) + (j' + 1), Finset.mem_Icc.mpr ⟨?_, ?_⟩, ?_⟩
          · have := Int.emod_nonneg (j - (j' + 1)) hn₀.ne'; omega
          · have := Int.emod_lt_of_pos (j - (j' + 1)) hn₀; omega
          · calc
              ((j + (n : ℤ) : ℤ) : ZMod n) = (j : ZMod n) := by push_cast; simp
              _ = ((j - (j' + 1) : ℤ) : ZMod n) + ((j' + 1 : ℤ) : ZMod n) := by push_cast; ring
              _ = (((j - (j' + 1)) % (n : ℤ) : ℤ) : ZMod n) + ((j' + 1 : ℤ) : ZMod n) := by
                simp
              _ = (((j - (j' + 1)) % (n : ℤ) + (j' + 1) : ℤ) : ZMod n) := by push_cast; rfl
        obtain ⟨m, hm, hmj⟩ := (frameEdge_mem_escapeRoute_iff hn k j (j + n)).mp (hesc hfj)
        rw [Finset.mem_Icc] at hm
        have hm_eq := (intCast_zmod_eq_iff_of_Icc (a := j + 1)
          (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
          (Finset.mem_Icc.mpr ⟨hm.1, by omega⟩)).mp hmj
        omega
      · exact hlt
    have hdistinct' : (j' : ZMod n) ≠ ((j' + 2 * k' + 1 : ℤ) : ZMod n) := by
      intro heq
      have heq := (intCast_zmod_eq_iff_of_Icc (a := j')
        (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)
        (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)).mp heq
      omega
    rcases hw1 with hw1 | hw1 <;> rcases hw2 with hw2 | hw2
    · exact False.elim (hdistinct' (hw1.trans hw2.symm))
    · have hjj' : j = j' := ((intCast_zmod_eq_iff_of_Icc hj'_mem hj_mem).mp hw1).symm
      subst hjj'
      have hkk' := (intCast_zmod_eq_iff_of_Icc (a := j + 1)
        (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
        (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)).mp hw2
      exact ⟨rfl, by omega⟩
    · exfalso
      have hfe' : frameEdge n (j' + 1) ∈ escapeRoute n k' j' := by
        rw [frameEdge_mem_escapeRoute_iff hn]
        exact ⟨j' + 1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, rfl⟩
      have hfe_congr : frameEdge n (j' + 1) = frameEdge n (j + 2 * k + 2) := by
        apply frameEdge_congr
        push_cast at hw1 ⊢; linear_combination hw1
      have hfe : frameEdge n (j + 2 * k + 2) ∈ escapeRoute n k j := hfe_congr ▸ hesc hfe'
      obtain ⟨m, hm, hmj⟩ := (frameEdge_mem_escapeRoute_iff hn k j (j + 2 * k + 2)).mp hfe
      rw [Finset.mem_Icc] at hm
      have hm_eq := (intCast_zmod_eq_iff_of_Icc (a := j + 1)
        (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
        (Finset.mem_Icc.mpr ⟨hm.1, by omega⟩)).mp hmj
      omega
    · exact False.elim (hdistinct' (hw1.trans hw2.symm))

/-- For $n \ge 5$ and canonical parameters $0 \le j, j' \le n - 1$ and
$0 \le k, k' \le \lceil (n - 2) / 2 \rceil$, two strip graphs with tails $S_{n, k, j}$ and
$S_{n, k', j'}$ are equal if and only if $(j, k) = (j', k')$. -/
theorem stripGraphWithTails_eq_iff {n : ℕ} (hn : 5 ≤ n) {j k j' k' : ℤ}
    (hj₀ : 0 ≤ j) (hj₁ : j ≤ (n : ℤ) - 1)
    (hk₀ : 0 ≤ k) (hk₁ : k ≤ ⌈((n : ℚ) - 2) / 2⌉)
    (hj'₀ : 0 ≤ j') (hj'₁ : j' ≤ (n : ℤ) - 1)
    (hk'₀ : 0 ≤ k') (hk'₁ : k' ≤ ⌈((n : ℚ) - 2) / 2⌉) :
    stripGraphWithTails n k j = stripGraphWithTails n k' j' ↔ j = j' ∧ k = k' :=
  ⟨fun h ↦ (stripGraphWithTails_le_iff hn hj₀ hj₁ hk₀ hk₁ hj'₀ hj'₁ hk'₀ hk'₁).mp h.le,
    fun ⟨hj, hk⟩ ↦ by rw [hj, hk]⟩

/-- For $n \ge 5$, a connected spanning graph $G$ on `ZMod n` can be contained in at most one
strip graph with tails $S_{n, k, j}$ with canonical parameters $0 \le j \le n - 1$ and
$0 \le k \le \lceil (n - 2) / 2 \rceil$. -/
theorem eq_of_connected_of_le_stripGraphWithTails {n : ℕ} (hn : 5 ≤ n)
    {G : SimpleGraph (ZMod n)} (hG_conn : G.Connected) {j k j' k' : ℤ}
    (hj₀ : 0 ≤ j) (hj₁ : j ≤ (n : ℤ) - 1)
    (hk₀ : 0 ≤ k) (hk₁ : k ≤ ⌈((n : ℚ) - 2) / 2⌉)
    (hj'₀ : 0 ≤ j') (hj'₁ : j' ≤ (n : ℤ) - 1)
    (hk'₀ : 0 ≤ k') (hk'₁ : k' ≤ ⌈((n : ℚ) - 2) / 2⌉)
    (hle : G ≤ stripGraphWithTails n k j) (hle' : G ≤ stripGraphWithTails n k' j') :
    j = j' ∧ k = k' := by
  let H : SimpleGraph (ZMod n) := stripGraphWithTails n k j ⊓ stripGraphWithTails n k' j'
  have hH : IsNontrivialConnectedConvexSubgraph n H :=
    (isNontrivialConnectedConvexSubgraph_def n H).mpr
      ⟨inf_le_left.trans (stripGraphWithTails_le n k j),
        hG_conn.mono (le_inf hle hle'),
        (isTriangleConvex_stripGraphWithTails hn hk₀ hk₁ j).inf
          (isTriangleConvex_stripGraphWithTails hn hk'₀ hk'₁ j'),
        not_isTrivialConvexSubgraph_of_le_stripGraphWithTails hn inf_le_left⟩
  obtain ⟨j'', k'', hj''₀, hj''₁, hk''₀, hk''₁, hH_eq⟩ :=
    exists_eq_stripGraphWithTails_of_isNontrivialConnectedConvexSubgraph hn hH
  have hle₁ : stripGraphWithTails n k'' j'' ≤ stripGraphWithTails n k j :=
    hH_eq ▸ inf_le_left
  have hle₂ : stripGraphWithTails n k'' j'' ≤ stripGraphWithTails n k' j' :=
    hH_eq ▸ inf_le_right
  obtain ⟨rfl, rfl⟩ :=
    (stripGraphWithTails_le_iff hn hj''₀ hj''₁ hk''₀ hk''₁ hj₀ hj₁ hk₀ hk₁).mp hle₁
  exact (stripGraphWithTails_le_iff hn hj''₀ hj''₁ hk''₀ hk''₁ hj'₀ hj'₁ hk'₀ hk'₁).mp hle₂

end Papers.arxiv_2302_09283

end
