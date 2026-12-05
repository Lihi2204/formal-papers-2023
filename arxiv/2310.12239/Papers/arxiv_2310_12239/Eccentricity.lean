module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tsvi Kopelowitz, Ariel Korin, Liam Roditty,
   "On the Space Usage of Approximate Distance Oracles with Sub-2 Stretch", arXiv:2310.12239,
   https://arxiv.org/abs/2310.12239. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_12239.Defs
import CslibFrontier.Foundations.Combinatorics.SimpleGraph.Metric
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Truncated BFS, Partial Eccentricity, and Degree-Radius Lemmas

This module formalizes Section 3 (`Useful Lemmas`) and Lemma 4.4 (`lem:5`) of Tsvi Kopelowitz,
Ariel Korin, and Liam Roditty, *On the Space Usage of Approximate Distance Oracles with Sub-2
Stretch* (`arXiv:2310.12239`).

## Main results

- `Papers.arxiv_2310_12239.puncturedBall_trichotomy_bfsPrefix`: **Observation 3.1** (`obs:1`,
  `main.tex:409-416`).
- `Papers.arxiv_2310_12239.cor_puncturedBall_bfsPrefix`: **Corollary 3.2** (`cor:1`,
  `main.tex:418-425`).
- `Papers.arxiv_2310_12239.puncturedBall_partialEcc_subset_bfsPrefix`,
  `Papers.arxiv_2310_12239.not_puncturedBall_partialEcc_succ_subset_bfsPrefix`:
  **Property 3.3** (`prop:1`, `main.tex:429-444`).
- `Papers.arxiv_2310_12239.partialEccENat_le_induce`,
  `Papers.arxiv_2310_12239.partialEcc_le_induce`: **Lemma 3.4** (`lem:1`, `main.tex:449-465`).
- `Papers.arxiv_2310_12239.partialEcc_add_partialRad_le_partialEcc_mul_succ`: **Lemma 3.5**
  (`lem:2`, `main.tex:474-522`), the logarithmic-like behavior of partial eccentricity.
- `Papers.arxiv_2310_12239.floor_logb_le_partialRadReal`,
  `Papers.arxiv_2310_12239.natFloor_logb_le_partialRadReal`: **Lemma 4.4** (`lem:5`,
  `main.tex:608-618`), connecting `maxDegree` and `rad_G(s)`.
-/

public section

namespace Papers.arxiv_2310_12239

open SimpleGraph Finset

section ParentTree

variable {V : Type*} {G : SimpleGraph V}

/-- Parent pointer in a shortest-path (BFS) tree rooted at `v`: for `x ≠ v` in a connected graph,
`bfsParent hconn v x` is an adjacent vertex at distance `d(v, x) - 1` from `v`. -/
private noncomputable def bfsParent (hconn : G.Connected) (v x : V) : V := by
  classical
  exact if hx : x = v then v else
    (SimpleGraph.exists_adj_edist_eq_of_edist_eq_add_one (G := G) (u := v) (w := x)
      (k := G.dist v x - 1) (by
        have hr : G.Reachable v x := hconn v x
        have hpos : 0 < G.dist v x := hr.pos_dist_of_ne (Ne.symm hx)
        rw [← hr.coe_dist_eq_edist]
        exact_mod_cast (Nat.sub_add_cancel hpos).symm)).choose

private theorem bfsParent_adj (hconn : G.Connected) {v x : V} (hx : x ≠ v) :
    G.Adj (bfsParent hconn v x) x := by
  classical
  unfold bfsParent
  rw [dite_eq_right hx]
  exact (SimpleGraph.exists_adj_edist_eq_of_edist_eq_add_one (G := G) (u := v) (w := x)
    (k := G.dist v x - 1) (by
      have hr : G.Reachable v x := hconn v x
      have hpos : 0 < G.dist v x := hr.pos_dist_of_ne (Ne.symm hx)
      rw [← hr.coe_dist_eq_edist]
      exact_mod_cast (Nat.sub_add_cancel hpos).symm)).choose_spec.1

private theorem dist_bfsParent (hconn : G.Connected) {v x : V} (hx : x ≠ v) :
    G.dist v (bfsParent hconn v x) = G.dist v x - 1 := by
  classical
  have hed : G.edist v (bfsParent hconn v x) = ((G.dist v x - 1 : ℕ) : ℕ∞) := by
    unfold bfsParent
    rw [dite_eq_right hx]
    exact (SimpleGraph.exists_adj_edist_eq_of_edist_eq_add_one (G := G) (u := v) (w := x)
      (k := G.dist v x - 1) (by
        have hr : G.Reachable v x := hconn v x
        have hpos : 0 < G.dist v x := hr.pos_dist_of_ne (Ne.symm hx)
        rw [← hr.coe_dist_eq_edist]
        exact_mod_cast (Nat.sub_add_cancel hpos).symm)).choose_spec.2
  rw [← (hconn v (bfsParent hconn v x)).coe_dist_eq_edist] at hed
  exact_mod_cast hed

private theorem dist_iterate_bfsParent (hconn : G.Connected) {v : V} :
    ∀ (t : ℕ) (x : V), t ≤ G.dist v x →
      G.dist v ((bfsParent hconn v)^[t] x) = G.dist v x - t
  | 0, x, _ => by simp
  | t + 1, x, ht => by
    have hpos : 0 < G.dist v x := by omega
    have hne : x ≠ v := by
      rintro rfl
      simp at hpos
    rw [Function.iterate_succ_apply]
    have hpx : G.dist v (bfsParent hconn v x) = G.dist v x - 1 := dist_bfsParent hconn hne
    have ht' : t ≤ G.dist v (bfsParent hconn v x) := by omega
    rw [dist_iterate_bfsParent hconn t (bfsParent hconn v x) ht', hpx]
    omega

/-- The ancestor of `x` at layer `r` in the BFS tree rooted at `v` (meaningful for
`r ≤ G.dist v x`). -/
private noncomputable def bfsAncestor (hconn : G.Connected) (v : V) (r : ℕ) (x : V) : V :=
  (bfsParent hconn v)^[G.dist v x - r] x

private theorem dist_bfsAncestor (hconn : G.Connected) {v : V} {r : ℕ} {x : V}
    (hx : r ≤ G.dist v x) : G.dist v (bfsAncestor hconn v r x) = r := by
  unfold bfsAncestor
  rw [dist_iterate_bfsParent hconn (G.dist v x - r) x (Nat.sub_le _ _)]
  omega

private theorem bfsAncestor_self (hconn : G.Connected) {v : V} {r : ℕ} {u : V}
    (hu : G.dist v u = r) : bfsAncestor hconn v r u = u := by
  simp [bfsAncestor, hu]

private theorem bfsAncestor_bfsParent (hconn : G.Connected) {v : V} {r : ℕ} {x : V}
    (hx : r < G.dist v x) :
    bfsAncestor hconn v r (bfsParent hconn v x) = bfsAncestor hconn v r x := by
  have hne : x ≠ v := by
    rintro rfl
    simp at hx
  have hpx : G.dist v (bfsParent hconn v x) = G.dist v x - 1 := dist_bfsParent hconn hne
  unfold bfsAncestor
  rw [hpx]
  have heq : (G.dist v x - 1 - r).succ = G.dist v x - r := by omega
  rw [← Function.iterate_succ_apply (bfsParent hconn v) (G.dist v x - 1 - r) x, heq]

/-- Attaining every integer distance up to `ecc_G(v)` in a finite connected graph. -/
private theorem exists_edist_eq_of_le_eccent [Finite V] (hconn : G.Connected)
    (v : V) {r : ℕ} (hr : (r : ℕ∞) ≤ G.eccent v) : ∃ w : V, G.edist v w = (r : ℕ∞) := by
  obtain ⟨z, hz⟩ := G.exists_edist_eq_eccent_of_finite v
  have hne : G.edist v z ≠ ⊤ := by
    have _ : Nonempty V := ⟨v⟩
    rw [hz]
    exact ne_top_of_le_ne_top ((G.connected_iff_ediam_ne_top).mp hconn) G.eccent_le_ediam
  obtain ⟨p, hp⟩ := G.exists_walk_of_edist_ne_top hne
  have hrp : r ≤ p.length := by
    have h1 : (r : ℕ∞) ≤ (p.length : ℕ∞) := by rw [hp, hz]; exact hr
    exact_mod_cast h1
  refine ⟨p.getVert r, le_antisymm ?_ ?_⟩
  · calc G.edist v (p.getVert r)
        ≤ ((p.take r).length : ℕ∞) := G.edist_le (p.take r)
      _ = (r : ℕ∞) := by rw [Walk.take_length, min_eq_left hrp]
  · by_contra hlt
    push Not at hlt
    have hdrop : G.edist (p.getVert r) z ≤ ((p.length - r : ℕ) : ℕ∞) := by
      calc G.edist (p.getVert r) z
          ≤ ((p.drop r).length : ℕ∞) := G.edist_le (p.drop r)
        _ = ((p.length - r : ℕ) : ℕ∞) := by rw [Walk.drop_length]
    have hdrop_ne : G.edist (p.getVert r) z ≠ ⊤ :=
      ne_top_of_le_ne_top (ENat.natCast_ne_top _) hdrop
    have htri : G.edist v z < (p.length : ℕ∞) := by
      calc G.edist v z
          ≤ G.edist v (p.getVert r) + G.edist (p.getVert r) z := G.edist_triangle
        _ < (r : ℕ∞) + ((p.length - r : ℕ) : ℕ∞) :=
            ENat.add_lt_add_of_lt_of_le hdrop_ne hlt hdrop
        _ = (p.length : ℕ∞) := by
            rw [← Nat.cast_add, Nat.add_sub_of_le hrp]
    rw [← hp] at htri
    exact lt_irrefl _ htri

end ParentTree

section FiniteGraphs

variable {V : Type*} [Fintype V]

/-! ### Observation 3.1 (`obs:1`) and Corollary 3.2 (`cor:1`) -/

private theorem bfsPrefix_ssubset_of_lt {G : SimpleGraph V} {ord : LinearOrder V} {v : V}
    {a b : ℕ} (hab : a < b) (hb : b ≤ Fintype.card V - 1) :
    bfsPrefix G ord v a ⊂ bfsPrefix G ord v b := by
  rw [Finset.ssubset_iff_subset_ne]
  refine ⟨bfsPrefix_mono hab.le, fun heq => ?_⟩
  have hc : (bfsPrefix G ord v a).card = (bfsPrefix G ord v b).card := congrArg Finset.card heq
  rw [card_bfsPrefix (hab.le.trans hb), card_bfsPrefix hb] at hc
  omega

/-- **Corollary 3.2(i)** (`cor:1`, `main.tex:418-425`):
if `|T(v, r)| < |N(v, s)|`, then `T(v, r) ⊂ N(v, s)`. -/
theorem puncturedBall_ssubset_bfsPrefix_of_card_lt {G : SimpleGraph V} {ord : LinearOrder V}
    {v : V} {s r : ℕ} (hs : s < Fintype.card V)
    (hlt : (puncturedBall G v r).card < (bfsPrefix G ord v s).card) :
    puncturedBall G v r ⊂ bfsPrefix G ord v s := by
  have hs' : s ≤ Fintype.card V - 1 := by omega
  rw [card_bfsPrefix hs'] at hlt
  rw [puncturedBall_eq_bfsPrefix_card G ord v r]
  exact bfsPrefix_ssubset_of_lt hlt hs'

/-- **Corollary 3.2(ii)** (`cor:1`, `main.tex:418-425`):
if `|N(v, s)| < |T(v, r)|`, then `N(v, s) ⊂ T(v, r)`. -/
theorem bfsPrefix_ssubset_puncturedBall_of_card_lt {G : SimpleGraph V} {ord : LinearOrder V}
    {v : V} {s r : ℕ} (hs : s < Fintype.card V)
    (hlt : (bfsPrefix G ord v s).card < (puncturedBall G v r).card) :
    bfsPrefix G ord v s ⊂ puncturedBall G v r := by
  have hs' : s ≤ Fintype.card V - 1 := by omega
  rw [card_bfsPrefix hs'] at hlt
  have hcard_le : (puncturedBall G v r).card ≤ Fintype.card V - 1 := by
    classical
    calc (puncturedBall G v r).card
        ≤ (Finset.univ.erase v).card := Finset.card_le_card fun u hu =>
            Finset.mem_erase.mpr ⟨(mem_puncturedBall_iff_ne.mp hu).1, Finset.mem_univ _⟩
      _ = Fintype.card V - 1 := by
            rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ]
  rw [puncturedBall_eq_bfsPrefix_card G ord v r]
  exact bfsPrefix_ssubset_of_lt hlt hcard_le

/-- **Corollary 3.2(iii)** (`cor:1`, `main.tex:418-425`):
if `|N(v, s)| = |T(v, r)|`, then `N(v, s) = T(v, r)`. -/
theorem bfsPrefix_eq_puncturedBall_of_card_eq {G : SimpleGraph V} {ord : LinearOrder V}
    {v : V} {s r : ℕ} (hs : s < Fintype.card V)
    (heq : (bfsPrefix G ord v s).card = (puncturedBall G v r).card) :
    bfsPrefix G ord v s = puncturedBall G v r := by
  have hs' : s ≤ Fintype.card V - 1 := by omega
  rw [card_bfsPrefix hs'] at heq
  rw [puncturedBall_eq_bfsPrefix_card G ord v r, heq]

/-- **Observation 3.1** (`obs:1`, `main.tex:409-416`): for any vertex `v`, `1 ≤ s < n`, and
`1 ≤ r ≤ diam_G`, either `T(v, r) ⊂ N(v, s)`, `N(v, s) ⊂ T(v, r)`, or `N(v, s) = T(v, r)`. -/
theorem puncturedBall_trichotomy_bfsPrefix (G : SimpleGraph V) (ord : LinearOrder V)
    (v : V) {s r : ℕ} (hs : s < Fintype.card V) :
    puncturedBall G v r ⊂ bfsPrefix G ord v s ∨
      bfsPrefix G ord v s ⊂ puncturedBall G v r ∨
      bfsPrefix G ord v s = puncturedBall G v r := by
  rcases lt_trichotomy (puncturedBall G v r).card (bfsPrefix G ord v s).card with hlt | heq | hgt
  · exact Or.inl (puncturedBall_ssubset_bfsPrefix_of_card_lt hs hlt)
  · exact Or.inr (Or.inr (bfsPrefix_eq_puncturedBall_of_card_eq hs heq.symm))
  · exact Or.inr (Or.inl (bfsPrefix_ssubset_puncturedBall_of_card_lt hs hgt))

/-- Combined statement of **Corollary 3.2** (`cor:1`, `main.tex:418-425`). -/
theorem cor_puncturedBall_bfsPrefix (G : SimpleGraph V) (ord : LinearOrder V)
    (v : V) {s r : ℕ} (hs : s < Fintype.card V) :
    ((puncturedBall G v r).card < (bfsPrefix G ord v s).card →
        puncturedBall G v r ⊂ bfsPrefix G ord v s) ∧
      ((bfsPrefix G ord v s).card < (puncturedBall G v r).card →
        bfsPrefix G ord v s ⊂ puncturedBall G v r) ∧
      ((bfsPrefix G ord v s).card = (puncturedBall G v r).card →
        bfsPrefix G ord v s = puncturedBall G v r) :=
  ⟨puncturedBall_ssubset_bfsPrefix_of_card_lt hs,
    bfsPrefix_ssubset_puncturedBall_of_card_lt hs,
    bfsPrefix_eq_puncturedBall_of_card_eq hs⟩

/-! ### Property 3.3 (`prop:1`) -/

private theorem mem_puncturedBall_eccent_iff {G : SimpleGraph V} (hconn : G.Connected)
    (v u : V) : u ∈ puncturedBall G v (G.eccent v).toNat ↔ u ≠ v := by
  have _ : Nonempty V := ⟨v⟩
  have hecc : G.eccent v ≠ ⊤ :=
    ne_top_of_le_ne_top ((G.connected_iff_ediam_ne_top).mp hconn) G.eccent_le_ediam
  rw [mem_puncturedBall_iff_ne, ENat.natCast_toNat hecc]
  exact ⟨fun h => h.1, fun h => ⟨h, G.edist_le_eccent⟩⟩

private theorem card_puncturedBall_eccent {G : SimpleGraph V} (hconn : G.Connected) (v : V) :
    (puncturedBall G v (G.eccent v).toNat).card = Fintype.card V - 1 := by
  classical
  have heq : puncturedBall G v (G.eccent v).toNat = Finset.univ.erase v := by
    ext u
    rw [mem_puncturedBall_eccent_iff hconn v u, Finset.mem_erase]
    exact ⟨fun h => ⟨h, Finset.mem_univ _⟩, fun h => h.1⟩
  rw [heq, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ]

/-- **Property 3.3(i)** (`prop:1`, `main.tex:429-444`): `T(v, ecc(v, s)) ⊆ N(v, s)`. -/
theorem puncturedBall_partialEcc_subset_bfsPrefix {G : SimpleGraph V} (hconn : G.Connected)
    (ord : LinearOrder V) (v : V) (s : ℕ) :
    puncturedBall G v (partialEcc G ord v s) ⊆ bfsPrefix G ord v s := by
  classical
  have _ : Nonempty V := ⟨v⟩
  have hecc : G.eccent v ≠ ⊤ :=
    ne_top_of_le_ne_top ((G.connected_iff_ediam_ne_top).mp hconn) G.eccent_le_ediam
  let e := (G.eccent v).toNat
  let S := (Finset.range (e + 1)).filter fun k => puncturedBall G v k ⊆ bfsPrefix G ord v s
  have h0 : 0 ∈ S := Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (Nat.zero_lt_succ e), by simp⟩
  let m := S.max' ⟨0, h0⟩
  have hm_mem : m ∈ S := Finset.max'_mem S ⟨0, h0⟩
  have hm_le : m ≤ e := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hm_mem).1)
  have hm_sub : puncturedBall G v m ⊆ bfsPrefix G ord v s := (Finset.mem_filter.mp hm_mem).2
  have hpe_eq : partialEcc G ord v s = m := by
    refine le_antisymm ?_ (le_partialEcc_of_connected hconn ?_ hm_sub)
    · have h1 : partialEccENat G ord v s ≤ (m : ℕ∞) := by
        refine partialEccENat_le fun k hke' hksub => ?_
        have hke : k ≤ e := by
          have hk' : (k : ℕ∞) ≤ (e : ℕ∞) := by simpa [e, ENat.natCast_toNat hecc] using hke'
          exact_mod_cast hk'
        have hkS : k ∈ S := Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hke), hksub⟩
        exact_mod_cast Finset.le_max' S k hkS
      rw [← coe_partialEcc_of_connected hconn] at h1
      exact_mod_cast h1
    · rw [← ENat.natCast_toNat hecc]
      exact_mod_cast hm_le
  rw [hpe_eq]
  exact hm_sub

/-- **Property 3.3(ii)** (`prop:1`, `main.tex:429-444`): if `s < n - 1`, then
`T(v, ecc(v, s) + 1) ⊈ N(v, s)`. -/
theorem not_puncturedBall_partialEcc_succ_subset_bfsPrefix {G : SimpleGraph V}
    (hconn : G.Connected) (ord : LinearOrder V) (v : V) {s : ℕ}
    (hs : s < Fintype.card V - 1) :
    ¬ puncturedBall G v (partialEcc G ord v s + 1) ⊆ bfsPrefix G ord v s := by
  have _ : Nonempty V := ⟨v⟩
  have hecc : G.eccent v ≠ ⊤ :=
    ne_top_of_le_ne_top ((G.connected_iff_ediam_ne_top).mp hconn) G.eccent_le_ediam
  have hlt_ecc : partialEcc G ord v s < (G.eccent v).toNat := by
    have hle := partialEcc_le_eccent_toNat hconn ord v s
    by_contra hge
    have heq : partialEcc G ord v s = (G.eccent v).toNat := by omega
    have hsub := puncturedBall_partialEcc_subset_bfsPrefix hconn ord v s
    rw [heq] at hsub
    have hcard := Finset.card_le_card hsub
    rw [card_puncturedBall_eccent hconn v, card_bfsPrefix (le_of_lt hs)] at hcard
    omega
  intro hsub
  have hle : partialEcc G ord v s + 1 ≤ partialEcc G ord v s := by
    refine le_partialEcc_of_connected hconn ?_ hsub
    rw [← ENat.natCast_toNat hecc]
    exact_mod_cast hlt_ecc
  omega

/-! ### Lemma 3.4 (`lem:1`): monotonicity of partial eccentricity under induced subgraphs -/

/-- **Lemma 3.4** (`lem:1`, `main.tex:449-465`, `ℕ∞`-valued form covering both connected and
disconnected induced subgraphs): for any `V' ⊆ V`, `G' = G.induce V'`, `v ∈ V'`, and
`s < |V'|`, `ecc_G(v, s) ≤ ecc_{G'}(v, s)`. -/
theorem partialEccENat_le_induce {G : SimpleGraph V} (hconn : G.Connected)
    (V' : Finset V) (ord : LinearOrder V) (ord' : LinearOrder ↥(V' : Set V))
    (v : ↥(V' : Set V)) {s : ℕ} (hs : s < V'.card) :
    partialEccENat G ord v.1 s ≤ partialEccENat (G.induce (V' : Set V)) ord' v s := by
  classical
  let G' := G.induce (V' : Set V)
  have hs_le_V : s ≤ Fintype.card V - 1 := by
    have hle : V'.card ≤ Fintype.card V := Finset.card_le_univ V'
    omega
  have hcard_sub : Fintype.card ↥(V' : Set V) = V'.card := by
    simp only [Finset.coe_sort_coe, Fintype.card_coe]
  have hs_le_V' : s ≤ Fintype.card ↥(V' : Set V) - 1 := by
    rw [hcard_sub]
    omega
  let r := partialEcc G ord v.1 s
  rw [← coe_partialEcc_of_connected hconn ord v.1 s]
  -- Step 1: T_{G'}(v, r) embeds into T_G(v, r) ⊆ N_G(v, s), so |T_{G'}(v, r)| ≤ s.
  have hsub_map : (puncturedBall G' v r).image Subtype.val ⊆ puncturedBall G v.1 r := by
    intro u hu
    rcases Finset.mem_image.mp hu with ⟨u', hu', rfl⟩
    rw [mem_puncturedBall_iff_ne] at hu' ⊢
    refine ⟨fun h => hu'.1 (Subtype.ext h), ?_⟩
    have hdist_le : G.edist v.1 u'.1 ≤ G'.edist v u' :=
      (SimpleGraph.Embedding.induce (G := G) (V' : Set V)).toHom.edist_le v u'
    exact hdist_le.trans hu'.2
  have hcard_G' : (puncturedBall G' v r).card ≤ s := by
    calc (puncturedBall G' v r).card
        = ((puncturedBall G' v r).image Subtype.val).card :=
          (Finset.card_image_of_injective _ Subtype.val_injective).symm
      _ ≤ (puncturedBall G v.1 r).card := Finset.card_le_card hsub_map
      _ ≤ (bfsPrefix G ord v.1 s).card :=
          Finset.card_le_card (puncturedBall_partialEcc_subset_bfsPrefix hconn ord v.1 s)
      _ = s := card_bfsPrefix hs_le_V
  have hball_sub : puncturedBall G' v r ⊆ bfsPrefix G' ord' v s :=
    (puncturedBall_subset_bfsPrefix_iff hs_le_V').mpr hcard_G'
  -- Step 2: (r : ℕ∞) ≤ G'.eccent v.
  have hr_le_ecc' : (r : ℕ∞) ≤ G'.eccent v := by
    by_contra hlt
    push Not at hlt
    have hecc'_ne : G'.eccent v ≠ ⊤ := ne_top_of_lt hlt
    set r' := (G'.eccent v).toNat
    have hr'eq : G'.eccent v = (r' : ℕ∞) := (ENat.natCast_toNat hecc'_ne).symm
    have hr'lt : r' < r := by
      rw [hr'eq] at hlt
      exact_mod_cast hlt
    have hr_le_eccG : (r : ℕ∞) ≤ G.eccent v.1 := by
      have h1 := partialEccENat_le_eccent G ord v.1 s
      rwa [← coe_partialEcc_of_connected hconn ord v.1 s] at h1
    obtain ⟨w, hw⟩ := exists_edist_eq_of_le_eccent hconn v.1 hr_le_eccG
    have hw_ball : w ∈ puncturedBall G v.1 r := by
      rw [mem_puncturedBall_iff_ne]
      refine ⟨?_, hw.le⟩
      rintro rfl
      rw [G.edist_self] at hw
      have : r = 0 := by exact_mod_cast hw.symm
      omega
    have herase_sub : V'.erase v.1 ⊆ puncturedBall G v.1 r' := by
      intro u hu
      have hu' := Finset.mem_erase.mp hu
      rw [mem_puncturedBall_iff_ne]
      refine ⟨hu'.1, ?_⟩
      have hdist : G.edist v.1 u ≤ G'.edist v ⟨u, hu'.2⟩ :=
        (SimpleGraph.Embedding.induce (G := G) (V' : Set V)).toHom.edist_le v ⟨u, hu'.2⟩
      exact hdist.trans (G'.edist_le_eccent.trans hr'eq.le)
    have hw_not_mem : w ∉ V'.erase v.1 := fun h => by
      have hle := (mem_puncturedBall_iff_ne.mp (herase_sub h)).2
      rw [hw] at hle
      have : r ≤ r' := by exact_mod_cast hle
      omega
    have hstrict : insert w (V'.erase v.1) ⊆ puncturedBall G v.1 r := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact hw_ball
      · exact puncturedBall_mono hr'lt.le (herase_sub hx')
    have hcard_big : V'.card ≤ s := by
      calc V'.card
          = (V'.erase v.1).card + 1 := (Finset.card_erase_add_one v.2).symm
        _ = (insert w (V'.erase v.1)).card := (Finset.card_insert_of_notMem hw_not_mem).symm
        _ ≤ (puncturedBall G v.1 r).card := Finset.card_le_card hstrict
        _ ≤ (bfsPrefix G ord v.1 s).card :=
            Finset.card_le_card (puncturedBall_partialEcc_subset_bfsPrefix hconn ord v.1 s)
        _ = s := card_bfsPrefix hs_le_V
    omega
  exact le_partialEccENat hr_le_ecc' hball_sub

/-- **Lemma 3.4** (`lem:1`, `main.tex:449-465`, `ℕ`-valued form for connected induced subgraphs):
`ecc_G(v, s) ≤ ecc_{G'}(v, s)` when `G'` is connected and `s < |V'|`. -/
theorem partialEcc_le_induce {G : SimpleGraph V} (hconn : G.Connected)
    (V' : Finset V) (hconn' : (G.induce (V' : Set V)).Connected)
    (ord : LinearOrder V) (ord' : LinearOrder ↥(V' : Set V))
    (v : ↥(V' : Set V)) {s : ℕ} (hs : s < V'.card) :
    partialEcc G ord v.1 s ≤ partialEcc (G.induce (V' : Set V)) ord' v s := by
  have h := partialEccENat_le_induce hconn V' ord ord' v hs
  rw [← coe_partialEcc_of_connected hconn, ← coe_partialEcc_of_connected hconn'] at h
  exact_mod_cast h

/-! ### Lemma 3.5 (`lem:2`): the logarithmic-like behavior of partial eccentricity -/

/-- Descendant subtree of `u` (at level `r`) in the BFS tree rooted at `v`. -/
private noncomputable def bfsSubtree {G : SimpleGraph V} (hconn : G.Connected)
    (v : V) (r : ℕ) (u : V) : Finset V := by
  classical
  exact Finset.univ.filter fun y => r ≤ G.dist v y ∧ bfsAncestor hconn v r y = u

private theorem mem_bfsSubtree_iff {G : SimpleGraph V} {hconn : G.Connected}
    {v : V} {r : ℕ} {u y : V} :
    y ∈ bfsSubtree hconn v r u ↔ r ≤ G.dist v y ∧ bfsAncestor hconn v r y = u := by
  classical
  simp [bfsSubtree]

private theorem mem_bfsSubtree_self {G : SimpleGraph V} {hconn : G.Connected}
    {v : V} {r : ℕ} {u : V} (hu : G.dist v u = r) : u ∈ bfsSubtree hconn v r u :=
  mem_bfsSubtree_iff.mpr ⟨hu.ge, bfsAncestor_self hconn hu⟩

/-- Inside `G.induce (bfsSubtree hconn v r u)`, every descendant `y` has a walk from `u` of length
`G.dist v y - r`. -/
private theorem exists_walk_induce_bfsSubtree {G : SimpleGraph V} {hconn : G.Connected}
    {v : V} {r : ℕ} {u : V} (hu : G.dist v u = r) :
    ∀ (t : ℕ) (y : V) (hy : y ∈ bfsSubtree hconn v r u), G.dist v y - r = t →
      ∃ p : (G.induce (bfsSubtree hconn v r u : Set V)).Walk
          ⟨u, mem_bfsSubtree_self hu⟩ ⟨y, hy⟩, p.length = t
  | 0, y, hy, ht => by
    have hy' := mem_bfsSubtree_iff.mp hy
    have hdist_eq : G.dist v y = r := by omega
    have hyu : y = u := by
      have ha := hy'.2
      rw [bfsAncestor_self hconn hdist_eq] at ha
      exact ha
    subst hyu
    exact ⟨Walk.nil, rfl⟩
  | t + 1, y, hy, ht => by
    have hy' := mem_bfsSubtree_iff.mp hy
    have hgt : r < G.dist v y := by omega
    have hne : y ≠ v := by
      rintro rfl
      simp at hgt
    let py := bfsParent hconn v y
    have hpy_dist : G.dist v py = G.dist v y - 1 := dist_bfsParent hconn hne
    have hpy_mem : py ∈ bfsSubtree hconn v r u :=
      mem_bfsSubtree_iff.mpr ⟨by omega, (bfsAncestor_bfsParent hconn hgt).trans hy'.2⟩
    have hpy_sub : G.dist v py - r = t := by omega
    obtain ⟨p, hp⟩ := exists_walk_induce_bfsSubtree hu t py hpy_mem hpy_sub
    have hadj : (G.induce (bfsSubtree hconn v r u : Set V)).Adj ⟨py, hpy_mem⟩ ⟨y, hy⟩ :=
      bfsParent_adj hconn hne
    exact ⟨p.concat hadj, by simp [hp]⟩

private theorem connected_induce_bfsSubtree {G : SimpleGraph V} {hconn : G.Connected}
    {v : V} {r : ℕ} {u : V} (hu : G.dist v u = r) :
    (G.induce (bfsSubtree hconn v r u : Set V)).Connected := by
  have _ : Nonempty ↥(bfsSubtree hconn v r u : Set V) := ⟨⟨u, mem_bfsSubtree_self hu⟩⟩
  refine SimpleGraph.Connected.mk fun a b => ?_
  obtain ⟨pa, _⟩ := exists_walk_induce_bfsSubtree hu (G.dist v a.1 - r) a.1 a.2 rfl
  obtain ⟨pb, _⟩ := exists_walk_induce_bfsSubtree hu (G.dist v b.1 - r) b.1 b.2 rfl
  exact ⟨pa.reverse.append pb⟩

private theorem edist_induce_bfsSubtree_eq {G : SimpleGraph V} {hconn : G.Connected}
    {v : V} {r : ℕ} {u : V} (hu : G.dist v u = r)
    (y : ↥(bfsSubtree hconn v r u : Set V)) :
    (G.induce (bfsSubtree hconn v r u : Set V)).edist ⟨u, mem_bfsSubtree_self hu⟩ y =
      ((G.dist v y.1 - r : ℕ) : ℕ∞) := by
  have hy' := mem_bfsSubtree_iff.mp y.2
  obtain ⟨p, hp⟩ := exists_walk_induce_bfsSubtree hu (G.dist v y.1 - r) y.1 y.2 rfl
  refine le_antisymm ?_ ?_
  · calc (G.induce (bfsSubtree hconn v r u : Set V)).edist ⟨u, mem_bfsSubtree_self hu⟩ y
        ≤ (p.length : ℕ∞) := SimpleGraph.edist_le p
      _ = ((G.dist v y.1 - r : ℕ) : ℕ∞) := by rw [hp]
  · have htri : G.dist v y.1 ≤ G.dist v u + G.dist u y.1 := hconn.dist_triangle
    have hsub : ((G.dist v y.1 - r : ℕ) : ℕ∞) ≤ G.edist u y.1 := by
      rw [← (hconn u y.1).coe_dist_eq_edist]
      exact_mod_cast (by omega : G.dist v y.1 - r ≤ G.dist u y.1)
    have hmono : G.edist u y.1 ≤
        (G.induce (bfsSubtree hconn v r u : Set V)).edist ⟨u, mem_bfsSubtree_self hu⟩ y :=
      (SimpleGraph.Embedding.induce (G := G) _).toHom.edist_le ⟨u, mem_bfsSubtree_self hu⟩ y
    exact hsub.trans hmono

/-- **Lemma 3.5** (`lem:2`, `main.tex:474-522`, *The Logarithmic-Like Behavior of Eccentricity*):
for any connected unweighted undirected graph `G` with `n` vertices, any vertex `v`, and integers
`s₁, s₂ ≥ 1` with `s₁ * (s₂ + 1) < n - 1`,
`ecc_G(v, s₁ * (s₂ + 1)) ≥ ecc_G(v, s₁) + rad_G(s₂)`. -/
theorem partialEcc_add_partialRad_le_partialEcc_mul_succ [Nonempty V] {G : SimpleGraph V}
    (hconn : G.Connected) (ord : LinearOrder V) (v : V) {s₁ s₂ : ℕ}
    (hs₁ : 1 ≤ s₁) (hs_lt : s₁ * (s₂ + 1) < Fintype.card V - 1) :
    partialEcc G ord v s₁ + partialRad G ord s₂ ≤ partialEcc G ord v (s₁ * (s₂ + 1)) := by
  classical
  set r₁ := partialEcc G ord v s₁
  set μ := partialRad G ord s₂
  -- Case 1: r₁ = 0 follows immediately from monotonicity.
  by_cases hr₁0 : r₁ = 0
  · rw [hr₁0, zero_add]
    have hs₂_le : s₂ ≤ s₁ * (s₂ + 1) := by nlinarith
    exact (partialRad_le_partialEcc G ord v s₂).trans (partialEcc_mono hconn hs₂_le)
  -- Case 2: r₁ ≥ 1. Use the BFS parent tree rooted at v and descendant subtrees of L(v, r₁).
  have hr₁_pos : 1 ≤ r₁ := Nat.pos_of_ne_zero hr₁0
  let L := layer G v r₁
  -- For each u ∈ L, pick a Finset B(u) of size ≤ s₂ covering all descendants at distance ≤ μ.
  let B : V → Finset V := fun u =>
    if hu : G.dist v u = r₁ then
      let Vu := bfsSubtree hconn v r₁ u
      if Vu.card ≤ s₂ then Vu.erase u
      else
        let ord_u : LinearOrder ↥(Vu : Set V) := LinearOrder.lift' Subtype.val Subtype.val_injective
        (bfsPrefix (G.induce (Vu : Set V)) ord_u ⟨u, mem_bfsSubtree_self hu⟩ s₂).image Subtype.val
    else ∅
  -- Bound |B u| ≤ s₂ for every u.
  have hB_card : ∀ u, (B u).card ≤ s₂ := by
    intro u
    dsimp only [B]
    split_ifs with hu hsmall
    · calc ((bfsSubtree hconn v r₁ u).erase u).card
          ≤ (bfsSubtree hconn v r₁ u).card := Finset.card_erase_le
        _ ≤ s₂ := hsmall
    · have hs₂_le : s₂ ≤ Fintype.card ↥(bfsSubtree hconn v r₁ u : Set V) - 1 := by
        simp only [Finset.coe_sort_coe, Fintype.card_coe]
        omega
      calc ((bfsPrefix _ _ _ s₂).image Subtype.val).card
          ≤ (bfsPrefix _ _ _ s₂).card := Finset.card_image_le
        _ = s₂ := card_bfsPrefix hs₂_le
    · exact Nat.zero_le _
  -- Show T(v, r₁ + μ) ⊆ N(v, s₁) ∪ ⋃_{u ∈ L} B(u).
  have hcover : puncturedBall G v (r₁ + μ) ⊆ bfsPrefix G ord v s₁ ∪ L.biUnion B := by
    intro w hw
    rw [mem_puncturedBall_iff_ne] at hw
    have hw_dist : G.dist v w ≤ r₁ + μ := by
      rw [← (hconn v w).coe_dist_eq_edist] at hw
      exact_mod_cast hw.2
    by_cases hw_le : G.dist v w ≤ r₁
    · refine Finset.mem_union_left _ (puncturedBall_partialEcc_subset_bfsPrefix hconn ord v s₁ ?_)
      rw [mem_puncturedBall_iff_ne, ← (hconn v w).coe_dist_eq_edist]
      exact ⟨hw.1, by exact_mod_cast hw_le⟩
    · push Not at hw_le
      refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ?_)
      let u := bfsAncestor hconn v r₁ w
      have hu_dist : G.dist v u = r₁ := dist_bfsAncestor hconn hw_le.le
      have hu_ne : u ≠ v := by
        intro hEq
        rw [hEq, G.dist_self] at hu_dist
        omega
      have hu_mem_L : u ∈ L := by
        rw [mem_layer_iff, ← (hconn v u).coe_dist_eq_edist]
        exact ⟨hu_ne, by exact_mod_cast hu_dist⟩
      refine ⟨u, hu_mem_L, ?_⟩
      have hw_sub : w ∈ bfsSubtree hconn v r₁ u :=
        mem_bfsSubtree_iff.mpr ⟨hw_le.le, rfl⟩
      have hwu : w ≠ u := by
        intro hEq
        rw [hEq] at hw_le
        omega
      dsimp only [B]
      rw [dite_eq_left hu_dist]
      split_ifs with hsmall
      · exact Finset.mem_erase.mpr ⟨hwu, hw_sub⟩
      · push Not at hsmall
        let Vu := bfsSubtree hconn v r₁ u
        let Gu := G.induce (Vu : Set V)
        let ord_u : LinearOrder ↥(Vu : Set V) :=
          LinearOrder.lift' Subtype.val Subtype.val_injective
        have hconn_u : Gu.Connected := connected_induce_bfsSubtree hu_dist
        have hμ_le : μ ≤ partialEcc Gu ord_u ⟨u, mem_bfsSubtree_self hu_dist⟩ s₂ :=
          (partialRad_le_partialEcc G ord u s₂).trans
            (partialEcc_le_induce hconn Vu hconn_u ord ord_u ⟨u, mem_bfsSubtree_self hu_dist⟩
              hsmall)
        have hw_ball_u : (⟨w, hw_sub⟩ : ↥(Vu : Set V)) ∈
            puncturedBall Gu ⟨u, mem_bfsSubtree_self hu_dist⟩
              (partialEcc Gu ord_u ⟨u, mem_bfsSubtree_self hu_dist⟩ s₂) := by
          rw [mem_puncturedBall_iff_ne, edist_induce_bfsSubtree_eq hu_dist]
          refine ⟨fun h => hwu (congrArg Subtype.val h), ?_⟩
          exact_mod_cast (by omega : G.dist v w - r₁ ≤
            partialEcc Gu ord_u ⟨u, mem_bfsSubtree_self hu_dist⟩ s₂)
        exact Finset.mem_image.mpr ⟨⟨w, hw_sub⟩,
          puncturedBall_partialEcc_subset_bfsPrefix hconn_u ord_u _ s₂ hw_ball_u, rfl⟩
  -- Bound |T(v, r₁ + μ)| ≤ s₁ * (s₂ + 1).
  have hs₁_le : s₁ ≤ Fintype.card V - 1 := by
    have : s₁ ≤ s₁ * (s₂ + 1) := Nat.le_mul_of_pos_right s₁ (Nat.succ_pos s₂)
    omega
  have hL_card : L.card ≤ s₁ := by
    calc L.card
        ≤ (puncturedBall G v r₁).card := Finset.card_le_card (layer_subset_puncturedBall le_rfl)
      _ ≤ (bfsPrefix G ord v s₁).card :=
          Finset.card_le_card (puncturedBall_partialEcc_subset_bfsPrefix hconn ord v s₁)
      _ = s₁ := card_bfsPrefix hs₁_le
  have hcard_ball : (puncturedBall G v (r₁ + μ)).card ≤ s₁ * (s₂ + 1) := by
    calc (puncturedBall G v (r₁ + μ)).card
        ≤ (bfsPrefix G ord v s₁ ∪ L.biUnion B).card := Finset.card_le_card hcover
      _ ≤ (bfsPrefix G ord v s₁).card + (L.biUnion B).card := Finset.card_union_le _ _
      _ ≤ s₁ + ∑ u ∈ L, (B u).card := by
          rw [card_bfsPrefix hs₁_le]
          exact Nat.add_le_add_left Finset.card_biUnion_le _
      _ ≤ s₁ + ∑ _u ∈ L, s₂ := Nat.add_le_add_left (Finset.sum_le_sum fun u _ => hB_card u) _
      _ = s₁ + L.card * s₂ := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ s₁ + s₁ * s₂ := Nat.add_le_add_left (Nat.mul_le_mul_right s₂ hL_card) _
      _ = s₁ * (s₂ + 1) := by ring
  -- Deduce r₁ + μ ≤ ecc_G(v) and T(v, r₁ + μ) ⊆ N(v, s₁ * (s₂ + 1)).
  have hecc_ne : G.eccent v ≠ ⊤ :=
    ne_top_of_le_ne_top ((G.connected_iff_ediam_ne_top).mp hconn) G.eccent_le_ediam
  have hle_ecc : ((r₁ + μ : ℕ) : ℕ∞) ≤ G.eccent v := by
    by_contra hgt
    push Not at hgt
    have hecc_lt : (G.eccent v).toNat ≤ r₁ + μ := by
      rw [← ENat.natCast_toNat hecc_ne] at hgt
      have : (G.eccent v).toNat < r₁ + μ := by exact_mod_cast hgt
      omega
    have hcard_full : Fintype.card V - 1 ≤ (puncturedBall G v (r₁ + μ)).card := by
      calc Fintype.card V - 1
          = (puncturedBall G v (G.eccent v).toNat).card :=
              (card_puncturedBall_eccent hconn v).symm
        _ ≤ (puncturedBall G v (r₁ + μ)).card :=
              Finset.card_le_card (puncturedBall_mono hecc_lt)
    omega
  have hsub_final : puncturedBall G v (r₁ + μ) ⊆ bfsPrefix G ord v (s₁ * (s₂ + 1)) :=
    (puncturedBall_subset_bfsPrefix_iff hs_lt.le).mpr hcard_ball
  exact le_partialEcc_of_connected hconn hle_ecc hsub_final

/-! ### Lemma 4.4 (`lem:5`): relating maximum degree `Δ_G` and partial radius `rad_G(s)` -/

private theorem sum_geom_pred_le_two_mul_pow (Δ : ℕ) (hΔ : 1 ≤ Δ) :
    ∀ t : ℕ, 1 ≤ t → Δ * (∑ i ∈ Finset.range t, (Δ - 1) ^ i) ≤ 2 * Δ ^ t
  | 0, ht => by omega
  | 1, _ => by simp; omega
  | t + 2, _ => by
    have ih := sum_geom_pred_le_two_mul_pow Δ hΔ (t + 1) (Nat.succ_pos t)
    have hsplit : ∑ i ∈ Finset.range (t + 2), (Δ - 1) ^ i =
        1 + (Δ - 1) * ∑ i ∈ Finset.range (t + 1), (Δ - 1) ^ i := by
      rw [Finset.sum_range_succ', pow_zero, add_comm]
      congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [pow_succ']
    have hstep : Δ * (∑ i ∈ Finset.range (t + 2), (Δ - 1) ^ i) =
        Δ + (Δ - 1) * (Δ * ∑ i ∈ Finset.range (t + 1), (Δ - 1) ^ i) := by
      rw [hsplit, mul_add, mul_one]
      ring
    rw [hstep]
    have h1 : (Δ - 1) * (Δ * ∑ i ∈ Finset.range (t + 1), (Δ - 1) ^ i) ≤
        (Δ - 1) * (2 * Δ ^ (t + 1)) := Nat.mul_le_mul_left _ ih
    have h2 : Δ + (Δ - 1) * (2 * Δ ^ (t + 1)) ≤ 2 * Δ ^ (t + 2) := by
      have hsub_mul : (Δ - 1) * (2 * Δ ^ (t + 1)) + 2 * Δ ^ (t + 1) = 2 * Δ ^ (t + 2) := by
        have : Δ - 1 + 1 = Δ := Nat.sub_add_cancel hΔ
        calc (Δ - 1) * (2 * Δ ^ (t + 1)) + 2 * Δ ^ (t + 1)
            = (Δ - 1 + 1) * (2 * Δ ^ (t + 1)) := by ring
          _ = Δ * (2 * Δ ^ (t + 1)) := by rw [this]
          _ = 2 * Δ ^ (t + 2) := by rw [pow_succ']; ring
      have hΔ_le : Δ ≤ 2 * Δ ^ (t + 1) := by
        calc Δ = Δ * 1 := (mul_one Δ).symm
          _ ≤ Δ * Δ ^ t := Nat.mul_le_mul_left Δ (Nat.one_le_pow _ _ hΔ)
          _ = Δ ^ (t + 1) := (pow_succ' Δ t).symm
          _ ≤ 2 * Δ ^ (t + 1) := by omega
      omega
    omega

/-- Punctured ball size bound in terms of maximum degree: for `t ≥ 1` and `Δ_G ≥ 1`,
`|T_G(v, t)| ≤ 2 * Δ_G^t` (`main.tex:613-614`, using
`SimpleGraph.card_edist_eq_add_one_le` from `CslibFrontier`). -/
theorem card_puncturedBall_le_two_mul_maxDegree_pow {G : SimpleGraph V} [DecidableRel G.Adj]
    (hΔ : 1 ≤ G.maxDegree) (v : V) {t : ℕ} (ht : 1 ≤ t) :
    (puncturedBall G v t).card ≤ 2 * G.maxDegree ^ t := by
  classical
  have hD : ∀ u, G.degree u ≤ G.maxDegree := fun u => G.degree_le_maxDegree u
  calc (puncturedBall G v t).card
      = ((Finset.Icc 1 t).biUnion (layer G v)).card := by
          rw [puncturedBall_eq_biUnion_layer]
    _ ≤ ∑ i ∈ Finset.Icc 1 t, (layer G v i).card := Finset.card_biUnion_le
    _ = ∑ j ∈ Finset.range t, (layer G v (j + 1)).card := by
          refine Finset.sum_nbij (fun i => i - 1) ?_ ?_ ?_ ?_
          · intro i hi
            rw [Finset.mem_Icc] at hi
            exact Finset.mem_range.mpr (by omega)
          · intro a ha b hb hab
            simp only [Finset.mem_coe, Finset.mem_Icc] at ha hb
            dsimp only at hab
            omega
          · intro j hj
            simp only [Finset.mem_coe, Finset.mem_range] at hj
            exact ⟨j + 1, by simp only [Finset.mem_coe, Finset.mem_Icc]; omega, by simp⟩
          · intro i hi
            rw [Finset.mem_Icc] at hi
            rw [Nat.sub_add_cancel hi.1]
    _ ≤ ∑ j ∈ Finset.range t, G.maxDegree * (G.maxDegree - 1) ^ j := by
          refine Finset.sum_le_sum fun j _ => ?_
          have hsub : layer G v (j + 1) ⊆
              Finset.univ.filter (fun u => G.edist v u = (j : ℕ∞) + 1) := by
            intro u hu
            rw [mem_layer_iff] at hu
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [Nat.cast_add] using hu.2⟩
          exact (Finset.card_le_card hsub).trans
            (SimpleGraph.card_edist_eq_add_one_le hD v j)
    _ = G.maxDegree * ∑ j ∈ Finset.range t, (G.maxDegree - 1) ^ j := (Finset.mul_sum ..).symm
    _ ≤ 2 * G.maxDegree ^ t := sum_geom_pred_le_two_mul_pow G.maxDegree hΔ t ht

/-- Integer-level form of **Lemma 4.4** (`lem:5`, `main.tex:608-618`): if `Δ_G ≥ 2` and
`2 * Δ_G^t ≤ s < n`, then `t ≤ rad_G(s)`. -/
theorem le_partialRad_of_two_mul_maxDegree_pow_le [Nonempty V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hconn : G.Connected) (ord : LinearOrder V) (hΔ : 2 ≤ G.maxDegree)
    {t s : ℕ} (hts : 2 * G.maxDegree ^ t ≤ s) (hs : s < Fintype.card V) :
    t ≤ partialRad G ord s := by
  rcases Nat.eq_zero_or_pos t with rfl | ht_pos
  · exact Nat.zero_le _
  refine le_partialRad fun v => ?_
  have hs_le : s ≤ Fintype.card V - 1 := by omega
  have hcard : (puncturedBall G v t).card ≤ s :=
    (card_puncturedBall_le_two_mul_maxDegree_pow (by omega) v ht_pos).trans hts
  have hsub : puncturedBall G v t ⊆ bfsPrefix G ord v s :=
    (puncturedBall_subset_bfsPrefix_iff hs_le).mpr hcard
  have hecc_ne : G.eccent v ≠ ⊤ :=
    ne_top_of_le_ne_top ((G.connected_iff_ediam_ne_top).mp hconn) G.eccent_le_ediam
  have ht_le_ecc : (t : ℕ∞) ≤ G.eccent v := by
    by_contra hgt
    push Not at hgt
    rw [← ENat.natCast_toNat hecc_ne] at hgt
    have hecc_lt : (G.eccent v).toNat < t := by exact_mod_cast hgt
    have hcard_full : Fintype.card V - 1 = (puncturedBall G v (G.eccent v).toNat).card :=
      (card_puncturedBall_eccent hconn v).symm
    rcases Nat.eq_zero_or_pos (G.eccent v).toNat with he0 | he_pos
    · rw [he0, puncturedBall_zero, Finset.card_empty] at hcard_full
      have : 2 * G.maxDegree ^ t ≥ 4 := by
        have : G.maxDegree ^ t ≥ 2 := le_trans (by omega : 2 ≤ G.maxDegree)
          (Nat.le_self_pow (Nat.ne_of_gt ht_pos) G.maxDegree)
        omega
      omega
    · have h1 := card_puncturedBall_le_two_mul_maxDegree_pow (le_trans (by decide) hΔ) v he_pos
      have hpow_lt : G.maxDegree ^ (G.eccent v).toNat < G.maxDegree ^ t :=
        Nat.pow_lt_pow_right hΔ hecc_lt
      have h2pow_lt : 2 * G.maxDegree ^ (G.eccent v).toNat < 2 * G.maxDegree ^ t :=
        Nat.mul_lt_mul_of_pos_left hpow_lt (by decide)
      have hcard_lt : Fintype.card V - 1 < 2 * G.maxDegree ^ t := by
        rw [hcard_full]
        exact h1.trans_lt h2pow_lt
      omega
  exact le_partialEcc_of_connected hconn ht_le_ecc hsub

/-- **Lemma 4.4** (`lem:5`, `main.tex:608-618`): for any connected graph `G` with `n` vertices and
any real `0 < s < n` (in particular `1 ≤ s < n`), `rad_G(s) ≥ ⌊log_{Δ_G}(s / 2)⌋`. -/
theorem floor_logb_le_partialRadReal [Nonempty V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (ord : LinearOrder V) {s : ℝ} (hs_pos : 0 < s)
    (hs_lt : s < (Fintype.card V : ℝ)) :
    ⌊Real.logb (G.maxDegree : ℝ) (s / 2)⌋ ≤ (partialRadReal G ord s : ℤ) := by
  by_cases hΔ : 2 ≤ G.maxDegree
  · by_cases hlog : Real.logb (G.maxDegree : ℝ) (s / 2) < 1
    · have hfl : ⌊Real.logb (G.maxDegree : ℝ) (s / 2)⌋ ≤ 0 := by
        rw [Int.floor_le_iff]
        linarith
      exact hfl.trans (Int.natCast_nonneg _)
    · push Not at hlog
      set t : ℕ := ⌊Real.logb (G.maxDegree : ℝ) (s / 2)⌋₊
      have hΔ_gt1 : (1 : ℝ) < (G.maxDegree : ℝ) := by exact_mod_cast (by omega : 1 < G.maxDegree)
      have hΔ_pos : (0 : ℝ) < (G.maxDegree : ℝ) := by linarith
      have hs2_pos : 0 < s / 2 := by linarith
      have hlog_nonneg : 0 ≤ Real.logb (G.maxDegree : ℝ) (s / 2) := by linarith
      have ht_le_log : (t : ℝ) ≤ Real.logb (G.maxDegree : ℝ) (s / 2) :=
        Nat.floor_le hlog_nonneg
      have hpow_le : (G.maxDegree : ℝ) ^ t ≤ s / 2 := by
        rw [← Real.rpow_natCast]
        calc (G.maxDegree : ℝ) ^ (t : ℝ)
            ≤ (G.maxDegree : ℝ) ^ Real.logb (G.maxDegree : ℝ) (s / 2) :=
              Real.rpow_le_rpow_of_exponent_le hΔ_gt1.le ht_le_log
          _ = s / 2 := Real.rpow_logb hΔ_pos hΔ_gt1.ne' hs2_pos
      have h2pow_le_s : ((2 * G.maxDegree ^ t : ℕ) : ℝ) ≤ s := by
        push_cast
        linarith
      have h2pow_le_fl : 2 * G.maxDegree ^ t ≤ ⌊s⌋₊ := Nat.le_floor h2pow_le_s
      have hfl_lt : ⌊s⌋₊ < Fintype.card V := by
        have hfl_le : (⌊s⌋₊ : ℝ) ≤ s := Nat.floor_le (by linarith)
        exact_mod_cast (hfl_le.trans_lt hs_lt)
      have ht_le_rad : t ≤ partialRadReal G ord s := by
        rw [partialRadReal_eq]
        exact le_partialRad_of_two_mul_maxDegree_pow_le hconn ord hΔ h2pow_le_fl hfl_lt
      have hfl_eq : ⌊Real.logb (G.maxDegree : ℝ) (s / 2)⌋ = (t : ℤ) :=
        Int.floor_eq_iff.mpr ⟨ht_le_log, by
          exact_mod_cast Nat.lt_floor_add_one (Real.logb (G.maxDegree : ℝ) (s / 2))⟩
      rw [hfl_eq]
      exact_mod_cast ht_le_rad
  · -- Degenerate Δ_G ≤ 1: Real.logb 0 _ = 0 and Real.logb 1 _ = 0.
    have hΔ01 : G.maxDegree = 0 ∨ G.maxDegree = 1 := by omega
    rcases hΔ01 with h0 | h1
    · simp [h0, Real.logb]
    · simp [h1, Real.logb]

/-- Natural-number floor version of **Lemma 4.4** (`lem:5`, `main.tex:608-618`). -/
theorem natFloor_logb_le_partialRadReal [Nonempty V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (ord : LinearOrder V) {s : ℝ} (hs_pos : 0 < s)
    (hs_lt : s < (Fintype.card V : ℝ)) :
    ⌊Real.logb (G.maxDegree : ℝ) (s / 2)⌋₊ ≤ partialRadReal G ord s := by
  by_cases hneg : Real.logb (G.maxDegree : ℝ) (s / 2) < 0
  · rw [Nat.floor_eq_zero.mpr (by linarith)]
    exact Nat.zero_le _
  · push Not at hneg
    have h := floor_logb_le_partialRadReal hconn ord hs_pos hs_lt
    have hfl_eq : (⌊Real.logb (G.maxDegree : ℝ) (s / 2)⌋₊ : ℤ) =
        ⌊Real.logb (G.maxDegree : ℝ) (s / 2)⌋ :=
      (Int.floor_eq_iff.mpr ⟨Nat.floor_le hneg, by
        exact_mod_cast Nat.lt_floor_add_one _⟩).symm
    rw [← hfl_eq] at h
    exact_mod_cast h

end FiniteGraphs

end Papers.arxiv_2310_12239
