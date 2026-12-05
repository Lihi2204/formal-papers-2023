module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jakub Kwaśny and Marcin Stawiski,
   "Breaking small automorphisms by list colourings", arXiv:2306.12178 (v1),
   https://arxiv.org/abs/2306.12178, DOI: https://doi.org/10.1002/jgt.23181.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2306_12178.Defs

import Papers.arxiv_2306_12178.ComponentGluing
import Papers.arxiv_2306_12178.ListCompression

/-!
# Low-Degree Small-Automorphism Symmetry Breaking (`arXiv:2306.12178v1`)

Symmetry breaking from lists of length $3$ on connected locally finite graphs of maximum degree at
most $2$ other than $K_2$ ($K_1$, finite paths $P_n$ for $n \ge 3$, the infinite ray, finite
cycles $C_n$ for $n \ge 3$, and the infinite double ray) for Jakub Kwaśny and Marcin Stawiski,
*Breaking small automorphisms by list colourings* (`arXiv:2306.12178v1`).

In fact, on every connected locally finite graph `G` with `¬ IsK2Graph G` and
`∀ v, G.degree v ≤ 2`, any edge-list assignment of size at least $3$ admits an edge colouring
breaking **all** non-identity automorphisms of `G`, and hence in particular all small
automorphisms of `G`.

## Main declarations (`Papers.arxiv_2306_12178`)

- `exists_edgeFromLists_breaksAllAuts_of_connected_degree_le_two`:
  every connected locally finite graph `G` other than $K_2$ of maximum degree at most $2$ admits,
  from any edge lists of size at least $3$, an edge colouring breaking every non-identity
  automorphism of `G`.
- `admitsSmallListDistinguishingEdgeLabeling_three_of_connected_degree_le_two`:
  every connected locally finite graph `G` other than $K_2$ of maximum degree at most $2$ admits
  $3$-list small-distinguishing edge colourings.
- `smallListDistinguishingIndex_le_three_of_connected_degree_le_two`:
  the bound $D'_{l,s}(G) \le 3$ for connected locally finite graphs `G` other than $K_2$ of
  maximum degree at most $2$.

## Source correspondence

- `main.tex` (`arXiv:2306.12178v1`):
  - Section 2 (`main.tex:81, 104`): low-degree case $\Delta(H) \le 2$ in the proof of
    $D'_{l,s}(G) \le 3$ (rays, double rays, paths other than $K_2$, and cycles, together with the
    trivial single-vertex component $K_1$).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2306_12178

open SimpleGraph

section LowDegreeHelpers

variable {V K : Type*} {G : SimpleGraph V}

/-- Every vertex at finite positive extended distance `m + 1` from `r` has an adjacent predecessor
at extended distance `m` from `r`. -/
private lemma exists_adj_edist_pred {r v : V} {m : ℕ}
    (h : G.edist r v = (m + 1 : ℕ)) :
    ∃ u : V, G.Adj u v ∧ G.edist r u = m := by
  obtain ⟨p, hp⟩ := exists_walk_of_edist_eq_coe h
  have hnil : ¬ p.Nil := Walk.length_eq_zero_iff.not.mp (by lia)
  refine ⟨p.penultimate, p.adj_penultimate hnil, le_antisymm ?_ ?_⟩
  · have hlen : p.dropLast.length = m := by simp [hp]
    exact hlen ▸ edist_le p.dropLast
  · by_contra hlt
    have hle : G.edist r p.penultimate + 1 ≤ m := Order.add_one_le_of_lt (lt_of_not_ge hlt)
    have htri : G.edist r v ≤ G.edist r p.penultimate + G.edist p.penultimate v :=
      SimpleGraph.edist_triangle
    rw [G.edist_eq_one_iff_adj.mpr (p.adj_penultimate hnil), h] at htri
    exact absurd (htri.trans hle) (by norm_cast; lia)

/-- In a locally finite vertex `u` of degree at most `2`, if `w ≠ v` are both adjacent to `u`, then
every neighbour of `u` is equal to `w` or `v`. -/
private lemma eq_or_eq_of_adj_of_degree_le_two [G.LocallyFinite] {u w v z : V}
    (hdeg : G.degree u ≤ 2) (huw : G.Adj u w) (huv : G.Adj u v) (hwv : w ≠ v)
    (huz : G.Adj u z) : z = w ∨ z = v := by
  classical
  have hsub : ({w, v} : Finset V) ⊆ G.neighborFinset u := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact (G.mem_neighborFinset u x).mpr huw
    · exact (G.mem_neighborFinset u x).mpr huv
  have hcard : (G.neighborFinset u).card ≤ ({w, v} : Finset V).card := by
    rw [G.card_neighborFinset_eq_degree, Finset.card_pair hwv]
    exact hdeg
  have heq : ({w, v} : Finset V) = G.neighborFinset u :=
    Finset.eq_of_subset_of_card_le hsub hcard
  have hz : z ∈ ({w, v} : Finset V) := heq.symm ▸ (G.mem_neighborFinset u z).mpr huz
  simpa using hz

/-- In a connected locally finite graph of maximum degree at most `2`, any automorphism fixing a
root `r` and all neighbours of `r` is the identity automorphism. -/
private lemma eq_refl_of_fixes_root_and_neighbors [G.LocallyFinite]
    (hconn : G.Connected) (hdeg : ∀ v : V, G.degree v ≤ 2)
    {φ : G ≃g G} {r : V} (hr : φ r = r) (hnbr : ∀ u : V, G.Adj r u → φ u = u) :
    φ = Iso.refl := by
  have hdist : ∀ n : ℕ, ∀ v : V, G.edist r v = n → φ v = v := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro v hv
      match n with
      | 0 =>
        have hrv : r = v := G.edist_eq_zero_iff.mp (by simpa using hv)
        exact hrv ▸ hr
      | 1 =>
        exact hnbr v (G.edist_eq_one_iff_adj.mp (by simpa using hv))
      | m + 2 =>
        obtain ⟨u, huv, hru⟩ := exists_adj_edist_pred (m := m + 1) hv
        obtain ⟨w, hwu, hrw⟩ := exists_adj_edist_pred (m := m) hru
        have hφu : φ u = u := ih (m + 1) (by lia) u hru
        have hφw : φ w = w := ih m (by lia) w hrw
        have hwv : w ≠ v := by
          intro h
          rw [h, hv] at hrw
          norm_cast at hrw
          lia
        have hu_φv : G.Adj u (φ v) := by
          have h1 : G.Adj (φ u) (φ v) := φ.map_adj_iff.mpr huv
          rwa [hφu] at h1
        rcases eq_or_eq_of_adj_of_degree_le_two (hdeg u) hwu.symm huv hwv hu_φv with h1 | h2
        · exact absurd (φ.injective (h1.trans hφw.symm)) hwv.symm
        · exact h2
  ext v
  have hne_top : G.edist r v ≠ ⊤ := edist_ne_top_iff_reachable.mpr (hconn r v)
  lift G.edist r v to ℕ using hne_top with n hn
  exact hdist n v hn.symm

/-- At a locally finite vertex `v` of degree at most `1`, any two neighbours of `v` are equal. -/
private lemma eq_of_adj_of_degree_le_one [G.LocallyFinite] {v x y : V}
    (hv : G.degree v ≤ 1) (hvx : G.Adj v x) (hvy : G.Adj v y) : x = y := by
  have hcard : (G.neighborFinset v).card ≤ 1 := G.card_neighborFinset_eq_degree v ▸ hv
  exact Finset.card_le_one.mp hcard x ((G.mem_neighborFinset v x).mpr hvx)
    y ((G.mem_neighborFinset v y).mpr hvy)

/-- If `G.degree r ≤ 1` in a connected locally finite graph of maximum degree at most `2`, any
automorphism fixing `r` is the identity automorphism. -/
private lemma eq_refl_of_fixes_root_of_degree_le_one [G.LocallyFinite]
    (hconn : G.Connected) (hdeg : ∀ v : V, G.degree v ≤ 2)
    {φ : G ≃g G} {r : V} (hrdeg : G.degree r ≤ 1) (hr : φ r = r) :
    φ = Iso.refl := by
  refine eq_refl_of_fixes_root_and_neighbors hconn hdeg hr fun u hru ↦ ?_
  have hru' : G.Adj r (φ u) := by
    have h1 : G.Adj (φ r) (φ u) := φ.map_adj_iff.mpr hru
    rwa [hr] at h1
  exact eq_of_adj_of_degree_le_one hrdeg hru' hru

/-- From a root `r` of degree `1` in a locally finite graph of maximum degree at most `2`, every
distance sphere `{v | G.edist r v = n}` contains at most one vertex. -/
private lemma eq_of_edist_eq_of_degree_eq_one [G.LocallyFinite]
    (hdeg : ∀ v : V, G.degree v ≤ 2) {r : V} (hr1 : G.degree r = 1) :
    ∀ n : ℕ, ∀ x y : V, G.edist r x = n → G.edist r y = n → x = y := by
  intro n
  induction n with
  | zero =>
    intro x y hx hy
    have hrx : r = x := G.edist_eq_zero_iff.mp (by simpa using hx)
    have hry : r = y := G.edist_eq_zero_iff.mp (by simpa using hy)
    exact hrx.symm.trans hry
  | succ m ih =>
    cases m with
    | zero =>
      intro x y hx hy
      have hrx : G.Adj r x := G.edist_eq_one_iff_adj.mp (by simpa using hx)
      have hry : G.Adj r y := G.edist_eq_one_iff_adj.mp (by simpa using hy)
      exact eq_of_adj_of_degree_le_one hr1.le hrx hry
    | succ k =>
      intro x y hx hy
      obtain ⟨ux, hux, hrux⟩ := exists_adj_edist_pred (m := k + 1) hx
      obtain ⟨uy, huy, hruy⟩ := exists_adj_edist_pred (m := k + 1) hy
      have hu : ux = uy := ih ux uy hrux hruy
      subst hu
      obtain ⟨w, hwu, hrw⟩ := exists_adj_edist_pred (m := k) hrux
      have hwx : w ≠ x := by
        intro h
        rw [h, hx] at hrw
        norm_cast at hrw
        lia
      have hwy : w ≠ y := by
        intro h
        rw [h, hy] at hrw
        norm_cast at hrw
        lia
      rcases eq_or_eq_of_adj_of_degree_le_two (hdeg ux) hwu.symm hux hwx huy with h | h
      · exact absurd h.symm hwy
      · exact h.symm

/-- If `r` and `v ≠ r` both have degree `1` in a locally finite graph of maximum degree at most
`2`, and `G.edist r v = d`, then no vertex has finite extended distance greater than `d` from
`r`. -/
private lemma not_edist_eq_of_gt_of_degree_eq_one [G.LocallyFinite]
    (hdeg : ∀ x : V, G.degree x ≤ 2) {r v : V} (hr1 : G.degree r = 1)
    (hv1 : G.degree v = 1) (hvr : v ≠ r) {d : ℕ} (hd : G.edist r v = d) :
    ∀ k : ℕ, d < k → ∀ z : V, G.edist r z ≠ k := by
  have hd_pos : 0 < d := by
    rcases Nat.eq_zero_or_pos d with rfl | hpos
    · exact absurd (G.edist_eq_zero_iff.mp (by simpa using hd)).symm hvr
    · exact hpos
  have hstep : ∀ z : V, G.edist r z ≠ (d + 1 : ℕ) := by
    intro z hz
    obtain ⟨u, huz, hru⟩ := exists_adj_edist_pred (m := d) hz
    have huv : u = v := eq_of_edist_eq_of_degree_eq_one hdeg hr1 d u v hru hd
    subst huv
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hd_pos)
    obtain ⟨w, hwv, hrw⟩ := exists_adj_edist_pred (m := m) hd
    have hwz : w = z := eq_of_adj_of_degree_le_one hv1.le hwv.symm huz
    rw [hwz, hz] at hrw
    norm_cast at hrw
    lia
  have hall : ∀ t : ℕ, ∀ z : V, G.edist r z ≠ (d + 1 + t : ℕ) := by
    intro t
    induction t with
    | zero => exact hstep
    | succ t iht =>
      intro z hz
      have hz' : G.edist r z = ((d + 1 + t) + 1 : ℕ) := by simpa [Nat.add_assoc] using hz
      obtain ⟨u, -, hru⟩ := exists_adj_edist_pred (m := d + 1 + t) hz'
      exact iht u hru
  intro k hdk z
  have hk : k = d + 1 + (k - (d + 1)) := by lia
  rw [hk]
  exact hall (k - (d + 1)) z

/-- A connected locally finite graph of maximum degree at most `2` has at most two vertices of
degree `1`: any two degree-`1` vertices different from a degree-`1` root `r` are equal. -/
private lemma eq_of_degree_eq_one_of_ne [G.LocallyFinite]
    (hconn : G.Connected) (hdeg : ∀ x : V, G.degree x ≤ 2)
    {r v₁ v₂ : V} (hr1 : G.degree r = 1) (hv₁ : G.degree v₁ = 1) (hv₂ : G.degree v₂ = 1)
    (hne₁ : v₁ ≠ r) (hne₂ : v₂ ≠ r) : v₁ = v₂ := by
  have ht₁ : G.edist r v₁ ≠ ⊤ := edist_ne_top_iff_reachable.mpr (hconn r v₁)
  have ht₂ : G.edist r v₂ ≠ ⊤ := edist_ne_top_iff_reachable.mpr (hconn r v₂)
  lift G.edist r v₁ to ℕ using ht₁ with d₁ hd₁
  lift G.edist r v₂ to ℕ using ht₂ with d₂ hd₂
  rcases lt_trichotomy d₁ d₂ with hlt | rfl | hgt
  · exact absurd hd₂.symm
      (not_edist_eq_of_gt_of_degree_eq_one hdeg hr1 hv₁ hne₁ hd₁.symm d₂ hlt v₂)
  · exact eq_of_edist_eq_of_degree_eq_one hdeg hr1 d₁ v₁ v₂ hd₁.symm hd₂.symm
  · exact absurd hd₁.symm
      (not_edist_eq_of_gt_of_degree_eq_one hdeg hr1 hv₂ hne₂ hd₂.symm d₁ hgt v₁)

/-- If two adjacent vertices `r` and `r'` both have degree `1` in a connected locally finite graph
`G`, then `G` is isomorphic to $K_2$. -/
private lemma isK2Graph_of_adj_degree_eq_one [G.LocallyFinite]
    (hconn : G.Connected) {r r' : V} (hrr' : G.Adj r r')
    (hr1 : G.degree r = 1) (hr'1 : G.degree r' = 1) : IsK2Graph G := by
  rw [isK2Graph_iff_exists_two_adj]
  refine ⟨r, r', hrr', fun w ↦ ?_⟩
  obtain ⟨p⟩ := hconn r w
  have hwalk : ∀ {x y : V} (q : G.Walk x y), (x = r ∨ x = r') → (y = r ∨ y = r') := by
    intro x y q hx
    induction q with
    | nil => exact hx
    | @cons a b c hab q ih =>
      apply ih
      rcases hx with rfl | rfl
      · exact Or.inr (eq_of_adj_of_degree_le_one hr1.le hab hrr')
      · exact Or.inl (eq_of_adj_of_degree_le_one hr'1.le hab hrr'.symm)
  exact hwalk p (Or.inl rfl)

/-- Any set `S : Set K` with `(3 : ℕ∞) ≤ S.encard` is nonempty. -/
private lemma nonempty_of_three_le_encard {S : Set K} (hS : (3 : ℕ∞) ≤ S.encard) :
    S.Nonempty := by
  obtain ⟨f, hf⟩ := exists_embedding_fin_of_le_encard hS
  exact ⟨f 0, hf 0⟩

/-- Any set `S : Set K` with `(3 : ℕ∞) ≤ S.encard` contains an element distinct from any two given
elements `a, b : K`. -/
private lemma exists_mem_ne_of_three_le_encard {S : Set K}
    (hS : (3 : ℕ∞) ≤ S.encard) (a b : K) :
    ∃ x ∈ S, x ≠ a ∧ x ≠ b := by
  obtain ⟨f, hf⟩ := exists_embedding_fin_of_le_encard hS
  have h01 : f 0 ≠ f 1 := fun h ↦ absurd (f.injective h) (by decide)
  have h02 : f 0 ≠ f 2 := fun h ↦ absurd (f.injective h) (by decide)
  have h12 : f 1 ≠ f 2 := fun h ↦ absurd (f.injective h) (by decide)
  by_cases h0 : f 0 ≠ a ∧ f 0 ≠ b
  · exact ⟨f 0, hf 0, h0⟩
  · by_cases h1 : f 1 ≠ a ∧ f 1 ≠ b
    · exact ⟨f 1, hf 1, h1⟩
    · refine ⟨f 2, hf 2, ?_, ?_⟩
      · rintro rfl
        have h0a : f 0 ≠ f 2 := h02
        have h1a : f 1 ≠ f 2 := h12
        have h0b : f 0 = b := by tauto
        have h1b : f 1 = b := by tauto
        exact h01 (h0b.trans h1b.symm)
      · rintro rfl
        have h0b : f 0 ≠ f 2 := h02
        have h1b : f 1 ≠ f 2 := h12
        have h0a : f 0 = a := by tauto
        have h1a : f 1 = a := by tauto
        exact h01 (h0a.trans h1a.symm)

/-- Case `∃ r, G.degree r = 0`: a connected graph with an isolated vertex is $K_1$, so every
automorphism is `Iso.refl`. -/
private lemma exists_breaksAllAuts_of_exists_degree_zero [G.LocallyFinite]
    (hconn : G.Connected) {L : G.edgeSet → Set K}
    (hL : ∀ e : G.edgeSet, (3 : ℕ∞) ≤ (L e).encard)
    {r : V} (hr0 : G.degree r = 0) :
    ∃ c : G.EdgeLabeling K, EdgeFromLists c L ∧
      ∀ φ : G ≃g G, φ ≠ Iso.refl → EdgeBreaks c φ := by
  have hiso : G.IsIsolated r := (G.degree_eq_zero r).mp hr0
  have hall : ∀ v : V, v = r := by
    intro v
    obtain ⟨p⟩ := hconn r v
    cases p with
    | nil => rfl
    | @cons _ b _ h _ => exact (hiso b h).elim
  choose c hc using fun e : G.edgeSet ↦ nonempty_of_three_le_encard (hL e)
  refine ⟨c, edgeFromLists_iff.mpr hc, fun φ hφ ↦ (hφ ?_).elim⟩
  ext v
  exact (hall (φ v)).trans (hall v).symm

/-- Subcase of two distinct degree-`1` vertices (`P_n` for `n ≥ 3`): colouring their two distinct
pendant edges with distinct colours from `L` breaks any swap of the endpoints, forcing every
colour-preserving automorphism to be `Iso.refl`. -/
private lemma exists_breaksAllAuts_of_two_degree_one [G.LocallyFinite]
    (hconn : G.Connected) (hnotK2 : ¬ IsK2Graph G) (hdeg : ∀ v : V, G.degree v ≤ 2)
    {L : G.edgeSet → Set K} (hL : ∀ e : G.edgeSet, (3 : ℕ∞) ≤ (L e).encard)
    {r r' : V} (hr1 : G.degree r = 1) (hr'1 : G.degree r' = 1) (hrr' : r' ≠ r) :
    ∃ c : G.EdgeLabeling K, EdgeFromLists c L ∧
      ∀ φ : G ≃g G, φ ≠ Iso.refl → EdgeBreaks c φ := by
  classical
  obtain ⟨u, hru, hu_uniq⟩ := degree_eq_one_iff_existsUnique_adj.mp hr1
  obtain ⟨u', hr'u', hu'_uniq⟩ := degree_eq_one_iff_existsUnique_adj.mp hr'1
  have hur' : u ≠ r' := fun h ↦
    hnotK2 (isK2Graph_of_adj_degree_eq_one hconn (h ▸ hru) hr1 hr'1)
  let e₁ : G.edgeSet := ⟨s(r, u), hru⟩
  let e₂ : G.edgeSet := ⟨s(r', u'), hr'u'⟩
  have he₁₂ : e₁ ≠ e₂ := by
    intro heq
    have h1 : s(r, u) = s(r', u') := congrArg Subtype.val heq
    have hmem : r ∈ (s(r', u') : Sym2 V) := h1 ▸ Sym2.mem_mk_left r u
    rcases Sym2.mem_iff.mp hmem with h1' | h2'
    · exact hrr' h1'.symm
    · exact hur' (hu_uniq r' (h2' ▸ hr'u').symm).symm
  obtain ⟨k₁, hk₁⟩ := nonempty_of_three_le_encard (hL e₁)
  obtain ⟨k₂, hk₂, hk₂₁, -⟩ := exists_mem_ne_of_three_le_encard (hL e₂) k₁ k₁
  choose c₀ hc₀ using fun e : G.edgeSet ↦ nonempty_of_three_le_encard (hL e)
  let c : G.EdgeLabeling K := fun e ↦
    if e = e₁ then k₁ else if e = e₂ then k₂ else c₀ e
  refine ⟨c, edgeFromLists_iff.mpr fun e ↦ ?_, fun φ hφ ↦ ?_⟩
  · rcases eq_or_ne e e₁ with rfl | h1
    · simpa [c] using hk₁
    · rcases eq_or_ne e e₂ with rfl | h2
      · simpa [c, h1] using hk₂
      · simpa [c, h1, h2] using hc₀ e
  · rw [edgeBreaks_iff]
    intro hpres
    have hdeg_φr : G.degree (φ r) = 1 := (φ.degree_eq r).trans hr1
    by_cases hfix : φ r = r
    · exact hφ (eq_refl_of_fixes_root_of_degree_le_one hconn hdeg hr1.le hfix)
    · have hφr_eq : φ r = r' :=
        eq_of_degree_eq_one_of_ne hconn hdeg hr1 hdeg_φr hr'1 hfix hrr'
      have hφu_eq : φ u = u' := by
        apply hu'_uniq
        have hadj : G.Adj (φ r) (φ u) := φ.map_adj_iff.mpr hru
        rwa [hφr_eq] at hadj
      have hmap : φ.mapEdgeSet e₁ = e₂ := by
        ext1
        change Sym2.map φ s(r, u) = s(r', u')
        simp [hφr_eq, hφu_eq]
      have hce : c (φ.mapEdgeSet e₁) = c e₁ := edgePreserves_iff.mp hpres e₁
      rw [hmap] at hce
      have hc₁ : c e₁ = k₁ := by simp [c]
      have hc₂ : c e₂ = k₂ := by simp [c, he₁₂.symm]
      exact hk₂₁ (hc₂.symm.trans (hce.trans hc₁))

/-- Case `∀ v, G.degree v = 2` (all finite cycles $C_n$ for $n \ge 3$ and the double ray):
colouring three consecutive edges `s(r, u₁)`, `s(r, u₂)`, `s(u₁, w)` with `p`, `b ≠ p`, and
`g ∉ {p, b}`, and all other edges avoiding `p`, makes `s(r, u₁)` the unique `p`-coloured edge and
breaks the flip `(r, u₁) ↦ (u₁, r)` via `b ≠ g`, forcing every colour-preserving automorphism to
be `Iso.refl`. -/
private lemma exists_breaksAllAuts_of_forall_degree_eq_two [G.LocallyFinite]
    (hconn : G.Connected) (hdeg2 : ∀ v : V, G.degree v = 2)
    {L : G.edgeSet → Set K} (hL : ∀ e : G.edgeSet, (3 : ℕ∞) ≤ (L e).encard) :
    ∃ c : G.EdgeLabeling K, EdgeFromLists c L ∧
      ∀ φ : G ≃g G, φ ≠ Iso.refl → EdgeBreaks c φ := by
  classical
  obtain ⟨r⟩ := hconn.nonempty
  obtain ⟨u₁, u₂, hu₁₂, hnr⟩ := Finset.card_eq_two.mp (G.card_neighborFinset_eq_degree r ▸ hdeg2 r)
  have hru₁ : G.Adj r u₁ := (G.mem_neighborFinset r u₁).mp (by simp [hnr])
  have hru₂ : G.Adj r u₂ := (G.mem_neighborFinset r u₂).mp (by simp [hnr])
  obtain ⟨a, b_v, hab_ne, hnu₁⟩ :=
    Finset.card_eq_two.mp (G.card_neighborFinset_eq_degree u₁ ▸ hdeg2 u₁)
  have hr_mem_u₁ : r ∈ ({a, b_v} : Finset V) := hnu₁ ▸ (G.mem_neighborFinset u₁ r).mpr hru₁.symm
  obtain ⟨w, hu₁w, hwr, hnu₁_pair⟩ :
      ∃ w : V, G.Adj u₁ w ∧ w ≠ r ∧ G.neighborFinset u₁ = {r, w} := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr_mem_u₁
    rcases hr_mem_u₁ with rfl | rfl
    · refine ⟨b_v, (G.mem_neighborFinset u₁ b_v).mp (by simp [hnu₁]), hab_ne.symm, hnu₁⟩
    · refine ⟨a, (G.mem_neighborFinset u₁ a).mp (by simp [hnu₁]), hab_ne, ?_⟩
      rw [hnu₁, Finset.pair_comm]
  let e₀ : G.edgeSet := ⟨s(r, u₁), hru₁⟩
  let e₁ : G.edgeSet := ⟨s(r, u₂), hru₂⟩
  let e₂ : G.edgeSet := ⟨s(u₁, w), hu₁w⟩
  have he₀₁ : e₀ ≠ e₁ := by
    intro heq
    have h1 : s(r, u₁) = s(r, u₂) := congrArg Subtype.val heq
    rcases Sym2.eq_iff.mp h1 with ⟨-, h⟩ | ⟨h, -⟩
    · exact hu₁₂ h
    · exact hru₂.ne h
  have he₀₂ : e₀ ≠ e₂ := by
    intro heq
    have h1 : s(r, u₁) = s(u₁, w) := congrArg Subtype.val heq
    rcases Sym2.eq_iff.mp h1 with ⟨h, -⟩ | ⟨hw, -⟩
    · exact hru₁.ne h
    · exact hwr hw.symm
  have he₁₂ : e₁ ≠ e₂ := by
    intro heq
    have h1 : s(r, u₂) = s(u₁, w) := congrArg Subtype.val heq
    rcases Sym2.eq_iff.mp h1 with ⟨h, -⟩ | ⟨-, h⟩
    · exact hru₁.ne h
    · exact hu₁₂ h.symm
  obtain ⟨p, hp⟩ := nonempty_of_three_le_encard (hL e₀)
  obtain ⟨b, hb, hbp, -⟩ := exists_mem_ne_of_three_le_encard (hL e₁) p p
  obtain ⟨g, hg, hgp, hgb⟩ := exists_mem_ne_of_three_le_encard (hL e₂) p b
  choose c₀ hc₀ hc₀_ne using fun e : G.edgeSet ↦ exists_mem_ne_of_three_le_encard (hL e) p p
  let c : G.EdgeLabeling K := fun e ↦
    if e = e₀ then p else if e = e₁ then b else if e = e₂ then g else c₀ e
  have hc_eq_p : ∀ e : G.edgeSet, c e = p ↔ e = e₀ := by
    intro e
    rcases eq_or_ne e e₀ with rfl | h0
    · simp [c]
    · rcases eq_or_ne e e₁ with rfl | h1
      · simp [c, h0, hbp]
      · rcases eq_or_ne e e₂ with rfl | h2
        · simp [c, h0, h1, hgp]
        · simp [c, h0, h1, h2, (hc₀_ne e).1]
  refine ⟨c, edgeFromLists_iff.mpr fun e ↦ ?_, fun φ hφ ↦ ?_⟩
  · rcases eq_or_ne e e₀ with rfl | h0
    · simpa [c] using hp
    · rcases eq_or_ne e e₁ with rfl | h1
      · simpa [c, h0] using hb
      · rcases eq_or_ne e e₂ with rfl | h2
        · simpa [c, h0, h1] using hg
        · simpa [c, h0, h1, h2] using hc₀ e
  · rw [edgeBreaks_iff]
    intro hpres
    have hce₀ : c (φ.mapEdgeSet e₀) = p :=
      (edgePreserves_iff.mp hpres e₀).trans ((hc_eq_p e₀).mpr rfl)
    have hmap_e₀ : φ.mapEdgeSet e₀ = e₀ := (hc_eq_p (φ.mapEdgeSet e₀)).mp hce₀
    have hsym_e₀ : s(φ r, φ u₁) = s(r, u₁) := congrArg Subtype.val hmap_e₀
    rcases Sym2.eq_iff.mp hsym_e₀ with ⟨hφr, hφu₁⟩ | ⟨hφr, hφu₁⟩
    · have hφu₂_mem : φ u₂ ∈ ({u₁, u₂} : Finset V) := by
        rw [← hnr, G.mem_neighborFinset, ← hφr]
        exact φ.map_adj_iff.mpr hru₂
      have hφu₂ : φ u₂ = u₂ := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hφu₂_mem
        rcases hφu₂_mem with h | h
        · exact absurd (φ.injective (h.trans hφu₁.symm)) hu₁₂.symm
        · exact h
      refine hφ (eq_refl_of_fixes_root_and_neighbors hconn (fun v ↦ (hdeg2 v).le) hφr
        fun u hru ↦ ?_)
      have hu_mem : u ∈ ({u₁, u₂} : Finset V) := hnr ▸ (G.mem_neighborFinset r u).mpr hru
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu_mem
      rcases hu_mem with rfl | rfl
      · exact hφu₁
      · exact hφu₂
    · have hφu₂_mem : φ u₂ ∈ ({r, w} : Finset V) := by
        rw [← hnu₁_pair, G.mem_neighborFinset, ← hφr]
        exact φ.map_adj_iff.mpr hru₂
      have hφu₂ : φ u₂ = w := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hφu₂_mem
        rcases hφu₂_mem with h | h
        · exact absurd (φ.injective (h.trans hφu₁.symm)) hu₁₂.symm
        · exact h
      have hmap_e₁ : φ.mapEdgeSet e₁ = e₂ := by
        ext1
        change Sym2.map φ s(r, u₂) = s(u₁, w)
        simp [hφr, hφu₂]
      have hce₁ : c (φ.mapEdgeSet e₁) = c e₁ := edgePreserves_iff.mp hpres e₁
      rw [hmap_e₁] at hce₁
      have hc₁ : c e₁ = b := by simp [c, he₀₁.symm]
      have hc₂ : c e₂ = g := by simp [c, he₀₂.symm, he₁₂.symm]
      exact hgb (hc₂.symm.trans (hce₁.trans hc₁))

end LowDegreeHelpers

section MainTheorems

/-- Every connected locally finite graph `G` other than $K_2$ of maximum degree at most `2` admits,
for every edge-list assignment `L` of size at least `3`, an edge colouring from `L` breaking all
non-identity automorphisms of `G`. -/
theorem exists_edgeFromLists_breaksAllAuts_of_connected_degree_le_two
    {V K : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    (hconn : G.Connected) (hnotK2 : ¬ IsK2Graph G) (hdeg : ∀ v : V, G.degree v ≤ 2)
    {L : G.edgeSet → Set K} (hL : ∀ e : G.edgeSet, (3 : ℕ∞) ≤ (L e).encard) :
    ∃ c : G.EdgeLabeling K, EdgeFromLists c L ∧
      ∀ φ : G ≃g G, φ ≠ Iso.refl → EdgeBreaks c φ := by
  by_cases h0 : ∃ r : V, G.degree r = 0
  · obtain ⟨r, hr0⟩ := h0
    exact exists_breaksAllAuts_of_exists_degree_zero hconn hL hr0
  · by_cases h1 : ∃ r : V, G.degree r = 1
    · obtain ⟨r, hr1⟩ := h1
      by_cases h1' : ∃ r' : V, r' ≠ r ∧ G.degree r' = 1
      · obtain ⟨r', hrr', hr'1⟩ := h1'
        exact exists_breaksAllAuts_of_two_degree_one hconn hnotK2 hdeg hL hr1 hr'1 hrr'
      · choose c hc using fun e : G.edgeSet ↦ nonempty_of_three_le_encard (hL e)
        refine ⟨c, edgeFromLists_iff.mpr hc, fun φ hφ ↦ (hφ ?_).elim⟩
        have hdeg_φr : G.degree (φ r) = 1 := (φ.degree_eq r).trans hr1
        have hfix : φ r = r := by
          by_contra hne
          exact h1' ⟨φ r, hne, hdeg_φr⟩
        exact eq_refl_of_fixes_root_of_degree_le_one hconn hdeg hr1.le hfix
    · refine exists_breaksAllAuts_of_forall_degree_eq_two hconn (fun v ↦ ?_) hL
      have hv0 : G.degree v ≠ 0 := fun hv ↦ h0 ⟨v, hv⟩
      have hv1 : G.degree v ≠ 1 := fun hv ↦ h1 ⟨v, hv⟩
      have hv2 : G.degree v ≤ 2 := hdeg v
      lia

/-- Every connected locally finite graph `G` other than $K_2$ of maximum degree at most `2` admits
$3$-list small-distinguishing edge colourings. -/
theorem admitsSmallListDistinguishingEdgeLabeling_three_of_connected_degree_le_two
    {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    (hconn : G.Connected) (hnotK2 : ¬ IsK2Graph G) (hdeg : ∀ v : V, G.degree v ≤ 2) :
    AdmitsSmallListDistinguishingEdgeLabeling G 3 := by
  rw [admitsSmallListDistinguishingEdgeLabeling_iff]
  intro K L hL
  obtain ⟨c, hcL, hc_all⟩ :=
    exists_edgeFromLists_breaksAllAuts_of_connected_degree_le_two hconn hnotK2 hdeg hL
  refine ⟨c, hcL, breaksSmallAuts_iff.mpr fun φ hsmall ↦ hc_all φ ?_⟩
  rintro rfl
  exact not_isSmallAut_refl hsmall

/-- For every connected locally finite graph `G` other than $K_2$ of maximum degree at most `2`,
the small list distinguishing index satisfies $D'_{l,s}(G) \le 3$. -/
theorem smallListDistinguishingIndex_le_three_of_connected_degree_le_two
    {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    (hconn : G.Connected) (hnotK2 : ¬ IsK2Graph G) (hdeg : ∀ v : V, G.degree v ≤ 2) :
    smallListDistinguishingIndex G ≤ 3 :=
  smallListDistinguishingIndex_le_iff.mpr
    (admitsSmallListDistinguishingEdgeLabeling_three_of_connected_degree_le_two hconn hnotK2 hdeg)

end MainTheorems

end Papers.arxiv_2306_12178
