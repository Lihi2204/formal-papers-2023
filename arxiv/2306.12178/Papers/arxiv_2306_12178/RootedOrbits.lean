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

public import Papers.arxiv_2306_12178.ComponentGluing
public import Papers.arxiv_2306_12178.Defs
public import Papers.arxiv_2306_12178.ListCompression

import PaperLib.Combinatorics.SimpleGraph.MetricBall

/-!
# Rooted Automorphism Orbits and Bounded-Degree Rooted Colourings (`arXiv:2306.12178v1`)

Base-case rooted list edge colourings for connected graphs of maximum degree at most $2$ and
orbit-distance decomposition under $\mathrm{Aut}(G, r)$ for Jakub Kwaśny and Marcin Stawiski,
*Breaking small automorphisms by list colourings* (`arXiv:2306.12178v1`).

## Main declarations

- **Base-case rooted colourings and graph helpers** (`Papers.arxiv_2306_12178`):
  `exists_mem_of_two_le_encard`, `exists_mem_ne_of_two_le_encard`, `exists_pair_of_edge`,
  `exists_adj_dist_pred`, `isK2Graph_of_connected_forall_degree_eq_one`,
  `exists_rooted_coloring_of_degree_le_two`.
- **Rooted automorphism orbits and distance order** (`Papers.arxiv_2306_12178`):
  `Orbit`, `orb`, `orbitSet`, `mem_orbitSet_iff`, `orb_map_eq`, `orb_eq_orb_root_iff`, `orbitDist`,
  `orbitDist_orb`, `dist_eq_orbitDist`, `orbitDist_eq_zero_iff`, `orbitDist_pos_of_ne_root`,
  `finite_orbitSet`, `orbLt`, `orbLt_irrefl`, `orbLt_trans`, `ne_of_orbLt`,
  `orbLt_trichotomous`, `orbLt_of_orbitDist_lt`, `not_orbLt_root`, `exists_pred_orbLt`,
  `locallyFiniteOrbitComp`, `degree_orbitComponent_lt`, `autInduceOrbit`,
  `exists_small_orbit_component`.

## Source correspondence

- `main.tex` (`arXiv:2306.12178v1`):
  - Section 2 (`main.tex:75–90`, proof of `\label{lem:almost}`): base case $\Delta(G) \le 2$ and
    $\mathrm{Aut}(G, r)$-orbit decomposition by distance from $r$.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2306_12178

open SimpleGraph

/-! ### 1. List Selection, Shortest-Walk Predecessors, and $1$-Regular Connected Graphs -/

section Preliminaries

/-- Select an element from any set of extended cardinality at least `2`. -/
lemma exists_mem_of_two_le_encard {K : Type*} {S : Set K}
    (hS : (2 : ℕ∞) ≤ S.encard) : ∃ k : K, k ∈ S := by
  obtain ⟨f, hf⟩ := exists_embedding_fin_of_le_encard hS
  exact ⟨f 0, hf 0⟩

/-- Select an element from a set of extended cardinality at least `2` distinct from `bad`. -/
lemma exists_mem_ne_of_two_le_encard {K : Type*} {S : Set K}
    (hS : (2 : ℕ∞) ≤ S.encard) (bad : K) : ∃ k ∈ S, k ≠ bad := by
  obtain ⟨f, hf⟩ := exists_embedding_fin_of_le_encard hS
  by_cases h0 : f 0 = bad
  · refine ⟨f 1, hf 1, fun h1 ↦ ?_⟩
    exact absurd (f.injective (h1.trans h0.symm)) (by decide)
  · exact ⟨f 0, hf 0, h0⟩

/-- Decompose an edge `e : F.edgeSet` into an adjacent pair of endpoints. -/
lemma exists_pair_of_edge {W : Type*} {F : SimpleGraph W} (e : F.edgeSet) :
    ∃ (a b : W) (hab : F.Adj a b), e = ⟨s(a, b), hab⟩ := by
  rcases e with ⟨s, hs⟩
  induction s using Sym2.ind with
  | _ a b => exact ⟨a, b, hs, rfl⟩

private lemma eq_of_mem_of_card_le_two {α : Type*} {s : Finset α}
    (hs : s.card ≤ 2) {a b c : α} (ha : a ∈ s) (hb : b ∈ s) (hc : c ∈ s)
    (hab : a ≠ b) (hca : c ≠ a) : c = b := by
  classical
  by_contra hcb
  have hsub : ({c, a, b} : Finset α) ⊆ s := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  have hcard := Finset.card_le_card hsub
  have h3 : ({c, a, b} : Finset α).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hca, hcb]),
      Finset.card_insert_of_notMem (by simp [hab]), Finset.card_singleton]
  omega

/-- Every vertex at positive distance `n + 1` from `r` in a connected graph has an adjacent
predecessor at distance `n` from `r`. -/
lemma exists_adj_dist_pred {V : Type*} {G : SimpleGraph V}
    (hconn : G.Connected) (r v : V) {n : ℕ} (hv : G.dist r v = n + 1) :
    ∃ u : V, G.Adj u v ∧ G.dist r u = n := by
  obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist r v
  rw [hv] at hp
  have hnp : ¬ p.Nil := by
    intro hnil
    cases p with
    | nil => simp at hp
    | cons _ _ => cases hnil
  refine ⟨p.penultimate, p.adj_penultimate hnp, ?_⟩
  have hdl : p.dropLast.length = n := by
    have h1 := Walk.length_dropLast p
    omega
  have hle : G.dist r p.penultimate ≤ n := hdl ▸ G.dist_le p.dropLast
  have htri : G.dist r v ≤ G.dist r p.penultimate + G.dist p.penultimate v :=
    hconn.dist_triangle
  have hadj_dist : G.dist p.penultimate v = 1 :=
    dist_eq_one_iff_adj.mpr (p.adj_penultimate hnp)
  omega

/-- Every connected locally finite `1`-regular graph is isomorphic to `K₂`. -/
lemma isK2Graph_of_connected_forall_degree_eq_one {V : Type*} {G : SimpleGraph V}
    [G.LocallyFinite] (hconn : G.Connected) (r : V) (hall1 : ∀ v : V, G.degree v = 1) :
    IsK2Graph G := by
  obtain ⟨u, hu_eq⟩ := Finset.card_eq_one.mp (hall1 r)
  have hru : G.Adj r u :=
    (G.mem_neighborFinset r u).mp (hu_eq ▸ Finset.mem_singleton_self u)
  obtain ⟨z, hz_eq⟩ := Finset.card_eq_one.mp (hall1 u)
  have hzr : z = r := by
    have hmem : r ∈ G.neighborFinset u := (G.mem_neighborFinset u r).mpr hru.symm
    rw [hz_eq] at hmem
    exact (Finset.mem_singleton.mp hmem).symm
  rw [hzr] at hz_eq
  have hstep : ∀ {a b : V}, G.Adj a b → (a = r ∨ a = u) → (b = r ∨ b = u) := by
    intro a b hab ha
    rcases ha with ha | ha
    · rw [ha] at hab
      have hmem : b ∈ G.neighborFinset r := (G.mem_neighborFinset r b).mpr hab
      rw [hu_eq] at hmem
      exact Or.inr (Finset.mem_singleton.mp hmem)
    · rw [ha] at hab
      have hmem : b ∈ G.neighborFinset u := (G.mem_neighborFinset u b).mpr hab
      rw [hz_eq] at hmem
      exact Or.inl (Finset.mem_singleton.mp hmem)
  have hwalk : ∀ {a b : V} (p : G.Walk a b), (a = r ∨ a = u) → (b = r ∨ b = u) := by
    intro a b p
    induction p with
    | nil => exact id
    | cons hab q ih => exact fun ha ↦ ih (hstep hab ha)
  refine isK2Graph_iff_exists_two_adj.mpr ⟨r, u, hru, fun w ↦ ?_⟩
  obtain ⟨p⟩ := hconn r w
  exact hwalk p (Or.inl rfl)

end Preliminaries

/-! ### 2. Base Case: Connected Graphs of Maximum Degree at Most $2$ -/

section DegreeAtMostTwo

private lemma eq_of_fixesRoot_and_neighbors_of_degree_le_two {V : Type*} {G : SimpleGraph V}
    [G.LocallyFinite] (hconn : G.Connected) (hdeg2 : ∀ v : V, G.degree v ≤ 2)
    {r : V} {φ : G ≃g G} (hfix : FixesRoot G φ r)
    (hnbr : ∀ u : V, G.Adj r u → φ u = u) :
    ∀ v : V, φ v = v := by
  suffices h : ∀ (n : ℕ) (v : V), G.dist r v = n → φ v = v from fun v ↦ h (G.dist r v) v rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro v hv
    rcases n with _ | _ | m
    · rw [← hconn.dist_eq_zero_iff.mp hv]
      exact fixesRoot_iff.mp hfix
    · exact hnbr v (dist_eq_one_iff_adj.mp hv)
    · obtain ⟨u, huv, hdu⟩ := exists_adj_dist_pred hconn r v hv
      obtain ⟨w, hwu, hdw⟩ := exists_adj_dist_pred hconn r u hdu
      have hφu : φ u = u := ih (m + 1) (by omega) u hdu
      have hφw : φ w = w := ih m (by omega) w hdw
      have hwv : w ≠ v := fun heq ↦ by rw [heq, hv] at hdw; omega
      have hφvw : φ v ≠ w := fun heq ↦ hwv (φ.injective (hφw.trans heq.symm))
      have huφv : G.Adj u (φ v) := by
        have h1 : G.Adj (φ u) (φ v) := φ.map_adj_iff.mpr huv
        rwa [hφu] at h1
      exact eq_of_mem_of_card_le_two (hdeg2 u)
        ((G.mem_neighborFinset u w).mpr hwu.symm)
        ((G.mem_neighborFinset u v).mpr huv)
        ((G.mem_neighborFinset u (φ v)).mpr huφv)
        hwv hφvw

/-- Every connected locally finite graph of maximum degree at most `2` rooted at `r` admits an
edge colouring from any edge lists of extended cardinality at least `2` breaking all small
automorphisms fixing `r`. -/
lemma exists_rooted_coloring_of_degree_le_two {V K : Type*} {G : SimpleGraph V}
    [G.LocallyFinite] (hconn : G.Connected) (hdeg2 : ∀ v : V, G.degree v ≤ 2) (r : V)
    {L : G.edgeSet → Set K} (hL : ∀ e : G.edgeSet, (2 : ℕ∞) ≤ (L e).encard) :
    ∃ c : G.EdgeLabeling K, EdgeFromLists c L ∧ BreaksRootedSmallAuts c r := by
  classical
  choose c₀ hc₀ using fun e : G.edgeSet ↦ exists_mem_of_two_le_encard (hL e)
  let cBase : G.EdgeLabeling K := c₀
  by_cases hr1 : G.degree r ≤ 1
  · refine ⟨cBase, fun e ↦ hc₀ e, ?_⟩
    rw [breaksRootedSmallAuts_iff]
    intro φ hfix hsmall _
    have hnbr : ∀ u : V, G.Adj r u → φ u = u := by
      intro u hru
      have hrφu : G.Adj r (φ u) := by
        have h1 : G.Adj (φ r) (φ u) := φ.map_adj_iff.mpr hru
        rwa [fixesRoot_iff.mp hfix] at h1
      have hcard : (G.neighborFinset r).card ≤ 1 := hr1
      exact Finset.card_le_one.mp hcard
        (φ u) ((G.mem_neighborFinset r (φ u)).mpr hrφu)
        u ((G.mem_neighborFinset r u).mpr hru)
    have hid : φ = Iso.refl := by
      ext v
      exact eq_of_fixesRoot_and_neighbors_of_degree_le_two hconn hdeg2 hfix hnbr v
    subst hid
    exact not_isSmallAut_refl hsmall
  · have hr2 : (G.neighborFinset r).card = 2 := by
      have hle : G.degree r ≤ 2 := hdeg2 r
      change G.degree r = 2
      omega
    obtain ⟨u₁, u₂, hu12, hfin_eq⟩ := Finset.card_eq_two.mp hr2
    have hru₁ : G.Adj r u₁ := (G.mem_neighborFinset r u₁).mp (by simp [hfin_eq])
    have hru₂ : G.Adj r u₂ := (G.mem_neighborFinset r u₂).mp (by simp [hfin_eq])
    let e₁ : G.edgeSet := ⟨s(r, u₁), hru₁⟩
    let e₂ : G.edgeSet := ⟨s(r, u₂), hru₂⟩
    have he12 : e₁ ≠ e₂ := by
      intro heq
      rcases Sym2.eq_iff.mp (congrArg Subtype.val heq) with ⟨-, h⟩ | ⟨-, h2⟩
      · exact hu12 h
      · exact hru₁.ne h2.symm
    obtain ⟨k₁, hk₁⟩ := exists_mem_of_two_le_encard (hL e₁)
    obtain ⟨k₂, hk₂, hk21⟩ := exists_mem_ne_of_two_le_encard (hL e₂) k₁
    let c : G.EdgeLabeling K :=
      fun e ↦ if e = e₁ then k₁ else if e = e₂ then k₂ else cBase e
    have hcL : EdgeFromLists c L := by
      rw [edgeFromLists_iff]
      intro e
      by_cases h1 : e = e₁
      · rw [h1]
        simpa [c] using hk₁
      · by_cases h2 : e = e₂
        · rw [h2]
          simpa [c, he12.symm] using hk₂
        · simpa [c, h1, h2] using hc₀ e
    refine ⟨c, hcL, ?_⟩
    rw [breaksRootedSmallAuts_iff]
    intro φ hfix hsmall
    rw [edgeBreaks_iff]
    intro hpres
    have hmap_mem {u : V} (hru : G.Adj r u) : φ u = u₁ ∨ φ u = u₂ := by
      have hm : φ u ∈ ({u₁, u₂} : Finset V) := by
        rw [← hfin_eq, G.mem_neighborFinset]
        have h1 : G.Adj (φ r) (φ u) := φ.map_adj_iff.mpr hru
        rwa [fixesRoot_iff.mp hfix] at h1
      simpa only [Finset.mem_insert, Finset.mem_singleton] using hm
    have hφu₁ : φ u₁ = u₁ := by
      rcases hmap_mem hru₁ with h | h
      · exact h
      · exfalso
        have hmap : φ.mapEdgeSet e₁ = e₂ := by
          ext1
          change s(φ r, φ u₁) = s(r, u₂)
          rw [fixesRoot_iff.mp hfix, h]
        have hcol : c (φ.mapEdgeSet e₁) = c e₁ := edgePreserves_iff.mp hpres e₁
        rw [hmap] at hcol
        have hc1 : c e₁ = k₁ := by simp [c]
        have hc2 : c e₂ = k₂ := by simp [c, he12.symm]
        exact hk21 (hc2.symm.trans (hcol.trans hc1))
    have hnbr : ∀ u : V, G.Adj r u → φ u = u := by
      intro u hru
      have humem : u ∈ ({u₁, u₂} : Finset V) := by rwa [← hfin_eq, G.mem_neighborFinset]
      simp only [Finset.mem_insert, Finset.mem_singleton] at humem
      rcases humem with hu1 | hu2
      · rw [hu1]
        exact hφu₁
      · rw [hu2]
        rcases hmap_mem hru₂ with h | h
        · exact absurd (φ.injective (h.trans hφu₁.symm)) hu12.symm
        · exact h
    have hid : φ = Iso.refl := by
      ext v
      exact eq_of_fixesRoot_and_neighbors_of_degree_le_two hconn hdeg2 hfix hnbr v
    subst hid
    exact not_isSmallAut_refl hsmall

end DegreeAtMostTwo

/-! ### 3. Rooted-Automorphism Orbits, Orbit Distance, and Distance-Monotone Order -/

section RootedOrbits

variable {V : Type*}

/-- The equivalence relation on `V` induced by automorphisms of `G` fixing `r`. -/
def rootedOrbitRel (G : SimpleGraph V) (r : V) (x y : V) : Prop :=
  ∃ φ : G ≃g G, FixesRoot G φ r ∧ φ x = y

/-- The setoid on `V` whose quotient is the set of `Aut(G, r)`-orbits. -/
def rootedOrbitSetoid (G : SimpleGraph V) (r : V) : Setoid V where
  r := rootedOrbitRel G r
  iseqv := {
    refl x := ⟨Iso.refl, fixesRoot_refl r, rfl⟩
    symm := by
      rintro x y ⟨φ, hφ, hx⟩
      exact ⟨φ.symm, hφ.symm, by rw [← hx, φ.symm_apply_apply]⟩
    trans := by
      rintro x y z ⟨φ, hφ, hx⟩ ⟨ψ, hψ, hy⟩
      exact ⟨φ.trans ψ, hφ.trans hψ, by simp [← hy, ← hx]⟩
  }

/-- The type of orbits of `V` under automorphisms of `G` fixing `r`. -/
abbrev Orbit (G : SimpleGraph V) (r : V) : Type _ :=
  Quotient (rootedOrbitSetoid G r)

/-- The `Aut(G, r)`-orbit containing `x`. -/
def orb (G : SimpleGraph V) (r : V) (x : V) : Orbit G r :=
  Quotient.mk (rootedOrbitSetoid G r) x

/-- The underlying vertex set of an `Aut(G, r)`-orbit `A`. -/
def orbitSet {G : SimpleGraph V} {r : V} (A : Orbit G r) : Set V :=
  {x : V | orb G r x = A}

/-- Membership characterization for `orbitSet A`. -/
@[simp]
lemma mem_orbitSet_iff {G : SimpleGraph V} {r : V} {A : Orbit G r} {x : V} :
    x ∈ orbitSet A ↔ orb G r x = A := Iff.rfl

/-- Every automorphism fixing `r` preserves `Aut(G, r)`-orbits. -/
lemma orb_map_eq {G : SimpleGraph V} {r : V} {φ : G ≃g G}
    (hφ : FixesRoot G φ r) (x : V) : orb G r (φ x) = orb G r x :=
  (Quotient.sound (s := rootedOrbitSetoid G r)
    (show rootedOrbitRel G r x (φ x) from ⟨φ, hφ, rfl⟩)).symm

/-- The orbit of `x` equals the root orbit `orb G r r` if and only if `x = r`. -/
lemma orb_eq_orb_root_iff {G : SimpleGraph V} {r x : V} :
    orb G r x = orb G r r ↔ x = r := by
  constructor
  · intro h
    have hex : rootedOrbitRel G r x r := Quotient.exact h
    obtain ⟨φ, hφ, hφx⟩ := hex
    exact φ.injective (hφx.trans (fixesRoot_iff.mp hφ).symm)
  · rintro rfl
    rfl

/-- The common graph distance from `r` to every vertex in an `Aut(G, r)`-orbit. -/
noncomputable def orbitDist (G : SimpleGraph V) (r : V) : Orbit G r → ℕ :=
  Quotient.lift (fun x ↦ G.dist r x) fun x y ⟨φ, hφ, hxy⟩ ↦ by
    have hd := φ.dist_eq r x
    rw [fixesRoot_iff.mp hφ, hxy] at hd
    exact hd.symm

/-- Evaluating `orbitDist` on `orb G r x` gives `G.dist r x`. -/
@[simp]
lemma orbitDist_orb (G : SimpleGraph V) (r x : V) :
    orbitDist G r (orb G r x) = G.dist r x := rfl

/-- Every vertex in an `Aut(G, r)`-orbit `A` has distance `orbitDist G r A` from `r`. -/
lemma dist_eq_orbitDist {G : SimpleGraph V} {r : V} {A : Orbit G r} {x : V}
    (hx : x ∈ orbitSet A) : G.dist r x = orbitDist G r A := by
  rw [← mem_orbitSet_iff.mp hx, orbitDist_orb]

/-- In a connected graph, an `Aut(G, r)`-orbit has distance `0` if and only if it is the root
orbit. -/
lemma orbitDist_eq_zero_iff {G : SimpleGraph V} (hconn : G.Connected) {r : V}
    {A : Orbit G r} : orbitDist G r A = 0 ↔ A = orb G r r := by
  obtain ⟨x, rfl⟩ := Quotient.exists_rep A
  change G.dist r x = 0 ↔ orb G r x = orb G r r
  rw [hconn.dist_eq_zero_iff, eq_comm, orb_eq_orb_root_iff]

/-- In a connected graph, every non-root `Aut(G, r)`-orbit has positive distance from `r`. -/
lemma orbitDist_pos_of_ne_root {G : SimpleGraph V} (hconn : G.Connected) {r : V}
    {A : Orbit G r} (hA : A ≠ orb G r r) : 0 < orbitDist G r A :=
  Nat.pos_of_ne_zero fun h0 ↦ hA ((orbitDist_eq_zero_iff hconn).mp h0)

/-- In a connected locally finite graph, every `Aut(G, r)`-orbit is finite. -/
lemma finite_orbitSet {G : SimpleGraph V} [G.LocallyFinite]
    (hconn : G.Connected) {r : V} (A : Orbit G r) : (orbitSet A).Finite := by
  refine (G.finite_metricSphere r (orbitDist G r A)).subset fun x hx ↦ ?_
  rw [G.mem_metricSphere_iff, ← (hconn r x).coe_dist_eq_edist, dist_eq_orbitDist hx]

/-- Distance-monotone strict total order on `Aut(G, r)`-orbits. -/
def orbLt {G : SimpleGraph V} {r : V} (A B : Orbit G r) : Prop :=
  Prod.Lex (· < ·) WellOrderingRel (orbitDist G r A, A) (orbitDist G r B, B)

private lemma orbLt_iff {G : SimpleGraph V} {r : V} {A B : Orbit G r} :
    orbLt A B ↔
      orbitDist G r A < orbitDist G r B ∨
        (orbitDist G r A = orbitDist G r B ∧ WellOrderingRel A B) :=
  Prod.lex_iff

/-- Irreflexivity of `orbLt`. -/
lemma orbLt_irrefl {G : SimpleGraph V} {r : V} (A : Orbit G r) : ¬ orbLt A A := by
  rw [orbLt_iff]
  rintro (hlt | ⟨-, hwo⟩)
  · exact Nat.lt_irrefl _ hlt
  · exact irrefl A hwo

/-- Transitivity of `orbLt`. -/
lemma orbLt_trans {G : SimpleGraph V} {r : V} {A B C : Orbit G r}
    (hAB : orbLt A B) (hBC : orbLt B C) : orbLt A C := by
  rw [orbLt_iff] at hAB hBC ⊢
  rcases hAB with hlt1 | ⟨heq1, hwo1⟩ <;> rcases hBC with hlt2 | ⟨heq2, hwo2⟩
  · exact Or.inl (Nat.lt_trans hlt1 hlt2)
  · exact Or.inl (heq2 ▸ hlt1)
  · exact Or.inl (heq1.symm ▸ hlt2)
  · exact Or.inr ⟨heq1.trans heq2, _root_.trans hwo1 hwo2⟩

/-- Distinctness of `orbLt`-comparable orbits. -/
lemma ne_of_orbLt {G : SimpleGraph V} {r : V} {A B : Orbit G r}
    (h : orbLt A B) : A ≠ B := by
  rintro rfl
  exact orbLt_irrefl A h

/-- Trichotomy of `orbLt`. -/
lemma orbLt_trichotomous {G : SimpleGraph V} {r : V} (A B : Orbit G r) :
    orbLt A B ∨ A = B ∨ orbLt B A := by
  rcases lt_trichotomy (orbitDist G r A) (orbitDist G r B) with hlt | heq | hgt
  · exact Or.inl (orbLt_iff.mpr (Or.inl hlt))
  · rcases trichotomous_of WellOrderingRel A B with h1 | rfl | h2
    · exact Or.inl (orbLt_iff.mpr (Or.inr ⟨heq, h1⟩))
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (orbLt_iff.mpr (Or.inr ⟨heq.symm, h2⟩)))
  · exact Or.inr (Or.inr (orbLt_iff.mpr (Or.inl hgt)))

/-- Strict distance inequality implies `orbLt`. -/
lemma orbLt_of_orbitDist_lt {G : SimpleGraph V} {r : V} {A B : Orbit G r}
    (h : orbitDist G r A < orbitDist G r B) : orbLt A B :=
  orbLt_iff.mpr (Or.inl h)

private lemma orbitDist_le_of_orbLt {G : SimpleGraph V} {r : V} {A B : Orbit G r}
    (h : orbLt A B) : orbitDist G r A ≤ orbitDist G r B := by
  rcases orbLt_iff.mp h with hlt | ⟨heq, -⟩
  · exact Nat.le_of_lt hlt
  · exact Nat.le_of_eq heq

/-- No orbit precedes the root orbit `orb G r r` in `orbLt`. -/
lemma not_orbLt_root {G : SimpleGraph V} (hconn : G.Connected) {r : V}
    (B : Orbit G r) : ¬ orbLt B (orb G r r) := by
  intro hlt
  have hle : orbitDist G r B ≤ 0 := by simpa using orbitDist_le_of_orbLt hlt
  exact ne_of_orbLt hlt ((orbitDist_eq_zero_iff hconn).mp (Nat.eq_zero_of_le_zero hle))

/-- Every vertex `x` in a non-root orbit `A` has a neighbour `p` whose orbit strictly precedes
`A` in `orbLt`. -/
lemma exists_pred_orbLt {G : SimpleGraph V} (hconn : G.Connected) {r : V}
    {A : Orbit G r} (hA : A ≠ orb G r r) {x : V} (hx : x ∈ orbitSet A) :
    ∃ p : V, G.Adj x p ∧ orbLt (orb G r p) A := by
  have hpos : 0 < orbitDist G r A := orbitDist_pos_of_ne_root hconn hA
  have hdx : G.dist r x = (orbitDist G r A - 1) + 1 := by
    rw [dist_eq_orbitDist hx]
    omega
  obtain ⟨p, hpx, hdp⟩ := exists_adj_dist_pred hconn r x hdx
  refine ⟨p, hpx.symm, orbLt_of_orbitDist_lt ?_⟩
  rw [orbitDist_orb, hdp]
  omega

/-- Local finiteness of any connected component of `G.induce (orbitSet A)`. -/
@[instance_reducible]
noncomputable def locallyFiniteOrbitComp {G : SimpleGraph V} [G.LocallyFinite]
    {r : V} {A : Orbit G r} (H : (G.induce (orbitSet A)).ConnectedComponent) :
    H.toSimpleGraph.LocallyFinite :=
  @locallyFiniteConnectedComponent _ (G.induce (orbitSet A))
    (locallyFiniteInduce (orbitSet A)) H

/-- Every vertex in a connected component `H` of a non-root orbit has strictly smaller degree in
`H.toSimpleGraph` than in `G`. -/
lemma degree_orbitComponent_lt {G : SimpleGraph V} [G.LocallyFinite]
    (hconn : G.Connected) {r : V} {A : Orbit G r} (hA : A ≠ orb G r r)
    (H : (G.induce (orbitSet A)).ConnectedComponent) [H.toSimpleGraph.LocallyFinite]
    (y : H) : H.toSimpleGraph.degree y + 1 ≤ G.degree y.1.1 := by
  classical
  obtain ⟨p, hyp, hpLt⟩ := exists_pred_orbLt hconn hA y.1.2
  have hp_notMem : p ∉ orbitSet A := fun hpA ↦
    ne_of_orbLt hpLt (mem_orbitSet_iff.mp hpA)
  let emb : H ↪ V := ⟨fun z ↦ z.1.1, fun a b hab ↦ Subtype.ext (Subtype.ext hab)⟩
  let S : Finset V := (H.toSimpleGraph.neighborFinset y).map emb
  have hpS : p ∉ S := by
    intro hmem
    obtain ⟨z, -, hzeq⟩ := Finset.mem_map.mp hmem
    exact hp_notMem (hzeq ▸ z.1.2)
  have hsub : insert p S ⊆ G.neighborFinset y.1.1 := by
    intro w hw
    simp only [Finset.mem_insert, S, Finset.mem_map] at hw
    rcases hw with hwp | ⟨z, hz, rfl⟩
    · rw [hwp]
      exact (G.mem_neighborFinset y.1.1 p).mpr hyp
    · exact (G.mem_neighborFinset y.1.1 z.1.1).mpr
        ((H.toSimpleGraph.mem_neighborFinset y z).mp hz)
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem hpS, Finset.card_map,
    SimpleGraph.card_neighborFinset_eq_degree,
    SimpleGraph.card_neighborFinset_eq_degree] at hcard
  exact Nat.add_comm 1 _ ▸ hcard

/-- Restriction of a root-fixing automorphism `φ` of `G` to the induced subgraph on `orbitSet A`. -/
def autInduceOrbit {G : SimpleGraph V} {r : V} (φ : G ≃g G)
    (hfix : FixesRoot G φ r) (A : Orbit G r) :
    G.induce (orbitSet A) ≃g G.induce (orbitSet A) where
  toFun u := ⟨φ u.1, (orb_map_eq hfix u.1).trans u.2⟩
  invFun u := ⟨φ.symm u.1, (orb_map_eq hfix.symm u.1).trans u.2⟩
  left_inv u := Subtype.ext (φ.left_inv u.1)
  right_inv u := Subtype.ext (φ.right_inv u.1)
  map_rel_iff' := φ.map_adj_iff

/-- Every small automorphism `φ` of `G` fixing `r` restricts to a small automorphism on a
setwise-fixed connected component `H` of some non-root orbit `A`. -/
lemma exists_small_orbit_component {G : SimpleGraph V} {r : V} {φ : G ≃g G}
    (hfix : FixesRoot G φ r) (hsmall : IsSmallAut G φ) :
    ∃ (A : Orbit G r) (H : (G.induce (orbitSet A)).ConnectedComponent)
      (hH : (autInduceOrbit φ hfix A).connectedComponentEquiv H = H),
      A ≠ orb G r r ∧ IsSmallAut H.toSimpleGraph (autRestrict H (autInduceOrbit φ hfix A) hH) := by
  obtain ⟨w, hw⟩ := isSmallAut_iff.mp hsmall
  let A : Orbit G r := orb G r w
  have hA : A ≠ orb G r r := by
    intro hAr
    have hwr : w = r := orb_eq_orb_root_iff.mp hAr
    rw [hwr] at hw
    exact hw.ne (fixesRoot_iff.mp hfix).symm
  have hsmallA : IsSmallAut (G.induce (orbitSet A)) (autInduceOrbit φ hfix A) :=
    isSmallAut_iff.mpr ⟨⟨w, rfl⟩, hw⟩
  obtain ⟨H, hH, hsmallH⟩ := hsmallA.exists_connectedComponent_fixes_and_isSmallAut
  exact ⟨A, H, hH, hA, hsmallH⟩

end RootedOrbits

end Papers.arxiv_2306_12178
