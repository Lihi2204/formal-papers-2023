module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rian Febrian Umbara, A. N. M. Salman,
   Pritta Etriana Putri, "The Rainbow Connection Number of The Commuting Graph of a Finite
   Nonabelian Group", arXiv:2311.10308v1, https://arxiv.org/abs/2311.10308v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_10308.Defs

/-!
# Commuting Graphs with Rainbow Connection Number at Most 3 and at Least 4

This module formalizes Theorems 3.1, 3.2, 3.6, and Corollary 3.7 (Corollary 2) from Section 3 of
R. F. Umbara, A. N. M. Salman,
and P. E. Putri, *"The Rainbow Connection Number of The Commuting Graph of a Finite Non-abelian
Group"* (`arXiv:2311.10308v1`).

## Main declarations (in `namespace Papers.arxiv_2311_10308`)

* `isKRainbowConnected_fullCommutingGraph_three_of_nontrivial_center`,
  `rainbowConnectionNumber_fullCommutingGraph_le_three_of_nontrivial_center`:
  if `Γ` has a nontrivial center, then `CG(Γ)` is 3-rainbow-connected and `rc(CG(Γ)) ≤ 3`
  (`main.tex:139`).
* `isKRainbowConnected_fullCommutingGraph_max_three`,
  `rainbowConnectionNumber_fullCommutingGraph_le_max_three`,
  `rainbowConnectionNumber_fullCommutingGraph_le_max_three_orderTwo`:
  for any finite group `Γ`, `CG(Γ)` is `max 3 t`-rainbow-connected where `t` is the number of
  isolated involutions (equivalently, maximal abelian subgroups of order 2)
  (`main.tex:141-173, 324-337`).
* `thm3_rainbowConnectionNumber_le_three_iff`: Theorem 3.1 (`\label{Thm:3}`, `main.tex:135-137`),
  characterizing finite groups with `rc(CG(Γ)) ≤ 3`.
* `thm4_rainbowConnectionNumber_eq_two`: Theorem 3.2 (`\label{Thm:4}`, `main.tex:179-191`),
  showing `rc(CG(Γ)) = 2` for finite nonabelian `Γ` with `|𝒞| ≤ 2 ^ |Z(Γ)|`.
* `thm4_ncard_maximalAbelianSubgroups_gt_of_eq_three`: remark following Theorem 3.2
  (`main.tex:202`).
* `thm7_rainbowConnectionNumber_eq_of_four_le`: Theorem 3.6 (`\label{Thm:7}`, `main.tex:319-340`),
  characterizing `rc(CG(Γ)) = t` for `t ≥ 4`.
* `cor2_rainbowConnectionNumber_eq_iff_isolatedInvolutions`,
  `cor2_four_le_rainbowConnectionNumber_imp`, `cor2_rainbowConnectionNumber_lt_four_imp`:
  Corollary 3.7 and its immediate consequences (`main.tex:344-348`).
-/

public section

namespace Papers.arxiv_2311_10308

open SimpleGraph

variable {Γ : Type*}

/-! ### 1. Helper Lemmas on Graph Parity and Length-3 Rainbow Walks -/

/-- A 3-edge walk `u - a - b - v` is rainbow under `c` if its three edge colors are pairwise
distinct. -/
private theorem isRainbow_three_step {V α : Type*} {G : SimpleGraph V} {u a b v : V}
    (h₁ : G.Adj u a) (h₂ : G.Adj a b) (h₃ : G.Adj b v) {c : G.EdgeLabeling α}
    (h₁₂ : c ⟨s(u, a), h₁⟩ ≠ c ⟨s(a, b), h₂⟩)
    (h₁₃ : c ⟨s(u, a), h₁⟩ ≠ c ⟨s(b, v), h₃⟩)
    (h₂₃ : c ⟨s(a, b), h₂⟩ ≠ c ⟨s(b, v), h₃⟩) :
    (Walk.cons h₁ (Walk.cons h₂ h₃.toWalk)).IsRainbow c := by
  rw [Walk.isRainbow_cons, Walk.isRainbow_cons_toWalk_iff]
  refine ⟨?_, h₂₃⟩
  simp only [Walk.edgeList_cons, Walk.edgeList_nil, List.map_cons, List.map_nil,
    List.mem_cons, List.not_mem_nil, or_false, not_or]
  exact ⟨h₁₂, h₁₃⟩

/-- Any walk between distinct vertices decomposes as a first step followed by a suffix walk. -/
private theorem walk_exists_cons_of_ne {W : Type*} {H : SimpleGraph W} {u v : W}
    (huv : u ≠ v) (p : H.Walk u v) :
    ∃ (y : W) (h : H.Adj u y) (q : H.Walk y v), p = Walk.cons h q := by
  cases p with
  | nil => exact (huv rfl).elim
  | cons h q => exact ⟨_, h, q, rfl⟩

/-- In any simple graph `H` with minimum degree at least 1, there is a `Fin 2`-coloring of vertices
such that every vertex has at least one neighbor of the opposite color. -/
private theorem exists_adj_ne_parity {W : Type*} {H : SimpleGraph W}
    (hdeg : ∀ x : W, ∃ y : W, H.Adj x y) :
    ∃ parity : W → Fin 2, ∀ x : W, ∃ y : W, H.Adj x y ∧ parity y ≠ parity x := by
  choose rep hrep using fun c : H.ConnectedComponent ↦ c.exists_rep
  let root : W → W := fun x ↦ rep (H.connectedComponentMk x)
  have hroot_reach : ∀ x : W, H.Reachable (root x) x := fun x ↦
    ConnectedComponent.exact (hrep (H.connectedComponentMk x))
  have hroot_adj : ∀ {x y : W}, H.Adj x y → root y = root x := fun hxy ↦
    congrArg rep (ConnectedComponent.sound hxy.symm.reachable)
  refine ⟨fun x ↦ ⟨H.dist (root x) x % 2, Nat.mod_lt _ (by decide)⟩, fun x ↦ ?_⟩
  by_cases hxr : x = root x
  · obtain ⟨y, hxy⟩ := hdeg x
    refine ⟨y, hxy, ?_⟩
    have hry : root y = x := (hroot_adj hxy).trans hxr.symm
    have hdx : H.dist (root x) x = 0 := by rw [← hxr, SimpleGraph.dist_self]
    have hdy : H.dist (root y) y = 1 := by
      rw [hry]
      exact SimpleGraph.dist_eq_one_iff_adj.mpr hxy
    intro heq
    have hval := congrArg Fin.val heq
    simp only [hdx, hdy] at hval
    omega
  · obtain ⟨p, hp⟩ := (hroot_reach x).exists_walk_length_eq_dist
    obtain ⟨y, hxy, q, hrev⟩ := walk_exists_cons_of_ne hxr p.reverse
    refine ⟨y, hxy, ?_⟩
    have hry : root y = root x := hroot_adj hxy
    have hlen_rev : p.length = q.length + 1 := by
      have := congrArg Walk.length hrev
      simpa [Walk.length_reverse] using this
    have hdy_le : H.dist (root x) y ≤ q.length := by
      simpa [Walk.length_reverse] using H.dist_le q.reverse
    have hrx_y : H.Reachable (root x) y := hry ▸ hroot_reach y
    obtain ⟨qy, hqy⟩ := hrx_y.exists_walk_length_eq_dist
    have hdx_le : H.dist (root x) x ≤ H.dist (root x) y + 1 := by
      have hstep : H.dist (root x) x ≤ (qy.concat hxy.symm).length := H.dist_le _
      simpa [hqy] using hstep
    have hdist : H.dist (root x) x = H.dist (root x) y + 1 := by omega
    intro heq
    have hval := congrArg Fin.val heq
    simp only [hry, hdist] at hval
    omega

/-- A subgroup `H` is nontrivial if and only if `H ≠ ⊥`. -/
private theorem nontrivial_subgroup_iff_ne_bot [Group Γ] {H : Subgroup Γ} :
    Nontrivial H ↔ H ≠ ⊥ := by
  rw [nontrivial_iff_exists_ne (1 : H)]
  constructor
  · rintro ⟨⟨x, hx⟩, hne⟩ hbot
    rw [hbot, Subgroup.mem_bot] at hx
    exact hne (Subtype.ext hx)
  · intro hne
    by_contra hall
    push Not at hall
    apply hne
    ext x
    simp only [Subgroup.mem_bot]
    refine ⟨fun hx ↦ congrArg Subtype.val (hall ⟨x, hx⟩), ?_⟩
    rintro rfl
    exact H.one_mem

/-! ### 2. Theorem 3.1: Nontrivial Center and General `max 3 t` Coloring -/

section Group

variable [Group Γ]

/-- Theorem 3.1, nontrivial center case (`main.tex:139`): If `Γ` has a nontrivial center, then
`CG(Γ)` is 3-rainbow-connected. -/
theorem isKRainbowConnected_fullCommutingGraph_three_of_nontrivial_center
    (hZ : Nontrivial (Subgroup.center Γ)) :
    (fullCommutingGraph Γ).IsKRainbowConnected 3 := by
  classical
  obtain ⟨⟨z₁, hz₁⟩, ⟨z₂, hz₂⟩, hz12'⟩ := hZ.exists_pair_ne
  have hz12 : z₁ ≠ z₂ := fun h ↦ hz12' (Subtype.ext h)
  rw [isKRainbowConnected_iff_exists_sym2 (by decide : 0 < 3)]
  let c₀ : Sym2 Γ → Fin 3 := fun e ↦
    if e = s(z₁, z₂) then (2 : Fin 3)
    else if ∃ x ∉ Subgroup.center Γ, e = s(x, z₂) then (1 : Fin 3)
    else (0 : Fin 3)
  have hc_z12 : c₀ s(z₁, z₂) = 2 := by simp only [c₀, ↓reduceIte]
  have hc_xz1 : ∀ {x : Γ}, x ∉ Subgroup.center Γ → c₀ s(x, z₁) = 0 := by
    intro x hx
    have hne1 : s(x, z₁) ≠ s(z₁, z₂) := by
      intro heq
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨rfl, _⟩ | ⟨rfl, _⟩
      · exact hx hz₁
      · exact hx hz₂
    have hne2 : ¬ ∃ w ∉ Subgroup.center Γ, s(x, z₁) = s(w, z₂) := by
      rintro ⟨w, _, heq⟩
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨_, h12⟩ | ⟨rfl, rfl⟩
      · exact hz12 h12
      · exact hx hz₂
    simp only [c₀, hne1, hne2, ↓reduceIte]
  have hc_z2y : ∀ {y : Γ}, y ∉ Subgroup.center Γ → c₀ s(z₂, y) = 1 := by
    intro y hy
    have hne1 : s(z₂, y) ≠ s(z₁, z₂) := by
      intro heq
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨_, rfl⟩ | ⟨_, rfl⟩
      · exact hy hz₂
      · exact hy hz₁
    have hex2 : ∃ w ∉ Subgroup.center Γ, s(z₂, y) = s(w, z₂) :=
      ⟨y, hy, Sym2.eq_swap⟩
    simp only [c₀, hne1, hex2, ↓reduceIte]
  refine ⟨c₀, isRainbowConnectedColoring_iff.mpr fun {u v} huv ↦ ?_⟩
  by_cases hadj : (fullCommutingGraph Γ).Adj u v
  · exact ⟨hadj.toWalk, Walk.isRainbow_toWalk hadj _⟩
  · have hnc : ¬ Commute u v := fun hc ↦ hadj (fullCommutingGraph_adj.mpr ⟨huv, hc⟩)
    have huZ : u ∉ Subgroup.center Γ := fun hu ↦
      hnc (Subgroup.mem_center_iff.mp hu v).symm
    have hvZ : v ∉ Subgroup.center Γ := fun hv ↦
      hnc (Subgroup.mem_center_iff.mp hv u)
    have huz1 : u ≠ z₁ := fun h ↦ huZ (h ▸ hz₁)
    have hvz2 : v ≠ z₂ := fun h ↦ hvZ (h ▸ hz₂)
    have h₁ : (fullCommutingGraph Γ).Adj u z₁ :=
      fullCommutingGraph_adj_of_mem_center hz₁ huz1
    have h₂ : (fullCommutingGraph Γ).Adj z₁ z₂ :=
      fullCommutingGraph_adj_of_mem_center hz₂ hz12
    have h₃ : (fullCommutingGraph Γ).Adj z₂ v :=
      (fullCommutingGraph_adj_of_mem_center hz₂ hvz2).symm
    refine ⟨Walk.cons h₁ (Walk.cons h₂ h₃.toWalk), isRainbow_three_step h₁ h₂ h₃ ?_ ?_ ?_⟩
    · simp [EdgeLabeling.ofSym2_apply, hc_xz1 huZ, hc_z12]
    · simp [EdgeLabeling.ofSym2_apply, hc_xz1 huZ, hc_z2y hvZ]
    · simp [EdgeLabeling.ofSym2_apply, hc_z12, hc_z2y hvZ]

/-- Theorem 3.1, nontrivial center case (`main.tex:139`): If `Γ` has a nontrivial center, then
`rc(CG(Γ)) ≤ 3`. -/
theorem rainbowConnectionNumber_fullCommutingGraph_le_three_of_nontrivial_center
    (hZ : Nontrivial (Subgroup.center Γ)) :
    (fullCommutingGraph Γ).rainbowConnectionNumber ≤ 3 :=
  (isKRainbowConnected_fullCommutingGraph_three_of_nontrivial_center hZ).rainbowConnectionNumber_le

/-- General upper bound (`main.tex:141-173, 324-337`): For any finite group `Γ`, letting `t` be the
number of isolated involutions of `Γ`, `CG(Γ)` is `(max 3 t)`-rainbow-connected. -/
theorem isKRainbowConnected_fullCommutingGraph_max_three [Finite Γ] :
    (fullCommutingGraph Γ).IsKRainbowConnected (max 3 (isolatedInvolutions Γ).ncard) := by
  classical
  let I : Set Γ := isolatedInvolutions Γ
  let C : Set Γ := {x : Γ | x ≠ 1 ∧ x ∉ I}
  let k : ℕ := max 3 I.ncard
  have hk3 : 3 ≤ k := le_max_left 3 I.ncard
  have hkt : I.ncard ≤ k := le_max_right 3 I.ncard
  have hC_deg : ∀ x : C, ∃ y : C, (subsetCommutingGraph Γ C).Adj x y := by
    rintro ⟨x, hx1, hxI⟩
    have hxnot : ¬ ((fullCommutingGraph Γ).Adj x 1 ∧
        ∀ y : Γ, (fullCommutingGraph Γ).Adj x y → y = 1) := by
      rw [unique_adj_one_fullCommutingGraph_iff_isIsolatedInvolution]
      exact mem_isolatedInvolutions_iff.not.mp hxI
    have hxadj1 : (fullCommutingGraph Γ).Adj x 1 := fullCommutingGraph_adj_one hx1
    have hex : ∃ y : Γ, (fullCommutingGraph Γ).Adj x y ∧ y ≠ 1 := by
      by_contra hall
      push Not at hall
      exact hxnot ⟨hxadj1, hall⟩
    obtain ⟨y, hxy, hy1⟩ := hex
    have hyI : y ∉ I := by
      intro hyI'
      have hyiso : IsIsolatedInvolution y := mem_isolatedInvolutions_iff.mp hyI'
      exact hx1 (hyiso.fullCommutingGraph_adj_iff_eq_one.mp hxy.symm)
    refine ⟨⟨y, hy1, hyI⟩, ?_⟩
    rw [subsetCommutingGraph_adj]
    exact ⟨fun h ↦ (fullCommutingGraph_adj.mp hxy).1 (congrArg Subtype.val h),
      (fullCommutingGraph_adj.mp hxy).2⟩
  obtain ⟨parity, hparity⟩ := exists_adj_ne_parity hC_deg
  have : Fintype I := Fintype.ofFinite I
  have hcardI : Fintype.card I ≤ k := by
    have hnc : I.ncard = Fintype.card I := by
      rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
    omega
  let idx : I ↪ Fin k :=
    (Fintype.equivFin I).toEmbedding.trans (Fin.castLEEmb hcardI)
  rw [isKRainbowConnected_iff_exists_sym2 (by omega : 0 < k)]
  let c₀ : Sym2 Γ → Fin k := fun e ↦
    if hI : ∃ a : I, e = s(1, a.1) then idx hI.choose
    else if hC : ∃ x : C, e = s(1, x.1) then ⟨(parity hC.choose).1, by omega⟩
    else ⟨2, by omega⟩
  have hne1_of_I : ∀ {a : Γ}, a ∈ I → a ≠ 1 := fun ha ↦
    (isIsolatedInvolution_iff.mp (mem_isolatedInvolutions_iff.mp ha)).1.ne_one
  have hc_I : ∀ {a : Γ} (ha : a ∈ I), c₀ s(1, a) = idx ⟨a, ha⟩ := by
    intro a ha
    have hex : ∃ b : I, s(1, a) = s(1, b.1) := ⟨⟨a, ha⟩, rfl⟩
    simp only [c₀, hex, ↓reduceDIte]
    congr 1
    ext
    have heq := hex.choose_spec
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨_, h⟩ | ⟨h1, _⟩
    · exact h.symm
    · exact (hne1_of_I hex.choose.2 h1.symm).elim
  have hc_C : ∀ {x : Γ} (hx : x ∈ C), c₀ s(1, x) = ⟨(parity ⟨x, hx⟩).1, by omega⟩ := by
    intro x hx
    have hnoI : ¬ ∃ a : I, s(1, x) = s(1, a.1) := by
      rintro ⟨a, heq⟩
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨_, h⟩ | ⟨h1, _⟩
      · exact hx.2 (h ▸ a.2)
      · exact hne1_of_I a.2 h1.symm
    have hex : ∃ y : C, s(1, x) = s(1, y.1) := ⟨⟨x, hx⟩, rfl⟩
    simp only [c₀, hnoI, hex, ↓reduceDIte]
    have hch : hex.choose = ⟨x, hx⟩ := by
      ext
      have heq := hex.choose_spec
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨_, h⟩ | ⟨h1, _⟩
      · exact h.symm
      · exact (hex.choose.2.1 h1.symm).elim
    exact Fin.ext (congrArg (fun z ↦ (parity z).1) hch)
  have hc_CC : ∀ {x y : Γ}, x ∈ C → y ∈ C → c₀ s(x, y) = ⟨2, by omega⟩ := by
    intro x y hx hy
    have hnoI : ¬ ∃ a : I, s(x, y) = s(1, a.1) := by
      rintro ⟨a, heq⟩
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨hx1, _⟩ | ⟨_, hy1⟩
      · exact hx.1 hx1
      · exact hy.1 hy1
    have hnoC : ¬ ∃ z : C, s(x, y) = s(1, z.1) := by
      rintro ⟨z, heq⟩
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨hx1, _⟩ | ⟨_, hy1⟩
      · exact hx.1 hx1
      · exact hy.1 hy1
    simp only [c₀, hnoI, hnoC, ↓reduceDIte]
  have hI_C : ∀ {a y : Γ} (ha : a ∈ I) (hy : y ∈ C),
      ∃ p : (fullCommutingGraph Γ).Walk a y,
        p.IsRainbow (EdgeLabeling.ofSym2 (fullCommutingGraph Γ) c₀) := by
    intro a y ha hy
    have ha1 : (fullCommutingGraph Γ).Adj a 1 := fullCommutingGraph_adj_one (hne1_of_I ha)
    have h1y : (fullCommutingGraph Γ).Adj 1 y := (fullCommutingGraph_adj_one hy.1).symm
    by_cases hcol : (idx ⟨a, ha⟩).1 ≠ (parity ⟨y, hy⟩).1
    · refine ⟨Walk.cons ha1 h1y.toWalk, ?_⟩
      rw [Walk.isRainbow_cons_toWalk_iff]
      simp only [EdgeLabeling.ofSym2_apply, Sym2.eq_swap (a := a), hc_I ha, hc_C hy]
      intro heq
      exact hcol (congrArg Fin.val heq)
    · push Not at hcol
      obtain ⟨y', hyy', hpar⟩ := hparity ⟨y, hy⟩
      have h1y' : (fullCommutingGraph Γ).Adj 1 y'.1 :=
        (fullCommutingGraph_adj_one y'.2.1).symm
      have hy'y : (fullCommutingGraph Γ).Adj y'.1 y := by
        rw [subsetCommutingGraph_adj] at hyy'
        exact (fullCommutingGraph_adj.mpr ⟨fun h ↦ hyy'.1 (Subtype.ext h), hyy'.2⟩).symm
      refine ⟨Walk.cons ha1 (Walk.cons h1y' hy'y.toWalk),
        isRainbow_three_step ha1 h1y' hy'y ?_ ?_ ?_⟩
      · simp only [EdgeLabeling.ofSym2_apply, Sym2.eq_swap (a := a), hc_I ha, hc_C y'.2]
        intro heq
        have hval := congrArg Fin.val heq
        dsimp only at hval
        exact hpar (Fin.ext (by rw [← hval, hcol]))
      · simp only [EdgeLabeling.ofSym2_apply, Sym2.eq_swap (a := a), hc_I ha, hc_CC y'.2 hy]
        intro heq
        have hval := congrArg Fin.val heq
        dsimp only at hval
        have hlt := (parity ⟨y, hy⟩).2
        omega
      · simp only [EdgeLabeling.ofSym2_apply, hc_C y'.2, hc_CC y'.2 hy]
        intro heq
        have hval := congrArg Fin.val heq
        dsimp only at hval
        have hlt := (parity y').2
        omega
  refine ⟨c₀, isRainbowConnectedColoring_iff.mpr fun {u v} huv ↦ ?_⟩
  by_cases hadj : (fullCommutingGraph Γ).Adj u v
  · exact ⟨hadj.toWalk, Walk.isRainbow_toWalk hadj _⟩
  · have hu1 : u ≠ 1 := by
      rintro rfl
      exact hadj (fullCommutingGraph_adj_one huv.symm).symm
    have hv1 : v ≠ 1 := by
      rintro rfl
      exact hadj (fullCommutingGraph_adj_one huv)
    by_cases huI : u ∈ I <;> by_cases hvI : v ∈ I
    · have hu1' : (fullCommutingGraph Γ).Adj u 1 := fullCommutingGraph_adj_one hu1
      have h1v' : (fullCommutingGraph Γ).Adj 1 v := (fullCommutingGraph_adj_one hv1).symm
      refine ⟨Walk.cons hu1' h1v'.toWalk, ?_⟩
      rw [Walk.isRainbow_cons_toWalk_iff]
      simp only [EdgeLabeling.ofSym2_apply, Sym2.eq_swap (a := u), hc_I huI, hc_I hvI]
      intro heq
      exact huv (congrArg Subtype.val (idx.injective heq))
    · exact hI_C huI ⟨hv1, hvI⟩
    · obtain ⟨p, hp⟩ := hI_C hvI ⟨hu1, huI⟩
      exact ⟨p.reverse, hp.reverse⟩
    · have huC : u ∈ C := ⟨hu1, huI⟩
      have hvC : v ∈ C := ⟨hv1, hvI⟩
      have hu1' : (fullCommutingGraph Γ).Adj u 1 := fullCommutingGraph_adj_one hu1
      have h1v' : (fullCommutingGraph Γ).Adj 1 v := (fullCommutingGraph_adj_one hv1).symm
      by_cases hpar : parity ⟨u, huC⟩ ≠ parity ⟨v, hvC⟩
      · refine ⟨Walk.cons hu1' h1v'.toWalk, ?_⟩
        rw [Walk.isRainbow_cons_toWalk_iff]
        simp only [EdgeLabeling.ofSym2_apply, Sym2.eq_swap (a := u), hc_C huC, hc_C hvC]
        intro heq
        have hval := congrArg Fin.val heq
        dsimp only at hval
        exact hpar (Fin.ext hval)
      · push Not at hpar
        obtain ⟨v', hvv', hpar'⟩ := hparity ⟨v, hvC⟩
        have h1v' : (fullCommutingGraph Γ).Adj 1 v'.1 :=
          (fullCommutingGraph_adj_one v'.2.1).symm
        have hv'v : (fullCommutingGraph Γ).Adj v'.1 v := by
          rw [subsetCommutingGraph_adj] at hvv'
          exact (fullCommutingGraph_adj.mpr ⟨fun h ↦ hvv'.1 (Subtype.ext h), hvv'.2⟩).symm
        refine ⟨Walk.cons hu1' (Walk.cons h1v' hv'v.toWalk),
          isRainbow_three_step hu1' h1v' hv'v ?_ ?_ ?_⟩
        · simp only [EdgeLabeling.ofSym2_apply, Sym2.eq_swap (a := u), hc_C huC, hc_C v'.2]
          intro heq
          have hval := congrArg Fin.val heq
          dsimp only at hval
          exact hpar' (Fin.ext (by rw [← hpar]; exact hval.symm))
        · simp only [EdgeLabeling.ofSym2_apply, Sym2.eq_swap (a := u), hc_C huC, hc_CC v'.2 hvC]
          intro heq
          have hval := congrArg Fin.val heq
          dsimp only at hval
          have hlt := (parity ⟨u, huC⟩).2
          omega
        · simp only [EdgeLabeling.ofSym2_apply, hc_C v'.2, hc_CC v'.2 hvC]
          intro heq
          have hval := congrArg Fin.val heq
          dsimp only at hval
          have hlt := (parity v').2
          omega

/-- General upper bound (`main.tex:141-173, 324-337`): For any finite group `Γ`,
`rc(CG(Γ)) ≤ max 3 (isolatedInvolutions Γ).ncard`. -/
theorem rainbowConnectionNumber_fullCommutingGraph_le_max_three [Finite Γ] :
    (fullCommutingGraph Γ).rainbowConnectionNumber ≤
      (max 3 (isolatedInvolutions Γ).ncard : ℕ) :=
  isKRainbowConnected_fullCommutingGraph_max_three.rainbowConnectionNumber_le

/-- General upper bound in terms of maximal abelian subgroups of order 2 (`main.tex:141-173,
324-337`): For any finite group `Γ`,
`rc(CG(Γ)) ≤ max 3 (maximalAbelianSubgroupsOfOrderTwo Γ).ncard`. -/
theorem rainbowConnectionNumber_fullCommutingGraph_le_max_three_orderTwo [Finite Γ] :
    (fullCommutingGraph Γ).rainbowConnectionNumber ≤
      (max 3 (maximalAbelianSubgroupsOfOrderTwo Γ).ncard : ℕ) := by
  rw [ncard_maximalAbelianSubgroupsOfOrderTwo_eq_ncard_isolatedInvolutions]
  exact rainbowConnectionNumber_fullCommutingGraph_le_max_three

/-- Theorem 3.1 (`\label{Thm:3}`, `main.tex:135-137`): For a finite group `Γ`, `rc(CG(Γ)) ≤ 3` if
and only if `Γ` has a nontrivial center or `Γ` has a trivial center and at most three maximal
abelian subgroups of order 2 (generalizes the nonabelian statement in `main.tex:135-137`). -/
theorem thm3_rainbowConnectionNumber_le_three_iff [Finite Γ] :
    (fullCommutingGraph Γ).rainbowConnectionNumber ≤ 3 ↔
      Nontrivial (Subgroup.center Γ) ∨
        (Subgroup.center Γ = ⊥ ∧ (maximalAbelianSubgroupsOfOrderTwo Γ).ncard ≤ 3) := by
  constructor
  · intro hrc
    by_cases hZ : Nontrivial (Subgroup.center Γ)
    · exact Or.inl hZ
    · right
      refine ⟨?_, ?_⟩
      · by_contra hne
        exact hZ (nontrivial_subgroup_iff_ne_bot.mpr hne)
      · have hle : ((maximalAbelianSubgroupsOfOrderTwo Γ).ncard : ℕ∞) ≤ 3 :=
          ncard_maximalAbelianSubgroupsOfOrderTwo_le_rainbowConnectionNumber.trans hrc
        exact_mod_cast hle
  · rintro (hZ | ⟨_, hcard⟩)
    · exact rainbowConnectionNumber_fullCommutingGraph_le_three_of_nontrivial_center hZ
    · have hmax : max 3 (maximalAbelianSubgroupsOfOrderTwo Γ).ncard = 3 :=
        max_eq_left hcard
      have hle := rainbowConnectionNumber_fullCommutingGraph_le_max_three_orderTwo (Γ := Γ)
      rw [hmax] at hle
      exact_mod_cast hle

/-! ### 3. Theorem 3.2: Sufficient Condition for `rc(CG(Γ)) = 2` -/

/-- Upper bound for Theorem 3.2 (`main.tex:183-191`): If `Γ` is a finite group with
`|𝒞| ≤ 2 ^ |Z(Γ)|`, then `CG(Γ)` is 2-rainbow-connected. -/
theorem isKRainbowConnected_fullCommutingGraph_two_of_le_pow [Finite Γ]
    (hcard : (maximalAbelianSubgroups Γ).ncard ≤ 2 ^ Nat.card (Subgroup.center Γ)) :
    (fullCommutingGraph Γ).IsKRainbowConnected 2 := by
  classical
  have : Fintype (maximalAbelianSubgroups Γ) := Fintype.ofFinite _
  have : Fintype (Subgroup.center Γ) := Fintype.ofFinite _
  have hle_ft :
      Fintype.card (maximalAbelianSubgroups Γ) ≤ Fintype.card (Subgroup.center Γ → Fin 2) := by
    rw [Fintype.card_fun, Fintype.card_fin]
    have hnc : (maximalAbelianSubgroups Γ).ncard = Fintype.card (maximalAbelianSubgroups Γ) := by
      rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
    rw [← hnc, ← Nat.card_eq_fintype_card]
    exact hcard
  obtain ⟨sig⟩ := Function.Embedding.nonempty_of_card_le hle_ft
  choose M hMmem hxM using fun x : Γ ↦ exists_mem_maximalAbelianSubgroups x
  let Msub : Γ → maximalAbelianSubgroups Γ := fun x ↦ ⟨M x, hMmem x⟩
  rw [isKRainbowConnected_iff_exists_sym2 (by decide : 0 < 2)]
  let c₀ : Sym2 Γ → Fin 2 := fun e ↦
    if h : ∃ x ∉ Subgroup.center Γ, ∃ z : Subgroup.center Γ, e = s(x, z.1) then
      sig (Msub h.choose) h.choose_spec.2.choose
    else 0
  have hc_xz : ∀ {x : Γ}, x ∉ Subgroup.center Γ → ∀ z : Subgroup.center Γ,
      c₀ s(x, z.1) = sig (Msub x) z := by
    intro x hx z
    have hex : ∃ w ∉ Subgroup.center Γ, ∃ z' : Subgroup.center Γ, s(x, z.1) = s(w, z'.1) :=
      ⟨x, hx, z, rfl⟩
    simp only [c₀, hex, ↓reduceDIte]
    have heq := hex.choose_spec.2.choose_spec
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨hxw, hzz⟩ | ⟨hxz, _⟩
    · have h1 : Msub hex.choose = Msub x := congrArg Msub hxw.symm
      have h2 : hex.choose_spec.2.choose = z := Subtype.ext hzz.symm
      exact congrArg₂ (fun m z' ↦ sig m z') h1 h2
    · exact (hx (hxz ▸ hex.choose_spec.2.choose.2)).elim
  refine ⟨c₀, isRainbowConnectedColoring_iff.mpr fun {u v} huv ↦ ?_⟩
  by_cases hadj : (fullCommutingGraph Γ).Adj u v
  · exact ⟨hadj.toWalk, Walk.isRainbow_toWalk hadj _⟩
  · have hnc : ¬ Commute u v := fun hc ↦ hadj (fullCommutingGraph_adj.mpr ⟨huv, hc⟩)
    have huZ : u ∉ Subgroup.center Γ := fun hu ↦
      hnc (Subgroup.mem_center_iff.mp hu v).symm
    have hvZ : v ∉ Subgroup.center Γ := fun hv ↦
      hnc (Subgroup.mem_center_iff.mp hv u)
    have hMne : Msub u ≠ Msub v := by
      intro heq
      have hMu_eq : M u = M v := congrArg Subtype.val heq
      have hvMu : v ∈ M u := hMu_eq ▸ hxM v
      have hMmax : IsMaximalAbelianSubgroup (M u) :=
        mem_maximalAbelianSubgroups_iff.mp (hMmem u)
      exact hnc (isAbelianSubgroup_iff.mp (isMaximalAbelianSubgroup_iff.mp hMmax).1 (hxM u) hvMu)
    have hsigne : sig (Msub u) ≠ sig (Msub v) := fun h ↦ hMne (sig.injective h)
    obtain ⟨z, hzne⟩ := Function.ne_iff.mp hsigne
    have huz : u ≠ z.1 := fun h ↦ huZ (h ▸ z.2)
    have hvz : v ≠ z.1 := fun h ↦ hvZ (h ▸ z.2)
    have h₁ : (fullCommutingGraph Γ).Adj u z.1 :=
      fullCommutingGraph_adj_of_mem_center z.2 huz
    have h₂ : (fullCommutingGraph Γ).Adj z.1 v :=
      (fullCommutingGraph_adj_of_mem_center z.2 hvz).symm
    refine ⟨Walk.cons h₁ h₂.toWalk, ?_⟩
    rw [Walk.isRainbow_cons_toWalk_iff]
    simp only [EdgeLabeling.ofSym2_apply, Sym2.eq_swap (a := z.1), hc_xz huZ z, hc_xz hvZ z]
    exact hzne

/-- Theorem 3.2 (`\label{Thm:4}`, `main.tex:179-191`): Let `Γ` be a finite nonabelian group. If
`|𝒞| ≤ 2 ^ |Z(Γ)|`, then `rc(CG(Γ)) = 2` (generalizes `main.tex:179-181`, since `|Z(Γ)| ≥ 2` is
implied automatically by `3 ≤ |𝒞| ≤ 2 ^ |Z(Γ)|`). -/
theorem thm4_rainbowConnectionNumber_eq_two [Finite Γ] (hΓ : ¬ IsMulCommutative Γ)
    (hcard : (maximalAbelianSubgroups Γ).ncard ≤ 2 ^ Nat.card (Subgroup.center Γ)) :
    (fullCommutingGraph Γ).rainbowConnectionNumber = 2 := by
  refine le_antisymm ?_ (two_le_rainbowConnectionNumber_fullCommutingGraph hΓ)
  exact_mod_cast
    (isKRainbowConnected_fullCommutingGraph_two_of_le_pow hcard).rainbowConnectionNumber_le

/-- Remark following Theorem 3.2 (`main.tex:202`): For a finite nonabelian group `Γ`, if
`rc(CG(Γ)) = 3`, then `2 ^ |Z(Γ)| < |𝒞|` (generalizes the `|Z(Γ)| ≥ 2` remark in
`main.tex:202`). -/
theorem thm4_ncard_maximalAbelianSubgroups_gt_of_eq_three [Finite Γ] (hΓ : ¬ IsMulCommutative Γ)
    (hrc : (fullCommutingGraph Γ).rainbowConnectionNumber = 3) :
    2 ^ Nat.card (Subgroup.center Γ) < (maximalAbelianSubgroups Γ).ncard := by
  by_contra hle
  push Not at hle
  have h2 := thm4_rainbowConnectionNumber_eq_two hΓ hle
  rw [h2] at hrc
  exact absurd hrc (by decide)

/-! ### 4. Theorem 3.6 and Corollary 3.7: Characterizing `rc(CG(Γ)) = t` for `t ≥ 4` -/

/-- Theorem 3.6 (`\label{Thm:7}`, `main.tex:319-340`): For `t ≥ 4` and a finite group `Γ`,
`rc(CG(Γ)) = t` if and only if `Γ` is nonabelian with trivial center and has exactly `t` maximal
abelian subgroups of order 2. -/
theorem thm7_rainbowConnectionNumber_eq_of_four_le [Finite Γ] {t : ℕ} (ht : 4 ≤ t) :
    (fullCommutingGraph Γ).rainbowConnectionNumber = t ↔
      ¬ IsMulCommutative Γ ∧ Subgroup.center Γ = ⊥ ∧
        (maximalAbelianSubgroupsOfOrderTwo Γ).ncard = t := by
  constructor
  · intro hrc
    have hnonab : ¬ IsMulCommutative Γ := by
      intro hcomm
      by_cases hnt : Nontrivial Γ
      · have h1 : (fullCommutingGraph Γ).rainbowConnectionNumber = 1 :=
          rainbowConnectionNumber_fullCommutingGraph_eq_one_iff.mpr hcomm
        rw [h1] at hrc
        have : (1 : ℕ) = t := by exact_mod_cast hrc
        omega
      · rw [not_nontrivial_iff_subsingleton] at hnt
        have h0 : (fullCommutingGraph Γ).rainbowConnectionNumber = 0 :=
          (fullCommutingGraph Γ).rainbowConnectionNumber_eq_zero_iff.mpr hnt
        rw [h0] at hrc
        have : (0 : ℕ) = t := by exact_mod_cast hrc
        omega
    have hZ : Subgroup.center Γ = ⊥ := by
      by_contra hne
      have h3 : (fullCommutingGraph Γ).rainbowConnectionNumber ≤ 3 :=
        rainbowConnectionNumber_fullCommutingGraph_le_three_of_nontrivial_center
          (nontrivial_subgroup_iff_ne_bot.mpr hne)
      rw [hrc] at h3
      have : t ≤ 3 := by exact_mod_cast h3
      omega
    have hle_t : (maximalAbelianSubgroupsOfOrderTwo Γ).ncard ≤ t := by
      have h := ncard_maximalAbelianSubgroupsOfOrderTwo_le_rainbowConnectionNumber (Γ := Γ)
      rw [hrc] at h
      exact_mod_cast h
    have ht_le : t ≤ (maximalAbelianSubgroupsOfOrderTwo Γ).ncard := by
      have h := rainbowConnectionNumber_fullCommutingGraph_le_max_three_orderTwo (Γ := Γ)
      rw [hrc] at h
      have hnat : t ≤ max 3 (maximalAbelianSubgroupsOfOrderTwo Γ).ncard := by exact_mod_cast h
      omega
    exact ⟨hnonab, hZ, le_antisymm hle_t ht_le⟩
  · rintro ⟨_, _, hcard⟩
    refine le_antisymm ?_ ?_
    · have h := rainbowConnectionNumber_fullCommutingGraph_le_max_three_orderTwo (Γ := Γ)
      rw [hcard, max_eq_right (by omega : 3 ≤ t)] at h
      exact h
    · have h := ncard_maximalAbelianSubgroupsOfOrderTwo_le_rainbowConnectionNumber (Γ := Γ)
      rwa [hcard] at h

/-- Corollary 3.7 (Corollary 2, `main.tex:344-346`): For `t ≥ 4` and a finite group `Γ`,
`rc(CG(Γ)) = t` if and only if `Γ` is nonabelian with trivial center and has exactly `t` isolated
involutions. -/
theorem cor2_rainbowConnectionNumber_eq_iff_isolatedInvolutions [Finite Γ] {t : ℕ} (ht : 4 ≤ t) :
    (fullCommutingGraph Γ).rainbowConnectionNumber = t ↔
      ¬ IsMulCommutative Γ ∧ Subgroup.center Γ = ⊥ ∧ (isolatedInvolutions Γ).ncard = t := by
  rw [thm7_rainbowConnectionNumber_eq_of_four_le ht,
    ncard_maximalAbelianSubgroupsOfOrderTwo_eq_ncard_isolatedInvolutions]

/-- Consequence of Corollary 3.7 (`main.tex:348`): If `4 ≤ rc(CG(Γ))` for a finite group `Γ`, then
`Γ` is nonabelian with trivial center and has exactly `rc(CG(Γ))` isolated involutions. -/
theorem cor2_four_le_rainbowConnectionNumber_imp [Finite Γ]
    (hrc : 4 ≤ (fullCommutingGraph Γ).rainbowConnectionNumber) :
    ¬ IsMulCommutative Γ ∧ Subgroup.center Γ = ⊥ ∧
      ((isolatedInvolutions Γ).ncard : ℕ∞) = (fullCommutingGraph Γ).rainbowConnectionNumber := by
  have hne_top : (fullCommutingGraph Γ).rainbowConnectionNumber ≠ ⊤ := by
    intro htop
    have hle := rainbowConnectionNumber_fullCommutingGraph_le_max_three (Γ := Γ)
    rw [htop] at hle
    exact (ENat.natCast_ne_top _) (top_le_iff.mp hle)
  set t : ℕ := (fullCommutingGraph Γ).rainbowConnectionNumber.toNat
  have ht_eq : (fullCommutingGraph Γ).rainbowConnectionNumber = t :=
    (ENat.natCast_toNat hne_top).symm
  have ht4 : 4 ≤ t := by
    rw [ht_eq] at hrc
    exact_mod_cast hrc
  obtain ⟨hnonab, hZ, hcard⟩ :=
    (cor2_rainbowConnectionNumber_eq_iff_isolatedInvolutions ht4).mp ht_eq
  exact ⟨hnonab, hZ, by rw [hcard, ht_eq]⟩

/-- Consequence of Corollary 3.7 (`main.tex:348`): If `Γ` is a finite group with
`rc(CG(Γ)) < 4`, then `Γ` has fewer than four isolated involutions (generalizes the trivial-center
consequence in `main.tex:348`). -/
theorem cor2_rainbowConnectionNumber_lt_four_imp [Finite Γ]
    (hrc : (fullCommutingGraph Γ).rainbowConnectionNumber < 4) :
    (isolatedInvolutions Γ).ncard < 4 := by
  have hlt : ((isolatedInvolutions Γ).ncard : ℕ∞) < 4 :=
    lt_of_le_of_lt ncard_isolatedInvolutions_le_rainbowConnectionNumber hrc
  exact_mod_cast hlt

end Group

end Papers.arxiv_2311_10308
