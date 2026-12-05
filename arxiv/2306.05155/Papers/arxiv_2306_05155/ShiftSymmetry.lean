module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Iswar Mahato, M. Rajesh Kannan, "A note on
   the distance and distance signless Laplacian spectral radius of complements of trees",
   arXiv:2306.05155, https://arxiv.org/abs/2306.05155, DOI:
   https://doi.org/10.1016/j.laa.2023.06.029. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Star
public import Papers.arxiv_2306_05155.ComplTree
public import Papers.arxiv_2306_05155.GeneralizedTreeShift
public import TauCeti.Combinatorics.SimpleGraph.PathGraph

import PaperLib.Combinatorics.SpectralGraph.SpectralOperations

/-!
# Generalized Tree Shift Symmetry, Boundary Isomorphism, and Poset Extrema

Formalizes the symmetry isomorphism, pendant-endpoint invariance, and minimal/maximal poset
characterizations of generalized tree shifts from Section 2 of `arXiv:2306.05155`
(`15-04-2023.tex`):

1. **Symmetry & boundary isomorphism**: `genTreeShiftSymmIso` reverses the unique `u–v` path to
   witness `genTreeShift T u v ≃g genTreeShift T v u` for every `IsGTSPair T u v`;
   `iso_genTreeShift_of_isTerminalVertex` establishes `Nonempty (genTreeShift T u v ≃g T)` when
   `u` or `v` is a pendant vertex.
2. **Poset extrema**: `not_exists_properGTS_eq_pathGraph` shows `pathGraph n` is never the image
   of a proper GTS; `not_isProperGTSPair_starGraph`, `not_isProperGTSPair_of_iso_starGraph`, and
   `exists_isProperGTSPair_of_not_iso_starGraph` characterize star graphs as the unique maximal
   trees with no outgoing proper GTS.

## Main declarations

- `genTreeShiftSymmIso`, `iso_genTreeShift_of_isTerminalVertex`
- `not_exists_properGTS_eq_pathGraph`, `not_isProperGTSPair_starGraph`,
  `not_isProperGTSPair_of_iso_starGraph`, `exists_isProperGTSPair_of_not_iso_starGraph`

## Source correspondence

Corresponds to Section 2 (`\label{GTS}`, the note below Definition `\label{GTS}`, and the
poset minimality/maximality discussion around `\label{GTS-minimal}`) of
`15-04-2023.tex` (`arXiv:2306.05155`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2306_05155

open SimpleGraph

/-! ### 1. Path-Reversal Isomorphism for Generalized Tree Shift -/

section GTSSymmetry

private lemma dist_getVert_le_walk {V : Type*} {G : SimpleGraph V} (hconn : G.Connected) {u v : V} :
    ∀ (p : G.Walk u v) (m : ℕ), G.dist u (p.getVert m) ≤ m ∧ G.dist (p.getVert m) v ≤ p.length - m
  | .nil, m => by simp
  | .cons hxy q, 0 => by simpa using dist_le (Walk.cons hxy q)
  | .cons (v := w) hxy q, m + 1 => by
    obtain ⟨h1, h2⟩ := dist_getVert_le_walk hconn q m
    have htri := hconn.dist_triangle (u := u) (v := w) (w := q.getVert m)
    rw [dist_eq_one_iff_adj.mpr hxy] at htri
    refine ⟨?_, ?_⟩
    · change G.dist u (q.getVert m) ≤ m + 1; omega
    · change G.dist (q.getVert m) v ≤ q.length + 1 - (m + 1); omega

private lemma dist_getVert_uniquePath {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    {u v : V} {m : ℕ} (hm : m ≤ (hT.uniquePath u v).length) :
    T.dist u ((hT.uniquePath u v).getVert m) = m ∧
      T.dist ((hT.uniquePath u v).getVert m) v = (hT.uniquePath u v).length - m := by
  let p := hT.uniquePath u v
  have hmem : p.getVert m ∈ p.support := p.getVert_mem_support m
  have hsum := hT.dist_add_dist_eq_of_mem_uniquePath_support hmem
  rw [← hT.uniquePath_length_eq_dist u v] at hsum
  obtain ⟨hle1, hle2⟩ := dist_getVert_le_walk hT.connected p m
  dsimp only [p] at *
  omega

private lemma adj_getVert_uniquePath_iff {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    {u v : V} {i j : Fin ((hT.uniquePath u v).length + 1)} :
    T.Adj ((hT.uniquePath u v).getVert i.1) ((hT.uniquePath u v).getVert j.1) ↔
      i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 := by
  let p := hT.uniquePath u v
  constructor
  · intro hadj
    rcases lt_trichotomy i.1 j.1 with hij | hij | hji
    · by_cases h1 : i.1 + 1 = j.1
      · exact Or.inl h1
      · exfalso
        have di := (dist_getVert_uniquePath hT (Nat.le_of_lt_succ i.isLt)).1
        have dj := (dist_getVert_uniquePath hT (Nat.le_of_lt_succ j.isLt)).2
        have htri1 := hT.connected.dist_triangle (u := u) (v := p.getVert i.1) (w := p.getVert j.1)
        have htri2 := hT.connected.dist_triangle (u := u) (v := p.getVert j.1) (w := v)
        have hd1 : T.dist (p.getVert i.1) (p.getVert j.1) = 1 := dist_eq_one_iff_adj.mpr hadj
        have hduv : T.dist u v = p.length := (hT.uniquePath_length_eq_dist u v).symm
        dsimp only [p] at *
        omega
    · exact absurd (hadj.ne (by rw [hij])) not_false
    · by_cases h1 : j.1 + 1 = i.1
      · exact Or.inr h1
      · exfalso
        have dj := (dist_getVert_uniquePath hT (Nat.le_of_lt_succ j.isLt)).1
        have di := (dist_getVert_uniquePath hT (Nat.le_of_lt_succ i.isLt)).2
        have htri1 := hT.connected.dist_triangle (u := u) (v := p.getVert j.1) (w := p.getVert i.1)
        have htri2 := hT.connected.dist_triangle (u := u) (v := p.getVert i.1) (w := v)
        have hd1 : T.dist (p.getVert j.1) (p.getVert i.1) = 1 := dist_eq_one_iff_adj.mpr hadj.symm
        have hduv : T.dist u v = p.length := (hT.uniquePath_length_eq_dist u v).symm
        dsimp only [p] at *
        omega
  · rintro (h | h)
    · rw [← h]; exact (hT.uniquePath u v).adj_getVert_succ (by omega)
    · rw [← h]; exact ((hT.uniquePath u v).adj_getVert_succ (by omega)).symm

private noncomputable def pathRevToFun {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    (u v : V) (x : V) : V := by
  classical
  let p := hT.uniquePath u v
  exact if hx : ∃ i : Fin (p.length + 1), p.getVert i.1 = x
    then p.getVert (Fin.rev hx.choose).1 else x

private lemma pathRevToFun_getVert {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    (u v : V) (i : Fin ((hT.uniquePath u v).length + 1)) :
    pathRevToFun hT u v ((hT.uniquePath u v).getVert i.1) =
      (hT.uniquePath u v).getVert (Fin.rev i).1 := by
  classical
  let p := hT.uniquePath u v
  change (if hx' : ∃ j : Fin (p.length + 1), p.getVert j.1 = p.getVert i.1
    then p.getVert (Fin.rev hx'.choose).1 else p.getVert i.1) = p.getVert (Fin.rev i).1
  split_ifs with hx'
  · have heq : hx'.choose = i := Fin.ext <|
      (hT.uniquePath_isPath u v).getVert_injOn
        (show hx'.choose.1 ∈ {m | m ≤ p.length} from Nat.le_of_lt_succ hx'.choose.isLt)
        (show i.1 ∈ {m | m ≤ p.length} from Nat.le_of_lt_succ i.isLt)
        hx'.choose_spec
    rw [heq]
  · exact absurd ⟨i, rfl⟩ hx'

private lemma pathRevToFun_of_notMem {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    {u v x : V} (hx : x ∉ (hT.uniquePath u v).support) :
    pathRevToFun hT u v x = x := by
  classical
  let p := hT.uniquePath u v
  change (if h : ∃ i : Fin (p.length + 1), p.getVert i.1 = x
    then p.getVert (Fin.rev h.choose).1 else x) = x
  split_ifs with h
  · obtain ⟨i, hi⟩ := h
    exact absurd (hi ▸ p.getVert_mem_support i.1) hx
  · rfl

private lemma pathRevToFun_invol {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    (u v x : V) : pathRevToFun hT u v (pathRevToFun hT u v x) = x := by
  classical
  by_cases hm : x ∈ (hT.uniquePath u v).support
  · obtain ⟨i, hi, hile⟩ := Walk.mem_support_iff_exists_getVert.mp hm
    let i' : Fin ((hT.uniquePath u v).length + 1) := ⟨i, Nat.lt_succ_of_le hile⟩
    rw [← hi]
    change pathRevToFun hT u v (pathRevToFun hT u v ((hT.uniquePath u v).getVert i'.1)) =
      (hT.uniquePath u v).getVert i'.1
    rw [pathRevToFun_getVert, pathRevToFun_getVert, Fin.rev_rev]
  · rw [pathRevToFun_of_notMem hT hm, pathRevToFun_of_notMem hT hm]

private noncomputable def pathRevEquiv {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    (u v : V) : Equiv.Perm V where
  toFun := pathRevToFun hT u v
  invFun := pathRevToFun hT u v
  left_inv := pathRevToFun_invol hT u v
  right_inv := pathRevToFun_invol hT u v

private lemma pathRevEquiv_mem_support_iff {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    (u v x : V) :
    pathRevEquiv hT u v x ∈ (hT.uniquePath u v).support ↔ x ∈ (hT.uniquePath u v).support := by
  constructor <;> intro hm
  · by_contra hnot
    change pathRevToFun hT u v x ∈ (hT.uniquePath u v).support at hm
    rw [pathRevToFun_of_notMem hT hnot] at hm
    exact hnot hm
  · obtain ⟨i, hi, hile⟩ := Walk.mem_support_iff_exists_getVert.mp hm
    rw [← hi]
    let i' : Fin ((hT.uniquePath u v).length + 1) := ⟨i, Nat.lt_succ_of_le hile⟩
    change pathRevToFun hT u v ((hT.uniquePath u v).getVert i'.1) ∈ (hT.uniquePath u v).support
    rw [pathRevToFun_getVert]
    exact Walk.getVert_mem_support _ _

private lemma pathRevEquiv_u {V : Type*} {T : SimpleGraph V} (hT : T.IsTree) (u v : V) :
    pathRevEquiv hT u v u = v := by
  let p := hT.uniquePath u v
  have hu : u = p.getVert (0 : Fin (p.length + 1)).1 := p.getVert_zero.symm
  change pathRevToFun hT u v u = v
  conv_lhs => arg 4; rw [hu]
  rw [pathRevToFun_getVert]
  simp only [Fin.rev_zero, Fin.val_last]
  exact (hT.uniquePath u v).getVert_length

private lemma pathRevEquiv_v {V : Type*} {T : SimpleGraph V} (hT : T.IsTree) (u v : V) :
    pathRevEquiv hT u v v = u := by
  calc pathRevEquiv hT u v v
      = pathRevEquiv hT u v (pathRevEquiv hT u v u) := by rw [pathRevEquiv_u]
    _ = u := pathRevToFun_invol hT u v u

private lemma pathRevEquiv_gtsNeighbor_left {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    {u v : V} (huv : u ≠ v) :
    pathRevEquiv hT u v (gtsNeighbor hT v u) = gtsNeighbor hT u v := by
  let p := hT.uniquePath u v
  have hpos : 0 < p.length := by
    rw [hT.uniquePath_length_eq_dist]; exact hT.connected.pos_dist_of_ne huv
  have hw0 : gtsNeighbor hT v u = p.getVert (⟨1, by omega⟩ : Fin (p.length + 1)).1 := by
    rw [gtsNeighbor_def]
  have hw1 : gtsNeighbor hT u v = p.getVert (p.length - 1) := by
    rw [gtsNeighbor_def, ← hT.uniquePath_reverse u v, Walk.getVert_reverse]
  change pathRevToFun hT u v (gtsNeighbor hT v u) = gtsNeighbor hT u v
  rw [hw0, pathRevToFun_getVert, hw1]
  simp only [Fin.val_rev]
  congr 1

private lemma pathRevEquiv_gtsNeighbor_right {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    {u v : V} (huv : u ≠ v) :
    pathRevEquiv hT u v (gtsNeighbor hT u v) = gtsNeighbor hT v u := by
  calc pathRevEquiv hT u v (gtsNeighbor hT u v)
      = pathRevEquiv hT u v (pathRevEquiv hT u v (gtsNeighbor hT v u)) := by
        rw [pathRevEquiv_gtsNeighbor_left hT huv]
    _ = gtsNeighbor hT v u := pathRevToFun_invol hT u v _

private lemma not_mem_support_of_adj_v_ne_gts {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    {u v z : V} (huv : u ≠ v) (hvz : T.Adj v z) (hzw : z ≠ gtsNeighbor hT u v) :
    z ∉ (hT.uniquePath u v).support := by
  intro hz
  obtain ⟨j, hj, hjle⟩ := Walk.mem_support_iff_exists_getVert.mp hz
  let p := hT.uniquePath u v
  have hv_last : v = p.getVert (Fin.last p.length).1 := by simp [p]
  have hpos : 0 < p.length := by
    rw [hT.uniquePath_length_eq_dist]; exact hT.connected.pos_dist_of_ne huv
  let j' : Fin (p.length + 1) := ⟨j, Nat.lt_succ_of_le hjle⟩
  have hadj : T.Adj (p.getVert (Fin.last p.length).1) (p.getVert j'.1) := by
    rw [← hv_last, hj]; exact hvz
  rw [adj_getVert_uniquePath_iff hT] at hadj
  have hjval : j'.1 = p.length - 1 := by simp only [Fin.val_last] at hadj; omega
  have hw1 : gtsNeighbor hT u v = p.getVert (p.length - 1) := by
    rw [gtsNeighbor_def, ← hT.uniquePath_reverse u v, Walk.getVert_reverse]
  exact hzw (hj.symm.trans (by rw [hw1]; exact congrArg p.getVert hjval))

private lemma not_adj_interior_of_notMem_support {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    {u v : V}
    (hdeg2 : ∀ x ∈ (hT.uniquePath u v).support,
      x ≠ u → x ≠ v → ∃ a b : V, a ≠ b ∧ ∀ z, T.Adj x z ↔ z = a ∨ z = b)
    {x y : V} (hx : x ∈ (hT.uniquePath u v).support) (hxu : x ≠ u) (hxv : x ≠ v)
    (hy : y ∉ (hT.uniquePath u v).support) : ¬ T.Adj x y := fun hxy ↦ by
  let p := hT.uniquePath u v
  obtain ⟨i, hi, hile⟩ := Walk.mem_support_iff_exists_getVert.mp hx
  have hi0 : 0 < i := Nat.pos_of_ne_zero fun h ↦ hxu (hi.symm.trans (by simp [h]))
  have hilt : i < p.length := lt_of_le_of_ne hile fun h ↦
    hxv (hi.symm.trans (by rw [h]; exact p.getVert_length))
  let a := p.getVert (i - 1); let b := p.getVert (i + 1)
  have hxa : T.Adj x a := by
    rw [← hi]
    simpa [Nat.sub_add_cancel hi0] using (p.adj_getVert_succ (i := i - 1) (by omega)).symm
  have hxb : T.Adj x b := by rw [← hi]; exact p.adj_getVert_succ hilt
  have hab : a ≠ b := fun h ↦ by
    have := (hT.uniquePath_isPath u v).getVert_injOn
      (show i - 1 ∈ {m | m ≤ p.length} by dsimp; omega)
      (show i + 1 ∈ {m | m ≤ p.length} by dsimp; omega) h; omega
  obtain ⟨c, d, _, hcd⟩ := hdeg2 x hx hxu hxv
  have hyab : y = a ∨ y = b := by
    rcases (hcd y).mp hxy with rfl | rfl <;> rcases (hcd a).mp hxa with h1 | h1 <;>
      rcases (hcd b).mp hxb with h2 | h2 <;> simp_all
  exact hy (hyab.elim (fun h ↦ h ▸ p.getVert_mem_support _) (fun h ↦ h ▸ p.getVert_mem_support _))

private lemma genTreeShift_adj_both_support {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    {u v x y : V} (huv : u ≠ v) (hx : x ∈ (hT.uniquePath u v).support)
    (hy : y ∈ (hT.uniquePath u v).support) :
    (genTreeShift T u v).Adj x y ↔ T.Adj x y := by
  rw [genTreeShift_eq_rotateEdges hT, rotateEdges_adj]
  have hnot : ∀ a b : V, a ∈ (hT.uniquePath u v).support → b ∈ (hT.uniquePath u v).support →
      ¬ (a = u ∧ b ∈ T.neighborSet v \ {gtsNeighbor hT u v} ∧ T.Adj v b ∧ b ≠ u ∧ ¬ T.Adj u b) ∧
      ¬ (a = v ∧ b ∈ T.neighborSet v \ {gtsNeighbor hT u v} ∧ T.Adj v b ∧ b ≠ u ∧ ¬ T.Adj u b) :=
    fun a b _ hb ↦
      ⟨fun ⟨_, hbS, _⟩ ↦ not_mem_support_of_adj_v_ne_gts hT huv hbS.1 hbS.2 hb,
       fun ⟨_, hbS, _⟩ ↦ not_mem_support_of_adj_v_ne_gts hT huv hbS.1 hbS.2 hb⟩
  refine ⟨?_, fun hadj ↦ Or.inl ⟨hadj, ?_⟩⟩
  · rintro (⟨hadj, _⟩ | ⟨hax, hyS, hvy, hyu, hnuy⟩ | ⟨hbx, hxS, hvx, hxu, hnux⟩)
    · exact hadj
    · exact absurd ⟨hax, hyS, hvy, hyu, hnuy⟩ (hnot x y hx hy).1
    · exact absurd ⟨hbx, hxS, hvx, hxu, hnux⟩ (hnot y x hy hx).1
  · rintro (⟨hax, hyS, hvy, hyu, hnuy⟩ | ⟨hbx, hxS, hvx, hxu, hnux⟩)
    · exact absurd ⟨hax, hyS, hvy, hyu, hnuy⟩ (hnot x y hx hy).2
    · exact absurd ⟨hbx, hxS, hvx, hxu, hnux⟩ (hnot y x hy hx).2

private lemma genTreeShift_adj_u_notMem_support {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    {u v y : V} (huv : u ≠ v) (hy : y ∉ (hT.uniquePath u v).support) :
    (genTreeShift T u v).Adj u y ↔ T.Adj u y ∨ T.Adj v y := by
  rw [genTreeShift_eq_rotateEdges hT, rotateEdges_adj]
  have hyw : y ≠ gtsNeighbor hT u v := fun h ↦ by
    subst h
    have hm := Walk.getVert_mem_support (hT.uniquePath v u) 1
    rw [← hT.uniquePath_reverse u v, Walk.support_reverse, List.mem_reverse] at hm
    exact hy (by rwa [gtsNeighbor_def, ← hT.uniquePath_reverse u v])
  have hyu : y ≠ u := fun h ↦ hy (h ▸ Walk.start_mem_support _)
  refine ⟨?_, ?_⟩
  · rintro (⟨huy, _⟩ | ⟨_, hyS, _⟩ | ⟨hyu', _⟩)
    · exact Or.inl huy
    · exact Or.inr hyS.1
    · exact absurd hyu' hyu
  · rintro (huy | hvy)
    · refine Or.inl ⟨huy, ?_⟩
      rintro (⟨huv', _⟩ | ⟨hyv', _⟩)
      · exact huv huv'
      · exact hy (hyv' ▸ Walk.end_mem_support _)
    · by_cases huy : T.Adj u y
      · refine Or.inl ⟨huy, ?_⟩
        rintro (⟨huv', _⟩ | ⟨hyv', _⟩)
        · exact huv huv'
        · exact hy (hyv' ▸ Walk.end_mem_support _)
      · exact Or.inr (Or.inl ⟨rfl, ⟨hvy, hyw⟩, hvy, hyu, huy⟩)

private lemma genTreeShift_not_adj_v_notMem_support {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    {u v y : V} (huv : u ≠ v) (hy : y ∉ (hT.uniquePath u v).support) :
    ¬ (genTreeShift T u v).Adj v y := by
  rw [genTreeShift_eq_rotateEdges hT, rotateEdges_adj]
  have hyw : y ≠ gtsNeighbor hT u v := fun h ↦ by
    subst h
    have hm := Walk.getVert_mem_support (hT.uniquePath v u) 1
    rw [← hT.uniquePath_reverse u v, Walk.support_reverse, List.mem_reverse] at hm
    exact hy (by rwa [gtsNeighbor_def, ← hT.uniquePath_reverse u v])
  rintro (⟨hvy, hnot⟩ | ⟨hvu, _⟩ | ⟨_, hvS, _⟩)
  · have hyu : y ≠ u := fun h ↦ hy (h ▸ Walk.start_mem_support _)
    by_cases huy : T.Adj u y
    · exfalso
      have hp : (Walk.cons huy (Walk.cons hvy.symm .nil) : T.Walk u v).IsPath :=
        Walk.IsPath.cons (Walk.IsPath.cons .nil (by simp [hvy.ne'])) (by simp [huy.ne, huv])
      exact hyw (by
        rw [gtsNeighbor_def, ← hT.uniquePath_reverse u v, ← hT.uniquePath_eq_of_isPath hp]; rfl)
    · exact hnot (Or.inl ⟨rfl, ⟨hvy, hyw⟩, hvy, hyu, huy⟩)
  · exact huv hvu.symm
  · exact T.loopless.irrefl v hvS.1

private lemma pathRevEquiv_adj_iff_support {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    {u v x y : V} (hx : x ∈ (hT.uniquePath u v).support) (hy : y ∈ (hT.uniquePath u v).support) :
    T.Adj (pathRevEquiv hT u v x) (pathRevEquiv hT u v y) ↔ T.Adj x y := by
  obtain ⟨i, hi, hile⟩ := Walk.mem_support_iff_exists_getVert.mp hx
  obtain ⟨j, hj, hjle⟩ := Walk.mem_support_iff_exists_getVert.mp hy
  let p := hT.uniquePath u v
  let i' : Fin (p.length + 1) := ⟨i, Nat.lt_succ_of_le hile⟩
  let j' : Fin (p.length + 1) := ⟨j, Nat.lt_succ_of_le hjle⟩
  rw [← hi, ← hj]
  change T.Adj (pathRevToFun hT u v (p.getVert i'.1)) (pathRevToFun hT u v (p.getVert j'.1)) ↔
    T.Adj (p.getVert i'.1) (p.getVert j'.1)
  rw [pathRevToFun_getVert, pathRevToFun_getVert, adj_getVert_uniquePath_iff hT,
    adj_getVert_uniquePath_iff hT]
  simp only [Fin.val_rev]; omega

private lemma pathRevEquiv_gts_adj_aux {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    {u v x y : V} (huv : u ≠ v)
    (hdeg2 : ∀ w ∈ (hT.uniquePath u v).support,
      w ≠ u → w ≠ v → ∃ a b : V, a ≠ b ∧ ∀ z, T.Adj w z ↔ z = a ∨ z = b)
    (hx : x ∈ (hT.uniquePath u v).support) (hy : y ∉ (hT.uniquePath u v).support) :
    (genTreeShift T v u).Adj (pathRevEquiv hT u v x) (pathRevEquiv hT u v y) ↔
      (genTreeShift T u v).Adj x y := by
  let σ := pathRevEquiv hT u v
  have hy_supp_vu : y ∉ (hT.uniquePath v u).support := by
    rwa [← hT.uniquePath_reverse u v, Walk.support_reverse, List.mem_reverse]
  have hy_eq : σ y = y := pathRevToFun_of_notMem hT hy
  change (genTreeShift T v u).Adj (σ x) (σ y) ↔ (genTreeShift T u v).Adj x y
  rw [hy_eq]
  by_cases hxu : x = u
  · subst hxu
    rw [pathRevEquiv_u, genTreeShift_adj_u_notMem_support hT huv hy,
      genTreeShift_adj_u_notMem_support hT huv.symm hy_supp_vu, or_comm]
  · by_cases hxv : x = v
    · subst hxv
      rw [pathRevEquiv_v]
      exact iff_of_false (genTreeShift_not_adj_v_notMem_support hT huv.symm hy_supp_vu)
        (genTreeShift_not_adj_v_notMem_support hT huv hy)
    · have hσx_ne_v : σ x ≠ v := fun h ↦
        hxu (by rw [← pathRevEquiv_u hT u v] at h; exact σ.injective h)
      have hσx_ne_u : σ x ≠ u := fun h ↦
        hxv (by rw [← pathRevEquiv_v hT u v] at h; exact σ.injective h)
      have hyu : y ≠ u := fun h ↦ hy (h ▸ Walk.start_mem_support _)
      have hyv : y ≠ v := fun h ↦ hy (h ▸ Walk.end_mem_support _)
      rw [genTreeShift_adj_of_ne T hσx_ne_v hσx_ne_u hyv hyu,
        genTreeShift_adj_of_ne T hxu hxv hyu hyv]
      have hσx_supp : σ x ∈ (hT.uniquePath u v).support :=
        (pathRevEquiv_mem_support_iff hT u v x).mpr hx
      exact iff_of_false
        (not_adj_interior_of_notMem_support hT hdeg2 hσx_supp hσx_ne_u hσx_ne_v hy)
        (not_adj_interior_of_notMem_support hT hdeg2 hx hxu hxv hy)

/-- Swapping `u` and `v` in a generalized tree shift `genTreeShift T u v` yields an isomorphic
tree via reversing the unique `u–v` path. -/
noncomputable def genTreeShiftSymmIso {V : Type*} {T : SimpleGraph V} {u v : V}
    (hGTS : IsGTSPair T u v) : genTreeShift T u v ≃g genTreeShift T v u := by
  obtain ⟨huv, hGTS2⟩ := (isGTSPair_def T u v).mp hGTS
  let hT := hGTS2.choose; let hdeg2 := hGTS2.choose_spec; let σ := pathRevEquiv hT u v
  refine ⟨σ, fun {x y} ↦ ?_⟩
  change (genTreeShift T v u).Adj (σ x) (σ y) ↔ (genTreeShift T u v).Adj x y
  by_cases hx : x ∈ (hT.uniquePath u v).support <;> by_cases hy : y ∈ (hT.uniquePath u v).support
  · have hσx : σ x ∈ (hT.uniquePath v u).support := by
      rw [← hT.uniquePath_reverse u v, Walk.support_reverse, List.mem_reverse]
      exact (pathRevEquiv_mem_support_iff hT u v x).mpr hx
    have hσy : σ y ∈ (hT.uniquePath v u).support := by
      rw [← hT.uniquePath_reverse u v, Walk.support_reverse, List.mem_reverse]
      exact (pathRevEquiv_mem_support_iff hT u v y).mpr hy
    rw [genTreeShift_adj_both_support hT huv.symm hσx hσy,
      genTreeShift_adj_both_support hT huv hx hy]
    exact pathRevEquiv_adj_iff_support hT hx hy
  · exact pathRevEquiv_gts_adj_aux hT huv hdeg2 hx hy
  · rw [SimpleGraph.adj_comm (G := genTreeShift T v u),
      SimpleGraph.adj_comm (G := genTreeShift T u v)]
    exact pathRevEquiv_gts_adj_aux hT huv hdeg2 hy hx
  · have hxu : x ≠ u := fun h ↦ hx (h ▸ Walk.start_mem_support _)
    have hxv : x ≠ v := fun h ↦ hx (h ▸ Walk.end_mem_support _)
    have hyu : y ≠ u := fun h ↦ hy (h ▸ Walk.start_mem_support _)
    have hyv : y ≠ v := fun h ↦ hy (h ▸ Walk.end_mem_support _)
    rw [show σ x = x from pathRevToFun_of_notMem hT hx,
      show σ y = y from pathRevToFun_of_notMem hT hy,
      genTreeShift_adj_of_ne T hxv hxu hyv hyu, genTreeShift_adj_of_ne T hxu hxv hyu hyv]

/-- If `(u, v)` is a GTS pair and at least one of `u` or `v` is a pendant vertex
(`IsTerminalVertex`), then `genTreeShift T u v` is isomorphic to `T`. -/
theorem iso_genTreeShift_of_isTerminalVertex {V : Type*} {T : SimpleGraph V} {u v : V}
    (hGTS : IsGTSPair T u v) (hpend : T.IsTerminalVertex u ∨ T.IsTerminalVertex v) :
    Nonempty (genTreeShift T u v ≃g T) := by
  obtain ⟨huv, hGTS2⟩ := (isGTSPair_def T u v).mp hGTS
  let hT := hGTS2.choose; let hdeg2 := hGTS2.choose_spec
  rcases hpend with hu | hv
  · refine ⟨⟨(pathRevEquiv hT u v).symm, fun {x y} ↦ ?_⟩⟩
    have h_aux : ∀ {a b : V}, a ∈ (hT.uniquePath u v).support →
        b ∉ (hT.uniquePath u v).support →
        (T.Adj (pathRevEquiv hT u v a) (pathRevEquiv hT u v b) ↔
          (genTreeShift T u v).Adj a b) := fun {a b} ha hb ↦ by
      let σ := pathRevEquiv hT u v
      have hb_eq : σ b = b := pathRevToFun_of_notMem hT hb
      change T.Adj (σ a) (σ b) ↔ (genTreeShift T u v).Adj a b
      rw [hb_eq]
      by_cases hau : a = u
      · rw [hau, pathRevEquiv_u, genTreeShift_adj_u_notMem_support hT huv hb]
        have hna : ¬ T.Adj u b := fun hub ↦ hb <| by
          have hw := hu.unique hub ((hT.uniquePath u v).adj_snd (Walk.not_nil_of_ne huv))
          rw [hw]; exact Walk.getVert_mem_support _ 1
        exact ⟨fun h ↦ Or.inr h, fun h ↦ h.elim (fun h1 ↦ absurd h1 hna) id⟩
      · by_cases hav : a = v
        · rw [hav, pathRevEquiv_v]
          have hna : ¬ T.Adj u b := fun hub ↦ hb <| by
            have hw := hu.unique hub ((hT.uniquePath u v).adj_snd (Walk.not_nil_of_ne huv))
            rw [hw]; exact Walk.getVert_mem_support _ 1
          exact iff_of_false hna (genTreeShift_not_adj_v_notMem_support hT huv hb)
        · have hσa_ne_v : σ a ≠ v := fun h ↦
            hau (by rw [← pathRevEquiv_u hT u v] at h; exact σ.injective h)
          have hσa_ne_u : σ a ≠ u := fun h ↦
            hav (by rw [← pathRevEquiv_v hT u v] at h; exact σ.injective h)
          have hbu : b ≠ u := fun h ↦ hb (h ▸ Walk.start_mem_support _)
          have hbv : b ≠ v := fun h ↦ hb (h ▸ Walk.end_mem_support _)
          rw [genTreeShift_adj_of_ne T hau hav hbu hbv]
          have hσa_supp : σ a ∈ (hT.uniquePath u v).support :=
            (pathRevEquiv_mem_support_iff hT u v a).mpr ha
          exact iff_of_false
            (not_adj_interior_of_notMem_support hT hdeg2 hσa_supp hσa_ne_u hσa_ne_v hb)
            (not_adj_interior_of_notMem_support hT hdeg2 ha hau hav hb)
    have hinv : ∀ z, (pathRevEquiv hT u v).symm z = pathRevEquiv hT u v z := fun _ ↦ rfl
    change T.Adj ((pathRevEquiv hT u v).symm x) ((pathRevEquiv hT u v).symm y) ↔
      (genTreeShift T u v).Adj x y
    rw [hinv, hinv]
    by_cases hx : x ∈ (hT.uniquePath u v).support <;> by_cases hy : y ∈ (hT.uniquePath u v).support
    · rw [genTreeShift_adj_both_support hT huv hx hy]
      exact pathRevEquiv_adj_iff_support hT hx hy
    · exact h_aux hx hy
    · rw [T.adj_comm, SimpleGraph.adj_comm (G := genTreeShift T u v)]
      exact h_aux hy hx
    · have hxu : x ≠ u := fun h ↦ hx (h ▸ Walk.start_mem_support _)
      have hxv : x ≠ v := fun h ↦ hx (h ▸ Walk.end_mem_support _)
      have hyu : y ≠ u := fun h ↦ hy (h ▸ Walk.start_mem_support _)
      have hyv : y ≠ v := fun h ↦ hy (h ▸ Walk.end_mem_support _)
      rw [show pathRevEquiv hT u v x = x from pathRevToFun_of_notMem hT hx,
        show pathRevEquiv hT u v y = y from pathRevToFun_of_notMem hT hy,
        genTreeShift_adj_of_ne T hxu hxv hyu hyv]
  · have hnv : T.neighborSet v \ {gtsNeighbor hT u v} = ∅ := by
      ext z
      simp only [Set.mem_sdiff, mem_neighborSet, Set.mem_singleton_iff,
        Set.mem_empty_iff_false, iff_false, not_and, not_not]
      intro hvz; exact hv.unique hvz (gtsNeighbor_adj hT huv)
    rw [genTreeShift_eq_rotateEdges hT, hnv, rotateEdges_empty]
    exact ⟨Iso.refl⟩

end GTSSymmetry

/-! ### 2. Poset Minimal and Maximal Elements under Proper GTS -/

section GTSPosetExtrema

/-- Minimal-element property of `pathGraph (Fintype.card V)`: no finite path graph is isomorphic to
the image of a tree under a proper generalized tree shift. -/
theorem not_exists_properGTS_eq_pathGraph {V : Type*} [Fintype V] {T₀ : SimpleGraph V}
    {u v : V} (h : IsProperGTSPair T₀ u v) :
    ¬ Nonempty (genTreeShift T₀ u v ≃g pathGraph (Fintype.card V)) := by
  rintro ⟨e⟩
  obtain ⟨hGTS, -, -⟩ := (isProperGTSPair_def T₀ u v).mp h
  obtain ⟨huv, hT₀, -⟩ := (isGTSPair_def T₀ u v).mp hGTS
  have hV : 2 ≤ Fintype.card V :=
    Fintype.one_lt_card_iff_nontrivial.mpr ⟨⟨u, v, huv⟩⟩
  have h2 : 2 ≤ (pendantFinset T₀).card := two_le_card_pendantFinset_of_isTree hV hT₀
  have hc1 := card_pendantFinset_genTreeShift h
  have hc2 := card_pendantFinset_eq_of_iso e
  rw [card_pendantFinset_pathGraph hV] at hc2
  omega

/-- Any graph isomorphic to a star graph admits no proper generalized tree shift. -/
theorem not_isProperGTSPair_of_iso_starGraph {V W : Type*} {T : SimpleGraph V} {r : W}
    (e : T ≃g starGraph r) (u v : V) : ¬ IsProperGTSPair T u v := by
  intro h
  obtain ⟨hGTS, hu, hv⟩ := (isProperGTSPair_def T u v).mp h
  obtain ⟨huv, -, -⟩ := (isGTSPair_def T u v).mp hGTS
  have hterm : ∀ x : W, x ≠ r → (starGraph r).IsTerminalVertex x := fun x hxr ↦ by
    rw [isTerminalVertex_def]
    refine ⟨r, starGraph_adj.mpr ⟨hxr, Or.inr rfl⟩, fun w hw ↦ ?_⟩
    dsimp only at hw
    rw [starGraph_adj] at hw
    rcases hw with ⟨_, rfl | rfl⟩
    · exact absurd rfl hxr
    · rfl
  have heu : e u = r := by
    by_contra hne
    exact hu ((isTerminalVertex_iso_iff e u).mp (hterm (e u) hne))
  have hev : e v = r := by
    by_contra hne
    exact hv ((isTerminalVertex_iso_iff e v).mp (hterm (e v) hne))
  exact huv (e.injective (heu.trans hev.symm))

/-- Maximal-element property of star graphs: no star graph admits a proper generalized tree shift.
-/
theorem not_isProperGTSPair_starGraph {V : Type*} (r u v : V) :
    ¬ IsProperGTSPair (starGraph r) u v :=
  not_isProperGTSPair_of_iso_starGraph Iso.refl u v

/-- Every finite non-star tree on at least `3` vertices admits a proper generalized tree shift. -/
theorem exists_isProperGTSPair_of_not_iso_starGraph {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hV : 3 ≤ Fintype.card V) (hT : T.IsTree)
    (hniso : ¬ Nonempty (T ≃g starGraph (⟨0, by omega⟩ : Fin (Fintype.card V)))) :
    ∃ u v : V, IsProperGTSPair T u v := by
  have hd : 3 ≤ T.diam := three_le_diam_of_isTree_of_not_iso_starGraph hT hV hniso
  have : Nonempty V := hT.connected.nonempty
  obtain ⟨a, b, hab⟩ := exists_dist_eq_diam (G := T)
  let p := hT.uniquePath a b
  have hp : p.IsPath := hT.uniquePath_isPath a b
  have hplen : 3 ≤ p.length := by rw [hT.uniquePath_length_eq_dist, hab]; exact hd
  let u := p.getVert 1
  let v := p.getVert 2
  have huv_adj : T.Adj u v := p.adj_getVert_succ (by omega)
  have hpuv : hT.uniquePath u v = Walk.cons huv_adj .nil :=
    (hT.uniquePath_eq_of_isPath (Walk.IsPath.cons .nil (by simp [huv_adj.ne]))).symm
  have hGTS : IsGTSPair T u v := by
    rw [isGTSPair_def]
    refine ⟨huv_adj.ne, hT, fun x hx hxu hxv ↦ ?_⟩
    rw [hpuv, Walk.support_cons, Walk.support_nil] at hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    exact absurd hx (not_or.mpr ⟨hxu, hxv⟩)
  have hu_nl : ¬ T.IsTerminalVertex u := by
    have h01 : T.Adj u (p.getVert 0) := (p.adj_getVert_succ (by omega)).symm
    have h02 : p.getVert 0 ≠ p.getVert 2 := fun h ↦ by
      have := hp.getVert_injOn (show 0 ∈ {m | m ≤ p.length} by dsimp; omega)
        (show 2 ∈ {m | m ≤ p.length} by dsimp; omega) h; omega
    exact not_isTerminalVertex_of_adj_ne h01 huv_adj h02
  have hv_nl : ¬ T.IsTerminalVertex v := by
    have h23 : T.Adj v (p.getVert 3) := p.adj_getVert_succ (by omega)
    have h13 : p.getVert 1 ≠ p.getVert 3 := fun h ↦ by
      have := hp.getVert_injOn (show 1 ∈ {m | m ≤ p.length} by dsimp; omega)
        (show 3 ∈ {m | m ≤ p.length} by dsimp; omega) h; omega
    exact not_isTerminalVertex_of_adj_ne huv_adj.symm h23 h13
  exact ⟨u, v, (isProperGTSPair_def T u v).mpr ⟨hGTS, hu_nl, hv_nl⟩⟩

end GTSPosetExtrema

end Papers.arxiv_2306_05155
