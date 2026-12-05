module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ervin Győri, Binlong Li, Nika Salia, Casey
   Tompkins, Kitti Varga, Manran Zhu, "On graphs without cycles of length 0 modulo 4",
   arXiv:2312.09999 (v1), https://arxiv.org/abs/2312.09999v1, DOI:
   https://doi.org/10.1016/j.jctb.2025.07.008. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.GraphMinor.PlanarClosedWalk.PlanarFace
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Data.Fintype.Quotient
public import Mathlib.GroupTheory.Perm.Cycle.Factors
public import Papers.arxiv_2312_09999.KuratowskiSwitch

import PaperLib.Combinatorics.SimpleGraph.OddGirth
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Papers.arxiv_2312_09999.PlanarRotBridge

/-!
# Genus-Zero Planar Maps, Facial Cycles, Euler's Formula, and Facial Separation

Bridges Kuratowski planarity and `2`-vertex-connectivity to genus-zero combinatorial rotation
systems (`SimpleGraph.IsPlanarMap`), develops the face-orbit handshaking identity, Euler's formula,
and facial cycle extraction for `2`-connected planar maps, and establishes facial separation and
non-crossing obstructions used in the proof of Theorem 1 of `arXiv:2312.09999v1`.

## Main declarations

* `exists_isPlanarMap_of_isKuratowskiPlanar_of_isVertexConnected_two`,
  `exists_isPlanarMap_of_not_hasCycleDivFour_of_isVertexConnected_two`: existence of a genus-zero
  planar rotation scheme for every finite `2`-vertex-connected Kuratowski-planar or
  $(0 \bmod 4)$-cycle-free graph.
* `FaceOrbit`, `faceOrbitLen`, `faceOrbitLen_def`, `faceOrbitLen_mk`: face orbits and facial
  lengths.
* `sum_faceOrbitLen_eq_two_mul_card_edgeFinset`, `euler_formula_twoConnected`: face-length
  handshaking identity and Euler's formula for finite `2`-connected planar maps.
* `exists_isCycle_of_faceWalk`, `three_le_faceOrbitLen`, `not_four_dvd_faceOrbitLen`,
  `six_le_faceOrbitLen_of_colorable_two`, `colorable_two_iff_not_exists_odd_isCycle`: facial cycle
  extraction, lower bounds on face lengths, and König's odd-cycle characterization of bipartiteness.
* `not_alternating_four_of_twoConnected`, `not_reachable_induce_of_faceWalk_chord`,
  `exists_twoCut_of_faceWalk_chord`, `not_reachable_induce_of_distinct_faces_nonadj`,
  `exists_twoCut_of_distinct_faces_nonadj`, `forall_mem_faceWalk_of_distinct_face_subset`,
  `faceWalk_ne_same_verts_of_card_gt`: facial separation lemmas in `2`-connected planar maps.

## Source correspondence

* `arXiv:2312.09999v1` (`main.tex`), Section 2
  (`\label{LePlanar}`, line 138; `\label{LeBipartite}`, lines 320–323) and Section 3 (Claims 7–9,
  lines 556–625): planar embedding existence, Euler's formula, facial cycle extraction, and
  `2`-connected planar facial separation.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2312_09999

open SimpleGraph

/-! ### 1. Planar Map Existence Bridge -/

section PlanarMapBridge

private lemma isoCount_eq_zero_of_twoConnected {V : Type*} [Finite V] {G : SimpleGraph V}
    (h2 : G.IsVertexConnected 2) : isoCount G = 0 := by
  have hempty : IsEmpty {v : V // ∀ w, ¬ G.Adj v w} :=
    ⟨fun ⟨v, hv⟩ ↦ by
      obtain ⟨w, -, hadj⟩ := h2.exists_adj_ne v v
      exact hv w hadj⟩
  exact Nat.card_of_isEmpty

private lemma compCount_eq_one_of_twoConnected {V : Type*} {G : SimpleGraph V}
    (h2 : G.IsVertexConnected 2) : compCount G = 1 := by
  have hconn : G.Connected := (isVertexConnected_two_iff.mp h2).2.1
  have _ : Nonempty G.ConnectedComponent := ⟨G.connectedComponentMk hconn.nonempty.some⟩
  have _ : Subsingleton G.ConnectedComponent :=
    ⟨fun c₁ c₂ ↦ ConnectedComponent.ind
      (fun u ↦ ConnectedComponent.ind (fun v ↦ ConnectedComponent.sound (hconn u v)) c₂) c₁⟩
  exact Nat.card_unique

private lemma rotationScheme_faceCount_eq {V : Type*} {G : SimpleGraph V}
    (R : G.RotationScheme) : R.faceCount = permOrbitCount R.facePerm + isoCount G := rfl

private lemma rotationScheme_eulerChar_eq {V : Type*} {G : SimpleGraph V}
    (R : G.RotationScheme) :
    R.eulerChar = (Nat.card V : ℤ) - (Nat.card G.edgeSet : ℤ) + (R.faceCount : ℤ) := rfl

/-- Every finite `2`-vertex-connected Kuratowski-planar simple graph admits a genus-zero
combinatorial planar map (`SimpleGraph.IsPlanarMap`). -/
theorem exists_isPlanarMap_of_isKuratowskiPlanar_of_isVertexConnected_two
    {V : Type*} [Finite V] {G : SimpleGraph V}
    (hK : G.IsKuratowskiPlanar) (h2 : G.IsVertexConnected 2) :
    ∃ R : G.RotationScheme, IsPlanarMap R := by
  obtain ⟨rot, hfst, hsc, heuler⟩ :=
    exists_genusZero_rot_of_isKuratowskiPlanar_of_isVertexConnected_two hK h2
  let R : G.RotationScheme := ⟨rot, hfst, fun h ↦ hsc _ _ h⟩
  refine ⟨R, ?_⟩
  have hfp : R.facePerm = rot * dartSymmPerm G := rfl
  have hiso : isoCount G = 0 := isoCount_eq_zero_of_twoConnected h2
  have hcomp : compCount G = 1 := compCount_eq_one_of_twoConnected h2
  rw [isPlanarMap_iff, rotationScheme_eulerChar_eq, rotationScheme_faceCount_eq, hiso, add_zero,
    permOrbitCount_def, hfp, hcomp]
  omega

/-- Every finite `2`-vertex-connected simple graph containing no cycle of length divisible by $4$
admits a genus-zero combinatorial planar map (`SimpleGraph.IsPlanarMap`). -/
theorem exists_isPlanarMap_of_not_hasCycleDivFour_of_isVertexConnected_two
    {V : Type*} [Finite V] {G : SimpleGraph V}
    (hcyc : ¬ HasCycleDivFour G) (h2 : G.IsVertexConnected 2) :
    ∃ R : G.RotationScheme, IsPlanarMap R :=
  exists_isPlanarMap_of_isKuratowskiPlanar_of_isVertexConnected_two
    (isKuratowskiPlanar_of_not_hasCycleDivFour hcyc) h2

end PlanarMapBridge

/-! ### 2. Face Orbits, Handshaking, Euler's Formula, and Facial Cycles -/

section FaceOrbits

/-- The type of facial dart orbits of a rotation scheme `R`. -/
abbrev FaceOrbit {V : Type*} {G : SimpleGraph V} (R : G.RotationScheme) :=
  Quotient (Equiv.Perm.SameCycle.setoid R.facePerm)

/-- Finite type instance on facial dart orbits for finite graphs with decidable equality and
adjacency, scoped to `Papers.arxiv_2312_09999`. -/
scoped instance instFintypeFaceOrbit {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (R : G.RotationScheme) : Fintype (FaceOrbit R) :=
  @Quotient.fintype G.Dart _ (Equiv.Perm.SameCycle.setoid R.facePerm)
    (inferInstance : DecidableRel R.facePerm.SameCycle)

/-- Length of a facial dart orbit in a rotation scheme `R`. -/
noncomputable def faceOrbitLen {V : Type*} {G : SimpleGraph V} (R : G.RotationScheme) :
    FaceOrbit R → ℕ :=
  Quotient.lift R.faceLen fun _ _ h ↦ R.faceLen_of_sameCycle h

/-- Definitional expansion of `faceOrbitLen`. -/
theorem faceOrbitLen_def {V : Type*} {G : SimpleGraph V} (R : G.RotationScheme) :
    faceOrbitLen R = Quotient.lift R.faceLen fun _ _ h ↦ R.faceLen_of_sameCycle h := rfl

@[simp]
theorem faceOrbitLen_mk {V : Type*} {G : SimpleGraph V} (R : G.RotationScheme) (d : G.Dart) :
    faceOrbitLen R ⟦d⟧ = R.faceLen d := rfl

/-- Face-length handshaking identity: the sum of face orbit lengths equals twice the number of
edges. -/
theorem sum_faceOrbitLen_eq_two_mul_card_edgeFinset
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (R : G.RotationScheme) :
    ∑ f : FaceOrbit R, faceOrbitLen R f = 2 * G.edgeFinset.card := by
  classical
  rw [← G.dart_card_eq_twice_card_edges, ← Finset.card_univ]
  rw [Finset.card_eq_sum_card_fiberwise
    (f := Quotient.mk (Equiv.Perm.SameCycle.setoid R.facePerm))
    (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun f _ ↦ ?_
  refine Quotient.inductionOn f fun d₀ ↦ ?_
  rw [faceOrbitLen_mk]
  have hfin : R.HasFiniteFace d₀ := R.hasFiniteFace_of_finite d₀
  rw [← Fintype.card_fin (R.faceLen d₀), ← Finset.card_univ]
  refine Finset.card_bij (fun (i : Fin (R.faceLen d₀)) _ ↦ (R.facePerm ^ i.1) d₀) ?_ ?_ ?_
  · intro i _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact Quotient.sound (Equiv.Perm.SameCycle.symm ⟨(i.1 : ℤ), by simp⟩)
  · intro i _ j _ hij
    exact Fin.ext (R.pow_facePerm_inj_of_lt_faceLen hfin i.2 j.2 hij)
  · intro d hd
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hd
    obtain ⟨k, hk⟩ := (Quotient.exact hd).symm.exists_nat_pow_eq
    refine ⟨⟨k % R.faceLen d₀, Nat.mod_lt k (R.faceLen_pos hfin)⟩, Finset.mem_univ _, ?_⟩
    rw [R.pow_facePerm_mod_faceLen hfin k, hk]

/-- Euler's formula $|V| + |F| = 2 + |E|$ for a finite `2`-vertex-connected genus-zero planar map.
-/
theorem euler_formula_twoConnected
    {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {R : G.RotationScheme} (hP : IsPlanarMap R) (h2 : G.IsVertexConnected 2) :
    (Fintype.card V : ℤ) + (Fintype.card (FaceOrbit R) : ℤ) = 2 + (G.edgeFinset.card : ℤ) := by
  have hiso : isoCount G = 0 := isoCount_eq_zero_of_twoConnected h2
  have hcomp : compCount G = 1 := compCount_eq_one_of_twoConnected h2
  have hV : Nat.card V = Fintype.card V := Nat.card_eq_fintype_card
  have hE : Nat.card G.edgeSet = G.edgeFinset.card := by
    rw [Nat.card_eq_fintype_card, edgeFinset, Set.toFinset_card]
  have hF : permOrbitCount R.facePerm = Fintype.card (FaceOrbit R) := by
    rw [permOrbitCount_def, Nat.card_eq_fintype_card]
  rw [isPlanarMap_iff, rotationScheme_eulerChar_eq, rotationScheme_faceCount_eq, hiso, add_zero,
    hcomp, hV, hE, hF] at hP
  omega

private lemma isCycle_of_three_le_length_of_nodup_dropLast {V : Type*} {G : SimpleGraph V}
    {v : V} {c : G.Walk v v} (hlen : 3 ≤ c.length) (hnd : c.support.dropLast.Nodup) :
    c.IsCycle := by
  cases c with
  | nil => simp at hlen
  | @cons _ x _ h₁ q =>
    have hq_ne : q.support ≠ [] := Walk.support_ne_nil q
    have hdl : (Walk.cons h₁ q).support.dropLast = v :: q.support.dropLast := by
      rw [Walk.support_cons, List.dropLast_cons_of_ne_nil hq_ne]
    rw [hdl, List.nodup_cons] at hnd
    have hq_sup : q.support = q.support.dropLast ++ [v] := by
      conv_lhs => rw [← List.dropLast_append_getLast hq_ne]
      rw [Walk.getLast_support]
    have hq_nd : q.support.Nodup := by
      rw [hq_sup, List.nodup_append]
      exact ⟨hnd.2, List.nodup_singleton v, fun a ha b hb hab ↦ by
        simp only [List.mem_singleton] at hb
        subst hb; subst hab; exact hnd.1 ha⟩
    have hq_path : q.IsPath := Walk.IsPath.mk' hq_nd
    rw [Walk.cons_isCycle_iff]
    refine ⟨hq_path, fun hmem ↦ ?_⟩
    cases q with
    | nil => exact G.irrefl h₁
    | @cons _ y _ h₂ q' =>
      cases q' with
      | nil => simp at hlen
      | @cons _ z _ h₃ q'' =>
        rw [Walk.edges_cons, List.mem_cons] at hmem
        rcases hmem with heq | hmem'
        · rw [Sym2.eq_iff] at heq
          rcases heq with ⟨hvx, _⟩ | ⟨hvy, _⟩
          · exact G.ne_of_adj h₁ hvx
          · have hnd' := hq_path.support_nodup
            rw [Walk.support_cons, List.nodup_cons, Walk.support_cons, List.nodup_cons] at hnd'
            exact hnd'.2.1 (hvy ▸ q''.end_mem_support)
        · have hx_in : x ∈ (Walk.cons h₃ q'').support :=
            Walk.snd_mem_support_of_mem_edges (Walk.cons h₃ q'') hmem'
          have hnd' := hq_path.support_nodup
          rw [Walk.support_cons, List.nodup_cons] at hnd'
          exact hnd'.1 hx_in

/-- Every facial walk of a finite `2`-vertex-connected genus-zero planar map is realized by a
simple cycle of length `R.faceLen d` whose `support.dropLast` equals `R.faceWalk d`. -/
theorem exists_isCycle_of_faceWalk {V : Type*} [Finite V] {G : SimpleGraph V}
    {R : G.RotationScheme} (hP : IsPlanarMap R) (h2 : G.IsVertexConnected 2) (d : G.Dart) :
    ∃ c : G.Walk d.fst d.fst,
      c.IsCycle ∧ c.length = R.faceLen d ∧ c.support.dropLast = R.faceWalk d := by
  have hfin : R.HasFiniteFace d := R.hasFiniteFace_of_finite d
  obtain ⟨hnd, hlen3⟩ := hP.faceWalk_nodup_of_twoConnected h2 d
  let n := R.faceLen d
  let f : ℕ → G.Dart := fun k ↦ (R.facePerm ^ k) d
  have hbuild : ∀ m : ℕ, m ≤ n →
      ∃ w : G.Walk (f (n - m)).fst d.fst,
        w.length = m ∧
        w.support.dropLast = (List.range m).map (fun j ↦ (f (n - m + j)).fst) := by
    intro m
    induction m with
    | zero =>
      intro _
      have hfn : (f n).fst = d.fst := by
        dsimp only [f, n]; rw [R.pow_faceLen_facePerm hfin]
      refine ⟨Walk.nil.copy hfn.symm rfl, by simp, by simp⟩
    | succ m ih =>
      intro hmn
      obtain ⟨w, hwlen, hwdl⟩ := ih (by omega)
      have hstep : (f (n - (m + 1))).snd = (f (n - m)).fst := by
        have hidx : n - (m + 1) + 1 = n - m := by omega
        dsimp only [f]
        rw [← hidx, pow_succ', Equiv.Perm.mul_apply, R.fst_facePerm]
      have hadj : G.Adj (f (n - (m + 1))).fst (f (n - m)).fst :=
        hstep ▸ (f (n - (m + 1))).adj
      refine ⟨Walk.cons hadj w, by simp [hwlen], ?_⟩
      rw [Walk.support_cons, List.dropLast_cons_of_ne_nil (Walk.support_ne_nil w), hwdl,
        List.range_succ_eq_map, List.map_cons, List.map_map]
      simp only [add_zero, Function.comp_def, List.cons.injEq, true_and]
      refine List.map_congr_left fun j _ ↦ congrArg (fun k ↦ (f k).fst) (by omega)
  obtain ⟨w, hwlen, hwdl⟩ := hbuild n le_rfl
  have h0 : (f (n - n)).fst = d.fst := by simp [f]
  let c : G.Walk d.fst d.fst := w.copy h0 rfl
  have hclen : c.length = R.faceLen d := by simpa [c, n] using hwlen
  have hcdl : c.support.dropLast = R.faceWalk d := by
    rw [show c.support = w.support from Walk.support_copy w h0 rfl, hwdl]
    apply List.ext_getElem
    · simp only [List.length_map, List.length_range, R.length_faceWalk, n]
    · intro i hi₁ hi₂
      simp only [List.getElem_map, List.getElem_range, Nat.sub_self, zero_add, f]
      exact (R.getElem_faceWalk d hi₂).symm
  refine ⟨c, isCycle_of_three_le_length_of_nodup_dropLast ?_ ?_, hclen, hcdl⟩
  · rw [hclen, ← R.length_faceWalk]; exact hlen3
  · rwa [hcdl]

/-- Every face of a finite `2`-vertex-connected genus-zero planar map has length at least $3$. -/
theorem three_le_faceOrbitLen {V : Type*} [Finite V] {G : SimpleGraph V}
    {R : G.RotationScheme} (hP : IsPlanarMap R) (h2 : G.IsVertexConnected 2)
    (f : FaceOrbit R) : 3 ≤ faceOrbitLen R f := by
  refine Quotient.inductionOn f fun d ↦ ?_
  rw [faceOrbitLen_mk, ← R.length_faceWalk]
  exact (hP.faceWalk_nodup_of_twoConnected h2 d).2

/-- In a finite `2`-vertex-connected genus-zero planar map with no $(0 \bmod 4)$-cycle, no face has
length divisible by $4$. -/
theorem not_four_dvd_faceOrbitLen {V : Type*} [Finite V] {G : SimpleGraph V}
    {R : G.RotationScheme} (hP : IsPlanarMap R) (h2 : G.IsVertexConnected 2)
    (hcyc : ¬ HasCycleDivFour G) (f : FaceOrbit R) : ¬ 4 ∣ faceOrbitLen R f := by
  refine Quotient.inductionOn f fun d hdvd ↦ ?_
  obtain ⟨c, hc, hlen, -⟩ := exists_isCycle_of_faceWalk hP h2 d
  exact hcyc ⟨d.fst, c, hc, hlen ▸ hdvd⟩

/-- In a finite `2`-vertex-connected bipartite genus-zero planar map with no $(0 \bmod 4)$-cycle,
every face has length at least $6$. -/
theorem six_le_faceOrbitLen_of_colorable_two {V : Type*} [Finite V] {G : SimpleGraph V}
    {R : G.RotationScheme} (hP : IsPlanarMap R) (h2 : G.IsVertexConnected 2)
    (hbip : G.Colorable 2) (hcyc : ¬ HasCycleDivFour G) (f : FaceOrbit R) :
    6 ≤ faceOrbitLen R f := by
  refine Quotient.inductionOn f fun d ↦ ?_
  obtain ⟨c, hc, hlen, -⟩ := exists_isCycle_of_faceWalk hP h2 d
  have h3 : 3 ≤ c.length := hc.three_le_length
  have heven : Even c.length := isBipartite_iff_forall_walk_even.mp hbip d.fst c
  have hndvd : ¬ 4 ∣ c.length := fun hdvd ↦ hcyc ⟨d.fst, c, hc, hdvd⟩
  rw [faceOrbitLen_mk, ← hlen]
  obtain ⟨k, hk⟩ := heven
  omega

/-- König's characterization of bipartite graphs: a simple graph is $2$-colorable if and only if
it contains no simple cycle of odd length. -/
theorem colorable_two_iff_not_exists_odd_isCycle {V : Type*} {G : SimpleGraph V} :
    G.Colorable 2 ↔ ¬ ∃ (v : V) (c : G.Walk v v), c.IsCycle ∧ Odd c.length :=
  isBipartite_iff_not_exists_odd_isCycle

end FaceOrbits

/-! ### 3. Facial Separation in 2-Connected Planar Maps -/

section PlanarFacialSeparation

/-- **No Alternating 4-Tuple (2-connected version)**: in a finite `2`-vertex-connected planar map,
two distinct components of $G - V(F)$ cannot attach to four alternating vertices of a facial cycle
$F = R.\mathrm{faceWalk}\, d_0$. -/
theorem not_alternating_four_of_twoConnected {V : Type*} [Finite V] {G : SimpleGraph V}
    {R : G.RotationScheme} (hP : IsPlanarMap R) (h2 : G.IsVertexConnected 2) (d₀ : G.Dart)
    {C₁ C₂ : (G.induce {v : V | v ∈ R.faceWalk d₀}ᶜ).ConnectedComponent} (hC : C₁ ≠ C₂)
    {i₁ i₂ i₃ i₄ : ℕ} (hi12 : i₁ < i₂) (hi23 : i₂ < i₃) (hi34 : i₃ < i₄)
    (hi4 : i₄ < (R.faceWalk d₀).length)
    (h1 : ∃ w : ({v : V | v ∈ R.faceWalk d₀}ᶜ : Set V),
      (G.induce {v : V | v ∈ R.faceWalk d₀}ᶜ).connectedComponentMk w = C₁ ∧
      G.Adj ((R.faceWalk d₀)[i₁]'(by omega)) w.1)
    (h2' : ∃ w : ({v : V | v ∈ R.faceWalk d₀}ᶜ : Set V),
      (G.induce {v : V | v ∈ R.faceWalk d₀}ᶜ).connectedComponentMk w = C₂ ∧
      G.Adj ((R.faceWalk d₀)[i₂]'(by omega)) w.1)
    (h3 : ∃ w : ({v : V | v ∈ R.faceWalk d₀}ᶜ : Set V),
      (G.induce {v : V | v ∈ R.faceWalk d₀}ᶜ).connectedComponentMk w = C₁ ∧
      G.Adj ((R.faceWalk d₀)[i₃]'(by omega)) w.1)
    (h4 : ∃ w : ({v : V | v ∈ R.faceWalk d₀}ᶜ : Set V),
      (G.induce {v : V | v ∈ R.faceWalk d₀}ᶜ).connectedComponentMk w = C₂ ∧
      G.Adj ((R.faceWalk d₀)[i₄]'hi4) w.1) : False := by
  obtain ⟨hnd, hlen⟩ := hP.faceWalk_nodup_of_twoConnected h2 d₀
  have hcl : G.IsClosedSeqWalk (R.faceWalk d₀) :=
    R.isClosedSeqWalk_faceWalk (R.hasFiniteFace_of_finite d₀)
  let F := R.faceWalk d₀
  have hFlen : F.length = (R.faceWalk d₀).length := rfl
  let S : Set V := {v | v ∈ F}
  have hne13 : F[i₁]'(by omega) ≠ F[i₃]'(by omega) := fun h ↦ by
    have := hnd.getElem_inj_iff.mp h; omega
  have hne24 : F[i₂]'(by omega) ≠ F[i₄]'hi4 := fun h ↦ by
    have := hnd.getElem_inj_iff.mp h; omega
  obtain ⟨P, hP_path, hP_ne, hP_len2, hP_intC⟩ :=
    exists_path_through_component (S := S) C₁ (List.getElem_mem (by omega))
      (List.getElem_mem (by omega)) hne13 h1 (by
        obtain ⟨w, hw, ha⟩ := h3; exact ⟨w, hw, ha.symm⟩)
  obtain ⟨Q, hQ_path, hQ_ne, hQ_len2, hQ_intC⟩ :=
    exists_path_through_component (S := S) C₂ (List.getElem_mem (by omega))
      (List.getElem_mem hi4) hne24 h2' (by
        obtain ⟨w, hw, ha⟩ := h4; exact ⟨w, hw, ha.symm⟩)
  have hP_int : ∀ x ∈ P.support.tail.dropLast, x ∉ F := fun x hx ↦ (hP_intC x hx).1
  have hQ_int : ∀ x ∈ Q.support.tail.dropLast, x ∉ F := fun x hx ↦ (hQ_intC x hx).1
  have hP_edges : ∀ e ∈ P.edges, e ∉ cycleEdgeSet F := fun e he hmem ↦ by
    obtain ⟨x, hxe, hxint⟩ := exists_int_mem_of_mem_edges_of_two_le P he hP_len2
    induction e using Sym2.ind with
    | _ a b =>
      have hboth := mem_of_mem_cycleEdgeSet hmem
      simp only [Sym2.mem_iff] at hxe
      rcases hxe with rfl | rfl
      · exact hP_int _ hxint hboth.1
      · exact hP_int _ hxint hboth.2
  have hQ_edges : ∀ e ∈ Q.edges, e ∉ cycleEdgeSet F := fun e he hmem ↦ by
    obtain ⟨x, hxe, hxint⟩ := exists_int_mem_of_mem_edges_of_two_le Q he hQ_len2
    induction e using Sym2.ind with
    | _ a b =>
      have hboth := mem_of_mem_cycleEdgeSet hmem
      simp only [Sym2.mem_iff] at hxe
      rcases hxe with rfl | rfl
      · exact hQ_int _ hxint hboth.1
      · exact hQ_int _ hxint hboth.2
  have hdisj : ∀ x ∈ P.support.tail.dropLast, x ∉ Q.support := fun x hx hxQ ↦ by
    obtain ⟨hx_notF, hxC1⟩ := hP_intC x hx
    have hne2 : x ≠ F[i₂]'(by omega) := fun h ↦ hx_notF (h ▸ List.getElem_mem (by omega))
    have hne4 : x ≠ F[i₄]'hi4 := fun h ↦ hx_notF (h ▸ List.getElem_mem hi4)
    have hx_Qint : x ∈ Q.support.tail.dropLast := by
      have hcons : Q.support = (F[i₂]'(by omega)) :: Q.support.tail := walk_support_eq_cons_tail Q
      rw [hcons, List.mem_cons] at hxQ
      rcases hxQ with rfl | hxt
      · exact (hne2 rfl).elim
      · have hne_t : Q.support.tail ≠ [] := by
          intro hnil
          have hlen1 : Q.support.length = 1 := by rw [hcons, hnil]; rfl
          rw [Walk.length_support] at hlen1; omega
        have hlast_t : Q.support.tail.getLast hne_t = F[i₄]'hi4 := by
          have h1 : ((F[i₂]'(by omega)) :: Q.support.tail).getLast (by simp) =
              Q.support.tail.getLast hne_t := List.getLast_cons hne_t
          rw [← h1]
          have h2 : ((F[i₂]'(by omega)) :: Q.support.tail).getLast (by simp) =
              Q.support.getLast (Walk.support_ne_nil Q) := by simp only [← hcons]
          rw [h2, Walk.getLast_support]
        have ht_eq : Q.support.tail = Q.support.tail.dropLast ++ [F[i₄]'hi4] := by
          conv_lhs => rw [← List.dropLast_append_getLast hne_t]
          rw [hlast_t]
        rw [ht_eq, List.mem_append, List.mem_singleton] at hxt
        rcases hxt with h | rfl
        · exact h
        · exact (hne4 rfl).elim
    obtain ⟨_, hxC2⟩ := hQ_intC x hx_Qint
    exact hC (hxC1.symm.trans hxC2)
  obtain ⟨χ, hχ⟩ := hP.exists_cycle_side hcl hnd hlen
  have hP_col : χ (P.darts.head hP_ne) = false :=
    hχ.eq_false_of_faceWalk hnd hlen
      (by rw [walk_head_darts_fst P hP_ne]; exact List.getElem_mem (by omega))
      (hP_edges _ (walk_head_darts_edge_mem P hP_ne))
  have hQ_col : χ (Q.darts.head hQ_ne) = false :=
    hχ.eq_false_of_faceWalk hnd hlen
      (by rw [walk_head_darts_fst Q hQ_ne]; exact List.getElem_mem (by omega))
      (hQ_edges _ (walk_head_darts_edge_mem Q hQ_ne))
  exact hP.not_same_side_crossing_paths hcl hnd hlen hχ hi12 hi23 hi34 hi4
    P hP_path hP_ne hP_edges hP_int Q hQ_path hQ_ne hQ_edges hQ_int hdisj
    (hP_col.trans hQ_col.symm)

/-- In any finite genus-zero planar map `(G, R)` with a simple facial cycle `F = R.faceWalk d₀`,
a chord `G.Adj F[i] F[j]` (`i < j`, non-consecutive on `F`) separates every vertex `F[a]` on the
open arc `(i, j)` from every vertex `F[b]` on the complementary open arc `[0, i) ∪ (j, F.length)`
in `G - {F[i], F[j]}`. -/
theorem not_reachable_induce_of_faceWalk_chord {V : Type*} [Finite V] {G : SimpleGraph V}
    {R : G.RotationScheme} (hP : IsPlanarMap R) (d₀ : G.Dart)
    (hnd : (R.faceWalk d₀).Nodup) (hlen : 3 ≤ (R.faceWalk d₀).length)
    {i j a b : ℕ} (hi : i < (R.faceWalk d₀).length) (hj : j < (R.faceWalk d₀).length)
    (hij : i < j)
    (hnot : s((R.faceWalk d₀)[i]'hi, (R.faceWalk d₀)[j]'hj) ∉ cycleEdgeSet (R.faceWalk d₀))
    (hadj : G.Adj ((R.faceWalk d₀)[i]'hi) ((R.faceWalk d₀)[j]'hj))
    (ha : a < (R.faceWalk d₀).length) (hb : b < (R.faceWalk d₀).length)
    (ha_in : i < a ∧ a < j) (hb_out : b < i ∨ j < b)
    (ha_notS : (R.faceWalk d₀)[a]'ha ∉ ({(R.faceWalk d₀)[i]'hi, (R.faceWalk d₀)[j]'hj} : Set V))
    (hb_notS : (R.faceWalk d₀)[b]'hb ∉ ({(R.faceWalk d₀)[i]'hi, (R.faceWalk d₀)[j]'hj} : Set V)) :
    ¬ (G.induce ({(R.faceWalk d₀)[i]'hi, (R.faceWalk d₀)[j]'hj}ᶜ : Set V)).Reachable
      ⟨(R.faceWalk d₀)[a]'ha, ha_notS⟩ ⟨(R.faceWalk d₀)[b]'hb, hb_notS⟩ := by
  classical
  intro hreach
  have hcl : G.IsClosedSeqWalk (R.faceWalk d₀) :=
    R.isClosedSeqWalk_faceWalk (R.hasFiniteFace_of_finite d₀)
  let F := R.faceWalk d₀
  let S : Set V := {F[i]'hi, F[j]'hj}
  let A₁ : Set V := {x | ∃ k, ∃ hk : k < F.length, i < k ∧ k < j ∧ x = F[k]'hk}
  let A₂ : Set V := {x | ∃ k, ∃ hk : k < F.length, (k < i ∨ j < k) ∧ x = F[k]'hk}
  have ha_mem : F[a]'ha ∈ A₁ := ⟨a, ha, ha_in.1, ha_in.2, rfl⟩
  have hb_mem : F[b]'hb ∈ A₂ := ⟨b, hb, hb_out, rfl⟩
  obtain ⟨p_ind⟩ := hreach
  let p₀ : G.Walk (F[a]'ha) (F[b]'hb) := liftInduceWalk p_ind
  have hp₀ : ∀ x ∈ p₀.support, x ∉ S := fun x hx ↦ liftInduceWalk_mem p_ind hx
  obtain ⟨w₂, q₁, hw₂, hq₁_drop, hq₁_sub⟩ := exists_first_hit_walk p₀ hb_mem
  obtain ⟨w₁, q₂rev, hw₁, hq₂_drop, hq₂_sub⟩ := exists_first_hit_walk q₁.reverse ha_mem
  let q₂ : G.Walk w₁ w₂ := q₂rev.reverse
  let Q : G.Walk w₁ w₂ := q₂.toPath.1
  have hQ_path : Q.IsPath := q₂.toPath.2
  obtain ⟨k₁, hk₁, hk1_gt, hk1_lt, rfl⟩ := hw₁
  obtain ⟨k₂, hk₂, hk2_out, rfl⟩ := hw₂
  have hne_k12 : F[k₁]'hk₁ ≠ F[k₂]'hk₂ := fun h ↦ by
    have := hnd.getElem_inj_iff.mp h; omega
  have hQ_ne : Q.darts ≠ [] := fun hnil ↦
    hne_k12 (Walk.eq_of_length_eq_zero
      (by simpa [Walk.length_darts] using congrArg List.length hnil))
  have hQ_int : ∀ x ∈ Q.support.tail.dropLast, x ∉ F := by
    intro x hx hxF
    have hx_q2 : x ∈ q₂.support.tail.dropLast := toPath_int_subset_int q₂ hx
    have hx_q2_mem : x ∈ q₂.support := List.mem_of_mem_tail (List.dropLast_subset _ hx_q2)
    have hx_q1_mem : x ∈ q₁.support := by
      have h1 : x ∈ q₂rev.support := by rwa [Walk.support_reverse, List.mem_reverse] at hx_q2_mem
      have h2 : x ∈ q₁.reverse.support := hq₂_sub x h1
      rwa [Walk.support_reverse, List.mem_reverse] at h2
    have hx_notS : x ∉ S := hp₀ x (hq₁_sub x hx_q1_mem)
    obtain ⟨m, hm, rfl⟩ := List.mem_iff_getElem.mp hxF
    have hm_nei : m ≠ i := fun h ↦ hx_notS (Or.inl (by subst h; rfl))
    have hm_nej : m ≠ j := fun h ↦ hx_notS (Or.inr (by subst h; rfl))
    by_cases hm_in : i < m ∧ m < j
    · have hx_q2rev_drop : F[m]'hm ∈ q₂rev.support.dropLast := by
        have hx_in_tail : F[m]'hm ∈ q₂.support.tail := List.dropLast_subset _ hx_q2
        have hrev_tail : q₂.support.tail = q₂rev.support.dropLast.reverse := by
          rw [show q₂ = q₂rev.reverse from rfl, Walk.support_reverse, List.tail_reverse]
        rwa [hrev_tail, List.mem_reverse] at hx_in_tail
      exact hq₂_drop _ hx_q2rev_drop ⟨m, hm, hm_in.1, hm_in.2, rfl⟩
    · have hm_out : m < i ∨ j < m := by omega
      have hne_end : F[m]'hm ≠ F[k₂]'hk₂ := (ne_endpoints_of_mem_path_int hQ_path hx).2
      have hq1_eq : q₁.support = q₁.support.dropLast ++ [F[k₂]'hk₂] := by
        conv_lhs => rw [← List.dropLast_append_getLast (Walk.support_ne_nil q₁)]
        rw [Walk.getLast_support]
      rw [hq1_eq, List.mem_append, List.mem_singleton] at hx_q1_mem
      rcases hx_q1_mem with hdrop | hend
      · exact hq₁_drop _ hdrop ⟨m, hm, hm_out, rfl⟩
      · exact hne_end hend
  have hQ_edges : ∀ e ∈ Q.edges, e ∉ cycleEdgeSet F := by
    intro e he hmem
    by_cases hlen2 : 2 ≤ Q.length
    · obtain ⟨x, hxe, hxint⟩ := exists_int_mem_of_mem_edges_of_two_le Q he hlen2
      induction e using Sym2.ind with
      | _ u' v' =>
        have hboth := mem_of_mem_cycleEdgeSet hmem
        simp only [Sym2.mem_iff] at hxe
        rcases hxe with rfl | rfl
        · exact hQ_int _ hxint hboth.1
        · exact hQ_int _ hxint hboth.2
    · have hlen1 : Q.length = 1 := by
        have : 0 < Q.length := by
          rw [← Walk.length_darts]; exact List.length_pos_iff_ne_nil.mpr hQ_ne
        omega
      rw [walk_edge_of_length_one Q hlen1 he] at hmem
      rcases (mem_cycleEdgeSet_getElem_iff hnd hlen hk₁ hk₂).mp hmem with h1 | h2
      · rw [Nat.mod_eq_of_lt (by omega)] at h1; omega
      · rcases hk2_out with hk2_lt | hk2_gt
        · rw [Nat.mod_eq_of_lt (by omega)] at h2; omega
        · by_cases hlast : k₂ + 1 < F.length
          · rw [Nat.mod_eq_of_lt hlast] at h2; omega
          · rw [show k₂ + 1 = F.length by omega, Nat.mod_self] at h2; omega
  obtain ⟨χ, hχ⟩ := hP.exists_cycle_side hcl hnd hlen
  let P : G.Walk (F[i]'hi) (F[j]'hj) := Walk.cons hadj Walk.nil
  have hP_path : P.IsPath := Walk.IsPath.cons Walk.IsPath.nil (by simp [F, hadj.ne])
  have hP_ne : P.darts ≠ [] := by simp [P]
  have hP_edges : ∀ e ∈ P.edges, e ∉ cycleEdgeSet F := fun e he ↦ by
    simp only [P, Walk.edges_cons, Walk.edges_nil, List.mem_singleton] at he
    exact he ▸ hnot
  have hP_int : ∀ x ∈ P.support.tail.dropLast, x ∉ F := by simp [P]
  have hP_col : χ (P.darts.head hP_ne) = false :=
    hχ.eq_false_of_faceWalk hnd hlen
      (by rw [walk_head_darts_fst P hP_ne]; exact List.getElem_mem hi)
      (hP_edges _ (walk_head_darts_edge_mem P hP_ne))
  rcases hk2_out with hk2_lt | hk2_gt
  · let Qr := Q.reverse
    have hQr_ne : Qr.darts ≠ [] := by simp [Qr, Walk.darts_reverse, hQ_ne]
    have hQr_edges : ∀ e ∈ Qr.edges, e ∉ cycleEdgeSet F := fun e he ↦ by
      rw [Walk.edges_reverse, List.mem_reverse] at he; exact hQ_edges e he
    have hQr_int : ∀ x ∈ Qr.support.tail.dropLast, x ∉ F := fun x hx ↦ by
      rw [Walk.support_reverse, List.tail_reverse, List.dropLast_reverse, List.tail_dropLast,
        List.mem_reverse] at hx
      exact hQ_int x hx
    have hQr_col : χ (Qr.darts.head hQr_ne) = false :=
      hχ.eq_false_of_faceWalk hnd hlen
        (by rw [walk_head_darts_fst Qr hQr_ne]; exact List.getElem_mem hk₂)
        (hQr_edges _ (walk_head_darts_edge_mem Qr hQr_ne))
    have hdisj : ∀ x ∈ Qr.support.tail.dropLast, x ∉ P.support := fun x hx hmem ↦ by
      simp only [P, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
        or_false] at hmem
      rcases hmem with rfl | rfl
      · exact hQr_int _ hx (List.getElem_mem hi)
      · exact hQr_int _ hx (List.getElem_mem hj)
    exact hP.not_same_side_crossing_paths hcl hnd hlen hχ hk2_lt hk1_gt hk1_lt hj
      Qr hQ_path.reverse hQr_ne hQr_edges hQr_int P hP_path hP_ne hP_edges hP_int hdisj
      (hQr_col.trans hP_col.symm)
  · have hQ_col : χ (Q.darts.head hQ_ne) = false :=
      hχ.eq_false_of_faceWalk hnd hlen
        (by rw [walk_head_darts_fst Q hQ_ne]; exact List.getElem_mem hk₁)
        (hQ_edges _ (walk_head_darts_edge_mem Q hQ_ne))
    exact hP.not_same_side_crossing_paths hcl hnd hlen hχ hk1_gt hk1_lt hk2_gt hk₂
      P hP_path hP_ne hP_edges hP_int Q hQ_path hQ_ne hQ_edges hQ_int (by simp [P])
      (hP_col.trans hQ_col.symm)

/-- In a finite `2`-vertex-connected planar map `(G, R)`, any chord of a facial cycle `F` between
non-consecutive vertices `F[i]` and `F[j]` (`i < j`) yields a `2`-cut `{F[i], F[j]}` separating
the two open arcs of `F`. -/
theorem exists_twoCut_of_faceWalk_chord {V : Type*} [Finite V] {G : SimpleGraph V}
    {R : G.RotationScheme} (hP : IsPlanarMap R) (h2 : G.IsVertexConnected 2) (d₀ : G.Dart)
    {i j : ℕ} (hi : i < (R.faceWalk d₀).length) (hj : j < (R.faceWalk d₀).length) (hij : i < j)
    (hnot : s((R.faceWalk d₀)[i]'hi, (R.faceWalk d₀)[j]'hj) ∉ cycleEdgeSet (R.faceWalk d₀))
    (hadj : G.Adj ((R.faceWalk d₀)[i]'hi) ((R.faceWalk d₀)[j]'hj)) :
    ∃ (a b : V) (ha : a ∉ ({(R.faceWalk d₀)[i]'hi, (R.faceWalk d₀)[j]'hj} : Set V))
      (hb : b ∉ ({(R.faceWalk d₀)[i]'hi, (R.faceWalk d₀)[j]'hj} : Set V)),
      ¬ (G.induce ({(R.faceWalk d₀)[i]'hi, (R.faceWalk d₀)[j]'hj}ᶜ : Set V)).Reachable
        ⟨a, ha⟩ ⟨b, hb⟩ := by
  obtain ⟨hnd, hlen⟩ := hP.faceWalk_nodup_of_twoConnected h2 d₀
  have hnc := (mem_cycleEdgeSet_getElem_iff hnd hlen hi hj).not.mp hnot
  push Not at hnc
  have hj_gt : i + 1 < j := by
    have : (i + 1) % (R.faceWalk d₀).length = i + 1 := Nat.mod_eq_of_lt (by omega)
    have hne : i + 1 ≠ j := this ▸ hnc.1
    omega
  have hnot_wrap : ¬ (i = 0 ∧ j = (R.faceWalk d₀).length - 1) := by
    rintro ⟨rfl, hj_eq⟩
    have : (j + 1) % (R.faceWalk d₀).length = 0 := by
      rw [hj_eq, Nat.sub_add_cancel (by omega), Nat.mod_self]
    exact hnc.2 this
  let a : ℕ := i + 1
  have ha : a < (R.faceWalk d₀).length := by omega
  let b : ℕ := if 0 < i then 0 else (R.faceWalk d₀).length - 1
  have hb : b < (R.faceWalk d₀).length := by dsimp only [b]; split_ifs <;> omega
  have hb_out : b < i ∨ j < b := by dsimp only [b]; split_ifs <;> omega
  have ha_notS : (R.faceWalk d₀)[a]'ha ∉
      ({(R.faceWalk d₀)[i]'hi, (R.faceWalk d₀)[j]'hj} : Set V) := by
    rintro (h | h) <;> (have := hnd.getElem_inj_iff.mp h; omega)
  have hb_notS : (R.faceWalk d₀)[b]'hb ∉
      ({(R.faceWalk d₀)[i]'hi, (R.faceWalk d₀)[j]'hj} : Set V) := by
    rintro (h | h) <;> (have := hnd.getElem_inj_iff.mp h; omega)
  exact ⟨(R.faceWalk d₀)[a]'ha, (R.faceWalk d₀)[b]'hb, ha_notS, hb_notS,
    not_reachable_induce_of_faceWalk_chord hP d₀ hnd hlen hi hj hij hnot hadj ha hb
      ⟨by omega, hj_gt⟩ hb_out ha_notS hb_notS⟩

/-- Splicing two new elements `true, false` into a permutation right after distinct `a₁, a₂`. -/
private def spliceTwo {α : Type*} [DecidableEq α] (f : Equiv.Perm α) {a₁ a₂ : α}
    (hne : a₁ ≠ a₂) : Equiv.Perm (α ⊕ Bool) where
  toFun
    | .inl y => if y = a₁ then .inr true else if y = a₂ then .inr false else .inl (f y)
    | .inr true => .inl (f a₁)
    | .inr false => .inl (f a₂)
  invFun
    | .inl y => if y = f a₁ then .inr true else if y = f a₂ then .inr false else .inl (f.symm y)
    | .inr true => .inl a₁
    | .inr false => .inl a₂
  left_inv := by
    have hne' : f a₁ ≠ f a₂ := fun h ↦ hne (f.injective h)
    rintro (y | (_ | _))
    · by_cases h1 : y = a₁
      · subst h1; simp
      · by_cases h2 : y = a₂
        · subst h2; simp [hne.symm]
        · have hf1 : f y ≠ f a₁ := fun h ↦ h1 (f.injective h)
          have hf2 : f y ≠ f a₂ := fun h ↦ h2 (f.injective h)
          simp [h1, h2, hf1, hf2]
    · simp [hne'.symm]
    · simp
  right_inv := by
    have hne' : f a₁ ≠ f a₂ := fun h ↦ hne (f.injective h)
    rintro (y | (_ | _))
    · by_cases h1 : y = f a₁
      · subst h1; simp
      · by_cases h2 : y = f a₂
        · subst h2; simp [hne'.symm]
        · have hf1 : f.symm y ≠ a₁ := fun h ↦ h1 (by rw [← h, Equiv.apply_symm_apply])
          have hf2 : f.symm y ≠ a₂ := fun h ↦ h2 (by rw [← h, Equiv.apply_symm_apply])
          simp [h1, h2, hf1, hf2]
    · simp [hne.symm]
    · simp

private lemma spliceTwo_sameCycle {α : Type*} [DecidableEq α] (f : Equiv.Perm α) {a₁ a₂ : α}
    (hne : a₁ ≠ a₂) :
    (∀ x y : α, f.SameCycle x y → (spliceTwo f hne).SameCycle (.inl x) (.inl y)) ∧
    (spliceTwo f hne).SameCycle (.inl a₁) (.inr true) ∧
    (spliceTwo f hne).SameCycle (.inl a₂) (.inr false) := by
  let g := spliceTwo f hne
  have hstep : ∀ x : α, g.SameCycle (.inl x) (.inl (f x)) := fun x ↦ by
    by_cases h1 : x = a₁
    · subst x; exact ⟨2, by change g (g (.inl a₁)) = .inl (f a₁); simp [g, spliceTwo]⟩
    · by_cases h2 : x = a₂
      · subst x
        exact ⟨2, by change g (g (.inl a₂)) = .inl (f a₂); simp [g, spliceTwo, hne.symm]⟩
      · exact ⟨1, by change g (.inl x) = .inl (f x); simp [g, spliceTwo, h1, h2]⟩
  have hpow : ∀ (x : α) (k : ℤ), g.SameCycle (.inl x) (.inl ((f ^ k) x)) := fun x k ↦ by
    induction k using Int.induction_on with
    | zero => exact .rfl
    | succ n ih =>
      rw [add_comm, zpow_add, zpow_one, Equiv.Perm.mul_apply]; exact ih.trans (hstep _)
    | pred n ih =>
      have h1 := hstep ((f ^ (-((n : ℤ) + 1))) x)
      have h2 : f ((f ^ (-((n : ℤ) + 1))) x) = (f ^ (-(n : ℤ))) x := by
        change (f ^ (1 : ℤ) * f ^ (-((n : ℤ) + 1))) x = _; rw [← zpow_add]; congr 2; omega
      rw [h2] at h1
      rw [show -(n : ℤ) - 1 = -((n : ℤ) + 1) by omega]
      exact ih.trans h1.symm
  exact ⟨fun x y ⟨k, hk⟩ ↦ hk ▸ hpow x k,
    ⟨1, by change g (.inl a₁) = .inr true; simp [g, spliceTwo]⟩,
    ⟨1, by change g (.inl a₂) = .inr false; simp [g, spliceTwo, hne.symm]⟩⟩

private lemma addChordGraph_adj_iff {V : Type*} (G : SimpleGraph V) {u v : V} (hne : u ≠ v)
    (a b : V) :
    (G ⊔ SimpleGraph.fromEdgeSet {s(u, v)}).Adj a b ↔
      G.Adj a b ∨ (a = u ∧ b = v) ∨ (a = v ∧ b = u) := by
  simp only [sup_adj, fromEdgeSet_adj, Set.mem_singleton_iff, Sym2.eq_iff]
  exact ⟨by rintro (h | ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, _⟩) <;> tauto,
    by rintro (h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
       · exact Or.inl h
       · exact Or.inr ⟨Or.inl ⟨rfl, rfl⟩, hne⟩
       · exact Or.inr ⟨Or.inr ⟨rfl, rfl⟩, hne.symm⟩⟩

private lemma addChordRot_exists {V : Type*} {G : SimpleGraph V} (R : G.RotationScheme)
    (e₁ e₂ : G.Dart) (hne : e₁.snd ≠ e₂.snd) (hnadj : ¬ G.Adj e₁.snd e₂.snd) :
    let G' := G ⊔ SimpleGraph.fromEdgeSet {s(e₁.snd, e₂.snd)}
    let lift : G.Dart → G'.Dart := fun d ↦
      ⟨d.toProd, (addChordGraph_adj_iff G hne _ _).mpr (Or.inl d.adj)⟩
    let dnew : G'.Dart :=
      ⟨(e₁.snd, e₂.snd), (addChordGraph_adj_iff G hne _ _).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩
    ∃ R' : G'.RotationScheme,
      R'.rot dnew = lift (R.rot e₁.symm) ∧
      R'.rot dnew.symm = lift (R.rot e₂.symm) ∧
      R'.rot (lift e₁.symm) = dnew ∧
      R'.rot (lift e₂.symm) = dnew.symm ∧
      (∀ d : G.Dart, d ≠ e₁.symm → d ≠ e₂.symm → R'.rot (lift d) = lift (R.rot d)) := by
  classical
  let G' : SimpleGraph V := G ⊔ SimpleGraph.fromEdgeSet {s(e₁.snd, e₂.snd)}
  let lift : G.Dart → G'.Dart := fun d ↦
    ⟨d.toProd, (addChordGraph_adj_iff G hne _ _).mpr (Or.inl d.adj)⟩
  let dnew : G'.Dart :=
    ⟨(e₁.snd, e₂.snd), (addChordGraph_adj_iff G hne _ _).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩
  have hnot_vu : ¬ G.Adj e₂.snd e₁.snd := fun h ↦ hnadj h.symm
  let sp : G'.Dart ≃ G.Dart ⊕ Bool :=
    { toFun := fun d ↦
        if h : G.Adj d.fst d.snd then .inl ⟨d.toProd, h⟩
        else if d.fst = e₁.snd ∧ d.snd = e₂.snd then .inr true else .inr false
      invFun := fun | .inl d => lift d | .inr true => dnew | .inr false => dnew.symm
      left_inv := fun d ↦ by
        rcases (addChordGraph_adj_iff G hne d.fst d.snd).mp d.adj with
          h | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · simp only [h, ↓reduceDIte]; exact Dart.ext _ _ rfl
        · simp only [h1, h2, hnadj, ↓reduceDIte, and_self, ↓reduceIte]
          exact Dart.ext _ _ (Prod.ext h1.symm h2.symm)
        · have hna : ¬ G.Adj d.fst d.snd := by rw [h1, h2]; exact hnot_vu
          have hne1 : ¬ (d.fst = e₁.snd ∧ d.snd = e₂.snd) := fun ⟨hu, _⟩ ↦ hne (hu.symm.trans h1)
          simp only [hna, ↓reduceDIte, hne1, ↓reduceIte]
          exact Dart.ext _ _ (Prod.ext h1.symm h2.symm)
      right_inv := by
        rintro (d | (_ | _))
        · simp [lift, d.adj]
        · simp [dnew, hnot_vu, hne.symm]
        · simp [dnew, hnadj] }
  have hsp_lift : ∀ d : G.Dart, sp (lift d) = .inl d := fun d ↦ by simp [sp, lift, d.adj]
  have hsp_new : sp dnew = .inr true := by simp [sp, dnew, hnadj]
  have hsp_symm : sp dnew.symm = .inr false := by simp [sp, dnew, hnot_vu, hne.symm]
  have ha_ne : e₁.symm ≠ e₂.symm := fun h ↦ hne (congrArg (fun z : G.Dart ↦ z.fst) h)
  let p := spliceTwo R.rot ha_ne
  let R' : G'.RotationScheme :=
    { rot := sp.symm.permCongr p
      fst_rot := fun d ↦ by
        rcases hd : sp d with d0 | (_ | _)
        · have hdeq : d = lift d0 := by
            have := congrArg sp.symm hd; rwa [sp.symm_apply_apply] at this
          subst hdeq
          change (sp.symm (p (sp (lift d0)))).fst = d0.fst; rw [hsp_lift]
          by_cases h1 : d0 = e₁.symm
          · subst h1; simp [p, spliceTwo, sp, dnew]
          · by_cases h2 : d0 = e₂.symm
            · subst h2; simp [p, spliceTwo, ha_ne.symm, sp, dnew]
            · simp only [p, spliceTwo, h1, h2, ↓reduceIte, Equiv.coe_fn_mk]; exact R.fst_rot d0
        · have hdeq : d = dnew.symm := by
            have := congrArg sp.symm hd; rwa [sp.symm_apply_apply] at this
          subst hdeq
          change (sp.symm (p (sp dnew.symm))).fst = e₂.snd; rw [hsp_symm]
          exact R.fst_rot e₂.symm
        · have hdeq : d = dnew := by
            have := congrArg sp.symm hd; rwa [sp.symm_apply_apply] at this
          subst hdeq
          change (sp.symm (p (sp dnew))).fst = e₁.snd; rw [hsp_new]
          exact R.fst_rot e₁.symm
      sameCycle_of_fst_eq := fun {x y} hfst ↦ by
        have hs := spliceTwo_sameCycle R.rot ha_ne
        have hxf : ∀ z : G'.Dart, (sp z = .inr true → z.fst = e₁.snd) ∧
            (sp z = .inr false → z.fst = e₂.snd) ∧ (∀ d0, sp z = .inl d0 → z.fst = d0.fst) :=
          fun z ↦
            ⟨fun h ↦ by
              have hz := congrArg sp.symm h; rw [sp.symm_apply_apply] at hz; rw [hz]; rfl,
             fun h ↦ by
              have hz := congrArg sp.symm h; rw [sp.symm_apply_apply] at hz; rw [hz]; rfl,
             fun d0 h ↦ by
              have hz := congrArg sp.symm h; rw [sp.symm_apply_apply] at hz; rw [hz]; rfl⟩
        have hsc_p : p.SameCycle (sp x) (sp y) := by
          rcases hx : sp x with dx | (_ | _) <;> rcases hy : sp y with dy | (_ | _)
          · exact hs.1 dx dy (R.sameCycle_of_fst_eq
              (((hxf x).2.2 dx hx).symm.trans (hfst.trans ((hxf y).2.2 dy hy))))
          · exact (hs.1 dx e₂.symm (R.sameCycle_of_fst_eq
              (((hxf x).2.2 dx hx).symm.trans (hfst.trans ((hxf y).2.1 hy))))).trans hs.2.2
          · exact (hs.1 dx e₁.symm (R.sameCycle_of_fst_eq
              (((hxf x).2.2 dx hx).symm.trans (hfst.trans ((hxf y).1 hy))))).trans hs.2.1
          · exact hs.2.2.symm.trans (hs.1 e₂.symm dy (R.sameCycle_of_fst_eq
              (((hxf x).2.1 hx).symm.trans (hfst.trans ((hxf y).2.2 dy hy)))))
          · exact .rfl
          · exact (hne.symm (((hxf x).2.1 hx).symm.trans (hfst.trans ((hxf y).1 hy)))).elim
          · exact hs.2.1.symm.trans (hs.1 e₁.symm dy (R.sameCycle_of_fst_eq
              (((hxf x).1 hx).symm.trans (hfst.trans ((hxf y).2.2 dy hy)))))
          · exact (hne (((hxf x).1 hx).symm.trans (hfst.trans ((hxf y).2.1 hy)))).elim
          · exact .rfl
        obtain ⟨k, hk⟩ := hsc_p
        refine ⟨k, ?_⟩
        have hpow : (sp.symm.permCongr p) ^ k = sp.symm.permCongr (p ^ k) :=
          (map_zpow (Equiv.permCongrHom sp.symm) p k).symm
        rw [hpow, Equiv.permCongr_apply, Equiv.symm_symm, hk, sp.symm_apply_apply] }
  refine ⟨R', ?_, ?_, ?_, ?_, ?_⟩
  · change sp.symm (p (sp dnew)) = _; rw [hsp_new]; rfl
  · change sp.symm (p (sp dnew.symm)) = _; rw [hsp_symm]; rfl
  · change sp.symm (p (sp (lift e₁.symm))) = _; rw [hsp_lift]; simp [p, spliceTwo, sp]; rfl
  · change sp.symm (p (sp (lift e₂.symm))) = _
    rw [hsp_lift]; simp [p, spliceTwo, ha_ne.symm, sp]; rfl
  · intro d h1 h2
    change sp.symm (p (sp (lift d))) = _; rw [hsp_lift]; simp [p, spliceTwo, h1, h2, sp]; rfl

/-- Insert a chord edge `s(e₁.snd, e₂.snd)` into face `d₂` (at corners `e₁, e₂`), preserving
`IsPlanarMap` and leaving any distinct face `d₁` completely unchanged. -/
private lemma exists_addFaceChord_isPlanarMap {V : Type*} [Finite V] {G : SimpleGraph V}
    {R : G.RotationScheme} (hP : IsPlanarMap R) (hconn : G.Connected)
    (d₁ d₂ e₁ e₂ : G.Dart) (hne_face : ¬ R.facePerm.SameCycle d₁ d₂)
    (he₁ : R.facePerm.SameCycle d₂ e₁) (he₂ : R.facePerm.SameCycle d₂ e₂)
    (hne : e₁.snd ≠ e₂.snd) (hnadj : ¬ G.Adj e₁.snd e₂.snd) :
    let G' := G ⊔ SimpleGraph.fromEdgeSet {s(e₁.snd, e₂.snd)}
    ∃ (R' : G'.RotationScheme) (d₁' : G'.Dart),
      IsPlanarMap R' ∧ R'.faceWalk d₁' = R.faceWalk d₁ := by
  classical
  have _ : Finite G.Dart := Finite.of_injective Dart.toProd Dart.toProd_injective
  let G' : SimpleGraph V := G ⊔ SimpleGraph.fromEdgeSet {s(e₁.snd, e₂.snd)}
  have _ : Finite G'.Dart := Finite.of_injective Dart.toProd Dart.toProd_injective
  let lift : G.Dart → G'.Dart := fun d ↦
    ⟨d.toProd, (addChordGraph_adj_iff G hne _ _).mpr (Or.inl d.adj)⟩
  have hlift_inj : Function.Injective lift := fun _ _ h ↦
    Dart.ext _ _ (congrArg (fun z : G'.Dart ↦ z.toProd) h)
  let dnew : G'.Dart :=
    ⟨(e₁.snd, e₂.snd), (addChordGraph_adj_iff G hne _ _).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩
  obtain ⟨R', hrot_new, hrot_new_s, hrot_e1, hrot_e2, hrot_ne⟩ :=
    addChordRot_exists R e₁ e₂ hne hnadj
  have hfp_ne : ∀ {d : G.Dart}, d ≠ e₁ → d ≠ e₂ →
      R'.facePerm (lift d) = lift (R.facePerm d) := fun {d} h1 h2 ↦ by
    rw [RotationScheme.facePerm_apply]
    exact hrot_ne d.symm (fun h ↦ h1 (by have := congrArg Dart.symm h; simpa using this))
      (fun h ↦ h2 (by have := congrArg Dart.symm h; simpa using this))
  have hnot_sc : ¬ R'.facePerm.SameCycle dnew dnew.symm := by
    have hdne : e₂ ≠ e₁ := fun h ↦ hne (congrArg (fun z : G.Dart ↦ z.snd) h).symm
    have hex : ∃ n : ℕ, 0 < n ∧ (R.facePerm ^ n) e₂ = e₁ := by
      obtain ⟨n, hn⟩ := (he₂.symm.trans he₁).exists_nat_pow_eq
      rcases Nat.eq_zero_or_pos n with rfl | hpos
      · exact (hdne hn).elim
      · exact ⟨n, hpos, hn⟩
    let n := Nat.find hex
    have hn_pos : 0 < n := (Nat.find_spec hex).1
    have hn_eq : (R.facePerm ^ n) e₂ = e₁ := (Nat.find_spec hex).2
    have hn_min : ∀ k : ℕ, 0 < k → k < n →
        (R.facePerm ^ k) e₂ ≠ e₁ ∧ (R.facePerm ^ k) e₂ ≠ e₂ := fun k hk0 hkn ↦
      ⟨fun h ↦ Nat.find_min hex hkn ⟨hk0, h⟩, fun h ↦
        Nat.find_min hex (show n - k < n by omega) ⟨by omega, by
          rw [← h, ← Equiv.Perm.mul_apply, ← pow_add, Nat.sub_add_cancel hkn.le, hn_eq]⟩⟩
    have hpow_le : ∀ k : ℕ, 1 ≤ k → k ≤ n →
        (R'.facePerm ^ k) dnew = lift ((R.facePerm ^ k) e₂) := by
      intro k hk1 hkn
      induction k with
      | zero => omega
      | succ j ih =>
        rcases Nat.eq_zero_or_pos j with rfl | hjpos
        · rw [pow_one, pow_one, RotationScheme.facePerm_apply, RotationScheme.facePerm_apply]
          exact hrot_new_s
        · rw [pow_succ', Equiv.Perm.mul_apply, ih hjpos (by omega)]
          have hj := hn_min j hjpos (by omega)
          rw [hfp_ne hj.1 hj.2, ← Equiv.Perm.mul_apply, ← pow_succ']
    have hper : (R'.facePerm ^ (n + 1)) dnew = dnew := by
      rw [pow_succ', Equiv.Perm.mul_apply, hpow_le n hn_pos le_rfl, hn_eq]; exact hrot_e1
    have hmul : ∀ q : ℕ, (R'.facePerm ^ ((n + 1) * q)) dnew = dnew := fun q ↦ by
      induction q with
      | zero => simp
      | succ q ih => rw [Nat.mul_succ, pow_add, Equiv.Perm.mul_apply, hper, ih]
    intro hsc
    obtain ⟨r, hr⟩ := hsc.exists_nat_pow_eq
    have hrem : (R'.facePerm ^ (r % (n + 1))) dnew = dnew.symm := by
      have hdiv : r = r % (n + 1) + (n + 1) * (r / (n + 1)) := by
        have := Nat.div_add_mod r (n + 1); omega
      rw [← hr]; conv_rhs => rw [hdiv, pow_add, Equiv.Perm.mul_apply, hmul]
    have hlt := Nat.mod_lt r (show 0 < n + 1 by omega)
    rcases Nat.eq_zero_or_pos (r % (n + 1)) with h0 | hpos
    · rw [h0, pow_zero] at hrem; exact dnew.symm_ne hrem.symm
    · rw [hpow_le (r % (n + 1)) hpos (by omega)] at hrem
      have hf : ((R.facePerm ^ (r % (n + 1))) e₂).fst = e₂.snd :=
        congrArg (fun z : G'.Dart ↦ z.fst) hrem
      have hs : ((R.facePerm ^ (r % (n + 1))) e₂).snd = e₁.snd :=
        congrArg (fun z : G'.Dart ↦ z.snd) hrem
      exact hnadj (hf ▸ hs ▸ ((R.facePerm ^ (r % (n + 1))) e₂).adj).symm
  have hdel_eq : G'.deleteEdges {dnew.edge} = G := by
    ext a b
    dsimp only [G', dnew]
    simp only [deleteEdges_adj, addChordGraph_adj_iff G hne, Set.mem_singleton_iff,
      Dart.edge_mk, Sym2.eq_iff]
    exact ⟨fun ⟨h, hnot⟩ ↦ h.elim id (fun h' ↦ (hnot h').elim), fun hab ↦ ⟨Or.inl hab, by
      rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩); · exact hnadj hab
      · exact hnadj hab.symm⟩⟩
  let iso := isoOfEq hdel_eq
  have hrot_eq : iso.mapRotationScheme (R'.deleteEdgeDart dnew) = R := by
    apply RotationScheme.ext; apply Equiv.ext; intro d
    have hfp := congrArg (fun f ↦ f (iso.symm.dartEquiv d).symm)
      (R'.facePerm_deleteEdgeDart_eq dnew).2.2.2
    rw [RotationScheme.facePerm_apply, Dart.symm_symm] at hfp
    have hprod : ((R'.deleteEdgeDart dnew).rot (iso.symm.dartEquiv d)).toProd =
        (Equiv.swap dnew.symm (R'.rot dnew.symm)
          (Equiv.swap dnew (R'.rot dnew) (R'.rot (lift d)))).toProd := by
      have hp := congrArg (fun z : (G'.deleteEdges {dnew.edge}).Dart ↦ z.toProd) hfp
      rw [hp]
      change (Equiv.swap dnew.symm (R'.rot dnew.symm)
        (Equiv.swap dnew (R'.rot dnew) (R'.facePerm (lift d).symm))).toProd = _
      rw [RotationScheme.facePerm_apply, Dart.symm_symm]
    apply Dart.ext
    change ((R'.deleteEdgeDart dnew).rot (iso.symm.dartEquiv d)).toProd = (R.rot d).toProd
    rw [hprod, hrot_new, hrot_new_s]
    have hln : ∀ z : G.Dart, lift z ≠ dnew := fun z h ↦ by
      have hf : z.fst = e₁.snd := congrArg (fun w : G'.Dart ↦ w.fst) h
      have hs : z.snd = e₂.snd := congrArg (fun w : G'.Dart ↦ w.snd) h
      exact hnadj (hf ▸ hs ▸ z.adj)
    have hlns : ∀ z : G.Dart, lift z ≠ dnew.symm := fun z h ↦ by
      have hf : z.fst = e₂.snd := congrArg (fun w : G'.Dart ↦ w.fst) h
      have hs : z.snd = e₁.snd := congrArg (fun w : G'.Dart ↦ w.snd) h
      exact hnadj (hf ▸ hs ▸ z.adj).symm
    by_cases h1 : d = e₁.symm
    · subst h1; rw [hrot_e1, Equiv.swap_apply_left]
      have hne_b : lift (R.rot e₁.symm) ≠ lift (R.rot e₂.symm) := fun h ↦
        hne ((R.fst_rot e₁.symm).symm.trans
          ((congrArg (fun w : G.Dart ↦ w.fst) (hlift_inj h)).trans (R.fst_rot e₂.symm)))
      rw [Equiv.swap_apply_of_ne_of_ne (hlns _) hne_b]
    · by_cases h2 : d = e₂.symm
      · subst h2
        rw [hrot_e2, Equiv.swap_apply_of_ne_of_ne dnew.symm_ne (hlns _).symm,
          Equiv.swap_apply_left]
      · rw [hrot_ne d h1 h2]
        have ha2 : lift (R.rot d) ≠ lift (R.rot e₁.symm) := fun h ↦
          h1 (R.rot.injective (hlift_inj h))
        have hb2 : lift (R.rot d) ≠ lift (R.rot e₂.symm) := fun h ↦
          h2 (R.rot.injective (hlift_inj h))
        rw [Equiv.swap_apply_of_ne_of_ne (hln _) ha2, Equiv.swap_apply_of_ne_of_ne (hlns _) hb2]
  have hP_del : IsPlanarMap (R'.deleteEdgeDart dnew) :=
    iso.isPlanarMap_mapRotationScheme.mp (hrot_eq.symm ▸ hP)
  have hreach : (G'.deleteEdges {dnew.edge}).Reachable dnew.fst dnew.snd := by
    obtain ⟨w⟩ := hconn dnew.fst dnew.snd; exact ⟨w.map iso.symm.toHom⟩
  have hP' : IsPlanarMap R' := by
    have hE := card_edgeSet_deleteEdgeDart dnew
    have hF := (R'.faceCount_deleteEdgeDart dnew).2 hnot_sc
    have hC := (compCount_deleteEdgeDart dnew).1 hreach
    rw [isPlanarMap_iff, rotationScheme_eulerChar_eq] at hP_del ⊢
    dsimp only [G'] at hE hF hC hP_del ⊢
    omega
  have hpow_d1 : ∀ k : ℕ, (R'.facePerm ^ k) (lift d₁) = lift ((R.facePerm ^ k) d₁) := by
    intro k; induction k with
    | zero => rfl
    | succ k ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, ih]
      have hne1 : (R.facePerm ^ k) d₁ ≠ e₁ := fun h ↦
        hne_face ((Equiv.Perm.SameCycle.trans ⟨(k : ℤ), by simpa using h⟩ he₁.symm))
      have hne2 : (R.facePerm ^ k) d₁ ≠ e₂ := fun h ↦
        hne_face ((Equiv.Perm.SameCycle.trans ⟨(k : ℤ), by simpa using h⟩ he₂.symm))
      rw [hfp_ne hne1 hne2, ← Equiv.Perm.mul_apply, ← pow_succ']
  have hlen_d1 : R'.faceLen (lift d₁) = R.faceLen d₁ := by
    have hfin1 := R.hasFiniteFace_of_finite d₁
    have hfin1' := R'.hasFiniteFace_of_finite (lift d₁)
    apply le_antisymm
    · by_contra hgt; push Not at hgt
      exact R'.pow_ne_self_of_lt_faceLen hfin1' (R.faceLen_pos hfin1) hgt
        (by rw [hpow_d1, R.pow_faceLen_facePerm hfin1])
    · by_contra hgt; push Not at hgt
      have hfix := R'.pow_faceLen_facePerm hfin1'
      rw [hpow_d1] at hfix
      exact R.pow_ne_self_of_lt_faceLen hfin1 (R'.faceLen_pos hfin1') hgt (hlift_inj hfix)
  refine ⟨R', lift d₁, hP', ?_⟩
  apply List.ext_getElem
  · rw [R'.length_faceWalk, R.length_faceWalk, hlen_d1]
  · intro k hk1 hk2
    rw [R'.getElem_faceWalk, R.getElem_faceWalk, hpow_d1]

/-- If two distinct faces `d₁, d₂` of a finite `2`-vertex-connected planar map `(G, R)` share two
non-adjacent vertices `u₁ = F₁[i₁]` and `u₂ = F₁[j₁]` (`i₁ < j₁`, non-consecutive on `F₁`), then
`{u₁, u₂}` separates every vertex `F₁[a]` on `(i₁, j₁)` from every vertex `F₁[b]` on
`[0, i₁) ∪ (j₁, F₁.length)` in `G - {u₁, u₂}`. -/
theorem not_reachable_induce_of_distinct_faces_nonadj {V : Type*} [Finite V] {G : SimpleGraph V}
    {R : G.RotationScheme} (hP : IsPlanarMap R) (h2 : G.IsVertexConnected 2)
    {d₁ d₂ : G.Dart} (hne_face : ¬ R.facePerm.SameCycle d₁ d₂)
    {i₁ j₁ a b : ℕ} (hi₁ : i₁ < (R.faceWalk d₁).length) (hj₁ : j₁ < (R.faceWalk d₁).length)
    (hij : i₁ < j₁)
    (hu₁₂ : (R.faceWalk d₁)[i₁]'hi₁ ∈ R.faceWalk d₂)
    (hu₂₂ : (R.faceWalk d₁)[j₁]'hj₁ ∈ R.faceWalk d₂)
    (hnonconsec : s((R.faceWalk d₁)[i₁]'hi₁, (R.faceWalk d₁)[j₁]'hj₁) ∉
      cycleEdgeSet (R.faceWalk d₁))
    (hnadj : ¬ G.Adj ((R.faceWalk d₁)[i₁]'hi₁) ((R.faceWalk d₁)[j₁]'hj₁))
    (ha : a < (R.faceWalk d₁).length) (hb : b < (R.faceWalk d₁).length)
    (ha_in : i₁ < a ∧ a < j₁) (hb_out : b < i₁ ∨ j₁ < b)
    (ha_notS : (R.faceWalk d₁)[a]'ha ∉
      ({(R.faceWalk d₁)[i₁]'hi₁, (R.faceWalk d₁)[j₁]'hj₁} : Set V))
    (hb_notS : (R.faceWalk d₁)[b]'hb ∉
      ({(R.faceWalk d₁)[i₁]'hi₁, (R.faceWalk d₁)[j₁]'hj₁} : Set V)) :
    ¬ (G.induce ({(R.faceWalk d₁)[i₁]'hi₁, (R.faceWalk d₁)[j₁]'hj₁}ᶜ : Set V)).Reachable
      ⟨(R.faceWalk d₁)[a]'ha, ha_notS⟩ ⟨(R.faceWalk d₁)[b]'hb, hb_notS⟩ := by
  obtain ⟨hnd₁, hlen₁⟩ := hP.faceWalk_nodup_of_twoConnected h2 d₁
  obtain ⟨p₁, hp₁, hget₁⟩ := List.mem_iff_getElem.mp hu₁₂
  obtain ⟨p₂, hp₂, hget₂⟩ := List.mem_iff_getElem.mp hu₂₂
  let e₁ := (R.facePerm ^ ((p₁ + (R.faceWalk d₂).length - 1) % (R.faceWalk d₂).length)) d₂
  let e₂ := (R.facePerm ^ ((p₂ + (R.faceWalk d₂).length - 1) % (R.faceWalk d₂).length)) d₂
  have he₁_snd : e₁.snd = (R.faceWalk d₁)[i₁]'hi₁ :=
    (faceWalk_corner_darts R d₂ hp₁).2.1.trans hget₁
  have he₂_snd : e₂.snd = (R.faceWalk d₁)[j₁]'hj₁ :=
    (faceWalk_corner_darts R d₂ hp₂).2.1.trans hget₂
  have hne : e₁.snd ≠ e₂.snd := by
    rw [he₁_snd, he₂_snd]; intro h; have := hnd₁.getElem_inj_iff.mp h; omega
  have hnadj_e : ¬ G.Adj e₁.snd e₂.snd := by rwa [he₁_snd, he₂_snd]
  have hconn : G.Connected := (isVertexConnected_two_iff.mp h2).2.1
  obtain ⟨R', d₁', hP', hfw_eq⟩ := exists_addFaceChord_isPlanarMap hP hconn d₁ d₂ e₁ e₂ hne_face
    ⟨((p₁ + (R.faceWalk d₂).length - 1) % (R.faceWalk d₂).length : ℕ), rfl⟩
    ⟨((p₂ + (R.faceWalk d₂).length - 1) % (R.faceWalk d₂).length : ℕ), rfl⟩ hne hnadj_e
  let G' := G ⊔ SimpleGraph.fromEdgeSet {s(e₁.snd, e₂.snd)}
  have hadj' : G'.Adj ((R'.faceWalk d₁')[i₁]'(hfw_eq ▸ hi₁))
      ((R'.faceWalk d₁')[j₁]'(hfw_eq ▸ hj₁)) := by
    simp only [hfw_eq, ← he₁_snd, ← he₂_snd, G', sup_adj, fromEdgeSet_adj, Set.mem_singleton_iff]
    exact Or.inr ⟨trivial, hne⟩
  have hsep' := not_reachable_induce_of_faceWalk_chord hP' d₁' (hfw_eq ▸ hnd₁) (hfw_eq ▸ hlen₁)
    (hfw_eq ▸ hi₁) (hfw_eq ▸ hj₁) hij (by simpa [hfw_eq] using hnonconsec) hadj'
    (hfw_eq ▸ ha) (hfw_eq ▸ hb) ha_in hb_out
    (by simpa [hfw_eq] using ha_notS) (by simpa [hfw_eq] using hb_notS)
  have hcast : ∀ (F' : List V) (hF : F' = R.faceWalk d₁),
      (¬ (G'.induce ({F'[i₁]'(hF ▸ hi₁), F'[j₁]'(hF ▸ hj₁)}ᶜ : Set V)).Reachable
        ⟨F'[a]'(hF ▸ ha), by simpa [hF] using ha_notS⟩
        ⟨F'[b]'(hF ▸ hb), by simpa [hF] using hb_notS⟩) →
      ¬ (G'.induce ({(R.faceWalk d₁)[i₁]'hi₁, (R.faceWalk d₁)[j₁]'hj₁}ᶜ : Set V)).Reachable
        ⟨(R.faceWalk d₁)[a]'ha, ha_notS⟩ ⟨(R.faceWalk d₁)[b]'hb, hb_notS⟩ := by
    rintro _ rfl h; exact h
  intro hreach
  exact hcast (R'.faceWalk d₁') hfw_eq hsep' (hreach.mono (comap_monotone _ le_sup_left))

/-- If two distinct faces `d₁, d₂` of a finite `2`-vertex-connected planar map `(G, R)` share two
non-adjacent, non-consecutive vertices `u₁, u₂` of `R.faceWalk d₁`, then the two neighbors of `u₁`
along `R.faceWalk d₁` lie in different connected components of `G - {u₁, u₂}`. -/
theorem exists_twoCut_of_distinct_faces_nonadj {V : Type*} [Finite V] {G : SimpleGraph V}
    {R : G.RotationScheme} (hP : IsPlanarMap R) (h2 : G.IsVertexConnected 2)
    {d₁ d₂ : G.Dart} (hne_face : ¬ R.facePerm.SameCycle d₁ d₂)
    {u₁ u₂ : V} (hu₁₁ : u₁ ∈ R.faceWalk d₁) (hu₂₁ : u₂ ∈ R.faceWalk d₁)
    (hu₁₂ : u₁ ∈ R.faceWalk d₂) (hu₂₂ : u₂ ∈ R.faceWalk d₂)
    (hne : u₁ ≠ u₂) (hnonconsec : s(u₁, u₂) ∉ cycleEdgeSet (R.faceWalk d₁))
    (hnadj : ¬ G.Adj u₁ u₂) :
    ∃ (a b : V) (ha : a ∉ ({u₁, u₂} : Set V)) (hb : b ∉ ({u₁, u₂} : Set V)),
      a ∈ R.faceWalk d₁ ∧ b ∈ R.faceWalk d₁ ∧ G.Adj u₁ a ∧ G.Adj u₁ b ∧
      ¬ (G.induce ({u₁, u₂}ᶜ : Set V)).Reachable ⟨a, ha⟩ ⟨b, hb⟩ := by
  obtain ⟨hnd₁, hlen₁⟩ := hP.faceWalk_nodup_of_twoConnected h2 d₁
  have hcl₁ : G.IsClosedSeqWalk (R.faceWalk d₁) :=
    R.isClosedSeqWalk_faceWalk (R.hasFiniteFace_of_finite d₁)
  obtain ⟨i₁, hi₁, rfl⟩ := List.mem_iff_getElem.mp hu₁₁
  obtain ⟨i₂, hi₂, rfl⟩ := List.mem_iff_getElem.mp hu₂₁
  let L := (R.faceWalk d₁).length
  let k_next := (i₁ + 1) % L
  let k_prev := (i₁ + L - 1) % L
  have hkn : k_next < L := Nat.mod_lt _ (by omega)
  have hkp : k_prev < L := Nat.mod_lt _ (by omega)
  have hadj_next : G.Adj ((R.faceWalk d₁)[i₁]'hi₁) ((R.faceWalk d₁)[k_next]'hkn) :=
    cycleEdgeSet_subset_edgeSet hcl₁ hnd₁ hlen₁ ⟨_, ⟨i₁, hi₁, rfl⟩, rfl⟩
  have hmod_prev : (k_prev + 1) % L = i₁ := by
    dsimp only [k_prev, L]
    by_cases h0 : i₁ = 0
    · subst h0
      have h1 : ((R.faceWalk d₁).length - 1) % (R.faceWalk d₁).length =
          (R.faceWalk d₁).length - 1 := Nat.mod_eq_of_lt (by omega)
      rw [zero_add, h1, Nat.sub_add_cancel (by omega), Nat.mod_self]
    · have h1 : (i₁ - 1) % (R.faceWalk d₁).length = i₁ - 1 := Nat.mod_eq_of_lt (by omega)
      rw [show i₁ + (R.faceWalk d₁).length - 1 = (i₁ - 1) + (R.faceWalk d₁).length by omega,
        Nat.add_mod_right, h1, Nat.sub_add_cancel (by omega), Nat.mod_eq_of_lt hi₁]
  have hadj_prev : G.Adj ((R.faceWalk d₁)[i₁]'hi₁) ((R.faceWalk d₁)[k_prev]'hkp) :=
    (cycleEdgeSet_subset_edgeSet hcl₁ hnd₁ hlen₁
      ⟨((R.faceWalk d₁)[k_prev]'hkp, (R.faceWalk d₁)[i₁]'hi₁),
        ⟨k_prev, hkp, Prod.ext rfl (by simp only [L, hmod_prev])⟩, rfl⟩).symm
  have hnc := (mem_cycleEdgeSet_getElem_iff hnd₁ hlen₁ hi₁ hi₂).not.mp hnonconsec
  push Not at hnc
  have hne_idx : i₁ ≠ i₂ := fun h ↦ hne (by subst h; rfl)
  have hkn_notS : (R.faceWalk d₁)[k_next]'hkn ∉
      ({(R.faceWalk d₁)[i₁]'hi₁, (R.faceWalk d₁)[i₂]'hi₂} : Set V) := by
    rintro (h | h)
    · exact hadj_next.ne' h
    · exact hnc.1 (hnd₁.getElem_inj_iff.mp h)
  have hkp_notS : (R.faceWalk d₁)[k_prev]'hkp ∉
      ({(R.faceWalk d₁)[i₁]'hi₁, (R.faceWalk d₁)[i₂]'hi₂} : Set V) := by
    rintro (h | h)
    · exact hadj_prev.ne' h
    · exact hnc.2 ((hnd₁.getElem_inj_iff.mp h) ▸ hmod_prev)
  rcases lt_or_gt_of_ne hne_idx with hlt | hgt
  · have hkn_eq : k_next = i₁ + 1 := Nat.mod_eq_of_lt (by omega)
    have hkn_in : i₁ < k_next ∧ k_next < i₂ := ⟨by omega, by
      have : k_next ≠ i₂ := hnc.1; omega⟩
    have hkp_out : k_prev < i₁ ∨ i₂ < k_prev := by
      dsimp only [k_prev, L]
      by_cases h0 : i₁ = 0
      · right
        rw [h0, zero_add, Nat.mod_eq_of_lt (by omega)]
        have : i₂ ≠ (R.faceWalk d₁).length - 1 := fun h ↦ hnc.2 (by
          rw [h, Nat.sub_add_cancel (by omega), Nat.mod_self, h0])
        omega
      · left
        rw [show i₁ + (R.faceWalk d₁).length - 1 = (i₁ - 1) + (R.faceWalk d₁).length by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        omega
    exact ⟨_, _, hkn_notS, hkp_notS, List.getElem_mem hkn, List.getElem_mem hkp, hadj_next,
      hadj_prev, not_reachable_induce_of_distinct_faces_nonadj hP h2 hne_face hi₁ hi₂ hlt hu₁₂
        hu₂₂ hnonconsec hnadj hkn hkp hkn_in hkp_out hkn_notS hkp_notS⟩
  · have hkp_eq : k_prev = i₁ - 1 := by
      dsimp only [k_prev, L]
      rw [show i₁ + (R.faceWalk d₁).length - 1 = (i₁ - 1) + (R.faceWalk d₁).length by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    have hkp_in : i₂ < k_prev ∧ k_prev < i₁ := ⟨by
      have : (i₂ + 1) % L = i₂ + 1 := Nat.mod_eq_of_lt (by omega)
      have hne2 : i₂ + 1 ≠ i₁ := this ▸ hnc.2
      omega, by omega⟩
    have hkn_out : k_next < i₂ ∨ i₁ < k_next := by
      dsimp only [k_next, L]
      by_cases hlast : i₁ + 1 < (R.faceWalk d₁).length
      · right; rw [Nat.mod_eq_of_lt hlast]; omega
      · left
        have hiL : i₁ + 1 = (R.faceWalk d₁).length := by omega
        rw [hiL, Nat.mod_self]
        have : i₂ ≠ 0 := fun h ↦ hnc.1 (by rw [hiL, Nat.mod_self, h])
        omega
    have hS_comm : ({(R.faceWalk d₁)[i₁]'hi₁, (R.faceWalk d₁)[i₂]'hi₂} : Set V) =
        {(R.faceWalk d₁)[i₂]'hi₂, (R.faceWalk d₁)[i₁]'hi₁} := Set.pair_comm _ _
    have hcast : ∀ (S₁ S₂ : Set V) (hS : S₁ = S₂) (x y : V) (hx : x ∉ S₁) (hy : y ∉ S₁),
        (G.induce S₁ᶜ).Reachable ⟨x, hx⟩ ⟨y, hy⟩ →
        (G.induce S₂ᶜ).Reachable ⟨x, hS ▸ hx⟩ ⟨y, hS ▸ hy⟩ := by
      rintro S₁ _ rfl _ _ _ _ h; exact h
    refine ⟨_, _, hkp_notS, hkn_notS, List.getElem_mem hkp, List.getElem_mem hkn, hadj_prev,
      hadj_next, fun hreach ↦ ?_⟩
    exact not_reachable_induce_of_distinct_faces_nonadj hP h2 hne_face hi₂ hi₁ hgt hu₂₂ hu₁₂
      (by rwa [Sym2.eq_swap]) (fun h ↦ hnadj h.symm) hkp hkn hkp_in hkn_out
      (hS_comm ▸ hkp_notS) (hS_comm ▸ hkn_notS)
      (hcast _ _ hS_comm _ _ hkp_notS hkn_notS hreach)

/-- If a facial cycle `F = R.faceWalk d₁` of a finite `2`-vertex-connected planar map `(G, R)` is
chordless and a distinct face `d₂` satisfies `R.faceWalk d₂ ⊆ F` and
`F.length ≤ (R.faceWalk d₂).length`, then `F` contains every vertex of `G`. -/
theorem forall_mem_faceWalk_of_distinct_face_subset {V : Type*} [Finite V] {G : SimpleGraph V}
    {R : G.RotationScheme} (hP : IsPlanarMap R) (h2 : G.IsVertexConnected 2)
    {d₁ d₂ : G.Dart} (hne_face : ¬ R.facePerm.SameCycle d₁ d₂)
    (hnochord : ∀ u ∈ R.faceWalk d₁, ∀ v ∈ R.faceWalk d₁, G.Adj u v →
      s(u, v) ∈ cycleEdgeSet (R.faceWalk d₁))
    (hsub : ∀ v, v ∈ R.faceWalk d₂ → v ∈ R.faceWalk d₁)
    (hlen_le : (R.faceWalk d₁).length ≤ (R.faceWalk d₂).length) :
    ∀ v : V, v ∈ R.faceWalk d₁ := by
  classical
  obtain ⟨hnd₁, hlen₁⟩ := hP.faceWalk_nodup_of_twoConnected h2 d₁
  obtain ⟨hnd₂, hlen₂⟩ := hP.faceWalk_nodup_of_twoConnected h2 d₂
  let F₁ := R.faceWalk d₁
  let F₂ := R.faceWalk d₂
  have hfin₁ := R.hasFiniteFace_of_finite d₁
  have hfin₂ := R.hasFiniteFace_of_finite d₂
  have hlen_eq : F₂.length = F₁.length := by
    have hle : F₂.length ≤ F₁.length := by
      rw [← List.toFinset_card_of_nodup hnd₁, ← List.toFinset_card_of_nodup hnd₂]
      exact Finset.card_le_card fun x hx ↦ List.mem_toFinset.mpr (hsub x (List.mem_toFinset.mp hx))
    dsimp only [F₁, F₂] at hle ⊢
    omega
  have hdart_edge : ∀ k : ℕ, k < F₂.length →
      ((R.facePerm ^ k) d₂).edge ∈ cycleEdgeSet F₁ := by
    intro k hk
    have hfst : ((R.facePerm ^ k) d₂).fst ∈ F₁ :=
      hsub _ (R.getElem_faceWalk d₂ hk ▸ List.getElem_mem hk)
    have hmod : (k + 1) % F₂.length < F₂.length := Nat.mod_lt _ (by omega)
    have hsnd : ((R.facePerm ^ k) d₂).snd ∈ F₁ := by
      have h1 : ((R.facePerm ^ k) d₂).snd = ((R.facePerm ^ ((k + 1) % F₂.length)) d₂).fst := by
        rw [R.length_faceWalk] at hmod ⊢
        rw [R.pow_facePerm_mod_faceLen hfin₂, pow_succ', Equiv.Perm.mul_apply, R.fst_facePerm]
      exact hsub _ (h1 ▸ R.getElem_faceWalk d₂ hmod ▸ List.getElem_mem hmod)
    exact hnochord _ hfst _ hsnd ((R.facePerm ^ k) d₂).adj
  have hpair_eq : ∀ {i : ℕ} (hi : i < F₁.length),
      ((R.facePerm ^ i) d₁).toProd =
        (F₁[i]'hi, F₁[(i + 1) % F₁.length]'(Nat.mod_lt _ (by omega))) := fun {i} hi ↦ by
    apply Prod.ext
    · exact (R.getElem_faceWalk d₁ hi).symm
    · rw [R.getElem_faceWalk d₁ (Nat.mod_lt _ (by omega)), R.length_faceWalk,
        R.pow_facePerm_mod_faceLen hfin₁, pow_succ', Equiv.Perm.mul_apply, R.fst_facePerm]
  have hrev_hit : ∀ k : Fin F₁.length,
      ∃ i : Fin F₁.length, ((R.facePerm ^ k.1) d₂).symm = (R.facePerm ^ i.1) d₁ := by
    intro k
    have hk₂ : k.1 < F₂.length := hlen_eq.symm ▸ k.2
    rcases (dart_edge_mem_cycleEdgeSet_iff _).mp (hdart_edge k.1 hk₂) with hfwd | hbwd
    · exfalso
      obtain ⟨i, hi, hp⟩ := hfwd
      have hd_eq : (R.facePerm ^ k.1) d₂ = (R.facePerm ^ i) d₁ :=
        Dart.ext _ _ (hp.trans (hpair_eq hi).symm)
      have h1 : R.facePerm.SameCycle d₁ ((R.facePerm ^ k.1) d₂) :=
        ⟨(i : ℤ), by simpa using hd_eq.symm⟩
      have h2 : R.facePerm.SameCycle d₂ ((R.facePerm ^ k.1) d₂) := ⟨(k.1 : ℤ), by simp⟩
      exact hne_face (h1.trans h2.symm)
    · obtain ⟨i, hi, hp⟩ := hbwd
      exact ⟨⟨i, hi⟩, Dart.ext _ _ (hp.trans (hpair_eq hi).symm)⟩
  let g : Fin F₁.length → Fin F₁.length := fun k ↦ (hrev_hit k).choose
  have hg_spec : ∀ k : Fin F₁.length,
      ((R.facePerm ^ k.1) d₂).symm = (R.facePerm ^ (g k).1) d₁ := fun k ↦ (hrev_hit k).choose_spec
  have hg_inj : Function.Injective g := fun k₁ k₂ heq ↦ by
    have h1 := (hg_spec k₁).trans (heq ▸ (hg_spec k₂).symm)
    have h2 : (R.facePerm ^ k₁.1) d₂ = (R.facePerm ^ k₂.1) d₂ := by
      simpa using congrArg Dart.symm h1
    exact Fin.ext (R.pow_facePerm_inj_of_lt_faceLen hfin₂
      (by rw [← R.length_faceWalk, hlen_eq]; exact k₁.2)
      (by rw [← R.length_faceWalk, hlen_eq]; exact k₂.2) h2)
  have hg_surj : Function.Surjective g := Finite.injective_iff_surjective.mp hg_inj
  have hclosed : ∀ u ∈ F₁, ∀ w : V, G.Adj u w → w ∈ F₁ := by
    intro u hu w hadj
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hu
    obtain ⟨hfwd_fst, hbwd_fst, hfwd_mem, hbwd_mem, hrot_bwd⟩ := faceWalk_corner_darts R d₁ hi
    let d_fwd := (R.facePerm ^ i) d₁
    let j := (i + F₁.length - 1) % F₁.length
    let d_bwd := ((R.facePerm ^ j) d₁).symm
    obtain ⟨k, hk⟩ := hg_surj ⟨i, hi⟩
    have hsym_eq : d_fwd.symm = (R.facePerm ^ k.1) d₂ := by
      have := congrArg Dart.symm (hg_spec k)
      simpa [hk, d_fwd] using this.symm
    have hrot_in : R.rot d_fwd = (R.facePerm ^ ((k.1 + 1) % F₂.length)) d₂ := by
      have h1 : R.rot d_fwd = R.facePerm d_fwd.symm := by
        rw [RotationScheme.facePerm_apply, Dart.symm_symm]
      rw [h1, hsym_eq, ← Equiv.Perm.mul_apply, ← pow_succ', ← R.pow_facePerm_mod_faceLen hfin₂]
      exact congrArg (fun m ↦ (R.facePerm ^ ((k.1 + 1) % m)) d₂) (R.length_faceWalk d₂).symm
    have hrot_edge : (R.rot d_fwd).edge ∈ cycleEdgeSet F₁ :=
      hrot_in ▸ hdart_edge ((k.1 + 1) % F₂.length) (Nat.mod_lt _ (by omega))
    have hrot_fwd : R.rot d_fwd = d_bwd := by
      rcases dart_edge_mem_cycleEdgeSet_eq_fwd_or_bwd hnd₁ (hbwd_fst.trans hfwd_fst.symm)
          (R.fst_rot d_fwd) hfwd_mem hbwd_mem hrot_edge with h | h
      · exact (R.rot_ne_self_of_twoConnected h2 d_fwd h).elim
      · exact h
    have hpow_rot : ∀ z : ℤ, (R.rot ^ z) d_fwd = d_fwd ∨ (R.rot ^ z) d_fwd = d_bwd := by
      intro z
      have hinv_f : R.rot⁻¹ d_fwd = d_bwd :=
        Equiv.Perm.inv_eq_iff_eq.mpr hrot_bwd.symm
      have hinv_b : R.rot⁻¹ d_bwd = d_fwd :=
        Equiv.Perm.inv_eq_iff_eq.mpr hrot_fwd.symm
      induction z using Int.induction_on with
      | zero => exact Or.inl rfl
      | succ n ih =>
        rw [add_comm, zpow_add, zpow_one, Equiv.Perm.mul_apply]
        rcases ih with h | h <;> rw [h]
        · exact Or.inr hrot_fwd
        · exact Or.inl hrot_bwd
      | pred n ih =>
        rw [sub_eq_add_neg, add_comm, zpow_add, zpow_neg_one, Equiv.Perm.mul_apply]
        rcases ih with h | h <;> rw [h]
        · exact Or.inr hinv_f
        · exact Or.inl hinv_b
    let d_w : G.Dart := ⟨(F₁[i]'hi, w), hadj⟩
    obtain ⟨z, hz⟩ := R.sameCycle_of_fst_eq (show d_fwd.fst = d_w.fst from hfwd_fst)
    rcases hpow_rot z with h | h
    · have hw : w = d_fwd.snd := (congrArg (fun d : G.Dart ↦ d.snd) (hz.symm.trans h))
      rw [hw]; exact (mem_of_mem_cycleEdgeSet ⟨_, hfwd_mem, rfl⟩).2
    · have hw : w = d_bwd.snd := (congrArg (fun d : G.Dart ↦ d.snd) (hz.symm.trans h))
      rw [hw]; exact (mem_of_mem_cycleEdgeSet ⟨_, hbwd_mem, rfl⟩).1
  have hwalk_mem : ∀ {u v : V} (p : G.Walk u v), u ∈ F₁ → v ∈ F₁ := by
    intro u v p hu
    induction p with
    | nil => exact hu
    | cons hadj _ ih => exact ih (hclosed _ hu _ hadj)
  intro v
  have hstart : d₁.fst ∈ F₁ := R.head_faceWalk hfin₁ ▸ List.head_mem (R.faceWalk_ne_nil hfin₁)
  obtain ⟨p⟩ := (isVertexConnected_two_iff.mp h2).2.1 d₁.fst v
  exact hwalk_mem p hstart

/-- In a finite `2`-vertex-connected planar map `(G, R)`, if `F = R.faceWalk d₁` is chordless and
has strictly fewer than `|V|` vertices, then no distinct face `d₂` with
`F.length ≤ (R.faceWalk d₂).length` can have all its vertices in `F`. -/
theorem faceWalk_ne_same_verts_of_card_gt {V : Type*} [Fintype V] {G : SimpleGraph V}
    {R : G.RotationScheme} (hP : IsPlanarMap R) (h2 : G.IsVertexConnected 2)
    {d₁ d₂ : G.Dart} (hne_face : ¬ R.facePerm.SameCycle d₁ d₂)
    (hnochord : ∀ u ∈ R.faceWalk d₁, ∀ v ∈ R.faceWalk d₁, G.Adj u v →
      s(u, v) ∈ cycleEdgeSet (R.faceWalk d₁))
    (hsub : ∀ v, v ∈ R.faceWalk d₂ → v ∈ R.faceWalk d₁)
    (hlen_le : (R.faceWalk d₁).length ≤ (R.faceWalk d₂).length)
    (hlt : (R.faceWalk d₁).length < Fintype.card V) : False := by
  classical
  have hall := forall_mem_faceWalk_of_distinct_face_subset hP h2 hne_face hnochord hsub hlen_le
  have hcard : Fintype.card V ≤ (R.faceWalk d₁).length :=
    calc Fintype.card V = (Finset.univ : Finset V).card := rfl
      _ ≤ (R.faceWalk d₁).toFinset.card :=
        Finset.card_le_card fun v _ ↦ List.mem_toFinset.mpr (hall v)
      _ ≤ (R.faceWalk d₁).length := List.toFinset_card_le _
  omega

end PlanarFacialSeparation

end Papers.arxiv_2312_09999
