module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Shu-Chung Liu, "A renewal approach to prove the Four Color Theorem unplugged, Part II: R/G/B
Kempe chains in an extremum non-4-colorable MPG", arXiv:2309.09999 (v1),
https://arxiv.org/abs/2309.09999. Original paper copyright (c) 2023 Shu-Chung Liu, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import PaperLib.Combinatorics.StructuralDecomposition.NearTriangulation
public import PaperLib.Combinatorics.StructuralDecomposition.PlanarRotation
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Data.ZMod.Defs

import Papers.arxiv_2309_09999.MapBasic
import Mathlib.Data.ZMod.Basic

/-!
# Discrete Cohomology and Dual Exactness on Planar Maps

Provides the core combinatorial cohomology (`H¹ = 0`) and dual homology (`H₁(M; ℤ/2) = 0`)
exactness theorems for finite `2`-connected `SimpleGraph.PlanarMap` embeddings via primal-dual
spanning trees, used throughout `arXiv:2309.09999v1`.

## Main declarations

* `Papers.«arxiv-2309.09999».exact_of_faceSum_eq_zero`: every `AddCommGroup`-valued antisymmetric
  `1`-cochain summing to `0` around every face cycle of a finite `2`-connected planar map is exact.
* `Papers.«arxiv-2309.09999».dualExact_of_vertexSum_eq_zero`: every symmetric `ZMod 2`-valued
  `1`-chain balanced at every vertex is the face-boundary coboundary of a `ZMod 2`-potential on
  faces.
-/

public section

namespace Papers.arxiv_2309_09999

open Equiv Equiv.Perm SimpleGraph

section GraphHelpers

/-- Every nontrivial finite acyclic graph has a vertex of degree `1`. -/
lemma exists_degree_one_of_isAcyclic_ne_bot {U : Type*} [Fintype U]
    {H : SimpleGraph U} [DecidableRel H.Adj] (hacyc : H.IsAcyclic) (hne : H ≠ ⊥) :
    ∃ x : U, H.degree x = 1 := by
  classical
  have hex : ∃ u v : U, H.Adj u v := by
    by_contra h
    push Not at h
    apply hne
    ext u v
    simp [h u v]
  obtain ⟨u, v, huv⟩ := hex
  let c := H.connectedComponentMk u
  have hc_tree : c.toSimpleGraph.IsTree := hacyc.isTree_connectedComponent c
  have hne_uv : (⟨u, rfl⟩ : c.supp) ≠ ⟨v, ConnectedComponent.eq.mpr huv.symm.reachable⟩ :=
    fun h ↦ huv.ne (congrArg Subtype.val h)
  have hnt : Nontrivial c.supp :=
    ⟨⟨⟨u, rfl⟩, ⟨v, ConnectedComponent.eq.mpr huv.symm.reachable⟩, hne_uv⟩⟩
  let _ : Finite c.supp := Subtype.finite
  let _ : Fintype c.supp := Fintype.ofFinite _
  let _ : DecidableRel c.toSimpleGraph.Adj := inferInstance
  obtain ⟨x, _, _, hx_deg, _⟩ := SimpleGraph.IsTree.exists_ne_and_degree_eq_one hc_tree
  refine ⟨x.1, ?_⟩
  rw [← hx_deg]
  have hcard : (H.neighborFinset x.1).card = (c.toSimpleGraph.neighborFinset x).card := by
    refine Finset.card_bij (fun w hw ↦ ⟨w, by
      have hw' : w ∈ c.supp := by
        rw [ConnectedComponent.mem_supp_iff, ← x.2]
        exact ConnectedComponent.eq.mpr ((H.mem_neighborFinset x.1 w).mp hw).symm.reachable
      exact hw'⟩)
      ?_ ?_ ?_
    · intro w₁ hw₁
      exact (c.toSimpleGraph.mem_neighborFinset x _).mpr ((H.mem_neighborFinset x.1 w₁).mp hw₁)
    · intro _ _ _ _ h
      exact congrArg Subtype.val h
    · intro ⟨w, hw_supp⟩ hw
      exact ⟨w, (H.mem_neighborFinset x.1 w).mpr ((c.toSimpleGraph.mem_neighborFinset x _).mp hw),
        Subtype.ext rfl⟩
  exact hcard

/-- Every finite acyclic graph in which every vertex has even degree is empty (`⊥`). -/
lemma eq_bot_of_isAcyclic_of_even_degree {U : Type*} [Fintype U]
    {H : SimpleGraph U} [DecidableRel H.Adj] (hacyc : H.IsAcyclic)
    (heven : ∀ x : U, Even (H.degree x)) : H = ⊥ := by
  by_contra hne
  obtain ⟨x, hx⟩ := exists_degree_one_of_isAcyclic_ne_bot hacyc hne
  obtain ⟨k, hk⟩ := heven x
  omega

/-- A finite connected planar map has a unique `rot`-orbit at each vertex and `rot`/`symm`
act pretransitively on darts. -/
lemma dart_prop_const_of_rot_symm {V : Type*} {G : SimpleGraph V} (M : PlanarMap G)
    (hconn : G.Connected) (P : G.Dart → Prop)
    (hrot : ∀ d : G.Dart, P (M.rot d) ↔ P d)
    (hsymm : ∀ d : G.Dart, P d.symm ↔ P d) :
    ∀ d₁ d₂ : G.Dart, P d₁ ↔ P d₂ := by
  have hpre := (toPlanarRotation M).isPretransitive hconn
  let K := Subgroup.closure ({(toPlanarRotation M).rot, dartRev G} : Set (Perm G.Dart))
  have hact : ∀ (g : K) (d : G.Dart), P (g • d) ↔ P d := by
    rintro ⟨g, hg⟩ d
    change P (g d) ↔ P d
    induction hg using Subgroup.closure_induction generalizing d with
    | mem x hx =>
      rcases hx with rfl | rfl
      · exact hrot d
      · exact hsymm d
    | one => rfl
    | mul x y _ _ hx hy =>
      calc P ((x * y) d) = P (x (y d)) := rfl
        _ ↔ P (y d) := hx (y d)
        _ ↔ P d := hy d
    | inv x _ hx =>
      calc P (x⁻¹ d) ↔ P (x (x⁻¹ d)) := (hx (x⁻¹ d)).symm
        _ ↔ P d := by simp
  intro d₁ d₂
  obtain ⟨g, hg⟩ := hpre.exists_smul_eq d₁ d₂
  rw [← hg]
  exact (hact g d₁).symm

private def treeWalkSum {V A : Type*} [AddCommGroup A] {G T : SimpleGraph V} (hTG : T ≤ G)
    (ω : G.Dart → A) : {u v : V} → T.Walk u v → A
  | _, _, .nil => 0
  | _, _, .cons h p => ω ⟨(_, _), hTG h⟩ + treeWalkSum hTG ω p

private lemma treeWalkSum_concat {V A : Type*} [AddCommGroup A] {G T : SimpleGraph V}
    (hTG : T ≤ G) (ω : G.Dart → A) {u v w : V} (p : T.Walk u v) (h : T.Adj v w) :
    treeWalkSum hTG ω (p.concat h) = treeWalkSum hTG ω p + ω ⟨(v, w), hTG h⟩ := by
  induction p with
  | nil => simp [Walk.concat, treeWalkSum]
  | cons hadj q ih => simp only [Walk.concat_cons, treeWalkSum, ih, add_assoc]

/-- Every finite tree `T ≤ G` admits a vertex potential for any antisymmetric `1`-cochain `ω`. -/
lemma exists_potential_of_isTree {V A : Type*} [Nonempty V] [AddCommGroup A]
    {G T : SimpleGraph V} (hTG : T ≤ G) (hT : T.IsTree) (ω : G.Dart → A)
    (hω : ∀ d : G.Dart, ω d.symm = -ω d) :
    ∃ f : V → A, ∀ d : G.Dart, T.Adj d.fst d.snd → ω d = f d.snd - f d.fst := by
  classical
  let v₀ : V := Classical.arbitrary V
  let p_of (v : V) : T.Walk v₀ v := Classical.choose (hT.existsUnique_path v₀ v)
  have hp_path (v : V) : (p_of v).IsPath := (Classical.choose_spec (hT.existsUnique_path v₀ v)).1
  have hp_uniq (v : V) {q : T.Walk v₀ v} (hq : q.IsPath) : q = p_of v :=
    (Classical.choose_spec (hT.existsUnique_path v₀ v)).2 q hq
  let f : V → A := fun v ↦ treeWalkSum hTG ω (p_of v)
  refine ⟨f, fun d hd ↦ ?_⟩
  rcases d with ⟨⟨u, v⟩, huv⟩
  dsimp only at hd ⊢
  by_cases hv : v ∈ (p_of u).support
  · have hpu : p_of u = (p_of v).concat hd.symm :=
      hT.isAcyclic.path_concat (hp_path v) (hp_path u) hd.symm hv
    have hf : f u = f v + ω ⟨(v, u), hTG hd.symm⟩ := by
      dsimp only [f]
      rw [hpu, treeWalkSum_concat]
    have hneg := hω ⟨(u, v), huv⟩
    change ω ⟨(v, u), _⟩ = -ω ⟨(u, v), _⟩ at hneg
    rw [hf, hneg]
    abel
  · have hconcat_path : ((p_of u).concat hd).IsPath := (hp_path u).concat hv hd
    have hpv : p_of v = (p_of u).concat hd := (hp_uniq v hconcat_path).symm
    dsimp only [f]
    rw [hpv, treeWalkSum_concat]
    abel

end GraphHelpers

section PrimalAndDualExactness

variable {V : Type*}

/-- Around every face cycle of `d`, differences `g (.snd) - g (.fst)` telescope to `0`. -/
lemma faceSum_diff_eq_zero {A : Type*} [AddCommGroup A] {G : SimpleGraph V}
    (M : PlanarMap G) (g : V → A) (d : G.Dart) :
    ∑ i : Fin (Function.minimalPeriod M.facePerm d),
      (g ((M.facePerm ^ i.1) d).snd - g ((M.facePerm ^ i.1) d).fst) = 0 := by
  set m := Function.minimalPeriod M.facePerm d
  have hstep : ∀ k : ℕ, ((M.facePerm ^ k) d).snd = ((M.facePerm ^ (k + 1)) d).fst := by
    intro k
    rw [pow_succ', Perm.mul_apply, M.facePerm_fst]
  have hsum : (∑ i : Fin m, (g ((M.facePerm ^ i.1) d).snd - g ((M.facePerm ^ i.1) d).fst)) =
      ∑ i ∈ Finset.range m, (g ((M.facePerm ^ (i + 1)) d).fst - g ((M.facePerm ^ i) d).fst) := by
    rw [← Fin.sum_univ_eq_sum_range (fun i ↦ g ((M.facePerm ^ (i + 1)) d).fst -
      g ((M.facePerm ^ i) d).fst) m]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hstep i.1]
  rw [hsum, Finset.sum_range_sub (fun i ↦ g ((M.facePerm ^ i) d).fst) m, pow_zero, Perm.coe_one,
    id_eq, show (M.facePerm ^ m) d = d from by
      simpa only [Perm.coe_pow] using Function.iterate_minimalPeriod (f := M.facePerm) (x := d),
    sub_self]

/-- Around every vertex `v`, `rot`-orbit differences `R ⟦.symm⟧ - R ⟦.⟧` telescope to `0`. -/
lemma rotSum_faceDiff_eq_zero [Finite V] [DecidableEq V] {A : Type*} [AddCommGroup A]
    {G : SimpleGraph V} [Fintype G.Dart]
    (h2 : G.IsVertexConnected 2) (M : PlanarMap G)
    (R : Quotient (SameCycle.setoid M.facePerm) → A) (v : V) :
    ∑ d ∈ Finset.univ.filter (fun x : G.Dart ↦ x.fst = v),
      (R (Quotient.mk _ d.symm) - R (Quotient.mk _ d)) = 0 := by
  classical
  let _ := Fintype.ofFinite V
  have hconn := h2.connected (by decide)
  have hnt : Nontrivial V := by
    have h3 : 3 ≤ Nat.card V := h2.add_one_le_natCard (n := 2)
    rw [Nat.card_eq_fintype_card] at h3
    exact Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨w, hw⟩ := no_isolated_of_connected hconn v
  let d₀ : G.Dart := ⟨(v, w), hw⟩
  set k := Function.minimalPeriod M.rot d₀
  have hinj : Function.Injective (fun i : Fin k ↦ (M.rot ^ i.1) d₀) := by
    intro i j hij
    exact Fin.ext (Function.iterate_injOn_Iio_minimalPeriod i.2 j.2
      (by simpa only [Perm.coe_pow] using hij))
  have hrot_fst_pow : ∀ n : ℕ, ((M.rot ^ n) d₀).fst = v := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => rw [pow_succ', Perm.mul_apply, M.rot_fst, ih]
  have himg : Finset.univ.image (fun i : Fin k ↦ (M.rot ^ i.1) d₀) =
      Finset.univ.filter (fun x : G.Dart ↦ x.fst = v) := by
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
    constructor
    · rintro ⟨i, rfl⟩; exact hrot_fst_pow i.1
    · intro hxf
      have hsc := M.sameCycle_of_fst_eq d₀ x hxf.symm
      obtain ⟨n, hn⟩ := hsc.exists_nat_pow_eq
      have hk_pos : 0 < k :=
        Function.minimalPeriod_pos_of_mem_periodicPts (M.rot.injective.mem_periodicPts d₀)
      refine ⟨⟨n % k, Nat.mod_lt n hk_pos⟩, ?_⟩
      simpa only [Perm.coe_pow] using
        (Function.iterate_mod_minimalPeriod_eq (f := M.rot) (x := d₀) (n := n)).trans hn
  rw [← himg, Finset.sum_image (fun i _ j _ h ↦ hinj h)]
  have hface_rot : ∀ d : G.Dart,
      (Quotient.mk (SameCycle.setoid M.facePerm) d.symm) =
        Quotient.mk (SameCycle.setoid M.facePerm) (M.rot d) := by
    intro d
    apply Quotient.sound
    exact ⟨1, by rw [zpow_one, M.facePerm_apply, Dart.symm_symm]⟩
  have hsum : (∑ i : Fin k, (R (Quotient.mk _ ((M.rot ^ i.1) d₀).symm) -
        R (Quotient.mk _ ((M.rot ^ i.1) d₀)))) =
      ∑ i ∈ Finset.range k,
        (R (Quotient.mk _ ((M.rot ^ (i + 1)) d₀)) - R (Quotient.mk _ ((M.rot ^ i) d₀))) := by
    rw [← Fin.sum_univ_eq_sum_range _ k]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hface_rot ((M.rot ^ i.1) d₀), pow_succ', Perm.mul_apply]
  rw [hsum, Finset.sum_range_sub (fun i ↦ R (Quotient.mk _ ((M.rot ^ i) d₀))) k, pow_zero,
    Perm.coe_one, id_eq]
  have hfix : (M.rot ^ k) d₀ = d₀ := by
    simpa only [Perm.coe_pow] using Function.iterate_minimalPeriod (f := M.rot) (x := d₀)
  rw [hfix, sub_self]

private lemma card_filter_eq_zero_mod_two_even {α : Type*} (s : Finset α) (p : α → Prop)
    [DecidablePred p]
    (hsum : (∑ x ∈ s, (if p x then (1 : ZMod 2) else 0)) = 0) :
    Even (s.filter p).card := by
  have hcast : (∑ x ∈ s, (if p x then (1 : ZMod 2) else 0)) =
      ((s.filter p).card : ZMod 2) := by
    simp
  rw [hcast] at hsum
  have hmod : (s.filter p).card % 2 = 0 := by
    have := congrArg ZMod.val hsum
    simpa [ZMod.val_natCast] using this
  exact Nat.even_iff.mpr hmod

private structure DualSpanningTree {V : Type*} {G : SimpleGraph V} (M : PlanarMap G) where
  T : SimpleGraph V
  hTG : T ≤ G
  hT : T.IsTree
  D : SimpleGraph (Quotient (SameCycle.setoid M.facePerm))
  hD_def : ∀ q₁ q₂, D.Adj q₁ q₂ → ∃ d : G.Dart,
    Quotient.mk _ d = q₁ ∧ Quotient.mk _ d.symm = q₂ ∧ ¬ T.Adj d.fst d.snd
  hD_mk : ∀ d : G.Dart, Quotient.mk (SameCycle.setoid M.facePerm) d ≠
      Quotient.mk (SameCycle.setoid M.facePerm) d.symm →
      ¬ T.Adj d.fst d.snd →
      D.Adj (Quotient.mk _ d) (Quotient.mk _ d.symm)
  hD_tree : D.IsTree
  edgeProj : Sym2 V → Sym2 (Quotient (SameCycle.setoid M.facePerm))
  hedgeProj_dart : ∀ d : G.Dart,
    edgeProj s(d.fst, d.snd) =
      s(Quotient.mk (SameCycle.setoid M.facePerm) d,
        Quotient.mk (SameCycle.setoid M.facePerm) d.symm)
  hD_inj : Set.InjOn edgeProj (G.edgeSet \ T.edgeSet)

private noncomputable def buildDualSpanningTree [Finite V] [DecidableEq V] {G : SimpleGraph V}
    [Fintype G.Dart] (h2 : G.IsVertexConnected 2) (M : PlanarMap G) :
    DualSpanningTree M := by
  classical
  let _ := Fintype.ofFinite V
  let _ := Fintype.ofFinite (Quotient (SameCycle.setoid M.facePerm))
  have hconn := h2.connected (by decide)
  have hnt : Nontrivial V := by
    have h3 : 3 ≤ Nat.card V := h2.add_one_le_natCard (n := 2)
    rw [Nat.card_eq_fintype_card] at h3
    exact Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have : Nonempty V := hconn.nonempty
  have : Nonempty G.Dart := by
    obtain ⟨w_arb, hw_arb⟩ := no_isolated_of_connected hconn (Classical.arbitrary V)
    exact ⟨⟨(Classical.arbitrary V, w_arb), hw_arb⟩⟩
  let T := hconn.exists_isTree_le.choose
  have hTG : T ≤ G := hconn.exists_isTree_le.choose_spec.1
  have hT : T.IsTree := hconn.exists_isTree_le.choose_spec.2
  let Faces := Quotient (SameCycle.setoid M.facePerm)
  let D : SimpleGraph Faces :=
    { Adj := fun q₁ q₂ ↦
        q₁ ≠ q₂ ∧ ∃ d : G.Dart, Quotient.mk _ d = q₁ ∧ Quotient.mk _ d.symm = q₂ ∧
          ¬ T.Adj d.fst d.snd
      symm := ⟨by
        rintro q₁ q₂ ⟨hne, d, rfl, rfl, hnotT⟩
        exact ⟨hne.symm, d.symm, rfl, by simp, fun h ↦ hnotT h.symm⟩⟩
      loopless := ⟨fun _ ⟨h, _⟩ ↦ h rfl⟩ }
  have hD_conn : D.Connected := by
    rw [connected_iff]
    refine ⟨fun q₁ q₂ ↦ ?_, ⟨Quotient.mk _ (Classical.arbitrary G.Dart)⟩⟩
    obtain ⟨d₁, rfl⟩ := Quotient.exists_rep q₁
    by_contra hnot_reach
    let S : Set Faces := {q | D.Reachable (Quotient.mk _ d₁) q}
    have hS_diff : ∀ d : G.Dart, (Quotient.mk _ d ∈ S) ≠ (Quotient.mk _ d.symm ∈ S) →
        T.Adj d.fst d.snd := by
      intro d hne
      by_contra hnotT
      have hsf_ne : (Quotient.mk (SameCycle.setoid M.facePerm) d) ≠
          Quotient.mk (SameCycle.setoid M.facePerm) d.symm := fun h ↦ hne (by simp [h])
      have hadj : D.Adj (Quotient.mk _ d) (Quotient.mk _ d.symm) :=
        ⟨hsf_ne, d, rfl, rfl, hnotT⟩
      exact hne (propext ⟨fun h ↦ h.trans hadj.reachable, fun h ↦ h.trans hadj.symm.reachable⟩)
    let B : SimpleGraph V :=
      { Adj := fun u v ↦ ∃ h : G.Adj u v,
          (Quotient.mk (SameCycle.setoid M.facePerm) ⟨(u, v), h⟩ ∈ S) ≠
            (Quotient.mk (SameCycle.setoid M.facePerm) (⟨(u, v), h⟩ : G.Dart).symm ∈ S)
        symm := ⟨fun u v ⟨h, hne⟩ ↦ ⟨h.symm, fun heq ↦ hne heq.symm⟩⟩
        loopless := ⟨fun _ ⟨h, _⟩ ↦ G.loopless.irrefl _ h⟩ }
    have hBT : B ≤ T := fun _ _ ⟨h, hne⟩ ↦ hS_diff ⟨(_, _), h⟩ hne
    have hB_acyc : B.IsAcyclic := hT.isAcyclic.anti hBT
    have hB_even : ∀ v : V, Even (B.degree v) := by
      intro v
      let χ : Faces → ZMod 2 := fun q ↦ if q ∈ S then 1 else 0
      have hrot_sum := rotSum_faceDiff_eq_zero h2 M χ v
      have hev := card_filter_eq_zero_mod_two_even
        (Finset.univ.filter (fun x : G.Dart ↦ x.fst = v))
        (fun d ↦ χ (Quotient.mk _ d.symm) - χ (Quotient.mk _ d) ≠ 0)
        (by
          refine Eq.trans ?_ hrot_sum
          refine Finset.sum_congr rfl fun d _ ↦ ?_
          dsimp only [χ]
          by_cases h1 : Quotient.mk (SameCycle.setoid M.facePerm) d.symm ∈ S <;>
            by_cases h2' : Quotient.mk (SameCycle.setoid M.facePerm) d ∈ S <;>
            simp [h1, h2'])
      have hdeg_eq : B.degree v = ((Finset.univ.filter (fun x : G.Dart ↦ x.fst = v)).filter
          (fun d ↦ χ (Quotient.mk _ d.symm) - χ (Quotient.mk _ d) ≠ 0)).card := by
        change (B.neighborFinset v).card = _
        refine Finset.card_bij (fun w hw ↦
            (⟨(v, w), ((mem_neighborFinset B v w).mp hw).1⟩ : G.Dart))
          ?_ ?_ ?_
        · intro w hw
          obtain ⟨hadj, hne⟩ := (mem_neighborFinset B v w).mp hw
          refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, ?_⟩
          dsimp only [χ]
          let d₀ : G.Dart := ⟨(v, w), hadj⟩
          change (if Quotient.mk _ d₀.symm ∈ S then (1 : ZMod 2) else 0) -
            (if Quotient.mk _ d₀ ∈ S then 1 else 0) ≠ 0
          by_cases h1 : Quotient.mk (SameCycle.setoid M.facePerm) d₀.symm ∈ S <;>
            by_cases h2' : Quotient.mk (SameCycle.setoid M.facePerm) d₀ ∈ S
          · exact absurd (propext ⟨fun _ ↦ h1, fun _ ↦ h2'⟩) hne
          · simp [h1, h2']
          · simp [h1, h2']
          · exact absurd (propext ⟨fun h ↦ (h2' h).elim, fun h ↦ (h1 h).elim⟩) hne
        · intro _ _ _ _ h
          exact congrArg (fun x : G.Dart ↦ x.snd) h
        · intro d hd_mem
          rw [Finset.mem_filter, Finset.mem_filter] at hd_mem
          have hd : d.fst = v := hd_mem.1.2
          have hne : (Quotient.mk (SameCycle.setoid M.facePerm) d ∈ S) ≠
              (Quotient.mk (SameCycle.setoid M.facePerm) d.symm ∈ S) := by
            intro heq
            apply hd_mem.2
            dsimp only [χ]
            simp [heq]
          rcases d with ⟨⟨x, y⟩, hxy⟩
          dsimp only at hd hne
          subst hd
          exact ⟨y, (mem_neighborFinset B x y).mpr ⟨hxy, hne⟩, rfl⟩
      rw [hdeg_eq]
      exact hev
    have hB_bot := eq_bot_of_isAcyclic_of_even_degree hB_acyc hB_even
    have hS_symm : ∀ d : G.Dart, (Quotient.mk _ d ∈ S) ↔ (Quotient.mk _ d.symm ∈ S) := by
      intro d
      by_contra hne
      have hBadj : B.Adj d.fst d.snd := ⟨d.adj, fun h ↦ hne (iff_of_eq h)⟩
      rw [hB_bot] at hBadj
      exact hBadj
    have hS_rot : ∀ d : G.Dart, (Quotient.mk _ (M.rot d) ∈ S) ↔ (Quotient.mk _ d ∈ S) := by
      intro d
      have h1 : Quotient.mk (SameCycle.setoid M.facePerm) (M.rot d) =
          Quotient.mk (SameCycle.setoid M.facePerm) d.symm := by
        symm
        apply Quotient.sound
        exact ⟨1, by rw [zpow_one, M.facePerm_apply, Dart.symm_symm]⟩
      rw [h1]
      exact (hS_symm d).symm
    have hconst := dart_prop_const_of_rot_symm M hconn (fun d ↦ Quotient.mk _ d ∈ S) hS_rot
      (fun d ↦ (hS_symm d).symm)
    obtain ⟨d₂, rfl⟩ := Quotient.exists_rep q₂
    exact hnot_reach ((hconst d₁ d₂).mp (Reachable.refl _))
  let nonTEdges : Finset (Sym2 V) := G.edgeFinset \ T.edgeFinset
  let edgeProj : Sym2 V → Sym2 Faces := fun e ↦
    Sym2.lift ⟨fun u v ↦ if huv : G.Adj u v then
        s(Quotient.mk (SameCycle.setoid M.facePerm) ⟨(u, v), huv⟩,
          Quotient.mk (SameCycle.setoid M.facePerm) ⟨(v, u), huv.symm⟩)
      else s(Quotient.mk _ (Classical.arbitrary G.Dart),
          Quotient.mk _ (Classical.arbitrary G.Dart)),
      by
        intro u v
        dsimp only
        split_ifs with h1 h2' h2'
        · exact Sym2.eq_swap
        · exact (h2' h1.symm).elim
        · exact (h1 h2'.symm).elim
        · rfl⟩ e
  have hedgeProj_dart : ∀ d : G.Dart,
      edgeProj s(d.fst, d.snd) =
        s(Quotient.mk (SameCycle.setoid M.facePerm) d,
          Quotient.mk (SameCycle.setoid M.facePerm) d.symm) := by
    intro d
    rcases d with ⟨⟨u, v⟩, huv⟩
    simp [edgeProj, huv]
  have hedgeProj_image : nonTEdges.image edgeProj = D.edgeFinset := by
    ext ed
    simp only [Finset.mem_image, nonTEdges, Finset.mem_sdiff, SimpleGraph.mem_edgeFinset]
    constructor
    · rintro ⟨e, ⟨heG, heT⟩, rfl⟩
      induction e using Sym2.ind with | _ u v =>
      have huv : G.Adj u v := heG
      rw [hedgeProj_dart ⟨(u, v), huv⟩]
      refine ⟨fun hsf ↦ not_sameFace_symm h2 M ⟨(u, v), huv⟩ (Quotient.eq.mp hsf),
        ⟨(u, v), huv⟩, rfl, rfl, heT⟩
    · intro hed
      induction ed using Sym2.ind with | _ q₁ q₂ =>
      have hadj : D.Adj q₁ q₂ := hed
      obtain ⟨_, d, rfl, rfl, hnotT⟩ := hadj
      exact ⟨s(d.fst, d.snd), ⟨d.adj, hnotT⟩, hedgeProj_dart d⟩
  have heu := euler_formula M hconn
  have hT_edges : T.edgeFinset.card + 1 = Fintype.card V := hT.card_edgeFinset
  have hT_sub : T.edgeFinset ⊆ G.edgeFinset := fun e he ↦
    G.mem_edgeFinset.mpr (edgeSet_mono hTG (T.mem_edgeFinset.mp he))
  have hdiff_card : nonTEdges.card + 1 = Fintype.card Faces := by
    dsimp only [nonTEdges]
    rw [Finset.card_sdiff_of_subset hT_sub]
    have hE : (G.edgeFinset.card : ℤ) = (G.edgeSet.ncard : ℤ) := by
      rw [← G.coe_edgeFinset, Set.ncard_coe_finset]
    have hF : (Fintype.card Faces : ℤ) = (TauCeti.orbitCount M.facePerm : ℤ) := by
      rw [TauCeti.orbitCount_def, Nat.card_eq_fintype_card]
    have hV : (Fintype.card V : ℤ) = (Nat.card V : ℤ) := by
      rw [Nat.card_eq_fintype_card]
    have hcard_le : T.edgeFinset.card ≤ G.edgeFinset.card := Finset.card_le_card hT_sub
    omega
  have hD_card_le : D.edgeFinset.card ≤ nonTEdges.card := by
    rw [← hedgeProj_image]
    exact Finset.card_image_le
  have hD_nc : Nat.card D.edgeSet = D.edgeFinset.card := by
    rw [Nat.card_coe_set_eq, ← D.coe_edgeFinset, Set.ncard_coe_finset]
  have hD_ge : Fintype.card Faces ≤ D.edgeFinset.card + 1 := by
    have hle := hD_conn.card_vert_le_card_edgeSet_add_one
    rw [Nat.card_eq_fintype_card, hD_nc] at hle
    exact hle
  have hD_eq : D.edgeFinset.card = nonTEdges.card := by omega
  have hD_inj : Set.InjOn edgeProj (nonTEdges : Set (Sym2 V)) := by
    rw [← Finset.card_image_iff, hedgeProj_image, hD_eq]
  have hD_tree : D.IsTree := by
    rw [isTree_iff_connected_and_card]
    refine ⟨hD_conn, ?_⟩
    rw [hD_nc, Nat.card_eq_fintype_card]
    omega
  have hD_inj_set : Set.InjOn edgeProj (G.edgeSet \ T.edgeSet) := by
    intro e₁ he₁ e₂ he₂ heq
    apply hD_inj
    · exact Finset.mem_sdiff.mpr ⟨G.mem_edgeFinset.mpr he₁.1, fun h ↦ he₁.2 (T.mem_edgeFinset.mp h)⟩
    · exact Finset.mem_sdiff.mpr ⟨G.mem_edgeFinset.mpr he₂.1, fun h ↦ he₂.2 (T.mem_edgeFinset.mp h)⟩
    · exact heq
  exact
    { T := T
      hTG := hTG
      hT := hT
      D := D
      hD_def := fun _ _ h ↦ h.2
      hD_mk := fun d hne hnotT ↦ ⟨hne, d, rfl, rfl, hnotT⟩
      hD_tree := hD_tree
      edgeProj := edgeProj
      hedgeProj_dart := hedgeProj_dart
      hD_inj := hD_inj_set }

/-- **Primal Exactness (`H¹(M; A) = 0`)**: every antisymmetric `1`-cochain `ω` summing to `0`
around every face cycle of a finite `2`-connected planar map is exact (`ω d = f d.snd - f d.fst`).
-/
theorem exact_of_faceSum_eq_zero [Finite V] {A : Type*} [AddCommGroup A] {G : SimpleGraph V}
    (h2 : G.IsVertexConnected 2) (M : PlanarMap G) (ω : G.Dart → A)
    (hsymm : ∀ d : G.Dart, ω d.symm = -ω d)
    (hface : ∀ d : G.Dart,
      ∑ i : Fin (Function.minimalPeriod M.facePerm d), ω ((M.facePerm ^ i.1) d) = 0) :
    ∃ f : V → A, ∀ d : G.Dart, ω d = f d.snd - f d.fst := by
  classical
  let _ := Fintype.ofFinite V
  let _ : Finite G.Dart := M.finite_dart
  let _ : Fintype G.Dart := Fintype.ofFinite _
  have hconn := h2.connected (by decide)
  have : Nonempty V := hconn.nonempty
  let dst := buildDualSpanningTree h2 M
  obtain ⟨f, hfT⟩ := exists_potential_of_isTree dst.hTG dst.hT ω hsymm
  let δ : G.Dart → A := fun d ↦ ω d - (f d.snd - f d.fst)
  have hδ_symm : ∀ d : G.Dart, δ d.symm = -δ d := fun d ↦ by
    simp only [δ, hsymm d, Dart.fst_symm]
    change -ω d - (f d.fst - f d.snd) = -(ω d - (f d.snd - f d.fst))
    abel
  have hδ_face : ∀ d : G.Dart,
      ∑ i : Fin (Function.minimalPeriod M.facePerm d), δ ((M.facePerm ^ i.1) d) = 0 := by
    intro d
    simp only [δ, Finset.sum_sub_distrib, hface d, faceSum_diff_eq_zero M f d, sub_zero]
  have hδ_T : ∀ d : G.Dart, dst.T.Adj d.fst d.snd → δ d = 0 := fun d hTadj ↦ by
    simp only [δ, hfT d hTadj, sub_self]
  let Faces := Quotient (SameCycle.setoid M.facePerm)
  let B' : SimpleGraph Faces :=
    { Adj := fun q₁ q₂ ↦
        ∃ d : G.Dart, Quotient.mk _ d = q₁ ∧ Quotient.mk _ d.symm = q₂ ∧
          ¬ dst.T.Adj d.fst d.snd ∧ δ d ≠ 0
      symm := ⟨fun q₁ q₂ ⟨d, h1, h2', hnotT, hδ⟩ ↦ by
        refine ⟨d.symm, h2', by simpa using h1, fun h ↦ hnotT h.symm, fun h0 ↦ hδ ?_⟩
        have := hδ_symm d
        rw [h0] at this
        exact neg_eq_zero.mp this.symm⟩
      loopless := ⟨fun _ ⟨d, h1, h2', _, _⟩ ↦
        not_sameFace_symm h2 M d (Quotient.eq.mp (h1.trans h2'.symm))⟩ }
  have hB'_le : B' ≤ dst.D := fun q₁ q₂ ⟨d, h1, h2', hnotT, _⟩ ↦ by
    subst h1; subst h2'
    exact dst.hD_mk d (fun heq ↦ not_sameFace_symm h2 M d (Quotient.eq.mp heq)) hnotT
  have hB'_acyc : B'.IsAcyclic := dst.hD_tree.isAcyclic.anti hB'_le
  let _ : Fintype Faces := Fintype.ofFinite _
  have hB'_bot : B' = ⊥ := by
    by_contra hne
    obtain ⟨q₀, hq₀_deg⟩ := exists_degree_one_of_isAcyclic_ne_bot hB'_acyc hne
    obtain ⟨d₀, rfl⟩ := Quotient.exists_rep q₀
    have huniq_n : (B'.neighborFinset (Quotient.mk _ d₀)).card = 1 := hq₀_deg
    obtain ⟨q₁, hq₁_s⟩ := Finset.card_eq_one.mp huniq_n
    have hq₁_mem : q₁ ∈ B'.neighborFinset (Quotient.mk _ d₀) := by
      rw [hq₁_s]; exact Finset.mem_singleton_self q₁
    have hq₁_adj : B'.Adj (Quotient.mk _ d₀) q₁ := (B'.mem_neighborFinset _ _).mp hq₁_mem
    obtain ⟨d₁, hd₁_face, hq₁_eq, hnotT₁, hδ₁⟩ := hq₁_adj
    have hsf₁ : M.SameFace d₀ d₁ := Quotient.eq.mp hd₁_face.symm
    obtain ⟨k₁, hk₁_lt, hk₁_eq⟩ := (sameFace_iff_exists_lt_minimalPeriod M d₀ d₁).mp hsf₁
    set m := Function.minimalPeriod M.facePerm d₀
    have hface_d₀ := hδ_face d₀
    have hother_zero : ∀ i : Fin m, i.1 ≠ k₁ → δ ((M.facePerm ^ i.1) d₀) = 0 := by
      intro i hi_ne
      by_contra hδi
      set di := (M.facePerm ^ i.1) d₀
      have hT_not : ¬ dst.T.Adj di.fst di.snd := fun hTadj ↦ hδi (hδ_T di hTadj)
      have hdi_face : M.SameFace d₀ di := ⟨(i.1 : ℤ), by rw [zpow_natCast]⟩
      have hdi_q : Quotient.mk (SameCycle.setoid M.facePerm) di = Quotient.mk _ d₀ :=
        Quotient.sound hdi_face.symm
      have hdi_adj : B'.Adj (Quotient.mk _ d₀) (Quotient.mk _ di.symm) :=
        ⟨di, hdi_q, rfl, hT_not, hδi⟩
      have hdi_mem : Quotient.mk _ di.symm ∈ B'.neighborFinset (Quotient.mk _ d₀) :=
        (B'.mem_neighborFinset _ _).mpr hdi_adj
      have hq_eq : Quotient.mk (SameCycle.setoid M.facePerm) di.symm = q₁ := by
        rw [hq₁_s] at hdi_mem
        exact Finset.mem_singleton.mp hdi_mem
      have he_eq : dst.edgeProj s(di.fst, di.snd) = dst.edgeProj s(d₁.fst, d₁.snd) := by
        rw [dst.hedgeProj_dart di, dst.hedgeProj_dart d₁, hdi_q, hd₁_face, hq₁_eq, hq_eq]
      have hs_eq : s(di.fst, di.snd) = s(d₁.fst, d₁.snd) :=
        dst.hD_inj ⟨di.adj, hT_not⟩ ⟨d₁.adj, hnotT₁⟩ he_eq
      have hdi_eq : di = d₁ ∨ di = d₁.symm := by
        rcases Sym2.eq_iff.mp hs_eq with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
        · exact Or.inl (Dart.ext _ _ (Prod.ext h1' h2'))
        · exact Or.inr (Dart.ext _ _ (Prod.ext h1' h2'))
      rcases hdi_eq with h | h
      · have hpow_eq : (M.facePerm ^ i.1) d₀ = (M.facePerm ^ k₁) d₀ := h.trans hk₁_eq.symm
        exact hi_ne (Function.iterate_injOn_Iio_minimalPeriod i.2 hk₁_lt
          (by simpa only [Perm.coe_pow] using hpow_eq))
      · have hsf_symm : M.SameFace d₁ d₁.symm :=
          (hsf₁.symm.trans hdi_face).trans (h ▸ M.sameFace_refl d₁.symm)
        exact not_sameFace_symm h2 M d₁ hsf_symm
    have hsum_eq : (∑ i : Fin m, δ ((M.facePerm ^ i.1) d₀)) = δ d₁ := by
      have hk_fin : (⟨k₁, hk₁_lt⟩ : Fin m) ∈ Finset.univ := Finset.mem_univ _
      rw [← Finset.add_sum_erase Finset.univ (fun i : Fin m ↦ δ ((M.facePerm ^ i.1) d₀)) hk_fin,
        hk₁_eq]
      have hzero :
          ∑ i ∈ (Finset.univ.erase (⟨k₁, hk₁_lt⟩ : Fin m)), δ ((M.facePerm ^ i.1) d₀) = 0 :=
        Finset.sum_eq_zero fun i hi ↦ hother_zero i (fun h ↦ (Finset.mem_erase.mp hi).1 (Fin.ext h))
      rw [hzero, add_zero]
    rw [hsum_eq] at hface_d₀
    exact hδ₁ hface_d₀
  refine ⟨f, fun d ↦ ?_⟩
  have hδ0 : δ d = 0 := by
    by_cases hT : dst.T.Adj d.fst d.snd
    · exact hδ_T d hT
    · by_contra hne
      have hadj : B'.Adj (Quotient.mk _ d) (Quotient.mk _ d.symm) := ⟨d, rfl, rfl, hT, hne⟩
      rw [hB'_bot] at hadj
      exact hadj
  exact sub_eq_zero.mp hδ0

private noncomputable def dualTreeWalkSum {V : Type*} {G T : SimpleGraph V}
    (M : PlanarMap G) (hT : T ≤ G) (c : Sym2 V → ZMod 2)
    {D : SimpleGraph (Quotient (SameCycle.setoid M.facePerm))}
    (hD_def : ∀ q₁ q₂, D.Adj q₁ q₂ → ∃ d : G.Dart,
      Quotient.mk _ d = q₁ ∧ Quotient.mk _ d.symm = q₂ ∧ ¬ T.Adj d.fst d.snd) :
    {q₁ q₂ : Quotient (SameCycle.setoid M.facePerm)} → D.Walk q₁ q₂ → ZMod 2
  | _, _, .nil => 0
  | _, _, .cons h p =>
      let d := (hD_def _ _ h).choose
      c s(d.fst, d.snd) + dualTreeWalkSum M hT c hD_def p

private lemma dualTreeWalkSum_concat {V : Type*} {G T : SimpleGraph V}
    (M : PlanarMap G) (hT : T ≤ G) (c : Sym2 V → ZMod 2)
    {D : SimpleGraph (Quotient (SameCycle.setoid M.facePerm))}
    (hD_def : ∀ q₁ q₂, D.Adj q₁ q₂ → ∃ d : G.Dart,
      Quotient.mk _ d = q₁ ∧ Quotient.mk _ d.symm = q₂ ∧ ¬ T.Adj d.fst d.snd)
    {q₁ q₂ q₃ : Quotient (SameCycle.setoid M.facePerm)} (p : D.Walk q₁ q₂) (h : D.Adj q₂ q₃) :
    dualTreeWalkSum M hT c hD_def (p.concat h) =
      dualTreeWalkSum M hT c hD_def p +
        c s((hD_def _ _ h).choose.fst, (hD_def _ _ h).choose.snd) := by
  induction p with
  | nil => simp [Walk.concat, dualTreeWalkSum]
  | cons hadj q ih => simp only [Walk.concat_cons, dualTreeWalkSum, ih, add_assoc]

private lemma zmod2_cases : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide

/-- Iterating `M.rot` preserves the tail vertex `Dart.fst`. -/
lemma rot_pow_fst {V : Type*} {G : SimpleGraph V} (M : PlanarMap G) (d : G.Dart) (n : ℕ) :
    ((M.rot ^ n) d).fst = d.fst := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ', Perm.mul_apply, M.rot_fst, ih]

/-- **Dual Exactness (`H₁(M; ℤ/2) = 0`)**: every symmetric `ZMod 2`-valued edge `1`-chain
`c` with even degree at every vertex is the face-boundary coboundary of a `ZMod 2` potential `R` on
faces (`c s(d.fst, d.snd) = R ⟦d.symm⟧ + R ⟦d⟧`). -/
theorem dualExact_of_vertexSum_eq_zero [Finite V] {G : SimpleGraph V}
    (h2 : G.IsVertexConnected 2) (M : PlanarMap G) (c : Sym2 V → ZMod 2)
    (hvertex : ∀ v : V,
      let _ := Fintype.ofFinite V
      let _ : Finite G.Dart := M.finite_dart
      let _ : Fintype G.Dart := Fintype.ofFinite _
      ∀ _ : DecidableEq V,
      (∑ d ∈ Finset.univ.filter (fun x : G.Dart ↦ x.fst = v), c s(d.fst, d.snd)) = 0) :
    ∃ R : Quotient (SameCycle.setoid M.facePerm) → ZMod 2,
      ∀ d : G.Dart, c s(d.fst, d.snd) = R (Quotient.mk _ d.symm) + R (Quotient.mk _ d) := by
  classical
  let _ := Fintype.ofFinite V
  let _ : Finite G.Dart := M.finite_dart
  let _ : Fintype G.Dart := Fintype.ofFinite _
  have hconn := h2.connected (by decide)
  have hnt : Nontrivial V := by
    have h3 : 3 ≤ Nat.card V := h2.add_one_le_natCard (n := 2)
    rw [Nat.card_eq_fintype_card] at h3
    exact Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have : Nonempty V := hconn.nonempty
  obtain ⟨w_arb, hw_arb⟩ := no_isolated_of_connected hconn (Classical.arbitrary V)
  have : Nonempty G.Dart := ⟨⟨(Classical.arbitrary V, w_arb), hw_arb⟩⟩
  let dst := buildDualSpanningTree h2 M
  let Faces := Quotient (SameCycle.setoid M.facePerm)
  let _ : Fintype Faces := Fintype.ofFinite _
  let q₀ : Faces := Quotient.mk _ (Classical.arbitrary G.Dart)
  let p_of (q : Faces) : dst.D.Walk q₀ q := Classical.choose (dst.hD_tree.existsUnique_path q₀ q)
  have hp_path (q : Faces) : (p_of q).IsPath :=
    (Classical.choose_spec (dst.hD_tree.existsUnique_path q₀ q)).1
  have hp_uniq (q : Faces) {w : dst.D.Walk q₀ q} (hw : w.IsPath) : w = p_of q :=
    (Classical.choose_spec (dst.hD_tree.existsUnique_path q₀ q)).2 w hw
  let R : Faces → ZMod 2 := fun q ↦ dualTreeWalkSum M dst.hTG c dst.hD_def (p_of q)
  have hR_nonT : ∀ d : G.Dart, ¬ dst.T.Adj d.fst d.snd →
      c s(d.fst, d.snd) = R (Quotient.mk _ d.symm) + R (Quotient.mk _ d) := by
    intro d hnotT
    have hsf_ne : (Quotient.mk (SameCycle.setoid M.facePerm) d) ≠
        Quotient.mk (SameCycle.setoid M.facePerm) d.symm :=
      fun h ↦ not_sameFace_symm h2 M d (Quotient.eq.mp h)
    have hDadj : dst.D.Adj (Quotient.mk _ d) (Quotient.mk _ d.symm) :=
      dst.hD_mk d hsf_ne hnotT
    let d' := (dst.hD_def _ _ hDadj).choose
    have hd'_spec := (dst.hD_def _ _ hDadj).choose_spec
    have he_eq : dst.edgeProj s(d'.fst, d'.snd) = dst.edgeProj s(d.fst, d.snd) := by
      rw [dst.hedgeProj_dart d', dst.hedgeProj_dart d, hd'_spec.1, hd'_spec.2.1]
    have hs_eq : s(d'.fst, d'.snd) = s(d.fst, d.snd) :=
      dst.hD_inj ⟨d'.adj, hd'_spec.2.2⟩ ⟨d.adj, hnotT⟩ he_eq
    have hc_eq : c s(d'.fst, d'.snd) = c s(d.fst, d.snd) := congrArg c hs_eq
    by_cases hmem : (Quotient.mk (SameCycle.setoid M.facePerm) d.symm) ∈
        (p_of (Quotient.mk _ d)).support
    · have hp_eq : p_of (Quotient.mk _ d) = (p_of (Quotient.mk _ d.symm)).concat hDadj.symm :=
        dst.hD_tree.isAcyclic.path_concat (hp_path _) (hp_path _) hDadj.symm hmem
      let d'' := (dst.hD_def _ _ hDadj.symm).choose
      have hd''_spec := (dst.hD_def _ _ hDadj.symm).choose_spec
      have he_eq'' : dst.edgeProj s(d''.fst, d''.snd) = dst.edgeProj s(d.fst, d.snd) := by
        rw [dst.hedgeProj_dart d'', dst.hedgeProj_dart d, hd''_spec.1, hd''_spec.2.1, Sym2.eq_swap]
      have hs_eq'' : s(d''.fst, d''.snd) = s(d.fst, d.snd) :=
        dst.hD_inj ⟨d''.adj, hd''_spec.2.2⟩ ⟨d.adj, hnotT⟩ he_eq''
      have hc_eq'' : c s(d''.fst, d''.snd) = c s(d.fst, d.snd) := congrArg c hs_eq''
      have hR_eq : R (Quotient.mk _ d) = R (Quotient.mk _ d.symm) + c s(d.fst, d.snd) := by
        dsimp only [R]
        rw [hp_eq, dualTreeWalkSum_concat, hc_eq'']
      rw [hR_eq, ← add_assoc, CharTwo.add_self_eq_zero, zero_add]
    · have hp_eq : p_of (Quotient.mk _ d.symm) = (p_of (Quotient.mk _ d)).concat hDadj :=
        (hp_uniq _ ((hp_path _).concat hmem hDadj)).symm
      have hR_eq : R (Quotient.mk _ d.symm) = R (Quotient.mk _ d) + c s(d.fst, d.snd) := by
        dsimp only [R]
        rw [hp_eq, dualTreeWalkSum_concat, hc_eq]
      rw [hR_eq, add_assoc, add_comm (c s(d.fst, d.snd)), ← add_assoc,
        CharTwo.add_self_eq_zero, zero_add]
  let δ : Sym2 V → ZMod 2 := fun e ↦
    Sym2.lift ⟨fun u v ↦ if huv : G.Adj u v then
        c s(u, v) + (R (Quotient.mk _ (⟨(u, v), huv⟩ : G.Dart).symm) +
          R (Quotient.mk _ (⟨(u, v), huv⟩ : G.Dart)))
      else 0,
      by
        intro u v
        dsimp only
        split_ifs with h1 h2' h2'
        · simp only [Sym2.eq_swap, Dart.symm_mk, Prod.swap_prod_mk]
          abel
        · exact (h2' h1.symm).elim
        · exact (h1 h2'.symm).elim
        · rfl⟩ e
  have hδ_dart : ∀ d : G.Dart,
      δ s(d.fst, d.snd) = c s(d.fst, d.snd) + (R (Quotient.mk _ d.symm) + R (Quotient.mk _ d)) := by
    intro d
    rcases d with ⟨⟨u, v⟩, huv⟩
    simp [δ, huv]
  let B : SimpleGraph V :=
    { Adj := fun u v ↦ G.Adj u v ∧ δ s(u, v) ≠ 0
      symm := ⟨fun u v ⟨h, hne⟩ ↦ ⟨h.symm, by simpa only [Sym2.eq_swap] using hne⟩⟩
      loopless := ⟨fun _ ⟨h, _⟩ ↦ G.loopless.irrefl _ h⟩ }
  have hBT : B ≤ dst.T := by
    intro u v ⟨hadj, hne⟩
    by_contra hnotT
    apply hne
    rw [hδ_dart ⟨(u, v), hadj⟩, hR_nonT ⟨(u, v), hadj⟩ hnotT, CharTwo.add_self_eq_zero]
  have hB_acyc : B.IsAcyclic := dst.hT.isAcyclic.anti hBT
  have hB_even : ∀ v : V, Even (B.degree v) := by
    intro v
    have hrot := rotSum_faceDiff_eq_zero h2 M (fun q ↦ R q) v
    have hrot2 : (∑ d ∈ Finset.univ.filter (fun x : G.Dart ↦ x.fst = v),
        (R (Quotient.mk _ d.symm) + R (Quotient.mk _ d))) = 0 := by
      refine Eq.trans ?_ hrot
      refine Finset.sum_congr rfl fun d _ ↦ ?_
      rw [sub_eq_add_neg, CharTwo.neg_eq]
    have hvsum : (∑ d ∈ Finset.univ.filter (fun x : G.Dart ↦ x.fst = v),
        (if δ s(d.fst, d.snd) ≠ 0 then (1 : ZMod 2) else 0)) = 0 := by
      have hadd := congrArg₂ (· + ·) (hvertex v (Classical.decEq V)) hrot2
      rw [add_zero, ← Finset.sum_add_distrib] at hadd
      refine Eq.trans ?_ hadd
      refine Finset.sum_congr rfl fun d _ ↦ ?_
      rw [hδ_dart d]
      rcases zmod2_cases (c s(d.fst, d.snd) + (R (Quotient.mk _ d.symm) + R (Quotient.mk _ d)))
        with h0 | h1
      · rw [h0]; simp
      · rw [h1]; simp
    have hev := card_filter_eq_zero_mod_two_even
      (Finset.univ.filter (fun x : G.Dart ↦ x.fst = v))
      (fun d ↦ δ s(d.fst, d.snd) ≠ 0) hvsum
    have hdeg_eq : B.degree v = ((Finset.univ.filter (fun x : G.Dart ↦ x.fst = v)).filter
        (fun d ↦ δ s(d.fst, d.snd) ≠ 0)).card := by
      change (B.neighborFinset v).card = _
      refine Finset.card_bij (fun w hw ↦
          (⟨(v, w), ((mem_neighborFinset B v w).mp hw).1⟩ : G.Dart)) ?_ ?_ ?_
      · intro w hw
        obtain ⟨hadj, hne⟩ := (mem_neighborFinset B v w).mp hw
        exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, hne⟩
      · intro _ _ _ _ h
        exact congrArg (fun x : G.Dart ↦ x.snd) h
      · intro d hd_mem
        rw [Finset.mem_filter, Finset.mem_filter] at hd_mem
        have hd : d.fst = v := hd_mem.1.2
        rcases d with ⟨⟨x, y⟩, hxy⟩
        dsimp only at hd; subst hd
        exact ⟨y, (mem_neighborFinset B x y).mpr ⟨hxy, hd_mem.2⟩, rfl⟩
    rw [hdeg_eq]; exact hev
  have hB_bot := eq_bot_of_isAcyclic_of_even_degree hB_acyc hB_even
  refine ⟨R, fun d ↦ ?_⟩
  have hδ_zero : δ s(d.fst, d.snd) = 0 := by
    by_contra hne
    have hBadj : B.Adj d.fst d.snd := ⟨d.adj, hne⟩
    rw [hB_bot] at hBadj; exact hBadj
  rw [hδ_dart d] at hδ_zero
  exact CharTwo.add_eq_zero.mp hδ_zero

end PrimalAndDualExactness

end Papers.arxiv_2309_09999
