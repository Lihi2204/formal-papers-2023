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

import PaperLib.Combinatorics.StructuralDecomposition.CombinatorialWagner
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Maximal Planar Graphs, Semi-MPGs, Euler Bounds, and 3-Connectivity

Foundational combinatorial planar-map infrastructure for `arXiv:2309.09999v1` built directly on
`SimpleGraph.PlanarMap` and `SimpleGraph.PlanarRotation`:

1. **Planarity transfer**: converts `SimpleGraph.PlanarMap` to `SimpleGraph.PlanarRotation`,
   yielding `IsMapPlanar` and `IsWagnerPlanar` in Lean with standard axioms, along with
   `facePerm_pow_minimalPeriod`.
2. **MPGs, $n$-semi-MPGs (One Piece), and $e\mathcal{MPGN}4$**: defines `PlanarMap.IsMPG`,
   `PlanarMap.IsSemiMPG`, and `PlanarMap.IsExtremumNon4ColorableMPG`, with isomorphism invariance.
3. **Euler formulas, `3`-connectivity, and degree bounds**: establishes Euler's formula
   `V - E + F = 2`, exact edge and face counts for MPGs (`|E| = 3|V| - 6`, `F = 2|V| - 4`) and
   $n$-semi-MPGs (`|E| + n + 3 = 3|V|`, `F + n + 1 = 2|V|`), `3`-vertex-connectivity of every MPG
   on `≥ 4` vertices, minimum degree `3`, and `5 ≤ |V|` for $e\mathcal{MPGN}4$.

## Main declarations

* `Papers.arxiv_2309_09999.toPlanarRotation`, `Papers.arxiv_2309_09999.isMapPlanar`,
  `Papers.arxiv_2309_09999.isWagnerPlanar`, `Papers.arxiv_2309_09999.not_sameFace_symm`
* `Papers.arxiv_2309_09999.IsMPG`, `Papers.arxiv_2309_09999.IsSemiMPG`,
  `Papers.arxiv_2309_09999.IsExtremumNon4ColorableMPG`
* `Papers.arxiv_2309_09999.euler_formula`, `Papers.arxiv_2309_09999.IsMPG.ncard_edgeSet_eq`,
  `Papers.arxiv_2309_09999.IsMPG.orbitCount_facePerm_eq`,
  `Papers.arxiv_2309_09999.isVertexConnected_three_of_isMPG`,
  `Papers.arxiv_2309_09999.three_le_degree_of_isMPG`,
  `Papers.arxiv_2309_09999.five_le_card_of_isExtremumNon4ColorableMPG`
-/

public section

namespace Papers.arxiv_2309_09999

open Equiv Equiv.Perm SimpleGraph

/-! ### 1. Planarity Transfer and Basic `PlanarMap` Properties -/

section PlanarTransfer

variable {V W : Type*}

private lemma minimalPeriod_permCongr {α β : Type*} (e : α ≃ β) (σ : Perm α) (x : β) :
    Function.minimalPeriod (e.permCongr σ) x = Function.minimalPeriod σ (e.symm x) := by
  rw [Function.minimalPeriod_eq_minimalPeriod_iff]
  intro n
  have hpow : (e.permCongr σ) ^ n = e.permCongr (σ ^ n) :=
    (map_pow e.permCongrHom σ n).symm
  simp only [Function.IsPeriodicPt, Function.IsFixedPt, ← Perm.coe_pow, hpow,
    Equiv.permCongr_apply]
  exact ⟨fun h ↦ e.injective (by simpa using h), fun h ↦ by simp [h]⟩

/-- Converts a `SimpleGraph.PlanarMap G` into the equivalent `SimpleGraph.PlanarRotation G`. -/
@[expose] def toPlanarRotation {G : SimpleGraph V} (M : PlanarMap G) : PlanarRotation G where
  rot := M.rot
  fst_rot := M.rot_fst
  sameCycle_of_fst_eq := M.sameCycle_of_fst_eq
  euler_eq_two := by
    have h1 : dartRev G = G.dartSymmPerm := rfl
    rw [h1]
    exact M.euler_eq_two

@[simp]
theorem toPlanarRotation_facePerm {G : SimpleGraph V} (M : PlanarMap G) :
    (toPlanarRotation M).facePerm = G.dartSymmPerm.permCongr M.facePerm := by
  apply Equiv.ext; intro d
  apply Dart.ext; rfl

theorem minimalPeriod_toPlanarRotation_facePerm {G : SimpleGraph V} (M : PlanarMap G)
    (d : G.Dart) :
    Function.minimalPeriod (toPlanarRotation M).facePerm d =
      Function.minimalPeriod M.facePerm d.symm := by
  rw [toPlanarRotation_facePerm, minimalPeriod_permCongr]
  rfl

/-- Every finite connected planar map with at least one edge is map-planar. -/
theorem isMapPlanar [Finite V] {G : SimpleGraph V} (M : PlanarMap G)
    (hconn : G.Connected) (hne : Nonempty G.Dart) : G.IsMapPlanar :=
  (toPlanarRotation M).isMapPlanar hconn hne

/-- Every finite connected planar map with at least one edge is Wagner-planar. -/
theorem isWagnerPlanar [Finite V] {G : SimpleGraph V} (M : PlanarMap G)
    (hconn : G.Connected) (hne : Nonempty G.Dart) : G.IsWagnerPlanar :=
  (isMapPlanar M hconn hne).isWagnerPlanar

/-- In a finite `2`-connected planar map, no dart shares a face with its reversal `d.symm`. -/
theorem not_sameFace_symm [Finite V] {G : SimpleGraph V}
    (h2 : G.IsVertexConnected 2) (M : PlanarMap G) (d : G.Dart) :
    ¬ M.SameFace d d.symm := by
  classical
  let _ := Fintype.ofFinite V
  intro hsf
  obtain ⟨m, _, _, _, hc_inj, _, hsame⟩ := M.exists_faceCycle_enum h2 d
  obtain ⟨i, hi⟩ := (hsame d.symm).mp hsf
  have h1 : (M.facePerm d).fst = d.symm.fst := M.facePerm_fst d
  have hi_eq : ((M.facePerm ^ i.1) d).fst = ((M.facePerm ^ 1) d).fst := by
    rw [hi, pow_one, h1]
  have heq : i = ⟨1, by omega⟩ := hc_inj hi_eq
  have hd_eq : M.facePerm d = d.symm := by
    rw [← pow_one M.facePerm, ← show (⟨1, by omega⟩ : Fin m).1 = 1 from rfl, ← heq, hi]
  have hrot_fix : M.rot d.symm = d.symm := by
    rw [← M.facePerm_apply, hd_eq]
  have hdeg : 2 ≤ G.degree d.snd := h2.two_le_degree_of_two d.snd
  have hcard : 2 ≤ Fintype.card {x : G.Dart // x.fst = d.snd} := by
    rw [Fintype.card_congr (G.dartFstEquivNeighborSet d.snd), card_neighborSet_eq_degree]
    exact hdeg
  obtain ⟨⟨e', he'⟩, hne⟩ :=
    Fintype.exists_ne_of_one_lt_card (by omega : 1 < Fintype.card {x : G.Dart // x.fst = d.snd})
      ⟨d.symm, rfl⟩
  exact hne (Subtype.ext ((M.sameCycle_of_fst_eq d.symm e' he'.symm).eq_of_left hrot_fix).symm)

/-- In a finite `2`-connected planar map, `M.rot` has no fixed points. -/
theorem rot_ne_self [Finite V] {G : SimpleGraph V}
    (h2 : G.IsVertexConnected 2) (M : PlanarMap G) (d : G.Dart) : M.rot d ≠ d := by
  classical
  let _ := Fintype.ofFinite V
  intro hfix
  have hdeg : 2 ≤ G.degree d.fst := h2.two_le_degree_of_two d.fst
  have hcard : 2 ≤ Fintype.card {x : G.Dart // x.fst = d.fst} := by
    rw [Fintype.card_congr (G.dartFstEquivNeighborSet d.fst), card_neighborSet_eq_degree]
    exact hdeg
  obtain ⟨⟨e', he'⟩, hne⟩ :=
    Fintype.exists_ne_of_one_lt_card (by omega : 1 < Fintype.card {x : G.Dart // x.fst = d.fst})
      ⟨d, rfl⟩
  exact hne (Subtype.ext ((M.sameCycle_of_fst_eq d e' he'.symm).eq_of_left hfix).symm)

/-- Traversing `Function.minimalPeriod M.facePerm d` steps along a face cycle of `M` returns to
the starting dart `d` (via `Function.iterate_minimalPeriod`). -/
theorem facePerm_pow_minimalPeriod {G : SimpleGraph V} (M : PlanarMap G) (d : G.Dart) :
    (M.facePerm ^ Function.minimalPeriod M.facePerm d) d = d := by
  simpa only [Perm.coe_pow] using Function.iterate_minimalPeriod (f := M.facePerm) (x := d)

theorem sameFace_iff_exists_lt_minimalPeriod [Finite V] {G : SimpleGraph V}
    (M : PlanarMap G) (d₁ d₂ : G.Dart) :
    M.SameFace d₁ d₂ ↔
      ∃ k < Function.minimalPeriod M.facePerm d₁, (M.facePerm ^ k) d₁ = d₂ := by
  let _ : Finite G.Dart := M.finite_dart
  constructor
  · intro hsf
    obtain ⟨n, hn⟩ := hsf.exists_nat_pow_eq
    set m := Function.minimalPeriod M.facePerm d₁
    have hm_pos : 0 < m :=
      Function.minimalPeriod_pos_of_mem_periodicPts (M.facePerm.injective.mem_periodicPts d₁)
    refine ⟨n % m, Nat.mod_lt n hm_pos, ?_⟩
    have hmod : (M.facePerm ^ (n % m)) d₁ = (M.facePerm ^ n) d₁ := by
      simpa only [Perm.coe_pow] using
        Function.iterate_mod_minimalPeriod_eq (f := M.facePerm) (x := d₁) (n := n)
    rw [hmod, hn]
  · rintro ⟨k, _, rfl⟩
    exact ⟨(k : ℤ), by rw [zpow_natCast]⟩

/-- Minimal face period is constant along each face cycle. -/
theorem minimalPeriod_facePerm_congr {G : SimpleGraph V} (M : PlanarMap G)
    {d₁ d₂ : G.Dart} (h : M.SameFace d₁ d₂) :
    Function.minimalPeriod M.facePerm d₁ = Function.minimalPeriod M.facePerm d₂ := by
  obtain ⟨k, rfl⟩ := h
  rw [Function.minimalPeriod_eq_minimalPeriod_iff]
  intro n
  simp only [Function.IsPeriodicPt, Function.IsFixedPt, ← Perm.coe_pow]
  have hcomm : (M.facePerm ^ n) ((M.facePerm ^ k) d₁) = (M.facePerm ^ k) ((M.facePerm ^ n) d₁) := by
    rw [← Perm.mul_apply, ← Perm.mul_apply, ← zpow_natCast M.facePerm n, ← zpow_add,
      add_comm (n : ℤ) k, zpow_add]
  rw [hcomm]
  exact ((M.facePerm ^ k).injective.eq_iff).symm

end PlanarTransfer

/-! ### 2. MPGs, Semi-MPGs (One Piece), and $e\mathcal{MPGN}4$ -/

section MPGDefs

variable {V W : Type*}

/-- A combinatorial maximal planar graph (MPG) on `V`: a `2`-connected planar map on at least `3`
vertices in which every face cycle has length `3`. -/
@[expose] def IsMPG {G : SimpleGraph V} (M : PlanarMap G) : Prop :=
  3 ≤ Nat.card V ∧ G.IsVertexConnected 2 ∧ ∀ d : G.Dart, Function.minimalPeriod M.facePerm d = 3

/-- A combinatorial $n$-semi-MPG (One Piece) with outer boundary dart `d_out`: a `2`-connected
planar map on at least `3` vertices whose outer face has length `n` and every other face has length
`3`. -/
@[expose] def IsSemiMPG {G : SimpleGraph V} (M : PlanarMap G)
    (d_out : G.Dart) (n : ℕ) : Prop :=
  3 ≤ Nat.card V ∧ G.IsVertexConnected 2 ∧ Function.minimalPeriod M.facePerm d_out = n ∧
    ∀ d : G.Dart, ¬ M.SameFace d d_out → Function.minimalPeriod M.facePerm d = 3

/-- An extremum non-`4`-colorable MPG (`EP ∈ eMPGN4`): a non-`4`-colorable MPG such that every MPG
on strictly fewer vertices is `4`-colorable. -/
@[expose] def IsExtremumNon4ColorableMPG {G : SimpleGraph V} (M : PlanarMap G) : Prop :=
  IsMPG M ∧ ¬ G.Colorable 4 ∧
    ∀ ⦃n : ℕ⦄ ⦃H : SimpleGraph (Fin n)⦄ (MH : PlanarMap H),
      IsMPG MH → n < Nat.card V → H.Colorable 4

theorem isMPG_def {G : SimpleGraph V} (M : PlanarMap G) :
    IsMPG M = (3 ≤ Nat.card V ∧ G.IsVertexConnected 2 ∧
      ∀ d : G.Dart, Function.minimalPeriod M.facePerm d = 3) := rfl

theorem isSemiMPG_def {G : SimpleGraph V} (M : PlanarMap G)
    (d_out : G.Dart) (n : ℕ) :
    IsSemiMPG M d_out n = (3 ≤ Nat.card V ∧ G.IsVertexConnected 2 ∧
      Function.minimalPeriod M.facePerm d_out = n ∧
      ∀ d : G.Dart, ¬ M.SameFace d d_out → Function.minimalPeriod M.facePerm d = 3) := rfl

theorem isExtremumNon4ColorableMPG_def {G : SimpleGraph V}
    (M : PlanarMap G) :
    IsExtremumNon4ColorableMPG M = (IsMPG M ∧ ¬ G.Colorable 4 ∧
      ∀ ⦃n : ℕ⦄ ⦃H : SimpleGraph (Fin n)⦄ (MH : PlanarMap H),
        IsMPG MH → n < Nat.card V → H.Colorable 4) := rfl

private lemma ofIso_facePerm_eq {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (M : PlanarMap G) :
    (M.ofIso e).facePerm = (PlanarMap.dartEquivOfIso e).permCongr M.facePerm := by
  apply Equiv.ext; intro x
  obtain ⟨y, rfl⟩ := (PlanarMap.dartEquivOfIso e).surjective x
  rw [Equiv.permCongr_apply, Equiv.symm_apply_apply]
  exact PlanarMap.ofIso_facePerm e M y

/-- Graph isomorphisms preserve `IsMPG`. -/
theorem IsMPG.ofIso {G : SimpleGraph V} {H : SimpleGraph W}
    {M : PlanarMap G} (hM : IsMPG M) (e : G ≃g H) : IsMPG (M.ofIso e) := by
  obtain ⟨hcardV, h2, hper⟩ := hM
  refine ⟨by simpa [Nat.card_congr e.toEquiv] using hcardV,
    (Iso.isVertexConnected_iff e).mpr h2, fun d ↦ ?_⟩
  rw [ofIso_facePerm_eq, minimalPeriod_permCongr]
  exact hper _

/-- Graph isomorphisms preserve `IsSemiMPG`. -/
theorem IsSemiMPG.ofIso {G : SimpleGraph V} {H : SimpleGraph W}
    {M : PlanarMap G} {d_out : G.Dart} {n : ℕ} (hM : IsSemiMPG M d_out n) (e : G ≃g H) :
    IsSemiMPG (M.ofIso e) (PlanarMap.dartEquivOfIso e d_out) n := by
  obtain ⟨hcardV, h2, hnout, hper⟩ := hM
  refine ⟨by simpa [Nat.card_congr e.toEquiv] using hcardV,
    (Iso.isVertexConnected_iff e).mpr h2, ?_, ?_⟩
  · rw [ofIso_facePerm_eq, minimalPeriod_permCongr, Equiv.symm_apply_apply]
    exact hnout
  · intro d hd
    obtain ⟨d', rfl⟩ := (PlanarMap.dartEquivOfIso e).surjective d
    have hd' : ¬ M.SameFace d' d_out := fun hsf ↦
      hd ((PlanarMap.ofIso_sameFace_iff e M d' d_out).mpr hsf)
    rw [ofIso_facePerm_eq, minimalPeriod_permCongr, Equiv.symm_apply_apply]
    exact hper d' hd'

/-- An MPG is also a `3`-semi-MPG for any choice of outer dart. -/
theorem IsMPG.isSemiMPG {G : SimpleGraph V} {M : PlanarMap G}
    (hM : IsMPG M) (d_out : G.Dart) : IsSemiMPG M d_out 3 :=
  ⟨hM.1, hM.2.1, hM.2.2 d_out, fun d _ ↦ hM.2.2 d⟩

theorem IsExtremumNon4ColorableMPG.isMPG {G : SimpleGraph V} {M : PlanarMap G}
    (hEP : IsExtremumNon4ColorableMPG M) : IsMPG M := hEP.1

theorem IsExtremumNon4ColorableMPG.not_colorable_four {G : SimpleGraph V}
    {M : PlanarMap G} (hEP : IsExtremumNon4ColorableMPG M) : ¬ G.Colorable 4 := hEP.2.1

theorem IsExtremumNon4ColorableMPG.colorable_four_of_lt [Finite W]
    {G : SimpleGraph V} {M : PlanarMap G} (hEP : IsExtremumNon4ColorableMPG M)
    {H : SimpleGraph W} (MH : PlanarMap H) (hMH : IsMPG MH) (hlt : Nat.card W < Nat.card V) :
    H.Colorable 4 := by
  let _ := Fintype.ofFinite W
  let eW : W ≃ Fin (Fintype.card W) := Fintype.equivFin W
  let H' : SimpleGraph (Fin (Fintype.card W)) := H.map eW.toEmbedding
  let isoW : H ≃g H' :=
    { toEquiv := eW
      map_rel_iff' := by
        intro a b
        refine ⟨fun ⟨_, x, y, hxy, hx, hy⟩ ↦ ?_,
          fun h ↦ ⟨eW.injective.ne h.ne, a, b, h, rfl, rfl⟩⟩
        rw [← eW.injective hx, ← eW.injective hy]; exact hxy }
  have hlt' : Fintype.card W < Nat.card V := by rwa [← Nat.card_eq_fintype_card]
  have hcol := hEP.2.2 (MH.ofIso isoW) (hMH.ofIso isoW) hlt'
  exact ⟨hcol.some.comap isoW.toHom⟩

/-- Graph isomorphisms preserve `IsExtremumNon4ColorableMPG`. -/
theorem IsExtremumNon4ColorableMPG.ofIso
    {G : SimpleGraph V} {H : SimpleGraph W} {M : PlanarMap G}
    (hEP : IsExtremumNon4ColorableMPG M) (e : G ≃g H) :
    IsExtremumNon4ColorableMPG (M.ofIso e) := by
  refine ⟨hEP.1.ofIso e, fun hcol ↦ hEP.2.1 ⟨hcol.some.comap e.toHom⟩, ?_⟩
  intro n H' MH' hMH' hlt
  rw [Nat.card_congr e.symm.toEquiv] at hlt
  exact hEP.2.2 MH' hMH' hlt

end MPGDefs

/-! ### 3. Euler Formulas, `3`-Connectivity, and Degree Bounds -/

section EulerAndConnectivity

variable {V : Type*}

private lemma nontrivial_of_two_le_natCard [Finite V] (h2 : 2 ≤ Nat.card V) : Nontrivial V := by
  let _ := Fintype.ofFinite V
  rw [Nat.card_eq_fintype_card] at h2
  exact Fintype.one_lt_card_iff_nontrivial.mp (by omega)

/-- Every connected graph on at least two vertices has no isolated vertices. -/
theorem no_isolated_of_connected [Nontrivial V] {G : SimpleGraph V}
    (hconn : G.Connected) (v : V) : ∃ w : V, G.Adj v w := by
  obtain ⟨u, huv⟩ := exists_ne v
  obtain ⟨p⟩ := hconn.preconnected v u
  cases p with
  | nil => exact (huv rfl).elim
  | cons hadj _ => exact ⟨_, hadj⟩

/-- Euler's formula `|V| - |E| + F = 2` for a finite connected planar map on `≥ 2` vertices. -/
theorem euler_formula [Finite V] [Nontrivial V] {G : SimpleGraph V}
    (M : PlanarMap G) (hconn : G.Connected) :
    (Nat.card V : ℤ) - (G.edgeSet.ncard : ℤ) + (TauCeti.orbitCount M.facePerm : ℤ) = 2 := by
  let _ := Fintype.ofFinite V
  have heu := (toPlanarRotation M).euler_formula (no_isolated_of_connected hconn)
  have hforb :
      TauCeti.orbitCount (toPlanarRotation M).facePerm = TauCeti.orbitCount M.facePerm := by
    rw [toPlanarRotation_facePerm, Equiv.orbitCount_permCongr]
  rw [hforb, ← Nat.card_eq_fintype_card] at heu
  exact heu

/-- Every face of a `PlanarRotation` on a finite `2`-connected graph has length at least `3`. -/
theorem three_le_minimalPeriod_facePerm_rotation [Finite V] {G : SimpleGraph V}
    (P : PlanarRotation G) (h2 : G.IsVertexConnected 2) (d : G.Dart) :
    3 ≤ Function.minimalPeriod P.facePerm d := by
  let _ := Fintype.ofFinite V
  classical
  set m := Function.minimalPeriod P.facePerm d
  have hpos : 0 < m := Function.minimalPeriod_pos_of_mem_periodicPts
    (P.facePerm.injective.mem_periodicPts d)
  have hfix : (P.facePerm ^ m) d = d := by
    simpa only [Perm.coe_pow] using Function.iterate_minimalPeriod (f := P.facePerm) (x := d)
  by_contra hlt
  push Not at hlt
  have hm : m = 1 ∨ m = 2 := by omega
  rcases hm with hm | hm
  · rw [hm, pow_one, PlanarRotation.facePerm_apply] at hfix
    have h1 : (P.rot d).snd = d.fst := by
      have := congrArg (fun x : G.Dart ↦ x.fst) hfix; simpa using this
    have hadj := (P.rot d).adj
    rw [P.fst_rot d, h1] at hadj
    exact G.loopless.irrefl d.fst hadj
  · rw [hm, pow_two, Perm.mul_apply, PlanarRotation.facePerm_apply,
      PlanarRotation.facePerm_apply] at hfix
    have hrot2 : P.rot (P.rot d).symm = d.symm := by
      have := congrArg Dart.symm hfix; simpa using this
    have hfst_eq : (P.rot d).snd = d.snd := by
      have h1 := congrArg (fun x : G.Dart ↦ x.fst) hrot2
      rw [P.fst_rot] at h1
      simpa using h1
    have hrotd : P.rot d = d := by
      apply Dart.ext; exact Prod.ext (P.fst_rot d) hfst_eq
    have hdeg := h2.two_le_degree_of_two d.fst
    have hcard : 2 ≤ Fintype.card {x : G.Dart // x.fst = d.fst} := by
      rw [Fintype.card_congr (G.dartFstEquivNeighborSet d.fst), card_neighborSet_eq_degree]
      exact hdeg
    obtain ⟨⟨e', he'⟩, hne⟩ :=
      Fintype.exists_ne_of_one_lt_card
        (by omega : 1 < Fintype.card {x : G.Dart // x.fst = d.fst}) ⟨d, rfl⟩
    exact hne (Subtype.ext ((P.sameCycle_of_fst_eq d e' he'.symm).eq_of_left hrotd).symm)

/-- In a finite `2`-connected graph with a `PlanarRotation`, `|E| + 6 ≤ 3|V|`. -/
theorem ncard_edgeSet_le_three_mul_sub_six_rotation [Finite V] {G : SimpleGraph V}
    (P : PlanarRotation G) (h2 : G.IsVertexConnected 2) :
    G.edgeSet.ncard + 6 ≤ 3 * Nat.card V := by
  let _ := Fintype.ofFinite V
  have hcard3 : 3 ≤ Nat.card V := h2.add_one_le_natCard (n := 2)
  have hnt : Nontrivial V := nontrivial_of_two_le_natCard (by omega)
  have hconn : G.Connected := h2.connected (by decide)
  have heu := P.euler_formula (no_isolated_of_connected hconn)
  have hfb := P.face_bound_of_min_len 3 (three_le_minimalPeriod_facePerm_rotation P h2)
  rw [Nat.card_eq_fintype_card]
  omega

/-- Every face of a finite `2`-connected planar map has length at least `3`. -/
theorem three_le_minimalPeriod_facePerm [Finite V] {G : SimpleGraph V}
    (h2 : G.IsVertexConnected 2) (M : PlanarMap G) (d : G.Dart) :
    3 ≤ Function.minimalPeriod M.facePerm d := by
  have h := three_le_minimalPeriod_facePerm_rotation (toPlanarRotation M) h2 d.symm
  rwa [minimalPeriod_toPlanarRotation_facePerm, Dart.symm_symm] at h

/-- Every face length of a `2`-connected planar map is at most `Nat.card V`. -/
theorem minimalPeriod_facePerm_le_card [Finite V] {G : SimpleGraph V}
    (h2 : G.IsVertexConnected 2) (M : PlanarMap G) (d : G.Dart) :
    Function.minimalPeriod M.facePerm d ≤ Nat.card V := by
  let _ := Fintype.ofFinite V
  set m := Function.minimalPeriod M.facePerm d
  have hinj : Function.Injective (fun i : Fin m ↦ ((M.facePerm ^ i.1) d).fst) := by
    intro i j hij
    by_contra hne
    have hsf : M.SameFace ((M.facePerm ^ i.1) d) ((M.facePerm ^ j.1) d) :=
      (SameCycle.symm ⟨i.1, by rw [zpow_natCast]⟩).trans ⟨j.1, by rw [zpow_natCast]⟩
    have hdeq := M.eq_of_sameFace_of_fst_eq h2 hsf hij
    exact hne (Fin.ext (Function.iterate_injOn_Iio_minimalPeriod i.2 j.2
      (by simpa only [Perm.coe_pow] using hdeq)))
  have hle := Fintype.card_le_of_injective _ hinj
  simpa [Nat.card_eq_fintype_card] using hle

private lemma card_dart_eq_twice_ncard [Finite V] (G : SimpleGraph V) :
    Nat.card G.Dart = 2 * G.edgeSet.ncard := by
  let _ := Fintype.ofFinite V
  classical
  rw [Nat.card_eq_fintype_card, G.dart_card_eq_twice_card_edges, ← G.coe_edgeFinset,
    Set.ncard_coe_finset]

private lemma semiMPG_face_edge_sum [Finite V] {G : SimpleGraph V} (M : PlanarMap G)
    (d_out : G.Dart) (n : ℕ) (hn : Function.minimalPeriod M.facePerm d_out = n)
    (hin : ∀ d : G.Dart, ¬ M.SameFace d d_out → Function.minimalPeriod M.facePerm d = 3) :
    1 ≤ TauCeti.orbitCount M.facePerm ∧
      n + 3 * (TauCeti.orbitCount M.facePerm - 1) = 2 * G.edgeSet.ncard := by
  let _ := Fintype.ofFinite V
  classical
  let _ : Finite G.Dart := M.finite_dart
  let _ : Fintype G.Dart := Fintype.ofFinite _
  let _ : Fintype (Quotient (SameCycle.setoid M.facePerm)) := Fintype.ofFinite _
  have hsum := Finset.card_eq_sum_card_fiberwise
    (f := Quotient.mk (SameCycle.setoid M.facePerm)) (s := (Finset.univ : Finset G.Dart))
    (t := (Finset.univ : Finset (Quotient (SameCycle.setoid M.facePerm))))
    fun _ _ ↦ Finset.mem_univ _
  have hfib : ∀ d : G.Dart,
      (Finset.univ.filter fun x : G.Dart ↦
        Quotient.mk (SameCycle.setoid M.facePerm) x = ⟦d⟧).card =
        Function.minimalPeriod M.facePerm d := by
    intro d
    set m := Function.minimalPeriod M.facePerm d
    have hinj : Function.Injective (fun i : Fin m ↦ (M.facePerm ^ i.1) d) := by
      intro i j hij
      exact Fin.ext (Function.iterate_injOn_Iio_minimalPeriod i.2 j.2
        (by simpa only [Perm.coe_pow] using hij))
    have himg : Finset.univ.image (fun i : Fin m ↦ (M.facePerm ^ i.1) d) =
        Finset.univ.filter fun x : G.Dart ↦
          Quotient.mk (SameCycle.setoid M.facePerm) x = ⟦d⟧ := by
      ext x
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter, Quotient.eq]
      constructor
      · rintro ⟨i, rfl⟩
        exact Perm.SameCycle.symm ⟨i.1, by rw [zpow_natCast]⟩
      · intro hsc
        obtain ⟨k, hk, hkx⟩ := (sameFace_iff_exists_lt_minimalPeriod M d x).mp hsc.symm
        exact ⟨⟨k, hk⟩, hkx⟩
    rw [← himg, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  let q₀ : Quotient (SameCycle.setoid M.facePerm) := ⟦d_out⟧
  have horb_pos : 1 ≤ TauCeti.orbitCount M.facePerm := by
    rw [TauCeti.orbitCount_def, Nat.card_eq_fintype_card]
    exact Fintype.card_pos_iff.mpr ⟨q₀⟩
  have hsplit := Finset.add_sum_erase Finset.univ (fun q : Quotient (SameCycle.setoid M.facePerm) ↦
    (Finset.univ.filter fun x : G.Dart ↦
      Quotient.mk (SameCycle.setoid M.facePerm) x = q).card) (Finset.mem_univ q₀)
  have hq₀_card : (Finset.univ.filter fun x : G.Dart ↦
      Quotient.mk (SameCycle.setoid M.facePerm) x = q₀).card = n := by
    rw [hfib d_out, hn]
  have hother : ∑ q ∈ Finset.univ.erase q₀,
      (Finset.univ.filter fun x : G.Dart ↦
        Quotient.mk (SameCycle.setoid M.facePerm) x = q).card =
      ∑ q ∈ Finset.univ.erase q₀, (3 : ℕ) := by
    refine Finset.sum_congr rfl fun q hq ↦ ?_
    obtain ⟨d, rfl⟩ := Quotient.exists_rep q
    have hne : ¬ M.SameFace d d_out := fun hsf ↦
      (Finset.mem_erase.mp hq).1 (Quotient.sound hsf)
    rw [hfib d, hin d hne]
  have hd_card : Nat.card G.Dart = 2 * G.edgeSet.ncard := card_dart_eq_twice_ncard G
  rw [hq₀_card, hother, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ q₀),
    Finset.card_univ, smul_eq_mul, mul_comm, ← hsum, Finset.card_univ,
    ← Nat.card_eq_fintype_card (α := G.Dart), hd_card,
    ← Nat.card_eq_fintype_card (α := Quotient (SameCycle.setoid M.facePerm)),
    ← TauCeti.orbitCount_def] at hsplit
  exact ⟨horb_pos, hsplit⟩

/-- Exact edge count of an $n$-semi-MPG (`|E| + n + 3 = 3|V|`). -/
theorem IsSemiMPG.ncard_edgeSet_add_eq [Finite V] {G : SimpleGraph V}
    {M : PlanarMap G} {d_out : G.Dart} {n : ℕ} (hM : IsSemiMPG M d_out n) :
    G.edgeSet.ncard + n + 3 = 3 * Nat.card V := by
  have hnt : Nontrivial V := nontrivial_of_two_le_natCard (by have := hM.1; omega)
  have heu := euler_formula M (hM.2.1.connected (by decide))
  obtain ⟨horb, hsum⟩ := semiMPG_face_edge_sum M d_out n hM.2.2.1 hM.2.2.2
  omega

/-- Exact face count of an $n$-semi-MPG (`F + n + 1 = 2|V|`). -/
theorem IsSemiMPG.orbitCount_facePerm_add_eq [Finite V] {G : SimpleGraph V}
    {M : PlanarMap G} {d_out : G.Dart} {n : ℕ} (hM : IsSemiMPG M d_out n) :
    TauCeti.orbitCount M.facePerm + n + 1 = 2 * Nat.card V := by
  have hnt : Nontrivial V := nontrivial_of_two_le_natCard (by have := hM.1; omega)
  have heu := euler_formula M (hM.2.1.connected (by decide))
  obtain ⟨horb, hsum⟩ := semiMPG_face_edge_sum M d_out n hM.2.2.1 hM.2.2.2
  omega

/-- In an $n$-semi-MPG, `n ≤ Nat.card V`. -/
theorem IsSemiMPG.le_card [Finite V] {G : SimpleGraph V} {M : PlanarMap G}
    {d_out : G.Dart} {n : ℕ} (hM : IsSemiMPG M d_out n) : n ≤ Nat.card V := by
  rw [← hM.2.2.1]
  exact minimalPeriod_facePerm_le_card hM.2.1 M d_out

/-- Exact edge count of an MPG (`|E| = 3|V| - 6`). -/
theorem IsMPG.ncard_edgeSet_eq [Finite V] {G : SimpleGraph V} {M : PlanarMap G}
    (hM : IsMPG M) : G.edgeSet.ncard = 3 * Nat.card V - 6 := by
  have hnt : Nontrivial V := nontrivial_of_two_le_natCard (by have := hM.1; omega)
  obtain ⟨v₀⟩ := (hM.2.1.connected (by decide)).nonempty
  obtain ⟨w₀, hw₀⟩ := no_isolated_of_connected (hM.2.1.connected (by decide)) v₀
  have hadd := (hM.isSemiMPG ⟨(v₀, w₀), hw₀⟩).ncard_edgeSet_add_eq
  omega

/-- Exact face count of an MPG (`F = 2|V| - 4`). -/
theorem IsMPG.orbitCount_facePerm_eq [Finite V] {G : SimpleGraph V} {M : PlanarMap G}
    (hM : IsMPG M) : TauCeti.orbitCount M.facePerm = 2 * Nat.card V - 4 := by
  have hnt : Nontrivial V := nontrivial_of_two_le_natCard (by have := hM.1; omega)
  obtain ⟨v₀⟩ := (hM.2.1.connected (by decide)).nonempty
  obtain ⟨w₀, hw₀⟩ := no_isolated_of_connected (hM.2.1.connected (by decide)) v₀
  have hadd := (hM.isSemiMPG ⟨(v₀, w₀), hw₀⟩).orbitCount_facePerm_add_eq
  omega

private lemma exists_adj_of_two_cut_component [Finite V] {G : SimpleGraph V}
    (h2 : G.IsVertexConnected 2) {a b : V} (hab : a ≠ b) (x₀ : ({a, b}ᶜ : Set V)) :
    let C : Set V :=
      {x : V | ∃ hx : x ∈ ({a, b}ᶜ : Set V),
        (G.induce ({a, b}ᶜ : Set V)).Reachable x₀ ⟨x, hx⟩}
    (∃ x ∈ C, G.Adj x a) ∧ (∃ y ∈ C, G.Adj y b) := by
  let _ := Fintype.ofFinite V
  intro C
  have hone : ∀ {p q : V} (hpq : p ≠ q),
      (∀ w : V, w ∈ ({a, b}ᶜ : Set V) ↔ w ≠ p ∧ w ≠ q) →
      ∃ x ∈ C, G.Adj x p := by
    intro p q hpq hmem
    have hconn := ((isVertexConnected_two_iff_card G).mp h2).2 q
    have hx₀_q : x₀.1 ∈ ({q}ᶜ : Set V) := ((hmem x₀.1).mp x₀.2).2
    have hp_q : p ∈ ({q}ᶜ : Set V) := hpq
    obtain ⟨wlk⟩ := hconn.preconnected ⟨x₀.1, hx₀_q⟩ ⟨p, hp_q⟩
    have hwalk : ∀ {r s : ({q}ᶜ : Set V)}, (G.induce ({q}ᶜ : Set V)).Walk r s →
        r.1 ∈ C → s.1 = p → ∃ x ∈ C, G.Adj x p := by
      intro r s wr hr hs
      induction wr with
      | nil => exact (((hmem _).mp hr.1).1 hs).elim
      | @cons r₁ r₂ _ h12 wr' ih =>
        by_cases hr₂p : r₂.1 = p
        · exact ⟨r₁.1, hr, hr₂p ▸ h12⟩
        · have hr₂_ab : r₂.1 ∈ ({a, b}ᶜ : Set V) := (hmem r₂.1).mpr ⟨hr₂p, r₂.2⟩
          obtain ⟨hr₁_ab, hr₁_r⟩ := hr
          have hstep : (G.induce ({a, b}ᶜ : Set V)).Adj ⟨r₁.1, hr₁_ab⟩ ⟨r₂.1, hr₂_ab⟩ := h12
          exact ih ⟨hr₂_ab, hr₁_r.trans hstep.reachable⟩ hs
    exact hwalk wlk ⟨x₀.2, .refl _⟩ rfl
  refine ⟨hone hab (fun w ↦ by simp [not_or]),
    hone hab.symm (fun w ↦ by simp [not_or, and_comm])⟩

private lemma isMinor_addEdge_of_two_cut {V : Type*} {G : SimpleGraph V}
    {V₁ C : Set V} {a b : V} (ha : a ∈ V₁) (hb : b ∈ V₁)
    (hC_conn : (G.induce C).Connected) (hC_disj : Disjoint C V₁)
    (hCa : ∃ x ∈ C, G.Adj x a) (hCb : ∃ y ∈ C, G.Adj y b) :
    IsMinor (addEdgeGraph (G.induce V₁) ⟨a, ha⟩ ⟨b, hb⟩) G := by
  classical
  let B : V₁ → Set V := fun w ↦ if w = ⟨a, ha⟩ then insert a C else {w.1}
  have hmem_self : ∀ w : V₁, w.1 ∈ B w := fun w ↦ by
    dsimp only [B]; split_ifs with h
    · rw [h]; exact Set.mem_insert a C
    · exact rfl
  refine ⟨B, fun w ↦ ⟨w.1, hmem_self w⟩, ?_, ?_, ?_⟩
  · intro w
    by_cases hw : w = ⟨a, ha⟩
    · have hBw : B w = insert a C := by simp [B, hw]
      rw [hBw]
      obtain ⟨x₀, hx₀C, hx₀a⟩ := hCa
      rw [connected_iff]
      refine ⟨fun u v ↦ ?_, ⟨⟨a, Set.mem_insert a C⟩⟩⟩
      have hto_a : ∀ z : (insert a C : Set V),
          (G.induce (insert a C)).Reachable z ⟨a, Set.mem_insert a C⟩ := by
        intro z
        rcases z.2 with hz | hzC
        · rw [show z = ⟨a, Set.mem_insert a C⟩ from Subtype.ext hz]
        · obtain ⟨p⟩ := hC_conn.preconnected ⟨z.1, hzC⟩ ⟨x₀, hx₀C⟩
          have hmap : ∀ {r s : C}, (G.induce C).Walk r s →
              (G.induce (insert a C)).Reachable
                ⟨r.1, Set.mem_insert_of_mem a r.2⟩ ⟨s.1, Set.mem_insert_of_mem a s.2⟩ := by
            intro r s q
            induction q with
            | nil => exact .refl _
            | @cons r₁ r₂ _ h12 _ ih =>
              have hstep : (G.induce (insert a C)).Adj
                  ⟨r₁.1, Set.mem_insert_of_mem a r₁.2⟩
                  ⟨r₂.1, Set.mem_insert_of_mem a r₂.2⟩ := h12
              exact hstep.reachable.trans ih
          have hstep₀ : (G.induce (insert a C)).Adj
              ⟨x₀, Set.mem_insert_of_mem a hx₀C⟩ ⟨a, Set.mem_insert a C⟩ := hx₀a
          exact (hmap p).trans hstep₀.reachable
      exact (hto_a u).trans (hto_a v).symm
    · have hBw : B w = {w.1} := by simp [B, hw]
      rw [hBw, connected_iff]
      refine ⟨fun u v ↦ ?_, ⟨⟨w.1, rfl⟩⟩⟩
      rw [show u = v from Subtype.ext (u.2.trans v.2.symm)]
  · intro u v huv
    rw [Set.disjoint_left]
    intro x hxu hxv
    dsimp only [B] at hxu hxv
    split_ifs at hxu hxv with hu hv
    · exact huv (hu.trans hv.symm)
    · rw [Set.mem_singleton_iff] at hxv
      rcases hxu with rfl | hxC
      · exact hv (Subtype.ext hxv.symm)
      · exact Set.disjoint_left.mp hC_disj hxC (hxv ▸ v.2)
    · rw [Set.mem_singleton_iff] at hxu
      rcases hxv with rfl | hxC
      · exact hu (Subtype.ext hxu.symm)
      · exact Set.disjoint_left.mp hC_disj hxC (hxu ▸ u.2)
    · rw [Set.mem_singleton_iff] at hxu hxv
      exact huv (Subtype.ext (hxu.symm.trans hxv))
  · intro u v hadj
    rw [addEdgeGraph_adj] at hadj
    rcases hadj with hG | ⟨_, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact ⟨u.1, hmem_self u, v.1, hmem_self v, hG⟩
    · obtain ⟨y₀, hy₀C, hy₀b⟩ := hCb
      refine ⟨y₀, ?_, b, hmem_self ⟨b, hb⟩, hy₀b⟩
      simp only [B, ↓reduceIte]; exact Set.mem_insert_of_mem a hy₀C
    · obtain ⟨y₀, hy₀C, hy₀b⟩ := hCb
      refine ⟨b, hmem_self ⟨b, hb⟩, y₀, ?_, hy₀b.symm⟩
      simp only [B, ↓reduceIte]; exact Set.mem_insert_of_mem a hy₀C

private lemma component_induce_connected {V : Type*} {G : SimpleGraph V} {a b : V}
    (base : ({a, b}ᶜ : Set V)) :
    (G.induce {w : V | ∃ hw : w ∈ ({a, b}ᶜ : Set V),
      (G.induce ({a, b}ᶜ : Set V)).Reachable base ⟨w, hw⟩}).Connected := by
  let C : Set V := {w : V | ∃ hw : w ∈ ({a, b}ᶜ : Set V),
    (G.induce ({a, b}ᶜ : Set V)).Reachable base ⟨w, hw⟩}
  rw [connected_iff]
  refine ⟨fun r s ↦ ?_, ⟨⟨base.1, base.2, .refl _⟩⟩⟩
  have hwalk : ∀ {t₁ t₂ : ({a, b}ᶜ : Set V)},
      (G.induce ({a, b}ᶜ : Set V)).Walk t₁ t₂ →
      ∀ (h1 : t₁.1 ∈ C) (h2 : t₂.1 ∈ C),
      (G.induce C).Reachable ⟨t₁.1, h1⟩ ⟨t₂.1, h2⟩ := by
    intro t₁ t₂ q h1 h2
    induction q with
    | nil => exact .refl _
    | @cons r₁ r₂ _ h12 _ ih =>
      obtain ⟨hr₁_ab, hr₁_r⟩ := h1
      have hr₂C : r₂.1 ∈ C := ⟨r₂.2, hr₁_r.trans (Adj.reachable h12)⟩
      have hstep : (G.induce C).Adj ⟨r₁.1, hr₁_ab, hr₁_r⟩ ⟨r₂.1, hr₂C⟩ := h12
      exact hstep.reachable.trans (ih hr₂C h2)
  obtain ⟨_, ⟨pr⟩⟩ := r.2
  obtain ⟨_, ⟨ps⟩⟩ := s.2
  exact (hwalk pr ⟨base.2, .refl _⟩ r.2).symm.trans (hwalk ps ⟨base.2, .refl _⟩ s.2)

private lemma ncard_edgeSet_le_three_mul_sub_six_of_cutSide [Finite V]
    {G : SimpleGraph V} (hW : G.IsWagnerPlanar) (h2 : G.IsVertexConnected 2)
    {a b : V} (hab : a ≠ b) {V₁ C : Set V} (ha₁ : a ∈ V₁) (hb₁ : b ∈ V₁)
    (hV₁_card : 3 ≤ Nat.card V₁) (hadj_sub : ∀ ⦃x y : V⦄, G.Adj x y →
      (x ∈ V₁ ∧ y ∈ V₁) ∨ (x ∈ ({a, b} ∪ V₁ᶜ : Set V) ∧ y ∈ ({a, b} ∪ V₁ᶜ : Set V)))
    (hC_conn : (G.induce C).Connected) (hC_disj : Disjoint C V₁)
    (hCa : ∃ x ∈ C, G.Adj x a) (hCb : ∃ y ∈ C, G.Adj y b) :
    (addEdgeGraph (G.induce V₁) ⟨a, ha₁⟩ ⟨b, hb₁⟩).edgeSet.ncard + 6 ≤ 3 * Nat.card V₁ := by
  let H₁ := addEdgeGraph (G.induce V₁) ⟨a, ha₁⟩ ⟨b, hb₁⟩
  have hmin : IsMinor H₁ G := isMinor_addEdge_of_two_cut ha₁ hb₁ hC_conn hC_disj hCa hCb
  have hWH₁ : H₁.IsWagnerPlanar := hW.of_isMinor hmin
  let Gplus := addEdgeGraph G a b
  have hGplus2 : Gplus.IsVertexConnected 2 := isVertexConnected_two_of_le (le_addEdgeGraph G a b) h2
  have hadj_plus : ∀ ⦃x y : V⦄, Gplus.Adj x y →
      (x ∈ V₁ ∧ y ∈ V₁) ∨ (x ∈ ({a, b} ∪ V₁ᶜ : Set V) ∧ y ∈ ({a, b} ∪ V₁ᶜ : Set V)) := by
    intro x y hxy
    rw [addEdgeGraph_adj] at hxy
    rcases hxy with hG | ⟨_, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact hadj_sub hG
    · exact Or.inl ⟨ha₁, hb₁⟩
    · exact Or.inl ⟨hb₁, ha₁⟩
  have hinter : V₁ ∩ ({a, b} ∪ V₁ᶜ : Set V) = {a, b} := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff,
      Set.mem_compl_iff]
    constructor
    · rintro ⟨hx1, (rfl | rfl) | hnot⟩
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact (hnot hx1).elim
    · rintro (rfl | rfl)
      · exact ⟨ha₁, Or.inl (Or.inl rfl)⟩
      · exact ⟨hb₁, Or.inl (Or.inr rfl)⟩
  have h2plus : (Gplus.induce V₁).IsVertexConnected 2 :=
    isVertexConnected_two_of_two_cut
      hGplus2 hinter (addEdgeGraph_adj_of_ne G hab) hadj_plus hV₁_card
  let eIso : H₁ ≃g Gplus.induce V₁ :=
    { toFun := id
      invFun := id
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_rel_iff' := by
        intro x y
        simp only [H₁, Gplus, Equiv.coe_fn_mk, id_eq, induce_adj, addEdgeGraph_adj]
        refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
        · rcases h with hxy | ⟨hne, ⟨h1, h2'⟩ | ⟨h1, h2'⟩⟩
          · exact Or.inl hxy
          · exact Or.inr ⟨fun heq ↦ hne (congrArg Subtype.val heq),
              Or.inl ⟨Subtype.ext h1, Subtype.ext h2'⟩⟩
          · exact Or.inr ⟨fun heq ↦ hne (congrArg Subtype.val heq),
              Or.inr ⟨Subtype.ext h1, Subtype.ext h2'⟩⟩
        · rcases h with hxy | ⟨hne, ⟨h1, h2'⟩ | ⟨h1, h2'⟩⟩
          · exact Or.inl hxy
          · exact Or.inr ⟨fun heq ↦ hne (Subtype.ext heq),
              Or.inl ⟨congrArg Subtype.val h1, congrArg Subtype.val h2'⟩⟩
          · exact Or.inr ⟨fun heq ↦ hne (Subtype.ext heq),
              Or.inr ⟨congrArg Subtype.val h1, congrArg Subtype.val h2'⟩⟩ }
  have hH₁2 : H₁.IsVertexConnected 2 := (Iso.isVertexConnected_iff eIso).mp h2plus
  obtain ⟨P⟩ := hWH₁.hasPlanarRotation_of_isVertexConnected_two hH₁2
  exact ncard_edgeSet_le_three_mul_sub_six_rotation P hH₁2

private lemma card_addEdge_cut_sum [Finite V] {G : SimpleGraph V} {a b : V} (hab : a ≠ b)
    {V₁ V₂ : Set V} (ha₁ : a ∈ V₁) (hb₁ : b ∈ V₁) (ha₂ : a ∈ V₂) (hb₂ : b ∈ V₂)
    (hinterV : V₁ ∩ V₂ = {a, b})
    (hadj_sub : ∀ ⦃x y : V⦄, G.Adj x y → (x ∈ V₁ ∧ y ∈ V₁) ∨ (x ∈ V₂ ∧ y ∈ V₂)) :
    (addEdgeGraph (G.induce V₁) ⟨a, ha₁⟩ ⟨b, hb₁⟩).edgeSet.ncard +
        (addEdgeGraph (G.induce V₂) ⟨a, ha₂⟩ ⟨b, hb₂⟩).edgeSet.ncard =
      (addEdgeGraph G a b).edgeSet.ncard + 1 := by
  let _ := Fintype.ofFinite V
  classical
  let Gplus := addEdgeGraph G a b
  let H₁ := addEdgeGraph (G.induce V₁) ⟨a, ha₁⟩ ⟨b, hb₁⟩
  let H₂ := addEdgeGraph (G.induce V₂) ⟨a, ha₂⟩ ⟨b, hb₂⟩
  have hin₁ : ∀ {x y : V₁}, H₁.Adj x y → Gplus.Adj x.1 y.1 := fun {x y} hxy ↦ by
    rw [addEdgeGraph_adj] at hxy ⊢
    rcases hxy with hG | ⟨hne, ⟨h1, h2'⟩ | ⟨h1, h2'⟩⟩
    · exact Or.inl hG
    · exact Or.inr ⟨fun h ↦ hne (Subtype.ext h),
        Or.inl ⟨congrArg Subtype.val h1, congrArg Subtype.val h2'⟩⟩
    · exact Or.inr ⟨fun h ↦ hne (Subtype.ext h),
        Or.inr ⟨congrArg Subtype.val h1, congrArg Subtype.val h2'⟩⟩
  have hin₂ : ∀ {x y : V₂}, H₂.Adj x y → Gplus.Adj x.1 y.1 := fun {x y} hxy ↦ by
    rw [addEdgeGraph_adj] at hxy ⊢
    rcases hxy with hG | ⟨hne, ⟨h1, h2'⟩ | ⟨h1, h2'⟩⟩
    · exact Or.inl hG
    · exact Or.inr ⟨fun h ↦ hne (Subtype.ext h),
        Or.inl ⟨congrArg Subtype.val h1, congrArg Subtype.val h2'⟩⟩
    · exact Or.inr ⟨fun h ↦ hne (Subtype.ext h),
        Or.inr ⟨congrArg Subtype.val h1, congrArg Subtype.val h2'⟩⟩
  let f₁ : H₁.edgeFinset → Gplus.edgeFinset := fun e ↦
    ⟨e.1.map Subtype.val, by
      rcases e with ⟨s, hs⟩
      rw [H₁.mem_edgeFinset] at hs
      induction s using Sym2.ind with | _ x y =>
      exact Gplus.mem_edgeFinset.mpr (hin₁ hs)⟩
  let f₂ : H₂.edgeFinset → Gplus.edgeFinset := fun e ↦
    ⟨e.1.map Subtype.val, by
      rcases e with ⟨s, hs⟩
      rw [H₂.mem_edgeFinset] at hs
      induction s using Sym2.ind with | _ x y =>
      exact Gplus.mem_edgeFinset.mpr (hin₂ hs)⟩
  have hf₁_inj : Function.Injective f₁ := fun _ _ h ↦
    Subtype.ext (Sym2.map.injective Subtype.val_injective (congrArg Subtype.val h))
  have hf₂_inj : Function.Injective f₂ := fun _ _ h ↦
    Subtype.ext (Sym2.map.injective Subtype.val_injective (congrArg Subtype.val h))
  let E₁ : Finset Gplus.edgeFinset := Finset.univ.image f₁
  let E₂ : Finset Gplus.edgeFinset := Finset.univ.image f₂
  have hunionE : E₁ ∪ E₂ = Finset.univ := by
    ext e
    refine ⟨fun _ ↦ Finset.mem_univ _, fun _ ↦ ?_⟩
    rcases e with ⟨e_raw, he_raw⟩
    induction e_raw using Sym2.ind with | _ x y =>
    have hxy : Gplus.Adj x y := Gplus.mem_edgeSet.mp (Gplus.mem_edgeFinset.mp he_raw)
    rw [addEdgeGraph_adj] at hxy
    rcases hxy with hG | ⟨_, ⟨hxa, hyb⟩ | ⟨hxb, hya⟩⟩
    · rcases hadj_sub hG with ⟨hx1, hy1⟩ | ⟨hx2, hy2⟩
      · have he₁ : H₁.Adj ⟨x, hx1⟩ ⟨y, hy1⟩ := (addEdgeGraph_adj _ _ _ _ _).mpr (Or.inl hG)
        exact Finset.mem_union_left _ (Finset.mem_image.mpr
          ⟨⟨s(⟨x, hx1⟩, ⟨y, hy1⟩), H₁.mem_edgeFinset.mpr he₁⟩, Finset.mem_univ _, Subtype.ext rfl⟩)
      · have he₂ : H₂.Adj ⟨x, hx2⟩ ⟨y, hy2⟩ := (addEdgeGraph_adj _ _ _ _ _).mpr (Or.inl hG)
        exact Finset.mem_union_right _ (Finset.mem_image.mpr
          ⟨⟨s(⟨x, hx2⟩, ⟨y, hy2⟩), H₂.mem_edgeFinset.mpr he₂⟩, Finset.mem_univ _, Subtype.ext rfl⟩)
    · have he₁ : H₁.Adj ⟨a, ha₁⟩ ⟨b, hb₁⟩ :=
        addEdgeGraph_adj_of_ne _ (fun h ↦ hab (congrArg Subtype.val h))
      exact Finset.mem_union_left _ (Finset.mem_image.mpr
        ⟨⟨s(⟨a, ha₁⟩, ⟨b, hb₁⟩), H₁.mem_edgeFinset.mpr he₁⟩, Finset.mem_univ _,
          Subtype.ext (by change s(a, b) = s(x, y); rw [hxa, hyb])⟩)
    · have he₁ : H₁.Adj ⟨b, hb₁⟩ ⟨a, ha₁⟩ :=
        (addEdgeGraph_adj_of_ne _ (fun h ↦ hab (congrArg Subtype.val h))).symm
      exact Finset.mem_union_left _ (Finset.mem_image.mpr
        ⟨⟨s(⟨b, hb₁⟩, ⟨a, ha₁⟩), H₁.mem_edgeFinset.mpr he₁⟩, Finset.mem_univ _,
          Subtype.ext (by change s(b, a) = s(x, y); rw [hxb, hya])⟩)
  let e_ab : Gplus.edgeFinset :=
    ⟨s(a, b), Gplus.mem_edgeFinset.mpr (addEdgeGraph_adj_of_ne G hab)⟩
  have hinterE : E₁ ∩ E₂ = {e_ab} := by
    ext e
    simp only [E₁, E₂, Finset.mem_inter, Finset.mem_image, Finset.mem_univ, true_and,
      Finset.mem_singleton]
    constructor
    · rintro ⟨⟨⟨e₁, he₁⟩, rfl⟩, ⟨⟨e₂, he₂⟩, heq⟩⟩
      induction e₁ using Sym2.ind with | _ x₁ y₁ =>
      induction e₂ using Sym2.ind with | _ x₂ y₂ =>
      have hpair : s(x₁.1, y₁.1) = s(x₂.1, y₂.1) := congrArg Subtype.val heq.symm
      have hx₁_mem : x₁.1 ∈ ({a, b} : Set V) := hinterV ▸ ⟨x₁.2, by
        rcases Sym2.eq_iff.mp hpair with ⟨hx, _⟩ | ⟨hx, _⟩
        · rw [hx]; exact x₂.2
        · rw [hx]; exact y₂.2⟩
      have hy₁_mem : y₁.1 ∈ ({a, b} : Set V) := hinterV ▸ ⟨y₁.2, by
        rcases Sym2.eq_iff.mp hpair with ⟨_, hy⟩ | ⟨_, hy⟩
        · rw [hy]; exact y₂.2
        · rw [hy]; exact x₂.2⟩
      have hne : x₁.1 ≠ y₁.1 := fun h ↦
        (H₁.mem_edgeSet.mp (H₁.mem_edgeFinset.mp he₁)).ne (Subtype.ext h)
      rcases hx₁_mem with hxa | hxb <;> rcases hy₁_mem with hya | hyb
      · exact (hne (hxa.trans hya.symm)).elim
      · exact Subtype.ext (by
          change s(x₁.1, y₁.1) = s(a, b); rw [hxa, Set.mem_singleton_iff.mp hyb])
      · exact Subtype.ext (by
          change s(x₁.1, y₁.1) = s(a, b); rw [Set.mem_singleton_iff.mp hxb, hya, Sym2.eq_swap])
      · exact (hne (hxb.trans hyb.symm)).elim
    · rintro rfl
      refine ⟨⟨⟨s(⟨a, ha₁⟩, ⟨b, hb₁⟩), H₁.mem_edgeFinset.mpr
          (addEdgeGraph_adj_of_ne _ (fun h ↦ hab (congrArg Subtype.val h)))⟩, rfl⟩,
        ⟨⟨s(⟨a, ha₂⟩, ⟨b, hb₂⟩), H₂.mem_edgeFinset.mpr
          (addEdgeGraph_adj_of_ne _ (fun h ↦ hab (congrArg Subtype.val h)))⟩, rfl⟩⟩
  have hcard := Finset.card_union_add_card_inter E₁ E₂
  rw [hunionE, hinterE, Finset.card_univ, Finset.card_singleton,
    Finset.card_image_of_injective _ hf₁_inj, Finset.card_image_of_injective _ hf₂_inj,
    Finset.card_univ, Finset.card_univ, Fintype.card_coe, Fintype.card_coe, Fintype.card_coe,
    ← Set.ncard_coe_finset, ← Set.ncard_coe_finset, ← Set.ncard_coe_finset,
    Gplus.coe_edgeFinset, H₁.coe_edgeFinset, H₂.coe_edgeFinset] at hcard
  exact hcard.symm

/-- Every combinatorial MPG on at least `4` vertices is `3`-vertex-connected. -/
theorem isVertexConnected_three_of_isMPG [Finite V] {G : SimpleGraph V}
    {M : PlanarMap G} (hM : IsMPG M) (h4 : 4 ≤ Nat.card V) : G.IsVertexConnected 3 := by
  let _ := Fintype.ofFinite V
  classical
  have h2 : G.IsVertexConnected 2 := hM.2.1
  have hnt : Nontrivial V := nontrivial_of_two_le_natCard (by omega)
  have hconn : G.Connected := h2.connected (by decide)
  obtain ⟨v₀⟩ := hconn.nonempty
  obtain ⟨w₀_nbr, hw₀_adj⟩ := no_isolated_of_connected hconn v₀
  have hW : G.IsWagnerPlanar := isWagnerPlanar M hconn ⟨⟨(v₀, w₀_nbr), hw₀_adj⟩⟩
  by_contra hnot3
  rw [isVertexConnected_three_iff_pair] at hnot3
  push Not at hnot3
  obtain ⟨a, b, hdisc⟩ := hnot3 (by rwa [← Nat.card_eq_fintype_card])
  have hab : a ≠ b := by
    rintro rfl
    have hc2 := ((isVertexConnected_two_iff_card G).mp h2).2 a
    have hset : ({a, a}ᶜ : Set V) = ({a}ᶜ : Set V) := by simp
    rw [hset] at hdisc
    exact hdisc hc2
  have hcard_ab : 0 < (Finset.univ \ ({a, b} : Finset V)).card := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Finset.card_pair hab]
    have h4' : 4 ≤ Fintype.card V := by rwa [← Nat.card_eq_fintype_card]
    omega
  obtain ⟨w, hw⟩ := Finset.card_pos.mp hcard_ab
  rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton] at hw
  let w₀ : ({a, b}ᶜ : Set V) := ⟨w, hw.2⟩
  let K : Set V := {x : V | ∃ hx : x ∈ ({a, b}ᶜ : Set V),
    (G.induce ({a, b}ᶜ : Set V)).Reachable w₀ ⟨x, hx⟩}
  have hy₀_ex : ∃ y₀ : ({a, b}ᶜ : Set V), y₀.1 ∉ K := by
    by_contra hall
    push Not at hall
    refine hdisc ((connected_iff _).mpr ⟨fun r s ↦ ?_, ⟨w₀⟩⟩)
    obtain ⟨_, hr⟩ := hall r
    obtain ⟨_, hs⟩ := hall s
    exact hr.symm.trans hs
  obtain ⟨y₀, hy₀_notK⟩ := hy₀_ex
  let K' : Set V := {x : V | ∃ hx : x ∈ ({a, b}ᶜ : Set V),
    (G.induce ({a, b}ᶜ : Set V)).Reachable y₀ ⟨x, hx⟩}
  let V₁ : Set V := K ∪ {a, b}
  let V₂ : Set V := {a, b} ∪ V₁ᶜ
  have hK_disj_ab : ∀ x ∈ K, x ≠ a ∧ x ≠ b := fun x ⟨hx, _⟩ ↦ by
    simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hx
    exact hx
  have hV₂_eq : V₂ = ({a, b}ᶜ \ K) ∪ {a, b} := by
    ext x
    simp only [V₂, V₁, Set.mem_union, Set.mem_compl_iff, Set.mem_insert_iff,
      Set.mem_singleton_iff, Set.mem_sdiff, not_or]
    tauto
  have hK'_sub_V₂ : K' ⊆ ({a, b}ᶜ \ K) := by
    intro x ⟨hx_ab, hx_r⟩
    refine ⟨hx_ab, fun ⟨_, hx_r0⟩ ↦ hy₀_notK ⟨y₀.2, hx_r0.trans hx_r.symm⟩⟩
  have hK'_disj_V₁ : Disjoint K' V₁ := by
    rw [Set.disjoint_left]
    intro x hxK' hxV₁
    have h1 := hK'_sub_V₂ hxK'
    rcases hxV₁ with hxK | hxab
    · exact h1.2 hxK
    · exact h1.1 hxab
  have hK_disj_V₂ : Disjoint K V₂ := by
    rw [Set.disjoint_left]
    intro x hxK hxV₂
    rw [hV₂_eq] at hxV₂
    rcases hxV₂ with ⟨_, hnotK⟩ | hxab
    · exact hnotK hxK
    · rcases hxab with rfl | rfl
      · exact (hK_disj_ab _ hxK).1 rfl
      · exact (hK_disj_ab _ hxK).2 rfl
  have ha₁ : a ∈ V₁ := Or.inr (Or.inl rfl)
  have hb₁ : b ∈ V₁ := Or.inr (Or.inr rfl)
  have ha₂ : a ∈ V₂ := Or.inl (Or.inl rfl)
  have hb₂ : b ∈ V₂ := Or.inl (Or.inr rfl)
  have hadj_sub₁ : ∀ ⦃x y : V⦄, G.Adj x y →
      (x ∈ V₁ ∧ y ∈ V₁) ∨ (x ∈ V₂ ∧ y ∈ V₂) := by
    intro x y hxy
    by_cases hxK : x ∈ K
    · refine Or.inl ⟨Or.inl hxK, ?_⟩
      by_cases hy_ab : y = a ∨ y = b
      · exact Or.inr hy_ab
      · have hy_mem : y ∈ ({a, b}ᶜ : Set V) := by
          simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
          exact not_or.mp hy_ab
        obtain ⟨hx_mem, hx_r⟩ := hxK
        exact Or.inl ⟨hy_mem, hx_r.trans (Adj.reachable (show
          (G.induce ({a, b}ᶜ : Set V)).Adj ⟨x, hx_mem⟩ ⟨y, hy_mem⟩ from hxy))⟩
    · by_cases hyK : y ∈ K
      · refine Or.inl ⟨?_, Or.inl hyK⟩
        by_cases hx_ab : x = a ∨ x = b
        · exact Or.inr hx_ab
        · have hx_mem : x ∈ ({a, b}ᶜ : Set V) := by
            simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
            exact not_or.mp hx_ab
          obtain ⟨hy_mem, hy_r⟩ := hyK
          exact Or.inl ⟨hx_mem, hy_r.trans (Adj.reachable (show
            (G.induce ({a, b}ᶜ : Set V)).Adj ⟨y, hy_mem⟩ ⟨x, hx_mem⟩ from hxy.symm))⟩
      · refine Or.inr ⟨?_, ?_⟩ <;> rw [hV₂_eq]
        · by_cases hx_ab : x = a ∨ x = b
          · exact Or.inr hx_ab
          · exact Or.inl ⟨by simp [not_or.mp hx_ab], hxK⟩
        · by_cases hy_ab : y = a ∨ y = b
          · exact Or.inr hy_ab
          · exact Or.inl ⟨by simp [not_or.mp hy_ab], hyK⟩
  have hadj_sub₂ : ∀ ⦃x y : V⦄, G.Adj x y →
      (x ∈ V₂ ∧ y ∈ V₂) ∨ (x ∈ ({a, b} ∪ V₂ᶜ : Set V) ∧ y ∈ ({a, b} ∪ V₂ᶜ : Set V)) := by
    intro x y hxy
    rcases hadj_sub₁ hxy with ⟨hx1, hy1⟩ | ⟨hx2, hy2⟩
    · refine Or.inr ⟨?_, ?_⟩
      · by_cases h : x = a ∨ x = b
        · exact Or.inl h
        · exact Or.inr fun hx2 ↦ by
            rw [hV₂_eq] at hx2
            rcases hx2 with ⟨_, hnotK⟩ | hxab
            · rcases hx1 with hxK | hxab
              · exact hnotK hxK
              · exact h hxab
            · exact h hxab
      · by_cases h : y = a ∨ y = b
        · exact Or.inl h
        · exact Or.inr fun hy2 ↦ by
            rw [hV₂_eq] at hy2
            rcases hy2 with ⟨_, hnotK⟩ | hyab
            · rcases hy1 with hyK | hyab
              · exact hnotK hyK
              · exact h hyab
            · exact h hyab
    · exact Or.inl ⟨hx2, hy2⟩
  have hV₁_card : 3 ≤ Nat.card V₁ := by
    let S₁ : Finset V := {a, b, w₀.1}
    have hsub : (S₁ : Set V) ⊆ V₁ := by
      intro x hx
      simp only [S₁, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact ha₁
      · exact hb₁
      · exact Or.inl ⟨w₀.2, .refl _⟩
    have hw₀_ne : w₀.1 ≠ a ∧ w₀.1 ≠ b := by
      have h := w₀.2
      simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at h
      exact h
    have hS₁ : S₁.card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simpa using hw₀_ne.2.symm
      · simp [hab, hw₀_ne.1.symm]
    have hle := Set.ncard_le_ncard hsub
    rw [Set.ncard_coe_finset, hS₁, ← Nat.card_coe_set_eq V₁] at hle
    exact hle
  have hV₂_card : 3 ≤ Nat.card V₂ := by
    let S₂ : Finset V := {a, b, y₀.1}
    have hsub : (S₂ : Set V) ⊆ V₂ := by
      intro x hx
      simp only [S₂, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact ha₂
      · exact hb₂
      · rw [hV₂_eq]; exact Or.inl ⟨y₀.2, hy₀_notK⟩
    have hy₀_ne : y₀.1 ≠ a ∧ y₀.1 ≠ b := by
      have h := y₀.2
      simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at h
      exact h
    have hS₂ : S₂.card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simpa using hy₀_ne.2.symm
      · simp [hab, hy₀_ne.1.symm]
    have hle := Set.ncard_le_ncard hsub
    rw [Set.ncard_coe_finset, hS₂, ← Nat.card_coe_set_eq V₂] at hle
    exact hle
  obtain ⟨hK'_a, hK'_b⟩ := exists_adj_of_two_cut_component h2 hab y₀
  obtain ⟨hK_a, hK_b⟩ := exists_adj_of_two_cut_component h2 hab w₀
  have hb₁_bound := ncard_edgeSet_le_three_mul_sub_six_of_cutSide hW h2 hab ha₁ hb₁ hV₁_card
    hadj_sub₁ (component_induce_connected y₀) hK'_disj_V₁ hK'_a hK'_b
  have hb₂_bound := ncard_edgeSet_le_three_mul_sub_six_of_cutSide hW h2 hab ha₂ hb₂ hV₂_card
    hadj_sub₂ (component_induce_connected w₀) hK_disj_V₂ hK_a hK_b
  have hV_union : V₁ ∪ V₂ = Set.univ := by
    ext x; simp only [Set.mem_union, Set.mem_univ, iff_true]
    rw [hV₂_eq]; by_cases hxK : x ∈ K
    · exact Or.inl (Or.inl hxK)
    · by_cases hxab : x = a ∨ x = b
      · exact Or.inl (Or.inr hxab)
      · exact Or.inr (Or.inl ⟨by simp [not_or.mp hxab], hxK⟩)
  have hV_inter : V₁ ∩ V₂ = {a, b} := by
    ext x; rw [hV₂_eq]
    simp only [V₁, Set.mem_inter_iff, Set.mem_union, Set.mem_sdiff, Set.mem_compl_iff,
      Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    constructor
    · rintro ⟨hxK | hxab, ⟨_, hnotK⟩ | hxab'⟩
      · exact (hnotK hxK).elim
      · exact hxab'
      · exact hxab
      · exact hxab'
    · rintro (rfl | rfl)
      · exact ⟨Or.inr (Or.inl rfl), Or.inr (Or.inl rfl)⟩
      · exact ⟨Or.inr (Or.inr rfl), Or.inr (Or.inr rfl)⟩
  have hV_sum : Nat.card V₁ + Nat.card V₂ = Nat.card V + 2 := by
    let F₁ : Finset V := Finset.univ.filter (· ∈ V₁)
    let F₂ : Finset V := Finset.univ.filter (· ∈ V₂)
    have hunion : F₁ ∪ F₂ = Finset.univ := by
      ext x
      have hx := Set.ext_iff.mp hV_union x
      simpa [F₁, F₂] using hx
    have hinter : F₁ ∩ F₂ = {a, b} := by
      ext x
      have hx := Set.ext_iff.mp hV_inter x
      simpa [F₁, F₂] using hx
    have hcard_sum := Finset.card_union_add_card_inter F₁ F₂
    rw [hunion, hinter, Finset.card_univ, Finset.card_pair hab] at hcard_sum
    have h1 : F₁.card = Fintype.card V₁ := Fintype.card_subtype _ |>.symm
    have h2' : F₂.card = Fintype.card V₂ := Fintype.card_subtype _ |>.symm
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
      ← h1, ← h2']
    exact hcard_sum.symm
  have hGplus_le : G.edgeSet.ncard ≤ (addEdgeGraph G a b).edgeSet.ncard := by
    rw [← G.coe_edgeFinset, ← (addEdgeGraph G a b).coe_edgeFinset, Set.ncard_coe_finset,
      Set.ncard_coe_finset]
    exact Finset.card_le_card fun e he ↦ (addEdgeGraph G a b).mem_edgeFinset.mpr
      (edgeSet_mono (le_addEdgeGraph G a b) (G.mem_edgeFinset.mp he))
  have hE_sum := card_addEdge_cut_sum hab ha₁ hb₁ ha₂ hb₂ hV_inter hadj_sub₁
  have hM_edges := hM.ncard_edgeSet_eq
  omega

/-- Every vertex in a finite `3`-connected graph has degree at least `3`. -/
theorem three_le_degree_of_isVertexConnected_three [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (h3 : G.IsVertexConnected 3) (v : V) : 3 ≤ G.degree v := by
  have h4 : 4 ≤ Fintype.card V := by
    simpa [Nat.card_eq_fintype_card] using h3.add_one_le_natCard (n := 3)
  have hnt : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  exact_mod_cast (h3.isEdgeConnected.le_degree (u := v))

/-- Every vertex in an MPG on at least `4` vertices has degree at least `3`. -/
theorem three_le_degree_of_isMPG [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {M : PlanarMap G} (hM : IsMPG M) (h4 : 4 ≤ Fintype.card V) (v : V) : 3 ≤ G.degree v :=
  three_le_degree_of_isVertexConnected_three
    (isVertexConnected_three_of_isMPG hM (by rwa [Nat.card_eq_fintype_card])) v

/-- Every extremum non-`4`-colorable MPG has at least `5` vertices. -/
theorem five_le_card_of_isExtremumNon4ColorableMPG [Finite V] {G : SimpleGraph V}
    {M : PlanarMap G} (hEP : IsExtremumNon4ColorableMPG M) : 5 ≤ Nat.card V := by
  let _ := Fintype.ofFinite V
  by_contra hlt
  push Not at hlt
  apply hEP.not_colorable_four
  have hle : Fintype.card V ≤ 4 := by rw [← Nat.card_eq_fintype_card]; omega
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  exact ⟨Coloring.mk (α := Fin 4) (fun v ↦ ⟨(e v).1, lt_of_lt_of_le (e v).2 hle⟩)
    fun {u v} huv heq ↦ huv.ne (e.injective (Fin.ext (Fin.mk.inj heq)))⟩

end EulerAndConnectivity

end Papers.arxiv_2309_09999
