module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simon D. Fink, Ignaz Rutter, "Constrained
   Planarity in Practice -- Engineering the Synchronized Planarity Algorithm", arXiv:2310.20632,
   https://arxiv.org/abs/2310.20632. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_20632.SynchronizedPlanarity
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.CutVertex
import Mathlib.Dynamics.PeriodicPts.Defs
import Mathlib.Dynamics.PeriodicPts.Lemmas
import Mathlib.Tactic.IntervalCases

/-!
# Face-Simplicity and Planar Join of Synchronized Components

Formalizes the structural graph-embedding theorems underlying the `Join` operation in Section 2
(`main.tex:290-294`) and Section 5.2 (`main.tex:700-703`) of Fink and Rutter, *"Constrained
Planarity in Practice -- Engineering the Synchronized Planarity Algorithm"* (`arXiv:2310.20632`):

1. **Face-simplicity implies block-vertex** (`main.tex:210`, `main.tex:700`): in any connected
   finite combinatorial planar map `M`, if all darts leaving a vertex `v` belong to pairwise
   distinct faces (`FaceSimpleAt M v`), then `G \ {v}` is connected and hence `v` is not a
   cut-vertex (`¬ G.IsCutVertex v`).
2. **Planar Join** (`main.tex:290-294`, `main.tex:700-703`): given two finite combinatorial planar
   maps `M₁ : PlanarMap G₁` and `M₂ : PlanarMap G₂` whose vertices `v₁, v₂` are pipe-synchronized
   (`φ.permCongr (M₁.vertexRotation v₁) = (M₂.vertexRotation v₂)⁻¹`) with `FaceSimpleAt M₁ v₁`,
   deleting `v₁, v₂` and gluing incident edges along `φ` (`joinGraph G₁ G₂ v₁ v₂ φ`) preserves
   Euler characteristic `V - E + F = 2` and yields an explicit `PlanarMap`.
3. **Joint non-vacuity witness**: joining two copies of `K₄` (`M` and `M.mirror`) at vertex `0`
   satisfies every hypothesis of `joinPlanarMap` and yields a planar map on the 6-vertex, 9-edge
   triangular prism `K₄ # K₄`.

## Main definitions

- `Papers.arxiv_2310_20632.FaceSimpleAt`: all darts leaving `v` lie in pairwise distinct faces.
- `Papers.arxiv_2310_20632.joinGraph`: simple graph obtained by deleting `v₁, v₂` and identifying
  incident edges along `φ`.
- `Papers.arxiv_2310_20632.joinDartEquiv`: canonical dart equivalence for `joinGraph`.
- `Papers.arxiv_2310_20632.joinPlanarMap`: explicit combinatorial planar map on `joinGraph`.

## Main results

- `Papers.arxiv_2310_20632.FaceSimpleAt.connected_compl`,
  `Papers.arxiv_2310_20632.FaceSimpleAt.not_isCutVertex`: face-simple vertices are
  block-vertices.
- `Papers.arxiv_2310_20632.exists_joinPlanarMap_k4_k4`: non-degenerate `K₄ # K₄` planar join
  witness.
-/

public section

namespace Papers.arxiv_2310_20632

open Equiv SimpleGraph

/-! ### 1. Face-Simplicity Implies Block-Vertex (`main.tex:210`, `main.tex:700`) -/

section FaceSimple

variable {V : Type*}

/-- A vertex `v` is **face-simple** in a combinatorial planar map `M` when all darts leaving `v`
belong to pairwise distinct faces of `M`. -/
def FaceSimpleAt {G : SimpleGraph V} (M : PlanarMap G) (v : V) : Prop :=
  ∀ d₁ d₂ : G.Dart, d₁.fst = v → d₂.fst = v → M.SameFace d₁ d₂ → d₁ = d₂

private lemma facePerm_inv_apply {G : SimpleGraph V} (M : PlanarMap G) (d : G.Dart) :
    M.facePerm⁻¹ d = (M.rot⁻¹ d).symm := by
  apply M.facePerm.injective
  have h1 : M.facePerm (M.facePerm⁻¹ d) = d := M.facePerm.apply_symm_apply d
  rw [h1, PlanarMap.facePerm_apply, Dart.symm_symm]
  exact (M.rot.apply_symm_apply d).symm

private lemma perm_mem_periodicPts {X : Type*} [Finite X] (σ : Perm X) (x : X) :
    x ∈ Function.periodicPts σ := by
  classical
  let _ : Fintype X := Fintype.ofFinite X
  have hnotinj : ¬ Function.Injective (fun n : Fin (Fintype.card X + 1) ↦ (σ ^ (n : ℕ)) x) := by
    intro hinj
    have hle := Fintype.card_le_of_injective _ hinj
    simp at hle
  rw [Function.Injective] at hnotinj
  push Not at hnotinj
  obtain ⟨i, j, hij, hne⟩ := hnotinj
  have hne' : (i : ℕ) ≠ (j : ℕ) := fun h ↦ hne (Fin.ext h)
  wlog hlt : (i : ℕ) < (j : ℕ) generalizing i j
  · exact this j i hij.symm hne.symm hne'.symm (lt_of_le_of_ne (not_lt.mp hlt) hne'.symm)
  refine ⟨(j : ℕ) - (i : ℕ), by omega, ?_⟩
  change (σ ^ ((j : ℕ) - (i : ℕ))) x = x
  apply (σ ^ (i : ℕ)).injective
  rw [← Perm.mul_apply, ← pow_add, Nat.add_sub_of_le hlt.le]
  exact hij.symm

private lemma faceSimpleAt_minimalPeriod_ge_two [Finite V] {G : SimpleGraph V}
    {M : PlanarMap G} {d : G.Dart} :
    2 ≤ Function.minimalPeriod M.facePerm d := by
  have _ : Finite G.Dart := M.finite_dart
  have hpos : 0 < Function.minimalPeriod M.facePerm d :=
    Function.minimalPeriod_pos_of_mem_periodicPts (perm_mem_periodicPts M.facePerm d)
  have hne1 : Function.minimalPeriod M.facePerm d ≠ 1 := by
    intro h1
    have hfix : M.facePerm d = d := Function.minimalPeriod_eq_one_iff_isFixedPt.mp h1
    have hfst := M.facePerm_fst d
    rw [hfix] at hfst
    exact d.adj.ne hfst
  omega

private lemma faceSimpleAt_intermediate_ne [Finite V] {G : SimpleGraph V}
    {M : PlanarMap G} {v : V} (hfs : FaceSimpleAt M v) {d : G.Dart} (hd : d.fst = v) :
    let m := Function.minimalPeriod M.facePerm d
    (∀ j : ℕ, 1 ≤ j → j < m → ((M.facePerm ^ j) d).fst ≠ v) ∧
    (∀ j : ℕ, 1 ≤ j → j + 1 < m → ((M.facePerm ^ j) d).snd ≠ v) ∧
    (M.facePerm ^ (m - 1)) d = (M.rot⁻¹ d).symm := by
  have _ : Finite G.Dart := M.finite_dart
  intro m
  have hm2 : 2 ≤ m := faceSimpleAt_minimalPeriod_ge_two (M := M) (d := d)
  have hfst_ne : ∀ j : ℕ, 1 ≤ j → j < m → ((M.facePerm ^ j) d).fst ≠ v := by
    intro j hj1 hjm hfv
    have hsf : M.SameFace d ((M.facePerm ^ j) d) := ⟨(j : ℤ), by simp⟩
    have heq : d = (M.facePerm ^ j) d := hfs d _ hd hfv hsf
    have hper : M.facePerm^[j] d = d := by
      have : (M.facePerm ^ j) d = M.facePerm^[j] d := Perm.coe_pow M.facePerm j ▸ rfl
      rw [← this]; exact heq.symm
    have hdvd : m ∣ j := Function.IsPeriodicPt.minimalPeriod_dvd hper
    have hle : m ≤ j := Nat.le_of_dvd (by omega) hdvd
    omega
  refine ⟨hfst_ne, ?_, ?_⟩
  · intro j hj1 hjm
    have hnext := hfst_ne (j + 1) (by omega) hjm
    have hstep : ((M.facePerm ^ (j + 1)) d).fst = ((M.facePerm ^ j) d).snd := by
      rw [pow_succ', Perm.mul_apply, M.facePerm_fst]
    rwa [← hstep]
  · have hper : (M.facePerm ^ m) d = d := by
      have : (M.facePerm ^ m) d = M.facePerm^[m] d := Perm.coe_pow M.facePerm m ▸ rfl
      rw [this]
      exact Function.iterate_minimalPeriod
    have hstep : M.facePerm ((M.facePerm ^ (m - 1)) d) = d := by
      rw [← Perm.mul_apply, ← pow_succ', Nat.sub_add_cancel (by omega)]
      exact hper
    have hinv := congrArg (fun x ↦ M.facePerm⁻¹ x) hstep
    simpa [facePerm_inv_apply] using hinv

/-- **Face-simple vertices are block-vertices** (`main.tex:210`, `main.tex:700`): in any connected
finite planar map, if all darts leaving `v` lie in pairwise distinct faces, then `G \ {v}` is
connected, and hence `v` is not a cut-vertex (`¬ G.IsCutVertex v`). -/
theorem FaceSimpleAt.connected_compl [Finite V] {G : SimpleGraph V} (hconn : G.Connected)
    {M : PlanarMap G} {v : V} (hfs : FaceSimpleAt M v) (hne : (G.neighborSet v).Nonempty) :
    (G.induce ({v}ᶜ : Set V)).Connected := by
  have _ : Finite G.Dart := M.finite_dart
  -- Step 1: Along each face incident to `v`, `d.snd` reaches `(M.rot⁻¹ d).snd` in `G \ {v}`.
  have hstep_reach : ∀ d : G.Dart, (hd : d.fst = v) →
      (G.induce ({v}ᶜ : Set V)).Reachable
        ⟨d.snd, fun heq ↦ d.adj.ne (hd.trans heq.symm)⟩
        ⟨(M.rot⁻¹ d).snd, fun heq ↦
          (M.rot⁻¹ d).adj.ne ((PlanarMap.rot_inv_fst M d).trans (hd.trans heq.symm))⟩ := by
    intro d hd
    let m := Function.minimalPeriod M.facePerm d
    have hm2 : 2 ≤ m := faceSimpleAt_minimalPeriod_ge_two (M := M) (d := d)
    obtain ⟨hfst_ne, _, hlast⟩ := faceSimpleAt_intermediate_ne hfs hd
    have hwalk_j : ∀ j : ℕ, (hj1 : 1 ≤ j) → (hjm : j < m) →
        (G.induce ({v}ᶜ : Set V)).Reachable
          ⟨d.snd, fun heq ↦ d.adj.ne (hd.trans heq.symm)⟩
          ⟨((M.facePerm ^ j) d).fst, hfst_ne j hj1 hjm⟩ := by
      intro j
      induction j with
      | zero => intro h0; omega
      | succ k ih =>
        intro _ hkm
        by_cases hk0 : k = 0
        · subst hk0
          have h1 : ((M.facePerm ^ 1) d).fst = d.snd := by
            rw [pow_one, M.facePerm_fst]
          have hsub : (⟨d.snd, fun heq ↦ d.adj.ne (hd.trans heq.symm)⟩ : ({v}ᶜ : Set V)) =
              ⟨((M.facePerm ^ 1) d).fst, hfst_ne 1 (by omega) hkm⟩ := Subtype.ext h1.symm
          rw [hsub]
        · have ih' := ih (by omega) (by omega)
          have hadj : (G.induce ({v}ᶜ : Set V)).Adj
              ⟨((M.facePerm ^ k) d).fst, hfst_ne k (by omega) (by omega)⟩
              ⟨((M.facePerm ^ (k + 1)) d).fst, hfst_ne (k + 1) (by omega) hkm⟩ := by
            change G.Adj ((M.facePerm ^ k) d).fst ((M.facePerm ^ (k + 1)) d).fst
            rw [pow_succ', Perm.mul_apply, M.facePerm_fst]
            exact ((M.facePerm ^ k) d).adj
          exact ih'.trans hadj.reachable
    have hfinal := hwalk_j (m - 1) (by omega) (by omega)
    have hsub : (⟨((M.facePerm ^ (m - 1)) d).fst, hfst_ne (m - 1) (by omega) (by omega)⟩ :
        ({v}ᶜ : Set V)) =
        ⟨(M.rot⁻¹ d).snd, fun heq ↦
          (M.rot⁻¹ d).adj.ne ((PlanarMap.rot_inv_fst M d).trans (hd.trans heq.symm))⟩ := by
      apply Subtype.ext
      change ((M.facePerm ^ (m - 1)) d).fst = (M.rot⁻¹ d).snd
      rw [hlast]; rfl
    rwa [hsub] at hfinal
  -- Step 2: All neighbors of `v` are mutually reachable in `G \ {v}` via `M.rot⁻¹`.
  have hnb_reach : ∀ (a b : V) (ha : G.Adj v a) (hb : G.Adj v b),
      (G.induce ({v}ᶜ : Set V)).Reachable ⟨a, ha.ne'⟩ ⟨b, hb.ne'⟩ := by
    intro a b ha hb
    have hfst_pow : ∀ (m : ℕ) (d : G.Dart), d.fst = v → ((M.rot⁻¹ ^ m) d).fst = v := by
      intro m d hd
      induction m with
      | zero => simpa using hd
      | succ m ihm => rw [pow_succ', Perm.mul_apply, PlanarMap.rot_inv_fst M, ihm]
    have hpow_reach : ∀ (n : ℕ) (d : G.Dart) (hd : d.fst = v),
        (G.induce ({v}ᶜ : Set V)).Reachable
          ⟨d.snd, fun heq ↦ d.adj.ne (hd.trans heq.symm)⟩
          ⟨((M.rot⁻¹ ^ n) d).snd,
            fun heq ↦ ((M.rot⁻¹ ^ n) d).adj.ne ((hfst_pow n d hd).trans heq.symm)⟩ := by
      intro n
      induction n with
      | zero => intro d hd; simp
      | succ n ih =>
        intro d hd
        have h1 := ih d hd
        have h2 := hstep_reach ((M.rot⁻¹ ^ n) d) (hfst_pow n d hd)
        have hEq : (⟨(M.rot⁻¹ ((M.rot⁻¹ ^ n) d)).snd,
              fun heq ↦ (M.rot⁻¹ ((M.rot⁻¹ ^ n) d)).adj.ne
                ((PlanarMap.rot_inv_fst M _).trans ((hfst_pow n d hd).trans heq.symm))⟩ :
            ({v}ᶜ : Set V)) =
            ⟨((M.rot⁻¹ ^ (n + 1)) d).snd, fun heq ↦
              ((M.rot⁻¹ ^ (n + 1)) d).adj.ne ((hfst_pow (n + 1) d hd).trans heq.symm)⟩ := by
          apply Subtype.ext
          change (M.rot⁻¹ ((M.rot⁻¹ ^ n) d)).snd = ((M.rot⁻¹ ^ (n + 1)) d).snd
          rw [pow_succ', Perm.mul_apply]
        exact h1.trans (hEq ▸ h2)
    have hinv_reach : ∀ (d₁ d₂ : G.Dart) (hd₁ : d₁.fst = v) (hd₂ : d₂.fst = v),
        (G.induce ({v}ᶜ : Set V)).Reachable
          ⟨d₁.snd, fun heq ↦ d₁.adj.ne (hd₁.trans heq.symm)⟩
          ⟨d₂.snd, fun heq ↦ d₂.adj.ne (hd₂.trans heq.symm)⟩ := by
      intro d₁ d₂ hd₁ hd₂
      obtain ⟨m, hm⟩ := M.sameCycle_of_fst_eq d₁ d₂ (hd₁.trans hd₂.symm)
      rcases Int.eq_nat_or_neg m with ⟨n, rfl | rfl⟩
      · have h2 := hpow_reach n d₂ hd₂
        have hback : (M.rot⁻¹ ^ n) d₂ = d₁ := by
          rw [← hm, zpow_natCast, inv_pow]; simp
        have hsub : (⟨((M.rot⁻¹ ^ n) d₂).snd,
              fun heq ↦ ((M.rot⁻¹ ^ n) d₂).adj.ne ((hfst_pow n d₂ hd₂).trans heq.symm)⟩ :
            ({v}ᶜ : Set V)) =
            ⟨d₁.snd, fun heq ↦ d₁.adj.ne (hd₁.trans heq.symm)⟩ := by
          apply Subtype.ext
          change ((M.rot⁻¹ ^ n) d₂).snd = d₁.snd
          rw [hback]
        exact (hsub ▸ h2).symm
      · have h1 := hpow_reach n d₁ hd₁
        have hfwd : (M.rot⁻¹ ^ n) d₁ = d₂ := by
          rw [← hm, zpow_neg, zpow_natCast, inv_pow]
        have hsub : (⟨((M.rot⁻¹ ^ n) d₁).snd,
              fun heq ↦ ((M.rot⁻¹ ^ n) d₁).adj.ne ((hfst_pow n d₁ hd₁).trans heq.symm)⟩ :
            ({v}ᶜ : Set V)) =
            ⟨d₂.snd, fun heq ↦ d₂.adj.ne (hd₂.trans heq.symm)⟩ := by
          apply Subtype.ext
          change ((M.rot⁻¹ ^ n) d₁).snd = d₂.snd
          rw [hfwd]
        exact hsub ▸ h1
    exact hinv_reach ⟨(v, a), ha⟩ ⟨(v, b), hb⟩ rfl rfl
  -- Step 3: Every vertex `x ≠ v` reaches a neighbor of `v` in `G \ {v}` along a simple path to `v`.
  obtain ⟨u₀, hu₀⟩ := hne
  have hne_compl : Nonempty ({v}ᶜ : Set V) := ⟨⟨u₀, hu₀.ne'⟩⟩
  have hreach_u₀ : ∀ x : ({v}ᶜ : Set V),
      (G.induce ({v}ᶜ : Set V)).Reachable x ⟨u₀, hu₀.ne'⟩ := by
    intro x
    obtain ⟨p, hp⟩ := (hconn.preconnected x.1 v).exists_isPath
    have haux : ∀ {a c : V} (q : G.Walk a c), c = v → q.IsPath → (ha : a ≠ v) →
        ∃ u : V, ∃ hu : G.Adj v u, (G.induce ({v}ᶜ : Set V)).Reachable ⟨a, ha⟩ ⟨u, hu.ne'⟩ := by
      intro a c q
      induction q with
      | nil => intro hc _ ha; exact (ha hc).elim
      | @cons a b c hab q' ih =>
        intro hc hq ha
        by_cases hbv : b = v
        · subst hbv
          exact ⟨a, hab.symm, Reachable.refl _⟩
        · obtain ⟨u, hu, hr⟩ := ih hc hq.of_cons hbv
          have hadj : (G.induce ({v}ᶜ : Set V)).Adj ⟨a, ha⟩ ⟨b, hbv⟩ := hab
          exact ⟨u, hu, hadj.reachable.trans hr⟩
    obtain ⟨u, hu, hxu⟩ := haux p rfl hp x.2
    exact hxu.trans (hnb_reach u u₀ hu hu₀)
  exact ⟨fun x y ↦ (hreach_u₀ x).trans (hreach_u₀ y).symm⟩

/-- Every face-simple vertex of a connected finite planar map is a block-vertex
(`¬ G.IsCutVertex`). -/
theorem FaceSimpleAt.not_isCutVertex [Finite V] {G : SimpleGraph V} (hconn : G.Connected)
    {M : PlanarMap G} {v : V} (hfs : FaceSimpleAt M v) (hne : (G.neighborSet v).Nonempty) :
    ¬ G.IsCutVertex v := by
  have hcc := hfs.connected_compl hconn hne
  rw [isCutVertex_iff_exists_forall_walk_mem_support]
  rintro ⟨u, w, huv, hwv, _, hblock⟩
  obtain ⟨p⟩ := hcc.preconnected ⟨u, huv⟩ ⟨w, hwv⟩
  let ι : G.induce ({v}ᶜ : Set V) →g G := ⟨Subtype.val, fun h ↦ h⟩
  have hmem := hblock (p.map ι)
  rw [Walk.support_map, List.mem_map] at hmem
  rcases hmem with ⟨z, _, hz⟩
  exact z.2 hz

end FaceSimple

/-! ### 2. Planar Join of Synchronized Components (`main.tex:290-294`, `main.tex:700-703`) -/

section PlanarJoin

variable {V₁ V₂ : Type*}

/-- The **joined simple graph** `joinGraph G₁ G₂ v₁ v₂ φ` (`main.tex:294`, `main.tex:701`):
deletes `v₁` from `G₁` and `v₂` from `G₂` on the disjoint sum `({x // x ≠ v₁}) ⊕ ({y // y ≠ v₂})`
and identifies each edge `(u, v₁)` of `G₁` with `(v₂, φ u)` of `G₂` into a cross-edge `(u, φ u)`. -/
def joinGraph (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (v₁ : V₁) (v₂ : V₂)
    (φ : G₁.neighborSet v₁ ≃ G₂.neighborSet v₂) :
    SimpleGraph ({x : V₁ // x ≠ v₁} ⊕ {y : V₂ // y ≠ v₂}) where
  Adj a b := match a, b with
    | Sum.inl x₁, Sum.inl x₂ => G₁.Adj x₁.1 x₂.1
    | Sum.inr y₁, Sum.inr y₂ => G₂.Adj y₁.1 y₂.1
    | Sum.inl x, Sum.inr y => ∃ h₁ : G₁.Adj v₁ x.1, (φ ⟨x.1, h₁⟩).1 = y.1
    | Sum.inr y, Sum.inl x => ∃ h₁ : G₁.Adj v₁ x.1, (φ ⟨x.1, h₁⟩).1 = y.1
  symm := ⟨by
    rintro (x₁ | y₁) (x₂ | y₂) h
    · exact h.symm
    · exact h
    · exact h
    · exact h.symm⟩
  loopless := ⟨by
    rintro (x | y) h
    · exact G₁.loopless.irrefl x.1 h
    · exact G₂.loopless.irrefl y.1 h⟩

/-- Canonical dart equivalence between `(joinGraph G₁ G₂ v₁ v₂ φ).Dart` and the disjoint union of
non-`v₁` darts of `G₁` and non-`v₂` darts of `G₂`. -/
def joinDartEquiv (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (v₁ : V₁) (v₂ : V₂)
    (φ : G₁.neighborSet v₁ ≃ G₂.neighborSet v₂) [DecidableEq V₁] [DecidableEq V₂] :
    (joinGraph G₁ G₂ v₁ v₂ φ).Dart ≃
      {d : G₁.Dart // d.fst ≠ v₁} ⊕ {d : G₂.Dart // d.fst ≠ v₂} where
  toFun d := match d with
    | ⟨(Sum.inl x, Sum.inl x'), h⟩ => Sum.inl ⟨⟨(x.1, x'.1), h⟩, x.2⟩
    | ⟨(Sum.inl x, Sum.inr y), h⟩ => Sum.inl ⟨⟨(x.1, v₁), h.1.symm⟩, x.2⟩
    | ⟨(Sum.inr y, Sum.inr y'), h⟩ => Sum.inr ⟨⟨(y.1, y'.1), h⟩, y.2⟩
    | ⟨(Sum.inr y, Sum.inl x), h⟩ =>
      Sum.inr ⟨⟨(y.1, v₂), by
        have h2 := (φ ⟨x.1, h.1⟩).2
        rw [h.2] at h2
        exact h2.symm⟩, y.2⟩
  invFun s := match s with
    | Sum.inl ⟨d, hd⟩ =>
      if h2 : d.snd = v₁ then
        ⟨(Sum.inl ⟨d.fst, hd⟩, Sum.inr ⟨(φ ⟨d.fst, h2 ▸ d.adj.symm⟩).1,
          (φ ⟨d.fst, h2 ▸ d.adj.symm⟩).2.ne'⟩), ⟨h2 ▸ d.adj.symm, rfl⟩⟩
      else
        ⟨(Sum.inl ⟨d.fst, hd⟩, Sum.inl ⟨d.snd, h2⟩), d.adj⟩
    | Sum.inr ⟨d, hd⟩ =>
      if h2 : d.snd = v₂ then
        ⟨(Sum.inr ⟨d.fst, hd⟩, Sum.inl ⟨(φ.symm ⟨d.fst, h2 ▸ d.adj.symm⟩).1,
          (φ.symm ⟨d.fst, h2 ▸ d.adj.symm⟩).2.ne'⟩),
          ⟨(φ.symm ⟨d.fst, h2 ▸ d.adj.symm⟩).2, by simp⟩⟩
      else
        ⟨(Sum.inr ⟨d.fst, hd⟩, Sum.inr ⟨d.snd, h2⟩), d.adj⟩
  left_inv d := by
    rcases d with ⟨⟨a, b⟩, h⟩
    cases a with
    | inl x =>
      cases b with
      | inl x' =>
        simp only [x'.2, ↓reduceDIte]
      | inr y =>
        simp only [↓reduceDIte]
        apply Dart.ext _ _
        exact Prod.ext rfl (congrArg Sum.inr (Subtype.ext h.2))
    | inr y =>
      cases b with
      | inl x =>
        simp only [↓reduceDIte]
        apply Dart.ext _ _
        have hsymm : (φ.symm ⟨y.1, by have h2 := (φ ⟨x.1, h.1⟩).2; rw [h.2] at h2; exact h2⟩).1 =
            x.1 := by
          have heq : (⟨y.1, by have h2 := (φ ⟨x.1, h.1⟩).2; rw [h.2] at h2; exact h2⟩ :
              G₂.neighborSet v₂) = φ ⟨x.1, h.1⟩ := Subtype.ext h.2.symm
          rw [heq, φ.symm_apply_apply]
        exact Prod.ext rfl (congrArg Sum.inl (Subtype.ext hsymm))
      | inr y' =>
        simp only [y'.2, ↓reduceDIte]
  right_inv s := by
    rcases s with ⟨d, hd⟩ | ⟨d, hd⟩
    · dsimp only
      split_ifs with h2
      · dsimp only; congr 1; apply Subtype.ext; apply Dart.ext _ _; exact Prod.ext rfl h2.symm
      · rfl
    · dsimp only
      split_ifs with h2
      · dsimp only; congr 1; apply Subtype.ext; apply Dart.ext _ _; exact Prod.ext rfl h2.symm
      · rfl

private lemma subtypePerm_zpow_val {X : Type*} (σ : Perm X) {P : X → Prop}
    (hP : ∀ x, P (σ x) ↔ P x) (m : ℤ) (z : {x // P x}) :
    ((σ.subtypePerm hP ^ m) z).1 = (σ ^ m) z.1 := by
  induction m using Int.induction_on generalizing z with
  | zero => rfl
  | succ n ih =>
    rw [zpow_add_one, zpow_add_one, Perm.mul_apply, Perm.mul_apply, ih]; rfl
  | pred n ih =>
    rw [zpow_sub_one, zpow_sub_one, Perm.mul_apply, Perm.mul_apply, ih]; rfl

private lemma orbitCount_subtypePerm_remove_one_cycle {X : Type*} [Finite X] (σ : Perm X)
    (P : X → Prop) (hP : ∀ x, P (σ x) ↔ P x)
    (hne : ∃ x₀, ¬ P x₀) (hsingle : ∀ x y, ¬ P x → ¬ P y → σ.SameCycle x y) :
    TauCeti.orbitCount (σ.subtypePerm hP) + 1 = TauCeti.orbitCount σ := by
  classical
  let _ : Fintype X := Fintype.ofFinite X
  have hP_zpow : ∀ (k : ℤ) (x : X), P ((σ ^ k) x) ↔ P x := by
    intro k
    induction k using Int.induction_on with
    | zero => intro _; exact Iff.rfl
    | succ n ih => intro x; rw [zpow_add_one, Perm.mul_apply, ih, hP]
    | pred n ih =>
      intro x
      rw [zpow_sub_one, Perm.mul_apply, ih]
      have := hP (σ⁻¹ x); simpa using this.symm
  obtain ⟨x₀, hx₀⟩ := hne
  let e : Option (Quotient (Perm.SameCycle.setoid (σ.subtypePerm hP))) ≃
      Quotient (Perm.SameCycle.setoid σ) :=
    { toFun := fun o ↦ match o with
        | none => Quotient.mk (Perm.SameCycle.setoid σ) x₀
        | some q => Quotient.lift (fun x : {x // P x} ↦ Quotient.mk (Perm.SameCycle.setoid σ) x.1)
            (fun a b hab ↦ by
              rcases hab with ⟨k, hk⟩
              exact Quotient.sound (⟨k, by
                rw [← subtypePerm_zpow_val σ hP k a, hk]⟩ : σ.SameCycle a.1 b.1)) q
      invFun := Quotient.lift (fun x : X ↦
          if hx : P x then some (Quotient.mk (Perm.SameCycle.setoid (σ.subtypePerm hP)) ⟨x, hx⟩)
          else none)
        (fun a b hab ↦ by
          rcases hab with ⟨k, hk⟩
          have hiff : P a ↔ P b := by rw [← hk, hP_zpow]
          by_cases ha : P a
          · have hb : P b := hiff.mp ha
            simp only [ha, hb, ↓reduceDIte]
            congr 1; apply Quotient.sound
            exact (⟨k, Subtype.ext (by rw [subtypePerm_zpow_val σ hP k ⟨a, ha⟩]; exact hk)⟩ :
              (σ.subtypePerm hP).SameCycle ⟨a, ha⟩ ⟨b, hb⟩)
          · have hb : ¬ P b := fun h ↦ ha (hiff.mpr h)
            simp only [ha, hb, ↓reduceDIte])
      left_inv := fun o ↦ by
        cases o with
        | none => simp [hx₀]
        | some q =>
          induction q using Quotient.inductionOn with | _ a =>
          simp [a.2]
      right_inv := fun q ↦ by
        induction q using Quotient.inductionOn with | _ a =>
        by_cases ha : P a
        · simp [ha]
        · simp only [Quotient.lift_mk, ha, ↓reduceDIte]
          exact Quotient.sound (hsingle x₀ a hx₀ ha) }
  rw [TauCeti.orbitCount_def, TauCeti.orbitCount_def, ← Nat.card_congr e,
    Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_option]

private lemma sameCycle_exists_lt_minimalPeriod {X : Type*} [Finite X] {σ : Perm X} {a b : X}
    (h : σ.SameCycle a b) : ∃ n : ℕ, n < Function.minimalPeriod σ a ∧ (σ ^ n) a = b := by
  obtain ⟨k, rfl⟩ := h
  let m := Function.minimalPeriod σ a
  have hm_pos : 0 < m :=
    Function.minimalPeriod_pos_of_mem_periodicPts (perm_mem_periodicPts σ a)
  have hm_fix : (σ ^ (m : ℤ)) a = a := by
    rw [zpow_natCast]
    exact Function.iterate_minimalPeriod
  have hper : ∀ q : ℤ, (σ ^ (q * (m : ℤ))) a = a := by
    intro q
    induction q using Int.induction_on with
    | zero => simp
    | succ r ih => rw [add_mul, one_mul, zpow_add, Perm.mul_apply, hm_fix, ih]
    | pred r ih =>
      rw [sub_mul, one_mul, zpow_sub, Perm.mul_apply]
      have hinv : (σ ^ (m : ℤ))⁻¹ a = a :=
        (σ ^ (m : ℤ)).injective (by rw [← Perm.mul_apply, mul_inv_cancel, Perm.one_apply, hm_fix])
      rw [hinv, ih]
  have hnn : 0 ≤ k % (m : ℤ) := Int.emod_nonneg k (by omega)
  have hlt : k % (m : ℤ) < (m : ℤ) := Int.emod_lt_of_pos k (by omega)
  refine ⟨(k % (m : ℤ)).toNat, by omega, ?_⟩
  have hdiv : k = k % (m : ℤ) + (k / (m : ℤ)) * (m : ℤ) := by
    have h1 := Int.emod_add_mul_ediv k (m : ℤ)
    rw [mul_comm] at h1
    exact h1.symm
  change (σ ^ (((k % (m : ℤ)).toNat : ℤ))) a = _
  rw [Int.toNat_of_nonneg hnn]
  conv_rhs => rw [hdiv, zpow_add, Perm.mul_apply, hper]

/-- **Planar Join Theorem** (`main.tex:290-294`, `main.tex:700-703`): joining two finite
combinatorial planar maps `M₁ : PlanarMap G₁` and `M₂ : PlanarMap G₂` at pipe-synchronized
vertices `v₁, v₂` (`φ.permCongr (M₁.vertexRotation v₁) = (M₂.vertexRotation v₂)⁻¹`) where
`FaceSimpleAt M₁ v₁` holds produces an explicit combinatorial planar map
`PlanarMap (joinGraph G₁ G₂ v₁ v₂ φ)`. -/
noncomputable def joinPlanarMap [Finite V₁] [Finite V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (M₁ : PlanarMap G₁) (M₂ : PlanarMap G₂)
    {v₁ : V₁} {v₂ : V₂} (hne₁ : (G₁.neighborSet v₁).Nonempty)
    (φ : G₁.neighborSet v₁ ≃ G₂.neighborSet v₂)
    (hsync : φ.permCongr (PlanarMap.vertexRotation M₁ v₁) = (PlanarMap.vertexRotation M₂ v₂)⁻¹)
    (hfs : FaceSimpleAt M₁ v₁) :
    PlanarMap (joinGraph G₁ G₂ v₁ v₂ φ) := by
  classical
  let _ : Fintype V₁ := Fintype.ofFinite V₁
  let _ : Fintype V₂ := Fintype.ofFinite V₂
  let H := joinGraph G₁ G₂ v₁ v₂ φ
  let e := joinDartEquiv G₁ G₂ v₁ v₂ φ
  have hP₁ : ∀ d : G₁.Dart, (M₁.rot d).fst ≠ v₁ ↔ d.fst ≠ v₁ := fun d ↦ by rw [M₁.rot_fst]
  have hP₂ : ∀ d : G₂.Dart, (M₂.rot d).fst ≠ v₂ ↔ d.fst ≠ v₂ := fun d ↦ by rw [M₂.rot_fst]
  let rot₁ : Perm {d : G₁.Dart // d.fst ≠ v₁} := M₁.rot.subtypePerm hP₁
  let rot₂ : Perm {d : G₂.Dart // d.fst ≠ v₂} := M₂.rot.subtypePerm hP₂
  let rotS : Perm ({d : G₁.Dart // d.fst ≠ v₁} ⊕ {d : G₂.Dart // d.fst ≠ v₂}) :=
    rot₁.sumCongr rot₂
  let rotH : Perm H.Dart := e.symm.permCongr rotS
  -- Tail preservation for `rotH`
  have hfst_e : ∀ d : H.Dart,
      match e d with
      | Sum.inl d₁ => d.fst = Sum.inl ⟨d₁.1.fst, d₁.2⟩
      | Sum.inr d₂ => d.fst = Sum.inr ⟨d₂.1.fst, d₂.2⟩ := by
    rintro ⟨⟨a | a, b | b⟩, h⟩ <;> rfl
  have hrotH_fst : ∀ d : H.Dart, (rotH d).fst = d.fst := by
    intro d
    have h1 := hfst_e (rotH d)
    have h2 := hfst_e d
    have he_rot : e (rotH d) = rotS (e d) := by
      simp [rotH, Equiv.permCongr_apply]
    rw [he_rot] at h1
    cases hed : e d with
    | inl d₁ =>
      rw [hed] at h1 h2
      have hfst1 : (rot₁ d₁).1.fst = d₁.1.fst := M₁.rot_fst d₁.1
      rw [h2]
      simpa [rotS, hfst1] using h1
    | inr d₂ =>
      rw [hed] at h1 h2
      have hfst2 : (rot₂ d₂).1.fst = d₂.1.fst := M₂.rot_fst d₂.1
      rw [h2]
      simpa [rotS, hfst2] using h1
  -- Transitivity on each vertex's star
  have hsameH : ∀ d₁ d₂ : H.Dart, d₁.fst = d₂.fst → rotH.SameCycle d₁ d₂ := by
    intro d₁ d₂ hfst
    have h1 := hfst_e d₁
    have h2 := hfst_e d₂
    suffices hs : rotS.SameCycle (e d₁) (e d₂) by
      obtain ⟨k, hk⟩ := hs
      refine ⟨k, ?_⟩
      change (e.symm.permCongrHom rotS ^ k) d₁ = d₂
      rw [← map_zpow e.symm.permCongrHom]
      change (e.symm.permCongr (rotS ^ k)) d₁ = d₂
      rw [Equiv.permCongr_apply, Equiv.symm_symm, hk, Equiv.symm_apply_apply]
    cases hed₁ : e d₁ with
    | inl a₁ =>
      cases hed₂ : e d₂ with
      | inl a₂ =>
        rw [hed₁] at h1; rw [hed₂] at h2
        have hfst' : a₁.1.fst = a₂.1.fst := by
          have := h1.symm.trans (hfst.trans h2)
          exact congrArg Subtype.val (Sum.inl.inj this)
        obtain ⟨k, hk⟩ := M₁.sameCycle_of_fst_eq a₁.1 a₂.1 hfst'
        rw [sameCycle_sumCongr_inl]
        exact ⟨k, Subtype.ext (by rw [subtypePerm_zpow_val M₁.rot hP₁ k a₁]; exact hk)⟩
      | inr b₂ =>
        rw [hed₁] at h1; rw [hed₂] at h2
        exact (Sum.inl_ne_inr (h1.symm.trans (hfst.trans h2))).elim
    | inr b₁ =>
      cases hed₂ : e d₂ with
      | inl a₂ =>
        rw [hed₁] at h1; rw [hed₂] at h2
        exact (Sum.inr_ne_inl (h1.symm.trans (hfst.trans h2))).elim
      | inr b₂ =>
        rw [hed₁] at h1; rw [hed₂] at h2
        have hfst' : b₁.1.fst = b₂.1.fst := by
          have := h1.symm.trans (hfst.trans h2)
          exact congrArg Subtype.val (Sum.inr.inj this)
        obtain ⟨k, hk⟩ := M₂.sameCycle_of_fst_eq b₁.1 b₂.1 hfst'
        rw [sameCycle_sumCongr_inr]
        exact ⟨k, Subtype.ext (by rw [subtypePerm_zpow_val M₂.rot hP₂ k b₁]; exact hk)⟩
  -- Count `k = |N(v₁)| = |N(v₂)|`
  let k := Nat.card (G₁.neighborSet v₁)
  have hk₂ : Nat.card (G₂.neighborSet v₂) = k := (Nat.card_congr φ).symm
  -- Vertex orbits: `orbitCount rotH = orbitCount M₁.rot + orbitCount M₂.rot - 2`
  have hV₁_sub : TauCeti.orbitCount rot₁ + 1 = TauCeti.orbitCount M₁.rot := by
    obtain ⟨u₁, hu₁⟩ := hne₁
    exact orbitCount_subtypePerm_remove_one_cycle M₁.rot (fun d : G₁.Dart ↦ d.fst ≠ v₁) hP₁
      ⟨⟨(v₁, u₁), hu₁⟩, by simp⟩
      (fun a b ha hb ↦
        M₁.sameCycle_of_fst_eq a b ((not_ne_iff.mp ha).trans (not_ne_iff.mp hb).symm))
  have hV₂_sub : TauCeti.orbitCount rot₂ + 1 = TauCeti.orbitCount M₂.rot := by
    obtain ⟨u₁, hu₁⟩ := hne₁
    let w₂ := φ ⟨u₁, hu₁⟩
    exact orbitCount_subtypePerm_remove_one_cycle M₂.rot (fun d : G₂.Dart ↦ d.fst ≠ v₂) hP₂
      ⟨⟨(v₂, w₂.1), w₂.2⟩, by simp⟩
      (fun a b ha hb ↦
        M₂.sameCycle_of_fst_eq a b ((not_ne_iff.mp ha).trans (not_ne_iff.mp hb).symm))
  have hV_H : TauCeti.orbitCount rotH + 2 =
      TauCeti.orbitCount M₁.rot + TauCeti.orbitCount M₂.rot := by
    have h1 : TauCeti.orbitCount rotH = TauCeti.orbitCount rotS := Equiv.orbitCount_permCongr _ _
    have h2 : TauCeti.orbitCount rotS = TauCeti.orbitCount rot₁ + TauCeti.orbitCount rot₂ :=
      orbitCount_sumCongr rot₁ rot₂
    omega
  -- Dart count: `|Dart H| + 2k = |Dart G₁| + |Dart G₂|`
  have hdart₁ : Nat.card {d : G₁.Dart // d.fst ≠ v₁} + k = Nat.card G₁.Dart := by
    let eqv : G₁.Dart ≃ {d : G₁.Dart // d.fst ≠ v₁} ⊕ G₁.neighborSet v₁ :=
      { toFun := fun d ↦ if h : d.fst = v₁ then Sum.inr ⟨d.snd, h ▸ d.adj⟩ else Sum.inl ⟨d, h⟩
        invFun := fun s ↦ match s with
          | Sum.inl d => d.1
          | Sum.inr u => ⟨(v₁, u.1), u.2⟩
        left_inv := fun d ↦ by
          dsimp only; split_ifs with h
          · exact Dart.ext _ _ (Prod.ext h.symm rfl)
          · rfl
        right_inv := fun s ↦ by
          rcases s with ⟨d, hd⟩ | ⟨u, hu⟩
          · simp [hd]
          · simp }
    rw [Nat.card_congr eqv, Nat.card_sum]
  have hdart₂ : Nat.card {d : G₂.Dart // d.fst ≠ v₂} + k = Nat.card G₂.Dart := by
    let eqv : G₂.Dart ≃ {d : G₂.Dart // d.fst ≠ v₂} ⊕ G₂.neighborSet v₂ :=
      { toFun := fun d ↦ if h : d.fst = v₂ then Sum.inr ⟨d.snd, h ▸ d.adj⟩ else Sum.inl ⟨d, h⟩
        invFun := fun s ↦ match s with
          | Sum.inl d => d.1
          | Sum.inr w => ⟨(v₂, w.1), w.2⟩
        left_inv := fun d ↦ by
          dsimp only; split_ifs with h
          · exact Dart.ext _ _ (Prod.ext h.symm rfl)
          · rfl
        right_inv := fun s ↦ by
          rcases s with ⟨d, hd⟩ | ⟨w, hw⟩
          · simp [hd]
          · simp }
    rw [Nat.card_congr eqv, Nat.card_sum, hk₂]
  have hdartH : Nat.card H.Dart + 2 * k = Nat.card G₁.Dart + Nat.card G₂.Dart := by
    rw [Nat.card_congr e, Nat.card_sum]; omega
  -- Edge count: `2 * E_H = |Dart H|`
  have hE_H : 2 * TauCeti.orbitCount H.dartSymmPerm = Nat.card H.Dart :=
    H.isPerfectMatching_dartSymmPerm.two_mul_orbitCount
  have hE₁ : 2 * TauCeti.orbitCount G₁.dartSymmPerm = Nat.card G₁.Dart :=
    G₁.isPerfectMatching_dartSymmPerm.two_mul_orbitCount
  have hE₂ : 2 * TauCeti.orbitCount G₂.dartSymmPerm = Nat.card G₂.Dart :=
    G₂.isPerfectMatching_dartSymmPerm.two_mul_orbitCount
  -- Face count via explicit bijection `fS`-orbits ≃ (non-`v₁` faces of `M₁`) ⊕ (all faces of `M₂`)
  let fH : Perm H.Dart := rotH * H.dartSymmPerm
  let fS : Perm ({d : G₁.Dart // d.fst ≠ v₁} ⊕ {d : G₂.Dart // d.fst ≠ v₂}) :=
    e.permCongr fH
  have hfS_inl_ne : ∀ (d₁ : {d : G₁.Dart // d.fst ≠ v₁}) (hs : d₁.1.snd ≠ v₁),
      fS (Sum.inl d₁) = Sum.inl ⟨M₁.facePerm d₁.1, by rw [M₁.facePerm_fst]; exact hs⟩ := by
    intro d₁ hs
    simp only [fS, fH, Equiv.permCongr_apply, Perm.mul_apply, rotH]
    change e (e.symm (rotS (e (H.dartSymmPerm (e.symm (Sum.inl d₁)))))) = _
    rw [Equiv.apply_symm_apply]
    have hs1 : e.symm (Sum.inl d₁) =
        ⟨(Sum.inl ⟨d₁.1.fst, d₁.2⟩, Sum.inl ⟨d₁.1.snd, hs⟩), d₁.1.adj⟩ := by
      simp [e, joinDartEquiv, hs]
    rw [hs1]
    have hsymm : e (H.dartSymmPerm ⟨(Sum.inl ⟨d₁.1.fst, d₁.2⟩, Sum.inl ⟨d₁.1.snd, hs⟩), d₁.1.adj⟩) =
        Sum.inl ⟨d₁.1.symm, hs⟩ := rfl
    rw [hsymm]
    rfl
  have hfS_inl_eq : ∀ (u : G₁.neighborSet v₁),
      fS (Sum.inl ⟨⟨(u.1, v₁), u.2.symm⟩, u.2.ne'⟩) =
        Sum.inr ⟨M₂.facePerm ⟨(v₂, (φ u).1), (φ u).2⟩, by
          rw [M₂.facePerm_fst]; exact (φ u).2.ne'⟩ := by
    intro u
    simp only [fS, fH, Equiv.permCongr_apply, Perm.mul_apply, rotH]
    change e (e.symm (rotS (e (H.dartSymmPerm
      (e.symm (Sum.inl ⟨⟨(u.1, v₁), u.2.symm⟩, u.2.ne'⟩)))))) = _
    rw [Equiv.apply_symm_apply]
    have hs1 : e.symm (Sum.inl ⟨⟨(u.1, v₁), u.2.symm⟩, u.2.ne'⟩) =
        ⟨(Sum.inl ⟨u.1, u.2.ne'⟩, Sum.inr ⟨(φ u).1, (φ u).2.ne'⟩), ⟨u.2, rfl⟩⟩ := by
      simp [e, joinDartEquiv]
    rw [hs1]
    have hsymm : e (H.dartSymmPerm
        ⟨(Sum.inl ⟨u.1, u.2.ne'⟩, Sum.inr ⟨(φ u).1, (φ u).2.ne'⟩), ⟨u.2, rfl⟩⟩) =
        Sum.inr ⟨⟨((φ u).1, v₂), (φ u).2.symm⟩, (φ u).2.ne'⟩ := rfl
    rw [hsymm]
    rfl
  have hfS_inr_ne : ∀ (d₂ : {d : G₂.Dart // d.fst ≠ v₂}) (hs : d₂.1.snd ≠ v₂),
      fS (Sum.inr d₂) = Sum.inr ⟨M₂.facePerm d₂.1, by rw [M₂.facePerm_fst]; exact hs⟩ := by
    intro d₂ hs
    simp only [fS, fH, Equiv.permCongr_apply, Perm.mul_apply, rotH]
    change e (e.symm (rotS (e (H.dartSymmPerm (e.symm (Sum.inr d₂)))))) = _
    rw [Equiv.apply_symm_apply]
    have hs1 : e.symm (Sum.inr d₂) =
        ⟨(Sum.inr ⟨d₂.1.fst, d₂.2⟩, Sum.inr ⟨d₂.1.snd, hs⟩), d₂.1.adj⟩ := by
      simp [e, joinDartEquiv, hs]
    rw [hs1]
    have hsymm : e (H.dartSymmPerm ⟨(Sum.inr ⟨d₂.1.fst, d₂.2⟩, Sum.inr ⟨d₂.1.snd, hs⟩), d₂.1.adj⟩) =
        Sum.inr ⟨d₂.1.symm, hs⟩ := rfl
    rw [hsymm]
    rfl
  have hfS_inr_eq : ∀ (w : G₂.neighborSet v₂),
      fS (Sum.inr ⟨⟨(w.1, v₂), w.2.symm⟩, w.2.ne'⟩) =
        Sum.inl ⟨M₁.facePerm ⟨(v₁, (φ.symm w).1), (φ.symm w).2⟩, by
          rw [M₁.facePerm_fst]; exact (φ.symm w).2.ne'⟩ := by
    intro w
    simp only [fS, fH, Equiv.permCongr_apply, Perm.mul_apply, rotH]
    change e (e.symm (rotS (e (H.dartSymmPerm
      (e.symm (Sum.inr ⟨⟨(w.1, v₂), w.2.symm⟩, w.2.ne'⟩)))))) = _
    rw [Equiv.apply_symm_apply]
    have hs1 : e.symm (Sum.inr ⟨⟨(w.1, v₂), w.2.symm⟩, w.2.ne'⟩) =
        ⟨(Sum.inr ⟨w.1, w.2.ne'⟩, Sum.inl ⟨(φ.symm w).1, (φ.symm w).2.ne'⟩),
          ⟨(φ.symm w).2, by simp⟩⟩ := by
      simp [e, joinDartEquiv]
    rw [hs1]
    have hsymm : e (H.dartSymmPerm
        ⟨(Sum.inr ⟨w.1, w.2.ne'⟩, Sum.inl ⟨(φ.symm w).1, (φ.symm w).2.ne'⟩),
          ⟨(φ.symm w).2, by simp⟩⟩) =
        Sum.inl ⟨⟨((φ.symm w).1, v₁), (φ.symm w).2.symm⟩, (φ.symm w).2.ne'⟩ := rfl
    rw [hsymm]
    rfl
  -- Define the target face type: non-`v₁` faces of `M₁` plus all faces of `M₂`.
  let Face₁ := Quotient (Perm.SameCycle.setoid M₁.facePerm)
  let Face₂ := Quotient (Perm.SameCycle.setoid M₂.facePerm)
  let Touch₁ : G₁.Dart → Prop := fun d ↦ ∃ u : G₁.neighborSet v₁, M₁.SameFace d ⟨(v₁, u.1), u.2⟩
  let Face₁Free :=
    {q : Face₁ // ∀ u : G₁.neighborSet v₁, (Quotient.mk _ ⟨(v₁, u.1), u.2⟩ : Face₁) ≠ q}
  have htouch_uniq : ∀ {d : G₁.Dart} {u u' : G₁.neighborSet v₁},
      M₁.SameFace d ⟨(v₁, u.1), u.2⟩ → M₁.SameFace d ⟨(v₁, u'.1), u'.2⟩ → u = u' := by
    intro d u u' hu hu'
    have hdart := hfs ⟨(v₁, u.1), u.2⟩ ⟨(v₁, u'.1), u'.2⟩ rfl rfl (hu.symm.trans hu')
    exact Subtype.ext (congrArg (fun x : G₁.Dart ↦ x.snd) hdart)
  let fmap : {d : G₁.Dart // d.fst ≠ v₁} ⊕ {d : G₂.Dart // d.fst ≠ v₂} → Face₁Free ⊕ Face₂
    | Sum.inr d₂ => Sum.inr (Quotient.mk _ d₂.1)
    | Sum.inl d₁ =>
      if h : Touch₁ d₁.1 then
        let u := Classical.choose h
        Sum.inr (Quotient.mk _ ⟨((φ u).1, v₂), (φ u).2.symm⟩)
      else
        Sum.inl ⟨Quotient.mk _ d₁.1, fun u heq ↦ h ⟨u, (Quotient.exact heq).symm⟩⟩
  have hfmap_touch : ∀ (d₁ : {d : G₁.Dart // d.fst ≠ v₁}) (u : G₁.neighborSet v₁),
      M₁.SameFace d₁.1 ⟨(v₁, u.1), u.2⟩ →
      fmap (Sum.inl d₁) = Sum.inr (Quotient.mk _ ⟨((φ u).1, v₂), (φ u).2.symm⟩) := by
    intro d₁ u hu
    have h : Touch₁ d₁.1 := ⟨u, hu⟩
    simp only [fmap, h, ↓reduceDIte]
    have heq : Classical.choose h = u := htouch_uniq (Classical.choose_spec h) hu
    rw [heq]
  -- Key pipe-synchronization identity on `M₁, M₂` darts
  have hsync_apply : ∀ u : G₁.neighborSet v₁,
      φ (PlanarMap.vertexRotation M₁ v₁ u) = (PlanarMap.vertexRotation M₂ v₂)⁻¹ (φ u) := by
    intro u
    have h := congrArg (fun σ : Perm (G₂.neighborSet v₂) ↦ σ (φ u)) hsync
    simpa [Equiv.permCongr_apply] using h
  -- Invariance of `fmap` under one step of `fS`
  have hfmap_inv : ∀ x, fmap (fS x) = fmap x := by
    rintro (⟨d₁, hd₁⟩ | ⟨d₂, hd₂⟩)
    · by_cases hs : d₁.snd = v₁
      · let u : G₁.neighborSet v₁ := ⟨d₁.fst, hs ▸ d₁.adj.symm⟩
        have hd₁_eq : (⟨d₁, hd₁⟩ : {d : G₁.Dart // d.fst ≠ v₁}) =
            ⟨⟨(u.1, v₁), u.2.symm⟩, u.2.ne'⟩ :=
          Subtype.ext (Dart.ext _ _ (Prod.ext rfl hs))
        rw [hd₁_eq, hfS_inl_eq u]
        have hsf_u : M₁.SameFace ⟨(u.1, v₁), u.2.symm⟩
            ⟨(v₁, (PlanarMap.vertexRotation M₁ v₁ u).1),
              (PlanarMap.vertexRotation M₁ v₁ u).2⟩ := by
          refine ⟨1, ?_⟩
          rw [zpow_one, PlanarMap.facePerm_apply]
          exact Dart.ext _ _ (Prod.ext (M₁.rot_fst ⟨(v₁, u.1), u.2⟩) rfl)
        rw [hfmap_touch _ (PlanarMap.vertexRotation M₁ v₁ u) hsf_u, hsync_apply u]
        change Sum.inr _ = Sum.inr _
        congr 1
        apply Quotient.sound
        have hrot2 : M₂.rot ⟨(v₂, ((PlanarMap.vertexRotation M₂ v₂)⁻¹ (φ u)).1),
            ((PlanarMap.vertexRotation M₂ v₂)⁻¹ (φ u)).2⟩ = ⟨(v₂, (φ u).1), (φ u).2⟩ := by
          have h1 : (PlanarMap.vertexRotation M₂ v₂
              ((PlanarMap.vertexRotation M₂ v₂)⁻¹ (φ u))).1 = (φ u).1 := by
            simp
          exact Dart.ext _ _ (Prod.ext (M₂.rot_fst _) h1)
        have hstep2 : M₂.facePerm ⟨(v₂, (φ u).1), (φ u).2⟩ =
            M₂.facePerm (M₂.facePerm ⟨(((PlanarMap.vertexRotation M₂ v₂)⁻¹ (φ u)).1, v₂),
              ((PlanarMap.vertexRotation M₂ v₂)⁻¹ (φ u)).2.symm⟩) := by
          congr 1; rw [PlanarMap.facePerm_apply]; exact hrot2.symm
        exact Perm.SameCycle.symm ⟨2, by
          rw [show (2 : ℤ) = 1 + 1 from rfl, zpow_add, zpow_one, Perm.mul_apply]
          exact hstep2.symm⟩
      · rw [hfS_inl_ne ⟨d₁, hd₁⟩ hs]
        have hsf : M₁.SameFace d₁ (M₁.facePerm d₁) := ⟨1, by simp⟩
        by_cases ht : Touch₁ d₁
        · rcases ht with ⟨u, hu⟩
          have hsf' : M₁.SameFace (M₁.facePerm d₁) ⟨(v₁, u.1), u.2⟩ := hsf.symm.trans hu
          rw [hfmap_touch _ u hsf', hfmap_touch _ u hu]
        · have ht' : ¬ Touch₁ (M₁.facePerm d₁) := fun ⟨u, hu⟩ ↦ ht ⟨u, hsf.trans hu⟩
          simp only [fmap, ht, ht', ↓reduceDIte]
          congr 1; apply Subtype.ext; exact Quotient.sound hsf.symm
    · by_cases hs : d₂.snd = v₂
      · let w : G₂.neighborSet v₂ := ⟨d₂.fst, hs ▸ d₂.adj.symm⟩
        have hd₂_eq : (⟨d₂, hd₂⟩ : {d : G₂.Dart // d.fst ≠ v₂}) =
            ⟨⟨(w.1, v₂), w.2.symm⟩, w.2.ne'⟩ :=
          Subtype.ext (Dart.ext _ _ (Prod.ext rfl hs))
        rw [hd₂_eq, hfS_inr_eq w]
        have hsf : M₁.SameFace (M₁.facePerm ⟨(v₁, (φ.symm w).1), (φ.symm w).2⟩)
            ⟨(v₁, (φ.symm w).1), (φ.symm w).2⟩ :=
          Perm.SameCycle.symm ⟨1, by simp⟩
        rw [hfmap_touch _ (φ.symm w) hsf]
        simp only [fmap, Equiv.apply_symm_apply]
      · rw [hfS_inr_ne ⟨d₂, hd₂⟩ hs]
        simp only [fmap]
        congr 1
        exact Quotient.sound (Perm.SameCycle.symm ⟨1, by simp⟩)
  -- Bridge lemma: crossing from `(w, v₂)` into `M₁` traverses the entire `M₁`-face and returns to
  -- `M₂.facePerm² (w, v₂)`.
  have hfS_bridge : ∀ w : G₂.neighborSet v₂,
      let u := φ.symm w
      let d : G₁.Dart := ⟨(v₁, u.1), u.2⟩
      let m := Function.minimalPeriod M₁.facePerm d
      (∀ (j : ℕ) (hj1 : 1 ≤ j) (hjm : j < m) (hf : ((M₁.facePerm ^ j) d).fst ≠ v₁),
        fS.SameCycle (Sum.inr ⟨⟨(w.1, v₂), w.2.symm⟩, w.2.ne'⟩)
          (Sum.inl ⟨(M₁.facePerm ^ j) d, hf⟩)) ∧
      (∀ (hf2 : (M₂.facePerm (M₂.facePerm ⟨(w.1, v₂), w.2.symm⟩)).fst ≠ v₂),
        fS.SameCycle (Sum.inr ⟨⟨(w.1, v₂), w.2.symm⟩, w.2.ne'⟩)
          (Sum.inr ⟨M₂.facePerm (M₂.facePerm ⟨(w.1, v₂), w.2.symm⟩), hf2⟩)) := by
    intro w u d m
    have hm2 : 2 ≤ m := faceSimpleAt_minimalPeriod_ge_two (M := M₁) (d := d)
    obtain ⟨hfst_ne, hsnd_ne, hlast⟩ := faceSimpleAt_intermediate_ne hfs (d := d) rfl
    have hwalk : ∀ (j : ℕ) (hj1 : 1 ≤ j) (hjm : j < m) (hf : ((M₁.facePerm ^ j) d).fst ≠ v₁),
        fS.SameCycle (Sum.inr ⟨⟨(w.1, v₂), w.2.symm⟩, w.2.ne'⟩)
          (Sum.inl ⟨(M₁.facePerm ^ j) d, hf⟩) := by
      intro j
      induction j with
      | zero => intro h0; omega
      | succ k ih =>
        intro _ hkm hf
        by_cases hk0 : k = 0
        · subst hk0
          refine ⟨1, ?_⟩
          rw [zpow_one, hfS_inr_eq w]
          congr 1
        · have ih' := ih (by omega) (by omega) (hfst_ne k (by omega) (by omega))
          refine ih'.trans ⟨1, ?_⟩
          rw [zpow_one, hfS_inl_ne _ (hsnd_ne k (by omega) hkm)]
          congr 1; apply Subtype.ext
          change M₁.facePerm ((M₁.facePerm ^ k) d) = (M₁.facePerm ^ (k + 1)) d
          rw [pow_succ', Perm.mul_apply]
    refine ⟨hwalk, fun hf2 ↦ ?_⟩
    have hmid := hwalk (m - 1) (by omega) (by omega) (hfst_ne (m - 1) (by omega) (by omega))
    let u' := (PlanarMap.vertexRotation M₁ v₁)⁻¹ u
    have hlast' : (M₁.facePerm ^ (m - 1)) d = ⟨(u'.1, v₁), u'.2.symm⟩ := by
      rw [hlast]; apply Dart.ext _ _; exact Prod.ext rfl (PlanarMap.rot_inv_fst M₁ d)
    have hsub : (⟨(M₁.facePerm ^ (m - 1)) d, hfst_ne (m - 1) (by omega) (by omega)⟩ :
        {x : G₁.Dart // x.fst ≠ v₁}) = ⟨⟨(u'.1, v₁), u'.2.symm⟩, u'.2.ne'⟩ := Subtype.ext hlast'
    rw [hsub] at hmid
    refine hmid.trans ⟨1, ?_⟩
    rw [zpow_one, hfS_inl_eq u']
    congr 1; apply Subtype.ext
    change M₂.facePerm ⟨(v₂, (φ u').1), (φ u').2⟩ =
      M₂.facePerm (M₂.facePerm ⟨(w.1, v₂), w.2.symm⟩)
    have hφu' : φ u' = PlanarMap.vertexRotation M₂ v₂ w := by
      have h1 := hsync_apply u'
      have h2 : PlanarMap.vertexRotation M₁ v₁ u' = u := by simp [u']
      rw [h2, Equiv.apply_symm_apply] at h1
      have h3 := congrArg (PlanarMap.vertexRotation M₂ v₂) h1
      simpa using h3.symm
    have hf2_step : M₂.facePerm ⟨(w.1, v₂), w.2.symm⟩ =
        ⟨(v₂, (PlanarMap.vertexRotation M₂ v₂ w).1), (PlanarMap.vertexRotation M₂ v₂ w).2⟩ := by
      rw [PlanarMap.facePerm_apply]
      exact Dart.ext _ _ (Prod.ext (M₂.rot_fst ⟨(v₂, w.1), w.2⟩) rfl)
    rw [hf2_step, hφu']
  -- Same-face `M₂` darts (avoiding tail `v₂`) are `fS.SameCycle`.
  have hfS_sameCycle_inr : ∀ (n : ℕ) (a : G₂.Dart) (ha : a.fst ≠ v₂)
      (hb : ((M₂.facePerm ^ n) a).fst ≠ v₂),
      fS.SameCycle (Sum.inr ⟨a, ha⟩) (Sum.inr ⟨(M₂.facePerm ^ n) a, hb⟩) := by
    intro n
    induction n using Nat.strongRecOn with
    | _ n ih =>
      intro a ha hb
      cases n with
      | zero => exact Perm.SameCycle.refl _ _
      | succ k =>
        by_cases hs : a.snd = v₂
        · cases k with
          | zero =>
            exfalso; apply hb; rw [pow_one, M₂.facePerm_fst]; exact hs
          | succ k' =>
            let w : G₂.neighborSet v₂ := ⟨a.fst, hs ▸ a.adj.symm⟩
            have ha_val : a = ⟨(w.1, v₂), w.2.symm⟩ := Dart.ext _ _ (Prod.ext rfl hs)
            have ha_eq : (⟨a, ha⟩ : {x : G₂.Dart // x.fst ≠ v₂}) =
                ⟨⟨(w.1, v₂), w.2.symm⟩, w.2.ne'⟩ := Subtype.ext ha_val
            have ha2_ne : (M₂.facePerm (M₂.facePerm a)).fst ≠ v₂ := by
              rw [M₂.facePerm_fst]
              intro h
              have h1 : (M₂.facePerm a).fst = v₂ := by rw [M₂.facePerm_fst]; exact hs
              exact (M₂.facePerm a).adj.ne (h1.trans h.symm)
            have hstep : fS.SameCycle (Sum.inr ⟨a, ha⟩)
                (Sum.inr ⟨M₂.facePerm (M₂.facePerm a), ha2_ne⟩) := by
              rw [ha_eq]
              have hbr := (hfS_bridge w).2 (ha_val ▸ ha2_ne)
              have hsub2 : (⟨M₂.facePerm (M₂.facePerm ⟨(w.1, v₂), w.2.symm⟩),
                  ha_val ▸ ha2_ne⟩ : {x : G₂.Dart // x.fst ≠ v₂}) =
                  ⟨M₂.facePerm (M₂.facePerm a), ha2_ne⟩ := by
                apply Subtype.ext
                change M₂.facePerm (M₂.facePerm ⟨(w.1, v₂), w.2.symm⟩) =
                  M₂.facePerm (M₂.facePerm a)
                rw [← ha_val]
              rwa [hsub2] at hbr
            have hpow : (M₂.facePerm ^ (k' + 2)) a =
                (M₂.facePerm ^ k') (M₂.facePerm (M₂.facePerm a)) := by
              rw [pow_add, Perm.mul_apply, pow_two, Perm.mul_apply]
            have hrest := ih k' (by omega) (M₂.facePerm (M₂.facePerm a)) ha2_ne (hpow ▸ hb)
            exact hstep.trans (by
              convert hrest using 2
              exact Subtype.ext hpow)
        · have hstep : fS.SameCycle (Sum.inr ⟨a, ha⟩)
              (Sum.inr ⟨M₂.facePerm a, by rw [M₂.facePerm_fst]; exact hs⟩) :=
            ⟨1, by rw [zpow_one, hfS_inr_ne ⟨a, ha⟩ hs]⟩
          have hpow : (M₂.facePerm ^ (k + 1)) a = (M₂.facePerm ^ k) (M₂.facePerm a) := by
            rw [pow_succ, Perm.mul_apply]
          have hrest := ih k (by omega) (M₂.facePerm a) (by rw [M₂.facePerm_fst]; exact hs)
            (hpow ▸ hb)
          exact hstep.trans (by
            convert hrest using 2
            exact Subtype.ext hpow)
  -- Same-face `M₁` darts in a `v₁`-free face are `fS.SameCycle`.
  have hfS_sameCycle_inl_free : ∀ (n : ℕ) (a : G₁.Dart) (hnt : ¬ Touch₁ a)
      (ha : a.fst ≠ v₁) (hb : ((M₁.facePerm ^ n) a).fst ≠ v₁),
      fS.SameCycle (Sum.inl ⟨a, ha⟩) (Sum.inl ⟨(M₁.facePerm ^ n) a, hb⟩) := by
    intro n
    induction n with
    | zero => intro a _ _ _; exact Perm.SameCycle.refl _ _
    | succ k ih =>
      intro a hnt ha hb
      have hs : a.snd ≠ v₁ := fun heq ↦ by
        have hfa : (M₁.facePerm a).fst = v₁ := by rw [M₁.facePerm_fst]; exact heq
        exact hnt ⟨⟨(M₁.facePerm a).snd, hfa ▸ (M₁.facePerm a).adj⟩,
          ⟨1, by rw [zpow_one]; exact Dart.ext _ _ (Prod.ext hfa rfl)⟩⟩
      have hstep1 : M₁.SameFace a (M₁.facePerm a) := ⟨1, by simp⟩
      have hnt' : ¬ Touch₁ (M₁.facePerm a) := fun ⟨u, hu⟩ ↦ hnt ⟨u, hstep1.trans hu⟩
      have hstep : fS.SameCycle (Sum.inl ⟨a, ha⟩)
          (Sum.inl ⟨M₁.facePerm a, by rw [M₁.facePerm_fst]; exact hs⟩) :=
        ⟨1, by rw [zpow_one, hfS_inl_ne ⟨a, ha⟩ hs]⟩
      have hpow : (M₁.facePerm ^ (k + 1)) a = (M₁.facePerm ^ k) (M₁.facePerm a) := by
        rw [pow_succ, Perm.mul_apply]
      have hrest := ih (M₁.facePerm a) hnt' (by rw [M₁.facePerm_fst]; exact hs) (hpow ▸ hb)
      exact hstep.trans (by convert hrest using 2; exact Subtype.ext hpow)
  -- Pick a non-`v₂`-tail representative of any `M₂`-dart's face
  let pick₂ : G₂.Dart → {d : G₂.Dart // d.fst ≠ v₂} := fun d ↦
    if h : d.fst ≠ v₂ then ⟨d, h⟩
    else ⟨M₂.facePerm d, by
      rw [M₂.facePerm_fst]
      intro hs; exact d.adj.ne ((not_ne_iff.mp h).trans hs.symm)⟩
  have hpick₂_sf : ∀ d : G₂.Dart, M₂.SameFace (pick₂ d).1 d := fun d ↦ by
    dsimp only [pick₂]; split_ifs
    · exact Perm.SameCycle.refl _ _
    · exact Perm.SameCycle.symm ⟨1, by simp⟩
  have hfmap_zpow : ∀ (k : ℤ) (x : _), fmap ((fS ^ k) x) = fmap x := by
    intro k
    induction k using Int.induction_on with
    | zero => intro _; rfl
    | succ n ih =>
      intro x
      rw [show (n : ℤ) + 1 = 1 + n by omega, zpow_add, zpow_one, Perm.mul_apply, hfmap_inv, ih]
    | pred n ih =>
      intro x
      rw [show -(n : ℤ) - 1 = -1 + (-n) by omega, zpow_add, zpow_neg_one, Perm.mul_apply]
      have hinv : ∀ y, fmap (fS⁻¹ y) = fmap y := fun y ↦ by
        have := hfmap_inv (fS⁻¹ y); simpa using this.symm
      rw [hinv, ih]
  let faceEquiv : Quotient (Perm.SameCycle.setoid fS) ≃ Face₁Free ⊕ Face₂ :=
    { toFun := Quotient.lift fmap (fun a b ⟨k, hk⟩ ↦ by rw [← hk, hfmap_zpow])
      invFun := fun s ↦ match s with
        | Sum.inl ⟨q₁, hq₁⟩ =>
          have hd₁ : (Quotient.out q₁).fst ≠ v₁ := fun h ↦
            hq₁ ⟨(Quotient.out q₁).snd, h ▸ (Quotient.out q₁).adj⟩ (by
              have : (⟨(v₁, (Quotient.out q₁).snd), h ▸ (Quotient.out q₁).adj⟩ : G₁.Dart) =
                  Quotient.out q₁ := Dart.ext _ _ (Prod.ext h.symm rfl)
              rw [this, Quotient.out_eq])
          Quotient.mk (Perm.SameCycle.setoid fS) (Sum.inl ⟨Quotient.out q₁, hd₁⟩)
        | Sum.inr q₂ => Quotient.mk (Perm.SameCycle.setoid fS) (Sum.inr (pick₂ (Quotient.out q₂)))
      left_inv := fun q ↦ by
        induction q using Quotient.inductionOn with | _ x =>
        rcases x with d₁ | d₂
        · by_cases ht : Touch₁ d₁.1
          · rcases ht with ⟨u, hu⟩
            change (match fmap (Sum.inl d₁) with
              | Sum.inl ⟨q₁, _⟩ => Quotient.mk (Perm.SameCycle.setoid fS)
                  (Sum.inl ⟨Quotient.out q₁, _⟩)
              | Sum.inr q₂ => Quotient.mk (Perm.SameCycle.setoid fS)
                  (Sum.inr (pick₂ (Quotient.out q₂)))) =
              Quotient.mk (Perm.SameCycle.setoid fS) (Sum.inl d₁)
            rw [hfmap_touch d₁ u hu]
            dsimp only
            apply Quotient.sound
            let w := φ u
            have hdw : (⟨(v₁, (φ.symm w).1), (φ.symm w).2⟩ : G₁.Dart) = ⟨(v₁, u.1), u.2⟩ := by
              simp [w]
            obtain ⟨n, hnm, hn⟩ := sameCycle_exists_lt_minimalPeriod hu.symm
            have hn1 : 1 ≤ n := by
              by_contra h0
              have hn0 : n = 0 := by omega
              subst hn0; simp at hn
              exact d₁.2 (congrArg (fun z : G₁.Dart ↦ z.fst) hn.symm)
            rw [← hdw] at hnm hn
            have hbr := (hfS_bridge w).1 n hn1 hnm (hn ▸ d₁.2)
            have h1 : fS.SameCycle (Sum.inr ⟨⟨(w.1, v₂), w.2.symm⟩, w.2.ne'⟩) (Sum.inl d₁) := by
              convert hbr using 2
              exact Subtype.ext hn.symm
            let q₂w : Face₂ := Quotient.mk (Perm.SameCycle.setoid M₂.facePerm)
              ⟨(w.1, v₂), w.2.symm⟩
            have hqout : M₂.SameFace (Quotient.out q₂w) ⟨(w.1, v₂), w.2.symm⟩ :=
              Quotient.exact (Quotient.out_eq q₂w)
            have hsf2 : M₂.SameFace ⟨(w.1, v₂), w.2.symm⟩ (pick₂ (Quotient.out q₂w)).1 :=
              ((hpick₂_sf (Quotient.out q₂w)).trans hqout).symm
            obtain ⟨r, _, hr⟩ := sameCycle_exists_lt_minimalPeriod hsf2
            have h2 := hfS_sameCycle_inr r ⟨(w.1, v₂), w.2.symm⟩ w.2.ne' (hr ▸ (pick₂ _).2)
            have h2' : fS.SameCycle (Sum.inr ⟨⟨(w.1, v₂), w.2.symm⟩, w.2.ne'⟩)
                (Sum.inr (pick₂ (Quotient.out q₂w))) := by
              convert h2 using 2; exact Subtype.ext hr.symm
            exact h2'.symm.trans h1
          · change (match fmap (Sum.inl d₁) with
              | Sum.inl ⟨q₁, _⟩ => Quotient.mk (Perm.SameCycle.setoid fS)
                  (Sum.inl ⟨Quotient.out q₁, _⟩)
              | Sum.inr q₂ => Quotient.mk (Perm.SameCycle.setoid fS)
                  (Sum.inr (pick₂ (Quotient.out q₂)))) =
              Quotient.mk (Perm.SameCycle.setoid fS) (Sum.inl d₁)
            simp only [fmap, ht, ↓reduceDIte]
            apply Quotient.sound
            let q₁d : Face₁ := Quotient.mk (Perm.SameCycle.setoid M₁.facePerm) d₁.1
            have hqout : M₁.SameFace (Quotient.out q₁d) d₁.1 :=
              Quotient.exact (Quotient.out_eq q₁d)
            obtain ⟨r, _, hr⟩ := sameCycle_exists_lt_minimalPeriod hqout.symm
            have h1 := hfS_sameCycle_inl_free r d₁.1 ht d₁.2 (hr ▸ by
              intro h; exact ht ⟨⟨_, h ▸ (Quotient.out q₁d).adj⟩,
                hqout.symm.trans ⟨0, by
                  rw [zpow_zero, Perm.one_apply]
                  exact Dart.ext _ _ (Prod.ext h rfl)⟩⟩)
            exact (by convert h1 using 2; exact Subtype.ext hr.symm : fS.SameCycle _ _).symm
        · change Quotient.mk (Perm.SameCycle.setoid fS)
            (Sum.inr (pick₂ (Quotient.out
              (Quotient.mk (Perm.SameCycle.setoid M₂.facePerm) d₂.1)))) =
            Quotient.mk (Perm.SameCycle.setoid fS) (Sum.inr d₂)
          apply Quotient.sound
          let q₂d : Face₂ := Quotient.mk (Perm.SameCycle.setoid M₂.facePerm) d₂.1
          have hqout : M₂.SameFace (Quotient.out q₂d) d₂.1 :=
            Quotient.exact (Quotient.out_eq q₂d)
          have hsf2 : M₂.SameFace d₂.1 (pick₂ (Quotient.out q₂d)).1 :=
            ((hpick₂_sf (Quotient.out q₂d)).trans hqout).symm
          obtain ⟨r, _, hr⟩ := sameCycle_exists_lt_minimalPeriod hsf2
          have h2 := hfS_sameCycle_inr r d₂.1 d₂.2 (hr ▸ (pick₂ _).2)
          exact (by convert h2 using 2; exact Subtype.ext hr.symm : fS.SameCycle _ _).symm
      right_inv := fun s ↦ by
        rcases s with ⟨q₁, hq₁⟩ | q₂
        · change fmap (Sum.inl ⟨Quotient.out q₁, _⟩) = Sum.inl ⟨q₁, hq₁⟩
          have hnt : ¬ Touch₁ (Quotient.out q₁) := fun ⟨u, hu⟩ ↦
            hq₁ u ((Quotient.sound hu.symm).trans (Quotient.out_eq q₁))
          simp only [fmap, hnt, ↓reduceDIte]
          congr 1; exact Subtype.ext (Quotient.out_eq q₁)
        · change fmap (Sum.inr (pick₂ (Quotient.out q₂))) = Sum.inr q₂
          simp only [fmap]
          congr 1
          exact (Quotient.sound (hpick₂_sf (Quotient.out q₂))).trans (Quotient.out_eq q₂) }
  -- Count `Face₁ ≃ Face₁Free ⊕ G₁.neighborSet v₁`
  let face1Split : Face₁ ≃ Face₁Free ⊕ G₁.neighborSet v₁ :=
    { toFun := fun q ↦
        if h : ∃ u : G₁.neighborSet v₁, (Quotient.mk _ ⟨(v₁, u.1), u.2⟩ : Face₁) = q then
          Sum.inr (Classical.choose h)
        else Sum.inl ⟨q, fun u hu ↦ h ⟨u, hu⟩⟩
      invFun := fun s ↦ match s with
        | Sum.inl x => x.1
        | Sum.inr u => Quotient.mk _ ⟨(v₁, u.1), u.2⟩
      left_inv := fun q ↦ by
        dsimp only; split_ifs with h
        · exact Classical.choose_spec h
        · rfl
      right_inv := fun s ↦ by
        rcases s with ⟨q, hq⟩ | u
        · have hne' : ¬ ∃ u : G₁.neighborSet v₁,
              (Quotient.mk (Perm.SameCycle.setoid M₁.facePerm) ⟨(v₁, u.1), u.2⟩ : Face₁) = q :=
            fun ⟨u, hu⟩ ↦ hq u hu
          simp only [hne', ↓reduceDIte]
        · have h : ∃ u' : G₁.neighborSet v₁,
              (Quotient.mk (Perm.SameCycle.setoid M₁.facePerm) ⟨(v₁, u'.1), u'.2⟩ : Face₁) =
                Quotient.mk (Perm.SameCycle.setoid M₁.facePerm) ⟨(v₁, u.1), u.2⟩ :=
            ⟨u, rfl⟩
          simp only [h, ↓reduceDIte]
          congr 1
          have hsf : M₁.SameFace ⟨(v₁, (Classical.choose h).1), (Classical.choose h).2⟩
              ⟨(v₁, u.1), u.2⟩ := Quotient.exact (Classical.choose_spec h)
          exact htouch_uniq (Perm.SameCycle.refl _ _) hsf }
  have hF₁_split : Nat.card Face₁Free + k = Nat.card Face₁ := by
    rw [Nat.card_congr face1Split, Nat.card_sum]
  have hF_H : TauCeti.orbitCount (H.dartSymmPerm * rotH) =
      Nat.card Face₁Free + Nat.card Face₂ := by
    rw [TauCeti.orbitCount_mul_comm]
    change TauCeti.orbitCount fH = _
    have hc : TauCeti.orbitCount fH = TauCeti.orbitCount fS :=
      (Equiv.orbitCount_permCongr e fH).symm
    rw [hc, TauCeti.orbitCount_def, Nat.card_congr faceEquiv, Nat.card_sum]
  have hF₁ : TauCeti.orbitCount (G₁.dartSymmPerm * M₁.rot) = Nat.card Face₁ := by
    rw [TauCeti.orbitCount_mul_comm]; exact TauCeti.orbitCount_def _
  have hF₂ : TauCeti.orbitCount (G₂.dartSymmPerm * M₂.rot) = Nat.card Face₂ := by
    rw [TauCeti.orbitCount_mul_comm]; exact TauCeti.orbitCount_def _
  have heul₁ := M₁.euler_eq_two
  have heul₂ := M₂.euler_eq_two
  rw [hF₁] at heul₁
  rw [hF₂] at heul₂
  refine ⟨rotH, hrotH_fst, hsameH, ?_⟩
  change (TauCeti.orbitCount rotH : ℤ) + TauCeti.orbitCount H.dartSymmPerm +
    TauCeti.orbitCount (H.dartSymmPerm * rotH) = (Nat.card H.Dart : ℤ) + 2
  rw [hF_H]
  omega

private lemma faceSimpleAt_completeGraph_fin4 (M : PlanarMap (⊤ : SimpleGraph (Fin 4)))
    (v : Fin 4) : FaceSimpleAt M v := by
  classical
  have hnoiso : ∀ x : Fin 4, ∃ y : Fin 4, (⊤ : SimpleGraph (Fin 4)).Adj x y := fun x ↦ by
    fin_cases x
    · exact ⟨1, by decide⟩
    · exact ⟨0, by decide⟩
    · exact ⟨0, by decide⟩
    · exact ⟨0, by decide⟩
  have hother4 : ∀ a b : Fin 4, ∃ w : Fin 4, w ≠ a ∧ w ≠ b := by decide
  have hV : TauCeti.orbitCount M.rot = 4 := by
    rw [M.orbitCount_rot_eq_card hnoiso]; decide
  have hdart : Fintype.card (⊤ : SimpleGraph (Fin 4)).Dart = 12 := by
    let e : (⊤ : SimpleGraph (Fin 4)).Dart ≃ {p : Fin 4 × Fin 4 // p.1 ≠ p.2} :=
      { toFun := fun d ↦ ⟨(d.fst, d.snd), d.adj⟩
        invFun := fun p ↦ ⟨p.1, p.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [Fintype.card_congr e]; decide
  have hE : TauCeti.orbitCount (⊤ : SimpleGraph (Fin 4)).dartSymmPerm = 6 := by
    have hpm := (⊤ : SimpleGraph (Fin 4)).isPerfectMatching_dartSymmPerm.two_mul_orbitCount
    rw [Nat.card_eq_fintype_card, hdart] at hpm; omega
  have hF : Fintype.card (Quotient (Perm.SameCycle.setoid M.facePerm)) = 4 := by
    have heul := M.euler_eq_two
    rw [hV, hE, Nat.card_eq_fintype_card, hdart, TauCeti.orbitCount_mul_comm] at heul
    change (4 : ℤ) + 6 + (TauCeti.orbitCount M.facePerm : ℤ) = 12 + 2 at heul
    rw [TauCeti.orbitCount_def, Nat.card_eq_fintype_card] at heul
    omega
  have hge3 : ∀ q : Quotient (Perm.SameCycle.setoid M.facePerm),
      3 ≤ (Finset.univ.filter (fun x : (⊤ : SimpleGraph (Fin 4)).Dart ↦
        Quotient.mk (Perm.SameCycle.setoid M.facePerm) x = q)).card := by
    intro q
    induction q using Quotient.inductionOn with | _ d =>
    have h1 : M.facePerm d ≠ d := fun h ↦
      d.adj.ne ((M.facePerm_fst d).symm.trans (congrArg (fun x : (⊤ : SimpleGraph (Fin 4)).Dart ↦
        x.fst) h)).symm
    have h2 : M.facePerm (M.facePerm d) ≠ d := fun h ↦ by
      have hfst : (M.facePerm (M.facePerm d)).fst = d.fst :=
        congrArg (fun x : (⊤ : SimpleGraph (Fin 4)).Dart ↦ x.fst) h
      rw [M.facePerm_fst] at hfst
      have hfd_symm : M.facePerm d = d.symm :=
        Dart.ext _ _ (Prod.ext (M.facePerm_fst d) hfst)
      rw [PlanarMap.facePerm_apply] at hfd_symm
      have hfix : M.rot d.symm = d.symm := hfd_symm
      obtain ⟨w, hw1, hw2⟩ := hother4 d.fst d.snd
      obtain ⟨k, hk⟩ := M.sameCycle_of_fst_eq d.symm ⟨(d.snd, w), hw2.symm⟩ rfl
      have hfix_inv : M.rot⁻¹ d.symm = d.symm := M.rot.injective (by simpa using hfix.symm)
      have hpow : ∀ m : ℤ, (M.rot ^ m) d.symm = d.symm := fun m ↦
        Int.induction_on m rfl
          (fun _ ih ↦ by rw [zpow_add_one, Perm.mul_apply, hfix, ih])
          (fun _ ih ↦ by rw [zpow_sub_one, Perm.mul_apply, hfix_inv, ih])
      have heq := (hpow k).symm.trans hk
      exact hw1 (congrArg (fun x : (⊤ : SimpleGraph (Fin 4)).Dart ↦ x.snd) heq).symm
    have h12 : M.facePerm (M.facePerm d) ≠ M.facePerm d := fun h ↦ h1 (M.facePerm.injective h)
    have hsub : ({d, M.facePerm d, M.facePerm (M.facePerm d)} :
        Finset (⊤ : SimpleGraph (Fin 4)).Dart) ⊆
        Finset.univ.filter (fun x ↦ Quotient.mk (Perm.SameCycle.setoid M.facePerm) x =
          Quotient.mk _ d) := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rcases hx with rfl | rfl | rfl
      · rfl
      · exact Quotient.sound (Perm.SameCycle.symm ⟨1, by simp⟩)
      · exact Quotient.sound (Perm.SameCycle.symm ⟨2, by
          rw [show (2 : ℤ) = 1 + 1 from rfl, zpow_add, zpow_one, Perm.mul_apply]⟩)
    have hcard3 : ({d, M.facePerm d, M.facePerm (M.facePerm d)} :
        Finset (⊤ : SimpleGraph (Fin 4)).Dart).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp only [Finset.mem_singleton]
        exact h12.symm
      · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨h1.symm, h2.symm⟩
    exact hcard3 ▸ Finset.card_le_card hsub
  have heq3 : ∀ q : Quotient (Perm.SameCycle.setoid M.facePerm),
      (Finset.univ.filter (fun x : (⊤ : SimpleGraph (Fin 4)).Dart ↦
        Quotient.mk (Perm.SameCycle.setoid M.facePerm) x = q)).card = 3 := by
    have hsum : ∑ q : Quotient (Perm.SameCycle.setoid M.facePerm),
        (Finset.univ.filter (fun x : (⊤ : SimpleGraph (Fin 4)).Dart ↦
          Quotient.mk (Perm.SameCycle.setoid M.facePerm) x = q)).card = 12 := by
      rw [← hdart]
      simpa using Finset.sum_card_fiberwise_eq_card_filter
        (Finset.univ : Finset (⊤ : SimpleGraph (Fin 4)).Dart) Finset.univ
        (Quotient.mk (Perm.SameCycle.setoid M.facePerm))
    intro q
    by_contra hne3
    have hgt : 3 < (Finset.univ.filter (fun x : (⊤ : SimpleGraph (Fin 4)).Dart ↦
        Quotient.mk (Perm.SameCycle.setoid M.facePerm) x = q)).card :=
      lt_of_le_of_ne (hge3 q) (Ne.symm hne3)
    have hsum_gt : 12 < ∑ q' : Quotient (Perm.SameCycle.setoid M.facePerm),
        (Finset.univ.filter (fun x : (⊤ : SimpleGraph (Fin 4)).Dart ↦
          Quotient.mk (Perm.SameCycle.setoid M.facePerm) x = q')).card := by
      calc 12 = ∑ _q' : Quotient (Perm.SameCycle.setoid M.facePerm), 3 := by
            simp [hF]
        _ < ∑ q' : Quotient (Perm.SameCycle.setoid M.facePerm),
            (Finset.univ.filter (fun x : (⊤ : SimpleGraph (Fin 4)).Dart ↦
              Quotient.mk (Perm.SameCycle.setoid M.facePerm) x = q')).card :=
          Finset.sum_lt_sum (fun q' _ ↦ hge3 q') ⟨q, Finset.mem_univ q, hgt⟩
    omega
  intro d₁ d₂ hd₁ hd₂ hsf
  have hper3 : Function.minimalPeriod M.facePerm d₁ = 3 := by
    let m := Function.minimalPeriod M.facePerm d₁
    have hm_pos : 0 < m :=
      Function.minimalPeriod_pos_of_mem_periodicPts (perm_mem_periodicPts M.facePerm d₁)
    have hcard_orb := heq3 (Quotient.mk _ d₁)
    have hinj : Finset.card (Finset.image (fun j : Fin m ↦ (M.facePerm ^ (j : ℕ)) d₁)
        Finset.univ) = m := by
      rw [Finset.card_image_of_injective]
      · simp
      · intro a b hab
        ext
        have h1 : M.facePerm^[a.1] d₁ = M.facePerm^[b.1] d₁ := hab
        have hnodup := Function.iterate_injOn_Iio_minimalPeriod (f := M.facePerm) (x := d₁)
        exact hnodup a.2 b.2 h1
    have hsub : Finset.image (fun j : Fin m ↦ (M.facePerm ^ (j : ℕ)) d₁) Finset.univ ⊆
        Finset.univ.filter (fun x ↦ Quotient.mk (Perm.SameCycle.setoid M.facePerm) x =
          Quotient.mk _ d₁) := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨j, _, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact Quotient.sound ⟨-(j : ℤ), by rw [zpow_neg, zpow_natCast]; simp⟩
    have hm_le : m ≤ 3 := by
      have := Finset.card_le_card hsub; omega
    have hm_ge2 : 2 ≤ m := faceSimpleAt_minimalPeriod_ge_two (M := M) (d := d₁)
    have hne2 : m ≠ 2 := by
      intro hm2
      have h2 : (M.facePerm ^ 2) d₁ = d₁ := by
        change M.facePerm^[2] d₁ = d₁; rw [← hm2]; exact Function.iterate_minimalPeriod
      rw [pow_two, Perm.mul_apply] at h2
      have hfst : (M.facePerm (M.facePerm d₁)).fst = d₁.fst := congrArg (fun x ↦ x.fst) h2
      rw [M.facePerm_fst] at hfst
      have hfix : M.rot d₁.symm = d₁.symm := by
        rw [← PlanarMap.facePerm_apply]; exact Dart.ext _ _ (Prod.ext (M.facePerm_fst d₁) hfst)
      obtain ⟨w, hw1, hw2⟩ := hother4 d₁.fst d₁.snd
      obtain ⟨k, hk⟩ := M.sameCycle_of_fst_eq d₁.symm ⟨(d₁.snd, w), hw2.symm⟩ rfl
      have hfix_inv : M.rot⁻¹ d₁.symm = d₁.symm := M.rot.injective (by simpa using hfix.symm)
      have hpow : ∀ r : ℤ, (M.rot ^ r) d₁.symm = d₁.symm := fun r ↦
        Int.induction_on r rfl
          (fun _ ih ↦ by rw [zpow_add_one, Perm.mul_apply, hfix, ih])
          (fun _ ih ↦ by rw [zpow_sub_one, Perm.mul_apply, hfix_inv, ih])
      exact hw1 (congrArg (fun x ↦ x.snd) ((hpow k).symm.trans hk)).symm
    omega
  obtain ⟨j, hj, hjd⟩ := sameCycle_exists_lt_minimalPeriod hsf
  rw [hper3] at hj
  interval_cases j
  · simpa using hjd
  · exfalso
    rw [pow_one] at hjd
    have := congrArg (fun x : (⊤ : SimpleGraph (Fin 4)).Dart ↦ x.fst) hjd
    rw [M.facePerm_fst, hd₂] at this
    exact d₁.adj.ne (hd₁.trans this.symm)
  · exfalso
    have hf3 : M.facePerm d₂ = d₁ := by
      rw [← hjd, ← Perm.mul_apply, ← pow_succ']
      change M.facePerm^[3] d₁ = d₁
      rw [← hper3]; exact Function.iterate_minimalPeriod
    have := congrArg (fun x : (⊤ : SimpleGraph (Fin 4)).Dart ↦ x.fst) hf3
    rw [M.facePerm_fst, hd₁] at this
    exact d₂.adj.ne (hd₂.trans this.symm)

/-- **Joint non-vacuity witness for `joinPlanarMap`**: joining two copies of `K₄` (`M` and
`M.mirror`, obtained from `exists_planarMap_completeGraph_fin4`) at vertex `0` via `Equiv.refl`
satisfies all hypotheses of `joinPlanarMap` (including `FaceSimpleAt M 0`) and produces a
combinatorial planar map on the 6-vertex, 9-edge triangular prism `K₄ # K₄`. -/
theorem exists_joinPlanarMap_k4_k4 :
    Nonempty (PlanarMap (joinGraph (⊤ : SimpleGraph (Fin 4)) (⊤ : SimpleGraph (Fin 4))
      0 0 (Equiv.refl _))) := by
  obtain ⟨M⟩ := exists_planarMap_completeGraph_fin4
  have hne : ((⊤ : SimpleGraph (Fin 4)).neighborSet 0).Nonempty := ⟨1, by decide⟩
  have hsync : (Equiv.refl _).permCongr (PlanarMap.vertexRotation M 0) =
      (PlanarMap.vertexRotation (PlanarMap.mirror M) 0)⁻¹ := by
    rw [PlanarMap.vertexRotation_mirror, inv_inv]
    ext x; rfl
  exact ⟨joinPlanarMap M (PlanarMap.mirror M) hne (Equiv.refl _) hsync
    (faceSimpleAt_completeGraph_fin4 M 0)⟩

end PlanarJoin

end Papers.arxiv_2310_20632
