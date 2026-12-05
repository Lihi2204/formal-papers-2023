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

public import PaperLib.Combinatorics.StructuralDecomposition.ThomassenPlanarMap
import TauCeti.Algebra.GroupAction.OrbitRelQuotient

/-!
# Synchronized Planarity: Pipes, Rotation Systems, and SimplifyMatching

Formalizes the **Synchronized Planarity** problem (`main.tex:253-262`), its combinatorial planar
embedding semantics (`main.tex:204-205`), and the `SimplifyMatching` reduction equivalences
summarized in Section 2 (`main.tex:299-304`) and Section 5.2 (`main.tex:699-708`) of Fink and
Rutter, *"Constrained Planarity in Practice -- Engineering the Synchronized Planarity Algorithm"*
(`arXiv:2310.20632`):

1. **General genus-zero rotation systems** (`main.tex:204-205`): `PlanarRotationSystem`,
   `vertexRotation`, mirroring (`mirror`), and equivalence with `SimpleGraph.PlanarMap` on
   connected dart-bearing graphs.
2. **Pipes and Synchronized Planarity** (`main.tex:253-262`): `Pipe G` pairing distinct vertices
   with an incident-edge bijection, `RespectsPipe`, `SyncPlanInstance`, and `IsSynchronizedPlanar`.
3. **`SimplifyMatching` equivalences** (`main.tex:299-304`):
   - pipe-free (reduced) instance equivalence (`main.tex:313`, `main.tex:318`),
   - unconditional removal of degree-`≤ 2` pipes,
   - unconstrained-endpoint pipe removal (`main.tex:301`),
   - short-circuiting a pipe pair across a trivial parallel (`main.tex:302`),
   - removing a self-matching parallel pipe (`main.tex:303`).

## Main definitions

- `Papers.arxiv_2310_20632.PlanarRotationSystem`: combinatorial genus-zero rotation system on a
  (possibly disconnected) simple graph.
- `Papers.arxiv_2310_20632.Pipe`: a pipe `(v₁, v₂, φ)` between distinct vertices of `G`.
- `Papers.arxiv_2310_20632.SyncPlanInstance`, `Papers.arxiv_2310_20632.IsSynchronizedPlanar`:
  Synchronized Planarity instances and yes-instances.
- `Papers.arxiv_2310_20632.shortCircuitPipe`: composed pipe across a parallel.

## Main results

- `Papers.arxiv_2310_20632.PlanarRotationSystem.respectsPipe_symm`,
  `Papers.arxiv_2310_20632.PlanarRotationSystem.respectsPipe_mirror`,
  `Papers.arxiv_2310_20632.PlanarRotationSystem.respectsPipe_of_card_le_two`.
- `Papers.arxiv_2310_20632.isSynchronizedPlanar_empty_pipes_iff`,
  `Papers.arxiv_2310_20632.isSynchronizedPlanar_removePipe_of_deg_le_two`,
  `Papers.arxiv_2310_20632.isSynchronizedPlanar_removePipe_of_free`,
  `Papers.arxiv_2310_20632.PlanarRotationSystem.respectsPipe_shortCircuit`,
  `Papers.arxiv_2310_20632.isSynchronizedPlanar_removePipe_of_selfParallel`.
-/

public section

namespace Papers.arxiv_2310_20632

open Equiv SimpleGraph

/-! ### 1. General Genus-Zero Rotation Systems and Vertex Rotations (`main.tex:204-205`) -/

section RotationSystems

/-- A combinatorial **genus-zero (planar) rotation system** on a (possibly disconnected) simple
graph `G`: a vertex-rotation permutation `rot` of `G.Dart` whose cycles are the vertex stars and
whose Euler characteristic on the dart-bearing components equals `2 * C`, where `C` is the number
of monodromy orbits of `⟨rot, G.dartSymmPerm⟩`. -/
@[ext]
structure PlanarRotationSystem {V : Type*} (G : SimpleGraph V) where
  /-- Cyclic vertex-rotation permutation on `G.Dart`. -/
  rot : Perm G.Dart
  /-- Applying `rot` preserves the tail vertex of every dart. -/
  rot_fst : ∀ d : G.Dart, (rot d).fst = d.fst
  /-- All darts leaving the same vertex lie in a single cycle of `rot`. -/
  sameCycle_of_fst_eq : ∀ d₁ d₂ : G.Dart, d₁.fst = d₂.fst → rot.SameCycle d₁ d₂
  /-- Componentwise Euler formula `V_dart - E + F = 2 * C`. -/
  genus_zero :
    (TauCeti.orbitCount rot : ℤ) + TauCeti.orbitCount G.dartSymmPerm +
      TauCeti.orbitCount (G.dartSymmPerm * rot) =
      (Nat.card G.Dart : ℤ) +
        2 * (Nat.card (MulAction.orbitRel.Quotient
          (Subgroup.closure ({rot, G.dartSymmPerm} : Set (Perm G.Dart))) G.Dart) : ℤ)

namespace PlanarRotationSystem

variable {V : Type*} {G : SimpleGraph V}

/-- Inverse rotation also preserves dart tails. -/
theorem rot_inv_fst (M : PlanarRotationSystem G) (d : G.Dart) : (M.rot⁻¹ d).fst = d.fst := by
  have h := M.rot_fst (M.rot⁻¹ d)
  simpa using h.symm

/-- Cyclic permutation of incident neighbors around a single vertex `v` (`main.tex:204`). -/
def vertexRotation (M : PlanarRotationSystem G) (v : V) : Perm (G.neighborSet v) where
  toFun w := ⟨(M.rot ⟨(v, w.1), w.2⟩).snd, by
    have h := (M.rot ⟨(v, w.1), w.2⟩).adj
    rwa [M.rot_fst] at h⟩
  invFun w := ⟨(M.rot⁻¹ ⟨(v, w.1), w.2⟩).snd, by
    have h := (M.rot⁻¹ ⟨(v, w.1), w.2⟩).adj
    rwa [M.rot_inv_fst] at h⟩
  left_inv w := by
    apply Subtype.ext
    have hdart : (⟨(v, (M.rot ⟨(v, w.1), w.2⟩).snd), by
        have h := (M.rot ⟨(v, w.1), w.2⟩).adj
        rwa [M.rot_fst] at h⟩ : G.Dart) = M.rot ⟨(v, w.1), w.2⟩ :=
      Dart.ext _ _ (Prod.ext (M.rot_fst ⟨(v, w.1), w.2⟩).symm rfl)
    dsimp only
    rw [hdart]
    simp
  right_inv w := by
    apply Subtype.ext
    have hdart : (⟨(v, (M.rot⁻¹ ⟨(v, w.1), w.2⟩).snd), by
        have h := (M.rot⁻¹ ⟨(v, w.1), w.2⟩).adj
        rwa [M.rot_inv_fst] at h⟩ : G.Dart) = M.rot⁻¹ ⟨(v, w.1), w.2⟩ :=
      Dart.ext _ _ (Prod.ext (M.rot_inv_fst ⟨(v, w.1), w.2⟩).symm rfl)
    dsimp only
    rw [hdart]
    simp

/-- The vertex rotation at `v` acts as a single cycle on `G.neighborSet v`. -/
theorem vertexRotation_sameCycle (M : PlanarRotationSystem G) (v : V)
    (a b : G.neighborSet v) : (M.vertexRotation v).SameCycle a b := by
  obtain ⟨k, hk⟩ := M.sameCycle_of_fst_eq ⟨(v, a.1), a.2⟩ ⟨(v, b.1), b.2⟩ rfl
  refine ⟨k, ?_⟩
  have hpow : ∀ (m : ℤ) (x : G.neighborSet v),
      (⟨(v, ((M.vertexRotation v ^ m) x).1), ((M.vertexRotation v ^ m) x).2⟩ : G.Dart) =
        (M.rot ^ m) ⟨(v, x.1), x.2⟩ := by
    intro m
    refine Int.induction_on m (fun _ ↦ rfl) ?_ ?_
    · intro n ih x
      rw [zpow_add_one, zpow_add_one, Perm.mul_apply, Perm.mul_apply]
      have h1 : (⟨(v, (M.vertexRotation v x).1), (M.vertexRotation v x).2⟩ : G.Dart) =
          M.rot ⟨(v, x.1), x.2⟩ := Dart.ext _ _ (Prod.ext (M.rot_fst ⟨(v, x.1), x.2⟩).symm rfl)
      rw [ih, h1]
    · intro n ih x
      rw [zpow_sub_one, zpow_sub_one, Perm.mul_apply, Perm.mul_apply]
      have h1 : (⟨(v, ((M.vertexRotation v)⁻¹ x).1), ((M.vertexRotation v)⁻¹ x).2⟩ : G.Dart) =
          M.rot⁻¹ ⟨(v, x.1), x.2⟩ :=
        Dart.ext _ _ (Prod.ext (M.rot_inv_fst ⟨(v, x.1), x.2⟩).symm rfl)
      rw [ih, h1]
  have h1 := hpow k a
  rw [hk] at h1
  exact Subtype.ext (congrArg (fun d : G.Dart ↦ d.snd) h1)

private lemma orbitCount_inv {X : Type*} (σ : Perm X) :
    TauCeti.orbitCount σ⁻¹ = TauCeti.orbitCount σ := by
  rw [TauCeti.orbitCount_def, TauCeti.orbitCount_def]
  have hsc : ∀ x y : X, σ⁻¹.SameCycle x y ↔ σ.SameCycle x y := fun x y ↦
    ⟨fun ⟨k, hk⟩ ↦ ⟨-k, by rw [zpow_neg, ← inv_zpow]; exact hk⟩,
     fun ⟨k, hk⟩ ↦ ⟨-k, by rw [inv_zpow, zpow_neg, inv_inv]; exact hk⟩⟩
  let e : Quotient (Perm.SameCycle.setoid σ⁻¹) ≃ Quotient (Perm.SameCycle.setoid σ) :=
    { toFun := Quotient.lift (Quotient.mk _) (fun _ _ h ↦ Quotient.sound ((hsc _ _).mp h))
      invFun := Quotient.lift (Quotient.mk _) (fun _ _ h ↦ Quotient.sound ((hsc _ _).mpr h))
      left_inv := fun q ↦ Quotient.inductionOn q fun _ ↦ rfl
      right_inv := fun q ↦ Quotient.inductionOn q fun _ ↦ rfl }
  exact Nat.card_congr e

/-- Mirroring (reversing) every vertex rotation preserves genus zero. -/
def mirror (M : PlanarRotationSystem G) : PlanarRotationSystem G where
  rot := M.rot⁻¹
  rot_fst := M.rot_inv_fst
  sameCycle_of_fst_eq d₁ d₂ h := by
    obtain ⟨k, hk⟩ := M.sameCycle_of_fst_eq d₁ d₂ h
    exact ⟨-k, by rw [inv_zpow, zpow_neg, inv_inv]; exact hk⟩
  genus_zero := by
    have hrot_inv : TauCeti.orbitCount M.rot⁻¹ = TauCeti.orbitCount M.rot := orbitCount_inv M.rot
    have hface_inv : TauCeti.orbitCount (G.dartSymmPerm * M.rot⁻¹) =
        TauCeti.orbitCount (G.dartSymmPerm * M.rot) := by
      have hsymm_inv : G.dartSymmPerm⁻¹ = G.dartSymmPerm :=
        inv_eq_iff_mul_eq_one.mpr (Equiv.ext fun d ↦ G.involutive_dartSymmPerm d)
      have h1 : (G.dartSymmPerm * M.rot⁻¹)⁻¹ = M.rot * G.dartSymmPerm := by
        rw [mul_inv_rev, inv_inv, hsymm_inv]
      rw [← orbitCount_inv (G.dartSymmPerm * M.rot⁻¹), h1, TauCeti.orbitCount_mul_comm]
    have hsub : Subgroup.closure ({M.rot⁻¹, G.dartSymmPerm} : Set (Perm G.Dart)) =
        Subgroup.closure ({M.rot, G.dartSymmPerm} : Set (Perm G.Dart)) := by
      apply le_antisymm
      · rw [Subgroup.closure_le]
        rintro g (rfl | rfl)
        · exact inv_mem (Subgroup.subset_closure (Set.mem_insert _ _))
        · exact Subgroup.subset_closure (Set.mem_insert_of_mem _ rfl)
      · rw [Subgroup.closure_le]
        rintro g (rfl | rfl)
        · have : M.rot = (M.rot⁻¹)⁻¹ := (inv_inv M.rot).symm
          rw [this]
          exact inv_mem (Subgroup.subset_closure (Set.mem_insert _ _))
        · exact Subgroup.subset_closure (Set.mem_insert_of_mem _ rfl)
    rw [hrot_inv, hface_inv, hsub]
    exact M.genus_zero

/-- Mirroring inverts the vertex rotation at every vertex. -/
theorem vertexRotation_mirror (M : PlanarRotationSystem G) (v : V) :
    M.mirror.vertexRotation v = (M.vertexRotation v)⁻¹ := by
  ext w; rfl

end PlanarRotationSystem

private lemma isPretransitive_monodromy_of_connected {V : Type*} {G : SimpleGraph V}
    (hconn : G.Connected) (rot : Perm G.Dart)
    (hsame : ∀ d₁ d₂ : G.Dart, d₁.fst = d₂.fst → rot.SameCycle d₁ d₂) :
    MulAction.IsPretransitive
      (Subgroup.closure ({rot, G.dartSymmPerm} : Set (Perm G.Dart))) G.Dart := by
  let H := Subgroup.closure ({rot, G.dartSymmPerm} : Set (Perm G.Dart))
  have hrot : rot ∈ H := Subgroup.subset_closure (Set.mem_insert _ _)
  have hsymm : G.dartSymmPerm ∈ H := Subgroup.subset_closure (Set.mem_insert_of_mem _ rfl)
  have hwalk : ∀ {u v : V} (p : G.Walk u v) (d₁ d₂ : G.Dart),
      d₁.fst = u → d₂.fst = v → ∃ g : H, g • d₁ = d₂ := by
    intro u v p
    induction p with
    | nil =>
      intro d₁ d₂ h₁ h₂
      obtain ⟨k, hk⟩ := hsame d₁ d₂ (h₁.trans h₂.symm)
      exact ⟨⟨rot ^ k, zpow_mem hrot k⟩, hk⟩
    | @cons a b c hab q ih =>
      intro d₁ d₂ h₁ h₂
      obtain ⟨k, hk⟩ := hsame d₁ ⟨(a, b), hab⟩ h₁
      obtain ⟨g₂, hg₂⟩ := ih ⟨(b, a), hab.symm⟩ d₂ rfl h₂
      refine ⟨g₂ * ⟨G.dartSymmPerm, hsymm⟩ * ⟨rot ^ k, zpow_mem hrot k⟩, ?_⟩
      change g₂.1 (G.dartSymmPerm ((rot ^ k) d₁)) = d₂
      rw [hk]; exact hg₂
  refine ⟨fun d₁ d₂ ↦ ?_⟩
  obtain ⟨p⟩ := hconn.preconnected d₁.fst d₂.fst
  exact hwalk p d₁ d₂ rfl rfl

/-- Every `SimpleGraph.PlanarMap` on a connected graph with at least one dart yields a
`PlanarRotationSystem`. -/
def PlanarMap.toPlanarRotationSystem {V : Type*} {G : SimpleGraph V}
    (M : PlanarMap G) (hconn : G.Connected) (hd : Nonempty G.Dart) :
    PlanarRotationSystem G where
  rot := M.rot
  rot_fst := M.rot_fst
  sameCycle_of_fst_eq := M.sameCycle_of_fst_eq
  genus_zero := by
    have horb : Nat.card (MulAction.orbitRel.Quotient
        (Subgroup.closure ({M.rot, G.dartSymmPerm} : Set (Perm G.Dart))) G.Dart) = 1 :=
      @TauCeti.MulAction.card_orbitRelQuotient_eq_one
        (Subgroup.closure ({M.rot, G.dartSymmPerm} : Set (Perm G.Dart))) G.Dart _ _ hd
        (isPretransitive_monodromy_of_connected hconn M.rot M.sameCycle_of_fst_eq)
    rw [horb]
    simpa using M.euler_eq_two

/-- Conversely, every `PlanarRotationSystem` on a connected graph with at least one dart yields a
`SimpleGraph.PlanarMap`. -/
def PlanarRotationSystem.toPlanarMap {V : Type*} {G : SimpleGraph V}
    (M : PlanarRotationSystem G) (hconn : G.Connected) (hd : Nonempty G.Dart) :
    PlanarMap G where
  rot := M.rot
  rot_fst := M.rot_fst
  sameCycle_of_fst_eq := M.sameCycle_of_fst_eq
  euler_eq_two := by
    have horb : Nat.card (MulAction.orbitRel.Quotient
        (Subgroup.closure ({M.rot, G.dartSymmPerm} : Set (Perm G.Dart))) G.Dart) = 1 :=
      @TauCeti.MulAction.card_orbitRelQuotient_eq_one
        (Subgroup.closure ({M.rot, G.dartSymmPerm} : Set (Perm G.Dart))) G.Dart _ _ hd
        (isPretransitive_monodromy_of_connected hconn M.rot M.sameCycle_of_fst_eq)
    have hg := M.genus_zero
    rw [horb] at hg
    simpa using hg

/-- Inverse rotation on a `PlanarMap` preserves dart tails. -/
theorem PlanarMap.rot_inv_fst {V : Type*} {G : SimpleGraph V} (M : PlanarMap G) (d : G.Dart) :
    (M.rot⁻¹ d).fst = d.fst := by
  have h := M.rot_fst (M.rot⁻¹ d); simpa using h.symm

/-- Vertex rotation induced by a `SimpleGraph.PlanarMap` at vertex `v`. -/
@[expose] def PlanarMap.vertexRotation {V : Type*} {G : SimpleGraph V} (M : PlanarMap G) (v : V) :
    Perm (G.neighborSet v) where
  toFun w := ⟨(M.rot ⟨(v, w.1), w.2⟩).snd, by
    have h := (M.rot ⟨(v, w.1), w.2⟩).adj
    rwa [M.rot_fst] at h⟩
  invFun w := ⟨(M.rot⁻¹ ⟨(v, w.1), w.2⟩).snd, by
    have h := (M.rot⁻¹ ⟨(v, w.1), w.2⟩).adj
    rwa [PlanarMap.rot_inv_fst M] at h⟩
  left_inv w := by
    apply Subtype.ext
    have hdart : (⟨(v, (M.rot ⟨(v, w.1), w.2⟩).snd), by
        have h := (M.rot ⟨(v, w.1), w.2⟩).adj
        rwa [M.rot_fst] at h⟩ : G.Dart) = M.rot ⟨(v, w.1), w.2⟩ :=
      Dart.ext _ _ (Prod.ext (M.rot_fst ⟨(v, w.1), w.2⟩).symm rfl)
    dsimp only
    rw [hdart]
    simp
  right_inv w := by
    apply Subtype.ext
    have hdart : (⟨(v, (M.rot⁻¹ ⟨(v, w.1), w.2⟩).snd), by
        have h := (M.rot⁻¹ ⟨(v, w.1), w.2⟩).adj
        rwa [PlanarMap.rot_inv_fst M] at h⟩ : G.Dart) = M.rot⁻¹ ⟨(v, w.1), w.2⟩ :=
      Dart.ext _ _ (Prod.ext (PlanarMap.rot_inv_fst M ⟨(v, w.1), w.2⟩).symm rfl)
    dsimp only
    rw [hdart]
    simp

/-- Mirroring a `SimpleGraph.PlanarMap` reverses every vertex rotation and preserves Euler
characteristic `2`. -/
def PlanarMap.mirror {V : Type*} {G : SimpleGraph V} (M : PlanarMap G) : PlanarMap G where
  rot := M.rot⁻¹
  rot_fst := PlanarMap.rot_inv_fst M
  sameCycle_of_fst_eq d₁ d₂ h := by
    obtain ⟨k, hk⟩ := M.sameCycle_of_fst_eq d₁ d₂ h
    exact ⟨-k, by rw [inv_zpow, zpow_neg, inv_inv]; exact hk⟩
  euler_eq_two := by
    have hrot_inv : TauCeti.orbitCount M.rot⁻¹ = TauCeti.orbitCount M.rot :=
      PlanarRotationSystem.orbitCount_inv M.rot
    have hface_inv : TauCeti.orbitCount (G.dartSymmPerm * M.rot⁻¹) =
        TauCeti.orbitCount (G.dartSymmPerm * M.rot) := by
      have hsymm_inv : G.dartSymmPerm⁻¹ = G.dartSymmPerm :=
        inv_eq_iff_mul_eq_one.mpr (Equiv.ext fun d ↦ G.involutive_dartSymmPerm d)
      have h1 : (G.dartSymmPerm * M.rot⁻¹)⁻¹ = M.rot * G.dartSymmPerm := by
        rw [mul_inv_rev, inv_inv, hsymm_inv]
      rw [← PlanarRotationSystem.orbitCount_inv (G.dartSymmPerm * M.rot⁻¹), h1,
        TauCeti.orbitCount_mul_comm]
    rw [hrot_inv, hface_inv]
    exact M.euler_eq_two

/-- Mirroring a `PlanarMap` inverts `vertexRotation` at every vertex. -/
theorem PlanarMap.vertexRotation_mirror {V : Type*} {G : SimpleGraph V} (M : PlanarMap G) (v : V) :
    PlanarMap.vertexRotation (PlanarMap.mirror M) v = (PlanarMap.vertexRotation M v)⁻¹ := by
  ext w; rfl

end RotationSystems

/-! ### 2. Pipes, Synchronized Planarity, and `SimplifyMatching` (`main.tex:253-304`) -/

section SyncPlanCore

/-- A **pipe** (`main.tex:259`) in a simple graph `G` pairs two distinct vertices `v₁ ≠ v₂` with a
bijection `bij` between their incident edges (identified with `G.neighborSet`). -/
@[ext]
structure Pipe {V : Type*} (G : SimpleGraph V) where
  /-- First endpoint of the pipe. -/
  v₁ : V
  /-- Second endpoint of the pipe. -/
  v₂ : V
  /-- The two endpoints are distinct. -/
  ne : v₁ ≠ v₂
  /-- Bijection between edges incident to `v₁` and edges incident to `v₂`. -/
  bij : G.neighborSet v₁ ≃ G.neighborSet v₂

/-- Reversing the orientation of a pipe swaps its endpoints and inverts its bijection. -/
def Pipe.symm {V : Type*} {G : SimpleGraph V} (p : Pipe G) : Pipe G where
  v₁ := p.v₂
  v₂ := p.v₁
  ne := p.ne.symm
  bij := p.bij.symm

/-- A genus-zero rotation system `M` **respects a pipe** `p` (`main.tex:255`, `main.tex:261`) when
the cyclic order around `p.v₁` lines up with the reverse cyclic order around `p.v₂` under `p.bij`:
`p.bij ∘ σ_{v₁} ∘ p.bij⁻¹ = σ_{v₂}⁻¹`. -/
@[expose] def PlanarRotationSystem.RespectsPipe {V : Type*} {G : SimpleGraph V}
    (M : PlanarRotationSystem G) (p : Pipe G) : Prop :=
  p.bij.permCongr (M.vertexRotation p.v₁) = (M.vertexRotation p.v₂)⁻¹

/-- Reversing a pipe yields an equivalent synchronization constraint. -/
theorem PlanarRotationSystem.respectsPipe_symm {V : Type*} {G : SimpleGraph V}
    (M : PlanarRotationSystem G) (p : Pipe G) :
    M.RespectsPipe p.symm ↔ M.RespectsPipe p := by
  unfold RespectsPipe Pipe.symm
  dsimp only
  constructor <;> intro h
  · have h1 := congrArg (fun σ ↦ p.bij.permCongr σ⁻¹) h
    have h2 : p.bij.permCongr (p.bij.symm.permCongr (M.vertexRotation p.v₂))⁻¹ =
        (M.vertexRotation p.v₂)⁻¹ := by
      have hinv : (p.bij.symm.permCongr (M.vertexRotation p.v₂))⁻¹ =
          p.bij.symm.permCongr (M.vertexRotation p.v₂)⁻¹ :=
        (map_inv p.bij.symm.permCongrHom _).symm
      rw [hinv]
      ext x; simp [Equiv.permCongr_apply]
    have h3 : p.bij.permCongr ((M.vertexRotation p.v₁)⁻¹)⁻¹ =
        p.bij.permCongr (M.vertexRotation p.v₁) := by simp
    rw [h2, h3] at h1
    exact h1.symm
  · have h1 := congrArg (fun σ ↦ p.bij.symm.permCongr σ⁻¹) h
    have h2 : p.bij.symm.permCongr (p.bij.permCongr (M.vertexRotation p.v₁))⁻¹ =
        (M.vertexRotation p.v₁)⁻¹ := by
      have hinv : (p.bij.permCongr (M.vertexRotation p.v₁))⁻¹ =
          p.bij.permCongr (M.vertexRotation p.v₁)⁻¹ :=
        (map_inv p.bij.permCongrHom _).symm
      rw [hinv]
      ext x; simp [Equiv.permCongr_apply]
    have h3 : p.bij.symm.permCongr ((M.vertexRotation p.v₂)⁻¹)⁻¹ =
        p.bij.symm.permCongr (M.vertexRotation p.v₂) := by simp
    rw [h2, h3] at h1
    exact h1.symm

/-- Mirroring a planar rotation system preserves all pipe constraints. -/
theorem PlanarRotationSystem.respectsPipe_mirror {V : Type*} {G : SimpleGraph V}
    (M : PlanarRotationSystem G) (p : Pipe G) :
    M.mirror.RespectsPipe p ↔ M.RespectsPipe p := by
  unfold RespectsPipe
  rw [vertexRotation_mirror, vertexRotation_mirror, inv_inv]
  have hinv : p.bij.permCongr (M.vertexRotation p.v₁)⁻¹ =
      (p.bij.permCongr (M.vertexRotation p.v₁))⁻¹ :=
    map_inv p.bij.permCongrHom (M.vertexRotation p.v₁)
  rw [hinv]
  exact ⟨fun h ↦ by rw [← inv_inv (p.bij.permCongr _), h], fun h ↦ by rw [h, inv_inv]⟩

private lemma singleCycle_eq_of_card_le_two {α : Type*} [Finite α]
    (hcard : Nat.card α ≤ 2) {σ τ : Perm α}
    (hσ : ∀ a b : α, σ.SameCycle a b) (hτ : ∀ a b : α, τ.SameCycle a b) : σ = τ := by
  classical
  let _ : Fintype α := Fintype.ofFinite α
  rw [Nat.card_eq_fintype_card] at hcard
  ext x
  by_cases h1 : Fintype.card α ≤ 1
  · exact Fintype.card_le_one_iff.mp h1 (σ x) (τ x)
  · have h2 : Fintype.card α = 2 := by omega
    obtain ⟨y, hy⟩ := Fintype.exists_ne_of_one_lt_card (by omega) x
    have hall : ∀ z : α, z = x ∨ z = y := by
      intro z
      by_contra hne
      push Not at hne
      have h3 : ({x, y, z} : Finset α).card ≤ Fintype.card α := Finset.card_le_univ _
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton] at h3
      · omega
      · simp [hne.2.symm]
      · simp [hy.symm, hne.1.symm]
    have hσx : σ x = y := by
      rcases hall (σ x) with hfix | hxy
      · exfalso
        have hfix_inv : σ⁻¹ x = x := σ.injective (by simpa using hfix.symm)
        obtain ⟨k, hk⟩ := hσ x y
        have hpow : ∀ m : ℤ, (σ ^ m) x = x := fun m ↦
          Int.induction_on m rfl
            (fun _ ih ↦ by rw [zpow_add_one, Perm.mul_apply, hfix, ih])
            (fun _ ih ↦ by rw [zpow_sub_one, Perm.mul_apply, hfix_inv, ih])
        exact hy ((hpow k).symm.trans hk).symm
      · exact hxy
    have hτx : τ x = y := by
      rcases hall (τ x) with hfix | hxy
      · exfalso
        have hfix_inv : τ⁻¹ x = x := τ.injective (by simpa using hfix.symm)
        obtain ⟨k, hk⟩ := hτ x y
        have hpow : ∀ m : ℤ, (τ ^ m) x = x := fun m ↦
          Int.induction_on m rfl
            (fun _ ih ↦ by rw [zpow_add_one, Perm.mul_apply, hfix, ih])
            (fun _ ih ↦ by rw [zpow_sub_one, Perm.mul_apply, hfix_inv, ih])
        exact hy ((hpow k).symm.trans hk).symm
      · exact hxy
    rw [hσx, hτx]

/-- Every genus-zero rotation system automatically respects any pipe of degree at most `2`. -/
theorem PlanarRotationSystem.respectsPipe_of_card_le_two {V : Type*} [Finite V]
    {G : SimpleGraph V} (M : PlanarRotationSystem G) (p : Pipe G)
    (hdeg : Nat.card (G.neighborSet p.v₁) ≤ 2) : M.RespectsPipe p := by
  have hcard2 : Nat.card (G.neighborSet p.v₂) ≤ 2 := by
    rwa [← Nat.card_congr p.bij]
  have hsc1 : ∀ a b : G.neighborSet p.v₂,
      (p.bij.permCongr (M.vertexRotation p.v₁)).SameCycle a b := by
    intro a b
    obtain ⟨k, hk⟩ := M.vertexRotation_sameCycle p.v₁ (p.bij.symm a) (p.bij.symm b)
    refine ⟨k, ?_⟩
    change (p.bij.permCongrHom (M.vertexRotation p.v₁) ^ k) a = b
    rw [← map_zpow p.bij.permCongrHom]
    change (p.bij.permCongr (M.vertexRotation p.v₁ ^ k)) a = b
    rw [Equiv.permCongr_apply, hk, Equiv.apply_symm_apply]
  have hsc2 : ∀ a b : G.neighborSet p.v₂, (M.vertexRotation p.v₂)⁻¹.SameCycle a b := by
    intro a b
    obtain ⟨k, hk⟩ := M.vertexRotation_sameCycle p.v₂ a b
    exact ⟨-k, by rw [inv_zpow, zpow_neg, inv_inv]; exact hk⟩
  exact singleCycle_eq_of_card_le_two hcard2 hsc1 hsc2

/-- A **Synchronized Planarity instance** (`main.tex:258-262`): a simple graph `G` together with a
set of vertex-disjoint pipes synchronizing pairs of vertices. -/
@[ext]
structure SyncPlanInstance (V : Type*) where
  /-- The underlying simple graph. -/
  graph : SimpleGraph V
  /-- Set of pipes synchronizing pairs of distinct vertices. -/
  pipes : Set (Pipe graph)
  /-- Every vertex belongs to at most one pipe (`main.tex:259`). -/
  disjoint_endpoints : ∀ p ∈ pipes, ∀ q ∈ pipes,
    (p.v₁ = q.v₁ ∨ p.v₁ = q.v₂ ∨ p.v₂ = q.v₁ ∨ p.v₂ = q.v₂) → p = q

/-- Removing a single pipe `p` from a Synchronized Planarity instance. -/
@[expose] def SyncPlanInstance.removePipe {V : Type*} (I : SyncPlanInstance V) (p : Pipe I.graph) :
    SyncPlanInstance V where
  graph := I.graph
  pipes := I.pipes \ {p}
  disjoint_endpoints q₁ hq₁ q₂ hq₂ h := I.disjoint_endpoints q₁ hq₁.1 q₂ hq₂.1 h

/-- **Problem Synchronized Planarity** (`main.tex:258-262`): does `I` admit a genus-zero rotation
system respecting every pipe in `I.pipes`? -/
@[expose] def IsSynchronizedPlanar {V : Type*} (I : SyncPlanInstance V) : Prop :=
  ∃ M : PlanarRotationSystem I.graph, ∀ p ∈ I.pipes, M.RespectsPipe p

/-- **Pipe-free (reduced) instance characterization** (`main.tex:313`, `main.tex:318`): an instance
with no pipes is synchronized-planar if and only if its underlying graph admits a genus-zero
rotation system. -/
theorem isSynchronizedPlanar_empty_pipes_iff {V : Type*} (G : SimpleGraph V) :
    IsSynchronizedPlanar ⟨G, ∅, fun _ hp ↦ hp.elim⟩ ↔ Nonempty (PlanarRotationSystem G) := by
  constructor
  · rintro ⟨M, _⟩; exact ⟨M⟩
  · rintro ⟨M⟩; exact ⟨M, fun _ hp ↦ hp.elim⟩

/-- Adding pipes can only restrict solutions (monotonicity under pipe removal). -/
theorem IsSynchronizedPlanar.removePipe {V : Type*} {I : SyncPlanInstance V}
    (h : IsSynchronizedPlanar I) (p : Pipe I.graph) :
    IsSynchronizedPlanar (I.removePipe p) := by
  rcases h with ⟨M, hM⟩
  exact ⟨M, fun q hq ↦ hM q hq.1⟩

/-- **`SimplifyMatching` for degree-`≤ 2` pipes**: removing any pipe whose endpoints have degree at
most `2` preserves Synchronized Planarity unconditionally. -/
theorem isSynchronizedPlanar_removePipe_of_deg_le_two {V : Type*} [Finite V]
    (I : SyncPlanInstance V) {p : Pipe I.graph}
    (hdeg : Nat.card (I.graph.neighborSet p.v₁) ≤ 2) :
    IsSynchronizedPlanar I ↔ IsSynchronizedPlanar (I.removePipe p) := by
  refine ⟨fun h ↦ h.removePipe p, ?_⟩
  rintro ⟨M, hM⟩
  refine ⟨M, fun q hq ↦ ?_⟩
  by_cases hqp : q = p
  · subst hqp; exact M.respectsPipe_of_card_le_two q hdeg
  · exact hM q ⟨hq, hqp⟩

/-- **`SimplifyMatching` (free-endpoint removal, `main.tex:301`)**: if whenever `I.removePipe p`
admits a solution `M`, the free endpoint `p.v₁` can be re-embedded to any cyclic order without
disturbing `p.v₂` or the remaining pipes, then removing `p` preserves Synchronized Planarity. -/
theorem isSynchronizedPlanar_removePipe_of_free {V : Type*} (I : SyncPlanInstance V)
    {p : Pipe I.graph}
    (hfree : ∀ M : PlanarRotationSystem I.graph,
      (∀ q ∈ I.pipes \ {p}, M.RespectsPipe q) →
      ∀ σ : Perm (I.graph.neighborSet p.v₁),
        (∀ a b, σ.SameCycle a b) →
        ∃ M' : PlanarRotationSystem I.graph,
          M'.vertexRotation p.v₁ = σ ∧
          M'.vertexRotation p.v₂ = M.vertexRotation p.v₂ ∧
          ∀ q ∈ I.pipes \ {p}, M'.RespectsPipe q) :
    IsSynchronizedPlanar I ↔ IsSynchronizedPlanar (I.removePipe p) := by
  refine ⟨fun h ↦ h.removePipe p, ?_⟩
  rintro ⟨M, hM⟩
  change ∀ q ∈ I.pipes \ {p}, M.RespectsPipe q at hM
  let M₀ : PlanarRotationSystem I.graph := M
  let σ : Perm (I.graph.neighborSet p.v₁) := p.bij.symm.permCongr (M₀.vertexRotation p.v₂)⁻¹
  have hsc : ∀ a b : I.graph.neighborSet p.v₁, σ.SameCycle a b := by
    intro a b
    obtain ⟨k, hk⟩ := M₀.vertexRotation_sameCycle p.v₂ (p.bij a) (p.bij b)
    refine ⟨-k, ?_⟩
    change (p.bij.symm.permCongrHom (M₀.vertexRotation p.v₂)⁻¹ ^ (-k)) a = b
    rw [← map_zpow p.bij.symm.permCongrHom]
    change (p.bij.symm.permCongr ((M₀.vertexRotation p.v₂)⁻¹ ^ (-k))) a = b
    rw [Equiv.permCongr_apply, inv_zpow, zpow_neg, inv_inv, Equiv.symm_symm, hk,
      Equiv.symm_apply_apply]
  obtain ⟨M', h1, h2, hrest⟩ := hfree M₀ hM σ hsc
  refine ⟨M', fun q hq ↦ ?_⟩
  by_cases hqp : q = p
  · subst hqp
    unfold PlanarRotationSystem.RespectsPipe
    rw [h1, h2]
    ext x
    simp [σ, Equiv.permCongr_apply]
  · exact hrest q ⟨hq, hqp⟩

/-- **Short-circuited pipe** (`main.tex:302`): given pipes `p₁ = (u, w₁, φ₁)` and
`p₂ = (w₂, v, φ₂)` across poles `w₁, w₂` linked by parallel correspondence `ψ`, the composed pipe
pairs `u` directly with `v` via `φ₂ ∘ ψ ∘ φ₁`. -/
def shortCircuitPipe {V : Type*} {G : SimpleGraph V} (p₁ p₂ : Pipe G) (hne : p₁.v₁ ≠ p₂.v₂)
    (ψ : G.neighborSet p₁.v₂ ≃ G.neighborSet p₂.v₁) : Pipe G where
  v₁ := p₁.v₁
  v₂ := p₂.v₂
  ne := hne
  bij := (p₁.bij.trans ψ).trans p₂.bij

/-- **`SimplifyMatching` (short-circuiting across a parallel, `main.tex:302`)**: across poles
`w₁, w₂` of a parallel whose planar rotations satisfy `ψ.permCongr σ_{w₁} = σ_{w₂}⁻¹`, respecting
both `p₁ = (u, w₁, φ₁)` and `p₂ = (w₂, v, φ₂)` implies respecting the short-circuited pipe
`(u, v, φ₂ ∘ ψ ∘ φ₁)`. -/
theorem PlanarRotationSystem.respectsPipe_shortCircuit {V : Type*} {G : SimpleGraph V}
    (M : PlanarRotationSystem G) {p₁ p₂ : Pipe G} (hne : p₁.v₁ ≠ p₂.v₂)
    (ψ : G.neighborSet p₁.v₂ ≃ G.neighborSet p₂.v₁)
    (hpar : ψ.permCongr (M.vertexRotation p₁.v₂) = (M.vertexRotation p₂.v₁)⁻¹)
    (h1 : M.RespectsPipe p₁) (h2 : M.RespectsPipe p₂) :
    M.RespectsPipe (shortCircuitPipe p₁ p₂ hne ψ) := by
  unfold RespectsPipe at h1 h2 ⊢
  unfold shortCircuitPipe
  dsimp only
  have hcomp : ((p₁.bij.trans ψ).trans p₂.bij).permCongr (M.vertexRotation p₁.v₁) =
      p₂.bij.permCongr (ψ.permCongr (p₁.bij.permCongr (M.vertexRotation p₁.v₁))) := by
    ext x; simp [Equiv.permCongr_apply]
  have hinv : ψ.permCongr (M.vertexRotation p₁.v₂)⁻¹ =
      (ψ.permCongr (M.vertexRotation p₁.v₂))⁻¹ :=
    map_inv ψ.permCongrHom (M.vertexRotation p₁.v₂)
  rw [hcomp, h1, hinv, hpar, inv_inv, h2]

/-- **`SimplifyMatching` (self-matching parallel pipe removal, `main.tex:303`)**: if every planar
rotation system satisfying `I.removePipe p` already satisfies `p` (e.g. `p` matches the two poles
of the same parallel), then removing `p` preserves Synchronized Planarity. -/
theorem isSynchronizedPlanar_removePipe_of_selfParallel {V : Type*} (I : SyncPlanInstance V)
    {p : Pipe I.graph}
    (hself : ∀ M : PlanarRotationSystem I.graph,
      (∀ q ∈ I.pipes \ {p}, M.RespectsPipe q) → M.RespectsPipe p) :
    IsSynchronizedPlanar I ↔ IsSynchronizedPlanar (I.removePipe p) := by
  refine ⟨fun h ↦ h.removePipe p, ?_⟩
  rintro ⟨M, hM⟩
  refine ⟨M, fun q hq ↦ ?_⟩
  by_cases hqp : q = p
  · subst hqp; exact hself M hM
  · exact hM q ⟨hq, hqp⟩

end SyncPlanCore

end Papers.arxiv_2310_20632
