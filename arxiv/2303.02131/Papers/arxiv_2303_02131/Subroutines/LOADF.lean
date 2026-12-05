module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kaiwen Gui, Alexander M. Dalzell,
   Alessandro Achille, Martin Suchara, Frederic T. Chong, "Spacetime-Efficient Low-Depth Quantum
   State Preparation with Applications", arXiv:2303.02131, https://arxiv.org/abs/2303.02131,
   DOI: https://doi.org/10.22331/q-2024-02-15-1257. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_02131.DiscreteSynthesis.Ops
public import Papers.arxiv_2303_02131.Subroutines.LOADFExact

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Appendix A.3 & A.6: Approximate Controlled-`LOADF` over `{H, S, T, CNOT}` (Figs. 7, 10)

This module formalizes the discrete `{H, S, T, CNOT}` controlled-`LOADF` subroutine
`cloadfApproxCircuit` using `synthOpsToControlledCircuit` in parallel across `2^(m + r)` blocks,
proving:
- Depth `56 * m + 2 * r + 4 + 60 * L`,
- Spacetime allocation `≤ 12 * m * 2^r + (540 + 240 * L) * 2^(m + r)`,
- Exact action on `(B_0, S_0)` controlled on `F_0`, with full dirty-qubit preservation on
  `B_1` and `S_1`, and exact adjoint uncomputation via `synthOpsAdjoint`.
-/

public section

namespace Papers.arxiv_2303_02131

open Cslib.Quantum Matrix Real
open scoped Finset

/-! ### Approximate Controlled-`LOADF` over `{H, S, T, CNOT}` -/

/-- Total qubits of approximate controlled-`LOADF` (`m` address bits, `2^r` output pairs):
`3 * 2^r` `CopySwap` blocks (`F`, `B`, `S`) plus `2^(m+r)` clean scratch qubits `C`. -/
@[expose] def loadfApproxQubits (m r : ℕ) : ℕ :=
  3 * 2 ^ r * copySwapQubits m + 2 ^ (m + r)

theorem loadfApproxQubits_le (m r : ℕ) : loadfApproxQubits m r ≤ 7 * 2 ^ (m + r) := by
  have h1 : copySwapQubits m ≤ 2 * 2 ^ m := by
    simp only [copySwapQubits_eq]; have := Nat.two_pow_pos m; omega
  calc loadfApproxQubits m r
      ≤ 3 * 2 ^ r * (2 * 2 ^ m) + 2 ^ (m + r) := Nat.add_le_add_right (Nat.mul_le_mul_left _ h1) _
    _ = 7 * 2 ^ (m + r) := by rw [Nat.pow_add]; ring

/-- Block embedding of `CopySwap` block `b : Fin (3 * 2^r)` into `loadfApproxQubits m r`:
`b < 2^r` = `F`-block, `2^r ≤ b < 2*2^r` = `B`-block, `2*2^r ≤ b < 3*2^r` = `S`-block. -/
@[expose] def laBlockEmb (m r : ℕ) (b : Fin (3 * 2 ^ r)) :
    Fin (copySwapQubits m) ↪ Fin (loadfApproxQubits m r) where
  toFun w := ⟨b.val * copySwapQubits m + w.val, by
    have hb : b.val + 1 ≤ 3 * 2 ^ r := b.isLt
    have hmul : (b.val + 1) * copySwapQubits m ≤ 3 * 2 ^ r * copySwapQubits m :=
      Nat.mul_le_mul_right _ hb
    rw [Nat.add_mul, one_mul] at hmul
    simp only [loadfApproxQubits]
    have h0 : 0 ≤ 2 ^ (m + r) := Nat.zero_le _
    have := w.isLt; omega⟩
  inj' w₁ w₂ h := Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)

theorem laBlockEmb_disjoint (m r : ℕ) (b₁ b₂ : Fin (3 * 2 ^ r)) (hne : b₁ ≠ b₂) :
    Disjoint (Finset.univ.map (laBlockEmb m r b₁)) (Finset.univ.map (laBlockEmb m r b₂)) := by
  rw [Finset.disjoint_left]
  intro w h1 h2
  rcases Finset.mem_map.mp h1 with ⟨w₁, _, rfl⟩
  rcases Finset.mem_map.mp h2 with ⟨w₂, _, hEq⟩
  have hv : b₁.val * copySwapQubits m + w₁.val = b₂.val * copySwapQubits m + w₂.val :=
    (congrArg Fin.val hEq).symm
  have hw1 : w₁.val < copySwapQubits m := w₁.isLt
  have hw2 : w₂.val < copySwapQubits m := w₂.isLt
  have h1' : (b₁.val * copySwapQubits m + w₁.val) / copySwapQubits m = b₁.val :=
    Nat.div_eq_of_lt_le (by omega) (by rw [Nat.add_mul, one_mul]; omega)
  have h2' : (b₂.val * copySwapQubits m + w₂.val) / copySwapQubits m = b₂.val :=
    Nat.div_eq_of_lt_le (by omega) (by rw [Nat.add_mul, one_mul]; omega)
  rw [hv] at h1'
  exact hne (Fin.ext (by omega))

/-- Input address wire `u : Fin m` of approximate controlled-`LOADF`. -/
@[expose] def laDWire (m r : ℕ) (u : Fin m) : Fin (loadfApproxQubits m r) :=
  laBlockEmb m r ⟨0, by have := Nat.two_pow_pos r; omega⟩
    (csAddrWire m u ⟨0, Nat.two_pow_pos _⟩)

/-- Flag wire `(k, p)` of approximate controlled-`LOADF`. -/
@[expose] def laFTarg (m r : ℕ) (k : Fin (2 ^ r)) (p : Fin (2 ^ m)) :
    Fin (loadfApproxQubits m r) :=
  laBlockEmb m r ⟨k.val, by have := k.isLt; omega⟩ (csTargWire m p)

/-- Target wire `(k, p)` of approximate controlled-`LOADF` (`p = 0` is clean output `B_0(k)`). -/
@[expose] def laBTarg (m r : ℕ) (k : Fin (2 ^ r)) (p : Fin (2 ^ m)) :
    Fin (loadfApproxQubits m r) :=
  laBlockEmb m r ⟨2 ^ r + k.val, by have := k.isLt; omega⟩ (csTargWire m p)

/-- Synthesis ancilla wire `(k, p)` of approximate controlled-`LOADF`. -/
@[expose] def laSTarg (m r : ℕ) (k : Fin (2 ^ r)) (p : Fin (2 ^ m)) :
    Fin (loadfApproxQubits m r) :=
  laBlockEmb m r ⟨2 * 2 ^ r + k.val, by have := k.isLt; omega⟩ (csTargWire m p)

/-- Clean scratch wire `C(k, p)` of approximate controlled-`LOADF`. -/
@[expose] def laCWire (m r : ℕ) (k : Fin (2 ^ r)) (p : Fin (2 ^ m)) :
    Fin (loadfApproxQubits m r) :=
  ⟨3 * 2 ^ r * copySwapQubits m + (pairIdx m r p k).val, by
    have := (pairIdx m r p k).isLt; simp only [loadfApproxQubits]; omega⟩

private def laCopyEmb (m r : ℕ) (u : Fin m) :
    Fin (2 ^ (r + 1)) ↪ Fin (loadfApproxQubits m r) where
  toFun j := laBlockEmb m r ⟨j.val, lt_of_lt_of_le j.isLt (by rw [Nat.pow_succ]; omega)⟩
    (csAddrWire m u ⟨0, Nat.two_pow_pos _⟩)
  inj' j₁ j₂ h := Fin.ext (by
    have hv : j₁.val * copySwapQubits m + (csAddrWire m u ⟨0, Nat.two_pow_pos _⟩).val =
        j₂.val * copySwapQubits m + (csAddrWire m u ⟨0, Nat.two_pow_pos _⟩).val :=
      congrArg Fin.val h
    have hpos : 0 < copySwapQubits m := by
      simp only [copySwapQubits_eq]; have := Nat.two_pow_pos m; omega
    exact Nat.eq_of_mul_eq_mul_right hpos (by omega))

private theorem laCopyEmb_disjoint (m r : ℕ) (u₁ u₂ : Fin m) (hne : u₁ ≠ u₂) :
    Disjoint (Finset.univ.map (laCopyEmb m r u₁)) (Finset.univ.map (laCopyEmb m r u₂)) := by
  rw [Finset.disjoint_left]
  intro w h1 h2
  rcases Finset.mem_map.mp h1 with ⟨j₁, _, rfl⟩
  rcases Finset.mem_map.mp h2 with ⟨j₂, _, hEq⟩
  let b₁ : Fin (3 * 2 ^ r) := ⟨j₁.val, lt_of_lt_of_le j₁.isLt (by rw [Nat.pow_succ]; omega)⟩
  let b₂ : Fin (3 * 2 ^ r) := ⟨j₂.val, lt_of_lt_of_le j₂.isLt (by rw [Nat.pow_succ]; omega)⟩
  have hbj : b₁ = b₂ := by
    by_contra hne_b
    exact Finset.disjoint_left.mp (laBlockEmb_disjoint m r b₁ b₂ hne_b)
      (Finset.mem_map.mpr ⟨_, Finset.mem_univ _, rfl⟩)
      (Finset.mem_map.mpr ⟨_, Finset.mem_univ _, hEq⟩)
  have hblk_inj {a b : Fin (3 * 2 ^ r)} {x y : Fin (copySwapQubits m)}
      (hab : a = b) (he : laBlockEmb m r a x = laBlockEmb m r b y) : x = y := by
    subst hab; exact (laBlockEmb m r a).injective he
  have hw := hblk_inj hbj.symm hEq
  exact hne (csAddrWire_inj m hw).1.symm

private def laBSAddrEmb (m r : ℕ) (idx : Fin (m * 2 ^ r)) :
    Fin 2 ↪ Fin (loadfApproxQubits m r) where
  toFun j :=
    let u : Fin m := ⟨idx.val / 2 ^ r, Nat.div_lt_of_lt_mul
      (lt_of_lt_of_le idx.isLt (by rw [mul_comm]))⟩
    let k : Fin (2 ^ r) := ⟨idx.val % 2 ^ r, Nat.mod_lt _ (Nat.two_pow_pos r)⟩
    if j.val = 0 then
      laBlockEmb m r ⟨2 ^ r + k.val, by have := k.isLt; omega⟩
        (csAddrWire m u ⟨0, Nat.two_pow_pos _⟩)
    else
      laBlockEmb m r ⟨2 * 2 ^ r + k.val, by have := k.isLt; omega⟩
        (csAddrWire m u ⟨0, Nat.two_pow_pos _⟩)
  inj' j₁ j₂ h := by
    have hmod := Nat.mod_lt idx.val (Nat.two_pow_pos r)
    have hne : (⟨2 ^ r + idx.val % 2 ^ r, by omega⟩ : Fin (3 * 2 ^ r)) ≠
      ⟨2 * 2 ^ r + idx.val % 2 ^ r, by omega⟩ := by
      intro hc; have := congrArg Fin.val hc; dsimp at this; omega
    fin_cases j₁ <;> fin_cases j₂
    · rfl
    · exfalso; dsimp only at h
      exact Finset.disjoint_left.mp (laBlockEmb_disjoint m r _ _ hne)
        (Finset.mem_map.mpr ⟨_, Finset.mem_univ _, rfl⟩)
        (Finset.mem_map.mpr ⟨_, Finset.mem_univ _, h.symm⟩)
    · exfalso; dsimp only at h
      exact Finset.disjoint_left.mp (laBlockEmb_disjoint m r _ _ hne)
        (Finset.mem_map.mpr ⟨_, Finset.mem_univ _, rfl⟩)
        (Finset.mem_map.mpr ⟨_, Finset.mem_univ _, h⟩)
    · rfl

private theorem laBSAddrEmb_disjoint (m r : ℕ) (i₁ i₂ : Fin (m * 2 ^ r)) (hne : i₁ ≠ i₂) :
    Disjoint (Finset.univ.map (laBSAddrEmb m r i₁)) (Finset.univ.map (laBSAddrEmb m r i₂)) := by
  rw [Finset.disjoint_left]
  intro w h1 h2
  rcases Finset.mem_map.mp h1 with ⟨j₁, _, rfl⟩
  rcases Finset.mem_map.mp h2 with ⟨j₂, _, hEq⟩
  have hmod1 := Nat.mod_lt i₁.val (Nat.two_pow_pos r)
  have hmod2 := Nat.mod_lt i₂.val (Nat.two_pow_pos r)
  have hblock (b₁ b₂ : Fin (3 * 2 ^ r)) (u₁ u₂ : Fin m)
      (he : laBlockEmb m r b₁ (csAddrWire m u₁ ⟨0, Nat.two_pow_pos _⟩) =
        laBlockEmb m r b₂ (csAddrWire m u₂ ⟨0, Nat.two_pow_pos _⟩)) :
      b₁.val = b₂.val ∧ u₁.val = u₂.val := by
    have hb : b₁ = b₂ := by
      by_contra hne_b
      exact Finset.disjoint_left.mp (laBlockEmb_disjoint m r b₁ b₂ hne_b)
        (Finset.mem_map.mpr ⟨_, Finset.mem_univ _, rfl⟩)
        (Finset.mem_map.mpr ⟨_, Finset.mem_univ _, he.symm⟩)
    subst hb
    have hu := (csAddrWire_inj m ((laBlockEmb m r b₁).injective he)).1
    exact ⟨rfl, congrArg Fin.val hu⟩
  fin_cases j₁ <;> fin_cases j₂
  · have ⟨hk, hu⟩ := hblock _ _ _ _ hEq.symm
    dsimp only at hk hu
    exact hne (Fin.ext (by
      have h1 := Nat.div_add_mod i₁.val (2 ^ r); have h2 := Nat.div_add_mod i₂.val (2 ^ r)
      rw [hu] at h1; omega))
  · have ⟨hk, _⟩ := hblock _ _ _ _ hEq.symm; dsimp at hk; omega
  · have ⟨hk, _⟩ := hblock _ _ _ _ hEq.symm; dsimp at hk; omega
  · have ⟨hk, hu⟩ := hblock _ _ _ _ hEq.symm
    dsimp only at hk hu
    exact hne (Fin.ext (by
      have h1 := Nat.div_add_mod i₁.val (2 ^ r); have h2 := Nat.div_add_mod i₂.val (2 ^ r)
      rw [hu] at h1; omega))

private def laQuadEmb (m r : ℕ) (idx : Fin (2 ^ (m + r))) :
    Fin 4 ↪ Fin (loadfApproxQubits m r) where
  toFun j := match j with
    | ⟨0, _⟩ => laFTarg m r (pairK m r idx) (pairP m r idx)
    | ⟨1, _⟩ => laBTarg m r (pairK m r idx) (pairP m r idx)
    | ⟨2, _⟩ => laSTarg m r (pairK m r idx) (pairP m r idx)
    | ⟨3, _⟩ => laCWire m r (pairK m r idx) (pairP m r idx)
  inj' j₁ j₂ h := by
    have hlt_blk (b : Fin (3 * 2 ^ r)) (w : Fin (copySwapQubits m)) :
        (laBlockEmb m r b w).val < 3 * 2 ^ r * copySwapQubits m := by
      have hb : b.val + 1 ≤ 3 * 2 ^ r := b.isLt
      have hmul : (b.val + 1) * copySwapQubits m ≤ 3 * 2 ^ r * copySwapQubits m :=
        Nat.mul_le_mul_right _ hb
      rw [Nat.add_mul, one_mul] at hmul
      change b.val * copySwapQubits m + w.val < 3 * 2 ^ r * copySwapQubits m
      have := w.isLt; omega
    have hge_c (k : Fin (2 ^ r)) (p : Fin (2 ^ m)) :
        3 * 2 ^ r * copySwapQubits m ≤ (laCWire m r k p).val := by
      simp only [laCWire]; omega
    have hne_blk (b₁ b₂ : Fin (3 * 2 ^ r)) (hb : b₁ ≠ b₂) (p : Fin (2 ^ m)) :
        laBlockEmb m r b₁ (csTargWire m p) ≠ laBlockEmb m r b₂ (csTargWire m p) := fun he =>
      Finset.disjoint_left.mp (laBlockEmb_disjoint m r b₁ b₂ hb)
        (Finset.mem_map.mpr ⟨_, Finset.mem_univ _, rfl⟩)
        (Finset.mem_map.mpr ⟨_, Finset.mem_univ _, he.symm⟩)
    have hmod := (pairK m r idx).isLt
    fin_cases j₁ <;> fin_cases j₂
    all_goals first
      | rfl
      | (exfalso; dsimp only [laFTarg, laBTarg, laSTarg] at h
         first
           | exact hne_blk _ _ (fun hc => by have := congrArg Fin.val hc; dsimp at this; omega) _ h
           | (have hv := congrArg Fin.val h
              have h2 := hge_c (pairK m r idx) (pairP m r idx)
              first
                | (have h1 := hlt_blk ⟨(pairK m r idx).val, by omega⟩
                     (csTargWire m (pairP m r idx)); omega)
                | (have h1 := hlt_blk ⟨2 ^ r + (pairK m r idx).val, by omega⟩
                     (csTargWire m (pairP m r idx)); omega)
                | (have h1 := hlt_blk ⟨2 * 2 ^ r + (pairK m r idx).val, by omega⟩
                     (csTargWire m (pairP m r idx)); omega)))

private theorem laQuadEmb_disjoint (m r : ℕ) (i₁ i₂ : Fin (2 ^ (m + r))) (hne : i₁ ≠ i₂) :
    Disjoint (Finset.univ.map (laQuadEmb m r i₁)) (Finset.univ.map (laQuadEmb m r i₂)) := by
  rw [Finset.disjoint_left]
  intro w h1 h2
  rcases Finset.mem_map.mp h1 with ⟨j₁, _, rfl⟩
  rcases Finset.mem_map.mp h2 with ⟨j₂, _, hEq⟩
  have hmod1 := (pairK m r i₁).isLt
  have hmod2 := (pairK m r i₂).isLt
  have hlt_blk (b : Fin (3 * 2 ^ r)) (v : Fin (copySwapQubits m)) :
      (laBlockEmb m r b v).val < 3 * 2 ^ r * copySwapQubits m := by
    have hb : b.val + 1 ≤ 3 * 2 ^ r := b.isLt
    have hmul : (b.val + 1) * copySwapQubits m ≤ 3 * 2 ^ r * copySwapQubits m :=
      Nat.mul_le_mul_right _ hb
    rw [Nat.add_mul, one_mul] at hmul
    change b.val * copySwapQubits m + v.val < 3 * 2 ^ r * copySwapQubits m
    have := v.isLt; omega
  have hge_c (k : Fin (2 ^ r)) (p : Fin (2 ^ m)) :
      3 * 2 ^ r * copySwapQubits m ≤ (laCWire m r k p).val := by
    simp only [laCWire]; omega
  have hblock (b₁ b₂ : Fin (3 * 2 ^ r)) (p₁ p₂ : Fin (2 ^ m))
      (he : laBlockEmb m r b₁ (csTargWire m p₁) = laBlockEmb m r b₂ (csTargWire m p₂)) :
      b₁.val = b₂.val ∧ p₁.val = p₂.val := by
    have hb : b₁ = b₂ := by
      by_contra hne_b
      exact Finset.disjoint_left.mp (laBlockEmb_disjoint m r b₁ b₂ hne_b)
        (Finset.mem_map.mpr ⟨_, Finset.mem_univ _, rfl⟩)
        (Finset.mem_map.mpr ⟨_, Finset.mem_univ _, he.symm⟩)
    subst hb
    have hp := (laBlockEmb m r b₁).injective he
    have hpv := congrArg Fin.val hp
    simp only [csTargWire_val] at hpv
    exact ⟨rfl, by omega⟩
  fin_cases j₁ <;> fin_cases j₂
  all_goals simp only [laQuadEmb, Function.Embedding.coeFn_mk, laFTarg, laBTarg, laSTarg] at hEq
  all_goals first
    | (have ⟨hk, hp⟩ := hblock _ _ _ _ hEq.symm
       simp only [pairP_val, pairK_val] at hk hp
       first
         | omega
         | exact hne (Fin.ext (by
             have h1 := Nat.div_add_mod i₁.val (2 ^ r)
             have h2 := Nat.div_add_mod i₂.val (2 ^ r)
             rw [hp] at h1; omega)))
    | (have hv := congrArg Fin.val hEq
       first
         | (have h1 := hlt_blk ⟨(pairK m r i₁).val, by omega⟩ (csTargWire m (pairP m r i₁))
            have h2 := hge_c (pairK m r i₂) (pairP m r i₂); omega)
         | (have h1 := hlt_blk ⟨2 ^ r + (pairK m r i₁).val, by omega⟩ (csTargWire m (pairP m r i₁))
            have h2 := hge_c (pairK m r i₂) (pairP m r i₂); omega)
         | (have h1 := hlt_blk ⟨2 * 2 ^ r + (pairK m r i₁).val, by omega⟩
              (csTargWire m (pairP m r i₁))
            have h2 := hge_c (pairK m r i₂) (pairP m r i₂); omega)
         | (have h1 := hlt_blk ⟨(pairK m r i₂).val, by omega⟩ (csTargWire m (pairP m r i₂))
            have h2 := hge_c (pairK m r i₁) (pairP m r i₁); omega)
         | (have h1 := hlt_blk ⟨2 ^ r + (pairK m r i₂).val, by omega⟩ (csTargWire m (pairP m r i₂))
            have h2 := hge_c (pairK m r i₁) (pairP m r i₁); omega)
         | (have h1 := hlt_blk ⟨2 * 2 ^ r + (pairK m r i₂).val, by omega⟩
              (csTargWire m (pairP m r i₂))
            have h2 := hge_c (pairK m r i₁) (pairP m r i₁); omega))
    | (have hv := congrArg Fin.val hEq
       simp only [laCWire, pairIdx_pairP_pairK] at hv
       exact hne (Fin.ext (by omega)))

private noncomputable def cnot2SC : SpacetimeCircuit 2 :=
  SpacetimeCircuit.ofCircuit [place2 Gate.cnot 0 1 (by decide)]
    (fun g hg => by rw [List.mem_singleton.mp hg]; simp [place2_arity])

private noncomputable def laStage1a (m r : ℕ) : SpacetimeCircuit (loadfApproxQubits m r) :=
  parallelSpacetimeTight (r + 1)
    (fun u => (copyCircuit (r + 1)).mapWires (laCopyEmb m r u))
    (fun u => Finset.univ.map (laCopyEmb m r u))
    (fun u => wires_mapWires_mem (laCopyEmb m r u) (copyCircuit (r + 1)))
    (laCopyEmb_disjoint m r)

private noncomputable def laStage1b (m r : ℕ) : SpacetimeCircuit (loadfApproxQubits m r) :=
  parallelSpacetimeTight 1
    (fun idx => cnot2SC.mapWires (laBSAddrEmb m r idx))
    (fun idx => Finset.univ.map (laBSAddrEmb m r idx))
    (fun idx => wires_mapWires_mem (laBSAddrEmb m r idx) cnot2SC)
    (laBSAddrEmb_disjoint m r)

private noncomputable def laStage5b (m r : ℕ) : SpacetimeCircuit (loadfApproxQubits m r) :=
  parallelSpacetimeTight (r + 1)
    (fun u => (copyCircuitInv (r + 1)).mapWires (laCopyEmb m r u))
    (fun u => Finset.univ.map (laCopyEmb m r u))
    (fun u => wires_mapWires_mem (laCopyEmb m r u) (copyCircuitInv (r + 1)))
    (laCopyEmb_disjoint m r)

private noncomputable def laStage2 (m r : ℕ) : SpacetimeCircuit (loadfApproxQubits m r) :=
  parallelSpacetimeTight (28 * m)
    (fun b => (copySwapCircuit m).mapWires (laBlockEmb m r b))
    (fun b => Finset.univ.map (laBlockEmb m r b))
    (fun b => wires_mapWires_mem (laBlockEmb m r b) (copySwapCircuit m))
    (laBlockEmb_disjoint m r)

private noncomputable def laStage4 (m r : ℕ) : SpacetimeCircuit (loadfApproxQubits m r) :=
  parallelSpacetimeTight (28 * m)
    (fun b => (copySwapCircuitInv m).mapWires (laBlockEmb m r b))
    (fun b => Finset.univ.map (laBlockEmb m r b))
    (fun b => wires_mapWires_mem (laBlockEmb m r b) (copySwapCircuitInv m))
    (laBlockEmb_disjoint m r)

private noncomputable def laSynth4 (ops : List SynthOp) : SpacetimeCircuit 4 :=
  SpacetimeCircuit.ofCircuit
    (synthOpsToControlledCircuit 0 1 2 3 (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) ops)
    (fun g hg => arity_pos_of_mem_gateSetHSTCNOT
      (synthOpsToControlledCircuit_isOver_HSTCNOT 0 1 2 3 _ _ _ _ _ _ ops g hg))

private noncomputable def laStage3 (m r L : ℕ)
    (ops : Fin (2 ^ m) → Fin (2 ^ r) → List SynthOp) :
    SpacetimeCircuit (loadfApproxQubits m r) :=
  parallelSpacetimeTight (60 * L)
    (fun idx => (laSynth4 (ops (pairP m r idx) (pairK m r idx))).mapWires (laQuadEmb m r idx))
    (fun idx => Finset.univ.map (laQuadEmb m r idx))
    (fun idx => wires_mapWires_mem (laQuadEmb m r idx) _)
    (laQuadEmb_disjoint m r)

/-- Approximate controlled-`LOADF` circuit over `{H, S, T, CNOT}` (Appendix A.3 / A.6):
executes `synthOpsToControlledCircuit` in parallel for each `(p, k)` with `ops p k` of length `≤ L`.
Passing `fun p k => synthOpsAdjoint (ops p k)` (with bound `7 * L`) yields the exact uncomputing
`CLOADF†` circuit! -/
noncomputable def cloadfApproxCircuit (m r L : ℕ)
    (ops : Fin (2 ^ m) → Fin (2 ^ r) → List SynthOp) :
    SpacetimeCircuit (loadfApproxQubits m r) :=
  (((((laStage1a m r).append (laStage1b m r)).append (laStage2 m r)).append
    (laStage3 m r L ops)).append (laStage4 m r)).append ((laStage1b m r).append (laStage5b m r))

theorem depth_cloadfApproxCircuit (m r L : ℕ)
    (ops : Fin (2 ^ m) → Fin (2 ^ r) → List SynthOp) :
    (cloadfApproxCircuit m r L ops).depth = 56 * m + 2 * r + 4 + 60 * L := by
  simp only [cloadfApproxCircuit, SpacetimeCircuit.depth_append, laStage1a, laStage1b, laStage2,
    laStage3, laStage4, laStage5b, depth_parallelSpacetimeTight]
  ring

theorem isOver_cloadfApproxCircuit_HSTCNOT (m r L : ℕ)
    (ops : Fin (2 ^ m) → Fin (2 ^ r) → List SynthOp) :
    (cloadfApproxCircuit m r L ops).IsOver gateSetHSTCNOT := by
  have h1a : (laStage1a m r).IsOver gateSetHSTCNOT :=
    isOver_parallelSpacetimeTight _ _ _ _ _ fun _ =>
      SpacetimeCircuit.isOver_mapWires _ (isOver_copyCircuit_HSTCNOT _)
  have h1b : (laStage1b m r).IsOver gateSetHSTCNOT :=
    isOver_parallelSpacetimeTight _ _ _ _ _ fun _ =>
      SpacetimeCircuit.isOver_mapWires _ (SpacetimeCircuit.isOver_ofCircuit _ _
        fun g hg => by rw [List.mem_singleton.mp hg]; exact cnot_mem_gateSetHSTCNOT)
  have h2 : (laStage2 m r).IsOver gateSetHSTCNOT :=
    isOver_parallelSpacetimeTight _ _ _ _ _ fun _ =>
      SpacetimeCircuit.isOver_mapWires _ (isOver_copySwapCircuit_HSTCNOT _)
  have h3 : (laStage3 m r L ops).IsOver gateSetHSTCNOT :=
    isOver_parallelSpacetimeTight _ _ _ _ _ fun _ =>
      SpacetimeCircuit.isOver_mapWires _ (SpacetimeCircuit.isOver_ofCircuit _ _
        (synthOpsToControlledCircuit_isOver_HSTCNOT 0 1 2 3 _ _ _ _ _ _ _))
  have h4 : (laStage4 m r).IsOver gateSetHSTCNOT :=
    isOver_parallelSpacetimeTight _ _ _ _ _ fun _ =>
      SpacetimeCircuit.isOver_mapWires _ (isOver_copySwapCircuitInv_HSTCNOT _)
  have h5b : (laStage5b m r).IsOver gateSetHSTCNOT :=
    isOver_parallelSpacetimeTight _ _ _ _ _ fun _ =>
      SpacetimeCircuit.isOver_mapWires _ (isOver_copyCircuitInv_HSTCNOT _)
  exact SpacetimeCircuit.isOver_append (SpacetimeCircuit.isOver_append
    (SpacetimeCircuit.isOver_append (SpacetimeCircuit.isOver_append
      (SpacetimeCircuit.isOver_append h1a h1b) h2) h3) h4)
    (SpacetimeCircuit.isOver_append h1b h5b)

theorem spacetimeAlloc_cloadfApproxCircuit_le (m r L : ℕ)
    (ops : Fin (2 ^ m) → Fin (2 ^ r) → List SynthOp)
    (hlen : ∀ p k, (ops p k).length ≤ L) :
    (cloadfApproxCircuit m r L ops).spacetimeAlloc ≤
      12 * m * 2 ^ r + (540 + 240 * L) * 2 ^ (m + r) := by
  have h1a : (laStage1a m r).spacetimeAlloc ≤ 4 * m * 2 ^ r := by
    calc (laStage1a m r).spacetimeAlloc
        ≤ ∑ u : Fin m, ((copyCircuit (r + 1)).mapWires (laCopyEmb m r u)).spacetimeAlloc :=
          spacetimeAlloc_parallelSpacetimeTight_le ..
      _ ≤ ∑ _u : Fin m, 2 * 2 ^ (r + 1) := Finset.sum_le_sum fun u _ =>
          (SpacetimeCircuit.spacetimeAlloc_mapWires_le _ _).trans
            (by rw [spacetimeAlloc_copyCircuit]; omega)
      _ = 4 * m * 2 ^ r := by simp [Nat.pow_succ]; ring
  have h5b : (laStage5b m r).spacetimeAlloc ≤ 4 * m * 2 ^ r := by
    calc (laStage5b m r).spacetimeAlloc
        ≤ ∑ u : Fin m, ((copyCircuitInv (r + 1)).mapWires (laCopyEmb m r u)).spacetimeAlloc :=
          spacetimeAlloc_parallelSpacetimeTight_le ..
      _ ≤ ∑ _u : Fin m, 2 * 2 ^ (r + 1) := Finset.sum_le_sum fun u _ =>
          (SpacetimeCircuit.spacetimeAlloc_mapWires_le _ _).trans
            (spacetimeAlloc_copyCircuitInv_le _)
      _ = 4 * m * 2 ^ r := by simp [Nat.pow_succ]; ring
  have h1b : (laStage1b m r).spacetimeAlloc ≤ 2 * m * 2 ^ r := by
    calc (laStage1b m r).spacetimeAlloc
        ≤ ∑ idx : Fin (m * 2 ^ r), (cnot2SC.mapWires (laBSAddrEmb m r idx)).spacetimeAlloc :=
          spacetimeAlloc_parallelSpacetimeTight_le ..
      _ ≤ ∑ _idx : Fin (m * 2 ^ r), 2 := Finset.sum_le_sum fun idx _ =>
          (SpacetimeCircuit.spacetimeAlloc_mapWires_le _ _).trans (by
            have hle := SpacetimeCircuit.spacetimeAlloc_le_depth_mul_qubits cnot2SC
            have hd : cnot2SC.depth = 1 := by simp [cnot2SC, SpacetimeCircuit.depth_ofCircuit]
            rw [hd] at hle; exact hle)
      _ = 2 * m * 2 ^ r := by simp; ring
  have h2 : (laStage2 m r).spacetimeAlloc ≤ 270 * 2 ^ (m + r) := by
    calc (laStage2 m r).spacetimeAlloc
        ≤ ∑ b : Fin (3 * 2 ^ r),
            ((copySwapCircuit m).mapWires (laBlockEmb m r b)).spacetimeAlloc :=
          spacetimeAlloc_parallelSpacetimeTight_le ..
      _ ≤ ∑ _b : Fin (3 * 2 ^ r), 90 * 2 ^ m := Finset.sum_le_sum fun b _ =>
          (SpacetimeCircuit.spacetimeAlloc_mapWires_le _ _).trans
            (spacetimeAlloc_copySwapCircuit_le m)
      _ = 270 * 2 ^ (m + r) := by simp [Nat.pow_add]; ring
  have h4 : (laStage4 m r).spacetimeAlloc ≤ 270 * 2 ^ (m + r) := by
    calc (laStage4 m r).spacetimeAlloc
        ≤ ∑ b : Fin (3 * 2 ^ r),
            ((copySwapCircuitInv m).mapWires (laBlockEmb m r b)).spacetimeAlloc :=
          spacetimeAlloc_parallelSpacetimeTight_le ..
      _ ≤ ∑ _b : Fin (3 * 2 ^ r), 90 * 2 ^ m := Finset.sum_le_sum fun b _ =>
          (SpacetimeCircuit.spacetimeAlloc_mapWires_le _ _).trans
            (spacetimeAlloc_copySwapCircuitInv_le m)
      _ = 270 * 2 ^ (m + r) := by simp [Nat.pow_add]; ring
  have h3 : (laStage3 m r L ops).spacetimeAlloc ≤ 240 * L * 2 ^ (m + r) := by
    calc (laStage3 m r L ops).spacetimeAlloc
        ≤ ∑ idx : Fin (2 ^ (m + r)),
            ((laSynth4 (ops (pairP m r idx) (pairK m r idx))).mapWires
              (laQuadEmb m r idx)).spacetimeAlloc :=
          spacetimeAlloc_parallelSpacetimeTight_le ..
      _ ≤ ∑ _idx : Fin (2 ^ (m + r)), 240 * L := Finset.sum_le_sum fun idx _ =>
          (SpacetimeCircuit.spacetimeAlloc_mapWires_le _ _).trans (by
            set op := ops (pairP m r idx) (pairK m r idx)
            have hle := SpacetimeCircuit.spacetimeAlloc_le_depth_mul_qubits (laSynth4 op)
            have hd : (laSynth4 op).depth ≤ 60 * L := by
              rw [laSynth4, SpacetimeCircuit.depth_ofCircuit]
              exact (synthOpsToControlledCircuit_length_le ..).trans
                (Nat.mul_le_mul_left 60 (hlen _ _))
            exact hle.trans (by omega))
      _ = 240 * L * 2 ^ (m + r) := by simp; ring
  simp only [cloadfApproxCircuit, SpacetimeCircuit.spacetimeAlloc_append]
  have hlin : 12 * m * 2 ^ r + (540 + 240 * L) * 2 ^ (m + r) =
      4 * m * 2 ^ r + 2 * m * 2 ^ r + 270 * 2 ^ (m + r) + 240 * L * 2 ^ (m + r) +
      270 * 2 ^ (m + r) + 2 * m * 2 ^ r + 4 * m * 2 ^ r := by ring
  omega

theorem loadfApprox_sub2_lt {m r : ℕ} (w : Fin (loadfApproxQubits m r))
    (hw : w.val < 3 * 2 ^ r * copySwapQubits m)
    (hb2 : ¬ w.val / copySwapQubits m < 2 * 2 ^ r) :
    w.val / copySwapQubits m - 2 * 2 ^ r < 2 ^ r := by
  have hblt : w.val / copySwapQubits m < 3 * 2 ^ r :=
    Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hw)
  omega

/-- Computational basis state for approximate controlled-`LOADF`:
- `d : Fin m → Bool` on address register `D` (`laDWire m r u`),
- `f : Fin (2^r) → Bool` on flag inputs `laFTarg m r k 0`,
- `b0, s0 : Fin (2^r) → Bool` on output pairs `(B_0(k), S_0(k))`,
- `dirtyB, dirtyS` on dirty target/ancilla slots `p > 0`,
- all other ancillas (including scratch register `C`) initialized to `|0⟩`. -/
@[expose] noncomputable def mkLoadfApproxState (m r : ℕ) (d : Fin m → Bool)
    (f b0 s0 : Fin (2 ^ r) → Bool)
    (dirtyB dirtyS : Fin (2 ^ r) → Fin (2 ^ m) → Bool) :
    Fin (loadfApproxQubits m r) → Bool := fun w =>
  let q := copySwapQubits m
  if hw : w.val < 3 * 2 ^ r * q then
    let b := w.val / q
    let off : Fin q := ⟨w.val % q, Nat.mod_lt _ (copySwapQubits_pos_le m)⟩
    if hb1 : b < 2 ^ r then
      mkCopySwapState m
        (fun u i => if b = 0 ∧ i.val = 0 then d u else false)
        (fun p => if p.val = 0 then f ⟨b, hb1⟩ else false) off
    else if hb2 : b < 2 * 2 ^ r then
      let k : Fin (2 ^ r) :=
        ⟨b - 2 ^ r, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt hb1) (two_mul (2 ^ r) ▸ hb2)⟩
      mkCopySwapState m (fun _ _ => false)
        (fun p => if p.val = 0 then b0 k else dirtyB k p) off
    else
      mkCopySwapState m (fun _ _ => false)
        (fun p => if p.val = 0 then s0 ⟨b - 2 * 2 ^ r, loadfApprox_sub2_lt w hw hb2⟩
          else dirtyS ⟨b - 2 * 2 ^ r, loadfApprox_sub2_lt w hw hb2⟩ p) off
  else false

theorem mkLoadfApproxState_apply (m r : ℕ) (d : Fin m → Bool)
    (f b0 s0 : Fin (2 ^ r) → Bool)
    (dirtyB dirtyS : Fin (2 ^ r) → Fin (2 ^ m) → Bool)
    (w : Fin (loadfApproxQubits m r)) :
    mkLoadfApproxState m r d f b0 s0 dirtyB dirtyS w =
      let q := copySwapQubits m
      if hw : w.val < 3 * 2 ^ r * q then
        let b := w.val / q
        let off : Fin q := ⟨w.val % q, Nat.mod_lt _ (copySwapQubits_pos_le m)⟩
        if hb1 : b < 2 ^ r then
          mkCopySwapState m
            (fun u i => if b = 0 ∧ i.val = 0 then d u else false)
            (fun p => if p.val = 0 then f ⟨b, hb1⟩ else false) off
        else if hb2 : b < 2 * 2 ^ r then
          let k : Fin (2 ^ r) :=
            ⟨b - 2 ^ r, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt hb1) (two_mul (2 ^ r) ▸ hb2)⟩
          mkCopySwapState m (fun _ _ => false)
            (fun p => if p.val = 0 then b0 k else dirtyB k p) off
        else
          mkCopySwapState m (fun _ _ => false)
            (fun p => if p.val = 0 then s0 ⟨b - 2 * 2 ^ r, loadfApprox_sub2_lt w hw hb2⟩
              else dirtyS ⟨b - 2 * 2 ^ r, loadfApprox_sub2_lt w hw hb2⟩ p) off
      else false := rfl

/-- Two-qubit amplitude of `synthOpsToCircuit 0 1 (by decide) ops` on input `(b0, s0)` at output
`(yb, ys)`. -/
@[expose] noncomputable def synth2Amp (ops : List SynthOp) (b0 s0 yb ys : Bool) : ℂ :=
  (Circuit.eval (synthOpsToCircuit 0 1 (by decide) ops)
    (ket (fun j : Fin 2 => if j.val = 0 then b0 else s0))).ofLp
    (fun j : Fin 2 => if j.val = 0 then yb else ys)

theorem synth2Amp_eq (ops : List SynthOp) (b0 s0 yb ys : Bool) :
    synth2Amp ops b0 s0 yb ys =
      (Circuit.eval (synthOpsToCircuit 0 1 (by decide) ops)
        (ket (fun j : Fin 2 => if j.val = 0 then b0 else s0))).ofLp
        (fun j : Fin 2 => if j.val = 0 then yb else ys) := rfl

/-- **Exact Action of `cloadfApproxCircuit` (Appendix A.3 / A.6)**:
On any basis state `|d⟩_D |f⟩_{F_0} |b0⟩_{B_0} |s0⟩_{S_0} |dirtyB⟩_{B_1} |dirtyS⟩_{S_1} |0⟩_C`,
independently applies `synthOpsToCircuit (ops d k)` to `(B_0(k), S_0(k))` for every `k` with
`f k = true` (and identity when `f k = false`), preserving `d`, `f`, **all dirty qubits
`B_1, S_1` identically**, and returning all ancillas (including `C`) to `|0⟩`! -/
theorem eval_cloadfApproxCircuit_ket (m r L : ℕ)
    (ops : Fin (2 ^ m) → Fin (2 ^ r) → List SynthOp)
    (hlen : ∀ p k, (ops p k).length ≤ L)
    (d : Fin m → Bool) (f b0 s0 : Fin (2 ^ r) → Bool)
    (dirtyB dirtyS : Fin (2 ^ r) → Fin (2 ^ m) → Bool) :
    (cloadfApproxCircuit m r L ops).eval
      (ket (mkLoadfApproxState m r d f b0 s0 dirtyB dirtyS)) =
    ∑ y : Fin (2 ^ r) → Bool × Bool,
      (∏ k : Fin (2 ^ r),
        if f k then
          synth2Amp (ops ⟨bitsToNatLE d, bitsToNatLE_lt d⟩ k) (b0 k) (s0 k) (y k).1 (y k).2
        else if (y k).1 = b0 k ∧ (y k).2 = s0 k then 1 else 0) •
      ket (mkLoadfApproxState m r d f (fun k => (y k).1) (fun k => (y k).2) dirtyB dirtyS) := by
  have hq : 0 < copySwapQubits m := by
    simp only [copySwapQubits_eq]; have := Nat.two_pow_pos m; omega
  have hblk_lt (b : Fin (3 * 2 ^ r)) (w : Fin (copySwapQubits m)) :
      (laBlockEmb m r b w).val < 3 * 2 ^ r * copySwapQubits m := by
    have hb : b.val + 1 ≤ 3 * 2 ^ r := b.isLt
    have hmul : (b.val + 1) * copySwapQubits m ≤ 3 * 2 ^ r * copySwapQubits m :=
      Nat.mul_le_mul_right _ hb
    rw [Nat.add_mul, one_mul] at hmul
    change b.val * copySwapQubits m + w.val < 3 * 2 ^ r * copySwapQubits m
    have := w.isLt; omega
  have hblock_mk (b : Fin (3 * 2 ^ r)) (w : Fin (copySwapQubits m)) :
      (laBlockEmb m r b w).val / copySwapQubits m = b.val ∧
      (laBlockEmb m r b w).val % copySwapQubits m = w.val := by
    have hdiv : (b.val * copySwapQubits m + w.val) / copySwapQubits m = b.val :=
      Nat.div_eq_of_lt_le (by omega)
        (by rw [Nat.add_mul, one_mul]; have := w.isLt; omega)
    have hmod : (b.val * copySwapQubits m + w.val) % copySwapQubits m = w.val := by
      rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt w.isLt]
    exact ⟨hdiv, hmod⟩
  let midState (cb0 cs0 : Fin (2 ^ r) → Bool) : Fin (loadfApproxQubits m r) → Bool := fun w =>
    if hw : w.val < 3 * 2 ^ r * copySwapQubits m then
      let b := w.val / copySwapQubits m
      let off : Fin (copySwapQubits m) := ⟨w.val % copySwapQubits m, Nat.mod_lt _ hq⟩
      if hb1 : b < 2 ^ r then
        mkCopySwapState m (fun u _ => d u)
          (fun p => if (copySwapTargInv m d p).val = 0 then f ⟨b, hb1⟩ else false) off
      else if hb2 : b < 2 * 2 ^ r then
        mkCopySwapState m (fun u _ => d u)
          (fun p =>
            let q0 := copySwapTargInv m d p
            if q0.val = 0 then cb0 ⟨b - 2 ^ r, by omega⟩
            else dirtyB ⟨b - 2 ^ r, by omega⟩ q0) off
      else
        have hblt : b < 3 * 2 ^ r := Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hw)
        mkCopySwapState m (fun u _ => d u)
          (fun p =>
            let q0 := copySwapTargInv m d p
            if q0.val = 0 then cs0 ⟨b - 2 * 2 ^ r, by omega⟩
            else dirtyS ⟨b - 2 * 2 ^ r, by omega⟩ q0) off
    else false
  have h12 : ∀ cb0 cs0 : Fin (2 ^ r) → Bool,
      (laStage2 m r).eval ((laStage1b m r).eval ((laStage1a m r).eval
        (ket (mkLoadfApproxState m r d f cb0 cs0 dirtyB dirtyS)))) =
        ket (midState cb0 cs0) := by
    intro cb0 cs0
    let after1a : Fin (loadfApproxQubits m r) → Bool := fun w =>
      if hw : w.val < 3 * 2 ^ r * copySwapQubits m then
        let b := w.val / copySwapQubits m
        let off : Fin (copySwapQubits m) := ⟨w.val % copySwapQubits m, Nat.mod_lt _ hq⟩
        if hb1 : b < 2 ^ r then
          mkCopySwapState m (fun u i => if i.val = 0 then d u else false)
            (fun p => if p.val = 0 then f ⟨b, hb1⟩ else false) off
        else if hb2 : b < 2 * 2 ^ r then
          mkCopySwapState m (fun u i => if i.val = 0 then d u else false)
            (fun p => if p.val = 0 then cb0 ⟨b - 2 ^ r, by omega⟩
              else dirtyB ⟨b - 2 ^ r, by omega⟩ p) off
        else
          have hblt : b < 3 * 2 ^ r := Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hw)
          mkCopySwapState m (fun _ _ => false)
            (fun p => if p.val = 0 then cs0 ⟨b - 2 * 2 ^ r, by omega⟩
              else dirtyS ⟨b - 2 * 2 ^ r, by omega⟩ p) off
      else false
    let after1b : Fin (loadfApproxQubits m r) → Bool := fun w =>
      if hw : w.val < 3 * 2 ^ r * copySwapQubits m then
        let b := w.val / copySwapQubits m
        let off : Fin (copySwapQubits m) := ⟨w.val % copySwapQubits m, Nat.mod_lt _ hq⟩
        if hb1 : b < 2 ^ r then
          mkCopySwapState m (fun u i => if i.val = 0 then d u else false)
            (fun p => if p.val = 0 then f ⟨b, hb1⟩ else false) off
        else if hb2 : b < 2 * 2 ^ r then
          mkCopySwapState m (fun u i => if i.val = 0 then d u else false)
            (fun p => if p.val = 0 then cb0 ⟨b - 2 ^ r, by omega⟩
              else dirtyB ⟨b - 2 ^ r, by omega⟩ p) off
        else
          have hblt : b < 3 * 2 ^ r := Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hw)
          mkCopySwapState m (fun u i => if i.val = 0 then d u else false)
            (fun p => if p.val = 0 then cs0 ⟨b - 2 * 2 ^ r, by omega⟩
              else dirtyS ⟨b - 2 * 2 ^ r, by omega⟩ p) off
      else false
    have hs1a : (laStage1a m r).eval (ket (mkLoadfApproxState m r d f cb0 cs0 dirtyB dirtyS)) =
        ket after1a := by
      have hev := eval_parallelSpacetimeTight_mapWires_ket (r + 1)
        (fun _ : Fin m => copyCircuit (r + 1)) (laCopyEmb m r) (laCopyEmb_disjoint m r)
        (fun _ => by rw [depth_copyCircuit]) (mkLoadfApproxState m r d f cb0 cs0 dirtyB dirtyS)
        (fun u _ => d u) (fun u => by
          have hcomp : mkLoadfApproxState m r d f cb0 cs0 dirtyB dirtyS ∘ laCopyEmb m r u =
              fun j : Fin (2 ^ (r + 1)) => if j.val = 0 then d u else false := by
            funext j
            let jb : Fin (3 * 2 ^ r) :=
              ⟨j.val, lt_of_lt_of_le j.isLt (by rw [Nat.pow_succ]; omega)⟩
            change mkLoadfApproxState m r d f cb0 cs0 dirtyB dirtyS
              (laBlockEmb m r jb (csAddrWire m u ⟨0, Nat.two_pow_pos _⟩)) = _
            have hlt := hblk_lt jb (csAddrWire m u ⟨0, Nat.two_pow_pos _⟩)
            have ⟨hd, hm⟩ := hblock_mk jb (csAddrWire m u ⟨0, Nat.two_pow_pos _⟩)
            have hoff : (⟨(laBlockEmb m r jb (csAddrWire m u ⟨0, _⟩)).val %
                copySwapQubits m, Nat.mod_lt _ hq⟩ : Fin (copySwapQubits m)) =
                csAddrWire m u ⟨0, Nat.two_pow_pos _⟩ := Fin.ext hm
            have hj2 : j.val < 2 * 2 ^ r := lt_of_lt_of_le j.isLt (by rw [Nat.pow_succ, mul_comm])
            simp only [mkLoadfApproxState, hlt, ↓reduceDIte, hd, hoff]
            by_cases hj : j.val < 2 ^ r
            · rw [dite_eq_left hj, mkCopySwapState_addr]
              by_cases hj0 : j.val = 0
              · have hjb0 : jb = 0 := Fin.ext hj0
                have hj0' : j = 0 := Fin.ext hj0
                simp [hjb0, hj0']
              · have hjb0 : jb ≠ 0 := fun h => hj0 (congrArg Fin.val h)
                have hj0' : j ≠ 0 := fun h => hj0 (congrArg Fin.val h)
                simp [hjb0, hj0']
            · rw [dite_eq_right hj, dite_eq_left hj2, mkCopySwapState_addr]
              have hne0 : j.val ≠ 0 := by have := Nat.two_pow_pos r; omega
              simp [hne0]
          rw [hcomp]; exact eval_copyCircuit_ket (r + 1) (d u))
      rw [laStage1a, hev]
      congr 1; funext w
      by_cases hhit : ∃ u : Fin m, ∃ j : Fin (2 ^ (r + 1)), laCopyEmb m r u j = w
      · rw [dite_eq_left hhit]
        have ⟨u, j, hj⟩ := hhit
        have hEq_u : hhit.choose = u := by
          by_contra hne
          exact Finset.disjoint_left.mp (laCopyEmb_disjoint m r _ _ hne)
            (Finset.mem_map.mpr ⟨_, Finset.mem_univ _, hhit.choose_spec.choose_spec⟩)
            (Finset.mem_map.mpr ⟨j, Finset.mem_univ _, hj⟩)
        rw [hEq_u, ← hj]
        let jb : Fin (3 * 2 ^ r) :=
          ⟨j.val, lt_of_lt_of_le j.isLt (by rw [Nat.pow_succ]; omega)⟩
        change d u = after1a (laBlockEmb m r jb (csAddrWire m u ⟨0, Nat.two_pow_pos _⟩))
        have hlt := hblk_lt jb (csAddrWire m u ⟨0, Nat.two_pow_pos _⟩)
        have ⟨hd, hm⟩ := hblock_mk jb (csAddrWire m u ⟨0, Nat.two_pow_pos _⟩)
        have hoff : (⟨(laBlockEmb m r jb (csAddrWire m u ⟨0, _⟩)).val %
            copySwapQubits m, Nat.mod_lt _ hq⟩ : Fin (copySwapQubits m)) =
            csAddrWire m u ⟨0, Nat.two_pow_pos _⟩ := Fin.ext hm
        have hj2 : j.val < 2 * 2 ^ r := lt_of_lt_of_le j.isLt (by rw [Nat.pow_succ, mul_comm])
        simp only [after1a, hlt, ↓reduceDIte, hd, hoff]
        by_cases hj1 : j.val < 2 ^ r
        · rw [dite_eq_left hj1, mkCopySwapState_addr]; simp
        · rw [dite_eq_right hj1, dite_eq_left hj2, mkCopySwapState_addr]; simp
      · rw [dite_eq_right hhit]
        simp only [mkLoadfApproxState, after1a]
        split_ifs with hw hb1 hb2
        · let off : Fin (copySwapQubits m) := ⟨w.val % copySwapQubits m, Nat.mod_lt _ hq⟩
          by_cases hlt : w.val % copySwapQubits m < 2 ^ m - 1
          · simp only [mkCopySwapState_apply, hlt, ↓reduceDIte]
            by_cases hex : ∃ u : Fin m, ∃ i : Fin (2 ^ u.val), csAddrWire m u i = off
            · rw [dite_eq_left hex, dite_eq_left hex]
              have hi0 : hex.choose_spec.choose.val ≠ 0 := by
                intro h0; apply hhit
                refine ⟨hex.choose, ⟨w.val / copySwapQubits m, by rw [Nat.pow_succ]; omega⟩,
                  Fin.ext ?_⟩
                change (w.val / copySwapQubits m) * copySwapQubits m +
                  (csAddrWire m hex.choose ⟨0, Nat.two_pow_pos _⟩).val = w.val
                have hce : csAddrWire m hex.choose ⟨0, Nat.two_pow_pos _⟩ = off :=
                  (congrArg (csAddrWire m hex.choose) (Fin.ext h0.symm)).trans
                    hex.choose_spec.choose_spec
                rw [hce]; dsimp only [off]; rw [mul_comm]; exact Nat.div_add_mod w.val _
              simp [hi0]
            · rw [dite_eq_right hex, dite_eq_right hex]
          · simp [mkCopySwapState_apply, hlt]
        · let off : Fin (copySwapQubits m) := ⟨w.val % copySwapQubits m, Nat.mod_lt _ hq⟩
          by_cases hlt : w.val % copySwapQubits m < 2 ^ m - 1
          · simp only [mkCopySwapState_apply, hlt, ↓reduceDIte]
            by_cases hex : ∃ u : Fin m, ∃ i : Fin (2 ^ u.val), csAddrWire m u i = off
            · rw [dite_eq_left hex, dite_eq_left hex]
              have hi0 : hex.choose_spec.choose.val ≠ 0 := by
                intro h0; apply hhit
                refine ⟨hex.choose, ⟨w.val / copySwapQubits m, by rw [Nat.pow_succ]; omega⟩,
                  Fin.ext ?_⟩
                change (w.val / copySwapQubits m) * copySwapQubits m +
                  (csAddrWire m hex.choose ⟨0, Nat.two_pow_pos _⟩).val = w.val
                have hce : csAddrWire m hex.choose ⟨0, Nat.two_pow_pos _⟩ = off :=
                  (congrArg (csAddrWire m hex.choose) (Fin.ext h0.symm)).trans
                    hex.choose_spec.choose_spec
                rw [hce]; dsimp only [off]; rw [mul_comm]; exact Nat.div_add_mod w.val _
              simp [hi0]
            · rw [dite_eq_right hex, dite_eq_right hex]
          · simp [mkCopySwapState_apply, hlt]
        · rfl
        · rfl
    have hs1b : (laStage1b m r).eval (ket after1a) = ket after1b := by
      have hev := eval_parallelSpacetimeTight_mapWires_ket 1
        (fun _ : Fin (m * 2 ^ r) => cnot2SC) (laBSAddrEmb m r) (laBSAddrEmb_disjoint m r)
        (fun _ => by simp [cnot2SC, SpacetimeCircuit.depth_ofCircuit]) after1a
        (fun idx _ => d ⟨idx.val / 2 ^ r, Nat.div_lt_of_lt_mul
          (lt_of_lt_of_le idx.isLt (by rw [mul_comm]))⟩)
        (fun idx => by
          let u : Fin m := ⟨idx.val / 2 ^ r, Nat.div_lt_of_lt_mul
            (lt_of_lt_of_le idx.isLt (by rw [mul_comm]))⟩
          let k : Fin (2 ^ r) := ⟨idx.val % 2 ^ r, Nat.mod_lt _ (Nat.two_pow_pos r)⟩
          have h0 : after1a (laBSAddrEmb m r idx 0) = d u := by
            let b1 : Fin (3 * 2 ^ r) := ⟨2 ^ r + k.val, by have := k.isLt; omega⟩
            change after1a (laBlockEmb m r b1 (csAddrWire m u ⟨0, Nat.two_pow_pos _⟩)) = d u
            have hlt := hblk_lt b1 (csAddrWire m u ⟨0, Nat.two_pow_pos _⟩)
            have ⟨hd, hm⟩ := hblock_mk b1 (csAddrWire m u ⟨0, Nat.two_pow_pos _⟩)
            have hoff : (⟨(laBlockEmb m r b1 (csAddrWire m u ⟨0, _⟩)).val %
                copySwapQubits m, Nat.mod_lt _ hq⟩ : Fin (copySwapQubits m)) =
                csAddrWire m u ⟨0, Nat.two_pow_pos _⟩ := Fin.ext hm
            have hn1 : ¬(2 ^ r + k.val < 2 ^ r) := by omega
            have h2 : 2 ^ r + k.val < 2 * 2 ^ r := by have := k.isLt; omega
            simp only [after1a, hlt, ↓reduceDIte, hd, hoff, b1, hn1, h2, mkCopySwapState_addr]
            simp
          have h1 : after1a (laBSAddrEmb m r idx 1) = false := by
            let b2 : Fin (3 * 2 ^ r) := ⟨2 * 2 ^ r + k.val, by have := k.isLt; omega⟩
            change after1a (laBlockEmb m r b2 (csAddrWire m u ⟨0, Nat.two_pow_pos _⟩)) = false
            have hlt := hblk_lt b2 (csAddrWire m u ⟨0, Nat.two_pow_pos _⟩)
            have ⟨hd, hm⟩ := hblock_mk b2 (csAddrWire m u ⟨0, Nat.two_pow_pos _⟩)
            have hoff : (⟨(laBlockEmb m r b2 (csAddrWire m u ⟨0, _⟩)).val %
                copySwapQubits m, Nat.mod_lt _ hq⟩ : Fin (copySwapQubits m)) =
                csAddrWire m u ⟨0, Nat.two_pow_pos _⟩ := Fin.ext hm
            have hn1 : ¬(2 * 2 ^ r + k.val < 2 ^ r) := by omega
            have hn2 : ¬(2 * 2 ^ r + k.val < 2 * 2 ^ r) := by omega
            simp only [after1a, hlt, ↓reduceDIte, hd, hoff, b2, hn1, hn2, mkCopySwapState_addr]
          simp only [cnot2SC, SpacetimeCircuit.eval_eq, SpacetimeCircuit.toCircuit_ofCircuit,
            Circuit.eval_cons, Circuit.eval_nil, place2_cnot_eval_ket]
          congr 1; funext j; fin_cases j <;> simp [Function.comp_apply, h0, h1, u])
      rw [laStage1b, hev]
      congr 1; funext w
      by_cases hhit : ∃ idx : Fin (m * 2 ^ r), ∃ j : Fin 2, laBSAddrEmb m r idx j = w
      · rw [dite_eq_left hhit]
        set idx := hhit.choose
        set j := hhit.choose_spec.choose
        have hjw : laBSAddrEmb m r idx j = w := hhit.choose_spec.choose_spec
        let u : Fin m := ⟨idx.val / 2 ^ r, Nat.div_lt_of_lt_mul
          (lt_of_lt_of_le idx.isLt (by rw [mul_comm]))⟩
        let k : Fin (2 ^ r) := ⟨idx.val % 2 ^ r, Nat.mod_lt _ (Nat.two_pow_pos r)⟩
        have h1b_w : after1b w = after1b (laBSAddrEmb m r idx j) := congrArg after1b hjw.symm
        rw [h1b_w]
        have hj01 : j = 0 ∨ j = 1 := by
          match j with
          | ⟨0, _⟩ => left; rfl
          | ⟨1, _⟩ => right; rfl
        rcases hj01 with hj0 | hj1
        · rw [hj0]
          let b1 : Fin (3 * 2 ^ r) := ⟨2 ^ r + k.val, by have := k.isLt; omega⟩
          change d u = after1b (laBlockEmb m r b1 (csAddrWire m u ⟨0, Nat.two_pow_pos _⟩))
          have hlt := hblk_lt b1 (csAddrWire m u ⟨0, Nat.two_pow_pos _⟩)
          have ⟨hd, hm⟩ := hblock_mk b1 (csAddrWire m u ⟨0, Nat.two_pow_pos _⟩)
          have hoff : (⟨(laBlockEmb m r b1 (csAddrWire m u ⟨0, _⟩)).val %
              copySwapQubits m, Nat.mod_lt _ hq⟩ : Fin (copySwapQubits m)) =
              csAddrWire m u ⟨0, Nat.two_pow_pos _⟩ := Fin.ext hm
          have hn1 : ¬(2 ^ r + k.val < 2 ^ r) := by omega
          have h2 : 2 ^ r + k.val < 2 * 2 ^ r := by have := k.isLt; omega
          simp only [after1b, hlt, ↓reduceDIte, hd, hoff, b1, hn1, h2, mkCopySwapState_addr]
          simp
        · rw [hj1]
          let b2 : Fin (3 * 2 ^ r) := ⟨2 * 2 ^ r + k.val, by have := k.isLt; omega⟩
          change d u = after1b (laBlockEmb m r b2 (csAddrWire m u ⟨0, Nat.two_pow_pos _⟩))
          have hlt := hblk_lt b2 (csAddrWire m u ⟨0, Nat.two_pow_pos _⟩)
          have ⟨hd, hm⟩ := hblock_mk b2 (csAddrWire m u ⟨0, Nat.two_pow_pos _⟩)
          have hoff : (⟨(laBlockEmb m r b2 (csAddrWire m u ⟨0, _⟩)).val %
              copySwapQubits m, Nat.mod_lt _ hq⟩ : Fin (copySwapQubits m)) =
              csAddrWire m u ⟨0, Nat.two_pow_pos _⟩ := Fin.ext hm
          have hn1 : ¬(2 * 2 ^ r + k.val < 2 ^ r) := by omega
          have hn2 : ¬(2 * 2 ^ r + k.val < 2 * 2 ^ r) := by omega
          simp only [after1b, hlt, ↓reduceDIte, hd, hoff, b2, hn1, hn2, mkCopySwapState_addr]
          simp
      · rw [dite_eq_right hhit]
        simp only [after1a, after1b]
        split_ifs with hw hb1 hb2
        · rfl
        · rfl
        · let off : Fin (copySwapQubits m) := ⟨w.val % copySwapQubits m, Nat.mod_lt _ hq⟩
          by_cases hlt : w.val % copySwapQubits m < 2 ^ m - 1
          · simp only [mkCopySwapState_apply, hlt, ↓reduceDIte]
            by_cases hex : ∃ u : Fin m, ∃ i : Fin (2 ^ u.val), csAddrWire m u i = off
            · rw [dite_eq_left hex, dite_eq_left hex]
              have hi0 : hex.choose_spec.choose.val ≠ 0 := by
                intro h0; apply hhit
                have hblt : w.val / copySwapQubits m < 3 * 2 ^ r :=
                  Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hw)
                let k_val := w.val / copySwapQubits m - 2 * 2 ^ r
                have hk_lt : k_val < 2 ^ r := by omega
                let idx : Fin (m * 2 ^ r) := ⟨hex.choose.val * 2 ^ r + k_val, by
                  have h1 : (hex.choose.val + 1) * 2 ^ r ≤ m * 2 ^ r :=
                    Nat.mul_le_mul_right _ hex.choose.isLt
                  rw [Nat.add_mul, one_mul] at h1; omega⟩
                have hdiv_i : idx.val / 2 ^ r = hex.choose.val := by
                  dsimp only [idx]
                  exact Nat.div_eq_of_lt_le (by omega)
                    (by rw [Nat.add_mul, one_mul]; omega)
                have hmod_i : idx.val % 2 ^ r = k_val := by
                  dsimp only [idx]; rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hk_lt]
                refine ⟨idx, 1, Fin.ext ?_⟩
                change (2 * 2 ^ r + idx.val % 2 ^ r) * copySwapQubits m +
                  (csAddrWire m ⟨idx.val / 2 ^ r, _⟩ ⟨0, Nat.two_pow_pos _⟩).val = w.val
                have hu_eq : (⟨idx.val / 2 ^ r, Nat.div_lt_of_lt_mul
                    (lt_of_lt_of_le idx.isLt (by rw [mul_comm]))⟩ : Fin m) = hex.choose :=
                  Fin.ext hdiv_i
                have hce : csAddrWire m hex.choose ⟨0, Nat.two_pow_pos _⟩ = off :=
                  (congrArg (csAddrWire m hex.choose) (Fin.ext h0.symm)).trans
                    hex.choose_spec.choose_spec
                rw [hmod_i, hu_eq, hce]; dsimp only [off, k_val]
                have hdm := Nat.div_add_mod w.val (copySwapQubits m)
                have hsub : 2 * 2 ^ r + (w.val / copySwapQubits m - 2 * 2 ^ r) =
                    w.val / copySwapQubits m := by omega
                rw [hsub, mul_comm, hdm]
              simp [hi0]
            · rw [dite_eq_right hex, dite_eq_right hex]
          · simp [mkCopySwapState_apply, hlt]
        · rfl
    rw [hs1a, hs1b]
    have hs2 := eval_parallelSpacetimeTight_mapWires_ket (28 * m)
      (fun _ : Fin (3 * 2 ^ r) => copySwapCircuit m) (laBlockEmb m r) (laBlockEmb_disjoint m r)
      (fun _ => by rw [depth_copySwapCircuit, fredkinDepth_eq]) after1b
      (fun b =>
        if hb1 : b.val < 2 ^ r then
          mkCopySwapState m (fun u _ => d u)
            (fun p => if (copySwapTargInv m d p).val = 0 then f ⟨b.val, hb1⟩ else false)
        else if hb2 : b.val < 2 * 2 ^ r then
          mkCopySwapState m (fun u _ => d u)
            (fun p =>
              let q0 := copySwapTargInv m d p
              if q0.val = 0 then cb0 ⟨b.val - 2 ^ r, by omega⟩
              else dirtyB ⟨b.val - 2 ^ r, by omega⟩ q0)
        else
          mkCopySwapState m (fun u _ => d u)
            (fun p =>
              let q0 := copySwapTargInv m d p
              if q0.val = 0 then cs0 ⟨b.val - 2 * 2 ^ r, by omega⟩
              else dirtyS ⟨b.val - 2 * 2 ^ r, by omega⟩ q0))
      (fun b => by
        have hcomp : after1b ∘ laBlockEmb m r b =
            if hb1 : b.val < 2 ^ r then
              mkCopySwapState m (fun u i => if i.val = 0 then d u else false)
                (fun p => if p.val = 0 then f ⟨b.val, hb1⟩ else false)
            else if hb2 : b.val < 2 * 2 ^ r then
              mkCopySwapState m (fun u i => if i.val = 0 then d u else false)
                (fun p => if p.val = 0 then cb0 ⟨b.val - 2 ^ r, by omega⟩
                  else dirtyB ⟨b.val - 2 ^ r, by omega⟩ p)
            else
              mkCopySwapState m (fun u i => if i.val = 0 then d u else false)
                (fun p => if p.val = 0 then cs0 ⟨b.val - 2 * 2 ^ r, by omega⟩
                  else dirtyS ⟨b.val - 2 * 2 ^ r, by omega⟩ p) := by
          funext off
          simp only [Function.comp_apply, after1b, hblk_lt b off, ↓reduceDIte]
          have ⟨hd, hm⟩ := hblock_mk b off
          have hoff : (⟨(laBlockEmb m r b off).val % copySwapQubits m,
              Nat.mod_lt _ hq⟩ : Fin (copySwapQubits m)) = off := Fin.ext hm
          simp only [hd, hoff]
          split_ifs <;> rfl
        rw [hcomp]
        split_ifs with hb1 hb2 <;> exact eval_copySwapCircuit_ket m d _)
    rw [laStage2, hs2]
    congr 1; funext w
    by_cases hw : w.val < 3 * 2 ^ r * copySwapQubits m
    · let b : Fin (3 * 2 ^ r) := ⟨w.val / copySwapQubits m,
        Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hw)⟩
      let off : Fin (copySwapQubits m) := ⟨w.val % copySwapQubits m, Nat.mod_lt _ hq⟩
      have hw_eq : laBlockEmb m r b off = w := Fin.ext (by
        change b.val * copySwapQubits m + off.val = w.val
        dsimp only [b, off]; rw [mul_comm]; exact Nat.div_add_mod w.val (copySwapQubits m))
      have hex : ∃ b' : Fin (3 * 2 ^ r), ∃ j : Fin (copySwapQubits m), laBlockEmb m r b' j = w :=
        ⟨b, off, hw_eq⟩
      rw [dite_eq_left hex]
      have hEq_b : hex.choose = b := by
        by_contra hne
        exact Finset.disjoint_left.mp (laBlockEmb_disjoint m r _ _ hne)
          (Finset.mem_map.mpr ⟨_, Finset.mem_univ _, hex.choose_spec.choose_spec⟩)
          (Finset.mem_map.mpr ⟨off, Finset.mem_univ _, hw_eq⟩)
      have hblk_inj {a₁ a₂ : Fin (3 * 2 ^ r)} {x₁ x₂ : Fin (copySwapQubits m)}
          (hab : a₁ = a₂) (he : laBlockEmb m r a₁ x₁ = laBlockEmb m r a₂ x₂) : x₁ = x₂ := by
        subst hab; exact (laBlockEmb m r a₁).injective he
      have hEq_off : hex.choose_spec.choose = off :=
        hblk_inj hEq_b (hex.choose_spec.choose_spec.trans hw_eq.symm)
      exact (congrArg₂ (fun (b' : Fin (3 * 2 ^ r)) (o' : Fin (copySwapQubits m)) =>
        (if hb1 : b'.val < 2 ^ r then
          mkCopySwapState m (fun u _ => d u)
            (fun p => if (copySwapTargInv m d p).val = 0 then f ⟨b'.val, hb1⟩ else false)
        else if hb2 : b'.val < 2 * 2 ^ r then
          mkCopySwapState m (fun u _ => d u)
            (fun p =>
              let q0 := copySwapTargInv m d p
              if q0.val = 0 then cb0 ⟨b'.val - 2 ^ r, by omega⟩
              else dirtyB ⟨b'.val - 2 ^ r, by omega⟩ q0)
        else
          mkCopySwapState m (fun u _ => d u)
            (fun p =>
              let q0 := copySwapTargInv m d p
              if q0.val = 0 then cs0 ⟨b'.val - 2 * 2 ^ r, by omega⟩
              else dirtyS ⟨b'.val - 2 * 2 ^ r, by omega⟩ q0)) o') hEq_b hEq_off).trans
        (by simp only [midState, hw, ↓reduceDIte, b, off]; split_ifs <;> rfl)
    · have hnot : ¬∃ b' : Fin (3 * 2 ^ r), ∃ j : Fin (copySwapQubits m),
          laBlockEmb m r b' j = w := by
        rintro ⟨b', j, hj⟩; exact hw (hj ▸ hblk_lt b' j)
      rw [dite_eq_right hnot]
      simp [after1b, midState, hw]
  let p0 : Fin (2 ^ m) := ⟨bitsToNatLE d, bitsToNatLE_lt d⟩
  have hp0_inv : copySwapTargInv m d p0 = ⟨0, Nat.two_pow_pos m⟩ := by
    have h1 : p0 = copySwapTargMap m d ⟨0, Nat.two_pow_pos m⟩ :=
      Fin.ext (copySwapTargMap_zero m d).symm
    rw [h1, copySwapTargInv_apply_map]
  have hp_ne_inv : ∀ p : Fin (2 ^ m), p ≠ p0 → (copySwapTargInv m d p).val ≠ 0 := by
    intro p hp h0; apply hp
    have h1 := copySwapTargMap_apply_inv m d p
    rw [show copySwapTargInv m d p = ⟨0, Nat.two_pow_pos m⟩ from Fin.ext h0] at h1
    exact Fin.ext (by rw [← h1, copySwapTargMap_zero])
  have hmidF (cb0 cs0 : Fin (2 ^ r) → Bool) (k : Fin (2 ^ r)) (p : Fin (2 ^ m)) :
      midState cb0 cs0 (laFTarg m r k p) = if p = p0 then f k else false := by
    simp only [midState, laFTarg, hblk_lt, ↓reduceDIte]
    have ⟨hd, hm⟩ := hblock_mk ⟨k.val, by have := k.isLt; omega⟩ (csTargWire m p)
    have hoff : (⟨(laBlockEmb m r ⟨k.val, _⟩ (csTargWire m p)).val % copySwapQubits m,
        Nat.mod_lt _ hq⟩ : Fin (copySwapQubits m)) = csTargWire m p := Fin.ext hm
    simp only [hd, hoff, k.isLt, ↓reduceDIte, mkCopySwapState_targ]
    by_cases hp : p = p0
    · subst hp; simp [hp0_inv]
    · simp [hp, hp_ne_inv p hp]
  have hmidB (cb0 cs0 : Fin (2 ^ r) → Bool) (k : Fin (2 ^ r)) (p : Fin (2 ^ m)) :
      midState cb0 cs0 (laBTarg m r k p) =
        if p = p0 then cb0 k else dirtyB k (copySwapTargInv m d p) := by
    simp only [midState, laBTarg, hblk_lt, ↓reduceDIte]
    have ⟨hd, hm⟩ := hblock_mk ⟨2 ^ r + k.val, by have := k.isLt; omega⟩ (csTargWire m p)
    have hoff : (⟨(laBlockEmb m r ⟨2 ^ r + k.val, _⟩ (csTargWire m p)).val % copySwapQubits m,
        Nat.mod_lt _ hq⟩ : Fin (copySwapQubits m)) = csTargWire m p := Fin.ext hm
    have hn1 : ¬(2 ^ r + k.val < 2 ^ r) := by omega
    have h2 : 2 ^ r + k.val < 2 * 2 ^ r := by have := k.isLt; omega
    simp only [hd, hoff, hn1, h2, ↓reduceDIte, mkCopySwapState_targ]
    have hk_eq : (⟨2 ^ r + k.val - 2 ^ r, by omega⟩ : Fin (2 ^ r)) = k := Fin.ext (by dsimp; omega)
    rw [hk_eq]
    by_cases hp : p = p0
    · subst hp; simp [hp0_inv]
    · simp [hp, hp_ne_inv p hp]
  have hmidS (cb0 cs0 : Fin (2 ^ r) → Bool) (k : Fin (2 ^ r)) (p : Fin (2 ^ m)) :
      midState cb0 cs0 (laSTarg m r k p) =
        if p = p0 then cs0 k else dirtyS k (copySwapTargInv m d p) := by
    simp only [midState, laSTarg, hblk_lt, ↓reduceDIte]
    have ⟨hd, hm⟩ := hblock_mk ⟨2 * 2 ^ r + k.val, by have := k.isLt; omega⟩ (csTargWire m p)
    have hoff : (⟨(laBlockEmb m r ⟨2 * 2 ^ r + k.val, _⟩ (csTargWire m p)).val % copySwapQubits m,
        Nat.mod_lt _ hq⟩ : Fin (copySwapQubits m)) = csTargWire m p := Fin.ext hm
    have hn1 : ¬(2 * 2 ^ r + k.val < 2 ^ r) := by omega
    have hn2 : ¬(2 * 2 ^ r + k.val < 2 * 2 ^ r) := by omega
    simp only [hd, hoff, hn1, hn2, ↓reduceDIte, mkCopySwapState_targ]
    have hk_eq : (⟨2 * 2 ^ r + k.val - 2 * 2 ^ r, by
      have : 2 * 2 ^ r + k.val < 3 * 2 ^ r := by have := k.isLt; omega
      omega⟩ : Fin (2 ^ r)) = k := Fin.ext (by dsimp; omega)
    rw [hk_eq]
    by_cases hp : p = p0
    · subst hp; simp [hp0_inv]
    · simp [hp, hp_ne_inv p hp]
  have hmidC (cb0 cs0 : Fin (2 ^ r) → Bool) (k : Fin (2 ^ r)) (p : Fin (2 ^ m)) :
      midState cb0 cs0 (laCWire m r k p) = false := by
    have hnot : ¬((laCWire m r k p).val < 3 * 2 ^ r * copySwapQubits m) := by
      simp only [laCWire]; omega
    simp [midState, hnot]
  let amp : Fin (2 ^ (m + r)) → Bool × Bool → ℂ := fun idx y =>
    if pairP m r idx = p0 then
      if f (pairK m r idx) then synth2Amp (ops p0 (pairK m r idx)) (b0 (pairK m r idx))
        (s0 (pairK m r idx)) y.1 y.2
      else if y.1 = b0 (pairK m r idx) ∧ y.2 = s0 (pairK m r idx) then 1 else 0
    else if y.1 = midState b0 s0 (laBTarg m r (pairK m r idx) (pairP m r idx)) ∧
        y.2 = midState b0 s0 (laSTarg m r (pairK m r idx) (pairP m r idx)) then 1 else 0
  let out4 : Fin (2 ^ (m + r)) → Bool × Bool → (Fin 4 → Bool) := fun idx y j =>
    match j with
    | ⟨0, _⟩ => if pairP m r idx = p0 then f (pairK m r idx) else false
    | ⟨1, _⟩ => y.1
    | ⟨2, _⟩ => y.2
    | ⟨3, _⟩ => false
  have hs3 : (laStage3 m r L ops).eval (ket (midState b0 s0)) =
      ∑ y : Fin (2 ^ r) → Bool × Bool,
        (∏ k : Fin (2 ^ r),
          if f k then synth2Amp (ops p0 k) (b0 k) (s0 k) (y k).1 (y k).2
          else if (y k).1 = b0 k ∧ (y k).2 = s0 k then 1 else 0) •
        ket (midState (fun k => (y k).1) (fun k => (y k).2)) := by
    have ht := eval_parallelSpacetimeTight_mapWires_tensor (α := Bool × Bool) (60 * L)
      (fun idx => laSynth4 (ops (pairP m r idx) (pairK m r idx)))
      (laQuadEmb m r) (laQuadEmb_disjoint m r)
      (fun idx => by
        rw [laSynth4, SpacetimeCircuit.depth_ofCircuit]
        exact (synthOpsToControlledCircuit_length_le 0 1 2 3 _ _ _ _ _ _ _).trans
          (Nat.mul_le_mul_left 60 (hlen _ _)))
      (midState b0 s0) amp out4 (fun idx => by
        have h0 : (midState b0 s0 ∘ laQuadEmb m r idx) 0 =
            if pairP m r idx = p0 then f (pairK m r idx) else false :=
          hmidF b0 s0 (pairK m r idx) (pairP m r idx)
        have h1 : (midState b0 s0 ∘ laQuadEmb m r idx) 1 =
            midState b0 s0 (laBTarg m r (pairK m r idx) (pairP m r idx)) := rfl
        have h2 : (midState b0 s0 ∘ laQuadEmb m r idx) 2 =
            midState b0 s0 (laSTarg m r (pairK m r idx) (pairP m r idx)) := rfl
        have h3 : (midState b0 s0 ∘ laQuadEmb m r idx) 3 = false :=
          hmidC b0 s0 (pairK m r idx) (pairP m r idx)
        simp only [laSynth4, SpacetimeCircuit.eval_eq, SpacetimeCircuit.toCircuit_ofCircuit]
        rw [eval_synthOpsToControlledCircuit_ket 0 1 2 3 _ _ _ _ _ _
          (ops (pairP m r idx) (pairK m r idx)) _ h3, h0]
        by_cases hrun : (if pairP m r idx = p0 then f (pairK m r idx) else false) = true
        · have hp : pairP m r idx = p0 := by by_contra hne; simp [hne] at hrun
          have hfk : f (pairK m r idx) = true := by simpa [hp] using hrun
          rw [ite_eq_left hrun]
          let e24 : Fin 2 ↪ Fin 4 :=
            { toFun := fun j => if j.val = 0 then 1 else 2
              inj' := fun a b h => by fin_cases a <;> fin_cases b <;> simp_all }
          have hmap : synthOpsToCircuit 1 2 (by decide) (ops (pairP m r idx) (pairK m r idx)) =
              (synthOpsToCircuit 0 1 (by decide)
                (ops (pairP m r idx) (pairK m r idx))).mapWires e24 := by
            have hw10 : (wire1 (0 : Fin 2)).trans e24 = wire1 (1 : Fin 4) := by
              ext j; fin_cases j; rfl
            have hw11 : (wire1 (1 : Fin 2)).trans e24 = wire1 (2 : Fin 4) := by
              ext j; fin_cases j; rfl
            have hw201 : (wire2 (0 : Fin 2) 1 (by decide)).trans e24 =
                wire2 (1 : Fin 4) 2 (by decide) := by
              ext j; fin_cases j <;> rfl
            have hw210 : (wire2 (1 : Fin 2) 0 (by decide)).trans e24 =
                wire2 (2 : Fin 4) 1 (by decide) := by
              ext j; fin_cases j <;> rfl
            have hop : ∀ op : SynthOp, op.toCircuit 1 2 (by decide) =
                (op.toCircuit 0 1 (by decide)).mapWires e24 := by
              intro op; cases op <;>
                simp [SynthOp.toCircuit_H1, SynthOp.toCircuit_S1, SynthOp.toCircuit_X0,
                  SynthOp.toCircuit_X1, SynthOp.toCircuit_CNOT01, SynthOp.toCircuit_CNOT10,
                  SynthOp.toCircuit_CS, SynthOp.toCircuit_Omega, circuitX_eq, circuitCS_eq,
                  circuitTdag_eq, circuitOmega_eq, Circuit.mapWires, PlacedGate.mapWires,
                  place1_eq, place2_eq, hw10, hw11, hw201, hw210]
            induction (ops (pairP m r idx) (pairK m r idx)) with
            | nil => rfl
            | cons op rest ih =>
              simp only [synthOpsToCircuit_eq, List.map_cons, List.flatten_cons,
                Circuit.mapWires] at ih ⊢
              rw [List.map_append, ← ih]
              exact congrArg (· ++ _) (hop op)
          have hket : ket (midState b0 s0 ∘ laQuadEmb m r idx) =
              embedKet e24 (midState b0 s0 ∘ laQuadEmb m r idx)
                (ket (fun j : Fin 2 =>
                  if j.val = 0 then b0 (pairK m r idx) else s0 (pairK m r idx))) := by
            rw [embedKet_ket]; congr 1; funext j
            fin_cases j
            · have hn : ¬∃ a : Fin 2, e24 a = 0 := by
                rintro ⟨a, ha⟩; fin_cases a <;> simp [e24] at ha
              change (midState b0 s0 ∘ laQuadEmb m r idx) 0 = embedState e24 _ _ 0
              rw [embedState_apply_not_mem _ _ _ _ hn]
            · change (midState b0 s0 ∘ laQuadEmb m r idx) 1 = embedState e24 _ _ (e24 0)
              rw [embedState_apply_emb]
              change midState b0 s0 (laBTarg m r (pairK m r idx) (pairP m r idx)) =
                b0 (pairK m r idx)
              rw [hmidB, ite_eq_left hp]
            · change (midState b0 s0 ∘ laQuadEmb m r idx) 2 = embedState e24 _ _ (e24 1)
              rw [embedState_apply_emb]
              change midState b0 s0 (laSTarg m r (pairK m r idx) (pairP m r idx)) =
                s0 (pairK m r idx)
              rw [hmidS, ite_eq_left hp]
            · have hn : ¬∃ a : Fin 2, e24 a = 3 := by
                rintro ⟨a, ha⟩; fin_cases a <;> simp [e24] at ha
              change (midState b0 s0 ∘ laQuadEmb m r idx) 3 = embedState e24 _ _ 3
              rw [embedState_apply_not_mem _ _ _ _ hn]
          rw [hmap, hket, Circuit.eval_mapWires_embedKet]
          set ψ2 := Circuit.eval (synthOpsToCircuit 0 1 (by decide)
              (ops (pairP m r idx) (pairK m r idx)))
            (ket (fun j : Fin 2 =>
              if j.val = 0 then b0 (pairK m r idx) else s0 (pairK m r idx)))
          have hexp : ψ2 = ∑ y : Bool × Bool,
              ψ2.ofLp (fun j : Fin 2 => if j.val = 0 then y.1 else y.2) •
              ket (fun j : Fin 2 => if j.val = 0 then y.1 else y.2) := by
            ext z
            change ψ2.ofLp z = (∑ y : Bool × Bool,
              ψ2.ofLp (fun j : Fin 2 => if j.val = 0 then y.1 else y.2) •
              ket (fun j : Fin 2 => if j.val = 0 then y.1 else y.2)).ofLp z
            rw [WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_eq_single (z 0, z 1)]
            · have hz : (fun j : Fin 2 => if j.val = 0 then z 0 else z 1) = z := by
                funext j; fin_cases j <;> rfl
              simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, ket_apply, hz,
                ↓reduceIte, mul_one]
            · intro y _ hne
              have hne' : z ≠ fun j : Fin 2 => if j.val = 0 then y.1 else y.2 := by
                intro hEq; apply hne; ext
                · simpa using (congrFun hEq 0).symm
                · simpa using (congrFun hEq 1).symm
              simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, ket_apply, hne',
                ↓reduceIte, mul_zero]
            · intro h; exact False.elim (h (Finset.mem_univ _))
          rw [hexp, map_sum]
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [map_smul, embedKet_ket]
          congr 1
          · simp only [amp, hp, hfk, ↓reduceIte, synth2Amp, ψ2]
          · congr 1; funext j; fin_cases j
            · have hn : ¬∃ a : Fin 2, e24 a = 0 := by
                rintro ⟨a, ha⟩; fin_cases a <;> simp [e24] at ha
              change embedState e24 _ _ 0 = out4 idx y 0
              rw [embedState_apply_not_mem _ _ _ _ hn, h0]
            · change embedState e24 _ _ (e24 0) = out4 idx y 1
              rw [embedState_apply_emb]; rfl
            · change embedState e24 _ _ (e24 1) = out4 idx y 2
              rw [embedState_apply_emb]; rfl
            · have hn : ¬∃ a : Fin 2, e24 a = 3 := by
                rintro ⟨a, ha⟩; fin_cases a <;> simp [e24] at ha
              change embedState e24 _ _ 3 = out4 idx y 3
              rw [embedState_apply_not_mem _ _ _ _ hn, h3]
        · rw [ite_eq_right hrun]
          let y0 : Bool × Bool :=
            (midState b0 s0 (laBTarg m r (pairK m r idx) (pairP m r idx)),
             midState b0 s0 (laSTarg m r (pairK m r idx) (pairP m r idx)))
          rw [Finset.sum_eq_single y0]
          · have hamp1 : amp idx y0 = 1 := by
              by_cases hp : pairP m r idx = p0
              · have hfk : f (pairK m r idx) = false :=
                  Bool.eq_false_iff.mpr (by simpa [hp] using hrun)
                simp [amp, y0, hp, hfk, hmidB, hmidS]
              · simp [amp, y0, hp]
            rw [hamp1, one_smul]
            congr 1; funext j; fin_cases j
            · change (midState b0 s0 ∘ laQuadEmb m r idx) 0 = out4 idx y0 0
              rw [h0]
            · change (midState b0 s0 ∘ laQuadEmb m r idx) 1 = out4 idx y0 1
              rw [h1]
            · change (midState b0 s0 ∘ laQuadEmb m r idx) 2 = out4 idx y0 2
              rw [h2]
            · change (midState b0 s0 ∘ laQuadEmb m r idx) 3 = out4 idx y0 3
              rw [h3]
          · intro y _ hne
            have hamp0 : amp idx y = 0 := by
              by_cases hp : pairP m r idx = p0
              · have hfk : f (pairK m r idx) = false :=
                  Bool.eq_false_iff.mpr (by simpa [hp] using hrun)
                have hne' : ¬(y.1 = b0 (pairK m r idx) ∧ y.2 = s0 (pairK m r idx)) := by
                  intro ⟨h1', h2'⟩; apply hne; ext <;> simp [y0, hmidB, hmidS, hp, h1', h2']
                simp [amp, hp, hfk, hne']
              · have hne' : ¬(y.1 = y0.1 ∧ y.2 = y0.2) := fun ⟨h1', h2'⟩ => hne (Prod.ext h1' h2')
                simp only [amp, hp, ↓reduceIte, y0] at hne' ⊢
                simp [hne']
            rw [hamp0, zero_smul]
          · intro h; exact False.elim (h (Finset.mem_univ _)))
    rw [laStage3, ht]
    let S : Finset (Fin (2 ^ (m + r)) → Bool × Bool) := Finset.univ.filter fun as =>
      ∀ idx : Fin (2 ^ (m + r)), pairP m r idx ≠ p0 →
        as idx = (midState b0 s0 (laBTarg m r (pairK m r idx) (pairP m r idx)),
          midState b0 s0 (laSTarg m r (pairK m r idx) (pairP m r idx)))
    rw [← Finset.sum_subset (Finset.subset_univ S)]
    · let emb (y : Fin (2 ^ r) → Bool × Bool) : Fin (2 ^ (m + r)) → Bool × Bool := fun idx =>
        if pairP m r idx = p0 then y (pairK m r idx)
        else (midState b0 s0 (laBTarg m r (pairK m r idx) (pairP m r idx)),
          midState b0 s0 (laSTarg m r (pairK m r idx) (pairP m r idx)))
      let proj (as : Fin (2 ^ (m + r)) → Bool × Bool) : Fin (2 ^ r) → Bool × Bool := fun k =>
        as (pairIdx m r p0 k)
      refine Finset.sum_nbij' proj emb ?_ ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro y _
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
        intro idx hne; simp [emb, hne]
      · intro as has
        have hS := (Finset.mem_filter.mp has).2
        funext idx
        by_cases hp : pairP m r idx = p0
        · simp only [emb, hp, ↓reduceIte, proj]
          rw [← hp, pairIdx_pairP_pairK]
        · simp only [emb, hp, ↓reduceIte]; exact (hS idx hp).symm
      · intro y _
        funext k; simp [proj, emb, pairP_pairIdx, pairK_pairIdx]
      · intro as has
        have hS := (Finset.mem_filter.mp has).2
        congr 1
        · let T : Finset (Fin (2 ^ (m + r))) := Finset.univ.filter fun idx => pairP m r idx = p0
          rw [← Finset.prod_subset (Finset.subset_univ T)]
          · refine Finset.prod_nbij' (pairK m r) (pairIdx m r p0) ?_ ?_ ?_ ?_ ?_
            · intro _ _; exact Finset.mem_univ _
            · intro k _; simp [T, pairP_pairIdx]
            · intro idx hidx
              have hp := (Finset.mem_filter.mp hidx).2
              rw [← hp, pairIdx_pairP_pairK]
            · intro k _; exact pairK_pairIdx m r p0 k
            · intro idx hidx
              have hp := (Finset.mem_filter.mp hidx).2
              have hidx_eq : pairIdx m r p0 (pairK m r idx) = idx := by
                rw [← hp, pairIdx_pairP_pairK]
              simp only [amp, hp, ↓reduceIte, proj, hidx_eq]
          · intro idx _ hnot
            have hne : pairP m r idx ≠ p0 := by simpa [T] using hnot
            simp only [amp, hne, ↓reduceIte, hS idx hne, and_self]
        · congr 1; funext w
          by_cases hhit : ∃ idx : Fin (2 ^ (m + r)), ∃ j : Fin 4, laQuadEmb m r idx j = w
          · rw [dite_eq_left hhit]
            set idx := hhit.choose
            set j := hhit.choose_spec.choose
            have hjw : laQuadEmb m r idx j = w := hhit.choose_spec.choose_spec
            have hmw : midState (fun k => (proj as k).1) (fun k => (proj as k).2) w =
                midState (fun k => (proj as k).1) (fun k => (proj as k).2)
                  (laQuadEmb m r idx j) :=
              congrArg (midState (fun k => (proj as k).1) (fun k => (proj as k).2)) hjw.symm
            rw [hmw]
            have hj0123 : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by
              match j with
              | ⟨0, _⟩ => left; rfl
              | ⟨1, _⟩ => right; left; rfl
              | ⟨2, _⟩ => right; right; left; rfl
              | ⟨3, _⟩ => right; right; right; rfl
            rcases hj0123 with hj0 | hj1 | hj2 | hj3
            · rw [hj0]
              change (if pairP m r idx = p0 then f (pairK m r idx) else false) =
                midState (fun k => (proj as k).1) (fun k => (proj as k).2)
                  (laFTarg m r (pairK m r idx) (pairP m r idx))
              exact (hmidF (fun k => (proj as k).1) (fun k => (proj as k).2)
                (pairK m r idx) (pairP m r idx)).symm
            · rw [hj1]
              change (as idx).1 = midState (fun k => (proj as k).1) (fun k => (proj as k).2)
                (laBTarg m r (pairK m r idx) (pairP m r idx))
              rw [hmidB (fun k => (proj as k).1) (fun k => (proj as k).2)]
              by_cases hp : pairP m r idx = p0
              · rw [ite_eq_left hp]
                have hidx_eq : pairIdx m r p0 (pairK m r idx) = idx := by
                  rw [← hp, pairIdx_pairP_pairK]
                simp only [proj, hidx_eq]
              · rw [ite_eq_right hp, hS idx hp]
                dsimp only
                rw [hmidB b0 s0, ite_eq_right hp]
            · rw [hj2]
              change (as idx).2 = midState (fun k => (proj as k).1) (fun k => (proj as k).2)
                (laSTarg m r (pairK m r idx) (pairP m r idx))
              rw [hmidS (fun k => (proj as k).1) (fun k => (proj as k).2)]
              by_cases hp : pairP m r idx = p0
              · rw [ite_eq_left hp]
                have hidx_eq : pairIdx m r p0 (pairK m r idx) = idx := by
                  rw [← hp, pairIdx_pairP_pairK]
                simp only [proj, hidx_eq]
              · rw [ite_eq_right hp, hS idx hp]
                dsimp only
                rw [hmidS b0 s0, ite_eq_right hp]
            · rw [hj3]
              change false = midState (fun k => (proj as k).1) (fun k => (proj as k).2)
                (laCWire m r (pairK m r idx) (pairP m r idx))
              exact (hmidC (fun k => (proj as k).1) (fun k => (proj as k).2)
                (pairK m r idx) (pairP m r idx)).symm
          · rw [dite_eq_right hhit]
            by_cases hw : w.val < 3 * 2 ^ r * copySwapQubits m
            · have hlt_off : w.val % copySwapQubits m < 2 ^ m - 1 := by
                by_contra hge; push Not at hge
                let b := w.val / copySwapQubits m
                let p_val := w.val % copySwapQubits m - (2 ^ m - 1)
                have hmod := Nat.mod_lt w.val hq
                have hp_lt : p_val < 2 ^ m := by
                  dsimp only [p_val]
                  have hpos := Nat.two_pow_pos m
                  simp only [copySwapQubits_eq] at hmod ⊢
                  omega
                have hblt : b < 3 * 2 ^ r := Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hw)
                let k_val := if b < 2 ^ r then b else if b < 2 * 2 ^ r then b - 2 ^ r
                  else b - 2 * 2 ^ r
                have hk_lt : k_val < 2 ^ r := by dsimp only [k_val]; split_ifs <;> omega
                let idx := pairIdx m r ⟨p_val, hp_lt⟩ ⟨k_val, hk_lt⟩
                apply hhit
                refine ⟨idx, if b < 2 ^ r then 0 else if b < 2 * 2 ^ r then 1 else 2, Fin.ext ?_⟩
                split_ifs with hb1 hb2
                · change (laFTarg m r (pairK m r idx) (pairP m r idx)).val = w.val
                  change (pairK m r idx).val * copySwapQubits m +
                    (2 ^ m - 1 + (pairP m r idx).val) = w.val
                  simp only [idx, pairP_pairIdx, pairK_pairIdx, k_val, hb1, ↓reduceIte, p_val]
                  have hdm := Nat.div_add_mod w.val (copySwapQubits m)
                  dsimp only [b] at hdm ⊢; rw [mul_comm] at hdm; omega
                · change (laBTarg m r (pairK m r idx) (pairP m r idx)).val = w.val
                  change (2 ^ r + (pairK m r idx).val) * copySwapQubits m +
                    (2 ^ m - 1 + (pairP m r idx).val) = w.val
                  simp only [idx, pairP_pairIdx, pairK_pairIdx, k_val, hb1, hb2, ↓reduceIte, p_val]
                  have hdm := Nat.div_add_mod w.val (copySwapQubits m)
                  dsimp only [b] at hdm ⊢; rw [mul_comm] at hdm
                  have hsub : 2 ^ r + (w.val / copySwapQubits m - 2 ^ r) =
                      w.val / copySwapQubits m := by omega
                  rw [hsub]; omega
                · change (laSTarg m r (pairK m r idx) (pairP m r idx)).val = w.val
                  change (2 * 2 ^ r + (pairK m r idx).val) * copySwapQubits m +
                    (2 ^ m - 1 + (pairP m r idx).val) = w.val
                  simp only [idx, pairP_pairIdx, pairK_pairIdx, k_val, hb1, hb2, ↓reduceIte, p_val]
                  have hdm := Nat.div_add_mod w.val (copySwapQubits m)
                  dsimp only [b] at hdm ⊢; rw [mul_comm] at hdm
                  have hsub : 2 * 2 ^ r + (w.val / copySwapQubits m - 2 * 2 ^ r) =
                      w.val / copySwapQubits m := by omega
                  rw [hsub]; omega
              simp only [midState, hw, ↓reduceDIte]
              split_ifs <;> simp [mkCopySwapState_apply, hlt_off]
            · simp [midState, hw]
    · intro as _ hnot
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_forall] at hnot
      rcases hnot with ⟨idx, hne, hne_val⟩
      have hne_and : ¬((as idx).1 = midState b0 s0 (laBTarg m r (pairK m r idx) (pairP m r idx)) ∧
          (as idx).2 = midState b0 s0 (laSTarg m r (pairK m r idx) (pairP m r idx))) :=
        fun ⟨h1', h2'⟩ => hne_val (Prod.ext h1' h2')
      have h0 : ∏ i : Fin (2 ^ (m + r)), amp i (as i) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ idx) (by simp [amp, hne, hne_and])
      rw [h0, zero_smul]
  have h45 : ∀ cb0 cs0 : Fin (2 ^ r) → Bool,
      ((laStage1b m r).append (laStage5b m r)).eval ((laStage4 m r).eval (ket (midState cb0 cs0))) =
        ket (mkLoadfApproxState m r d f cb0 cs0 dirtyB dirtyS) := by
    intro cb0 cs0
    rw [← h12 cb0 cs0, SpacetimeCircuit.eval_append]
    have h24 : (laStage4 m r).eval ((laStage2 m r).eval
        ((laStage1b m r).eval ((laStage1a m r).eval
          (ket (mkLoadfApproxState m r d f cb0 cs0 dirtyB dirtyS))))) =
        (laStage1b m r).eval ((laStage1a m r).eval
          (ket (mkLoadfApproxState m r d f cb0 cs0 dirtyB dirtyS))) :=
      eval_parallelSpacetimeTight_inv _ _ _ _ _ _ _ _
        (fun _ => by rw [SpacetimeCircuit.depth_mapWires, depth_copySwapCircuit, fredkinDepth_eq])
        (fun _ => by rw [SpacetimeCircuit.depth_mapWires, depth_copySwapCircuitInv])
        (fun b ξ => by
          refine SpacetimeCircuit.eval_inv_of_ket _ _ (fun x => ?_) ξ
          have hk : ket x = embedKet (laBlockEmb m r b) x (ket (x ∘ laBlockEmb m r b)) := by
            rw [embedKet_ket, embedState_self]
          conv_lhs => rw [hk]
          rw [SpacetimeCircuit.eval_mapWires_embedKet, SpacetimeCircuit.eval_mapWires_embedKet,
            eval_copySwapCircuitInv_copySwapCircuit, ← hk]) _
    have h1b_inv : ∀ φ, (laStage1b m r).eval ((laStage1b m r).eval φ) = φ := fun φ =>
      eval_parallelSpacetimeTight_inv 1 1 _ _ _ _ _ _
        (fun _ => by rw [SpacetimeCircuit.depth_mapWires]; simp [cnot2SC,
          SpacetimeCircuit.depth_ofCircuit])
        (fun _ => by rw [SpacetimeCircuit.depth_mapWires]; simp [cnot2SC,
          SpacetimeCircuit.depth_ofCircuit])
        (fun idx ξ => by
          refine SpacetimeCircuit.eval_inv_of_ket _ _ (fun x => ?_) ξ
          have hk : ket x = embedKet (laBSAddrEmb m r idx) x (ket (x ∘ laBSAddrEmb m r idx)) := by
            rw [embedKet_ket, embedState_self]
          conv_lhs => rw [hk]
          rw [SpacetimeCircuit.eval_mapWires_embedKet, SpacetimeCircuit.eval_mapWires_embedKet]
          have hc : cnot2SC.eval (cnot2SC.eval (ket (x ∘ laBSAddrEmb m r idx))) =
              ket (x ∘ laBSAddrEmb m r idx) := by
            simp only [cnot2SC, SpacetimeCircuit.eval_eq, SpacetimeCircuit.toCircuit_ofCircuit,
              Circuit.eval_cons, Circuit.eval_nil, place2_cnot_eval_ket]
            congr 1; funext j; fin_cases j <;> simp
          rw [hc, ← hk]) φ
    have h1a5b : ∀ φ, (laStage5b m r).eval ((laStage1a m r).eval φ) = φ := fun φ =>
      eval_parallelSpacetimeTight_inv _ _ _ _ _ _ _ _
        (fun _ => by rw [SpacetimeCircuit.depth_mapWires, depth_copyCircuit])
        (fun _ => by rw [SpacetimeCircuit.depth_mapWires, depth_copyCircuitInv])
        (fun u ξ => by
          refine SpacetimeCircuit.eval_inv_of_ket _ _ (fun x => ?_) ξ
          have hk : ket x = embedKet (laCopyEmb m r u) x (ket (x ∘ laCopyEmb m r u)) := by
            rw [embedKet_ket, embedState_self]
          conv_lhs => rw [hk]
          rw [SpacetimeCircuit.eval_mapWires_embedKet, SpacetimeCircuit.eval_mapWires_embedKet,
            eval_copyCircuitInv_copyCircuit, ← hk]) φ
    rw [h24, h1b_inv, h1a5b]
  simp only [cloadfApproxCircuit, SpacetimeCircuit.eval_append]
  rw [h12 b0 s0, hs3, map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [map_smul, map_smul, map_smul, ← SpacetimeCircuit.eval_append,
    h45 (fun k => (y k).1) (fun k => (y k).2)]

end Papers.arxiv_2303_02131
