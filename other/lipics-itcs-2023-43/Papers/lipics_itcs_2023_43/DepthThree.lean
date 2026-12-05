module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Natalia Dobrokhotova-Maikova, Alexander
   Kozachinskiy, and Vladimir Podolskii, "Constant-Depth Sorting Networks", lipics-itcs-2023-43,
   DOI: https://doi.org/10.4230/LIPIcs.ITCS.2023.43. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.lipics_itcs_2023_43.DepthLeTwo
public import Papers.lipics_itcs_2023_43.Cubes
import Mathlib.Tactic.FinCases

/-!
# Sorting Networks of Depth 3 and Theorem 8

This module formalizes Section 3 of "Constant-Depth Sorting Networks" (Dobrokhotova-Maikova,
Kozachinskiy, and Podolskii; LIPIcs ITCS 2023): the modified Batcher upper bound, the lower
bound via the Cubes Problem (`Cubes.lean`), and the tight characterization of minimal arity at
depth 3 (repaired Theorem 8 for `n ≥ 3` together with the explicit `n = 2` discrepancy).

## Main definitions

* `layerOfFun f`: the comparator layer partitioning `Fin n` by fibers of `f`.
* `batcherMod3 m`: the modified Batcher depth-3 sorting network on `2 * m` inputs with arity at most
  `max m 2`.

## Main results

* `sorts_batcherMod3` and `exists_sorts_depth_three`: depth-3 sorting networks exist of arity at
  most `if n = 2 then 2 else ⌈n / 2⌉`.
* `depth_three_lower_bound`: for `n ≥ 3`, if the first two layers have arity `< ⌈n / 2⌉`, then the
  last layer has arity `≥ ⌊n / 2⌋ + 2`.
* `theorem_8_n_eq_two`: refutes arity `≤ 1` at `n = 2, d = 3`.
* `depth_three_min_arity`: repaired **Theorem 8** for `n ≥ 3` (minimal arity is `⌈n / 2⌉`).
* `depth_three_min_arity_exact`: exact minimal arity for all `n` is `if n = 2 then 2 else ⌈n / 2⌉`.
-/

public section

namespace Papers.lipics_itcs_2023_43

section LayerOfFun

/-- Partition `Fin n` into comparator parts given by the fibers of `f : Fin n → κ`. -/
@[expose] def layerOfFun {n : ℕ} {κ : Type*} [DecidableEq κ] (f : Fin n →
  κ) : ComparatorLayer n where
  parts := Finset.univ.image fun i : Fin n => Finset.univ.filter fun j : Fin n => f j = f i
  supIndep := by
    rw [Finset.supIndep_iff_pairwiseDisjoint]
    intro A hA B hB hAB
    rw [Finset.mem_coe, Finset.mem_image] at hA hB
    obtain ⟨iA, _, rfl⟩ := hA
    obtain ⟨iB, _, rfl⟩ := hB
    rw [Function.onFun, Finset.disjoint_left]
    intro x hxA hxB
    simp only [id_eq, Finset.mem_filter, Finset.mem_univ, true_and] at hxA hxB
    exact hAB (Finset.ext fun j => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h => h.trans (hxA.symm.trans hxB), fun h => h.trans (hxB.symm.trans hxA)⟩)
  sup_parts := by
    ext i
    simp only [Finset.mem_sup, id_eq, Finset.mem_image, Finset.mem_univ, true_and, iff_true]
    exact ⟨_, ⟨i, rfl⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
  bot_notMem := by
    intro h
    rw [Finset.mem_image] at h
    obtain ⟨i, _, hi⟩ := h
    have himem : i ∈ (⊥ : Finset (Fin n)) :=
      hi ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
    exact Finset.notMem_empty i himem

theorem layerOfFun_part {n : ℕ} {κ : Type*} [DecidableEq κ] (f : Fin n → κ) (i : Fin n) :
    (layerOfFun f).part i = Finset.univ.filter fun j : Fin n => f j = f i := by
  have hmem : Finset.univ.filter (fun j : Fin n => f j = f i) ∈ (layerOfFun f).parts := by
    rw [layerOfFun, Finset.mem_image]
    exact ⟨i, Finset.mem_univ _, rfl⟩
  exact (layerOfFun f).part_eq_of_mem hmem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)

theorem layerArity_layerOfFun_le {n k : ℕ} {κ : Type*} [DecidableEq κ] (f : Fin n → κ)
    (hk : ∀ i : Fin n, (Finset.univ.filter fun j : Fin n => f j = f i).card ≤ k) :
    layerArity (layerOfFun f) ≤ k := by
  rw [layerArity_le_iff]
  intro I hI
  rw [layerOfFun, Finset.mem_image] at hI
  obtain ⟨i, _, rfl⟩ := hI
  exact hk i

theorem applyLayer_layerOfFun_bool_eq_false_iff {n : ℕ} {κ : Type*} [DecidableEq κ]
    (f : Fin n → κ) (b : Fin n → Bool) (i : Fin n) :
    applyLayer (layerOfFun f) b i = false ↔
      (Finset.univ.filter fun j : Fin n => f j = f i ∧ j < i).card <
        (Finset.univ.filter fun j : Fin n => f j = f i ∧ b j = false).card := by
  have hP := (layerOfFun f).part_mem.mpr (Finset.mem_univ i)
  have hi := (layerOfFun f).mem_part (Finset.mem_univ i)
  rw [applyLayer_bool_eq_false_iff (layerOfFun f) b hP hi, layerOfFun_part]
  have h1 : ((Finset.univ.filter fun j : Fin n => f j = f i).filter (· < i)).card =
      (Finset.univ.filter fun j : Fin n => f j = f i ∧ j < i).card :=
    congrArg Finset.card (Finset.ext fun j => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and])
  have h2 : ((Finset.univ.filter fun j : Fin n => f j = f i).filter (fun j => b j = false)).card =
      (Finset.univ.filter fun j : Fin n => f j = f i ∧ b j = false).card :=
    congrArg Finset.card (Finset.ext fun j => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and])
  rw [h1, h2]

end LayerOfFun

section DepthThreeUpperBound

private lemma card_range_filter_mod_two_zero (z : ℕ) :
    ((Finset.range z).filter fun c => c % 2 = 0).card = (z + 1) / 2 := by
  induction z with
  | zero => simp
  | succ z ih =>
    rw [Finset.range_add_one, Finset.filter_insert]
    split_ifs with hz
    · rw [Finset.card_insert_of_notMem (by simp), ih]
      omega
    · rw [ih]
      omega

private lemma card_range_filter_mod_two_one (z : ℕ) :
    ((Finset.range z).filter fun c => c % 2 = 1).card = z / 2 := by
  induction z with
  | zero => simp
  | succ z ih =>
    rw [Finset.range_add_one, Finset.filter_insert]
    split_ifs with hz
    · rw [Finset.card_insert_of_notMem (by simp), ih]
      omega
    · rw [ih]
      omega

/-- Modified Batcher depth-3 sorting network on `2 * m` wires.
Wires `2 * c` and `2 * c + 1` form column `c`; layer 0 sorts the two rows `j % 2`, layer 1 sorts
`T₀` and `T₁` given by `(j / 2 + j % 2) % 2`, and layer 2 sorts each column `j / 2`. -/
def batcherMod3 (m : ℕ) : SortingNetwork (2 * m) 3 where
  layers a :=
    match a with
    | ⟨0, _⟩ => layerOfFun fun j : Fin (2 * m) => j.val % 2
    | ⟨1, _⟩ => layerOfFun fun j : Fin (2 * m) => (j.val / 2 + j.val % 2) % 2
    | ⟨2, _⟩ => layerOfFun fun j : Fin (2 * m) => j.val / 2

theorem arity_batcherMod3_le (m : ℕ) : (batcherMod3 m).arity ≤ max m 2 := by
  rw [SortingNetwork.arity_le_iff]
  intro a I hI
  fin_cases a
  · dsimp [batcherMod3, layerOfFun] at hI
    rw [Finset.mem_image] at hI
    obtain ⟨i, _, rfl⟩ := hI
    have hcard : (Finset.univ.filter fun j : Fin (2 * m) => j.val % 2 = i.val % 2).card = m := by
      refine (Finset.card_bij
        (s := Finset.univ.filter fun j : Fin (2 * m) => j.val % 2 = i.val % 2)
        (t := (Finset.univ : Finset (Fin m)))
        (fun j _ => ⟨j.val / 2, by omega⟩) ?_ ?_ ?_).trans (Finset.card_fin m)
      · intro j _
        exact Finset.mem_univ _
      · intro j₁ hj₁ j₂ hj₂ heq
        rw [Finset.mem_filter] at hj₁ hj₂
        have hd := congrArg Fin.val heq
        simp only at hd
        exact Fin.ext (by omega)
      · intro c _
        refine ⟨⟨2 * c.val + i.val % 2, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          by dsimp; omega⟩, Fin.ext (by dsimp; omega)⟩
    rw [hcard]
    exact le_max_left m 2
  · dsimp [batcherMod3, layerOfFun] at hI
    rw [Finset.mem_image] at hI
    obtain ⟨i, _, rfl⟩ := hI
    set p := (i.val / 2 + i.val % 2) % 2
    have hp : p < 2 := Nat.mod_lt _ (by decide)
    have hcard : (Finset.univ.filter fun j : Fin (2 * m) =>
        (j.val / 2 + j.val % 2) % 2 = p).card = m := by
      refine (Finset.card_bij
        (s := Finset.univ.filter fun j : Fin (2 * m) => (j.val / 2 + j.val % 2) % 2 = p)
        (t := (Finset.univ : Finset (Fin m)))
        (fun j _ => ⟨j.val / 2, by omega⟩) ?_ ?_ ?_).trans (Finset.card_fin m)
      · intro j _
        exact Finset.mem_univ _
      · intro j₁ hj₁ j₂ hj₂ heq
        rw [Finset.mem_filter] at hj₁ hj₂
        have hd := congrArg Fin.val heq
        simp only at hd
        have hmod1 : j₁.val % 2 < 2 := Nat.mod_lt _ (by decide)
        have hmod2 : j₂.val % 2 < 2 := Nat.mod_lt _ (by decide)
        have hd1 : (j₁.val / 2 + j₁.val % 2) % 2 = (j₂.val / 2 + j₂.val % 2) % 2 :=
          hj₁.2.trans hj₂.2.symm
        exact Fin.ext (by omega)
      · intro c _
        refine ⟨⟨2 * c.val + (c.val + p) % 2, by omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            dsimp
            have hmod : (c.val + p) % 2 < 2 := Nat.mod_lt _ (by decide)
            omega⟩,
          Fin.ext (by dsimp; omega)⟩
    rw [hcard]
    exact le_max_left m 2
  · dsimp [batcherMod3, layerOfFun] at hI
    rw [Finset.mem_image] at hI
    obtain ⟨i, _, rfl⟩ := hI
    have hsub : (Finset.univ.filter fun j : Fin (2 * m) => j.val / 2 = i.val / 2).card ≤ 2 := by
      have hsub' : Finset.univ.filter (fun j : Fin (2 * m) => j.val / 2 = i.val / 2) ⊆
          {⟨2 * (i.val / 2), by omega⟩, ⟨2 * (i.val / 2) + 1, by omega⟩} := by
        intro j hj
        rw [Finset.mem_filter] at hj
        rw [Finset.mem_insert, Finset.mem_singleton]
        by_cases hmod : j.val % 2 = 0
        · left; exact Fin.ext (by dsimp; omega)
        · right; exact Fin.ext (by dsimp; omega)
      exact (Finset.card_le_card hsub').trans (Finset.card_le_two)
    exact hsub.trans (le_max_right m 2)

theorem sorts_batcherMod3 (m : ℕ) : (batcherMod3 m).Sorts := by
  rw [SortingNetwork.zero_one_principle]
  intro b
  set N := batcherMod3 m
  let b₁ := N.evalAt b ⟨1, by decide⟩
  let b₂ := N.evalAt b ⟨2, by decide⟩
  let b₃ := N.evalAt b ⟨3, by decide⟩
  have hb₁ : b₁ = applyLayer (N.layers ⟨0, by decide⟩) b := by
    have hs : (⟨1, by decide⟩ : Fin 4) = (⟨0, by decide⟩ : Fin 3).succ := rfl
    have hc : (⟨0, by decide⟩ : Fin 3).castSucc = 0 := rfl
    simpa [b₁, hs, hc, N.evalAt_zero] using N.evalAt_succ b ⟨0, by decide⟩
  have hb₂ : b₂ = applyLayer (N.layers ⟨1, by decide⟩) b₁ := by
    have hs : (⟨2, by decide⟩ : Fin 4) = (⟨1, by decide⟩ : Fin 3).succ := rfl
    have hc : (⟨1, by decide⟩ : Fin 3).castSucc = ⟨1, by decide⟩ := rfl
    simpa [b₁, b₂, hs, hc] using N.evalAt_succ b ⟨1, by decide⟩
  have hb₃ : b₃ = applyLayer (N.layers ⟨2, by decide⟩) b₂ := by
    have hs : (⟨3, by decide⟩ : Fin 4) = (⟨2, by decide⟩ : Fin 3).succ := rfl
    have hc : (⟨2, by decide⟩ : Fin 3).castSucc = ⟨2, by decide⟩ := rfl
    simpa [b₂, b₃, hs, hc] using N.evalAt_succ b ⟨2, by decide⟩
  have hout : N.output b = b₃ := N.output_eq_evalAt b
  rw [hout]
  let z₀ := (Finset.univ.filter fun j : Fin (2 * m) => j.val % 2 = 0 ∧ b₁ j = false).card
  let z₁ := (Finset.univ.filter fun j : Fin (2 * m) => j.val % 2 = 1 ∧ b₁ j = false).card
  have hz_row : ∀ r : ℕ,
      (Finset.univ.filter fun j : Fin (2 * m) => j.val % 2 = r ∧ b j = false).card =
      (Finset.univ.filter fun j : Fin (2 * m) => j.val % 2 = r ∧ b₁ j = false).card := by
    intro r
    by_cases hex : ∃ i : Fin (2 * m), i.val % 2 = r
    · obtain ⟨i, hi⟩ := hex
      have hI : Finset.univ.filter (fun j : Fin (2 * m) => j.val % 2 = r) ∈
          (N.layers ⟨0, by decide⟩).parts := by
        change Finset.univ.filter (fun j : Fin (2 * m) => j.val % 2 = r) ∈
          (layerOfFun fun j : Fin (2 * m) => j.val % 2).parts
        rw [← hi, ← layerOfFun_part (fun j : Fin (2 * m) => j.val % 2) i]
        exact (layerOfFun _).part_mem.mpr (Finset.mem_univ i)
      have hcnt := applyLayer_count_part_eq (N.layers ⟨0, by decide⟩) b hI false
      rw [← hb₁] at hcnt
      simpa [Finset.filter_filter, and_comm] using hcnt.symm
    · push Not at hex
      have hemp1 : Finset.univ.filter (fun j : Fin (2 * m) =>
          j.val % 2 = r ∧ b j = false) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro j _ hj
        exact hex j hj.1
      have hemp2 : Finset.univ.filter (fun j : Fin (2 * m) =>
          j.val % 2 = r ∧ b₁ j = false) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro j _ hj
        exact hex j hj.1
      rw [hemp1, hemp2]
  have hb₁_iff : ∀ j : Fin (2 * m),
      b₁ j = false ↔ j.val / 2 < (if j.val % 2 = 0 then z₀ else z₁) := by
    intro j
    rw [hb₁]
    change applyLayer (layerOfFun fun j : Fin (2 * m) => j.val % 2) b j = false ↔ _
    rw [applyLayer_layerOfFun_bool_eq_false_iff]
    have hlt_card : (Finset.univ.filter fun x : Fin (2 * m) =>
        x.val % 2 = j.val % 2 ∧ x < j).card = j.val / 2 := by
      refine (Finset.card_bij
        (s := Finset.univ.filter fun x : Fin (2 * m) => x.val % 2 = j.val % 2 ∧ x < j)
        (t := Finset.range (j.val / 2))
        (fun x _ => x.val / 2) ?_ ?_ ?_).trans (Finset.card_range _)
      · intro x hx
        rw [Finset.mem_filter] at hx
        rw [Finset.mem_range]
        have hlt : x.val < j.val := hx.2.2
        omega
      · intro x₁ hx₁ x₂ hx₂ heq
        rw [Finset.mem_filter] at hx₁ hx₂
        exact Fin.ext (by omega)
      · intro c hc
        rw [Finset.mem_range] at hc
        refine ⟨⟨2 * c + j.val % 2, by omega⟩, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, by dsimp; omega, Fin.mk_lt_mk.mpr (by omega)⟩,
          by dsimp; omega⟩
    rw [hlt_card, hz_row (j.val % 2)]
    by_cases hmod : j.val % 2 = 0
    · simp [hmod, z₀]
    · have hmod1 : j.val % 2 = 1 := by omega
      simp [hmod1, z₁]
  let u₀ := (Finset.univ.filter fun j : Fin (2 * m) =>
    (j.val / 2 + j.val % 2) % 2 = 0 ∧ b₁ j = false).card
  let u₁ := (Finset.univ.filter fun j : Fin (2 * m) =>
    (j.val / 2 + j.val % 2) % 2 = 1 ∧ b₁ j = false).card
  have hu_row : ∀ p : ℕ, p < 2 →
      (Finset.univ.filter fun j : Fin (2 * m) =>
        (j.val / 2 + j.val % 2) % 2 = p ∧ b₁ j = false).card =
      ((Finset.range z₀).filter fun c => c % 2 = p).card +
        ((Finset.range z₁).filter fun c => (c + 1) % 2 = p).card := by
    intro p hp
    have hsplit : Finset.univ.filter (fun j : Fin (2 * m) =>
        (j.val / 2 + j.val % 2) % 2 = p ∧ b₁ j = false) =
        (Finset.univ.filter fun j : Fin (2 * m) =>
          (j.val / 2 + j.val % 2) % 2 = p ∧ b₁ j = false ∧ j.val % 2 = 0) ∪
        (Finset.univ.filter fun j : Fin (2 * m) =>
          (j.val / 2 + j.val % 2) % 2 = p ∧ b₁ j = false ∧ j.val % 2 = 1) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
      have hmod2 : j.val % 2 = 0 ∨ j.val % 2 = 1 := by omega
      rcases hmod2 with hm | hm <;> simp [hm, and_comm]
    have hdisj : Disjoint
        (Finset.univ.filter fun j : Fin (2 * m) =>
          (j.val / 2 + j.val % 2) % 2 = p ∧ b₁ j = false ∧ j.val % 2 = 0)
        (Finset.univ.filter fun j : Fin (2 * m) =>
          (j.val / 2 + j.val % 2) % 2 = p ∧ b₁ j = false ∧ j.val % 2 = 1) := by
      rw [Finset.disjoint_left]
      intro j hj₀ hj₁
      rw [Finset.mem_filter] at hj₀ hj₁
      omega
    rw [hsplit, Finset.card_union_of_disjoint hdisj]
    have hle_z₀ : z₀ ≤ m := by
      have hsub : Finset.univ.filter (fun j : Fin (2 * m) => j.val % 2 = 0 ∧ b₁ j = false) ⊆
          Finset.univ.filter (fun j : Fin (2 * m) => j.val % 2 = 0) :=
        fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2.1⟩
      have hcm : (Finset.univ.filter fun j : Fin (2 * m) => j.val % 2 = 0).card = m := by
        refine (Finset.card_bij
          (s := Finset.univ.filter fun j : Fin (2 * m) => j.val % 2 = 0)
          (t := (Finset.univ : Finset (Fin m)))
          (fun j _ => ⟨j.val / 2, by omega⟩)
          (fun _ _ => Finset.mem_univ _)
          (fun j₁ hj₁ j₂ hj₂ heq => by
            rw [Finset.mem_filter] at hj₁ hj₂
            have hd := congrArg Fin.val heq
            simp only at hd
            exact Fin.ext (by omega))
          (fun c _ => ⟨⟨2 * c.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            by dsimp; omega⟩, Fin.ext (by dsimp; omega)⟩)).trans (Finset.card_fin m)
      exact (Finset.card_le_card hsub).trans_eq hcm
    have hle_z₁ : z₁ ≤ m := by
      have hsub : Finset.univ.filter (fun j : Fin (2 * m) => j.val % 2 = 1 ∧ b₁ j = false) ⊆
          Finset.univ.filter (fun j : Fin (2 * m) => j.val % 2 = 1) :=
        fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2.1⟩
      have hcm : (Finset.univ.filter fun j : Fin (2 * m) => j.val % 2 = 1).card = m := by
        refine (Finset.card_bij
          (s := Finset.univ.filter fun j : Fin (2 * m) => j.val % 2 = 1)
          (t := (Finset.univ : Finset (Fin m)))
          (fun j _ => ⟨j.val / 2, by omega⟩)
          (fun _ _ => Finset.mem_univ _)
          (fun j₁ hj₁ j₂ hj₂ heq => by
            rw [Finset.mem_filter] at hj₁ hj₂
            have hd := congrArg Fin.val heq
            simp only at hd
            exact Fin.ext (by omega))
          (fun c _ => ⟨⟨2 * c.val + 1, by omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩,
            Fin.ext (by dsimp; omega)⟩)).trans (Finset.card_fin m)
      exact (Finset.card_le_card hsub).trans_eq hcm
    have hc₀ : (Finset.univ.filter fun j : Fin (2 * m) =>
        (j.val / 2 + j.val % 2) % 2 = p ∧ b₁ j = false ∧ j.val % 2 = 0).card =
        ((Finset.range z₀).filter fun c => c % 2 = p).card := by
      refine Finset.card_bij (fun j _ => j.val / 2) ?_ ?_ ?_
      · intro j hj
        rw [Finset.mem_filter] at hj ⊢
        have hlt := (hb₁_iff j).mp hj.2.2.1
        simp only [hj.2.2.2, ↓reduceIte] at hlt
        exact ⟨Finset.mem_range.mpr hlt, by omega⟩
      · intro j₁ hj₁ j₂ hj₂ heq
        rw [Finset.mem_filter] at hj₁ hj₂
        exact Fin.ext (by omega)
      · intro c hc
        rw [Finset.mem_filter, Finset.mem_range] at hc
        have hcm : 2 * c < 2 * m := by omega
        refine ⟨⟨2 * c, hcm⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, by dsimp; omega⟩,
          by dsimp; omega⟩
        · dsimp; omega
        · rw [hb₁_iff ⟨2 * c, hcm⟩]
          simp only [Nat.mul_mod_right, ↓reduceIte, Nat.mul_div_right _ (by omega : 0 < 2)]
          exact hc.1
    have hc₁ : (Finset.univ.filter fun j : Fin (2 * m) =>
        (j.val / 2 + j.val % 2) % 2 = p ∧ b₁ j = false ∧ j.val % 2 = 1).card =
        ((Finset.range z₁).filter fun c => (c + 1) % 2 = p).card := by
      refine Finset.card_bij (fun j _ => j.val / 2) ?_ ?_ ?_
      · intro j hj
        rw [Finset.mem_filter] at hj ⊢
        have hlt := (hb₁_iff j).mp hj.2.2.1
        have hne0 : j.val % 2 ≠ 0 := by omega
        simp only [hne0, ↓reduceIte] at hlt
        exact ⟨Finset.mem_range.mpr hlt, by omega⟩
      · intro j₁ hj₁ j₂ hj₂ heq
        rw [Finset.mem_filter] at hj₁ hj₂
        exact Fin.ext (by omega)
      · intro c hc
        rw [Finset.mem_filter, Finset.mem_range] at hc
        have hcm : 2 * c + 1 < 2 * m := by omega
        refine ⟨⟨2 * c + 1, hcm⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_,
          by dsimp; omega⟩, by dsimp; omega⟩
        · dsimp; omega
        · rw [hb₁_iff ⟨2 * c + 1, hcm⟩]
          have hne0 : (2 * c + 1) % 2 ≠ 0 := by omega
          simp only [hne0, ↓reduceIte]
          omega
    rw [hc₀, hc₁]
  have hu₀ : u₀ = (z₀ + 1) / 2 + z₁ / 2 := by
    change (Finset.univ.filter fun j : Fin (2 * m) =>
      (j.val / 2 + j.val % 2) % 2 = 0 ∧ b₁ j = false).card = _
    rw [hu_row 0 (by decide), card_range_filter_mod_two_zero]
    have hcongr : (Finset.range z₁).filter (fun c => (c + 1) % 2 = 0) =
        (Finset.range z₁).filter (fun c => c % 2 = 1) := by
      ext c
      rw [Finset.mem_filter, Finset.mem_filter]
      exact and_congr_right fun _ => by omega
    rw [hcongr, card_range_filter_mod_two_one]
  have hu₁ : u₁ = z₀ / 2 + (z₁ + 1) / 2 := by
    change (Finset.univ.filter fun j : Fin (2 * m) =>
      (j.val / 2 + j.val % 2) % 2 = 1 ∧ b₁ j = false).card = _
    rw [hu_row 1 (by decide), card_range_filter_mod_two_one]
    have hcongr : (Finset.range z₁).filter (fun c => (c + 1) % 2 = 1) =
        (Finset.range z₁).filter (fun c => c % 2 = 0) := by
      ext c
      rw [Finset.mem_filter, Finset.mem_filter]
      exact and_congr_right fun _ => by omega
    rw [hcongr, card_range_filter_mod_two_zero]
  have hu_diff : u₀ ≤ u₁ + 1 ∧ u₁ ≤ u₀ + 1 := by omega
  have hb₂_iff : ∀ j : Fin (2 * m),
      b₂ j = false ↔ j.val / 2 < (if (j.val / 2 + j.val % 2) % 2 = 0 then u₀ else u₁) := by
    intro j
    rw [hb₂]
    change applyLayer (layerOfFun fun j : Fin (2 * m) => (j.val / 2 + j.val % 2) % 2) b₁ j =
      false ↔ _
    rw [applyLayer_layerOfFun_bool_eq_false_iff]
    set p := (j.val / 2 + j.val % 2) % 2
    have hp2 : p < 2 := Nat.mod_lt _ (by decide)
    have hlt_card : (Finset.univ.filter fun x : Fin (2 * m) =>
        (x.val / 2 + x.val % 2) % 2 = p ∧ x < j).card = j.val / 2 := by
      refine (Finset.card_bij
        (s := Finset.univ.filter fun x : Fin (2 * m) =>
          (x.val / 2 + x.val % 2) % 2 = p ∧ x < j)
        (t := Finset.range (j.val / 2))
        (fun x _ => x.val / 2) ?_ ?_ ?_).trans (Finset.card_range _)
      · intro x hx
        rw [Finset.mem_filter] at hx
        rw [Finset.mem_range]
        have hlt : x.val < j.val := hx.2.2
        omega
      · intro x₁ hx₁ x₂ hx₂ heq
        rw [Finset.mem_filter] at hx₁ hx₂
        have hmod1 : x₁.val % 2 < 2 := Nat.mod_lt _ (by decide)
        have hmod2 : x₂.val % 2 < 2 := Nat.mod_lt _ (by decide)
        have hmodj : j.val % 2 < 2 := Nat.mod_lt _ (by decide)
        have hd : (x₁.val / 2 + x₁.val % 2) % 2 = (x₂.val / 2 + x₂.val % 2) % 2 :=
          hx₁.2.1.trans hx₂.2.1.symm
        exact Fin.ext (by omega)
      · intro c hc
        rw [Finset.mem_range] at hc
        refine ⟨⟨2 * c + (c + p) % 2, by omega⟩, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, by
            dsimp
            have hm : (c + p) % 2 < 2 := Nat.mod_lt _ (by decide)
            omega,
            Fin.mk_lt_mk.mpr (by omega)⟩, by dsimp; omega⟩
    rw [hlt_card]
    by_cases hp0 : p = 0
    · simp only [hp0, ↓reduceIte]
      rfl
    · have hp1 : p = 1 := by omega
      simp only [hp1]
      rfl
  let zmin := min u₀ u₁
  have hcol_all_false : ∀ j : Fin (2 * m), j.val / 2 < zmin → b₃ j = false := by
    intro j hj
    set c := j.val / 2
    have hjc : j.val / 2 = c := rfl
    have hI : Finset.univ.filter (fun x : Fin (2 * m) => x.val / 2 = c) ∈
        (N.layers ⟨2, by decide⟩).parts := by
      change Finset.univ.filter (fun x : Fin (2 * m) => x.val / 2 = c) ∈
        (layerOfFun fun x : Fin (2 * m) => x.val / 2).parts
      rw [← hjc, ← layerOfFun_part (fun x : Fin (2 * m) => x.val / 2) j]
      exact (layerOfFun _).part_mem.mpr (Finset.mem_univ j)
    have hboth : ∀ x ∈ Finset.univ.filter (fun x : Fin (2 * m) => x.val / 2 = c),
        b₂ x = false := by
      intro x hx
      rw [Finset.mem_filter] at hx
      rw [hb₂_iff x]
      split_ifs <;> omega
    have hcnt := applyLayer_count_part_eq (N.layers ⟨2, by decide⟩) b₂ hI false
    rw [← hb₃] at hcnt
    have hfull : (Finset.univ.filter fun x : Fin (2 * m) => x.val / 2 = c).filter
        (fun x => b₂ x = false) = Finset.univ.filter (fun x : Fin (2 * m) => x.val / 2 = c) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h => h.1, fun h => ⟨h, hboth x (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)⟩⟩
    rw [hfull] at hcnt
    by_contra hnot
    have hbt : b₃ j = true := by cases h : b₃ j <;> simp_all
    have hsub : (Finset.univ.filter fun x : Fin (2 * m) => x.val / 2 = c).filter
        (fun x => b₃ x = false) ⊂
        Finset.univ.filter (fun x : Fin (2 * m) => x.val / 2 = c) := by
      rw [Finset.ssubset_iff_of_subset (Finset.filter_subset _ _)]
      exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjc⟩, by simp [hbt]⟩
    have hlt := Finset.card_lt_card hsub
    omega
  have hcol_all_true : ∀ j : Fin (2 * m), zmin + 1 ≤ j.val / 2 → b₃ j = true := by
    intro j hj
    set c := j.val / 2
    have hjc : j.val / 2 = c := rfl
    have hI : Finset.univ.filter (fun x : Fin (2 * m) => x.val / 2 = c) ∈
        (N.layers ⟨2, by decide⟩).parts := by
      change Finset.univ.filter (fun x : Fin (2 * m) => x.val / 2 = c) ∈
        (layerOfFun fun x : Fin (2 * m) => x.val / 2).parts
      rw [← hjc, ← layerOfFun_part (fun x : Fin (2 * m) => x.val / 2) j]
      exact (layerOfFun _).part_mem.mpr (Finset.mem_univ j)
    have hboth : ∀ x ∈ Finset.univ.filter (fun x : Fin (2 * m) => x.val / 2 = c),
        b₂ x = true := by
      intro x hx
      rw [Finset.mem_filter] at hx
      by_contra hnot
      have hbf : b₂ x = false := Bool.eq_false_iff.mpr hnot
      rw [hb₂_iff x] at hbf
      split_ifs at hbf <;> omega
    have hcnt := applyLayer_count_part_eq (N.layers ⟨2, by decide⟩) b₂ hI true
    rw [← hb₃] at hcnt
    have hfull : (Finset.univ.filter fun x : Fin (2 * m) => x.val / 2 = c).filter
        (fun x => b₂ x = true) = Finset.univ.filter (fun x : Fin (2 * m) => x.val / 2 = c) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h => h.1, fun h => ⟨h, hboth x (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)⟩⟩
    rw [hfull] at hcnt
    by_contra hnot
    have hbf : b₃ j = false := Bool.eq_false_iff.mpr hnot
    have hsub : (Finset.univ.filter fun x : Fin (2 * m) => x.val / 2 = c).filter
        (fun x => b₃ x = true) ⊂
        Finset.univ.filter (fun x : Fin (2 * m) => x.val / 2 = c) := by
      rw [Finset.ssubset_iff_of_subset (Finset.filter_subset _ _)]
      exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjc⟩, by simp [hbf]⟩
    have hlt := Finset.card_lt_card hsub
    omega
  intro j₁ j₂ hj₁₂
  rcases Nat.lt_or_eq_of_le (Nat.div_le_div_right (Fin.le_iff_val_le_val.mp hj₁₂) (c := 2)) with
    hlt | heq
  · by_cases hlt_min : j₁.val / 2 < zmin
    · rw [hcol_all_false j₁ hlt_min]
      exact Bool.false_le _
    · have hge_min : zmin + 1 ≤ j₂.val / 2 := by omega
      rw [hcol_all_true j₂ hge_min]
      exact Bool.le_true _
  · have hP : (N.layers ⟨2, by decide⟩).part j₁ ∈ (N.layers ⟨2, by decide⟩).parts :=
      (N.layers ⟨2, by decide⟩).part_mem.mpr (Finset.mem_univ _)
    have hj₁_mem : j₁ ∈ (N.layers ⟨2, by decide⟩).part j₁ :=
      (N.layers ⟨2, by decide⟩).mem_part (Finset.mem_univ _)
    have hj₂_mem : j₂ ∈ (N.layers ⟨2, by decide⟩).part j₁ := by
      change j₂ ∈ (layerOfFun fun x : Fin (2 * m) => x.val / 2).part j₁
      rw [layerOfFun_part, Finset.mem_filter]
      exact ⟨Finset.mem_univ _, heq.symm⟩
    rw [hb₃]
    exact applyLayer_monotoneOn (N.layers ⟨2, by decide⟩) b₂ hP hj₁_mem hj₂_mem hj₁₂

private def castWires {n₁ n₂ d : ℕ} (h : n₁ = n₂) (N : SortingNetwork n₁ d) :
    SortingNetwork n₂ d :=
  h ▸ N

private lemma castWires_sorts {n₁ n₂ d : ℕ} (h : n₁ = n₂) {N : SortingNetwork n₁ d}
    (hN : N.Sorts) : (castWires h N).Sorts := by
  subst h
  exact hN

private lemma castWires_arity {n₁ n₂ d : ℕ} (h : n₁ = n₂) (N : SortingNetwork n₁ d) :
    (castWires h N).arity = N.arity := by
  subst h
  rfl

/-- Depth-3 upper bound for all `n`: there exists a depth-3 sorting network on `n` wires of arity
at most `if n = 2 then 2 else (n + 1) / 2`. -/
theorem exists_sorts_depth_three (n : ℕ) :
    ∃ N : SortingNetwork n 3, N.Sorts ∧ N.arity ≤ if n = 2 then 2 else (n + 1) / 2 := by
  by_cases hn0 : n = 0
  · subst hn0
    refine ⟨⟨fun _ => indiscreteLayer 0⟩, ?_, SortingNetwork.arity_le _⟩
    rw [SortingNetwork.zero_one_principle]
    intro b i
    exact Fin.elim0 i
  by_cases hn1 : n = 1
  · subst hn1
    refine ⟨⟨fun _ => indiscreteLayer 1⟩, ?_, ?_⟩
    · rw [SortingNetwork.zero_one_principle]
      intro b i₁ i₂ _
      have hi : i₁ = i₂ := Subsingleton.elim i₁ i₂
      subst hi
      exact le_rfl
    · simp [(SortingNetwork.arity_le _)]
  by_cases hn2 : n = 2
  · subst hn2
    refine ⟨batcherMod3 1, sorts_batcherMod3 1, ?_⟩
    simpa using arity_batcherMod3_le 1
  have hn3 : 3 ≤ n := by omega
  rcases Nat.even_or_odd n with ⟨m, hm⟩ | ⟨m, hm⟩
  · have hn_eq : n = 2 * m := by omega
    subst hn_eq
    have hm2 : 2 ≤ m := by omega
    refine ⟨batcherMod3 m, sorts_batcherMod3 m, ?_⟩
    have ha := arity_batcherMod3_le m
    have hmax : max m 2 = m := max_eq_left hm2
    rw [hmax] at ha
    simpa [hn2, (by omega : (2 * m + 1) / 2 = m)] using ha
  · have hn_eq : n = 2 * m + 1 := by omega
    subst hn_eq
    have hm1 : 1 ≤ m := by omega
    have heq : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
    let N' := castWires heq (batcherMod3 (m + 1))
    have hN'_sorts : N'.Sorts := castWires_sorts heq (sorts_batcherMod3 (m + 1))
    have hN'_arity : N'.arity ≤ m + 1 := by
      have ha := arity_batcherMod3_le (m + 1)
      have hmax : max (m + 1) 2 = m + 1 := max_eq_left (by omega)
      rw [hmax] at ha
      rwa [castWires_arity heq]
    refine ⟨N'.restrictLastWire, N'.sorts_restrictLastWire hN'_sorts, ?_⟩
    have hr := N'.arity_restrictLastWire_le
    simp only [hn2, ↓reduceIte]
    omega

end DepthThreeUpperBound

section DepthThreeLowerBound

private lemma list_count_map_eq_countP {α β : Type*} [DecidableEq β] (L : List α)
    (f : α → β) (y : β) : (L.map f).count y = L.countP (fun a => decide (f a = y)) := by
  induction L with
  | nil => simp
  | cons a rest ih =>
    simp only [List.map_cons, List.count_cons, List.countP_cons, beq_iff_eq, ih]
    by_cases h : f a = y <;> simp [h]

private lemma sort_countP_eq_card_filter {n : ℕ} (I : Finset (Fin n)) (p : Fin n → Bool) :
    (I.sort (· ≤ ·)).countP p = (I.filter fun j => p j = true).card := by
  have hnd := I.sort_nodup (· ≤ ·)
  have hcard : ((I.sort (· ≤ ·)).filter p).toFinset.card = (I.filter fun j => p j = true).card := by
    congr 1
    ext j
    simp
  rw [← hcard, List.toFinset_card_of_nodup (hnd.filter p), List.countP_eq_length_filter]

private lemma rank_in_sort {n : ℕ} (I : Finset (Fin n)) {k : ℕ}
    (hk : k < (I.sort (· ≤ ·)).length) :
    (I.filter (· < (I.sort (· ≤ ·))[k]'hk)).card = k := by
  set c := (I.sort (· ≤ ·))[k]'hk
  have hle_sort : (I.sort (· ≤ ·)).SortedLE := (I.pairwise_sort (· ≤ ·)).sortedLE
  have hlt_sort : (I.sort (· ≤ ·)).SortedLT :=
    hle_sort.sortedLT_of_nodup (I.sort_nodup (· ≤ ·))
  have hsub : I.filter (· < c) = ((I.sort (· ≤ ·)).take k).toFinset := by
    ext r
    simp only [Finset.mem_filter, List.mem_toFinset, List.mem_take_iff_getElem]
    constructor
    · rintro ⟨hrI, hrlt⟩
      obtain ⟨j, hj, hjeq⟩ := List.getElem_of_mem ((Finset.mem_sort (· ≤ ·)).mpr hrI)
      have hjlt : j < k := by
        by_contra hnot
        have hle : (I.sort (· ≤ ·))[k]'hk ≤ (I.sort (· ≤ ·))[j]'hj :=
          hle_sort.monotone_get (a := ⟨k, hk⟩) (b := ⟨j, hj⟩) (Fin.mk_le_mk.mpr (not_lt.mp hnot))
        change c ≤ (I.sort (· ≤ ·))[j]'hj at hle
        rw [hjeq] at hle
        exact not_le.mpr hrlt hle
      exact ⟨j, lt_min hjlt hj, hjeq⟩
    · rintro ⟨j, hjlt, hjeq⟩
      have hj : j < (I.sort (· ≤ ·)).length := lt_of_lt_of_le hjlt (min_le_right _ _)
      refine ⟨?_, ?_⟩
      · rw [← hjeq]
        exact (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem hj)
      · rw [← hjeq]
        exact hlt_sort.strictMono_get (Fin.mk_lt_mk.mpr (lt_of_lt_of_le hjlt (min_le_left _ _)))
  rw [hsub, List.toFinset_card_of_nodup (I.sort_nodup (· ≤ ·)).take,
    List.length_take_of_le hk.le]

/-- **Depth-3 Lower Bound**: For `n ≥ 3`, if the first two layers of a depth-3 sorting network
each have arity strictly less than `⌈n / 2⌉`, then the last layer has arity at least `⌊n / 2⌋ + 2`.
-/
theorem depth_three_lower_bound {n : ℕ} (hn3 : 3 ≤ n) {N : SortingNetwork n 3}
    (hN : N.Sorts)
    (h0 : layerArity (N.layers ⟨0, by decide⟩) < (n + 1) / 2)
    (h1 : layerArity (N.layers ⟨1, by decide⟩) < (n + 1) / 2) :
    n / 2 + 2 ≤ layerArity (N.layers ⟨2, by decide⟩) := by
  classical
  set P₀ := N.layers ⟨0, by decide⟩
  set P₁ := N.layers ⟨1, by decide⟩
  set cfgOf : (Fin n → Bool) → CubeConfig (Finset (Fin n)) (Finset (Fin n)) := fun x I =>
    if I ∈ P₀.parts then
      (((I.sort (· ≤ ·)).take (I.filter fun j => x j = false).card).reverse).map
        fun w => P₁.part w
    else []
  let x₀ : Fin n → Bool := fun _ => false
  have hcfg₀_tot : totalCubes (cfgOf x₀) = n := by
    have hsum : totalCubes (cfgOf x₀) = ∑ I ∈ P₀.parts, (cfgOf x₀ I).length := by
      rw [totalCubes_eq_sum, ← Finset.sum_subset (Finset.subset_univ P₀.parts)]
      intro I _ hI
      simp [cfgOf, hI]
    have hlen : ∀ I ∈ P₀.parts, (cfgOf x₀ I).length = I.card := by
      intro I hI
      simp only [cfgOf, hI, ↓reduceIte, List.length_map, List.length_reverse, List.length_take,
        Finset.length_sort]
      have hf : I.filter (fun j => x₀ j = false) = I := by
        ext j; simp [x₀]
      rw [hf, min_self]
    rw [hsum, Finset.sum_congr rfl hlen]
    have huniv : (Finset.univ : Finset (Fin n)) = P₀.parts.biUnion id := by
      ext j
      simp only [Finset.mem_univ, Finset.mem_biUnion, id_eq, true_iff]
      exact P₀.exists_mem (Finset.mem_univ j)
    have hcard := congrArg Finset.card huniv
    rw [Finset.card_univ, Fintype.card_fin, Finset.card_biUnion] at hcard
    · exact hcard.symm
    · intro A hA B hB hAB
      exact P₀.disjoint hA hB hAB
  have hcfg₀_stack : ∀ I : Finset (Fin n), (cfgOf x₀ I).length < (n + 1) / 2 := by
    intro I
    by_cases hI : I ∈ P₀.parts
    · have hlen : (cfgOf x₀ I).length = I.card := by
        simp only [cfgOf, hI, ↓reduceIte, List.length_map, List.length_reverse, List.length_take,
          Finset.length_sort]
        have hf : I.filter (fun j => x₀ j = false) = I := by ext j; simp [x₀]
        rw [hf, min_self]
      rw [hlen]
      exact (card_le_layerArity hI).trans_lt h0
    · simp only [cfgOf, hI, ↓reduceIte, List.length_nil]
      omega
  have hcfg₀_col : ∀ col : Finset (Fin n),
      (∑ I : Finset (Fin n), (cfgOf x₀ I).count col) < (n + 1) / 2 := by
    intro col
    have hsum : ∑ I : Finset (Fin n), (cfgOf x₀ I).count col =
        ∑ I ∈ P₀.parts, (I.filter fun w => P₁.part w = col).card := by
      rw [← Finset.sum_subset (Finset.subset_univ P₀.parts) (fun I _ hI => by simp [cfgOf, hI])]
      apply Finset.sum_congr rfl
      intro I hI
      have hf : I.filter (fun j => x₀ j = false) = I := by ext j; simp [x₀]
      simp only [cfgOf, hI, ↓reduceIte, hf]
      rw [← Finset.length_sort (s := I) (r := (· ≤ ·)), List.take_length,
        list_count_map_eq_countP, List.countP_reverse, sort_countP_eq_card_filter]
      simp
    have hbi : ∑ I ∈ P₀.parts, (I.filter fun w => P₁.part w = col).card =
        (Finset.univ.filter fun w : Fin n => P₁.part w = col).card := by
      have heq : (Finset.univ.filter fun w : Fin n => P₁.part w = col) =
          P₀.parts.biUnion (fun I => I.filter fun w => P₁.part w = col) := by
        ext w
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
        constructor
        · intro hw
          obtain ⟨I, hI, hwI⟩ := P₀.exists_mem (Finset.mem_univ w)
          exact ⟨I, hI, hwI, hw⟩
        · rintro ⟨I, _, _, hw⟩
          exact hw
      rw [heq, Finset.card_biUnion]
      intro A hA B hB hAB
      exact Finset.disjoint_left.mpr fun w hwA hwB =>
        Finset.disjoint_left.mp (P₀.disjoint hA hB hAB)
          (Finset.mem_filter.mp hwA).1 (Finset.mem_filter.mp hwB).1
    rw [hsum, hbi]
    by_cases hex : ∃ w : Fin n, P₁.part w = col
    · obtain ⟨w, hw⟩ := hex
      have hcol_eq : (Finset.univ.filter fun u : Fin n => P₁.part u = col) = col := by
        ext u
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, ← hw]
        exact (P₁.mem_part_iff_part_eq_part (Finset.mem_univ u) (Finset.mem_univ w)).symm
      have hcol_mem : col ∈ P₁.parts := hw ▸ P₁.part_mem.mpr (Finset.mem_univ w)
      rw [hcol_eq]
      exact (card_le_layerArity hcol_mem).trans_lt h1
    · push Not at hex
      have hemp : (Finset.univ.filter fun w : Fin n => P₁.part w = col) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro w _
        exact hex w
      rw [hemp, Finset.card_empty]
      omega
  have hstep_realize : ∀ (x : Fin n → Bool) (I : Finset (Fin n)),
      cfgOf x I ≠ [] → ∃ x' : Fin n → Bool, FlipAt x x' ∧ cfgOf x' = popStack (cfgOf x) I := by
    intro x I hne
    by_cases hI : I ∈ P₀.parts
    · have hz_pos : 0 < (I.filter fun j => x j = false).card := by
        by_contra h0z
        have hz0 : (I.filter fun j => x j = false).card = 0 := by omega
        apply hne
        simp [cfgOf, hI, hz0]
      obtain ⟨j, hj⟩ := Finset.card_pos.mp hz_pos
      rw [Finset.mem_filter] at hj
      let x' := Function.update x j true
      refine ⟨x', ⟨j, hj.2, rfl⟩, ?_⟩
      ext J
      by_cases hJ : J ∈ P₀.parts
      · by_cases hJI : J = I
        · subst hJI
          set z := (J.filter fun r => x r = false).card
          have hz_le : z ≤ J.card := Finset.card_le_card (Finset.filter_subset _ _)
          have hz' : (J.filter fun r => x' r = false).card = z - 1 := by
            have hsub : J.filter (fun r => x r = false) =
                insert j (J.filter fun r => x' r = false) := by
              ext r
              simp only [Finset.mem_filter, Finset.mem_insert, x']
              by_cases hr : r = j
              · subst hr; simp [hj.1, hj.2]
              · simp [hr]
            have hnot : j ∉ J.filter (fun r => x' r = false) := by simp [x']
            have hce : z = (J.filter fun r => x' r = false).card + 1 := by
              change (J.filter fun r => x r = false).card = _
              rw [hsub, Finset.card_insert_of_notMem hnot]
            omega
          have hlt_len : z - 1 < (J.sort (· ≤ ·)).length := by
            rw [Finset.length_sort]
            omega
          have htake : (J.sort (· ≤ ·)).take z =
              (J.sort (· ≤ ·)).take (z - 1) ++ [(J.sort (· ≤ ·))[z - 1]'hlt_len] := by
            have hz1 : z = (z - 1) + 1 := by omega
            conv_lhs => rw [hz1]
            rw [List.take_add_one, List.getElem?_eq_getElem hlt_len]
            simp
          simp only [cfgOf, hJ, ↓reduceIte, hz']
          rw [popStack_self]
          simp only [hI, ↓reduceIte]
          rw [htake, List.reverse_append, List.reverse_singleton, List.singleton_append,
            List.map_cons, List.tail_cons]
        · have hj_not : j ∉ J := fun hjJ =>
            Finset.disjoint_left.mp (P₀.disjoint hI hJ (Ne.symm hJI)) hj.1 hjJ
          have hflt : J.filter (fun r => x' r = false) = J.filter (fun r => x r = false) := by
            apply Finset.filter_congr
            intro r hr
            have hrj : r ≠ j := fun h => hj_not (h ▸ hr)
            simp [x', hrj]
          rw [popStack_ne _ hJI]
          simp [cfgOf, hJ, hflt]
      · have hJI : J ≠ I := fun h => hJ (h ▸ hI)
        rw [popStack_ne _ hJI]
        simp [cfgOf, hJ]
    · exact absurd (by simp [cfgOf, hI] : cfgOf x I = []) hne
  have hops_realize : ∀ (ops : List (Finset (Fin n))) (x : Fin n → Bool),
      ValidOps (cfgOf x) ops →
      ∃ xs : Fin (ops.length + 1) → (Fin n → Bool),
        xs 0 = x ∧
        (∀ s : Fin (ops.length + 1), cfgOf (xs s) = popList (cfgOf x) (ops.take s.val)) ∧
        (∀ i : ℕ, ∀ hi : i + 1 < ops.length + 1,
          FlipAt (xs ⟨i, Nat.lt_of_succ_lt hi⟩) (xs ⟨i + 1, hi⟩)) := by
    intro ops
    induction ops with
    | nil =>
      intro x _
      refine ⟨fun _ => x, rfl, fun s => by
        have hs0 : s.val = 0 := Nat.lt_one_iff.mp s.isLt
        rw [hs0, List.take_zero, popList_nil], fun i hi => by
        simp only [List.length_nil] at hi; omega⟩
    | cons op rest ih =>
      intro x hval
      rcases hval with ⟨hne, hval_rest⟩
      obtain ⟨x₁, hflip, hcfg₁⟩ := hstep_realize x op hne
      have hval_x₁ : ValidOps (cfgOf x₁) rest := by rwa [hcfg₁]
      obtain ⟨xs', hx'0, hxs'_cfg, hxs'_flip⟩ := ih x₁ hval_x₁
      let xs : Fin ((op :: rest).length + 1) → (Fin n → Bool) := fun s =>
        match s with
        | ⟨0, _⟩ => x
        | ⟨k + 1, hk⟩ => xs' ⟨k, by simp only [List.length_cons] at hk; omega⟩
      refine ⟨xs, rfl, ?_, ?_⟩
      · intro s
        rcases s with ⟨k, hk⟩
        cases k with
        | zero =>
          simp only [List.take_zero, popList_nil]
          rfl
        | succ k =>
          simp only [List.take_succ_cons, popList_cons, ← hcfg₁]
          exact hxs'_cfg ⟨k, by simp only [List.length_cons] at hk; omega⟩
      · intro i hi
        cases i with
        | zero =>
          have hxs0 : xs ⟨0, Nat.lt_of_succ_lt hi⟩ = x := rfl
          have hxs1 : xs ⟨0 + 1, hi⟩ = xs' ⟨0, Nat.zero_lt_succ _⟩ := rfl
          rw [hxs0, hxs1, show (⟨0, Nat.zero_lt_succ _⟩ : Fin (rest.length + 1)) = 0 from rfl,
            hx'0]
          exact hflip
        | succ i =>
          exact hxs'_flip i (by simp only [List.length_cons] at hi; omega)
  have htwo_access : ∀ (x : Fin n → Bool), HasTwoTopColors (cfgOf x) →
      ∃ d₁ d₂ : Fin n, d₁ ≠ d₂ ∧
        HasAccess N ⟨2, by decide⟩ d₁ x ∧ HasAccess N ⟨2, by decide⟩ d₂ x := by
    intro x htwo
    have one_top : ∀ {I col : Finset (Fin n)}, (cfgOf x I).head? = some col →
        ∃ c : Fin n, P₁.part c = col ∧ HasAccess N ⟨1, by decide⟩ c x := by
      intro I col hhd
      have hI : I ∈ P₀.parts := by
        by_contra hnot
        simp [cfgOf, hnot] at hhd
      set z := (I.filter fun j => x j = false).card
      have hz_pos : 0 < z := by
        by_contra h0z
        have hz0 : z = 0 := by omega
        simp [cfgOf, hI, show (I.filter fun j => x j = false).card = 0 from hz0] at hhd
      have hz_le : z ≤ I.card := Finset.card_le_card (Finset.filter_subset _ _)
      have hlt_len : z - 1 < (I.sort (· ≤ ·)).length := by
        rw [Finset.length_sort]
        omega
      set c := (I.sort (· ≤ ·))[z - 1]'hlt_len
      have hcI : c ∈ I := (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem hlt_len)
      have htake : (I.sort (· ≤ ·)).take z =
          (I.sort (· ≤ ·)).take (z - 1) ++ [c] := by
        have hz1 : z = (z - 1) + 1 := by omega
        conv_lhs => rw [hz1]
        rw [List.take_add_one, List.getElem?_eq_getElem hlt_len]
        simp [c]
      have hcol_eq : P₁.part c = col := by
        simp only [cfgOf, hI, ↓reduceIte] at hhd
        change ((((I.sort (· ≤ ·)).take z).reverse).map fun w => P₁.part w).head? = some col at hhd
        rw [htake, List.reverse_append, List.reverse_singleton, List.singleton_append,
          List.map_cons, List.head?_cons, Option.some.injEq] at hhd
        exact hhd
      refine ⟨c, hcol_eq, ?_⟩
      rw [hasAccess_level_one_iff N (by decide : 0 < 3) c x]
      have hP_part : P₀.part c = I := P₀.part_eq_of_mem hI hcI
      have hrank : (I.filter (· < c)).card = z - 1 := rank_in_sort I hlt_len
      have ha0 : (⟨0, by decide⟩ : Fin 3).castSucc = 0 := rfl
      have hcount : (I.filter fun j => N.evalAt x (⟨0, by decide⟩ : Fin 3).castSucc j =
        false).card =
          z := by
        rw [ha0, N.evalAt_zero]
      have ha1 : (⟨1, by decide⟩ : Fin 4) = (⟨0, by decide⟩ : Fin 3).succ := rfl
      have hP_c : P₀.part c ∈ P₀.parts := P₀.part_mem.mpr (Finset.mem_univ c)
      have hc_mem : c ∈ P₀.part c := P₀.mem_part (Finset.mem_univ c)
      refine ⟨?_, ?_⟩
      · rw [ha1, N.evalAt_succ, applyLayer_bool_eq_false_iff P₀ _ hP_c hc_mem, hP_part, hrank,
          hcount]
        omega
      · intro c'' hc'' hlt
        rw [hP_part] at hc''
        by_contra hnot
        have hc''_f : N.evalAt x ⟨1, by decide⟩ c'' = false := Bool.eq_false_iff.mpr hnot
        rw [ha1, N.evalAt_succ, applyLayer_bool_eq_false_iff P₀ _ hP_c
          (by rwa [hP_part]), hP_part] at hc''_f
        have hss : I.filter (· < c) ⊂ I.filter (· < c'') := by
          rw [Finset.ssubset_iff_of_subset (fun r hr => by
            rw [Finset.mem_filter] at hr ⊢
            exact ⟨hr.1, hr.2.trans hlt⟩)]
          exact ⟨c, Finset.mem_filter.mpr ⟨hcI, hlt⟩, by simp⟩
        have hlt_card := Finset.card_lt_card hss
        rw [hcount] at hc''_f
        rw [hrank] at hlt_card
        omega
    obtain ⟨I₁, I₂, col₁, col₂, hcol_ne, hhd₁, hhd₂⟩ := htwo
    obtain ⟨c₁, hc₁_col, hc₁_acc⟩ := one_top hhd₁
    obtain ⟨c₂, hc₂_col, hc₂_acc⟩ := one_top hhd₂
    have ha1_cast : (⟨1, by decide⟩ : Fin 3).castSucc = ⟨1, by decide⟩ := rfl
    have ha1_succ : (⟨1, by decide⟩ : Fin 3).succ = ⟨2, by decide⟩ := rfl
    rw [← ha1_cast] at hc₁_acc hc₂_acc
    obtain ⟨d₁, hd₁_part, hd₁_acc⟩ := hasAccess_after_layer_of_hasAccess N ⟨1, by decide⟩ hc₁_acc
    obtain ⟨d₂, hd₂_part, hd₂_acc⟩ := hasAccess_after_layer_of_hasAccess N ⟨1, by decide⟩ hc₂_acc
    rw [ha1_succ] at hd₁_acc hd₂_acc
    have hd_ne : d₁ ≠ d₂ := by
      rintro rfl
      have hp1 : P₁.part d₁ = P₁.part c₁ :=
        P₁.part_eq_of_mem (P₁.part_mem.mpr (Finset.mem_univ c₁)) hd₁_part
      have hp2 : P₁.part d₁ = P₁.part c₂ :=
        P₁.part_eq_of_mem (P₁.part_mem.mpr (Finset.mem_univ c₂)) hd₂_part
      exact hcol_ne (hc₁_col ▸ hc₂_col ▸ hp1.symm.trans hp2)
    exact ⟨d₁, d₂, hd_ne, hd₁_acc, hd₂_acc⟩
  obtain ⟨ops₁, hval₁, hlen₁, hAB⟩ := cubes_lemma_nine (cfgOf x₀) hn3 hcfg₀_tot
    hcfg₀_stack hcfg₀_col
  have hm2 : 2 ≤ (n + 1) / 2 := by omega
  have hcol₁ : ∀ col : Finset (Fin n),
      (∑ I : Finset (Fin n), (popList (cfgOf x₀) ops₁ I).count col) < (n + 1) / 2 := by
    intro col
    have hle : ∀ (ops : List (Finset (Fin n))) (cfg : CubeConfig (Finset (Fin n)) (Finset (Fin n))),
        (∑ I, (popList cfg ops I).count col) ≤ ∑ I, (cfg I).count col := by
      intro ops
      induction ops with
      | nil => intro cfg; rfl
      | cons op rest ih =>
        intro cfg
        rw [popList_cons]
        exact (ih _).trans (count_popStack_le cfg op col)
    exact (hle ops₁ (cfgOf x₀)).trans_lt (hcfg₀_col col)
  obtain ⟨ops₂, hval₂, htwo₂, htot₂⟩ := cubes_lemma_ten (popList (cfgOf x₀) ops₁) hm2 hcol₁ hAB
  obtain ⟨xs₁, _, hxs₁_cfg, _⟩ := hops_realize ops₁ x₀ hval₁
  let x₁ := xs₁ (Fin.last ops₁.length)
  have hx₁_cfg : cfgOf x₁ = popList (cfgOf x₀) ops₁ := by
    simpa [x₁] using hxs₁_cfg (Fin.last ops₁.length)
  have hval₂' : ValidOps (cfgOf x₁) ops₂ := by rwa [hx₁_cfg]
  obtain ⟨xs₂, _, hxs₂_cfg, hxs₂_flip⟩ := hops_realize ops₂ x₁ hval₂'
  have hops₂_len : n / 2 ≤ ops₂.length := by
    have h1 := totalCubes_popList hval₁
    have h2 := totalCubes_popList hval₂
    omega
  let x_branch : Fin (n / 2 + 1) → (Fin n → Bool) := fun i =>
    xs₂ ⟨i.val, by omega⟩
  have hgb : IsGrowingBranch x_branch := fun i hi =>
    hxs₂_flip i (by omega)
  have hacc : ∀ i : Fin (n / 2 + 1), ∃ d₁ d₂ : Fin n, d₁ ≠ d₂ ∧
      HasAccess N ⟨3 - 1, by decide⟩ d₁ (x_branch i) ∧
      HasAccess N ⟨3 - 1, by decide⟩ d₂ (x_branch i) := by
    intro i
    have htwo_i : HasTwoTopColors (cfgOf (x_branch i)) := by
      have hcfg_eq := hxs₂_cfg ⟨i.val, by omega⟩
      rw [hx₁_cfg] at hcfg_eq
      rw [hcfg_eq]
      exact htwo₂ i.val (by omega)
    exact htwo_access (x_branch i) htwo_i
  have hk_ge2 : 2 ≤ n / 2 + 2 := by omega
  have heq_len : (n / 2 + 2) - 1 = n / 2 + 1 := by omega
  have hres := lastLayerArity_ge_of_growingBranch (hd := (by decide : 1 ≤ 3))
    (hk := hk_ge2) hN (x := fun i : Fin ((n / 2 + 2) - 1) => x_branch ⟨i.val, by omega⟩)
    (fun i hi => hgb i (by omega))
    (fun i => hacc ⟨i.val, by omega⟩)
  simpa using hres

end DepthThreeLowerBound

section Theorem8

/-- **Theorem 8 (`n = 2` counterexample)**: No depth-3 sorting network on `2` wires has arity
at most `1`. Every arity-1 comparator layer acts as the identity and fails on `[true, false]`. -/
theorem theorem_8_n_eq_two :
    ¬ ∃ N : SortingNetwork 2 3, N.Sorts ∧ N.arity ≤ 1 := by
  rintro ⟨N, hN, har⟩
  rw [SortingNetwork.zero_one_principle] at hN
  have hall_single : ∀ a : Fin 3, ∀ i : Fin 2, (N.layers a).part i = {i} := by
    intro a i
    have hcard : ((N.layers a).part i).card ≤ 1 :=
      (card_le_layerArity ((N.layers a).part_mem.mpr (Finset.mem_univ i))).trans
        ((N.layerArity_le_arity a).trans har)
    have himem : i ∈ (N.layers a).part i := (N.layers a).mem_part (Finset.mem_univ i)
    exact Finset.eq_singleton_iff_unique_mem.mpr ⟨himem, fun j hj => by
      by_contra hjne
      have hsub : {j, i} ⊆ (N.layers a).part i := by
        intro r hr
        rw [Finset.mem_insert, Finset.mem_singleton] at hr
        rcases hr with rfl | rfl <;> assumption
      have h2 := Finset.card_le_card hsub
      rw [Finset.card_pair hjne] at h2
      omega⟩
  have happly_id : ∀ a : Fin 3, ∀ b : Fin 2 → Bool, applyLayer (N.layers a) b = b := by
    intro a b
    apply applyLayer_eq_self_of_monotoneOn
    intro I hI i₁ hi₁ i₂ hi₂ hle
    have hp := (N.layers a).part_eq_of_mem hI hi₁
    have hp2 : I = {i₁} := hp.symm.trans (hall_single a i₁)
    simp only [hp2, Finset.mem_coe, Finset.mem_singleton] at hi₂
    subst hi₂
    exact le_rfl
  let x : Fin 2 → Bool := fun i => if i.val = 0 then true else false
  have hout : N.output x = x := by
    rw [N.output_eq_evalAt]
    have h0 : N.evalAt x 0 = x := N.evalAt_zero x
    have h1 : N.evalAt x 1 = x := by
      change N.evalAt x (0 : Fin 3).succ = x
      rw [N.evalAt_succ, Fin.castSucc_zero, h0, happly_id 0 x]
    have h2 : N.evalAt x 2 = x := by
      change N.evalAt x (1 : Fin 3).succ = x
      rw [N.evalAt_succ, show (1 : Fin 3).castSucc = 1 from rfl, h1, happly_id 1 x]
    have h3 : N.evalAt x (Fin.last 3) = x := by
      change N.evalAt x (2 : Fin 3).succ = x
      rw [N.evalAt_succ, show (2 : Fin 3).castSucc = 2 from rfl, h2, happly_id 2 x]
    exact h3
  have hmono := hN x (by decide : (0 : Fin 2) ≤ 1)
  rw [hout] at hmono
  exact absurd hmono (by simp [x])

/-- Lower bound for depth-3 sorting networks on `n ≥ 3` wires: `⌈n / 2⌉ ≤ N.arity`. -/
theorem depth_three_arity_ge {n : ℕ} (hn3 : 3 ≤ n) {N : SortingNetwork n 3} (hN : N.Sorts) :
    (n + 1) / 2 ≤ N.arity := by
  by_contra hlt
  push Not at hlt
  have h0 : layerArity (N.layers ⟨0, by decide⟩) < (n + 1) / 2 :=
    (N.layerArity_le_arity ⟨0, by decide⟩).trans_lt hlt
  have h1 : layerArity (N.layers ⟨1, by decide⟩) < (n + 1) / 2 :=
    (N.layerArity_le_arity ⟨1, by decide⟩).trans_lt hlt
  have h2 := depth_three_lower_bound hn3 hN h0 h1
  have h2_ar : n / 2 + 2 ≤ N.arity := h2.trans (N.layerArity_le_arity ⟨2, by decide⟩)
  omega

/-- **Theorem 8 (Repaired for `n ≥ 3`)**: For `n ≥ 3`, the minimal arity `k` for which a
depth-3 sorting network on `n` wires exists is `⌈n / 2⌉`. -/
theorem depth_three_min_arity {n : ℕ} (hn3 : 3 ≤ n) :
    (∃ N : SortingNetwork n 3, N.Sorts ∧ N.arity = (n + 1) / 2) ∧
      ∀ N : SortingNetwork n 3, N.Sorts → (n + 1) / 2 ≤ N.arity := by
  constructor
  · obtain ⟨N, hN, har⟩ := exists_sorts_depth_three n
    have hn2 : n ≠ 2 := by omega
    simp only [hn2, ↓reduceIte] at har
    have hge := depth_three_arity_ge hn3 hN
    exact ⟨N, hN, le_antisymm har hge⟩
  · intro N hN
    exact depth_three_arity_ge hn3 hN

/-- **Theorem 8 (Exact minimal arity for all `n`)**: The minimal arity `k` for which a depth-3
sorting network on `n` wires exists is `2` when `n = 2`, and `⌈n / 2⌉` for all `n ≠ 2`. -/
theorem depth_three_min_arity_exact (n : ℕ) :
    (∃ N : SortingNetwork n 3, N.Sorts ∧ N.arity = if n = 2 then 2 else (n + 1) / 2) ∧
      ∀ N : SortingNetwork n 3, N.Sorts → (if n = 2 then 2 else (n + 1) / 2) ≤ N.arity := by
  by_cases hn0 : n = 0
  · subst hn0
    refine ⟨?_, fun N _ => by simp⟩
    obtain ⟨N, hN, har⟩ := exists_sorts_depth_three 0
    simp only [OfNat.zero_ne_ofNat, ↓reduceIte, Nat.zero_add] at har ⊢
    exact ⟨N, hN, Nat.le_zero.mp har⟩
  by_cases hn1 : n = 1
  · subst hn1
    refine ⟨?_, fun N _ => ?_⟩
    · obtain ⟨N, hN, har⟩ := exists_sorts_depth_three 1
      have hpos := N.arity_pos Nat.one_pos (by decide : 0 < 3)
      simp only [OfNat.one_ne_ofNat, ↓reduceIte] at har ⊢
      exact ⟨N, hN, by omega⟩
    · have hpos := N.arity_pos Nat.one_pos (by decide : 0 < 3)
      simp only [OfNat.one_ne_ofNat, ↓reduceIte]
      omega
  by_cases hn2 : n = 2
  · subst hn2
    refine ⟨?_, fun N hN => ?_⟩
    · obtain ⟨N, hN, har⟩ := exists_sorts_depth_three 2
      simp only [↓reduceIte] at har ⊢
      by_contra hnone
      have har1 : N.arity ≤ 1 := by
        by_contra hgt
        exact hnone ⟨N, hN, by omega⟩
      exact theorem_8_n_eq_two ⟨N, hN, har1⟩
    · simp only [↓reduceIte]
      by_contra hlt
      exact theorem_8_n_eq_two ⟨N, hN, by omega⟩
  have hn3 : 3 ≤ n := by omega
  obtain ⟨hex, hmin⟩ := depth_three_min_arity hn3
  simpa [hn2] using And.intro hex hmin

end Theorem8

end Papers.lipics_itcs_2023_43
