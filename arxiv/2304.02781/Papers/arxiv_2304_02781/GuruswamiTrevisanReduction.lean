module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Kozachinskiy, "Inapproximability
   of sufficient reasons for decision trees", arXiv:2304.02781,
   https://arxiv.org/abs/2304.02781. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_02781.Defs
public import Papers.arxiv_2304_02781.SmoothLabelCover
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Executable Guruswami–Trevisan Reduction (`arXiv:2304.02781`, Section 4)

Constructs the executable polynomial-time reduction `smoothToOneInEKHS` from a regular,
loopless 3-coloring + equality CSP (`Graph Bool`) to `OneInEKHS` of exact clause width `6 ^ r`,
and proves its exact-width well-formedness, nonemptiness, and polynomial-time computability.

## Main definitions

* `SmoothGamma`: right-label alphabet `(Fin s → Fin 3) × (Fin (r - s) → Fin 6)`.
* `listPow`, `listDistinctPow`, `incEdgeTuplesFrom`: list enumerations used by the reduction.
* `fin6Code`, `tupleCodeOf`, `varCode`: injective variable coding.
* `smoothClause`, `smoothToOneInEKHS`: the executable reduction to `OneInEKHS`.

## Main results

* `list_getD_eq`, `list_sum_map_finRange`: safe list indexing and `finRange` sum helpers.
* `isExactKHS_smoothToOneInEKHS`: every clause has exact width `6 ^ r` and no duplicates.
* `smoothToOneInEKHS_ne_nil`: nonemptiness under regularity and `m ≤ D' ^ s`.
* `countSatOneIn_and_length_smoothToOneInEKHS`: exact clause-counting identity on regular graphs.
* `isPolyTime_smoothToOneInEKHS`: polynomial-time computability for fixed `(r, s, m)`.
-/

public section

namespace Papers.arxiv_2304_02781

open Cslib Cslib.Complexity Cslib.PCP Cslib.PCP.Encoded
open Turing.MultiTapeTM

/-- Safe `getD` reduction when `i < l.length`. -/
theorem list_getD_eq {α : Type*} (l : List α) (d : α) {i : ℕ} (hi : i < l.length) :
    l.getD i d = l[i] := by
  simp [List.getD_eq_getElem?_getD, hi]

/-- Sum of `f` mapped over `List.finRange m` equals `∑ j : Fin m, f j`. -/
theorem list_sum_map_finRange {m : ℕ} (f : Fin m → ℕ) :
    ((List.finRange m).map f).sum = ∑ j : Fin m, f j := by
  rw [← List.sum_toFinset _ (List.nodup_finRange m)]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext j
  simp

/-- Right-label alphabet of the `(r, s)`-smooth repetition:
`(Fin s → Fin 3) × (Fin (r - s) → Fin 6)`. -/
abbrev SmoothGamma (r s : ℕ) := (Fin s → Fin 3) × (Fin (r - s) → Fin 6)

/-- Cartesian power of a list: all lists of length `n` with entries in `xs`. -/
@[expose] def listPow {α : Type*} : ℕ → List α → List (List α)
  | 0, _ => [[]]
  | n + 1, xs => xs.flatMap fun x => (listPow n xs).map fun ys => x :: ys

theorem length_listPow {α : Type*} (n : ℕ) (xs : List α) :
    (listPow n xs).length = xs.length ^ n := by
  induction n with
  | zero => simp [listPow]
  | succ n ih =>
    simp [listPow, List.length_flatMap, ih, List.map_const', List.sum_replicate, pow_succ']

theorem mem_listPow_iff {α : Type*} {n : ℕ} {xs ys : List α} :
    ys ∈ listPow n xs ↔ ys.length = n ∧ ∀ y ∈ ys, y ∈ xs := by
  induction n generalizing ys with
  | zero =>
    simp only [listPow, List.mem_singleton, List.length_eq_zero_iff]
    constructor
    · rintro rfl; exact ⟨rfl, fun _ h => absurd h List.not_mem_nil⟩
    · rintro ⟨h, _⟩; exact h
  | succ n ih =>
    simp only [listPow, List.mem_flatMap, List.mem_map]
    constructor
    · rintro ⟨x, hx, ys', hys', rfl⟩
      obtain ⟨hlen, hmem⟩ := ih.1 hys'
      refine ⟨by simp [hlen], fun y hy => ?_⟩
      rcases List.mem_cons.1 hy with rfl | hy'
      · exact hx
      · exact hmem y hy'
    · rintro ⟨hlen, hmem⟩
      rcases ys with _ | ⟨x, ys'⟩
      · simp at hlen
      · refine ⟨x, hmem x (List.mem_cons_self ..), ys',
          ih.2 ⟨by simpa using hlen, fun y hy => hmem y (List.mem_cons_of_mem _ hy)⟩, rfl⟩

private theorem pairwise_disjoint_map_cons {α : Type*} {xs : List α} (hxs : xs.Nodup)
    (f : α → List (List α)) :
    xs.Pairwise fun x y => List.Disjoint ((f x).map (List.cons x)) ((f y).map (List.cons y)) := by
  refine List.Pairwise.imp (fun {x y} hxy => ?_) hxs
  rw [List.disjoint_left]
  intro l hl1 hl2
  obtain ⟨_, _, rfl⟩ := List.mem_map.1 hl1
  obtain ⟨_, _, heq⟩ := List.mem_map.1 hl2
  exact hxy (List.cons.inj heq).1.symm

theorem nodup_listPow {α : Type*} {n : ℕ} {xs : List α} (hxs : xs.Nodup) :
    (listPow n xs).Nodup := by
  induction n with
  | zero => simp [listPow]
  | succ n ih =>
    rw [listPow, List.nodup_flatMap]
    exact ⟨fun x _ => ih.map List.cons_injective,
      pairwise_disjoint_map_cons hxs fun _ => listPow n xs⟩

/-- All `k`-tuples of pairwise distinct elements of `xs`. -/
@[expose] def listDistinctPow {α : Type*} [DecidableEq α] : ℕ → List α → List (List α)
  | 0, _ => [[]]
  | k + 1, xs =>
    xs.flatMap fun x =>
      ((listDistinctPow k xs).filter fun ys => decide (x ∉ ys)).map fun ys => x :: ys

theorem mem_listDistinctPow_iff {α : Type*} [DecidableEq α] {k : ℕ} {xs ys : List α} :
    ys ∈ listDistinctPow k xs ↔ ys.length = k ∧ ys.Nodup ∧ ∀ y ∈ ys, y ∈ xs := by
  induction k generalizing ys with
  | zero =>
    simp only [listDistinctPow, List.mem_singleton, List.length_eq_zero_iff]
    constructor
    · rintro rfl; exact ⟨rfl, List.nodup_nil, fun _ h => absurd h List.not_mem_nil⟩
    · rintro ⟨h, _⟩; exact h
  | succ k ih =>
    simp only [listDistinctPow, List.mem_flatMap, List.mem_map, List.mem_filter, decide_eq_true_eq]
    constructor
    · rintro ⟨x, hx, ys', ⟨hys', hnot⟩, rfl⟩
      obtain ⟨hlen, hnd, hmem⟩ := ih.1 hys'
      refine ⟨by simp [hlen], List.nodup_cons.2 ⟨hnot, hnd⟩, fun y hy => ?_⟩
      rcases List.mem_cons.1 hy with rfl | hy'
      · exact hx
      · exact hmem y hy'
    · rintro ⟨hlen, hnd, hmem⟩
      rcases ys with _ | ⟨x, ys'⟩
      · simp at hlen
      · obtain ⟨hnot, hnd'⟩ := List.nodup_cons.1 hnd
        exact ⟨x, hmem x (List.mem_cons_self ..), ys',
          ⟨ih.2 ⟨by simpa using hlen, hnd', fun y hy => hmem y (List.mem_cons_of_mem _ hy)⟩,
            hnot⟩, rfl⟩

theorem nodup_listDistinctPow {α : Type*} [DecidableEq α] {k : ℕ} {xs : List α} (hxs : xs.Nodup) :
    (listDistinctPow k xs).Nodup := by
  induction k with
  | zero => simp [listDistinctPow]
  | succ k ih =>
    rw [listDistinctPow, List.nodup_flatMap]
    exact ⟨fun x _ => (ih.filter _).map List.cons_injective,
      pairwise_disjoint_map_cons hxs fun x =>
        (listDistinctPow k xs).filter fun ys => decide (x ∉ ys)⟩

/-- All `len`-tuples of incident half-edges for `v_S[start], …, v_S[start + len - 1]`. -/
@[expose] def incEdgeTuplesFrom (G : Graph Bool) (v_S : List ℕ) :
    ℕ → ℕ → List (List (ℕ × Bool))
  | _, 0 => [[]]
  | start, len + 1 =>
    (incEdges G (v_S.getD start 0)).flatMap fun p =>
      (incEdgeTuplesFrom G v_S (start + 1) len).map fun ps => p :: ps

theorem mem_incEdgeTuplesFrom_iff (G : Graph Bool) (v_S : List ℕ) (start len : ℕ)
    (ps : List (ℕ × Bool)) :
    ps ∈ incEdgeTuplesFrom G v_S start len ↔
      ps.length = len ∧ ∀ j : ℕ, j < len →
        ps.getD j (0, false) ∈ incEdges G (v_S.getD (start + j) 0) := by
  induction len generalizing start ps with
  | zero =>
    simp only [incEdgeTuplesFrom, List.mem_singleton, List.length_eq_zero_iff]
    constructor
    · rintro rfl; exact ⟨rfl, fun _ hj => by omega⟩
    · rintro ⟨h, _⟩; exact h
  | succ len ih =>
    simp only [incEdgeTuplesFrom, List.mem_flatMap, List.mem_map]
    constructor
    · rintro ⟨p, hp, qs, hqs, rfl⟩
      obtain ⟨hlen, hmem⟩ := (ih (start + 1) qs).1 hqs
      refine ⟨by simp [hlen], fun j hj => ?_⟩
      cases j with
      | zero => simpa using hp
      | succ j =>
        have := hmem j (by omega)
        simpa [Nat.add_assoc, Nat.add_comm 1 j] using this
    · rintro ⟨hlen, hmem⟩
      rcases ps with _ | ⟨p, qs⟩
      · simp at hlen
      · refine ⟨p, by simpa using hmem 0 (by omega), qs, (ih (start + 1) qs).2
          ⟨by simpa using hlen, fun j hj => ?_⟩, rfl⟩
        have := hmem (j + 1) (by omega)
        simpa [Nat.add_assoc, Nat.add_comm 1 j] using this

theorem nodup_incEdgeTuplesFrom (G : Graph Bool) (v_S : List ℕ) (start len : ℕ) :
    (incEdgeTuplesFrom G v_S start len).Nodup := by
  induction len generalizing start with
  | zero => simp [incEdgeTuplesFrom]
  | succ len ih =>
    rw [incEdgeTuplesFrom, List.nodup_flatMap]
    exact ⟨fun _ _ => (ih (start + 1)).map List.cons_injective,
      pairwise_disjoint_map_cons (nodup_incEdges G _) fun _ =>
        incEdgeTuplesFrom G v_S (start + 1) len⟩

/-- Fixed kernel-opaque exhaustive duplicate-free list of any finite type. -/
private theorem exists_univ_nodup_list (α : Type*) [Finite α] :
    ∃ l : List α, l.Nodup ∧ ∀ x : α, x ∈ l := by
  have := Fintype.ofFinite α
  let e := Fintype.equivFin α
  exact ⟨(List.finRange _).map e.symm, (List.nodup_finRange _).map e.symm.injective,
    fun x => List.mem_map.2 ⟨e x, List.mem_finRange _, e.symm_apply_apply x⟩⟩

/-- Kernel-opaque list of all `SubsetChoice r s`. -/
noncomputable def allSubsetChoices (r s : ℕ) : List (SubsetChoice r s) :=
  Classical.choose (exists_univ_nodup_list (SubsetChoice r s))

theorem nodup_allSubsetChoices (r s : ℕ) : (allSubsetChoices r s).Nodup :=
  (Classical.choose_spec (exists_univ_nodup_list (SubsetChoice r s))).1

theorem mem_allSubsetChoices {r s : ℕ} (S : SubsetChoice r s) : S ∈ allSubsetChoices r s :=
  (Classical.choose_spec (exists_univ_nodup_list (SubsetChoice r s))).2 S

/-- Kernel-opaque list of all `Fin r → Fin 6`. -/
noncomputable def allFin6Tuples (r : ℕ) : List (Fin r → Fin 6) :=
  Classical.choose (exists_univ_nodup_list (Fin r → Fin 6))

theorem nodup_allFin6Tuples (r : ℕ) : (allFin6Tuples r).Nodup :=
  (Classical.choose_spec (exists_univ_nodup_list (Fin r → Fin 6))).1

theorem mem_allFin6Tuples {r : ℕ} (a : Fin r → Fin 6) : a ∈ allFin6Tuples r :=
  (Classical.choose_spec (exists_univ_nodup_list (Fin r → Fin 6))).2 a

/-- Kernel-opaque list of all colorings `SmoothGamma r s → Fin m`. -/
noncomputable def allColorings (r s m : ℕ) : List (SmoothGamma r s → Fin m) :=
  Classical.choose (exists_univ_nodup_list (SmoothGamma r s → Fin m))

theorem nodup_allColorings (r s m : ℕ) : (allColorings r s m).Nodup :=
  (Classical.choose_spec (exists_univ_nodup_list (SmoothGamma r s → Fin m))).1

theorem mem_allColorings {r s m : ℕ} (χ : SmoothGamma r s → Fin m) :
    χ ∈ allColorings r s m :=
  (Classical.choose_spec (exists_univ_nodup_list (SmoothGamma r s → Fin m))).2 χ

/-- Base-`6` code of `a : Fin r → Fin 6` in `[0, 6 ^ r)`. -/
@[expose] def fin6Code : ∀ {r : ℕ}, (Fin r → Fin 6) → ℕ
  | 0, _ => 0
  | _ + 1, a => (a 0).val + 6 * fin6Code (fun i => a i.succ)

theorem fin6Code_lt {r : ℕ} (a : Fin r → Fin 6) : fin6Code a < 6 ^ r := by
  induction r with
  | zero => simp [fin6Code]
  | succ r ih =>
    simp only [fin6Code, pow_succ']
    have h0 := (a 0).isLt
    have h1 := ih (fun i => a i.succ)
    omega

theorem fin6Code_injective {r : ℕ} : Function.Injective (@fin6Code r) := by
  induction r with
  | zero => intro a b _; funext i; exact Fin.elim0 i
  | succ r ih =>
    intro a b h
    simp only [fin6Code] at h
    have h0 : (a 0).val = (b 0).val := by
      have ha := (a 0).isLt; have hb := (b 0).isLt; omega
    have htail : fin6Code (fun i => a i.succ) = fin6Code (fun i => b i.succ) := by omega
    have hrest := ih htail
    funext i
    refine Fin.cases (Fin.ext h0) (fun j => congrFun hrest j) i

/-- Mixed-radix base-`B` code of a fixed-length `r` tuple `f : Fin r → ℕ`. -/
@[expose] def tupleCodeOf : ∀ {r : ℕ}, ℕ → (Fin r → ℕ) → ℕ
  | 0, _, _ => 0
  | _ + 1, B, f => f 0 + B * tupleCodeOf B (fun i => f i.succ)

theorem tupleCodeOf_injective {r B : ℕ} {f g : Fin r → ℕ}
    (hf : ∀ i, f i < B) (hg : ∀ i, g i < B) (h : tupleCodeOf B f = tupleCodeOf B g) :
    f = g := by
  induction r with
  | zero => funext i; exact Fin.elim0 i
  | succ r ih =>
    simp only [tupleCodeOf] at h
    have h0 : f 0 = g 0 := by
      have h1 := hf 0; have h2 := hg 0
      have hmod := congrArg (· % B) h
      rwa [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hmod
    have htail : tupleCodeOf B (fun i => f i.succ) = tupleCodeOf B (fun i => g i.succ) := by
      have hB : 0 < B := lt_of_le_of_lt (Nat.zero_le _) (hf 0)
      have hmul : B * tupleCodeOf B (fun i => f i.succ) =
          B * tupleCodeOf B (fun i => g i.succ) := by omega
      exact Nat.eq_of_mul_eq_mul_left hB hmul
    have hrest := ih (fun i => hf i.succ) (fun i => hg i.succ) htail
    funext i
    refine Fin.cases h0 (fun j => congrFun hrest j) i

/-- Variable code of `(u, a)` in `smoothToOneInEKHS`: `tupleCodeOf (M + 1) u * 6 ^ r + fin6Code a`.
-/
@[expose] def varCode {r : ℕ} (M : ℕ) (u : Fin r → ℕ) (a : Fin r → Fin 6) : ℕ :=
  tupleCodeOf (M + 1) u * 6 ^ r + fin6Code a

theorem varCode_injective {r M : ℕ} {u₁ u₂ : Fin r → ℕ} {a₁ a₂ : Fin r → Fin 6}
    (hu₁ : ∀ i, u₁ i < M + 1) (hu₂ : ∀ i, u₂ i < M + 1)
    (h : varCode M u₁ a₁ = varCode M u₂ a₂) : u₁ = u₂ ∧ a₁ = a₂ := by
  unfold varCode at h
  have ha₁ := fin6Code_lt a₁
  have ha₂ := fin6Code_lt a₂
  have hpos : 0 < 6 ^ r := by positivity
  have ha_eq : fin6Code a₁ = fin6Code a₂ := by
    have hmod := congrArg (· % 6 ^ r) h
    rwa [Nat.mul_add_mod_self_right, Nat.mul_add_mod_self_right,
      Nat.mod_eq_of_lt ha₁, Nat.mod_eq_of_lt ha₂] at hmod
  have hu_eq : tupleCodeOf (M + 1) u₁ = tupleCodeOf (M + 1) u₂ := by
    have hmul : tupleCodeOf (M + 1) u₁ * 6 ^ r = tupleCodeOf (M + 1) u₂ * 6 ^ r := by omega
    exact Nat.eq_of_mul_eq_mul_right hpos hmul
  exact ⟨tupleCodeOf_injective hu₁ hu₂ hu_eq, fin6Code_injective ha_eq⟩

/-- Projection `SmoothGamma r s` of an executable half-edge list `ps : List (ℕ × Bool)` (length `s`)
at answer `a : Fin r → Fin 6`. -/
@[expose] noncomputable def projOfList (G : Graph Bool) {r s : ℕ} (S : SubsetChoice r s)
    (ps : List (ℕ × Bool)) (a : Fin r → Fin 6) : SmoothGamma r s :=
  (fun j => projAt G (ps.getD j.val (0, false)) (a (orderEmb S j)),
   fun j => a (complEmb S j))

/-- Left endpoint tuple `Fin r → ℕ` built from `S`, `u_bar : List ℕ`, and `ps : List (ℕ × Bool)`.
-/
@[expose] noncomputable def uOfList {r s : ℕ} (S : SubsetChoice r s) (u_bar : List ℕ)
    (ps : List (ℕ × Bool)) : Fin r → ℕ :=
  fun i =>
    match (splitEquiv S).symm i with
    | .inl j => (ps.getD j.val (0, false)).1
    | .inr j => u_bar.getD j.val 0

/-- Single `OneInEKHS` clause for `(S, u_bar, e, χ)` where `e` is an `m`-list of `s`-tuples of
incident half-edges. -/
@[expose] noncomputable def smoothClause (G : Graph Bool) {r s m : ℕ} (S : SubsetChoice r s)
    (u_bar : List ℕ) (e : List (List (ℕ × Bool))) (χ : SmoothGamma r s → Fin m) : List ℕ :=
  (List.finRange m).flatMap fun j =>
    let ps := e.getD j.val []
    ((allFin6Tuples r).filter fun a => decide (χ (projOfList G S ps a) = j)).map
      fun a => varCode G.edges.length (uOfList S u_bar ps) a

/-- Executable Guruswami–Trevisan reduction from a `Graph Bool` CSP to `OneInEKHS`. -/
@[expose] noncomputable def smoothToOneInEKHS (r s m : ℕ) (G : Graph Bool) : OneInEKHS :=
  (allSubsetChoices r s).flatMap fun S =>
    (listPow s (List.range G.vertices)).flatMap fun v_S =>
      (listPow (r - s) (List.range G.edges.length)).flatMap fun u_bar =>
        (listDistinctPow m (incEdgeTuplesFrom G v_S 0 s)).flatMap fun e =>
          (allColorings r s m).map fun χ => smoothClause G S u_bar e χ

/-- Every clause of `smoothToOneInEKHS r s m G` has exact width `6 ^ r` and no duplicate
variables whenever `G` is loopless. -/
theorem isExactKHS_smoothToOneInEKHS {r s m : ℕ} {G : Graph Bool} (hloop : G.IsLoopless) :
    IsExactKHS (6 ^ r) (smoothToOneInEKHS r s m G) := by
  classical
  intro c hc
  simp only [smoothToOneInEKHS, List.mem_flatMap, List.mem_map] at hc
  obtain ⟨S, _, v_S, hv_S, u_bar, hu_bar, e, he, χ, _, rfl⟩ := hc
  obtain ⟨hv_len, hv_mem⟩ := mem_listPow_iff.1 hv_S
  obtain ⟨hub_len, hub_mem⟩ := mem_listPow_iff.1 hu_bar
  obtain ⟨he_len, he_nd, he_mem⟩ := mem_listDistinctPow_iff.1 he
  have hps_mem : ∀ j : Fin m, e.getD j.val [] ∈ incEdgeTuplesFrom G v_S 0 s := by
    intro j
    have hj : j.val < e.length := by omega
    rw [list_getD_eq _ _ hj]
    exact he_mem _ (List.getElem_mem hj)
  have hu_lt : ∀ (j : Fin m) (i : Fin r),
      uOfList S u_bar (e.getD j.val []) i < G.edges.length := by
    intro j i
    unfold uOfList
    cases h : (splitEquiv S).symm i with
    | inl t =>
      have ht := ((mem_incEdgeTuplesFrom_iff G v_S 0 s _).1 (hps_mem j)).2 t.val t.isLt
      exact ((mem_incEdges_iff G _ _).1 ht).1
    | inr t =>
      have hlt : t.val < u_bar.length := by omega
      dsimp only
      rw [list_getD_eq _ _ hlt]
      exact List.mem_range.1 (hub_mem _ (List.getElem_mem hlt))
  have hu_inj : ∀ (j₁ j₂ : Fin m),
      uOfList S u_bar (e.getD j₁.val []) = uOfList S u_bar (e.getD j₂.val []) → j₁ = j₂ := by
    intro j₁ j₂ hu
    have hps_eq : e.getD j₁.val [] = e.getD j₂.val [] := by
      have hlen1 := ((mem_incEdgeTuplesFrom_iff G v_S 0 s _).1 (hps_mem j₁)).1
      have hlen2 := ((mem_incEdgeTuplesFrom_iff G v_S 0 s _).1 (hps_mem j₂)).1
      refine List.ext_getElem (by omega) fun t ht1 ht2 => ?_
      have h1 := ((mem_incEdgeTuplesFrom_iff G v_S 0 s _).1 (hps_mem j₁)).2 t (by omega)
      have h2 := ((mem_incEdgeTuplesFrom_iff G v_S 0 s _).1 (hps_mem j₂)).2 t (by omega)
      rw [Nat.zero_add] at h1 h2
      rw [list_getD_eq _ _ ht1] at h1
      rw [list_getD_eq _ _ ht2] at h2
      have hfst : ((e.getD j₁.val [])[t]'ht1).1 = ((e.getD j₂.val [])[t]'ht2).1 := by
        have hi := congrFun hu (orderEmb S ⟨t, by omega⟩)
        simp only [uOfList, ← splitEquiv_inl, Equiv.symm_apply_apply] at hi
        rwa [list_getD_eq _ _ ht1, list_getD_eq _ _ ht2] at hi
      have hmem1 := (mem_incEdges_iff G _ _).1 h1
      have hmem2 := (mem_incEdges_iff G _ _).1 h2
      have hsnd : ((e.getD j₁.val [])[t]'ht1).2 = ((e.getD j₂.val [])[t]'ht2).2 := by
        have he1 := hmem1.2; have he2 := hmem2.2
        rw [hfst] at he1
        have hlt2 := hmem2.1
        have hne : (G.edgeAt false ((e.getD j₂.val [])[t]'ht2).1).src ≠
            (G.edgeAt false ((e.getD j₂.val [])[t]'ht2).1).dst := by
          rw [Graph.edgeAt, list_getD_eq _ _ hlt2]
          exact hloop _ (List.getElem_mem hlt2)
        cases hb1 : ((e.getD j₁.val [])[t]'ht1).2 <;>
          cases hb2 : ((e.getD j₂.val [])[t]'ht2).2 <;> simp_all
      exact Prod.ext hfst hsnd
    have hj1 : j₁.val < e.length := by omega
    have hj2 : j₂.val < e.length := by omega
    rw [list_getD_eq _ _ hj1, list_getD_eq _ _ hj2] at hps_eq
    exact Fin.ext ((List.Nodup.getElem_inj_iff he_nd).1 hps_eq)
  have hfiber : ∀ (j : Fin m) (b : SmoothGamma r s),
      (Finset.univ.filter fun a : Fin r → Fin 6 =>
        projOfList G S (e.getD j.val []) a = b).card = 2 ^ s := by
    intro j b
    let eqv : (Fin r → Fin 6) ≃ (Fin s → Fin 6) × (Fin (r - s) → Fin 6) :=
      (Equiv.arrowCongr (splitEquiv S).symm (Equiv.refl _)).trans
        (Equiv.sumArrowEquivProdArrow _ _ _)
    have hcard : (Finset.univ.filter fun a : Fin r → Fin 6 =>
          projOfList G S (e.getD j.val []) a = b).card =
        (Finset.univ.filter fun f : Fin s → Fin 6 =>
          ∀ t : Fin s, projAt G ((e.getD j.val []).getD t.val (0, false)) (f t) = b.1 t).card := by
      refine Finset.card_bij (fun a _ => (eqv a).1) (fun a ha => ?_) (fun a₁ ha₁ a₂ ha₂ h => ?_)
        (fun f hf => ⟨eqv.symm (f, b.2), ?_, by simp⟩)
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
        intro t
        have := congrFun (congrArg Prod.fst ha) t
        simpa [eqv, projOfList, ← splitEquiv_inl] using this
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha₁ ha₂
        apply eqv.injective
        refine Prod.ext h (funext fun t => ?_)
        have h1 := congrFun (congrArg Prod.snd ha₁) t
        have h2 := congrFun (congrArg Prod.snd ha₂) t
        simpa [eqv, projOfList, ← splitEquiv_inr] using h1.trans h2.symm
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf ⊢
        refine Prod.ext (funext fun t => ?_) (funext fun t => ?_)
        · simpa [eqv, projOfList, ← splitEquiv_inl, Equiv.sumArrowEquivProdArrow] using hf t
        · simp [eqv, projOfList, ← splitEquiv_inr, Equiv.sumArrowEquivProdArrow]
    rw [hcard]
    have hpi : (Finset.univ.filter fun f : Fin s → Fin 6 =>
          ∀ t : Fin s, projAt G ((e.getD j.val []).getD t.val (0, false)) (f t) = b.1 t) =
        Fintype.piFinset fun t : Fin s =>
          Finset.univ.filter fun x : Fin 6 =>
            projAt G ((e.getD j.val []).getD t.val (0, false)) x = b.1 t := by
      ext f; simp [Fintype.mem_piFinset]
    rw [hpi, Fintype.card_piFinset]
    simp [card_fiber_projAt]
  constructor
  · unfold smoothClause
    rw [List.length_flatMap]
    have hsum : ((List.finRange m).map fun j =>
        (((allFin6Tuples r).filter fun a =>
          decide (χ (projOfList G S (e.getD j.val []) a) = j)).map
          fun a => varCode G.edges.length (uOfList S u_bar (e.getD j.val [])) a).length).sum =
        ∑ j : Fin m, (Finset.univ.filter fun a : Fin r → Fin 6 =>
          χ (projOfList G S (e.getD j.val []) a) = j).card := by
      rw [list_sum_map_finRange]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [List.length_map, ← List.countP_eq_length_filter]
      have htoFin : (allFin6Tuples r).countP
          (fun a => decide (χ (projOfList G S (e.getD j.val []) a) = j)) =
          ((allFin6Tuples r).toFinset.filter fun a =>
            χ (projOfList G S (e.getD j.val []) a) = j).card := by
        rw [List.countP_eq_length_filter,
          ← List.toFinset_card_of_nodup ((nodup_allFin6Tuples r).filter _), List.toFinset_filter]
        rfl
      rw [htoFin]
      congr 1
      ext a
      simp [mem_allFin6Tuples]
    rw [hsum]
    have hfib_sum : ∀ j : Fin m,
        (Finset.univ.filter fun a : Fin r → Fin 6 =>
          χ (projOfList G S (e.getD j.val []) a) = j).card =
        2 ^ s * (Finset.univ.filter fun b : SmoothGamma r s => χ b = j).card := by
      intro j
      have hbu : (Finset.univ.filter fun a : Fin r → Fin 6 =>
            χ (projOfList G S (e.getD j.val []) a) = j) =
          (Finset.univ.filter fun b : SmoothGamma r s => χ b = j).biUnion fun b =>
            Finset.univ.filter fun a : Fin r → Fin 6 =>
              projOfList G S (e.getD j.val []) a = b := by
        ext a; simp
      rw [hbu, Finset.card_biUnion]
      · rw [Finset.sum_congr rfl (fun b _ => hfiber j b), Finset.sum_const, smul_eq_mul, mul_comm]
      · intro b₁ _ b₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro a h1 h2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
        exact hne (h1.symm.trans h2)
    simp_rw [hfib_sum, ← Finset.mul_sum]
    have hpart : (∑ j : Fin m, (Finset.univ.filter fun b : SmoothGamma r s => χ b = j).card) =
        Fintype.card (SmoothGamma r s) := by
      simp only [Finset.card_eq_sum_ones, Finset.sum_filter]
      rw [Finset.sum_comm]
      simp
    rw [hpart]
    have hcardG : Fintype.card (SmoothGamma r s) = 3 ^ s * 6 ^ (r - s) := by
      simp [SmoothGamma, Fintype.card_prod, Fintype.card_fin]
    have hsr : s ≤ r := by
      have := Finset.card_le_univ S.val
      simpa [S.prop] using this
    rw [hcardG, ← mul_assoc, ← mul_pow, show 2 * 3 = 6 from rfl, ← pow_add,
      Nat.add_sub_of_le hsr]
  · unfold smoothClause
    rw [List.nodup_flatMap]
    refine ⟨fun j _ => ?_, ?_⟩
    · refine ((nodup_allFin6Tuples r).filter _).map_on fun a₁ _ a₂ _ h => ?_
      exact (varCode_injective (fun i => by have := hu_lt j i; omega)
        (fun i => by have := hu_lt j i; omega) h).2
    · refine List.Pairwise.imp (fun {j₁ j₂} hj => ?_) (List.nodup_finRange m)
      change List.Disjoint _ _
      rw [List.disjoint_left]
      intro x hx1 hx2
      obtain ⟨a₁, _, rfl⟩ := List.mem_map.1 hx1
      obtain ⟨a₂, _, heq⟩ := List.mem_map.1 hx2
      exact hj (hu_inj j₂ j₁ (varCode_injective (fun i => by have := hu_lt j₂ i; omega)
        (fun i => by have := hu_lt j₁ i; omega) heq).1).symm

/-- Nonemptiness of `smoothToOneInEKHS r s m G`. -/
theorem smoothToOneInEKHS_ne_nil {r s m : ℕ} {G : Graph Bool}
    (hm : 1 ≤ m) (hsr : s ≤ r) (hV : 0 < G.vertices) (hE : G.edges ≠ [])
    {D' : ℕ} (hreg : ∀ v < G.vertices, (incEdges G v).length = D') (hmD : m ≤ D' ^ s) :
    smoothToOneInEKHS r s m G ≠ [] := by
  classical
  have hS : ∃ S : SubsetChoice r s, S ∈ allSubsetChoices r s := by
    obtain ⟨S, _, hS⟩ := Finset.exists_subset_card_eq
      (by simpa using hsr : s ≤ (Finset.univ : Finset (Fin r)).card)
    exact ⟨⟨S, hS⟩, mem_allSubsetChoices _⟩
  obtain ⟨S, hSmem⟩ := hS
  have hv_S : List.replicate s 0 ∈ listPow s (List.range G.vertices) :=
    mem_listPow_iff.2 ⟨by simp, fun y hy => by
      rw [(List.mem_replicate.1 hy).2]; exact List.mem_range.2 hV⟩
  have hEpos : 0 < G.edges.length := List.length_pos_of_ne_nil hE
  have hu_bar : List.replicate (r - s) 0 ∈ listPow (r - s) (List.range G.edges.length) :=
    mem_listPow_iff.2 ⟨by simp, fun y hy => by
      rw [(List.mem_replicate.1 hy).2]; exact List.mem_range.2 hEpos⟩
  have hlen_inc : (incEdgeTuplesFrom G (List.replicate s 0) 0 s).length = D' ^ s := by
    have haux : ∀ start len, start + len ≤ s →
        (incEdgeTuplesFrom G (List.replicate s 0) start len).length = D' ^ len := by
      intro start len hle
      induction len generalizing start with
      | zero => simp [incEdgeTuplesFrom]
      | succ len ih =>
        simp only [incEdgeTuplesFrom, List.length_flatMap]
        have hget : (List.replicate s 0).getD start 0 = 0 := by
          rw [list_getD_eq _ _ (by simp; omega), List.getElem_replicate]
        rw [hget]
        simp only [List.length_map, ih (start + 1) (by omega), List.map_const',
          List.sum_replicate, smul_eq_mul, hreg 0 hV, pow_succ']
    exact haux 0 s (by omega)
  have he : (incEdgeTuplesFrom G (List.replicate s 0) 0 s).take m ∈
      listDistinctPow m (incEdgeTuplesFrom G (List.replicate s 0) 0 s) := by
    rw [mem_listDistinctPow_iff]
    exact ⟨by simp [hlen_inc, hmD], (nodup_incEdgeTuplesFrom G _ 0 s).take,
      fun y hy => List.mem_of_mem_take hy⟩
  let χ₀ : SmoothGamma r s → Fin m := fun _ => ⟨0, by omega⟩
  have hχ : χ₀ ∈ allColorings r s m := mem_allColorings χ₀
  intro hemp
  have hmem : smoothClause G S (List.replicate (r - s) 0)
      ((incEdgeTuplesFrom G (List.replicate s 0) 0 s).take m) χ₀ ∈
      smoothToOneInEKHS r s m G := by
    simp only [smoothToOneInEKHS, List.mem_flatMap, List.mem_map]
    exact ⟨S, hSmem, _, hv_S, _, hu_bar, _, he, χ₀, hχ, rfl⟩
  rw [hemp] at hmem
  exact List.not_mem_nil hmem

/-- Membership characterization for `smoothToOneInEKHS`. -/
theorem mem_smoothToOneInEKHS_iff {r s m : ℕ} {G : Graph Bool} {c : List ℕ} :
    c ∈ smoothToOneInEKHS r s m G ↔
      ∃ S ∈ allSubsetChoices r s,
      ∃ v_S ∈ listPow s (List.range G.vertices),
      ∃ u_bar ∈ listPow (r - s) (List.range G.edges.length),
      ∃ e ∈ listDistinctPow m (incEdgeTuplesFrom G v_S 0 s),
      ∃ χ ∈ allColorings r s m,
        smoothClause G S u_bar e χ = c := by
  simp [smoothToOneInEKHS]

/-- Membership characterization for `smoothClause`. -/
theorem mem_smoothClause_iff (G : Graph Bool) {r s m : ℕ} (S : SubsetChoice r s)
    (u_bar : List ℕ) (e : List (List (ℕ × Bool))) (χ : SmoothGamma r s → Fin m) (x : ℕ) :
    x ∈ smoothClause G S u_bar e χ ↔
      ∃ j : Fin m, ∃ a : Fin r → Fin 6,
        χ (projOfList G S (e.getD j.val []) a) = j ∧
        varCode G.edges.length (uOfList S u_bar (e.getD j.val [])) a = x := by
  simp only [smoothClause, List.mem_flatMap, List.mem_finRange, true_and, List.mem_map,
    List.mem_filter, decide_eq_true_eq]
  exact ⟨fun ⟨j, a, ⟨_, hχ⟩, hx⟩ => ⟨j, a, hχ, hx⟩,
    fun ⟨j, a, hχ, hx⟩ => ⟨j, a, ⟨mem_allFin6Tuples a, hχ⟩, hx⟩⟩

/-- Injective `m`-tuples of right-incident edge indices `Fin s → Fin D'`. -/
abbrev InjTuple (D' s m : ℕ) := {e : Fin m → (Fin s → Fin D') // Function.Injective e}

/-- Lift `ι : Fin s → Fin D'` along `hreg` to `∀ j : Fin s, Fin (incEdges G (v.2.1 j).length)`. -/
@[expose] def liftIdx {G : Graph Bool} {D' r s : ℕ}
    (hreg : ∀ v < G.vertices, (incEdges G v).length = D')
    (v : SmoothRight G r s) (ι : Fin s → Fin D') :
    ∀ j : Fin s, Fin (incEdges G (v.2.1 j).val).length :=
  fun j => Fin.cast (hreg (v.2.1 j).val (v.2.1 j).isLt).symm (ι j)

/-- Executable half-edge list `List (ℕ × Bool)` corresponding to `(v, ι)`. -/
@[expose] def psOfIdx {G : Graph Bool} {D' r s : ℕ}
    (hreg : ∀ v < G.vertices, (incEdges G v).length = D')
    (v : SmoothRight G r s) (ι : Fin s → Fin D') : List (ℕ × Bool) :=
  List.ofFn fun j : Fin s => (incEdges G (v.2.1 j).val).get (liftIdx hreg v ι j)

theorem uOfList_psOfIdx {G : Graph Bool} {D' r s : ℕ}
    (hreg : ∀ v < G.vertices, (incEdges G v).length = D')
    (v : SmoothRight G r s) (ι : Fin s → Fin D') :
    uOfList v.1 (List.ofFn fun j => (v.2.2 j).val) (psOfIdx hreg v ι) =
      fun i => (smoothSrc G v (liftIdx hreg v ι) i).val := by
  funext i
  have hi := (splitEquiv v.1).apply_symm_apply i
  rcases h : (splitEquiv v.1).symm i with j | j
  · rw [h, splitEquiv_inl] at hi
    rw [← hi, smoothSrc_orderEmb, val_fst_incEdgeAt]
    simp only [uOfList, ← splitEquiv_inl, Equiv.symm_apply_apply]
    rw [psOfIdx, list_getD_eq _ _ (by simp), List.getElem_ofFn]
  · rw [h, splitEquiv_inr] at hi
    rw [← hi, smoothSrc_complEmb]
    simp only [uOfList, ← splitEquiv_inr, Equiv.symm_apply_apply]
    rw [list_getD_eq _ _ (by simp), List.getElem_ofFn]

theorem projOfList_psOfIdx {G : Graph Bool} {D' r s : ℕ}
    (hreg : ∀ v < G.vertices, (incEdges G v).length = D')
    (v : SmoothRight G r s) (ι : Fin s → Fin D') (a : Fin r → Fin 6) :
    projOfList G v.1 (psOfIdx hreg v ι) a = smoothProj G v (liftIdx hreg v ι) a := by
  refine Prod.ext (funext fun j => ?_) (funext fun j => ?_)
  · simp only [projOfList, fst_smoothProj, val_fst_incEdgeAt, snd_incEdgeAt, Prod.mk.eta,
      psOfIdx, List.get_eq_getElem]
    rw [list_getD_eq _ _ (by simp), List.getElem_ofFn]
  · simp only [projOfList, snd_smoothProj]

/-- Canonical clause indexed by `(v, e, χ)` for a `D'`-regular graph `G`. -/
@[expose] noncomputable def smoothClauseOf {G : Graph Bool} {D' r s m : ℕ}
    (hreg : ∀ v < G.vertices, (incEdges G v).length = D')
    (v : SmoothRight G r s) (e : InjTuple D' s m) (χ : SmoothGamma r s → Fin m) : List ℕ :=
  smoothClause G v.1 (List.ofFn fun j => (v.2.2 j).val)
    (List.ofFn fun j => psOfIdx hreg v (e.1 j)) χ

/-- Satisfied literal count of `smoothClauseOf hreg v e χ` under `α`. -/
theorem countP_smoothClauseOf {G : Graph Bool} {D' r s m : ℕ}
    (hreg : ∀ v < G.vertices, (incEdges G v).length = D')
    (v : SmoothRight G r s) (e : InjTuple D' s m) (χ : SmoothGamma r s → Fin m)
    (α : ℕ → Bool) :
    (smoothClauseOf hreg v e χ).countP α =
      ∑ j : Fin m,
        (Finset.univ.filter fun a : Fin r → Fin 6 =>
          α (varCode G.edges.length
            (fun i => (smoothSrc G v (liftIdx hreg v (e.1 j)) i).val) a) = true ∧
          χ (smoothProj G v (liftIdx hreg v (e.1 j)) a) = j).card := by
  unfold smoothClauseOf smoothClause
  rw [List.countP_flatMap, list_sum_map_finRange]
  refine Finset.sum_congr rfl fun j _ => ?_
  dsimp only [Function.comp_def]
  rw [list_getD_eq _ _ (by simp), List.getElem_ofFn, uOfList_psOfIdx,
    List.countP_map, List.countP_filter]
  have hnd := nodup_allFin6Tuples r
  rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup (hnd.filter _),
    List.toFinset_filter]
  congr 1
  ext a
  simp [mem_allFin6Tuples, projOfList_psOfIdx, Fin.eta]

theorem listPow_range_equiv (n N : ℕ) :
    ∃ φ : (Fin n → Fin N) ≃ {l : List ℕ // l ∈ listPow n (List.range N)},
      ∀ f, (φ f).1 = List.ofFn fun j => (f j).val := by
  refine ⟨⟨fun f => ⟨List.ofFn fun j => (f j).val,
      mem_listPow_iff.2 ⟨by simp, fun y hy => by
        obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hy; exact List.mem_range.2 (f j).isLt⟩⟩,
    fun l j => ⟨l.1.getD j.val 0, by
      obtain ⟨hlen, hmem⟩ := mem_listPow_iff.1 l.2
      have hj : j.val < l.1.length := by omega
      rw [list_getD_eq _ _ hj]
      exact List.mem_range.1 (hmem _ (List.getElem_mem hj))⟩,
    fun f => funext fun j => Fin.ext (by
      simp only [list_getD_eq _ _ (by simp : j.val < (List.ofFn fun k => (f k).val).length),
        List.getElem_ofFn]),
    fun l => Subtype.ext (by
      obtain ⟨hlen, _⟩ := mem_listPow_iff.1 l.2
      refine List.ext_getElem (by simp [hlen]) fun i hi1 hi2 => ?_
      simp only [List.getElem_ofFn, list_getD_eq _ _ hi2])⟩, fun _ => rfl⟩

theorem incEdgeTuplesFrom_equiv {G : Graph Bool} {D' r s : ℕ}
    (hreg : ∀ v < G.vertices, (incEdges G v).length = D') (v : SmoothRight G r s) :
    ∃ φ : (Fin s → Fin D') ≃
        {ps : List (ℕ × Bool) // ps ∈ incEdgeTuplesFrom G (List.ofFn fun j => (v.2.1 j).val) 0 s},
      ∀ ι, (φ ι).1 = psOfIdx hreg v ι := by
  let v_S := List.ofFn fun j : Fin s => (v.2.1 j).val
  have hvget : ∀ j : Fin s, v_S.getD (0 + j.val) 0 = (v.2.1 j).val := fun j => by
    simp [v_S]
  have hmem : ∀ ι, psOfIdx hreg v ι ∈ incEdgeTuplesFrom G v_S 0 s := fun ι => by
    rw [mem_incEdgeTuplesFrom_iff]
    refine ⟨by simp [psOfIdx], fun j hj => ?_⟩
    rw [hvget ⟨j, hj⟩]
    rw [show (psOfIdx hreg v ι).getD j (0, false) =
        (incEdges G (v.2.1 ⟨j, hj⟩).val).get (liftIdx hreg v ι ⟨j, hj⟩) by
      have hj' : j < (List.ofFn fun k : Fin s =>
          (incEdges G (v.2.1 k).val).get (liftIdx hreg v ι k)).length := by simp [hj]
      simp only [psOfIdx, list_getD_eq _ _ hj', List.getElem_ofFn]]
    exact List.get_mem _ _
  have hinj : Function.Injective (fun ι => (⟨psOfIdx hreg v ι, hmem ι⟩ :
      {ps // ps ∈ incEdgeTuplesFrom G v_S 0 s})) := by
    intro ι₁ ι₂ h
    have hps := congrArg Subtype.val h
    funext j
    have hget : (incEdges G (v.2.1 j).val).get (liftIdx hreg v ι₁ j) =
        (incEdges G (v.2.1 j).val).get (liftIdx hreg v ι₂ j) := by
      have := congrArg (fun l => l[j.val]?) hps
      simpa [psOfIdx] using this
    have hcast := (List.Nodup.get_inj_iff (nodup_incEdges G _)).1 hget
    exact Fin.ext (by simpa [liftIdx] using congrArg Fin.val hcast)
  have hsurj : Function.Surjective (fun ι => (⟨psOfIdx hreg v ι, hmem ι⟩ :
      {ps // ps ∈ incEdgeTuplesFrom G v_S 0 s})) := by
    rintro ⟨ps, hps⟩
    obtain ⟨hlen, hps_mem⟩ := (mem_incEdgeTuplesFrom_iff G v_S 0 s ps).1 hps
    let ι : Fin s → Fin D' := fun j =>
      let hmemj : ps.getD j.val (0, false) ∈ incEdges G (v.2.1 j).val := by
        rw [← hvget j]; exact hps_mem j.val j.isLt
      Fin.cast (hreg (v.2.1 j).val (v.2.1 j).isLt)
        ⟨(incEdges G (v.2.1 j).val).idxOf (ps.getD j.val (0, false)),
          List.idxOf_lt_length_iff.2 hmemj⟩
    refine ⟨ι, Subtype.ext ?_⟩
    refine List.ext_getElem (by simp [psOfIdx, hlen]) fun j hj1 hj2 => ?_
    have hjs : j < s := by simpa only [psOfIdx, List.length_ofFn] using hj1
    simp only [psOfIdx, List.getElem_ofFn]
    have hmemj : ps.getD j (0, false) ∈ incEdges G (v.2.1 ⟨j, hjs⟩).val := by
      rw [← hvget ⟨j, hjs⟩]; exact hps_mem j hjs
    have hlt := List.idxOf_lt_length_iff.2 hmemj
    have hidx : liftIdx hreg v ι ⟨j, hjs⟩ = ⟨(incEdges G (v.2.1 ⟨j, hjs⟩).val).idxOf
        (ps.getD j (0, false)), hlt⟩ := Fin.ext (by simp [liftIdx, ι])
    rw [hidx, List.idxOf_get, list_getD_eq _ _ hj2]
  exact ⟨Equiv.ofBijective _ ⟨hinj, hsurj⟩, fun _ => rfl⟩

private theorem sum_map_equiv {β γ : Type*} [Fintype β]
    (l : List γ) (hnd : l.Nodup) (φ : β ≃ {x // x ∈ l}) (f : γ → ℕ) :
    (l.map f).sum = ∑ b : β, f (φ b).1 := by
  classical
  rw [← List.sum_toFinset f hnd]
  refine Finset.sum_bij (fun x hx => φ.symm ⟨x, List.mem_toFinset.1 hx⟩)
    (fun _ _ => Finset.mem_univ _)
    (fun _ _ _ _ h => congrArg Subtype.val (φ.symm.injective h))
    (fun b _ => ⟨(φ b).1, List.mem_toFinset.2 (φ b).2, by simp⟩)
    (fun _ _ => by simp)

private theorem countP_eq_card_filter {β : Type*} [Fintype β]
    (l : List β) (hnd : l.Nodup) (hall : ∀ b, b ∈ l) (p : β → Bool) :
    l.countP p = (Finset.univ.filter fun b : β => p b = true).card := by
  classical
  rw [List.countP_eq_length_filter,
    ← List.toFinset_card_of_nodup (hnd.filter _), List.toFinset_filter]
  congr 1; ext b; simp [hall]

/-- Exact clause-counting identity for `smoothToOneInEKHS` on a `D'`-regular graph. -/
theorem countSatOneIn_and_length_smoothToOneInEKHS {G : Graph Bool} {D' r s m : ℕ}
    (hreg : ∀ v < G.vertices, (incEdges G v).length = D') (α : ℕ → Bool) :
    countSatOneIn (smoothToOneInEKHS r s m G) α =
      ∑ v : SmoothRight G r s, ∑ e : InjTuple D' s m,
        (Finset.univ.filter fun χ : SmoothGamma r s → Fin m =>
          evalOneInClause α (smoothClauseOf hreg v e χ) = true).card ∧
    (smoothToOneInEKHS r s m G).length =
      Fintype.card (SmoothRight G r s) * Fintype.card (InjTuple D' s m) *
        m ^ Fintype.card (SmoothGamma r s) := by
  classical
  let hS_eqv : SubsetChoice r s ≃ {S // S ∈ allSubsetChoices r s} :=
    ⟨fun S => ⟨S, mem_allSubsetChoices S⟩, Subtype.val, fun _ => rfl, fun _ => rfl⟩
  obtain ⟨φV, hφV⟩ := listPow_range_equiv s G.vertices
  obtain ⟨φU, hφU⟩ := listPow_range_equiv (r - s) G.edges.length
  have hE_eqv : ∀ v : SmoothRight G r s,
      ∃ φE : InjTuple D' s m ≃
          {e // e ∈ listDistinctPow m (incEdgeTuplesFrom G (φV v.2.1).1 0 s)},
        ∀ e, (φE e).1 = List.ofFn fun j => psOfIdx hreg v (e.1 j) := by
    intro v
    obtain ⟨φP, hφP⟩ := incEdgeTuplesFrom_equiv hreg v
    have hVeq : (φV v.2.1).1 = List.ofFn fun j => (v.2.1 j).val := hφV v.2.1
    refine ⟨Equiv.ofBijective (fun e => ⟨List.ofFn fun j => psOfIdx hreg v (e.1 j),
      mem_listDistinctPow_iff.2 ⟨by simp,
        List.nodup_ofFn.2 fun j₁ j₂ h =>
          e.2 (φP.injective (Subtype.ext (by rw [hφP, hφP]; exact h))),
        fun y hy => by
          obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hy
          rw [hVeq, ← hφP]; exact (φP (e.1 j)).2⟩⟩) ⟨?_, ?_⟩, fun _ => rfl⟩
    · intro e₁ e₂ h
      apply Subtype.ext; funext j
      have h1 := congrArg (fun l => l.1[j.val]?) h
      simp only [List.getElem?_ofFn, j.isLt, ↓reduceDIte, Option.some.injEq] at h1
      exact φP.injective (Subtype.ext (by rw [hφP, hφP]; exact h1))
    · rintro ⟨e, he⟩
      obtain ⟨hlen, hnd, hmem⟩ := mem_listDistinctPow_iff.1 he
      let f : Fin m → (Fin s → Fin D') := fun j =>
        φP.symm ⟨e.getD j.val [], by
          have hj : j.val < e.length := by omega
          rw [list_getD_eq _ _ hj, ← hVeq]
          exact hmem _ (List.getElem_mem hj)⟩
      have hfinj : Function.Injective f := by
        intro j₁ j₂ h
        have h1 := congrArg (fun x => (φP x).1) h
        simp only [f, Equiv.apply_symm_apply] at h1
        have hj1 : j₁.val < e.length := by omega
        have hj2 : j₂.val < e.length := by omega
        rw [list_getD_eq _ _ hj1, list_getD_eq _ _ hj2] at h1
        exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).1 h1)
      refine ⟨⟨f, hfinj⟩, Subtype.ext ?_⟩
      refine List.ext_getElem (by simp [hlen]) fun j hj1 hj2 => ?_
      simp only [List.getElem_ofFn, ← hφP, f, Equiv.apply_symm_apply, list_getD_eq _ _ hj2]
  constructor
  · unfold smoothToOneInEKHS
    rw [countSatOneIn_flatMap, sum_map_equiv _ (nodup_allSubsetChoices r s) hS_eqv]
    have hstep1 : ∀ S : SubsetChoice r s,
        countSatOneIn
          ((listPow s (List.range G.vertices)).flatMap fun v_S =>
            (listPow (r - s) (List.range G.edges.length)).flatMap fun u_bar =>
              (listDistinctPow m (incEdgeTuplesFrom G v_S 0 s)).flatMap fun e =>
                (allColorings r s m).map fun χ => smoothClause G S u_bar e χ) α =
        ∑ v_S : Fin s → Fin G.vertices, ∑ u_bar : Fin (r - s) → Fin G.edges.length,
          ∑ e : InjTuple D' s m,
            (Finset.univ.filter fun χ : SmoothGamma r s → Fin m =>
              evalOneInClause α (smoothClauseOf hreg (S, v_S, u_bar) e χ) = true).card := by
      intro S
      rw [countSatOneIn_flatMap, sum_map_equiv _ (nodup_listPow List.nodup_range) φV]
      refine Finset.sum_congr rfl fun v_S _ => ?_
      rw [countSatOneIn_flatMap, sum_map_equiv _ (nodup_listPow List.nodup_range) φU]
      refine Finset.sum_congr rfl fun u_bar _ => ?_
      obtain ⟨φE, hφE⟩ := hE_eqv (S, v_S, u_bar)
      rw [countSatOneIn_flatMap,
        sum_map_equiv _ (nodup_listDistinctPow (nodup_incEdgeTuplesFrom G _ 0 s)) φE]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [countSatOneIn_map,
        countP_eq_card_filter (allColorings r s m) (nodup_allColorings r s m)
          (fun χ => mem_allColorings χ)]
      refine congrArg Finset.card (Finset.filter_congr fun χ _ => ?_)
      simp only [smoothClauseOf, hφU u_bar, hφE e]
    simp_rw [hstep1]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [Fintype.sum_prod_type]
    simp only [hS_eqv, Equiv.coe_fn_mk]
  · unfold smoothToOneInEKHS
    simp only [List.length_flatMap, List.length_map]
    rw [sum_map_equiv _ (nodup_allSubsetChoices r s) hS_eqv]
    simp_rw [sum_map_equiv _ (nodup_listPow List.nodup_range) φV,
      sum_map_equiv _ (nodup_listPow List.nodup_range) φU]
    have hreidx : ∀ F : SubsetChoice r s → (Fin s → Fin G.vertices) →
        (Fin (r - s) → Fin G.edges.length) → ℕ,
        (∑ S : SubsetChoice r s, ∑ v_S : Fin s → Fin G.vertices,
          ∑ u_bar : Fin (r - s) → Fin G.edges.length, F S v_S u_bar) =
        ∑ v : SmoothRight G r s, F v.1 v.2.1 v.2.2 := fun F => by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun S _ => ?_
      rw [Fintype.sum_prod_type]
    rw [hreidx]
    have hlen_col : (allColorings r s m).length = m ^ Fintype.card (SmoothGamma r s) := by
      have h : (allColorings r s m).toFinset = Finset.univ := by
        ext χ; simp [mem_allColorings]
      rw [← List.toFinset_card_of_nodup (nodup_allColorings r s m), h, Finset.card_univ,
        Fintype.card_fun, Fintype.card_fin]
    have hinner : ∀ v : SmoothRight G r s,
        (((listDistinctPow m (incEdgeTuplesFrom G (φV v.2.1).1 0 s)).map fun _ =>
          (allColorings r s m).length).sum) =
        Fintype.card (InjTuple D' s m) * m ^ Fintype.card (SmoothGamma r s) := fun v => by
      obtain ⟨φE, _⟩ := hE_eqv v
      rw [sum_map_equiv _ (nodup_listDistinctPow (nodup_incEdgeTuplesFrom G _ 0 s)) φE]
      simp [hlen_col]
    simp_rw [hinner, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_assoc]

/-- `listPow n` is polynomial-time computable for every fixed constant `n : ℕ`. -/
theorem isPolyTime_listPow {α : Type} {encA : α ↪ List Bool} (n : ℕ) :
    ComputableInPolyTime (listPow n) (encList encA) (encList (encList encA)) := by
  induction n with
  | zero => exact ComputableInPolyTime.const [[]]
  | succ n ih =>
    have hmap : ComputableInPolyTime
        (fun p : List α × α => (listPow n p.1).map fun ys => p.2 :: ys)
        (encPair (encList encA) encA) (encList (encList encA)) := by
      have hstep : ComputableInPolyTime (fun q : (List α × α) × List α => q.1.2 :: q.2)
          (encPair (encPair (encList encA) encA) (encList encA)) (encList encA) :=
        ((ComputableInPolyTime.fst _ _).snd').cons' (ComputableInPolyTime.snd _ _)
      have hlist : ComputableInPolyTime (fun p : List α × α => listPow n p.1)
          (encPair (encList encA) encA) (encList (encList encA)) := by
        simpa only [Function.comp_def] using ih.comp (ComputableInPolyTime.fst _ _)
      exact ComputableInPolyTime.mapWith
        (encIn := encPair (encList encA) encA) (encP := encPair (encList encA) encA)
        (encA := encList encA) (encB := encList encA) hstep .id' hlist
    exact ComputableInPolyTime.flatMapWith
      (encIn := encList encA) (encP := encList encA) (encA := encA) (encB := encList encA)
      hmap .id' .id'

/-- `listDistinctPow k` is polynomial-time computable for every fixed constant `k : ℕ`. -/
theorem isPolyTime_listDistinctPow {α : Type} [DecidableEq α] {encA : α ↪ List Bool} (k : ℕ) :
    ComputableInPolyTime (listDistinctPow k) (encList encA) (encList (encList encA)) := by
  induction k with
  | zero => exact ComputableInPolyTime.const [[]]
  | succ k ih =>
    have hnotmem : ComputableInPolyTime
        (fun q : (List α × α) × List α => decide (q.1.2 ∉ q.2))
        (encPair (encPair (encList encA) encA) (encList encA)) encBool := by
      have heqTest : ComputableInPolyTime
          (fun t : ((List α × α) × List α) × α => decide (t.2 = t.1.1.2))
          (encPair (encPair (encPair (encList encA) encA) (encList encA)) encA) encBool :=
        (ComputableInPolyTime.snd _ _).decide_eq'
          (((ComputableInPolyTime.fst _ _).fst').snd')
      have hany : ComputableInPolyTime
          (fun q : (List α × α) × List α => q.2.any fun y => decide (y = q.1.2))
          (encPair (encPair (encList encA) encA) (encList encA)) encBool :=
        ComputableInPolyTime.anyWith
          (encIn := encPair (encPair (encList encA) encA) (encList encA))
          (encP := encPair (encPair (encList encA) encA) (encList encA))
          (encA := encA) heqTest .id' (ComputableInPolyTime.snd _ _)
      have hnot := ComputableInPolyTime.bool_not.comp hany
      convert hnot using 1
      funext q
      by_cases hm : q.1.2 ∈ q.2
      · have : (q.2.any fun y => decide (y = q.1.2)) = true :=
          List.any_eq_true.2 ⟨q.1.2, hm, decide_eq_true rfl⟩
        simp [hm, this]
      · have : (q.2.any fun y => decide (y = q.1.2)) = false := by
          rw [Bool.eq_false_iff]; intro h
          obtain ⟨y, hy, heq⟩ := List.any_eq_true.1 h
          exact hm ((of_decide_eq_true heq) ▸ hy)
        simp [hm, this]
    have hfilt : ComputableInPolyTime
        (fun p : List α × α => (listDistinctPow k p.1).filter fun ys => decide (p.2 ∉ ys))
        (encPair (encList encA) encA) (encList (encList encA)) := by
      have hlist : ComputableInPolyTime (fun p : List α × α => listDistinctPow k p.1)
          (encPair (encList encA) encA) (encList (encList encA)) := by
        simpa only [Function.comp_def] using ih.comp (ComputableInPolyTime.fst _ _)
      exact ComputableInPolyTime.filterWith
        (encIn := encPair (encList encA) encA) (encP := encPair (encList encA) encA)
        (encA := encList encA) hnotmem .id' hlist
    have hmap : ComputableInPolyTime
        (fun p : List α × α =>
          ((listDistinctPow k p.1).filter fun ys => decide (p.2 ∉ ys)).map fun ys => p.2 :: ys)
        (encPair (encList encA) encA) (encList (encList encA)) := by
      have hstep : ComputableInPolyTime (fun q : (List α × α) × List α => q.1.2 :: q.2)
          (encPair (encPair (encList encA) encA) (encList encA)) (encList encA) :=
        ((ComputableInPolyTime.fst _ _).snd').cons' (ComputableInPolyTime.snd _ _)
      exact ComputableInPolyTime.mapWith
        (encIn := encPair (encList encA) encA) (encP := encPair (encList encA) encA)
        (encA := encList encA) (encB := encList encA) hstep .id' hfilt
    exact ComputableInPolyTime.flatMapWith
      (encIn := encList encA) (encP := encList encA) (encA := encA) (encB := encList encA)
      hmap .id' .id'

/-- `incEdgeTuplesFrom` is polynomial-time computable for fixed constants `start` and `len`. -/
theorem isPolyTime_incEdgeTuplesFrom (start len : ℕ) :
    ComputableInPolyTime (fun p : Graph Bool × List ℕ => incEdgeTuplesFrom p.1 p.2 start len)
      (encPair (Graph.encoding encBool) (encList encUnary))
      (encList (encList (encPair encUnary encBool))) := by
  let encP := encPair (Graph.encoding encBool) (encList encUnary)
  let encH := encPair encUnary encBool
  induction len generalizing start with
  | zero => exact ComputableInPolyTime.const [[]]
  | succ len ih =>
    have hget : ComputableInPolyTime (fun p : Graph Bool × List ℕ => p.2.getD start 0)
        encP encUnary :=
      ComputableInPolyTime.listGetDWithInput (ComputableInPolyTime.snd _ _) (.const start) 0
    have hinc : ComputableInPolyTime
        (fun p : Graph Bool × List ℕ => incEdges p.1 (p.2.getD start 0))
        encP (encList encH) := by
      simpa only [Function.comp_def] using
        isPolyTime_incEdges.comp ((ComputableInPolyTime.fst _ _).prod hget)
    have hmap : ComputableInPolyTime
        (fun q : (Graph Bool × List ℕ) × (ℕ × Bool) =>
          (incEdgeTuplesFrom q.1.1 q.1.2 (start + 1) len).map fun ps => q.2 :: ps)
        (encPair encP encH) (encList (encList encH)) := by
      have hstep : ComputableInPolyTime
          (fun t : ((Graph Bool × List ℕ) × (ℕ × Bool)) × List (ℕ × Bool) => t.1.2 :: t.2)
          (encPair (encPair encP encH) (encList encH)) (encList encH) :=
        ((ComputableInPolyTime.fst _ _).snd').cons' (ComputableInPolyTime.snd _ _)
      have hlist : ComputableInPolyTime
          (fun q : (Graph Bool × List ℕ) × (ℕ × Bool) =>
            incEdgeTuplesFrom q.1.1 q.1.2 (start + 1) len)
          (encPair encP encH) (encList (encList encH)) := by
        simpa only [Function.comp_def] using (ih (start + 1)).comp (ComputableInPolyTime.fst _ _)
      exact ComputableInPolyTime.mapWith
        (encIn := encPair encP encH) (encP := encPair encP encH)
        (encA := encList encH) (encB := encList encH) hstep .id' hlist
    exact ComputableInPolyTime.flatMapWith
      (encIn := encP) (encP := encP) (encA := encH) (encB := encList encH)
      hmap .id' hinc

/-- Base-4 unary encoding of `Fin s → Bool × Bool` into `[0, 4 ^ s)`. -/
private def bitsCode : ∀ {s : ℕ}, (Fin s → Bool × Bool) → ℕ
  | 0, _ => 0
  | _ + 1, v => (if (v 0).1 then 2 else 0) + (if (v 0).2 then 1 else 0) +
      4 * bitsCode (fun t => v t.succ)

private theorem bitsCode_lt : ∀ {s : ℕ} (v : Fin s → Bool × Bool), bitsCode v < 4 ^ s
  | 0, _ => by simp [bitsCode]
  | s + 1, v => by
    have hrest := bitsCode_lt (fun t => v t.succ)
    simp only [bitsCode, pow_succ']
    cases (v 0).1 <;> cases (v 0).2 <;> simp <;> omega

private def bitsDecode : ∀ {s : ℕ}, ℕ → Fin s → Bool × Bool
  | 0, _, t => Fin.elim0 t
  | _ + 1, n, t =>
    Fin.cases (decide ((n % 4) / 2 = 1), decide (n % 2 = 1)) (bitsDecode (n / 4)) t

private theorem bitsDecode_bitsCode : ∀ {s : ℕ} (v : Fin s → Bool × Bool),
    bitsDecode (bitsCode v) = v
  | 0, _ => funext fun t => Fin.elim0 t
  | s + 1, v => by
    funext t
    refine Fin.cases ?_ (fun j => ?_) t
    · simp only [bitsDecode, bitsCode, Fin.cases_zero]
      have haux : ∀ (b1 b2 : Bool) (k : ℕ),
          (decide (((if b1 then 2 else 0) + (if b2 then 1 else 0) + 4 * k) % 4 / 2 = 1),
           decide (((if b1 then 2 else 0) + (if b2 then 1 else 0) + 4 * k) % 2 = 1)) = (b1, b2) :=
        fun b1 b2 k => by
          cases b1 <;> cases b2 <;> exact Prod.ext (by simp) (by simp; omega)
      exact haux (v 0).1 (v 0).2 _
    · simp only [bitsDecode, bitsCode, Fin.cases_succ]
      have hdiv : ((if (v 0).1 then 2 else 0) + (if (v 0).2 then 1 else 0) +
          4 * bitsCode (fun t => v t.succ)) / 4 = bitsCode (fun t => v t.succ) := by
        cases (v 0).1 <;> cases (v 0).2 <;> simp <;> omega
      rw [hdiv]
      exact congrFun (bitsDecode_bitsCode (fun t => v t.succ)) j

/-- `smoothToOneInEKHS r s m` is polynomial-time computable for fixed constants `r, s, m`. -/
@[fun_prop]
theorem isPolyTime_smoothToOneInEKHS (r s m : ℕ) :
    ComputableInPolyTime (smoothToOneInEKHS r s m)
      (Graph.encoding encBool) encOneInEKHS := by
  let encG := Graph.encoding encBool
  let encH := encPair encUnary encBool
  let encE := encList (encList encH)
  let encSt := encPair encG (encPair (encList encUnary) encE)
  have htupleCode : ∀ {d : ℕ} {Input : Type} {encIn : Input ↪ List Bool}
      (B : Input → ℕ) (f : Input → Fin d → ℕ),
      ComputableInPolyTime B encIn encUnary →
      (∀ i : Fin d, ComputableInPolyTime (fun x => f x i) encIn encUnary) →
      ComputableInPolyTime (fun x => tupleCodeOf (B x) (f x)) encIn encUnary := by
    intro d
    induction d with
    | zero => intro _ _ _ _ _ _; exact ComputableInPolyTime.const 0
    | succ d ih =>
      intro Input encIn B f hB hf
      have hrest := ih B (fun x i => f x i.succ) hB (fun i => hf i.succ)
      exact ComputableInPolyTime.unary_add' (hf 0) (ComputableInPolyTime.unary_mul' hB hrest)
  have hfinNat : ∀ (N : ℕ) (f : ℕ → Bool),
      ComputableInPolyTime (fun n => if n < N then f n else false) encUnary encBool := by
    intro N
    induction N with
    | zero =>
      intro f
      convert ComputableInPolyTime.const (encIn := encUnary) (encOut := encBool) false using 1
      funext n; simp
    | succ N ih =>
      intro f
      have h1 := ih f
      have heq : ComputableInPolyTime (fun n : ℕ => decide (n = N)) encUnary encBool :=
        ComputableInPolyTime.unary_beq .id' (.const N)
      have hite := heq.ite (.const (f N)) h1
      convert hite using 1
      funext n
      by_cases hn : n = N
      · subst hn; simp
      · have hlt : (n < N + 1) ↔ (n < N) := by omega
        simp [hn, hlt]
  have hbitsCode : ∀ {d : ℕ} (f : (Graph Bool × List ℕ × List (List (ℕ × Bool))) → Fin d →
      Bool × Bool),
      (∀ t : Fin d, ComputableInPolyTime (fun st => f st t) encSt (encPair encBool encBool)) →
      ComputableInPolyTime (fun st => bitsCode (f st)) encSt encUnary := by
    intro d
    induction d with
    | zero => intro _ _; exact ComputableInPolyTime.const 0
    | succ d ih =>
      intro f hf
      have hrest := ih (fun st t => f st t.succ) (fun t => hf t.succ)
      have h1 : ComputableInPolyTime (fun st => if (f st 0).1 then 2 else 0) encSt encUnary :=
        ((hf 0).fst').ite (.const 2) (.const 0)
      have h2 : ComputableInPolyTime (fun st => if (f st 0).2 then 1 else 0) encSt encUnary :=
        ((hf 0).snd').ite (.const 1) (.const 0)
      exact ComputableInPolyTime.unary_add' (ComputableInPolyTime.unary_add' h1 h2)
        (ComputableInPolyTime.unary_mul' (.const 4) hrest)
  have hguard : ∀ (S : SubsetChoice r s) (j : Fin m) (a : Fin r → Fin 6)
      (χ : SmoothGamma r s → Fin m),
      ComputableInPolyTime
        (fun st : Graph Bool × List ℕ × List (List (ℕ × Bool)) =>
          decide (χ (projOfList st.1 S (st.2.2.getD j.val []) a) = j))
        encSt encBool := by
    intro S j a χ
    have hps : ComputableInPolyTime
        (fun st : Graph Bool × List ℕ × List (List (ℕ × Bool)) => st.2.2.getD j.val [])
        encSt (encList encH) :=
      ComputableInPolyTime.listGetDWithInput ((ComputableInPolyTime.snd _ _).snd') (.const j.val) []
    have hcoord : ∀ t : Fin s, ComputableInPolyTime
        (fun st : Graph Bool × List ℕ × List (List (ℕ × Bool)) =>
          let p := (st.2.2.getD j.val []).getD t.val (0, false)
          ((st.1.edgeAt false p.1).constraint, p.2))
        encSt (encPair encBool encBool) := by
      intro t
      have hp : ComputableInPolyTime
          (fun st : Graph Bool × List ℕ × List (List (ℕ × Bool)) =>
            (st.2.2.getD j.val []).getD t.val (0, false))
          encSt encH :=
        ComputableInPolyTime.listGetDWithInput hps (.const t.val) (0, false)
      have hc : ComputableInPolyTime
          (fun st : Graph Bool × List ℕ × List (List (ℕ × Bool)) =>
            (st.1.edgeAt false ((st.2.2.getD j.val []).getD t.val (0, false)).1).constraint)
          encSt encBool :=
        Edge.isPolyTime_constraint
          (Graph.isPolyTime_edgeAt (ComputableInPolyTime.fst _ _) (hp.fst') false)
      exact hc.prod (hp.snd')
    have hcode := hbitsCode _ hcoord
    let evalCode : ℕ → Bool := fun n =>
      let v := bitsDecode (s := s) n
      decide (χ (fun t => (if (v t).2 then projDst (v t).1 else projSrc (v t).1)
        (a (orderEmb S t)), fun t => a (complEmb S t)) = j)
    have hcomp := (hfinNat (4 ^ s) evalCode).comp hcode
    convert hcomp using 1
    funext st
    simp only [Function.comp_def, bitsCode_lt, ↓reduceIte, evalCode, bitsDecode_bitsCode]
    refine congrArg (fun x => decide (χ x = j)) (Prod.ext (funext fun t => ?_) rfl)
    dsimp only [projOfList]
    rcases (st.2.2.getD j.val []).getD t.val (0, false) with ⟨pi, pb⟩
    cases pb
    · simp [projAt_mk_false]
    · simp [projAt_mk_true]
  have hvar : ∀ (S : SubsetChoice r s) (j : Fin m) (a : Fin r → Fin 6),
      ComputableInPolyTime
        (fun st : Graph Bool × List ℕ × List (List (ℕ × Bool)) =>
          varCode st.1.edges.length (uOfList S st.2.1 (st.2.2.getD j.val [])) a)
        encSt encNat := by
    intro S j a
    have hps : ComputableInPolyTime
        (fun st : Graph Bool × List ℕ × List (List (ℕ × Bool)) => st.2.2.getD j.val [])
        encSt (encList encH) :=
      ComputableInPolyTime.listGetDWithInput ((ComputableInPolyTime.snd _ _).snd') (.const j.val) []
    have hM : ComputableInPolyTime
        (fun st : Graph Bool × List ℕ × List (List (ℕ × Bool)) => st.1.edges.length + 1)
        encSt encUnary := by
      have hlen : ComputableInPolyTime
          (fun st : Graph Bool × List ℕ × List (List (ℕ × Bool)) => st.1.edges.length)
          encSt encUnary := by
        simpa only [Function.comp_def] using
          (ComputableInPolyTime.length_list (Edge.encoding encBool)).comp
            ((Graph.isPolyTime_edges .id').comp (ComputableInPolyTime.fst _ _))
      exact ComputableInPolyTime.unary_add' hlen (.const 1)
    have hu : ∀ i : Fin r, ComputableInPolyTime
        (fun st : Graph Bool × List ℕ × List (List (ℕ × Bool)) =>
          uOfList S st.2.1 (st.2.2.getD j.val []) i) encSt encUnary := by
      intro i
      unfold uOfList
      cases (splitEquiv S).symm i with
      | inl t =>
        exact (ComputableInPolyTime.listGetDWithInput hps (.const t.val) (0, false)).fst'
      | inr t =>
        exact ComputableInPolyTime.listGetDWithInput
          ((ComputableInPolyTime.snd _ _).fst') (.const t.val) 0
    have htc := htupleCode _ _ hM hu
    have hunary : ComputableInPolyTime
        (fun st : Graph Bool × List ℕ × List (List (ℕ × Bool)) =>
          varCode st.1.edges.length (uOfList S st.2.1 (st.2.2.getD j.val [])) a)
        encSt encUnary :=
      ComputableInPolyTime.unary_add'
        (ComputableInPolyTime.unary_mul' htc (.const (6 ^ r))) (.const (fin6Code a))
    simpa only [Function.comp_def] using ComputableInPolyTime.unary_to_binary.comp hunary
  have hclause : ∀ (S : SubsetChoice r s) (χ : SmoothGamma r s → Fin m),
      ComputableInPolyTime
        (fun st : Graph Bool × List ℕ × List (List (ℕ × Bool)) =>
          smoothClause st.1 S st.2.1 st.2.2 χ)
        encSt (encList encNat) := by
    intro S χ
    have hblock : ∀ j ∈ List.finRange m, ComputableInPolyTime
        (fun st : Graph Bool × List ℕ × List (List (ℕ × Bool)) =>
          ((allFin6Tuples r).filter fun a =>
            decide (χ (projOfList st.1 S (st.2.2.getD j.val []) a) = j)).map
            fun a => varCode st.1.edges.length (uOfList S st.2.1 (st.2.2.getD j.val [])) a)
        encSt (encList encNat) := fun j _ =>
      ComputableInPolyTime.mapFilterConst (allFin6Tuples r)
        (fun a _ => hguard S j a χ) (fun a _ => hvar S j a)
    exact ComputableInPolyTime.flatMapConst (List.finRange m) hblock
  have hS_loop : ∀ S ∈ allSubsetChoices r s,
      ComputableInPolyTime
        (fun G : Graph Bool =>
          (listPow s (List.range G.vertices)).flatMap fun v_S =>
            (listPow (r - s) (List.range G.edges.length)).flatMap fun u_bar =>
              (listDistinctPow m (incEdgeTuplesFrom G v_S 0 s)).flatMap fun e =>
                (allColorings r s m).map fun χ => smoothClause G S u_bar e χ)
        encG encOneInEKHS := by
    intro S _
    have hχ_loop : ComputableInPolyTime
        (fun st : Graph Bool × List ℕ × List (List (ℕ × Bool)) =>
          (allColorings r s m).map fun χ => smoothClause st.1 S st.2.1 st.2.2 χ)
        encSt encOneInEKHS := by
      have hsing : ∀ χ ∈ allColorings r s m, ComputableInPolyTime
          (fun st : Graph Bool × List ℕ × List (List (ℕ × Bool)) =>
            ([smoothClause st.1 S st.2.1 st.2.2 χ] : List (List ℕ)))
          encSt encOneInEKHS := fun χ _ => (hclause S χ).cons' (.const [])
      have hfm := ComputableInPolyTime.flatMapConst (allColorings r s m) hsing
      change ComputableInPolyTime _ encSt (encList (encList encNat))
      convert hfm using 1
      funext st
      induction allColorings r s m with
      | nil => rfl
      | cons c cs ih => simp [ih]
    let encGv := encPair encG (encList encUnary)
    let encGvu := encPair encGv (encList encUnary)
    have he_loop : ComputableInPolyTime
        (fun q : (Graph Bool × List ℕ) × List ℕ =>
          (listDistinctPow m (incEdgeTuplesFrom q.1.1 q.1.2 0 s)).flatMap fun e =>
            (allColorings r s m).map fun χ => smoothClause q.1.1 S q.2 e χ)
        encGvu encOneInEKHS := by
      have hstep : ComputableInPolyTime
          (fun t : ((Graph Bool × List ℕ) × List ℕ) × List (List (ℕ × Bool)) =>
            (allColorings r s m).map fun χ => smoothClause t.1.1.1 S t.1.2 t.2 χ)
          (encPair encGvu encE) encOneInEKHS := by
        have hproj : ComputableInPolyTime
            (fun t : ((Graph Bool × List ℕ) × List ℕ) × List (List (ℕ × Bool)) =>
              (t.1.1.1, (t.1.2, t.2)))
            (encPair encGvu encE) encSt :=
          (((ComputableInPolyTime.fst _ _).fst').fst').prod
            ((((ComputableInPolyTime.fst _ _).snd').prod (ComputableInPolyTime.snd _ _)))
        simpa only [Function.comp_def] using hχ_loop.comp hproj
      have hel : ComputableInPolyTime
          (fun q : (Graph Bool × List ℕ) × List ℕ =>
            listDistinctPow m (incEdgeTuplesFrom q.1.1 q.1.2 0 s))
          encGvu (encList encE) := by
        simpa only [Function.comp_def] using
          (isPolyTime_listDistinctPow (encA := encList encH) m).comp
            ((isPolyTime_incEdgeTuplesFrom 0 s).comp (ComputableInPolyTime.fst _ _))
      exact ComputableInPolyTime.flatMapWith
        (encIn := encGvu) (encP := encGvu) (encA := encE) (encB := encList encNat)
        hstep .id' hel
    have hub_loop : ComputableInPolyTime
        (fun p : Graph Bool × List ℕ =>
          (listPow (r - s) (List.range p.1.edges.length)).flatMap fun u_bar =>
            (listDistinctPow m (incEdgeTuplesFrom p.1 p.2 0 s)).flatMap fun e =>
              (allColorings r s m).map fun χ => smoothClause p.1 S u_bar e χ)
        encGv encOneInEKHS := by
      have hlen : ComputableInPolyTime (fun p : Graph Bool × List ℕ => p.1.edges.length)
          encGv encUnary := by
        simpa only [Function.comp_def] using
          (ComputableInPolyTime.length_list (Edge.encoding encBool)).comp
            ((Graph.isPolyTime_edges .id').comp (ComputableInPolyTime.fst _ _))
      have hul : ComputableInPolyTime
          (fun p : Graph Bool × List ℕ => listPow (r - s) (List.range p.1.edges.length))
          encGv (encList (encList encUnary)) := by
        simpa only [Function.comp_def] using
          (isPolyTime_listPow (encA := encUnary) (r - s)).comp
            (ComputableInPolyTime.range.comp hlen)
      exact ComputableInPolyTime.flatMapWith
        (encIn := encGv) (encP := encGv) (encA := encList encUnary) (encB := encList encNat)
        he_loop .id' hul
    have hv_list : ComputableInPolyTime
        (fun G : Graph Bool => listPow s (List.range G.vertices))
        encG (encList (encList encUnary)) := by
      simpa only [Function.comp_def] using
        (isPolyTime_listPow (encA := encUnary) s).comp
          (ComputableInPolyTime.range.comp (Graph.isPolyTime_vertices .id'))
    exact ComputableInPolyTime.flatMapWith
      (encIn := encG) (encP := encG) (encA := encList encUnary) (encB := encList encNat)
      hub_loop .id' hv_list
  unfold smoothToOneInEKHS
  exact ComputableInPolyTime.flatMapConst (allSubsetChoices r s) hS_loop

end Papers.arxiv_2304_02781
