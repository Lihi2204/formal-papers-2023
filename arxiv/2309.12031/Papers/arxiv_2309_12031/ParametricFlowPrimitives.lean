module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sven Jäger, Philipp Warode, "Simple
   Approximation Algorithms for Minimizing the Total Weighted Completion Time of
   Precedence-Constrained Jobs", arXiv:2309.12031, https://arxiv.org/abs/2309.12031. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Algorithms.Lean.TimeM
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Algebra.Order.Group.Unbundled.Abs
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.Rat.Defs
public import Mathlib.Data.Rat.Lemmas
import CslibFrontier.Algorithms.Lean.MaxFlow.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Skew-Symmetric Rational Preflow Primitives and Potentials

Foundational definitions and invariants supporting the parametric Relabel-to-Front
push–relabel algorithm over `ℚ` on `Fin N`:

* `RatDvdBound`: common-denominator and magnitude bound for rational values (`Lemma A.1`).
* `QBefore`: list precedence relation for Relabel-to-Front topological ordering.
* `qNonTermList`, `qResCap`, `qExcess`, `qPushFlow`: skew-symmetric rational preflow primitives.
* `exists_res_path_to_source`, `height_le_of_excess_pos`, `not_res_reachable_of_valid`:
  distance-labeling soundness and `2 * N - 1` height bound.
* `qSatPot`, `qSatPot_le`, `qSatPot_relabel_mono`, `qSatPot_push_mono`: memoryless potential
  bounding saturating pushes across all parametric phases combined.
* `qReachableCut`, `qReachableCut_time`, `mem_qReachableCut_iff`: `O(N²)` queue-based BFS
  minimum-cut extraction.
-/

public section

namespace Papers.arxiv_2309_12031

open Finset Cslib.Algorithms.Lean Cslib.Algorithms.Lean.MaxFlow

section QPRPrimitives

/-! ### Common-denominator and magnitude predicate for rational values -/

/-- A rational number `q` is an integer multiple of `1 / D` with `|q| ≤ B`. -/
@[expose] def RatDvdBound (D : ℕ) (B : ℚ) (q : ℚ) : Prop :=
  (∃ z : ℤ, (D : ℚ) * q = z) ∧ |q| ≤ B

theorem ratDvdBound_zero (D : ℕ) {B : ℚ} (hB : 0 ≤ B) : RatDvdBound D B 0 :=
  ⟨⟨0, by simp⟩, by simpa using hB⟩

theorem ratDvdBound_neg {D : ℕ} {B q : ℚ} (hq : RatDvdBound D B q) :
    RatDvdBound D B (-q) := by
  rcases hq with ⟨⟨z, hz⟩, hle⟩
  refine ⟨⟨-z, ?_⟩, by simpa using hle⟩
  push_cast
  linarith

theorem ratDvdBound_mono {D D' : ℕ} {B B' q : ℚ} (hD : D ∣ D') (hB : B ≤ B')
    (hq : RatDvdBound D B q) : RatDvdBound D' B' q := by
  rcases hD with ⟨k, rfl⟩
  rcases hq with ⟨⟨z, hz⟩, hle⟩
  refine ⟨⟨z * k, ?_⟩, hle.trans hB⟩
  push_cast
  calc ((D : ℚ) * (k : ℚ)) * q = (k : ℚ) * ((D : ℚ) * q) := by ring
    _ = (k : ℚ) * (z : ℚ) := by rw [hz]
    _ = (z : ℚ) * (k : ℚ) := by ring

theorem ratDvdBound_add {D : ℕ} {B₁ B₂ q₁ q₂ : ℚ}
    (h1 : RatDvdBound D B₁ q₁) (h2 : RatDvdBound D B₂ q₂) :
    RatDvdBound D (B₁ + B₂) (q₁ + q₂) := by
  rcases h1 with ⟨⟨z₁, hz₁⟩, hb₁⟩
  rcases h2 with ⟨⟨z₂, hz₂⟩, hb₂⟩
  refine ⟨⟨z₁ + z₂, ?_⟩, (abs_add_le q₁ q₂).trans (add_le_add hb₁ hb₂)⟩
  push_cast
  linarith

theorem ratDvdBound_sub {D : ℕ} {B₁ B₂ q₁ q₂ : ℚ}
    (h1 : RatDvdBound D B₁ q₁) (h2 : RatDvdBound D B₂ q₂) :
    RatDvdBound D (B₁ + B₂) (q₁ - q₂) := by
  rw [sub_eq_add_neg]
  exact ratDvdBound_add h1 (ratDvdBound_neg h2)

theorem ratDvdBound_min {D : ℕ} {B q₁ q₂ : ℚ}
    (h1 : RatDvdBound D B q₁) (h2 : RatDvdBound D B q₂) :
    RatDvdBound D B (min q₁ q₂) := by
  rcases le_total q₁ q₂ with h | h
  · simpa [min_eq_left h] using h1
  · simpa [min_eq_right h] using h2

theorem ratDvdBound_sum {α : Type*} (S : Finset α) {D : ℕ} {B : ℚ}
    {g : α → ℚ} (hg : ∀ a ∈ S, RatDvdBound D B (g a)) :
    RatDvdBound D ((S.card : ℚ) * B) (∑ a ∈ S, g a) := by
  classical
  induction S using Finset.induction with
  | empty => simpa using ratDvdBound_zero D (le_refl (0 : ℚ))
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
    have h1 := hg a (Finset.mem_insert_self a s)
    have h2 := ih fun x hx => hg x (Finset.mem_insert_of_mem hx)
    have hsum := ratDvdBound_add h1 h2
    have hEq : B + (s.card : ℚ) * B = (((s.card + 1 : ℕ) : ℚ) * B) := by push_cast; ring
    simpa [hEq] using hsum

/-! ### List ordering helper for Relabel-to-Front topological order -/

/-- `QBefore u v L` means `u` appears strictly before `v` in the list `L`. -/
inductive QBefore {α : Type*} (u v : α) : List α → Prop
  | head {xs : List α} : v ∈ xs → QBefore u v (u :: xs)
  | tail {x : α} {xs : List α} : QBefore u v xs → QBefore u v (x :: xs)

theorem qBefore_append_left {α : Type*} {u v : α} {xs ys : List α}
    (h : QBefore u v xs) : QBefore u v (xs ++ ys) := by
  induction h with
  | head hv => exact .head (List.mem_append_left ys hv)
  | tail _ ih => exact .tail ih

theorem qBefore_append_right {α : Type*} {u v : α} {xs ys : List α}
    (h : QBefore u v ys) : QBefore u v (xs ++ ys) := by
  induction xs with
  | nil => exact h
  | cons _ _ ih => exact .tail ih

theorem qBefore_append_cross {α : Type*} {u v : α} {xs ys : List α}
    (hu : u ∈ xs) (hv : v ∈ ys) : QBefore u v (xs ++ ys) := by
  induction xs with
  | nil => simp at hu
  | cons x xs ih =>
    rcases List.mem_cons.mp hu with rfl | hu'
    · exact .head (List.mem_append_right xs hv)
    · exact .tail (ih hu')

theorem qBefore_snd_mem_of_nodup_split {α : Type*} {u v : α} {done rest : List α}
    (hnd : (done ++ u :: rest).Nodup) (hb : QBefore u v (done ++ u :: rest)) : v ∈ rest := by
  induction done with
  | nil =>
    cases hb with
    | head hv => exact hv
    | tail hb' =>
      have hu_not : u ∉ rest := (List.nodup_cons.mp hnd).1
      exfalso
      have : u ∈ rest := by
        clear hu_not hnd
        induction hb' with
        | head _ => exact List.mem_cons_self
        | tail _ ih => exact List.mem_cons_of_mem _ ih
      exact hu_not this
  | cons x xs ih =>
    have hx_ne : x ≠ u := by
      have h1 := (List.nodup_cons.mp hnd).1
      intro hxu; subst hxu
      exact h1 (List.mem_append_right xs List.mem_cons_self)
    cases hb with
    | head _ => exact absurd rfl hx_ne
    | tail hb' => exact ih (List.nodup_cons.mp hnd).2 hb'

theorem qBefore_erase_middle {α : Type*} {u a b : α} {done rest : List α}
    (ha : a ≠ u) (hb : b ≠ u) (h : QBefore a b (done ++ u :: rest)) :
    QBefore a b (done ++ rest) := by
  induction done with
  | nil =>
    cases h with
    | head _ => exact absurd rfl ha.symm
    | tail h' => exact h'
  | cons x xs ih =>
    cases h with
    | head hmem =>
      apply QBefore.head
      rcases List.mem_append.mp hmem with h1 | h2
      · exact List.mem_append_left rest h1
      · rcases List.mem_cons.mp h2 with rfl | h3
        · exact absurd rfl hb
        · exact List.mem_append_right xs h3
    | tail h' => exact .tail (ih h')

/-! ### Skew-symmetric rational preflow primitives -/

/-- Non-terminal vertices `v ≠ s, t` in canonical ascending order. -/
@[expose] def qNonTermList (N : ℕ) (s t : Fin N) : List (Fin N) :=
  (List.finRange N).filter fun v => decide (v ≠ s ∧ v ≠ t)

theorem qNonTermList_nodup (N : ℕ) (s t : Fin N) : (qNonTermList N s t).Nodup :=
  (List.nodup_finRange N).filter _

theorem mem_qNonTermList (N : ℕ) (s t v : Fin N) :
    v ∈ qNonTermList N s t ↔ v ≠ s ∧ v ≠ t := by
  simp [qNonTermList]

theorem length_qNonTermList_le (N : ℕ) (s t : Fin N) : (qNonTermList N s t).length ≤ N := by
  calc (qNonTermList N s t).length ≤ (List.finRange N).length := List.length_filter_le _ _
    _ = N := List.length_finRange

/-- Residual capacity of directed arc `(u, v)` under skew-symmetric preflow `f`. -/
@[expose] def qResCap {N : ℕ} (cap f : Fin N → Fin N → ℚ) (u v : Fin N) : ℚ :=
  cap u v - f u v

theorem qResCap_eq {N : ℕ} (cap f : Fin N → Fin N → ℚ) (u v : Fin N) :
    qResCap cap f u v = cap u v - f u v := rfl

/-- Excess at vertex `v` (`∑ u, f u v`; equals inflow minus outflow by skew-symmetry). -/
@[expose] def qExcess {N : ℕ} (f : Fin N → Fin N → ℚ) (v : Fin N) : ℚ :=
  ∑ u : Fin N, f u v

theorem qExcess_eq {N : ℕ} (f : Fin N → Fin N → ℚ) (v : Fin N) :
    qExcess f v = ∑ u : Fin N, f u v := rfl

/-- Skew-symmetric push of `δ` units of flow along `(u, v)`. -/
@[expose] def qPushFlow {N : ℕ} (f : Fin N → Fin N → ℚ) (u v : Fin N) (δ : ℚ) :
    Fin N → Fin N → ℚ :=
  fun a b =>
    if a = u ∧ b = v then f u v + δ
    else if a = v ∧ b = u then f v u - δ
    else f a b

theorem qPushFlow_eq {N : ℕ} (f : Fin N → Fin N → ℚ) (u v : Fin N) (δ : ℚ) (a b : Fin N) :
    qPushFlow f u v δ a b =
      if a = u ∧ b = v then f u v + δ
      else if a = v ∧ b = u then f v u - δ
      else f a b := rfl

theorem qPushFlow_skew {N : ℕ} {f : Fin N → Fin N → ℚ} (hSkew : ∀ a b, f a b = -f b a)
    {u v : Fin N} (huv : u ≠ v) (δ : ℚ) (a b : Fin N) :
    qPushFlow f u v δ a b = -qPushFlow f u v δ b a := by
  dsimp only [qPushFlow]
  by_cases h1 : a = u ∧ b = v
  · rcases h1 with ⟨rfl, rfl⟩
    simp [huv, huv.symm, hSkew a b]; ring
  · by_cases h2 : a = v ∧ b = u
    · rcases h2 with ⟨rfl, rfl⟩
      simp [huv, huv.symm, hSkew a b]; ring
    · have h3 : ¬(b = u ∧ a = v) := fun ⟨hbu, hav⟩ => h2 ⟨hav, hbu⟩
      have h4 : ¬(b = v ∧ a = u) := fun ⟨hbv, hau⟩ => h1 ⟨hau, hbv⟩
      simp [h1, h2, h3, h4, hSkew a b]

theorem qPushFlow_le_cap {N : ℕ} {cap f : Fin N → Fin N → ℚ}
    (hCap : ∀ a b, f a b ≤ cap a b) {u v : Fin N} (huv : u ≠ v)
    {δ : ℚ} (hδ0 : 0 ≤ δ) (hδrc : δ ≤ qResCap cap f u v) (a b : Fin N) :
    qPushFlow f u v δ a b ≤ cap a b := by
  dsimp only [qPushFlow, qResCap] at hδrc ⊢
  split_ifs with h1 h2
  · rcases h1 with ⟨rfl, rfl⟩; linarith
  · rcases h2 with ⟨rfl, rfl⟩; linarith [hCap a b]
  · exact hCap a b

theorem qResCap_qPushFlow_self {N : ℕ} (cap f : Fin N → Fin N → ℚ) (u v : Fin N) (δ : ℚ) :
    qResCap cap (qPushFlow f u v δ) u v = qResCap cap f u v - δ := by
  simp [qResCap, qPushFlow]; ring

theorem qResCap_qPushFlow_rev {N : ℕ} (cap f : Fin N → Fin N → ℚ) {u v : Fin N} (huv : u ≠ v)
    (δ : ℚ) :
    qResCap cap (qPushFlow f u v δ) v u = qResCap cap f v u + δ := by
  simp [qResCap, qPushFlow, huv.symm]; ring

theorem qResCap_qPushFlow_other {N : ℕ} (cap f : Fin N → Fin N → ℚ) {u v a b : Fin N}
    (h1 : ¬(a = u ∧ b = v)) (h2 : ¬(a = v ∧ b = u)) (δ : ℚ) :
    qResCap cap (qPushFlow f u v δ) a b = qResCap cap f a b := by
  simp [qResCap, qPushFlow, h1, h2]

theorem qExcess_qPushFlow {N : ℕ} (f : Fin N → Fin N → ℚ) {u v : Fin N} (huv : u ≠ v)
    (δ : ℚ) (w : Fin N) :
    qExcess (qPushFlow f u v δ) w =
      qExcess f w + (if w = v then δ else 0) - (if w = u then δ else 0) := by
  dsimp only [qExcess]
  by_cases hwv : w = v
  · subst hwv
    have hwu : w ≠ u := huv.symm
    simp only [↓reduceIte, hwu, sub_zero]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ u),
      ← Finset.add_sum_erase Finset.univ (fun a => f a w) (Finset.mem_univ u)]
    have hself : qPushFlow f u w δ u w = f u w + δ := by simp [qPushFlow]
    have hrest : ∑ a ∈ Finset.univ.erase u, qPushFlow f u w δ a w =
        ∑ a ∈ Finset.univ.erase u, f a w :=
      Finset.sum_congr rfl fun a ha => by
        have hau : a ≠ u := (Finset.mem_erase.mp ha).1
        simp [qPushFlow, hau, hwu]
    rw [hself, hrest]; ring
  · by_cases hwu : w = u
    · subst hwu
      simp only [hwv, ↓reduceIte, add_zero]
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ v),
        ← Finset.add_sum_erase Finset.univ (fun a => f a w) (Finset.mem_univ v)]
      have hself : qPushFlow f w v δ v w = f v w - δ := by simp [qPushFlow, huv.symm]
      have hrest : ∑ a ∈ Finset.univ.erase v, qPushFlow f w v δ a w =
          ∑ a ∈ Finset.univ.erase v, f a w :=
        Finset.sum_congr rfl fun a ha => by
          have hav : a ≠ v := (Finset.mem_erase.mp ha).1
          simp [qPushFlow, hav, hwv]
      rw [hself, hrest]; ring
    · simp only [hwv, hwu, ↓reduceIte, add_zero, sub_zero]
      refine Finset.sum_congr rfl fun a _ => ?_
      simp [qPushFlow, hwv, hwu]

/-- Residual path reachability from any positive-excess vertex `u` back to the source `s`. -/
theorem exists_res_path_to_source {N : ℕ} {cap f : Fin N → Fin N → ℚ} {s : Fin N}
    (hCapNN : ∀ a b, 0 ≤ cap a b)
    (hSkew : ∀ a b, f a b = -f b a)
    (hExc : ∀ v, v ≠ s → 0 ≤ qExcess f v)
    {u : Fin N} (_hus : u ≠ s) (hpos : 0 < qExcess f u) :
    Relation.ReflTransGen (fun a b => 0 < qResCap cap f a b) u s := by
  classical
  by_contra hno
  let R : Finset (Fin N) :=
    Finset.univ.filter fun v => Relation.ReflTransGen (fun a b => 0 < qResCap cap f a b) u v
  have huR : u ∈ R := Finset.mem_filter.mpr ⟨Finset.mem_univ u, .refl⟩
  have hs_notR : s ∉ R := fun hs => hno (Finset.mem_filter.mp hs).2
  have hsum_pos : 0 < ∑ v ∈ R, qExcess f v := by
    refine Finset.sum_pos' (fun v hv => hExc v fun h => hs_notR (h ▸ hv)) ⟨u, huR, hpos⟩
  have hsum_split : ∑ v ∈ R, qExcess f v =
      (∑ v ∈ R, ∑ w ∈ R, f w v) + ∑ v ∈ R, ∑ w ∈ Finset.univ \ R, f w v := by
    simp only [qExcess, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [add_comm, Finset.sum_sdiff (Finset.subset_univ R)]
  have hinner_zero : ∑ v ∈ R, ∑ w ∈ R, f w v = 0 := by
    have hneg : ∑ v ∈ R, ∑ w ∈ R, f w v = -(∑ v ∈ R, ∑ w ∈ R, f w v) := by
      calc ∑ v ∈ R, ∑ w ∈ R, f w v
          = ∑ w ∈ R, ∑ v ∈ R, f w v := Finset.sum_comm
        _ = ∑ w ∈ R, ∑ v ∈ R, (-f v w) :=
            Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun v _ => hSkew w v
        _ = -(∑ w ∈ R, ∑ v ∈ R, f v w) := by simp [Finset.sum_neg_distrib]
    linarith
  have hcross_le : ∑ v ∈ R, ∑ w ∈ Finset.univ \ R, f w v ≤ 0 := by
    refine Finset.sum_nonpos fun v hv => Finset.sum_nonpos fun w hw => ?_
    have hvR : Relation.ReflTransGen (fun a b => 0 < qResCap cap f a b) u v :=
      (Finset.mem_filter.mp hv).2
    have hw_notR : ¬Relation.ReflTransGen (fun a b => 0 < qResCap cap f a b) u w :=
      fun h => (Finset.mem_sdiff.mp hw).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ w, h⟩)
    have hrc_le : qResCap cap f v w ≤ 0 := by
      by_contra hlt
      exact hw_notR (hvR.tail (lt_of_not_ge hlt))
    have hf_ge : cap v w ≤ f v w := by dsimp only [qResCap] at hrc_le; linarith
    have hfwv : f w v = -f v w := hSkew w v
    linarith [hCapNN v w]
  linarith

/-- Height bound `h u ≤ 2 * N - 1` for every vertex with positive excess under a valid labeling. -/
theorem height_le_of_excess_pos {N : ℕ} {cap f : Fin N → Fin N → ℚ} {h : Fin N → ℕ} {s : Fin N}
    (hCapNN : ∀ a b, 0 ≤ cap a b)
    (hSkew : ∀ a b, f a b = -f b a)
    (hExc : ∀ v, v ≠ s → 0 ≤ qExcess f v)
    (hs_h : h s = N)
    (hValid : ∀ a b, 0 < qResCap cap f a b → h a ≤ h b + 1)
    {u : Fin N} (hus : u ≠ s) (hpos : 0 < qExcess f u) :
    h u ≤ 2 * N - 1 := by
  have hreach := exists_res_path_to_source hCapNN hSkew hExc hus hpos
  obtain ⟨p, hpnd, hps, hpt, hparcs⟩ := exists_nodup_list_of_reflTransGen hreach
  have hpath_le : ∀ (q : List (Fin N)) (a b : Fin N),
      q.head? = some a → q.getLast? = some b →
      (∀ e ∈ pathArcs q, 0 < qResCap cap f e.1 e.2) →
      h a ≤ h b + (pathArcs q).length := by
    intro q
    induction q with
    | nil => intro _ _ ha; simp at ha
    | cons x xs ih =>
      intro a b ha hb harcs
      simp only [List.head?_cons, Option.some.injEq] at ha
      subst ha
      cases xs with
      | nil =>
        simp only [List.getLast?_singleton, Option.some.injEq] at hb
        subst hb; simp [pathArcs]
      | cons y ys =>
        have hstep := hValid x y (harcs (x, y) (by simp [pathArcs]))
        have hrec := ih y b rfl (by simpa using hb)
          (fun e he => harcs e (List.mem_cons_of_mem _ he))
        simp only [pathArcs, List.length_cons]
        omega
  have hle_p := hpath_le p u s hps hpt hparcs
  have hlen_p : p.length ≤ N := by
    have h1 := hpnd.length_le_card
    simpa [Fintype.card_fin] using h1
  have hpne : p ≠ [] := fun h => by simp [h] at hps
  have harcs_len : (pathArcs p).length + 1 = p.length := length_pathArcs_add_one hpne
  omega

/-- No residual `s`-to-`t` path exists when `h s = N`, `h t = 0`, and `h` is a valid labeling. -/
theorem not_res_reachable_of_valid {N : ℕ} {cap f : Fin N → Fin N → ℚ} {h : Fin N → ℕ}
    {s t : Fin N} (hs_h : h s = N) (ht_h : h t = 0)
    (hValid : ∀ a b, 0 < qResCap cap f a b → h a ≤ h b + 1) :
    ¬Relation.ReflTransGen (fun a b => 0 < qResCap cap f a b) s t := by
  intro hreach
  obtain ⟨p, hpnd, hps, hpt, hparcs⟩ := exists_nodup_list_of_reflTransGen hreach
  have hpath_le : ∀ (q : List (Fin N)) (a b : Fin N),
      q.head? = some a → q.getLast? = some b →
      (∀ e ∈ pathArcs q, 0 < qResCap cap f e.1 e.2) →
      h a ≤ h b + (pathArcs q).length := by
    intro q
    induction q with
    | nil => intro _ _ ha; simp at ha
    | cons x xs ih =>
      intro a b ha hb harcs
      simp only [List.head?_cons, Option.some.injEq] at ha
      subst ha
      cases xs with
      | nil =>
        simp only [List.getLast?_singleton, Option.some.injEq] at hb
        subst hb; simp [pathArcs]
      | cons y ys =>
        have hstep := hValid x y (harcs (x, y) (by simp [pathArcs]))
        have hrec := ih y b rfl (by simpa using hb)
          (fun e he => harcs e (List.mem_cons_of_mem _ he))
        simp only [pathArcs, List.length_cons]
        omega
  have hle_p := hpath_le p s t hps hpt hparcs
  have hlen_p : p.length ≤ N := by
    have h1 := hpnd.length_le_card
    simpa [Fintype.card_fin] using h1
  have hpne : p ≠ [] := fun h => by simp [h] at hps
  have harcs_len : (pathArcs p).length + 1 = p.length := length_pathArcs_add_one hpne
  omega

/-! ### Memoryless saturating-push potential `qSatPot` -/

/-- Memoryless potential bounding total saturating pushes across all parametric phases combined:
every saturating push on `(u, v)` (`u ≠ s`) strictly increases `qSatPot` by `1`, while relabels,
nonsaturating pushes, reverse pushes, and monotone source-arc updates never decrease it. -/
@[expose] def qSatPotTerm {N : ℕ} (cap f : Fin N → Fin N → ℚ) (h : Fin N → ℕ) (u v : Fin N) : ℕ :=
  h u + h v + if qResCap cap f u v ≤ 0 ∧ h v < h u then 1 else 0

theorem qSatPotTerm_eq {N : ℕ} (cap f : Fin N → Fin N → ℚ) (h : Fin N → ℕ) (u v : Fin N) :
    qSatPotTerm cap f h u v = h u + h v + if qResCap cap f u v ≤ 0 ∧ h v < h u then 1 else 0 := rfl

/-- Total saturating-push potential summed over all ordered pairs `(u, v)` with `u ≠ s`. -/
@[expose] def qSatPot {N : ℕ} (cap f : Fin N → Fin N → ℚ) (h : Fin N → ℕ) (s : Fin N) : ℕ :=
  ∑ u ∈ Finset.univ.erase s, ∑ v : Fin N, qSatPotTerm cap f h u v

theorem qSatPot_le {N : ℕ} (cap f : Fin N → Fin N → ℚ) {h : Fin N → ℕ}
    (hh : ∀ v, h v ≤ 2 * N) (s : Fin N) :
    qSatPot cap f h s ≤ N * N * (4 * N + 1) := by
  calc qSatPot cap f h s
      ≤ ∑ u ∈ Finset.univ.erase s, ∑ _ : Fin N, (4 * N + 1) := by
        refine Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => ?_
        dsimp only [qSatPotTerm]
        have h1 := hh u
        have h2 := hh v
        split_ifs <;> omega
    _ ≤ ∑ _ : Fin N, (N * (4 * N + 1)) := by
        refine (Finset.sum_le_sum_of_subset (Finset.erase_subset s Finset.univ)).trans ?_
        simp
    _ = N * N * (4 * N + 1) := by simp; ring

theorem qSatPot_relabel_mono {N : ℕ} (cap f : Fin N → Fin N → ℚ) {h h' : Fin N → ℕ}
    (hmono : ∀ v, h v ≤ h' v) (s : Fin N) :
    qSatPot cap f h s ≤ qSatPot cap f h' s := by
  refine Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => ?_
  dsimp only [qSatPotTerm]
  have hu := hmono u
  have hv := hmono v
  by_cases heq : h u = h' u ∧ h v = h' v
  · rw [heq.1, heq.2]
  · have hstrict : h u + h v + 1 ≤ h' u + h' v := by omega
    split_ifs <;> omega

theorem qSatPot_push_mono {N : ℕ} {cap f : Fin N → Fin N → ℚ} {h : Fin N → ℕ} {s u v : Fin N}
    (hus : u ≠ s) (huv : u ≠ v) (hadm_rc : 0 < qResCap cap f u v) (hadm_h : h u = h v + 1)
    {δ : ℚ} (_hδ0 : 0 ≤ δ) (hδrc : δ ≤ qResCap cap f u v) :
    qSatPot cap f h s + (if δ = qResCap cap f u v then 1 else 0) ≤
      qSatPot cap (qPushFlow f u v δ) h s := by
  have hterm : ∀ a ∈ Finset.univ.erase s, ∀ b : Fin N,
      qSatPotTerm cap f h a b +
        (if a = u ∧ b = v ∧ δ = qResCap cap f u v then 1 else 0) ≤
      qSatPotTerm cap (qPushFlow f u v δ) h a b := by
    intro a _ b
    dsimp only [qSatPotTerm]
    by_cases h1 : a = u ∧ b = v
    · rcases h1 with ⟨rfl, rfl⟩
      rw [qResCap_qPushFlow_self]
      have hnot0 : ¬(qResCap cap f a b ≤ 0 ∧ h b < h a) := fun h' => by linarith
      simp only [hnot0, ↓reduceIte, true_and, add_zero]
      by_cases hsat : δ = qResCap cap f a b
      · have hlt : h b < h a := by omega
        simp [hsat, hlt]
      · simp [hsat]
    · by_cases h2 : a = v ∧ b = u
      · rcases h2 with ⟨rfl, rfl⟩
        have hnotlt : ¬(h b < h a) := by omega
        have h1' : ¬(a = b ∧ b = a ∧ δ = qResCap cap f b a) := fun h' => h1 ⟨h'.1, h'.2.1⟩
        simp [h1', hnotlt]
      · rw [qResCap_qPushFlow_other cap f h1 h2 δ]
        have h1' : ¬(a = u ∧ b = v ∧ δ = qResCap cap f u v) := fun h' => h1 ⟨h'.1, h'.2.1⟩
        simp [h1']
  have hsum :
      (∑ a ∈ Finset.univ.erase s, ∑ b : Fin N,
        (qSatPotTerm cap f h a b +
          if a = u ∧ b = v ∧ δ = qResCap cap f u v then 1 else 0)) ≤
      ∑ a ∈ Finset.univ.erase s, ∑ b : Fin N, qSatPotTerm cap (qPushFlow f u v δ) h a b :=
    Finset.sum_le_sum fun a ha => Finset.sum_le_sum fun b _ => hterm a ha b
  have hdelta :
      (∑ a ∈ Finset.univ.erase s, ∑ b : Fin N,
        if a = u ∧ b = v ∧ δ = qResCap cap f u v then 1 else 0) =
      if δ = qResCap cap f u v then 1 else 0 := by
    rw [Finset.sum_eq_single u]
    · rw [Finset.sum_eq_single v]
      · simp
      · intro b _ hbv; simp [hbv]
      · intro hv; exact absurd (Finset.mem_univ v) hv
    · intro a _ hau; exact Finset.sum_eq_zero fun b _ => by simp [hau]
    · intro hu; exact absurd (Finset.mem_erase.mpr ⟨hus, Finset.mem_univ u⟩) hu
  have hsplit :
      (∑ a ∈ Finset.univ.erase s, ∑ b : Fin N,
        (qSatPotTerm cap f h a b +
          if a = u ∧ b = v ∧ δ = qResCap cap f u v then 1 else 0)) =
      qSatPot cap f h s + if δ = qResCap cap f u v then 1 else 0 := by
    simp only [Finset.sum_add_distrib, qSatPot, hdelta]
  rw [hsplit] at hsum
  exact hsum

/-! ### `O(N²)` queue-based BFS residual source-reachable minimum cut extraction -/

/-- Queue-based BFS loop computing `{v | s →*_{res} v}` in at most `N²` ticks. -/
def qReachableBFSAux {N : ℕ} (cap f : Fin N → Fin N → ℚ) :
    ℕ → Finset (Fin N) → List (Fin N) → TimeM ℕ (Finset (Fin N))
  | 0, vis, _ => pure vis
  | _ + 1, vis, [] => pure vis
  | k + 1, vis, u :: rest => do
    TimeM.tick N
    let newNbrs :=
      (List.finRange N).filter fun v : Fin N => decide (v ∉ vis ∧ 0 < qResCap cap f u v)
    qReachableBFSAux cap f k (vis ∪ newNbrs.toFinset) (rest ++ newNbrs)

/-- Residual source-reachable set `{v | s →*_{res} v}` computed in `≤ N²` ticks. -/
def qReachableCut {N : ℕ} (cap f : Fin N → Fin N → ℚ) (s : Fin N) : TimeM ℕ (Finset (Fin N)) :=
  qReachableBFSAux cap f N {s} [s]

theorem qReachableCut_time {N : ℕ} (cap f : Fin N → Fin N → ℚ) (s : Fin N) :
    (qReachableCut cap f s).time ≤ N * N := by
  have haux : ∀ k vis q, (qReachableBFSAux cap f k vis q).time ≤ k * N := by
    intro k
    induction k with
    | zero => intro _ _; simp [qReachableBFSAux]
    | succ k ih =>
      intro vis q
      cases q with
      | nil => simp [qReachableBFSAux]
      | cons u rest =>
        simp only [qReachableBFSAux, TimeM.time_bind, TimeM.time_tick]
        let newNbrs :=
          (List.finRange N).filter fun v : Fin N => decide (v ∉ vis ∧ 0 < qResCap cap f u v)
        have h1 := ih (vis ∪ newNbrs.toFinset) (rest ++ newNbrs)
        dsimp only [newNbrs] at h1
        have hmul : (k + 1) * N = N + k * N := by ring
        omega
  exact haux N {s} [s]

theorem mem_qReachableCut_iff {N : ℕ} (cap f : Fin N → Fin N → ℚ) (s v : Fin N) :
    v ∈ (qReachableCut cap f s).ret ↔
      Relation.ReflTransGen (fun a b => 0 < qResCap cap f a b) s v := by
  have hbfs : ∀ (k : ℕ) (vis : Finset (Fin N)) (q : List (Fin N)),
      q.Nodup →
      (∀ x ∈ q, x ∈ vis) →
      s ∈ vis →
      (∀ w ∈ vis, Relation.ReflTransGen (fun a b => 0 < qResCap cap f a b) s w) →
      (∀ u ∈ vis, u ∉ q → ∀ w, 0 < qResCap cap f u w → w ∈ vis) →
      N ≤ k + (vis \ q.toFinset).card →
      let R := (qReachableBFSAux cap f k vis q).ret
      s ∈ R ∧
      (∀ w ∈ R, Relation.ReflTransGen (fun a b => 0 < qResCap cap f a b) s w) ∧
      (∀ u ∈ R, ∀ w, 0 < qResCap cap f u w → w ∈ R) := by
    intro k
    induction k with
    | zero =>
      intro vis q _ hqsub hs hreach hclosed hcard
      simp only [qReachableBFSAux, TimeM.ret_pure]
      have hq_empty : q = [] := by
        by_contra hne
        have hqpos : 0 < q.toFinset.card := by
          cases q with
          | nil => exact absurd rfl hne
          | cons a _ => exact Finset.card_pos.mpr ⟨a, by simp⟩
        have hsub : q.toFinset ⊆ vis := fun x hx => hqsub x (List.mem_toFinset.mp hx)
        have hcs := Finset.card_sdiff_add_card_eq_card hsub
        have hvis_le : vis.card ≤ N := by
          simpa [Fintype.card_fin] using Finset.card_le_univ vis
        omega
      subst hq_empty
      exact ⟨hs, hreach, fun u hu w hw => hclosed u hu (by simp) w hw⟩
    | succ k ih =>
      intro vis q hqnd hqsub hs hreach hclosed hcard
      cases q with
      | nil =>
        simp only [qReachableBFSAux, TimeM.ret_pure]
        exact ⟨hs, hreach, fun u hu w hw => hclosed u hu (by simp) w hw⟩
      | cons u rest =>
        simp only [qReachableBFSAux, TimeM.ret_bind]
        let newNbrs :=
          (List.finRange N).filter fun w : Fin N => decide (w ∉ vis ∧ 0 < qResCap cap f u w)
        have hmem_new : ∀ w, w ∈ newNbrs ↔ w ∉ vis ∧ 0 < qResCap cap f u w := by
          intro w; simp [newNbrs]
        have hu_vis : u ∈ vis := hqsub u List.mem_cons_self
        have hnd_new : newNbrs.Nodup := (List.nodup_finRange N).filter _
        have hnd' : (rest ++ newNbrs).Nodup := by
          rw [List.nodup_append]
          refine ⟨(List.nodup_cons.mp hqnd).2, hnd_new, fun a ha b hb hab => ?_⟩
          subst hab
          exact ((hmem_new a).mp hb).1 (hqsub a (List.mem_cons_of_mem u ha))
        have hsub' : ∀ x ∈ rest ++ newNbrs, x ∈ vis ∪ newNbrs.toFinset := by
          intro x hx
          rcases List.mem_append.mp hx with h1 | h2
          · exact Finset.mem_union_left _ (hqsub x (List.mem_cons_of_mem u h1))
          · exact Finset.mem_union_right _ (List.mem_toFinset.mpr h2)
        have hs' : s ∈ vis ∪ newNbrs.toFinset := Finset.mem_union_left _ hs
        have hreach' : ∀ w ∈ vis ∪ newNbrs.toFinset,
            Relation.ReflTransGen (fun a b => 0 < qResCap cap f a b) s w := by
          intro w hw
          rcases Finset.mem_union.mp hw with h1 | h2
          · exact hreach w h1
          · exact (hreach u hu_vis).tail ((hmem_new w).mp (List.mem_toFinset.mp h2)).2
        have hclosed' : ∀ a ∈ vis ∪ newNbrs.toFinset, a ∉ rest ++ newNbrs →
            ∀ w, 0 < qResCap cap f a w → w ∈ vis ∪ newNbrs.toFinset := by
          intro a ha hanot w hw
          rcases Finset.mem_union.mp ha with h1 | h2
          · by_cases hau : a = u
            · subst hau
              by_cases hwv : w ∈ vis
              · exact Finset.mem_union_left _ hwv
              · exact Finset.mem_union_right _
                  (List.mem_toFinset.mpr ((hmem_new w).mpr ⟨hwv, hw⟩))
            · have ha_not_q : a ∉ u :: rest := by
                intro hmem
                rcases List.mem_cons.mp hmem with rfl | hrest
                · exact hau rfl
                · exact hanot (List.mem_append_left newNbrs hrest)
              exact Finset.mem_union_left _ (hclosed a h1 ha_not_q w hw)
          · exact absurd (List.mem_append_right rest (List.mem_toFinset.mp h2)) hanot
        have hcard_inc :
            (vis \ (u :: rest).toFinset).card + 1 ≤
              ((vis ∪ newNbrs.toFinset) \ (rest ++ newNbrs).toFinset).card := by
          have hsub_sdiff :
              insert u (vis \ (u :: rest).toFinset) ⊆
                (vis ∪ newNbrs.toFinset) \ (rest ++ newNbrs).toFinset := by
            intro x hx
            rcases Finset.mem_insert.mp hx with rfl | hx'
            · refine Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ hu_vis, fun hmem => ?_⟩
              rcases List.mem_append.mp (List.mem_toFinset.mp hmem) with h1 | h2
              · exact (List.nodup_cons.mp hqnd).1 h1
              · exact ((hmem_new x).mp h2).1 hu_vis
            · obtain ⟨hxvis, hxnot⟩ := Finset.mem_sdiff.mp hx'
              refine Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ hxvis, fun hmem => ?_⟩
              rcases List.mem_append.mp (List.mem_toFinset.mp hmem) with h1 | h2
              · exact hxnot (List.mem_toFinset.mpr (List.mem_cons_of_mem u h1))
              · exact ((hmem_new x).mp h2).1 hxvis
          have hu_not : u ∉ vis \ (u :: rest).toFinset := by simp
          have h1 := Finset.card_le_card hsub_sdiff
          rw [Finset.card_insert_of_notMem hu_not] at h1
          exact h1
        exact ih (vis ∪ newNbrs.toFinset) (rest ++ newNbrs) hnd' hsub' hs' hreach' hclosed'
          (by omega)
  have hres := hbfs N {s} [s] (List.nodup_singleton s) (fun x hx => by simpa using hx)
    (Finset.mem_singleton_self s) (fun w hw => by rw [Finset.mem_singleton.mp hw])
    (fun u hu hnot => absurd (by simpa using hu) hnot) (by simp)
  constructor
  · exact hres.2.1 v
  · intro hreach
    induction hreach with
    | refl => exact hres.1
    | tail _ hstep ih => exact hres.2.2 _ ih _ hstep


end QPRPrimitives

end Papers.arxiv_2309_12031
