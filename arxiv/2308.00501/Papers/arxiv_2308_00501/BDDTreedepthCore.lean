module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lito Goldmann, Leon Kellerhals, Tomohiro
   Koana, "Structural Parameterizations of the Biclique-Free Vertex Deletion Problem",
   arXiv:2308.00501v1, https://arxiv.org/abs/2308.00501, DOI:
   https://doi.org/10.46298/dmtcs.13018. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Problems.Clique
public import Papers.arxiv_2308_00501.Defs

import Mathlib.Data.Nat.Pairing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Section 5 Foundation: Clique-to-BDD Reduction and Treedepth Bound (`BDDTreedepthCore`)

This module constructs the parameterized reduction `cliqueToBDD` from \textsc{Clique}$(G, m)$ to
\textsc{Bounded-Degree Deletion} (\textsc{BDD}) with treedepth bounded by $3 m^2 + 4$, using
zero-slack atomic switch gadgets attached to a modulator of size $2m + 3m(m-1) \le 3m^2$.

## Main definitions

* `Papers.«arxiv-2308.00501».tdVid`: injective 10-way tagged pairing encoding for gadget vertices.
* `Papers.«arxiv-2308.00501».cliqueDirEdges`: directed adjacency list over vertex indices of a
  `Graph`.
* `Papers.«arxiv-2308.00501».cliqueToBDD`: parameterized reduction from `CliqueInstance` to
  `BDDInstance`.

## Main results

* `Papers.«arxiv-2308.00501».cliqueToBDD_treedepth_le`:
  `graphTD (cliqueToBDD x).graph ≤ 3 * x.m ^ 2 + 4`.
-/

public section

namespace Papers.arxiv_2308_00501

open Cslib.Complexity SimpleGraph

/-! ### Injective tagged vertex-ID encoding (`tdVid`) -/

/-- Injectively encode a vertex tag `t < 10` together with two natural coordinates `(a, b)`. -/
def tdVid (t a b : ℕ) : ℕ :=
  t + 10 * Nat.pair a b

/-- Unfolding equation for `tdVid`. -/
theorem tdVid_eq (t a b : ℕ) : tdVid t a b = t + 10 * Nat.pair a b := by rfl

/-- Modulo-10 extraction of the tag of `tdVid`. -/
theorem tdVid_mod_ten {t a b : ℕ} (ht : t < 10) : tdVid t a b % 10 = t := by
  rw [tdVid_eq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ht]

/-- Injectivity of `tdVid` on tags `< 10`. -/
theorem tdVid_eq_iff {t₁ t₂ a₁ a₂ b₁ b₂ : ℕ} (ht₁ : t₁ < 10) (ht₂ : t₂ < 10) :
    tdVid t₁ a₁ b₁ = tdVid t₂ a₂ b₂ ↔ t₁ = t₂ ∧ a₁ = a₂ ∧ b₁ = b₂ := by
  constructor
  · intro h
    have ht : t₁ = t₂ := by
      have hm := congrArg (· % 10) h
      rwa [tdVid_mod_ten ht₁, tdVid_mod_ten ht₂] at hm
    subst ht
    rw [tdVid_eq, tdVid_eq] at h
    have hp : Nat.pair a₁ b₁ = Nat.pair a₂ b₂ := by omega
    exact ⟨rfl, Nat.pair_eq_pair.mp hp⟩
  · rintro ⟨rfl, rfl, rfl⟩; rfl

/-! ### Directed edge list and gadget builders -/

/-- List of ordered index pairs `(u, w)` (`u, w < G.distinctVertices.length`) corresponding to
directed edges of `G`. -/
def cliqueDirEdges (G : Graph) : List (ℕ × ℕ) :=
  let V := G.distinctVertices
  let n := V.length
  ((List.range n).flatMap fun u => (List.range n).map fun w => (u, w)).filter
    fun e => G.adjBool (V.getD e.1 0) (V.getD e.2 0)

/-- Unfolding equation for `cliqueDirEdges`. -/
theorem cliqueDirEdges_eq (G : Graph) :
    cliqueDirEdges G =
      ((List.range G.distinctVertices.length).flatMap fun u =>
        (List.range G.distinctVertices.length).map fun w => (u, w)).filter
        fun e => G.adjBool (G.distinctVertices.getD e.1 0) (G.distinctVertices.getD e.2 0) := by
  rfl

/-- Membership characterization for `cliqueDirEdges`. -/
theorem mem_cliqueDirEdges_iff {G : Graph} {u w : ℕ} :
    (u, w) ∈ cliqueDirEdges G ↔
      u < G.distinctVertices.length ∧ w < G.distinctVertices.length ∧
      G.adjBool (G.distinctVertices.getD u 0) (G.distinctVertices.getD w 0) = true := by
  rw [cliqueDirEdges_eq]
  simp only [List.mem_filter, List.mem_flatMap, List.mem_map, List.mem_range, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨u', hu', w', hw', rfl, rfl⟩, hadj⟩
    exact ⟨hu', hw', hadj⟩
  · rintro ⟨hu, hw, hadj⟩
    exact ⟨⟨u, hu, w, hw, rfl, rfl⟩, hadj⟩

/-- `cliqueDirEdges G` has no duplicate pairs. -/
theorem nodup_cliqueDirEdges (G : Graph) : (cliqueDirEdges G).Nodup := by
  rw [cliqueDirEdges_eq]
  refine List.Nodup.filter _ ?_
  rw [List.nodup_flatMap]
  refine ⟨fun u _ => (List.nodup_range).map (fun _ _ h => (Prod.mk.inj h).2), ?_⟩
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij
  simp only [List.getElem_range]
  intro x hx₁ hx₂
  simp only [List.mem_map, List.mem_range] at hx₁ hx₂
  obtain ⟨w₁, _, rfl⟩ := hx₁
  obtain ⟨w₂, _, heq⟩ := hx₂
  exact Nat.ne_of_lt hij (Prod.mk.inj heq).1.symm

/-- Ordered index pairs `(a, b)` with `a < b < m`. -/
def modPairsLt (m : ℕ) : List (ℕ × ℕ) :=
  (List.range m).flatMap fun a =>
    ((List.range m).filter (fun b => decide (a < b))).map fun b => (a, b)

/-- Unfolding equation for `modPairsLt`. -/
theorem modPairsLt_eq (m : ℕ) :
    modPairsLt m = (List.range m).flatMap fun a =>
      ((List.range m).filter (fun b => decide (a < b))).map fun b => (a, b) := by rfl

/-- Membership characterization for `modPairsLt`. -/
theorem mem_modPairsLt_iff {m a b : ℕ} :
    (a, b) ∈ modPairsLt m ↔ a < b ∧ b < m := by
  rw [modPairsLt_eq]
  simp only [List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range,
    decide_eq_true_eq, Prod.mk.injEq]
  constructor
  · rintro ⟨a', _, b', ⟨hb', hab⟩, rfl, rfl⟩; exact ⟨hab, hb'⟩
  · rintro ⟨hab, hb⟩; exact ⟨a, by omega, b, ⟨hb, hab⟩, rfl, rfl⟩

/-- `modPairsLt m` has no duplicates. -/
theorem nodup_modPairsLt (m : ℕ) : (modPairsLt m).Nodup := by
  rw [modPairsLt_eq, List.nodup_flatMap]
  refine ⟨fun a _ => (List.nodup_range.filter _).map (fun _ _ h => (Prod.mk.inj h).2), ?_⟩
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij
  simp only [List.getElem_range]
  intro x hx₁ hx₂
  simp only [List.mem_map, List.mem_filter, List.mem_range] at hx₁ hx₂
  obtain ⟨_, _, rfl⟩ := hx₁
  obtain ⟨_, _, heq⟩ := hx₂
  exact Nat.ne_of_lt hij (Prod.mk.inj heq).1.symm

/-- Exact cardinality of `modPairsLt m`: `2 * (modPairsLt m).length = m * (m - 1)`. -/
theorem two_mul_length_modPairsLt (m : ℕ) : 2 * (modPairsLt m).length = m * (m - 1) := by
  have hfilt : ∀ a n : ℕ,
      ((List.range n).filter (fun b => decide (a < b))).length = n - (a + 1) := by
    intro a n
    induction n with
    | zero => simp
    | succ k ih =>
      rw [List.range_succ, List.filter_append, List.length_append, ih, List.filter_cons,
        List.filter_nil]
      by_cases h : a < k
      · simp [h]; omega
      · simp [h]; omega
  induction m with
  | zero => simp [modPairsLt_eq]
  | succ k ih =>
    have hstep : (modPairsLt (k + 1)).length = (modPairsLt k).length + k := by
      simp only [modPairsLt_eq, List.length_flatMap, List.length_map, hfilt]
      simp only [List.range_succ, List.map_append, List.sum_append, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil]
      have hsum : (List.map (fun a => k + 1 - (a + 1)) (List.range k)).sum =
          (List.map (fun a => k - (a + 1)) (List.range k)).sum + k := by
        have h1 : ∀ a ∈ List.range k, k + 1 - (a + 1) = (k - (a + 1)) + 1 := by
          intro a ha
          have ha' : a < k := List.mem_range.mp ha
          omega
        have h2 : List.map (fun a => k + 1 - (a + 1)) (List.range k) =
            List.map (fun a => (k - (a + 1)) + 1) (List.range k) :=
          List.map_congr_left h1
        rw [h2]
        have hadd : ∀ l : List ℕ, (l.map (· + 1)).sum = l.sum + l.length := by
          intro l; induction l with
          | nil => simp
          | cons x xs ihx => simp [ihx]; omega
        have hmap : List.map (fun a => (k - (a + 1)) + 1) (List.range k) =
            (List.map (fun a => k - (a + 1)) (List.range k)).map (· + 1) := by
          rw [List.map_map]; rfl
        rw [hmap, hadd, List.length_map, List.length_range]
      rw [hsum]
      simp only [Nat.sub_self, add_zero]
    have hmul : (k + 1) * k = k * (k - 1) + 2 * k := by
      cases k with
      | zero => simp
      | succ j =>
        change (j + 2) * (j + 1) = (j + 1) * j + 2 * (j + 1)
        ring
    simp only [Nat.add_sub_cancel]
    omega

/-- Modulator vertex ID `modVert tag a b` (`tag ∈ {0..7}`). -/
def modVert (tag a b : ℕ) : ℕ :=
  tdVid 0 tag (Nat.pair a b)

/-- Unfolding equation for `modVert`. -/
theorem modVert_eq (tag a b : ℕ) : modVert tag a b = tdVid 0 tag (Nat.pair a b) := by rfl

/-- Injectivity of `modVert`. -/
theorem modVert_eq_iff {t₁ t₂ a₁ a₂ b₁ b₂ : ℕ} :
    modVert t₁ a₁ b₁ = modVert t₂ a₂ b₂ ↔ t₁ = t₂ ∧ a₁ = a₂ ∧ b₁ = b₂ := by
  rw [modVert_eq, modVert_eq, tdVid_eq_iff (by omega) (by omega), Nat.pair_eq_pair]
  simp only [true_and]

/-- List of `(tag, a, b)` specifications for all modulator vertices. -/
def modVertSpecs (m : ℕ) : List (ℕ × ℕ × ℕ) :=
  ((List.range m).flatMap fun a => [(0, a, 0), (1, a, 0)]) ++
  ((modPairsLt m).flatMap fun p =>
    [(2, p.1, p.2), (3, p.1, p.2), (4, p.1, p.2),
     (5, p.1, p.2), (6, p.1, p.2), (7, p.1, p.2)])

/-- Unfolding equation for `modVertSpecs`. -/
theorem modVertSpecs_eq (m : ℕ) :
    modVertSpecs m =
      ((List.range m).flatMap fun a => [(0, a, 0), (1, a, 0)]) ++
      ((modPairsLt m).flatMap fun p =>
        [(2, p.1, p.2), (3, p.1, p.2), (4, p.1, p.2),
         (5, p.1, p.2), (6, p.1, p.2), (7, p.1, p.2)]) := by rfl

/-- Cardinality bound on `modVertSpecs m`: at most `3 * m ^ 2`. -/
theorem length_modVertSpecs_le (m : ℕ) : (modVertSpecs m).length ≤ 3 * m ^ 2 := by
  rw [modVertSpecs_eq, List.length_append, List.length_flatMap, List.length_flatMap]
  have h1 : (List.map (fun a => ([(0, a, 0), (1, a, 0)] : List (ℕ × ℕ × ℕ)).length)
      (List.range m)).sum = 2 * m := by
    simp [List.map_const', List.sum_replicate, mul_comm]
  have h2 : (List.map (fun p : ℕ × ℕ => ([(2, p.1, p.2), (3, p.1, p.2), (4, p.1, p.2),
      (5, p.1, p.2), (6, p.1, p.2), (7, p.1, p.2)] : List (ℕ × ℕ × ℕ)).length)
      (modPairsLt m)).sum = 6 * (modPairsLt m).length := by
    simp [List.map_const', List.sum_replicate, mul_comm]
  rw [h1, h2]
  have hp := two_mul_length_modPairsLt m
  cases m with
  | zero => simp at hp ⊢; omega
  | succ k =>
    have hmul : 6 * (modPairsLt (k + 1)).length = 3 * ((k + 1) * k) := by
      have : (k + 1) - 1 = k := Nat.add_sub_cancel k 1
      rw [this] at hp
      omega
    have hsq : 2 * (k + 1) + 3 * ((k + 1) * k) ≤ 3 * (k + 1) ^ 2 := by
      have : 3 * (k + 1) ^ 2 = 3 * ((k + 1) * k) + 3 * (k + 1) := by ring
      omega
    omega

/-- Modulator vertex IDs for `m`. -/
def modVerts (m : ℕ) : List ℕ :=
  (modVertSpecs m).map fun s => modVert s.1 s.2.1 s.2.2

/-- Unfolding equation for `modVerts`. -/
theorem modVerts_eq (m : ℕ) :
    modVerts m = (modVertSpecs m).map fun s => modVert s.1 s.2.1 s.2.2 := by rfl

/-- Length bound on `modVerts m`. -/
theorem length_modVerts_le (m : ℕ) : (modVerts m).length ≤ 3 * m ^ 2 := by
  rw [modVerts_eq, List.length_map]
  exact length_modVertSpecs_le m

/-- Switch ID for vertex-selection switch `Sw_{a, v}`. -/
def vSwId (a v : ℕ) : ℕ :=
  Nat.pair 0 (Nat.pair a v)

/-- Switch ID for edge-selection switch `Sw_{a, b, eIdx}`. -/
def eSwId (a b eIdx : ℕ) : ℕ :=
  Nat.pair 1 (Nat.pair (Nat.pair a b) eIdx)

/-- Unfolding equations for `vSwId` and `eSwId`. -/
theorem vSwId_eq (a v : ℕ) : vSwId a v = Nat.pair 0 (Nat.pair a v) := by rfl
theorem eSwId_eq (a b eIdx : ℕ) : eSwId a b eIdx = Nat.pair 1 (Nat.pair (Nat.pair a b) eIdx) := by
  rfl

/-- Vertex-switch width `W_V = 1 + (m - 1) * (n - 1)`. -/
def vSwWidth (m n : ℕ) : ℕ :=
  1 + (m - 1) * (n - 1)

/-- Edge-switch width `W_E = 1 + 2 * (n - 1)`. -/
def eSwWidth (n : ℕ) : ℕ :=
  1 + 2 * (n - 1)

theorem vSwWidth_eq (m n : ℕ) : vSwWidth m n = 1 + (m - 1) * (n - 1) := by rfl
theorem eSwWidth_eq (n : ℕ) : eSwWidth n = 1 + 2 * (n - 1) := by rfl

/-- Switch primary hub vertex `c` (`tag 2`). -/
def swHubC (sw : ℕ) : ℕ := tdVid 2 sw 0
/-- Switch twin hub vertex `c'` (`tag 3`). -/
def swHubC' (sw : ℕ) : ℕ := tdVid 3 sw 0
/-- Pendant leaf attached to switch hub `c` (`tag 4`). -/
def swLeafC (sw ℓ : ℕ) : ℕ := tdVid 4 sw ℓ
/-- Pendant leaf attached to switch hub `c'` (`tag 5`). -/
def swLeafC' (sw ℓ : ℕ) : ℕ := tdVid 5 sw ℓ
/-- Switch choice-block center vertex `u_j` (`tag 6`). -/
def swCenter (sw j : ℕ) : ℕ := tdVid 6 sw j
/-- Switch choice-block output port `p_j` (`tag 7`). -/
def swPortP (sw j : ℕ) : ℕ := tdVid 7 sw j
/-- Switch choice-block auxiliary port `q_j` (`tag 8`). -/
def swPortQ (sw j : ℕ) : ℕ := tdVid 8 sw j
/-- Pendant leaf attached to switch center `u_j` (`tag 9`). -/
def swLeafU (sw j ℓ : ℕ) : ℕ := tdVid 9 sw (Nat.pair j ℓ)

theorem swHubC_eq (sw : ℕ) : swHubC sw = tdVid 2 sw 0 := by rfl
theorem swHubC'_eq (sw : ℕ) : swHubC' sw = tdVid 3 sw 0 := by rfl
theorem swLeafC_eq (sw ℓ : ℕ) : swLeafC sw ℓ = tdVid 4 sw ℓ := by rfl
theorem swLeafC'_eq (sw ℓ : ℕ) : swLeafC' sw ℓ = tdVid 5 sw ℓ := by rfl
theorem swCenter_eq (sw j : ℕ) : swCenter sw j = tdVid 6 sw j := by rfl
theorem swPortP_eq (sw j : ℕ) : swPortP sw j = tdVid 7 sw j := by rfl
theorem swPortQ_eq (sw j : ℕ) : swPortQ sw j = tdVid 8 sw j := by rfl
theorem swLeafU_eq (sw j ℓ : ℕ) : swLeafU sw j ℓ = tdVid 9 sw (Nat.pair j ℓ) := by rfl

/-- Switch-to-modulator edges emitted by vertex switch `Sw_{a, v}`. -/
def vSwModEdges (m n a v : ℕ) : List (ℕ × ℕ) :=
  let sw := vSwId a v
  [(modVert 0 a 0, swPortP sw 0), (modVert 1 a 0, swPortQ sw 0)] ++
  (((List.range m).filter (fun b => decide (b ≠ a))).flatMap fun b =>
    let rk := if b < a then b else b - 1
    let lo := min a b
    let hi := max a b
    let posTag := if a < b then 4 else 6
    let negTag := if a < b then 5 else 7
    (List.range (n - 1)).map fun t =>
      let j := 1 + rk * (n - 1) + t
      let mc := if t < n - 1 - v then modVert posTag lo hi else modVert negTag lo hi
      (mc, swPortP sw j))

/-- Switch-to-modulator edges emitted by edge switch `Sw_{a, b, eIdx}` for directed edge `(u, w)`.
-/
def eSwModEdges (n a b eIdx u w : ℕ) : List (ℕ × ℕ) :=
  let sw := eSwId a b eIdx
  [(modVert 2 a b, swPortP sw 0), (modVert 3 a b, swPortQ sw 0)] ++
  ((List.range (n - 1)).map fun t =>
    (if t < u then modVert 4 a b else modVert 5 a b, swPortP sw (1 + t))) ++
  ((List.range (n - 1)).map fun t =>
    (if t < w then modVert 6 a b else modVert 7 a b, swPortP sw (1 + (n - 1) + t)))

/-- All edges between modulator vertices `M` and switch ports. -/
def swModEdges (m n : ℕ) (dirEdges : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  ((List.range m).flatMap fun a =>
    (List.range n).flatMap fun v => vSwModEdges m n a v) ++
  ((modPairsLt m).flatMap fun p =>
    dirEdges.zipIdx.flatMap fun ei =>
      eSwModEdges n p.1 p.2 ei.2 ei.1.1 ei.1.2)

theorem vSwModEdges_eq (m n a v : ℕ) :
    vSwModEdges m n a v =
      [(modVert 0 a 0, swPortP (vSwId a v) 0), (modVert 1 a 0, swPortQ (vSwId a v) 0)] ++
      (((List.range m).filter (fun b => decide (b ≠ a))).flatMap fun b =>
        let rk := if b < a then b else b - 1
        let lo := min a b
        let hi := max a b
        let posTag := if a < b then 4 else 6
        let negTag := if a < b then 5 else 7
        (List.range (n - 1)).map fun t =>
          let j := 1 + rk * (n - 1) + t
          let mc := if t < n - 1 - v then modVert posTag lo hi else modVert negTag lo hi
          (mc, swPortP (vSwId a v) j)) := by rfl

theorem eSwModEdges_eq (n a b eIdx u w : ℕ) :
    eSwModEdges n a b eIdx u w =
      [(modVert 2 a b, swPortP (eSwId a b eIdx) 0),
       (modVert 3 a b, swPortQ (eSwId a b eIdx) 0)] ++
      ((List.range (n - 1)).map fun t =>
        (if t < u then modVert 4 a b else modVert 5 a b, swPortP (eSwId a b eIdx) (1 + t))) ++
      ((List.range (n - 1)).map fun t =>
        (if t < w then modVert 6 a b else modVert 7 a b,
          swPortP (eSwId a b eIdx) (1 + (n - 1) + t))) := by rfl

theorem swModEdges_eq (m n : ℕ) (dirEdges : List (ℕ × ℕ)) :
    swModEdges m n dirEdges =
      ((List.range m).flatMap fun a =>
        (List.range n).flatMap fun v => vSwModEdges m n a v) ++
      ((modPairsLt m).flatMap fun p =>
        dirEdges.zipIdx.flatMap fun ei =>
          eSwModEdges n p.1 p.2 ei.2 ei.1.1 ei.1.2) := by rfl

/-- Degree bound `r := (swModEdges m n dirEdges).length + 3` for the reduced \textsc{BDD}
instance. -/
def bddR (m n : ℕ) (dirEdges : List (ℕ × ℕ)) : ℕ :=
  (swModEdges m n dirEdges).length + 3

theorem bddR_eq (m n : ℕ) (dirEdges : List (ℕ × ℕ)) :
    bddR m n dirEdges = (swModEdges m n dirEdges).length + 3 := by rfl

/-- Required number of deleted switch neighbors for each modulator vertex tag. -/
def modNeed (n E tag : ℕ) : ℕ :=
  if tag == 0 then 1
  else if tag == 1 then n - 1
  else if tag == 2 then 1
  else if tag == 3 then E - 1
  else n - 1

theorem modNeed_eq (n E tag : ℕ) :
    modNeed n E tag =
      if tag == 0 then 1
      else if tag == 1 then n - 1
      else if tag == 2 then 1
      else if tag == 3 then E - 1
      else n - 1 := by rfl

/-- Number of private leaves attached to modulator vertex `modVert tag a b`. -/
def modLeafCount (m n : ℕ) (dirEdges : List (ℕ × ℕ)) (tag a b : ℕ) : ℕ :=
  let swE := swModEdges m n dirEdges
  let r := swE.length + 3
  let mc := modVert tag a b
  r + modNeed n dirEdges.length tag - swE.countP (fun e => e.1 == mc)

theorem modLeafCount_eq (m n : ℕ) (dirEdges : List (ℕ × ℕ)) (tag a b : ℕ) :
    modLeafCount m n dirEdges tag a b =
      bddR m n dirEdges + modNeed n dirEdges.length tag -
        (swModEdges m n dirEdges).countP (fun e => e.1 == modVert tag a b) := by rfl

/-- Private leaf vertices attached to all modulator vertices. -/
def modLeafVerts (m n : ℕ) (dirEdges : List (ℕ × ℕ)) : List ℕ :=
  (modVertSpecs m).flatMap fun s =>
    let mc := modVert s.1 s.2.1 s.2.2
    (List.range (modLeafCount m n dirEdges s.1 s.2.1 s.2.2)).map fun ℓ => tdVid 1 mc ℓ

/-- Edges connecting each modulator vertex to its private leaves. -/
def modLeafEdges (m n : ℕ) (dirEdges : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  (modVertSpecs m).flatMap fun s =>
    let mc := modVert s.1 s.2.1 s.2.2
    (List.range (modLeafCount m n dirEdges s.1 s.2.1 s.2.2)).map fun ℓ => (mc, tdVid 1 mc ℓ)

theorem modLeafVerts_eq (m n : ℕ) (dirEdges : List (ℕ × ℕ)) :
    modLeafVerts m n dirEdges =
      (modVertSpecs m).flatMap fun s =>
        (List.range (modLeafCount m n dirEdges s.1 s.2.1 s.2.2)).map fun ℓ =>
          tdVid 1 (modVert s.1 s.2.1 s.2.2) ℓ := by rfl

theorem modLeafEdges_eq (m n : ℕ) (dirEdges : List (ℕ × ℕ)) :
    modLeafEdges m n dirEdges =
      (modVertSpecs m).flatMap fun s =>
        (List.range (modLeafCount m n dirEdges s.1 s.2.1 s.2.2)).map fun ℓ =>
          (modVert s.1 s.2.1 s.2.2, tdVid 1 (modVert s.1 s.2.1 s.2.2) ℓ) := by rfl

/-- Vertices of a single atomic switch gadget `Switch(W)` with ID `sw` and degree bound `r`. -/
def switchVerts (sw W r : ℕ) : List ℕ :=
  [swHubC sw, swHubC' sw] ++
  ((List.range r).map (swLeafC sw)) ++
  ((List.range r).map (swLeafC' sw)) ++
  ((List.range W).flatMap fun j =>
    [swCenter sw j, swPortP sw j, swPortQ sw j] ++
    ((List.range (r - 1)).map (swLeafU sw j)))

/-- Internal edges of a single atomic switch gadget `Switch(W)` with ID `sw` and degree bound
`r`. -/
def switchEdges (sw W r : ℕ) : List (ℕ × ℕ) :=
  ((List.range r).map fun ℓ => (swHubC sw, swLeafC sw ℓ)) ++
  ((List.range r).map fun ℓ => (swHubC' sw, swLeafC' sw ℓ)) ++
  ((List.range W).flatMap fun j =>
    [(swHubC sw, swPortP sw j), (swHubC' sw, swPortQ sw j),
     (swCenter sw j, swPortP sw j), (swCenter sw j, swPortQ sw j)] ++
    ((List.range (r - 1)).map fun ℓ => (swCenter sw j, swLeafU sw j ℓ)))

theorem switchVerts_eq (sw W r : ℕ) :
    switchVerts sw W r =
      [swHubC sw, swHubC' sw] ++
      ((List.range r).map (swLeafC sw)) ++
      ((List.range r).map (swLeafC' sw)) ++
      ((List.range W).flatMap fun j =>
        [swCenter sw j, swPortP sw j, swPortQ sw j] ++
        ((List.range (r - 1)).map (swLeafU sw j))) := by rfl

theorem switchEdges_eq (sw W r : ℕ) :
    switchEdges sw W r =
      ((List.range r).map fun ℓ => (swHubC sw, swLeafC sw ℓ)) ++
      ((List.range r).map fun ℓ => (swHubC' sw, swLeafC' sw ℓ)) ++
      ((List.range W).flatMap fun j =>
        [(swHubC sw, swPortP sw j), (swHubC' sw, swPortQ sw j),
         (swCenter sw j, swPortP sw j), (swCenter sw j, swPortQ sw j)] ++
        ((List.range (r - 1)).map fun ℓ => (swCenter sw j, swLeafU sw j ℓ))) := by rfl

/-- Raw reduced graph in the non-trivial regime `2 ≤ m ≤ n`, `1 ≤ dirEdges.length`. -/
def cliqueToBDDGraphRaw (m n : ℕ) (dirEdges : List (ℕ × ℕ)) : Graph :=
  let r := bddR m n dirEdges
  let wV := vSwWidth m n
  let wE := eSwWidth n
  let allVVerts := (List.range m).flatMap fun a =>
    (List.range n).flatMap fun v => switchVerts (vSwId a v) wV r
  let allEVerts := (modPairsLt m).flatMap fun p =>
    (List.range dirEdges.length).flatMap fun eIdx => switchVerts (eSwId p.1 p.2 eIdx) wE r
  let allVEdges := (List.range m).flatMap fun a =>
    (List.range n).flatMap fun v => switchEdges (vSwId a v) wV r
  let allEEdges := (modPairsLt m).flatMap fun p =>
    (List.range dirEdges.length).flatMap fun eIdx => switchEdges (eSwId p.1 p.2 eIdx) wE r
  { vertices := modVerts m ++ modLeafVerts m n dirEdges ++ allVVerts ++ allEVerts
    edges := swModEdges m n dirEdges ++ modLeafEdges m n dirEdges ++ allVEdges ++ allEEdges }

theorem cliqueToBDDGraphRaw_eq (m n : ℕ) (dirEdges : List (ℕ × ℕ)) :
    cliqueToBDDGraphRaw m n dirEdges =
      { vertices :=
          modVerts m ++ modLeafVerts m n dirEdges ++
          ((List.range m).flatMap fun a =>
            (List.range n).flatMap fun v =>
              switchVerts (vSwId a v) (vSwWidth m n) (bddR m n dirEdges)) ++
          ((modPairsLt m).flatMap fun p =>
            (List.range dirEdges.length).flatMap fun eIdx =>
              switchVerts (eSwId p.1 p.2 eIdx) (eSwWidth n) (bddR m n dirEdges))
        edges :=
          swModEdges m n dirEdges ++ modLeafEdges m n dirEdges ++
          ((List.range m).flatMap fun a =>
            (List.range n).flatMap fun v =>
              switchEdges (vSwId a v) (vSwWidth m n) (bddR m n dirEdges)) ++
          ((modPairsLt m).flatMap fun p =>
            (List.range dirEdges.length).flatMap fun eIdx =>
              switchEdges (eSwId p.1 p.2 eIdx) (eSwWidth n) (bddR m n dirEdges)) } := by rfl

/-- Exact zero-slack deletion budget `k'` for the reduced \textsc{BDD} instance. -/
def cliqueToBDDBudget (m n E : ℕ) : ℕ :=
  m * n * (vSwWidth m n + 1) + (modPairsLt m).length * E * (eSwWidth n + 1)

theorem cliqueToBDDBudget_eq (m n E : ℕ) :
    cliqueToBDDBudget m n E =
      m * n * (vSwWidth m n + 1) + (modPairsLt m).length * E * (eSwWidth n + 1) := by rfl

/-- Trivial YES instance of \textsc{BDD} (empty graph, `k = 0`, `r = 0`). -/
def trivYesBDD : BDDInstance :=
  ⟨⟨[], []⟩, 0, 0⟩

/-- Unfolding equation for `trivYesBDD`. -/
theorem trivYesBDD_eq : trivYesBDD = ⟨⟨[], []⟩, 0, 0⟩ := by rfl

/-- Trivial NO instance of \textsc{BDD} (`K_2`, `k = 0`, `r = 0`). -/
def trivNoBDD : BDDInstance :=
  ⟨⟨[0, 1], [(0, 1)]⟩, 0, 0⟩

/-- Unfolding equation for `trivNoBDD`. -/
theorem trivNoBDD_eq : trivNoBDD = ⟨⟨[0, 1], [(0, 1)]⟩, 0, 0⟩ := by rfl

/-- Full polynomial-time parameterized reduction from \textsc{Clique} to \textsc{BDD}. -/
def cliqueToBDD (x : CliqueInstance) : BDDInstance :=
  let n := x.graph.distinctVertices.length
  let dirE := cliqueDirEdges x.graph
  if x.m == 0 then trivYesBDD
  else if x.m == 1 then
    if 1 ≤ n then trivYesBDD else trivNoBDD
  else if n < x.m || dirE.length == 0 then trivNoBDD
  else
    let mCap := min n x.m
    ⟨cliqueToBDDGraphRaw mCap n dirE, cliqueToBDDBudget mCap n dirE.length, bddR mCap n dirE⟩

theorem cliqueToBDD_eq (x : CliqueInstance) :
    cliqueToBDD x =
      let n := x.graph.distinctVertices.length
      let dirE := cliqueDirEdges x.graph
      if x.m == 0 then trivYesBDD
      else if x.m == 1 then
        if 1 ≤ n then trivYesBDD else trivNoBDD
      else if n < x.m || dirE.length == 0 then trivNoBDD
      else
        let mCap := min n x.m
        ⟨cliqueToBDDGraphRaw mCap n dirE, cliqueToBDDBudget mCap n dirE.length,
          bddR mCap n dirE⟩ := by rfl

/-! ### Treedepth upper bound: `graphTD (cliqueToBDD x).graph ≤ 3 * x.m ^ 2 + 4` -/

/-- `ReachesRootIn` is monotone in the depth bound `d`. -/
theorem reachesRootIn_mono {V : Type*} {parent : V → Option V} {d₁ d₂ : ℕ} {v : V}
    (h : ReachesRootIn parent d₁ v) (hle : d₁ ≤ d₂) : ReachesRootIn parent d₂ v := by
  induction d₁ generalizing d₂ v with
  | zero => exact (reachesRootIn_zero_iff.mp h).elim
  | succ k ih =>
    cases d₂ with
    | zero => omega
    | succ d₂' =>
      rw [reachesRootIn_succ_iff] at h ⊢
      rcases h with hnone | ⟨p, hp, hrec⟩
      · exact Or.inl hnone
      · exact Or.inr ⟨p, hp, ih hrec (by omega)⟩

/-- `SimpleGraph.treedepth G ≤ d` whenever `SimpleGraph.HasTreedepthLe G d`. -/
private lemma simpleGraph_treedepth_le_of_hasTreedepthLe {V : Type*} [Finite V] {G : SimpleGraph V}
    {d : ℕ} (h : SimpleGraph.HasTreedepthLe G d) : SimpleGraph.treedepth G ≤ d :=
  SimpleGraph.treedepth_le_iff.mpr h

/-- `treedepth G ≤ d` whenever `HasTreedepthLe G d`. -/
theorem treedepth_le_of_hasTreedepthLe {V : Type*} {G : SimpleGraph V} {d : ℕ}
    (h : Papers.arxiv_2308_00501.HasTreedepthLe G d) :
    Papers.arxiv_2308_00501.treedepth G ≤ d := by
  rw [treedepth_eq]
  exact Nat.sInf_le h

/-- One step of `parent` yields `IsOptionForestAncestor`. -/
theorem isOptionForestAncestor_of_parent {V : Type*} {parent : V → Option V} {u v : V}
    (h : parent v = some u) : IsOptionForestAncestor parent u v :=
  isOptionForestAncestor_iff.mpr (Relation.ReflTransGen.single h)

/-- One step of `parent` yields `IsForestAncestor`. -/
theorem isForestAncestor_of_parent {V : Type*} {parent : V → Option V} {u v : V}
    (h : parent v = some u) : Papers.arxiv_2308_00501.IsForestAncestor parent u v :=
  isOptionForestAncestor_of_parent h

/-- Transitivity of `IsOptionForestAncestor`. -/
theorem isOptionForestAncestor_trans {V : Type*} {parent : V → Option V} {u v w : V}
    (h₁ : IsOptionForestAncestor parent u v) (h₂ : IsOptionForestAncestor parent v w) :
    IsOptionForestAncestor parent u w :=
  isOptionForestAncestor_iff.mpr
    ((isOptionForestAncestor_iff.mp h₁).trans (isOptionForestAncestor_iff.mp h₂))

/-- Transitivity of `IsForestAncestor`. -/
theorem isForestAncestor_trans {V : Type*} {parent : V → Option V} {u v w : V}
    (h₁ : Papers.arxiv_2308_00501.IsForestAncestor parent u v)
    (h₂ : Papers.arxiv_2308_00501.IsForestAncestor parent v w) :
    Papers.arxiv_2308_00501.IsForestAncestor parent u w :=
  isOptionForestAncestor_trans h₁ h₂

/-- Treedepth of `trivYesBDD.graph` is `0`. -/
private theorem graphTD_trivYesBDD : graphTD trivYesBDD.graph ≤ 0 := by
  rw [graphTD_eq]
  refine simpleGraph_treedepth_le_of_hasTreedepthLe ?_
  rw [hasTreedepthLe_iff_option]
  refine ⟨fun _ => none, fun v => ?_, fun u _ => ?_⟩
  · cases v.2
  · cases u.2

/-- Treedepth of `trivNoBDD.graph` is at most `2`. -/
private theorem graphTD_trivNoBDD : graphTD trivNoBDD.graph ≤ 2 := by
  rw [graphTD_eq]
  refine simpleGraph_treedepth_le_of_hasTreedepthLe ?_
  rw [hasTreedepthLe_iff_option]
  let root : { v // v ∈ trivNoBDD.graph.vertices } := ⟨0, by simp [trivNoBDD]⟩
  refine ⟨fun v => if v.1 = 0 then none else some root, fun v => ?_, fun u v hadj => ?_⟩
  · by_cases h0 : v.1 = 0
    · rw [reachesRootIn_succ_iff]; left; simp [h0]
    · rw [reachesRootIn_succ_iff]; right
      refine ⟨root, by simp [h0], ?_⟩
      rw [reachesRootIn_succ_iff]; left; simp [root]
  · by_cases hu : u.1 = 0
    · left
      have hne : v.1 ≠ 0 := by
        intro hv
        have hne' := hadj.ne
        exact hne' (Subtype.ext (hu.trans hv.symm))
      have hu_eq : u = root := Subtype.ext hu
      rw [hu_eq]
      exact isOptionForestAncestor_of_parent (by simp [hne])
    · right
      have hv : v.1 = 0 := by
        have hvmem := v.2
        have humem := u.2
        simp only [trivNoBDD, List.mem_cons, List.not_mem_nil, or_false] at humem hvmem
        have hne := hadj.ne
        rcases humem with h | h <;> rcases hvmem with h' | h'
        · exact (hu h).elim
        · exact (hu h).elim
        · exact h'
        · exact (hne (Subtype.ext (h.trans h'.symm))).elim
      have hv_eq : v = root := Subtype.ext hv
      rw [hv_eq]
      exact isOptionForestAncestor_of_parent (by simp [hu])

/-- Every vertex of `cliqueToBDDGraphRaw m n dirEdges` is either a modulator vertex (`% 10 = 0`),
a modulator leaf (`% 10 = 1`), or a switch vertex (`% 10 ∈ {2..9}`) whose switch hub `swHubC sw`,
`swHubC' sw`, and star center `swCenter sw j` also belong to `vertices`. -/
private lemma mem_switchVerts_hubs {sw W r v : ℕ} (hv : v ∈ switchVerts sw W r) :
    swHubC sw ∈ switchVerts sw W r ∧ swHubC' sw ∈ switchVerts sw W r ∧
    (v % 10 = 2 → v = swHubC sw) ∧
    (v % 10 = 3 → v = swHubC' sw) ∧
    (v % 10 = 4 → (Nat.unpair (v / 10)).1 = sw) ∧
    (v % 10 = 5 → (Nat.unpair (v / 10)).1 = sw) ∧
    (v % 10 = 6 → (Nat.unpair (v / 10)).1 = sw) ∧
    (v % 10 = 7 → ∃ j < W, v = swPortP sw j ∧ swCenter sw j ∈ switchVerts sw W r) ∧
    (v % 10 = 8 → ∃ j < W, v = swPortQ sw j ∧ swCenter sw j ∈ switchVerts sw W r) ∧
    (v % 10 = 9 → ∃ j < W, (Nat.unpair (v / 10)).1 = sw ∧
      (Nat.unpair (Nat.unpair (v / 10)).2).1 = j ∧ swCenter sw j ∈ switchVerts sw W r) := by
  have hC : swHubC sw ∈ switchVerts sw W r := by simp [switchVerts_eq]
  have hC' : swHubC' sw ∈ switchVerts sw W r := by simp [switchVerts_eq]
  have hCen : ∀ j < W, swCenter sw j ∈ switchVerts sw W r := by
    intro j hj
    rw [switchVerts_eq]
    simp only [List.mem_append, List.mem_flatMap, List.mem_range, List.mem_cons]
    right; exact ⟨j, hj, Or.inl (Or.inl rfl)⟩
  have hdiv : ∀ t a b : ℕ, t < 10 → tdVid t a b / 10 = Nat.pair a b := fun t a b ht => by
    rw [tdVid_eq, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt ht, Nat.zero_add]
  rw [switchVerts_eq] at hv
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map,
    List.mem_flatMap, List.mem_range] at hv
  rcases hv with (((rfl | rfl) | ⟨ℓ, _, rfl⟩) | ⟨ℓ, _, rfl⟩) |
    ⟨j, hj, (rfl | rfl | rfl) | ⟨ℓ, _, rfl⟩⟩
  · have hm : swHubC sw % 10 = 2 := by rw [swHubC_eq, tdVid_mod_ten (by omega)]
    exact ⟨hC, hC', fun _ => rfl, fun h => by omega, fun h => by omega, fun h => by omega,
      fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega⟩
  · have hm : swHubC' sw % 10 = 3 := by rw [swHubC'_eq, tdVid_mod_ten (by omega)]
    exact ⟨hC, hC', fun h => by omega, fun _ => rfl, fun h => by omega, fun h => by omega,
      fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega⟩
  · have hm : swLeafC sw ℓ % 10 = 4 := by rw [swLeafC_eq, tdVid_mod_ten (by omega)]
    refine ⟨hC, hC', fun h => by omega, fun h => by omega, ?_, fun h => by omega,
      fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega⟩
    intro _; rw [swLeafC_eq, hdiv 4 _ _ (by omega), Nat.unpair_pair]
  · have hm : swLeafC' sw ℓ % 10 = 5 := by rw [swLeafC'_eq, tdVid_mod_ten (by omega)]
    refine ⟨hC, hC', fun h => by omega, fun h => by omega, fun h => by omega, ?_,
      fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega⟩
    intro _; rw [swLeafC'_eq, hdiv 5 _ _ (by omega), Nat.unpair_pair]
  · have hm : swCenter sw j % 10 = 6 := by rw [swCenter_eq, tdVid_mod_ten (by omega)]
    refine ⟨hC, hC', fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega,
      ?_, fun h => by omega, fun h => by omega, fun h => by omega⟩
    intro _; rw [swCenter_eq, hdiv 6 _ _ (by omega), Nat.unpair_pair]
  · have hm : swPortP sw j % 10 = 7 := by rw [swPortP_eq, tdVid_mod_ten (by omega)]
    exact ⟨hC, hC', fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega,
      fun h => by omega, fun _ => ⟨j, hj, rfl, hCen j hj⟩, fun h => by omega, fun h => by omega⟩
  · have hm : swPortQ sw j % 10 = 8 := by rw [swPortQ_eq, tdVid_mod_ten (by omega)]
    exact ⟨hC, hC', fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega,
      fun h => by omega, fun h => by omega, fun _ => ⟨j, hj, rfl, hCen j hj⟩, fun h => by omega⟩
  · have hm : swLeafU sw j ℓ % 10 = 9 := by rw [swLeafU_eq, tdVid_mod_ten (by omega)]
    refine ⟨hC, hC', fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega,
      fun h => by omega, fun h => by omega, fun h => by omega, ?_⟩
    intro _
    exact ⟨j, hj, by rw [swLeafU_eq, hdiv 9 _ _ (by omega), Nat.unpair_pair],
      by rw [swLeafU_eq, hdiv 9 _ _ (by omega), Nat.unpair_pair, Nat.unpair_pair], hCen j hj⟩

/-- `modVertSpecs m` has no duplicate entries. -/
theorem nodup_modVertSpecs (m : ℕ) : (modVertSpecs m).Nodup := by
  rw [modVertSpecs_eq, List.nodup_append]
  refine ⟨?_, ?_, ?_⟩
  · rw [List.nodup_flatMap]
    refine ⟨fun a _ => by simp, ?_⟩
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij x hx₁ hx₂
    simp only [List.getElem_range, List.mem_cons, List.not_mem_nil, or_false] at hx₁ hx₂
    rcases hx₁ with rfl | rfl <;> rcases hx₂ with h | h <;>
      simp only [Prod.mk.injEq] at h <;> omega
  · rw [List.nodup_flatMap]
    refine ⟨fun p _ => by simp, ?_⟩
    have hnd := nodup_modPairsLt m
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij x hx₁ hx₂
    have hne : (modPairsLt m)[i] ≠ (modPairsLt m)[j] := fun heq =>
      Nat.ne_of_lt hij ((List.Nodup.getElem_inj_iff hnd).mp heq)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx₁ hx₂
    rcases hx₁ with h1 | h1 | h1 | h1 | h1 | h1 <;>
      rcases hx₂ with h2 | h2 | h2 | h2 | h2 | h2
    all_goals
      rw [h1] at h2
      simp only [Prod.mk.injEq] at h2
      exact hne (Prod.ext h2.2.1 h2.2.2)
  · intro x hx₁ y hy₂ heq
    subst heq
    simp only [List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hx₁ hy₂
    rcases hx₁ with ⟨_, _, h1 | h1⟩ <;>
      rcases hy₂ with ⟨_, _, h2 | h2 | h2 | h2 | h2 | h2⟩
    all_goals
      rw [h1] at h2
      simp only [Prod.mk.injEq] at h2
      omega

/-- `modVerts m` has no duplicates. -/
theorem nodup_modVerts (m : ℕ) : (modVerts m).Nodup := by
  rw [modVerts_eq]
  refine (nodup_modVertSpecs m).map ?_
  intro s₁ s₂ h
  have h' := modVert_eq_iff.mp h
  exact Prod.ext h'.1 (Prod.ext h'.2.1 h'.2.2)

/-- Every vertex of `cliqueToBDDGraphRaw m n dirEdges` with `v % 10 = 0` belongs to `modVerts m`,
and every switch vertex (`v % 10 ∈ {2..9}`) has its switch hubs and star center in `vertices`. -/
private lemma cliqueToBDDGraphRaw_vert_info (m n : ℕ) (dirEdges : List (ℕ × ℕ)) {v : ℕ}
    (hv : v ∈ (cliqueToBDDGraphRaw m n dirEdges).vertices) :
    (v % 10 = 0 → v ∈ modVerts m) ∧
    (v % 10 = 3 → swHubC (Nat.unpair (v / 10)).1 ∈ (cliqueToBDDGraphRaw m n dirEdges).vertices) ∧
    (v % 10 = 4 → swHubC (Nat.unpair (v / 10)).1 ∈ (cliqueToBDDGraphRaw m n dirEdges).vertices) ∧
    (v % 10 = 5 → swHubC' (Nat.unpair (v / 10)).1 ∈ (cliqueToBDDGraphRaw m n dirEdges).vertices) ∧
    (v % 10 = 6 → swHubC' (Nat.unpair (v / 10)).1 ∈ (cliqueToBDDGraphRaw m n dirEdges).vertices) ∧
    (v % 10 = 7 →
      swCenter (Nat.unpair (v / 10)).1 (Nat.unpair (v / 10)).2 ∈
        (cliqueToBDDGraphRaw m n dirEdges).vertices) ∧
    (v % 10 = 8 →
      swCenter (Nat.unpair (v / 10)).1 (Nat.unpair (v / 10)).2 ∈
        (cliqueToBDDGraphRaw m n dirEdges).vertices) ∧
    (v % 10 = 9 →
      swCenter (Nat.unpair (v / 10)).1 (Nat.unpair (Nat.unpair (v / 10)).2).1 ∈
        (cliqueToBDDGraphRaw m n dirEdges).vertices) := by
  have hdiv : ∀ t a b : ℕ, t < 10 → tdVid t a b / 10 = Nat.pair a b := fun t a b ht => by
    rw [tdVid_eq, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt ht, Nat.zero_add]
  have hSwMem : ∀ {sw W : ℕ},
      (∀ u ∈ switchVerts sw W (bddR m n dirEdges),
        u ∈ (cliqueToBDDGraphRaw m n dirEdges).vertices) →
      v ∈ switchVerts sw W (bddR m n dirEdges) →
      (v % 10 = 0 → v ∈ modVerts m) ∧
      (v % 10 = 3 → swHubC (Nat.unpair (v / 10)).1 ∈ (cliqueToBDDGraphRaw m n dirEdges).vertices) ∧
      (v % 10 = 4 → swHubC (Nat.unpair (v / 10)).1 ∈ (cliqueToBDDGraphRaw m n dirEdges).vertices) ∧
      (v % 10 = 5 → swHubC' (Nat.unpair (v / 10)).1 ∈ (cliqueToBDDGraphRaw m n dirEdges).vertices) ∧
      (v % 10 = 6 → swHubC' (Nat.unpair (v / 10)).1 ∈ (cliqueToBDDGraphRaw m n dirEdges).vertices) ∧
      (v % 10 = 7 →
        swCenter (Nat.unpair (v / 10)).1 (Nat.unpair (v / 10)).2 ∈
          (cliqueToBDDGraphRaw m n dirEdges).vertices) ∧
      (v % 10 = 8 →
        swCenter (Nat.unpair (v / 10)).1 (Nat.unpair (v / 10)).2 ∈
          (cliqueToBDDGraphRaw m n dirEdges).vertices) ∧
      (v % 10 = 9 →
        swCenter (Nat.unpair (v / 10)).1 (Nat.unpair (Nat.unpair (v / 10)).2).1 ∈
          (cliqueToBDDGraphRaw m n dirEdges).vertices) := by
    intro sw W hSub hvs
    obtain ⟨hC, hC', _, h3, h4, h5, h6, h7, h8, h9⟩ := mem_switchVerts_hubs hvs
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro hm0
      rw [switchVerts_eq] at hvs
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map,
        List.mem_flatMap, List.mem_range] at hvs
      rcases hvs with (((rfl | rfl) | ⟨ℓ, _, rfl⟩) | ⟨ℓ, _, rfl⟩) |
        ⟨j, _, (rfl | rfl | rfl) | ⟨ℓ, _, rfl⟩⟩
      all_goals
        simp only [swHubC_eq, swHubC'_eq, swLeafC_eq, swLeafC'_eq, swCenter_eq, swPortP_eq,
          swPortQ_eq, swLeafU_eq] at hm0
        rw [tdVid_mod_ten (by omega)] at hm0
        omega
    · intro hm3
      have hv_eq := h3 hm3
      rw [hv_eq, swHubC'_eq, hdiv 3 sw 0 (by omega), Nat.unpair_pair]
      exact hSub _ hC
    · intro hm4; rw [h4 hm4]; exact hSub _ hC
    · intro hm5; rw [h5 hm5]; exact hSub _ hC'
    · intro hm6; rw [h6 hm6]; exact hSub _ hC'
    · intro hm7
      obtain ⟨j, _, rfl, hcen⟩ := h7 hm7
      rw [swPortP_eq, hdiv 7 sw j (by omega), Nat.unpair_pair]
      exact hSub _ hcen
    · intro hm8
      obtain ⟨j, _, rfl, hcen⟩ := h8 hm8
      rw [swPortQ_eq, hdiv 8 sw j (by omega), Nat.unpair_pair]
      exact hSub _ hcen
    · intro hm9
      obtain ⟨j, _, h1, h2, hcen⟩ := h9 hm9
      rw [h1, h2]
      exact hSub _ hcen
  rw [cliqueToBDDGraphRaw_eq] at hv
  simp only [List.mem_append] at hv
  rcases hv with ((hM | hML) | hV) | hE
  · have h0 : v % 10 = 0 := by
      rw [modVerts_eq, List.mem_map] at hM
      obtain ⟨s, _, rfl⟩ := hM
      rw [modVert_eq, tdVid_mod_ten (by omega)]
    exact ⟨fun _ => hM, fun h => by omega, fun h => by omega, fun h => by omega,
      fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega⟩
  · have h1 : v % 10 = 1 := by
      rw [modLeafVerts_eq, List.mem_flatMap] at hML
      obtain ⟨s, _, hmem⟩ := hML
      rw [List.mem_map] at hmem
      obtain ⟨ℓ, _, rfl⟩ := hmem
      rw [tdVid_mod_ten (by omega)]
    exact ⟨fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega,
      fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega⟩
  · rw [List.mem_flatMap] at hV
    obtain ⟨a, ha, hv'⟩ := hV
    rw [List.mem_flatMap] at hv'
    obtain ⟨w, hw, hvs⟩ := hv'
    refine hSwMem (fun u hu => ?_) hvs
    rw [cliqueToBDDGraphRaw_eq]
    simp only [List.mem_append]
    left; right
    exact List.mem_flatMap.mpr ⟨a, ha, List.mem_flatMap.mpr ⟨w, hw, hu⟩⟩
  · rw [List.mem_flatMap] at hE
    obtain ⟨p, hp, he'⟩ := hE
    rw [List.mem_flatMap] at he'
    obtain ⟨eIdx, heIdx, hvs⟩ := he'
    refine hSwMem (fun u hu => ?_) hvs
    rw [cliqueToBDDGraphRaw_eq]
    simp only [List.mem_append]
    right
    exact List.mem_flatMap.mpr ⟨p, hp, List.mem_flatMap.mpr ⟨eIdx, heIdx, hu⟩⟩

/-- Every raw graph in the non-trivial regime `2 ≤ m` has treedepth at most `3 * m ^ 2 + 4`. -/
theorem graphTD_cliqueToBDDGraphRaw_le (m n : ℕ) (dirEdges : List (ℕ × ℕ)) (hm : 2 ≤ m) :
    graphTD (cliqueToBDDGraphRaw m n dirEdges) ≤ 3 * m ^ 2 + 4 := by
  classical
  set H := cliqueToBDDGraphRaw m n dirEdges
  set M := modVerts m
  have hM_sub : ∀ u ∈ M, u ∈ H.vertices := by
    intro u hu
    rw [show H = cliqueToBDDGraphRaw m n dirEdges from rfl, cliqueToBDDGraphRaw_eq]
    simp only [List.mem_append]
    left; left; left; exact hu
  have hM_pos : 0 < M.length := by
    have hmem : modVert 0 0 0 ∈ M := by
      rw [show M = modVerts m from rfl, modVerts_eq, List.mem_map]
      refine ⟨(0, 0, 0), ?_, rfl⟩
      rw [modVertSpecs_eq, List.mem_append]
      left
      exact List.mem_flatMap.mpr ⟨0, List.mem_range.mpr (by omega), by simp⟩
    exact List.length_pos_of_mem hmem
  have hM_le : M.length ≤ 3 * m ^ 2 := length_modVerts_le m
  let mVert : ∀ k, k < M.length → { u // u ∈ H.vertices } := fun k hk =>
    ⟨M[k], hM_sub _ (List.getElem_mem hk)⟩
  let mBot : { u // u ∈ H.vertices } := mVert (M.length - 1) (by omega)
  have hdiv : ∀ t a b : ℕ, t < 10 → tdVid t a b / 10 = Nat.pair a b := fun t a b ht => by
    rw [tdVid_eq, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt ht, Nat.zero_add]
  -- Explicit treedepth forest `parent` of depth `M.length + 4`:
  -- `mVert 0 ← ... ← mBot ← {modLeaves, swHubC} ← {swLeafC, swHubC'} ←`
  -- `{swLeafC', swCenter} ← {swPortP, swPortQ, swLeafU}`
  let parent : { u // u ∈ H.vertices } → Option { u // u ∈ H.vertices } := fun v =>
    let r := v.1 % 10
    if hr0 : r = 0 then
      let idx := M.idxOf v.1
      if hidx : 0 < idx ∧ idx < M.length then some (mVert (idx - 1) (by omega))
      else none
    else if hr12 : r = 1 ∨ r = 2 then some mBot
    else if hr34 : r = 3 ∨ r = 4 then
      let sw := (Nat.unpair (v.1 / 10)).1
      if hC : swHubC sw ∈ H.vertices then some ⟨swHubC sw, hC⟩ else some mBot
    else if hr56 : r = 5 ∨ r = 6 then
      let sw := (Nat.unpair (v.1 / 10)).1
      if hC' : swHubC' sw ∈ H.vertices then some ⟨swHubC' sw, hC'⟩ else some mBot
    else if hr78 : r = 7 ∨ r = 8 then
      let sw := (Nat.unpair (v.1 / 10)).1
      let j := (Nat.unpair (v.1 / 10)).2
      if hU : swCenter sw j ∈ H.vertices then some ⟨swCenter sw j, hU⟩ else some mBot
    else
      let sw := (Nat.unpair (v.1 / 10)).1
      let j := (Nat.unpair (Nat.unpair (v.1 / 10)).2).1
      if hU : swCenter sw j ∈ H.vertices then some ⟨swCenter sw j, hU⟩ else some mBot
  -- Helper: modulator vertex parent equation
  have hpar_mod : ∀ (k : ℕ) (hk : k < M.length),
      parent (mVert k hk) = if hk0 : 0 < k then some (mVert (k - 1) (by omega)) else none := by
    intro k hk
    have h0 : (mVert k hk).1 % 10 = 0 := by
      have hm : M[k] ∈ modVerts m := List.getElem_mem hk
      rw [modVerts_eq, List.mem_map] at hm
      obtain ⟨s, _, hs⟩ := hm
      change M[k] % 10 = 0
      rw [← hs, modVert_eq, tdVid_mod_ten (by omega)]
    have hidx : M.idxOf (mVert k hk).1 = k := by
      have hlt : M.idxOf M[k] < M.length := List.idxOf_lt_length_iff.mpr (List.getElem_mem hk)
      exact (List.Nodup.getElem_inj_iff (nodup_modVerts m)).mp (List.getElem_idxOf hlt)
    dsimp only [parent]
    simp only [h0, ↓reduceDIte, hidx]
    by_cases hk0 : 0 < k
    · simp [hk0, hk]
    · simp [hk0]
  have hreach_mod : ∀ (k : ℕ) (hk : k < M.length),
      ReachesRootIn parent (k + 1) (mVert k hk) := by
    intro k
    induction k with
    | zero =>
      intro hk
      rw [reachesRootIn_succ_iff]
      left
      rw [hpar_mod 0 hk]
      simp
    | succ k ih =>
      intro hk
      rw [reachesRootIn_succ_iff]
      right
      refine ⟨mVert k (by omega), ?_, ih (by omega)⟩
      rw [hpar_mod (k + 1) hk]
      simp
  have hreach_mBot : ReachesRootIn parent M.length mBot := by
    have h := hreach_mod (M.length - 1) (by omega)
    have heq : M.length - 1 + 1 = M.length := by omega
    rwa [heq] at h
  have hanc_mod : ∀ (k₁ k₂ : ℕ) (hk₁ : k₁ < M.length) (hk₂ : k₂ < M.length),
      k₁ ≤ k₂ → IsOptionForestAncestor parent (mVert k₁ hk₁) (mVert k₂ hk₂) := by
    intro k₁ k₂ hk₁ hk₂ hle
    induction k₂ with
    | zero =>
      have hk10 : k₁ = 0 := by omega
      subst hk10
      exact isOptionForestAncestor_iff.mpr Relation.ReflTransGen.refl
    | succ k₂ ih =>
      by_cases heq : k₁ = k₂ + 1
      · subst heq; exact isOptionForestAncestor_iff.mpr Relation.ReflTransGen.refl
      · have hstep : parent (mVert (k₂ + 1) hk₂) = some (mVert k₂ (by omega)) := by
          rw [hpar_mod (k₂ + 1) hk₂]; simp
        exact isOptionForestAncestor_trans (ih (by omega) (by omega))
          (isOptionForestAncestor_of_parent hstep)
  have hanc_to_mBot : ∀ v : { u // u ∈ H.vertices }, v.1 ∈ M →
      IsOptionForestAncestor parent v mBot := by
    intro v hvM
    have hlt : M.idxOf v.1 < M.length := List.idxOf_lt_length_iff.mpr hvM
    have heq : v = mVert (M.idxOf v.1) hlt := Subtype.ext (List.getElem_idxOf hlt).symm
    rw [heq]
    exact hanc_mod (M.idxOf v.1) (M.length - 1) hlt (by omega) (by omega)
  -- Helper: parent of switch vertices
  have hpar_hubC : ∀ (sw : ℕ) (hC : swHubC sw ∈ H.vertices),
      parent ⟨swHubC sw, hC⟩ = some mBot := by
    intro sw hC
    have h2 : swHubC sw % 10 = 2 := by rw [swHubC_eq, tdVid_mod_ten (by omega)]
    dsimp only [parent]; simp [h2]
  have hpar_hubC' : ∀ (sw : ℕ) (hC' : swHubC' sw ∈ H.vertices) (hC : swHubC sw ∈ H.vertices),
      parent ⟨swHubC' sw, hC'⟩ = some ⟨swHubC sw, hC⟩ := by
    intro sw hC' hC
    have h3 : swHubC' sw % 10 = 3 := by rw [swHubC'_eq, tdVid_mod_ten (by omega)]
    have hsw : (Nat.unpair (swHubC' sw / 10)).1 = sw := by
      rw [swHubC'_eq, hdiv 3 sw 0 (by omega), Nat.unpair_pair]
    dsimp only [parent]; simp [h3, hsw, hC]
  have hpar_leafC : ∀ (sw ℓ : ℕ) (hL : swLeafC sw ℓ ∈ H.vertices) (hC : swHubC sw ∈ H.vertices),
      parent ⟨swLeafC sw ℓ, hL⟩ = some ⟨swHubC sw, hC⟩ := by
    intro sw ℓ hL hC
    have h4 : swLeafC sw ℓ % 10 = 4 := by rw [swLeafC_eq, tdVid_mod_ten (by omega)]
    have hsw : (Nat.unpair (swLeafC sw ℓ / 10)).1 = sw := by
      rw [swLeafC_eq, hdiv 4 sw ℓ (by omega), Nat.unpair_pair]
    dsimp only [parent]; simp [h4, hsw, hC]
  have hpar_leafC' : ∀ (sw ℓ : ℕ) (hL : swLeafC' sw ℓ ∈ H.vertices) (hC' : swHubC' sw ∈ H.vertices),
      parent ⟨swLeafC' sw ℓ, hL⟩ = some ⟨swHubC' sw, hC'⟩ := by
    intro sw ℓ hL hC'
    have h5 : swLeafC' sw ℓ % 10 = 5 := by rw [swLeafC'_eq, tdVid_mod_ten (by omega)]
    have hsw : (Nat.unpair (swLeafC' sw ℓ / 10)).1 = sw := by
      rw [swLeafC'_eq, hdiv 5 sw ℓ (by omega), Nat.unpair_pair]
    dsimp only [parent]; simp [h5, hsw, hC']
  have hpar_cen : ∀ (sw j : ℕ) (hU : swCenter sw j ∈ H.vertices) (hC' : swHubC' sw ∈ H.vertices),
      parent ⟨swCenter sw j, hU⟩ = some ⟨swHubC' sw, hC'⟩ := by
    intro sw j hU hC'
    have h6 : swCenter sw j % 10 = 6 := by rw [swCenter_eq, tdVid_mod_ten (by omega)]
    have hsw : (Nat.unpair (swCenter sw j / 10)).1 = sw := by
      rw [swCenter_eq, hdiv 6 sw j (by omega), Nat.unpair_pair]
    dsimp only [parent]; simp [h6, hsw, hC']
  have hpar_portP : ∀ (sw j : ℕ) (hP : swPortP sw j ∈ H.vertices) (hU : swCenter sw j ∈ H.vertices),
      parent ⟨swPortP sw j, hP⟩ = some ⟨swCenter sw j, hU⟩ := by
    intro sw j hP hU
    have h7 : swPortP sw j % 10 = 7 := by rw [swPortP_eq, tdVid_mod_ten (by omega)]
    have hsw : (Nat.unpair (swPortP sw j / 10)).1 = sw := by
      rw [swPortP_eq, hdiv 7 sw j (by omega), Nat.unpair_pair]
    have hj : (Nat.unpair (swPortP sw j / 10)).2 = j := by
      rw [swPortP_eq, hdiv 7 sw j (by omega), Nat.unpair_pair]
    dsimp only [parent]; simp [h7, hsw, hj, hU]
  have hpar_portQ : ∀ (sw j : ℕ) (hQ : swPortQ sw j ∈ H.vertices) (hU : swCenter sw j ∈ H.vertices),
      parent ⟨swPortQ sw j, hQ⟩ = some ⟨swCenter sw j, hU⟩ := by
    intro sw j hQ hU
    have h8 : swPortQ sw j % 10 = 8 := by rw [swPortQ_eq, tdVid_mod_ten (by omega)]
    have hsw : (Nat.unpair (swPortQ sw j / 10)).1 = sw := by
      rw [swPortQ_eq, hdiv 8 sw j (by omega), Nat.unpair_pair]
    have hj : (Nat.unpair (swPortQ sw j / 10)).2 = j := by
      rw [swPortQ_eq, hdiv 8 sw j (by omega), Nat.unpair_pair]
    dsimp only [parent]; simp [h8, hsw, hj, hU]
  have hpar_leafU : ∀ (sw j ℓ : ℕ) (hL : swLeafU sw j ℓ ∈ H.vertices)
      (hU : swCenter sw j ∈ H.vertices),
      parent ⟨swLeafU sw j ℓ, hL⟩ = some ⟨swCenter sw j, hU⟩ := by
    intro sw j ℓ hL hU
    have h9 : swLeafU sw j ℓ % 10 = 9 := by rw [swLeafU_eq, tdVid_mod_ten (by omega)]
    have hsw : (Nat.unpair (swLeafU sw j ℓ / 10)).1 = sw := by
      rw [swLeafU_eq, hdiv 9 sw (Nat.pair j ℓ) (by omega), Nat.unpair_pair]
    have hj : (Nat.unpair (Nat.unpair (swLeafU sw j ℓ / 10)).2).1 = j := by
      rw [swLeafU_eq, hdiv 9 sw (Nat.pair j ℓ) (by omega), Nat.unpair_pair, Nat.unpair_pair]
    dsimp only [parent]; simp [h9, hsw, hj, hU]
  have hreach_hubC : ∀ (sw : ℕ) (hC : swHubC sw ∈ H.vertices),
      ReachesRootIn parent (M.length + 1) ⟨swHubC sw, hC⟩ := by
    intro sw hC
    rw [reachesRootIn_succ_iff]
    exact Or.inr ⟨mBot, hpar_hubC sw hC, hreach_mBot⟩
  have hreach_hubC' : ∀ (sw : ℕ) (hC' : swHubC' sw ∈ H.vertices),
      ReachesRootIn parent (M.length + 2) ⟨swHubC' sw, hC'⟩ := by
    intro sw hC'
    have hinfo := cliqueToBDDGraphRaw_vert_info m n dirEdges hC'
    have h3 : swHubC' sw % 10 = 3 := by rw [swHubC'_eq, tdVid_mod_ten (by omega)]
    have hC : swHubC sw ∈ H.vertices := by
      have h := hinfo.2.1 h3
      rwa [swHubC'_eq, hdiv 3 sw 0 (by omega), Nat.unpair_pair] at h
    rw [reachesRootIn_succ_iff]
    exact Or.inr ⟨⟨swHubC sw, hC⟩, hpar_hubC' sw hC' hC, hreach_hubC sw hC⟩
  have hreach_cen : ∀ (sw j : ℕ) (hU : swCenter sw j ∈ H.vertices),
      ReachesRootIn parent (M.length + 3) ⟨swCenter sw j, hU⟩ := by
    intro sw j hU
    have hinfo := cliqueToBDDGraphRaw_vert_info m n dirEdges hU
    have h6 : swCenter sw j % 10 = 6 := by rw [swCenter_eq, tdVid_mod_ten (by omega)]
    have hC' : swHubC' sw ∈ H.vertices := by
      have h := hinfo.2.2.2.2.1 h6
      rwa [swCenter_eq, hdiv 6 sw j (by omega), Nat.unpair_pair] at h
    rw [reachesRootIn_succ_iff]
    exact Or.inr ⟨⟨swHubC' sw, hC'⟩, hpar_cen sw j hU hC', hreach_hubC' sw hC'⟩
  -- Build `SimpleGraph.HasTreedepthLe H.induced (M.length + 4)`
  have htd : SimpleGraph.HasTreedepthLe H.induced (M.length + 4) := by
    rw [hasTreedepthLe_iff_option]
    refine ⟨parent, fun v => ?_, fun u v hadj => ?_⟩
    · -- Depth check: every vertex reaches a root in at most `M.length + 4` steps
      have hinfo := cliqueToBDDGraphRaw_vert_info m n dirEdges v.2
      by_cases h0 : v.1 % 10 = 0
      · have hvM : v.1 ∈ M := hinfo.1 h0
        have hlt : M.idxOf v.1 < M.length := List.idxOf_lt_length_iff.mpr hvM
        have heq : v = mVert (M.idxOf v.1) hlt := Subtype.ext (List.getElem_idxOf hlt).symm
        rw [heq]
        exact reachesRootIn_mono (hreach_mod _ hlt) (by omega)
      · by_cases h12 : v.1 % 10 = 1 ∨ v.1 % 10 = 2
        · refine reachesRootIn_mono ?_ (by omega : M.length + 1 ≤ M.length + 4)
          rw [reachesRootIn_succ_iff]
          refine Or.inr ⟨mBot, ?_, hreach_mBot⟩
          dsimp only [parent]; simp [h0, h12]
        · by_cases h34 : v.1 % 10 = 3 ∨ v.1 % 10 = 4
          · set sw := (Nat.unpair (v.1 / 10)).1
            have hC : swHubC sw ∈ H.vertices := by
              rcases h34 with h3 | h4
              · exact hinfo.2.1 h3
              · exact hinfo.2.2.1 h4
            refine reachesRootIn_mono ?_ (by omega : M.length + 2 ≤ M.length + 4)
            rw [reachesRootIn_succ_iff]
            refine Or.inr ⟨⟨swHubC sw, hC⟩, ?_, hreach_hubC sw hC⟩
            dsimp only [parent]; simp [h0, h12, h34, sw, hC]
          · by_cases h56 : v.1 % 10 = 5 ∨ v.1 % 10 = 6
            · set sw := (Nat.unpair (v.1 / 10)).1
              have hC' : swHubC' sw ∈ H.vertices := by
                rcases h56 with h5 | h6
                · exact hinfo.2.2.2.1 h5
                · exact hinfo.2.2.2.2.1 h6
              refine reachesRootIn_mono ?_ (by omega : M.length + 3 ≤ M.length + 4)
              rw [reachesRootIn_succ_iff]
              refine Or.inr ⟨⟨swHubC' sw, hC'⟩, ?_, hreach_hubC' sw hC'⟩
              dsimp only [parent]; simp [h0, h12, h34, h56, sw, hC']
            · by_cases h78 : v.1 % 10 = 7 ∨ v.1 % 10 = 8
              · set sw := (Nat.unpair (v.1 / 10)).1
                set j := (Nat.unpair (v.1 / 10)).2
                have hU : swCenter sw j ∈ H.vertices := by
                  rcases h78 with h7 | h8
                  · exact hinfo.2.2.2.2.2.1 h7
                  · exact hinfo.2.2.2.2.2.2.1 h8
                rw [reachesRootIn_succ_iff]
                refine Or.inr ⟨⟨swCenter sw j, hU⟩, ?_, hreach_cen sw j hU⟩
                dsimp only [parent]; simp [h0, h12, h34, h56, h78, sw, j, hU]
              · have h9 : v.1 % 10 = 9 := by
                  have := Nat.mod_lt v.1 (by omega : 0 < 10); omega
                set sw := (Nat.unpair (v.1 / 10)).1
                set j := (Nat.unpair (Nat.unpair (v.1 / 10)).2).1
                have hU : swCenter sw j ∈ H.vertices := hinfo.2.2.2.2.2.2.2 h9
                rw [reachesRootIn_succ_iff]
                refine Or.inr ⟨⟨swCenter sw j, hU⟩, ?_, hreach_cen sw j hU⟩
                dsimp only [parent]; simp [h0, h12, h34, h56, h78, sw, j, hU]
    · -- Ancestor-descendant check for every edge `(u, v)`
      have hdir : ∀ a b : { w // w ∈ H.vertices }, (a.1, b.1) ∈ H.edges →
          IsOptionForestAncestor parent a b := by
        intro a b hab
        have hAncM : a.1 % 10 = 0 → b.1 % 10 ≠ 0 → IsOptionForestAncestor parent a b := by
          intro ha0 hbne
          have haM : a.1 ∈ M := (cliqueToBDDGraphRaw_vert_info m n dirEdges a.2).1 ha0
          have h1 := hanc_to_mBot a haM
          have hb_anc : IsOptionForestAncestor parent mBot b := by
            have hinfo := cliqueToBDDGraphRaw_vert_info m n dirEdges b.2
            by_cases h12 : b.1 % 10 = 1 ∨ b.1 % 10 = 2
            · refine isOptionForestAncestor_of_parent ?_
              dsimp only [parent]; simp [hbne, h12]
            · by_cases h34 : b.1 % 10 = 3 ∨ b.1 % 10 = 4
              · set sw := (Nat.unpair (b.1 / 10)).1
                have hC : swHubC sw ∈ H.vertices := by
                  rcases h34 with h3 | h4
                  · exact hinfo.2.1 h3
                  · exact hinfo.2.2.1 h4
                have hp1 : parent b = some ⟨swHubC sw, hC⟩ := by
                  dsimp only [parent]; simp [hbne, h12, h34, sw, hC]
                exact isOptionForestAncestor_trans
                  (isOptionForestAncestor_of_parent (hpar_hubC sw hC))
                  (isOptionForestAncestor_of_parent hp1)
              · by_cases h56 : b.1 % 10 = 5 ∨ b.1 % 10 = 6
                · set sw := (Nat.unpair (b.1 / 10)).1
                  have hC' : swHubC' sw ∈ H.vertices := by
                    rcases h56 with h5 | h6
                    · exact hinfo.2.2.2.1 h5
                    · exact hinfo.2.2.2.2.1 h6
                  have hC : swHubC sw ∈ H.vertices := by
                    have h := (cliqueToBDDGraphRaw_vert_info m n dirEdges hC').2.1
                      (by rw [swHubC'_eq, tdVid_mod_ten (by omega)])
                    rwa [swHubC'_eq, hdiv 3 sw 0 (by omega), Nat.unpair_pair] at h
                  have hp1 : parent b = some ⟨swHubC' sw, hC'⟩ := by
                    dsimp only [parent]; simp [hbne, h12, h34, h56, sw, hC']
                  exact isOptionForestAncestor_trans
                    (isOptionForestAncestor_trans
                      (isOptionForestAncestor_of_parent (hpar_hubC sw hC))
                      (isOptionForestAncestor_of_parent (hpar_hubC' sw hC' hC)))
                    (isOptionForestAncestor_of_parent hp1)
                · by_cases h78 : b.1 % 10 = 7 ∨ b.1 % 10 = 8
                  · set sw := (Nat.unpair (b.1 / 10)).1
                    set j := (Nat.unpair (b.1 / 10)).2
                    have hU : swCenter sw j ∈ H.vertices := by
                      rcases h78 with h7 | h8
                      · exact hinfo.2.2.2.2.2.1 h7
                      · exact hinfo.2.2.2.2.2.2.1 h8
                    have hC' : swHubC' sw ∈ H.vertices := by
                      have h := (cliqueToBDDGraphRaw_vert_info m n dirEdges hU).2.2.2.2.1
                        (by rw [swCenter_eq, tdVid_mod_ten (by omega)])
                      rwa [swCenter_eq, hdiv 6 sw j (by omega), Nat.unpair_pair] at h
                    have hC : swHubC sw ∈ H.vertices := by
                      have h := (cliqueToBDDGraphRaw_vert_info m n dirEdges hC').2.1
                        (by rw [swHubC'_eq, tdVid_mod_ten (by omega)])
                      rwa [swHubC'_eq, hdiv 3 sw 0 (by omega), Nat.unpair_pair] at h
                    have hp1 : parent b = some ⟨swCenter sw j, hU⟩ := by
                      dsimp only [parent]; simp [hbne, h12, h34, h56, h78, sw, j, hU]
                    exact isOptionForestAncestor_trans
                      (isOptionForestAncestor_trans
                        (isOptionForestAncestor_trans
                      (isOptionForestAncestor_of_parent (hpar_hubC sw hC))
                          (isOptionForestAncestor_of_parent (hpar_hubC' sw hC' hC)))
                        (isOptionForestAncestor_of_parent (hpar_cen sw j hU hC')))
                      (isOptionForestAncestor_of_parent hp1)
                  · have h9 : b.1 % 10 = 9 := by
                      have := Nat.mod_lt b.1 (by omega : 0 < 10); omega
                    set sw := (Nat.unpair (b.1 / 10)).1
                    set j := (Nat.unpair (Nat.unpair (b.1 / 10)).2).1
                    have hU : swCenter sw j ∈ H.vertices := hinfo.2.2.2.2.2.2.2 h9
                    have hC' : swHubC' sw ∈ H.vertices := by
                      have h := (cliqueToBDDGraphRaw_vert_info m n dirEdges hU).2.2.2.2.1
                        (by rw [swCenter_eq, tdVid_mod_ten (by omega)])
                      rwa [swCenter_eq, hdiv 6 sw j (by omega), Nat.unpair_pair] at h
                    have hC : swHubC sw ∈ H.vertices := by
                      have h := (cliqueToBDDGraphRaw_vert_info m n dirEdges hC').2.1
                        (by rw [swHubC'_eq, tdVid_mod_ten (by omega)])
                      rwa [swHubC'_eq, hdiv 3 sw 0 (by omega), Nat.unpair_pair] at h
                    have hp1 : parent b = some ⟨swCenter sw j, hU⟩ := by
                      dsimp only [parent]; simp [hbne, h12, h34, h56, h78, sw, j, hU]
                    exact isOptionForestAncestor_trans
                      (isOptionForestAncestor_trans
                        (isOptionForestAncestor_trans
                      (isOptionForestAncestor_of_parent (hpar_hubC sw hC))
                          (isOptionForestAncestor_of_parent (hpar_hubC' sw hC' hC)))
                        (isOptionForestAncestor_of_parent (hpar_cen sw j hU hC')))
                      (isOptionForestAncestor_of_parent hp1)
          exact isOptionForestAncestor_trans h1 hb_anc
        have hSwEdge : ∀ {sw W : ℕ}, (a.1, b.1) ∈ switchEdges sw W (bddR m n dirEdges) →
            IsOptionForestAncestor parent a b := by
          intro sw W he
          rw [switchEdges_eq] at he
          simp only [List.mem_append, List.mem_map, List.mem_flatMap, List.mem_range,
            List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at he
          rcases he with (⟨ℓ, _, ha_eq, hb_eq⟩ | ⟨ℓ, _, ha_eq, hb_eq⟩) |
            ⟨j, _, (⟨ha_eq, hb_eq⟩ | ⟨ha_eq, hb_eq⟩ | ⟨ha_eq, hb_eq⟩ | ⟨ha_eq, hb_eq⟩) |
              ⟨ℓ, _, ha_eq, hb_eq⟩⟩
          · have hC : swHubC sw ∈ H.vertices := by rw [ha_eq]; exact a.2
            have hL : swLeafC sw ℓ ∈ H.vertices := by rw [hb_eq]; exact b.2
            have ha' : a = ⟨swHubC sw, hC⟩ := Subtype.ext ha_eq.symm
            have hb' : b = ⟨swLeafC sw ℓ, hL⟩ := Subtype.ext hb_eq.symm
            rw [ha', hb']; exact isOptionForestAncestor_of_parent (hpar_leafC sw ℓ hL hC)
          · have hC' : swHubC' sw ∈ H.vertices := by rw [ha_eq]; exact a.2
            have hL' : swLeafC' sw ℓ ∈ H.vertices := by rw [hb_eq]; exact b.2
            have ha' : a = ⟨swHubC' sw, hC'⟩ := Subtype.ext ha_eq.symm
            have hb' : b = ⟨swLeafC' sw ℓ, hL'⟩ := Subtype.ext hb_eq.symm
            rw [ha', hb']; exact isOptionForestAncestor_of_parent (hpar_leafC' sw ℓ hL' hC')
          · have hC : swHubC sw ∈ H.vertices := by rw [← ha_eq]; exact a.2
            have hP : swPortP sw j ∈ H.vertices := by rw [← hb_eq]; exact b.2
            have hU : swCenter sw j ∈ H.vertices := by
              have h := (cliqueToBDDGraphRaw_vert_info m n dirEdges hP).2.2.2.2.2.1
                (by rw [swPortP_eq, tdVid_mod_ten (by omega)])
              rwa [swPortP_eq, hdiv 7 sw j (by omega), Nat.unpair_pair] at h
            have hC' : swHubC' sw ∈ H.vertices := by
              have h := (cliqueToBDDGraphRaw_vert_info m n dirEdges hU).2.2.2.2.1
                (by rw [swCenter_eq, tdVid_mod_ten (by omega)])
              rwa [swCenter_eq, hdiv 6 sw j (by omega), Nat.unpair_pair] at h
            have ha' : a = ⟨swHubC sw, hC⟩ := Subtype.ext ha_eq
            have hb' : b = ⟨swPortP sw j, hP⟩ := Subtype.ext hb_eq
            rw [ha', hb']
            exact isOptionForestAncestor_trans
              (isOptionForestAncestor_trans
                (isOptionForestAncestor_of_parent (hpar_hubC' sw hC' hC))
                (isOptionForestAncestor_of_parent (hpar_cen sw j hU hC')))
              (isOptionForestAncestor_of_parent (hpar_portP sw j hP hU))
          · have hC' : swHubC' sw ∈ H.vertices := by rw [← ha_eq]; exact a.2
            have hQ : swPortQ sw j ∈ H.vertices := by rw [← hb_eq]; exact b.2
            have hU : swCenter sw j ∈ H.vertices := by
              have h := (cliqueToBDDGraphRaw_vert_info m n dirEdges hQ).2.2.2.2.2.2.1
                (by rw [swPortQ_eq, tdVid_mod_ten (by omega)])
              rwa [swPortQ_eq, hdiv 8 sw j (by omega), Nat.unpair_pair] at h
            have ha' : a = ⟨swHubC' sw, hC'⟩ := Subtype.ext ha_eq
            have hb' : b = ⟨swPortQ sw j, hQ⟩ := Subtype.ext hb_eq
            rw [ha', hb']
            exact isOptionForestAncestor_trans
              (isOptionForestAncestor_of_parent (hpar_cen sw j hU hC'))
              (isOptionForestAncestor_of_parent (hpar_portQ sw j hQ hU))
          · have hU : swCenter sw j ∈ H.vertices := by rw [← ha_eq]; exact a.2
            have hP : swPortP sw j ∈ H.vertices := by rw [← hb_eq]; exact b.2
            have ha' : a = ⟨swCenter sw j, hU⟩ := Subtype.ext ha_eq
            have hb' : b = ⟨swPortP sw j, hP⟩ := Subtype.ext hb_eq
            rw [ha', hb']; exact isOptionForestAncestor_of_parent (hpar_portP sw j hP hU)
          · have hU : swCenter sw j ∈ H.vertices := by rw [← ha_eq]; exact a.2
            have hQ : swPortQ sw j ∈ H.vertices := by rw [← hb_eq]; exact b.2
            have ha' : a = ⟨swCenter sw j, hU⟩ := Subtype.ext ha_eq
            have hb' : b = ⟨swPortQ sw j, hQ⟩ := Subtype.ext hb_eq
            rw [ha', hb']; exact isOptionForestAncestor_of_parent (hpar_portQ sw j hQ hU)
          · have hU : swCenter sw j ∈ H.vertices := by rw [ha_eq]; exact a.2
            have hL : swLeafU sw j ℓ ∈ H.vertices := by rw [hb_eq]; exact b.2
            have ha' : a = ⟨swCenter sw j, hU⟩ := Subtype.ext ha_eq.symm
            have hb' : b = ⟨swLeafU sw j ℓ, hL⟩ := Subtype.ext hb_eq.symm
            rw [ha', hb']; exact isOptionForestAncestor_of_parent (hpar_leafU sw j ℓ hL hU)
        have hab' : (a.1, b.1) ∈ (cliqueToBDDGraphRaw m n dirEdges).edges := hab
        rw [cliqueToBDDGraphRaw_eq] at hab'
        simp only [List.mem_append] at hab'
        rcases hab' with ((hSM | hML) | hVE) | hEE
        · -- `swModEdges`: first endpoint has `% 10 = 0`, second has `% 10 ∈ {7, 8}`
          rw [swModEdges_eq, List.mem_append] at hSM
          have htags : a.1 % 10 = 0 ∧ b.1 % 10 ≠ 0 := by
            rcases hSM with hV | hE
            · simp only [List.mem_flatMap, vSwModEdges_eq, List.mem_append, List.mem_cons,
                List.not_mem_nil, or_false, List.mem_map, Prod.mk.injEq] at hV
              obtain ⟨a', _, v', _, (⟨ha, hb⟩ | ⟨ha, hb⟩) | ⟨b', _, t, _, ha, hb⟩⟩ := hV
              · rw [ha, hb, modVert_eq, swPortP_eq, tdVid_mod_ten (by omega),
                  tdVid_mod_ten (by omega)]; omega
              · rw [ha, hb, modVert_eq, swPortQ_eq, tdVid_mod_ten (by omega),
                  tdVid_mod_ten (by omega)]; omega
              · rw [← ha, ← hb, swPortP_eq, tdVid_mod_ten (by omega)]
                split_ifs <;> rw [modVert_eq, tdVid_mod_ten (by omega)] <;> omega
            · simp only [List.mem_flatMap, eSwModEdges_eq, List.mem_append, List.mem_cons,
                List.not_mem_nil, or_false, List.mem_map, Prod.mk.injEq] at hE
              obtain ⟨p, _, ei, _, ((⟨ha, hb⟩ | ⟨ha, hb⟩) | ⟨t, _, ha, hb⟩) |
                ⟨t, _, ha, hb⟩⟩ := hE
              · rw [ha, hb, modVert_eq, swPortP_eq, tdVid_mod_ten (by omega),
                  tdVid_mod_ten (by omega)]; omega
              · rw [ha, hb, modVert_eq, swPortQ_eq, tdVid_mod_ten (by omega),
                  tdVid_mod_ten (by omega)]; omega
              · rw [← ha, ← hb, swPortP_eq, tdVid_mod_ten (by omega)]
                split_ifs <;> rw [modVert_eq, tdVid_mod_ten (by omega)] <;> omega
              · rw [← ha, ← hb, swPortP_eq, tdVid_mod_ten (by omega)]
                split_ifs <;> rw [modVert_eq, tdVid_mod_ten (by omega)] <;> omega
          exact hAncM htags.1 htags.2
        · -- `modLeafEdges`: first has `% 10 = 0`, second has `% 10 = 1`
          rw [modLeafEdges_eq, List.mem_flatMap] at hML
          obtain ⟨s, _, hm⟩ := hML
          rw [List.mem_map] at hm
          obtain ⟨ℓ, _, heq⟩ := hm
          obtain ⟨ha, hb⟩ := Prod.mk.inj heq
          refine hAncM ?_ ?_
          · rw [← ha, modVert_eq, tdVid_mod_ten (by omega)]
          · rw [← hb, tdVid_mod_ten (by omega)]; omega
        · rw [List.mem_flatMap] at hVE
          obtain ⟨a', _, hVE'⟩ := hVE
          rw [List.mem_flatMap] at hVE'
          obtain ⟨v', _, hse⟩ := hVE'
          exact hSwEdge hse
        · rw [List.mem_flatMap] at hEE
          obtain ⟨p, _, hEE'⟩ := hEE
          rw [List.mem_flatMap] at hEE'
          obtain ⟨eIdx, _, hse⟩ := hEE'
          exact hSwEdge hse
      rw [Graph.induced_adj, Graph.toSimpleGraph_adj] at hadj
      rcases hadj.2 with h1 | h2
      · exact Or.inl (hdir u v h1)
      · exact Or.inr (hdir v u h2)
  rw [graphTD_eq]
  exact (simpleGraph_treedepth_le_of_hasTreedepthLe htd).trans (by omega)

/-- Parameter bound for `cliqueToBDD`: the reduced graph has treedepth at most `3 * x.m ^ 2 + 4`. -/
theorem cliqueToBDD_treedepth_le (x : CliqueInstance) :
    graphTD (cliqueToBDD x).graph ≤ 3 * x.m ^ 2 + 4 := by
  rw [cliqueToBDD_eq]
  dsimp only
  split_ifs with hm0 hm1 hn1 hbad
  · exact graphTD_trivYesBDD.trans (by omega)
  · exact graphTD_trivYesBDD.trans (by omega)
  · exact graphTD_trivNoBDD.trans (by omega)
  · exact graphTD_trivNoBDD.trans (by omega)
  · have hm_ge2 : 2 ≤ x.m := by
      simp only [beq_iff_eq] at hm0 hm1
      omega
    have hm_le_n : x.m ≤ x.graph.distinctVertices.length := by
      simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq, not_or, not_lt] at hbad
      exact hbad.1
    have hmin : min x.graph.distinctVertices.length x.m = x.m := Nat.min_eq_right hm_le_n
    rw [hmin]
    exact graphTD_cliqueToBDDGraphRaw_le x.m x.graph.distinctVertices.length
      (cliqueDirEdges x.graph) hm_ge2

end Papers.arxiv_2308_00501

