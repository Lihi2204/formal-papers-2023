module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chamalee Wickrama Arachchi, Nikolaj Tatti,
   "Jaccard-constrained dense subgraph discovery", arXiv:2308.15936,
   https://arxiv.org/abs/2308.15936. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_15936.Defs
public import Papers.arxiv_2308_15936.ThreeDM2
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Proposition 1 (`prop:np2`): Reduction Gadgets and Star-Graph Lemmas

This module defines the `3DM-2 → JWDS` reduction construction (`threeDM2ToJWDS`) and proves the
star-graph density bounds, local objective optimality bounds, block-decomposition identities, and
canonical score formula used in `Papers.arxiv_2308_15936.NPHardness` to establish Proposition 1
(`prop:np2`, `main.tex:727-801`).
-/

public section

namespace Papers.arxiv_2308_15936

open Cslib.Probability

/-! ### Reduction Construction (`main.tex:736-755`) -/

/-- Number of vertices `n = 2ℓ + r + 4` in the Proposition 1 reduction (`main.tex:738`). -/
@[expose] def jwdsReductionNumVerts (inst : ThreeDM2Instance) : ℕ :=
  2 * inst.sets.length + inst.numItems + 4

/-- Number of auxiliary 3-edge star snapshots `q = 2 r n⁴` (`main.tex:744`). -/
@[expose] def jwdsReductionNumF (inst : ThreeDM2Instance) : ℕ :=
  2 * inst.numItems * jwdsReductionNumVerts inst ^ 4

/-- Jaccard weight `λ = 0.55 / q = 11 / (20 q)` (`main.tex:744`). -/
@[expose] def jwdsReductionLam (inst : ThreeDM2Instance) : ℚ :=
  (11 : ℚ) / (20 * (jwdsReductionNumF inst : ℚ))

/-- First threshold component `T₁ = q · (3/4) + λ · C(q, 2)` (`main.tex:751`). -/
@[expose] def jwdsReductionT1 (inst : ThreeDM2Instance) : ℚ :=
  let q : ℚ := (jwdsReductionNumF inst : ℚ)
  let lam := jwdsReductionLam inst
  q * (3 / 4) + lam * (q * (q - 1) / 2)

/-- Second threshold component `T₂ = 2r · 1.08 = 2r · (27/25)` (`main.tex:751`). -/
@[expose] def jwdsReductionT2 (inst : ThreeDM2Instance) : ℚ :=
  (2 * (inst.numItems : ℚ)) * (27 / 25)

/-- Sharp repaired third threshold component
`T₃* = (3/5) λ C(2r, 2) + (6/5) λ p + (2/5) λ r` for Eq. (1) (`main.tex:752`). -/
@[expose] def jwdsReductionT3 (inst : ThreeDM2Instance) : ℚ :=
  let r : ℚ := (inst.numItems : ℚ)
  let p : ℚ := (inst.target : ℚ)
  let lam := jwdsReductionLam inst
  (3 / 5) * lam * ((2 * r) * (2 * r - 1) / 2) + (6 / 5) * lam * p + (2 / 5) * lam * r

/-- Literal printed `T₃` in Eq. (1) (`main.tex:752`): `3 λ C(2r, 2) + 8 λ p + (4/5) λ r`. -/
@[expose] def eqCondLiteralT3 (inst : ThreeDM2Instance) : ℚ :=
  let r : ℚ := (inst.numItems : ℚ)
  let p : ℚ := (inst.target : ℚ)
  let lam := jwdsReductionLam inst
  3 * lam * ((2 * r) * (2 * r - 1) / 2) + 8 * lam * p + 4 * lam * r / 5

/-- `/5`-scaled variant of printed `T₃` in Eq. (1): `(3/5) λ C(2r, 2) + (8/5) λ p + (4/5) λ r`. -/
@[expose] def eqCondScaledT3 (inst : ThreeDM2Instance) : ℚ :=
  let r : ℚ := (inst.numItems : ℚ)
  let p : ℚ := (inst.target : ℚ)
  let lam := jwdsReductionLam inst
  (3 / 5) * lam * ((2 * r) * (2 * r - 1) / 2) + (8 / 5) * lam * p + (4 / 5) * lam * r

/-- List of set indices containing item `i` in `sets`. -/
@[expose] def itemSetIndices (sets : List ItemTriple) (i : ℕ) : List ℕ :=
  (sets.zipIdx.filter fun p => tripleMemBool i p.1).map Prod.snd

/-- The 5 edges of snapshot `G_i`: `(z₁, z₂), (z₁, z₃), (w_i, z₁), (v_a, z₁), (v_b, z₁)`. -/
@[expose] def starSnapshotG (r i a b : ℕ) : List (ℕ × ℕ) :=
  [(0, 1), (0, 2), (4 + i, 0), (4 + r + a, 0), (4 + r + b, 0)]

/-- The 5 edges of snapshot `G'_i`: `(z₁, z₂), (z₁, z₃), (w_i, z₁), (v'_a, z₁), (v'_b, z₁)`. -/
@[expose] def starSnapshotG' (r ℓ i a b : ℕ) : List (ℕ × ℕ) :=
  [(0, 1), (0, 2), (4 + i, 0), (4 + r + ℓ + a, 0), (4 + r + ℓ + b, 0)]

/-- The 3 edges of each auxiliary snapshot `F_j`: `(z₁, z₂), (z₁, z₃), (z₁, z₄)`. -/
@[expose] def starSnapshotF : List (ℕ × ℕ) :=
  [(0, 1), (0, 2), (0, 3)]

/-- Full snapshot edge list `[G_0, …, G_{r-1}, G'_0, …, G'_{r-1}, F_0, …, F_{q-1}]`. -/
@[expose] def jwdsReductionSnapshots (inst : ThreeDM2Instance) : List (List (ℕ × ℕ)) :=
  let r := inst.numItems
  let ℓ := inst.sets.length
  let gList := (List.range r).map fun i =>
    let hits := itemSetIndices inst.sets i
    starSnapshotG r i (hits.getD 0 0) (hits.getD 1 0)
  let g'List := (List.range r).map fun i =>
    let hits := itemSetIndices inst.sets i
    starSnapshotG' r ℓ i (hits.getD 0 0) (hits.getD 1 0)
  let fList := List.replicate (jwdsReductionNumF inst) starSnapshotF
  (gList ++ g'List) ++ fList

/-- Nonempty well-formed branch of the `3DM-2 → JWDS` reduction (`main.tex:736-755`). -/
@[expose] def threeDM2ToJWDSNonempty (inst : ThreeDM2Instance) : JWDSInstance :=
  ⟨jwdsReductionNumVerts inst, jwdsReductionSnapshots inst, jwdsReductionLam inst,
    jwdsReductionT1 inst + jwdsReductionT2 inst + jwdsReductionT3 inst⟩

/-- Trivial yes-instance of `JWDS` (1 vertex, 1 empty snapshot, `λ = 0`, threshold `0`). -/
@[expose] def trivialYesJWDS : JWDSInstance := ⟨1, [[]], 0, 0⟩

/-- Trivial no-instance of `JWDS` (1 vertex, 1 empty snapshot, `λ = 0`, threshold `1`). -/
@[expose] def trivialNoJWDS : JWDSInstance := ⟨1, [[]], 0, 1⟩

/-- Complete polynomial-time reduction `ThreeDM2Instance → JWDSInstance` (`prop:np2`). -/
@[expose] def threeDM2ToJWDS (inst : ThreeDM2Instance) : JWDSInstance :=
  if inst.wellFormedBool then
    if inst.numItems == 0 then
      if inst.target == 0 then trivialYesJWDS else trivialNoJWDS
    else
      threeDM2ToJWDSNonempty inst
  else
    trivialNoJWDS

namespace NPHardnessGadgets

/-! ### Cardinality, Arithmetic, Star-Graph, and Block-Decomposition Helpers -/

/-- Exact rational expression for `m.choose 2`. -/
theorem choose_two_cast_rat (m : ℕ) :
    (m.choose 2 : ℚ) = (m : ℚ) * ((m : ℚ) - 1) / 2 := by
  rw [Nat.choose_two_right]
  cases m with
  | zero => norm_num
  | succ k =>
    have heven : 2 ∣ (k + 1) * k := (Nat.even_mul_pred_self (k + 1)).two_dvd
    obtain ⟨t, ht⟩ := heven
    have hdiv : (k + 1) * k / 2 = t := by omega
    rw [Nat.add_sub_cancel, hdiv]
    have hq : ((k + 1 : ℕ) : ℚ) * (k : ℚ) = 2 * (t : ℚ) := by exact_mod_cast ht
    push_cast at hq ⊢
    linarith

/-- Cardinality of a 3-element set of pairwise distinct elements. -/
theorem card_three_distinct {α : Type*} [DecidableEq α] {a b c : α}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ({a, b, c} : Finset α).card = 3 := by
  rw [Finset.card_insert_of_notMem (by simp [hab, hac]),
    Finset.card_insert_of_notMem (by simp [hbc]), Finset.card_singleton]

/-- Cardinality of a 4-element set of pairwise distinct elements. -/
theorem card_four_distinct {α : Type*} [DecidableEq α] {a b c d : α}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    ({a, b, c, d} : Finset α).card = 4 := by
  rw [Finset.card_insert_of_notMem (by simp [hab, hac, had]),
    card_three_distinct hbc hbd hcd]

/-- Cardinality of a 5-element set of pairwise distinct elements. -/
theorem card_five_distinct {α : Type*} [DecidableEq α] {a b c d e : α}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hae : a ≠ e)
    (hbc : b ≠ c) (hbd : b ≠ d) (hbe : b ≠ e)
    (hcd : c ≠ d) (hce : c ≠ e) (hde : d ≠ e) :
    ({a, b, c, d, e} : Finset α).card = 5 := by
  rw [Finset.card_insert_of_notMem (by simp [hab, hac, had, hae]),
    card_four_distinct hbc hbd hbe hcd hce hde]

/-- `trivialYesJWDS` belongs to `JWDS`. -/
theorem trivialYesJWDS_mem : trivialYesJWDS ∈ JWDS := by
  rw [mem_JWDS_iff]
  refine ⟨fun _ => ∅, ?_⟩
  change (0 : ℚ) ≤ jwdsScoreRat trivialYesJWDS.snapshotGraph (fun _ => ∅) 0
  rw [jwdsScoreRat_eq, totalDensityRat_eq_sum]
  simp

/-- `trivialNoJWDS` does not belong to `JWDS`. -/
theorem trivialNoJWDS_not_mem : trivialNoJWDS ∉ JWDS := by
  rw [mem_JWDS_iff]
  rintro ⟨S, hS⟩
  have hzero : jwdsScoreRat trivialNoJWDS.snapshotGraph S trivialNoJWDS.lam = 0 := by
    rw [jwdsScoreRat_eq, totalDensityRat_eq_sum]
    have hlam0 : trivialNoJWDS.lam = 0 := rfl
    rw [hlam0, zero_mul, add_zero]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [subgraphDensityRat_eq_div]
    have hi0 : i = ⟨0, by decide⟩ := by
      have hlt : i.val < 1 := by simpa [trivialNoJWDS] using i.isLt
      exact Fin.ext (by simp; omega)
    subst hi0
    have hempty : inducedEdges (trivialNoJWDS.snapshotGraph ⟨0, by decide⟩)
        (S ⟨0, by decide⟩) = ∅ := by
      ext e
      induction e using Sym2.ind with
      | _ u v =>
        rw [sym2_mem_inducedEdges, JWDSInstance.snapshotGraph_adj]
        simp only [trivialNoJWDS, List.getElem_cons_zero, List.not_mem_nil, or_self, and_false,
          false_and, false_iff]
        exact Finset.notMem_empty _
    rw [inducedEdgeCount_eq_card, hempty, Finset.card_empty]
    simp
  rw [hzero] at hS
  change (1 : ℚ) ≤ 0 at hS
  norm_num at hS

/-- Induced edge count of a star graph centered at `c` with leaf set `L`. -/
theorem inducedEdgeCount_star {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {c : Fin n} {L : Finset (Fin n)} (hc : c ∉ L)
    (hadj : ∀ u v : Fin n, G.Adj u v ↔ (u = c ∧ v ∈ L) ∨ (v = c ∧ u ∈ L))
    (S : Finset (Fin n)) :
    inducedEdgeCount G S = if c ∈ S then (S ∩ L).card else 0 := by
  split_ifs with hcS
  · refine (Finset.card_bij (fun (v : Fin n) _ => s(c, v)) ?_ ?_ ?_).symm
    · intro v hv
      rw [Finset.mem_inter] at hv
      exact sym2_mem_inducedEdges.mpr ⟨(hadj c v).mpr (Or.inl ⟨rfl, hv.2⟩), hcS, hv.1⟩
    · intro v₁ hv₁ v₂ hv₂ heq
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨_, h⟩ | ⟨h, _⟩
      · exact h
      · exact False.elim (hc (h ▸ (Finset.mem_inter.mp hv₂).2))
    · intro e he
      induction e using Sym2.ind with
      | _ u v =>
        obtain ⟨huv, hu, hv⟩ := sym2_mem_inducedEdges.mp he
        rcases (hadj u v).mp huv with ⟨rfl, hvL⟩ | ⟨rfl, huL⟩
        · exact ⟨v, Finset.mem_inter.mpr ⟨hv, hvL⟩, rfl⟩
        · exact ⟨u, Finset.mem_inter.mpr ⟨hu, huL⟩, Sym2.eq_swap⟩
  · have hempty : inducedEdges G S = ∅ := by
      ext e
      induction e using Sym2.ind with
      | _ u v =>
        simp only [sym2_mem_inducedEdges, Finset.notMem_empty, iff_false, not_and]
        intro huv hu hv
        rcases (hadj u v).mp huv with ⟨rfl, _⟩ | ⟨rfl, _⟩
        · exact hcS hu
        · exact hcS hv
    rw [inducedEdgeCount_eq_card, hempty, Finset.card_empty]

/-- Exact density `3/4` of `Z = {0, 1, 2, 3}` in a 3-edge star `F_j`. -/
theorem subgraphDensityRat_star3_eq {n : ℕ} (hn : 4 ≤ n)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hadj : ∀ u v : Fin n, G.Adj u v ↔
      (u = ⟨0, by omega⟩ ∧ v ∈ ({⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩} : Finset (Fin n))) ∨
      (v = ⟨0, by omega⟩ ∧ u ∈ ({⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩} : Finset (Fin n)))) :
    let Z : Finset (Fin n) := {⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩}
    subgraphDensityRat G Z = 3 / 4 := by
  intro Z
  let z0 : Fin n := ⟨0, by omega⟩
  let z1 : Fin n := ⟨1, by omega⟩
  let z2 : Fin n := ⟨2, by omega⟩
  let z3 : Fin n := ⟨3, by omega⟩
  let L : Finset (Fin n) := {z1, z2, z3}
  have hc : z0 ∉ L := by simp [L, z0, z1, z2, z3, Fin.ext_iff]
  have hz0 : z0 ∈ Z := by simp [Z, z0]
  have hZL : Z ∩ L = L :=
    Finset.inter_eq_right.mpr (by intro x hx; simp [Z, L, z1, z2, z3] at hx ⊢; tauto)
  have hLcard : L.card = 3 :=
    card_three_distinct (by simp [z1, z2, Fin.ext_iff]) (by simp [z1, z3, Fin.ext_iff])
      (by simp [z2, z3, Fin.ext_iff])
  have hZcard : Z.card = 4 := by
    have hZeq : Z = insert z0 L := rfl
    rw [hZeq, Finset.card_insert_of_notMem hc, hLcard]
  rw [subgraphDensityRat_eq_div, inducedEdgeCount_star G hc hadj Z]
  simp only [hz0, ↓reduceIte, hZL, hLcard, hZcard]
  norm_num

/-- Every subset `Q ≠ Z` has density at most `2/3` in a 3-edge star `F_j`. -/
theorem subgraphDensityRat_star3_le_of_ne {n : ℕ} (hn : 4 ≤ n)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hadj : ∀ u v : Fin n, G.Adj u v ↔
      (u = ⟨0, by omega⟩ ∧ v ∈ ({⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩} : Finset (Fin n))) ∨
      (v = ⟨0, by omega⟩ ∧ u ∈ ({⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩} : Finset (Fin n))))
    {Q : Finset (Fin n)}
    (hne : Q ≠ ({⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩} : Finset (Fin n))) :
    subgraphDensityRat G Q ≤ 2 / 3 := by
  let z0 : Fin n := ⟨0, by omega⟩
  let z1 : Fin n := ⟨1, by omega⟩
  let z2 : Fin n := ⟨2, by omega⟩
  let z3 : Fin n := ⟨3, by omega⟩
  let L : Finset (Fin n) := {z1, z2, z3}
  let Z : Finset (Fin n) := {z0, z1, z2, z3}
  have hc : z0 ∉ L := by simp [L, z0, z1, z2, z3, Fin.ext_iff]
  have hLcard : L.card = 3 :=
    card_three_distinct (by simp [z1, z2, Fin.ext_iff]) (by simp [z1, z3, Fin.ext_iff])
      (by simp [z2, z3, Fin.ext_iff])
  have hZcard : Z.card = 4 := by
    have hZeq : Z = insert z0 L := rfl
    rw [hZeq, Finset.card_insert_of_notMem hc, hLcard]
  rw [subgraphDensityRat_eq_div, inducedEdgeCount_star G hc hadj Q]
  split_ifs with h0
  · have hQpos : (0 : ℚ) < (Q.card : ℚ) := by
      exact_mod_cast Finset.card_pos.mpr ⟨z0, h0⟩
    have ha_le : (Q ∩ L).card ≤ 3 := hLcard ▸ Finset.card_le_card Finset.inter_subset_right
    have hsub : insert z0 (Q ∩ L) ⊆ Q := Finset.insert_subset h0 Finset.inter_subset_left
    have hnot : z0 ∉ Q ∩ L := fun h => hc (Finset.mem_inter.mp h).2
    have hQge : (Q ∩ L).card + 1 ≤ Q.card := by
      simpa [Finset.card_insert_of_notMem hnot] using Finset.card_le_card hsub
    rw [div_le_div_iff₀ hQpos (by norm_num : (0 : ℚ) < 3)]
    by_cases ha3 : (Q ∩ L).card = 3
    · have hQL : Q ∩ L = L :=
        Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
      have hZQ : Z ⊆ Q := by
        have hZeq : Z = insert z0 L := rfl
        rw [hZeq, ← hQL]
        exact hsub
      have hss : Z ⊂ Q := ssubset_iff_subset_ne.mpr ⟨hZQ, hne.symm⟩
      have hQ5 : 5 ≤ Q.card := by
        have := Finset.card_lt_card hss
        omega
      have hQ5q : (5 : ℚ) ≤ (Q.card : ℚ) := by exact_mod_cast hQ5
      rw [ha3]
      push_cast
      linarith
    · have ha2 : (Q ∩ L).card ≤ 2 := by omega
      have hnat : (Q ∩ L).card * 3 ≤ 2 * Q.card := by omega
      exact_mod_cast hnat
  · norm_num

private theorem star_local_table (a b c : ℕ) (ha : a ≤ 2) (hb : b ≤ 1) (hc : c ≤ 3)
    (hne : ¬(a = 2 ∧ b = 0 ∧ c = 1)) :
    ((a + c : ℕ) : ℚ) / ((1 + a + b + c : ℕ) : ℚ) +
      (11 / 20 : ℚ) * (((1 + a + b : ℕ) : ℚ) / ((4 + c : ℕ) : ℚ)) ≤ 259 / 240 := by
  interval_cases a <;> interval_cases b <;> interval_cases c <;>
    first | exact False.elim (hne ⟨rfl, rfl, rfl⟩) | norm_num

/-- Exact local score `27/25 = 1.08` of canonical subsets `{0, 1, 2, t}` in a 5-leaf star. -/
theorem localVal_star5_eq {n : ℕ} (hn : 4 ≤ n)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {u3 u4 u5 t : Fin n} (hu3 : 4 ≤ u3.val) (hu4 : 4 ≤ u4.val) (hu5 : 4 ≤ u5.val)
    (hadj : ∀ u v : Fin n, G.Adj u v ↔
      (u = ⟨0, by omega⟩ ∧ v ∈ ({⟨1, by omega⟩, ⟨2, by omega⟩, u3, u4, u5} : Finset (Fin n))) ∨
      (v = ⟨0, by omega⟩ ∧ u ∈ ({⟨1, by omega⟩, ⟨2, by omega⟩, u3, u4, u5} : Finset (Fin n))))
    (ht : t ∈ ({u3, u4, u5} : Finset (Fin n))) :
    let Z : Finset (Fin n) := {⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩}
    let S : Finset (Fin n) := {⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, t}
    subgraphDensityRat G S + (11 / 20 : ℚ) * jaccard S Z = 27 / 25 := by
  intro Z S
  let z0 : Fin n := ⟨0, by omega⟩
  let z1 : Fin n := ⟨1, by omega⟩
  let z2 : Fin n := ⟨2, by omega⟩
  let z3 : Fin n := ⟨3, by omega⟩
  let L : Finset (Fin n) := {z1, z2, u3, u4, u5}
  have ht4 : 4 ≤ t.val := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl <;> assumption
  have hc : z0 ∉ L := by
    simp only [L, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, z0, z1, z2]
    omega
  have hz0 : z0 ∈ S := by simp [S, z0]
  have hSL : S ∩ L = {z1, z2, t} := by
    ext x
    simp only [S, L, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl | rfl | rfl, hxL⟩
      · exact False.elim (hc (by simpa [L, z0, z1, z2] using hxL))
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
    · rintro (rfl | rfl | rfl)
      · exact ⟨Or.inr (Or.inl rfl), Or.inl rfl⟩
      · exact ⟨Or.inr (Or.inr (Or.inl rfl)), Or.inr (Or.inl rfl)⟩
      · simp only [Finset.mem_insert, Finset.mem_singleton] at ht
        exact ⟨Or.inr (Or.inr (Or.inr rfl)), Or.inr (Or.inr ht)⟩
  have hSZ : S ∩ Z = {z0, z1, z2} := by
    ext x
    simp only [S, Z, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl | rfl | rfl, hxZ⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
      · rcases hxZ with h | h | h | h
        · have := congrArg Fin.val h; dsimp at this; omega
        · have := congrArg Fin.val h; dsimp at this; omega
        · have := congrArg Fin.val h; dsimp at this; omega
        · have := congrArg Fin.val h; dsimp at this; omega
    · rintro (rfl | rfl | rfl)
      · exact ⟨Or.inl rfl, Or.inl rfl⟩
      · exact ⟨Or.inr (Or.inl rfl), Or.inr (Or.inl rfl)⟩
      · exact ⟨Or.inr (Or.inr (Or.inl rfl)), Or.inr (Or.inr (Or.inl rfl))⟩
  have hSuZ : S ∪ Z = {z0, z1, z2, z3, t} := by
    ext x
    simp only [S, Z, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
    tauto
  have hScard : S.card = 4 :=
    card_four_distinct (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
      (by simp [Fin.ext_iff]; omega) (by simp [Fin.ext_iff])
      (by simp [Fin.ext_iff]; omega) (by simp [Fin.ext_iff]; omega)
  have hSLcard : (S ∩ L).card = 3 := by
    rw [hSL]
    exact card_three_distinct (by simp [z1, z2, Fin.ext_iff])
      (by simp [z1, Fin.ext_iff]; omega) (by simp [z2, Fin.ext_iff]; omega)
  have hSZcard : (S ∩ Z).card = 3 := by
    rw [hSZ]
    exact card_three_distinct (by simp [z0, z1, Fin.ext_iff])
      (by simp [z0, z2, Fin.ext_iff]) (by simp [z1, z2, Fin.ext_iff])
  have hSuZcard : (S ∪ Z).card = 5 := by
    rw [hSuZ]
    exact card_five_distinct (by simp [z0, z1, Fin.ext_iff]) (by simp [z0, z2, Fin.ext_iff])
      (by simp [z0, z3, Fin.ext_iff]) (by simp [z0, Fin.ext_iff]; omega)
      (by simp [z1, z2, Fin.ext_iff]) (by simp [z1, z3, Fin.ext_iff])
      (by simp [z1, Fin.ext_iff]; omega) (by simp [z2, z3, Fin.ext_iff])
      (by simp [z2, Fin.ext_iff]; omega) (by simp [z3, Fin.ext_iff]; omega)
  have hneU : (S ∪ Z).Nonempty := ⟨z0, Finset.mem_union_left _ hz0⟩
  rw [subgraphDensityRat_eq_div, inducedEdgeCount_star G hc hadj S]
  simp only [hz0, ↓reduceIte, hSLcard, hScard]
  rw [jaccard_eq_div hneU, hSZcard, hSuZcard]
  norm_num

/-- Every non-canonical subset `S` has local score at most `259/240 = 27/25 - 1/1200`. -/
theorem localVal_star5_le_of_not_canonical {n : ℕ} (hn : 4 ≤ n)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {u3 u4 u5 : Fin n} (hu3 : 4 ≤ u3.val) (hu4 : 4 ≤ u4.val) (hu5 : 4 ≤ u5.val)
    (hadj : ∀ u v : Fin n, G.Adj u v ↔
      (u = ⟨0, by omega⟩ ∧ v ∈ ({⟨1, by omega⟩, ⟨2, by omega⟩, u3, u4, u5} : Finset (Fin n))) ∨
      (v = ⟨0, by omega⟩ ∧ u ∈ ({⟨1, by omega⟩, ⟨2, by omega⟩, u3, u4, u5} : Finset (Fin n))))
    {S : Finset (Fin n)}
    (hnc : ¬∃ t ∈ ({u3, u4, u5} : Finset (Fin n)),
      S = {⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, t}) :
    let Z : Finset (Fin n) := {⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩}
    subgraphDensityRat G S + (11 / 20 : ℚ) * jaccard S Z ≤ 259 / 240 := by
  intro Z
  let z0 : Fin n := ⟨0, by omega⟩
  let z1 : Fin n := ⟨1, by omega⟩
  let z2 : Fin n := ⟨2, by omega⟩
  let z3 : Fin n := ⟨3, by omega⟩
  let P23 : Finset (Fin n) := {z1, z2}
  let U : Finset (Fin n) := {u3, u4, u5}
  let L : Finset (Fin n) := {z1, z2, u3, u4, u5}
  have hc : z0 ∉ L := by
    simp only [L, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, z0, z1, z2]
    omega
  by_cases hz0 : z0 ∈ S
  · let A : Finset (Fin n) := S ∩ P23
    let B : Finset (Fin n) := S ∩ {z3}
    let C : Finset (Fin n) := S ∩ U
    let D : Finset (Fin n) := S \ (Z ∪ U)
    have hP23_card : P23.card = 2 := by
      have h12 : z1 ≠ z2 := by simp [z1, z2, Fin.ext_iff]
      simp [P23, h12]
    have hU_card : U.card ≤ 3 := by
      calc U.card ≤ ({u4, u5} : Finset (Fin n)).card + 1 := Finset.card_insert_le _ _
        _ ≤ ({u5} : Finset (Fin n)).card + 1 + 1 := by
            have := Finset.card_insert_le u4 ({u5} : Finset (Fin n)); omega
        _ = 3 := by simp
    have ha_le : A.card ≤ 2 := hP23_card ▸ Finset.card_le_card Finset.inter_subset_right
    have hb_le : B.card ≤ 1 := by
      simpa using Finset.card_le_card (Finset.inter_subset_right (s₁ := S) (s₂ := {z3}))
    have hc_le : C.card ≤ 3 := le_trans (Finset.card_le_card Finset.inter_subset_right) hU_card
    have hZ_card : Z.card = 4 :=
      card_four_distinct (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
        (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
    have hmemU4 : ∀ x ∈ U, 4 ≤ x.val := by
      intro x hx
      simp only [U, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> assumption
    have hmemZ4 : ∀ x ∈ Z, x.val < 4 := by
      intro x hx
      simp only [Z, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> simp
    have hSZ_eq : S ∩ Z = insert z0 (A ∪ B) := by
      ext x
      simp only [A, B, P23, Z, Finset.mem_inter, Finset.mem_insert, Finset.mem_union,
        Finset.mem_singleton]
      constructor
      · rintro ⟨hxS, rfl | rfl | rfl | rfl⟩
        · exact Or.inl rfl
        · exact Or.inr (Or.inl ⟨hxS, Or.inl rfl⟩)
        · exact Or.inr (Or.inl ⟨hxS, Or.inr rfl⟩)
        · exact Or.inr (Or.inr ⟨hxS, rfl⟩)
      · rintro (rfl | ⟨hxS, rfl | rfl⟩ | ⟨hxS, rfl⟩)
        · exact ⟨hz0, Or.inl rfl⟩
        · exact ⟨hxS, Or.inr (Or.inl rfl)⟩
        · exact ⟨hxS, Or.inr (Or.inr (Or.inl rfl))⟩
        · exact ⟨hxS, Or.inr (Or.inr (Or.inr rfl))⟩
    have hdisj_AB : Disjoint A B := by
      rw [Finset.disjoint_left]
      intro x hA hB
      have h1 := (Finset.mem_inter.mp hA).2
      have h2 := (Finset.mem_inter.mp hB).2
      simp only [P23, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, z1, z2, z3] at h1 h2
      omega
    have hz0_nAB : z0 ∉ A ∪ B := by
      simp only [A, B, P23, Finset.mem_union, Finset.mem_inter, Finset.mem_insert,
        Finset.mem_singleton, Fin.ext_iff, z0, z1, z2, z3]
      omega
    have hSZ_card : (S ∩ Z).card = 1 + A.card + B.card := by
      rw [hSZ_eq, Finset.card_insert_of_notMem hz0_nAB, Finset.card_union_of_disjoint hdisj_AB]
      omega
    have hSL_eq : S ∩ L = A ∪ C := by
      ext x
      simp only [A, C, P23, U, L, Finset.mem_inter, Finset.mem_union, Finset.mem_insert,
        Finset.mem_singleton]
      tauto
    have hdisj_AC : Disjoint A C := by
      rw [Finset.disjoint_left]
      intro x hA hC
      have h1 := (Finset.mem_inter.mp hA).2
      have h2 := hmemU4 x (Finset.mem_inter.mp hC).2
      simp only [P23, Finset.mem_insert, Finset.mem_singleton] at h1
      rcases h1 with rfl | rfl <;> (simp [z1, z2] at h2)
    have hSL_card : (S ∩ L).card = A.card + C.card := by
      rw [hSL_eq, Finset.card_union_of_disjoint hdisj_AC]
    have hS_eq : S = ((S ∩ Z) ∪ C) ∪ D := by
      ext x
      simp only [C, D, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
      tauto
    have hdisj_SZ_C : Disjoint (S ∩ Z) C := by
      rw [Finset.disjoint_left]
      intro x h1 h2
      have := hmemZ4 x (Finset.mem_inter.mp h1).2
      have := hmemU4 x (Finset.mem_inter.mp h2).2
      omega
    have hdisj_SZC_D : Disjoint ((S ∩ Z) ∪ C) D := by
      rw [Finset.disjoint_left]
      intro x h1 h2
      have hD := (Finset.mem_sdiff.mp h2).2
      simp only [C, Finset.mem_union, Finset.mem_inter] at h1 hD
      tauto
    have hS_card : S.card = 1 + A.card + B.card + C.card + D.card := by
      rw [hS_eq, Finset.card_union_of_disjoint hdisj_SZC_D,
        Finset.card_union_of_disjoint hdisj_SZ_C, hSZ_card]
    have hSuZ_eq : S ∪ Z = Z ∪ (C ∪ D) := by
      ext x
      simp only [C, D, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
      tauto
    have hdisj_CD : Disjoint C D := by
      rw [Finset.disjoint_left]
      intro x h1 h2
      exact (Finset.mem_sdiff.mp h2).2 (Finset.mem_union_right _ (Finset.mem_inter.mp h1).2)
    have hdisj_Z_CD : Disjoint Z (C ∪ D) := by
      rw [Finset.disjoint_left]
      intro x hZ hCD
      rcases Finset.mem_union.mp hCD with hC | hD
      · have := hmemZ4 x hZ; have := hmemU4 x (Finset.mem_inter.mp hC).2; omega
      · exact (Finset.mem_sdiff.mp hD).2 (Finset.mem_union_left _ hZ)
    have hSuZ_card : (S ∪ Z).card = 4 + C.card + D.card := by
      rw [hSuZ_eq, Finset.card_union_of_disjoint hdisj_Z_CD,
        Finset.card_union_of_disjoint hdisj_CD, hZ_card]
      omega
    have hneU : (S ∪ Z).Nonempty := ⟨z0, Finset.mem_union_left _ hz0⟩
    rw [subgraphDensityRat_eq_div, inducedEdgeCount_star G hc hadj S]
    simp only [hz0, ↓reduceIte, hSL_card, hS_card]
    rw [jaccard_eq_div hneU, hSZ_card, hSuZ_card]
    by_cases hcase : A.card = 2 ∧ B.card = 0 ∧ C.card = 1
    · rcases hcase with ⟨hA2, hB0, hC1⟩
      have hDpos : 1 ≤ D.card := by
        by_contra hD0
        have hD_empty : D = ∅ := Finset.card_eq_zero.mp (by omega)
        have hB_empty : B = ∅ := Finset.card_eq_zero.mp hB0
        have hA_eq : A = P23 :=
          Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
        obtain ⟨t, htC⟩ := Finset.card_eq_one.mp hC1
        have htU : t ∈ U := by
          have : t ∈ C := htC ▸ Finset.mem_singleton_self t
          exact (Finset.mem_inter.mp this).2
        apply hnc
        refine ⟨t, htU, ?_⟩
        rw [hS_eq, hD_empty, Finset.union_empty, hSZ_eq, hA_eq, hB_empty, Finset.union_empty, htC]
        ext x
        simp only [P23, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
        tauto
      rw [hA2, hB0, hC1]
      have h1 : ((2 + 1 : ℕ) : ℚ) / ((1 + 2 + 0 + 1 + D.card : ℕ) : ℚ) ≤ 3 / 5 := by
        have hpos : (0 : ℚ) < ((1 + 2 + 0 + 1 + D.card : ℕ) : ℚ) := by
          exact_mod_cast (by omega : 0 < 1 + 2 + 0 + 1 + D.card)
        rw [div_le_div_iff₀ hpos (by norm_num)]
        have : (1 : ℚ) ≤ (D.card : ℚ) := by exact_mod_cast hDpos
        push_cast; linarith
      have h2 : ((1 + 2 + 0 : ℕ) : ℚ) / ((4 + 1 + D.card : ℕ) : ℚ) ≤ 3 / 6 := by
        have hpos : (0 : ℚ) < ((4 + 1 + D.card : ℕ) : ℚ) := by
          exact_mod_cast (by omega : 0 < 4 + 1 + D.card)
        rw [div_le_div_iff₀ hpos (by norm_num)]
        have : (1 : ℚ) ≤ (D.card : ℚ) := by exact_mod_cast hDpos
        push_cast; linarith
      linarith
    · have h1 : ((A.card + C.card : ℕ) : ℚ) /
          ((1 + A.card + B.card + C.card + D.card : ℕ) : ℚ) ≤
          ((A.card + C.card : ℕ) : ℚ) / ((1 + A.card + B.card + C.card : ℕ) : ℚ) := by
        have hpos : (0 : ℚ) < ((1 + A.card + B.card + C.card : ℕ) : ℚ) := by
          exact_mod_cast (by omega : 0 < 1 + A.card + B.card + C.card)
        refine div_le_div_of_nonneg_left (Nat.cast_nonneg _) hpos ?_
        exact_mod_cast Nat.le_add_right (1 + A.card + B.card + C.card) D.card
      have h2 : ((1 + A.card + B.card : ℕ) : ℚ) / ((4 + C.card + D.card : ℕ) : ℚ) ≤
          ((1 + A.card + B.card : ℕ) : ℚ) / ((4 + C.card : ℕ) : ℚ) := by
        have hpos : (0 : ℚ) < ((4 + C.card : ℕ) : ℚ) := by
          exact_mod_cast (by omega : 0 < 4 + C.card)
        refine div_le_div_of_nonneg_left (Nat.cast_nonneg _) hpos ?_
        exact_mod_cast Nat.le_add_right (4 + C.card) D.card
      have htab := star_local_table A.card B.card C.card ha_le hb_le hc_le hcase
      linarith
  · rw [subgraphDensityRat_eq_div, inducedEdgeCount_star G hc hadj S]
    simp only [hz0, ↓reduceIte, Nat.cast_zero, zero_div, zero_add]
    have hJ : jaccard S Z ≤ 1 := jaccard_le_one S Z
    linarith

/-- Reindexing `jaccardSumRat` along `Fin.cast`. -/
theorem jaccardSumRat_cast {V : Type*} [DecidableEq V] {k₁ k₂ : ℕ} (h : k₁ = k₂)
    (S : Fin k₂ → Finset V) :
    jaccardSumRat (fun i : Fin k₁ => S (Fin.cast h i)) = jaccardSumRat S := by
  subst h
  rfl

/-- Reindexing `totalDensityRat` along `Fin.cast`. -/
theorem totalDensityRat_cast {V : Type*} [Fintype V] [DecidableEq V] {k₁ k₂ : ℕ}
    (h : k₁ = k₂) (G : Fin k₂ → SimpleGraph V) [∀ i, DecidableRel (G i).Adj]
    (S : Fin k₂ → Finset V) :
    totalDensityRat (fun i : Fin k₁ => G (Fin.cast h i)) (fun i => S (Fin.cast h i)) =
      totalDensityRat G S := by
  subst h
  rfl

/-- Block decomposition of `jaccardSumRat` on `Fin (a + b)`. -/
theorem jaccardSumRat_split {V : Type*} [DecidableEq V] {a b : ℕ}
    (S : Fin (a + b) → Finset V) :
    jaccardSumRat S =
      jaccardSumRat (fun i : Fin a => S (i.castAdd b)) +
      jaccardSumRat (fun j : Fin b => S (j.natAdd a)) +
      ∑ i : Fin a, ∑ j : Fin b, jaccard (S (i.castAdd b)) (S (j.natAdd a)) := by
  simp_rw [jaccardSumRat_eq_sum, Finset.sum_filter, Fin.sum_univ_add]
  have hL : ∀ i : Fin a,
      (∑ j : Fin a, if i.castAdd b < j.castAdd b then
          jaccard (S (i.castAdd b)) (S (j.castAdd b)) else 0) +
      (∑ j : Fin b, if i.castAdd b < j.natAdd a then
          jaccard (S (i.castAdd b)) (S (j.natAdd a)) else 0) =
      (∑ j : Fin a, if i < j then jaccard (S (i.castAdd b)) (S (j.castAdd b)) else 0) +
      ∑ j : Fin b, jaccard (S (i.castAdd b)) (S (j.natAdd a)) := by
    intro i
    refine congrArg₂ (· + ·) ?_ ?_
    · refine Finset.sum_congr rfl fun j _ => ?_
      have hiff : i.castAdd b < j.castAdd b ↔ i < j := by
        rw [Fin.lt_def, Fin.lt_def]; simp
      simp only [hiff]
    · refine Finset.sum_congr rfl fun j _ => ?_
      have hlt : i.castAdd b < j.natAdd a := by
        rw [Fin.lt_def]; simp; omega
      simp only [hlt, ↓reduceIte]
  have hR : ∀ i : Fin b,
      (∑ j : Fin a, if i.natAdd a < j.castAdd b then
          jaccard (S (i.natAdd a)) (S (j.castAdd b)) else 0) +
      (∑ j : Fin b, if i.natAdd a < j.natAdd a then
          jaccard (S (i.natAdd a)) (S (j.natAdd a)) else 0) =
      ∑ j : Fin b, if i < j then jaccard (S (i.natAdd a)) (S (j.natAdd a)) else 0 := by
    intro i
    have h0 : ∑ j : Fin a, (if i.natAdd a < j.castAdd b then
        jaccard (S (i.natAdd a)) (S (j.castAdd b)) else 0) = 0 :=
      Finset.sum_eq_zero fun j _ => by
        have hnot : ¬i.natAdd a < j.castAdd b := by rw [Fin.lt_def]; simp; omega
        simp only [hnot, ↓reduceIte]
    rw [h0, zero_add]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hiff : i.natAdd a < j.natAdd a ↔ i < j := by
      rw [Fin.lt_def, Fin.lt_def]; simp
    simp only [hiff]
  simp_rw [hL, hR, Finset.sum_add_distrib]
  ring

/-- Block decomposition of `jwdsScoreRat` on `Fin (a + b)`. -/
theorem jwdsScoreRat_split {V : Type*} [Fintype V] [DecidableEq V] {a b : ℕ}
    (G : Fin (a + b) → SimpleGraph V) [∀ i, DecidableRel (G i).Adj]
    (S : Fin (a + b) → Finset V) (lam : ℚ) :
    jwdsScoreRat G S lam =
      totalDensityRat (fun i : Fin a => G (i.castAdd b)) (fun i => S (i.castAdd b)) +
      totalDensityRat (fun j : Fin b => G (j.natAdd a)) (fun j => S (j.natAdd a)) +
      lam * (jaccardSumRat (fun i : Fin a => S (i.castAdd b)) +
        jaccardSumRat (fun j : Fin b => S (j.natAdd a)) +
        ∑ i : Fin a, ∑ j : Fin b, jaccard (S (i.castAdd b)) (S (j.natAdd a))) := by
  rw [jwdsScoreRat_eq, totalDensityRat_eq_sum, totalDensityRat_eq_sum, totalDensityRat_eq_sum,
    Fin.sum_univ_add, jaccardSumRat_split]

/-- Counting unordered equal-value pairs `i < j` with `f i = f j` via fiber binomial sums. -/
theorem pair_eq_sum_eq_choose_two {m n : ℕ} (f : Fin m → Fin n) :
    ∑ i : Fin m, ∑ j ∈ Finset.univ.filter (i < ·), (if f i = f j then (1 : ℕ) else 0) =
      ∑ x : Fin n, (Finset.univ.filter fun i : Fin m => f i = x).card.choose 2 := by
  have hsingle : ∀ F : Finset (Fin m),
      ∑ i ∈ F, ∑ j ∈ F.filter (i < ·), (1 : ℕ) = F.card.choose 2 := by
    intro F
    have hdiag : (F ×ˢ F).filter (fun p => p.1 = p.2) = F.image (fun i => (i, i)) := by
      ext ⟨a, b⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_image, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨ha, _⟩, rfl⟩; exact ⟨a, ha, rfl, rfl⟩
      · rintro ⟨c, hc, rfl, rfl⟩; exact ⟨⟨hc, hc⟩, rfl⟩
    have hcard_diag : ((F ×ˢ F).filter (fun p => p.1 = p.2)).card = F.card := by
      rw [hdiag, Finset.card_image_of_injective _ fun _ _ h => (Prod.mk.inj h).1]
    have hcard_swap : ((F ×ˢ F).filter (fun p => p.1 < p.2)).card =
        ((F ×ˢ F).filter (fun p => p.2 < p.1)).card := by
      refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_product] at hp ⊢
        exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2⟩
      · intro p₁ _ p₂ _ heq
        exact Prod.ext (Prod.mk.inj heq).2 (Prod.mk.inj heq).1
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_product] at hp ⊢
        exact ⟨(p.2, p.1), ⟨⟨hp.1.2, hp.1.1⟩, hp.2⟩, rfl⟩
    have hpart : F ×ˢ F = ((F ×ˢ F).filter (fun p => p.1 = p.2)) ∪
        (((F ×ˢ F).filter (fun p => p.1 < p.2)) ∪
          ((F ×ˢ F).filter (fun p => p.2 < p.1))) := by
      ext ⟨a, b⟩
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_product]
      constructor
      · intro hab
        rcases lt_trichotomy a b with hlt | heq | hgt
        · exact Or.inr (Or.inl ⟨hab, hlt⟩)
        · exact Or.inl ⟨hab, heq⟩
        · exact Or.inr (Or.inr ⟨hab, hgt⟩)
      · rintro (⟨hab, _⟩ | ⟨hab, _⟩ | ⟨hab, _⟩) <;> exact hab
    have hd1 : Disjoint ((F ×ˢ F).filter (fun p => p.1 < p.2))
        ((F ×ˢ F).filter (fun p => p.2 < p.1)) := by
      rw [Finset.disjoint_left]
      intro p h1 h2
      exact lt_asymm (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
    have hd2 : Disjoint ((F ×ˢ F).filter (fun p => p.1 = p.2))
        (((F ×ˢ F).filter (fun p => p.1 < p.2)) ∪
          ((F ×ˢ F).filter (fun p => p.2 < p.1))) := by
      rw [Finset.disjoint_left]
      intro p h1 h2
      have heq := (Finset.mem_filter.mp h1).2
      rcases Finset.mem_union.mp h2 with hlt | hgt
      · exact ne_of_lt (Finset.mem_filter.mp hlt).2 heq
      · exact ne_of_gt (Finset.mem_filter.mp hgt).2 heq
    have htot : F.card * F.card =
        F.card + 2 * ((F ×ˢ F).filter (fun p => p.1 < p.2)).card := by
      have hc := congrArg Finset.card hpart
      rw [Finset.card_product, Finset.card_union_of_disjoint hd2,
        Finset.card_union_of_disjoint hd1, hcard_diag, ← hcard_swap] at hc
      omega
    have hupper : ((F ×ˢ F).filter (fun p => p.1 < p.2)).card =
        ∑ i ∈ F, ∑ j ∈ F.filter (i < ·), (1 : ℕ) := by
      rw [Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_product]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_filter]
    have hch : 2 * F.card.choose 2 = F.card * (F.card - 1) := by
      rw [Nat.choose_two_right]
      have heven : 2 ∣ F.card * (F.card - 1) := (Nat.even_mul_pred_self F.card).two_dvd
      obtain ⟨t, ht⟩ := heven
      omega
    have hmul : F.card * F.card = F.card + F.card * (F.card - 1) := by
      cases hc : F.card with
      | zero => simp
      | succ k => simp [Nat.mul_add, Nat.add_mul, Nat.add_comm]
    omega
  calc ∑ i : Fin m, ∑ j ∈ Finset.univ.filter (i < ·), (if f i = f j then (1 : ℕ) else 0)
      = ∑ i : Fin m, ∑ x : Fin n,
          (if f i = x then ∑ j ∈ Finset.univ.filter (i < ·),
            (if f j = x then (1 : ℕ) else 0) else 0) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_ite_eq Finset.univ (f i)]
        simp only [Finset.mem_univ, ↓reduceIte]
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases h : f i = f j
        · simp [h]
        · simp [h, Ne.symm h]
    _ = ∑ x : Fin n, ∑ i : Fin m,
          (if f i = x then ∑ j ∈ Finset.univ.filter (i < ·),
            (if f j = x then (1 : ℕ) else 0) else 0) := Finset.sum_comm
    _ = ∑ x : Fin n, (Finset.univ.filter fun i : Fin m => f i = x).card.choose 2 := by
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [← Finset.sum_filter]
        have hinner : ∀ i : Fin m,
            ∑ j ∈ Finset.univ.filter (i < ·), (if f j = x then (1 : ℕ) else 0) =
              ∑ j ∈ (Finset.univ.filter fun k : Fin m => f k = x).filter (i < ·), (1 : ℕ) := by
          intro i
          rw [← Finset.sum_filter]
          congr 1
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact and_comm
        simp_rw [hinner]
        exact hsingle (Finset.univ.filter fun k : Fin m => f k = x)

/-! ### Structural Properties of Well-Formed `ThreeDM2Instance` and Reduction Snapshots -/

/-- Any well-formed nonempty `3DM-2` instance has `r ≥ 3`, `ℓ ≥ 2`, and `n ≥ 11`. -/
theorem wf_bounds {inst : ThreeDM2Instance} (hwf : inst.WellFormed)
    (hr : 0 < inst.numItems) :
    3 ≤ inst.numItems ∧ 2 ≤ inst.sets.length ∧ 11 ≤ jwdsReductionNumVerts inst := by
  have hwf' := ThreeDM2Instance.wellFormed_iff.mp hwf
  have hcnt0 : inst.sets.countP (tripleMemBool 0) = 2 := hwf'.2 0 hr
  have hlen2 : 2 ≤ inst.sets.length := by
    have := List.countP_le_length (l := inst.sets) (p := tripleMemBool 0)
    omega
  have hne : inst.sets ≠ [] := by intro h; rw [h] at hlen2; simp at hlen2
  obtain ⟨t, ht⟩ := List.exists_mem_of_ne_nil inst.sets hne
  have hvt := hwf'.1 t ht
  have hr3 : 3 ≤ inst.numItems := by omega
  have hn11 : 11 ≤ jwdsReductionNumVerts inst := by unfold jwdsReductionNumVerts; omega
  exact ⟨hr3, hlen2, hn11⟩

private theorem countP_zipIdx_fst {α : Type*} (l : List α) (p : α → Bool) (s : ℕ) :
    ((l.zipIdx s).countP fun q => p q.1) = l.countP p := by
  induction l generalizing s with
  | nil => simp
  | cons a t ih => simp only [List.zipIdx_cons, List.countP_cons, ih]

private theorem map_snd_zipIdx_aux' {α : Type*} (l : List α) (s : ℕ) :
    (l.zipIdx s).map Prod.snd = (List.range l.length).map (· + s) := by
  induction l generalizing s with
  | nil => simp
  | cons a t ih =>
    simp only [List.zipIdx_cons, List.map_cons, List.length_cons, List.range_succ_eq_map,
      List.map_map, ih, Nat.zero_add]
    congr 1
    refine List.map_congr_left fun x _ => ?_
    simp only [Function.comp_apply]
    omega

/-- In a well-formed `3DM-2` instance, `itemSetIndices inst.sets i` yields the exact two distinct
set indices `a, b < inst.sets.length` containing item `i`. -/
theorem itemSetIndices_spec {inst : ThreeDM2Instance} (hwf : inst.WellFormed)
    {i : ℕ} (hi : i < inst.numItems) :
    let a := (itemSetIndices inst.sets i).getD 0 0
    let b := (itemSetIndices inst.sets i).getD 1 0
    a < inst.sets.length ∧ b < inst.sets.length ∧ a ≠ b ∧
      ∀ j : Fin inst.sets.length, i ∈ tripleFinset inst.sets[j.val] ↔ j.val = a ∨ j.val = b := by
  have hwf' := ThreeDM2Instance.wellFormed_iff.mp hwf
  have hlen : (itemSetIndices inst.sets i).length = 2 := by
    unfold itemSetIndices
    rw [List.length_map, ← List.countP_eq_length_filter, countP_zipIdx_fst]
    exact hwf'.2 i hi
  have hsub : (itemSetIndices inst.sets i).Sublist (List.range inst.sets.length) := by
    have hmap : inst.sets.zipIdx.map Prod.snd = List.range inst.sets.length := by
      simpa using map_snd_zipIdx_aux' inst.sets 0
    rw [← hmap]
    exact List.filter_sublist.map Prod.snd
  have hnodup : (itemSetIndices inst.sets i).Nodup := List.nodup_range.sublist hsub
  have hmem : ∀ j, j ∈ itemSetIndices inst.sets i ↔
      ∃ hj : j < inst.sets.length, i ∈ tripleFinset inst.sets[j] := by
    intro j
    unfold itemSetIndices
    rw [List.mem_map]
    constructor
    · rintro ⟨⟨t, k⟩, hmemf, rfl⟩
      rw [List.mem_filter, List.mem_zipIdx_iff_getElem?, List.getElem?_eq_some_iff] at hmemf
      obtain ⟨⟨hk, hget⟩, htm⟩ := hmemf
      refine ⟨hk, ?_⟩
      rw [hget]
      exact (tripleMemBool_eq_true_iff i t).mp htm
    · rintro ⟨hj, htri⟩
      refine ⟨(inst.sets[j], j), ?_, rfl⟩
      rw [List.mem_filter, List.mem_zipIdx_iff_getElem?, List.getElem?_eq_some_iff]
      exact ⟨⟨hj, rfl⟩, (tripleMemBool_eq_true_iff i _).mpr htri⟩
  match heq : itemSetIndices inst.sets i with
  | [] => simp [heq] at hlen
  | [_] => simp [heq] at hlen
  | [x, y] =>
    simp only [List.getD_cons_zero, List.getD_cons_succ]
    rw [heq] at hnodup
    have hxy : x ≠ y := by simp only [List.nodup_cons, List.mem_singleton] at hnodup; exact hnodup.1
    have hx : x < inst.sets.length := ((hmem x).mp (by simp [heq])).1
    have hy : y < inst.sets.length := ((hmem y).mp (by simp [heq])).1
    refine ⟨hx, hy, hxy, fun j => ?_⟩
    have := hmem j.val
    rw [heq] at this
    simp only [List.mem_cons, List.not_mem_nil, or_false] at this
    exact ⟨fun h => this.mpr ⟨j.isLt, h⟩, fun h => (this.mp h).2⟩
  | _ :: _ :: _ :: _ => simp [heq] at hlen

/-- Total number of snapshots in `threeDM2ToJWDSNonempty inst` is `2 * r + q`. -/
theorem jwdsReductionSnapshots_length (inst : ThreeDM2Instance) :
    (jwdsReductionSnapshots inst).length = 2 * inst.numItems + jwdsReductionNumF inst := by
  unfold jwdsReductionSnapshots
  simp only [List.length_append, List.length_map, List.length_range, List.length_replicate]
  rw [← two_mul inst.numItems]

/-- Additive formula for `jwdsReductionNumVerts`. -/
theorem jwdsReductionNumVerts_eq_add (inst : ThreeDM2Instance) :
    jwdsReductionNumVerts inst = 2 * inst.sets.length + inst.numItems + 4 :=
  rfl

/-- Vertex index `4 + i` is in bounds for `i < inst.numItems`. -/
theorem lt_jwdsReductionNumVerts_w {inst : ThreeDM2Instance} {i : ℕ} (hi : i < inst.numItems) :
    4 + i < jwdsReductionNumVerts inst := by
  unfold jwdsReductionNumVerts; omega

/-- Vertex index `4 + r + j` is in bounds for `j < inst.sets.length`. -/
theorem lt_jwdsReductionNumVerts_v {inst : ThreeDM2Instance} {j : ℕ} (hj : j < inst.sets.length) :
    4 + inst.numItems + j < jwdsReductionNumVerts inst := by
  unfold jwdsReductionNumVerts; omega

/-- Vertex index `4 + r + ℓ + j` is in bounds for `j < inst.sets.length`. -/
theorem lt_jwdsReductionNumVerts_v' {inst : ThreeDM2Instance} {j : ℕ} (hj : j < inst.sets.length) :
    4 + inst.numItems + inst.sets.length + j < jwdsReductionNumVerts inst := by
  unfold jwdsReductionNumVerts; omega

/-- Product formula for `jwdsReductionNumF`. -/
theorem jwdsReductionNumF_eq_mul (inst : ThreeDM2Instance) :
    jwdsReductionNumF inst = 2 * inst.numItems * jwdsReductionNumVerts inst ^ 4 :=
  rfl

/-- `jwdsReductionNumF inst > 0` whenever `inst.numItems > 0`. -/
theorem jwdsReductionNumF_pos {inst : ThreeDM2Instance} (hr : 0 < inst.numItems) :
    0 < jwdsReductionNumF inst := by
  unfold jwdsReductionNumF
  have hnv : 0 < jwdsReductionNumVerts inst := by unfold jwdsReductionNumVerts; omega
  exact Nat.mul_pos (by omega) (Nat.pow_pos hnv)

/-- Rational division formula for `jwdsReductionLam`. -/
theorem jwdsReductionLam_eq_div (inst : ThreeDM2Instance) :
    jwdsReductionLam inst = (11 : ℚ) / (20 * (jwdsReductionNumF inst : ℚ)) :=
  rfl

/-- `jwdsReductionLam inst > 0` whenever `inst.numItems > 0`. -/
theorem jwdsReductionLam_pos {inst : ThreeDM2Instance} (hr : 0 < inst.numItems) :
    0 < jwdsReductionLam inst := by
  have hq : (0 : ℚ) < (jwdsReductionNumF inst : ℚ) := by
    exact_mod_cast jwdsReductionNumF_pos hr
  unfold jwdsReductionLam
  positivity

/-- Exact product `(jwdsReductionNumF inst : ℚ) * jwdsReductionLam inst = 11 / 20`. -/
theorem jwdsReductionNumF_mul_lam {inst : ThreeDM2Instance} (hr : 0 < inst.numItems) :
    (jwdsReductionNumF inst : ℚ) * jwdsReductionLam inst = 11 / 20 := by
  have hq : (0 : ℚ) < (jwdsReductionNumF inst : ℚ) := by
    exact_mod_cast jwdsReductionNumF_pos hr
  unfold jwdsReductionLam
  field_simp [hq.ne']

/-- Binomial form of `jwdsReductionT1`. -/
theorem jwdsReductionT1_eq_choose (inst : ThreeDM2Instance) :
    jwdsReductionT1 inst =
      (jwdsReductionNumF inst : ℚ) * (3 / 4) +
        jwdsReductionLam inst * ((jwdsReductionNumF inst).choose 2 : ℚ) := by
  unfold jwdsReductionT1
  rw [choose_two_cast_rat (jwdsReductionNumF inst)]

/-- Binomial form of `jwdsReductionT3`. -/
theorem jwdsReductionT3_eq_choose (inst : ThreeDM2Instance) :
    jwdsReductionT3 inst =
      jwdsReductionLam inst * ((3 / 5 : ℚ) * (((2 * inst.numItems).choose 2 : ℕ) : ℚ) +
        (2 / 5 : ℚ) * ((inst.numItems : ℚ) + 3 * (inst.target : ℚ))) := by
  unfold jwdsReductionT3
  have hch := choose_two_cast_rat (2 * inst.numItems)
  push_cast at hch
  rw [hch]
  ring

/-- `jwdsReductionT3` is strictly increasing in the target matching size when `r > 0`. -/
theorem jwdsReductionT3_lt_succ (r : ℕ) (sets : List ItemTriple) (p : ℕ) (hr : 0 < r) :
    jwdsReductionT3 ⟨r, sets, p⟩ < jwdsReductionT3 ⟨r, sets, p + 1⟩ := by
  have hlam : 0 < jwdsReductionLam ⟨r, sets, p⟩ := jwdsReductionLam_pos hr
  have hlam_eq : jwdsReductionLam ⟨r, sets, p + 1⟩ = jwdsReductionLam ⟨r, sets, p⟩ := rfl
  unfold jwdsReductionT3
  rw [hlam_eq]
  push_cast
  linarith

/-- On any nonempty instance, the repaired threshold `jwdsReductionT3` is strictly smaller than
the `/5`-scaled Eq. (1) variant `eqCondScaledT3`. -/
theorem jwdsReductionT3_lt_eqCondScaledT3 {inst : ThreeDM2Instance} (hr : 0 < inst.numItems) :
    jwdsReductionT3 inst < eqCondScaledT3 inst := by
  have hlam : 0 < jwdsReductionLam inst := jwdsReductionLam_pos hr
  have hrq : (0 : ℚ) < (inst.numItems : ℚ) := by exact_mod_cast hr
  have hpq : (0 : ℚ) ≤ (inst.target : ℚ) := Nat.cast_nonneg _
  unfold jwdsReductionT3 eqCondScaledT3
  nlinarith

/-- On any nonempty instance, `eqCondScaledT3` is strictly smaller than literal printed
`eqCondLiteralT3`. -/
theorem eqCondScaledT3_lt_eqCondLiteralT3 {inst : ThreeDM2Instance} (hr : 0 < inst.numItems)
    (hr2 : 2 ≤ inst.numItems) :
    eqCondScaledT3 inst < eqCondLiteralT3 inst := by
  have hlam : 0 < jwdsReductionLam inst := jwdsReductionLam_pos hr
  have hr2q : (2 : ℚ) ≤ (inst.numItems : ℚ) := by exact_mod_cast hr2
  have hpq : (0 : ℚ) ≤ (inst.target : ℚ) := Nat.cast_nonneg _
  unfold eqCondScaledT3 eqCondLiteralT3
  have hpos_pair : (0 : ℚ) < (2 * (inst.numItems : ℚ)) * (2 * (inst.numItems : ℚ) - 1) / 2 := by
    nlinarith
  nlinarith

/-- Reduction branch for ill-formed `3DM-2` instances. -/
theorem threeDM2ToJWDS_of_not_wellFormed {inst : ThreeDM2Instance} (h : ¬inst.WellFormed) :
    threeDM2ToJWDS inst = trivialNoJWDS := by
  unfold threeDM2ToJWDS
  have hwfB : inst.wellFormedBool = false := by
    cases hb : inst.wellFormedBool with
    | false => rfl
    | true => exact False.elim (h (inst.wellFormedBool_eq_true_iff.mp hb))
  simp [hwfB]

/-- Reduction branch for well-formed empty `3DM-2` instances (`numItems = 0`). -/
theorem threeDM2ToJWDS_of_zero {inst : ThreeDM2Instance} (hwf : inst.WellFormed)
    (hr : inst.numItems = 0) :
    threeDM2ToJWDS inst = if inst.target = 0 then trivialYesJWDS else trivialNoJWDS := by
  unfold threeDM2ToJWDS
  have hwfB : inst.wellFormedBool = true := inst.wellFormedBool_eq_true_iff.mpr hwf
  simp [hwfB, hr]

/-- Reduction branch for well-formed nonempty `3DM-2` instances (`numItems > 0`). -/
theorem threeDM2ToJWDS_of_pos {inst : ThreeDM2Instance} (hwf : inst.WellFormed)
    (hr : 0 < inst.numItems) :
    threeDM2ToJWDS inst = threeDM2ToJWDSNonempty inst := by
  unfold threeDM2ToJWDS
  have hwfB : inst.wellFormedBool = true := inst.wellFormedBool_eq_true_iff.mpr hwf
  have hne : inst.numItems ≠ 0 := Nat.ne_of_gt hr
  simp [hwfB, hne]

private theorem star5_adj_of_list {inst : JWDSInstance} (idx : Fin inst.snapshots.length)
    (hn : 4 ≤ inst.numVertices) {w va vb : ℕ}
    (hw : w < inst.numVertices) (hva : va < inst.numVertices) (hvb : vb < inst.numVertices)
    (hw4 : 4 ≤ w) (hva4 : 4 ≤ va) (hvb4 : 4 ≤ vb)
    (hget : inst.snapshots[idx.val] = [(0, 1), (0, 2), (w, 0), (va, 0), (vb, 0)])
    (u v : Fin inst.numVertices) :
    (inst.snapshotGraph idx).Adj u v ↔
      (u = ⟨0, by omega⟩ ∧
        v ∈ ({⟨1, by omega⟩, ⟨2, by omega⟩, ⟨w, hw⟩, ⟨va, hva⟩, ⟨vb, hvb⟩} :
          Finset (Fin inst.numVertices))) ∨
      (v = ⟨0, by omega⟩ ∧
        u ∈ ({⟨1, by omega⟩, ⟨2, by omega⟩, ⟨w, hw⟩, ⟨va, hva⟩, ⟨vb, hvb⟩} :
          Finset (Fin inst.numVertices))) := by
  rw [JWDSInstance.snapshotGraph_adj, hget]
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq,
    Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, ne_eq]
  constructor
  · rintro ⟨_, h | h⟩
    · rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨h1, Or.inl h2⟩
      · exact Or.inl ⟨h1, Or.inr (Or.inl h2)⟩
      · exact Or.inr ⟨h2, Or.inr (Or.inr (Or.inl h1))⟩
      · exact Or.inr ⟨h2, Or.inr (Or.inr (Or.inr (Or.inl h1)))⟩
      · exact Or.inr ⟨h2, Or.inr (Or.inr (Or.inr (Or.inr h1)))⟩
    · rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inr ⟨h1, Or.inl h2⟩
      · exact Or.inr ⟨h1, Or.inr (Or.inl h2)⟩
      · exact Or.inl ⟨h2, Or.inr (Or.inr (Or.inl h1))⟩
      · exact Or.inl ⟨h2, Or.inr (Or.inr (Or.inr (Or.inl h1)))⟩
      · exact Or.inl ⟨h2, Or.inr (Or.inr (Or.inr (Or.inr h1)))⟩
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · rcases h2 with h2 | h2 | h2 | h2 | h2
      · exact ⟨by omega, Or.inl (Or.inl ⟨h1, h2⟩)⟩
      · exact ⟨by omega, Or.inl (Or.inr (Or.inl ⟨h1, h2⟩))⟩
      · exact ⟨by omega, Or.inr (Or.inr (Or.inr (Or.inl ⟨h2, h1⟩)))⟩
      · exact ⟨by omega, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h2, h1⟩))))⟩
      · exact ⟨by omega, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h2, h1⟩))))⟩
    · rcases h2 with h2 | h2 | h2 | h2 | h2
      · exact ⟨by omega, Or.inr (Or.inl ⟨h1, h2⟩)⟩
      · exact ⟨by omega, Or.inr (Or.inr (Or.inl ⟨h1, h2⟩))⟩
      · exact ⟨by omega, Or.inl (Or.inr (Or.inr (Or.inl ⟨h2, h1⟩)))⟩
      · exact ⟨by omega, Or.inl (Or.inr (Or.inr (Or.inr (Or.inl ⟨h2, h1⟩))))⟩
      · exact ⟨by omega, Or.inl (Or.inr (Or.inr (Or.inr (Or.inr ⟨h2, h1⟩))))⟩

/-- Adjacency characterization for snapshot `G_i` (`i < r`). -/
theorem snapshotGraph_adj_G {inst : ThreeDM2Instance} (hwf : inst.WellFormed)
    (hr : 0 < inst.numItems) (i : Fin inst.numItems) :
    have hn : 4 ≤ jwdsReductionNumVerts inst := by have := (wf_bounds hwf hr).2.2; omega
    have hsp := itemSetIndices_spec hwf i.isLt
    let a := (itemSetIndices inst.sets i.val).getD 0 0
    let b := (itemSetIndices inst.sets i.val).getD 1 0
    let idx : Fin (threeDM2ToJWDSNonempty inst).snapshots.length :=
      ⟨i.val, by rw [show (threeDM2ToJWDSNonempty inst).snapshots.length = _ from
        jwdsReductionSnapshots_length inst]; omega⟩
    let L : Finset (Fin (jwdsReductionNumVerts inst)) :=
      {⟨1, by omega⟩, ⟨2, by omega⟩, ⟨4 + i.val, lt_jwdsReductionNumVerts_w i.isLt⟩,
       ⟨4 + inst.numItems + a, lt_jwdsReductionNumVerts_v hsp.1⟩,
       ⟨4 + inst.numItems + b, lt_jwdsReductionNumVerts_v hsp.2.1⟩}
    ∀ u v : Fin (jwdsReductionNumVerts inst),
      ((threeDM2ToJWDSNonempty inst).snapshotGraph idx).Adj u v ↔
        (u = ⟨0, by omega⟩ ∧ v ∈ L) ∨ (v = ⟨0, by omega⟩ ∧ u ∈ L) := by
  intro hn hsp a b idx L u v
  have hget : (threeDM2ToJWDSNonempty inst).snapshots[idx.val] =
      [(0, 1), (0, 2), (4 + i.val, 0), (4 + inst.numItems + a, 0), (4 + inst.numItems + b, 0)] := by
    change (jwdsReductionSnapshots inst)[i.val]'(by rw [jwdsReductionSnapshots_length]; omega) = _
    unfold jwdsReductionSnapshots
    rw [List.getElem_append_left
        (by simp only [List.length_append, List.length_map, List.length_range]; omega),
      List.getElem_append_left (by simp only [List.length_map, List.length_range]; omega),
      List.getElem_map, List.getElem_range]
    rfl
  exact star5_adj_of_list idx hn (lt_jwdsReductionNumVerts_w i.isLt)
    (lt_jwdsReductionNumVerts_v hsp.1) (lt_jwdsReductionNumVerts_v hsp.2.1)
    (by omega) (by omega) (by omega) hget u v

/-- Adjacency characterization for snapshot `G'_i` (`r + i`). -/
theorem snapshotGraph_adj_G' {inst : ThreeDM2Instance} (hwf : inst.WellFormed)
    (hr : 0 < inst.numItems) (i : Fin inst.numItems) :
    have hn : 4 ≤ jwdsReductionNumVerts inst := by have := (wf_bounds hwf hr).2.2; omega
    have hsp := itemSetIndices_spec hwf i.isLt
    let a := (itemSetIndices inst.sets i.val).getD 0 0
    let b := (itemSetIndices inst.sets i.val).getD 1 0
    let idx : Fin (threeDM2ToJWDSNonempty inst).snapshots.length :=
      ⟨inst.numItems + i.val, by rw [show (threeDM2ToJWDSNonempty inst).snapshots.length = _ from
        jwdsReductionSnapshots_length inst]; omega⟩
    let L : Finset (Fin (jwdsReductionNumVerts inst)) :=
      {⟨1, by omega⟩, ⟨2, by omega⟩, ⟨4 + i.val, lt_jwdsReductionNumVerts_w i.isLt⟩,
       ⟨4 + inst.numItems + inst.sets.length + a, lt_jwdsReductionNumVerts_v' hsp.1⟩,
       ⟨4 + inst.numItems + inst.sets.length + b, lt_jwdsReductionNumVerts_v' hsp.2.1⟩}
    ∀ u v : Fin (jwdsReductionNumVerts inst),
      ((threeDM2ToJWDSNonempty inst).snapshotGraph idx).Adj u v ↔
        (u = ⟨0, by omega⟩ ∧ v ∈ L) ∨ (v = ⟨0, by omega⟩ ∧ u ∈ L) := by
  intro hn hsp a b idx L u v
  have hget : (threeDM2ToJWDSNonempty inst).snapshots[idx.val] =
      [(0, 1), (0, 2), (4 + i.val, 0),
       (4 + inst.numItems + inst.sets.length + a, 0),
       (4 + inst.numItems + inst.sets.length + b, 0)] := by
    change (jwdsReductionSnapshots inst)[inst.numItems + i.val]'(by
      rw [jwdsReductionSnapshots_length]; omega) = _
    unfold jwdsReductionSnapshots
    rw [List.getElem_append_left
        (by simp only [List.length_append, List.length_map, List.length_range]; omega),
      List.getElem_append_right (by simp only [List.length_map, List.length_range]; omega)]
    simp only [List.length_map, List.length_range, Nat.add_sub_cancel_left, List.getElem_map,
      List.getElem_range]
    rfl
  exact star5_adj_of_list idx hn (lt_jwdsReductionNumVerts_w i.isLt)
    (lt_jwdsReductionNumVerts_v' hsp.1) (lt_jwdsReductionNumVerts_v' hsp.2.1)
    (by omega) (by omega) (by omega) hget u v

/-- Adjacency characterization for auxiliary snapshot `F_j` (`2*r + j`). -/
theorem snapshotGraph_adj_F {inst : ThreeDM2Instance} (hwf : inst.WellFormed)
    (hr : 0 < inst.numItems) (j : Fin (jwdsReductionNumF inst)) :
    have hn : 4 ≤ jwdsReductionNumVerts inst := by have := (wf_bounds hwf hr).2.2; omega
    let idx : Fin (threeDM2ToJWDSNonempty inst).snapshots.length :=
      ⟨2 * inst.numItems + j.val, by
        rw [show (threeDM2ToJWDSNonempty inst).snapshots.length = _ from
          jwdsReductionSnapshots_length inst]; omega⟩
    let L : Finset (Fin (jwdsReductionNumVerts inst)) :=
      {⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩}
    ∀ u v : Fin (jwdsReductionNumVerts inst),
      ((threeDM2ToJWDSNonempty inst).snapshotGraph idx).Adj u v ↔
        (u = ⟨0, by omega⟩ ∧ v ∈ L) ∨ (v = ⟨0, by omega⟩ ∧ u ∈ L) := by
  intro hn idx L u v
  have hget : (threeDM2ToJWDSNonempty inst).snapshots[idx.val] = starSnapshotF := by
    change (jwdsReductionSnapshots inst)[2 * inst.numItems + j.val]'(by
      rw [jwdsReductionSnapshots_length]; omega) = _
    unfold jwdsReductionSnapshots
    rw [List.getElem_append_right
      (by simp only [List.length_append, List.length_map, List.length_range]; omega),
      List.getElem_replicate]
  have h_adj : ((threeDM2ToJWDSNonempty inst).snapshotGraph idx).Adj u v ↔
      u ≠ v ∧ ((u.val, v.val) ∈ (threeDM2ToJWDSNonempty inst).snapshots[idx.val] ∨
        (v.val, u.val) ∈ (threeDM2ToJWDSNonempty inst).snapshots[idx.val]) :=
    JWDSInstance.snapshotGraph_adj (threeDM2ToJWDSNonempty inst) idx
  rw [h_adj, hget]
  unfold starSnapshotF
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq,
    Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, ne_eq, L]
  constructor
  · rintro ⟨_, h | h⟩
    · rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨h1, Or.inl h2⟩
      · exact Or.inl ⟨h1, Or.inr (Or.inl h2)⟩
      · exact Or.inl ⟨h1, Or.inr (Or.inr h2)⟩
    · rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inr ⟨h1, Or.inl h2⟩
      · exact Or.inr ⟨h1, Or.inr (Or.inl h2)⟩
      · exact Or.inr ⟨h1, Or.inr (Or.inr h2)⟩
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · rcases h2 with h2 | h2 | h2
      · exact ⟨by omega, Or.inl (Or.inl ⟨h1, h2⟩)⟩
      · exact ⟨by omega, Or.inl (Or.inr (Or.inl ⟨h1, h2⟩))⟩
      · exact ⟨by omega, Or.inl (Or.inr (Or.inr ⟨h1, h2⟩))⟩
    · rcases h2 with h2 | h2 | h2
      · exact ⟨by omega, Or.inr (Or.inl ⟨h1, h2⟩)⟩
      · exact ⟨by omega, Or.inr (Or.inr (Or.inl ⟨h1, h2⟩))⟩
      · exact ⟨by omega, Or.inr (Or.inr (Or.inr ⟨h1, h2⟩))⟩

/-- The 3 non-`Z` candidate leaves for snapshot `k < 2r` in `threeDM2ToJWDSNonempty inst`. -/
@[expose] def allowedLeaves {inst : ThreeDM2Instance} (hwf : inst.WellFormed)
    (k : Fin (2 * inst.numItems)) : Finset (Fin (jwdsReductionNumVerts inst)) :=
  if hk : k.val < inst.numItems then
    have hsp := itemSetIndices_spec hwf hk
    let a := (itemSetIndices inst.sets k.val).getD 0 0
    let b := (itemSetIndices inst.sets k.val).getD 1 0
    {⟨4 + k.val, by unfold jwdsReductionNumVerts; omega⟩,
     ⟨4 + inst.numItems + a, by unfold jwdsReductionNumVerts; omega⟩,
     ⟨4 + inst.numItems + b, by unfold jwdsReductionNumVerts; omega⟩}
  else
    have hi : k.val - inst.numItems < inst.numItems := by omega
    have hsp := itemSetIndices_spec hwf hi
    let a := (itemSetIndices inst.sets (k.val - inst.numItems)).getD 0 0
    let b := (itemSetIndices inst.sets (k.val - inst.numItems)).getD 1 0
    {⟨4 + (k.val - inst.numItems), by unfold jwdsReductionNumVerts; omega⟩,
     ⟨4 + inst.numItems + inst.sets.length + a, by unfold jwdsReductionNumVerts; omega⟩,
     ⟨4 + inst.numItems + inst.sets.length + b, by unfold jwdsReductionNumVerts; omega⟩}

/-- Every allowed leaf for snapshot `k < 2r` has vertex index `≥ 4`. -/
theorem allowedLeaves_ge_four {inst : ThreeDM2Instance} (hwf : inst.WellFormed)
    (k : Fin (2 * inst.numItems)) {t : Fin (jwdsReductionNumVerts inst)}
    (ht : t ∈ allowedLeaves hwf k) : 4 ≤ t.val := by
  unfold allowedLeaves at ht
  split_ifs at ht with hk
  · simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl <;> (dsimp only; omega)
  · simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl <;> (dsimp only; omega)

/-- Snapshot graph `i` of `threeDM2ToJWDSNonempty inst`, typed directly on
`Fin (jwdsReductionNumVerts inst)`. -/
@[expose] def redSnapGraph (inst : ThreeDM2Instance)
    (i : Fin (threeDM2ToJWDSNonempty inst).snapshots.length) :
    SimpleGraph (Fin (jwdsReductionNumVerts inst)) :=
  (threeDM2ToJWDSNonempty inst).snapshotGraph i

/-- Computable decidability of adjacency in `redSnapGraph`. -/
scoped instance instDecidableRelRedSnapGraph (inst : ThreeDM2Instance)
    (i : Fin (threeDM2ToJWDSNonempty inst).snapshots.length) :
    DecidableRel (redSnapGraph inst i).Adj :=
  JWDSInstance.instDecidableRelSnapshotGraph (threeDM2ToJWDSNonempty inst) i

/-- Exact score formula for any canonical subgraph sequence determined by
`chosen : Fin (2 * r) → Fin n` with `chosen k ∈ allowedLeaves hwf k` and `Q_j = Z`. -/
theorem canonical_score_eq {inst : ThreeDM2Instance} (hwf : inst.WellFormed)
    (hr : 0 < inst.numItems)
    {chosen : Fin (2 * inst.numItems) → Fin (jwdsReductionNumVerts inst)}
    (hchosen : ∀ k, chosen k ∈ allowedLeaves hwf k) :
    have hn4 : 4 ≤ jwdsReductionNumVerts inst := by have := (wf_bounds hwf hr).2.2; omega
    let z0 : Fin (jwdsReductionNumVerts inst) := ⟨0, by omega⟩
    let z1 : Fin (jwdsReductionNumVerts inst) := ⟨1, by omega⟩
    let z2 : Fin (jwdsReductionNumVerts inst) := ⟨2, by omega⟩
    let z3 : Fin (jwdsReductionNumVerts inst) := ⟨3, by omega⟩
    let S : Fin (threeDM2ToJWDSNonempty inst).snapshots.length →
        Finset (Fin (jwdsReductionNumVerts inst)) := fun idx =>
      if h : idx.val < 2 * inst.numItems then {z0, z1, z2, chosen ⟨idx.val, h⟩}
      else {z0, z1, z2, z3}
    jwdsScoreRat (threeDM2ToJWDSNonempty inst).snapshotGraph S (jwdsReductionLam inst) =
      jwdsReductionT1 inst + jwdsReductionT2 inst +
        jwdsReductionLam inst * ((3 / 5 : ℚ) * (((2 * inst.numItems).choose 2 : ℕ) : ℚ) +
          (2 / 5 : ℚ) * ∑ x : Fin (jwdsReductionNumVerts inst),
            (((Finset.univ.filter fun k : Fin (2 * inst.numItems) => chosen k = x).card.choose 2 :
              ℕ) : ℚ)) := by
  intro hn4 z0 z1 z2 z3 S
  have hlen : 2 * inst.numItems + jwdsReductionNumF inst =
      (threeDM2ToJWDSNonempty inst).snapshots.length :=
    (jwdsReductionSnapshots_length inst).symm
  let n := jwdsReductionNumVerts inst
  let r := inst.numItems
  let ℓ := inst.sets.length
  let q := jwdsReductionNumF inst
  let lam := jwdsReductionLam inst
  let Z : Finset (Fin n) := {z0, z1, z2, z3}
  let S2 : Fin (2 * r + q) → Finset (Fin n) := fun k => S (Fin.cast hlen k)
  change jwdsScoreRat (redSnapGraph inst) S lam =
    jwdsReductionT1 inst + jwdsReductionT2 inst +
      lam * ((3 / 5 : ℚ) * (((2 * r).choose 2 : ℕ) : ℚ) +
        (2 / 5 : ℚ) * ∑ x : Fin n,
          (((Finset.univ.filter fun k : Fin (2 * r) => chosen k = x).card.choose 2 : ℕ) : ℚ))
  have hscore0 : jwdsScoreRat (redSnapGraph inst) S lam =
      jwdsScoreRat (fun k : Fin (2 * r + q) => redSnapGraph inst (Fin.cast hlen k)) S2 lam := by
    rw [jwdsScoreRat_eq, jwdsScoreRat_eq, totalDensityRat_cast hlen, jaccardSumRat_cast hlen]
  have hq_pos : 0 < jwdsReductionNumF inst := by
    unfold jwdsReductionNumF
    have : 0 < (jwdsReductionNumVerts inst) ^ 4 := by positivity
    exact Nat.mul_pos (by omega) this
  have hq_pos_q : (0 : ℚ) < (jwdsReductionNumF inst : ℚ) := by exact_mod_cast hq_pos
  have hqlam : (q : ℚ) * lam = 11 / 20 := by
    dsimp only [q, lam]; unfold jwdsReductionLam
    field_simp [hq_pos_q.ne']
  rw [hscore0, jwdsScoreRat_split _ S2 lam]
  have hB : (fun j : Fin q => S2 (j.natAdd (2 * r))) = fun _ => Z := by
    funext j
    have hnot : ¬(Fin.cast hlen (j.natAdd (2 * r))).val < 2 * inst.numItems := by
      simp [Fin.cast, Fin.natAdd, r]
    dsimp only [S2, S]
    simp only [hnot, ↓reduceDIte]
    rfl
  have hB' : ∀ j : Fin q, S2 (j.natAdd (2 * r)) = Z := fun j => congrFun hB j
  rw [hB, jaccardSumRat_const]
  have hdensF : totalDensityRat
        (fun j : Fin q => redSnapGraph inst (Fin.cast hlen (j.natAdd (2 * r)))) (fun _ => Z) =
      (q : ℚ) * (3 / 4) := by
    rw [totalDensityRat_eq_sum]
    have hterm : ∀ j : Fin q,
        subgraphDensityRat (redSnapGraph inst (Fin.cast hlen (j.natAdd (2 * r)))) Z = 3 / 4 := by
      intro j
      have hidx : Fin.cast hlen (j.natAdd (2 * r)) = ⟨2 * r + j.val, by rw [← hlen]; omega⟩ :=
        Fin.ext (by simp [Fin.cast, Fin.natAdd])
      rw [hidx]
      exact subgraphDensityRat_star3_eq hn4 (redSnapGraph inst _) (snapshotGraph_adj_F hwf hr j)
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hT1 : jwdsReductionT1 inst = (q : ℚ) * (3 / 4) + lam * (q.choose 2 : ℚ) := by
    unfold jwdsReductionT1; rw [choose_two_cast_rat q]
  have hS2k : ∀ k : Fin (2 * r), S2 (k.castAdd q) = {z0, z1, z2, chosen k} := by
    intro k
    have hlt : (Fin.cast hlen (k.castAdd q)).val < 2 * inst.numItems := by
      simp [Fin.cast, Fin.castAdd, r]
    dsimp only [S2, S]
    simp only [hlt, ↓reduceDIte]
    rfl
  have hT2 : totalDensityRat
        (fun k : Fin (2 * r) => redSnapGraph inst (Fin.cast hlen (k.castAdd q)))
        (fun k => S2 (k.castAdd q)) +
      lam * ∑ k : Fin (2 * r), ∑ _j : Fin q, jaccard (S2 (k.castAdd q)) Z =
      jwdsReductionT2 inst := by
    rw [totalDensityRat_eq_sum]
    simp_rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Finset.mul_sum, ← Finset.sum_add_distrib]
    have hterm : ∀ k : Fin (2 * r),
        subgraphDensityRat (redSnapGraph inst (Fin.cast hlen (k.castAdd q))) (S2 (k.castAdd q)) +
          lam * ((q : ℚ) * jaccard (S2 (k.castAdd q)) Z) = 27 / 25 := by
      intro k
      have hmul : lam * ((q : ℚ) * jaccard (S2 (k.castAdd q)) Z) =
          (11 / 20 : ℚ) * jaccard (S2 (k.castAdd q)) Z := by
        calc lam * ((q : ℚ) * jaccard (S2 (k.castAdd q)) Z)
            = ((q : ℚ) * lam) * jaccard (S2 (k.castAdd q)) Z := by ring
          _ = _ := by rw [hqlam]
      rw [hmul, hS2k k]
      by_cases hk : k.val < inst.numItems
      · have hidx : Fin.cast hlen (k.castAdd q) = ⟨k.val, by rw [← hlen]; omega⟩ :=
          Fin.ext (by simp [Fin.cast, Fin.castAdd])
        rw [hidx]
        have hadj := snapshotGraph_adj_G hwf hr ⟨k.val, hk⟩
        have ht' : chosen k ∈ ({⟨4 + k.val, by dsimp [n]; unfold jwdsReductionNumVerts; omega⟩,
            ⟨4 + inst.numItems + (itemSetIndices inst.sets k.val).getD 0 0,
              by have := (itemSetIndices_spec hwf hk).1
                 dsimp [n]; unfold jwdsReductionNumVerts; omega⟩,
            ⟨4 + inst.numItems + (itemSetIndices inst.sets k.val).getD 1 0,
              by have := (itemSetIndices_spec hwf hk).2.1
                 dsimp [n]; unfold jwdsReductionNumVerts; omega⟩} : Finset (Fin n)) := by
          have := hchosen k; unfold allowedLeaves at this; simpa [hk] using this
        exact localVal_star5_eq hn4 (redSnapGraph inst _) (by dsimp; omega) (by dsimp; omega)
          (by dsimp; omega) hadj ht'
      · have hi : k.val - inst.numItems < inst.numItems := by dsimp [r] at k; omega
        have hidx : Fin.cast hlen (k.castAdd q) =
            ⟨inst.numItems + (k.val - inst.numItems), by rw [← hlen]; omega⟩ :=
          Fin.ext (by simp [Fin.cast, Fin.castAdd]; omega)
        rw [hidx]
        have hadj := snapshotGraph_adj_G' hwf hr ⟨k.val - inst.numItems, hi⟩
        have ht' : chosen k ∈ ({⟨4 + (k.val - inst.numItems),
              by dsimp [n]; unfold jwdsReductionNumVerts; omega⟩,
            ⟨4 + inst.numItems + ℓ + (itemSetIndices inst.sets (k.val - inst.numItems)).getD 0 0,
              by have := (itemSetIndices_spec hwf hi).1
                 dsimp [n, ℓ]; unfold jwdsReductionNumVerts; omega⟩,
            ⟨4 + inst.numItems + ℓ + (itemSetIndices inst.sets (k.val - inst.numItems)).getD 1 0,
              by have := (itemSetIndices_spec hwf hi).2.1
                 dsimp [n, ℓ]; unfold jwdsReductionNumVerts; omega⟩} : Finset (Fin n)) := by
          have := hchosen k; unfold allowedLeaves at this; simpa [hk] using this
        exact localVal_star5_eq hn4 (redSnapGraph inst _) (by dsimp; omega) (by dsimp; omega)
          (by dsimp; omega) hadj ht'
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    unfold jwdsReductionT2; dsimp only [r]; push_cast; ring
  have hJ_pair : ∀ k₁ k₂ : Fin (2 * r),
      jaccard (S2 (k₁.castAdd q)) (S2 (k₂.castAdd q)) =
        3 / 5 + (2 / 5 : ℚ) * (if chosen k₁ = chosen k₂ then (1 : ℚ) else 0) := by
    intro k₁ k₂
    rw [hS2k k₁, hS2k k₂]
    by_cases heq : chosen k₁ = chosen k₂
    · rw [heq, jaccard_self]; norm_num
    · simp only [heq, ↓reduceIte]
      have hc1 := allowedLeaves_ge_four hwf k₁ (hchosen k₁)
      have hc2 := allowedLeaves_ge_four hwf k₂ (hchosen k₂)
      have hinter : ({z0, z1, z2, chosen k₁} : Finset (Fin n)) ∩ {z0, z1, z2, chosen k₂} =
          {z0, z1, z2} := by
        ext x; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | rfl | rfl | rfl, hx2⟩
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr rfl)
          · rcases hx2 with h | h | h | h
            · have := congrArg Fin.val h; dsimp [z0] at this; omega
            · have := congrArg Fin.val h; dsimp [z1] at this; omega
            · have := congrArg Fin.val h; dsimp [z2] at this; omega
            · exact False.elim (heq h)
        · rintro (rfl | rfl | rfl) <;> tauto
      have hunion : ({z0, z1, z2, chosen k₁} : Finset (Fin n)) ∪ {z0, z1, z2, chosen k₂} =
          {z0, z1, z2, chosen k₁, chosen k₂} := by
        ext x; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; tauto
      have hneU : (({z0, z1, z2, chosen k₁} : Finset (Fin n)) ∪
          {z0, z1, z2, chosen k₂}).Nonempty := ⟨z0, Finset.mem_union_left _ (by simp)⟩
      have hic : ({z0, z1, z2} : Finset (Fin n)).card = 3 :=
        card_three_distinct (by simp [z0, z1]) (by simp [z0, z2]) (by simp [z1, z2])
      have huc : ({z0, z1, z2, chosen k₁, chosen k₂} : Finset (Fin n)).card = 5 :=
        card_five_distinct (by simp [z0, z1]) (by simp [z0, z2])
          (by intro h; have := congrArg Fin.val h; dsimp [z0] at this; omega)
          (by intro h; have := congrArg Fin.val h; dsimp [z0] at this; omega)
          (by simp [z1, z2])
          (by intro h; have := congrArg Fin.val h; dsimp [z1] at this; omega)
          (by intro h; have := congrArg Fin.val h; dsimp [z1] at this; omega)
          (by intro h; have := congrArg Fin.val h; dsimp [z2] at this; omega)
          (by intro h; have := congrArg Fin.val h; dsimp [z2] at this; omega) heq
      rw [jaccard_eq_div hneU, hinter, hunion, hic, huc]; norm_num
  have hJS : jaccardSumRat (fun k : Fin (2 * r) => S2 (k.castAdd q)) =
      (3 / 5 : ℚ) * (((2 * r).choose 2 : ℕ) : ℚ) +
        (2 / 5 : ℚ) * ∑ x : Fin n,
          (((Finset.univ.filter fun k : Fin (2 * r) => chosen k = x).card.choose 2 : ℕ) : ℚ) := by
    rw [jaccardSumRat_eq_sum]
    simp_rw [hJ_pair, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hconst35 :
        ∑ k₁ : Fin (2 * r), ∑ _k₂ ∈ Finset.univ.filter (k₁ < ·), (3 / 5 : ℚ) =
          (3 / 5 : ℚ) * (((2 * r).choose 2 : ℕ) : ℚ) := by
      have h1 := jaccardSumRat_const (V := Fin n) (k := 2 * r) (∅ : Finset (Fin n))
      rw [jaccardSumRat_eq_sum] at h1
      simp only [jaccard_self] at h1
      have hmul : ∀ k₁ : Fin (2 * r),
          ∑ _k₂ ∈ Finset.univ.filter (k₁ < ·), (3 / 5 : ℚ) =
            (3 / 5 : ℚ) * ∑ _k₂ ∈ Finset.univ.filter (k₁ < ·), (1 : ℚ) := by
        intro k₁; rw [Finset.mul_sum]; simp
      simp_rw [hmul, ← Finset.mul_sum, h1]
    have hq_eq : ∑ k₁ : Fin (2 * r), ∑ k₂ ∈ Finset.univ.filter (k₁ < ·),
        (if chosen k₁ = chosen k₂ then (1 : ℚ) else 0) =
        ∑ x : Fin n,
          (((Finset.univ.filter fun k : Fin (2 * r) => chosen k = x).card.choose 2 : ℕ) : ℚ) := by
      have hcast := congrArg (Nat.cast (R := ℚ)) (pair_eq_sum_eq_choose_two chosen)
      push_cast at hcast
      simpa only [apply_ite (Nat.cast (R := ℚ)), Nat.cast_one, Nat.cast_zero] using hcast
    rw [hconst35, hq_eq]
  simp_rw [hB']
  rw [hdensF, hJS]
  linarith

end NPHardnessGadgets

end Papers.arxiv_2308_15936
