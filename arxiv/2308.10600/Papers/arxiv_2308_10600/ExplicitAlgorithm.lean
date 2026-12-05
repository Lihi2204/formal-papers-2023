module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cornelius Brand, Robert Ganian, Sebastian
   Röder, Florian Schager, "Fixed-Parameter Algorithms for Computing RAC Drawings of Graphs",
   arXiv:2308.10600, https://arxiv.org/abs/2308.10600. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Classes.Time
public import Papers.arxiv_2308_10600.BRACInstance
public import Papers.arxiv_2308_10600.RealFeasibilityTime

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Tactic.PolyTime
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Explicit `m ^ O(m^2)` Algorithm for Bend-Restricted RAC Drawing (Theorem 1)

Constructs the explicit padded multi-tape Turing-machine decider `decideBRACPadded` combining
exhaustive bend-allocation subdivision (`4 ^ m` branches) with the degree-`≤ 4` pure-power
quotient real-feasibility solver (`decideRealZeroPadded`), and establishes Theorem 1
(`theorem:explicit_runtime`, `main.tex:288`) together with
`BRAC ∈ DTIME encBRAC (fun L => 2 ^ (C * (L + 1) ^ 2))`.

## Main definitions

* `bracPadExp`, `checkBendBranch`, `decideBRACPadded`: padded polynomial-time decider and
  exponential pad exponent.

## Main results

* `decideBRACPadded_eq_true_iff`: exact soundness and completeness of `decideBRACPadded`.
* `decideBRACPadded_computableInPolyTime`: `decideBRACPadded` runs in polynomial time.
* `brac_decidableInTimeO`, `brac_decidableInTimeO_of_poly_enc` (**Theorem 1**, `main.tex:288`):
  `BRAC` is decidable in time `m ^ O(m^2)` (with additive `poly(|enc|)` preprocessing on
  arbitrary encodings, and pure `m ^ O(m^2)` on polynomially bounded canonical encodings).
* `brac_mem_DTIME`: `BRAC ∈ DTIME encBRAC (fun L => 2 ^ (C * (L + 1) ^ 2))`.
-/

public section

namespace Papers.arxiv_2308_10600

open Cslib.Complexity Cslib.Polygonal Turing.MultiTapeTM ComputableInPolyTime
open scoped BigOperators

/-! ### 4. Padded Decider `decideBRACPadded`, Polynomial-Time Proof, and Theorem 1 -/

/-- Exponential padding exponent `1020 * (max 1 m) ^ 2 + 10`, sufficient for both `4 ^ m` bend
branches and `5 ^ N` pure-power quotient dimension across every branch. -/
@[expose] def bracPadExp (inst : BRACInstance) : ℕ :=
  1020 * (max 1 (numEdges inst)) ^ 2 + 10

/-- Decider for a single bend-allocation code `r` on active graph `(n₀, E₀)` with per-edge caps
`caps`, capped budget `bCap`, and unary pad `pad`. -/
@[expose] def checkBendBranch (n₀ : ℕ) (E₀ : List (ℕ × ℕ)) (caps : List ℕ) (bCap : ℕ)
    (pad : List Bool) (r : ℕ) : Bool :=
  let m := E₀.length
  if (List.range m).all (fun i => decide (bendDigit r i ≤ caps.getD i 3)) &&
      decide (subdivOffset r m ≤ bCap) then
    let n' := subdivNumVerts n₀ m r
    let E' := subdivEdges n₀ E₀ r
    let N := racNumVars n' E'.length
    let bits := racBits n' E'.length
    let F := racPoly n' E'
    decideRealZeroPadded ((N, bits), (F, pad))
  else false

/-- Padded polynomial-time decider for `BRAC` given `(inst, pad)`. -/
@[expose] def decideBRACPadded (p : BRACInstance × List Bool) : Bool :=
  let inst := p.1
  let pad := p.2
  let vs := activeVerts inst.graph
  let n₀ := vs.length
  let E₀ := activeEdges inst.graph
  let m := E₀.length
  if decide (m = 0) then true
  else
    let caps := E₀.map fun e => edgeCapLookup inst.edgeCaps (vs.getD e.1 0) (vs.getD e.2 0)
    let bCap := min (3 * m) inst.b
    (List.range (min pad.length (4 ^ m))).any (checkBendBranch n₀ E₀ caps bCap pad)

private theorem exists_base4_code (m : ℕ) (f : ℕ → ℕ) (hf : ∀ i < m, f i < 4) :
    ∃ r < 4 ^ m, ∀ i < m, bendDigit r i = f i := by
  induction m with
  | zero => exact ⟨0, by simp, fun i hi => by omega⟩
  | succ m ih =>
    obtain ⟨r, hr, hdig⟩ := ih fun i hi => hf i (Nat.lt_succ_of_lt hi)
    refine ⟨r + f m * 4 ^ m, ?_, fun i hi => ?_⟩
    · have hfm := hf m (Nat.lt_succ_self m)
      rw [pow_succ]; nlinarith
    · rw [bendDigit_eq]
      by_cases him : i < m
      · have hpow : 4 ^ m = 4 ^ i * 4 ^ (m - i) := by rw [← pow_add, Nat.add_sub_cancel' him.le]
        have hpos : 0 < 4 ^ i := Nat.pow_pos (by decide)
        rw [hpow, show f m * (4 ^ i * 4 ^ (m - i)) = (f m * 4 ^ (m - i)) * 4 ^ i by ring,
          Nat.add_mul_div_right _ _ hpos]
        have hdvd : 4 ∣ f m * 4 ^ (m - i) := by
          obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt him
          rw [show m - i = k + 1 by omega, pow_succ]
          exact ⟨f m * 4 ^ k, by ring⟩
        obtain ⟨q, hq⟩ := hdvd
        rw [hq, Nat.add_mul_mod_self_left, ← bendDigit_eq]
        exact hdig i him
      · have him' : i = m := by omega
        subst him'
        have hpos : 0 < 4 ^ i := Nat.pow_pos (by decide)
        rw [Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt hr, Nat.zero_add]
        exact Nat.mod_eq_of_lt (hf i (Nat.lt_succ_self i))

private theorem checkBendBranch_eq_true_iff (n₀ : ℕ) (E₀ : List (ℕ × ℕ))
    (hvalid : ValidCanonEdges n₀ E₀) (caps : List ℕ) (bCap : ℕ) (pad : List Bool) (r : ℕ)
    (h5N : 5 ^ racNumVars (subdivNumVerts n₀ E₀.length r) (subdivEdges n₀ E₀ r).length ≤
      pad.length) :
    checkBendBranch n₀ E₀ caps bCap pad r = true ↔
      (∀ i < E₀.length, bendDigit r i ≤ caps.getD i 3) ∧ subdivOffset r E₀.length ≤ bCap ∧
        HasStraightLineRACDrawing
          (canonGraph (subdivNumVerts n₀ E₀.length r) (subdivEdges n₀ E₀ r)) := by
  unfold checkBendBranch
  dsimp only
  set cond := (List.range E₀.length).all (fun i => decide (bendDigit r i ≤ caps.getD i 3)) &&
    decide (subdivOffset r E₀.length ≤ bCap)
  have hcond_iff : cond = true ↔
      (∀ i < E₀.length, bendDigit r i ≤ caps.getD i 3) ∧ subdivOffset r E₀.length ≤ bCap := by
    simp [cond]
  by_cases hc : cond = true
  · simp only [hc, ↓reduceIte]
    have hvalid' := validCanonEdges_subdivEdges hvalid r
    generalize hn' : subdivNumVerts n₀ E₀.length r = n' at hvalid' h5N ⊢
    generalize hE' : subdivEdges n₀ E₀ r = E' at hvalid' h5N ⊢
    have hbounds := racPoly_valid_bounds n' E' hvalid'
    have hv : validRealZeroInput
        ((racNumVars n' E'.length, racBits n' E'.length), (racPoly n' E', pad)) = true :=
      (validRealZeroInput_eq_true_iff _).mpr
        ⟨⟨h5N, hbounds.2⟩, fun t ht =>
          ⟨(hbounds.1 t ht).1, fun v hv' => (hbounds.1 t ht).2 v hv'⟩⟩
    have hnonneg : ∀ y : Fin (racNumVars n' E'.length) → ℝ,
        0 ≤ MvPolynomial.eval y
          ((sparseToMvPoly (racNumVars n' E'.length) (racPoly n' E')).map
            (Int.castRingHom ℝ)) := fun y => by
      rw [racPoly_eq]
      exact eval_sparseSumSquares_nonneg (racNumVars n' E'.length) (racEqs n' E') y
    have hreal := decideRealZeroPadded_eq_true_iff
      (x := ((racNumVars n' E'.length, racBits n' E'.length), (racPoly n' E', pad))) hv hnonneg
    rw [hreal, exists_real_zero_racPoly_iff n' E' hvalid']
    exact ⟨fun h => ⟨(hcond_iff.mp hc).1, (hcond_iff.mp hc).2, h⟩, fun h => h.2.2⟩
  · simp only [hc, ↓reduceIte, Bool.false_eq_true, false_iff]
    rintro ⟨h1, h2, _⟩
    exact hc (hcond_iff.mpr ⟨h1, h2⟩)

private theorem totalSubdivBends_bendAllocFn (n₀ : ℕ) (E₀ : List (ℕ × ℕ))
    (hvalid : ValidCanonEdges n₀ E₀) (hnodup : E₀.Nodup) (r : ℕ) :
    totalSubdivBends (canonGraph n₀ E₀) (bendAllocFn n₀ E₀ r) = subdivOffset r E₀.length := by
  classical
  rw [totalSubdivBends_eq_sum]
  have hsub_sum : subdivOffset r E₀.length = ∑ i : Fin E₀.length, bendDigit r i.val := by
    rw [subdivOffset_eq, list_sum_map_range, Fin.sum_univ_eq_sum_range]
  rw [hsub_sum]
  symm
  have hvalid0 := (validCanonEdges_iff _ _).mp hvalid
  refine Finset.sum_bij
    (fun i _ =>
      let hev := hvalid0 E₀[i.val] (List.getElem_mem i.isLt)
      ⟨s(⟨E₀[i.val].1, by omega⟩, ⟨E₀[i.val].2, hev.2⟩),
        (canonGraph_adj_iff n₀ E₀ _ _).mpr ⟨fun h => Nat.ne_of_lt hev.1 (congrArg Fin.val h),
          Or.inl (List.getElem_mem i.isLt)⟩⟩)
    (fun _ _ => Finset.mem_univ _)
    (fun i1 _ i2 _ he => by
      have hv1 := hvalid0 E₀[i1.val] (List.getElem_mem i1.isLt)
      have hv2 := hvalid0 E₀[i2.val] (List.getElem_mem i2.isLt)
      have hsym := congrArg (fun x : (canonGraph n₀ E₀).edgeSet => Sym2.map Fin.val x.1) he
      change s(E₀[i1.val].1, E₀[i1.val].2) = s(E₀[i2.val].1, E₀[i2.val].2) at hsym
      rcases Sym2.eq_iff.mp hsym with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · exact Fin.ext ((List.Nodup.getElem_inj_iff hnodup).mp (Prod.ext ha hb))
      · omega)
    (fun e _ => by
      rcases e with ⟨e, he⟩
      induction e using Sym2.ind with | _ u v =>
      rcases ((canonGraph_adj_iff n₀ E₀ u v).mp he).2 with h | h
      · obtain ⟨i, hi, hgi⟩ := List.getElem_of_mem h
        refine ⟨⟨i, hi⟩, Finset.mem_univ _, Subtype.ext ?_⟩
        apply Sym2.eq_iff.mpr; left
        exact ⟨Fin.ext (by simp [hgi]), Fin.ext (by simp [hgi])⟩
      · obtain ⟨i, hi, hgi⟩ := List.getElem_of_mem h
        refine ⟨⟨i, hi⟩, Finset.mem_univ _, Subtype.ext ?_⟩
        apply Sym2.eq_iff.mpr; right
        exact ⟨Fin.ext (by simp [hgi]), Fin.ext (by simp [hgi])⟩)
    (fun i _ => by
      have hgd : E₀.getD i.val (0, 0) = E₀[i.val] := List.getD_eq_getElem E₀ (0, 0) i.isLt
      have hev := hvalid0 E₀[i.val] (List.getElem_mem i.isLt)
      have hba := bendAllocFn_getD hvalid hnodup r i.isLt
        (by rw [hgd]; omega) (by rw [hgd]; exact hev.2)
      have hsym : s((⟨E₀[i.val].1, by omega⟩ : Fin n₀), ⟨E₀[i.val].2, hev.2⟩) =
          s(⟨(E₀.getD i.val (0, 0)).1, by rw [hgd]; omega⟩,
            ⟨(E₀.getD i.val (0, 0)).2, by rw [hgd]; exact hev.2⟩) := by
        apply Sym2.eq_iff.mpr; left
        exact ⟨Fin.ext (by change E₀[i.val].1 = (E₀.getD i.val (0, 0)).1; rw [hgd]),
          Fin.ext (by change E₀[i.val].2 = (E₀.getD i.val (0, 0)).2; rw [hgd])⟩
      dsimp only
      exact (by rw [hsym, hba] : _ = _).symm)

/-- Exact soundness and completeness of `decideBRACPadded` when
`2 ^ bracPadExp inst ≤ pad.length`. -/
theorem decideBRACPadded_eq_true_iff (inst : BRACInstance) (pad : List Bool)
    (hpad : 2 ^ bracPadExp inst ≤ pad.length) :
    decideBRACPadded (inst, pad) = true ↔ inst ∈ BRAC := by
  classical
  set G := inst.graph
  set vs := activeVerts G
  set n₀ := vs.length
  set E₀ := activeEdges G
  set m := E₀.length
  rw [mem_BRAC_iff_active]
  by_cases hm0 : m = 0
  · have hm0' : (activeEdges inst.graph).length = 0 := hm0
    have hdec : decideBRACPadded (inst, pad) = true := by
      unfold decideBRACPadded; simp [hm0']
    rw [hdec]
    simp only [true_iff]
    have hE0 : E₀ = [] := List.eq_nil_of_length_eq_zero hm0
    have hstr : HasStraightLineRACDrawing (canonGraph n₀ E₀) := by
      refine (hasStraightLineRACDrawing_iff _).mpr ⟨{
        vertex := fun u => (u.val : ℂ)
        vertex_injective := fun u v h => Fin.ext (Nat.cast_injective h)
        vertex_notMem_openSeg := fun u v huv => by
          exfalso; rw [canonGraph_adj_iff, hE0] at huv; simp at huv },
        (StraightLineDrawing.isRAC_iff _).mpr fun u v _ _ huv => by
          exfalso; rw [canonGraph_adj_iff, hE0] at huv; simp at huv⟩
    exact ((hasStraightLineRACDrawing_iff_hasBRACDrawing_zero _
      (activeBetaFn inst)).mp hstr).mono_bounds (Nat.zero_le _) (fun _ _ => le_rfl)
  · have hbrac_eq : bracPadExp inst = 1020 * (max 1 m) ^ 2 + 10 := rfl
    have h4m_le : 4 ^ m ≤ pad.length := by
      have h1 : 4 ^ m = 2 ^ (2 * m) := by rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_mul]
      have h2 : 2 * m ≤ bracPadExp inst := by
        rw [hbrac_eq]
        have hmM : m ≤ max 1 m := le_max_right _ _
        have hsq : max 1 m ≤ (max 1 m) ^ 2 := Nat.le_self_pow (by decide) _
        omega
      calc 4 ^ m = 2 ^ (2 * m) := h1
        _ ≤ 2 ^ bracPadExp inst := Nat.pow_le_pow_right (by decide) h2
        _ ≤ pad.length := hpad
    have h5N_le : ∀ r : ℕ,
        5 ^ racNumVars (subdivNumVerts n₀ m r) (subdivEdges n₀ E₀ r).length ≤ pad.length := by
      intro r
      have hn_le : n₀ ≤ 2 * m := length_activeVerts_le_two_mul G
      have hn'_le : subdivNumVerts n₀ m r ≤ 5 * m := by
        rw [subdivNumVerts_eq]; have := subdivOffset_le_three_mul r m; omega
      have hm'_le : (subdivEdges n₀ E₀ r).length ≤ 4 * m := length_subdivEdges_le n₀ E₀ r
      have hN_le : racNumVars (subdivNumVerts n₀ m r) (subdivEdges n₀ E₀ r).length ≤
          340 * m ^ 2 := by
        rw [racNumVars_eq]
        have hm1 : 1 ≤ m := by omega
        have hmsq : m ≤ m ^ 2 := Nat.le_self_pow (by decide) _
        nlinarith
      have h5_le : 5 ^ racNumVars (subdivNumVerts n₀ m r) (subdivEdges n₀ E₀ r).length ≤
          2 ^ (3 * racNumVars (subdivNumVerts n₀ m r) (subdivEdges n₀ E₀ r).length) := by
        rw [pow_mul]
        exact Nat.pow_le_pow_left (by decide : 5 ≤ 2 ^ 3) _
      have hexp : 3 * racNumVars (subdivNumVerts n₀ m r) (subdivEdges n₀ E₀ r).length ≤
          bracPadExp inst := by
        rw [hbrac_eq]
        have hM : m ≤ max 1 m := le_max_right _ _
        have hM2 : m ^ 2 ≤ (max 1 m) ^ 2 := Nat.pow_le_pow_left hM 2
        omega
      exact (h5_le.trans (Nat.pow_le_pow_right (by decide) hexp)).trans hpad
    have hmin_eq : min pad.length (4 ^ m) = 4 ^ m := Nat.min_eq_right h4m_le
    set caps := E₀.map fun e => edgeCapLookup inst.edgeCaps (vs.getD e.1 0) (vs.getD e.2 0)
    set bCap := min (3 * m) inst.b
    have hbranch_iff : ∀ r : ℕ, checkBendBranch n₀ E₀ caps bCap pad r = true ↔
        (∀ i < m, bendDigit r i ≤ caps.getD i 3) ∧ subdivOffset r m ≤ bCap ∧
          HasStraightLineRACDrawing
            (canonGraph (subdivNumVerts n₀ m r) (subdivEdges n₀ E₀ r)) := fun r =>
      checkBendBranch_eq_true_iff n₀ E₀ (validCanonEdges_activeEdges G) caps bCap pad r (h5N_le r)
    -- Rewrite `decideBRACPadded` as `∃ r < 4 ^ m, checkBendBranch ... r = true`.
    have hdec_iff : decideBRACPadded (inst, pad) = true ↔
        ∃ r < 4 ^ m, (∀ i < m, bendDigit r i ≤ caps.getD i 3) ∧ subdivOffset r m ≤ bCap ∧
          HasStraightLineRACDrawing
            (canonGraph (subdivNumVerts n₀ m r) (subdivEdges n₀ E₀ r)) := by
      have hdec_eq : decideBRACPadded (inst, pad) =
          (List.range (4 ^ m)).any (checkBendBranch n₀ E₀ caps bCap pad) := by
        unfold decideBRACPadded
        dsimp only
        have hm0' : ¬ ((activeEdges inst.graph).length = 0) := hm0
        rw [show decide ((activeEdges inst.graph).length = 0) = false from decide_eq_false hm0']
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact congrArg (fun L => (List.range L).any (checkBendBranch n₀ E₀ caps bCap pad)) hmin_eq
      rw [hdec_eq, List.any_eq_true]
      simp only [List.mem_range]
      exact exists_congr fun r => and_congr_right fun _ => hbranch_iff r
    rw [hdec_iff, hasBRACDrawing_iff_exists_subdivision]
    -- Helper: total bends of `bendAllocFn n₀ E₀ r` equals `subdivOffset r m`.
    have hsum_alloc : ∀ r : ℕ,
        totalSubdivBends (canonGraph n₀ E₀) (bendAllocFn n₀ E₀ r) = subdivOffset r m := fun r =>
      totalSubdivBends_bendAllocFn n₀ E₀ (validCanonEdges_activeEdges G) (nodup_activeEdges G) r
    -- Now prove both directions of the existential equivalence!
    constructor
    · rintro ⟨r, _, hcaps, hsum, hdraw⟩
      refine ⟨bendAllocFn n₀ E₀ r, ?_, ?_, ?_⟩
      · intro e he
        induction e using Sym2.ind with
        | _ u v =>
          rcases ((canonGraph_adj_iff n₀ E₀ u v).mp he).2 with h | h
          · obtain ⟨i, hi, hgi⟩ := List.getElem_of_mem h
            have hgd : E₀.getD i (0, 0) = (u.val, v.val) := by
              rw [List.getD_eq_getElem _ _ hi, hgi]
            have hba := bendAllocFn_getD (validCanonEdges_activeEdges G) (nodup_activeEdges G) r hi
              (by rw [hgd]; exact u.isLt) (by rw [hgd]; exact v.isLt)
            have hcap_i : caps.getD i 3 = (activeBetaFn inst s(u, v) : ℕ) := by
              rw [List.getD_eq_getElem _ _ (by rw [List.length_map]; exact hi), activeBetaFn_mk]
              simp only [caps, List.getElem_map, hgi]
              rfl
            have hsym : s(u, v) = s(⟨(E₀.getD i (0, 0)).1, by rw [hgd]; exact u.isLt⟩,
                ⟨(E₀.getD i (0, 0)).2, by rw [hgd]; exact v.isLt⟩) := by
              apply Sym2.eq_iff.mpr; left
              exact ⟨Fin.ext (by change u.val = (E₀.getD i (0, 0)).1; rw [hgd]),
                Fin.ext (by change v.val = (E₀.getD i (0, 0)).2; rw [hgd])⟩
            rw [← hcap_i, hsym, hba]
            exact hcaps i hi
          · obtain ⟨i, hi, hgi⟩ := List.getElem_of_mem h
            have hgd : E₀.getD i (0, 0) = (v.val, u.val) := by
              rw [List.getD_eq_getElem _ _ hi, hgi]
            have hba := bendAllocFn_getD (validCanonEdges_activeEdges G) (nodup_activeEdges G) r hi
              (by rw [hgd]; exact v.isLt) (by rw [hgd]; exact u.isLt)
            have hcap_i : caps.getD i 3 = (activeBetaFn inst s(u, v) : ℕ) := by
              rw [List.getD_eq_getElem _ _ (by rw [List.length_map]; exact hi), activeBetaFn_mk]
              simp only [caps, List.getElem_map, hgi]
              exact edgeCapLookup_symm _ _ _
            have hsym : s(u, v) = s(⟨(E₀.getD i (0, 0)).1, by rw [hgd]; exact v.isLt⟩,
                ⟨(E₀.getD i (0, 0)).2, by rw [hgd]; exact u.isLt⟩) := by
              apply Sym2.eq_iff.mpr; right
              exact ⟨Fin.ext (by change u.val = (E₀.getD i (0, 0)).2; rw [hgd]),
                Fin.ext (by change v.val = (E₀.getD i (0, 0)).1; rw [hgd])⟩
            rw [← hcap_i, hsym, hba]
            exact hcaps i hi
      · rw [hsum_alloc r]
        exact hsum.trans (Nat.min_le_right _ _)
      · obtain ⟨iso⟩ := subdivGraph_iso_canonGraph (validCanonEdges_activeEdges G)
          (nodup_activeEdges G) r
        exact (Iso.hasStraightLineRACDrawing_iff iso).mpr hdraw
    · rintro ⟨kFn, hkβ, hksum, hdraw⟩
      let f : ℕ → ℕ := fun i =>
        if hi : i < m then
          let hev := (validCanonEdges_iff _ _).mp (validCanonEdges_activeEdges G)
            E₀[i] (List.getElem_mem hi)
          (kFn s(⟨E₀[i].1, lt_trans hev.1 hev.2⟩, ⟨E₀[i].2, hev.2⟩) : ℕ)
        else 0
      obtain ⟨r, hr, hdig⟩ := exists_base4_code m f fun i hi => by
        dsimp only [f]; simp only [hi, ↓reduceDIte]; exact (kFn _).isLt
      have hk_agree : ∀ e ∈ (canonGraph n₀ E₀).edgeSet, bendAllocFn n₀ E₀ r e = kFn e := by
        intro e he
        induction e using Sym2.ind with
        | _ u v =>
          rcases ((canonGraph_adj_iff n₀ E₀ u v).mp he).2 with h | h
          · obtain ⟨i, hi, hgi⟩ := List.getElem_of_mem h
            have hgd : E₀.getD i (0, 0) = (u.val, v.val) := by
              rw [List.getD_eq_getElem _ _ hi, hgi]
            have hba := bendAllocFn_getD (validCanonEdges_activeEdges G) (nodup_activeEdges G) r hi
              (by rw [hgd]; exact u.isLt) (by rw [hgd]; exact v.isLt)
            have hsym : s(u, v) = s(⟨(E₀.getD i (0, 0)).1, by rw [hgd]; exact u.isLt⟩,
                ⟨(E₀.getD i (0, 0)).2, by rw [hgd]; exact v.isLt⟩) := by
              apply Sym2.eq_iff.mpr; left
              exact ⟨Fin.ext (by change u.val = (E₀.getD i (0, 0)).1; rw [hgd]),
                Fin.ext (by change v.val = (E₀.getD i (0, 0)).2; rw [hgd])⟩
            apply Fin.ext
            rw [hsym, hba, hdig i hi]
            have hi' : i < m := hi
            dsimp only [f]; simp only [hi', ↓reduceDIte]
            congr 2; apply Sym2.eq_iff.mpr; left
            exact ⟨Fin.ext (congrArg Prod.fst (List.getD_eq_getElem E₀ (0, 0) hi).symm),
              Fin.ext (congrArg Prod.snd (List.getD_eq_getElem E₀ (0, 0) hi).symm)⟩
          · obtain ⟨i, hi, hgi⟩ := List.getElem_of_mem h
            have hgd : E₀.getD i (0, 0) = (v.val, u.val) := by
              rw [List.getD_eq_getElem _ _ hi, hgi]
            have hba := bendAllocFn_getD (validCanonEdges_activeEdges G) (nodup_activeEdges G) r hi
              (by rw [hgd]; exact v.isLt) (by rw [hgd]; exact u.isLt)
            have hsym : s(u, v) = s(⟨(E₀.getD i (0, 0)).1, by rw [hgd]; exact v.isLt⟩,
                ⟨(E₀.getD i (0, 0)).2, by rw [hgd]; exact u.isLt⟩) := by
              apply Sym2.eq_iff.mpr; right
              exact ⟨Fin.ext (by change u.val = (E₀.getD i (0, 0)).2; rw [hgd]),
                Fin.ext (by change v.val = (E₀.getD i (0, 0)).1; rw [hgd])⟩
            apply Fin.ext
            rw [hsym, hba, hdig i hi]
            have hi' : i < m := hi
            dsimp only [f]; simp only [hi', ↓reduceDIte]
            congr 2; apply Sym2.eq_iff.mpr; left
            exact ⟨Fin.ext (congrArg Prod.fst (List.getD_eq_getElem E₀ (0, 0) hi).symm),
              Fin.ext (congrArg Prod.snd (List.getD_eq_getElem E₀ (0, 0) hi).symm)⟩
      refine ⟨r, hr, ?_, ?_, ?_⟩
      · intro i hi
        rw [hdig i hi]
        dsimp only [f]; simp only [hi, ↓reduceDIte]
        have hev := (validCanonEdges_iff _ _).mp (validCanonEdges_activeEdges G)
          E₀[i] (List.getElem_mem hi)
        have hev1 : E₀[i].1 < n₀ := lt_trans hev.1 hev.2
        have hadj : (canonGraph n₀ E₀).Adj ⟨E₀[i].1, hev1⟩ ⟨E₀[i].2, hev.2⟩ :=
          (canonGraph_adj_iff n₀ E₀ _ _).mpr ⟨fun h => Nat.ne_of_lt hev.1 (congrArg Fin.val h),
            Or.inl (List.getElem_mem hi)⟩
        have hcap_i : caps.getD i 3 =
            (activeBetaFn inst s(⟨E₀[i].1, hev1⟩, ⟨E₀[i].2, hev.2⟩) : ℕ) := by
          rw [List.getD_eq_getElem _ _ (by rw [List.length_map]; exact hi), activeBetaFn_mk]
          simp only [caps, List.getElem_map]
          rfl
        rw [hcap_i]
        exact hkβ _ hadj
      · have htot_eq : totalSubdivBends (canonGraph n₀ E₀) (bendAllocFn n₀ E₀ r) =
            totalSubdivBends (canonGraph n₀ E₀) kFn := by
          rw [totalSubdivBends_eq_sum, totalSubdivBends_eq_sum]
          exact Finset.sum_congr rfl fun e _ => congrArg Fin.val (hk_agree e.1 e.2)
        rw [← hsum_alloc r, htot_eq]
        exact le_min (by rw [← htot_eq, hsum_alloc r]; exact subdivOffset_le_three_mul r m) hksum
      · -- Transport straight-line RAC drawing across `kFn = bendAllocFn n₀ E₀ r` on `edgeSet`.
        let subEquiv : SubdivideVert (canonGraph n₀ E₀) kFn ≃
            SubdivideVert (canonGraph n₀ E₀) (bendAllocFn n₀ E₀ r) :=
          Equiv.sumCongr (Equiv.refl _) (Equiv.sigmaCongrRight fun e =>
            Fin.castOrderIso (congrArg Fin.val (hk_agree e.1 e.2).symm) |>.toEquiv)
        let subIso : subdivideGraph (canonGraph n₀ E₀) kFn ≃g
            subdivideGraph (canonGraph n₀ E₀) (bendAllocFn n₀ E₀ r) :=
          { toEquiv := subEquiv
            map_rel_iff' := by
              intro a b
              have hpv : ∀ (e : (canonGraph n₀ E₀).edgeSet) (j : Fin ((kFn e.1 : ℕ) + 2)),
                  subEquiv (subdividePathVertex kFn e j) =
                    subdividePathVertex (bendAllocFn n₀ E₀ r) e
                      (Fin.cast (by rw [hk_agree e.1 e.2]) j) := by
                intro e j
                have hke : (bendAllocFn n₀ E₀ r e.1 : ℕ) = (kFn e.1 : ℕ) :=
                  congrArg Fin.val (hk_agree e.1 e.2)
                rw [subdividePathVertex_eq, subdividePathVertex_eq]
                by_cases hj0 : j.val = 0
                · simp [hj0, subEquiv]
                · by_cases hjl : j.val = (kFn e.1 : ℕ) + 1
                  · simp [hjl, hke, subEquiv]
                  · have hjl' : j.val ≠ (bendAllocFn n₀ E₀ r e.1 : ℕ) + 1 := by omega
                    simp [hj0, hjl, hjl', subEquiv]
              rw [subdivideGraph_adj_iff, subdivideGraph_adj_iff]
              constructor
              · rintro ⟨e, j, h | h⟩
                · let j' : Fin ((kFn e.1 : ℕ) + 1) := Fin.cast (by rw [hk_agree e.1 e.2]) j
                  refine ⟨e, j', Or.inl ⟨subEquiv.injective ?_, subEquiv.injective ?_⟩⟩
                  · rw [h.1, hpv e j'.castSucc]; congr 1
                  · rw [h.2, hpv e j'.succ]; congr 1
                · let j' : Fin ((kFn e.1 : ℕ) + 1) := Fin.cast (by rw [hk_agree e.1 e.2]) j
                  refine ⟨e, j', Or.inr ⟨subEquiv.injective ?_, subEquiv.injective ?_⟩⟩
                  · rw [h.1, hpv e j'.succ]; congr 1
                  · rw [h.2, hpv e j'.castSucc]; congr 1
              · rintro ⟨e, j, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
                · let j' : Fin ((bendAllocFn n₀ E₀ r e.1 : ℕ) + 1) :=
                    Fin.cast (by rw [hk_agree e.1 e.2]) j
                  refine ⟨e, j', Or.inl ⟨?_, ?_⟩⟩
                  · rw [hpv e j.castSucc]; congr 1
                  · rw [hpv e j.succ]; congr 1
                · let j' : Fin ((bendAllocFn n₀ E₀ r e.1 : ℕ) + 1) :=
                    Fin.cast (by rw [hk_agree e.1 e.2]) j
                  refine ⟨e, j', Or.inr ⟨?_, ?_⟩⟩
                  · rw [hpv e j.succ]; congr 1
                  · rw [hpv e j.castSucc]; congr 1 }
        obtain ⟨iso⟩ := subdivGraph_iso_canonGraph (validCanonEdges_activeEdges G)
          (nodup_activeEdges G) r
        exact (Iso.hasStraightLineRACDrawing_iff iso).mp
          ((Iso.hasStraightLineRACDrawing_iff subIso).mp hdraw)

/-! ### 5. Polynomial-Time Certification and Theorem 1 -/

section PolyTimeBRAC

attribute [local fun_prop] unary_sum_polyTime listGetElem?_getD_comp listGetD_comp
  racNumVars_polyTime racBits_polyTime racPoly_polyTime decideRealZeroPadded_computableInPolyTime

/-- `edgeCapLookup` is computable in unary in polynomial time. -/
theorem edgeCapLookup_polyTime {γ : Type} {enc : γ ↪ List Bool}
    {caps : γ → List ((ℕ × ℕ) × ℕ)} {u v : γ → ℕ}
    (hcaps : ComputableInPolyTime caps enc (encList (encPair (encPair encNat encNat) encNat)))
    (hu : ComputableInPolyTime u enc encNat) (hv : ComputableInPolyTime v enc encNat) :
    ComputableInPolyTime (fun x => edgeCapLookup (caps x) (u x) (v x)) enc encUnary := by
  have hfilt : ComputableInPolyTime
      (fun x => (caps x).filter fun p =>
        (decide (p.1.1 = u x) && decide (p.1.2 = v x)) ||
        (decide (p.1.1 = v x) && decide (p.1.2 = u x)))
      enc (encList (encPair (encPair encNat encNat) encNat)) := by
    polytime
  have hmin : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => min 3 p.2)
      (encPair (encPair encNat encNat) encNat) encUnary :=
    binary_min_unary' (const 3) (ComputableInPolyTime.snd _ _)
  exact (listGetD_comp ((map hmin).comp hfilt) (const 0) (const 3)).of_enc_eq fun x => by
    rw [edgeCapLookup_eq]; rfl

attribute [local fun_prop] edgeCapLookup_polyTime

/-- `activeVerts` is computable in polynomial time. -/
theorem activeVerts_polyTime {γ : Type} {enc : γ ↪ List Bool} {G : γ → Cslib.Complexity.Graph}
    (hG : ComputableInPolyTime G enc encGraph) :
    ComputableInPolyTime (fun x => activeVerts (G x)) enc (encList encNat) := by
  polytime [activeVerts]

attribute [local fun_prop] activeVerts_polyTime

/-- `activeEdges` is computable in polynomial time (with unary indices). -/
theorem activeEdges_polyTime {γ : Type} {enc : γ ↪ List Bool} {G : γ → Cslib.Complexity.Graph}
    (hG : ComputableInPolyTime G enc encGraph) :
    ComputableInPolyTime (fun x => activeEdges (G x)) enc
      (encList (encPair encUnary encUnary)) := by
  have hfun : (fun x => activeEdges (G x)) = fun x =>
      (List.range (activeVerts (G x)).length).flatMap fun i =>
        ((List.range (activeVerts (G x)).length).filter fun j =>
          decide (i < j) &&
            (G x).adjBool ((activeVerts (G x)).getD i 0) ((activeVerts (G x)).getD j 0)).map
              fun j => (i, j) := funext fun x => activeEdges_eq (G x)
  rw [hfun]
  refine flatMapWithInput (by fun_prop) ?_
  have hfilt : ComputableInPolyTime
      (fun p : γ × ℕ =>
        (List.range (activeVerts (G p.1)).length).filter fun j =>
          decide (p.2 < j) &&
            (G p.1).adjBool ((activeVerts (G p.1)).getD p.2 0)
              ((activeVerts (G p.1)).getD j 0))
      (encPair enc encUnary) (encList encUnary) := by
    polytime
  exact mapWithInput hfilt (by polytime)

attribute [local fun_prop] activeEdges_polyTime

/-- `numEdges` is computable in unary in polynomial time. -/
theorem numEdges_unary_polyTime {γ : Type} {enc : γ ↪ List Bool} {f : γ → BRACInstance}
    (hf : ComputableInPolyTime f enc encBRAC) :
    ComputableInPolyTime (fun x => numEdges (f x)) enc encUnary := by
  polytime [numEdges]

/-- `numEdges` is computable in binary in polynomial time. -/
theorem numEdges_polyTime {γ : Type} {enc : γ ↪ List Bool} {f : γ → BRACInstance}
    (hf : ComputableInPolyTime f enc encBRAC) :
    ComputableInPolyTime (fun x => numEdges (f x)) enc encNat :=
  unary_to_binary.comp (numEdges_unary_polyTime hf)

/-- `bracPadExp` is computable in binary in polynomial time. -/
theorem bracPadExp_polyTime {γ : Type} {enc : γ ↪ List Bool} {f : γ → BRACInstance}
    (hf : ComputableInPolyTime f enc encBRAC) :
    ComputableInPolyTime (fun x => bracPadExp (f x)) enc encNat := by
  have hm := numEdges_polyTime hf
  have hmax := binary_max_polyTime (const 1) hm
  unfold bracPadExp
  polytime

private theorem bendDigit_polyTime {γ : Type} {enc : γ ↪ List Bool} {r i : γ → ℕ}
    (hr : ComputableInPolyTime r enc encUnary) (hi : ComputableInPolyTime i enc encUnary) :
    ComputableInPolyTime (fun x => bendDigit (r x) (i x)) enc encUnary := by
  have hbin : ComputableInPolyTime (fun x => (r x / 4 ^ i x) % 4) enc encNat :=
    binary_mod' (binary_div' (unary_to_binary.comp hr) (binary_pow' (const 4) hi)) (const 4)
  exact (binary_min_unary' (const 4) hbin).of_enc_eq fun x => by
    congr 1; exact (Nat.min_eq_right (Nat.mod_lt _ (by decide : 0 < 4)).le).symm

attribute [local fun_prop] bendDigit_polyTime

private theorem subdivOffset_polyTime {γ : Type} {enc : γ ↪ List Bool} {r i : γ → ℕ}
    (hr : ComputableInPolyTime r enc encUnary) (hi : ComputableInPolyTime i enc encUnary) :
    ComputableInPolyTime (fun x => subdivOffset (r x) (i x)) enc encUnary := by
  polytime [subdivOffset]

attribute [local fun_prop] subdivOffset_polyTime

private theorem subdivNumVerts_polyTime {γ : Type} {enc : γ ↪ List Bool} {n₀ m r : γ → ℕ}
    (hn : ComputableInPolyTime n₀ enc encUnary) (hm : ComputableInPolyTime m enc encUnary)
    (hr : ComputableInPolyTime r enc encUnary) :
    ComputableInPolyTime (fun x => subdivNumVerts (n₀ x) (m x) (r x)) enc encUnary := by
  polytime [subdivNumVerts]

private theorem subdivEdgeSegs_polyTime {γ : Type} {enc : γ ↪ List Bool}
    {n₀ r i : γ → ℕ} {e : γ → ℕ × ℕ}
    (hn : ComputableInPolyTime n₀ enc encUnary) (hr : ComputableInPolyTime r enc encUnary)
    (hi : ComputableInPolyTime i enc encUnary)
    (he : ComputableInPolyTime e enc (encPair encUnary encUnary)) :
    ComputableInPolyTime (fun x => subdivEdgeSegs (n₀ x) (r x) (i x) (e x)) enc
      (encList (encPair encUnary encUnary)) := by
  have hc : ComputableInPolyTime (fun x => decide (bendDigit (r x) (i x) = 0)) enc encBool := by
    polytime
  have ht : ComputableInPolyTime (fun x => [e x]) enc (encList (encPair encUnary encUnary)) := by
    polytime
  have hf : ComputableInPolyTime
      (fun x =>
        [((e x).1, n₀ x + subdivOffset (r x) (i x))] ++
        ((List.range (bendDigit (r x) (i x) - 1)).map fun t =>
          (n₀ x + subdivOffset (r x) (i x) + t, n₀ x + subdivOffset (r x) (i x) + t + 1)) ++
        [((e x).2, n₀ x + subdivOffset (r x) (i x) + (bendDigit (r x) (i x) - 1))])
      enc (encList (encPair encUnary encUnary)) := by
    polytime
  exact (ite hc ht hf).of_enc_eq fun x => by rw [subdivEdgeSegs_eq]

attribute [local fun_prop] subdivNumVerts_polyTime subdivEdgeSegs_polyTime

private theorem subdivEdges_polyTime {γ : Type} {enc : γ ↪ List Bool}
    {n₀ : γ → ℕ} {E₀ : γ → List (ℕ × ℕ)} {r : γ → ℕ}
    (hn : ComputableInPolyTime n₀ enc encUnary)
    (hE : ComputableInPolyTime E₀ enc (encList (encPair encUnary encUnary)))
    (hr : ComputableInPolyTime r enc encUnary) :
    ComputableInPolyTime (fun x => subdivEdges (n₀ x) (E₀ x) (r x)) enc
      (encList (encPair encUnary encUnary)) := by
  have hfun : (fun x => subdivEdges (n₀ x) (E₀ x) (r x)) = fun x =>
      (List.range (E₀ x).length).flatMap fun i =>
        subdivEdgeSegs (n₀ x) (r x) i ((E₀ x).getD i (0, 0)) :=
    funext fun x => subdivEdges_eq (n₀ x) (E₀ x) (r x)
  rw [hfun]
  exact flatMapWithInput (by fun_prop) (by polytime)

attribute [local fun_prop] subdivEdges_polyTime

private theorem checkBendBranch_polyTime {γ : Type} {enc : γ ↪ List Bool}
    {n₀ : γ → ℕ} {E₀ : γ → List (ℕ × ℕ)} {caps : γ → List ℕ} {bCap : γ → ℕ}
    {pad : γ → List Bool} {r : γ → ℕ}
    (hn : ComputableInPolyTime n₀ enc encUnary)
    (hE : ComputableInPolyTime E₀ enc (encList (encPair encUnary encUnary)))
    (hcaps : ComputableInPolyTime caps enc (encList encUnary))
    (hb : ComputableInPolyTime bCap enc encUnary)
    (hpad : ComputableInPolyTime pad enc encBits)
    (hr : ComputableInPolyTime r enc encUnary) :
    ComputableInPolyTime
      (fun x => checkBendBranch (n₀ x) (E₀ x) (caps x) (bCap x) (pad x) (r x)) enc encBool := by
  unfold checkBendBranch
  have hcond : ComputableInPolyTime
      (fun x =>
        (List.range (E₀ x).length).all
          (fun i => decide (bendDigit (r x) i ≤ (caps x).getD i 3)) &&
        decide (subdivOffset (r x) (E₀ x).length ≤ bCap x)) enc encBool := by
    polytime
  have hthen : ComputableInPolyTime
      (fun x =>
        let n' := subdivNumVerts (n₀ x) (E₀ x).length (r x)
        let E' := subdivEdges (n₀ x) (E₀ x) (r x)
        decideRealZeroPadded ((racNumVars n' E'.length, racBits n' E'.length),
          (racPoly n' E', pad x))) enc encBool := by
    have hn' : ComputableInPolyTime (fun x => subdivNumVerts (n₀ x) (E₀ x).length (r x))
        enc encUnary := by polytime
    have hE' : ComputableInPolyTime (fun x => subdivEdges (n₀ x) (E₀ x) (r x))
        enc (encList (encPair encUnary encUnary)) := by polytime
    have hN : ComputableInPolyTime
        (fun x => racNumVars (subdivNumVerts (n₀ x) (E₀ x).length (r x))
          (subdivEdges (n₀ x) (E₀ x) (r x)).length) enc encUnary := by polytime
    have hB : ComputableInPolyTime
        (fun x => racBits (subdivNumVerts (n₀ x) (E₀ x).length (r x))
          (subdivEdges (n₀ x) (E₀ x) (r x)).length) enc encUnary := by polytime
    have hF : ComputableInPolyTime
        (fun x => racPoly (subdivNumVerts (n₀ x) (E₀ x).length (r x))
          (subdivEdges (n₀ x) (E₀ x) (r x))) enc encSparsePoly := by polytime
    exact decideRealZeroPadded_computableInPolyTime.comp ((hN.prod hB).prod (hF.prod hpad))
  exact (ite hcond hthen (const false)).of_enc_eq fun _ => rfl

/-- `decideBRACPadded` is unconditionally computable in polynomial time on multi-tape Turing
machines. -/
theorem decideBRACPadded_computableInPolyTime :
    ComputableInPolyTime decideBRACPadded (encPair encBRAC encBits) encBool := by
  unfold decideBRACPadded
  have hinst : ComputableInPolyTime (fun p : BRACInstance × List Bool => p.1)
      (encPair encBRAC encBits) encBRAC := ComputableInPolyTime.fst _ _
  have hpad : ComputableInPolyTime (fun p : BRACInstance × List Bool => p.2)
      (encPair encBRAC encBits) encBits := ComputableInPolyTime.snd _ _
  have hm : ComputableInPolyTime
      (fun p : BRACInstance × List Bool => (activeEdges p.1.graph).length)
      (encPair encBRAC encBits) encUnary := by fun_prop
  have hm0 : ComputableInPolyTime
      (fun p : BRACInstance × List Bool => decide ((activeEdges p.1.graph).length = 0))
      (encPair encBRAC encBits) encBool := by polytime
  have hcaps : ComputableInPolyTime
      (fun p : BRACInstance × List Bool =>
        (activeEdges p.1.graph).map fun e =>
          edgeCapLookup p.1.edgeCaps ((activeVerts p.1.graph).getD e.1 0)
            ((activeVerts p.1.graph).getD e.2 0))
      (encPair encBRAC encBits) (encList encUnary) := by
    polytime
  have hbCap : ComputableInPolyTime
      (fun p : BRACInstance × List Bool => min (3 * (activeEdges p.1.graph).length) p.1.b)
      (encPair encBRAC encBits) encUnary :=
    binary_min_unary' (by polytime) (encBRAC_b_polyTime hinst)
  have hlim : ComputableInPolyTime
      (fun p : BRACInstance × List Bool => min p.2.length (4 ^ (activeEdges p.1.graph).length))
      (encPair encBRAC encBits) encUnary :=
    binary_min_unary' (by fun_prop) (binary_pow' (const 4) hm)
  have hany : ComputableInPolyTime
      (fun p : BRACInstance × List Bool =>
        (List.range (min p.2.length (4 ^ (activeEdges p.1.graph).length))).any
          (checkBendBranch (activeVerts p.1.graph).length (activeEdges p.1.graph)
            ((activeEdges p.1.graph).map fun e =>
              edgeCapLookup p.1.edgeCaps ((activeVerts p.1.graph).getD e.1 0)
                ((activeVerts p.1.graph).getD e.2 0))
            (min (3 * (activeEdges p.1.graph).length) p.1.b) p.2))
      (encPair encBRAC encBits) encBool :=
    anyWithInput (range.comp hlim) (checkBendBranch_polyTime (by fun_prop) (by fun_prop)
      (hcaps.comp (ComputableInPolyTime.fst _ _)) (hbCap.comp (ComputableInPolyTime.fst _ _))
      (hpad.comp (ComputableInPolyTime.fst _ _)) (ComputableInPolyTime.snd _ _))
  exact (ite hm0 (const true) hany).of_enc_eq fun _ => rfl

/-- **Theorem 1 (`theorem:explicit_runtime`, `main.tex:288`)**:
`BRAC` is decidable on a deterministic multi-tape Turing machine in time
`2 ^ (C * (max 1 m) ^ 2) + (|enc| + 1) ^ d` (hence `m ^ O(m ^ 2) + poly(|enc|)`), where
`m = numEdges inst` is the number of edges of `G`. -/
theorem brac_decidableInTimeO :
    ∃ C d : ℕ, 1 ≤ C ∧
      DecidableInTimeO BRAC encBRAC fun inst =>
        (max 2 (numEdges inst) : ℝ) ^ (C * (max 1 (numEdges inst)) ^ 2) +
          ((encBRAC inst).length + 1 : ℝ) ^ d := by
  obtain ⟨C₀, d, hC₀, hdec⟩ := decidableInTimeO_of_polyTime_with_expPad
    decideBRACPadded_computableInPolyTime (bracPadExp_polyTime id') (fun inst =>
      (decideBRACPadded_eq_true_iff inst (expPad (bracPadExp inst))
        (by rw [expPad_length])).symm)
  refine ⟨1030 * C₀, d, by omega, hdec.mono 1 (fun inst => ?_) (fun _ => by positivity)⟩
  have hM1 : 1 ≤ max 1 (numEdges inst) := le_max_left _ _
  have hMsq : 1 ≤ (max 1 (numEdges inst)) ^ 2 := Nat.one_le_pow _ _ hM1
  have hexp : C₀ * bracPadExp inst ≤ 1030 * C₀ * (max 1 (numEdges inst)) ^ 2 := by
    unfold bracPadExp
    nlinarith
  have hpow : (2 : ℝ) ^ (C₀ * bracPadExp inst) ≤
      (max 2 (numEdges inst) : ℝ) ^ (1030 * C₀ * (max 1 (numEdges inst)) ^ 2) := by
    calc (2 : ℝ) ^ (C₀ * bracPadExp inst)
        ≤ (2 : ℝ) ^ (1030 * C₀ * (max 1 (numEdges inst)) ^ 2) :=
          pow_le_pow_right₀ (by norm_num) hexp
      _ ≤ (max 2 (numEdges inst) : ℝ) ^ (1030 * C₀ * (max 1 (numEdges inst)) ^ 2) := by
          gcongr
          exact_mod_cast (le_max_left 2 (numEdges inst))
  simp only [Nat.cast_one, one_mul]
  linarith

/-- Pure `m ^ O(m ^ 2)` running-time formulation of **Theorem 1 (`main.tex:288`)** on any
polynomially encoded family of instances `(encBRAC inst).length ≤ P * (max 1 m) ^ q` (such as
canonical connected graphs satisfying `|V| ≤ m + 1` as assumed in `main.tex:244`). -/
theorem brac_decidableInTimeO_of_poly_enc (P q : ℕ) :
    ∃ C : ℕ, 1 ≤ C ∧
      DecidableInTimeO
        {x : {inst : BRACInstance // (encBRAC inst).length ≤ P * (max 1 (numEdges inst)) ^ q} |
          x.1 ∈ BRAC}
        (Function.Embedding.subtype _ |>.trans encBRAC)
        fun x => (max 2 (numEdges x.1) : ℝ) ^ (C * (max 1 (numEdges x.1)) ^ 2) := by
  obtain ⟨C₀, d, hC₀, hcomp0⟩ := computableInO_of_polyTime_with_expPad
    decideBRACPadded_computableInPolyTime (bracPadExp_polyTime id')
  let S := {inst : BRACInstance // (encBRAC inst).length ≤ P * (max 1 (numEdges inst)) ^ q}
  let encS : S ↪ List Bool := (Function.Embedding.subtype _).trans encBRAC
  have hval_inO : ComputableInO (Subtype.val : S → BRACInstance) encS encBRAC
      (fun x => (encS x).length) (fun x => (encS x).length) :=
    ComputableInO.of_eq fun _ => rfl
  let C := 1030 * C₀ + (P + 2 + q) * (d + 1) + 4
  have hcomp_raw := hcomp0.comp hval_inO
  have hbound : ∀ x : S,
      (encS x).length + (2 ^ (C₀ * bracPadExp x.1) + ((encBRAC x.1).length + 1) ^ d) ≤
        4 * (max 2 (numEdges x.1)) ^ (C * (max 1 (numEdges x.1)) ^ 2) := by
    intro x
    set M := max 1 (numEdges x.1)
    have hM1 : 1 ≤ M := le_max_left _ _
    have hM2 : 1 ≤ M ^ 2 := Nat.one_le_pow _ _ hM1
    have hM_le2 : M ≤ M ^ 2 := Nat.le_self_pow (by decide) _
    have hlen : (encBRAC x.1).length ≤ P * M ^ q := x.2
    have hpoly_le : ((encBRAC x.1).length + 1) ^ d ≤ 2 ^ (((P + 2 + q) * (d + 1)) * M ^ 2) := by
      have h1 : (encBRAC x.1).length + 1 ≤ (P + 1) * M ^ q := by
        have : 1 ≤ M ^ q := Nat.one_le_pow _ _ hM1
        nlinarith [hlen]
      have h2 : (P + 1) * M ^ q ≤ 2 ^ (P + 1) * (2 ^ M) ^ q :=
        Nat.mul_le_mul (Nat.lt_two_pow_self (n := P + 1)).le
          (Nat.pow_le_pow_left (Nat.lt_two_pow_self (n := M)).le q)
      rw [← pow_mul, ← pow_add] at h2
      have h3 : ((encBRAC x.1).length + 1) ^ d ≤ (2 ^ (P + 1 + M * q)) ^ d :=
        Nat.pow_le_pow_left (h1.trans h2) d
      rw [← pow_mul] at h3
      have hexp : (P + 1 + M * q) * d ≤ (P + 2 + q) * (d + 1) * M ^ 2 := by
        have : P + 1 + M * q ≤ (P + 2 + q) * M ^ 2 := by nlinarith
        nlinarith
      exact h3.trans (Nat.pow_le_pow_right (by decide) hexp)
    have hlen_le : (encS x).length ≤ 2 ^ (((P + 2 + q) * (d + 1)) * M ^ 2) := by
      have h1 : (encS x).length ≤ P * M ^ q := x.2
      have h2 : P * M ^ q ≤ 2 ^ (P + 1) * (2 ^ M) ^ q :=
        Nat.mul_le_mul ((Nat.le_succ P).trans (Nat.lt_two_pow_self (n := P + 1)).le)
          (Nat.pow_le_pow_left (Nat.lt_two_pow_self (n := M)).le q)
      rw [← pow_mul, ← pow_add] at h2
      have hexp : P + 1 + M * q ≤ (P + 2 + q) * (d + 1) * M ^ 2 := by
        have h1' : P + 1 + M * q ≤ (P + 2 + q) * M ^ 2 := by nlinarith
        have h2' : (P + 2 + q) * M ^ 2 ≤ (P + 2 + q) * (d + 1) * M ^ 2 := by
          rw [show (P + 2 + q) * (d + 1) * M ^ 2 = (P + 2 + q) * M ^ 2 * (d + 1) by ring]
          exact Nat.le_mul_of_pos_right _ (Nat.succ_pos d)
        exact h1'.trans h2'
      exact (h1.trans h2).trans (Nat.pow_le_pow_right (by decide) hexp)
    have hpow_ge : 2 ^ ((1030 * C₀ + (P + 2 + q) * (d + 1)) * M ^ 2) ≤
        (max 2 (numEdges x.1)) ^ (C * M ^ 2) := by
      calc 2 ^ ((1030 * C₀ + (P + 2 + q) * (d + 1)) * M ^ 2)
          ≤ 2 ^ (C * M ^ 2) := Nat.pow_le_pow_right (by decide) (by dsimp only [C]; nlinarith)
        _ ≤ (max 2 (numEdges x.1)) ^ (C * M ^ 2) :=
            Nat.pow_le_pow_left (le_max_left 2 (numEdges x.1)) _
    have hA : 2 ^ (C₀ * bracPadExp x.1) ≤ (max 2 (numEdges x.1)) ^ (C * M ^ 2) := by
      have hexp1 : C₀ * bracPadExp x.1 ≤ 1030 * C₀ * M ^ 2 := by
        have hbp : bracPadExp x.1 = 1020 * M ^ 2 + 10 := rfl
        rw [hbp]; nlinarith
      have hexp2 : 1030 * C₀ * M ^ 2 ≤ (1030 * C₀ + (P + 2 + q) * (d + 1)) * M ^ 2 :=
        Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
      exact (Nat.pow_le_pow_right (by decide) (hexp1.trans hexp2)).trans hpow_ge
    have hB : ((encBRAC x.1).length + 1) ^ d ≤ (max 2 (numEdges x.1)) ^ (C * M ^ 2) :=
      hpoly_le.trans ((Nat.pow_le_pow_right (by decide) (by nlinarith)).trans hpow_ge)
    have hC' : (encS x).length ≤ (max 2 (numEdges x.1)) ^ (C * M ^ 2) :=
      hlen_le.trans ((Nat.pow_le_pow_right (by decide) (by nlinarith)).trans hpow_ge)
    omega
  have hcomp : ComputableInO
      ((fun inst => decideBRACPadded (inst, expPad (bracPadExp inst))) ∘ Subtype.val)
      encS encBool
      (fun x => (max 2 (numEdges x.1)) ^ (C * (max 1 (numEdges x.1)) ^ 2))
      (fun x => (max 2 (numEdges x.1)) ^ (C * (max 1 (numEdges x.1)) ^ 2)) :=
    hcomp_raw.mono 4 (fun x => (hbound x).trans (by omega))
      (fun x => (hbound x).trans (by omega))
  refine ⟨C, by omega, DecidableInTimeO.of_computableInO hcomp (fun x =>
    (decideBRACPadded_eq_true_iff x.1 (expPad (bracPadExp x.1))
      (by rw [expPad_length])).symm) fun x => ?_⟩
  push_cast
  exact le_rfl

/-- **Theorem 1 (`DTIME` membership)**: `BRAC ∈ DTIME encBRAC (fun L => 2 ^ (C * (L + 1) ^ 2))`,
used to lift polynomial-time kernelizations into `FPT` via `IsKernelization.mem_FPT`. -/
theorem brac_mem_DTIME :
    ∃ C : ℕ, BRAC ∈ DTIME encBRAC fun L => 2 ^ (C * (L + 1) ^ 2) := by
  obtain ⟨C₀, d, hC₀, hdec⟩ := decidableInTimeO_of_polyTime_with_expPad
    decideBRACPadded_computableInPolyTime (bracPadExp_polyTime id') (fun inst =>
      (decideBRACPadded_eq_true_iff inst (expPad (bracPadExp inst))
        (by rw [expPad_length])).symm)
  refine ⟨1030 * C₀ + d + 2, mem_DTIME_iff_decidableInTimeO.mpr ?_⟩
  refine hdec.mono 1 (fun inst => ?_) (fun _ => by positivity)
  set L := (encBRAC inst).length
  have hm_le_L : numEdges inst ≤ L := by
    have h1 := numEdges_le_graph_edges inst
    have h2 := inst.graph.length_vertices_add_length_edges_le_encGraph
    have h3 : (encGraph inst.graph).length ≤ L := by
      dsimp only [L]
      rw [length_encBRAC_eq]
      omega
    omega
  have hM_le : max 1 (numEdges inst) ≤ L + 1 := by
    rcases le_total 1 (numEdges inst) with h | h
    · rw [max_eq_right h]; omega
    · rw [max_eq_left h]; omega
  have hM2_le : (max 1 (numEdges inst)) ^ 2 ≤ (L + 1) ^ 2 := Nat.pow_le_pow_left hM_le 2
  have h1_le : 1 ≤ (L + 1) ^ 2 := Nat.one_le_pow _ _ (Nat.succ_pos _)
  have hexp1 : C₀ * bracPadExp inst ≤ 1030 * C₀ * (L + 1) ^ 2 := by
    unfold bracPadExp
    have : 1 ≤ (max 1 (numEdges inst)) ^ 2 :=
      Nat.one_le_pow _ _ (Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _))
    nlinarith
  have hL1_pow : (L + 1) ^ d ≤ 2 ^ (d * (L + 1) ^ 2) := by
    have h1 : L + 1 ≤ 2 ^ (L + 1) := (Nat.lt_two_pow_self (n := L + 1)).le
    have h2 : (L + 1) ^ d ≤ (2 ^ (L + 1)) ^ d := Nat.pow_le_pow_left h1 d
    rw [← pow_mul] at h2
    have h3 : (L + 1) * d ≤ d * (L + 1) ^ 2 := by
      have : L + 1 ≤ (L + 1) ^ 2 := Nat.le_self_pow (by decide) _
      nlinarith
    exact h2.trans (Nat.pow_le_pow_right (by decide) h3)
  have hsum_nat : 2 ^ (C₀ * bracPadExp inst) + (L + 1) ^ d ≤
      2 ^ ((1030 * C₀ + d + 2) * (L + 1) ^ 2) := by
    have hA : 2 ^ (C₀ * bracPadExp inst) ≤ 2 ^ ((1030 * C₀ + d + 1) * (L + 1) ^ 2) :=
      Nat.pow_le_pow_right (by decide) (by nlinarith)
    have hB : (L + 1) ^ d ≤ 2 ^ ((1030 * C₀ + d + 1) * (L + 1) ^ 2) :=
      hL1_pow.trans (Nat.pow_le_pow_right (by decide) (by nlinarith))
    calc 2 ^ (C₀ * bracPadExp inst) + (L + 1) ^ d
        ≤ 2 ^ ((1030 * C₀ + d + 1) * (L + 1) ^ 2) +
            2 ^ ((1030 * C₀ + d + 1) * (L + 1) ^ 2) := Nat.add_le_add hA hB
      _ = 2 ^ ((1030 * C₀ + d + 1) * (L + 1) ^ 2 + 1) := by rw [pow_succ]; ring
      _ ≤ 2 ^ ((1030 * C₀ + d + 2) * (L + 1) ^ 2) :=
          Nat.pow_le_pow_right (by decide) (by nlinarith)
  simp only [Nat.cast_one, one_mul]
  have hcast : ((2 ^ (C₀ * bracPadExp inst) + (L + 1) ^ d : ℕ) : ℝ) ≤
      ((2 ^ ((1030 * C₀ + d + 2) * (L + 1) ^ 2) : ℕ) : ℝ) := by exact_mod_cast hsum_nat
  push_cast at hcast ⊢
  linarith

end PolyTimeBRAC

end Papers.arxiv_2308_10600
