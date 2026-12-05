module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Selman Ipek, Cihan Okay, "The degenerate
   vertices of the $2$-qubit $\Lambda$-polytope and their update rules", arXiv:2312.10734 (v1),
   https://arxiv.org/abs/2312.10734v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_10734.ClassicalMermin
public import Papers.arxiv_2312_10734.MerminCnc
public import Papers.arxiv_2312_10734.MerminSignedRank

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Neighbors in the Mermin Polytope, CHSH Tightness Duality, and Errata

Adjacency (`IsPolytopeNeighbor merminHalfspaces`) among the $120$ vertices of $\mathrm{MP}$,
tight-CHSH neighbor duality and exact counts ($8 + 16 = 24$) for $\bar T_2$ vertices, midpoint
non-local cnc intersection and common-neighbor corollaries, and verified errata witnesses with
sharp repairs under standard Lean axioms.

## Main declarations

- `detCncSet_midpoint_eq`, `isNonLocalCncSet_detCncSet_midpoint`,
  `not_isPolytopeNeighbor_of_card_inter_eq_two`: midpoint deterministic cnc set and
  non-adjacency when $|\Omega_v \cap \Omega_w| = 2$.
- `isPolytopeNeighbor_merminHalfspaces_iff`,
  `isPolytopeNeighbor_merminHalfspaces_iff_coordDiff`, `merminVertex_neighbor_coord_diff`:
  loop-complement and $\pm 1$ coordinate-difference characterizations with the sharp side
  condition $|\Omega_p| + |\Omega_q| + |\Omega| \ge 16$ (at least two $\bar T_2$ sets).
- `isPolytopeNeighbor_canonV_canonVPrime`, `not_exists_cncSet_half_diff_canonV_canonVPrime`,
  `canonV_canonVPrime_coordDiff`: refutation of the printed $\pm 1/2$ difference formula on
  `(canonV, canonVPrime)` and its sharp $\pm 1$ repair.
- `erratum4bLeftParam`, `erratum4bRightParam`, `erratum4b_loopComplement_nonNeighbor`:
  loop-complement non-neighbor witness (`jointRank = 7 ≠ 8`).
- `halfspaceSlack_chshHalfspace_eq_zero_iff_isPolytopeNeighbor`,
  `card_merminT1VertexFinset_neighbors_of_t2Bar`,
  `card_merminT2VertexFinset_neighbors_of_t2Bar`, `card_merminVertexFinset_neighbors_of_t2Bar`:
  CHSH tightness duality and exact neighbor counts ($8, 16, 24$).
- `wVecParam`, `jointRank_canonV_wVec`, `jointRank_canonVPrime_wVec`,
  `corollary_common_neighbors_canonVPrime`: realizations of $w_0, w_1, w_2, w_3$, joint ranks
  $(7, 6, 6, 6)$ with `canonV`, and common neighbors with `canonVPrime`.

## Source correspondence (`ClassInt-v32.tex`, `arXiv:2312.10734v1`)

- Section 4.2 (`\label{pro:neighbors}`, lines 1061–1081; `\label{pro:wi}`, lines 1148–1207).
- Appendix B.1 (`\label{thm:MP1 neighbors}`, lines 2519–2583).

## Formalization Notes

- **Erratum #4a**: line 2542 writes $(-1)^{\varphi(a)}/2$ off $\Omega$; Mermin vertex differences
  are $\pm 1$ (`not_exists_cncSet_half_diff_canonV_canonVPrime`).
- **Erratum #4b**: when fewer than two of $\Omega_p, \Omega_q, \Omega$ are $\bar T_2$
  ($|\Omega_p| + |\Omega_q| + |\Omega| < 16$), the loop-complement conditions can hold with
  `jointRank < 8` (`erratum4b_loopComplement_nonNeighbor`).
- **Scope note on $w_2$**: `wVec 0, wVec 1, wVec 3 ∈ merminT2VertexFinset`, while
  `wVec 2 ∈ merminT1VertexFinset`.
-/

public section

namespace Papers.arxiv_2312_10734

@[simp] private lemma zmod2_val_zero : (0 : ZMod 2).val = 0 := rfl
@[simp] private lemma zmod2_val_one : (1 : ZMod 2).val = 1 := rfl

/-! ### 1. Midpoint Deterministic Set and Small-Intersection Non-Adjacency -/

/-- Midpoint of two Mermin vertices lies in the Mermin polytope. -/
lemma midpoint_mem_merminPolytopeSet (p q : MerminVertexParam) :
    (1 / 2 : ℝ) • merminVertex p + (1 / 2 : ℝ) • merminVertex q ∈ merminPolytopeSet := by
  rw [merminPolytopeSet_def, Convex.mem_polyhedron_iff]
  intro h hh
  have hp := Convex.mem_polyhedron_iff.mp
    (merminPolytopeSet_def ▸ merminVertex_mem_merminPolytopeSet p) h hh
  have hq := Convex.mem_polyhedron_iff.mp
    (merminPolytopeSet_def ▸ merminVertex_mem_merminPolytopeSet q) h hh
  simp only [map_add, map_smul, smul_eq_mul]; linarith

/-- Deterministic edge characterization at the midpoint of two Mermin vertices: `a ∈ detEdges`
iff `a` belongs to both supports and the two outcome assignments agree at `a`. -/
lemma mem_detEdges_midpoint_iff (p q : MerminVertexParam) (a : NonLocalPauli) :
    a ∈ detEdges ((1 / 2 : ℝ) • merminVertex p + (1 / 2 : ℝ) • merminVertex q) ↔
      a.1 ∈ p.Ω ∧ a.1 ∈ q.Ω ∧ p.γ a.1 = q.γ a.1 := by
  rw [mem_detEdges_iff]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, merminVertex_apply]
  by_cases hp : a.1 ∈ p.Ω <;> by_cases hq : a.1 ∈ q.Ω
  · simp only [hp, hq, ↓reduceIte, true_and]
    rcases zmod2_cases (p.γ a.1) with gp | gp <;>
      rcases zmod2_cases (q.γ a.1) with gq | gq <;> rw [gp, gq] <;> norm_num
  · simp only [hp, hq, ↓reduceIte, mul_zero, add_zero, true_and, false_and, iff_false]
    rcases zmod2_cases (p.γ a.1) with gp | gp <;> rw [gp] <;> norm_num
  · simp only [hp, hq, ↓reduceIte, mul_zero, zero_add, false_and, iff_false]
    rcases zmod2_cases (q.γ a.1) with gq | gq <;> rw [gq] <;> norm_num
  · simp only [hp, hq, ↓reduceIte, mul_zero, add_zero, abs_zero, zero_ne_one, false_and]

/-- Exact formula for `detCncSet` at the midpoint of two Mermin vertices. -/
theorem detCncSet_midpoint_eq (p q : MerminVertexParam) :
    detCncSet ((1 / 2 : ℝ) • merminVertex p + (1 / 2 : ℝ) • merminVertex q) =
      (p.Ω ∩ q.Ω).filter (fun a => a = 0 ∨ p.γ a = q.γ a) := by
  have hp_nl := (isNonLocalCncSet_iff p.Ω).mp (isNonLocalCncSet_of_mem_maxNonLocalCncFinset p.hΩ)
  have hq_nl := (isNonLocalCncSet_iff q.Ω).mp (isNonLocalCncSet_of_mem_maxNonLocalCncFinset q.hΩ)
  ext a
  rw [mem_detCncSet_iff, Finset.mem_filter, Finset.mem_inter]
  constructor
  · rintro (rfl | ⟨b, hb, rfl⟩)
    · exact ⟨⟨((isCncSet_iff p.Ω).mp hp_nl.1).1, ((isCncSet_iff q.Ω).mp hq_nl.1).1⟩, Or.inl rfl⟩
    · obtain ⟨hbp, hbq, hγ⟩ := (mem_detEdges_midpoint_iff p q b).mp hb
      exact ⟨⟨hbp, hbq⟩, Or.inr hγ⟩
  · rintro ⟨⟨hap, haq⟩, rfl | hγ⟩
    · exact Or.inl rfl
    · by_cases ha0 : a = 0
      · exact Or.inl ha0
      · exact Or.inr ⟨⟨a, hp_nl.2 a hap ha0⟩,
          (mem_detEdges_midpoint_iff p q _).mpr ⟨hap, haq, hγ⟩, rfl⟩

/-- The common-agreement subset `{a ∈ p.Ω ∩ q.Ω | a = 0 ∨ p.γ a = q.γ a}` is a non-local cnc
set. -/
theorem isNonLocalCncSet_detCncSet_midpoint (p q : MerminVertexParam) :
    IsNonLocalCncSet ((p.Ω ∩ q.Ω).filter (fun a => a = 0 ∨ p.γ a = q.γ a)) := by
  rw [← detCncSet_midpoint_eq p q]
  exact (isNonLocalCncSet_detCncSet (midpoint_mem_merminPolytopeSet p q)).1

/-- Combinatorial rank formula for `jointRank merminHalfspaces` at two Mermin vertices. -/
theorem jointRank_merminHalfspaces_eq_combRank (p q : MerminVertexParam) :
    jointRank merminHalfspaces (merminVertex p) (merminVertex q) =
      (detEdges ((1 / 2 : ℝ) • merminVertex p + (1 / 2 : ℝ) • merminVertex q)).card +
      (reducedActiveMermin ((1 / 2 : ℝ) • merminVertex p + (1 / 2 : ℝ) • merminVertex q)).card := by
  have hp := merminPolytopeSet_def ▸ merminVertex_mem_merminPolytopeSet p
  have hq := merminPolytopeSet_def ▸ merminVertex_mem_merminPolytopeSet q
  have hcomb := jointRank_eq_finrank_convex_comb merminHalfspaces hp hq
    (by norm_num : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1)
  rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at hcomb
  rw [hcomb]
  exact finrank_activeHalfspaces_mermin_eq_add (midpoint_mem_merminPolytopeSet p q)

/-- Adjacency in `merminHalfspaces` holds iff the midpoint combinatorial rank equals `8`. -/
theorem isPolytopeNeighbor_merminHalfspaces_iff_combRank (p q : MerminVertexParam) :
    IsPolytopeNeighbor merminHalfspaces (merminVertex p) (merminVertex q) ↔
      (detEdges ((1 / 2 : ℝ) • merminVertex p + (1 / 2 : ℝ) • merminVertex q)).card +
      (reducedActiveMermin
        ((1 / 2 : ℝ) • merminVertex p + (1 / 2 : ℝ) • merminVertex q)).card = 8 := by
  rw [isPolytopeNeighbor_iff, ← merminPolytopeSet_def, finrank_nonLocalVec,
    jointRank_merminHalfspaces_eq_combRank p q]
  simp only [merminVertex_mem_extremePoints_merminPolytopeSet, true_and]; omega

/-- Upper bound `jointRank merminHalfspaces ≤ |E_u| + 6` at the midpoint of two Mermin vertices.
-/
lemma jointRank_le_detEdges_card_add_six (p q : MerminVertexParam) :
    jointRank merminHalfspaces (merminVertex p) (merminVertex q) ≤
      (detEdges ((1 / 2 : ℝ) • merminVertex p + (1 / 2 : ℝ) • merminVertex q)).card + 6 := by
  rw [jointRank_merminHalfspaces_eq_combRank, card_reducedActiveMermin_eq_sum]
  have hsum : (∑ k : Fin 6, (reducedActiveOnTriangle
      ((1 / 2 : ℝ) • merminVertex p + (1 / 2 : ℝ) • merminVertex q) k).card) ≤ 6 :=
    (Finset.sum_le_sum fun k _ => card_reducedActiveOnTriangle_le_one _ k).trans (by simp)
  omega

/-- Two Mermin vertices whose supports intersect in only $2$ elements (`{0, a}`) have
`jointRank ≤ 7`, hence cannot be neighbors in `merminHalfspaces`. -/
theorem not_isPolytopeNeighbor_of_card_inter_eq_two {p q : MerminVertexParam}
    (hc : (p.Ω ∩ q.Ω).card = 2) :
    ¬ IsPolytopeNeighbor merminHalfspaces (merminVertex p) (merminVertex q) := by
  have hp_nl := (isNonLocalCncSet_iff p.Ω).mp (isNonLocalCncSet_of_mem_maxNonLocalCncFinset p.hΩ)
  have hq_nl := (isNonLocalCncSet_iff q.Ω).mp (isNonLocalCncSet_of_mem_maxNonLocalCncFinset q.hΩ)
  have h0_inter : (0 : PauliIdx) ∈ p.Ω ∩ q.Ω :=
    Finset.mem_inter.mpr ⟨((isCncSet_iff p.Ω).mp hp_nl.1).1, ((isCncSet_iff q.Ω).mp hq_nl.1).1⟩
  have hsub : (detEdges ((1 / 2 : ℝ) • merminVertex p + (1 / 2 : ℝ) • merminVertex q)).image
      Subtype.val ⊆ (p.Ω ∩ q.Ω).erase 0 := by
    rintro a ha
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨hbp, hbq, _⟩ := (mem_detEdges_midpoint_iff p q b).mp hb
    exact Finset.mem_erase.mpr ⟨b.2.ne_zero, Finset.mem_inter.mpr ⟨hbp, hbq⟩⟩
  have hdet_le :
      (detEdges ((1 / 2 : ℝ) • merminVertex p + (1 / 2 : ℝ) • merminVertex q)).card ≤ 1 := by
    calc (detEdges _).card = ((detEdges _).image Subtype.val).card :=
          (Finset.card_image_of_injective _ Subtype.val_injective).symm
      _ ≤ ((p.Ω ∩ q.Ω).erase 0).card := Finset.card_le_card hsub
      _ = 1 := by rw [Finset.card_erase_of_mem h0_inter, hc]
  intro hnbr
  have hrk := (isPolytopeNeighbor_iff _ _ _).mp hnbr
  have hle := jointRank_le_detEdges_card_add_six p q
  rw [finrank_nonLocalVec] at hrk; omega

/-! ### 2. Bitmask Reduction and Sharp Neighbor Characterization -/

private def shapeOfParam : Fin 6 ⊕ (Fin 3 × Fin 3) → Fin 15
  | Sum.inl k => ⟨k.1, by omega⟩
  | Sum.inr (i, j) => ⟨6 + 3 * i.1 + j.1, by omega⟩

private def paramOfShape (s : Fin 15) : Fin 6 ⊕ (Fin 3 × Fin 3) :=
  if h : s.1 < 6 then Sum.inl ⟨s.1, h⟩
  else Sum.inr (⟨(s.1 - 6) / 3, by omega⟩, ⟨(s.1 - 6) % 3, by omega⟩)

private lemma paramOfShape_shapeOfParam (r : Fin 6 ⊕ (Fin 3 × Fin 3)) :
    paramOfShape (shapeOfParam r) = r := by
  rcases r with k | ⟨i, j⟩
  · fin_cases k <;> decide
  · fin_cases i <;> fin_cases j <;> decide

private lemma shapeOfParam_paramOfShape (s : Fin 15) :
    shapeOfParam (paramOfShape s) = s := by
  fin_cases s <;> decide

private def signOfBits (c : ZMod 2 × ZMod 2 × ZMod 2) : Fin 8 :=
  ⟨4 * c.1.val + 2 * c.2.1.val + c.2.2.val, by
    rcases zmod2_cases c.1 with h1 | h1 <;> rcases zmod2_cases c.2.1 with h2 | h2 <;>
      rcases zmod2_cases c.2.2 with h3 | h3 <;> rw [h1, h2, h3] <;> decide⟩

private def bitsOfSign (n : Fin 8) : ZMod 2 × ZMod 2 × ZMod 2 :=
  (((n.1 / 4 : ℕ) : ZMod 2), (((n.1 / 2) % 2 : ℕ) : ZMod 2), ((n.1 % 2 : ℕ) : ZMod 2))

private lemma bitsOfSign_signOfBits (c : ZMod 2 × ZMod 2 × ZMod 2) :
    bitsOfSign (signOfBits c) = c := by
  rcases c with ⟨c1, c2, c3⟩
  rcases zmod2_cases c1 with rfl | rfl <;> rcases zmod2_cases c2 with rfl | rfl <;>
    rcases zmod2_cases c3 with rfl | rfl <;> decide

private def popcount9 (x : ℕ) : ℕ :=
  (1 &&& x) + (1 &&& (x >>> 1)) + (1 &&& (x >>> 2)) + (1 &&& (x >>> 3)) + (1 &&& (x >>> 4)) +
  (1 &&& (x >>> 5)) + (1 &&& (x >>> 6)) + (1 &&& (x >>> 7)) + (1 &&& (x >>> 8))

private lemma popcount9_eq_sum (x : ℕ) :
    popcount9 x = ∑ i : Fin 9, if x.testBit i.1 then 1 else 0 := by
  have hbit : ∀ i : ℕ, (1 &&& (x >>> i)) = if x.testBit i then 1 else 0 := fun i => by
    have hle : 1 &&& (x >>> i) ≤ 1 := Nat.and_le_left
    have hdef : x.testBit i = ((1 &&& (x >>> i)) != 0) := rfl
    rw [hdef]
    rcases (by omega : 1 &&& (x >>> i) = 0 ∨ 1 &&& (x >>> i) = 1) with h | h <;> simp [h]
  simp only [Fin.sum_univ_succ, Fin.isValue, Finset.univ_unique, Fin.default_eq_zero,
    Finset.sum_singleton, Fin.val_zero, Fin.val_succ, popcount9, ← hbit, Nat.shiftRight_zero]
  ring

private def triMask (k : Fin 6) : ℕ :=
  match k.1 with | 0 => 266 | 1 => 161 | 2 => 84 | 3 => 98 | 4 => 140 | _ => 273

private def fastSuppMask (s : Fin 15) : ℕ :=
  match s.1 with
  | 0 => 7 | 1 => 56 | 2 => 448 | 3 => 73 | 4 => 146 | 5 => 292
  | 6 => 433 | 7 => 362 | 8 => 220 | 9 => 398 | 10 => 341 | 11 => 227
  | 12 => 118 | 13 => 173 | _ => 283

private def fastT2BndMask (q : Fin 9) : ℕ :=
  match q.1 with
  | 0 => 432 | 1 => 360 | 2 => 216 | 3 => 390 | 4 => 325
  | 5 => 195 | 6 => 54 | 7 => 45 | _ => 27

private def get8 (a0 a1 a2 a3 a4 a5 a6 a7 : ℕ) : ℕ → ℕ
  | 0 => a0 | 1 => a1 | 2 => a2 | 3 => a3 | 4 => a4 | 5 => a5 | 6 => a6 | _ => a7

private def fastNegMask (s : Fin 15) (c : Fin 8) : ℕ :=
  match s.1 with
  | 0 => get8 0 4 2 6 1 5 3 7 c.1
  | 1 => get8 0 32 16 48 8 40 24 56 c.1
  | 2 => get8 0 256 128 384 64 320 192 448 c.1
  | 3 => get8 0 64 8 72 1 65 9 73 c.1
  | 4 => get8 0 128 16 144 2 130 18 146 c.1
  | 5 => get8 0 256 32 288 4 260 36 292 c.1
  | 6 => get8 256 416 16 176 129 33 401 305 c.1
  | 7 => get8 64 32 328 296 258 354 10 106 c.1
  | 8 => get8 128 208 8 88 68 20 204 156 c.1
  | 9 => get8 128 4 386 262 264 396 10 142 c.1
  | 10 => get8 256 324 1 69 80 20 337 277 c.1
  | 11 => get8 64 2 193 131 160 226 33 99 c.1
  | 12 => get8 32 52 2 22 80 68 114 102 c.1
  | 13 => get8 8 4 41 37 160 172 129 141 c.1
  | _ => get8 16 26 1 11 264 258 281 275 c.1

private def fastActMask (s : Fin 15) (c : Fin 8) : ℕ :=
  match s.1 with
  | 0 => get8 10144364 9815404 10107491 9778531 6998684 6669724 6961811 6632851 c.1
  | 1 => get8 11310794 11298362 6068682 6056250 10720965 10708533 5478853 5466421 c.1
  | 2 => get8 13216934 3779753 13020246 3583065 13194150 3756969 12997462 3560281 c.1
  | 3 => get8 10267754 10244970 9677925 9655141 7122074 7099290 6532245 6509461 c.1
  | 4 => get8 11126444 10929756 5884332 5687644 11089571 10892883 5847459 5650771 c.1
  | 5 => get8 13277894 3840713 13265462 3828281 12948934 3511753 12936502 3499321 c.1
  | 6 => get8 12162793 11953785 14260710 14051702 15111894 15296182 7772633 7956921 c.1
  | 7 => get8 13423566 13429822 3396557 3402813 3980491 3961659 12827847 12809015 c.1
  | 8 => get8 11447898 6183770 11251365 5987237 11360170 6139306 10966869 5746005 c.1
  | 9 => get8 13552222 13485486 4078171 4011435 3918509 3655005 13318823 13055319 c.1
  | 10 => get8 12234345 11884393 15380118 15030166 14310246 14003558 8018841 7712153 c.1
  | 11 => get8 10081260 10075363 6738908 6733011 9890940 9859955 6941884 6910899 c.1
  | 12 => get8 11202108 5631292 11189955 5619139 5954508 10868684 5929779 10843955 c.1
  | 13 => get8 10197733 10327530 7039669 7169466 10381946 9921909 7248602 6788565 c.1
  | _ => get8 14469486 13842791 15517342 14890647 11781741 12334699 7588253 8141211 c.1

private def rowNegMask (k : Fin 6) (d : ℕ) : ℕ :=
  match k.1 with
  | 0 => match d with | 0 => 0 | 1 => 264 | 2 => 258 | _ => 10
  | 1 => match d with | 0 => 0 | 1 => 129 | 2 => 33 | _ => 160
  | 2 => match d with | 0 => 0 | 1 => 20 | 2 => 80 | _ => 68
  | 3 => match d with | 0 => 32 | 1 => 64 | 2 => 2 | _ => 98
  | 4 => match d with | 0 => 128 | 1 => 4 | 2 => 8 | _ => 140
  | _ => match d with | 0 => 1 | 1 => 16 | 2 => 256 | _ => 273

private def fastVecInt (s : Fin 15) (c : Fin 8) (idx : Fin 9) : ℤ :=
  if (fastSuppMask s).testBit idx.1 then
    if (fastNegMask s c).testBit idx.1 then -1 else 1
  else 0

private def shapeEntryValid (s : Fin 15) : Bool :=
  (List.finRange 8).all fun c =>
    let z := rawMerminVecInt (paramOfShape s, bitsOfSign c)
    ((List.finRange 9).all fun idx =>
      let zi := z idx
      ((fastSuppMask s).testBit idx.1 == decide (zi ≠ 0)) &&
      ((fastNegMask s c).testBit idx.1 == decide (zi = -1)) &&
      (zi == fastVecInt s c idx)) &&
    ((List.finRange 6).all fun k =>
      let ov := triMask k &&& fastSuppMask s
      let pov := popcount9 ov
      ([0, 1] : List (ZMod 2)).all fun d1 =>
        ([0, 1] : List (ZMod 2)).all fun d2 =>
          let neg := ov &&& (rowNegMask k (2 * d1.val + d2.val) ^^^ fastNegMask s c)
          (fastActMask s c).testBit (4 * k.1 + 2 * d1.val + d2.val) ==
            decide (2 * popcount9 neg = pov + 1))

private lemma shapeEntryValid_all (s : Fin 15) : shapeEntryValid s = true := by
  fin_cases s <;> decide

private lemma fastSuppMask_lt (s : Fin 15) : fastSuppMask s < 512 := by
  fin_cases s <;> decide

private lemma triMask_lt (k : Fin 6) : triMask k < 512 := by
  fin_cases k <;> decide

private lemma triMask_spec (k : Fin 6) (idx : Fin 9) :
    (triMask k).testBit idx.1 = decide ((nlAt idx).1 ∈ nonLocalIsoSubspace k) := by
  revert idx; fin_cases k <;> decide

private lemma fastT2BndMask_spec (q : Fin 9) (idx : Fin 9) :
    (fastT2BndMask q).testBit idx.1 =
      decide ((nlAt idx).1 ∈ cncBoundary (t2BarCncOf ⟨q.1 / 3, by omega⟩ ⟨q.1 % 3, by omega⟩)) := by
  revert idx; fin_cases q <;> decide

private lemma rowNegMask_spec (k : Fin 6) (d1 d2 : ZMod 2) (idx : Fin 9) :
    merminRowInt k d1 d2 idx =
      if (triMask k).testBit idx.1 then
        if (rowNegMask k (2 * d1.val + d2.val)).testBit idx.1 then -1 else 1
      else 0 := by
  revert idx; fin_cases k <;> rcases zmod2_cases d1 with rfl | rfl <;>
    rcases zmod2_cases d2 with rfl | rfl <;> decide

private lemma dotInt9_row_vec_neg_one_iff (k : Fin 6) (d1 d2 : ZMod 2) (s : Fin 15) (c : Fin 8) :
    dotInt9 (merminRowInt k d1 d2) (fastVecInt s c) = -1 ↔
      2 * popcount9 ((triMask k &&& fastSuppMask s) &&&
        (rowNegMask k (2 * d1.val + d2.val) ^^^ fastNegMask s c)) =
        popcount9 (triMask k &&& fastSuppMask s) + 1 := by
  set ov := triMask k &&& fastSuppMask s
  set neg := ov &&& (rowNegMask k (2 * d1.val + d2.val) ^^^ fastNegMask s c)
  set pos := ov &&& (511 ^^^ (rowNegMask k (2 * d1.val + d2.val) ^^^ fastNegMask s c))
  have h511 : ∀ idx : Fin 9, (511 : ℕ).testBit idx.1 = true := fun idx => by
    fin_cases idx <;> decide
  have hbit : ∀ idx : Fin 9,
      (merminRowInt k d1 d2 idx * fastVecInt s c idx =
        (if pos.testBit idx.1 then (1 : ℤ) else 0) -
          (if neg.testBit idx.1 then (1 : ℤ) else 0)) ∧
      ((if ov.testBit idx.1 then (1 : ℕ) else 0) =
        (if pos.testBit idx.1 then 1 else 0) + (if neg.testBit idx.1 then 1 else 0)) := by
    intro idx; rw [rowNegMask_spec]; dsimp only [fastVecInt, pos, neg, ov]
    simp only [Nat.testBit_and, Nat.testBit_xor, h511 idx]
    cases (triMask k).testBit idx.1 <;> cases (fastSuppMask s).testBit idx.1 <;>
      cases (rowNegMask k (2 * d1.val + d2.val)).testBit idx.1 <;>
      cases (fastNegMask s c).testBit idx.1 <;> simp
  have hdot_eq : dotInt9 (merminRowInt k d1 d2) (fastVecInt s c) =
      ∑ idx : Fin 9, merminRowInt k d1 d2 idx * fastVecInt s c idx := rfl
  have hdot : dotInt9 (merminRowInt k d1 d2) (fastVecInt s c) =
      (popcount9 pos : ℤ) - (popcount9 neg : ℤ) := by
    rw [hdot_eq, popcount9_eq_sum, popcount9_eq_sum, Nat.cast_sum, Nat.cast_sum,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun idx _ => ?_
    rw [(hbit idx).1]; cases pos.testBit idx.1 <;> cases neg.testBit idx.1 <;> norm_num
  have hpop : popcount9 ov = popcount9 pos + popcount9 neg := by
    rw [popcount9_eq_sum, popcount9_eq_sum, popcount9_eq_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun idx _ => (hbit idx).2
  rw [hdot]; omega

private noncomputable def vertexCode (p : MerminVertexParam) : Fin 15 × Fin 8 :=
  (shapeOfParam (merminVertexParamEquiv p).1, signOfBits (merminVertexParamEquiv p).2)

private lemma vertexCode_symm (r : Fin 6 ⊕ (Fin 3 × Fin 3)) (c : ZMod 2 × ZMod 2 × ZMod 2) :
    vertexCode (merminVertexParamEquiv.symm (r, c)) = (shapeOfParam r, signOfBits c) := by
  dsimp only [vertexCode]; rw [merminVertexParamEquiv.apply_symm_apply]

private lemma merminVertex_eq_vecOfIntRow_vertexCode (p : MerminVertexParam) :
    merminVertex p = vecOfIntRow (rawMerminVecInt
      (paramOfShape (vertexCode p).1, bitsOfSign (vertexCode p).2)) := by
  dsimp only [vertexCode]; rw [paramOfShape_shapeOfParam, bitsOfSign_signOfBits]
  conv_lhs => rw [← merminVertexParamEquiv.symm_apply_apply p, merminVertex_eq_vecOfIntRow]

private def ΩOfShape (s : Fin 15) : Finset PauliIdx :=
  match paramOfShape s with
  | Sum.inl k => t1BarCncOf k
  | Sum.inr q => t2BarCncOf q.1 q.2

private lemma ΩOfShape_vertexCode (p : MerminVertexParam) :
    ΩOfShape (vertexCode p).1 = p.Ω := by
  dsimp only [ΩOfShape, vertexCode]; rw [paramOfShape_shapeOfParam]
  conv_rhs => rw [← merminVertexParamEquiv.symm_apply_apply p]
  rcases merminVertexParamEquiv p with ⟨k | q, c⟩ <;>
    simp [merminVertexParamEquiv_symm_inl_Ω, merminVertexParamEquiv_symm_inr_Ω]

private lemma ΩOfShape_mem_t2Bar_iff (s : Fin 15) :
    ΩOfShape s ∈ t2BarCncFinset ↔ 6 ≤ s.1 := by
  by_cases hs : s.1 < 6
  · have heq : ΩOfShape s = t1BarCncOf ⟨s.1, hs⟩ := by
      dsimp only [ΩOfShape, paramOfShape]; simp [hs]
    rw [heq]
    exact iff_of_false (Finset.disjoint_left.mp disjoint_t1BarCncFinset_t2BarCncFinset
      ((mem_t1BarCncFinset_iff_exists _).mpr ⟨_, rfl⟩)) (by omega)
  · have heq : ΩOfShape s = t2BarCncOf ⟨(s.1 - 6) / 3, by omega⟩ ⟨(s.1 - 6) % 3, by omega⟩ := by
      dsimp only [ΩOfShape, paramOfShape]; simp [hs]
    rw [heq]
    exact iff_of_true ((mem_t2BarCncFinset_iff_exists _).mpr ⟨_, _, rfl⟩) (by omega)

private lemma rawMerminVecInt_vertexCode_eq (p : MerminVertexParam) (idx : Fin 9) :
    (rawMerminVecInt (paramOfShape (vertexCode p).1, bitsOfSign (vertexCode p).2) idx : ℝ) =
      merminVertex p (nlAt idx) := by
  conv_rhs => rw [merminVertex_eq_vecOfIntRow_vertexCode p, vecOfIntRow_nlAt]

private lemma fastSuppMask_testBit (p : MerminVertexParam) (idx : Fin 9) :
    (fastSuppMask (vertexCode p).1).testBit idx.1 = decide ((nlAt idx).1 ∈ p.Ω) := by
  have hv := shapeEntryValid_all (vertexCode p).1
  simp only [shapeEntryValid, List.all_eq_true, Bool.and_eq_true, beq_iff_eq] at hv
  rw [((hv (vertexCode p).2 (List.mem_finRange _)).1 idx (List.mem_finRange _)).1.1]
  have hev := (rawMerminVecInt_vertexCode_eq p idx).trans (merminVertex_apply p (nlAt idx))
  by_cases hm : (nlAt idx).1 ∈ p.Ω
  · simp only [hm, ↓reduceIte, decide_true] at hev ⊢
    refine decide_eq_true fun h => ?_
    rw [h, Int.cast_zero] at hev
    rcases zmod2_cases (p.γ (nlAt idx).1) with hg | hg <;>
      simp only [hg, zmod2_val_zero, zmod2_val_one, pow_zero, pow_one] at hev <;> norm_num at hev
  · simp only [hm, ↓reduceIte, decide_false] at hev ⊢
    exact decide_eq_false (by intro h; exact h (by exact_mod_cast hev))

private lemma fastNegMask_testBit (p : MerminVertexParam) (idx : Fin 9) :
    (fastNegMask (vertexCode p).1 (vertexCode p).2).testBit idx.1 =
      decide ((nlAt idx).1 ∈ p.Ω ∧ p.γ (nlAt idx).1 = 1) := by
  have hv := shapeEntryValid_all (vertexCode p).1
  simp only [shapeEntryValid, List.all_eq_true, Bool.and_eq_true, beq_iff_eq] at hv
  rw [((hv (vertexCode p).2 (List.mem_finRange _)).1 idx (List.mem_finRange _)).1.2]
  have hev := (rawMerminVecInt_vertexCode_eq p idx).trans (merminVertex_apply p (nlAt idx))
  by_cases hm : (nlAt idx).1 ∈ p.Ω
  · rcases zmod2_cases (p.γ (nlAt idx).1) with hg | hg <;>
      simp only [hm, hg, true_and, ↓reduceIte, zmod2_val_zero, zmod2_val_one,
        pow_zero, pow_one] at hev ⊢
    · rw [show rawMerminVecInt (paramOfShape (vertexCode p).1,
        bitsOfSign (vertexCode p).2) idx = 1 from by exact_mod_cast hev]; decide
    · rw [show rawMerminVecInt (paramOfShape (vertexCode p).1,
        bitsOfSign (vertexCode p).2) idx = -1 from by exact_mod_cast hev]; decide
  · simp only [hm, false_and, decide_false, ↓reduceIte] at hev ⊢
    rw [show rawMerminVecInt (paramOfShape (vertexCode p).1,
      bitsOfSign (vertexCode p).2) idx = 0 from by exact_mod_cast hev]; decide

private lemma mem_nonLocalIsoSubspace_iff_merminRowInt_ne_zero
    (k : Fin 6) (d1 d2 : ZMod 2) (idx : Fin 9) :
    (nlAt idx).1 ∈ nonLocalIsoSubspace k ↔ merminRowInt k d1 d2 idx ≠ 0 := by
  revert idx; fin_cases k <;> rcases zmod2_cases d1 with rfl | rfl <;>
    rcases zmod2_cases d2 with rfl | rfl <;> decide

private lemma eq_of_forall_nlAt_mem_nonLocalIsoSubspace {k k' : Fin 6}
    (h : ∀ idx : Fin 9, (nlAt idx).1 ∈ nonLocalIsoSubspace k ↔
      (nlAt idx).1 ∈ nonLocalIsoSubspace k') : k = k' := by
  fin_cases k <;> fin_cases k' <;> first | rfl | (exfalso; revert h; decide)

private lemma eq_k_of_merminHalfspace_eq {k k' : Fin 6} {c1 c2 d1 d2 : ZMod 2}
    (heq : merminHalfspaceOf k c1 c2 = merminHalfspace (nonLocalStabParamOf k' d1 d2)) :
    k = k' := by
  refine eq_of_forall_nlAt_mem_nonLocalIsoSubspace fun idx => ?_
  have hval := congrArg (fun h : Convex.AffineHalfspace ℝ NonLocalVec =>
    h.lin (Pi.single (nlAt idx) (1 : ℝ))) heq
  have hr : (merminHalfspace (nonLocalStabParamOf k' d1 d2)).lin (Pi.single (nlAt idx) (1 : ℝ)) =
      (merminRowInt k' d1 d2 idx : ℝ) := by
    rw [merminHalfspace_lin_eq_linOfIntRow, linOfIntRow_apply, Finset.sum_eq_single idx]
    · simp
    · intro j _ hj; simp [Pi.single_eq_of_ne (fun he => hj (nlAt_injective he))]
    · intro hm; exact absurd (Finset.mem_univ idx) hm
  have hval' : merminIncidenceCoeff (merminHalfspaceOf k c1 c2) (nlAt idx) =
      (merminRowInt k' d1 d2 idx : ℝ) := by
    rw [merminIncidenceCoeff_apply, hval, hr]
  rw [merminIncidenceCoeff_merminHalfspaceOf] at hval'
  rw [mem_nonLocalIsoSubspace_iff_merminRowInt_ne_zero k' d1 d2 idx]
  by_cases hm : (nlAt idx).1 ∈ nonLocalIsoSubspace k
  · simp only [hm, ↓reduceIte] at hval'
    refine iff_of_true hm fun hz => ?_
    rw [hz, Int.cast_zero] at hval'
    rcases zmod2_cases ((nonLocalStabParam k c1 c2).1.γ (nlAt idx).1) with hg | hg <;>
      simp [hg] at hval'
  · simp only [hm, ↓reduceIte] at hval'
    exact iff_of_false hm (not_not.mpr (by exact_mod_cast hval'.symm))

private lemma exists_merminHalfspaceOf_iff_exists_nonLocalStabParamOf (p q : MerminVertexParam)
    (k : Fin 6) :
    (∃ c1 c2 : ZMod 2,
      (merminHalfspaceOf k c1 c2).lin (merminVertex p) = -1 ∧
      (merminHalfspaceOf k c1 c2).lin (merminVertex q) = -1) ↔
      ∃ d1 d2 : ZMod 2,
        (merminHalfspace (nonLocalStabParamOf k d1 d2)).lin (merminVertex p) = -1 ∧
        (merminHalfspace (nonLocalStabParamOf k d1 d2)).lin (merminVertex q) = -1 := by
  constructor
  · rintro ⟨c1, c2, hp, hq⟩
    obtain ⟨s, hs⟩ := (mem_merminHalfspaces_iff _).mp (merminHalfspaceOf_mem k c1 c2)
    obtain ⟨⟨k', d1, d2⟩, hsp⟩ := nonLocalStabParamOf_surjective s
    have heq : merminHalfspaceOf k c1 c2 = merminHalfspace (nonLocalStabParamOf k' d1 d2) :=
      hs.symm.trans (congrArg merminHalfspace hsp.symm)
    obtain rfl := eq_k_of_merminHalfspace_eq heq
    exact ⟨d1, d2, heq ▸ hp, heq ▸ hq⟩
  · rintro ⟨d1, d2, hp, hq⟩
    have hmem : merminHalfspace (nonLocalStabParamOf k d1 d2) ∈
        Convex.activeHalfspaces merminHalfspaces (merminVertex p) :=
      Convex.mem_activeHalfspaces_iff.mpr
        ⟨(mem_merminHalfspaces_iff _).mpr ⟨_, rfl⟩, hp.trans (merminHalfspace_rhs _).symm⟩
    obtain ⟨k', hk'⟩ := (mem_activeHalfspaces_mermin_iff_exists _ _).mp hmem
    obtain ⟨⟨c1, c2, heq⟩, _⟩ := (mem_activeMerminOnTriangle_iff _ _ _).mp hk'
    obtain rfl := eq_k_of_merminHalfspace_eq heq
    exact ⟨c1, c2, heq.symm ▸ hp, heq.symm ▸ hq⟩

private lemma fastActMask_testBit (p : MerminVertexParam) (k : Fin 6) (d1 d2 : ZMod 2) :
    (fastActMask (vertexCode p).1 (vertexCode p).2).testBit (4 * k.1 + 2 * d1.val + d2.val) =
      decide ((merminHalfspace (nonLocalStabParamOf k d1 d2)).lin (merminVertex p) = -1) := by
  have hv := shapeEntryValid_all (vertexCode p).1
  simp only [shapeEntryValid, List.all_eq_true, Bool.and_eq_true, beq_iff_eq] at hv
  have hd1m : d1 ∈ ([0, 1] : List (ZMod 2)) := by rcases zmod2_cases d1 with rfl | rfl <;> decide
  have hd2m : d2 ∈ ([0, 1] : List (ZMod 2)) := by rcases zmod2_cases d2 with rfl | rfl <;> decide
  have ha := (hv (vertexCode p).2 (List.mem_finRange _)).2 k (List.mem_finRange _) d1 hd1m d2 hd2m
  have hvec : rawMerminVecInt (paramOfShape (vertexCode p).1, bitsOfSign (vertexCode p).2) =
      fastVecInt (vertexCode p).1 (vertexCode p).2 := funext fun idx =>
    ((hv (vertexCode p).2 (List.mem_finRange _)).1 idx (List.mem_finRange _)).2
  rw [ha, decide_eq_decide, ← dotInt9_row_vec_neg_one_iff, ← hvec,
    merminVertex_eq_vecOfIntRow_vertexCode, merminHalfspace_lin_eq_linOfIntRow,
    linOfIntRow_vecOfIntRow]
  norm_cast

private def triBit (det actBoth : ℕ) (k : Fin 6) : ℕ :=
  let y := det &&& triMask k
  if (y &&& (y - 1) == 0) && (((actBoth >>> (4 * k.1)) &&& 15) != 0) then 1 else 0

private lemma popcount9_le_one_iff {y : ℕ} (hy : y < 512) :
    popcount9 y ≤ 1 ↔ (y &&& (y - 1) == 0) = true := by
  have h : ∀ (a : Fin 16) (b : Fin 32), popcount9 (32 * a.1 + b.1) ≤ 1 ↔
      ((32 * a.1 + b.1) &&& ((32 * a.1 + b.1) - 1) == 0) = true := by
    intro a; fin_cases a <;> decide
  have hres := h ⟨y / 32, by omega⟩ ⟨y % 32, by omega⟩
  dsimp only at hres; rwa [Nat.div_add_mod y 32] at hres

private lemma triActBit_iff (actBoth : ℕ) (k : Fin 6) :
    (actBoth.testBit (4 * k.1) || actBoth.testBit (4 * k.1 + 1) ||
      actBoth.testBit (4 * k.1 + 2) || actBoth.testBit (4 * k.1 + 3)) =
      (((actBoth >>> (4 * k.1)) &&& 15) != 0) := by
  have hm_lt : (actBoth >>> (4 * k.1)) &&& 15 < 16 :=
    Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
  have h16 : ∀ n : Fin 16,
      (n.1.testBit 0 || n.1.testBit 1 || n.1.testBit 2 || n.1.testBit 3) = (n.1 != 0) := by decide
  have hb : ∀ j < 4, ((actBoth >>> (4 * k.1)) &&& 15).testBit j =
      actBoth.testBit (4 * k.1 + j) := fun j hj => by
    have h15 : (15 : ℕ).testBit j = true := by
      rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl <;> decide
    rw [Nat.testBit_and, Nat.testBit_shiftRight, h15, Bool.and_true]
  rw [← h16 ⟨(actBoth >>> (4 * k.1)) &&& 15, hm_lt⟩]
  dsimp only; rw [hb 0 (by omega), hb 1 (by omega), hb 2 (by omega), hb 3 (by omega)]; rfl

private def combRankFast (s1 : Fin 15) (c1 : Fin 8) (s2 : Fin 15) (c2 : Fin 8) : ℕ :=
  let det :=
    fastSuppMask s1 &&& fastSuppMask s2 &&& (511 ^^^ (fastNegMask s1 c1 ^^^ fastNegMask s2 c2))
  let actBoth := fastActMask s1 c1 &&& fastActMask s2 c2
  popcount9 det +
    (triBit det actBoth 0 + triBit det actBoth 1 + triBit det actBoth 2 +
      triBit det actBoth 3 + triBit det actBoth 4 + triBit det actBoth 5)

private lemma card_filter_nlAt {P : NonLocalPauli → Prop} [DecidablePred P] (m : ℕ)
    (hm : ∀ idx : Fin 9, m.testBit idx.1 = decide (P (nlAt idx))) :
    (Finset.univ.filter P).card = popcount9 m := by
  have heq : Finset.univ.filter P =
      (Finset.univ.filter (fun idx : Fin 9 => P (nlAt idx))).image nlAt := by
    ext a; obtain ⟨idx, rfl⟩ := nlAt_surjective a; simp [nlAt_injective.eq_iff]
  rw [heq, Finset.card_image_of_injective _ nlAt_injective, Finset.card_filter, popcount9_eq_sum]
  refine Finset.sum_congr rfl fun idx _ => ?_
  rw [hm idx]; by_cases hp : P (nlAt idx) <;> simp [hp]

private lemma detMask_testBit (p q : MerminVertexParam) (idx : Fin 9) :
    (fastSuppMask (vertexCode p).1 &&& fastSuppMask (vertexCode q).1 &&&
      (511 ^^^ (fastNegMask (vertexCode p).1 (vertexCode p).2 ^^^
        fastNegMask (vertexCode q).1 (vertexCode q).2))).testBit idx.1 =
      decide (nlAt idx ∈ detEdges
        ((1 / 2 : ℝ) • merminVertex p + (1 / 2 : ℝ) • merminVertex q)) := by
  have h511 : (511 : ℕ).testBit idx.1 = true := by fin_cases idx <;> decide
  rw [Nat.testBit_and, Nat.testBit_and, Nat.testBit_xor, Nat.testBit_xor, h511]
  rw [fastSuppMask_testBit p idx, fastSuppMask_testBit q idx,
    fastNegMask_testBit p idx, fastNegMask_testBit q idx]
  simp only [mem_detEdges_midpoint_iff]
  by_cases hp : (nlAt idx).1 ∈ p.Ω <;> by_cases hq : (nlAt idx).1 ∈ q.Ω <;>
    rcases zmod2_cases (p.γ (nlAt idx).1) with gp | gp <;>
    rcases zmod2_cases (q.γ (nlAt idx).1) with gq | gq <;>
    simp [hp, hq, gp, gq]

private lemma combRank_eq_combRankFast (p q : MerminVertexParam) :
    (detEdges ((1 / 2 : ℝ) • merminVertex p + (1 / 2 : ℝ) • merminVertex q)).card +
      (reducedActiveMermin ((1 / 2 : ℝ) • merminVertex p + (1 / 2 : ℝ) • merminVertex q)).card =
      combRankFast (vertexCode p).1 (vertexCode p).2 (vertexCode q).1 (vertexCode q).2 := by
  classical
  set u := (1 / 2 : ℝ) • merminVertex p + (1 / 2 : ℝ) • merminVertex q
  set det := fastSuppMask (vertexCode p).1 &&& fastSuppMask (vertexCode q).1 &&&
    (511 ^^^ (fastNegMask (vertexCode p).1 (vertexCode p).2 ^^^
      fastNegMask (vertexCode q).1 (vertexCode q).2))
  set actBoth := fastActMask (vertexCode p).1 (vertexCode p).2 &&&
    fastActMask (vertexCode q).1 (vertexCode q).2
  have hdet_card : (detEdges u).card = popcount9 det := by
    have hfilt : detEdges u = Finset.univ.filter (fun a : NonLocalPauli => a ∈ detEdges u) := by
      ext; simp
    rw [hfilt]; exact card_filter_nlAt det (detMask_testBit p q)
  have hu_act : Convex.activeHalfspaces merminHalfspaces u =
      jointActiveHalfspaces merminHalfspaces (merminVertex p) (merminVertex q) := by
    have h := activeHalfspaces_convex_comb merminHalfspaces
      (merminPolytopeSet_def ▸ merminVertex_mem_merminPolytopeSet p)
      (merminPolytopeSet_def ▸ merminVertex_mem_merminPolytopeSet q)
      (by norm_num : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1)
    rwa [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at h
  have hred_card : (reducedActiveMermin u).card = ∑ k : Fin 6, triBit det actBoth k := by
    rw [card_reducedActiveMermin_eq_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have htri_card : (detEdgesOnTriangle u k).card = popcount9 (det &&& triMask k) := by
      have hf : detEdgesOnTriangle u k =
          Finset.univ.filter (fun a : NonLocalPauli =>
            a ∈ detEdges u ∧ a.1 ∈ nonLocalIsoSubspace k) := by
        ext a; simp [mem_detEdgesOnTriangle_iff]
      rw [hf]
      refine card_filter_nlAt (det &&& triMask k) fun idx => ?_
      rw [Nat.testBit_and, detMask_testBit p q idx, triMask_spec k idx, ← Bool.decide_and]
    have hact_iff : (activeMerminOnTriangle u k).Nonempty ↔
        (actBoth.testBit (4 * k.1) || actBoth.testBit (4 * k.1 + 1) ||
          actBoth.testBit (4 * k.1 + 2) || actBoth.testBit (4 * k.1 + 3)) = true := by
      have h1 : (activeMerminOnTriangle u k).Nonempty ↔
          ∃ c1 c2 : ZMod 2, (merminHalfspaceOf k c1 c2).lin u = -1 :=
        ⟨fun ⟨h, hh⟩ => let ⟨⟨c1, c2, heq⟩, hl⟩ := (mem_activeMerminOnTriangle_iff u k h).mp hh
          ⟨c1, c2, heq ▸ hl⟩,
         fun ⟨c1, c2, hl⟩ => ⟨_, (mem_activeMerminOnTriangle_iff u k _).mpr ⟨⟨c1, c2, rfl⟩, hl⟩⟩⟩
      have h2 : (∃ c1 c2 : ZMod 2, (merminHalfspaceOf k c1 c2).lin u = -1) ↔
          ∃ c1 c2 : ZMod 2,
            (merminHalfspaceOf k c1 c2).lin (merminVertex p) = -1 ∧
            (merminHalfspaceOf k c1 c2).lin (merminVertex q) = -1 := by
        refine exists₂_congr fun c1 c2 => ?_
        have heq := Finset.ext_iff.mp hu_act (merminHalfspaceOf k c1 c2)
        rw [Convex.mem_activeHalfspaces_iff, mem_jointActiveHalfspaces_iff] at heq
        simpa [merminHalfspaceOf_mem k c1 c2, merminHalfspaceOf_rhs k c1 c2] using heq
      rw [h1, h2, exists_merminHalfspaceOf_iff_exists_nonLocalStabParamOf p q k]
      have h3 : (∃ d1 d2 : ZMod 2,
          (merminHalfspace (nonLocalStabParamOf k d1 d2)).lin (merminVertex p) = -1 ∧
          (merminHalfspace (nonLocalStabParamOf k d1 d2)).lin (merminVertex q) = -1) ↔
          ∃ d1 d2 : ZMod 2,
            (fastActMask (vertexCode p).1 (vertexCode p).2).testBit
              (4 * k.1 + 2 * d1.val + d2.val) = true ∧
            (fastActMask (vertexCode q).1 (vertexCode q).2).testBit
              (4 * k.1 + 2 * d1.val + d2.val) = true := by
        refine exists₂_congr fun d1 d2 => ?_
        rw [fastActMask_testBit p k d1 d2, fastActMask_testBit q k d1 d2]; simp
      rw [h3]
      simp only [actBoth, Bool.or_eq_true, Nat.testBit_and, Bool.and_eq_true]
      constructor
      · rintro ⟨d1, d2, hp, hq⟩
        rcases zmod2_cases d1 with rfl | rfl <;> rcases zmod2_cases d2 with rfl | rfl <;>
          simp_all
      · rintro (((h | h) | h) | h)
        · exact ⟨0, 0, by simpa using h⟩
        · exact ⟨0, 1, by simpa using h⟩
        · exact ⟨1, 0, by simpa using h⟩
        · exact ⟨1, 1, by simpa using h⟩
    have hy_lt : det &&& triMask k < 512 :=
      Nat.lt_of_le_of_lt Nat.and_le_right (triMask_lt k)
    have hle_iff : ((det &&& triMask k) &&& ((det &&& triMask k) - 1) == 0) = true ↔
        (detEdgesOnTriangle u k).card ≤ 1 := by
      rw [← popcount9_le_one_iff hy_lt, htri_card]
    have hact_bit : (((actBoth >>> (4 * k.1)) &&& 15) != 0) = true ↔
        (activeMerminOnTriangle u k).Nonempty := by
      rw [← triActBit_iff actBoth k, ← hact_iff]
    dsimp only [triBit]
    by_cases hle : (detEdgesOnTriangle u k).card ≤ 1
    · by_cases hne : (activeMerminOnTriangle u k).Nonempty
      · obtain ⟨_, _, hreq⟩ := reducedActiveOnTriangle_eq_singleton_of_nonempty hle hne
        rw [hreq, Finset.card_singleton]; simp [hle_iff.mpr hle, hact_bit.mpr hne]
      · have hempty : reducedActiveOnTriangle u k = ∅ := Finset.eq_empty_iff_forall_notMem.mpr
          fun h hh => hne ⟨h, reducedActiveOnTriangle_subset u k hh⟩
        rw [hempty, Finset.card_empty]; simp [mt hact_bit.mp hne]
    · rw [reducedActiveOnTriangle_eq_empty_of_gt_one (by omega), Finset.card_empty]
      simp [mt hle_iff.mp hle]
  dsimp only [combRankFast]
  rw [hdet_card, hred_card, Fin.sum_univ_six]

private def loopCompFast (s1 s2 : Fin 15) : ℕ :=
  511 ^^^ (fastSuppMask s1 ^^^ fastSuppMask s2)

private def fastIsMaxCnc (m : ℕ) : Bool :=
  m == 7 || m == 56 || m == 448 || m == 73 || m == 146 || m == 292 ||
  m == 433 || m == 362 || m == 220 || m == 398 || m == 341 || m == 227 ||
  m == 118 || m == 173 || m == 283

private lemma fastIsMaxCnc_iff_exists (m : ℕ) :
    fastIsMaxCnc m = true ↔ ∃ t : Fin 15, m = fastSuppMask t := by
  simp only [fastIsMaxCnc, Bool.or_eq_true, beq_iff_eq]
  constructor
  · rintro ((((((((((((((h|h)|h)|h)|h)|h)|h)|h)|h)|h)|h)|h)|h)|h)|h) <;> first
      | exact ⟨0, h⟩ | exact ⟨1, h⟩ | exact ⟨2, h⟩ | exact ⟨3, h⟩ | exact ⟨4, h⟩
      | exact ⟨5, h⟩ | exact ⟨6, h⟩ | exact ⟨7, h⟩ | exact ⟨8, h⟩ | exact ⟨9, h⟩
      | exact ⟨10, h⟩ | exact ⟨11, h⟩ | exact ⟨12, h⟩ | exact ⟨13, h⟩ | exact ⟨14, h⟩
  · rintro ⟨t, rfl⟩; fin_cases t <;> decide

private def fastAgreeInter (s1 : Fin 15) (c1 : Fin 8) (s2 : Fin 15) (c2 : Fin 8) : Bool :=
  ((fastSuppMask s1 &&& fastSuppMask s2) &&& (fastNegMask s1 c1 ^^^ fastNegMask s2 c2)) == 0

private def fastNeighborCond (s1 : Fin 15) (c1 : Fin 8) (s2 : Fin 15) (c2 : Fin 8) : Bool :=
  fastIsMaxCnc (loopCompFast s1 s2) && fastAgreeInter s1 c1 s2 c2 &&
    decide (16 ≤ (1 + popcount9 (fastSuppMask s1)) + (1 + popcount9 (fastSuppMask s2)) +
      (1 + popcount9 (loopCompFast s1 s2)))

private def fastNeighborCondValid (s1 : Fin 15) : Bool :=
  (List.finRange 8).all fun c1 =>
    (List.finRange 15).all fun s2 =>
      (List.finRange 8).all fun c2 =>
        decide (combRankFast s1 c1 s2 c2 = 8) == fastNeighborCond s1 c1 s2 c2

private lemma fastNeighborCondValid_0 :
    ∀ i : Fin 5, fastNeighborCondValid ⟨i.1, by omega⟩ = true := by decide
private lemma fastNeighborCondValid_1 :
    ∀ i : Fin 5, fastNeighborCondValid ⟨5 + i.1, by omega⟩ = true := by decide
private lemma fastNeighborCondValid_2 :
    ∀ i : Fin 5, fastNeighborCondValid ⟨10 + i.1, by omega⟩ = true := by decide

private lemma fastNeighborCondValid_all (s1 : Fin 15) : fastNeighborCondValid s1 = true := by
  fin_cases s1
  exacts [fastNeighborCondValid_0 0, fastNeighborCondValid_0 1, fastNeighborCondValid_0 2,
    fastNeighborCondValid_0 3, fastNeighborCondValid_0 4, fastNeighborCondValid_1 0,
    fastNeighborCondValid_1 1, fastNeighborCondValid_1 2, fastNeighborCondValid_1 3,
    fastNeighborCondValid_1 4, fastNeighborCondValid_2 0, fastNeighborCondValid_2 1,
    fastNeighborCondValid_2 2, fastNeighborCondValid_2 3, fastNeighborCondValid_2 4]

private def fastT2BndCond (q1 : Fin 9) (c1 : Fin 8) (s2 : Fin 15) (c2 : Fin 8) : Bool :=
  decide (popcount9 (fastT2BndMask q1 &&& fastSuppMask s2) = 2) &&
    (((fastT2BndMask q1 &&& fastSuppMask s2) &&&
      (fastNegMask ⟨6 + q1.1, by omega⟩ c1 ^^^ fastNegMask s2 c2)) == 0)

private def fastT2BndCondValid (q1 : Fin 9) : Bool :=
  (List.finRange 8).all fun c1 =>
    (List.finRange 15).all fun s2 =>
      (List.finRange 8).all fun c2 =>
        decide (combRankFast ⟨6 + q1.1, by omega⟩ c1 s2 c2 = 8) ==
          fastT2BndCond q1 c1 s2 c2

private lemma fastT2BndCondValid_all (q1 : Fin 9) : fastT2BndCondValid q1 = true := by
  fin_cases q1 <;> decide

private lemma card_eq_one_add_popcount9 {Ω : Finset PauliIdx}
    (h0 : (0 : PauliIdx) ∈ Ω) (hnl : ∀ a ∈ Ω, a ≠ 0 → IsNonLocalPauli a)
    {m : ℕ} (hm : ∀ idx : Fin 9, m.testBit idx.1 = decide ((nlAt idx).1 ∈ Ω)) :
    Ω.card = 1 + popcount9 m := by
  have heq : Ω = insert 0 ((Finset.univ.filter (fun a : NonLocalPauli => a.1 ∈ Ω)).image
      Subtype.val) := by
    ext a
    simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ha => if ha0 : a = 0 then Or.inl ha0 else Or.inr ⟨⟨a, hnl a ha ha0⟩, ha, rfl⟩,
      fun h => h.elim (fun h0' => h0' ▸ h0) (fun ⟨_, hb, hb'⟩ => hb' ▸ hb)⟩
  have hnot0 : (0 : PauliIdx) ∉
      (Finset.univ.filter (fun a : NonLocalPauli => a.1 ∈ Ω)).image Subtype.val := by
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, not_exists, not_and]
    intro a _ ha0; exact a.2.ne_zero ha0
  rw [heq, Finset.card_insert_of_notMem hnot0,
    Finset.card_image_of_injective _ Subtype.val_injective, card_filter_nlAt m hm, Nat.add_comm]

private lemma nat_eq_of_lt_512_testBit_eq {a b : ℕ} (ha : a < 512) (hb : b < 512)
    (h : ∀ idx : Fin 9, a.testBit idx.1 = b.testBit idx.1) : a = b := by
  refine Nat.eq_of_testBit_eq fun i => ?_
  by_cases hi : i < 9
  · exact h ⟨i, hi⟩
  · have h29 : (512 : ℕ) ≤ 2 ^ i :=
      le_trans (by decide : 512 ≤ 2 ^ 9) (Nat.pow_le_pow_right (by norm_num) (by omega))
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le ha h29),
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hb h29)]

private lemma mask_lt_512_eq_zero_iff (m : ℕ) (hm : m < 512) :
    m = 0 ↔ ∀ idx : Fin 9, m.testBit idx.1 = false :=
  ⟨fun h idx => by rw [h]; simp, fun h => nat_eq_of_lt_512_testBit_eq hm (by decide)
    fun idx => (h idx).trans (Nat.zero_testBit idx.1).symm⟩

private lemma mem_loopComp_zero (p q : MerminVertexParam) :
    (0 : PauliIdx) ∈ zeroOrNonLocalFinset \ symmDiff p.Ω q.Ω := by
  have hp_nl := (isNonLocalCncSet_iff p.Ω).mp (isNonLocalCncSet_of_mem_maxNonLocalCncFinset p.hΩ)
  have hq_nl := (isNonLocalCncSet_iff q.Ω).mp (isNonLocalCncSet_of_mem_maxNonLocalCncFinset q.hΩ)
  rw [Finset.mem_sdiff, mem_zeroOrNonLocalFinset_iff, Finset.mem_symmDiff]
  exact ⟨Or.inl rfl, fun h => h.elim (fun h1 => h1.2 ((isCncSet_iff q.Ω).mp hq_nl.1).1)
    (fun h2 => h2.2 ((isCncSet_iff p.Ω).mp hp_nl.1).1)⟩

private lemma mem_loopComp_nl {p q : MerminVertexParam} {a : PauliIdx}
    (ha : a ∈ zeroOrNonLocalFinset \ symmDiff p.Ω q.Ω) (ha0 : a ≠ 0) : IsNonLocalPauli a :=
  ((mem_zeroOrNonLocalFinset_iff a).mp (Finset.mem_sdiff.mp ha).1).resolve_left ha0

private lemma loopCompFast_testBit (p q : MerminVertexParam) (idx : Fin 9) :
    (loopCompFast (vertexCode p).1 (vertexCode q).1).testBit idx.1 =
      decide ((nlAt idx).1 ∈ zeroOrNonLocalFinset \ symmDiff p.Ω q.Ω) := by
  have h511 : (511 : ℕ).testBit idx.1 = true := by fin_cases idx <;> decide
  have hmem : (nlAt idx).1 ∈ zeroOrNonLocalFinset :=
    (mem_zeroOrNonLocalFinset_iff _).mpr (Or.inr (nlAt idx).2)
  rw [loopCompFast, Nat.testBit_xor, Nat.testBit_xor, h511,
    fastSuppMask_testBit p idx, fastSuppMask_testBit q idx]
  simp only [Finset.mem_sdiff, Finset.mem_symmDiff, hmem, true_and]
  by_cases hp : (nlAt idx).1 ∈ p.Ω <;> by_cases hq : (nlAt idx).1 ∈ q.Ω <;> simp [hp, hq]

private lemma loopComp_card_eq (p q : MerminVertexParam) :
    (zeroOrNonLocalFinset \ symmDiff p.Ω q.Ω).card =
      1 + popcount9 (loopCompFast (vertexCode p).1 (vertexCode q).1) :=
  card_eq_one_add_popcount9 (mem_loopComp_zero p q) (fun _ ha h0 => mem_loopComp_nl ha h0)
    (loopCompFast_testBit p q)

private lemma ΩOfShape_mem_max (t : Fin 15) : ΩOfShape t ∈ maxNonLocalCncFinset := by
  dsimp only [ΩOfShape]
  rcases paramOfShape t with k | ⟨i, j⟩
  · exact (mem_maxNonLocalCncFinset_iff _).mpr
      (Or.inl ((mem_t1BarCncFinset_iff _).mp ((mem_t1BarCncFinset_iff_exists _).mpr ⟨k, rfl⟩)))
  · exact (mem_maxNonLocalCncFinset_iff _).mpr
      (Or.inr ((mem_t2BarCncFinset_iff _).mp ((mem_t2BarCncFinset_iff_exists _).mpr ⟨i, j, rfl⟩)))

private lemma fastIsMaxCnc_loopComp_iff (p q : MerminVertexParam) :
    fastIsMaxCnc (loopCompFast (vertexCode p).1 (vertexCode q).1) = true ↔
      IsMaxNonLocalCncSet (zeroOrNonLocalFinset \ symmDiff p.Ω q.Ω) := by
  rw [isMaxNonLocalCncSet_iff_mem]
  have hm_lt : loopCompFast (vertexCode p).1 (vertexCode q).1 < 512 :=
    (by decide : ∀ s1 s2 : Fin 15, loopCompFast s1 s2 < 512) _ _
  have hm_iff : ∀ t : Fin 15,
      loopCompFast (vertexCode p).1 (vertexCode q).1 = fastSuppMask t ↔
        zeroOrNonLocalFinset \ symmDiff p.Ω q.Ω = ΩOfShape t := by
    intro t
    have ht_nl := (isNonLocalCncSet_iff (ΩOfShape t)).mp
      (isNonLocalCncSet_of_mem_maxNonLocalCncFinset (ΩOfShape_mem_max t))
    have ht0 : (0 : PauliIdx) ∈ ΩOfShape t := ((isCncSet_iff (ΩOfShape t)).mp ht_nl.1).1
    have ht_bit :
        ∀ idx : Fin 9, (fastSuppMask t).testBit idx.1 = decide ((nlAt idx).1 ∈ ΩOfShape t) := by
      let qt : MerminVertexParam := merminVertexParamEquiv.symm (paramOfShape t, (0, 0, 0))
      have hqt_Ω : qt.Ω = ΩOfShape t := by
        rw [← ΩOfShape_vertexCode qt, vertexCode_symm, shapeOfParam_paramOfShape]
      have hqt_s : (vertexCode qt).1 = t := by rw [vertexCode_symm, shapeOfParam_paramOfShape]
      intro idx
      conv_lhs => rw [← hqt_s]
      rw [fastSuppMask_testBit qt idx, hqt_Ω]
    constructor
    · intro heq; ext a
      by_cases ha0 : a = 0
      · subst ha0; simp [mem_loopComp_zero p q, ht0]
      · by_cases hanl : IsNonLocalPauli a
        · obtain ⟨idx, hidx⟩ := nlAt_surjective ⟨a, hanl⟩
          have hval : (nlAt idx).1 = a := congrArg Subtype.val hidx
          rw [← hval]
          have hbit := congrArg (fun n => Nat.testBit n idx.1) heq
          rwa [loopCompFast_testBit p q idx, ht_bit idx, decide_eq_decide] at hbit
        · exact iff_of_false (fun ha => hanl (mem_loopComp_nl ha ha0))
            (fun ha => hanl (ht_nl.2 a ha ha0))
    · intro heq
      refine nat_eq_of_lt_512_testBit_eq hm_lt (fastSuppMask_lt t) fun idx => ?_
      rw [loopCompFast_testBit p q idx, ht_bit idx, heq]
  rw [fastIsMaxCnc_iff_exists]
  constructor
  · rintro ⟨t, ht⟩; rw [(hm_iff t).mp ht]; exact ΩOfShape_mem_max t
  · intro hmem
    rcases (mem_maxNonLocalCncFinset_iff _).mp hmem with h1 | h2
    · obtain ⟨k, hk⟩ := (mem_t1BarCncFinset_iff_exists _).mp ((mem_t1BarCncFinset_iff _).mpr h1)
      refine ⟨shapeOfParam (Sum.inl k), (hm_iff _).mpr ?_⟩
      dsimp only [ΩOfShape]; rw [paramOfShape_shapeOfParam]; exact hk.symm
    · obtain ⟨i, j, hij⟩ := (mem_t2BarCncFinset_iff_exists _).mp ((mem_t2BarCncFinset_iff _).mpr h2)
      refine ⟨shapeOfParam (Sum.inr (i, j)), (hm_iff _).mpr ?_⟩
      dsimp only [ΩOfShape]; rw [paramOfShape_shapeOfParam]; exact hij.symm

private lemma mask_agree_iff {p q : MerminVertexParam} {S : Finset PauliIdx} {M : ℕ}
    (hSsub : S ⊆ p.Ω) (hS_nl : ∀ a ∈ S, a ≠ 0 → IsNonLocalPauli a)
    (hM : ∀ idx : Fin 9, M.testBit idx.1 = decide ((nlAt idx).1 ∈ S)) :
    (((M &&& fastSuppMask (vertexCode q).1) &&&
      (fastNegMask (vertexCode p).1 (vertexCode p).2 ^^^
        fastNegMask (vertexCode q).1 (vertexCode q).2)) == 0) = true ↔
      ∀ a ∈ S ∩ q.Ω, p.γ a = q.γ a := by
  have hp_nl := (isNonLocalCncSet_iff p.Ω).mp (isNonLocalCncSet_of_mem_maxNonLocalCncFinset p.hΩ)
  have hq_nl := (isNonLocalCncSet_iff q.Ω).mp (isNonLocalCncSet_of_mem_maxNonLocalCncFinset q.hΩ)
  set m := (M &&& fastSuppMask (vertexCode q).1) &&&
    (fastNegMask (vertexCode p).1 (vertexCode p).2 ^^^
      fastNegMask (vertexCode q).1 (vertexCode q).2)
  have hm_lt : m < 512 := lt_of_le_of_lt Nat.and_le_left
    (lt_of_le_of_lt Nat.and_le_right (fastSuppMask_lt (vertexCode q).1))
  have hbit : ∀ idx : Fin 9,
      m.testBit idx.1 = false ↔
        ((nlAt idx).1 ∈ S ∩ q.Ω → p.γ (nlAt idx).1 = q.γ (nlAt idx).1) := by
    intro idx
    rw [Nat.testBit_and, Nat.testBit_and, Nat.testBit_xor, hM idx, fastSuppMask_testBit q idx,
      fastNegMask_testBit p idx, fastNegMask_testBit q idx, Finset.mem_inter]
    by_cases haS : (nlAt idx).1 ∈ S
    · have hap := hSsub haS
      by_cases hq : (nlAt idx).1 ∈ q.Ω <;>
        rcases zmod2_cases (p.γ (nlAt idx).1) with gp | gp <;>
        rcases zmod2_cases (q.γ (nlAt idx).1) with gq | gq <;> simp [haS, hap, hq, gp, gq]
    · simp [haS]
  rw [beq_iff_eq, mask_lt_512_eq_zero_iff m hm_lt]
  refine ⟨fun h a ha => ?_, fun h idx => (hbit idx).mpr fun ha => h (nlAt idx).1 ha⟩
  by_cases ha0 : a = 0
  · subst ha0
    rw [p.hγ.map_zero ((isCncSet_iff p.Ω).mp hp_nl.1).1,
      q.hγ.map_zero ((isCncSet_iff q.Ω).mp hq_nl.1).1]
  · obtain ⟨idx, hidx⟩ := nlAt_surjective ⟨a, hS_nl a (Finset.mem_inter.mp ha).1 ha0⟩
    have hval : (nlAt idx).1 = a := congrArg Subtype.val hidx
    rw [← hval] at ha ⊢
    exact (hbit idx).mp (h idx) ha

private lemma fastAgreeInter_iff (p q : MerminVertexParam) :
    fastAgreeInter (vertexCode p).1 (vertexCode p).2 (vertexCode q).1 (vertexCode q).2 = true ↔
      ∀ a ∈ p.Ω ∩ q.Ω, p.γ a = q.γ a :=
  mask_agree_iff Finset.Subset.rfl
    ((isNonLocalCncSet_iff p.Ω).mp (isNonLocalCncSet_of_mem_maxNonLocalCncFinset p.hΩ)).2
    (fastSuppMask_testBit p)

/-- Sharp loop-complement characterization of neighbors in $\mathrm{MP}$: two Mermin vertices
`merminVertex p` and `merminVertex q` are neighbors iff the loop complement
`Ω = zeroOrNonLocalFinset \ symmDiff p.Ω q.Ω` is a maximal non-local cnc set, `p.γ` and `q.γ`
agree on `p.Ω ∩ q.Ω`, and `16 ≤ p.Ω.card + q.Ω.card + Ω.card`. -/
theorem isPolytopeNeighbor_merminHalfspaces_iff (p q : MerminVertexParam) :
    IsPolytopeNeighbor merminHalfspaces (merminVertex p) (merminVertex q) ↔
      let Ω := zeroOrNonLocalFinset \ symmDiff p.Ω q.Ω
      IsMaxNonLocalCncSet Ω ∧ (∀ a ∈ p.Ω ∩ q.Ω, p.γ a = q.γ a) ∧
        16 ≤ p.Ω.card + q.Ω.card + Ω.card := by
  have hp_nl := (isNonLocalCncSet_iff p.Ω).mp (isNonLocalCncSet_of_mem_maxNonLocalCncFinset p.hΩ)
  have hq_nl := (isNonLocalCncSet_iff q.Ω).mp (isNonLocalCncSet_of_mem_maxNonLocalCncFinset q.hΩ)
  have hp_card : p.Ω.card = 1 + popcount9 (fastSuppMask (vertexCode p).1) :=
    card_eq_one_add_popcount9 ((isCncSet_iff p.Ω).mp hp_nl.1).1 hp_nl.2 (fastSuppMask_testBit p)
  have hq_card : q.Ω.card = 1 + popcount9 (fastSuppMask (vertexCode q).1) :=
    card_eq_one_add_popcount9 ((isCncSet_iff q.Ω).mp hq_nl.1).1 hq_nl.2 (fastSuppMask_testBit q)
  have hvalid := fastNeighborCondValid_all (vertexCode p).1
  simp only [fastNeighborCondValid, List.all_eq_true, beq_iff_eq, List.mem_finRange] at hvalid
  have hcond := hvalid (vertexCode p).2 trivial (vertexCode q).1 trivial (vertexCode q).2 trivial
  rw [isPolytopeNeighbor_merminHalfspaces_iff_combRank, combRank_eq_combRankFast]
  have heq :
      (combRankFast (vertexCode p).1 (vertexCode p).2 (vertexCode q).1 (vertexCode q).2 = 8) ↔
      fastNeighborCond (vertexCode p).1 (vertexCode p).2
        (vertexCode q).1 (vertexCode q).2 = true := by rw [← hcond]; simp
  rw [heq]
  simp only [fastNeighborCond, Bool.and_eq_true, decide_eq_true_eq, and_assoc]
  rw [fastIsMaxCnc_loopComp_iff p q, fastAgreeInter_iff p q,
    hp_card, hq_card, loopComp_card_eq p q]

/-- A maximal non-local cnc triple satisfies `16 ≤ Ω₁.card + Ω₂.card + Ω₃.card` iff at least two
of the three sets are of type $\bar T_2$. -/
lemma card_add_card_add_card_ge_sixteen_iff_two_t2Bar {Ω₁ Ω₂ Ω₃ : Finset PauliIdx}
    (h1 : Ω₁ ∈ maxNonLocalCncFinset) (h2 : Ω₂ ∈ maxNonLocalCncFinset)
    (h3 : Ω₃ ∈ maxNonLocalCncFinset) :
    16 ≤ Ω₁.card + Ω₂.card + Ω₃.card ↔
      (Ω₁ ∈ t2BarCncFinset ∧ Ω₂ ∈ t2BarCncFinset) ∨
      (Ω₁ ∈ t2BarCncFinset ∧ Ω₃ ∈ t2BarCncFinset) ∨
      (Ω₂ ∈ t2BarCncFinset ∧ Ω₃ ∈ t2BarCncFinset) := by
  have hsplit : ∀ Ω ∈ maxNonLocalCncFinset,
      (Ω ∈ t2BarCncFinset ∧ Ω.card = 6) ∨ (Ω ∉ t2BarCncFinset ∧ Ω.card = 4) := fun Ω hΩ => by
    rcases (mem_maxNonLocalCncFinset_iff Ω).mp hΩ with ht1 | ht2
    · have hm1 := (mem_t1BarCncFinset_iff Ω).mpr ht1
      exact Or.inr ⟨Finset.disjoint_left.mp disjoint_t1BarCncFinset_t2BarCncFinset hm1,
        card_eq_four_of_mem_t1BarCncFinset hm1⟩
    · have hm2 := (mem_t2BarCncFinset_iff Ω).mpr ht2
      exact Or.inl ⟨hm2, card_eq_six_of_mem_t2BarCncFinset hm2⟩
  rcases hsplit Ω₁ h1 with ⟨ha1, hc1⟩ | ⟨ha1, hc1⟩ <;>
    rcases hsplit Ω₂ h2 with ⟨ha2, hc2⟩ | ⟨ha2, hc2⟩ <;>
    rcases hsplit Ω₃ h3 with ⟨ha3, hc3⟩ | ⟨ha3, hc3⟩ <;>
    simp [ha1, ha2, ha3, hc1, hc2, hc3]

/-- Neighboring Mermin vertices agree on the intersection of their supports. -/
theorem eq_gamma_of_isPolytopeNeighbor_merminHalfspaces {p q : MerminVertexParam}
    (h : IsPolytopeNeighbor merminHalfspaces (merminVertex p) (merminVertex q)) :
    ∀ a ∈ p.Ω ∩ q.Ω, p.γ a = q.γ a :=
  ((isPolytopeNeighbor_merminHalfspaces_iff p q).mp h).2.1

/-- Explicit sharp witness data for two neighboring Mermin vertices: the loop complement
`Ω = zeroOrNonLocalFinset \ symmDiff p.Ω q.Ω` and flip assignment `φ` satisfy both structural
clauses (`Ω^c = symmDiff p.Ω q.Ω` and `φ(a) = p.γ(a) + 1` on `p.Ω ∩ Ω^c`) and the rank-$8$
bound `16 ≤ p.Ω.card + q.Ω.card + Ω.card`. -/
theorem merminVertex_neighbor_coord_diff {p q : MerminVertexParam}
    (h : IsPolytopeNeighbor merminHalfspaces (merminVertex p) (merminVertex q)) :
    let Ω := zeroOrNonLocalFinset \ symmDiff p.Ω q.Ω
    let φ : PauliIdx → ZMod 2 := fun a => if a ∈ p.Ω then p.γ a + 1 else q.γ a
    IsMaxNonLocalCncSet Ω ∧ 16 ≤ p.Ω.card + q.Ω.card + Ω.card ∧
      (∀ a : NonLocalPauli,
        merminVertex q a =
          if a.1 ∈ Ω then merminVertex p a else merminVertex p a + (-1 : ℝ) ^ (φ a.1).val) ∧
      (zeroOrNonLocalFinset \ Ω = symmDiff p.Ω q.Ω) ∧
      (∀ a ∈ p.Ω ∩ (zeroOrNonLocalFinset \ Ω), φ a = p.γ a + 1) := by
  have hp_nl := (isNonLocalCncSet_iff p.Ω).mp (isNonLocalCncSet_of_mem_maxNonLocalCncFinset p.hΩ)
  have hq_nl := (isNonLocalCncSet_iff q.Ω).mp (isNonLocalCncSet_of_mem_maxNonLocalCncFinset q.hΩ)
  obtain ⟨hmax, hagree, hcard⟩ := (isPolytopeNeighbor_merminHalfspaces_iff p q).mp h
  refine ⟨hmax, hcard, fun a => ?_, ?_, fun a ha => by simp [(Finset.mem_inter.mp ha).1]⟩
  · have hanl : a.1 ∈ zeroOrNonLocalFinset := (mem_zeroOrNonLocalFinset_iff a.1).mpr (Or.inr a.2)
    by_cases haΩ : a.1 ∈ zeroOrNonLocalFinset \ symmDiff p.Ω q.Ω
    · simp only [haΩ, ↓reduceIte, merminVertex_apply]
      rw [Finset.mem_sdiff, Finset.mem_symmDiff] at haΩ
      by_cases hp : a.1 ∈ p.Ω
      · have hq : a.1 ∈ q.Ω := by_contra fun hnot => haΩ.2 (Or.inl ⟨hp, hnot⟩)
        simp only [hq, hp, ↓reduceIte, hagree a.1 (Finset.mem_inter.mpr ⟨hp, hq⟩)]
      · have hq : a.1 ∉ q.Ω := fun hm => haΩ.2 (Or.inr ⟨hm, hp⟩)
        simp only [hq, hp, ↓reduceIte]
    · simp only [haΩ, ↓reduceIte, merminVertex_apply]
      have hsym : a.1 ∈ symmDiff p.Ω q.Ω :=
        by_contra fun hnot => haΩ (Finset.mem_sdiff.mpr ⟨hanl, hnot⟩)
      rcases Finset.mem_symmDiff.mp hsym with ⟨hp, hq⟩ | ⟨hq, hp⟩
      · simp only [hp, hq, ↓reduceIte, neg_one_pow_real_zmod2_add]
        rcases zmod2_cases (p.γ a.1) with g | g <;> rw [g] <;> norm_num
      · simp only [hp, hq, ↓reduceIte, zero_add]
  · ext a; simp only [Finset.mem_sdiff, not_and, not_not, Finset.mem_symmDiff]
    refine ⟨fun ⟨haz, hi⟩ => by_contra fun hn => hn (hi haz), fun hs => ⟨?_, fun _ => hs⟩⟩
    rcases hs with ⟨hp, _⟩ | ⟨hq, _⟩
    · exact (mem_zeroOrNonLocalFinset_iff a).mpr
        (if ha0 : a = 0 then Or.inl ha0 else Or.inr (hp_nl.2 a hp ha0))
    · exact (mem_zeroOrNonLocalFinset_iff a).mpr
        (if ha0 : a = 0 then Or.inl ha0 else Or.inr (hq_nl.2 a hq ha0))

/-- Sharp $\pm 1$ coordinate-difference characterization of adjacency in $\mathrm{MP}$. -/
theorem isPolytopeNeighbor_merminHalfspaces_iff_coordDiff (p q : MerminVertexParam) :
    IsPolytopeNeighbor merminHalfspaces (merminVertex p) (merminVertex q) ↔
      ∃ (Ω : Finset PauliIdx) (φ : PauliIdx → ZMod 2),
        IsMaxNonLocalCncSet Ω ∧ 16 ≤ p.Ω.card + q.Ω.card + Ω.card ∧
        ∀ a : NonLocalPauli,
          merminVertex q a =
            if a.1 ∈ Ω then merminVertex p a
            else merminVertex p a + (-1 : ℝ) ^ (φ a.1).val := by
  constructor
  · intro h; obtain ⟨hmax, hcard, hcoord, _⟩ := merminVertex_neighbor_coord_diff h
    dsimp only at hmax hcard hcoord
    refine ⟨zeroOrNonLocalFinset \ symmDiff p.Ω q.Ω,
      fun a => if a ∈ p.Ω then p.γ a + 1 else q.γ a, hmax, hcard, hcoord⟩
  · rintro ⟨Ω, φ, hmax, hcard, hcoord⟩
    have hp_nl := (isNonLocalCncSet_iff p.Ω).mp (isNonLocalCncSet_of_mem_maxNonLocalCncFinset p.hΩ)
    have hq_nl := (isNonLocalCncSet_iff q.Ω).mp (isNonLocalCncSet_of_mem_maxNonLocalCncFinset q.hΩ)
    have hΩ_nl := (isNonLocalCncSet_iff Ω).mp
      (isNonLocalCncSet_of_mem_maxNonLocalCncFinset ((isMaxNonLocalCncSet_iff_mem Ω).mp hmax))
    have hΩ_eq : Ω = zeroOrNonLocalFinset \ symmDiff p.Ω q.Ω := by
      ext a
      by_cases ha0 : a = 0
      · subst ha0; exact iff_of_true ((isCncSet_iff Ω).mp hΩ_nl.1).1 (mem_loopComp_zero p q)
      · by_cases hanl : IsNonLocalPauli a
        · have hev := hcoord ⟨a, hanl⟩
          simp only [merminVertex_apply] at hev
          have haz : a ∈ zeroOrNonLocalFinset := (mem_zeroOrNonLocalFinset_iff a).mpr (Or.inr hanl)
          rw [Finset.mem_sdiff, Finset.mem_symmDiff]
          by_cases haΩ : a ∈ Ω <;> by_cases hp : a ∈ p.Ω <;> by_cases hq : a ∈ q.Ω <;>
            simp only [haΩ, hp, hq, haz, ↓reduceIte, false_or, not_true_eq_false,
              not_false_eq_true, and_true, and_false, or_false, iff_true, iff_false, zero_add]
              at hev ⊢
          · rcases zmod2_cases (p.γ a) with g | g <;> simp [g] at hev
          · rcases zmod2_cases (q.γ a) with g | g <;> simp [g] at hev
          · rcases zmod2_cases (p.γ a) with gp | gp <;>
              rcases zmod2_cases (q.γ a) with gq | gq <;>
              rcases zmod2_cases (φ a) with gf | gf <;> simp [gp, gq, gf] at hev <;>
              norm_num at hev
          · rcases zmod2_cases (φ a) with gf | gf <;> simp [gf] at hev
        · exact iff_of_false (fun ha => hanl (hΩ_nl.2 a ha ha0)) fun ha =>
            hanl (((mem_zeroOrNonLocalFinset_iff a).mp (Finset.mem_sdiff.mp ha).1).resolve_left ha0)
    rw [isPolytopeNeighbor_merminHalfspaces_iff]
    refine ⟨hΩ_eq ▸ hmax, fun a ha => ?_, hΩ_eq ▸ hcard⟩
    by_cases ha0 : a = 0
    · subst ha0
      rw [p.hγ.map_zero ((isCncSet_iff p.Ω).mp hp_nl.1).1,
        q.hγ.map_zero ((isCncSet_iff q.Ω).mp hq_nl.1).1]
    · obtain ⟨hp, hq⟩ := Finset.mem_inter.mp ha
      have hanl : IsNonLocalPauli a := hp_nl.2 a hp ha0
      have haΩ : a ∈ Ω := hΩ_eq ▸ Finset.mem_sdiff.mpr ⟨(mem_zeroOrNonLocalFinset_iff a).mpr
        (Or.inr hanl), fun h => by simp [Finset.mem_symmDiff, hp, hq] at h⟩
      have hev := hcoord ⟨a, hanl⟩
      simp only [haΩ, ↓reduceIte, merminVertex_apply, hp, hq] at hev
      exact ((neg_one_pow_real_eq_iff _ _).mp hev).symm

/-- Exact boundary characterization of neighbors of a $\bar T_2$ vertex: `merminVertex q` is a
neighbor of `merminVertex p` (`p.Ω ∈ t2BarCncFinset`) iff `|(cncBoundary p.Ω) ∩ q.Ω| = 2` and
`p.γ` and `q.γ` coincide on `cncBoundary p.Ω ∩ q.Ω`. -/
theorem isPolytopeNeighbor_merminHalfspaces_iff_cncBoundary_of_t2Bar {p q : MerminVertexParam}
    (hp : p.Ω ∈ t2BarCncFinset) :
    IsPolytopeNeighbor merminHalfspaces (merminVertex p) (merminVertex q) ↔
      (cncBoundary p.Ω ∩ q.Ω).card = 2 ∧ ∀ a ∈ cncBoundary p.Ω ∩ q.Ω, p.γ a = q.γ a := by
  have hp6 : 6 ≤ (vertexCode p).1.1 := by
    rw [← ΩOfShape_mem_t2Bar_iff, ΩOfShape_vertexCode]; exact hp
  let q1 : Fin 9 := ⟨(vertexCode p).1.1 - 6, by omega⟩
  have hs1 : (vertexCode p).1 = ⟨6 + q1.1, by omega⟩ := Fin.ext (by dsimp only [q1]; omega)
  have hvalid := fastT2BndCondValid_all q1
  simp only [fastT2BndCondValid, List.all_eq_true, beq_iff_eq, List.mem_finRange] at hvalid
  have hcond := hvalid (vertexCode p).2 trivial (vertexCode q).1 trivial (vertexCode q).2 trivial
  rw [← hs1] at hcond
  have hp_nl := (isNonLocalCncSet_iff p.Ω).mp (isNonLocalCncSet_of_mem_maxNonLocalCncFinset p.hΩ)
  have hbnd_nl : ∀ a ∈ cncBoundary p.Ω, IsNonLocalPauli a := fun a ha =>
    let hap := (mem_cncBoundary_iff p.Ω a).mp ha; hp_nl.2 a hap.1 hap.2.1
  have hΩp_eq : p.Ω = t2BarCncOf ⟨q1.1 / 3, by omega⟩ ⟨q1.1 % 3, by omega⟩ := by
    rw [← ΩOfShape_vertexCode p, hs1]; simp [ΩOfShape, paramOfShape, q1]
  have hcard_bnd : (cncBoundary p.Ω ∩ q.Ω).card =
      popcount9 (fastT2BndMask q1 &&& fastSuppMask (vertexCode q).1) := by
    have heq : cncBoundary p.Ω ∩ q.Ω =
        (Finset.univ.filter (fun a : NonLocalPauli =>
          a.1 ∈ cncBoundary p.Ω ∧ a.1 ∈ q.Ω)).image Subtype.val := by
      ext a
      simp only [Finset.mem_inter, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun ⟨h1, h2⟩ => ⟨⟨a, hbnd_nl a h1⟩, ⟨h1, h2⟩, rfl⟩,
        fun ⟨_, ⟨h1, h2⟩, hb⟩ => hb ▸ ⟨h1, h2⟩⟩
    rw [heq, Finset.card_image_of_injective _ Subtype.val_injective]
    refine card_filter_nlAt (fastT2BndMask q1 &&& fastSuppMask (vertexCode q).1) fun idx => ?_
    rw [Nat.testBit_and, fastT2BndMask_spec q1 idx, fastSuppMask_testBit q idx, ← hΩp_eq,
      ← Bool.decide_and]
  have hagree_bnd :
      (((fastT2BndMask q1 &&& fastSuppMask (vertexCode q).1) &&&
        (fastNegMask (vertexCode p).1 (vertexCode p).2 ^^^
          fastNegMask (vertexCode q).1 (vertexCode q).2)) == 0) = true ↔
        ∀ a ∈ cncBoundary p.Ω ∩ q.Ω, p.γ a = q.γ a :=
    mask_agree_iff (fun _ ha => ((mem_cncBoundary_iff p.Ω _).mp ha).1)
      (fun a ha _ => hbnd_nl a ha) fun idx => by rw [fastT2BndMask_spec q1 idx, hΩp_eq]
  rw [isPolytopeNeighbor_merminHalfspaces_iff_combRank, combRank_eq_combRankFast]
  have heq :
      (combRankFast (vertexCode p).1 (vertexCode p).2 (vertexCode q).1 (vertexCode q).2 = 8) ↔
      fastT2BndCond q1 (vertexCode p).2 (vertexCode q).1 (vertexCode q).2 = true := by
    rw [← hcond]; simp
  rw [heq]
  simp only [fastT2BndCond, Bool.and_eq_true, decide_eq_true_eq, ← hs1]
  rw [← hcard_bnd, hagree_bnd]

/-- For a $\bar T_2$ vertex `merminVertex p` and any neighbor `merminVertex q`, the boundary
intersection `cncBoundary p.Ω ∩ q.Ω` has cardinality $2$ and `p.γ, q.γ` coincide on it. -/
theorem card_cncBoundary_inter_and_eq_gamma_of_neighbor {p q : MerminVertexParam}
    (hp : p.Ω ∈ t2BarCncFinset)
    (hnbr : IsPolytopeNeighbor merminHalfspaces (merminVertex p) (merminVertex q)) :
    (cncBoundary p.Ω ∩ q.Ω).card = 2 ∧ ∀ a ∈ cncBoundary p.Ω ∩ q.Ω, p.γ a = q.γ a :=
  (isPolytopeNeighbor_merminHalfspaces_iff_cncBoundary_of_t2Bar hp).mp hnbr

/-! ### 3. Errata #4a and #4b: Disproofs and Sharp Repairs -/

private lemma nlAt_eq_jointNonLocal (idx : Fin 9) :
    nlAt idx = jointNonLocal ⟨idx.1 / 3, by omega⟩ ⟨idx.1 % 3, by omega⟩ := by
  fin_cases idx <;> decide

private lemma merminVertex_symm_eq_mkNonLocalVec
    (r : Fin 6 ⊕ (Fin 3 × Fin 3)) (c : ZMod 2 × ZMod 2 × ZMod 2)
    (mz : Fin 3 → Fin 3 → ℤ) {mr : Fin 3 → Fin 3 → ℝ}
    (hmz : ∀ idx : Fin 9,
      rawMerminVecInt (r, c) idx = mz ⟨idx.1 / 3, by omega⟩ ⟨idx.1 % 3, by omega⟩)
    (hmr : ∀ i j : Fin 3, (mz i j : ℝ) = mr i j) :
    merminVertex (merminVertexParamEquiv.symm (r, c)) = mkNonLocalVec mr := by
  rw [merminVertex_eq_vecOfIntRow]
  ext a
  obtain ⟨idx, rfl⟩ := nlAt_surjective a
  rw [vecOfIntRow_nlAt, nlAt_eq_jointNonLocal, mkNonLocalVec_jointNonLocal, hmz idx, hmr]

private lemma canonVParam_eq :
    canonVParam = merminVertexParamEquiv.symm (Sum.inr (2, 2), (0, 0, 0)) := by
  refine (merminVertex_injective ?_).symm
  rw [merminVertex_canonVParam, canonV_def]
  exact merminVertex_symm_eq_mkNonLocalVec _ _ ![![1, 1, 0], ![1, -1, 0], ![0, 0, 1]]
    (by decide) (fun i j => by fin_cases i <;> fin_cases j <;> norm_num)

private lemma canonVPrimeParam_eq :
    canonVPrimeParam = merminVertexParamEquiv.symm (Sum.inr (0, 0), (0, 1, 1)) := by
  refine (merminVertex_injective ?_).symm
  rw [merminVertex_canonVPrimeParam, canonVPrime_def]
  exact merminVertex_symm_eq_mkNonLocalVec _ _ ![![1, 0, 0], ![0, -1, -1], ![0, -1, 1]]
    (by decide) (fun i j => by fin_cases i <;> fin_cases j <;> norm_num)

private lemma repT1BarParam_eq :
    repT1BarParam = merminVertexParamEquiv.symm (Sum.inl 0, (0, 0, 0)) := by
  refine (merminVertex_injective ?_).symm
  rw [merminVertex_repT1BarParam, repT1BarVertex_def]
  exact merminVertex_symm_eq_mkNonLocalVec _ _ ![![1, 1, 1], ![0, 0, 0], ![0, 0, 0]]
    (by decide) (fun i j => by fin_cases i <;> fin_cases j <;> norm_num)

/-- `canonV` and `canonVPrime` are adjacent vertices in the Mermin polytope. -/
theorem isPolytopeNeighbor_canonV_canonVPrime :
    IsPolytopeNeighbor merminHalfspaces canonV canonVPrime := by
  rw [← merminVertex_canonVParam, ← merminVertex_canonVPrimeParam,
    isPolytopeNeighbor_merminHalfspaces_iff_combRank, combRank_eq_combRankFast]
  have h1 : vertexCode canonVParam = (14, 0) := by rw [canonVParam_eq, vertexCode_symm]; decide
  have h2 : vertexCode canonVPrimeParam = (6, 3) := by
    rw [canonVPrimeParam_eq, vertexCode_symm]; decide
  rw [h1, h2]; decide

/-- Coordinate difference `canonVPrime pXY - canonV pXY` equals `-1` (not `±1/2`). -/
lemma canonVPrime_pXY_sub_canonV_pXY : canonVPrime pXY - canonV pXY = -1 := by
  have hpXY : pXY = jointNonLocal 0 1 := rfl
  rw [canonVPrime_def, canonV_def, hpXY, mkNonLocalVec_jointNonLocal, mkNonLocalVec_jointNonLocal]
  norm_num

/-- Disproof of the literal `±1/2` coordinate-difference formula for the neighboring pair
`(canonV, canonVPrime)`: no cnc set `Ω` and `φ : PauliIdx → ZMod 2` can realize
`canonVPrime a = canonV a + (-1)^(φ a) / 2` off `Ω`. -/
theorem not_exists_cncSet_half_diff_canonV_canonVPrime :
    ¬ ∃ (Ω : Finset PauliIdx) (φ : PauliIdx → ZMod 2), IsNonLocalCncSet Ω ∧
      ∀ a : NonLocalPauli,
        canonVPrime a =
          if a.1 ∈ Ω then canonV a else canonV a + (-1 : ℝ) ^ (φ a.1).val / 2 := by
  rintro ⟨Ω, φ, _, hcoord⟩
  have hev := hcoord pXY
  have hpXY : pXY = jointNonLocal 0 1 := rfl
  rw [canonVPrime_def, canonV_def, hpXY, mkNonLocalVec_jointNonLocal,
    mkNonLocalVec_jointNonLocal] at hev
  norm_num at hev
  split_ifs at hev with hp
  · norm_num at hev
  · rcases zmod2_cases (φ (jointNonLocal 0 1).1) with h0 | h0 <;> rw [h0] at hev <;> norm_num at hev

/-- Sharp `±1` coordinate-difference realization for `(canonV, canonVPrime)` via the maximal
non-local cnc set `t2BarCncOf 1 1`. -/
theorem canonV_canonVPrime_coordDiff :
    let Ω := t2BarCncOf 1 1
    let φ : PauliIdx → ZMod 2 := fun a =>
      if a ∈ canonVParam.Ω then canonVParam.γ a + 1 else canonVPrimeParam.γ a
    IsMaxNonLocalCncSet Ω ∧
      ∀ a : NonLocalPauli,
        canonVPrime a =
          if a.1 ∈ Ω then canonV a else canonV a + (-1 : ℝ) ^ (φ a.1).val := by
  have hlc :
      zeroOrNonLocalFinset \ symmDiff canonVParam.Ω canonVPrimeParam.Ω = t2BarCncOf 1 1 := by
    rw [canonVParam_eq, canonVPrimeParam_eq,
      merminVertexParamEquiv_symm_inr_Ω, merminVertexParamEquiv_symm_inr_Ω]
    decide
  have hcoord := merminVertex_neighbor_coord_diff
    (merminVertex_canonVParam ▸ merminVertex_canonVPrimeParam ▸
      isPolytopeNeighbor_canonV_canonVPrime)
  dsimp only at hcoord
  rw [hlc, merminVertex_canonVParam, merminVertex_canonVPrimeParam] at hcoord
  exact ⟨hcoord.1, hcoord.2.2.1⟩

/-- Left witness parameter for the loop-complement non-neighbor counterexample: the $\bar T_1$
vertex `repT1BarParam` on row `0`. -/
noncomputable def erratum4bLeftParam : MerminVertexParam :=
  repT1BarParam

/-- Right witness parameter for the loop-complement non-neighbor counterexample: the $\bar T_1$
vertex on column `0` with all-`0` generators. -/
noncomputable def erratum4bRightParam : MerminVertexParam :=
  merminVertexParamEquiv.symm (Sum.inl 3, (0, 0, 0))

/-- Explicit refutation of the loop-complement sufficiency statement: `erratum4bLeftParam` and
`erratum4bRightParam` satisfy the maximal loop-complement cnc, outcome-agreement, extension, and
$\pm 1$ coordinate-difference conditions, yet their joint rank is $7 \ne 8$, so they are not
neighbors in $\mathrm{MP}$. -/
theorem erratum4b_loopComplement_nonNeighbor :
    let p := erratum4bLeftParam
    let q := erratum4bRightParam
    let Ω := zeroOrNonLocalFinset \ symmDiff p.Ω q.Ω
    let φ : PauliIdx → ZMod 2 := fun a => if a ∈ p.Ω then p.γ a + 1 else q.γ a
    p.Ω ∈ t1BarCncFinset ∧ q.Ω ∈ t1BarCncFinset ∧
      Ω = t2BarCncOf 0 0 ∧ IsMaxNonLocalCncSet Ω ∧
      (∀ a ∈ p.Ω ∩ q.Ω, p.γ a = q.γ a) ∧
      (∃ γΩ : PauliIdx → ZMod 2, IsOutcomeAssignment (Ω : Set PauliIdx) γΩ ∧
        (∀ a ∈ p.Ω ∩ Ω, γΩ a = p.γ a) ∧ (∀ a ∈ q.Ω ∩ Ω, γΩ a = q.γ a)) ∧
      (∀ a : NonLocalPauli,
        merminVertex q a =
          if a.1 ∈ Ω then merminVertex p a else merminVertex p a + (-1 : ℝ) ^ (φ a.1).val) ∧
      (zeroOrNonLocalFinset \ Ω = symmDiff p.Ω q.Ω) ∧
      (∀ a ∈ p.Ω ∩ (zeroOrNonLocalFinset \ Ω), φ a = p.γ a + 1) ∧
      jointRank merminHalfspaces (merminVertex p) (merminVertex q) = 7 ∧
      ¬ IsPolytopeNeighbor merminHalfspaces (merminVertex p) (merminVertex q) := by
  have hpΩ : erratum4bLeftParam.Ω = t1BarCncOf 0 := by
    rw [erratum4bLeftParam, repT1BarParam_eq, merminVertexParamEquiv_symm_inl_Ω]
  have hpγ : erratum4bLeftParam.γ = mkT1BarGamma 0 (0, 0, 0) := by
    rw [erratum4bLeftParam, repT1BarParam_eq, merminVertexParamEquiv_symm_inl_γ]
  have hqΩ : erratum4bRightParam.Ω = t1BarCncOf 3 := merminVertexParamEquiv_symm_inl_Ω 3 (0, 0, 0)
  have hqγ : erratum4bRightParam.γ = mkT1BarGamma 3 (0, 0, 0) :=
    merminVertexParamEquiv_symm_inl_γ 3 (0, 0, 0)
  have hlc : zeroOrNonLocalFinset \ symmDiff erratum4bLeftParam.Ω erratum4bRightParam.Ω =
      t2BarCncOf 0 0 := by rw [hpΩ, hqΩ]; decide
  have hmax : IsMaxNonLocalCncSet (t2BarCncOf 0 0) :=
    (isMaxNonLocalCncSet_iff_mem _).mpr ((mem_maxNonLocalCncFinset_iff _).mpr
      (Or.inr ((mem_t2BarCncFinset_iff _).mp ((mem_t2BarCncFinset_iff_exists _).mpr ⟨0, 0, rfl⟩))))
  let qΩ : MerminVertexParam := merminVertexParamEquiv.symm (Sum.inr (0, 0), (0, 0, 0))
  have hext : ∃ γΩ : PauliIdx → ZMod 2, IsOutcomeAssignment (t2BarCncOf 0 0 : Set PauliIdx) γΩ ∧
      (∀ a ∈ erratum4bLeftParam.Ω ∩ t2BarCncOf 0 0, γΩ a = erratum4bLeftParam.γ a) ∧
      (∀ a ∈ erratum4bRightParam.Ω ∩ t2BarCncOf 0 0, γΩ a = erratum4bRightParam.γ a) :=
    ⟨qΩ.γ, (merminVertexParamEquiv_symm_inr_Ω (0, 0) (0, 0, 0)) ▸ qΩ.hγ,
      by rw [hpΩ, hpγ, merminVertexParamEquiv_symm_inr_γ]; decide,
      by rw [hqΩ, hqγ, merminVertexParamEquiv_symm_inr_γ]; decide⟩
  have hZ : ∀ idx : Fin 9,
      (if (nlAt idx).1 ∈ t1BarCncOf 3 then
        (-1 : ℤ) ^ (mkT1BarGamma 3 (0, 0, 0) (nlAt idx).1).val else 0) =
      if (nlAt idx).1 ∈ t2BarCncOf 0 0 then
        (if (nlAt idx).1 ∈ t1BarCncOf 0 then
          (-1 : ℤ) ^ (mkT1BarGamma 0 (0, 0, 0) (nlAt idx).1).val else 0)
      else (if (nlAt idx).1 ∈ t1BarCncOf 0 then
          (-1 : ℤ) ^ (mkT1BarGamma 0 (0, 0, 0) (nlAt idx).1).val else 0) +
        (-1 : ℤ) ^ (if (nlAt idx).1 ∈ t1BarCncOf 0 then
          mkT1BarGamma 0 (0, 0, 0) (nlAt idx).1 + 1 else
          mkT1BarGamma 3 (0, 0, 0) (nlAt idx).1).val := by decide
  have hdiff : ∀ a : NonLocalPauli, merminVertex erratum4bRightParam a =
      if a.1 ∈ zeroOrNonLocalFinset \ symmDiff erratum4bLeftParam.Ω erratum4bRightParam.Ω
      then merminVertex erratum4bLeftParam a
      else merminVertex erratum4bLeftParam a + (-1 : ℝ) ^ ((if a.1 ∈ erratum4bLeftParam.Ω
        then erratum4bLeftParam.γ a.1 + 1 else erratum4bRightParam.γ a.1)).val := fun a => by
    obtain ⟨idx, rfl⟩ := nlAt_surjective a
    rw [hlc, merminVertex_apply, merminVertex_apply, hpΩ, hpγ, hqΩ, hqγ]
    exact_mod_cast hZ idx
  have hrank : jointRank merminHalfspaces (merminVertex erratum4bLeftParam)
      (merminVertex erratum4bRightParam) = 7 := by
    rw [jointRank_merminHalfspaces_eq_combRank, combRank_eq_combRankFast,
      show vertexCode erratum4bLeftParam = (0, 0) by
        rw [erratum4bLeftParam, repT1BarParam_eq, vertexCode_symm]; decide,
      show vertexCode erratum4bRightParam = (3, 0) by
        rw [erratum4bRightParam, vertexCode_symm]; decide]
    decide
  refine ⟨(mem_t1BarCncFinset_iff_exists _).mpr ⟨0, hpΩ.symm⟩,
    (mem_t1BarCncFinset_iff_exists _).mpr ⟨3, hqΩ.symm⟩, hlc, hlc ▸ hmax,
    by rw [hpΩ, hpγ, hqΩ, hqγ]; decide, hlc ▸ hext, hdiff,
    by rw [hlc, hpΩ, hqΩ]; decide, fun a ha => by simp [(Finset.mem_inter.mp ha).1], hrank,
    fun hn => by
      have heq := (isPolytopeNeighbor_iff _ _ _).mp hn; rw [finrank_nonLocalVec, hrank] at heq
      omega⟩

/-! ### 4. CHSH Tightness Duality and Exact Neighbor Counts for $\bar T_2$ Vertices -/

/-- Exact CHSH tightness duality for every $\bar T_2$ vertex `merminVertex (chshDualEquiv h).1`:
a Mermin vertex `w ∈ merminVertexFinset` satisfies `halfspaceSlack (chshHalfspace h) w = 0` iff
`w` is a neighbor of `merminVertex (chshDualEquiv h).1` in `merminHalfspaces`. -/
theorem halfspaceSlack_chshHalfspace_eq_zero_iff_isPolytopeNeighbor (h : ChshParam)
    {w : NonLocalVec} (hw : w ∈ merminVertexFinset) :
    halfspaceSlack (chshHalfspace h) w = 0 ↔
      IsPolytopeNeighbor merminHalfspaces (merminVertex (chshDualEquiv h).1) w := by
  obtain ⟨q, rfl⟩ := (mem_merminVertexFinset_iff w).mp hw
  rw [isPolytopeNeighbor_merminHalfspaces_iff_cncBoundary_of_t2Bar (chshDualEquiv h).2,
    chshDualEquiv_Ω h]
  have hgamma_iff :
      (∀ a ∈ cncBoundary h.Ω ∩ q.Ω, (chshDualEquiv h).1.γ a = q.γ a) ↔
        ∀ a ∈ q.Ω ∩ cncBoundary h.Ω, q.γ a = h.γ a + 1 := by
    simp only [Finset.mem_inter]
    exact ⟨fun hg a ⟨haq, hab⟩ => (hg a ⟨hab, haq⟩).symm.trans
        (chshDualEquiv_γ_of_mem_cncBoundary h hab),
      fun hg a ⟨hab, haq⟩ => (chshDualEquiv_γ_of_mem_cncBoundary h hab).trans
        (hg a ⟨haq, hab⟩).symm⟩
  rw [hgamma_iff, Finset.inter_comm (cncBoundary h.Ω) q.Ω]
  rcases (mem_maxNonLocalCncFinset_iff q.Ω).mp q.hΩ with h1 | h2
  · exact (halfspaceSlack_chshHalfspace_mem_of_t1Bar ((mem_t1BarCncFinset_iff q.Ω).mpr h1) h).2
  · exact halfspaceSlack_chshHalfspace_eq_zero_iff_of_t2Bar
      ((mem_t2BarCncFinset_iff q.Ω).mpr h2) h

private lemma ncard_sep_eq_card (S : Finset NonLocalVec) (P : NonLocalVec → Prop)
    [DecidablePred P] : {w ∈ (S : Set NonLocalVec) | P w}.ncard = (S.filter P).card := by
  rw [show {w ∈ (S : Set NonLocalVec) | P w} = ((S.filter P) : Set NonLocalVec) by ext w; simp,
    Set.ncard_coe_finset]

private lemma chsh_tight_ncard_eq {p : MerminVertexParam} (hp : p.Ω ∈ t2BarCncFinset)
    (S : Finset NonLocalVec) (hS : S ⊆ merminVertexFinset) :
    let h : ChshParam := chshDualEquiv.symm ⟨p, hp⟩
    {w ∈ (S : Set NonLocalVec) | IsPolytopeNeighbor merminHalfspaces (merminVertex p) w}.ncard =
      (S.filter (fun w => halfspaceSlack (chshHalfspace h) w = 0)).card := by
  classical
  intro h
  have hv_eq : merminVertex (chshDualEquiv h).1 = merminVertex p :=
    congrArg (fun x => merminVertex x.1) (chshDualEquiv.apply_symm_apply ⟨p, hp⟩)
  rw [ncard_sep_eq_card]
  refine congrArg Finset.card (Finset.ext fun w => ?_)
  simp only [Finset.mem_filter, and_congr_right_iff]
  intro hw; rw [← hv_eq]
  exact (halfspaceSlack_chshHalfspace_eq_zero_iff_isPolytopeNeighbor h (hS hw)).symm

/-- Every $\bar T_2$ vertex of $\mathrm{MP}$ has exactly $8$ $\bar T_1$ neighbors. -/
theorem card_merminT1VertexFinset_neighbors_of_t2Bar {v : NonLocalVec}
    (hv : v ∈ merminT2VertexFinset) :
    {w ∈ (merminT1VertexFinset : Set NonLocalVec) |
      IsPolytopeNeighbor merminHalfspaces v w}.ncard = 8 := by
  obtain ⟨p, hp, rfl⟩ := (mem_merminT2VertexFinset_iff v).mp hv
  rw [chsh_tight_ncard_eq hp _
    (fun _ hw => merminVertexFinset_eq_union ▸ Finset.mem_union_left _ hw)]
  exact card_merminT1VertexFinset_tight_chsh _

/-- Every $\bar T_2$ vertex of $\mathrm{MP}$ has exactly $16$ $\bar T_2$ neighbors. -/
theorem card_merminT2VertexFinset_neighbors_of_t2Bar {v : NonLocalVec}
    (hv : v ∈ merminT2VertexFinset) :
    {w ∈ (merminT2VertexFinset : Set NonLocalVec) |
      IsPolytopeNeighbor merminHalfspaces v w}.ncard = 16 := by
  obtain ⟨p, hp, rfl⟩ := (mem_merminT2VertexFinset_iff v).mp hv
  rw [chsh_tight_ncard_eq hp _
    (fun _ hw => merminVertexFinset_eq_union ▸ Finset.mem_union_right _ hw)]
  exact card_merminT2VertexFinset_tight_chsh _

/-- Every $\bar T_2$ vertex of $\mathrm{MP}$ has exactly $24$ neighbors in total ($8 + 16$). -/
theorem card_merminVertexFinset_neighbors_of_t2Bar {v : NonLocalVec}
    (hv : v ∈ merminT2VertexFinset) :
    {w ∈ (merminVertexFinset : Set NonLocalVec) |
      IsPolytopeNeighbor merminHalfspaces v w}.ncard = 24 := by
  classical
  have h1 := card_merminT1VertexFinset_neighbors_of_t2Bar hv
  have h2 := card_merminT2VertexFinset_neighbors_of_t2Bar hv
  rw [ncard_sep_eq_card] at h1 h2 ⊢
  rw [merminVertexFinset_eq_union, Finset.filter_union, Finset.card_union_of_disjoint
    (disjoint_merminT1VertexFinset_merminT2VertexFinset.mono (Finset.filter_subset _ _)
      (Finset.filter_subset _ _)), h1, h2]

/-! ### 5. Representative Non-Neighbors $w_0, w_1, w_2, w_3$ and Common Neighbor $v'$ -/

/-- Canonical `MerminVertexParam` realizing `wVec i` (`i : Fin 4`):
`wVec 0, wVec 1, wVec 3` have type $\bar T_2$ and `wVec 2` has type $\bar T_1$. -/
noncomputable def wVecParam : Fin 4 → MerminVertexParam
  | 0 => merminVertexParamEquiv.symm (Sum.inr (1, 2), (1, 0, 1))
  | 1 => merminVertexParamEquiv.symm (Sum.inr (2, 2), (0, 0, 1))
  | 2 => merminVertexParamEquiv.symm (Sum.inl 4, (1, 1, 1))
  | 3 => merminVertexParamEquiv.symm (Sum.inr (0, 1), (1, 1, 1))

/-- `merminVertex (wVecParam i)` equals `wVec i` for all `i : Fin 4`. -/
@[simp] lemma merminVertex_wVecParam (i : Fin 4) : merminVertex (wVecParam i) = wVec i := by
  fin_cases i <;> dsimp only [wVecParam]
  · change merminVertex _ = wVec 0; rw [wVec_zero]
    exact merminVertex_symm_eq_mkNonLocalVec _ _ ![![1, -1, 0], ![0, 0, -1], ![-1, -1, 0]]
      (by decide) (fun r c => by fin_cases r <;> fin_cases c <;> norm_num)
  · change merminVertex _ = wVec 1; rw [wVec_one]
    exact merminVertex_symm_eq_mkNonLocalVec _ _ ![![1, -1, 0], ![-1, -1, 0], ![0, 0, 1]]
      (by decide) (fun r c => by fin_cases r <;> fin_cases c <;> norm_num)
  · change merminVertex _ = wVec 2; rw [wVec_two]
    exact merminVertex_symm_eq_mkNonLocalVec _ _ ![![0, -1, 0], ![0, -1, 0], ![0, -1, 0]]
      (by decide) (fun r c => by fin_cases r <;> fin_cases c <;> norm_num)
  · change merminVertex _ = wVec 3; rw [wVec_three]
    exact merminVertex_symm_eq_mkNonLocalVec _ _ ![![0, -1, 0], ![-1, 0, -1], ![-1, 0, 1]]
      (by decide) (fun r c => by fin_cases r <;> fin_cases c <;> norm_num)

private lemma vertexCode_wVecParam (i : Fin 4) :
    vertexCode (wVecParam i) = match i with
      | 0 => (11, 5) | 1 => (14, 1) | 2 => (4, 7) | 3 => (7, 7) := by
  fin_cases i <;> dsimp only [wVecParam] <;> rw [vertexCode_symm] <;> decide

/-- Each `wVec i` (`i : Fin 4`) belongs to `merminVertexFinset`. -/
lemma wVec_mem_merminVertexFinset (i : Fin 4) : wVec i ∈ merminVertexFinset :=
  (mem_merminVertexFinset_iff _).mpr ⟨wVecParam i, merminVertex_wVecParam i⟩

/-- `wVec 0` belongs to `merminT2VertexFinset`. -/
lemma wVec_zero_mem_merminT2VertexFinset : wVec 0 ∈ merminT2VertexFinset :=
  (mem_merminT2VertexFinset_iff _).mpr ⟨wVecParam 0, (mem_t2BarCncFinset_iff_exists _).mpr
    ⟨1, 2, (merminVertexParamEquiv_symm_inr_Ω (1, 2) (1, 0, 1)).symm⟩, merminVertex_wVecParam 0⟩

/-- `wVec 1` belongs to `merminT2VertexFinset`. -/
lemma wVec_one_mem_merminT2VertexFinset : wVec 1 ∈ merminT2VertexFinset :=
  (mem_merminT2VertexFinset_iff _).mpr ⟨wVecParam 1, (mem_t2BarCncFinset_iff_exists _).mpr
    ⟨2, 2, (merminVertexParamEquiv_symm_inr_Ω (2, 2) (0, 0, 1)).symm⟩, merminVertex_wVecParam 1⟩

/-- `wVec 2` belongs to `merminT1VertexFinset`. -/
lemma wVec_two_mem_merminT1VertexFinset : wVec 2 ∈ merminT1VertexFinset :=
  (mem_merminT1VertexFinset_iff _).mpr ⟨wVecParam 2, (mem_t1BarCncFinset_iff_exists _).mpr
    ⟨4, (merminVertexParamEquiv_symm_inl_Ω 4 (1, 1, 1)).symm⟩, merminVertex_wVecParam 2⟩

/-- `wVec 3` belongs to `merminT2VertexFinset`. -/
lemma wVec_three_mem_merminT2VertexFinset : wVec 3 ∈ merminT2VertexFinset :=
  (mem_merminT2VertexFinset_iff _).mpr ⟨wVecParam 3, (mem_t2BarCncFinset_iff_exists _).mpr
    ⟨0, 1, (merminVertexParamEquiv_symm_inr_Ω (0, 1) (1, 1, 1)).symm⟩, merminVertex_wVecParam 3⟩

/-- Exact joint rank of `canonV` with `wVec i`: `7` for `i = 0` and `6` for `i = 1, 2, 3`. -/
theorem jointRank_canonV_wVec (i : Fin 4) :
    jointRank merminHalfspaces canonV (wVec i) = if i = 0 then 7 else 6 := by
  rw [← merminVertex_canonVParam, ← merminVertex_wVecParam i,
    jointRank_merminHalfspaces_eq_combRank, combRank_eq_combRankFast]
  have hv : vertexCode canonVParam = (14, 0) := by rw [canonVParam_eq, vertexCode_symm]; decide
  rw [hv, vertexCode_wVecParam i]; fin_cases i <;> decide

/-- Exact joint rank of `canonVPrime` with each `wVec i` equals `8`. -/
theorem jointRank_canonVPrime_wVec (i : Fin 4) :
    jointRank merminHalfspaces canonVPrime (wVec i) = 8 := by
  rw [← merminVertex_canonVPrimeParam, ← merminVertex_wVecParam i,
    jointRank_merminHalfspaces_eq_combRank, combRank_eq_combRankFast]
  have hv : vertexCode canonVPrimeParam = (6, 3) := by
    rw [canonVPrimeParam_eq, vertexCode_symm]; decide
  rw [hv, vertexCode_wVecParam i]; fin_cases i <;> decide

/-- None of the four vertices `wVec i` (`i : Fin 4`) is a neighbor of `canonV` in
`merminHalfspaces`. -/
theorem not_isPolytopeNeighbor_canonV_wVec (i : Fin 4) :
    ¬ IsPolytopeNeighbor merminHalfspaces canonV (wVec i) := by
  intro hnbr
  have hrk := (isPolytopeNeighbor_iff _ _ _).mp hnbr
  rw [finrank_nonLocalVec, jointRank_canonV_wVec i] at hrk
  fin_cases i <;> simp at hrk

/-- Each of the four vertices `wVec i` (`i : Fin 4`) is a neighbor of `canonVPrime` in
`merminHalfspaces`. -/
theorem isPolytopeNeighbor_canonVPrime_wVec (i : Fin 4) :
    IsPolytopeNeighbor merminHalfspaces canonVPrime (wVec i) := by
  rw [isPolytopeNeighbor_iff, ← merminPolytopeSet_def, finrank_nonLocalVec,
    jointRank_canonVPrime_wVec i]
  refine ⟨merminVertex_canonVPrimeParam ▸ merminVertex_mem_extremePoints_merminPolytopeSet _,
    merminVertex_wVecParam i ▸ merminVertex_mem_extremePoints_merminPolytopeSet _, rfl⟩

/-- Common-neighbor property of `canonVPrime`: for each `i : Fin 4`, `canonV` and `wVec i` are
non-neighbors in `merminHalfspaces`, while both are neighbors of `canonVPrime`. -/
theorem corollary_common_neighbors_canonVPrime (i : Fin 4) :
    ¬ IsPolytopeNeighbor merminHalfspaces canonV (wVec i) ∧
      IsPolytopeNeighbor merminHalfspaces canonVPrime canonV ∧
      IsPolytopeNeighbor merminHalfspaces canonVPrime (wVec i) :=
  ⟨not_isPolytopeNeighbor_canonV_wVec i, isPolytopeNeighbor_canonV_canonVPrime.symm,
    isPolytopeNeighbor_canonVPrime_wVec i⟩

end Papers.arxiv_2312_10734
