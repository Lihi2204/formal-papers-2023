module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hong-fu Chou, "Early-Stopped Technique for
   BCH Decoding Algorithm Under Tolerant Fault Probability", arXiv:2306.08533 (v1),
   https://arxiv.org/abs/2306.08533. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2306_08533/README.md.
-/

public import PaperLib.InformationTheory.Coding.BinaryBCH
public import Papers.arxiv_2306_08533.EarlyStopAlgorithm
public import Papers.arxiv_2306_08533.Table2MalfunctionTrace

import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Concrete $\mathrm{GF}(2^5)$ Length-$31$ BCH Benchmark and Malfunction Witnesses

This module instantiates the early-stopped Berlekamp--Massey decoding algorithms, nested
narrow-sense BCH supercode hierarchy, consecutive-zero discrepancy malfunction traces, and
channel-shell probability partitions on the primitive binary BCH code of block length
$n = 31 = 2^5 - 1$ and error-correction capability $t = 3$ over $\mathrm{GF}(2^5)$
(`GaloisField 2 5`, the $[31, 16, 7]_2$ binary BCH code) from Hong-fu Chou, *Early-Stopped
Technique for BCH Decoding Algorithm Under Tolerant Fault Probability* (`arXiv:2306.08533v1`),
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2306_08533.bch31GenPoly1`, `Papers.arxiv_2306_08533.bch31GenPoly2`,
  `Papers.arxiv_2306_08533.bch31GenPoly3`, `Papers.arxiv_2306_08533.gf32PrimRoot`,
  `Papers.arxiv_2306_08533.gf32PrimUnit`, `Papers.arxiv_2306_08533.orderOf_gf32PrimUnit`,
  `Papers.arxiv_2306_08533.minpoly_gf32PrimRoot_odd_powers`: nested generator polynomials
  $g_1, g_2, g_3 \mid X^{31} - 1$, primitive $31$-st root $\alpha \in \mathrm{GF}(2^5)$
  ($1 + \alpha^2 + \alpha^5 = 0$), and odd-power minimal polynomials over `ZMod 2`.
* `Papers.arxiv_2306_08533.bch31Code1`, `Papers.arxiv_2306_08533.bch31Code2`,
  `Papers.arxiv_2306_08533.bch31Code3`,
  `Papers.arxiv_2306_08533.binaryBCHCode_gf32_three_eq`,
  `Papers.arxiv_2306_08533.bch31_nested_tower_params`,
  `Papers.arxiv_2306_08533.card_bch31Codes_and_ambient`: `TauCeti.binaryBCHCode` bridge,
  strict chain $C_3 < C_2 < C_1$, exact $\mathbb{F}_2$-dimensions $16, 21, 26$, codeword
  cardinalities $2^{16}, 2^{21}, 2^{26}$ in $(\mathbb{Z}/2\mathbb{Z})^{31}$, and exact minimum
  Hamming distances $7, 5, 3$.
* `Papers.arxiv_2306_08533.bch31_single_error_exact_recovery`,
  `Papers.arxiv_2306_08533.bch31_nonpremature_exact_recovery`,
  `Papers.arxiv_2306_08533.bch31_table2_malfunction_witness`,
  `Papers.arxiv_2306_08533.bch31_supercode_c2_malfunction_witness`,
  `Papers.arxiv_2306_08533.bch31_weight2_malfunction_and_recovery_witness`,
  `Papers.arxiv_2306_08533.bch31_codeDiffShellProb_pos`: early-stopped exact recovery,
  Table II trace ($\ne 0, 0, 0, \ne 0$), `ES3` supercode malfunction witnesses on
  $[31, 16, 7]_2$, and `0 < codeDiffShellProb bch31Code3 bch31Code2 1 (1 / 100)`.

## Source correspondence

Formalizes Section 4 (lines 188--206, Table II, Fig. 2) and concrete $[31, 16, 7]_2$
instantiations of Sections 2.1--2.2 (`Heuristic 1`, `Heuristic 2`, Equations (1)--(2)) of
`esbm010821.tex` (`arXiv:2306.08533v1`).
-/

public section

namespace Papers.arxiv_2306_08533

open scoped BigOperators
open Finset InformationTheory Polynomial TauCeti

/-! ### 1. Generator Polynomials and Primitive $31$-st Root in $\mathrm{GF}(2^5)$ -/

/-- Primitive degree-$5$ polynomial $g_1(X) = 1 + X^2 + X^5$ over `ZMod 2`. -/
noncomputable def bch31GenPoly1 : (ZMod 2)[X] := 1 + X ^ 2 + X ^ 5

/-- Definitional expansion of `bch31GenPoly1`. -/
theorem bch31GenPoly1_def : bch31GenPoly1 = (1 + X ^ 2 + X ^ 5 : (ZMod 2)[X]) := by rfl

private noncomputable abbrev gf32MinPoly3 : (ZMod 2)[X] := 1 + X ^ 2 + X ^ 3 + X ^ 4 + X ^ 5
private noncomputable abbrev gf32MinPoly5 : (ZMod 2)[X] := 1 + X + X ^ 2 + X ^ 4 + X ^ 5
private noncomputable abbrev gf32MinPoly7 : (ZMod 2)[X] := 1 + X + X ^ 2 + X ^ 3 + X ^ 5

/-- Generator polynomial $g_2 = g_1 m_3$ of the $[31, 21, 5]_2$ BCH supercode ($t = 2$). -/
noncomputable def bch31GenPoly2 : (ZMod 2)[X] :=
  bch31GenPoly1 * (1 + X ^ 2 + X ^ 3 + X ^ 4 + X ^ 5)

/-- Definitional expansion of `bch31GenPoly2`. -/
theorem bch31GenPoly2_def :
    bch31GenPoly2 = bch31GenPoly1 * (1 + X ^ 2 + X ^ 3 + X ^ 4 + X ^ 5) := by rfl

/-- Generator polynomial $g_3 = g_2 m_5$ of the $[31, 16, 7]_2$ BCH code ($t = 3$). -/
noncomputable def bch31GenPoly3 : (ZMod 2)[X] :=
  bch31GenPoly2 * (1 + X + X ^ 2 + X ^ 4 + X ^ 5)

/-- Definitional expansion of `bch31GenPoly3`. -/
theorem bch31GenPoly3_def :
    bch31GenPoly3 = bch31GenPoly2 * (1 + X + X ^ 2 + X ^ 4 + X ^ 5) := by rfl

private lemma zmod2_poly_eq {p q : (ZMod 2)[X]} (r : (ZMod 2)[X])
    (h : p = q + 2 * r) : p = q := by
  have h2 : (2 : (ZMod 2)[X]) = 0 := CharP.cast_eq_zero (ZMod 2)[X] 2
  rw [h, h2, zero_mul, add_zero]

private lemma two_gf32 : (2 : GaloisField 2 5) = 0 := CharP.cast_eq_zero (GaloisField 2 5) 2

/-- Expanded form of `bch31GenPoly2` in `(ZMod 2)[X]`. -/
theorem bch31GenPoly2_eq_expanded :
    bch31GenPoly2 = 1 + X ^ 3 + X ^ 5 + X ^ 6 + X ^ 8 + X ^ 9 + X ^ 10 := by
  rw [bch31GenPoly2_def, bch31GenPoly1_def]
  exact zmod2_poly_eq (X ^ 7 + X ^ 5 + X ^ 4 + X ^ 2) (by ring)

/-- Expanded form of `bch31GenPoly3` in `(ZMod 2)[X]`. -/
theorem bch31GenPoly3_eq_expanded :
    bch31GenPoly3 =
      1 + X + X ^ 2 + X ^ 3 + X ^ 5 + X ^ 7 + X ^ 8 + X ^ 9 + X ^ 10 + X ^ 11 + X ^ 15 := by
  rw [bch31GenPoly3_def, bch31GenPoly2_eq_expanded]
  exact zmod2_poly_eq (X ^ 14 + X ^ 13 + X ^ 12 + X ^ 11 + 2 * X ^ 10 + X ^ 9 + X ^ 8 + X ^ 7 +
    X ^ 6 + X ^ 5 + X ^ 4) (by ring)

private lemma monic_and_natDegree_add_X_pow {q : (ZMod 2)[X]} {d : ℕ} (hq : q.natDegree < d) :
    (q + X ^ d).Monic ∧ (q + X ^ d).natDegree = d := by
  have hd : (X ^ d : (ZMod 2)[X]).natDegree = d := natDegree_X_pow d
  have hdeg : (q + X ^ d).natDegree = d := by
    rw [add_comm, natDegree_add_eq_left_of_natDegree_lt (by omega), hd]
  exact ⟨by rw [Monic, leadingCoeff, hdeg, coeff_add, coeff_eq_zero_of_natDegree_lt hq,
    zero_add, coeff_X_pow_self], hdeg⟩

private lemma monic_and_natDegree_minPolys :
    (bch31GenPoly1.Monic ∧ bch31GenPoly1.natDegree = 5) ∧
      (gf32MinPoly3.Monic ∧ gf32MinPoly3.natDegree = 5) ∧
      (gf32MinPoly5.Monic ∧ gf32MinPoly5.natDegree = 5) ∧
      (gf32MinPoly7.Monic ∧ gf32MinPoly7.natDegree = 5) :=
  ⟨by rw [bch31GenPoly1_def]; exact monic_and_natDegree_add_X_pow (by compute_degree!),
   monic_and_natDegree_add_X_pow (by compute_degree!),
   monic_and_natDegree_add_X_pow (by compute_degree!),
   monic_and_natDegree_add_X_pow (by compute_degree!)⟩

/-- Degrees $5, 10, 15$ of `bch31GenPoly1`, `bch31GenPoly2`, and `bch31GenPoly3`. -/
theorem natDegree_bch31GenPolys :
    bch31GenPoly1.natDegree = 5 ∧ bch31GenPoly2.natDegree = 10 ∧
      bch31GenPoly3.natDegree = 15 := by
  obtain ⟨⟨hm1, hd1⟩, ⟨hm3, hd3⟩, ⟨hm5, hd5⟩, -⟩ := monic_and_natDegree_minPolys
  have hg2_mon : bch31GenPoly2.Monic := by rw [bch31GenPoly2_def]; exact hm1.mul hm3
  have hg2_deg : bch31GenPoly2.natDegree = 10 := by
    rw [bch31GenPoly2_def, hm1.natDegree_mul hm3, hd1, hd3]
  exact ⟨hd1, hg2_deg, by rw [bch31GenPoly3_def, hg2_mon.natDegree_mul hm5, hg2_deg, hd5]⟩

/-- `bch31GenPoly3`, `bch31GenPoly2`, and `bch31GenPoly1` all divide $X^{31} - 1$. -/
theorem bch31GenPolys_dvd_X_pow_31_sub_one :
    bch31GenPoly3 ∣ (X ^ 31 - 1 : (ZMod 2)[X]) ∧
      bch31GenPoly2 ∣ (X ^ 31 - 1 : (ZMod 2)[X]) ∧
      bch31GenPoly1 ∣ (X ^ 31 - 1 : (ZMod 2)[X]) := by
  have hdvd3 : bch31GenPoly3 ∣ (X ^ 31 - 1 : (ZMod 2)[X]) :=
    ⟨1 + X + X ^ 4 + X ^ 9 + X ^ 10 + X ^ 11 + X ^ 12 + X ^ 16, by
      rw [bch31GenPoly3_eq_expanded]; symm
      exact zmod2_poly_eq (X ^ 27 + X ^ 26 + X ^ 25 + X ^ 24 + X ^ 23 + X ^ 22 + 2 * X ^ 21 +
        2 * X ^ 20 + 3 * X ^ 19 + 2 * X ^ 18 + 2 * X ^ 17 + 2 * X ^ 16 + 2 * X ^ 15 +
        2 * X ^ 14 + 2 * X ^ 13 + 3 * X ^ 12 + 3 * X ^ 11 + 2 * X ^ 10 + 2 * X ^ 9 + X ^ 8 +
        X ^ 7 + X ^ 6 + X ^ 5 + X ^ 4 + X ^ 3 + X ^ 2 + X + 1) (by ring)⟩
  have hdvd23 : bch31GenPoly2 ∣ bch31GenPoly3 := ⟨gf32MinPoly5, bch31GenPoly3_def⟩
  have hdvd12 : bch31GenPoly1 ∣ bch31GenPoly2 := ⟨gf32MinPoly3, bch31GenPoly2_def⟩
  exact ⟨hdvd3, dvd_trans hdvd23 hdvd3, dvd_trans hdvd12 (dvd_trans hdvd23 hdvd3)⟩

/-- `GaloisField 2 5` contains a root of `bch31GenPoly1 = 1 + X^2 + X^5`. -/
theorem exists_gf32_root_genPoly1 : ∃ α : GaloisField 2 5, aeval α bch31GenPoly1 = 0 := by
  let _ : Fintype (GaloisField 2 5) := Fintype.ofFinite (GaloisField 2 5)
  have hcard : Fintype.card (GaloisField 2 5) = 2 ^ 5 := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 2 5 (by decide)]
  obtain ⟨q, hq⟩ := bch31GenPolys_dvd_X_pow_31_sub_one.2.2
  have hdvd : bch31GenPoly1 ∣ (X ^ 2 ^ 5 - X : (ZMod 2)[X]) :=
    ⟨X * q, by calc (X ^ 2 ^ 5 - X : (ZMod 2)[X]) = X * (X ^ 31 - 1) := by ring
      _ = bch31GenPoly1 * (X * q) := by rw [hq]; ring⟩
  have hinj := (algebraMap (ZMod 2) (GaloisField 2 5)).injective
  have hsp : Splits (bch31GenPoly1.map (algebraMap (ZMod 2) (GaloisField 2 5))) :=
    (FiniteField.isSplittingField_of_card_eq 2 5 hcard).splits.of_dvd
      ((Polynomial.map_ne_zero_iff hinj).mpr (X_pow_sub_X_ne_zero (by decide)))
      (Polynomial.map_dvd _ hdvd)
  have hdeg : (bch31GenPoly1.map (algebraMap (ZMod 2) (GaloisField 2 5))).degree ≠ 0 := by
    rw [degree_map_eq_of_injective hinj,
      degree_eq_natDegree monic_and_natDegree_minPolys.1.1.ne_zero,
      monic_and_natDegree_minPolys.1.2]; decide
  obtain ⟨α, hα⟩ := hsp.exists_eval_eq_zero hdeg
  exact ⟨α, by rwa [aeval_def, ← eval_map]⟩

/-- Canonical primitive $31$-st root $\alpha \in \mathrm{GF}(2^5)$ satisfying
$1 + \alpha^2 + \alpha^5 = 0$. -/
noncomputable def gf32PrimRoot : GaloisField 2 5 := exists_gf32_root_genPoly1.choose

/-- `gf32PrimRoot` vanishes under `bch31GenPoly1`. -/
@[simp]
theorem aeval_gf32PrimRoot_genPoly1 : aeval gf32PrimRoot bch31GenPoly1 = 0 :=
  exists_gf32_root_genPoly1.choose_spec

/-- Defining relation $1 + \alpha^2 + \alpha^5 = 0$ in `GaloisField 2 5`. -/
theorem gf32PrimRoot_rel : 1 + gf32PrimRoot ^ 2 + gf32PrimRoot ^ 5 = 0 := by
  simpa [bch31GenPoly1_def] using aeval_gf32PrimRoot_genPoly1

/-- `gf32PrimRoot` is nonzero and distinct from $1$. -/
theorem gf32PrimRoot_ne_zero_and_ne_one : gf32PrimRoot ≠ 0 ∧ gf32PrimRoot ≠ 1 := by
  refine ⟨fun h0 ↦ ?_, fun h1 ↦ ?_⟩
  · have h := gf32PrimRoot_rel; rw [h0] at h; norm_num at h
  · have h := gf32PrimRoot_rel; rw [h1, one_pow, one_pow] at h
    rw [show (1 : GaloisField 2 5) + 1 + 1 = 1 + 2 * 1 by ring, two_gf32] at h
    norm_num at h

/-- Unit wrapper $\alpha^\times \in (\mathrm{GF}(2^5))^\times$ for `gf32PrimRoot`. -/
noncomputable def gf32PrimUnit : (GaloisField 2 5)ˣ :=
  Units.mk0 gf32PrimRoot gf32PrimRoot_ne_zero_and_ne_one.1

/-- Coercion of `gf32PrimUnit` to `GaloisField 2 5`. -/
@[simp, grind =]
theorem coe_gf32PrimUnit : (gf32PrimUnit : GaloisField 2 5) = gf32PrimRoot := by rfl

/-- Every $\beta \notin \{0, 1\}$ in `GaloisField 2 5` is a primitive $31$-st root of unity. -/
theorem isPrimitiveRoot_gf32_of_ne_zero_of_ne_one {β : GaloisField 2 5}
    (hβ0 : β ≠ 0) (hβ1 : β ≠ 1) : IsPrimitiveRoot β 31 := by
  let u : (GaloisField 2 5)ˣ := Units.mk0 β hβ0
  have hcard : Nat.card (GaloisField 2 5)ˣ = 31 := by
    rw [Nat.card_units, GaloisField.card 2 5 (by decide)]; rfl
  have hord : orderOf u = 31 := ((Nat.Prime.dvd_iff_eq (by decide : Nat.Prime 31)
    fun h ↦ hβ1 (congrArg Units.val (orderOf_eq_one_iff.mp h))).mp
      (hcard ▸ orderOf_dvd_natCard u)).symm
  rw [← orderOf_units, Units.val_mk0] at hord
  exact hord ▸ IsPrimitiveRoot.orderOf β

/-- `gf32PrimRoot` is a primitive $31$-st root of unity in `GaloisField 2 5`. -/
theorem isPrimitiveRoot_gf32PrimRoot : IsPrimitiveRoot gf32PrimRoot 31 :=
  isPrimitiveRoot_gf32_of_ne_zero_of_ne_one
    gf32PrimRoot_ne_zero_and_ne_one.1 gf32PrimRoot_ne_zero_and_ne_one.2

/-- Multiplicative order of `gf32PrimUnit` equals $31$. -/
theorem orderOf_gf32PrimUnit : orderOf gf32PrimUnit = 31 := by
  rw [← orderOf_units, coe_gf32PrimUnit]; exact isPrimitiveRoot_gf32PrimRoot.eq_orderOf.symm

/-- Since $[\mathrm{GF}(2^5) : \mathbb{F}_2] = 5$ is prime, any monic degree-$5$ polynomial in
`(ZMod 2)[X]` vanishing at $\beta \notin \{0, 1\}$ equals `minpoly (ZMod 2) β` and is
irreducible. -/
theorem minpoly_eq_of_aeval_eq_zero_gf32 {β : GaloisField 2 5} (hβ0 : β ≠ 0) (hβ1 : β ≠ 1)
    {p : (ZMod 2)[X]} (hmonic : p.Monic) (hdeg : p.natDegree = 5) (haeval : aeval β p = 0) :
    minpoly (ZMod 2) β = p ∧ Irreducible p := by
  have hint : IsIntegral (ZMod 2) β := Algebra.IsIntegral.isIntegral β
  have hmul := Module.finrank_mul_finrank (ZMod 2)
    (IntermediateField.adjoin (ZMod 2) ({β} : Set (GaloisField 2 5))) (GaloisField 2 5)
  rw [IntermediateField.adjoin.finrank hint, GaloisField.finrank 2 (by decide : 5 ≠ 0)] at hmul
  have hdeg_ne_one : (minpoly (ZMod 2) β).natDegree ≠ 1 := fun h1 ↦ by
    obtain ⟨c, hc0, b, hb⟩ := natDegree_eq_one.mp h1
    have hev := minpoly.aeval (ZMod 2) β
    rw [← hb, map_add, map_mul, aeval_C, aeval_X, aeval_C] at hev
    rcases ((by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) c) with rfl | rfl
    · exact hc0 rfl
    · rcases ((by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) b) with rfl | rfl
      · rw [map_one, one_mul, map_zero, add_zero] at hev; exact hβ0 hev
      · rw [map_one, one_mul] at hev
        exact hβ1 (by calc β = (β + 1) + 1 - 2 * 1 := by ring
          _ = 1 := by rw [hev, two_gf32]; ring)
  have hm_deg5 : (minpoly (ZMod 2) β).natDegree = 5 :=
    ((Nat.Prime.dvd_iff_eq (by decide : Nat.Prime 5) hdeg_ne_one).mp ⟨_, hmul.symm⟩).symm
  have heq : p = minpoly (ZMod 2) β := eq_of_monic_of_dvd_of_natDegree_le
    (minpoly.monic hint) hmonic (minpoly.dvd (ZMod 2) β haeval) (by omega)
  exact ⟨heq.symm, heq ▸ minpoly.irreducible hint⟩

private lemma gf32_rel_zero {x : GaloisField 2 5} (q r : GaloisField 2 5)
    (h : x = q * (1 + gf32PrimRoot ^ 2 + gf32PrimRoot ^ 5) + 2 * r) : x = 0 := by
  rw [h, gf32PrimRoot_rel, two_gf32, mul_zero, zero_mul, add_zero]

private lemma aeval_odd_powers_gf32 :
    aeval (gf32PrimRoot ^ 3) gf32MinPoly3 = 0 ∧
      aeval (gf32PrimRoot ^ 5) gf32MinPoly5 = 0 ∧
      aeval (gf32PrimRoot ^ 7) gf32MinPoly7 = 0 := by
  set α := gf32PrimRoot
  have hα5 : α ^ 5 = 1 + α ^ 2 := by
    calc α ^ 5 = (1 + α ^ 2 + α ^ 5) + (1 + α ^ 2) - 2 * (1 + α ^ 2) := by ring
      _ = 1 + α ^ 2 := by rw [gf32PrimRoot_rel, two_gf32]; ring
  have hα7 : α ^ 7 = α ^ 2 + α ^ 4 := by
    calc α ^ 7 = α ^ 2 * α ^ 5 := by ring
      _ = α ^ 2 + α ^ 4 := by rw [hα5]; ring
  refine ⟨?_, ?_, ?_⟩
  · simp only [gf32MinPoly3, map_add, map_one, map_pow, aeval_X]
    exact gf32_rel_zero (α ^ 10 - α ^ 5 + α ^ 4 + α ^ 2 + 1) (-α ^ 4 - α ^ 2) (by ring)
  · simp only [gf32MinPoly5, map_add, map_one, map_pow, aeval_X, hα5]
    exact gf32_rel_zero (α ^ 5 + 6 * α ^ 3 - α ^ 2 + 14 * α - 7)
      (9 * α ^ 4 - 10 * α ^ 3 + 10 * α ^ 2 - 7 * α + 6) (by ring)
  · simp only [gf32MinPoly7, map_add, map_one, map_pow, aeval_X, hα7]
    exact gf32_rel_zero (α ^ 15 + 5 * α ^ 13 - α ^ 12 + 10 * α ^ 11 - 6 * α ^ 10 + 11 * α ^ 9 -
      15 * α ^ 8 + 13 * α ^ 7 - 21 * α ^ 6 + 25 * α ^ 5 - 24 * α ^ 4 + 40 * α ^ 3 - 38 * α ^ 2 +
      48 * α - 65) (32 * α ^ 4 - 44 * α ^ 3 + 52 * α ^ 2 - 24 * α + 33) (by ring)

private lemma gf32PrimRoot_pow_ne {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k < 31) :
    gf32PrimRoot ^ k ≠ 0 ∧ gf32PrimRoot ^ k ≠ 1 :=
  ⟨pow_ne_zero k gf32PrimRoot_ne_zero_and_ne_one.1, fun hp ↦ by
    have := isPrimitiveRoot_gf32PrimRoot.dvd_of_pow_eq_one k hp; omega⟩

/-- Minimal polynomials over `ZMod 2` and irreducibility for $\alpha, \alpha^3, \alpha^5$, and
$\alpha^7$. -/
theorem minpoly_gf32PrimRoot_odd_powers :
    (minpoly (ZMod 2) gf32PrimRoot = bch31GenPoly1 ∧ Irreducible bch31GenPoly1) ∧
      (minpoly (ZMod 2) (gf32PrimRoot ^ 3) = 1 + X ^ 2 + X ^ 3 + X ^ 4 + X ^ 5 ∧
        Irreducible (1 + X ^ 2 + X ^ 3 + X ^ 4 + X ^ 5 : (ZMod 2)[X])) ∧
      (minpoly (ZMod 2) (gf32PrimRoot ^ 5) = 1 + X + X ^ 2 + X ^ 4 + X ^ 5 ∧
        Irreducible (1 + X + X ^ 2 + X ^ 4 + X ^ 5 : (ZMod 2)[X])) ∧
      (minpoly (ZMod 2) (gf32PrimRoot ^ 7) = 1 + X + X ^ 2 + X ^ 3 + X ^ 5 ∧
        Irreducible (1 + X + X ^ 2 + X ^ 3 + X ^ 5 : (ZMod 2)[X])) := by
  obtain ⟨⟨hm1, hd1⟩, ⟨hm3, hd3⟩, ⟨hm5, hd5⟩, ⟨hm7, hd7⟩⟩ := monic_and_natDegree_minPolys
  obtain ⟨hev3, hev5, hev7⟩ := aeval_odd_powers_gf32
  obtain ⟨h3_0, h3_1⟩ := gf32PrimRoot_pow_ne (by decide : 1 ≤ 3) (by decide : 3 < 31)
  obtain ⟨h5_0, h5_1⟩ := gf32PrimRoot_pow_ne (by decide : 1 ≤ 5) (by decide : 5 < 31)
  obtain ⟨h7_0, h7_1⟩ := gf32PrimRoot_pow_ne (by decide : 1 ≤ 7) (by decide : 7 < 31)
  exact ⟨minpoly_eq_of_aeval_eq_zero_gf32 gf32PrimRoot_ne_zero_and_ne_one.1
      gf32PrimRoot_ne_zero_and_ne_one.2 hm1 hd1 aeval_gf32PrimRoot_genPoly1,
    minpoly_eq_of_aeval_eq_zero_gf32 h3_0 h3_1 hm3 hd3 hev3,
    minpoly_eq_of_aeval_eq_zero_gf32 h5_0 h5_1 hm5 hd5 hev5,
    minpoly_eq_of_aeval_eq_zero_gf32 h7_0 h7_1 hm7 hd7 hev7⟩

/-! ### 2. Nested Length-$31$ BCH Supercode Tower, Dimensions, and Exact Minimum Distances -/

/-- Length-$31$ narrow-sense BCH supercode $C_1$ over $\mathrm{GF}(2^5)$ ($\delta = 3, t = 1$).
-/
noncomputable def bch31Code1 : LinearCode (ZMod 2) (Fin 31) :=
  narrowSenseBCHCode (ZMod 2) (GaloisField 2 5) 31 gf32PrimRoot 3

/-- Definitional expansion of `bch31Code1`. -/
theorem bch31Code1_def :
    bch31Code1 = narrowSenseBCHCode (ZMod 2) (GaloisField 2 5) 31 gf32PrimRoot 3 := by rfl

/-- Length-$31$ narrow-sense BCH supercode $C_2$ over $\mathrm{GF}(2^5)$ ($\delta = 5, t = 2$).
-/
noncomputable def bch31Code2 : LinearCode (ZMod 2) (Fin 31) :=
  narrowSenseBCHCode (ZMod 2) (GaloisField 2 5) 31 gf32PrimRoot 5

/-- Definitional expansion of `bch31Code2`. -/
theorem bch31Code2_def :
    bch31Code2 = narrowSenseBCHCode (ZMod 2) (GaloisField 2 5) 31 gf32PrimRoot 5 := by rfl

/-- Length-$31$ target BCH code $C_3$ over $\mathrm{GF}(2^5)$ ($\delta = 7, t = 3$). -/
noncomputable def bch31Code3 : LinearCode (ZMod 2) (Fin 31) :=
  narrowSenseBCHCode (ZMod 2) (GaloisField 2 5) 31 gf32PrimRoot 7

/-- Definitional expansion of `bch31Code3`. -/
theorem bch31Code3_def :
    bch31Code3 = narrowSenseBCHCode (ZMod 2) (GaloisField 2 5) 31 gf32PrimRoot 7 := by rfl

/-- Bridge identifying `TauCeti.binaryBCHCode gf32PrimUnit 3` with `bch31Code3`. -/
theorem binaryBCHCode_gf32_three_eq : TauCeti.binaryBCHCode gf32PrimUnit 3 = bch31Code3 :=
  InformationTheory.binaryBCHCode_eq_narrowSenseBCHCode (by decide : 5 ≠ 0) gf32PrimUnit 3

/-- Bridges identifying `TauCeti.binaryBCHCode gf32PrimUnit` at $t = 2, 1$ with `bch31Code2` and
`bch31Code1`. -/
theorem binaryBCHCode_gf32_supercodes_eq :
    TauCeti.binaryBCHCode gf32PrimUnit 2 = bch31Code2 ∧
      TauCeti.binaryBCHCode gf32PrimUnit 1 = bch31Code1 :=
  ⟨InformationTheory.binaryBCHCode_eq_narrowSenseBCHCode (by decide : 5 ≠ 0) gf32PrimUnit 2,
   InformationTheory.binaryBCHCode_eq_narrowSenseBCHCode (by decide : 5 ≠ 0) gf32PrimUnit 1⟩

private lemma eval₂_sq_eq_sq_zmod2 (x : GaloisField 2 5) (p : (ZMod 2)[X]) :
    p.eval₂ (algebraMap (ZMod 2) (GaloisField 2 5)) (x ^ 2) =
      (p.eval₂ (algebraMap (ZMod 2) (GaloisField 2 5)) x) ^ 2 := by
  induction p using Polynomial.induction_on' with
  | add f g ihf ihg => rw [eval₂_add, eval₂_add, ihf, ihg, add_pow_char]
  | monomial n a =>
    rw [eval₂_monomial, eval₂_monomial, mul_pow, ← pow_mul, mul_comm 2 n, pow_mul, ← map_pow]
    congr 2; fin_cases a <;> rfl

private lemma aeval_sq_zmod2 {x : GaloisField 2 5} {p : (ZMod 2)[X]} (h : aeval x p = 0) :
    aeval (x ^ 2) p = 0 := by
  change p.eval₂ (algebraMap (ZMod 2) (GaloisField 2 5)) (x ^ 2) = 0
  rw [eval₂_sq_eq_sq_zmod2]; change (aeval x p) ^ 2 = 0; rw [h, sq, zero_mul]

private lemma isCoprime_of_monic_irreducible_ne {p q : (ZMod 2)[X]}
    (hp_mon : p.Monic) (hq_mon : q.Monic) (hp_irr : Irreducible p)
    (hdeg : q.natDegree ≤ p.natDegree) (hne : p ≠ q) : IsCoprime p q :=
  hp_irr.coprime_iff_not_dvd.mpr fun hdvd ↦
    hne (eq_of_monic_of_dvd_of_natDegree_le hp_mon hq_mon hdvd hdeg).symm

private lemma bch31GenPolys_roots_and_dvd_lcm :
    ((∀ j, 1 ≤ j → j < 3 → aeval (gf32PrimRoot ^ j) bch31GenPoly1 = 0) ∧
      bch31GenPoly1 ∣ (Ico 1 3).lcm (fun j ↦ minpoly (ZMod 2) (gf32PrimRoot ^ j))) ∧
    ((∀ j, 1 ≤ j → j < 5 → aeval (gf32PrimRoot ^ j) bch31GenPoly2 = 0) ∧
      bch31GenPoly2 ∣ (Ico 1 5).lcm (fun j ↦ minpoly (ZMod 2) (gf32PrimRoot ^ j))) ∧
    ((∀ j, 1 ≤ j → j < 7 → aeval (gf32PrimRoot ^ j) bch31GenPoly3 = 0) ∧
      bch31GenPoly3 ∣ (Ico 1 7).lcm (fun j ↦ minpoly (ZMod 2) (gf32PrimRoot ^ j))) := by
  set α := gf32PrimRoot
  have hr1 : aeval (α ^ 1) bch31GenPoly1 = 0 := by rw [pow_one, aeval_gf32PrimRoot_genPoly1]
  have hr2 : aeval (α ^ 2) bch31GenPoly1 = 0 := aeval_sq_zmod2 aeval_gf32PrimRoot_genPoly1
  have hr3 : aeval (α ^ 3) gf32MinPoly3 = 0 := aeval_odd_powers_gf32.1
  have hr4 : aeval (α ^ 4) bch31GenPoly1 = 0 :=
    (by ring : α ^ 4 = (α ^ 2) ^ 2) ▸ aeval_sq_zmod2 hr2
  have hr5 : aeval (α ^ 5) gf32MinPoly5 = 0 := aeval_odd_powers_gf32.2.1
  have hr6 : aeval (α ^ 6) gf32MinPoly3 = 0 :=
    (by ring : α ^ 6 = (α ^ 3) ^ 2) ▸ aeval_sq_zmod2 hr3
  have hroots1 : ∀ j, 1 ≤ j → j < 3 → aeval (α ^ j) bch31GenPoly1 = 0 := fun j hj1 hj3 ↦ by
    rcases (by omega : j = 1 ∨ j = 2) with rfl | rfl; exacts [hr1, hr2]
  have hroots2 : ∀ j, 1 ≤ j → j < 5 → aeval (α ^ j) bch31GenPoly2 = 0 := fun j hj1 hj5 ↦ by
    rw [bch31GenPoly2_def, map_mul]
    rcases (by omega : j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4) with rfl | rfl | rfl | rfl
    exacts [by rw [hr1, zero_mul], by rw [hr2, zero_mul], by rw [hr3, mul_zero],
      by rw [hr4, zero_mul]]
  have hroots3 : ∀ j, 1 ≤ j → j < 7 → aeval (α ^ j) bch31GenPoly3 = 0 := fun j hj1 hj7 ↦ by
    rw [bch31GenPoly3_def, map_mul]
    rcases (by omega : j < 5 ∨ j = 5 ∨ j = 6) with hlt5 | rfl | rfl
    exacts [by rw [hroots2 j hj1 hlt5, zero_mul], by rw [hr5, mul_zero],
      by rw [bch31GenPoly2_def, map_mul, hr6, mul_zero, zero_mul]]
  obtain ⟨⟨hm1, hd1⟩, ⟨hm3, hd3⟩, ⟨hm5, hd5⟩, -⟩ := monic_and_natDegree_minPolys
  obtain ⟨⟨hmp1, hirr1⟩, ⟨hmp3, hirr3⟩, ⟨hmp5, -⟩, -⟩ := minpoly_gf32PrimRoot_odd_powers
  have hc13 : IsCoprime bch31GenPoly1 gf32MinPoly3 :=
    isCoprime_of_monic_irreducible_ne hm1 hm3 hirr1 (by omega) fun h ↦ by
      simpa [bch31GenPoly1_def, gf32MinPoly3] using congrArg (fun f ↦ f.coeff 3) h
  have hc15 : IsCoprime bch31GenPoly1 gf32MinPoly5 :=
    isCoprime_of_monic_irreducible_ne hm1 hm5 hirr1 (by omega) fun h ↦ by
      simpa [bch31GenPoly1_def, gf32MinPoly5] using congrArg (fun f ↦ f.coeff 1) h
  have hc35 : IsCoprime gf32MinPoly3 gf32MinPoly5 :=
    isCoprime_of_monic_irreducible_ne hm3 hm5 hirr3 (by omega) fun h ↦ by
      simpa [gf32MinPoly3, gf32MinPoly5] using congrArg (fun f ↦ f.coeff 1) h
  have hdvd : ∀ {j b : ℕ}, j ∈ Ico 1 b →
      minpoly (ZMod 2) (α ^ j) ∣ (Ico 1 b).lcm (fun i ↦ minpoly (ZMod 2) (α ^ i)) :=
    fun hj ↦ Finset.dvd_lcm hj
  have hm1_eq : bch31GenPoly1 = minpoly (ZMod 2) (α ^ 1) := by rw [pow_one, hmp1]
  have hm3_eq : gf32MinPoly3 = minpoly (ZMod 2) (α ^ 3) := hmp3.symm
  have hm5_eq : gf32MinPoly5 = minpoly (ZMod 2) (α ^ 5) := hmp5.symm
  refine ⟨⟨hroots1, hm1_eq ▸ hdvd (by decide)⟩,
    ⟨hroots2, bch31GenPoly2_def ▸ hc13.mul_dvd (hm1_eq ▸ hdvd (by decide))
      (hm3_eq ▸ hdvd (by decide))⟩,
    ⟨hroots3, bch31GenPoly3_def ▸ (bch31GenPoly2_def ▸ hc15.mul_left hc35).mul_dvd
      (bch31GenPoly2_def ▸ hc13.mul_dvd (hm1_eq ▸ hdvd (by decide))
        (hm3_eq ▸ hdvd (by decide))) (hm5_eq ▸ hdvd (by decide))⟩⟩

/-- Generator-polynomial cyclic-code realizations of `bch31Code1`, `bch31Code2`, and
`bch31Code3`. -/
theorem bch31Codes_eq_cyclicCodeOfGenPoly :
    bch31Code1 = TauCeti.cyclicCodeOfGenPoly 31 bch31GenPoly1 ∧
      bch31Code2 = TauCeti.cyclicCodeOfGenPoly 31 bch31GenPoly2 ∧
      bch31Code3 = TauCeti.cyclicCodeOfGenPoly 31 bch31GenPoly3 := by
  obtain ⟨⟨hr1, hd1⟩, ⟨hr2, hd2⟩, ⟨hr3, hd3⟩⟩ := bch31GenPolys_roots_and_dvd_lcm
  exact ⟨narrowSenseBCHCode_eq_cyclicCodeOfGenPoly_of_dvd_lcm hr1 hd1,
    narrowSenseBCHCode_eq_cyclicCodeOfGenPoly_of_dvd_lcm hr2 hd2,
    narrowSenseBCHCode_eq_cyclicCodeOfGenPoly_of_dvd_lcm hr3 hd3⟩

private lemma polyToCodeword_sum_X_pow_apply {n : ℕ} (S : Finset (Fin n)) (i : Fin n) :
    TauCeti.polyToCodeword n (∑ k ∈ S, (X : (ZMod 2)[X]) ^ (k : ℕ)) i =
      if i ∈ S then 1 else 0 := by
  rw [TauCeti.polyToCodeword_apply]
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [sum_insert ha, coeff_add, ih, coeff_X_pow]
    by_cases hia : i = a
    · subst hia; simp [ha]
    · simp [hia, show (i : ℕ) ≠ (a : ℕ) from fun h ↦ hia (Fin.ext h)]

private lemma polyToCodeword_sum_spec (S : Finset (Fin 31)) (p : (ZMod 2)[X])
    (hp : ∑ k ∈ S, (X : (ZMod 2)[X]) ^ (k : ℕ) = p) (h0 : (0 : Fin 31) ∈ S) :
    TauCeti.polyToCodeword 31 p 0 = 1 ∧ hammingNorm (TauCeti.polyToCodeword 31 p) = S.card := by
  rw [← hp, polyToCodeword_sum_X_pow_apply, ite_eq_left_iff.mpr fun h ↦ (h h0).elim]
  refine ⟨rfl, congrArg Finset.card ?_⟩
  ext i; rw [mem_filter, polyToCodeword_sum_X_pow_apply]; by_cases hi : i ∈ S <;> simp [hi]

private noncomputable abbrev bch31MinWtWord1 : Fin 31 → ZMod 2 :=
  TauCeti.polyToCodeword 31 bch31GenPoly1

/-- Minimum-weight codeword of weight $5$ in `bch31Code2 \ bch31Code3`. -/
noncomputable def bch31MinWtWord2 : Fin 31 → ZMod 2 :=
  TauCeti.polyToCodeword 31 ((1 + X ^ 2 + X ^ 3) * bch31GenPoly2)

/-- Definitional expansion of `bch31MinWtWord2`. -/
theorem bch31MinWtWord2_def :
    bch31MinWtWord2 = TauCeti.polyToCodeword 31 ((1 + X ^ 2 + X ^ 3) * bch31GenPoly2) := by rfl

private noncomputable abbrev bch31MinWtWord3 : Fin 31 → ZMod 2 :=
  TauCeti.polyToCodeword 31 ((1 + X + X ^ 4) * bch31GenPoly3)

private lemma bch31MinWtWords_spec :
    (bch31MinWtWord1 ∈ bch31Code1 ∧ bch31MinWtWord1 0 = 1 ∧ hammingNorm bch31MinWtWord1 = 3 ∧
      bchSyndrome gf32PrimRoot bch31MinWtWord1 2 ≠ 0 ∧ bch31MinWtWord1 ∉ bch31Code2) ∧
    (bch31MinWtWord2 ∈ bch31Code2 ∧ bch31MinWtWord2 0 = 1 ∧ hammingNorm bch31MinWtWord2 = 5 ∧
      bchSyndrome gf32PrimRoot bch31MinWtWord2 4 ≠ 0 ∧ bch31MinWtWord2 ∉ bch31Code3) ∧
    (bch31MinWtWord3 ∈ bch31Code3 ∧ bch31MinWtWord3 0 = 1 ∧
      hammingNorm bch31MinWtWord3 = 7) := by
  obtain ⟨⟨hr1, -⟩, ⟨hr2, -⟩, ⟨hr3, -⟩⟩ := bch31GenPolys_roots_and_dvd_lcm
  obtain ⟨hd1, -, -⟩ := natDegree_bch31GenPolys
  have hp2 : (1 + X ^ 2 + X ^ 3 : (ZMod 2)[X]) * bch31GenPoly2 =
      1 + X ^ 2 + X ^ 7 + X ^ 8 + X ^ 13 := by
    rw [bch31GenPoly2_eq_expanded]
    exact zmod2_poly_eq (X ^ 12 + X ^ 11 + X ^ 10 + X ^ 9 + X ^ 8 + X ^ 6 + X ^ 5 + X ^ 3)
      (by ring)
  have hp3 : (1 + X + X ^ 4 : (ZMod 2)[X]) * bch31GenPoly3 =
      1 + X ^ 9 + X ^ 11 + X ^ 13 + X ^ 14 + X ^ 16 + X ^ 19 := by
    rw [bch31GenPoly3_eq_expanded]
    exact zmod2_poly_eq (X ^ 15 + X ^ 12 + X ^ 11 + X ^ 10 + X ^ 9 + X ^ 8 + X ^ 7 + X ^ 6 +
      X ^ 5 + X ^ 4 + X ^ 3 + X ^ 2 + X) (by ring)
  have hmem1 : bch31MinWtWord1 ∈ bch31Code1 :=
    polyToCodeword_mem_narrowSenseBCHCode (by omega) hr1
  have hmem2 : bch31MinWtWord2 ∈ bch31Code2 :=
    polyToCodeword_mem_narrowSenseBCHCode (by rw [hp2]; compute_degree!) fun j hj1 hj5 ↦ by
      rw [map_mul, hr2 j hj1 hj5, mul_zero]
  have hmem3 : bch31MinWtWord3 ∈ bch31Code3 :=
    polyToCodeword_mem_narrowSenseBCHCode (by rw [hp3]; compute_degree!) fun j hj1 hj7 ↦ by
      rw [map_mul, hr3 j hj1 hj7, mul_zero]
  obtain ⟨hw1_0, hwt1⟩ := polyToCodeword_sum_spec {0, 2, 5} bch31GenPoly1
    (by rw [bch31GenPoly1_def]; simp; ring) (by decide)
  obtain ⟨hw2_0, hwt2⟩ := polyToCodeword_sum_spec {0, 2, 7, 8, 13}
    ((1 + X ^ 2 + X ^ 3) * bch31GenPoly2) (by rw [hp2]; simp; ring) (by decide)
  obtain ⟨hw3_0, hwt3⟩ := polyToCodeword_sum_spec {0, 9, 11, 13, 14, 16, 19}
    ((1 + X + X ^ 4) * bch31GenPoly3) (by rw [hp3]; simp; ring) (by decide)
  have hw2_0' : bch31MinWtWord2 0 = 1 := by rwa [bch31MinWtWord2_def]
  have hwt1' : hammingNorm bch31MinWtWord1 = 3 := hwt1.trans (by decide)
  have hwt2' : hammingNorm bch31MinWtWord2 = 5 :=
    by rw [bch31MinWtWord2_def, hwt2]; decide
  have hwt3' : hammingNorm bch31MinWtWord3 = 7 := hwt3.trans (by decide)
  have hsyn1 : bchSyndrome gf32PrimRoot bch31MinWtWord1 2 ≠ 0 :=
    bchSyndrome_two_mul_ne_zero_of_hammingNorm_lt isPrimitiveRoot_gf32PrimRoot (m := 1)
      (by decide) hmem1 (fun h ↦ one_ne_zero (hw1_0.symm.trans (congrFun h 0))) (by omega)
  have hsyn2 : bchSyndrome gf32PrimRoot bch31MinWtWord2 4 ≠ 0 :=
    bchSyndrome_two_mul_ne_zero_of_hammingNorm_lt isPrimitiveRoot_gf32PrimRoot (m := 2)
      (by decide) hmem2 (fun h ↦ one_ne_zero (hw2_0' ▸ congrFun h 0)) (by omega)
  exact ⟨⟨hmem1, hw1_0, hwt1', hsyn1,
      fun hm ↦ hsyn1 ((mem_narrowSenseBCHCode_iff_bchSyndrome_eq_zero.mp hm) 2 (by decide))⟩,
    ⟨hmem2, hw2_0', hwt2', hsyn2,
      fun hm ↦ hsyn2 ((mem_narrowSenseBCHCode_iff_bchSyndrome_eq_zero.mp hm) 4 (by decide))⟩,
    ⟨hmem3, hw3_0, hwt3'⟩⟩

/-- Nested length-$31$ $\mathrm{GF}(2^5)$ BCH supercode tower: establishes the
`TauCeti.binaryBCHCode` bridge, strict chain `bch31Code3 < bch31Code2 < bch31Code1`, exact
$\mathbb{F}_2$-dimensions $16, 21, 26$, and exact minimum Hamming distances $7, 5, 3$. -/
theorem bch31_nested_tower_params :
    TauCeti.binaryBCHCode gf32PrimUnit 3 = bch31Code3 ∧
      bch31Code3 < bch31Code2 ∧ bch31Code2 < bch31Code1 ∧
      Module.finrank (ZMod 2) bch31Code3 = 16 ∧
      Module.finrank (ZMod 2) bch31Code2 = 21 ∧
      Module.finrank (ZMod 2) bch31Code1 = 26 ∧
      (bch31Code3 : Set (Fin 31 → ZMod 2)).hammingMinDist = 7 ∧
      (bch31Code2 : Set (Fin 31 → ZMod 2)).hammingMinDist = 5 ∧
      (bch31Code1 : Set (Fin 31 → ZMod 2)).hammingMinDist = 3 := by
  obtain ⟨⟨hr1, hd1⟩, ⟨hr2, hd2⟩, ⟨hr3, hd3⟩⟩ := bch31GenPolys_roots_and_dvd_lcm
  obtain ⟨hdeg1, hdeg2, hdeg3⟩ := natDegree_bch31GenPolys
  obtain ⟨hx3, hx2, hx1⟩ := bch31GenPolys_dvd_X_pow_31_sub_one
  obtain ⟨⟨hm1, hw1_0, hwt1, -, hnot2⟩, ⟨hm2, hw2_0, hwt2, -, hnot3⟩, ⟨hm3, hw3_0, hwt3⟩⟩ :=
    bch31MinWtWords_spec
  have hne1 : bch31MinWtWord1 ≠ 0 := fun h ↦ one_ne_zero (hw1_0 ▸ congrFun h 0)
  have hne2 : bch31MinWtWord2 ≠ 0 := fun h ↦ one_ne_zero (hw2_0 ▸ congrFun h 0)
  have hne3 : bch31MinWtWord3 ≠ 0 := fun h ↦ one_ne_zero (hw3_0 ▸ congrFun h 0)
  refine ⟨binaryBCHCode_gf32_three_eq,
    lt_of_le_of_ne (narrowSenseBCHCode_anti (by decide : 5 ≤ 7)) fun h ↦ hnot3 (h ▸ hm2),
    lt_of_le_of_ne (narrowSenseBCHCode_anti (by decide : 3 ≤ 5)) fun h ↦ hnot2 (h ▸ hm1),
    by rw [bch31Code3_def, finrank_narrowSenseBCHCode_of_dvd_lcm hr3 hd3 hx3, hdeg3],
    by rw [bch31Code2_def, finrank_narrowSenseBCHCode_of_dvd_lcm hr2 hd2 hx2, hdeg2],
    by rw [bch31Code1_def, finrank_narrowSenseBCHCode_of_dvd_lcm hr1 hd1 hx1, hdeg1],
    le_antisymm ((Set.hammingMinDist_le_hammingNorm bch31Code3.zero_mem hm3 hne3).trans_eq
      hwt3) (bch_le_hammingMinDist_narrowSenseBCHCode isPrimitiveRoot_gf32PrimRoot (by decide)
      fun hb ↦ hne3 (by rwa [bch31Code3_def, hb, Submodule.mem_bot] at hm3)),
    le_antisymm ((Set.hammingMinDist_le_hammingNorm bch31Code2.zero_mem hm2 hne2).trans_eq
      hwt2) (bch_le_hammingMinDist_narrowSenseBCHCode isPrimitiveRoot_gf32PrimRoot (by decide)
      fun hb ↦ hne2 (by rwa [bch31Code2_def, hb, Submodule.mem_bot] at hm2)),
    le_antisymm ((Set.hammingMinDist_le_hammingNorm bch31Code1.zero_mem hm1 hne1).trans_eq
      hwt1) (bch_le_hammingMinDist_narrowSenseBCHCode isPrimitiveRoot_gf32PrimRoot (by decide)
      fun hb ↦ hne1 (by rwa [bch31Code1_def, hb, Submodule.mem_bot] at hm1))⟩

/-- Exact codeword cardinalities $2^{16}$, $2^{21}$, and $2^{26}$ of `bch31Code3`, `bch31Code2`,
and `bch31Code1`, contrasted with the $2^{31}$ ambient words in `Fin 31 → ZMod 2`. -/
theorem card_bch31Codes_and_ambient :
    Nat.card bch31Code3 = 2 ^ 16 ∧ Nat.card bch31Code2 = 2 ^ 21 ∧
      Nat.card bch31Code1 = 2 ^ 26 ∧ Fintype.card (Fin 31 → ZMod 2) = 2 ^ 31 := by
  classical
  obtain ⟨-, -, -, hf3, hf2, hf1, -⟩ := bch31_nested_tower_params
  have hcard : ∀ C : LinearCode (ZMod 2) (Fin 31),
      Nat.card C = 2 ^ Module.finrank (ZMod 2) C := fun C ↦ by
    rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card]
  exact ⟨by rw [hcard, hf3], by rw [hcard, hf2], by rw [hcard, hf1],
    by rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]⟩

/-! ### 3. Early-Stopped Exact Decoding and Latency Reduction on $[31, 16, 7]_2$ -/

/-- Unconditional single-bit error early-stopped recovery on $[31, 16, 7]_2$: for every
`c ∈ TauCeti.binaryBCHCode gf32PrimUnit 3`, `1 ≤ κ`, and `hammingNorm e = 1`, `es3StopStep`
stops in `min 6 (1 + κ)` steps, `binaryES3StopStep` stops in `min 3 (1 + κ)` iterations, and
`es3Decode`, `binaryES3Decode`, `es1Decode`, and `es2Decode` all recover `c`. -/
theorem bch31_single_error_exact_recovery {c e : Fin 31 → ZMod 2}
    (hc : c ∈ TauCeti.binaryBCHCode gf32PrimUnit 3) {κ : ℕ} (hκ : 1 ≤ κ)
    (he : hammingNorm e = 1) :
    es3StopStep (bchSyndrome gf32PrimRoot (c + e)) 3 κ = min 6 (1 + κ) ∧
      binaryES3StopStep (bchSyndrome gf32PrimRoot (c + e)) 3 κ = min 3 (1 + κ) ∧
      es3Decode gf32PrimRoot (c + e) 3 κ = c ∧
      binaryES3Decode gf32PrimRoot (c + e) 3 κ = c ∧
      es1Decode gf32PrimRoot (c + e) 3 = c ∧
      es2Decode gf32PrimRoot (c + e) 3 = c := by
  have hc3 : c ∈ bch31Code3 := binaryBCHCode_gf32_three_eq ▸ hc
  obtain ⟨hs3, hbs3, hd3, hbd3⟩ :=
    es3Decode_of_hammingNorm_eq_one (t := 3) (κ := κ) isPrimitiveRoot_gf32PrimRoot hc3
      (by decide) hκ he
  obtain ⟨hd1, hd2⟩ :=
    es1Decode_and_es2Decode_eq_codeword_of_two_mul_le (e := e) (t := 3)
      isPrimitiveRoot_gf32PrimRoot hc3 (by rw [he]; decide)
  exact ⟨hs3, hbs3, hd3, hbd3, hd1, hd2⟩

/-- Non-premature early-stopped recovery and multiplication bound on $[31, 16, 7]_2$: for
`c ∈ TauCeti.binaryBCHCode gf32PrimUnit 3` and any error vector `e`, non-premature stopping
recovers `errorLocatorPoly gf32PrimRoot e` and `c` within `complexityES3 (hammingNorm e) κ`
finite-field multiplications. -/
theorem bch31_nonpremature_exact_recovery {c e : Fin 31 → ZMod 2}
    (hc : c ∈ TauCeti.binaryBCHCode gf32PrimUnit 3) (κ : ℕ) :
    let S := bchSyndrome gf32PrimRoot (c + e)
    es3StopStep S 3 κ ≤ min 6 (2 * hammingNorm e + κ) ∧
      binaryES3StopStep S 3 κ ≤ min 3 (hammingNorm e + κ) ∧
      (2 * hammingNorm e ≤ es3StopStep S 3 κ →
        (es3BMRun S 3 κ).connPoly = errorLocatorPoly gf32PrimRoot e ∧
          es3Decode gf32PrimRoot (c + e) 3 κ = c) ∧
      (hammingNorm e ≤ binaryES3StopStep S 3 κ →
        (binaryES3BMRun S 3 κ).connPoly = errorLocatorPoly gf32PrimRoot e ∧
          binaryES3Decode gf32PrimRoot (c + e) 3 κ = c) ∧
      (1 ≤ hammingNorm e →
        bmRunMulCount S (binaryES3StopStep S 3 κ) ≤ complexityES3 (hammingNorm e) κ) := by
  dsimp only
  have hc3 : c ∈ bch31Code3 := binaryBCHCode_gf32_three_eq ▸ hc
  have hα0 : gf32PrimRoot ≠ 0 := gf32PrimRoot_ne_zero_and_ne_one.1
  exact ⟨es3StopStep_le_two_mul_add hα0 hc3, binaryES3StopStep_le_add hα0 hc3,
    fun hst ↦ ⟨(es3Decode_eq_codeword isPrimitiveRoot_gf32PrimRoot hc3 hst).1,
      (es3Decode_eq_codeword isPrimitiveRoot_gf32PrimRoot hc3 hst).2.2⟩,
    fun hbst ↦ ⟨(binaryES3Decode_eq_codeword isPrimitiveRoot_gf32PrimRoot hc3 hbst).1,
      (binaryES3Decode_eq_codeword isPrimitiveRoot_gf32PrimRoot hc3 hbst).2.2⟩,
    fun he1 ↦ bmRunMulCount_le_complexityES3 hα0 hc3 he1⟩

/-! ### 4. Consecutive-Zero Discrepancy Trace and Supercode Malfunction Witnesses -/

/-- Canonical generator codeword `polyToCodeword 31 bch31GenPoly3` in
`TauCeti.binaryBCHCode gf32PrimUnit 3`. -/
noncomputable def bch31GenCodeword3 : Fin 31 → ZMod 2 := TauCeti.polyToCodeword 31 bch31GenPoly3

/-- Definitional expansion of `bch31GenCodeword3`. -/
theorem bch31GenCodeword3_def :
    bch31GenCodeword3 = TauCeti.polyToCodeword 31 bch31GenPoly3 := by rfl

private lemma aeval_gf32PrimRoot_pow_seven_bch31GenPoly3_ne_zero :
    aeval (gf32PrimRoot ^ 7) bch31GenPoly3 ≠ 0 := by
  obtain ⟨h0, h1⟩ := gf32PrimRoot_pow_ne (by decide : 1 ≤ 7) (by decide : 7 < 31)
  obtain ⟨⟨hm1, hd1⟩, ⟨hm3, hd3⟩, ⟨hm5, hd5⟩, -⟩ := monic_and_natDegree_minPolys
  obtain ⟨-, -, -, ⟨hmp7, -⟩⟩ := minpoly_gf32PrimRoot_odd_powers
  have hnot : ∀ {p : (ZMod 2)[X]}, p.Monic → p.natDegree = 5 → gf32MinPoly7 ≠ p →
      aeval (gf32PrimRoot ^ 7) p ≠ 0 := fun hp hd hne hev ↦
    hne (hmp7.symm.trans (minpoly_eq_of_aeval_eq_zero_gf32 h0 h1 hp hd hev).1)
  rw [bch31GenPoly3_def, bch31GenPoly2_def, map_mul, map_mul]
  refine mul_ne_zero (mul_ne_zero (hnot hm1 hd1 fun h ↦ ?_) (hnot hm3 hd3 fun h ↦ ?_))
    (hnot hm5 hd5 fun h ↦ ?_)
  · simpa [gf32MinPoly7, bch31GenPoly1_def] using congrArg (fun f ↦ f.coeff 1) h
  · simpa [gf32MinPoly7, gf32MinPoly3] using congrArg (fun f ↦ f.coeff 1) h
  · simpa [gf32MinPoly7, gf32MinPoly5] using congrArg (fun f ↦ f.coeff 3) h

private lemma dite_find_eq {P : ℕ → Prop} [DecidablePred P] {k M : ℕ}
    (hkM : k ≤ M) (hk : P k) (hmin : ∀ j < k, ¬ P j) :
    (if hex : ∃ j ≤ M, P j then Nat.find hex else M) = k := by
  have hex : ∃ j ≤ M, P j := ⟨k, hkM, hk⟩
  simp only [hex, ↓reduceDIte]
  exact le_antisymm (Nat.find_min' hex ⟨hkM, hk⟩)
    (not_lt.mp fun hlt ↦ hmin _ hlt (Nat.find_spec hex).2)

private lemma es3StopStep_eq_one_add {K : Type*} [Field K] {S : ℕ → K} {t κ : ℕ}
    (hd0 : berlekampMasseyDisc S 0 ≠ 0) (hκ1 : 1 ≤ κ) (hcap : 1 + κ ≤ 2 * t)
    (hz : ∀ i, 1 ≤ i → i < 1 + κ → berlekampMasseyDisc S i = 0) :
    es3StopStep S t κ = 1 + κ := by
  classical
  rw [es3StopStep_def]
  refine dite_find_eq hcap ((es3StopAt_iff S (1 + κ) κ).mpr
    ((consecutiveZeroDisc_iff S (1 + κ) κ).mpr ⟨by omega, fun i hi1 ↦ hz i (by omega)⟩))
    fun j hj hst ↦ ?_
  obtain ⟨hle, h0⟩ := (consecutiveZeroDisc_iff S j κ).mp ((es3StopAt_iff S j κ).mp hst)
  exact hd0 (h0 0 (by omega) (by omega))

private lemma binaryES3StopStep_eq_one_add {K : Type*} [Field K] {S : ℕ → K} {t κ : ℕ}
    (hd0 : binaryBMDisc S 0 ≠ 0) (hκ1 : 1 ≤ κ) (hcap : 1 + κ ≤ t)
    (hz : ∀ i, 1 ≤ i → i < 1 + κ → binaryBMDisc S i = 0) :
    binaryES3StopStep S t κ = 1 + κ := by
  classical
  rw [binaryES3StopStep_def]
  refine dite_find_eq hcap ((binaryConsecutiveZeroDisc_iff S (1 + κ) κ).mpr
    ⟨by omega, fun i hi1 ↦ hz i (by omega)⟩) fun j hj hst ↦ ?_
  obtain ⟨hle, h0⟩ := (binaryConsecutiveZeroDisc_iff S j κ).mp hst
  exact hd0 (h0 0 (by omega) (by omega))

/-- Four-iteration binary Berlekamp--Massey consecutive-zero discrepancy trace witness on
$[31, 16, 7]_2$: on `bch31GenCodeword3 ∈ TauCeti.binaryBCHCode gf32PrimUnit 3`
(`hammingNorm = 11`, `bchSyndrome ... 6 ≠ 0`) perturbed by `η = Pi.single 0 1`
(`hammingNorm ξ = 10`), binary BM discrepancies equal `1 ≠ 0`, `0`, `0`, and a nonzero value at
steps `0, 1, 2, 3`, and early stopping at `μ = 3` decodes `ξ` to `bch31GenCodeword3 ≠ 0`. -/
theorem bch31_table2_malfunction_witness :
    let η : Fin 31 → ZMod 2 := Pi.single 0 1
    let ξ := bch31GenCodeword3 + η
    let S := bchSyndrome gf32PrimRoot ξ
    bch31GenCodeword3 ∈ TauCeti.binaryBCHCode gf32PrimUnit 3 ∧
      hammingNorm bch31GenCodeword3 = 11 ∧ hammingNorm ξ = 10 ∧
      bchSyndrome gf32PrimRoot bch31GenCodeword3 6 ≠ 0 ∧
      binaryBMDisc S 0 = 1 ∧ binaryBMDisc S 0 ≠ 0 ∧
      binaryBMDisc S 1 = 0 ∧ binaryBMDisc S 2 = 0 ∧
      binaryBMDisc S 3 = bchSyndrome gf32PrimRoot bch31GenCodeword3 6 ∧
      binaryBMDisc S 3 ≠ 0 ∧ (binaryBMRun S 3).lfsrLen = 1 ∧
      (binaryBMRun S 3).connPoly = errorLocatorPoly gf32PrimRoot η ∧
      binaryBCHDecodeStep gf32PrimRoot ξ 3 = bch31GenCodeword3 ∧
      binaryBCHDecodeStep gf32PrimRoot ξ 3 ≠ 0 := by
  dsimp only
  obtain ⟨-, -, ⟨hr3, -⟩⟩ := bch31GenPolys_roots_and_dvd_lcm
  obtain ⟨-, -, hdeg3⟩ := natDegree_bch31GenPolys
  have hc3_mem : bch31GenCodeword3 ∈ bch31Code3 :=
    polyToCodeword_mem_narrowSenseBCHCode (by omega) hr3
  obtain ⟨hc3_0, hc3_wt'⟩ := polyToCodeword_sum_spec
    {0, 1, 2, 3, 5, 7, 8, 9, 10, 11, 15} bch31GenPoly3
    (by rw [bch31GenPoly3_eq_expanded]; simp; ring) (by decide)
  have hc3_wt : hammingNorm bch31GenCodeword3 = 11 := by
    rw [bch31GenCodeword3_def, hc3_wt']; decide
  have hξ_wt : hammingNorm (bch31GenCodeword3 + (Pi.single 0 1 : Fin 31 → ZMod 2)) = 10 := by
    have h := hammingNorm_add_single_of_ne_zero (v := bch31GenCodeword3) (i₀ := (0 : Fin 31))
      (by rw [bch31GenCodeword3_def, hc3_0]; exact one_ne_zero)
    omega
  have hsyn6_ne : bchSyndrome gf32PrimRoot bch31GenCodeword3 6 ≠ 0 := by
    rw [bch31GenCodeword3_def, bchSyndrome_polyToCodeword gf32PrimRoot (by omega) 6]
    exact aeval_gf32PrimRoot_pow_seven_bch31GenPoly3_ne_zero
  have htr := binaryBM_table2_malfunction_trace isPrimitiveRoot_gf32PrimRoot (t := 4)
    (by decide) (Submodule.zero_mem _) hc3_mem hsyn6_ne 0
  dsimp only at htr; simp only [zero_add, Fin.val_zero, pow_zero] at htr
  obtain ⟨hd0, hd0_ne, hd1, hd2, hd3, hd3_ne, hlen, hconn, hdec, hdec_ne⟩ := htr
  exact ⟨binaryBCHCode_gf32_three_eq.symm ▸ hc3_mem, hc3_wt, hξ_wt, hsyn6_ne, hd0, hd0_ne,
    hd1, hd2, hd3, hd3_ne, hlen, hconn, hdec, hdec_ne⟩

private lemma supercode_perturb_mem_shell {C' : LinearCode (ZMod 2) (Fin 31)}
    (hle : bch31Code3 ≤ C') {c w : Fin 31 → ZMod 2} (hc : c ∈ bch31Code3)
    (hw : w ∈ C') (hnot : w ∉ bch31Code3) (hw0 : w 0 = 1) :
    hammingNorm (w + Pi.single 0 1) + 1 = hammingNorm w ∧
      w + Pi.single 0 1 ∈ codeDiffShellEvent bch31Code3 C' 1 ∧
      c + w ∈ C' ∧ c + w ∉ bch31Code3 :=
  ⟨hammingNorm_add_single_of_ne_zero (by rw [hw0]; exact one_ne_zero),
    (mem_codeDiffShellEvent_iff bch31Code3 C' 1 _).mpr ⟨w, hw, hnot,
      (hammingDist_add_right_eq_hammingNorm w _).trans (hammingNorm_single_one 0)⟩,
    C'.add_mem (hle hc) hw, fun hm ↦ hnot (by simpa using bch31Code3.sub_mem hm hc)⟩

/-- Weight-$4$ supercode malfunction witness on $[31, 16, 7]_2$ ($t = 3$):
`ξ₂ = bch31MinWtWord2 + Pi.single 0 1` has `hammingNorm ξ₂ = 4`, lies in
`codeDiffShellEvent bch31Code3 bch31Code2 1`, and causes both standard-BM `es3Decode`
(`κ ∈ {2, 3}`) and binary-BM `binaryES3Decode` (`κ = 1`) to malfunction to
`c + bch31MinWtWord2 ∈ bch31Code2 \ bch31Code3`. -/
theorem bch31_supercode_c2_malfunction_witness {c : Fin 31 → ZMod 2}
    (hc : c ∈ TauCeti.binaryBCHCode gf32PrimUnit 3) :
    let ξ₂ := bch31MinWtWord2 + (Pi.single 0 1 : Fin 31 → ZMod 2)
    let S := bchSyndrome gf32PrimRoot (c + ξ₂)
    hammingNorm ξ₂ = 4 ∧ ξ₂ ∈ codeDiffShellEvent bch31Code3 bch31Code2 1 ∧
      berlekampMasseyDisc S 0 = 1 ∧ berlekampMasseyDisc S 1 = 0 ∧
      berlekampMasseyDisc S 2 = 0 ∧ berlekampMasseyDisc S 3 = 0 ∧
      berlekampMasseyDisc S 4 ≠ 0 ∧
      es3StopStep S 3 2 = 3 ∧ es3Decode gf32PrimRoot (c + ξ₂) 3 2 = c + bch31MinWtWord2 ∧
      es3StopStep S 3 3 = 4 ∧ es3Decode gf32PrimRoot (c + ξ₂) 3 3 = c + bch31MinWtWord2 ∧
      c + bch31MinWtWord2 ∈ bch31Code2 ∧ c + bch31MinWtWord2 ∉ bch31Code3 ∧
      binaryES3StopStep S 3 1 = 2 ∧
      binaryES3Decode gf32PrimRoot (c + ξ₂) 3 1 = c + bch31MinWtWord2 ∧
      binaryES3Decode gf32PrimRoot (c + ξ₂) 3 1 ≠ c := by
  dsimp only
  have hc3 : c ∈ bch31Code3 := binaryBCHCode_gf32_three_eq ▸ hc
  obtain ⟨-, ⟨hm2, hw2_0, hwt2, hsyn4, hnot3⟩, -⟩ := bch31MinWtWords_spec
  obtain ⟨hwt_eq, hshell, hsum2, hsum_not3⟩ :=
    supercode_perturb_mem_shell bch31_nested_tower_params.2.1.le hc3 hm2 hnot3 hw2_0
  set ξ₂ : Fin 31 → ZMod 2 := bch31MinWtWord2 + Pi.single 0 1
  set S := bchSyndrome gf32PrimRoot (c + ξ₂)
  obtain ⟨-, hd0, hd0_ne, hzero, -, hd4_ne, -, -, hdec4, -⟩ :=
    berlekampMassey_supercode_malfunction_trace isPrimitiveRoot_gf32PrimRoot
      (t := 3) (m := 2) (by decide) (by decide) hc3 hm2 hsyn4 0
  simp only [Fin.val_zero, pow_zero] at hd0
  have hstop2 : es3StopStep S 3 2 = 3 :=
    es3StopStep_eq_one_add hd0_ne (by decide) (by decide) fun i hi1 hi2 ↦ hzero i hi1 (by omega)
  have hstop3 : es3StopStep S 3 3 = 4 :=
    es3StopStep_eq_one_add hd0_ne (by decide) (by decide) hzero
  have hdec3_eq :
      bchDecodeStep gf32PrimRoot (c + ξ₂) 3 = bchDecodeStep gf32PrimRoot (c + ξ₂) 4 := by
    rw [bchDecodeStep_def, bchDecodeStep_def, berlekampMasseyRun_succ S 3,
      BMState.step_of_discrepancy_eq_zero
        (by rw [← berlekampMasseyDisc_def]; exact hzero 3 (by decide) (by decide))]
  obtain ⟨-, -, hbd0_ne, hbzero, -, -, -, -, hbdec2, hbdec2_ne⟩ :=
    binaryBM_supercode_malfunction_trace isPrimitiveRoot_gf32PrimRoot
      (t := 3) (m := 2) (by decide) (by decide) hc3 hm2 hsyn4 0
  have hbstop1 : binaryES3StopStep S 3 1 = 2 :=
    binaryES3StopStep_eq_one_add hbd0_ne (by decide) (by decide) hbzero
  exact ⟨by omega, hshell, hd0, hzero 1 (by decide) (by decide),
    hzero 2 (by decide) (by decide), hzero 3 (by decide) (by decide), hd4_ne, hstop2,
    by rw [es3Decode_def, hstop2, hdec3_eq]; exact hdec4, hstop3,
    by rw [es3Decode_def, hstop3]; exact hdec4, hsum2, hsum_not3, hbstop1,
    by rw [binaryES3Decode_def, hbstop1]; exact hbdec2,
    by rw [binaryES3Decode_def, hbstop1]; exact hbdec2_ne⟩

/-- Correctable weight-$2$ error malfunction at $\kappa = 1$ vs. exact recovery at
$\kappa \ge 2$ on $[31, 16, 7]_2$: `ξ₁ = polyToCodeword 31 bch31GenPoly1 + Pi.single 0 1` has
`hammingNorm ξ₁ = 2 ≤ 3`; at `κ = 1`, `es3Decode` malfunctions into `bch31Code1 \ bch31Code3`,
whereas every window `2 ≤ κ` recovers `c` unconditionally. -/
theorem bch31_weight2_malfunction_and_recovery_witness {c : Fin 31 → ZMod 2}
    (hc : c ∈ TauCeti.binaryBCHCode gf32PrimUnit 3) :
    let w₁ := TauCeti.polyToCodeword 31 bch31GenPoly1
    let ξ₁ := w₁ + (Pi.single 0 1 : Fin 31 → ZMod 2)
    let S := bchSyndrome gf32PrimRoot (c + ξ₁)
    hammingNorm ξ₁ = 2 ∧ ξ₁ ∈ codeDiffShellEvent bch31Code3 bch31Code1 1 ∧
      es3StopStep S 3 1 = 2 ∧ es3Decode gf32PrimRoot (c + ξ₁) 3 1 = c + w₁ ∧
      c + w₁ ∈ bch31Code1 ∧ c + w₁ ∉ bch31Code3 ∧
      ∀ κ : ℕ, 2 ≤ κ → es3Decode gf32PrimRoot (c + ξ₁) 3 κ = c := by
  classical
  dsimp only
  have hc3 : c ∈ bch31Code3 := binaryBCHCode_gf32_three_eq ▸ hc
  obtain ⟨⟨hm1, hw1_0, hwt1, hsyn2, hnot2⟩, -, -⟩ := bch31MinWtWords_spec
  have hle31 : bch31Code3 ≤ bch31Code1 :=
    bch31_nested_tower_params.2.1.le.trans bch31_nested_tower_params.2.2.1.le
  have hnot3 : bch31MinWtWord1 ∉ bch31Code3 := fun hm3 ↦
    hnot2 (bch31_nested_tower_params.2.1.le hm3)
  obtain ⟨hwt_eq, hshell, hsum1, hsum_not3⟩ :=
    supercode_perturb_mem_shell hle31 hc3 hm1 hnot3 hw1_0
  set ξ₁ : Fin 31 → ZMod 2 := bch31MinWtWord1 + Pi.single 0 1
  set S := bchSyndrome gf32PrimRoot (c + ξ₁)
  obtain ⟨-, -, hd0_ne, hzero, -, hd2_ne, -, -, hdec2, -⟩ :=
    berlekampMassey_supercode_malfunction_trace isPrimitiveRoot_gf32PrimRoot
      (t := 3) (m := 1) (by decide) (by decide) hc3 hm1 hsyn2 0
  have hstop1 : es3StopStep S 3 1 = 2 :=
    es3StopStep_eq_one_add hd0_ne (by decide) (by decide) hzero
  refine ⟨by omega, hshell, hstop1, by rw [es3Decode_def, hstop1]; exact hdec2,
    hsum1, hsum_not3, fun κ hκ ↦ ?_⟩
  have hstop_ge4 : 4 ≤ es3StopStep S 3 κ := by
    rw [es3StopStep_def]; split_ifs with hex
    · by_contra! hlt
      obtain ⟨hle_κ, hsp⟩ := (consecutiveZeroDisc_iff S (Nat.find hex) κ).mp
        ((es3StopAt_iff S (Nat.find hex) κ).mp (Nat.find_spec hex).2)
      rcases (by omega : Nat.find hex = 2 ∨ Nat.find hex = 3) with h2 | h3
      · exact hd0_ne (hsp 0 (by omega) (by omega))
      · exact hd2_ne (hsp 2 (by omega) (by omega))
    · decide
  dsimp only [S] at hstop_ge4
  exact (es3Decode_eq_codeword isPrimitiveRoot_gf32PrimRoot hc3 (by omega)).2.2

/-! ### 5. Shell Probability Partitions and Strict Positivity on $[31, 16, 7]_2$ -/

/-- Shell probability decompositions and strict positivity on $[31, 16, 7]_2$: instantiates the
bounded-distance undetected-error shell sum on `bch31Code3`, the supercode-difference shell
subtraction identity between `bch31Code3` ($[31, 16, 7]_2$) and `bch31Code2` ($[31, 21, 5]_2$),
and strict positivity `0 < codeDiffShellProb bch31Code3 bch31Code2 1 (1 / 100)` (as well as on
`bch31Code1`). -/
theorem bch31_codeDiffShellProb_pos :
    (∀ ε : ℝ, undetectedErrorProb bch31Code3 3 ε =
      ∑ i ∈ Finset.range 4, undetectedShellProb bch31Code3 i ε) ∧
    (∀ i ≤ 2, ∀ ε : ℝ, codeDiffShellProb bch31Code3 bch31Code2 i ε =
      undetectedShellProb bch31Code2 i ε - undetectedShellProb bch31Code3 i ε) ∧
    0 < codeDiffShellProb bch31Code3 bch31Code2 1 (1 / 100) ∧
    0 < codeDiffShellProb bch31Code3 bch31Code1 1 (1 / 100) := by
  obtain ⟨-, hlt32, hlt21, -, -, -, hd3, hd2, -⟩ := bch31_nested_tower_params
  exact ⟨fun ε ↦ undetectedErrorProb_eq_sum_undetectedShellProb bch31Code3 (by omega) ε,
    fun i hi ε ↦ codeDiffShellProb_eq_sub hlt32.le (by omega) ε,
    codeDiffShellProb_pos_of_lt hlt32 (by decide : 1 ≤ 31) (by norm_num) (by norm_num),
    codeDiffShellProb_pos_of_lt (hlt32.trans hlt21) (by decide : 1 ≤ 31)
      (by norm_num) (by norm_num)⟩

end Papers.arxiv_2306_08533

end
