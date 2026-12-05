module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wolfdieter Lang, "Cantor's List of Real
   Algebraic Numbers of Heights 1 to 7", arXiv:2307.10645 (v1), https://arxiv.org/abs/2307.10645.
   Original paper copyright (c) 2023 Wolfdieter Lang, licensed under Creative Commons Attribution
   4.0 International (CC BY 4.0, https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (Section 5; see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original author is implied. See README.md.
-/

public import Papers.arxiv_2307_10645.TableCert
public import Papers.arxiv_2307_10645.DegreeBounds

/-!
# Low-Height Cantor Tables: Heights `1` to `6` (`ω(1)` to `ω(119)`)

Kernel-certified characterization of all real algebraic numbers of Cantor heights `n = 1, ..., 6`
(`ω(1)` through `ω(119)`): level sets `cantorRealDegreeSet n k` and `cantorRealSet n`, exact
counts `Φ(n, k)` and `Φ(n)`, all `87` closed-form radical and golden-ratio identifications, all `32`
ten-digit decimal isolating intervals, and the errata counterexample for Table 3 row `c = 95` of
Wolfdieter Lang, *Cantor's List of Real Algebraic Numbers of Heights 1 to 7* (`arXiv:2307.10645v1`,
`https://arxiv.org/abs/2307.10645`, `CantorAlgNr.tex`).

## Main declarations

* `Papers.arxiv_2307_10645.batch11` .. `batch64`, `checkDegreeBatchBool_batch11` ..
  `checkDegreeBatchBool_batch64`, `nodup_batchRoots_batch11` .. `nodup_batchRoots_batch64`.
* `Papers.arxiv_2307_10645.cantorRealDegreeSet_eq_batch11` .. `cantorRealDegreeSet_eq_batch64`,
  empty upper-degree sets, `phiCount_three_one` .. `phiCount_six_six`, `phiTotal_one` ..
  `phiTotal_six`, and `cantorRealSet_one` .. `cantorRealSet_six`.
* `Papers.arxiv_2307_10645.batchRoots_batch11` .. `batchRoots_batch62`, pure-radical prefix/slice
  theorems on `batch53`/`batch63`/`batch64`, and `forall₂_batchRoots_batch{53,63,64}`.
* `Papers.arxiv_2307_10645.cantorListHeight1To6`, `iUnion_cantorRealSet_one_to_six`,
  `nodup_cantorListHeight1To6`, and `table3_row95_printed_sign_counterexample`.

## Source correspondence

From `CantorAlgNr.tex` (`arXiv:2307.10645v1`), Section 2:
Tables 1--3 (`ω(1)..ω(119)`, lines 260--436) and Table 9 (`Φ(n, k)`/`Φ(n)`, lines 700--716).

## Formalization notes

* Table 3, row `c = 95` (`n = 6, k = 3`, `[1, 0, 2, 1]`, line 410): printed `(-, -)` gives reducible
  `X^3 - 2X - 1`, nonzero on `(0.4533976515, 0.4533976516)`; repaired `(+, -)` gives `X^3 + 2X - 1`.
  See `Papers.arxiv_2307_10645.table3_row95_printed_sign_counterexample`.
-/

@[expose] public section

namespace Papers.arxiv_2307_10645

open Polynomial

section Helpers

private lemma iUnion_mem_insert {α β : Type*} [DecidableEq α] (a : α) (s : Finset α)
    (f : α → Set β) : (⋃ x ∈ insert a s, f x) = f a ∪ ⋃ x ∈ s, f x := by ext y; simp

private lemma iUnion_mem_singleton {α β : Type*} (a : α) (f : α → Set β) :
    (⋃ x ∈ ({a} : Finset α), f x) = f a := by ext y; simp

private lemma ratRoot_eq {n k : ℕ} {b : List (List ℤ × List (ℤ × ℤ × ℕ))}
    (hb : checkDegreeBatchBool n k b = true) {a₀ a₁ p₁ p₂ : ℤ} {q : ℕ} (num : ℤ) (den : ℕ)
    {v : ℝ} (h1 : hasBatchBracket b [a₀, a₁] p₁ p₂ q = true := by decide)
    (h2 : checkRatInt a₀ a₁ p₁ p₂ q num den = true := by decide)
    (hv : (num : ℝ) / (den : ℝ) = v := by norm_num) : bracketRoot [a₀, a₁] p₁ p₂ q = v :=
  (bracketRoot_eq_ratInt_of_hasBatch hb h1 h2).trans hv

private def sqrtLoHi (dn : ℤ) (dd : ℕ) : ℤ × ℤ := match dn, dd with
  | 2, 1 => (141421, 141422) | 3, 1 => (173205, 173206) | 5, 1 => (223606, 223607)
  | 13, 1 => (360555, 360556) | 17, 1 => (412310, 412311) | 1, 2 => (70710, 70711)
  | 1, 3 => (57735, 57736) | 2, 3 => (81649, 81650) | _, _ => (122474, 122475)

private lemma qR {n k : ℕ} {b : List (List ℤ × List (ℤ × ℤ × ℕ))}
    (hb : checkDegreeBatchBool n k b = true) {c₀ c₁ c₂ p₁ p₂ : ℤ} {q : ℕ}
    (a b' c dn : ℤ) (dd : ℕ) {v : ℝ}
    (h1 : hasBatchBracket b [c₀, c₁, c₂] p₁ p₂ q = true := by decide)
    (h2 : checkQuadSurdInt c₀ c₁ c₂ p₁ p₂ q a b' c dn dd
      (sqrtLoHi dn dd).1 (sqrtLoHi dn dd).2 100000 = true := by decide)
    (hv : ((a : ℝ) + (b' : ℝ) * √((dn : ℝ) / (dd : ℝ))) / (c : ℝ) = v := by
      push_cast; norm_num; (try rw [Real.sqrt_div zero_le_one, Real.sqrt_one]); try ring) :
    bracketRoot [c₀, c₁, c₂] p₁ p₂ q = v :=
  (bracketRoot_eq_quadSurdInt_of_hasBatch hb h1 h2).trans hv

private lemma gR {n k : ℕ} {b : List (List ℤ × List (ℤ × ℤ × ℕ))}
    (hb : checkDegreeBatchBool n k b = true) {c₀ c₁ c₂ p₁ p₂ : ℤ} {q : ℕ} (u v : ℤ) {w : ℝ}
    (h1 : hasBatchBracket b [c₀, c₁, c₂] p₁ p₂ q = true := by decide)
    (h2 : checkQuadSurdInt c₀ c₁ c₂ p₁ p₂ q (2 * u + v) v 2 5 1 223606 223607 100000 = true := by
      decide)
    (hw : (((2 * u + v : ℤ) : ℝ) + (v : ℝ) * √((5 : ℝ) / ((1 : ℕ) : ℝ))) / ((2 : ℤ) : ℝ) = w :=
      by push_cast; rw [div_one, Real.goldenRatio]; ring) :
    bracketRoot [c₀, c₁, c₂] p₁ p₂ q = w :=
  (bracketRoot_eq_quadSurdInt_of_hasBatch hb h1 h2).trans hw

private lemma purePosRoot_eq {n k : ℕ} (m : ℕ) {b : List (List ℤ × List (ℤ × ℤ × ℕ))}
    (hb : checkDegreeBatchBool n k b = true) {l : List ℤ} {p₁ p₂ : ℤ} {q : ℕ}
    (a₀ aₖ rn : ℤ) (rd : ℕ) (un : ℤ) (ud : ℕ) {v : ℝ}
    (hl : l = a₀ :: List.replicate (m - 1) 0 ++ [aₖ] := by rfl)
    (h1 : hasBatchBracket b l p₁ p₂ q = true := by decide)
    (h2 : checkPureRootPosInt m a₀ aₖ p₁ p₂ q rn rd un ud = true := by decide)
    (hv : ((un : ℝ) / (ud : ℝ)) * ((rn : ℝ) / (rd : ℝ)) ^ ((1 : ℝ) / m) = v := by norm_num) :
    bracketRoot l p₁ p₂ q = v :=
  (bracketRoot_eq_pureRoot_posInt_of_hasBatch hb hl h1 h2).trans hv

private lemma pureNegRoot_eq {n k : ℕ} (m : ℕ) {b : List (List ℤ × List (ℤ × ℤ × ℕ))}
    (hb : checkDegreeBatchBool n k b = true) {l : List ℤ} {p₁ p₂ : ℤ} {q : ℕ}
    (a₀ aₖ rn : ℤ) (rd : ℕ) (un : ℤ) (ud : ℕ) {v : ℝ}
    (hl : l = a₀ :: List.replicate (m - 1) 0 ++ [aₖ] := by rfl)
    (h1 : hasBatchBracket b l p₁ p₂ q = true := by decide)
    (h2 : checkPureRootNegInt m a₀ aₖ p₁ p₂ q rn rd un ud = true := by decide)
    (hv : -(((un : ℝ) / (ud : ℝ)) * ((rn : ℝ) / (rd : ℝ)) ^ ((1 : ℝ) / m)) = v := by norm_num) :
    bracketRoot l p₁ p₂ q = v :=
  (bracketRoot_eq_pureRoot_negInt_of_hasBatch hb hl h1 h2).trans hv

private lemma golden_quartic_bounds :
    √Real.goldenRatio ∈ Set.Ioo ((1272 : ℝ) / 1000) ((1273 : ℝ) / 1000) ∧
      √(Real.goldenRatio - 1) ∈ Set.Ioo ((786 : ℝ) / 1000) ((787 : ℝ) / 1000) := by
  obtain ⟨hs5_lo, hs5_hi⟩ := sqrt_mem_Ioo_of_sq (d := 5) (a := 22360 / 10000) (b := 22361 / 10000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 : (16180 : ℝ) / 10000 < Real.goldenRatio := by rw [Real.goldenRatio]; linarith
  have h2 : Real.goldenRatio < (161805 : ℝ) / 100000 := by rw [Real.goldenRatio]; linarith
  exact ⟨sqrt_mem_Ioo_of_sq (by linarith) (by norm_num) (by linarith) (by linarith),
    sqrt_mem_Ioo_of_sq (by linarith) (by norm_num) (by linarith) (by linarith)⟩

end Helpers

section Batches

/-- Certified degree batch for Cantor height `1` and degree `1` (`ω(1)`). -/
def batch11 : List (List ℤ × List (ℤ × ℤ × ℕ)) := [([0, 1], [(-1, 1, 1000)])]
/-- Certified degree batch for Cantor height `2` and degree `1` (`ω(2)..ω(3)`). -/
def batch21 : List (List ℤ × List (ℤ × ℤ × ℕ)) :=
  [([1, 1], [(-1001, -999, 1000)]), ([-1, 1], [(999, 1001, 1000)])]
/-- Certified degree batch for Cantor height `3` and degree `1` (`ω(4)..ω(7)`). -/
def batch31 : List (List ℤ × List (ℤ × ℤ × ℕ)) :=
  [([1, 2], [(-501, -499, 1000)]), ([-1, 2], [(499, 501, 1000)]),
   ([2, 1], [(-2001, -1999, 1000)]), ([-2, 1], [(1999, 2001, 1000)])]
/-- Certified degree batch for Cantor height `3` and degree `2` (no real roots). -/
def batch32 : List (List ℤ × List (ℤ × ℤ × ℕ)) := [([1, 0, 1], [])]
/-- Certified degree batch for Cantor height `4` and degree `1` (`ω(8)..ω(11)`). -/
def batch41 : List (List ℤ × List (ℤ × ℤ × ℕ)) :=
  [([1, 3], [(-334, -333, 1000)]), ([-1, 3], [(333, 334, 1000)]),
   ([3, 1], [(-3001, -2999, 1000)]), ([-3, 1], [(2999, 3001, 1000)])]
/-- Certified degree batch for Cantor height `4` and degree `2` (`ω(12)..ω(19)`). -/
def batch42 : List (List ℤ × List (ℤ × ℤ × ℕ)) :=
  [([-1, 0, 2], [(-708, -707, 1000), (707, 708, 1000)]),
   ([-2, 0, 1], [(-1415, -1414, 1000), (1414, 1415, 1000)]),
   ([-1, 1, 1], [(-1619, -1618, 1000), (618, 619, 1000)]),
   ([-1, -1, 1], [(-619, -618, 1000), (1618, 1619, 1000)]),
   ([1, 0, 2], []), ([1, 1, 1], []), ([1, -1, 1], []), ([2, 0, 1], [])]
/-- Certified degree batch for Cantor height `5` and degree `1` (`ω(20)..ω(27)`). -/
def batch51 : List (List ℤ × List (ℤ × ℤ × ℕ)) :=
  [([1, 4], [(-251, -249, 1000)]), ([-1, 4], [(249, 251, 1000)]),
   ([4, 1], [(-4001, -3999, 1000)]), ([-4, 1], [(3999, 4001, 1000)]),
   ([2, 3], [(-667, -666, 1000)]), ([-2, 3], [(666, 667, 1000)]),
   ([3, 2], [(-1501, -1499, 1000)]), ([-3, 2], [(1499, 1501, 1000)])]
/-- Certified degree batch for Cantor height `5` and degree `2` (`ω(28)..ω(35)`). -/
def batch52 : List (List ℤ × List (ℤ × ℤ × ℕ)) :=
  [([-1, 0, 3], [(-578, -577, 1000), (577, 578, 1000)]),
   ([-3, 0, 1], [(-1733, -1732, 1000), (1732, 1733, 1000)]),
   ([-1, 2, 1], [(-2415, -2414, 1000), (414, 415, 1000)]),
   ([-1, -2, 1], [(-415, -414, 1000), (2414, 2415, 1000)]),
   ([1, 0, 3], []), ([1, 1, 2], []), ([1, -1, 2], []), ([2, 1, 1], []), ([2, -1, 1], []),
   ([3, 0, 1], [])]
/-- Certified degree batch for Cantor height `5` and degree `3` (`ω(36)..ω(47)`). -/
def batch53 : List (List ℤ × List (ℤ × ℤ × ℕ)) :=
  [([1, 0, 0, 2], [(-794, -793, 1000)]), ([-1, 0, 0, 2], [(793, 794, 1000)]),
   ([2, 0, 0, 1], [(-1260, -1259, 1000)]), ([-2, 0, 0, 1], [(1259, 1260, 1000)]),
   ([1, 0, 1, 1], [(-14655712319, -14655712318, 10000000000)]),
   ([-1, 0, -1, 1], [(14655712318, 14655712319, 10000000000)]),
   ([1, 0, -1, 1], [(-7548776663, -7548776662, 10000000000)]),
   ([-1, 0, 1, 1], [(7548776662, 7548776663, 10000000000)]),
   ([1, -1, 0, 1], [(-13247179573, -13247179572, 10000000000)]),
   ([-1, -1, 0, 1], [(13247179572, 13247179573, 10000000000)]),
   ([1, 1, 0, 1], [(-6823278039, -6823278038, 10000000000)]),
   ([-1, 1, 0, 1], [(6823278038, 6823278039, 10000000000)])]
/-- Certified degree batch for Cantor height `5` and degree `4` (no real roots). -/
def batch54 : List (List ℤ × List (ℤ × ℤ × ℕ)) := [([1, 0, 0, 0, 1], [])]
/-- Certified degree batch for Cantor height `6` and degree `1` (`ω(48)..ω(51)`). -/
def batch61 : List (List ℤ × List (ℤ × ℤ × ℕ)) :=
  [([1, 5], [(-201, -199, 1000)]), ([-1, 5], [(199, 201, 1000)]),
   ([5, 1], [(-5001, -4999, 1000)]), ([-5, 1], [(4999, 5001, 1000)])]
/-- Certified degree batch for Cantor height `6` and degree `2` (`ω(52)..ω(83)`). -/
def batch62 : List (List ℤ × List (ℤ × ℤ × ℕ)) :=
  [([-2, 0, 3], [(-817, -816, 1000), (816, 817, 1000)]),
   ([-3, 0, 2], [(-1225, -1224, 1000), (1224, 1225, 1000)]),
   ([-1, 1, 3], [(-768, -767, 1000), (434, 435, 1000)]),
   ([-1, -1, 3], [(-435, -434, 1000), (767, 768, 1000)]),
   ([-1, 3, 1], [(-3303, -3302, 1000), (302, 303, 1000)]),
   ([1, 3, 1], [(-2619, -2618, 1000), (-382, -381, 1000)]),
   ([-1, -3, 1], [(-303, -302, 1000), (3302, 3303, 1000)]),
   ([1, -3, 1], [(381, 382, 1000), (2618, 2619, 1000)]),
   ([-3, 1, 1], [(-2303, -2302, 1000), (1302, 1303, 1000)]),
   ([-3, -1, 1], [(-1303, -1302, 1000), (2302, 2303, 1000)]),
   ([-1, 2, 2], [(-1367, -1366, 1000), (366, 367, 1000)]),
   ([-1, -2, 2], [(-367, -366, 1000), (1366, 1367, 1000)]),
   ([-2, 1, 2], [(-1281, -1280, 1000), (780, 781, 1000)]),
   ([-2, -1, 2], [(-781, -780, 1000), (1280, 1281, 1000)]),
   ([-2, 2, 1], [(-2733, -2732, 1000), (732, 733, 1000)]),
   ([-2, -2, 1], [(-733, -732, 1000), (2732, 2733, 1000)]),
   ([1, 0, 4], []), ([1, 1, 3], []), ([1, -1, 3], []), ([1, 2, 2], []), ([1, -2, 2], []),
   ([2, 0, 3], []), ([2, 1, 2], []), ([2, -1, 2], []), ([2, 2, 1], []), ([2, -2, 1], []),
   ([3, 0, 2], []), ([3, 1, 1], []), ([3, -1, 1], []), ([4, 0, 1], [])]
/-- Certified degree batch for Cantor height `6` and degree `3` (`ω(84)..ω(103)`). -/
def batch63 : List (List ℤ × List (ℤ × ℤ × ℕ)) :=
  [([1, 0, 0, 3], [(-694, -693, 1000)]), ([-1, 0, 0, 3], [(693, 694, 1000)]),
   ([3, 0, 0, 1], [(-1443, -1442, 1000)]), ([-3, 0, 0, 1], [(1442, 1443, 1000)]),
   ([1, 0, -1, 2], [(-6572981062, -6572981061, 10000000000)]),
   ([-1, 0, 1, 2], [(6572981061, 6572981062, 10000000000)]),
   ([1, 1, 0, 2], [(-5897545124, -5897545123, 10000000000)]),
   ([-1, 1, 0, 2], [(5897545123, 5897545124, 10000000000)]),
   ([1, 0, 2, 1], [(-22055694305, -22055694304, 10000000000)]),
   ([-1, 0, -2, 1], [(22055694304, 22055694305, 10000000000)]),
   ([1, 2, 0, 1], [(-4533976516, -4533976515, 10000000000)]),
   ([-1, 2, 0, 1], [(4533976515, 4533976516, 10000000000)]),
   ([2, 0, 1, 1], [(-16956207696, -16956207695, 10000000000)]),
   ([-2, 0, -1, 1], [(16956207695, 16956207696, 10000000000)]),
   ([2, -1, 0, 1], [(-15213797069, -15213797068, 10000000000)]),
   ([-2, -1, 0, 1], [(15213797068, 15213797069, 10000000000)]),
   ([1, -1, 1, 1], [(-18392867553, -18392867552, 10000000000)]),
   ([-1, -1, -1, 1], [(18392867552, 18392867553, 10000000000)]),
   ([1, 1, -1, 1], [(-5436890127, -5436890126, 10000000000)]),
   ([-1, 1, 1, 1], [(5436890126, 5436890127, 10000000000)])]
/-- Certified degree batch for Cantor height `6` and degree `4` (`ω(104)..ω(119)`). -/
def batch64 : List (List ℤ × List (ℤ × ℤ × ℕ)) :=
  [([-1, 0, 0, 0, 2], [(-841, -840, 1000), (840, 841, 1000)]),
   ([-2, 0, 0, 0, 1], [(-1190, -1189, 1000), (1189, 1190, 1000)]),
   ([-1, 0, 0, 1, 1],
     [(-13802775691, -13802775690, 10000000000), (8191725133, 8191725134, 10000000000)]),
   ([-1, 0, 0, -1, 1],
     [(-8191725134, -8191725133, 10000000000), (13802775690, 13802775691, 10000000000)]),
   ([-1, 0, -1, 0, 1], [(-1273, -1272, 1000), (1272, 1273, 1000)]),
   ([-1, 0, 1, 0, 1], [(-787, -786, 1000), (786, 787, 1000)]),
   ([-1, 1, 0, 0, 1],
     [(-12207440847, -12207440846, 10000000000), (7244919590, 7244919591, 10000000000)]),
   ([-1, -1, 0, 0, 1],
     [(-7244919591, -7244919590, 10000000000), (12207440846, 12207440847, 10000000000)]),
   ([1, 0, 0, 0, 2], []), ([1, 0, 0, 1, 1], []), ([1, 0, 0, -1, 1], []), ([1, 0, -1, 0, 1], []),
   ([1, 1, 0, 0, 1], []), ([1, -1, 0, 0, 1], []), ([2, 0, 0, 0, 1], [])]

/-- Kernel verification of `batch11` at `(n, k) = (1, 1)`. -/
theorem checkDegreeBatchBool_batch11 : checkDegreeBatchBool 1 1 batch11 = true := by decide
/-- Kernel verification of `batch21` at `(n, k) = (2, 1)`. -/
theorem checkDegreeBatchBool_batch21 : checkDegreeBatchBool 2 1 batch21 = true := by decide
/-- Kernel verification of `batch31` at `(n, k) = (3, 1)`. -/
theorem checkDegreeBatchBool_batch31 : checkDegreeBatchBool 3 1 batch31 = true := by decide
/-- Kernel verification of `batch32` at `(n, k) = (3, 2)`. -/
theorem checkDegreeBatchBool_batch32 : checkDegreeBatchBool 3 2 batch32 = true := by decide
/-- Kernel verification of `batch41` at `(n, k) = (4, 1)`. -/
theorem checkDegreeBatchBool_batch41 : checkDegreeBatchBool 4 1 batch41 = true := by decide
/-- Kernel verification of `batch42` at `(n, k) = (4, 2)`. -/
theorem checkDegreeBatchBool_batch42 : checkDegreeBatchBool 4 2 batch42 = true := by decide
/-- Kernel verification of `batch51` at `(n, k) = (5, 1)`. -/
theorem checkDegreeBatchBool_batch51 : checkDegreeBatchBool 5 1 batch51 = true := by decide
/-- Kernel verification of `batch52` at `(n, k) = (5, 2)`. -/
theorem checkDegreeBatchBool_batch52 : checkDegreeBatchBool 5 2 batch52 = true := by decide
/-- Kernel verification of `batch53` at `(n, k) = (5, 3)`. -/
theorem checkDegreeBatchBool_batch53 : checkDegreeBatchBool 5 3 batch53 = true := by decide
/-- Kernel verification of `batch54` at `(n, k) = (5, 4)`. -/
theorem checkDegreeBatchBool_batch54 : checkDegreeBatchBool 5 4 batch54 = true := by decide
/-- Kernel verification of `batch61` at `(n, k) = (6, 1)`. -/
theorem checkDegreeBatchBool_batch61 : checkDegreeBatchBool 6 1 batch61 = true := by decide
/-- Kernel verification of `batch62` at `(n, k) = (6, 2)`. -/
theorem checkDegreeBatchBool_batch62 : checkDegreeBatchBool 6 2 batch62 = true := by decide
/-- Kernel verification of `batch63` at `(n, k) = (6, 3)`. -/
theorem checkDegreeBatchBool_batch63 : checkDegreeBatchBool 6 3 batch63 = true := by decide
/-- Kernel verification of `batch64` at `(n, k) = (6, 4)`. -/
theorem checkDegreeBatchBool_batch64 : checkDegreeBatchBool 6 4 batch64 = true := by decide

end Batches

section CountsAndLevelSets

private abbrev cSet {n k : ℕ} {b : List (List ℤ × List (ℤ × ℤ × ℕ))}
    (h : checkDegreeBatchBool n k b = true) (hk : k ≤ 5 := by omega) :
    cantorRealDegreeSet n k = ((batchRoots b).toFinset : Set ℝ) :=
  (cantorRealDegreeSet_eq_of_checkDegreeBatchBool hk h).1

private abbrev nodupB {n k : ℕ} {b : List (List ℤ × List (ℤ × ℤ × ℕ))}
    (h : checkDegreeBatchBool n k b = true) (hk : k ≤ 5 := by omega) :
    (batchRoots b).Nodup :=
  (cantorRealDegreeSet_eq_of_checkDegreeBatchBool hk h).2.1

private abbrev pCnt {n k : ℕ} {b : List (List ℤ × List (ℤ × ℤ × ℕ))}
    (h : checkDegreeBatchBool n k b = true) (hk : k ≤ 5 := by omega) :
    phiCount n k = (b.map fun e ↦ e.2.length).sum :=
  phiCount_eq_of_checkDegreeBatchBool hk h

/-- Identifies `cantorRealDegreeSet 1 1` with the finset of `batchRoots batch11`. -/
theorem cantorRealDegreeSet_eq_batch11 : cantorRealDegreeSet 1 1 =
    ((batchRoots batch11).toFinset : Set ℝ) := cSet checkDegreeBatchBool_batch11
/-- Identifies `cantorRealDegreeSet 2 1` with the finset of `batchRoots batch21`. -/
theorem cantorRealDegreeSet_eq_batch21 : cantorRealDegreeSet 2 1 =
    ((batchRoots batch21).toFinset : Set ℝ) := cSet checkDegreeBatchBool_batch21
/-- Identifies `cantorRealDegreeSet 3 1` with the finset of `batchRoots batch31`. -/
theorem cantorRealDegreeSet_eq_batch31 : cantorRealDegreeSet 3 1 =
    ((batchRoots batch31).toFinset : Set ℝ) := cSet checkDegreeBatchBool_batch31
/-- Identifies `cantorRealDegreeSet 4 1` with the finset of `batchRoots batch41`. -/
theorem cantorRealDegreeSet_eq_batch41 : cantorRealDegreeSet 4 1 =
    ((batchRoots batch41).toFinset : Set ℝ) := cSet checkDegreeBatchBool_batch41
/-- Identifies `cantorRealDegreeSet 4 2` with the finset of `batchRoots batch42`. -/
theorem cantorRealDegreeSet_eq_batch42 : cantorRealDegreeSet 4 2 =
    ((batchRoots batch42).toFinset : Set ℝ) := cSet checkDegreeBatchBool_batch42
/-- Identifies `cantorRealDegreeSet 5 1` with the finset of `batchRoots batch51`. -/
theorem cantorRealDegreeSet_eq_batch51 : cantorRealDegreeSet 5 1 =
    ((batchRoots batch51).toFinset : Set ℝ) := cSet checkDegreeBatchBool_batch51
/-- Identifies `cantorRealDegreeSet 5 2` with the finset of `batchRoots batch52`. -/
theorem cantorRealDegreeSet_eq_batch52 : cantorRealDegreeSet 5 2 =
    ((batchRoots batch52).toFinset : Set ℝ) := cSet checkDegreeBatchBool_batch52
/-- Identifies `cantorRealDegreeSet 5 3` with the finset of `batchRoots batch53`. -/
theorem cantorRealDegreeSet_eq_batch53 : cantorRealDegreeSet 5 3 =
    ((batchRoots batch53).toFinset : Set ℝ) := cSet checkDegreeBatchBool_batch53
/-- Identifies `cantorRealDegreeSet 6 1` with the finset of `batchRoots batch61`. -/
theorem cantorRealDegreeSet_eq_batch61 : cantorRealDegreeSet 6 1 =
    ((batchRoots batch61).toFinset : Set ℝ) := cSet checkDegreeBatchBool_batch61
/-- Identifies `cantorRealDegreeSet 6 2` with the finset of `batchRoots batch62`. -/
theorem cantorRealDegreeSet_eq_batch62 : cantorRealDegreeSet 6 2 =
    ((batchRoots batch62).toFinset : Set ℝ) := cSet checkDegreeBatchBool_batch62
/-- Identifies `cantorRealDegreeSet 6 3` with the finset of `batchRoots batch63`. -/
theorem cantorRealDegreeSet_eq_batch63 : cantorRealDegreeSet 6 3 =
    ((batchRoots batch63).toFinset : Set ℝ) := cSet checkDegreeBatchBool_batch63
/-- Identifies `cantorRealDegreeSet 6 4` with the finset of `batchRoots batch64`. -/
theorem cantorRealDegreeSet_eq_batch64 : cantorRealDegreeSet 6 4 =
    ((batchRoots batch64).toFinset : Set ℝ) := cSet checkDegreeBatchBool_batch64

/-- Duplicate-freeness of `batchRoots batch11`. -/
theorem nodup_batchRoots_batch11 : (batchRoots batch11).Nodup := nodupB checkDegreeBatchBool_batch11
/-- Duplicate-freeness of `batchRoots batch21`. -/
theorem nodup_batchRoots_batch21 : (batchRoots batch21).Nodup := nodupB checkDegreeBatchBool_batch21
/-- Duplicate-freeness of `batchRoots batch31`. -/
theorem nodup_batchRoots_batch31 : (batchRoots batch31).Nodup := nodupB checkDegreeBatchBool_batch31
/-- Duplicate-freeness of `batchRoots batch41`. -/
theorem nodup_batchRoots_batch41 : (batchRoots batch41).Nodup := nodupB checkDegreeBatchBool_batch41
/-- Duplicate-freeness of `batchRoots batch42`. -/
theorem nodup_batchRoots_batch42 : (batchRoots batch42).Nodup := nodupB checkDegreeBatchBool_batch42
/-- Duplicate-freeness of `batchRoots batch51`. -/
theorem nodup_batchRoots_batch51 : (batchRoots batch51).Nodup := nodupB checkDegreeBatchBool_batch51
/-- Duplicate-freeness of `batchRoots batch52`. -/
theorem nodup_batchRoots_batch52 : (batchRoots batch52).Nodup := nodupB checkDegreeBatchBool_batch52
/-- Duplicate-freeness of `batchRoots batch53`. -/
theorem nodup_batchRoots_batch53 : (batchRoots batch53).Nodup := nodupB checkDegreeBatchBool_batch53
/-- Duplicate-freeness of `batchRoots batch61`. -/
theorem nodup_batchRoots_batch61 : (batchRoots batch61).Nodup := nodupB checkDegreeBatchBool_batch61
/-- Duplicate-freeness of `batchRoots batch62`. -/
theorem nodup_batchRoots_batch62 : (batchRoots batch62).Nodup := nodupB checkDegreeBatchBool_batch62
/-- Duplicate-freeness of `batchRoots batch63`. -/
theorem nodup_batchRoots_batch63 : (batchRoots batch63).Nodup := nodupB checkDegreeBatchBool_batch63
/-- Duplicate-freeness of `batchRoots batch64`. -/
theorem nodup_batchRoots_batch64 : (batchRoots batch64).Nodup := nodupB checkDegreeBatchBool_batch64

private lemma crd_diag_empty {n : ℕ} (hn : 2 ≤ n := by omega) : cantorRealDegreeSet n n = ∅ := by
  rw [cantorRealDegreeSet_eq_biUnion_roots, cantorPolySet_diag_of_two_le hn]; simp

/-- There are no real algebraic numbers of Cantor height `2` and degree `2`. -/
theorem cantorRealDegreeSet_two_two : cantorRealDegreeSet 2 2 = ∅ := crd_diag_empty
/-- There are no real algebraic numbers of Cantor height `3` and degree `2`. -/
theorem cantorRealDegreeSet_three_two : cantorRealDegreeSet 3 2 = ∅ :=
  cantorRealDegreeSet_eq_empty_of_checkDegreeBatchBool (by omega) checkDegreeBatchBool_batch32 rfl
/-- There are no real algebraic numbers of Cantor height `3` and degree `3`. -/
theorem cantorRealDegreeSet_three_three : cantorRealDegreeSet 3 3 = ∅ := crd_diag_empty
/-- There are no real algebraic numbers of Cantor height `4` and degree `3`. -/
theorem cantorRealDegreeSet_four_three : cantorRealDegreeSet 4 3 = ∅ :=
  cantorRealDegreeSet_sub_one_of_three_le (by omega)
/-- There are no real algebraic numbers of Cantor height `4` and degree `4`. -/
theorem cantorRealDegreeSet_four_four : cantorRealDegreeSet 4 4 = ∅ := crd_diag_empty
/-- There are no real algebraic numbers of Cantor height `5` and degree `4`. -/
theorem cantorRealDegreeSet_five_four : cantorRealDegreeSet 5 4 = ∅ :=
  cantorRealDegreeSet_eq_empty_of_checkDegreeBatchBool (by omega) checkDegreeBatchBool_batch54 rfl
/-- There are no real algebraic numbers of Cantor height `5` and degree `5`. -/
theorem cantorRealDegreeSet_five_five : cantorRealDegreeSet 5 5 = ∅ := crd_diag_empty
/-- There are no real algebraic numbers of Cantor height `6` and degree `5`. -/
theorem cantorRealDegreeSet_six_five : cantorRealDegreeSet 6 5 = ∅ :=
  cantorRealDegreeSet_sub_one_of_three_le (by omega)
/-- There are no real algebraic numbers of Cantor height `6` and degree `6`. -/
theorem cantorRealDegreeSet_six_six : cantorRealDegreeSet 6 6 = ∅ := crd_diag_empty

/-- Exact count `Φ(3, 1) = 4`. -/
theorem phiCount_three_one : phiCount 3 1 = 4 := pCnt checkDegreeBatchBool_batch31
/-- Exact count `Φ(3, 2) = 0`. -/
theorem phiCount_three_two : phiCount 3 2 = 0 := pCnt checkDegreeBatchBool_batch32
/-- Exact count `Φ(3, 3) = 0`. -/
theorem phiCount_three_three : phiCount 3 3 = 0 := phiCount_diag_of_two_le (by omega)
/-- Exact count `Φ(4, 1) = 4`. -/
theorem phiCount_four_one : phiCount 4 1 = 4 := pCnt checkDegreeBatchBool_batch41
/-- Exact count `Φ(4, 3) = 0`. -/
theorem phiCount_four_three : phiCount 4 3 = 0 := phiCount_sub_one_of_three_le (by omega)
/-- Exact count `Φ(4, 4) = 0`. -/
theorem phiCount_four_four : phiCount 4 4 = 0 := phiCount_diag_of_two_le (by omega)
/-- Exact count `Φ(5, 1) = 8`. -/
theorem phiCount_five_one : phiCount 5 1 = 8 := pCnt checkDegreeBatchBool_batch51
/-- Exact count `Φ(5, 2) = 8`. -/
theorem phiCount_five_two : phiCount 5 2 = 8 := pCnt checkDegreeBatchBool_batch52
/-- Exact count `Φ(5, 3) = 12`. -/
theorem phiCount_five_three : phiCount 5 3 = 12 := pCnt checkDegreeBatchBool_batch53
/-- Exact count `Φ(5, 4) = 0`. -/
theorem phiCount_five_four : phiCount 5 4 = 0 := pCnt checkDegreeBatchBool_batch54
/-- Exact count `Φ(5, 5) = 0`. -/
theorem phiCount_five_five : phiCount 5 5 = 0 := phiCount_diag_of_two_le (by omega)
/-- Exact count `Φ(6, 1) = 4`. -/
theorem phiCount_six_one : phiCount 6 1 = 4 := pCnt checkDegreeBatchBool_batch61
/-- Exact count `Φ(6, 2) = 32`. -/
theorem phiCount_six_two : phiCount 6 2 = 32 := pCnt checkDegreeBatchBool_batch62
/-- Exact count `Φ(6, 3) = 20`. -/
theorem phiCount_six_three : phiCount 6 3 = 20 := pCnt checkDegreeBatchBool_batch63
/-- Exact count `Φ(6, 4) = 16`. -/
theorem phiCount_six_four : phiCount 6 4 = 16 := pCnt checkDegreeBatchBool_batch64
/-- Exact count `Φ(6, 5) = 0`. -/
theorem phiCount_six_five : phiCount 6 5 = 0 := phiCount_sub_one_of_three_le (by omega)
/-- Exact count `Φ(6, 6) = 0`. -/
theorem phiCount_six_six : phiCount 6 6 = 0 := phiCount_diag_of_two_le (by omega)

private lemma phiTot_eq {n : ℕ} {s : Finset ℕ} (h : Finset.Icc 1 n = s) :
    phiTotal n = ∑ k ∈ s, phiCount n k := by rw [phiTotal_eq_sum_phiCount, h]

/-- Total count `Φ(1) = 1` of real algebraic numbers of Cantor height `1`. -/
theorem phiTotal_one : phiTotal 1 = 1 := by
  rw [phiTot_eq (Finset.Icc_self 1), Finset.sum_singleton, phiCount_one_one]
/-- Total count `Φ(2) = 2` of real algebraic numbers of Cantor height `2`. -/
theorem phiTotal_two : phiTotal 2 = 2 := by
  rw [phiTot_eq (by decide : Finset.Icc 1 2 = {1, 2})]; simp [phiCount_two_one, phiCount_two_two]
/-- Total count `Φ(3) = 4` of real algebraic numbers of Cantor height `3`. -/
theorem phiTotal_three : phiTotal 3 = 4 := by
  rw [phiTot_eq (by decide : Finset.Icc 1 3 = {1, 2, 3})]
  simp [phiCount_three_one, phiCount_three_two, phiCount_three_three]
/-- Total count `Φ(4) = 12` of real algebraic numbers of Cantor height `4`. -/
theorem phiTotal_four : phiTotal 4 = 12 := by
  rw [phiTot_eq (by decide : Finset.Icc 1 4 = {1, 2, 3, 4})]
  simp [phiCount_four_one, phiCount_four_two, phiCount_four_three, phiCount_four_four]
/-- Total count `Φ(5) = 28` of real algebraic numbers of Cantor height `5`. -/
theorem phiTotal_five : phiTotal 5 = 28 := by
  rw [phiTot_eq (by decide : Finset.Icc 1 5 = {1, 2, 3, 4, 5})]
  simp [phiCount_five_one, phiCount_five_two, phiCount_five_three, phiCount_five_four,
    phiCount_five_five]
/-- Total count `Φ(6) = 72` of real algebraic numbers of Cantor height `6`. -/
theorem phiTotal_six : phiTotal 6 = 72 := by
  rw [phiTot_eq (by decide : Finset.Icc 1 6 = {1, 2, 3, 4, 5, 6})]
  simp [phiCount_six_one, phiCount_six_two, phiCount_six_three, phiCount_six_four,
    phiCount_six_five, phiCount_six_six]

private lemma crSet_eq {n : ℕ} {s : Finset ℕ} (h : Finset.Icc 1 n = s) :
    cantorRealSet n = ⋃ k ∈ s, cantorRealDegreeSet n k := by rw [cantorRealSet_eq_biUnion, h]

/-- Full level set `cantorRealSet 1` in terms of `batch11`. -/
theorem cantorRealSet_one : cantorRealSet 1 = ((batchRoots batch11).toFinset : Set ℝ) := by
  rw [crSet_eq (Finset.Icc_self 1), iUnion_mem_singleton, cantorRealDegreeSet_eq_batch11]
/-- Full level set `cantorRealSet 2` in terms of `batch21`. -/
theorem cantorRealSet_two : cantorRealSet 2 = ((batchRoots batch21).toFinset : Set ℝ) := by
  rw [crSet_eq (by decide : Finset.Icc 1 2 = {1, 2})]
  simp [cantorRealDegreeSet_eq_batch21, cantorRealDegreeSet_two_two]
/-- Full level set `cantorRealSet 3` in terms of `batch31`. -/
theorem cantorRealSet_three : cantorRealSet 3 = ((batchRoots batch31).toFinset : Set ℝ) := by
  rw [crSet_eq (by decide : Finset.Icc 1 3 = {1, 2, 3})]
  simp [cantorRealDegreeSet_eq_batch31, cantorRealDegreeSet_three_two,
    cantorRealDegreeSet_three_three]
/-- Full level set `cantorRealSet 4` in terms of `batch41` and `batch42`. -/
theorem cantorRealSet_four :
    cantorRealSet 4 = ((batchRoots batch41 ++ batchRoots batch42).toFinset : Set ℝ) := by
  rw [crSet_eq (by decide : Finset.Icc 1 4 = {1, 2, 3, 4})]
  simp [cantorRealDegreeSet_eq_batch41, cantorRealDegreeSet_eq_batch42,
    cantorRealDegreeSet_four_three, cantorRealDegreeSet_four_four]
/-- Full level set `cantorRealSet 5` in terms of `batch51`, `batch52`, and `batch53`. -/
theorem cantorRealSet_five : cantorRealSet 5 =
    ((batchRoots batch51 ++ batchRoots batch52 ++ batchRoots batch53).toFinset : Set ℝ) := by
  rw [crSet_eq (by decide : Finset.Icc 1 5 = {1, 2, 3, 4, 5})]
  simp [cantorRealDegreeSet_eq_batch51, cantorRealDegreeSet_eq_batch52,
    cantorRealDegreeSet_eq_batch53, cantorRealDegreeSet_five_four, cantorRealDegreeSet_five_five]
/-- Full level set `cantorRealSet 6` in terms of `batch61`, `batch62`, `batch63`, and `batch64`. -/
theorem cantorRealSet_six : cantorRealSet 6 = ((batchRoots batch61 ++ batchRoots batch62 ++
    batchRoots batch63 ++ batchRoots batch64).toFinset : Set ℝ) := by
  rw [crSet_eq (by decide : Finset.Icc 1 6 = {1, 2, 3, 4, 5, 6})]
  simp [cantorRealDegreeSet_eq_batch61, cantorRealDegreeSet_eq_batch62,
    cantorRealDegreeSet_eq_batch63, cantorRealDegreeSet_eq_batch64, cantorRealDegreeSet_six_five,
    cantorRealDegreeSet_six_six]

end CountsAndLevelSets

section ClosedFormsAndIntervals

/-- Exact closed-form root list `ω(1)` (`n = 1, k = 1`). -/
theorem batchRoots_batch11 : batchRoots batch11 = [0] := by
  simp only [batch11, batchRoots_cons, batchRoots_nil, List.map_cons, List.map_nil,
    List.cons_append, List.nil_append, List.cons.injEq, and_true]
  exact ratRoot_eq checkDegreeBatchBool_batch11 0 1
/-- Exact closed-form root list `ω(2)..ω(3)` (`n = 2, k = 1`). -/
theorem batchRoots_batch21 : batchRoots batch21 = [-1, 1] := by
  have h := checkDegreeBatchBool_batch21
  simp only [batch21, batchRoots_cons, batchRoots_nil, List.map_cons, List.map_nil,
    List.cons_append, List.nil_append, List.cons.injEq, and_true]
  exact ⟨ratRoot_eq h (-1) 1, ratRoot_eq h 1 1⟩
/-- Exact closed-form root list `ω(4)..ω(7)` (`n = 3, k = 1`). -/
theorem batchRoots_batch31 : batchRoots batch31 = [-1 / 2, 1 / 2, -2, 2] := by
  have h := checkDegreeBatchBool_batch31
  simp only [batch31, batchRoots_cons, batchRoots_nil, List.map_cons, List.map_nil,
    List.cons_append, List.nil_append, List.cons.injEq, and_true]
  exact ⟨ratRoot_eq h (-1) 2, ratRoot_eq h 1 2, ratRoot_eq h (-2) 1, ratRoot_eq h 2 1⟩
/-- Exact closed-form root list `ω(8)..ω(11)` (`n = 4, k = 1`). -/
theorem batchRoots_batch41 : batchRoots batch41 = [-1 / 3, 1 / 3, -3, 3] := by
  have h := checkDegreeBatchBool_batch41
  simp only [batch41, batchRoots_cons, batchRoots_nil, List.map_cons, List.map_nil,
    List.cons_append, List.nil_append, List.cons.injEq, and_true]
  exact ⟨ratRoot_eq h (-1) 3, ratRoot_eq h 1 3, ratRoot_eq h (-3) 1, ratRoot_eq h 3 1⟩
/-- Exact closed-form root list `ω(12)..ω(19)` (`n = 4, k = 2`). -/
theorem batchRoots_batch42 :
    batchRoots batch42 = [-(1 / √2), 1 / √2, -√2, √2, -Real.goldenRatio, Real.goldenRatio - 1,
      -(Real.goldenRatio - 1), Real.goldenRatio] := by
  have h := checkDegreeBatchBool_batch42
  simp only [batch42, batchRoots_cons, batchRoots_nil, List.map_cons, List.map_nil,
    List.cons_append, List.nil_append, List.cons.injEq, and_true]
  exact ⟨qR h 0 (-1) 1 1 2, qR h 0 1 1 1 2, qR h 0 (-1) 1 2 1, qR h 0 1 1 2 1,
    gR h 0 (-1), gR h (-1) 1, gR h 1 (-1), gR h 0 1⟩
/-- Exact closed-form root list `ω(20)..ω(27)` (`n = 5, k = 1`). -/
theorem batchRoots_batch51 :
    batchRoots batch51 = [-1 / 4, 1 / 4, -4, 4, -2 / 3, 2 / 3, -3 / 2, 3 / 2] := by
  have h := checkDegreeBatchBool_batch51
  simp only [batch51, batchRoots_cons, batchRoots_nil, List.map_cons, List.map_nil,
    List.cons_append, List.nil_append, List.cons.injEq, and_true]
  exact ⟨ratRoot_eq h (-1) 4, ratRoot_eq h 1 4, ratRoot_eq h (-4) 1, ratRoot_eq h 4 1,
    ratRoot_eq h (-2) 3, ratRoot_eq h 2 3, ratRoot_eq h (-3) 2, ratRoot_eq h 3 2⟩
/-- Exact closed-form root list `ω(28)..ω(35)` (`n = 5, k = 2`). -/
theorem batchRoots_batch52 :
    batchRoots batch52 = [-(1 / √3), 1 / √3, -√3, √3, -(√2 + 1), √2 - 1, -(√2 - 1), √2 + 1] := by
  have h := checkDegreeBatchBool_batch52
  simp only [batch52, batchRoots_cons, batchRoots_nil, List.map_cons, List.map_nil,
    List.cons_append, List.nil_append, List.cons.injEq, and_true]
  exact ⟨qR h 0 (-1) 1 1 3, qR h 0 1 1 1 3, qR h 0 (-1) 1 3 1, qR h 0 1 1 3 1,
    qR h (-1) (-1) 1 2 1, qR h (-1) 1 1 2 1, qR h 1 (-1) 1 2 1, qR h 1 1 1 2 1⟩
/-- Exact closed-form pure cube-root prefix `ω(36)..ω(39)` (`n = 5, k = 3`). -/
theorem batchRoots_batch53_take_four :
    (batchRoots batch53).take 4 = [-((1 / 2 : ℝ) ^ ((1 : ℝ) / 3)), (1 / 2 : ℝ) ^ ((1 : ℝ) / 3),
      -((2 : ℝ) ^ ((1 : ℝ) / 3)), (2 : ℝ) ^ ((1 : ℝ) / 3)] := by
  have h := checkDegreeBatchBool_batch53
  simp only [batch53, batchRoots_cons, List.map_cons, List.map_nil, List.cons_append,
    List.nil_append, List.take_succ_cons, List.take_zero, List.cons.injEq, and_true]
  exact ⟨pureNegRoot_eq 3 h 1 2 1 2 1 1, purePosRoot_eq 3 h (-1) 2 1 2 1 1,
    pureNegRoot_eq 3 h 2 1 2 1 1 1, purePosRoot_eq 3 h (-2) 1 2 1 1 1⟩
/-- 10-digit isolating-interval & minpoly certificate for `batch53` (`ω(36)..ω(47)`). -/
theorem forall₂_batchRoots_batch53 :
    List.Forall₂ (fun x (e : List ℤ × ℤ × ℤ × ℕ) ↦
        x ∈ cantorRealDegreeSet 5 3 ∧ TauCeti.primitiveMinpoly x = intListToPoly e.1 ∧
          aeval x (intListToPoly e.1) = 0 ∧
          x ∈ Set.Ioo ((e.2.1 : ℝ) / e.2.2.2) ((e.2.2.1 : ℝ) / e.2.2.2))
      (batchRoots batch53) (batchEntries batch53) :=
  forall₂_batchRoots_batchEntries (by omega) checkDegreeBatchBool_batch53
/-- Exact closed-form root list `ω(48)..ω(51)` (`n = 6, k = 1`). -/
theorem batchRoots_batch61 : batchRoots batch61 = [-1 / 5, 1 / 5, -5, 5] := by
  have h := checkDegreeBatchBool_batch61
  simp only [batch61, batchRoots_cons, batchRoots_nil, List.map_cons, List.map_nil,
    List.cons_append, List.nil_append, List.cons.injEq, and_true]
  exact ⟨ratRoot_eq h (-1) 5, ratRoot_eq h 1 5, ratRoot_eq h (-5) 1, ratRoot_eq h 5 1⟩
/-- Exact closed-form root list `ω(52)..ω(83)` (`n = 6, k = 2`, 32 quadratic/golden roots). -/
theorem batchRoots_batch62 :
    batchRoots batch62 = [-√(2 / 3), √(2 / 3), -√(3 / 2), √(3 / 2), -(1 + √13) / 6,
      (-1 + √13) / 6, -((-1 + √13) / 6), (1 + √13) / 6, -(3 + √13) / 2, (-3 + √13) / 2,
      -(1 + Real.goldenRatio), -(2 - Real.goldenRatio), -((-3 + √13) / 2), (3 + √13) / 2,
      2 - Real.goldenRatio, 1 + Real.goldenRatio, -(1 + √13) / 2, (-1 + √13) / 2,
      -((-1 + √13) / 2), (1 + √13) / 2, -(1 + √3) / 2, (-1 + √3) / 2, -((-1 + √3) / 2),
      (1 + √3) / 2, -(1 + √17) / 4, (-1 + √17) / 4, -((-1 + √17) / 4), (1 + √17) / 4,
      -(1 + √3), -1 + √3, 1 - √3, 1 + √3] := by
  have h := checkDegreeBatchBool_batch62
  simp only [batch62, batchRoots_cons, batchRoots_nil, List.map_cons, List.map_nil,
    List.cons_append, List.nil_append, List.cons.injEq, and_true]
  exact ⟨qR h 0 (-1) 1 2 3, qR h 0 1 1 2 3, qR h 0 (-1) 1 3 2, qR h 0 1 1 3 2,
    qR h (-1) (-1) 6 13 1, qR h (-1) 1 6 13 1, qR h 1 (-1) 6 13 1, qR h 1 1 6 13 1,
    qR h (-3) (-1) 2 13 1, qR h (-3) 1 2 13 1, gR h (-1) (-1), gR h (-2) 1,
    qR h 3 (-1) 2 13 1, qR h 3 1 2 13 1, gR h 2 (-1), gR h 1 1,
    qR h (-1) (-1) 2 13 1, qR h (-1) 1 2 13 1, qR h 1 (-1) 2 13 1, qR h 1 1 2 13 1,
    qR h (-1) (-1) 2 3 1, qR h (-1) 1 2 3 1, qR h 1 (-1) 2 3 1, qR h 1 1 2 3 1,
    qR h (-1) (-1) 4 17 1, qR h (-1) 1 4 17 1, qR h 1 (-1) 4 17 1, qR h 1 1 4 17 1,
    qR h (-1) (-1) 1 3 1, qR h (-1) 1 1 3 1, qR h 1 (-1) 1 3 1, qR h 1 1 1 3 1⟩
/-- Exact closed-form pure cube-root prefix `ω(84)..ω(87)` (`n = 6, k = 3`). -/
theorem batchRoots_batch63_take_four :
    (batchRoots batch63).take 4 = [-((1 / 3 : ℝ) ^ ((1 : ℝ) / 3)), (1 / 3 : ℝ) ^ ((1 : ℝ) / 3),
      -((3 : ℝ) ^ ((1 : ℝ) / 3)), (3 : ℝ) ^ ((1 : ℝ) / 3)] := by
  have h := checkDegreeBatchBool_batch63
  simp only [batch63, batchRoots_cons, List.map_cons, List.map_nil, List.cons_append,
    List.nil_append, List.take_succ_cons, List.take_zero, List.cons.injEq, and_true]
  exact ⟨pureNegRoot_eq 3 h 1 3 1 3 1 1, purePosRoot_eq 3 h (-1) 3 1 3 1 1,
    pureNegRoot_eq 3 h 3 1 3 1 1 1, purePosRoot_eq 3 h (-3) 1 3 1 1 1⟩
/-- 10-digit isolating-interval & minpoly certificate for `batch63` (`ω(84)..ω(103)`). -/
theorem forall₂_batchRoots_batch63 :
    List.Forall₂ (fun x (e : List ℤ × ℤ × ℤ × ℕ) ↦
        x ∈ cantorRealDegreeSet 6 3 ∧ TauCeti.primitiveMinpoly x = intListToPoly e.1 ∧
          aeval x (intListToPoly e.1) = 0 ∧
          x ∈ Set.Ioo ((e.2.1 : ℝ) / e.2.2.2) ((e.2.2.1 : ℝ) / e.2.2.2))
      (batchRoots batch63) (batchEntries batch63) :=
  forall₂_batchRoots_batchEntries (by omega) checkDegreeBatchBool_batch63
/-- Exact closed-form pure fourth-root prefix `ω(104)..ω(107)` (`n = 6, k = 4`). -/
theorem batchRoots_batch64_take_four :
    (batchRoots batch64).take 4 = [-((1 / 2 : ℝ) ^ ((1 : ℝ) / 4)), (1 / 2 : ℝ) ^ ((1 : ℝ) / 4),
      -((2 : ℝ) ^ ((1 : ℝ) / 4)), (2 : ℝ) ^ ((1 : ℝ) / 4)] := by
  have h := checkDegreeBatchBool_batch64
  simp only [batch64, batchRoots_cons, List.map_cons, List.map_nil, List.cons_append,
    List.nil_append, List.take_succ_cons, List.take_zero, List.cons.injEq, and_true]
  exact ⟨pureNegRoot_eq 4 h (-1) 2 1 2 1 1, purePosRoot_eq 4 h (-1) 2 1 2 1 1,
    pureNegRoot_eq 4 h (-2) 1 2 1 1 1, purePosRoot_eq 4 h (-2) 1 2 1 1 1⟩
/-- Exact closed-form golden-ratio square-root slice `ω(112)..ω(115)` (`n = 6, k = 4`). -/
theorem batchRoots_batch64_drop_eight_take_four :
    ((batchRoots batch64).drop 8).take 4 = [-√Real.goldenRatio, √Real.goldenRatio,
      -√(Real.goldenRatio - 1), √(Real.goldenRatio - 1)] := by
  have h := checkDegreeBatchBool_batch64
  obtain ⟨⟨hφ_lo, hφ_hi⟩, ⟨hφ1_lo, hφ1_hi⟩⟩ := golden_quartic_bounds
  have hφs : √Real.goldenRatio ^ 2 = Real.goldenRatio := Real.sq_sqrt Real.goldenRatio_pos.le
  have hφ1s : √(Real.goldenRatio - 1) ^ 2 = Real.goldenRatio - 1 :=
    Real.sq_sqrt (sub_nonneg.mpr Real.one_lt_goldenRatio.le)
  have hrp (x : ℝ) (hx : x ^ 2 = Real.goldenRatio) :
      aeval x (intListToPoly [-1, 0, -1, 0, 1]) = 0 := by
    simp only [intListToPoly_cons, intListToPoly_nil, map_add, map_mul, map_zero, map_one,
      map_neg, aeval_X, mul_zero, add_zero, zero_add]
    linear_combination (x ^ 2 + Real.goldenRatio - 1) * hx + Real.goldenRatio_sq
  have hrm (x : ℝ) (hx : x ^ 2 = Real.goldenRatio - 1) :
      aeval x (intListToPoly [-1, 0, 1, 0, 1]) = 0 := by
    simp only [intListToPoly_cons, intListToPoly_nil, map_add, map_mul, map_zero, map_one,
      map_neg, aeval_X, mul_zero, add_zero, zero_add]
    linear_combination (x ^ 2 + Real.goldenRatio) * hx + Real.goldenRatio_sq
  simp only [batch64, batchRoots_cons, List.map_cons, List.map_nil, List.cons_append,
    List.nil_append, List.drop_succ_cons, List.drop_zero, List.take_succ_cons, List.take_zero,
    List.cons.injEq, and_true]
  refine ⟨bracketRoot_eq_of_hasBatch h (by decide) (hrp _ (by rw [neg_sq, hφs]))
      ⟨by push_cast at hφ_hi ⊢; linarith, by push_cast at hφ_lo ⊢; linarith⟩,
    bracketRoot_eq_of_hasBatch h (by decide) (hrp _ hφs)
      ⟨by simpa using hφ_lo, by simpa using hφ_hi⟩,
    bracketRoot_eq_of_hasBatch h (by decide) (hrm _ (by rw [neg_sq, hφ1s]))
      ⟨by push_cast at hφ1_hi ⊢; linarith, by push_cast at hφ1_lo ⊢; linarith⟩,
    bracketRoot_eq_of_hasBatch h (by decide) (hrm _ hφ1s)
      ⟨by simpa using hφ1_lo, by simpa using hφ1_hi⟩⟩
/-- 10-digit isolating-interval & minpoly certificate for `batch64` (`ω(104)..ω(119)`). -/
theorem forall₂_batchRoots_batch64 :
    List.Forall₂ (fun x (e : List ℤ × ℤ × ℤ × ℕ) ↦
        x ∈ cantorRealDegreeSet 6 4 ∧ TauCeti.primitiveMinpoly x = intListToPoly e.1 ∧
          aeval x (intListToPoly e.1) = 0 ∧
          x ∈ Set.Ioo ((e.2.1 : ℝ) / e.2.2.2) ((e.2.2.1 : ℝ) / e.2.2.2))
      (batchRoots batch64) (batchEntries batch64) :=
  forall₂_batchRoots_batchEntries (by omega) checkDegreeBatchBool_batch64
/-- Ordered list of the `119` real algebraic numbers `ω(1)..ω(119)` of Cantor heights `1..6`. -/
noncomputable def cantorListHeight1To6 : List ℝ :=
  batchRoots batch11 ++ batchRoots batch21 ++ batchRoots batch31 ++ batchRoots batch41 ++
    batchRoots batch42 ++ batchRoots batch51 ++ batchRoots batch52 ++ batchRoots batch53 ++
    batchRoots batch61 ++ batchRoots batch62 ++ batchRoots batch63 ++ batchRoots batch64
/-- Unfolding lemma for `cantorListHeight1To6`. -/
theorem cantorListHeight1To6_def :
    cantorListHeight1To6 =
      batchRoots batch11 ++ batchRoots batch21 ++ batchRoots batch31 ++ batchRoots batch41 ++
        batchRoots batch42 ++ batchRoots batch51 ++ batchRoots batch52 ++ batchRoots batch53 ++
        batchRoots batch61 ++ batchRoots batch62 ++ batchRoots batch63 ++ batchRoots batch64 := rfl
/-- The low-height Cantor list `cantorListHeight1To6` contains exactly `119` entries. -/
theorem length_cantorListHeight1To6 : cantorListHeight1To6.length = 119 := by
  rw [cantorListHeight1To6_def]; simp only [List.length_append, ← length_batchEntries]; decide
/-- Union of `cantorRealSet n` over `1 ≤ n ≤ 6` equals the finset of `cantorListHeight1To6`. -/
theorem iUnion_cantorRealSet_one_to_six :
    (⋃ n ∈ Finset.Icc 1 6, cantorRealSet n) = (cantorListHeight1To6.toFinset : Set ℝ) := by
  rw [show Finset.Icc (1 : ℕ) 6 = {1, 2, 3, 4, 5, 6} by decide, iUnion_mem_insert,
    iUnion_mem_insert, iUnion_mem_insert, iUnion_mem_insert, iUnion_mem_insert,
    iUnion_mem_singleton, cantorRealSet_one, cantorRealSet_two, cantorRealSet_three,
    cantorRealSet_four, cantorRealSet_five, cantorRealSet_six, cantorListHeight1To6_def]
  simp only [List.toFinset_append, Finset.coe_union]; ac_rfl
/-- Duplicate-freeness of the 119-entry low-height Cantor list `cantorListHeight1To6`. -/
theorem nodup_cantorListHeight1To6 : cantorListHeight1To6.Nodup := by
  classical
  have hn {a : ℕ} {s : Finset ℕ} (has : a ∉ s) :
      (⋃ x ∈ insert a s, cantorRealSet x).ncard =
        (cantorRealSet a).ncard + (⋃ x ∈ s, cantorRealSet x).ncard := by
    rw [iUnion_mem_insert, Set.ncard_union_eq (Set.disjoint_iUnion₂_right.mpr fun x hx ↦
      cantorRealSet_disjoint_of_ne (ne_of_mem_of_not_mem hx has).symm)
      (finite_cantorRealSet a) (s.finite_toSet.biUnion fun x _ ↦ finite_cantorRealSet x)]
  have hcard : cantorListHeight1To6.toFinset.card = 119 := by
    rw [← Set.ncard_coe_finset, ← iUnion_cantorRealSet_one_to_six,
      show Finset.Icc (1 : ℕ) 6 = {1, 2, 3, 4, 5, 6} by decide, hn (by decide), hn (by decide),
      hn (by decide), hn (by decide), hn (by decide), iUnion_mem_singleton]
    simp only [← phiTotal_def]
    rw [phiTotal_one, phiTotal_two, phiTotal_three, phiTotal_four, phiTotal_five, phiTotal_six]
  exact Multiset.coe_nodup.mp (Multiset.toFinset_card_eq_card_iff_nodup.mp <| by
    rw [List.toFinset_coe, Multiset.coe_card, hcard, length_cantorListHeight1To6])

end ClosedFormsAndIntervals

section Table3Row95Errata

/-- Counterexample and sharp repair for row `c = 95` (`n = 6, k = 3`, `[1, 0, 2, 1]`):
(1) printed `(-, -)` gives `X^3 - 2X - 1 = (X + 1)(X^2 - X - 1)`, reducible over `ℤ` and nonzero on
`(4533976515 / 10^10, 4533976516 / 10^10)`; (2) repaired `(+, -)` gives `X^3 + 2X - 1` with
unique real root `bracketRoot [-1, 2, 0, 1] 4533976515 4533976516 10000000000` in that interval. -/
theorem table3_row95_printed_sign_counterexample :
    (X ^ 3 - C 2 * X - 1 : ℤ[X]) = (X + 1) * (X ^ 2 - X - 1) ∧
      ¬ Irreducible (X ^ 3 - C 2 * X - 1 : ℤ[X]) ∧
      (X ^ 3 - C 2 * X - 1 : ℤ[X]) ∉ cantorPolySet 6 3 ∧
      (∀ x ∈ Set.Ioo ((4533976515 : ℝ) / 10000000000) ((4533976516 : ℝ) / 10000000000),
        aeval x (X ^ 3 - C 2 * X - 1 : ℤ[X]) ≠ 0) ∧
      (X ^ 3 + C 2 * X - 1 : ℤ[X]) ∈ cantorPolySet 6 3 ∧
      {x : ℝ | aeval x (X ^ 3 + C 2 * X - 1 : ℤ[X]) = 0} =
        {bracketRoot [-1, 2, 0, 1] 4533976515 4533976516 10000000000} ∧
      bracketRoot [-1, 2, 0, 1] 4533976515 4533976516 10000000000 ∈
        cantorRealDegreeSet 6 3 ∩
          Set.Ioo ((4533976515 : ℝ) / 10000000000) ((4533976516 : ℝ) / 10000000000) := by
  have hfac : (X ^ 3 - C 2 * X - 1 : ℤ[X]) = (X + 1) * (X ^ 2 - X - 1) := by
    rw [Polynomial.C_ofNat]; ring
  have hnot_irr : ¬ Irreducible (X ^ 3 - C 2 * X - 1 : ℤ[X]) := fun hirr ↦ by
    rcases hirr.isUnit_or_isUnit hfac with hu | hu <;>
      exact absurd (Int.isUnit_iff_natAbs_eq.mp (by
        first | simpa using hu.map (Polynomial.evalRingHom 2)
              | simpa using hu.map (Polynomial.evalRingHom 3))) (by decide)
  have hpoly_eq : intListToPoly [-1, 2, 0, 1] = (X ^ 3 + C 2 * X - 1 : ℤ[X]) := by
    simp only [intListToPoly_cons, intListToPoly_nil, map_neg, map_zero, map_one,
      Polynomial.C_ofNat]; ring
  set r := bracketRoot [-1, 2, 0, 1] 4533976515 4533976516 10000000000
  have h63 := checkDegreeBatchBool_batch63
  have hr_deg := bracketRoot_mem_cantorRealDegreeSet_of_hasBatch (n := 6) (k := 3) (by omega) h63
    (l := [-1, 2, 0, 1]) (p₁ := 4533976515) (p₂ := 4533976516) (q := 10000000000) (by decide)
  have hr_ioo : r ∈ Set.Ioo ((4533976515 : ℝ) / 10000000000) ((4533976516 : ℝ) / 10000000000) := by
    simpa [r] using bracketRoot_mem_Ioo_of_hasBatch h63 (l := [-1, 2, 0, 1])
      (p₁ := 4533976515) (p₂ := 4533976516) (q := 10000000000) (by decide)
  have hr_min := (primitiveMinpoly_bracketRoot_of_hasBatch h63 (l := [-1, 2, 0, 1])
    (p₁ := 4533976515) (p₂ := 4533976516) (q := 10000000000) (by decide)).trans hpoly_eq
  obtain ⟨hr_alg, hr_ht, hr_natdeg⟩ := mem_cantorRealDegreeSet.mp hr_deg
  have hmem_poly : (X ^ 3 + C 2 * X - 1 : ℤ[X]) ∈ cantorPolySet 6 3 := by
    rw [← hr_min, mem_cantorPolySet]
    exact ⟨TauCeti.isPrimitive_primitiveMinpoly r, TauCeti.leadingCoeff_primitiveMinpoly_pos r,
      TauCeti.irreducible_primitiveMinpoly hr_alg,
      (TauCeti.natDegree_primitiveMinpoly r).trans hr_natdeg,
      (cantorHeight_of_isAlgebraic hr_alg).symm.trans hr_ht⟩
  have huniq : {x : ℝ | aeval x (X ^ 3 + C 2 * X - 1 : ℤ[X]) = 0} = {r} := by
    have hspec := checkDegreeBatchBool_entry_spec h63 (l := [-1, 2, 0, 1])
      (bs := [(4533976515, 4533976516, 10000000000)]) (by decide)
      (p₁ := 4533976515) (p₂ := 4533976516) (q := 10000000000) (by simp)
    simpa [hpoly_eq, r] using setOf_aeval_eq_map_bracketRoot
      (hpoly_eq.symm ▸ (mem_cantorPolySet.mp hmem_poly).2.2.1.ne_zero) hspec.2.1
  refine ⟨hfac, hnot_irr, fun h ↦ hnot_irr (mem_cantorPolySet.mp h).2.2.1, ?_, hmem_poly, huniq,
    hr_deg, hr_ioo⟩
  rintro x ⟨hx1, hx2⟩
  rw [Polynomial.C_ofNat]; simp only [map_sub, map_mul, map_pow, map_one, map_ofNat, aeval_X]
  have hx0 : 0 < x := by linarith
  have hx_sq : x ^ 2 < 1 := by nlinarith
  have hxx : x ^ 3 < x := by nlinarith
  linarith

end Table3Row95Errata

end Papers.arxiv_2307_10645
