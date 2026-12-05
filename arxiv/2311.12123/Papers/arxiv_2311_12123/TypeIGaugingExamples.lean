module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christopher Beem, Mario Martone, Matteo
   Sacchi, Palash Singh, Jake Stedman, "Simplifying the Type $A$ Argyres-Douglas Landscape",
   arXiv:2311.12123 (v1), https://arxiv.org/abs/2311.12123. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2311_12123.TypeIEquivalences

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Type I Gauging Benchmarks, 3d Reductions, and Diagrammatic Equivalences

Formalization of the explicit gauging examples (Section 3.3.1, Examples 1--4), their 3d quiver
reduction and Gaiotto--Witten ugly-duality matches, explicit Coulomb branch spectra, and the
diagrammatic two-step decomposition of $D_9(\mathfrak{sl}_{30}, [8, 6, 5^2, 3, 1^3])$
(Section 3.3.2) from Beem--Martone--Sacchi--Singh--Stedman (`arXiv:2311.12123v1`).

## Source correspondence (`main.tex`, `arXiv:2311.12123v1`)

- `subsec:typeIEMCex` (`eq:gaugingex1`--`eq:gaugingex4extra`, `eq:gaugingex1CB`--`eq:gaugingex4CB`,
  L1485--2036): `example1_gauging`, `example2_gauging`, `example3_gauging`,
  `example4_gauging_step1`, `example4_gauging_step2`, `example4_twoStep_gauging`,
  `example4_extra_gauging`, `examples_coulombSpectra`, `example1_3d_reduction`,
  `example2_3d_reduction`, `example3_3d_reduction`.
- `subsec:typeIEMCgen` (`eq:ExNonConjDiag`, L2118--2178): `diagrammatic_D9_sl30_gauging`,
  `diagrammatic_D9_sl30_equivalences`.

## Source notes

None.
-/

public section

namespace Papers.arxiv_2311_12123

open scoped BigOperators

/-! ### 1. Concrete Regular-Puncture Partitions -/

section ExamplePartitions

private def mkPart (N : ℕ) (L : List ℕ) (hpos : ∀ x ∈ L, 0 < x) (hsum : L.sum = N) :
    Nat.Partition N where
  parts := (L : Multiset ℕ)
  parts_pos := fun hx ↦ hpos _ (Multiset.mem_coe.mp hx)
  parts_sum := by simpa using hsum

private def twoOnePart (a b : ℕ) : Nat.Partition (2 * a + b) where
  parts := Multiset.replicate a 2 + Multiset.replicate b 1
  parts_pos := fun hx ↦ by
    rcases Multiset.mem_add.mp hx with h | h <;> rw [(Multiset.mem_replicate.mp h).2] <;> decide
  parts_sum := by simp [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, mul_comm]

/-- Partition `[4, 3^2]` of `10` (Example 1 3d reduction `ρ` partition). -/
def part4_3_2 : Nat.Partition 10 := mkPart 10 [4, 3, 3] (by decide) (by decide)
/-- Parts of `part4_3_2`. -/
theorem part4_3_2_parts : part4_3_2.parts = ([4, 3, 3] : List ℕ) := by rfl

/-- Partition `[2, 1^3]` of `5` (Example 3 3d reduction `ρ` partition). -/
def part2_1_3 : Nat.Partition 5 := mkPart 5 [2, 1, 1, 1] (by decide) (by decide)
/-- Parts of `part2_1_3`. -/
theorem part2_1_3_parts : part2_1_3.parts = ([2, 1, 1, 1] : List ℕ) := by rfl

/-- Partition `[3^2, 2, 1^2]` of `10` (Example 4 extra). -/
def part3_2_2_1_2 : Nat.Partition 10 := mkPart 10 [3, 3, 2, 1, 1] (by decide) (by decide)
/-- Parts of `part3_2_2_1_2`. -/
theorem part3_2_2_1_2_parts : part3_2_2_1_2.parts = ([3, 3, 2, 1, 1] : List ℕ) := by rfl

/-- Partition `[8, 6, 5^2, 3, 1^3]` of `30` (diagrammatic 2-step example). -/
def part8_6_5_2_3_1_3 : Nat.Partition 30 :=
  mkPart 30 [8, 6, 5, 5, 3, 1, 1, 1] (by decide) (by decide)
/-- Parts of `part8_6_5_2_3_1_3`. -/
theorem part8_6_5_2_3_1_3_parts :
    part8_6_5_2_3_1_3.parts = ([8, 6, 5, 5, 3, 1, 1, 1] : List ℕ) := by rfl

/-- Partition `[2^8, 1^3]` of `19`. -/
def part2_8_1_3 : Nat.Partition 19 := twoOnePart 8 3
/-- Parts of `part2_8_1_3`. -/
theorem part2_8_1_3_parts :
    part2_8_1_3.parts = Multiset.replicate 8 2 + Multiset.replicate 3 1 := by rfl

/-- Partition `[3, 2^8, 1^3]` of `22` obtained via `addFullCols 3 1` on `[2^8, 1^3]`. -/
def part3_2_8_1_3 : Nat.Partition 22 := addFullCols 3 1 (by decide) part2_8_1_3
/-- Parts of `part3_2_8_1_3`. -/
theorem part3_2_8_1_3_parts :
    part3_2_8_1_3.parts = {3} + Multiset.replicate 8 2 + Multiset.replicate 3 1 := by
  rw [part3_2_8_1_3, addFullCols_parts, Multiset.replicate_one, part2_8_1_3_parts, add_assoc]

/-- Partition `[2^3, 1^8]` of `14`. -/
def part2_3_1_8 : Nat.Partition 14 := twoOnePart 3 8
/-- Parts of `part2_3_1_8`. -/
theorem part2_3_1_8_parts :
    part2_3_1_8.parts = Multiset.replicate 3 2 + Multiset.replicate 8 1 := by rfl

/-- Partition `[2^{10}, 1^8]` of `28`. -/
def part2_10_1_8 : Nat.Partition 28 := twoOnePart 10 8
/-- Parts of `part2_10_1_8`. -/
theorem part2_10_1_8_parts :
    part2_10_1_8.parts = Multiset.replicate 10 2 + Multiset.replicate 8 1 := by rfl

/-- Partition `[3, 2^{10}, 1^8]` of `31` obtained via `addFullCols 3 1` on `[2^{10}, 1^8]`. -/
def part3_2_10_1_8 : Nat.Partition 31 := addFullCols 3 1 (by decide) part2_10_1_8
/-- Parts of `part3_2_10_1_8`. -/
theorem part3_2_10_1_8_parts :
    part3_2_10_1_8.parts = {3} + Multiset.replicate 10 2 + Multiset.replicate 8 1 := by
  rw [part3_2_10_1_8, addFullCols_parts, Multiset.replicate_one, part2_10_1_8_parts, add_assoc]

/-- Partition `[2^8, 1^{10}]` of `26`. -/
def part2_8_1_10 : Nat.Partition 26 := twoOnePart 8 10
/-- Parts of `part2_8_1_10`. -/
theorem part2_8_1_10_parts :
    part2_8_1_10.parts = Multiset.replicate 8 2 + Multiset.replicate 10 1 := by rfl

/-- Partition `[2, 1^8]` of `10`. -/
def part2_1_8 : Nat.Partition 10 := twoOnePart 1 8
/-- Parts of `part2_1_8`. -/
theorem part2_1_8_parts :
    part2_1_8.parts = ({2} : Multiset ℕ) + Multiset.replicate 8 1 := by
  simp [part2_1_8, twoOnePart]

end ExamplePartitions

/-! ### 2. Explicit Gauging Benchmarks (Examples 1--4 and $D_9(\mathfrak{sl}_{30})$) -/

section GaugingBenchmarks

private theorem inv_of_parts_eq {p M₁ M₂ : ℕ} (hM : M₁ = M₂) (P₁ : Nat.Partition M₁)
    (P₂ : Nat.Partition M₂) (hp' : P₁.parts = P₂.parts) :
    coulombSpectrum p M₁ M₁ P₁ = coulombSpectrum p M₂ M₂ P₂ ∧
      cCentralChargeIR p M₁ M₁ P₁ = cCentralChargeIR p M₂ M₂ P₂ ∧
      aCentralChargeIR p M₁ M₁ P₁ = aCentralChargeIR p M₂ M₂ P₂ ∧
      flavourCentralChargeIR p M₁ M₁ P₁ 1 = flavourCentralChargeIR p M₂ M₂ P₂ 1 := by
  subst hM; obtain rfl := Nat.Partition.ext hp'; exact ⟨rfl, rfl, rfl, rfl⟩

/-- **Example 1** (`eq:gaugingex1`, `eq:ccmatchex1`, L1544--1568):
$D_6(\mathfrak{sl}_4, [1^4]) \cong D_3(\mathfrak{sl}_{10}, [2^4, 1^2]) \leftarrow \mathfrak{su}(2)
\rightarrow D_3(\mathfrak{sl}_2, [1^2])$. -/
theorem example1_gauging :
    let Y := TauCeti.Nat.Partition.ones 4
    let hY : ∀ y ∈ Y.parts, y ≤ 6 := fun y hy ↦ by
      rw [TauCeti.Nat.Partition.ones_parts] at hy; rw [Multiset.eq_of_mem_replicate hy]; omega
    rGauge 6 4 Y = 2 ∧ yTildeZeroCount 3 Y = 0 ∧
      (gaugingTopPartition 6 4 Y hY).parts = part2_4_1_2.parts ∧
      (gaugingBotPartition 6 4 Y hY).parts = (TauCeti.Nat.Partition.ones 2).parts ∧
      coulombSpectrum 6 4 4 Y = coulombSpectrum 3 10 10 part2_4_1_2 +
        coulombSpectrum 3 2 2 (TauCeti.Nat.Partition.ones 2) + vectorMultipletCB 2 ∧
      cCentralChargeIR 6 4 4 Y = 37 / 6 ∧ aCentralChargeIR 6 4 4 Y = 47 / 8 ∧
      cCentralChargeIR 3 10 10 part2_4_1_2 = 31 / 6 ∧
      aCentralChargeIR 3 10 10 part2_4_1_2 = 115 / 24 ∧
      cCentralChargeIR 3 2 2 (TauCeti.Nat.Partition.ones 2) = 1 / 2 ∧
      aCentralChargeIR 3 2 2 (TauCeti.Nat.Partition.ones 2) = 11 / 24 ∧
      flavourCentralChargeIR 3 10 10 part2_4_1_2 1 +
        flavourCentralChargeIR 3 2 2 (TauCeti.Nat.Partition.ones 2) 1 - 8 = 0 := by
  intro Y hY
  have hr : rGauge 6 4 Y = 2 := by rw [rGauge_def, boxesUpToCol_ones]; decide
  have hN0 : yTildeZeroCount 3 Y = 0 := by
    rw [yTildeZeroCount_def, TauCeti.Nat.Partition.ones_parts]; decide
  have hT : (gaugingTopPartition 6 4 Y hY).parts = part2_4_1_2.parts := by
    rw [gaugingTopPartition_parts, part2_4_1_2_parts, yTildePosParts_def,
      TauCeti.Nat.Partition.ones_parts, hr]
    decide
  have hB : (gaugingBotPartition 6 4 Y hY).parts = (TauCeti.Nat.Partition.ones 2).parts := by
    rw [gaugingBotPartition_parts, yTildeNegParts_def, hr, TauCeti.Nat.Partition.ones_parts,
      show 6 / Nat.gcd 6 4 = 3 by decide,
      Multiset.filter_eq_nil.mpr (fun x hx ↦ by rw [Multiset.eq_of_mem_replicate hx]; decide),
      Multiset.map_zero, zero_add, ← TauCeti.Nat.Partition.ones_parts]
  obtain ⟨hcbT, hcT, haT, hkT⟩ := inv_of_parts_eq (p := 3)
    (by rw [gaugingTopSize_def, TauCeti.Nat.Partition.ones_parts]; decide :
      gaugingTopSize 6 4 Y = 10) _ part2_4_1_2 hT
  obtain ⟨hcbB, hcB, haB, hkB⟩ := inv_of_parts_eq (p := 3)
    (by rw [gaugingBotSize_def]; decide : gaugingBotSize 6 4 = 2)
    _ (TauCeti.Nat.Partition.ones 2) hB
  have hcb := gauging_coulombSpectrum_eq (p := 6) (N := 4) (by decide) (by decide) Y hY
  have hc := gauging_cCentralCharge_eq (p := 6) (N := 4) (by decide) (by decide) (by decide) Y hY
    (by omega)
  have ha := gauging_aCentralCharge_eq (p := 6) (N := 4) (by decide) (by decide) (by decide) Y hY
    (by omega)
  have hbeta := gauging_beta_cancellation (p := 6) (N := 4) (by decide) (by decide) Y hY
  have hex := example1_centralCharges
  have hD32_c : cCentralChargeIR 3 2 2 (TauCeti.Nat.Partition.ones 2) = 1 / 2 := by
    rw [cCentralChargeIR_ones, cCentralChargeUV_typeI_eq (by decide) (by decide)]
    have hgcd : Nat.gcd 3 2 = 1 := by decide
    have hrk : adRank 3 2 2 (TauCeti.Nat.Partition.ones 2) = 1 := by
      have := adRank_typeI_ones (p := 3) (N := 2) (by decide) (by decide); omega
    rw [hrk]; norm_num
  have hD32_a : aCentralChargeIR 3 2 2 (TauCeti.Nat.Partition.ones 2) = 11 / 24 := by
    have hca := c_sub_a_IR_typeI (p := 3) (N := 2) (by decide) (by decide)
      (TauCeti.Nat.Partition.ones 2)
    have hsq : ((TauCeti.Nat.Partition.ones 2).conjugate.parts.map (· ^ 2)).sum = 4 := by
      rw [Nat.Partition.sum_map_conjugate_parts _ (· ^ 2) (by norm_num)
        (fun _ ↦ Nat.Partition.le_of_mem_parts), TauCeti.Nat.Partition.ones_parts]
      decide
    rw [hsq, hD32_c, aCentralChargeIR_ones] at hca; norm_num at hca
    rw [aCentralChargeIR_ones]; linarith
  have hcb' : coulombSpectrum 6 4 4 Y = coulombSpectrum 3 10 10 part2_4_1_2 +
      coulombSpectrum 3 2 2 (TauCeti.Nat.Partition.ones 2) + vectorMultipletCB 2 := by
    rw [show 6 / Nat.gcd 6 4 = 3 by decide, show (Nat.gcd 6 4 - 1) * 3 = 3 by decide, hr, hcbT,
      hcbB] at hcb
    exact hcb
  have hc' : cCentralChargeIR 6 4 4 Y = 37 / 6 := by rw [cCentralChargeIR_ones]; exact hex.1
  have ha' : aCentralChargeIR 6 4 4 Y = 47 / 8 := by rw [aCentralChargeIR_ones]; exact hex.2.1
  have htop_c : cCentralChargeIR 3 10 10 part2_4_1_2 = 31 / 6 := by
    rw [show 6 / Nat.gcd 6 4 = 3 by decide, show (Nat.gcd 6 4 - 1) * 3 = 3 by decide, hr, hN0,
      hcT, hcB, hc', hD32_c, cVector_def, cFundHyper_def] at hc; norm_num at hc; linarith
  have htop_a : aCentralChargeIR 3 10 10 part2_4_1_2 = 115 / 24 := by
    rw [show 6 / Nat.gcd 6 4 = 3 by decide, show (Nat.gcd 6 4 - 1) * 3 = 3 by decide, hr, hN0,
      haT, haB, ha', hD32_a, aVector_def, aFundHyper_def] at ha; norm_num at ha; linarith
  refine ⟨hr, hN0, hT, hB, hcb', hc', ha', htop_c, htop_a, hD32_c, hD32_a, ?_⟩
  rw [show 6 / Nat.gcd 6 4 = 3 by decide, show (Nat.gcd 6 4 - 1) * 3 = 3 by decide, hr, hN0,
    hkT, hkB, flavourCentralChargeIR_ones] at hbeta
  norm_num at hbeta; rw [flavourCentralChargeIR_ones]; linarith

/-- **Example 2** (`eq:gaugingex2`, `eq:ccmatchex2`, L1629--1656):
$D_6(\mathfrak{sl}_4, [3, 1]) \cong D_3(\mathfrak{sl}_4, [2, 1^2]) \leftarrow \mathfrak{su}(2) +
1\mathrm{F} \rightarrow D_3(\mathfrak{sl}_2, [1^2])$. -/
theorem example2_gauging :
    let hY : ∀ y ∈ part3_1.parts, y ≤ 6 := by rw [part3_1_parts]; decide
    rGauge 6 4 part3_1 = 2 ∧ yTildeZeroCount 3 part3_1 = 1 ∧
      (gaugingTopPartition 6 4 part3_1 hY).parts = part2_1_2.parts ∧
      (gaugingBotPartition 6 4 part3_1 hY).parts = (TauCeti.Nat.Partition.ones 2).parts ∧
      coulombSpectrum 6 4 4 part3_1 = coulombSpectrum 3 4 4 part2_1_2 +
        coulombSpectrum 3 2 2 (TauCeti.Nat.Partition.ones 2) + vectorMultipletCB 2 ∧
      cCentralChargeIR 6 4 4 part3_1 = 7 / 3 ∧ aCentralChargeIR 6 4 4 part3_1 = 9 / 4 ∧
      cCentralChargeIR 3 4 4 part2_1_2 = 7 / 6 ∧ aCentralChargeIR 3 4 4 part2_1_2 = 13 / 12 ∧
      flavourCentralChargeIR 3 4 4 part2_1_2 1 = 10 / 3 ∧
      flavourCentralChargeIR 3 4 4 part2_1_2 1 +
        flavourCentralChargeIR 3 2 2 (TauCeti.Nat.Partition.ones 2) 1 + 2 - 8 = 0 := by
  intro hY
  have hr : rGauge 6 4 part3_1 = 2 := by rw [rGauge_def, boxesUpToCol_def, part3_1_parts]; decide
  have hN0 : yTildeZeroCount 3 part3_1 = 1 := by rw [yTildeZeroCount_def, part3_1_parts]; decide
  have hT : (gaugingTopPartition 6 4 part3_1 hY).parts = part2_1_2.parts := by
    rw [gaugingTopPartition_parts, part2_1_2_parts, yTildePosParts_def, part3_1_parts, hr]; decide
  have hB : (gaugingBotPartition 6 4 part3_1 hY).parts = (TauCeti.Nat.Partition.ones 2).parts := by
    rw [gaugingBotPartition_parts, yTildeNegParts_def, part3_1_parts,
      TauCeti.Nat.Partition.ones_parts, hr]
    decide
  obtain ⟨hcbT, hcT, haT, hkT⟩ := inv_of_parts_eq (p := 3)
    (by rw [gaugingTopSize_def, part3_1_parts]; decide : gaugingTopSize 6 4 part3_1 = 4)
    _ part2_1_2 hT
  obtain ⟨hcbB, hcB, haB, hkB⟩ := inv_of_parts_eq (p := 3)
    (by rw [gaugingBotSize_def]; decide : gaugingBotSize 6 4 = 2)
    _ (TauCeti.Nat.Partition.ones 2) hB
  have hcb := gauging_coulombSpectrum_eq (p := 6) (N := 4) (by decide) (by decide) part3_1 hY
  have hc := gauging_cCentralCharge_eq (p := 6) (N := 4) (by decide) (by decide) (by decide)
    part3_1 hY (by omega)
  have ha := gauging_aCentralCharge_eq (p := 6) (N := 4) (by decide) (by decide) (by decide)
    part3_1 hY (by omega)
  have hbeta := gauging_beta_cancellation (p := 6) (N := 4) (by decide) (by decide) part3_1 hY
  have hex1 := example1_gauging; have hex2 := example2_centralCharges
  have hcb' : coulombSpectrum 6 4 4 part3_1 = coulombSpectrum 3 4 4 part2_1_2 +
      coulombSpectrum 3 2 2 (TauCeti.Nat.Partition.ones 2) + vectorMultipletCB 2 := by
    rw [show 6 / Nat.gcd 6 4 = 3 by decide, show (Nat.gcd 6 4 - 1) * 3 = 3 by decide, hr, hcbT,
      hcbB] at hcb
    exact hcb
  have htop_c : cCentralChargeIR 3 4 4 part2_1_2 = 7 / 6 := by
    rw [show 6 / Nat.gcd 6 4 = 3 by decide, show (Nat.gcd 6 4 - 1) * 3 = 3 by decide, hr, hN0,
      hcT, hcB, hex2.1, hex1.2.2.2.2.2.2.2.2.2.1, cVector_def, cFundHyper_def] at hc
    norm_num at hc; linarith
  have htop_a : aCentralChargeIR 3 4 4 part2_1_2 = 13 / 12 := by
    rw [show 6 / Nat.gcd 6 4 = 3 by decide, show (Nat.gcd 6 4 - 1) * 3 = 3 by decide, hr, hN0,
      haT, haB, hex2.2, hex1.2.2.2.2.2.2.2.2.2.2.1, aVector_def, aFundHyper_def] at ha
    norm_num at ha; linarith
  have hk1 : flavourCentralChargeIR 3 4 4 part2_1_2 1 = 10 / 3 := by
    rw [flavourCentralChargeIR_typeI_one, part2_1_2_parts]; norm_num
  refine ⟨hr, hN0, hT, hB, hcb', hex2.1, hex2.2, htop_c, htop_a, hk1, ?_⟩
  rw [show 6 / Nat.gcd 6 4 = 3 by decide, show (Nat.gcd 6 4 - 1) * 3 = 3 by decide, hr, hN0,
    hkT, hkB, flavourCentralChargeIR_ones] at hbeta
  norm_num at hbeta; rw [flavourCentralChargeIR_ones]; linarith

/-- **Example 3** (`eq:gaugingex3`, `eq:ccmatchex3`, L1801--1828):
$D_8(\mathfrak{sl}_6, [5, 1]) \cong D_4(\mathfrak{sl}_5, [3, 1^2]) \leftarrow \mathfrak{su}(2)
\rightarrow D_4(\mathfrak{sl}_3, [1^3])$. -/
theorem example3_gauging :
    let hY : ∀ y ∈ part5_1.parts, y ≤ 8 := by rw [part5_1_parts]; decide
    rGauge 8 6 part5_1 = 2 ∧ yTildeZeroCount 4 part5_1 = 0 ∧
      (gaugingTopPartition 8 6 part5_1 hY).parts = part3_1_2.parts ∧
      (gaugingBotPartition 8 6 part5_1 hY).parts = (TauCeti.Nat.Partition.ones 3).parts ∧
      coulombSpectrum 8 6 6 part5_1 = coulombSpectrum 4 5 5 part3_1_2 +
        coulombSpectrum 4 3 3 (TauCeti.Nat.Partition.ones 3) + vectorMultipletCB 2 ∧
      cCentralChargeIR 8 6 6 part5_1 = 25 / 6 ∧ aCentralChargeIR 8 6 6 part5_1 = 49 / 12 ∧
      cCentralChargeIR 4 5 5 part3_1_2 = 5 / 3 ∧ aCentralChargeIR 4 5 5 part3_1_2 = 19 / 12 ∧
      cCentralChargeIR 4 3 3 (TauCeti.Nat.Partition.ones 3) = 2 ∧
      aCentralChargeIR 4 3 3 (TauCeti.Nat.Partition.ones 3) = 15 / 8 ∧
      flavourCentralChargeIR 4 5 5 part3_1_2 1 +
        flavourCentralChargeIR 4 3 3 (TauCeti.Nat.Partition.ones 3) 1 - 8 = 0 := by
  intro hY
  have hr : rGauge 8 6 part5_1 = 2 := by rw [rGauge_def, boxesUpToCol_def, part5_1_parts]; decide
  have hN0 : yTildeZeroCount 4 part5_1 = 0 := by rw [yTildeZeroCount_def, part5_1_parts]; decide
  have hT : (gaugingTopPartition 8 6 part5_1 hY).parts = part3_1_2.parts := by
    rw [gaugingTopPartition_parts, part3_1_2_parts, yTildePosParts_def, part5_1_parts, hr]; decide
  have hB : (gaugingBotPartition 8 6 part5_1 hY).parts = (TauCeti.Nat.Partition.ones 3).parts := by
    rw [gaugingBotPartition_parts, yTildeNegParts_def, part5_1_parts,
      TauCeti.Nat.Partition.ones_parts, hr]
    decide
  obtain ⟨hcbT, hcT, haT, hkT⟩ := inv_of_parts_eq (p := 4)
    (by rw [gaugingTopSize_def, part5_1_parts]; decide : gaugingTopSize 8 6 part5_1 = 5)
    _ part3_1_2 hT
  obtain ⟨hcbB, hcB, haB, hkB⟩ := inv_of_parts_eq (p := 4)
    (by rw [gaugingBotSize_def]; decide : gaugingBotSize 8 6 = 3)
    _ (TauCeti.Nat.Partition.ones 3) hB
  have hcb := gauging_coulombSpectrum_eq (p := 8) (N := 6) (by decide) (by decide) part5_1 hY
  have hc := gauging_cCentralCharge_eq (p := 8) (N := 6) (by decide) (by decide) (by decide)
    part5_1 hY (by omega)
  have ha := gauging_aCentralCharge_eq (p := 8) (N := 6) (by decide) (by decide) (by decide)
    part5_1 hY (by omega)
  have hbeta := gauging_beta_cancellation (p := 8) (N := 6) (by decide) (by decide) part5_1 hY
  have hex3 := example3_centralCharges
  have hD43_c : cCentralChargeIR 4 3 3 (TauCeti.Nat.Partition.ones 3) = 2 := by
    rw [cCentralChargeIR_ones, cCentralChargeUV_typeI_eq (by decide) (by decide)]
    have hgcd : Nat.gcd 4 3 = 1 := by decide
    have hrk : adRank 4 3 3 (TauCeti.Nat.Partition.ones 3) = 3 := by
      have := adRank_typeI_ones (p := 4) (N := 3) (by decide) (by decide); omega
    rw [hrk]; norm_num
  have hD43_a : aCentralChargeIR 4 3 3 (TauCeti.Nat.Partition.ones 3) = 15 / 8 := by
    have hca := c_sub_a_IR_typeI (p := 4) (N := 3) (by decide) (by decide)
      (TauCeti.Nat.Partition.ones 3)
    have hsq : ((TauCeti.Nat.Partition.ones 3).conjugate.parts.map (· ^ 2)).sum = 9 := by
      rw [Nat.Partition.sum_map_conjugate_parts _ (· ^ 2) (by norm_num)
        (fun _ ↦ Nat.Partition.le_of_mem_parts), TauCeti.Nat.Partition.ones_parts]
      decide
    rw [hsq, hD43_c, aCentralChargeIR_ones] at hca; norm_num at hca
    rw [aCentralChargeIR_ones]; linarith
  have hcb' : coulombSpectrum 8 6 6 part5_1 = coulombSpectrum 4 5 5 part3_1_2 +
      coulombSpectrum 4 3 3 (TauCeti.Nat.Partition.ones 3) + vectorMultipletCB 2 := by
    rw [show 8 / Nat.gcd 8 6 = 4 by decide, show (Nat.gcd 8 6 - 1) * 4 = 4 by decide, hr, hcbT,
      hcbB] at hcb
    exact hcb
  have htop_c : cCentralChargeIR 4 5 5 part3_1_2 = 5 / 3 := by
    rw [show 8 / Nat.gcd 8 6 = 4 by decide, show (Nat.gcd 8 6 - 1) * 4 = 4 by decide, hr, hN0,
      hcT, hcB, hex3.1, hD43_c, cVector_def, cFundHyper_def] at hc; norm_num at hc; linarith
  have htop_a : aCentralChargeIR 4 5 5 part3_1_2 = 19 / 12 := by
    rw [show 8 / Nat.gcd 8 6 = 4 by decide, show (Nat.gcd 8 6 - 1) * 4 = 4 by decide, hr, hN0,
      haT, haB, hex3.2.1, hD43_a, aVector_def, aFundHyper_def] at ha; norm_num at ha; linarith
  refine ⟨hr, hN0, hT, hB, hcb', hex3.1, hex3.2.1, htop_c, htop_a, hD43_c, hD43_a, ?_⟩
  rw [show 8 / Nat.gcd 8 6 = 4 by decide, show (Nat.gcd 8 6 - 1) * 4 = 4 by decide, hr, hN0,
    hkT, hkB, flavourCentralChargeIR_ones] at hbeta
  norm_num at hbeta; rw [flavourCentralChargeIR_ones]; linarith

/-- **Example 4 (step 1)** (`eq:gaugingex4part`, `eq:ccmatchex4part`, L1953--1980):
$D_8(\mathfrak{sl}_4, [2, 1^2]) \cong D_2(\mathfrak{sl}_5, [1^5]) \leftarrow \mathfrak{su}(3) +
1\mathrm{F} \rightarrow D_6(\mathfrak{sl}_3, [1^3])$. -/
theorem example4_gauging_step1 :
    let hY : ∀ y ∈ part2_1_2.parts, y ≤ 8 := by rw [part2_1_2_parts]; decide
    rGauge 8 4 part2_1_2 = 3 ∧ yTildeZeroCount 2 part2_1_2 = 1 ∧
      (gaugingTopPartition 8 4 part2_1_2 hY).parts = (TauCeti.Nat.Partition.ones 5).parts ∧
      (gaugingBotPartition 8 4 part2_1_2 hY).parts = (TauCeti.Nat.Partition.ones 3).parts ∧
      coulombSpectrum 8 4 4 part2_1_2 = coulombSpectrum 2 5 5 (TauCeti.Nat.Partition.ones 5) +
        coulombSpectrum 6 3 3 (TauCeti.Nat.Partition.ones 3) + vectorMultipletCB 3 ∧
      cCentralChargeIR 8 4 4 part2_1_2 = 27 / 4 ∧ aCentralChargeIR 8 4 4 part2_1_2 = 13 / 2 ∧
      cCentralChargeIR 2 5 5 (TauCeti.Nat.Partition.ones 5) = 2 ∧
      aCentralChargeIR 2 5 5 (TauCeti.Nat.Partition.ones 5) = 7 / 4 ∧
      flavourCentralChargeIR 2 5 5 (TauCeti.Nat.Partition.ones 5) 1 = 5 ∧
      flavourCentralChargeIR 6 3 3 (TauCeti.Nat.Partition.ones 3) 1 = 5 := by
  intro hY
  have hr : rGauge 8 4 part2_1_2 = 3 := by
    rw [rGauge_def, boxesUpToCol_def, part2_1_2_parts]; decide
  have hN0 : yTildeZeroCount 2 part2_1_2 = 1 := by
    rw [yTildeZeroCount_def, part2_1_2_parts]; decide
  have hT : (gaugingTopPartition 8 4 part2_1_2 hY).parts =
      (TauCeti.Nat.Partition.ones 5).parts := by
    rw [gaugingTopPartition_parts, yTildePosParts_def, part2_1_2_parts,
      TauCeti.Nat.Partition.ones_parts, hr]
    decide
  have hB : (gaugingBotPartition 8 4 part2_1_2 hY).parts =
      (TauCeti.Nat.Partition.ones 3).parts := by
    rw [gaugingBotPartition_parts, yTildeNegParts_def, part2_1_2_parts,
      TauCeti.Nat.Partition.ones_parts, hr]
    decide
  obtain ⟨hcbT, hcT, haT, _⟩ := inv_of_parts_eq (p := 2)
    (by rw [gaugingTopSize_def, part2_1_2_parts]; decide : gaugingTopSize 8 4 part2_1_2 = 5)
    _ (TauCeti.Nat.Partition.ones 5) hT
  obtain ⟨hcbB, hcB, haB, _⟩ := inv_of_parts_eq (p := 6)
    (by rw [gaugingBotSize_def]; decide : gaugingBotSize 8 4 = 3)
    _ (TauCeti.Nat.Partition.ones 3) hB
  have hcb := gauging_coulombSpectrum_eq (p := 8) (N := 4) (by decide) (by decide) part2_1_2 hY
  have hc := gauging_cCentralCharge_eq (p := 8) (N := 4) (by decide) (by decide) (by decide)
    part2_1_2 hY (by omega)
  have ha := gauging_aCentralCharge_eq (p := 8) (N := 4) (by decide) (by decide) (by decide)
    part2_1_2 hY (by omega)
  have hex4 := example4_centralCharges
  have hcb' : coulombSpectrum 8 4 4 part2_1_2 =
      coulombSpectrum 2 5 5 (TauCeti.Nat.Partition.ones 5) +
      coulombSpectrum 6 3 3 (TauCeti.Nat.Partition.ones 3) + vectorMultipletCB 3 := by
    rw [show 8 / Nat.gcd 8 4 = 2 by decide, show (Nat.gcd 8 4 - 1) * 2 = 6 by decide, hr, hcbT,
      hcbB] at hcb
    exact hcb
  have hD25_c : cCentralChargeIR 2 5 5 (TauCeti.Nat.Partition.ones 5) = 2 := by
    rw [show 8 / Nat.gcd 8 4 = 2 by decide, show (Nat.gcd 8 4 - 1) * 2 = 6 by decide, hr, hN0,
      hcT, hcB, cCentralChargeIR_ones (p := 6), hex4.1, hex4.2.2.1, cVector_def,
      cFundHyper_def] at hc
    norm_num at hc; rw [cCentralChargeIR_ones]; linarith
  have hD25_a : aCentralChargeIR 2 5 5 (TauCeti.Nat.Partition.ones 5) = 7 / 4 := by
    rw [show 8 / Nat.gcd 8 4 = 2 by decide, show (Nat.gcd 8 4 - 1) * 2 = 6 by decide, hr, hN0,
      haT, haB, aCentralChargeIR_ones (p := 6), hex4.2.1, hex4.2.2.2, aVector_def,
      aFundHyper_def] at ha
    norm_num at ha; rw [aCentralChargeIR_ones]; linarith
  refine ⟨hr, hN0, hT, hB, hcb', hex4.1, hex4.2.1, hD25_c, hD25_a, ?_, ?_⟩
  · rw [flavourCentralChargeIR_ones, flavourCentralChargeUV_def]; norm_num
  · rw [flavourCentralChargeIR_ones, flavourCentralChargeUV_def]; norm_num

/-- **Example 4 (step 2)** (`eq:gaugingex4part2`, L1986--2016):
$D_6(\mathfrak{sl}_3, [1^3]) \cong D_2(\mathfrak{sl}_5, [1^5]) \leftarrow \mathfrak{su}(2)
\rightarrow D_4(\mathfrak{sl}_2, [1^2])$. -/
theorem example4_gauging_step2 :
    let Y := TauCeti.Nat.Partition.ones 3
    let hY : ∀ y ∈ Y.parts, y ≤ 6 := fun y hy ↦ by
      rw [TauCeti.Nat.Partition.ones_parts] at hy; rw [Multiset.eq_of_mem_replicate hy]; omega
    rGauge 6 3 Y = 2 ∧ yTildeZeroCount 2 Y = 0 ∧
      (gaugingTopPartition 6 3 Y hY).parts = (TauCeti.Nat.Partition.ones 5).parts ∧
      (gaugingBotPartition 6 3 Y hY).parts = (TauCeti.Nat.Partition.ones 2).parts ∧
      coulombSpectrum 6 3 3 Y = coulombSpectrum 2 5 5 (TauCeti.Nat.Partition.ones 5) +
        coulombSpectrum 4 2 2 (TauCeti.Nat.Partition.ones 2) + vectorMultipletCB 2 ∧
      cCentralChargeIR 4 2 2 (TauCeti.Nat.Partition.ones 2) = 2 / 3 ∧
      aCentralChargeIR 4 2 2 (TauCeti.Nat.Partition.ones 2) = 7 / 12 ∧
      flavourCentralChargeIR 4 2 2 (TauCeti.Nat.Partition.ones 2) 1 = 3 := by
  intro Y hY
  have hr : rGauge 6 3 Y = 2 := by rw [rGauge_def, boxesUpToCol_ones]; decide
  have hN0 : yTildeZeroCount 2 Y = 0 := by
    rw [yTildeZeroCount_def, TauCeti.Nat.Partition.ones_parts]; decide
  have hT : (gaugingTopPartition 6 3 Y hY).parts = (TauCeti.Nat.Partition.ones 5).parts := by
    rw [gaugingTopPartition_parts, yTildePosParts_def, hr, TauCeti.Nat.Partition.ones_parts,
      show 6 / Nat.gcd 6 3 = 2 by decide,
      Multiset.filter_eq_self.mpr (fun x hx ↦ by rw [Multiset.eq_of_mem_replicate hx]; decide),
      Multiset.map_replicate, show 2 - 1 = 1 by decide, ← Multiset.replicate_add,
      show (3 : ℕ) + 2 = 5 by decide, ← TauCeti.Nat.Partition.ones_parts]
  have hB : (gaugingBotPartition 6 3 Y hY).parts = (TauCeti.Nat.Partition.ones 2).parts := by
    rw [gaugingBotPartition_parts, yTildeNegParts_def, hr, TauCeti.Nat.Partition.ones_parts,
      show 6 / Nat.gcd 6 3 = 2 by decide,
      Multiset.filter_eq_nil.mpr (fun x hx ↦ by rw [Multiset.eq_of_mem_replicate hx]; decide),
      Multiset.map_zero, zero_add, ← TauCeti.Nat.Partition.ones_parts]
  obtain ⟨hcbT, hcT, haT, _⟩ := inv_of_parts_eq (p := 2)
    (by rw [gaugingTopSize_def, TauCeti.Nat.Partition.ones_parts]; decide :
      gaugingTopSize 6 3 Y = 5) _ (TauCeti.Nat.Partition.ones 5) hT
  obtain ⟨hcbB, hcB, haB, _⟩ := inv_of_parts_eq (p := 4)
    (by rw [gaugingBotSize_def]; decide : gaugingBotSize 6 3 = 2)
    _ (TauCeti.Nat.Partition.ones 2) hB
  have hcb := gauging_coulombSpectrum_eq (p := 6) (N := 3) (by decide) (by decide) Y hY
  have hc := gauging_cCentralCharge_eq (p := 6) (N := 3) (by decide) (by decide) (by decide) Y hY
    (by omega)
  have ha := gauging_aCentralCharge_eq (p := 6) (N := 3) (by decide) (by decide) (by decide) Y hY
    (by omega)
  have hex4 := example4_centralCharges; have hs1 := example4_gauging_step1
  have hcb' : coulombSpectrum 6 3 3 Y = coulombSpectrum 2 5 5 (TauCeti.Nat.Partition.ones 5) +
      coulombSpectrum 4 2 2 (TauCeti.Nat.Partition.ones 2) + vectorMultipletCB 2 := by
    rw [show 6 / Nat.gcd 6 3 = 2 by decide, show (Nat.gcd 6 3 - 1) * 2 = 4 by decide, hr, hcbT,
      hcbB] at hcb
    exact hcb
  have hD42_c : cCentralChargeIR 4 2 2 (TauCeti.Nat.Partition.ones 2) = 2 / 3 := by
    rw [show 6 / Nat.gcd 6 3 = 2 by decide, show (Nat.gcd 6 3 - 1) * 2 = 4 by decide, hr, hN0,
      hcT, hcB, cCentralChargeIR_ones, hex4.2.2.1, hs1.2.2.2.2.2.2.2.1, cVector_def,
      cFundHyper_def] at hc
    norm_num at hc; rw [cCentralChargeIR_ones]; linarith
  have hD42_a : aCentralChargeIR 4 2 2 (TauCeti.Nat.Partition.ones 2) = 7 / 12 := by
    rw [show 6 / Nat.gcd 6 3 = 2 by decide, show (Nat.gcd 6 3 - 1) * 2 = 4 by decide, hr, hN0,
      haT, haB, aCentralChargeIR_ones, hex4.2.2.2, hs1.2.2.2.2.2.2.2.2.1, aVector_def,
      aFundHyper_def] at ha
    norm_num at ha; rw [aCentralChargeIR_ones]; linarith
  refine ⟨hr, hN0, hT, hB, hcb', hD42_c, hD42_a, ?_⟩
  rw [flavourCentralChargeIR_ones, flavourCentralChargeUV_def]; norm_num

/-- **Example 4 (combined two-step decomposition)** (`eq:gaugingex4`, L2022--2026):
$D_8(\mathfrak{sl}_4, [2, 1^2]) \cong D_2(\mathfrak{sl}_5, [1^5]) \leftarrow (\mathfrak{su}(3) +
1\mathrm{F}) \rightarrow D_2(\mathfrak{sl}_5, [1^5]) \leftarrow \mathfrak{su}(2) \rightarrow
D_4(\mathfrak{sl}_2, [1^2])$. -/
theorem example4_twoStep_gauging :
    coulombSpectrum 8 4 4 part2_1_2 =
      2 • coulombSpectrum 2 5 5 (TauCeti.Nat.Partition.ones 5) +
        coulombSpectrum 4 2 2 (TauCeti.Nat.Partition.ones 2) +
        vectorMultipletCB 3 + vectorMultipletCB 2 ∧
      cCentralChargeIR 8 4 4 part2_1_2 =
        2 * cCentralChargeIR 2 5 5 (TauCeti.Nat.Partition.ones 5) +
          cCentralChargeIR 4 2 2 (TauCeti.Nat.Partition.ones 2) +
          cVector 3 + cFundHyper 1 3 + cVector 2 ∧
      aCentralChargeIR 8 4 4 part2_1_2 =
        2 * aCentralChargeIR 2 5 5 (TauCeti.Nat.Partition.ones 5) +
          aCentralChargeIR 4 2 2 (TauCeti.Nat.Partition.ones 2) +
          aVector 3 + aFundHyper 1 3 + aVector 2 := by
  rcases example4_gauging_step1 with ⟨_, _, _, _, hcb1, hc84, ha84, hc25, ha25, _, _⟩
  rcases example4_gauging_step2 with ⟨_, _, _, _, hcb2, hc42, ha42, _⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [hcb1, hcb2, two_smul]; abel
  · simp only [hc84, hc25, hc42, cVector_def, cFundHyper_def]; norm_num
  · simp only [ha84, ha25, ha42, aVector_def, aFundHyper_def]; norm_num

/-- **Example 4 (extra)** (`eq:gaugingex4extra`, L2030):
$D_4(\mathfrak{sl}_{10}, [3^2, 2, 1^2]) \cong D_2(\mathfrak{sl}_5, [1^5]) \leftarrow
\mathfrak{su}(3) + 1\mathrm{F} \rightarrow D_2(\mathfrak{sl}_5, [1^5])$. -/
theorem example4_extra_gauging :
    let hY : ∀ y ∈ part3_2_2_1_2.parts, y ≤ 4 := by rw [part3_2_2_1_2_parts]; decide
    rGauge 4 10 part3_2_2_1_2 = 3 ∧ yTildeZeroCount 2 part3_2_2_1_2 = 1 ∧
      (gaugingTopPartition 4 10 part3_2_2_1_2 hY).parts = (TauCeti.Nat.Partition.ones 5).parts ∧
      (gaugingBotPartition 4 10 part3_2_2_1_2 hY).parts = (TauCeti.Nat.Partition.ones 5).parts ∧
      cCentralChargeIR 4 10 10 part3_2_2_1_2 = 67 / 12 ∧
      aCentralChargeIR 4 10 10 part3_2_2_1_2 = 127 / 24 := by
  intro hY
  have hr : rGauge 4 10 part3_2_2_1_2 = 3 := by
    rw [rGauge_def, boxesUpToCol_def, part3_2_2_1_2_parts]; decide
  have hN0 : yTildeZeroCount 2 part3_2_2_1_2 = 1 := by
    rw [yTildeZeroCount_def, part3_2_2_1_2_parts]; decide
  have hT : (gaugingTopPartition 4 10 part3_2_2_1_2 hY).parts =
      (TauCeti.Nat.Partition.ones 5).parts := by
    rw [gaugingTopPartition_parts, yTildePosParts_def, part3_2_2_1_2_parts,
      TauCeti.Nat.Partition.ones_parts, hr]
    decide
  have hB : (gaugingBotPartition 4 10 part3_2_2_1_2 hY).parts =
      (TauCeti.Nat.Partition.ones 5).parts := by
    rw [gaugingBotPartition_parts, yTildeNegParts_def, part3_2_2_1_2_parts,
      TauCeti.Nat.Partition.ones_parts, hr]
    decide
  obtain ⟨_, hcT, haT, _⟩ := inv_of_parts_eq (p := 2)
    (by rw [gaugingTopSize_def, part3_2_2_1_2_parts]; decide :
      gaugingTopSize 4 10 part3_2_2_1_2 = 5) _ (TauCeti.Nat.Partition.ones 5) hT
  obtain ⟨_, hcB, haB, _⟩ := inv_of_parts_eq (p := 2)
    (by rw [gaugingBotSize_def]; decide : gaugingBotSize 4 10 = 5)
    _ (TauCeti.Nat.Partition.ones 5) hB
  have hc := gauging_cCentralCharge_eq (p := 4) (N := 10) (by decide) (by decide) (by decide)
    part3_2_2_1_2 hY (by omega)
  have ha := gauging_aCentralCharge_eq (p := 4) (N := 10) (by decide) (by decide) (by decide)
    part3_2_2_1_2 hY (by omega)
  have hs1 := example4_gauging_step1
  refine ⟨hr, hN0, hT, hB, ?_, ?_⟩
  · rw [show 4 / Nat.gcd 4 10 = 2 by decide, show (Nat.gcd 4 10 - 1) * 2 = 2 by decide, hr, hN0,
      hcT, hcB, hs1.2.2.2.2.2.2.2.1, cVector_def, cFundHyper_def] at hc; norm_num at hc; exact hc
  · rw [show 4 / Nat.gcd 4 10 = 2 by decide, show (Nat.gcd 4 10 - 1) * 2 = 2 by decide, hr, hN0,
      haT, haB, hs1.2.2.2.2.2.2.2.2.1, aVector_def, aFundHyper_def] at ha; norm_num at ha; exact ha

private theorem coulombSpectrum_of_pairs {p b N : ℕ} {Y : Nat.Partition N} {L : List ℕ}
    (hY : Y.parts = (L : Multiset ℕ)) {P : List (ℕ × ℕ)}
    (hP : (List.range' 2 (N + 1 - 2)).flatMap (fun i ↦
      ((List.range' 1 (p - 1)).filter fun k ↦
        i ≤ (L.map (min k)).sum ∧ p < i * p - k * b).map (i, ·)) = P)
    {R : List ℚ} (hR : P.map (fun x ↦ ((x.1 * p - x.2 * b : ℕ) : ℚ) / (p : ℚ)) = R) :
    coulombSpectrum p b N Y = (R : Multiset ℚ) := by
  have hc : coulombPairs p b N Y = P := by
    have hbox : ∀ k, boxesUpToCol Y k = (L.map (min k)).sum := fun k ↦ by
      rw [boxesUpToCol_def, hY]; simp
    rw [coulombPairs_def]; simp_rw [hbox]; exact hP
  rw [coulombSpectrum_def, hc, hR]

/-- Explicit Coulomb branch operator scaling-dimension multisets for Examples 1--4
(`eq:gaugingex1CB`--`eq:gaugingex4CB`). -/
theorem examples_coulombSpectra :
    coulombSpectrum 6 4 4 (TauCeti.Nat.Partition.ones 4) =
      ↑([4 / 3, 7 / 3, 5 / 3, 10 / 3, 8 / 3, 2, 4 / 3] : List ℚ) ∧
    coulombSpectrum 6 4 4 part3_1 = ↑([4 / 3, 4 / 3, 5 / 3, 2] : List ℚ) ∧
    coulombSpectrum 8 6 6 part5_1 =
      ↑([5 / 4, 5 / 4, 3 / 2, 3 / 2, 7 / 4, 2, 9 / 4] : List ℚ) ∧
    coulombSpectrum 8 4 4 part2_1_2 =
      ↑([3 / 2, 3 / 2, 3 / 2, 2, 2, 5 / 2, 5 / 2, 3] : List ℚ) :=
  ⟨coulombSpectrum_of_pairs (TauCeti.Nat.Partition.ones_parts 4)
      (P := [(2, 1), (3, 1), (3, 2), (4, 1), (4, 2), (4, 3), (4, 4)]) (by decide) (by norm_num),
   (coulombSpectrum_of_pairs part3_1_parts
      (P := [(2, 1), (3, 2), (4, 3), (4, 4)]) (R := [4 / 3, 5 / 3, 2, 4 / 3])
      (by decide) (by norm_num)).trans
      (by simp only [← Multiset.cons_coe, ← Multiset.singleton_add]; abel),
   (coulombSpectrum_of_pairs part5_1_parts
      (P := [(2, 1), (3, 2), (4, 3), (5, 4), (5, 5), (6, 5), (6, 6)])
      (R := [5 / 4, 3 / 2, 7 / 4, 2, 5 / 4, 9 / 4, 3 / 2]) (by decide) (by norm_num)).trans
      (by simp only [← Multiset.cons_coe, ← Multiset.singleton_add]; abel),
   (coulombSpectrum_of_pairs part2_1_2_parts
      (P := [(2, 1), (3, 1), (3, 2), (3, 3), (4, 2), (4, 3), (4, 4), (4, 5)])
      (R := [3 / 2, 5 / 2, 2, 3 / 2, 3, 5 / 2, 2, 3 / 2]) (by decide) (by norm_num)).trans
      (by simp only [← Multiset.cons_coe, ← Multiset.singleton_add]; abel)⟩

/-- **Diagrammatic 2-step example** (`eq:ExNonConjDiag`, L2132--2176):
$D_9(\mathfrak{sl}_{30}, [8, 6, 5^2, 3, 1^3])$ has $r^{(1)} = r^{(2)} = 8$,
$\widetilde{N}_0^{(1)} = \widetilde{N}_0^{(2)} = 1$, and yields the three coprime theories
$D_3(\mathfrak{sl}_{14}, [2^3, 1^8])$, $D_3(\mathfrak{sl}_{26}, [2^8, 1^{10}])$, and
$D_3(\mathfrak{sl}_{10}, [2, 1^8])$. -/
theorem diagrammatic_D9_sl30_gauging :
    let hY : ∀ y ∈ part8_6_5_2_3_1_3.parts, y ≤ 9 := by
      rw [part8_6_5_2_3_1_3_parts]; decide
    let Ybot1 := gaugingBotPartition 9 30 part8_6_5_2_3_1_3 hY
    let hYbot1 : ∀ y ∈ Ybot1.parts, y ≤ 6 := fun y hy ↦ by
      rw [gaugingBotPartition_parts, yTildeNegParts_def] at hy
      rcases Multiset.mem_add.mp hy with h | h
      · rcases Multiset.mem_map.mp h with ⟨a, ha, rfl⟩
        have := hY a (Multiset.mem_filter.mp ha).1
        rw [show 9 / Nat.gcd 9 30 = 3 by decide] at *; omega
      · rw [(Multiset.mem_replicate.mp h).2]; omega
    rGaugeStep 9 30 part8_6_5_2_3_1_3 1 = 8 ∧ rGaugeStep 9 30 part8_6_5_2_3_1_3 2 = 8 ∧
      yTildeZeroCount 3 part8_6_5_2_3_1_3 = 1 ∧ yTildeZeroCount 3 Ybot1 = 1 ∧
      gaugingTopSize 9 30 part8_6_5_2_3_1_3 = 14 ∧
      (gaugingTopPartition 9 30 part8_6_5_2_3_1_3 hY).parts = part2_3_1_8.parts ∧
      gaugingTopSize 6 (gaugingBotSize 9 30) Ybot1 = 26 ∧
      (gaugingTopPartition 6 (gaugingBotSize 9 30) Ybot1 hYbot1).parts = part2_8_1_10.parts ∧
      gaugingBotSize 6 (gaugingBotSize 9 30) = 10 ∧
      (gaugingBotPartition 6 (gaugingBotSize 9 30) Ybot1 hYbot1).parts = part2_1_8.parts := by
  intro hY Ybot1 hYbot1
  have hr1 : rGauge 9 30 part8_6_5_2_3_1_3 = 8 := by
    rw [rGauge_def, boxesUpToCol_def, part8_6_5_2_3_1_3_parts]; decide
  have hs1 : rGaugeStep 9 30 part8_6_5_2_3_1_3 1 = 8 :=
    (rGaugeStep_one_eq_rGauge part8_6_5_2_3_1_3 hY).trans hr1
  have hs2 : rGaugeStep 9 30 part8_6_5_2_3_1_3 2 = 8 := by
    rw [rGaugeStep_def, part8_6_5_2_3_1_3_parts]; decide
  have hYbot1_parts : Ybot1.parts =
      (([5, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1] : List ℕ) : Multiset ℕ) := by
    rw [gaugingBotPartition_parts, yTildeNegParts_def, part8_6_5_2_3_1_3_parts, hr1]; decide
  have hbot1_size : gaugingBotSize 9 30 = 20 := by rw [gaugingBotSize_def]; decide
  have hr2 : rGauge 6 (gaugingBotSize 9 30) Ybot1 = 8 := by
    rw [rGauge_def, boxesUpToCol_def, hYbot1_parts, hbot1_size]; decide
  refine ⟨hs1, hs2, by rw [yTildeZeroCount_def, part8_6_5_2_3_1_3_parts]; decide,
    by rw [yTildeZeroCount_def, hYbot1_parts]; decide,
    by rw [gaugingTopSize_def, part8_6_5_2_3_1_3_parts]; decide,
    by rw [gaugingTopPartition_parts, yTildePosParts_def, part8_6_5_2_3_1_3_parts,
      part2_3_1_8_parts, hr1]; decide,
    by rw [gaugingTopSize_def, hYbot1_parts, hbot1_size]; decide,
    by rw [gaugingTopPartition_parts, yTildePosParts_def, hr2, hYbot1_parts,
      part2_8_1_10_parts, hbot1_size]; decide,
    by rw [gaugingBotSize_def, hbot1_size]; decide,
    by rw [gaugingBotPartition_parts, yTildeNegParts_def, hr2, hYbot1_parts,
      part2_1_8_parts, hbot1_size]; decide⟩

end GaugingBenchmarks

/-! ### 3. Three-Dimensional Reductions and Diagrammatic Equivalences -/

section ThreeDReductionsAndDiagrammatic

private theorem sort_ge_of_pairwise {N : ℕ} (P : Nat.Partition N) (L : List ℕ)
    (hP : P.parts = (L : Multiset ℕ)) (hs : L.Pairwise fun a b ↦ decide (a ≥ b) = true) :
    P.parts.sort (· ≥ ·) = L := by
  rw [hP, Multiset.coe_sort]; exact List.mergeSort_of_pairwise hs

/-- Linear unitary quiver of `n` nodes with gauge ranks `r`, framing ranks `w`, and `hFree`
decoupled twisted hypermultiplets. -/
def linearUnitaryQuiver {n : ℕ} (r w : Fin n → ℕ) (hFree : ℕ) : UnitaryQuiver (Fin n) where
  rank := r
  mult i j := if i.val + 1 = j.val ∨ j.val + 1 = i.val then 1 else 0
  mult_symm a b := by simp [or_comm]
  mult_diag a := by simp
  framing := w
  hFree := hFree

/-- **Example 1 3d reduction match** (`eq:gaugingex1quiv`, L1503--1541):
- $T_{[2^4, 1^2]}^{[4, 3^2]}(\mathfrak{su}(10))$ (3d reduction of
  $D_3(\mathfrak{sl}_{10}, [2^4, 1^2])$) has `σ.conjugate.Dominates ρ`, gauge ranks `2, 3, 0`,
  and flavor ranks `2, 4` (`0` for `i ≥ 3`).
- $T(\mathfrak{su}(2))$ (3d reduction of $D_3(\mathfrak{sl}_2, [1^2])$) has gauge rank `1` and
  flavor rank `2`.
- Coupling along `tRhoSigmaFlavor _ 1 = 2` via diagonal $\mathfrak{su}(2)$ reproduces the
  `[4] - (3) - (2) - su(2) - (1)` quiver (`1` `su` node, `0` free twisted hypers). -/
theorem example1_3d_reduction :
    (typeI3dRedPartition 3 10 (by decide)).parts = part4_3_2.parts ∧
      part2_4_1_2.conjugate.Dominates part4_3_2 ∧
      tRhoSigmaGaugeInt part4_3_2 part2_4_1_2 1 = 2 ∧
      tRhoSigmaGaugeInt part4_3_2 part2_4_1_2 2 = 3 ∧
      tRhoSigmaGaugeInt part4_3_2 part2_4_1_2 3 = 0 ∧
      tRhoSigmaFlavor part2_4_1_2 1 = 2 ∧ tRhoSigmaFlavor part2_4_1_2 2 = 4 ∧
      (∀ i, 3 ≤ i → tRhoSigmaFlavor part2_4_1_2 i = 0) ∧
      tRhoSigmaGaugeInt (TauCeti.Nat.Partition.ones 2) (TauCeti.Nat.Partition.ones 2) 1 = 1 ∧
      tRhoSigmaFlavor (TauCeti.Nat.Partition.ones 2) 1 = 2 ∧
      (typeI3dRedQuiverGt 6 4).countP (fun g ↦ g.kind == .specialUnitary) = 1 ∧
      typeI3dRedFreeHypers 6 4 = 0 := by
  have hred : (typeI3dRedPartition 3 10 (by decide)).parts = part4_3_2.parts := by
    rw [typeI3dRedPartition_parts_of_le (by decide) (by decide), typeI3dRedMB_def,
      typeI3dRedMA_def, part4_3_2_parts]
    decide
  have hsort : part4_3_2.parts.sort (· ≥ ·) = [4, 3, 3] :=
    sort_ge_of_pairwise part4_3_2 [4, 3, 3] part4_3_2_parts (by decide)
  have hg1 : tRhoSigmaGaugeInt part4_3_2 part2_4_1_2 1 = 2 := by
    rw [tRhoSigmaGaugeInt_eq_boxes_sub, hsort, boxesUpToCol_def, part2_4_1_2_parts]; decide
  have hg2 : tRhoSigmaGaugeInt part4_3_2 part2_4_1_2 2 = 3 := by
    rw [tRhoSigmaGaugeInt_eq_boxes_sub, hsort, boxesUpToCol_def, part2_4_1_2_parts]; decide
  have hg3 : tRhoSigmaGaugeInt part4_3_2 part2_4_1_2 3 = 0 := by
    rw [tRhoSigmaGaugeInt_eq_boxes_sub, hsort, boxesUpToCol_def, part2_4_1_2_parts]; decide
  have hdom : part2_4_1_2.conjugate.Dominates part4_3_2 := by
    rw [← tRhoSigmaGaugeInt_nonneg_Icc_iff_dominates]
    intro i hi1 hi2
    have hcard : part4_3_2.parts.card = 3 := by rw [part4_3_2_parts]; decide
    rw [hcard] at hi2
    rcases (by omega : i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl <;> omega
  have hf3 : ∀ i, 3 ≤ i → tRhoSigmaFlavor part2_4_1_2 i = 0 := fun i hi ↦ by
    rw [tRhoSigmaFlavor_def, part2_4_1_2_parts, Multiset.count_eq_zero]
    intro hm; simp only [Multiset.mem_coe, List.mem_cons, List.not_mem_nil, or_false] at hm
    omega
  refine ⟨hred, hdom, hg1, hg2, hg3,
    by rw [tRhoSigmaFlavor_def, part2_4_1_2_parts]; decide,
    by rw [tRhoSigmaFlavor_def, part2_4_1_2_parts]; decide, hf3,
    by rw [tSuN_gauge_eq le_rfl (by decide)]; norm_num,
    by rw [tSuN_flavor_eq]; decide,
    by rw [typeI3dRedQuiverGt_suCount]; decide,
    by rw [typeI3dRedFreeHypers_def, typeI3dRedX_def]; decide⟩

/-- **Example 2 3d reduction match** (`eq:gaugingex2quiv`, `uglyduality`, L1590--1717):
1. Replacing $\mathfrak{su}(2)$ by $\mathfrak{u}(2)$ in $D_6(\mathfrak{sl}_4, [1^4])$ gives
   `[4]-(3)-(2)-(2)-(1)`, which under `uglyDuality_dims` at `N = 2` (`u(2) + 3F → u(1) + 3F + 1`)
   and `N = 1` (`u(1) + 1F → u(0) + 1`) reduces to $T(\mathfrak{su}(4))$ plus `1 + 1 = 2` twisted
   hypers; Higgsing $[1^4] \to [3, 1]$ yields $T_{[1^4]}^{[3, 1]}(\mathfrak{su}(4))$ with ranks
   `1, 1, 1` and flavors `1, 0, 1`.
2. On the gauged side, $T_{[2, 1^2]}^{[2, 1^2]}(\mathfrak{su}(4))$ (ranks `1, 1`, flavors `2, 1`)
   coupled to $T(\mathfrak{su}(2))$ (`1`, flavor `2`) and `1` fundamental hyper at
   $\mathfrak{u}(2)$ yields `[1]-(1)-(1)-(2[1])-(1)`, which under `uglyDuality_dims` at `N = 2, 1`
   reduces to `[1]-(1)-(1)-(1)-[1]` plus `1 + 1 = 2` twisted hypers. -/
theorem example2_3d_reduction :
    let qL0 := linearUnitaryQuiver ![3, 2, 2, 1] ![4, 0, 0, 0] 0
    let qL1 := linearUnitaryQuiver ![3, 2, 1, 1] ![4, 0, 0, 0] 1
    let qL2 := linearUnitaryQuiver ![3, 2, 1] ![4, 0, 0] 2
    let qR0 := linearUnitaryQuiver ![1, 1, 2, 1] ![1, 0, 1, 0] 0
    let qR1 := linearUnitaryQuiver ![1, 1, 1, 1] ![1, 0, 1, 0] 1
    let qR2 := linearUnitaryQuiver ![1, 1, 1] ![1, 0, 1] 2
    IsUglyNode (qL0.rank 2) (qL0.flavorCount 2) ∧ IsUglyNode (qL1.rank 3) (qL1.flavorCount 3) ∧
      (∀ i, qL2.IsBalanced i) ∧ qL0.coulombDim = qL2.coulombDim + qL2.hFree ∧
      IsUglyNode 2 (2 * 2 - 1) ∧ IsUglyNode 1 (2 * 1 - 1) ∧
      part3_1.conjugate.Dominates (TauCeti.Nat.Partition.ones 4) ∧
      (∀ i ∈ ({1, 2, 3} : Finset ℕ),
        tRhoSigmaGaugeInt (TauCeti.Nat.Partition.ones 4) part3_1 i = 1) ∧
      tRhoSigmaFlavor part3_1 1 = 1 ∧ tRhoSigmaFlavor part3_1 2 = 0 ∧
      tRhoSigmaFlavor part3_1 3 = 1 ∧ part2_1_2.conjugate.Dominates part2_1_2 ∧
      tRhoSigmaGaugeInt part2_1_2 part2_1_2 1 = 1 ∧
      tRhoSigmaGaugeInt part2_1_2 part2_1_2 2 = 1 ∧
      tRhoSigmaFlavor part2_1_2 1 = 2 ∧ tRhoSigmaFlavor part2_1_2 2 = 1 ∧
      IsUglyNode (qR0.rank 2) (qR0.flavorCount 2) ∧ IsUglyNode (qR1.rank 3) (qR1.flavorCount 3) ∧
      (∀ i, qR2.IsBalanced i) ∧ qR0.coulombDim = qR2.coulombDim + qR2.hFree := by
  intro qL0 qL1 qL2 qR0 qR1 qR2
  have hu2 := uglyDuality_dims (N := 2) (by decide)
  have hu1 := uglyDuality_dims (N := 1) (by decide)
  have hsort1 : (TauCeti.Nat.Partition.ones 4).parts.sort (· ≥ ·) = [1, 1, 1, 1] :=
    sort_ge_of_pairwise _ [1, 1, 1, 1] (TauCeti.Nat.Partition.ones_parts 4) (by decide)
  have hsort2 : part2_1_2.parts.sort (· ≥ ·) = [2, 1, 1] :=
    sort_ge_of_pairwise _ [2, 1, 1] part2_1_2_parts (by decide)
  have h31 : ∀ i ∈ ({1, 2, 3} : Finset ℕ),
      tRhoSigmaGaugeInt (TauCeti.Nat.Partition.ones 4) part3_1 i = 1 := fun i hi ↦ by
    fin_cases hi <;>
      rw [tRhoSigmaGaugeInt_eq_boxes_sub, hsort1, boxesUpToCol_def, part3_1_parts] <;> decide
  have h31_4 : tRhoSigmaGaugeInt (TauCeti.Nat.Partition.ones 4) part3_1 4 = 0 := by
    rw [tRhoSigmaGaugeInt_eq_boxes_sub, hsort1, boxesUpToCol_def, part3_1_parts]; decide
  have hdom31 : part3_1.conjugate.Dominates (TauCeti.Nat.Partition.ones 4) := by
    rw [← tRhoSigmaGaugeInt_nonneg_Icc_iff_dominates]
    intro i hi1 hi2
    have hc : (TauCeti.Nat.Partition.ones 4).parts.card = 4 := by
      rw [TauCeti.Nat.Partition.ones_parts]; decide
    rw [hc] at hi2
    rcases (by omega : i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4) with rfl | rfl | rfl | rfl
    · rw [h31 1 (by decide)]; decide
    · rw [h31 2 (by decide)]; decide
    · rw [h31 3 (by decide)]; decide
    · rw [h31_4]
  have h212_1 : tRhoSigmaGaugeInt part2_1_2 part2_1_2 1 = 1 := by
    rw [tRhoSigmaGaugeInt_eq_boxes_sub, hsort2, boxesUpToCol_def, part2_1_2_parts]; decide
  have h212_2 : tRhoSigmaGaugeInt part2_1_2 part2_1_2 2 = 1 := by
    rw [tRhoSigmaGaugeInt_eq_boxes_sub, hsort2, boxesUpToCol_def, part2_1_2_parts]; decide
  have h212_3 : tRhoSigmaGaugeInt part2_1_2 part2_1_2 3 = 0 := by
    rw [tRhoSigmaGaugeInt_eq_boxes_sub, hsort2, boxesUpToCol_def, part2_1_2_parts]; decide
  have hdom212 : part2_1_2.conjugate.Dominates part2_1_2 := by
    rw [← tRhoSigmaGaugeInt_nonneg_Icc_iff_dominates]
    intro i hi1 hi2
    have hc : part2_1_2.parts.card = 3 := by rw [part2_1_2_parts]; decide
    rw [hc] at hi2
    rcases (by omega : i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl <;> omega
  refine ⟨by rw [isUglyNode_iff, UnitaryQuiver.flavorCount_def]; decide,
    by rw [isUglyNode_iff, UnitaryQuiver.flavorCount_def]; decide,
    fun i ↦ by fin_cases i <;> rw [UnitaryQuiver.isBalanced_iff, UnitaryQuiver.flavorCount_def] <;>
      decide,
    by simp only [UnitaryQuiver.coulombDim_def, UnitaryQuiver.totalRank_def]; decide,
    hu2.1, hu1.1, hdom31, h31,
    by rw [tRhoSigmaFlavor_def, part3_1_parts]; decide,
    by rw [tRhoSigmaFlavor_def, part3_1_parts]; decide,
    by rw [tRhoSigmaFlavor_def, part3_1_parts]; decide,
    hdom212, h212_1, h212_2,
    by rw [tRhoSigmaFlavor_def, part2_1_2_parts]; decide,
    by rw [tRhoSigmaFlavor_def, part2_1_2_parts]; decide,
    by rw [isUglyNode_iff, UnitaryQuiver.flavorCount_def]; decide,
    by rw [isUglyNode_iff, UnitaryQuiver.flavorCount_def]; decide,
    fun i ↦ by fin_cases i <;> rw [UnitaryQuiver.isBalanced_iff, UnitaryQuiver.flavorCount_def] <;>
      decide,
    by simp only [UnitaryQuiver.coulombDim_def, UnitaryQuiver.totalRank_def]; decide⟩

/-- **Example 3 3d reduction match** (`eq:gaugingex3quiv`, `uglyduality`, L1750--1891):
1. Replacing $\mathfrak{su}(3)$ by $\mathfrak{u}(3)$ in $D_8(\mathfrak{sl}_6, [1^6])$ gives
   `[6]-(5)-(4)-(3)-(3)-(2)-(1)`, which under `uglyDuality_dims` at `N = 3, 2, 1` decouples
   `1 + 2 = 3` twisted hypers and reduces to $T(\mathfrak{su}(6))$; Higgsing $[1^6] \to [5, 1]$
   yields $T_{[1^6]}^{[5, 1]}(\mathfrak{su}(6))$ with ranks `1, 1, 1, 1, 1` and flavors
   `1, 0, 0, 0, 1`.
2. On the gauged side, $T_{[3, 1^2]}^{[2, 1^3]}(\mathfrak{su}(5))$ (ranks `1, 1, 1`, flavors
   `2, 0, 1`) coupled to $T(\mathfrak{su}(3))$ (ranks `2, 1`, flavor `3 = 2 + 1`) along
   $\mathfrak{su}(2) \to \mathfrak{u}(2)$ gives `[1]-(1)-(1)-(1)-(2)-(2[1])-(1)`, which under
   `uglyDuality_dims` at `N = 2, 2, 1` gives `1 + 2 = 3` twisted hypers and the same quiver. -/
theorem example3_3d_reduction :
    let qL0 := linearUnitaryQuiver ![5, 4, 3, 3, 2, 1] ![6, 0, 0, 0, 0, 0] 0
    let qL1 := linearUnitaryQuiver ![5, 4, 3, 2, 2, 1] ![6, 0, 0, 0, 0, 0] 1
    let qL2 := linearUnitaryQuiver ![5, 4, 3, 2, 1, 1] ![6, 0, 0, 0, 0, 0] 2
    let qL3 := linearUnitaryQuiver ![5, 4, 3, 2, 1] ![6, 0, 0, 0, 0] 3
    let qR0 := linearUnitaryQuiver ![1, 1, 1, 2, 2, 1] ![1, 0, 0, 0, 1, 0] 0
    let qR1 := linearUnitaryQuiver ![1, 1, 1, 1, 2, 1] ![1, 0, 0, 0, 1, 0] 1
    let qR2 := linearUnitaryQuiver ![1, 1, 1, 1, 1, 1] ![1, 0, 0, 0, 1, 0] 2
    let qR3 := linearUnitaryQuiver ![1, 1, 1, 1, 1] ![1, 0, 0, 0, 1] 3
    IsUglyNode (qL0.rank 3) (qL0.flavorCount 3) ∧ IsUglyNode (qL1.rank 4) (qL1.flavorCount 4) ∧
      IsUglyNode (qL2.rank 5) (qL2.flavorCount 5) ∧ (∀ i, qL3.IsBalanced i) ∧
      qL0.coulombDim = qL3.coulombDim + qL3.hFree ∧
      IsUglyNode 3 (2 * 3 - 1) ∧ IsUglyNode 2 (2 * 2 - 1) ∧ IsUglyNode 1 (2 * 1 - 1) ∧
      (∀ i ∈ ({1, 2, 3, 4, 5} : Finset ℕ),
        tRhoSigmaGaugeInt (TauCeti.Nat.Partition.ones 6) part5_1 i = 1) ∧
      tRhoSigmaFlavor part5_1 1 = 1 ∧ tRhoSigmaFlavor part5_1 5 = 1 ∧
      (∀ i ∈ ({2, 3, 4} : Finset ℕ), tRhoSigmaFlavor part5_1 i = 0) ∧
      (typeI3dRedPartition 4 5 (by decide)).parts = part2_1_3.parts ∧
      part3_1_2.conjugate.Dominates part2_1_3 ∧
      (∀ i ∈ ({1, 2, 3} : Finset ℕ), tRhoSigmaGaugeInt part2_1_3 part3_1_2 i = 1) ∧
      tRhoSigmaFlavor part3_1_2 1 = 2 ∧ tRhoSigmaFlavor part3_1_2 2 = 0 ∧
      tRhoSigmaFlavor part3_1_2 3 = 1 ∧
      tRhoSigmaGaugeInt (TauCeti.Nat.Partition.ones 3) (TauCeti.Nat.Partition.ones 3) 1 = 2 ∧
      tRhoSigmaGaugeInt (TauCeti.Nat.Partition.ones 3) (TauCeti.Nat.Partition.ones 3) 2 = 1 ∧
      tRhoSigmaFlavor (TauCeti.Nat.Partition.ones 3) 1 = 3 ∧
      IsUglyNode (qR0.rank 3) (qR0.flavorCount 3) ∧ IsUglyNode (qR1.rank 4) (qR1.flavorCount 4) ∧
      IsUglyNode (qR2.rank 5) (qR2.flavorCount 5) ∧ (∀ i, qR3.IsBalanced i) ∧
      qR0.coulombDim = qR3.coulombDim + qR3.hFree := by
  intro qL0 qL1 qL2 qL3 qR0 qR1 qR2 qR3
  have hu3 := uglyDuality_dims (N := 3) (by decide)
  have hu2 := uglyDuality_dims (N := 2) (by decide)
  have hu1 := uglyDuality_dims (N := 1) (by decide)
  have hsort6 : (TauCeti.Nat.Partition.ones 6).parts.sort (· ≥ ·) = [1, 1, 1, 1, 1, 1] :=
    sort_ge_of_pairwise _ [1, 1, 1, 1, 1, 1] (TauCeti.Nat.Partition.ones_parts 6) (by decide)
  have hsort5 : part2_1_3.parts.sort (· ≥ ·) = [2, 1, 1, 1] :=
    sort_ge_of_pairwise _ [2, 1, 1, 1] part2_1_3_parts (by decide)
  have hred : (typeI3dRedPartition 4 5 (by decide)).parts = part2_1_3.parts := by
    rw [typeI3dRedPartition_parts_of_le (by decide) (by decide), typeI3dRedMB_def,
      typeI3dRedMA_def, part2_1_3_parts]
    decide
  have h51 : ∀ i ∈ ({1, 2, 3, 4, 5} : Finset ℕ),
      tRhoSigmaGaugeInt (TauCeti.Nat.Partition.ones 6) part5_1 i = 1 := fun i hi ↦ by
    fin_cases hi <;>
      rw [tRhoSigmaGaugeInt_eq_boxes_sub, hsort6, boxesUpToCol_def, part5_1_parts] <;> decide
  have h312 : ∀ i ∈ ({1, 2, 3} : Finset ℕ),
      tRhoSigmaGaugeInt part2_1_3 part3_1_2 i = 1 := fun i hi ↦ by
    fin_cases hi <;>
      rw [tRhoSigmaGaugeInt_eq_boxes_sub, hsort5, boxesUpToCol_def, part3_1_2_parts] <;> decide
  have h312_4 : tRhoSigmaGaugeInt part2_1_3 part3_1_2 4 = 0 := by
    rw [tRhoSigmaGaugeInt_eq_boxes_sub, hsort5, boxesUpToCol_def, part3_1_2_parts]; decide
  have hdom312 : part3_1_2.conjugate.Dominates part2_1_3 := by
    rw [← tRhoSigmaGaugeInt_nonneg_Icc_iff_dominates]
    intro i hi1 hi2
    have hc : part2_1_3.parts.card = 4 := by rw [part2_1_3_parts]; decide
    rw [hc] at hi2
    rcases (by omega : i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4) with rfl | rfl | rfl | rfl
    · rw [h312 1 (by decide)]; decide
    · rw [h312 2 (by decide)]; decide
    · rw [h312 3 (by decide)]; decide
    · rw [h312_4]
  refine ⟨by rw [isUglyNode_iff, UnitaryQuiver.flavorCount_def]; decide,
    by rw [isUglyNode_iff, UnitaryQuiver.flavorCount_def]; decide,
    by rw [isUglyNode_iff, UnitaryQuiver.flavorCount_def]; decide,
    fun i ↦ by fin_cases i <;> rw [UnitaryQuiver.isBalanced_iff, UnitaryQuiver.flavorCount_def] <;>
      decide,
    by simp only [UnitaryQuiver.coulombDim_def, UnitaryQuiver.totalRank_def]; decide,
    hu3.1, hu2.1, hu1.1, h51,
    by rw [tRhoSigmaFlavor_def, part5_1_parts]; decide,
    by rw [tRhoSigmaFlavor_def, part5_1_parts]; decide,
    fun i hi ↦ by fin_cases hi <;> rw [tRhoSigmaFlavor_def, part5_1_parts] <;> decide,
    hred, hdom312, h312,
    by rw [tRhoSigmaFlavor_def, part3_1_2_parts]; decide,
    by rw [tRhoSigmaFlavor_def, part3_1_2_parts]; decide,
    by rw [tRhoSigmaFlavor_def, part3_1_2_parts]; decide,
    by rw [tSuN_gauge_eq le_rfl (by decide)]; norm_num,
    by rw [tSuN_gauge_eq (by decide) (by decide)]; norm_num,
    by rw [tSuN_flavor_eq]; decide,
    by rw [isUglyNode_iff, UnitaryQuiver.flavorCount_def]; decide,
    by rw [isUglyNode_iff, UnitaryQuiver.flavorCount_def]; decide,
    by rw [isUglyNode_iff, UnitaryQuiver.flavorCount_def]; decide,
    fun i ↦ by fin_cases i <;> rw [UnitaryQuiver.isBalanced_iff, UnitaryQuiver.flavorCount_def] <;>
      decide,
    by simp only [UnitaryQuiver.coulombDim_def, UnitaryQuiver.totalRank_def]; decide⟩

/-- **Diagrammatic equivalence simplifications** (`eq:ExNonConjDiag`, L2164--2178):
applying `addFullCols` (`eq:isoql`) and `complementPartition` (`eq:iso2`) identifies
$D_3(\mathfrak{sl}_{22}, [3, 2^8, 1^3]) \cong D_3(\mathfrak{sl}_{14}, [2^3, 1^8])$ and
$D_3(\mathfrak{sl}_{31}, [3, 2^{10}, 1^8]) \cong D_3(\mathfrak{sl}_{26}, [2^8, 1^{10}])$,
completing the two-step gauging decomposition of $D_9(\mathfrak{sl}_{30}, [8, 6, 5^2, 3, 1^3])$. -/
theorem diagrammatic_D9_sl30_equivalences :
    (coulombSpectrum 3 22 22 part3_2_8_1_3 = coulombSpectrum 3 14 14 part2_3_1_8 ∧
      cCentralChargeIR 3 22 22 part3_2_8_1_3 = cCentralChargeIR 3 14 14 part2_3_1_8 ∧
      aCentralChargeIR 3 22 22 part3_2_8_1_3 = aCentralChargeIR 3 14 14 part2_3_1_8) ∧
    (coulombSpectrum 3 31 31 part3_2_10_1_8 = coulombSpectrum 3 26 26 part2_8_1_10 ∧
      cCentralChargeIR 3 31 31 part3_2_10_1_8 = cCentralChargeIR 3 26 26 part2_8_1_10 ∧
      aCentralChargeIR 3 31 31 part3_2_10_1_8 = aCentralChargeIR 3 26 26 part2_8_1_10) ∧
    (coulombSpectrum 9 30 30 part8_6_5_2_3_1_3 =
      coulombSpectrum 3 22 22 part3_2_8_1_3 + coulombSpectrum 3 31 31 part3_2_10_1_8 +
        coulombSpectrum 3 10 10 part2_1_8 + 2 • vectorMultipletCB 8 ∧
      cCentralChargeIR 9 30 30 part8_6_5_2_3_1_3 =
        cCentralChargeIR 3 22 22 part3_2_8_1_3 + cCentralChargeIR 3 31 31 part3_2_10_1_8 +
          cCentralChargeIR 3 10 10 part2_1_8 + 2 * cVector 8 + 2 * cFundHyper 1 8 ∧
      aCentralChargeIR 9 30 30 part8_6_5_2_3_1_3 =
        aCentralChargeIR 3 22 22 part3_2_8_1_3 + aCentralChargeIR 3 31 31 part3_2_10_1_8 +
          aCentralChargeIR 3 10 10 part2_1_8 + 2 * aVector 8 + 2 * aFundHyper 1 8) := by
  have h1_lt : ∀ y ∈ part2_8_1_3.parts, y < 3 := fun y hy ↦ by
    rw [part2_8_1_3_parts, Multiset.mem_add] at hy
    rcases hy with h | h <;> rw [(Multiset.mem_replicate.mp h).2] <;> decide
  have h1_pts : (complementPartition 3 part2_8_1_3 h1_lt).parts = part2_3_1_8.parts := by
    rw [complementPartition_parts, part2_8_1_3_parts, part2_3_1_8_parts, Multiset.map_add,
      Multiset.map_replicate, Multiset.map_replicate, add_comm]
  obtain ⟨h1_cb, h1_c, h1_a, _⟩ := inv_of_parts_eq (p := 3) (by simp [part2_8_1_3_parts])
    (complementPartition 3 part2_8_1_3 h1_lt) part2_3_1_8 h1_pts
  have heq1_cb : coulombSpectrum 3 22 22 part3_2_8_1_3 = coulombSpectrum 3 14 14 part2_3_1_8 :=
    (coulombSpectrum_addFullCols (l := 1) (by decide) part2_8_1_3).trans
      ((coulombSpectrum_complementPartition (by decide) part2_8_1_3 h1_lt).trans h1_cb)
  have heq1_c : cCentralChargeIR 3 22 22 part3_2_8_1_3 = cCentralChargeIR 3 14 14 part2_3_1_8 :=
    (cCentralChargeIR_addFullCols (l := 1) (by decide) (by decide) part2_8_1_3
      fun y hy ↦ (h1_lt y hy).le).trans
      ((cCentralChargeIR_complementPartition (by decide) (by decide) part2_8_1_3 h1_lt).trans h1_c)
  have heq1_a : aCentralChargeIR 3 22 22 part3_2_8_1_3 = aCentralChargeIR 3 14 14 part2_3_1_8 :=
    (aCentralChargeIR_addFullCols (l := 1) (by decide) (by decide) part2_8_1_3
      fun y hy ↦ (h1_lt y hy).le).trans
      ((aCentralChargeIR_complementPartition (by decide) (by decide) part2_8_1_3 h1_lt).trans h1_a)
  have h2_lt : ∀ y ∈ part2_10_1_8.parts, y < 3 := fun y hy ↦ by
    rw [part2_10_1_8_parts, Multiset.mem_add] at hy
    rcases hy with h | h <;> rw [(Multiset.mem_replicate.mp h).2] <;> decide
  have h2_pts : (complementPartition 3 part2_10_1_8 h2_lt).parts = part2_8_1_10.parts := by
    rw [complementPartition_parts, part2_10_1_8_parts, part2_8_1_10_parts, Multiset.map_add,
      Multiset.map_replicate, Multiset.map_replicate, add_comm]
  obtain ⟨h2_cb, h2_c, h2_a, _⟩ := inv_of_parts_eq (p := 3) (by simp [part2_10_1_8_parts])
    (complementPartition 3 part2_10_1_8 h2_lt) part2_8_1_10 h2_pts
  have heq2_cb : coulombSpectrum 3 31 31 part3_2_10_1_8 = coulombSpectrum 3 26 26 part2_8_1_10 :=
    (coulombSpectrum_addFullCols (l := 1) (by decide) part2_10_1_8).trans
      ((coulombSpectrum_complementPartition (by decide) part2_10_1_8 h2_lt).trans h2_cb)
  have heq2_c :
      cCentralChargeIR 3 31 31 part3_2_10_1_8 = cCentralChargeIR 3 26 26 part2_8_1_10 :=
    (cCentralChargeIR_addFullCols (l := 1) (by decide) (by decide) part2_10_1_8
      fun y hy ↦ (h2_lt y hy).le).trans
      ((cCentralChargeIR_complementPartition (by decide) (by decide) part2_10_1_8 h2_lt).trans
        h2_c)
  have heq2_a :
      aCentralChargeIR 3 31 31 part3_2_10_1_8 = aCentralChargeIR 3 26 26 part2_8_1_10 :=
    (aCentralChargeIR_addFullCols (l := 1) (by decide) (by decide) part2_10_1_8
      fun y hy ↦ (h2_lt y hy).le).trans
      ((aCentralChargeIR_complementPartition (by decide) (by decide) part2_10_1_8 h2_lt).trans
        h2_a)
  have hY : ∀ y ∈ part8_6_5_2_3_1_3.parts, y ≤ 9 := by rw [part8_6_5_2_3_1_3_parts]; decide
  have hr1 : rGauge 9 30 part8_6_5_2_3_1_3 = 8 := by
    rw [rGauge_def, boxesUpToCol_def, part8_6_5_2_3_1_3_parts]; decide
  have hN0_1 : yTildeZeroCount 3 part8_6_5_2_3_1_3 = 1 := by
    rw [yTildeZeroCount_def, part8_6_5_2_3_1_3_parts]; decide
  let Ybot1 := gaugingBotPartition 9 30 part8_6_5_2_3_1_3 hY
  let Ybot1' : Nat.Partition 20 :=
    mkPart 20 [5, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1] (by decide) (by decide)
  have hYbot1_parts : Ybot1.parts = Ybot1'.parts := by
    change (gaugingBotPartition 9 30 part8_6_5_2_3_1_3 hY).parts = _
    rw [gaugingBotPartition_parts, yTildeNegParts_def, part8_6_5_2_3_1_3_parts, hr1]; decide
  have hbot1_size : gaugingBotSize 9 30 = 20 := by rw [gaugingBotSize_def]; decide
  have hYbot1' : ∀ y ∈ Ybot1'.parts, y ≤ 6 := by
    change ∀ y ∈ (([5, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1] : List ℕ) : Multiset ℕ), y ≤ 6; decide
  have hr2 : rGauge 6 20 Ybot1' = 8 := by rw [rGauge_def, boxesUpToCol_def]; decide
  have hN0_2 : yTildeZeroCount 3 Ybot1' = 1 := by rw [yTildeZeroCount_def]; decide
  have hT1 : (gaugingTopPartition 9 30 part8_6_5_2_3_1_3 hY).parts = part2_3_1_8.parts := by
    rw [gaugingTopPartition_parts, yTildePosParts_def, part8_6_5_2_3_1_3_parts, part2_3_1_8_parts,
      hr1]; decide
  have hT2 : (gaugingTopPartition 6 20 Ybot1' hYbot1').parts = part2_8_1_10.parts := by
    rw [gaugingTopPartition_parts, yTildePosParts_def, part2_8_1_10_parts, hr2]; decide
  have hB2 : (gaugingBotPartition 6 20 Ybot1' hYbot1').parts = part2_1_8.parts := by
    rw [gaugingBotPartition_parts, yTildeNegParts_def, part2_1_8_parts, hr2]; decide
  obtain ⟨hbot_cb, hbot_c, hbot_a, _⟩ := inv_of_parts_eq (p := 6) hbot1_size Ybot1 Ybot1'
    hYbot1_parts
  obtain ⟨hT1_cb, hT1_c, hT1_a, _⟩ := inv_of_parts_eq (p := 3)
    (by rw [gaugingTopSize_def, part8_6_5_2_3_1_3_parts]; decide :
      gaugingTopSize 9 30 part8_6_5_2_3_1_3 = 14) _ part2_3_1_8 hT1
  obtain ⟨hT2_cb, hT2_c, hT2_a, _⟩ := inv_of_parts_eq (p := 3)
    (by rw [gaugingTopSize_def]; decide : gaugingTopSize 6 20 Ybot1' = 26) _ part2_8_1_10 hT2
  obtain ⟨hB2_cb, hB2_c, hB2_a, _⟩ := inv_of_parts_eq (p := 3)
    (by rw [gaugingBotSize_def]; decide : gaugingBotSize 6 20 = 10) _ part2_1_8 hB2
  have hcb1 := gauging_coulombSpectrum_eq (p := 9) (N := 30) (by decide) (by decide)
    part8_6_5_2_3_1_3 hY
  have hc1 := gauging_cCentralCharge_eq (p := 9) (N := 30) (by decide) (by decide) (by decide)
    part8_6_5_2_3_1_3 hY (by omega)
  have ha1 := gauging_aCentralCharge_eq (p := 9) (N := 30) (by decide) (by decide) (by decide)
    part8_6_5_2_3_1_3 hY (by omega)
  have hcb2 := gauging_coulombSpectrum_eq (p := 6) (N := 20) (by decide) (by decide) Ybot1' hYbot1'
  have hc2 := gauging_cCentralCharge_eq (p := 6) (N := 20) (by decide) (by decide) (by decide)
    Ybot1' hYbot1' (by omega)
  have ha2 := gauging_aCentralCharge_eq (p := 6) (N := 20) (by decide) (by decide) (by decide)
    Ybot1' hYbot1' (by omega)
  refine ⟨⟨heq1_cb, heq1_c, heq1_a⟩, ⟨heq2_cb, heq2_c, heq2_a⟩, ?_, ?_, ?_⟩
  · rw [show 9 / Nat.gcd 9 30 = 3 by decide, show (Nat.gcd 9 30 - 1) * 3 = 6 by decide, hr1,
      hT1_cb, ← heq1_cb] at hcb1
    rw [show 6 / Nat.gcd 6 20 = 3 by decide, show (Nat.gcd 6 20 - 1) * 3 = 3 by decide, hr2,
      hT2_cb, ← heq2_cb, hB2_cb] at hcb2
    rw [hcb1, show gaugingBotPartition 9 30 part8_6_5_2_3_1_3 hY = Ybot1 from rfl, hbot_cb, hcb2,
      two_smul]
    abel
  · rw [show 9 / Nat.gcd 9 30 = 3 by decide, show (Nat.gcd 9 30 - 1) * 3 = 6 by decide, hr1,
      hN0_1, hT1_c, ← heq1_c] at hc1
    rw [show 6 / Nat.gcd 6 20 = 3 by decide, show (Nat.gcd 6 20 - 1) * 3 = 3 by decide, hr2,
      hN0_2, hT2_c, ← heq2_c, hB2_c] at hc2
    rw [hc1, show gaugingBotPartition 9 30 part8_6_5_2_3_1_3 hY = Ybot1 from rfl, hbot_c, hc2]
    ring
  · rw [show 9 / Nat.gcd 9 30 = 3 by decide, show (Nat.gcd 9 30 - 1) * 3 = 6 by decide, hr1,
      hN0_1, hT1_a, ← heq1_a] at ha1
    rw [show 6 / Nat.gcd 6 20 = 3 by decide, show (Nat.gcd 6 20 - 1) * 3 = 3 by decide, hr2,
      hN0_2, hT2_a, ← heq2_a, hB2_a] at ha2
    rw [ha1, show gaugingBotPartition 9 30 part8_6_5_2_3_1_3 hY = Ybot1 from rfl, hbot_a, ha2]
    ring

end ThreeDReductionsAndDiagrammatic

end Papers.arxiv_2311_12123
